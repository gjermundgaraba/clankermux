use std::ffi::c_void;
use std::io::Read;
use std::ptr;

use ghostty_vt_sys as sys;

use crate::error::{Error, Result, check};
use crate::io;
use crate::terminal::{Handler, Term, Terminal};

const MAGIC_LEN: usize = 8;
const ENVELOPE_LEN: usize = MAGIC_LEN + size_of::<u16>();
const TAG_LEN: usize = size_of::<u16>();
const PAYLOAD_LENGTH_LEN: usize = size_of::<u32>();
const CRC32C_LEN: usize = size_of::<u32>();
const RECORD_HEADER_LEN: usize = TAG_LEN + PAYLOAD_LENGTH_LEN + CRC32C_LEN;

const TAG_PAGE: u16 = 3;
const TAG_READY: u16 = 5;
const TAG_FINISH: u16 = 6;
const TAG_KITTY_IMAGE_PAYLOAD: u16 = 9;
const TAG_KITTY_IMAGE_PAGE_PLACEMENTS: u16 = 10;
/// The record tags this build decodes; the decoder skips any other record
/// whole. Native builds have Kitty graphics.
const KNOWN_TAGS: std::ops::RangeInclusive<u16> = 1..=10;

pub fn encode(term: &Term) -> Result<Vec<u8>> {
    let mut out = Vec::new();
    // SAFETY: the writer borrows `out` only for the duration of this call.
    match check(unsafe { sys::ghostty_snapshot_encode(term.raw(), io::writer(&mut out)) }) {
        Ok(()) => Ok(out),
        // Ghostty returns INVALID_VALUE for an unfinished sequence when
        // continuation tracking is disabled or its byte limit was exceeded.
        Err(Error::InvalidValue) => Err(Error::LimitExceeded),
        Err(err) => Err(err),
    }
}

fn record_at(buf: &[u8], pos: usize) -> Option<(u16, usize)> {
    let header = buf.get(pos..pos + RECORD_HEADER_LEN)?;
    let tag = u16::from_le_bytes([header[0], header[1]]);
    let len = u32::from_le_bytes([header[2], header[3], header[4], header[5]]) as usize;
    let end = pos + RECORD_HEADER_LEN + len;
    (end <= buf.len()).then_some((tag, end))
}

pub fn ready_end(buf: &[u8]) -> Option<usize> {
    let mut pos = ENVELOPE_LEN;
    loop {
        let (tag, end) = record_at(buf, pos)?;
        if tag == TAG_READY {
            return Some(end);
        }
        pos = end;
    }
}

/// Where the step that one decoder `next_page` call takes ends, from the
/// first record it has not returned: just past the next `PAGE`, `FINISH` or
/// `KITTY_IMAGE_PAYLOAD`. After a `PAGE` the decoder also reads the next
/// record header, and the page's `KITTY_IMAGE_PAGE_PLACEMENTS` when that is
/// what follows, so those must be buffered too; a header it only read
/// ahead starts the next step.
fn step_end(buf: &[u8], mut pos: usize) -> Option<usize> {
    loop {
        let (tag, end) = record_at(buf, pos)?;
        match tag {
            TAG_FINISH | TAG_KITTY_IMAGE_PAYLOAD => return Some(end),
            TAG_PAGE => return after_page(buf, end),
            _ => pos = end,
        }
    }
}

fn after_page(buf: &[u8], mut pos: usize) -> Option<usize> {
    loop {
        let header = buf.get(pos..pos + RECORD_HEADER_LEN)?;
        let tag = u16::from_le_bytes([header[0], header[1]]);
        if KNOWN_TAGS.contains(&tag) && tag != TAG_KITTY_IMAGE_PAGE_PLACEMENTS {
            return Some(pos);
        }
        let (_, end) = record_at(buf, pos)?;
        if tag == TAG_KITTY_IMAGE_PAGE_PLACEMENTS {
            return Some(end);
        }
        pos = end;
    }
}

struct Source {
    data: Vec<u8>,
    pos: usize,
    next_record: usize,
}

unsafe extern "C" fn read_source(
    userdata: *mut c_void,
    buffer: *mut u8,
    capacity: usize,
    out_read: *mut usize,
) -> bool {
    // SAFETY: userdata is the Source owned by the Decoder, and buffer has
    // room for capacity bytes.
    unsafe {
        let source = &mut *userdata.cast::<Source>();
        let n = capacity.min(source.data.len() - source.pos);
        ptr::copy_nonoverlapping(source.data.as_ptr().add(source.pos), buffer, n);
        source.pos += n;
        *out_read = n;
    }
    true
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Step {
    NeedMore,
    Page,
    Finished,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NoTerminal {
    BeforeReady,
    Replaced,
}

/// A pull decoder fed from a buffer the caller fills incrementally. It
/// owns the terminal it restores until [`Decoder::into_terminal`], because
/// the library writes history into that terminal on every page.
///
/// The library cannot recover from a short read. When streaming, check
/// [`Decoder::ready_available`] before [`Decoder::ready`]. After that,
/// [`Decoder::next_page`] leaves partial steps buffered and returns [`Step::NeedMore`].
pub struct Decoder<H: Handler = ()> {
    raw: sys::GhosttySnapshotDecoder,
    source: *mut Source,
    original_terminal: Option<Terminal<H>>,
    terminal: Option<Terminal<H>>,
    handler: Option<H>,
    finished: bool,
    declared_scrollback: Option<usize>,
    restored_bytes: usize,
    history_pages: usize,
}

impl Decoder<()> {
    pub fn new() -> Result<Self> {
        Self::with_handler(())
    }
}

impl<H: Handler> Decoder<H> {
    pub fn with_handler(handler: H) -> Result<Self> {
        let source = Box::into_raw(Box::new(Source {
            data: Vec::new(),
            pos: 0,
            next_record: 0,
        }));
        let reader = sys::GhosttyReader {
            read: Some(read_source),
            userdata: source.cast::<c_void>(),
        };
        let mut raw = ptr::null_mut();
        // SAFETY: the source outlives the decoder; Drop frees the decoder
        // first.
        if let Err(err) =
            check(unsafe { sys::ghostty_snapshot_decoder_new(ptr::null(), &raw mut raw, reader) })
        {
            drop(unsafe { Box::from_raw(source) });
            return Err(err);
        }
        Ok(Decoder {
            raw,
            source,
            original_terminal: None,
            terminal: None,
            handler: Some(handler),
            finished: false,
            declared_scrollback: None,
            restored_bytes: 0,
            history_pages: 0,
        })
    }

    unsafe fn adopt(&mut self, raw: sys::GhosttyTerminal) -> &mut Terminal<H> {
        let handler = self.handler.take().expect("one terminal per decoder");
        // SAFETY: raw is a caller-owned terminal from the decoder.
        let owner = unsafe { Terminal::install(raw, handler) };
        let shared = owner.share();
        self.original_terminal = Some(owner);
        self.terminal.insert(shared)
    }

    fn refuse_replaced_terminal(&self) -> Result<()> {
        match (&self.terminal, &self.original_terminal) {
            (Some(shared), Some(owner)) if shared.raw() != owner.raw() => Err(Error::InvalidValue),
            _ => Ok(()),
        }
    }

    pub fn finished(&self) -> bool {
        self.finished
    }

    fn source(&self) -> &Source {
        // SAFETY: source is live until Drop and the library only touches it
        // during decoder calls, which take `&mut self`.
        unsafe { &*self.source }
    }

    fn source_mut(&mut self) -> &mut Source {
        unsafe { &mut *self.source }
    }

    pub fn set_max_continuation_bytes(&mut self, max: usize) -> Result<()> {
        // SAFETY: option value type is size_t*.
        check(unsafe {
            sys::ghostty_snapshot_decoder_set(
                self.raw,
                sys::GHOSTTY_SNAPSHOT_DECODER_OPT_MAX_CONTINUATION_BYTES,
                (&raw const max).cast::<c_void>(),
            )
        })
    }

    fn read_from(&mut self, mut input: impl Read) -> Result<usize> {
        input
            .read_to_end(&mut self.source_mut().data)
            .map_err(|_| Error::Io)
    }

    pub fn push(&mut self, bytes: &[u8]) {
        self.compact();
        self.source_mut().data.extend_from_slice(bytes);
    }

    #[cfg(test)]
    pub(crate) fn buffered(&self) -> usize {
        let source = self.source();
        source.data.len() - source.pos
    }

    pub fn ready_available(&self) -> bool {
        ready_end(&self.source().data).is_some()
    }

    pub fn ready(&mut self) -> Result<&mut Terminal<H>> {
        let mut raw = ptr::null_mut();
        let result = unsafe { sys::ghostty_snapshot_decoder_ready(self.raw, &raw mut raw) };
        check(result)?;
        let source = self.source_mut();
        source.next_record = source.pos;
        // SAFETY: on success raw is a caller-owned terminal.
        unsafe { self.adopt(raw) };
        self.begin_scrollback_budget()?;
        Ok(self.terminal.as_mut().expect("adopted"))
    }

    pub fn next_page(&mut self) -> Result<Step> {
        self.refuse_replaced_terminal()?;
        if self.terminal.is_none() {
            return Err(Error::InvalidValue);
        }
        if self.finished {
            return Ok(Step::Finished);
        }
        let source = self.source();
        let Some(end) = step_end(&source.data, source.next_record) else {
            return Ok(Step::NeedMore);
        };
        let has_page = self.step_next()?;
        self.source_mut().next_record = end;
        if !has_page {
            self.finished = true;
            self.restore_scrollback_budget()?;
            return Ok(Step::Finished);
        }
        Ok(Step::Page)
    }

    pub fn drain_pages(&mut self) -> Result<()> {
        while self.next_page()? == Step::Page {}
        Ok(())
    }

    fn finish(mut self) -> Result<Terminal<H>> {
        while self.step_next()? {}
        self.restore_scrollback_budget()?;
        Ok(self.into_terminal().expect("ready"))
    }

    fn step_next(&mut self) -> Result<bool> {
        let before = match (self.declared_scrollback, self.original_terminal.as_ref()) {
            (Some(_), Some(owner)) => owner.primary_resident_bytes()?,
            _ => 0,
        };
        let result = unsafe { sys::ghostty_snapshot_decoder_next(self.raw) };
        if result == sys::GHOSTTY_NO_VALUE {
            return Ok(false);
        }
        check(result)?;
        if self.declared_scrollback.is_some()
            && let Some(owner) = self.original_terminal.as_ref()
        {
            let after = owner.primary_resident_bytes()?;
            let delta = after.saturating_sub(before);
            if delta > 0 {
                self.history_pages += 1;
                self.restored_bytes = self.restored_bytes.saturating_add(delta);
            }
        }
        Ok(true)
    }

    pub fn terminal(&mut self) -> Option<&mut Terminal<H>> {
        self.terminal.as_mut()
    }

    pub fn into_terminal(mut self) -> std::result::Result<Terminal<H>, NoTerminal> {
        if self.refuse_replaced_terminal().is_err() {
            return Err(NoTerminal::Replaced);
        }
        let _ = self.restore_scrollback_budget();
        self.terminal.take().ok_or(NoTerminal::BeforeReady)
    }

    fn begin_scrollback_budget(&mut self) -> Result<()> {
        let Some(owner) = self.original_terminal.as_mut() else {
            return Ok(());
        };
        if let Some(declared) = owner.scrollback_max_bytes()?
            && declared > 0
        {
            self.declared_scrollback = Some(declared);
            self.restored_bytes = owner.primary_resident_bytes()?;
            owner.set_scrollback_max_bytes(usize::MAX)?;
        }
        Ok(())
    }

    fn restore_scrollback_budget(&mut self) -> Result<()> {
        let Some(declared) = self.declared_scrollback.take() else {
            return Ok(());
        };
        let Some(owner) = self.original_terminal.as_mut() else {
            return Ok(());
        };
        let budget = if self.history_pages > 0 {
            declared.max(self.restored_bytes).min(usize::MAX - 1)
        } else {
            declared
        };
        owner.set_scrollback_max_bytes(budget)
    }

    fn compact(&mut self) {
        let source = self.source_mut();
        source.data.drain(..source.next_record);
        source.pos -= source.next_record;
        source.next_record = 0;
    }
}

impl<H: Handler> Drop for Decoder<H> {
    fn drop(&mut self) {
        // SAFETY: raw was created by decoder_new and is freed once, before
        // the terminal it borrows (dropped after this) and the source.
        unsafe {
            sys::ghostty_snapshot_decoder_free(self.raw);
            drop(Box::from_raw(self.source));
        }
    }
}

pub fn decode(input: impl Read) -> Result<Terminal> {
    let mut decoder = Decoder::new()?;
    decoder.read_from(input)?;
    decoder.ready()?;
    decoder.finish()
}

/// Restore the visible logical lines. A line wrapping onto the screen
/// from above requires decoding the rest of the snapshot.
pub fn decode_screen(mut input: impl Read) -> Result<Terminal> {
    let mut decoder = Decoder::new()?;
    while !decoder.ready_available() {
        let chunk = decoder.source().data.len().max(16 * 1024);
        if decoder.read_from(input.by_ref().take(chunk as u64))? == 0 {
            return Err(Error::InvalidValue);
        }
    }
    let term = decoder.ready()?;
    if term.row_continues(term.screen_top()?)? {
        decoder.read_from(input)?;
        return decoder.finish();
    }
    Ok(decoder.into_terminal().expect("ready"))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn kitty_images_in_history_stream_at_any_split() {
        let mut term = Terminal::new(20, 5).unwrap();
        term.set_scrollback_max_bytes(10 * 1024 * 1024).unwrap();
        let image = b"\x1b_Gf=24,s=1,v=1,a=T,t=d;AAAA\x1b\\";
        for _ in 0..2 {
            term.vt_write(&b"line\r\n".repeat(3000));
            term.vt_write(image);
        }
        term.vt_write(&b"line\r\n".repeat(3000));
        let bytes = encode(&term).unwrap();
        let mut tags = Vec::new();
        let mut pos = ENVELOPE_LEN;
        while let Some((tag, end)) = record_at(&bytes, pos) {
            tags.push(tag);
            pos = end;
        }
        assert!(tags.contains(&TAG_KITTY_IMAGE_PAYLOAD), "{tags:?}");
        assert!(tags.contains(&TAG_KITTY_IMAGE_PAGE_PLACEMENTS), "{tags:?}");

        for chunk in [1, 7, 4096] {
            let mut decoder = Decoder::new().unwrap();
            for piece in bytes.chunks(chunk) {
                decoder.push(piece);
                if decoder.terminal().is_none() && decoder.ready_available() {
                    decoder.ready().unwrap();
                }
                if decoder.terminal().is_some() {
                    decoder.drain_pages().unwrap();
                }
            }
            assert!(decoder.finished(), "chunk {chunk}");
            assert_eq!(decoder.buffered(), 0, "chunk {chunk}");
            let restored = decoder.into_terminal().unwrap();
            assert_eq!(
                restored.scrollback_rows().unwrap(),
                term.scrollback_rows().unwrap(),
                "chunk {chunk}"
            );
        }
    }

    #[test]
    fn pages_stay_in_place_until_the_next_received_chunk() {
        let mut term = Terminal::new(80, 24).unwrap();
        term.set_scrollback_max_bytes(10 * 1024 * 1024).unwrap();
        term.vt_write(&b"a line of history\r\n".repeat(5000));
        let bytes = encode(&term).unwrap();
        let split = bytes.len() - 5;
        let mut decoder = Decoder::new().unwrap();
        decoder.push(&bytes[..split]);
        assert!(decoder.ready_available());
        decoder.ready().unwrap();
        assert_eq!(decoder.source().data.len(), split);
        let mut pages = 0;
        let mut before = decoder.source().next_record;
        while decoder.next_page().unwrap() == Step::Page {
            assert!(decoder.source().next_record > before);
            before = decoder.source().next_record;
            assert_eq!(decoder.source().data.len(), split);
            pages += 1;
        }
        assert!(pages > 1);
        assert!(!decoder.finished());
        let tail = decoder.source().data[decoder.source().next_record..].to_vec();
        decoder.push(&bytes[split..]);
        assert_eq!(decoder.source().next_record, 0);
        assert_eq!(&decoder.source().data[..tail.len()], tail);
        assert_eq!(
            decoder.next_page().unwrap(),
            Step::Page,
            "waited for FINISH's header"
        );
        assert_eq!(decoder.next_page().unwrap(), Step::Finished);
        assert!(decoder.finished());
        assert_eq!(decoder.buffered(), 0);
        let restored = decoder.into_terminal().unwrap();
        assert_eq!(
            restored.scrollback_rows().unwrap(),
            term.scrollback_rows().unwrap()
        );
        let options = crate::formatter::Options {
            unwrap: true,
            trim: true,
            ..Default::default()
        };
        assert_eq!(
            crate::formatter::format(&restored, options).unwrap(),
            crate::formatter::format(&term, options).unwrap()
        );
    }

    #[test]
    fn scrollback_budget_preserves_disabled_unlimited_and_finite_limits() {
        let mut disabled = Terminal::new(20, 5).unwrap();
        disabled.set_scrollback_max_bytes(0).unwrap();
        disabled.vt_write(b"no history\r\n");
        let disabled_bytes = encode(&disabled).unwrap();
        assert_eq!(
            decode(disabled_bytes.as_slice())
                .unwrap()
                .scrollback_max_bytes()
                .unwrap(),
            Some(0)
        );

        let mut unlimited = Terminal::new(20, 5).unwrap();
        unlimited.set_scrollback_max_bytes(usize::MAX).unwrap();
        unlimited.vt_write(&b"line\r\n".repeat(3000));
        let unlimited_bytes = encode(&unlimited).unwrap();
        assert_eq!(
            decode(unlimited_bytes.as_slice())
                .unwrap()
                .scrollback_max_bytes()
                .unwrap(),
            None
        );

        let mut tiny_no_history = Terminal::new(20, 5).unwrap();
        tiny_no_history.set_scrollback_max_bytes(10_000).unwrap();
        tiny_no_history.vt_write(b"hello");
        let tiny_bytes = encode(&tiny_no_history).unwrap();
        assert_eq!(
            decode(tiny_bytes.as_slice())
                .unwrap()
                .scrollback_max_bytes()
                .unwrap(),
            Some(10_000)
        );

        let mut bounded = Terminal::new(80, 24).unwrap();
        let limit = 10 * 1024 * 1024;
        bounded.set_scrollback_max_bytes(limit).unwrap();
        bounded.vt_write(&b"history\r\n".repeat(5000));
        let bounded_bytes = encode(&bounded).unwrap();
        assert_eq!(
            decode(bounded_bytes.as_slice())
                .unwrap()
                .scrollback_max_bytes()
                .unwrap(),
            Some(limit)
        );

        let mut decoder = Decoder::new().unwrap();
        decoder.push(&bounded_bytes);
        let term = decoder.ready().unwrap();
        assert_eq!(term.scrollback_max_bytes().unwrap(), None);
        term.vt_write(&b"live\r\n".repeat(40_000));
        decoder.drain_pages().unwrap();
        let restored = decoder.into_terminal().unwrap();
        assert_eq!(restored.scrollback_max_bytes().unwrap(), Some(limit));

        let ready = ready_end(&bounded_bytes).unwrap();
        let mut partial = Decoder::new().unwrap();
        partial.push(&bounded_bytes[..ready]);
        partial.ready().unwrap();
        let abandoned = partial.into_terminal().unwrap();
        assert_eq!(abandoned.scrollback_max_bytes().unwrap(), Some(limit));
    }
}
