mod activity;

use std::future::Future;
use std::io::Write;
use std::pin::Pin;
use std::time::Duration;

use client::expect::Expect;
use client::vt::{self, Scan};
use client::{Action, Attachment, Connection, Endpoint, Error, Frame};
use ghostty_vt::Terminal;
use ghostty_vt::formatter::{self, Format, Region, VtExtras};
use proto::{
    Closed, ClosedReason, Exit, FrameType, Open, Session, Size, SizePolicy, Viewport,
    ViewportIntent,
};
use rustix::termios::{self, OptionalActions, Termios};
use tokio::io::AsyncReadExt;
use tokio::signal::unix::{SignalKind, signal};
use tokio::time::Instant;

pub struct Options {
    pub endpoint: Endpoint,
    pub session: String,
    pub read_only: bool,
    pub detach_key: u8,
}

pub fn parse_key(spec: &str) -> Option<u8> {
    let key = match spec.as_bytes() {
        [b'C', b'-', c] | [b'^', c] => *c,
        _ => return None,
    };
    (key.is_ascii_alphabetic() || b"@[\\]^_?".contains(&key))
        .then(|| key.to_ascii_uppercase() ^ 0x40)
}

fn kitty_ctrl_codepoint(byte: u8) -> u32 {
    u32::from(match byte {
        1..=26 => byte + 96,
        0x1b..=0x1f => byte + 64,
        0x7f => b'?',
        0 => b' ',
        other => other,
    })
}

const KITTY_CTRL: u32 = 4;

fn clip_window(rows: u16, clip_rows: u16, cursor_row: u16) -> u16 {
    let bottom = rows - clip_rows;
    if cursor_row >= bottom {
        bottom
    } else {
        (cursor_row + 1).saturating_sub(clip_rows)
    }
}

const KEY_TIMEOUT: Duration = Duration::from_millis(25);
const REPAINT: Duration = Duration::from_millis(16);
const CHANNEL: u32 = 1;

const SGR_RESET: &[u8] = b"\x1b[0m";
const ALTERNATE_SCREEN_OFF: &[u8] = b"\x1b[?1049l";
const MOUSE_CLICKS_OFF: &[u8] = b"\x1b[?1000l";
const MOUSE_DRAG_OFF: &[u8] = b"\x1b[?1002l";
const MOUSE_MOTION_OFF: &[u8] = b"\x1b[?1003l";
const MOUSE_UTF8_OFF: &[u8] = b"\x1b[?1005l";
const MOUSE_URXVT_OFF: &[u8] = b"\x1b[?1015l";
const MOUSE_SGR_OFF: &[u8] = b"\x1b[?1006l";
const BRACKETED_PASTE_OFF: &[u8] = b"\x1b[?2004l";
const FOCUS_EVENTS_OFF: &[u8] = b"\x1b[?1004l";
const MODIFY_OTHER_KEYS_OFF: &[u8] = b"\x1b[>4;0m";
const KITTY_KEYS_POP: &[u8] = b"\x1b[<u";
const KITTY_KEYS_OFF: &[u8] = b"\x1b[=0;1u";
const CURSOR_KEYS_NORMAL: &[u8] = b"\x1b[?1l";
const KEYPAD_NORMAL: &[u8] = b"\x1b>";
const SCROLL_REGION_RESET: &[u8] = b"\x1b[r";
const ORIGIN_MODE_OFF: &[u8] = b"\x1b[?6l";
const AUTOWRAP_ON: &[u8] = b"\x1b[?7h";
const CURSOR_STYLE_DEFAULT: &[u8] = b"\x1b[0 q";
const SYNCHRONIZED_OUTPUT_OFF: &[u8] = b"\x1b[?2026l";

const RESET_MODES: [&[u8]; 20] = [
    SGR_RESET,
    ALTERNATE_SCREEN_OFF,
    MOUSE_CLICKS_OFF,
    MOUSE_DRAG_OFF,
    MOUSE_MOTION_OFF,
    MOUSE_UTF8_OFF,
    MOUSE_URXVT_OFF,
    MOUSE_SGR_OFF,
    BRACKETED_PASTE_OFF,
    FOCUS_EVENTS_OFF,
    MODIFY_OTHER_KEYS_OFF,
    KITTY_KEYS_POP,
    KITTY_KEYS_OFF,
    CURSOR_KEYS_NORMAL,
    KEYPAD_NORMAL,
    SCROLL_REGION_RESET,
    ORIGIN_MODE_OFF,
    AUTOWRAP_ON,
    CURSOR_STYLE_DEFAULT,
    SYNCHRONIZED_OUTPUT_OFF,
];
const HIDE_CURSOR: &[u8] = b"\x1b[?25l";
const SHOW_CURSOR: &[u8] = b"\x1b[?25h";

struct Raw {
    original: Termios,
}

impl Raw {
    fn enter() -> std::io::Result<Self> {
        let stdin = std::io::stdin();
        let original = termios::tcgetattr(&stdin)?;
        let mut raw = original.clone();
        raw.make_raw();
        termios::tcsetattr(&stdin, OptionalActions::Now, &raw)?;
        Ok(Raw { original })
    }
}

impl Drop for Raw {
    fn drop(&mut self) {
        let _ = termios::tcsetattr(std::io::stdin(), OptionalActions::Now, &self.original);
    }
}

fn outer_size() -> Size {
    let ws = termios::tcgetwinsize(std::io::stdout()).ok();
    let (cols, rows) = ws.map_or((80, 24), |w| (w.ws_col.max(1), w.ws_row.max(1)));
    let cell = |pixels: u16, cells: u16| (pixels > 0).then(|| u32::from(pixels / cells));
    Size {
        cols,
        rows,
        cell_width: ws.and_then(|w| cell(w.ws_xpixel, cols)),
        cell_height: ws.and_then(|w| cell(w.ws_ypixel, rows)),
    }
}

fn write_out(bytes: &[u8]) {
    let mut out = std::io::stdout().lock();
    let _ = out.write_all(bytes);
    let _ = out.flush();
}

struct Shell {
    opts: Options,
    outer: Size,
    disconnected_at: Option<Size>,
    activity: activity::Activity,
    repaint_at: Option<Instant>,
    pending: Vec<u8>,
    keys_at: Option<Instant>,
    armed: Option<Vec<u8>>,
    reopen: bool,
}

enum Outcome {
    Shortcut,
    Detached,
    Exited(Exit),
    Restored,
    Closed(Closed),
    Failed(String),
}

impl Outcome {
    fn report(self) -> (String, i32) {
        match self {
            Outcome::Shortcut | Outcome::Detached => ("detached".to_string(), 0),
            Outcome::Exited(Exit::Code { code }) => (
                format!("session exited with code {code}"),
                i32::from(code != 0),
            ),
            Outcome::Exited(Exit::Signal { signal }) => {
                (format!("session killed by SIG{signal}"), 1)
            }
            Outcome::Restored => (
                "session restored from a previous server; no process".to_string(),
                0,
            ),
            Outcome::Closed(Closed {
                reason: ClosedReason::Removed,
                ..
            }) => ("session removed".to_string(), 0),
            Outcome::Closed(Closed {
                reason: ClosedReason::Detached,
                message,
            }) => (
                match message {
                    Some(message) => format!("detached by another client: {message}"),
                    None => "detached by another client".to_string(),
                },
                0,
            ),
            Outcome::Closed(Closed { reason, .. }) => (format!("closed: {reason}"), 0),
            Outcome::Failed(message) => (message, 1),
        }
    }
}

enum Keys {
    Send(Vec<u8>),
    Detach(Vec<u8>),
}

impl Shell {
    fn new(opts: Options, outer: Size) -> Self {
        Shell {
            opts,
            outer,
            disconnected_at: None,
            activity: activity::Activity::default(),
            repaint_at: None,
            pending: Vec::new(),
            keys_at: None,
            armed: None,
            reopen: false,
        }
    }

    fn attached(&mut self, link: &Link, session: Option<&Session>) {
        if let Some(previous) = self.disconnected_at.take()
            && let Link::Up { conn, .. } = link
            && !self.opts.read_only
            && active_size(conn)
            && let Some(session) = session
            && session.status == proto::Status::Running
            && (previous != self.outer || session.size.policy != SizePolicy::Latest)
        {
            let _ = report(conn, self.outer, Some(ViewportIntent::Follow));
        }
    }

    fn window_change(&self, link: &Link) {
        if let (false, Link::Up { conn, .. }) = (self.opts.read_only, link) {
            let intent = active_size(conn).then_some(ViewportIntent::Follow);
            if intent.is_none() || self.disconnected_at.is_none() {
                let _ = report(conn, self.outer, intent);
            }
        }
    }

    fn input(&mut self, link: &Link, bytes: &[u8]) {
        if let (false, false, Link::Up { conn, .. }) = (bytes.is_empty(), self.opts.read_only, link)
        {
            if active_size(conn)
                && self.activity.typed(bytes)
                && report(conn, self.outer, Some(ViewportIntent::Claim)).is_err()
            {
                return;
            }
            let _ = conn.send(FrameType::Input, CHANNEL, bytes);
        }
    }

    fn update_passthrough(&self, term: &mut Terminal<Expect>) -> bool {
        let same = (term.cols(), term.rows()) == (self.outer.cols, self.outer.rows);
        term.handler_mut().passthrough = same;
        same
    }

    fn paint(&mut self, term: Option<&mut Terminal<Expect>>) {
        self.repaint_at = None;
        let outer = self.outer;
        let Some(term) = term else {
            return;
        };
        self.update_passthrough(term);
        let (cols, rows) = (term.cols(), term.rows());
        let cursor = term.cursor();
        let clip = (outer.cols.min(cols), outer.rows.min(rows));
        let screen_row = clip_window(rows, clip.1, cursor.row);
        let painted = formatter::format(
            term,
            formatter::Options {
                format: Format::Vt(VtExtras {
                    cursor: true,
                    style: true,
                    hyperlink: true,
                    modes: true,
                    keyboard: true,
                }),
                region: Region::Clip {
                    screen_row,
                    cols: clip.0,
                    rows: clip.1,
                },
                ..Default::default()
            },
        );
        let visible = term.mode(25).unwrap_or(true) && cursor.col < clip.0;
        let mut out = [HIDE_CURSOR, &RESET_MODES.concat(), b"\x1b[H\x1b[2J"].concat();
        if let Ok(painted) = painted {
            out.extend_from_slice(&painted);
        }
        out.extend_from_slice(
            format!("\x1b[{};{}H", cursor.row - screen_row + 1, cursor.col + 1).as_bytes(),
        );
        if visible {
            out.extend_from_slice(SHOW_CURSOR);
        }
        write_out(&out);
    }

    fn apply(
        &mut self,
        action: Action,
        term: Option<&mut Terminal<Expect>>,
        session: Option<&Session>,
    ) -> Option<Outcome> {
        match action {
            Action::Screen => {
                self.paint(term);
                match session {
                    Some(s) if s.status == proto::Status::Restored => {
                        return Some(Outcome::Restored);
                    }
                    Some(s) if s.status == proto::Status::Exited => {
                        if let Some(exit) = s.exit.clone() {
                            return Some(Outcome::Exited(exit));
                        }
                    }
                    _ => {}
                }
            }
            Action::Output(bytes) => {
                if term.is_some_and(|t| t.handler().passthrough && self.update_passthrough(t)) {
                    write_out(&bytes);
                } else if self.repaint_at.is_none() {
                    self.repaint_at = Some(Instant::now() + REPAINT);
                }
            }
            Action::Resized { .. } => self.paint(term),
            Action::Gap(_) => {}
            Action::Exited(exit) => {
                if self.repaint_at.is_some() {
                    self.paint(term);
                }
                return Some(Outcome::Exited(exit));
            }
            Action::Closed(closed) => return Some(Outcome::Closed(closed)),
            Action::Refused(_) => write_out(b"\x07"),
            Action::Ended(error) if error.code == proto::ErrorCode::TooSlow => self.reopen = true,
            Action::Ended(error) => return Some(Outcome::Failed(Error::Server(error).to_string())),
        }
        None
    }

    fn is_prefix(&self, unit: &[u8]) -> bool {
        unit == [self.opts.detach_key]
            || vt::kitty_key(unit)
                == Some(vt::KittyKey {
                    code: kitty_ctrl_codepoint(self.opts.detach_key),
                    mods: KITTY_CTRL,
                })
    }

    fn keys(&mut self, flush: bool, mut term: Option<&mut Terminal<Expect>>) -> Keys {
        let strings = term
            .as_deref_mut()
            .is_some_and(|t| t.handler_mut().expects_string());
        let complete = if flush {
            self.pending.len()
        } else {
            vt::complete_prefix(&self.pending, strings)
        };
        let bytes: Vec<u8> = self.pending.drain(..complete).collect();
        self.keys_at = if self.pending.is_empty() {
            None
        } else {
            self.keys_at.or_else(|| Some(Instant::now() + KEY_TIMEOUT))
        };
        let bytes = match term {
            Some(term) => term.handler_mut().filter(&bytes),
            None => bytes,
        };
        let mut out = Vec::with_capacity(bytes.len());
        let mut pos = 0;
        while pos < bytes.len() {
            let len = match vt::scan(&bytes[pos..], strings) {
                Scan::Sequence(n) => n,
                Scan::Plain(_) => 1,
                Scan::Incomplete => bytes.len() - pos,
            };
            let unit = &bytes[pos..pos + len];
            pos += len;
            match self.armed.take() {
                Some(mut prefix) => {
                    if vt::kitty_release(unit) {
                        prefix.extend_from_slice(unit);
                        self.armed = Some(prefix);
                        continue;
                    }
                    if unit == b"d"
                        || vt::kitty_key(unit)
                            == Some(vt::KittyKey {
                                code: u32::from(b'd'),
                                mods: 0,
                            })
                    {
                        return Keys::Detach(out);
                    }
                    if !self.is_prefix(unit) {
                        out.extend_from_slice(&prefix);
                    }
                    out.extend_from_slice(unit);
                }
                None if self.is_prefix(unit) => self.armed = Some(unit.to_vec()),
                None => out.extend_from_slice(unit),
            }
        }
        Keys::Send(out)
    }
}

type Connecting = Pin<Box<dyn Future<Output = Result<Connection, Error>> + Send>>;

fn reconnect(endpoint: Endpoint) -> Connecting {
    Box::pin(async move {
        let mut backoff = Duration::from_millis(250);
        loop {
            tokio::time::sleep(backoff).await;
            backoff = (backoff * 2).min(Duration::from_secs(5));
            match crate::connect(&endpoint).await {
                Ok(conn) => return Ok(conn),
                Err(err @ (Error::Server(_) | Error::Protocol(_))) => return Err(err),
                Err(_) => {}
            }
        }
    })
}

enum Link {
    Up {
        conn: Box<Connection>,
        frames: client::Receiver<Frame>,
    },
    Down(Connecting),
}

enum LinkEvent {
    Frame(Frame),
    Lost(Option<Error>),
    Connected(Box<Connection>),
    Refused(Error),
}

impl Link {
    async fn next(&mut self) -> LinkEvent {
        match self {
            Link::Up { conn, frames } => match frames.recv().await {
                Some(frame) => LinkEvent::Frame(frame),
                None => LinkEvent::Lost(conn.ended()),
            },
            Link::Down(connecting) => match connecting.await {
                Ok(conn) => LinkEvent::Connected(Box::new(conn)),
                Err(err) => LinkEvent::Refused(err),
            },
        }
    }

    async fn close(&mut self, mut interrupted: impl Future<Output = ()> + Unpin) {
        let Link::Up { conn, frames } = self else {
            return;
        };
        if conn.send(FrameType::Close, CHANNEL, &[]).is_err() {
            return;
        }
        let deadline = tokio::time::sleep(Duration::from_millis(500));
        tokio::pin!(deadline);
        loop {
            tokio::select! {
                biased;
                () = &mut deadline => break,
                () = &mut interrupted => break,
                frame = frames.recv() => match frame.map(|f| f.header.frame_type) {
                    None | Some(FrameType::Exited) => break,
                    _ => {}
                }
            }
        }
    }
}

fn interrupts() -> std::io::Result<impl Future<Output = ()>> {
    let mut term_signal = signal(SignalKind::terminate())?;
    let mut int_signal = signal(SignalKind::interrupt())?;
    let mut hup_signal = signal(SignalKind::hangup())?;
    let mut quit_signal = signal(SignalKind::quit())?;
    Ok(async move {
        tokio::select! {
            _ = term_signal.recv() => {},
            _ = int_signal.recv() => {},
            _ = hup_signal.recv() => {},
            _ = quit_signal.recv() => {},
        }
    })
}

fn active_size(conn: &Connection) -> bool {
    conn.welcome
        .capabilities
        .iter()
        .any(|cap| cap == proto::ACTIVE_SIZE)
}

fn report(conn: &Connection, size: Size, intent: Option<ViewportIntent>) -> Result<(), Error> {
    conn.send_json(
        FrameType::Viewport,
        CHANNEL,
        &Viewport {
            size,
            intent,
            profile: None,
        },
    )
}

fn open(
    automatic: bool,
    shell: &Shell,
    attachment: &mut Attachment<Expect>,
    conn: &Connection,
) -> Result<client::Receiver<Frame>, Error> {
    let resume = attachment.open(&conn.welcome);
    conn.open(
        CHANNEL,
        &Open {
            session: shell.opts.session.clone(),
            read_only: shell.opts.read_only,
            viewport: (!(shell.opts.read_only || automatic && active_size(conn)))
                .then_some(shell.outer),
            profile: None,
            resume,
        },
    )
}

pub async fn run(opts: Options, conn: Connection) -> Result<i32, Error> {
    let raw = Raw::enter()?;
    let mut shell = Shell::new(opts, outer_size());
    let mut attachment = Attachment::new();
    let frames = open(false, &shell, &mut attachment, &conn)?;
    let mut link = Link::Up {
        conn: Box::new(conn),
        frames,
    };
    let mut stdin = tokio::io::stdin();
    let mut buf = vec![0u8; 4096];
    let mut winch = signal(SignalKind::window_change())?;
    let mut interrupted = std::pin::pin!(interrupts()?);

    let outcome = loop {
        let far = Instant::now() + Duration::from_secs(3600);
        let keys_at = shell.keys_at.unwrap_or(far);
        let repaint_at = shell.repaint_at.unwrap_or(far);
        let keys = tokio::select! {
            event = link.next() => match event {
                LinkEvent::Frame(frame) => {
                    let attached = frame.header.frame_type == FrameType::Attached;
                    let mut outcome = None;
                    match attachment.handle(frame, &mut |action, term, session| {
                        outcome = shell.apply(action, term, session);
                    }) {
                        Ok(()) => {
                            if let Some(outcome) = outcome {
                                break outcome;
                            }
                        }
                        Err(Error::Desync(_)) => shell.reopen = true,
                        Err(err) => break Outcome::Failed(err.to_string()),
                    }
                    if shell.reopen {
                        shell.reopen = false;
                        attachment = Attachment::new();
                        shell.disconnected_at.get_or_insert(shell.outer);
                        link = Link::Down(reconnect(shell.opts.endpoint.clone()));
                    } else if attached {
                        shell.attached(&link, attachment.session.as_ref());
                    }
                    continue;
                }
                LinkEvent::Lost(Some(err @ (Error::Server(_) | Error::Protocol(_)))) => {
                    break Outcome::Failed(err.to_string());
                }
                LinkEvent::Lost(_) => {
                    shell.disconnected_at.get_or_insert(shell.outer);
                    link = Link::Down(reconnect(shell.opts.endpoint.clone()));
                    continue;
                }
                LinkEvent::Refused(err) => break Outcome::Failed(err.to_string()),
                LinkEvent::Connected(conn) => {
                    shell.outer = outer_size();
                    shell.activity = activity::Activity::default();
                    link = match open(true, &shell, &mut attachment, &conn) {
                        Ok(frames) => Link::Up { conn, frames },
                        Err(_) => Link::Down(reconnect(shell.opts.endpoint.clone())),
                    };
                    continue;
                }
            },
            read = stdin.read(&mut buf) => match read {
                Ok(0) | Err(_) => break Outcome::Detached,
                Ok(n) => {
                    shell.pending.extend_from_slice(&buf[..n]);
                    shell.keys(false, attachment.term())
                }
            },
            () = tokio::time::sleep_until(keys_at) => shell.keys(true, attachment.term()),
            () = tokio::time::sleep_until(repaint_at) => {
                shell.paint(attachment.term());
                continue;
            },
            _ = winch.recv() => {
                shell.outer = outer_size();
                shell.window_change(&link);
                shell.paint(attachment.term());
                continue;
            },
            () = &mut interrupted => break Outcome::Detached,
        };
        let (bytes, detach) = match keys {
            Keys::Send(bytes) => (bytes, false),
            Keys::Detach(bytes) => (bytes, true),
        };
        shell.input(&link, &bytes);
        if detach {
            break Outcome::Shortcut;
        }
    };
    write_out(&[&RESET_MODES.concat(), SHOW_CURSOR].concat());
    drop(raw);
    if matches!(outcome, Outcome::Shortcut) && !shell.opts.read_only {
        link.close(interrupted).await;
    }
    let (message, code) = outcome.report();
    eprintln!("\r\n[clankermux: {message}]");
    Ok(code)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn shell(detach_key: u8) -> Shell {
        Shell::new(
            Options {
                endpoint: Endpoint::Unix(std::path::PathBuf::new()),
                session: String::new(),
                read_only: false,
                detach_key,
            },
            Size {
                cols: 80,
                rows: 24,
                cell_width: None,
                cell_height: None,
            },
        )
    }

    fn feed(shell: &mut Shell, bytes: &[u8]) -> Option<Vec<u8>> {
        shell.pending.extend_from_slice(bytes);
        match shell.keys(false, None) {
            Keys::Send(out) => Some(out),
            Keys::Detach(_) => None,
        }
    }

    #[test]
    fn detaching_preserves_the_same_bytes_at_each_read_boundary() {
        let before = b"text\x1cx";
        for shortcut in [b"\x1cd".as_slice(), b"\x1b[92;5u\x1b[92;5:3u\x1b[100u"] {
            let input = [before, shortcut, b"after"].concat();
            for split in 0..before.len() + shortcut.len() {
                let mut shell = shell(28);
                let mut sent = feed(&mut shell, &input[..split]).unwrap();
                shell.pending.extend_from_slice(&input[split..]);
                match shell.keys(false, None) {
                    Keys::Detach(bytes) => sent.extend(bytes),
                    Keys::Send(_) => panic!("expected detach at {split}"),
                }
                assert_eq!(sent, before, "split at {split}");
                assert!(shell.armed.is_none());
            }
        }
    }

    #[test]
    fn the_prefix_is_recognised_raw_and_kitty_encoded() {
        let mut s = shell(0x1c);
        assert_eq!(feed(&mut s, b"a\x1c"), Some(b"a".to_vec()));
        assert_eq!(
            feed(&mut s, b"\x1c"),
            Some(b"\x1c".to_vec()),
            "twice sends once"
        );
        assert_eq!(
            feed(&mut s, b"\x1cx"),
            Some(b"\x1cx".to_vec()),
            "other keys follow"
        );
        assert_eq!(
            feed(&mut s, b"\x1b[92;5u"),
            Some(vec![]),
            "ctrl+\\ under kitty arms"
        );
        assert_eq!(feed(&mut s, b"\x1b[100u"), None, "kitty d detaches");
        let mut s = shell(0x1c);
        assert_eq!(feed(&mut s, b"\x1b[92;5u"), Some(vec![]));
        assert_eq!(feed(&mut s, b"\x1b[92;5:3u"), Some(vec![]), "still armed");
        assert_eq!(feed(&mut s, b"\x1b[100u"), None);
        let mut s = shell(0x1c);
        assert_eq!(feed(&mut s, b"\x1b[92;5u\x1b[92;5:3u"), Some(vec![]));
        assert_eq!(
            feed(&mut s, b"\x1b[120u"),
            Some(b"\x1b[92;5u\x1b[92;5:3u\x1b[120u".to_vec())
        );
        let mut s = shell(0x1c);
        assert_eq!(feed(&mut s, b"\x1b[92;69u"), Some(vec![]));
        assert_eq!(feed(&mut s, b"\x1b[100;;100u"), None);
        let mut s = shell(0x1c);
        assert_eq!(
            feed(&mut s, b"\x1b[97;1:3u"),
            Some(b"\x1b[97;1:3u".to_vec()),
            "other releases pass"
        );
        let mut s = shell(0x1c);
        assert_eq!(
            feed(&mut s, b"\x1b[92;3u"),
            Some(b"\x1b[92;3u".to_vec()),
            "alt+\\ is not the prefix"
        );
        assert_eq!(feed(&mut s, b"\x1cd"), None);
    }

    #[test]
    fn the_clip_window_is_the_bottom_unless_the_cursor_is_above_it() {
        assert_eq!(clip_window(40, 24, 39), 16);
        assert_eq!(
            clip_window(40, 24, 16),
            16,
            "cursor on the window's top row"
        );
        assert_eq!(
            clip_window(40, 24, 15),
            0,
            "just above: the window ends at the cursor"
        );
        assert_eq!(clip_window(40, 24, 30), 16, "mid-window keeps the bottom");
        assert_eq!(clip_window(24, 24, 5), 0);
        assert_eq!(clip_window(60, 24, 40), 36);
        assert_eq!(clip_window(60, 24, 30), 7);
    }
}
