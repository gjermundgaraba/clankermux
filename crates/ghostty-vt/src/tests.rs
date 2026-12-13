use std::num::NonZeroU32;

use crate::formatter::{self, Format, Options, Region, VtExtras};
use crate::snapshot;
use crate::*;

fn plain(term: &Term) -> String {
    String::from_utf8(formatter::format(term, Options::default()).unwrap()).unwrap()
}

#[test]
fn writes_and_formats() {
    let mut term = Terminal::new(10, 3).unwrap();
    term.vt_write(b"hello\r\nworld");
    assert_eq!(plain(&term).trim_end(), "hello\nworld");
    assert_eq!(term.cursor(), CursorPosition { col: 5, row: 1 });
    assert_eq!((term.cols(), term.rows()), (10, 3));
}

fn filled(rows: usize) -> Terminal {
    let mut term = Terminal::new(20, 4).unwrap();
    for i in 0..rows {
        term.vt_write(format!("row {i}\r\n").as_bytes());
    }
    term
}

#[test]
fn formats_a_tail_of_rows() {
    let mut term = Terminal::new(10, 3).unwrap();
    for i in 1..=6 {
        term.vt_write(format!("line{i}\r\n").as_bytes());
    }
    assert_eq!(term.scrollback_rows().unwrap(), 4);
    let trimmed = |region| {
        String::from_utf8(
            formatter::format(
                &term,
                Options {
                    trim: true,
                    region,
                    ..Default::default()
                },
            )
            .unwrap(),
        )
        .unwrap()
    };
    let tail = |start_row| trimmed(Region::FromRow(ScrollbackRow(start_row)));
    assert_eq!(tail(4), "line5\nline6");
    assert_eq!(tail(2), "line3\nline4\nline5\nline6");
    assert_eq!(tail(0), "line1\nline2\nline3\nline4\nline5\nline6");

    let clip = |screen_row, cols, rows| {
        trimmed(Region::Clip {
            screen_row,
            cols,
            rows,
        })
    };
    assert_eq!(clip(0, 3, 2), "lin\nlin");
    assert_eq!(clip(1, 10, 2), "line6");
    assert_eq!(clip(9, 10, 9), "", "clamped to the screen");
}

#[test]
fn vt_format_carries_modes_not_history() {
    let mut term = Terminal::new(10, 3).unwrap();
    term.vt_write(b"one\r\ntwo\r\nthree\r\nfour\x1b[?1049h\x1b[?2004halt");
    let vt = formatter::format(
        &term,
        Options {
            format: Format::Vt(VtExtras {
                modes: true,
                cursor: true,
                ..VtExtras::default()
            }),
            ..Default::default()
        },
    )
    .unwrap();
    let vt = String::from_utf8(vt).unwrap();
    assert!(vt.contains("\x1b[?1049h"), "{vt:?}");
    assert!(vt.contains("\x1b[?2004h"), "{vt:?}");
    assert!(vt.contains("alt"), "{vt:?}");
    assert!(
        !vt.contains("four"),
        "the primary screen is not formatted: {vt:?}"
    );
    assert!(term.mode(1049).unwrap(), "the alternate screen is active");
}

#[test]
fn snapshot_round_trip() {
    let mut term = filled(10);
    term.vt_write(b"\x1b]2;title\x07");
    let bytes = snapshot::encode(&term).unwrap();
    assert_eq!(&bytes[..8], b"GHOSTSNP");

    let restored = snapshot::decode(bytes.as_slice()).unwrap();
    assert_eq!(plain(&restored), plain(&term));
    assert_eq!(restored.title(), "title");
    assert_eq!(
        restored.scrollback_rows().unwrap(),
        term.scrollback_rows().unwrap()
    );
}

#[test]
fn screen_decoding_stops_at_ready_unless_a_line_wraps_out_of_history() {
    let screen = |term: &Term| {
        formatter::format(
            term,
            Options {
                region: Region::FromRow(term.history_start(0).unwrap()),
                unwrap: true,
                ..Options::default()
            },
        )
        .unwrap()
    };
    let term = filled(10_000);
    let bytes = snapshot::encode(&term).unwrap();
    let ready = snapshot::ready_end(&bytes).unwrap();
    let mut input = bytes.as_slice();
    let restored = snapshot::decode_screen(&mut input).unwrap();
    assert_eq!(screen(&restored), screen(&term));
    assert!(input.len() > bytes.len() / 2);
    let prefix = &bytes[..ready];
    assert!(snapshot::decode(prefix).is_err());
    assert_eq!(
        screen(&snapshot::decode_screen(prefix).unwrap()),
        screen(&term)
    );
    assert!(snapshot::decode_screen(&prefix[..ready - 1]).is_err());

    let mut term = Terminal::new(10, 3).unwrap();
    term.vt_write(&b"0123456789".repeat(500));
    term.vt_write(b"last");
    let bytes = snapshot::encode(&term).unwrap();
    let ready = snapshot::ready_end(&bytes).unwrap();
    assert!(snapshot::decode_screen(&bytes[..ready]).is_err());
    let restored = snapshot::decode_screen(bytes.as_slice()).unwrap();
    assert_eq!(screen(&restored), screen(&term));

    term.vt_write(b"\x1b[?1049hALT");
    let bytes = snapshot::encode(&term).unwrap();
    let ready = snapshot::ready_end(&bytes).unwrap();
    let restored = snapshot::decode_screen(&bytes[..ready]).unwrap();
    assert!(restored.alternate_screen());
    assert_eq!(screen(&restored), screen(&term));
}

fn decode_in_chunks(bytes: &[u8], chunk: usize) -> (Terminal, usize) {
    let mut decoder = snapshot::Decoder::new().unwrap();
    let mut pos = 0;
    let mut pages = 0;
    let mut ready = false;
    while pos < bytes.len() {
        let end = (pos + chunk).min(bytes.len());
        decoder.push(&bytes[pos..end]);
        pos = end;
        if !ready {
            if !decoder.ready_available() {
                continue;
            }
            decoder.ready().unwrap();
            ready = true;
        }
        while decoder.next_page().unwrap() == snapshot::Step::Page {
            pages += 1;
            decoder.terminal().unwrap().vt_write(b"\x1b]2;between\x07");
        }
    }
    assert!(
        ready && decoder.finished(),
        "chunk {chunk}: ready {ready}, finished {}",
        decoder.finished()
    );
    assert_eq!(decoder.buffered(), 0);
    (decoder.into_terminal().unwrap(), pages)
}

#[test]
fn incremental_decode_at_arbitrary_splits() {
    let term = filled(5000);
    let bytes = snapshot::encode(&term).unwrap();
    for chunk in [1, 7, 4096, bytes.len()] {
        let (restored, pages) = decode_in_chunks(&bytes, chunk);
        assert!(pages >= 1, "chunk {chunk}");
        assert_eq!(restored.title(), "between", "chunk {chunk}");
        assert_eq!(
            restored.scrollback_rows().unwrap(),
            term.scrollback_rows().unwrap(),
            "chunk {chunk}"
        );
        assert_eq!(plain(&restored), plain(&term), "chunk {chunk}");
    }
}

#[test]
fn decoder_refuses_a_replaced_terminal() {
    let bytes = snapshot::encode(&filled(5000)).unwrap();
    let mut decoder = snapshot::Decoder::new().unwrap();
    decoder.push(&bytes);
    let handed_out = decoder.ready().unwrap();
    drop(std::mem::replace(
        handed_out,
        Terminal::new(80, 24).unwrap(),
    ));
    assert_eq!(decoder.next_page(), Err(Error::InvalidValue));
    assert_eq!(
        decoder.into_terminal().err(),
        Some(snapshot::NoTerminal::Replaced)
    );
    let mut decoder = snapshot::Decoder::new().unwrap();
    decoder.push(&bytes);
    decoder.ready().unwrap();
    let mut stale = std::mem::replace(decoder.terminal().unwrap(), Terminal::new(5, 5).unwrap());
    let (cols, rows) = (stale.cols(), stale.rows());
    assert_eq!(
        decoder.into_terminal().err(),
        Some(snapshot::NoTerminal::Replaced)
    );
    stale.vt_write(b"still mine");
    assert_eq!((stale.cols(), stale.rows()), (cols, rows));
    assert!(plain(&stale).contains("still mine"));
}

#[test]
fn decoder_reports_finish_and_releases_an_unfinished_terminal() {
    let bytes = snapshot::encode(&filled(5000)).unwrap();
    let ready = snapshot::ready_end(&bytes).unwrap();
    let mut decoder = snapshot::Decoder::new().unwrap();
    decoder.push(&bytes[..ready]);
    assert!(decoder.terminal().is_none());
    assert_eq!(decoder.next_page(), Err(Error::InvalidValue));
    decoder.ready().unwrap();
    assert_eq!(decoder.next_page().unwrap(), snapshot::Step::NeedMore);
    assert!(!decoder.finished());
    let mut partial = decoder.into_terminal().unwrap();
    assert_eq!((partial.cols(), partial.rows()), (20, 4));
    partial.vt_write(b"after");
    assert!(plain(&partial).contains("after"));
    let mut decoder = snapshot::Decoder::new().unwrap();
    decoder.push(&bytes);
    decoder.ready().unwrap();
    decoder.drain_pages().unwrap();
    assert!(decoder.finished());
    assert_eq!(decoder.next_page().unwrap(), snapshot::Step::Finished);
    assert!(decoder.into_terminal().is_ok());
}

#[derive(Default)]
struct Recorder {
    pty: Vec<u8>,
    statuses: Vec<ProgramStatus>,
    prompts: Vec<SemanticPrompt>,
    titles: usize,
    exits: Vec<Option<i32>>,
    bells: usize,
    notifications: Vec<(String, String)>,
    progress: Vec<(ProgressState, Option<u8>)>,
}

impl Handler for Recorder {
    fn write_pty(&mut self, data: &[u8]) {
        self.pty.extend_from_slice(data);
    }
    fn program_status(&mut self, report: ProgramStatus) {
        self.statuses.push(report);
    }
    fn semantic_prompt(&mut self, prompt: SemanticPrompt) {
        self.prompts.push(prompt);
    }
    fn color_scheme(&mut self) -> Option<ColorScheme> {
        Some(ColorScheme::Dark)
    }
    fn size(&mut self) -> Option<SizeReport> {
        Some(SizeReport {
            cols: 80,
            rows: 24,
            cell_width: NonZeroU32::new(9),
            cell_height: NonZeroU32::new(18),
        })
    }
    fn title_changed(&mut self) {
        self.titles += 1;
    }
    fn command_end(&mut self, exit: Option<i32>) {
        self.exits.push(exit);
    }
    fn bell(&mut self) {
        self.bells += 1;
    }
    fn desktop_notification(&mut self, title: String, body: String) {
        self.notifications.push((title, body));
    }
    fn progress_report(&mut self, state: ProgressState, progress: Option<u8>) {
        self.progress.push((state, progress));
    }
}

fn recorded() -> Terminal<Recorder> {
    Terminal::with_handler(80, 24, Recorder::default()).unwrap()
}

#[test]
fn effects_reach_the_handler() {
    let mut term = recorded();
    term.set_xtversion("clankermux test");
    term.vt_write(b"\x1b[c");
    assert!(
        term.handler().pty.starts_with(b"\x1b[?"),
        "DA1 answer: {:?}",
        term.handler().pty
    );
    term.handler_mut().pty.clear();

    term.vt_write(b"\x1b[>q");
    assert_eq!(term.handler().pty, b"\x1bP>|clankermux test\x1b\\");
    term.handler_mut().pty.clear();

    term.vt_write(b"\x1b[?996n");
    assert_eq!(term.handler().pty, b"\x1b[?997;1n");
    term.handler_mut().pty.clear();

    term.vt_write(b"\x1b[18t");
    assert_eq!(term.handler().pty, b"\x1b[8;24;80t");

    term.vt_write(b"\x1b]7501;state=working:id=abc:title=QnVpbGQ=\x07");
    let statuses = &term.handler().statuses;
    assert_eq!(statuses.len(), 1);
    assert_eq!(statuses[0].state, ProgramStatusState::Working);
    assert_eq!(statuses[0].id, "abc");
    assert_eq!(statuses[0].title, "Build");

    term.vt_write(b"\x1b]133;A\x07\x1b]133;C\x07\x1b]133;P;k=s\x07");
    assert_eq!(
        term.handler().prompts,
        [
            SemanticPrompt::PromptStart(PromptKind::Primary),
            SemanticPrompt::OutputStart,
            SemanticPrompt::PromptStart(PromptKind::Secondary),
        ]
    );

    term.vt_write(b"\x1b]2;new title\x07");
    assert_eq!(term.handler().titles, 1);
    assert_eq!(term.title(), "new title");

    term.vt_write(b"\x1b]133;D;3\x07\x1b]133;D\x07");
    assert_eq!(term.handler().exits, [Some(3), None]);
    term.vt_write(b"\x07\x07");
    assert_eq!(term.handler().bells, 2);
    term.vt_write(b"\x1b]9;plain\x07\x1b]777;notify;Title;Body\x07");
    assert_eq!(
        term.handler().notifications,
        [
            (String::new(), "plain".to_string()),
            ("Title".to_string(), "Body".to_string())
        ]
    );
    term.vt_write(b"\x1b]9;4;1;40\x07\x1b]9;4;3\x07\x1b]9;4;0\x07");
    assert_eq!(
        term.handler().progress,
        [
            (ProgressState::Set, Some(40)),
            (ProgressState::Indeterminate, None),
            (ProgressState::Remove, None)
        ]
    );
}

#[test]
fn modes_and_colors() {
    let mut term = recorded();
    assert!(!term.mode(2031).unwrap());
    term.vt_write(b"\x1b[?2031h");
    assert!(term.mode(2031).unwrap());
    term.vt_write(b"\x1b]11;?\x07");
    assert_eq!(term.handler().pty, b"", "no background set, no answer");
    term.set_color(ColorKind::Background, Some(Rgb { r: 1, g: 2, b: 3 }))
        .unwrap();
    term.vt_write(b"\x1b]11;?\x07");
    assert_eq!(
        std::mem::take(&mut term.handler_mut().pty),
        b"\x1b]11;rgb:0101/0202/0303\x07"
    );
    term.vt_write(b"\x1b]11;#ff0000\x07\x1b]11;?\x07");
    assert_eq!(term.handler().pty, b"\x1b]11;rgb:ffff/0000/0000\x07");
    term.vt_write(b"\x1b[1mbold");
    let vt = formatter::format(
        &term,
        Options {
            format: Format::Vt(VtExtras {
                style: true,
                ..VtExtras::default()
            }),
            ..Options::default()
        },
    )
    .unwrap();
    let vt = String::from_utf8(vt).unwrap();
    assert!(vt.contains("\x1b[1mbold"), "{vt:?}");
    assert_eq!(color_scheme_report(ColorScheme::Dark), b"\x1b[?997;1n");
}

#[test]
fn the_engine_id_names_the_linked_build() {
    let mut version = ghostty_vt_sys::GhosttyString {
        ptr: std::ptr::null(),
        len: 0,
    };
    // SAFETY: the version string's output type is GhosttyString, and the
    // bytes are static.
    let bytes = unsafe {
        assert_eq!(
            ghostty_vt_sys::ghostty_build_info(
                ghostty_vt_sys::GHOSTTY_BUILD_INFO_VERSION_STRING,
                (&raw mut version).cast::<std::ffi::c_void>(),
            ),
            ghostty_vt_sys::GHOSTTY_SUCCESS
        );
        std::slice::from_raw_parts(version.ptr, version.len)
    };
    let built = std::str::from_utf8(bytes).unwrap();
    assert_eq!(ENGINE, format!("ghostty-vt@{built}"));
}

mod keys {
    use crate::Terminal;
    use crate::keys::{KeyEncoder, KeyPress, encode_paste};

    fn press(term: &Terminal, name: &str) -> Vec<u8> {
        let key = KeyPress::parse(name).unwrap_or_else(|| panic!("{name}"));
        KeyEncoder::new().unwrap().encode(term, &key).unwrap()
    }

    #[test]
    fn keys_follow_the_cursor_keys_mode() {
        let mut term = Terminal::new(80, 24).unwrap();
        assert_eq!(press(&term, "up"), b"\x1b[A");
        term.vt_write(b"\x1b[?1h");
        assert_eq!(press(&term, "up"), b"\x1bOA");
        assert_eq!(press(&term, "LEFT"), b"\x1bOD");
        term.vt_write(b"\x1b[?1l");
        assert_eq!(press(&term, "up"), b"\x1b[A");
    }

    #[test]
    fn keys_follow_the_kitty_keyboard_flags() {
        let mut term = Terminal::new(80, 24).unwrap();
        assert_eq!(press(&term, "ctrl+c"), b"\x03");
        term.vt_write(b"\x1b[>1u");
        assert_eq!(press(&term, "ctrl+c"), b"\x1b[99;5u");
        assert_eq!(press(&term, "esc"), b"\x1b[27u");
        assert_eq!(press(&term, "A"), b"A");
        assert_eq!(press(&term, "?"), b"?");
        assert_eq!(press(&term, "shift+1"), b"!");
        assert_eq!(press(&term, "shift+tab"), b"\x1b[9;2u");
        term.vt_write(b"\x1b[<u");
        assert_eq!(press(&term, "esc"), b"\x1b");
    }

    #[test]
    fn names_modifiers_and_characters() {
        let term = Terminal::new(80, 24).unwrap();
        for (name, bytes) in [
            ("enter", &b"\r"[..]),
            ("tab", b"\t"),
            ("shift+tab", b"\x1b[Z"),
            ("backspace", b"\x7f"),
            ("esc", b"\x1b"),
            ("space", b" "),
            (" ", b" "),
            ("f1", b"\x1bOP"),
            ("f5", b"\x1b[15~"),
            ("f12", b"\x1b[24~"),
            ("ctrl+a", b"\x01"),
            ("alt+x", b"\x1bx"),
            ("x", b"x"),
            ("X", b"X"),
            ("shift+x", b"X"),
            ("?", b"?"),
            ("+", b"+"),
            ("é", "é".as_bytes()),
        ] {
            assert_eq!(press(&term, name), bytes, "{name}");
        }
        for bad in [
            "",
            "ctrl+",
            "hyper+a",
            "ctrl+ctrl+a",
            "f13",
            "f0",
            "enterr",
            "ab",
            "\n",
            "return",
            "escape",
            "control+a",
            "meta+a",
            "opt+a",
            "option+a",
            "cmd+a",
            "command+a",
        ] {
            assert!(KeyPress::parse(bad).is_none(), "{bad:?}");
        }
    }

    #[test]
    fn a_paste_is_bracketed_only_in_mode_2004_and_never_escapes() {
        assert_eq!(encode_paste(b"a\nb", false).unwrap(), b"a\rb");
        assert_eq!(
            encode_paste(b"a\nb", true).unwrap(),
            b"\x1b[200~a\nb\x1b[201~"
        );
        let injected = encode_paste(b"x\x1b[201~y", true).unwrap();
        assert_eq!(injected, b"\x1b[200~x [201~y\x1b[201~");
    }
}

#[test]
fn html_rows_and_the_alternate_screen() {
    let mut term = Terminal::new(10, 3).unwrap();
    term.vt_write(b"a\x1b[31mred\x1b[0m <b>&\r\nabcdefghijklm\r\n");
    let html = formatter::format(
        &term,
        Options {
            format: Format::Html,
            unwrap: true,
            trim: true,
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(
        String::from_utf8(html).unwrap(),
        "<div style=\"font-family: monospace; white-space: pre;\">a<div style=\"display: \
         inline;color: var(--vt-palette-1);\">red</div> &lt;b&gt;&amp;\nabcdefghijklm</div>"
    );
    assert_eq!(term.scrollback_rows().unwrap(), 1);
    let continues: Vec<bool> = (0..4)
        .map(|y| term.row_continues(ScrollbackRow(y)).unwrap())
        .collect();
    assert_eq!(continues, [false, false, true, false]);
    assert_eq!(term.history_start(0).unwrap(), ScrollbackRow(1));
    assert_eq!(term.history_start(1).unwrap(), ScrollbackRow(0));
    assert_eq!(term.history_start(5).unwrap(), ScrollbackRow(0));
    let mut term = Terminal::new(10, 3).unwrap();
    term.vt_write(b"first\r\naaaaaaaaaabbbbbbbbbbcc\r\nx");
    assert_eq!(term.scrollback_rows().unwrap(), 2);
    assert!(term.row_continues(ScrollbackRow(2)).unwrap());
    assert_eq!(term.history_start(0).unwrap(), ScrollbackRow(1));
    assert_eq!(term.history_start(1).unwrap(), ScrollbackRow(0));

    assert!(!term.alternate_screen());
    term.vt_write(b"\x1b[?1049hALT");
    assert!(term.alternate_screen());
    assert_eq!(
        term.scrollback_rows().unwrap(),
        0,
        "the alternate screen has none"
    );
    term.vt_write(b"\x1b[?1049l");
    assert!(!term.alternate_screen());
}
