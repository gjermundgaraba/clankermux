use proto::*;
use serde_json::{Value, json};
use testkit::*;

async fn read_with(c: &mut Client, params: Value) -> Read {
    serde_json::from_value(c.ok("read", params).await).unwrap()
}

async fn tail(c: &mut Client, params: Value) -> Tail {
    serde_json::from_value(c.ok("tail", params).await).unwrap()
}

fn changed_commands(c: &mut Client, id: &str) -> Vec<Command> {
    std::mem::take(&mut c.events)
        .into_iter()
        .filter_map(|event| match event.event {
            Event::SessionChanged { session } if session.id == id => session.command,
            _ => None,
        })
        .collect()
}

fn past(stream: &[u8], needle: &[u8]) -> u64 {
    let at = stream
        .windows(needle.len())
        .position(|w| w == needle)
        .unwrap();
    (at + needle.len()) as u64
}

#[tokio::test]
async fn each_format_on_a_known_screen() {
    let server = start(fast_limits());
    let mut c = client(&server).await;
    let line = "plain \x1b[31mred\x1b[0m <&>";
    let script = format!("printf '%s\\n' '{line}'; exec sleep 5");
    let session = c
        .create(json!({"argv": ["/bin/sh", "-c", script], "cols": 20, "rows": 5}))
        .await;
    let end = (line.len() + "\r\n".len()) as u64;
    inspect_until(&mut c, &session.id, |s| s.offset >= end).await;
    let text = read_with(&mut c, json!({"session": session.id})).await;
    assert_eq!(text.text, "plain red <&>\n");
    assert!(!text.truncated);
    assert_eq!(text.cursor, Some(Cursor { x: 0, y: 1 }));
    let vt = read_with(&mut c, json!({"session": session.id, "format": "vt"})).await;
    assert!(
        vt.text.contains("plain \x1b[0m\x1b[38;5;1mred\x1b[0m <&>"),
        "{:?}",
        vt.text
    );
    let html = read_with(&mut c, json!({"session": session.id, "format": "html"})).await;
    assert_eq!(
        html.text,
        "<div style=\"font-family: monospace; white-space: pre;\">plain <div style=\"display: \
         inline;color: var(--vt-palette-1);\">red</div> &lt;&amp;&gt;</div>"
    );
    assert_eq!((html.cols, html.rows, html.cursor), (20, 5, text.cursor));
    assert_eq!(
        c.err("read", json!({"session": session.id, "format": "pdf"}))
            .await,
        ErrorCode::InvalidRequest
    );
    c.ok("signal", json!({"session": session.id, "signal": "KILL"}))
        .await;
}

#[tokio::test]
async fn each_scope() {
    let server = start(fast_limits());
    let mut c = client(&server).await;
    let session = c
        .create(json!({"argv": ["/bin/sh", "-c", "i=1; while [ $i -le 30 ]; do echo line$i; i=$((i+1)); done; exec sleep 5"], "cols": 20, "rows": 5}))
        .await;
    wait_text(&mut c, &session.id, "line30").await;
    let all = (1..=30)
        .map(|i| format!("line{i}\n"))
        .collect::<Vec<_>>()
        .concat();
    let history = read_with(&mut c, json!({"session": session.id, "scope": "history"})).await;
    assert_eq!(history.text, all);
    let html = read_with(
        &mut c,
        json!({"session": session.id, "scope": "history", "format": "html"}),
    )
    .await;
    assert!(html.text.contains(all.trim_end()), "{:?}", html.text);
    let screen = read_with(&mut c, json!({"session": session.id, "scrollback": 2})).await;
    assert_eq!(
        screen.text,
        "line25\nline26\nline27\nline28\nline29\nline30\n"
    );
    let vt = read_with(
        &mut c,
        json!({"session": session.id, "scrollback": 2, "format": "vt"}),
    )
    .await;
    assert!(vt.text.starts_with("line25\r\nline26\r\n"), "{:?}", vt.text);
    assert!(vt.text.contains("line30"));
    assert_eq!(
        c.err(
            "read",
            json!({"session": session.id, "scope": "history", "scrollback": 2})
        )
        .await,
        ErrorCode::InvalidRequest
    );
    assert_eq!(
        c.err("read", json!({"session": session.id, "scope": "alternate"}))
            .await,
        ErrorCode::ScopeUnavailable
    );
    assert_eq!(c.inspect(&session.id).await.command, None);
    assert_eq!(
        c.err(
            "read",
            json!({"session": session.id, "scope": "last_command"})
        )
        .await,
        ErrorCode::ScopeUnavailable
    );
    c.ok("signal", json!({"session": session.id, "signal": "KILL"}))
        .await;

    let session = c
        .create(json!({"argv": ["/bin/sh", "-c", "echo primary; printf '\\033[?1049h\\033[31mon alt'; exec sleep 5"], "cols": 20, "rows": 5}))
        .await;
    wait_text(&mut c, &session.id, "on alt").await;
    let alternate = read_with(&mut c, json!({"session": session.id, "scope": "alternate"})).await;
    assert_eq!(
        alternate.text, "\non alt\n",
        "the cursor was on the second row"
    );
    let html = read_with(
        &mut c,
        json!({"session": session.id, "scope": "alternate", "format": "html"}),
    )
    .await;
    assert!(html.text.contains("var(--vt-palette-1);\">on alt</div>"));
    let history = read_with(&mut c, json!({"session": session.id, "scope": "history"})).await;
    assert_eq!(history.text, "\non alt\n");
    c.ok("signal", json!({"session": session.id, "signal": "KILL"}))
        .await;
}

const FIRST: &[u8] = b"\x1b]133;A\x07$ \x1b]133;B\x07ls\r\n\x1b]133;C\x07out1\r\n";
const SECOND: &[u8] = b"out2\r\n\x1b]133;D;3\x07\x1b]133;A\x07$ ";
const SCRIPT: &str = "stty -echo; printf '\\033]133;A\\007$ \\033]133;B\\007ls\\n\\033]133;C\\007out1\\n'; read x; printf 'out2\\n\\033]133;D;3\\007\\033]133;A\\007$ '; exec cat";

#[tokio::test]
async fn marks_from_a_scripted_shell() {
    let server = start(fast_limits());
    let mut c = client(&server).await;
    c.ok("subscribe", json!({})).await;
    let session = c
        .create(json!({"argv": ["/bin/sh", "-c", SCRIPT], "cols": 20, "rows": 5}))
        .await;
    let first = Command {
        start: past(FIRST, b"133;A\x07"),
        output: Some(past(FIRST, b"133;C\x07")),
        end: None,
        exit: None,
    };
    let running = inspect_until(&mut c, &session.id, |s| s.command == Some(first)).await;
    assert_eq!(running.offset, FIRST.len() as u64);
    let read = read_with(
        &mut c,
        json!({"session": session.id, "scope": "last_command"}),
    )
    .await;
    assert_eq!(read.text, "out1\n");

    c.ok("send", json!({"session": session.id, "data": b64("\r")}))
        .await;
    let ended = Command {
        end: Some(FIRST.len() as u64 + past(SECOND, b"133;D;3\x07")),
        exit: Some(3),
        ..first
    };
    inspect_until(&mut c, &session.id, |s| {
        s.offset == (FIRST.len() + SECOND.len()) as u64
    })
    .await;
    assert_eq!(c.inspect(&session.id).await.command, Some(ended));
    for (format, expected) in [("text", "out1\nout2\n"), ("vt", "out1\r\nout2")] {
        let read = read_with(
            &mut c,
            json!({"session": session.id, "scope": "last_command", "format": format}),
        )
        .await;
        assert_eq!(read.text, expected, "{format}");
        assert!(!read.truncated);
    }
    assert_eq!(changed_commands(&mut c, &session.id), [first, ended]);
    let page = tail(
        &mut c,
        json!({"session": session.id, "after": first.output.unwrap()}),
    )
    .await;
    assert_eq!(page.text, "out1\nout2\n$ ");
    assert!(page.complete && !page.truncated);
    assert_eq!(page.next_offset, (FIRST.len() + SECOND.len()) as u64);
    c.ok("signal", json!({"session": session.id, "signal": "KILL"}))
        .await;
}

#[tokio::test]
async fn replies_cut_to_max_frame_are_truncated() {
    let limits = Limits {
        max_frame: 8192,
        ring: 4096,
        ..fast_limits()
    };
    let budget = 8192 - server::REPLY_MARGIN;
    let server = start(limits);
    let mut c = client(&server).await;
    let session = c
        .create(json!({"argv": ["/bin/sh", "-c", "i=1; while [ $i -le 1000 ]; do printf '\\033[1mline%d\\033[0m\\n' $i; i=$((i+1)); done; exec sleep 5"], "cols": 20, "rows": 5}))
        .await;
    wait_text(&mut c, &session.id, "line1000").await;
    for format in ["text", "vt", "html"] {
        let read = read_with(
            &mut c,
            json!({"session": session.id, "scope": "history", "format": format}),
        )
        .await;
        assert!(read.truncated, "{format}");
        assert!(read.text.len() <= budget, "{format}: {}", read.text.len());
        let json = serde_json::to_string(&read.text).unwrap().len() - 2;
        assert!(json <= budget && json + 100 > budget, "{format}: {json}");
        assert!(read.text.contains("line1000"), "{format}");
        assert!(!read.text.contains("line1\n"), "{format}");
    }
    let html = read_with(
        &mut c,
        json!({"session": session.id, "scope": "history", "format": "html"}),
    )
    .await;
    assert!(html.text.starts_with("<div") && html.text.ends_with("</div>"));
    let fits = read_with(&mut c, json!({"session": session.id})).await;
    assert!(!fits.truncated);
    c.ok("signal", json!({"session": session.id, "signal": "KILL"}))
        .await;

    let session = c
        .create(json!({"argv": ["/bin/sh", "-c", "printf '\\033]133;C\\007'; i=1; while [ $i -le 1000 ]; do echo out$i; i=$((i+1)); done; printf '\\033]133;D;0\\007'; exec sleep 5"], "cols": 20, "rows": 5}))
        .await;
    inspect_until(&mut c, &session.id, |s| {
        s.command.is_some_and(|c| c.end.is_some())
    })
    .await;
    let read = read_with(
        &mut c,
        json!({"session": session.id, "scope": "last_command"}),
    )
    .await;
    assert!(read.truncated);
    assert!(read.text.ends_with("out999\nout1000\n"), "{:?}", read.text);
    assert!(!read.text.contains("out1\n"));
    c.ok("signal", json!({"session": session.id, "signal": "KILL"}))
        .await;
}

#[tokio::test]
async fn tail_pages_across_the_ring_boundary() {
    let server = start(Limits {
        ring: 1024,
        ..fast_limits()
    });
    let mut c = client(&server).await;
    let session = c
        .create(json!({"argv": ["/bin/sh", "-c", "i=1; while [ $i -le 300 ]; do printf '\\033[2mrow%04d\\033[m\\n' $i; i=$((i+1)); done; exec sleep 5"], "cols": 20, "rows": 5}))
        .await;
    let end = inspect_until(&mut c, &session.id, |s| s.offset == 300 * 16)
        .await
        .offset;
    let whole = tail(&mut c, json!({"session": session.id, "after": 0})).await;
    assert!(whole.truncated && whole.complete);
    assert_eq!((whole.start_offset, whole.next_offset), (end - 1024, end));
    assert!(
        whole.text.ends_with("row0299\nrow0300\n"),
        "{:?}",
        whole.text
    );
    assert!(whole.text.starts_with("row0237\n"), "{:?}", whole.text);

    let mut after = whole.start_offset;
    let mut text = String::new();
    loop {
        let page = tail(
            &mut c,
            json!({"session": session.id, "after": after, "max_bytes": 100}),
        )
        .await;
        assert!(!page.truncated);
        assert!(page.next_offset - page.start_offset <= 100 + 15);
        text.push_str(&page.text);
        after = page.next_offset;
        if page.complete {
            break;
        }
    }
    assert_eq!(text, whole.text);

    assert_eq!(
        c.err("tail", json!({"session": session.id, "after": end + 1}))
            .await,
        ErrorCode::InvalidRequest
    );
    assert_eq!(
        c.err(
            "tail",
            json!({"session": session.id, "after": 0, "max_bytes": 0})
        )
        .await,
        ErrorCode::InvalidRequest
    );
    let at_end = tail(&mut c, json!({"session": session.id, "after": end})).await;
    assert_eq!(at_end.text, "");
    assert!(at_end.complete);
    c.ok("signal", json!({"session": session.id, "signal": "KILL"}))
        .await;
}

#[tokio::test(flavor = "multi_thread")]
async fn exited_and_restored_sessions() {
    let dir = tempfile::tempdir().unwrap();
    let state = dir.path().join("state");
    let a = start_with(fast_limits(), state.clone());
    let mut c = client(&a).await;
    c.ok("subscribe", json!({})).await;
    let session = c
        .create(json!({
            "on_exit": "keep",
            "argv": ["/bin/sh", "-c", "printf '\\033]133;A\\007$ \\033]133;C\\007kept output\\n\\033]133;D;0\\007'; exit 2"],
        }))
        .await;
    let exited = c.wait_exit(&session.id).await;
    let command = exited.command.expect("marked");
    assert_eq!(command.exit, Some(0));
    let page = tail(&mut c, json!({"session": session.id, "after": 0})).await;
    assert_eq!(page.text, "$ kept output\n");
    assert!(page.complete && !page.truncated);
    let last = read_with(
        &mut c,
        json!({"session": session.id, "scope": "last_command"}),
    )
    .await;
    assert_eq!(last.text, "kept output\n");
    let vt = read_with(&mut c, json!({"session": session.id, "format": "vt"})).await;
    a.registry.stop().await;
    drop(c);
    drop(a);

    let b = start_with(fast_limits(), state.clone());
    let mut c = client(&b).await;
    let restored = c.inspect(&session.id).await;
    assert_eq!(restored.command, Some(command), "marks are parked");
    let page = tail(&mut c, json!({"session": session.id, "after": 0})).await;
    assert_eq!(page.text, "");
    assert_eq!(
        (page.start_offset, page.next_offset),
        (exited.offset, exited.offset)
    );
    assert!(page.complete && page.truncated);
    let last = read_with(
        &mut c,
        json!({"session": session.id, "scope": "last_command"}),
    )
    .await;
    assert_eq!(last.text, "");
    assert!(last.truncated);
    let parked = read_with(&mut c, json!({"session": session.id, "format": "vt"})).await;
    assert_eq!(parked.text, vt.text);
    assert_eq!(parked.status, Status::Exited);
    assert_eq!(
        c.err("read", json!({"session": session.id, "scope": "alternate"}))
            .await,
        ErrorCode::ScopeUnavailable
    );
}

#[tokio::test]
async fn prompt_redraws_and_further_lines_start_no_command() {
    let server = start(fast_limits());
    let mut c = client(&server).await;
    c.ok("subscribe", json!({})).await;
    let prompt = "\x1b]133;A;redraw=last;cl=line\x07\x1b]133;P;k=i\x07line1\n\x1b]133;P;k=s\x07$ \x1b]133;B\x07";
    let command = "ls\n\x1b]133;C\x07out\n\x1b]133;D;0\x07";
    let script = format!("printf '%s' '{prompt}{prompt}{command}\x1b]133;A\x07$ '; exec cat");
    let session = c
        .create(json!({"argv": ["/bin/sh", "-c", script], "cols": 20, "rows": 5}))
        .await;
    let prompt = prompt.replace('\n', "\r\n");
    let command = command.replace('\n', "\r\n");
    let base = 2 * prompt.len() as u64;
    let ran = Command {
        start: past(prompt.as_bytes(), b"cl=line\x07"),
        output: Some(base + past(command.as_bytes(), b"133;C\x07")),
        end: Some(base + command.len() as u64),
        exit: Some(0),
    };
    inspect_until(&mut c, &session.id, |s| s.command == Some(ran)).await;
    let last = read_with(
        &mut c,
        json!({"session": session.id, "scope": "last_command"}),
    )
    .await;
    assert_eq!(last.text, "out\n");
    let changed = changed_commands(&mut c, &session.id);
    assert_eq!(changed.last(), Some(&ran));
    assert!(changed.iter().all(|c| c.start == ran.start), "{changed:?}");
    c.ok("signal", json!({"session": session.id, "signal": "KILL"}))
        .await;
}

#[tokio::test]
async fn a_mark_whose_st_is_split_across_reads_ends_after_it() {
    let server = start(fast_limits());
    let mut c = client(&server).await;
    let script =
        r"printf '\033]133;C\033'; sleep 0.3; printf '\\output\n\033]133;D;0\007'; exec cat";
    let session = c
        .create(json!({"argv": ["/bin/sh", "-c", script], "cols": 20, "rows": 5}))
        .await;
    let marked = inspect_until(&mut c, &session.id, |s| {
        s.command.is_some_and(|c| c.end.is_some())
    })
    .await;
    assert_eq!(marked.command.unwrap().output, Some(9));
    let last = read_with(
        &mut c,
        json!({"session": session.id, "scope": "last_command"}),
    )
    .await;
    assert_eq!(last.text, "output\n");
    c.ok("signal", json!({"session": session.id, "signal": "KILL"}))
        .await;
}

#[tokio::test]
async fn tail_keeps_crlf_together_before_eviction() {
    let server = start(Limits {
        ring: 2,
        ..fast_limits()
    });
    let mut c = client(&server).await;
    let session = c
        .create(json!({"argv": ["/bin/sh", "-c", r"stty raw -echo; printf '\r\n'; exec cat"]}))
        .await;
    inspect_until(&mut c, &session.id, |s| s.offset == 2).await;
    let first = tail(
        &mut c,
        json!({"session": session.id, "after": 0, "max_bytes": 1}),
    )
    .await;
    c.ok("send", json!({"session": session.id, "text": "x"}))
        .await;
    inspect_until(&mut c, &session.id, |s| s.offset == 3).await;
    let next = tail(
        &mut c,
        json!({"session": session.id, "after": first.next_offset}),
    )
    .await;
    assert!(!first.truncated && !next.truncated);
    assert_eq!(first.text + &next.text, "\nx");
    c.ok("end", json!({"session": session.id})).await;
}

#[tokio::test]
async fn tail_distinguishes_skipped_and_pending_cr() {
    let server = start(Limits {
        ring: 6,
        ..fast_limits()
    });
    let mut c = client(&server).await;
    let session = c
        .create(
            json!({"argv": ["/bin/sh", "-c", r"stty raw -echo; printf 'XABC\r\033['; exec cat"]}),
        )
        .await;
    inspect_until(&mut c, &session.id, |s| s.offset == 7).await;
    let skipped = tail(&mut c, json!({"session": session.id, "after": 0})).await;
    let pending = tail(&mut c, json!({"session": session.id, "after": 1})).await;
    assert!(skipped.truncated && skipped.complete && pending.complete);
    assert_eq!((skipped.text.as_str(), skipped.next_offset), ("", 5));
    c.ok("send", json!({"session": session.id, "text": "K\n"}))
        .await;
    inspect_until(&mut c, &session.id, |s| s.offset == 9).await;
    for offset in [skipped.next_offset, pending.next_offset] {
        let page = tail(&mut c, json!({"session": session.id, "after": offset})).await;
        assert!(!page.truncated && page.complete);
        assert_eq!((page.text.as_str(), page.next_offset), ("\n", 9));
    }
    assert_eq!((pending.text.as_str(), pending.next_offset), ("ABC", 4));
    c.ok("end", json!({"session": session.id})).await;
}

#[tokio::test]
async fn tail_releases_a_live_cr_at_exit() {
    let server = start(fast_limits());
    let mut c = client(&server).await;
    let script = r"stty raw -echo; printf '50%%\r'; read -r go";
    let session = c
        .create(json!({"on_exit": "keep", "argv": ["/bin/sh", "-c", script]}))
        .await;
    inspect_until(&mut c, &session.id, |s| s.offset == 4).await;
    let first = tail(&mut c, json!({"session": session.id, "after": 0})).await;
    assert_eq!(
        (first.text.as_str(), first.next_offset, first.complete),
        ("50%", 3, true)
    );
    let last = json!({"session": session.id, "after": 3, "max_bytes": 1});
    let held = tail(&mut c, last.clone()).await;
    assert_eq!(
        (held.text.as_str(), held.next_offset, held.complete),
        ("", 3, true)
    );
    c.ok("send", json!({"session": session.id, "text": "\n"}))
        .await;
    inspect_until(&mut c, &session.id, |s| s.status == Status::Exited).await;
    let exit = tail(&mut c, last).await;
    assert_eq!(
        (exit.text.as_str(), exit.next_offset, exit.complete),
        ("\n", 4, true)
    );
}

#[tokio::test]
async fn record_folds_crlf_only_within_the_selected_window_or_at_a_leading_lf() {
    let logs = tempfile::tempdir().unwrap();
    let server = Server::start_with_log(fast_limits(), Some(logs.path().to_owned()));
    let mut c = client(&server).await;
    let script = r"stty raw -echo; printf '\r\033[K\n\r\n\r'";
    let session = c
        .create(json!({"on_exit": "keep", "argv": ["/bin/sh", "-c", script]}))
        .await;
    inspect_until(&mut c, &session.id, |s| s.status == Status::Exited).await;
    for (max, text) in [(8, "\n\n\n"), (7, "\n\n\n"), (2, "\n")] {
        let params = json!({"session": session.id, "after": 0, "max_bytes": max});
        let record: Recorded = serde_json::from_value(c.ok("record", params).await).unwrap();
        assert_eq!(record.tail.text, text);
    }
}

#[tokio::test]
async fn tail_waits_for_unfinished_sequences_and_characters() {
    let server = start(fast_limits());
    let mut c = client(&server).await;
    let script = r"printf 'ab\nx\303'; sleep 0.5; printf '\251y\033]0;never ends'; exec sleep 5";
    let session = c
        .create(json!({"argv": ["/bin/sh", "-c", script], "cols": 20, "rows": 5}))
        .await;
    inspect_until(&mut c, &session.id, |s| s.offset == 6).await;
    let one = tail(
        &mut c,
        json!({"session": session.id, "after": 0, "max_bytes": 3}),
    )
    .await;
    assert_eq!(
        (one.text.as_str(), one.next_offset, one.complete),
        ("ab\n", 4, false)
    );
    let two = tail(
        &mut c,
        json!({"session": session.id, "after": one.next_offset}),
    )
    .await;
    assert_eq!(
        (two.text.as_str(), two.next_offset, two.complete),
        ("x", 5, true)
    );
    inspect_until(&mut c, &session.id, |s| s.offset > 6).await;
    let three = tail(&mut c, json!({"session": session.id, "after": 5})).await;
    assert_eq!(three.text, "éy");
    assert!(three.complete, "an open sequence is not more to read");
    let again = tail(
        &mut c,
        json!({"session": session.id, "after": three.next_offset}),
    )
    .await;
    assert_eq!(
        (again.text.as_str(), again.next_offset),
        ("", three.next_offset)
    );
    assert!(again.complete);
    c.ok("signal", json!({"session": session.id, "signal": "KILL"}))
        .await;
}

#[tokio::test]
async fn scrollback_counts_a_line_across_the_screen_top_as_the_screen() {
    let server = start(fast_limits());
    let mut c = client(&server).await;
    let session = c
        .create(json!({"argv": ["/bin/sh", "-c", "printf 'first\naaaaaaaaaabbbbbbbbbbcc\nx'; exec sleep 5"], "cols": 10, "rows": 3}))
        .await;
    let text = wait_text(&mut c, &session.id, "x").await;
    assert_eq!(text.text, "aaaaaaaaaabbbbbbbbbbcc\nx\n");
    let vt = read_with(&mut c, json!({"session": session.id, "format": "vt"})).await;
    assert_eq!(vt.text, "aaaaaaaaaabbbbbbbbbbcc\r\nx");
    c.ok("signal", json!({"session": session.id, "signal": "KILL"}))
        .await;
}

#[tokio::test]
async fn text_regions_keep_wrapped_lines_trailing_blanks_and_alternate_screen() {
    async fn check(c: &mut Client, id: &str, expected: &[&str; 3], status: Status) {
        for (params, expected) in [
            json!({"session": id}),
            json!({"session": id, "scrollback": 1}),
            json!({"session": id, "scope": "history"}),
        ]
        .into_iter()
        .zip(expected)
        {
            let read = read_with(c, params).await;
            assert_eq!(read.status, status);
            let text = if expected.is_empty() {
                String::new()
            } else {
                format!("{expected}\n")
            };
            assert_eq!(read.text, text);
        }
    }

    let dir = tempfile::tempdir().unwrap();
    let state = dir.path().join("state");
    let server = start_with(fast_limits(), state.clone());
    let mut c = client(&server).await;
    let cases: &[(&[u8], [&str; 3])] = &[
        (b"", ["", "", ""]),
        (
            b"first\r\naaaaaaaaaabbbbbbbbbbcc\r\nx",
            [
                "aaaaaaaaaabbbbbbbbbbcc\nx",
                "first\naaaaaaaaaabbbbbbbbbbcc\nx",
                "first\naaaaaaaaaabbbbbbbbbbcc\nx",
            ],
        ),
        (
            b"first\r\nsecond\r\n\r\n\r\n\r\n",
            ["", "second", "first\nsecond"],
        ),
        (
            b"first\r\nsecond\r\nthird\r\nx\r\n",
            ["third\nx", "second\nthird\nx", "first\nsecond\nthird\nx"],
        ),
        (
            b"first\r\nsecond\r\nthird\r\nx\r\n\x1b[?1049h\x1b[Halt\r\n",
            ["alt", "alt", "alt"],
        ),
    ];
    let mut sessions = Vec::new();
    for (input, expected) in cases {
        let session = c
            .create(json!({"argv": ["/bin/sleep", "60"], "cols": 10, "rows": 3}))
            .await;
        let shared = server.registry.get(&session.id).unwrap();
        shared
            .lock()
            .unwrap()
            .live_mut()
            .unwrap()
            .term
            .vt_write(input);
        check(&mut c, &session.id, expected, Status::Running).await;
        sessions.push((session.id, expected));
    }
    server.registry.stop().await;
    drop(server);
    let restored = start_with(fast_limits(), state);
    let mut c = client(&restored).await;
    for (id, expected) in sessions {
        check(&mut c, &id, expected, Status::Restored).await;
    }
}

#[tokio::test]
async fn repeated_reads_track_output_resize_and_exit_without_mixing_sessions() {
    let server = start(fast_limits());
    let mut c = client(&server).await;
    let params = json!({"argv": ["/bin/cat"], "cols": 30, "rows": 5, "on_exit": "keep"});
    let a = c.create(params.clone()).await.id;
    let b = c.create(params).await.id;
    let blank = c.read(&a, 0).await;
    assert_eq!(blank, c.read(&a, 0).await);
    for (session, text) in [(&a, "first\n"), (&b, "other\n")] {
        c.ok("send", json!({"session":session, "text":text})).await;
        wait_text(&mut c, session, &text.repeat(2)).await;
    }
    let filled = c.read(&a, 0).await;
    assert_eq!(filled.text, "first\nfirst\n");
    assert_eq!(filled, c.read(&a, 0).await);
    c.ok("resize", json!({"session":a, "cols":40})).await;
    let resized = c.read(&a, 0).await;
    assert_eq!(resized.cols, 40);
    assert_eq!(resized.offset, filled.offset);
    c.ok("end", json!({"session":a})).await;
    inspect_until(&mut c, &a, |s| s.status == Status::Exited).await;
    assert_eq!(c.read(&a, 0).await.status, Status::Exited);
    assert_eq!(c.read(&b, 0).await.text, "other\nother\n");
}
