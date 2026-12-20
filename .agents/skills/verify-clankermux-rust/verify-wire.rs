use proto::{
    FrameType, Reply, Request, catalog::Call, decode_object, encode_json_frame,
    encode_output_frame, parse_frame,
};
use serde_json::{Value, json};
use std::io::Write;

fn main() {
    json_chars();
    closed_reasons();
    catalog_frames();
    for byte in 0..=u8::MAX {
        let expected = FrameType::ALL.iter().find(|&&t| t as u8 == byte);
        assert_eq!(FrameType::from_u8(byte).as_ref(), expected, "{byte:#04x}");
    }

    let channel = 0x04030201;
    let offset = 0x0807060504030201;
    assert_eq!(
        encode_output_frame(channel, offset, &[], &[]),
        [0x94, 0, 1, 2, 3, 4, 8, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8]
    );
    assert_eq!(
        encode_output_frame(channel, offset, &[0xff], &[0, 0x80]),
        [
            0x94, 0, 1, 2, 3, 4, 11, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 0xff, 0, 0x80
        ]
    );
    for cut in [0, 2, 4] {
        let (left, right) = b"abcd".split_at(cut);
        assert_eq!(
            encode_output_frame(channel, offset, left, right),
            [
                0x94, 0, 1, 2, 3, 4, 12, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, b'a', b'b', b'c', b'd'
            ]
        );
    }

    println!("import Gate.Types\ndef Gate.serializedName : gate.proto.message.ErrorCode → String");
    for error in proto::catalog::catalog(None).errors {
        let code = error.code;
        let variant = format!("{code:?}");
        let name = code.to_string();
        assert!(variant.starts_with(|c: char| c.is_ascii_uppercase()));
        assert!(variant.bytes().all(|b| b.is_ascii_alphanumeric()));
        assert!(name.bytes().all(|b| b.is_ascii_lowercase() || b == b'_'));
        assert_eq!(serde_json::to_value(code).unwrap(), name);
        println!("  | .{variant} => {name:?}");
    }
}

fn closed_reasons() {
    use proto::ClosedReason::{Closed, Detached, Removed, Stopping};

    for reason in [Closed, Removed, Stopping, Detached] {
        let name = match reason {
            Closed => "closed",
            Removed => "removed",
            Stopping => "stopping",
            Detached => "detached",
        };
        assert_eq!(reason.to_string(), name, "{reason:?} display");
        assert_eq!(json!(reason), name, "{reason:?} serialization");
        let decoded: proto::ClosedReason = serde_json::from_value(json!(name)).unwrap();
        assert_eq!(decoded, reason, "{name} deserialization");
    }
}

fn json_chars() {
    let bytes = std::fs::read("chars.bin").unwrap();
    let mut expected = bytes.as_slice();
    let mut encoded = Vec::new();
    for ch in char::MIN..=char::MAX {
        let (&len, rest) = expected.split_first().expect("one length per scalar");
        assert_eq!(proto::json_char_len(ch), usize::from(len), "{ch:?}");
        let (escape, tail) = rest.split_at(usize::from(len));
        encoded.clear();
        serde_json::to_writer(&mut encoded, &ch).unwrap();
        assert_eq!(&encoded[1..encoded.len() - 1], escape, "{ch:?}");
        expected = tail;
    }
    assert!(expected.is_empty());
}

fn body(kind: FrameType, frame: &[u8]) -> &str {
    let (header, payload) = parse_frame(frame, proto::Limits::default().max_frame).unwrap();
    assert_eq!((header.channel, header.frame_type), (0, kind));
    std::str::from_utf8(payload).unwrap()
}

fn handshake(output: &mut std::fs::File) {
    let hello = proto::Hello {
        version: 2,
        client: proto::ClientPeer {
            name: "a\nβ".into(),
            version: "42".into(),
        },
        engine: Some("engine".into()),
        capabilities: vec!["extra".into()],
    };
    let request = encode_json_frame(FrameType::Hello, 0, &hello);
    let request = body(FrameType::Hello, &request);
    let decode = |raw: &str| {
        let value: Value = serde_json::from_str(raw).unwrap();
        assert_eq!(value["version"].as_u64(), Some(u64::from(proto::VERSION)));
        serde_json::from_value::<proto::Hello>(value).unwrap()
    };
    assert_eq!(decode(request), hello);
    let repeated = r#"{"version":1,"version":2,"client":{"name":0,"name":"n","version":"1"}}"#;
    let observed = serde_json::to_string(&decode(repeated)).unwrap();
    writeln!(output, "{}", json!(["duplicate", repeated, observed])).unwrap();
    let welcome = proto::Welcome {
        version: 2,
        server: proto::Peer {
            name: "clankermux".into(),
            version: "1".into(),
        },
        engine: "engine".into(),
        incarnation: "boot".into(),
        capabilities: vec!["session-scoped".into()],
        limits: proto::Limits {
            max_frame: 101,
            control_body: 102,
            ring: 103,
            input_queue: 104,
            scrollback: 105,
            continuation: 106,
            label: 107,
            text: 108,
            markers: 109,
            records: 110,
            commands: 111,
            page: 112,
            hello_timeout: 113,
            remove_grace: 114,
            events: 115,
            attachments: 116,
        },
    };
    let response = encode_json_frame(FrameType::Welcome, 0, &welcome);
    let response = body(FrameType::Welcome, &response);
    assert_eq!(
        serde_json::from_str::<proto::Welcome>(response).unwrap(),
        welcome
    );
    writeln!(output, "{}", json!(["HELLO", request, response])).unwrap();
}

macro_rules! fields {
    ($typed:ident, $raw:expr, $($field:ident),+) => {
        $(assert_eq!(json!($typed.$field), $raw[stringify!($field)], stringify!($field));)+
    };
}

fn until(typed: &proto::Until, raw: &Value) {
    fields!(typed, raw, exited, prompt);
    if let Some(output) = &typed.output {
        fields!(output, raw["output"], text, regex);
    }
}

fn subscription_frames(output: &mut std::fs::File) {
    let answer = Reply {
        id: 1,
        result: proto::Subscribed {
            sessions: Some(vec![]),
            next: None,
            oldest: 1,
            latest: 0,
            gap: None,
        },
    };
    let reply = encode_json_frame(FrameType::Reply, 0, &answer);
    let failure = |id, code, message: &str| {
        encode_json_frame(
            FrameType::Error,
            0,
            &proto::ErrorMessage {
                id: Some(id),
                code,
                message: message.into(),
            },
        )
    };
    let error = failure(
        1,
        proto::ErrorCode::LimitExceeded,
        "reply exceeds max_frame",
    );
    let fallback = failure(
        1,
        proto::ErrorCode::LimitExceeded,
        "error details exceed max_frame",
    );
    let rejected = failure(
        -7,
        proto::ErrorCode::InvalidRequest,
        "after 42 is above the latest event, 0",
    );
    let bytes = json!([
        body(FrameType::Reply, &reply),
        body(FrameType::Error, &error),
        body(FrameType::Error, &fallback),
        body(FrameType::Error, &rejected),
    ]);
    writeln!(output, "{bytes}").unwrap();
}

fn catalog_frames() {
    let catalog = proto::catalog::catalog(Some("0"));
    let mut output = std::fs::File::create("catalog.jsonl").unwrap();
    subscription_frames(&mut output);
    handshake(&mut output);
    let mut call = |method: &str, params: Value, result: Value| {
        let sent = Request {
            id: -1,
            method: method.into(),
            params,
        };
        let req = encode_json_frame(FrameType::Request, 0, &sent);
        let req = body(FrameType::Request, &req);
        let received: Request = decode_object(req.as_bytes()).unwrap();
        assert_eq!(sent, received);
        let selected = Call::parse(&received.method, received.params)
            .unwrap()
            .unwrap();
        let original = &sent.params;
        let parsed = match selected {
            Call::Run(p) => {
                assert_eq!(p.interactive, original["interactive"] == true);
                ("run", json!(p))
            }
            Call::Follow(p) => {
                fields!(p, original, timeout_ms, max_bytes);
                ("follow", json!(p))
            }
            Call::Stop(p) => ("stop", json!(p)),
            Call::Create(p) => {
                fields!(p, original, label, cwd, cols, rows);
                ("create", json!(p))
            }
            Call::List(p) => ("list", json!(p)),
            Call::Inspect(p) => ("inspect", json!(p)),
            Call::End(p) => ("end", json!(p)),
            Call::Signal(p) => {
                fields!(p, original, session, signal);
                ("signal", json!(p))
            }
            Call::Remove(p) => ("remove", json!(p)),
            Call::Label(p) => {
                fields!(p, original, session, label);
                ("label", json!(p))
            }
            Call::Resize(p) => {
                fields!(p, original, cols, rows);
                ("resize", json!(p))
            }
            Call::Read(p) => ("read", json!(p)),
            Call::Tail(p) => ("tail", json!(p)),
            Call::Record(p) => ("record", json!(p)),
            Call::Send(p) => {
                fields!(p, original, text, data);
                assert_eq!(p.paste, original["paste"] == true);
                if let Some(wait) = &p.wait {
                    until(&wait.until, &original["wait"]["until"]);
                }
                ("send", json!(p))
            }
            Call::Wait(p) => {
                until(&p.until, &original["until"]);
                if let Some(after) = &p.after {
                    fields!(after, original["after"], offset, marker);
                }
                ("wait", json!(p))
            }
            Call::Cancel(p) => ("cancel", json!(p)),
            Call::Detach(p) => ("detach", json!(p)),
            Call::Subscribe(p) => ("subscribe", json!(p)),
            Call::Ack(p) => ("ack", json!(p)),
            Call::Describe(p) => ("describe", json!(p)),
        };
        assert_eq!(parsed, (method, sent.params));
        let answer = Reply {
            id: received.id,
            result,
        };
        let reply = encode_json_frame(FrameType::Reply, 0, &answer);
        let reply = body(FrameType::Reply, &reply);
        assert_eq!(serde_json::from_str::<Reply>(reply).unwrap(), answer);
        writeln!(output, "{}", json!([method, req, reply])).unwrap();
    };
    call("describe", json!({}), json!(catalog));
    for method in &catalog.methods {
        call(
            "describe",
            json!({"method": method.name}),
            json!(catalog.describe(&method.name).unwrap()),
        );
        assert!(!method.examples.is_empty());
        for example in &method.examples {
            call(&method.name, example.params.clone(), example.result.clone());
        }
    }
    let vectors: Value =
        serde_json::from_slice(&std::fs::read("vectors/messages.json").unwrap()).unwrap();
    for sample in ["params/send-keys", "params/send-paste"] {
        call(
            "send",
            vectors[sample].clone(),
            vectors["sent/plain"].clone(),
        );
    }
    use proto::Event;
    let mut emit = |name: &str, example: &Value| {
        let numbered: proto::Numbered = serde_json::from_value(example.clone()).unwrap();
        let kind = match &numbered.event {
            Event::SessionCreated { .. } => "session_created",
            Event::SessionChanged { .. } => "session_changed",
            Event::SessionExited { .. } => "session_exited",
            Event::SessionRemoved { .. } => "session_removed",
            Event::ProgramStatusChanged { .. } => "program_status_changed",
            Event::ProgramStatusRemoved { .. } => "program_status_removed",
            Event::Bell { .. } => "bell",
            Event::Notification { title, body, .. } => {
                assert_eq!(title, &example["title"]);
                assert_eq!(body, &example["body"]);
                "notification"
            }
            Event::Progress { .. } => "progress",
            Event::CommandStarted { .. } => "command_started",
            Event::CommandEnded { .. } => "command_ended",
            Event::AttachmentOpened { .. } => "attachment_opened",
            Event::AttachmentClosed { .. } => "attachment_closed",
        };
        assert_eq!(kind, name);
        let frame = encode_json_frame(FrameType::Event, 0, &numbered);
        let payload = body(FrameType::Event, &frame);
        assert_eq!(serde_json::from_str::<Value>(payload).unwrap(), *example);
        writeln!(output, "{}", json!([name, payload])).unwrap();
    };
    for event in &catalog.events {
        if event.examples.is_empty() {
            let session = match event.name.as_str() {
                "session_changed" => "session/running",
                "session_exited" => "session/exited",
                other => panic!("no example for {other}"),
            };
            emit(
                &event.name,
                &json!({"event":event.name,"session":vectors[session],"seq":1}),
            );
        }
        for example in &event.examples {
            emit(&event.name, example);
        }
    }

    let mut test = |kind: &str, object: Value, decoded: bool| {
        writeln!(output, "{}", json!([kind, object, decoded])).unwrap();
    };
    let mut error = vectors["error/connection"].clone();
    error["id"] = Value::Null;
    let received = serde_json::from_value::<proto::ErrorMessage>(error.clone()).unwrap();
    assert_eq!(received.id, None);
    assert_eq!(json!(received), vectors["error/connection"]);
    test("error", error, true);
    for (sample, kind, field) in [
        ("params/run", "run", "interactive"),
        ("read/running", "read", "truncated"),
        ("tail/basic", "tail", "truncated"),
        ("progress/basic", "follow", "incomplete"),
        ("progress/basic", "follow", "unsaved"),
        ("session/running", "inspect", "size"),
    ] {
        let mut input = vectors[sample].clone();
        input.as_object_mut().unwrap().remove(field);
        for omitted in [true, false] {
            if !omitted {
                input[field] = Value::Null;
            }
            let v = input.clone();
            let accepted = match kind {
                "run" => Call::parse("run", v).unwrap().is_ok(),
                "read" => serde_json::from_value::<proto::Read>(v).is_ok(),
                "tail" => serde_json::from_value::<proto::Tail>(v).is_ok(),
                "follow" => serde_json::from_value::<proto::Progress>(v).is_ok(),
                "inspect" => serde_json::from_value::<proto::Session>(v)
                    .inspect(|s| assert_eq!(json!(s.size), json!({"policy":"latest"})))
                    .is_ok(),
                _ => unreachable!(),
            };
            assert_eq!(accepted, omitted);
            test(kind, input.clone(), accepted);
        }
    }
    for (v, expected) in [
        (json!({"code":0,"signal":"TERM"}), json!({"code":0})),
        (
            json!({"code":null,"signal":"TERM"}),
            json!({"signal":"TERM"}),
        ),
    ] {
        let exit: proto::Exit = serde_json::from_value(v.clone()).unwrap();
        assert_eq!(json!(exit), expected);
        test("exit", v, true);
    }
}
