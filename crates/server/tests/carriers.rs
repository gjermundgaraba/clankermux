use std::net::SocketAddr;
use std::time::Duration;

use futures_util::{SinkExt, StreamExt};
use proto::*;
use serde_json::json;
use testkit::*;
use testkit::{ClientWs, connect_ws};
use tokio::io::{AsyncReadExt, AsyncWriteExt};
use tokio::net::TcpStream;
use tokio_rustls::TlsConnector;
use tokio_tungstenite::tungstenite::http::StatusCode;
use tokio_tungstenite::tungstenite::{Bytes, Error as WsError, Message};

#[tokio::test]
async fn unix_bind_replaces_only_a_stale_socket() {
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("file");
    std::fs::write(&file, b"keep").unwrap();
    assert!(server::bind_unix(&file).is_err());
    assert_eq!(std::fs::read(&file).unwrap(), b"keep");

    let socket = dir.path().join("sock");
    let listener = server::bind_unix(&socket).unwrap();
    assert!(server::bind_unix(&socket).is_err());
    tokio::net::UnixStream::connect(&socket).await.unwrap();
    drop(listener);

    let link = dir.path().join("link");
    std::os::unix::fs::symlink(&socket, &link).unwrap();
    assert!(server::bind_unix(&link).is_err());
    assert_eq!(std::fs::read_link(&link).unwrap(), socket);
    let _listener = server::bind_unix(&socket).unwrap();
    tokio::net::UnixStream::connect(&socket).await.unwrap();
}

#[tokio::test]
async fn client_write_eof_still_delivers_the_last_reply() {
    let server = start(Limits::default());
    let mut c = client(&server).await;
    c.send_json(
        FrameType::Request,
        0,
        &json!({"id": 7, "method": "list", "params": {}}),
    )
    .await;
    c.stream.shutdown().await.unwrap();

    let mut bytes = Vec::new();
    tokio::time::timeout(Duration::from_secs(10), c.stream.read_to_end(&mut bytes))
        .await
        .expect("server EOF after the reply")
        .unwrap();
    let (header, body) = parse_frame(&bytes, c.max_frame).unwrap();
    assert_eq!(header.frame_type, FrameType::Reply);
    assert_eq!(serde_json::from_slice::<Reply>(body).unwrap().id, 7);
}

async fn full_attach(c: &mut Client) {
    let session = c
        .create(json!({"argv": ["/bin/sh", "-c", "echo over-the-wire; exec cat"]}))
        .await;
    wait_text(c, &session.id, "over-the-wire").await;
    c.open(
        1,
        json!({"session": session.id, "viewport": {"cols": 40, "rows": 8}}),
    )
    .await;
    let boot = c.bootstrap(1).await;
    assert!(boot.text().contains("over-the-wire"), "{:?}", boot.text());
    c.send(FrameType::Close, 1, &[]).await;
    assert_eq!(c.expect_closed(1).await, ClosedReason::Closed);
}

#[tokio::test(flavor = "multi_thread")]
async fn tcp_carries_frames() {
    let server = start(fast_limits());
    let addr = server.listen_tcp().await;
    let mut c = Client::over(TcpStream::connect(addr).await.unwrap());
    c.hello().await;
    full_attach(&mut c).await;
}

struct Ws {
    addr: SocketAddr,
    connector: TlsConnector,
}

async fn serve_ws(server: &Server, origins: Vec<String>) -> Ws {
    let (addr, connector) = server.listen_wss(origins).await;
    Ws { addr, connector }
}

impl Ws {
    async fn connect(&self, origin: Option<&str>) -> Result<ClientWs, WsError> {
        connect_ws(self.addr, &self.connector, "/any/path", origin).await
    }
}

fn refused(result: Result<ClientWs, WsError>) -> StatusCode {
    match result {
        Err(WsError::Http(response)) => response.status(),
        Ok(_) => panic!("upgrade accepted"),
        Err(other) => panic!("{other}"),
    }
}

#[tokio::test(flavor = "multi_thread")]
async fn the_websocket_admits_allowed_origins_only() {
    let server = start(fast_limits());
    let ws = serve_ws(&server, vec!["http://allowed".into()]).await;
    assert_eq!(refused(ws.connect(None).await), StatusCode::FORBIDDEN);
    assert_eq!(
        refused(ws.connect(Some("http://other")).await),
        StatusCode::FORBIDDEN
    );
    let accepted = ws.connect(Some("http://allowed")).await.unwrap();
    let mut c = Client::over(testkit::WsStream::new(
        accepted,
        Limits::default().max_frame,
    ));
    c.hello().await;
    full_attach(&mut c).await;

    let closed = serve_ws(&server, Vec::new()).await;
    assert_eq!(
        refused(closed.connect(Some("http://allowed")).await),
        StatusCode::FORBIDDEN
    );
}

async fn next(raw: &mut ClientWs) -> (Header, Vec<u8>) {
    let max_frame = Limits::default().max_frame;
    let message = tokio::time::timeout(Duration::from_secs(5), raw.next())
        .await
        .expect("a message in time")
        .expect("a message")
        .unwrap();
    let bytes = match message {
        Message::Binary(bytes) => bytes,
        other => panic!("{other:?}"),
    };
    let (header, payload) = parse_frame(&bytes, max_frame).unwrap();
    assert_eq!(HEADER_LEN + header.length as usize, bytes.len());
    (header, payload.to_vec())
}

fn json(frame_type: FrameType, body: &serde_json::Value) -> Message {
    Message::Binary(encode_frame(frame_type, 0, &serde_json::to_vec(body).unwrap()).into())
}

async fn greeted(ws: &Ws) -> ClientWs {
    let mut raw = ws.connect(Some("http://allowed")).await.unwrap();
    raw.send(json(
        FrameType::Hello,
        &json!({"version": VERSION, "client": {"name": "raw", "version": "0"}, "capabilities": [],
            "engine": ghostty_vt::ENGINE}),
    ))
    .await
    .unwrap();
    assert_eq!(next(&mut raw).await.0.frame_type, FrameType::Welcome);
    raw
}

async fn ends_with_protocol_error(raw: &mut ClientWs) -> String {
    let max_frame = Limits::default().max_frame;
    let mut error = None;
    loop {
        let message = tokio::time::timeout(Duration::from_secs(5), raw.next())
            .await
            .expect("the close in time");
        match message {
            None | Some(Err(_) | Ok(Message::Close(_))) => break,
            Some(Ok(Message::Binary(bytes))) => {
                let (header, payload) = parse_frame(&bytes, max_frame).unwrap();
                match header.frame_type {
                    FrameType::Reply => panic!("a reply to a bad message"),
                    FrameType::Error if header.channel == 0 => {
                        let message: ErrorMessage = serde_json::from_slice(payload).unwrap();
                        assert_eq!(message.code, ErrorCode::ProtocolError, "{message:?}");
                        error = Some(message.message);
                    }
                    _ => {}
                }
            }
            Some(Ok(_)) => {}
        }
    }
    error.expect("ERROR protocol_error before the close")
}

#[tokio::test(flavor = "multi_thread")]
async fn websocket_control_messages_leave_the_connection_open() {
    let server = start(fast_limits());
    let ws = serve_ws(&server, vec!["http://allowed".into()]).await;
    let mut raw = greeted(&ws).await;
    let ping = Bytes::from_static(b"ping");
    raw.send(Message::Ping(ping.clone())).await.unwrap();
    let response = tokio::time::timeout(Duration::from_secs(5), raw.next())
        .await
        .expect("the server answers pings")
        .unwrap()
        .unwrap();
    assert_eq!(response, Message::Pong(ping));
    raw.send(Message::Pong(Bytes::new())).await.unwrap();
    raw.send(json(
        FrameType::Request,
        &json!({"id":1, "method":"list", "params":{}}),
    ))
    .await
    .unwrap();
    assert_eq!(next(&mut raw).await.0.frame_type, FrameType::Reply);
}

#[tokio::test(flavor = "multi_thread")]
async fn each_message_is_exactly_one_frame() {
    let server = start(fast_limits());
    let ws = serve_ws(&server, vec!["http://allowed".into()]).await;
    let mut raw = greeted(&ws).await;
    raw.send(json(
        FrameType::Request,
        &json!({"id": 1, "method": "create", "params": {"argv": ["/bin/cat"]}}),
    ))
    .await
    .unwrap();
    let (header, payload) = next(&mut raw).await;
    assert_eq!(header.frame_type, FrameType::Reply);
    let reply: Reply = serde_json::from_slice(&payload).unwrap();
    let session: Session = serde_json::from_value(reply.result).unwrap();
    raw.send(Message::Binary(
        encode_frame(
            FrameType::Open,
            1,
            &serde_json::to_vec(
                &json!({"session": session.id, "viewport": {"cols": 20, "rows": 5}}),
            )
            .unwrap(),
        )
        .into(),
    ))
    .await
    .unwrap();
    let mut seen = Vec::new();
    loop {
        let (header, payload) = next(&mut raw).await;
        assert_ne!(
            header.frame_type,
            FrameType::Error,
            "{}",
            String::from_utf8_lossy(&payload)
        );
        seen.push(header.frame_type);
        if header.frame_type == FrameType::SnapshotEnd {
            break;
        }
    }
    assert_eq!(seen[0], FrameType::Attached);
    assert!(seen.contains(&FrameType::SnapshotReady));

    let mut two = encode_frame(
        FrameType::Request,
        0,
        br#"{"id":2,"method":"list","params":{}}"#,
    );
    two.extend(encode_frame(
        FrameType::Request,
        0,
        br#"{"id":3,"method":"list","params":{}}"#,
    ));
    raw.send(Message::Binary(two.into())).await.unwrap();
    assert_eq!(
        ends_with_protocol_error(&mut raw).await,
        "frame length 36 with 82 payload bytes"
    );

    let mut raw = greeted(&ws).await;
    raw.send(Message::Text("hello".into())).await.unwrap();
    assert!(
        ends_with_protocol_error(&mut raw)
            .await
            .contains("binary messages")
    );

    for short in [&b"\x02\x00\x00\x00\x00"[..], &b""[..]] {
        let mut raw = greeted(&ws).await;
        raw.send(Message::Binary(short.to_vec().into()))
            .await
            .unwrap();
        assert_eq!(
            ends_with_protocol_error(&mut raw).await,
            "message shorter than a frame header",
            "{short:?}"
        );
    }

    let mut raw = greeted(&ws).await;
    let over = vec![0u8; proto::cap(Limits::default().max_frame) + HEADER_LEN + 1];
    let _ = raw.send(Message::Binary(over.into())).await;
    assert!(
        ends_with_protocol_error(&mut raw)
            .await
            .contains("too long")
    );

    let mut raw = greeted(&ws).await;
    let mut bad = encode_frame(FrameType::Request, 0, b"{}");
    bad[0] = 0x7f;
    raw.send(Message::Binary(bad.into())).await.unwrap();
    assert_eq!(
        ends_with_protocol_error(&mut raw).await,
        "unknown frame type 0x7f"
    );
}

#[tokio::test(flavor = "multi_thread")]
async fn a_silent_connection_closes_within_hello_timeout() {
    let server = start(fast_limits());
    let ws = serve_ws(&server, vec!["http://allowed".into()]).await;
    let started = std::time::Instant::now();
    let mut tcp = TcpStream::connect(ws.addr).await.unwrap();
    let mut byte = [0u8; 1];
    let read = tokio::time::timeout(Duration::from_secs(5), tcp.read(&mut byte))
        .await
        .expect("the server closes");
    assert!(matches!(read, Ok(0) | Err(_)), "{read:?}");
    let elapsed = started.elapsed();
    assert!(
        elapsed >= Duration::from_millis(250) && elapsed < Duration::from_secs(2),
        "{elapsed:?}"
    );
}

async fn proxy_client(addr: SocketAddr, access: &[&str]) -> Result<Client, WsError> {
    use tokio_tungstenite::tungstenite::client::IntoClientRequest;
    let stream = TcpStream::connect(addr).await.unwrap();
    let mut request = format!("ws://{addr}/").into_client_request().unwrap();
    for value in access {
        request
            .headers_mut()
            .append("x-clankermux-access", value.parse().unwrap());
    }
    let (ws, _) = tokio_tungstenite::client_async(request, stream).await?;
    let mut client = Client::over(testkit::WsStream::new(ws, Limits::default().max_frame));
    let welcome = client.hello().await;
    assert_eq!(
        welcome.capabilities.iter().any(|s| s == "session-scoped"),
        access[0].contains(':')
    );
    Ok(client)
}

async fn assert_watch(client: &mut Client, session: &str) {
    client.send(FrameType::Input, 1, b"x").await;
    assert_eq!(client.expect_error(1).await, ErrorCode::ReadOnly);
    client
        .send_json(FrameType::Viewport, 1, &json!({"cols":130,"rows":24}))
        .await;
    assert_eq!(client.expect_error(1).await, ErrorCode::ReadOnly);
    let paste = json!({"session":session,"text":"paste","paste":true});
    assert_eq!(client.err("send", paste).await, ErrorCode::ReadOnly);
}

#[tokio::test(flavor = "multi_thread")]
async fn proxy_restricts_watch_and_interactive_connections() {
    let server = start(Limits::default());
    let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
    let addr = listener.local_addr().unwrap();
    let task = tokio::spawn(server::ws::serve_proxy(listener, server.registry.clone()));
    for access in [
        &[][..],
        &["watch:"],
        &["interact:invalid"],
        &["control:00000000-0000-0000-0000-000000000000"],
        &["control", "watch"],
    ] {
        assert!(
            matches!(proxy_client(addr, access).await, Err(WsError::Http(response)) if response.status()==StatusCode::FORBIDDEN),
            "{access:?}"
        );
    }
    let mut admin = proxy_client(addr, &["control"]).await.unwrap();
    let session = admin.create(json!({"argv":["/bin/cat"]})).await;
    for mode in ["watch", "interact"] {
        let mut client = proxy_client(addr, &[mode]).await.unwrap();
        let send = json!({"session":session.id,"text":"paste\n"});
        client.request("list", json!({})).await.unwrap();
        for method in ["create", "unknown"] {
            assert_eq!(
                client.request(method, json!({})).await.unwrap_err().code,
                ErrorCode::ReadOnly,
                "{mode} {method}"
            );
        }
        assert_eq!(
            client.request("send", send.clone()).await.unwrap_err().code,
            ErrorCode::ReadOnly
        );
        client
            .open(1, json!({"session":session.id,"read_only":false}))
            .await;
        client.bootstrap(1).await;
        for method in ["ack", "record"] {
            assert_eq!(
                client
                    .request(method, json!({"session":session.id}))
                    .await
                    .unwrap_err()
                    .code,
                ErrorCode::ReadOnly,
                "{mode} {method}"
            );
        }
        if mode == "watch" {
            assert_watch(&mut client, &session.id).await;
        } else {
            let other = admin.create(json!({"argv":["/bin/cat"]})).await;
            let elsewhere = json!({"session":other.id,"text":"paste\n"});
            assert_eq!(
                client.err("send", elsewhere.clone()).await,
                ErrorCode::ReadOnly
            );
            client
                .open(2, json!({"session":other.id,"read_only":true}))
                .await;
            client.bootstrap(2).await;
            assert_eq!(client.err("send", elsewhere).await, ErrorCode::ReadOnly);
            client
                .send_json(
                    FrameType::Request,
                    0,
                    &json!({"id":42,"method":"send","params":send}),
                )
                .await;
            wait_text(&mut admin, &session.id, "paste").await;
        }
    }
    task.abort();
}

#[tokio::test(flavor = "multi_thread")]
async fn proxy_binds_a_connection_to_one_session() {
    let server = start(Limits::default());
    let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
    let addr = listener.local_addr().unwrap();
    let task = tokio::spawn(server::ws::serve_proxy(listener, server.registry.clone()));
    let mut admin = client(&server).await;
    let other = admin.create(json!({"argv":["/bin/cat"]})).await;
    for mode in ["watch", "interact"] {
        let selected = admin.create(json!({"argv":["/bin/cat"]})).await;
        let mut viewer = proxy_client(addr, &[&format!("{mode}:{}", selected.id)])
            .await
            .unwrap();
        for (method, params) in [
            ("list", json!({})),
            ("subscribe", json!({})),
            ("run", json!({"argv":["/bin/true"]})),
            ("follow", json!({"session":selected.id,"after":0})),
            ("stop", json!({"session":selected.id})),
            ("inspect", json!({"session":other.id})),
            ("read", json!({"session":other.id})),
            ("tail", json!({"session":other.id,"after":0})),
            ("resize", json!({"session":selected.id,"cols":120})),
        ] {
            assert_eq!(
                viewer.err(method, params).await,
                ErrorCode::ReadOnly,
                "{mode} {method}"
            );
        }
        assert_eq!(viewer.inspect(&selected.id).await.id, selected.id);
        viewer
            .open(
                1,
                json!({"session":selected.id,"read_only":false,"viewport":{"cols":120,"rows":24}}),
            )
            .await;
        let boot = viewer.bootstrap(1).await;
        assert_eq!(boot.attached.session.id, selected.id);
        let absent = uuid::Uuid::nil().to_string();
        for session in [&other.id, &absent] {
            viewer.open(2, json!({"session": session})).await;
            let (header, error) = viewer.recv_json().await;
            assert_eq!((header.channel, header.frame_type), (2, FrameType::Error));
            assert_eq!(
                error,
                json!({
                    "code": "invalid_request",
                    "message": "operation not allowed on this connection"
                })
            );
        }
        assert_eq!(admin.inspect(&other.id).await.attachments, []);
        viewer
            .open(2, json!({"session": selected.id, "read_only": true}))
            .await;
        assert_eq!(viewer.bootstrap(2).await.attached.session.id, selected.id);
        viewer.send(FrameType::Close, 2, &[]).await;
        assert_eq!(viewer.expect_closed(2).await, ClosedReason::Closed);

        let mut missing = proxy_client(addr, &[&format!("{mode}:{absent}")])
            .await
            .unwrap();
        missing.open(1, json!({"session": absent})).await;
        assert_eq!(missing.expect_error(1).await, ErrorCode::NoSuchSession);

        assert_eq!(
            viewer
                .err("send", json!({"session":other.id,"text":"wrong"}))
                .await,
            ErrorCode::ReadOnly
        );
        if mode == "watch" {
            assert_watch(&mut viewer, &selected.id).await;
            assert_eq!(admin.inspect(&selected.id).await.cols, selected.cols);
            admin
                .ok("send", json!({"session": selected.id, "text":"visible\n"}))
                .await;
            viewer.output_until(1, b"visible").await;
        } else {
            viewer.send(FrameType::Input, 1, b"joined\n").await;
            wait_text(&mut admin, &selected.id, "joined").await;
        }
    }
    task.abort();
}
