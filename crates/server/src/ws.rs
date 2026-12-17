use std::io;
use std::sync::Arc;
use std::time::Duration;

use futures_util::{
    SinkExt, StreamExt,
    stream::{SplitSink, SplitStream},
};
use proto::{HEADER_LEN, Header, parse_frame};
use tokio::io::{AsyncRead, AsyncWrite};
use tokio::net::TcpListener;
use tokio_tungstenite::WebSocketStream;
use tokio_tungstenite::tungstenite::handshake::server::{ErrorResponse, Request, Response};
use tokio_tungstenite::tungstenite::http::StatusCode;
use tokio_tungstenite::tungstenite::protocol::WebSocketConfig;
use tokio_tungstenite::tungstenite::{Bytes, Message};

use crate::Registry;
use crate::connection::{Access, FrameReader, FrameWriter, invalid, serve_with_access};
use crate::tls::Tls;

fn proxy_access(request: &Request) -> Result<Access, Option<&'static str>> {
    let mut values = request.headers().get_all("x-clankermux-access").iter();
    let value = values.next().ok_or(None)?.to_str().map_err(|_| None)?;
    if values.next().is_some() {
        return Err(None);
    }
    let (mode, session) = match value.split_once(':') {
        Some((mode, id)) => {
            let uuid = uuid::Uuid::try_parse(id).map_err(|_| None)?;
            if uuid.to_string() != id {
                return Err(None);
            }
            (mode, Some(id.to_owned()))
        }
        None => (value, None),
    };
    match mode {
        "watch" => Ok(Access::Watch(session)),
        "interact" => Ok(Access::Interact(session)),
        "control" if session.is_none() => Ok(Access::Control),
        _ => Err(None),
    }
}

/// A trusted reverse proxy authenticates clients and sets the access header.
pub async fn serve_proxy(listener: TcpListener, registry: Arc<Registry>) -> io::Result<()> {
    if !listener.local_addr()?.ip().is_loopback() {
        return Err(invalid("proxy must listen on loopback"));
    }
    let limits = registry.config.limits;
    let timeout = Duration::from_millis(limits.hello_timeout);
    let connections = registry.connections.clone();
    crate::serve_tcp_with(listener, connections, move |stream, accepted| {
        let registry = registry.clone();
        async move {
            let handshake = upgrade(stream, limits.max_frame, proxy_access);
            if let Ok(Ok((ws, access))) =
                tokio::time::timeout_at(accepted + timeout, handshake).await
            {
                serve_socket(ws, registry, accepted, access).await;
            }
        }
    })
    .await
}

pub async fn serve_ws(
    listener: TcpListener,
    registry: Arc<Registry>,
    tls: Arc<Tls>,
    origins: Vec<String>,
) -> io::Result<()> {
    let origins = Arc::new(origins);
    let limits = registry.config.limits;
    let timeout = Duration::from_millis(limits.hello_timeout);
    let connections = registry.connections.clone();
    crate::serve_tcp_with(listener, connections, move |stream, accepted| {
        let acceptor = tls.acceptor();
        let registry = registry.clone();
        let origins = origins.clone();
        async move {
            let handshake = async {
                let stream = acceptor.accept(stream).await?;
                upgrade(stream, limits.max_frame, |request| {
                    request
                        .headers()
                        .get("origin")
                        .and_then(|v| v.to_str().ok())
                        .and_then(|v| origin(v).ok())
                        .filter(|o| origins.contains(o))
                        .map(|_| Access::Control)
                        .ok_or(Some("origin not allowed"))
                })
                .await
            };
            match tokio::time::timeout_at(accepted + timeout, handshake).await {
                Ok(Ok((ws, access))) => serve_socket(ws, registry, accepted, access).await,
                Ok(Err(error)) => tracing::debug!(%error, "WebSocket handshake failed"),
                Err(_) => tracing::debug!("WebSocket handshake timed out"),
            }
        }
    })
    .await
}

async fn upgrade<S: AsyncRead + AsyncWrite + Unpin>(
    stream: S,
    max_frame: u64,
    authorize: impl FnOnce(&Request) -> Result<Access, Option<&'static str>> + Unpin,
) -> io::Result<(WebSocketStream<S>, Access)> {
    let mut granted = None;
    let check = |request: &Request, response: Response| {
        let access = authorize(request).map_err(|body| {
            let mut refused = ErrorResponse::new(body.map(str::to_owned));
            *refused.status_mut() = StatusCode::FORBIDDEN;
            refused
        })?;
        granted = Some(access);
        Ok(response)
    };
    let ceiling = message_ceiling(max_frame);
    let config = WebSocketConfig::default()
        .read_buffer_size(8 * 1024)
        .max_message_size(Some(ceiling))
        .max_frame_size(Some(ceiling));
    let ws = tokio_tungstenite::accept_hdr_async_with_config(stream, check, Some(config))
        .await
        .map_err(other)?;
    let access = granted.expect("successful upgrade ran the authorization callback");
    Ok((ws, access))
}

async fn serve_socket<S: AsyncRead + AsyncWrite + Unpin + Send + 'static>(
    socket: WebSocketStream<S>,
    registry: Arc<Registry>,
    accepted: tokio::time::Instant,
    access: Access,
) {
    let (writer, reader) = socket.split();
    serve_with_access(reader, writer, registry, accepted, access).await;
}

impl<S: AsyncRead + AsyncWrite + Unpin + Send> FrameReader for SplitStream<WebSocketStream<S>> {
    type Payload = Bytes;

    async fn read_frame(&mut self, max_frame: u64) -> io::Result<Option<(Header, Bytes)>> {
        while let Some(message) = self.next().await {
            match message.map_err(other)? {
                Message::Binary(bytes) => {
                    let (header, _) = parse_frame(&bytes, max_frame).map_err(invalid)?;
                    return Ok(Some((header, bytes.slice(HEADER_LEN..))));
                }
                Message::Ping(_) | Message::Pong(_) => {}
                Message::Close(_) => break,
                _ => return Err(invalid("frames travel as binary messages")),
            }
        }
        Ok(None)
    }
}

impl<S: AsyncRead + AsyncWrite + Unpin + Send + 'static> FrameWriter
    for SplitSink<WebSocketStream<S>, Message>
{
    async fn send_frame(&mut self, frame: Vec<u8>) -> io::Result<()> {
        self.send(Message::Binary(frame.into()))
            .await
            .map_err(other)
    }

    async fn finish(&mut self) -> io::Result<()> {
        self.close().await.map_err(other)
    }
}

/// Normalizes a browser origin to lowercase scheme and host, omitting a
/// default port and trailing slash. Accepts the opaque origin `null`.
pub fn origin(text: &str) -> Result<String, String> {
    if text == "null" {
        return Ok(text.into());
    }
    let bad = || format!("{text:?} is not an origin (scheme://host[:port])");
    let (scheme, rest) = text.split_once("://").ok_or_else(bad)?;
    let rest = rest.strip_suffix('/').unwrap_or(rest);
    if scheme.is_empty()
        || !scheme
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b"+-.".contains(&b))
        || rest.is_empty()
        || rest.contains(['/', '?', '#', '@'])
    {
        return Err(bad());
    }
    let scheme = scheme.to_ascii_lowercase();
    let (host, port) = match rest.rsplit_once(':') {
        Some((host, port)) if !rest.ends_with(']') => {
            (host, Some(port.parse::<u16>().map_err(|_| bad())?))
        }
        _ => (rest, None),
    };
    let default = match scheme.as_str() {
        "http" | "ws" => Some(80),
        "https" | "wss" => Some(443),
        _ => None,
    };
    let host = host.to_ascii_lowercase();
    Ok(match port {
        Some(port) if Some(port) != default => format!("{scheme}://{host}:{port}"),
        _ => format!("{scheme}://{host}"),
    })
}

fn message_ceiling(max_frame: u64) -> usize {
    usize::try_from(max_frame).map_or(usize::MAX, |n| n.saturating_add(HEADER_LEN))
}

fn other(error: tokio_tungstenite::tungstenite::Error) -> io::Error {
    use tokio_tungstenite::tungstenite::Error;
    match error {
        Error::Io(e) => e,
        Error::Capacity(e) => invalid(e),
        e => io::Error::other(e),
    }
}

#[cfg(test)]
mod tests {
    use super::origin;

    #[test]
    fn origins_take_the_form_browsers_send() {
        for (given, expected) in [
            ("http://page.test", "http://page.test"),
            ("HTTP://Page.Test/", "http://page.test"),
            ("https://node.ts.net:443", "https://node.ts.net"),
            ("http://127.0.0.1:8787/", "http://127.0.0.1:8787"),
            ("http://[::1]:8787", "http://[::1]:8787"),
            ("http://[::1]", "http://[::1]"),
            ("null", "null"),
        ] {
            assert_eq!(origin(given).as_deref(), Ok(expected), "{given}");
        }
        for bad in [
            "page.test",
            "http://",
            "http://page.test/app",
            "http://page.test:port",
            "http://user@page.test",
        ] {
            assert!(origin(bad).is_err(), "{bad}");
        }
    }
}
