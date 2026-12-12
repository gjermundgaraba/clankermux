use std::io;
use std::pin::Pin;
use std::sync::Arc;
use std::task::{Context, Poll, ready};
use std::time::Duration;

use futures_util::{Sink, Stream};
use proto::{HEADER_LEN, parse_frame, parse_header};
use tokio::io::{AsyncRead, AsyncWrite, ReadBuf};
use tokio::net::TcpListener;
use tokio_tungstenite::WebSocketStream;
use tokio_tungstenite::tungstenite::handshake::server::{ErrorResponse, Request, Response};
use tokio_tungstenite::tungstenite::http::{HeaderValue, StatusCode};
use tokio_tungstenite::tungstenite::protocol::WebSocketConfig;
use tokio_tungstenite::tungstenite::{Bytes, Message};

use crate::Registry;
use crate::connection::{Access, serve_with_access};
use crate::tls::Tls;

fn proxy_access(request: &Request) -> Result<Access, Option<&'static str>> {
    match request
        .headers()
        .get("x-clankermux-access")
        .map(HeaderValue::as_bytes)
    {
        Some(b"watch") => Ok(Access::Watch),
        Some(b"interact") => Ok(Access::Interact),
        Some(b"control") => Ok(Access::Control),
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
                serve_with_access(ws, registry, accepted, access).await;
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
                Ok(Ok((ws, access))) => serve_with_access(ws, registry, accepted, access).await,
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
) -> io::Result<(WsStream<S>, Access)> {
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
        .max_message_size(Some(ceiling))
        .max_frame_size(Some(ceiling));
    let ws = tokio_tungstenite::accept_hdr_async_with_config(stream, check, Some(config))
        .await
        .map_err(other)?;
    let access = granted.expect("successful upgrade ran the authorization callback");
    Ok((WsStream::new(ws, max_frame), access))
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

pub struct WsStream<S> {
    ws: WebSocketStream<S>,
    max_frame: u64,
    incoming: Bytes,
    pos: usize,
    outgoing: Vec<u8>,
}

impl<S> WsStream<S> {
    pub fn new(ws: WebSocketStream<S>, max_frame: u64) -> Self {
        Self {
            ws,
            max_frame,
            incoming: Bytes::new(),
            pos: 0,
            outgoing: Vec::new(),
        }
    }
}

fn frame_len(bytes: &[u8], max_frame: u64) -> Option<usize> {
    let head = bytes.get(..HEADER_LEN)?;
    let header = parse_header(head.try_into().unwrap(), max_frame).ok()?;
    Some(HEADER_LEN + header.length as usize)
}

fn other(error: tokio_tungstenite::tungstenite::Error) -> io::Error {
    use tokio_tungstenite::tungstenite::Error;
    match error {
        Error::Io(e) => e,
        Error::Capacity(e) => io::Error::new(io::ErrorKind::InvalidData, e.to_string()),
        e => io::Error::other(e),
    }
}

fn invalid(error: impl Into<Box<dyn std::error::Error + Send + Sync>>) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, error)
}

impl<S: AsyncRead + AsyncWrite + Unpin> AsyncRead for WsStream<S> {
    fn poll_read(
        self: Pin<&mut Self>,
        cx: &mut Context<'_>,
        buf: &mut ReadBuf<'_>,
    ) -> Poll<io::Result<()>> {
        let this = self.get_mut();
        loop {
            if this.pos < this.incoming.len() {
                let n = buf.remaining().min(this.incoming.len() - this.pos);
                buf.put_slice(&this.incoming[this.pos..this.pos + n]);
                this.pos += n;
                return Poll::Ready(Ok(()));
            }
            match ready!(Pin::new(&mut this.ws).poll_next(cx)) {
                Some(Ok(Message::Binary(bytes))) => {
                    if let Err(error) = parse_frame(&bytes, this.max_frame) {
                        return Poll::Ready(Err(invalid(error)));
                    }
                    this.incoming = bytes;
                    this.pos = 0;
                }
                // tungstenite answers a ping with the next read.
                Some(Ok(Message::Ping(_) | Message::Pong(_))) => {}
                Some(Ok(Message::Close(_))) | None => return Poll::Ready(Ok(())),
                Some(Ok(_)) => {
                    return Poll::Ready(Err(invalid("frames travel as binary messages")));
                }
                Some(Err(e)) => return Poll::Ready(Err(other(e))),
            }
        }
    }
}

impl<S: AsyncRead + AsyncWrite + Unpin> WsStream<S> {
    fn send_frames(&mut self, cx: &mut Context<'_>) -> Poll<io::Result<()>> {
        while let Some(len) = frame_len(&self.outgoing, self.max_frame)
            && len <= self.outgoing.len()
        {
            ready!(Pin::new(&mut self.ws).poll_ready(cx)).map_err(other)?;
            let frame: Vec<u8> = self.outgoing.drain(..len).collect();
            Pin::new(&mut self.ws)
                .start_send(Message::Binary(frame.into()))
                .map_err(other)?;
        }
        Poll::Ready(Ok(()))
    }
}

impl<S: AsyncRead + AsyncWrite + Unpin> AsyncWrite for WsStream<S> {
    fn poll_write(
        self: Pin<&mut Self>,
        cx: &mut Context<'_>,
        buf: &[u8],
    ) -> Poll<io::Result<usize>> {
        let this = self.get_mut();
        ready!(this.send_frames(cx))?;
        this.outgoing.extend_from_slice(buf);
        if let Poll::Ready(Err(e)) = this.send_frames(cx) {
            return Poll::Ready(Err(e));
        }
        Poll::Ready(Ok(buf.len()))
    }

    fn poll_flush(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<io::Result<()>> {
        let this = self.get_mut();
        ready!(this.send_frames(cx))?;
        Pin::new(&mut this.ws).poll_flush(cx).map_err(other)
    }

    fn poll_shutdown(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<io::Result<()>> {
        Pin::new(&mut self.get_mut().ws)
            .poll_close(cx)
            .map_err(other)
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
