use schemars::{JsonSchema, Schema, SchemaGenerator};
use serde::{Deserialize, Serialize};

pub const HEADER_LEN: usize = 10;

macro_rules! frame_types {
    ($(
        $name:ident = $value:literal, $channel:ident, $payload:ident $(($schema:ty))?, $summary:literal;
    )*) => {
        #[derive(Debug, Clone, Copy, PartialEq, Eq)]
        #[repr(u8)]
        pub enum FrameType {
            $($name = $value,)*
        }

        impl FrameType {
            pub const ALL: &[FrameType] = &[$(FrameType::$name,)*];

            pub fn channel_kind(self) -> ChannelKind {
                match self {
                    $(FrameType::$name => ChannelKind::$channel,)*
                }
            }

            pub fn payload(self) -> Payload {
                match self {
                    $(FrameType::$name => Payload::$payload,)*
                }
            }

            pub fn summary(self) -> &'static str {
                match self {
                    $(FrameType::$name => $summary,)*
                }
            }

            /// The JSON Schema of a JSON payload, from `generator`.
            pub fn schema(self, generator: &mut SchemaGenerator) -> Option<Schema> {
                match self {
                    $($(FrameType::$name => Some(generator.subschema_for::<$schema>()),)?)*
                    _ => None,
                }
            }
        }
    };
}

frame_types! {
    Hello = 0x01, Control, Json(crate::Hello), "Opens the connection: version, client and engine";
    Request = 0x02, Control, Json(crate::Request), "A method call, answered by `REPLY` or `ERROR` with its `id`";
    Open = 0x10, Attachment, Json(crate::Open), "Attaches the channel to a session";
    Input = 0x11, Attachment, Raw, "Bytes for the PTY";
    Viewport = 0x12, Attachment, Json(crate::Viewport), "The attachment's size and profile";
    Close = 0x13, Attachment, Empty, "Detaches the channel";
    Welcome = 0x81, Control, Json(crate::Welcome), "Accepts the connection: the server's engine, incarnation and limits";
    Reply = 0x82, Control, Json(crate::Reply), "A method's result";
    Event = 0x83, Control, Json(crate::Numbered), "A change, once subscribed";
    Error = 0x8F, Either, Json(crate::ErrorMessage), "A request's or an attachment's failure, or the connection's end";
    Attached = 0x90, Attachment, Json(crate::Attached), "The attachment's start: snapshot or resume";
    Snapshot = 0x91, Attachment, Raw, "Snapshot bytes";
    SnapshotReady = 0x92, Attachment, Empty, "The snapshot holds the screen; stream frames may follow";
    SnapshotEnd = 0x93, Attachment, Empty, "The last snapshot byte was sent";
    Output = 0x94, Attachment, Raw, "`offset u64` and PTY bytes from that stream offset";
    Resized = 0x95, Attachment, Json(crate::Resized), "A size marker in the stream";
    Exited = 0x96, Attachment, Json(crate::Exited), "The end of the stream";
    Gap = 0x97, Attachment, Json(crate::Gap), "Bytes were not delivered; a new bootstrap follows";
    Closed = 0x99, Attachment, Json(crate::Closed), "The attachment ended";
}

impl FrameType {
    pub fn from_u8(byte: u8) -> Option<Self> {
        Self::ALL.iter().copied().find(|t| *t as u8 == byte)
    }

    pub fn is_server(self) -> bool {
        self as u8 & 0x80 != 0
    }

    pub fn allowed_on(self, channel: u32) -> bool {
        match self.channel_kind() {
            ChannelKind::Control => channel == 0,
            ChannelKind::Attachment => channel != 0,
            ChannelKind::Either => true,
        }
    }

    pub fn is_json(self) -> bool {
        self.payload() == Payload::Json
    }
}

/// What a frame's payload holds.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
#[serde(rename_all = "snake_case")]
pub enum Payload {
    Json,
    Raw,
    Empty,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ChannelKind {
    Control,
    Attachment,
    Either,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Header {
    pub frame_type: FrameType,
    pub channel: u32,
    pub length: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FrameError {
    UnknownType(u8),
    TooLong { length: u32, max_frame: u64 },
    Short,
    LengthMismatch { length: u32, payload: usize },
}

impl std::fmt::Display for FrameError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            FrameError::UnknownType(t) => write!(f, "unknown frame type 0x{t:02x}"),
            FrameError::TooLong { length, max_frame } => {
                write!(f, "frame length {length} exceeds max_frame {max_frame}")
            }
            FrameError::Short => write!(f, "message shorter than a frame header"),
            FrameError::LengthMismatch { length, payload } => {
                write!(f, "frame length {length} with {payload} payload bytes")
            }
        }
    }
}

impl std::error::Error for FrameError {}

pub(crate) fn encode_header(frame_type: FrameType, channel: u32, length: u32) -> [u8; HEADER_LEN] {
    let mut out = [0u8; HEADER_LEN];
    out[0] = frame_type as u8;
    out[2..6].copy_from_slice(&channel.to_le_bytes());
    out[6..10].copy_from_slice(&length.to_le_bytes());
    out
}

pub fn parse_header(bytes: &[u8; HEADER_LEN], max_frame: u64) -> Result<Header, FrameError> {
    let frame_type = FrameType::from_u8(bytes[0]).ok_or(FrameError::UnknownType(bytes[0]))?;
    let channel = u32::from_le_bytes([bytes[2], bytes[3], bytes[4], bytes[5]]);
    let length = u32::from_le_bytes([bytes[6], bytes[7], bytes[8], bytes[9]]);
    if u64::from(length) > max_frame {
        return Err(FrameError::TooLong { length, max_frame });
    }
    Ok(Header {
        frame_type,
        channel,
        length,
    })
}

pub fn encode_frame(frame_type: FrameType, channel: u32, payload: &[u8]) -> Vec<u8> {
    encode_parts(frame_type, channel, &[payload])
}

fn encode_parts(frame_type: FrameType, channel: u32, parts: &[&[u8]]) -> Vec<u8> {
    let length: usize = parts.iter().map(|part| part.len()).sum();
    let mut out = Vec::with_capacity(HEADER_LEN + length);
    out.extend_from_slice(&encode_header(
        frame_type,
        channel,
        u32::try_from(length).expect("frame payload longer than u32"),
    ));
    for part in parts {
        out.extend_from_slice(part);
    }
    out
}

/// Encoded byte length of one character inside a JSON string.
#[inline]
pub const fn json_char_len(ch: char) -> usize {
    match ch {
        '"' | '\\' | '\n' | '\r' | '\t' | '\u{08}' | '\u{0c}' => 2,
        '\0'..='\u{1f}' => 6,
        _ => ch.len_utf8(),
    }
}

pub fn encode_json_frame<T: serde::Serialize>(
    frame_type: FrameType,
    channel: u32,
    body: &T,
) -> Vec<u8> {
    encode_json_frame_with_capacity(frame_type, channel, body, 128)
}

pub fn encode_json_frame_with_capacity<T: serde::Serialize>(
    frame_type: FrameType,
    channel: u32,
    body: &T,
    capacity: usize,
) -> Vec<u8> {
    let mut frame = Vec::with_capacity(capacity);
    frame.resize(HEADER_LEN, 0);
    serde_json::to_writer(&mut frame, body).expect("serializable");
    let length = u32::try_from(frame.len() - HEADER_LEN).expect("frame payload longer than u32");
    frame[..HEADER_LEN].copy_from_slice(&encode_header(frame_type, channel, length));
    frame
}

pub fn parse_frame(message: &[u8], max_frame: u64) -> Result<(Header, &[u8]), FrameError> {
    let (head, payload) = message
        .split_at_checked(HEADER_LEN)
        .ok_or(FrameError::Short)?;
    let header = parse_header(head.try_into().unwrap(), max_frame)?;
    if header.length as usize != payload.len() {
        return Err(FrameError::LengthMismatch {
            length: header.length,
            payload: payload.len(),
        });
    }
    Ok((header, payload))
}

#[derive(Debug, Default)]
pub struct FrameDecoder {
    buf: Vec<u8>,
    pos: usize,
}

impl FrameDecoder {
    pub fn push(&mut self, bytes: &[u8]) {
        self.buf.extend_from_slice(bytes);
    }

    /// The next complete frame, if buffered. A header error poisons the
    /// stream: the caller closes the connection.
    pub fn next_frame(&mut self, max_frame: u64) -> Result<Option<(Header, Vec<u8>)>, FrameError> {
        let Some(head) = self.buf.get(self.pos..self.pos + HEADER_LEN) else {
            self.compact();
            return Ok(None);
        };
        let header = parse_header(head.try_into().unwrap(), max_frame)?;
        let start = self.pos + HEADER_LEN;
        let end = start + header.length as usize;
        if end > self.buf.len() {
            self.compact();
            return Ok(None);
        }
        let payload = self.buf[start..end].to_vec();
        self.pos = end;
        Ok(Some((header, payload)))
    }

    fn compact(&mut self) {
        self.buf.drain(..self.pos);
        self.pos = 0;
    }
}

pub const OUTPUT_OFFSET_LEN: usize = 8;

pub fn encode_output(offset: u64, bytes: &[u8]) -> Vec<u8> {
    [&offset.to_le_bytes()[..], bytes].concat()
}

/// The `OUTPUT` frame for `first` then `second`, the two halves a ring
/// buffer's slice can come in.
pub fn encode_output_frame(channel: u32, offset: u64, first: &[u8], second: &[u8]) -> Vec<u8> {
    encode_parts(
        FrameType::Output,
        channel,
        &[&offset.to_le_bytes(), first, second],
    )
}

pub fn parse_output(payload: &[u8]) -> Option<(u64, &[u8])> {
    let (head, bytes) = payload.split_at_checked(OUTPUT_OFFSET_LEN)?;
    Some((u64::from_le_bytes(head.try_into().unwrap()), bytes))
}
