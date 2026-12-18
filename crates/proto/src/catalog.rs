use std::collections::{BTreeMap, BTreeSet};

use schemars::generate::SchemaSettings;
use schemars::{JsonSchema, SchemaGenerator};
use serde::{Deserialize, Serialize};
use serde_json::{Map, Value, json};

use crate::{
    AckParams, Acked, CancelParams, Cancelled, ChannelKind, CreateParams, DetachParams, Empty,
    ErrorCode, FollowParams, FrameType, LabelParams, ListParams, Page, Payload, Progress, Read,
    ReadParams, RecordParams, Recorded, ResizeParams, RunParams, SendParams, Sent, Session,
    SessionParams, SignalParams, Started, SubscribeParams, Subscribed, Tail, TailParams, VERSION,
    WaitParams, Waited,
};

pub(crate) const VECTORS: &str = include_str!("../vectors/messages.json");

/// What a method does to the server's state.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
#[serde(rename_all = "snake_case")]
pub enum Class {
    /// Answers from the server's state and changes nothing.
    Read,
    /// Changes a session, an attachment or a pending request.
    Mutation,
    /// Starts frames that follow the reply on the connection.
    Stream,
}

/// Minimum access for a method on the trusted proxy. Interact requires a
/// writable attachment to the requested session on this connection.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
#[serde(rename_all = "snake_case")]
pub enum MethodAccess {
    Watch,
    Interact,
    Control,
}

crate::message::wire_display!(Class, Direction, MethodAccess, Payload);

/// `describe`: one method, or the whole catalog.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
#[serde(deny_unknown_fields)]
pub struct DescribeParams {
    /// A method's name; absent: every method.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub method: Option<String>,
}

/// The `describe {}` result.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema)]
pub struct Catalog {
    /// The protocol version, as in `WELCOME`.
    pub protocol: u32,
    /// The server's release.
    pub version: String,
    pub methods: Vec<MethodInfo>,
    pub events: Vec<EventInfo>,
    pub frames: Vec<FrameInfo>,
    pub errors: Vec<ErrorInfo>,
    /// The schemas the others refer to, as `#/$defs/NAME`.
    #[serde(rename = "$defs")]
    pub defs: Map<String, Value>,
}

/// The `describe {method}` result: the method and the schemas it refers
/// to.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema)]
pub struct Description {
    /// The protocol version, as in `WELCOME`.
    pub protocol: u32,
    /// The server's release.
    pub version: String,
    pub method: MethodInfo,
    /// The schemas `method` refers to, as `#/$defs/NAME`.
    #[serde(rename = "$defs")]
    pub defs: Map<String, Value>,
}

/// The `describe` result: `Description` with `method`, else `Catalog`.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema)]
#[serde(untagged)]
pub enum Described {
    Method(Description),
    Catalog(Catalog),
}

/// One method of `REQUEST`.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema)]
pub struct MethodInfo {
    pub name: String,
    pub class: Class,
    pub access: MethodAccess,
    pub summary: String,
    /// JSON Schema of `params`; objects refuse undefined fields.
    pub params: Value,
    /// JSON Schema of `REPLY.result`; objects may gain fields.
    pub result: Value,
    /// The codes its `ERROR` can carry.
    pub errors: Vec<ErrorCode>,
    pub examples: Vec<Example>,
}

/// A request's `params` and the `result` of its reply.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema)]
pub struct Example {
    pub params: Value,
    pub result: Value,
}

/// One kind of `EVENT`.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema)]
pub struct EventInfo {
    /// The `event` field.
    pub name: String,
    pub summary: String,
    /// JSON Schema of the event, without `seq`.
    pub schema: Value,
    /// `EVENT` payloads, with `seq`.
    pub examples: Vec<Value>,
}

/// Which side sends a frame.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
#[serde(rename_all = "snake_case")]
pub enum Direction {
    Client,
    Server,
}

/// One frame type.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema)]
pub struct FrameInfo {
    pub name: String,
    /// The header's `type` byte.
    #[serde(rename = "type")]
    pub frame_type: u8,
    pub direction: Direction,
    /// `0` for control, `n` for an attachment, `0 or n` for either.
    pub channel: String,
    pub payload: Payload,
    pub summary: String,
    /// JSON Schema of a JSON payload.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub schema: Option<Value>,
}

/// One error code.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema)]
pub struct ErrorInfo {
    pub code: ErrorCode,
    pub summary: String,
}

struct Spec {
    name: &'static str,
    class: Class,
    access: MethodAccess,
    params: fn(&mut SchemaGenerator) -> schemars::Schema,
    result: fn(&mut SchemaGenerator) -> schemars::Schema,
    errors: &'static [ErrorCode],
    examples: &'static [(&'static str, &'static str)],
    summary: &'static str,
}

macro_rules! methods {
    ($(
        $variant:ident $name:literal $class:ident $access:ident ($params:ty) -> $result:ty,
        errors [$($error:ident),*],
        examples [$(($p:literal, $r:literal)),*],
        $summary:literal;
    )*) => {
        fn specs() -> Vec<Spec> {
            vec![$(Spec {
                name: $name,
                class: Class::$class,
                access: MethodAccess::$access,
                params: |g| g.subschema_for::<$params>(),
                result: |g| g.subschema_for::<$result>(),
                errors: &[$(ErrorCode::$error),*],
                examples: &[$(($p, $r)),*],
                summary: $summary,
            }),*]
        }

        pub fn method_access(method: &str) -> Option<MethodAccess> {
            match method {
                $($name => Some(MethodAccess::$access),)*
                _ => None,
            }
        }

        /// A request's method, with its params.
        #[derive(Debug, Clone, PartialEq)]
        pub enum Call {
            $($variant($params),)*
        }

        impl Call {
            /// The call `method` names, with `params` as its type; `None`
            /// for a method the protocol does not define.
            pub fn parse(method: &str, params: Value) -> Option<Result<Call, serde_json::Error>> {
                Some(match method {
                    $($name => crate::message::object(params).map(Call::$variant),)*
                    _ => return None,
                })
            }
        }

        #[cfg(test)]
        pub(crate) fn typed() -> Vec<(&'static str, crate::tests::Check, crate::tests::Check)> {
            use crate::tests::same;
            vec![$(($name, same::<$params>, same::<$result>)),*]
        }
    };
}

methods! {
    Run "run" Mutation Control (RunParams) -> Started,
        errors [InvalidRequest, LimitExceeded, Internal],
        examples [("params/run", "started/basic")],
        "Starts a logged command. Only interactive commands allocate a terminal.";
    Follow "follow" Read Control (FollowParams) -> Progress,
        errors [InvalidRequest, NoSuchSession, Cancelled, Internal],
        examples [("params/follow", "progress/basic")],
        "Waits for exit or a timeout and returns a bounded suffix of the command log.";
    Stop "stop" Mutation Control (SessionParams) -> Empty,
        errors [InvalidRequest, NoSuchSession],
        examples [("params/stop", "empty/basic")],
        "Requests termination of a running command. Use follow to confirm its exit.";
    Create "create" Mutation Control (CreateParams) -> Session,
        errors [InvalidRequest, LimitExceeded, Internal],
        examples [("params/create", "session/created")],
        "Starts a session: a program on a new PTY.";
    List "list" Read Watch (ListParams) -> Page,
        errors [InvalidRequest],
        examples [("params/list-first", "page/with-next"), ("params/list", "page/last")],
        "A page of sessions, ordered by id, without their records.";
    Inspect "inspect" Read Watch (SessionParams) -> Session,
        errors [InvalidRequest, NoSuchSession],
        examples [("params/inspect", "session/inspect")],
        "One session, with its program status records.";
    End "end" Mutation Control (SessionParams) -> Empty,
        errors [InvalidRequest, NoSuchSession, NotRunning, SignalFailed],
        examples [("params/end", "empty/basic")],
        "Sends SIGHUP to the session's processes.";
    Signal "signal" Mutation Control (SignalParams) -> Empty,
        errors [InvalidRequest, NoSuchSession, NotRunning, SignalFailed],
        examples [("params/signal", "empty/basic")],
        "Sends a signal, by name, to the session's processes.";
    Remove "remove" Mutation Control (SessionParams) -> Empty,
        errors [InvalidRequest, NoSuchSession, Running, Internal],
        examples [("params/remove", "empty/basic")],
        "Deletes a stopped session and its park files, not its logs or exit record.";
    Label "label" Mutation Control (LabelParams) -> Session,
        errors [InvalidRequest, NoSuchSession, LimitExceeded, Internal],
        examples [("params/label", "session/running")],
        "Sets the session's label.";
    Resize "resize" Mutation Control (ResizeParams) -> Empty,
        errors [InvalidRequest, NoSuchSession, NotRunning],
        examples [("params/resize", "empty/basic"), ("params/resize-policy", "empty/basic")],
        "Sets the session's size, its size policy, or both.";
    Read "read" Read Watch (ReadParams) -> Read,
        errors [InvalidRequest, NoSuchSession, ScopeUnavailable, Internal],
        examples [("params/read", "read/running"), ("params/read-scoped", "read/truncated")],
        "The session's screen, history or last command, as text, VT or HTML.";
    Tail "tail" Read Watch (TailParams) -> Tail,
        errors [InvalidRequest, NoSuchSession, Internal, LimitExceeded],
        examples [("params/tail", "tail/basic"), ("params/tail-from", "tail/truncated")],
        "The output stream as plain text, from a stream offset.";
    Record "record" Read Control (RecordParams) -> Recorded,
        errors [InvalidRequest, NoSuchSession, Internal],
        examples [("params/record", "recorded/basic")],
        "Returns the exit and newest output from a completed session's log, even after removal.";
    Send "send" Mutation Interact (SendParams) -> Sent,
        errors [InvalidRequest, NoSuchSession, NotRunning, InputOverflow, Cancelled, Internal, LimitExceeded],
        examples [("params/send", "sent/plain"), ("params/send-text", "sent/wait")],
        "Writes text, named keys or bytes to the PTY; with `wait`, answers when it ends.";
    Wait "wait" Read Control (WaitParams) -> Waited,
        errors [InvalidRequest, NoSuchSession, NotRunning, Cancelled, LimitExceeded],
        examples [("params/wait", "waited/status-done"), ("params/wait-output", "waited/timeout")],
        "Answers when the session exits, its output matches, a record is in a state, a prompt shows or output stops.";
    Cancel "cancel" Mutation Control (CancelParams) -> Cancelled,
        errors [InvalidRequest],
        examples [("params/cancel", "cancelled/yes")],
        "Cancels a pending `wait`, `send` with a wait, or `follow` on this connection.";
    Detach "detach" Mutation Control (DetachParams) -> Empty,
        errors [InvalidRequest, NoSuchSession, NoSuchAttachment, LimitExceeded],
        examples [("params/detach", "empty/basic")],
        "Ends an attachment of any connection.";
    Subscribe "subscribe" Stream Watch (SubscribeParams) -> Subscribed,
        errors [InvalidRequest],
        examples [("params/subscribe", "subscribed/first"), ("params/subscribe-after", "subscribed/after")],
        "Starts `EVENT` frames on this connection: from now, or replayed after a `seq`.";
    Ack "ack" Mutation Control (AckParams) -> Acked,
        errors [InvalidRequest, NoSuchSession, Internal],
        examples [("params/ack", "acked/basic")],
        "Marks `done` and `error` records seen.";
    Describe "describe" Read Watch (DescribeParams) -> Described,
        errors [InvalidRequest],
        examples [],
        "This catalog, or one method of it.";
}

const DESCRIBE_EXAMPLE: &str = "params/describe-method";

fn frame_name(frame_type: FrameType) -> String {
    let mut name = String::new();
    for (i, c) in format!("{frame_type:?}").chars().enumerate() {
        if c.is_uppercase() && i > 0 {
            name.push('_');
        }
        name.push(c.to_ascii_uppercase());
    }
    name
}

fn vector(vectors: &Map<String, Value>, name: &str) -> Value {
    vectors
        .get(name)
        .unwrap_or_else(|| panic!("no vector {name}"))
        .clone()
}

fn frame_info(
    t: FrameType,
    server_reads: &mut SchemaGenerator,
    server_writes: &mut SchemaGenerator,
) -> FrameInfo {
    FrameInfo {
        name: frame_name(t),
        frame_type: t as u8,
        direction: if t.is_server() {
            Direction::Server
        } else {
            Direction::Client
        },
        channel: match t.channel_kind() {
            ChannelKind::Control => "0",
            ChannelKind::Attachment => "n",
            ChannelKind::Either => "0 or n",
        }
        .into(),
        payload: t.payload(),
        summary: t.summary().into(),
        schema: t
            .schema(if t.is_server() {
                server_writes
            } else {
                server_reads
            })
            .map(schemars::Schema::to_value),
    }
}

fn event_info(branch: &Value, vectors: &Map<String, Value>) -> EventInfo {
    let name = branch["properties"]["event"]["const"]
        .as_str()
        .expect("an event name")
        .to_string();
    let prefix = format!("event/{name}");
    EventInfo {
        summary: description(branch).into(),
        schema: branch.clone(),
        examples: vectors
            .iter()
            .filter(|(key, _)| {
                key.strip_prefix(&prefix)
                    .is_some_and(|rest| rest.is_empty() || rest.starts_with('-'))
            })
            .map(|(_, v)| v.clone())
            .collect(),
        name,
    }
}

pub fn catalog(release: Option<&str>) -> Catalog {
    let mut server_reads = SchemaSettings::draft2020_12()
        .for_deserialize()
        .into_generator();
    let mut server_writes = SchemaSettings::draft2020_12()
        .for_serialize()
        .into_generator();
    let vectors: Map<String, Value> = serde_json::from_str(VECTORS).expect("vectors");

    let mut methods: Vec<MethodInfo> = specs()
        .into_iter()
        .map(|spec| MethodInfo {
            name: spec.name.into(),
            class: spec.class,
            access: spec.access,
            summary: spec.summary.into(),
            params: (spec.params)(&mut server_reads).to_value(),
            result: (spec.result)(&mut server_writes).to_value(),
            errors: spec
                .errors
                .iter()
                .copied()
                .chain((spec.access != MethodAccess::Watch).then_some(ErrorCode::ReadOnly))
                .collect(),
            examples: spec
                .examples
                .iter()
                .map(|(params, result)| Example {
                    params: vector(&vectors, params),
                    result: vector(&vectors, result),
                })
                .collect(),
        })
        .collect();

    let frames = FrameType::ALL
        .iter()
        .map(|&t| frame_info(t, &mut server_reads, &mut server_writes))
        .collect();

    server_writes.subschema_for::<ErrorCode>();
    let mut sorted = BTreeMap::new();
    for (name, schema) in server_reads
        .definitions()
        .iter()
        .chain(server_writes.definitions())
    {
        if let Some(seen) = sorted.insert(name, schema) {
            assert_eq!(seen, schema, "{name} differs between params and results");
        }
    }
    let mut defs: Map<String, Value> = sorted
        .into_iter()
        .map(|(name, schema)| (name.clone(), schema.clone()))
        .collect();
    wire_constraints(&mut methods, &mut defs);

    let events = variants(&defs["Event"])
        .map(|branch| event_info(branch, &vectors))
        .collect();
    let errors = variants(&defs["ErrorCode"])
        .map(|branch| ErrorInfo {
            code: serde_json::from_value(branch["const"].clone()).expect("an error code"),
            summary: description(branch).into(),
        })
        .collect();

    let mut catalog = Catalog {
        protocol: VERSION,
        version: release.unwrap_or_default().into(),
        methods,
        events,
        frames,
        errors,
        defs,
    };
    let params = vector(&vectors, DESCRIBE_EXAMPLE);
    let asked: DescribeParams = serde_json::from_value(params.clone()).expect("describe params");
    let answer = catalog
        .describe(asked.method.as_deref().expect("a method"))
        .expect("a method of the catalog");
    let describe = catalog
        .methods
        .iter_mut()
        .find(|m| m.name == "describe")
        .expect("describe");
    describe.examples.push(Example {
        params,
        result: serde_json::to_value(answer).expect("serializable"),
    });
    catalog
}

impl Catalog {
    pub fn describe(&self, name: &str) -> Option<Description> {
        let method = self.method(name)?.clone();
        let used = reachable(&[&method.params, &method.result], &self.defs);
        Some(Description {
            protocol: self.protocol,
            version: self.version.clone(),
            method,
            defs: self
                .defs
                .iter()
                .filter(|(name, _)| used.contains(*name))
                .map(|(name, schema)| (name.clone(), schema.clone()))
                .collect(),
        })
    }

    pub fn method(&self, name: &str) -> Option<&MethodInfo> {
        self.methods.iter().find(|m| m.name == name)
    }
}

pub(crate) fn reachable(roots: &[&Value], defs: &Map<String, Value>) -> BTreeSet<String> {
    let mut wanted = Vec::new();
    for root in roots {
        refs(root, &mut wanted);
    }
    let mut used = BTreeSet::new();
    while let Some(name) = wanted.pop() {
        if used.insert(name.clone())
            && let Some(schema) = defs.get(&name)
        {
            refs(schema, &mut wanted);
        }
    }
    used
}

pub(crate) fn refs(schema: &Value, out: &mut impl Extend<String>) {
    out.extend(ref_name(schema).map(String::from));
    match schema {
        Value::Object(map) => map.values().for_each(|v| refs(v, out)),
        Value::Array(items) => items.iter().for_each(|v| refs(v, out)),
        _ => {}
    }
}

pub(crate) fn ref_name(schema: &Value) -> Option<&str> {
    schema.get("$ref")?.as_str()?.strip_prefix("#/$defs/")
}

pub(crate) fn required(schema: &Value) -> BTreeSet<&str> {
    schema
        .get("required")
        .and_then(Value::as_array)
        .map_or_default(|r| r.iter().filter_map(Value::as_str).collect())
}

pub(crate) fn description(schema: &Value) -> &str {
    schema
        .get("description")
        .and_then(Value::as_str)
        .unwrap_or_default()
}

fn wire_constraints(methods: &mut [MethodInfo], defs: &mut Map<String, Value>) {
    for schema in defs.values_mut() {
        normalize_wire_schema(schema);
    }
    for method in methods {
        normalize_wire_schema(&mut method.params);
        normalize_wire_schema(&mut method.result);
    }

    exclusive_fields(
        &mut defs["SendParams"],
        &["text", "keys", "data"],
        |field, properties| {
            if field == "keys" {
                properties.insert("paste".into(), json!({"const":false}));
            }
        },
    );
    exclusive_fields(&mut defs["OutputMatch"], &["text", "regex"], |_, _| {});

    for flag in ["exited", "prompt"] {
        defs["Until"]["properties"][flag]["const"] = json!(true);
    }
    require_any(
        &mut defs["Until"],
        &["exited", "output", "status", "prompt", "quiet_ms"],
    );
    require_any(&mut defs["ResizeParams"], &["cols", "rows", "policy"]);
}

fn require_any(schema: &mut Value, names: &[&str]) {
    schema["anyOf"] = names.iter().map(|&name| {
        json!({"type": "object", "required": [name], "properties": {(name): field_schema(schema, name)}})
    }).collect();
}

fn field_schema(schema: &Value, name: &str) -> Value {
    let mut field = schema["properties"][name].clone();
    field
        .as_object_mut()
        .expect("field schema")
        .remove("description");
    field
}

fn exclusive_fields(
    schema: &mut Value,
    names: &[&str],
    refine: impl Fn(&str, &mut Map<String, Value>),
) {
    let mut branches = Vec::new();
    for &name in names {
        let mut properties: Map<String, Value> = names
            .iter()
            .map(|field| (field.to_string(), Value::Bool(false)))
            .collect();
        properties.insert(name.to_string(), field_schema(schema, name));
        refine(name, &mut properties);
        branches.push(json!({"type":"object", "required":[name], "properties":properties}));
    }
    schema["oneOf"] = Value::Array(branches);
}

fn variants(schema: &Value) -> impl Iterator<Item = &Value> {
    schema["oneOf"].as_array().into_iter().flatten()
}

fn normalize_wire_schema(schema: &mut Value) {
    if let Value::Array(items) = schema {
        items.iter_mut().for_each(normalize_wire_schema);
        return;
    }
    let required: BTreeSet<String> = required(schema).into_iter().map(String::from).collect();
    let Value::Object(map) = schema else {
        return;
    };
    if let Some(Value::String(text)) = map.get_mut("description") {
        *text = text
            .split("\n\n")
            .map(|paragraph| paragraph.split_whitespace().collect::<Vec<_>>().join(" "))
            .collect::<Vec<_>>()
            .join("\n\n");
    }
    if let Some(Value::Object(properties)) = map.get_mut("properties") {
        for (name, property) in properties.iter_mut() {
            if !required.contains(name) {
                // Schemars allows null for Option. The wire omits absent fields.
                without_null(property);
            }
        }
    }
    map.values_mut().for_each(normalize_wire_schema);
}

fn without_null(schema: &mut Value) {
    let null = json!({"type": "null"});
    let Value::Object(map) = schema else { return };
    if let Some(Value::Array(types)) = map.get_mut("type") {
        types.retain(|t| t != "null");
        if let [only] = types.as_slice() {
            let only = only.clone();
            map.insert("type".into(), only);
        }
    }
    if let Some(Value::Array(any)) = map.get("anyOf")
        && any.len() == 2
        && any.contains(&null)
    {
        let other = any.iter().find(|s| **s != null).cloned().expect("two");
        map.shift_remove("anyOf");
        if let Value::Object(other) = other {
            for (key, value) in other {
                map.entry(key).or_insert(value);
            }
        }
    }
}
