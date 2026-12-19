use proto::{Resized, Scheme, Viewport, catalog::Call, decode_object};
use serde_json::Value;

fn viewport(raw: &str) -> Result<Option<Value>, String> {
    let Ok(v) = decode_object::<Viewport>(raw.as_bytes()) else {
        return Ok(None);
    };
    let output = serde_json::to_value(&v).map_err(|e| e.to_string())?;
    if let Some(p) = v.profile {
        let profile = &output["profile"];
        let scheme = p.scheme.map(|s| match s {
            Scheme::Light => "light",
            Scheme::Dark => "dark",
        });
        if profile["fg"].as_str() != p.fg.as_deref()
            || profile["bg"].as_str() != p.bg.as_deref()
            || profile["cursor"].as_str() != p.cursor.as_deref()
            || profile["scheme"].as_str() != scheme
        {
            return Err(format!("viewport profile fields disagree: {raw}"));
        }
    }
    Ok(Some(output))
}

fn observe(kind: &str, raw: &str) -> Result<Option<Value>, String> {
    let output = match kind {
        "VIEWPORT" => return viewport(raw),
        "RESIZED" => serde_json::from_str::<Resized>(raw).map(serde_json::to_value),
        "list" => {
            let params = serde_json::from_str(raw).map_err(|e| e.to_string())?;
            match Call::parse(kind, params) {
                Some(Ok(Call::List(v))) => Ok(serde_json::to_value(v)),
                Some(Err(error)) => Err(error),
                _ => return Err("list must parse as Call::List".into()),
            }
        }
        _ => return Err(format!("unknown payload example: {kind}")),
    };
    output.ok().transpose().map_err(|e| e.to_string())
}

pub(super) fn check() -> Result<(), String> {
    let cases: Vec<Value> = serde_json::from_str(include_str!("../../spec/V2/payload.json"))
        .map_err(|e| e.to_string())?;
    for case in cases {
        let kind = case["type"].as_str().ok_or("missing payload type")?;
        let raw = case["input"].as_str().ok_or("missing payload input")?;
        let expected = match case.get("output") {
            Some(Value::String(json)) => {
                Some(serde_json::from_str(json).map_err(|e| e.to_string())?)
            }
            Some(Value::Null) if case["send"] == false => None,
            _ => return Err(format!("bad payload example: {case}")),
        };
        let observed = observe(kind, raw)?;
        if observed != expected {
            return Err(format!(
                "{kind} {raw}: expected {expected:?}, observed {observed:?}"
            ));
        }
    }
    Ok(())
}
