use proto::catalog::Catalog;
use serde_json::{Value, json};

pub fn check(catalog: &Catalog) -> Result<(), String> {
    let expected: Vec<Value> = serde_json::from_str(include_str!("../../spec/V2/frames.json"))
        .map_err(|err| format!("invalid v2 frame export: {err}"))?;
    if expected.len() != catalog.frames.len() {
        return Err("frame count differs from spec/V2/frames.json".into());
    }
    for (row, frame) in expected.iter().zip(&catalog.frames) {
        let actual = json!({
            "name": frame.name,
            "type": frame.frame_type,
            "direction": frame.direction,
            "channel": frame.channel,
            "payload": frame.payload,
        });
        if row != &actual {
            return Err(format!(
                "frame differs from spec/V2/frames.json: expected {row}, got {actual}"
            ));
        }
    }
    Ok(())
}
