use proto::catalog::Catalog;
use serde_json::{Value, json};

fn fields<const N: usize>(row: &str) -> Option<[&str; N]> {
    crate::cells(row)?.collect::<Vec<_>>().try_into().ok()
}

fn printed_frame(line: &str) -> Option<Value> {
    let [tag, direction, channel, payload, name] = fields(line)?;
    let tag = tag.strip_prefix("`0x")?.strip_suffix('`')?;
    let frame_type = u8::from_str_radix(tag, 16).ok()?;
    let name = name.strip_prefix('`')?.strip_suffix('`')?;
    let payload = if payload == "JSON" { "json" } else { payload };
    Some(json!({
        "name": name, "type": frame_type, "direction": direction, "channel": channel, "payload": payload,
    }))
}

pub fn check(catalog: &Catalog, doc: &str) -> Result<(), String> {
    let expected: Vec<Value> = serde_json::from_str(include_str!("../../spec/V2/frames.json"))
        .map_err(|err| format!("invalid v2 frame export: {err}"))?;
    if expected.len() != catalog.frames.len() {
        return Err("frame count differs from spec/V2/frames.json".into());
    }
    let mut printed = crate::table_rows(
        crate::region(doc, "frames")?,
        &["Type", "Direction", "Channel", "Payload", "Name"],
    )?;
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
        let line = printed
            .next()
            .ok_or_else(|| format!("missing frame row for {}", frame.name))?;
        if printed_frame(line).as_ref() != Some(row) {
            return Err(format!(
                "printed frame differs from spec/V2/frames.json: expected {row}, got {line}"
            ));
        }
    }
    if let Some(line) = printed.next() {
        return Err(format!("unexpected frame row: {line}"));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use proto::{FrameType, HEADER_LEN, encode_frame};
    use std::collections::BTreeMap;

    fn rows<const N: usize>(
        rule: &str,
        headings: [&str; N],
    ) -> (&'static str, impl Iterator<Item = [&'static str; N]>) {
        let doc = include_str!("../../PROTOCOL.md");
        let section = crate::region(doc, &format!("rule {rule}")).unwrap();
        let (summary, table) = section.split_once("\n\n").unwrap();
        let rows = crate::table_rows(table, &headings)
            .unwrap()
            .map(|row| super::fields(row).unwrap());
        (summary, rows)
    }

    #[test]
    fn printed_header_matches_encoded_frame() {
        let channel = 0x1122_3344;
        let body = [0x55; 0x102];
        let frame = encode_frame(FrameType::Input, channel, &body);
        let (summary, rows) = rows("header", ["Offset", "Size", "Field", "Meaning"]);
        assert!(
            summary.starts_with(&format!(
                "Every frame is a {HEADER_LEN}-byte header followed by `length` payload bytes."
            )),
            "{summary}"
        );
        let mut offset = 0;
        for [start, width, field, meaning] in rows {
            assert_eq!(start, offset.to_string(), "{field}");
            let end = offset + width.parse::<usize>().unwrap();
            let bytes = &frame[offset..end];
            match field {
                "`type`" => assert_eq!(bytes, [FrameType::Input as u8]),
                "`flags`" => {
                    assert_eq!(bytes, [0]);
                    let sent = meaning
                        .split(|c: char| !c.is_ascii_digit())
                        .filter(|s| !s.is_empty())
                        .map(|s| s.parse::<u8>().unwrap());
                    assert!(sent.eq(bytes.iter().copied()), "{meaning}");
                }
                "`channel`" => assert_eq!(bytes, channel.to_le_bytes()),
                "`length`" => assert_eq!(bytes, u32::try_from(body.len()).unwrap().to_le_bytes()),
                _ => panic!("unknown header field {field}"),
            }
            offset = end;
        }
        assert_eq!(offset, HEADER_LEN);
    }

    #[test]
    fn printed_limits_match_units_and_vector() {
        let mut expected: BTreeMap<String, u64> =
            serde_json::from_str(include_str!("../../crates/proto/vectors/limits.json")).unwrap();
        let (_, rows) = rows("default-limits", ["Field", "Default", "Meaning"]);
        for [field, display, _] in rows {
            let (number, unit) = display.split_once(' ').unwrap_or((display, ""));
            let name = field.trim_matches('`');
            let scale = match name {
                "hello_timeout" | "remove_grace" => {
                    assert_eq!(unit, "ms", "{field}");
                    1
                }
                "markers" | "records" | "commands" | "page" | "events" | "attachments" => {
                    assert_eq!(unit, "", "{field}");
                    1
                }
                _ => match unit {
                    "MiB" => 1 << 20,
                    "KiB" => 1 << 10,
                    "bytes" => 1,
                    _ => panic!("expected bytes for {field}: {display}"),
                },
            };
            let value = number.parse::<u64>().unwrap() * scale;
            assert_eq!(expected.remove(name), Some(value), "{field}");
        }
        assert!(expected.is_empty(), "missing {expected:?}");
    }
}
