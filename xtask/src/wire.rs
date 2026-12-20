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

#[cfg(test)]
mod tests {
    use proto::{FrameType, HEADER_LEN, encode_frame};
    use std::collections::BTreeMap;

    fn rows<const N: usize>(rule: &str) -> impl Iterator<Item = [&'static str; N]> {
        let doc = include_str!("../../PROTOCOL.md");
        let start = format!("<!-- generated: rule {rule} -->");
        let (_, section) = doc.split_once(&start).unwrap();
        let (section, _) = section.split_once("<!-- end generated -->").unwrap();
        section
            .lines()
            .filter(|s| s.starts_with('|'))
            .skip(2)
            .map(|row| {
                row.trim_matches('|')
                    .split('|')
                    .map(str::trim)
                    .collect::<Vec<_>>()
                    .try_into()
                    .unwrap()
            })
    }

    #[test]
    fn printed_header_matches_encoded_frame() {
        let channel = 0x1122_3344;
        let body = [0x55; 0x102];
        let frame = encode_frame(FrameType::Input, channel, &body);
        let mut offset = 0;
        for [start, width, field, meaning] in rows("header") {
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
        for [field, display, _] in rows("default-limits") {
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
