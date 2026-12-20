use std::collections::BTreeSet;

use proto::catalog::{Catalog, method_access};
use serde_json::{Value, json};

const ACCESS: &str = include_str!("../../spec/V2/access.json");

pub fn check(catalog: &Catalog) -> Result<(), String> {
    let spec: Value = serde_json::from_str(ACCESS).map_err(|e| format!("access.json: {e}"))?;
    let mut methods = Vec::new();
    for m in &catalog.methods {
        if method_access(&m.name) != Some(m.access) {
            return Err(format!(
                "{}: catalog access differs from method_access",
                m.name
            ));
        }
        methods.push(json!({"name": m.name, "class": m.class, "access": m.access}));
    }
    let errors: Vec<_> = catalog.errors.iter().map(|e| json!(e.code)).collect();
    let keeps: Vec<_> = proto::KEEPS_ATTACHMENT.iter().map(|e| json!(e)).collect();
    compare(&spec, "methods", &methods)?;
    compare(&spec, "errors", &errors)?;
    compare(&spec, "keepsAttachment", &keeps)
}

fn compare(spec: &Value, field: &str, actual: &[Value]) -> Result<(), String> {
    let expected = spec[field]
        .as_array()
        .ok_or_else(|| format!("access.json: missing {field}"))?;
    let mut names = BTreeSet::new();
    for row in expected {
        let name = row
            .as_str()
            .or_else(|| row["name"].as_str())
            .ok_or_else(|| format!("access.json: invalid {field} entry {row}"))?;
        if !names.insert(name) || !actual.contains(row) {
            return Err(format!(
                "access.json: duplicate or mismatched {field} entry {row}"
            ));
        }
    }
    if actual.len() != expected.len() {
        return Err(format!("access.json: unexpected {field} entries"));
    }
    Ok(())
}

#[test]
fn access_requires_the_same_entries_in_any_order() {
    let mut catalog = proto::catalog::catalog(None);
    catalog.methods.reverse();
    catalog.errors.reverse();
    check(&catalog).unwrap();

    let method = catalog.methods.pop().unwrap();
    assert!(check(&catalog).is_err());
    catalog.methods.push(method);

    catalog.errors[0] = catalog.errors[1].clone();
    assert!(check(&catalog).is_err());
}

#[test]
fn printed_attachment_exceptions_match_access_export() {
    let spec: Value = serde_json::from_str(ACCESS).unwrap();
    let section = crate::region(include_str!("../../PROTOCOL.md"), "errors").unwrap();
    let line = section.lines().next().unwrap_or_default();
    let prefix = "On an attachment channel, `ERROR` ends the attachment except for ";
    let suffix = ". These codes refuse the frame and keep the attachment open.";
    let exceptions = line
        .strip_prefix(prefix)
        .and_then(|s| s.strip_suffix(suffix))
        .unwrap_or_else(|| panic!("expected {prefix}<codes>{suffix}, got {line:?}"));
    let codes: Vec<_> = exceptions
        .split(", ")
        .map(|code| json!(code.strip_prefix('`').unwrap().strip_suffix('`').unwrap()))
        .collect();
    compare(&spec, "keepsAttachment", &codes).unwrap();
}
