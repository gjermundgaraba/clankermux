use proto::catalog::Catalog;
use serde_json::{Value, json};

fn schema(value: &Value) -> Value {
    match value {
        Value::Array(xs) => xs.iter().map(schema).collect(),
        Value::Object(obj)
            if obj.len() == 1 && obj.get("description").is_some_and(Value::is_string) =>
        {
            Value::Bool(true)
        }
        Value::Object(obj) => Value::Object(
            obj.iter()
                .filter(|(k, v)| *k != "description" || !v.is_string())
                .map(|(k, v)| (k.clone(), schema(v)))
                .collect(),
        ),
        _ => value.clone(),
    }
}

fn compare<'a>(
    expected: &Value,
    table: &str,
    entries: impl IntoIterator<Item = (&'a String, Value)>,
) -> Result<(), String> {
    let mut rows = expected[table]
        .as_object()
        .ok_or_else(|| format!("discovery.json: missing {table}"))?
        .clone();
    for (name, actual) in entries {
        let row = rows
            .remove(name)
            .ok_or_else(|| format!("{table}: unknown or duplicate {name}"))?;
        if row != actual {
            return Err(format!("{table}.{name}: expected {row}, observed {actual}"));
        }
    }
    if let Some(name) = rows.keys().next() {
        return Err(format!("{table}: missing {name}"));
    }
    Ok(())
}

pub fn check(catalog: &Catalog) -> Result<(), String> {
    let spec: Value = serde_json::from_str(include_str!("../../spec/V2/discovery.json"))
        .map_err(|e| format!("discovery.json: {e}"))?;
    compare(
        &spec,
        "$defs",
        catalog.defs.iter().map(|(n, v)| (n, schema(v))),
    )?;
    compare(
        &spec,
        "events",
        catalog.events.iter().map(|e| (&e.name, schema(&e.schema))),
    )?;
    compare(
        &spec,
        "frames",
        catalog
            .frames
            .iter()
            .map(|f| (&f.name, f.schema.as_ref().map_or(Value::Null, schema))),
    )?;
    let mut methods = Vec::new();
    for method in &catalog.methods {
        let name = &method.name;
        let description = catalog
            .describe(name)
            .ok_or_else(|| format!("describe: missing {name}"))?;
        if description.method != *method
            || description.protocol != catalog.protocol
            || description.version != catalog.version
        {
            return Err(format!("describe: inconsistent metadata for {name}"));
        }
        for (key, value) in &description.defs {
            if catalog.defs.get(key) != Some(value) {
                return Err(format!("describe: different definition for {name}: {key}"));
            }
        }
        let mut names: Vec<_> = description.defs.keys().collect();
        names.sort_unstable();
        methods.push((
            name,
            json!({
                "params": schema(&method.params), "result": schema(&method.result),
                "errors": method.errors, "definitions": names,
            }),
        ));
    }
    compare(&spec, "methods", methods)
}
