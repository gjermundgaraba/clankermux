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

fn metadata(row: &str) -> Option<(&str, &str, &str, &str)> {
    let mut cells = row
        .strip_prefix('|')?
        .strip_suffix('|')?
        .split('|')
        .map(str::trim);
    let fields = (
        cells.next()?,
        cells.next()?,
        cells.next()?,
        cells.next_back()?,
    );
    let middle = cells.filter(|part| !part.ends_with('\\')).count();
    (middle == 2).then_some(fields)
}

pub fn method_table(doc: &str, catalog: &Catalog) -> Result<(), String> {
    let (_, region) = doc
        .split_once("<!-- generated: methods -->\n")
        .ok_or("missing methods table")?;
    let (table, _) = region
        .split_once("\n<!-- end generated -->")
        .ok_or("unterminated methods table")?;
    let mut rows = table.lines();
    if rows.next().and_then(metadata) != Some(("Method", "Class", "Access", "Errors")) {
        return Err("unexpected methods header".into());
    }
    rows.next();
    let mut remaining: std::collections::BTreeMap<_, _> = catalog
        .methods
        .iter()
        .map(|m| (m.name.as_str(), m))
        .collect();
    for row in rows {
        let (name, class, access, errors) =
            metadata(row).ok_or_else(|| format!("malformed method row: {row}"))?;
        let name = name.trim_matches('`');
        let method = remaining
            .remove(name)
            .ok_or_else(|| format!("unknown or duplicate method row: {row}"))?;
        let errors: Vec<_> = errors
            .split(',')
            .map(|s| s.trim().trim_matches('`'))
            .collect();
        if json!(method.class) != class
            || json!(method.access) != access
            || json!(errors) != json!(method.errors)
        {
            return Err(format!(
                "rendered method metadata differs for {name}: {row}"
            ));
        }
    }
    if let Some(name) = remaining.keys().next() {
        return Err(format!("missing method row for {name}"));
    }
    Ok(())
}
