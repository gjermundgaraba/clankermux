mod access;
mod discovery;
mod payload;
mod wire;

use std::path::{Path, PathBuf};
use std::process::ExitCode;

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let check = args.iter().any(|a| a == "--check");
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("..");
    let (task, rendered) = match args.first().map(String::as_str) {
        Some(task @ "bindings") => (task, Ok(vec![bindings(&root)])),
        Some(task @ "protocol") => (task, protocol(&root)),
        _ => {
            eprintln!("usage: cargo xtask bindings|protocol [--check]");
            return ExitCode::from(2);
        }
    };
    let rendered = match rendered {
        Ok(rendered) => rendered,
        Err(err) => {
            eprintln!("{err}");
            return ExitCode::FAILURE;
        }
    };
    let mut code = ExitCode::SUCCESS;
    for (path, text) in rendered {
        if !check {
            std::fs::write(&path, text).expect("write a rendered file");
        } else if std::fs::read_to_string(&path).ok() != Some(text) {
            eprintln!("{} is stale; run `cargo xtask {task}`", path.display());
            code = ExitCode::FAILURE;
        }
    }
    code
}

fn bindings(root: &Path) -> (PathBuf, String) {
    let include = root.join("vendor/libghostty-vt/include");
    let generated = bindgen::Builder::default()
        .header(include.join("ghostty/vt.h").to_string_lossy())
        .clang_arg(format!("-I{}", include.display()))
        .clang_arg("-DGHOSTTY_STATIC")
        // Ghostty uses fixed-width enums in C23, which requires libclang 18+.
        .clang_args([
            "--target=x86_64-unknown-linux-gnu",
            "-ffreestanding",
            "-std=c23",
        ])
        .allowlist_type("Ghostty.*")
        .allowlist_function("ghostty_.*")
        .allowlist_var("GHOSTTY_.*")
        .derive_default(true)
        .prepend_enum_name(false)
        .parse_callbacks(Box::new(GhosttyBindings))
        .generate()
        .expect("bindgen")
        .to_string();
    (
        root.join("crates/ghostty-vt-sys/src/bindings.rs"),
        generated,
    )
}

#[derive(Debug)]
struct GhosttyBindings;

impl bindgen::callbacks::ParseCallbacks for GhosttyBindings {
    fn process_comment(&self, comment: &str) -> Option<String> {
        comment.contains("@code").then(|| {
            comment
                .replace("@code{.c}", "```c")
                .replace("@code{.json}", "```json")
                .replace("@code", "```text")
                .replace("@endcode", "```")
        })
    }

    fn int_macro(&self, name: &str, _value: i64) -> Option<bindgen::callbacks::IntKind> {
        name.starts_with("GHOSTTY_MODS_")
            .then_some(bindgen::callbacks::IntKind::Custom {
                name: "GhosttyMods",
                is_signed: false,
            })
    }
}

const REGIONS: &[&str] = &[
    "rule header",
    "rule default-limits",
    "rule carriers",
    "frames",
    "type Hello",
    "type Welcome",
    "methods",
    "type Sent",
    "type Waited",
    "type Read",
    "type Recorded",
    "type Tail",
    "type Catalog",
    "type Description",
    "type MethodInfo",
    "type Session",
    "type AttachmentInfo",
    "events",
    "type StatusRecord",
    "type Open",
    "type Attached",
    "rule stream-finality",
    "rule size",
    "rule queries",
    "errors",
];

const RULES: &[&str] = &[
    include_str!("../../spec/V2/finality.json"),
    include_str!("../../spec/V2/header.json"),
    include_str!("../../spec/V2/default-limits.json"),
    include_str!("../../spec/V2/carriers.json"),
    include_str!("../../spec/V2/size.json"),
    include_str!("../../spec/V2/queries.json"),
];

fn protocol(root: &Path) -> Result<Vec<(PathBuf, String)>, String> {
    payload::check()?;
    let catalog = proto::catalog::catalog(None);
    access::check(&catalog)?;
    discovery::check(&catalog)?;
    let doc_path = root.join("PROTOCOL.md");
    let doc = std::fs::read_to_string(&doc_path).expect("read PROTOCOL.md");
    let doc = proto::render::splice(&doc, &catalog, RULES, REGIONS)
        .map_err(|err| format!("{}: {err}", doc_path.display()))?;
    wire::check(&catalog, &doc)?;
    discovery::method_table(&doc, &catalog)?;
    let package = root.join("web/packages/clankermux");
    Ok(vec![
        (doc_path, doc),
        (
            package.join("src/proto/messages.ts"),
            proto::typescript::module(&catalog),
        ),
        (
            package.join("test/proto/messages.ts"),
            proto::typescript::test_vectors(),
        ),
    ])
}

fn region<'a>(doc: &'a str, name: &str) -> Result<&'a str, String> {
    let (_, section) = doc
        .split_once(&format!("<!-- generated: {name} -->\n"))
        .ok_or_else(|| format!("missing {name} region"))?;
    let (text, _) = section
        .split_once("\n<!-- end generated -->")
        .ok_or_else(|| format!("unterminated {name} region"))?;
    Ok(text)
}

fn cells(row: &str) -> Option<impl DoubleEndedIterator<Item = &str>> {
    let inner = row.strip_prefix('|')?.strip_suffix('|')?;
    Some(inner.split('|').map(str::trim))
}

fn table_rows<'a>(table: &'a str, headings: &[&str]) -> Result<std::str::Lines<'a>, String> {
    let mut rows = table.lines();
    let header = rows.next().and_then(cells).ok_or("missing table header")?;
    if !header.eq(headings.iter().copied()) {
        return Err(format!("expected table headings {headings:?}"));
    }
    let separator = rows.next().ok_or("missing table separator")?;
    let dividers = cells(separator.trim())
        .ok_or("missing separator cells")?
        .collect::<Vec<_>>();
    let is_divider = |cell: &str| {
        let cell = cell.strip_prefix(':').unwrap_or(cell);
        let cell = cell.strip_suffix(':').unwrap_or(cell);
        !cell.is_empty() && cell.bytes().all(|b| b == b'-')
    };
    if dividers.len() != headings.len() || !dividers.into_iter().all(is_divider) {
        return Err(format!("invalid table separator: {separator}"));
    }
    Ok(rows)
}

#[test]
fn each_region_must_appear_once() {
    let catalog = proto::catalog::catalog(None);
    let section = |name: &str| format!("<!-- generated: {name} -->\n<!-- end generated -->\n");
    let doc: String = REGIONS.iter().map(|name| section(name)).collect();
    let render = |doc: &str| proto::render::splice(doc, &catalog, RULES, REGIONS);
    let rendered = render(&doc).unwrap();
    assert_eq!(render(&rendered).unwrap(), rendered);
    for name in REGIONS {
        let region = section(name);
        assert!(render(&doc.replace(&region, "")).is_err(), "{name}");
        assert!(render(&format!("{doc}{region}")).is_err(), "{name}");
    }
    for extra in ["type Cancelled", "rule unknown"] {
        assert!(render(&format!("{doc}{}", section(extra))).is_err());
    }
    assert!(proto::render::splice("", &catalog, RULES, &[]).is_err());
    assert!(proto::render::splice("", &catalog, &[], &["rule omitted"]).is_err());
}
