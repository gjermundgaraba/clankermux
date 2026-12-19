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

const RULES: &[&str] = &[include_str!("../../spec/V2/finality.json")];

fn protocol(root: &Path) -> Result<Vec<(PathBuf, String)>, String> {
    let catalog = proto::catalog::catalog(None);
    let doc_path = root.join("PROTOCOL.md");
    let doc = std::fs::read_to_string(&doc_path).expect("read PROTOCOL.md");
    let doc = proto::render::splice(&doc, &catalog, RULES)
        .map_err(|err| format!("{}: {err}", doc_path.display()))?;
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

#[test]
fn each_rule_needs_exactly_one_region() {
    let catalog = proto::catalog::catalog(None);
    let section = "<!-- generated: rule stream-finality -->\n<!-- end generated -->\n";
    let render = |doc: &str| proto::render::splice(doc, &catalog, RULES);
    let rendered = render(section).unwrap();
    assert_eq!(render(&rendered).unwrap(), rendered);
    assert!(render("").is_err());
    assert!(render(&section.repeat(2)).is_err());
    assert!(
        render(&format!(
            "{section}{}",
            section.replace("stream-finality", "unknown")
        ))
        .is_err()
    );
}
