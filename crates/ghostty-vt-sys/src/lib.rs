#[expect(
    clippy::doc_markdown,
    clippy::unreadable_literal,
    reason = "bindgen copies the upstream documentation and numeric constants"
)]
mod bindings {
    include!("bindings.rs");
}

pub use bindings::*;

/// The engine id of this build: `ghostty-vt@` and the vendored version.
pub const ENGINE: &str = concat!("ghostty-vt@", env!("GHOSTTY_VT_VERSION"));
