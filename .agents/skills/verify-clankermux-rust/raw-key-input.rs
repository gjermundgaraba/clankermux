use std::time::{Duration, Instant};

#[expect(dead_code)]
mod vt {
    include!("outer_vt.rs");

    pub fn withheld(bytes: &[u8]) -> usize {
        utf8_tail(bytes)
    }
}

use vt::Scan;

struct Options {
    detach_key: u8,
}

struct Shell {
    opts: Options,
    pending: Vec<u8>,
    keys_at: Option<Instant>,
    armed: Option<Vec<u8>>,
}

struct Terminal<T>(T);

impl<T> Terminal<T> {
    fn handler_mut(&mut self) -> &mut T {
        &mut self.0
    }
}

struct Expect {
    strings: bool,
    passthrough: bool,
    seen: Option<Vec<u8>>,
}

impl Expect {
    fn expects_string(&mut self) -> bool {
        self.strings
    }

    fn filter(&mut self, input: &[u8]) -> Vec<u8> {
        assert!(self.seen.replace(input.to_vec()).is_none());
        if self.passthrough {
            input.to_vec()
        } else {
            Vec::new()
        }
    }
}

include!("raw-keys.rs");
