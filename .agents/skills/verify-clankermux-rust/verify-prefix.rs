use std::io::{self, BufRead};

include!("raw-key-input.rs");

mod projected {
    include!("key_scan.rs");

    pub fn withheld(bytes: &[u8]) -> usize {
        utf8_tail(bytes)
    }

    pub fn start(pending: Vec<u8>, keys_at: Option<Instant>) -> Shell {
        Shell { pending, keys_at }
    }

    pub fn state(s: &Shell) -> (&[u8], Option<Instant>) {
        (&s.pending, s.keys_at)
    }
}

fn check(xs: &[u8], strings: bool, flush: bool, previous: Option<Instant>, end: usize) {
    let mut shell = Shell {
        opts: Options { detach_key: 28 },
        pending: xs.to_vec(),
        keys_at: previous,
        armed: None,
    };
    let mut term = Terminal(Expect {
        strings,
        passthrough: false,
        seen: None,
    });
    let now = Instant::now();
    let out = match shell.keys(flush, Some(&mut term)) {
        Keys::Send(out) => out,
        Keys::Detach(bytes) => panic!("unexpected detach after {bytes:?}"),
    };
    let later = Instant::now();
    assert!(out.is_empty());
    assert_eq!(term.0.seen.as_deref(), Some(&xs[..end]));
    assert_eq!(shell.pending, &xs[end..]);
    let delay = Duration::from_millis(25);
    let due = if end == xs.len() {
        None
    } else {
        Some(previous.unwrap_or(now + delay))
    };
    match (due, shell.keys_at) {
        (Some(start), Some(actual)) if previous.is_none() => {
            assert!((start..=later + delay).contains(&actual))
        }
        pair => assert_eq!(pair.0, pair.1),
    }
    let mut lowered = projected::start(xs.to_vec(), previous);
    assert_eq!(lowered.split(flush, strings, now), &xs[..end]);
    assert_eq!(projected::state(&lowered), (&xs[end..], due));
}

fn main() {
    let mut count = 0;
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let mut fields = line.split_whitespace();
        let mode = fields.next().unwrap().parse().unwrap();
        let hold: usize = fields.next().unwrap().parse().unwrap();
        let cut: usize = fields.next().unwrap().parse().unwrap();
        let xs: Vec<u8> = fields.map(|s| s.parse().unwrap()).collect();
        assert_eq!(vt::withheld(&xs), hold, "{line}");
        assert_eq!(projected::withheld(&xs), hold, "{line}");
        assert_eq!(vt::complete_prefix(&xs, mode), cut, "{line}");
        assert_eq!(projected::complete_prefix(&xs, mode), cut, "{line}");
        for previous in [None, Some(Instant::now())] {
            check(&xs, mode, false, previous, cut);
            check(&xs, mode, true, previous, xs.len());
        }
        count += 1;
    }
    assert_eq!(count, 9_378);
}
