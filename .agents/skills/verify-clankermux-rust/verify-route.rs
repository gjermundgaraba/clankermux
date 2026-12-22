use std::io::{self, BufRead};

include!("raw-key-input.rs");

mod projected {
    include!("key_route.rs");

    pub fn run(key: u8, armed: Option<Vec<u8>>, input: Vec<u8>, strings: bool) -> super::Outcome {
        let mut shell = Shell {
            opts: Options { detach_key: key },
            armed,
        };
        let (detach, out) = match shell.route(input, strings) {
            KeyAction::Detach(out) => (true, out),
            KeyAction::Send(out) => (false, out),
        };
        super::Outcome {
            detach,
            out,
            armed: shell.armed,
        }
    }
}

#[derive(Debug, PartialEq)]
struct Outcome {
    detach: bool,
    out: Vec<u8>,
    armed: Option<Vec<u8>>,
}

fn field(s: &str) -> Option<Vec<u8>> {
    match s {
        "-" => None,
        "_" => Some(Vec::new()),
        _ => Some(s.split('.').map(|n| n.parse().unwrap()).collect()),
    }
}

fn main() {
    let mut count = 0;
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let fields: Vec<_> = line.split_ascii_whitespace().collect();
        let [key, mode, flush, held, xs, cut, detach, sent, next] = fields[..] else {
            panic!("{line}")
        };
        let detach_key = key.parse().unwrap();
        let strings = mode.parse().unwrap();
        let flush = flush.parse().unwrap();
        let held = field(held);
        let bytes = field(xs).unwrap();
        let (input, pending) = bytes.split_at(cut.parse().unwrap());
        let expected = Outcome {
            detach: detach.parse().unwrap(),
            out: field(sent).unwrap(),
            armed: field(next),
        };
        let projected = projected::run(detach_key, held.clone(), input.to_vec(), strings);
        assert_eq!(projected, expected, "projected: {line}");
        for active in [true, false] {
            if !active && strings {
                continue;
            }
            let mut term = Terminal(Expect {
                strings,
                passthrough: true,
                seen: None,
            });
            let mut shell = Shell {
                opts: Options { detach_key },
                pending: bytes.clone(),
                keys_at: None,
                armed: held.clone(),
            };
            let (detach, out) = match shell.keys(flush, active.then_some(&mut term)) {
                Keys::Detach(out) => (true, out),
                Keys::Send(out) => (false, out),
            };
            assert_eq!(term.0.seen.as_deref(), active.then_some(input));
            assert_eq!(shell.pending, pending, "pending: {line}");
            assert_eq!(
                Outcome {
                    detach,
                    out,
                    armed: shell.armed
                },
                expected,
                "caller: {line}"
            );
        }
        count += 1;
    }
    assert_eq!(count, 6680);
}
