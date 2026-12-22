extern crate self as client;

macro_rules! describe {
    ($state:ident) => {
        impl Activity {
            pub(super) fn view(&self) -> String {
                if !matches!(self.state, $state::Keys) {
                    assert!(self.partial.is_empty());
                }
                match self.state {
                    $state::Keys => format!("K{}", super::sequence(&self.partial)),
                    $state::Mouse { left, continuation } => {
                        format!("{}{left}", if continuation { 'C' } else { 'M' })
                    }
                    $state::Paste(n) => format!("P{n}"),
                    $state::LongCsi => "L".into(),
                    $state::MaybeReply(b) => format!("A{b}"),
                    $state::Reply => "R".into(),
                }
            }
        }
    };
}

mod original {
    include!("cli-activity.rs");
    describe!(State);
}
mod projected {
    include!("projected-activity.rs");
    describe!(ActivityState);
}
#[path = "outer_vt.rs"]
pub mod vt;

use std::io::{self, BufRead};

fn emit(bytes: &[u8]) {
    println!("{}", sequence(bytes));
}

fn sequence(xs: &[u8]) -> String {
    xs.iter().map(u8::to_string).collect::<Vec<_>>().join(" ")
}

fn vectors() {
    let mut partial: Vec<Vec<u8>> = [
        &b""[..],
        b"\x1b",
        b"\x1b[",
        b"\x1bO",
        b"\x1b[?",
        b"\x1b[1;2",
        b"\x1b[1;2:1",
        b"\x1b[1;2:2",
        b"\x1b[1;2:3",
        b"\x1b[<64;4;27",
        b"\x1b]",
        b"\x1bP",
        b"\x1b_",
        b"\x1b]l",
        b"\x1bP!",
        b"\x1b_G",
        b"\x1b[M",
        b"\x1b[M ",
        b"\x1b[M !",
        b"\x1b[M !#",
        b"\x1b[M\xc2",
        b"\x1b[M \xc2",
        b"\x1b[M !\xc2",
    ]
    .into_iter()
    .map(<[u8]>::to_vec)
    .collect();
    for len in 62..=65 {
        let mut start = b"\x1b[".to_vec();
        start.resize(len, b'0');
        partial.push(start);
    }
    for i in 0..6 {
        partial.push([&b"\x1b[200~"[..], &b"\x1b[201~"[..i]].concat());
    }
    for state in partial {
        for b in 0..=255 {
            emit(&[&state[..], &[b], b"x\x1b[201~z"].concat());
        }
    }
    for sample in [
        &b""[..],
        b"x",
        b"\x1bOQ",
        b"\x1b\x00",
        b"\x1b\x7f",
        b"\x1b^",
        b"\x1bX",
        b"\x1b\\",
        b"\x1b[200;2~",
        b"\x1b[97;1:1u",
        b"\x1b[97;1:2u",
        b"\x1b[97;1:3u",
        b"\x1b[?1u",
        b"\x1b[7;9R",
        b"\x1b[1;2R",
        b"\x1b[1;2Rx",
        b"\x1b[I",
        b"\x1b[O",
        b"\x1b[<64;12;8M",
        b"\x1b[<0;1;2m",
        b"\x1b[Mabc",
        b"\x1b[M \xc2\x9f\xc2\x80",
        b"\x1b[200~\x1b[A\x1b[200~\x1b[201~x",
        b"\x1b[200~\x1b[201\x1b[201~\r",
        b"\x1b]ls",
        b"\x1b]1abc\r",
        b"\x1b[A\x1b[A\x1b[A",
        b"\x1bP>|ghostty\x1b\\",
        b"\x1b_Gi=1;OK\x1b\\",
        b"\x1b]10;rgb:ff/00/aa\x07",
        b"\x1b]Licon\x18",
    ] {
        for pre in [
            &b""[..],
            b"\x1b",
            b"\x1b[7",
            b"\x1b[M ",
            b"\x1b]1late",
            b"\x1b[200~",
        ] {
            emit(&[pre, sample].concat());
        }
    }
    for opener in [
        &b"\x1b]l"[..],
        b"\x1b]L",
        b"\x1b]2",
        b"\x1bP!",
        b"\x1bP>",
        b"\x1bP1",
        b"\x1b_G",
    ] {
        for end in [
            &b"\x07"[..],
            b"\x1b\\",
            b"\x18",
            b"\x1a",
            b"\r",
            b"\n",
            b"\x1b[A",
            b"\x1b[I",
        ] {
            emit(&[opener, &vec![b'x'; 256], end, b"a"].concat());
        }
    }
}

fn main() {
    if std::env::args().nth(1).as_deref() == Some("vectors") {
        vectors();
        return;
    }
    if std::env::args().nth(1).as_deref() == Some("batches") {
        let mut native = original::Activity::default();
        let mut model = projected::Activity::default();
        let mut count = 0;
        for line in io::stdin().lock().lines() {
            let line = line.unwrap();
            let (claim, input) = line.split_once(';').unwrap();
            let expected = claim.parse::<bool>().unwrap();
            let bytes: Vec<u8> = input
                .split_whitespace()
                .map(|s| s.parse().unwrap())
                .collect();
            assert_eq!(
                native.typed(&bytes),
                expected,
                "original batch {count}: {line}"
            );
            assert_eq!(
                model.typed(&bytes),
                expected,
                "projected batch {count}: {line}"
            );
            count += 1;
        }
        assert_eq!(count, 10);
        println!("{count} consecutive batches");
        return;
    }
    let mut cases = 0;
    let mut splits = 0;
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let (claims, rest) = line.split_once(';').unwrap();
        let (states, input) = rest.split_once(';').unwrap();
        let states = states.split('|').collect::<Vec<_>>();
        let bytes: Vec<u8> = input
            .split_whitespace()
            .map(|s| s.parse().unwrap())
            .collect();
        assert_eq!(claims.len(), bytes.len());
        assert_eq!(states.len(), bytes.len() + 1);
        let mut native = original::Activity::default();
        let mut model = projected::Activity::default();
        for (i, b) in bytes.chunks_exact(1).enumerate() {
            let expected = claims.as_bytes()[i] == b'1';
            assert_eq!(native.typed(b), expected, "original byte {i}: {line}");
            assert_eq!(model.typed(b), expected, "projected byte {i}: {line}");
            assert_eq!(native.view(), states[i + 1], "original byte {i}: {line}");
            assert_eq!(model.view(), states[i + 1], "projected byte {i}: {line}");
        }
        for cut in 0..=bytes.len() {
            let (a, b) = bytes.split_at(cut);
            let expected = (claims[..cut].contains('1'), claims[cut..].contains('1'));
            let mut native = original::Activity::default();
            let mut model = projected::Activity::default();
            for (batch, want, at) in [(a, expected.0, cut), (b, expected.1, bytes.len())] {
                assert_eq!(native.typed(batch), want, "original {cut}: {line}");
                assert_eq!(model.typed(batch), want, "projected {cut}: {line}");
                assert_eq!(native.view(), states[at], "original {cut}: {line}");
                assert_eq!(model.view(), states[at], "projected {cut}: {line}");
            }
            splits += 1;
        }
        cases += 1;
    }
    assert_eq!((cases, splits), (8690, 202994));
    println!("{cases} vectors; {splits} splits");
}
