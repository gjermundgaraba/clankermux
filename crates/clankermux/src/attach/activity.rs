use client::vt::{self, Scan};

#[derive(Default)]
pub(super) struct Activity {
    partial: Vec<u8>,
    state: State,
}

#[derive(Default)]
enum State {
    #[default]
    Keys,
    Mouse {
        left: u8,
        continuation: bool,
    },
    Paste(usize),
    MaybeReply(u8),
    Reply,
    LongCsi,
}

impl Activity {
    pub(super) fn typed(&mut self, bytes: &[u8]) -> bool {
        let mut typed = false;
        for &byte in bytes {
            typed |= self.feed(byte);
        }
        typed
    }

    fn feed(&mut self, byte: u8) -> bool {
        if byte == 0x1b && !matches!(self.state, State::Paste(_)) {
            self.partial.clear();
            self.partial.push(byte);
            self.state = State::Keys;
            return false;
        }
        match self.state {
            State::Keys => return self.key(byte),
            State::MaybeReply(kind) => {
                self.state = State::Reply;
                let reply = match kind {
                    b']' => byte.is_ascii_digit() || matches!(byte, b'l' | b'L'),
                    b'P' => byte.is_ascii_digit() || matches!(byte, b'>' | b'!'),
                    _ => byte == b'G',
                };
                if !reply {
                    self.state = State::Keys;
                    return self.key(byte);
                }
            }
            State::Reply => match byte {
                7 | 0x18 | 0x1a => self.state = State::Keys,
                b'\r' | b'\n' => {
                    self.state = State::Keys;
                    return self.key(byte);
                }
                _ => {}
            },
            State::LongCsi => {
                if !(0x20..=0x3f).contains(&byte) {
                    self.state = State::Keys;
                }
            }
            State::Mouse { left, continuation } => {
                if continuation && byte & 0xc0 == 0x80 {
                    self.state = State::Mouse {
                        left,
                        continuation: false,
                    };
                } else if left == 0 {
                    self.state = State::Keys;
                    return self.key(byte);
                } else {
                    self.state = State::Mouse {
                        left: left - 1,
                        continuation: (0xc2..=0xdf).contains(&byte),
                    };
                }
            }
            State::Paste(n) => {
                const END: &[u8] = b"\x1b[201~";
                let next = if byte == END[n] {
                    n + 1
                } else {
                    usize::from(byte == END[0])
                };
                self.state = if next == END.len() {
                    State::Keys
                } else {
                    State::Paste(next)
                };
            }
        }
        false
    }

    fn key(&mut self, byte: u8) -> bool {
        if self.partial.is_empty() {
            return true;
        }
        self.partial.push(byte);
        if vt::scan(&self.partial, false) == Scan::Incomplete {
            if self.partial.len() == 64 {
                self.state = State::LongCsi;
                self.partial.clear();
            }
            return false;
        }
        let typed = match self.partial.as_slice() {
            [0x1b, kind @ (b']' | b'P' | b'_')] => {
                self.state = State::MaybeReply(*kind);
                false
            }
            b"\x1b[M" => {
                self.state = State::Mouse {
                    left: 3,
                    continuation: false,
                };
                false
            }
            b"\x1b[200~" => {
                self.state = State::Paste(0);
                true
            }
            b"\x1b[201~" | b"\x1b\\" | b"\x1b^" | b"\x1bX" => false,
            [0x1b, b'[', .., b'u'] => vt::kitty_key(&self.partial).is_some(),
            [
                0x1b,
                b'[',
                params @ ..,
                b'A'..=b'F' | b'H' | b'P' | b'Q' | b'S' | b'Z' | b'~',
            ] => {
                let params = match params {
                    [base @ .., b':', b'1' | b'2'] => base,
                    _ => params,
                };
                params.iter().all(|b| b.is_ascii_digit() || *b == b';')
            }
            [0x1b, b'O', _] | [0x1b, 0..=127] => true,
            _ => false,
        };
        self.partial.clear();
        typed
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn split_reports_never_take_size_from_the_writer() {
        for reply in [
            &b"\x1b[1;2R"[..],
            b"\x1b[I",
            b"\x1b[O",
            b"\x1b[<64;30;5M",
            b"\x1b[Mabc",
            b"\x1b[M \xc2\x90\xc2\x88",
            b"\x1b[97;1:3u",
            b"\x1b]10;rgb:aa/00/00\x07",
        ] {
            for split in 0..=reply.len() {
                let mut activity = Activity::default();
                assert!(!activity.typed(&reply[..split]), "{reply:?} at {split}");
                assert!(!activity.typed(&reply[split..]), "{reply:?} at {split}");
                assert!(activity.typed(b"x"));
            }
        }
    }

    #[test]
    fn ss3_claims_on_the_third_byte_unless_escape_restarts_it() {
        for last in 0..=u8::MAX {
            let key = [0x1b, b'O', last];
            for split in 0..=key.len() {
                let mut activity = Activity::default();
                let first = activity.typed(&key[..split]);
                let second = activity.typed(&key[split..]);
                let claims = last != 0x1b;
                assert_eq!(first, claims && split == key.len(), "{key:?} at {split}");
                assert_eq!(second, claims && split < key.len(), "{key:?} at {split}");
            }
        }
    }

    #[test]
    fn paste_claims_once_and_keys_after_it_still_claim() {
        let mut activity = Activity::default();
        assert!(activity.typed(b"\x1b[200~pasted"));
        assert!(!activity.typed(b"text\x1b[20"));
        assert!(!activity.typed(b"1~"));
        for key in [
            &b"\x1b[A"[..],
            b"\x1bOP",
            b"\x1ba",
            b"\x1b[97;1:2u",
            b"\x1b[7;9R\r",
        ] {
            assert!(activity.typed(key));
        }
    }

    #[test]
    fn late_strings_can_straddle_any_read() {
        for body in [
            &b"\x1b]11;rgb:00/ff/00"[..],
            b"\x1b]ltitle",
            b"\x1b]Llabel",
            b"\x1bP!|00000000",
            b"\x1bP>|outer 1",
            b"\x1bP1+r746e=78",
            b"\x1b_Gi=1;OK",
        ] {
            for end in [&b"\x07"[..], b"\x1b\\", b"\x18", b"\x1a"] {
                let reply = [body, end].concat();
                for split in 0..=reply.len() {
                    let mut a = Activity::default();
                    assert!(!a.typed(&reply[..split]));
                    assert!(!a.typed(&reply[split..]));
                    assert!(a.typed(b"x"));
                }
            }
        }
    }

    #[test]
    fn alt_keys_that_look_like_string_openers_do_not_claim() {
        for key in [b"\x1b]", b"\x1bP", b"\x1b_", b"\x1b^", b"\x1bX"] {
            let mut a = Activity::default();
            assert!(!a.typed(key));
            assert!(a.typed(b"h"));
            assert!(a.typed(b"ello"));
        }
        for ambiguous in [&b"\x1b]ls"[..], b"\x1b]1abc", b"\x1bP>abc", b"\x1b_Gabc"] {
            for key in [
                &b"\r"[..],
                b"\n",
                b"\x1b[A",
                b"\x1b[200~",
                b"\x1b[I",
                b"\x1b[<0;2;1M",
            ] {
                let mut a = Activity::default();
                assert!(!a.typed(ambiguous));
                let mut claimed = false;
                for byte in key {
                    claimed |= a.typed(&[*byte]);
                }
                assert_eq!(claimed, !matches!(key, b"\x1b[I" | b"\x1b[<0;2;1M"));
            }
        }
    }

    #[test]
    fn escape_restarts_an_interrupted_sequence() {
        let long = [b"\x1b[".as_slice(), &[b'1'; 80]].concat();
        for prefix in [&b"\x1b"[..], b"\x1bO", b"\x1b[", b"\x1b[M ", &long] {
            for report in [
                &b"\x1b[I"[..],
                b"\x1b[O",
                b"\x1b[<64;1;2M",
                b"\x1b[Mabc",
                b"\x1b[7;9R",
                b"\x1b]11;rgb:11/22/33\x07",
                b"\x1b[A",
            ] {
                let bytes = [prefix, report].concat();
                for split in 0..=bytes.len() {
                    let mut a = Activity::default();
                    let typed = a.typed(&bytes[..split]) | a.typed(&bytes[split..]);
                    assert_eq!(typed, report == b"\x1b[A", "{bytes:?} at {split}");
                }
            }
        }
    }

    #[test]
    fn alt_controls_claim() {
        for control in (0..=31).chain([127]).filter(|&b| b != 0x1b) {
            assert!(Activity::default().typed(&[0x1b, control]), "{control}");
        }
    }

    #[test]
    fn functional_kitty_repeats_claim_but_releases_do_not() {
        for key in [b"\x1b[E", b"\x1b[P", b"\x1b[Q", b"\x1b[S"] {
            assert!(Activity::default().typed(key));
        }
        for key in [b"\x1b[1;1:2A", b"\x1b[3;1:2~"] {
            assert!(Activity::default().typed(key));
        }
        for release in [b"\x1b[1;1:3A", b"\x1b[3;1:3~", b"\x1b[1;1:2R"] {
            assert!(!Activity::default().typed(release));
        }
    }
}
