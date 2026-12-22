#[allow(dead_code)]
mod outer_vt;
#[expect(dead_code)]
mod key_scan;

use key_scan::KeySpan;
use outer_vt::Scan;
use std::io::{self, BufRead};

fn main() {
    let cursor = outer_vt::Shape::Csi {
        private: None,
        intermediates: Vec::new(),
        final_byte: b'R',
    };
    assert_eq!(outer_vt::shape(b"\x1b[1;2R"), Some(cursor.clone()));
    assert_eq!(outer_vt::shape(b"\x1b[10;5R"), Some(cursor));
    let mut count = 0;
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let mut fields = line.split_whitespace();
        let expected = fields.next().unwrap();
        let strings = fields.next().unwrap().parse().unwrap();
        let bytes: Vec<u8> = fields.map(|s| s.parse().unwrap()).collect();
        let raw = outer_vt::scan(&bytes, strings);
        let projected = key_scan::scan(&bytes, strings);
        let result = match (raw, projected) {
            (Scan::Plain(n), KeySpan::Plain(m)) if n == m => format!("p{n}"),
            (Scan::Sequence(n), KeySpan::Sequence(m)) if n == m => format!("s{n}"),
            (Scan::Incomplete, KeySpan::Incomplete) => "i".to_owned(),
            _ => panic!("{line}: {raw:?} != {projected:?}"),
        };
        assert_eq!(expected, result, "{line}");
        count += 1;
    }
    assert_eq!(count, 33_412);
}
