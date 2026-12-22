mod key_shape;
#[expect(dead_code)]
mod outer_vt;

use key_shape::Signature;
use outer_vt::Shape;
use std::io::{self, BufRead};

fn bytes(xs: &[u8]) -> String {
    xs.iter().map(u8::to_string).collect::<Vec<_>>().join(",")
}

fn main() {
    let mut count = 0;
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let mut fields = line.split_whitespace();
        let expected = fields.next().unwrap();
        let seq: Vec<u8> = fields.map(|s| s.parse().unwrap()).collect();
        let raw = outer_vt::shape(&seq);
        let projected = key_shape::shape(&seq).map(|shape| match shape {
            Signature::Csi {
                private,
                intermediates,
                final_byte,
            } => Shape::Csi {
                private,
                intermediates,
                final_byte,
            },
            Signature::Osc(n) => Shape::Osc(n),
            Signature::Dcs(d) => Shape::Dcs(d),
            Signature::Apc(k) => Shape::Apc(k),
        });
        assert_eq!(raw, projected, "{line}");
        let result = match raw {
            Some(Shape::Csi {
                private,
                intermediates,
                final_byte,
            }) => format!(
                "c:{}:{}:{final_byte}",
                bytes(private.as_slice()),
                bytes(&intermediates)
            ),
            Some(Shape::Osc(n)) => format!("o:{}", bytes(&n)),
            Some(Shape::Dcs(d)) => format!("d:{}", bytes(&d)),
            Some(Shape::Apc(k)) => format!("a:{}", bytes(k.as_slice())),
            None => "-".to_owned(),
        };
        assert_eq!(expected, result, "{line}");
        count += 1;
    }
    assert_eq!(count, 14_735);
}
