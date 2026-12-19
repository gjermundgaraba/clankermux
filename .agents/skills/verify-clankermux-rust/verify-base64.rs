use base64::{Engine, engine::general_purpose::STANDARD};

fn main() {
    let vectors = std::fs::read_to_string("base64.txt").unwrap();
    let mut lines = vectors.lines();
    let mut check = |bytes: Vec<u8>| {
        let text = lines.next().unwrap();
        assert_eq!(STANDARD.encode(&bytes), text);
        assert_eq!(STANDARD.decode(text).unwrap(), bytes);
    };
    check(vec![]);
    for i in u8::MIN..=u8::MAX {
        check(vec![i]);
        for j in u8::MIN..=u8::MAX {
            check(vec![i, j]);
        }
    }
    for len in 3..259 {
        check((u8::MIN..=u8::MAX).cycle().take(len).collect());
    }
    let invalid = lines.collect::<Vec<_>>();
    assert_eq!(invalid.len(), 9);
    for text in invalid {
        assert!(STANDARD.decode(text).is_err(), "{text:?}");
    }
}
