use std::io::{self, BufRead};

#[expect(dead_code)]
mod original {
    include!("outer_vt.rs");
}

mod projected {
    include!("key_event.rs");
}

fn main() {
    let mut count = 0;
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let mut words = line.split_ascii_whitespace();
        let expected = words.next().unwrap();
        let release = words.next().unwrap().parse::<bool>().unwrap();
        let seq: Vec<u8> = words.map(|b| b.parse().unwrap()).collect();
        let key = original::kitty_key(&seq).map(|k| (k.code, k.mods));
        let text = match key {
            None => "-".to_owned(),
            Some((code, mods)) => format!("{code}:{mods}"),
        };
        assert_eq!(text, expected, "{seq:?}");
        assert_eq!(
            key,
            projected::kitty_key(&seq).map(|k| (k.code, k.mods)),
            "{seq:?}"
        );
        assert_eq!(original::kitty_release(&seq), release, "{seq:?}");
        assert_eq!(projected::kitty_release(&seq), release, "{seq:?}");
        count += 1;
    }
    assert_eq!(count, 13648);
}
