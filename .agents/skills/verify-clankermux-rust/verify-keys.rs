use serde_json::{Value, from_str, json};

include!("parser.rs");
include!("symbols.rs");

fn main() {
    let mut lines = std::io::stdin().lines().map(Result::unwrap);
    let named = NAMED
        .iter()
        .map(|&(name, key)| (name, symbol(key)))
        .collect::<Vec<_>>();
    let punctuation = PUNCTUATION
        .iter()
        .map(|&(lo, hi, key)| (lo, (hi, symbol(key))))
        .collect::<Vec<_>>();
    assert_eq!(
        json!(named),
        from_str::<Value>(&lines.next().unwrap()).unwrap()
    );
    assert_eq!(
        json!(punctuation),
        from_str::<Value>(&lines.next().unwrap()).unwrap()
    );

    let mut count = 0;
    for line in lines {
        let (name, expected): (String, Value) = from_str(&line).unwrap();
        let actual = KeyPress::parse(&name).map(|k| {
            json!({
                "key": symbol(k.key),
                "mods": k.mods.0,
                "text": k.text,
                "unshifted": k.unshifted,
                "shiftConsumed": k.shift_consumed,
            })
        });
        assert_eq!(json!(actual), expected, "{name:?}");
        count += 1;
    }
    assert_eq!(count, 738);
}
