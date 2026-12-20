include!("original.rs");

fn main() {
    let mut expected = std::io::stdin().lines();
    for hi in 0..128 {
        for lo in 0..128 {
            let pair = [hi, lo];
            let text = std::str::from_utf8(&pair).unwrap();
            let value = match expected.next().unwrap().unwrap().as_str() {
                "-" => None,
                n => Some(n.parse::<u8>().unwrap()),
            };
            assert_eq!(u8::from_str_radix(text, 16).ok(), value, "{text:?}");
            for pos in [1, 3, 5] {
                let mut color = *b"#012345";
                color[pos..pos + 2].copy_from_slice(&pair);
                let name = std::str::from_utf8(&color).unwrap();
                let rgb = value.map(|v| {
                    let mut channels = [1, 35, 69];
                    channels[pos / 2] = v;
                    let [r, g, b] = channels;
                    Rgb { r, g, b }
                });
                assert_eq!(parse_rgb(name), rgb, "{name:?}");
            }
        }
    }
    assert!(expected.next().is_none());
}
