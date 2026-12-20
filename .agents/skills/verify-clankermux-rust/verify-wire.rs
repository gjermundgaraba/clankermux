use proto::{FrameType, encode_output_frame};

fn main() {
    json_chars();
    for byte in 0..=u8::MAX {
        let expected = FrameType::ALL.iter().find(|&&t| t as u8 == byte);
        assert_eq!(FrameType::from_u8(byte).as_ref(), expected, "{byte:#04x}");
    }

    let channel = 0x04030201;
    let offset = 0x0807060504030201;
    assert_eq!(
        encode_output_frame(channel, offset, &[], &[]),
        [0x94, 0, 1, 2, 3, 4, 8, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8]
    );
    assert_eq!(
        encode_output_frame(channel, offset, &[0xff], &[0, 0x80]),
        [
            0x94, 0, 1, 2, 3, 4, 11, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 0xff, 0, 0x80
        ]
    );
    for cut in [0, 2, 4] {
        let (left, right) = b"abcd".split_at(cut);
        assert_eq!(
            encode_output_frame(channel, offset, left, right),
            [
                0x94, 0, 1, 2, 3, 4, 12, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, b'a', b'b', b'c', b'd'
            ]
        );
    }

    println!("import Gate.Types\ndef Gate.serializedName : gate.proto.message.ErrorCode → String");
    for error in proto::catalog::catalog(None).errors {
        let code = error.code;
        let variant = format!("{code:?}");
        let name = code.to_string();
        assert!(variant.starts_with(|c: char| c.is_ascii_uppercase()));
        assert!(variant.bytes().all(|b| b.is_ascii_alphanumeric()));
        assert!(name.bytes().all(|b| b.is_ascii_lowercase() || b == b'_'));
        assert_eq!(serde_json::to_value(code).unwrap(), name);
        println!("  | .{variant} => {name:?}");
    }
}

fn json_chars() {
    let bytes = std::fs::read("chars.bin").unwrap();
    let mut expected = bytes.as_slice();
    let mut encoded = Vec::new();
    for ch in char::MIN..=char::MAX {
        let (&len, rest) = expected.split_first().expect("one length per scalar");
        assert_eq!(proto::json_char_len(ch), usize::from(len), "{ch:?}");
        let (escape, tail) = rest.split_at(usize::from(len));
        encoded.clear();
        serde_json::to_writer(&mut encoded, &ch).unwrap();
        assert_eq!(&encoded[1..encoded.len() - 1], escape, "{ch:?}");
        expected = tail;
    }
    assert!(expected.is_empty());
}
