use std::io::{self, BufRead};

include!("tail_native.rs");

#[expect(dead_code, reason = "the lifted copy only checks the filter, not the page helpers")]
mod lifted {
    include!("text_filter.rs");

    pub fn check(
        chunks: [&[u8]; 2],
        previous: Option<u8>,
        cut: bool,
        max: usize,
        budget: usize,
        ended: bool,
    ) -> (String, usize, bool) {
        let mut f = Filter::new(previous, cut);
        let ran = f.run(chunks, max, budget, ended);
        (f.out, ran.consumed, ran.unfinished)
    }
}

fn bytes(s: &str) -> Vec<u8> {
    s.split_terminator(',').map(|b| b.parse().unwrap()).collect()
}

fn page(result: Result<proto::Tail, Fail>) -> String {
    match result {
        Ok(p) => format!(
            "{}:{}:{}:{}:{}",
            p.text.bytes().map(|b| b.to_string()).collect::<Vec<_>>().join(","),
            p.start_offset,
            p.next_offset,
            p.complete,
            p.truncated,
        ),
        Err((code, _)) => code.to_string(),
    }
}

fn main() {
    let mut p = TailParams { session: String::new(), after: 0, max_bytes: None };
    assert_eq!(limit(&p, 4095).unwrap(), (65536, 0));
    p.max_bytes = Some(0);
    assert_eq!(limit(&p, 4096).unwrap_err().0, ErrorCode::InvalidRequest);
    assert_eq!(page(parked(&p, 1)), ":1:1:true:true");
    p.after = 2;
    assert_eq!(page(parked(&p, 1)), "invalid_request");
    assert_eq!(page(parked(&p, 2)), ":2:2:true:false");
    assert_eq!(
        page(live(&p, 1, 0, Filter::new(None, false), Ran { consumed: 0, unfinished: false })),
        "invalid_request"
    );
    let mut splits = 0;
    let mut cases = 0;
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let [raw, max, frame, ended, cut, prev, out, consumed, pending, reply] =
            <[&str; 10]>::try_from(line.split('|').collect::<Vec<_>>()).unwrap();
        let data = bytes(raw);
        let prev = bytes(prev).first().copied();
        let cut: bool = cut.parse().unwrap();
        let ended = ended.parse().unwrap();
        let budget: usize = frame.parse().unwrap();
        let max: usize = max.parse().unwrap();
        let expected = (
            String::from_utf8(bytes(out)).unwrap(),
            consumed.parse().unwrap(),
            pending.parse().unwrap(),
        );
        let start = u64::from(cut || prev.is_some());
        p.after = u64::from(prev.is_some());
        p.max_bytes = Some(max as u64);
        assert_eq!(limit(&p, budget as u64 + 4096).unwrap(), (max as u64, budget));
        let end = start + data.len() as u64;
        cases += 1;
        for i in 0..=data.len() {
            splits += 1;
            let chunks = [&data[..i], &data[i..]];
            let mut filter = Filter::new(prev, cut);
            let ran = filter.run(chunks, max, budget, ended);
            assert_eq!(
                (&filter.out, ran.consumed, ran.unfinished),
                (&expected.0, expected.1, expected.2),
                "{line}, split {i}"
            );
            assert_eq!(
                lifted::check(chunks, prev, cut, max, budget, ended),
                expected,
                "{line}, lifted split {i}"
            );
            assert_eq!(
                page(live(&p, end, u64::from(cut), filter, ran)),
                reply,
                "{line}, split {i}"
            );
        }
    }
    assert_eq!(cases, 13248);
    assert_eq!(splits, 74016);
    println!("tail: {cases} cases, {splits} two-slice splits");
}
