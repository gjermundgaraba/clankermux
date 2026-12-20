include!("readtext.rs");

fn number(bytes: &mut &[u8]) -> usize {
    let (n, rest) = bytes.split_first().unwrap();
    *bytes = rest;
    usize::from(*n)
}

fn text<'a>(bytes: &mut &'a [u8]) -> &'a str {
    let n = number(bytes);
    let (data, rest) = bytes.split_at(n);
    *bytes = rest;
    std::str::from_utf8(data).unwrap()
}

fn cost(s: &str) -> usize {
    serde_json::to_vec(s).unwrap().len() - 2
}

fn turns(s: &str, budget: usize) {
    let line = newest_lines(s.to_owned(), 1);
    let start = s.len();
    let previous = cost("é\n");
    let kept = if line.ends_with('\n') && previous <= budget { previous } else { 0 };
    let expected = (cost(&line) + kept <= budget).then_some((cost(&line) + kept, start - line.len()));
    assert_eq!(whole(&line, kept, start, budget), expected, "{s:?}: {budget}");
    for (at, ch) in line.char_indices() {
        let rest = &line[at + ch.len_utf8()..];
        if cost(rest) > budget {
            continue;
        }
        let total = cost(&line[at..]);
        let old = start - rest.len();
        let expected = if total <= budget {
            (true, total, old - ch.len_utf8())
        } else {
            (false, cost(rest), old)
        };
        assert_eq!(
            fragment(s, &line, at, ch, cost(rest), old, budget),
            expected,
            "{s:?}: {at} {budget}"
        );
    }
}

mod rows {
    include!("row-check.rs");

    type Result<T> = std::result::Result<T, ()>;

    struct Term {
        top: Option<u32>,
        wraps: u32,
        missing: Option<u32>,
    }

    impl Term {
        fn screen_top(&self) -> Result<ScrollbackRow> {
            self.top.map(ScrollbackRow).ok_or(())
        }

        fn row_continues(&self, ScrollbackRow(i): ScrollbackRow) -> Result<bool> {
            (Some(i) != self.missing).then_some(self.wraps & (1 << i) != 0).ok_or(())
        }
    }

    pub fn check() {
        let mut comparisons = 0;
        for top in (0..=8).map(Some).chain([None]) {
            let last = top.unwrap_or(0);
            for wraps in 0..1 << (last + 1) {
                for missing in (0..=last).map(Some).chain([None]) {
                    let t = Term { top, wraps, missing };
                    for n in (0..=last as usize + 1).chain([usize::MAX]) {
                        assert_eq!(t.history_start(n), t.projected(n),
                            "top={top:?}, wraps={wraps}, missing={missing:?}, lines={n}");
                        comparisons += 1;
                    }
                }
            }
        }
        println!("Screen origin: {comparisons} paired queries");
    }
}

fn main() {
    rows::check();
    let data = std::fs::read("readtext.bin").unwrap();
    let mut bytes = data.as_slice();
    let mut strings = 0;
    let mut cuts = 0;
    while !bytes.is_empty() {
        let s = text(&mut bytes);
        let n = number(&mut bytes);
        strings += 1;
        assert_eq!(cost(s), n, "{s:?}");
        assert_eq!(json_len(s), n, "{s:?}");
        for lines in 1..=4 {
            assert_eq!(newest_lines(s.to_owned(), lines), text(&mut bytes), "{s:?}: {lines}");
        }
        for budget in 0..=n + 1 {
            cuts += 1;
            let truncated = number(&mut bytes) == 1;
            let expected = text(&mut bytes);
            let mut actual = s.to_owned();
            assert_eq!(fits_json(s, budget), n <= budget, "{s:?}: {budget}");
            assert_eq!(fit_json(&mut actual, budget), truncated, "{s:?}: {budget}");
            assert_eq!(actual, expected, "{s:?}: {budget}");
            turns(s, budget);
        }
    }
    assert_eq!(strings, 824);
    println!("Read text: {strings} strings, {cuts} cuts");
}
