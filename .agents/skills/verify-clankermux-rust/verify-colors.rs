include!("colors.rs");

fn main() {
    let mut numbers = std::io::stdin()
        .lines()
        .map(|line| line.unwrap().parse::<u64>().unwrap());
    let half = numbers.next().unwrap();
    let grid: [[u64; 3]; 256] =
        std::array::from_fn(|_| std::array::from_fn(|_| numbers.next().unwrap()));
    assert_eq!(numbers.next(), None);
    for (r, &[red, _, _]) in grid.iter().enumerate() {
        for (g, &[_, green, _]) in grid.iter().enumerate() {
            for (b, &[_, _, blue]) in grid.iter().enumerate() {
                let score = red + green + blue;
                let dark = score < half;
                assert!(!dark || score + 10000 <= half);
                let bg = Some(Rgb {
                    r: r as u8,
                    g: g as u8,
                    b: b as u8,
                });
                let answer = Effects { scheme: None, bg }.scheme_answer();
                let expected = if dark {
                    ColorScheme::Dark
                } else {
                    ColorScheme::Light
                };
                assert_eq!(answer, Some(expected), "{bg:?}");
            }
        }
    }
}
