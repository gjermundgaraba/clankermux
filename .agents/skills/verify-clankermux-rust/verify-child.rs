mod live {
    include!("observed.rs");
}

include!("sample.rs");

fn main() {
    if std::env::args().nth(1).as_deref() == Some("sample") {
        println!("{}", live::now());
        return;
    }
    let mut count = 0;
    for line in std::io::stdin().lines() {
        let line = line.unwrap();
        let mut fields = line.split(' ');
        let civil = jiff::civil::datetime(
            fields.next().unwrap().parse().unwrap(),
            fields.next().unwrap().parse().unwrap(),
            fields.next().unwrap().parse().unwrap(),
            fields.next().unwrap().parse().unwrap(),
            fields.next().unwrap().parse().unwrap(),
            fields.next().unwrap().parse().unwrap(),
            fields.next().unwrap().parse().unwrap(),
        );
        let timestamp = jiff::tz::Offset::UTC.to_timestamp(civil).unwrap();
        assert_eq!(now(timestamp), fields.next().unwrap());
        assert_eq!(fields.next(), None);
        count += 1;
    }
    assert_eq!(count, 10528);
}
