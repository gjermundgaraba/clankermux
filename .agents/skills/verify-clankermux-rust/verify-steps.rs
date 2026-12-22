use std::io::BufRead;
include!("snapshot.rs");
fn main() {
    let mut ready = Source {
        data: vec![0; 20],
        pos: 0,
        next_record: 0,
    };
    ready.data[10] = 5;
    ready.pos = ready_end(&ready.data).unwrap();
    ready.store_ready();
    assert_eq!(ready.next_record, 20);

    let mut checked = 0;
    for row in std::io::stdin().lock().lines().map(Result::unwrap) {
        let mut fields = row.split(' ').skip(2);
        let next: usize = fields.next().unwrap().parse().unwrap();
        let needed: usize = fields.next().unwrap().parse().unwrap();
        let data = fields.map(|b| b.parse().unwrap()).collect::<Vec<u8>>();
        if needed > 0 {
            let mut source = Source {
                data: data[..needed].to_vec(),
                pos: 3,
                next_record: 3,
            };
            let end = step_end(&source.data, source.next_record).unwrap();
            source.pos = needed;
            source.store_step(end);
            assert_eq!(source.next_record, next);
            source.push(&data[needed..]);
            assert_eq!(source.data, data[next..]);
            assert_eq!(source.pos, needed - next);
            assert_eq!(source.next_record, 0);
            assert_eq!(
                step_end(&source.data, source.next_record),
                step_end(&data, next).map(|end| end - next)
            );
        }
        for n in 0..=data.len() {
            let expected = (needed > 0 && n >= needed).then_some(next);
            assert_eq!(step_end(&data[..n], 3), expected, "{row} at {n}");
            checked += 1;
        }
    }
    assert_eq!(checked, 25_228);
}
