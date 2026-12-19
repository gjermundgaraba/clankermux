use super::{MarkerKind, Stream};
use proptest::prelude::*;
use proto::Resized;

#[derive(Clone, Debug)]
enum Event {
    Output(Vec<u8>),
    Resize,
}

fn check_history(trace: &[Event], ring: usize, marker_limit: usize) {
    let mut stream = Stream::new(ring, marker_limit);
    let mut bytes = Vec::new();
    let mut markers = Vec::new();
    for event in trace {
        match event {
            Event::Output(chunk) => {
                stream.append(chunk);
                bytes.extend_from_slice(chunk);
            }
            Event::Resize => {
                let index = u16::try_from(markers.len()).unwrap();
                let (cols, rows) = (81 + index, 24 + index);
                stream.add_marker(MarkerKind::Resized { cols, rows });
                markers.push(Resized {
                    seq: markers.len() as u64 + 1,
                    offset: bytes.len() as u64,
                    cols,
                    rows,
                });
            }
        }
    }

    let case = || format!("ring={ring}, marker_limit={marker_limit}, trace={trace:?}");
    let start = bytes.len().saturating_sub(ring);
    assert_eq!(stream.offset(), bytes.len() as u64, "{}", case());
    assert_eq!(stream.retained_start(), start as u64, "{}", case());
    let expired = markers
        .partition_point(|m| m.offset < start as u64)
        .max(markers.len().saturating_sub(marker_limit));
    for offset in start.saturating_sub(1)..=bytes.len() + 1 {
        let through = markers.iter().filter(|m| m.offset <= offset as u64).count();
        assert_eq!(
            stream.seq_at(offset as u64),
            through.max(expired) as u64,
            "offset={offset}, {}",
            case()
        );
        assert_eq!(
            stream.read(offset as u64, u64::MAX).as_deref(),
            bytes.get(offset..).filter(|_| offset >= start),
            "offset={offset}, {}",
            case()
        );
    }

    assert_eq!(stream.latest_seq(), markers.len() as u64, "{}", case());
    for after in 0..=markers.len() {
        assert_eq!(
            stream.markers_retained_after(after as u64),
            after >= expired,
            "after={after}, {}",
            case()
        );
        assert_eq!(
            stream
                .markers_after(after as u64)
                .map(|m| {
                    let MarkerKind::Resized { cols, rows } = m.kind else {
                        panic!("expected resize after={after}, {}", case());
                    };
                    Resized {
                        seq: m.seq,
                        offset: m.offset,
                        cols,
                        rows,
                    }
                })
                .collect::<Vec<_>>(),
            markers[after.max(expired)..],
            "after={after}, {}",
            case()
        );
    }
}

#[test]
fn all_short_histories() {
    fn visit(trace: &mut Vec<Event>, remaining: usize) {
        if remaining == 0 {
            for ring in 0..=3 {
                for marker_limit in 0..=2 {
                    check_history(trace, ring, marker_limit);
                }
            }
        } else {
            for event in [
                Event::Resize,
                Event::Output(vec![1]),
                Event::Output(vec![2, 3]),
                Event::Output(vec![4, 5, 6, 7]),
            ] {
                trace.push(event);
                visit(trace, remaining - 1);
                trace.pop();
            }
        }
    }
    for length in 0..=5 {
        visit(&mut Vec::new(), length);
    }
}

proptest! {
    #[test]
    fn arbitrary_histories(
        ring in 0..=128_usize,
        marker_limit in 0..=16_usize,
        trace in prop::collection::vec(prop_oneof![
            Just(Event::Resize),
            prop::collection::vec(any::<u8>(), 0..=64).prop_map(Event::Output),
        ], 0..=64)
    ) {
        check_history(&trace, ring, marker_limit);
    }
}
