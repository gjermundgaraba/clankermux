include!("cache.rs");

type Image = Vec<(String, u64, u64, usize)>;
type Step = (Option<Arc<u64>>, Image);

mod explicit {
    include!("recent.rs");

    pub(super) struct State(VecDeque<Entry<String, u64>>);

    impl Default for State {
        fn default() -> Self {
            Self(Recent::new().0.into_inner().unwrap())
        }
    }

    impl State {
        pub(super) fn apply(
            &mut self,
            key: String,
            rev: u64,
            write: Option<(u64, usize)>,
        ) -> super::Step {
            let result = match write {
                Some((v, n)) => Some(insert(&mut self.0, key, rev, v, n)),
                None => get(&mut self.0, &key, rev),
            };
            let image = self
                .0
                .iter()
                .map(|e| (e.key.clone(), e.revision, *e.value, e.bytes))
                .collect();
            (result, image)
        }
    }
}

fn main() {
    let original = Recent::<String, u64>::new();
    let mut state = explicit::State::default();
    let mut calls = 0;
    let mut check = |k: usize, rev: u64, size: Option<usize>| {
        calls += 1;
        let id = format!("id-{k}");
        let actual = match size {
            Some(n) => Some(original.insert(id.clone(), rev, calls, n)),
            None => original.get(&id, rev),
        };
        let entries = original.0.lock().unwrap();
        let image: Image = entries
            .iter()
            .map(|e| (e.key.clone(), e.revision, *e.value, e.bytes))
            .collect();
        let expected = state.apply(id, rev, size.map(|n| (calls, n)));
        assert_eq!((actual, image), expected, "step {calls}");
        expected.0.is_some()
    };
    for i in 0..8 {
        check(i, 1, Some(16));
    }
    assert!(check(0, 1, None));
    check(8, 1, Some(16));
    assert!(!check(0, 1, None));
    check(1, 2, Some(64));
    check(1, 3, Some(MAX_BYTES + 1));
    assert!(check(1, 2, None));
    assert!(!check(1, 3, None));
    assert!(!check(1, 2, None));
    check(4, 3, Some(MAX_BYTES));
    assert!(!check(8, 1, None));
    assert!(check(4, 3, None));
    let mut seed = 42u64;
    for i in 0..4096 {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
        let size = match seed % 8 {
            0..=2 => None,
            3 => Some(MAX_BYTES + 1),
            4 => Some(MAX_BYTES),
            _ => Some((seed >> 16) as usize % 2048),
        };
        check((seed >> 32) as usize % 12, i % 3, size);
    }
    println!("Recent: {calls} paired operations");
}
