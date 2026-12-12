use std::collections::VecDeque;
use std::sync::{Arc, Mutex};

const ENTRIES: usize = 8;
const MAX_BYTES: usize = 8 * 1024 * 1024;

struct Entry<K, V> {
    key: K,
    revision: u64,
    value: Arc<V>,
    bytes: usize,
}

pub(crate) struct Recent<K, V>(Mutex<VecDeque<Entry<K, V>>>);

impl<K: Eq, V> Recent<K, V> {
    pub fn new() -> Self {
        Self(Mutex::default())
    }

    pub fn get(&self, key: &K, revision: u64) -> Option<Arc<V>> {
        let mut entries = self.0.lock().unwrap();
        let index = entries.iter().position(|entry| &entry.key == key)?;
        if entries[index].revision != revision {
            entries.remove(index);
            return None;
        }
        Some(entries[index].value.clone())
    }

    pub fn insert(&self, key: K, revision: u64, value: V, bytes: usize) -> Arc<V> {
        let value = Arc::new(value);
        if bytes <= MAX_BYTES {
            let mut entries = self.0.lock().unwrap();
            entries.retain(|e| e.key != key);
            let mut total = bytes + entries.iter().map(|e| e.bytes).sum::<usize>();
            while entries.len() >= ENTRIES || total > MAX_BYTES {
                total -= entries.pop_front().unwrap().bytes;
            }
            entries.push_back(Entry {
                key,
                revision,
                value: value.clone(),
                bytes,
            });
        }
        value
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn both_limits_evict_the_oldest_entry_and_oversize_values_bypass_storage() {
        let recent = Recent::new();
        for key in 0..=ENTRIES {
            recent.insert(key, 0, key, 1);
        }
        assert!(recent.get(&0, 0).is_none());
        assert_eq!(recent.get(&1, 0).as_deref(), Some(&1));
        recent.insert(1, 0, 10, MAX_BYTES);
        assert_eq!(recent.get(&1, 0).as_deref(), Some(&10));
        assert!(recent.get(&2, 0).is_none());
        assert_eq!(*recent.insert(2, 0, 20, MAX_BYTES + 1), 20);
        assert!(recent.get(&2, 0).is_none());
        let previous = recent.get(&1, 0).unwrap();
        assert!(recent.get(&1, 1).is_none());
        assert_eq!(Arc::strong_count(&previous), 1);
    }
}
