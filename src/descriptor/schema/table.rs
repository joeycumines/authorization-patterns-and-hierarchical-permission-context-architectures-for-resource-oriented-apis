//! A crit-bit tree over byte strings, held in a vector.
//!
//! Every byte position of a key contributes nine bits, most significant first:
//! those of the byte plus one, or zero past the end. A key that is a prefix of
//! another therefore differs from it at a definite bit, and a key has no set
//! bit from `9 * (len + 1)` on.
//!
//! Finding a key follows at most as many forks as the key itself has bits,
//! whatever the other keys are, and compares one stored key in full.

use alloc::vec::Vec;

/// A node of the tree. Children are indices into the same vector.
#[derive(Clone, Copy)]
enum Node {
    /// The position of a key.
    Key(usize),
    /// The keys below agree on every bit before `bit`. Those with a zero there
    /// are below `zero`, the others below `one`, and `key` is any one of them.
    Fork {
        bit: usize,
        key: usize,
        zero: usize,
        one: usize,
    },
}

/// Byte strings numbered in order of arrival and found again by their spelling.
pub struct Table {
    keys: Vec<Vec<u8>>,
    nodes: Vec<Node>,
}

impl Table {
    /// A table without keys.
    pub fn new() -> Self {
        Table {
            keys: Vec::new(),
            nodes: Vec::new(),
        }
    }

    /// The position of `key`.
    pub fn find(&self, key: &[u8]) -> Option<usize> {
        if self.nodes.is_empty() {
            return None;
        }
        let near = self.nearest(key);
        match difference(&self.keys[near], key) {
            None => Some(near),
            Some(_) => None,
        }
    }

    /// The position of `key`, and whether this call added it.
    pub fn insert(&mut self, key: &[u8]) -> (usize, bool) {
        let new = self.keys.len();
        if self.nodes.is_empty() {
            self.nodes.push(Node::Key(new));
        } else {
            let near = self.nearest(key);
            match difference(&self.keys[near], key) {
                None => return (near, false),
                Some(bit) => self.attach(key, bit, new),
            }
        }
        self.keys.push(key.to_vec());
        (new, true)
    }

    /// The positions of the keys, in byte order of the keys.
    pub fn sorted(&self) -> Vec<usize> {
        let mut order = Vec::new();
        let mut pending = Vec::new();
        if !self.nodes.is_empty() {
            pending.push(0);
        }
        let mut visited = 0;
        while visited < self.nodes.len() {
            let Some(index) = pending.pop() else {
                break;
            };
            match self.nodes[index] {
                Node::Key(position) => order.push(position),
                Node::Fork { zero, one, .. } => {
                    pending.push(one);
                    pending.push(zero);
                }
            }
            visited += 1;
        }
        order
    }

    /// Puts a fork at `bit` above the keys that agree with `key` before it, with
    /// `key` itself, at position `new`, on the other side.
    fn attach(&mut self, key: &[u8], bit: usize, new: usize) {
        let slot = self.descend(key, bit);
        let old = self.nodes.len();
        self.nodes.push(self.nodes[slot]);
        self.nodes.push(Node::Key(new));
        self.nodes[slot] = if test(key, bit) {
            Node::Fork {
                bit,
                key: new,
                zero: old,
                one: old + 1,
            }
        } else {
            Node::Fork {
                bit,
                key: new,
                zero: old + 1,
                one: old,
            }
        };
    }

    /// The only key of a table with nodes that can equal `key`.
    fn nearest(&self, key: &[u8]) -> usize {
        let limit = if key.len() < usize::MAX / 9 {
            9 * (key.len() + 1)
        } else {
            usize::MAX
        };
        match self.nodes[self.descend(key, limit)] {
            Node::Key(near) => near,
            Node::Fork { key: near, .. } => near,
        }
    }

    /// The first node on the path of `key` that tests no bit before `limit`.
    fn descend(&self, key: &[u8], limit: usize) -> usize {
        let mut at = 0;
        let mut index = 0;
        while at < limit {
            match self.nodes[index] {
                Node::Key(_) => break,
                Node::Fork { bit, zero, one, .. } => {
                    if bit >= limit {
                        break;
                    }
                    index = if test(key, bit) { one } else { zero };
                    at = bit + 1;
                }
            }
        }
        index
    }
}

/// Whether bit `at` of `key` is set.
fn test(key: &[u8], at: usize) -> bool {
    let position = at / 9;
    if position >= key.len() {
        return false;
    }
    let weight = match at % 9 {
        0 => 256,
        1 => 128,
        2 => 64,
        3 => 32,
        4 => 16,
        5 => 8,
        6 => 4,
        7 => 2,
        _ => 1,
    };
    (key[position] as usize + 1) / weight % 2 == 1
}

/// The first bit where two keys differ, if they do.
fn difference(left: &[u8], right: &[u8]) -> Option<usize> {
    let same = shared(left, right);
    if same == left.len() && same == right.len() {
        None
    } else {
        Some(split(left, right, 9 * same))
    }
}

/// The number of leading bytes two keys share.
fn shared(left: &[u8], right: &[u8]) -> usize {
    let mut at = 0;
    while at < left.len() && at < right.len() && left[at] == right[at] {
        at += 1;
    }
    at
}

/// The first bit from `start` on where two keys differ. There must be one.
fn split(left: &[u8], right: &[u8], start: usize) -> usize {
    let mut at = start;
    while test(left, at) == test(right, at) {
        at += 1;
    }
    at
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;

    /// Inserts every key twice over and compares each step with a plain list.
    fn agrees(keys: &[Vec<u8>], absent: &[Vec<u8>]) {
        let mut table = Table::new();
        let mut list: Vec<Vec<u8>> = Vec::new();
        for key in keys.iter().chain(keys) {
            let known = list.iter().position(|other| other == key);
            assert_eq!(table.find(key), known);
            let expected = match known {
                Some(index) => (index, false),
                None => {
                    list.push(key.clone());
                    (list.len() - 1, true)
                }
            };
            assert_eq!(table.insert(key), expected);
            assert_eq!(table.find(key), Some(expected.0));
        }
        assert_eq!(table.keys, list);
        for key in keys.iter().chain(absent) {
            assert_eq!(table.find(key), list.iter().position(|other| other == key));
        }
        let mut order: Vec<usize> = (0..list.len()).collect();
        order.sort_by_key(|&index| &list[index]);
        assert_eq!(table.sorted(), order);
    }

    /// A repeatable sequence of pseudorandom words.
    fn words(mut state: u64) -> impl FnMut() -> u64 {
        move || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        }
    }

    #[test]
    fn an_empty_table_holds_nothing() {
        let table = Table::new();
        assert_eq!(table.find(b""), None);
        assert_eq!(table.find(b"a"), None);
        assert_eq!(table.sorted(), Vec::<usize>::new());
    }

    #[test]
    fn every_byte_and_the_end_are_told_apart() {
        let mut keys: Vec<Vec<u8>> = (0..=255).map(|byte| vec![byte]).collect();
        keys.push(vec![]);
        keys.extend((0..=255).map(|byte| vec![byte, 0]));
        keys.extend((0..=255).map(|byte| vec![0, byte]));
        agrees(&keys, &[vec![0, 0, 0], vec![255, 255], vec![255, 255, 255]]);
        keys.reverse();
        agrees(&keys, &[]);
    }

    #[test]
    fn prefixes_of_each_other_are_told_apart() {
        for byte in [0, 1, 127, 128, 254, 255] {
            let mut keys: Vec<Vec<u8>> = (0..200).map(|len| vec![byte; len]).collect();
            agrees(&keys, &[vec![byte; 200], vec![byte; 1000]]);
            keys.reverse();
            agrees(&keys, &[]);
        }
    }

    #[test]
    fn long_common_prefixes_are_told_apart() {
        let mut keys = Vec::new();
        for tail in 0..=255u8 {
            let mut key = vec![b'x'; 3000];
            key.push(tail);
            keys.push(key.clone());
            key[1500] = tail;
            keys.push(key);
        }
        agrees(&keys, &[vec![b'x'; 3000], vec![b'x'; 3002]]);
    }

    #[test]
    fn random_keys_agree_with_a_list() {
        for seed in 1..40 {
            let mut next = words(0x9E37_79B9_7F4A_7C15 ^ seed);
            let letters = &[0, 255, 128, 127, 1][..1 + next() as usize % 5];
            let mut key = |longest: u64| -> Vec<u8> {
                (0..next() % (longest + 1))
                    .map(|_| letters[next() as usize % letters.len()])
                    .collect()
            };
            let keys: Vec<_> = (0..300).map(|_| key(8)).collect();
            let absent: Vec<_> = (0..300).map(|_| key(9)).collect();
            agrees(&keys, &absent);
        }
    }

    /// The keys 0 to 5791 bytes long spell just under 16 MiB, and the walk for
    /// each passes a fork for every shorter one.
    #[test]
    fn sixteen_mebibytes_of_prefixes_are_numbered() {
        let longest = vec![b'n'; 5791];
        let mut table = Table::new();
        for len in 0..=longest.len() {
            assert_eq!(table.insert(&longest[..len]), (len, true));
        }
        for len in 0..=longest.len() {
            assert_eq!(table.find(&longest[..len]), Some(len));
        }
    }

    #[test]
    fn a_million_short_names_are_numbered() {
        let mut table = Table::new();
        for number in 0..1_000_000u32 {
            let name = std::format!("n{number}");
            assert_eq!(table.insert(name.as_bytes()), (number as usize, true));
        }
        for number in 0..1_000_000u32 {
            let name = std::format!("n{number}");
            assert_eq!(table.find(name.as_bytes()), Some(number as usize));
        }
    }
}
