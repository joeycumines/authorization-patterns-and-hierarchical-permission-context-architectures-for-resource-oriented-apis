//! Decisions read from a byte stream: a fuzzer's input, or a seeded one.

/// An exhausted stream answers zero to everything, so every list puts its
/// plainest case first.
pub struct Choices<'a> {
    rest: &'a [u8],
    /// How much was left at the start of each step.
    left: Vec<usize>,
}

impl<'a> Choices<'a> {
    pub fn new(bytes: &'a [u8]) -> Self {
        Self {
            rest: bytes,
            left: Vec::new(),
        }
    }

    /// Whether to end here. Each world asks this once before each step.
    pub fn is_empty(&mut self) -> bool {
        self.left.push(self.rest.len());
        self.rest.is_empty()
    }

    /// Where each step began in the input.
    #[allow(dead_code, reason = "only the fuzz crate splices inputs")]
    pub fn steps(&self, input: &[u8]) -> Vec<usize> {
        self.left.iter().map(|left| input.len() - left).collect()
    }

    pub fn byte(&mut self) -> u8 {
        match self.rest.split_first() {
            Some((&byte, rest)) => {
                self.rest = rest;
                byte
            }
            None => 0,
        }
    }

    /// A number below `bound`, which must not be zero.
    pub fn below(&mut self, bound: usize) -> usize {
        let wide = bound > 256;
        let value = usize::from(self.byte())
            | if wide {
                usize::from(self.byte()) << 8
            } else {
                0
            };
        value % bound
    }

    pub fn pick<T: Clone>(&mut self, items: &[T]) -> T {
        items[self.below(items.len())].clone()
    }

    /// The first item seven times in eight, so that among several choices one
    /// is often the only odd one.
    pub fn usually<T: Clone>(&mut self, items: &[T]) -> T {
        if self.rarely(8) {
            self.pick(items)
        } else {
            items[0].clone()
        }
    }

    /// True about once in `odds`, and never on an exhausted stream.
    pub fn rarely(&mut self, odds: usize) -> bool {
        self.below(odds) == odds - 1
    }

    pub fn list<T>(&mut self, limit: usize, mut item: impl FnMut(&mut Self) -> T) -> Vec<T> {
        (0..self.below(limit + 1)).map(|_| item(self)).collect()
    }

    /// Raw input, for parsers.
    pub fn bytes(&mut self, limit: usize) -> &'a [u8] {
        let length = self.below(limit + 1).min(self.rest.len());
        let (bytes, rest) = self.rest.split_at(length);
        self.rest = rest;
        bytes
    }
}

/// A reproducible stream. Seeds that differ by one give unrelated streams.
pub fn seeded(seed: u64, length: usize) -> Vec<u8> {
    let mut state = seed.wrapping_add(1).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    (0..length)
        .map(|_| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            (state >> 32) as u8
        })
        .collect()
}
