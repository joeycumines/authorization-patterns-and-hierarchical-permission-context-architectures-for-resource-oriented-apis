//! A branch of its own for each transition of a world, so that an engine
//! keeps an input that reaches a new one even if it runs no new code.

use std::hint::black_box;

#[inline(never)]
fn hit<const HIGH: usize, const LOW: usize>() {
    // The numbers keep the instances from being merged into one.
    black_box(HIGH * 32 + LOW);
}

macro_rules! table {
    ($($n:literal)*) => { table!(@rows [$($n)*] $($n)*) };
    (@rows $lows:tt $($high:literal)*) => { [$(table!(@row $high $lows)),*] };
    (@row $high:literal [$($low:literal)*]) => { [$(hit::<$high, $low> as fn()),*] };
}

static EDGES: [[fn(); 32]; 32] = table!(
    0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26 27 28 29 30 31
);

/// FNV-1a, which gives the same bytes one number in every run.
pub fn hash(bytes: impl AsRef<[u8]>) -> u64 {
    bytes
        .as_ref()
        .iter()
        .fold(0xcbf2_9ce4_8422_2325, |hash, byte| {
            (hash ^ u64::from(*byte)).wrapping_mul(0x0100_0000_01b3)
        })
}

/// Take the branch of a transition. A world has far fewer than there are
/// branches, so two seldom share one.
pub fn mark(transition: &str) {
    let hash = hash(transition);
    let index = (hash ^ (hash >> 32)) as usize;
    EDGES[index / 32 % 32][index % 32]();
}
