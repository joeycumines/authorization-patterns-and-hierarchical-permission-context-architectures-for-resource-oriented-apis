//! SHA-256 (FIPS 180-4) for entity tags.
//!
//! Words are kept in `u64`, below 2^32. A sum of them then cannot overflow and
//! is reduced once at the end, and a word times [`TWICE`] is the word twice
//! over, whose low half a shift to the right rotates.

use alloc::string::String;
use alloc::vec::Vec;

const WORD: u64 = 0x1_0000_0000;
const TWICE: u64 = 0x1_0000_0001;

const ROUND: [u64; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

#[derive(Clone, Copy)]
struct State {
    a: u64,
    b: u64,
    c: u64,
    d: u64,
    e: u64,
    f: u64,
    g: u64,
    h: u64,
}

const START: State = State {
    a: 0x6a09e667,
    b: 0xbb67ae85,
    c: 0x3c6ef372,
    d: 0xa54ff53a,
    e: 0x510e527f,
    f: 0x9b05688c,
    g: 0x1f83d9ab,
    h: 0x5be0cd19,
};

fn word(bytes: &[u8], at: usize) -> u64 {
    bytes[at] as u64 * 0x100_0000
        + bytes[at + 1] as u64 * 0x1_0000
        + bytes[at + 2] as u64 * 0x100
        + bytes[at + 3] as u64
}

// The four mixing functions are right modulo 2^32 only. Each is below 2^62.

fn small0(w: u64) -> u64 {
    let x = w * TWICE;
    (x / 0x80) ^ (x / 0x4_0000) ^ (w / 8)
}

fn small1(w: u64) -> u64 {
    let x = w * TWICE;
    (x / 0x2_0000) ^ (x / 0x8_0000) ^ (w / 0x400)
}

fn big0(a: u64) -> u64 {
    let x = a * TWICE;
    (x / 4) ^ (x / 0x2000) ^ (x / 0x40_0000)
}

fn big1(e: u64) -> u64 {
    let x = e * TWICE;
    (x / 0x40) ^ (x / 0x800) ^ (x / 0x200_0000)
}

fn schedule(bytes: &[u8], at: usize) -> Vec<u64> {
    let mut words = Vec::new();
    let mut from = at;
    let mut i = 0;
    while i < 64 {
        if i < 16 {
            words.push(word(bytes, from));
            from += 4;
        } else {
            let next = words[i - 16] + small0(words[i - 15]) + words[i - 7] + small1(words[i - 2]);
            words.push(next % WORD);
        }
        i += 1;
    }
    words
}

fn round(state: State, constant: u64, word: u64) -> State {
    let State {
        a,
        b,
        c,
        d,
        e,
        f,
        g,
        h,
    } = state;
    let t = h + big1(e) + (g ^ (e & (f ^ g))) + constant + word;
    State {
        a: (t + big0(a) + ((a & b) ^ (c & (a ^ b)))) % WORD,
        b: a,
        c: b,
        d: c,
        e: (d + t) % WORD,
        f: e,
        g: f,
        h: g,
    }
}

/// Mix the 64 bytes from `at` on into the state.
fn compress(state: State, bytes: &[u8], at: usize) -> State {
    let words = schedule(bytes, at);
    let constants: &[u64] = &ROUND;
    let mut next = state;
    let mut i = 0;
    while i < 64 {
        next = round(next, constants[i], words[i]);
        i += 1;
    }
    State {
        a: (state.a + next.a) % WORD,
        b: (state.b + next.b) % WORD,
        c: (state.c + next.c) % WORD,
        d: (state.d + next.d) % WORD,
        e: (state.e + next.e) % WORD,
        f: (state.f + next.f) % WORD,
        g: (state.g + next.g) % WORD,
        h: (state.h + next.h) % WORD,
    }
}

/// The bytes from `at` on with their padding: a one bit, zeros, and the length
/// of the whole message in bits.
fn padded(bytes: &[u8], at: usize) -> Vec<u8> {
    let mut last = Vec::new();
    let mut i = at;
    while i < bytes.len() {
        last.push(bytes[i]);
        i += 1;
    }
    last.push(0x80);
    let mut length = last.len();
    while length % 64 != 56 {
        last.push(0);
        length += 1;
    }
    push_digits(&mut last, bytes.len() as u64 * 8, 8, 256);
    last
}

/// Append `value` in `count` digits, most significant first.
fn push_digits(out: &mut Vec<u8>, value: u64, count: usize, base: u64) {
    let mut scale = 1;
    let mut i = 1;
    while i < count {
        scale *= base;
        i += 1;
    }
    let mut left = count;
    while left > 0 {
        out.push((value / scale % base) as u8);
        if left > 1 {
            scale /= base;
        }
        left -= 1;
    }
}

fn push_hex(out: &mut Vec<u8>, word: u64) {
    let mut digits = Vec::new();
    push_digits(&mut digits, word, 8, 16);
    for &digit in digits.iter() {
        out.push(if digit < 10 {
            b'0' + digit
        } else {
            b'a' + (digit - 10)
        });
    }
}

/// The SHA-256 of `bytes` as 64 hexadecimal digits in double quotes.
pub(super) fn quoted(bytes: &[u8]) -> String {
    let mut state = START;
    let mut at = 0;
    while bytes.len() - at >= 64 {
        state = compress(state, bytes, at);
        at += 64;
    }
    let last = padded(bytes, at);
    state = compress(state, &last, 0);
    if last.len() > 64 {
        state = compress(state, &last, 64);
    }
    let mut out = Vec::new();
    out.push(b'"');
    push_hex(&mut out, state.a);
    push_hex(&mut out, state.b);
    push_hex(&mut out, state.c);
    push_hex(&mut out, state.d);
    push_hex(&mut out, state.e);
    push_hex(&mut out, state.f);
    push_hex(&mut out, state.g);
    push_hex(&mut out, state.h);
    out.push(b'"');
    match String::from_utf8(out) {
        Ok(text) => text,
        Err(_) => String::new(),
    }
}

#[cfg(test)]
mod tests {
    use super::quoted;
    use std::format;

    fn check(bytes: &[u8], digest: &str) {
        assert_eq!(quoted(bytes), format!("\"{digest}\""));
    }

    /// The examples that NIST publishes for FIPS 180-4.
    #[test]
    fn published_examples() {
        check(
            b"",
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
        );
        check(
            b"abc",
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
        );
        check(
            b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq",
            "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1",
        );
        check(
            &[b'a'; 1_000_000],
            "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0",
        );
    }

    /// The padding takes a second block from 56 bytes past a multiple of 64.
    #[test]
    fn lengths_around_a_block() {
        check(
            &[0xa5; 55],
            "26ee0116778740a66fe2ba10ea063748b27306acc99188ec812746d4e8d70083",
        );
        check(
            &[0xa5; 56],
            "4cf71e2b0aa0fcc0c271f68353026a77b8e50153632a8e4a73833cd64080e92e",
        );
        check(
            &[0xa5; 63],
            "a1942663a5b8b93dffc9c4ff5f62c71a1c021d1fcc1e470dd46172abace1bca5",
        );
        check(
            &[0xa5; 64],
            "bb626e5577021df95ea17eb6339e75904855b80087e40660931c4a89b302f74a",
        );
        check(
            &[0xa5; 119],
            "d4f197a1127980fe239c189bab09428d00de243c790ea7cad66f03928d992c89",
        );
        check(
            &[0xa5; 120],
            "2065fa2ca0929999a6887714ef1af9d994cd93ab5ea165d4b426d7dc34f1e226",
        );
        check(
            &[0xa5; 128],
            "39557315215be0f6922cec45d29336c8f72198032cababdc5ec0672d45e894ad",
        );
    }
}
