//! Resource names: the grammar, and the order that `covers` gives them.

use crate::trace::Session;
use crate::trace::choices::Choices;
use crate::trace::val::{Val, text};

const PIECES: &[&str] = &[
    "a", "/", "b", "..", ".", "-", "*", "{", "}", "~", "%", " ", "\u{e9}", "\0", "aaaaaaaa", "A9_",
];

fn path(choices: &mut Choices<'_>) -> Vec<u8> {
    match choices.below(4) {
        0 => ["a", "a/b", "a/b/c", "ab", "a/bc"][choices.below(5)].into(),
        1 => choices
            .list(8, |choices| choices.pick(PIECES))
            .concat()
            .into_bytes(),
        2 => choices.bytes(24).to_vec(),
        // Both sides of each limit.
        _ => match choices.below(6) {
            0 => ["a"; 256].join("/").into(),
            1 => ["a"; 257].join("/").into(),
            2 => "/".repeat(300).into(),
            3 => vec![b'a'; 63 + choices.below(3)],
            4 => vec![b'a'; 255 + choices.below(3)],
            _ => vec![b'a'; 512],
        },
    }
}

pub fn run(choices: &mut Choices<'_>, session: &mut Session) {
    let mut names = vec![session.call("name::Name::root", [])];
    for _ in 0..12 {
        let bytes = path(choices);
        let parsed = session.call("name::Name::from_bytes", [Val::Bytes(bytes.clone())]);
        if let Ok(path) = std::str::from_utf8(&bytes) {
            session.call("name::Name::parse", [text(path)]);
            session.call("name::Name::FromStr::from_str", [text(path)]);
        }
        if let Some([name]) = parsed.args("Ok") {
            for read in ["is_root", "as_str", "segments", "into_string"] {
                session.call(&format!("name::Name::{read}"), [name.clone()]);
            }
            for other in &names {
                session.call("name::Name::covers", [name.clone(), other.clone()]);
                session.call("name::Name::covers", [other.clone(), name.clone()]);
            }
            names.push(name.clone());
        }
        if choices.is_empty() {
            return;
        }
    }
}
