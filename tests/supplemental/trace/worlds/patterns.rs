//! Patterns and regions, against every name over a small alphabet.

use crate::trace::Session;
use crate::trace::choices::Choices;
use crate::trace::codec::val;
use crate::trace::val::{con, text};
use authz::{Atom, Name, Pattern};
use std::sync::OnceLock;

/// Scopes and holes use the first two segments, so the last is always free.
const ALPHABET: [&str; 3] = ["a", "b", "z"];
const DEPTH: usize = 5;

fn universe() -> &'static [Name] {
    static NAMES: OnceLock<Vec<Name>> = OnceLock::new();
    NAMES.get_or_init(|| {
        let mut names = Vec::new();
        let mut level = vec![String::new()];
        for _ in 0..DEPTH {
            level = level
                .iter()
                .flat_map(|path| {
                    ALPHABET.map(|id| {
                        if path.is_empty() {
                            id.into()
                        } else {
                            format!("{path}/{id}")
                        }
                    })
                })
                .collect();
            names.extend(
                level
                    .iter()
                    .map(|path| Name::parse(path).expect("a valid name")),
            );
        }
        names
    })
}

fn matches(pattern: &Pattern, name: &Name) -> bool {
    let (atoms, segments) = (pattern.atoms(), name.segments());
    atoms.len() == segments.len()
        && atoms
            .iter()
            .zip(segments)
            .all(|(atom, segment)| match atom {
                Atom::Literal(literal) => literal == segment,
                Atom::Id(_) => true,
            })
}

/// Some name of the pattern that satisfies `holds`.
fn exists(pattern: &Pattern, holds: impl Fn(&Name) -> bool) -> bool {
    universe()
        .iter()
        .any(|name| matches(pattern, name) && holds(name))
}

fn covers(scope: &Name, name: &Name) -> bool {
    name.segments().starts_with(scope.segments())
}

fn name(choices: &mut Choices<'_>, least: usize) -> Name {
    let depth = least + choices.below(DEPTH - least);
    let path: Vec<_> = (0..depth).map(|_| choices.pick(&ALPHABET[..2])).collect();
    Name::parse(&path.join("/")).unwrap_or_else(|_| Name::root())
}

fn grammar(choices: &mut Choices<'_>) -> String {
    const PIECES: &[&str] = &[
        "a", "/", "{", "}", "{b}", "{c}", "{B}", "{b_1}", "-", ".", "*", "b", "9", "\u{e9}", " ",
        "{b=*}",
    ];
    match choices.below(12) {
        0..8 => {
            let depth = 1 + choices.below(DEPTH);
            let segments = (0..depth).map(|index| {
                if index % 2 == 1 {
                    format!("{{{}}}", ["p", "q", "r"][index / 2])
                } else {
                    choices.pick(&ALPHABET[..2]).into()
                }
            });
            segments.collect::<Vec<_>>().join("/")
        }
        8..11 => choices.list(6, |choices| choices.pick(PIECES)).concat(),
        _ => match choices.below(4) {
            0 => ["a/{b}"; 40].join("/"),
            1 => (0..127 + choices.below(3))
                .map(|index| format!("a/{{v{index}}}"))
                .collect::<Vec<_>>()
                .join("/"),
            2 => "a".repeat(65_535 + choices.below(3)),
            _ => format!("{}/{{b}}", "a".repeat(65_533 + choices.below(3))),
        },
    }
}

fn parse(session: &mut Session, source: &str) -> Option<Pattern> {
    let first = session.call("domain::Pattern::parse", [text(source)]);
    let second = session.call("domain::Pattern::FromStr::from_str", [text(source)]);
    assert_eq!(first, second);
    let pattern = Pattern::parse(source).ok()?;
    session.call("domain::Pattern::atoms", [val(&pattern)]);
    Some(pattern)
}

/// Where the byte limit leaves one byte for an ID, holes can use up them all.
fn exhaust(choices: &mut Choices<'_>, session: &mut Session) {
    let room = 1 + choices.below(2);
    let scope = "a".repeat(65_536 - 1 - room);
    let Ok(parent) = Name::parse(&scope) else {
        return;
    };
    let mut holes: Vec<_> = (0..128_u8)
        .filter_map(|byte| Name::parse(&format!("{scope}/{}", char::from(byte))).ok())
        .collect();
    let missing = choices.below(2);
    holes.truncate(holes.len() - missing);
    let pattern = val(Pattern::parse(&format!("{scope}/{{id}}")).expect("the shortest ID fits"));
    let region = con("Region", [val(&parent), val(&holes)]);
    let found = session.call("domain::Region::intersects", [region, pattern]);
    assert_eq!(
        found,
        val(room > 1 || missing > 0),
        "room {room}, missing {missing}"
    );
}

pub fn run(choices: &mut Choices<'_>, session: &mut Session) {
    let mut patterns: Vec<Pattern> = Vec::new();
    for _ in 0..8 {
        let source = grammar(choices);
        let Some(pattern) = parse(session, &source) else {
            continue;
        };
        let small = pattern.atoms().len() <= DEPTH && source.len() < 64;
        let scope = name(choices, 0);
        let deep = name(choices, 1);
        for (question, expected) in [
            ("reaches", exists(&pattern, |name| covers(&scope, name))),
            ("matches", matches(&pattern, &scope)),
        ] {
            let args = [val(&pattern), val(&scope)];
            let answer = session.call(&format!("domain::Pattern::{question}"), args);
            // Only a plain pattern has all its witnesses in the universe.
            if small && source.is_ascii() && plain(&pattern) {
                assert_eq!(answer, val(expected), "{source} {question} {scope:?}");
            }
        }
        for other in &patterns {
            let args = [val(&pattern), val(other)];
            let answer = session.call("domain::Pattern::overlaps", args);
            if plain(&pattern) && plain(other) {
                assert_eq!(answer, val(exists(&pattern, |name| matches(other, name))));
            }
        }
        let holes = choices.list(4, |choices| {
            let below = name(choices, 1);
            if choices.rarely(6) {
                below
            } else {
                let mut path = scope.segments().to_vec();
                path.extend(below.segments().iter().cloned());
                path.truncate(DEPTH);
                Name::parse(&path.join("/")).expect("a valid name")
            }
        });
        let strict = holes
            .iter()
            .all(|hole| covers(&scope, hole) && *hole != scope);
        let made = session.call("domain::Region::new", [val(&scope), val(&holes)]);
        assert_eq!(
            made.args("Ok").is_some(),
            strict,
            "holes {holes:?} of {scope:?}"
        );
        if let Some([region]) = made.args("Ok") {
            session.call("domain::Region::scope", [region.clone()]);
            session.call("domain::Region::holes", [region.clone()]);
            let open =
                |name: &Name| covers(&scope, name) && !holes.iter().any(|hole| covers(hole, name));
            let answer = session.call("domain::Region::covers", [region.clone(), val(&deep)]);
            assert_eq!(answer, val(open(&deep)));
            let answer = session.call(
                "domain::Region::intersects",
                [region.clone(), val(&pattern)],
            );
            if plain(&pattern) {
                assert_eq!(answer, val(exists(&pattern, open)), "{source} in {region}");
                session.saw(format!("intersects/{answer}"));
            }
        }
        if choices.rarely(256) {
            exhaust(choices, session);
        }
        patterns.push(pattern);
        if choices.is_empty() {
            return;
        }
    }
}

/// Whether the universe holds a witness for every question about a pattern.
fn plain(pattern: &Pattern) -> bool {
    pattern.atoms().len() <= DEPTH
        && pattern.atoms().iter().all(|atom| match atom {
            Atom::Literal(literal) => ALPHABET.contains(&literal.as_str()),
            Atom::Id(_) => true,
        })
}
