//! Replicas of a revision authority that advance, lag and fail over, and
//! clients that remember the tokens they saw.

use super::{TIMES, time};
use crate::trace::Session;
use crate::trace::choices::Choices;
use crate::trace::codec::val;
use crate::trace::val::{Val, con, text};
use authz::freshness::{ReplicaState, Revision};

const LAST: u64 = (1 << 53) - 1;
const AUTHORITIES: &[&str] = &[
    "a", "b", "", "a:b", "a b", "\u{a0}", "\u{2003}", "\u{feff}", "\u{e9}",
];

struct Replica {
    slot: usize,
    /// What it serves, unless it is one current source.
    at: Option<(Revision, ReplicaState)>,
    token: String,
}

fn number(choices: &mut Choices<'_>, near: u64) -> u64 {
    if choices.rarely(16) {
        choices.pick(&[0, 1, LAST - 1, LAST, LAST + 1, u64::MAX])
    } else {
        near + choices.below(3) as u64
    }
}

/// A token as text, usually well formed.
fn token(choices: &mut Choices<'_>, seen: &[String]) -> String {
    if !seen.is_empty() && !choices.rarely(3) {
        return choices.pick(seen);
    }
    if choices.rarely(4) {
        return choices
            .pick(&[
                "",
                "v1",
                "v1:a:1",
                "v1:a:01:0",
                "v1:a:1:0:0",
                "v2:a:1:0",
                "v1::1:0",
                "v1:a:0:0",
                "v1:a:1:9007199254740991",
                "v1:a:1:9007199254740992",
                "v1:a:1:99999999999999999",
                "v1:a:1:+1",
                "v1:\u{2028}:1:0",
                "v1:\u{1680}:1:0",
                "v1:\u{202f}:1:0",
                "v1:\u{205f}:1:0",
                "v1:\u{3000}:1:0",
                "v1:\u{2030}:1:0",
                "v1:\u{2060}:1:0",
                "v1:\u{3001}:1:0",
                "v1:\u{1681}:1:0",
                "v1:\u{fefe}:1:0",
            ])
            .into();
    }
    format!(
        "v1:{}:{}:{}",
        choices.pick(&["a", "b"]),
        number(choices, 1),
        number(choices, 0)
    )
}

fn add(
    choices: &mut Choices<'_>,
    session: &mut Session,
    clock: &mut (u64, u64),
) -> Option<Replica> {
    if choices.rarely(5) {
        let token = choices.pick(&["v1:a:1:0", "opaque", ""]);
        let made = session.call("freshness::Source::current", [text(token)]);
        assert_eq!(made.args("Ok").is_some(), !token.is_empty());
        if let Some(slot) = made.slot() {
            let named = session.call("freshness::Source::revision", [Val::Slot(slot)]);
            assert_eq!(named, con("none", []), "no revision was named");
        }
        return Some(Replica {
            slot: made.slot()?,
            at: None,
            token: token.into(),
        });
    }
    match choices.below(4) {
        0 => *clock = (clock.0 + 1, 0),
        1 | 2 => clock.1 += 1,
        _ => {}
    }
    let authority = if choices.rarely(12) {
        choices.pick(AUTHORITIES)
    } else {
        choices.pick(&["a", "a", "b"])
    };
    let (epoch, counter) = if choices.rarely(12) {
        (number(choices, 1), number(choices, 0))
    } else {
        (
            clock.0.saturating_sub(u64::from(choices.rarely(5))),
            clock.1.saturating_sub(choices.below(2) as u64),
        )
    };
    let args = [text(authority), val(epoch), val(counter)];
    let made = session.call("freshness::Revision::new", args);
    let revision = Revision::new(authority, epoch, counter).ok()?;
    let [made] = made.args("Ok")? else {
        return None;
    };
    for read in ["authority", "epoch", "counter"] {
        session.call(&format!("freshness::Revision::{read}"), [made.clone()]);
    }
    let token = session.call("freshness::Revision::to_token", [made.clone()]);
    let parsed = session.call("freshness::Revision::FromStr::from_str", [token.clone()]);
    assert_eq!(
        parsed.args("Ok"),
        Some(&[made.clone()][..]),
        "a token reads back as another revision"
    );
    let current = if choices.rarely(12) {
        number(choices, 0)
    } else {
        clock.0
    };
    let state = choices.pick(&[
        ReplicaState::Active,
        ReplicaState::Active,
        ReplicaState::FloorUnplaceable,
        ReplicaState::Retired,
    ]);
    let args = [made.clone(), val(current), val(state)];
    let source = session.call("freshness::Source::replica", args);
    assert_eq!(
        source.args("Ok").is_some(),
        (epoch..=LAST).contains(&current)
    );
    if let Some(slot) = source.slot() {
        let named = session.call("freshness::Source::revision", [Val::Slot(slot)]);
        assert_eq!(named, con("some", [made.clone()]), "it is another revision");
    }
    let state = if current > epoch {
        ReplicaState::Retired
    } else {
        state
    };
    let Val::Bytes(token) = token else {
        return None;
    };
    Some(Replica {
        slot: source.slot()?,
        at: Some((revision, state)),
        token: String::from_utf8(token).ok()?,
    })
}

/// What a fence must answer, from the revisions alone.
fn fenced(replica: &Replica, floor: Option<&str>) -> Result<(), &'static str> {
    let Some((revision, state)) = &replica.at else {
        return Ok(());
    };
    let floor = floor.filter(|floor| !floor.is_empty());
    let ahead = match floor.map(str::parse::<Revision>) {
        None => false,
        Some(Err(_)) => return Err("InvalidFloor"),
        Some(Ok(floor)) if floor.authority() != revision.authority() => false,
        Some(Ok(floor)) => {
            let position = (floor.epoch(), floor.counter());
            position > (revision.epoch(), revision.counter())
                || (floor.epoch() == revision.epoch() && *state == ReplicaState::FloorUnplaceable)
        }
    };
    if ahead || *state == ReplicaState::Retired {
        return Err("Unavailable");
    }
    Ok(())
}

fn clocks(choices: &mut Choices<'_>, session: &mut Session) {
    let (seconds, nanos) = if choices.rarely(3) {
        let edge = choices.pick(&[-62_135_596_800_i64, 253_402_300_799, 0, i64::MIN, i64::MAX]);
        (
            edge.saturating_add(choices.below(3) as i64 - 1),
            choices.pick(&[0, 999_999_999, 1_000_000_000, u32::MAX]),
        )
    } else {
        choices.pick(TIMES)
    };
    session.call("freshness::Timestamp::new", [val(seconds), val(nanos)]);
    let (one, two) = (time(choices), time(choices));
    for read in ["seconds", "nanos", "as_millis"] {
        session.call(&format!("freshness::Timestamp::{read}"), [val(one)]);
    }
    let order = |time: authz::freshness::Timestamp| (time.seconds(), time.nanos());
    let earlier = session.call("freshness::Timestamp::earlier", [val(one), val(two)]);
    assert_eq!(
        earlier,
        val(if order(one) < order(two) { one } else { two })
    );
    let expired = session.call("freshness::Timestamp::is_expired_at", [val(one), val(two)]);
    assert_eq!(expired, val(order(one) <= order(two)));
}

pub fn run(choices: &mut Choices<'_>, session: &mut Session) {
    let mut clock = (1, 0);
    let mut replicas: Vec<Replica> = Vec::new();
    let mut seen: Vec<String> = Vec::new();
    for _ in 0..24 {
        if replicas.is_empty() || choices.rarely(3) {
            replicas.extend(add(choices, session, &mut clock));
        }
        clocks(choices, session);
        if let Some(replica) = replicas.get(choices.below(replicas.len().max(1))) {
            let floor = if choices.rarely(4) {
                None
            } else {
                Some(token(choices, &seen))
            };
            let floor_value = match &floor {
                Some(floor) => con("some", [text(floor)]),
                None => con("none", []),
            };
            let answer = session.call(
                "freshness::Source::fence",
                [Val::Slot(replica.slot), floor_value.clone()],
            );
            let expected = match fenced(replica, floor.as_deref()) {
                Ok(()) => con("Ok", [text(&replica.token)]),
                Err(error) => con("Err", [con(error, [])]),
            };
            assert_eq!(answer, expected, "floor {floor:?}");
            session.saw(format!("fence/{}", answer.outcome()));
            let sent = if choices.rarely(3) {
                token(choices, &seen)
            } else {
                replica.token.clone()
            };
            let accepted = session.call(
                "freshness::Source::accepts",
                [Val::Slot(replica.slot), floor_value, text(&sent)],
            );
            assert_eq!(
                accepted,
                val(answer.args("Ok").is_some() && sent == replica.token)
            );
            if accepted == val(true) {
                let made = session.call("freshness::SnapshotToken::new", [text(&sent)]);
                if let Some([token]) = made.args("Ok") {
                    session.call("freshness::SnapshotToken::as_str", [token.clone()]);
                    let known = Val::List(seen.iter().map(|token| text(token)).collect());
                    let new = session.call(
                        "freshness::SnapshotToken::is_new_to",
                        [token.clone(), known],
                    );
                    assert_eq!(new, val(!seen.contains(&sent)));
                }
                if !seen.contains(&sent) {
                    seen.push(sent);
                }
            }
        }
        if choices.rarely(3) {
            let source = token(choices, &seen);
            session.call("freshness::Revision::FromStr::from_str", [text(&source)]);
        }
        if choices.is_empty() {
            return;
        }
    }
}
