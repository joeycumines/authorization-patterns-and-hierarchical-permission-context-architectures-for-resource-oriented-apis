//! Every world on reproducible inputs, and every trace again from its text.

use crate::trace::Session;
use crate::trace::choices::seeded;
use crate::trace::transitions;
use crate::trace::worlds::{WORLDS, explore};
use std::fs;
use std::path::Path;

/// Run a trace from its text. Each call has its value on the next line.
fn replay(name: &str, text: &str) {
    let mut session = Session::default();
    let mut lines = text.lines();
    while let Some(call) = lines.next() {
        let value = session
            .replay(call)
            .unwrap_or_else(|error| panic!("{name}: {call}\n{error}"));
        assert_eq!(
            Some(format!("= {value}").as_str()),
            lines.next(),
            "{name}: {call}"
        );
    }
}

#[test]
fn worlds_replay_from_their_text() {
    for (name, world) in WORLDS {
        for seed in 0..64 {
            let made = explore(*world, &seeded(seed, 12 * seed as usize));
            replay(&format!("{name} seed {seed}"), &made.to_text());
            for transition in &made.seen {
                let is_declared = transitions::of(name).allows(transition);
                assert!(is_declared, "{name} seed {seed} made {transition}");
            }
        }
    }
}

/// The crate still does what it did when it and its translation agreed.
#[test]
fn stored_traces_give_the_same_values() {
    let directory = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/supplemental/traces");
    for (world, _) in WORLDS {
        let entries = fs::read_dir(directory.join(world)).expect("each world has stored traces");
        for entry in entries {
            let path = entry.expect("a readable directory").path();
            let text = fs::read_to_string(&path).expect("a trace is text");
            replay(&path.display().to_string(), &text);
        }
    }
}
