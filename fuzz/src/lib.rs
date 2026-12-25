//! Fuzzing for the `authz` crate. The worlds, the text form of a trace and
//! the call table are the ones that `cargo test` runs.
//!
//! An engine explores the crate alone. What it keeps is then compared with
//! other implementations, each in a process of its own ([`peer`]), so no
//! code but the crate's guides a campaign or counts towards coverage.

#[path = "../../tests/supplemental/trace/mod.rs"]
pub mod trace;

pub mod edges;
pub mod peer;
pub mod roster;
pub mod shrink;

use trace::worlds::{WORLDS, World, explore};

#[cfg(feature = "libfuzzer")]
pub use libfuzzer_sys;

pub fn world_named(name: &str) -> Option<World> {
    WORLDS
        .iter()
        .find(|(known, _)| *known == name)
        .map(|(_, world)| *world)
}

/// Run one input in a world. A panic is a finding.
pub fn run(world: &str, input: &[u8]) {
    let world = world_named(world).expect("a target is named after its world");
    for transition in explore(world, input).seen {
        edges::mark(&transition);
    }
}

/// The entry point of a target, for whichever engine is enabled.
#[macro_export]
macro_rules! target {
    ($world:literal) => {
        #[cfg(feature = "libfuzzer")]
        $crate::libfuzzer_sys::fuzz_target!(|input: &[u8]| $crate::run($world, input));

        #[cfg(not(feature = "libfuzzer"))]
        fn main() {
            for path in ::std::env::args_os().skip(1) {
                let input = ::std::fs::read(&path).expect("the input file is readable");
                $crate::run($world, &input);
            }
        }
    };
}
