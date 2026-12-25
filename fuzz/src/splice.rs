//! Changes that keep the steps of a trace whole, which changes to single
//! bytes seldom do.

use crate::trace::Session;
use crate::trace::choices::{Choices, seeded};
use crate::trace::worlds::World;

/// One mutation in this many works on steps. Each has to run the trace first.
const RARITY: u32 = 32;

/// Change an input in its buffer, by `bytes` or by a change of its steps.
pub fn mutate(
    world: &str,
    data: &mut [u8],
    size: usize,
    most: usize,
    seed: u32,
    bytes: fn(&mut [u8], usize, usize) -> usize,
) -> usize {
    if !seed.is_multiple_of(RARITY) {
        return bytes(data, size, most);
    }
    let made = rearrange(named(world), &data[..size], seed / RARITY);
    put(&made, &mut data[..most])
}

/// Write an input with steps of another to `out`. Zero bytes ask the engine
/// for a different change.
pub fn cross(world: &str, input: &[u8], other: &[u8], out: &mut [u8], seed: u32) -> usize {
    if !seed.is_multiple_of(RARITY) {
        return 0;
    }
    put(&graft(named(world), input, other, seed / RARITY), out)
}

fn named(world: &str) -> World {
    crate::world_named(world).expect("a target is named after its world")
}

fn put(made: &[u8], out: &mut [u8]) -> usize {
    let size = made.len().min(out.len());
    out[..size].copy_from_slice(&made[..size]);
    size
}

/// Drop, repeat or move some steps.
fn rearrange(world: World, input: &[u8], seed: u32) -> Vec<u8> {
    let mut made = input.to_vec();
    let steps = steps(world, input);
    if steps.len() < 2 {
        return made;
    }
    let fresh = seeded(seed.into(), 16);
    let choices = &mut Choices::new(&fresh);
    let (start, end) = some_of(choices, &steps);
    let kept = choices.below(3);
    if kept != 1 {
        made.drain(start..end);
    }
    if kept != 0 {
        let at = choices.pick(&steps);
        let at = match kept {
            2 if at >= end => at - (end - start),
            2 => at.min(start),
            _ => at,
        };
        made.splice(at..at, input[start..end].iter().copied());
    }
    made
}

/// Insert some steps of another input between two steps.
fn graft(world: World, input: &[u8], other: &[u8], seed: u32) -> Vec<u8> {
    let mut made = input.to_vec();
    let (own, theirs) = (steps(world, input), steps(world, other));
    if own.is_empty() || theirs.len() < 2 {
        return made;
    }
    let fresh = seeded(seed.into(), 16);
    let choices = &mut Choices::new(&fresh);
    let (start, end) = some_of(choices, &theirs);
    let at = choices.pick(&own);
    made.splice(at..at, other[start..end].iter().copied());
    made
}

/// Where the steps of an input meet, up to the end of the last one.
fn steps(world: World, input: &[u8]) -> Vec<usize> {
    let mut choices = Choices::new(input);
    world(&mut choices, &mut Session::default());
    let mut steps = choices.steps(input);
    steps.dedup();
    steps
}

/// The start and end of a run of steps, mostly a short one.
fn some_of(choices: &mut Choices<'_>, steps: &[usize]) -> (usize, usize) {
    let from = choices.below(steps.len() - 1);
    let rest = steps.len() - 1 - from;
    let most = if choices.below(4) == 0 {
        rest
    } else {
        rest.min(3)
    };
    (steps[from], steps[from + 1 + choices.below(most)])
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Each step takes two bytes, a mark and a digit.
    fn pairs(choices: &mut Choices<'_>, _: &mut Session) {
        choices.byte();
        while !choices.is_empty() {
            choices.byte();
            choices.byte();
        }
    }

    fn whole(input: &[u8]) -> bool {
        input[0] == b'<'
            && input[1..]
                .chunks(2)
                .all(|step| step[0] == b'-' && step.len() == 2)
    }

    #[test]
    fn changes_keep_each_step_whole() {
        let (input, other) = (b"<-1-2-3-4-5", b"<-6-7-8");
        let mut lengths = std::collections::BTreeSet::new();
        for seed in 0..500 {
            for made in [
                rearrange(pairs, input, seed),
                graft(pairs, input, other, seed),
            ] {
                assert!(whole(&made), "{}", made.escape_ascii());
                lengths.insert(made.len());
            }
        }
        assert!(lengths.len() > 5, "{lengths:?}");
    }

    #[test]
    fn an_input_without_steps_is_left_alone() {
        assert_eq!(rearrange(pairs, b"<", 3), b"<");
        assert_eq!(graft(pairs, b"<", b"<", 3), b"<");
    }
}
