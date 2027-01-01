//! Tries other implementations of the example library by what they do.

use crate::{Failure, USAGE, split};
use authz_fuzz::behavior::campaign::Tried;
use authz_fuzz::behavior::case::{Api, Mix};
use authz_fuzz::behavior::outcome::{Difference, Outcome, Tally};
use authz_fuzz::process::Process;
use serde_json::Value;
use std::collections::BTreeSet;
use std::fs;
use std::path::Path;
use std::time::{Duration, Instant};

/// What to try, in this order.
enum Cases {
    Random { first: u64, end: Instant },
    Files(Vec<String>),
}

impl Cases {
    fn read(args: &[&str]) -> Result<Self, Failure> {
        let (mut first, mut seconds, mut files) = (1, 60, Vec::new());
        let mut args = args.iter();
        while let Some(arg) = args.next() {
            match *arg {
                "--seed" => first = args.next().ok_or(USAGE)?.parse()?,
                "--seconds" => seconds = args.next().ok_or(USAGE)?.parse()?,
                file => files.push(file.to_string()),
            }
        }
        Ok(if files.is_empty() {
            let end = Instant::now() + Duration::from_secs(seconds);
            Self::Random { first, end }
        } else {
            Self::Files(files)
        })
    }

    /// The next case and its name.
    fn next(&mut self, api: &Api, tried: &Tried<'_>) -> Result<Option<(String, Value)>, Failure> {
        match self {
            Self::Files(files) if files.is_empty() => Ok(None),
            Self::Files(files) => {
                let file = files.remove(0);
                let case = serde_json::from_slice(&fs::read(&file)?)?;
                let name = Path::new(&file).file_stem().ok_or(USAGE)?;
                Ok(Some((name.to_string_lossy().into(), case)))
            }
            Self::Random { first, end } => {
                while Instant::now() < *end {
                    let seed = *first;
                    *first += 1;
                    if let Some(case) = tried.random(api, seed) {
                        return Ok(Some((format!("seed {seed}"), case)));
                    }
                }
                Ok(None)
            }
        }
    }
}

fn report(name: &str, outcome: &Outcome, found: &Difference) {
    let says = match outcome {
        Outcome::InsufficientEvidence(_) => "shows nothing",
        _ => "differs",
    };
    println!(
        "{name} {says} ({:?}), step {}: {}\n   wanted {}\n   got    {}",
        found.boundary, found.step, found.about, found.wanted, found.got
    );
}

/// Try a server, a client or both on random cases, or on those in files. For
/// each kind of request that goes wrong, write a small case in which it does.
pub fn behave(
    who: &str,
    descriptors: &Path,
    directory: &Path,
    args: &[&str],
) -> Result<bool, Failure> {
    let (args, command) = split(args)?;
    let api = Api::read(fs::read(descriptors)?);
    let (mut one, mut other);
    let mut tried = if who == "both" {
        let at = command.iter().position(|arg| arg == "--").ok_or(USAGE)?;
        one = Process::start(&command[..at])?;
        other = Process::start(&command[at + 1..])?;
        Tried::Both(&mut one, &mut other)
    } else {
        one = Process::start(&command)?;
        match who {
            "server" => Tried::Server(&mut one, Mix { http: true }),
            "client" => Tried::Client(&mut one),
            _ => return Err(USAGE.into()),
        }
    };
    let peer = tried.meet()?;
    let (mut tally, mut count, mut wrong) = (Tally::new(), 0_usize, 0_usize);
    let mut kinds = BTreeSet::new();
    let mut cases = Cases::read(args)?;
    while let Some((name, case)) = cases.next(&api, &tried)? {
        count += 1;
        let outcome = tried.run(&api, &case, &mut tally)?;
        let Some(found) = outcome.found() else {
            continue;
        };
        wrong += 1;
        if !kinds.insert(found.kind.clone()) {
            continue;
        }
        report(&name, &outcome, found);
        match tried.shrink(&api, case, &found.kind)? {
            Some((small, outcome)) => {
                fs::create_dir_all(directory)?;
                let file = directory.join(format!("{who}-{}.json", name.replace(' ', "-")));
                fs::write(&file, format!("{small}\n"))?;
                let found = outcome.found().ok_or("the small case passes now")?;
                report(&file.display().to_string(), &outcome, found);
            }
            None => println!("{name}: the same case does not show it again"),
        }
    }
    for (kind, count) in tally {
        println!("{count:8} {kind}");
    }
    println!("{peer}: {count} cases, {wrong} findings");
    Ok(wrong == 0)
}
