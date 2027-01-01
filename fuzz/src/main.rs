//! Work outside a fuzzing engine.

mod behave;

use authz_fuzz::edges::hash;
use authz_fuzz::peer::{Agreement, Mismatch, Peer};
use authz_fuzz::roster::{Used, public};
use authz_fuzz::trace::Session;
use authz_fuzz::trace::choices::{Choices, seeded};
use authz_fuzz::trace::transitions;
use authz_fuzz::trace::val::Val;
use authz_fuzz::trace::worlds::limits::LIMITS;
use authz_fuzz::trace::worlds::{WORLDS, World, explore};
use authz_fuzz::{reach, shrink, world_named};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::{Duration, Instant};
use std::{env, error, fs, io, panic, thread};

const USAGE: &str = "\
usage: authz-fuzz worlds
       authz-fuzz trace <world> <input>
       authz-fuzz run <world> [--random <count>] [<input file or directory>]...
       authz-fuzz shrink <world> <input> <output> [-- <peer command>...]
       authz-fuzz promote <world> <directory> [<input file or directory>]... -- <peer command>...
       authz-fuzz seed <world> <directory> <count> <jobs>
       authz-fuzz keep <directory> [<input file or directory>]...
       authz-fuzz states <world> [--random <count>] [<input file or directory>]...
       authz-fuzz roster <rustdoc json> [--random <count>] [<corpus directory>] -- <peer command>...
       authz-fuzz traces <directory> <most bytes> -- <peer command>...
       authz-fuzz limits -- <peer command>...
       authz-fuzz compare <world> [--random <count>] [<input file or directory>]... -- <peer command>...
       authz-fuzz behave server|client <descriptors> <directory> [--seed <first>] [--seconds <count>] [<case file>]... -- <peer command>...
       authz-fuzz behave both <descriptors> <directory> [--seed <first>] [--seconds <count>] [<case file>]... -- <server command>... -- <client command>...";

type Failure = Box<dyn error::Error>;

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    let args: Vec<&str> = args.iter().map(String::as_str).collect();
    let done = match args.as_slice() {
        ["worlds"] => {
            WORLDS.iter().for_each(|(name, _)| println!("{name}"));
            Ok(true)
        }
        ["trace", world, input] => trace(world, Path::new(input)),
        ["run", world, rest @ ..] => run(world, rest),
        ["shrink", world, input, output, rest @ ..] => {
            shrink_input(world, Path::new(input), Path::new(output), rest)
        }
        ["promote", world, directory, rest @ ..] => promote(world, Path::new(directory), rest),
        ["seed", world, directory, count, jobs] => seed(world, Path::new(directory), count, jobs),
        ["keep", directory, rest @ ..] => keep_new(Path::new(directory), rest),
        ["states", world, rest @ ..] => states(world, rest),
        ["roster", api, rest @ ..] => roster(Path::new(api), rest),
        ["traces", directory, most, rest @ ..] => traces(Path::new(directory), most, rest),
        ["limits", rest @ ..] => limits(rest),
        ["compare", world, rest @ ..] => compare(world, rest),
        ["behave", who, descriptors, directory, rest @ ..] => {
            behave::behave(who, Path::new(descriptors), Path::new(directory), rest)
        }
        _ => Err(USAGE.into()),
    };
    match done {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(error) => {
            eprintln!("{error}");
            ExitCode::from(2)
        }
    }
}

fn trace(name: &str, input: &Path) -> Result<bool, Failure> {
    let world = world_named(name).ok_or(format!("unknown world {name}"))?;
    // A failing input panics, so its steps cannot wait for the end.
    let mut session = Session::default();
    session.prints = true;
    world(&mut Choices::new(&read(input)?), &mut session);
    Ok(true)
}

/// Run inputs on the crate alone, for what that shows by itself.
fn run(name: &str, args: &[&str]) -> Result<bool, Failure> {
    let world = world_named(name).ok_or(format!("unknown world {name}"))?;
    for input in Inputs::read(args)?.each() {
        explore_named(world, &input?);
    }
    Ok(true)
}

/// Write a smaller input that fails for the same reason: a panic here, or a
/// difference on the peer.
fn shrink_input(name: &str, input: &Path, output: &Path, args: &[&str]) -> Result<bool, Failure> {
    let world = world_named(name).ok_or(format!("unknown world {name}"))?;
    let command = match args {
        [] => None,
        _ => Some(split(args)?.1),
    };
    // Each attempt can panic, which is no news.
    panic::set_hook(Box::new(|_| {}));
    let mut peer = command
        .as_ref()
        .map(|command| Peer::start(command))
        .transpose()?;
    let mut fails = |input: &[u8]| {
        let Ok(session) = panic::catch_unwind(|| explore(world, input)) else {
            return command.is_none();
        };
        let (Some(command), Some(running)) = (&command, &mut peer) else {
            return false;
        };
        let differs = running.compare(&session).is_err();
        if differs {
            *running = Peer::start(command).expect("the peer started before");
        }
        differs
    };
    let input = read(input)?;
    if !fails(&input) {
        return Err("the input does not fail".into());
    }
    let small = shrink::shrink(input, fails);
    println!("{} bytes in {}", small.len(), output.display());
    fs::write(output, small)?;
    Ok(true)
}

/// An input and its trace.
struct Made {
    input: Vec<u8>,
    session: Session,
    text: String,
    shows: BTreeSet<Shown>,
}

/// A longer trace is not stored for the code that it runs.
const LONG: usize = 1 << 14;

/// What the traces of a world are chosen for.
struct Wanted {
    world: World,
    /// The transitions that the world has to make.
    transitions: BTreeSet<String>,
    /// The code that the stored traces of the other worlds run.
    elsewhere: BTreeSet<u32>,
}

impl Wanted {
    /// The parent of a world's directory holds one for each world.
    fn new(name: &str, world: World, directory: &Path) -> Result<Self, Failure> {
        let mut paths = Vec::new();
        for (other, _) in WORLDS.iter().filter(|(other, _)| *other != name) {
            let other = directory.with_file_name(other);
            if other.is_dir() {
                files(&other, &mut paths)?;
            }
        }
        let mut elsewhere = BTreeSet::new();
        for (_, world) in WORLDS {
            for seed in 0..64 {
                let input = seeded(seed, 12 * seed as usize);
                elsewhere.extend(reach::during(|| explore(*world, &input)).1);
            }
        }
        for path in paths {
            let text = fs::read_to_string(path)?;
            elsewhere.extend(reach::during(|| Session::from_text(&text)).1);
        }
        Ok(Self {
            world,
            transitions: transitions::of(name).expected(),
            elsewhere,
        })
    }

    fn make(&self, input: Vec<u8>) -> Made {
        let (session, reached) = reach::during(|| explore(self.world, &input));
        let text = session.to_text();
        let results = shows(&session, &self.transitions).into_iter();
        let code = reached
            .into_iter()
            .filter(|one| text.len() < LONG && !self.elsewhere.contains(one));
        Made {
            input,
            session,
            shows: results
                .map(Shown::Result)
                .chain(code.map(Shown::Code))
                .collect(),
            text,
        }
    }
}

/// One thing that a trace can be stored for.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Shown {
    /// A transition, or what a function came to.
    Result(String),
    /// A part of the crate that ran.
    Code(u32),
}

/// The constructors of a value down to some depth, without what they hold.
/// Items of a list count once each, so that its length does not matter.
fn shape(value: &Val, depth: usize) -> String {
    match value {
        Val::Con(name, items) if depth > 0 && !items.is_empty() => {
            let items: Vec<String> = items.iter().map(|item| shape(item, depth - 1)).collect();
            format!("({name} {})", items.join(" "))
        }
        Val::Con(name, _) => name.clone(),
        Val::List(items) if depth > 0 => {
            let items: BTreeSet<String> = items.iter().map(|item| shape(item, depth - 1)).collect();
            format!("{items:?}")
        }
        _ => "_".into(),
    }
}

/// The transitions in a trace that a world has to make, and what
/// each function came to, with enough detail to tell an answer of `true` from
/// one of `false`.
fn shows(session: &Session, expected: &BTreeSet<String>) -> BTreeSet<String> {
    let calls = session.steps.iter().map(|step| {
        let function = step.call.split(' ').next().unwrap_or_default();
        format!(
            "{function} {} {}",
            step.value.outcome(),
            shape(&step.value, 2)
        )
    });
    let made = session.seen.iter().filter(|one| expected.contains(*one));
    calls.chain(made.cloned()).collect()
}

/// Choose traces that together show all that the given ones do, and make
/// each as short as what it was chosen for allows.
fn select(wanted: &Wanted, mut traces: Vec<Made>) -> Vec<Made> {
    traces.sort_by(|one, other| (one.text.len(), &one.text).cmp(&(other.text.len(), &other.text)));
    let mut counts = BTreeMap::<Shown, usize>::new();
    traces.retain(|made| {
        let is_new = made.shows.iter().any(|one| !counts.contains_key(one));
        if is_new {
            for one in &made.shows {
                *counts.entry(one.clone()).or_default() += 1;
            }
        }
        is_new
    });
    // A trace has to show what no other does. The longest gives way first.
    let mut chosen = Vec::new();
    for made in traces.into_iter().rev() {
        let mut needed = BTreeSet::new();
        for one in made.shows {
            let count = counts.get_mut(&one).expect("each one is counted");
            if *count == 1 {
                needed.insert(one);
            } else {
                *count -= 1;
            }
        }
        if needed.is_empty() {
            continue;
        }
        let length = made.text.len();
        let input = shrink::shrink(made.input, |input| {
            let small = wanted.make(input.to_vec());
            small.text.len() <= length && small.shows.is_superset(&needed)
        });
        chosen.push(wanted.make(input));
    }
    chosen
}

/// Replace the stored traces of a world by a choice from the traces of the
/// inputs, once the peer agrees with each. A file is named after its content.
fn promote(name: &str, directory: &Path, args: &[&str]) -> Result<bool, Failure> {
    let world = world_named(name).ok_or(format!("unknown world {name}"))?;
    let (args, command) = split(args)?;
    let wanted = Wanted::new(name, world, directory)?;
    let mut traces = Vec::new();
    for input in Inputs::read(args)?.each() {
        traces.push(wanted.make(input?.1));
    }
    let mut peer = Peer::start(&command)?;
    let mut stored = BTreeMap::new();
    for made in select(&wanted, traces) {
        let file = format!("{:016x}.trace", hash(&made.text));
        if let Err(mismatch) = peer.compare(&made.session) {
            report(name, &file, &mismatch);
            return Ok(false);
        }
        stored.insert(file, made.text);
    }
    fs::create_dir_all(directory)?;
    for entry in fs::read_dir(directory)? {
        let path = entry?.path();
        let kept = path.file_name().and_then(|name| name.to_str());
        if path.extension().is_some_and(|kind| kind == "trace")
            && !kept.is_some_and(|name| stored.contains_key(name))
        {
            fs::remove_file(path)?;
        }
    }
    let size: usize = stored.values().map(String::len).sum();
    for (file, text) in &stored {
        fs::write(directory.join(file), text)?;
    }
    println!("{name}: {} traces, {size} bytes", stored.len());
    Ok(true)
}

/// Every file below a path, in a stable order.
fn files(path: &Path, found: &mut Vec<PathBuf>) -> io::Result<()> {
    if path.is_dir() {
        let mut entries = fs::read_dir(path)?.collect::<io::Result<Vec<_>>>()?;
        entries.sort_by_key(|entry| entry.file_name());
        for entry in entries {
            files(&entry.path(), found)?;
        }
    } else {
        found.push(path.into());
    }
    Ok(())
}

struct Inputs {
    paths: Vec<PathBuf>,
    random: u64,
}

impl Inputs {
    fn read(args: &[&str]) -> Result<Self, Failure> {
        let mut inputs = Self {
            paths: Vec::new(),
            random: 0,
        };
        let mut args = args.iter();
        while let Some(&arg) = args.next() {
            if arg == "--random" {
                inputs.random = args.next().ok_or("--random needs a count")?.parse()?;
            } else {
                files(Path::new(arg), &mut inputs.paths)?;
            }
        }
        Ok(inputs)
    }

    /// Each input with a name that finds it again.
    fn each(&self) -> impl Iterator<Item = io::Result<(String, Vec<u8>)>> {
        let stored = self
            .paths
            .iter()
            .map(|path| Ok((path.display().to_string(), read(path)?)));
        let made = (0..self.random).map(|seed| Ok((format!("{SEED}{seed}"), random(seed))));
        stored.chain(made)
    }
}

/// Names a reproducible input where a file could be given.
const SEED: &str = "seed:";

/// The input that a file holds or a seed stands for.
fn read(path: &Path) -> io::Result<Vec<u8>> {
    let seed = path.to_str().and_then(|name| name.strip_prefix(SEED));
    match seed.map(str::parse) {
        Some(Ok(seed)) => Ok(random(seed)),
        _ => fs::read(path),
    }
}

/// Says which input was running if an invariant fails.
struct Named<'a>(&'a str);

impl Drop for Named<'_> {
    fn drop(&mut self) {
        if thread::panicking() {
            eprintln!("The input is {}", self.0);
        }
    }
}

/// Explore an input that did not come from the command line by itself.
fn explore_named(world: World, (name, input): &(String, Vec<u8>)) -> Session {
    let _named = Named(name);
    explore(world, input)
}

fn random(seed: u64) -> Vec<u8> {
    seeded(seed, 16 + 40 * (seed as usize % 50))
}

/// An input made from two kept ones: the start of one, then the rest of the
/// other or fresh bytes, with a few bytes changed.
fn mutate(kept: &BTreeMap<String, Vec<u8>>, seed: u64) -> Vec<u8> {
    let fresh = seeded(seed, 256);
    let choices = &mut Choices::new(&fresh);
    let kept: Vec<_> = kept.values().collect();
    let (one, other) = (choices.pick(&kept), choices.pick(&kept));
    let mut input = one.clone();
    match choices.below(4) {
        0 => {
            input.truncate(choices.below(one.len() + 1));
            input.extend(random(seed));
        }
        1 => {
            let at = choices.below(one.len().min(other.len()) + 1);
            input.truncate(at);
            input.extend(&other[at..]);
        }
        _ => {}
    }
    if !input.is_empty() {
        for _ in 0..choices.below(4) {
            let at = choices.below(input.len());
            input[at] = choices.byte();
        }
    }
    input
}

/// Keep the smallest input found for each transition, so that an engine
/// starts from all of them. Half of the inputs are random and half are made
/// from those kept so far. The same arguments find the same inputs.
fn seed(name: &str, directory: &Path, count: &str, jobs: &str) -> Result<bool, Failure> {
    let world = world_named(name).ok_or(format!("unknown world {name}"))?;
    let (count, jobs): (u64, u64) = (count.parse()?, jobs.parse()?);
    if jobs == 0 {
        return Err("a search needs a job".into());
    }
    let search = |job| {
        let mut kept = BTreeMap::new();
        for seed in (job..count).step_by(jobs as usize) {
            let input = if kept.is_empty() || seed / jobs % 2 == 0 {
                random(seed)
            } else {
                mutate(&kept, seed)
            };
            let Ok(made) = panic::catch_unwind(|| explore(world, &input)) else {
                return Err(input);
            };
            for transition in made.seen {
                keep(&mut kept, transition, &input);
            }
        }
        Ok(kept)
    };
    fs::create_dir_all(directory)?;
    let mut kept = BTreeMap::new();
    thread::scope(|scope| {
        let running: Vec<_> = (0..jobs)
            .map(|job| scope.spawn(move || search(job)))
            .collect();
        for one in running {
            let found = match one.join().map_err(|_| "a search ended early")? {
                Ok(found) => found,
                Err(input) => {
                    let path = store(directory, &input)?;
                    return Err(format!("{} fails", path.display()).into());
                }
            };
            for (transition, input) in found {
                keep(&mut kept, transition, &input);
            }
        }
        Ok::<_, Failure>(())
    })?;
    let inputs: BTreeSet<&Vec<u8>> = kept.values().collect();
    for input in &inputs {
        store(directory, input)?;
    }
    println!(
        "{name}: {} inputs make {} transitions",
        inputs.len(),
        kept.len()
    );
    Ok(true)
}

fn keep(kept: &mut BTreeMap<String, Vec<u8>>, transition: String, input: &[u8]) {
    let best = kept.entry(transition).or_insert_with(|| input.to_vec());
    if (input.len(), input) < (best.len(), best) {
        *best = input.to_vec();
    }
}

/// Copy the inputs that a directory does not hold yet, which can have other
/// names there. An engine with a store of its own needs this.
fn keep_new(directory: &Path, args: &[&str]) -> Result<bool, Failure> {
    fs::create_dir_all(directory)?;
    let mut known = Vec::new();
    files(directory, &mut known)?;
    let mut known = known
        .iter()
        .map(|path| Ok(hash(&fs::read(path)?)))
        .collect::<io::Result<BTreeSet<_>>>()?;
    let before = known.len();
    for input in Inputs::read(args)?.each() {
        let (_, input) = input?;
        if known.insert(hash(&input)) {
            store(directory, &input)?;
        }
    }
    println!("{} new in {}", known.len() - before, directory.display());
    Ok(true)
}

/// Write an input to a file with the name of its content.
fn store(directory: &Path, input: &[u8]) -> io::Result<PathBuf> {
    let path = directory.join(format!("{:016x}.seed", hash(input)));
    fs::write(&path, input)?;
    Ok(path)
}

/// Count the inputs that make each transition of a world. Together they must
/// make every declared one, and no other.
fn states(name: &str, args: &[&str]) -> Result<bool, Failure> {
    let world = world_named(name).ok_or(format!("unknown world {name}"))?;
    let declared = transitions::of(name);
    let expected = declared.expected();
    let mut counts = BTreeMap::<String, usize>::new();
    for input in Inputs::read(args)?.each() {
        for transition in explore_named(world, &input?).seen {
            *counts.entry(transition).or_default() += 1;
        }
    }
    for (transition, count) in &counts {
        println!("{count:8} {transition}");
    }
    let missing: Vec<_> = expected
        .iter()
        .filter(|one| !counts.contains_key(*one))
        .collect();
    let other: Vec<_> = counts.keys().filter(|one| !declared.allows(one)).collect();
    for (what, transitions) in [("never made", &missing), ("not declared", &other)] {
        transitions
            .iter()
            .for_each(|one| println!("{what}: {name} {one}"));
    }
    println!(
        "{name}: {} of {} transitions",
        expected.len() - missing.len(),
        expected.len()
    );
    Ok(missing.is_empty() && other.is_empty())
}

/// The arguments before `--`, and the command after it.
fn split<'a>(args: &'a [&'a str]) -> Result<(&'a [&'a str], Vec<String>), Failure> {
    let at = args.iter().position(|&arg| arg == "--").ok_or(USAGE)?;
    let command = args[at + 1..].iter().map(|&arg| arg.into()).collect();
    Ok((&args[..at], command))
}

/// Every public function must run in some trace and exist on the peer. A
/// directory holds one directory of inputs for each world.
fn roster(api: &Path, args: &[&str]) -> Result<bool, Failure> {
    let public = public(&fs::read_to_string(api)?)?;
    let (args, command) = split(args)?;
    let mut used = Used::default();
    for (name, world) in WORLDS {
        let mut inputs = Inputs::read(&[])?;
        let mut args = args.iter();
        while let Some(&arg) = args.next() {
            if arg == "--random" {
                inputs.random = args.next().ok_or("--random needs a count")?.parse()?;
            } else if Path::new(arg).join(name).is_dir() {
                files(&Path::new(arg).join(name), &mut inputs.paths)?;
            }
        }
        for input in inputs.each() {
            used.add(&explore_named(*world, &input?));
        }
    }
    let unused: Vec<_> = public.iter().filter(|name| !used.contains(name)).collect();
    let peer = Peer::start(&command)?.roster();
    let absent: Vec<_> = public.iter().filter(|name| !peer.contains(*name)).collect();
    for (what, names) in [("no trace calls", &unused), ("the peer lacks", &absent)] {
        names.iter().for_each(|name| println!("{what} {name}"));
    }
    println!(
        "{} public functions: {} without a call, {} absent from the peer",
        public.len(),
        unused.len(),
        absent.len()
    );
    Ok(!public.is_empty() && unused.is_empty() && absent.is_empty())
}

fn compare(name: &str, args: &[&str]) -> Result<bool, Failure> {
    let world = world_named(name).ok_or(format!("unknown world {name}"))?;
    let (args, command) = split(args)?;
    let inputs = Inputs::read(args)?;
    let mut peer = Peer::start(&command)?;
    let (mut traces, mut calls, mut failed) = (0_usize, 0, 0_usize);
    let mut total = Agreement::default();
    let start = Instant::now();
    let mut crate_time = Duration::ZERO;
    for input in inputs.each() {
        let input = input?;
        let start = Instant::now();
        let session = explore_named(world, &input);
        crate_time += start.elapsed();
        traces += 1;
        calls += session.steps.len();
        match peer.compare(&session) {
            Ok(one) => {
                total.stated += one.stated;
                if one.slowest > total.slowest {
                    (total.slowest, total.call) = (one.slowest, one.call);
                }
            }
            Err(mismatch) => {
                failed += 1;
                report(name, &input.0, &mismatch);
                // The answers that are left belong to the failed trace.
                peer = Peer::start(&command)?;
            }
        }
    }
    println!(
        "{name}: {traces} traces, {calls} calls, {} compared, {failed} mismatches in {:.1?} \
        (crate {crate_time:.1?}); slowest call {:.1?} {}",
        total.stated,
        start.elapsed(),
        total.slowest,
        total.call.split(' ').next().unwrap_or_default(),
    );
    Ok(failed == 0)
}

/// Run the stored traces of every world here and on the peer. Both must give
/// the values that are stored.
fn traces(directory: &Path, most: &str, args: &[&str]) -> Result<bool, Failure> {
    let most: usize = most.parse()?;
    let (_, command) = split(args)?;
    let mut peer = Peer::start(&command)?;
    let (mut count, mut bytes, mut failed) = (0_usize, 0, 0_usize);
    for (name, _) in WORLDS {
        let mut stored = Vec::new();
        files(&directory.join(name), &mut stored)?;
        if stored.is_empty() {
            return Err(format!("{name} has no stored trace").into());
        }
        for path in stored {
            let text = fs::read_to_string(&path)?;
            count += 1;
            bytes += text.len();
            match Session::from_text(&text) {
                Err(error) => {
                    failed += 1;
                    println!("{}: {error}", path.display());
                }
                Ok(session) => {
                    if let Err(mismatch) = peer.compare(&session) {
                        failed += 1;
                        report(name, &path.display().to_string(), &mismatch);
                        peer = Peer::start(&command)?;
                    }
                }
            }
        }
    }
    println!("{count} stored traces, {bytes} of at most {most} bytes, {failed} mismatches");
    Ok(failed == 0 && bytes <= most)
}

/// Run the sizes next to each limit here and on the peer.
fn limits(args: &[&str]) -> Result<bool, Failure> {
    let (_, command) = split(args)?;
    let mut failed = 0_usize;
    for limit in LIMITS {
        for size in limit.sizes() {
            let start = Instant::now();
            let session = limit.explore(size);
            let crate_time = start.elapsed();
            // Each has a process of its own, so none waits for another's memory.
            let mut peer = Peer::start(&command)?;
            peer.wait_for(Duration::from_secs(600));
            let start = Instant::now();
            let compared = peer.compare(&session);
            println!(
                "{} {size}: crate {crate_time:.1?}, peer {:.1?}",
                limit.name,
                start.elapsed()
            );
            if let Err(mismatch) = compared {
                failed += 1;
                report(limit.name, &size.to_string(), &mismatch);
            }
        }
    }
    println!("{} limits, {failed} mismatches", LIMITS.len());
    Ok(failed == 0)
}

fn report(world: &str, input: &str, mismatch: &Mismatch) {
    let Mismatch {
        step,
        call,
        crate_value,
        peer_value,
    } = mismatch;
    println!(
        "{world}: {input}, step {step}\n  {call}\n  crate {crate_value}\n  peer  {peer_value}"
    );
}
