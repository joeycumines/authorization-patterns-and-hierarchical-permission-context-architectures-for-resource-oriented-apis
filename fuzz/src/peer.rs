//! Another process that runs traces. It reads each call and the crate's value
//! as a stored trace has them, and answers with one line, `= value` or
//! `! reason`. A peer that covers less than the crate writes `_` for each part
//! that it does not state.

use crate::trace::Session;
use crate::trace::val::{Val, parse};
use std::collections::BTreeSet;
use std::io::{self, BufRead, BufReader, BufWriter, Write};
use std::process::{Child, ChildStdin, Command, Stdio};
use std::sync::mpsc::{Receiver, RecvTimeoutError, Sender, channel};
use std::thread;
use std::time::{Duration, Instant};

pub struct Peer {
    child: Child,
    lines: Sender<String>,
    answers: Receiver<io::Result<String>>,
    /// The longest that one call may take.
    pub patience: Duration,
}

/// The first call on which the two sides differ.
#[derive(Debug)]
pub struct Mismatch {
    pub step: usize,
    pub call: String,
    pub crate_value: String,
    pub peer_value: String,
}

/// What a peer showed about a trace: how many values it stated some part of,
/// and the call whose answer took longest to arrive.
#[derive(Clone, Debug, Default)]
pub struct Agreement {
    pub stated: usize,
    pub slowest: Duration,
    pub call: String,
}

/// Whether the peer's value is the crate's, apart from what it leaves open.
fn agrees(ours: &Val, theirs: &Val) -> bool {
    let all = |ours: &[Val], theirs: &[Val]| {
        ours.len() == theirs.len() && ours.iter().zip(theirs).all(|(a, b)| agrees(a, b))
    };
    match (ours, theirs) {
        (_, Val::Con(name, args)) if name == "_" && args.is_empty() => true,
        (Val::Con(ours, a), Val::Con(theirs, b)) => ours == theirs && all(a, b),
        (Val::List(a), Val::List(b)) => all(a, b),
        _ => ours == theirs,
    }
}

fn feed(input: ChildStdin, lines: Receiver<String>) {
    let mut input = BufWriter::new(input);
    // The peer answers a call before it reads the next, so a full pipe in one
    // direction must not stop the other.
    while let Ok(line) = lines.recv() {
        if writeln!(input, "{line}")
            .and_then(|()| input.flush())
            .is_err()
        {
            return;
        }
    }
}

impl Peer {
    pub fn start(command: &[String]) -> io::Result<Self> {
        let (program, args) = command.split_first().ok_or(io::ErrorKind::InvalidInput)?;
        let mut child = Command::new(program)
            .args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()?;
        let input = child.stdin.take().expect("piped");
        let output = child.stdout.take().expect("piped");
        let (lines, receiver) = channel();
        thread::spawn(move || feed(input, receiver));
        let (sender, answers) = channel();
        thread::spawn(move || {
            for line in BufReader::new(output).lines() {
                if sender.send(line).is_err() {
                    return;
                }
            }
        });
        Ok(Self {
            child,
            lines,
            answers,
            patience: Duration::from_secs(60),
        })
    }

    fn answer(&mut self) -> String {
        match self.answers.recv_timeout(self.patience) {
            Ok(Ok(line)) => line,
            Ok(Err(error)) => format!("! {error}"),
            Err(RecvTimeoutError::Timeout) => format!("! no answer in {:?}", self.patience),
            Err(RecvTimeoutError::Disconnected) => match self.child.wait() {
                Ok(status) => format!("! the peer stopped: {status}"),
                Err(error) => format!("! {error}"),
            },
        }
    }

    /// The functions that the peer can run.
    pub fn roster(&mut self) -> BTreeSet<String> {
        let _ = self.lines.send("roster".into());
        self.answer().split(' ').map(String::from).collect()
    }

    /// Run a trace on the peer and compare every value.
    pub fn compare(&mut self, session: &Session) -> Result<Agreement, Mismatch> {
        let mut found = Agreement::default();
        // A write only fails once the peer has stopped, which `answer` reports.
        let _ = self.lines.send("reset".into());
        for step in &session.steps {
            let _ = self.lines.send(step.call.clone());
            let _ = self.lines.send(format!("= {}", step.value));
        }
        for (index, step) in session.steps.iter().enumerate() {
            let start = Instant::now();
            let peer_value = self.answer();
            let time = start.elapsed();
            let crate_value = format!("= {}", step.value);
            let same = crate_value == peer_value
                || peer_value
                    .strip_prefix("= ")
                    .and_then(|value| parse(value).ok())
                    .is_some_and(
                        |value| matches!(&value[..], [value] if agrees(&step.value, value)),
                    );
            if !same {
                let call = step.call.clone();
                return Err(Mismatch {
                    step: index,
                    call,
                    crate_value,
                    peer_value,
                });
            }
            found.stated += usize::from(peer_value != "= _");
            if time > found.slowest {
                found.slowest = time;
                found.call.clone_from(&step.call);
            }
        }
        Ok(found)
    }
}

impl Drop for Peer {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::trace::val::text;

    /// Two calls, compared with a peer that a shell command stands for.
    fn compare(answers: &str) -> Result<Agreement, Mismatch> {
        let mut session = Session::default();
        for path in ["a/b", "a//b"] {
            session.call("name::Name::parse", [text(path)]);
        }
        let peer = format!("read -r reset; {answers}; cat > /dev/null");
        let mut peer = Peer::start(&["sh".into(), "-c".into(), peer]).expect("a shell");
        peer.compare(&session)
    }

    const FIRST: &str = r#"read -r call; read -r told; echo '= (Ok (Name "a/b" ["a" "b"]))'"#;

    #[test]
    fn a_peer_agrees_only_if_every_value_is_the_same() {
        let agrees = format!("{FIRST}; read -r call; read -r told; echo '= (Err InvalidSegment)'");
        assert_eq!(compare(&agrees).expect("the same values").stated, 2);
        let differs = format!("{FIRST}; read -r call; read -r told; echo '= (Err TooLong)'");
        let mismatch = compare(&differs).expect_err("the second value differs");
        assert_eq!(mismatch.step, 1);
        assert_eq!(mismatch.crate_value, "= (Err InvalidSegment)");
        assert_eq!(mismatch.peer_value, "= (Err TooLong)");
    }

    #[test]
    fn a_peer_agrees_on_what_it_states() {
        let answers = |first: &str, second: &str| {
            compare(&format!("echo '= {first}'; echo '= {second}'")).map(|found| found.stated)
        };
        assert_eq!(answers("_", "(Err _)").expect("an error"), 1);
        assert_eq!(answers(r#"(Ok (Name _ [_ "b"]))"#, "_").expect("a name"), 1);
        assert_eq!(answers("(Ok _)", "(Ok _)").expect_err("an error").step, 1);
        assert_eq!(answers("(Ok (Name _ [_]))", "_").expect_err("two").step, 0);
    }

    #[test]
    fn a_peer_that_stops_or_refuses_does_not_agree() {
        let stops = compare(&format!("{FIRST}; exit 3")).expect_err("no second answer");
        assert_eq!(stops.step, 1);
        assert!(
            stops.peer_value.starts_with("! the peer stopped"),
            "{stops:?}"
        );
        let refuses = compare("read -r call; echo '! unknown function'").expect_err("no value");
        assert_eq!(
            (refuses.step, refuses.peer_value.as_str()),
            (0, "! unknown function")
        );
    }
}
