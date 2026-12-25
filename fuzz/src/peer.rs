//! Another process that runs traces. It reads one call per line and answers
//! each with one line, `= value` or `! reason`.

use crate::trace::Session;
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

/// The slowest call of a trace, by the time its answer took to arrive.
#[derive(Clone, Debug, Default)]
pub struct Slowest {
    pub time: Duration,
    pub call: String,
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
    pub fn compare(&mut self, session: &Session) -> Result<Slowest, Mismatch> {
        let mut slowest = Slowest::default();
        // A write only fails once the peer has stopped, which `answer` reports.
        let _ = self.lines.send("reset".into());
        for step in &session.steps {
            let _ = self.lines.send(step.call.clone());
        }
        for (index, step) in session.steps.iter().enumerate() {
            let start = Instant::now();
            let peer_value = self.answer();
            let time = start.elapsed();
            let crate_value = format!("= {}", step.value);
            if crate_value != peer_value {
                let call = step.call.clone();
                return Err(Mismatch {
                    step: index,
                    call,
                    crate_value,
                    peer_value,
                });
            }
            if time > slowest.time {
                slowest = Slowest {
                    time,
                    call: step.call.clone(),
                };
            }
        }
        Ok(slowest)
    }
}

impl Drop for Peer {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}
