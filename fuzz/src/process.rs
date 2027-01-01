//! A program that answers lines with lines.

use std::io::{self, BufRead, BufReader, BufWriter, Write};
use std::process::{Child, ChildStdin, Command, Stdio};
use std::sync::mpsc::{Receiver, RecvTimeoutError, Sender, channel};
use std::thread;
use std::time::Duration;

pub struct Process {
    child: Child,
    lines: Sender<String>,
    answers: Receiver<io::Result<String>>,
    /// The longest that one answer may take.
    pub patience: Duration,
}

fn feed(input: ChildStdin, lines: Receiver<String>) {
    let mut input = BufWriter::new(input);
    // The program answers a line before it reads the next, so a full pipe in
    // one direction must not stop the other.
    while let Ok(line) = lines.recv() {
        if writeln!(input, "{line}")
            .and_then(|()| input.flush())
            .is_err()
        {
            return;
        }
    }
}

impl Process {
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

    /// Sends a line. It only fails once the program has stopped, which
    /// [`Self::answer`] reports.
    pub fn send(&self, line: String) {
        let _ = self.lines.send(line);
    }

    /// The next line, or why there is none.
    pub fn answer(&mut self) -> Result<String, String> {
        match self.answers.recv_timeout(self.patience) {
            Ok(Ok(line)) => Ok(line),
            Ok(Err(error)) => Err(error.to_string()),
            Err(RecvTimeoutError::Timeout) => Err(format!("no answer in {:?}", self.patience)),
            Err(RecvTimeoutError::Disconnected) => Err(match self.child.wait() {
                Ok(status) => format!("the peer stopped: {status}"),
                Err(error) => error.to_string(),
            }),
        }
    }
}

impl Drop for Process {
    fn drop(&mut self) {
        // Nothing that it holds outlives it.
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}
