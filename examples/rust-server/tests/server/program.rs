//! Starts the program itself, and has it read its files again.

use crate::client::Client;
use crate::support::{FICTION, mapping};
use authz_tonic::digest;
use std::io::{BufRead, BufReader};
use std::path::Path;
use std::process::{Child, ChildStderr, Command, Output, Stdio};

/// Puts a file in place at once, as a program that manages it does.
fn write(path: &Path, text: &str) {
    let new = path.with_extension("new");
    std::fs::write(&new, text).unwrap();
    std::fs::rename(new, path).unwrap();
}

fn program(directory: &Path) -> Command {
    let mut program = Command::new(env!("CARGO_BIN_EXE_library-server"));
    let database = directory.join("library.db");
    program
        .arg("--database")
        .arg(database)
        .stderr(Stdio::piped());
    program.args(["--grpc", "127.0.0.1:0", "--http", "127.0.0.1:0"]);
    program.arg("--demo").arg(directory.join("people.json"));
    program
        .arg("--machines")
        .arg(directory.join("machines.json"));
    program
}

struct Started {
    process: Child,
    log: BufReader<ChildStderr>,
}

impl Started {
    /// Waits for a line of the log.
    fn wait(&mut self, text: &str) -> String {
        loop {
            let mut line = String::new();
            assert_ne!(
                self.log.read_line(&mut line).unwrap(),
                0,
                "{text} is never said"
            );
            if line.contains(text) {
                return line;
            }
        }
    }

    fn signal(&self, name: &str) {
        let process = self.process.id().to_string();
        let sent = Command::new("kill").args([name, &process]).status();
        assert!(sent.unwrap().success());
    }
}

impl Drop for Started {
    fn drop(&mut self) {
        let _ = self.process.kill();
        let _ = self.process.wait();
    }
}

#[tokio::test]
async fn serving_and_reloading() {
    let directory = std::env::temp_dir().join(format!("library-program-{}", std::process::id()));
    std::fs::create_dir(&directory).unwrap();
    let (people, machines) = (
        directory.join("people.json"),
        directory.join("machines.json"),
    );
    write(&people, &mapping().to_string());
    let key = digest("machine-a");
    write(
        &machines,
        &format!(r#"{{"{key}":"north","{key}":"south"}}"#),
    );
    let Output { status, stderr, .. } = program(&directory).output().unwrap();
    let error = String::from_utf8(stderr).unwrap();
    assert!(
        !status.success() && error.contains("machines.json") && error.contains("twice"),
        "{error}"
    );

    write(&machines, &format!(r#"{{"{key}":"north"}}"#));
    let mut process = program(&directory).spawn().unwrap();
    let log = BufReader::new(process.stderr.take().unwrap());
    let mut started = Started { process, log };
    let serving = started.wait("serving");
    let port = |name: &str| {
        let text = serving.split(name).nth(1).unwrap();
        format!("http://{}", text.split_whitespace().next().unwrap())
    };
    let client = Client::new(&port("grpc="), port("http="));
    let emma = format!("/v1/{FICTION}/books/emma");
    // Ben's team may read all books by the bindings.
    assert_eq!(client.http("session-ben", "GET", &emma, "").await.0, 200);
    for bindings in [
        "{}",
        r#"{"signIns":{},"bindings":{"teams":[],"teams":[]}}"#,
        r#"{"signIns":{},"bindings":{"teams":[["inspectors","reader",""]]}}"#,
    ] {
        write(&people, bindings);
        started.signal("-HUP");
        let error = started.wait("not all files could be read again");
        assert!(error.contains("people.json"), "{error}");
        assert_eq!(
            client.http("session-ben", "GET", &emma, "").await.0,
            200,
            "{bindings}"
        );
    }
    write(&machines, "[]");
    started.signal("-HUP");
    let error = started.wait("not all files could be read again");
    assert!(
        error.contains("people.json") && error.contains("machines.json"),
        "{error}"
    );
    write(&machines, "{}");
    write(&people, r#"{"signIns":{},"bindings":{}}"#);
    started.signal("-HUP");
    started.wait("the files are in force as they are now");
    assert_eq!(client.http("session-ben", "GET", &emma, "").await.0, 403);

    started.signal("-TERM");
    assert!(started.process.wait().unwrap().success());
    std::fs::remove_dir_all(directory).unwrap();
}
