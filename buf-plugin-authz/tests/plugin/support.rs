//! Runs the installed `buf` with the built plugin on sources written here.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

pub const PLUGIN: &str = env!("CARGO_BIN_EXE_buf-plugin-authz");
const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/..");

/// Files by path. The first directory is their module.
#[derive(Clone)]
pub struct Workspace {
    pub files: BTreeMap<String, String>,
    pub options: String,
    /// More lines for the `breaking` section of buf.yaml.
    pub breaking: String,
}

/// One line that Buf reports: the rule, the source line it points to, and what
/// it says. The line is empty where Buf has no place.
pub type Report = (String, String, String);

pub fn buf() -> Command {
    Command::new(std::env::var("BUF").unwrap_or_else(|_| "buf".to_owned()))
}

/// `files` with the reference options beside them, in a module of their own.
pub fn workspace(files: &[(&str, &str)]) -> Workspace {
    let mut workspace = bare(files);
    for name in ["annotations", "field_guards"] {
        let path = format!("authz/v1/{name}.proto");
        let source = fs::read_to_string(format!("{ROOT}/proto/{path}")).unwrap();
        workspace.files.insert(format!("options/{path}"), source);
    }
    workspace
}

/// `files` alone.
pub fn bare(files: &[(&str, &str)]) -> Workspace {
    let files = files
        .iter()
        .map(|(path, source)| (path.to_string(), source.to_string()));
    Workspace {
        files: files.collect(),
        options: String::new(),
        breaking: "  use: [AUTHZ]\n".to_owned(),
    }
}

impl Workspace {
    /// The same with one text replaced by another in every file.
    pub fn with(&self, old: &str, new: &str) -> Self {
        let mut changed = self.clone();
        let mut count = 0;
        for source in changed.files.values_mut() {
            count += source.matches(old).count();
            *source = source.replace(old, new);
        }
        assert_ne!(count, 0, "{old:?} is not there");
        changed
    }

    pub fn write(&self) -> PathBuf {
        static COUNT: AtomicUsize = AtomicUsize::new(0);
        let name = format!(
            "{}-{}",
            std::process::id(),
            COUNT.fetch_add(1, Ordering::Relaxed)
        );
        let root = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
        let mut modules: Vec<_> = self
            .files
            .keys()
            .map(|path| path.split('/').next().unwrap())
            .collect();
        modules.dedup();
        for (path, source) in &self.files {
            let path = root.join(path);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, source).unwrap();
        }
        let modules: String = modules
            .iter()
            .map(|module| format!("  - path: {module}\n"))
            .collect();
        let options = match self.options.as_str() {
            "" => String::new(),
            options => format!("    options: {options}\n"),
        };
        let config = format!(
            "version: v2\nmodules:\n{modules}deps:\n  - buf.build/googleapis/googleapis\n\
             lint:\n  use: [AUTHZ]\nbreaking:\n{}plugins:\n  - plugin: {PLUGIN}\n{options}",
            self.breaking
        );
        fs::write(root.join("buf.yaml"), config).unwrap();
        fs::copy(format!("{ROOT}/buf.lock"), root.join("buf.lock")).unwrap();
        root
    }

    fn reports(&self, output: Output) -> Vec<Report> {
        let error = String::from_utf8(output.stderr).unwrap();
        assert_eq!(error, "", "Buf did not finish");
        let mut reports = Vec::new();
        for line in String::from_utf8(output.stdout).unwrap().lines() {
            let line: serde_json::Value = serde_json::from_str(line).unwrap();
            let text = |key: &str| line[key].as_str().unwrap_or("").to_owned();
            let source = line["start_line"].as_u64().map_or(String::new(), |number| {
                let path = text("path");
                let known = self.files.iter().find(|(name, _)| path.ends_with(*name));
                let (_, source) = known.unwrap_or_else(|| panic!("no file {path}"));
                let line = source.lines().nth(number as usize - 1).unwrap();
                line.trim().to_owned()
            });
            reports.push((text("type"), source, text("message")));
        }
        reports.sort();
        reports
    }

    pub fn lint(&self) -> Vec<Report> {
        self.lint_module("")
    }

    pub fn lint_module(&self, module: &str) -> Vec<Report> {
        let root = self.write().join(module);
        let mut command = buf();
        command.args(["lint", "--error-format", "json"]).arg(&root);
        self.reports(command.output().unwrap())
    }

    /// What breaks between `before` and this one.
    pub fn breaking(&self, before: &Self) -> Vec<Report> {
        let (root, before) = (self.write(), before.write());
        let mut command = buf();
        command.args(["breaking", "--error-format", "json", "--against"]);
        self.reports(command.arg(before).arg(&root).output().unwrap())
    }

    /// The image, as `buf build` writes it.
    pub fn build(&self) -> Vec<u8> {
        let output = buf()
            .args(["build", "-o", "-"])
            .arg(self.write())
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        output.stdout
    }
}

#[track_caller]
pub fn assert_reports(found: Vec<Report>, expected: &[(&str, &str, &str)]) {
    let found: Vec<_> = found
        .iter()
        .map(|(rule, source, message)| (rule.as_str(), source.as_str(), message.as_str()))
        .collect();
    let mut expected = expected.to_vec();
    expected.sort();
    assert_eq!(found, expected);
}
