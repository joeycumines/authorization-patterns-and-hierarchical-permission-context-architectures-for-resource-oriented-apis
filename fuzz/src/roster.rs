//! The public functions of the crate, as rustdoc lists them, and the ones
//! that traces run.

use crate::trace::Session;
use crate::trace::objects::VIEWS;
use crate::trace::val::{Val, parse};
use serde_json::Value;
use std::collections::BTreeSet;

/// Rustdoc's JSON, which refers to each item by a number.
struct Docs {
    root: Value,
    seen: BTreeSet<String>,
    functions: BTreeSet<String>,
}

fn key(id: &Value) -> String {
    id.as_str().map_or_else(|| id.to_string(), String::from)
}

impl Docs {
    /// Where the item is defined, without the crate's name.
    fn path(&self, id: &str) -> Option<String> {
        let path = self.root["paths"][id]["path"].as_array()?;
        let parts: Option<Vec<_>> = path[1..].iter().map(Value::as_str).collect();
        Some(parts?.join("::"))
    }

    /// Follow what a caller can name from outside.
    fn visit(&mut self, id: &str) {
        if !self.seen.insert(id.into()) {
            return;
        }
        let inner = self.root["index"][id]["inner"].clone();
        let list = |value: &Value| value.as_array().cloned().unwrap_or_default();
        for item in list(&inner["module"]["items"]) {
            self.visit(&key(&item));
        }
        if !inner["use"]["id"].is_null() {
            self.visit(&key(&inner["use"]["id"]));
        }
        if !inner["function"].is_null() {
            self.functions.extend(self.path(id));
        }
        for kind in ["struct", "enum"] {
            for block in list(&inner[kind]["impls"]) {
                self.implementation(id, &key(&block));
            }
        }
    }

    fn implementation(&mut self, owner: &str, id: &str) {
        let block = &self.root["index"][id]["inner"]["impl"];
        if block["is_synthetic"] == true || !block["blanket_impl"].is_null() {
            return;
        }
        let (Some(owner), Some(items)) = (self.path(owner), block["items"].as_array()) else {
            return;
        };
        let of = block["trait"]["path"]
            .as_str()
            .map(|path| path.rsplit("::").next());
        for item in items {
            let item = &self.root["index"][key(item)];
            let Some(name) = item["name"]
                .as_str()
                .filter(|_| !item["inner"]["function"].is_null())
            else {
                continue;
            };
            if let Some(Some(of)) = of {
                self.functions.insert(format!("{owner}::{of}::{name}"));
            } else if item["visibility"] == "public" {
                self.functions.insert(format!("{owner}::{name}"));
            }
        }
    }
}

/// Every function that a dependent of the crate can call.
pub fn public(json: &str) -> serde_json::Result<BTreeSet<String>> {
    let root: Value = serde_json::from_str(json)?;
    let start = key(&root["root"]);
    let mut docs = Docs {
        root,
        seen: BTreeSet::new(),
        functions: BTreeSet::new(),
    };
    docs.visit(&start);
    Ok(docs.functions)
}

/// The functions that some traces ran.
#[derive(Default)]
pub struct Used {
    calls: BTreeSet<String>,
    shown: BTreeSet<String>,
}

impl Used {
    fn walk(&mut self, value: &Val) {
        match value {
            Val::Con(name, parts) => {
                let names = if name.contains("::") {
                    &mut self.calls
                } else {
                    &mut self.shown
                };
                if !names.contains(name) {
                    names.insert(name.clone());
                }
                parts.iter().for_each(|part| self.walk(part));
            }
            Val::List(items) => items.iter().for_each(|item| self.walk(item)),
            _ => {}
        }
    }

    pub fn add(&mut self, session: &Session) {
        for step in &session.steps {
            let (name, args) = step.call.split_once(' ').unwrap_or((&step.call, ""));
            self.calls.insert(name.trim_start_matches('&').into());
            let args = parse(args).expect("a trace reads back");
            args.iter().for_each(|arg| self.walk(arg));
            self.walk(&step.value);
        }
    }

    /// Whether a trace called it, or showed a value through it.
    pub fn contains(&self, function: &str) -> bool {
        let mut parts = function.rsplit("::");
        let (accessor, owner) = (parts.next(), parts.next());
        let shown = VIEWS.iter().any(|(view, accessors)| {
            owner == Some(*view)
                && self.shown.contains(*view)
                && accessor.is_some_and(|accessor| accessors.contains(&accessor))
        });
        shown || self.calls.contains(function)
    }
}
