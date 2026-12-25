//! Calls to the crate as data. A trace is a list of calls whose arguments are
//! values, or objects that earlier calls returned. The same trace runs on the
//! crate and on its translation, and is what fuzzing keeps.

pub mod calls;
pub mod choices;
pub mod codec;
pub mod objects;
pub mod traits;
pub mod transitions;
pub mod val;
pub mod worlds;

use authz::Name;
use authz::server::{Demand, PointRead, Server};
use calls::{BORROWED, invoke};
use objects::{Fresh, Look, Object, Objects};
use std::collections::BTreeSet;
use val::Val;

/// One call and the value it returned.
pub struct Step {
    pub call: String,
    pub value: Val,
}

/// Runs calls on the crate and records them.
#[derive(Default)]
pub struct Session {
    objects: Objects,
    pub steps: Vec<Step>,
    /// Transitions of a world's state, each with its outcome.
    pub seen: BTreeSet<String>,
    /// Print each step as it happens.
    pub prints: bool,
}

impl Session {
    /// Run a call. A call that cannot be read is a mistake in its author.
    #[track_caller]
    pub fn call(&mut self, name: &str, args: impl Into<Vec<Val>>) -> Val {
        let args = args.into();
        match self.try_call(name, &args) {
            Ok(value) => value,
            Err(error) => panic!("{name}: {error}"),
        }
    }

    fn try_call(&mut self, name: &str, args: &[Val]) -> Result<Val, String> {
        let borrows = BORROWED.contains(&name);
        let mut call = if borrows {
            format!("&{name}")
        } else {
            name.into()
        };
        for arg in args {
            call.push(' ');
            call.push_str(&arg.to_string());
        }
        let mut fresh = Fresh::after(self.objects.next());
        fresh.shows = borrows;
        // Print the call first, so that one that panics is seen too.
        if self.prints {
            println!("{call}");
        }
        let value = invoke(name, args, &mut self.objects, &mut fresh)?;
        if self.prints {
            println!("= {value}");
        }
        self.objects.add(fresh);
        self.steps.push(Step {
            call,
            value: value.clone(),
        });
        Ok(value)
    }

    /// Run a line of a stored trace.
    pub fn replay(&mut self, line: &str) -> Result<Val, String> {
        let (name, args) = line.split_once(' ').unwrap_or((line, ""));
        self.try_call(name.strip_prefix('&').unwrap_or(name), &val::parse(args)?)
    }

    /// Run a trace from its text, and require the values that it records.
    pub fn from_text(text: &str) -> Result<Self, String> {
        let mut session = Self::default();
        let mut lines = text.lines();
        while let Some(call) = lines.next() {
            let value = session.replay(call);
            let value = value.map_err(|error| format!("{call}\n  {error}"))?;
            let (made, recorded) = (format!("= {value}"), lines.next().unwrap_or_default());
            if made != recorded {
                return Err(format!("{call}\n  now    {made}\n  stored {recorded}"));
            }
        }
        Ok(session)
    }

    /// Every call, and its value on the next line.
    pub fn to_text(&self) -> String {
        let lines = self.steps.iter();
        lines
            .map(|step| format!("{}\n= {}\n", step.call, step.value))
            .collect()
    }

    pub fn get<T: Object>(&self, slot: usize) -> Option<&T> {
        self.objects.get(slot)
    }

    pub fn saw(&mut self, transition: String) {
        self.seen.insert(transition);
    }

    /// How many evaluations a demand lists.
    pub fn count_evaluations(&self, demand: &Val) -> usize {
        <&Demand>::look(demand, &self.objects).map_or(0, |demand| demand.evaluations().len())
    }

    /// The row and revision that a point check waits for.
    pub fn point(&self, slot: usize) -> (Name, String) {
        let read = self.get::<PointRead>(slot).expect("an open check");
        (read.demand().target().clone(), read.revision().into())
    }

    pub fn revision(&self, server: usize) -> u64 {
        let server = self.get::<Server>(server).expect("a live server");
        server.store().revision()
    }
}
