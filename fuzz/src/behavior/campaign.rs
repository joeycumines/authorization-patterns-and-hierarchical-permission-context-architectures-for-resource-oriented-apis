//! Looks for cases in which a peer does what it may not.

use super::case::{self, Api, Mix};
use super::composition;
use super::exam::Exam;
use super::outcome::{Outcome, Tally};
use super::peer::{CLIENT, Peer, SERVER, meet};
use super::random::Random;
use super::session;
use super::shrink::shrink;
use super::worlds;
use serde_json::Value;
use std::io;

/// Who is tried.
pub enum Tried<'a> {
    /// A server, over the ports that these requests use.
    Server(&'a mut dyn Peer, Mix),
    Client(&'a mut dyn Peer),
    /// A server and the client that believes it.
    Both(&'a mut dyn Peer, &'a mut dyn Peer),
}

impl Tried<'_> {
    /// Who they are, if they cover what they have to.
    pub fn meet(&mut self) -> io::Result<String> {
        match self {
            Self::Server(server, _) => meet(*server, &SERVER),
            Self::Client(client) => meet(*client, &CLIENT),
            Self::Both(server, client) => Ok(format!(
                "{} with {}",
                meet(*server, &SERVER)?,
                meet(*client, &CLIENT)?
            )),
        }
    }

    /// The case that a seed stands for. A few stand for none.
    pub fn random(&self, api: &Api, seed: u64) -> Option<Value> {
        let random = &mut Random::new(seed);
        match self {
            Self::Server(_, mix) if seed % 4 == 0 => worlds::random(api, random, *mix),
            Self::Server(_, mix) => Some(case::random(api, random, *mix)),
            Self::Client(_) => Some(session::random(api, random)),
            Self::Both(..) => Some(composition::random(api, random)),
        }
    }

    pub fn run(&mut self, api: &Api, case: &Value, tally: &mut Tally) -> io::Result<Outcome> {
        match self {
            Self::Server(server, _) if case.get("worlds").is_some() => {
                *tally.entry("pairs of worlds".into()).or_default() += 1;
                worlds::run(api, *server, case)
            }
            Self::Server(server, _) => {
                let mut exam = Exam::begin(api, *server, case)?;
                let outcome = exam.run(case);
                for (kind, count) in exam.tally {
                    *tally.entry(kind).or_default() += count;
                }
                outcome
            }
            Self::Client(client) => session::run(api, *client, case, tally),
            Self::Both(server, client) => composition::run(api, *server, *client, case, tally),
        }
    }

    /// A smaller case in which the same kind of request goes wrong, and what
    /// goes wrong in it. There is none if the peer does not repeat itself.
    pub fn shrink(
        &mut self,
        api: &Api,
        case: Value,
        kind: &str,
    ) -> io::Result<Option<(Value, Outcome)>> {
        let mut error = None;
        let mut still = |case: &Value| {
            if matches!(self, Self::Client(_)) && !session::is_complete(case) {
                return false;
            }
            match self.run(api, case, &mut Tally::new()) {
                Ok(outcome) => outcome.found().is_some_and(|found| found.kind == kind),
                Err(failure) => {
                    error.get_or_insert(failure);
                    false
                }
            }
        };
        if !still(&case) {
            return error.map_or(Ok(None), Err);
        }
        let small = shrink(case, &mut still);
        if let Some(error) = error {
            return Err(error);
        }
        let outcome = self.run(api, &small, &mut Tally::new())?;
        Ok(Some((small, outcome)))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::behavior::advice::{Adviser, Way as Advice};
    use crate::behavior::reference::{Reference, Way};

    fn api() -> Api {
        Api::read(include_bytes!("../../../tests/fixtures/library.pb").to_vec())
    }

    /// The first seed whose case shows something.
    fn first(api: &Api, mut tried: Tried<'_>, seeds: u64) -> Option<u64> {
        (1..=seeds).find(|seed| {
            let Some(case) = tried.random(api, *seed) else {
                return false;
            };
            let outcome = tried.run(api, &case, &mut Tally::new());
            outcome.expect("no process can fail").found().is_some()
        })
    }

    /// The crate does not listen on any port.
    const DIRECT: Mix = Mix { http: false };

    #[test]
    fn what_a_server_may_choose_passes() {
        let api = api();
        for way in Way::PERMITTED {
            let mut server = Reference::new(&api, way);
            let found = first(&api, Tried::Server(&mut server, DIRECT), 300);
            assert_eq!(found, None, "{way:?}");
        }
    }

    #[test]
    fn each_mistake_of_a_server_is_found() {
        let api = api();
        for way in Way::MISTAKES {
            let mut server = Reference::new(&api, way);
            let found = first(&api, Tried::Server(&mut server, DIRECT), 1000);
            assert!(found.is_some(), "{way:?}");
        }
    }

    #[test]
    fn each_mistake_of_a_client_is_found() {
        let api = api();
        for way in Advice::MISTAKES {
            let mut client = Adviser::new(&api, way);
            let found = first(&api, Tried::Client(&mut client), 1000);
            assert!(found.is_some(), "{way:?}");
        }
    }

    #[test]
    fn a_promise_that_is_not_kept_is_found() {
        let api = api();
        let (honest, plain) = (Way::Plain, Advice::Plain);
        let pairs = [
            (Way::FalseAllow, plain),
            (Way::ErasedIndex, plain),
            (Way::HiddenRead, plain),
            (honest, Advice::Hopeful),
            (honest, Advice::Unguarded),
        ];
        let both = |way, advice, seeds| {
            let (mut server, mut client) = (Reference::new(&api, way), Adviser::new(&api, advice));
            first(&api, Tried::Both(&mut server, &mut client), seeds)
        };
        assert_eq!(both(honest, plain, 200), None);
        for (way, advice) in pairs {
            assert!(both(way, advice, 1000).is_some(), "{way:?} with {advice:?}");
        }
    }
}
