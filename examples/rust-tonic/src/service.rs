use crate::api::CONTEXTS;
use crate::authn::Visitor;
use crate::engine::Engine;
use crate::route::{Perform, Sent, Turn};
use crate::{Access, Api, Application, Caller, Cause, Clock, Failure, Identity, Roster, Work};
use authz::Name;
use authz::context::Query;
use authz::freshness::Revision;
use authz::policy::{Assignment, Grant, Policy, Recipient};
use authz::request::{Call, EncodedCall, Encoding, Gateway};
use bytes::Bytes;
use serde::Serialize;
use std::collections::BTreeSet;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, PoisonError, RwLock};
use std::time::{Duration, SystemTime, UNIX_EPOCH};
use tokio::sync::broadcast::error::{RecvError, TryRecvError};
use tokio::sync::{broadcast, mpsc, watch};
use tokio_stream::{Stream, StreamExt, wrappers::ReceiverStream};

/// How long a stream goes on before its caller is verified once more, if nothing
/// else happens.
const RECHECK: Duration = Duration::from_secs(60);
/// How long a request may take to arrive after its headers, before its caller is
/// verified once more. A client can send the rest as late as it likes.
const ARRIVAL: Duration = Duration::from_secs(1);
/// The most that a client can send on one stream. All of it is held in memory,
/// because a client that sends slowly must not keep others from writing.
const MOST_COLLECTED: usize = 16 << 20;

type Mapping<F> = dyn Fn(&F) -> Result<Caller, Cause> + Send + Sync;

/// One revision of all that decides calls. `F` is the type of the facts that the
/// service's authenticators return.
pub struct Deployment<F> {
    pub policy: Policy,
    /// Says what verified facts come to. It has whatever the service has stored
    /// about its callers at this revision, and looks up nothing: the same facts
    /// always make the same caller. Nobody gets anything from a claim that it
    /// cannot read, and one that would limit the caller is an error. The call then
    /// fails as a fault of the service (§3.8).
    ///
    /// All that it goes by has to be in the JSON form of the facts, or belong to
    /// the revision, because that is how a client knows whether what it was told
    /// is still about the same caller.
    pub caller: Box<Mapping<F>>,
    pub revision: Revision,
}

/// What a deployment is for a running service.
struct Current<F> {
    engine: Engine,
    caller: Box<Mapping<F>>,
}

/// The part of a service that no deployment changes.
pub(crate) struct Program<A: Application> {
    pub app: A,
    pub api: &'static Api,
    pub clock: Clock,
    pub roster: Roster<A>,
    transactions: AtomicU64,
    is_over: AtomicBool,
}

impl<A: Application> Program<A> {
    pub fn transaction(&self) -> String {
        let number = self.transactions.fetch_add(1, Ordering::Relaxed);
        format!("transaction-{number}")
    }

    /// What a call has changed may not be kept after the server has ended.
    pub fn goes_on(&self) -> Result<(), Failure> {
        if self.is_over.load(Ordering::SeqCst) {
            return Err(Failure::Code(tonic::Code::Unavailable));
        }
        Ok(())
    }
}

/// The handlers of an API, with the decision before each of them. Both ports lead
/// here: they hand over the bytes of a request and who sent it, and everything
/// after that happens once.
pub struct Service<A: Application, F> {
    pub(crate) program: Program<A>,
    pub(crate) routes: Vec<Gateway<'static>>,
    current: RwLock<Option<Arc<Current<F>>>>,
    /// Names the resources that may have changed. Nothing stands for all of them.
    changes: broadcast::Sender<Option<Name>>,
    stopped: watch::Sender<bool>,
    pub(crate) deployed: watch::Sender<bool>,
}

impl<A: Application, F: Serialize + Send + Sync + 'static> Service<A, F> {
    /// Fails if the handlers do not fit the declarations. The service refuses every
    /// call until something is deployed.
    pub fn new(app: A, api: &'static Api, roster: Roster<A>, clock: Clock) -> Result<Self, Cause> {
        roster.check(api)?;
        Ok(Self {
            program: Program {
                app,
                api,
                clock,
                roster,
                transactions: AtomicU64::default(),
                is_over: AtomicBool::default(),
            },
            routes: api.routes()?,
            current: RwLock::default(),
            changes: broadcast::channel(1024).0,
            stopped: watch::channel(false).0,
            deployed: watch::channel(false).0,
        })
    }

    pub fn app(&self) -> &A {
        &self.program.app
    }

    fn engine(&self, policy: Policy, revision: Revision) -> Result<Engine, Cause> {
        Engine::new(
            self.program.api,
            policy,
            self.program.roster.handlers(),
            revision,
        )
    }

    /// Says whether a policy could be deployed and a caller then hold these grants,
    /// and puts nothing into force. With it a service finds the mistakes in what
    /// its mapping uses before anybody calls.
    pub fn check(&self, mut policy: Policy, grants: Vec<Grant>) -> Result<(), Cause> {
        let assign = |grant| Assignment {
            recipient: Recipient::Subject("trial".to_owned()),
            grant,
        };
        policy.bindings.extend(grants.into_iter().map(assign));
        self.engine(policy, Revision::new("trial", 1, 0)?).map(drop)
    }

    /// Puts a deployment into force, for all calls that begin after it and for
    /// every stream that is open. One that is not valid changes nothing. Publish
    /// one after the other, so that the newest one stays.
    pub fn deploy(&self, deployment: Deployment<F>) -> Result<(), Cause> {
        let current = Current {
            engine: self.engine(deployment.policy, deployment.revision)?,
            caller: deployment.caller,
        };
        let mut place = self.current.write().unwrap_or_else(PoisonError::into_inner);
        *place = Some(Arc::new(current));
        drop(place);
        self.deployed.send_replace(true);
        self.announce(None);
        Ok(())
    }

    /// The revision in force.
    pub fn revision(&self) -> Option<Revision> {
        self.current()
            .ok()
            .map(|current| current.engine.revision.clone())
    }

    /// The number of contexts that are kept for callers with the same rights.
    pub fn proofs(&self) -> usize {
        self.current().map_or(0, |current| current.engine.proofs())
    }

    /// Identifies all that a caller holds under the deployment in force, for tests
    /// of a mapping. Two callers with the same subject hold the same if these are
    /// equal. There is none for a caller with a rule that is reported to the
    /// operator at each call.
    pub fn rights(&self, caller: Caller) -> Result<Vec<String>, Failure> {
        let (identity, authority) = caller.split("rights").map_err(Failure::unclear)?;
        let now = (self.program.clock)();
        self.current()?.engine.rights(&identity, &authority, now)
    }

    fn current(&self) -> Result<Arc<Current<F>>, Failure> {
        let current = self.current.read().unwrap_or_else(PoisonError::into_inner);
        current
            .clone()
            .ok_or(Failure::Code(tonic::Code::Unavailable))
    }

    /// Tells every stream about it that a resource may have changed, which the
    /// service does by itself for what its own handlers report with
    /// [`Work::changes`]. Nothing stands for all resources.
    pub fn announce(&self, changed: Option<Name>) {
        // Nobody has to be listening.
        let _ = self.changes.send(changed);
    }

    /// Ends the open streams, which would never end by themselves.
    pub(crate) fn stop(&self) {
        self.stopped.send_replace(true);
    }

    /// Lets no call that still goes on have an effect. Its thread may wait for
    /// something, and could not be ended.
    pub(crate) fn cut_off(&self) {
        self.program.is_over.store(true, Ordering::SeqCst);
    }

    /// What the facts about somebody come to, in this moment.
    fn caller(
        &self,
        current: &Current<F>,
        visitor: &Visitor<F>,
    ) -> Result<(Identity, authz::server::Caller), Failure> {
        let caller = (current.caller)(&visitor.facts).map_err(Failure::Unclear)?;
        if caller.expiry <= (self.program.clock)() {
            return Err(Failure::unauthenticated("the credentials have ended"));
        }
        caller.split(&visitor.context).map_err(Failure::unclear)
    }

    /// Verifies somebody once more whose request has taken long to come.
    fn still(&self, visitor: Arc<Visitor<F>>) -> Result<Arc<Visitor<F>>, Failure> {
        let now = (self.program.clock)();
        let known = now.duration_since(visitor.since).unwrap_or_default();
        if known < ARRIVAL {
            Ok(visitor)
        } else {
            visitor.again(now)
        }
    }

    /// Answers a call with one request and one response. A port does not look at
    /// the request, whatever is wrong with it: who may not call at all is not told
    /// more than that (§4.3).
    pub(crate) async fn unary(
        self: &Arc<Self>,
        visitor: Arc<Visitor<F>>,
        call: EncodedCall,
    ) -> Result<Vec<u8>, Failure> {
        let service = Arc::clone(self);
        blocking(move || service.answer(visitor, call.as_call())).await
    }

    fn answer(&self, visitor: Arc<Visitor<F>>, call: Call<'_>) -> Result<Vec<u8>, Failure> {
        let visitor = self.still(visitor)?;
        let current = self.current()?;
        let (identity, authority) = self.caller(&current, &visitor)?;
        if call.rpc == CONTEXTS {
            let query = match call.encoding {
                Encoding::Protobuf => Query::decode_protobuf(call.body),
                Encoding::ProtoJson => Query::decode_protojson(call.body),
            };
            let query = query.map_err(|_| Failure::invalid_argument())?;
            let now = (self.program.clock)();
            let engine = &current.engine;
            let response = engine.contexts(&visitor.context, &identity, &authority, &query, now)?;
            return Ok(response.encode_protobuf());
        }
        let route = self.program.roster.route(call.rpc);
        let access = route.map_or(Access::Read, |route| route.access);
        let engine = &current.engine;
        let mut work = Work::new(&self.program, engine, &identity, &authority, access)?;
        let response = work.answer(call)?;
        for name in work.finish()? {
            self.announce(Some(name));
        }
        Ok(response)
    }

    /// Refuses a call of a method that is not there as any other that the caller
    /// may not make. The answer is the same for everybody.
    pub(crate) fn unknown(&self) -> Failure {
        let refused = || {
            let current = self.current()?;
            let nobody = Caller::new("nobody", UNIX_EPOCH).split("nobody");
            let (_, nobody) = nobody.map_err(Failure::fault)?;
            let call = Call::protobuf("", &[]);
            match current.engine.server.authorize(&nobody, call) {
                Err(status) => Ok(Failure::Refused(status)),
                Ok(_) => Err(Failure::fault("the crate admits what nobody has declared")),
            }
        };
        refused().unwrap_or_else(|failure| failure)
    }

    /// Answers a call with a stream. Nothing is sent before the call is admitted,
    /// and it is decided again before anything more is sent, for credentials that
    /// are verified once more.
    pub(crate) async fn follow(
        self: &Arc<Self>,
        visitor: Arc<Visitor<F>>,
        call: EncodedCall,
    ) -> Result<ReceiverStream<Result<Vec<u8>, Failure>>, Failure> {
        // From here on, no change is missed.
        let mut changes = self.changes.subscribe();
        let first = self.turn(None, visitor, call, true).await?;
        // A client that reads slowly gets the latest state, and not each one.
        let (send, receive) = mpsc::channel(1);
        let service = Arc::clone(self);
        tokio::spawn(async move {
            let mut stopped = service.stopped.subscribe();
            let end = tokio::select! {
                end = service.turns(first, &mut changes, &send) => end,
                _ = stopped.wait_for(|stopped| *stopped) => {
                    Err(Failure::Code(tonic::Code::Unavailable))
                }
                () = send.closed() => Ok(()),
            };
            if let Err(failure) = end {
                // The client can be gone by now.
                let _ = send.send(Err(failure)).await;
            }
        });
        Ok(ReceiverStream::new(receive))
    }

    async fn turns(
        self: &Arc<Self>,
        mut turn: Turned<A, F>,
        changes: &mut broadcast::Receiver<Option<Name>>,
        send: &mpsc::Sender<Result<Vec<u8>, Failure>>,
    ) -> Result<(), Failure> {
        loop {
            let about = turn.about.as_ref();
            let mut is_outdated = false;
            for message in turn.sent.messages {
                // A client that reads slowly can take long over what one turn has.
                let Ok(place) = send.reserve().await else {
                    return Ok(());
                };
                let has_changed = take_changes(changes, about);
                if has_changed || !self.still_counts(&turn.decided)? {
                    turn.decided = self.again(turn.decided).await?;
                }
                is_outdated |= has_changed;
                place.send(Ok(message));
            }
            if turn.sent.is_last {
                return Ok(());
            }
            let left = turn.decided.until.duration_since((self.program.clock)());
            let pause = tokio::time::sleep(left.unwrap_or_default());
            tokio::pin!(pause);
            while !is_outdated {
                is_outdated = tokio::select! {
                    () = &mut pause => true,
                    change = changes.recv() => match change {
                        Ok(changed) => concerns(about, changed.as_ref()),
                        // So many that some were left out is also a change.
                        Err(RecvError::Lagged(_)) => true,
                        Err(RecvError::Closed) => return Ok(()),
                    },
                }
            }
            // The next turn sees all that there were.
            take_changes(changes, about);
            let Decided { visitor, call, .. } = turn.decided;
            turn = self.turn(Some(turn.next), visitor, call, false).await?;
        }
    }

    async fn turn(
        self: &Arc<Self>,
        next: Option<Box<Turn<A>>>,
        visitor: Arc<Visitor<F>>,
        call: EncodedCall,
        is_first: bool,
    ) -> Result<Turned<A, F>, Failure> {
        let service = Arc::clone(self);
        blocking(move || {
            let Some(Perform::Follow(begin, about)) =
                (service.program.roster.route(&call.rpc)).map(|route| &route.perform)
            else {
                return Err(Failure::fault("a stream that nothing serves"));
            };
            let mut next = next.unwrap_or_else(|| begin());
            let ((sent, about), decided) =
                service.decided(visitor, call, is_first, |work, call| {
                    let (sent, selected) = work.turn(&mut *next, call)?;
                    Ok(((sent, about(work, call)?), selected))
                })?;
            Ok(Turned {
                sent,
                next,
                about,
                decided,
            })
        })
        .await
    }

    /// Whether what a stream sends now can go by its last decision.
    fn still_counts(&self, decided: &Decided<F>) -> Result<bool, Failure> {
        let is_current = Arc::ptr_eq(&decided.current, &self.current()?);
        Ok(is_current && (self.program.clock)() < decided.until)
    }

    /// Decides a stream again that has more to send of its last turn.
    async fn again(self: &Arc<Self>, last: Decided<F>) -> Result<Decided<F>, Failure> {
        let service = Arc::clone(self);
        blocking(move || {
            let allow = |work: &mut Work<'_, A>, call: Call<'_>| Ok(((), work.allow(call)?));
            let ((), decided) = service.decided(last.visitor, last.call, false, allow)?;
            if !last.selected.is_subset(&decided.selected) {
                // Nobody knows which messages are about the items that are hidden by
                // now. The client can begin again.
                return Err(Failure::Code(tonic::Code::Unavailable));
            }
            let selected = last.selected;
            Ok(Decided {
                selected,
                ..decided
            })
        })
        .await
    }

    /// Has something done that decides the call of a stream, for the caller and the
    /// deployment of this moment.
    fn decided<T>(
        &self,
        visitor: Arc<Visitor<F>>,
        call: EncodedCall,
        is_first: bool,
        act: impl FnOnce(&mut Work<'_, A>, Call<'_>) -> Result<(T, BTreeSet<String>), Failure>,
    ) -> Result<(T, Decided<F>), Failure> {
        let now = (self.program.clock)();
        let visitor = if is_first {
            self.still(visitor)?
        } else {
            visitor.again(now)?
        };
        let current = self.current()?;
        let (identity, authority) = self.caller(&current, &visitor)?;
        let (program, engine) = (&self.program, &current.engine);
        let mut work = Work::new(program, engine, &identity, &authority, Access::Read)?;
        let (result, selected) = act(&mut work, call.as_call())?;
        drop(work);
        let decided = Decided {
            visitor,
            call,
            current,
            selected,
            until: identity.expiry.min(now + RECHECK),
        };
        Ok((result, decided))
    }

    /// Answers a call whose client sends a stream. It is admitted before any of
    /// it is awaited, and again when all of it is there, because that can be long
    /// after.
    pub(crate) async fn collect(
        self: &Arc<Self>,
        visitor: Arc<Visitor<F>>,
        rpc: &str,
        mut messages: impl Stream<Item = Result<Bytes, Failure>> + Unpin,
    ) -> Result<Vec<u8>, Failure> {
        let (service, who, method) = (Arc::clone(self), Arc::clone(&visitor), rpc.to_owned());
        blocking(move || {
            let current = service.current()?;
            let (identity, authority) = service.caller(&current, &who)?;
            let engine = &current.engine;
            Work::new(
                &service.program,
                engine,
                &identity,
                &authority,
                Access::Read,
            )?
            .begin(&method)
        })
        .await?;
        let (mut received, mut size) = (Vec::new(), 0);
        let mut stopped = self.stopped.subscribe();
        loop {
            let message = tokio::select! {
                message = messages.next() => message,
                _ = stopped.wait_for(|stopped| *stopped) => {
                    return Err(Failure::Code(tonic::Code::Unavailable));
                }
            };
            let Some(message) = message.transpose()? else {
                break;
            };
            // An empty one takes some room as well.
            size += message.len() + size_of::<Bytes>();
            if size > MOST_COLLECTED {
                return Err(Failure::Code(tonic::Code::ResourceExhausted));
            }
            received.push(message);
        }
        let (service, method) = (Arc::clone(self), rpc.to_owned());
        blocking(move || {
            let visitor = visitor.again((service.program.clock)())?;
            let current = service.current()?;
            let (identity, authority) = service.caller(&current, &visitor)?;
            let program = &service.program;
            let engine = &current.engine;
            let mut work = Work::new(program, engine, &identity, &authority, Access::Write)?;
            let response = work.collect(&method, &received)?;
            for name in work.finish()? {
                service.announce(Some(name));
            }
            Ok(response)
        })
        .await
    }
}

/// A stream between two turns.
struct Turned<A: Application, F> {
    sent: Sent,
    next: Box<Turn<A>>,
    about: Option<Name>,
    decided: Decided<F>,
}

/// The last decision about a stream.
struct Decided<F> {
    visitor: Arc<Visitor<F>>,
    call: EncodedCall,
    current: Arc<Current<F>>,
    /// The items that the last turn was made from, if they are filtered.
    selected: BTreeSet<String>,
    /// When to decide again, if nothing happens before.
    until: SystemTime,
}

/// Whether a stream about one resource, or about all, goes by this change. One of
/// nothing in particular can be of everything.
fn concerns(about: Option<&Name>, changed: Option<&Name>) -> bool {
    match (about, changed) {
        (Some(about), Some(changed)) => about == changed || about.covers(changed),
        _ => true,
    }
}

/// Takes all changes that have been announced, and says whether a stream goes by
/// any of them.
fn take_changes(changes: &mut broadcast::Receiver<Option<Name>>, about: Option<&Name>) -> bool {
    let mut has_changed = false;
    loop {
        match changes.try_recv() {
            Ok(changed) => has_changed |= concerns(about, changed.as_ref()),
            Err(TryRecvError::Lagged(_)) => has_changed = true,
            Err(TryRecvError::Empty | TryRecvError::Closed) => return has_changed,
        }
    }
}

/// Runs what may wait, apart from the threads that serve the ports. A panic there
/// fails one call and no other.
pub(crate) async fn blocking<T: Send + 'static>(
    work: impl FnOnce() -> Result<T, Failure> + Send + 'static,
) -> Result<T, Failure> {
    tokio::task::spawn_blocking(work)
        .await
        .unwrap_or_else(|panicked| Err(Failure::fault(panicked)))
}
