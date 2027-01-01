use crate::api::CONTEXTS;
use crate::{Access, Api, Application, Failure, Work};
use authz::descriptor::Disposition;
use authz::request::Call;
use authz::server::{Handlers, PolicyOutcome, Ready, Status};
use authz::{Name, Pattern};
use bytes::Bytes;
use prost::Message;
use std::ops::ControlFlow;

type Result<T, E = Failure> = std::result::Result<T, E>;

type One<A> = dyn Fn(&mut Work<'_, A>, Call<'_>, &Ready) -> Result<Vec<u8>> + Send + Sync;
type Many<A> = dyn Fn(&mut Work<'_, A>, &[Bytes]) -> Result<Vec<u8>> + Send + Sync;
/// Begins a stream. Each stream has a state of its own.
type Begin<A> = dyn Fn() -> Box<Turn<A>> + Send + Sync;
pub(crate) type Turn<A> = dyn FnMut(&mut Work<'_, A>, Call<'_>, &Ready) -> Result<Sent> + Send;
type About<A> = dyn Fn(&Work<'_, A>, Call<'_>) -> Result<Option<Name>> + Send + Sync;
type Names<A> = dyn Fn(&mut Work<'_, A>, Call<'_>, New<'_>) -> Result<Name> + Send + Sync;
type Finds<A> = dyn Fn(&mut Work<'_, A>, Call<'_>, &[Pattern]) -> Result<Vec<Name>> + Send + Sync;
type Fails<A> = dyn Fn(&mut Work<'_, A>, Call<'_>, &[Option<Status>]) -> Result<Vec<(usize, Status)>>
    + Send
    + Sync;
type Records<A> = dyn Fn(&mut Work<'_, A>, &Status) -> Result<Vec<u8>> + Send + Sync;

/// Something that a call creates or moves, and that has no name yet.
#[derive(Clone, Copy)]
pub struct New<'a> {
    pub parent: &'a Name,
    /// The ID that the request has, or "".
    pub id: &'a str,
    /// Which item of a batch creates it, by its place in the request.
    pub item: Option<usize>,
}

/// Finds all that a filtered method could return.
pub type Finder<A, M> = fn(&mut Work<'_, A>, M, &[Pattern]) -> Result<Vec<Name>>;
/// Finds the items of a batch that fail although they are allowed.
pub type Checker<A, M> = fn(&mut Work<'_, A>, M, &[Option<Status>]) -> Result<Vec<(usize, Status)>>;

/// Decides in the service's own code who may call a method.
pub type NamedPolicy<A> = fn(&mut Work<'_, A>, Call<'_>) -> Result<PolicyOutcome>;

/// What one turn of a stream sends.
pub(crate) struct Sent {
    pub messages: Vec<Vec<u8>>,
    pub is_last: bool,
}

pub(crate) enum Perform<A: Application> {
    /// One request and one response.
    One(Box<One<A>>),
    /// All that a client has sent on a stream.
    Many(Box<Many<A>>),
    /// A stream to the client, and the resource that it is about.
    Follow(Box<Begin<A>>, Box<About<A>>),
}

pub(crate) enum Items<A: Application> {
    /// All that the [`Application`] has.
    All,
    Found(Box<Finds<A>>),
}

/// How one method of the API is served: its handler, and what else it can do
/// for a decision. A handler runs once its call is admitted, in the transaction
/// that the call was decided in. What it changes is kept if it succeeds.
pub struct Route<A: Application> {
    pub(crate) rpc: &'static str,
    pub(crate) access: Access,
    pub(crate) resolves: bool,
    pub(crate) names: Option<Box<Names<A>>>,
    pub(crate) items: Option<Items<A>>,
    pub(crate) fails: Option<Box<Fails<A>>>,
    pub(crate) records: Option<Box<Records<A>>>,
    pub(crate) guard: Option<NamedPolicy<A>>,
    pub(crate) perform: Perform<A>,
}

/// Everything that a server has to have for its API.
pub struct Roster<A: Application> {
    pub routes: Vec<Route<A>>,
    /// The policies that the declarations name.
    pub policies: Vec<(&'static str, NamedPolicy<A>)>,
}

impl<A: Application> Route<A> {
    /// The full name of the method, as in "library.v1.LibraryService/GetBook".
    pub fn rpc(&self) -> &'static str {
        self.rpc
    }

    fn new(rpc: &'static str, access: Access, perform: Perform<A>) -> Self {
        Self {
            rpc,
            access,
            resolves: false,
            names: None,
            items: None,
            fails: None,
            records: None,
            guard: None,
            perform,
        }
    }

    fn unary<M, R, H>(rpc: &'static str, access: Access, handler: H) -> Self
    where
        M: Message + Default + 'static,
        R: Message + 'static,
        H: Fn(&mut Work<'_, A>, M, &Ready) -> Result<R> + Send + Sync + 'static,
    {
        let perform = move |work: &mut Work<'_, A>, call: Call<'_>, ready: &Ready| {
            let request = work.decode(call)?;
            Ok(handler(work, request, ready)?.encode_to_vec())
        };
        Self::new(rpc, access, Perform::One(Box::new(perform)))
    }

    /// A method that changes nothing.
    pub fn read<M, R, H>(rpc: &'static str, handler: H) -> Self
    where
        M: Message + Default + 'static,
        R: Message + 'static,
        H: Fn(&mut Work<'_, A>, M, &Ready) -> Result<R> + Send + Sync + 'static,
    {
        Self::unary(rpc, Access::Read, handler)
    }

    /// A method that changes something.
    pub fn write<M, R, H>(rpc: &'static str, handler: H) -> Self
    where
        M: Message + Default + 'static,
        R: Message + 'static,
        H: Fn(&mut Work<'_, A>, M, &Ready) -> Result<R> + Send + Sync + 'static,
    {
        Self::unary(rpc, Access::Write, handler)
    }

    /// A method whose client sends a stream. Its messages have their effect
    /// together, once the last of them is there.
    ///
    /// The named policy of the method admits the call as it begins, and again when
    /// the messages are there. Each message is for the handler to decide, with
    /// [`Work::run`] or [`Work::admit`].
    pub fn collect<M, R, H>(rpc: &'static str, handler: H) -> Self
    where
        M: Message + Default + 'static,
        R: Message + 'static,
        H: Fn(&mut Work<'_, A>, Vec<M>) -> Result<R> + Send + Sync + 'static,
    {
        let perform = move |work: &mut Work<'_, A>, messages: &[Bytes]| {
            let messages = messages.iter().map(|message| M::decode(message.clone()));
            let messages = messages.collect::<Result<_, _>>();
            let messages = messages.map_err(|_| Failure::invalid_argument())?;
            Ok(handler(work, messages)?.encode_to_vec())
        };
        Self::new(rpc, Access::Write, Perform::Many(Box::new(perform)))
    }

    /// A method whose server sends a stream. It goes in turns: at each, the call is
    /// decided anew, and the handler returns what there is to send since the turn
    /// before. `S` is what it has to remember for that. With
    /// [`ControlFlow::Break`] the stream ends.
    ///
    /// The next turn comes after a change of the resource that the stream is
    /// `about`, or of something below it. There is also one after each deployment
    /// and at least one in a minute, so that a stream ends when its caller loses
    /// the right to it. About `None` is about every change.
    ///
    /// What a turn returns is sent as the client reads it. The call is decided again
    /// before a message that leaves after such a change, and the stream ends with
    /// `UNAVAILABLE` if an item is hidden by then that the turn was made from. One
    /// message can already be on its way.
    pub fn follow<M, R, S, H>(rpc: &'static str, about: fn(&M) -> Option<&str>, handler: H) -> Self
    where
        M: Message + Default + 'static,
        R: Message + 'static,
        S: Default + Send + 'static,
        H: Fn(&mut Work<'_, A>, M, &Ready, &mut S) -> Result<ControlFlow<Vec<R>, Vec<R>>>
            + Clone
            + Send
            + Sync
            + 'static,
    {
        let begin = move || -> Box<Turn<A>> {
            let (handler, mut state) = (handler.clone(), S::default());
            Box::new(move |work, call, ready| {
                let request = work.decode(call)?;
                let (messages, is_last) = match handler(work, request, ready, &mut state)? {
                    ControlFlow::Continue(messages) => (messages, false),
                    ControlFlow::Break(messages) => (messages, true),
                };
                let messages = messages.iter().map(Message::encode_to_vec).collect();
                Ok(Sent { messages, is_last })
            })
        };
        let about = move |work: &Work<'_, A>, call: Call<'_>| {
            let request = work.decode(call)?;
            Ok(about(&request).map(str::parse).transpose()?)
        };
        let perform = Perform::Follow(Box::new(begin), Box::new(about));
        Self::new(rpc, Access::Read, perform)
    }

    /// Chooses the name of what the method creates. It is asked after everything
    /// else about the call is allowed. The handler takes the name from
    /// [`Work::chosen`], or from [`Work::chosen_for`] for an item of a batch.
    #[must_use]
    pub fn naming<M: Message + Default + 'static>(
        mut self,
        choose: fn(&mut Work<'_, A>, M, New<'_>) -> Result<Name>,
    ) -> Self {
        self.names = Some(Box::new(move |work, call, new| {
            let request = work.decode(call)?;
            choose(work, request, new)
        }));
        self
    }

    /// A Search (AIP-132) that returns only what the caller may see. The crate is
    /// given every resource that the method is about, and the handler makes its
    /// pages from [`Ready::selected`].
    #[must_use]
    pub fn filtered(mut self) -> Self {
        self.items = Some(Items::All);
        self
    }

    /// The same, for a handler that can find fewer: all that the method could
    /// return, before pages are made.
    #[must_use]
    pub fn finding<M: Message + Default + 'static>(mut self, find: Finder<A, M>) -> Self {
        self.items = Some(Items::Found(Box::new(move |work, call, patterns| {
            let request = work.decode(call)?;
            find(work, request, patterns)
        })));
        self
    }

    /// A Get that takes a name with "-" in it (AIP-159). The handler finds the one
    /// that it stands for in [`Ready::effects`].
    #[must_use]
    pub fn resolving(mut self) -> Self {
        self.resolves = true;
        self
    }

    /// Finds the items of a partial batch that will fail although they are
    /// allowed. Those that are refused already have their status.
    #[must_use]
    pub fn failing<M: Message + Default + 'static>(mut self, fail: Checker<A, M>) -> Self {
        self.fails = Some(Box::new(move |work, call, before| {
            let request = work.decode(call)?;
            fail(work, request, before)
        }));
        self
    }

    /// Makes a response of a batch in which every item has failed. An operation
    /// fails then, and not the call that began it (AIP-233). Nothing of it stays
    /// if the request was only to be tried out.
    #[must_use]
    pub fn recording<R: Message + 'static>(
        mut self,
        record: fn(&mut Work<'_, A>, &Status) -> Result<R>,
    ) -> Self {
        self.records = Some(Box::new(move |work, status| {
            Ok(record(work, status)?.encode_to_vec())
        }));
        self
    }

    /// Protects a method that the API does not declare, such as one of a service
    /// that somebody else has defined. Every other method says by its declaration
    /// what protects it.
    #[must_use]
    pub fn guarded(mut self, policy: NamedPolicy<A>) -> Self {
        self.guard = Some(policy);
        self
    }
}

impl<A: Application> Roster<A> {
    pub(crate) fn route(&self, rpc: &str) -> Option<&Route<A>> {
        self.routes.iter().find(|route| route.rpc == rpc)
    }

    /// What the crate has to know about the routes.
    pub(crate) fn handlers(&self) -> Handlers {
        let of = |has: fn(&Route<A>) -> bool| {
            let routes = self.routes.iter().filter(|route| has(route));
            routes.map(|route| route.rpc.to_owned()).collect()
        };
        let policies = self.policies.iter().map(|(name, _)| (*name).to_owned());
        Handlers {
            deployment: of(|route| route.guard.is_some()),
            policies: policies.collect(),
            item_filters: of(|route| route.items.is_some()),
            wildcard_gets: of(|route| route.resolves),
            partial_batches: of(|route| route.fails.is_some()),
            predicates: A::PREDICATES
                .iter()
                .map(|name| (*name).to_owned())
                .collect(),
        }
    }

    /// Fails unless every method that is declared has exactly one route of the
    /// right shape, and every route a method.
    pub(crate) fn check(&self, api: &Api) -> Result<(), String> {
        for (i, route) in self.routes.iter().enumerate() {
            let rpc = route.rpc;
            let Some(method) = api.method(rpc).filter(|_| rpc != CONTEXTS) else {
                return Err(format!("{rpc} is served and not declared"));
            };
            if self.routes[..i].iter().any(|other| other.rpc == rpc) {
                return Err(format!("{rpc} is served twice"));
            }
            let fits = match (method.is_client_streaming(), method.is_server_streaming()) {
                (false, false) => matches!(route.perform, Perform::One(_)),
                (false, true) => matches!(route.perform, Perform::Follow(..)),
                (true, false) => matches!(route.perform, Perform::Many(_)),
                (true, true) => {
                    return Err(format!(
                        "{rpc} has streams both ways, which cannot be served"
                    ));
                }
            };
            if !fits {
                return Err(format!("{rpc} is not served as it is declared"));
            }
        }
        for method in api.catalog().methods() {
            let (rpc, route) = (method.rpc(), self.route(method.rpc()));
            match (method.disposition(), route) {
                (Disposition::Unimplemented, None) => {}
                (Disposition::Unimplemented, Some(_)) => {
                    return Err(format!("{rpc} is declared as unimplemented and served"));
                }
                (_, None) => return Err(format!("{rpc} is declared and not served")),
                (Disposition::Undeclared, Some(route)) if route.guard.is_none() => {
                    return Err(format!(
                        "nothing protects {rpc}, which the API does not declare"
                    ));
                }
                (Disposition::Undeclared, Some(_)) => {}
                (_, Some(route)) if route.guard.is_some() => {
                    return Err(format!(
                        "{rpc} has a declaration, and another policy as well"
                    ));
                }
                _ => {}
            }
        }
        Ok(())
    }
}
