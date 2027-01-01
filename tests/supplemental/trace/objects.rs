//! Objects with private state. A call refers to an owned one by its slot and
//! to a borrowed one by the call that borrows it.

use super::calls::invoke;
use super::codec::{Body, Dec, Enc, unexpected};
use super::val::{Val, con};
use authz::client::{Advice, Client, Coverage, RootSnapshot, Ticket, UsableMethod};
use authz::context::Response;
use authz::descriptor::{
    Address, Batch, Binding, Catalog, Key, Method, Permission, Requirement, Resource, WriteField,
};
use authz::freshness::{Source, Timestamp};
use authz::policy::{Alert, Evaluation, Facts, Grant};
use authz::request::{Check, Gateway, HttpMethod, Plan, WriteSelection};
use authz::server::cache::SharedProof;
use authz::server::{
    Caller, Demand, NamedCall, Pending, Pin, Point, PointRead, QueryOutput, ReadCheck, Ready,
    ReportSpelling, ServedRead, Server, Status, Step,
};
use authz::store::Store;

/// The live objects of a trace. Rust moves an argument out of its slot, so a
/// slot can be empty.
#[derive(Default)]
pub struct Objects(Vec<Option<Obj>>);

/// Objects that the current call creates.
pub struct Fresh {
    base: usize,
    objects: Vec<Obj>,
    /// Only what an object shows is written. An object within a view, or in
    /// the result of a call that borrows, gets no slot.
    pub shows: bool,
}

impl Fresh {
    pub fn after(base: usize) -> Self {
        Self {
            base,
            objects: Vec::new(),
            shows: false,
        }
    }

    pub fn is_empty(&self) -> bool {
        self.objects.is_empty()
    }

    fn hold(&mut self, object: Obj) -> Val {
        self.objects.push(object);
        Val::Slot(self.base + self.objects.len() - 1)
    }
}

impl Objects {
    /// The slot that the next object gets.
    pub fn next(&self) -> usize {
        self.0.len()
    }

    pub fn add(&mut self, fresh: Fresh) {
        self.0.extend(fresh.objects.into_iter().map(Some));
    }

    fn slot(value: &Val) -> Option<usize> {
        match value {
            Val::Slot(slot) | Val::Update(slot) => Some(*slot),
            _ => None,
        }
    }

    fn entry(&mut self, value: &Val) -> Result<&mut Option<Obj>, String> {
        match Self::slot(value).and_then(|slot| self.0.get_mut(slot)) {
            Some(entry) => Ok(entry),
            None => unexpected("an object", value),
        }
    }

    pub fn get<T: Object>(&self, slot: usize) -> Option<&T> {
        T::of(self.0.get(slot)?.as_ref()?)
    }

    pub fn take<T: Object>(&mut self, value: &Val) -> Result<T, String> {
        let object = if let Val::Con(name, args) = value {
            // A call that makes the object.
            let mut fresh = Fresh::after(self.next());
            let base = fresh.base;
            let made = invoke(name, args, self, &mut fresh)?;
            made.slot()
                .and_then(|slot| fresh.objects.into_iter().nth(slot - base))
        } else {
            // One of another type stays where it is.
            self.entry(value)?.take_if(|object| T::of(object).is_some())
        };
        object
            .and_then(T::from)
            .map_or_else(|| unexpected(T::NAME, value), Ok)
    }

    pub fn put<T: Object>(&mut self, value: &Val, object: T) -> Result<(), String> {
        *self.entry(value)? = Some(object.into());
        Ok(())
    }
}

/// An object with a slot.
pub trait Object: Sized + Into<Obj> {
    const NAME: &'static str;
    fn from(object: Obj) -> Option<Self>;
    fn of(object: &Obj) -> Option<&Self>;
}

/// An argument that a call borrows.
pub trait Look<'a>: Sized {
    fn look(value: &Val, objects: &'a Objects) -> Result<Self, String>;
}

macro_rules! view {
    ($type:ident [$($accessor:ident),*]) => {
        impl Enc for &$type {
            fn enc(self, fresh: &mut Fresh) -> Val {
                con(stringify!($type), vec![$(self.$accessor().enc(fresh)),*])
            }
        }
    };
}

macro_rules! objects {
    (
        slot { $($slot:ident),* $(,)? }
        moved { $($moved:ident [$($a:ident),* $(,)?]),* $(,)? }
        cloned { $($cloned:ident [$($b:ident),* $(,)?]),* $(,)? }
        view { $($view:ident [$($c:ident),* $(,)?]),* $(,)? }
    ) => {
        /// Types that a result shows through these accessors.
        #[allow(dead_code, reason = "only the fuzz crate checks the roster")]
        pub const VIEWS: &[(&str, &[&str])] = &[
            $((stringify!($moved), &[$(stringify!($a)),*]),)*
            $((stringify!($cloned), &[$(stringify!($b)),*]),)*
            $((stringify!($view), &[$(stringify!($c)),*]),)*
            ("Pin", &["alerts", "revision"]),
            (
                "RootSnapshot",
                &["accepted", "refresh", "discarded_contexts", "descriptor_etag", "advice"],
            ),
        ];

        pub enum Obj {
            $($slot($slot),)* $($moved($moved),)* $($cloned($cloned),)*
        }
        $(objects!(@object $slot);)* $(objects!(@object $moved);)* $(objects!(@object $cloned);)*
        $(
            impl Enc for $slot {
                fn enc(self, fresh: &mut Fresh) -> Val {
                    if fresh.shows {
                        return (&self).enc(fresh);
                    }
                    fresh.hold(self.into())
                }
            }
            impl Enc for &$slot {
                fn enc(self, _: &mut Fresh) -> Val {
                    con("_", [])
                }
            }
            objects!(@take $slot);
        )*
        $(view!($moved [$($a),*]); objects!(@both $moved); objects!(@take $moved);)*
        $(
            view!($cloned [$($b),*]);
            objects!(@both $cloned);
            impl Dec for $cloned {
                fn dec(value: &Val, objects: &mut Objects) -> Result<Self, String> {
                    match Objects::slot(value).and_then(|slot| objects.get::<Self>(slot)) {
                        Some(object) => Ok(object.clone()),
                        None => objects.take(value),
                    }
                }
            }
        )*
        $(
            view!($view [$($c),*]);
            impl Enc for $view {
                fn enc(self, fresh: &mut Fresh) -> Val {
                    (&self).enc(fresh)
                }
            }
        )*
    };
    (@both $type:ident) => {
        impl Enc for $type {
            fn enc(self, fresh: &mut Fresh) -> Val {
                let shows = std::mem::replace(&mut fresh.shows, true);
                let view = (&self).enc(fresh);
                fresh.shows = shows;
                if shows {
                    return view;
                }
                con("new", [fresh.hold(self.into()), view])
            }
        }
    };
    (@take $type:ident) => {
        impl Dec for $type {
            fn dec(value: &Val, objects: &mut Objects) -> Result<Self, String> {
                objects.take(value)
            }
        }
    };
    (@object $type:ident) => {
        impl From<$type> for Obj {
            fn from(object: $type) -> Self {
                Self::$type(object)
            }
        }
        impl Object for $type {
            const NAME: &'static str = stringify!($type);
            fn from(object: Obj) -> Option<Self> {
                match object {
                    Obj::$type(object) => Some(object),
                    _ => None,
                }
            }
            fn of(object: &Obj) -> Option<&Self> {
                match object {
                    Obj::$type(object) => Some(object),
                    _ => None,
                }
            }
        }
    };
}

objects! {
    slot { Catalog, Source, Facts, Store, Caller, Server, Client, Ticket }
    moved {
        QueryOutput [response, alerts],
        PointRead [demand, revision],
        ReadCheck [demand, revision],
        Pending [
            obligation, revision, subject_context, alerts, plan, selected_parents, predicates,
            batch_failures,
        ],
        Ready [effects, failed_requests, alerts, plan, selected, list_parent],
    }
    cloned {
        Grant [scope, effect, selection],
        Status [code, message, reason, domain, permission, resource, alerts, failed_requests],
        Demand [target, predicates, evaluations],
        SharedProof [key, expires],
        ReportSpelling [as_str],
    }
    view {
        Permission [key, resource_type, operation, class, is_explicit_grant_only],
        Binding [target, patterns, is_per_item, wildcard_variables],
        Requirement [permission, binding, condition],
        WriteField [name, child, is_collection, is_writable, oneof, guard],
        Address [operation, resource_type, binding],
        Batch [items_field, parent, hoisted_fields, partial_success],
        Method [
            rpc, input_type, disposition, effect, requirements, address, batch, item_filter,
            is_server_streaming, writable_fields,
        ],
        Resource [resource_type, plural, patterns],
        Key [permission, patterns],
        Alert [kind, key, scope],
        Evaluation [scope, predicate, effect, keys],
        Check [permission, target, address, supplied, reported_key, is_indirect],
        WriteSelection [item, body, populated, masks, upsert, replaces, fields],
        Plan [checks, target, writes, item_count, validate_only, allow_missing, batch_mask],
        Coverage [key, regions],
        UsableMethod [rpc, requirements],
    }
}

impl Enc for Pin<'_> {
    fn enc(self, fresh: &mut Fresh) -> Val {
        con(
            "Pin",
            [self.alerts().enc(fresh), self.revision().enc(fresh)],
        )
    }
}
impl Enc for Gateway<'_> {
    fn enc(self, _: &mut Fresh) -> Val {
        con("_", [])
    }
}
impl Enc for Advice<'_> {
    fn enc(self, _: &mut Fresh) -> Val {
        con("Advice", [])
    }
}
impl Enc for RootSnapshot<'_> {
    fn enc(self, fresh: &mut Fresh) -> Val {
        con(
            "RootSnapshot",
            [
                self.accepted().enc(fresh),
                self.refresh().enc(fresh),
                self.discarded_contexts().enc(fresh),
                self.descriptor_etag().enc(fresh),
                self.advice().enc(fresh),
            ],
        )
    }
}
impl Enc for NamedCall<'_> {
    fn enc(self, _: &mut Fresh) -> Val {
        con("NamedCall", [])
    }
}
impl Enc for ServedRead {
    fn enc(self, fresh: &mut Fresh) -> Val {
        match self {
            ServedRead::Readable => con("Readable", []),
            ServedRead::Hidden => con("Hidden", []),
            ServedRead::NeedsFacts(read) => con("NeedsFacts", [read.enc(fresh)]),
        }
    }
}
impl Enc for Step {
    fn enc(self, fresh: &mut Fresh) -> Val {
        match self {
            Step::Ready(ready) => con("Ready", [ready.enc(fresh)]),
            Step::Pending(pending) => con("Pending", [pending.enc(fresh)]),
        }
    }
}
impl Enc for Point {
    fn enc(self, fresh: &mut Fresh) -> Val {
        match self {
            Point::UnknownKey { alerts, .. } => con("UnknownKey", [alerts.enc(fresh)]),
            Point::Denied(status) => con("Denied", [status.enc(fresh)]),
            Point::Allowed { alerts, .. } => con("Allowed", [alerts.enc(fresh)]),
            Point::NeedsFacts(read) => con("NeedsFacts", [read.enc(fresh)]),
        }
    }
}

impl Dec for Step {
    fn dec(value: &Val, objects: &mut Objects) -> Result<Self, String> {
        match (value.args("Ready"), value.args("Pending")) {
            (Some([ready]), _) => Ok(Step::Ready(Dec::dec(ready, objects)?)),
            (_, Some([pending])) => Ok(Step::Pending(Dec::dec(pending, objects)?)),
            _ => unexpected("Step", value),
        }
    }
}

/// Decode a value that holds no object.
pub fn plain<T: Dec>(value: &Val) -> Result<T, String> {
    T::dec(value, &mut Objects::default())
}

/// The object in a slot, or one that the call `value` borrows.
fn held<'a, T: Object>(
    value: &Val,
    objects: &'a Objects,
    borrowed: impl FnOnce(&str, &[Val]) -> Result<Option<&'a T>, String>,
) -> Result<&'a T, String> {
    let found = match value {
        Val::Con(name, args) => borrowed(name, args)?,
        _ => Objects::slot(value).and_then(|slot| objects.get(slot)),
    };
    found.map_or_else(|| unexpected(T::NAME, value), Ok)
}

macro_rules! held {
    ($($type:ident { $($name:literal($owner:ident) => $borrow:expr),* $(,)? })*) => {$(
        impl<'a> Look<'a> for &'a $type {
            fn look(value: &Val, objects: &'a Objects) -> Result<Self, String> {
                held(value, objects, |_name, _args| {
                    $(if let ($name, [owner]) = (_name, _args) {
                        let $owner = Look::look(owner, objects)?;
                        return Ok($borrow);
                    })*
                    Ok(None)
                })
            }
        }
    )*};
}

held! {
    Client {}
    Server {}
    Store { "server::Server::store"(server) => Some(Server::store(server)) }
    Caller {}
    Source {}
    Facts {}
    Ready {}
    Pending {}
    QueryOutput {}
    SharedProof {}
    PointRead {}
    ReadCheck {}
    ReportSpelling {}
    Grant {}
    Status {}
    Demand {
        "server::point::PointRead::demand"(read) => Some(PointRead::demand(read)),
        "server::point::ReadCheck::demand"(read) => Some(ReadCheck::demand(read)),
    }
    Catalog {
        "client::Client::catalog"(client) => Some(Client::catalog(client)),
        "store::Store::catalog"(store) => Some(Store::catalog(store)),
    }
}

/// `(at (f owner) index)`: an element of a borrowed list.
fn element(value: &Val) -> Option<(&str, &[Val], usize)> {
    match value.args("at")? {
        [Val::Con(name, args), Val::Num(index)] => {
            Some((name, args, usize::try_from(*index).ok()?))
        }
        _ => None,
    }
}

macro_rules! parts {
    ($($type:ident {
        list { $($list:literal($owner:ident) => $items:expr),* $(,)? }
        one { $($one:literal($whole:ident) => $part:expr),* $(,)? }
    })*) => {$(
        impl<'a> Look<'a> for &'a $type {
            fn look(value: &Val, objects: &'a Objects) -> Result<Self, String> {
                let mut found = None;
                match element(value) {
                    $(Some(($list, [owner], index)) => {
                        let $owner = Look::look(owner, objects)?;
                        found = <[$type]>::get($items, index);
                    })*
                    _ => {}
                }
                match value {
                    $(Val::Con(name, args) if name == $one && args.len() == 1 => {
                        let $whole = Look::look(&args[0], objects)?;
                        found = $part;
                    })*
                    _ => {}
                }
                found.map_or_else(|| unexpected(stringify!($type), value), Ok)
            }
        }
    )*};
}

parts! {
    Method {
        list { "descriptor::Catalog::methods"(catalog) => Catalog::methods(catalog) }
        one {}
    }
    Key {
        list { "descriptor::Catalog::keys"(catalog) => Catalog::keys(catalog) }
        one {}
    }
    Resource {
        list { "descriptor::Catalog::resources"(catalog) => Catalog::resources(catalog) }
        one {}
    }
    Requirement {
        list { "descriptor::Method::requirements"(method) => Method::requirements(method) }
        one {}
    }
    Permission {
        list {}
        one {
            "request::Check::permission"(check) => Some(Check::permission(check)),
            "descriptor::Key::permission"(key) => Some(Key::permission(key)),
            "descriptor::Requirement::permission"(requirement) => {
                Some(Requirement::permission(requirement))
            },
            "descriptor::Method::item_filter"(method) => Method::item_filter(method),
        }
    }
    Binding {
        list {}
        one {
            "descriptor::Requirement::binding"(requirement) => {
                Some(Requirement::binding(requirement))
            },
        }
    }
    Check {
        list { "request::Plan::checks"(plan) => Plan::checks(plan) }
        one {}
    }
    Alert {
        list {
            "server::Status::alerts"(status) => Status::alerts(status),
            "server::flow::Ready::alerts"(ready) => Ready::alerts(ready),
            "server::flow::Pending::alerts"(pending) => Pending::alerts(pending),
            "server::QueryOutput::alerts"(output) => QueryOutput::alerts(output),
        }
        one {}
    }
    Evaluation {
        list { "server::point::Demand::evaluations"(demand) => Demand::evaluations(demand) }
        one {}
    }
    Plan {
        list {}
        one {
            "server::flow::Ready::plan"(ready) => Ready::plan(ready),
            "server::flow::Pending::plan"(pending) => Pending::plan(pending),
        }
    }
}

/// A view that a call makes from the owners it borrows.
macro_rules! made {
    ($($type:ident { $($name:literal($($arg:ident: $kind:ident $of:ty),*) => $make:expr),* $(,)? })*) => {$(
        impl<'a> Look<'a> for $type<'a> {
            fn look(value: &Val, objects: &'a Objects) -> Result<Self, String> {
                let made = match value {
                    $(Val::Con(name, args) if name == $name => {
                        let [$($arg),*] = args.as_slice() else {
                            return unexpected(stringify!($type), value);
                        };
                        $(let $arg = made!(@$kind $of, $arg, objects);)*
                        $make
                    })*
                    _ => None,
                };
                made.map_or_else(|| unexpected(stringify!($type), value), Ok)
            }
        }
    )*};
    (@look $of:ty, $arg:ident, $objects:ident) => { <$of as Look<'a>>::look($arg, $objects)? };
    (@own $of:ty, $arg:ident, $objects:ident) => { plain::<$of>($arg)? };
}

made! {
    Pin {
        "server::Server::pin"(server: look &'a Server, caller: look &'a Caller, revision: own String)
            => server.pin(caller, &revision).ok(),
    }
    NamedCall {
        "server::Pin::named_call"(pin: look Pin<'a>, call: own super::calls::Request)
            => pin.named_call(call.call()).ok(),
    }
    RootSnapshot {
        "descriptor::Catalog::root_snapshot"(
            catalog: look &'a Catalog, response: own Response, etag: own Option<String>,
            now: own Timestamp
        ) => Some(catalog.root_snapshot(&response, etag.as_deref(), now)),
    }
    Advice {
        "client::Client::at"(client: look &'a Client, now: own Timestamp) => Some(client.at(now)),
        "client::Advice::with_profile"(
            advice: look Advice<'a>, maximum: own authz::context::Profile
        ) => Some(advice.with_profile(maximum)),
    }
    Gateway {
        "request::gateway::Gateway::new"(
            catalog: look &'a Catalog, rpc: own String, verb: own HttpMethod,
            template: own String, body: own Option<String>
        ) => Gateway::new(catalog, &rpc, verb, &template, body.as_deref()).ok(),
    }
}

/// Results that a pin computes for the call around it.
macro_rules! computed {
    ($($type:ident: $name:literal($pin:ident, $first:ident: $a:ty, $second:ident: $b:ty) => $make:expr;)*) => {$(
        impl Look<'_> for $type {
            fn look(value: &Val, objects: &Objects) -> Result<Self, String> {
                let Some([pin, first, second]) = value.args($name) else {
                    return unexpected(stringify!($type), value);
                };
                let $pin = Pin::look(pin, objects)?;
                let $first = plain::<$a>(first)?;
                let $second = plain::<$b>(second)?;
                $make.map_or_else(|| unexpected(stringify!($type), value), Ok)
            }
        }
    )*};
}

computed! {
    Point: "server::Pin::check"(pin, key: String, target: Option<authz::Name>) => {
        Some(pin.check(&key, target.as_ref()))
    };
    Step: "server::Pin::authorize_with_aliases"(
        pin, call: super::calls::Request, aliases: Vec<authz::server::Alias>
    ) => pin.authorize_with_aliases(call.call(), &aliases).ok();
}

/// One parameter of a call. Owned arguments leave their slots before any
/// borrow starts, whatever their order.
pub trait Param<'a>: Sized {
    type Taken;
    fn take(value: &Val, objects: &mut Objects) -> Result<Self::Taken, String>;
    fn borrow(taken: Self::Taken, objects: &'a Objects) -> Result<Self, String>;
}

pub struct Own<T>(pub T);
impl<T: Dec> Param<'_> for Own<T> {
    type Taken = T;
    fn take(value: &Val, objects: &mut Objects) -> Result<T, String> {
        T::dec(value, objects)
    }
    fn borrow(taken: T, _: &Objects) -> Result<Self, String> {
        Ok(Self(taken))
    }
}

pub struct Ref<T>(pub T);
impl<'a, T: Look<'a>> Param<'a> for Ref<T> {
    type Taken = Val;
    fn take(value: &Val, _: &mut Objects) -> Result<Val, String> {
        Ok(value.clone())
    }
    fn borrow(value: Val, objects: &'a Objects) -> Result<Self, String> {
        T::look(&value, objects).map(Self)
    }
}

/// An object that stays where it is, if there is one.
pub struct RefOption<T>(pub Option<T>);
impl<'a, T: Look<'a>> Param<'a> for RefOption<T> {
    type Taken = Val;
    fn take(value: &Val, _: &mut Objects) -> Result<Val, String> {
        Ok(value.clone())
    }
    fn borrow(value: Val, objects: &'a Objects) -> Result<Self, String> {
        match (value.args("some"), value.args("none")) {
            (Some([held]), _) => Ok(Self(Some(T::look(held, objects)?))),
            (_, Some([])) => Ok(Self(None)),
            _ => unexpected("an option", &value),
        }
    }
}

impl From<Body> for Vec<u8> {
    fn from(body: Body) -> Self {
        body.0
    }
}
