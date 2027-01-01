//! `Clone`, `PartialEq`, `Debug` and `Display` of every public type, by the
//! path of the implementation.

use super::codec::{Dec, Enc, unexpected};
use super::objects::{Fresh, Objects, Own, Param, Ref};
use super::val::Val;
use authz::client::{
    ClientError, Delivery, Features, Receipt, RefreshAction, Rejection, Retention, Unavailable,
    Verdict,
};
use authz::context::{Context, ContextError, Group, KeySet, Kind, Profile, Response, Scope, Stamp};
use authz::descriptor::{
    AccessClass, Api, AuthzExtensions, Binding, Diagnostic, Disposition, Idempotency, MethodEffect,
    Module, ModuleRpc, PartialSuccess, Permission, Place, RegistrationError, Requirement, Resource,
    Standard, Target,
};
use authz::freshness::{FenceError, ReplicaState, Revision, SnapshotToken, SourceError, Timestamp};
use authz::policy::{
    Action, Alert, AlertKind, Assignment, Boundary, Ceiling, Change, Decision, ErrorPolicy,
    Evaluation, Fault, Grant, KeyPart, Limit, Membership, MethodPart, Policy, PolicyError,
    Recipient, ResourcePart, ResourceType, Role, ScopedCeiling, Selection, Selector, VisibleParent,
};
use authz::request::{Address, Check, Encoding, GatewayError, HttpMethod};
use authz::server::{
    Alias, Code, Demand, QueryError, ReportSpelling, Status, Visibility, cache::SharedProof,
};
use authz::{Atom, Name, NameError, Pattern, PatternError, Region, RegionError};
use std::fmt::{self, Write};

/// A writer that fails as told and keeps each write, as the translation's
/// formatter does. It succeeds once the answers run out.
struct Sink {
    answers: std::vec::IntoIter<bool>,
    writes: Vec<String>,
}

impl fmt::Write for Sink {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        self.writes.push(text.into());
        match self.answers.next() {
            Some(false) => Err(fmt::Error),
            _ => Ok(()),
        }
    }
}

fn format(
    answers: &Val,
    fresh: &mut Fresh,
    write: impl FnOnce(&mut Sink) -> fmt::Result,
) -> Result<Val, String> {
    let answers: Vec<bool> = super::objects::plain(answers)?;
    let mut sink = Sink {
        answers: answers.into_iter(),
        writes: Vec::new(),
    };
    let result = write(&mut sink).map_err(|_| ());
    Ok((result, sink.writes).enc(fresh))
}

/// Call the implementation of `Clone`, which for a `Copy` type can differ from
/// a copy.
pub fn cloned<T: Clone>(value: &T) -> T {
    value.clone()
}

/// A parameter seen through a reference.
trait Seen {
    type Value;
    fn seen(&self) -> &Self::Value;
}
impl<T> Seen for Own<T> {
    type Value = T;
    fn seen(&self) -> &T {
        &self.0
    }
}
impl<T> Seen for Ref<&T> {
    type Value = T;
    fn seen(&self) -> &T {
        self.0
    }
}

macro_rules! traits {
    ($($method:literal ($value:ident, $second:ident, $_objects:ident, $fresh:ident) => $run:block {
        $($name:literal: $kind:ident $type:ty,)*
    })*) => {
        /// Each trait function, and the types that have it.
        pub const IMPLS: &[(&str, &[&str])] = &[$(($method, &[$($name),*])),*];

        pub fn invoke(
            name: &str,
            args: &[Val],
            objects: &mut Objects,
            fresh: &mut Fresh,
        ) -> Result<Val, String> {
            $(if let Some(path) = name.strip_suffix($method) {
                let (first, rest) = args.split_first().ok_or("a trait function has a receiver")?;
                match path {
                    $($name => {
                        type Receiver<'a> = traits!(@kind $kind 'a $type);
                        let taken = <Receiver<'_> as Param>::take(first, objects)?;
                        let $second = match rest {
                            [] => Val::List(Vec::new()),
                            [second] => second.clone(),
                            _ => return unexpected("one argument", first),
                        };
                        let $_objects = &mut Objects::default();
                        let held = <Receiver<'_> as Param>::borrow(taken, objects)?;
                        let $value = held.seen();
                        let $fresh = fresh;
                        return $run;
                    })*
                    _ => {}
                }
            })*
            Err(format!("unknown function {name}"))
        }
    };
    (@kind Own $a:lifetime $type:ty) => { Own<$type> };
    (@kind Ref $a:lifetime $type:ty) => { Ref<&$a $type> };
}

/// The other side of a comparison.
fn other<T: Dec>(_: &T, value: &Val, objects: &mut Objects) -> Result<T, String> {
    T::dec(value, objects)
}

traits! {
    "::Clone::clone" (value, _second, _objects, fresh) => { Ok(Enc::enc(cloned(value), fresh)) } {
        "alias::Alias": Own Alias,
        "alias::Visibility": Own Visibility,
        "client::ClientError": Own ClientError,
        "client::Delivery": Own Delivery,
        "client::Features": Own Features,
        "client::Receipt": Own Receipt,
        "client::RefreshAction": Own RefreshAction,
        "client::Rejection": Own Rejection,
        "client::Retention": Own Retention,
        "client::Unavailable": Own Unavailable,
        "client::Verdict": Own Verdict,
        "context::Context": Own Context,
        "context::ContextError": Own ContextError,
        "context::Group": Own Group,
        "context::KeySet": Own KeySet,
        "context::Kind": Own Kind,
        "context::Profile": Own Profile,
        "context::Response": Own Response,
        "context::Scope": Own Scope,
        "context::Stamp": Own Stamp,
        "descriptor::AccessClass": Own AccessClass,
        "descriptor::Binding": Ref Binding,
        "descriptor::Disposition": Own Disposition,
        "descriptor::MethodEffect": Own MethodEffect,
        "descriptor::PartialSuccess": Own PartialSuccess,
        "descriptor::Permission": Ref Permission,
        "descriptor::RegistrationError": Own RegistrationError,
        "descriptor::Requirement": Ref Requirement,
        "descriptor::Resource": Ref Resource,
        "descriptor::Standard": Own Standard,
        "descriptor::Target": Own Target,
        "descriptor::extensions::AuthzExtensions": Own AuthzExtensions,
        "descriptor::register::diagnose::Diagnostic": Own Diagnostic,
        "descriptor::register::diagnose::Place": Own Place,
        "descriptor::register::module::Api": Own Api,
        "descriptor::register::module::Idempotency": Own Idempotency,
        "descriptor::register::module::Module": Own Module,
        "descriptor::register::module::ModuleRpc": Own ModuleRpc,
        "domain::Atom": Own Atom,
        "domain::Pattern": Own Pattern,
        "domain::PatternError": Own PatternError,
        "domain::Region": Own Region,
        "domain::RegionError": Own RegionError,
        "freshness::FenceError": Own FenceError,
        "freshness::ReplicaState": Own ReplicaState,
        "freshness::Revision": Own Revision,
        "freshness::SnapshotToken": Own SnapshotToken,
        "freshness::SourceError": Own SourceError,
        "freshness::Timestamp": Own Timestamp,
        "name::Name": Own Name,
        "name::NameError": Own NameError,
        "policy::Action": Own Action,
        "policy::Alert": Ref Alert,
        "policy::AlertKind": Own AlertKind,
        "policy::Ceiling": Own Ceiling,
        "policy::Decision": Own Decision,
        "policy::Effect": Own authz::policy::Effect,
        "policy::ErrorPolicy": Own ErrorPolicy,
        "policy::Evaluation": Ref Evaluation,
        "policy::Fault": Own Fault,
        "policy::Grant": Ref Grant,
        "policy::Limit": Own Limit,
        "policy::ResourceType": Own ResourceType,
        "policy::ScopedCeiling": Own ScopedCeiling,
        "policy::Selection": Own Selection,
        "policy::Selector": Own Selector,
        "policy::document::Assignment": Own Assignment,
        "policy::document::Boundary": Own Boundary,
        "policy::document::Membership": Own Membership,
        "policy::document::Policy": Own Policy,
        "policy::document::Recipient": Own Recipient,
        "policy::document::Role": Own Role,
        "policy::document::VisibleParent": Own VisibleParent,
        "policy::evolution::Change": Own Change,
        "policy::evolution::KeyPart": Own KeyPart,
        "policy::evolution::MethodPart": Own MethodPart,
        "policy::evolution::ResourcePart": Own ResourcePart,
        "policy::expand::PolicyError": Own PolicyError,
        "request::Address": Own Address,
        "request::Check": Ref Check,
        "request::Encoding": Own Encoding,
        "request::gateway::GatewayError": Own GatewayError,
        "request::gateway::HttpMethod": Own HttpMethod,
        "server::Code": Own Code,
        "server::Effect": Own authz::server::Effect,
        "server::Status": Ref Status,
        "server::cache::SharedProof": Ref SharedProof,
        "server::named::ReportSpelling": Ref ReportSpelling,
        "server::point::Demand": Ref Demand,
    }
    "::PartialEq::eq" (value, second, objects, fresh) => {
        Ok((*value == other(value, &second, objects)?).enc(fresh))
    } {
        "alias::Visibility": Own Visibility,
        "client::ClientError": Own ClientError,
        "client::Features": Own Features,
        "client::RefreshAction": Own RefreshAction,
        "client::Rejection": Own Rejection,
        "client::Retention": Own Retention,
        "client::Unavailable": Own Unavailable,
        "client::Verdict": Own Verdict,
        "context::ContextError": Own ContextError,
        "context::Kind": Own Kind,
        "context::Profile": Own Profile,
        "descriptor::AccessClass": Own AccessClass,
        "descriptor::MethodEffect": Own MethodEffect,
        "descriptor::PartialSuccess": Own PartialSuccess,
        "descriptor::RegistrationError": Own RegistrationError,
        "descriptor::Standard": Own Standard,
        "descriptor::register::diagnose::Diagnostic": Own Diagnostic,
        "descriptor::register::diagnose::Place": Own Place,
        "descriptor::register::module::Idempotency": Own Idempotency,
        "domain::PatternError": Own PatternError,
        "domain::RegionError": Own RegionError,
        "freshness::FenceError": Own FenceError,
        "freshness::ReplicaState": Own ReplicaState,
        "freshness::Revision": Own Revision,
        "freshness::SnapshotToken": Own SnapshotToken,
        "freshness::SourceError": Own SourceError,
        "freshness::Timestamp": Own Timestamp,
        "name::Name": Own Name,
        "name::NameError": Own NameError,
        "policy::AlertKind": Own AlertKind,
        "policy::Decision": Own Decision,
        "policy::Effect": Own authz::policy::Effect,
        "policy::ErrorPolicy": Own ErrorPolicy,
        "policy::Fault": Own Fault,
        "policy::evolution::Change": Own Change,
        "policy::evolution::KeyPart": Own KeyPart,
        "policy::evolution::MethodPart": Own MethodPart,
        "policy::evolution::ResourcePart": Own ResourcePart,
        "policy::expand::PolicyError": Own PolicyError,
        "request::Encoding": Own Encoding,
        "request::gateway::GatewayError": Own GatewayError,
        "request::gateway::HttpMethod": Own HttpMethod,
        "server::Code": Own Code,
    }
    "::Debug::fmt" (value, answers, _objects, fresh) => {
        format(&answers, fresh, |sink| write!(sink, "{value:?}"))
    } {
        "alias::Visibility": Own Visibility,
        "client::ClientError": Own ClientError,
        "client::Features": Own Features,
        "client::RefreshAction": Own RefreshAction,
        "client::Rejection": Own Rejection,
        "client::Retention": Own Retention,
        "client::Unavailable": Own Unavailable,
        "client::Verdict": Own Verdict,
        "context::ContextError": Own ContextError,
        "context::Kind": Own Kind,
        "context::Profile": Own Profile,
        "descriptor::AccessClass": Own AccessClass,
        "descriptor::MethodEffect": Own MethodEffect,
        "descriptor::PartialSuccess": Own PartialSuccess,
        "descriptor::RegistrationError": Own RegistrationError,
        "descriptor::Standard": Own Standard,
        "descriptor::register::diagnose::Diagnostic": Own Diagnostic,
        "descriptor::register::module::Idempotency": Own Idempotency,
        "domain::PatternError": Own PatternError,
        "domain::RegionError": Own RegionError,
        "freshness::FenceError": Own FenceError,
        "freshness::ReplicaState": Own ReplicaState,
        "freshness::SnapshotToken": Own SnapshotToken,
        "freshness::SourceError": Own SourceError,
        "name::Name": Own Name,
        "name::NameError": Own NameError,
        "policy::Alert": Ref Alert,
        "policy::AlertKind": Own AlertKind,
        "policy::Decision": Own Decision,
        "policy::Effect": Own authz::policy::Effect,
        "policy::ErrorPolicy": Own ErrorPolicy,
        "policy::Fault": Own Fault,
        "policy::evolution::Change": Own Change,
        "policy::evolution::KeyPart": Own KeyPart,
        "policy::evolution::MethodPart": Own MethodPart,
        "policy::evolution::ResourcePart": Own ResourcePart,
        "policy::expand::PolicyError": Own PolicyError,
        "request::Encoding": Own Encoding,
        "request::gateway::GatewayError": Own GatewayError,
        "request::gateway::HttpMethod": Own HttpMethod,
        "server::Code": Own Code,
        "server::QueryError": Own QueryError,
        "server::Status": Ref Status,
    }
    "::Display::fmt" (value, answers, _objects, fresh) => {
        format(&answers, fresh, |sink| write!(sink, "{value}"))
    } {
        "client::ClientError": Own ClientError,
        "client::Unavailable": Own Unavailable,
        "context::ContextError": Own ContextError,
        "descriptor::RegistrationError": Own RegistrationError,
        "descriptor::register::diagnose::Diagnostic": Own Diagnostic,
        "domain::PatternError": Own PatternError,
        "domain::RegionError": Own RegionError,
        "freshness::FenceError": Own FenceError,
        "freshness::SourceError": Own SourceError,
        "name::Name": Own Name,
        "name::NameError": Own NameError,
        "policy::Alert": Ref Alert,
        "policy::expand::PolicyError": Own PolicyError,
        "request::gateway::GatewayError": Own GatewayError,
        "server::QueryError": Own QueryError,
        "server::Status": Ref Status,
    }
}
