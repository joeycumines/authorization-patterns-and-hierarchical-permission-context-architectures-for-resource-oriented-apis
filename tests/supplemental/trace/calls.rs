//! Every public function of the crate, by the path its translation has.

use super::codec::{Body, Dec, Enc, unexpected};
use super::objects::{Fresh, Look, Objects, Own, Param, Ref, RefOption, plain};
use super::traits;
use super::val::{Val, con};
use authz::client::{
    Advice, AliasHint, Client, Delivery, Features, Receipt, Retention, RootSnapshot, Ticket,
};
use authz::context::{Profile, Projection, Query, Response, Snapshot};
use authz::descriptor::{AccessClass, AuthzExtensions, Catalog, Key, Method, Module, Permission};
use authz::freshness::{ReplicaState, Revision, SnapshotToken, Source, Timestamp};
use authz::policy::{
    Ceiling, Effect, ErrorPolicy, Evaluation, Facts, Fault, Grant, Policy, Role, ScopedCeiling,
    Selection, Selector,
};
use authz::request::{Call, EncodedCall, Encoding, Gateway, HttpMethod, Plan};
use authz::server::cache::{Reuse, SharedProof};
use authz::server::{
    Alias, Caller, CallerIdentity, Evidence, Handlers, NamedCall, Observation, Pending, Pin, Point,
    PointRead, QueryOutput, ReadCheck, Ready, ReportSpelling, ResolvedGrants, Server, Status, Step,
    descriptor_etag,
};
use authz::store::Store;
use authz::{Name, Pattern, Region};

/// The public types that only group borrowed arguments.
pub struct Request {
    rpc: String,
    encoding: Encoding,
    body: Vec<u8>,
}
impl Request {
    pub fn call(&self) -> Call<'_> {
        Call {
            rpc: &self.rpc,
            encoding: self.encoding,
            body: &self.body,
        }
    }

    fn encoded(self) -> EncodedCall {
        EncodedCall {
            rpc: self.rpc,
            encoding: self.encoding,
            body: self.body,
        }
    }
}
impl Dec for Request {
    fn dec(value: &Val, objects: &mut Objects) -> Result<Self, String> {
        if let Some([owned]) = value.args("request::EncodedCall::as_call") {
            return Self::dec(owned, objects);
        }
        let args = value.args("Call").or(value.args("EncodedCall"));
        let Some([rpc, encoding, body]) = args else {
            return unexpected("Call", value);
        };
        Ok(Self {
            rpc: Dec::dec(rpc, objects)?,
            encoding: Dec::dec(encoding, objects)?,
            body: Body::dec(body, objects)?.0,
        })
    }
}
impl Enc for Call<'_> {
    fn enc(self, fresh: &mut Fresh) -> Val {
        let Call {
            rpc,
            encoding,
            body,
        } = self;
        con(
            "Call",
            [rpc.enc(fresh), encoding.enc(fresh), body.enc(fresh)],
        )
    }
}

pub struct Identity(String, String);
impl Identity {
    fn get(&self) -> CallerIdentity<'_> {
        CallerIdentity {
            subject: &self.0,
            subject_context_id: &self.1,
        }
    }
}
impl Dec for Identity {
    fn dec(value: &Val, objects: &mut Objects) -> Result<Self, String> {
        match value.args("CallerIdentity") {
            Some([subject, context]) => Ok(Self(
                Dec::dec(subject, objects)?,
                Dec::dec(context, objects)?,
            )),
            _ => unexpected("CallerIdentity", value),
        }
    }
}

pub struct Held(String, Vec<SharedProof>, Timestamp);
impl Held {
    fn get(&self) -> Reuse<'_> {
        Reuse {
            claims_digest: &self.0,
            proofs: &self.1,
            now: self.2,
        }
    }
}
impl Dec for Held {
    fn dec(value: &Val, objects: &mut Objects) -> Result<Self, String> {
        match value.args("Reuse") {
            Some([digest, proofs, now]) => Ok(Self(
                Dec::dec(digest, objects)?,
                Dec::dec(proofs, objects)?,
                Dec::dec(now, objects)?,
            )),
            _ => unexpected("Reuse", value),
        }
    }
}

type Bytes = Body;
type Text = String;

macro_rules! calls {
    (
        owned { $($name:literal ($($arg:ident: $kind:ident $type:ty),* $(,)?) => $value:expr;)* }
        borrowed { $($look:literal ($($from:ident: $lkind:ident $of:ty),* $(,)?) => $part:expr;)* }
        updating {
            $($update:literal ($self:ident: $object:ty $(, $input:ident: $ikind:ident $itype:ty)* $(,)?)
                => $change:expr;)*
        }
        advice { $($advise:literal ($advice:ident $(, $extra:ident: $etype:ty)* $(,)?) => $advised:expr;)* }
    ) => {
        /// Run one call. Objects it makes go to `fresh`.
        pub fn invoke(
            name: &str,
            args: &[Val],
            objects: &mut Objects,
            fresh: &mut Fresh,
        ) -> Result<Val, String> {
            let count = || format!("{name} does not take {} arguments", args.len());
            // A closure keeps what one call holds out of the frame of all others.
            match name {
                $($name => (|| {
                    let [$($arg),*] = args else { return Err(count()) };
                    $(let $arg = <$kind<$type> as Param>::take($arg, objects)?;)*
                    let _objects = &*objects;
                    $(let $kind($arg) = <$kind<$type> as Param>::borrow($arg, _objects)?;)*
                    Ok(Enc::enc($value, fresh))
                })(),)*
                $($look => (|| {
                    let [$($from),*] = args else { return Err(count()) };
                    $(let $from = <$lkind<$of> as Param>::take($from, objects)?;)*
                    let _objects = &*objects;
                    $(let $lkind($from) = <$lkind<$of> as Param>::borrow($from, _objects)?;)*
                    Ok(Enc::enc($part, fresh))
                })(),)*
                $($update => (|| {
                    let [slot, $($input),*] = args else { return Err(count()) };
                    let mut $self = objects.take::<$object>(slot)?;
                    // An input that cannot be read leaves the object as it was.
                    $(let $input = <$ikind<$itype> as Param>::take($input, objects)?;)*
                    let _objects = &*objects;
                    $(let $ikind($input) = <$ikind<$itype> as Param>::borrow($input, _objects)?;)*
                    let value = Enc::enc($change, fresh);
                    objects.put(slot, $self)?;
                    Ok(value)
                })(),)*
                $($advise => (|| {
                    let [source, $($extra),*] = args else { return Err(count()) };
                    $(let $extra = plain::<$etype>($extra)?;)*
                    with_advice(source, objects, &mut |$advice| Enc::enc($advised, fresh))
                })(),)*
                _ => traits::invoke(name, args, objects, fresh),
            }
        }

        /// Calls that return a borrow.
        pub const BORROWED: &[&str] = &[$($look),*];
    };
}

/// Advice borrows a client, or a root snapshot that borrows a catalog.
fn with_advice(
    source: &Val,
    objects: &Objects,
    run: &mut dyn FnMut(Advice<'_>) -> Val,
) -> Result<Val, String> {
    if let Some([snapshot]) = source.args("client::RootSnapshot::advice") {
        return Ok(run(RootSnapshot::look(snapshot, objects)?.advice()));
    }
    if let Some([advice, maximum]) = source.args("client::Advice::with_profile") {
        let maximum = plain::<Profile>(maximum)?;
        return with_advice(advice, objects, &mut |advice| {
            run(advice.with_profile(maximum))
        });
    }
    if let Some([advice]) = source.args("client::Advice::Clone::clone") {
        return with_advice(advice, objects, &mut |advice| run(traits::cloned(&advice)));
    }
    Ok(run(Advice::look(source, objects)?))
}

calls! {
    owned {
        "name::Name::root" () => Name::root();
        "name::Name::parse" (path: Own Text) => Name::parse(&path);
        "name::Name::from_bytes" (bytes: Own Bytes) => Name::from_bytes(&bytes.0);
        "name::Name::FromStr::from_str" (path: Own Text) => path.parse::<Name>();
        "name::Name::covers" (name: Own Name, other: Own Name) => name.covers(&other);
        "name::Name::is_root" (name: Own Name) => name.is_root();
        "name::Name::as_str" (name: Own Name) => name.as_str();
        "name::Name::segments" (name: Own Name) => name.segments();
        "name::Name::into_string" (name: Own Name) => name.into_string();

        "domain::Pattern::parse" (text: Own Text) => Pattern::parse(&text);
        "domain::Pattern::FromStr::from_str" (text: Own Text) => text.parse::<Pattern>();
        "domain::Pattern::atoms" (pattern: Own Pattern) => pattern.atoms();
        "domain::Pattern::matches" (pattern: Own Pattern, name: Own Name) => pattern.matches(&name);
        "domain::Pattern::reaches" (pattern: Own Pattern, name: Own Name) => pattern.reaches(&name);
        "domain::Pattern::overlaps" (pattern: Own Pattern, other: Own Pattern) => {
            pattern.overlaps(&other)
        };
        "domain::Region::new" (scope: Own Name, holes: Own Vec<Name>) => Region::new(scope, holes);
        "domain::Region::scope" (region: Own Region) => region.scope();
        "domain::Region::holes" (region: Own Region) => region.holes();
        "domain::Region::covers" (region: Own Region, name: Own Name) => region.covers(&name);
        "domain::Region::intersects" (region: Own Region, pattern: Own Pattern) => {
            region.intersects(&pattern)
        };

        "freshness::Timestamp::new" (seconds: Own i64, nanos: Own u32) => {
            Timestamp::new(seconds, nanos)
        };
        "freshness::Timestamp::seconds" (time: Own Timestamp) => time.seconds();
        "freshness::Timestamp::nanos" (time: Own Timestamp) => time.nanos();
        "freshness::Timestamp::as_millis" (time: Own Timestamp) => time.as_millis();
        "freshness::Timestamp::earlier" (time: Own Timestamp, other: Own Timestamp) => {
            time.earlier(other)
        };
        "freshness::Timestamp::is_expired_at" (time: Own Timestamp, now: Own Timestamp) => {
            time.is_expired_at(now)
        };
        "freshness::SnapshotToken::new" (token: Own Text) => SnapshotToken::new(&token);
        "freshness::SnapshotToken::as_str" (token: Own SnapshotToken) => token.as_str();
        "freshness::SnapshotToken::is_new_to" (
            token: Own SnapshotToken, seen: Own Vec<SnapshotToken>
        ) => token.is_new_to(&seen);
        "freshness::Revision::new" (authority: Own Text, epoch: Own u64, counter: Own u64) => {
            Revision::new(&authority, epoch, counter)
        };
        "freshness::Revision::FromStr::from_str" (text: Own Text) => text.parse::<Revision>();
        "freshness::Revision::authority" (revision: Own Revision) => revision.authority();
        "freshness::Revision::epoch" (revision: Own Revision) => revision.epoch();
        "freshness::Revision::counter" (revision: Own Revision) => revision.counter();
        "freshness::Revision::to_token" (revision: Own Revision) => revision.to_token();
        "freshness::Source::current" (token: Own Text) => Source::current(&token);
        "freshness::Source::current_at" (token: Own Text, revision: Own Revision) => {
            Source::current_at(&token, revision)
        };
        "freshness::Source::replica" (
            revision: Own Revision, epoch: Own u64, state: Own ReplicaState
        ) => Source::replica(revision, epoch, state);
        "freshness::Source::revision" (source: Ref &Source) => source.revision();
        "freshness::Source::fence" (source: Ref &Source, floor: Own Option<Text>) => {
            source.fence(floor.as_deref())
        };
        "freshness::Source::accepts" (
            source: Ref &Source, floor: Own Option<Text>, sent: Own Text
        ) => source.accepts(floor.as_deref(), &sent);

        "context::Profile::negotiate" (profile: Own Profile, maximum: Own Profile) => {
            profile.negotiate(maximum)
        };
        "context::Snapshot::expires" (snapshot: Own Snapshot) => snapshot.expires();
        "context::Query::encode_protobuf" (query: Own Query) => query.encode_protobuf();
        "context::Query::encode_protojson" (query: Own Query) => query.encode_protojson();
        "context::Query::decode_protobuf" (body: Own Bytes) => Query::decode_protobuf(&body.0);
        "context::Query::decode_protojson" (body: Own Bytes) => Query::decode_protojson(&body.0);
        "context::Response::encode_protobuf" (response: Own Response) => response.encode_protobuf();
        "context::Response::encode_protojson" (response: Own Response) => {
            response.encode_protojson()
        };
        "context::Response::decode_protobuf" (body: Own Bytes) => {
            Response::decode_protobuf(&body.0)
        };
        "context::Response::decode_protojson" (body: Own Bytes) => {
            Response::decode_protojson(&body.0)
        };

        "descriptor::Catalog::interpret" (descriptors: Own Bytes, service: Own Text) => {
            Catalog::interpret(&descriptors.0, &service)
        };
        "descriptor::Catalog::interpret_with" (
            descriptors: Own Bytes, service: Own Text, extensions: Own AuthzExtensions
        ) => Catalog::interpret_with(&descriptors.0, &service, extensions);
        "descriptor::Catalog::diagnose" (
            descriptors: Own Bytes, service: Own Text, extensions: Own AuthzExtensions
        ) => Catalog::diagnose(&descriptors.0, &service, extensions);
        "descriptor::register::module::Module::read" (
            descriptors: Own Bytes, extensions: Own Option<AuthzExtensions>, files: Own Vec<Text>
        ) => Module::read(&descriptors.0, extensions, &files);
        "descriptor::extensions::AuthzExtensions::find" (
            descriptors: Own Bytes, package: Own Text
        ) => AuthzExtensions::find(&descriptors.0, &package);
        "descriptor::Catalog::is_resource" (catalog: Ref &Catalog, name: Own Name) => {
            catalog.is_resource(&name)
        };
        "descriptor::Catalog::is_collection" (catalog: Ref &Catalog, name: Own Name) => {
            catalog.is_collection(&name)
        };
        "descriptor::Catalog::validate_selectors" (
            catalog: Ref &Catalog, selectors: Own Vec<Selector>
        ) => catalog.validate_selectors(&selectors);
        "descriptor::Catalog::expand_role" (catalog: Ref &Catalog, role: Own Role) => {
            catalog.expand_role(&role)
        };
        "descriptor::Catalog::capability_diff" (
            catalog: Ref &Catalog, previous: RefOption &Catalog, roles: Own Vec<Role>
        ) => catalog.capability_diff(previous, &roles);
        "descriptor::Catalog::offer_from_root" (
            catalog: Ref &Catalog, response: Own Response, call: Own Request,
            ceiling: Own Ceiling, now: Own Timestamp
        ) => catalog.offer_from_root(&response, call.call(), &ceiling, now);
        "descriptor::Key::reaches" (key: Ref &Key, name: Own Name) => key.reaches(&name);
        "descriptor::Method::availability" (method: Ref &Method, ceiling: Own Ceiling) => {
            method.availability(&ceiling)
        };
        "server::etag::descriptor_etag" (catalog: Ref &Catalog) => descriptor_etag(catalog);

        "policy::Facts::unknown" () => Facts::unknown();
        "policy::Selector::class" (resource: Own Text, class: Own AccessClass) => {
            Selector::class(&resource, class)
        };
        "policy::Selector::operation" (resource: Own Text, operation: Own Text) => {
            Selector::operation(&resource, &operation)
        };
        "policy::Selector::selects" (
            selector: Own Selector, permission: Ref &Permission, effect: Own Effect
        ) => selector.selects(permission, effect);
        "policy::Ceiling::permits" (ceiling: Own Ceiling, permission: Ref &Permission) => {
            ceiling.permits(permission)
        };
        "policy::Ceiling::read_only" (ceiling: Own Ceiling) => ceiling.read_only();
        "policy::Ceiling::validate" (ceiling: Own Ceiling) => ceiling.validate();
        "policy::Grant::permit" (scope: Own Name, selection: Own Selection) => {
            Grant::permit(scope, selection)
        };
        "policy::Grant::forbid" (scope: Own Name, selection: Own Selection) => {
            Grant::forbid(scope, selection)
        };
        "policy::Grant::when" (grant: Own Grant, predicate: Own Text) => grant.when(&predicate);
        "policy::Grant::fallible" (grant: Own Grant) => grant.fallible();
        "policy::Grant::private" (grant: Own Grant) => grant.private();
        "policy::Grant::with_ceiling" (grant: Own Grant, ceiling: Own Ceiling) => {
            grant.with_ceiling(ceiling)
        };
        "policy::document::Policy::new" () => Policy::new();
        "policy::document::Policy::Default::default" () => Policy::default();
        "policy::document::Policy::assign_subject" (
            policy: Own Policy, subject: Own Text, grant: Own Grant
        ) => {
            let mut policy = policy;
            policy.assign_subject(&subject, grant);
            policy
        };
        "policy::document::Role::new" (name: Own Text, selectors: Own Vec<Selector>) => {
            Role::new(&name, selectors)
        };

        "request::Call::protobuf" (rpc: Own Text, body: Own Bytes) => {
            Call::protobuf(&rpc, &body.0)
        };
        "request::Call::proto_json" (rpc: Own Text, body: Own Bytes) => {
            Call::proto_json(&rpc, &body.0)
        };
        "request::Call::Clone::clone" (call: Own Request) => traits::cloned(&call.call());
        "request::Call::to_encoded" (call: Own Request) => call.call().to_encoded();
        "request::EncodedCall::Clone::clone" (call: Own Request) => traits::cloned(&call.encoded());
        "request::EncodedCall::as_call" (call: Own Request) => call.encoded().as_call();
        "request::gateway::Gateway::normalize" (
            gateway: Ref Gateway<'_>, verb: Own HttpMethod, target: Own Text, body: Own Bytes,
            headers: Own Vec<(Text, Text)>
        ) => gateway.normalize(verb, &target, &body.0, &headers);

        "store::Store::new" (catalog: Own Catalog, policy: Own Policy, projection: Own Projection) => {
            Store::new(catalog, policy, projection)
        };
        "store::Store::revision" (store: Ref &Store) => store.revision();

        "server::Caller::new" (identity: Own Identity) => Caller::new(identity.get());
        "server::Caller::with_ceiling" (caller: Own Caller, ceiling: Own Ceiling) => {
            caller.with_ceiling(ceiling)
        };
        "server::Caller::with_scoped_ceilings" (caller: Own Caller, sites: Own Vec<ScopedCeiling>) => {
            caller.with_scoped_ceilings(sites)
        };
        "server::Caller::with_grants" (caller: Own Caller, grants: Own ResolvedGrants) => {
            caller.with_grants(grants)
        };
        "server::Handlers::none" () => Handlers::none();
        "server::Server::new" (catalog: Own Catalog, policy: Own Policy) => {
            Server::new(catalog, policy)
        };
        "server::Server::register" (
            store: Own Store, handlers: Own Handlers, errors: Own ErrorPolicy
        ) => Server::register(store, handlers, errors);
        "server::Server::with_error_domain" (server: Own Server, domain: Own Text) => {
            server.with_error_domain(&domain)
        };
        "server::Server::domain" (server: Ref &Server) => server.domain();
        "server::Server::descriptor_etag" (server: Ref &Server) => server.descriptor_etag();
        "server::Server::manifest" (server: Ref &Server) => server.manifest();
        "server::Server::authorize" (
            server: Ref &Server, caller: Ref &Caller, call: Own Request
        ) => server.authorize(caller, call.call());
        "server::Server::query_permission_contexts" (
            server: Ref &Server, caller: Ref &Caller, query: Own Query, snapshot: Own Snapshot
        ) => server.query_permission_contexts(caller, &query, &snapshot);
        "server::Pin::authorize" (pin: Ref Pin<'_>, call: Own Request) => {
            pin.authorize(call.call())
        };
        "server::Pin::authorize_with_aliases" (
            pin: Ref Pin<'_>, call: Own Request, aliases: Own Vec<Alias>
        ) => pin.authorize_with_aliases(call.call(), &aliases);
        "server::Pin::authorize_in_phases" (
            pin: Ref Pin<'_>, call: Own Request, aliases: Own Vec<Alias>
        ) => pin.authorize_in_phases(call.call(), &aliases);
        "server::Pin::resolve_batch" (
            pin: Ref Pin<'_>, pending: Own Pending, revision: Own Text, aliases: Own Vec<Alias>
        ) => pin.resolve_batch(pending, &revision, &aliases);
        "server::named::NamedCall::texts" (call: Ref NamedCall<'_>, path: Own Text) => {
            call.texts(&path)
        };
        "server::named::ReportSpelling::PartialEq::eq" (
            one: Ref &ReportSpelling, other: Ref &ReportSpelling
        ) => one == other;
        "server::Pin::check_served_read" (pin: Ref Pin<'_>, name: Own Name) => {
            pin.check_served_read(&name)
        };
        "server::Pin::may_report_missing" (pin: Ref Pin<'_>, name: Own Name) => {
            pin.may_report_missing(&name)
        };
        "server::Pin::query_permission_contexts" (
            pin: Ref Pin<'_>, query: Own Query, snapshot: Own Snapshot
        ) => pin.query_permission_contexts(&query, &snapshot);
        "server::Pin::query_with_aliases" (
            pin: Ref Pin<'_>, query: Own Query, snapshot: Own Snapshot, aliases: Own Vec<Alias>
        ) => pin.query_with_aliases(&query, &snapshot, &aliases);
        "server::Pin::check" (pin: Ref Pin<'_>, key: Own Text, target: Own Option<Name>) => {
            pin.check(&key, target.as_ref())
        };
        "server::Pin::cache_keys" (
            pin: Ref Pin<'_>, query: Own Query, snapshot: Own Snapshot, aliases: Own Vec<Alias>,
            digest: Own Text
        ) => pin.cache_keys(&query, &snapshot, &aliases, &digest);
        "server::Pin::query_with_proofs" (
            pin: Ref Pin<'_>, query: Own Query, snapshot: Own Snapshot, aliases: Own Vec<Alias>,
            held: Own Held
        ) => pin.query_with_proofs(&query, &snapshot, &aliases, held.get());
        "server::QueryOutput::shared_proofs" (output: Ref &QueryOutput) => output.shared_proofs();
        "server::QueryOutput::into_parts" (output: Own QueryOutput) => output.into_parts();
        "server::point::PointRead::finish" (read: Own PointRead, seen: Own Observation) => {
            read.finish(seen)
        };
        "server::point::ReadCheck::finish" (read: Own ReadCheck, seen: Own Observation) => {
            read.finish(seen)
        };
        "server::flow::Pending::demand_for" (pending: Ref &Pending, target: Own Name) => {
            pending.demand_for(&target)
        };
        "server::flow::Pending::resume" (pending: Own Pending, evidence: Own Evidence) => {
            pending.resume(evidence)
        };
        "server::flow::Pending::deny" (pending: Own Pending) => pending.deny();
        "server::flow::Pending::unavailable" (pending: Own Pending) => pending.unavailable();
        "server::flow::Step::require_ready" (step: Own Step) => step.require_ready();
        "server::flow::Ready::effect_of" (ready: Ref &Ready, request: Own usize) => {
            ready.effect_of(request)
        };

        "server::Status::invalid_argument" (domain: Own Text) => Status::invalid_argument(&domain);
        "server::Status::not_found" (domain: Own Text) => Status::not_found(&domain);
        "server::Status::already_exists" (domain: Own Text) => Status::already_exists(&domain);
        "server::Status::failed_precondition" (domain: Own Text) => {
            Status::failed_precondition(&domain)
        };
        "server::Status::aborted" (domain: Own Text) => Status::aborted(&domain);
        "server::Status::unimplemented" (domain: Own Text) => Status::unimplemented(&domain);
        "server::Status::unavailable" (domain: Own Text) => Status::unavailable(&domain);
        "server::Status::wire_eq" (status: Ref &Status, other: Ref &Status) => {
            status.wire_eq(other)
        };

        "client::Client::new" (catalog: Own Catalog, session: Own Text, retention: Own Retention) => {
            Client::new(catalog, &session, retention)
        };
        "client::Client::from_descriptors" (
            descriptors: Own Bytes, service: Own Text, extensions: Own AuthzExtensions,
            features: Own Features, session: Own Text, retention: Own Retention
        ) => Client::from_descriptors(
            &descriptors.0, &service, extensions, features, &session, retention,
        );
        "client::Client::with_etag" (client: Own Client, etag: Own Text) => client.with_etag(&etag);
        "client::Client::subject_context" (client: Ref &Client) => client.subject_context();
        "client::Client::loaded_etag" (client: Ref &Client) => client.loaded_etag();
        "client::Receipt::accepted" (receipt: Own Receipt) => receipt.accepted();
        "client::Receipt::discarded_contexts" (receipt: Own Receipt) => receipt.discarded_contexts();
        "client::Receipt::refresh" (receipt: Own Receipt) => receipt.refresh();
    }

    borrowed {
        "request::gateway::Gateway::new" (
            catalog: Ref &Catalog, rpc: Own Text, verb: Own HttpMethod, template: Own Text,
            body: Own Option<Text>
        ) => Gateway::new(catalog, &rpc, verb, &template, body.as_deref());
        "descriptor::Catalog::root_snapshot" (
            catalog: Ref &Catalog, response: Own Response, etag: Own Option<Text>, now: Own Timestamp
        ) => catalog.root_snapshot(&response, etag.as_deref(), now);
        "server::flow::Step::alerts" (step: Ref Step) => step.alerts();
        "server::point::Point::alerts" (point: Ref Point) => point.alerts();
        "descriptor::Catalog::method" (catalog: Ref &Catalog, rpc: Own Text) => catalog.method(&rpc);
        "descriptor::Catalog::key" (catalog: Ref &Catalog, name: Own Text) => catalog.key(&name);
        "request::Plan::item_checks" (plan: Ref &Plan, item: Own usize) => plan.item_checks(item);
        "request::Plan::item_target" (plan: Ref &Plan, item: Own usize) => plan.item_target(item);
        "server::Server::pin" (server: Ref &Server, caller: Ref &Caller, revision: Own Text) => {
            server.pin(caller, &revision)
        };
        "server::Pin::named_call" (pin: Ref Pin<'_>, call: Own Request) => {
            pin.named_call(call.call())
        };
        "descriptor::Catalog::manifest" (catalog: Ref &Catalog) => catalog.manifest();
        "descriptor::Catalog::service_symbol" (catalog: Ref &Catalog) => catalog.service_symbol();
        "descriptor::Catalog::api_service" (catalog: Ref &Catalog) => catalog.api_service();
        "descriptor::Catalog::resources" (catalog: Ref &Catalog) => catalog.resources();
        "descriptor::Catalog::methods" (catalog: Ref &Catalog) => catalog.methods();
        "descriptor::Catalog::keys" (catalog: Ref &Catalog) => catalog.keys();
        "server::Server::store" (server: Ref &Server) => server.store();
        "store::Store::catalog" (store: Ref &Store) => store.catalog();
        "store::Store::policy" (store: Ref &Store) => store.policy();
        "client::Client::catalog" (client: Ref &Client) => client.catalog();
        "server::flow::Ready::plan" (ready: Ref &Ready) => ready.plan();
        "server::flow::Pending::plan" (pending: Ref &Pending) => pending.plan();
        "server::point::PointRead::demand" (read: Ref &PointRead) => read.demand();
        "server::point::ReadCheck::demand" (read: Ref &ReadCheck) => read.demand();
        "server::flow::Pending::obligation" (pending: Ref &Pending) => pending.obligation();
        "server::flow::Pending::batch_failures" (pending: Ref &Pending) => pending.batch_failures();
        "server::flow::Ready::failed_requests" (ready: Ref &Ready) => ready.failed_requests();
        "server::Status::failed_requests" (status: Ref &Status) => status.failed_requests().as_slice();
        "request::Plan::checks" (plan: Ref &Plan) => plan.checks();
    }

    updating {
        "policy::Facts::predicate_result" (facts: Facts, name: Own Text, value: Own bool) => {
            facts.predicate_result(&name, value)
        };
        "policy::Facts::evaluation_result" (
            facts: Facts, grant: Ref &Evaluation, result: Own Fault
        ) => facts.evaluation_result(grant, result);
        "store::Store::replace" (store: Store, policy: Own Policy) => store.replace(policy);
        "server::Server::replace_policy" (server: Server, policy: Own Policy) => {
            server.replace_policy(policy)
        };
        "client::Client::dispatch_root" (client: Client) => client.dispatch_root();
        "client::Client::dispatch" (client: Client, anchors: Own Vec<Name>, maximum: Own Profile) => {
            client.dispatch(anchors, maximum)
        };
        "client::Client::invalidate" (client: Client) => client.invalidate();
        "client::Client::evict_expired" (client: Client, now: Own Timestamp) => {
            client.evict_expired(now)
        };
        "client::Client::retain_slots" (client: Client, max_slots: Own usize) => {
            client.retain_slots(max_slots)
        };
        "client::Client::sign_in" (client: Client, session: Own Text) => client.sign_in(&session);
        "client::Client::refresh_catalog" (client: Client, catalog: Own Catalog, etag: Own Text) => {
            client.refresh_catalog(catalog, &etag)
        };
        "client::Client::refresh_descriptors" (
            client: Client, descriptors: Own Bytes, service: Own Text,
            extensions: Own AuthzExtensions, features: Own Features, etag: Own Text
        ) => client.refresh_descriptors(&descriptors.0, &service, extensions, features, &etag);
        "client::Client::receive_malformed" (client: Client, ticket: Own Ticket) => {
            client.receive_malformed(ticket)
        };
        "client::Client::finish" (
            client: Client, ticket: Own Ticket, delivery: Own Delivery, now: Own Timestamp
        ) => client.finish(ticket, delivery, now);
        "client::Client::receive" (
            client: Client, ticket: Own Ticket, response: Own Response, now: Own Timestamp
        ) => client.receive(ticket, &response, now);
    }

    advice {
        "client::Advice::Clone::clone" (advice) => traits::cloned(&advice);
        "client::Advice::offer" (advice, call: Request, ceiling: Ceiling) => {
            advice.offer(call.call(), &ceiling)
        };
        "client::Advice::offer_with_aliases" (
            advice, call: Request, ceiling: Ceiling, aliases: Vec<AliasHint>
        ) => advice.offer_with_aliases(call.call(), &ceiling, &aliases);
        "client::Advice::usable_methods_at" (advice, scope: Name, ceiling: Ceiling) => {
            advice.usable_methods_at(&scope, &ceiling)
        };
        "client::Advice::discover" (advice, ceiling: Ceiling) => advice.discover(&ceiling);
        "client::Advice::allowed_keys" (advice, target: Name) => advice.allowed_keys(&target);
    }
}
