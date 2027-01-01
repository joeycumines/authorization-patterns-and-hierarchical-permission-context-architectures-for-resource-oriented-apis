//! The transitions that each world can make. A run may make no other, and
//! the kept inputs together must make them all.
//!
//! A pattern stands for every combination of its parts, as in `{a,b}/{c,d}`.

use std::collections::BTreeSet;

pub struct Transitions {
    /// All that the parts of a state, an operation and an outcome can form.
    pub all: &'static [&'static str],
    /// The ones that cannot happen, with what rules them out. A `*` stands
    /// for any one part.
    pub never: &'static [(&'static str, &'static str)],
    /// The ones that can happen but that the kept inputs need not make, with
    /// the reason.
    pub optional: &'static [(&'static str, &'static str)],
}

/// The alternatives of one part.
fn alternatives(part: &str) -> Vec<&str> {
    match part
        .strip_prefix('{')
        .and_then(|part| part.strip_suffix('}'))
    {
        Some(list) => list.split(',').collect(),
        None => vec![part],
    }
}

fn combinations(pattern: &str) -> Vec<String> {
    pattern.split('/').fold(vec![String::new()], |begun, part| {
        let next = alternatives(part);
        begun
            .iter()
            .flat_map(|start| next.iter().map(move |part| join(start, part)))
            .collect()
    })
}

fn join(start: &str, part: &str) -> String {
    if start.is_empty() {
        part.into()
    } else {
        format!("{start}/{part}")
    }
}

fn matches(pattern: &str, transition: &str) -> bool {
    let (pattern, parts) = (pattern.split('/'), transition.split('/'));
    pattern.clone().count() == parts.clone().count()
        && pattern
            .zip(parts)
            .all(|(pattern, part)| pattern == "*" || alternatives(pattern).contains(&part))
}

fn is_among(list: &[(&str, &str)], transition: &str) -> bool {
    list.iter().any(|(pattern, _)| matches(pattern, transition))
}

impl Transitions {
    /// The ones that the kept inputs must make.
    #[allow(dead_code, reason = "only the fuzz crate counts transitions")]
    pub fn expected(&self) -> BTreeSet<String> {
        let all = self.all.iter().flat_map(|pattern| combinations(pattern));
        all.filter(|one| !is_among(self.never, one) && !is_among(self.optional, one))
            .collect()
    }

    /// Whether a run may make this one.
    pub fn allows(&self, transition: &str) -> bool {
        is_among(self.optional, transition)
            || !is_among(self.never, transition)
                && self.all.iter().any(|pattern| matches(pattern, transition))
    }
}

/// The parts that several worlds share.
macro_rules! codes {
    () => {
        "PermissionDenied,InvalidArgument,NotFound,AlreadyExists,Unimplemented,Unavailable,\
        FailedPrecondition,Aborted,ServerFault"
    };
}
macro_rules! obligations {
    () => {
        "Read,Resolve,FilterParents,FilterItems,Destination,PartialBatch,HandlerPolicy,DeploymentPolicy"
    };
}
macro_rules! verdicts {
    () => {
        "Allow,DenyPolicy,DenyCeiling,Conditional,Unloaded,Defer"
    };
}
macro_rules! registration {
    () => {
        "TooLarge,TooManyFields,TooDeep,MalformedDescriptor,InvalidUtf8,InvalidMetamodel,\
        UnsupportedProto2,UnsupportedEdition,InvalidFeature,InvalidIdentifier,DuplicateSymbol,\
        InvalidImport,UnresolvedType,InvalidField,DuplicateOption,MissingService,\
        InvalidServiceName,InvalidResource,InvalidPattern,ConflictingPatterns,ConflictingPlural,\
        MissingDeclaration,AmbiguousDeclaration,InvalidMethodShape,InvalidReference,\
        InvalidExtension,InvalidWildcard,ConflictingPermission,TooManyResources,\
        TooManyPatterns,ConflictingResource"
    };
}
macro_rules! policy_errors {
    () => {
        "MissingHandler,Capacity,InvalidSubject,InvalidRole,InvalidScope,InvalidResourceType,\
        InvalidOperation,EmptySelection,InvalidPredicate,BroaderThanCeiling,NotAdditive,\
        InvalidPrivacy"
    };
}
macro_rules! context_errors {
    () => {
        "Disabled,InvalidQuery,Fault,InvalidSnapshot,Unavailable,MalformedWire,\
        TooLarge,InvalidUtf8,UnknownProfile,InvalidContext"
    };
}
macro_rules! message_types {
    () => {
        "Child,DoubleValue,FloatValue,Int64Value,UInt64Value,Int32Value,UInt32Value,BoolValue,\
        StringValue,BytesValue,Any,Duration,Empty,FieldMask,ListValue,Struct,Timestamp,Value"
    };
}
macro_rules! field_types {
    () => {
        concat!(
            "Double,Float,Int64,Uint64,Int32,Fixed64,Fixed32,Bool,String,Bytes,Uint32,Sfixed32,\
            Sfixed64,Sint32,Sint64,Open,Closed,Null,",
            message_types!()
        )
    };
}
macro_rules! gateway_errors {
    () => {
        "UnknownMethod,InvalidTemplate,InvalidBodyMapping,NoRoute,InvalidMetadata,InvalidQuery,\
        UnknownField,ConflictingField,MalformedBody,TooLarge"
    };
}

const LIMIT: &str = "only a set past a limit";

const AUTHORING: Transitions = Transitions {
    all: &[concat!("{replace,register}/{Ok,", policy_errors!(), "}")],
    never: &[
        ("replace/MissingHandler", "a store has no handlers"),
        ("*/Capacity", "only a document past a limit"),
        ("*/InvalidPredicate", "`Grant::when` has refused it"),
        (
            "register/{InvalidSubject,InvalidRole,InvalidScope,InvalidResourceType,InvalidOperation,EmptySelection,BroaderThanCeiling,NotAdditive,InvalidPrivacy}",
            "the store has checked the policy",
        ),
    ],
    optional: &[],
};

const CATALOG: Transitions = Transitions {
    all: &[
        concat!("interpret/{Ok,", registration!(), "}"),
        "diagnose/{1,2,3}",
    ],
    never: &[(
        "interpret/{TooLarge,TooManyFields,TooDeep,TooManyResources,TooManyPatterns}",
        LIMIT,
    )],
    optional: &[
        (
            "interpret/{ConflictingPatterns,ConflictingPermission,InvalidWildcard}",
            "`evolution` makes it",
        ),
        ("interpret/ConflictingResource", "`declarations` makes it"),
    ],
};

const DECLARATIONS: Transitions = Transitions {
    all: &[
        concat!("interpret/{Ok,", registration!(), "}"),
        "diagnose/{1,2,3}",
        "survey/{some,none}",
    ],
    never: CATALOG.never,
    optional: &[("interpret/InvalidMetamodel", "`catalog` makes it")],
};

const EVOLUTION: Transitions = Transitions {
    all: &[
        concat!("interpret/{Ok,", registration!(), "}"),
        "diagnose/{1,2,3}",
        "{diff,expand}/{true,false}",
        "survey/{some,none}",
    ],
    never: CATALOG.never,
    optional: &[
        (
            "interpret/{DuplicateOption,InvalidFeature,InvalidMetamodel}",
            "`catalog` makes it",
        ),
        ("interpret/ConflictingResource", "`declarations` makes it"),
    ],
};

const CLIENT: Transitions = Transitions {
    all: &[
        "{Single,Multi}/{Live,Superseded,Foreign,Shared}/{Ignored,Unchanged,Incomplete}",
        "{Single,Multi}/{Live,Superseded,Foreign,Shared}/Accepted/{None,RefreshDescriptors}",
        "{Single,Multi}/{Live,Superseded,Foreign,Shared}/{Cleared,Rejected}/{Malformed,WrongService,WrongProfile,Expired,StaleFloor}",
        "claimed twice/{Cleared,Rejected}",
        concat!("offer/{Atomic,Partial}/{", verdicts!(), "}"),
        "offer/Err/{Unimplemented,Ceiling,Effect}",
        "wait/{same,fewer}",
        "{evict_expired,retain_slots}/{none,some}",
    ],
    never: &[
        (
            "*/{Superseded,Foreign}/{Unchanged,Incomplete}",
            "a dead ticket is ignored",
        ),
        ("*/{Superseded,Foreign}/*/*", "a dead ticket is ignored"),
        ("*/Live/Ignored", "a live ticket is not ignored"),
        (
            "Multi/*/Incomplete",
            "only a single snapshot has to be complete",
        ),
        (
            "Multi/*/Cleared/*",
            "a bad reply leaves several snapshots alone",
        ),
        (
            "Single/*/Rejected/*",
            "a bad reply clears a single snapshot",
        ),
        (
            "Single/*/Cleared/StaleFloor",
            "a single snapshot has no order to keep",
        ),
        ("offer/Partial/*", "these services have no batch"),
        (
            "offer/Err/Unimplemented",
            "these services declare each method",
        ),
    ],
    optional: &[("offer/Atomic/DenyCeiling", "`rollout` makes it")],
};

const CONTEXT_WIRE: Transitions = Transitions {
    all: &[concat!(
        "{Query,Response}/{protobuf,protojson}/{Ok,",
        context_errors!(),
        "}"
    )],
    never: &[
        (
            "*/*/{Disabled,Fault,InvalidSnapshot,Unavailable}",
            "a server's answer, not a decoder's",
        ),
        ("*/*/TooLarge", "only a message past the limit"),
        (
            "*/protojson/InvalidUtf8",
            "bytes that are not UTF-8 are not JSON",
        ),
        ("Response/*/InvalidQuery", "the message is not a query"),
        (
            "*/*/InvalidContext",
            "a response drops the context, and a query is refused",
        ),
    ],
    optional: &[],
};

const ENCODINGS: Transitions = Transitions {
    all: &[concat!(
        "encodings/{Ready,",
        obligations!(),
        ",",
        codes!(),
        "}"
    )],
    never: &[
        (
            "encodings/{NotFound,AlreadyExists,Unavailable}",
            "only an alias or evidence shows it",
        ),
        (
            "encodings/ServerFault",
            "there is no alias and no grant of the caller to be wrong",
        ),
        ("encodings/FailedPrecondition", "the pin has a revision"),
    ],
    optional: &[],
};

const ENFORCEMENT: Transitions = Transitions {
    all: &[
        concat!(
            "{",
            obligations!(),
            "}/{None,Kind,Revision,Rows,Facts}/{Ready,",
            obligations!(),
            ",",
            codes!(),
            "}"
        ),
        concat!("{", obligations!(), "}/{deny,unavailable}"),
        concat!(
            "{authorize,twin}/{Ready,",
            obligations!(),
            ",",
            codes!(),
            "}"
        ),
        "{check,replace}/{true,false}",
        "settle/{ready,refused,nothing}",
        "hide/{passed,partial,PermissionDenied,NotFound}",
        "{Read,Resolve}/None/BatchAliases",
        "phases/{true,false,late,fault}",
        "name/{PermissionDenied,ServerFault}",
        "name/{true,false}/{true,false}",
        "serve/{Readable,Hidden,ServerFault}",
    ],
    never: &[
        (
            concat!(
                "*/{Kind,Revision}/{Ready,",
                obligations!(),
                ",PermissionDenied,InvalidArgument,NotFound,AlreadyExists,Unimplemented,Unavailable,FailedPrecondition,Aborted}"
            ),
            "evidence of another kind or revision is a fault of the host",
        ),
        (
            concat!(
                "{Read,Resolve,FilterParents,FilterItems,Destination,PartialBatch,HandlerPolicy,DeploymentPolicy}/Rows/{Ready,",
                obligations!(),
                ",PermissionDenied,InvalidArgument,NotFound,AlreadyExists,Unimplemented,Unavailable,FailedPrecondition,Aborted}"
            ),
            "evidence about another row is a fault of the host",
        ),
        ("*/{None,Facts}/ServerFault", "the host did its part"),
        (
            "*/{None,Facts}/{Unimplemented,FailedPrecondition}",
            "decided before a call waits",
        ),
        (
            "*/{None,Facts}/Unavailable",
            "the host says so with `unavailable`",
        ),
        (
            "*/{None,Facts}/{HandlerPolicy,DeploymentPolicy}",
            "a named policy is the only task of its call",
        ),
        (
            concat!(
                "{HandlerPolicy,DeploymentPolicy}/{None,Facts}/{",
                obligations!(),
                ",InvalidArgument,NotFound,AlreadyExists,Aborted}"
            ),
            "a named policy is the only task of its call",
        ),
        (
            "*/{None,Facts}/FilterParents",
            "the parents of a search are its first task",
        ),
        (
            "FilterParents/{None,Facts}/{Destination,AlreadyExists}",
            "a search creates nothing and ends with its items",
        ),
        (
            "FilterItems/{None,Facts}/{Read,Resolve,FilterItems,Destination,PartialBatch}",
            "the items of a search are its last task",
        ),
        (
            "FilterItems/{None,Facts}/{PermissionDenied,AlreadyExists,Aborted}",
            "the items without permission are left out",
        ),
        (
            "FilterItems/{None,Facts}/InvalidArgument",
            "a search has neither a body nor an address to be malformed",
        ),
        (
            "Destination/{None,Facts}/{Read,Resolve,FilterItems}",
            "every check of a policy comes before a destination",
        ),
        (
            "Destination/{None,Facts}/{InvalidArgument,NotFound}",
            "a call that is invalid or finds nothing ends before its destination",
        ),
        (
            "PartialBatch/{None,Facts}/{Read,Resolve,FilterItems,Destination,PartialBatch}",
            "the failures of a batch are its last task",
        ),
        (
            "PartialBatch/{None,Facts}/{PermissionDenied,InvalidArgument,NotFound,AlreadyExists}",
            "each item of a partial batch has its own status",
        ),
        (
            "{Read,Resolve}/{None,Facts}/AlreadyExists",
            "only a destination shows it",
        ),
        (
            "authorize/{AlreadyExists,Unavailable}",
            "only evidence shows it",
        ),
        (
            "twin/{Unimplemented,FailedPrecondition}",
            "decided before a call waits",
        ),
        ("twin/{Unavailable,ServerFault}", "the host did its part"),
        (
            "twin/{HandlerPolicy,DeploymentPolicy}",
            "a named policy is the only task of its call",
        ),
        (
            "twin/FilterParents",
            "the parents of a search are its first task",
        ),
    ],
    optional: &[
        (
            "FilterParents/{None,Facts}/{Ready,PartialBatch,PermissionDenied,InvalidArgument,Aborted}",
            "what a search that is also a batch does",
        ),
        (
            "FilterParents/{None,Facts}/NotFound",
            "a search that also needs a name that leads nowhere",
        ),
        (
            "Read/Facts/{FilterItems,Resolve}",
            "an absent row has no facts to leave out, so `None` makes the same step",
        ),
    ],
};

const FRESHNESS: Transitions = Transitions {
    all: &["fence/{Ok,InvalidFloor,Unavailable}"],
    never: &[],
    optional: &[],
};

const GATEWAY: Transitions = Transitions {
    all: &[
        concat!("{route,normalize}/{Ok,", gateway_errors!(), "}"),
        concat!("read/{Ready,Pending,", codes!(), "}"),
    ],
    never: &[
        ("*/TooLarge", "only a request past a limit"),
        (
            "route/{NoRoute,InvalidMetadata,InvalidQuery,ConflictingField,MalformedBody}",
            "a route has no request yet",
        ),
        (
            "normalize/{UnknownMethod,InvalidTemplate}",
            "the route has checked them",
        ),
        (
            "read/{NotFound,AlreadyExists,Unavailable}",
            "only evidence shows it",
        ),
        (
            "read/{FailedPrecondition,ServerFault}",
            "the server is complete and pinned",
        ),
    ],
    optional: &[],
};

const PATTERNS: Transitions = Transitions {
    all: &["intersects/{true,false}"],
    never: &[],
    optional: &[],
};

const PUBLICATION: Transitions = Transitions {
    all: &[
        concat!("query/{Ok,", context_errors!(), "}"),
        "proofs/{hit,miss,error}",
    ],
    never: &[(
        "query/{MalformedWire,TooLarge,InvalidUtf8,UnknownProfile,InvalidContext}",
        "a decoder's answer, not a server's",
    )],
    optional: &[],
};

const REQUESTS: Transitions = Transitions {
    all: &[
        concat!("read/{Ready,Pending,", codes!(), "}"),
        "two masks/InvalidArgument",
    ],
    never: &[
        (
            "read/{NotFound,AlreadyExists,Unavailable}",
            "only evidence shows it",
        ),
        (
            "read/{FailedPrecondition,ServerFault}",
            "the server is complete and pinned",
        ),
    ],
    optional: &[(
        "two masks/{Pending,PermissionDenied}",
        "the call waits or is refused before its items are compared",
    )],
};

const REQUESTS_JSON: Transitions = Transitions {
    all: &[
        concat!("read/{Ready,Pending,", codes!(), "}"),
        "two masks/InvalidArgument",
        "escaped/{Ready,Pending}",
    ],
    never: REQUESTS.never,
    optional: &[
        REQUESTS.optional[0],
        (
            concat!("escaped/{", codes!(), "}"),
            "an error does not show how a text was read",
        ),
    ],
};

const ROLLOUT: Transitions = Transitions {
    all: &[
        concat!(
            "{current,stale}/{Atomic,Partial}/{",
            verdicts!(),
            "}/{Ready,Pending,",
            codes!(),
            "}"
        ),
        concat!(
            "{current,stale}/{Unimplemented,Ceiling,Effect}/{Ready,Pending,",
            codes!(),
            "}"
        ),
        "receipt/{Ignored,Cleared,Incomplete,Rejected,Accepted}",
    ],
    never: &[
        (
            "*/*/*/{NotFound,AlreadyExists,Unavailable}",
            "only an alias or evidence shows it",
        ),
        (
            "*/*/{NotFound,AlreadyExists,Unavailable}",
            "only an alias or evidence shows it",
        ),
        (
            "*/*/*/{FailedPrecondition,ServerFault}",
            "the server is complete and pinned",
        ),
        (
            "*/*/{FailedPrecondition,ServerFault}",
            "the server is complete and pinned",
        ),
        (
            "current/*/*/Unimplemented",
            "a missing method has no verdict",
        ),
        (
            "current/{Ceiling,Effect}/Unimplemented",
            "a missing method has a reason of its own",
        ),
        (
            "current/Unimplemented/{Ready,Pending,PermissionDenied,InvalidArgument,Aborted}",
            "both sides read the same descriptors",
        ),
        (
            "current/Ceiling/{Ready,InvalidArgument}",
            "the credential is checked first",
        ),
        (
            "current/*/Allow/PermissionDenied",
            "current advice allows nothing that is refused",
        ),
        (
            "current/*/{DenyPolicy,DenyCeiling}/{Ready,InvalidArgument}",
            "current advice refuses nothing that is ready",
        ),
        (
            "current/*/{Allow,Conditional}/InvalidArgument",
            "a call that does not bind has no verdict but `Defer`",
        ),
        (
            "current/Atomic/Unloaded/InvalidArgument",
            "a call that does not bind has no verdict but `Defer`",
        ),
        (
            "current/Atomic/{Allow,Conditional,DenyPolicy,DenyCeiling,Unloaded}/Aborted",
            "only a partial batch fails item by item",
        ),
        (
            "current/Atomic/Conditional/Ready",
            "the server needs the row too",
        ),
        (
            "current/Partial/Defer/*",
            "a partial batch that does not bind has an atomic verdict",
        ),
        (
            "current/Partial/*/Ready",
            "a partial batch waits for its failures",
        ),
    ],
    optional: &[
        ("stale/*/*/*", "stale advice promises nothing"),
        ("stale/*/*", "stale advice promises nothing"),
        (
            "current/Partial/{DenyPolicy,DenyCeiling,Conditional}/*",
            "the operation of a batch and its items can each decide",
        ),
        (
            "current/Atomic/{DenyPolicy,DenyCeiling}/Pending",
            "a batch reads for its own check before it refuses an item",
        ),
        (
            "current/Atomic/Conditional/PermissionDenied",
            "another check can fail",
        ),
        (
            "current/Atomic/Defer/{Ready,Aborted}",
            "a wildcard is the server's to resolve",
        ),
        (
            "current/Partial/Unloaded/InvalidArgument",
            "the server can also see that an item does not bind",
        ),
        (
            "current/Effect/{Ready,InvalidArgument,Aborted}",
            "a method that can write need not do so in each call",
        ),
    ],
};

const FIELDS: Transitions = Transitions {
    all: &[
        concat!(
            "{Implicit,Explicit,Oneof,Repeated,Map}/{",
            field_types!(),
            "}"
        ),
        "Group/Child",
        concat!("read/{Ready,Pending,", codes!(), "}"),
        concat!("{route,normalize}/{Ok,", gateway_errors!(), "}"),
        "escaped/Pending",
    ],
    never: &[
        (
            concat!("Implicit/{", message_types!(), "}"),
            "a message always has presence",
        ),
        (
            "read/{Aborted,Unimplemented}",
            "both methods are single and declared",
        ),
        ("read/Ready", "a writer waits for the state of its target"),
        ("read/InvalidArgument", "a write is judged after its target"),
        REQUESTS.never[0],
        REQUESTS.never[1],
        GATEWAY.never[0],
        GATEWAY.never[1],
        GATEWAY.never[2],
    ],
    optional: &[REQUESTS_JSON.optional[1]],
};

const VALUES: Transitions = Transitions {
    all: &["when/{Ok,InvalidPredicate}"],
    never: &[],
    optional: &[],
};

const NONE: Transitions = Transitions {
    all: &[],
    never: &[],
    optional: &[],
};

pub fn of(world: &str) -> &'static Transitions {
    match world {
        "authoring" => &AUTHORING,
        "catalog" => &CATALOG,
        "client" => &CLIENT,
        "context_wire" => &CONTEXT_WIRE,
        "declarations" => &DECLARATIONS,
        "encodings" => &ENCODINGS,
        "enforcement" => &ENFORCEMENT,
        "evolution" => &EVOLUTION,
        "fields" => &FIELDS,
        "freshness" => &FRESHNESS,
        "gateway" => &GATEWAY,
        "patterns" => &PATTERNS,
        "publication" => &PUBLICATION,
        "request_binary" => &REQUESTS,
        "request_json" => &REQUESTS_JSON,
        "rollout" => &ROLLOUT,
        "values" => &VALUES,
        _ => &NONE,
    }
}
