//! Policies in the JSON form that every peer reads.
//!
//! ```json
//! {"roles": {"reader": [{"resourceType": "…", "accessClass": "READ"}]},
//!  "groups": {"staff": ["ada"]},
//!  "grants": [{"subject": "ada", "scope": "branches/north", "roles": ["reader"], "when": "book_owner"},
//!             {"group": "staff", "scope": "", "selectors": [{"resourceType": "*", "operation": "get"}], "ceiling": []}],
//!  "ceilings": [{"scope": "branches/south", "ceiling": []}],
//!  "visibleParents": [{"subject": "ada", "scope": "branches/north/shelves/rare"}],
//!  "privacyLevels": [{"key": "books.get", "level": "branches/{branch}"}]}
//! ```
//!
//! The grants that a caller brings have the same form, without the subject.

use super::random::Random;
use authz::descriptor::AccessClass;
use authz::policy::{
    Assignment, Boundary, Ceiling, Grant, Limit, Membership, Policy, PolicyError, Recipient,
    ResourceType, Role, ScopedCeiling, Selection, Selector, VisibleParent,
};
use authz::{Name, Pattern};
use serde_json::{Map, Value, json};

const CLASSES: [(&str, AccessClass); 6] = [
    ("READ", AccessClass::Read),
    ("CREATE", AccessClass::Create),
    ("UPDATE", AccessClass::Update),
    ("DELETE", AccessClass::Delete),
    ("ADMIN", AccessClass::Admin),
    ("EXECUTE", AccessClass::Execute),
];

/// The types that the library declares, and one that it does not.
const TYPES: [&str; 5] = [
    "library.example/Book",
    "library.example/Book",
    "library.example/Book",
    "*",
    "library.example/Map",
];

pub const SUBJECTS: [&str; 4] = ["ada", "ben", "cleo", "dan"];

pub const SCOPES: [&str; 9] = [
    "",
    "branches/north",
    "branches/south",
    "branches/north/shelves/fiction",
    "branches/north/shelves/rare",
    "branches/south/shelves/fiction",
    "branches/north/shelves/fiction/books/emma",
    "branches/north/shelves/rare/books/folio",
    "branches/south/shelves/fiction/books/emma",
];

/// What stands for a list, an object or a text that is not there.
fn text<'a>(value: &'a Value, field: &str) -> &'a str {
    value[field].as_str().unwrap_or_default()
}

fn list<'a>(value: &'a Value, field: &str) -> impl Iterator<Item = &'a Value> {
    value[field].as_array().into_iter().flatten()
}

fn name(path: &str) -> Result<Name, PolicyError> {
    if path.is_empty() {
        return Ok(Name::root());
    }
    path.parse().map_err(|_| PolicyError::InvalidScope)
}

fn resource(value: &Value) -> ResourceType {
    match text(value, "resourceType") {
        "*" => ResourceType::Any,
        exact => ResourceType::Exact(exact.into()),
    }
}

fn class(value: &Value) -> Result<AccessClass, PolicyError> {
    let wanted = text(value, "accessClass");
    let found = CLASSES.iter().find(|(name, _)| *name == wanted);
    found
        .map(|(_, class)| *class)
        .ok_or(PolicyError::InvalidOperation)
}

fn selector(value: &Value) -> Result<Selector, PolicyError> {
    // Both kinds are made for a type and then get the right one, so that "*"
    // is also possible.
    let mut selector = match text(value, "operation") {
        "" => Selector::class("", class(value)?),
        operation => Selector::operation("", operation),
    };
    selector.resource = resource(value);
    Ok(selector)
}

/// The ceiling in JSON, where null is none.
pub fn ceiling(value: &Value) -> Result<Ceiling, PolicyError> {
    let Some(limits) = value.as_array() else {
        return Ok(Ceiling::Unrestricted);
    };
    let limit = |value| {
        Ok(Limit {
            resource: resource(value),
            class: class(value)?,
        })
    };
    Ok(Ceiling::Restricted(
        limits.iter().map(limit).collect::<Result<_, _>>()?,
    ))
}

pub fn scoped_ceilings(values: &Value) -> Result<Vec<ScopedCeiling>, PolicyError> {
    let one = |value: &Value| {
        Ok(ScopedCeiling {
            scope: name(text(value, "scope"))?,
            ceiling: ceiling(&value["ceiling"])?,
        })
    };
    values.as_array().into_iter().flatten().map(one).collect()
}

fn grant(value: &Value) -> Result<Grant, PolicyError> {
    let scope = name(text(value, "scope"))?;
    let selectors: Vec<_> = list(value, "selectors")
        .map(selector)
        .collect::<Result<_, _>>()?;
    let selection = if selectors.is_empty() {
        let roles = list(value, "roles").map(|role| role.as_str().unwrap_or_default().into());
        Selection::Roles(roles.collect())
    } else {
        Selection::Selectors(selectors)
    };
    let mut grant = if value["forbid"] == true {
        Grant::forbid(scope, selection)
    } else {
        Grant::permit(scope, selection)
    };
    if !text(value, "when").is_empty() {
        grant = grant.when(text(value, "when"))?;
    }
    if value["ceiling"].is_array() {
        grant = grant.with_ceiling(ceiling(&value["ceiling"])?);
    }
    Ok(if value["private"] == true {
        grant.private()
    } else {
        grant
    })
}

/// What a caller brings along.
pub fn grants(values: &Value) -> Result<Vec<Grant>, PolicyError> {
    values.as_array().into_iter().flatten().map(grant).collect()
}

/// The policy as the crate takes it.
pub fn read(value: &Value) -> Result<Policy, PolicyError> {
    let mut policy = Policy::new();
    for (name, selectors) in value["roles"].as_object().into_iter().flatten() {
        let selectors = selectors.as_array().into_iter().flatten().map(selector);
        policy
            .roles
            .push(Role::new(name, selectors.collect::<Result<_, _>>()?));
    }
    for (group, subjects) in value["groups"].as_object().into_iter().flatten() {
        for subject in subjects.as_array().into_iter().flatten() {
            let subject = subject.as_str().unwrap_or_default().into();
            policy.memberships.push(Membership {
                group: group.clone(),
                subject,
            });
        }
    }
    for one in list(value, "grants") {
        let recipient = match text(one, "group") {
            "" => Recipient::Subject(text(one, "subject").into()),
            group => Recipient::Group(group.into()),
        };
        policy.bindings.push(Assignment {
            recipient,
            grant: grant(one)?,
        });
    }
    policy.ceilings = scoped_ceilings(&value["ceilings"])?;
    for one in list(value, "visibleParents") {
        let scope = name(text(one, "scope"))?;
        policy.visible_parents.push(VisibleParent {
            subject: text(one, "subject").into(),
            scope,
        });
    }
    for one in list(value, "privacyLevels") {
        let level = Pattern::parse(text(one, "level")).map_err(|_| PolicyError::InvalidScope)?;
        policy.boundaries.push(Boundary {
            key: text(one, "key").into(),
            level,
        });
    }
    Ok(policy)
}

fn some_of(random: &mut Random, limit: usize, mut one: impl FnMut(&mut Random) -> Value) -> Value {
    (0..1 + random.below(limit)).map(|_| one(random)).collect()
}

fn pick(random: &mut Random, from: &[&str]) -> Value {
    json!(from[random.below(from.len())])
}

fn random_class(random: &mut Random) -> Value {
    // Most calls need READ first, so it is the most frequent one.
    if random.percent(35) {
        return json!("READ");
    }
    json!(CLASSES[random.below(CLASSES.len())].0)
}

fn random_type(random: &mut Random) -> Value {
    // The last type is not declared.
    let known = TYPES.len() - usize::from(!random.percent(2));
    pick(random, &TYPES[..known])
}

fn random_selector(random: &mut Random) -> Value {
    let resource = random_type(random);
    if random.percent(75) {
        return json!({ "resourceType": resource, "accessClass": random_class(random) });
    }
    let operations = [
        "get",
        "list",
        "create",
        "update",
        "delete",
        "search",
        "move",
        "lend",
        "setOwner",
        "setLending",
    ];
    json!({ "resourceType": resource, "operation": pick(random, &operations) })
}

pub fn random_ceiling(random: &mut Random) -> Value {
    if random.percent(10) {
        return json!([]);
    }
    some_of(
        random,
        5,
        |random| json!({ "resourceType": random_type(random), "accessClass": random_class(random) }),
    )
}

pub fn random_scope(random: &mut Random) -> Value {
    let malformed = ["branches", "branches//x", "branches/a%2Fb", "maps/one", "-"];
    if random.percent(2) {
        return pick(random, &malformed);
    }
    // The first ones hold the most.
    let limit = [1, 3, 3, 6, SCOPES.len()][random.below(5)];
    pick(random, &SCOPES[..limit])
}

pub fn random_scoped_ceilings(random: &mut Random) -> Value {
    some_of(
        random,
        2,
        |random| json!({ "scope": random_scope(random), "ceiling": random_ceiling(random) }),
    )
}

fn random_assignment(random: &mut Random) -> Value {
    let mut grant = random_grant(random);
    if random.percent(75) {
        grant["subject"] = pick(random, &SUBJECTS);
    } else {
        grant["group"] = pick(random, &["staff", "guests"]);
    }
    if random.percent(12) {
        grant["private"] = json!(true);
    }
    grant
}

/// The grants of one caller. Most callers could be served with them, whatever
/// the policy says beside them.
pub fn random_own_grants(random: &mut Random) -> Value {
    let mut grants = Vec::new();
    for _ in 0..1 + random.below(3) {
        match random.below(20) {
            0..3 => {
                let additions = random_exception(random).into_iter();
                let both = additions.filter(|(field, _)| *field == "grants");
                grants.extend(both.map(|(_, mut grant)| {
                    grant.as_object_mut().expect("a grant").remove("subject");
                    grant
                }));
            }
            // It selects nothing, because it has been retired since the mapping
            // was written (§3.3).
            3 => grants.push(json!({
                "scope": random_scope(random),
                "selectors": [{ "resourceType": "library.example/Book", "operation": "archive" }],
            })),
            _ => grants.push(random_grant(random)),
        }
    }
    if random.percent(3) {
        grants[0]["private"] = json!(true);
    }
    grants.into()
}

fn random_grant(random: &mut Random) -> Value {
    let mut grant = Map::new();
    grant.insert("scope".into(), random_scope(random));
    if random.percent(60) {
        let roles = ["librarian", "librarian", "editor", "reader", "owner"];
        let last = roles.len() - usize::from(!random.percent(2));
        grant.insert("roles".into(), json!([pick(random, &roles[..last])]));
    } else {
        grant.insert("selectors".into(), some_of(random, 3, random_selector));
    }
    if random.percent(25) {
        grant.insert(
            "when".into(),
            pick(random, &["book_owner", "reference_only"]),
        );
    } else if random.percent(1) {
        grant.insert("when".into(), json!("is_monday"));
    }
    if random.percent(25) {
        grant.insert("forbid".into(), json!(true));
    }
    if random.percent(10) {
        grant.insert("ceiling".into(), random_ceiling(random));
    }
    grant.into()
}

const KEYS: [&str; 7] = [
    "books.get",
    "books.list",
    "books.create",
    "books.update",
    "books.delete",
    "books.lend",
    "books.search",
];
const LEVELS: [&str; 3] = [
    "branches/{branch}",
    "branches/{branch}/shelves/{shelf}",
    "branches/{branch}/shelves/{shelf}/books/{book}",
];

fn depth(name: &str) -> usize {
    name.split('/').filter(|part| !part.is_empty()).count()
}

/// A scope that is strictly below another, if there is one.
fn below(random: &mut Random, scope: &str) -> Option<&'static str> {
    let inside = |other: &&&str| {
        scope.is_empty() && !other.is_empty() || other.starts_with(&format!("{scope}/"))
    };
    let all: Vec<_> = SCOPES.iter().filter(inside).copied().collect();
    random.pick(&all).copied()
}

/// A permit with an exception below it. The subject has to be able to name
/// where the exception is, as far as it is no private one.
fn random_exception(random: &mut Random) -> Vec<(&'static str, Value)> {
    let (subject, wide) = (pick(random, &SUBJECTS), SCOPES[random.below(4)]);
    let Some(narrow) = below(random, wide) else {
        return Vec::new();
    };
    let class = random_class(random);
    let selectors = json!([{ "resourceType": "*", "accessClass": class }]);
    vec![
        (
            "grants",
            json!({ "subject": subject, "scope": wide, "roles": ["librarian"] }),
        ),
        (
            "visibleParents",
            json!({ "subject": subject, "scope": narrow }),
        ),
        (
            "grants",
            json!({ "subject": subject, "scope": narrow, "selectors": selectors, "forbid": true }),
        ),
    ]
}

/// A rule that nobody is told of, and the level at which there can be such
/// rules for its key (§3.6).
pub fn random_secret(random: &mut Random) -> [(&'static str, Value); 2] {
    let key = KEYS[random.below(KEYS.len())];
    let scope = SCOPES[1 + random.below(SCOPES.len() - 1)];
    let levels: Vec<_> = LEVELS
        .iter()
        .filter(|level| depth(level) <= depth(scope))
        .collect();
    let level = random.pick(&levels).expect("every scope is at some level");
    let operation = key.rsplit('.').next().expect("a key has two parts");
    let grant = json!({
        "subject": pick(random, &SUBJECTS), "scope": scope, "private": true, "forbid": random.percent(70),
        "selectors": [{ "resourceType": "library.example/Book", "operation": operation }],
    });
    [
        ("privacyLevels", json!({ "key": key, "level": level })),
        ("grants", grant),
    ]
}

/// The policy with some more in it.
pub fn with(policy: &Value, additions: impl IntoIterator<Item = (&'static str, Value)>) -> Value {
    let mut next = policy.clone();
    for (field, one) in additions {
        match next.get_mut(field).and_then(Value::as_array_mut) {
            Some(values) => values.push(one),
            None => next[field] = json!([one]),
        }
    }
    next
}

/// The names of the rules that a caller may be told of.
pub fn disclosable(policy: &Value, caller: &Value) -> Vec<String> {
    let subject = caller["subject"].as_str().unwrap_or_default();
    let is_member = |group: &str| {
        policy["groups"][group]
            .as_array()
            .into_iter()
            .flatten()
            .any(|member| member == subject)
    };
    let applies = |grant: &&Value| {
        grant["private"] != true && (grant["subject"] == subject || is_member(text(grant, "group")))
    };
    let stored = list(policy, "grants").filter(applies);
    let stored = stored.filter(|_| caller.get("grants").is_none() || caller["supplement"] == true);
    let own = list(caller, "grants").filter(|grant| grant["private"] != true);
    stored
        .chain(own)
        .map(|grant| text(grant, "scope").to_string())
        .collect()
}

/// A policy that grows by what keeps it valid, and by a few things that do not.
pub fn random(random: &mut Random, is_valid: &dyn Fn(&Value) -> bool) -> Value {
    let class = |name: &str| json!({ "resourceType": "library.example/Book", "accessClass": name });
    let mut policy = json!({
        "roles": {
            "reader": [class("READ")],
            "editor": [class("READ"), class("CREATE"), class("UPDATE")],
            "librarian": CLASSES.map(|(name, _)| class(name)),
        },
        "groups": { "staff": ["ada", "cleo"], "guests": ["dan"] },
    });
    for _ in 0..random.below(16) {
        let scope = |random: &mut Random| random_scope(random);
        let additions = match random.below(22) {
            0..14 => vec![("grants", random_assignment(random))],
            14 => vec![(
                "ceilings",
                json!({ "scope": scope(random), "ceiling": random_ceiling(random) }),
            )],
            15 => vec![(
                "visibleParents",
                json!({ "subject": pick(random, &SUBJECTS), "scope": scope(random) }),
            )],
            16..19 => random_exception(random),
            19 | 20 => random_secret(random).into(),
            _ => vec![(
                "privacyLevels",
                json!({ "key": pick(random, &KEYS), "level": pick(random, &LEVELS) }),
            )],
        };
        // Some names need no visible parent, and may then not have one.
        let without = additions
            .iter()
            .filter(|(field, _)| *field != "visibleParents")
            .cloned();
        let (all, some) = (
            with(&policy, additions.iter().cloned()),
            with(&policy, without),
        );
        if is_valid(&all) || random.percent(1) {
            policy = all;
        } else if is_valid(&some) {
            policy = some;
        }
    }
    policy
}
