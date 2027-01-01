//! Policies, grants and ceilings in JSON, for a service that has an operator
//! write them or that stores them. [`policy`] reads
//!
//! ```json
//! {
//!   "roles": {"reader": [{"resourceType": "library.example/Book", "accessClass": "READ"}]},
//!   "groups": {"inspectors": ["ben"]},
//!   "grants": [
//!     {"group": "inspectors", "scope": "", "roles": ["reader"]},
//!     {"subject": "dan", "scope": "branches/south", "roles": ["reader"], "when": "book_owner"}
//!   ],
//!   "ceilings": [{"scope": "branches/south", "ceiling": [{"resourceType": "*", "accessClass": "READ"}]}],
//!   "visibleParents": [{"subject": "ben", "scope": "branches/north"}],
//!   "privacyLevels": [{"key": "books.delete", "level": "branches/{branch}/shelves/{shelf}"}]
//! }
//! ```
//!
//! A field that nobody knows or that is there twice is an error, because it
//! could be what forbids something. [`object`], [`fields`], [`objects`] and
//! [`entries`] read a service's own documents as strictly.

use crate::Cause;
use authz::descriptor::AccessClass;
use authz::policy::{
    Assignment, Boundary, Membership, Policy, Recipient, ResourceType, Role, Selection, Selector,
    VisibleParent,
};
use authz::{Name, Pattern};
use serde::Deserialize;
use serde::de::value::MapAccessDeserializer;
use serde::de::{DeserializeOwned, Deserializer, Error, MapAccess, Visitor};
use std::collections::BTreeSet;
use std::fmt;
use std::marker::PhantomData;

#[derive(Deserialize, Default)]
#[serde(deny_unknown_fields, rename_all = "camelCase", default)]
struct Document {
    #[serde(deserialize_with = "entries")]
    roles: Vec<(String, Vec<Fields<Pick>>)>,
    #[serde(deserialize_with = "entries")]
    groups: Vec<(String, Vec<String>)>,
    #[serde(deserialize_with = "objects")]
    grants: Vec<Given>,
    #[serde(deserialize_with = "objects")]
    ceilings: Vec<ScopedCeiling>,
    #[serde(deserialize_with = "objects")]
    visible_parents: Vec<Visible>,
    #[serde(deserialize_with = "objects")]
    privacy_levels: Vec<PrivacyLevel>,
}

/// A value that is written as an object. Otherwise a list of values would do for
/// its fields too, and say nothing of which is which.
struct Fields<T>(T);

impl<'de, T: Deserialize<'de>> Deserialize<'de> for Fields<T> {
    fn deserialize<D: Deserializer<'de>>(from: D) -> Result<Self, D::Error> {
        struct Object<T>(PhantomData<T>);
        impl<'de, T: Deserialize<'de>> Visitor<'de> for Object<T> {
            type Value = T;

            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("an object")
            }

            fn visit_map<M: MapAccess<'de>>(self, map: M) -> Result<T, M::Error> {
                T::deserialize(MapAccessDeserializer::new(map))
            }
        }
        from.deserialize_map(Object(PhantomData)).map(Fields)
    }
}

fn plain<T>(list: Vec<Fields<T>>) -> Vec<T> {
    list.into_iter().map(|Fields(one)| one).collect()
}

/// Reads a field that is an object, as
/// `#[serde(deserialize_with = "document::fields")]`.
pub fn fields<'de, D, T>(from: D) -> Result<T, D::Error>
where
    D: Deserializer<'de>,
    T: Deserialize<'de>,
{
    Fields::deserialize(from).map(|Fields(one)| one)
}

/// Reads a field that is a list of objects, as
/// `#[serde(deserialize_with = "document::objects")]`.
pub fn objects<'de, D, T>(from: D) -> Result<Vec<T>, D::Error>
where
    D: Deserializer<'de>,
    T: Deserialize<'de>,
{
    Vec::deserialize(from).map(plain)
}

/// Reads a field that is an object whose keys are names, as
/// `#[serde(deserialize_with = "document::entries")]`. None can be there twice,
/// of which a map would keep the last one.
pub fn entries<'de, D, V>(from: D) -> Result<Vec<(String, V)>, D::Error>
where
    D: Deserializer<'de>,
    V: Deserialize<'de>,
{
    struct Each<V>(PhantomData<V>);
    impl<'de, V: Deserialize<'de>> Visitor<'de> for Each<V> {
        type Value = Vec<(String, V)>;

        fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.write_str("an object")
        }

        fn visit_map<M: MapAccess<'de>>(self, mut map: M) -> Result<Self::Value, M::Error> {
            let mut names = BTreeSet::new();
            let mut entries = Vec::new();
            while let Some((name, value)) = map.next_entry::<String, V>()? {
                if !names.insert(name.clone()) {
                    return Err(M::Error::custom(format!("{name:?} is there twice")));
                }
                entries.push((name, value));
            }
            Ok(entries)
        }
    }
    from.deserialize_map(Each(PhantomData))
}

/// Permissions of a type, or of any for "*", by class or by operation.
#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
struct Pick {
    resource_type: String,
    access_class: Option<Class>,
    operation: Option<String>,
}

/// A grant of a policy, which also says who has it.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Given {
    subject: Option<String>,
    group: Option<String>,
    scope: String,
    #[serde(default)]
    roles: Vec<String>,
    #[serde(default, deserialize_with = "objects")]
    selectors: Vec<Pick>,
    when: Option<String>,
    #[serde(default)]
    forbid: bool,
    #[serde(default)]
    private: bool,
    ceiling: Option<Vec<Fields<Limit>>>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Visible {
    subject: String,
    scope: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct PrivacyLevel {
    key: String,
    level: String,
}

#[derive(Clone, Copy, Deserialize)]
#[serde(rename_all = "UPPERCASE")]
enum Class {
    Read,
    Create,
    Update,
    Delete,
    Admin,
    Execute,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
struct Limit {
    resource_type: String,
    access_class: Class,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ScopedCeiling {
    scope: String,
    #[serde(deserialize_with = "objects")]
    ceiling: Vec<Limit>,
}

impl From<Class> for AccessClass {
    fn from(class: Class) -> Self {
        match class {
            Class::Read => Self::Read,
            Class::Create => Self::Create,
            Class::Update => Self::Update,
            Class::Delete => Self::Delete,
            Class::Admin => Self::Admin,
            Class::Execute => Self::Execute,
        }
    }
}

fn resource(name: String) -> ResourceType {
    if name == "*" {
        ResourceType::Any
    } else {
        ResourceType::Exact(name)
    }
}

/// An empty list is nothing at all.
fn limits(limits: Vec<Limit>) -> authz::policy::Ceiling {
    let limit = |limit: Limit| authz::policy::Limit {
        resource: resource(limit.resource_type),
        class: limit.access_class.into(),
    };
    authz::policy::Ceiling::Restricted(limits.into_iter().map(limit).collect())
}

/// An error names what is wrong, and where.
fn scoped(one: ScopedCeiling) -> Result<authz::policy::ScopedCeiling, Cause> {
    Ok(authz::policy::ScopedCeiling {
        scope: name(&one.scope)?,
        ceiling: limits(one.ceiling),
    })
}

fn name(text: &str) -> Result<Name, Cause> {
    if text.is_empty() {
        Ok(Name::root())
    } else {
        text.parse().map_err(about(text))
    }
}

fn about<E: fmt::Display>(what: &str) -> impl Fn(E) -> Cause {
    move |error| format!("{what:?}: {error}").into()
}

fn selectors(picks: Vec<Pick>) -> Result<Vec<Selector>, Cause> {
    let selector = |pick: Pick| {
        let mut selector = match (pick.access_class, pick.operation) {
            (Some(class), None) => Selector::class("", class.into()),
            (None, Some(operation)) => Selector::operation("", &operation),
            _ => {
                let of = pick.resource_type;
                return Err(
                    format!("{of:?}: a selector has either accessClass or operation").into(),
                );
            }
        };
        selector.resource = resource(pick.resource_type);
        Ok(selector)
    };
    picks.into_iter().map(selector).collect()
}

/// Returns the grant and who has it.
fn given(one: Given) -> Result<(Option<Recipient>, authz::policy::Grant), Cause> {
    let scope = name(&one.scope)?;
    let recipient = match (one.subject, one.group) {
        (Some(subject), None) => Some(Recipient::Subject(subject)),
        (None, Some(group)) => Some(Recipient::Group(group)),
        (None, None) => None,
        _ => return Err(format!("{:?}: a grant has a subject or a group", one.scope).into()),
    };
    let selection = match (one.roles.is_empty(), one.selectors.is_empty()) {
        (false, true) => Selection::Roles(one.roles),
        (true, false) => Selection::Selectors(selectors(one.selectors)?),
        _ => return Err(format!("{:?}: a grant has either roles or selectors", one.scope).into()),
    };
    let mut grant = if one.forbid {
        authz::policy::Grant::forbid(scope, selection)
    } else {
        authz::policy::Grant::permit(scope, selection)
    };
    if let Some(predicate) = one.when {
        grant = grant.when(&predicate).map_err(about(&predicate))?;
    }
    if let Some(ceiling) = one.ceiling {
        grant = grant.with_ceiling(limits(plain(ceiling)));
    }
    Ok((recipient, if one.private { grant.private() } else { grant }))
}

/// Reads an object of a service's own, such as one with the roles of its teams.
/// The fields are for its type to check, with `#[serde(deny_unknown_fields)]`.
pub fn object<T: DeserializeOwned>(text: &str) -> Result<T, Cause> {
    let Fields(object) = serde_json::from_str(text)?;
    Ok(object)
}

fn list<T: DeserializeOwned>(text: &str) -> Result<Vec<T>, Cause> {
    Ok(plain(serde_json::from_str(text)?))
}

/// Reads a policy. Whether it fits the API is found when it is deployed.
pub fn policy(text: &str) -> Result<Policy, Cause> {
    let document: Document = object(text)?;
    let mut policy = Policy::new();
    for (role, picks) in document.roles {
        let selectors = selectors(plain(picks))?;
        policy.roles.push(Role::new(&role, selectors));
    }
    for (group, subjects) in document.groups {
        let member = |subject| Membership {
            group: group.clone(),
            subject,
        };
        policy.memberships.extend(subjects.into_iter().map(member));
    }
    for one in document.grants {
        let scope = one.scope.clone();
        let (recipient, grant) = given(one)?;
        let recipient = recipient
            .ok_or_else(|| format!("{scope:?}: a grant of a policy has a subject or a group"))?;
        policy.bindings.push(Assignment { recipient, grant });
    }
    for one in document.ceilings {
        policy.ceilings.push(scoped(one)?);
    }
    for one in document.visible_parents {
        policy.visible_parents.push(VisibleParent {
            subject: one.subject,
            scope: name(&one.scope)?,
        });
    }
    for one in document.privacy_levels {
        let level = Pattern::parse(&one.level).map_err(about(&one.level))?;
        policy.boundaries.push(Boundary {
            key: one.key,
            level,
        });
    }
    Ok(policy)
}

/// Reads a list of grants that a caller holds by itself, in the same form but
/// with nobody named in them.
pub fn grants(text: &str) -> Result<Vec<authz::policy::Grant>, Cause> {
    let mut grants = Vec::new();
    for one in list::<Given>(text)? {
        match given(one)? {
            (None, grant) => grants.push(grant),
            (Some(_), _) => return Err("a caller's own grant names nobody".into()),
        }
    }
    Ok(grants)
}

/// Reads what may be done at most. An empty list is nothing at all.
pub fn ceiling(text: &str) -> Result<authz::policy::Ceiling, Cause> {
    Ok(limits(list(text)?))
}

/// Reads a list of ceilings with their scopes.
pub fn scoped_ceilings(text: &str) -> Result<Vec<authz::policy::ScopedCeiling>, Cause> {
    list(text)?.into_iter().map(scoped).collect()
}

#[cfg(test)]
mod tests {
    use super::{ceiling, grants, policy, scoped_ceilings};
    use authz::policy::{Effect, Recipient, Selection};

    /// Every part of a document arrives. Whether it then has the effect that it
    /// should is for the services that use it to test.
    #[test]
    fn a_whole_policy() {
        let policy = policy(
            r#"{
              "roles": {"reader": [{"resourceType": "*", "accessClass": "READ"}]},
              "groups": {"inspectors": ["ben", "eve"]},
              "grants": [
                {"group": "inspectors", "scope": "", "roles": ["reader"]},
                {"subject": "dan", "scope": "branches/south", "forbid": true,
                 "selectors": [{"resourceType": "library.example/Book", "operation": "delete"}]}
              ],
              "ceilings": [{"scope": "branches/south", "ceiling": [{"resourceType": "*", "accessClass": "READ"}]}],
              "visibleParents": [{"subject": "ben", "scope": "branches/north"}],
              "privacyLevels": [{"key": "books.delete", "level": "branches/{branch}"}]
            }"#,
        )
        .unwrap();
        assert_eq!(policy.roles.len(), 1);
        let members = policy
            .memberships
            .iter()
            .map(|one| (&*one.group, &*one.subject));
        assert!(members.eq([("inspectors", "ben"), ("inspectors", "eve")]));
        let [permit, forbid] = &policy.bindings[..] else {
            panic!("there are two grants")
        };
        assert!(matches!(&permit.recipient, Recipient::Group(name) if name == "inspectors"));
        assert!(
            matches!(permit.grant.selection(), Selection::Roles(roles) if roles == &["reader"])
        );
        assert!(permit.grant.scope().is_root() && permit.grant.effect() == Effect::Permit);
        assert!(matches!(&forbid.recipient, Recipient::Subject(name) if name == "dan"));
        assert!(matches!(forbid.grant.selection(), Selection::Selectors(all) if all.len() == 1));
        assert_eq!(forbid.grant.scope().as_str(), "branches/south");
        assert!(forbid.grant.effect() == Effect::Forbid);
        assert_eq!(policy.ceilings[0].scope.as_str(), "branches/south");
        assert_eq!(policy.visible_parents[0].scope.as_str(), "branches/north");
        assert_eq!(policy.boundaries[0].key, "books.delete");
    }

    /// Whatever nobody would read could be meant to forbid something.
    #[test]
    fn what_has_no_reading() {
        let reader = r#""selectors":[{"resourceType":"*","accessClass":"READ"}]"#;
        for (about, text) in [
            ("no object", "[]".to_owned()),
            ("text after the end", "{} {}".to_owned()),
            ("a grant without names of fields", r#"{"ceilings":[["",[]]]}"#.to_owned()),
            (
                "a selector without names of fields",
                r#"{"roles":{"a":[["*","READ",null]]}}"#.to_owned(),
            ),
            (
                "a limit without names of fields",
                r#"{"ceilings":[{"scope":"","ceiling":[["*","READ"]]}]}"#.to_owned(),
            ),
            ("an unknown field", r#"{"grant":[]}"#.to_owned()),
            ("a field twice", r#"{"grants":[],"grants":[]}"#.to_owned()),
            ("a role twice", r#"{"roles":{"a":[],"a":[]}}"#.to_owned()),
            ("a group twice", r#"{"groups":{"a":[],"a":["ben"]}}"#.to_owned()),
            ("nobody", format!(r#"{{"grants":[{{"scope":"",{reader}}}]}}"#)),
            (
                "two recipients",
                format!(r#"{{"grants":[{{"subject":"a","group":"b","scope":"",{reader}}}]}}"#),
            ),
            ("no scope", format!(r#"{{"grants":[{{"subject":"a",{reader}}}]}}"#)),
            (
                "a scope with two readings",
                format!(r#"{{"grants":[{{"subject":"a","scope":"shelves//a",{reader}}}]}}"#),
            ),
            ("nothing granted", r#"{"grants":[{"subject":"a","scope":""}]}"#.to_owned()),
            (
                "roles and selectors",
                format!(r#"{{"grants":[{{"subject":"a","scope":"","roles":["b"],{reader}}}]}}"#),
            ),
            (
                "a class and an operation",
                r#"{"roles":{"a":[{"resourceType":"*","accessClass":"READ","operation":"get"}]}}"#
                    .to_owned(),
            ),
            ("neither", r#"{"roles":{"a":[{"resourceType":"*"}]}}"#.to_owned()),
            (
                "no such class",
                r#"{"roles":{"a":[{"resourceType":"*","accessClass":"LOOK"}]}}"#.to_owned(),
            ),
            (
                "a limit with a clause",
                r#"{"ceilings":[{"scope":"","ceiling":[{"resourceType":"*","accessClass":"READ","unless":"rare"}]}]}"#
                    .to_owned(),
            ),
            ("a ceiling that is missing", r#"{"ceilings":[{"scope":""}]}"#.to_owned()),
            (
                "a level that is no pattern",
                r#"{"privacyLevels":[{"key":"books.get","level":"shelves//a"}]}"#.to_owned(),
            ),
        ] {
            assert!(policy(&text).is_err(), "{about}");
        }
    }

    #[test]
    fn parts_of_a_caller() {
        let reader = r#""selectors":[{"resourceType":"*","accessClass":"READ"}]"#;
        let own = format!(r#"[{{"scope":"shelves/a",{reader},"when":"own","private":true}}]"#);
        assert_eq!(grants(&own).unwrap()[0].scope().as_str(), "shelves/a");
        assert!(grants(&format!(r#"[{{"subject":"a","scope":"",{reader}}}]"#)).is_err());
        // An empty list is nothing at all, and not everything.
        let nothing = ceiling("[]").unwrap();
        assert!(matches!(nothing, authz::policy::Ceiling::Restricted(limits) if limits.is_empty()));
        assert!(ceiling("null").is_err());
        assert!(ceiling(r#"[["*","READ"]]"#).is_err());
        assert_eq!(
            scoped_ceilings(r#"[{"scope":"","ceiling":[]}]"#)
                .unwrap()
                .len(),
            1
        );
        assert!(scoped_ceilings(r#"[{"scope":"a//b","ceiling":[]}]"#).is_err());
    }
}
