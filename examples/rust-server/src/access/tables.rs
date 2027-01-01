use super::mapping::role;
use authz::descriptor::AccessClass::{self, Admin, Create, Delete, Execute, Read, Update};
use authz::policy::{
    Boundary, Ceiling, Grant, Limit, Policy, ResourceType, Role, Selection, Selector,
};
use authz::{Name, Pattern};
use authz_tonic::Cause;

const BOOK: &str = "library.example/Book";
/// The predicate that the store answers for a book.
const BOOK_OWNER: &str = crate::store::BOOK_OWNER;
const EVERY_CLASS: [AccessClass; 6] = [Read, Create, Update, Delete, Admin, Execute];

/// What the roles of the policy select.
const ROLES: [(&str, &[AccessClass]); 3] = [
    ("reader", &[Read]),
    ("editor", &[Read, Create, Update]),
    ("librarian", &EVERY_CLASS),
];

/// What each plan leaves out, for everybody in the branch.
const PLANS: [(&str, &[AccessClass]); 2] = [
    ("full", &[]),
    ("basic", &[Execute]), // no lending
];

/// What cannot be done after a sign-in with a password alone.
pub(super) const NEED_SECOND_FACTOR: [AccessClass; 2] = [Delete, Admin];

/// What an agent may do for each scope that a person agrees to.
const SCOPES: [(&str, &[AccessClass]); 2] = [
    ("books.read", &[Read]),
    ("books.write", &[Create, Update, Delete, Admin, Execute]),
];

fn entry(table: &[(&str, &'static [AccessClass])], name: &str) -> Option<&'static [AccessClass]> {
    let found = table.iter().find(|(known, _)| *known == name);
    found.map(|(_, classes)| *classes)
}

pub(super) fn plan(name: &str) -> Option<&'static [AccessClass]> {
    entry(&PLANS, name)
}

pub(super) fn scope(name: &str) -> Option<&'static [AccessClass]> {
    entry(&SCOPES, name)
}

/// What this release decides with, whoever calls. Nobody is assigned anything in
/// it, because every caller comes with its own grants.
pub fn policy() -> Policy {
    let mut policy = Policy::new();
    for (name, classes) in ROLES {
        policy.roles.push(Role::new(name, on_books(classes)));
    }
    // No manager can see the rule about the rare books in an answer, as nobody
    // can tell from the outside whether there is such a shelf.
    policy.boundaries.push(Boundary {
        key: "books.delete".to_owned(),
        level: Pattern::parse("branches/{branch}/shelves/{shelf}").expect("a pattern"),
    });
    policy
}

fn on_books(classes: &[AccessClass]) -> Vec<Selector> {
    let select = |class: &AccessClass| Selector::class(BOOK, *class);
    classes.iter().map(select).collect()
}

/// What a role of the identity provider comes to in a branch.
pub(super) fn membership(name: &str, branch: &Name) -> Option<Vec<Grant>> {
    let here = |name| role(branch.clone(), name);
    Some(match name {
        "manager" => {
            let rare = format!("{}/shelves/rare", branch.as_str());
            let rare = rare.parse().expect("a shelf of a branch");
            // A house rule. It is no ceiling, because a ceiling below the role cannot
            // narrow it (§3.3).
            let keep = Grant::forbid(rare, Selection::Selectors(on_books(&[Delete])));
            vec![here("librarian"), keep]
        }
        "member" => vec![here("reader")],
        "volunteer" => {
            let own = here("editor").when(BOOK_OWNER).expect("a predicate");
            vec![here("reader"), own]
        }
        _ => return None,
    })
}

/// A ceiling that leaves some classes out, for every resource.
pub(super) fn all_but(classes: &[AccessClass]) -> Ceiling {
    let mut rest = EVERY_CLASS.to_vec();
    rest.retain(|class| !classes.contains(class));
    only(&rest)
}

pub(super) fn only(classes: &[AccessClass]) -> Ceiling {
    let limit = |class: &AccessClass| Limit {
        resource: ResourceType::Any,
        class: *class,
    };
    Ceiling::Restricted(classes.iter().map(limit).collect())
}

/// Whether some plan leaves out a part of a role.
pub(super) fn plans_limit(role: &str) -> bool {
    let classes = entry(&ROLES, role).unwrap_or_default();
    let limits =
        |(_, without): &(&str, &[AccessClass])| without.iter().any(|class| classes.contains(class));
    PLANS.iter().any(limits)
}

/// Finds what in the tables of this release does not fit the API or its
/// handlers, as `fits` says. A server does not start with such a mistake.
pub fn check(fits: impl Fn(Vec<Grant>) -> Result<(), Cause>) -> Result<(), Cause> {
    let branch = "branches/any".parse().expect("a branch");
    for name in ["manager", "member", "volunteer"] {
        let grants = membership(name, &branch).ok_or_else(|| format!("{name} has no grants"))?;
        fits(grants).map_err(|error| format!("the role {name} of a branch: {error}"))?;
    }
    Ok(())
}
