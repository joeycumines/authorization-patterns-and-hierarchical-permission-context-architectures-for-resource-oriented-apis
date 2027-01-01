//! What permission contexts mean, apart from how a server writes them.
//!
//! Two servers can divide the same facts into other claims. So both answers
//! are cut at every scope and hole that either of them names. Within such a
//! cell a claim holds for all names or for none, and the two are compared
//! there, for each key that has a name in the cell (§3.6).

use authz::context::{Context, Kind, Profile, Response, Scope};
use authz::descriptor::Catalog;
use authz::{Name, Region};
use std::collections::BTreeSet;

fn place(scope: &Scope) -> Name {
    match scope {
        Scope::Root => Name::root(),
        Scope::Resource(name) | Scope::Collection(name) => name.clone(),
    }
}

/// A context with its key sets written out.
struct Reading<'a> {
    claims: Vec<(Region, Kind, &'a [String])>,
}

impl<'a> Reading<'a> {
    fn new(response: &'a Response, anchor: &Name) -> Result<Self, String> {
        let context =
            context(response, anchor).ok_or_else(|| format!("nothing about {anchor:?}"))?;
        let mut claims = Vec::new();
        for claim in &context.claims {
            let keys = response.key_sets.iter().find(|set| set.id == claim.key_set);
            let keys = keys.ok_or("a claim about a set of keys that is not there")?;
            let holes = claim.holes.iter().map(place).collect();
            let region =
                Region::new(place(&claim.scope), holes).map_err(|error| error.to_string())?;
            if !anchor.covers(region.scope()) {
                return Err(format!(
                    "a claim about {:?}, which is not in {anchor:?}",
                    region.scope()
                ));
            }
            claims.push((region, claim.kind, keys.keys.as_slice()));
        }
        Ok(Self { claims })
    }

    /// Every name at which what is said may change.
    fn cuts(&self) -> impl Iterator<Item = &Name> {
        self.claims
            .iter()
            .flat_map(|(region, ..)| std::iter::once(region.scope()).chain(region.holes()))
    }

    fn says(&self, key: &str, cell: &Name) -> Result<Option<Kind>, String> {
        let mut found = None;
        for (region, kind, keys) in &self.claims {
            if keys.iter().any(|one| one == key) && region.covers(cell) {
                if found.is_some_and(|before| before != *kind) {
                    return Err(format!(
                        "two claims about {key} in {cell:?} contradict each other"
                    ));
                }
                found = Some(*kind);
            }
        }
        Ok(found)
    }
}

fn context<'a>(response: &'a Response, anchor: &Name) -> Option<&'a Context> {
    response
        .contexts
        .iter()
        .find(|context| context.requested_anchors.contains(anchor))
}

/// What is said of a key in each cell where it applies.
pub fn kinds(
    catalog: &Catalog,
    response: &Response,
    anchor: &Name,
    key: &str,
) -> Vec<Option<Kind>> {
    let Ok(reading) = Reading::new(response, anchor) else {
        return vec![None];
    };
    let cuts: BTreeSet<_> = std::iter::once(anchor)
        .chain(reading.cuts())
        .map(Name::as_str)
        .collect();
    let mut found = Vec::new();
    for (cell, region) in cells(cuts) {
        if applies(catalog, key, &region) {
            found.push(reading.says(key, &cell).unwrap_or(None));
        }
    }
    found
}

/// The cells between these names: each is a name and what is below it, without
/// the others.
fn cells(cuts: BTreeSet<&str>) -> Vec<(Name, Region)> {
    let name = |path: &str| {
        if path.is_empty() {
            Name::root()
        } else {
            path.parse().expect("a name")
        }
    };
    let names: Vec<_> = cuts.into_iter().map(name).collect();
    let cell = |name: &Name| {
        let below = names
            .iter()
            .filter(|other| name.covers(other) && *other != name);
        (
            name.clone(),
            Region::new(name.clone(), below.cloned().collect()).expect("all are below it"),
        )
    };
    names.iter().map(cell).collect()
}

fn applies(catalog: &Catalog, key: &str, region: &Region) -> bool {
    let key = catalog
        .keys()
        .iter()
        .find(|known| known.permission().key() == key);
    key.is_some_and(|key| {
        key.patterns()
            .iter()
            .any(|pattern| region.intersects(pattern))
    })
}

/// Compares what a server says with all that it may say. `full` is that in
/// Scoped Claims, and `lower` in the profile that the server has answered in.
///
/// A claim has to state the truth, and nothing that is withheld. A claim can be
/// missing only if a rule below the anchor, of which the caller may know, has
/// gone over a budget, and then the answer has to say so. `rules` are the
/// scopes of these rules.
pub fn compare(
    catalog: &Catalog,
    full: &Response,
    lower: &Response,
    got: &Response,
    rules: &[Name],
) -> Result<bool, String> {
    let mut omits = false;
    let anchors = |response: &Response| {
        let all = response
            .contexts
            .iter()
            .flat_map(|context| &context.requested_anchors);
        let mut all: Vec<_> = all.map(|name| name.as_str().to_string()).collect();
        all.sort();
        all
    };
    if anchors(full) != anchors(got) {
        return Err(format!(
            "it answers for {:?} and not for {:?}",
            anchors(got),
            anchors(full)
        ));
    }
    for context in &full.contexts {
        for anchor in &context.requested_anchors {
            let (full, lower) = (Reading::new(full, anchor)?, Reading::new(lower, anchor)?);
            let reading = Reading::new(got, anchor)?;
            let answer = self::context(got, anchor).expect("it was just read");
            if answer.anchor != context.anchor {
                return Err(format!("{anchor:?} became {:?}", answer.anchor));
            }
            for (_, kind, _) in &reading.claims {
                if got.profile == Profile::GrantShaped && *kind != Kind::Allow {
                    return Err("a grant-shaped context has a claim that allows nothing".into());
                }
            }
            let cuts = std::iter::once(anchor)
                .chain(full.cuts())
                .chain(lower.cuts())
                .chain(reading.cuts());
            for (cell, region) in cells(cuts.map(Name::as_str).collect()) {
                for key in catalog.keys() {
                    let key = key.permission().key();
                    if !applies(catalog, key, &region) {
                        continue;
                    }
                    let said = reading.says(key, &cell)?;
                    let truth = full.says(key, &cell)?;
                    if said.is_some() && said != truth {
                        return Err(format!(
                            "{key} in {cell:?}, seen from {anchor:?}: it says {said:?}, and it is {truth:?}"
                        ));
                    }
                    if said.is_none() && lower.says(key, &cell)?.is_some() {
                        if !answer.descendants_omitted {
                            return Err(format!(
                                "{key} in {cell:?}, seen from {anchor:?}: nothing says that a claim is missing"
                            ));
                        }
                        if !rules
                            .iter()
                            .any(|rule| anchor.covers(rule) && rule != anchor)
                        {
                            return Err(format!(
                                "no rule is below {anchor:?}, and yet the claim about {key} is missing"
                            ));
                        }
                    }
                }
            }
            omits |= answer.descendants_omitted;
        }
    }
    Ok(omits)
}
