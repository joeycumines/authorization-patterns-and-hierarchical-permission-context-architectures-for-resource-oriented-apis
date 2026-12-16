//! Shared symbolic-alias resolution for enforcement, projection and advice
//! (§3.4). Unknown and hidden resolutions are distinct from malformed ones.

use crate::Name;
use crate::descriptor::Catalog;

/// One recognized indirect prefix. `resolved: None` means the alias did not
/// resolve (for example a floating alias whose row is absent); projection
/// omits such an anchor. A resolved non-resource canonical name is malformed
/// and fails closed.
pub struct Alias {
    pub supplied: Name,
    pub resolved: Option<Name>,
    pub own_resource: bool,
    pub readable_now: bool,
}

pub(crate) fn find<'a>(aliases: &'a [Alias], supplied: &Name) -> Option<&'a Alias> {
    let mut i = 0;
    while i < aliases.len() {
        if aliases[i].supplied == *supplied {
            return Some(&aliases[i]);
        }
        i += 1;
    }
    None
}

pub(crate) fn find_text<'a>(aliases: &'a [Alias], supplied: &[u8]) -> Option<&'a Alias> {
    match Name::parse(supplied) {
        Ok(name) => find(aliases, &name),
        Err(_) => None,
    }
}

pub(crate) fn valid_canonical(catalog: &Catalog, name: &Name) -> bool {
    name.is_root() || catalog.is_resource(name)
}

pub(crate) fn valid_for_catalog(catalog: &Catalog, aliases: &[Alias]) -> bool {
    let mut i = 0;
    while i < aliases.len() {
        if let Some(resolved) = &aliases[i].resolved {
            if !valid_canonical(catalog, resolved) {
                return false;
            }
        }
        i += 1;
    }
    true
}
