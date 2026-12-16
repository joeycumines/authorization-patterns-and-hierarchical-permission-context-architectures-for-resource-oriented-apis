//! Writer metadata and request-only Field Guard selection (§4.5).

use crate::Text;
use crate::descriptor::{Binding, Permission};
use core::cmp::Ordering;

fn mask_limit() -> usize {
    1024
}
fn populated_limit() -> usize {
    10_000
}
fn wildcard_depth_limit() -> usize {
    8
}

#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(test, derive(Debug))]
pub(crate) enum Write {
    Create,
    Update,
    Replace,
}

pub(crate) struct Writer {
    pub operation: Write,
    pub body: Text,
    pub binding: Binding,
    pub fields: Vec<Field>,
    pub upsert_declared: bool,
}

pub(crate) struct Field {
    pub path: Text,
    pub message: bool,
    pub collection: bool,
    pub map: bool,
    pub output_only: bool,
    pub oneof: Option<Text>,
    pub guard: Option<Permission>,
}

/// `None` means unavailable population or omitted mask, respectively.
/// `Some([])` is positive evidence of an empty set in either case.
pub(crate) struct Selection {
    pub populated: Option<Vec<Text>>,
    pub mask: Option<Vec<Text>>,
    pub upsert: bool,
}

pub(crate) struct Writes {
    #[allow(dead_code)]
    pub paths: Vec<Text>,
    pub guards: Vec<Permission>,
    pub invalid: bool,
}

fn is_star_bytes(b: &[u8]) -> bool {
    b.len() == 1 && b[0] == b'*'
}

fn push_split_part(parts: &mut Vec<Text>, current: &[u8], literal_star: bool) -> bool {
    if literal_star && is_star_bytes(current) {
        let Ok(text) = Text::parse(b"`*`") else {
            return false;
        };
        parts.push(text);
    } else {
        let Ok(text) = Text::parse(current) else {
            return false;
        };
        parts.push(text);
    }
    true
}

fn split_path_step(
    b: u8,
    parts: &mut Vec<Text>,
    current: &mut Vec<u8>,
    quoted: &mut bool,
    literal_star: &mut bool,
) -> bool {
    if b == b'`' {
        *quoted = !*quoted;
    } else if b == b'.' && !*quoted {
        if current.is_empty() {
            return false;
        }
        if !push_split_part(parts, current, *literal_star) {
            return false;
        }
        *current = Vec::new();
        *literal_star = false;
    } else {
        if *quoted && b == b'*' {
            *literal_star = true;
        }
        current.push(b);
    }
    true
}

/// Split a FieldMask path into segments. A dot inside backticks is part of
/// the segment, and a quoted `*` is a literal map key rather than a wildcard.
fn split_path(raw: &Text) -> Option<Vec<Text>> {
    let bytes = raw.as_bytes();
    let mut parts = Vec::new();
    let mut current = Vec::new();
    let mut quoted = false;
    let mut literal_star = false;
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        i += 1;
        if !split_path_step(b, &mut parts, &mut current, &mut quoted, &mut literal_star) {
            return None;
        }
    }
    if quoted || current.is_empty() {
        return None;
    }
    if !push_split_part(&mut parts, &current, literal_star) {
        return None;
    }
    Some(parts)
}

fn segment_matches(a: &Text, b: &Text) -> bool {
    if *a == *b {
        return true;
    }
    if is_star_bytes(a.as_bytes()) {
        return true;
    }
    is_star_bytes(b.as_bytes())
}

/// Segment equality with a wildcard in the metadata or the mask.
fn segments_match(left: &[Text], right: &[Text]) -> bool {
    if left.len() != right.len() {
        return false;
    }
    let mut i = 0;
    while i < left.len() {
        if !segment_matches(&left[i], &right[i]) {
            return false;
        }
        i += 1;
    }
    true
}

fn segments_equal(left: &[Text], right: &[Text]) -> bool {
    if left.len() != right.len() {
        return false;
    }
    let mut i = 0;
    while i < left.len() {
        if left[i] != right[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// A path touches a guarded field when one names the other, or both agree
/// down to the shorter path, with `*` matching any collection element/key.
fn touches_parts(left: &[Text], right: &[Text]) -> bool {
    let n = if left.len() < right.len() {
        left.len()
    } else {
        right.len()
    };
    let mut i = 0;
    while i < n {
        if !segment_matches(&left[i], &right[i]) {
            return false;
        }
        i += 1;
    }
    true
}

fn touches_path(path: &Text, field: &Text) -> bool {
    let Some(a) = split_path(path) else {
        return false;
    };
    let Some(b) = split_path(field) else {
        return false;
    };
    touches_parts(&a, &b)
}

fn matching_field(fields: &[Field], parts: &[Text]) -> Option<usize> {
    let mut i = 0;
    while i < fields.len() {
        let Some(candidate) = split_path(&fields[i].path) else {
            i += 1;
            continue;
        };
        if segments_match(&candidate, parts) {
            return Some(i);
        }
        i += 1;
    }
    None
}

fn prefix_is_output_only(fields: &[Field], parts: &[Text], len: usize) -> bool {
    let mut prefix = Vec::new();
    let mut i = 0;
    while i < len {
        prefix.push(parts[i].clone());
        if let Some(index) = matching_field(fields, &prefix) {
            if fields[index].output_only {
                return true;
            }
        }
        i += 1;
    }
    false
}

fn path_writable(fields: &[Field], path: &Text) -> bool {
    let Some(parts) = split_path(path) else {
        return false;
    };
    if parts.is_empty() {
        return false;
    }
    let mut root = Vec::new();
    root.push(parts[0].clone());
    if matching_field(fields, &root).is_none() {
        return false;
    }
    !prefix_is_output_only(fields, &parts, parts.len())
}

fn valid_path(fields: &[Field], path: &Text) -> bool {
    let Some(parts) = split_path(path) else {
        return false;
    };
    if parts.is_empty() {
        return false;
    }
    let mut wildcards = 0;
    let mut i = 0;
    while i < parts.len() {
        if parts[i].is(b"*") {
            wildcards += 1;
            if wildcards > wildcard_depth_limit() {
                return false;
            }
            if i > 0 {
                let mut parent = Vec::new();
                let mut j = 0;
                while j < i {
                    parent.push(parts[j].clone());
                    j += 1;
                }
                if let Some(index) = matching_field(fields, &parent) {
                    if !fields[index].collection {
                        return false;
                    }
                }
            }
        }
        i += 1;
    }
    true
}

fn valid_paths(fields: &[Field], paths: &[Text], maximum: usize) -> bool {
    if paths.len() > maximum {
        return false;
    }
    let mut i = 0;
    while i < paths.len() {
        if !valid_path(fields, &paths[i]) {
            return false;
        }
        i += 1;
    }
    true
}

fn populated_is_leaf(fields: &[Field], path: &Text) -> bool {
    let Some(parts) = split_path(path) else {
        return false;
    };
    match matching_field(fields, &parts) {
        Some(index) => {
            let field = &fields[index];
            !field.message || field.collection || field.oneof.is_some()
        }
        None => true,
    }
}

fn populated_leaves(fields: &[Field], paths: &[Text]) -> Vec<Text> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < paths.len() {
        if populated_is_leaf(fields, &paths[i]) && path_writable(fields, &paths[i]) {
            out.push(paths[i].clone());
        }
        i += 1;
    }
    out
}

fn maybe_push_writable(fields: &[Field], index: usize, out: &mut Vec<Text>) {
    if !fields[index].output_only && path_writable(fields, &fields[index].path) {
        out.push(fields[index].path.clone());
    }
}

fn all_writable(fields: &[Field]) -> Vec<Text> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < fields.len() {
        maybe_push_writable(fields, i, &mut out);
        i += 1;
    }
    out
}

fn utf16_units(text: &Text) -> Vec<u16> {
    let bytes = text.as_bytes();
    let mut units = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        let b0 = bytes[i];
        if b0 < 0x80 {
            units.push(b0 as u16);
            i += 1;
        } else if b0 < 0xE0 && i + 1 < bytes.len() {
            let cp = ((b0 % 32) as u32) * 64 + ((bytes[i + 1] % 64) as u32);
            units.push(cp as u16);
            i += 2;
        } else if b0 < 0xF0 && i + 2 < bytes.len() {
            let cp = ((b0 % 16) as u32) * 4096
                + ((bytes[i + 1] % 64) as u32) * 64
                + ((bytes[i + 2] % 64) as u32);
            if cp < 0x1_0000 {
                units.push(cp as u16);
            } else {
                let rest = cp - 0x1_0000;
                units.push((0xD800 + (rest / 1024)) as u16);
                units.push((0xDC00 + (rest % 1024)) as u16);
            }
            i += 3;
        } else if i + 3 < bytes.len() {
            let cp = ((b0 % 8) as u32) * 262_144
                + ((bytes[i + 1] % 64) as u32) * 4096
                + ((bytes[i + 2] % 64) as u32) * 64
                + ((bytes[i + 3] % 64) as u32);
            let rest = cp - 0x1_0000;
            units.push((0xD800 + (rest / 1024)) as u16);
            units.push((0xDC00 + (rest % 1024)) as u16);
            i += 4;
        } else {
            units.push(0xFFFD);
            i += 1;
        }
    }
    units
}

fn compare_text(left: &Text, right: &Text) -> Ordering {
    let a = utf16_units(left);
    let b = utf16_units(right);
    let n = if a.len() < b.len() { a.len() } else { b.len() };
    let mut i = 0;
    while i < n {
        if a[i] < b[i] {
            return Ordering::Less;
        }
        if a[i] > b[i] {
            return Ordering::Greater;
        }
        i += 1;
    }
    if a.len() < b.len() {
        Ordering::Less
    } else if a.len() > b.len() {
        Ordering::Greater
    } else {
        Ordering::Equal
    }
}

fn insert_ordered(paths: &mut Vec<Text>, at: usize) {
    let mut i = at;
    while i > 0 && matches!(compare_text(&paths[i], &paths[i - 1]), Ordering::Less) {
        let a = paths[i].clone();
        let b = paths[i - 1].clone();
        paths[i] = b;
        paths[i - 1] = a;
        i -= 1;
    }
}

fn sort_paths(paths: &mut Vec<Text>) {
    let mut i = 1;
    while i < paths.len() {
        insert_ordered(paths, i);
        i += 1;
    }
}

fn dedup_paths(paths: Vec<Text>) -> Vec<Text> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < paths.len() {
        if i == 0 || paths[i] != paths[i - 1] {
            out.push(paths[i].clone());
        }
        i += 1;
    }
    out
}

fn normalized(fields: &[Field], paths: Vec<Text>) -> Vec<Text> {
    let mut kept = Vec::new();
    let mut i = 0;
    while i < paths.len() {
        if path_writable(fields, &paths[i]) {
            kept.push(paths[i].clone());
        }
        i += 1;
    }
    sort_paths(&mut kept);
    dedup_paths(kept)
}

fn mask_has_wildcard(paths: &[Text]) -> bool {
    let mut i = 0;
    while i < paths.len() {
        if paths[i].is(b"*") {
            return true;
        }
        i += 1;
    }
    false
}

fn split_mask_paths(mask: &[Text]) -> Option<Vec<Text>> {
    let mut paths = Vec::new();
    let mut i = 0;
    while i < mask.len() {
        if split_path(&mask[i]).is_none() {
            return None;
        }
        paths.push(mask[i].clone());
        i += 1;
    }
    Some(paths)
}

fn touches_any(paths: &[Text], field: &Text) -> bool {
    let mut i = 0;
    while i < paths.len() {
        if touches_path(&paths[i], field) {
            return true;
        }
        i += 1;
    }
    false
}

fn same_parent(left: &[Text], right: &[Text]) -> bool {
    if left.len() != right.len() || left.is_empty() {
        return false;
    }
    let (l_head, _) = left.split_at(left.len() - 1);
    let (r_head, _) = right.split_at(right.len() - 1);
    segments_equal(l_head, r_head)
}

fn clone_texts(items: &[Text]) -> Vec<Text> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < items.len() {
        out.push(items[i].clone());
        i += 1;
    }
    out
}

fn maybe_push_oneof_sibling(
    fields: &[Field],
    arm_index: usize,
    other_index: usize,
    group: &Text,
    arm_parts: &[Text],
    out: &mut Vec<Text>,
) {
    if other_index == arm_index {
        return;
    }
    let Some(other_group) = &fields[other_index].oneof else {
        return;
    };
    if *other_group != *group || fields[other_index].path == fields[arm_index].path {
        return;
    }
    if let Some(parts) = split_path(&fields[other_index].path) {
        if same_parent(arm_parts, &parts) {
            out.push(fields[other_index].path.clone());
        }
    }
}

fn push_oneof_siblings(
    fields: &[Field],
    arm_index: usize,
    group: &Text,
    arm_parts: &[Text],
    out: &mut Vec<Text>,
) {
    let mut j = 0;
    while j < fields.len() {
        maybe_push_oneof_sibling(fields, arm_index, j, group, arm_parts, out);
        j += 1;
    }
}

fn maybe_add_oneof_arm(
    fields: &[Field],
    index: usize,
    written: &[Text],
    population: Option<&[Text]>,
    check_population: bool,
    out: &mut Vec<Text>,
) {
    let Some(group) = &fields[index].oneof else {
        return;
    };
    let Some(arm_parts) = split_path(&fields[index].path) else {
        return;
    };
    if !touches_any(written, &fields[index].path) {
        return;
    }
    if check_population {
        if let Some(known) = population {
            if !touches_any(known, &fields[index].path) {
                return;
            }
        }
    }
    push_oneof_siblings(fields, index, group, &arm_parts, out);
}

fn add_oneof_siblings(
    fields: &[Field],
    written: &[Text],
    population: Option<&[Text]>,
    check_population: bool,
) -> Vec<Text> {
    let mut out = clone_texts(written);
    let mut i = 0;
    while i < fields.len() {
        maybe_add_oneof_arm(fields, i, written, population, check_population, &mut out);
        i += 1;
    }
    out
}

fn contains_permission(guards: &[Permission], candidate: &Permission) -> bool {
    let mut i = 0;
    while i < guards.len() {
        if guards[i].key == candidate.key {
            return true;
        }
        i += 1;
    }
    false
}

fn maybe_push_guard(fields: &[Field], index: usize, paths: &[Text], guards: &mut Vec<Permission>) {
    if fields[index].output_only || !path_writable(fields, &fields[index].path) {
        return;
    }
    let Some(permission) = &fields[index].guard else {
        return;
    };
    if touches_any(paths, &fields[index].path) && !contains_permission(guards, permission) {
        guards.push(permission.clone());
    }
}

fn triggered_guards(fields: &[Field], paths: &[Text]) -> Vec<Permission> {
    let mut guards = Vec::new();
    let mut i = 0;
    while i < fields.len() {
        maybe_push_guard(fields, i, paths, &mut guards);
        i += 1;
    }
    guards
}

fn population_known(fields: &[Field], selection: &Selection) -> Option<Vec<Text>> {
    match &selection.populated {
        Some(paths) => {
            if valid_paths(fields, paths, populated_limit()) {
                Some(populated_leaves(fields, paths))
            } else {
                None
            }
        }
        None => None,
    }
}

fn base_written(
    fields: &[Field],
    selection: &Selection,
    invalid_mask: bool,
    population: &Option<Vec<Text>>,
) -> Vec<Text> {
    if invalid_mask {
        return all_writable(fields);
    }
    match &selection.mask {
        None => {
            if selection.upsert || matches!(&selection.mask, None) {
                match population {
                    Some(paths) => paths.clone(),
                    None => all_writable(fields),
                }
            } else {
                Vec::new()
            }
        }
        Some(mask) => {
            if mask_has_wildcard(mask) {
                all_writable(fields)
            } else {
                mask.clone()
            }
        }
    }
}

fn push_all_texts(dst: &mut Vec<Text>, src: &[Text]) {
    let mut i = 0;
    while i < src.len() {
        dst.push(src[i].clone());
        i += 1;
    }
}

fn path_prefix(bytes: &[u8], prefix: &[u8]) -> bool {
    if bytes.len() <= prefix.len() {
        return false;
    }
    let mut i = 0;
    while i < prefix.len() {
        if bytes[i] != prefix[i] {
            return false;
        }
        i += 1;
    }
    bytes[prefix.len()] == b'.'
}

fn collection_prefix(path: &Text) -> Option<Vec<u8>> {
    let prefix = path.as_bytes().to_vec();
    if prefix.is_empty() {
        return None;
    }
    Some(prefix)
}

fn expand_collection(fields: &[Field], paths: Vec<Text>, population: Option<&[Text]>) -> Vec<Text> {
    let Some(pop) = population else {
        return paths;
    };
    let mut out = Vec::new();
    let mut i = 0;
    while i < paths.len() {
        let path = &paths[i];
        let mut collection = false;
        let mut f = 0;
        while f < fields.len() {
            if fields[f].path == *path && fields[f].message && fields[f].collection {
                collection = true;
                break;
            }
            f += 1;
        }
        if collection {
            out.push(path.clone());
            if let Some(prefix) = collection_prefix(path) {
                let mut k = 0;
                while k < pop.len() {
                    if path_prefix(pop[k].as_bytes(), &prefix) {
                        out.push(pop[k].clone());
                    }
                    k += 1;
                }
            }
        } else {
            out.push(path.clone());
        }
        i += 1;
    }
    out
}

fn final_written(
    fields: &[Field],
    operation: Write,
    selection: &Selection,
    population: &Option<Vec<Text>>,
    mask: &Option<Vec<Text>>,
) -> Vec<Text> {
    let pop_slice: Option<&[Text]> = match population {
        Some(v) => Some(&**v),
        None => None,
    };
    match operation {
        Write::Create => match population {
            Some(paths) => clone_texts(paths),
            None => all_writable(fields),
        },
        Write::Replace => match mask {
            None => all_writable(fields),
            Some(_) => {
                let mut written = base_written(fields, selection, false, population);
                written = expand_collection(fields, written, pop_slice);
                if selection.upsert {
                    let create = match population {
                        Some(paths) => clone_texts(paths),
                        None => all_writable(fields),
                    };
                    push_all_texts(&mut written, &create);
                }
                add_oneof_siblings(fields, &written, pop_slice, mask.is_none())
            }
        },
        Write::Update => {
            let mut written = base_written(fields, selection, false, population);
            written = expand_collection(fields, written, pop_slice);
            if selection.upsert {
                let create = match population {
                    Some(paths) => clone_texts(paths),
                    None => all_writable(fields),
                };
                push_all_texts(&mut written, &create);
            }
            add_oneof_siblings(fields, &written, pop_slice, mask.is_none())
        }
    }
}

impl Writer {
    pub(crate) fn select(&self, selection: &Selection) -> Writes {
        let (invalid, mask_valid) = match &selection.mask {
            Some(paths) => {
                let bad = !valid_paths(&self.fields, paths, mask_limit());
                (bad, if bad { None } else { split_mask_paths(paths) })
            }
            None => (false, None),
        };
        let population = population_known(&self.fields, selection);
        let mask_for_effective = match &mask_valid {
            Some(v) => Some(clone_texts(v)),
            None => match &selection.mask {
                Some(v) => Some(clone_texts(v)),
                None => None,
            },
        };
        let mut paths = if invalid {
            all_writable(&self.fields)
        } else {
            final_written(
                &self.fields,
                self.operation,
                selection,
                &population,
                &mask_for_effective,
            )
        };
        if invalid {
            paths = all_writable(&self.fields);
        }
        let normalized_paths = normalized(&self.fields, paths);
        let guards = triggered_guards(&self.fields, &normalized_paths);
        Writes {
            paths: normalized_paths,
            guards,
            invalid,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::descriptor::{AccessClass, Binding, Permission, Target};

    fn text(value: &str) -> Text {
        Text::from(value)
    }

    fn permission(key: &str, operation: &str) -> Permission {
        Permission {
            key: text(key),
            resource_type: text("widgets.example/Widget"),
            operation: text(operation),
            class: AccessClass::Admin,
            explicit_only: false,
        }
    }

    fn field(
        path: &str,
        message: bool,
        collection: bool,
        output_only: bool,
        oneof: Option<&str>,
        guard: Option<Permission>,
    ) -> Field {
        Field {
            path: text(path),
            message,
            collection,
            map: false,
            output_only,
            oneof: match oneof {
                Some(value) => Some(text(value)),
                None => None,
            },
            guard,
        }
    }

    fn writer(operation: Write, fields: Vec<Field>) -> Writer {
        Writer {
            operation,
            body: text("widget"),
            binding: Binding {
                target: Target::Root,
                patterns: Vec::new(),
                per_item: false,
                wildcard_variables: Vec::new(),
            },
            fields,
            upsert_declared: false,
        }
    }

    fn selection(populated: Option<Vec<&str>>, mask: Option<Vec<&str>>, upsert: bool) -> Selection {
        Selection {
            populated: populated.map(|values| {
                let mut out = Vec::new();
                for value in values.iter() {
                    out.push(text(value));
                }
                out
            }),
            mask: mask.map(|values| {
                let mut out = Vec::new();
                for value in values.iter() {
                    out.push(text(value));
                }
                out
            }),
            upsert,
        }
    }

    fn path_strings(paths: &[Text]) -> Vec<String> {
        let mut out = Vec::new();
        for path in paths.iter() {
            out.push(String::from_utf8(path.as_bytes().to_vec()).unwrap());
        }
        out
    }

    fn guard_keys(guards: &[Permission]) -> Vec<String> {
        let mut out = Vec::new();
        for guard in guards.iter() {
            out.push(String::from_utf8(guard.key.as_bytes().to_vec()).unwrap());
        }
        out
    }

    fn sample_fields() -> Vec<Field> {
        vec![
            field("name", false, false, true, None, None),
            field("title", false, false, false, None, None),
            field(
                "owner",
                false,
                false,
                false,
                None,
                Some(permission("widgets.setOwner", "setOwner")),
            ),
            field("config", true, false, false, None, None),
            field(
                "config.owner",
                false,
                false,
                false,
                None,
                Some(permission("widgets.setOwner", "setOwner")),
            ),
            field(
                "config.secret",
                false,
                false,
                true,
                None,
                Some(permission("widgets.setSecret", "setSecret")),
            ),
            field("items", true, true, false, None, None),
            field(
                "items.*.owner",
                false,
                false,
                false,
                None,
                Some(permission("widgets.setItemOwner", "setItemOwner")),
            ),
            field("selection", true, false, false, Some("choice"), None),
            field(
                "selection.owner",
                false,
                false,
                false,
                Some("choice"),
                Some(permission("widgets.setOwner", "setOwner")),
            ),
            field("alternate", true, false, false, Some("choice"), None),
            field(
                "alternate.owner",
                false,
                false,
                false,
                Some("choice"),
                Some(permission("widgets.setAlternateOwner", "setAlternateOwner")),
            ),
            field("snapshot", true, false, true, None, None),
            field(
                "snapshot.owner",
                false,
                false,
                false,
                None,
                Some(permission("widgets.setSnapshotOwner", "setSnapshotOwner")),
            ),
        ]
    }

    #[test]
    fn create_uses_populated_non_output_only_fields() {
        let w = writer(Write::Create, sample_fields());
        let writes = w.select(&selection(
            Some(vec!["title", "owner", "config.owner"]),
            None,
            false,
        ));
        assert!(!writes.invalid);
        assert_eq!(
            path_strings(&writes.paths),
            vec!["config.owner", "owner", "title"]
        );
        assert_eq!(guard_keys(&writes.guards), vec!["widgets.setOwner"]);
    }

    #[test]
    fn create_unknown_population_fails_closed() {
        let w = writer(Write::Create, sample_fields());
        let writes = w.select(&selection(None, None, false));
        assert!(!writes.invalid);
        let keys = guard_keys(&writes.guards);
        assert!(keys.contains(&"widgets.setOwner".to_string()));
        assert!(keys.contains(&"widgets.setItemOwner".to_string()));
        assert!(keys.contains(&"widgets.setAlternateOwner".to_string()));
        assert!(!keys.contains(&"widgets.setSnapshotOwner".to_string()));
        assert!(!keys.contains(&"widgets.setSecret".to_string()));
    }

    #[test]
    fn update_distinguishes_omitted_empty_wildcard_and_explicit_masks() {
        let w = writer(Write::Update, sample_fields());
        let omitted = w.select(&selection(Some(vec!["title", "owner"]), None, false));
        assert_eq!(path_strings(&omitted.paths), vec!["owner", "title"]);
        assert_eq!(guard_keys(&omitted.guards), vec!["widgets.setOwner"]);

        let empty = w.select(&selection(
            Some(vec!["title", "owner"]),
            Some(vec![]),
            false,
        ));
        assert!(empty.paths.is_empty());
        assert!(empty.guards.is_empty());

        let wildcard = w.select(&selection(None, Some(vec!["*"]), false));
        assert!(path_strings(&wildcard.paths).contains(&"items.*.owner".to_string()));
        assert!(path_strings(&wildcard.paths).contains(&"title".to_string()));
        assert!(!path_strings(&wildcard.paths).contains(&"snapshot.owner".to_string()));

        let explicit = w.select(&selection(None, Some(vec!["title"]), false));
        assert_eq!(path_strings(&explicit.paths), vec!["title"]);
        assert!(explicit.guards.is_empty());
    }

    #[test]
    fn replace_without_mask_writes_everything_writable() {
        let w = writer(Write::Replace, sample_fields());
        let writes = w.select(&selection(Some(vec!["title"]), None, false));
        assert!(path_strings(&writes.paths).contains(&"items.*.owner".to_string()));
        assert!(path_strings(&writes.paths).contains(&"owner".to_string()));
        assert!(!path_strings(&writes.paths).contains(&"snapshot.owner".to_string()));
    }

    #[test]
    fn output_only_fields_are_stripped_at_every_depth() {
        let w = writer(Write::Update, sample_fields());
        let writes = w.select(&selection(
            None,
            Some(vec![
                "name",
                "config.secret",
                "snapshot",
                "snapshot.owner",
                "config",
            ]),
            false,
        ));
        assert_eq!(path_strings(&writes.paths), vec!["config"]);
        assert_eq!(guard_keys(&writes.guards), vec!["widgets.setOwner"]);
    }

    #[test]
    fn collection_and_map_replacement_triggers_element_guards() {
        let w = writer(Write::Update, sample_fields());
        let writes = w.select(&selection(None, Some(vec!["items"]), false));
        assert_eq!(path_strings(&writes.paths), vec!["items"]);
        assert_eq!(guard_keys(&writes.guards), vec!["widgets.setItemOwner"]);

        let entry = w.select(&selection(None, Some(vec!["items.foo.owner"]), false));
        assert_eq!(guard_keys(&entry.guards), vec!["widgets.setItemOwner"]);

        let wildcard = w.select(&selection(None, Some(vec!["items.*.owner"]), false));
        assert_eq!(guard_keys(&wildcard.guards), vec!["widgets.setItemOwner"]);
    }

    #[test]
    fn oneof_selection_clears_siblings_and_triggers_their_guards() {
        let w = writer(Write::Update, sample_fields());
        let writes = w.select(&selection(
            Some(vec!["selection", "selection.owner"]),
            Some(vec!["selection.owner"]),
            false,
        ));
        let paths = path_strings(&writes.paths);
        assert!(paths.contains(&"alternate".to_string()));
        assert!(!paths.contains(&"alternate.owner".to_string()));
        assert!(guard_keys(&writes.guards).contains(&"widgets.setAlternateOwner".to_string()));
        assert!(guard_keys(&writes.guards).contains(&"widgets.setOwner".to_string()));

        let create = writer(Write::Create, sample_fields()).select(&selection(
            Some(vec!["selection", "selection.owner"]),
            None,
            false,
        ));
        let create_paths = path_strings(&create.paths);
        assert!(!create_paths.contains(&"alternate".to_string()));
    }

    #[test]
    fn upsert_unions_populated_fields_and_fails_closed_when_unknown() {
        let w = writer(Write::Update, sample_fields());
        let known = w.select(&selection(
            Some(vec!["title", "owner"]),
            Some(vec!["items.owner"]),
            true,
        ));
        let paths = path_strings(&known.paths);
        assert!(paths.contains(&"title".to_string()));
        assert!(paths.contains(&"owner".to_string()));
        assert!(paths.contains(&"items.owner".to_string()));

        let unknown = w.select(&selection(None, Some(vec!["title"]), true));
        assert!(path_strings(&unknown.paths).contains(&"items.*.owner".to_string()));
        assert!(path_strings(&unknown.paths).contains(&"owner".to_string()));
    }

    #[test]
    fn invalid_masks_are_flagged_and_fail_closed() {
        let w = writer(Write::Update, sample_fields());
        for bad in [
            vec!["items..owner"],
            vec!["`items.owner"],
            vec!["title.*.owner"],
            vec!["items.*.*.*.*.*.*.*.*.*"],
        ] {
            let writes = w.select(&selection(None, Some(bad), false));
            assert!(writes.invalid);
            assert!(path_strings(&writes.paths).contains(&"owner".to_string()));
            assert!(guard_keys(&writes.guards).contains(&"widgets.setOwner".to_string()));
        }
        let too_many: Vec<&str> = vec!["title"; 1025];
        let writes = w.select(&selection(None, Some(too_many), false));
        assert!(writes.invalid);
    }

    #[test]
    fn quoted_star_is_a_literal_map_key_and_long_parent_paths_touch_guards() {
        let w = writer(Write::Update, sample_fields());
        let literal = w.select(&selection(None, Some(vec!["items.`*`.owner"]), false));
        assert!(!literal.invalid);
        assert_eq!(guard_keys(&literal.guards), vec!["widgets.setItemOwner"]);
        let parent = w.select(&selection(None, Some(vec!["config"]), false));
        assert_eq!(guard_keys(&parent.guards), vec!["widgets.setOwner"]);
    }
}
