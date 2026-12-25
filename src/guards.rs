//! Request-only Field Guard selection (§4.5).

use crate::descriptor::{Permission, Shape, Write, WriteField, Writer};
use alloc::string::String;
use alloc::vec::Vec;

fn mask_limit() -> usize {
    1024
}
fn populated_limit() -> usize {
    10_000
}
fn wildcard_depth_limit() -> usize {
    8
}

/// `None` means unavailable population, while `Some([])` is positive evidence
/// that nothing is populated. The masks are the write's own. No mask at all,
/// here or for the whole batch, means an omitted one, and an empty mask
/// writes nothing.
pub(crate) struct Selection {
    pub populated: Option<Vec<String>>,
    pub masks: Vec<Vec<String>>,
    pub upsert: bool,
}

/// What a mask for a whole batch adds to each of its writes. It is read once,
/// since a request can pair a long mask with many short items.
pub(crate) struct BatchMask {
    present: bool,
    valid: bool,
    written: Written,
}

pub(crate) struct Writes {
    pub guards: Vec<Permission>,
    pub fields: Vec<(usize, usize)>,
    pub invalid: bool,
}

fn is_star_bytes(b: &[u8]) -> bool {
    b.len() == 1 && b[0] == b'*'
}

/// Quoting affects only the interpretation of a whole `*` segment.
/// Move the completed component into the string rather than copying it.
fn component(bytes: Vec<u8>, literal_star: bool) -> Option<String> {
    if bytes.is_empty() {
        return None;
    }
    if literal_star && is_star_bytes(&bytes) {
        return Some(String::from("`*`"));
    }
    match String::from_utf8(bytes) {
        Ok(value) => Some(value),
        Err(_) => None,
    }
}

fn split_path_step(
    b: u8,
    parts: &mut Vec<String>,
    mut current: Vec<u8>,
    quoted: &mut bool,
    literal_star: &mut bool,
) -> Option<Vec<u8>> {
    if b == b'`' {
        *quoted = !*quoted;
    } else if b == b'.' && !*quoted {
        let Some(part) = component(current, *literal_star) else {
            return None;
        };
        parts.push(part);
        *literal_star = false;
        return Some(Vec::new());
    } else {
        if *quoted && b == b'*' {
            *literal_star = true;
        }
        current.push(b);
    }
    Some(current)
}

/// A dot inside backticks belongs to the current segment, not the path.
fn split_path(raw: &str) -> Option<Vec<String>> {
    let mut parts = Vec::new();
    let mut current = Vec::new();
    let mut quoted = false;
    let mut literal_star = false;
    for &b in raw.as_bytes() {
        let Some(next) = split_path_step(b, &mut parts, current, &mut quoted, &mut literal_star)
        else {
            return None;
        };
        current = next;
    }
    if quoted {
        return None;
    }
    let Some(part) = component(current, literal_star) else {
        return None;
    };
    parts.push(part);
    Some(parts)
}

fn insert_index(values: &mut Vec<usize>, index: usize) {
    if !values.contains(&index) {
        values.push(index);
    }
}

fn insert_indices(values: &mut Vec<usize>, indices: &[usize]) {
    for index in indices {
        insert_index(values, *index);
    }
}

/// What a request writes. A field in `fields` is written itself or encloses
/// a written one. Every field of a message in `whole` is written.
struct Written {
    fields: Vec<(usize, usize)>,
    whole: Vec<usize>,
}

impl Written {
    fn copy(&self) -> Self {
        let mut fields = Vec::new();
        for (message, member) in self.fields.iter() {
            fields.push((*message, *member));
        }
        let mut whole = Vec::new();
        for message in self.whole.iter() {
            whole.push(*message);
        }
        Self { fields, whole }
    }
}

impl Written {
    fn add_field(&mut self, message: usize, member: usize) {
        for field in self.fields.iter() {
            if field.0 == message && field.1 == member {
                return;
            }
        }
        self.fields.push((message, member));
    }

    fn has_field(&self, message: usize, member: usize) -> bool {
        for field in self.fields.iter() {
            if field.0 == message && field.1 == member {
                return true;
            }
        }
        false
    }

    fn add_member(&mut self, message: usize, member: usize, value: &WriteField) {
        if !value.excluded {
            self.add_field(message, member);
            if let Some(child) = value.child {
                insert_index(&mut self.whole, child);
            }
        }
    }
}

/// Where a path may stand after some of its segments. A wildcard can leave
/// it in several messages at once.
struct Position {
    /// Messages in which the next segment names a field.
    messages: Vec<usize>,
    /// Element messages of collections in which the next segment is a key.
    elements: Vec<usize>,
    /// The previous segment named a singular field.
    singular: bool,
}

fn no_position() -> Position {
    Position {
        messages: Vec::new(),
        elements: Vec::new(),
        singular: false,
    }
}

fn names(segment: &String, member: &WriteField) -> bool {
    segment.as_str() == "*" || member.name == *segment
}

fn in_oneof(member: &WriteField, group: &String) -> bool {
    match &member.oneof {
        Some(oneof) => *oneof == *group,
        None => false,
    }
}

/// Whether the rest of a path, which writes something from the positions in
/// `after`, does so through `member`.
fn continues(member: &WriteField, after: &Position) -> bool {
    let Some(child) = member.child else {
        return true;
    };
    if member.collection {
        after.elements.contains(&child)
    } else {
        after.messages.contains(&child)
    }
}

impl Shape {
    /// Setting one oneof member clears the others, which is also a write.
    fn clear_siblings(&self, message: usize, member: usize, written: &mut Written) -> bool {
        let Some(group) = &self.messages[message][member].oneof else {
            return false;
        };
        let mut cleared = false;
        let mut at = 0;
        while at < self.messages[message].len() {
            let sibling = &self.messages[message][at];
            if at != member && !sibling.excluded && in_oneof(sibling, group) {
                written.add_member(message, at, sibling);
                cleared = true;
            }
            at += 1;
        }
        cleared
    }

    fn step(&self, position: &Position, segment: &String) -> Position {
        let mut next = no_position();
        for element in position.elements.iter() {
            insert_index(&mut next.messages, *element);
        }
        for message in position.messages.iter() {
            for member in self.messages[*message].iter() {
                if names(segment, member) {
                    if !member.collection {
                        next.singular = true;
                    }
                    if let Some(child) = member.child {
                        if member.collection {
                            insert_index(&mut next.elements, child);
                        } else {
                            insert_index(&mut next.messages, child);
                        }
                    }
                }
            }
        }
        next
    }

    /// Whether `segment` and the rest of the path after it write anything in
    /// `message`, recording what they do. `after` holds the positions from
    /// which the rest of the path does write something.
    ///
    /// Every field the segment names is followed, except that naming an
    /// excluded one sets nothing: `*.owner` still writes `config.owner`
    /// when another field matched by `*` is output-only. A name the message
    /// does not have keeps the guards above it, so a path cannot escape them.
    fn writes_in(
        &self,
        message: usize,
        segment: &String,
        after: &Position,
        clears: bool,
        written: &mut Written,
    ) -> bool {
        let mut named = false;
        let mut writes = false;
        let mut at = 0;
        while at < self.messages[message].len() {
            let member = &self.messages[message][at];
            if names(segment, member) {
                named = true;
                if !member.excluded {
                    if clears && self.clear_siblings(message, at, written) {
                        writes = true;
                    }
                    if continues(member, after) {
                        written.add_field(message, at);
                        writes = true;
                    }
                }
            }
            at += 1;
        }
        writes || !named
    }

    /// The part of `position` from which `segment` and the rest of the path
    /// after it write anything, recording what they do.
    fn step_back(
        &self,
        position: &Position,
        segment: &String,
        after: &Position,
        clears: bool,
        written: &mut Written,
    ) -> Position {
        let mut before = no_position();
        for element in position.elements.iter() {
            if after.messages.contains(element) {
                before.elements.push(*element);
            }
        }
        for message in position.messages.iter() {
            if self.writes_in(*message, segment, after, clears, written) {
                before.messages.push(*message);
            }
        }
        before
    }

    /// Where a path stands before each of its segments and after the last.
    /// `None` means it uses `*` too often, or below a singular field, which
    /// has no elements to match.
    fn positions(&self, segments: &[String]) -> Option<Vec<Position>> {
        let mut start = no_position();
        if !self.messages.is_empty() {
            start.messages.push(0);
        }
        let mut positions = Vec::new();
        positions.push(start);
        let mut wildcards = 0;
        for segment in segments {
            let position = &positions[positions.len() - 1];
            if matches!(segment.as_str(), "*") {
                wildcards += 1;
                if position.singular || wildcards > wildcard_depth_limit() {
                    return None;
                }
            }
            let next = self.step(position, segment);
            positions.push(next);
        }
        Some(positions)
    }

    /// Walk back from the end of a path to learn which of its routes reached
    /// something writable, recording what they write.
    fn walk_back(
        &self,
        segments: &[String],
        positions: &[Position],
        clears: bool,
        written: &mut Written,
    ) {
        let mut at = segments.len();
        let mut after = no_position();
        insert_indices(&mut after.messages, &positions[at].messages);
        insert_indices(&mut after.elements, &positions[at].elements);
        while at > 0 {
            at -= 1;
            after = self.step_back(&positions[at], &segments[at], &after, clears, written);
        }
    }

    /// Record everything one path writes. `false` means the path is malformed
    /// or uses `*` where nothing can match it.
    fn write_path(&self, path: &String, clears: bool, written: &mut Written) -> bool {
        let Some(segments) = split_path(path) else {
            return false;
        };
        let Some(positions) = self.positions(&segments) else {
            return false;
        };
        // A path ending at a message writes all of it.
        insert_indices(&mut written.whole, &positions[segments.len()].messages);
        insert_indices(&mut written.whole, &positions[segments.len()].elements);
        self.walk_back(&segments, &positions, clears, written);
        true
    }

    fn write_paths(&self, paths: &[String], clears: bool, written: &mut Written) -> bool {
        for path in paths {
            if !self.write_path(path, clears, written) {
                return false;
            }
        }
        true
    }

    fn write_all(&self, written: &mut Written) {
        if !self.messages.is_empty() {
            insert_index(&mut written.whole, 0);
        }
    }

    /// A whole message includes the whole of every message below it.
    fn close(&self, written: &mut Written) {
        let mut at = 0;
        while at < written.whole.len() {
            let message = written.whole[at];
            for member in self.messages[message].iter() {
                if let Some(child) = member.child {
                    insert_index(&mut written.whole, child);
                }
            }
            at += 1;
        }
    }

    fn triggered(&self, written: &Written, fields: &mut Vec<(usize, usize)>) -> Vec<Permission> {
        let mut guards: Vec<Permission> = Vec::new();
        let mut message = 0;
        while message < self.messages.len() {
            let whole = written.whole.contains(&message);
            let mut at = 0;
            while at < self.messages[message].len() {
                if !self.messages[message][at].excluded && (whole || written.has_field(message, at))
                {
                    fields.push((message, at));
                    add_guard(&mut guards, &self.messages[message][at]);
                }
                at += 1;
            }
            message += 1;
        }
        guards
    }
}

fn add_guard(guards: &mut Vec<Permission>, member: &WriteField) {
    if let Some(guard) = &member.guard
        && !contains_permission(guards, guard)
    {
        guards.push(guard.clone());
    }
}

fn contains_permission(guards: &[Permission], candidate: &Permission) -> bool {
    for guard in guards {
        if guard.key == candidate.key {
            return true;
        }
    }
    false
}

fn replaces_everything(mask: &[String]) -> bool {
    for path in mask {
        if matches!(path.as_str(), "*") {
            return true;
        }
    }
    false
}

fn nothing_written() -> Written {
    Written {
        fields: Vec::new(),
        whole: Vec::new(),
    }
}

impl Writer {
    fn write_mask(&self, mask: &[String], written: &mut Written) -> bool {
        if mask.len() > mask_limit() {
            return false;
        }
        // A whole-resource mask may sit beside other paths, so check them all.
        let valid = self.shape.write_paths(mask, true, written);
        if replaces_everything(mask) {
            self.shape.write_all(written);
        }
        valid
    }

    /// Unavailable or excessive population writes everything.
    fn write_population(&self, populated: &Option<Vec<String>>, written: &mut Written) {
        // Creation has no earlier oneof member to clear.
        let clears = !matches!(self.operation, Write::Create);
        let known = match populated {
            Some(paths) => {
                paths.len() <= populated_limit() && self.shape.write_paths(paths, clears, written)
            }
            None => false,
        };
        if !known {
            self.shape.write_all(written);
        }
    }

    pub(crate) fn read_batch_mask(&self, mask: &Option<Vec<String>>) -> BatchMask {
        let mut written = nothing_written();
        let Some(paths) = mask else {
            return BatchMask {
                present: false,
                valid: true,
                written,
            };
        };
        let valid = self.write_mask(paths, &mut written);
        BatchMask {
            present: true,
            valid,
            written,
        }
    }

    /// The guards a request triggers (§4.5). An invalid mask triggers every
    /// guard, so reporting it later cannot reveal more than a full write would.
    pub(crate) fn select(&self, selection: &Selection, batch: &BatchMask) -> Writes {
        let mut written = batch.written.copy();
        let mut valid = batch.valid;
        let masked = batch.present || !selection.masks.is_empty();
        for mask in selection.masks.iter() {
            if !self.write_mask(mask, &mut written) {
                valid = false;
            }
        }
        if matches!(self.operation, Write::Create) {
            // A mask never narrows or extends a Create.
            written = nothing_written();
            self.write_population(&selection.populated, &mut written);
        } else if !masked && matches!(self.operation, Write::Replace) {
            self.shape.write_all(&mut written);
        } else if !masked || selection.upsert {
            self.write_population(&selection.populated, &mut written);
        }
        if !valid {
            self.shape.write_all(&mut written);
        }
        self.shape.close(&mut written);
        let mut fields = Vec::new();
        Writes {
            guards: self.shape.triggered(&written, &mut fields),
            fields,
            invalid: !valid,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::descriptor::{AccessClass, Binding, Permission, Target};

    fn text(value: &str) -> String {
        String::from(value)
    }

    fn plain(name: &str) -> WriteField {
        WriteField {
            name: text(name),
            child: None,
            collection: false,
            excluded: false,
            oneof: None,
            guard: None,
        }
    }

    fn guarded(name: &str, operation: &str) -> WriteField {
        WriteField {
            guard: Some(Permission {
                key: text(&format!("widgets.{operation}")),
                resource_type: text("widgets.example/Widget"),
                operation: text(operation),
                class: AccessClass::Admin,
                explicit_only: false,
            }),
            ..plain(name)
        }
    }

    fn message(name: &str, child: usize) -> WriteField {
        WriteField {
            child: Some(child),
            ..plain(name)
        }
    }

    fn output_only(name: &str) -> WriteField {
        WriteField {
            excluded: true,
            ..plain(name)
        }
    }

    /// ```text
    /// name (output only), title, owner, config { owner, secret (output only) },
    /// items[] { owner }, oneof choice { selection { owner } alternate { owner } },
    /// snapshot { .. } (output only)
    /// ```
    fn sample() -> Shape {
        let items = WriteField {
            collection: true,
            ..message("items", 2)
        };
        let choice = |name, child| WriteField {
            oneof: Some(text("choice")),
            ..message(name, child)
        };
        Shape {
            messages: vec![
                vec![
                    output_only("name"),
                    plain("title"),
                    guarded("owner", "setOwner"),
                    message("config", 1),
                    items,
                    choice("selection", 3),
                    choice("alternate", 4),
                    output_only("snapshot"),
                ],
                vec![guarded("owner", "setConfigOwner"), output_only("secret")],
                vec![guarded("owner", "setItemOwner")],
                vec![guarded("owner", "setSelectionOwner")],
                vec![guarded("owner", "setAlternateOwner")],
            ],
        }
    }

    const ALL: [&str; 5] = [
        "setOwner",
        "setConfigOwner",
        "setItemOwner",
        "setSelectionOwner",
        "setAlternateOwner",
    ];

    fn select(
        shape: Shape,
        operation: Write,
        populated: Option<&[&str]>,
        mask: Option<&[&str]>,
        upsert: bool,
    ) -> (Vec<String>, bool) {
        let texts = |values: &[&str]| values.iter().map(|value| text(value)).collect();
        let writer = Writer {
            operation,
            body: text("widget"),
            binding: Binding {
                target: Target::Root,
                patterns: Vec::new(),
                per_item: false,
                wildcard_variables: Vec::new(),
            },
            shape,
            upsert_declared: false,
        };
        let selection = Selection {
            populated: populated.map(texts),
            masks: mask.map(texts).into_iter().collect(),
            upsert,
        };
        let writes = writer.select(&selection, &writer.read_batch_mask(&None));
        // A mask for the whole batch means what the write's own mask means.
        let batch = writer.read_batch_mask(&mask.map(texts));
        let shared = writer.select(
            &Selection {
                populated: populated.map(texts),
                masks: Vec::new(),
                upsert,
            },
            &batch,
        );
        assert_eq!(shared.fields, writes.fields);
        assert_eq!(shared.invalid, writes.invalid);
        assert_eq!(shared.guards.len(), writes.guards.len());
        let guards = writes
            .guards
            .iter()
            .map(|guard| String::from_utf8(guard.operation.as_bytes().to_vec()).unwrap())
            .collect();
        (guards, writes.invalid)
    }

    fn update(mask: &[&str]) -> (Vec<String>, bool) {
        select(sample(), Write::Update, None, Some(mask), false)
    }

    fn guards(mask: &[&str]) -> Vec<String> {
        let (guards, invalid) = update(mask);
        assert!(!invalid, "{mask:?}");
        guards
    }

    #[test]
    fn create_uses_populated_fields_and_no_mask() {
        let create = |populated, mask| select(sample(), Write::Create, populated, mask, false);
        let (guards, invalid) = create(Some(&["title", "owner", "config.owner"]), None);
        assert_eq!(guards, ["setOwner", "setConfigOwner"]);
        assert!(!invalid);
        assert!(create(Some(&["title"]), Some(&["owner"])).0.is_empty());
        assert_eq!(create(None, None).0, ALL);
        // There is no earlier member for a new resource to clear.
        assert_eq!(
            create(Some(&["selection.owner"]), None).0,
            ["setSelectionOwner"]
        );
    }

    #[test]
    fn update_distinguishes_omitted_empty_wildcard_and_explicit_masks() {
        let populated: Option<&[&str]> = Some(&["title", "owner"]);
        let with = |mask| select(sample(), Write::Update, populated, mask, false).0;
        assert_eq!(with(None), ["setOwner"]);
        assert!(with(Some(&[])).is_empty());
        assert!(with(Some(&["title"])).is_empty());
        assert_eq!(with(Some(&["*"])), ALL);
    }

    #[test]
    fn replace_without_mask_writes_everything_writable() {
        let (guards, _) = select(sample(), Write::Replace, Some(&["title"]), None, false);
        assert_eq!(guards, ALL);
    }

    #[test]
    fn output_only_fields_are_stripped_at_every_depth() {
        assert!(guards(&["config.secret"]).is_empty());
        assert_eq!(guards(&["config"]), ["setConfigOwner"]);
        assert!(guards(&["name", "snapshot", "snapshot.owner"]).is_empty());
    }

    #[test]
    fn a_wildcard_still_writes_the_fields_beside_an_output_only_match() {
        assert_eq!(
            guards(&["*.owner"]),
            [
                "setOwner",
                "setConfigOwner",
                "setItemOwner",
                "setSelectionOwner",
                "setAlternateOwner"
            ]
        );
    }

    #[test]
    fn collections_and_their_elements_trigger_element_guards() {
        for mask in [
            "items",
            "items.*",
            "items.foo",
            "items.*.owner",
            "items.foo.owner",
        ] {
            assert_eq!(guards(&[mask]), ["setItemOwner"], "{mask}");
        }
        // Quoting makes `*` and a dot part of one map key.
        assert_eq!(guards(&["items.`*`.owner"]), ["setItemOwner"]);
        assert_eq!(guards(&["items.`a.b`.owner"]), ["setItemOwner"]);
        assert!(guards(&["items.foo.other"]).is_empty());
    }

    #[test]
    fn a_guard_on_a_message_covers_unknown_names_but_not_output_only_ones() {
        // profile[guard] { bio, score (output only) }
        let shape = || Shape {
            messages: vec![
                vec![WriteField {
                    child: Some(1),
                    ..guarded("profile", "setProfile")
                }],
                vec![plain("bio"), output_only("score")],
            ],
        };
        let with = |mask: &str| select(shape(), Write::Update, None, Some(&[mask]), false).0;
        for mask in ["profile", "profile.bio", "profile.unknown"] {
            assert_eq!(with(mask), ["setProfile"], "{mask}");
        }
        assert!(with("profile.score").is_empty());
    }

    #[test]
    fn selecting_a_oneof_member_clears_its_siblings() {
        assert_eq!(
            guards(&["selection.owner"]),
            ["setSelectionOwner", "setAlternateOwner"]
        );
        let omitted = select(sample(), Write::Update, Some(&["selection"]), None, false);
        assert_eq!(omitted.0, ["setSelectionOwner", "setAlternateOwner"]);
    }

    #[test]
    fn naming_an_output_only_oneof_member_clears_nothing() {
        // oneof state { draft[guard], seal (output only) { mark } }
        let shape = || {
            let state = |member| WriteField {
                oneof: Some(text("state")),
                ..member
            };
            Shape {
                messages: vec![
                    vec![
                        state(guarded("draft", "setDraft")),
                        state(WriteField {
                            child: Some(1),
                            ..output_only("seal")
                        }),
                    ],
                    vec![plain("mark")],
                ],
            }
        };
        let with = |mask: &str| select(shape(), Write::Update, None, Some(&[mask]), false);
        for mask in ["seal", "seal.mark"] {
            assert_eq!(with(mask), (Vec::new(), false), "{mask}");
        }
        assert_eq!(with("draft").0, ["setDraft"]);
        let populated = select(shape(), Write::Update, Some(&["seal"]), None, false);
        assert!(populated.0.is_empty());
    }

    #[test]
    fn upsert_unions_populated_fields_and_fails_closed_when_unknown() {
        let upsert =
            |populated| select(sample(), Write::Update, populated, Some(&["items"]), true).0;
        assert_eq!(
            upsert(Some(&["title", "owner"])),
            ["setOwner", "setItemOwner"]
        );
        assert_eq!(upsert(None), ALL);
    }

    #[test]
    fn invalid_masks_are_flagged_and_fail_closed() {
        for mask in [
            "items..owner",
            "`items.owner",
            "title.*.owner",
            "snapshot.*",
            "items.*.*.*.*.*.*.*.*.*",
        ] {
            let (guards, invalid) = update(&[mask]);
            assert!(invalid, "{mask}");
            assert_eq!(guards, ALL, "{mask}");
        }
        assert!(!update(&["title"; 1024]).1);
        assert!(update(&["title"; 1025]).1);
    }

    #[test]
    fn a_recursive_message_reaches_every_guard_below_it() {
        // tree { tree, detail { owner } }
        let shape = || Shape {
            messages: vec![
                vec![message("tree", 1)],
                vec![message("tree", 1), message("detail", 2)],
                vec![guarded("owner", "setDetailOwner")],
            ],
        };
        let with = |mask| select(shape(), Write::Update, None, Some(mask), false).0;
        assert_eq!(with(&["tree"]), ["setDetailOwner"]);
        assert_eq!(with(&["tree.tree.tree.detail.owner"]), ["setDetailOwner"]);
        assert!(with(&["tree.other"]).is_empty());
    }
}
