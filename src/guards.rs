//! Writer metadata and request-only Field Guard selection (§4.5).

use crate::Text;
use crate::descriptor::{Binding, Permission};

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
    pub shape: Shape,
    pub upsert_declared: bool,
}

/// The writable part of a resource. Each message type appears once, however
/// many field paths reach it: listing the paths instead doubles the work for
/// every level of a message that names the next one twice, and never ends for
/// a recursive one. Types are in breadth-first order from the resource at
/// index zero, and fields in declaration order, which is the guard order.
pub(crate) struct Shape {
    pub messages: Vec<Vec<Member>>,
}

pub(crate) struct Member {
    pub name: Text,
    /// The message a write can continue into: the field's own type, or the
    /// element or map value type of a collection. An output-only field has
    /// none, because nothing below it is ever written.
    pub child: Option<usize>,
    pub collection: bool,
    pub output_only: bool,
    pub oneof: Option<Text>,
    pub guard: Option<Permission>,
}

/// `None` means unavailable population, while `Some([])` is positive evidence
/// that nothing is populated. No mask at all means an omitted one, and an
/// empty mask writes nothing.
pub(crate) struct Selection {
    pub populated: Option<Vec<Text>>,
    pub masks: Vec<Vec<Text>>,
    pub upsert: bool,
}

pub(crate) struct Writes {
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

fn contains_index(values: &[usize], index: usize) -> bool {
    for value in values {
        if *value == index {
            return true;
        }
    }
    false
}

fn insert_index(values: &mut Vec<usize>, index: usize) {
    if !contains_index(values, index) {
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

    fn add_member(&mut self, message: usize, member: usize, value: &Member) {
        if !value.output_only {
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

fn names(segment: &Text, member: &Member) -> bool {
    segment.is(b"*") || member.name == *segment
}

fn in_oneof(member: &Member, group: &Text) -> bool {
    match &member.oneof {
        Some(oneof) => *oneof == *group,
        None => false,
    }
}

/// Whether the rest of a path, which writes something from the positions in
/// `after`, does so through `member`.
fn continues(member: &Member, after: &Position) -> bool {
    let Some(child) = member.child else {
        return true;
    };
    if member.collection {
        contains_index(&after.elements, child)
    } else {
        contains_index(&after.messages, child)
    }
}

impl Shape {
    pub(crate) fn guards(&self) -> Vec<Permission> {
        let mut guards = Vec::new();
        for message in self.messages.iter() {
            for member in message.iter() {
                if let Some(guard) = &member.guard {
                    guards.push(guard.clone());
                }
            }
        }
        guards
    }

    pub(crate) fn member(&self, message: usize, name: &Text) -> Option<&Member> {
        if message >= self.messages.len() {
            return None;
        }
        for member in self.messages[message].iter() {
            if member.name == *name {
                return Some(member);
            }
        }
        None
    }

    /// Setting one oneof member clears the others, which is also a write.
    fn clear_siblings(&self, message: usize, member: usize, written: &mut Written) -> bool {
        let Some(group) = &self.messages[message][member].oneof else {
            return false;
        };
        let mut cleared = false;
        let mut at = 0;
        while at < self.messages[message].len() {
            let sibling = &self.messages[message][at];
            if at != member && !sibling.output_only && in_oneof(sibling, group) {
                written.add_member(message, at, sibling);
                cleared = true;
            }
            at += 1;
        }
        cleared
    }

    fn step(&self, position: &Position, segment: &Text) -> Position {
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
    /// output-only one sets nothing: `*.owner` still writes `config.owner`
    /// when another field matched by `*` is output-only. A name the message
    /// does not have keeps the guards above it, so a path cannot escape them.
    fn writes_in(
        &self,
        message: usize,
        segment: &Text,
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
                if !member.output_only {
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
        segment: &Text,
        after: &Position,
        clears: bool,
        written: &mut Written,
    ) -> Position {
        let mut before = no_position();
        for element in position.elements.iter() {
            if contains_index(&after.messages, *element) {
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
    fn positions(&self, segments: &[Text]) -> Option<Vec<Position>> {
        let mut start = no_position();
        if !self.messages.is_empty() {
            start.messages.push(0);
        }
        let mut positions = Vec::new();
        positions.push(start);
        let mut wildcards = 0;
        for segment in segments {
            let position = &positions[positions.len() - 1];
            if segment.is(b"*") {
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
        segments: &[Text],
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
    fn write_path(&self, path: &Text, clears: bool, written: &mut Written) -> bool {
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

    fn write_paths(&self, paths: &[Text], clears: bool, written: &mut Written) -> bool {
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

    fn triggered(&self, written: &Written) -> Vec<Permission> {
        let mut guards: Vec<Permission> = Vec::new();
        let mut message = 0;
        while message < self.messages.len() {
            let whole = contains_index(&written.whole, message);
            let mut at = 0;
            while at < self.messages[message].len() {
                if let Some(guard) = &self.messages[message][at].guard
                    && (whole || written.has_field(message, at))
                    && !contains_permission(&guards, guard)
                {
                    guards.push(guard.clone());
                }
                at += 1;
            }
            message += 1;
        }
        guards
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

fn replaces_everything(mask: &[Text]) -> bool {
    for path in mask {
        if path.is(b"*") {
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
    fn write_mask(&self, mask: &[Text], written: &mut Written) -> bool {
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
    fn write_population(&self, populated: &Option<Vec<Text>>, written: &mut Written) {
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

    /// The guards a request triggers (§4.5). An invalid mask triggers every
    /// guard, so reporting it later cannot reveal more than a full write would.
    pub(crate) fn select(&self, selection: &Selection) -> Writes {
        let mut written = nothing_written();
        let mut valid = true;
        for mask in selection.masks.iter() {
            if !self.write_mask(mask, &mut written) {
                valid = false;
            }
        }
        if matches!(self.operation, Write::Create) {
            // A mask never narrows or extends a Create.
            written = nothing_written();
            self.write_population(&selection.populated, &mut written);
        } else if selection.masks.is_empty() && matches!(self.operation, Write::Replace) {
            self.shape.write_all(&mut written);
        } else if selection.masks.is_empty() || selection.upsert {
            self.write_population(&selection.populated, &mut written);
        }
        if !valid {
            self.shape.write_all(&mut written);
        }
        self.shape.close(&mut written);
        Writes {
            guards: self.shape.triggered(&written),
            invalid: !valid,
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

    fn plain(name: &str) -> Member {
        Member {
            name: text(name),
            child: None,
            collection: false,
            output_only: false,
            oneof: None,
            guard: None,
        }
    }

    fn guarded(name: &str, operation: &str) -> Member {
        Member {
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

    fn message(name: &str, child: usize) -> Member {
        Member {
            child: Some(child),
            ..plain(name)
        }
    }

    fn output_only(name: &str) -> Member {
        Member {
            output_only: true,
            ..plain(name)
        }
    }

    /// ```text
    /// name (output only), title, owner, config { owner, secret (output only) },
    /// items[] { owner }, oneof choice { selection { owner } alternate { owner } },
    /// snapshot { .. } (output only)
    /// ```
    fn sample() -> Shape {
        let items = Member {
            collection: true,
            ..message("items", 2)
        };
        let choice = |name, child| Member {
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
        let writes = writer.select(&Selection {
            populated: populated.map(texts),
            masks: mask.map(texts).into_iter().collect(),
            upsert,
        });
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
                vec![Member {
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
            let state = |member| Member {
                oneof: Some(text("state")),
                ..member
            };
            Shape {
                messages: vec![
                    vec![
                        state(guarded("draft", "setDraft")),
                        state(Member {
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
