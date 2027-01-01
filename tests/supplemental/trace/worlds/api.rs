//! What a service's descriptors say about its requests, and requests made
//! from that. A request is made once as a tree and written in either
//! encoding, so that the two can be compared.

use crate::trace::Session;
use crate::trace::choices::Choices;
use crate::trace::codec::val;
use crate::trace::val::{Val, con, fixture, text};
use authz::descriptor::{Catalog, Disposition, PartialSuccess, Resource};
use authz::request::Encoding;
use authz::{Atom, Name, Pattern};
use std::collections::HashMap;
use std::sync::OnceLock;

/// The wire format, as far as the generators need it.
pub mod wire {
    pub enum Value<'a> {
        Number(u64),
        Bytes(&'a [u8]),
        /// What follows any other tag, with its wire type. A group is a
        /// start, its fields and an end.
        Raw(u32, &'a [u8]),
    }

    fn varint(bytes: &mut &[u8]) -> Option<u64> {
        let mut value = 0;
        for shift in (0..64).step_by(7) {
            let (&byte, rest) = bytes.split_first()?;
            *bytes = rest;
            value |= u64::from(byte & 0x7f) << shift;
            if byte < 0x80 {
                return Some(value);
            }
        }
        None
    }

    /// The fields before the first that cannot be read.
    pub fn fields(mut bytes: &[u8]) -> Vec<(u32, Value<'_>)> {
        let mut out = Vec::new();
        while let Some(tag) = varint(&mut bytes) {
            let value = match tag & 7 {
                0 => varint(&mut bytes).map(Value::Number),
                2 => varint(&mut bytes)
                    .and_then(|length| bytes.split_at_checked(usize::try_from(length).ok()?))
                    .map(|(value, rest)| {
                        bytes = rest;
                        Value::Bytes(value)
                    }),
                kind @ (1 | 3..=5) => {
                    let length = [0, 8, 0, 0, 0, 4][kind as usize];
                    bytes.split_at_checked(length).map(|(value, rest)| {
                        bytes = rest;
                        Value::Raw(kind as u32, value)
                    })
                }
                _ => None,
            };
            let Some(value) = value else { break };
            out.push(((tag >> 3) as u32, value));
        }
        out
    }

    pub fn chunks(bytes: &[u8], number: u32) -> impl Iterator<Item = &[u8]> {
        fields(bytes)
            .into_iter()
            .filter_map(move |(found, value)| match value {
                Value::Bytes(bytes) if found == number => Some(bytes),
                _ => None,
            })
    }

    pub fn text(bytes: &[u8], number: u32) -> &str {
        let last = chunks(bytes, number).last().unwrap_or_default();
        std::str::from_utf8(last).unwrap_or_default()
    }

    pub fn numbers(bytes: &[u8], number: u32) -> impl Iterator<Item = u64> {
        fields(bytes)
            .into_iter()
            .filter_map(move |(found, value)| match value {
                Value::Number(value) if found == number => Some(value),
                _ => None,
            })
    }

    pub fn number(bytes: &[u8], number: u32) -> u64 {
        numbers(bytes, number).last().unwrap_or_default()
    }

    pub fn put_varint(mut value: u64, out: &mut Vec<u8>) {
        while value >= 0x80 {
            out.push(value as u8 | 0x80);
            value >>= 7;
        }
        out.push(value as u8);
    }

    pub fn put_number(number: u32, value: u64, out: &mut Vec<u8>) {
        put_varint(u64::from(number) << 3, out);
        put_varint(value, out);
    }

    pub fn put_tag(number: u32, kind: u32, out: &mut Vec<u8>) {
        put_varint(u64::from(number << 3 | kind), out);
    }

    pub fn put_bytes(number: u32, value: &[u8], out: &mut Vec<u8>) {
        put_varint(u64::from(number) << 3 | 2, out);
        put_varint(value.len() as u64, out);
        out.extend_from_slice(value);
    }
}

#[derive(Clone)]
enum Kind {
    /// The name of a resource, and which one if that is declared.
    Name(Option<usize>),
    Parent(Option<usize>),
    /// The final segment of a name.
    Id,
    Text,
    Number,
    Flag,
    /// Paths into a resource.
    Mask,
    Message(Vec<Field>),
}

#[derive(Clone)]
struct Field {
    number: u32,
    name: String,
    repeated: bool,
    oneof: Option<u64>,
    kind: Kind,
}

struct Rpc {
    path: String,
    /// Whether some name of a request can be a wildcard.
    takes_wildcards: bool,
    is_batch: bool,
    filters_items: bool,
    fields: Vec<Field>,
}

/// The names of one resource and of the collections that hold it. The plain
/// ones come first.
struct Names {
    own: Vec<String>,
    parents: Vec<String>,
}

pub struct Api {
    pub descriptors: Val,
    pub service: String,
    /// The name that its keys and denials use.
    pub domain: String,
    pub types: Vec<String>,
    pub keys: Vec<String>,
    pub operations: Vec<String>,
    /// Patterns of its resources and of their parents.
    pub levels: Vec<Pattern>,
    /// What a server must register, as fields of `Handlers`.
    pub handlers: [Vec<String>; 5],
    rpcs: Vec<Rpc>,
    resources: Vec<Names>,
    paths: Vec<String>,
}

const IDS: [&[&str]; 4] = [
    &["A", "C"],
    &["B", "B2", "-", "me"],
    &["w1", "w2", "-"],
    &["x"],
];
/// Rows to combine: the position in `IDS` of each variable's value.
const COMBINATIONS: &[[usize; 3]] = &[
    [0, 0, 0],
    [0, 0, 1],
    [0, 1, 0],
    [1, 0, 0],
    [0, 2, 0],
    [0, 3, 0],
    [0, 0, 2],
    [0, 2, 1],
];
/// Names that no pattern here matches, or that are not names.
const ODD: &[&str] = &[
    "",
    "companies/A",
    "other/x",
    "-",
    "companies//teams",
    "a/{b}",
];

fn names(resource: &Resource) -> Names {
    let mut own = Vec::new();
    let mut parents = Vec::new();
    for row in COMBINATIONS {
        for pattern in resource.patterns() {
            let mut ids = 0;
            let segments: Vec<&str> = pattern
                .atoms()
                .iter()
                .map(|atom| match atom {
                    Atom::Literal(text) => text,
                    Atom::Id(_) => {
                        let level = ids.min(3);
                        ids += 1;
                        IDS[level][row.get(level).map_or(0, |id| id % IDS[level].len())]
                    }
                })
                .collect();
            let parent = &segments[..segments.len().saturating_sub(2)];
            for (list, name) in [(&mut own, &segments[..]), (&mut parents, parent)] {
                let name = name.join("/");
                if !list.contains(&name) {
                    list.push(name);
                }
            }
        }
    }
    Names { own, parents }
}

struct Reader<'a> {
    messages: HashMap<String, &'a [u8]>,
    resources: &'a [Resource],
    paths: Vec<String>,
}

impl<'a> Reader<'a> {
    fn new(sets: &[&'a [u8]], resources: &'a [Resource]) -> Self {
        let mut messages = HashMap::new();
        let mut nested: Vec<(String, &[u8])> = Vec::new();
        for file in sets.iter().flat_map(|set| wire::chunks(set, 1)) {
            let package = wire::text(file, 2);
            nested.extend(wire::chunks(file, 4).map(|message| (format!(".{package}"), message)));
        }
        while let Some((outer, message)) = nested.pop() {
            let name = format!("{outer}.{}", wire::text(message, 1));
            nested.extend(wire::chunks(message, 3).map(|inner| (name.clone(), inner)));
            messages.insert(name, message);
        }
        Self {
            messages,
            resources,
            paths: Vec::new(),
        }
    }

    fn kind(&mut self, field: &[u8], depth: usize) -> Option<Kind> {
        let name = wire::text(field, 1);
        let reference = wire::chunks(field, 8)
            .flat_map(|options| wire::chunks(options, 1055))
            .next()
            .unwrap_or_default();
        let resource = |wanted: &str| {
            let find = |resource: &Resource| resource.resource_type() == wanted;
            self.resources.iter().position(find)
        };
        Some(match wire::number(field, 5) {
            9 if !wire::text(reference, 2).is_empty() => {
                Kind::Parent(resource(wire::text(reference, 2)))
            }
            9 if !wire::text(reference, 1).is_empty() => {
                Kind::Name(resource(wire::text(reference, 1)))
            }
            9 if name == "name" => Kind::Name(None),
            9 if name == "parent" => Kind::Parent(None),
            9 if name.ends_with("_id") => Kind::Id,
            9 => Kind::Text,
            5 => Kind::Number,
            8 => Kind::Flag,
            11 => match wire::text(field, 6) {
                ".google.protobuf.FieldMask" => Kind::Mask,
                other if depth == 0 || other.starts_with(".google.") => return None,
                other => {
                    let message = *self.messages.get(other)?;
                    let is_map =
                        wire::chunks(message, 7).any(|options| wire::number(options, 7) == 1);
                    if is_map {
                        return None;
                    }
                    Kind::Message(self.fields(message, depth - 1))
                }
            },
            _ => return None,
        })
    }

    fn fields(&mut self, message: &[u8], depth: usize) -> Vec<Field> {
        let mut out = Vec::new();
        for field in wire::chunks(message, 2) {
            let name = wire::text(field, 1).to_owned();
            if let Some(kind) = self.kind(field, depth) {
                if depth < 3 && !self.paths.contains(&name) {
                    self.paths.push(name.clone());
                }
                out.push(Field {
                    number: wire::number(field, 3) as u32,
                    repeated: wire::number(field, 4) == 3,
                    oneof: wire::numbers(field, 9).last(),
                    name,
                    kind,
                });
            }
        }
        out
    }
}

impl Api {
    /// Read the descriptors of a service that the crate accepts.
    pub fn read(sets: &[&[u8]], descriptors: Val, service: &str) -> Option<Self> {
        let catalog = Catalog::interpret(&sets.concat(), service).ok()?;
        let mut reader = Reader::new(sets, catalog.resources());
        let mut handlers: [Vec<String>; 5] = Default::default();
        let mut rpcs = Vec::new();
        for method in catalog.methods() {
            let path = method.rpc().to_owned();
            let [deployment, policies, filters, wildcards, partial] = &mut handlers;
            match method.disposition() {
                Disposition::HandlerPolicy(name) => policies.push(name.clone()),
                Disposition::Undeclared => deployment.push(path.clone()),
                _ => {}
            }
            if method.item_filter().is_some() {
                filters.push(path.clone());
            }
            let wild = method.requirements().iter().any(|requirement| {
                let binding = requirement.binding();
                matches!(binding.target(), authz::descriptor::Target::Resource(_))
                    && !binding.wildcard_variables().is_empty()
            });
            if wild {
                wildcards.push(path.clone());
            }
            if method
                .batch()
                .is_some_and(|batch| !matches!(batch.partial_success(), PartialSuccess::Never))
            {
                partial.push(path.clone());
            }
            let mut requirements = method.requirements().iter();
            let takes_wildcards = requirements
                .any(|requirement| !requirement.binding().wildcard_variables().is_empty());
            let input = format!(".{}", method.input_type().trim_start_matches('.'));
            let message = reader.messages.get(&input).copied().unwrap_or_default();
            rpcs.push(Rpc {
                path,
                takes_wildcards,
                is_batch: method.batch().is_some(),
                filters_items: method.item_filter().is_some(),
                fields: reader.fields(message, 4),
            });
        }
        let mut paths = reader.paths;
        paths.extend(["*", "missing", "", "a.b"].map(String::from));
        let mut keys = Vec::new();
        let mut operations: Vec<String> = Vec::new();
        for key in catalog.keys() {
            keys.push(key.permission().key().to_owned());
            operations.push(key.permission().operation().to_owned());
        }
        operations.dedup();
        let mut types: Vec<String> = Vec::new();
        let mut levels = Vec::new();
        for resource in catalog.resources() {
            types.push(resource.resource_type().into());
            for pattern in resource.patterns() {
                levels.push(pattern.clone());
            }
        }
        let domain = catalog.api_service().unwrap_or_default().to_owned();
        types.push(format!("{domain}/service"));
        let resources: Vec<Names> = catalog.resources().iter().map(names).collect();
        (!rpcs.is_empty() && !resources.is_empty() && !keys.is_empty()).then_some(Self {
            descriptors,
            service: service.into(),
            domain,
            types,
            keys,
            operations,
            levels,
            handlers,
            rpcs,
            resources,
            paths,
        })
    }

    /// The names that a resource field can take, whatever it declares.
    fn pool<'a>(
        &'a self,
        choices: &mut Choices<'_>,
        resource: Option<usize>,
        parents: bool,
    ) -> &'a [String] {
        let index = match resource {
            Some(index) if !choices.rarely(12) => index,
            _ => choices.below(self.resources.len()),
        };
        let names = &self.resources[index];
        if parents == choices.rarely(16) {
            &names.own
        } else {
            &names.parents
        }
    }

    pub fn name<'a>(&'a self, choices: &mut Choices<'_>) -> &'a str {
        self.spelling(choices, None, false)
    }

    pub fn parent<'a>(&'a self, choices: &mut Choices<'_>) -> &'a str {
        self.spelling(choices, None, true)
    }

    fn spelling<'a>(
        &'a self,
        choices: &mut Choices<'_>,
        resource: Option<usize>,
        parents: bool,
    ) -> &'a str {
        if choices.rarely(16) {
            return choices.pick(ODD);
        }
        let pool = self.pool(choices, resource, parents);
        &pool[spread(choices, pool.len())]
    }

    /// Every name that its resources and their parents have here.
    pub fn all_names(&self) -> impl Iterator<Item = &str> {
        self.resources
            .iter()
            .flat_map(|names| names.own.iter().chain(&names.parents))
            .map(String::as_str)
    }

    fn tree(&self, choices: &mut Choices<'_>, kind: &Kind) -> Tree {
        match kind {
            Kind::Name(resource) => Tree::Text(self.spelling(choices, *resource, false).into()),
            Kind::Parent(resource) => Tree::Text(self.spelling(choices, *resource, true).into()),
            Kind::Id => Tree::Text(choices.pick(&["w1", "w2", "w9", "", "-", "a/b"]).into()),
            Kind::Text => Tree::Text(choices.pick(&["x", ""]).into()),
            Kind::Number => Tree::Number(choices.pick(&[10, 0, -1])),
            Kind::Flag => Tree::Flag(!choices.rarely(3)),
            Kind::Mask => Tree::Mask(choices.list(3, |choices| {
                self.paths[choices.below(self.paths.len())].clone()
            })),
            Kind::Message(fields) => self.message(choices, fields),
        }
    }

    fn message(&self, choices: &mut Choices<'_>, fields: &[Field]) -> Tree {
        let mut present = Vec::new();
        let mut chosen = Vec::new();
        for (index, field) in fields.iter().enumerate() {
            // The first field is the address of most requests.
            if choices.rarely(if index == 0 { 10 } else { 3 }) {
                continue;
            }
            // ProtoJSON has no form for two members of one oneof.
            if field.oneof.is_some() && chosen.contains(&field.oneof) {
                continue;
            }
            chosen.push(field.oneof);
            let value = if field.repeated {
                Tree::List(choices.list(3, |choices| self.tree(choices, &field.kind)))
            } else {
                self.tree(choices, &field.kind)
            };
            present.push((field.number, field.name.clone(), value));
        }
        Tree::Message(present)
    }

    /// Whether an item of this RPC can fail while others succeed.
    pub fn may_be_partial(&self, rpc: &str) -> bool {
        self.handlers[4].iter().any(|path| path == rpc)
    }

    pub fn request(&self, choices: &mut Choices<'_>) -> Request {
        let rpc = &self.rpcs[choices.below(self.rpcs.len())];
        let mut tree = self.message(choices, &rpc.fields);
        if rpc.takes_wildcards && choices.rarely(2) {
            tree.widen(choices);
        }
        Request::new(rpc.path.clone(), tree)
    }

    /// The path of a string in the requests to an RPC, or one that may not be.
    pub fn text_path(&self, choices: &mut Choices<'_>, call: &Val) -> String {
        let mut fields = match self.rpc_of(call) {
            Some(rpc) => &rpc.fields[..],
            None => &[],
        };
        let mut path = String::new();
        while !fields.is_empty() {
            let field = &fields[choices.below(fields.len())];
            path.push_str(&field.name);
            path.push_str(if field.repeated { "[]" } else { "" });
            let Kind::Message(inner) = &field.kind else {
                return path;
            };
            path.push('.');
            fields = inner;
        }
        choices.pick(&["", "name", "missing", "name.name"]).into()
    }

    /// Mostly a well formed request.
    pub fn any_call(&self, choices: &mut Choices<'_>) -> Val {
        let request = self.request(choices);
        let encoding = choices.pick(ENCODINGS);
        if choices.rarely(24) {
            return call(&request.rpc, encoding, choices.bytes(16).to_vec());
        }
        if choices.rarely(32) {
            return call("missing.v1.Service/Method", encoding, request.protobuf);
        }
        request.call(encoding)
    }

    /// Whether a call is to a method that takes a list of items.
    pub fn is_batch(&self, call: &Val) -> bool {
        self.rpc_of(call).is_some_and(|rpc| rpc.is_batch)
    }

    /// Whether a call is to a standard Delete.
    pub fn is_delete(&self, call: &Val) -> bool {
        self.rpc_of(call)
            .is_some_and(|rpc| rpc.path.contains("/Delete"))
    }

    /// Whether a call is to a method that declares a filter for its results.
    pub fn filters_items(&self, call: &Val) -> bool {
        self.rpc_of(call).is_some_and(|rpc| rpc.filters_items)
    }

    fn rpc_of(&self, call: &Val) -> Option<&Rpc> {
        let [rpc, ..] = call.args("Call")? else {
            return None;
        };
        self.rpcs.iter().find(|known| text(&known.path) == *rpc)
    }

    /// Interpret its descriptors in a trace.
    pub fn interpret(&self, session: &mut Session) -> Option<Val> {
        let args = [self.descriptors.clone(), text(&self.service)];
        let made = session.call("descriptor::Catalog::interpret", args);
        made.slot().map(Val::Slot)
    }
}

/// An index, mostly near the front.
pub fn spread(choices: &mut Choices<'_>, length: usize) -> usize {
    let reach = if choices.rarely(3) {
        length
    } else {
        length.min(3)
    };
    choices.below(reach)
}

fn load(files: &[(&str, &str)]) -> Vec<Api> {
    let read = |(file, service): &(&str, &str)| {
        let (name, bytes) = fixture(file).expect("a listed fixture");
        Api::read(&[bytes], Val::File(name), service).expect("a fixture has a service")
    };
    files.iter().map(read).collect()
}

/// The fixtures that declare a service with several methods.
pub fn fixtures() -> &'static [Api] {
    static APIS: OnceLock<Vec<Api>> = OnceLock::new();
    APIS.get_or_init(|| {
        load(&[
            ("archetypes.pb", "widgets.v1.WidgetService"),
            ("suite.pb", "suite.v1.WidgetService"),
            ("partials.pb", "partials.v1.WidgetService"),
            ("delegation.pb", "shop.v1.Shop"),
            ("wellknown.pb", "wellknown.v1.WidgetService"),
            ("edition.pb", "wire.v1.WidgetService"),
        ])
    })
}

/// Releases of one service.
pub fn releases() -> &'static [Api] {
    static APIS: OnceLock<Vec<Api>> = OnceLock::new();
    APIS.get_or_init(|| {
        load(&[
            ("archetypes.pb", "widgets.v1.WidgetService"),
            ("widgets.pb", "widgets.v1.WidgetService"),
            ("get.pb", "widgets.v1.WidgetService"),
        ])
    })
}

#[derive(Clone)]
pub enum Tree {
    Text(String),
    Number(i32),
    Flag(bool),
    Mask(Vec<String>),
    Message(Vec<(u32, String, Tree)>),
    List(Vec<Tree>),
    Leaf(Leaf),
}

/// What a field holds, written in each encoding.
#[derive(Clone)]
pub struct Leaf {
    pub wires: Vec<Wire>,
    pub json: String,
    /// Its values as query parameters, if they can be.
    pub texts: Option<Vec<String>>,
}

/// What follows the tag of a field.
#[derive(Clone)]
pub enum Wire {
    Number(u64),
    Fixed64(u64),
    Fixed32(u32),
    Bytes(Vec<u8>),
    Group(Vec<u8>),
}

impl Wire {
    /// The value alone, as in a packed list.
    pub fn put(&self, out: &mut Vec<u8>) {
        match self {
            Self::Number(value) => wire::put_varint(*value, out),
            Self::Fixed64(value) => out.extend(value.to_le_bytes()),
            Self::Fixed32(value) => out.extend(value.to_le_bytes()),
            Self::Bytes(value) => {
                wire::put_varint(value.len() as u64, out);
                out.extend(value);
            }
            Self::Group(value) => out.extend(value),
        }
    }

    pub fn put_field(&self, number: u32, out: &mut Vec<u8>) {
        let kind = match self {
            Self::Number(_) => 0,
            Self::Fixed64(_) => 1,
            Self::Fixed32(_) => 5,
            Self::Bytes(_) => 2,
            Self::Group(_) => 3,
        };
        wire::put_tag(number, kind, out);
        self.put(out);
        if let Self::Group(_) = self {
            wire::put_tag(number, 4, out);
        }
    }
}

impl Tree {
    /// Whether both are masks, and one has a path unlike any of the other.
    fn masks_apart(&self, other: &Self) -> bool {
        let (Self::Mask(own), Self::Mask(top)) = (self, other) else {
            return false;
        };
        let alike = |one: &String, other: &String| {
            let (one, other) = (format!("{one}."), format!("{other}."));
            one.starts_with(&other) || other.starts_with(&one)
        };
        let unlike = |one: &[String], other: &[String]| {
            one.iter().any(|path| {
                !path.is_empty()
                    && !other.is_empty()
                    && other.iter().all(|known| !alike(path, known))
            })
        };
        unlike(own, top) || unlike(top, own)
    }

    /// Put a wildcard for one identifier of the first name.
    fn widen(&mut self, choices: &mut Choices<'_>) {
        let Self::Message(fields) = self else { return };
        if let Some((_, _, Self::Text(name))) = fields.first_mut() {
            let mut segments: Vec<&str> = name.split('/').collect();
            let ids = segments.len() / 2;
            if ids > 0 {
                segments[2 * choices.below(ids) + 1] = "-";
                *name = segments.join("/");
            }
        }
    }
}

fn camel(name: &str) -> String {
    let mut words = name.split('_');
    let mut out = words.next().unwrap_or_default().to_owned();
    for word in words.filter(|word| !word.is_empty()) {
        out.push_str(&word[..1].to_uppercase());
        out.push_str(&word[1..]);
    }
    out
}

impl Tree {
    fn has_empty_path(&self) -> bool {
        match self {
            Tree::Mask(paths) => paths.iter().any(String::is_empty),
            Tree::Message(fields) => fields.iter().any(|(_, _, value)| value.has_empty_path()),
            Tree::List(items) => items.iter().any(Tree::has_empty_path),
            _ => false,
        }
    }

    fn protobuf(&self, number: u32, out: &mut Vec<u8>) {
        match self {
            Tree::Text(text) => wire::put_bytes(number, text.as_bytes(), out),
            Tree::Number(value) => wire::put_number(number, i64::from(*value) as u64, out),
            Tree::Flag(value) => wire::put_number(number, u64::from(*value), out),
            Tree::Mask(paths) => {
                let mut body = Vec::new();
                for path in paths {
                    wire::put_bytes(1, path.as_bytes(), &mut body);
                }
                wire::put_bytes(number, &body, out);
            }
            Tree::Message(_) => wire::put_bytes(number, &self.fields(), out),
            Tree::List(items) => items.iter().for_each(|item| item.protobuf(number, out)),
            Tree::Leaf(leaf) => leaf
                .wires
                .iter()
                .for_each(|wire| wire.put_field(number, out)),
        }
    }

    /// The body of a message with its fields in another order and each single
    /// message in two parts, which a reader has to merge.
    fn scattered(&self, choices: &mut Choices<'_>) -> Vec<u8> {
        let Tree::Message(fields) = self else {
            return Vec::new();
        };
        let mut parts = Vec::new();
        for (number, _, value) in fields {
            if let Tree::Message(inner) = value {
                let (first, second) = inner.split_at(choices.below(inner.len() + 1));
                for half in [first, second] {
                    let mut part = Vec::new();
                    let half = Tree::Message(half.to_vec()).scattered(choices);
                    wire::put_bytes(*number, &half, &mut part);
                    parts.push(part);
                }
            } else {
                let mut part = Vec::new();
                value.protobuf(*number, &mut part);
                parts.push(part);
            }
        }
        let mut out = Vec::new();
        while !parts.is_empty() {
            out.extend(parts.remove(choices.below(parts.len())));
        }
        out
    }

    /// The query parameters for this value, unless some part has none.
    fn query(&self, name: &str, choices: &mut Choices<'_>, out: &mut Vec<String>) -> bool {
        let text = match self {
            Tree::Leaf(leaf) => {
                for text in leaf.texts.iter().flatten() {
                    out.push(format!("{name}={}", percent(choices, text, true)));
                }
                return leaf.texts.is_some();
            }
            Tree::Text(text) => text.clone(),
            Tree::Number(value) => value.to_string(),
            Tree::Flag(value) => value.to_string(),
            Tree::Mask(_) => self.json().trim_matches('"').to_owned(),
            Tree::Message(fields) => {
                return !fields.is_empty()
                    && fields.iter().fold(true, |all, (_, field, value)| {
                        value.query(&format!("{name}.{field}"), choices, out) && all
                    });
            }
            Tree::List(items) => {
                let single = |item: &Tree| !matches!(item, Tree::Message(_));
                return items.iter().fold(true, |all, item| {
                    all && single(item) && item.query(name, choices, out)
                });
            }
        };
        let name = if choices.rarely(4) {
            name.split('.').map(camel).collect::<Vec<_>>().join(".")
        } else {
            name.to_owned()
        };
        out.push(format!("{name}={}", percent(choices, &text, true)));
        true
    }

    /// The body of a message.
    fn fields(&self) -> Vec<u8> {
        let mut out = Vec::new();
        if let Tree::Message(fields) = self {
            for (number, _, value) in fields {
                value.protobuf(*number, &mut out);
            }
        }
        out
    }

    fn json(&self) -> String {
        match self {
            // Every text here is printable ASCII without quotes.
            Tree::Text(text) => format!("\"{text}\""),
            Tree::Leaf(leaf) => leaf.json.clone(),
            Tree::Number(value) => value.to_string(),
            Tree::Flag(value) => value.to_string(),
            Tree::Mask(paths) => {
                let path = |path: &String| path.split('.').map(camel).collect::<Vec<_>>().join(".");
                format!(
                    "\"{}\"",
                    paths.iter().map(path).collect::<Vec<_>>().join(",")
                )
            }
            Tree::Message(fields) => {
                let field = |(_, name, value): &(u32, String, Tree)| {
                    format!("\"{}\":{}", camel(name), value.json())
                };
                format!(
                    "{{{}}}",
                    fields.iter().map(field).collect::<Vec<_>>().join(",")
                )
            }
            Tree::List(items) => {
                format!(
                    "[{}]",
                    items.iter().map(Tree::json).collect::<Vec<_>>().join(",")
                )
            }
        }
    }
}

/// A request in both encodings.
pub struct Request {
    pub rpc: String,
    pub protobuf: Vec<u8>,
    pub json: String,
    /// ProtoJSON has no form for a mask with an empty path.
    pub has_both_forms: bool,
    tree: Tree,
}

impl Request {
    pub fn new(rpc: String, tree: Tree) -> Self {
        Self {
            rpc,
            protobuf: tree.fields(),
            json: tree.json(),
            has_both_forms: !tree.has_empty_path(),
            tree,
        }
    }

    pub fn call(&self, encoding: Encoding) -> Val {
        let body = match encoding {
            Encoding::Protobuf => self.protobuf.clone(),
            Encoding::ProtoJson => self.json.clone().into_bytes(),
        };
        call(&self.rpc, encoding, body)
    }

    /// The name in its `parent` field.
    pub fn parent(&self) -> Option<&str> {
        let Tree::Message(fields) = &self.tree else {
            return None;
        };
        fields.iter().find_map(|(_, name, value)| match value {
            Tree::Text(text) if name == "parent" => Some(&text[..]),
            _ => None,
        })
    }

    /// Whether an item's mask has a path that the mask of its batch neither
    /// has nor covers, nor the other way about, so that the two differ.
    pub fn has_two_masks(&self) -> bool {
        let Tree::Message(batch) = &self.tree else {
            return false;
        };
        let items = batch.iter().filter_map(|(_, _, value)| match value {
            Tree::List(items) => Some(items),
            _ => None,
        });
        items.flatten().any(|item| match item {
            Tree::Message(fields) => fields.iter().any(|(_, name, own)| {
                let top = batch.iter().find(|(_, other, _)| other == name);
                top.is_some_and(|(_, _, top)| own.masks_apart(top))
            }),
            _ => false,
        })
    }

    /// The same message in another valid encoding.
    pub fn respelled(&self, choices: &mut Choices<'_>, encoding: Encoding) -> Val {
        let body = match encoding {
            Encoding::Protobuf => self.tree.scattered(choices),
            Encoding::ProtoJson => spaced(choices, &self.json),
        };
        call(&self.rpc, encoding, body)
    }

    /// The same message as an HTTP request, with the route it takes.
    pub fn http(&self, choices: &mut Choices<'_>) -> Http {
        let Tree::Message(fields) = &self.tree else {
            unreachable!("a request is a message")
        };
        let mut rest: Vec<_> = fields.iter().collect();
        let mut path = "/v1/fixed".to_owned();
        let mut template = path.clone();
        let mut exact = self.has_both_forms;
        let named = rest.iter().position(|(_, _, value)| match value {
            Tree::Text(text) => Name::parse(text).is_ok(),
            _ => false,
        });
        if let Some(at) = named
            && !choices.rarely(12)
        {
            let (_, name, value) = rest.remove(at);
            let Tree::Text(text) = value else {
                unreachable!("only a text names")
            };
            let segments: Vec<&str> = text.split('/').collect();
            let shape = match choices.below(4) {
                0 if segments.len() == 1 => String::new(),
                1 => "=**".into(),
                2 if segments.len() > 1 => format!("={}/**", segments[0]),
                _ => {
                    let shape = segments
                        .iter()
                        .enumerate()
                        .map(|(index, segment)| if index % 2 == 0 { segment } else { "*" });
                    format!("={}", shape.collect::<Vec<_>>().join("/"))
                }
            };
            template = format!("/v1/{{{name}{shape}}}");
            let segments = segments
                .iter()
                .map(|segment| percent(choices, segment, false));
            path = format!("/v1/{}", segments.collect::<Vec<_>>().join("/"));
        }
        if choices.rarely(4) {
            template.push_str(":act");
            path.push_str(":act");
        }
        let has_body = !choices.rarely(3);
        let mut body = None;
        let mut content = Vec::new();
        if has_body && choices.rarely(2) {
            body = Some("*".to_owned());
            content = Tree::Message(rest.drain(..).cloned().collect())
                .json()
                .into_bytes();
        } else if has_body {
            let mapped = rest
                .iter()
                .position(|(_, _, value)| matches!(value, Tree::Message(_) | Tree::Text(_)));
            if let Some(at) = mapped {
                let (_, name, value) = rest.remove(at);
                body = Some(name.clone());
                content = value.json().into_bytes();
            }
        }
        let mut query = Vec::new();
        for (_, name, value) in rest {
            exact &= value.query(name, choices, &mut query);
        }
        if !query.is_empty() {
            path = format!("{path}?{}", query.join("&"));
        }
        Http {
            verb: if body.is_some() {
                choices.pick(&["Post", "Patch", "Put"])
            } else {
                choices.pick(&["Get", "Delete", "Post"])
            },
            template,
            body,
            target: path,
            content,
            exact,
        }
    }
}

pub struct Http {
    pub verb: &'static str,
    pub template: String,
    pub body: Option<String>,
    pub target: String,
    pub content: Vec<u8>,
    /// HTTP can carry the whole message.
    pub exact: bool,
}

/// Escape what a target cannot hold, and sometimes what it can.
fn percent(choices: &mut Choices<'_>, text: &str, query: bool) -> String {
    let mut out = String::new();
    for &byte in text.as_bytes() {
        let plain = byte.is_ascii_alphanumeric() || (query && matches!(byte, b'/' | b'.'));
        let plain = plain || byte == b'-' || byte == b'_';
        if query && byte == b' ' {
            out.push('+');
        } else if plain && !choices.rarely(32) {
            out.push(char::from(byte));
        } else {
            out.push_str(&format!("%{byte:02X}"));
        }
    }
    out
}

/// JSON with white space between its tokens. A text after the widest space
/// starts with an escape.
fn spaced(choices: &mut Choices<'_>, json: &str) -> Vec<u8> {
    const WIDE: &str = "\t\r ";
    let mut out = String::new();
    let mut quoted = false;
    let mut chars = json.chars();
    while let Some(next) = chars.next() {
        let edge = !quoted && "{}[]:,".contains(next);
        let space = |choices: &mut Choices<'_>| choices.pick(&["", "", " ", "\n", WIDE]);
        if edge {
            out.push_str(space(choices));
        }
        if quoted && next == '\\' {
            out.push(next);
            out.extend(chars.next());
            continue;
        }
        if quoted && next != '"' && out.ends_with("\t\r \"") {
            for unit in next.encode_utf16(&mut [0; 2]) {
                out.push_str(&format!("\\u{unit:04x}"));
            }
        } else {
            out.push(next);
        }
        if next == '"' {
            quoted = !quoted;
        }
        if edge {
            out.push_str(space(choices));
        }
    }
    out.into_bytes()
}

pub fn call(rpc: &str, encoding: Encoding, body: Vec<u8>) -> Val {
    con("Call", [text(rpc), val(encoding), Val::Bytes(body)])
}

pub const ENCODINGS: &[Encoding] = &[Encoding::Protobuf, Encoding::ProtoJson];
