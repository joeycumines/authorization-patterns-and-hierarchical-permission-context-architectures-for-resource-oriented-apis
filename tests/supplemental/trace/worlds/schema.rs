//! Services that no fixture declares. Each has a few resources and a few
//! methods, most of them valid, with one departure in some.

use super::api::{Api, fixtures, wire};
use crate::trace::choices::Choices;
use crate::trace::val::{Val, con, fixture};

pub const SERVICE: &str = "gen.v1.Service";

/// A message under construction.
#[derive(Default, Clone)]
pub struct Message(pub Vec<u8>);

impl Message {
    pub fn text(mut self, number: u32, value: &str) -> Self {
        wire::put_bytes(number, value.as_bytes(), &mut self.0);
        self
    }
    /// Text that is left out when empty.
    pub fn text_if(self, number: u32, value: &str) -> Self {
        if value.is_empty() {
            self
        } else {
            self.text(number, value)
        }
    }
    pub fn number(mut self, number: u32, value: u64) -> Self {
        wire::put_number(number, value, &mut self.0);
        self
    }
    pub fn flag(self, number: u32, value: bool) -> Self {
        if value { self.number(number, 1) } else { self }
    }
    pub fn message(mut self, number: u32, value: &Message) -> Self {
        wire::put_bytes(number, &value.0, &mut self.0);
        self
    }
    pub fn each<'a>(mut self, number: u32, values: impl IntoIterator<Item = &'a Message>) -> Self {
        for value in values {
            self = self.message(number, value);
        }
        self
    }
}

pub fn message() -> Message {
    Message::default()
}

struct Shape {
    resource: &'static str,
    plural: &'static str,
    singular: &'static str,
    patterns: &'static [&'static str],
}

const WIDGETS: &[&str] = &["companies/{company}/teams/{team}/widgets/{widget}"];
const SHAPES: &[Shape] = &[
    Shape {
        resource: "Widget",
        plural: "widgets",
        singular: "widget",
        patterns: WIDGETS,
    },
    Shape {
        resource: "Team",
        plural: "teams",
        singular: "team",
        patterns: &["companies/{company}/teams/{team}"],
    },
    Shape {
        resource: "Thing",
        plural: "things",
        singular: "thing",
        patterns: &["things/{thing}"],
    },
    Shape {
        resource: "Part",
        plural: "parts",
        singular: "part",
        patterns: &[
            "companies/{company}/parts/{part}",
            "things/{thing}/parts/{part}",
        ],
    },
    // Two patterns that match the same names, which a catalog refuses.
    Shape {
        resource: "Clash",
        plural: "widgets",
        singular: "clash",
        patterns: WIDGETS,
    },
];

pub const TEXT: u64 = 9;
const BOOL: u64 = 8;
const INT: u64 = 5;
const STRUCT: u64 = 11;

pub struct FieldOf {
    number: u32,
    body: Message,
    options: Message,
}

/// A field, whose options can still be added.
pub fn field(name: &str, number: u32, kind: u64, repeated: bool, of: &str) -> FieldOf {
    FieldOf {
        number,
        body: message()
            .text(1, name)
            .number(3, u64::from(number))
            .number(4, if repeated { 3 } else { 1 })
            .number(5, kind)
            .text_if(6, of),
        options: message(),
    }
}

impl FieldOf {
    /// Refer to a resource, or to the parent of one.
    pub fn refers(mut self, resource: &str, child: bool) -> Self {
        let target = format!("gen.example/{resource}");
        let reference = message().text(if child { 2 } else { 1 }, &target);
        self.options = self.options.message(1055, &reference);
        self
    }
    /// Set a feature of its edition.
    pub fn feature(mut self, number: u32, value: u64) -> Self {
        self.options = self.options.message(21, &message().number(number, value));
        self
    }
    /// Make it a member of the first oneof.
    pub fn member(mut self) -> Self {
        self.body = self.body.number(9, 0);
        self
    }
    pub fn guard(mut self, class: u64, operation: &str, explicit: bool) -> Self {
        let guard = message()
            .number(1, class)
            .text(2, operation)
            .flag(3, explicit);
        self.options = self.options.message(51003, &guard);
        self
    }
    fn done(self) -> Message {
        debug_assert!(self.number > 0);
        self.body.message(8, &self.options)
    }
}

pub fn define(name: &str, fields: Vec<FieldOf>) -> Message {
    let fields: Vec<_> = fields.into_iter().map(FieldOf::done).collect();
    message().text(1, name).each(2, &fields)
}

struct Builder<'a, 'b> {
    choices: &'a mut Choices<'b>,
    /// The odds of each departure from a plain, valid declaration.
    odds: usize,
    messages: Vec<Message>,
    methods: Vec<Message>,
    /// The standard methods that each resource has.
    taken: Vec<(&'static str, usize)>,
}

impl Builder<'_, '_> {
    fn odd(&mut self) -> bool {
        self.choices.rarely(self.odds)
    }

    fn resource(&mut self, shape: &Shape) {
        let mut options = message().text(1, &format!("gen.example/{}", shape.resource));
        for pattern in shape.patterns {
            options = options.text(2, pattern);
        }
        if self.odd() {
            options = options.text(
                2,
                self.choices.pick(&[
                    "-",
                    "*",
                    "things/{a}/{b}",
                    "x/{x}/x/{x}",
                    // Twice the same names in one resource.
                    shape.patterns[0],
                ]),
            );
        }
        if self.odd() {
            options = options.text(3, "title");
        }
        options = options.text(5, shape.plural);
        if !self.choices.rarely(8) {
            options = options.text(6, shape.singular);
        }
        let mut title = field("title", 2, TEXT, false, "");
        if self.choices.rarely(3) {
            let class = if self.odd() {
                0
            } else {
                1 + self.choices.below(2) as u64
            };
            let operation = if self.odd() { "Bad" } else { "setTitle" };
            title = title.guard(class, operation, self.choices.rarely(4));
        }
        let mut detail = field(
            "detail",
            3,
            STRUCT,
            self.choices.rarely(3),
            ".gen.v1.Detail",
        );
        if self.choices.rarely(8) {
            detail = detail.guard(2, "setDetail", false);
        }
        let fields = vec![field("name", 1, TEXT, false, ""), title, detail];
        let body = define(shape.resource, fields).message(7, &message().message(1053, &options));
        self.messages.push(body);
    }

    fn wildcards(&mut self, number: u32, mut to: Message, shape: &Shape) -> Message {
        if self.choices.rarely(2) {
            let variables: Vec<&str> = shape.patterns[0]
                .split(['{', '}'])
                .skip(1)
                .step_by(2)
                .collect();
            let index = self.choices.below(variables.len());
            to = to.text(
                number,
                if self.odd() {
                    "missing"
                } else {
                    variables[index]
                },
            );
        }
        to
    }

    /// A method, its request and its options, which are left out of an
    /// undeclared one.
    fn method(&mut self, name: &str, output: &str, request: Vec<FieldOf>, authz: Option<Message>) {
        let input = format!("{name}Request");
        self.messages.push(define(&input, request));
        let mut options = message();
        if let Some(authz) = &authz {
            options = options.message(51001, authz);
        }
        if self.odd() {
            options = options.number(34, 1 + self.choices.below(2) as u64);
        }
        if output == OPERATION && !self.choices.rarely(6) {
            let metadata = self
                .choices
                .pick(&["Progress", "gen.v1.Progress", "Plain", "Missing"]);
            let info = message().text(1, "Plain").text(2, metadata);
            options = options.message(1049, &info);
        }
        let streams =
            authz.is_some_and(|authz| authz.0.starts_with(&REQUIREMENTS)) && self.choices.rarely(8);
        let streams = streams || self.odd();
        self.methods.push(
            message()
                .text(1, name)
                .text(2, &format!(".gen.v1.{input}"))
                .text(3, output)
                .message(4, &options)
                .flag(6, streams),
        );
    }

    fn requirement(&mut self, shape: &Shape, targets: &[&str]) -> Message {
        let class = if self.odd() {
            0
        } else {
            1 + self.choices.below(6) as u64
        };
        let operation = self
            .choices
            .pick(&["use", "get", "list", "audit", "setTitle", "Use", ""]);
        let operation = if self.odd() {
            operation
        } else {
            self.choices.pick(&["use", "get", "audit"])
        };
        let mut out = message().number(1, class).text(2, operation);
        let mut target = "";
        match self.choices.below(8) {
            0 => out = out.message(4, &message()),
            1 => {}
            _ => {
                target = if self.odd() {
                    "missing"
                } else {
                    self.choices.pick(targets)
                };
                out = out.text(3, target);
            }
        }
        if self.choices.rarely(6) {
            out = out.text(5, &format!("gen.example/{}", shape.resource));
        }
        if self.choices.rarely(4) {
            out = out.text(6, if self.odd() { "missing" } else { "flag" });
        }
        out = out.flag(7, self.choices.rarely(6));
        // Only a read of one name can take a wildcard.
        if (class == 1 && target == "name") || self.odd() {
            out = self.wildcards(8, out, shape);
        }
        out.flag(9, self.choices.rarely(8))
    }

    fn standard(&mut self, shape: &Shape) {
        let resource = shape.resource;
        let own = format!(".gen.v1.{resource}");
        let one = |plural: bool| {
            if plural {
                format!("{resource}s")
            } else {
                resource.to_owned()
            }
        };
        let name = || field("name", 1, TEXT, false, "").refers(resource, false);
        let parent = || field("parent", 1, TEXT, false, "").refers(resource, true);
        let body = |number| {
            field(
                shape.singular,
                number,
                STRUCT,
                false,
                &format!(".gen.v1.{resource}"),
            )
        };
        let mask = |number| {
            field(
                "update_mask",
                number,
                STRUCT,
                false,
                ".google.protobuf.FieldMask",
            )
        };
        let flag = |label: &str, number| field(label, number, BOOL, false, "");
        let first = self.choices.below(9);
        // Each method of a service has a name of its own.
        let Some(form) = (0..9).map(|step| (first + step) % 9).find(|form| {
            let taken = self.taken.contains(&(resource, *form));
            !taken
        }) else {
            return;
        };
        self.taken.push((resource, form));
        let wildcards = if form < 2 || self.odd() {
            self.wildcards(1, message(), shape)
        } else {
            message()
        };
        let mut authz = message().message(1, &wildcards);
        if self.odd() {
            let extra = self.requirement(shape, &["name", "parent"]);
            authz = authz.message(3, &extra);
        }
        let (validates, upserts) = (self.choices.rarely(3), self.choices.rarely(3));
        let dry = |mut fields: Vec<FieldOf>, number| {
            if validates {
                fields.push(flag("validate_only", number));
            }
            if upserts {
                fields.push(flag("allow_missing", number + 1));
            }
            fields
        };
        let kind = ["Get", "List", "Create", "Update", "Delete"];
        let empty = ".google.protobuf.Empty";
        let (verb, output, fields) = match form {
            0 => ("Get", own, dry(vec![name()], 8)),
            1 => {
                let listing = format!("List{}Response", one(true));
                let items = field(shape.plural, 1, STRUCT, true, &own);
                self.messages.push(define(&listing, vec![items]));
                let fields = vec![parent(), field("page_size", 2, INT, false, "")];
                ("List", format!(".gen.v1.{listing}"), fields)
            }
            2 => {
                let id = field(&format!("{}_id", shape.singular), 3, TEXT, false, "");
                ("Create", own, dry(vec![parent(), body(2), id], 8))
            }
            3 => ("Update", own, dry(vec![body(1), mask(2)], 8)),
            4 => ("Delete", empty.into(), dry(vec![name()], 8)),
            batch => {
                let verb = [kind[0], kind[2], kind[3], kind[4]][(batch - 5) % 4];
                let item = format!("{verb}{resource}Item");
                let fields = match verb {
                    "Get" | "Delete" => vec![name()],
                    "Create" => vec![parent(), body(2)],
                    _ => vec![body(1), mask(2), flag("allow_missing", 3)],
                };
                self.messages.push(define(&item, fields));
                let label = format!("Batch{verb}{}", one(true));
                let response = format!("{label}Response");
                let items = field(shape.plural, 1, STRUCT, true, &own);
                self.messages.push(define(&response, vec![items]));
                let mut fields = vec![field(
                    "requests",
                    2,
                    STRUCT,
                    true,
                    &format!(".gen.v1.{item}"),
                )];
                if !self.choices.rarely(3) {
                    fields.insert(0, parent());
                }
                if self.choices.rarely(3) {
                    fields.push(mask(4));
                }
                if self.choices.rarely(3) {
                    fields.push(flag("return_partial_success", 5));
                }
                let output = if self.choices.rarely(2) {
                    OPERATION.into()
                } else {
                    format!(".gen.v1.{response}")
                };
                if self.choices.rarely(4) {
                    authz = authz.number(5, self.choices.below(4) as u64);
                }
                return self.method(&label, &output, fields, Some(authz));
            }
        };
        let label = if verb == "List" {
            format!("List{}", one(true))
        } else {
            format!("{verb}{resource}")
        };
        self.method(&label, &output, fields, Some(authz));
    }

    fn custom(&mut self, shape: &Shape, place: &Shape, index: usize) {
        let resource = shape.resource;
        // The parent can be that of another resource.
        let place = if self.choices.rarely(3) { place } else { shape };
        let fields = vec![
            field("name", 1, TEXT, false, "").refers(resource, false),
            field("parent", 2, TEXT, false, "").refers(place.resource, true),
            field("names", 3, TEXT, true, "").refers(resource, false),
            field("flag", 4, BOOL, false, ""),
            field("body", 5, STRUCT, false, &format!(".gen.v1.{resource}")),
            field("return_partial_success", 6, BOOL, false, ""),
            field("allow_missing", 7, BOOL, false, ""),
        ];
        let targets = ["name", "parent", "names[]", "body.name", "flag", "body"];
        let targets = if self.odd() {
            &targets[..]
        } else {
            &targets[..4]
        };
        let output = self
            .choices
            .pick(&[OPERATION, ".google.protobuf.Empty", ".gen.v1.Plain"]);
        let authz = match self.choices.below(16) {
            0 => Some(message().text(2, self.choices.pick(&["recheck", "other"]))),
            1 => None,
            2 if self.odd() => Some(message()),
            // A search whose items need the permission that it declares, and
            // which can also check a row or two.
            3 | 4 => {
                let search = message().number(1, 1).text(2, "search").text(3, "parent");
                let search = self.wildcards(8, search, shape);
                let many = self.choices.rarely(6);
                let field = if many { "names[]" } else { "name" };
                let get = message().number(1, 1).text(2, "get").text(3, field);
                let get = self
                    .wildcards(8, get, shape)
                    .flag(9, self.choices.rarely(4));
                let mut authz = message().message(3, &search).message(3, &get);
                if self.choices.rarely(3) {
                    let requirement = self.requirement(shape, targets);
                    authz = authz.message(3, &requirement);
                }
                Some(authz.text(4, "get"))
            }
            // Reads by a name that can be a wildcard, before other checks.
            7..10 => {
                let variables: Vec<&str> = shape.patterns[0]
                    .split(['{', '}'])
                    .skip(1)
                    .step_by(2)
                    .collect();
                let mut authz = message();
                for operation in ["get", "audit"] {
                    let mut read = message().number(1, 1).text(2, operation).text(3, "name");
                    for variable in &variables[..variables.len() - 1] {
                        read = read.text(8, variable);
                    }
                    authz = authz.message(3, &read);
                    if self.choices.rarely(2) {
                        break;
                    }
                }
                let other = message().text(2, "use");
                let other = match self.choices.below(4) {
                    0 => Some(other.number(1, 2).text(3, "parent")),
                    1 => Some(other.number(1, 1).text(3, "names[]")),
                    2 => Some(self.requirement(shape, targets)),
                    _ => None,
                };
                if let Some(other) = other {
                    authz = authz.message(3, &other);
                }
                Some(authz)
            }
            // A change to one resource that creates another, like a move.
            5 | 6 => {
                let class = self.choices.pick(&[3, 4, 5, 6]);
                let from = message().number(1, class).text(2, "take").text(3, "name");
                let to = message().number(1, 2).text(2, "put").text(3, "parent");
                Some(message().message(3, &from).message(3, &to))
            }
            _ => {
                let mut authz = message();
                for _ in 0..=self.choices.below(3) {
                    let requirement = self.requirement(shape, targets);
                    authz = authz.message(3, &requirement);
                }
                if self.choices.rarely(4) {
                    authz = authz.text(4, self.choices.pick(&["get", "use", "missing"]));
                }
                if self.choices.rarely(4) {
                    authz = authz.number(5, self.choices.below(4) as u64);
                }
                Some(authz)
            }
        };
        self.method(&format!("Act{index}"), output, fields, authz);
    }

    fn file(mut self) -> Vec<u8> {
        let count = 1 + self.choices.below(3);
        let last = if self.odd() { SHAPES.len() } else { 4 };
        let mut shapes: Vec<usize> = vec![self.choices.below(last)];
        for _ in 1..count {
            let next = self.choices.below(last);
            if !shapes.contains(&next) {
                shapes.push(next);
            }
        }
        for &shape in &shapes {
            self.resource(&SHAPES[shape]);
        }
        let methods = 1 + self.choices.below(5);
        for index in 0..methods {
            let shape = &SHAPES[shapes[self.choices.below(shapes.len())]];
            if self.choices.rarely(2) {
                let place = &SHAPES[shapes[self.choices.below(shapes.len())]];
                self.custom(shape, place, index);
            } else {
                self.standard(shape);
            }
        }
        let detail = vec![field("note", 1, TEXT, false, "").guard(1, "setNote", false)];
        let failures = field("failed_requests", 1, INT, false, "");
        self.messages.extend([
            define("Detail", detail),
            define("Plain", Vec::new()),
            define("Progress", vec![failures]),
        ]);
        let mut service = message();
        if !self.choices.rarely(3) {
            service = service.text(
                1,
                if self.odd() {
                    "bad name"
                } else {
                    "gen.example"
                },
            );
        }
        service = service.flag(2, self.choices.rarely(2));
        if self.choices.rarely(4) {
            for method in [
                "GetOperation",
                "CancelOperation",
                "ListOperations",
                "DeleteOperation",
                "WaitOperation",
            ] {
                let path = format!("google.longrunning.Operations/{method}");
                let entry = message().text(1, &path);
                service = service.message(
                    3,
                    &match self.choices.below(4) {
                        0 => entry.message(2, &message().text(2, "recheck")),
                        1 => entry.message(2, &message().text(2, "recheck")).number(3, 1),
                        _ => entry.number(4, 1),
                    },
                );
            }
        }
        let service = message()
            .text(1, "Service")
            .each(2, &self.methods)
            .message(3, &message().message(51002, &service));
        let mut file = message().text(1, "gen.proto").text(2, "gen.v1");
        for import in [
            "authz/v1/annotations.proto",
            "authz/v1/field_guards.proto",
            "google/api/resource.proto",
            "google/longrunning/operations.proto",
            "google/protobuf/empty.proto",
            "google/protobuf/field_mask.proto",
        ] {
            if !self.choices.rarely(self.odds * 8) {
                file = file.text(3, import);
            }
        }
        let file = file.each(4, &self.messages).message(6, &service);
        let syntax = if self.odd() { "proto2" } else { "proto3" };
        message().message(1, &file.text(12, syntax)).0
    }
}

const OPERATION: &str = ".google.longrunning.Operation";
/// The tag of `MethodAuthz.requirements`.
const REQUIREMENTS: [u8; 1] = [3 << 3 | 2];
const PRELUDE: &str = "prelude.pb";

/// The descriptors of a generated service, after everything they import.
pub fn descriptors(choices: &mut Choices<'_>, odds: usize) -> (Val, Vec<u8>) {
    let file = Builder {
        choices,
        odds,
        messages: Vec::new(),
        methods: Vec::new(),
        taken: Vec::new(),
    }
    .file();
    (
        con("cat", [Val::File(PRELUDE), Val::Bytes(file.clone())]),
        file,
    )
}

/// A generated service, unless the crate refuses it.
pub fn api(choices: &mut Choices<'_>) -> Option<Api> {
    let (value, file) = descriptors(choices, 64);
    let (_, prelude) = fixture(PRELUDE).expect("a listed fixture");
    Api::read(&[prelude, &file], value, SERVICE)
}

/// One of the fixtures, or, once in `odds`, a service made into `made`.
pub fn any<'a>(choices: &mut Choices<'_>, odds: usize, made: &'a mut Option<Api>) -> &'a Api {
    if choices.rarely(odds) {
        *made = (0..4).find_map(|_| api(choices));
    }
    let fixtures = fixtures();
    match made {
        Some(api) => api,
        None => &fixtures[choices.below(fixtures.len())],
    }
}
