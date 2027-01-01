//! The message types of a descriptor set, as far as requests need them.

use std::collections::BTreeMap;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Kind {
    Message(String),
    Enum(String),
    Text,
    Bytes,
    Bool,
    Float,
    Double,
    /// Signed or unsigned, and whether it is written with zigzag.
    Integer {
        signed: bool,
        zigzag: bool,
    },
    Fixed32 {
        signed: bool,
    },
    Fixed64 {
        signed: bool,
    },
    /// A group, or a message field written like one.
    Group(String),
}

#[derive(Clone, Debug)]
pub struct Field {
    pub name: String,
    pub json: String,
    pub number: u32,
    pub kind: Kind,
    pub repeated: bool,
    pub oneof: Option<u32>,
    /// Whether a default value that was written differs from none.
    pub explicit: bool,
}

const METADATA: &str = "google.rpc.ErrorInfo.MetadataEntry";

impl Field {
    fn plain(name: &str, number: u32, kind: Kind) -> Self {
        Self {
            name: name.into(),
            json: name.into(),
            number,
            kind,
            repeated: false,
            oneof: None,
            explicit: false,
        }
    }
}

#[derive(Clone, Debug, Default)]
pub struct Message {
    pub fields: Vec<Field>,
    pub is_map_entry: bool,
}

/// An RPC, with the main rule of its `google.api.http` option.
#[derive(Clone, Debug, Default)]
pub struct Rpc {
    pub input: String,
    pub output: String,
    pub verb: String,
    pub path: String,
    pub body: String,
}

#[derive(Default)]
pub struct Schema {
    /// By their names, as in `library.v1.LibraryService/GetBook`.
    pub rpcs: BTreeMap<String, Rpc>,
    pub messages: BTreeMap<String, Message>,
    /// The names and numbers of each enum.
    pub enums: BTreeMap<String, Vec<(String, i32)>>,
}

enum Raw<'a> {
    Number(u64),
    Bytes(&'a [u8]),
}

/// The fields of a message in its binary form. Descriptors come from Buf, so
/// anything malformed is an error of the harness.
fn read(mut from: &[u8]) -> Vec<(u32, Raw<'_>)> {
    fn varint(from: &mut &[u8]) -> u64 {
        let mut value = 0;
        for shift in (0..64).step_by(7) {
            let byte = from[0];
            *from = &from[1..];
            value |= u64::from(byte & 0x7f) << shift;
            if byte < 0x80 {
                break;
            }
        }
        value
    }
    let mut fields = Vec::new();
    while !from.is_empty() {
        let tag = varint(&mut from);
        let number = (tag >> 3) as u32;
        let size = match tag & 7 {
            0 => {
                fields.push((number, Raw::Number(varint(&mut from))));
                continue;
            }
            1 => 8,
            2 => varint(&mut from) as usize,
            5 => 4,
            other => panic!("wire type {other} in a descriptor"),
        };
        let (value, rest) = from.split_at(size);
        fields.push((number, Raw::Bytes(value)));
        from = rest;
    }
    fields
}

fn text(raw: &Raw) -> String {
    match raw {
        Raw::Bytes(bytes) => String::from_utf8(bytes.to_vec()).expect("a name"),
        Raw::Number(_) => String::new(),
    }
}

impl Rpc {
    fn route(&mut self, options: &[u8]) {
        const HTTP: u32 = 72_295_728;
        let rule = read(options)
            .into_iter()
            .find(|(number, _)| *number == HTTP);
        let Some((_, Raw::Bytes(rule))) = rule else {
            return;
        };
        for (number, raw) in read(rule) {
            let verb = match number {
                2 => "GET",
                3 => "PUT",
                4 => "POST",
                5 => "DELETE",
                6 => "PATCH",
                7 => {
                    self.body = text(&raw);
                    continue;
                }
                _ => continue,
            };
            (self.verb, self.path) = (verb.into(), text(&raw));
        }
    }
}

impl Schema {
    pub fn read(set: &[u8]) -> Self {
        let mut schema = Self::default();
        for (number, file) in read(set) {
            if let (1, Raw::Bytes(file)) = (number, file) {
                schema.file(file);
            }
        }
        // Every failure has one, and no file of the API needs to import it.
        let mut info = Message::default();
        for (name, number, kind) in [
            ("reason", 1, Kind::Text),
            ("domain", 2, Kind::Text),
            ("metadata", 3, Kind::Message(METADATA.into())),
        ] {
            info.fields.push(Field {
                repeated: number == 3,
                ..Field::plain(name, number, kind)
            });
        }
        schema.messages.insert("google.rpc.ErrorInfo".into(), info);
        let fields = vec![
            Field::plain("key", 1, Kind::Text),
            Field::plain("value", 2, Kind::Text),
        ];
        schema.messages.insert(
            METADATA.into(),
            Message {
                fields,
                is_map_entry: true,
            },
        );
        schema
    }

    fn file(&mut self, file: &[u8]) {
        let fields = read(file);
        let package = fields.iter().find(|(number, _)| *number == 2);
        let package = package.map(|(_, raw)| text(raw)).unwrap_or_default();
        for (number, raw) in &fields {
            match (number, raw) {
                (4, Raw::Bytes(message)) => self.message(&package, message),
                (5, Raw::Bytes(one)) => self.enumeration(&package, one),
                (6, Raw::Bytes(service)) => self.service(&package, service),
                _ => {}
            }
        }
    }

    fn service(&mut self, package: &str, bytes: &[u8]) {
        let fields = read(bytes);
        let name = fields.iter().find(|(number, _)| *number == 1);
        let service = join(package, &name.map(|(_, raw)| text(raw)).unwrap_or_default());
        for (number, raw) in &fields {
            let (2, Raw::Bytes(method)) = (number, raw) else {
                continue;
            };
            let (mut name, mut rpc) = (String::new(), Rpc::default());
            for (number, raw) in read(method) {
                match (number, raw) {
                    (1, raw) => name = text(&raw),
                    (2, raw) => rpc.input = text(&raw).trim_start_matches('.').into(),
                    (3, raw) => rpc.output = text(&raw).trim_start_matches('.').into(),
                    (4, Raw::Bytes(options)) => rpc.route(options),
                    _ => {}
                }
            }
            self.rpcs.insert(format!("{service}/{name}"), rpc);
        }
    }

    fn enumeration(&mut self, scope: &str, bytes: &[u8]) {
        let mut name = String::new();
        let mut values = Vec::new();
        for (number, raw) in read(bytes) {
            match (number, raw) {
                (1, raw) => name = join(scope, &text(&raw)),
                (2, Raw::Bytes(value)) => {
                    let (mut name, mut is) = (String::new(), 0);
                    for (number, raw) in read(value) {
                        match (number, raw) {
                            (1, raw) => name = text(&raw),
                            (2, Raw::Number(value)) => is = value as i32,
                            _ => {}
                        }
                    }
                    values.push((name, is));
                }
                _ => {}
            }
        }
        self.enums.insert(name, values);
    }

    fn message(&mut self, scope: &str, bytes: &[u8]) {
        let fields = read(bytes);
        let name = fields.iter().find(|(number, _)| *number == 1);
        let name = join(scope, &name.map(|(_, raw)| text(raw)).unwrap_or_default());
        let mut message = Message::default();
        for (number, raw) in &fields {
            match (number, raw) {
                (2, Raw::Bytes(one)) => message.fields.push(field(one)),
                (3, Raw::Bytes(one)) => self.message(&name, one),
                (4, Raw::Bytes(one)) => self.enumeration(&name, one),
                (7, Raw::Bytes(options)) => {
                    let set =
                        |(number, raw): &(u32, Raw)| matches!((number, raw), (7, Raw::Number(1)));
                    message.is_map_entry = read(options).iter().any(set);
                }
                _ => {}
            }
        }
        self.messages.insert(name, message);
    }

    /// The key and value of a map field.
    pub fn map_entry(&self, field: &Field) -> Option<(&Field, &Field)> {
        let Kind::Message(name) = &field.kind else {
            return None;
        };
        let entry = self.messages.get(name).filter(|entry| entry.is_map_entry)?;
        Some((&entry.fields[0], &entry.fields[1]))
    }
}

fn join(scope: &str, name: &str) -> String {
    if scope.is_empty() {
        name.into()
    } else {
        format!("{scope}.{name}")
    }
}

fn field(bytes: &[u8]) -> Field {
    let (mut name, mut json, mut type_name) = (String::new(), String::new(), String::new());
    let (mut number, mut label, mut kind, mut oneof, mut optional) = (0, 0, 0, None, false);
    for (tag, raw) in read(bytes) {
        match (tag, raw) {
            (1, raw) => name = text(&raw),
            (10, raw) => json = text(&raw),
            (6, raw) => type_name = text(&raw).trim_start_matches('.').into(),
            (3, Raw::Number(value)) => number = value as u32,
            (4, Raw::Number(value)) => label = value,
            (5, Raw::Number(value)) => kind = value,
            (9, Raw::Number(value)) => oneof = Some(value as u32),
            (17, Raw::Number(value)) => optional = value != 0,
            _ => {}
        }
    }
    Field {
        name,
        json,
        number,
        kind: match kind {
            1 => Kind::Double,
            2 => Kind::Float,
            3 | 5 => Kind::Integer {
                signed: true,
                zigzag: false,
            },
            4 | 13 => Kind::Integer {
                signed: false,
                zigzag: false,
            },
            6 => Kind::Fixed64 { signed: false },
            7 => Kind::Fixed32 { signed: false },
            8 => Kind::Bool,
            9 => Kind::Text,
            10 => Kind::Group(type_name),
            11 => Kind::Message(type_name),
            12 => Kind::Bytes,
            14 => Kind::Enum(type_name),
            15 => Kind::Fixed32 { signed: true },
            16 => Kind::Fixed64 { signed: true },
            _ => Kind::Integer {
                signed: true,
                zigzag: true,
            },
        },
        repeated: label == 3,
        explicit: label != 3 && (optional || oneof.is_some() || kind == 11),
        // The oneof of an optional field is not a real one.
        oneof: oneof.filter(|_| !optional),
    }
}
