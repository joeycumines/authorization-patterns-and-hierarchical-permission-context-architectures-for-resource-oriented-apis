//! Requests as trees, and their two encodings.
//!
//! A tree is a JSON object with the protobuf names of the fields. Lists are
//! arrays, maps are objects, enums are numbers, and a field mask is a message
//! with `paths`.

use super::random::Random;
use super::schema::{Field, Kind, Schema};
use serde_json::{Map, Value, json};

pub const MASK: &str = "google.protobuf.FieldMask";

/// Field masks aside, no request needs a message with a JSON form of its own.
pub fn is_plain(kind: &Kind) -> bool {
    match kind {
        Kind::Message(name) => !name.starts_with("google.") || name == MASK,
        Kind::Group(_) => false,
        _ => true,
    }
}

fn varint(mut value: u64, out: &mut Vec<u8>) {
    while value >= 0x80 {
        out.push(value as u8 | 0x80);
        value >>= 7;
    }
    out.push(value as u8);
}

fn tagged(number: u32, wire: u64, out: &mut Vec<u8>) {
    varint(u64::from(number) << 3 | wire, out);
}

fn delimited(number: u32, bytes: &[u8], out: &mut Vec<u8>) {
    tagged(number, 2, out);
    varint(bytes.len() as u64, out);
    out.extend_from_slice(bytes);
}

impl Schema {
    pub fn binary(&self, name: &str, tree: &Value) -> Vec<u8> {
        let mut out = Vec::new();
        let Some(tree) = tree.as_object() else {
            return out;
        };
        for field in &self.messages[name].fields {
            match tree.get(&field.name) {
                None => {}
                Some(Value::Array(values)) => {
                    values
                        .iter()
                        .for_each(|value| self.write(field, value, &mut out));
                }
                Some(Value::Object(entries)) if self.map_entry(field).is_some() => {
                    let (key, value) = self.map_entry(field).expect("a map");
                    for (text, entry) in entries {
                        let mut bytes = Vec::new();
                        self.write(key, &key_value(key, text), &mut bytes);
                        self.write(value, entry, &mut bytes);
                        delimited(field.number, &bytes, &mut out);
                    }
                }
                Some(value) => self.write(field, value, &mut out),
            }
        }
        out
    }

    fn write(&self, field: &Field, value: &Value, out: &mut Vec<u8>) {
        let integer = || value.as_i64().unwrap_or_default();
        let number = field.number;
        match &field.kind {
            Kind::Message(name) => delimited(number, &self.binary(name, value), out),
            Kind::Group(_) => {}
            Kind::Text | Kind::Bytes => {
                delimited(number, value.as_str().unwrap_or_default().as_bytes(), out);
            }
            Kind::Bool => {
                tagged(number, 0, out);
                varint(u64::from(value.as_bool().unwrap_or_default()), out);
            }
            Kind::Integer { zigzag, .. } => {
                tagged(number, 0, out);
                let value = integer();
                varint(
                    if *zigzag {
                        (value << 1 ^ value >> 63) as u64
                    } else {
                        value as u64
                    },
                    out,
                );
            }
            Kind::Enum(_) => {
                tagged(number, 0, out);
                varint(integer() as u64, out);
            }
            Kind::Fixed32 { .. } => {
                tagged(number, 5, out);
                out.extend_from_slice(&(integer() as i32).to_le_bytes());
            }
            Kind::Float => {
                tagged(number, 5, out);
                out.extend_from_slice(&(integer() as f32).to_le_bytes());
            }
            Kind::Fixed64 { .. } => {
                tagged(number, 1, out);
                out.extend_from_slice(&integer().to_le_bytes());
            }
            Kind::Double => {
                tagged(number, 1, out);
                out.extend_from_slice(&(integer() as f64).to_le_bytes());
            }
        }
    }

    /// The binary form of a message in the ProtoJSON that [`Self::decode`]
    /// gives.
    pub fn encode(&self, name: &str, value: &Value) -> Vec<u8> {
        let mut out = Vec::new();
        for field in &self.messages[name].fields {
            let Some(value) = value.get(&field.json) else {
                continue;
            };
            if let Some((key, inner)) = self.map_entry(field) {
                for (text, value) in value.as_object().into_iter().flatten() {
                    let mut entry = Vec::new();
                    self.write(key, &key_value(key, text), &mut entry);
                    self.encode_value(inner, value, &mut entry);
                    delimited(field.number, &entry, &mut out);
                }
                continue;
            }
            let values = value.as_array().filter(|_| field.repeated);
            for value in values.map_or(std::slice::from_ref(value), Vec::as_slice) {
                self.encode_value(field, value, &mut out);
            }
        }
        out
    }

    fn encode_value(&self, field: &Field, value: &Value, out: &mut Vec<u8>) {
        match &field.kind {
            Kind::Message(name) if name == "google.protobuf.Any" => {
                let link = value["@type"].as_str().unwrap_or_default();
                let mut any = Vec::new();
                delimited(1, link.as_bytes(), &mut any);
                delimited(
                    2,
                    &self.encode(link.rsplit('/').next().unwrap_or_default(), value),
                    &mut any,
                );
                delimited(field.number, &any, out);
            }
            Kind::Message(name) => delimited(field.number, &self.encode(name, value), out),
            Kind::Enum(name) => {
                let number = self.enums[name].iter().find(|(known, _)| value == known);
                self.write(field, &json!(number.map(|(_, number)| *number)), out);
            }
            _ => self.write(field, value, out),
        }
    }

    /// The ProtoJSON form of a tree.
    pub fn json(&self, name: &str, tree: &Value) -> Value {
        if name == MASK {
            let paths = tree["paths"].as_array().into_iter().flatten();
            let paths: Vec<_> = paths
                .map(|path| lower_camel(path.as_str().unwrap_or_default()))
                .collect();
            return json!(paths.join(","));
        }
        let mut out = Map::new();
        for field in &self.messages[name].fields {
            let Some(value) = tree.get(&field.name) else {
                continue;
            };
            let value = match (value, self.map_entry(field)) {
                (Value::Array(values), _) => values
                    .iter()
                    .map(|value| self.json_value(field, value))
                    .collect(),
                (Value::Object(entries), Some((_, inner))) => entries
                    .iter()
                    .map(|(key, value)| (key.clone(), self.json_value(inner, value)))
                    .collect::<Map<_, _>>()
                    .into(),
                _ => self.json_value(field, value),
            };
            out.insert(field.json.clone(), value);
        }
        out.into()
    }

    fn json_value(&self, field: &Field, value: &Value) -> Value {
        match &field.kind {
            Kind::Message(name) => self.json(name, value),
            // Only texts whose letters are their own base64 are generated.
            _ => value.clone(),
        }
    }

    /// A message with some of its fields. The vocabulary says what to do about
    /// each one.
    pub fn random(&self, name: &str, random: &mut Random, words: &mut dyn Vocabulary) -> Value {
        let mut out = Map::new();
        let mut taken = Vec::new();
        for field in &self.messages[name].fields {
            let clashes = field.oneof.is_some_and(|oneof| taken.contains(&oneof));
            if clashes || !is_plain(&field.kind) || !random.percent(words.chance(name, field)) {
                continue;
            }
            taken.extend(field.oneof);
            let mut one = |random: &mut Random, field: &Field| match words.word(name, field, random)
            {
                Some(value) => value,
                None => self.random_value(field, random, words),
            };
            let value = if let Some((key, value)) = self.map_entry(field) {
                if !is_plain(&value.kind) {
                    continue;
                }
                let key = if key.kind == Kind::Text { "k" } else { "1" };
                json!({ key: one(random, value) })
            } else if field.repeated {
                (0..random.below(4)).map(|_| one(random, field)).collect()
            } else {
                one(random, field)
            };
            out.insert(field.name.clone(), value);
        }
        out.into()
    }

    fn random_value(
        &self,
        field: &Field,
        random: &mut Random,
        words: &mut dyn Vocabulary,
    ) -> Value {
        match &field.kind {
            Kind::Message(name) => self.random(name, random, words),
            Kind::Text => json!(["", "x"][random.below(2)]),
            Kind::Bytes => json!(["", "abcd"][random.below(2)]),
            Kind::Bool => json!(random.percent(50)),
            Kind::Enum(name) => json!(
                random
                    .pick(&self.enums[name])
                    .map_or(0, |(_, number)| *number)
            ),
            _ => json!(random.below(2)),
        }
    }
}

/// What the fields of a request usually have.
pub trait Vocabulary {
    /// How many in a hundred messages have the field.
    fn chance(&self, message: &str, field: &Field) -> usize;
    /// A value for it, if any one will not do.
    fn word(&mut self, message: &str, field: &Field, random: &mut Random) -> Option<Value>;
}

fn key_value(key: &Field, text: &str) -> Value {
    match key.kind {
        Kind::Text => json!(text),
        Kind::Bool => json!(text == "true"),
        _ => json!(text.parse::<i64>().unwrap_or_default()),
    }
}

fn lower_camel(path: &str) -> String {
    let mut out = String::new();
    let mut upper = false;
    for c in path.chars() {
        if c == '_' {
            upper = true;
        } else {
            out.push(if upper { c.to_ascii_uppercase() } else { c });
            upper = false;
        }
    }
    out
}
