//! Messages from their binary form, as ProtoJSON has them.
//!
//! Two parts are left as they are: a field mask keeps its `paths`, and a time
//! is only said to be there.

use super::schema::{Field, Kind, Schema};
use serde_json::{Map, Value, json};

enum Wire<'a> {
    Varint(u64),
    Fixed64([u8; 8]),
    Fixed32([u8; 4]),
    Bytes(&'a [u8]),
}

fn varint(from: &mut &[u8]) -> Option<u64> {
    let mut value = 0;
    for shift in (0..70).step_by(7) {
        let (byte, rest) = from.split_first()?;
        *from = rest;
        value |= u64::from(byte & 0x7f).checked_shl(shift).unwrap_or(0);
        if *byte < 0x80 {
            return Some(value);
        }
    }
    None
}

fn next<'a>(from: &mut &'a [u8]) -> Option<(u32, Wire<'a>)> {
    let tag = varint(from)?;
    let number = u32::try_from(tag >> 3).ok().filter(|number| *number > 0)?;
    let mut take = |size: usize| {
        let (taken, rest) = from.split_at_checked(size)?;
        *from = rest;
        Some(taken)
    };
    let wire = match tag & 7 {
        1 => Wire::Fixed64(take(8)?.try_into().ok()?),
        5 => Wire::Fixed32(take(4)?.try_into().ok()?),
        0 => Wire::Varint(varint(from)?),
        2 => {
            let size = varint(from)?.try_into().ok()?;
            let (taken, rest) = from.split_at_checked(size)?;
            *from = rest;
            Wire::Bytes(taken)
        }
        _ => return None,
    };
    Some((number, wire))
}

impl Schema {
    /// Returns nothing for bytes that are not such a message.
    pub fn decode(&self, name: &str, bytes: &[u8]) -> Option<Value> {
        let mut out = Map::new();
        self.merge(name, bytes, &mut out)?;
        if name == "google.protobuf.Any" {
            return self.unpack(&out);
        }
        if name == "google.protobuf.Timestamp" {
            return Some(json!("a time"));
        }
        Some(out.into())
    }

    fn unpack(&self, any: &Map<String, Value>) -> Option<Value> {
        let url = any.get("typeUrl")?.as_str()?;
        let value: Vec<u8> =
            serde_json::from_value(any.get("value").cloned().unwrap_or(json!([]))).ok()?;
        let name = url.rsplit('/').next()?;
        self.messages.get(name)?;
        let mut inner = self.decode(name, &value)?;
        inner.as_object_mut()?.insert("@type".into(), json!(url));
        Some(inner)
    }

    fn merge(&self, name: &str, mut bytes: &[u8], out: &mut Map<String, Value>) -> Option<()> {
        let message = &self.messages[name];
        while !bytes.is_empty() {
            let (number, wire) = next(&mut bytes)?;
            let Some(field) = message.fields.iter().find(|field| field.number == number) else {
                continue;
            };
            if let Some((key, value)) = self.map_entry(field) {
                let Wire::Bytes(entry) = wire else { continue };
                let mut parts = Map::new();
                let Kind::Message(kind) = &field.kind else {
                    continue;
                };
                self.merge(kind, entry, &mut parts)?;
                let key = parts
                    .remove("key")
                    .unwrap_or_else(|| Self::default_of(&key.kind));
                let value = parts
                    .remove("value")
                    .unwrap_or_else(|| Self::default_of(&value.kind));
                let key = key.as_str().map_or_else(|| key.to_string(), String::from);
                let entries = out.entry(field.json.clone()).or_insert_with(|| json!({}));
                entries.as_object_mut()?.insert(key, value);
                continue;
            }
            self.store(field, wire, out)?;
        }
        Some(())
    }

    fn default_of(kind: &Kind) -> Value {
        match kind {
            Kind::Text => json!(""),
            Kind::Message(_) | Kind::Group(_) => json!({}),
            Kind::Bytes => json!([]),
            Kind::Bool => json!(false),
            _ => json!(0),
        }
    }

    fn store(&self, field: &Field, wire: Wire, out: &mut Map<String, Value>) -> Option<()> {
        if let (Wire::Bytes(bytes), Kind::Message(name), false) =
            (&wire, &field.kind, field.repeated)
        {
            // A second value for the same message adds to the first.
            let plain = !matches!(
                name.as_str(),
                "google.protobuf.Any" | "google.protobuf.Timestamp"
            );
            if let (true, Some(Value::Object(known))) = (plain, out.get_mut(&field.json)) {
                return self.merge(name, bytes, known);
            }
        }
        let Some(value) = self.value(&field.kind, wire)? else {
            return Some(());
        };
        if field.repeated {
            out.entry(field.json.clone())
                .or_insert_with(|| json!([]))
                .as_array_mut()?
                .push(value);
        } else if !field.explicit && value == self.plain_default(&field.kind) {
            out.remove(&field.json);
        } else {
            for other in self.rivals(field) {
                out.remove(&other);
            }
            out.insert(field.json.clone(), value);
        }
        Some(())
    }

    /// The other fields of the same oneof.
    fn rivals(&self, field: &Field) -> Vec<String> {
        let Some(oneof) = field.oneof else {
            return Vec::new();
        };
        let owner = self.messages.values().find(|message| {
            message
                .fields
                .iter()
                .any(|other| std::ptr::eq(other, field))
        });
        let fields = owner.into_iter().flat_map(|message| &message.fields);
        fields
            .filter(|other| other.oneof == Some(oneof))
            .map(|other| other.json.clone())
            .collect()
    }

    fn plain_default(&self, kind: &Kind) -> Value {
        match kind {
            Kind::Enum(name) => self.enum_value(name, 0),
            kind => Self::default_of(kind),
        }
    }

    fn enum_value(&self, name: &str, number: i32) -> Value {
        let known = self.enums[name].iter().find(|(_, value)| *value == number);
        known.map_or(json!(number), |(name, _)| json!(name))
    }

    /// A value of another wire type is that of an unknown field.
    fn value(&self, kind: &Kind, wire: Wire) -> Option<Option<Value>> {
        Some(Some(match (kind, wire) {
            (Kind::Text, Wire::Bytes(bytes)) => json!(std::str::from_utf8(bytes).ok()?),
            (Kind::Bytes, Wire::Bytes(bytes)) => json!(bytes),
            (Kind::Message(name), Wire::Bytes(bytes)) => self.decode(name, bytes)?,
            (Kind::Bool, Wire::Varint(value)) => json!(value != 0),
            (Kind::Enum(name), Wire::Varint(value)) => self.enum_value(name, value as i32),
            (Kind::Integer { signed: true, .. }, Wire::Varint(value)) => json!(value as i32),
            (Kind::Integer { .. }, Wire::Varint(value)) => json!(value),
            (Kind::Fixed32 { .. }, Wire::Fixed32(value)) => json!(i32::from_le_bytes(value)),
            (Kind::Fixed64 { .. }, Wire::Fixed64(value)) => json!(i64::from_le_bytes(value)),
            (Kind::Float, Wire::Fixed32(value)) => json!(f32::from_le_bytes(value)),
            (Kind::Double, Wire::Fixed64(value)) => json!(f64::from_le_bytes(value)),
            _ => return Some(None),
        }))
    }
}
