//! Decode directly into message rows. The cursor never leaves its enclosing
//! message, even when the next occurrence merges into the same row. Unknown
//! groups get a frame too: their children are not fields of the parent.

use super::{DecodeError as Error, Field, Message, Method, Row, Schema, Value};
use crate::descriptor::schema::Column;
use crate::wire;
use alloc::string::String;
use alloc::vec::Vec;

#[derive(Clone, Copy)]
struct Frame {
    /// None inside a skipped group.
    message: Option<usize>,
    row: usize,
    end: usize,
    /// Zero for a length-prefixed message, otherwise the required end tag.
    delimiter: u32,
}

struct Decoder {
    rows: Vec<Row>,
    frames: Vec<Frame>,
}

fn message_id(schema: &Schema, name: &str) -> Result<usize, Error> {
    match schema.message_index(name) {
        Some(index) => Ok(index),
        None => Err(Error::UnknownType),
    }
}

impl Column {
    /// The wire encoding depends on both ends of a message field. Map
    /// entries and their values always use lengths, even in a DELIMITED file.
    fn child_type(&self, schema: &Schema, map_entry: bool) -> Result<(usize, bool), Error> {
        let Some(name) = &self.type_name else {
            return Err(Error::UnknownType);
        };
        let id = message_id(schema, name)?;
        if !self.delimited || map_entry {
            return Ok((id, false));
        }
        Ok((id, !schema.messages[id].map_entry))
    }
}

impl Row {
    fn empty() -> Self {
        Self {
            fields: Vec::new(),
            unknown: false,
        }
    }

    fn slot(&mut self, column: &Column) -> usize {
        let mut i = 0;
        while i < self.fields.len() {
            if self.fields[i].name == column.name {
                return i;
            }
            i += 1;
        }
        self.fields.push(Field {
            name: column.name.clone(),
            oneof: column.real_oneof.clone(),
            values: Vec::new(),
            occurrences: 0,
            populated: false,
        });
        i
    }

    fn count(&mut self, index: usize, limit: usize) -> Result<(), Error> {
        let field = &mut self.fields[index];
        if field.occurrences == limit {
            return Err(Error::TooManyItems);
        }
        field.occurrences += 1;
        Ok(())
    }

    fn clear_siblings(&mut self, selected: usize, group: &String) {
        let mut i = 0;
        while i < self.fields.len() {
            if i != selected
                && let Some(other) = &self.fields[i].oneof
                && *other == *group
            {
                self.fields[i].values = Vec::new();
                self.fields[i].populated = false;
            }
            i += 1;
        }
    }

    /// Count and validate before selecting a oneof arm. In particular an
    /// unrecognized CLOSED enum does not clear a recognized sibling.
    fn put(&mut self, index: usize, column: &Column, value: Value) {
        if let Some(group) = &column.real_oneof {
            self.clear_siblings(index, group);
        }
        let field = &mut self.fields[index];
        if !column.repeated {
            field.values = Vec::new();
        }
        field.populated = column.explicit
            || column.repeated
            || match &value {
                Value::Word(n) => *n != 0,
                Value::Bytes(bytes) => !bytes.is_empty(),
                Value::Message(_) => true,
            };
        field.values.push(value);
    }
}

fn encoding(kind: u8) -> Result<u8, Error> {
    match kind {
        3..=5 | 8 | 13 | 14 | 17 | 18 => Ok(0),
        1 | 6 | 16 => Ok(1),
        9 | 12 => Ok(2),
        2 | 7 | 15 => Ok(5),
        _ => Err(Error::UnknownType),
    }
}

fn word(bytes: &[u8], encoding: u8) -> Result<(usize, u64), Error> {
    match encoding {
        0 => match wire::varint(bytes) {
            Ok(value) => Ok(value),
            Err(_) => Err(Error::Malformed),
        },
        1 | 5 => {
            let width = if encoding == 1 { 8 } else { 4 };
            match wire::fixed(bytes, width) {
                Ok(n) => Ok((width, n)),
                Err(_) => Err(Error::Malformed),
            }
        }
        _ => Err(Error::Malformed),
    }
}

// Integer words are stored in their declared width, in two's complement
// for signed types. Floats keep their bits, including the sign of -0.
fn normalized(kind: u8, raw: u64) -> u64 {
    let n = match kind {
        5 | 13 | 14 | 17 => raw as u32 as u64,
        _ => raw,
    };
    match kind {
        8 => (n != 0) as u64,
        17 | 18 if n % 2 == 0 => n / 2,
        17 => u32::MAX as u64 - n / 2,
        18 => u64::MAX - n / 2,
        _ => n,
    }
}

fn recognized(schema: &Schema, column: &Column, n: u64) -> Result<bool, Error> {
    if column.kind != 14 {
        return Ok(true);
    }
    let Some(name) = &column.type_name else {
        return Err(Error::UnknownType);
    };
    let Some(enumeration) = schema.enumeration(name) else {
        return Err(Error::UnknownType);
    };
    if !enumeration.closed {
        return Ok(true);
    }
    Ok(declared(&enumeration.values, n as i32))
}

fn declared(values: &[(String, i32)], n: i32) -> bool {
    for (_, value) in values {
        if *value == n {
            return true;
        }
    }
    false
}

impl Row {
    fn numeric(
        &mut self,
        schema: &Schema,
        column: &Column,
        n: u64,
        limit: usize,
    ) -> Result<(), Error> {
        let i = self.slot(column);
        if column.repeated {
            self.count(i, limit)?;
        }
        let value = normalized(column.kind, n);
        if recognized(schema, column, value)? {
            self.put(i, column, Value::Word(value));
        } else {
            // Protobuf says that a closed enum is unset then, but some
            // runtimes keep the number. A guard must run for those (§4.5).
            self.unknown = true;
            self.fields[i].populated = true;
        }
        Ok(())
    }

    fn packed(
        &mut self,
        schema: &Schema,
        column: &Column,
        bytes: &[u8],
        kind: u8,
        limit: usize,
    ) -> Result<(), Error> {
        let mut i = 0;
        while i < bytes.len() {
            let (_, rest) = bytes.split_at(i);
            let (width, n) = word(rest, kind)?;
            self.numeric(schema, column, n, limit)?;
            i += width;
        }
        Ok(())
    }

    fn bytes(&mut self, column: &Column, bytes: &[u8], limit: usize) -> Result<(), Error> {
        let i = self.slot(column);
        if column.repeated {
            self.count(i, limit)?;
        }
        if column.kind == 9
            && column.verify_utf8
            && let Err(_) = core::str::from_utf8(bytes)
        {
            return Err(Error::InvalidUtf8);
        }
        self.put(i, column, Value::Bytes(bytes.to_vec()));
        Ok(())
    }
}

struct Occurrence {
    number: u32,
    encoding: u8,
    start: usize,
    end: usize,
    word: u64,
}

fn occurrence(bytes: &[u8], offset: usize, end: usize) -> Result<Occurrence, Error> {
    let (_, tail) = bytes.split_at(offset);
    let (remaining, _) = tail.split_at(end - offset);
    let Ok((width, tag)) = wire::tag(remaining) else {
        return Err(Error::Malformed);
    };
    let (_, rest) = remaining.split_at(width);
    let encoding = (tag % 8) as u8;
    let mut start = offset + width;
    let (size, word) = match encoding {
        2 => {
            let Ok((n, count)) = wire::length(rest) else {
                return Err(Error::Malformed);
            };
            start += n;
            (count, 0)
        }
        3 | 4 => (0, 0),
        _ => word(rest, encoding)?,
    };
    Ok(Occurrence {
        number: (tag / 8) as u32,
        encoding,
        start,
        end: start + size,
        word,
    })
}

impl Decoder {
    fn child(&mut self, row: usize, field: &Column, limit: usize) -> Result<usize, Error> {
        let i = self.rows[row].slot(field);
        if field.repeated {
            self.rows[row].count(i, limit)?;
        } else {
            let prior = &self.rows[row].fields[i].values;
            if !prior.is_empty()
                && let Value::Message(id) = prior[0]
            {
                return Ok(id);
            }
        }
        let next = self.rows.len();
        self.rows.push(Row::empty());
        self.rows[row].put(i, field, Value::Message(next));
        Ok(next)
    }

    fn skip(&mut self, parent: Frame, item: &Occurrence) -> usize {
        self.rows[parent.row].unknown = true;
        if item.encoding == 3 {
            self.frames.push(Frame {
                message: None,
                row: parent.row,
                end: parent.end,
                delimiter: item.number,
            });
        }
        item.end
    }

    fn nested(
        &mut self,
        schema: &Schema,
        parent: Frame,
        map_entry: bool,
        field: &Column,
        item: &Occurrence,
        limit: usize,
    ) -> Result<usize, Error> {
        let (message, group) = field.child_type(schema, map_entry)?;
        let expected = if group { 3 } else { 2 };
        if item.encoding != expected {
            return Ok(self.skip(parent, item));
        }
        let row = self.child(parent.row, field, limit)?;
        self.frames.push(Frame {
            message: Some(message),
            row,
            end: if group { parent.end } else { item.end },
            delimiter: if group { item.number } else { 0 },
        });
        Ok(item.start)
    }

    fn consume(
        &mut self,
        schema: &Schema,
        method: &Method,
        bytes: &[u8],
        parent: Frame,
        item: &Occurrence,
    ) -> Result<usize, Error> {
        if item.encoding == 4 {
            if parent.delimiter != item.number {
                return Err(Error::Malformed);
            }
            self.frames.pop();
            return Ok(item.end);
        }
        let Some(index) = parent.message else {
            return Ok(self.skip(parent, item));
        };
        let message = &schema.messages[index];
        let Some(column) = message.field(item.number) else {
            return Ok(self.skip(parent, item));
        };
        let limit = method.item_limit(parent.row, &column.name);
        if column.kind == 11 {
            return self.nested(schema, parent, message.map_entry, column, item, limit);
        }
        let kind = encoding(column.kind)?;
        if item.encoding == 2 && (kind == 2 || column.repeated) {
            let (_, tail) = bytes.split_at(item.start);
            let (contents, _) = tail.split_at(item.end - item.start);
            if kind == 2 {
                self.rows[parent.row].bytes(column, contents, limit)?;
            } else {
                self.rows[parent.row].packed(schema, column, contents, kind, limit)?;
            }
        } else if item.encoding == kind {
            self.rows[parent.row].numeric(schema, column, item.word, limit)?;
        } else {
            return Ok(self.skip(parent, item));
        }
        Ok(item.end)
    }
}

pub(super) fn decode(schema: &Schema, method: &Method, bytes: &[u8]) -> Result<Message, Error> {
    if bytes.len() > 4_194_304 {
        return Err(Error::TooLarge);
    }
    let root = message_id(schema, &method.input)?;
    let mut decoder = Decoder {
        rows: Vec::new(),
        frames: Vec::new(),
    };
    decoder.rows.push(Row::empty());
    decoder.frames.push(Frame {
        message: Some(root),
        row: 0,
        end: bytes.len(),
        delimiter: 0,
    });
    let mut offset = 0;
    while !decoder.frames.is_empty() {
        let frame = decoder.frames[decoder.frames.len() - 1];
        if offset == frame.end {
            if frame.delimiter != 0 {
                return Err(Error::Malformed);
            }
            decoder.frames.pop();
        } else {
            let item = occurrence(bytes, offset, frame.end)?;
            offset = decoder.consume(schema, method, bytes, frame, &item)?;
        }
    }
    Ok(Message { rows: decoder.rows })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::descriptor::Catalog;

    fn request(bytes: &[u8]) -> Result<Message, Error> {
        let api = Catalog::interpret(
            include_bytes!("../../tests/fixtures/edition.pb"),
            "wire.v1.WidgetService",
        )
        .unwrap();
        let get = api.method("wire.v1.WidgetService/GetWidget").unwrap();
        decode(&api.schema, get, bytes)
    }

    fn words(row: &Row, name: &[u8]) -> Vec<u64> {
        row.field(name)
            .unwrap()
            .values
            .iter()
            .map(|v| match v {
                Value::Word(n) => *n,
                _ => panic!("expected a numeric value"),
            })
            .collect()
    }

    fn child<'a>(m: &'a Message, row: &Row, field: &[u8]) -> &'a Row {
        let [Value::Message(id)] = &row.field(field).unwrap().values[..] else {
            panic!("expected one embedded message")
        };
        &m.rows[*id]
    }

    #[test]
    fn singular_children_merge_without_crossing_frame_ends() {
        // The first child supplies the label and an unpacked -1. The
        // second contributes a packed 0, 1 and a final unpacked -2.
        let m = request(&[18, 5, 10, 1, b'x', 16, 1, 18, 6, 18, 2, 0, 2, 16, 3]).unwrap();
        let row = child(&m, &m.rows[0], b"child");
        assert_eq!(row.string(&"label".into()).unwrap().as_bytes(), b"x");
        assert_eq!(words(row, b"values"), [4_294_967_295, 0, 1, 4_294_967_294]);
        for bad in [&[18, 1, 16, 18, 1, 0][..], &[18, 3, 18, 1, 128, 8, 1]] {
            assert_eq!(request(bad).err(), Some(Error::Malformed));
        }
    }

    #[test]
    fn delimiters_match_at_their_own_depth() {
        let m = request(&[27, 27, 10, 1, b'x', 28, 28, 27, 16, 4, 28]).unwrap();
        let parent = child(&m, &m.rows[0], b"delimited");
        assert_eq!(words(parent, b"values"), [2]);
        let leaf = child(&m, parent, b"next");
        assert_eq!(leaf.string(&"label".into()).unwrap().as_bytes(), b"x");
        for bad in [&[27, 20][..], &[27, 27, 28], &[18, 1, 27, 28], &[28]] {
            assert_eq!(request(bad).err(), Some(Error::Malformed));
        }
    }

    fn written(row: &Row) -> Vec<&str> {
        let fields = row.fields.iter().filter(|field| field.populated);
        fields.map(|field| field.name.as_str()).collect()
    }

    #[test]
    fn closed_unknowns_count_as_written_and_leave_the_values_alone() {
        let m = request(&[32, 1, 34, 3, 2, 0, 1, 40, 1, 40, 2, 56, 2]).unwrap();
        let row = &m.rows[0];
        assert_eq!(row.field(b"codes").unwrap().occurrences, 4);
        assert_eq!(words(row, b"codes"), [1, 0, 1]);
        assert_eq!(words(row, b"selection"), [1]);
        assert_eq!(words(row, b"open"), [2]);
        let m = request(&[50, 3, 10, 1, b'x', 40, 2]).unwrap();
        assert!(m.rows[0].field(b"alternate").is_some());
        assert_eq!(written(&m.rows[0]), ["alternate", "selection"]);
        let m = request(&[50, 3, 10, 1, b'x', 40, 0, 50, 0]).unwrap();
        assert!(m.rows[0].field(b"selection").is_none());
        assert!(m.rows[0].field(b"alternate").unwrap().populated);
        assert!(
            child(&m, &m.rows[0], b"alternate")
                .field(b"label")
                .is_none()
        );
    }

    #[test]
    fn defaults_and_validation_follow_the_field_features() {
        let m = request(&[77, 0, 0, 0, 0, 85, 0, 0, 0, 0, 66, 1, 255]).unwrap();
        let row = &m.rows[0];
        assert!(!row.field(b"implicit").unwrap().populated);
        assert!(row.field(b"explicit").unwrap().populated);
        assert!(matches!(
            &row.field(b"raw").unwrap().values[..],
            [Value::Bytes(bs)] if bs == &[255]
        ));
        assert_eq!(row.string(&"raw".into()).err(), Some(Error::InvalidUtf8));
        assert_eq!(request(&[10, 1, 255]).err(), Some(Error::InvalidUtf8));
        assert_eq!(request(&[90, 1, 0]).err(), Some(Error::Malformed));
        let m = request(&[90, 8, 1, 2, 3, 4, 5, 6, 7, 8]).unwrap();
        assert_eq!(words(&m.rows[0], b"words"), [0x0807_0605_0403_0201]);
    }

    #[test]
    fn repeated_limit_counts_physical_closed_enum_values() {
        for n in [9999, 10_000, 10_001] {
            let mut bytes = vec![34, 128 + (n % 128) as u8, (n / 128) as u8];
            bytes.resize(n + 3, 2);
            let result = request(&bytes);
            if n <= 10_000 {
                let m = result.unwrap();
                assert!(m.rows[0].field(b"codes").is_none());
                assert_eq!(written(&m.rows[0]), ["codes"]);
            } else {
                assert_eq!(result.err(), Some(Error::TooManyItems));
            }
        }
    }
}
