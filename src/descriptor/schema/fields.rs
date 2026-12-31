use super::{Column, Enum, Error, Extension, Message, Record, Schema, Table};
use super::{add_name, local, type_name};
use alloc::string::String;
use alloc::vec::Vec;

/// What a file is written in. It sets the defaults of [`Features`].
#[derive(Clone, Copy)]
pub(super) enum Revision {
    Proto2,
    Proto3,
    Edition,
}

/// How values are read. A message or field overrides what its file says, for
/// itself and what it contains.
#[derive(Clone, Copy)]
pub(super) struct Features {
    explicit: bool,
    closed: bool,
    verify_utf8: bool,
    delimited: bool,
}

fn setting(record: &Record, field: u32, yes: u64, no: u64, inherited: bool) -> Result<bool, Error> {
    match record.integer(field) {
        None => Ok(inherited),
        Some(n) if n == yes => Ok(true),
        Some(n) if n == no => Ok(false),
        _ => Err(Error::InvalidFeature),
    }
}

impl Features {
    pub(super) fn file(options: &Record, revision: Revision) -> Result<Self, Error> {
        // `FeatureSet.edition_defaults` of each feature in descriptor.proto.
        let proto2 = matches!(revision, Revision::Proto2);
        Self {
            explicit: !matches!(revision, Revision::Proto3),
            closed: proto2,
            verify_utf8: !proto2,
            delimited: false,
        }
        .inherit(options, 50)
    }

    fn inherit(self, options: &Record, tag: u32) -> Result<Self, Error> {
        let values = options.merged(tag)?;
        if matches!(values.integer(1), Some(3)) {
            return Err(Error::UnsupportedProto2);
        }
        // Both packed and expanded encodings are accepted on input.
        setting(&values, 3, 1, 2, true)?;
        setting(&values, 6, 1, 2, true)?;
        Ok(Self {
            explicit: setting(&values, 1, 1, 2, self.explicit)?,
            closed: setting(&values, 2, 2, 1, self.closed)?,
            verify_utf8: setting(&values, 4, 2, 3, self.verify_utf8)?,
            delimited: setting(&values, 5, 2, 1, self.delimited)?,
        })
    }
}

struct Declaration {
    parent: String,
    features: Features,
    record: Record,
}

impl Column {
    fn read(
        r: &Record,
        inherited: Features,
        oneofs: &[String],
        proto3: bool,
        extension: bool,
    ) -> Result<Self, Error> {
        let name = local(r)?;
        let number = r.number(3);
        let label = match r.integer(4) {
            Some(n) => n,
            None => 1,
        };
        let kind = r.number(5);
        if kind == 10 || label == 2 || r.has_bytes(7) {
            return Err(Error::UnsupportedProto2);
        }
        if number == 0
            || number > 536_870_911
            || matches!(number, 19_000..=19_999)
            || !matches!(label, 1 | 3)
            || kind == 0
            || kind > 18
            || extension != r.has_bytes(2)
        {
            return Err(Error::InvalidField);
        }
        let type_name = if matches!(kind, 11 | 14) {
            Some(type_name(r, 6)?)
        } else {
            if !r.string(6)?.is_empty() {
                return Err(Error::InvalidField);
            }
            None
        };
        let options = r.merged(8)?;
        let features = inherited.inherit(&options, 21)?;
        let synthetic = r.number(17) != 0;
        let index = r.integer(9);
        if synthetic && (!proto3 || index.is_none()) {
            return Err(Error::InvalidField);
        }
        let real_oneof = match index {
            None => None,
            Some(n) => {
                if n >= oneofs.len() as u64 || label != 1 || extension {
                    return Err(Error::InvalidField);
                }
                if synthetic {
                    None
                } else {
                    Some(oneofs[n as usize].clone())
                }
            }
        };
        let json_name = if r.has_bytes(10) {
            r.string(10)?
        } else {
            crate::json::field_name(&name)
        };
        Ok(Self {
            name,
            json_name,
            number: number as u32,
            kind: kind as u8,
            type_name,
            repeated: label == 3,
            real_oneof,
            explicit: label == 1 && (kind == 11 || index.is_some() || features.explicit),
            verify_utf8: features.verify_utf8,
            delimited: kind == 11 && features.delimited,
            options,
        })
    }
}

fn oneofs(record: &Record, names: &mut Table) -> Result<Vec<String>, Error> {
    let mut oneofs = Vec::new();
    for declaration in record.messages(8)?.iter() {
        let name = local(declaration)?;
        add_name(names, &name, Error::DuplicateSymbol)?;
        oneofs.push(name);
    }
    Ok(oneofs)
}

/// How many fields each oneof has.
fn memberships(fields: &[Record], oneofs: usize) -> Vec<usize> {
    let mut members = Vec::new();
    let mut at = 0;
    while at < oneofs {
        members.push(0);
        at += 1;
    }
    for r in fields {
        if let Some(group) = r.integer(9)
            && group < oneofs as u64
        {
            members[group as usize] += 1;
        }
    }
    members
}

fn columns(record: &Record, features: Features, proto3: bool) -> Result<Vec<Column>, Error> {
    // Count the physical declarations, including duplicates, before parsing.
    if record.count_bytes(2) > 4096 {
        return Err(Error::TooManyFields);
    }
    // Fields and oneofs share one namespace.
    let mut names = Table::new();
    let mut numbers = Table::new();
    let oneofs = oneofs(record, &mut names)?;
    let declarations = record.messages(2)?;
    let members = memberships(&declarations, oneofs.len());
    let mut columns = Vec::new();
    for r in declarations.iter() {
        let column = Column::read(r, features, &oneofs, proto3, false)?;
        // A proto3 optional field has a oneof of its own.
        if r.number(17) != 0 && members[r.number(9) as usize] != 1 {
            return Err(Error::InvalidField);
        }
        add_name(&mut names, &column.name, Error::DuplicateSymbol)?;
        let (_, new) = numbers.insert(&number_key(column.number));
        if !new {
            return Err(Error::DuplicateSymbol);
        }
        columns.push(column);
    }
    Ok(columns)
}

/// A spelling of its own for every field number.
fn number_key(number: u32) -> Vec<u8> {
    let mut key = Vec::new();
    let mut rest = number as usize;
    while rest > 0 {
        key.push((rest % 256) as u8);
        rest /= 256;
    }
    key
}

fn enqueue(
    next: &mut Vec<Declaration>,
    parent: &String,
    features: Features,
    record: &Record,
    number: u32,
) -> Result<(), Error> {
    for field in record.fields.iter() {
        if field.payload(number) {
            next.push(Declaration {
                parent: parent.clone(),
                features,
                record: Record::parse(super::super::record::bytes(field)?)?,
            });
        }
    }
    Ok(())
}

impl Schema {
    pub(super) fn read_types(
        &mut self,
        file: usize,
        package: &String,
        record: &Record,
        base: Features,
        proto3: bool,
    ) -> Result<(), Error> {
        self.read_enums(package, record, 5, base)?;
        self.read_extensions(file, package, record, 7, base, proto3)?;
        let mut level = Vec::new();
        enqueue(&mut level, package, base, record, 4)?;
        let mut depth = 0;
        // A breadth-first traversal bounds the live stack independently
        // of the nesting supplied by the descriptor.
        while !level.is_empty() {
            depth += 1;
            level = self.read_level(file, &level, base, proto3, depth)?;
        }
        Ok(())
    }

    fn read_level(
        &mut self,
        file: usize,
        level: &[Declaration],
        base: Features,
        proto3: bool,
        depth: usize,
    ) -> Result<Vec<Declaration>, Error> {
        let mut next = Vec::new();
        for declaration in level {
            let r = &declaration.record;
            if depth == 64 && r.has_bytes(3) {
                return Err(Error::TooDeep);
            }
            let name = super::super::qualified(&declaration.parent, &local(r)?);
            let options = r.merged(7)?;
            let features = declaration.features.inherit(&options, 12)?;
            let fields = columns(r, features, proto3)?;
            enqueue(&mut next, &name, features, r, 3)?;
            self.read_enums(&name, r, 4, base)?;
            self.read_extensions(file, &name, r, 6, features, proto3)?;
            self.messages.push(Message {
                file,
                name,
                fields,
                map_entry: options.number(7) != 0,
                options,
            });
        }
        Ok(next)
    }

    fn read_enums(
        &mut self,
        parent: &String,
        record: &Record,
        tag: u32,
        base: Features,
    ) -> Result<(), Error> {
        for r in record.messages(tag)?.iter() {
            let name = super::super::qualified(parent, &local(r)?);
            let features = base.inherit(&r.merged(3)?, 7)?;
            self.enums.push(Enum {
                name,
                values: enum_values(r)?,
                closed: features.closed,
            });
        }
        Ok(())
    }

    fn read_extensions(
        &mut self,
        file: usize,
        parent: &str,
        record: &Record,
        tag: u32,
        features: Features,
        proto3: bool,
    ) -> Result<(), Error> {
        for r in record.messages(tag)?.iter() {
            let field = Column::read(r, features, &[], proto3, true)?;
            self.extensions.push(Extension {
                file,
                symbol: super::super::qualified(parent, &field.name),
                target: type_name(r, 2)?,
                field,
            });
        }
        Ok(())
    }
}

fn enum_values(r: &Record) -> Result<Vec<(String, i32)>, Error> {
    let mut values = Vec::new();
    for entry in r.messages(2)?.iter() {
        let Some(number) = entry.integer(2) else {
            return Err(Error::InvalidField);
        };
        values.push((local(entry)?, number as i32));
    }
    if values.is_empty() {
        return Err(Error::InvalidField);
    }
    Ok(values)
}
