//! Reflection shared by registration and both application message decoders.
//! Options stay in wire order so duplicate singular annotations can be rejected.

use super::RegistrationError as Error;
use super::record::Record;
use crate::Text;

mod fields;
mod files;
mod imports;

pub(crate) struct Schema {
    pub files: Vec<File>,
    pub messages: Vec<Message>,
    pub enums: Vec<Enum>,
    pub services: Vec<Service>,
    pub extensions: Vec<Extension>,
}

pub(crate) struct File {
    pub name: Text,
    pub package: Text,
    pub dependencies: Vec<Text>,
    pub public_dependencies: Vec<usize>,
    pub option_dependencies: Vec<Text>,
    pub options: Record,
}

pub(crate) struct Service {
    pub file: usize,
    pub name: Text,
    pub methods: Vec<Rpc>,
    pub options: Record,
}

pub(crate) struct Rpc {
    pub name: Text,
    pub input: Text,
    pub output: Text,
    pub client_streaming: bool,
    pub server_streaming: bool,
    pub options: Record,
}

pub(crate) struct Extension {
    pub file: usize,
    pub target: Text,
    pub field: Column,
}

pub(crate) struct Message {
    pub file: usize,
    pub name: Text,
    pub fields: Vec<Column>,
    pub map_entry: bool,
    pub options: Record,
}

#[derive(Clone)]
pub(crate) struct Column {
    pub name: Text,
    pub json_name: Text,
    pub number: u32,
    /// `FieldDescriptorProto.Type`, checked during registration.
    pub kind: u8,
    pub type_name: Option<Text>,
    pub repeated: bool,
    pub real_oneof: Option<Text>,
    pub explicit: bool,
    pub verify_utf8: bool,
    pub delimited: bool,
    pub options: Record,
}

pub(crate) struct Enum {
    #[allow(dead_code)]
    pub file: usize,
    pub name: Text,
    pub values: Vec<(Text, i32)>,
    pub closed: bool,
}

impl Schema {
    pub(super) fn decode(bytes: &[u8]) -> Result<Self, Error> {
        let set = Record::parse(bytes)?;
        let mut schema = Self {
            files: Vec::new(),
            services: Vec::new(),
            messages: Vec::new(),
            enums: Vec::new(),
            extensions: Vec::new(),
        };
        for field in set.fields.iter() {
            if field.payload(1) {
                schema.read_file(super::record::bytes(field)?)?;
            }
        }
        schema.check_imports()?;
        Ok(schema)
    }

    pub fn file(&self, name: &Text) -> Option<&File> {
        for file in self.files.iter() {
            if file.name == *name {
                return Some(file);
            }
        }
        None
    }

    pub fn message(&self, name: &Text) -> Option<&Message> {
        for message in self.messages.iter() {
            if message.name == *name {
                return Some(message);
            }
        }
        None
    }

    pub fn service(&self, name: &Text) -> Option<&Service> {
        for service in self.services.iter() {
            if service.name == *name {
                return Some(service);
            }
        }
        None
    }

    pub fn enumeration(&self, name: &Text) -> Option<&Enum> {
        for enumeration in self.enums.iter() {
            if enumeration.name == *name {
                return Some(enumeration);
            }
        }
        None
    }

    fn check_symbol(&self, name: &Text) -> Result<(), Error> {
        if self.message(name).is_some()
            || self.service(name).is_some()
            || self.enumeration(name).is_some()
        {
            Err(Error::DuplicateSymbol)
        } else {
            Ok(())
        }
    }
}

impl Message {
    pub fn named(&self, name: &[u8]) -> Option<&Column> {
        for field in self.fields.iter() {
            if field.name.is(name) {
                return Some(field);
            }
        }
        None
    }

    pub fn field(&self, number: u32) -> Option<&Column> {
        for field in self.fields.iter() {
            if field.number == number {
                return Some(field);
            }
        }
        None
    }
}

fn letter(b: u8) -> bool {
    matches!(b, b'a'..=b'z' | b'A'..=b'Z' | b'_')
}

fn identifier(name: &Text, qualified: bool) -> bool {
    let mut first = true;
    for &b in name.as_bytes() {
        if qualified && b == b'.' {
            if first {
                return false;
            }
            first = true;
        } else {
            if !letter(b) && (first || b < b'0' || b > b'9') {
                return false;
            }
            first = false;
        }
    }
    !first
}

fn local(record: &Record) -> Result<Text, Error> {
    let name = record.string(1)?;
    if !identifier(&name, false) {
        return Err(Error::InvalidIdentifier);
    }
    Ok(name)
}

fn type_name(record: &Record, number: u32) -> Result<Text, Error> {
    let name = record.string(number)?.without_leading_dot();
    if !identifier(&name, true) {
        return Err(Error::InvalidIdentifier);
    }
    Ok(name)
}

fn contains(names: &[Text], name: &Text) -> bool {
    for candidate in names {
        if *candidate == *name {
            return true;
        }
    }
    false
}
