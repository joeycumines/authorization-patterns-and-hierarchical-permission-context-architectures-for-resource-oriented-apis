//! Reflection shared by registration and both application message decoders.
//! Options stay in wire order so duplicate singular annotations can be rejected.

use super::RegistrationError as Error;
use super::record::Record;
use alloc::string::String;
use alloc::vec::Vec;

mod fields;
mod files;
mod imports;

pub(crate) struct Schema {
    pub(super) extension_package: String,
    pub(super) tags: super::AuthzExtensions,
    pub(super) core_client: bool,
    pub files: Vec<File>,
    pub messages: Vec<Message>,
    pub enums: Vec<Enum>,
    pub services: Vec<Service>,
    pub extensions: Vec<Extension>,
}

pub(crate) struct File {
    pub name: String,
    pub package: String,
    pub dependencies: Vec<String>,
    pub public_dependencies: Vec<usize>,
    pub option_dependencies: Vec<String>,
    pub options: Record,
}

pub(crate) struct Service {
    pub file: usize,
    pub name: String,
    pub methods: Vec<Rpc>,
    pub options: Record,
}

pub(crate) struct Rpc {
    pub name: String,
    pub input: String,
    pub output: String,
    pub client_streaming: bool,
    pub server_streaming: bool,
    pub options: Record,
}

pub(crate) struct Extension {
    pub file: usize,
    pub symbol: String,
    pub target: String,
    pub field: Column,
}

impl Extension {
    pub(super) fn describes(
        &self,
        number: u32,
        target: &str,
        message: &str,
        repeated: bool,
    ) -> bool {
        let Some(name) = &self.field.type_name else {
            return false;
        };
        self.field.number == number
            && self.target == target
            && self.field.kind == 11
            && self.field.repeated == repeated
            && name == message
    }
}

pub(crate) struct Message {
    pub file: usize,
    pub name: String,
    pub fields: Vec<Column>,
    pub map_entry: bool,
    pub options: Record,
}

#[derive(Clone)]
pub(crate) struct Column {
    pub name: String,
    pub json_name: String,
    pub number: u32,
    /// `FieldDescriptorProto.Type`, checked during registration.
    pub kind: u8,
    pub type_name: Option<String>,
    pub repeated: bool,
    pub real_oneof: Option<String>,
    pub explicit: bool,
    pub verify_utf8: bool,
    pub delimited: bool,
    pub options: Record,
}

pub(crate) struct Enum {
    pub name: String,
    pub values: Vec<(String, i32)>,
    pub closed: bool,
}

impl Schema {
    pub(super) fn decode(bytes: &[u8], tags: super::AuthzExtensions) -> Result<Self, Error> {
        let set = Record::parse(bytes)?;
        let mut schema = Self {
            extension_package: String::new(),
            tags,
            core_client: false,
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

    pub fn file(&self, name: &String) -> Option<&File> {
        for file in self.files.iter() {
            if file.name == *name {
                return Some(file);
            }
        }
        None
    }

    pub fn message(&self, name: &String) -> Option<&Message> {
        for message in self.messages.iter() {
            if message.name == *name {
                return Some(message);
            }
        }
        None
    }

    pub fn service(&self, name: &String) -> Option<&Service> {
        for service in self.services.iter() {
            if service.name == *name {
                return Some(service);
            }
        }
        None
    }

    pub fn enumeration(&self, name: &String) -> Option<&Enum> {
        for enumeration in self.enums.iter() {
            if enumeration.name == *name {
                return Some(enumeration);
            }
        }
        None
    }

    fn check_symbol(&self, name: &String) -> Result<(), Error> {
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
            if crate::name::equal(field.name.as_bytes(), name) {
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

pub(super) fn identifier(name: &str, qualified: bool) -> bool {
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

fn local(record: &Record) -> Result<String, Error> {
    let name = record.string(1)?;
    if !identifier(&name, false) {
        return Err(Error::InvalidIdentifier);
    }
    Ok(name)
}

fn type_name(record: &Record, number: u32) -> Result<String, Error> {
    let raw = record.string(number)?;
    let name = if !raw.is_empty() && raw.as_bytes()[0] == b'.' {
        let (_, rest) = raw.as_str().split_at(1);
        String::from(rest)
    } else {
        raw
    };
    if !identifier(&name, true) {
        return Err(Error::InvalidIdentifier);
    }
    Ok(name)
}
