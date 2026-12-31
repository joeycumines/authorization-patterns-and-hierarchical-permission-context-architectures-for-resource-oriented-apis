//! Reflection shared by registration and both application message decoders.
//! Options stay in wire order so duplicate singular annotations can be rejected.

use super::RegistrationError as Error;
use super::record::Record;
use alloc::string::String;
use alloc::vec::Vec;

mod fields;
mod files;
pub(super) mod imports;
mod table;
pub(crate) use table::Table;

pub(crate) struct Schema {
    pub(super) extension_package: String,
    pub(super) tags: super::AuthzExtensions,
    pub(super) core_client: bool,
    pub files: Vec<File>,
    pub messages: Vec<Message>,
    pub enums: Vec<Enum>,
    pub services: Vec<Service>,
    pub extensions: Vec<Extension>,
    /// The position of each file by name.
    file_names: Table,
    /// The full names of the messages, then the services, then the enums. Its
    /// position in this one namespace says what a name declares and where.
    symbols: Table,
    links: imports::Links,
    pub(super) annotators: super::extensions::Annotators,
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

/// Numbers names in order. Each may occur once.
pub(super) fn add_name(names: &mut Table, name: &String, duplicate: Error) -> Result<(), Error> {
    let (_, new) = names.insert(name.as_bytes());
    if new { Ok(()) } else { Err(duplicate) }
}

fn name_messages(names: &mut Table, messages: &[Message]) -> Result<(), Error> {
    for message in messages {
        add_name(names, &message.name, Error::DuplicateSymbol)?;
    }
    Ok(())
}

fn name_services(names: &mut Table, services: &[Service]) -> Result<(), Error> {
    for service in services {
        add_name(names, &service.name, Error::DuplicateSymbol)?;
    }
    Ok(())
}

fn name_enums(names: &mut Table, enums: &[Enum]) -> Result<(), Error> {
    for enumeration in enums {
        add_name(names, &enumeration.name, Error::DuplicateSymbol)?;
    }
    Ok(())
}

impl Schema {
    pub(super) fn empty(tags: super::AuthzExtensions) -> Self {
        Self {
            extension_package: String::new(),
            tags,
            core_client: false,
            files: Vec::new(),
            services: Vec::new(),
            messages: Vec::new(),
            enums: Vec::new(),
            extensions: Vec::new(),
            file_names: Table::new(),
            symbols: Table::new(),
            links: imports::Links::empty(),
            annotators: super::extensions::Annotators::none(),
        }
    }

    pub(super) fn decode(bytes: &[u8], tags: super::AuthzExtensions) -> Result<Self, Error> {
        let set = Record::parse(bytes)?;
        let mut schema = Self::empty(tags);
        for field in set.fields.iter() {
            if field.payload(1) {
                schema.read_file(super::record::bytes(field)?)?;
            }
        }
        schema.file_names = schema.name_files()?;
        schema.symbols = schema.name_symbols()?;
        schema.links = imports::Links::resolve(&schema.files, &schema.file_names)?;
        Ok(schema)
    }

    fn name_files(&self) -> Result<Table, Error> {
        let mut names = Table::new();
        for file in self.files.iter() {
            add_name(&mut names, &file.name, Error::InvalidImport)?;
        }
        Ok(names)
    }

    fn name_symbols(&self) -> Result<Table, Error> {
        let mut names = Table::new();
        name_messages(&mut names, &self.messages)?;
        name_services(&mut names, &self.services)?;
        name_enums(&mut names, &self.enums)?;
        Ok(names)
    }

    pub(super) fn file_index(&self, name: &str) -> Option<usize> {
        self.file_names.find(name.as_bytes())
    }

    pub fn message_index(&self, name: &str) -> Option<usize> {
        match self.symbols.find(name.as_bytes()) {
            Some(index) if index < self.messages.len() => Some(index),
            _ => None,
        }
    }

    /// The positions of the messages in order of their full names.
    pub fn messages_by_name(&self) -> Vec<usize> {
        let mut order = Vec::new();
        for &index in self.symbols.sorted().iter() {
            if index < self.messages.len() {
                order.push(index);
            }
        }
        order
    }

    pub fn message(&self, name: &str) -> Option<&Message> {
        match self.message_index(name) {
            Some(index) => Some(&self.messages[index]),
            None => None,
        }
    }

    pub fn service_index(&self, name: &str) -> Option<usize> {
        let first = self.messages.len();
        match self.symbols.find(name.as_bytes()) {
            Some(index) if index >= first && index - first < self.services.len() => {
                Some(index - first)
            }
            _ => None,
        }
    }

    pub fn service(&self, name: &str) -> Option<&Service> {
        match self.service_index(name) {
            Some(index) => Some(&self.services[index]),
            None => None,
        }
    }

    pub fn enumeration(&self, name: &str) -> Option<&Enum> {
        let first = self.messages.len() + self.services.len();
        match self.symbols.find(name.as_bytes()) {
            Some(index) if index >= first => Some(&self.enums[index - first]),
            _ => None,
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
