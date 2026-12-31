//! The server, never the client, assigns descriptor versions (§4.2).
//!
//! The tag is a digest of all that a server reads from a catalog: the
//! interpretation, and the types its requests are decoded with. The order in
//! which files, sibling services and their methods are listed is no part of
//! it. Neither are the permission keys, which follow from the methods.

use super::digest;
use crate::Pattern;
use crate::descriptor::schema::{Column, Enum, Message, Schema, Table};
use crate::descriptor::{
    AccessClass, Address, Batch, Binding, Catalog, Disposition, Method, MethodEffect,
    PartialSuccess, Permission, Requirement, Resource, Standard, Target, Write, WriteField, Writer,
};
use crate::wire::put_varint;
use alloc::{string::String, vec::Vec};

/// Opaque RFC 7232 entity tag of a catalog: a quoted SHA-256 digest, 66 bytes
/// for an API of any size. An edit that can change how a request is read,
/// checked or answered changes the tag. Listing files, sibling services or
/// their methods in another order does not.
pub fn descriptor_etag(catalog: &Catalog) -> String {
    let mut out = Canonical::new();
    out.option(&catalog.service);
    out.resources(&catalog.resources);
    out.methods(&catalog.methods);
    out.types(&catalog.schema);
    digest::quoted(&out.bytes)
}

/// An unambiguous spelling of a catalog. Everything is written as a number or
/// a text, and a list follows its length.
struct Canonical {
    bytes: Vec<u8>,
    /// The texts so far. A text that occurs again is written as its number.
    texts: Table,
    /// The names of the types that a request can hold, each once.
    reached: Table,
    types: Vec<String>,
}

impl Canonical {
    fn new() -> Self {
        Self {
            bytes: Vec::new(),
            texts: Table::new(),
            reached: Table::new(),
            types: Vec::new(),
        }
    }

    fn number(&mut self, value: usize) {
        put_varint(&mut self.bytes, value as u64);
    }

    fn flag(&mut self, value: bool) {
        self.number(value as usize);
    }

    fn flags(&mut self, first: bool, second: bool, third: bool, fourth: bool) {
        self.number(
            first as usize * 8 + second as usize * 4 + third as usize * 2 + fourth as usize,
        );
    }

    fn text(&mut self, text: &[u8]) {
        let (number, new) = self.texts.insert(text);
        self.number(number);
        if new {
            self.number(text.len());
            self.bytes.extend_from_slice(text);
        }
    }

    /// A name whose qualifier others share: a symbol, type, method or key.
    fn name(&mut self, name: &String) {
        let bytes = name.as_bytes();
        let mut end = bytes.len();
        while end > 0 && bytes[end - 1] != b'.' && bytes[end - 1] != b'/' {
            end -= 1;
        }
        let (qualifier, last) = bytes.split_at(end);
        self.text(qualifier);
        self.text(last);
    }

    fn option(&mut self, name: &Option<String>) {
        match name {
            Some(name) => {
                self.number(1);
                self.text(name.as_bytes());
            }
            None => self.number(0),
        }
    }

    fn list(&mut self, texts: &[String]) {
        self.number(texts.len());
        for text in texts.iter() {
            self.text(text.as_bytes());
        }
    }

    fn reach(&mut self, name: &String) {
        let (_, new) = self.reached.insert(name.as_bytes());
        if new {
            self.types.push(name.clone());
        }
    }

    fn patterns(&mut self, patterns: &[Pattern]) {
        self.number(patterns.len());
        for pattern in patterns.iter() {
            self.text(pattern.spelling().as_bytes());
        }
    }

    fn resources(&mut self, resources: &[Resource]) {
        let mut names = Table::new();
        for resource in resources.iter() {
            names.insert(resource.resource_type.as_bytes());
        }
        self.number(resources.len());
        for &index in names.sorted().iter() {
            let resource = &resources[index];
            self.name(&resource.resource_type);
            self.text(resource.plural.as_bytes());
            self.patterns(&resource.patterns);
        }
    }

    fn permission(&mut self, permission: &Permission) {
        self.name(&permission.key);
        self.name(&permission.resource_type);
        self.text(permission.operation.as_bytes());
        self.number(match permission.class {
            AccessClass::Read => 0,
            AccessClass::Create => 1,
            AccessClass::Update => 2,
            AccessClass::Delete => 3,
            AccessClass::Admin => 4,
            AccessClass::Execute => 5,
        });
        self.flag(permission.explicit_only);
    }

    fn optional_permission(&mut self, permission: &Option<Permission>) {
        match permission {
            Some(permission) => {
                self.number(1);
                self.permission(permission);
            }
            None => self.number(0),
        }
    }

    fn binding(&mut self, binding: &Binding) {
        match &binding.target {
            Target::Root => self.number(0),
            Target::Resource(path) => {
                self.number(1);
                self.text(path.as_bytes());
            }
            Target::Parent(path) => {
                self.number(2);
                self.text(path.as_bytes());
            }
            Target::ParentOf(path) => {
                self.number(3);
                self.text(path.as_bytes());
            }
        }
        self.patterns(&binding.patterns);
        self.flag(binding.per_item);
        self.list(&binding.wildcard_variables);
    }

    fn requirements(&mut self, requirements: &[Requirement]) {
        self.number(requirements.len());
        for requirement in requirements.iter() {
            self.permission(&requirement.permission);
            self.binding(&requirement.binding);
            self.option(&requirement.condition);
        }
    }

    fn disposition(&mut self, disposition: &Disposition) {
        match disposition {
            Disposition::Requirements => self.number(0),
            Disposition::HandlerPolicy(name) => {
                self.number(1);
                self.text(name.as_bytes());
            }
            Disposition::Unimplemented => self.number(2),
            Disposition::Undeclared => self.number(3),
        }
    }

    fn batch(&mut self, batch: &Option<Batch>) {
        let Some(batch) = batch else {
            self.number(0);
            return;
        };
        self.number(match batch.partial {
            PartialSuccess::Never => 1,
            PartialSuccess::Always => 2,
            PartialSuccess::RequestSelected => 3,
        });
        self.text(batch.items.as_bytes());
        match &batch.parent {
            Some(binding) => {
                self.number(1);
                self.binding(binding);
            }
            None => self.number(0),
        }
        self.list(&batch.hoisted);
        self.option(&batch.item_id);
        self.text(batch.all_failed.as_bytes());
    }

    fn address(&mut self, address: &Option<Address>) {
        let Some(address) = address else {
            self.number(0);
            return;
        };
        self.number(match address.operation {
            Standard::Get => 1,
            Standard::List => 2,
            Standard::Create => 3,
            Standard::Update => 4,
            Standard::Delete => 5,
            Standard::BatchGet => 6,
            Standard::BatchCreate => 7,
            Standard::BatchUpdate => 8,
            Standard::BatchDelete => 9,
        });
        self.name(&address.resource_type);
        self.binding(&address.binding);
    }

    fn member(&mut self, member: &WriteField) {
        self.text(member.name.as_bytes());
        self.number(match member.child {
            Some(child) => child + 1,
            None => 0,
        });
        self.flag(member.collection);
        self.flag(member.excluded);
        self.option(&member.oneof);
        self.optional_permission(&member.guard);
    }

    fn writer(&mut self, writer: &Option<Writer>) {
        let Some(writer) = writer else {
            self.number(0);
            return;
        };
        self.number(match writer.operation {
            Write::Create => 1,
            Write::Update => 2,
            Write::Replace => 3,
        });
        self.flag(writer.upsert_declared);
        self.text(writer.body.as_bytes());
        self.binding(&writer.binding);
        self.number(writer.shape.messages.len());
        for message in writer.shape.messages.iter() {
            self.number(message.len());
            for member in message.iter() {
                self.member(member);
            }
        }
    }

    fn methods(&mut self, methods: &[Method]) {
        let mut names = Table::new();
        for method in methods.iter() {
            names.insert(method.rpc.as_bytes());
        }
        self.number(methods.len());
        for &index in names.sorted().iter() {
            self.method(&methods[index]);
        }
    }

    fn method(&mut self, method: &Method) {
        self.name(&method.rpc);
        self.name(&method.input);
        self.reach(&method.input);
        self.disposition(&method.disposition);
        self.number(match method.effect {
            MethodEffect::ReadOnly => 0,
            MethodEffect::Mutating => 1,
            MethodEffect::Destructive => 2,
            MethodEffect::Unknown => 3,
        });
        self.flag(method.server_streaming);
        self.requirements(&method.requirements);
        self.optional_permission(&method.item_filter);
        self.batch(&method.batch);
        self.address(&method.address);
        self.writer(&method.writer);
    }

    /// Write the types reached so far and those they lead to. In ProtoJSON an
    /// `Any` can name every message there is.
    fn types(&mut self, schema: &Schema) {
        let mut i = 0;
        while i < self.types.len() {
            let name = self.types[i].clone();
            self.definition(schema, &name);
            i += 1;
        }
        self.number(0);
        if self.reached.find(b"google.protobuf.Any").is_some() {
            let messages = schema.messages_by_name();
            self.number(messages.len());
            for &index in messages.iter() {
                self.name(&schema.messages[index].name);
            }
        }
    }

    fn definition(&mut self, schema: &Schema, name: &String) {
        if let Some(message) = schema.message(name) {
            self.number(if message.map_entry { 2 } else { 1 });
            self.name(name);
            self.message(message);
        } else if let Some(enumeration) = schema.enumeration(name) {
            self.number(if enumeration.closed { 4 } else { 3 });
            self.name(name);
            self.enumeration(enumeration);
        } else {
            self.number(5);
            self.name(name);
        }
    }

    fn message(&mut self, message: &Message) {
        self.number(message.fields.len());
        for column in message.fields.iter() {
            self.column(column);
        }
    }

    fn column(&mut self, column: &Column) {
        self.text(column.name.as_bytes());
        self.text(column.json_name.as_bytes());
        self.number(column.number as usize);
        self.number(column.kind as usize);
        self.flags(
            column.repeated,
            column.explicit,
            column.verify_utf8,
            column.delimited,
        );
        self.option(&column.real_oneof);
        match &column.type_name {
            Some(name) => {
                self.number(1);
                self.name(name);
                self.reach(name);
            }
            None => self.number(0),
        }
    }

    fn enumeration(&mut self, enumeration: &Enum) {
        self.number(enumeration.values.len());
        for value in enumeration.values.iter() {
            self.text(value.0.as_bytes());
            self.number(value.1 as u32 as usize);
        }
    }
}
