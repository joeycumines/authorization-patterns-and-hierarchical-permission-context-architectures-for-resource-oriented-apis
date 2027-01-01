//! A catalog as JSON, for a browser application of the same service (§4.2).
//!
//! It holds what [`Client`](crate::client::Client) reads from descriptors to
//! give advice about JSON requests.

use super::etag::descriptor_etag;
use crate::Pattern;
use crate::context::push_i32_decimal;
use crate::descriptor::schema::{Column, Enum, Message, Schema, Table};
use crate::descriptor::{
    AccessClass, Address, Batch, Binding, Catalog, Disposition, Key, Method, MethodEffect,
    PartialSuccess, Permission, Requirement, Resource, Standard, Target, Write, WriteField, Writer,
    id_field_name,
};
use crate::json::push_json_string;
use alloc::{string::String, vec::Vec};

/// The most bytes that a manifest can have.
fn max_bytes() -> usize {
    67_108_864
}

impl Catalog {
    /// The interpretation manifest of §4.2, as UTF-8 JSON. Serve it with an
    /// `ETag` equal to `descriptorEtag`, over the service's own authenticated
    /// transport, to the service's own application. Other clients read the
    /// descriptors. `None` if it would be longer than 64 MiB.
    ///
    /// These are the members of the object, in this order. `?` marks one that
    /// can be left out.
    /// ```text
    /// schemaVersion: 1
    /// descriptorEtag: string
    /// service: string                  the protobuf service that was asked for
    /// apiService?: string
    /// enabledExtensions: ["FIELD_GUARDS"] | []
    /// resources: { type, plural, patterns: string[] }[]
    /// keys: { key, resourceType, operation, accessClass,
    ///         explicitGrantOnly: boolean, patterns: string[] }[]
    /// methods: { rpc, input, disposition, handlerPolicy?, effect,
    ///            serverStreaming: boolean, requirements: Requirement[],
    ///            itemFilter?: string, address?: Address, batch?: Batch,
    ///            writer?: Writer }[]
    /// messages: { name, mapEntry: boolean, fields: Field[] }[]
    /// enums: { name, closed: boolean, values: { name, number }[] }[]
    /// anyTypes?: string[]
    ///
    /// Binding: { target: { serviceRoot | resource | parent | parentOf },
    ///            patterns: string[], perItem: boolean,
    ///            wildcardVariables: string[] }
    /// Requirement: { key, binding: Binding, condition?: string }
    /// Address: { operation, resourceType, binding: Binding, idField?: string }
    /// Batch: { items, parent?: Binding, hoistedFields: string[],
    ///          partialSuccess, itemId?: string }
    /// Writer: { operation, body, allowMissing: boolean, binding: Binding,
    ///           messages: WriteField[][] }
    /// WriteField: { name, child?: number, collection: boolean,
    ///               writable: boolean, oneof?: string, guard?: string }
    /// Field: { name, jsonName, kind, type?: string, repeated: boolean,
    ///          explicit: boolean, oneof?: string }
    /// ```
    /// `messages` and `enums` are the types that a request can contain, except
    /// inside a `google.protobuf.Any`. If a request can contain one of those,
    /// `anyTypes` names every message that it can hold. A `type` that neither
    /// list has is unknown. `kind` is a `FieldDescriptorProto.Type` without its
    /// prefix, and `child` counts in the `messages` of the writer, whose first
    /// entry is the resource. A permission is written as its key.
    ///
    /// Readers must ignore members that they do not know and refuse another
    /// `schemaVersion`.
    pub fn manifest(&self) -> Option<Vec<u8>> {
        write(self, &descriptor_etag(self))
    }
}

pub(super) fn write(catalog: &Catalog, etag: &String) -> Option<Vec<u8>> {
    let mut out = Manifest {
        bytes: Vec::new(),
        reached: Table::new(),
        types: Vec::new(),
    };
    out.open(b'{');
    out.name(b"schemaVersion");
    out.bytes.push(b'1');
    out.member(b"descriptorEtag", etag);
    out.member(b"service", &catalog.selected);
    out.optional(b"apiService", &catalog.service);
    out.name(b"enabledExtensions");
    out.bytes.push(b'[');
    if has_guard(&catalog.methods) {
        out.text(b"FIELD_GUARDS");
    }
    out.bytes.push(b']');
    out.resources(&catalog.resources);
    out.keys(&catalog.keys);
    out.methods(&catalog.methods, &catalog.resources);
    out.messages(&catalog.schema);
    out.enums(&catalog.schema);
    if out.reached.find(b"google.protobuf.Any").is_some() {
        out.any_types(&catalog.schema);
    }
    out.bytes.push(b'}');
    if out.is_full() {
        return None;
    }
    Some(out.bytes)
}

fn has_guard(methods: &[Method]) -> bool {
    for method in methods {
        if let Some(writer) = &method.writer
            && !writer.shape.guards().is_empty()
        {
            return true;
        }
    }
    false
}

struct Manifest {
    bytes: Vec<u8>,
    /// The names of the types that a request can hold, each once.
    reached: Table,
    types: Vec<String>,
}

impl Manifest {
    fn is_full(&self) -> bool {
        self.bytes.len() > max_bytes()
    }

    /// End what is before the next member or element.
    fn next(&mut self) {
        let end = self.bytes.len();
        if end > 0 && self.bytes[end - 1] != b'{' && self.bytes[end - 1] != b'[' {
            self.bytes.push(b',');
        }
    }

    fn open(&mut self, bracket: u8) {
        self.next();
        self.bytes.push(bracket);
    }

    fn name(&mut self, name: &[u8]) {
        self.text(name);
        self.bytes.push(b':');
    }

    /// An element, or the name of a member.
    fn text(&mut self, text: &[u8]) {
        self.next();
        push_json_string(&mut self.bytes, text);
    }

    fn member(&mut self, name: &[u8], value: &String) {
        self.name(name);
        push_json_string(&mut self.bytes, value.as_bytes());
    }

    fn word(&mut self, name: &[u8], value: &[u8]) {
        self.name(name);
        push_json_string(&mut self.bytes, value);
    }

    fn optional(&mut self, name: &[u8], value: &Option<String>) {
        if let Some(value) = value {
            self.member(name, value);
        }
    }

    fn flag(&mut self, name: &[u8], value: bool) {
        self.name(name);
        self.bytes
            .extend_from_slice(if value { b"true" } else { b"false" });
    }

    fn list(&mut self, name: &[u8], texts: &[String]) {
        self.name(name);
        self.bytes.push(b'[');
        for text in texts.iter() {
            self.text(text.as_bytes());
        }
        self.bytes.push(b']');
    }

    fn patterns(&mut self, patterns: &[Pattern]) {
        self.name(b"patterns");
        self.bytes.push(b'[');
        for pattern in patterns.iter() {
            self.text(pattern.spelling().as_bytes());
        }
        self.bytes.push(b']');
    }

    fn reach(&mut self, name: &String) {
        let (_, new) = self.reached.insert(name.as_bytes());
        if new {
            self.types.push(name.clone());
        }
    }

    fn resources(&mut self, resources: &[Resource]) {
        self.name(b"resources");
        self.bytes.push(b'[');
        for resource in resources.iter() {
            if self.is_full() {
                break;
            }
            self.open(b'{');
            self.member(b"type", &resource.resource_type);
            self.member(b"plural", &resource.plural);
            self.patterns(&resource.patterns);
            self.bytes.push(b'}');
        }
        self.bytes.push(b']');
    }

    fn keys(&mut self, keys: &[Key]) {
        self.name(b"keys");
        self.bytes.push(b'[');
        for key in keys.iter() {
            if self.is_full() {
                break;
            }
            self.open(b'{');
            self.permission(&key.permission);
            self.patterns(&key.patterns);
            self.bytes.push(b'}');
        }
        self.bytes.push(b']');
    }

    fn permission(&mut self, permission: &Permission) {
        self.member(b"key", &permission.key);
        self.member(b"resourceType", &permission.resource_type);
        self.member(b"operation", &permission.operation);
        self.word(
            b"accessClass",
            match permission.class {
                AccessClass::Read => b"READ",
                AccessClass::Create => b"CREATE",
                AccessClass::Update => b"UPDATE",
                AccessClass::Delete => b"DELETE",
                AccessClass::Admin => b"ADMIN",
                AccessClass::Execute => b"EXECUTE",
            },
        );
        self.flag(b"explicitGrantOnly", permission.explicit_only);
    }

    fn binding(&mut self, name: &[u8], binding: &Binding) {
        self.name(name);
        self.bytes.push(b'{');
        self.name(b"target");
        self.bytes.push(b'{');
        match &binding.target {
            Target::Root => self.flag(b"serviceRoot", true),
            Target::Resource(path) => self.member(b"resource", path),
            Target::Parent(path) => self.member(b"parent", path),
            Target::ParentOf(path) => self.member(b"parentOf", path),
        }
        self.bytes.push(b'}');
        self.patterns(&binding.patterns);
        self.flag(b"perItem", binding.per_item);
        self.list(b"wildcardVariables", &binding.wildcard_variables);
        self.bytes.push(b'}');
    }

    fn methods(&mut self, methods: &[Method], resources: &[Resource]) {
        self.name(b"methods");
        self.bytes.push(b'[');
        for method in methods.iter() {
            if self.is_full() {
                break;
            }
            self.method(method, resources);
        }
        self.bytes.push(b']');
    }

    fn method(&mut self, method: &Method, resources: &[Resource]) {
        self.reach(&method.input);
        self.open(b'{');
        self.member(b"rpc", &method.rpc);
        self.member(b"input", &method.input);
        self.disposition(&method.disposition);
        self.word(
            b"effect",
            match method.effect {
                MethodEffect::ReadOnly => b"READ_ONLY",
                MethodEffect::Mutating => b"MUTATING",
                MethodEffect::Destructive => b"DESTRUCTIVE",
                MethodEffect::Unknown => b"UNKNOWN",
            },
        );
        self.flag(b"serverStreaming", method.server_streaming);
        self.requirements(&method.requirements);
        if let Some(permission) = &method.item_filter {
            self.member(b"itemFilter", &permission.key);
        }
        if let Some(address) = &method.address {
            self.address(address, resources);
        }
        if let Some(batch) = &method.batch {
            self.batch(batch);
        }
        if let Some(writer) = &method.writer {
            self.writer(writer);
        }
        self.bytes.push(b'}');
    }

    fn disposition(&mut self, disposition: &Disposition) {
        match disposition {
            Disposition::Requirements => self.word(b"disposition", b"REQUIREMENTS"),
            Disposition::HandlerPolicy(name) => {
                self.word(b"disposition", b"HANDLER_POLICY");
                self.member(b"handlerPolicy", name);
            }
            Disposition::Unimplemented => self.word(b"disposition", b"UNIMPLEMENTED"),
            Disposition::Undeclared => self.word(b"disposition", b"UNDECLARED"),
        }
    }

    fn requirements(&mut self, requirements: &[Requirement]) {
        self.name(b"requirements");
        self.bytes.push(b'[');
        for requirement in requirements.iter() {
            self.open(b'{');
            self.member(b"key", &requirement.permission.key);
            self.binding(b"binding", &requirement.binding);
            self.optional(b"condition", &requirement.condition);
            self.bytes.push(b'}');
        }
        self.bytes.push(b']');
    }

    fn address(&mut self, address: &Address, resources: &[Resource]) {
        self.name(b"address");
        self.bytes.push(b'{');
        self.word(
            b"operation",
            match address.operation {
                Standard::Get => b"GET",
                Standard::List => b"LIST",
                Standard::Create => b"CREATE",
                Standard::Update => b"UPDATE",
                Standard::Delete => b"DELETE",
                Standard::BatchGet => b"BATCH_GET",
                Standard::BatchCreate => b"BATCH_CREATE",
                Standard::BatchUpdate => b"BATCH_UPDATE",
                Standard::BatchDelete => b"BATCH_DELETE",
            },
        );
        self.member(b"resourceType", &address.resource_type);
        self.binding(b"binding", &address.binding);
        if matches!(address.operation, Standard::Create) {
            self.id_field(&address.resource_type, resources);
        }
        self.bytes.push(b'}');
    }

    /// Where a creation chooses its ID. AIP-133 names the field after the
    /// resource, and a request without it leaves the ID to the service.
    fn id_field(&mut self, resource_type: &String, resources: &[Resource]) {
        for resource in resources.iter() {
            if resource.resource_type == *resource_type {
                self.member(b"idField", &id_field_name(&resource.noun));
                return;
            }
        }
    }

    fn batch(&mut self, batch: &Batch) {
        self.name(b"batch");
        self.bytes.push(b'{');
        self.member(b"items", &batch.items);
        if let Some(parent) = &batch.parent {
            self.binding(b"parent", parent);
        }
        self.list(b"hoistedFields", &batch.hoisted);
        self.word(
            b"partialSuccess",
            match batch.partial {
                PartialSuccess::Never => b"NEVER",
                PartialSuccess::Always => b"ALWAYS",
                PartialSuccess::RequestSelected => b"REQUEST_SELECTED",
            },
        );
        self.optional(b"itemId", &batch.item_id);
        self.bytes.push(b'}');
    }

    fn writer(&mut self, writer: &Writer) {
        self.name(b"writer");
        self.bytes.push(b'{');
        self.word(
            b"operation",
            match writer.operation {
                Write::Create => b"CREATE",
                Write::Update => b"UPDATE",
                Write::Replace => b"REPLACE",
            },
        );
        self.member(b"body", &writer.body);
        self.flag(b"allowMissing", writer.upsert_declared);
        self.binding(b"binding", &writer.binding);
        self.name(b"messages");
        self.bytes.push(b'[');
        for message in writer.shape.messages.iter() {
            self.open(b'[');
            for member in message.iter() {
                self.write_field(member);
            }
            self.bytes.push(b']');
        }
        self.bytes.push(b']');
        self.bytes.push(b'}');
    }

    fn write_field(&mut self, member: &WriteField) {
        self.open(b'{');
        self.member(b"name", &member.name);
        if let Some(child) = member.child {
            self.name(b"child");
            push_i32_decimal(&mut self.bytes, child as i32);
        }
        self.flag(b"collection", member.collection);
        self.flag(b"writable", !member.excluded);
        self.optional(b"oneof", &member.oneof);
        if let Some(guard) = &member.guard {
            self.member(b"guard", &guard.key);
        }
        self.bytes.push(b'}');
    }

    /// Write the messages reached so far and those they lead to.
    fn messages(&mut self, schema: &Schema) {
        self.name(b"messages");
        self.bytes.push(b'[');
        let mut i = 0;
        while i < self.types.len() {
            if self.is_full() {
                break;
            }
            let name = self.types[i].clone();
            if let Some(message) = schema.message(&name) {
                self.message(message);
            }
            i += 1;
        }
        self.bytes.push(b']');
    }

    fn message(&mut self, message: &Message) {
        self.open(b'{');
        self.member(b"name", &message.name);
        self.flag(b"mapEntry", message.map_entry);
        self.name(b"fields");
        self.bytes.push(b'[');
        for column in message.fields.iter() {
            self.column(column);
        }
        self.bytes.push(b']');
        self.bytes.push(b'}');
    }

    fn column(&mut self, column: &Column) {
        self.open(b'{');
        self.member(b"name", &column.name);
        self.member(b"jsonName", &column.json_name);
        self.word(b"kind", kind(column.kind));
        if let Some(name) = &column.type_name {
            self.member(b"type", name);
            self.reach(name);
        }
        self.flag(b"repeated", column.repeated);
        self.flag(b"explicit", column.explicit);
        self.optional(b"oneof", &column.real_oneof);
        self.bytes.push(b'}');
    }

    fn enums(&mut self, schema: &Schema) {
        self.name(b"enums");
        self.bytes.push(b'[');
        let mut i = 0;
        while i < self.types.len() {
            if self.is_full() {
                break;
            }
            let name = self.types[i].clone();
            if let Some(enumeration) = schema.enumeration(&name) {
                self.enumeration(enumeration);
            }
            i += 1;
        }
        self.bytes.push(b']');
    }

    fn enumeration(&mut self, enumeration: &Enum) {
        self.open(b'{');
        self.member(b"name", &enumeration.name);
        self.flag(b"closed", enumeration.closed);
        self.name(b"values");
        self.bytes.push(b'[');
        for value in enumeration.values.iter() {
            self.open(b'{');
            self.member(b"name", &value.0);
            self.name(b"number");
            push_i32_decimal(&mut self.bytes, value.1);
            self.bytes.push(b'}');
        }
        self.bytes.push(b']');
        self.bytes.push(b'}');
    }

    fn any_types(&mut self, schema: &Schema) {
        self.name(b"anyTypes");
        self.bytes.push(b'[');
        for &index in schema.messages_by_name().iter() {
            if self.is_full() {
                break;
            }
            self.text(schema.messages[index].name.as_bytes());
        }
        self.bytes.push(b']');
    }
}

/// The name of a `FieldDescriptorProto.Type`, which registration has checked.
fn kind(number: u8) -> &'static [u8] {
    match number {
        1 => b"DOUBLE",
        2 => b"FLOAT",
        3 => b"INT64",
        4 => b"UINT64",
        5 => b"INT32",
        6 => b"FIXED64",
        7 => b"FIXED32",
        8 => b"BOOL",
        9 => b"STRING",
        10 => b"GROUP",
        11 => b"MESSAGE",
        12 => b"BYTES",
        13 => b"UINT32",
        14 => b"ENUM",
        15 => b"SFIXED32",
        16 => b"SFIXED64",
        17 => b"SINT32",
        _ => b"SINT64",
    }
}
