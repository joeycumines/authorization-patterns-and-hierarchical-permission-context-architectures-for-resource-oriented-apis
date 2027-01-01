//! Registration starts with wire declarations, not caller-provided keys.

use super::geometry::lower_camel;
use super::geometry::service_name;
use super::record::Annotation;
use super::record::Record;
use super::schema::imports::annotation;
use super::schema::{Column, Message, Rpc, Schema, Service, Table, add_name, identifier};
use super::{
    AccessClass, Address, Batch, Binding, Catalog, Disposition, Key, Method, MethodEffect,
    PartialSuccess, Permission, RegistrationError as Error, Requirement, Resource, Standard,
    Target,
};
use super::{field_guards, push_unique_text};
use crate::Pattern;
use crate::descriptor::{Write, Writer};
use crate::domain::{parents, same_patterns};
use alloc::string::String;
use alloc::vec::Vec;

mod diagnose;
mod module;
pub use diagnose::{Diagnostic, Place};
pub use module::{Api, Idempotency, Module, ModuleRpc};

#[derive(Clone)]
struct ServiceOptions {
    api: String,
    required: bool,
    imported: Vec<ImportedEntry>,
}

#[derive(Clone)]
struct ImportedEntry {
    method: String,
    authz: Option<Record>,
    no_side_effects: bool,
    unimplemented: bool,
}

fn same_wire_value(left: &crate::wire::Value, right: &crate::wire::Value) -> bool {
    match (left, right) {
        (crate::wire::Value::Varint(a), crate::wire::Value::Varint(b)) => *a == *b,
        (crate::wire::Value::Fixed64(a), crate::wire::Value::Fixed64(b)) => *a == *b,
        (crate::wire::Value::Bytes(a), crate::wire::Value::Bytes(b)) => crate::name::equal(a, b),
        (crate::wire::Value::Start, crate::wire::Value::Start) => true,
        (crate::wire::Value::End, crate::wire::Value::End) => true,
        (crate::wire::Value::Fixed32(a), crate::wire::Value::Fixed32(b)) => *a == *b,
        _ => false,
    }
}

fn same_wire_field(left: &crate::wire::Field, right: &crate::wire::Field) -> bool {
    if left.number != right.number {
        return false;
    }
    same_wire_value(&left.value, &right.value)
}

fn same_record_fields(left: &Record, right: &Record) -> bool {
    if left.fields.len() != right.fields.len() {
        return false;
    }
    let mut i = 0;
    while i < left.fields.len() {
        if !same_wire_field(&left.fields[i], &right.fields[i]) {
            return false;
        }
        i += 1;
    }
    true
}

pub(crate) fn same_texts(left: &[String], right: &[String]) -> bool {
    if left.len() != right.len() {
        return false;
    }
    let mut i = 0;
    while i < left.len() {
        if left[i] != right[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether two requirements have the same fields once decoded. How they are
/// encoded, such as a default value that is written out, does not count.
fn same_requirement(left: &Record, right: &Record) -> Result<bool, Error> {
    let kind = Annotation::Requirement;
    let (Ok(()), Ok(())) = (kind.check(left), kind.check(right)) else {
        return Ok(false);
    };
    if left.has_bytes(3) != right.has_bytes(3) || left.has_bytes(4) != right.has_bytes(4) {
        return Ok(false);
    }
    let (left_root, right_root) = (left.merged(4)?, right.merged(4)?);
    if !left_root.fields.is_empty() || !right_root.fields.is_empty() {
        return Ok(false);
    }
    Ok(left.number(1) == right.number(1)
        && left.string(2)? == right.string(2)?
        && left.string(3)? == right.string(3)?
        && left.string(5)? == right.string(5)?
        && left.string(6)? == right.string(6)?
        && (left.number(7) != 0) == (right.number(7) != 0)
        && same_texts(&left.strings(8)?, &right.strings(8)?)
        && (left.number(9) != 0) == (right.number(9) != 0))
}

fn same_requirements(left: &[Record], right: &[Record]) -> Result<bool, Error> {
    if left.len() != right.len() {
        return Ok(false);
    }
    let mut i = 0;
    while i < left.len() {
        if !same_requirement(&left[i], &right[i])? {
            return Ok(false);
        }
        i += 1;
    }
    Ok(true)
}

/// Whether two siblings declare the same for an imported RPC (§4.2). What this
/// version cannot read is the same only if every byte of it is.
fn same_declaration(left: &Record, right: &Record) -> Result<bool, Error> {
    if same_record_fields(left, right) {
        return Ok(true);
    }
    let kind = Annotation::Method;
    let (Ok(()), Ok(())) = (kind.check(left), kind.check(right)) else {
        return Ok(false);
    };
    // An imported RPC cannot have the standard form.
    if left.has_bytes(1) || right.has_bytes(1) || left.has_bytes(2) != right.has_bytes(2) {
        return Ok(false);
    }
    if left.string(2)? != right.string(2)?
        || left.string(4)? != right.string(4)?
        || left.number(5) != right.number(5)
    {
        return Ok(false);
    }
    same_requirements(&left.messages(3)?, &right.messages(3)?)
}

fn same_imported_entry(left: &ImportedEntry, right: &ImportedEntry) -> Result<bool, Error> {
    if left.method != right.method
        || left.no_side_effects != right.no_side_effects
        || left.unimplemented != right.unimplemented
    {
        return Ok(false);
    }
    match (&left.authz, &right.authz) {
        (None, None) => Ok(true),
        (Some(a), Some(b)) => same_declaration(a, b),
        _ => Ok(false),
    }
}

fn option_text_matches(value: &Option<String>, target: &String) -> bool {
    if let Some(found) = value {
        return *found == *target;
    }
    false
}

fn split_imported_method(method: &str) -> Result<(String, String), Error> {
    // A slash is one whole UTF-8 scalar. The RPC name must be a single
    // protobuf identifier, so it also rules out a second slash.
    let mut i = 0;
    for &b in method.as_bytes() {
        if b == b'/' {
            let (service, rest) = method.split_at(i);
            let (_, rpc) = rest.split_at(1);
            if !identifier(service, true) || !identifier(rpc, false) {
                return Err(Error::InvalidReference);
            }
            return Ok((String::from(service), String::from(rpc)));
        }
        i += 1;
    }
    Err(Error::InvalidReference)
}

/// The most resource types that one API can bind.
const MAX_RESOURCES: usize = 2048;

/// Every resource that a declaration can refer to: first those of the API's own
/// packages, then the imported ones.
struct Available {
    /// One for each message that defines a type, all with the same patterns and
    /// plural, and one for a type that only a file defines.
    resources: Vec<Resource>,
    local: usize,
    /// The imported types whose definitions do not agree, or are of no use.
    disputed: Vec<String>,
}

impl Available {
    /// Adds what a message or a file says about a type. A type that no
    /// declaration refers to need not be one this API can bind. Another
    /// definition cannot agree with one that is of no use here.
    fn add(&mut self, message: &String, option: &Record) {
        match Resource::read_optional(message, option, false) {
            Ok(resource) => self.define(resource),
            Err(_) => self.dispute(option),
        }
    }

    fn dispute(&mut self, option: &Record) {
        let Ok(name) = option.string(1) else {
            return;
        };
        let mut i = 0;
        while i < self.local {
            if self.resources[i].resource_type == name {
                return;
            }
            i += 1;
        }
        push_unique_text(&mut self.disputed, &name);
    }

    /// Adds a definition from outside the API's own packages. Those packages
    /// decide what their types are. Another type can be defined again, for
    /// example by the next version of its package, but only in the same way:
    /// the order of the files must not decide what a name means (§4.2).
    fn define(&mut self, mut resource: Resource) {
        let mut first = None;
        let mut listed = false;
        let mut i = 0;
        while i < self.resources.len() {
            if self.resources[i].resource_type == resource.resource_type {
                if first.is_none() {
                    first = Some(i);
                }
                if self.resources[i].message == resource.message {
                    listed = true;
                }
            }
            i += 1;
        }
        let Some(first) = first else {
            self.resources.push(resource);
            return;
        };
        if first >= self.local {
            self.compare(first, &resource);
        }
        if !listed && !resource.message.is_empty() {
            resource.plural = self.resources[first].plural.clone();
            resource.patterns = self.resources[first].patterns.clone();
            self.resources.push(resource);
        }
    }

    /// Only an unreferenced type can do without a plural (§4.2). A definition
    /// without one does not contradict another that has it.
    fn compare(&mut self, first: usize, resource: &Resource) {
        if contradicts(&self.resources[first], resource) {
            push_unique_text(&mut self.disputed, &resource.resource_type);
        }
        if self.resources[first].plural.is_empty() && !resource.plural.is_empty() {
            self.name_plural(first, resource);
        }
    }

    fn name_plural(&mut self, first: usize, resource: &Resource) {
        let mut i = first;
        while i < self.resources.len() {
            if self.resources[i].resource_type == resource.resource_type {
                self.resources[i].plural = resource.plural.clone();
            }
            i += 1;
        }
    }
}

fn contradicts(known: &Resource, other: &Resource) -> bool {
    !same_patterns(&known.patterns, &other.patterns)
        || !known.plural.is_empty() && !other.plural.is_empty() && known.plural != other.plural
}

impl Schema {
    fn service_options(&self, service: &Service) -> Result<ServiceOptions, Error> {
        let option = annotation(
            service.file,
            &service.options,
            self.tags.service,
            &self.annotators.service,
        )?;
        let Some(value) = option else {
            return Ok(ServiceOptions {
                api: String::new(),
                required: false,
                imported: Vec::new(),
            });
        };
        Annotation::Service.check(&value)?;
        let mut imported = Vec::new();
        let imported_entries = value.messages(3)?;
        for entry in imported_entries.iter() {
            Annotation::ImportedMethod.check(entry)?;
            let method = entry.string(1)?;
            let authz = entry.option(2)?;
            let no_side_effects = entry.number(3) != 0;
            let unimplemented = entry.number(4) != 0;
            if method.is_empty() || unimplemented && (authz.is_some() || no_side_effects) {
                return Err(Error::InvalidReference);
            }
            if !unimplemented && authz.is_none() {
                return Err(Error::AmbiguousDeclaration);
            }
            split_imported_method(&method)?;
            let mut duplicate = false;
            for prior in imported.iter() {
                let prior: &ImportedEntry = prior;
                if prior.method == method {
                    duplicate = true;
                    break;
                }
            }
            if duplicate {
                return Err(Error::DuplicateOption);
            }
            imported.push(ImportedEntry {
                method,
                authz,
                no_side_effects,
                unimplemented,
            });
        }
        Ok(ServiceOptions {
            api: value.string(1)?,
            required: value.number(2) != 0,
            imported,
        })
    }

    fn local_resources(&self, package: &String) -> Result<Vec<Resource>, Error> {
        let mut resources = Vec::new();
        for message in self.messages.iter() {
            if self.files[message.file].package != *package {
                continue;
            }
            if let Some(option) = annotation(
                message.file,
                &message.options,
                1053,
                &self.annotators.resource,
            )? {
                if resources.len() == MAX_RESOURCES {
                    return Err(Error::TooManyResources);
                }
                let resource = Resource::read(&message.name, &option)?;
                message.string_field(&resource.name_field)?;
                resource.check_distinct(&resources)?;
                resources.push(resource);
            }
        }
        Ok(resources)
    }

    fn file_resource_definitions(&self, file: usize) -> Result<Vec<Record>, Error> {
        if !self.annotators.definitions[file] {
            return Ok(Vec::new());
        }
        self.files[file].options.messages(1053)
    }

    fn add_message_resources(&self, available: &mut Available) -> Result<(), Error> {
        for message in self.messages.iter() {
            let Some(option) = annotation(
                message.file,
                &message.options,
                1053,
                &self.annotators.resource,
            )?
            else {
                continue;
            };
            available.add(&message.name, &option);
        }
        Ok(())
    }

    fn add_file_resources_at(&self, index: usize, available: &mut Available) -> Result<(), Error> {
        let defs = self.file_resource_definitions(index)?;
        let empty = String::new();
        for option in defs.iter() {
            available.add(&empty, option);
        }
        Ok(())
    }

    fn add_file_resources(&self, available: &mut Available) -> Result<(), Error> {
        let mut index = 0;
        while index < self.files.len() {
            self.add_file_resources_at(index, available)?;
            index += 1;
        }
        Ok(())
    }

    fn available_resources(&self, local: &[Resource]) -> Result<Available, Error> {
        let mut available = Available {
            resources: local.to_vec(),
            local: local.len(),
            disputed: Vec::new(),
        };
        self.add_message_resources(&mut available)?;
        self.add_file_resources(&mut available)?;
        self.check_guarded_types(&available)?;
        Ok(available)
    }

    /// A field guard refers to the type whose message has the field.
    fn check_guarded_types(&self, available: &Available) -> Result<(), Error> {
        for resource in available.resources.iter() {
            if available.disputed.contains(&resource.resource_type)
                && field_guards::guarded(self, resource)?
            {
                return Err(Error::ConflictingResource);
            }
        }
        Ok(())
    }

    fn method(
        &self,
        service: &Service,
        rpc: &Rpc,
        required: bool,
        standard_resources: &[Resource],
        available: &[Resource],
        api_service: &Option<String>,
    ) -> Result<Method, Error> {
        let path = super::service_member(&service.name, &rpc.name);
        let declaration = annotation(
            service.file,
            &rpc.options,
            self.tags.method,
            &self.annotators.method,
        )?;
        let Some(options) = declaration else {
            if required {
                return Err(Error::MissingDeclaration);
            }
            self.check_unguarded(service, rpc, standard_resources)?;
            return Ok(Method::residual(
                path,
                rpc,
                Disposition::Undeclared,
                MethodEffect::Unknown,
            ));
        };
        Annotation::Method.check(&options)?;
        let has_handler = options.has_bytes(2);
        let handler = options.string(2)?;
        let has_requirements = options.has_bytes(3);
        // These fields have no presence: a default value is an unset one.
        let has_filter = !options.string(4)?.is_empty();
        let has_partial = options.number(5) != 0;
        if options.has_bytes(1) {
            if has_handler
                || has_requirements
                || has_filter
                || has_partial
                || rpc.client_streaming
                || rpc.server_streaming
            {
                return Err(Error::InvalidMethodShape);
            }
            let derived = options.merged(1)?;
            Annotation::Standard.check(&derived)?;
            return self.read_standard(service, rpc, path, &derived, standard_resources);
        }
        if has_handler {
            if handler.is_empty() || has_requirements || has_filter || has_partial {
                return Err(Error::AmbiguousDeclaration);
            }
            self.check_unguarded(service, rpc, standard_resources)?;
            let effect = if rpc.options.number(34) == 1 {
                MethodEffect::ReadOnly
            } else {
                MethodEffect::Unknown
            };
            return Ok(Method::residual(
                path,
                rpc,
                Disposition::HandlerPolicy(handler),
                effect,
            ));
        }
        if !has_requirements || rpc.client_streaming {
            return Err(Error::AmbiguousDeclaration);
        }
        // Explicit bindings follow the actual input descriptor. For example,
        // WatchWidget can open with the same GetWidgetRequest as GetWidget.
        let side_effect_free = rpc.options.number(34) == 1;
        self.read_declared(
            service,
            rpc,
            path,
            &options,
            side_effect_free,
            standard_resources,
            available,
            api_service,
        )
    }

    fn read_standard(
        &self,
        service: &Service,
        rpc: &Rpc,
        path: String,
        option: &Record,
        resources: &[Resource],
    ) -> Result<Method, Error> {
        if !self.standard_request(service, rpc) {
            return Err(Error::InvalidMethodShape);
        }
        let Some(input) = self.message(&rpc.input) else {
            return Err(Error::UnresolvedType);
        };
        let Some(output) = self.message(&rpc.output) else {
            return Err(Error::UnresolvedType);
        };
        let (index, mut address) = self.identify(service, rpc, input, output, resources)??;
        let operation = address.operation;
        if rpc.options.number(34) == 1
            && matches!(
                operation,
                Standard::Create
                    | Standard::Update
                    | Standard::Delete
                    | Standard::BatchCreate
                    | Standard::BatchUpdate
                    | Standard::BatchDelete
            )
        {
            return Err(Error::InvalidMethodShape);
        }
        let resource = &resources[index];
        let wildcard_variables = option.strings(1)?;
        if !wildcard_variables.is_empty() && !takes_wildcards(input, &address) {
            return Err(Error::InvalidWildcard);
        }
        validate_wildcards(resource, &wildcard_variables)?;
        if !address.binding.per_item {
            address.binding.wildcard_variables = wildcard_variables.clone();
        }
        if matches!(operation, Standard::Delete | Standard::BatchDelete) {
            input.bool_field(&String::from("allow_missing"))?;
        }
        let mut method = Method::residual(
            path,
            rpc,
            Disposition::Requirements,
            standard_effect(operation),
        );
        method.requirements.push(Requirement {
            permission: standard_permission(resource, operation),
            binding: address.binding.clone(),
            condition: None,
        });
        if let Some(upsert) = self.standard_upsert(input, resource, &address)? {
            method.requirements.push(upsert);
        }
        method.writer = self.shape_writer(input, resource, &address)?;
        method.address = Some(address);
        method.batch = self.read_batch(
            service,
            rpc,
            &method,
            input,
            output,
            resources,
            None,
            wildcard_variables,
        )?;
        Ok(method)
    }

    /// Where an AIP-shaped request names what it acts on. This is independent
    /// of the permissions the RPC declares: checking a BatchGet once at the
    /// service root does not make its item names optional (§4.3).
    fn shape_address(
        &self,
        input: &Message,
        resource: &Resource,
        operation: Standard,
    ) -> Result<Address, Error> {
        let mut per_item = false;
        let mut patterns = resource.patterns.clone();
        let target = match operation {
            Standard::Get | Standard::Delete => {
                let name = String::from("name");
                let field = input.string_field(&name)?;
                self.reference(input.file, field, &resource.resource_type, false)?;
                Target::Resource(name)
            }
            Standard::List | Standard::Create => {
                patterns = parents(&resource.patterns);
                self.shape_parent(input, resource, &patterns)?
            }
            Standard::Update => {
                input.check_update_mask()?;
                Target::Resource(self.body_name(input, resource)?)
            }
            Standard::BatchGet | Standard::BatchDelete => {
                per_item = true;
                let items = batch_names_or_requests(self, input, resource)?;
                if items.as_str() == "names" {
                    Target::Resource(item_path(&items))
                } else {
                    Target::Resource(item_request_path(&items, &String::from("name")))
                }
            }
            Standard::BatchCreate => {
                per_item = true;
                patterns = parents(&resource.patterns);
                let child = self.request_message(input)?;
                child.message_field(&resource.message)?;
                let declared = child.named(b"parent").is_some();
                if declared {
                    let field = child.string_field(&String::from("parent"))?;
                    self.reference(child.file, field, &resource.resource_type, true)?;
                }
                batch_create_target(&patterns, declared, &String::from("requests"))
            }
            Standard::BatchUpdate => {
                per_item = true;
                input.check_update_mask()?;
                let child = self.request_message(input)?;
                child.check_update_mask()?;
                let nested = self.body_name(child, resource)?;
                Target::Resource(item_request_path(&String::from("requests"), &nested))
            }
        };
        Ok(Address {
            operation,
            resource_type: resource.resource_type.clone(),
            binding: Binding {
                target,
                patterns,
                per_item,
                wildcard_variables: Vec::new(),
            },
        })
    }

    fn shape_parent(
        &self,
        input: &Message,
        resource: &Resource,
        parents: &[Pattern],
    ) -> Result<Target, Error> {
        if input.named(b"parent").is_some() {
            let parent = String::from("parent");
            let field = input.string_field(&parent)?;
            self.reference(input.file, field, &resource.resource_type, true)?;
            return Ok(Target::Parent(parent));
        }
        if super::only_root(parents) {
            return Ok(Target::Root);
        }
        Err(Error::InvalidMethodShape)
    }

    /// The child request message of a batch's `requests` field.
    fn request_message(&self, input: &Message) -> Result<&Message, Error> {
        let child = input.repeated_message_field(&String::from("requests"))?;
        match self.message(&child) {
            Some(message) => Ok(message),
            None => Err(Error::UnresolvedType),
        }
    }

    /// The path to the name of the resource an Update request carries.
    fn body_name(&self, request: &Message, resource: &Resource) -> Result<String, Error> {
        let body = request.message_field(&resource.message)?;
        self.resource_name_field(&resource.message, &resource.name_field)?;
        Ok(super::qualified(&body.name, &resource.name_field))
    }

    /// `allow_missing` adds create on the resource's parent (§4.2).
    fn standard_upsert(
        &self,
        input: &Message,
        resource: &Resource,
        address: &Address,
    ) -> Result<Option<Requirement>, Error> {
        let flag = String::from("allow_missing");
        let (declared, condition) = match address.operation {
            Standard::Update => (input.bool_field(&flag)?, flag),
            Standard::BatchUpdate => (
                self.request_message(input)?.bool_field(&flag)?,
                item_request_path(&String::from("requests"), &flag),
            ),
            _ => return Ok(None),
        };
        let Target::Resource(path) = &address.binding.target else {
            return Ok(None);
        };
        if !declared {
            return Ok(None);
        }
        Ok(Some(Requirement {
            permission: standard_permission(resource, Standard::Create),
            binding: Binding {
                target: Target::ParentOf(path.clone()),
                patterns: resource.patterns.clone(),
                per_item: address.binding.per_item,
                wildcard_variables: Vec::new(),
            },
            condition: Some(condition),
        }))
    }

    /// The write a Create or Update shape performs, for Field Guards (§4.5).
    fn shape_writer(
        &self,
        input: &Message,
        resource: &Resource,
        address: &Address,
    ) -> Result<Option<Writer>, Error> {
        let creates = matches!(address.operation, Standard::Create | Standard::BatchCreate);
        if !creates && !matches!(address.operation, Standard::Update | Standard::BatchUpdate) {
            return Ok(None);
        }
        let request = if address.binding.per_item {
            self.request_message(input)?
        } else {
            input
        };
        let field = request.message_field(&resource.message)?;
        let body = if address.binding.per_item {
            item_request_path(&String::from("requests"), &field.name)
        } else {
            field.name.clone()
        };
        let mut operation = Write::Create;
        let mut upsert_declared = false;
        if !creates {
            operation = update_writer_operation(request);
            upsert_declared = request.bool_field(&String::from("allow_missing"))?;
        }
        Ok(Some(Writer {
            operation,
            body,
            binding: address.binding.clone(),
            shape: field_guards::shape(self, resource)?,
            upsert_declared,
        }))
    }

    /// Record the shape of an RPC with explicit permissions. One that only
    /// resembles a standard method is a custom method.
    fn attach_shape(
        &self,
        service: &Service,
        rpc: &Rpc,
        method: &mut Method,
        input: &Message,
        output: &Message,
        standard_resources: &[Resource],
    ) -> Result<(), Error> {
        if !self.standard_request(service, rpc) {
            return Ok(());
        }
        let (index, mut address) =
            match self.identify(service, rpc, input, output, standard_resources) {
                Ok(Ok(found)) => found,
                Ok(Err(_)) => return Ok(()),
                Err(_) => return Err(Error::InvalidMethodShape),
            };
        let resource = &standard_resources[index];
        address.binding.wildcard_variables =
            declared_wildcards(&method.requirements, &address.binding.target);
        method.writer = self.shape_writer(input, resource, &address)?;
        method.address = Some(address);
        Ok(())
    }

    /// What a method's items share. Every method that expands one repeated
    /// field has items, whether or not it is an AIP batch (§§4.2-4.3).
    fn read_batch(
        &self,
        service: &Service,
        rpc: &Rpc,
        method: &Method,
        input: &Message,
        output: &Message,
        available: &[Resource],
        declared_partial: Option<u64>,
        parent_variables: Vec<String>,
    ) -> Result<Option<Batch>, Error> {
        let mut containers = item_containers(method);
        if containers.is_empty()
            && declares_bool_field(input, &String::from("return_partial_success"))
        {
            // No declared binding chooses the field. Never guess a result
            // index from declaration order: §4.3 requires a single item list.
            containers = repeated_messages(input);
        }
        let partial = self.read_partial(
            service,
            rpc,
            method,
            input,
            output,
            declared_partial,
            containers.len(),
        )?;
        if containers.len() != 1 {
            return Ok(None);
        }
        let items = containers[0].clone();
        let mut hoisted = Vec::new();
        let mut item_id = None;
        if let Some(child) = self.item_message(input, &items) {
            hoisted = self.hoisted_fields(method, input, child, &items)?;
            item_id = chosen_id_field(method, child, available);
        }
        let all_failed = match partial {
            PartialSuccess::Never => String::new(),
            _ => self.failure_message(service, rpc),
        };
        Ok(Some(Batch {
            items,
            parent: self.batch_parent(method, input, available, parent_variables)?,
            hoisted,
            partial,
            item_id,
            all_failed,
        }))
    }

    /// The fields a batch hoists from its child request, with the checks that
    /// each binds the same thing at both levels (§4.2).
    fn hoisted_fields(
        &self,
        method: &Method,
        input: &Message,
        child: &Message,
        items: &String,
    ) -> Result<Vec<String>, Error> {
        if method.is_standard(Standard::BatchUpdate) {
            self.check_hoisted(input, child, b"update_mask")?;
            self.check_hoisted(input, child, b"allow_missing")?;
        }
        if method.is_standard(Standard::BatchDelete) {
            child.bool_field(&String::from("allow_missing"))?;
        }
        let hoisted = shared_fields(input, child, items);
        for requirement in method.requirements.iter() {
            self.check_hoisted_requirement(input, child, requirement, &hoisted)?;
        }
        Ok(hoisted)
    }

    fn read_partial(
        &self,
        service: &Service,
        rpc: &Rpc,
        method: &Method,
        input: &Message,
        output: &Message,
        declared: Option<u64>,
        containers: usize,
    ) -> Result<PartialSuccess, Error> {
        let stated = match declared {
            None | Some(0) => None,
            Some(value) => Some(partial_success_value(value)?),
        };
        let capable =
            containers == 1 && !method.is_standard(Standard::BatchGet) && !rpc.server_streaming;
        let partial = match stated {
            Some(value) => {
                if !capable {
                    return Err(Error::InvalidMethodShape);
                }
                value
            }
            None => self.derive_partial(service, rpc, input, output),
        };
        if matches!(partial, PartialSuccess::Never) {
            return Ok(PartialSuccess::Never);
        }
        if !capable {
            if containers > 1 {
                return Err(Error::InvalidMethodShape);
            }
            return Ok(PartialSuccess::Never);
        }
        if output.name.as_str() != "google.longrunning.Operation" {
            return Err(Error::InvalidMethodShape);
        }
        if matches!(partial, PartialSuccess::RequestSelected)
            && !declares_bool_field(input, &String::from("return_partial_success"))
        {
            return Err(Error::InvalidMethodShape);
        }
        Ok(partial)
    }

    /// The message of a top-level repeated field, if it holds messages.
    fn item_message(&self, input: &Message, items: &String) -> Option<&Message> {
        let Some(field) = input.named(items.as_bytes()) else {
            return None;
        };
        if field.kind != 11 || !field.repeated {
            return None;
        }
        match &field.type_name {
            Some(name) => self.message(name),
            None => None,
        }
    }

    /// The top-level parent of a batch. An AIP batch must declare it as the
    /// parent of its items; elsewhere it counts only when it is.
    fn batch_parent(
        &self,
        method: &Method,
        input: &Message,
        available: &[Resource],
        wildcard_variables: Vec<String>,
    ) -> Result<Option<Binding>, Error> {
        let Some(field) = input.named(b"parent") else {
            return Ok(None);
        };
        let resource_type = if let Some(address) = &method.address {
            let field = input.string_field(&String::from("parent"))?;
            self.reference(input.file, field, &address.resource_type, true)?;
            address.resource_type.clone()
        } else {
            if field.kind != 9 || field.repeated {
                return Ok(None);
            }
            let Some((name, true)) = self.reference_info(input.file, field)? else {
                return Ok(None);
            };
            if !items_have_type(&method.requirements, &name) {
                return Ok(None);
            }
            name
        };
        let Some(resource) = find_resource(available, &resource_type) else {
            return Err(Error::InvalidReference);
        };
        Ok(Some(Binding {
            target: Target::Parent(String::from("parent")),
            patterns: parents(&resource.patterns),
            per_item: false,
            wildcard_variables,
        }))
    }

    /// A hoisted target or condition binds the same kind of value at both
    /// levels (§4.2).
    fn check_hoisted_requirement(
        &self,
        input: &Message,
        child: &Message,
        requirement: &Requirement,
        hoisted: &[String],
    ) -> Result<(), Error> {
        if let Some(path) = requirement.binding.target.path() {
            self.check_hoisted_path(input, child, path, hoisted)?;
        }
        if let Some(path) = &requirement.condition {
            self.check_hoisted_path(input, child, path, hoisted)?;
        }
        Ok(())
    }

    fn check_hoisted_path(
        &self,
        input: &Message,
        child: &Message,
        path: &String,
        hoisted: &[String],
    ) -> Result<(), Error> {
        let Some(name) = item_first_field(path) else {
            return Ok(());
        };
        if !hoisted.contains(&name) {
            return Ok(());
        }
        let (Some(top), Some(down)) = (input.named(name.as_bytes()), child.named(name.as_bytes()))
        else {
            return Ok(());
        };
        if top.kind != down.kind
            || top.repeated != down.repeated
            || !same_type(&top.type_name, &down.type_name)
        {
            return Err(Error::InvalidMethodShape);
        }
        if top.kind == 9 {
            let above = self.reference_info(input.file, top)?;
            let below = self.reference_info(child.file, down)?;
            if !same_reference(&above, &below) {
                return Err(Error::InvalidMethodShape);
            }
        }
        Ok(())
    }

    /// Whether an RPC is unary and takes the request message of its name (§4.2).
    fn standard_request(&self, service: &Service, rpc: &Rpc) -> bool {
        let package = &self.files[service.file].package;
        rpc.input == rpc_message(package, &rpc.name, "Request")
            && !rpc.client_streaming
            && !rpc.server_streaming
    }

    /// The resource an RPC's name, response and request make it a standard
    /// method of, and what it addresses (§4.2). Two resources of one package
    /// can share a type name under different service names, so the name alone
    /// does not say which is meant. The inner error says why there is none.
    /// The outer error is final: see `consider`.
    fn identify(
        &self,
        service: &Service,
        rpc: &Rpc,
        input: &Message,
        output: &Message,
        resources: &[Resource],
    ) -> Result<Result<(usize, Address), Error>, Error> {
        let package = &self.files[service.file].package;
        let mut found = Err(Error::InvalidMethodShape);
        let mut index = 0;
        while index < resources.len() {
            let resource = &resources[index];
            if let Some(operation) = named_operation(&rpc.name, resource)
                && self.standard_output(operation, rpc, resource, output, package)
            {
                found = self.consider(found, input, resource, index, operation)?;
            }
            index += 1;
        }
        Ok(found)
    }

    /// Match an RPC to a resource its name and response fit, unless it has a
    /// match already. A writer that fits a guarded resource and is not matched
    /// to it cannot be served: nothing would check those guards (§4.5).
    fn consider(
        &self,
        found: Result<(usize, Address), Error>,
        input: &Message,
        resource: &Resource,
        index: usize,
        operation: Standard,
    ) -> Result<Result<(usize, Address), Error>, Error> {
        let kept = match found {
            Ok(found) => Ok(found),
            Err(_) => match self.shape_address(input, resource, operation) {
                Ok(address) => return Ok(Ok((index, address))),
                Err(error) => Err(error),
            },
        };
        if operation.writes_fields() && field_guards::guarded(self, resource)? {
            return match kept {
                Ok(_) => Err(Error::InvalidMethodShape),
                Err(error) => Err(error),
            };
        }
        Ok(kept)
    }

    /// A handler or the deployment decides this RPC, and neither learns which
    /// guards a call needs. So it cannot be a standard writer of a guarded
    /// resource, of which the server must enforce every guard (§4.5).
    fn check_unguarded(
        &self,
        service: &Service,
        rpc: &Rpc,
        resources: &[Resource],
    ) -> Result<(), Error> {
        if !self.standard_request(service, rpc) {
            return Ok(());
        }
        let package = &self.files[service.file].package;
        for resource in resources {
            if self.writes_guarded(rpc, resource, package)? {
                return Err(Error::InvalidMethodShape);
            }
        }
        Ok(())
    }

    fn writes_guarded(
        &self,
        rpc: &Rpc,
        resource: &Resource,
        package: &String,
    ) -> Result<bool, Error> {
        let Some(operation) = named_operation(&rpc.name, resource) else {
            return Ok(false);
        };
        if !operation.writes_fields() || !field_guards::guarded(self, resource)? {
            return Ok(false);
        }
        let Some(output) = self.message(&rpc.output) else {
            return Err(Error::UnresolvedType);
        };
        Ok(self.standard_output(operation, rpc, resource, output, package))
    }

    fn standard_output(
        &self,
        operation: Standard,
        rpc: &Rpc,
        resource: &Resource,
        output: &Message,
        package: &String,
    ) -> bool {
        let response = rpc_message(package, &rpc.name, "Response");
        let is_operation = output.name.as_str() == "google.longrunning.Operation";
        match operation {
            Standard::Get => output.name == resource.message,
            Standard::List => output.name == response && output.lists(&resource.message),
            Standard::Create | Standard::Update => output.name == resource.message || is_operation,
            Standard::Delete => {
                output.name == resource.message
                    || output.name.as_str() == "google.protobuf.Empty"
                    || is_operation
            }
            Standard::BatchGet => output.name == response && output.lists(&resource.message),
            Standard::BatchCreate | Standard::BatchUpdate => {
                is_operation || output.name == response && output.lists(&resource.message)
            }
            Standard::BatchDelete => {
                output.name.as_str() == "google.protobuf.Empty"
                    || is_operation
                    || output.name == response && output.lists(&resource.message)
            }
        }
    }

    fn check_hoisted(&self, input: &Message, child: &Message, name: &[u8]) -> Result<(), Error> {
        if input.named(name).is_none() {
            return Ok(());
        }
        if child.named(name).is_none() {
            return Err(Error::InvalidMethodShape);
        }
        let Some(top) = input.named(name) else {
            return Err(Error::InvalidMethodShape);
        };
        let Some(down) = child.named(name) else {
            return Err(Error::InvalidMethodShape);
        };
        if top.kind != down.kind || top.repeated || down.repeated {
            return Err(Error::InvalidMethodShape);
        }
        if crate::name::equal(name, b"allow_missing") && top.kind != 8 {
            return Err(Error::InvalidMethodShape);
        }
        Ok(())
    }

    fn derive_partial(
        &self,
        service: &Service,
        rpc: &Rpc,
        input: &Message,
        output: &Message,
    ) -> PartialSuccess {
        if output.name.as_str() != "google.longrunning.Operation" {
            return PartialSuccess::Never;
        }
        if declares_bool_field(input, &String::from("return_partial_success")) {
            return PartialSuccess::RequestSelected;
        }
        match self.failure_metadata(service, rpc) {
            Some(_) => PartialSuccess::Always,
            None => PartialSuccess::Never,
        }
    }

    /// AIP-233 to AIP-235 fix the text and name the metadata message in it.
    fn failure_message(&self, service: &Service, rpc: &Rpc) -> String {
        let Some(metadata) = self.failure_metadata(service, rpc) else {
            return String::from("None of the requests succeeded.");
        };
        let mut message = String::from("None of the requests succeeded, refer to the ");
        message.push_str(&metadata);
        message.push_str(".failed_requests for individual error details");
        message
    }

    /// The declared `metadata_type`, if that message has `failed_requests`.
    /// A name is looked up in the service's package first: AIP-151 qualifies
    /// only messages of other packages.
    fn failure_metadata(&self, service: &Service, rpc: &Rpc) -> Option<String> {
        if !self.annotators.operation[service.file] {
            return None;
        }
        let option = match rpc.options.option(1049) {
            Ok(Some(value)) => value,
            _ => return None,
        };
        let metadata = match option.string(2) {
            Ok(value) => value,
            Err(_) => return None,
        };
        if metadata.is_empty() {
            return None;
        }
        let package = &self.files[service.file].package;
        let local = self.message(&super::qualified(package, &metadata));
        let found = if local.is_some() {
            local
        } else {
            self.message(&metadata)
        };
        let Some(message) = found else {
            return None;
        };
        if message.named(b"failed_requests").is_none() {
            return None;
        }
        Some(metadata)
    }

    fn resource_name_field(&self, message: &String, name: &String) -> Result<(), Error> {
        let Some(resource) = self.message(message) else {
            return Err(Error::UnresolvedType);
        };
        resource.string_field(name)?;
        Ok(())
    }

    fn read_requirements_list(
        &self,
        input: &Message,
        records: &[Record],
        available: &[Resource],
        api_service: &Option<String>,
    ) -> Result<Vec<Requirement>, Error> {
        let mut out = Vec::new();
        for record in records.iter() {
            out.push(self.read_requirement(input, record, available, api_service)?);
        }
        Ok(out)
    }

    /// An RPC with explicit requirements, local or imported.
    fn read_declared(
        &self,
        service: &Service,
        rpc: &Rpc,
        path: String,
        options: &Record,
        side_effect_free: bool,
        standard_resources: &[Resource],
        available: &[Resource],
        api_service: &Option<String>,
    ) -> Result<Method, Error> {
        let Some(input) = self.message(&rpc.input) else {
            return Err(Error::UnresolvedType);
        };
        let Some(output) = self.message(&rpc.output) else {
            return Err(Error::UnresolvedType);
        };
        let records = options.messages(3)?;
        if records.is_empty() {
            return Err(Error::AmbiguousDeclaration);
        }
        let mut method =
            Method::residual(path, rpc, Disposition::Requirements, MethodEffect::Unknown);
        method.requirements =
            self.read_requirements_list(input, &records, available, api_service)?;
        if all_conditional(&method.requirements) {
            return Err(Error::InvalidMethodShape);
        }
        let filter = options.string(4)?;
        if !filter.is_empty() {
            if names_standard(&rpc.name, standard_resources) || names_items(&method.requirements) {
                return Err(Error::InvalidMethodShape);
            }
            let first = &method.requirements[0];
            method.item_filter = Some(read_item_filter(filter, first, available, api_service)?);
        }
        self.attach_shape(service, rpc, &mut method, input, output, standard_resources)?;
        let parent = Target::Parent(String::from("parent"));
        let variables = declared_wildcards(&method.requirements, &parent);
        method.batch = self.read_batch(
            service,
            rpc,
            &method,
            input,
            output,
            available,
            options.integer(5),
            variables,
        )?;
        if side_effect_free && has_mutating_requirement(&method.requirements, &method.writer) {
            return Err(Error::InvalidMethodShape);
        }
        method.effect = derive_effect(&method.requirements, &method.writer, side_effect_free);
        Ok(method)
    }

    /// The resources an imported RPC can be a standard method of. It is an
    /// explicit declaration of the API that implements it, so its shape binds
    /// to the API's resource roster (§4.2). A resource of its own package
    /// counts too when its name writes one that needs a guard checked (§4.5).
    fn import_resources(
        &self,
        package: &String,
        rpc: &Rpc,
        roster: &[Resource],
    ) -> Result<Vec<Resource>, Error> {
        let mut resources = roster.to_vec();
        for message in self.messages.iter() {
            if self.files[message.file].package != *package
                || is_resource_message(roster, &message.name)
            {
                continue;
            }
            let Some(option) = annotation(
                message.file,
                &message.options,
                1053,
                &self.annotators.resource,
            )?
            else {
                continue;
            };
            // Names no declaration refers to need not be ones this API can bind.
            let Ok(resource) = Resource::read_optional(&message.name, &option, false) else {
                continue;
            };
            if names_writer(&rpc.name, &resource) && field_guards::guarded(self, &resource)? {
                resources.push(resource);
            }
        }
        Ok(resources)
    }

    /// Standard forms are rejected on imported methods (§4.2).
    fn resolve_imported_method(
        &self,
        entry: &ImportedEntry,
        roster: &[Resource],
        available: &[Resource],
        api_service: &Option<String>,
        advisory: bool,
    ) -> Result<Method, Error> {
        let (service_name, rpc_name) = split_imported_method(&entry.method)?;
        let Some(service) = self.service(&service_name) else {
            return Err(Error::InvalidReference);
        };
        let mut selected = None;
        let mut i = 0;
        while i < service.methods.len() {
            if service.methods[i].name == rpc_name {
                selected = Some(&service.methods[i]);
                break;
            }
            i += 1;
        }
        let Some(rpc) = selected else {
            return Err(Error::InvalidReference);
        };
        if entry.unimplemented {
            return Ok(Method::residual(
                entry.method.clone(),
                rpc,
                Disposition::Unimplemented,
                MethodEffect::Unknown,
            ));
        }
        // Keep broken references fatal: there is no RPC to describe. Once
        // resolved, an unsupported declaration affects only that RPC, just
        // as it does for a method on a local sibling.
        match self.imported_declaration(service, rpc, entry, roster, available, api_service) {
            Err(_) if advisory => Ok(Method::residual(
                entry.method.clone(),
                rpc,
                Disposition::Undeclared,
                MethodEffect::Unknown,
            )),
            result => result,
        }
    }

    fn imported_declaration(
        &self,
        service: &Service,
        rpc: &Rpc,
        entry: &ImportedEntry,
        roster: &[Resource],
        available: &[Resource],
        api_service: &Option<String>,
    ) -> Result<Method, Error> {
        let Some(options) = &entry.authz else {
            return Err(Error::AmbiguousDeclaration);
        };
        Annotation::Method.check(options)?;
        if options.has_bytes(1) {
            return Err(Error::InvalidMethodShape);
        }
        let has_handler = options.has_bytes(2);
        let handler = options.string(2)?;
        let has_requirements = options.has_bytes(3);
        // These fields have no presence: a default value is an unset one.
        let has_filter = !options.string(4)?.is_empty();
        let has_partial = options.number(5) != 0;
        if has_handler {
            if handler.is_empty() || has_requirements || has_filter || has_partial {
                return Err(Error::AmbiguousDeclaration);
            }
            let package = &self.files[service.file].package;
            let resources = self.import_resources(package, rpc, roster)?;
            self.check_unguarded(service, rpc, &resources)?;
            let read_only = imported_method_side_effect_free(rpc, entry);
            return Ok(Method::residual(
                entry.method.clone(),
                rpc,
                Disposition::HandlerPolicy(handler),
                handler_effect(read_only),
            ));
        }
        if !has_requirements || rpc.client_streaming {
            return Err(Error::AmbiguousDeclaration);
        }
        let package = &self.files[service.file].package;
        let resources = self.import_resources(package, rpc, roster)?;
        self.read_declared(
            service,
            rpc,
            entry.method.clone(),
            options,
            imported_method_side_effect_free(rpc, entry),
            &resources,
            available,
            api_service,
        )
    }

    fn resolve_requirement_target(
        &self,
        input: &Message,
        service_root: bool,
        target_field: String,
        stated_type: &String,
        parent_target: bool,
        resources: &[Resource],
        api_service: &Option<String>,
    ) -> Result<(String, String, usize), Error> {
        if service_root {
            let resource_type = service_root_type(api_service, resources, stated_type)?;
            Ok((resource_type, String::new(), 0))
        } else {
            let path = if target_field.is_empty() {
                match default_target(input, resources) {
                    Some(path) => path,
                    None => return Err(Error::InvalidMethodShape),
                }
            } else {
                target_field
            };
            let (resolved, repeated_count) = self.resolve_field_path(input, &path)?;
            // A repeated field resolves only through `[]`, which names its items.
            if repeated_count > 1 || resolved.field.kind != 9 {
                return Err(Error::InvalidMethodShape);
            }
            let reference = match self.reference_info(resolved.file, &resolved.field)? {
                Some(reference) => Some(reference),
                None => own_name_type(resources, &resolved),
            };
            if parent_target {
                if let Some((_, true)) = &reference {
                    return Err(Error::InvalidMethodShape);
                }
            }
            let resource_type = if stated_type.is_empty() {
                match reference {
                    Some((found, _)) => found,
                    None => return Err(Error::InvalidReference),
                }
            } else {
                if let Some((found, _)) = &reference {
                    if *found != *stated_type {
                        return Err(Error::InvalidReference);
                    }
                }
                required_plural_type(resources, stated_type)?
            };
            Ok((resource_type, path, repeated_count))
        }
    }

    fn resolve_requirement_patterns(
        &self,
        input: &Message,
        resources: &[Resource],
        resource_type: &String,
        path: &String,
        parent_target: bool,
    ) -> Result<Vec<Pattern>, Error> {
        if path.is_empty() {
            root_only_patterns(resources, resource_type)
        } else if !parent_target && is_parent_reference(self, input, path)? {
            Ok(parents(&plural_patterns(resources, resource_type)?))
        } else {
            plural_patterns(resources, resource_type)
        }
    }

    fn resolve_requirement_target_kind(
        &self,
        input: &Message,
        path: String,
        parent_target: bool,
    ) -> Result<Target, Error> {
        if path.is_empty() {
            Ok(Target::Root)
        } else if parent_target {
            Ok(Target::ParentOf(path))
        } else if is_parent_reference(self, input, &path)? {
            Ok(Target::Parent(path))
        } else {
            Ok(Target::Resource(path))
        }
    }

    fn read_requirement(
        &self,
        input: &Message,
        option: &Record,
        resources: &[Resource],
        api_service: &Option<String>,
    ) -> Result<Requirement, Error> {
        Annotation::Requirement.check(option)?;
        let class = read_access_class(option.number(1))?;
        let operation = option.string(2)?;
        if !lower_camel(&operation) {
            return Err(Error::InvalidMethodShape);
        }
        let explicit_only = option.number(7) != 0;
        let wildcard_variables = option.strings(8)?;
        let stated_type = option.string(5)?;
        let target_field = option.string(3)?;
        if option.has_bytes(3) && target_field.is_empty() {
            return Err(Error::InvalidMethodShape);
        }
        let service_root = option.has_bytes(4);
        if service_root {
            Annotation::ServiceRoot.check(&option.merged(4)?)?;
        }
        let parent_target = option.number(9) != 0;
        if parent_target && service_root {
            return Err(Error::InvalidMethodShape);
        }
        let condition = read_requirement_condition(self, input, option)?;
        let (resource_type, path, repeated_count) = self.resolve_requirement_target(
            input,
            service_root,
            target_field,
            &stated_type,
            parent_target,
            resources,
            api_service,
        )?;
        let per_item = !service_root && repeated_count == 1;
        if let Some(cond) = &condition {
            if let Some(cond_container) = super::repeated_container(cond) {
                if !per_item {
                    return Err(Error::InvalidMethodShape);
                }
                let Some(target_container) = super::repeated_container(&path) else {
                    return Err(Error::InvalidMethodShape);
                };
                if target_container != cond_container {
                    return Err(Error::InvalidMethodShape);
                }
            }
        }
        let patterns = self.resolve_requirement_patterns(
            input,
            resources,
            &resource_type,
            &path,
            parent_target,
        )?;
        validate_requirement_wildcards(
            resources,
            &resource_type,
            &path,
            parent_target,
            class,
            per_item,
            &wildcard_variables,
        )?;
        let target = self.resolve_requirement_target_kind(input, path, parent_target)?;
        let binding = Binding {
            target,
            patterns,
            per_item,
            wildcard_variables,
        };
        let plural = plural_for_requirement(resources, &resource_type, api_service)?;
        let permission = Permission {
            key: super::qualified(&plural, &operation),
            resource_type,
            operation,
            class,
            explicit_only,
        };
        Ok(Requirement {
            permission,
            binding,
            condition,
        })
    }

    fn resolve_field_path(
        &self,
        input: &Message,
        path: &String,
    ) -> Result<(ResolvedField, usize), Error> {
        let segments = match split_field_path(path) {
            Some(value) => value,
            None => return Err(Error::InvalidMethodShape),
        };
        let mut current_name = input.name.clone();
        let mut repeated_count = 0;
        let mut index = 0;
        while index < segments.len() {
            let segment = &segments[index];
            let Some(current) = self.message(&current_name) else {
                return Err(Error::UnresolvedType);
            };
            let Some(field) = current.named(segment.name.as_bytes()) else {
                return Err(Error::InvalidMethodShape);
            };
            if segment.repeated {
                if !field.repeated {
                    return Err(Error::InvalidMethodShape);
                }
                repeated_count += 1;
            } else if field.repeated {
                return Err(Error::InvalidMethodShape);
            }
            if index + 1 == segments.len() {
                return Ok((
                    ResolvedField {
                        field: field.clone(),
                        message: current.name.clone(),
                        file: current.file,
                    },
                    repeated_count,
                ));
            }
            if field.kind != 11 {
                return Err(Error::InvalidMethodShape);
            }
            let Some(type_name) = &field.type_name else {
                return Err(Error::InvalidMethodShape);
            };
            let Some(next) = self.message(type_name) else {
                return Err(Error::UnresolvedType);
            };
            current_name = next.name.clone();
            index += 1;
        }
        Err(Error::InvalidMethodShape)
    }

    fn reference_info(&self, file: usize, field: &Column) -> Result<Option<(String, bool)>, Error> {
        let Some(reference) = annotation(file, &field.options, 1055, &self.annotators.reference)?
        else {
            return Ok(None);
        };
        let direct = reference.string(1)?;
        let child = reference.string(2)?;
        if !direct.is_empty() && !child.is_empty() {
            return Err(Error::InvalidReference);
        }
        if !direct.is_empty() {
            return Ok(Some((direct, false)));
        }
        Ok(Some((child, true)))
    }

    fn reference(
        &self,
        file: usize,
        field: &Column,
        required: &String,
        parent: bool,
    ) -> Result<(), Error> {
        let Some(reference) = annotation(file, &field.options, 1055, &self.annotators.reference)?
        else {
            return Err(Error::InvalidReference);
        };
        let direct = reference.string(1)?;
        let child = reference.string(2)?;
        let matches = if parent {
            child == *required && direct.is_empty()
        } else {
            direct == *required && child.is_empty()
        };
        if matches {
            Ok(())
        } else {
            Err(Error::InvalidReference)
        }
    }
}

impl Message {
    fn string_field(&self, name: &String) -> Result<&Column, Error> {
        let Some(field) = self.named(name.as_bytes()) else {
            return Err(Error::InvalidMethodShape);
        };
        if field.kind == 9 && !field.repeated {
            Ok(field)
        } else {
            Err(Error::InvalidMethodShape)
        }
    }

    fn bool_field(&self, name: &String) -> Result<bool, Error> {
        let Some(field) = self.named(name.as_bytes()) else {
            return Ok(false);
        };
        if field.kind != 8 || field.repeated {
            return Err(Error::InvalidMethodShape);
        }
        Ok(true)
    }

    /// AIP-134: a mask of any other type would name fields nothing reads, and
    /// the write would escape their guards.
    fn check_update_mask(&self) -> Result<(), Error> {
        let Some(field) = self.named(b"update_mask") else {
            return Ok(());
        };
        let Some(name) = &field.type_name else {
            return Err(Error::InvalidMethodShape);
        };
        if field.kind != 11 || field.repeated || name.as_str() != "google.protobuf.FieldMask" {
            return Err(Error::InvalidMethodShape);
        }
        Ok(())
    }

    fn message_field(&self, message: &String) -> Result<&Column, Error> {
        let mut i = 0;
        while i < self.fields.len() {
            let field = &self.fields[i];
            let matches_msg = match &field.type_name {
                Some(name) => *name == *message,
                None => false,
            };
            if field.kind == 11 && !field.repeated && matches_msg {
                return Ok(&self.fields[i]);
            }
            i += 1;
        }
        Err(Error::InvalidMethodShape)
    }

    fn repeated_message_field(&self, name: &String) -> Result<String, Error> {
        let Some(field) = self.named(name.as_bytes()) else {
            return Err(Error::InvalidMethodShape);
        };
        if field.kind != 11 || !field.repeated {
            return Err(Error::InvalidMethodShape);
        }
        match &field.type_name {
            Some(name) => Ok(name.clone()),
            None => Err(Error::InvalidMethodShape),
        }
    }

    fn lists(&self, message: &String) -> bool {
        for field in self.fields.iter() {
            if field.repeated && field.kind == 11 {
                if let Some(name) = &field.type_name {
                    if name == message {
                        return true;
                    }
                }
            }
        }
        false
    }
}

fn standard_effect(operation: Standard) -> MethodEffect {
    match operation {
        Standard::Get | Standard::List | Standard::BatchGet => MethodEffect::ReadOnly,
        Standard::Delete | Standard::BatchDelete => MethodEffect::Destructive,
        Standard::Create | Standard::Update | Standard::BatchCreate | Standard::BatchUpdate => {
            MethodEffect::Mutating
        }
    }
}

fn standard_permission(resource: &Resource, operation: Standard) -> Permission {
    let (verb, class) = match operation {
        Standard::Get | Standard::BatchGet => ("get", AccessClass::Read),
        Standard::List => ("list", AccessClass::Read),
        Standard::Create | Standard::BatchCreate => ("create", AccessClass::Create),
        Standard::Update | Standard::BatchUpdate => ("update", AccessClass::Update),
        Standard::Delete | Standard::BatchDelete => ("delete", AccessClass::Delete),
    };
    let verb = String::from(verb);
    Permission {
        key: super::qualified(&resource.plural, &verb),
        resource_type: resource.resource_type.clone(),
        operation: verb,
        class,
        explicit_only: false,
    }
}

/// `-` may stand for IDs in a Get name, a List parent, or a batch's parent.
fn takes_wildcards(input: &Message, address: &Address) -> bool {
    if address.binding.per_item {
        return input.named(b"parent").is_some();
    }
    matches!(address.operation, Standard::Get | Standard::List) && !address.binding.target.is_root()
}

/// The wildcard variables that requirements declare for one request field.
fn declared_wildcards(requirements: &[Requirement], target: &Target) -> Vec<String> {
    let mut variables = Vec::new();
    for requirement in requirements {
        if !requirement.binding.per_item && requirement.binding.target.is_same(target) {
            push_unique_texts(&mut variables, &requirement.binding.wildcard_variables);
        }
    }
    variables
}

fn push_unique_texts(out: &mut Vec<String>, values: &[String]) {
    for value in values {
        push_unique_text(out, value);
    }
}

fn repeated_messages(input: &Message) -> Vec<String> {
    let mut fields = Vec::new();
    for field in input.fields.iter() {
        if field.repeated && field.kind == 11 {
            fields.push(field.name.clone());
        }
    }
    fields
}

/// The repeated fields a method's targets and writes expand.
fn item_containers(method: &Method) -> Vec<String> {
    let mut containers = Vec::new();
    for requirement in method.requirements.iter() {
        if requirement.binding.per_item {
            push_unique_text(&mut containers, &requirement.binding.container());
        }
    }
    if let Some(address) = &method.address
        && address.binding.per_item
    {
        push_unique_text(&mut containers, &address.binding.container());
    }
    containers
}

fn items_have_type(requirements: &[Requirement], name: &String) -> bool {
    for requirement in requirements {
        if requirement.binding.per_item && requirement.permission.resource_type != *name {
            return false;
        }
    }
    true
}

/// Fields declared by both a batch and its child request. The parent has its
/// own inheritance rule (§4.2).
fn shared_fields(input: &Message, child: &Message, items: &String) -> Vec<String> {
    let mut shared = Vec::new();
    for field in input.fields.iter() {
        if !str::eq(&field.name, "parent")
            && field.name != *items
            && child.named(field.name.as_bytes()).is_some()
        {
            shared.push(field.name.clone());
        }
    }
    shared
}

/// The field of an item that a path such as `requests[].widget.name` enters.
fn item_first_field(path: &String) -> Option<String> {
    let Some(segments) = split_field_path(path) else {
        return None;
    };
    let mut i = 0;
    while i + 1 < segments.len() {
        if segments[i].repeated {
            return Some(segments[i + 1].name.clone());
        }
        i += 1;
    }
    None
}

fn same_type(left: &Option<String>, right: &Option<String>) -> bool {
    match (left, right) {
        (Some(a), Some(b)) => *a == *b,
        (None, None) => true,
        _ => false,
    }
}

/// Whether two resource references name one type in the same role.
fn same_reference(left: &Option<(String, bool)>, right: &Option<(String, bool)>) -> bool {
    match (left, right) {
        (Some((a, a_child)), Some((b, b_child))) => *a == *b && *a_child == *b_child,
        (None, None) => true,
        _ => false,
    }
}

/// Where a BatchCreate item chooses its ID. AIP-133 names the field after the
/// resource: `widget_id`.
fn chosen_id_field(method: &Method, child: &Message, available: &[Resource]) -> Option<String> {
    if !method.is_standard(Standard::BatchCreate) {
        return None;
    }
    let Some(address) = &method.address else {
        return None;
    };
    let Some(resource) = find_resource(available, &address.resource_type) else {
        return None;
    };
    let name = id_field_name(&resource.noun);
    match child.named(name.as_bytes()) {
        Some(field) if field.kind == 9 && !field.repeated => Some(name),
        _ => None,
    }
}

/// `item_filter` names a READ operation on what the first requirement's
/// parent collection holds (§4.2). The service's own type has no items.
fn read_item_filter(
    filter: String,
    first: &Requirement,
    available: &[Resource],
    api_service: &Option<String>,
) -> Result<Permission, Error> {
    if !lower_camel(&filter) || !target_is_parent_or_root(&first.binding.target) {
        return Err(Error::InvalidMethodShape);
    }
    if find_resource(available, &first.permission.resource_type).is_none() {
        return Err(Error::InvalidReference);
    }
    let plural = plural_for_requirement(available, &first.permission.resource_type, api_service)?;
    Ok(Permission {
        key: super::qualified(&plural, &filter),
        resource_type: first.permission.resource_type.clone(),
        operation: filter,
        class: AccessClass::Read,
        explicit_only: false,
    })
}

fn rpc_message(package: &str, rpc: &str, suffix: &str) -> String {
    let mut name = super::qualified(package, rpc);
    name.push_str(suffix);
    name
}

// Rule 3 capitalizes only the initial ASCII letter of a lower-camel
// plural. Compare the spelling in place instead of allocating all nine
// possible method names for every resource.
fn spells(name: &str, verb: &str, noun: &str) -> bool {
    if name.len() != verb.len() + noun.len() || noun.is_empty() {
        return false;
    }
    let (start, suffix) = name.as_bytes().split_at(verb.len());
    if !crate::name::equal(start, verb.as_bytes()) {
        return false;
    }
    let mut i = 0;
    for &byte in noun.as_bytes() {
        let expected = if i == 0 && matches!(byte, b'a'..=b'z') {
            byte - 32
        } else {
            byte
        };
        if suffix[i] != expected {
            return false;
        }
        i += 1;
    }
    true
}

/// The standard operation an RPC of this name performs on a resource (§4.2).
fn named_operation(name: &str, resource: &Resource) -> Option<Standard> {
    if spells(name, "Get", &resource.noun) {
        return Some(Standard::Get);
    }
    if spells(name, "List", &resource.plural) {
        return Some(Standard::List);
    }
    if spells(name, "Create", &resource.noun) {
        return Some(Standard::Create);
    }
    if spells(name, "Update", &resource.noun) {
        return Some(Standard::Update);
    }
    if spells(name, "Delete", &resource.noun) {
        return Some(Standard::Delete);
    }
    if spells(name, "BatchGet", &resource.plural) {
        return Some(Standard::BatchGet);
    }
    if spells(name, "BatchCreate", &resource.plural) {
        return Some(Standard::BatchCreate);
    }
    if spells(name, "BatchUpdate", &resource.plural) {
        return Some(Standard::BatchUpdate);
    }
    if spells(name, "BatchDelete", &resource.plural) {
        return Some(Standard::BatchDelete);
    }
    None
}

/// Whether an RPC of this name creates or updates a resource (§4.5).
fn names_writer(name: &str, resource: &Resource) -> bool {
    match named_operation(name, resource) {
        Some(operation) => operation.writes_fields(),
        None => false,
    }
}

fn names_standard(name: &str, resources: &[Resource]) -> bool {
    for resource in resources {
        if named_operation(name, resource).is_some() {
            return true;
        }
    }
    false
}

fn batch_names_or_requests(
    schema: &Schema,
    input: &Message,
    resource: &Resource,
) -> Result<String, Error> {
    let names = input.named(b"names").is_some();
    let requests = input.named(b"requests").is_some();
    if names && requests || !names && !requests {
        return Err(Error::InvalidMethodShape);
    }
    if names {
        let Some(field) = input.named(b"names") else {
            return Err(Error::InvalidMethodShape);
        };
        if field.kind != 9 || !field.repeated {
            return Err(Error::InvalidMethodShape);
        }
        schema.reference(input.file, field, &resource.resource_type, false)?;
        return Ok(String::from("names"));
    }
    let child = input.repeated_message_field(&String::from("requests"))?;
    let Some(message) = schema.message(&child) else {
        return Err(Error::UnresolvedType);
    };
    let field = message.string_field(&String::from("name"))?;
    schema.reference(message.file, field, &resource.resource_type, false)?;
    Ok(String::from("requests"))
}

fn item_path(items: &str) -> String {
    let mut path = String::from(items);
    path.push_str("[]");
    path
}

fn item_request_path(items: &str, nested: &str) -> String {
    let mut path = item_path(items);
    path.push_str(".");
    path.push_str(nested);
    path
}

pub(crate) fn id_field_name(noun: &String) -> String {
    let mut bytes = Vec::new();
    for &byte in noun.as_bytes() {
        if byte >= b'A' && byte <= b'Z' {
            if !bytes.is_empty() {
                bytes.push(b'_');
            }
            bytes.push(byte + 32);
        } else {
            bytes.push(byte);
        }
    }
    bytes.extend_from_slice(b"_id");
    match String::from_utf8(bytes) {
        Ok(value) => value,
        Err(_) => String::new(),
    }
}

fn validate_wildcards(resource: &Resource, variables: &[String]) -> Result<(), Error> {
    for variable in variables {
        if !resource.allows_wildcard(variable) {
            return Err(Error::InvalidWildcard);
        }
    }
    Ok(())
}

fn is_resource_message(resources: &[Resource], name: &String) -> bool {
    for resource in resources {
        if resource.message == *name {
            return true;
        }
    }
    false
}

fn find_resource<'a>(resources: &'a [Resource], name: &String) -> Option<&'a Resource> {
    for resource in resources {
        if resource.resource_type == *name {
            return Some(resource);
        }
    }
    None
}

fn resource_for_message<'a>(resources: &'a [Resource], message: &String) -> Option<&'a Resource> {
    for resource in resources {
        if resource.message == *message {
            return Some(resource);
        }
    }
    None
}

fn plural_for(resources: &[Resource], name: &String) -> Result<String, Error> {
    let Some(resource) = find_resource(resources, name) else {
        return Err(Error::InvalidReference);
    };
    if resource.plural.is_empty() {
        return Err(Error::ConflictingPlural);
    }
    Ok(resource.plural.clone())
}

fn plural_patterns(resources: &[Resource], name: &String) -> Result<Vec<Pattern>, Error> {
    let Some(resource) = find_resource(resources, name) else {
        return Err(Error::InvalidReference);
    };
    Ok(resource.patterns.clone())
}

fn root_only_patterns(_resources: &[Resource], _name: &String) -> Result<Vec<Pattern>, Error> {
    let mut patterns = Vec::new();
    patterns.push(Pattern { atoms: Vec::new() });
    Ok(patterns)
}

fn service_root_type(
    api_service: &Option<String>,
    resources: &[Resource],
    stated_type: &String,
) -> Result<String, Error> {
    if stated_type.is_empty() {
        let Some(api) = api_service else {
            return Err(Error::InvalidServiceName);
        };
        return Ok(super::service_member(api, "service"));
    }
    if let Some(api) = api_service {
        let reserved = super::service_member(api, "service");
        if reserved == *stated_type {
            return Ok(reserved);
        }
    }
    required_plural_type(resources, stated_type)
}

fn plural_for_requirement(
    resources: &[Resource],
    name: &String,
    api_service: &Option<String>,
) -> Result<String, Error> {
    if let Some(api) = api_service {
        let reserved = super::service_member(api, "service");
        if reserved == *name {
            return Ok(String::from("service"));
        }
    }
    plural_for(resources, name)
}

fn required_plural_type(resources: &[Resource], name: &String) -> Result<String, Error> {
    let Some(resource) = find_resource(resources, name) else {
        return Err(Error::InvalidReference);
    };
    if resource.plural.is_empty() || !lower_camel(&resource.plural) {
        return Err(Error::ConflictingPlural);
    }
    Ok(resource.resource_type.clone())
}

struct FieldPathSegment {
    name: String,
    repeated: bool,
}

struct ResolvedField {
    field: Column,
    /// The message that declares the field.
    message: String,
    file: usize,
}

/// The field a requirement targets when it names none (§4.2): `name`, then
/// `parent`, then the name of the first resource the request carries.
fn default_target(input: &Message, resources: &[Resource]) -> Option<String> {
    if input.named(b"name").is_some() {
        return Some(String::from("name"));
    }
    if input.named(b"parent").is_some() {
        return Some(String::from("parent"));
    }
    for field in input.fields.iter() {
        if field.kind == 11
            && !field.repeated
            && let Some(name) = &field.type_name
            && let Some(resource) = resource_for_message(resources, name)
        {
            return Some(super::qualified(&field.name, &resource.name_field));
        }
    }
    None
}

/// A resource message's own name field supplies its type (§4.2).
fn own_name_type(resources: &[Resource], resolved: &ResolvedField) -> Option<(String, bool)> {
    let Some(resource) = resource_for_message(resources, &resolved.message) else {
        return None;
    };
    if resource.name_field != resolved.field.name {
        return None;
    }
    Some((resource.resource_type.clone(), false))
}

fn find_dot(bytes: &[u8], start: usize) -> usize {
    let mut i = start;
    while i < bytes.len() {
        if bytes[i] == b'.' {
            return i;
        }
        i += 1;
    }
    bytes.len()
}

fn parse_path_part(part: &[u8]) -> Option<FieldPathSegment> {
    let mut name_len = part.len();
    let mut repeated = false;
    if name_len >= 2 && part[name_len - 2] == b'[' && part[name_len - 1] == b']' {
        repeated = true;
        name_len -= 2;
    }
    let (name_bytes, _) = part.split_at(name_len);
    let Ok(name) = core::str::from_utf8(name_bytes) else {
        return None;
    };
    if !identifier(name, false) {
        return None;
    }
    Some(FieldPathSegment {
        name: String::from(name),
        repeated,
    })
}

fn split_field_path(path: &String) -> Option<Vec<FieldPathSegment>> {
    let bytes = path.as_bytes();
    if bytes.is_empty() || bytes.len() > 4096 {
        return None;
    }
    let mut segments = Vec::new();
    let mut start = 0;
    let mut done = false;
    while !done {
        let end = find_dot(bytes, start);
        if end == start {
            return None;
        }
        let (_, tail) = bytes.split_at(start);
        let (part, _) = tail.split_at(end - start);
        let Some(segment) = parse_path_part(part) else {
            return None;
        };
        segments.push(segment);
        if segments.len() > 32 {
            return None;
        }
        if end == bytes.len() {
            done = true;
        } else {
            start = end + 1;
        }
    }
    Some(segments)
}

fn all_conditional(requirements: &[Requirement]) -> bool {
    if requirements.is_empty() {
        return false;
    }
    for requirement in requirements.iter() {
        if requirement.condition.is_none() {
            return false;
        }
    }
    true
}

/// Whether a requirement binds each item of a repeated field. Such a method
/// is a batch over named resources, not a collection fetch.
fn names_items(requirements: &[Requirement]) -> bool {
    for requirement in requirements.iter() {
        if requirement.binding.per_item {
            return true;
        }
    }
    false
}

fn imported_method_side_effect_free(rpc: &Rpc, entry: &ImportedEntry) -> bool {
    if rpc.options.number(34) == 1 {
        return true;
    }
    entry.no_side_effects
}

fn handler_effect(read_only: bool) -> MethodEffect {
    if read_only {
        return MethodEffect::ReadOnly;
    }
    MethodEffect::Unknown
}

fn target_is_parent_or_root(target: &Target) -> bool {
    match target {
        Target::Root | Target::Parent(_) | Target::ParentOf(_) => true,
        Target::Resource(_) => false,
    }
}

fn update_writer_operation(message: &Message) -> Write {
    if message.named(b"update_mask").is_some() {
        return Write::Update;
    }
    Write::Replace
}

fn partial_success_value(value: u64) -> Result<PartialSuccess, Error> {
    match value {
        0 => Ok(PartialSuccess::Never),
        1 => Ok(PartialSuccess::Never),
        2 => Ok(PartialSuccess::Always),
        3 => Ok(PartialSuccess::RequestSelected),
        _ => Err(Error::InvalidMethodShape),
    }
}

fn derive_effect(
    requirements: &[Requirement],
    writer: &Option<Writer>,
    no_side_effects: bool,
) -> MethodEffect {
    let mut all_read = true;
    let mut any_delete = false;
    let mut unreadable = false;
    for requirement in requirements.iter() {
        if requirement.permission.class != AccessClass::Read {
            all_read = false;
        }
        if requirement.permission.class == AccessClass::Delete {
            any_delete = true;
        }
        if matches!(
            requirement.permission.class,
            AccessClass::Create | AccessClass::Update | AccessClass::Delete | AccessClass::Execute
        ) {
            unreadable = true;
        }
    }
    if let Some(writer) = writer {
        for guard in writer.shape.guards().iter() {
            if guard.class != AccessClass::Read {
                all_read = false;
            }
            if guard.class == AccessClass::Delete {
                any_delete = true;
            }
            if matches!(
                guard.class,
                AccessClass::Create
                    | AccessClass::Update
                    | AccessClass::Delete
                    | AccessClass::Execute
            ) {
                unreadable = true;
            }
        }
    }
    if all_read || no_side_effects && !unreadable {
        MethodEffect::ReadOnly
    } else if any_delete {
        MethodEffect::Destructive
    } else {
        MethodEffect::Mutating
    }
}

impl Catalog {
    /// Whether the string field at this path of a method's request has a value
    /// in every message, since a caller cannot leave it unset. Nothing if there
    /// is no such field.
    pub(crate) fn text_always_set(&self, method: &Method, path: &String) -> Option<bool> {
        let Some(input) = self.schema.message(&method.input) else {
            return None;
        };
        let Ok((resolved, _)) = self.schema.resolve_field_path(input, path) else {
            return None;
        };
        if resolved.field.kind != 9 {
            return None;
        }
        Some(!resolved.field.explicit && !resolved.field.repeated)
    }
}

fn is_parent_reference(schema: &Schema, input: &Message, path: &String) -> Result<bool, Error> {
    let (resolved, _) = schema.resolve_field_path(input, path)?;
    match schema.reference_info(resolved.file, &resolved.field)? {
        Some((_, true)) => Ok(true),
        _ => Ok(false),
    }
}

impl Method {
    fn residual(path: String, rpc: &Rpc, disposition: Disposition, effect: MethodEffect) -> Self {
        Self {
            rpc: path,
            input: rpc.input.clone(),
            disposition,
            effect,
            requirements: Vec::new(),
            address: None,
            batch: None,
            item_filter: None,
            server_streaming: rpc.server_streaming,
            writer: None,
        }
    }
}

fn service_prefix(resources: &[Resource]) -> Option<String> {
    let mut prefix = None;
    for resource in resources {
        if let Some(prior) = &prefix {
            if *prior != resource.service {
                return None;
            }
        }
        prefix = Some(resource.service.clone());
    }
    prefix
}

fn api_name(resources: &[Resource], explicit: String) -> Result<Option<String>, Error> {
    let prefix = service_prefix(resources);
    if explicit.is_empty() {
        if prefix.is_none() && !resources.is_empty() {
            return Err(Error::InvalidServiceName);
        }
        return Ok(prefix);
    }
    if !service_name(&explicit) {
        return Err(Error::InvalidServiceName);
    }
    if let Some(name) = prefix {
        if explicit != name {
            return Err(Error::InvalidServiceName);
        }
    }
    Ok(Some(explicit))
}

fn pure_handler(methods: &[Method]) -> bool {
    if methods.is_empty() {
        return false;
    }
    let mut has_handler = false;
    for method in methods {
        match &method.disposition {
            Disposition::HandlerPolicy(_) => has_handler = true,
            Disposition::Unimplemented => {}
            _ => return false,
        }
    }
    has_handler
}

fn add_key_value(
    keys: &mut Vec<Key>,
    permission: &Permission,
    patterns: &[Pattern],
) -> Result<(), Error> {
    let mut i = 0;
    while i < keys.len() {
        if keys[i].permission.key == permission.key {
            if keys[i].permission.resource_type != permission.resource_type
                || keys[i].permission.class != permission.class
                || keys[i].permission.explicit_only != permission.explicit_only
            {
                return Err(Error::ConflictingPermission);
            }
            merge_patterns(&mut keys[i].patterns, patterns)?;
            return Ok(());
        }
        i += 1;
    }
    keys.push(Key {
        permission: permission.clone(),
        patterns: patterns.to_vec(),
    });
    Ok(())
}

fn add_key(keys: &mut Vec<Key>, requirement: &Requirement) -> Result<(), Error> {
    let patterns = requirement.binding.target_patterns();
    add_key_value(keys, &requirement.permission, &patterns)
}

fn class_mutates(class: &AccessClass) -> bool {
    matches!(
        class,
        AccessClass::Create | AccessClass::Update | AccessClass::Delete | AccessClass::Execute
    )
}

fn requirements_mutate(requirements: &[Requirement]) -> bool {
    let mut i = 0;
    while i < requirements.len() {
        if class_mutates(&requirements[i].permission.class) {
            return true;
        }
        i += 1;
    }
    false
}

fn writer_guards_mutate(writer: &Option<Writer>) -> bool {
    let Some(writer) = writer else {
        return false;
    };
    for guard in writer.shape.guards().iter() {
        if class_mutates(&guard.class) {
            return true;
        }
    }
    false
}

fn has_mutating_requirement(requirements: &[Requirement], writer: &Option<Writer>) -> bool {
    requirements_mutate(requirements) || writer_guards_mutate(writer)
}

fn merge_one_pattern(existing: &mut Vec<Pattern>, pattern: &Pattern) -> Result<(), Error> {
    for prior in existing.iter() {
        if prior.overlaps(pattern) {
            if prior.atoms.len() != pattern.atoms.len() {
                return Err(Error::ConflictingPatterns);
            }
            return Ok(());
        }
    }
    existing.push(pattern.clone());
    Ok(())
}

fn merge_patterns(existing: &mut Vec<Pattern>, proposed: &[Pattern]) -> Result<(), Error> {
    for pattern in proposed.iter() {
        merge_one_pattern(existing, pattern)?;
    }
    Ok(())
}

fn collect_method_keys(keys: &mut Vec<Key>, requirements: &[Requirement]) -> Result<(), Error> {
    for requirement in requirements.iter() {
        add_key(keys, requirement)?;
    }
    Ok(())
}

fn collect_writer_keys(keys: &mut Vec<Key>, method: &Method) -> Result<(), Error> {
    let Some(writer) = &method.writer else {
        return Ok(());
    };
    let upsert =
        writer.upsert_declared && matches!(writer.operation, Write::Update | Write::Replace);
    let parents = parents(&writer.binding.patterns);
    for guard in writer.shape.guards().iter() {
        add_key_value(keys, guard, &writer.binding.patterns)?;
        if upsert {
            add_key_value(keys, guard, &parents)?;
        }
    }
    Ok(())
}

fn collect_keys(methods: &[Method]) -> Result<Vec<Key>, Error> {
    let mut keys = Vec::new();
    for method in methods {
        collect_method_keys(&mut keys, &method.requirements)?;
        collect_writer_keys(&mut keys, method)?;
    }
    Ok(keys)
}

/// An item without a `parent` field takes the batch's, and one of a top-level
/// resource the service root. A field binds the value it holds.
fn batch_create_target(parents: &[Pattern], declared: bool, items: &String) -> Target {
    if !declared && super::only_root(parents) {
        Target::Root
    } else {
        Target::Parent(item_request_path(items, "parent"))
    }
}

fn declares_bool_field(input: &Message, name: &String) -> bool {
    match input.named(name.as_bytes()) {
        Some(field) => field.kind == 8 && !field.repeated,
        None => false,
    }
}

fn read_access_class(class_number: u64) -> Result<AccessClass, Error> {
    match class_number {
        1 => Ok(AccessClass::Read),
        2 => Ok(AccessClass::Create),
        3 => Ok(AccessClass::Update),
        4 => Ok(AccessClass::Delete),
        5 => Ok(AccessClass::Admin),
        6 => Ok(AccessClass::Execute),
        _ => Err(Error::InvalidMethodShape),
    }
}

fn read_requirement_condition(
    schema: &Schema,
    input: &Message,
    option: &Record,
) -> Result<Option<String>, Error> {
    let value = option.string(6)?;
    if value.is_empty() {
        return Ok(None);
    }
    let (resolved, repeated) = schema.resolve_field_path(input, &value)?;
    if repeated > 1 || resolved.field.kind != 8 || resolved.field.repeated {
        return Err(Error::InvalidMethodShape);
    }
    Ok(Some(value))
}

fn validate_requirement_wildcards(
    resources: &[Resource],
    resource_type: &String,
    path: &String,
    parent_target: bool,
    class: AccessClass,
    per_item: bool,
    wildcard_variables: &[String],
) -> Result<(), Error> {
    if wildcard_variables.is_empty() {
        return Ok(());
    }
    if !matches!(class, AccessClass::Read) {
        return Err(Error::InvalidWildcard);
    }
    if path.is_empty() || parent_target || per_item {
        return Err(Error::InvalidWildcard);
    }
    let Some(resource) = find_resource(resources, resource_type) else {
        return Err(Error::InvalidResource);
    };
    validate_wildcards(resource, wildcard_variables)
}

type Member = (usize, ServiceOptions, String, Vec<Resource>);

fn push_sibling_member(
    schema: &Schema,
    index: usize,
    selected_package: &String,
    selected_resources: &[Resource],
    target: &String,
    members: &mut Vec<Member>,
) -> Result<(), Error> {
    let other = &schema.services[index];
    let package = schema.files[other.file].package.clone();
    let options = schema.service_options(other)?;
    // An import can supply types or an explicitly implemented RPC without
    // making the rest of its service part of this API.
    if !other.options.has_bytes(schema.tags.service) {
        return Ok(());
    }
    if package == *selected_package {
        let candidate = api_name(selected_resources, options.api.clone())?;
        if option_text_matches(&candidate, target) {
            members.push((index, options, package, Vec::new()));
        }
    } else if !options.api.is_empty() {
        if options.api == *target {
            let resources = schema.local_resources(&package)?;
            let candidate = api_name(&resources, options.api.clone())?;
            if option_text_matches(&candidate, target) {
                members.push((index, options, package, resources));
            }
        }
    } else {
        let resources = schema.local_resources(&package)?;
        if !resources.is_empty() {
            let candidate = api_name(&resources, String::new())?;
            if option_text_matches(&candidate, target) {
                members.push((index, options, package, resources));
            }
        }
    }
    Ok(())
}

fn collect_members(
    schema: &Schema,
    selected: usize,
    selected_options: &ServiceOptions,
    selected_package: &String,
    selected_resources: &[Resource],
    logical: &Option<String>,
) -> Result<Vec<Member>, Error> {
    let mut members: Vec<Member> = Vec::new();
    members.push((
        selected,
        selected_options.clone(),
        selected_package.clone(),
        selected_resources.to_vec(),
    ));
    if let Some(target) = logical {
        let mut index = 0;
        while index < schema.services.len() {
            if index != selected {
                push_sibling_member(
                    schema,
                    index,
                    selected_package,
                    selected_resources,
                    target,
                    &mut members,
                )?;
            }
            index += 1;
        }
    }
    Ok(members)
}

fn add_member_resources(member: &Member, resources: &mut Vec<Resource>) -> Result<(), Error> {
    let mut j = 0;
    while j < member.3.len() {
        let resource = &member.3[j];
        if resources.len() == MAX_RESOURCES {
            return Err(Error::TooManyResources);
        }
        resource.check_distinct(resources)?;
        resources.push(resource.clone());
        j += 1;
    }
    Ok(())
}

fn combine_resources(members: &[Member]) -> Result<Vec<Resource>, Error> {
    let mut resources: Vec<Resource> = Vec::new();
    let mut packages: Vec<String> = Vec::new();
    let mut member_index = 0;
    while member_index < members.len() {
        let package = &members[member_index].2;
        if push_unique_text(&mut packages, package) {
            add_member_resources(&members[member_index], &mut resources)?;
        }
        member_index += 1;
    }
    Ok(resources)
}

/// A standard method binds only to a resource its service's own protobuf
/// package defines (§4.2, ServiceAuthz). A sibling package's Widget is not
/// this service's resource, even when both packages serve one API.
fn add_service_methods(
    schema: &Schema,
    svc: &Service,
    required: bool,
    available: &[Resource],
    api_service: &Option<String>,
    methods: &mut Vec<Method>,
    advisory: bool,
) -> Result<(), Error> {
    let own = schema.local_resources(&schema.files[svc.file].package)?;
    let mut r = 0;
    while r < svc.methods.len() {
        let rpc = &svc.methods[r];
        let method = schema.method(svc, rpc, required, &own, available, api_service);
        match method {
            Ok(method) => methods.push(method),
            Err(_) if advisory => methods.push(Method::residual(
                super::service_member(&svc.name, &rpc.name),
                rpc,
                Disposition::Undeclared,
                MethodEffect::Unknown,
            )),
            Err(error) => return Err(error),
        }
        r += 1;
    }
    Ok(())
}

fn find_entry(entries: &[ImportedEntry], entry: &ImportedEntry) -> Option<usize> {
    let mut i = 0;
    while i < entries.len() {
        if entries[i].method == entry.method {
            return Some(i);
        }
        i += 1;
    }
    None
}

fn merge_service_import(
    imported: &mut Vec<ImportedEntry>,
    entry: &ImportedEntry,
) -> Result<(), Error> {
    match find_entry(imported, entry) {
        Some(prior) => {
            if !same_imported_entry(&imported[prior], entry)? {
                return Err(Error::DuplicateOption);
            }
        }
        None => imported.push(entry.clone()),
    }
    Ok(())
}

fn add_service_imports(
    entries: &[ImportedEntry],
    imported: &mut Vec<ImportedEntry>,
) -> Result<(), Error> {
    let mut e = 0;
    while e < entries.len() {
        merge_service_import(imported, &entries[e])?;
        e += 1;
    }
    Ok(())
}

fn collect_local_methods(
    schema: &Schema,
    members: &[Member],
    available: &[Resource],
    api_service: &Option<String>,
    methods: &mut Vec<Method>,
    imported_entries: &mut Vec<ImportedEntry>,
    advisory: bool,
) -> Result<bool, Error> {
    let mut required_any = false;
    let mut m = 0;
    while m < members.len() {
        let member = &members[m];
        let svc = &schema.services[member.0];
        if member.1.required {
            required_any = true;
        }
        add_service_methods(
            schema,
            svc,
            member.1.required,
            available,
            api_service,
            methods,
            advisory,
        )?;
        add_service_imports(&member.1.imported, imported_entries)?;
        m += 1;
    }
    Ok(required_any)
}

/// Each RPC is declared once. Its own service does that with a method option,
/// so `imported_methods` cannot name an RPC of the same API (§4.2).
fn declare_once(names: &mut Table, method: &Method) -> Result<(), Error> {
    add_name(names, &method.rpc, Error::DuplicateOption)
}

fn check_declared_once(methods: &[Method]) -> Result<(), Error> {
    let mut names = Table::new();
    for method in methods.iter() {
        declare_once(&mut names, method)?;
    }
    Ok(())
}

fn add_implemented_entries(
    imported: &[ImportedEntry],
    implemented: &mut Vec<String>,
) -> Result<(), Error> {
    let mut i = 0;
    while i < imported.len() {
        let (imported_service, _) = split_imported_method(&imported[i].method)?;
        push_unique_text(implemented, &imported_service);
        i += 1;
    }
    Ok(())
}

fn service_returns_operation(svc: &Service) -> bool {
    let mut r = 0;
    while r < svc.methods.len() {
        if matches!(
            svc.methods[r].output.as_str(),
            "google.longrunning.Operation"
        ) {
            return true;
        }
        r += 1;
    }
    false
}

fn add_longrunning_implemented(schema: &Schema, members: &[Member], implemented: &mut Vec<String>) {
    let longrunning = String::from("google.longrunning.Operations");
    // An Operation return type establishes implementation even if the set
    // omitted the service descriptor. Completeness must then fail (§4.2).
    let mut mi = 0;
    while mi < members.len() {
        let svc = &schema.services[members[mi].0];
        if service_returns_operation(svc) {
            push_unique_text(implemented, &longrunning);
        }
        mi += 1;
    }
}

fn entry_listed(entries: &[ImportedEntry], full: &String) -> bool {
    let mut k = 0;
    while k < entries.len() {
        if entries[k].method == *full {
            return true;
        }
        k += 1;
    }
    false
}

fn check_imported_service(
    schema: &Schema,
    service_name: &String,
    imported_entries: &[ImportedEntry],
) -> Result<(), Error> {
    let Some(imported_service) = schema.service(service_name) else {
        return Err(Error::InvalidReference);
    };
    let mut r = 0;
    while r < imported_service.methods.len() {
        let full = super::service_member(service_name, &imported_service.methods[r].name);
        if !entry_listed(imported_entries, &full) {
            return Err(Error::MissingDeclaration);
        }
        r += 1;
    }
    Ok(())
}

fn check_imported_completeness(
    schema: &Schema,
    implemented: &[String],
    imported_entries: &[ImportedEntry],
) -> Result<(), Error> {
    let mut s = 0;
    while s < implemented.len() {
        check_imported_service(schema, &implemented[s], imported_entries)?;
        s += 1;
    }
    Ok(())
}

fn resolve_imports(
    schema: &Schema,
    imported_entries: &[ImportedEntry],
    roster: &[Resource],
    available: &[Resource],
    api_service: &Option<String>,
    methods: &mut Vec<Method>,
    advisory: bool,
) -> Result<(), Error> {
    let mut entry_index = 0;
    while entry_index < imported_entries.len() {
        methods.push(schema.resolve_imported_method(
            &imported_entries[entry_index],
            roster,
            available,
            api_service,
            advisory,
        )?);
        entry_index += 1;
    }
    Ok(())
}

/// Whether the filter is a declared READ of the items themselves. One that is
/// checked only on their parents decides nothing about an item (§4.2).
fn filter_declared(keys: &[Key], resources: &[Resource], filter: &Permission) -> bool {
    let Some(resource) = find_resource(resources, &filter.resource_type) else {
        return false;
    };
    let mut k = 0;
    while k < keys.len() {
        if keys[k].permission.resource_type == filter.resource_type
            && keys[k].permission.operation == filter.operation
            && keys[k].permission.class == AccessClass::Read
        {
            return binds_all(&keys[k].patterns, &resource.patterns);
        }
        k += 1;
    }
    false
}

fn binds_all(bound: &[Pattern], names: &[Pattern]) -> bool {
    for name in names {
        if !crate::domain::overlaps_any(bound, name) {
            return false;
        }
    }
    true
}

/// Keep the validated closure: policy selectors, anchors and client checks
/// must recognize the very same imported types that supplied the keys.
fn referenced_resources(
    local: &[Resource],
    available: &Available,
    methods: &[Method],
    api_service: &Option<String>,
) -> Result<Vec<Resource>, Error> {
    let mut referenced_types: Vec<String> = Vec::new();
    let mut m = 0;
    while m < methods.len() {
        let method = &methods[m];
        let mut r = 0;
        while r < method.requirements.len() {
            push_unique_text(
                &mut referenced_types,
                &method.requirements[r].permission.resource_type,
            );
            r += 1;
        }
        if let Some(filter) = &method.item_filter {
            push_unique_text(&mut referenced_types, &filter.resource_type);
        }
        if let Some(address) = &method.address {
            push_unique_text(&mut referenced_types, &address.resource_type);
        }
        m += 1;
    }
    let reserved = match api_service {
        Some(api) => Some(super::service_member(api, "service")),
        None => None,
    };
    let mut known: Vec<Resource> = Vec::new();
    let mut i = 0;
    while i < local.len() {
        known.push(local[i].clone());
        i += 1;
    }
    i = 0;
    while i < referenced_types.len() {
        let name = &referenced_types[i];
        if let Some(reserved) = &reserved {
            if *name == *reserved {
                i += 1;
                continue;
            }
        }
        let Some(resource) = find_resource(&available.resources, name) else {
            return Err(Error::InvalidReference);
        };
        if available.disputed.contains(name) {
            return Err(Error::ConflictingResource);
        }
        let mut already = false;
        let mut j = 0;
        while j < known.len() {
            if known[j].resource_type == resource.resource_type {
                already = true;
                break;
            }
            j += 1;
        }
        if !already {
            // `read_optional` checked the spelling of nonempty plurals.
            if resource.plural.is_empty() {
                return Err(Error::ConflictingPlural);
            }
            if known.len() == MAX_RESOURCES {
                return Err(Error::TooManyResources);
            }
            resource.check_distinct(&known)?;
            known.push(resource.clone());
        }
        i += 1;
    }
    Ok(known)
}

fn validate_item_filters(
    methods: &[Method],
    keys: &[Key],
    resources: &[Resource],
) -> Result<(), Error> {
    let mut filter_index = 0;
    while filter_index < methods.len() {
        if let Some(filter) = &methods[filter_index].item_filter {
            if !filter_declared(keys, resources, filter) {
                return Err(Error::InvalidReference);
            }
        }
        filter_index += 1;
    }
    Ok(())
}

impl Catalog {
    /// Interpret a binary `FileDescriptorSet` with imports. `service` is the
    /// protobuf service's full name, e.g. `widgets.v1.WidgetService`. It is
    /// distinct from the logical service name derived from the descriptors.
    pub fn interpret(descriptors: &[u8], service: &str) -> Result<Self, Error> {
        Self::interpret_with(descriptors, service, super::AuthzExtensions::REFERENCE)
    }

    /// Configure the authorization extensions once. A matching wire
    /// tag is insufficient: the payload declarations must implement v1.
    pub fn interpret_with(
        descriptors: &[u8],
        service: &str,
        extensions: super::AuthzExtensions,
    ) -> Result<Self, Error> {
        Self::read(descriptors, service, extensions, false, false)
    }

    pub(crate) fn read(
        descriptors: &[u8],
        service: &str,
        extensions: super::AuthzExtensions,
        advisory: bool,
        core_client: bool,
    ) -> Result<Self, Error> {
        let mut schema = Schema::decode(descriptors, extensions)?;
        let selected_name = String::from(service);
        let Some(selected) = schema.service_index(&selected_name) else {
            return Err(Error::MissingService);
        };
        schema.core_client = core_client;
        schema.configure()?;
        let selected_package = schema.files[schema.services[selected].file].package.clone();
        let selected_options = schema.service_options(&schema.services[selected])?;
        let selected_resources = schema.local_resources(&selected_package)?;
        let logical = api_name(&selected_resources, selected_options.api.clone())?;
        let members = collect_members(
            &schema,
            selected,
            &selected_options,
            &selected_package,
            &selected_resources,
            &logical,
        )?;
        let resources = combine_resources(&members)?;
        let available = schema.available_resources(&resources)?;
        field_guards::validate(&schema, &available.resources)?;
        let mut methods: Vec<Method> = Vec::new();
        let mut imported_entries: Vec<ImportedEntry> = Vec::new();
        let required_any = collect_local_methods(
            &schema,
            &members,
            &available.resources,
            &logical,
            &mut methods,
            &mut imported_entries,
            advisory,
        )?;
        let mut implemented: Vec<String> = Vec::new();
        add_implemented_entries(&imported_entries, &mut implemented)?;
        add_longrunning_implemented(&schema, &members, &mut implemented);
        if required_any {
            check_imported_completeness(&schema, &implemented, &imported_entries)?;
        }
        resolve_imports(
            &schema,
            &imported_entries,
            &resources,
            &available.resources,
            &logical,
            &mut methods,
            advisory,
        )?;
        check_declared_once(&methods)?;
        if logical.is_none() && !pure_handler(&methods) {
            return Err(Error::InvalidServiceName);
        }
        let keys = collect_keys(&methods)?;
        validate_item_filters(&methods, &keys, &available.resources)?;
        let resources = referenced_resources(&resources, &available, &methods, &logical)?;
        let guard_definitions = field_guards::definitions(&schema, &available.resources)?;
        field_guards::check_against_keys(&guard_definitions, &keys)?;
        Ok(Self {
            selected: selected_name,
            service: logical,
            resources,
            methods,
            keys,
            schema,
        })
    }
}
