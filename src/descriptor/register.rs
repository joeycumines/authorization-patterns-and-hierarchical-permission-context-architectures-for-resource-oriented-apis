//! Registration starts with wire declarations, not caller-provided keys.

use super::field_guards;
use super::geometry::lower_camel;
use super::geometry::service_name;
use super::record::Record;
use super::schema::{Column, Message, Rpc, Schema, Service};
use super::{
    AccessClass, Address, Batch, Binding, Catalog, Disposition, Key, Method, MethodEffect,
    PartialSuccess, Permission, RegistrationError as Error, Requirement, Resource, Standard,
    Target,
};
use crate::guards::{Write, Writer};
use crate::{Pattern, Text};

#[derive(Clone)]
struct ServiceOptions {
    api: Text,
    required: bool,
    imported: Vec<ImportedEntry>,
}

#[derive(Clone)]
struct ImportedEntry {
    method: Text,
    authz: Option<Record>,
    no_side_effects: bool,
    unimplemented: bool,
}

fn same_wire_bytes(left: &[u8], right: &[u8]) -> bool {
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

fn same_wire_value(left: &crate::wire::Value, right: &crate::wire::Value) -> bool {
    match (left, right) {
        (crate::wire::Value::Varint(a), crate::wire::Value::Varint(b)) => *a == *b,
        (crate::wire::Value::Fixed64(a), crate::wire::Value::Fixed64(b)) => *a == *b,
        (crate::wire::Value::Bytes(a), crate::wire::Value::Bytes(b)) => same_wire_bytes(a, b),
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

fn same_imported_entry(left: &ImportedEntry, right: &ImportedEntry) -> bool {
    if left.method != right.method
        || left.no_side_effects != right.no_side_effects
        || left.unimplemented != right.unimplemented
    {
        return false;
    }
    match (&left.authz, &right.authz) {
        (None, None) => true,
        (Some(a), Some(b)) => same_record_fields(a, b),
        _ => false,
    }
}

fn option_text_matches(value: &Option<Text>, target: &Text) -> bool {
    if let Some(found) = value {
        return *found == *target;
    }
    false
}

fn single_slash(bytes: &[u8]) -> Option<usize> {
    let mut slash = None;
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'/' {
            if slash.is_some() {
                return None;
            }
            slash = Some(i);
        }
        i += 1;
    }
    slash
}

fn slice_between(bytes: &[u8], start: usize, end: usize) -> &[u8] {
    if start > end || end > bytes.len() {
        return &[];
    }
    let (_, tail) = bytes.split_at(start);
    let (part, _) = tail.split_at(end - start);
    part
}

fn valid_dotted_identifier(bytes: &[u8]) -> bool {
    let mut start = 0;
    let mut j = 0;
    while j <= bytes.len() {
        if j == bytes.len() || bytes[j] == b'.' {
            if j == start || !valid_field_identifier(slice_between(bytes, start, j)) {
                return false;
            }
            start = j + 1;
        }
        j += 1;
    }
    true
}

fn split_imported_method(method: &Text) -> Result<(Text, Text), Error> {
    let bytes = method.as_bytes();
    let Some(at) = single_slash(bytes) else {
        return Err(Error::InvalidReference);
    };
    if at == 0 || at + 1 >= bytes.len() {
        return Err(Error::InvalidReference);
    }
    let (service_bytes, rest) = bytes.split_at(at);
    let (_, rpc_bytes) = rest.split_at(1);
    if !valid_dotted_identifier(service_bytes) || !valid_field_identifier(rpc_bytes) {
        return Err(Error::InvalidReference);
    }
    let service = match Text::parse(service_bytes) {
        Ok(value) => value,
        Err(_) => return Err(Error::InvalidReference),
    };
    let rpc = match Text::parse(rpc_bytes) {
        Ok(value) => value,
        Err(_) => return Err(Error::InvalidReference),
    };
    Ok((service, rpc))
}

impl Schema {
    fn service_options(&self, service: &Service) -> Result<ServiceOptions, Error> {
        let option = self.annotation(
            service.file,
            &service.options,
            b"google.protobuf.ServiceOptions",
            51002,
            b"authz.v1.ServiceAuthz",
        )?;
        let Some(value) = option else {
            return Ok(ServiceOptions {
                api: Text::from(""),
                required: false,
                imported: Vec::new(),
            });
        };
        let mut imported = Vec::new();
        let imported_entries = value.messages(3)?;
        for entry in imported_entries.iter() {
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

    fn local_resources(&self, package: &Text) -> Result<Vec<Resource>, Error> {
        let mut resources = Vec::new();
        for message in self.messages.iter() {
            if self.files[message.file].package != *package {
                continue;
            }
            if let Some(option) = self.annotation(
                message.file,
                &message.options,
                b"google.protobuf.MessageOptions",
                1053,
                b"google.api.ResourceDescriptor",
            )? {
                if resources.len() == 2048 {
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
        let visible = self.visible(file, true)?;
        let mut extension = false;
        let target_type = false;
        for candidate in self.extensions.iter() {
            let column = &candidate.field;
            if column.number == 1053
                && candidate.target.is(b"google.protobuf.FileOptions")
                && column.kind == 11
                && column.repeated
            {
                let Some(name) = &column.type_name else {
                    continue;
                };
                if name.is(b"google.api.ResourceDescriptor")
                    && contains(&visible, &self.files[candidate.file].name)
                {
                    extension = true;
                }
            }
        }
        if !extension {
            return Ok(Vec::new());
        }
        if !has_extension_number(&self.extensions, 1053) {
            return Err(Error::InvalidExtension);
        }
        let _ = target_type;
        parse_file_resource_records(&self.files[file].options.fields)
    }

    fn add_message_resources(&self, available: &mut Vec<Resource>) -> Result<(), Error> {
        for message in self.messages.iter() {
            let Some(option) = self.annotation(
                message.file,
                &message.options,
                b"google.protobuf.MessageOptions",
                1053,
                b"google.api.ResourceDescriptor",
            )?
            else {
                continue;
            };
            let resource = Resource::read_optional(&message.name, &option, false)?;
            if !has_resource_type(available, &resource.resource_type) {
                available.push(resource);
            }
        }
        Ok(())
    }

    fn add_file_resources_at(
        &self,
        index: usize,
        available: &mut Vec<Resource>,
    ) -> Result<(), Error> {
        let defs = self.file_resource_definitions(index)?;
        let empty = Text::from("");
        for option in defs.iter() {
            let resource = Resource::read_optional(&empty, option, false)?;
            if !has_resource_type(available, &resource.resource_type) {
                available.push(resource);
            }
        }
        Ok(())
    }

    fn add_file_resources(&self, available: &mut Vec<Resource>) -> Result<(), Error> {
        let mut index = 0;
        while index < self.files.len() {
            self.add_file_resources_at(index, available)?;
            index += 1;
        }
        Ok(())
    }

    fn available_resources(&self, local: &[Resource]) -> Result<Vec<Resource>, Error> {
        let mut available = Vec::new();
        for resource in local.iter() {
            available.push(resource.clone());
        }
        self.add_message_resources(&mut available)?;
        self.add_file_resources(&mut available)?;
        Ok(available)
    }

    fn method(
        &self,
        service: &Service,
        rpc: &Rpc,
        required: bool,
        standard_resources: &[Resource],
        available: &[Resource],
        api_service: &Option<Text>,
    ) -> Result<Method, Error> {
        let path = service.name.join("/", &rpc.name);
        let declaration = self.annotation(
            service.file,
            &rpc.options,
            b"google.protobuf.MethodOptions",
            51001,
            b"authz.v1.MethodAuthz",
        )?;
        let Some(options) = declaration else {
            if required {
                return Err(Error::MissingDeclaration);
            }
            return Ok(Method::residual(
                path,
                rpc,
                Disposition::Undeclared,
                MethodEffect::Unknown,
            ));
        };
        let has_handler = options.has_bytes(2);
        let handler = options.string(2)?;
        let has_requirements = options.has_bytes(3);
        let has_filter = options.has_bytes(4);
        let has_partial = options.integer(5).is_some();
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
            return self.read_standard(service, rpc, path, &derived, standard_resources, available);
        }
        if has_handler {
            if handler.is_empty() || has_requirements || has_filter || has_partial {
                return Err(Error::AmbiguousDeclaration);
            }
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
        self.read_custom(service, rpc, path, &options, available, api_service)
    }

    fn read_standard(
        &self,
        service: &Service,
        rpc: &Rpc,
        path: Text,
        option: &Record,
        resources: &[Resource],
        _available: &[Resource],
    ) -> Result<Method, Error> {
        let package = &self.files[service.file].package;
        let request_name = rpc.name.join("", &Text::from("Request"));
        if rpc.input != package.qualified(&request_name) {
            return Err(Error::InvalidMethodShape);
        }
        if rpc.client_streaming || rpc.server_streaming {
            return Err(Error::InvalidMethodShape);
        }
        let Some(input) = self.message(&rpc.input) else {
            return Err(Error::UnresolvedType);
        };
        let Some(output) = self.message(&rpc.output) else {
            return Err(Error::UnresolvedType);
        };
        let (index, operation) = read_shape(rpc, resources)?;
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
        if !self.standard_output(operation, rpc, resource, output, package) {
            return Err(Error::InvalidMethodShape);
        }
        let mut method = Method::residual(
            path,
            rpc,
            Disposition::Requirements,
            standard_effect(operation),
        );
        match operation {
            Standard::Get => {
                let name = Text::from("name");
                let field = input.string_field(&name)?;
                self.reference(input.file, field, &resource.resource_type, false)?;
                validate_wildcards(resource, &wildcard_variables)?;
                method = standard_method(
                    method,
                    resource,
                    operation,
                    Text::from("get"),
                    AccessClass::Read,
                    Target::Resource(name),
                    resource.patterns.clone(),
                    false,
                    wildcard_variables,
                    None,
                );
            }
            Standard::List => {
                let parent = Text::from("parent");
                let patterns = resource.parents();
                let target = if input.named(b"parent").is_some() {
                    let field = input.string_field(&parent)?;
                    self.reference(input.file, field, &resource.resource_type, true)?;
                    Target::Parent(parent)
                } else if is_root_only(&patterns) {
                    Target::Root
                } else {
                    return Err(Error::InvalidMethodShape);
                };
                if matches!(target, Target::Root) && !wildcard_variables.is_empty() {
                    return Err(Error::InvalidWildcard);
                }
                validate_wildcards(resource, &wildcard_variables)?;
                method = standard_method(
                    method,
                    resource,
                    operation,
                    Text::from("list"),
                    AccessClass::Read,
                    target,
                    patterns,
                    false,
                    wildcard_variables,
                    None,
                );
            }
            Standard::Create => {
                let body = input.message_field(&resource.message)?;
                let writer_body = body.name.clone();
                let parent = Text::from("parent");
                let patterns = resource.parents();
                let target = if input.named(b"parent").is_some() {
                    let field = input.string_field(&parent)?;
                    self.reference(input.file, field, &resource.resource_type, true)?;
                    Target::Parent(parent)
                } else if is_root_only(&patterns) {
                    Target::Root
                } else {
                    return Err(Error::InvalidMethodShape);
                };
                if !wildcard_variables.is_empty() {
                    return Err(Error::InvalidWildcard);
                }
                method = standard_method(
                    method,
                    resource,
                    operation,
                    Text::from("create"),
                    AccessClass::Create,
                    target,
                    patterns,
                    false,
                    Vec::new(),
                    None,
                );
                self.attach_writer(&mut method, resource, Write::Create, writer_body, false)?;
            }
            Standard::Update => {
                let body = input.message_field(&resource.message)?;
                let writer_body = body.name.clone();
                let nested = body.name.join(".", &resource.name_field);
                self.resource_name_field(&resource.message, &resource.name_field)?;
                if !wildcard_variables.is_empty() {
                    return Err(Error::InvalidWildcard);
                }
                let update_permission = Permission {
                    key: resource.plural.qualified(&Text::from("update")),
                    resource_type: resource.resource_type.clone(),
                    operation: Text::from("update"),
                    class: AccessClass::Update,
                    explicit_only: false,
                };
                let resource_binding = Binding {
                    target: Target::Resource(nested.clone()),
                    patterns: resource.patterns.clone(),
                    per_item: false,
                    wildcard_variables: Vec::new(),
                };
                method.requirements.push(Requirement {
                    permission: update_permission,
                    binding: resource_binding,
                    condition: None,
                });
                self.maybe_push_update_create(&mut method, input, resource, &nested)?;
                method.effect = MethodEffect::Mutating;
                method.address = Some(Address {
                    operation,
                    resource_type: resource.resource_type.clone(),
                    binding: method.requirements[0].binding.clone(),
                });
                let writer_operation = update_writer_operation(input);
                self.attach_writer(
                    &mut method,
                    resource,
                    writer_operation,
                    writer_body,
                    input.named(b"allow_missing").is_some(),
                )?;
            }
            Standard::Delete => {
                let name = Text::from("name");
                let field = input.string_field(&name)?;
                self.reference(input.file, field, &resource.resource_type, false)?;
                if !wildcard_variables.is_empty() {
                    return Err(Error::InvalidWildcard);
                }
                self.check_delete_allow_missing(input)?;
                method = standard_method(
                    method,
                    resource,
                    operation,
                    Text::from("delete"),
                    AccessClass::Delete,
                    Target::Resource(name),
                    resource.patterns.clone(),
                    false,
                    Vec::new(),
                    None,
                );
            }
            Standard::BatchGet
            | Standard::BatchCreate
            | Standard::BatchUpdate
            | Standard::BatchDelete => {
                method = self.read_batch(
                    service,
                    rpc,
                    method,
                    input,
                    output,
                    resource,
                    operation,
                    &wildcard_variables,
                )?;
            }
        }
        match method.disposition {
            Disposition::Requirements => Ok(method),
            _ => Err(Error::InvalidMethodShape),
        }
    }

    fn standard_output(
        &self,
        operation: Standard,
        rpc: &Rpc,
        resource: &Resource,
        output: &Message,
        package: &Text,
    ) -> bool {
        let response = package.qualified(&rpc.name.join("", &Text::from("Response")));
        let is_operation = output.name.is(b"google.longrunning.Operation")
            || output.name.is(b"google.protobuf.Empty") && false;
        match operation {
            Standard::Get => output.name == resource.message,
            Standard::List => output.name == response && output.lists(&resource.message),
            Standard::Create | Standard::Update => output.name == resource.message || is_operation,
            Standard::Delete => {
                output.name == resource.message
                    || output.name.is(b"google.protobuf.Empty")
                    || is_operation
            }
            Standard::BatchGet => output.name == response && output.lists(&resource.message),
            Standard::BatchCreate | Standard::BatchUpdate => {
                output.name == resource.message
                    || is_operation
                    || output.name == response && output.lists(&resource.message)
            }
            Standard::BatchDelete => {
                output.name == resource.message
                    || output.name.is(b"google.protobuf.Empty")
                    || is_operation
                    || output.name == response
            }
        }
    }

    fn read_batch(
        &self,
        service: &Service,
        rpc: &Rpc,
        mut method: Method,
        input: &Message,
        output: &Message,
        resource: &Resource,
        operation: Standard,
        wildcard_variables: &[Text],
    ) -> Result<Method, Error> {
        let _package = &self.files[service.file].package;
        let top_parent = if input.named(b"parent").is_some() {
            let field = input.string_field(&Text::from("parent"))?;
            self.reference(input.file, field, &resource.resource_type, true)?;
            Some(Binding {
                target: Target::Parent(Text::from("parent")),
                patterns: resource.parents(),
                per_item: false,
                wildcard_variables: wildcard_variables.to_vec(),
            })
        } else {
            None
        };
        if !wildcard_variables.is_empty() && top_parent.is_none() {
            return Err(Error::InvalidWildcard);
        }
        if top_parent.is_some() {
            validate_wildcards(resource, wildcard_variables)?;
        }
        let items = match operation {
            Standard::BatchGet | Standard::BatchDelete => {
                batch_names_or_requests(self, input, resource)?
            }
            Standard::BatchCreate => {
                let child = input.repeated_message_field(&Text::from("requests"))?;
                let Some(child_message) = self.message(&child) else {
                    return Err(Error::UnresolvedType);
                };
                child_message.message_field(&resource.message)?;
                if child_message.named(b"parent").is_some() {
                    let field = child_message.string_field(&Text::from("parent"))?;
                    self.reference(child_message.file, field, &resource.resource_type, true)?;
                }
                Text::from("requests")
            }
            Standard::BatchUpdate => {
                let child = input.repeated_message_field(&Text::from("requests"))?;
                let Some(child_message) = self.message(&child) else {
                    return Err(Error::UnresolvedType);
                };
                let body = child_message.message_field(&resource.message)?;
                let _nested = body.name.join(".", &resource.name_field);
                self.resource_name_field(&resource.message, &resource.name_field)?;
                self.check_hoisted(input, child_message, b"update_mask")?;
                self.check_hoisted(input, child_message, b"allow_missing")?;
                Text::from("requests")
            }
            _ => return Err(Error::InvalidMethodShape),
        };
        let mut batch = Batch {
            items: items.clone(),
            parent: top_parent,
            hoisted: batch_hoisted(),
            partial: PartialSuccess::Never,
        };
        batch.partial = match operation {
            Standard::BatchGet | Standard::BatchDelete => PartialSuccess::Never,
            _ => self.derive_partial(service, rpc, input, output),
        };
        let item_target = self.batch_item_target(operation, input, &items)?;
        let (verb, class, target, patterns, condition): (
            Text,
            AccessClass,
            Target,
            Vec<Pattern>,
            Option<Text>,
        ) = match operation {
            Standard::BatchGet => (
                Text::from("get"),
                AccessClass::Read,
                Target::Resource(item_target.clone()),
                resource.patterns.clone(),
                None,
            ),
            Standard::BatchCreate => (
                Text::from("create"),
                AccessClass::Create,
                batch_create_target(resource, &items),
                resource.parents(),
                None,
            ),
            Standard::BatchUpdate => {
                let body = input.repeated_message_field(&Text::from("requests"))?;
                let Some(child_message) = self.message(&body) else {
                    return Err(Error::UnresolvedType);
                };
                let field = child_message.message_field(&resource.message)?;
                let nested = field.name.join(".", &resource.name_field);
                let target = Target::Resource(item_request_path(&items, &nested));
                (
                    Text::from("update"),
                    AccessClass::Update,
                    target.clone(),
                    resource.patterns.clone(),
                    None,
                )
            }
            Standard::BatchDelete => (
                Text::from("delete"),
                AccessClass::Delete,
                Target::Resource(item_target),
                resource.patterns.clone(),
                None,
            ),
            _ => return Err(Error::InvalidMethodShape),
        };
        method = standard_method(
            method,
            resource,
            operation,
            verb,
            class,
            target,
            patterns,
            true,
            Vec::new(),
            condition,
        );
        if operation == Standard::BatchUpdate {
            self.maybe_push_batch_update_create(&mut method, input, resource, &items)?;
        }
        method.address = Some(Address {
            operation,
            resource_type: resource.resource_type.clone(),
            binding: method.requirements[0].binding.clone(),
        });
        method.batch = Some(batch);
        self.attach_batch_writer(&mut method, input, resource, operation, &items)?;
        Ok(method)
    }

    fn attach_writer(
        &self,
        method: &mut Method,
        resource: &Resource,
        operation: Write,
        body: Text,
        upsert_declared: bool,
    ) -> Result<(), Error> {
        if method.requirements.is_empty() {
            return Err(Error::InvalidMethodShape);
        }
        let fields = field_guards::fields_for(self, resource)?;
        method.writer = Some(Writer {
            operation,
            body,
            binding: method.requirements[0].binding.clone(),
            fields,
            upsert_declared,
        });
        Ok(())
    }

    fn maybe_push_batch_update_create(
        &self,
        method: &mut Method,
        input: &Message,
        resource: &Resource,
        items: &Text,
    ) -> Result<(), Error> {
        let child = input.repeated_message_field(&Text::from("requests"))?;
        let Some(child_message) = self.message(&child) else {
            return Err(Error::UnresolvedType);
        };
        let field = child_message.message_field(&resource.message)?;
        let nested = field.name.join(".", &resource.name_field);
        if !child_message.bool_field(&Text::from("allow_missing"))? {
            return Ok(());
        }
        let binding = Binding {
            target: Target::ParentOf(item_request_path(items, &nested)),
            patterns: resource.patterns.clone(),
            per_item: true,
            wildcard_variables: Vec::new(),
        };
        let permission = Permission {
            key: resource.plural.qualified(&Text::from("create")),
            resource_type: resource.resource_type.clone(),
            operation: Text::from("create"),
            class: AccessClass::Create,
            explicit_only: false,
        };
        method.requirements.push(Requirement {
            permission,
            binding,
            condition: Some(item_request_path(items, &Text::from("allow_missing"))),
        });
        Ok(())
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
        if Text::from("allow_missing").is(name) && top.kind != 8 {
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
        if !output.name.is(b"google.longrunning.Operation") {
            return PartialSuccess::Never;
        }
        if declares_bool_field(input, &Text::from("return_partial_success")) {
            return PartialSuccess::RequestSelected;
        }
        if self.operation_metadata_has_failed_requests(service, rpc) {
            return PartialSuccess::Always;
        }
        PartialSuccess::Never
    }

    fn operation_metadata_has_failed_requests(&self, service: &Service, rpc: &Rpc) -> bool {
        let visible = match self.visible(service.file, true) {
            Ok(value) => value,
            Err(_) => return false,
        };
        let mut found_ext = false;
        for extension in self.extensions.iter() {
            let field = &extension.field;
            let matches_op_info = match &field.type_name {
                Some(n) => n.is(b"google.longrunning.OperationInfo"),
                None => false,
            };
            if field.number == 1049
                && extension.target.is(b"google.protobuf.MethodOptions")
                && field.kind == 11
                && !field.repeated
                && matches_op_info
                && contains(&visible, &self.files[extension.file].name)
            {
                found_ext = true;
            }
        }
        if !found_ext {
            return false;
        }
        let option = match rpc.options.option(1049) {
            Ok(Some(value)) => value,
            _ => return false,
        };
        let metadata = match option.string(2) {
            Ok(value) => value,
            Err(_) => return false,
        };
        if metadata.is_empty() {
            return false;
        }
        match self.message(&metadata) {
            Some(message) => message.named(b"failed_requests").is_some(),
            None => false,
        }
    }

    fn resource_name_field(&self, message: &Text, name: &Text) -> Result<(), Error> {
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
        api_service: &Option<Text>,
    ) -> Result<Vec<Requirement>, Error> {
        let mut out = Vec::new();
        for record in records.iter() {
            out.push(self.read_requirement(input, record, available, api_service)?);
        }
        Ok(out)
    }

    fn maybe_push_update_create(
        &self,
        method: &mut Method,
        input: &Message,
        resource: &Resource,
        nested: &Text,
    ) -> Result<(), Error> {
        if input.named(b"allow_missing").is_none() {
            return Ok(());
        }
        if !input.bool_field(&Text::from("allow_missing"))? {
            return Err(Error::InvalidMethodShape);
        }
        let binding = Binding {
            target: Target::ParentOf(nested.clone()),
            patterns: resource.patterns.clone(),
            per_item: false,
            wildcard_variables: Vec::new(),
        };
        let create = Permission {
            key: resource.plural.qualified(&Text::from("create")),
            resource_type: resource.resource_type.clone(),
            operation: Text::from("create"),
            class: AccessClass::Create,
            explicit_only: false,
        };
        method.requirements.push(Requirement {
            permission: create,
            binding,
            condition: Some(Text::from("allow_missing")),
        });
        Ok(())
    }

    fn check_delete_allow_missing(&self, input: &Message) -> Result<(), Error> {
        if input.named(b"allow_missing").is_none() {
            return Ok(());
        }
        input.bool_field(&Text::from("allow_missing"))?;
        Ok(())
    }

    fn attach_batch_writer(
        &self,
        method: &mut Method,
        input: &Message,
        resource: &Resource,
        operation: Standard,
        items: &Text,
    ) -> Result<(), Error> {
        if operation != Standard::BatchCreate && operation != Standard::BatchUpdate {
            return Ok(());
        }
        let child = input.repeated_message_field(items)?;
        let Some(child_message) = self.message(&child) else {
            return Err(Error::UnresolvedType);
        };
        let field = child_message.message_field(&resource.message)?;
        let writer_body = item_request_path(items, &field.name);
        if operation == Standard::BatchCreate {
            self.attach_writer(method, resource, Write::Create, writer_body, false)?;
            return Ok(());
        }
        let writer_operation = update_writer_operation(child_message);
        let upsert_declared = upsert_declared(child_message, input);
        self.attach_writer(
            method,
            resource,
            writer_operation,
            writer_body,
            upsert_declared,
        )?;
        Ok(())
    }

    fn explicit_create_target(
        &self,
        input: &Message,
        resource: &Resource,
        patterns: &[Pattern],
    ) -> Option<Target> {
        if input.named(b"parent").is_some() {
            let Ok(field) = input.string_field(&Text::from("parent")) else {
                return None;
            };
            if let Err(_) = self.reference(input.file, field, &resource.resource_type, true) {
                return None;
            }
            return Some(Target::Parent(Text::from("parent")));
        }
        if is_root_only(patterns) {
            return Some(Target::Root);
        }
        None
    }

    fn custom_partial(
        &self,
        service: &Service,
        rpc: &Rpc,
        input: &Message,
        output: &Message,
        raw: Option<u64>,
    ) -> Result<(PartialSuccess, bool), Error> {
        if matches!(raw, None | Some(0)) {
            return Ok((self.derive_partial(service, rpc, input, output), true));
        }
        let partial = match raw {
            Some(value) => partial_success_value(value)?,
            None => PartialSuccess::Never,
        };
        Ok((partial, false))
    }

    fn batch_item_target(
        &self,
        operation: Standard,
        input: &Message,
        items: &Text,
    ) -> Result<Text, Error> {
        if !matches!(operation, Standard::BatchGet | Standard::BatchDelete) {
            return Ok(item_path(items));
        }
        if !items.is(b"requests") {
            return Ok(item_path(items));
        }
        let child = input.repeated_message_field(items)?;
        let Some(child_message) = self.message(&child) else {
            return Err(Error::UnresolvedType);
        };
        let _ = child_message.string_field(&Text::from("name"))?;
        Ok(item_request_path(items, &Text::from("name")))
    }

    fn read_custom(
        &self,
        service: &Service,
        rpc: &Rpc,
        path: Text,
        options: &Record,
        available: &[Resource],
        api_service: &Option<Text>,
    ) -> Result<Method, Error> {
        let package = &self.files[service.file].package;
        let request_name = rpc.name.join("", &Text::from("Request"));
        if rpc.input != package.qualified(&request_name) {
            return Err(Error::InvalidMethodShape);
        }
        let Some(input) = self.message(&rpc.input) else {
            return Err(Error::UnresolvedType);
        };
        let Some(output_msg) = self.message(&rpc.output) else {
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
        if options.has_bytes(4) {
            if let Ok(_) = read_shape(rpc, available) {
                return Err(Error::InvalidMethodShape);
            }
            let filter = options.string(4)?;
            if !lower_camel(&filter) {
                return Err(Error::InvalidMethodShape);
            }
            let first = &method.requirements[0];
            if !target_is_parent_or_root(&first.binding.target) {
                return Err(Error::InvalidMethodShape);
            }
            let plural =
                plural_for_requirement(available, &first.permission.resource_type, api_service)?;
            method.item_filter = Some(Permission {
                key: plural.qualified(&filter),
                resource_type: first.permission.resource_type.clone(),
                operation: filter,
                class: AccessClass::Read,
                explicit_only: false,
            });
        }
        let raw_partial = options.integer(5);
        let (partial, derived_partial) =
            self.custom_partial(service, rpc, input, output_msg, raw_partial)?;
        if custom_partial_declared(input, raw_partial) {
            method.batch = Some(read_custom_partial(
                input,
                output_msg,
                rpc,
                partial,
                derived_partial,
            )?);
        }
        self.attach_explicit_writer(service, rpc, &mut method, available)?;
        if rpc.options.number(34) == 1
            && has_mutating_requirement(&method.requirements, &method.writer)
        {
            return Err(Error::InvalidMethodShape);
        }
        method.effect = derive_effect(
            &method.requirements,
            &method.writer,
            rpc.options.number(34) == 1,
        );
        Ok(method)
    }

    fn resolve_imported_method(
        &self,
        entry: &ImportedEntry,
        available: &[Resource],
        api_service: &Option<Text>,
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
        let Some(options) = &entry.authz else {
            return Err(Error::AmbiguousDeclaration);
        };
        if options.has_bytes(1) {
            return Err(Error::InvalidMethodShape);
        }
        let has_handler = options.has_bytes(2);
        let handler = options.string(2)?;
        let has_requirements = options.has_bytes(3);
        let has_filter = options.has_bytes(4);
        let has_partial = options.integer(5).is_some();
        if has_handler {
            if handler.is_empty() || has_requirements || has_filter || has_partial {
                return Err(Error::AmbiguousDeclaration);
            }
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
        let Some(input) = self.message(&rpc.input) else {
            return Err(Error::UnresolvedType);
        };
        let Some(output_msg) = self.message(&rpc.output) else {
            return Err(Error::UnresolvedType);
        };
        let records = options.messages(3)?;
        if records.is_empty() {
            return Err(Error::AmbiguousDeclaration);
        }
        let mut method = Method::residual(
            entry.method.clone(),
            rpc,
            Disposition::Requirements,
            MethodEffect::Unknown,
        );
        method.requirements =
            self.read_requirements_list(input, &records, available, api_service)?;
        if all_conditional(&method.requirements) {
            return Err(Error::InvalidMethodShape);
        }
        if has_filter {
            if let Ok(_) = read_shape(rpc, available) {
                return Err(Error::InvalidMethodShape);
            }
            let filter = options.string(4)?;
            if !lower_camel(&filter) {
                return Err(Error::InvalidMethodShape);
            }
            let first = &method.requirements[0];
            if !target_is_parent_or_root(&first.binding.target) {
                return Err(Error::InvalidMethodShape);
            }
            let plural =
                plural_for_requirement(available, &first.permission.resource_type, api_service)?;
            method.item_filter = Some(Permission {
                key: plural.qualified(&filter),
                resource_type: first.permission.resource_type.clone(),
                operation: filter,
                class: AccessClass::Read,
                explicit_only: false,
            });
        }
        let raw_partial = options.integer(5);
        let (partial, derived_partial) =
            self.custom_partial(service, rpc, input, output_msg, raw_partial)?;
        if custom_partial_declared(input, raw_partial) {
            method.batch = Some(read_custom_partial(
                input,
                output_msg,
                rpc,
                partial,
                derived_partial,
            )?);
        }
        self.attach_explicit_writer(service, rpc, &mut method, available)?;
        let side_effect_free = imported_method_side_effect_free(rpc, entry);
        if side_effect_free && has_mutating_requirement(&method.requirements, &method.writer) {
            return Err(Error::InvalidMethodShape);
        }
        method.effect = derive_effect(&method.requirements, &method.writer, side_effect_free);
        Ok(method)
    }

    fn attach_explicit_writer(
        &self,
        service: &Service,
        rpc: &Rpc,
        method: &mut Method,
        available: &[Resource],
    ) -> Result<(), Error> {
        let package = &self.files[service.file].package;
        let request_name = rpc.name.join("", &Text::from("Request"));
        if rpc.input != package.qualified(&request_name)
            || rpc.client_streaming
            || rpc.server_streaming
        {
            return Ok(());
        }
        let (index, operation) = match read_shape(rpc, available) {
            Ok(value) => value,
            Err(_) => return Ok(()),
        };
        if !matches!(
            operation,
            Standard::Create | Standard::Update | Standard::BatchCreate | Standard::BatchUpdate
        ) {
            return Ok(());
        }
        let resource = &available[index];
        let Some(input) = self.message(&rpc.input) else {
            return Ok(());
        };
        let Some(output) = self.message(&rpc.output) else {
            return Ok(());
        };
        if !self.standard_output(operation, rpc, resource, output, package) {
            return Ok(());
        }
        match operation {
            Standard::Create => {
                let Ok(body) = input.message_field(&resource.message) else {
                    return Ok(());
                };
                let patterns = resource.parents();
                let Some(target) = self.explicit_create_target(input, resource, &patterns) else {
                    return Ok(());
                };
                let binding = Binding {
                    target,
                    patterns,
                    per_item: false,
                    wildcard_variables: Vec::new(),
                };
                let fields = field_guards::fields_for(self, resource)?;
                method.writer = Some(Writer {
                    operation: Write::Create,
                    body: body.name.clone(),
                    binding,
                    fields,
                    upsert_declared: false,
                });
            }
            Standard::Update => {
                let Ok(body) = input.message_field(&resource.message) else {
                    return Ok(());
                };
                let nested = body.name.join(".", &resource.name_field);
                if let Err(_) = self.resource_name_field(&resource.message, &resource.name_field) {
                    return Ok(());
                }
                let binding = Binding {
                    target: Target::Resource(nested),
                    patterns: resource.patterns.clone(),
                    per_item: false,
                    wildcard_variables: Vec::new(),
                };
                let writer_operation = update_writer_operation(input);
                let fields = field_guards::fields_for(self, resource)?;
                method.writer = Some(Writer {
                    operation: writer_operation,
                    body: body.name.clone(),
                    binding,
                    fields,
                    upsert_declared: input.named(b"allow_missing").is_some(),
                });
            }
            Standard::BatchCreate => {
                let Ok(items) = input.repeated_message_field(&Text::from("requests")) else {
                    return Ok(());
                };
                let Some(child) = self.message(&items) else {
                    return Ok(());
                };
                let Ok(field) = child.message_field(&resource.message) else {
                    return Ok(());
                };
                let binding = Binding {
                    target: batch_create_target(resource, &Text::from("requests")),
                    patterns: resource.parents(),
                    per_item: true,
                    wildcard_variables: Vec::new(),
                };
                let fields = field_guards::fields_for(self, resource)?;
                method.writer = Some(Writer {
                    operation: Write::Create,
                    body: item_request_path(&Text::from("requests"), &field.name),
                    binding,
                    fields,
                    upsert_declared: false,
                });
            }
            Standard::BatchUpdate => {
                let Ok(items) = input.repeated_message_field(&Text::from("requests")) else {
                    return Ok(());
                };
                let Some(child) = self.message(&items) else {
                    return Ok(());
                };
                let Ok(field) = child.message_field(&resource.message) else {
                    return Ok(());
                };
                let nested = field.name.join(".", &resource.name_field);
                let binding = Binding {
                    target: Target::Resource(item_request_path(&Text::from("requests"), &nested)),
                    patterns: resource.patterns.clone(),
                    per_item: true,
                    wildcard_variables: Vec::new(),
                };
                let writer_operation = update_writer_operation(child);
                let upsert_declared = upsert_declared(child, input);
                let fields = field_guards::fields_for(self, resource)?;
                method.writer = Some(Writer {
                    operation: writer_operation,
                    body: item_request_path(&Text::from("requests"), &field.name),
                    binding,
                    fields,
                    upsert_declared,
                });
            }
            _ => {}
        }
        Ok(())
    }

    fn resolve_requirement_target(
        &self,
        input: &Message,
        service_root: bool,
        target_field: Text,
        stated_type: &Text,
        parent_target: bool,
        resources: &[Resource],
        api_service: &Option<Text>,
    ) -> Result<(Text, Text, usize), Error> {
        if service_root {
            let resource_type = service_root_type(api_service, resources, stated_type)?;
            Ok((resource_type, Text::from(""), 0))
        } else if !target_field.is_empty() {
            let (resolved, repeated_count) = self.resolve_field_path(input, &target_field)?;
            if repeated_count > 1 || resolved.field.kind != 9 || resolved.field.repeated {
                return Err(Error::InvalidMethodShape);
            }
            let reference = self.reference_info(resolved.file, &resolved.field)?;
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
            Ok((resource_type, target_field, repeated_count))
        } else {
            let (resource_type, path) = self.default_target(input, stated_type, resources)?;
            Ok((resource_type, path, 0))
        }
    }

    fn resolve_requirement_patterns(
        &self,
        input: &Message,
        resources: &[Resource],
        resource_type: &Text,
        path: &Text,
        parent_target: bool,
    ) -> Result<Vec<Pattern>, Error> {
        if path.is_empty() {
            root_only_patterns(resources, resource_type)
        } else if !parent_target && is_parent_reference(self, input, path)? {
            Ok(parent_patterns(plural_patterns(resources, resource_type)?))
        } else {
            plural_patterns(resources, resource_type)
        }
    }

    fn resolve_requirement_target_kind(
        &self,
        input: &Message,
        path: Text,
        parent_target: bool,
    ) -> Result<Target, Error> {
        if path.is_empty() {
            Ok(Target::Root)
        } else if parent_target {
            Ok(Target::ParentOf(path))
        } else if is_child_reference(self, input, &path)? {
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
        api_service: &Option<Text>,
    ) -> Result<Requirement, Error> {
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
        let parent_target = option.number(9) != 0;
        if parent_target && (service_root || target_field.is_empty()) {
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
            if let Some(cond_container) = repeated_path_container(cond) {
                if !per_item {
                    return Err(Error::InvalidMethodShape);
                }
                let Some(target_container) = repeated_path_container(&path) else {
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
            key: plural.qualified(&operation),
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

    fn default_target(
        &self,
        input: &Message,
        stated_type: &Text,
        resources: &[Resource],
    ) -> Result<(Text, Text), Error> {
        if input.named(b"name").is_some() {
            let field = input.string_field(&Text::from("name"))?;
            let found = self.reference_text(input.file, field, false)?;
            let resource_type = if stated_type.is_empty() {
                match found {
                    Some(v) => v,
                    None => return Err(Error::InvalidReference),
                }
            } else {
                if let Some(reference) = found {
                    if reference != *stated_type {
                        return Err(Error::InvalidReference);
                    }
                }
                required_plural_type(resources, stated_type)?
            };
            return Ok((resource_type, Text::from("name")));
        }
        if input.named(b"parent").is_some() {
            let field = input.string_field(&Text::from("parent"))?;
            let found = self.reference_text(input.file, field, true)?;
            let resource_type = if stated_type.is_empty() {
                match found {
                    Some(v) => v,
                    None => return Err(Error::InvalidReference),
                }
            } else {
                if let Some(reference) = found {
                    if reference != *stated_type {
                        return Err(Error::InvalidReference);
                    }
                }
                required_plural_type(resources, stated_type)?
            };
            return Ok((resource_type, Text::from("parent")));
        }
        let mut i = 0;
        while i < input.fields.len() {
            let field = &input.fields[i];
            if field.kind == 11
                && !field.repeated
                && let Some(name) = &field.type_name
                && let Some(resource) = resource_for_message(resources, name)
            {
                let resource_type = required_plural_type(resources, &resource.resource_type)?;
                let path = field.name.join(".", &resource.name_field);
                let (resolved, repeated) = self.resolve_field_path(input, &path)?;
                if repeated > 0 || resolved.field.kind != 9 || resolved.field.repeated {
                    return Err(Error::InvalidMethodShape);
                }
                return Ok((resource_type, path));
            }
            i += 1;
        }
        if !stated_type.is_empty() {
            return Ok((
                required_plural_type(resources, stated_type)?,
                Text::from("name"),
            ));
        }
        Err(Error::InvalidMethodShape)
    }

    fn resolve_field_path(
        &self,
        input: &Message,
        path: &Text,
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

    fn reference_info(&self, file: usize, field: &Column) -> Result<Option<(Text, bool)>, Error> {
        let Some(reference) = self.annotation(
            file,
            &field.options,
            b"google.protobuf.FieldOptions",
            1055,
            b"google.api.ResourceReference",
        )?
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

    fn reference_text(
        &self,
        file: usize,
        field: &Column,
        parent: bool,
    ) -> Result<Option<Text>, Error> {
        match self.reference_info(file, field)? {
            None => Ok(None),
            Some((value, is_child)) => {
                if is_child != parent {
                    return Err(Error::InvalidReference);
                }
                Ok(Some(value))
            }
        }
    }

    fn reference(
        &self,
        file: usize,
        field: &Column,
        required: &Text,
        parent: bool,
    ) -> Result<(), Error> {
        let Some(reference) = self.annotation(
            file,
            &field.options,
            b"google.protobuf.FieldOptions",
            1055,
            b"google.api.ResourceReference",
        )?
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
    fn string_field(&self, name: &Text) -> Result<&Column, Error> {
        let Some(field) = self.named(name.as_bytes()) else {
            return Err(Error::InvalidMethodShape);
        };
        if field.kind == 9 && !field.repeated {
            Ok(field)
        } else {
            Err(Error::InvalidMethodShape)
        }
    }

    fn bool_field(&self, name: &Text) -> Result<bool, Error> {
        let Some(field) = self.named(name.as_bytes()) else {
            return Ok(false);
        };
        if field.kind != 8 || field.repeated {
            return Err(Error::InvalidMethodShape);
        }
        Ok(true)
    }

    fn message_field(&self, message: &Text) -> Result<&Column, Error> {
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

    fn repeated_message_field(&self, name: &Text) -> Result<Text, Error> {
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

    fn lists(&self, message: &Text) -> bool {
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

fn standard_method(
    mut method: Method,
    resource: &Resource,
    operation: Standard,
    verb: Text,
    class: AccessClass,
    target: Target,
    patterns: Vec<Pattern>,
    per_item: bool,
    wildcard_variables: Vec<Text>,
    condition: Option<Text>,
) -> Method {
    let binding = Binding {
        target,
        patterns,
        per_item,
        wildcard_variables,
    };
    let permission = Permission {
        key: resource.plural.qualified(&verb),
        resource_type: resource.resource_type.clone(),
        operation: verb,
        class,
        explicit_only: false,
    };
    method.requirements.push(Requirement {
        permission,
        binding: binding.clone(),
        condition,
    });
    method.address = Some(Address {
        operation,
        resource_type: resource.resource_type.clone(),
        binding,
    });
    method
}

fn read_shape(rpc: &Rpc, resources: &[Resource]) -> Result<(usize, Standard), Error> {
    let mut index = 0;
    while index < resources.len() {
        let resource = &resources[index];
        if rpc.name == Text::from("Get").join("", &resource.noun) {
            return Ok((index, Standard::Get));
        }
        if rpc.name == Text::from("List").join("", &resource.plural.title()) {
            return Ok((index, Standard::List));
        }
        if rpc.name == Text::from("Create").join("", &resource.noun) {
            return Ok((index, Standard::Create));
        }
        if rpc.name == Text::from("Update").join("", &resource.noun) {
            return Ok((index, Standard::Update));
        }
        if rpc.name == Text::from("Delete").join("", &resource.noun) {
            return Ok((index, Standard::Delete));
        }
        if rpc.name == Text::from("BatchGet").join("", &resource.plural.title()) {
            return Ok((index, Standard::BatchGet));
        }
        if rpc.name == Text::from("BatchCreate").join("", &resource.plural.title()) {
            return Ok((index, Standard::BatchCreate));
        }
        if rpc.name == Text::from("BatchUpdate").join("", &resource.plural.title()) {
            return Ok((index, Standard::BatchUpdate));
        }
        if rpc.name == Text::from("BatchDelete").join("", &resource.plural.title()) {
            return Ok((index, Standard::BatchDelete));
        }
        index += 1;
    }
    Err(Error::InvalidMethodShape)
}

fn batch_names_or_requests(
    schema: &Schema,
    input: &Message,
    resource: &Resource,
) -> Result<Text, Error> {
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
        return Ok(Text::from("names"));
    }
    let child = input.repeated_message_field(&Text::from("requests"))?;
    let Some(message) = schema.message(&child) else {
        return Err(Error::UnresolvedType);
    };
    let field = message.string_field(&Text::from("name"))?;
    schema.reference(message.file, field, &resource.resource_type, false)?;
    Ok(Text::from("requests"))
}

fn item_path(items: &Text) -> Text {
    let mut bytes = items.as_bytes().to_vec();
    bytes.extend_from_slice(b"[]");
    match Text::parse(&bytes) {
        Ok(value) => value,
        Err(_) => Text::from(""),
    }
}

fn item_parent_path(items: &Text) -> Text {
    let mut bytes = items.as_bytes().to_vec();
    bytes.extend_from_slice(b"[].parent");
    match Text::parse(&bytes) {
        Ok(value) => value,
        Err(_) => Text::from(""),
    }
}

fn item_request_path(items: &Text, nested: &Text) -> Text {
    let mut bytes = items.as_bytes().to_vec();
    bytes.extend_from_slice(b"[].");
    bytes.extend_from_slice(nested.as_bytes());
    match Text::parse(&bytes) {
        Ok(value) => value,
        Err(_) => Text::from(""),
    }
}

fn batch_hoisted() -> Vec<Text> {
    let mut hoisted = Vec::new();
    hoisted.push(Text::from("update_mask"));
    hoisted.push(Text::from("allow_missing"));
    hoisted
}

fn is_root_only(patterns: &[Pattern]) -> bool {
    patterns.len() == 1 && patterns[0].atoms.is_empty()
}

fn validate_wildcards(resource: &Resource, variables: &[Text]) -> Result<(), Error> {
    for variable in variables {
        if !resource.allows_wildcard(variable) {
            return Err(Error::InvalidWildcard);
        }
    }
    Ok(())
}

fn push_unique_text(out: &mut Vec<Text>, value: &Text) -> bool {
    if contains(out, value) {
        return false;
    }
    out.push(value.clone());
    true
}

fn contains(values: &[Text], name: &Text) -> bool {
    for value in values {
        if *value == *name {
            return true;
        }
    }
    false
}

fn has_resource_type(resources: &[Resource], name: &Text) -> bool {
    for resource in resources {
        if resource.resource_type == *name {
            return true;
        }
    }
    false
}

fn find_resource<'a>(resources: &'a [Resource], name: &Text) -> Option<&'a Resource> {
    for resource in resources {
        if resource.resource_type == *name {
            return Some(resource);
        }
    }
    None
}

fn resource_for_message<'a>(resources: &'a [Resource], message: &Text) -> Option<&'a Resource> {
    for resource in resources {
        if resource.message == *message {
            return Some(resource);
        }
    }
    None
}

fn plural_for(resources: &[Resource], name: &Text) -> Result<Text, Error> {
    let Some(resource) = find_resource(resources, name) else {
        return Err(Error::InvalidReference);
    };
    if resource.plural.is_empty() {
        return Err(Error::ConflictingPlural);
    }
    Ok(resource.plural.clone())
}

fn plural_patterns(resources: &[Resource], name: &Text) -> Result<Vec<Pattern>, Error> {
    let Some(resource) = find_resource(resources, name) else {
        return Err(Error::InvalidReference);
    };
    Ok(resource.patterns.clone())
}

fn root_only_patterns(_resources: &[Resource], _name: &Text) -> Result<Vec<Pattern>, Error> {
    let mut patterns = Vec::new();
    patterns.push(Pattern { atoms: Vec::new() });
    Ok(patterns)
}

fn service_root_type(
    api_service: &Option<Text>,
    resources: &[Resource],
    stated_type: &Text,
) -> Result<Text, Error> {
    if stated_type.is_empty() {
        let Some(api) = api_service else {
            return Err(Error::InvalidServiceName);
        };
        return Ok(api.join("/", &Text::from("service")));
    }
    if let Some(api) = api_service {
        let reserved = api.join("/", &Text::from("service"));
        if reserved == *stated_type {
            return Ok(reserved);
        }
    }
    required_plural_type(resources, stated_type)
}

fn plural_for_requirement(
    resources: &[Resource],
    name: &Text,
    api_service: &Option<Text>,
) -> Result<Text, Error> {
    if let Some(api) = api_service {
        let reserved = api.join("/", &Text::from("service"));
        if reserved == *name {
            return Ok(Text::from("service"));
        }
    }
    plural_for(resources, name)
}

fn repeated_path_container(path: &Text) -> Option<Text> {
    let bytes = path.as_bytes();
    let mut i = 0;
    while i + 1 < bytes.len() {
        if bytes[i] == b'[' && bytes[i + 1] == b']' {
            let mut end = i;
            if end > 0 && bytes[end - 1] == b'.' {
                end -= 1;
            }
            let (head, _) = bytes.split_at(end);
            return match Text::parse(head) {
                Ok(value) => Some(value),
                Err(_) => None,
            };
        }
        i += 1;
    }
    None
}

fn required_plural_type(resources: &[Resource], name: &Text) -> Result<Text, Error> {
    let Some(resource) = find_resource(resources, name) else {
        return Err(Error::InvalidReference);
    };
    if resource.plural.is_empty() || !lower_camel(&resource.plural) {
        return Err(Error::ConflictingPlural);
    }
    Ok(resource.resource_type.clone())
}

fn parent_patterns(patterns: Vec<Pattern>) -> Vec<Pattern> {
    let mut out = Vec::new();
    for pattern in patterns.iter() {
        let parent = pattern.parent();
        let mut duplicate = false;
        for existing in out.iter() {
            let existing: &Pattern = existing;
            if existing.overlaps(&parent) {
                duplicate = true;
                break;
            }
        }
        if !duplicate {
            out.push(parent);
        }
    }
    out
}

fn has_extension_number(extensions: &[super::schema::Extension], number: u32) -> bool {
    for candidate in extensions.iter() {
        if candidate.field.number == number {
            return true;
        }
    }
    false
}

fn parse_file_resource_records(fields: &[crate::wire::Field]) -> Result<Vec<Record>, Error> {
    let mut definitions = Vec::new();
    for field in fields.iter() {
        if field.payload(1053) {
            definitions.push(Record::parse(super::record::bytes(field)?)?);
        }
    }
    Ok(definitions)
}

struct FieldPathSegment {
    name: Text,
    repeated: bool,
}

struct ResolvedField {
    field: Column,
    file: usize,
}

fn valid_field_identifier(bytes: &[u8]) -> bool {
    if bytes.is_empty() {
        return false;
    }
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        let first = (b >= b'a' && b <= b'z') || (b >= b'A' && b <= b'Z') || b == b'_';
        let rest = first || (b >= b'0' && b <= b'9');
        if i == 0 {
            if !first {
                return false;
            }
        } else if !rest {
            return false;
        }
        i += 1;
    }
    true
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

fn has_bracket(bytes: &[u8]) -> bool {
    let mut j = 0;
    while j < bytes.len() {
        if bytes[j] == b'[' || bytes[j] == b']' {
            return true;
        }
        j += 1;
    }
    false
}

fn parse_path_part(part: &[u8]) -> Option<FieldPathSegment> {
    let mut name_len = part.len();
    let mut repeated = false;
    if name_len >= 2 && part[name_len - 2] == b'[' && part[name_len - 1] == b']' {
        repeated = true;
        name_len -= 2;
    }
    let (name_bytes, _) = part.split_at(name_len);
    if !valid_field_identifier(name_bytes) {
        return None;
    }
    if has_bracket(name_bytes) {
        return None;
    }
    let Ok(name) = Text::parse(name_bytes) else {
        return None;
    };
    Some(FieldPathSegment { name, repeated })
}

fn split_field_path(path: &Text) -> Option<Vec<FieldPathSegment>> {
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
    if let Target::Parent(_) = target {
        return true;
    }
    if let Target::Root = target {
        return true;
    }
    false
}

fn upsert_declared(child: &Message, input: &Message) -> bool {
    if child.named(b"allow_missing").is_some() {
        return true;
    }
    input.named(b"allow_missing").is_some()
}

fn custom_partial_declared(input: &Message, raw: Option<u64>) -> bool {
    if raw.is_some() {
        return true;
    }
    declares_bool_field(input, &Text::from("return_partial_success"))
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

fn repeated_message_name(input: &Message) -> Option<Text> {
    for field in input.fields.iter() {
        if field.repeated && field.kind == 11 {
            return Some(field.name.clone());
        }
    }
    None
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
        for field in writer.fields.iter() {
            let Some(guard) = &field.guard else {
                continue;
            };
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

fn is_parent_reference(schema: &Schema, input: &Message, path: &Text) -> Result<bool, Error> {
    let (resolved, _) = schema.resolve_field_path(input, path)?;
    match schema.reference_info(resolved.file, &resolved.field)? {
        Some((_, true)) => Ok(true),
        _ => Ok(false),
    }
}

fn is_child_reference(schema: &Schema, input: &Message, path: &Text) -> Result<bool, Error> {
    is_parent_reference(schema, input, path)
}

impl Method {
    fn residual(path: Text, rpc: &Rpc, disposition: Disposition, effect: MethodEffect) -> Self {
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

fn service_prefix(resources: &[Resource]) -> Option<Text> {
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

fn api_name(resources: &[Resource], explicit: Text) -> Result<Option<Text>, Error> {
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
    let mut i = 0;
    while i < writer.fields.len() {
        if let Some(guard) = &writer.fields[i].guard {
            if class_mutates(&guard.class) {
                return true;
            }
        }
        i += 1;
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
    let parents = parent_patterns(writer.binding.patterns.clone());
    let mut i = 0;
    while i < writer.fields.len() {
        if let Some(guard) = &writer.fields[i].guard {
            add_key_value(keys, guard, &writer.binding.patterns)?;
            if upsert {
                add_key_value(keys, guard, &parents)?;
            }
        }
        i += 1;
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

fn batch_create_target(resource: &Resource, items: &Text) -> Target {
    let parents = resource.parents();
    if is_root_only(&parents) {
        Target::Root
    } else {
        Target::Parent(item_parent_path(items))
    }
}

fn declares_bool_field(input: &Message, name: &Text) -> bool {
    match input.named(name.as_bytes()) {
        Some(field) => field.kind == 8 && !field.repeated,
        None => false,
    }
}

fn read_custom_partial(
    input: &Message,
    output_msg: &Message,
    rpc: &super::schema::Rpc,
    partial: PartialSuccess,
    _derived: bool,
) -> Result<Batch, Error> {
    if !matches!(partial, PartialSuccess::Never) {
        let returning_operation = output_msg.name.is(b"google.longrunning.Operation");
        if !returning_operation || rpc.server_streaming {
            return Err(Error::InvalidMethodShape);
        }
    }
    if matches!(partial, PartialSuccess::RequestSelected)
        && !declares_bool_field(input, &Text::from("return_partial_success"))
    {
        return Err(Error::InvalidMethodShape);
    }
    let Some(items) = repeated_message_name(input) else {
        return Err(Error::InvalidMethodShape);
    };
    Ok(Batch {
        items,
        parent: None,
        hoisted: batch_hoisted(),
        partial,
    })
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
) -> Result<Option<Text>, Error> {
    if !option.has_bytes(6) {
        return Ok(None);
    }
    let value = option.string(6)?;
    if value.is_empty() {
        return Err(Error::InvalidMethodShape);
    }
    let (resolved, repeated) = schema.resolve_field_path(input, &value)?;
    if repeated > 1 || resolved.field.kind != 8 || resolved.field.repeated {
        return Err(Error::InvalidMethodShape);
    }
    Ok(Some(value))
}

fn validate_requirement_wildcards(
    resources: &[Resource],
    resource_type: &Text,
    path: &Text,
    parent_target: bool,
    class: AccessClass,
    wildcard_variables: &[Text],
) -> Result<(), Error> {
    if wildcard_variables.is_empty() {
        return Ok(());
    }
    if !matches!(class, AccessClass::Read) {
        return Err(Error::InvalidWildcard);
    }
    if path.is_empty() || parent_target {
        return Err(Error::InvalidWildcard);
    }
    let Some(resource) = find_resource(resources, resource_type) else {
        return Err(Error::InvalidResource);
    };
    validate_wildcards(resource, wildcard_variables)
}

type Member = (usize, ServiceOptions, Text, Vec<Resource>);

fn service_index(schema: &Schema, name: &Text) -> Option<usize> {
    let mut i = 0;
    while i < schema.services.len() {
        if schema.services[i].name == *name {
            return Some(i);
        }
        i += 1;
    }
    None
}

fn push_sibling_member(
    schema: &Schema,
    index: usize,
    selected_package: &Text,
    selected_resources: &[Resource],
    target: &Text,
    members: &mut Vec<Member>,
) -> Result<(), Error> {
    let other = &schema.services[index];
    let package = schema.files[other.file].package.clone();
    let options = schema.service_options(other)?;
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
            let candidate = api_name(&resources, Text::from(""))?;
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
    selected_package: &Text,
    selected_resources: &[Resource],
    logical: &Option<Text>,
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
        resource.check_distinct(resources)?;
        resources.push(resource.clone());
        j += 1;
    }
    Ok(())
}

fn combine_resources(members: &[Member]) -> Result<Vec<Resource>, Error> {
    let mut resources: Vec<Resource> = Vec::new();
    let mut packages: Vec<Text> = Vec::new();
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

fn add_service_methods(
    schema: &Schema,
    svc: &Service,
    required: bool,
    resources: &[Resource],
    available: &[Resource],
    api_service: &Option<Text>,
    methods: &mut Vec<Method>,
) -> Result<(), Error> {
    let mut r = 0;
    while r < svc.methods.len() {
        methods.push(schema.method(
            svc,
            &svc.methods[r],
            required,
            resources,
            available,
            api_service,
        )?);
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
            if !same_imported_entry(&imported[prior], entry) {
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
    resources: &[Resource],
    available: &[Resource],
    api_service: &Option<Text>,
    methods: &mut Vec<Method>,
    imported_entries: &mut Vec<ImportedEntry>,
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
            resources,
            available,
            api_service,
            methods,
        )?;
        add_service_imports(&member.1.imported, imported_entries)?;
        m += 1;
    }
    Ok(required_any)
}

fn add_implemented_entries(
    imported: &[ImportedEntry],
    implemented: &mut Vec<Text>,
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
        if svc.methods[r].output.is(b"google.longrunning.Operation") {
            return true;
        }
        r += 1;
    }
    false
}

fn add_longrunning_implemented(schema: &Schema, members: &[Member], implemented: &mut Vec<Text>) {
    let longrunning = Text::from("google.longrunning.Operations");
    if schema.service(&longrunning).is_none() {
        return;
    }
    let mut mi = 0;
    while mi < members.len() {
        let svc = &schema.services[members[mi].0];
        if service_returns_operation(svc) {
            push_unique_text(implemented, &longrunning);
        }
        mi += 1;
    }
}

fn entry_listed(entries: &[ImportedEntry], full: &Text) -> bool {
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
    service_name: &Text,
    imported_entries: &[ImportedEntry],
) -> Result<(), Error> {
    let Some(imported_service) = schema.service(service_name) else {
        return Err(Error::InvalidReference);
    };
    let mut r = 0;
    while r < imported_service.methods.len() {
        let full = service_name.join("/", &imported_service.methods[r].name);
        if !entry_listed(imported_entries, &full) {
            return Err(Error::MissingDeclaration);
        }
        r += 1;
    }
    Ok(())
}

fn check_imported_completeness(
    schema: &Schema,
    implemented: &[Text],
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
    available: &[Resource],
    api_service: &Option<Text>,
    methods: &mut Vec<Method>,
) -> Result<(), Error> {
    let mut entry_index = 0;
    while entry_index < imported_entries.len() {
        methods.push(schema.resolve_imported_method(
            &imported_entries[entry_index],
            available,
            api_service,
        )?);
        entry_index += 1;
    }
    Ok(())
}

fn filter_declared(keys: &[Key], filter: &Permission) -> bool {
    let mut k = 0;
    while k < keys.len() {
        if keys[k].permission.resource_type == filter.resource_type
            && keys[k].permission.operation == filter.operation
            && keys[k].permission.class == AccessClass::Read
        {
            return true;
        }
        k += 1;
    }
    false
}

fn validate_referenced_plurals(
    local: &[Resource],
    available: &[Resource],
    methods: &[Method],
    api_service: &Option<Text>,
) -> Result<(), Error> {
    let mut referenced_types: Vec<Text> = Vec::new();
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
        m += 1;
    }
    let reserved = match api_service {
        Some(api) => Some(api.join("/", &Text::from("service"))),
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
        let Some(resource) = find_resource(available, name) else {
            return Err(Error::InvalidReference);
        };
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
            if resource.plural.is_empty()
                || !lower_camel(&resource.plural)
                || resource.plural.is(b"service")
            {
                return Err(Error::ConflictingPlural);
            }
            resource.check_distinct(&known)?;
            known.push(resource.clone());
        }
        i += 1;
    }
    Ok(())
}

fn validate_item_filters(methods: &[Method], keys: &[Key]) -> Result<(), Error> {
    let mut filter_index = 0;
    while filter_index < methods.len() {
        if let Some(filter) = &methods[filter_index].item_filter {
            if !filter_declared(keys, filter) {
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
        let schema = Schema::decode(descriptors)?;
        let selected_name = Text::from(service);
        let Some(selected) = service_index(&schema, &selected_name) else {
            return Err(Error::MissingService);
        };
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
        field_guards::validate(&schema, &available)?;
        let mut methods: Vec<Method> = Vec::new();
        let mut imported_entries: Vec<ImportedEntry> = Vec::new();
        let required_any = collect_local_methods(
            &schema,
            &members,
            &resources,
            &available,
            &logical,
            &mut methods,
            &mut imported_entries,
        )?;
        let mut implemented: Vec<Text> = Vec::new();
        add_implemented_entries(&imported_entries, &mut implemented)?;
        add_longrunning_implemented(&schema, &members, &mut implemented);
        if required_any {
            check_imported_completeness(&schema, &implemented, &imported_entries)?;
        }
        resolve_imports(
            &schema,
            &imported_entries,
            &available,
            &logical,
            &mut methods,
        )?;
        if logical.is_none() && !pure_handler(&methods) {
            return Err(Error::InvalidServiceName);
        }
        let keys = collect_keys(&methods)?;
        validate_item_filters(&methods, &keys)?;
        validate_referenced_plurals(&resources, &available, &methods, &logical)?;
        let guard_definitions = field_guards::definitions(&schema, &available)?;
        field_guards::check_against_keys(&guard_definitions, &keys)?;
        Ok(Self {
            service: logical,
            resources,
            methods,
            keys,
            schema,
        })
    }
}
