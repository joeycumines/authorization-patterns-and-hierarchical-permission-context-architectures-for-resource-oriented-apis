//! Registration starts with wire declarations, not caller-provided keys.

use super::geometry::service_name;
use super::record::Record;
use super::geometry::lower_camel;
use super::schema::{Column, Message, Rpc, Schema, Service};
use super::{
    AccessClass, Address, Batch, Binding, Catalog, Disposition, Key, Method, MethodEffect,
    PartialSuccess, Permission, RegistrationError as Error, Requirement, Resource, Standard,
    Target,
};
use crate::{Pattern, Text};

struct ServiceOptions {
    api: Text,
    required: bool,
    imported: Vec<ImportedEntry>,
}

struct ImportedEntry {
    method: Text,
    authz: Option<Record>,
    no_side_effects: bool,
    unimplemented: bool,
}

struct ImportedRecord {
    path: Text,
    authz: Option<Record>,
    no_side_effects: bool,
    unimplemented: bool,
    source: usize,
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
        let mut imported = Vec::new();
        let imported_entries = service.options.messages(3)?;
        for entry in imported_entries.iter() {
            let method = entry.string(1)?;
            let authz = entry.option(2)?;
            let no_side_effects = entry.number(3) != 0;
            let unimplemented = entry.number(4) != 0;
            if method.is_empty()
                || unimplemented && (authz.is_some() || no_side_effects)
            {
                return Err(Error::InvalidReference);
            }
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
        match option {
            None => {
                if !imported.is_empty() {
                    return Err(Error::InvalidReference);
                }
                Ok(ServiceOptions {
                    api: Text::from(""),
                    required: false,
                    imported,
                })
            }
            Some(value) => {
                if value.has_bytes(3) {
                    return Err(Error::InvalidReference);
                }
                Ok(ServiceOptions {
                    api: value.string(1)?,
                    required: value.number(2) != 0,
                    imported,
                })
            }
        }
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
        let mut target_type = false;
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
            )? else {
                continue;
            };
            let resource = Resource::read_optional(&message.name, &option, false)?;
            if !has_resource_type(available, &resource.resource_type) {
                available.push(resource);
            }
        }
        Ok(())
    }

    fn add_file_resources_at(&self, index: usize, available: &mut Vec<Resource>) -> Result<(), Error> {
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
            return self.read_standard(
                service,
                rpc,
                path,
                &derived,
                standard_resources,
                available,
            );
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
        self.read_custom(service, rpc, path, &options, available)
    }

    fn read_standard(
        &self,
        service: &Service,
        rpc: &Rpc,
        path: Text,
        option: &Record,
        resources: &[Resource],
        available: &[Resource],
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
                let _body = input.message_field(&resource.message)?;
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
            }
            Standard::Update => {
                let body = input.message_field(&resource.message)?;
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
                if input.named(b"allow_missing").is_some() {
                    if !input.bool_field(&Text::from("allow_missing"))? {
                        return Err(Error::InvalidMethodShape);
                    }
                    let binding = Binding {
                        target: Target::ParentOf(nested),
                        patterns: resource.parents(),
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
                }
                method.effect = MethodEffect::Mutating;
                method.address = Some(Address {
                    operation,
                    resource_type: resource.resource_type.clone(),
                    binding: method.requirements[0].binding.clone(),
                });
            }
            Standard::Delete => {
                let name = Text::from("name");
                let field = input.string_field(&name)?;
                self.reference(input.file, field, &resource.resource_type, false)?;
                if !wildcard_variables.is_empty() {
                    return Err(Error::InvalidWildcard);
                }
                if input.named(b"allow_missing").is_some() {
                    input.bool_field(&Text::from("allow_missing"))?;
                }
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
            Standard::Create | Standard::Update => {
                output.name == resource.message || is_operation
            }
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
        let package = &self.files[service.file].package;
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
                let nested = body.name.join(".", &resource.name_field);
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
        let (verb, class, target, patterns, condition): (Text, AccessClass, Target, Vec<Pattern>, Option<Text>) = match operation {
            Standard::BatchGet => (
                Text::from("get"),
                AccessClass::Read,
                Target::Resource(item_path(&items)),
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
                Target::Resource(item_path(&items)),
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
        Ok(method)
    }

    fn maybe_push_batch_update_create(
        &self,
        method: &mut Method,
        input: &Message,
        resource: &Resource,
        items: &Text,
    ) -> Result<(), Error> {
        let child = input.repeated_message_field(&Text::from("requests"))?;
        let child_message = match self.message(&child) {
            Some(msg) => msg,
            None => return Err(Error::UnresolvedType),
        };
        let field = child_message.message_field(&resource.message)?;
        let nested = field.name.join(".", &resource.name_field);
        let allow_child = child_message.bool_field(&Text::from("allow_missing"))?;
        if allow_child {
            let binding = Binding {
                target: Target::ParentOf(item_request_path(items, &nested)),
                patterns: resource.parents(),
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
        }
        Ok(())
    }

    fn check_hoisted(
        &self,
        input: &Message,
        child: &Message,
        name: &[u8],
    ) -> Result<(), Error> {
        if input.named(name).is_some() {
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
        if input.named(b"return_partial_success").is_some() {
            return PartialSuccess::RequestSelected;
        }
        if output.name.is(b"google.longrunning.Operation")
            && self.operation_metadata_has_failed_requests(service, rpc)
        {
            return PartialSuccess::Always;
        }
        PartialSuccess::Never
    }

    fn operation_metadata_has_failed_requests(
        &self,
        service: &Service,
        rpc: &Rpc,
    ) -> bool {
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
    ) -> Result<Vec<Requirement>, Error> {
        let mut out = Vec::new();
        for record in records.iter() {
            out.push(self.read_requirement(input, record, available)?);
        }
        Ok(out)
    }

    fn read_custom(
        &self,
        service: &Service,
        rpc: &Rpc,
        path: Text,
        options: &Record,
        available: &[Resource],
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
        let mut method = Method::residual(
            path,
            rpc,
            Disposition::Requirements,
            MethodEffect::Unknown,
        );
        method.requirements = self.read_requirements_list(input, &records, available)?;
        if all_conditional(&method.requirements) {
            return Err(Error::InvalidMethodShape);
        }
        if options.has_bytes(4) {
            let filter = options.string(4)?;
            if !lower_camel(&filter) {
                return Err(Error::InvalidMethodShape);
            }
            let first = &method.requirements[0];
            if !matches!(first.binding.target, Target::Parent(_) | Target::Root) {
                return Err(Error::InvalidMethodShape);
            }
            let plural = plural_for(available, &first.permission.resource_type)?;
            method.item_filter = Some(Permission {
                key: plural.qualified(&filter),
                resource_type: first.permission.resource_type.clone(),
                operation: filter,
                class: AccessClass::Read,
                explicit_only: false,
            });
        }
        method.batch = match options.integer(5) {
            Some(raw_partial) => Some(read_custom_partial(input, output_msg, rpc, raw_partial)?),
            None => None,
        };
        if rpc.options.number(34) == 1 && has_mutating_requirement(&method.requirements) {
            return Err(Error::InvalidMethodShape);
        }
        method.effect = derive_effect(&method.requirements, rpc.options.number(34) == 1);
        Ok(method)
    }

    fn resolve_requirement_target(
        &self,
        input: &Message,
        service_root: bool,
        target_field: Text,
        stated_type: &Text,
        parent_target: bool,
        resources: &[Resource],
    ) -> Result<(Text, Text), Error> {
        if service_root {
            let resource_type = required_plural_type(resources, stated_type)?;
            Ok((resource_type, Text::from("")))
        } else if !target_field.is_empty() {
            validate_field_path(input, &target_field)?;
            let reference = self.field_reference(input.file, input, &target_field)?;
            let resource_type = if stated_type.is_empty() {
                match reference {
                    Some(found) => found,
                    None => return Err(Error::InvalidReference),
                }
            } else {
                if let Some(found) = reference {
                    if found != *stated_type && !(parent_target && found == *stated_type) {
                        return Err(Error::InvalidReference);
                    }
                }
                required_plural_type(resources, stated_type)?
            };
            Ok((resource_type, target_field))
        } else {
            self.default_target(input, stated_type, resources)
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
        let service_root = option.has_bytes(4);
        let parent_target = option.number(9) != 0;
        if parent_target && (service_root || target_field.is_empty()) {
            return Err(Error::InvalidMethodShape);
        }
        let condition = read_requirement_condition(input, option)?;
        let (resource_type, path) = self.resolve_requirement_target(
            input,
            service_root,
            target_field,
            &stated_type,
            parent_target,
            resources,
        )?;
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
            per_item: false,
            wildcard_variables,
        };
        let plural = plural_for(resources, &resource_type)?;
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
                return Ok((resource_type, field.name.join(".", &resource.name_field)));
            }
            i += 1;
        }
        if !stated_type.is_empty() {
            return Ok((required_plural_type(resources, stated_type)?, Text::from("name")));
        }
        Err(Error::InvalidMethodShape)
    }

    fn field_reference(
        &self,
        file: usize,
        input: &Message,
        path: &Text,
    ) -> Result<Option<Text>, Error> {
        let Some(field) = message_field_at_path(self, input, path) else {
            return Err(Error::InvalidMethodShape);
        };
        self.reference_text(file, field, false)
    }

    fn reference_text(
        &self,
        file: usize,
        field: &Column,
        _parent: bool,
    ) -> Result<Option<Text>, Error> {
        let Some(reference) = self.annotation(
            file,
            &field.options,
            b"google.protobuf.FieldOptions",
            1055,
            b"google.api.ResourceReference",
        )? else {
            return Ok(None);
        };
        let direct = reference.string(1)?;
        let child = reference.string(2)?;
        if !direct.is_empty() && !child.is_empty() {
            return Err(Error::InvalidReference);
        }
        if !direct.is_empty() {
            return Ok(Some(direct));
        }
        Ok(Some(child))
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
        )? else {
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

fn root_only_patterns(resources: &[Resource], name: &Text) -> Result<Vec<Pattern>, Error> {
    let Some(resource) = find_resource(resources, name) else {
        return Err(Error::InvalidReference);
    };
    Ok(resource.parents())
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

fn message_field_at_path<'a>(
    _schema: &Schema,
    input: &'a Message,
    path: &Text,
) -> Option<&'a Column> {
    let parts = path.parts();
    if parts.is_empty() {
        return None;
    }
    let mut i = 0;
    while i < parts.len() {
        if input.named(parts[i].as_bytes()).is_none() {
            return None;
        }
        i += 1;
    }
    input.named(parts[parts.len() - 1].as_bytes())
}

fn validate_field_path(input: &Message, path: &Text) -> Result<(), Error> {
    let parts = path.parts();
    if parts.is_empty() || parts.len() > 32 {
        return Err(Error::InvalidMethodShape);
    }
    Ok(())
}

fn bool_field_path(input: &Message, path: &Text) -> bool {
    let parts = path.parts();
    if parts.is_empty() {
        return false;
    }
    let Some(field) = input.named(parts[parts.len() - 1].as_bytes()) else {
        return false;
    };
    field.kind == 8 && !field.repeated
}

fn bool_field(input: &Message, path: &Text) -> bool {
    bool_field_path(input, path)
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

fn derive_effect(requirements: &[Requirement], no_side_effects: bool) -> MethodEffect {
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
            AccessClass::Create
                | AccessClass::Update
                | AccessClass::Delete
                | AccessClass::Execute
        ) {
            unreadable = true;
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
    let Some(field) = message_field_at_path(schema, input, path) else {
        return Ok(false);
    };
    let Some(reference) = schema.annotation(
        input.file,
        &field.options,
        b"google.protobuf.FieldOptions",
        1055,
        b"google.api.ResourceReference",
    )? else {
        return Ok(false);
    };
    let direct = reference.string(1)?;
    let child = reference.string(2)?;
    Ok(!child.is_empty() && direct.is_empty())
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
    for method in methods {
        if !matches!(method.disposition, Disposition::HandlerPolicy(_)) {
            return false;
        }
    }
    true
}

fn add_key(keys: &mut Vec<Key>, requirement: &Requirement) -> Result<(), Error> {
    let mut i = 0;
    while i < keys.len() {
        if keys[i].permission.key == requirement.permission.key {
            if keys[i].permission.resource_type != requirement.permission.resource_type
                || keys[i].permission.class != requirement.permission.class
                || keys[i].permission.explicit_only != requirement.permission.explicit_only
            {
                return Err(Error::ConflictingPermission);
            }
            merge_patterns(&mut keys[i].patterns, &requirement.binding.patterns)?;
            return Ok(());
        }
        i += 1;
    }
    keys.push(Key {
        permission: requirement.permission.clone(),
        patterns: requirement.binding.patterns.clone(),
    });
    Ok(())
}

fn has_mutating_requirement(requirements: &[Requirement]) -> bool {
    for requirement in requirements.iter() {
        if matches!(
            requirement.permission.class,
            AccessClass::Create
                | AccessClass::Update
                | AccessClass::Delete
                | AccessClass::Execute
        ) {
            return true;
        }
    }
    false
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

fn collect_keys(methods: &[Method]) -> Result<Vec<Key>, Error> {
    let mut keys = Vec::new();
    for method in methods {
        collect_method_keys(&mut keys, &method.requirements)?;
    }
    Ok(keys)
}

fn roster(
    schema: &Schema,
    service: &Service,
    standard_resources: &[Resource],
    available: &[Resource],
    required: bool,
) -> Result<Vec<Method>, Error> {
    if service.methods.len() > 4096 {
        return Err(Error::TooManyMethods);
    }
    let mut methods = Vec::new();
    for rpc in service.methods.iter() {
        methods.push(schema.method(
            service,
            rpc,
            required,
            standard_resources,
            available,
        )?);
    }
    Ok(methods)
}

fn batch_create_target(resource: &Resource, items: &Text) -> Target {
    let parents = resource.parents();
    if is_root_only(&parents) {
        Target::Root
    } else {
        Target::Parent(item_parent_path(items))
    }
}

fn read_custom_partial(
    input: &Message,
    output_msg: &Message,
    rpc: &super::schema::Rpc,
    raw_partial: u64,
) -> Result<Batch, Error> {
    let partial = partial_success_value(raw_partial)?;
    if !matches!(partial, PartialSuccess::Never) {
        let returning_operation = output_msg.name.is(b"google.longrunning.Operation");
        if !returning_operation || rpc.server_streaming {
            return Err(Error::InvalidMethodShape);
        }
    }
    if matches!(partial, PartialSuccess::RequestSelected) {
        if !input.bool_field(&Text::from("return_partial_success"))? {
            return Err(Error::InvalidMethodShape);
        }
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

fn read_requirement_condition(input: &Message, option: &Record) -> Result<Option<Text>, Error> {
    if !option.has_bytes(6) {
        return Ok(None);
    }
    let value = option.string(6)?;
    if value.is_empty() || !bool_field_path(input, &value) {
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

impl Catalog {
    /// Interpret a binary `FileDescriptorSet` with imports. `service` is the
    /// protobuf service's full name, e.g. `widgets.v1.WidgetService`. It is
    /// distinct from the logical service name derived from the descriptors.
    pub fn interpret(descriptors: &[u8], service: &str) -> Result<Self, Error> {
        let schema = Schema::decode(descriptors)?;
        let Some(selected) = schema.service(&Text::from(service)) else {
            return Err(Error::MissingService);
        };
        let options = schema.service_options(selected)?;
        let resources = schema.local_resources(&schema.files[selected.file].package)?;
        let available = schema.available_resources(&resources)?;
        let service = api_name(&resources, options.api)?;
        let methods = roster(
            &schema,
            selected,
            &resources,
            &available,
            options.required,
        )?;
        if service.is_none() && !pure_handler(&methods) {
            return Err(Error::InvalidServiceName);
        }
        let keys = collect_keys(&methods)?;
        Ok(Self {
            service,
            resources,
            methods,
            keys,
            schema,
        })
    }
}
