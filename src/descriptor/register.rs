//! Registration starts with wire declarations, not caller-provided keys.

use super::geometry::service_name;
use super::record::Record;
use super::schema::{Column, Message, Rpc, Schema, Service};
use super::{
    AccessClass, Address, Binding, Catalog, Disposition, Key, Method, MethodEffect, Permission,
    RegistrationError as Error, Requirement, Resource, Standard, Target,
};
use crate::Text;

struct ServiceOptions {
    api: Text,
    required: bool,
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
        match option {
            None => Ok(ServiceOptions {
                api: Text::from(""),
                required: false,
            }),
            Some(value) => {
                if value.has_bytes(3) {
                    return Err(Error::InvalidReference);
                }
                Ok(ServiceOptions {
                    api: value.string(1)?,
                    required: value.number(2) != 0,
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

    fn method(
        &self,
        service: &Service,
        rpc: &Rpc,
        required: bool,
        resources: &[Resource],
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
        let handler = options.string(2)?;
        if options.has_bytes(3) || options.has_bytes(4) || options.integer(5).is_some() {
            return Err(Error::AmbiguousDeclaration);
        }
        if options.has_bytes(1) {
            if options.has_bytes(2) || rpc.client_streaming || rpc.server_streaming {
                return Err(Error::InvalidMethodShape);
            }
            let derived = options.merged(1)?;
            return self.read_method(service, rpc, path, &derived, resources);
        }
        if handler.is_empty() {
            return Err(Error::AmbiguousDeclaration);
        }
        let effect = if rpc.options.number(34) == 1 {
            MethodEffect::ReadOnly
        } else {
            MethodEffect::Unknown
        };
        Ok(Method::residual(
            path,
            rpc,
            Disposition::HandlerPolicy(handler),
            effect,
        ))
    }

    fn read_method(
        &self,
        service: &Service,
        rpc: &Rpc,
        path: Text,
        option: &Record,
        resources: &[Resource],
    ) -> Result<Method, Error> {
        let package = &self.files[service.file].package;
        let request = rpc.name.join("", &Text::from("Request"));
        if rpc.input != package.qualified(&request) {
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
        validate_wildcards(resource, &wildcard_variables)?;
        let (verb, target, patterns) = match operation {
            Standard::Get => {
                if rpc.output != resource.message {
                    return Err(Error::InvalidMethodShape);
                }
                let name = Text::from("name");
                let field = input.string_field(&name)?;
                self.reference(input.file, field, &resource.resource_type, false)?;
                (
                    Text::from("get"),
                    Target::Resource(name),
                    resource.patterns.clone(),
                )
            }
            Standard::List => {
                let response = rpc.name.join("", &Text::from("Response"));
                if rpc.output != package.qualified(&response) || !output.lists(&resource.message) {
                    return Err(Error::InvalidMethodShape);
                }
                let parent = Text::from("parent");
                let patterns = resource.parents();
                let target = if input.named(b"parent").is_some() {
                    let field = input.string_field(&parent)?;
                    self.reference(input.file, field, &resource.resource_type, true)?;
                    Target::Parent(parent)
                } else if patterns.len() == 1 && patterns[0].atoms.is_empty() {
                    Target::Root
                } else {
                    return Err(Error::InvalidMethodShape);
                };
                (Text::from("list"), target, patterns)
            }
            _ => return Err(Error::InvalidMethodShape),
        };
        let binding = Binding {
            target,
            patterns,
            per_item: false,
            wildcard_variables,
        };
        let permission = Permission {
            key: resource.plural.qualified(&verb),
            resource_type: resource.resource_type.clone(),
            operation: verb,
            class: AccessClass::Read,
            explicit_only: false,
        };
        let mut method =
            Method::residual(path, rpc, Disposition::Requirements, MethodEffect::ReadOnly);
        method.address = Some(Address {
            operation,
            resource_type: resource.resource_type.clone(),
            binding: binding.clone(),
        });
        method.requirements.push(Requirement {
            permission,
            binding,
            condition: None,
        });
        Ok(method)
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

fn validate_wildcards(resource: &Resource, variables: &[Text]) -> Result<(), Error> {
    for variable in variables {
        if !resource.allows_wildcard(variable) {
            return Err(Error::InvalidWildcard);
        }
    }
    Ok(())
}

fn read_shape(rpc: &Rpc, resources: &[Resource]) -> Result<(usize, Standard), Error> {
    let mut index = 0;
    for resource in resources {
        if rpc.name == Text::from("Get").join("", &resource.noun) {
            return Ok((index, Standard::Get));
        }
        if rpc.name == Text::from("List").join("", &resource.plural.title()) {
            return Ok((index, Standard::List));
        }
        index += 1;
    }
    Err(Error::InvalidMethodShape)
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
    for existing in keys.iter() {
        if existing.permission.key == requirement.permission.key {
            if existing.permission.resource_type != requirement.permission.resource_type
                || existing.permission.class != requirement.permission.class
                || existing.permission.explicit_only != requirement.permission.explicit_only
            {
                return Err(Error::ConflictingPermission);
            }
            return Ok(());
        }
    }
    keys.push(Key {
        permission: requirement.permission.clone(),
        patterns: requirement.binding.patterns.clone(),
    });
    Ok(())
}

fn collect_keys(methods: &[Method]) -> Result<Vec<Key>, Error> {
    let mut keys = Vec::new();
    for method in methods {
        add_requirements(&mut keys, method)?;
    }
    Ok(keys)
}

fn add_requirements(keys: &mut Vec<Key>, method: &Method) -> Result<(), Error> {
    for requirement in method.requirements.iter() {
        add_key(keys, requirement)?;
    }
    Ok(())
}

fn roster(
    schema: &Schema,
    service: &Service,
    resources: &[Resource],
    required: bool,
) -> Result<Vec<Method>, Error> {
    if service.methods.len() > 4096 {
        return Err(Error::TooManyMethods);
    }
    let mut methods = Vec::new();
    for rpc in service.methods.iter() {
        methods.push(schema.method(service, rpc, required, resources)?);
    }
    Ok(methods)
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
        let service = api_name(&resources, options.api)?;
        let methods = roster(&schema, selected, &resources, options.required)?;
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
