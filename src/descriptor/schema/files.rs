use super::fields::Features;
use super::{
    Error, File, Record, Rpc, Schema, Service, Text, contains, identifier, local, type_name,
};
use crate::wire::{self, Value};

fn revision(r: &Record) -> Result<bool, Error> {
    let syntax = r.string(12)?;
    let edition = r.integer(14);
    if syntax.is(b"proto2")
        || (syntax.is_empty() && edition.is_none())
        || matches!(edition, Some(900 | 998))
    {
        return Err(Error::UnsupportedProto2);
    }
    if syntax.is(b"proto3") && edition.is_none() {
        return Ok(true);
    }
    // The released Editions in descriptor.proto at protoc 37.0.
    if syntax.is(b"editions") && matches!(edition, Some(1000..=1002)) {
        return Ok(false);
    }
    Err(Error::UnsupportedEdition)
}

fn index(n: u64, count: usize) -> Result<usize, Error> {
    if n >= count as u64 {
        return Err(Error::InvalidImport);
    }
    Ok(n as usize)
}

fn unpack(input: &[u8], count: usize, indices: &mut Vec<usize>) -> Result<(), Error> {
    let mut position = 0;
    while position < input.len() {
        let (_, rest) = input.split_at(position);
        let Ok((width, value)) = wire::varint(rest) else {
            return Err(Error::InvalidImport);
        };
        indices.push(index(value, count)?);
        position += width;
    }
    Ok(())
}

fn import_indices(r: &Record, tag: u32, count: usize) -> Result<Vec<usize>, Error> {
    let mut indices = Vec::new();
    for field in r.fields.iter() {
        if field.number == tag {
            match &field.value {
                Value::Varint(n) => indices.push(index(*n, count)?),
                Value::Bytes(bytes) => unpack(bytes, count, &mut indices)?,
                _ => {}
            }
        }
    }
    Ok(indices)
}

impl File {
    fn read(r: &Record) -> Result<Self, Error> {
        let name = r.string(1)?;
        let package = r.string(2)?;
        if name.is_empty() || (!package.is_empty() && !identifier(&package, true)) {
            return Err(Error::InvalidIdentifier);
        }
        let dependencies = r.strings(3)?;
        let public_dependencies = import_indices(r, 10, dependencies.len())?;
        import_indices(r, 11, dependencies.len())?;
        Ok(Self {
            name,
            package,
            dependencies,
            public_dependencies,
            option_dependencies: r.strings(15)?,
            options: r.merged(8)?,
        })
    }

    fn check_metamodel(&self, record: &Record) -> Result<(), Error> {
        if !self.package.is(b"google.protobuf")
            || !self.dependencies.is_empty()
            || !self.option_dependencies.is_empty()
            || record.has_bytes(6)
            || record.has_bytes(7)
        {
            return Err(Error::InvalidMetamodel);
        }
        let mut names = Vec::new();
        for message in record.messages(4)?.iter() {
            let name = local(message)?;
            if contains(&names, &name) {
                return Err(Error::InvalidMetamodel);
            }
            names.push(name);
        }
        check_metamodel_names(&names)
    }

    fn ready(&self, resolved: &[Text]) -> bool {
        resolved_all(&self.dependencies, resolved)
            && resolved_all(&self.option_dependencies, resolved)
    }
}

fn resolved_all(dependencies: &[Text], resolved: &[Text]) -> bool {
    for dependency in dependencies {
        if !contains(resolved, dependency) {
            return false;
        }
    }
    true
}

fn check_metamodel_names(names: &[Text]) -> Result<(), Error> {
    if !contains(names, &Text::from("FileDescriptorSet"))
        || !contains(names, &Text::from("FileDescriptorProto"))
        || !contains(names, &Text::from("DescriptorProto"))
        || !contains(names, &Text::from("FieldDescriptorProto"))
        || !contains(names, &Text::from("FeatureSet"))
        || !contains(names, &Text::from("FileOptions"))
        || !contains(names, &Text::from("MessageOptions"))
        || !contains(names, &Text::from("FieldOptions"))
        || !contains(names, &Text::from("OneofOptions"))
        || !contains(names, &Text::from("EnumOptions"))
        || !contains(names, &Text::from("EnumValueOptions"))
        || !contains(names, &Text::from("ServiceOptions"))
        || !contains(names, &Text::from("MethodOptions"))
    {
        return Err(Error::InvalidMetamodel);
    }
    Ok(())
}

fn methods(record: &Record) -> Result<Vec<Rpc>, Error> {
    let mut methods = Vec::new();
    let mut names = Vec::new();
    for m in record.messages(2)?.iter() {
        let name = local(m)?;
        if contains(&names, &name) {
            return Err(Error::DuplicateSymbol);
        }
        names.push(name.clone());
        methods.push(Rpc {
            name,
            input: type_name(m, 2)?,
            output: type_name(m, 3)?,
            client_streaming: m.number(5) != 0,
            server_streaming: m.number(6) != 0,
            options: m.merged(4)?,
        });
    }
    Ok(methods)
}

impl Schema {
    pub(super) fn read_file(&mut self, bytes: &[u8]) -> Result<(), Error> {
        let r = Record::parse(bytes)?;
        let file = File::read(&r)?;
        if self.file(&file.name).is_some() {
            return Err(Error::InvalidImport);
        }
        // descriptor.proto is the metamodel. Never install any of its
        // declarations in the namespace used by application type lookup.
        if file.name.is(b"google/protobuf/descriptor.proto") {
            file.check_metamodel(&r)?;
        } else {
            let proto3 = revision(&r)?;
            let base = Features::file(&file.options, proto3)?;
            let id = self.files.len();
            self.read_types(id, &file.package, &r, base, proto3)?;
            self.read_services(id, &file.package, &r)?;
        }
        self.files.push(file);
        Ok(())
    }

    fn read_services(&mut self, file: usize, package: &Text, r: &Record) -> Result<(), Error> {
        for service in r.messages(6)?.iter() {
            let name = package.qualified(&local(service)?);
            self.check_symbol(&name)?;
            self.services.push(Service {
                file,
                name,
                methods: methods(service)?,
                options: service.merged(3)?,
            });
        }
        Ok(())
    }

    fn resolve_ready(&self, resolved: &mut Vec<Text>) {
        for file in self.files.iter() {
            if !contains(resolved, &file.name) && file.ready(resolved) {
                resolved.push(file.name.clone());
            }
        }
    }

    pub(super) fn check_imports(&self) -> Result<(), Error> {
        // Descriptor-set order is not authority. A stalled pass identifies
        // a missing dependency or a cycle, including in option imports.
        let mut resolved = Vec::new();
        let mut count = 0;
        while count < self.files.len() {
            self.resolve_ready(&mut resolved);
            if resolved.len() == count {
                return Err(Error::InvalidImport);
            }
            count = resolved.len();
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn real_files_with_their_extension_definitions() {
        let schema = Schema::decode(include_bytes!("../../../tests/fixtures/get.pb")).unwrap();
        let service = schema
            .service(&Text::from("widgets.v1.WidgetService"))
            .unwrap();
        assert_eq!(service.methods.len(), 1);
        assert!(service.methods[0].name.is(b"GetWidget"));
        let request = schema
            .message(&Text::from("widgets.v1.GetWidgetRequest"))
            .unwrap();
        assert!(request.field(1).unwrap().name.is(b"name"));
        assert!(
            schema
                .message(&Text::from("google.protobuf.FieldOptions"))
                .is_none()
        );
        let extension = schema
            .extensions
            .iter()
            .find(|e| e.field.number == 51001)
            .unwrap();
        assert!(extension.target.is(b"google.protobuf.MethodOptions"));
        assert!(extension.field.name.is(b"method"));
    }

    #[test]
    fn reject_legacy_default_and_truncated_nested_message() {
        assert_eq!(
            Schema::decode(&[10, 3, 10, 1, b'x']).err(),
            Some(Error::UnsupportedProto2)
        );
        assert_eq!(
            Schema::decode(&[10, 2, 10, 1]).err(),
            Some(Error::MalformedDescriptor)
        );
    }
}
