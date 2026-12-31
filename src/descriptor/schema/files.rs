use super::fields::{Features, Revision};
use super::{Error, File, Record, Rpc, Schema, Service, Table};
use super::{add_name, identifier, local, type_name};
use crate::wire::{self, Value};
use alloc::string::String;
use alloc::vec::Vec;

fn revision(r: &Record) -> Result<Revision, Error> {
    let syntax = r.string(12)?;
    match r.integer(14) {
        None => {
            if syntax.is_empty() || syntax.as_str() == "proto2" {
                Ok(Revision::Proto2)
            } else if syntax.as_str() == "proto3" {
                Ok(Revision::Proto3)
            } else {
                Err(Error::UnsupportedEdition)
            }
        }
        // The released Editions in descriptor.proto at protoc 37.0.
        Some(1000..=1002) if syntax.as_str() == "editions" => Ok(Revision::Edition),
        Some(_) => Err(Error::UnsupportedEdition),
    }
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
        if !matches!(self.package.as_str(), "google.protobuf")
            || !self.dependencies.is_empty()
            || !self.option_dependencies.is_empty()
            || record.has_bytes(6)
            || record.has_bytes(7)
        {
            return Err(Error::InvalidMetamodel);
        }
        let mut names = Table::new();
        for message in record.messages(4)?.iter() {
            add_name(&mut names, &local(message)?, Error::InvalidMetamodel)?;
        }
        if !describes_descriptors(&names) {
            return Err(Error::InvalidMetamodel);
        }
        Ok(())
    }
}

fn describes_descriptors(names: &Table) -> bool {
    names.find(b"FileDescriptorSet").is_some()
        && names.find(b"FileDescriptorProto").is_some()
        && names.find(b"DescriptorProto").is_some()
        && names.find(b"FieldDescriptorProto").is_some()
        && names.find(b"FeatureSet").is_some()
        && names.find(b"FileOptions").is_some()
        && names.find(b"MessageOptions").is_some()
        && names.find(b"FieldOptions").is_some()
        && names.find(b"OneofOptions").is_some()
        && names.find(b"EnumOptions").is_some()
        && names.find(b"EnumValueOptions").is_some()
        && names.find(b"ServiceOptions").is_some()
        && names.find(b"MethodOptions").is_some()
}

fn methods(record: &Record) -> Result<Vec<Rpc>, Error> {
    let mut methods = Vec::new();
    let mut names = Table::new();
    for m in record.messages(2)?.iter() {
        let name = local(m)?;
        add_name(&mut names, &name, Error::DuplicateSymbol)?;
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
    pub(in crate::descriptor) fn read_file(&mut self, bytes: &[u8]) -> Result<(), Error> {
        let r = Record::parse(bytes)?;
        let file = File::read(&r)?;
        // descriptor.proto is the metamodel. Never install any of its
        // declarations in the namespace used by application type lookup.
        if matches!(file.name.as_str(), "google/protobuf/descriptor.proto") {
            file.check_metamodel(&r)?;
        } else {
            let revision = revision(&r)?;
            let base = Features::file(&file.options, revision)?;
            let proto3 = matches!(revision, Revision::Proto3);
            let id = self.files.len();
            self.read_types(id, &file.package, &r, base, proto3)?;
            self.read_services(id, &file.package, &r)?;
        }
        self.files.push(file);
        Ok(())
    }

    fn read_services(&mut self, file: usize, package: &String, r: &Record) -> Result<(), Error> {
        for service in r.messages(6)?.iter() {
            let name = super::super::qualified(package, &local(service)?);
            self.services.push(Service {
                file,
                name,
                methods: methods(service)?,
                options: service.merged(3)?,
            });
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn real_files_with_their_extension_definitions() {
        let schema = Schema::decode(
            include_bytes!("../../../tests/fixtures/get.pb"),
            crate::descriptor::AuthzExtensions::REFERENCE,
        )
        .unwrap();
        let service = schema
            .service(&String::from("widgets.v1.WidgetService"))
            .unwrap();
        assert_eq!(service.methods.len(), 1);
        assert!(service.methods[0].name.as_str() == "GetWidget");
        let request = schema
            .message(&String::from("widgets.v1.GetWidgetRequest"))
            .unwrap();
        assert!(request.field(1).unwrap().name.as_str() == "name");
        assert!(
            schema
                .message(&String::from("google.protobuf.FieldOptions"))
                .is_none()
        );
        let extension = schema
            .extensions
            .iter()
            .find(|e| e.field.number == 51001)
            .unwrap();
        assert!(extension.target.as_str() == "google.protobuf.MethodOptions");
        assert!(extension.field.name.as_str() == "method");
    }

    #[test]
    fn a_file_without_a_syntax_is_proto2() {
        let decode =
            |set: &[u8]| Schema::decode(set, crate::descriptor::AuthzExtensions::REFERENCE);
        assert!(decode(&[10, 3, 10, 1, b'x']).is_ok());
        let unknown = decode(&[10, 6, 10, 1, b'x', 98, 1, b'y']);
        assert_eq!(unknown.err(), Some(Error::UnsupportedEdition));
        let truncated = decode(&[10, 2, 10, 1]);
        assert_eq!(truncated.err(), Some(Error::MalformedDescriptor));
    }
}
