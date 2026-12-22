use super::{Error, File, Record, Schema};
use alloc::string::String;
use alloc::vec::Vec;

impl File {
    fn direct_imports(&self, options: bool) -> Vec<String> {
        let mut names = self.dependencies.clone();
        if options {
            names.extend_from_slice(&self.option_dependencies);
        }
        names
    }
}

impl Schema {
    fn public_imports(&self, name: &String, seen: &mut Vec<String>) -> Result<(), Error> {
        let Some(file) = self.file(name) else {
            return Err(Error::InvalidImport);
        };
        for &idx in file.public_dependencies.iter() {
            let dependency = &file.dependencies[idx];
            if !seen.contains(dependency) {
                seen.push(dependency.clone());
            }
        }
        Ok(())
    }

    /// Visibility is not transitive through a private import. Files imported
    /// only for options can supply extensions, not application field types.
    pub(in crate::descriptor) fn visible(
        &self,
        file: usize,
        options: bool,
    ) -> Result<Vec<String>, Error> {
        let owner = &self.files[file];
        let mut names = owner.direct_imports(options);
        let mut i = 0;
        while i < names.len() {
            let name = names[i].clone();
            self.public_imports(&name, &mut names)?;
            i += 1;
        }
        names.push(owner.name.clone());
        Ok(names)
    }

    /// The wire number alone does not identify a custom option. Resolve it
    /// against its extendee, declaration, import path and payload type.
    pub(in crate::descriptor) fn annotation(
        &self,
        file: usize,
        options: &Record,
        target: &[u8],
        number: u32,
        message: &[u8],
    ) -> Result<Option<Record>, Error> {
        let Some(value) = options.option(number)? else {
            return Ok(None);
        };
        let visible = self.visible(file, true)?;
        let mut found = false;
        for extension in self.extensions.iter() {
            let field = &extension.field;
            if field.number == number && crate::name::equal(extension.target.as_bytes(), target) {
                let Some(name) = &field.type_name else {
                    return Err(Error::InvalidExtension);
                };
                if found
                    || field.repeated
                    || field.kind != 11
                    || !crate::name::equal(name.as_bytes(), message)
                    || self.message(name).is_none()
                    || !visible.contains(&self.files[extension.file].name)
                {
                    return Err(Error::InvalidExtension);
                }
                found = true;
            }
        }
        if !found {
            return Err(Error::InvalidExtension);
        }
        Ok(Some(value))
    }
}
