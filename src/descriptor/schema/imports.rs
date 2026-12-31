//! Which files can use which declarations. Every question is answered from
//! one order in which each file follows the files it imports.

use super::{Error, File, Record, Schema, Table};
use alloc::string::String;
use alloc::vec::Vec;

/// The files of a set by position, once every import is resolved.
pub(super) struct Links {
    /// The files each file imports: those it declares as dependencies, then
    /// those it imports only for options.
    imports: Vec<Vec<usize>>,
    /// Every file, after the files it imports.
    order: Vec<usize>,
}

impl Links {
    pub(super) fn empty() -> Self {
        Self {
            imports: Vec::new(),
            order: Vec::new(),
        }
    }

    /// Descriptor-set order is not authority. What is left without a place in
    /// the order imports a missing file or itself, including for options.
    pub(super) fn resolve(files: &[File], names: &Table) -> Result<Self, Error> {
        let mut imports = Vec::new();
        for file in files {
            let mut found = Vec::new();
            find_all(names, &file.dependencies, &mut found)?;
            find_all(names, &file.option_dependencies, &mut found)?;
            imports.push(found);
        }
        let order = arrange(&imports);
        if order.len() != files.len() {
            return Err(Error::InvalidImport);
        }
        Ok(Self { imports, order })
    }
}

fn find_all(names: &Table, wanted: &[String], found: &mut Vec<usize>) -> Result<(), Error> {
    for name in wanted {
        let Some(file) = names.find(name.as_bytes()) else {
            return Err(Error::InvalidImport);
        };
        found.push(file);
    }
    Ok(())
}

/// The files that import each file, once for every import.
fn importers(imports: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let mut users = Vec::new();
    for _ in imports {
        users.push(Vec::new());
    }
    let mut file = 0;
    while file < imports.len() {
        users = add_importer(users, &imports[file], file);
        file += 1;
    }
    users
}

fn add_importer(mut users: Vec<Vec<usize>>, imports: &[usize], file: usize) -> Vec<Vec<usize>> {
    for &import in imports {
        users[import].push(file);
    }
    users
}

/// Files on their way into an order.
struct Queue {
    /// How many imports of each file are not in the order yet.
    waiting: Vec<usize>,
    order: Vec<usize>,
}

/// Every file whose imports, and theirs in turn, can come before it.
fn arrange(imports: &[Vec<usize>]) -> Vec<usize> {
    let users = importers(imports);
    let mut queue = Queue {
        waiting: Vec::new(),
        order: Vec::new(),
    };
    let mut file = 0;
    while file < imports.len() {
        queue.add(file, imports[file].len());
        file += 1;
    }
    let mut at = 0;
    while at < queue.order.len() {
        let placed = queue.order[at];
        queue.release(&users[placed]);
        at += 1;
    }
    queue.order
}

impl Queue {
    fn add(&mut self, file: usize, imports: usize) {
        self.waiting.push(imports);
        if imports == 0 {
            self.order.push(file);
        }
    }

    /// One import of each of these files has found its place.
    fn release(&mut self, users: &[usize]) {
        for &user in users {
            self.waiting[user] -= 1;
            if self.waiting[user] == 0 {
                self.order.push(user);
            }
        }
    }
}

fn marked(files: &[usize], marks: &[bool]) -> bool {
    for &file in files {
        if marks[file] {
            return true;
        }
    }
    false
}

/// Whether a marked file is at any of these positions among the imports.
fn picked(imports: &[usize], positions: &[usize], marks: &[bool]) -> bool {
    for &position in positions {
        if marks[imports[position]] {
            return true;
        }
    }
    false
}

impl Schema {
    /// The files a file imports, with or without those only for options.
    fn imports(&self, file: usize, options: bool) -> &[usize] {
        let imports = &self.links.imports[file];
        if options {
            return imports;
        }
        let (declared, _) = imports.split_at(self.files[file].dependencies.len());
        declared
    }

    /// Whether a file passes on what a marked file declares.
    fn republishes(&self, file: usize, marks: &[bool]) -> bool {
        let public = &self.files[file].public_dependencies;
        picked(&self.links.imports[file], public, marks)
    }

    /// The files that can use what the marked files declare. Visibility is not
    /// transitive through a private import. Files imported only for options
    /// can supply extensions, not application field types.
    pub(in crate::descriptor) fn users(&self, declaring: Vec<bool>, options: bool) -> Vec<bool> {
        let mut supplies = declaring;
        for &file in self.links.order.iter() {
            if self.republishes(file, &supplies) {
                supplies[file] = true;
            }
        }
        // A file that republishes a declaration imports it too.
        let mut users = Vec::new();
        let mut file = 0;
        while file < self.files.len() {
            users.push(supplies[file] || marked(self.imports(file, options), &supplies));
            file += 1;
        }
        users
    }

    /// No file, or the one at a position.
    pub(in crate::descriptor) fn only(&self, wanted: Option<usize>) -> Vec<bool> {
        let mut marks = Vec::new();
        let mut file = 0;
        while file < self.files.len() {
            marks.push(false);
            file += 1;
        }
        if let Some(file) = wanted {
            marks[file] = true;
        }
        marks
    }

    /// The files that can set a singular message option. The wire number alone
    /// does not identify it: exactly one declaration may claim the number on
    /// that extendee, and it must have the expected payload.
    pub(in crate::descriptor) fn annotators(
        &self,
        target: &str,
        number: u32,
        message: &str,
    ) -> Vec<bool> {
        let mut declared = None;
        for extension in self.extensions.iter() {
            if extension.field.number == number && extension.target == target {
                if declared.is_some() || !extension.describes(number, target, message, false) {
                    return self.only(None);
                }
                declared = Some(extension.file);
            }
        }
        if self.message(message).is_none() {
            return self.only(None);
        }
        self.users(self.only(declared), true)
    }

    /// The files that can see any declaration of this option.
    pub(in crate::descriptor) fn describers(
        &self,
        target: &str,
        number: u32,
        message: &str,
        repeated: bool,
    ) -> Vec<bool> {
        let mut declaring = self.only(None);
        for extension in self.extensions.iter() {
            if extension.describes(number, target, message, repeated) {
                declaring[extension.file] = true;
            }
        }
        self.users(declaring, true)
    }
}

/// The value of an option, in a file that must be able to set it.
pub(in crate::descriptor) fn annotation(
    file: usize,
    options: &Record,
    number: u32,
    annotators: &[bool],
) -> Result<Option<Record>, Error> {
    let Some(value) = options.option(number)? else {
        return Ok(None);
    };
    if !annotators[file] {
        return Err(Error::InvalidExtension);
    }
    Ok(Some(value))
}
