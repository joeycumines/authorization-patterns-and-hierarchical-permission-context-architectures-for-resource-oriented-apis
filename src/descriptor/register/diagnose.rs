//! Say what is wrong with descriptors, and where. Interpretation decides
//! whether anything is. Only after it has refused does this look again, with
//! the same checks, for every fault of the first step that fails.

use super::*;
use crate::descriptor::AuthzExtensions;
use core::fmt;

/// Far more than anyone reads. It bounds the work on hostile input.
const MAX_DIAGNOSTICS: usize = 1_000;

/// `FileDescriptorProto`, `DescriptorProto` and `ServiceDescriptorProto`
/// number what a source path goes through.
const MESSAGE: i32 = 4;
const NESTED: i32 = 3;
const SERVICE: i32 = 6;
/// The fields of a message, and the methods of a service.
const MEMBER: i32 = 2;
/// The options of each of them.
const MESSAGE_OPTIONS: i32 = 7;
const SERVICE_OPTIONS: i32 = 3;
const METHOD_OPTIONS: i32 = 4;
const FIELD_OPTIONS: i32 = 8;
const RESOURCE: u32 = 1053;
const IMPORTED: i32 = 3;

/// A place in the source of a descriptor set. `SourceCodeInfo` has its lines
/// and columns, if the set was built with them.
#[derive(Clone)]
pub struct Place {
    /// The name of the file. Empty if no one file is at fault.
    pub file: String,
    /// `SourceCodeInfo.Location.path`. Empty for the whole file.
    pub path: Vec<i32>,
}

impl PartialEq for Place {
    fn eq(&self, other: &Self) -> bool {
        if self.file != other.file || self.path.len() != other.path.len() {
            return false;
        }
        let mut i = 0;
        while i < self.path.len() {
            if self.path[i] != other.path[i] {
                return false;
            }
            i += 1;
        }
        true
    }
}

impl Eq for Place {}

/// One thing that is wrong with a descriptor set.
#[derive(Clone, PartialEq, Eq)]
pub struct Diagnostic {
    pub error: Error,
    pub place: Place,
}

impl fmt::Display for Diagnostic {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if !self.place.file.is_empty() {
            f.write_str(&self.place.file)?;
            f.write_str(": ")?;
        }
        self.error.fmt(f)
    }
}

impl fmt::Debug for Diagnostic {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

impl core::error::Error for Diagnostic {}

fn nowhere() -> Place {
    Place {
        file: String::new(),
        path: Vec::new(),
    }
}

fn is_full(found: &[Diagnostic]) -> bool {
    found.len() >= MAX_DIAGNOSTICS
}

fn add(found: &mut Vec<Diagnostic>, error: Error, place: Place) {
    if is_full(found) {
        return;
    }
    for known in found.iter() {
        if known.error == error && known.place == place {
            return;
        }
    }
    found.push(Diagnostic { error, place });
}

fn mentions(found: &[Diagnostic], error: Error) -> bool {
    for known in found {
        if known.error == error {
            return true;
        }
    }
    false
}

/// The name that a nested name is in, or none for a top-level one.
fn parent(name: &str) -> &str {
    let bytes = name.as_bytes();
    let mut i = bytes.len();
    while i > 0 {
        i -= 1;
        if bytes[i] == b'.' {
            let (parent, _) = name.split_at(i);
            return parent;
        }
    }
    ""
}

/// Where each message and each service is among those declared beside it.
pub(super) struct Places {
    messages: Vec<usize>,
    services: Vec<usize>,
}

fn zeros(count: usize) -> Vec<usize> {
    let mut zeros = Vec::new();
    let mut i = 0;
    while i < count {
        zeros.push(0);
        i += 1;
    }
    zeros
}

/// Counts one more, and gives the count before.
fn next(counts: &mut Vec<usize>, index: usize) -> usize {
    let position = counts[index];
    counts[index] = position + 1;
    position
}

impl Places {
    pub(super) fn of(schema: &Schema) -> Self {
        let mut top = zeros(schema.files.len());
        let mut nested = zeros(schema.messages.len());
        let mut messages = Vec::new();
        let mut i = 0;
        while i < schema.messages.len() {
            messages.push(match schema.outer(i) {
                Some(outer) => next(&mut nested, outer),
                None => next(&mut top, schema.messages[i].file),
            });
            i += 1;
        }
        let mut top = zeros(schema.files.len());
        let mut services = Vec::new();
        let mut i = 0;
        while i < schema.services.len() {
            services.push(next(&mut top, schema.services[i].file));
            i += 1;
        }
        Self { messages, services }
    }
}

impl Schema {
    /// The message that this one is nested in. A file lists it earlier.
    fn outer(&self, message: usize) -> Option<usize> {
        match self.message_index(parent(&self.messages[message].name)) {
            Some(outer)
                if outer < message && self.messages[outer].file == self.messages[message].file =>
            {
                Some(outer)
            }
            _ => None,
        }
    }

    fn message_place(&self, places: &Places, message: usize) -> Place {
        // From the inside out, and turned round at the end.
        let mut steps = Vec::new();
        let mut at = message;
        while let Some(outer) = self.outer(at) {
            steps.push(places.messages[at] as i32);
            steps.push(NESTED);
            at = outer;
        }
        steps.push(places.messages[at] as i32);
        steps.push(MESSAGE);
        let mut path = Vec::new();
        let mut i = steps.len();
        while i > 0 {
            i -= 1;
            path.push(steps[i]);
        }
        Place {
            file: self.files[self.messages[message].file].name.clone(),
            path,
        }
    }

    fn service_place(&self, places: &Places, service: usize) -> Place {
        let mut path = Vec::new();
        path.push(SERVICE);
        path.push(places.services[service] as i32);
        Place {
            file: self.files[self.services[service].file].name.clone(),
            path,
        }
    }

    /// The service's own declaration, or the service if it has none.
    fn declaration_place(&self, places: &Places, service: usize) -> Place {
        let place = self.service_place(places, service);
        if !self.services[service].options.has_bytes(self.tags.service) {
            return place;
        }
        option_of(place, SERVICE_OPTIONS, self.tags.service)
    }

    pub(super) fn rpc_place(&self, places: &Places, service: usize, rpc: usize) -> Place {
        let place = member_of(self.service_place(places, service), rpc);
        if !self.services[service].methods[rpc]
            .options
            .has_bytes(self.tags.method)
        {
            return place;
        }
        option_of(place, METHOD_OPTIONS, self.tags.method)
    }

    pub(super) fn field_place(&self, places: &Places, message: usize, field: usize) -> Place {
        let place = member_of(self.message_place(places, message), field);
        match self.tags.field {
            Some(tag) if self.messages[message].fields[field].options.has_bytes(tag) => {
                option_of(place, FIELD_OPTIONS, tag)
            }
            _ => place,
        }
    }
}

fn member_of(mut place: Place, position: usize) -> Place {
    place.path.push(MEMBER);
    place.path.push(position as i32);
    place
}

fn option_of(mut place: Place, options: i32, tag: u32) -> Place {
    place.path.push(options);
    place.path.push(tag as i32);
    place
}

pub(super) fn everywhere(error: Error) -> Vec<Diagnostic> {
    let mut found = Vec::new();
    add(&mut found, error, nowhere());
    found
}

/// The files that cannot be read even alone, or else the error of the set.
pub(super) fn unreadable(
    descriptors: &[u8],
    tags: AuthzExtensions,
    error: Error,
) -> Vec<Diagnostic> {
    let mut found = Vec::new();
    let Ok(set) = Record::parse(descriptors) else {
        return everywhere(error);
    };
    for field in set.fields.iter() {
        if field.payload(1)
            && let Ok(bytes) = crate::descriptor::record::bytes(field)
            && let Err(error) = Schema::empty(tags).read_file(bytes)
        {
            add(&mut found, error, file_place(bytes));
        }
    }
    if found.is_empty() {
        return everywhere(error);
    }
    found
}

fn file_place(bytes: &[u8]) -> Place {
    let mut place = nowhere();
    if let Ok(record) = Record::parse(bytes)
        && let Ok(name) = record.string(1)
    {
        place.file = name;
    }
    place
}

fn explain(
    descriptors: &[u8],
    service: &str,
    extensions: AuthzExtensions,
    error: Error,
) -> Vec<Diagnostic> {
    let Ok(mut schema) = Schema::decode(descriptors, extensions) else {
        return unreadable(descriptors, extensions, error);
    };
    let Some(selected) = schema.service_index(service) else {
        return everywhere(error);
    };
    if let Err(_) = schema.configure() {
        return everywhere(error);
    }
    let places = Places::of(&schema);
    let mut found = Vec::new();
    find_faults(&schema, &places, selected, &mut found);
    // Some faults are of the API as a whole.
    if !mentions(&found, error) {
        add(
            &mut found,
            error,
            schema.declaration_place(&places, selected),
        );
    }
    found
}

/// The steps of [`Catalog::read`], up to the first that finds something.
fn find_faults(schema: &Schema, places: &Places, selected: usize, found: &mut Vec<Diagnostic>) {
    blame_service(schema, places, selected, found);
    let service = &schema.services[selected];
    let package = &schema.files[service.file].package;
    let (Ok(options), Ok(resources)) = (
        schema.service_options(service),
        schema.local_resources(package),
    ) else {
        return;
    };
    let Ok(logical) = api_name(&resources, options.api.clone()) else {
        return;
    };
    let selection = (selected, options, package.clone(), resources);
    let members = find_members(schema, places, selection, &logical, found);
    if !found.is_empty() {
        return;
    }
    let Ok(resources) = combine_resources(&members) else {
        return;
    };
    let Ok(available) = schema.available_resources(&resources) else {
        return;
    };
    blame_guards(schema, places, &available.resources, found);
    if !found.is_empty() {
        return;
    }
    let api = Roster {
        resources,
        available,
        logical,
    };
    let (methods, origins) = read_methods(schema, places, &members, &api, found);
    if found.is_empty() {
        blame_uses(&api, &methods, &origins, found);
    }
}

/// What the methods of an API are read against.
struct Roster {
    resources: Vec<Resource>,
    available: Available,
    logical: Option<String>,
}

/// What is wrong with a service's own declaration and its package's types.
fn blame_service(schema: &Schema, places: &Places, service: usize, found: &mut Vec<Diagnostic>) {
    if let Err(error) = schema.service_options(&schema.services[service]) {
        add(found, error, schema.declaration_place(places, service));
    }
    let mut known = Vec::new();
    let mut i = 0;
    while i < schema.messages.len() && known.len() < MAX_RESOURCES && !is_full(found) {
        if share_package(
            schema,
            schema.messages[i].file,
            schema.services[service].file,
        ) {
            blame_type(schema, places, i, &mut known, found);
        }
        i += 1;
    }
}

fn share_package(schema: &Schema, one: usize, other: usize) -> bool {
    schema.files[one].package == schema.files[other].package
}

fn blame_type(
    schema: &Schema,
    places: &Places,
    message: usize,
    known: &mut Vec<Resource>,
    found: &mut Vec<Diagnostic>,
) {
    match read_resource(schema, &schema.messages[message], known) {
        Ok(Some(resource)) => known.push(resource),
        Ok(None) => {}
        Err(error) => {
            let place = schema.message_place(places, message);
            add(found, error, option_of(place, MESSAGE_OPTIONS, RESOURCE));
        }
    }
}

fn read_resource(
    schema: &Schema,
    message: &Message,
    known: &[Resource],
) -> Result<Option<Resource>, Error> {
    let option = annotation(
        message.file,
        &message.options,
        RESOURCE,
        &schema.annotators.resource,
    )?;
    let Some(option) = option else {
        return Ok(None);
    };
    let resource = Resource::read(&message.name, &option)?;
    message.string_field(&resource.name_field)?;
    resource.check_distinct(known)?;
    Ok(Some(resource))
}

fn find_members(
    schema: &Schema,
    places: &Places,
    selection: Member,
    logical: &Option<String>,
    found: &mut Vec<Diagnostic>,
) -> Vec<Member> {
    let selected = selection.0;
    let package = selection.2.clone();
    let resources = selection.3.clone();
    let mut members = Vec::new();
    members.push(selection);
    let Some(target) = logical else {
        return members;
    };
    let mut i = 0;
    while i < schema.services.len() {
        if i != selected
            && let Err(error) =
                push_sibling_member(schema, i, &package, &resources, target, &mut members)
        {
            let before = found.len();
            blame_service(schema, places, i, found);
            if found.len() == before {
                add(found, error, schema.declaration_place(places, i));
            }
        }
        i += 1;
    }
    members
}

fn blame_guards(
    schema: &Schema,
    places: &Places,
    resources: &[Resource],
    found: &mut Vec<Diagnostic>,
) {
    let Ok(writable) = field_guards::writable_messages(schema, resources) else {
        return;
    };
    let mut m = 0;
    while m < schema.messages.len() && !is_full(found) {
        blame_fields(schema, places, m, &writable, found);
        m += 1;
    }
}

fn blame_fields(
    schema: &Schema,
    places: &Places,
    m: usize,
    writable: &[String],
    found: &mut Vec<Diagnostic>,
) {
    let message = &schema.messages[m];
    let mut f = 0;
    while f < message.fields.len() {
        let column = &message.fields[f];
        if let Err(error) = field_guards::validate_guard_column(schema, message, column, writable) {
            add(found, error, schema.field_place(places, m, f));
        }
        f += 1;
    }
}

/// Every method that can be read, with its place, local ones first.
fn read_methods(
    schema: &Schema,
    places: &Places,
    members: &[Member],
    api: &Roster,
    found: &mut Vec<Diagnostic>,
) -> (Vec<Method>, Vec<Place>) {
    let mut methods = Vec::new();
    let mut origins = Vec::new();
    let mut imported = Vec::new();
    let mut entries = Vec::new();
    let mut required = None;
    let mut m = 0;
    while m < members.len() {
        if members[m].1.required {
            required = Some(members[m].0);
        }
        read_local(
            schema,
            places,
            &members[m],
            api,
            &mut methods,
            &mut origins,
            found,
        );
        list_imports(
            schema,
            places,
            &members[m],
            &mut imported,
            &mut entries,
            found,
        );
        m += 1;
    }
    let mut i = 0;
    while i < imported.len() {
        let place: &Place = &entries[i];
        let method = schema.resolve_imported_method(
            &imported[i],
            &api.resources,
            &api.available.resources,
            &api.logical,
            false,
        );
        keep(method, place.clone(), &mut methods, &mut origins, found);
        i += 1;
    }
    if let Some(service) = required {
        blame_omissions(schema, places, members, &imported, service, found);
    }
    (methods, origins)
}

fn keep(
    method: Result<Method, Error>,
    place: Place,
    methods: &mut Vec<Method>,
    places: &mut Vec<Place>,
    found: &mut Vec<Diagnostic>,
) {
    match method {
        Ok(method) => {
            methods.push(method);
            places.push(place);
        }
        Err(error) => add(found, error, place),
    }
}

fn read_local(
    schema: &Schema,
    places: &Places,
    member: &Member,
    api: &Roster,
    methods: &mut Vec<Method>,
    origins: &mut Vec<Place>,
    found: &mut Vec<Diagnostic>,
) {
    let service = &schema.services[member.0];
    let Ok(own) = schema.local_resources(&schema.files[service.file].package) else {
        return;
    };
    let mut r = 0;
    while r < service.methods.len() {
        let method = schema.method(
            service,
            &service.methods[r],
            member.1.required,
            &own,
            &api.available.resources,
            &api.logical,
        );
        keep(
            method,
            schema.rpc_place(places, member.0, r),
            methods,
            origins,
            found,
        );
        r += 1;
    }
}

fn list_imports(
    schema: &Schema,
    places: &Places,
    member: &Member,
    imported: &mut Vec<ImportedEntry>,
    origins: &mut Vec<Place>,
    found: &mut Vec<Diagnostic>,
) {
    let entries = &member.1.imported;
    let mut e = 0;
    while e < entries.len() {
        let mut place = schema.declaration_place(places, member.0);
        place.path.push(IMPORTED);
        place.path.push(e as i32);
        let before = imported.len();
        if let Err(error) = merge_service_import(imported, &entries[e]) {
            add(found, error, place);
        } else if imported.len() > before {
            origins.push(place);
        }
        e += 1;
    }
}

fn blame_omissions(
    schema: &Schema,
    places: &Places,
    members: &[Member],
    imported: &[ImportedEntry],
    required: usize,
    found: &mut Vec<Diagnostic>,
) {
    let mut implemented = Vec::new();
    if let Err(_) = add_implemented_entries(imported, &mut implemented) {
        return;
    }
    add_longrunning_implemented(schema, members, &mut implemented);
    if let Err(error) = check_imported_completeness(schema, &implemented, imported) {
        add(found, error, schema.declaration_place(places, required));
    }
}

fn collect_keys_of(keys: &mut Vec<Key>, method: &Method) -> Result<(), Error> {
    collect_method_keys(keys, &method.requirements)?;
    collect_writer_keys(keys, method)
}

/// Faults that show only among several methods. The later one is blamed.
fn blame_uses(api: &Roster, methods: &[Method], places: &[Place], found: &mut Vec<Diagnostic>) {
    let mut names = Table::new();
    let mut keys = Vec::new();
    let mut m = 0;
    while m < methods.len() && m < places.len() {
        if let Err(error) = declare_once(&mut names, &methods[m]) {
            add(found, error, places[m].clone());
        }
        if let Err(error) = collect_keys_of(&mut keys, &methods[m]) {
            add(found, error, places[m].clone());
        }
        m += 1;
    }
    if found.is_empty() {
        blame_references(api, methods, &keys, places, found);
    }
}

fn blame_references(
    api: &Roster,
    methods: &[Method],
    keys: &[Key],
    places: &[Place],
    found: &mut Vec<Diagnostic>,
) {
    let mut m = 0;
    while m < methods.len() && m < places.len() {
        if let Err(error) = check_references(api, methods, m, keys) {
            add(found, error, places[m].clone());
        }
        m += 1;
    }
}

/// Check one method as interpretation checks all of them.
fn check_references(api: &Roster, methods: &[Method], m: usize, keys: &[Key]) -> Result<(), Error> {
    let (_, rest) = methods.split_at(m);
    let (one, _) = rest.split_at(1);
    validate_item_filters(one, keys, &api.available.resources)?;
    referenced_resources(&api.resources, &api.available, one, &api.logical)?;
    Ok(())
}

impl Catalog {
    /// Like [`Self::interpret_with`], but say where the descriptors are
    /// wrong. The list has every fault of the first step that fails, so there
    /// can be more once these are fixed. It is never empty.
    ///
    /// ```
    /// use authz::descriptor::{AuthzExtensions, Catalog};
    /// # let descriptors = include_bytes!("../../../tests/fixtures/get.pb");
    /// # let service = "widgets.v1.WidgetService";
    /// match Catalog::diagnose(descriptors, service, AuthzExtensions::REFERENCE) {
    ///     Ok(catalog) => assert_eq!(catalog.methods().len(), 1),
    ///     Err(found) => {
    ///         for fault in found {
    ///             eprintln!("{}: {}", fault.place.file, fault.error);
    ///         }
    ///     }
    /// }
    /// ```
    pub fn diagnose(
        descriptors: &[u8],
        service: &str,
        extensions: AuthzExtensions,
    ) -> Result<Self, Vec<Diagnostic>> {
        match Self::interpret_with(descriptors, service, extensions) {
            Ok(catalog) => Ok(catalog),
            Err(error) => Err(explain(descriptors, service, extensions, error)),
        }
    }
}
