//! What people review before a release: what each RPC needs, what the server
//! has to provide for it, and what each role gains or loses. The text has a
//! fixed order, so that it can be kept in a file and compared.

use crate::check::{self, Options, effect};
use crate::image::{Api, File, Image};
use authz::descriptor::{
    AccessClass, Catalog, Disposition, Method, PartialSuccess, Permission, Requirement, Target,
};
use authz::policy::{CapabilityDiff, Change, ResourceType, Role, RoleChange, Selector};
use prost::Message;
use serde_json::Value;
use std::fmt::{self, Debug, Write as _};
use std::io::{self, Read, Write};

pub const USAGE: &str = "\
usage: buf-plugin-authz review [--against IMAGE] [--roles FILE] [--option-package PACKAGE] IMAGE

IMAGE is what `buf build -o IMAGE` writes, or - for the standard input.
FILE has the selectors of each role in JSON, such as
{\"viewer\": [{\"resource_type\": \"*\", \"class\": \"READ\"},
            {\"resource_type\": \"widgets.example/Widget\", \"operation\": \"export\"}]}";

/// A `FileDescriptorSet`. Buf marks its imports.
#[derive(Clone, PartialEq, Message)]
struct Files {
    #[prost(bytes = "vec", repeated, tag = "1")]
    file: Vec<Vec<u8>>,
}

#[derive(Clone, PartialEq, Message)]
struct Marked {
    #[prost(message, optional, tag = "8042")]
    mark: Option<Mark>,
}

/// `buf.alpha.image.v1.ImageFileExtension`.
#[derive(Clone, PartialEq, Message)]
struct Mark {
    #[prost(bool, optional, tag = "1")]
    is_import: Option<bool>,
}

fn read_image(path: &str, options: &Options) -> io::Result<Image> {
    let mut input = Vec::new();
    match path {
        "-" => io::stdin().read_to_end(&mut input),
        path => std::fs::File::open(path).and_then(|mut file| file.read_to_end(&mut input)),
    }
    .map_err(|error| io::Error::other(format!("{path}: {error}")))?;
    let malformed = |error| io::Error::other(format!("{path}: {error}"));
    let mut files = Vec::new();
    for descriptor in Files::decode(&input[..]).map_err(malformed)?.file {
        let mark = Marked::decode(&descriptor[..]).map_err(malformed)?.mark;
        files.push(File {
            is_import: mark.and_then(|mark| mark.is_import).unwrap_or(false),
            descriptor,
        });
    }
    Image::read(files, &options.package).map_err(malformed)
}

fn read_selector(selector: &Value) -> Option<Selector> {
    let text = |key: &str| selector.get(key).map(|value| value.as_str().unwrap_or(""));
    let class = |name| {
        Some(match name {
            "READ" => AccessClass::Read,
            "CREATE" => AccessClass::Create,
            "UPDATE" => AccessClass::Update,
            "DELETE" => AccessClass::Delete,
            "ADMIN" => AccessClass::Admin,
            "EXECUTE" => AccessClass::Execute,
            _ => return None,
        })
    };
    if selector.as_object()?.len() != 2 {
        return None;
    }
    let resource_type = text("resource_type")?;
    let mut read = match (text("class"), text("operation")) {
        (Some(name), None) => Selector::class(resource_type, class(name)?),
        (None, Some(name)) => Selector::operation(resource_type, name),
        _ => return None,
    };
    if resource_type == "*" {
        read.resource = ResourceType::Any;
    }
    Some(read)
}

/// A role, and how the file spells each of its selectors.
type Authored = (Role, Vec<String>);

fn read_roles(path: &str) -> io::Result<Vec<Authored>> {
    let wrong = |what: &str| io::Error::other(format!("{path}: {what}"));
    let text = std::fs::read_to_string(path).map_err(|error| wrong(&error.to_string()))?;
    let roles: Value = serde_json::from_str(&text).map_err(|error| wrong(&error.to_string()))?;
    let roles = roles.as_object().ok_or_else(|| wrong("not an object"))?;
    let mut read = Vec::new();
    for (name, selectors) in roles {
        let wrong = || wrong(&format!("{name}: not a list of selectors"));
        let list = selectors.as_array().ok_or_else(wrong)?;
        let selectors: Option<Vec<_>> = list.iter().map(read_selector).collect();
        let spell = |selector: &Value| {
            let text = |key: &str| selector.get(key).and_then(Value::as_str);
            let action = text("class").or(text("operation")).unwrap_or_default();
            format!("{action} on {}", text("resource_type").unwrap_or_default())
        };
        let names = list.iter().map(spell).collect();
        read.push((Role::new(name, selectors.ok_or_else(wrong)?), names));
    }
    Ok(read)
}

/// The variants of the library's enums, as words.
fn words(name: &impl Debug) -> String {
    let mut words = String::new();
    for character in format!("{name:?}").chars() {
        if character.is_uppercase() && !words.is_empty() {
            words.push(' ');
        }
        words.extend(character.to_lowercase());
    }
    words
}

fn listed(parts: &[impl Debug]) -> String {
    parts.iter().map(words).collect::<Vec<_>>().join(", ")
}

fn describe(permission: &Permission) -> String {
    let class = format!("{:?}", permission.class()).to_uppercase();
    let only = if permission.is_explicit_grant_only() {
        ", granted only by name"
    } else {
        ""
    };
    let (key, resource_type) = (permission.key(), permission.resource_type());
    format!("{key} ({class} on {resource_type}{only})")
}

fn write_requirement(text: &mut String, requirement: &Requirement) -> fmt::Result {
    let binding = requirement.binding();
    write!(text, "    needs {} at ", describe(requirement.permission()))?;
    match binding.target() {
        Target::Root => write!(text, "the root")?,
        Target::Resource(field) | Target::Parent(field) => write!(text, "{field}")?,
        Target::ParentOf(field) => write!(text, "the parent of {field}")?,
    }
    if binding.is_per_item() {
        write!(text, ", for each item")?;
    }
    if let Some(condition) = requirement.condition() {
        write!(text, ", if {condition} is set")?;
    }
    writeln!(text)
}

fn write_method(text: &mut String, method: &Method) -> fmt::Result {
    writeln!(text, "  {}  {}", method.rpc(), effect(method.effect()))?;
    match method.disposition() {
        Disposition::Requirements => {}
        Disposition::HandlerPolicy(name) => writeln!(text, "    is decided by policy {name}")?,
        Disposition::Unimplemented => writeln!(text, "    is not implemented")?,
        Disposition::Undeclared => writeln!(text, "    declares nothing")?,
    }
    for requirement in method.requirements() {
        write_requirement(text, requirement)?;
    }
    Ok(())
}

/// What authorization leaves to the server that registers this API.
fn write_duties(text: &mut String, method: &Method) -> fmt::Result {
    let rpc = method.rpc();
    match method.disposition() {
        Disposition::HandlerPolicy(name) => writeln!(text, "  {rpc}: policy {name}")?,
        Disposition::Undeclared => writeln!(text, "  {rpc}: a decision of its own")?,
        _ => {}
    }
    if let Some(filter) = method.item_filter() {
        writeln!(
            text,
            "  {rpc}: only the results that {} allows",
            filter.key()
        )?;
    }
    let bindings = method.requirements().iter().map(Requirement::binding);
    let parent = method.batch().and_then(|batch| batch.parent());
    let mut wildcards: Vec<_> = bindings
        .chain(parent)
        .flat_map(|binding| binding.wildcard_variables())
        .collect();
    wildcards.sort();
    wildcards.dedup();
    for variable in wildcards {
        writeln!(text, "  {rpc}: results for every {variable} at once")?;
    }
    if let Some(batch) = method.batch()
        && !matches!(batch.partial_success(), PartialSuccess::Never)
    {
        writeln!(text, "  {rpc}: which items failed")?;
    }
    let guards = method.writable_fields().iter().flatten();
    for guard in guards.filter_map(|field| Some((field.name(), field.guard()?))) {
        writeln!(
            text,
            "  {rpc}: writes of {} need {}",
            guard.0,
            guard.1.key()
        )?;
    }
    Ok(())
}

/// What became of an API.
#[derive(Clone, Copy)]
enum Step<'a> {
    Release {
        now: &'a Catalog,
        before: Option<&'a Catalog>,
    },
    Removal(&'a Catalog),
}

impl Step<'_> {
    fn diff(self, roles: &[Role]) -> CapabilityDiff {
        let old = match self {
            Self::Release { now, before } => return now.capability_diff(before, roles),
            Self::Removal(old) => old,
        };
        // Nothing is left of what its first release added.
        let mut diff = old.capability_diff(None, roles);
        diff.service = None;
        for method in &mut diff.methods {
            method.change = Change::Removed;
        }
        for key in &mut diff.keys {
            key.change = Change::Removed;
        }
        for resource in &mut diff.resources {
            resource.change = Change::Removed;
        }
        for role in &mut diff.roles {
            std::mem::swap(&mut role.gained, &mut role.lost);
            std::mem::swap(&mut role.opened, &mut role.closed);
        }
        diff
    }

    /// Whether a selector can be about this API.
    fn knows(self, selector: &Selector) -> bool {
        match self {
            Self::Release { now, before } => {
                accepts(now, selector) || before.is_some_and(|before| accepts(before, selector))
            }
            Self::Removal(old) => accepts(old, selector),
        }
    }
}

fn write_changes(text: &mut String, step: Step) -> fmt::Result {
    let start = text.len();
    let diff = step.diff(&[]);
    let mut line = |change: Change, name: &str, parts: String| match change {
        Change::Added => writeln!(text, "  + {name}"),
        Change::Removed => writeln!(text, "  - {name}"),
        Change::Edited => writeln!(text, "  ~ {name}: {parts}"),
    };
    for method in &diff.methods {
        line(method.change, &method.rpc, listed(&method.parts))?;
    }
    for key in &diff.keys {
        line(key.change, &key.key, listed(&key.parts))?;
    }
    for resource in &diff.resources {
        line(
            resource.change,
            &resource.resource_type,
            listed(&resource.parts),
        )?;
    }
    for change in &diff.effects {
        let (old, new) = (effect(change.before), effect(change.after));
        line(
            Change::Edited,
            &change.rpc,
            format!("effect {old} to {new}"),
        )?;
    }
    if let Some(service) = &diff.service {
        let name = |name: &Option<String>| name.clone().unwrap_or_else(|| "no name".to_owned());
        let parts = format!(
            "API name {} to {}",
            name(&service.before),
            name(&service.after)
        );
        line(Change::Edited, "this API", parts)?;
    }
    if text.len() == start {
        writeln!(text, "  none")?;
    }
    Ok(())
}

/// What one selector does in an API. `apis` are all the current ones. The
/// result is whether any of them accepts it.
fn write_selector(
    text: &mut String,
    selector: &Selector,
    change: &RoleChange,
    step: Step,
    apis: &[&Catalog],
) -> Result<bool, fmt::Error> {
    let start = text.len();
    write_gains(text, change, |_| true)?;
    let is_same = text.len() == start;
    let alone = Role::new(&change.role, vec![selector.clone()]);
    let is_valid = apis.iter().any(|api| accepts(api, selector));
    match step {
        Step::Removal(_) if !is_valid => writeln!(text, "    is no longer valid in any API")?,
        Step::Removal(_) if is_same => writeln!(text, "    selected nothing")?,
        Step::Removal(_) => {}
        Step::Release { now, .. } => match now.expand_role(&alone) {
            Err(_) if is_valid => writeln!(text, "    is valid only in another API")?,
            Err(reason) => writeln!(text, "    is no longer valid: {reason}")?,
            Ok(keys) if keys.is_empty() => writeln!(text, "    selects nothing")?,
            Ok(_) if is_same => writeln!(text, "    selects the same as before")?,
            Ok(_) => {}
        },
    }
    Ok(is_valid)
}

fn write_role(
    text: &mut String,
    (role, names): &Authored,
    step: Step,
    apis: &[&Catalog],
) -> Result<bool, fmt::Error> {
    // One role for each selector, to tell what it does alone.
    let alone = |selector: &Selector| Role::new(&role.name, vec![selector.clone()]);
    let mut roles: Vec<_> = role.selectors.iter().map(alone).collect();
    roles.push(role.clone());
    let mut changes = step.diff(&roles).roles;
    let whole = changes.pop().expect("a change for each role");
    writeln!(text, "\nRole {}", role.name)?;
    let mut valid = true;
    for ((name, change), selector) in names.iter().zip(&changes).zip(&role.selectors) {
        writeln!(text, "  {name}")?;
        valid &= write_selector(text, selector, change, step, apis)?;
    }
    let alone = |rpc: &str| {
        let has = |list: &[String]| list.iter().any(|known| known == rpc);
        changes
            .iter()
            .any(|one| has(&one.opened) || has(&one.closed))
    };
    let mut together = String::new();
    let whole = RoleChange {
        gained: Vec::new(),
        lost: Vec::new(),
        ..whole
    };
    write_gains(&mut together, &whole, |rpc| !alone(rpc))?;
    if !together.is_empty() {
        write!(text, "  together\n{together}")?;
    }
    Ok(valid)
}

fn write_gains(
    text: &mut String,
    change: &RoleChange,
    shown: impl Fn(&str) -> bool,
) -> fmt::Result {
    let lists = [
        ("+", &change.gained),
        ("+", &change.opened),
        ("-", &change.lost),
        ("-", &change.closed),
    ];
    for (sign, list) in lists {
        for name in list.iter().filter(|name| shown(name)) {
            writeln!(text, "    {sign} {name}")?;
        }
    }
    Ok(())
}

fn accepts(catalog: &Catalog, selector: &Selector) -> bool {
    let alone = Role::new("role", vec![selector.clone()]);
    catalog.expand_role(&alone).is_ok()
}

/// The selectors that can be about this API. The others can be about another.
fn part(roles: &[Authored], step: Step) -> Vec<Authored> {
    let mut parts = Vec::new();
    for (role, names) in roles {
        let selectors = role.selectors.iter().zip(names);
        let (selectors, names): (Vec<_>, Vec<_>) = selectors
            .filter(|(selector, _)| step.knows(selector))
            .map(|(selector, name)| (selector.clone(), name.clone()))
            .unzip();
        if !names.is_empty() {
            parts.push((Role::new(&role.name, selectors), names));
        }
    }
    parts
}

/// What changed in an API, and in the roles there.
fn write_step(
    text: &mut String,
    title: &str,
    step: Step,
    roles: &[Authored],
    apis: &[&Catalog],
) -> Result<bool, fmt::Error> {
    if !title.is_empty() {
        writeln!(text, "\n{title}")?;
        write_changes(text, step)?;
    }
    let mut valid = true;
    for role in &part(roles, step) {
        valid &= write_role(text, role, step, apis)?;
    }
    Ok(valid)
}

fn write_api(text: &mut String, api: &Api, now: &Catalog) -> fmt::Result {
    writeln!(text, "{}\n\nRPCs", heading(api))?;
    let mut duties = String::new();
    for method in now.methods() {
        write_method(text, method)?;
        write_duties(&mut duties, method)?;
    }
    if !duties.is_empty() {
        write!(text, "\nThe server provides\n{duties}")?;
    }
    Ok(())
}

fn heading(api: &Api) -> String {
    let name = api.name.as_deref().unwrap_or("without a name");
    format!("API {name}: {}", api.services.join(", "))
}

/// The APIs of an image. All of them are valid ([`read_valid`]).
fn interpreted(image: &Image) -> Vec<(&Api, &Catalog)> {
    let apis = image.apis.iter();
    apis.filter_map(|api| Some((api, api.catalog.as_ref().ok()?)))
        .collect()
}

/// The review, and whether every role can be used as it is.
fn write_review(
    text: &mut String,
    now: &Image,
    before: &Image,
    roles: &[Authored],
) -> Result<bool, fmt::Error> {
    let (now, before) = (interpreted(now), interpreted(before));
    let apis: Vec<_> = now.iter().map(|(_, catalog)| *catalog).collect();
    let mut valid = true;
    for (api, catalog) in &now {
        if !text.is_empty() {
            writeln!(text)?;
        }
        write_api(text, api, catalog)?;
        let release = |before| Step::Release {
            now: catalog,
            before,
        };
        let old: Vec<_> = before
            .iter()
            .filter(|(old, _)| old.shares_a_service(api))
            .collect();
        if old.is_empty() {
            valid &= write_step(text, "", release(None), roles, &apis)?;
        }
        for (one, catalog) in &old {
            // A role there had only what that API gave it.
            let title = match old.len() {
                1 => "Changes".to_owned(),
                _ => format!("Changes from {}", heading(one)),
            };
            valid &= write_step(text, &title, release(Some(catalog)), roles, &apis)?;
        }
    }
    for (old, catalog) in &before {
        if now.iter().any(|(api, _)| api.shares_a_service(old)) {
            continue;
        }
        if !text.is_empty() {
            writeln!(text)?;
        }
        writeln!(text, "{}", heading(old))?;
        valid &= write_step(text, "Removed", Step::Removal(catalog), roles, &apis)?;
    }
    for (role, names) in roles {
        for (selector, name) in role.selectors.iter().zip(names) {
            let mut every = now.iter().chain(&before);
            if !every.any(|(_, catalog)| accepts(catalog, selector)) {
                writeln!(
                    text,
                    "\nRole {}\n  {name}\n    is not valid in any API",
                    role.name
                )?;
                valid = false;
            }
        }
    }
    Ok(valid)
}

/// The image, if all its declarations are valid.
fn read_valid(path: &str, options: &Options) -> io::Result<Image> {
    let image = read_image(path, options)?;
    let faults = check::run(check::VALID, &image, &Image::default());
    if faults.is_empty() {
        return Ok(image);
    }
    let lines: Vec<_> = faults.iter().map(|fault| image.show(fault)).collect();
    Err(io::Error::other(format!("{path}:\n{}", lines.join("\n"))))
}

pub fn run(args: &[String]) -> io::Result<()> {
    let usage = || io::Error::other(USAGE);
    let (mut package, mut against, mut roles, mut image) = (None, None, None, None);
    let mut args = args.iter();
    while let Some(arg) = args.next() {
        let slot = match arg.as_str() {
            "--against" => &mut against,
            "--roles" => &mut roles,
            "--option-package" => &mut package,
            arg if arg != "-" && arg.starts_with('-') => return Err(usage()),
            _ => &mut image,
        };
        let value = if arg.starts_with("--") {
            args.next().ok_or_else(usage)?
        } else {
            arg
        };
        if slot.replace(value).is_some() {
            return Err(usage());
        }
    }
    let mut options = Options::default();
    if let Some(package) = package {
        options.package.clone_from(package);
    }
    let now = read_valid(image.ok_or_else(usage)?, &options)?;
    let before = against.map_or_else(|| Ok(Image::default()), |path| read_valid(path, &options))?;
    let roles = roles.map_or_else(|| Ok(Vec::new()), |path| read_roles(path))?;
    let mut text = String::new();
    let valid = write_review(&mut text, &now, &before, &roles).map_err(io::Error::other)?;
    io::stdout().write_all(text.as_bytes())?;
    if valid {
        Ok(())
    } else {
        Err(io::Error::other("a role has a selector that is not valid"))
    }
}
