//! A set of files as the library reads it, and where things are in them.

use crate::check::Finding;
use authz::descriptor::{
    AuthzExtensions, Catalog, Diagnostic, Disposition, Idempotency, Method, Module, ModuleRpc,
    Place, RegistrationError,
};
use prost::Message;
use prost_types::FileDescriptorProto;

pub struct File {
    /// A `FileDescriptorProto`.
    pub descriptor: Vec<u8>,
    /// Whether it is here only for what the others refer to. Such a file is
    /// not checked.
    pub is_import: bool,
}

/// A place that the source information of its file knows, if there is any.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Location {
    pub file: String,
    pub path: Vec<i32>,
}

/// The checked services of one API.
pub struct Api {
    /// The logical name, if it is known.
    pub name: Option<String>,
    pub services: Vec<String>,
    /// Its services in the other files. They are checked with those.
    elsewhere: Vec<String>,
    pub catalog: Result<Catalog, Vec<Diagnostic>>,
}

impl Api {
    /// Whether they are the same API, in two images. A service names it,
    /// because the logical name can change. Services can also part, so one API
    /// can become several.
    pub fn shares_a_service(&self, other: &Self) -> bool {
        let mut services = self.services.iter();
        services.any(|name| other.services.contains(name))
    }

    /// Whether one of its checked services has this RPC.
    pub fn is_local(&self, rpc: &str) -> bool {
        self.services
            .iter()
            .any(|service| service == service_of(rpc))
    }

    /// The RPCs that it declares requirements or a policy for, except those of
    /// its services in other files. It is the only one to say anything about
    /// an RPC that it imports from another service.
    pub fn checked(&self) -> impl Iterator<Item = &Method> {
        let methods = self.catalog.iter().flat_map(Catalog::methods);
        methods.filter(|method| {
            let service = service_of(method.rpc());
            is_declared(method) && !self.elsewhere.iter().any(|other| other == service)
        })
    }

    /// An RPC that this API declares requirements or a policy for.
    pub fn declared(&self, rpc: &str) -> Option<&Method> {
        let method = self.catalog.as_ref().ok()?.method(rpc)?;
        is_declared(method).then_some(method)
    }
}

/// The service part of `package.Service/Method`.
pub fn service_of(rpc: &str) -> &str {
    rpc.split_once('/').map_or(rpc, |(service, _)| service)
}

/// Whether the RPC is served under a declaration. Without one, its service
/// decides by other means (§4.2).
pub fn is_declared(method: &Method) -> bool {
    matches!(
        method.disposition(),
        Disposition::Requirements | Disposition::HandlerPolicy(_)
    )
}

#[derive(Default)]
pub struct Image {
    files: Vec<FileDescriptorProto>,
    /// Why the image cannot be read at all. The rest is then empty.
    pub faults: Vec<Diagnostic>,
    pub apis: Vec<Api>,
    /// Declarations that no API has.
    pub orphans: Vec<Place>,
    /// The RPCs in the checked files.
    pub rpcs: Vec<ModuleRpc>,
}

fn everywhere(error: RegistrationError) -> Diagnostic {
    let place = Place {
        file: String::new(),
        path: Vec::new(),
    };
    Diagnostic { error, place }
}

/// What a full name starts with in this file.
fn prefix(file: &FileDescriptorProto) -> String {
    match file.package() {
        "" => String::new(),
        package => format!("{package}."),
    }
}

impl Image {
    /// Interpret the files. `package` declares the authorization options.
    pub fn read(mut files: Vec<File>, package: &str) -> Result<Self, prost::DecodeError> {
        let mut image = Self::default();
        let mut named = Vec::new();
        for file in files.drain(..) {
            named.push((FileDescriptorProto::decode(&file.descriptor[..])?, file));
        }
        // Buf gives them in no fixed order.
        named.sort_by(|(one, _), (other, _)| one.name().cmp(other.name()));
        let (mut set, mut targets, mut imports) = (Vec::new(), Vec::new(), Vec::new());
        for (proto, file) in named {
            prost::encoding::bytes::encode(1, &file.descriptor, &mut set);
            let list = if file.is_import {
                &mut imports
            } else {
                &mut targets
            };
            list.push(proto.name().to_owned());
            image.files.push(proto);
        }
        if !image.has_options(package) {
            image.list_rpcs(&targets);
        } else if let Err(faults) = image.interpret(&set, package, &targets, &imports) {
            image.faults = faults;
        }
        Ok(image)
    }

    /// Whether any file could declare authorization. The library reads no more
    /// than it needs for that, so files that never do must not depend on it.
    fn has_options(&self, package: &str) -> bool {
        let is_option = |name: &str| matches!(name, "method" | "service");
        self.files.iter().any(|file| {
            file.package() == package && file.extension.iter().any(|field| is_option(field.name()))
        })
    }

    fn list_rpcs(&mut self, targets: &[String]) {
        for file in &self.files {
            if !targets.iter().any(|target| target == file.name()) {
                continue;
            }
            for (s, service) in file.service.iter().enumerate() {
                for (m, method) in service.method.iter().enumerate() {
                    let options = method.options.as_ref();
                    self.rpcs.push(ModuleRpc {
                        rpc: format!("{}{}/{}", prefix(file), service.name(), method.name()),
                        declared: false,
                        idempotency: match options.map_or(0, |o| o.idempotency_level.unwrap_or(0)) {
                            0 => Idempotency::Unknown,
                            1 => Idempotency::NoSideEffects,
                            2 => Idempotency::Idempotent,
                            other => Idempotency::Other(other as u64),
                        },
                        place: Place {
                            file: file.name().to_owned(),
                            path: vec![6, s as i32, 2, m as i32],
                        },
                    });
                }
            }
        }
    }

    fn interpret(
        &mut self,
        set: &[u8],
        package: &str,
        targets: &[String],
        imports: &[String],
    ) -> Result<(), Vec<Diagnostic>> {
        let (extensions, unusable) = match AuthzExtensions::find(set, package) {
            Ok(extensions) => (extensions, None),
            Err(error) => (None, Some(error)),
        };
        // Says where the set cannot be read, if that is why.
        let module = Module::read(set, extensions, targets)?;
        if let Some(error) = unusable {
            return Err(vec![everywhere(error)]);
        }
        self.rpcs = module.rpcs;
        self.orphans = module.orphans;
        let Some(extensions) = extensions else {
            return Ok(());
        };
        let others = Module::read(set, Some(extensions), imports)?.apis;
        for api in module.apis {
            // Services without a logical name are an API each.
            let same = others
                .iter()
                .find(|other| other.api_service.is_some() && other.api_service == api.api_service);
            self.apis.push(Api {
                catalog: Catalog::diagnose(set, &api.services[0], extensions),
                name: api.api_service,
                services: api.services,
                elsewhere: same.map_or_else(Vec::new, |other| other.services.clone()),
            });
        }
        Ok(())
    }

    /// An RPC in the checked files.
    pub fn rpc(&self, name: &str) -> Option<&ModuleRpc> {
        self.rpcs.iter().find(|rpc| rpc.rpc == name)
    }

    /// The place that the source information of its file knows for this one:
    /// itself, a part of it, or else what is around it. An option that is set
    /// field by field is known only by its parts. Buf shows no line for a
    /// place that is not known.
    pub fn locate(&self, place: &Place) -> Option<Location> {
        let file = self.files.iter().find(|file| file.name() == place.file)?;
        let mut path = &place.path[..];
        if let Some(source) = &file.source_code_info {
            let known = || source.location.iter().map(|location| &location.path[..]);
            path = (0..=path.len())
                .rev()
                .map(|length| &path[..length])
                .find_map(|path| {
                    let itself = known().find(|known| *known == path);
                    itself.or_else(|| known().find(|known| known.starts_with(path)))
                })
                .unwrap_or_default();
        }
        Some(Location {
            file: place.file.clone(),
            path: path.to_vec(),
        })
    }

    /// A finding as `file:line: message`.
    pub fn show(&self, found: &Finding) -> String {
        let Some(location) = &found.now else {
            return found.message.clone();
        };
        let file = self.files.iter().find(|file| file.name() == location.file);
        let source = file.and_then(|file| file.source_code_info.as_ref());
        let known = source.and_then(|source| {
            let mut known = source.location.iter();
            known.find(|known| known.path == location.path)
        });
        // Lines count from zero there.
        let line = known.map_or(0, |known| known.span.first().map_or(0, |line| *line)) + 1;
        format!("{}:{line}: {}", location.file, found.message)
    }

    pub fn locate_file(&self, file: &str) -> Option<Location> {
        self.locate(&Place {
            file: file.to_owned(),
            path: Vec::new(),
        })
    }

    /// Where a service is declared.
    pub fn locate_service(&self, name: &str) -> Option<Location> {
        for file in &self.files {
            let prefix = prefix(file);
            for (position, service) in file.service.iter().enumerate() {
                if name.strip_prefix(&prefix) == Some(service.name()) {
                    return self.locate(&Place {
                        file: file.name().to_owned(),
                        path: vec![6, position as i32],
                    });
                }
            }
        }
        None
    }
}
