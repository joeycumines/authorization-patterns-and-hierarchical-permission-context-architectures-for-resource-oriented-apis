//! What the files of one module declare. A build tool lints those files, and
//! needs the others only to resolve what they refer to.

use super::diagnose::{Diagnostic, Place, Places, unreadable};
use super::*;
use crate::descriptor::AuthzExtensions;

/// The authorization declarations in some files of a descriptor set. Nothing
/// here says that they are valid. [`Catalog::diagnose`] does, for each API.
#[derive(Clone)]
pub struct Module {
    /// The APIs that its services belong to.
    pub apis: Vec<Api>,
    /// Method options in a service without `ServiceAuthz`, which is outside
    /// every API (§4.2), and field guards if no service of the set has one.
    pub orphans: Vec<Place>,
    /// Every RPC of its services.
    pub rpcs: Vec<ModuleRpc>,
}

/// Services of a module that are interpreted together.
#[derive(Clone)]
pub struct Api {
    /// The logical name. None if the service has none, or not a valid one.
    pub api_service: Option<String>,
    /// Their full protobuf names. Any one selects the whole API.
    pub services: Vec<String>,
}

#[derive(Clone)]
pub struct ModuleRpc {
    /// `package.Service/Method`.
    pub rpc: String,
    /// Whether it has a `MethodAuthz` in a service with a `ServiceAuthz`.
    pub declared: bool,
    pub idempotency: Idempotency,
    pub place: Place,
}

/// `MethodOptions.idempotency_level`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Idempotency {
    /// `IDEMPOTENCY_UNKNOWN`, which an omitted level is too.
    Unknown,
    NoSideEffects,
    Idempotent,
    /// A number that descriptor.proto does not define.
    Other(u64),
}

impl core::fmt::Debug for Idempotency {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::Unknown => "Unknown",
            Self::NoSideEffects => "NoSideEffects",
            Self::Idempotent => "Idempotent",
            Self::Other(_) => "Other",
        })
    }
}

fn idempotency(rpc: &Rpc) -> Idempotency {
    match rpc.options.number(34) {
        0 => Idempotency::Unknown,
        1 => Idempotency::NoSideEffects,
        2 => Idempotency::Idempotent,
        other => Idempotency::Other(other),
    }
}

fn add_service(apis: &mut Vec<Api>, api_service: Option<String>, service: &String) {
    if let Some(name) = &api_service {
        let mut i = 0;
        while i < apis.len() {
            if option_text_matches(&apis[i].api_service, name) {
                apis[i].services.push(service.clone());
                return;
            }
            i += 1;
        }
    }
    let mut services = Vec::new();
    services.push(service.clone());
    apis.push(Api {
        api_service,
        services,
    });
}

impl Schema {
    fn is_declared(&self, service: usize) -> bool {
        self.services[service].options.has_bytes(self.tags.service)
    }

    /// The name that its siblings share, as far as the service itself is valid.
    fn logical_name(&self, service: usize) -> Option<String> {
        let service = &self.services[service];
        let Ok(options) = self.service_options(service) else {
            return None;
        };
        let Ok(resources) = self.local_resources(&self.files[service.file].package) else {
            return None;
        };
        match api_name(&resources, options.api.clone()) {
            Ok(name) => name,
            Err(_) => None,
        }
    }

    fn read_module(&self, files: &[String], annotated: bool) -> Module {
        let mut module = Module {
            apis: Vec::new(),
            orphans: Vec::new(),
            rpcs: Vec::new(),
        };
        let places = Places::of(self);
        let listed = self.find_files(files);
        let mut i = 0;
        while i < self.services.len() {
            if listed[self.services[i].file] {
                let declared = annotated && self.is_declared(i);
                if declared {
                    let name = self.logical_name(i);
                    add_service(&mut module.apis, name, &self.services[i].name);
                }
                self.read_rpcs(&places, i, annotated, declared, &mut module);
            }
            i += 1;
        }
        if annotated && !self.has_api() {
            self.find_guards(&places, &listed, &mut module.orphans);
        }
        module
    }

    /// Which of its files these are.
    fn find_files(&self, files: &[String]) -> Vec<bool> {
        let mut names = Table::new();
        for file in files {
            names.insert(file.as_bytes());
        }
        let mut listed = Vec::new();
        for file in self.files.iter() {
            listed.push(names.find(file.name.as_bytes()).is_some());
        }
        listed
    }

    fn has_api(&self) -> bool {
        let mut i = 0;
        while i < self.services.len() {
            if self.is_declared(i) {
                return true;
            }
            i += 1;
        }
        false
    }

    fn read_rpcs(
        &self,
        places: &Places,
        service: usize,
        annotated: bool,
        declared: bool,
        module: &mut Module,
    ) {
        let this = &self.services[service];
        let mut r = 0;
        while r < this.methods.len() {
            let rpc = &this.methods[r];
            let has_option = annotated && rpc.options.has_bytes(self.tags.method);
            if has_option && !declared {
                module.orphans.push(self.rpc_place(places, service, r));
            }
            module.rpcs.push(ModuleRpc {
                rpc: crate::descriptor::service_member(&this.name, &rpc.name),
                declared: has_option && declared,
                idempotency: idempotency(rpc),
                place: self.rpc_place(places, service, r),
            });
            r += 1;
        }
    }

    fn find_guards(&self, places: &Places, listed: &[bool], orphans: &mut Vec<Place>) {
        let Some(tag) = self.tags.field else {
            return;
        };
        let mut m = 0;
        while m < self.messages.len() {
            if listed[self.messages[m].file] {
                self.find_guarded_fields(places, m, tag, orphans);
            }
            m += 1;
        }
    }

    fn find_guarded_fields(
        &self,
        places: &Places,
        message: usize,
        tag: u32,
        orphans: &mut Vec<Place>,
    ) {
        let fields = &self.messages[message].fields;
        let mut f = 0;
        while f < fields.len() {
            if fields[f].options.has_bytes(tag) {
                orphans.push(self.field_place(places, message, f));
            }
            f += 1;
        }
    }
}

impl Module {
    /// Read the declarations in the named files of a `FileDescriptorSet`.
    /// Give `None` for `extensions` if the set does not define the options
    /// ([`AuthzExtensions::find`]). It still lists the RPCs.
    pub fn read(
        descriptors: &[u8],
        extensions: Option<AuthzExtensions>,
        files: &[String],
    ) -> Result<Self, Vec<Diagnostic>> {
        let tags = match extensions {
            Some(tags) => tags,
            None => AuthzExtensions::REFERENCE,
        };
        let mut schema = match Schema::decode(descriptors, tags) {
            Ok(schema) => schema,
            Err(error) => return Err(unreadable(descriptors, tags, error)),
        };
        if extensions.is_some()
            && let Err(error) = schema.configure()
        {
            return Err(diagnose::everywhere(error));
        }
        Ok(schema.read_module(files, extensions.is_some()))
    }
}
