use crate::Cause;
use authz::descriptor::{AuthzExtensions, Catalog, Disposition};
use authz::request::{Call, Encoding, Gateway, HttpMethod};
use prost::Message;
use prost_reflect::{DescriptorPool, DynamicMessage, FileDescriptor, MessageDescriptor};
use prost_reflect::{MethodDescriptor, Value};
use std::collections::{BTreeMap, BTreeSet};

/// The RPC that answers all callers about themselves. It is not declared in the
/// API, and every authenticated caller may use it.
pub const CONTEXTS: &str = "authz.v1.PermissionContextService/QueryPermissionContexts";

/// An API as its descriptors declare it. A program has one for as long as it
/// runs:
///
/// ```no_run
/// # use authz_tonic::Api;
/// # use std::sync::LazyLock;
/// # const DESCRIPTORS: &[u8] = &[];
/// static API: LazyLock<Api> = LazyLock::new(|| {
///     Api::new(DESCRIPTORS, "library.v1.LibraryService", "library.options.v1")
///         .expect("the build has checked the declarations")
/// });
/// ```
pub struct Api {
    service: String,
    options: String,
    /// Everything that the gRPC port serves of its own, for reflection.
    all: Vec<u8>,
    /// The descriptors of the API alone, each file after all that it imports.
    own: Vec<u8>,
    pool: DescriptorPool,
    catalog: Catalog,
    etag: String,
    manifest: Vec<u8>,
    methods: BTreeMap<String, MethodDescriptor>,
}

impl Api {
    /// Reads a serialized `FileDescriptorSet` that has every service of the
    /// server, with `authz/v1/permission_context.proto` among them. `options` is
    /// the package of the API's own copy of the authorization options.
    pub fn new(descriptors: &[u8], service: &str, options: &str) -> Result<Self, Cause> {
        let mut pool = DescriptorPool::decode(descriptors)?;
        // An error in a response names the type of its details, and no file above
        // has that. Some of the others are there under another path.
        let errors = prost_types::FileDescriptorSet::decode(tonic_types::pb::FILE_DESCRIPTOR_SET)?;
        for file in errors.file {
            let is_new = |message: &prost_types::DescriptorProto| {
                pool.get_message_by_name(&format!("{}.{}", file.package(), message.name()))
                    .is_none()
            };
            if file.message_type.iter().all(is_new) {
                pool.add_file_descriptor_proto(file)?;
            }
        }
        let file = pool
            .get_service_by_name(service)
            .ok_or_else(|| format!("the descriptors have no service {service}"))?
            .parent_file();
        let mut own = Vec::new();
        add(&file, &mut BTreeSet::new(), &mut own);
        let catalog = interpret(&own, service, options)?;
        if catalog.api_service().is_none() {
            return Err(
                format!("{service} declares no name of its API, such as library.example").into(),
            );
        }
        let manifest = catalog
            .manifest()
            .ok_or("the manifest of the API would be too large")?;
        let etag = serde_json::from_slice::<serde_json::Value>(&manifest)?["descriptorEtag"]
            .as_str()
            .ok_or("the manifest has no tag")?
            .to_owned();
        let methods: BTreeMap<_, _> = pool
            .services()
            .flat_map(|service| service.methods().collect::<Vec<_>>())
            .map(|method| (name_of(&method), method))
            .filter(|(rpc, _)| catalog.method(rpc).is_some() || rpc == CONTEXTS)
            .collect();
        if !methods.contains_key(CONTEXTS) {
            return Err(format!("the descriptors have no {CONTEXTS}").into());
        }
        Ok(Self {
            service: service.to_owned(),
            options: options.to_owned(),
            all: descriptors.to_vec(),
            own,
            pool,
            catalog,
            etag,
            manifest,
            methods,
        })
    }

    /// What the declarations say.
    pub fn catalog(&self) -> &Catalog {
        &self.catalog
    }

    /// The domain of every error of the API, such as "library.example".
    pub fn domain(&self) -> &str {
        self.catalog.api_service().unwrap_or_default()
    }

    /// Identifies the declarations, for clients that have a copy.
    pub fn etag(&self) -> &str {
        &self.etag
    }

    /// The declarations for browsers.
    pub fn manifest(&self) -> &[u8] {
        &self.manifest
    }

    /// The descriptors of the API, for clients that interpret them. They are the
    /// same bytes for everybody who is not a caller yet.
    pub fn descriptors(&self) -> &[u8] {
        &self.own
    }

    pub(crate) fn all_descriptors(&self) -> &[u8] {
        &self.all
    }

    /// The interpretation for a new deployment, which has one of its own.
    pub(crate) fn interpret(&self) -> Result<Catalog, Cause> {
        interpret(&self.own, &self.service, &self.options)
    }

    /// The descriptor of an RPC that the server has.
    pub fn method(&self, rpc: &str) -> Option<&MethodDescriptor> {
        self.methods.get(rpc)
    }

    /// Reads the request of a call.
    pub fn decode<M: Message + Default>(&self, call: Call<'_>) -> Result<M, Cause> {
        match call.encoding {
            Encoding::Protobuf => Ok(M::decode(call.body)?),
            Encoding::ProtoJson => {
                let method = self.method(call.rpc).ok_or("there is no such method")?;
                from_json(method.input(), call.body)
            }
        }
    }

    /// Whether a request is only to be tried out (AIP-163). The crate says so of one
    /// that it has admitted.
    pub(crate) fn is_trial(&self, call: Call<'_>) -> Result<bool, Cause> {
        let method = self.method(call.rpc).ok_or("there is no such method")?;
        let request = match call.encoding {
            Encoding::Protobuf => DynamicMessage::decode(method.input(), call.body)?,
            Encoding::ProtoJson => read_json(method.input(), call.body)?,
        };
        let flag = request.get_field_by_name("validate_only");
        Ok(flag.and_then(|flag| flag.as_bool()).unwrap_or_default())
    }

    /// The routes of `google.api.http`, as every method declares them.
    pub(crate) fn routes(&self) -> Result<Vec<Gateway<'_>>, Cause> {
        let Some(http) = self.pool.get_extension_by_name("google.api.http") else {
            return Ok(Vec::new());
        };
        let mut routes = Vec::new();
        for (rpc, method) in self.methods.iter().filter(|(rpc, _)| *rpc != CONTEXTS) {
            let options = method.options();
            let declared = self
                .catalog
                .method(rpc)
                .map(authz::descriptor::Method::disposition);
            if !options.has_extension(&http)
                || matches!(declared, None | Some(Disposition::Unimplemented))
            {
                continue;
            }
            if method.is_client_streaming() {
                return Err(
                    format!("{rpc} has an HTTP route, and its client sends a stream").into(),
                );
            }
            let rule = options.get_extension(&http);
            let rule = rule.as_message().ok_or("google.api.http is no message")?;
            let more = rule.get_field_by_name("additional_bindings");
            let more = more.as_deref().and_then(Value::as_list).unwrap_or_default();
            for rule in std::iter::once(rule).chain(more.iter().filter_map(Value::as_message)) {
                routes.push(route(&self.catalog, rpc, rule)?);
            }
        }
        // "books/emma:watch" could also be a book, so a verb is tried first.
        routes.sort_by_key(|(has_verb, _)| !has_verb);
        Ok(routes.into_iter().map(|(_, route)| route).collect())
    }
}

fn add(file: &FileDescriptor, seen: &mut BTreeSet<String>, set: &mut Vec<u8>) {
    if seen.insert(file.name().to_owned()) {
        file.dependencies().for_each(|file| add(&file, seen, set));
        prost::encoding::bytes::encode(1, &file.encode_to_vec(), set);
    }
}

fn interpret(descriptors: &[u8], service: &str, options: &str) -> Result<Catalog, Cause> {
    let options = AuthzExtensions::find(descriptors, options)
        .map_err(|error| error.to_string())?
        .ok_or_else(|| format!("{service} does not import the options of {options}"))?;
    Ok(
        Catalog::interpret_with(descriptors, service, options)
            .map_err(|error| error.to_string())?,
    )
}

fn name_of(method: &MethodDescriptor) -> String {
    format!("{}/{}", method.parent_service().full_name(), method.name())
}

/// Returns whether the path has a verb, too.
fn route<'a>(
    catalog: &'a Catalog,
    rpc: &str,
    rule: &DynamicMessage,
) -> Result<(bool, Gateway<'a>), Cause> {
    let text = |field: &str| {
        let value = rule.get_field_by_name(field)?;
        value
            .as_str()
            .filter(|text| !text.is_empty())
            .map(String::from)
    };
    let verbs = [
        ("get", HttpMethod::Get),
        ("post", HttpMethod::Post),
        ("put", HttpMethod::Put),
        ("patch", HttpMethod::Patch),
        ("delete", HttpMethod::Delete),
    ];
    let (path, verb) = verbs
        .into_iter()
        .find_map(|(field, verb)| Some((text(field)?, verb)))
        .ok_or_else(|| format!("{rpc} has an HTTP route without one of the usual verbs"))?;
    let last = path.rsplit('/').next().unwrap_or_default();
    let has_verb = !last.contains('{') && last.contains(':') || last.contains("}:");
    let gateway = Gateway::new(catalog, rpc, verb, &path, text("body").as_deref())
        .map_err(|error| format!("{rpc}: {path}: {error}"))?;
    Ok((has_verb, gateway))
}

/// Reads a message from `ProtoJSON`.
pub fn from_json<M: Message + Default>(
    message: MessageDescriptor,
    json: &[u8],
) -> Result<M, Cause> {
    Ok(read_json(message, json)?.transcode_to()?)
}

fn read_json(message: MessageDescriptor, json: &[u8]) -> Result<DynamicMessage, Cause> {
    let mut json = serde_json::Deserializer::from_slice(json);
    let read = DynamicMessage::deserialize(message, &mut json)?;
    json.end()?;
    Ok(read)
}

/// Writes an encoded message as `ProtoJSON`.
pub fn to_json(message: MessageDescriptor, encoded: &[u8]) -> Result<serde_json::Value, Cause> {
    Ok(serde_json::to_value(DynamicMessage::decode(
        message, encoded,
    )?)?)
}
