//! Organization-private tags change where declarations live, not what the
//! records mean. Check the reflection data before interpreting a single tag.

use super::schema::{Message, Schema};
use super::{RegistrationError as Error, qualified};
use alloc::string::String;
use alloc::vec::Vec;

/// Field numbers of the authorization custom options. The descriptor set
/// supplies the package and the declarations; the interpreter checks them.
/// The [private range](https://protobuf.dev/programming-guides/proto2/#customoptions)
/// is 50,000–99,999 inclusive, independently for each options message.
///
/// ```
/// use authz::descriptor::{AuthzExtensions, Catalog};
/// const EXTENSIONS: AuthzExtensions = AuthzExtensions {
///     method: 50001,
///     service: 50002,
///     field: None,
/// };
/// # fn load(bytes: &[u8], symbol: &str) -> Result<Catalog, authz::descriptor::RegistrationError> {
/// Catalog::interpret_with(bytes, symbol, EXTENSIONS)
/// # }
/// ```
#[derive(Clone, Copy)]
pub struct AuthzExtensions {
    /// `MethodOptions` tag for `MethodAuthz`.
    pub method: u32,
    /// `ServiceOptions` tag for `ServiceAuthz`.
    pub service: u32,
    /// `FieldOptions` tag for `FieldAuthz`, or `None` without Field Guards.
    pub field: Option<u32>,
}

impl AuthzExtensions {
    /// The defaults used by [`super::Catalog::interpret`].
    pub const REFERENCE: Self = Self {
        method: 51001,
        service: 51002,
        field: Some(51003),
    };

    /// The numbers that a descriptor set gives the options of a package, such
    /// as `authz.v1`, for a copy that is registered under numbers of its own.
    /// None if the set does not define them. Without a `field` option, the
    /// service has no Field Guards.
    pub fn find(descriptors: &[u8], package: &str) -> Result<Option<Self>, Error> {
        let schema = Schema::decode(descriptors, Self::REFERENCE)?;
        let method = schema.option_number(&qualified(package, "method"));
        let service = schema.option_number(&qualified(package, "service"));
        let field = schema.option_number(&qualified(package, "field"));
        match (method, service) {
            (Some(method), Some(service)) => Ok(Some(Self {
                method,
                service,
                field,
            })),
            (None, None) => Ok(None),
            _ => Err(Error::InvalidExtension),
        }
    }
}

/// The files that can set each option read here, as marks by position.
pub(super) struct Annotators {
    pub(super) service: Vec<bool>,
    pub(super) method: Vec<bool>,
    pub(super) field: Vec<bool>,
    pub(super) resource: Vec<bool>,
    pub(super) definitions: Vec<bool>,
    pub(super) reference: Vec<bool>,
    pub(super) operation: Vec<bool>,
}

impl Annotators {
    pub(super) fn none() -> Self {
        Self {
            service: Vec::new(),
            method: Vec::new(),
            field: Vec::new(),
            resource: Vec::new(),
            definitions: Vec::new(),
            reference: Vec::new(),
            operation: Vec::new(),
        }
    }
}

fn require(ok: bool) -> Result<(), Error> {
    if ok {
        Ok(())
    } else {
        Err(Error::InvalidExtension)
    }
}

impl Schema {
    fn find_annotators(&self) -> Annotators {
        let package = &self.extension_package;
        Annotators {
            service: self.annotators(
                "google.protobuf.ServiceOptions",
                self.tags.service,
                &qualified(package, "ServiceAuthz"),
            ),
            method: self.annotators(
                "google.protobuf.MethodOptions",
                self.tags.method,
                &qualified(package, "MethodAuthz"),
            ),
            field: match self.tags.field {
                Some(tag) => self.annotators(
                    "google.protobuf.FieldOptions",
                    tag,
                    &qualified(package, "FieldAuthz"),
                ),
                None => Vec::new(),
            },
            resource: self.annotators(
                "google.protobuf.MessageOptions",
                1053,
                "google.api.ResourceDescriptor",
            ),
            definitions: self.describers(
                "google.protobuf.FileOptions",
                1053,
                "google.api.ResourceDescriptor",
                true,
            ),
            reference: self.annotators(
                "google.protobuf.FieldOptions",
                1055,
                "google.api.ResourceReference",
            ),
            operation: self.describers(
                "google.protobuf.MethodOptions",
                1049,
                "google.longrunning.OperationInfo",
                false,
            ),
        }
    }

    fn option_number(&self, symbol: &str) -> Option<u32> {
        for ext in self.extensions.iter() {
            if ext.symbol == symbol {
                return Some(ext.field.number);
            }
        }
        None
    }

    /// Whether application types in one file can use those of another.
    fn sees(&self, file: usize, other: Option<usize>) -> bool {
        self.users(self.only(other), false)[file]
    }

    /// Find the declarations of the options and check them.
    pub(super) fn configure(&mut self) -> Result<(), Error> {
        self.extension_package = self.annotation_package()?;
        self.check_extensions()?;
        self.annotators = self.find_annotators();
        Ok(())
    }

    fn annotation_package(&self) -> Result<String, Error> {
        for ext in self.extensions.iter() {
            if ext.field.number == self.tags.method
                && matches!(ext.target.as_str(), "google.protobuf.MethodOptions")
            {
                return Ok(self.files[ext.file].package.clone());
            }
        }
        Err(Error::InvalidExtension)
    }

    fn role(
        &self,
        role: &str,
        tag: u32,
        target: &str,
        payload: &str,
        optional: bool,
    ) -> Result<bool, Error> {
        if tag < 50_000 || tag > 99_999 {
            return Err(Error::InvalidExtension);
        }
        let symbol = qualified(&self.extension_package, role);
        let name = qualified(&self.extension_package, payload);
        let mut found = false;
        for ext in self.extensions.iter() {
            if ext.symbol == symbol || (ext.target == target && ext.field.number == tag) {
                if found
                    || ext.symbol != symbol
                    || !ext.describes(tag, target, &name, false)
                    || ext.field.delimited
                {
                    return Err(Error::InvalidExtension);
                }
                let Some(message) = self.message(&name) else {
                    return Err(Error::InvalidExtension);
                };
                let options = self.file_index("google/protobuf/descriptor.proto");
                require(self.sees(ext.file, options))?;
                require(self.sees(ext.file, Some(message.file)))?;
                found = true;
            }
        }
        if !found && !optional {
            return Err(Error::InvalidExtension);
        }
        Ok(found)
    }

    fn payload(&self, short: &str, size: usize) -> Result<&Message, Error> {
        let Some(msg) = self.message(&qualified(&self.extension_package, short)) else {
            return Err(Error::InvalidExtension);
        };
        if msg.map_entry || msg.fields.len() != size {
            return Err(Error::InvalidExtension);
        }
        Ok(msg)
    }

    fn member(
        &self,
        msg: &Message,
        tag: u32,
        name: &str,
        kind: u8,
        repeated: bool,
        ty: &str,
        arm: &str,
    ) -> Result<(), Error> {
        let Some(field) = msg.field(tag) else {
            return Err(Error::InvalidExtension);
        };
        if field.name != name || field.kind != kind || field.repeated != repeated || field.delimited
        {
            return Err(Error::InvalidExtension);
        }
        match &field.real_oneof {
            Some(oneof) => require(oneof == arm)?,
            None => require(arm.is_empty())?,
        }
        match &field.type_name {
            Some(actual) => {
                require(*actual == qualified(&self.extension_package, ty))?;
                if kind == 11 {
                    let Some(other) = self.message(actual) else {
                        return Err(Error::InvalidExtension);
                    };
                    require(self.sees(msg.file, Some(other.file)))?;
                }
                Ok(())
            }
            None => require(ty.is_empty()),
        }
    }

    fn variant(&self, ty: &str, number: i32, name: &str) -> Result<(), Error> {
        let symbol = qualified(&self.extension_package, ty);
        let Some(kind) = self.enumeration(&symbol) else {
            return Err(Error::InvalidExtension);
        };
        check_variant(&kind.values, number, name)
    }

    fn method_payload(&self) -> Result<(), Error> {
        let m = self.payload("MethodAuthz", 5)?;
        self.member(m, 1, "standard", 11, false, "Standard", "form")?;
        self.member(m, 2, "handler_policy", 9, false, "", "form")?;
        self.member(m, 3, "requirements", 11, true, "Requirement", "")?;
        self.member(m, 4, "item_filter", 9, false, "", "")?;
        self.member(
            m,
            5,
            "partial_success",
            14,
            false,
            "MethodAuthz.PartialSuccess",
            "",
        )?;
        let kind = "MethodAuthz.PartialSuccess";
        self.variant(kind, 0, "PARTIAL_SUCCESS_UNSPECIFIED")?;
        self.variant(kind, 1, "NEVER")?;
        self.variant(kind, 2, "ALWAYS")?;
        self.variant(kind, 3, "REQUEST_SELECTED")?;
        let standard = self.payload("Standard", 1)?;
        self.member(standard, 1, "wildcard_variables", 9, true, "", "")?;
        let r = self.payload("Requirement", 9)?;
        self.member(
            r,
            1,
            "access_class",
            14,
            false,
            "Requirement.AccessClass",
            "",
        )?;
        self.member(r, 2, "operation", 9, false, "", "")?;
        self.member(r, 3, "target_field", 9, false, "", "target")?;
        self.member(r, 4, "service_root", 11, false, "ServiceRoot", "target")?;
        self.payload("ServiceRoot", 0)?;
        self.member(r, 5, "resource_type", 9, false, "", "")?;
        self.member(r, 6, "condition", 9, false, "", "")?;
        self.member(r, 7, "explicit_grant_only", 8, false, "", "")?;
        self.member(r, 8, "wildcard_variables", 9, true, "", "")?;
        self.member(r, 9, "parent_target", 8, false, "", "")?;
        let class = "Requirement.AccessClass";
        self.variant(class, 0, "ACCESS_CLASS_UNSPECIFIED")?;
        self.variant(class, 1, "READ")?;
        self.variant(class, 2, "CREATE")?;
        self.variant(class, 3, "UPDATE")?;
        self.variant(class, 4, "DELETE")?;
        self.variant(class, 5, "ADMIN")?;
        self.variant(class, 6, "EXECUTE")
    }

    fn guard_payload(&self) -> Result<(), Error> {
        let g = self.payload("FieldAuthz", 3)?;
        self.member(
            g,
            1,
            "access_class",
            14,
            false,
            "FieldAuthz.AccessClass",
            "",
        )?;
        self.member(g, 2, "operation", 9, false, "", "")?;
        self.member(g, 3, "explicit_grant_only", 8, false, "", "")?;
        let class = "FieldAuthz.AccessClass";
        self.variant(class, 0, "ACCESS_CLASS_UNSPECIFIED")?;
        self.variant(class, 1, "UPDATE")?;
        self.variant(class, 2, "ADMIN")
    }

    fn check_extensions(&self) -> Result<(), Error> {
        require(!self.extension_package.is_empty())?;
        self.role(
            "method",
            self.tags.method,
            "google.protobuf.MethodOptions",
            "MethodAuthz",
            false,
        )?;
        self.role(
            "service",
            self.tags.service,
            "google.protobuf.ServiceOptions",
            "ServiceAuthz",
            false,
        )?;
        self.method_payload()?;
        let s = self.payload("ServiceAuthz", 3)?;
        self.member(s, 1, "api_service", 9, false, "", "")?;
        self.member(s, 2, "required", 8, false, "", "")?;
        self.member(s, 3, "imported_methods", 11, true, "ImportedMethod", "")?;
        let i = self.payload("ImportedMethod", 4)?;
        self.member(i, 1, "method", 9, false, "", "")?;
        self.member(i, 2, "authz", 11, false, "MethodAuthz", "")?;
        self.member(i, 3, "no_side_effects", 8, false, "", "")?;
        self.member(i, 4, "unimplemented", 8, false, "", "")?;
        if !self.core_client
            && let Some(tag) = self.tags.field
            && self.role(
                "field",
                tag,
                "google.protobuf.FieldOptions",
                "FieldAuthz",
                true,
            )?
        {
            self.guard_payload()?;
        }
        Ok(())
    }
}

fn check_variant(entries: &[(String, i32)], number: i32, name: &str) -> Result<(), Error> {
    let mut found = false;
    let mut i = 0;
    while i < entries.len() {
        if entries[i].1 == number || entries[i].0 == name {
            if found || entries[i].1 != number || entries[i].0 != name {
                return Err(Error::InvalidExtension);
            }
            found = true;
        }
        i += 1;
    }
    require(found)
}
