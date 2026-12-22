//! Resource options and the domains of derived operations (§4.2 rules 5–7).

use super::record::Record;
use super::{RegistrationError as Error, Resource};
use crate::{Atom, Pattern};
use alloc::string::String;
use alloc::vec::Vec;

pub(crate) fn lower_camel(name: &str) -> bool {
    let bytes = name.as_bytes();
    if bytes.is_empty() || !matches!(bytes[0], b'a'..=b'z') {
        return false;
    }
    for &b in bytes {
        if !matches!(b, b'a'..=b'z' | b'A'..=b'Z' | b'0'..=b'9') {
            return false;
        }
    }
    true
}

pub(super) fn service_name(name: &str) -> bool {
    if name.len() > 253 {
        return false;
    }
    let mut label = 0;
    let mut hyphen = false;
    for &byte in name.as_bytes() {
        match byte {
            b'.' => {
                if label == 0 || hyphen {
                    return false;
                }
                label = 0;
            }
            b'a'..=b'z' | b'0'..=b'9' => label += 1,
            b'-' if label != 0 => label += 1,
            _ => return false,
        }
        if label > 63 {
            return false;
        }
        hyphen = byte == b'-';
    }
    label != 0 && !hyphen
}

fn type_noun(bytes: &[u8]) -> bool {
    if bytes.is_empty() || !matches!(bytes[0], b'A'..=b'Z') {
        return false;
    }
    for &b in bytes {
        if !matches!(b, b'a'..=b'z' | b'A'..=b'Z' | b'0'..=b'9') {
            return false;
        }
    }
    true
}

/// A ceiling names types across APIs. Check the spelling, not whether the
/// current catalog happens to have any permissions of that type (§3.2).
pub(crate) fn ceiling_type(value: &str) -> bool {
    let mut i = 0;
    for &b in value.as_bytes() {
        if b == b'/' {
            let (service, rest) = value.split_at(i);
            let (_, noun) = rest.split_at(1);
            if !service_name(service) {
                return false;
            }
            return crate::name::equal(noun.as_bytes(), b"service") || type_noun(noun.as_bytes());
        }
        if i == 253 {
            return false;
        }
        i += 1;
    }
    false
}

impl Pattern {
    /// A singleton cannot also denote a collection. Every even-depth
    /// prefix of an ordinary child is a legitimate intermediate parent.
    fn conflicts(&self, other: &Pattern) -> bool {
        let a = self.atoms.len();
        let b = other.atoms.len();
        let common = if a < b { a } else { b };
        if a != b && common % 2 == 0 {
            return false;
        }
        let mut i = 0;
        while i < common {
            if let (Atom::Literal(x), Atom::Literal(y)) = (&self.atoms[i], &other.atoms[i]) {
                if x != y {
                    return false;
                }
            }
            i += 1;
        }
        true
    }
}

fn check_pattern(existing: &[Pattern], proposed: &Pattern) -> Result<(), Error> {
    for pattern in existing {
        if pattern.conflicts(proposed) {
            return Err(Error::ConflictingPatterns);
        }
    }
    Ok(())
}

fn check_domains(existing: &[Pattern], proposed: &[Pattern]) -> Result<(), Error> {
    for pattern in proposed {
        check_pattern(existing, pattern)?;
    }
    Ok(())
}

impl Resource {
    pub(super) fn read(message: &String, option: &Record) -> Result<Self, Error> {
        Self::read_optional(message, option, true)
    }

    pub(super) fn read_optional(
        message: &String,
        option: &Record,
        require_plural: bool,
    ) -> Result<Self, Error> {
        let resource_type = option.string(1)?;
        let parts = crate::name::parts(&resource_type);
        if parts.len() != 2 || !service_name(&parts[0]) || !type_noun(parts[1].as_bytes()) {
            return Err(Error::InvalidResource);
        }
        let plural = option.string(5)?;
        if (require_plural || !plural.is_empty())
            && (!lower_camel(&plural) || matches!(plural.as_str(), "service"))
        {
            return Err(Error::ConflictingPlural);
        }
        let name_field = option.string(3)?;
        let count = option.count_bytes(2);
        if count == 0 {
            return Err(Error::InvalidPattern);
        }
        if count > 64 {
            return Err(Error::TooManyPatterns);
        }
        let mut patterns = Vec::new();
        for text in option.strings(2)?.iter() {
            let Ok(pattern) = Pattern::parse(text) else {
                return Err(Error::InvalidPattern);
            };
            check_pattern(&patterns, &pattern)?;
            patterns.push(pattern);
        }
        Ok(Self {
            message: message.clone(),
            service: parts[0].clone(),
            noun: parts[1].clone(),
            name_field: if name_field.is_empty() {
                String::from("name")
            } else {
                name_field
            },
            resource_type,
            plural,
            patterns,
        })
    }

    pub(super) fn check_distinct(&self, resources: &[Resource]) -> Result<(), Error> {
        for other in resources {
            if self.resource_type == other.resource_type {
                return Err(Error::InvalidResource);
            }
            if self.plural == other.plural {
                return Err(Error::ConflictingPlural);
            }
            check_domains(&other.patterns, &self.patterns)?;
        }
        Ok(())
    }

    pub(super) fn allows_wildcard(&self, variable: &String) -> bool {
        for pattern in self.patterns.iter() {
            if pattern.parent().declares(variable) {
                return true;
            }
        }
        false
    }
}
