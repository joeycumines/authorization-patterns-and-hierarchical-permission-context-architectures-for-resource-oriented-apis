//! Resource options and the domains of derived operations (§4.2 rules 5–7).

use super::record::Record;
use super::{RegistrationError as Error, Resource};
use crate::{Atom, Pattern, Text, name::valid_segment};

pub(crate) fn lower_camel(name: &Text) -> bool {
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

pub(super) fn service_name(name: &Text) -> bool {
    if name.as_bytes().len() > 253 {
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
pub(crate) fn ceiling_type(value: &Text) -> bool {
    let mut service = Vec::new();
    for &b in value.as_bytes() {
        if b == b'/' {
            let Ok(prefix) = Text::parse(&service) else {
                return false;
            };
            if !service_name(&prefix) {
                return false;
            }
            let (_, noun) = value.as_bytes().split_at(service.len() + 1);
            return crate::name::equal(noun, b"service") || type_noun(noun);
        }
        if service.len() == 253 {
            return false;
        }
        service.push(b);
    }
    false
}

fn token(bytes: &[u8]) -> bool {
    if !valid_segment(bytes) {
        return false;
    }
    for &b in bytes {
        if matches!(b, b'{' | b'}' | b'*') {
            return false;
        }
    }
    true
}

fn variable(segment: &Text) -> Result<Text, Error> {
    let bytes = segment.as_bytes();
    if bytes.len() < 3 || bytes[0] != b'{' || bytes[bytes.len() - 1] != b'}' {
        return Err(Error::InvalidPattern);
    }
    let (_, rest) = bytes.split_at(1);
    let (name, _) = rest.split_at(rest.len() - 1);
    if !token(name) {
        return Err(Error::InvalidPattern);
    }
    match Text::parse(name) {
        Ok(name) => Ok(name),
        Err(_) => Err(Error::InvalidUtf8),
    }
}

impl Pattern {
    fn declares(&self, variable: &Text) -> bool {
        for atom in self.atoms.iter() {
            if let Atom::Id(id) = atom {
                if id == variable {
                    return true;
                }
            }
        }
        false
    }

    pub(super) fn parse(pattern: &Text) -> Result<Self, Error> {
        let mut result = Self { atoms: Vec::new() };
        let mut size = 0;
        for segment in pattern.parts().iter() {
            let index = result.atoms.len();
            if index == 256 {
                return Err(Error::InvalidPattern);
            }
            if index != 0 {
                size += 1;
            }
            let atom = if index % 2 == 0 {
                if !token(segment.as_bytes()) {
                    return Err(Error::InvalidPattern);
                }
                size += segment.as_bytes().len();
                Atom::Literal(segment.clone())
            } else {
                let name = variable(segment)?;
                if result.declares(&name) {
                    return Err(Error::InvalidPattern);
                }
                // Count the shortest ID, not the length of its placeholder.
                size += 1;
                Atom::Id(name)
            };
            if size > 65_536 {
                return Err(Error::InvalidPattern);
            }
            result.atoms.push(atom);
        }
        Ok(result)
    }

    /// The resource above drops a collection and its ID, or only the literal
    /// of a singleton (§4.2). A range holds supplied IDs as literals, so the
    /// depth tells the two apart, as it does for a name.
    pub(crate) fn parent(&self) -> Pattern {
        let mut atoms = self.atoms.clone();
        let singleton = atoms.len() % 2 == 1;
        atoms.pop();
        if !singleton {
            atoms.pop();
        }
        Pattern { atoms }
    }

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
    pub(super) fn read(message: &Text, option: &Record) -> Result<Self, Error> {
        Self::read_optional(message, option, true)
    }

    pub(super) fn read_optional(
        message: &Text,
        option: &Record,
        require_plural: bool,
    ) -> Result<Self, Error> {
        let resource_type = option.string(1)?;
        let parts = resource_type.parts();
        if parts.len() != 2 || !service_name(&parts[0]) || !type_noun(parts[1].as_bytes()) {
            return Err(Error::InvalidResource);
        }
        let plural = option.string(5)?;
        if require_plural && (!lower_camel(&plural) || plural.is(b"service")) {
            return Err(Error::ConflictingPlural);
        }
        if !plural.is_empty() && (!lower_camel(&plural) || plural.is(b"service")) {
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
            let pattern = Pattern::parse(text)?;
            check_pattern(&patterns, &pattern)?;
            patterns.push(pattern);
        }
        Ok(Self {
            message: message.clone(),
            service: parts[0].clone(),
            noun: parts[1].clone(),
            name_field: if name_field.is_empty() {
                Text::from("name")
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

    pub(super) fn allows_wildcard(&self, variable: &Text) -> bool {
        for pattern in self.patterns.iter() {
            if pattern.parent().declares(variable) {
                return true;
            }
        }
        false
    }

    pub(super) fn parents(&self) -> Vec<Pattern> {
        let mut domains = Vec::new();
        for pattern in self.patterns.iter() {
            let parent = pattern.parent();
            if !overlaps_any(&domains, &parent) {
                domains.push(parent);
            }
        }
        domains
    }
}

fn overlaps_any(patterns: &[Pattern], candidate: &Pattern) -> bool {
    for pattern in patterns {
        if pattern.overlaps(candidate) {
            return true;
        }
    }
    false
}
