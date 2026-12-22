//! Accessors for the descriptor metamodel. These preserve wire order and
//! check earlier occurrences too: a valid last value does not repair a
//! malformed earlier string or a duplicate custom option (§4.2).

use super::RegistrationError as Error;
use crate::wire::{self, Field, Frame, Value};
use alloc::string::String;
use alloc::vec::Vec;

#[derive(Clone)]
pub(crate) struct Record {
    pub fields: Vec<Field>,
}

/// Unlike the descriptor metamodel, the authorization vocabulary is closed:
/// ignoring a future field could silently drop an additional requirement.
pub(super) enum Annotation {
    Service,
    ImportedMethod,
    Method,
    Standard,
    Requirement,
    ServiceRoot,
    Guard,
}

impl Annotation {
    fn recognizes(&self, field: &Field) -> bool {
        let n = field.number;
        match (self, &field.value) {
            (Self::Service, Value::Bytes(_)) => n == 1 || n == 3,
            (Self::Service, Value::Varint(_)) => n == 2,
            (Self::ImportedMethod, Value::Bytes(_)) => n == 1 || n == 2,
            (Self::ImportedMethod, Value::Varint(_)) => n == 3 || n == 4,
            (Self::Method, Value::Bytes(_)) => n >= 1 && n <= 4,
            (Self::Method, Value::Varint(_)) => n == 5,
            (Self::Standard, Value::Bytes(_)) => n == 1,
            (Self::Requirement, Value::Bytes(_)) => (n >= 2 && n <= 6) || n == 8,
            (Self::Requirement, Value::Varint(_)) => n == 1 || n == 7 || n == 9,
            (Self::Guard, Value::Bytes(_)) => n == 2,
            (Self::Guard, Value::Varint(_)) => n == 1 || n == 3,
            _ => false,
        }
    }

    pub(super) fn check(&self, record: &Record) -> Result<(), Error> {
        for field in record.fields.iter() {
            if !self.recognizes(field) {
                return Err(Error::InvalidExtension);
            }
        }
        Ok(())
    }
}

impl Field {
    // A protobuf tag names both the field and its encoding. An occurrence
    // with another encoding is unknown, not an empty string or an option.
    pub(super) fn payload(&self, number: u32) -> bool {
        self.number == number && matches!(self.value, Value::Bytes(_))
    }
}

pub(super) fn bytes(field: &Field) -> Result<&[u8], Error> {
    match &field.value {
        Value::Bytes(b) => Ok(b),
        _ => Err(Error::MalformedDescriptor),
    }
}

fn text(field: &Field) -> Result<String, Error> {
    let data = bytes(field)?;
    match String::from_utf8(data.to_vec()) {
        Ok(value) => Ok(value),
        Err(_) => Err(Error::InvalidUtf8),
    }
}

impl Record {
    pub fn parse(input: &[u8]) -> Result<Self, Error> {
        match wire::decode(input, Frame::Descriptor) {
            Ok(fields) => Ok(Self { fields }),
            Err(wire::Error::TooLarge) => Err(Error::TooLarge),
            Err(_) => Err(Error::MalformedDescriptor),
        }
    }

    pub fn has_bytes(&self, number: u32) -> bool {
        for field in self.fields.iter() {
            if field.payload(number) {
                return true;
            }
        }
        false
    }

    pub fn count_bytes(&self, number: u32) -> usize {
        let mut count = 0;
        for field in self.fields.iter() {
            if field.payload(number) {
                count += 1;
            }
        }
        count
    }

    pub fn messages(&self, number: u32) -> Result<Vec<Record>, Error> {
        let mut records = Vec::new();
        for field in self.fields.iter() {
            if field.payload(number) {
                records.push(Record::parse(bytes(field)?)?);
            }
        }
        Ok(records)
    }

    pub fn integer(&self, number: u32) -> Option<u64> {
        let mut value = None;
        for field in self.fields.iter() {
            if field.number == number
                && let Value::Varint(n) = field.value
            {
                value = Some(n);
            }
        }
        value
    }

    pub fn number(&self, number: u32) -> u64 {
        match self.integer(number) {
            Some(n) => n,
            None => 0,
        }
    }

    pub fn string(&self, number: u32) -> Result<String, Error> {
        let mut value = String::new();
        for field in self.fields.iter() {
            if field.payload(number) {
                value = text(field)?;
            }
        }
        Ok(value)
    }

    pub fn strings(&self, number: u32) -> Result<Vec<String>, Error> {
        let mut values = Vec::new();
        for field in self.fields.iter() {
            if field.payload(number) {
                values.push(text(field)?);
            }
        }
        Ok(values)
    }

    /// Singular protobuf messages merge by concatenating their wire events.
    pub fn merged(&self, number: u32) -> Result<Record, Error> {
        let mut input = Vec::new();
        for field in self.fields.iter() {
            if field.payload(number) {
                let payload = bytes(field)?;
                // Parse each occurrence separately. A truncated tail must
                // not consume bytes from the next occurrence.
                let record = Record::parse(payload)?;
                input.extend_from_slice(&record.fields);
            }
        }
        Ok(Record { fields: input })
    }

    pub fn option(&self, number: u32) -> Result<Option<Record>, Error> {
        let mut value = None;
        for field in self.fields.iter() {
            if field.payload(number) {
                if value.is_some() {
                    return Err(Error::DuplicateOption);
                }
                value = Some(Record::parse(bytes(field)?)?);
            }
        }
        Ok(value)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn presence_and_order_use_the_whole_tag() {
        let r = Record::parse(&[8, 4, 10, 1, b'a', 8, 0, 13, 0, 0, 0, 0]).unwrap();
        assert_eq!(r.integer(1), Some(0));
        assert_eq!(r.count_bytes(1), 1);
        assert_eq!(r.string(1).unwrap().as_bytes(), b"a");
        let r = Record::parse(&[8, 0]).unwrap();
        assert!(!r.has_bytes(1));
        assert!(r.string(1).unwrap().is_empty());
        assert!(r.option(1).unwrap().is_none());
        assert_eq!(Record::parse(&[10, 0]).unwrap().integer(1), None);
    }

    #[test]
    fn singular_option_is_not_an_ordinary_message_merge() {
        let r = Record::parse(&[10, 2, 8, 1, 8, 0, 10, 2, 8, 2]).unwrap();
        assert_eq!(r.option(1).err(), Some(Error::DuplicateOption));
        assert_eq!(r.merged(1).unwrap().integer(1), Some(2));
        let broken = Record::parse(&[10, 1, 8, 10, 1, 1]).unwrap();
        assert_eq!(broken.merged(1).err(), Some(Error::MalformedDescriptor));
    }
}
