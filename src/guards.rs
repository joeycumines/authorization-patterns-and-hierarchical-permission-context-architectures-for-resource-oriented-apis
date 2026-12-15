//! Writer metadata and request-only Field Guard selection (§4.5).

use crate::Text;
use crate::descriptor::{Binding, Permission};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Write {
    Create,
    Update,
    Replace,
}

pub(crate) struct Writer {
    pub operation: Write,
    pub body: Text,
    pub binding: Binding,
    pub fields: Vec<Field>,
}

pub(crate) struct Field {
    pub path: Text,
    pub message: bool,
    pub collection: bool,
    pub output_only: bool,
    pub oneof: Option<Text>,
    pub guard: Option<Permission>,
}

/// `None` means unavailable population or omitted mask, respectively.
/// `Some([])` is positive evidence of an empty set in either case.
pub(crate) struct Selection {
    pub populated: Option<Vec<Text>>,
    pub mask: Option<Vec<Text>>,
    pub upsert: bool,
}

pub(crate) struct Writes {
    pub paths: Vec<Text>,
    pub guards: Vec<Permission>,
    pub invalid: bool,
}
