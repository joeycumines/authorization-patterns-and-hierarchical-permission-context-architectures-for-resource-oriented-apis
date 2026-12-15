//! Raw JSON before interpretation under a protobuf schema. Preserve decimal
//! spellings, member order and aliases until the field's type is known.

use crate::Text;

pub(crate) struct Document {
    pub nodes: Vec<Value>,
    pub root: usize,
}

pub(crate) enum Value {
    Null,
    Bool(bool),
    Number(Vec<u8>),
    String(Text),
    Array(Vec<usize>),
    Object(Vec<(Text, usize)>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Error {
    TooLarge,
    TooDeep,
    TooManyMembers,
    DuplicateMember,
    InvalidUtf8,
    InvalidEscape,
    InvalidNumber,
    Syntax,
}
