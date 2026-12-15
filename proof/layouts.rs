//! Check layouts not attached to a local type declaration in Charon.
//! Compiled as metadata only, against the ordinary Cargo library.
#![forbid(unsafe_code)]

use authz::{Text, policy::Fault, server::Status};
use std::mem::{align_of, size_of};

const fn check<T>(bytes: usize, alignment: usize) {
    assert!(size_of::<T>() == bytes);
    assert!(align_of::<T>() == alignment);
}

const _: () = {
    check::<u8>(1, 1);
    check::<bool>(1, 1);
    check::<u32>(4, 4);
    check::<i32>(4, 4);
    check::<usize>(8, 8);
    check::<(Text, bool)>(32, 8);
    check::<(Text, i32)>(32, 8);
    check::<(usize, Fault)>(16, 8);
    check::<(usize, Status)>(136, 8);
};
