//! Check layouts not attached to a local type declaration in Charon.
//! Compiled as metadata only, against the ordinary Cargo library.
#![forbid(unsafe_code)]

use authz::{Name, policy::{Evaluation, Fault}, server::Status};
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
    check::<String>(24, 8);
    check::<Name>(48, 8);
    check::<(String, bool)>(32, 8);
    check::<(String, i32)>(32, 8);
    check::<Evaluation>(208, 8);
    check::<(Evaluation, Fault)>(216, 8);
    check::<Status>(120, 8);
    check::<(usize, Status)>(128, 8);
};
