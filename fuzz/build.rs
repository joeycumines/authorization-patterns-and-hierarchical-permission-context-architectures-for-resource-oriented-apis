//! LibAFL looks for an entry point of the target's own and does without one.
//! Apple's linker has to be told that it may be missing.

fn main() {
    println!("cargo::rerun-if-changed=build.rs");
    let set = |name: &str| std::env::var_os(name).is_some();
    if set("CARGO_FEATURE_LIBAFL") && set("CARGO_CFG_TARGET_VENDOR") {
        println!("cargo::rustc-link-arg-bins=-Wl,-U,_libafl_main");
    }
}
