//! What a trace reaches in the crate, for choosing which traces to store. The
//! feature `reach` needs the crate, and only the crate, to be compiled with
//! `-C instrument-coverage`. Without it a trace reaches nothing known.

/// Run something and list the counters of the crate that it moved.
#[cfg(feature = "reach")]
pub fn during<T>(run: impl FnOnce() -> T) -> (T, Vec<u32>) {
    unsafe extern "C" {
        fn __llvm_profile_begin_counters() -> *const u64;
        fn __llvm_profile_end_counters() -> *const u64;
        fn __llvm_profile_reset_counters();
    }
    // SAFETY: the profiling runtime owns one array of counters between the two
    // addresses for as long as the process runs. No other thread runs the crate.
    unsafe { __llvm_profile_reset_counters() };
    let value = run();
    let moved = unsafe {
        let start = __llvm_profile_begin_counters();
        let count = __llvm_profile_end_counters().offset_from_unsigned(start);
        (0..count)
            .filter(|at| start.add(*at).read_volatile() != 0)
            .map(|at| at as u32)
            .collect()
    };
    (value, moved)
}

#[cfg(not(feature = "reach"))]
pub fn during<T>(run: impl FnOnce() -> T) -> (T, Vec<u32>) {
    (run(), Vec::new())
}
