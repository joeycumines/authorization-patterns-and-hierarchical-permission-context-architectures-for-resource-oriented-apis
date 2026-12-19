# Primitive and standard-library fidelity audit

This audit covers the exact final extraction (`proof/.lake/translation/`) produced
from the byte-matched `src/` tree by the pinned rustc MIR -> Charon LLBC ->
Aeneas Lean pipeline (`proof/extract.sh`). The kernel checks the translated
definitions; the assumptions below identify what the translation, compiler,
target, allocator and host supply.

## Reachable external operations

`inputs.py` found 8,431 direct external call sites in 33 distinct operations
(`external.tsv`). Every operation is in the explicit `EXTERNALS` whitelist in
`proof/inputs.py`; no unknown external operation is accepted. Models and laws
live in `toolchain/aeneas/backends/lean/Aeneas/Bounded/` and the companion laws
in `proof/AuthzProof/Primitives.lean` and `proof/AuthzProof/Storage.lean`.

| Operation (sites) | Bounded model | Correspondence / laws | Use-site evidence / residual assumption |
|---|---|---|---|
| `alloc::vec::{deref,new,len,is_empty,push,pop,clone,extend_from_slice,index,index_mut}` | `Collections.lean` (`Slice`/`Vec` live-element view) | `CollectionLaws.lean` (push/pop/clone/extend/index exact `ok/fail/exhausted` equations), `Capacity.lean` arithmetic, `Storage.lean` byte/interval bounds | Count/length preconditions are proved at the use sites (`Vec.push_of_lt`, `extend_from_slice_of_identity`, `clone_eq_self_iff`); capacity arithmetic is available (`Capacity.vec_*`), allocator success and actual buffer growth are runtime assumptions, see below. |
| `core::slice::{len,is_empty,iter,split_at,index}` | `Collections.lean`, `Slice.lean`, `Slice.index_usize` | `CollectionLaws.lean` slice/iterator laws; `Slice.split_at_spec`/`split_at_fail`; `AuthzProof/Primitives.lean` `slice_is_empty_exact`; bounds helpers in `Field.lean`, `Frame.lean`, `Prefix.lean` | Index/split calls are guarded by proved bounds; out-of-bounds maps to `.fail .arrayOutOfBounds`, never a Rust `Err` value. |
| `core::slice::iter::next`, `core::slice::iter::into_iter`, `core::iter::collect::into_iter` | `IteratorSliceIter.next` / `Slice.iter` | `CollectionLaws.lean` next/iter laws and loop budgets (`loop_scan_*`); blanket `collect::into_iter` is erased by the Aeneas prepass (`PrePasses.ml:1876-1914`) as the Rust identity conversion | Loop budget obligations are discharged by the `Runs`/`iterate_eq` laws in `AuthzProof`; erasure is a documented translation assumption, not a Bounded definition. |
| `core::result::{branch,from_residual}`, `FromSame`, `core::option::{is_some,is_none,as_ref,clone}` | `Slice.lean`, `Collections.lean` | `Primitives.lean` `branch_exact`, `from_same`, `from_residual_same`; `CollectionLaws.lean` option laws | Exact reducible models; `Never` has no constructors, so residual conversion cannot fabricate success. |
| `core::cmp::{eq,ne}`, `PartialEq` trait default, `Eq::assert_fields_are_eq` | `Bounded.lean`, `Primitives.lean`, generated `read_discriminant` | `Primitives.lean` `uscalar_eq_iff`, `uscalar_lt_iff`, `uscalar_le_iff`, `iscalar_*`, `trait_ne_exact`, `shared_eq/ne`, `assert_fields_default`; discriminant laws `access_class_read`, `verdict_read`, `profile_read`, `access_class_eq_iff`, `verdict_eq_iff`, `fence_error_eq_iff` | Scalar comparisons compile to Lean literal/decisive equality and ordering instances; the `val`-iff laws substantiate the intended Rust primitive semantics. Discriminants are the Rust declaration-order zero-based tags generated from LLBC variant metadata. |
| `core::clone::impls::clone` | `CloneBool/U8/U32/U64` in `Collections.lean` | `Primitives.lean` `clone_bool/u8/u32/u64`; `CollectionLaws.lean` `CloneU8` | Identity for the copy scalar types used by the library. |
| `core::array::as_slice`, `Array.make`, `Std.Array.empty` | `Array.lean` | `Primitives.lean` `array_to_slice_val`, `array_make_val`, `array_empty_val`, `array_make_to_slice`; `Array.to_slice_length` | Array literals are static slices in the model; borrow/alias identity and backing storage are compile-time/translation assumptions. |
| `alloc::slice::to_vec` | alias of `CloneVec.clone` | `CollectionLaws.lean` `to_vec_*`; `Capacity.slice_to_vec` | Same clone/capacity/allocator note as `Vec.clone`; used only where element clone is identity or proven total. |
| `core::str::as_bytes`, `core::fmt::{write_str,debug_c_like_enum_write_str}` | `Format.lean` | `FormatLaws.lean` as_bytes/write_str/debug laws and closed reductions; `AuthzProof/Primitives.lean` `from_same` | `Str` is raw bytes in the model; valid UTF-8 is a Rust source invariant, not a Lean type invariant. Formatter replies/calls are an explicit host-sink abstraction. Generated `Debug` impls are not on authorization result paths; their sink semantics is not claimed beyond FormatLaws. |

Inline (non-`external.tsv`) primitives audited separately:

- **Checked scalar arithmetic/casts** (`+ - * / %`, width casting, bool casts):
  `Scalar.lean` and `ScalarLaws.lean` characterize overflow, `MIN % -1`,
  divide-by-zero, wraps/casts and comparisons; failures return
  `.fail .integerOverflow/.divisionByZero`, whereas Rust normally panics under
  the pinned dev profile. Rust tests and this audit treat panic/overflow as a
  panic-freedom obligation on the reachable domain, not as a library `Err`.
- **Index intrinsics** (`core::slice::index::_::index`, `index_mut`) lower to
  `Slice.index_usize`/`Slice.index_mut_usize` (`ExtractBase.ml:1276-1279`);
  `index_mut` is used only with scalar `usize` indices (checked in
  `inputs.py`), and assignment ignores old-value drop glue in the model.
- **`with_capacity`** appears in `Capacity.lean` only as a modelled arithmetic
  operation (`to_vec`/`clone` start empty); it is not a reachable external call
  in `external.tsv` for this extraction.

## Storage, layouts and capacities

- `layouts.tsv` records 154 concrete types; the largest is
  `authz::descriptor::Method` (592 bytes, 8-byte alignment). Every local type
  is `≤ 1024` bytes (`inputs.py` rejects anything larger).
- `storage.tsv` records 737 rows / 1,507 collection sites across 83 distinct
  element types; every element layout is `≤ 592` bytes. Frozen numeric layouts
  in `inputs.py` (`Field 32`, `Text 24`, `Role 48`, `Assignment 144`,
  `Grant 112`, `Rule 112`) and scalar/tuple layouts in `layouts.rs` are checked
  against the ordinary Cargo metadata.
- `Storage.lean` derives `userEnd = 0x00007FFFFE000000` from the arm64 Darwin
  `MACH_VM_MAX_ADDRESS_RAW` check in `extract.sh`, and proves
  `two_intervals`, `push_backed`, `extend_backed`, `frame_growth`,
  `field_copy`, `field_capacity` and `expanded_key_capacity`. `Capacity.lean`
  proves amortized-growth arithmetic and `vec_new/vec_clone/slice_to_vec/
  vec_push/vec_extend_from_slice/vec_pop` laws.
- Some public proofs (`Ceiling.lean` byte capacity, `NameBytes.lean`
  serialization capacity, `Resolver.lean` addressable resolver state) thread
  `VecState`/`LengthFits`/`Addressable`; other reachable mutation proofs use
  the live-count `Vec.push_of_lt`/`extend_from_slice_of_identity` laws with
  proved count bounds. All such sites rest on the same layout bound (≤ 1024
  bytes) and on the runtime resource premise below.
- **Runtime/allocator premise:** the Lean collection is a live-element list;
  size growth does not model allocator failure, OOM/abort, stack limits,
  reallocation addresses, unwinding, deallocation or nested clone failures.
  The OS/compiler must preserve the checked user-address bound; the host must
  provide enough memory for the admitted limits. A valid layout does not prove
  allocation success.
- **Drop/aliasing premise:** `inputs.py` accepts only compiler-generated
  `Destruct` drop glue (103 bodies) and no user `Drop`; deallocation,
  `index_mut` old-element drops and borrow aliasing/ownership are compiler
  assumptions rather than modelled effects. Four erased aliases are reported.

## Upstream Bounded use-site proofs re-run

The pinned toolchain sources were built and the following proofs/reductions were
re-checked after the final extraction:

```sh
(cd toolchain/aeneas/backends/lean && CI=1 MATHLIB_NO_CACHE_ON_UPDATE=1 \\
  lake build Aeneas.Bounded.Simulation)
(cd toolchain/aeneas/tests/lean && CI=1 MATHLIB_NO_CACHE_ON_UPDATE=1 \\
  lake build Bounded BoundedSlices LoopPrefix LoopExits BorrowedArrays)
```

Both commands succeeded (the tests/lean target includes the handwritten
`Bounded/Properties.lean`, `BoundedSlices/Properties.lean`,
`LoopPrefix/Properties.lean`, `LoopExits/Properties.lean` and
`BorrowedArrays/Properties.lean`; 61 jobs). `Simulation.lean` supplies the
unbounded-vs-bounded run correspondence (`iterate_simulates`,
`iterate_corresponds_iff`, `loop_div_iff_all_exhausted`). `VecInsert` and
`VecMethods` are ordinary-Aeneas tests; `Vec::insert` is not reachable in this
extraction.

## Notes and remaining primitive implications

- `Str`/`Formatter` correspondence is an abstraction boundary: `Str.as_bytes`
  is the byte view and formatter replies/calls are scripted. The generated
  Debug impls are not used by authorization decisions; no kernel claim is made
  about a real formatting sink.
- Capacity/layout arithmetic is proved in the modules above, but not every
  individual mutation site in `AuthzProof` invokes `Capacity.vec_push` or
  `Storage.push_backed`; the shared layout audit and live-count bounds justify
  the model, while allocation success remains a runtime assumed premise.
- The primitive models model panic/overflow as `.fail`, whereas the pinned dev
  Rust build unwinds on arithmetic overflow/panic; kernel totality/panic
  freedom for reachable inputs is established by the universal/reduction
  proofs, and no Rust panic is treated as a specified library refusal.
