# Primitive and standard-library fidelity audit

`gmake extract` (through `proof/inputs.py`) compares the files seen by Charon with the library sources.
`proof/inputs.py` joins the LLBC declaration IDs to the Lean names in the
translation map. Its inventory is in `proof/.lake/translation/`. A complete
map rules out missing local bodies, not incorrect translations. In particular
the kernel does not check rustc, LLBC generation or the correspondence of a
library model to Rust source.

## Reachable external operations

`external.tsv` lists direct calls by caller, LLBC callee ID and Rust path.
An operation outside `EXTERNALS` fails extraction. Trait dictionaries and
inline operators need review even when there is no direct call. Models and laws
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
| `alloc::string::{new,from,from_utf8,clone,push_str,as_bytes,as_str,deref,eq,ne,len,is_empty}`, `core::str::{eq,from_utf8,split_at,len,is_empty}` | `Str`, `String`, `core.str.Str`, `core.str.converts` | `StringLaws.lean`: `from_utf8_spec`, `from_utf8_ok_iff`, `from_utf8_err_iff`, `split_spec`, `push_str_ok_iff`, `push_str_fail_iff`, `views`, `Str.eq_iff` | Valid UTF-8 at `&str` entry; arbitrary bytes at `from_utf8`. No Unicode normalization. Splitting requires a scalar boundary. |
| `core::slice::contains` | `core.slice.Slice.contains` | `Membership.lean`: `exact_result`, `total`, `contains`, `u32`, `usize`; `Laws.lean`: `containsString`, `containsName` | Compare the element with the needle, not vice versa. No comparison of names by their component arrays. |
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

## Comparison with the pinned Rust library

Paths below are relative to `lib/rustlib/src/rust/library` in rustc
`739adecd444342128b4ef32cbbd8352856cb1651`. They identify which behavior
the models must preserve, independently of the model proofs.

* `alloc/src/string.rs:573` hands the entire vector to `str::from_utf8`.
  Success reuses it; failure carries both the same bytes and the first
  `Utf8Error`. `core/src/str/validations.rs:126` distinguishes truncated
  sequences from bad continuation bytes, excludes overlong encodings and
  surrogates, and limits the largest scalar to U+10FFFF. `StringLaws` checks
  the scanner against scalar byte ranges and a failure at the first invalid
  sequence. The model's raw `Str` also admits invalid byte lists; there is
  no corresponding safe Rust `&str` for those lists.
* `String::as_str` (1081) and `Deref` (2946) borrow the same bytes.
  `From<&str>` (3350) and `Clone` (2433) own a copy. Compare content,
  not capacity, pointers or shared storage (`impl_eq!`, 2788–2814).
  `push_str` (1130) extends by `string.as_bytes()`. `core/src/str/mod.rs`
  uses byte length (155), and `split_at` (861) calls `split_at_checked`
  and panics on an invalid offset. In particular, the slash in an imported
  RPC name and the ASCII brackets of `[]` are single-byte boundaries.
* `core/src/slice/mod.rs:2620` dispatches `contains` to the specializations
  in `core/src/slice/cmp.rs:351–407`. The generic scan can stop at the first
  true comparison. On the scalar paths a chunk can be compared in full;
  `u32` and `usize` equality is pure and total. Sequential short-circuiting
  is equivalent there, not a justification for reordering arbitrary `eq`
  calls. The membership laws also account for failure of an earlier `eq`.
* `alloc/src/vec/mod.rs:965,2927,3729,4116` specifies append via `push_mut`,
  removal at the old length minus one (or `None` without mutation), extension
  from `other.iter()` and cloning via `to_vec_in`. `alloc/src/slice.rs:410,446`
  clones in source order or copies a `Copy` slice. The authorization types
  have no custom destructor or observable clone side effect. Replacing a
  mutable index must retain both neighbors and length.
* The live sequence determines the cached count, reverse view and persistent
  index. `CollectionLaws` connects lookup and update to list operations;
  `SkewLaws.build_bounds` bounds the blocks and heights of a legal 64-bit
  index. These are representation facts, not estimates of kernel memory.
  `ScalarLaws.checked_eq` justifies forcing an arithmetic result before
  retaining it in a cursor. Neither cache values nor arithmetic thunks
  supply facts from the host.

## Storage, layouts and capacities

- `layouts.tsv` records LLBC layouts. `storage.tsv` gives each direct collection
  operation, element layout or conservative bound, and number of sites.
  `inputs.py` checks the layouts used by the capacity arguments (`Field` 32,
  `String` 24, `Role` 48, `Assignment` 168, `Grant` and `Rule` 136, `Status`
  120, `ItemFailure` 104 and `Evaluation` 232 bytes). `layouts.rs` checks the
  exported scalar and tuple instantiations against ordinary Cargo metadata,
  including `(Evaluation, Fault)` at 240 and `(usize, Status)` at 128 bytes.
- `Storage.lean` derives `userEnd = 0x00007FFFFE000000` from the arm64 Darwin
  `MACH_VM_MAX_ADDRESS_RAW` check in `gmake extract`, and proves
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
  `Destruct` drop glue and no user `Drop`; deallocation,
  `index_mut` old-element drops and borrow aliasing/ownership are compiler
  assumptions rather than modelled effects.

## Upstream checks

Run these checks from the root using the pinned environment:

```sh
(cd toolchain/aeneas/backends/lean && CI=1 MATHLIB_NO_CACHE_ON_UPDATE=1 \
  lake --no-cache --wfail build Aeneas.Bounded.Simulation Aeneas.Bounded.SkewLaws Aeneas.Bounded.StringLaws Aeneas.Bounded.Membership Aeneas.Bounded.Reduction)
(cd toolchain/aeneas/tests/lean && CI=1 MATHLIB_NO_CACHE_ON_UPDATE=1 \
  lake --no-cache --wfail build BoundedSlices BoundedStrings LoopPrefix BorrowedArrays)
```

The `Bounded` and `LoopExits` test modules do not build at the pinned commit.
Three proofs in one and two in the other unfold `UScalar.checked`, which now
matches on its argument. They hold unchanged once they cite
`UScalar.checked_eq` instead. Nothing in `proof/` imports them.

`Simulation.lean` supplies the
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
- The pinned dev build unwinds on checked arithmetic overflow and panic.
  `.fail` and `.exhausted` are not specified RPC refusals. Each reachable
  operation needs a totality proof excluding both outcomes. A closed reduction
  excludes them only for that input.
