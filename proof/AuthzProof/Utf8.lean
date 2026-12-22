module
public import AuthzProof.Laws

/-!
§§3.4, 4.2. The model's UTF-8 recognition and precise error offset are proved
against the scalar grammar in Aeneas.Bounded.StringLaws. Here we relate an
owned conversion to the caller's borrowed bytes (including earlier fields
of an overwritten descriptor string).

For `slice.to_vec()`, `alloc/src/slice.rs:372–460` at the pinned Rust revision
uses `Vec::with_capacity_in(len, Global)` and the bulk-copy specialization
for `u8` (`core/src/clone.rs:705–745`). A live `&[u8]` has `len ≤ isize::MAX`
(`core/src/slice/raw.rs:31`); size and alignment are both one byte, so the
requested byte count is `len` with no padding. The copy therefore needs
no capacity growth and the empty case needs no allocation. The modeled
`Slice` length bound alone does not imply this byte-layout premise. For a
nonempty copy, correspondence also requires the allocator to return
usable storage; the Lean result does not model allocation failure.
-/

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.StringBytes

theorem copy (bs : Slice Std.U8) :
    alloc.slice.Slice.to_vec core.clone.CloneU8 bs = .ok bs :=
  alloc.slice.Slice.to_vec_eq_self_iff.mpr (by intros; rfl)

theorem failure (bs : Slice Std.U8) (h : ¬ Utf8Valid bs.val) :
    ∃ e, alloc.string.String.from_utf8 bs = .ok (.Err e) := by
  obtain ⟨r,eq⟩ := alloc.string.String.from_utf8_total bs
  cases r with
  | Ok _ => exact (h (alloc.string.String.from_utf8_ok_iff.mp eq).2).elim
  | Err e => exact ⟨e,eq⟩

theorem parse_total (bs : Slice Std.U8) :
    (Utf8Valid bs.val ∧ alloc.string.String.from_utf8 bs = .ok (.Ok ⟨bs⟩)) ∨
    (¬ Utf8Valid bs.val ∧ ∃ e, alloc.string.String.from_utf8 bs = .ok (.Err e)) := by
  by_cases h : Utf8Valid bs.val
  · exact .inl ⟨h, alloc.string.String.from_utf8_ok_iff.mpr ⟨rfl,h⟩⟩
  · exact .inr ⟨h, failure bs h⟩

theorem success (bs : Slice Std.U8) (s : Str) :
    core.str.converts.from_utf8 bs = .ok (.Ok s) ↔ Utf8Valid bs.val ∧ s.bytes = bs := by
  rcases core.str.converts.from_utf8_spec bs with ⟨ok,valid⟩ | ⟨e,bad,_⟩
  · cases s
    simp [ok,valid,eq_comm]
  · have invalid : ¬ Utf8Valid bs.val := by
      intro valid
      have good := Utf8.scan_complete (fuel := bs.len.val) (offset := 0)
        (by simp : bs.val.length ≤ bs.len.val) valid
      simp only [core.str.converts.from_utf8, good, bind_ok] at bad
      cases bad
    simp [bad,invalid]

#print axioms parse_total
#print axioms success
end AuthzProof.StringBytes
