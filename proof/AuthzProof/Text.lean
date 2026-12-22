module
public import AuthzProof.Prefix
public import AuthzProof.Utf8

/-! Representation lemmas for joining descriptor symbols and permission keys.
    Every concatenation has two obligations: the final byte count must fit
    and each character boundary must be preserved. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.Text

theorem concatenate {xs ys : List Std.U8} (a : Utf8Valid xs) (b : Utf8Valid ys) :
    Utf8Valid (xs ++ ys) := by
  induction a with
  | nil => exact b
  | cons h _ ih => rw [List.append_assoc]; exact .cons h ih

theorem extend (a b : Slice Std.U8) (room : a.val.length + b.val.length < UScalarTy.Usize.size) :
    ∃ out, alloc.vec.Vec.extend_from_slice core.clone.CloneU8 a b = .ok out ∧
      out.val = a.val ++ b.val := by
  exact ⟨⟨a.val ++ b.val, by simpa using room⟩,
    alloc.vec.Vec.extend_from_slice_of_identity (by intros; rfl) room rfl, rfl⟩

theorem append (a b : Str)
    (room : a.bytes.val.length + b.bytes.val.length < UScalarTy.Usize.size) :
    ∃ out, alloc.string.String.push_str a b = .ok out ∧
      out.bytes.val = a.bytes.val ++ b.bytes.val :=
  ⟨⟨⟨a.bytes.val ++ b.bytes.val, by simpa using room⟩⟩,
    alloc.string.String.push_str_ok_iff.mpr rfl, rfl⟩

theorem qualified (a b : Str)
    (room : a.bytes.val.length + 1 + b.bytes.val.length < UScalarTy.Usize.size) :
    ∃ out, descriptor.qualified a b = .ok out ∧
      (a.bytes.val = [] ∧ out = b ∨ a.bytes.val ≠ [] ∧
       out.bytes.val = a.bytes.val ++ ⟨46, by decide⟩ :: b.bytes.val) := by
  have empty : core.str.Str.is_empty a = .ok (decide (a.bytes.val = [])) := textIsEmpty a
  by_cases h : a.bytes.val = []
  · exact ⟨b, by simp [descriptor.qualified, empty, h, alloc.string.String.from_str], .inl ⟨h,rfl⟩⟩
  obtain ⟨stem,first,before⟩ := append a (Str.ofBytes [46])
    (by change a.bytes.val.length + 1 < _; omega)
  obtain ⟨out,last,after⟩ := append stem b (by rw [before,List.length_append]; exact room)
  exact ⟨out, by simp [descriptor.qualified, empty, h, alloc.string.String.from_str, first, last],
    .inr ⟨h, by rw [after, before, List.append_assoc]; rfl⟩⟩

end AuthzProof.Text
