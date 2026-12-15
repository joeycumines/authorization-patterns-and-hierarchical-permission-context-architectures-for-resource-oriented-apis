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

theorem join (a : name.Text) (sep : Str) (b : name.Text)
    (room : a.val.length + sep.bytes.val.length + b.val.length < UScalarTy.Usize.size) :
    ∃ out, name.Text.join a sep b = .ok out ∧ out.val = a.val ++ sep.bytes.val ++ b.val := by
  have copy : alloc.vec.CloneVec.clone core.clone.CloneU8 a = .ok a :=
    alloc.vec.CloneVec.clone_eq_self_iff.mpr (by intros; rfl)
  obtain ⟨mid, first, before⟩ := extend a sep.bytes (by omega)
  obtain ⟨out, last, after⟩ := extend mid b (by rw [before, List.length_append]; exact room)
  refine ⟨out, ?_, by rw [after, before]⟩
  simp only [name.Text.join, copy, bind_ok, core.str.Str.as_bytes_eq_ok, first, textAsBytes, last]

theorem valid_join (a : name.Text) (sep : Str) (b : name.Text)
    (room : a.val.length + sep.bytes.val.length + b.val.length < UScalarTy.Usize.size)
    (ha : Utf8Valid a.val) (hs : Utf8Valid sep.bytes.val) (hb : Utf8Valid b.val) :
    ∃ out, name.Text.join a sep b = .ok out ∧ Utf8Valid out.val ∧
      out.val = a.val ++ sep.bytes.val ++ b.val := by
  obtain ⟨out, eq, bytes⟩ := join a sep b room
  exact ⟨out, eq, bytes.symm ▸ concatenate (concatenate ha hs) hb, bytes⟩

theorem qualified (a b : name.Text)
    (room : a.val.length + 1 + b.val.length < UScalarTy.Usize.size) :
    ∃ out, name.Text.qualified a b = .ok out ∧
      (a.val = [] ∧ out = b ∨ a.val ≠ [] ∧ out.val = a.val ++ ⟨46, by decide⟩ :: b.val) := by
  by_cases empty : a.val = []
  · exact ⟨b, by simp [name.Text.qualified, textIsEmpty, empty, textClone], .inl ⟨empty, rfl⟩⟩
  obtain ⟨out, eq, bytes⟩ := join a (Str.ofBytes [46]) b room
  exact ⟨out, by simp [name.Text.qualified, textIsEmpty, empty, eq],
    .inr ⟨empty, by rw [bytes, List.append_assoc]; rfl⟩⟩

end AuthzProof.Text
