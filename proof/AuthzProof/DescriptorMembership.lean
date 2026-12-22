module
public import AuthzProof.Cover
public import AuthzProof.SchemaRules

/-! The same insertion operation builds the package roster, the
implemented-service set and the work queue for writable fields. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives

theorem insert_gives (out : alloc.vec.Vec Str) (value : Str)
    (room : out.val.length + 1 < UScalarTy.Usize.size) :
    ∃ b next, descriptor.push_unique_text out value = .ok (b,next) ∧
      ((value ∈ out.val ∧ b = false ∧ next = out) ∨
       (value ∉ out.val ∧ b = true ∧ next.val = out.val ++ [value])) := by
  simp only [descriptor.push_unique_text,alloc.vec.Vec.deref_eq,containsString,bind_ok]
  by_cases present : value ∈ out.val
  · exact ⟨false,out,by simp [present],.inl ⟨present,rfl,rfl⟩⟩
  have push := alloc.vec.Vec.push_of_lt out value room
  refine ⟨true,_,?_,.inr ⟨present,rfl,alloc.vec.Vec.push_eq_ok_iff.mp push⟩⟩
  simp [present,textClone,push]

theorem field_contains (xs : Slice Str) (t : Str) :
    ∃ b, core.slice.Slice.contains alloc.string.PartialEqString xs t = .ok b ∧
      (b = true ↔ t ∈ xs.val) := ⟨_,containsString xs t,decide_eq_true_iff⟩

def InsertName (v : Vec Str) (name : Str) : Ans (Vec Str) → Prop :=
  Pick (name ∈ v.val) (Ok v) (Adds v name Ok)

theorem insert_size {v x w} (h : InsertName v x (.Ok w)) :
    w.val.length ≤ v.val.length + 1 := by
  rcases h with ⟨_, same⟩ | ⟨_, z, eq, same⟩
  · cases same; omega
  cases same
  simp [eq]

theorem insert_exact (v : Vec Str) (x : Str)
    (room : v.val.length + 1 < UScalarTy.Usize.size) :
    ∃ b w, descriptor.push_unique_text v x = .ok (b,w) ∧
      ∀ o, InsertName v x o ↔ o = .Ok w := by
  obtain ⟨b,w,run,spec⟩ := insert_gives v x room
  refine ⟨b,w,run,?_⟩
  unfold InsertName
  rcases spec with ⟨mem, _, rfl⟩ | ⟨fresh, _, eq⟩
  · rw [pick_true mem]; intro; rfl
  rw [pick_false fresh]
  intro o
  refine ⟨?_, fun h => ⟨w,eq,h⟩⟩
  rintro ⟨z, ez, h⟩
  rw [show w = z from Slice.val_inj (eq.trans ez.symm)]
  exact h

end AuthzProof.SchemaRules
