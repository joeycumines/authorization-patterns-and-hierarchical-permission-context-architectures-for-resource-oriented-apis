module
public import AuthzProof.CombineReads

/-! §4.2. A standard name spells the verb followed by a nonempty noun.
Only an initial lowercase ASCII letter is capitalized. The other bytes,
including a lowercase letter at the second position, must agree exactly. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules

def Titled (raw title : List Std.U8) : Prop :=
  match raw with
  | [] => title = []
  | x :: xs => ∃ y : Std.U8, title = y :: xs ∧
      (if 97 ≤ x.val ∧ x.val ≤ 122 then y.val + 32 = x.val else y = x)

def Spelling (n : List Std.U8) (verb noun : Str) : Prop :=
  noun.bytes.val ≠ [] ∧ ∃ title, Titled noun.bytes.val title ∧ n = verb.bytes.val ++ title

private def Tail (i : Nat) (raw title : List Std.U8) : Prop :=
  if i = 0 then Titled raw title else title = raw

private theorem head (i : Std.Usize) (x : Std.U8) (xs : List Std.U8) :
    ∃ y : Std.U8, (∀ z zs, Tail i.val (x::xs) (z::zs) ↔ z = y ∧ zs = xs) ∧
      ∀ (t : Slice Std.U8) (lt : i.val < t.val.length) (j : Std.Usize), j.val = i.val + 1 →
        descriptor.register.spells_loop.body t ⟨x::xs⟩ i =
          .ok (if t.val[i.val] = y then .cont (⟨xs⟩,j) else .done false) := by
  let lower := 97 ≤ x.val ∧ x.val ≤ 122
  let y : Std.U8 := ⟨x.val-32,Nat.lt_of_le_of_lt (Nat.sub_le ..) x.bound⟩
  refine ⟨if i.val = 0 ∧ lower then y else x,?_,?_⟩
  · intro z zs
    by_cases zero : i.val = 0 <;> by_cases low : lower
    · have xl : 97 ≤ x.val := low.1
      have xu : x.val ≤ 122 := low.2
      simp [Tail,Titled,zero,lower,xl,xu]
      have : z = y ↔ z.val + 32 = x.val := by
        constructor
        · rintro rfl; exact Nat.sub_add_cancel (show 32 ≤ x.val by omega)
        · intro h; apply UScalar.val_inj; dsimp [y];omega
      grind
    · simp [Tail,Titled,zero,lower] at low ⊢
      grind
    · simp [Tail,zero]
    · simp [Tail,zero]
  · intro t lt j next
    have advance := advance_known i j next
    have zero : i = ⟨0,by decide⟩ ↔ i.val = 0 := ⟨fun e => e ▸ rfl,fun h => UScalar.val_inj h⟩
    have ge : (⟨97,by decide⟩ : Std.U8) ≤ x ↔ 97 ≤ x.val := Iff.rfl
    have le : x ≤ (⟨122,by decide⟩ : Std.U8) ↔ x.val ≤ 122 := Iff.rfl
    simp only [descriptor.register.spells_loop.body,core.slice.iter.IteratorSliceIter.next_cons,bind_ok,
      zero,ge,le,lower]
    by_cases z : i.val = 0
    · by_cases l : 97 ≤ x.val
      · have sub : x - (⟨32,by decide⟩ : Std.U8) = Result.ok y :=
          UScalar.sub_of_le _ _ (show 32 ≤ x.val by omega)
        by_cases h : x.val ≤ 122
        · simp [z,l,h,sub,Slice.index_usize_of_lt t i lt,advance]; split <;> rfl
        · simp [z,l,h,Slice.index_usize_of_lt t i lt,advance]; split <;> rfl
      · simp [z,l,Slice.index_usize_of_lt t i lt,advance]; split <;> rfl
    · by_cases hit : t.val[i.val] = x <;>
        simp [z,Slice.index_usize_of_lt t i lt,advance,hit]

private theorem suffix_match (t : Slice Std.U8) (xs : List Std.U8) (i : Std.Usize)
    (fit : i.val + xs.length = t.val.length) :
    ∃ b, descriptor.register.spells_loop ⟨xs⟩ t i = .ok b ∧
      (b = true ↔ Tail i.val xs (t.val.drop i.val)) := by
  induction xs generalizing i with
  | nil =>
    have h : t.val.drop i.val = [] := List.drop_eq_nil_of_le (by simp at fit;omega)
    exact ⟨true,rfl,by simp [Tail,Titled,h]⟩
  | cons x xs ih =>
    rw [List.length_cons] at fit
    have lt : i.val < t.val.length := by omega
    let j : Std.Usize := ⟨i.val+1,Nat.lt_of_le_of_lt lt t.bound⟩
    obtain ⟨y,spec,step⟩ := head i x xs
    change ∃ b, iterate (fun p => descriptor.register.spells_loop.body t p.1 p.2)
      (xs.length+1+1) (⟨x::xs⟩,i) = .ok b ∧ _
    rw [iterate,step t lt j rfl,List.drop_eq_getElem_cons lt,spec]
    by_cases same : t.val[i.val] = y
    · rw [ite_eq_left same]
      obtain ⟨b,run,good⟩ := ih j (by dsimp [j];omega)
      exact ⟨b,run,by simpa [j,Tail,same] using good⟩
    · exact ⟨false,by rw [ite_eq_right same],by simp [same]⟩

open scoped Classical in
theorem spells_exact (name verb noun : Str)
    (room : verb.bytes.val.length + noun.bytes.val.length < UScalarTy.Usize.size) :
    descriptor.register.spells name verb noun = .ok (decide (Spelling name.bytes.val verb noun)) := by
  have fit : verb.bytes.len.val + noun.bytes.len.val < UScalarTy.Usize.size := by simpa using room
  have add := UScalar.add_of_lt verb.bytes.len noun.bytes.len fit
  have length : Spelling name.bytes.val verb noun →
      name.bytes.val.length = verb.bytes.val.length + noun.bytes.val.length := by
    rintro ⟨ne,t,h,e⟩
    rw [e,List.length_append]
    cases raw : noun.bytes.val with
    | nil => contradiction
    | cons x xs =>
      rw [raw] at h
      obtain ⟨_,rfl,_⟩ := h
      rfl
  unfold descriptor.register.spells
  simp only [core.str.Str.len,bind_ok,add]
  by_cases size : name.bytes.val.length = verb.bytes.val.length + noun.bytes.val.length
  case neg =>
    have diff : name.bytes.len ≠ ⟨_,fit⟩ := by
      intro h
      apply size
      simpa using congrArg UScalar.val h
    rw [ite_eq_left (bne_iff_ne.mpr diff),decide_eq_false (mt length size)]
  have same : name.bytes.len = ⟨_,fit⟩ := UScalar.val_inj (by simpa using size)
  rw [ite_eq_right (fun h => bne_iff_ne.mp h same)]
  have empty : core.str.Str.is_empty noun = .ok (decide (noun.bytes.val = [])) := textIsEmpty _
  rw [empty,bind_ok]
  by_cases nil : noun.bytes.val = []
  · simp [Spelling,nil]
  rw [ite_eq_right (mt of_decide_eq_true nil)]
  obtain ⟨a,b,run,whole,alen⟩ := split_at_spec name.bytes verb.bytes.len (by simp;omega)
  simp only [core.str.Str.as_bytes,bind_ok,run,equalBytes]
  have la : a.val.length = verb.bytes.val.length := by simpa using alen
  have iff : Spelling name.bytes.val verb noun ↔ a.val = verb.bytes.val ∧ Titled noun.bytes.val b.val := by
    constructor
    · rintro ⟨_,t,h,e⟩
      have pair := List.append_inj (whole.trans e) la
      exact ⟨pair.1,pair.2.symm ▸ h⟩
    · rintro ⟨h,t⟩; exact ⟨nil,b.val,t,by rw [← h,whole]⟩
  by_cases start : a.val = verb.bytes.val
  · have rest : 0 + noun.bytes.val.length = b.val.length := by
      rw [← whole,List.length_append] at size; omega
    obtain ⟨z,test,spec⟩ := suffix_match b noun.bytes.val ⟨0,by decide⟩ rest
    have hit : z = true ↔ Spelling name.bytes.val verb noun := by simpa [iff,Tail,start] using spec
    rw [ite_eq_left (decide_eq_true start)]
    have exact_hit : z = decide (Spelling name.bytes.val verb noun) :=
      Bool.eq_iff_iff.mpr (hit.trans decide_eq_true_iff.symm)
    exact test.trans (congrArg Result.ok exact_hit)
  · simp [start,iff]

#print axioms spells_exact
end AuthzProof.SchemaRules
