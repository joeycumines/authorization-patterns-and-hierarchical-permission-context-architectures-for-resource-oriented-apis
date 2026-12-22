module
public import AuthzProof.BinderChosen
public import AuthzProof.BinderFlags

/-! §§4.2–4.3. Two concrete item addresses may collide. In BatchCreate a
    collision additionally needs the same nonempty caller-chosen ID. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
set_option linter.deprecated.syntax false

namespace AuthzProof.Binder
open Gives Triple

def SameConcrete (a b : request.Item) : Prop :=
  ∃ x y, a.address = some (.Concrete x) ∧ b.address = some (.Concrete y) ∧ x.path = y.path

def SharedId (m : request.Message) (batch : descriptor.Batch) (i j : Std.Usize) : Prop :=
  ∃ id, ItemChosen m batch i id ∧ ItemChosen m batch j id ∧ id.bytes.val ≠ []

def Collision (m : request.Message) (d : descriptor.Method) (batch : descriptor.Batch) (items : List request.Item)
    (i j : Std.Usize) : Prop :=
  ∃ a b, items[i.val]? = some a ∧ items[j.val]? = some b ∧ SameConcrete a b ∧
    (Standard d .BatchCreate → SharedId m batch i j)

private theorem concrete_eq (a b : request.Item) :
    ∃ hit, (match a.address with
      | some (.Concrete x) =>
        match b.address with
        | some (.Concrete y) => name.Name.Insts.CoreCmpPartialEqName.eq x y
        | _ => .ok false
      | _ => .ok false) = .ok hit ∧ (hit = true ↔ SameConcrete a b) := by
  rcases left : a.address with _ | (_ | x | _ | _ | _) <;>
    rcases right : b.address with _ | (_ | y | _ | _ | _) <;>
    first
    | (refine ⟨false, rfl, ?_⟩; simp [SameConcrete, left, right]; done)
    | exact ⟨_, nameEquality _ _, by
        simp only [decide_eq_true_eq, SameConcrete, left, right, Option.some.injEq, request.Address.Concrete.injEq]
        exact ⟨fun h => ⟨_, _, rfl, rfl, h⟩, fun ⟨_, _, rfl, rfl, h⟩ => h⟩⟩

theorem same_resource (m : request.Message) (d : descriptor.Method) (batch : descriptor.Batch)
    (items : Slice request.Item) (i j : Std.Usize) (inside : i.val < items.val.length ∧ j.val < items.val.length)
    (chosen : ∀ k, Gives Eq (request.chosen_id m batch k) (ItemChosen m batch k)) :
    Gives Eq (request.same_resource m d batch items i j)
      (fun yes => yes = true ↔ Collision m d batch items.val i j) := by
  let a := items.val[i.val]'inside.1
  let b := items.val[j.val]'inside.2
  have left : items.val[i.val]? = some a := List.getElem?_eq_getElem inside.1
  have right : items.val[j.val]? = some b := List.getElem?_eq_getElem inside.2
  have ida : items.index_usize i = .ok a := Slice.index_usize_of_lt _ _ inside.1
  have idb : items.index_usize j = .ok b := Slice.index_usize_of_lt _ _ inside.2
  have collision : Collision m d batch items.val i j ↔
      SameConcrete a b ∧ (Standard d .BatchCreate → SharedId m batch i j) := by
    simp [Collision, left, right]
  obtain ⟨mode, _, test, rfl, exactMode⟩ := standard d .BatchCreate
  have create := (exactMode mode).mpr rfl
  obtain ⟨hit, matchRun, matchRule⟩ := concrete_eq a b
  have pack (b₁ : Bool) (run : request.same_resource m d batch items i j = .ok b₁)
      (means : b₁ = true ↔ Collision m d batch items.val i j) :
      Gives Eq (request.same_resource m d batch items i j)
        (fun yes => yes = true ↔ Collision m d batch items.val i j) :=
    ⟨b₁, b₁, run, rfl, fun b => ⟨fun h => Bool.eq_iff_iff.mpr (h.trans means.symm), fun h => h.symm ▸ means⟩⟩
  cases mode
  · have no := mt create.mpr Bool.false_ne_true
    refine pack hit ?_ (by rw [collision]; simp [matchRule, no])
    simp only [request.same_resource, test, bind_ok, Bool.false_eq_true, ite_false, ida, idb]
    rcases h : a.address with _ | (_ | x | _ | _ | _) <;>
      rcases k : b.address with _ | (_ | y | _ | _ | _) <;> simpa only [h, k] using matchRun
  · have yes := create.mp rfl
    obtain ⟨li, _, readLeft, rfl, leftId⟩ := chosen i
    by_cases noId : li.bytes.val = []
    · refine pack false ?_ ?_
      · simp [request.same_resource, test, readLeft, textIsEmpty, noId]
      · rw [collision]
        simp only [yes, true_implies, Bool.false_eq_true, false_iff, not_and]
        rintro _ ⟨id, seen, _, nonempty⟩
        exact nonempty ((congrArg (fun t : Str => t.bytes.val) ((leftId id).mp seen)).trans noId)
    · obtain ⟨ri, _, readRight, rfl, rightId⟩ := chosen j
      have matchId : SharedId m batch i j ↔ li = ri := by
        unfold SharedId
        constructor
        · rintro ⟨id, hl, hr, _⟩
          exact ((leftId id).mp hl).symm.trans ((rightId id).mp hr)
        · intro same
          exact ⟨li, (leftId li).mpr rfl, (rightId li).mpr same, noId⟩
      have eqTest : alloc.string.PartialEqString.eq li ri = .ok (decide (li = ri)) := textEquality _ _
      by_cases same : li = ri
      · refine pack hit ?_ (by rw [collision, matchRule]; simp [yes, matchId, same])
        simp only [request.same_resource, test, bind_ok, ite_true, readLeft, readRight, textIsEmpty,
          decide_eq_false_iff_not.mpr noId, Bool.false_eq_true, ite_false, Primitives.trait_ne_exact,
          eqTest, decide_eq_true same, Bool.not_true, ida, idb]
        rcases h : a.address with _ | (_ | x | _ | _ | _) <;>
          rcases k : b.address with _ | (_ | y | _ | _ | _) <;> simpa only [h, k] using matchRun
      · refine pack false ?_ (by rw [collision]; simp [yes, matchId, same])
        simp [request.same_resource, test, readLeft, readRight, textIsEmpty, noId,
          Primitives.trait_ne_exact, eqTest, same]

def Duplicate (m : request.Message) (d : descriptor.Method) (batch : descriptor.Batch)
    (items : List request.Item) (i : Std.Usize) : Prop :=
  ∃ j : Std.Usize, j.val < items.length ∧ j ≠ i ∧ Collision m d batch items i j

theorem duplicate (m : request.Message) (d : descriptor.Method) (batch : descriptor.Batch)
    (items : Slice request.Item) (i : Std.Usize) (inside : i.val < items.val.length)
    (chosen : ∀ k, Gives Eq (request.chosen_id m batch k) (ItemChosen m batch k)) :
    Gives Eq (request.is_duplicate m d batch items i) (fun b => b = true ↔ Duplicate m d batch items.val i) := by
  have known (j : Std.Usize) :
      ⦃⌜j.val < items.val.length⌝⦄ request.same_resource m d batch items i j
        ⦃⇓ b => ⌜b = true ↔ Collision m d batch items.val i j⌝⦄ := by
    refine total_iff.mpr fun lt => ?_
    obtain ⟨b, _, run, rfl, law⟩ := same_resource m d batch items i j ⟨inside, lt⟩ chosen
    exact ⟨b, run, (law b).mpr rfl⟩
  have len := items.bound
  have walk := loop_total (body := fun j => request.is_duplicate_loop.body m d batch items i j)
    (fun j => j.val ≤ items.val.length ∧
      ∀ k : Std.Usize, k.val < j.val → k ≠ i → ¬ Collision m d batch items.val i k)
    (fun j => items.val.length - j.val)
    (fun b => b = true ↔ Duplicate m d batch items.val i)
    (by
      intro k hk
      have lt : k < items.len → k.val < items.val.length := by
        intro h; exact items.len_val ▸ (show k.val < items.len.val from h)
      unfold request.is_duplicate_loop.body
      mvcgen [known]
      all_goals try solve | exact lt (by assumption) | (have := lt (by assumption); omega)
      · rename_i _ more different hit yes law
        exact ⟨fun _ => ⟨k, lt more, bne_iff_ne.mp different, law.mp yes⟩, fun _ => trivial⟩
      all_goals first
        | (rename UScalar.val _ = k.val + 1 => inc
           have room := lt ‹_›
           refine ⟨⟨by omega, fun j hj ne same => ?_⟩, by omega⟩
           by_cases eq : j.val = k.val
           · cases UScalar.val_inj eq
             exact (by
               first
               | exact ‹¬ _ = true› ((‹_ = true ↔ Collision m d batch items.val i k›).mpr same)
               | exact ‹¬ (k != i) = true› (bne_iff_ne.mpr ne))
           · exact hk.2 j (by omega) ne same)
        | (have stopped : ¬ k < items.len := by assumption
           have stop : ¬ k.val < items.val.length := by
             change ¬ k.val < items.len.val at stopped
             simpa using stopped
           constructor
           · intro h; cases h
           · rintro ⟨j, inside, ne, same⟩
             exact (hk.2 j (by omega) ne same).elim))
    ⟨0, by decide⟩ ⟨Nat.zero_le _, fun _ h => (Nat.not_lt_zero _ h).elim⟩
    (by simpa [LoopBound.steps] using len)
  obtain ⟨b, run, law⟩ := total walk trivial
  exact ⟨b, b, run, rfl, fun out =>
    ⟨fun h => Bool.eq_iff_iff.mpr (h.trans law.symm), fun h => h.symm ▸ law⟩⟩

#print axioms same_resource
#print axioms duplicate

end AuthzProof.Binder
