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
      | none => Result.ok false
      | some x =>
        match b.address with
        | none => Result.ok false
        | some y =>
          match x with
          | .Unbound => Result.ok false
          | .Concrete x =>
            match y with
            | .Unbound => Result.ok false
            | .Concrete y => name.Name.Insts.CoreCmpPartialEqName.eq x y
            | .Wildcard _ => Result.ok false
            | .Missing _ => Result.ok false
            | .Unknown => Result.ok false
          | .Wildcard _ => Result.ok false
          | .Missing _ => Result.ok false
          | .Unknown => Result.ok false) = .ok hit ∧ (hit = true ↔ SameConcrete a b) := by
  rcases left : a.address with _ | (_ | x | _ | _ | _) <;>
    rcases right : b.address with _ | (_ | y | _ | _ | _) <;>
    first
    | (refine ⟨false, rfl, ?_⟩; simp [SameConcrete, left, right]; done)
    | exact ⟨_, nameEquality _ _, by
        simp only [decide_eq_true_eq, SameConcrete, left, right, Option.some.injEq, request.Address.Concrete.injEq]
        exact ⟨fun h => ⟨_, _, rfl, rfl, h⟩, fun ⟨_, _, rfl, rfl, h⟩ => h⟩⟩

/-- Every item holds the ID its request chose. -/
def Identified (m : request.Message) (batch : descriptor.Batch) (items : List request.Item) : Prop :=
  ∀ (i : Std.Usize) item, items[i.val]? = some item → ItemChosen m batch i item.chosen_id

theorem same_resource_runs (d : descriptor.Method) (a b : request.Item) :
    ∃ r, request.same_resource d a b = .ok r := by
  obtain ⟨mode, _, test, _, _⟩ := standard d .BatchCreate
  obtain ⟨hit, matchRun, _⟩ := concrete_eq a b
  have eqTest : alloc.string.PartialEqString.eq a.chosen_id b.chosen_id =
      .ok (decide (a.chosen_id = b.chosen_id)) := textEquality _ _
  unfold request.same_resource
  rw [test, bind_ok]
  cases mode <;> simp only [Bool.false_eq_true, ite_false, ite_true, textIsEmpty, bind_ok, Primitives.trait_ne_exact, eqTest]
  · exact ⟨hit, matchRun⟩
  · split
    · exact ⟨_, rfl⟩
    · split
      · exact ⟨_, rfl⟩
      · exact ⟨hit, matchRun⟩

theorem same_resource (m : request.Message) (d : descriptor.Method) (batch : descriptor.Batch)
    (items : List request.Item) (i j : Std.Usize) {a b : request.Item}
    (left : items[i.val]? = some a) (right : items[j.val]? = some b)
    (chosen : ∀ k, Gives Eq (request.chosen_id m batch k) (ItemChosen m batch k)) (ids : Identified m batch items) :
    Gives Eq (request.same_resource d a b) (fun yes => yes = true ↔ Collision m d batch items i j) := by
  have collision : Collision m d batch items i j ↔
      SameConcrete a b ∧ (Standard d .BatchCreate → SharedId m batch i j) := by
    simp [Collision, left, right]
  have shared : SharedId m batch i j ↔ a.chosen_id = b.chosen_id ∧ a.chosen_id.bytes.val ≠ [] := by
    constructor
    · rintro ⟨id, hl, hr, some_id⟩
      have first := Gives.unique (chosen i) hl (ids i a left)
      have second := Gives.unique (chosen j) hr (ids j b right)
      exact ⟨first.symm.trans second, first ▸ some_id⟩
    · exact fun ⟨same, some_id⟩ => ⟨a.chosen_id, ids i a left, same ▸ ids j b right, some_id⟩
  obtain ⟨mode, _, test, rfl, exactMode⟩ := standard d .BatchCreate
  have create := (exactMode mode).mpr rfl
  obtain ⟨hit, matchRun, matchRule⟩ := concrete_eq a b
  have pack (b₁ : Bool) (run : request.same_resource d a b = .ok b₁)
      (means : b₁ = true ↔ Collision m d batch items i j) :
      Gives Eq (request.same_resource d a b) (fun yes => yes = true ↔ Collision m d batch items i j) :=
    ⟨b₁, b₁, run, rfl, fun b => ⟨fun h => Bool.eq_iff_iff.mpr (h.trans means.symm), fun h => h.symm ▸ means⟩⟩
  cases mode
  · have no := mt create.mpr Bool.false_ne_true
    refine pack hit ?_ (by rw [collision]; simp [matchRule, no])
    simp only [request.same_resource, test, bind_ok, Bool.false_eq_true, ite_false]
    exact matchRun
  · have yes := create.mp rfl
    have eqTest : alloc.string.PartialEqString.eq a.chosen_id b.chosen_id =
        .ok (decide (a.chosen_id = b.chosen_id)) := textEquality _ _
    by_cases noId : a.chosen_id.bytes.val = []
    · refine pack false ?_ (by rw [collision, shared]; simp [yes, noId])
      simp [request.same_resource, test, textIsEmpty, noId]
    · by_cases same : a.chosen_id = b.chosen_id
      · refine pack hit ?_ (by rw [collision, matchRule, shared]; simp [yes, same, same ▸ noId])
        simp only [request.same_resource, test, bind_ok, ite_true, textIsEmpty,
          decide_eq_false_iff_not.mpr noId, Bool.false_eq_true, ite_false, Primitives.trait_ne_exact,
          eqTest, decide_eq_true same, Bool.not_true]
        exact matchRun
      · refine pack false ?_ (by rw [collision, shared]; simp [yes, same])
        simp [request.same_resource, test, textIsEmpty, noId, Primitives.trait_ne_exact, eqTest, same]

def Duplicate (m : request.Message) (d : descriptor.Method) (batch : descriptor.Batch)
    (items : List request.Item) (i : Std.Usize) : Prop :=
  ∃ j : Std.Usize, j.val < items.length ∧ j ≠ i ∧ Collision m d batch items i j

theorem duplicate (m : request.Message) (d : descriptor.Method) (batch : descriptor.Batch)
    (items : Slice request.Item) (i : Std.Usize) (inside : i.val < items.val.length)
    (chosen : ∀ k, Gives Eq (request.chosen_id m batch k) (ItemChosen m batch k)) (ids : Identified m batch items.val) :
    Gives Eq (request.is_duplicate d items i) (fun b => b = true ↔ Duplicate m d batch items.val i) := by
  have known (a b : request.Item) :
      ⦃⌜True⌝⦄ request.same_resource d a b
        ⦃⇓ r => ⌜∀ j : Std.Usize, items.val[i.val]? = some a → items.val[j.val]? = some b →
          (r = true ↔ Collision m d batch items.val i j)⌝⦄ := by
    refine total_iff.mpr fun _ => ?_
    by_cases here : ∃ j : Std.Usize, items.val[i.val]? = some a ∧ items.val[j.val]? = some b
    · obtain ⟨j, left, right⟩ := here
      obtain ⟨r, _, run, rfl, _⟩ := same_resource m d batch items.val i j left right chosen ids
      refine ⟨r, run, fun k left right => ?_⟩
      obtain ⟨r', _, run', rfl, law⟩ := same_resource m d batch items.val i k left right chosen ids
      cases run.symm.trans run'
      exact (law r).mpr rfl
    · obtain ⟨r, run⟩ := same_resource_runs d a b
      exact ⟨r, run, fun j left right => (here ⟨j, left, right⟩).elim⟩
  have len := items.bound
  have walk := loop_total (body := fun j => request.is_duplicate_loop.body d items i j)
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
      · rename_i more different _ first _ second _ yes law
        exact ⟨fun _ => ⟨k, lt more, bne_iff_ne.mp different, (law k first second).mp yes⟩, fun _ => trivial⟩
      all_goals first
        | (rename UScalar.val _ = k.val + 1 => inc
           have room := lt ‹_›
           refine ⟨⟨by omega, fun j hj ne same => ?_⟩, by omega⟩
           by_cases eq : j.val = k.val
           · cases UScalar.val_inj eq
             exact (by
               first
               | (rename ∀ _, _ → _ → _ => law
                  exact ‹¬ _ = true› ((law k (by assumption) (by assumption)).mpr same))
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
