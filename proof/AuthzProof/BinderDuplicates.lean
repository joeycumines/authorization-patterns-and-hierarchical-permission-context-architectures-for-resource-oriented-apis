module
public import AuthzProof.BinderChosen
public import AuthzProof.BinderFlags

/-! §§4.2–4.3. Two concrete item addresses may collide. In BatchCreate a
    collision additionally needs the same nonempty caller-chosen ID. An item
    with an answer of its own is not told where the hidden name of another leads. -/

@[expose] public section
open Aeneas.Bounded authz
set_option linter.deprecated.syntax false

namespace AuthzProof.Binder
open Gives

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

/-- The answers about other items may depend on where this item's name leads. -/
def Told (isPartial : Bool) (items : List request.Item) (j : Std.Usize) : Prop :=
  isPartial = true → ∀ b, items[j.val]? = some b → b.hidden = false

def Duplicate (m : request.Message) (d : descriptor.Method) (batch : descriptor.Batch)
    (items : List request.Item) (isPartial : Bool) (i : Std.Usize) : Prop :=
  ∃ j : Std.Usize, j.val < items.length ∧ j ≠ i ∧ Told isPartial items j ∧ Collision m d batch items i j

private theorem told_test (items : Slice request.Item) (isPartial : Bool) (j : Std.Usize) (inside : j.val < items.val.length) :
    ∃ r, (if isPartial = true then do
        let it ← Slice.index_usize items j
        .ok (Bool.not it.hidden)
      else .ok true) = .ok r ∧ (r = true ↔ Told isPartial items.val j) := by
  cases isPartial with
  | false => exact ⟨true, rfl, by simp [Told]⟩
  | true =>
    refine ⟨!items.val[j.val].hidden, by simp [Slice.index_usize_of_lt items j inside], ?_⟩
    simp [Told, List.getElem?_eq_getElem inside]

private theorem duplicate_scan (m : request.Message) (d : descriptor.Method) (batch : descriptor.Batch)
    (items : Slice request.Item) (isPartial : Bool) (i : Std.Usize) (inside : i.val < items.val.length)
    (chosen : ∀ k, Gives Eq (request.chosen_id m batch k) (ItemChosen m batch k)) (ids : Identified m batch items.val) :
    ∀ (n : Nat) (k : Std.Usize), k.val ≤ items.val.length → items.val.length - k.val = n →
      ∃ steps b, steps ≤ n + 1 ∧
        Runs (fun other => request.is_duplicate_loop.body d items isPartial i other) k steps (.ok b) ∧
        (b = true ↔ ∃ j : Std.Usize, k.val ≤ j.val ∧ j.val < items.val.length ∧ j ≠ i ∧ Told isPartial items.val j ∧
          Collision m d batch items.val i j) := by
  intro n
  induction n with
  | zero =>
    intro k le eq
    have stop : ¬ k < items.len := by change ¬ k.val < items.len.val; rw [items.len_val]; omega
    refine ⟨1, false, by decide, .done (by simp [request.is_duplicate_loop.body, stop]), ?_⟩
    constructor
    · nofun
    · rintro ⟨j, le', lt, _⟩; omega
  | succ n ih =>
    intro k le eq
    have lt : k.val < items.val.length := by omega
    have more : k < items.len := by change k.val < items.len.val; rwa [items.len_val]
    have room : k.val + 1 < UScalarTy.Usize.size := Nat.lt_of_le_of_lt lt items.bound
    let next : Std.Usize := ⟨k.val + 1, room⟩
    have inc : (k + (⟨1, by decide⟩ : Std.Usize) : Result Std.Usize) = .ok next := UScalar.add_of_lt k ⟨1, by decide⟩ room
    obtain ⟨told, test, tells⟩ := told_test items isPartial k lt
    obtain ⟨same, _, run, rfl, collides⟩ :=
      same_resource m d batch items.val i k (List.getElem?_eq_getElem inside) (List.getElem?_eq_getElem lt) chosen ids
    have hit : same = true ↔ Collision m d batch items.val i k := (collides same).mpr rfl
    have atI : Slice.index_usize items i = .ok items.val[i.val] := Slice.index_usize_of_lt _ _ inside
    have atK : Slice.index_usize items k = .ok items.val[k.val] := Slice.index_usize_of_lt _ _ lt
    have body : request.is_duplicate_loop.body d items isPartial i k =
        .ok (if k ≠ i ∧ told = true ∧ same = true then .done true else .cont next) := by
      unfold request.is_duplicate_loop.body
      cases isPartial <;> cases seen : items.val[k.val].hidden <;>
        simp only [atK, seen, bind_ok, Bool.false_eq_true, ite_true, ite_false, Bool.not_true, Bool.not_false, Result.ok.injEq] at test <;>
        subst test <;> cases same <;> rcases Decidable.em (k = i) with rfl | eq <;> simp_all
    by_cases here : k ≠ i ∧ told = true ∧ same = true
    · refine ⟨1, true, by omega, .done (by rw [body, ite_eq_left here]), ⟨fun _ => ?_, fun _ => rfl⟩⟩
      exact ⟨k, Nat.le_refl _, lt, here.1, tells.mp here.2.1, hit.mp here.2.2⟩
    · obtain ⟨steps, b, bound, runs, means⟩ := ih next lt (by change _ - (k.val + 1) = n; omega)
      refine ⟨steps + 1, b, by omega, .cont (by rw [body, ite_eq_right here]) runs, means.trans ?_⟩
      constructor
      · exact fun ⟨j, le, rest⟩ => ⟨j, Nat.le_of_succ_le le, rest⟩
      · rintro ⟨j, le, lt', ne, tell, clash⟩
        rcases Nat.lt_or_eq_of_le le with lt | eq
        · exact ⟨j, lt, lt', ne, tell, clash⟩
        · cases UScalar.val_inj eq
          exact (here ⟨ne, tells.mpr tell, hit.mpr clash⟩).elim

theorem duplicate (m : request.Message) (d : descriptor.Method) (batch : descriptor.Batch)
    (items : Slice request.Item) (isPartial : Bool) (i : Std.Usize) (inside : i.val < items.val.length)
    (chosen : ∀ k, Gives Eq (request.chosen_id m batch k) (ItemChosen m batch k)) (ids : Identified m batch items.val) :
    Gives Eq (request.is_duplicate d items isPartial i) (fun b => b = true ↔ Duplicate m d batch items.val isPartial i) := by
  obtain ⟨steps, b, bound, runs, means⟩ := duplicate_scan m d batch items isPartial i inside chosen ids
    items.val.length ⟨0, by decide⟩ (Nat.zero_le _) (Nat.sub_zero _)
  have budget : steps ≤ LoopBound.steps (⟨0, by decide⟩ : Std.Usize) := by
    simp only [LoopBound.steps]; have := items.bound; omega
  have law : b = true ↔ Duplicate m d batch items.val isPartial i := means.trans (by simp [Duplicate])
  exact ⟨b, b, runs.iterate_eq budget, rfl, fun out =>
    ⟨fun h => Bool.eq_iff_iff.mpr (h.trans law.symm), fun h => h.symm ▸ law⟩⟩

#print axioms same_resource
#print axioms duplicate

end AuthzProof.Binder
