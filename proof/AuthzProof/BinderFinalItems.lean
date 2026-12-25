module
public import AuthzProof.BinderDefects
public import AuthzProof.BinderWriterLaw
public import AuthzProof.BinderItems

/-! The final item walk writes a chosen ID and a validation bit for each
    original slot. It keeps the checks and addresses in their original order. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
set_option linter.deprecated.syntax false
namespace AuthzProof.Binder
open Gives Triple

abbrev ItemVector := alloc.vec.Vec request.Item

/-- The place that each item names, and whether the caller may not see what that name led to. -/
def Addresses (xs : List request.Item) : List (Option request.Address × Bool) :=
  xs.map fun it => (it.address, it.hidden)

def IdAfter (m : request.Message) (d : descriptor.Method) (i : Std.Usize) (old : request.Item)
    (id : Str) : Prop :=
  match d.batch with
  | none => id = old.chosen_id
  | some batch => ItemChosen m batch i id

structure FinalItem (m : request.Message) (d : descriptor.Method) (defect : Std.Usize → Prop)
    (i : Std.Usize) (old out : request.Item) : Prop where
  checks : out.checks = old.checks
  address : out.address = old.address
  hidden : out.hidden = old.hidden
  id : IdAfter m d i old out.chosen_id
  invalid : out.invalid = true ↔ old.invalid = true ∨ defect i

structure FinalItems (m : request.Message) (d : descriptor.Method) (defect : Std.Usize → Prop)
    (before : List request.Item) (isPartial initial : Bool) (out : ItemVector × Bool) : Prop where
  count : out.1.val.length = before.length
  items : ∀ (i : Std.Usize) old new, before[i.val]? = some old → out.1.val[i.val]? = some new →
    FinalItem m d defect i old new
  invalid : out.2 = true ↔ initial = true ∨ isPartial = false ∧ ∃ item ∈ out.1.val, item.invalid = true

private theorem same_slot {xs : List α} {i : Nat} {item : α}
    (atI : xs[i]? = some item) : xs.set i item = xs := by
  obtain ⟨inside, value⟩ := List.getElem?_eq_some_iff.mp atI
  rw [← value, List.set_getElem_self]

theorem addresses_set {xs : List request.Item} {i : Nat} {old new : request.Item}
    (atI : xs[i]? = some old) (same : new.address = old.address) (hides : new.hidden = old.hidden) :
    Addresses (xs.set i new) = Addresses xs := by
  unfold Addresses
  rw [List.map_set, same, hides]
  exact same_slot (xs := xs.map fun it => (it.address, it.hidden)) (i := i) (by rw [List.getElem?_map, atI]; rfl)

/-- Each item with the ID its request chose. Nothing else about it changes. -/
structure ChosenIds (m : request.Message) (d : descriptor.Method) (before out : List request.Item) : Prop where
  count : out.length = before.length
  items : ∀ (i : Std.Usize) old new, before[i.val]? = some old → out[i.val]? = some new →
    new = { old with chosen_id := new.chosen_id } ∧ IdAfter m d i old new.chosen_id

theorem ChosenIds.addresses {m d before out} (h : ChosenIds m d before out) (small : before.length < UScalarTy.Usize.size) :
    Addresses out = Addresses before := by
  refine List.ext_getElem? fun k => ?_
  simp only [Addresses, List.getElem?_map]
  by_cases lt : k < before.length
  · have lt' : k < out.length := h.count ▸ lt
    have one := (h.items ⟨k, Nat.lt_trans lt small⟩ _ _ (List.getElem?_eq_getElem lt) (List.getElem?_eq_getElem lt')).1
    rw [List.getElem?_eq_getElem lt, List.getElem?_eq_getElem lt', Option.map_some, Option.map_some, one]
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt lt), List.getElem?_eq_none (h.count ▸ Nat.le_of_not_lt lt)]

theorem ChosenIds.identified {m d before out batch} (h : ChosenIds m d before out) (some_batch : d.batch = some batch) :
    Identified m batch out := by
  intro i item here
  have lt : i.val < before.length := h.count ▸ (List.getElem?_eq_some_iff.mp here).1
  simpa only [IdAfter, some_batch] using (h.items i _ item (List.getElem?_eq_getElem lt) here).2

/-- **Every item of a batch gets the ID its request chose**, before any two items are compared. -/
theorem choose_ids (m : request.Message) (d : descriptor.Method) (items : ItemVector)
    (choose : ∀ b, d.batch = some b → ∀ i, Gives Eq (request.chosen_id m b i) (ItemChosen m b i)) :
    ∃ out, request.choose_ids m d items = .ok out ∧ ChosenIds m d items.val out.val := by
  cases batch : d.batch with
  | none =>
    refine ⟨items, by simp [request.choose_ids, batch, core.option.Option.is_none], rfl, fun i old new ho hn => ?_⟩
    cases ho.symm.trans hn
    exact ⟨rfl, by simp [IdAfter, batch]⟩
  | some b =>
    have one (i : Std.Usize) : ⦃⌜True⌝⦄ request.chosen_id m b i ⦃⇓ id => ⌜ItemChosen m b i id⌝⦄ :=
      total_iff.mpr fun _ => let ⟨id, _, run, same, law⟩ := choose b batch i; ⟨id, run, (law id).mpr same⟩
    have len := items.bound
    have walk := loop_total
      (body := fun (s : ItemVector × Std.Usize) => request.choose_ids_loop.body m (some b) s.1 s.2)
      (fun s => s.2.val ≤ items.val.length ∧ s.1.val.length = items.val.length ∧
        (∀ (i : Std.Usize) old new, i.val < s.2.val → items.val[i.val]? = some old → s.1.val[i.val]? = some new →
          new = { old with chosen_id := new.chosen_id } ∧ ItemChosen m b i new.chosen_id) ∧
        ∀ k, s.2.val ≤ k → s.1.val[k]? = items.val[k]?)
      (fun s => items.val.length - s.2.val)
      (fun out => ChosenIds m d items.val out.val)
      (by
        rintro ⟨cur, idx⟩ ⟨le, count, done, rest⟩
        dsimp only at le count done rest ⊢
        have at_len : cur.len.val = items.val.length := by rw [cur.len_val, count]
        unfold request.choose_ids_loop.body
        mvcgen [one]
        all_goals try (have more : idx.val < items.val.length := at_len ▸ (show idx.val < cur.len.val from by assumption))
        all_goals try omega
        · rename_i id chosen r cell next inc
          obtain ⟨found, puts⟩ := cell
          refine ⟨⟨by omega, ?_, ?_, ?_⟩, by omega⟩
          · rw [puts, List.length_set, count]
          · intro i old new lt ho hn
            rw [puts] at hn
            by_cases same : i.val = idx.val
            · rw [same, List.getElem?_set_self (by omega)] at hn
              cases Option.some.inj hn
              rw [same] at ho
              cases Option.some.inj (found.symm.trans ((rest idx.val (Nat.le_refl _)).trans ho))
              exact ⟨rfl, UScalar.val_inj same ▸ chosen⟩
            · rw [List.getElem?_set_ne (Ne.symm same)] at hn
              exact done i old new (by omega) ho hn
          · intro k hk
            rw [puts, List.getElem?_set_ne (by omega)]
            exact rest k (by omega)
        · have stop : ¬ idx.val < items.val.length := at_len ▸ (show ¬ idx.val < cur.len.val from by assumption)
          refine ⟨count, fun i old new ho hn => ?_⟩
          have lt := (List.getElem?_eq_some_iff.mp ho).1
          simpa only [IdAfter, batch] using done i old new (by omega) ho hn)
      (items, ⟨0, by decide⟩) ⟨Nat.zero_le _, rfl, fun _ _ _ h => (Nat.not_lt_zero _ h).elim, fun _ _ => rfl⟩
      (by simpa [LoopBound.steps] using len)
    obtain ⟨out, run, law⟩ := total walk trivial
    refine ⟨out, ?_, law⟩
    unfold request.choose_ids
    simp only [batch, core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ite_false]
    exact run

private theorem write_invalid (xs : ItemVector) (i : Std.Usize) (bad : Bool) {old : request.Item}
    (atI : xs.val[i.val]? = some old) :
    ∃ ys,
      (if bad then do
        let (item, put) ← alloc.vec.Vec.index_mut
          (core.slice.index.SliceIndexUsizeSlice request.Item) xs i
        .ok (put { item with invalid := true })
      else .ok xs) = .ok ys ∧
      ys.val = xs.val.set i.val { old with invalid := old.invalid || bad } := by
  cases bad with
  | false =>
    refine ⟨xs, rfl, ?_⟩
    simp only [Bool.or_false]
    exact (same_slot atI).symm
  | true =>
    obtain ⟨⟨item, put⟩, edit, found, writes⟩ := total (vec_index_mut_spec xs i)
      (List.getElem?_eq_some_iff.mp atI).1
    have same : item = old := Option.some.inj (found.symm.trans atI)
    subst item
    exact ⟨put { old with invalid := true }, by simp only [ite_true, edit, bind_ok],
      by simpa only [Bool.or_true] using writes { old with invalid := true }⟩

abbrev FinalCursor := ItemVector × Bool × Std.Usize

def finalizeBody (m : request.Message) (d : descriptor.Method) (parent : Option request.Check)
    (isPartial : Bool) (s : FinalCursor) :=
  request.bind_message_with_aliases_loop1.body d.rpc d.input d.disposition d.effect d.requirements
    d.address d.batch d.item_filter d.server_streaming d.writer m parent isPartial s.1 s.2.1 s.2.2

#print axioms addresses_set
#print axioms choose_ids
#print axioms write_invalid

end AuthzProof.Binder
