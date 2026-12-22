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

def Addresses (xs : List request.Item) : List (Option request.Address) :=
  xs.map (·.address)

def IdAfter (m : request.Message) (d : descriptor.Method) (i : Std.Usize) (old : request.Item)
    (id : Str) : Prop :=
  match d.batch with
  | none => id = old.chosen_id
  | some batch => ItemChosen m batch i id

structure FinalItem (m : request.Message) (d : descriptor.Method) (defect : Std.Usize → Prop)
    (i : Std.Usize) (old out : request.Item) : Prop where
  checks : out.checks = old.checks
  address : out.address = old.address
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
    (atI : xs[i]? = some old) (same : new.address = old.address) :
    Addresses (xs.set i new) = Addresses xs := by
  unfold Addresses
  rw [List.map_set, same]
  exact same_slot (xs := xs.map (·.address)) (i := i) (by rw [List.getElem?_map, atI]; rfl)

private theorem write_id (m : request.Message) (d : descriptor.Method) (i : Std.Usize)
    (xs : ItemVector) {old : request.Item} (atI : xs.val[i.val]? = some old)
    (choose : ∀ b, d.batch = some b → Gives Eq (request.chosen_id m b i) (ItemChosen m b i)) :
    ∃ ys id,
      (match d.batch with
      | none => Result.ok xs
      | some batch => do
        let id ← request.chosen_id m batch i
        let (item, put) ← alloc.vec.Vec.index_mut
          (core.slice.index.SliceIndexUsizeSlice request.Item) xs i
        .ok (put { item with chosen_id := id })) = .ok ys ∧
      ys.val = xs.val.set i.val { old with chosen_id := id } ∧ IdAfter m d i old id := by
  cases batch : d.batch with
  | none => exact ⟨xs, old.chosen_id, rfl, (same_slot atI).symm, by simp [IdAfter, batch]⟩
  | some b =>
    obtain ⟨id, _, read, rfl, law⟩ := choose b batch
    obtain ⟨⟨item, put⟩, edit, found, writes⟩ := total (vec_index_mut_spec xs i)
      (List.getElem?_eq_some_iff.mp atI).1
    have same : item = old := Option.some.inj (found.symm.trans atI)
    subst item
    refine ⟨put { old with chosen_id := id }, id, ?_, writes _, ?_⟩
    · simp only [read, edit, bind_ok]
    · simpa only [IdAfter, batch] using (law id).mpr rfl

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
#print axioms write_id
#print axioms write_invalid

end AuthzProof.Binder
