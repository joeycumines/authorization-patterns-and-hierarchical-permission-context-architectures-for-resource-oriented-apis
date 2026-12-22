module
public import AuthzProof.BinderContainer

/-! §4.3. Each BatchCreate slot keeps its own caller-chosen ID. Looking up a
    blank slot, absent item, or non-text ID does not fabricate an identifier. -/

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.Binder
open Gives

def ItemChosen (m : request.Message) (b : descriptor.Batch) (index : Std.Usize) (id : Str) : Prop :=
  match b.item_id with
  | none => id = Str.ofBytes []
  | some path => ∃ found, ItemAt m b.items index found ∧
    match found with
    | none => id = Str.ofBytes []
    | some row => PathText m row path id

theorem chosen_item (m : request.Message) (b : descriptor.Batch) (i : Std.Usize)
    (sound : Readable m)
    (container : Utf8Valid b.items.bytes.val ∧ b.items.bytes.val.length + 2 < UScalarTy.Usize.size)
    (idPath : ∀ path, b.item_id = some path →
      Utf8Valid path.bytes.val ∧ path.bytes.val.length + 1 < UScalarTy.Usize.size) :
    Gives Eq (request.chosen_id m b i) (ItemChosen m b i) := by
  unfold request.chosen_id ItemChosen
  cases h : b.item_id with
  | none => exact ret rfl
  | some path =>
    refine SchemaRules.bind_fact (item_at m sound.tree b.items i container.1 container.2) (fun found here => ?_)
    cases found with
    | none => exact ret rfl
    | some row =>
      obtain ⟨valid, room⟩ := idPath path h
      exact read_text m row path sound.tree (ItemAt.inside sound.tree here) sound.room valid room

theorem chosen_item_text {m : request.Message} (sound : Readable m)
    {b : descriptor.Batch} {i : Std.Usize} {id : Str} (chosen : ItemChosen m b i id) :
    Utf8Valid id.bytes.val ∧ id.bytes.val.length ≤ 16777216 := by
  unfold ItemChosen at chosen
  split at chosen
  · subst id
    exact ⟨.nil, Nat.zero_le _⟩
  · obtain ⟨_ | row, _, value⟩ := chosen
    · subst id
      exact ⟨.nil, Nat.zero_le _⟩
    · exact path_text_input sound value

#print axioms chosen_item
#print axioms chosen_item_text

end AuthzProof.Binder
