module
public import AuthzProof.PartialSuccess
public import AuthzProof.IdField

/-! §4.2. An explicit item binding chooses the container before any
    inference from repeated fields. A batch's own item list and its
    separately bound parent cannot be hoisted from the child. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives DescriptorSize

open Classical in
def NamesWhere (input : Message) (P : Column → Prop) (v : Vec Str) : Prop :=
  v.val = (input.fields.val.filter fun c => decide (P c)).map (·.name)

private abbrev NameCursor := core.slice.iter.Iter Column × Vec Str

private theorem names_where (input : Message) (P : Column → Prop)
    (body : NameCursor → Result (ControlFlow NameCursor (Vec Str)))
    (stop : ∀ v, body (⟨[]⟩,v) = .ok (.done v))
    (turn : ∀ c xs v w, (P c → w.val = v.val ++ [c.name]) → (¬ P c → w = v) →
      body (⟨c::xs⟩,v) = .ok (.cont (⟨xs⟩,w))) :
    Gives Eq (loop body (⟨input.fields.val⟩,alloc.vec.Vec.new _)) (NamesWhere input P) := by
  classical
  have scan : ∀ (xs : List Column) (v : Vec Str), v.val.length + xs.length < UScalarTy.Usize.size →
      ∃ w, iterate body (xs.length+1) (⟨xs⟩,v) = .ok w ∧
        w.val = v.val ++ (xs.filter fun c => decide (P c)).map (·.name) := by
    intro xs
    induction xs with
    | nil => exact fun v _ => ⟨v,iterate_done (stop v),by simp⟩
    | cons c xs ih =>
      intro v cap
      rw [List.length_cons] at cap
      by_cases yes : P c
      · let w : Vec Str := ⟨v.val ++ [c.name],by simp;omega⟩
        obtain ⟨out,run,eq⟩ := ih w (by simp [w];omega)
        exact ⟨out,(iterate_step (turn c xs v w (fun _ => rfl) (by intro;contradiction))).trans run,
          by simp [eq,yes,w]⟩
      obtain ⟨out,run,eq⟩ := ih v (by omega)
      exact ⟨out,(iterate_step (turn c xs v v (by intro;contradiction) (fun _ => rfl))).trans run,by simp [eq,yes]⟩
  obtain ⟨w,run,eq⟩ := scan input.fields.val (alloc.vec.Vec.new _) (by simpa using input.fields.bound)
  simp at eq
  exact ⟨w,_,run,rfl,fun t =>
    ⟨fun h => Slice.val_inj (h.trans eq.symm),fun e => e.symm ▸ eq⟩⟩

def RepeatedFields (input : Message) := NamesWhere input fun c => c.repeated = true ∧ c.kind = ⟨11,by decide⟩

theorem repeated_fields_give (input : Message) :
    Gives Eq (descriptor.register.repeated_messages input) (RepeatedFields input) := by
  refine names_where input _ (fun p => descriptor.register.repeated_messages_loop.body p.1 p.2)
    (fun _ => rfl) ?_
  intro c xs v w yes no
  by_cases test : c.repeated = true ∧ c.kind = ⟨11,by decide⟩
  · simp [descriptor.register.repeated_messages_loop.body,test.1,test.2,textClone,
      alloc.vec.Vec.push_eq_ok_iff.mpr (yes test)]
  rw [no test]
  cases rep : c.repeated <;> simp [rep] at test <;>
    simp [descriptor.register.repeated_messages_loop.body,rep,test]

def SharedFields (input child : Message) (items : Str) :=
  NamesWhere input fun c => c.name ≠ pb%"parent" ∧ c.name ≠ items ∧ HasField child c.name

theorem shared_fields_give (input child : Message) (items : Str) :
    Gives Eq (descriptor.register.shared_fields input child items) (SharedFields input child items) := by
  refine names_where input _ (fun p => descriptor.register.shared_fields_loop.body child items p.1 p.2)
    (fun _ => rfl) ?_
  intro c xs v w yes no
  obtain ⟨field,lookup,iff⟩ := has_field child c.name
  have parent : Str.eq c.name pb%"parent" = .ok (decide (c.name = pb%"parent")) :=
    textEquality _ _
  simp only [descriptor.register.shared_fields_loop.body,core.slice.iter.IteratorSliceIter.next_cons,
    bind_ok,alloc.string.String.deref,alloc.string.String.as_str,parent,stringNe,alloc.string.String.as_bytes,
    lookup]
  by_cases par : c.name = pb%"parent"
  · rw [ite_eq_left (decide_eq_true par),no (fun t => t.1 par)]
  rw [ite_eq_right (mt decide_eq_true_iff.mp par)]
  by_cases same : c.name = items
  · simp [same,no (fun t => t.2.1 same)]
  simp only [same,decide_false,Bool.not_false,ite_true]
  by_cases shared : HasField child c.name
  · simp [iff.mpr shared,textClone,alloc.vec.Vec.push_eq_ok_iff.mpr (yes ⟨par,same,shared⟩)]
  rw [ite_eq_right (mt iff.mp shared),no (fun t => shared t.2.2)]

def ItemMessage (s : Schema) (input : Message) (items : Str) (child : Option Message) : Prop :=
  ∃ c, Scan.Lookup (fun c => c.name.bytes.val = items.bytes.val) input.fields.val c ∧
    match c with
    | some c =>
      if c.kind = ⟨11,by decide⟩ ∧ c.repeated = true then
        match c.type_name with
        | some id => Scan.Lookup (fun m => m.name = id) s.messages.val child
        | none => child = none
      else child = none
    | none => child = none

theorem item_message_gives (s : Schema) [NameTables.Indexed s] (input : Message) (items : Str) :
    Gives Eq (descriptor.register.Schema.item_message s input items) (ItemMessage s input items) := by
  obtain ⟨c,run,spec⟩ := field_choice input items
  conv => arg 3;ext;simp only [ItemMessage,spec,exists_eq_left]
  unfold descriptor.register.Schema.item_message
  refine known rfl (known run ?_)
  cases c with
  | none => exact ret rfl
  | some c =>
    by_cases kind : c.kind = ⟨11,by decide⟩ <;> cases rep : c.repeated <;> cases ty : c.type_name <;>
      simp [kind,rep,ty] <;> try exact ret rfl
    rename_i id
    obtain ⟨m,call,only⟩ := message_choice s id
    exact ⟨_,_,call,rfl,only⟩

theorem item_message_mem {s input items child} (h : ItemMessage s input items (some child)) :
    child ∈ s.messages.val := by
  obtain ⟨_ | c,_,h⟩ := h
  · cases h
  dsimp only at h
  split at h
  · cases ty : c.type_name <;> rw [ty] at h
    · cases h
    simp only [Scan.Lookup] at h
    exact h.mem
  cases h

def ChosenId (m : descriptor.Method) (child : Message) (rs : Vec Resource) : Option Str → Prop :=
  Pick (StandardIs m .BatchCreate)
    (fun o => ∃ a, m.address = some a ∧
      ∃ r, Scan.Lookup (fun r => r.resource_type = a.resource_type) rs.val r ∧
      match r with
      | none => o = none
      | some r =>
        ∃ id, IdField.NameOf r.noun id ∧
        ∃ c, Scan.Lookup (fun c => c.name.bytes.val = id.bytes.val) child.fields.val c ∧
          match c with
          | some c => if c.kind = ⟨9,by decide⟩ ∧ c.repeated = false then o = some id else o = none
          | none => o = none)
    (· = none)

theorem resource_choice (available : Slice Resource) (id : Str) :
    ∃ r, descriptor.register.find_resource available id = .ok r ∧
      ∀ other, Scan.Lookup (fun r => r.resource_type = id) available.val other ↔ other = r := by
  obtain ⟨r,run,lookup⟩ := find_type available id
  exact ⟨r,run,fun _ => ⟨fun h => h.unique lookup,fun e => e.symm ▸ lookup⟩⟩

theorem chosen_id_gives (m : descriptor.Method) (child : Message) {rs} (sizes : SizedList rs) :
    Gives Eq (descriptor.register.chosen_id_field m child rs) (ChosenId m child rs) := by
  unfold descriptor.register.chosen_id_field ChosenId
  refine pick_test (standard_is m _) (fun h => ?_) (fun _ => ret rfl)
  obtain ⟨a,addr,_⟩ := h
  obtain ⟨r,run,only⟩ := resource_choice rs a.resource_type
  simp only [addr,Option.some.injEq,exists_eq_left',only,exists_eq_left,run,bind_ok]
  cases r with
  | none => exact ret rfl
  | some r =>
    have lt : 2 * limit + 3 < UScalarTy.Usize.size := by decide
    have found := (only _).mpr rfl
    rw [Scan.Lookup] at found
    have small := (sizes r found.mem).2.1
    refine bind_fact (IdField.id_field_name_gives r.noun (by unfold Short at small;omega)) (fun id _ => ?_)
    obtain ⟨c,lookup,spec⟩ := field_choice child id
    conv => arg 3;ext;simp only [spec,exists_eq_left]
    refine known rfl (known lookup ?_)
    cases c with
    | none => exact ret rfl
    | some c =>
      by_cases kind : c.kind = ⟨9,by decide⟩ <;> cases rep : c.repeated <;>
        simp [kind,rep] <;> exact ret rfl

#print axioms chosen_id_gives
#print axioms shared_fields_give
end AuthzProof.SchemaRules
