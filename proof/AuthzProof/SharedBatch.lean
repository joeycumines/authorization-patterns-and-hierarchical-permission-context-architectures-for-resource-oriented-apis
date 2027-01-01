module
public import AuthzProof.Hoisting

/-! §4.2. BatchUpdate implicitly shares update_mask and allow_missing. The
    child request of a BatchDelete may have an allow_missing of its own.
    A shared target or condition must bind the same value at both levels.
    An unrelated `parent` on a custom method is not a batch binding. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives

def SharedControl (input child : Message) (id : Str) :=
  ColumnNamed input id fun
  | none => Ok ()
  | some top => ColumnNamed child id fun
    | none => Refuse .InvalidMethodShape
    | some down => Checked (top.kind = down.kind ∧ top.repeated = false ∧ down.repeated = false ∧
        (id = pb%"allow_missing" → top.kind = ⟨8,by decide⟩)) .InvalidMethodShape

theorem shared_control_gives (s : Schema) (input child : Message) (id : Str) :
    Gives Eq (descriptor.register.Schema.check_hoisted s input child id.bytes)
      (SharedControl input child id) := by
  unfold descriptor.register.Schema.check_hoisted SharedControl
  refine column_named (fun top _ => ?_)
  cases top with
  | none => exact ret rfl
  | some top =>
    refine becomes (ite_eq_right Bool.false_ne_true) (column_named fun down _ => ?_)
    cases down with
    | none => exact ret rfl
    | some down =>
      have word : name.equal id.bytes (pb%"allow_missing").bytes =
          .ok (decide (id.bytes.val = (pb%"allow_missing").bytes.val)) := equalBytes _ _
      simp only [core.option.Option.is_none,Checked]
      by_cases kind : top.kind = down.kind
      case neg =>
        rw [pick_false (fun h => kind h.1)]
        exact becomes (ite_eq_left (bne_iff_ne.mpr kind)) (ret rfl)
      refine becomes (ite_eq_right (fun h => bne_iff_ne.mp h kind)) ?_
      cases a : top.repeated <;> cases b : down.repeated <;>
        simp only [kind,Bool.false_eq_true,Bool.true_eq_false,true_and,false_and,ite_true,ite_false,
          pick_false (not_false : ¬ False)] <;>
        try exact ret rfl
      refine known rfl (known word ?_)
      by_cases flag : id = pb%"allow_missing"
      · refine becomes (ite_eq_left (decide_eq_true (text_ext.mp flag))) ?_
        exact pick_not (bne_iff_ne.trans (not_congr (by simp [flag]))) (fun _ => ret rfl) (fun _ => ret rfl)
      rw [pick_true (fun h => (flag h).elim)]
      exact becomes (ite_eq_right (by simp [← text_ext,flag])) (ret rfl)

def Hoisting (s : Schema) (input child : Message) (items : Str) (rs : List descriptor.Requirement)
    (o : Ans (Vec Str)) : Prop :=
  ∃ v, SharedFields input child items v ∧
    Goes (fun _ => HoistedRequirement s input child v) (fun _ => Ok v) () rs o

def Hoisted (s : Schema) (m : descriptor.Method) (input child : Message) (items : Str) :=
  let done := Hoisting s input child items m.requirements.val
  Pick (StandardIs m .BatchUpdate)
    (Then (SharedControl input child pb%"update_mask") fun _ =>
      Then (SharedControl input child pb%"allow_missing") fun _ => done)
    (Pick (StandardIs m .BatchDelete) (Then (BoolField child pb%"allow_missing") fun _ => done) done)

private theorem hoist_rows {s : Schema} (linked : Ready s) {input child}
    (outer : input ∈ s.messages.val) (inner : child ∈ s.messages.val) (v : Vec Str)
    (xs : List descriptor.Requirement) :
    Gives Eq (descriptor.register.Schema.hoisted_fields_loop0 ⟨xs⟩ s input child v)
      (Goes (fun _ => HoistedRequirement s input child v) (fun _ => Ok v) () xs) := by
  induction xs with
  | nil =>
    exact ⟨.Ok v,_,rfl,rfl,fun _ => ⟨fun h => by cases h with | nil e => exact e,fun e => .nil e⟩⟩
  | cons req xs ih =>
    let body := descriptor.register.Schema.hoisted_fields_loop0.body s input child v
    obtain ⟨ans,_,run,rfl,only⟩ := hoisted_requirement_gives linked outer inner v req
    cases ans with
    | Err e =>
      have stop : body ⟨req::xs⟩ = .ok (.done (.Err e)) := by
        unfold body descriptor.register.Schema.hoisted_fields_loop0.body
        simp only [core.slice.iter.IteratorSliceIter.next_cons,bind_ok,alloc.vec.Vec.deref_eq,run]
        rfl
      refine ⟨_,_,iterate_done stop,rfl,fun _ => ⟨?_,fun h => h ▸ .err ((only _).mpr rfl)⟩⟩
      intro h;cases h with
      | err step => cases (only _).mp step;rfl
      | on step _ => cases (only _).mp step
    | Ok u =>
      cases u
      have go : body ⟨req::xs⟩ = .ok (.cont ⟨xs⟩) := by
        unfold body descriptor.register.Schema.hoisted_fields_loop0.body
        simp only [core.slice.iter.IteratorSliceIter.next_cons,bind_ok,alloc.vec.Vec.deref_eq,run]
        rfl
      change Gives Eq (iterate body (xs.length+1+1) ⟨req::xs⟩) _
      rw [iterate_step go]
      refine ih.same (fun _ => ⟨?_,fun tail => .on ((only _).mpr rfl) tail⟩)
      intro h;cases h with
      | err step => cases (only _).mp step
      | on _ tail => exact tail

theorem hoisted_gives {s : Schema} (linked : Ready s) {input child}
    (outer : input ∈ s.messages.val) (inner : child ∈ s.messages.val) (m : descriptor.Method) (items : Str) :
    Gives Eq (descriptor.register.Schema.hoisted_fields s m input child items) (Hoisted s m input child items) := by
  unfold descriptor.register.Schema.hoisted_fields Hoisted
  have done : Gives Eq (do
      let hoisted ← descriptor.register.shared_fields input child items
      let iter ← core.slice.Slice.iter (alloc.vec.Vec.deref m.requirements)
      descriptor.register.Schema.hoisted_fields_loop0 iter s input child hoisted)
      (Hoisting s input child items m.requirements.val) :=
    bind_fact (shared_fields_give input child items) fun v _ => known rfl (hoist_rows linked outer inner v _)
  refine pick_test (standard_is m _) ?_ ?_
  · intro update
    refine known rfl (tries (shared_control_gives s input child pb%"update_mask") (fun _ _ => ?_) (by passes))
    refine known rfl (tries (shared_control_gives s input child pb%"allow_missing") (fun _ _ => ?_) (by passes))
    obtain ⟨b,run,iff⟩ := standard_is m .BatchDelete
    have other : b = false := Bool.eq_false_iff.mpr fun h => by
      obtain ⟨a,at_,op⟩ := iff.mp h; obtain ⟨a',at',op'⟩ := update
      cases at_.symm.trans at'; cases op.symm.trans op'
    exact known run (becomes (ite_eq_right (by simp [other])) done)
  · exact fun _ => pick_test (standard_is m _)
      (fun _ => known rfl (tries (bool_field_gives child _) (fun _ _ => done) (by passes))) (fun _ => done)

def ItemsOf (rs : Slice descriptor.Requirement) (id : Str) :=
  ∀ r ∈ rs.val, r.binding.per_item = true → r.permission.resource_type = id

theorem items_have_type (rs : Slice descriptor.Requirement) (id : Str) :
    ∃ b, descriptor.register.items_have_type rs id = .ok b ∧ (b = true ↔ ItemsOf rs id) := by
  refine Scan.all (descriptor.register.items_have_type_loop.body id)
    (fun r => r.binding.per_item = true → r.permission.resource_type = id) rfl ?_ rs.val
  intro r xs
  by_cases per : r.binding.per_item = true
  · by_cases eq : r.permission.resource_type = id <;>
      simp [descriptor.register.items_have_type_loop.body,per,stringNe,eq]
  simp [descriptor.register.items_have_type_loop.body,per]

def FindParent (rs : Vec Resource) (vars : Vec Str) (id : Str) (o : Ans (Option descriptor.Binding)) :=
  ∃ found, Scan.Lookup (fun r => r.resource_type = id) rs.val found ∧
    match found with
    | none => o = .Err .InvalidReference
    | some r => ∃ ps, Parents r.patterns ps ∧ o = .Ok (some ⟨.Parent pb%"parent",ps,false,vars⟩)

def BatchParent (s : Schema) (m : descriptor.Method) (input : Message) (rs : Vec Resource) (vars : Vec Str) :
    Ans (Option descriptor.Binding) → Prop :=
  ColumnNamed input pb%"parent" fun
  | none => Ok none
  | some c =>
    match m.address with
    | some a =>
      Then (StringFieldMeaning input pb%"parent") fun field =>
      Then (ReferenceTo s input.file field a.resource_type true) fun _ =>
      FindParent rs vars a.resource_type
    | none =>
      Pick (c.kind ≠ ⟨9,by decide⟩) (Ok none) <|
      Pick (c.repeated = true) (Ok none) <|
      Then (ReferenceInfo s input.file c) fun
        | some (id,true) => Pick (ItemsOf m.requirements id) (FindParent rs vars id) (Ok none)
        | _ => Ok none

set_option hygiene false in
macro "find_parent" id:term : tactic => `(tactic| (
  obtain ⟨result,call,spec⟩ := resource_choice rs $id
  conv => arg 3;ext;simp only [FindParent,spec,exists_eq_left]
  refine known call ?_
  cases result with
  | none => exact ret rfl
  | some r =>
    first
    | exact bind_fact (parents_give r.patterns) (fun _ _ => ret rfl)
    | exact known rfl (bind_fact (parents_give r.patterns) (fun _ _ => ret rfl))))

theorem batch_parent_gives {s : Schema} (linked : Ready s) {input} (outer : input ∈ s.messages.val)
    (m : descriptor.Method) (rs : Vec Resource) (vars : Vec Str) :
    Gives Eq (descriptor.register.Schema.batch_parent s m input rs vars) (BatchParent s m input rs vars) := by
  unfold descriptor.register.Schema.batch_parent BatchParent
  refine known rfl (column_named fun c _ => ?_)
  have place := linked.message_file input outer
  cases c with
  | none => exact ret rfl
  | some c =>
    cases m.address with
    | some a =>
      refine known rfl (tries (string_field_gives input _) (fun field _ => ?_) (by passes))
      refine tries (reference_gives linked place field _ _) (fun _ _ => known (textClone _) ?_) (by passes)
      find_parent a.resource_type
    | none =>
      refine pick_iff bne_iff_ne (fun _ => ret rfl) (fun _ => pick (fun _ => ret rfl) (fun _ => ?_))
      refine tries (reference_info_gives linked place c) (fun opt _ => ?_) (by passes)
      rcases opt with _ | ⟨id,_|_⟩ <;> try exact ret rfl
      refine pick_test (items_have_type m.requirements id) (fun _ => ?_) (fun _ => ret rfl)
      find_parent id

#print axioms hoisted_gives
#print axioms batch_parent_gives
end AuthzProof.SchemaRules
