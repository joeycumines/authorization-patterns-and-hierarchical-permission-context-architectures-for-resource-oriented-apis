module
public import AuthzProof.GuardCycles

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives DescriptorSize

def BehaviorFlag (c : descriptor.schema.Column) (wanted : Std.U64) (o : Ans Bool) : Prop :=
  (∃ values, Goes BehaviorStep Ok (alloc.vec.Vec.new Std.U64) c.options.fields.val (.Ok values) ∧
    o = .Ok (decide (wanted ∈ values.val))) ∨
  (∃ e, Goes BehaviorStep Ok (alloc.vec.Vec.new Std.U64) c.options.fields.val (.Err e) ∧
    o = .Err e)

def CycleReading (s : Schema) (a : Str) : Ans Bool → Prop
  | .Ok b => (b = true ↔ Recursive s a) ∧
      ∃ ts, DirectTargets s a (.Ok ts) ∧ Walk s a ts.val [] 0 (.Ok b)
  | .Err e => DirectTargets s a (.Err e) ∨
      ∃ ts, DirectTargets s a (.Ok ts) ∧ Walk s a ts.val [] 0 (.Err e)

/-- Only guarded columns require writable access. A guard on a recursive
message is invalid even when the cycle itself uses an output-only field. -/
def GuardColumn (s : Schema) (f : descriptor.schema.File) (m : Message)
    (reachable : List Str) (c : descriptor.schema.Column) : Ans Unit → Prop :=
  Then (FieldAuthzDecl s f c) fun guard =>
  match guard with
  | none => Ok ()
  | some _ =>
    Then (BehaviorFlag c ⟨3, by decide⟩) fun output =>
    Pick (output = true) (Refuse .InvalidField) <|
    Then (BehaviorFlag c ⟨8, by decide⟩) fun identifier =>
    Pick (identifier = true) (Refuse .InvalidField) <|
    Pick (m.name ∈ reachable)
      (Then (CycleReading s m.name) fun _ =>
        Pick (Recursive s m.name) (Refuse .InvalidField) (Ok ()))
      (Refuse .InvalidField)

theorem guard_column_gives {s : Schema} (linked : Linked s) (fits : FitsPackage s)
    (small : ∀ m ∈ s.messages.val, m.fields.val.length ≤ 4096)
    (m : Message) {f : descriptor.schema.File} (here : s.files.val[m.file.val]? = some f)
    (reachable : Slice Str) (c : descriptor.schema.Column) (fit : Fit c.options) :
    Gives Eq (descriptor.field_guards.validate_guard_column s m c reachable)
      (GuardColumn s f m reachable.val c) := by
  unfold descriptor.field_guards.validate_guard_column GuardColumn
  refine tries (field_authz_gives linked fits here c) ?_ (fun _ => ⟨_, rfl, rfl⟩)
  intro guard _
  cases guard with
  | none => exact ret rfl
  | some _ =>
    refine tries (output_only_gives c fit) ?_ (fun _ => ⟨_, rfl, rfl⟩)
    intro output _
    refine pick (fun _ => ret rfl) ?_
    intro _
    refine tries (identifier_gives c fit) ?_ (fun _ => ⟨_, rfl, rfl⟩)
    intro identifier _
    refine pick (fun _ => ret rfl) ?_
    intro _
    obtain ⟨b, run, mem⟩ := field_contains reachable m.name
    refine known run (pick_iff mem ?_ (fun _ => ret rfl))
    intro _
    refine tries (is_recursive_exact s m.name linked.wide.messages small) ?_ (fun _ => ⟨_, rfl, rfl⟩)
    intro cycle spec
    exact pick_iff spec.1 (fun _ => ret rfl) (fun _ => ret rfl)

def GuardMessage (s : Schema) (reachable : List Str) (m : Message) (o : Ans Unit) : Prop :=
  ∃ f, s.files.val[m.file.val]? = some f ∧
    Goes (fun _ => GuardColumn s f m reachable) Ok () m.fields.val o

theorem guard_message_gives {s : Schema} (linked : Linked s) (fits : FitsPackage s)
    (small : ∀ m ∈ s.messages.val, m.fields.val.length ≤ 4096)
    (m : Message) (member : m ∈ s.messages.val)
    (reachable : Slice Str) (fit : ∀ c ∈ m.fields.val, Fit c.options) :
    Gives Eq (descriptor.field_guards.validate_guard_message s m reachable)
      (GuardMessage s reachable.val m) := by
  have here := List.getElem?_eq_getElem (linked.placed.messages m member)
  let f := s.files.val[m.file.val]'(linked.placed.messages m member)
  have rule : GuardMessage s reachable.val m =
      Goes (fun _ => GuardColumn s f m reachable.val) Ok () m.fields.val := by
    funext o
    simp [GuardMessage, here, f]
  rw [rule]
  refine indexed (body := descriptor.field_guards.validate_guard_message_loop.body s m reachable)
    (V := Eq) (step := fun _ => GuardColumn s f m reachable.val) (stop := Ok)
    m.fields (fun _ i => i) (fun _ _ => True)
    (fun i eq _ _ => ?_) (fun i j c xs _ lt idx next _ => ⟨?_, fun _ _ => trivial⟩) () trivial
  · have no : ¬ i < alloc.vec.Vec.len m.fields := mt ShapeBound.below.mp (by omega)
    unfold descriptor.field_guards.validate_guard_message_loop.body
    simp only [ite_eq_right no]
    exact ret (.done rfl)
  · unfold descriptor.field_guards.validate_guard_message_loop.body
    simp only [ite_eq_left (show i < alloc.vec.Vec.len m.fields from ShapeBound.below.mpr lt)]
    refine known (index_known idx) ?_
    obtain ⟨r, _, run, rfl, spec⟩ := guard_column_gives linked fits small m here reachable c
      (fit c (List.mem_of_getElem? idx))
    rw [run]
    cases r with
    | Err e => exact ⟨_, _, rfl, .err rfl, spec⟩
    | Ok u =>
      cases u
      rw [advance_known i j next]
      exact ⟨_, _, rfl, .on, spec⟩

def GuardMessages (s : Schema) (reachable : List Str) : Ans Unit → Prop :=
  Goes (fun _ => GuardMessage s reachable) Ok () s.messages.val

theorem guard_messages_give {s : Schema} (linked : Linked s) (fits : FitsPackage s)
    (small : ∀ m ∈ s.messages.val, m.fields.val.length ≤ 4096)
    (fit : ∀ m ∈ s.messages.val, ∀ c ∈ m.fields.val, Fit c.options)
    (reachable : Vec Str) :
    Gives Eq (descriptor.field_guards.validate_loop s reachable ⟨0, by decide⟩)
      (GuardMessages s reachable.val) := by
  refine indexed (body := descriptor.field_guards.validate_loop.body s reachable)
    (V := Eq) (step := fun _ => GuardMessage s reachable.val) (stop := Ok)
    s.messages (fun _ i => i) (fun _ _ => True)
    (fun i eq _ _ => ?_) (fun i j m xs _ lt idx next _ => ⟨?_, fun _ _ => trivial⟩) () trivial
  · have no : ¬ i < alloc.vec.Vec.len s.messages := mt ShapeBound.below.mp (by omega)
    unfold descriptor.field_guards.validate_loop.body
    simp only [ite_eq_right no]
    exact ret (.done rfl)
  · unfold descriptor.field_guards.validate_loop.body
    simp only [ite_eq_left (show i < alloc.vec.Vec.len s.messages from ShapeBound.below.mpr lt)]
    refine known (index_known idx) ?_
    have member := List.mem_of_getElem? idx
    obtain ⟨r, _, run, rfl, spec⟩ := guard_message_gives linked fits small m member
      (alloc.vec.Vec.deref reachable) (fit m member)
    rw [run]
    cases r with
    | Err e => exact ⟨_, _, rfl, .err rfl, spec⟩
    | Ok u =>
      cases u
      rw [advance_known i j next]
      exact ⟨_, _, rfl, .on, spec⟩

end AuthzProof.SchemaRules
#print axioms AuthzProof.SchemaRules.guard_messages_give
