module
public import AuthzProof.StandardAddress

/-! §4.5. Select the resource body on the singular request (the child
    when batching). The presence of an update mask distinguishes a patch
    from a replacement. Only the latter two can declare an upsert. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives DescriptorSize

def UpdateKind (m : Message) (op : descriptor.Write) : Prop :=
  Pick (HasField m pb%"update_mask") (· = descriptor.Write.Update) (· = descriptor.Write.Replace) op

theorem update_kind_gives (m : Message) :
    Gives Eq (descriptor.register.update_writer_operation m) (UpdateKind m) := by
  obtain ⟨_,run,law⟩ := has_field m pb%"update_mask"
  unfold descriptor.register.update_writer_operation
  exact known rfl (known run (pick_iff law (fun _ => ret rfl) (fun _ => ret rfl)))

def FinishWriter (s : Schema) (r : Resource) (a : descriptor.Address) (body : Str)
    (op : descriptor.Write) (upsert : Bool) : Ans (Option descriptor.Writer) → Prop :=
  Then (WriterShape s r) fun sh => Ok (some ⟨op,body,a.binding,sh,upsert⟩)

def WriterBody (s : Schema) (r : Resource) (a : descriptor.Address) (create : Bool) (m : Message) :
    Ans (Option descriptor.Writer) → Prop :=
  Then (MessageField m r.message) fun field o =>
    ∃ path, (if a.binding.per_item then ItemPath field.name path else path = field.name) ∧
      (if create then FinishWriter s r a path .Create false
       else fun out => ∃ op, UpdateKind m op ∧
         Then (BoolField m pb%"allow_missing") (FinishWriter s r a path op) out) o

def WriterRequest (s : Schema) (input : Message) (r : Resource) (a : descriptor.Address) (create : Bool) :=
  if a.binding.per_item then Then (ChildRequest s input) (WriterBody s r a create)
  else WriterBody s r a create input

def ShapeWriter (s : Schema) (input : Message) (r : Resource) (a : descriptor.Address) :
    Ans (Option descriptor.Writer) → Prop :=
  match a.operation with
  | .Create | .BatchCreate => WriterRequest s input r a true
  | .Update | .BatchUpdate => WriterRequest s input r a false
  | _ => Ok none

set_option hygiene false in
macro "writer_body" m:ident : tactic => `(tactic| (
  refine tries (message_field_gives $m _) (fun field h => ?_) (by passes)
  simp only [item,ite_true,ite_false,Bool.false_eq_true,textClone,bind_ok,exists_eq_left]
  try
    have short := names $m inside field (message_field_mem h)
    refine known rfl (known rfl (known rfl (bind_fact
      (request_path field.name (by unfold Short at short;omega)) (fun path _ => ?_))))
  first
  | exact known (binding_copy _) (tries (shape_gives valid) (fun _ _ => ret rfl) (by passes))
  | exact bind_fact (update_kind_gives $m) (fun _ _ =>
      known rfl (tries (bool_field_gives $m _) (fun _ _ => known (binding_copy _)
        (tries (shape_gives valid) (fun _ _ => ret rfl) (by passes))) (by passes)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
theorem shape_writer_gives {s r} (valid : ShapeInput s r) (names : FieldsKnown s)
    (input : Message) (a : descriptor.Address) :
    Gives Eq (descriptor.register.Schema.shape_writer s input r a) (ShapeWriter s input r a) := by
  have := valid.linked.indexed
  unfold descriptor.register.Schema.shape_writer ShapeWriter
  cases a.operation <;> simp only [bind_ok,ite_true,Bool.false_eq_true,ite_false] <;> try exact ret rfl
  all_goals
    unfold WriterRequest
    by_cases item : a.binding.per_item = true
    · refine becomes (ite_eq_left item) ?_
      rw [ite_eq_left item]
      refine tries (child_gives s input) (fun child found => ?_) (by passes)
      have inside := child_mem found
      writer_body child
    · refine becomes (ite_eq_right item) ?_
      rw [ite_eq_right item]
      writer_body input

theorem writer_small {s input r a w} (h : ShapeWriter s input r a (.Ok (some w)))
    (valid : ShapeInput s r) (fields : SchemaTotalBound.schemaFields s ≤ 16777216)
    (binding : SmallBinding a.binding) : SmallWriter w := by
  have := valid.linked.indexed
  have finish {body op flag} (step : FinishWriter s r a body op flag (.Ok (some w))) : SmallWriter w := by
    obtain ⟨_,built,eq⟩ := Then.ok step
    cases eq;exact ⟨binding,shape_guard_limit fields valid built,closed_shape built⟩
  have read {c} (step : WriterRequest s input r a c (.Ok (some w))) : SmallWriter w := by
    have done {m} (run : WriterBody s r a c m (.Ok (some w))) : SmallWriter w := by
      obtain ⟨_,_,_,_,run⟩ := Then.ok run
      cases c with
      | true => exact finish run
      | false =>
        obtain ⟨_,_,run⟩ := run
        obtain ⟨_,_,run⟩ := Then.ok run; exact finish run
    unfold WriterRequest at step
    split at step
    · obtain ⟨_,_,run⟩ := Then.ok step;exact done run
    exact done step
  unfold ShapeWriter at h
  cases op : a.operation <;> rw [op] at h <;> first | exact read h | cases h

#print axioms shape_writer_gives
#print axioms writer_small
end AuthzProof.SchemaRules
