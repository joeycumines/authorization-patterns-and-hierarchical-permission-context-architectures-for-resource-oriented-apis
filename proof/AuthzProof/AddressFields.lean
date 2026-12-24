module
public import AuthzProof.ResourceReference

/-! §4.2, rules 3 and 4. The addressed field belongs to the request
    message, but its reference must resolve in the file declaring it.
    In particular a child request may be declared in another file. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives DescriptorSize

def HasField (m : Message) (name : Str) := ∃ c ∈ m.fields.val, c.name = name

theorem has_field (m : Message) (name : Str) :
    ∃ c, descriptor.schema.Message.named m name.bytes = .ok c ∧
      (core.option.Option.is_some c = true ↔ HasField m name) := by
  obtain ⟨c,run,spec⟩ := Lookup.named m name.bytes
  refine ⟨c,run,?_⟩
  cases c with
  | none => exact ⟨(by intro h;cases h),fun ⟨c,h,e⟩ =>
      (spec c h (congrArg (fun n : Str => n.bytes.val) e)).elim⟩
  | some c =>
    simp only [Scan.Lookup] at spec
    exact ⟨fun _ => ⟨c,spec.mem,NameParse.str_ext spec.1⟩,fun _ => rfl⟩

def RootsOnly (ps : Slice Pattern) := ps.val ≠ [] ∧ ∀ p ∈ ps.val, p.atoms.val = []

theorem roots_only (ps : Slice Pattern) :
    ∃ b, descriptor.only_root ps = .ok b ∧ (b = true ↔ RootsOnly ps) := by
  suffices aux : ∀ xs, ∃ b, descriptor.only_root_loop ⟨xs⟩ ps = .ok b ∧
      (b = true ↔ ps.val ≠ [] ∧ ∀ p ∈ xs, p.atoms.val = []) from aux ps.val
  intro xs
  induction xs with
  | nil =>
    refine ⟨!(decide (ps.val = [])),?_,by simp⟩
    have empty : core.slice.Slice.is_empty ps = .ok (decide (ps.val = [])) := by
      simp [core.slice.Slice.is_empty];cases ps.val <;> simp
    exact iterate_done (n := 0) (show descriptor.only_root_loop.body ps ⟨[]⟩ =
      .ok (.done (!(decide (ps.val = [])))) by simp [descriptor.only_root_loop.body,empty])
  | cons p ps' ih =>
    obtain ⟨b,tail,valid⟩ := ih
    by_cases e : p.atoms.val = []
    · refine ⟨b,?_,by simpa [e] using valid⟩
      exact (iterate_step (show descriptor.only_root_loop.body ps ⟨p::ps'⟩ = .ok (.cont ⟨ps'⟩) by
        simp [descriptor.only_root_loop.body,empty_known,e])).trans tail
    refine ⟨false,?_,by simp [e]⟩
    exact iterate_done (n := ps'.length+1) (show descriptor.only_root_loop.body ps ⟨p::ps'⟩ =
      .ok (.done false) by simp [descriptor.only_root_loop.body,empty_known,e])

def ParentTarget (s : Schema) (m : Message) (r : Resource) (ps : Slice Pattern) :
    Ans descriptor.Target → Prop :=
  Pick (HasField m pb%"parent")
    (Then (StringFieldMeaning m pb%"parent") fun field =>
      Then (ReferenceTo s m.file field r.resource_type true) fun _ => Ok (.Parent pb%"parent"))
    (Pick (RootsOnly ps) (Ok .Root) (Refuse .InvalidMethodShape))

theorem parent_target_gives {s : Schema} (linked : Ready s) {m} (mem : m ∈ s.messages.val)
    (r : Resource) (ps : Slice Pattern) :
    Gives Eq (descriptor.register.Schema.shape_parent s m r ps) (ParentTarget s m r ps) := by
  unfold descriptor.register.Schema.shape_parent ParentTarget
  obtain ⟨_,run,spec⟩ := has_field m pb%"parent"
  refine known rfl (known run (pick_iff spec (fun _ => ?_) (fun _ => ?_)))
  · exact known rfl (tries (string_field_gives m _) (fun c _ =>
      tries (reference_gives linked (linked.message_file m mem) c _ _) (fun _ _ => ret rfl)
        (by passes)) (by passes))
  · exact pick_test (roots_only ps) (fun _ => ret rfl) (fun _ => ret rfl)

def ResourceName (s : Schema) (message name : Str) :=
  WithMessage s message fun resource =>
  Then (StringFieldMeaning resource name) fun _ => Ok ()

theorem resource_name_gives (s : Schema) [NameTables.Indexed s] (message name : Str) :
    Gives Eq (descriptor.register.Schema.resource_name_field s message name) (ResourceName s message name) := by
  unfold descriptor.register.Schema.resource_name_field ResourceName
  exact with_message_gives (fun m _ => tries (string_field_gives m _) (fun _ _ => ret rfl) (by passes)) rfl

def BodyName (s : Schema) (input : Message) (r : Resource) :=
  Then (MessageField input r.message) fun body =>
  Then (ResourceName s r.message r.name_field) fun _ =>
  Named body.name r.name_field Ok

theorem body_gives {s : Schema} [NameTables.Indexed s] (names : FieldsKnown s) {m} (mem : m ∈ s.messages.val)
    {r} (size : SizedResource r) :
    Gives Eq (descriptor.register.Schema.body_name s m r) (BodyName s m r) := by
  unfold descriptor.register.Schema.body_name BodyName
  refine tries (message_field_gives m _) (fun field h => ?_) (by passes)
  refine tries (resource_name_gives s _ _) (fun _ _ => known rfl (known rfl ?_)) (by passes)
  have one := names m mem field (message_field_mem h)
  have two := size.2.2.2.1
  have cap : limit + 1 + limit < UScalarTy.Usize.size := by decide
  exact named_gives (by unfold Short at *;omega) fun _ _ => ret rfl

theorem body_length {s : Schema} (names : FieldsKnown s) {m} (mem : m ∈ s.messages.val)
    {r} (size : SizedResource r) {x} (h : BodyName s m r (.Ok x)) :
    x.bytes.val.length ≤ limit + 1 + limit := by
  obtain ⟨field,found,rest⟩ := Then.ok h
  obtain ⟨_,_,_,word,eq⟩ := Then.ok rest
  cases eq
  exact Nat.le_trans (named_length word) (Nat.add_le_add
    (Nat.add_le_add_right (names m mem field (message_field_mem found)) 1) size.2.2.2.1)

def ItemPath (nested out : Str) : Prop :=
  out.bytes.val = (pb%"requests[].").bytes.val ++ nested.bytes.val

theorem request_path (nested : Str) (small : nested.bytes.val.length ≤ limit + 1 + limit) :
    Gives Eq (descriptor.register.item_request_path pb%"requests" nested) (ItemPath nested) := by
  have room : 11 + (limit + 1 + limit) < UScalarTy.Usize.size := by decide
  obtain ⟨out,run,eq⟩ := Text.append pb%"requests[]." nested
    (by change 11 + _ < _;omega)
  refine ⟨out,_,run,rfl,fun x => ?_⟩
  rw [text_ext,eq];rfl

def BatchNames (s : Schema) (m : Message) (r : Resource) : Ans Str → Prop :=
  ColumnNamed m pb%"names" fun
    | some c => Pick (HasField m pb%"requests") (Refuse .InvalidMethodShape) <|
        Pick (c.kind = ⟨9,by decide⟩ ∧ c.repeated = true)
          (Then (ReferenceTo s m.file c r.resource_type false) fun _ => Ok pb%"names")
          (Refuse .InvalidMethodShape)
    | none => Pick (HasField m pb%"requests")
        (Then (RepeatedMessageField m pb%"requests") fun child =>
          WithMessage s child fun request =>
          Then (StringFieldMeaning request pb%"name") fun c =>
          Then (ReferenceTo s request.file c r.resource_type false) fun _ => Ok pb%"requests")
        (Refuse .InvalidMethodShape)

set_option maxHeartbeats 1200000 in
theorem batch_names_gives {s : Schema} (linked : Ready s) {m} (mem : m ∈ s.messages.val)
    (r : Resource) :
    Gives Eq (descriptor.register.batch_names_or_requests s m r) (BatchNames s m r) := by
  obtain ⟨names,read,lookup⟩ := Lookup.named m (pb%"names").bytes
  obtain ⟨_,run,spec⟩ := has_field m pb%"requests"
  have only : ∀ v, Scan.Lookup (fun c => c.name.bytes.val = (pb%"names").bytes.val) m.fields.val v ↔ v = names :=
    fun _ => ⟨fun h => h.unique lookup,fun e => e.symm ▸ lookup⟩
  conv => arg 3; ext; simp only [BatchNames,ColumnNamed,only,exists_eq_left]
  unfold descriptor.register.batch_names_or_requests
  refine known rfl (known read (known rfl (known run ?_)))
  cases names with
  | none =>
    refine becomes (ite_eq_right (by decide)) (becomes (ite_eq_right (by decide))
      (pick_iff spec (fun _ => ?_) (fun _ => ret rfl)))
    refine becomes (ite_eq_right (by decide)) (known rfl
      (tries (repeated_message_gives m _) (fun child _ => ?_) (by passes)))
    refine with_message_gives (fun req hr => ?_) rfl
    exact known rfl (tries (string_field_gives req _) (fun c _ =>
      tries (reference_gives linked (linked.message_file req hr) c _ _) (fun _ _ => ret rfl)
        (by passes)) (by passes))
  | some c =>
    refine becomes (ite_eq_left rfl) (pick_iff spec (fun _ => ret rfl) (fun _ => ?_))
    refine becomes (ite_eq_left rfl) (becomes (ite_eq_left rfl) (known rfl (known read ?_)))
    by_cases kind : c.kind = ⟨9,by decide⟩ <;> cases rep : c.repeated <;>
      simp [kind,rep,pick_true trivial,pick_false (not_false : ¬ False)] <;> try exact ret rfl
    exact tries (reference_gives linked (linked.message_file m mem) c _ _) (fun _ _ => ret rfl)
      (by passes)

theorem batch_names_result {s m r x} (h : BatchNames s m r (.Ok x)) :
    x = pb%"names" ∨ x = pb%"requests" := by
  obtain ⟨_ | _,_,h⟩ := h
  · rcases h with ⟨_,h⟩ | ⟨_,bad⟩
    · obtain ⟨_,_,_ | _,_,h⟩ := Then.ok h
      · cases h
      obtain ⟨_,_,h⟩ := Then.ok h
      obtain ⟨_,_,eq⟩ := Then.ok h
      cases eq;exact .inr rfl
    cases bad
  rcases h with ⟨_,bad⟩ | ⟨_,⟨_,h⟩ | ⟨_,bad⟩⟩
  · cases bad
  · obtain ⟨_,_,eq⟩ := Then.ok h
    cases eq;exact .inl rfl
  · cases bad

#print axioms batch_names_gives
#print axioms body_gives
#print axioms parent_target_gives
end AuthzProof.SchemaRules
