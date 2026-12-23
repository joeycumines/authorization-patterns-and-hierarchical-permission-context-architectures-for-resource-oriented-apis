module
public import AuthzProof.AddressFields

/-! §4.2 standard shapes. An address follows from the interpreted request
    even when the explicit permission list points somewhere else. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives

def Addressed (r : Resource) (op : descriptor.Standard) (ps : Vec Pattern) (item : Bool)
    (target : descriptor.Target) : Ans descriptor.Address → Prop :=
  Ok ⟨op,r.resource_type,⟨target,ps,item,alloc.vec.Vec.new _⟩⟩

def CreateItem (r : Resource) (ps : Vec Pattern) :=
  Pick (RootsOnly ps) (Addressed r .BatchCreate ps true .Root)
    (Addressed r .BatchCreate ps true (.Parent pb%"requests[].parent"))

def AddressRule (s : Schema) (input : Message) (r : Resource) (op : descriptor.Standard) :
    Ans descriptor.Address → Prop :=
  match op with
  | .Get | .Delete =>
    Then (StringFieldMeaning input pb%"name") fun c =>
    Then (ReferenceTo s input.file c r.resource_type false) fun _ =>
    Addressed r op r.patterns false (.Resource pb%"name")
  | .List | .Create => fun o =>
    ∃ ps, Parents r.patterns ps ∧
      Then (ParentTarget s input r ps) (Addressed r op ps false) o
  | .Update =>
    Then (BodyName s input r) fun path => Addressed r op r.patterns false (.Resource path)
  | .BatchGet | .BatchDelete =>
    Then (BatchNames s input r) fun items =>
    Addressed r op r.patterns true (.Resource
      (if items = pb%"names" then pb%"names[]" else pb%"requests[].name"))
  | .BatchCreate => fun o =>
    ∃ ps, Parents r.patterns ps ∧
      Then (ChildRequest s input) (fun child =>
      Then (MessageField child r.message) fun _ =>
      Pick (HasField child pb%"parent")
        (Then (StringFieldMeaning child pb%"parent") fun c =>
        Then (ReferenceTo s child.file c r.resource_type true) fun _ => CreateItem r ps)
        (CreateItem r ps)) o
  | .BatchUpdate =>
    Then (ChildRequest s input) fun child =>
    Then (BodyName s child r) fun nested o =>
      ∃ path, ItemPath nested path ∧ Addressed r op r.patterns true (.Resource path) o

private theorem create_item {r : Resource} {ps} (parents : Parents r.patterns ps) :
    Gives Eq (descriptor.register.batch_create_target r pb%"requests" >>= fun t => do
      let id ← alloc.string.String.clone r.resource_type
      Result.ok (core.result.Result.Ok (⟨.BatchCreate,id,⟨t,ps,true,alloc.vec.Vec.new _⟩⟩ : descriptor.Address)))
      (CreateItem r ps) := by
  have run := ((parents_give r.patterns).iff _).mpr parents
  obtain ⟨b,roots,eq⟩ := roots_only ps
  unfold CreateItem descriptor.register.batch_create_target
  simp only [alloc.vec.Vec.deref,run,bind_ok,roots]
  cases b with
  | true => rw [pick_true (eq.mp rfl)];exact ret rfl
  | false => rw [pick_false (mt eq.mpr Bool.false_ne_true)];exact ret rfl

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 6000 in
theorem address_gives {s : Schema} (linked : Linked s) (names : FieldsKnown s)
    {input} (mem : input ∈ s.messages.val) {r} (size : SizedResource r) (op) :
    Gives Eq (descriptor.register.Schema.shape_address s input r op) (AddressRule s input r op) := by
  unfold descriptor.register.Schema.shape_address AddressRule
  refine known (patterns_copy r.patterns) ?_
  cases op with
  | Get | Delete =>
    exact known rfl (tries (string_field_gives input _) (fun c _ =>
      tries (reference_gives linked (linked.placed.messages input mem) c _ _)
        (fun _ _ => ret rfl) (by passes)) (by passes))
  | List | Create =>
    exact bind_fact (parents_give r.patterns) fun ps _ =>
      tries (parent_target_gives linked mem r ps) (fun _ _ => ret rfl) (by passes)
  | Update => exact tries (body_gives names mem size) (fun _ _ => ret rfl) (by passes)
  | BatchGet | BatchDelete =>
    refine tries (batch_names_gives linked mem r) (fun items got => ?_) (by passes)
    rcases batch_names_result got with rfl | rfl
    · exact ret rfl
    · exact ret rfl
  | BatchCreate =>
    refine bind_fact (parents_give r.patterns) (fun ps hp => ?_)
    refine tries (child_gives s input) (fun child hc => ?_) (by passes)
    refine tries (message_field_gives child _) (fun _ _ => ?_) (by passes)
    obtain ⟨_,run,present⟩ := has_field child pb%"parent"
    refine known rfl (known run (pick_iff present (fun _ => ?_) (fun _ => known rfl (create_item hp))))
    exact known rfl (tries (string_field_gives child _) (fun c _ =>
      tries (reference_gives linked (linked.placed.messages child (child_mem hc)) c _ _)
        (fun _ _ => known rfl (create_item hp)) (by passes)) (by passes))
  | BatchUpdate =>
    refine tries (child_gives s input) (fun child hc => ?_) (by passes)
    refine tries (body_gives names (child_mem hc) size) (fun nested hn => ?_) (by passes)
    exact known rfl (known rfl (known rfl
      (bind_fact (request_path nested (body_length names (child_mem hc) size hn)) (fun _ _ => ret rfl))))

theorem address_patterns {s input r op a} (h : AddressRule s input r op (.Ok a)) :
    Few r.patterns.val → Few a.binding.patterns.val := by
  intro few
  have limit {ps} (bound : Parents r.patterns ps) : Few ps.val :=
    ⟨Nat.le_trans (by simpa using parents_length bound) few.1,parents_regular bound (by simp) few.2⟩
  cases op with
  | Get | Delete =>
    obtain ⟨_,_,h⟩ := Then.ok h
    obtain ⟨_,_,eq⟩ := Then.ok h; cases eq; exact few
  | List | Create =>
    obtain ⟨_,ps,h⟩ := h
    obtain ⟨_,_,eq⟩ := Then.ok h;cases eq;exact limit ps
  | Update | BatchGet | BatchDelete =>
    obtain ⟨_,_,eq⟩ := Then.ok h;cases eq; exact few
  | BatchCreate =>
    obtain ⟨ps,hp,h⟩ := h
    obtain ⟨_,_,h⟩ := Then.ok h
    obtain ⟨_,_,h⟩ := Then.ok h
    have done : CreateItem r ps (.Ok a) := by
      rcases h with ⟨_,h⟩ | ⟨_,h⟩
      · obtain ⟨_,_,h⟩ := Then.ok h
        obtain ⟨_,_,h⟩ := Then.ok h;exact h
      exact h
    rcases done with ⟨_,eq⟩ | ⟨_,eq⟩ <;> cases eq <;> exact limit hp
  | BatchUpdate =>
    obtain ⟨_,_,h⟩ := Then.ok h
    obtain ⟨_,_,_,_,eq⟩ := Then.ok h;cases eq;exact few

#print axioms address_gives
#print axioms address_patterns
end AuthzProof.SchemaRules
