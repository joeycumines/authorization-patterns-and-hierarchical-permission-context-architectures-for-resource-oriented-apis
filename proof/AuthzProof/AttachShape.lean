module
public import AuthzProof.DeclaredVars
public import AuthzProof.Identify

/-! §§4.2, 4.5. An explicit declaration may describe a custom method which
    merely resembles a standard method. Only an actual shape contributes
    an address. Once attached, errors reading its writer are fatal. An RPC
    that may write a guarded resource it is not matched to is refused. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives

def SetVars (a : descriptor.Address) (vars : Vec Str) :=
  { a with binding := {a.binding with wildcard_variables := vars} }

def AttachAddress (s : Schema) (input : Message) (r : Resource) (base : descriptor.Method)
    (a : descriptor.Address) (o : Ans descriptor.Method) : Prop :=
  ∃ vars, DeclaredVars base.requirements a.binding.target vars ∧
    let withVars := SetVars a vars
    Then (ShapeWriter s input r withVars)
      (fun writer => Ok {base with address := some withVars,writer}) o

def Attach (s : Schema) (svc : Service) (rpc : Rpc) (own : Vec Resource)
    (input output : Message) (base : descriptor.Method) :=
  Within s svc.file fun f =>
  Pick (StandardRequest f.package rpc)
    (fun o => ∃ found, Identified s svc rpc input output own found ∧ match found with
      | .Err _ => Refuse .InvalidMethodShape o
      | .Ok (.Err _) => Ok base o
      | .Ok (.Ok (i,a)) => ∃ r, own.val[i.val]? = some r ∧ AttachAddress s input r base a o)
    (Ok base)

set_option maxHeartbeats 1000000 in
theorem attach_gives {s : Schema} (inputs : MethodInputs s) {svc} (hs : svc ∈ s.services.val)
    {rpc} (hr : rpc ∈ svc.methods.val) {rs} (sizes : SizedList rs)
    {input} (hi : input ∈ s.messages.val) (output : Message) {base : descriptor.Method}
    (fit : RequirementsFit base.requirements) :
    Gives Settled (descriptor.register.Schema.attach_shape s svc rpc base input output rs)
      (Attach s svc rpc rs input output base) := by
  have := inputs.linked.indexed
  have here := List.getElem?_eq_getElem (inputs.linked.service_file svc hs)
  have room := inputs.paths svc hs _ here rpc hr
  unfold descriptor.register.Schema.attach_shape Attach Within
  conv => arg 3; ext; simp only [here,Option.some.injEq,exists_eq_left']
  refine pick_test (standard_request here rpc (by omega)) (fun _ => ?_) (fun _ => ret Settled.ok)
  refine bind_fact (inputs.identify hs hr sizes hi output) (fun found matched => ?_)
  rcases found with (⟨i,a⟩ | _) | _
  case Err => exact ret Settled.err
  case Ok.Err => exact ret Settled.ok
  obtain ⟨_,r,_,_,idx,_⟩ := Identified.at matched
  have size := sizes r (List.mem_of_getElem? idx)
  conv => arg 3; ext; simp only [idx,Option.some.injEq,exists_eq_left']
  refine known (slice_at idx) (bind_fact (declared_vars fit a.binding.target) (fun vars _ => ?_))
  exact tries (shape_writer_gives (inputs.shape size) inputs.names input (SetVars a vars))
    (fun _ _ => ret Settled.ok) (fun _ => ⟨_,rfl,Settled.err⟩)

/-- Attaching a shape leaves the method alone, or gives it the address of a resource it fits and the writer over that. -/
theorem Attach.ok {s svc rpc own input output base m} (h : Attach s svc rpc own input output base (.Ok m)) :
    m = base ∨ ∃ (i : Nat) (r : Resource) (op : descriptor.Standard) (a : descriptor.Address) (vars : Vec Str) (writer : Option descriptor.Writer), own.val[i]? = some r ∧ AddressRule s input r op (.Ok a) ∧
      ShapeWriter s input r (SetVars a vars) (.Ok writer) ∧ m = {base with address := some (SetVars a vars),writer} := by
  obtain ⟨_,_,⟨_,found,matched,h⟩ | ⟨_,eq⟩⟩ := h
  case inr => cases eq; exact .inl rfl
  match found with
  | .Err _ => cases h
  | .Ok (.Err _) => cases h; exact .inl rfl
  | .Ok (.Ok (i,a)) =>
    obtain ⟨r,at_,vars,_,h⟩ := h
    obtain ⟨writer,wrote,eq⟩ := Then.ok h
    cases eq
    obtain ⟨_,r',op,_,at',_,addr⟩ := Identified.at matched
    cases at_.symm.trans at'
    exact .inr ⟨i.val,r,op,a,vars,writer,at_,addr,wrote,rfl⟩

theorem attached_small {s svc rpc rs input output base m} (inputs : MethodInputs s)
    (sizes : SizedList rs) (fit : RequirementsFit base.requirements) (blank : base.writer = none)
    (nowhere : base.address = none) (read : Attach s svc rpc rs input output base (.Ok m)) :
    m.requirements = base.requirements ∧ SmallMethod m := by
  have := inputs.linked.indexed
  rcases read.ok with rfl | ⟨i,r,op,a,vars,writer,idx,addr,hw,rfl⟩
  · exact ⟨rfl,fit.1,fun x hx => (fit.2 x hx).1,(fun w hw => by rw [blank] at hw;cases hw),fun a ha => by rw [nowhere] at ha;cases ha⟩
  have size := sizes r (List.mem_of_getElem? idx)
  have own : SmallBinding (SetVars a vars).binding := address_patterns (a := a) addr size.2.2.2.2.1
  refine ⟨rfl,fit.1,fun x hx => (fit.2 x hx).1,?_,fun _ e => by cases e; exact own⟩
  intro w e
  change writer = some w at e
  subst writer
  exact writer_small hw (inputs.shape size) inputs.fields own

#print axioms attach_gives
#print axioms attached_small
end AuthzProof.SchemaRules
