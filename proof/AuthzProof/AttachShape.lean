module
public import AuthzProof.DeclaredVars

/-! §4.2. An explicit declaration may describe a custom method which
    merely resembles a standard method. Only an actual shape contributes
    an address. Once attached, errors reading its writer are fatal. -/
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

def RecognizeShape (s : Schema) (rpc : Rpc) (pkg : Str) (own : Vec Resource)
    (input output : Message) (base : descriptor.Method) (o : Ans descriptor.Method) : Prop :=
  ∃ shape, ShapeFrom rpc.name.bytes.val own.val 0 shape ∧
    match shape with
    | .Err _ => Ok base o
    | .Ok (index,op) => ∃ r, own.val[index.val]? = some r ∧
      Pick (StandardOutput op pkg rpc r.message output)
        (fun out => ∃ result, AddressRule s input r op result ∧
          match result with
          | .Err _ => Ok base out
          | .Ok a => AttachAddress s input r base a out)
        (Ok base) o

def Attach (s : Schema) (svc : Service) (rpc : Rpc) (own : Vec Resource)
    (input output : Message) (base : descriptor.Method) :=
  Within s svc.file fun f =>
  Pick (StandardInput f.package rpc ∧ rpc.client_streaming = false ∧ rpc.server_streaming = false)
    (RecognizeShape s rpc f.package own input output base) (Ok base)

theorem sizes_room {rs} (sizes : SizedList rs) : ShapeRoom rs := by
  intro r mem
  obtain ⟨_,noun,plural,_⟩ := sizes r mem
  have bound : DescriptorSize.limit + 11 < UScalarTy.Usize.size := by decide
  exact ⟨Nat.lt_of_le_of_lt (Nat.add_le_add_right noun 11) bound,
    Nat.lt_of_le_of_lt (Nat.add_le_add_right plural 11) bound⟩

set_option maxHeartbeats 1000000 in
theorem attach_gives {s : Schema} (inputs : MethodInputs s) {svc} (hs : svc ∈ s.services.val)
    {rpc} (hr : rpc ∈ svc.methods.val) {rs} (sizes : SizedList rs)
    {input} (hi : input ∈ s.messages.val) (output : Message) {base : descriptor.Method}
    (fit : RequirementsFit base.requirements) :
    Gives Settled (descriptor.register.Schema.attach_shape s svc rpc base input output rs)
      (Attach s svc rpc rs input output base) := by
  classical
  have lt := inputs.linked.placed.services svc hs
  have here := List.getElem?_eq_getElem lt
  have room := inputs.paths svc hs _ here rpc hr
  obtain ⟨full,word,correct⟩ := standard_name _ rpc (by omega :
    (s.files.val[svc.file.val]).package.bytes.val.length + rpc.name.bytes.val.length + 8 < UScalarTy.Usize.size)
  unfold descriptor.register.Schema.attach_shape Attach
  refine within_gives here (known (index_known here) (known rfl (known rfl (known word (known (stringNe _ _) ?_)))))
  by_cases same : rpc.input = full
  case neg =>
    rw [pick_false (fun h => same (correct.mpr h.1))]
    exact becomes (ite_eq_left (by simp [same])) (ret Settled.ok)
  refine becomes (ite_eq_right (by simp [same])) ?_
  by_cases client : rpc.client_streaming = true
  · rw [pick_false (by simp [client])];exact becomes (ite_eq_left client) (ret Settled.ok)
  refine becomes (ite_eq_right client) ?_
  by_cases stream : rpc.server_streaming = true
  · rw [pick_false (by simp [stream])];exact becomes (ite_eq_left stream) (ret Settled.ok)
  rw [pick_true ⟨correct.mp same,Bool.eq_false_iff.mpr client,Bool.eq_false_iff.mpr stream⟩]
  refine becomes (ite_eq_right stream) (bind_fact (read_shape_gives rpc rs (sizes_room sizes))
    (fun shape declared => ?_))
  rcases shape with ⟨i,op⟩ | e
  case Err => exact ret Settled.ok
  obtain ⟨n,r,pos,at_r,_⟩ := ShapeFrom.selected declared
  have idx : rs.val[i.val]? = some r := by simpa [pos] using at_r
  have size := sizes r (List.mem_of_getElem? idx)
  conv => arg 3; ext; simp only [idx,Option.some.injEq,exists_eq_left']
  refine known (slice_at idx) (known (standard_output_eq _ _ _ _ _ _ room)
    (pick_iff decide_eq_true_iff (fun _ => ?_) (fun _ => ret Settled.ok)))
  refine bind_fact (address_gives inputs.linked inputs.names hi size op) (fun result _ => ?_)
  cases result with
  | Err _ => exact ret Settled.ok
  | Ok a =>
    refine bind_fact (declared_vars fit a.binding.target) (fun vars _ => ?_)
    exact tries (shape_writer_gives (inputs.shape size) inputs.names input (SetVars a vars))
      (fun _ _ => ret Settled.ok) (fun _ => ⟨_,rfl,Settled.err⟩)

theorem attached_small {s svc rpc rs input output base m} (inputs : MethodInputs s)
    (sizes : SizedList rs) (fit : RequirementsFit base.requirements) (blank : base.writer = none)
    (nowhere : base.address = none) (read : Attach s svc rpc rs input output base (.Ok m)) :
    m.requirements = base.requirements ∧ SmallMethod m := by
  have same (h : Ok base (.Ok m)) : m.requirements = base.requirements ∧ SmallMethod m := by
    cases h
    exact ⟨rfl,fit.1,fun x hx => (fit.2 x hx).1,(fun w hw => by rw [blank] at hw;cases hw),fun a ha => by rw [nowhere] at ha;cases ha⟩
  obtain ⟨_,_,⟨_,shape,_,read⟩ | ⟨_,eq⟩⟩ := read
  case inr => exact same eq
  rcases shape with ⟨i,op⟩ | e
  case Err => exact same read
  obtain ⟨r,idx,⟨_,result,addr,read⟩ | ⟨_,eq⟩⟩ := read
  case inr => exact same eq
  cases result with
  | Err _ => exact same read
  | Ok a =>
    have size := sizes r (List.mem_of_getElem? idx)
    obtain ⟨vars,_,read⟩ := read
    obtain ⟨writer,hw,eq⟩ := Then.ok read
    cases eq
    have own : SmallBinding (SetVars a vars).binding := address_patterns (a := a) addr size.2.2.2.2.1
    refine ⟨rfl,fit.1,fun x hx => (fit.2 x hx).1,?_,fun _ e => by cases e; exact own⟩
    intro w e
    change writer = some w at e
    subst writer
    exact writer_small hw (inputs.shape size) inputs.fields
      (address_patterns (a := a) addr size.2.2.2.2.1)

#print axioms attach_gives
#print axioms attached_small
end AuthzProof.SchemaRules
