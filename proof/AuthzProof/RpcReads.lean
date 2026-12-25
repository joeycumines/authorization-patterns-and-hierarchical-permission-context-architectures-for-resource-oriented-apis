module
public import AuthzProof.LocalMethodReads
public import AuthzProof.ServiceBounds
public import AuthzProof.MergeImportReads
public import AuthzProof.InterpretBounds

@[expose] public section
open Aeneas.Bounded authz
open AuthzProof.SchemaDecodeFieldsExact (integerVal numberVal)
namespace AuthzProof.SchemaRules
open Gives DescriptorSize

abbrev Rpc := descriptor.schema.Rpc
abbrev StandardRule := Service → Rpc → Str → Record → Ans descriptor.Method → Prop
abbrev ExplicitRule := Service → Rpc → Str → Record → Bool → Ans descriptor.Method → Prop
/-- What an RPC has to meet when a handler or the deployment decides it. -/
abbrev ResidualRule := Service → Rpc → Ans Unit → Prop

def Residual (path : Str) (rpc : Rpc) (d : descriptor.Disposition) (e : descriptor.MethodEffect) :
    Ans descriptor.Method → Prop :=
  Ok { rpc := path, input := rpc.input, disposition := d, effect := e, requirements := alloc.vec.Vec.new _,
       address := none, batch := none, item_filter := none, server_streaming := rpc.server_streaming,
       writer := none }

/-- `item_filter` and `partial_success` have no presence on the wire. Written
    with their default value they say what leaving them out says. -/
def RpcOptions (standard : StandardRule) (explicit : ExplicitRule) (unguarded : ResidualRule)
    (svc : Service) (rpc : Rpc) (path : Str) (opts : Record) : Ans descriptor.Method → Prop :=
  Then (ClosedFields .Method opts) fun _ =>
  Then (Record.StringMeaning opts (tag 2)) fun handler =>
  Then (Record.StringMeaning opts (tag 4)) fun filter =>
  let filterFlag := filter.bytes.val ≠ []
  let partialFlag := numberVal opts (tag 5) ≠ (⟨0, by decide⟩ : Std.U64)
  let readOnly := numberVal rpc.options (tag 34) = (⟨1, by decide⟩ : Std.U64)
  Pick (Has opts (tag 1))
    (Pick (Has opts (tag 2) ∨ Has opts (tag 3) ∨ filterFlag ∨ partialFlag ∨
        rpc.client_streaming = true ∨ rpc.server_streaming = true) (Refuse .InvalidMethodShape)
      (Then (Merged opts (tag 1)) fun d => Then (ClosedFields .Standard d) fun _ => standard svc rpc path d))
    (Pick (Has opts (tag 2))
      (Pick (handler.bytes.val = [] ∨ Has opts (tag 3) ∨ filterFlag ∨ partialFlag)
        (Refuse .AmbiguousDeclaration)
        (Then (unguarded svc rpc) fun _ =>
          Residual path rpc (.HandlerPolicy handler) (if readOnly then .ReadOnly else .Unknown)))
      (Pick (Has opts (tag 3))
        (Pick (rpc.client_streaming = true) (Refuse .AmbiguousDeclaration) <|
          explicit svc rpc path opts (decide readOnly))
        (Refuse .AmbiguousDeclaration)))

def RpcDecl (s : Schema) (standard : StandardRule) (explicit : ExplicitRule) (unguarded : ResidualRule)
    (svc : Service) (required : Bool) (rpc : Rpc) : Ans descriptor.Method → Prop :=
  Within s svc.file fun f =>
  fun o => ∃ path, RpcPath svc.name rpc.name path ∧
  (Named s.extension_package pb%"MethodAuthz" fun payload =>
  Then (Annotation s f rpc.options (ascii "google.protobuf.MethodOptions") s.tags.method payload.bytes.val) fun
    | none => Pick (required = true) (Refuse .MissingDeclaration) <|
        Then (unguarded svc rpc) fun _ => Residual path rpc .Undeclared .Unknown
    | some opts => RpcOptions standard explicit unguarded svc rpc path opts) o

/-- The answer after a check that has passed. -/
theorem after_check {P : Ans Unit → Prop} {Q : Ans α → Prop} {a} (h : Then P (fun _ => Q) (.Ok a)) : Q (.Ok a) := by
  obtain ⟨_,_,h⟩ := Then.ok h; exact h

private theorem residual_gives (path : Str) (rpc : Rpc) (d e) :
    Gives Eq (do let m ← descriptor.register.Method.residual path rpc d e; pure (.Ok m))
      (Residual path rpc d e) := by
  unfold descriptor.register.Method.residual
  simp only [textClone, bind_ok]
  exact ret rfl

set_option maxRecDepth 4096 in
theorem rpc_gives {s : Schema} (linked : Ready s) (fits : FitsPackage s)
    (svc : Service) (member : svc ∈ s.services.val) (required : Bool)
    (paths : PathRoom svc) (rpc : Rpc) (localRpc : rpc ∈ svc.methods.val)
    (own available : Slice Resource) (logical : Option Str)
    (standard : StandardRule) (explicit : ExplicitRule) (unguarded : ResidualRule)
    (std : ∀ path, RpcPath svc.name rpc.name path → ∀ opt, Fit opt →
      rpc.client_streaming ≠ true → rpc.server_streaming ≠ true →
      Gives Eq (descriptor.register.Schema.read_standard s svc rpc path opt own)
        (standard svc rpc path opt))
    (exp : ∀ path, RpcPath svc.name rpc.name path → ∀ opts, Fit opts → rpc.client_streaming ≠ true →
      ∀ free, Gives Eq (descriptor.register.Schema.read_declared s svc rpc path opts free own available logical)
        (explicit svc rpc path opts free))
    (free : Gives Eq (descriptor.register.Schema.check_unguarded s svc rpc own) (unguarded svc rpc)) :
    Gives Eq (descriptor.register.Schema.method s svc rpc required own available logical)
      (RpcDecl s standard explicit unguarded svc required rpc) := by
  have here := List.getElem?_eq_getElem (linked.service_file svc member)
  obtain ⟨path,join,word⟩ := member_path svc.name rpc.name (paths rpc localRpc)
  have uniq (z) : RpcPath svc.name rpc.name z ↔ z = path :=
    ⟨fun h => NameParse.str_ext (h.trans word.symm),fun e => e.symm ▸ word⟩
  unfold descriptor.register.Schema.method RpcDecl
  refine within_gives here ?_
  conv => arg 3; ext; simp only [uniq,exists_eq_left]
  refine known rfl (known rfl (known join (named_known (qualified_room fits (by unfold Short; decide)) fun payload q => ?_)))
  refine tries (annotation_gives here rpc.options _ (linked.method payload q)) ?_ (by passes)
  intro opt ann
  cases opt with
  | none =>
    exact pick (fun _ => ret rfl) (fun _ => tries free (fun _ _ => residual_gives _ _ _ _) (by passes))
  | some opts =>
    have fit := annotation_fit ann
    obtain ⟨_, h1, stdFlag⟩ := Record.has_total opts (tag 1)
    obtain ⟨_, h2, handlerFlag⟩ := Record.has_total opts (tag 2)
    obtain ⟨_, h3, reqFlag⟩ := Record.has_total opts (tag 3)
    unfold RpcOptions
    refine tries (fields_give .Method opts) (fun _ _ => ?_) (by passes)
    refine known h2 (tries (string_gives _ _) ?_ (fun _ => ⟨_, rfl, rfl⟩))
    intro handler _
    refine known h3 (tries (string_gives _ _) (fun filter _ => ?_) (by passes))
    have filterFlag : (!decide (filter.bytes.val = [])) = true ↔ filter.bytes.val ≠ [] := by simp
    refine known (textIsEmpty _) (known (number_known _ _) (known h1 ?_))
    simp only [pick_or]
    refine pick_iff stdFlag ?_ ?_
    · intro _
      refine pick_iff handlerFlag (fun _ => ret rfl) fun _ => ?_
      refine pick_iff reqFlag (fun _ => ret rfl) fun _ => ?_
      refine pick_iff filterFlag (fun _ => ret rfl) fun _ => ?_
      refine pick_iff bne_iff_ne (fun _ => ret rfl) fun _ => ?_
      refine pick (fun _ => ret rfl) fun client => ?_
      refine pick (fun _ => ret rfl) fun server => ?_
      exact tries (merged_gives _ fit) (fun derived h =>
        tries (fields_give .Standard derived) (fun _ _ => std path word derived (merged_fit fit h) client server) (by passes)) (fun _ => ⟨_, rfl, rfl⟩)
    · intro _
      refine pick_iff handlerFlag ?_ ?_
      · intro _
        refine known (textIsEmpty _) (pick_iff decide_eq_true_iff (fun _ => ret rfl) fun _ => ?_)
        refine pick_iff reqFlag (fun _ => ret rfl) fun _ => ?_
        refine pick_iff filterFlag (fun _ => ret rfl) fun _ => ?_
        refine pick_iff bne_iff_ne (fun _ => ret rfl) fun _ => ?_
        refine tries free (fun _ _ => known (number_known _ _) ?_) (by passes)
        split <;> exact known rfl (residual_gives _ _ _ _)
      · intro _
        refine pick_iff reqFlag ?_ (fun _ => ret rfl)
        intro _
        refine pick (fun _ => ret rfl) fun client => ?_
        exact known (number_known _ _) (exp path word opts fit client _)

end AuthzProof.SchemaRules
#print axioms AuthzProof.SchemaRules.rpc_gives
