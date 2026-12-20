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

def Joined (a : Text) (sep : Str) (b : Text) (K : Text → Ans α → Prop) (o : Ans α) : Prop :=
  ∃ t, t.val = a.val ++ sep.bytes.val ++ b.val ∧ K t o

theorem joined_gives {a b : Text} {sep : Str} {g : Text → Result (Ans α)} {K}
    (room : a.val.length + sep.bytes.val.length + b.val.length < UScalarTy.Usize.size)
    (next : ∀ t : Text, t.val = a.val ++ sep.bytes.val ++ b.val → Gives Eq (g t) (K t)) :
    Gives Eq (name.Text.join a sep b >>= g) (Joined a sep b K) := by
  obtain ⟨t, run, val⟩ := AuthzProof.Text.join a sep b room
  refine known run ((next t val).same fun _ => ⟨?_, fun h => ⟨t, val, h⟩⟩)
  rintro ⟨u, eq, h⟩
  cases show u = t from Slice.val_inj (eq.trans val.symm)
  exact h

abbrev Rpc := descriptor.schema.Rpc
abbrev StandardRule := Service → Rpc → Text → Record → Ans descriptor.Method → Prop
abbrev ExplicitRule := Service → Rpc → Text → Record → Bool → Ans descriptor.Method → Prop

def Residual (path : Text) (rpc : Rpc) (d : descriptor.Disposition) (e : descriptor.MethodEffect) :
    Ans descriptor.Method → Prop :=
  Ok { rpc := path, input := rpc.input, disposition := d, effect := e, requirements := alloc.vec.Vec.new _,
       address := none, batch := none, item_filter := none, server_streaming := rpc.server_streaming,
       writer := none }

def RpcOptions (standard : StandardRule) (explicit : ExplicitRule)
    (svc : Service) (rpc : Rpc) (pkg path : Text) (opts : Record) : Ans descriptor.Method → Prop :=
  Then (Record.StringMeaning opts (tag 2)) fun handler =>
  let partialFlag := (integerVal opts (tag 5)).isSome = true
  let readOnly := numberVal rpc.options (tag 34) = (⟨1, by decide⟩ : Std.U64)
  Pick (Has opts (tag 1))
    (Pick (Has opts (tag 2) ∨ Has opts (tag 3) ∨ Has opts (tag 4) ∨ partialFlag ∨
        rpc.client_streaming = true ∨ rpc.server_streaming = true) (Refuse .InvalidMethodShape)
      (Then (Merged opts (tag 1)) (standard svc rpc path)))
    (Pick (Has opts (tag 2))
      (Pick (handler.val = [] ∨ Has opts (tag 3) ∨ Has opts (tag 4) ∨ partialFlag)
        (Refuse .AmbiguousDeclaration)
        (Residual path rpc (.HandlerPolicy handler) (if readOnly then .ReadOnly else .Unknown)))
      (Pick (Has opts (tag 3))
        (Pick (rpc.client_streaming = true) (Refuse .AmbiguousDeclaration) <|
          Joined rpc.name (Str.ofBytes []) (Str.ofBytes [82,101,113,117,101,115,116]).bytes fun localName =>
          Named pkg localName fun expected =>
          Pick (rpc.input ≠ expected) (Refuse .InvalidMethodShape)
            (explicit svc rpc path opts (decide readOnly)))
        (Refuse .AmbiguousDeclaration)))

def RpcDecl (s : Schema) (standard : StandardRule) (explicit : ExplicitRule)
    (svc : Service) (required : Bool) (rpc : Rpc) : Ans descriptor.Method → Prop :=
  Within s svc.file fun f =>
  Joined svc.name (Str.ofBytes [47]) rpc.name fun path =>
  Then (Annotation s f rpc.options (ascii "google.protobuf.MethodOptions") (tag 51001)
    (ascii "authz.v1.MethodAuthz")) fun
    | none => Pick (required = true) (Refuse .MissingDeclaration) (Residual path rpc .Undeclared .Unknown)
    | some opts => RpcOptions standard explicit svc rpc f.package path opts

private theorem residual_gives (path : Text) (rpc : Rpc) (d e) :
    Gives Eq (do let m ← descriptor.register.Method.residual path rpc d e; pure (.Ok m))
      (Residual path rpc d e) := by
  unfold descriptor.register.Method.residual
  simp only [textClone, bind_ok]
  exact ret rfl

private theorem text_ne (a b : Text) :
    core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText a b =
      .ok (decide (a ≠ b)) := by
  rw [Primitives.trait_ne_exact]
  have eq : name.Text.Insts.CoreCmpPartialEqText.eq a b = .ok (decide (a = b)) := textEquality a b
  simp only [eq]
  by_cases h : a = b <;> simp [h]

set_option maxRecDepth 4096 in
theorem rpc_gives {bytes s} (decl : Declares bytes (.Ok s))
    (svc : Service) (member : svc ∈ s.services.val) (required : Bool)
    (rpc : Rpc) (localRpc : rpc ∈ svc.methods.val)
    (own available : Slice Resource) (logical : Option Text)
    (standard : StandardRule) (explicit : ExplicitRule)
    (std : ∀ path opt, Fit opt → rpc.client_streaming ≠ true → rpc.server_streaming ≠ true →
      Gives Eq (descriptor.register.Schema.read_standard s svc rpc path opt own)
        (standard svc rpc path opt))
    (exp : ∀ path opts, Fit opts → rpc.client_streaming ≠ true →
      ∀ free, Gives Eq (descriptor.register.Schema.read_declared s svc rpc path opts free available logical)
        (explicit svc rpc path opts free)) :
    Gives Eq (descriptor.register.Schema.method s svc rpc required own available logical)
      (RpcDecl s standard explicit svc required rpc) := by
  have linked := declared_linked decl
  have here := List.getElem?_eq_getElem (linked.placed.services svc member)
  obtain ⟨paths, pkgs⟩ := declared_path_bounds decl
  obtain ⟨sn, names⟩ := paths svc member
  have rn := names rpc localRpc
  have pk := pkgs _ (List.mem_of_getElem? here)
  have big : 67108864 < UScalarTy.Usize.size := by decide
  unfold descriptor.register.Schema.method RpcDecl
  refine within_gives here (joined_gives ?_ (fun path _ => ?_))
  · change svc.name.val.length + 1 + rpc.name.val.length < _
    omega
  simp only [Array.to_slice, Array.make, lift, bind_ok]
  refine tries (annotation_gives linked here rpc.options _ (tag 51001) _) ?_ (fun _ => ⟨_, rfl, rfl⟩)
  intro opt ann
  cases opt with
  | none =>
    exact pick (fun _ => ret rfl) (fun _ => residual_gives _ _ _ _)
  | some opts =>
    have fit := annotation_fit ann
    obtain ⟨_, h1, stdFlag⟩ := has_known opts (tag 1)
    obtain ⟨_, h2, handlerFlag⟩ := has_known opts (tag 2)
    obtain ⟨_, h3, reqFlag⟩ := has_known opts (tag 3)
    obtain ⟨_, h4, filterFlag⟩ := has_known opts (tag 4)
    dsimp only [RpcOptions]
    refine known h2 (tries (string_gives _ _) ?_ (fun _ => ⟨_, rfl, rfl⟩))
    intro handler _
    refine known h3 (known h4 (known (integer_known _ _) (known h1 ?_)))
    simp only [pick_or]
    refine pick_iff stdFlag ?_ ?_
    · intro _
      refine pick_iff handlerFlag (fun _ => ret rfl) fun _ => ?_
      refine pick_iff reqFlag (fun _ => ret rfl) fun _ => ?_
      refine pick_iff filterFlag (fun _ => ret rfl) fun _ => ?_
      refine pick (fun _ => ret rfl) fun _ => ?_
      refine pick (fun _ => ret rfl) fun client => ?_
      refine pick (fun _ => ret rfl) fun server => ?_
      exact tries (merged_gives _ fit) (fun derived h =>
        std path derived (merged_fit fit h) client server) (fun _ => ⟨_, rfl, rfl⟩)
    · intro _
      refine pick_iff handlerFlag ?_ ?_
      · intro _
        refine known (textIsEmpty _) (pick_iff decide_eq_true_iff (fun _ => ret rfl) fun _ => ?_)
        refine pick_iff reqFlag (fun _ => ret rfl) fun _ => ?_
        refine pick_iff filterFlag (fun _ => ret rfl) fun _ => ?_
        refine pick (fun _ => ret rfl) fun _ => ?_
        refine known (number_known _ _) ?_
        split <;> exact known rfl (residual_gives _ _ _ _)
      · intro _
        refine pick_iff reqFlag ?_ (fun _ => ret rfl)
        intro _
        refine pick (fun _ => ret rfl) fun client => ?_
        refine known (index_known here) (known (textFrom _) (joined_gives ?_ ?_))
        · change rpc.name.val.length + 0 + 7 < _
          omega
        intro localName eq
        refine named_gives ?_ (fun expected _ => ?_)
        · rw [eq, List.length_append, List.length_append]
          change _ + 1 + (rpc.name.val.length + 0 + 7) < _
          omega
        refine known (text_ne _ _) (pick_iff decide_eq_true_iff (fun _ => ret rfl) fun _ => ?_)
        exact known (number_known _ _) (exp path opts fit client _)

end AuthzProof.SchemaRules
#print axioms AuthzProof.SchemaRules.rpc_gives
