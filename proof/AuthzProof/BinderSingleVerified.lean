module
public import AuthzProof.BinderSingle
public import AuthzProof.BinderVerified

/-! The singular, writer-free fragment composes the real descriptor,
    row, and alias laws. The request-level checks also carry the facts
    needed by the status formatter and target scheduler. -/

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.Binder
open Gives

def SingleBinding (d : descriptor.Method) (b : descriptor.Binding) : Prop :=
  (∃ r ∈ d.requirements.val, r.binding = b) ∨ (∃ a, d.address = some a ∧ a.binding = b)

def SinglePaths (d : descriptor.Method) : Prop :=
  ∀ b, SingleBinding d b → ∀ path, PathOf b path → Utf8Valid path.bytes.val

private theorem binding_live {c : descriptor.Catalog} (live : Resident c)
    {d : descriptor.Method} (mem : d ∈ c.methods.val) {b : descriptor.Binding} (source : SingleBinding d b) :
    Etag.StorageCost.bindCost b ≤ Storage.userEnd := by
  open Etag.StorageCost in
  have methods : items method c.methods.val ≤ Storage.userEnd := Nat.le_trans (Nat.le_add_left ..) live
  have bound := Nat.le_trans (Etag.item_le mem Etag.StorageCost.method) methods
  have direct : Etag.StorageCost.bindCost b ≤ Etag.StorageCost.method d := by
    rcases source with ⟨r, present, rfl⟩ | ⟨a, present, rfl⟩
    · have size := Etag.item_le present Etag.StorageCost.req
      have charge : Etag.StorageCost.bindCost r.binding ≤ Etag.StorageCost.req r := by
        unfold Etag.StorageCost.req
        omega
      unfold Etag.StorageCost.method
      omega
    · unfold Etag.StorageCost.method
      rw [present]
      unfold Etag.StorageCost.optional Etag.StorageCost.addr
      dsimp only
      omega
  exact Nat.le_trans direct bound

private theorem path_room {b : descriptor.Binding} (live : Etag.StorageCost.bindCost b ≤ Storage.userEnd)
    {path : Str} (h : PathOf b path) : path.bytes.val.length + 1 < UScalarTy.Usize.size := by
  have charge : path.bytes.val.length ≤ Etag.StorageCost.bindCost b := by
    unfold Etag.StorageCost.bindCost
    rcases h with tag | tag | tag <;> rw [tag] <;> simp [Etag.StorageCost.target, Etag.StorageCost.text] <;> omega
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_trans charge live) 1) (by decide)

private theorem wildcard_room {b : descriptor.Binding} (live : Etag.StorageCost.bindCost b ≤ Storage.userEnd) :
    b.wildcard_variables.val.length + 256 < UScalarTy.Usize.size := by
  have charge : b.wildcard_variables.val.length ≤ Etag.StorageCost.bindCost b := by
    unfold Etag.StorageCost.bindCost Etag.StorageCost.items
    omega
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_trans charge live) 256) (by decide)

theorem single_verified_plan {c : descriptor.Catalog} (live : Resident c)
    {d : descriptor.Method} (mem : d ∈ c.methods.val) (small : SchemaRules.SmallMethod d) (single : Single d)
    (paths : SinglePaths d) (unconditional : ∀ r ∈ d.requirements.val, r.condition = none)
    (m : request.Message) (sound : Readable m) (aliases : alias.Aliases)
    (targets : PlanNames.Targets aliases) :
    Gives Eq (request.bind_message_with_aliases d m aliases)
      (SinglePlan AddressRead (fun _ => True) d m aliases) := by
  have check (b : descriptor.Binding) (source : SingleBinding d b) (p : descriptor.Permission) :=
    direct m sound b p aliases
      (fun path h => ⟨paths b source path h, path_room (binding_live live mem source) h⟩)
      targets (wildcard_room (binding_live live mem source))
  refine single_plan d m aliases single small sound AddressRead (fun _ => True) ?_ ?_ ?_
  · intro r present
    simp only [request.requirement_active, unconditional r present]
    exact (ret rfl).same fun b => by simp
  · exact fun r present => check r.binding (.inl ⟨r, present, rfl⟩) r.permission
  · exact fun a present r _ => check a.binding (.inr ⟨a, present, rfl⟩) r.permission

theorem single_verified_input {c : descriptor.Catalog} (live : Resident c)
    {d : descriptor.Method} (mem : d ∈ c.methods.val)
    {m : request.Message} (sound : Readable m) {aliases active plan}
    (h : SinglePlan AddressRead active d m aliases plan) : PlanLaw.PlanInput plan := by
  obtain ⟨raw, operation, target, allow, validate, stages, _, _, reporting, selected, rfl⟩ := h
  have safe (r : descriptor.Requirement) (present : r ∈ d.requirements.val)
      (b : descriptor.Binding) (c' : request.Check)
      (h : DirectCheck AddressRead m b r.permission aliases c') :
      Enforcement.CheckInput c' :=
    direct_check_input sound h (requirement_key_live live mem present) (fun _ _ => address_real)
  have initial : ∀ c' ∈ raw.val, Enforcement.CheckInput c' := by
    suffices all : ∀ rs s out, Collected (RequirementFor AddressRead active m aliases) rs s out →
        (∀ r ∈ rs, r ∈ d.requirements.val) → (∀ c' ∈ s.1.val, Enforcement.CheckInput c') →
        ∀ c' ∈ out.1.val, Enforcement.CheckInput c' by
      exact all _ _ _ stages (fun _ h => h) (by simp [InitialChecks])
    intro rs s out trace
    induction trace with
    | ready => exact fun _ initial => initial
    | check step _ ih =>
      intro members initial
      refine ih (fun r hr => members r (List.mem_cons_of_mem _ hr)) ?_
      rcases step with ⟨_, c', made, appended, _⟩ | ⟨_, rfl⟩
      · intro y hy
        rw [appended] at hy
        rcases List.mem_append.mp hy with early | last
        · exact initial y early
        · cases List.mem_singleton.mp last
          exact safe _ (members _ List.mem_cons_self) _ _ made
      · exact initial
  refine ⟨?_, by simp, by simp, by simp, ?_, by simp⟩
  · rcases reporting with ⟨_, report⟩ | ⟨_, eq⟩
    · exact reported_check_input live mem report initial
    · rw [eq]
      exact initial
  · intro n saved
    unfold TargetOf at selected
    split at selected
    · rename_i a r _ first
      obtain ⟨check, made, eq⟩ := selected
      have present : r ∈ d.requirements.val := List.mem_of_head? first
      exact (safe r present a.binding check made).name n (Option.some.inj ((congrArg Prod.fst eq).symm.trans saved))
    · rw [selected] at saved
      cases saved

theorem bind_single_exact {c : descriptor.Catalog} (facts : SchemaRules.CatalogFacts c) (live : Resident c)
    (d : descriptor.Method) (mem : d ∈ c.methods.val) (call : request.Call) (aliases : alias.Aliases)
    (single : Single d) (paths : SinglePaths d) (unconditional : ∀ r ∈ d.requirements.val, r.condition = none)
    (targets : PlanNames.Targets aliases)
    (json : BodyMeaning)
    (jsonExact : call.encoding = .ProtoJson →
      Gives Enforcement.Decoded (request.json.decode c.schema d call.body) (DecodedAs (json c.schema d call.body)))
    (jsonTree : call.encoding = .ProtoJson → ∀ m, json c.schema d call.body m → Readable m) :
    Gives Enforcement.Decoded (request.bind_with_aliases c d call aliases)
      (PlanLaw.BodyPlan json (SinglePlan AddressRead (fun _ => True)) c d call aliases) :=
  have := facts.indexed
  PlanLaw.bind_exact facts live d mem call aliases json _ jsonExact jsonTree
    (fun small m read => single_verified_plan live mem small single paths unconditional m read aliases targets)
    (fun _ reads _ made =>
      have input := single_verified_input live mem (PlanLaw.body_readable jsonTree reads) made
      ⟨input.target, input.itemTargets⟩)

theorem bind_single_input {c : descriptor.Catalog} [NameTables.Indexed c.schema] (live : Resident c)
    {d : descriptor.Method} (mem : d ∈ c.methods.val) {call aliases json plan}
    (jsonTree : call.encoding = .ProtoJson → ∀ m, json c.schema d call.body m → Readable m)
    (made : PlanLaw.BodyPlan json (SinglePlan AddressRead (fun _ => True)) c d call aliases (some plan)) :
    PlanLaw.PlanInput plan :=
  PlanLaw.body_plan_input made (fun _ reads _ base =>
    single_verified_input live mem (PlanLaw.body_readable jsonTree reads) base)

theorem bind_single_protobuf {c : descriptor.Catalog} (facts : SchemaRules.CatalogFacts c) (live : Resident c)
    (d : descriptor.Method) (mem : d ∈ c.methods.val) (call : request.Call) (aliases : alias.Aliases)
    (protobuf : call.encoding = .Protobuf)
    (single : Single d) (paths : SinglePaths d) (unconditional : ∀ r ∈ d.requirements.val, r.condition = none)
    (targets : PlanNames.Targets aliases) (json : BodyMeaning) :
    Gives Enforcement.Decoded (request.bind_with_aliases c d call aliases)
      (PlanLaw.BodyPlan json (SinglePlan AddressRead (fun _ => True)) c d call aliases) :=
  have := facts.indexed
  bind_single_exact facts live d mem call aliases single paths unconditional targets json
    (fun h => by cases protobuf.symm.trans h) (fun h => by cases protobuf.symm.trans h)

#print axioms bind_single_exact
#print axioms single_verified_input
#print axioms bind_single_input
#print axioms bind_single_protobuf

section Closed

private def validationFlag : descriptor.schema.Column :=
  ⟨pb%"validate_only", pb%"validateOnly", ⟨1, by decide⟩, ⟨8, by decide⟩,
    none, false, none, false, false, false, ⟨⟨[], by decide⟩⟩⟩

private def listPermission : descriptor.Permission :=
  ⟨pb%"widgets.list", pb%"widgets.example/Widget", pb%"list", .Read, false⟩

private def listMethod : descriptor.Method :=
  ⟨pb%"widgets.WidgetService/ListWidgets", pb%"widgets.ListWidgetsRequest", .Requirements, .ReadOnly,
    ⟨[⟨listPermission, ⟨.Root, ⟨[], by decide⟩, false, ⟨[], by decide⟩⟩, none⟩], by decide⟩,
    none, none, none, false, none⟩

private def listCatalog : descriptor.Catalog :=
  ⟨pb%"widgets.WidgetService", some pb%"widgets.example", ⟨[], by decide⟩,
    ⟨[listMethod], by decide⟩, ⟨[], by decide⟩,
    ⟨pb%"authz.v1", ⟨⟨50000, by decide⟩, ⟨50001, by decide⟩, none⟩, false, ⟨[], by decide⟩,
      ⟨[⟨⟨0, by decide⟩, pb%"widgets.ListWidgetsRequest", ⟨[validationFlag], by decide⟩,
        false, ⟨⟨[], by decide⟩⟩⟩], by decide⟩,
      ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨.new _, .new _⟩,
      ⟨⟨[(pb%"widgets.ListWidgetsRequest").bytes], by decide⟩, ⟨[.Key ⟨0, by decide⟩], by decide⟩⟩, ⟨.new _, .new _⟩,
      ⟨.new _, .new _, .new _, .new _, .new _, .new _, .new _⟩⟩⟩

private def expectedValidation : request.Plan :=
  let check : request.Check :=
    ⟨listPermission, .Root, pb%"widgets.list", pb%"", false, false, .Concrete ⟨pb%"", ⟨[], by decide⟩⟩, none⟩
  { operation := ⟨[check], by change 1 < UScalarTy.Usize.size; decide⟩
    items := ⟨[], by decide⟩
    chosen_id := pb%""
    writes := ⟨[], by decide⟩
    batch_mask := none
    blank := none
    target := none
    hidden := false
    parent := none
    «partial» := false
    allow_missing := false
    validate_only := true
    invalid := false }

-- Field 1 holds the boolean validate_only. The plan still asks for widgets.list.
private theorem validates_reduce :
    request.bind_with_aliases listCatalog listMethod
      ⟨listMethod.rpc, .Protobuf, (Str.ofBytes [8, 1]).bytes⟩ (.Verified ⟨[], by decide⟩) =
      .ok (.Ok expectedValidation) := rfl

private theorem malformed_reduce :
    request.bind_with_aliases listCatalog listMethod
      ⟨listMethod.rpc, .Protobuf, (Str.ofBytes [0]).bytes⟩ (.Verified ⟨[], by decide⟩) =
      .ok (.Err .Malformed) := rfl

#print axioms validates_reduce
#print axioms malformed_reduce
#reduce (implicits := true) request.bind_with_aliases listCatalog listMethod
  ⟨listMethod.rpc, .Protobuf, (Str.ofBytes [8, 1]).bytes⟩ (.Verified ⟨[], by decide⟩)
#reduce request.bind_with_aliases listCatalog listMethod
  ⟨listMethod.rpc, .Protobuf, (Str.ofBytes [0]).bytes⟩ (.Verified ⟨[], by decide⟩)

end Closed
end AuthzProof.Binder
