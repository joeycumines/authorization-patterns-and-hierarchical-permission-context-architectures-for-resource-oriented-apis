module
public import AuthzProof.Execution
public import AuthzProof.BinderSingleVerified

/-! A complete path for the ordinary List/Get case. There is no
    interpreter-success, registration-success, decoder or binder premise.
    The shape restriction applies only to a selected declarative RPC,
    so missing declarations and earlier refusals remain in scope. -/
@[expose] public section
open Aeneas.Bounded authz server.flow
namespace AuthzProof.Enforcement
open FromDescriptors Binder

def Plain (i : Installation) (rpc : Str) :=
  ∀ catalog, Interpreted i (.Ok catalog) → ∀ d ∈ catalog.methods.val,
    d.rpc = rpc → d.disposition = .Requirements → d.requirements.val ≠ [] →
    Single d ∧ SinglePaths d ∧ ∀ r ∈ d.requirements.val, r.condition = none

def SingleBody : Binding := fun c d call aliases out =>
  match out with
  | none => ∀ message, ¬ BinaryRules.Reads c.schema d call.body.val message
  | some plan => ∃ message, BinaryRules.Reads c.schema d call.body.val message ∧
      PlanFor RootText (SinglePlan AddressRead (fun _ => True)) c d message (.Verified aliases) plan

private theorem single_count {m aliases active rs before after}
    (trace : Binder.Collected (RequirementFor AddressRead active m aliases) rs before after) :
    after.1.val.length ≤ before.1.val.length + rs.length := by
  induction trace with
  | ready => exact Nat.le_refl _
  | check head _ ih =>
    rcases head with ⟨_,_,_,append,_⟩ | ⟨_,rfl⟩
    · rw [append,List.length_append,List.length_singleton] at ih
      rw [List.length_cons];omega
    rw [List.length_cons];omega

private theorem single_resident {m aliases active plan d}
    (small : SchemaRules.SmallMethod d)
    (single : SinglePlan AddressRead active d m aliases plan) : PlanResident plan := by
  obtain ⟨raw,op,_,_,_,trace,_,_,report,_,rfl⟩ := single
  have size : raw.val.length ≤ 0 + d.requirements.val.length := single_count trace
  have limit := small.1
  have same : op.val.length = raw.val.length := by
    rcases report with ⟨_,⟨_,_,_,eq⟩ | ⟨_,eq⟩⟩ | ⟨_,eq⟩ <;> simp [eq]
  change op.val.length + 0 + 0 ≤ Storage.userEnd
  unfold Storage.userEnd;omega

/-- The chosen IDs leave the blank item of an empty batch alone. -/
theorem finalized_blank {text c d m base plan} (h : Finalized text c d m base plan) : plan.blank = base.blank := by
  unfold Finalized at h
  cases addr : d.address <;> rw [addr] at h <;> dsimp only at h
  · rw [h]
  rcases h with ⟨_,checked⟩ | ⟨_,⟨_,_,_,⟨_,rfl⟩ | ⟨_,rfl⟩⟩ | ⟨_,rfl⟩⟩
  · rw [checked.rest]
  all_goals rfl

/-- The chosen IDs mark a plan. They add no check and no item. -/
theorem finalized_counts {text c d m base plan} (h : Finalized text c d m base plan) :
    plan.operation = base.operation ∧ plan.items.val.length = base.items.val.length ∧
      CheckCount plan.items.val = CheckCount base.items.val := by
  unfold Finalized at h
  cases addr : d.address <;> rw [addr] at h <;> dsimp only at h
  · subst plan; exact ⟨rfl,rfl,rfl⟩
  rcases h with ⟨_,checked⟩ | ⟨_,⟨_,_,_,⟨_,rfl⟩ | ⟨_,rfl⟩⟩ | ⟨_,rfl⟩⟩
  · refine ⟨by rw [checked.rest],checked.size,congrArg List.sum (List.ext_getElem? fun k => ?_)⟩
    simp only [List.getElem?_map]
    cases old : base.items.val[k]? with
    | none =>
      rw [List.getElem?_eq_none (checked.size ▸ List.getElem?_eq_none_iff.mp old)]
    | some x =>
      obtain ⟨y,here,⟨_,rfl⟩ | ⟨_,rfl⟩⟩ := checked.items k x old <;> rw [here] <;> rfl
  all_goals exact ⟨rfl,rfl,rfl⟩

private theorem finalized_resident {c d m base plan}
    (h : Finalized RootText c d m base plan) (live : PlanResident base) : PlanResident plan := by
  obtain ⟨operation,items,checks⟩ := finalized_counts h
  unfold PlanResident at live ⊢
  rw [operation,items,checks];exact live

def BinaryCall (rpc : Str) (body : Slice Std.U8) : request.Call :=
  ⟨rpc,.Protobuf,body⟩

theorem single_binding {i rpc} (plain : Plain i rpc) (bytes : Slice Std.U8)
    (aliases : Mappings) (targets : PlanNames.Targets (.Verified aliases)) :
    BoundOn i SingleBody (BinaryCall rpc bytes) aliases := by
  intro cat desc live
  have facts := (SchemaRules.catalog_facts desc).2.2.2
  have := facts.indexed
  constructor
  · intro _ m mem eq declared ne
    obtain ⟨single,paths,active⟩ := plain _ desc m mem eq declared ne
    exact bind_single_protobuf facts live m mem (BinaryCall rpc bytes) (.Verified aliases) rfl single paths
      active targets (fun s d data => BinaryRules.Reads s d data.val)
  intro _ m mem _ _ _ plan success
  obtain ⟨msg,decoded,base,read,final⟩ := success
  have sound := readable_binary ((BinaryRules.decode_exact _ _ _ msg).mpr decoded)
  have safe := PlanLaw.finalized_input final (single_verified_input live mem sound read)
  exact ⟨safe.operation,safe.items,safe.parent,safe.target,safe.itemTargets,
    finalized_resident final (single_resident (facts.methods m mem) read)⟩

theorem single_call {i caller rpc} (inputs : Inputs i caller) (revision : Str) (plain : Plain i rpc)
    (bytes : Slice Std.U8) (aliases : Mappings) (targets : PlanNames.Targets (.Verified aliases))
    {observations} (rep : HistoryRepresentation observations) :
    ∃ initial, PublicCall i caller revision (BinaryCall rpc bytes) aliases = .ok initial ∧
      (∀ result, Served i caller revision (Answer SingleBody (BinaryCall rpc bytes) aliases) result ↔
        result = initial) ∧
      ∀ pin reply, initial = .served pin reply →
        ∃ final remaining, ObservationCalls observations reply final remaining ∧ LiveReply final ∧
          remaining <:+ observations ∧
          ∀ r rest, Consume Resumes observations reply r rest ↔ r = final ∧ rest = remaining :=
  from_descriptors_history inputs revision (single_binding plain bytes aliases targets) rep

#print axioms single_call
end AuthzProof.Enforcement
