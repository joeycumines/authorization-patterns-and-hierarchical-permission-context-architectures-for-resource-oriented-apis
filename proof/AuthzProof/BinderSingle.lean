module
public import AuthzProof.BinderRequirements
public import AuthzProof.BinderFlags
public import AuthzProof.BinderReports
public import AuthzProof.PlanLaw

/-! A single request without a writer has only operation checks. The binder
    still keeps the addressed target, request flags, and upsert diagnostic. -/

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.Binder
open Gives

structure Single (d : descriptor.Method) : Prop where
  noBatch : d.batch = none
  noWriter : d.writer = none
  requirements : ∀ r ∈ d.requirements.val, r.binding.per_item = false
  address : ∀ a, d.address = some a → a.binding.per_item = false

abbrev ActiveRequirement := descriptor.Requirement → Prop

def InitialChecks : ChecksAndItems := ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩

def RequirementFor (resolve : NameRead) (active : ActiveRequirement) (m : request.Message)
    (aliases : alias.Aliases) : RequirementStep :=
  fun r => OperationAdds (active r) (DirectCheck resolve m r.binding r.permission aliases)

def TargetOf (resolve : NameRead) (m : request.Message) (d : descriptor.Method)
    (aliases : alias.Aliases) (out : Option request.Address × Bool) : Prop :=
  match d.address, d.requirements.val.head? with
  | some a, some r => ∃ c, DirectCheck resolve m a.binding r.permission aliases c ∧ out = (some c.address, c.hidden.isSome)
  | _, _ => out = (none, false)

def SinglePlan (resolve : NameRead) (active : ActiveRequirement) (d : descriptor.Method) (m : request.Message)
    (aliases : alias.Aliases) (plan : request.Plan) : Prop :=
  ∃ checks reported target allow validate,
    Collected (RequirementFor resolve active m aliases) d.requirements.val InitialChecks
      (checks, alloc.vec.Vec.new _) ∧
    (allow = true ↔ Flag m (Str.ofBytes [97,108,108,111,119,95,109,105,115,115,105,110,103]).bytes.val) ∧
    (validate = true ↔ Flag m (Str.ofBytes [118,97,108,105,100,97,116,101,95,111,110,108,121]).bytes.val) ∧
    Pick (allow = true ∧ Standard d .Update) (Reported d checks.val) (· = checks.val) reported.val ∧
    TargetOf resolve m d aliases target ∧
    plan = ⟨reported, alloc.vec.Vec.new _, Str.ofBytes [], alloc.vec.Vec.new _,
      none, none, target.1, target.2, none, false, allow, validate, false⟩

theorem single_target (resolve : NameRead) (d : descriptor.Method) (m : request.Message) (aliases : alias.Aliases)
    (single : Single d)
    (check : ∀ a, d.address = some a → ∀ r, d.requirements.val.head? = some r →
      Gives Eq (request.collect_permission m a.binding r.permission aliases)
        (DirectCheck resolve m a.binding r.permission aliases)) :
    Gives Eq (request.singular_target m d aliases) (TargetOf resolve m d aliases) := by
  unfold request.singular_target TargetOf
  cases addr : d.address with
  | none => exact ret rfl
  | some a =>
    have per := single.address a addr
    cases reqs : d.requirements.val with
    | nil =>
      have empty := Enforcement.empty d.requirements
      simp only [reqs, decide_true] at empty
      simp only [per, Bool.false_eq_true, ite_false, empty, bind_ok, ite_true]
      exact ret rfl
    | cons r rs =>
      have empty := Enforcement.empty d.requirements
      simp only [reqs, List.cons_ne_nil, decide_false] at empty
      have first : d.requirements.val[(⟨0, by decide⟩ : Std.Usize).val]? = some r := by rw [reqs]; rfl
      simp only [per, Bool.false_eq_true, ite_false, empty, bind_ok, SchemaRules.index_known first]
      exact SchemaRules.bind_fact (check a addr r (by rw [reqs]; rfl)) (fun _ _ => ret rfl)

private theorem no_items (d : descriptor.Method) (m : request.Message) (aliases : alias.Aliases)
    (single : Single d) (items : alloc.vec.Vec request.Item) :
    request.bind_item_addresses m d items aliases = .ok items := by
  unfold request.bind_item_addresses
  cases addr : d.address with
  | none => rfl
  | some a => simp [single.address a addr]

private theorem no_batch_mask (d : descriptor.Method) (m : request.Message) (single : Single d) :
    request.hoisted_mask m d = .ok none := by
  simp [request.hoisted_mask, request.is_hoisted, single.noBatch, lift]

private theorem check_tail (d : descriptor.Method) (allow : Bool) (checks : alloc.vec.Vec request.Check) :
    Gives Eq (if allow then do
      let standard ← descriptor.Method.is_standard d .Update
      if standard then request.report_update d checks else .ok checks
    else .ok checks)
      (fun out => Pick (allow = true ∧ Standard d .Update) (Reported d checks.val) (· = checks.val) out.val) := by
  cases allow
  · refine (ret rfl).same (fun out => ?_)
    simp [Pick]
    exact ⟨Slice.val_inj, congrArg Slice.val⟩
  · obtain ⟨yes, _, test, rfl, only⟩ := standard d .Update
    have cond := (only yes).mpr rfl
    simp only [ite_true, bind_ok, test, true_and]
    refine pick_iff cond ?_ ?_
    · intro _
      obtain ⟨out, _, run, rfl, law⟩ := report_update d checks
      exact ⟨out, out, run, rfl, fun other =>
        ⟨fun h => Slice.val_inj ((law other.val).mp h), fun h => (law other.val).mpr (congrArg Slice.val h)⟩⟩
    · intro _
      exact (ret rfl).same fun o => ⟨Slice.val_inj, congrArg Slice.val⟩

theorem single_plan (d : descriptor.Method) (m : request.Message) (aliases : alias.Aliases)
    (single : Single d) (small : SchemaRules.SmallMethod d) (sound : Readable m)
    (resolve : NameRead) (active : ActiveRequirement)
    (activation : ∀ r ∈ d.requirements.val,
      Gives Eq (request.requirement_active m d r ⟨0, by decide⟩) (fun b => b = true ↔ active r))
    (requirementCheck : ∀ r ∈ d.requirements.val,
      Gives Eq (request.collect_permission m r.binding r.permission aliases)
        (DirectCheck resolve m r.binding r.permission aliases))
    (targetCheck : ∀ a, d.address = some a → ∀ r, d.requirements.val.head? = some r →
      Gives Eq (request.collect_permission m a.binding r.permission aliases)
        (DirectCheck resolve m a.binding r.permission aliases)) :
    Gives Eq (request.bind_message_with_aliases d m aliases) (SinglePlan resolve active d m aliases) := by
  let step := RequirementFor resolve active m aliases
  have few := small.1
  have collect := collect_requirements d m aliases InitialChecks step
    (fun k out => out.1.val.length ≤ k ∧ out.2 = alloc.vec.Vec.new _) ⟨by decide, rfl⟩
    (by
      intro k r atR before inv
      have mem := List.mem_of_getElem? atR
      have word : UScalarTy.Usize.size = 18446744073709551616 := rfl
      have kt := (List.getElem?_eq_some_iff.mp atR).1
      refine ⟨requirement_operation m d r before aliases (single.requirements r mem) (activation r mem)
        (fun _ => requirementCheck r mem) (by have := inv.1; omega), ?_⟩
      rintro out (⟨_, _, _, length, unchanged⟩ | ⟨_, rfl⟩)
      · rw [length, List.length_append, List.length_singleton, unchanged]
        exact ⟨by have := inv.1; omega, inv.2⟩
      · exact ⟨by have := inv.1; omega, inv.2⟩)
  obtain ⟨_, result, run, rfl, exactly⟩ := collect
  obtain ⟨⟨checks, items⟩, source, rfl⟩ := (exactly _).mpr rfl
  have empty_items {rs s out} (source : Collected step rs s out) : out.2 = s.2 := by
    induction source with
    | ready => rfl
    | check next _ ih =>
      rcases next with ⟨_, _, _, _, unchanged⟩ | ⟨_, rfl⟩
      · exact ih.trans unchanged
      · exact ih
  have removed : items = alloc.vec.Vec.new _ := empty_items source
  subst items
  let allowName := (Str.ofBytes [97,108,108,111,119,95,109,105,115,115,105,110,103]).bytes
  let validateName := (Str.ofBytes [118,97,108,105,100,97,116,101,95,111,110,108,121]).bytes
  obtain ⟨allow, _, allowing, rfl, allowRule⟩ := flag m sound.tree allowName
  obtain ⟨validate, _, validating, rfl, validateRule⟩ := flag m sound.tree validateName
  obtain ⟨op, _, reporting, rfl, reportRule⟩ := check_tail d allow checks
  obtain ⟨target, _, targetRun, rfl, targetRule⟩ := single_target resolve d m aliases single targetCheck
  let expected : request.Plan :=
    ⟨op, alloc.vec.Vec.new _, Str.ofBytes [], alloc.vec.Vec.new _, none, none, target.1, target.2, none, false, allow, validate, false⟩
  have done : request.bind_message_with_aliases d m aliases = .ok expected := by
    unfold request.bind_message_with_aliases
    unfold InitialChecks at run
    rw [run, bind_ok]
    dsimp only [CollectedAs] at ⊢
    have eta : (⟨d.rpc, d.input, d.disposition, d.effect, d.requirements, d.address,
        d.batch, d.item_filter, d.server_streaming, d.writer⟩ : descriptor.Method) = d := by cases d; rfl
    simp only [eta] at ⊢
    simp only [request.apply_writer, single.noWriter, bind_ok, lift, no_batch_mask d m single]
    change (request.flag m allowName >>= _) = _
    rw [allowing, bind_ok]
    by_cases canCreate : allow = true
    case' pos =>
      obtain ⟨isUpdate, _, lookup, rfl, _⟩ := standard d .Update
      simp only [canCreate, ite_true, lookup, bind_ok] at reporting ⊢
      cases isUpdate
      case' false =>
        simp only [Bool.false_eq_true, ite_false] at reporting ⊢
        cases reporting
      case' true =>
        simp only [ite_true] at reporting ⊢
        rw [reporting, bind_ok]
    case' neg =>
      simp only [ite_eq_right canCreate] at reporting ⊢
      cases reporting
    all_goals simp only [request.reserve_items, single.noBatch, bind_ok, no_items d m aliases single,
      request.is_empty_batch, request.complete_items, core.option.Option.is_none, Bool.false_eq_true, ite_false, request.batch_parent, request.batch_partial,
      alloc.string.String.new, targetRun]
    all_goals
      change (request.flag m allowName >>= _) = _
      rw [allowing, bind_ok]
      change (request.flag m validateName >>= _) = _
      rw [validating, bind_ok]
      rfl
  refine ⟨expected, expected, done, rfl, fun out => ?_⟩
  constructor
  · rintro ⟨checks', op', target', allow', validate', collected, hAllow, hValidate, reported, addressed, rfl⟩
    have sameChecks := (exactly _).mp ⟨_, collected, rfl⟩
    have sameChecks' : checks' = checks := by
      simpa only [CollectedAs, Prod.mk.injEq, true_and, and_true] using sameChecks
    cases sameChecks'
    cases (allowRule _).mp hAllow
    cases (validateRule _).mp hValidate
    cases (reportRule _).mp reported
    cases (targetRule _).mp addressed
    rfl
  · rintro rfl
    exact ⟨checks, op, target, allow, validate, source, (allowRule _).mpr rfl,
      (validateRule _).mpr rfl, (reportRule _).mpr rfl, (targetRule _).mpr rfl, rfl⟩

#print axioms single_plan

end AuthzProof.Binder
