module
public import AuthzProof.BinderChecks

/-! Requirements contribute checks in declaration order. Per-item checks
    affect the original slots; a request-level check is appended once. -/

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.Binder
open Gives

abbrev ChecksAndItems := alloc.vec.Vec request.Check × alloc.vec.Vec request.Item
abbrev RequirementStep := descriptor.Requirement → ChecksAndItems → ChecksAndItems → Prop

def OperationAdds (active : Prop) (bind : request.Check → Prop)
    (before after : ChecksAndItems) : Prop :=
  Pick active (fun o => ∃ c, bind c ∧ o.1.val = before.1.val ++ [c] ∧ o.2 = before.2)
    (· = before) after

theorem requirement_operation (m : request.Message) (d : descriptor.Method) (r : descriptor.Requirement)
    (before : ChecksAndItems) (aliases : alias.Aliases) (one : r.binding.per_item = false)
    {active : Prop} {check : request.Check → Prop}
    (isActive : Gives Eq (request.requirement_active m d r ⟨0, by decide⟩) (fun b => b = true ↔ active))
    (bind : active → Gives Eq (request.collect_permission m r.binding r.permission aliases) check)
    (room : active → before.1.val.length + 1 < UScalarTy.Usize.size) :
    Gives Eq (request.collect_requirement m d r before.1 before.2 aliases) (OperationAdds active check before) := by
  obtain ⟨enabled, _, run, rfl, agrees⟩ := isActive
  have condition := (agrees enabled).mpr rfl
  unfold request.collect_requirement OperationAdds
  simp only [one, Bool.false_eq_true, ite_false]
  refine known run (pick_iff condition (fun yes => ?_) (fun _ => ret rfl))
  refine SchemaRules.bind_fact (bind yes) (fun c _ => ?_)
  obtain ⟨op, push, shape⟩ := Triple.total (Triple.push_spec before.1 c) (room yes)
  refine known push ((ret rfl).same ?_)
  intro out
  exact ⟨fun h => Prod.ext (Slice.val_inj (h.1.trans shape.symm)) h.2,
    fun eq => eq.symm ▸ ⟨shape, rfl⟩⟩

inductive Collected (step : RequirementStep) : List descriptor.Requirement → ChecksAndItems → ChecksAndItems → Prop
  | ready : Collected step [] state state
  | check : step req state next → Collected step tail next out → Collected step (req :: tail) state out

theorem Collected.unique {step : RequirementStep}
    (one : ∀ r s a b, step r s a → step r s b → a = b)
    {rs a b c} (h : Collected step rs a b) (j : Collected step rs a c) : b = c := by
  induction h with
  | ready => cases j; rfl
  | check hit _ ih =>
    cases j with
    | check first rest => cases one _ _ _ _ hit first; exact ih rest

abbrev RosterResult :=
  Str × Str × descriptor.Disposition × descriptor.MethodEffect × alloc.vec.Vec descriptor.Requirement ×
    Option descriptor.Address × Option descriptor.Batch × Option descriptor.Permission × Bool × Option descriptor.Writer ×
    alloc.vec.Vec request.Check × alloc.vec.Vec request.Item

def CollectedAs (d : descriptor.Method) (state : ChecksAndItems) : RosterResult :=
  (d.rpc, d.input, d.disposition, d.effect, d.requirements, d.address, d.batch, d.item_filter,
    d.server_streaming, d.writer, state.1, state.2)

private theorem walk_requirements (d : descriptor.Method) (m : request.Message) (aliases : alias.Aliases)
    (rule : RequirementStep) (valid : Nat → ChecksAndItems → Prop)
    (step : ∀ k r, d.requirements.val[k]? = some r → ∀ s, valid k s →
      Gives Eq (request.collect_requirement m d r s.1 s.2 aliases) (rule r s) ∧
        ∀ out, rule r s out → valid (k + 1) out)
    (rs : List descriptor.Requirement) (state : ChecksAndItems) (i : Std.Usize)
    (suffix : d.requirements.val.drop i.val = rs) (inside : i.val ≤ d.requirements.val.length) (safeState : valid i.val state) :
    ∃ ticks done, ticks ≤ rs.length + 1 ∧
      Runs (fun (s : alloc.vec.Vec request.Check × alloc.vec.Vec request.Item × Std.Usize) =>
        request.bind_message_with_aliases_loop0.body d m aliases s.1 s.2.1 s.2.2)
        (state.1, state.2, i) ticks (.ok (CollectedAs d done)) ∧
      ∀ out, Collected rule rs state out ↔ out = done := by
  induction rs generalizing state i with
  | nil =>
    have len : d.requirements.len.val = d.requirements.val.length := d.requirements.len_val
    have stop : ¬ i < d.requirements.len := by
      change ¬ i.val < d.requirements.len.val
      rw [len]
      exact Nat.not_lt.mpr (List.drop_eq_nil_iff.mp suffix)
    refine ⟨1, state, Nat.le_refl _, .done ?_, fun out => ⟨?_, ?_⟩⟩
    · simp only [request.bind_message_with_aliases_loop0.body, ite_eq_right stop, CollectedAs]
    · intro h; cases h; rfl
    · rintro rfl; exact .ready
  | cons r rs ih =>
    have lt : i.val < d.requirements.val.length := by
      by_cases h : i.val < d.requirements.val.length
      · exact h
      · rw [List.drop_eq_nil_of_le (Nat.le_of_not_gt h)] at suffix
        cases suffix
    have go : i < d.requirements.len := by change i.val < d.requirements.len.val; simpa using lt
    rw [List.drop_eq_getElem_cons lt, List.cons.injEq] at suffix
    obtain ⟨rfl, tail⟩ := suffix
    let r := d.requirements.val[i.val]
    have atI : d.requirements.val[i.val]? = some r := List.getElem?_eq_getElem lt
    obtain ⟨stage, keep⟩ := step i.val r atI state safeState
    obtain ⟨next, _, made, rfl, exactStep⟩ := stage
    have moved := (exactStep next).mpr rfl
    have safe : i.val + 1 < UScalarTy.Usize.size := Nat.lt_of_le_of_lt lt d.requirements.bound
    let j : Std.Usize := ⟨i.val + 1, safe⟩
    have inc : (i + (⟨1, by decide⟩ : Std.Usize) : Result Std.Usize) = .ok j :=
      UScalar.add_of_lt i _ safe
    obtain ⟨ticks, done, fits, run, result⟩ := ih next j tail lt (keep next moved)
    refine ⟨ticks + 1, done, Nat.succ_le_succ fits, .cont ?_ run, fun out => ⟨?_, ?_⟩⟩
    · simp only [request.bind_message_with_aliases_loop0.body, ite_eq_left go, SchemaRules.index_known atI, made,
        bind_ok, inc]
    · intro h
      cases h with
      | check took rest => cases (exactStep _).mp took; exact (result out).mp rest
    · intro eq
      exact .check moved ((result out).mpr eq)

theorem collect_requirements (d : descriptor.Method) (m : request.Message) (aliases : alias.Aliases)
    (state : ChecksAndItems) (rule : RequirementStep) (valid : Nat → ChecksAndItems → Prop)
    (start : valid 0 state)
    (step : ∀ k r, d.requirements.val[k]? = some r → ∀ s, valid k s →
      Gives Eq (request.collect_requirement m d r s.1 s.2 aliases) (rule r s) ∧
        ∀ out, rule r s out → valid (k + 1) out) :
    Gives Eq (request.bind_message_with_aliases_loop0 d m aliases state.1 state.2 ⟨0, by decide⟩)
      (fun out => ∃ done, Collected rule d.requirements.val state done ∧ out = CollectedAs d done) := by
  obtain ⟨ticks, done, fit, run, meaning⟩ := walk_requirements d m aliases rule valid step d.requirements.val
    state ⟨0, by decide⟩ rfl (Nat.zero_le _) start
  have budget : ticks ≤ LoopBound.steps (state.1, state.2.1, (⟨0, by decide⟩ : Std.Usize)) := by
    simp only [LoopBound.steps]
    exact Nat.le_trans fit d.requirements.bound
  have call : request.bind_message_with_aliases_loop0 d m aliases state.1 state.2 ⟨0, by decide⟩ = .ok (CollectedAs d done) :=
    run.iterate_eq budget
  refine ⟨_, _, call, rfl, fun out => ?_⟩
  constructor
  · rintro ⟨other, collected, rfl⟩
    exact congrArg (CollectedAs d) ((meaning other).mp collected)
  · exact fun eq => ⟨done, (meaning done).mpr rfl, eq⟩

#print axioms requirement_operation
#print axioms collect_requirements

end AuthzProof.Binder
