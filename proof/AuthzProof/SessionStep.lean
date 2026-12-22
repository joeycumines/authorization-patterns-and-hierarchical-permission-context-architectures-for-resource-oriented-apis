module
public import AuthzProof.GrantAlerts

/-! §3.6. A grant received with the request is not a policy edit.
    Errors before expansion preserve previous diagnostics. Errors after
    privacy marking also preserve the notices for the current grant. -/
@[expose] public section
open Aeneas.Bounded authz policy.document
namespace AuthzProof.Grants
open Gives Expansion

abbrev GrantCursor := core.slice.iter.Iter policy.Grant × Acc

abbrev sessionBody (c : descriptor.Catalog) (p : Policy) (who : Str) (cred : policy.Ceiling)
    (direct : Bool) (t : GrantCursor) :=
  policy.expand.effective_grants_loop.body c p who cred direct t.1 t.2.1 t.2.2

def Supplied (g : policy.Grant) := Canonical g.scope ∧ Ceiling.Strings g.ceiling

theorem marks_count {p c who g direct keys hidden} (h : Marks p c who g direct keys hidden) :
    hidden.val.length ≤ keys.val.length := by
  rw [h];exact List.length_filter_le ..

theorem established {p c who direct g rules rule notes out}
    (h : SessionGate c p who direct g rules rule notes (.Ok out)) :
    out.1 = notes ∧ out.2.val = rules.val ++ [rule] := by
  rcases h with ⟨_,bad⟩ | ⟨_,⟨_,bad⟩ | ⟨_,⟨_,bad⟩ | ⟨_,h⟩⟩⟩
  · cases bad
  · cases bad
  · cases bad
  obtain ⟨_,_,_,eq,same⟩ := checkpoint_ok h
  cases same;exact ⟨rfl,eq⟩

def KeyCells (v : Rules) := (v.val.map fun r => r.keys.val.length).sum

theorem grows {p c who cred direct state g out}
    (h : SessionStep p c who cred direct state g (.Ok out)) :
    out.2.val.length = state.2.val.length + 1 ∧
      out.1.val.length + KeyCells state.2 ≤ state.1.val.length + KeyCells out.2 := by
  obtain ⟨_,_,h⟩ := checkpoint_ok h
  obtain ⟨r,_,hidden,marks,notes,report,gate⟩ := checkpoint_ok h
  obtain ⟨eq,add⟩ := established gate
  have n := report_bound report
  have less := marks_count marks
  change notes.val.length ≤ state.1.val.length + hidden.val.length at n
  simp only [eq,add,List.length_append,List.length_singleton,KeyCells,List.map_append,
    List.map_singleton,List.sum_append,List.sum_singleton]
  exact ⟨trivial,by omega⟩

set_option hygiene false in
macro "privacy_finish" : tactic => `(tactic| (
  refine checking (grant_privacy p rule.keys g false _ (iff_of_false Bool.false_ne_true id))
    (fun _ _ => ?_) (fun _ => ⟨_,rfl,.err .failure⟩)
  exact recorded slots fun _ => rfl))

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
theorem session_step {p} (valid : ScopeNames p) {c} (fit : Authoring.ServiceBound c)
    (who : Str) (cred : policy.Ceiling) (direct : Bool) (state : Acc) (g : policy.Grant)
    (rest : List policy.Grant) (supplied : Supplied g)
    (slots : state.2.val.length + 1 < UScalarTy.Usize.size)
    (space : state.1.val.length + c.keys.val.length < UScalarTy.Usize.size) :
    Gives (Turned Observed rest) (sessionBody c p who cred direct (⟨g::rest⟩,state))
      (SessionStep p c who cred direct state g) := by
  unfold sessionBody policy.expand.effective_grants_loop.body SessionStep
  refine known rfl (checking (check_grant fit p g supplied.2 false false)
    (fun _ _ => ?_) (fun _ => ⟨_,rfl,.err .failure⟩))
  refine checking (expand_gives p c g cred _) (fun rule expanded => ?_) (fun _ => ⟨_,rfl,.err .failure⟩)
  refine SchemaRules.bind_fact (hidden_keys valid c who g supplied.1 true rule.keys) (fun marks h => ?_)
  have limit := Nat.le_trans (marks_count h) (Storage.key_count expanded.2.1)
  refine SchemaRules.bind_fact (report_private p {rule with hidden := marks} state.1
    (by change state.1.val.length + marks.val.length < _;omega)) (fun notes _ => ?_)
  obtain ⟨visible,vis,meaning⟩ := nameable valid c who supplied.1
  obtain ⟨permit,perm,legal⟩ := permit_test g
  obtain ⟨forbid,deny,banned⟩ := forbid_test g
  unfold SessionGate
  cases direct with
  | false =>
    cases privateFlag : g.private <;> cases permit <;> cases visible <;>
      simp [perm,vis,← legal,← meaning,pick_true trivial,pick_false (not_false : ¬ False)] <;>
      first | exact ret (Turned.err Observed.failure) | privacy_finish
  | true =>
    by_cases marked : g.private = true
    · rw [pick_true ⟨rfl,.inl marked⟩]
      simp only [ite_true,ite_eq_left marked];exact ret (Turned.err Observed.failure)
    by_cases hidden : marks.val = []
    case neg =>
      rw [pick_true ⟨rfl,.inr hidden⟩]
      simp only [ite_true,ite_eq_right marked,SchemaRules.empty_known,hidden,decide_false,
        bind_ok,Bool.false_eq_true,ite_false]
      exact ret (Turned.err Observed.failure)
    rw [pick_false (by simp [marked,hidden])]
    simp only [ite_true,ite_eq_right marked,SchemaRules.empty_known,hidden,decide_true,bind_ok,deny,
      pick_false (by simp [marked] : ¬ (g.private = true ∧ g.effect = .Permit ∧ ¬ Nameable p c who g.scope))]
    cases forbid <;> cases pred : g.predicate <;> cases fallible : g.may_error <;>
      simp [NotAdditive,← banned,core.option.Option.is_some,pred,fallible,
        pick_true trivial,pick_false (not_false : ¬ False)] <;>
      first | exact ret (Turned.err Observed.failure) | privacy_finish

#print axioms session_step
#print axioms grows
end AuthzProof.Grants
