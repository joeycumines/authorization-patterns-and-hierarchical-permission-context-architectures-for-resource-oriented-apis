module
public import AuthzProof.AnswerRows

/-! A singular method is answered as the contract says (§4.3). -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
open core.slice.iter (Iter)
set_option linter.deprecated.syntax false
namespace AuthzProof.Answer
open Triple RequestTree Alternation
open Scan (First)
open CheckPreview Selectors Hierarchy Decision
attribute [local spec 1] RequestTree.any
attribute [local spec high] kind_eq_spec complete_spec pattern_clone_spec

/-! ## Rules that apply -/

theorem When.yes {p : Prop} {a b : α → Prop} {r} (h : p) (x : a r) : When p a b r := .inl ⟨h, x⟩
theorem When.no {p : Prop} {a b : α → Prop} {r} (h : ¬ p) (x : b r) : When p a b r := .inr ⟨h, x⟩
theorem Unless.stop {says : σ → α} {refusal rest st} (h : refusal st) : Unless says refusal rest (says st) := .inl ⟨st, h, rfl⟩
theorem Unless.go {says : σ → α} {refusal rest r} (h : ∀ st, ¬ refusal st) (x : rest r) : Unless says refusal rest r := .inr ⟨h, x⟩

/-- Take the rule whose condition the hypotheses decide. -/
macro "ruled" : tactic => `(tactic| repeat first
  | (refine When.yes ?_ ?_; focus (simp_all; done))
  | (refine When.no ?_ ?_; focus (simp_all; done))
  | exact Unless.stop ‹_›
  | refine Unless.go ‹_› ?_
  | exact ⟨_, ‹_›, rfl⟩
  | exact ⟨_, ⟨_, ‹_›, ‹_›⟩, rfl⟩
  | assumption)

theorem text_ne_spec (a b : name.Text) : ⦃⌜True⌝⦄ core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText a b
    ⦃⇓? r => ⌜r = decide (a ≠ b)⌝⦄ := partial_iff.mpr fun _ _ e => by
  rw [Primitives.trait_ne_exact] at e
  simp only [show name.Text.Insts.CoreCmpPartialEqText.eq a b = _ from textEquality a b] at e
  cases e; by_cases h : a = b <;> simp [h]

theorem revision_spec (s : Str) : ⦃⌜True⌝⦄ name.Text.Insts.CoreConvertFromShared0Str.from s ⦃⇓? t => ⌜t = s.bytes⌝⦄ :=
  lawful ⟨_, textFrom s, rfl⟩

theorem one_spec (e) : ⦃⌜True⌝⦄ server.Outcome.one e ⦃⇓? o => ⌜o.effects.val = [e] ∧ o.failed_requests.val = []⌝⦄ :=
  lawful ⟨_, ServerHelpers.outcome_one_exact e, rfl, rfl⟩
attribute [local spec high] one_spec text_ne_spec revision_spec

theorem head_index {xs : List α} {x} (h : xs[0]? = some x) : xs.head? = some x := by rwa [List.head?_eq_getElem?]

/-- Proceeding depends on the obligations' list alone. -/
theorem does {v : alloc.vec.Vec server.Obligation} {os : List server.Obligation} {e r} (h : Case.Does v.val e r) (same : v.val = os) :
    Case.Does os e r := same ▸ h

section
variable (k : Case)

/-- Every requirement's patterns alternate, as interpretation guarantees. -/
def Case.Regular : Prop := ∀ m ∈ k.srv.catalog.methods.val, ∀ r ∈ m.requirements.val, Alternation.Regular r.binding.patterns.val

theorem boundaries_spec : ⦃⌜True⌝⦄ server.Server.boundaries k.srv ⦃⇓? B => ⌜B.val = k.boundaries⌝⦄ := by
  unfold server.Server.boundaries
  returned <;> simp_all [Case.boundaries]
  rfl

theorem zero_spec (regular : k.Regular) (plan : request.Plan) : ⦃⌜True⌝⦄
    server.Server.zero_match k.srv k.method plan k.rules.deref k.domain ⦃⇓? r => ⌜k.ZeroMatch plan r⌝⦄ := by
  have bounds := boundaries_spec k
  have deny := denial_spec k
  have kind := kind_spec k
  have miss := fun B => (partial_iff (P := True) (r := server.miss_denial k.srv.catalog k.method plan.operation.deref k.rules.deref B k.srv.errors k.domain)
    (Q := fun o => B.val = k.boundaries → Tells (k.FirstDenial (fun c => ¬ k.Discloses c) plan.operation.val) o)).mpr
      fun _ _ e h => of_ok (miss_spec k h k.srv.catalog rfl plan.operation.deref regular) trivial e
  unfold server.Server.zero_match
  returned [bounds, deny, kind, miss, not_found_spec]
  all_goals
    have says := ‹_ → Tells _ _› ‹_›
    simp only [Tells] at says
  case vc1.success.success.h_1.isTrue.success.success =>
    exact .go says <| .yes ‹_› ⟨_, ⟨_, head_index ‹_›, ‹_›⟩, rfl⟩
  case vc2.success.success.h_1.isFalse.isTrue.success.success.isTrue.success =>
    exact .go says <| .no ‹_› <| .yes (by simp_all) ‹_›
  case vc5.success.success.h_2 => exact .stop says
  all_goals exact .go says <| .no ‹_› <| .no (by simp_all) ⟨_, ‹_›, rfl⟩

theorem settled_spec (plan : request.Plan) (revision) : ⦃⌜True⌝⦄
    server.Server.authorize_settled k.srv k.method plan k.rules k.caller revision k.domain
    ⦃⇓? r => ⌜k.Settled plan revision r⌝⦄ := by
  have deny := denial_spec k
  have kind := kind_spec k
  have filt := filter_spec k
  have range := first_range_spec plan.operation.deref
  unfold server.Server.authorize_settled
  returned [deny, kind, filt, range, invalid_spec]
  all_goals clear deny kind filt range
  all_goals have obliged : _ = k.filter := ‹_ = (alloc.vec.Vec.new server.Obligation).val ++ k.filter›
  case vc1.success.isTrue.success => exact .yes ‹_› (does ‹_› obliged)
  all_goals refine .no ‹_› ?_
  case vc13.success.isFalse.success.h_2.success =>
    obtain ⟨c, h, e⟩ := ‹∃ c, First Ranged _ c ∧ _›
    exact .yes ⟨c, h.mem, _, e⟩ ⟨c, _, h, e, does ‹_› obliged⟩
  all_goals refine .no (by rintro ⟨c, m, h⟩; exact ‹∀ c ∈ plan.operation.deref.val, ¬ Ranged c› c m h) ?_
  case vc2.success.isFalse.success.h_1.isTrue.success => exact .yes ‹_› (does ‹_› obliged)
  all_goals refine .no ‹_› ⟨_, head_index ‹_›, ?_⟩
  all_goals first
    | simp only [‹plan.target = _›, ‹request.Check.address _ = _›, Option.getD]
    | (simp only [‹plan.target = _›, Option.getD]; simp only [‹(_ : request.Address) = _›])
  all_goals first
    | exact ⟨_, ‹_›, rfl⟩
    | exact .yes (by simp_all) (does ‹_› obliged)
    | (refine .no (by simp_all) ⟨_, _, rfl, obliged, rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp_all; done)

theorem wildcard_spec (c : request.Check) (chosen : Std.Usize) (p) : ⦃⌜True⌝⦄
    server.Server.authorize_pending_wildcard k.srv k.method c chosen p k.domain
    ⦃⇓? r => ⌜(When (SearchFilterP k.method c ∧ chosen.val = 0)
         (Case.Does (.FilterParents c.permission.key p :: k.filter) (.ListRange p)) <|
       When (TargetIsResource c.target ∧ k.Serves k.srv.handlers.wildcard_gets)
         (Case.Does [.Resolve c.permission.key p] .NoChange) <|
       Refuse (k.CheckDenial c)) r⌝⦄ := by
  have deny := denial_spec k
  have filt := filter_spec k
  have serves := serves_spec k
  unfold server.Server.authorize_pending_wildcard
  returned [deny, filt, serves, search_spec, is_resource_spec]
  all_goals clear deny filt serves
  all_goals try have later : chosen.val ≠ 0 := fun h => ‹¬ chosen = _› (UScalar.val_inj h)
  all_goals try have first' : chosen.val = 0 := congrArg UScalar.val ‹chosen = _›
  all_goals try clear ‹chosen = _›
  all_goals try clear ‹¬ chosen = _›
  all_goals ruled
  all_goals refine ⟨_, _, rfl, ?_, rfl, ‹_ ∧ _›⟩
  all_goals simp_all
end
end AuthzProof.Answer
