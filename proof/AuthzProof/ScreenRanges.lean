module
public import AuthzProof.FlowState

/-! §4.3. Static range proofs depend on segment geometry and declared
privacy boundaries. A zero match does not authorize a requirement. -/
@[expose] public section
open Aeneas.Bounded authz core.slice.iter
set_option linter.unusedSimpArgs false
namespace AuthzProof.Enforcement
open Grants Hierarchy

/-- A visible, unconditional forbid that settles the range even when
other rules or the row itself are unknown. -/
def CoveringForbid (rules : List policy.Rule) (key : Str) (range : domain.Pattern)
    (errors : policy.ErrorPolicy) : Prop :=
  ∃ r ∈ rules, key ∈ r.keys.val ∧ r.effect = .Forbid ∧ key ∉ r.hidden.val ∧
    r.predicate = none ∧ (r.may_error = false ∨ errors = .FailClosed) ∧ CoveredBy range r.scope

private theorem effect_forbid (e : policy.Effect) :
    policy.Effect.Insts.CoreCmpPartialEqEffect.eq e .Forbid =
      .ok (match e with | .Permit => false | .Forbid => true) := by
  cases e <;> rfl

private theorem effect_permit (e : policy.Effect) :
    policy.Effect.Insts.CoreCmpPartialEqEffect.eq e .Permit =
      .ok (match e with | .Permit => true | .Forbid => false) := by
  cases e <;> rfl

private theorem fail_closed (e : policy.ErrorPolicy) :
    policy.ErrorPolicy.Insts.CoreCmpPartialEqErrorPolicy.eq e .FailClosed =
      .ok (match e with | .FailClosed => true | .SkipErrors => false) := by
  cases e <;> rfl

theorem covering_forbid (rules : Slice policy.Rule) (key : Str) (range : domain.Pattern)
    (errors : policy.ErrorPolicy) :
    Tests (server.campaign_forbid_covers rules key range errors)
      (CoveringForbid rules.val key range errors) := by
  unfold CoveringForbid server.campaign_forbid_covers server.campaign_forbid_covers_loop
  rw [into_iter_eq_ok, bind_ok]
  refine Scan.any (server.campaign_forbid_covers_loop.body key range errors)
    (fun r => key ∈ r.keys.val ∧ r.effect = .Forbid ∧ key ∉ r.hidden.val ∧ r.predicate = none ∧
      (r.may_error = false ∨ errors = .FailClosed) ∧ CoveredBy range r.scope) rfl ?_ rules.val
  intro r rs
  obtain ⟨b, run, covers⟩ := pattern_covered_by range r.scope
  cases b <;> cases fallible : r.may_error <;> cases errors <;> cases pred : r.predicate <;>
    by_cases selected : key ∈ r.keys.val <;> cases eff : r.effect <;>
    by_cases hidden : key ∈ r.hidden.val <;>
    simp [server.campaign_forbid_covers_loop.body, Decision.ruleLaws.selects, effect_forbid,
      containsString, fail_closed, alloc.string.String.deref, alloc.string.String.as_str,
      selected, eff, hidden, pred, core.option.Option.is_none, run, ← covers, fallible]

def RangeForbid (key : Str) (range : domain.Pattern) (r : policy.Rule) : Prop :=
  key ∈ r.keys.val ∧ r.effect = .Forbid ∧ Reaches range r.scope

def RangePermit (key : Str) (range : domain.Pattern) (r : policy.Rule) : Prop :=
  key ∈ r.keys.val ∧ r.effect = .Permit ∧ key ∉ r.hidden.val ∧
    r.may_error = false ∧ r.predicate = none ∧ CoveredBy range r.scope

/-- A positive proof for every name in a range needs a covering permit
and excludes any intersecting forbid. -/
def Universal (rules : List policy.Rule) (key : Str) (range : domain.Pattern) : Prop :=
  (∃ r ∈ rules, RangePermit key range r) ∧ ∀ r ∈ rules, ¬ RangeForbid key range r

private abbrev universalBody (k : Str) (p : domain.Pattern)
    (st : Iter policy.Rule × Bool) :=
  server.universal_loop.body k p st.1 st.2

private theorem universal_turn (k : Str) (p : domain.Pattern)
    (r : policy.Rule) (rs : List policy.Rule) (seen : Bool) :
    (RangeForbid k p r ∧ universalBody k p (⟨r::rs⟩, seen) = .ok (.done false)) ∨
    (¬ RangeForbid k p r ∧ ∃ next,
      universalBody k p (⟨r::rs⟩, seen) = .ok (.cont (⟨rs⟩, next)) ∧
      (next = true ↔ seen = true ∨ RangePermit k p r)) := by
  obtain ⟨reaches, reachable, reach⟩ := pattern_reaches p r.scope
  obtain ⟨covered, covering, cover⟩ := pattern_covered_by p r.scope
  have within : covered = true → reaches = true := fun h => reach.mpr (cover.mp h).1
  cases reaches <;> cases covered <;> try { have := within rfl; contradiction }
  all_goals
    cases effect : r.effect <;> by_cases selected : k ∈ r.keys.val <;>
      by_cases hidden : k ∈ r.hidden.val <;> cases fallible : r.may_error <;>
      cases pred : r.predicate <;>
      simp [universalBody, server.universal_loop.body, Decision.ruleLaws.selects, effect_forbid,
        alloc.string.String.deref, alloc.string.String.as_str, containsString, core.option.Option.is_none,
        RangeForbid, RangePermit, ← reach, ← cover, reachable, covering, selected, effect, hidden, fallible, pred]

theorem universal (rules : Slice policy.Rule) (k : Str) (p : domain.Pattern) :
    Tests (server.universal rules k p) (Universal rules.val k p) := by
  suffices aux : ∀ rs found, Tests (loop (universalBody k p) (⟨rs⟩, found))
      ((found = true ∨ ∃ r ∈ rs, RangePermit k p r) ∧ ∀ r ∈ rs, ¬ RangeForbid k p r) by
    simpa [server.universal, server.universal_loop, Universal, universalBody, into_iter_eq_ok]
      using aux rules.val false
  intro rs
  induction rs with
  | nil => exact fun found => ⟨found, rfl, by simp⟩
  | cons r rs ih =>
    intro found
    change Tests (iterate (universalBody k p) (rs.length + 1 + 1) (⟨r::rs⟩, found)) _
    rcases universal_turn k p r rs found with ⟨bad, stop⟩ | ⟨safe, next, step, spec⟩
    · exact ⟨false, SchemaRules.iterate_done stop, by simp [bad]⟩
    rw [SchemaRules.iterate_step step]
    exact (ih next).same (by simp [safe, spec, or_assoc])

def RangeDenied (rules : List policy.Rule) (bs : Slice policy.document.Boundary) (key : Str)
    (range : domain.Pattern) (errors : policy.ErrorPolicy) : Prop :=
  CoveringForbid rules key range errors ∨
    (¬ PrivateBelow bs key range ∧
      ∀ r ∈ rules, ¬ (r.effect = .Permit ∧ key ∈ r.keys.val ∧ Reaches range r.scope))

theorem range_denied (rules : Slice policy.Rule) (bs : Slice policy.document.Boundary) (key : Str)
    (range : domain.Pattern) (errors : policy.ErrorPolicy) :
    Tests (server.denied_range rules bs key range errors) (RangeDenied rules.val bs key range errors) := by
  have scan := Scan.all (server.denied_range_loop.body key range)
    (fun r => ¬ (r.effect = .Permit ∧ key ∈ r.keys.val ∧ Reaches range r.scope)) rfl
    (by
      intro r rs
      obtain ⟨b, test, reach⟩ := pattern_reaches range r.scope
      cases e : r.effect <;> by_cases selected : key ∈ r.keys.val <;> cases b <;>
        simp [server.denied_range_loop.body, effect_permit, e, Decision.ruleLaws.selects,
          alloc.string.String.deref, alloc.string.String.as_str, selected, test, ← reach]) rules.val
  obtain ⟨deny, covered, only⟩ := covering_forbid rules key range errors
  obtain ⟨priv, inspect, iff⟩ := private_below bs key range
  cases deny <;> cases priv <;>
    simp [server.denied_range, covered, inspect, RangeDenied, ← only, ← iff, into_iter_eq_ok]
  · simpa [server.denied_range_loop, Tests] using scan
  · exact ⟨false, rfl, by simp⟩
  · exact ⟨true, rfl, by simp⟩
  · exact ⟨true, rfl, by simp⟩

def RangeHeld (rules : List policy.Rule) (bs : Slice policy.document.Boundary) (key : Str)
    (range : domain.Pattern) : Prop :=
  Universal rules key range ∧ ¬ PrivateBelow bs key range

/-- A range test needs at least one candidate; an empty list supplies
neither authorization nor a disclosure proof. -/
def Across (ps : List domain.Pattern) (P : domain.Pattern → Prop) : Prop :=
  ps ≠ [] ∧ ∀ p ∈ ps, P p

theorem screen_all (body : Iter α → Result (ControlFlow (Iter α) Bool)) (P : α → Prop)
    (finish : Bool) (last : body ⟨[]⟩ = .ok (.done finish))
    (turn : ∀ x xs, (P x ∧ body ⟨x::xs⟩ = .ok (.cont ⟨xs⟩)) ∨
      (¬ P x ∧ body ⟨x::xs⟩ = .ok (.done false))) (xs : List α) :
    Tests (loop body ⟨xs⟩) (finish = true ∧ ∀ x ∈ xs, P x) := by
  induction xs with
  | nil => exact ⟨finish, SchemaRules.iterate_done last, by simp⟩
  | cons x xs ih =>
    change Tests (iterate body (xs.length + 1 + 1) ⟨x::xs⟩) _
    rcases turn x xs with ⟨yes, step⟩ | ⟨no, stop⟩
    · rw [SchemaRules.iterate_step step]
      exact ih.same (by simp [yes])
    exact ⟨false, SchemaRules.iterate_done stop, by simp [no]⟩

theorem slice_empty (ps : Slice α) :
    core.slice.Slice.is_empty ps = .ok (decide (ps.val = [])) := by
  cases h : ps.val <;> simp [core.slice.Slice.is_empty, h]

theorem denied_everywhere (rules : Slice policy.Rule) (bs : Slice policy.document.Boundary)
    (key : Str) (ps : Slice domain.Pattern) (errors : policy.ErrorPolicy) :
    Tests (server.denied_everywhere rules bs key ps errors)
      (Across ps.val (fun p => RangeDenied rules.val bs key p errors)) := by
  have scan := screen_all (server.denied_everywhere_loop.body rules bs key ps errors)
    (fun p => RangeDenied rules.val bs key p errors)
    (!decide (ps.val = [])) (by simp [server.denied_everywhere_loop.body, slice_empty])
    (by
      intro p xs
      obtain ⟨b, run, spec⟩ := range_denied rules bs key p errors
      cases b <;> simp [server.denied_everywhere_loop.body, run, ← spec]) ps.val
  simpa [server.denied_everywhere, server.denied_everywhere_loop, into_iter_eq_ok]
    using scan.same (Q := Across ps.val (fun p => RangeDenied rules.val bs key p errors)) (by simp [Across])

theorem holds_everywhere (rules : Slice policy.Rule) (bs : Slice policy.document.Boundary)
    (key : Str) (ps : Slice domain.Pattern) :
    Tests (server.holds_everywhere rules bs key ps)
      (Across ps.val (RangeHeld rules.val bs key)) := by
  have scan := screen_all (server.holds_everywhere_loop.body rules bs key ps)
    (RangeHeld rules.val bs key)
    (!decide (ps.val = [])) (by simp [server.holds_everywhere_loop.body, slice_empty])
    (by
      intro p xs
      obtain ⟨b, test, spec⟩ := universal rules key p
      obtain ⟨a, run, priv⟩ := private_below bs key p
      cases b <;> cases a <;>
        simp [server.holds_everywhere_loop.body, test, run, RangeHeld, ← spec, ← priv]) ps.val
  simpa [server.holds_everywhere, server.holds_everywhere_loop, into_iter_eq_ok]
    using scan.same (Q := Across ps.val (RangeHeld rules.val bs key)) (by simp [Across])

end AuthzProof.Enforcement
