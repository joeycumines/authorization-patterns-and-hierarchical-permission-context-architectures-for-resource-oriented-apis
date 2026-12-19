module
public import AuthzProof.Server
public import AuthzProof.Scan
public import AuthzProof.Pattern
public import AuthzProof.Policy

/-! Exact laws for the preview helpers adjacent to `Server::authorize`:
    scope-touch comparison, private-rule touching, campaign forbid coverage,
    wildcard universal permission, and method check preview. -/
@[expose] public section
open Aeneas.Bounded authz
open core.slice.iter
namespace AuthzProof.CheckPreview
open AuthzProof
open AuthzProof.Hierarchy
open AuthzProof.Decision

private theorem textNeExact (a b : name.Text) :
    core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText a b =
      .ok (! decide (a = b)) := by
  unfold core.cmp.PartialEq.ne.trait_default
  simp only [textEquality a b, bind_ok]
  cases decide (a = b) <;> rfl

def effectIsForbid : policy.Effect → Bool
  | .Forbid => true
  | .Permit => false

def errorIsFailClosed : policy.ErrorPolicy → Bool
  | .FailClosed => true
  | .SkipErrors => false

private theorem effectEqForbid (e : policy.Effect) :
    policy.Effect.Insts.CoreCmpPartialEqEffect.eq e policy.Effect.Forbid =
      .ok (effectIsForbid e) := by
  cases e <;> rfl

private theorem errorEqFailClosed (e : policy.ErrorPolicy) :
    policy.ErrorPolicy.Insts.CoreCmpPartialEqErrorPolicy.eq e
        policy.ErrorPolicy.FailClosed =
      .ok (errorIsFailClosed e) := by
  cases e <;> rfl

private theorem drop_head_eq {α : Type} {value : List α} {start : Std.Usize}
    {x : α} {rest : List α} (h : start.val < value.length)
    (hd : value.drop start.val = x :: rest) :
    value[start.val] = x ∧ value.drop (start.val + 1) = rest := by
  rw [List.drop_eq_getElem_cons h] at hd
  injection hd with hval htail
  exact ⟨hval, htail⟩

def ScopesTouchP (left : domain.Pattern) (right : name.Name) : Prop :=
  ∀ i (hl : i < left.atoms.val.length) (hr : i < right.segments.val.length),
    ∀ v, left.atoms.val[i]'hl = .Literal v → v = right.segments.val[i]'hr

private theorem scopes_touch_aux (left : domain.Pattern) (right : name.Name) :
    ∀ (rest : List domain.Atom) (i : Std.Usize),
      i.val + rest.length = left.atoms.val.length →
      left.atoms.val.drop i.val = rest →
      ∃ n b, n ≤ rest.length + 1 ∧
        Runs (fun j => server.scopes_touch_loop.body left right j) i n (.ok b) ∧
        (b = true ↔ ∀ j (hl : j < left.atoms.val.length)
            (hr : j < right.segments.val.length), i.val ≤ j →
            ∀ v, left.atoms.val[j]'hl = .Literal v → v = right.segments.val[j]'hr) := by
  intro rest
  induction rest with
  | nil =>
    intro i hfit hdrop
    have hnot : ¬ i < alloc.vec.Vec.len left.atoms := by
      show ¬ i.val < left.atoms.val.length
      simp at hfit
      omega
    refine ⟨1, true, Nat.le_refl _, .done ?_, ?_⟩
    · simp [server.scopes_touch_loop.body, hnot]
    · constructor
      · intro _ j hl hr lower
        simp at hfit
        omega
      · intro _
        rfl
  | cons a rest ih =>
    intro i hfit hdrop
    have hlt : i.val < left.atoms.val.length := by simp at hfit; omega
    have hget : left.atoms.val[i.val] = a := (drop_head_eq hlt hdrop).1
    have htail : left.atoms.val.drop (i.val + 1) = rest := (drop_head_eq hlt hdrop).2
    have hcond : i < alloc.vec.Vec.len left.atoms := hlt
    have hbound : i.val + 1 < UScalarTy.Usize.size := by
      have := left.atoms.bound; omega
    let next : Std.Usize := ⟨i.val + 1, hbound⟩
    have hnext : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok next :=
      UScalar.add_of_lt i _ hbound
    by_cases hright : i.val < right.segments.val.length
    · have hcondR : i < Slice.len right.segments := hright
      have hidxR : Slice.index_usize right.segments i =
          .ok (right.segments.val[i.val]'(hright)) :=
        Slice.index_usize_of_lt right.segments i hright
      cases a with
      | Id label =>
        have hfitNext : next.val + rest.length = left.atoms.val.length := by
          show i.val + 1 + rest.length = left.atoms.val.length
          simp at hfit; omega
        have hdropNext : left.atoms.val.drop next.val = rest := by
          show left.atoms.val.drop (i.val + 1) = rest
          exact htail
        obtain ⟨n, b, bound, run, meaning⟩ := ih next hfitNext hdropNext
        have hidxId : alloc.vec.Vec.index
            (core.slice.index.SliceIndexUsizeSlice domain.Atom) left.atoms i =
            .ok (.Id label) := by
          apply Slice.index_usize_eq_ok_iff.mpr
          exact ⟨hlt, hget⟩
        refine ⟨n + 1, b, Nat.succ_le_succ bound, ?_, ?_⟩
        · apply Runs.cont _ run
          simp [server.scopes_touch_loop.body, hcond, hcondR, nameSegments right,
            hidxId, hnext]
        · constructor
          · intro hb j hl hr lower v hv
            by_cases same : j = i.val
            · subst j
              rw [hget] at hv
              cases hv
            · exact meaning.mp hb j hl hr (by show i.val + 1 ≤ j; omega) v hv
          · intro all
            apply meaning.mpr
            intro j hl hr lower v hv
            by_cases same : j = i.val
            · subst j
              rw [hget] at hv
              cases hv
            · have lower' : i.val + 1 ≤ j := lower
              exact all j hl hr (by omega) v hv
      | Literal u =>
        have hfitNext : next.val + rest.length = left.atoms.val.length := by
          show i.val + 1 + rest.length = left.atoms.val.length
          simp at hfit; omega
        have hdropNext : left.atoms.val.drop next.val = rest := by
          show left.atoms.val.drop (i.val + 1) = rest
          exact htail
        obtain ⟨n, b, bound, run, meaning⟩ := ih next hfitNext hdropNext
        have hidxLit : alloc.vec.Vec.index
            (core.slice.index.SliceIndexUsizeSlice domain.Atom) left.atoms i =
            .ok (.Literal u) := by
          apply Slice.index_usize_eq_ok_iff.mpr
          exact ⟨hlt, hget⟩
        by_cases heq : u = right.segments.val[i.val]'(hright)
        · have hne : core.cmp.PartialEq.ne.trait_default
              name.Text.Insts.CoreCmpPartialEqText u (right.segments.val[i.val]'(hright)) =
              .ok false := by
            rw [textNeExact]
            simp [heq]
          refine ⟨n + 1, b, Nat.succ_le_succ bound, ?_, ?_⟩
          · apply Runs.cont _ run
            simp [server.scopes_touch_loop.body, hcond, hcondR, nameSegments right,
              hidxLit, hidxR, hne, hnext]
          · constructor
            · intro hb j hl hr lower v hv
              by_cases same : j = i.val
              · subst j
                rw [hget] at hv
                injection hv with hv'
                subst hv'
                exact heq
              · exact meaning.mp hb j hl hr (by show i.val + 1 ≤ j; omega) v hv
            · intro all
              apply meaning.mpr
              intro j hl hr lower v hv
              by_cases same : j = i.val
              · subst j
                rw [hget] at hv
                injection hv with hv'
                subst hv'
                exact heq
              · have lower' : i.val + 1 ≤ j := lower
                exact all j hl hr (by omega) v hv
        · have hne : core.cmp.PartialEq.ne.trait_default
              name.Text.Insts.CoreCmpPartialEqText u (right.segments.val[i.val]'(hright)) =
              .ok true := by
            rw [textNeExact]
            have hdec : (! decide (u = right.segments.val[i.val]'(hright))) = true := by
              simp [decide_eq_false heq]
            simpa using hdec
          refine ⟨1, false, Nat.succ_le_succ (Nat.zero_le _), .done ?_, ?_⟩
          · simp [server.scopes_touch_loop.body, hcond, hcondR, nameSegments right,
              hidxLit, hidxR, hne]
          · constructor
            · intro h; cases h
            · intro all
              exact False.elim (heq (all i.val hlt hright (Nat.le_refl _) u hget))
    · have hcondR : ¬ i < Slice.len right.segments := hright
      refine ⟨1, true, Nat.succ_le_succ (Nat.zero_le _), .done ?_, ?_⟩
      · simp [server.scopes_touch_loop.body, hcond, hcondR, nameSegments right]
      · constructor
        · intro _ j hl hr lower
          have hrge : right.segments.val.length ≤ i.val := Nat.le_of_not_gt hright
          omega
        · intro _; rfl

theorem scopes_touch_exact (left : domain.Pattern) (right : name.Name) :
    ∃ b, server.scopes_touch left right = .ok b ∧
      (b = true ↔ ScopesTouchP left right) := by
  obtain ⟨n, b, bound, run, meaning⟩ :=
    scopes_touch_aux left right left.atoms.val (⟨0, by decide⟩ : Std.Usize)
      (by simp) (by simp)
  have steps : n ≤ LoopBound.steps (⟨0, by decide⟩ : Std.Usize) := by
    show n ≤ UScalarTy.Usize.size - 0
    have := left.atoms.bound
    have hbound : n ≤ left.atoms.val.length + 1 := bound
    omega
  have exec : server.scopes_touch_loop left right (⟨0, by decide⟩ : Std.Usize) = .ok b := by
    unfold server.scopes_touch_loop loop
    exact run.iterate_eq steps
  refine ⟨b, ?_, ?_⟩
  · simpa [server.scopes_touch] using exec
  · simpa [ScopesTouchP] using meaning

theorem rule_is_hidden_exact (rule : policy.Rule) (key : name.Text) :
    policy.Rule.is_hidden rule key = .ok (decide (key ∈ rule.hidden.val)) := by
  have hloop : ∀ (xs : List name.Text),
      policy.Rule.is_hidden_loop ⟨xs⟩ key = .ok (decide (key ∈ xs)) := by
    intro xs
    obtain ⟨b, run, spec⟩ := Scan.any
      (fun iter => policy.Rule.is_hidden_loop.body key iter)
      (fun c => c = key)
      (by simp [policy.Rule.is_hidden_loop.body, IteratorSliceIter.next_nil])
      (by
        intro x rest
        by_cases h : x = key
        · left
          refine ⟨h, ?_⟩
          simp [policy.Rule.is_hidden_loop.body, IteratorSliceIter.next_cons,
            h, textEquality key key]
        · right
          refine ⟨h, ?_⟩
          simp [policy.Rule.is_hidden_loop.body, IteratorSliceIter.next_cons,
            textEquality x key, h])
      xs
    have heq : b = decide (key ∈ xs) := by
      apply Bool.eq_iff_iff.mpr
      constructor
      · intro hb
        obtain ⟨c, hc, hck⟩ := spec.mp hb
        subst hck
        exact decide_eq_true hc
      · intro hd
        exact spec.mpr ⟨key, of_decide_eq_true hd, rfl⟩
    rw [← heq]
    simpa [policy.Rule.is_hidden_loop] using run
  unfold policy.Rule.is_hidden
  simp [alloc.vec.Vec.deref_eq, core.slice.iter.iter_eq_ok, hloop]

def CampaignCoversP (rules : Slice policy.Rule) (key : name.Text)
    (pattern : domain.Pattern) (errors : policy.ErrorPolicy) : Prop :=
  ∃ rule ∈ rules.val, key ∈ rule.keys.val ∧ rule.effect = .Forbid ∧
    key ∉ rule.hidden.val ∧
    rule.predicate = none ∧
    (rule.may_error = false ∨ errors = .FailClosed) ∧
    CoveredBy pattern rule.scope

def campaignCond (key : name.Text) (errors : policy.ErrorPolicy)
    (rule : policy.Rule) (cb : Bool) : Bool :=
  decide (key ∈ rule.keys.val) && effectIsForbid rule.effect &&
    !decide (key ∈ rule.hidden.val) &&
    core.option.Option.is_none rule.predicate &&
    (!rule.may_error || errorIsFailClosed errors) && cb

private theorem effectIsForbid_true (e : policy.Effect) :
    effectIsForbid e = true ↔ e = .Forbid := by
  cases e <;> simp [effectIsForbid]

private theorem errorIsFailClosed_true (e : policy.ErrorPolicy) :
    errorIsFailClosed e = true ↔ e = .FailClosed := by
  cases e <;> simp [errorIsFailClosed]

private theorem campaignCond_eq_true (key : name.Text) (errors : policy.ErrorPolicy)
    (rule : policy.Rule) (cb : Bool) :
    campaignCond key errors rule cb = true ↔
      key ∈ rule.keys.val ∧ rule.effect = .Forbid ∧ key ∉ rule.hidden.val ∧
        rule.predicate = none ∧
        (rule.may_error = false ∨ errors = .FailClosed) ∧ cb = true := by
  simp [campaignCond, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    core.option.Option.is_none_eq_true_iff, effectIsForbid_true,
    errorIsFailClosed_true]
  grind

private theorem campaign_body_eq (key : name.Text) (pattern : domain.Pattern)
    (errors : policy.ErrorPolicy) (x : policy.Rule) (xs : List policy.Rule)
    (cb : Bool)
    (hcov : domain.Pattern.covered_by pattern x.scope = .ok cb) :
    server.campaign_forbid_covers_loop.body key pattern errors ⟨x :: xs⟩ =
      .ok (if campaignCond key errors x cb then .done true else .cont ⟨xs⟩) := by
  rcases x with ⟨scope, keys, effect, predicate, may_error, finalRule, hidden, source⟩
  have hsel := ruleLaws.selects ⟨scope, keys, effect, predicate, may_error, finalRule, hidden, source⟩ key
  have hhid := rule_is_hidden_exact ⟨scope, keys, effect, predicate, may_error, finalRule, hidden, source⟩ key
  simp only [server.campaign_forbid_covers_loop.body, IteratorSliceIter.next_cons, bind_ok,
    hsel, effectEqForbid, hhid, errorEqFailClosed, hcov]
  cases hk : decide (key ∈ keys.val) <;> cases effect <;> cases hh : decide (key ∈ hidden.val) <;>
    cases predicate <;> cases may_error <;> cases errors <;> cases cb <;>
    simp [campaignCond, effectIsForbid, errorIsFailClosed, hk, hh]

theorem campaign_forbid_covers_exact (rules : Slice policy.Rule)
    (key : name.Text) (pattern : domain.Pattern) (errors : policy.ErrorPolicy) :
    ∃ b, server.campaign_forbid_covers rules key pattern errors = .ok b ∧
      (b = true ↔ CampaignCoversP rules key pattern errors) := by
  let P := fun rule : policy.Rule =>
    key ∈ rule.keys.val ∧ rule.effect = .Forbid ∧ key ∉ rule.hidden.val ∧
      rule.predicate = none ∧
      (rule.may_error = false ∨ errors = .FailClosed) ∧
      CoveredBy pattern rule.scope
  have hLoop : ∃ b, server.campaign_forbid_covers_loop ⟨rules.val⟩ key pattern errors = .ok b ∧
      (b = true ↔ ∃ rule ∈ rules.val, P rule) := by
    obtain ⟨b, run, spec⟩ := Scan.any
      (fun iter => server.campaign_forbid_covers_loop.body key pattern errors iter)
      P
      (by simp [server.campaign_forbid_covers_loop.body, IteratorSliceIter.next_nil])
      (by
        intro x xs
        obtain ⟨cb, hcb, hcbi⟩ := pattern_covered_by pattern x.scope
        have hform := campaign_body_eq key pattern errors x xs cb hcb
        by_cases hc : campaignCond key errors x cb = true
        · have parts := (campaignCond_eq_true key errors x cb).mp hc
          rcases parts with ⟨hmem, heff, hhid, hnone, hok, hcbT⟩
          left
          refine ⟨⟨hmem, heff, hhid, hnone, hok, hcbi.mp hcbT⟩, by simpa [hc] using hform⟩
        · have hcF : campaignCond key errors x cb = false := by
            cases h : campaignCond key errors x cb with
            | false => rfl
            | true => exact False.elim (hc h)
          right
          refine ⟨?_, by simpa [hcF] using hform⟩
          rintro ⟨hmem, heff, hhid, hnone, hok, hcov⟩
          have hcbT : cb = true := hcbi.mpr hcov
          have : campaignCond key errors x cb = true :=
            (campaignCond_eq_true key errors x cb).mpr ⟨hmem, heff, hhid, hnone, hok, hcbT⟩
          exact hc this
      )
      rules.val
    refine ⟨b, ?_, ?_⟩
    · simpa [server.campaign_forbid_covers_loop] using run
    · simpa [P] using spec
  obtain ⟨b, hloopEq, hloopSpec⟩ := hLoop
  refine ⟨b, ?_, ?_⟩
  · simp [server.campaign_forbid_covers, hloopEq]
  · simpa [CampaignCoversP, P] using hloopSpec

def ForbidRule (key : name.Text) (pattern : domain.Pattern) (rule : policy.Rule) : Prop :=
  key ∈ rule.keys.val ∧ Reaches pattern rule.scope ∧ rule.effect = .Forbid

def PermitRule (key : name.Text) (pattern : domain.Pattern) (rule : policy.Rule) : Prop :=
  key ∈ rule.keys.val ∧ Reaches pattern rule.scope ∧ rule.effect = .Permit ∧
    key ∉ rule.hidden.val ∧ rule.may_error = false ∧ rule.predicate = none ∧
    CoveredBy pattern rule.scope

private theorem not_eq_true_iff (b : Bool) : (!b) = true ↔ b = false := by
  cases b <;> simp

private theorem notEffectForbid_true (e : policy.Effect) :
    (!effectIsForbid e) = true ↔ e = .Permit := by
  cases e <;> simp [effectIsForbid]

private theorem and7_true_iff (a b c d e f g : Bool) :
    (a && b && c && d && e && f && g) = true ↔
      a = true ∧ b = true ∧ c = true ∧ d = true ∧ e = true ∧
        f = true ∧ g = true := by
  simp [Bool.and_eq_true, and_assoc]

private theorem universal_body_eq (key : name.Text) (pattern : domain.Pattern)
    (x : policy.Rule) (xs : List policy.Rule)
    (sel reach cov permitted : Bool)
    (hsel : policy.Rule.selects x key = .ok sel)
    (hreach : domain.Pattern.reaches pattern x.scope = .ok reach)
    (hcov : domain.Pattern.covered_by pattern x.scope = .ok cov) :
    server.universal_loop.body key pattern ⟨x :: xs⟩ permitted =
      .ok (if sel && reach && effectIsForbid x.effect then .done false
           else .cont (⟨xs⟩,
             permitted || (sel && reach && !effectIsForbid x.effect &&
               !decide (key ∈ x.hidden.val) && !x.may_error &&
               core.option.Option.is_none x.predicate && cov))) := by
  have hhid := rule_is_hidden_exact x key
  rcases x with ⟨scope, keys, effect, predicate, mayError, finalRule, hidden, source⟩
  simp only [server.universal_loop.body, IteratorSliceIter.next_cons, hsel, hreach, hcov,
    effectEqForbid, hhid, bind_ok]
  cases sel <;> cases reach <;> cases effect <;> cases decide (key ∈ hidden.val) <;>
    cases mayError <;> cases predicate <;> cases cov <;> cases permitted <;>
    simp [effectIsForbid]

private theorem universal_loop_aux (key : name.Text) (pattern : domain.Pattern) :
    ∀ (rest : List policy.Rule) (permitted : Bool),
      ∃ n b, n ≤ rest.length + 1 ∧
        Runs (fun state => server.universal_loop.body key pattern state.1 state.2)
          (⟨rest⟩, permitted) n (.ok b) ∧
        (b = true ↔
          (∀ rule ∈ rest, ¬ ForbidRule key pattern rule) ∧
          (permitted = true ∨ ∃ rule ∈ rest, PermitRule key pattern rule)) := by
  intro rest
  induction rest with
  | nil =>
    intro permitted
    refine ⟨1, permitted, Nat.le_refl _, .done ?_, ?_⟩
    · simp [server.universal_loop.body, IteratorSliceIter.next_nil]
    · cases permitted <;> simp
  | cons x xs ih =>
    intro permitted
    obtain ⟨br, hbr, hbriff⟩ := pattern_reaches pattern x.scope
    obtain ⟨cb, hcb, hcbi⟩ := pattern_covered_by pattern x.scope
    let sel := decide (key ∈ x.keys.val)
    obtain ⟨hsel, hseliff⟩ : policy.Rule.selects x key = .ok sel ∧
        (sel = true ↔ key ∈ x.keys.val) := by
      refine ⟨ruleLaws.selects x key, ?_⟩
      simp [sel]
    have hform := universal_body_eq key pattern x xs sel br cb permitted hsel hbr hcb
    have hFcond : (sel && br && effectIsForbid x.effect) = true ↔
        ForbidRule key pattern x := by
      rw [Bool.and_eq_true, Bool.and_eq_true, hseliff, hbriff, effectIsForbid_true]
      unfold ForbidRule
      grind
    have hMcond : (sel && br && !effectIsForbid x.effect && !decide (key ∈ x.hidden.val) &&
        !x.may_error && core.option.Option.is_none x.predicate && cb) = true ↔
        PermitRule key pattern x := by
      rw [and7_true_iff, hseliff, hbriff, notEffectForbid_true, not_eq_true_iff,
        decide_eq_false_iff_not, not_eq_true_iff,
        core.option.Option.is_none_eq_true_iff, hcbi]
      unfold PermitRule
      grind
    by_cases hF : (sel && br && effectIsForbid x.effect) = true
    · refine ⟨1, false, by omega, .done (by simpa [hF] using hform), ?_⟩
      constructor
      · intro h; cases h
      · rintro ⟨hno, _⟩
        exact False.elim (hno x (by simp) (hFcond.mp hF))
    · have hFf : (sel && br && effectIsForbid x.effect) = false := by
        cases h : (sel && br && effectIsForbid x.effect) with
        | false => rfl
        | true => exact False.elim (hF h)
      let m := sel && br && !effectIsForbid x.effect && !decide (key ∈ x.hidden.val) &&
        !x.may_error && core.option.Option.is_none x.predicate && cb
      let nextPermitted := permitted || m
      obtain ⟨n, b, bound, run, spec⟩ := ih nextPermitted
      refine ⟨n + 1, b, Nat.succ_le_succ bound, ?_, ?_⟩
      · apply Runs.cont _ run
        simpa [hFf, m, nextPermitted] using hform
      · rw [spec]
        constructor
        · rintro ⟨hno, hperm⟩
          refine ⟨?_, ?_⟩
          · intro rule hmem
            simp only [List.mem_cons] at hmem
            rcases hmem with rfl | htail
            · intro hfx
              exact hF (hFcond.mpr hfx)
            · exact hno rule htail
          · rcases hperm with hnp | ⟨rule, htail, hpr⟩
            · rw [show nextPermitted = (permitted || m) from rfl, Bool.or_eq_true] at hnp
              rcases hnp with hp | hm
              · exact Or.inl hp
              · exact Or.inr ⟨x, by simp, hMcond.mp hm⟩
            · exact Or.inr ⟨rule, by simp [htail], hpr⟩
        · rintro ⟨hno, hperm⟩
          refine ⟨fun rule htail => hno rule (by simp [htail]), ?_⟩
          rcases hperm with hp | ⟨rule, hmem, hpr⟩
          · exact Or.inl (by simp [nextPermitted, hp])
          · simp only [List.mem_cons] at hmem
            rcases hmem with rfl | htail
            · exact Or.inl (by simp [nextPermitted, m, hMcond.mpr hpr])
            · exact Or.inr ⟨rule, htail, hpr⟩

theorem universal_exact (rules : Slice policy.Rule) (key : name.Text)
    (pattern : domain.Pattern) :
    ∃ b, server.universal rules key pattern = .ok b ∧
      (b = true ↔ (∀ rule ∈ rules.val, ¬ ForbidRule key pattern rule) ∧
        ∃ rule ∈ rules.val, PermitRule key pattern rule) := by
  obtain ⟨n, b, bound, run, spec⟩ := universal_loop_aux key pattern rules.val false
  refine ⟨b, ?_, ?_⟩
  · have hloop : server.universal_loop ⟨rules.val⟩ key pattern false = .ok b := by
      unfold server.universal_loop
      exact run.iterate_eq bound
    simpa [server.universal, core.slice.iter.iter_eq_ok] using hloop
  · simpa using spec

def TargetIsResource (target : descriptor.Target) : Prop :=
  match target with
  | .Resource _ => True
  | _ => False

def targetIsResourceBool : descriptor.Target → Bool
  | .Resource _ => true
  | _ => false

def addressIsWildcardBool : request.Address → Bool
  | .Wildcard _ => true
  | _ => false

def SearchFilterP (method : descriptor.Method) (check : request.Check) : Prop :=
  method.item_filter.isSome ∧ ¬ TargetIsResource check.target ∧
    match check.address with
    | .Wildcard _ => True
    | _ => False

def searchFilterExpected (method : descriptor.Method) (check : request.Check) : Bool :=
  match method.item_filter with
  | none => false
  | some _ => !targetIsResourceBool check.target && addressIsWildcardBool check.address

theorem search_filter_check_exact (method : descriptor.Method) (check : request.Check) :
    ∃ b, server.search_filter_check method check = .ok b ∧
      (b = true ↔ SearchFilterP method check) := by
  refine ⟨searchFilterExpected method check, ?_, ?_⟩
  · rcases check with ⟨permission, target, supplied, reported, indirect, address⟩
    cases hf : method.item_filter with
    | none =>
      cases target <;> cases address <;>
        simp [server.search_filter_check, searchFilterExpected, core.option.Option.is_none,
          hf]
    | some filter =>
      cases target <;> cases address <;>
        simp [server.search_filter_check, searchFilterExpected, core.option.Option.is_none,
          descriptor.Target.is_resource, targetIsResourceBool, addressIsWildcardBool, hf]
  · rcases check with ⟨permission, target, supplied, reported, indirect, address⟩
    cases hf : method.item_filter with
    | none =>
      cases target <;> cases address <;>
        simp [searchFilterExpected, SearchFilterP, TargetIsResource, hf]
    | some filter =>
      cases target <;> cases address <;>
        simp [searchFilterExpected, SearchFilterP, TargetIsResource,
          targetIsResourceBool, addressIsWildcardBool, hf]

def UniversalConj (rules : Slice policy.Rule) (key : name.Text)
    (pattern : domain.Pattern) : Prop :=
  (∀ rule ∈ rules.val, ¬ ForbidRule key pattern rule) ∧
    ∃ rule ∈ rules.val, PermitRule key pattern rule

def TargetPreviewSemantics (rules : Slice policy.Rule) (key : name.Text)
    (target : name.Name) (errors : policy.ErrorPolicy) (p : policy.Preview) : Prop :=
  (p = .Refuse ∧ Refused rules.val key target errors) ∨
  (p = .Allowed ∧ Established rules.val key target) ∨
  (p = .Pending ∧ ¬ Refused rules.val key target errors ∧
    ¬ Established rules.val key target)

def MethodPreviewSemantics (method : descriptor.Method) (rules : Slice policy.Rule)
    (errors : policy.ErrorPolicy) (check : request.Check) (p : policy.Preview) : Prop :=
  match check.address with
  | .Unbound => p = .Refuse
  | .Concrete target => TargetPreviewSemantics rules check.permission.key target errors p
  | .Missing _ => p = .Refuse
  | .Wildcard pattern =>
    (SearchFilterP method check ∧
      CampaignCoversP rules check.permission.key pattern errors ∧ p = .Refuse) ∨
    (SearchFilterP method check ∧
      ¬ CampaignCoversP rules check.permission.key pattern errors ∧ p = .Pending) ∨
    (¬ SearchFilterP method check ∧
      TargetIsResource check.target ∧ p = .Pending) ∨
    (¬ SearchFilterP method check ∧
      ¬ TargetIsResource check.target ∧
      UniversalConj rules check.permission.key pattern ∧ p = .Allowed) ∨
    (¬ SearchFilterP method check ∧
      ¬ TargetIsResource check.target ∧
      ¬ UniversalConj rules check.permission.key pattern ∧ p = .Refuse)

theorem method_check_preview_exact (method : descriptor.Method) (check : request.Check)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy) :
    ∃ p, server.method_check_preview method check rules errors = .ok p ∧
      MethodPreviewSemantics method rules errors check p := by
  cases haddr : check.address with
  | Unbound =>
    refine ⟨.Refuse, ?_, ?_⟩
    · simp [server.method_check_preview, haddr]
    · simp [MethodPreviewSemantics, haddr]
  | Missing value =>
    refine ⟨.Refuse, ?_, ?_⟩
    · simp [server.method_check_preview, haddr]
    · simp [MethodPreviewSemantics, haddr]
  | Concrete name1 =>
    obtain ⟨v, hv, hvr, hva, hvp⟩ :=
      preview_of_laws ruleLaws rules check.permission.key name1 errors
    refine ⟨v, ?_, ?_⟩
    · simp [server.method_check_preview, haddr, hv]
    · unfold MethodPreviewSemantics
      rw [haddr]
      cases v with
      | Refuse => exact Or.inl ⟨rfl, hvr.mp rfl⟩
      | Allowed => exact Or.inr (Or.inl ⟨rfl, hva.mp rfl⟩)
      | Pending => exact Or.inr (Or.inr ⟨rfl, hvp.mp rfl⟩)
  | Wildcard pattern =>
    obtain ⟨bs, hsT, hsI⟩ := search_filter_check_exact method check
    obtain ⟨bc, hcT, hcI⟩ :=
      campaign_forbid_covers_exact rules check.permission.key pattern errors
    obtain ⟨bu, huT, huI⟩ := universal_exact rules check.permission.key pattern
    by_cases hsearch : SearchFilterP method check
    · have hsT' : bs = true := hsI.mpr hsearch
      by_cases hcamp : CampaignCoversP rules check.permission.key pattern errors
      · have hcT' : bc = true := hcI.mpr hcamp
        refine ⟨.Refuse, ?_, ?_⟩
        · simp [server.method_check_preview, haddr, hsT, hsT', hcT, hcT']
        · unfold MethodPreviewSemantics
          rw [haddr]
          exact Or.inl ⟨hsearch, hcamp, rfl⟩
      · have hcF : bc = false := by
          cases bc with
          | false => rfl
          | true => exact False.elim (hcamp (hcI.mp rfl))
        refine ⟨.Pending, ?_, ?_⟩
        · simp [server.method_check_preview, haddr, hsT, hsT', hcT, hcF]
        · unfold MethodPreviewSemantics
          rw [haddr]
          exact Or.inr (Or.inl ⟨hsearch, hcamp, rfl⟩)
    · have hsF : bs = false := by
        cases bs with
        | false => rfl
        | true => exact False.elim (hsearch (hsI.mp rfl))
      cases htarget : check.target with
      | Resource value =>
        refine ⟨.Pending, ?_, ?_⟩
        · simp [server.method_check_preview, haddr, hsT, hsF, htarget, descriptor.Target.is_resource]
        · unfold MethodPreviewSemantics
          rw [haddr]
          exact Or.inr (Or.inr (Or.inl
            ⟨hsearch, by simp [TargetIsResource, htarget], rfl⟩))
      | Root =>
        cases bu with
        | true =>
          refine ⟨.Allowed, ?_, ?_⟩
          · simp [server.method_check_preview, haddr, hsT, hsF, htarget, huT, descriptor.Target.is_resource]
          · unfold MethodPreviewSemantics
            rw [haddr]
            exact Or.inr (Or.inr (Or.inr (Or.inl
              ⟨hsearch, by simp [TargetIsResource, htarget], huI.mp rfl, rfl⟩)))
        | false =>
          refine ⟨.Refuse, ?_, ?_⟩
          · simp [server.method_check_preview, haddr, hsT, hsF, htarget, huT, descriptor.Target.is_resource]
          · unfold MethodPreviewSemantics
            rw [haddr]
            exact Or.inr (Or.inr (Or.inr (Or.inr
              ⟨hsearch, by simp [TargetIsResource, htarget],
                fun h => by have := huI.mpr h; simp_all, rfl⟩)))
      | Parent value =>
        cases bu with
        | true =>
          refine ⟨.Allowed, ?_, ?_⟩
          · simp [server.method_check_preview, haddr, hsT, hsF, htarget, huT, descriptor.Target.is_resource]
          · unfold MethodPreviewSemantics
            rw [haddr]
            exact Or.inr (Or.inr (Or.inr (Or.inl
              ⟨hsearch, by simp [TargetIsResource, htarget], huI.mp rfl, rfl⟩)))
        | false =>
          refine ⟨.Refuse, ?_, ?_⟩
          · simp [server.method_check_preview, haddr, hsT, hsF, htarget, huT, descriptor.Target.is_resource]
          · unfold MethodPreviewSemantics
            rw [haddr]
            exact Or.inr (Or.inr (Or.inr (Or.inr
              ⟨hsearch, by simp [TargetIsResource, htarget],
                fun h => by have := huI.mpr h; simp_all, rfl⟩)))
      | ParentOf value =>
        cases bu with
        | true =>
          refine ⟨.Allowed, ?_, ?_⟩
          · simp [server.method_check_preview, haddr, hsT, hsF, htarget, huT, descriptor.Target.is_resource]
          · unfold MethodPreviewSemantics
            rw [haddr]
            exact Or.inr (Or.inr (Or.inr (Or.inl
              ⟨hsearch, by simp [TargetIsResource, htarget], huI.mp rfl, rfl⟩)))
        | false =>
          refine ⟨.Refuse, ?_, ?_⟩
          · simp [server.method_check_preview, haddr, hsT, hsF, htarget, huT, descriptor.Target.is_resource]
          · unfold MethodPreviewSemantics
            rw [haddr]
            exact Or.inr (Or.inr (Or.inr (Or.inr
              ⟨hsearch, by simp [TargetIsResource, htarget],
                fun h => by have := huI.mpr h; simp_all, rfl⟩)))

end AuthzProof.CheckPreview
