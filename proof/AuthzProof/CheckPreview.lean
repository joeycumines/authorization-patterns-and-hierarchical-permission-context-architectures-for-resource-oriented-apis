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

def PrivateTouchesP (rules : Slice policy.Rule) (check : request.Check) : Prop :=
  match check.address with
  | .Wildcard pattern =>
    ∃ rule ∈ rules.val, rule.private = true ∧
      check.permission.key ∈ rule.keys.val ∧ ScopesTouchP pattern rule.scope
  | _ => False

private theorem private_body_eq (p : descriptor.Permission) (pattern : domain.Pattern)
    (x : policy.Rule) (xs : List policy.Rule) (bp bs bt : Bool)
    (hp : x.private = bp)
    (hs : policy.Rule.selects x p.key = .ok bs)
    (ht : server.scopes_touch pattern x.scope = .ok bt) :
    server.private_touches_loop.body p pattern ⟨x :: xs⟩ =
      .ok (if bp && bs && bt then .done true else .cont ⟨xs⟩) := by
  cases bp <;> cases bs <;> cases bt <;>
    simp [server.private_touches_loop.body, IteratorSliceIter.next_cons, hp, hs, ht]

theorem private_touches_exact (rules : Slice policy.Rule) (check : request.Check) :
    ∃ b, server.private_touches rules check = .ok b ∧
      (b = true ↔ PrivateTouchesP rules check) := by
  rcases check with ⟨permission, target, supplied, address⟩
  cases address with
  | Unbound =>
    refine ⟨false, ?_, ?_⟩
    · simp [server.private_touches]
    · simp [PrivateTouchesP]
  | Concrete value =>
    refine ⟨false, ?_, ?_⟩
    · simp [server.private_touches]
    · simp [PrivateTouchesP]
  | Wildcard pattern =>
    let P := fun rule : policy.Rule =>
      rule.private = true ∧ permission.key ∈ rule.keys.val ∧
        ScopesTouchP pattern rule.scope
    have hloop : ∃ b, server.private_touches_loop ⟨rules.val⟩ permission pattern = .ok b ∧
        (b = true ↔ ∃ rule ∈ rules.val, P rule) := by
      obtain ⟨b, run, spec⟩ := Scan.any
        (fun iter => server.private_touches_loop.body permission pattern iter)
        P
        (by simp [server.private_touches_loop.body, IteratorSliceIter.next_nil])
        (by
          intro x xs
          obtain ⟨bt, ht, htiff⟩ := scopes_touch_exact pattern x.scope
          have hs := ruleLaws.selects x permission.key
          have hform := private_body_eq permission pattern x xs x.private
            (decide (permission.key ∈ x.keys.val)) bt rfl hs ht
          by_cases hp : x.private = true
          · by_cases hm : permission.key ∈ x.keys.val
            · by_cases htouch : ScopesTouchP pattern x.scope
              · have htT : bt = true := htiff.mpr htouch
                left
                refine ⟨⟨hp, hm, htouch⟩, ?_⟩
                simp [hform, hp, decide_eq_true hm, htT]
              · have htF : bt = false := by
                  cases bt with
                  | false => rfl
                  | true => exact False.elim (htouch (htiff.mp rfl))
                right
                refine ⟨?_, ?_⟩
                · rintro ⟨_, _, h⟩; exact htouch h
                · simp [hform, hp, decide_eq_true hm, htF]
            · have hsF : decide (permission.key ∈ x.keys.val) = false :=
                decide_eq_false hm
              right
              refine ⟨?_, ?_⟩
              · rintro ⟨_, h, _⟩; exact hm h
              · simp [hform, hp, hsF]
          · have hpF : x.private = false := by
              cases h : x.private with
              | false => rfl
              | true => exact False.elim (hp h)
            right
            refine ⟨?_, ?_⟩
            · rintro ⟨h, _, _⟩; exact hp h
            · simp [hform, hpF]
        )
        rules.val
      refine ⟨b, ?_, ?_⟩
      · simpa [server.private_touches_loop] using run
      · simpa [P] using spec
    obtain ⟨b, hloopEq, hloopSpec⟩ := hloop
    refine ⟨b, ?_, ?_⟩
    · simp [server.private_touches, hloopEq]
    · simpa [PrivateTouchesP, P] using hloopSpec

def CampaignCoversP (rules : Slice policy.Rule) (key : name.Text)
    (pattern : domain.Pattern) (errors : policy.ErrorPolicy) : Prop :=
  ∃ rule ∈ rules.val, key ∈ rule.keys.val ∧ rule.effect = .Forbid ∧
    rule.predicate = none ∧
    (rule.may_error = false ∨ errors = .FailClosed) ∧
    CoveredBy pattern rule.scope

def campaignCond (key : name.Text) (errors : policy.ErrorPolicy)
    (rule : policy.Rule) (cb : Bool) : Bool :=
  decide (key ∈ rule.keys.val) && effectIsForbid rule.effect &&
    core.option.Option.is_none rule.predicate &&
    (!rule.may_error || errorIsFailClosed errors) && cb

private theorem effectIsForbid_true (e : policy.Effect) :
    effectIsForbid e = true ↔ e = .Forbid := by
  cases e <;> simp [effectIsForbid]

private theorem effectIsForbid_false (e : policy.Effect) :
    effectIsForbid e = false ↔ e = .Permit := by
  cases e <;> simp [effectIsForbid]

private theorem errorIsFailClosed_true (e : policy.ErrorPolicy) :
    errorIsFailClosed e = true ↔ e = .FailClosed := by
  cases e <;> simp [errorIsFailClosed]

private theorem campaignCond_eq_true (key : name.Text) (errors : policy.ErrorPolicy)
    (rule : policy.Rule) (cb : Bool) :
    campaignCond key errors rule cb = true ↔
      key ∈ rule.keys.val ∧ rule.effect = .Forbid ∧ rule.predicate = none ∧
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
  rcases x with ⟨scope, keys, effect, predicate, may_error, finalRule, privateField, source⟩
  simp only [server.campaign_forbid_covers_loop.body, IteratorSliceIter.next_cons, bind_ok,
    ruleLaws.selects, effectEqForbid, errorEqFailClosed, hcov]
  by_cases hm : key ∈ keys.val
  · have hdec : decide (key ∈ keys.val) = true := decide_eq_true hm
    cases effect <;> cases predicate <;> cases may_error <;> cases errors <;> cases cb <;>
      simp [campaignCond, effectIsForbid, errorIsFailClosed, hdec]
  · have hdec : decide (key ∈ keys.val) = false := decide_eq_false hm
    cases effect <;> cases predicate <;> cases may_error <;> cases errors <;> cases cb <;>
      simp [campaignCond, effectIsForbid, errorIsFailClosed, hdec]

theorem campaign_forbid_covers_exact (rules : Slice policy.Rule)
    (key : name.Text) (pattern : domain.Pattern) (errors : policy.ErrorPolicy) :
    ∃ b, server.campaign_forbid_covers rules key pattern errors = .ok b ∧
      (b = true ↔ CampaignCoversP rules key pattern errors) := by
  let P := fun rule : policy.Rule =>
    key ∈ rule.keys.val ∧ rule.effect = .Forbid ∧ rule.predicate = none ∧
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
          rcases parts with ⟨hmem, heff, hnone, hok, hcbT⟩
          left
          refine ⟨⟨hmem, heff, hnone, hok, hcbi.mp hcbT⟩, by simpa [hc] using hform⟩
        · have hcF : campaignCond key errors x cb = false := by
            cases h : campaignCond key errors x cb with
            | false => rfl
            | true => exact False.elim (hc h)
          right
          refine ⟨?_, by simpa [hcF] using hform⟩
          rintro ⟨hmem, heff, hnone, hok, hcov⟩
          have hcbT : cb = true := hcbi.mpr hcov
          have : campaignCond key errors x cb = true :=
            (campaignCond_eq_true key errors x cb).mpr ⟨hmem, heff, hnone, hok, hcbT⟩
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
    rule.private = false ∧ rule.may_error = false ∧ rule.predicate = none ∧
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
               !x.private && !x.may_error &&
               core.option.Option.is_none x.predicate && cov))) := by
  rcases x with ⟨scope, keys, effect, predicate, mayError, finalRule, privateField, source⟩
  cases sel <;> cases reach <;> cases effect <;> cases privateField <;> cases mayError <;>
    cases predicate <;> cases cov <;> cases permitted <;>
    simp [server.universal_loop.body, IteratorSliceIter.next_cons, hsel, hreach, hcov,
      effectEqForbid, effectIsForbid]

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
    have hMcond : (sel && br && !effectIsForbid x.effect && !x.private &&
        !x.may_error && core.option.Option.is_none x.predicate && cb) = true ↔
        PermitRule key pattern x := by
      rw [and7_true_iff, hseliff, hbriff, notEffectForbid_true, not_eq_true_iff,
        not_eq_true_iff, core.option.Option.is_none_eq_true_iff, hcbi]
      unfold PermitRule
      grind
    by_cases hF : ForbidRule key pattern x
    · have hFtrue : (sel && br && effectIsForbid x.effect) = true := hFcond.mpr hF
      refine ⟨1, false, Nat.succ_le_succ (Nat.zero_le _), .done ?_, ?_⟩
      · rw [hform]
        simp [hFtrue]
      · constructor
        · intro h
          cases h
        · intro P
          exact False.elim (P.1 x List.mem_cons_self hF)
    · have hFfalseNe : (sel && br && effectIsForbid x.effect) ≠ true :=
        fun h => hF (hFcond.mp h)
      have hFfalse : (sel && br && effectIsForbid x.effect) = false := by
        cases h : (sel && br && effectIsForbid x.effect) with
        | false => rfl
        | true => exact False.elim (hFfalseNe h)
      by_cases hM : PermitRule key pattern x
      · have hMtrue : (sel && br && !effectIsForbid x.effect && !x.private &&
            !x.may_error && core.option.Option.is_none x.predicate && cb) = true :=
          hMcond.mpr hM
        obtain ⟨n, b, bound, run, meaning⟩ := ih true
        refine ⟨n + 1, b, Nat.succ_le_succ bound, ?_, ?_⟩
        · have hbody : server.universal_loop.body key pattern ⟨x :: xs⟩ permitted =
              .ok (.cont (⟨xs⟩, true)) := by
            rw [hform, hFfalse]
            simp [hMtrue]
          exact .cont hbody run
        · constructor
          · intro hb
            obtain ⟨allTail, _⟩ := meaning.mp hb
            refine ⟨?_, Or.inr ⟨x, List.mem_cons_self, hM⟩⟩
            intro r hr hFr
            cases List.mem_cons.mp hr with
            | inl hrx => rw [hrx] at hFr; exact hF hFr
            | inr hrTail => exact allTail r hrTail hFr
          · intro P
            have allTail : ∀ r ∈ xs, ¬ ForbidRule key pattern r := by
              intro r hr hFr
              exact P.1 r (List.mem_cons_of_mem _ hr) hFr
            exact meaning.mpr ⟨allTail, Or.inl rfl⟩
      · have hMfalseNe : (sel && br && !effectIsForbid x.effect && !x.private &&
            !x.may_error && core.option.Option.is_none x.predicate && cb) ≠ true :=
          fun h => hM (hMcond.mp h)
        have hMfalse : (sel && br && !effectIsForbid x.effect && !x.private &&
            !x.may_error && core.option.Option.is_none x.predicate && cb) = false := by
          cases h : (sel && br && !effectIsForbid x.effect && !x.private &&
              !x.may_error && core.option.Option.is_none x.predicate && cb) with
          | false => rfl
          | true => exact False.elim (hMfalseNe h)
        obtain ⟨n, b, bound, run, meaning⟩ := ih permitted
        refine ⟨n + 1, b, Nat.succ_le_succ bound, ?_, ?_⟩
        · have hbody : server.universal_loop.body key pattern ⟨x :: xs⟩ permitted =
              .ok (.cont (⟨xs⟩, permitted)) := by
            rw [hform, hFfalse]
            simp [hMfalse]
          exact .cont hbody run
        · constructor
          · intro hb
            obtain ⟨allTail, tailPerm⟩ := meaning.mp hb
            refine ⟨?_, ?_⟩
            · intro r hr hFr
              cases List.mem_cons.mp hr with
              | inl hrx => rw [hrx] at hFr; exact hF hFr
              | inr hrTail => exact allTail r hrTail hFr
            · rcases tailPerm with hp | ⟨r, hr, hPr⟩
              · exact Or.inl hp
              · exact Or.inr ⟨r, List.mem_cons_of_mem _ hr, hPr⟩
          · intro P
            apply meaning.mpr
            refine ⟨?_, ?_⟩
            · intro r hr hFr
              exact P.1 r (List.mem_cons_of_mem _ hr) hFr
            · rcases P.2 with hp | ⟨r, hr, hPr⟩
              · exact Or.inl hp
              · cases List.mem_cons.mp hr with
                | inl hrx => rw [hrx] at hPr; exact False.elim (hM hPr)
                | inr hrTail => exact Or.inr ⟨r, hrTail, hPr⟩

theorem universal_exact (rules : Slice policy.Rule) (key : name.Text)
    (pattern : domain.Pattern) :
    ∃ b, server.universal rules key pattern = .ok b ∧
      (b = true ↔ (∀ rule ∈ rules.val, ¬ ForbidRule key pattern rule) ∧
        ∃ rule ∈ rules.val, PermitRule key pattern rule) := by
  obtain ⟨n, b, bound, run, meaning⟩ := universal_loop_aux key pattern rules.val false
  have loopEq : server.universal_loop ⟨rules.val⟩ key pattern false = .ok b := by
    unfold server.universal_loop loop
    exact run.iterate_eq bound
  refine ⟨b, ?_, ?_⟩
  · simp only [server.universal, core.slice.iter.into_iter_eq_ok, bind_ok, loopEq]
  · simpa using meaning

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

def searchFilterExpected (method : descriptor.Method) (check : request.Check) : Bool :=
  match method.item_filter with
  | none => false
  | some _ => !(targetIsResourceBool check.target) &&
      addressIsWildcardBool check.address

def SearchFilterP (method : descriptor.Method) (check : request.Check) : Prop :=
  method.item_filter ≠ none ∧ ¬ TargetIsResource check.target ∧
    ∃ pattern, check.address = .Wildcard pattern

theorem search_filter_check_exact (method : descriptor.Method) (check : request.Check) :
    ∃ b, server.search_filter_check method check = .ok b ∧
      (b = true ↔ SearchFilterP method check) := by
  refine ⟨searchFilterExpected method check, ?_, ?_⟩
  · rcases check with ⟨permission, target, supplied, address⟩
    cases hf : method.item_filter with
    | none =>
      cases target <;> cases address <;>
        simp [server.search_filter_check, searchFilterExpected, core.option.Option.is_none,
          hf]
    | some filter =>
      cases target <;> cases address <;>
        simp [server.search_filter_check, searchFilterExpected, core.option.Option.is_none,
          targetIsResourceBool, addressIsWildcardBool, hf]
  · rcases check with ⟨permission, target, supplied, address⟩
    cases hf : method.item_filter with
    | none =>
      cases target <;> cases address <;>
        simp [searchFilterExpected, SearchFilterP, TargetIsResource, hf]
    | some filter =>
      cases target <;> cases address <;>
        simp [searchFilterExpected, SearchFilterP, TargetIsResource,
          targetIsResourceBool, addressIsWildcardBool, hf]

def rootName : name.Name := ⟨alloc.vec.Vec.new name.Text⟩

def previewAllowedBool : policy.Preview → Bool
  | .Allowed => true
  | _ => false

def requirementSite (parent : name.Name) (req : descriptor.Requirement) : name.Name :=
  match req.binding.target with
  | .Root => rootName
  | .Resource _ => parent
  | .Parent _ => parent
  | .ParentOf _ => parent

def planParentMeaning (plan : request.Plan) : name.Name :=
  match plan.parent with
  | none => rootName
  | some address =>
    match address with
    | .Concrete value => value
    | .Unbound => rootName
    | .Wildcard _ => rootName

private theorem requirementSite_ok (parent : name.Name) (req : descriptor.Requirement) :
    (match req.binding.target with
     | descriptor.Target.Root => name.Name.root
     | descriptor.Target.Resource _ => name.Name.Insts.CoreCloneClone.clone parent
     | descriptor.Target.Parent _ => name.Name.Insts.CoreCloneClone.clone parent
     | descriptor.Target.ParentOf _ => name.Name.Insts.CoreCloneClone.clone parent) =
    .ok (requirementSite parent req) := by
  rcases req with ⟨permission, binding, condition⟩
  rcases binding with ⟨target, patterns, perItem, variables⟩
  cases target <;> simp [requirementSite, nameRoot, nameClone, rootName]

private theorem universal_parent_body (rules : Slice policy.Rule)
    (errors : policy.ErrorPolicy) (parent : name.Name)
    (req : descriptor.Requirement) (rs : List descriptor.Requirement) (v : policy.Preview)
    (hv : policy.preview rules req.permission.key (requirementSite parent req) errors = .ok v) :
    server.universal_parent_ok_loop.body rules errors parent ⟨req :: rs⟩ =
      .ok (if previewAllowedBool v then .cont ⟨rs⟩ else .done false) := by
  cases htarget : req.binding.target with
  | Root =>
    have hvs : policy.preview rules req.permission.key (⟨alloc.vec.Vec.new name.Text⟩ : name.Name)
        errors = .ok v := by
      simpa [requirementSite, htarget, rootName] using hv
    cases v <;>
      simp [server.universal_parent_ok_loop.body, IteratorSliceIter.next_cons,
        nameRoot, previewAllowedBool, htarget, hvs]
  | Resource value =>
    have hvs : policy.preview rules req.permission.key parent errors = .ok v := by
      simpa [requirementSite, htarget] using hv
    cases v <;>
      simp [server.universal_parent_ok_loop.body, IteratorSliceIter.next_cons,
        nameClone, previewAllowedBool, htarget, hvs]
  | Parent value =>
    have hvs : policy.preview rules req.permission.key parent errors = .ok v := by
      simpa [requirementSite, htarget] using hv
    cases v <;>
      simp [server.universal_parent_ok_loop.body, IteratorSliceIter.next_cons,
        nameClone, previewAllowedBool, htarget, hvs]
  | ParentOf value =>
    have hvs : policy.preview rules req.permission.key parent errors = .ok v := by
      simpa [requirementSite, htarget] using hv
    cases v <;>
      simp [server.universal_parent_ok_loop.body, IteratorSliceIter.next_cons,
        nameClone, previewAllowedBool, htarget, hvs]

private theorem universal_parent_ok_loop_aux (rules : Slice policy.Rule)
    (errors : policy.ErrorPolicy) (parent : name.Name) :
    ∀ (rest : List descriptor.Requirement),
      ∃ n b, n ≤ rest.length + 1 ∧
        Runs (fun iter => server.universal_parent_ok_loop.body rules errors parent iter)
          ⟨rest⟩ n (.ok b) ∧
        (b = true ↔ ∀ req ∈ rest, Established rules.val req.permission.key
          (requirementSite parent req)) := by
  intro rest
  induction rest with
  | nil =>
    refine ⟨1, true, Nat.le_refl _, .done ?_, by simp⟩
    simp [server.universal_parent_ok_loop.body, IteratorSliceIter.next_nil]
  | cons req rs ih =>
    obtain ⟨v, hv, hvr, hva, hvp⟩ :=
      preview_of_laws ruleLaws rules req.permission.key (requirementSite parent req) errors
    by_cases hE : Established rules.val req.permission.key (requirementSite parent req)
    · have hvA : v = .Allowed := hva.mpr hE
      obtain ⟨n, b, bound, run, meaning⟩ := ih
      refine ⟨n + 1, b, Nat.succ_le_succ bound, ?_, ?_⟩
      · have hstep : server.universal_parent_ok_loop.body rules errors parent ⟨req :: rs⟩ =
            .ok (.cont ⟨rs⟩) := by
          have hb := universal_parent_body rules errors parent req rs v hv
          simpa [hvA, previewAllowedBool] using hb
        exact .cont hstep run
      · constructor
        · intro hb r hr
          cases List.mem_cons.mp hr with
          | inl hrx => rw [hrx]; exact hE
          | inr hrTail => exact (meaning.mp hb) r hrTail
        · intro all
          exact meaning.mpr (fun r hr => all r (List.mem_cons_of_mem _ hr))
    · have hvne : v ≠ .Allowed := fun h => hE (hva.mp h)
      refine ⟨1, false, Nat.succ_le_succ (Nat.zero_le _), .done ?_, ?_⟩
      · have hstep : server.universal_parent_ok_loop.body rules errors parent ⟨req :: rs⟩ =
            .ok (.done false) := by
          cases v with
          | Refuse =>
            simpa [previewAllowedBool] using
              universal_parent_body rules errors parent req rs .Refuse hv
          | Pending =>
            simpa [previewAllowedBool] using
              universal_parent_body rules errors parent req rs .Pending hv
          | Allowed => exact False.elim (hE (hva.mp rfl))
        exact hstep
      · constructor
        · intro h; cases h
        · intro all; exact False.elim (hE (all req List.mem_cons_self))

theorem universal_parent_ok_exact (method : descriptor.Method) (plan : request.Plan)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy) :
    ∃ b, server.universal_parent_ok method plan rules errors = .ok b ∧
      (b = true ↔ ∀ req ∈ method.requirements.val,
        Established rules.val req.permission.key
          (requirementSite (planParentMeaning plan) req)) := by
  obtain ⟨n, b, bound, run, meaning⟩ :=
    universal_parent_ok_loop_aux rules errors (planParentMeaning plan) method.requirements.val
  have loopEq : server.universal_parent_ok_loop ⟨method.requirements.val⟩ rules errors
      (planParentMeaning plan) = .ok b := by
    unfold server.universal_parent_ok_loop loop
    exact run.iterate_eq bound
  refine ⟨b, ?_, meaning⟩
  cases hp : plan.parent with
  | none =>
    have hpar : planParentMeaning plan = (⟨alloc.vec.Vec.new name.Text⟩ : name.Name) := by
      unfold planParentMeaning
      simp [hp, rootName]
    rw [hpar] at loopEq
    simp [server.universal_parent_ok, hp, nameRoot, loopEq,
      alloc.vec.Vec.deref_eq, core.slice.iter.iter_eq_ok]
  | some address =>
    cases address with
    | Unbound =>
      have hpar : planParentMeaning plan = (⟨alloc.vec.Vec.new name.Text⟩ : name.Name) := by
        unfold planParentMeaning
        simp [hp, rootName]
      rw [hpar] at loopEq
      simp [server.universal_parent_ok, hp, nameRoot, loopEq,
        alloc.vec.Vec.deref_eq, core.slice.iter.iter_eq_ok]
    | Concrete value =>
      have hpar : planParentMeaning plan = value := by
        unfold planParentMeaning
        simp [hp]
      rw [hpar] at loopEq
      simp [server.universal_parent_ok, hp, nameClone, loopEq,
        alloc.vec.Vec.deref_eq, core.slice.iter.iter_eq_ok]
    | Wildcard pattern =>
      have hpar : planParentMeaning plan = (⟨alloc.vec.Vec.new name.Text⟩ : name.Name) := by
        unfold planParentMeaning
        simp [hp, rootName]
      rw [hpar] at loopEq
      simp [server.universal_parent_ok, hp, nameRoot, loopEq,
        alloc.vec.Vec.deref_eq, core.slice.iter.iter_eq_ok]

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

def CheckPreviewSemantics (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (check : request.Check) (p : policy.Preview) : Prop :=
  match check.address with
  | .Unbound => p = .Refuse
  | .Concrete target => TargetPreviewSemantics rules check.permission.key target errors p
  | .Wildcard pattern =>
    (p = .Allowed ∧ UniversalConj rules check.permission.key pattern) ∨
    (p = .Refuse ∧ ¬ UniversalConj rules check.permission.key pattern)

def MethodPreviewSemantics (method : descriptor.Method) (rules : Slice policy.Rule)
    (errors : policy.ErrorPolicy) (check : request.Check) (p : policy.Preview) : Prop :=
  match check.address with
  | .Wildcard pattern =>
    (PrivateTouchesP rules check ∧ p = .Pending) ∨
    (¬ PrivateTouchesP rules check ∧ SearchFilterP method check ∧
      CampaignCoversP rules check.permission.key pattern errors ∧ p = .Refuse) ∨
    (¬ PrivateTouchesP rules check ∧ SearchFilterP method check ∧
      ¬ CampaignCoversP rules check.permission.key pattern errors ∧ p = .Pending) ∨
    (¬ PrivateTouchesP rules check ∧ ¬ SearchFilterP method check ∧
      TargetIsResource check.target ∧ p = .Pending) ∨
    (¬ PrivateTouchesP rules check ∧ ¬ SearchFilterP method check ∧
      ¬ TargetIsResource check.target ∧
      UniversalConj rules check.permission.key pattern ∧ p = .Allowed) ∨
    (¬ PrivateTouchesP rules check ∧ ¬ SearchFilterP method check ∧
      ¬ TargetIsResource check.target ∧
      ¬ UniversalConj rules check.permission.key pattern ∧ p = .Refuse)
  | _ => CheckPreviewSemantics rules errors check p

theorem check_preview_exact (check : request.Check) (rules : Slice policy.Rule)
    (errors : policy.ErrorPolicy) :
    ∃ p, server.check_preview check rules errors = .ok p ∧
      CheckPreviewSemantics rules errors check p := by
  rcases check with ⟨permission, target, supplied, address⟩
  cases address with
  | Unbound =>
    exact ⟨.Refuse, rfl, by simp [CheckPreviewSemantics]⟩
  | Concrete name1 =>
    obtain ⟨v, hv, hvr, hva, hvp⟩ :=
      preview_of_laws ruleLaws rules permission.key name1 errors
    refine ⟨v, ?_, ?_⟩
    · simp [server.check_preview, hv]
    · change TargetPreviewSemantics rules permission.key name1 errors v
      cases v with
      | Refuse => exact Or.inl ⟨rfl, hvr.mp rfl⟩
      | Allowed => exact Or.inr (Or.inl ⟨rfl, hva.mp rfl⟩)
      | Pending => exact Or.inr (Or.inr ⟨rfl, hvp.mp rfl⟩)
  | Wildcard pattern =>
    obtain ⟨b, hb, hbi⟩ := universal_exact rules permission.key pattern
    by_cases hU : UniversalConj rules permission.key pattern
    · have hbT : b = true := hbi.mpr hU
      refine ⟨.Allowed, ?_, ?_⟩
      · simp [server.check_preview, hb, hbT]
      · change (.Allowed : policy.Preview) = .Allowed ∧ UniversalConj rules permission.key pattern ∨
          (.Allowed : policy.Preview) = .Refuse ∧ ¬ UniversalConj rules permission.key pattern
        exact Or.inl ⟨rfl, hU⟩
    · have hbF : b = false := by
        cases b with
        | false => rfl
        | true => exact False.elim (hU (hbi.mp rfl))
      refine ⟨.Refuse, ?_, ?_⟩
      · simp [server.check_preview, hb, hbF]
      · change (.Refuse : policy.Preview) = .Allowed ∧ UniversalConj rules permission.key pattern ∨
          (.Refuse : policy.Preview) = .Refuse ∧ ¬ UniversalConj rules permission.key pattern
        exact Or.inr ⟨rfl, hU⟩

theorem method_check_preview_exact (method : descriptor.Method) (check : request.Check)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy) :
    ∃ p, server.method_check_preview method check rules errors = .ok p ∧
      MethodPreviewSemantics method rules errors check p := by
  cases haddr : check.address with
  | Unbound =>
    obtain ⟨p, hp, hs⟩ := check_preview_exact check rules errors
    refine ⟨p, ?_, ?_⟩
    · simp [server.method_check_preview, haddr, hp]
    · simpa [MethodPreviewSemantics, haddr] using hs
  | Concrete value =>
    obtain ⟨p, hp, hs⟩ := check_preview_exact check rules errors
    refine ⟨p, ?_, ?_⟩
    · simp [server.method_check_preview, haddr, hp]
    · simpa [MethodPreviewSemantics, haddr] using hs
  | Wildcard pattern =>
    obtain ⟨bp, hpT, hpI⟩ := private_touches_exact rules check
    obtain ⟨bs, hsT, hsI⟩ := search_filter_check_exact method check
    obtain ⟨bc, hcT, hcI⟩ :=
      campaign_forbid_covers_exact rules check.permission.key pattern errors
    obtain ⟨bu, huT, huI⟩ := universal_exact rules check.permission.key pattern
    by_cases hpriv : PrivateTouchesP rules check
    · have hpT' : bp = true := hpI.mpr hpriv
      refine ⟨.Pending, ?_, ?_⟩
      · simp [server.method_check_preview, haddr, hpT, hpT']
      · unfold MethodPreviewSemantics
        rw [haddr]
        exact Or.inl ⟨hpriv, rfl⟩
    · have hpF : bp = false := by
        cases bp with
        | false => rfl
        | true => exact False.elim (hpriv (hpI.mp rfl))
      by_cases hsearch : SearchFilterP method check
      · have hsT' : bs = true := hsI.mpr hsearch
        by_cases hcamp : CampaignCoversP rules check.permission.key pattern errors
        · have hcT' : bc = true := hcI.mpr hcamp
          refine ⟨.Refuse, ?_, ?_⟩
          · simp [server.method_check_preview, haddr, hpT, hpF, hsT, hsT', hcT, hcT']
          · unfold MethodPreviewSemantics
            rw [haddr]
            exact Or.inr (Or.inl ⟨hpriv, hsearch, hcamp, rfl⟩)
        · have hcF : bc = false := by
            cases bc with
            | false => rfl
            | true => exact False.elim (hcamp (hcI.mp rfl))
          refine ⟨.Pending, ?_, ?_⟩
          · simp [server.method_check_preview, haddr, hpT, hpF, hsT, hsT', hcT, hcF]
          · unfold MethodPreviewSemantics
            rw [haddr]
            exact Or.inr (Or.inr (Or.inl ⟨hpriv, hsearch, hcamp, rfl⟩))
      · have hsF : bs = false := by
          cases bs with
          | false => rfl
          | true => exact False.elim (hsearch (hsI.mp rfl))
        cases htarget : check.target with
        | Resource value =>
          refine ⟨.Pending, ?_, ?_⟩
          · simp [server.method_check_preview, haddr, hpT, hpF, hsT, hsF, htarget]
          · unfold MethodPreviewSemantics
            rw [haddr]
            exact Or.inr (Or.inr (Or.inr (Or.inl
              ⟨hpriv, hsearch, by simp [TargetIsResource, htarget], rfl⟩)))
        | Root =>
          cases bu with
          | true =>
            refine ⟨.Allowed, ?_, ?_⟩
            · simp [server.method_check_preview, haddr, hpT, hpF, hsT, hsF,
                htarget, huT]
            · unfold MethodPreviewSemantics
              rw [haddr]
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                ⟨hpriv, hsearch, by simp [TargetIsResource, htarget],
                  huI.mp rfl, rfl⟩))))
          | false =>
            refine ⟨.Refuse, ?_, ?_⟩
            · simp [server.method_check_preview, haddr, hpT, hpF, hsT, hsF,
                htarget, huT]
            · unfold MethodPreviewSemantics
              rw [haddr]
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                ⟨hpriv, hsearch, by simp [TargetIsResource, htarget],
                  fun h => by have := huI.mpr h; simp_all, rfl⟩))))
        | Parent value =>
          cases bu with
          | true =>
            refine ⟨.Allowed, ?_, ?_⟩
            · simp [server.method_check_preview, haddr, hpT, hpF, hsT, hsF,
                htarget, huT]
            · unfold MethodPreviewSemantics
              rw [haddr]
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                ⟨hpriv, hsearch, by simp [TargetIsResource, htarget],
                  huI.mp rfl, rfl⟩))))
          | false =>
            refine ⟨.Refuse, ?_, ?_⟩
            · simp [server.method_check_preview, haddr, hpT, hpF, hsT, hsF,
                htarget, huT]
            · unfold MethodPreviewSemantics
              rw [haddr]
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                ⟨hpriv, hsearch, by simp [TargetIsResource, htarget],
                  fun h => by have := huI.mpr h; simp_all, rfl⟩))))
        | ParentOf value =>
          cases bu with
          | true =>
            refine ⟨.Allowed, ?_, ?_⟩
            · simp [server.method_check_preview, haddr, hpT, hpF, hsT, hsF,
                htarget, huT]
            · unfold MethodPreviewSemantics
              rw [haddr]
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                ⟨hpriv, hsearch, by simp [TargetIsResource, htarget],
                  huI.mp rfl, rfl⟩))))
          | false =>
            refine ⟨.Refuse, ?_, ?_⟩
            · simp [server.method_check_preview, haddr, hpT, hpF, hsT, hsF,
                htarget, huT]
            · unfold MethodPreviewSemantics
              rw [haddr]
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                ⟨hpriv, hsearch, by simp [TargetIsResource, htarget],
                  fun h => by have := huI.mpr h; simp_all, rfl⟩))))

end AuthzProof.CheckPreview
