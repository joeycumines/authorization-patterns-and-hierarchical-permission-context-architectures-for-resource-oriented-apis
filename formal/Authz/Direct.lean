import Authz.Grants
import Authz.Projection
import Authz.Client

/-! Direct additive projection (§3.5): additive policies with scoped ceilings,
evaluated directly from the caller's effective grants. -/
namespace Authz

/-- A tenant, plan, or license limit attached at one scope (§3.3). It narrows every
permit that applies at or below that scope. Forbids are never narrowed (§3.2). -/
structure ScopedCeiling where
  site : GrantSite
  ceiling : Ceiling
  deriving DecidableEq, Repr, Lean.FromJson, Lean.ToJson

/-- The scoped ceilings attached at or above a name. -/
def ceilingsAt (cs : List ScopedCeiling) (p : Path) : List ScopedCeiling :=
  cs.filter (·.site.path.isPrefixOf p)

def Ceiling.meet (cs : List ScopedCeiling) (base : Ceiling) : Ceiling :=
  cs.foldr (fun c acc => c.ceiling.intersect acc) base

theorem Ceiling.permits_meet (cs : List ScopedCeiling) (base : Ceiling) (k : KeyInfo) :
    (Ceiling.meet cs base).permits k = (base.permits k && cs.all (·.ceiling.permits k)) := by
  induction cs with
  | nil => simp [Ceiling.meet]
  | cons c cs ih =>
    have step : Ceiling.meet (c :: cs) base = c.ceiling.intersect (Ceiling.meet cs base) := rfl
    rw [step, Ceiling.permits_intersect, ih, List.all_cons]
    generalize c.ceiling.permits k = a
    generalize base.permits k = b
    generalize cs.all (·.ceiling.permits k) = e
    cases a <;> cases b <;> cases e <;> rfl

/-- A permit narrowed by every scoped ceiling attached at or above its own scope. -/
def narrowGrant (cs : List ScopedCeiling) (g : Grant) : Grant :=
  if g.effect == .forbid then g else { g with ceiling := Ceiling.meet (ceilingsAt cs g.site.path) g.ceiling }

theorem narrowGrant_site (cs : List ScopedCeiling) (g : Grant) : (narrowGrant cs g).site = g.site := by
  unfold narrowGrant; split <;> rfl

theorem narrowGrant_selectors (cs : List ScopedCeiling) (g : Grant) :
    (narrowGrant cs g).selectors = g.selectors := by
  unfold narrowGrant; split <;> rfl

theorem narrowGrant_valid (d : Descriptor) (cs : List ScopedCeiling) (g : Grant) :
    (narrowGrant cs g).valid d = g.valid d := by
  simp [Grant.valid, Grant.validSite, Grant.validSelectors, narrowGrant_site, narrowGrant_selectors]

theorem narrowGrant_selects (cs : List ScopedCeiling) {g : Grant} (permit : g.effect = .permit) (k : KeyInfo) :
    (narrowGrant cs g).selects k = (g.selects k && (ceilingsAt cs g.site.path).all (·.ceiling.permits k)) := by
  simp only [narrowGrant, Bool.false_eq_true, ↓reduceIte, Grant.selects, permit, Ceiling.permits_meet,
    show (GrantEffect.permit == GrantEffect.forbid) = false from rfl, Bool.false_or]
  generalize Ceiling.permits g.ceiling k = a
  generalize (ceilingsAt cs g.site.path).all (·.ceiling.permits k) = b
  generalize g.selectors.any (fun sel => sel.selects k .permit) = e
  cases a <;> cases b <;> cases e <;> rfl

/-- Direct additive projection accepts only unconditional, error-free, disclosable permits. -/
def Grant.additive (g : Grant) : Bool := g.unconditionalPermit && !g.hidden

/-- A ceiling strictly below a permit's scope must admit every key the narrowed
permit can bind at or below that ceiling. Otherwise narrowing the permit would
need a hole at the ceiling's scope: a forbid that direct additive projection cannot express. -/
def ceilingSafe (d : Descriptor) (cs : List ScopedCeiling) (g : Grant) : Bool :=
  cs.all fun c => !strictDescendant g.site.path c.site.path ||
    d.requirements.all fun r =>
      !((narrowGrant cs g).selects r.info && (d.trie.reachable c.site.path).contains r.key) ||
        c.ceiling.permits r.info

/-- The additive-only guardrail. Each scoped ceiling must sit at a grant site with
valid ceiling entries, and each grant must be additive with a valid ceiling. Any
forbid, condition, possible evaluation error, private rule, malformed ceiling, or
rejected scoped ceiling fails closed for the whole grant set. -/
def directGrants (d : Descriptor) (cs : List ScopedCeiling) (gs : List Grant) : Option (List Grant) :=
  if cs.all (fun c => d.resourcePatterns.validSite c.site.path && c.ceiling.valid) &&
      gs.all (fun g => g.additive && g.ceiling.valid && ceilingSafe d cs g)
  then some (gs.map (narrowGrant cs)) else none

/-- The policy a deployment intends: some permit applies, and every scoped ceiling
at or above the target admits the key. -/
def scopedDecision (d : Descriptor) (cs : List ScopedCeiling) (gs : List Grant) (r : Requirement) (x : Path) : Bool :=
  decideGrants d gs r x && (ceilingsAt cs x).all (·.ceiling.permits r.info)

private theorem decideGrants_permits {d : Descriptor} {gs : List Grant}
    (permits : ∀ g ∈ gs, g.effect = .permit) (r : Requirement) (x : Path) :
    decideGrants d gs r x =
      (gs.all (Grant.valid d) && gs.any fun g => g.site.path.isPrefixOf x && g.selects r.info) := by
  have noForbid : ((gs.filter fun g => g.site.path.isPrefixOf x && g.selects r.info).map (·.effect)).contains .forbid = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨g, hg, he⟩ := List.mem_map.mp (List.contains_iff_mem.mp h)
    have := permits g (List.mem_filter.mp hg).1
    rw [this] at he
    cases he
  have somePermit : ((gs.filter fun g => g.site.path.isPrefixOf x && g.selects r.info).map (·.effect)).contains .permit =
      gs.any fun g => g.site.path.isPrefixOf x && g.selects r.info := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.contains_iff_mem, List.mem_map, List.mem_filter, List.any_eq_true]
    constructor
    · rintro ⟨g, ⟨hg, hp⟩, _⟩
      exact ⟨g, hg, hp⟩
    · rintro ⟨g, hg, hp⟩
      exact ⟨g, ⟨hg, hp⟩, permits g hg⟩
  simp only [decideGrants, combineGrants, noForbid, somePermit, Bool.not_false, Bool.and_true]

private theorem direct_parts {d : Descriptor} {cs : List ScopedCeiling} {gs gs' : List Grant}
    (h : directGrants d cs gs = some gs') :
    gs' = gs.map (narrowGrant cs) ∧
      ∀ g ∈ gs, g.additive = true ∧ g.ceiling.valid = true ∧ ceilingSafe d cs g = true := by
  unfold directGrants at h
  split at h
  · rename_i ok
    refine ⟨(Option.some.inj h).symm, fun g hg => ?_⟩
    have hg' := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 g hg
    simp only [Bool.and_eq_true] at hg'
    exact ⟨hg'.1.1, hg'.1.2, hg'.2⟩
  · contradiction

private theorem additive_permit {g : Grant} (h : g.additive = true) : g.effect = .permit := by
  simp only [Grant.additive, Grant.unconditionalPermit, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1

/-- Narrowing by scoped ceilings is exactly the intended tenant-ceiling policy when
the guardrail accepts the grant set. -/
theorem directGrants_exact {d : Descriptor} {r : Requirement} {x : Path}
    (hr : r ∈ d.requirements) (hm : Domain.contains (d.domain r.key) x = true)
    {cs : List ScopedCeiling} {gs gs' : List Grant} (h : directGrants d cs gs = some gs') :
    decideGrants d gs' r x = scopedDecision d cs gs r x := by
  obtain ⟨rfl, parts⟩ := direct_parts h
  have permits : ∀ g ∈ gs, g.effect = .permit := fun g hg => additive_permit (parts g hg).1
  have narrowed : ∀ g ∈ gs.map (narrowGrant cs), g.effect = .permit := by
    intro g hg
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hg
    simp [narrowGrant, permits o ho]
  rw [decideGrants_permits narrowed, scopedDecision, decideGrants_permits permits]
  have valid : (gs.map (narrowGrant cs)).all (Grant.valid d) = gs.all (Grant.valid d) := by
    simp [List.all_map, Function.comp_def, narrowGrant_valid]
  rw [valid]
  cases hv : gs.all (Grant.valid d) with
  | false => simp
  | true =>
    simp only [Bool.true_and]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_map, Function.comp_def, narrowGrant_site, Bool.and_eq_true, List.any_eq_true,
      List.all_eq_true]
    constructor
    · rintro ⟨g, hg, hp, hs⟩
      rw [narrowGrant_selects cs (permits g hg)] at hs
      obtain ⟨sel, above⟩ := Bool.and_eq_true_iff.mp hs
      refine ⟨⟨g, hg, hp, sel⟩, ?_⟩
      intro c hc
      have cx := List.isPrefixOf_iff_prefix.mp (List.mem_filter.mp hc).2
      have gx := List.isPrefixOf_iff_prefix.mp hp
      rcases List.prefix_or_prefix_of_prefix cx gx with cg | gc
      · exact List.all_eq_true.mp above c (List.mem_filter.mpr ⟨(List.mem_filter.mp hc).1, List.isPrefixOf_iff_prefix.mpr cg⟩)
      · by_cases same : g.site.path = c.site.path
        · exact List.all_eq_true.mp above c (List.mem_filter.mpr ⟨(List.mem_filter.mp hc).1,
            List.isPrefixOf_iff_prefix.mpr (same ▸ List.prefix_rfl)⟩)
        · have strict : strictDescendant g.site.path c.site.path = true := by
            simp [strictDescendant, List.isPrefixOf_iff_prefix.mpr gc, same]
          have safe := List.all_eq_true.mp (parts g hg).2.2 c (List.mem_filter.mp hc).1
          simp only [strict, Bool.not_true, Bool.false_or] at safe
          have forR := List.all_eq_true.mp safe r hr
          obtain ⟨p, member, hit⟩ := List.any_eq_true.mp hm
          have reach := Pattern.reach_of_matches hit cx
          have inTrie : r.key ∈ d.trie.reachable c.site.path :=
            (d.trie_reaches_iff r.key c.site.path).mpr ⟨p, member, reach⟩
          rw [narrowGrant_selects cs (permits g hg), sel, above] at forR
          simpa [inTrie] using forR
    · rintro ⟨⟨g, hg, hp, sel⟩, ceilings⟩
      refine ⟨g, hg, hp, ?_⟩
      rw [narrowGrant_selects cs (permits g hg), sel, Bool.true_and]
      apply List.all_eq_true.mpr
      intro c hc
      have cg := List.isPrefixOf_iff_prefix.mp (List.mem_filter.mp hc).2
      have gx := List.isPrefixOf_iff_prefix.mp hp
      exact ceilings c (List.mem_filter.mpr ⟨(List.mem_filter.mp hc).1, List.isPrefixOf_iff_prefix.mpr (cg.trans gx)⟩)

/-- Accepted grant sets stay additive after narrowing, so Theorem 1.1 applies. -/
theorem directGrants_additive {d : Descriptor} {cs : List ScopedCeiling} {gs gs' : List Grant}
    (h : directGrants d cs gs = some gs') : gs'.all Grant.additive = true := by
  obtain ⟨rfl, parts⟩ := direct_parts h
  apply List.all_eq_true.mpr
  intro g hg
  obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hg
  have add := (parts o ho).1
  have permit := additive_permit add
  simpa [narrowGrant, permit, Grant.additive, Grant.unconditionalPermit] using add

/-- A forbid, a condition, a possible evaluation error, or a private rule
anywhere in the grant set fails closed. -/
theorem directGrants_rejects_nonadditive {d : Descriptor} {cs : List ScopedCeiling} {gs : List Grant} {g : Grant}
    (member : g ∈ gs) (bad : g.additive = false) : directGrants d cs gs = none := by
  have : gs.all (fun g => g.additive && g.ceiling.valid && ceilingSafe d cs g) = false :=
    List.all_eq_false.mpr ⟨g, member, by simp [bad]⟩
  simp [directGrants, this, Bool.and_false]

/-- A scoped ceiling attached to a non-grant-site path fails closed. -/
theorem directGrants_rejects_invalid_ceiling_site {d : Descriptor} {cs : List ScopedCeiling} {gs : List Grant}
    {c : ScopedCeiling} (member : c ∈ cs) (bad : d.resourcePatterns.validSite c.site.path = false) :
    directGrants d cs gs = none := by
  have : cs.all (fun c => d.resourcePatterns.validSite c.site.path && c.ceiling.valid) = false :=
    List.all_eq_false.mpr ⟨c, member, by simp [bad]⟩
  simp [directGrants, this]

/-- A malformed ceiling entry on any scoped ceiling or grant fails closed. -/
theorem directGrants_rejects_invalid_ceiling {d : Descriptor} {cs : List ScopedCeiling} {gs : List Grant}
    (bad : (∃ c ∈ cs, c.ceiling.valid = false) ∨ (∃ g ∈ gs, g.ceiling.valid = false)) :
    directGrants d cs gs = none := by
  rcases bad with ⟨c, hc, invalid⟩ | ⟨g, hg, invalid⟩
  · have : cs.all (fun c => d.resourcePatterns.validSite c.site.path && c.ceiling.valid) = false :=
      List.all_eq_false.mpr ⟨c, hc, by simp [invalid]⟩
    simp [directGrants, this]
  · have : gs.all (fun g => g.additive && g.ceiling.valid && ceilingSafe d cs g) = false :=
      List.all_eq_false.mpr ⟨g, hg, by simp [invalid]⟩
    simp [directGrants, this, Bool.and_false]

/-- A permit strictly above a scoped ceiling that would remove one of its keys
there fails closed. -/
theorem directGrants_rejects_ceiling_above {d : Descriptor} {cs : List ScopedCeiling} {gs : List Grant}
    {g : Grant} {c : ScopedCeiling} {r : Requirement}
    (member : g ∈ gs) (ceiling : c ∈ cs) (above : strictDescendant g.site.path c.site.path = true)
    (hr : r ∈ d.requirements) (selected : (narrowGrant cs g).selects r.info = true)
    (reaches : r.key ∈ d.trie.reachable c.site.path) (removed : c.ceiling.permits r.info = false) :
    directGrants d cs gs = none := by
  have rejected : ceilingSafe d cs g = false := by
    apply List.all_eq_false.mpr
    refine ⟨c, ceiling, ?_⟩
    simp only [above, Bool.not_true, Bool.false_or, Bool.not_eq_true, List.all_eq_false]
    exact ⟨r, hr, by simp [selected, reaches, removed]⟩
  have : gs.all (fun g => g.additive && g.ceiling.valid && ceilingSafe d cs g) = false :=
    List.all_eq_false.mpr ⟨g, member, by simp [rejected]⟩
  simp [directGrants, this, Bool.and_false]

/-- Applying a delegated credential ceiling before scoped-ceiling narrowing decides
exactly the credential-gated intended policy whenever the guardrail accepts the
delegated grant set. -/
theorem directGrants_exact_under_ceiling {d : Descriptor} {r : Requirement} {x : Path}
    (hr : r ∈ d.requirements) (hm : Domain.contains (d.domain r.key) x = true)
    {cs : List ScopedCeiling} {credential : Ceiling} {gs gs' : List Grant}
    (h : directGrants d cs (gs.map (·.underCeiling credential)) = some gs') :
    decideGrants d gs' r x = (credential.permits r.info && scopedDecision d cs gs r x) := by
  rw [directGrants_exact hr hm h]
  simp [scopedDecision, decideGrants_underCeiling, Bool.and_assoc]

/-- Why the guardrail rejects that case: narrowing each permit only by the ceilings
at or above its own scope allows the key at every name below the ceiling, where the
intended policy denies it. -/
theorem naive_scoped_ceiling_unsound {d : Descriptor} {cs : List ScopedCeiling} {gs : List Grant}
    {g : Grant} {c : ScopedCeiling} {r : Requirement} {x : Path}
    (valid : gs.all (Grant.valid d) = true) (permits : ∀ g ∈ gs, g.effect = .permit)
    (member : g ∈ gs) (ceiling : c ∈ cs) (above : g.site.path <+: c.site.path)
    (selected : (narrowGrant cs g).selects r.info = true) (removed : c.ceiling.permits r.info = false)
    (below : c.site.path <+: x) :
    decideGrants d (gs.map (narrowGrant cs)) r x = true ∧ scopedDecision d cs gs r x = false := by
  have narrowed : ∀ g ∈ gs.map (narrowGrant cs), g.effect = .permit := by
    intro g hg
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hg
    simp [narrowGrant, permits o ho]
  constructor
  · rw [decideGrants_permits narrowed]
    simp only [List.all_map, Function.comp_def, narrowGrant_valid, valid, Bool.true_and, List.any_map,
      List.any_eq_true, narrowGrant_site, Bool.and_eq_true]
    exact ⟨g, member, List.isPrefixOf_iff_prefix.mpr (above.trans below), selected⟩
  · have blocked : (ceilingsAt cs x).all (·.ceiling.permits r.info) = false :=
      List.all_eq_false.mpr ⟨c, List.mem_filter.mpr ⟨ceiling, List.isPrefixOf_iff_prefix.mpr below⟩, by simp [removed]⟩
    simp [scopedDecision, blocked]

/-- Theorem 1.1 holds for the intended policy: once the guardrail accepts a grant
set, scoped ceilings never open a downward hole. -/
theorem scoped_decision_monotone {d : Descriptor} {r : Requirement} (hr : r ∈ d.requirements)
    {cs : List ScopedCeiling} {gs gs' : List Grant} (h : directGrants d cs gs = some gs') :
    DownwardMonotone (d.domain r.key) (fun x => scopedDecision d cs gs r x = true) := by
  intro s hs allowed x hx below
  rw [← directGrants_exact hr hs h] at allowed
  rw [← directGrants_exact hr hx h]
  obtain ⟨rfl, parts⟩ := direct_parts h
  have narrowed : ∀ g ∈ gs.map (narrowGrant cs), g.effect = .permit := by
    intro g hg
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hg
    simp [narrowGrant, additive_permit (parts o ho).1]
  rw [decideGrants_permits narrowed] at allowed ⊢
  obtain ⟨valid, some⟩ := Bool.and_eq_true_iff.mp allowed
  obtain ⟨g, hg, hit⟩ := List.any_eq_true.mp some
  obtain ⟨hp, sel⟩ := Bool.and_eq_true_iff.mp hit
  simp only [valid, Bool.true_and, List.any_eq_true, Bool.and_eq_true]
  exact ⟨g, hg, List.isPrefixOf_iff_prefix.mpr ((List.isPrefixOf_iff_prefix.mp hp).trans below), sel⟩

/-- The compiled rules of an accepted grant set are additive. -/
def Rule.additive (r : Rule) : Bool := r.surePermit && !r.hidden

theorem directGrants_rules_additive {d : Descriptor} {cs : List ScopedCeiling} {gs gs' : List Grant}
    (h : directGrants d cs gs = some gs') {credential : Ceiling} {rules : List Rule}
    (compiled : rulesFromGrants d gs' credential = some rules) : rules.all Rule.additive = true := by
  have additive := directGrants_additive h
  rw [rulesFromGrants_eq] at compiled
  split at compiled
  · cases Option.some.inj compiled
    apply List.all_eq_true.mpr
    intro rule mem
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp mem
    obtain ⟨⟨o, i⟩, pos, rfl⟩ := List.mem_map.mp hg
    have add := List.all_eq_true.mp additive o (List.fst_mem_of_mem_zipIdx pos)
    simp only [Grant.additive, Grant.unconditionalPermit, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none,
      Bool.not_eq_true'] at add
    simp [Rule.additive, Rule.surePermit, Grant.toRule, Grant.evaluator, add.1.1.1, add.1.1.2, add.1.2, add.2]
  · contradiction

/-- A claim for a permit comparable with the anchor sits at the deeper of the two. -/
def directScope (site anchor : Path) : Path := if site.isPrefixOf anchor then anchor else site

theorem directScope_below {site anchor : Path} : site <+: directScope site anchor := by
  unfold directScope
  split
  · exact List.isPrefixOf_iff_prefix.mp ‹_›
  · exact List.prefix_rfl

/-- Direct additive emission at one anchor: each permit comparable with the anchor yields
a hole-free ALLOW claim at the deeper of its scope and the anchor, wherever the key
can bind at or below that scope. No index of rules below the anchor is consulted. -/
def directClaims (rules : List Rule) (key : String) (anchor : Path) (d : Domain) : List Claim :=
  rules.filterMap fun r =>
    if r.keys.contains key && (r.path.isPrefixOf anchor || anchor.isPrefixOf r.path) &&
      d.any (Pattern.reach · (directScope r.path anchor))
    then some { key, kind := .allow, path := directScope r.path anchor } else none

private theorem direct_claim_origin {rules : List Rule} {key : String} {anchor : Path} {d : Domain} {c : Claim}
    (hc : c ∈ directClaims rules key anchor d) :
    ∃ r ∈ rules, key ∈ r.keys ∧ r.path <+: c.path ∧ c.kind = .allow ∧ c.holes = [] ∧ c.key = key := by
  obtain ⟨r, hr, made⟩ := List.mem_filterMap.mp hc
  split at made
  · rename_i ok
    cases Option.some.inj made
    have hk : r.keys.contains key = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
    exact ⟨r, hr, by simpa using hk, directScope_below, rfl, rfl, rfl⟩
  · contradiction

/-- Every direct claim lies at or below the anchor it answers. -/
theorem direct_claim_within {rules : List Rule} {key : String} {anchor : Path} {d : Domain} {c : Claim}
    (hc : c ∈ directClaims rules key anchor d) : anchor <+: c.path := by
  obtain ⟨r, _, made⟩ := List.mem_filterMap.mp hc
  split at made
  · rename_i ok
    cases Option.some.inj made
    have comparable := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
    unfold directScope
    split
    · exact List.prefix_rfl
    · rename_i above
      simpa [above] using comparable
  · contradiction

private theorem sure_permit_allows {r : Rule} (facts : Facts) (h : r.surePermit = true) :
    r.grants facts = true ∧ r.blocks mode facts = false := by
  obtain ⟨_, _, effect, pred, _, err, fin⟩ := r
  cases effect <;> cases pred <;> cases err <;>
    simp_all [Rule.surePermit, Rule.grants, Rule.blocks, Rule.evaluate]

/-- Every direct claim is true for every target it covers, for both authorities and
any row facts. The proof uses only the claim's own permit. -/
theorem direct_claim_sound {rules : List Rule} (additive : rules.all Rule.additive = true)
    (paths : rules.all (pathOk ·.path) = true) {key : String} {anchor : Path} {d : Domain} {c : Claim} {t : Path}
    (hc : c ∈ directClaims rules key anchor d) (below : c.path <+: t) (ok : pathOk t = true)
    (mode : Authority) (facts : Facts) : decide mode facts rules key t = .allow := by
  obtain ⟨r, hr, hk, rc, _⟩ := direct_claim_origin hc
  have sure : ∀ q ∈ rules, q.surePermit = true := fun q hq => by
    have := List.all_eq_true.mp additive q hq
    simp only [Rule.additive, Bool.and_eq_true] at this
    exact this.1
  have clear : (rules.filter (applies key t)).any (·.blocks mode facts) = false :=
    List.any_eq_false.mpr fun q hq => by simp [(sure_permit_allows (mode := mode) facts (sure q (List.mem_filter.mp hq).1)).2]
  have granted : (rules.filter (applies key t)).any (·.grants facts) = true :=
    List.any_eq_true.mpr ⟨r, List.mem_filter.mpr ⟨hr, by simp [applies, hk, List.isPrefixOf_iff_prefix.mpr (rc.trans below)]⟩,
      (sure_permit_allows (mode := mode) facts (sure r hr)).1⟩
  simp [decide, ok, paths, decideApplied, clear, granted]

/-- Direct claims are exact below the anchor: a target in the key's domain is
allowed if and only if some direct claim covers it. -/
theorem direct_claims_exact {rules : List Rule} (additive : rules.all Rule.additive = true)
    (paths : rules.all (pathOk ·.path) = true) {key : String} {anchor : Path} {d : Domain} {t : Path}
    (hm : Domain.contains d t = true) (inside : anchor <+: t) (mode : Authority) (facts : Facts) :
    decide mode facts rules key t = .allow ↔ ∃ c ∈ directClaims rules key anchor d, c.path <+: t := by
  have ok : pathOk t = true := Domain.contains_pathOk hm
  constructor
  · intro allowed
    have applied : decideApplied mode facts (rules.filter (applies key t)) = .allow := by
      simpa [decide, ok, paths] using allowed
    unfold decideApplied at applied
    split at applied
    · contradiction
    · split at applied
      · rename_i _ some
        obtain ⟨r, hr, _⟩ := List.any_eq_true.mp some
        obtain ⟨member, hit⟩ := List.mem_filter.mp hr
        simp only [applies, Bool.and_eq_true] at hit
        have rt := List.isPrefixOf_iff_prefix.mp hit.2
        have st : directScope r.path anchor <+: t := by
          unfold directScope; split
          · exact inside
          · exact rt
        have comparable : (r.path.isPrefixOf anchor || anchor.isPrefixOf r.path) = true := by
          rcases List.prefix_or_prefix_of_prefix rt inside with h | h <;>
            simp [List.isPrefixOf_iff_prefix.mpr h]
        obtain ⟨p, member', matched⟩ := List.any_eq_true.mp hm
        have reach : d.any (Pattern.reach · (directScope r.path anchor)) = true :=
          List.any_eq_true.mpr ⟨p, member', Pattern.reach_of_matches matched st⟩
        refine ⟨{ key, kind := .allow, path := directScope r.path anchor }, List.mem_filterMap.mpr ⟨r, member, ?_⟩, st⟩
        simp only [hit.1, comparable, reach, Bool.and_self, ↓reduceIte]
      · contradiction
  · rintro ⟨c, hc, below⟩
    exact direct_claim_sound additive paths hc below ok mode facts

/-- The rule-level guardrail used by the context endpoint. -/
def directRules (rules : List Rule) : Option (List Rule) :=
  if rules.all Rule.additive then some rules else none

theorem directRules_rejects {rules : List Rule} {r : Rule} (member : r ∈ rules)
    (bad : r.effect = .forbid ∨ r.pred.isSome ∨ r.mayError ∨ r.hidden) : directRules rules = none := by
  have : r.additive = false := by
    obtain ⟨_, _, effect, pred, hidden, err, _⟩ := r
    rcases bad with h | h | h | h <;> cases effect <;> cases pred <;> simp_all [Rule.additive, Rule.surePermit]
  have all : rules.all Rule.additive = false := List.all_eq_false.mpr ⟨r, member, by simp [this]⟩
  simp [directRules, all]

/-! ## Content-digest snapshot token (§3.8, TH-09)

The reference model derives a Grant-Shaped snapshot token from the canonical
effective rules and `descriptor_etag`. This is a byte-exact model of
`directSnapshotToken` in index.html: ECMAScript `JSON.stringify` escaping,
UTF-16 code-unit ordering (not code-point or UTF-8 byte order), set semantics
for keys and rule entries, and the `d1:` prefix. Production servers using
content digests must account for the token-reuse hazards in §3.8.
-/

/-- ECMAScript JSON.stringify for one string: quote, escape quote and backslash,
use the short escapes for \b \t \n \f \r, and \u00xx for other C0 controls.
Every other character is emitted as written. -/
def jsonEscape (s : String) : String :=
  let hex := "0123456789abcdef".toList
  let escape (c : Char) : List Char :=
    let n := c.toNat
    if c == '"' then ['\\', '"']
    else if c == '\\' then ['\\', '\\']
    else if n == 10 then ['\\', 'n']
    else if n == 13 then ['\\', 'r']
    else if n == 9 then ['\\', 't']
    else if n == 8 then ['\\', 'b']
    else if n == 12 then ['\\', 'f']
    else if n < 0x20 then ['\\', 'u', '0', '0', hex.getD (n / 16) '0', hex.getD (n % 16) '0']
    else [c]
  "\"" ++ String.ofList (s.toList.flatMap escape) ++ "\""

/-- ECMAScript JSON.stringify for an array of strings. -/
def jsonStringArray (xs : List String) : String :=
  "[" ++ String.intercalate "," (xs.map jsonEscape) ++ "]"

/-- Lexicographic order on UTF-16 code units, as ECMAScript sorts strings. -/
def utf16Le (a b : String) : Bool :=
  let rec go : List Nat → List Nat → Bool
    | [], _ => true
    | _ :: _, [] => false
    | x :: xs, y :: ys => if x == y then go xs ys else x < y
  go (utf16Units a) (utf16Units b)

/-- The reference model's Grant-Shaped content-digest snapshot token. Byte-exact
for valid Unicode text: Lean's `Char` is a Unicode scalar value, so a lone
surrogate (which the JS surface would pass through) cannot be represented and is
replaced at the JSON boundary. -/
def directSnapshotToken (rules : List Rule) (descriptorEtag : String) : String :=
  let entry (r : Rule) :=
    "[" ++ jsonStringArray r.path ++ "," ++ jsonStringArray (r.keys.eraseDups.mergeSort utf16Le) ++ "]"
  let canonical := (rules.map entry).eraseDups.mergeSort utf16Le
  "d1:" ++ "[" ++ jsonEscape descriptorEtag ++ "," ++ jsonStringArray canonical ++ "]"


/-! ## Shared proof-cache key (§3.8, TH-24)

`cacheKey` in index.html builds a key from every input that can change a proof.
The Lean model matches its JavaScript exactly: an absent, null, or empty part is
missing (the key is refused, naming the first missing field), a path part is
length-prefixed and joined, and the result is a JSON array of the parts.
-/

open Lean (Json)

/-- JavaScript `String(value)` for the scalar JSON forms a proof key carries.
Matches ECMAScript for JSON strings and for integers in the safe range; extreme
exponent formatting and array/object coercion sit outside this boundary. -/
def jsScalar (v : Json) : String :=
  match v with
  | .str s => s
  | .num n => n.toString
  | .bool b => if b then "true" else "false"
  | .null => ""
  | _ => ""

/-- Length-prefixed path part. The prefix counts UTF-16 code units, as ECMAScript's
`String.length` does, so a supplementary-plane segment counts twice. -/
def proofPathPart (p : Path) : String :=
  "path:" ++ String.intercalate "/" (p.map fun s => toString (utf16Units s).length ++ ":" ++ s)

/-- Every component of the shared proof-cache key. Absent fields are missing. -/
structure ProofKey where
  service : Option Json := none
  descriptorEtag : Option Json := none
  revisionAuthority : Option Json := none
  revisionEpoch : Option Json := none
  depRev : Option Json := none
  principal : Option Json := none
  claimsDigest : Option Json := none
  anchor : Option Path := none
  profile : Option Json := none
  deriving Lean.FromJson

def ProofKey.parts (k : ProofKey) : List (String × String) :=
  [("service", (k.service.map jsScalar).getD ""),
   ("descriptorEtag", (k.descriptorEtag.map jsScalar).getD ""),
   ("revisionAuthority", (k.revisionAuthority.map jsScalar).getD ""),
   ("revisionEpoch", (k.revisionEpoch.map jsScalar).getD ""),
   ("depRev", (k.depRev.map jsScalar).getD ""),
   ("principal", (k.principal.map jsScalar).getD ""),
   ("claimsDigest", (k.claimsDigest.map jsScalar).getD ""),
   ("anchor", (k.anchor.map proofPathPart).getD ""),
   ("profile", (k.profile.map jsScalar).getD "")]

/-- The key, or the name of the first missing component (the JS surface throws). -/
def cacheKey (k : ProofKey) : Except String String :=
  match k.parts.find? (fun (_, v) => v.isEmpty) with
  | some (name, _) => .error s!"cache key field missing: {name}"
  | none => .ok (jsonStringArray (k.parts.map (·.2)))

/-- Response stamping (§3.8, TH-24): the caller's subject, the pinned snapshot and
descriptor ETag, and the earlier of the proof and session expiry. -/
def stamp (entry session : Json) : Except String Json := do
  let some pe := GroupedReply.timestamp (entry.getObjValD "expiresAt") | throw "expiry missing"
  let some se := GroupedReply.timestamp (session.getObjValD "expiresAt") | throw "expiry missing"
  let required (name : String) : Except String String :=
    match session.getObjVal? name with
    | .ok (.str s) => if s.isEmpty then throw "session snapshot missing" else pure s
    | _ => throw "session snapshot missing"
  let subject ← required "subjectContextId"
  let token ← required "snapshotToken"
  let etag ← required "descriptorEtag"
  let claims := match entry.getObjVal? "claims" with
    | .ok value => [("claims", value)]
    | .error _ => []
  return Json.mkObj (claims ++ [("subjectContextId", Lean.toJson subject), ("snapshotToken", Lean.toJson token),
    ("descriptorEtag", Lean.toJson etag), ("expireTime", Lean.toJson (min pe se))])

/-- Where a key is usable: every ALLOW claim for it, as a scope minus its holes. -/
def usableAt (claims : List Claim) (key : String) : List (Path × List Path) :=
  (claims.filter fun c => c.key == key && c.kind == .allow).map fun c => (c.path, c.holes)

/-- 64-bit FNV-1a over UTF-16 code units, matching the JS `etagHash`. The second
half mixes the code-unit index, so a surrogate pair advances the index twice. -/
def fnv1a (seed : Nat) (units : List Nat) (indexed : Bool) : Nat :=
  units.zipIdx.foldl (fun h (ch, i) =>
    ((h ^^^ (if indexed then ch + i else ch)) * 0x100000001b3) % 0x10000000000000000) seed

/-- Sixteen lowercase hex digits, most significant first. -/
def hex16 (n : Nat) : String :=
  let digits := "0123456789abcdef".toList
  String.ofList ((List.range 16).map fun i => digits.getD ((n / 16 ^ (15 - i)) % 16) '0')

/-- The opaque RFC 7232 ETag the reference model formats from a canonical payload.
Surrogate pairs are exact; a lone surrogate cannot be represented in Lean's
`String` and hashes as U+FFFD after JSON decoding, like `directSnapshotToken`. -/
def etagHash (payload : String) : String :=
  let units := utf16Units payload
  "\"" ++ hex16 (fnv1a 0xcbf29ce484222325 units false) ++
    hex16 (fnv1a 0x84222325cbf29ce4 units true) ++ "\""

/-! ## Descriptor ETag payload (§3.7, §4.2)

The reference model's `descriptorEtag` serializes a canonical interpretation
view. This section reconstructs that view from the normalized `Descriptor` and
renders it with ECMAScript `JSON.stringify` semantics, so `descriptorEtag` is
byte-exact with the JS surface.
-/

namespace Etag

def str (s : String) : String := jsonEscape s

def bool (b : Bool) : String := if b then "true" else "false"

def optStr : Option String → String
  | none => "null"
  | some s => jsonEscape s

def arr (xs : List String) : String := "[" ++ String.intercalate "," xs ++ "]"

def strArr (xs : List String) : String := arr (xs.map jsonEscape)

def accessClassName : AccessClass → String
  | .read => "READ" | .create => "CREATE" | .update => "UPDATE"
  | .delete => "DELETE" | .admin => "ADMIN" | .execute => "EXECUTE"

def bindingKindName : BindingKind → String
  | .resource => "resource" | .parent => "parent" | .root => "root"

def effectName : MethodEffect → String
  | .readOnly => "READ_ONLY" | .mutating => "MUTATING" | .destructive => "DESTRUCTIVE" | .unknown => "UNKNOWN"

def partialName : PartialSuccess → String
  | .never => "NEVER" | .always => "ALWAYS" | .requestSelected => "REQUEST_SELECTED"

/-- A binding pattern as the JS interpretation spells it (`companies/{company}`). -/
def patternName (p : Pattern) : String :=
  String.intercalate "/" (p.map fun a => match a with
    | .lit s => s
    | .var n => "{" ++ n ++ "}")

def requirementPayload (r : Requirement) : String :=
  arr [str r.key, str (accessClassName r.info.accessClass), optStr r.field,
    str (bindingKindName r.kind), bool r.parentOf, bool r.perItem, optStr r.condition,
    bool r.info.explicitGrantOnly, strArr (r.wildcardVariables.mergeSort utf16Le)]

def guardFieldEntry (f : FieldMeta) : String :=
  arr [str f.path, str (f.realOneof.getD ""), bool f.message, bool f.repeatedOrMap]

/-- An output-only path that no proper ancestor already marks output-only. -/
def outputOnlyTop (fields : List FieldMeta) (f : FieldMeta) : Bool :=
  f.outputOnly && !((List.range (FieldGuards.splitPath f.path).length).any fun i =>
    i < (FieldGuards.splitPath f.path).length - 1 &&
      ((FieldMeta.atPath fields ((FieldGuards.splitPath f.path).take (i + 1))).any (·.outputOnly)))

def methodPayload (m : MethodDecl) : String :=
  match m.disposition with
  | .unimplemented => arr [str m.name, str "UNIMPLEMENTED"]
  | .handlerPolicy =>
    arr [str m.name, str "HANDLER_POLICY", optStr m.handlerPolicy, str (effectName m.effect)]
  | _ =>
    let head : List String :=
      [str m.name, str "REQUIREMENTS", str (effectName m.effect), str (partialName m.partialSuccess),
       optStr m.itemFilter,
       strArr m.batchLevel,
       strArr ((m.standardBatchWildcards.getD []).mergeSort utf16Le),
       match m.resourceTarget with
       | none => "null"
       | some t => arr [str t.resourceType, str (bindingKindName t.kind), optStr t.field,
           strArr ((t.patterns.map patternName).mergeSort utf16Le)],
       match m.upsertBinding with
       | none => "null"
       | some u => arr [optStr u.field, optStr u.condition],
       arr (m.requirements.map requirementPayload),
       arr ((m.fieldGuards.mergeSort (fun a b => utf16Le a.field b.field)).map fun g =>
         arr [str g.field, str g.key, str (accessClassName g.info.accessClass)]),
       strArr (((m.guardFields.filter (outputOnlyTop m.guardFields)).map (·.path)).mergeSort utf16Le)]
    let tail := (m.guardFields.filter fun f => f.realOneof.isSome || f.message || f.repeatedOrMap)
      |>.mergeSort (fun a b => utf16Le a.path b.path) |>.map guardFieldEntry
    let extra := if m.fullReplacement then [str "FULL_REPLACEMENT"] else []
    arr (head ++ tail ++ extra)

def methodsPayload (d : Descriptor) : List String :=
  ((d.methods.filter (·.disposition != .undeclared)).mergeSort (fun a b => utf16Le a.name b.name)).map methodPayload

def undeclaredPayload (d : Descriptor) : String :=
  strArr (((d.methods.filter (·.disposition == .undeclared)).map (·.name)).mergeSort utf16Le)

def keyRow (d : Descriptor) (r : Requirement) : String :=
  arr [str r.key, str r.info.resourceType, str (accessClassName r.info.accessClass),
    bool r.info.explicitGrantOnly, strArr ((d.namedDomain r.key).map patternName |>.mergeSort utf16Le)]

def keysPayload (d : Descriptor) : String :=
  let rows := (d.requirements.eraseDupsBy (fun a b => a.key == b.key)).map fun r => (r.key, keyRow d r)
  arr ((rows.mergeSort (fun a b => utf16Le a.1 b.1)).map (·.2))

def scopesPayload (d : Descriptor) : String :=
  let rows := d.resources.map fun r =>
    (r.resourceType, arr [str r.resourceType, optStr r.plural,
      strArr ((r.patterns.map patternName).eraseDups.mergeSort utf16Le)])
  arr ((rows.mergeSort (fun a b => utf16Le a.1 b.1)).map (·.2))

/-- The logical API service name exactly as the JS interpretation derives it:
the shared local resource prefix with the explicit override reconciled, or null
when the derivation fails. -/
def apiService? (d : Descriptor) : Option String :=
  let prefixes := (((d.resourceSources.getD []).filter (!·.2)).map
    (fun (t, _) => String.ofList (t.toList.takeWhile (· != '/')))).eraseDups
  let explicit := d.sourceService.filter (fun s => s != "" && serviceNameOk s)
  match prefixes with
  | [service] => match explicit with
    | some e => if e == service then some service else none
    | none => some service
  | [] => explicit
  | _ => explicit

/-- The canonical interpretation payload the ETag hashes. -/
def payload (d : Descriptor) : String :=
  arr [match apiService? d with | some s => jsonEscape s | none => "null",
    bool (d.fieldGuardsEnabled.getD false), arr (methodsPayload d),
    undeclaredPayload d, keysPayload d, scopesPayload d]

/-- The opaque ETag: the hash of the canonical payload. Differentially meaningful
only for error-free interpretations, where the normalized Descriptor carries the
same declarations the JS interpretation keeps; a rejected descriptor may drop
them on one side. -/
def descriptorEtag (d : Descriptor) : String := etagHash (payload d)

end Etag

/-- Effect changes between two interpretations (§3.7): a method present in both,
implemented in both, whose derived effect changed. Sorted by method name.
The JS surface returns `{method, from, to, breaking: true}` objects. -/
def effectDiff (oldD newD : Descriptor) : List (String × MethodEffect × MethodEffect) :=
  ((oldD.methods.mergeSort (fun a b => utf16Le a.name b.name)).filterMap fun a =>
    match newD.methods.find? (·.name == a.name) with
    | none => none
    | some b =>
      if a.disposition == .unimplemented || b.disposition == .unimplemented ||
         a.disposition == .undeclared || b.disposition == .undeclared || a.effect == b.effect then none
      else some (a.name, a.effect, b.effect))

/-! Capability diff (§3.7): the keys each role gains and loses between two
interpretations, the method effect changes, and the role-selector errors of the
new interpretation. The selector messages mirror index.html exactly. -/

mutual
/-- A JSON value rendered the way JavaScript string concatenation renders it in
the selector messages: an array is Array.prototype.toString (null elements are
empty and nested arrays flatten). Number formatting follows Lean's JsonNumber
decimal form, which agrees with JavaScript for ordinary magnitudes but not for
exponent notation - a recorded representation boundary. -/
def jsonText : Json → String
  | .null => "null"
  | .bool b => if b then "true" else "false"
  | .str s => s
  | .num n => toString n
  | .arr xs => jsonTextList xs.toList
  | .obj _ => "[object Object]"
def jsonTextList : List Json → String
  | [] => ""
  | [x] => if x == .null then "" else jsonText x
  | x :: xs => (if x == .null then "" else jsonText x) ++ "," ++ jsonTextList xs
end

def jsonField? (j : Json) (name : String) : Option Json := (j.getObjVal? name).toOption

def accessClass? : Json → Option AccessClass
  | .str s => match s with
    | "READ" => some .read | "CREATE" => some .create | "UPDATE" => some .update
    | "DELETE" => some .delete | "ADMIN" => some .admin | "EXECUTE" => some .execute
    | _ => none
  | _ => none

def AccessClass.wireName : AccessClass → String
  | .read => "READ" | .create => "CREATE" | .update => "UPDATE"
  | .delete => "DELETE" | .admin => "ADMIN" | .execute => "EXECUTE"

/-- The declared selector resource types of one interpretation: the resource
catalog plus the reserved service-root type. -/
def Descriptor.selectorTypes (d : Descriptor) : List String :=
  (if d.service.isEmpty then [] else [d.service ++ "/service"]) ++ (d.resourceSources.getD []).map (·.1)

def Descriptor.declaresSelectorType (d : Descriptor) (t : String) : Bool :=
  t == "*" || d.selectorTypes.contains t

/-- `KeyInfo` per permission key, as the JS interpretation's key map carries it. -/
def Descriptor.keyInfos (d : Descriptor) : List (String × KeyInfo) :=
  (d.requirements.map fun r => (r.key, r.info)).eraseDupsBy fun a b => a.1 == b.1

def checkSelector (d : Descriptor) (keyInfos : List (String × KeyInfo))
    (checkOperationExists : Bool) (label : String) (sel : Json) : List String :=
  match sel with
  | .str _ | .bool _ | .num _ | .null => [label ++ ": malformed selector"]
  | _ =>
    let typ := jsonField? sel "type"
    let op := jsonField? sel "op"
    let cls := jsonField? sel "cls"
    let typeText := match typ with | some (.str t) => t | some v => jsonText v | none => "undefined"
    let typeOk := match typ with | some (.str t) => d.declaresSelectorType t | _ => false
    let typeError := if typeOk then [] else [label ++ ": undeclared or non-canonical selector resource type `" ++ typeText ++ "`"]
    let opText := op.map jsonText
    let opClassError :=
      match op, cls with
      | some _, some _ => [label ++ ": selector names both an access class and an operation"]
      | some o, none =>
        if !(match o with | .str s => identifierOk s | _ => false) then
          [label ++ ": invalid selector operation `" ++ (opText.getD "undefined") ++ "`"]
        else if checkOperationExists && !keyInfos.any (fun (_, k) =>
            (typeText == "*" || k.resourceType == typeText) && k.operation == (opText.getD "")) then
          [label ++ ": operation `" ++ (opText.getD "") ++ "` is not declared for selector resource type `" ++ typeText ++ "`"]
        else []
      | none, c =>
        if c.any (fun v => (accessClass? v).isSome) then [] else
          [label ++ ": invalid selector access class `" ++ (c.map jsonText).getD "undefined" ++ "`"]
    typeError ++ opClassError

def checkRoleSelectors (d : Descriptor) (input : Json) (checkOperationExists : Bool) : List String :=
  let keyInfos := d.keyInfos
  let checkGroup := fun (label : String) (sels : Json) =>
    match sels with
    | .arr xs => if xs.isEmpty then [label ++ ": empty selectors"]
      else xs.toList.flatMap (checkSelector d keyInfos checkOperationExists label)
    | _ => [label ++ ": empty selectors"]
  match input with
  | .arr grants => (grants.toList.zipIdx).flatMap fun (g, i) =>
      checkGroup ("grant[" ++ toString i ++ "]") (jsonField? g "selectors" |>.getD .null)
  | .obj roles => (roles.toList.mergeSort fun a b => utf16Le a.1 b.1).flatMap fun (role, sels) => checkGroup role sels
  | _ => ["selectors: malformed input"]

/-- A selector against a key, as `selects` in index.html. Only called after the
selector list validated, so `op` is a non-empty string or absent. -/
def selectorSelects (sel : Json) (k : KeyInfo) (effect : GrantEffect) : Bool :=
  let typ := jsonField? sel "type"
  let typeMatches := typ.any (fun v => v == .str "*" || v == .str k.resourceType)
  let classMatches :=
    (jsonField? sel "cls").any fun v => v == .str k.accessClass.wireName &&
      (!k.explicitGrantOnly || effect == .forbid)
  typeMatches && match jsonField? sel "op" with
    | some (.str o) => if o.isEmpty then classMatches else o == k.operation
    | some _ => false
    | none => classMatches

/-- The keys one role's selectors hold in an interpretation. An invalid selector
list holds nothing. -/
def roleHeld (selectors : Json) (d : Descriptor) : List String :=
  if !(checkRoleSelectors d (.mkObj [("grant[0]", selectors)]) false).isEmpty then []
  else (d.keyInfos.filterMap fun (name, info) =>
    if selectors.getArr?.toOption.any (fun xs => xs.any (selectorSelects · info .permit)) then some name else none)

structure RoleCapability where
  gained : List String
  lost : List String

def roleCapability (selectors : Json) (oldD newD : Descriptor) : RoleCapability :=
  let before := roleHeld selectors oldD
  let after := roleHeld selectors newD
  { gained := (after.filter fun k => !before.contains k).mergeSort utf16Le
    lost := (before.filter fun k => !after.contains k).mergeSort utf16Le }

end Authz
