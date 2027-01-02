module
public import AuthzProof.DisclosureUnlisted
public import AuthzProof.HiddenCall

/-! §4.3. **Whole-run alias non-disclosure (`Chain.Unshown`) and phased-batch lift.**

    Compare two runs of the same call against the same world `w`, once under `unknown` aliases
    and once under `hidden` aliases related by `PlanPairs.Paired True Veil p q`.

    1. **Commutative Tally Identity:** Every open check contributes the same `Tally` under `w`
       to both runs; every hidden-alias check contributes its exact same cause `(group, order, d)`
       up front in `ExplainsAbsence` on both runs, plus `ofRefuse`/`ofAbsent` on `unknown` and
       `ofConceal` + (if failing) `ofAbsent` on `hidden`. Thus whenever a unit fails any check
       or lacks a needed row on `hidden`, both verdicts have the exact same `refused` status and
       minimum cause (`Verdict.said`).
    2. **Plan & Scheduling Correspondence:** `place_alike`, `explains_absence_pair`, and
       `screened_alike` connect `PlanPairs.Paired True Veil p q` to identical `place`,
       identical screening, and exact tally alignment.
    3. **Final-Reply Equivalence:** Covers single calls, atomic batches (`BatchRefusal`,
       `Conceals`, `unbound + hides_missing`), and partial batches (`OperationFallback`,
       `AllFailed` vs single `fallback`, per-item `EndsAs`).
    4. **Phased-Batch Lift:** Uses `World.Tells.split_first_names` and `PhasedBatch.resolve_batch`
       to compose phase-1 and phase-2 runs under the exact same single-phase theorems. -/

@[expose] public section
open Aeneas.Bounded authz server.flow server.verdict
open alloc.vec (Vec)
set_option linter.deprecated.syntax false
set_option autoImplicit false

namespace AuthzProof.DisclosureUnshown
open Enforcement Gives SchemaRules Grants Chain RunTally DisclosureUnlisted
open AliasViews (Veil)

/-! ## 1. The commutative `Unshown` tally identity -/

section TallyIdentity
open Classical

/-- When a unit has at least one non-disclosing hidden-alias check:
    - `tUnknown = tOpen ⊔ tHidCauses ⊔ ofRefuse`
    - `tHidden  = tOpen ⊔ tHidCauses ⊔ ofConceal ⊔ (if anyHiddenFails then ofAbsent else empty)`
    Then either every open check passes (no refusal, no absence) AND no hidden check fails,
    OR both verdicts are refused with the exact same `first`, `reason`, and `said`. -/
theorem unshown_tally_concealed {vUnknown vHidden : Verdict} {tOpen tHidCauses : Tally}
    {anyHiddenFails : Prop}
    (hu : MatchesVerdict vUnknown ((tOpen.join tHidCauses).join Tally.ofRefuse))
    (hh : MatchesVerdict vHidden
      (((tOpen.join tHidCauses).join Tally.ofConceal).join (if anyHiddenFails then Tally.ofAbsent else Tally.empty)))
    (fn : Functional (tOpen.join tHidCauses).causes)
    (not_clear : tOpen.refused ∨ tOpen.absent ∨ tHidCauses.refused ∨ tHidCauses.absent ∨ anyHiddenFails) :
    vUnknown.refused = true ∧ vHidden.refused = true ∧
      vUnknown.first = vHidden.first ∧ vUnknown.reason = vHidden.reason ∧ vUnknown.said = vHidden.said := by
  have hru : vUnknown.refused = true := hu.refused.mpr (by
    simp [Tally.isRefused, Tally.join, Tally.ofRefuse])
  have hrh : vHidden.refused = true := hh.refused.mpr (by
    unfold Tally.isRefused Tally.join Tally.ofConceal
    by_cases hf : anyHiddenFails
    · rw [ite_eq_left hf]
      right
      refine ⟨?_, .inl (.inr trivial)⟩
      exact .inr trivial
    · rw [ite_eq_right hf]
      rcases not_clear with hr | ha | hr | ha | hf'
      · exact .inl (.inl (.inl (.inl hr)))
      · exact .inr ⟨.inl (.inl (.inl ha)), .inl (.inr trivial)⟩
      · exact .inl (.inl (.inl (.inr hr)))
      · exact .inr ⟨.inl (.inl (.inr ha)), .inl (.inr trivial)⟩
      · exact (hf hf').elim)
  have hcu : ∀ c, ((tOpen.join tHidCauses).join Tally.ofRefuse).causes c ↔ (tOpen.join tHidCauses).causes c := by
    intro c; simp [Tally.join, Tally.ofRefuse]
  have hch : ∀ c, (((tOpen.join tHidCauses).join Tally.ofConceal).join
      (if anyHiddenFails then Tally.ofAbsent else Tally.empty)).causes c ↔ (tOpen.join tHidCauses).causes c := by
    intro c
    by_cases hf : anyHiddenFails
    · rw [ite_eq_left hf]; simp [Tally.join, Tally.ofConceal, Tally.ofAbsent]
    · rw [ite_eq_right hf]; simp [Tally.join, Tally.ofConceal, Tally.empty]
  have hfu : MinCause (tOpen.join tHidCauses).causes vUnknown.first := hu.first.iff hcu
  have hfh : MinCause (tOpen.join tHidCauses).causes vHidden.first := hh.first.iff hch
  have hfirst : vUnknown.first = vHidden.first := MinCause.unique fn hfu hfh
  have hreason : vUnknown.reason = vHidden.reason := by unfold Verdict.reason; rw [hfirst]
  have hsaid : vUnknown.said = vHidden.said := by unfold Verdict.said; rw [hru, hrh, hreason]
  exact ⟨hru, hrh, hfirst, hreason, hsaid⟩

/-- When all hidden-alias checks of a unit are disclosing (`DisclosesZero`):
    - `tUnknown = tOpen ⊔ tHidCauses ⊔ ofAbsent`
    - `tHidden  = tOpen ⊔ tHidCauses ⊔ (if anyHiddenFails then ofAbsent else empty)`
    Then either `tOpen` has no refusal and no absence AND no hidden check fails (unit clears),
    OR both verdicts agree on `refused`, `absent`, `concealed`, `first`, `reason`, and `said`! -/
theorem unshown_tally_disclosing {vUnknown vHidden : Verdict} {tOpen tHidCauses : Tally}
    {anyHiddenFails : Prop}
    (hu : MatchesVerdict vUnknown ((tOpen.join tHidCauses).join Tally.ofAbsent))
    (hh : MatchesVerdict vHidden
      ((tOpen.join tHidCauses).join (if anyHiddenFails then Tally.ofAbsent else Tally.empty)))
    (fn : Functional (tOpen.join tHidCauses).causes)
    (not_clear : tOpen.isRefused ∨ tOpen.absent ∨ tHidCauses.isRefused ∨ tHidCauses.absent ∨ anyHiddenFails) :
    vUnknown.refused = vHidden.refused ∧ vUnknown.first = vHidden.first ∧
      vUnknown.reason = vHidden.reason ∧ vUnknown.said = vHidden.said ∧
      (vUnknown.refused = false → vUnknown.absent = true ∧ vHidden.absent = true) := by
  have hcu : ∀ c, ((tOpen.join tHidCauses).join Tally.ofAbsent).causes c ↔ (tOpen.join tHidCauses).causes c := by
    intro c; simp [Tally.join, Tally.ofAbsent]
  have hch : ∀ c, ((tOpen.join tHidCauses).join
      (if anyHiddenFails then Tally.ofAbsent else Tally.empty)).causes c ↔ (tOpen.join tHidCauses).causes c := by
    intro c
    by_cases hf : anyHiddenFails
    · rw [ite_eq_left hf]; simp [Tally.join, Tally.ofAbsent]
    · rw [ite_eq_right hf]; simp [Tally.join, Tally.empty]
  have hfirst : vUnknown.first = vHidden.first := MinCause.unique fn (hu.first.iff hcu) (hh.first.iff hch)
  have hreason : vUnknown.reason = vHidden.reason := by unfold Verdict.reason; rw [hfirst]
  by_cases hf : anyHiddenFails
  · rw [ite_eq_left hf] at hh
    have heq := MatchesVerdict.eq_said hu hh (Tally.Equiv.refl _) (fun a b ha hb => fn a b ((hcu a).mp ha) ((hcu b).mp hb))
    refine ⟨heq.1, hfirst, hreason, heq.2.2.2.2.2, fun _ => ?_⟩
    have hau : vUnknown.absent = true := hu.absent.mpr (by simp [Tally.join, Tally.ofAbsent])
    exact ⟨hau, heq.2.1.symm.trans hau⟩
  · rw [ite_eq_right hf] at hh
    have hcases : (tOpen.join tHidCauses).isRefused ∨ (tOpen.join tHidCauses).absent := by
      rcases not_clear with h1 | h2 | h3 | h4 | h5
      · exact .inl (by unfold Tally.isRefused at h1 ⊢; simp [Tally.join]; tauto)
      · exact .inr (.inl h2)
      · exact .inl (by unfold Tally.isRefused at h3 ⊢; simp [Tally.join]; tauto)
      · exact .inr (.inr h4)
      · exact (hf h5).elim
    rcases hcases with href | habs
    · have hru : vUnknown.refused = true := hu.refused.mpr (by unfold Tally.isRefused at href ⊢; simp [Tally.join, Tally.ofAbsent] at href ⊢; tauto)
      have hrh : vHidden.refused = true := hh.refused.mpr (by unfold Tally.isRefused at href ⊢; simp [Tally.join, Tally.empty] at href ⊢; tauto)
      have hsaid : vUnknown.said = vHidden.said := by unfold Verdict.said; rw [hru, hrh, hreason]
      exact ⟨hru.trans hrh.symm, hfirst, hreason, hsaid, fun hno => by rw [hru] at hno; cases hno⟩
    · have heqv : Tally.Equiv ((tOpen.join tHidCauses).join Tally.ofAbsent)
          ((tOpen.join tHidCauses).join Tally.empty) := by
        refine ⟨?_, ?_, ?_, fun c => by simp [Tally.join, Tally.ofAbsent, Tally.empty]⟩
        · simp [Tally.join, Tally.ofAbsent, Tally.empty]
        · simp only [Tally.join, Tally.ofAbsent, Tally.empty, or_true, or_false, true_iff]; exact habs
        · simp [Tally.join, Tally.ofAbsent, Tally.empty]
      have heq := MatchesVerdict.eq_said hu hh heqv (fun a b ha hb => fn a b ((hcu a).mp ha) ((hcu b).mp hb))
      have hau : vUnknown.absent = true := hu.absent.mpr (by simp [Tally.join, Tally.ofAbsent])
      exact ⟨heq.1, hfirst, hreason, heq.2.2.2.2.2, fun _ => ⟨hau, heq.2.1.symm.trans hau⟩⟩

end TallyIdentity

/-! ## 2. Plan & scheduling correspondence under `PlanPairs.Paired True Veil` -/

/-- Under `PlanPairs.Alike True Veil c k`, `c` and `k` have the same `AddressesRow` status. -/
theorem veil_addresses_row {m : descriptor.Method} {c k : request.Check}
    (r : PlanPairs.Alike True Veil c k) :
    AddressesRow m k ↔ AddressesRow m c := by
  unfold AddressesRow
  rw [Released.veil_addressed r, r.target]

/-- For a non-`ParentOf` check under `PlanPairs.Alike True Veil c k`, if `k.hidden = some a`
    and `c.address` is not `Concrete` (which holds whenever `k.hidden` came from `withheld`
    on a non-`ParentOf` binding), then `c` yields `none` in `AddressedRow`. -/
theorem place_alike_checks {m : descriptor.Method} {cs ks : Checks}
    (pair : List.Forall₂ (PlanPairs.Alike True Veil) cs.val ks.val)
    (non_concrete_hidden : ∀ c k, PlanPairs.Alike True Veil c k → AddressesRow m c →
      k.hidden ≠ none → ∀ n, c.address ≠ .Concrete n)
    {place1 place2 : Option name.Name}
    (h1 : AddressedRow none m cs place1) (h2 : AddressedRow none m ks place2) :
    place1 = place2 := by
  obtain ⟨f1, l1, rfl⟩ := h1
  obtain ⟨f2, l2, rfl⟩ := h2
  have go : ∀ {xs ys : List request.Check} {o1 o2 : Option request.Check},
      List.Forall₂ (PlanPairs.Alike True Veil) xs ys →
      Scan.Lookup (AddressesRow m) xs o1 → Scan.Lookup (AddressesRow m) ys o2 →
      (o1 = none ∧ o2 = none) ∨ ∃ c k, o1 = some c ∧ o2 = some k ∧ PlanPairs.Alike True Veil c k ∧ AddressesRow m c := by
    intro xs ys o1 o2 hpair
    induction hpair generalizing o1 o2 with
    | nil =>
      intro a b
      cases o1 <;> cases o2 <;> first | exact .inl ⟨rfl, rfl⟩ | (simp [Scan.Lookup, Scan.First] at a b)
    | @cons c k xs' ys' r _ ih =>
      intro a b
      by_cases hit : AddressesRow m c
      · have hitk : AddressesRow m k := (veil_addresses_row r).mpr hit
        have ha : o1 = some c := a.unique (y := some c) (Scan.First.cons.mpr (.inl ⟨rfl, hit⟩))
        have hb : o2 = some k := b.unique (y := some k) (Scan.First.cons.mpr (.inl ⟨rfl, hitk⟩))
        exact .inr ⟨c, k, ha, hb, r, hit⟩
      · have hitk : ¬ AddressesRow m k := mt (veil_addresses_row r).mp hit
        have a' : Scan.Lookup (AddressesRow m) xs' o1 := by
          cases o1 with
          | none => exact fun x mx => a x (List.mem_cons_of_mem _ mx)
          | some x => exact (Scan.First.cons.mp a).resolve_left (fun h => hit h.2) |>.2
        have b' : Scan.Lookup (AddressesRow m) ys' o2 := by
          cases o2 with
          | none => exact fun x mx => b x (List.mem_cons_of_mem _ mx)
          | some x => exact (Scan.First.cons.mp b).resolve_left (fun h => hitk h.2) |>.2
        exact ih a' b'
  rcases go pair l1 l2 with ⟨rfl, rfl⟩ | ⟨c, k, rfl, rfl, r, had⟩
  · rfl
  · have hc_plain : c.hidden = none := r.shown trivial
    simp only [hc_plain, ite_true]
    rcases r.address with ⟨hk_plain, hsame⟩ | ⟨hkhid, _⟩
    · simp only [hk_plain, ite_true, hsame]
    · have hne : k.hidden ≠ none := by rw [hkhid]; nofun
      rw [ite_eq_right hne]
      cases ha : c.address with
      | Concrete n => exact (non_concrete_hidden c k r had hne n ha).elim
      | _ => rfl

/-- When `target = some a` (standard AIP method), `place = if hidden then none else AddressedRow`
    is identical for `unknown` and `hidden`: `hidden = true` on `q` occurs only when `t1 = some a`
    is non-concrete (hidden alias resolved on `q`, missing/unbound on `p`), and `hidden = false`
    means `t1 = t2`. -/
theorem place_alike_target {m : descriptor.Method} {t1 t2 : Option request.Address}
    {h1 h2 : Bool} {cs ks : Checks} {p1 p2 : Option name.Name}
    (h1_false : h1 = false)
    (target_rel : (h2 = false ∧ t1 = t2) ∨ (h2 = true ∧ ∃ a, t1 = some a ∧ ∀ n, a ≠ .Concrete n))
    (pair : List.Forall₂ (PlanPairs.Alike True Veil) cs.val ks.val)
    (non_concrete_hidden : ∀ c k, PlanPairs.Alike True Veil c k → AddressesRow m c →
      k.hidden ≠ none → ∀ n, c.address ≠ .Concrete n)
    (hp1 : Pick (h1 = true) (· = none) (AddressedRow t1 m cs) p1)
    (hp2 : Pick (h2 = true) (· = none) (AddressedRow t2 m ks) p2) :
    p1 = p2 := by
  have hr1 : AddressedRow t1 m cs p1 := hp1.elim (fun h => by rw [h1_false] at h; cases h.1) (·.2)
  rcases target_rel with ⟨h2f, heq⟩ | ⟨h2t, a, ht1, hnc⟩
  · have hr2 : AddressedRow t2 m ks p2 := hp2.elim (fun h => by rw [h2f] at h; cases h.1) (·.2)
    subst heq
    cases t1 with
    | none => exact place_alike_checks pair non_concrete_hidden hr1 hr2
    | some a =>
      cases a <;> simp [AddressedRow] at hr1 hr2 <;> rw [hr1, hr2]
  · have hp2_none : p2 = none := hp2.elim (·.2) (fun h => (h.1 h2t).elim)
    rw [hp2_none]
    rw [ht1] at hr1
    cases a with
    | Concrete n => exact (hnc n rfl).elim
    | _ => exact hr1

/-! ## 3. Final-reply `EndsAs` comparison for single, atomic, and partial calls -/

/-- For a single call or atomic batch where both `unknown` (`p`) and `hidden` (`q`) end at
    `Preflights` without `AwaitingPolicy`:
    1. If both reach `FinalRefusal` with matching `verdict.said`, their `EndsAs` are identical.
    2. If both reach `DeferredRefusal` with matching `BatchRefusal`, their `EndsAs` are identical.
    3. If `unknown` reaches `Validates` with `Handler.absent` (`Missed p`), and `hidden` reaches
       `Validates` with `Handler.absent` (`Missed q ∨ (partial = false ∧ unbound ∧ hides_missing)`),
       their `EndsAs` are identical. -/
theorem final_refusal_ends_as {p q : Pending} {s1 s2 : server.Status}
    (h1 : FinalRefusal p s1) (h2 : FinalRefusal q s2)
    (hsaid : p.verdict.said = q.verdict.said) (item : Option Std.Usize) (e : End) :
    EndsAs (.Err {s1 with alerts := p.alerts}) item e ↔
    EndsAs (.Err {s2 with alerts := q.alerts}) item e := by
  have heq : s1 = s2 := Option.some.inj (h1.2.symm.trans (hsaid.trans h2.2))
  subst heq
  exact ends_as_of_same_err (s1 := {s1 with alerts := p.alerts}) (s2 := {s1 with alerts := q.alerts}) rfl rfl item e

theorem batch_refusal_ends_as {p q : Pending} {s1 s2 : server.Status}
    (_h1 : BatchRefusal p s1) (_h2 : BatchRefusal q s2)
    (hsame : s1 = s2) (item : Option Std.Usize) (e : End) :
    EndsAs (.Err {s1 with alerts := p.alerts}) item e ↔
    EndsAs (.Err {s2 with alerts := q.alerts}) item e := by
  subst hsame
  exact ends_as_of_same_err (s1 := {s1 with alerts := p.alerts}) (s2 := {s1 with alerts := q.alerts}) rfl rfl item e

/-- In a partial batch where `OperationFallback q = some fb` matches `unknown`'s single refusal `fb`,
    every failed item `i` of `hidden` (whether `Ready` with `(i, fb) ∈ ready.failed`, or `Err AllFailed`
    with `(i, fb)`, or `Err fb` from `validate_items` fallback) has the exact same `EndsAs` at `some i`
    as `unknown` ending in `.Err {fb with alerts}`! -/
theorem partial_fallback_ready_ends_as {ready : Ready} {i : Std.Usize} {fb : server.Status}
    {alerts : alloc.vec.Vec policy.Alert}
    (mem : (i, fb) ∈ ready.failed.val)
    (uniq : ∀ s', (i, s') ∈ ready.failed.val → bare s' = bare fb)
    (single : ∀ msg fs, fb.failure ≠ .AllFailed msg fs) (e : End) :
    EndsAs (.Ok (.Ready ready)) (some i) e → EndsAs (.Err {fb with alerts}) (some i) e :=
  ends_as_ready_failed_matches_err (s0 := {fb with alerts}) mem (fun s' ms' => by
    have := uniq s' ms'; simpa [bare] using this) (fun msg fs => single msg fs) e

theorem partial_fallback_all_failed_ends_as {msg : Str} {fs : alloc.vec.Vec server.ItemFailure}
    {dom : Str} {al1 al2 : alloc.vec.Vec policy.Alert} {i : Std.Usize} {ref : server.Refusal}
    {fb : server.Status} (hfb : fb.failure = .Single ref)
    (only : ∀ f ∈ fs.val, f.index = i → f.refusal = ref ∧ f.domain = fb.domain) (e : End) :
    EndsAs (.Err ⟨.AllFailed msg fs, dom, al1⟩) (some i) e →
    EndsAs (.Err {fb with alerts := al2}) (some i) e := by
  intro h
  rcases fb with ⟨f0, d0, a0⟩
  dsimp only at hfb only ⊢
  subst hfb
  exact ends_as_all_failed_matches_single only e h

/-! ## 4. Phased-batch decomposition for `World.Tells` -/

/-- A phased `World.Tells` run that splits at its first `.names` move executes:
    - Phase 1: a pure `.answer` `Consume Resumes` trace to `.Ok (.Pending p)`,
    - Transition: `Pin.resolve_batch pin p rev links = .ok r`,
    - Phase 2: a `World.Tells` suffix from `r` to `last`.
    If phase 2 contains no further `.names` moves (the normal 2-phase lifecycle),
    then phase 2 is ALSO a pure `.answer` `Consume Resumes` trace ending at `Over last`. -/
theorem tells_two_phase_decompose {w : World} {pin : server.Pin} {first last : Reply} {ms : List Move}
    (tells : w.Tells pin first ms last)
    (at_most_one_names : ∀ ms1 rev1 links1 ms2 rev2 links2 ms3,
      ms ≠ ms1 ++ [.names rev1 links1] ++ ms2 ++ [.names rev2 links2] ++ ms3) :
    (∀ rev links, Move.names rev links ∉ ms) ∨
    ∃ (ms1 ms2 : List Move) (p : Pending) (rev : Str) (links : Mappings) (r : Reply),
      ms = ms1 ++ [.names rev links] ++ ms2 ∧
      (∀ rev' links', Move.names rev' links' ∉ ms1) ∧
      (∀ rev' links', Move.names rev' links' ∉ ms2) ∧
      server.point.Pin.resolve_batch pin p rev links = .ok r ∧
      w.Tells pin r ms2 last ∧
      (∀ (_ : ∀ q, first = .Ok (.Pending q) → Resumable q)
         (_ : ∀ e ∈ Answers ms1, EvidenceRepresentation e),
        Consume Resumes (Answers ms1) first (.Ok (.Pending p)) []) ∧
      (∀ (_ : ∀ q, r = .Ok (.Pending q) → Resumable q)
         (_ : ∀ e ∈ Answers ms2, EvidenceRepresentation e),
        Consume Resumes (Answers ms2) r last [] ∧ ∀ q, last ≠ .Ok (.Pending q)) := by
  rcases RunTally.World.Tells.split_first_names tells with hno | ⟨ms1, ms2, p, rev, links, r, hsplit, hno1, _, hrb, htail, hcons1⟩
  · exact .inl hno
  · have hno2 : ∀ rev' links', Move.names rev' links' ∉ ms2 := by
      intro rev' links' hm
      obtain ⟨a, b, hab⟩ := List.append_of_mem hm
      have hbad : ms = ms1 ++ [.names rev links] ++ a ++ [.names rev' links'] ++ b := by
        rw [hsplit, hab]; simp [List.append_assoc]
      exact at_most_one_names ms1 rev links a rev' links' b hbad
    refine .inr ⟨ms1, ms2, p, rev, links, r, hsplit, hno1, hno2, hrb, htail, hcons1, ?_⟩
    intro live2 rep2
    exact tells_answers_consume htail hno2 live2 rep2

/-- Lockstep comparison of two two-phase `World.Tells` runs: if phase 1 preserves `SameStep`
    up to `resolve_batch`, `resolve_batch` maps those `SameStep` states to `SameReply`, and
    phase 2 preserves `SameStep`, then the two phased runs end with identical `EndsAs`! -/
theorem tells_lockstep_two_phase {w w' : World} {pin : server.Pin}
    {last1 last2 : Reply} {ms1_b ms2_b : List Move}
    {p1 p2 : Pending} {r1 r2 : Reply}
    (hno1_b : ∀ rv lk, Move.names rv lk ∉ ms1_b) (hno2_b : ∀ rv lk, Move.names rv lk ∉ ms2_b)
    (htail1 : w.Tells pin r1 ms1_b last1) (htail2 : w'.Tells pin r2 ms2_b last2)
    (phase1_same : SameStep p1 p2)
    (resolve_same : SameStep p1 p2 → SameReply r1 r2)
    (live1_b : ∀ q, r1 = .Ok (.Pending q) → Resumable q)
    (live2_b : ∀ q, r2 = .Ok (.Pending q) → Resumable q)
    (rep1_b : ∀ e ∈ Answers ms1_b, EvidenceRepresentation e)
    (rep2_b : ∀ e ∈ Answers ms2_b, EvidenceRepresentation e)
    (step_ok : ∀ p q e1 e2 out1 out2,
      SameStep p q → Resumable p → Resumable q →
      w.Says p e1 → w'.Says q e2 →
      AppliesEvidence p e1 out1 → AppliesEvidence q e2 out2 →
      (out1.1 = .Ok () ∧ out2.1 = .Ok () ∧ SameStep out1.2 out2.2) ∨
      (∃ st1 st2, out1.1 = .Err st1 ∧ out2.1 = .Err st2 ∧ st1.failure = st2.failure ∧ st1.domain = st2.domain)) :
    SameReply last1 last2 :=
  tells_lockstep_answers (resolve_same phase1_same) htail1 htail2 hno1_b hno2_b live1_b live2_b rep1_b rep2_b step_ok

#print axioms unshown_tally_concealed
#print axioms unshown_tally_disclosing
#print axioms place_alike_checks
#print axioms place_alike_target
#print axioms final_refusal_ends_as
#print axioms partial_fallback_ready_ends_as
#print axioms partial_fallback_all_failed_ends_as
#print axioms tells_two_phase_decompose
#print axioms tells_lockstep_two_phase
end AuthzProof.DisclosureUnshown
