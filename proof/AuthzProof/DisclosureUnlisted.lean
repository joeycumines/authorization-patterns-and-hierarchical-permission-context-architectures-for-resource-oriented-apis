module
public import AuthzProof.RunTally
public import AuthzProof.HiddenRow

/-! §4.3. **Whole-run unseeable-row non-disclosure (`Chain.Unlisted`).**

    Compare two runs of the same call and aliases against two worlds `w` and `w'`
    that agree on named policy outcomes and differ only at rows `n` that are
    genuinely unseeable (`¬ Decision.Allows`, `¬ ReportsMissing`, `¬ DisclosesZero`)
    and sole in any matching wildcard range.

    Because both runs start from the exact same `Pending` state, every policy step
    preserves `SameStep` (identical verdicts, statuses, effects, missing flags,
    cursor, and parent-path set, differing at most in operator alerts and `selected`
    ordering). Therefore any unit that does not clear on `w` ends identically under
    `w` and `w'` — across single calls, atomic batches, partial batches, and
    two-phase batch authorization (`authorize_in_phases` + `resolve_batch`). -/

@[expose] public section
open Aeneas.Bounded authz server.flow server.verdict
open alloc.vec (Vec)
set_option linter.deprecated.syntax false
set_option autoImplicit false

namespace AuthzProof.DisclosureUnlisted
open Enforcement Gives SchemaRules Grants Chain RunTally

/-! ## 1. Unseeable rows and lockstep state equivalence -/

/-- A row `n` is genuinely unseeable to `pin` when the caller holds no passing grant on it
    (neither conditional nor established) and may not learn of its absence directly or via
    any wildcard range covering it. -/
structure UnseeableRow (pin : server.Pin) (n : name.Name) (row : server.Presence) : Prop where
  no_est : ∀ key, ¬ Decision.Established pin.authority.rules.val key n
  no_allow : ∀ key facts, row = .Member facts →
    ¬ Decision.Allows pin.authority.rules.val key n facts pin.server.errors pin.authority.subject pin.authority.revision
  named : ¬ Enforcement.ReportsMissing pin.server pin.authority.rules.val n
  ranged : ∀ key q, Hierarchy.Binds q n →
    ¬ Enforcement.DisclosesZero pin.server.store.catalog pin.authority.rules.val
      (Enforcement.Boundaries pin.server) pin.server.errors key (Enforcement.singleton q)

/-- Two worlds differ only at unseeable, sole rows that are absent in `w'`. -/
structure WorldDiff (pin : server.Pin) (plan : request.Plan) (w w' : World) : Prop where
  outcome : w.outcome = w'.outcome
  rows : ∀ n, w.rows n = w'.rows n ∨ (w'.rows n = .Absent ∧ UnseeableRow pin n (w.rows n) ∧ Sole w plan n)

/-- Two optional parent lists contain the exact same set of parent paths. -/
def SameParentSet : Option (alloc.vec.Vec name.Name) → Option (alloc.vec.Vec name.Name) → Prop
  | none, none => True
  | some a, some b => ∀ path : Str, (∃ x ∈ a.val, x.path = path) ↔ (∃ y ∈ b.val, y.path = path)
  | _, _ => False

theorem SameParentSet.refl (o : Option (alloc.vec.Vec name.Name)) : SameParentSet o o := by
  cases o <;> simp [SameParentSet]

theorem SameParentSet.under {a b : Option (alloc.vec.Vec name.Name)} (h : SameParentSet a b) (n : name.Name) :
    UnderSelectedParent a n ↔ UnderSelectedParent b n := by
  cases a <;> cases b <;> simp [SameParentSet, UnderSelectedParent] at h ⊢
  rename_i xs ys
  constructor
  · rintro ⟨x, mx, hsp⟩
    obtain ⟨y, my, heq⟩ := (h x.path).mp ⟨x, mx, rfl⟩
    exact ⟨y, my, heq.symm ▸ hsp⟩
  · rintro ⟨y, my, hsp⟩
    obtain ⟨x, mx, heq⟩ := (h y.path).mpr ⟨y, my, rfl⟩
    exact ⟨x, mx, heq ▸ hsp⟩

/-- Two `Pending` states are in lockstep when every field observable to authorization decisions
    and `EndsAs` is identical, allowing only operator `alerts`, parent-list order (`SameParentSet`),
    and `selected` list to vary. -/
structure SameStep (p q : Pending) : Prop where
  eq_core : q = {p with alerts := q.alerts, parents := q.parents, selected := q.selected}
  parents : SameParentSet p.parents q.parents

theorem SameStep.refl (p : Pending) : SameStep p p := ⟨rfl, .refl _⟩

theorem SameStep.symm {p q : Pending} (h : SameStep p q) : SameStep q p where
  eq_core := by rw [h.eq_core]
  parents := by
    cases hp : p.parents <;> cases hq : q.parents <;>
      have := h.parents <;> rw [hp, hq] at this <;> simp [SameParentSet] at this ⊢
    intro path; exact (this path).symm

theorem SameStep.with_alerts {p q : Pending} (h : SameStep p q) (a1 a2 : alloc.vec.Vec policy.Alert) :
    SameStep {p with alerts := a1} {q with alerts := a2} where
  eq_core := by rw [h.eq_core]
  parents := h.parents

theorem SameStep.with_cursor {p q : Pending} (h : SameStep p q) (i : Std.Usize) :
    SameStep {p with cursor := i} {q with cursor := i} where
  eq_core := by rw [h.eq_core]
  parents := h.parents

/-- Two canonical names with the same path are equal. -/
theorem canonical_eq_of_path {a b : name.Name} (ha : Canonical a) (hb : Canonical b)
    (hp : a.path = b.path) : a = b := by
  have hb_eq : a.path.bytes.val = b.path.bytes.val := by rw [hp]
  rcases ha with ⟨sa, pa⟩ | ⟨ba, spa⟩ <;> rcases hb with ⟨sb, pb⟩ | ⟨bb, spb⟩
  · exact NameParse.path_ext hb_eq (congrArg (List.map NameFields.octets) (sa.trans sb.symm))
  · have hbb : bb = [] := spb.2.2.2.2.2.1.symm.trans (hb_eq.symm.trans pa)
    have hseg := (NameParse.spells_iff_fields.mp spb).2.2.2.2.2 [] (by simp [hbb])
    exact (hseg.1 rfl).elim
  · have hba : ba = [] := spa.2.2.2.2.2.1.symm.trans (hb_eq.trans pb)
    have hseg := (NameParse.spells_iff_fields.mp spa).2.2.2.2.2 [] (by simp [hba])
    exact (hseg.1 rfl).elim
  · have hba : ba = bb := spa.2.2.2.2.2.1.symm.trans (hb_eq.trans spb.2.2.2.2.2.1)
    subst hba
    exact core.result.Result.Ok.inj (NameParse.Meaning.unique spa spb)

/-- `Preflights` is deterministic. -/
theorem preflights_unique {p : Pending} {a b : PreflightReply}
    (ha : Preflights p a) (hb : Preflights p b) : a = b := by
  obtain ⟨_, _, _, _, spec⟩ := preflight p
  exact ((spec a).mp ha).trans ((spec b).mp hb).symm

/-- `SameStep` preserves `Aligned`. -/
theorem SameStep.aligned {p q : Pending} (h : SameStep p q) (a : Aligned p) : Aligned q := by
  refine ⟨?_, ?_, ?_⟩ <;> (rw [h.eq_core]; first | exact a.1 | exact a.2 | exact a.3)

/-- `SameStep` preserves `VerdictOf`, `OperationFallback`, `Passes`, `Upserts`, `Spares`,
    `Skippable`, `NextCursor`, `Preflights`, and `ReleasedSlots`. -/
theorem SameStep.verdict_of {p q : Pending} (h : SameStep p q) (item : Option Std.Usize) :
    VerdictOf q item = VerdictOf p item := by
  rw [h.eq_core]; cases item <;> rfl

theorem SameStep.op_fallback {p q : Pending} (h : SameStep p q) :
    OperationFallback q = OperationFallback p := by
  rw [h.eq_core]; rfl

theorem SameStep.passes {p q : Pending} (h : SameStep p q) (key : Str) (row : server.Observation) :
    Enforcement.Passes q key row ↔ Enforcement.Passes p key row := by
  rw [h.eq_core]; rfl

theorem SameStep.skippable {p q : Pending} (h : SameStep p q) (t : Task) :
    Skippable q t ↔ Skippable p t := by
  rw [h.eq_core]; rfl

theorem SameStep.next_cursor {p q : Pending} (h : SameStep p q) (k i : Nat) :
    NextCursor q k i ↔ NextCursor p k i := by
  have ht : q.tasks = p.tasks := by rw [h.eq_core]
  constructor
  · intro nc
    exact ⟨nc.forward, fun j hj1 hj2 t hat => (h.skippable t).mp (nc.skipped j hj1 hj2 t (ht ▸ hat)),
      nc.stop.imp (fun ⟨t, hat, hns⟩ => ⟨t, ht ▸ hat, mt (h.skippable t).mpr hns⟩) (fun e => ht ▸ e)⟩
  · intro nc
    exact ⟨nc.forward, fun j hj1 hj2 t hat => (h.skippable t).mpr (nc.skipped j hj1 hj2 t (ht.symm ▸ hat)),
      nc.stop.imp (fun ⟨t, hat, hns⟩ => ⟨t, ht.symm ▸ hat, mt (h.skippable t).mp hns⟩) (fun e => ht.symm ▸ e)⟩

theorem SameStep.preflights {p q : Pending} (h : SameStep p q) (r : PreflightReply) :
    Preflights q r ↔ Preflights p r := by
  rw [h.eq_core]; rfl

/-- Two replies agree up to operator alerts and lockstep `Pending` states. -/
def SameReply : Reply → Reply → Prop
  | .Err s1, .Err s2 => s1.failure = s2.failure ∧ s1.domain = s2.domain
  | .Ok (.Ready r1), .Ok (.Ready r2) => r1.effects = r2.effects ∧ r1.failed = r2.failed
  | .Ok (.Pending p), .Ok (.Pending q) => SameStep p q
  | _, _ => False

theorem SameReply.ends_as {r1 r2 : Reply} (h : SameReply r1 r2) (item : Option Std.Usize) (e : End) :
    EndsAs r1 item e ↔ EndsAs r2 item e := by
  cases r1 with
  | Err s1 =>
    cases r2 with
    | Err s2 => exact ends_as_of_same_err h.1 h.2 item e
    | Ok _ => simp [SameReply] at h
  | Ok st1 =>
    cases r2 with
    | Err _ => simp [SameReply] at h
    | Ok st2 =>
      cases st1 with
      | Pending _ =>
        cases st2 with
        | Pending _ => simp [EndsAs]
        | Ready _ => simp [SameReply] at h
      | Ready r1 =>
        cases st2 with
        | Pending _ => simp [SameReply] at h
        | Ready r2 =>
          rcases h with ⟨heff, hfail⟩
          cases item with
          | none => simp [EndsAs, heff]
          | some i =>
            have heff_of : Ready.effect_of r1 i = Ready.effect_of r2 i := by
              unfold Ready.effect_of
              rw [heff, hfail]
            simp [EndsAs, hfail, heff_of]

/-- `Advances` preserves `SameStep` -> `SameReply`. -/
theorem advances_same_step {p q : Pending} (h : SameStep p q) {r1 r2 : Reply}
    (a1 : Advances p r1) (a2 : Advances q r2) : SameReply r1 r2 := by
  obtain ⟨i1, nc1, rest1⟩ := a1
  obtain ⟨i2, nc2, rest2⟩ := a2
  have hcur : q.cursor = p.cursor := by rw [h.eq_core]
  rw [hcur, h.next_cursor] at nc2
  have hi : i1 = i2 := UScalar.val_inj (nc1.unique nc2)
  subst hi
  have h12 : SameStep {p with cursor := i1} {q with cursor := i1} := h.with_cursor i1
  have hpre : ∀ out, Preflights {q with cursor := i1} out ↔ Preflights {p with cursor := i1} out :=
    fun out => h12.preflights out
  have htasks : q.tasks = p.tasks := by rw [h.eq_core]
  cases r1 with
  | Err e1 =>
    obtain ⟨s1, pre1, rfl⟩ := rest1
    cases r2 with
    | Err e2 =>
      obtain ⟨s2, pre2, rfl⟩ := rest2
      have heq := preflights_unique pre1 ((hpre _).mp pre2)
      cases heq
      exact ⟨rfl, rfl⟩
    | Ok step2 =>
      cases step2 with
      | Pending _ =>
        have heq := preflights_unique pre1 ((hpre _).mp rest2.1)
        cases heq
      | Ready _ =>
        have heq := preflights_unique pre1 ((hpre _).mp rest2.1)
        cases heq
  | Ok step1 =>
    cases step1 with
    | Pending n1 =>
      obtain ⟨pre1, lt1, rfl⟩ := rest1
      cases r2 with
      | Err e2 =>
        obtain ⟨s2, pre2, _⟩ := rest2
        cases preflights_unique pre1 ((hpre _).mp pre2)
      | Ok step2 =>
        cases step2 with
        | Pending n2 =>
          obtain ⟨_, _, rfl⟩ := rest2
          exact h12
        | Ready _ =>
          obtain ⟨_, ge2, _⟩ := rest2
          rw [htasks] at ge2
          omega
    | Ready d1 =>
      obtain ⟨pre1, ge1, rel1⟩ := rest1
      cases r2 with
      | Err e2 =>
        obtain ⟨s2, pre2, _⟩ := rest2
        cases preflights_unique pre1 ((hpre _).mp pre2)
      | Ok step2 =>
        cases step2 with
        | Pending _ =>
          obtain ⟨_, lt2, _⟩ := rest2
          rw [htasks] at lt2
          omega
        | Ready d2 =>
          obtain ⟨_, _, rel2⟩ := rest2
          have hno : NoEffects q = NoEffects p := by rw [h.eq_core]; rfl
          have hst : q.statuses = p.statuses := by rw [h.eq_core]
          have heff : q.effects = p.effects := by rw [h.eq_core]
          have slots2 : ReleasedSlots (NoEffects p) p.statuses.val 0 p.effects.val d2.effects.val d2.failed.val := by
            rw [← hno, ← hst, ← heff]; exact rel2.2.2.2
          obtain ⟨he, hf⟩ := rel1.2.2.2.unique slots2
          exact ⟨Slice.val_inj he, Slice.val_inj hf⟩

/-! ## 2. Transport of `Pending` updates and `Lacks` idempotence -/

theorem SameStep.shown {p q : Pending} (h : SameStep p q) (i : Std.Usize) :
    SameStep (Shown p i) (Shown q i) := by
  have hpart : q.partial = p.partial := by rw [h.eq_core]
  have hsaid : (VerdictOf q (some i)).said = (VerdictOf p (some i)).said := by rw [h.verdict_of]
  have hfb : OperationFallback q = OperationFallback p := h.op_fallback
  unfold Shown
  rw [hpart, hsaid, hfb]
  cases p.partial with
  | false => exact h
  | true =>
    cases (VerdictOf p (some i)).said with
    | none => exact h
    | some d => exact ⟨by rw [h.eq_core], h.parents⟩

theorem SameStep.with_verdict {p q : Pending} (h : SameStep p q) (v : Verdict) (item : Option Std.Usize) :
    SameStep (WithVerdict p v item) (WithVerdict q v item) := by
  cases item with
  | none => exact ⟨by unfold WithVerdict; rw [h.eq_core], h.parents⟩
  | some i => exact (⟨by rw [h.eq_core], h.parents⟩ : SameStep {p with verdicts := p.verdicts.set i v} {q with verdicts := q.verdicts.set i v}).shown i

theorem SameStep.deferring {p q : Pending} (h : SameStep p q) (item : Option Std.Usize) :
    SameStep (Deferring p item) (Deferring q item) := by
  cases item with
  | none => exact h
  | some i =>
    have hpart : q.partial = p.partial := by rw [h.eq_core]
    unfold Deferring
    dsimp only
    rw [hpart]
    cases p.partial with
    | true => exact h
    | false =>
      refine ⟨?_, h.parents⟩
      conv_lhs => rw [h.eq_core]
      rfl

theorem SameStep.explained {p q : Pending} (h : SameStep p q) (item group order denial) :
    SameStep (Explained p item group order denial) (Explained q item group order denial) := by
  unfold Explained; rw [h.verdict_of]; exact h.with_verdict ..

theorem SameStep.refuse_now {p q : Pending} (h : SameStep p q) (item) :
    SameStep (RefuseNow p item) (RefuseNow q item) := by
  unfold RefuseNow; rw [h.verdict_of]; exact (h.deferring item).with_verdict ..

theorem SameStep.decided {p q : Pending} (h : SameStep p q) (v item) :
    SameStep (Decided p v item) (Decided q v item) := by
  unfold Decided
  cases v.refused with
  | true => exact (h.deferring item).with_verdict ..
  | false => exact h.with_verdict ..

theorem SameStep.lacks {p q p' q' : Pending} (h : SameStep p q) {item addressed}
    (hp : Lacks p item addressed p') (hq : Lacks q item addressed q') : SameStep p' q' := by
  have hm : SameStep (MissNow p item) (MissNow q item) := by
    unfold MissNow; rw [h.verdict_of]; exact h.decided ..
  unfold Lacks at hp hq
  generalize MissNow p item = pm at hp hm
  generalize MissNow q item = qm at hq hm
  cases item with
  | none =>
    have hsp : Spares qm ↔ Spares pm := by rw [hm.eq_core]; rfl
    rcases hp with ⟨c1, rfl⟩ | ⟨c1, rfl⟩ <;> rcases hq with ⟨c2, rfl⟩ | ⟨c2, rfl⟩
    · exact hm
    · exact (c2 ⟨c1.1, hsp.mpr c1.2⟩).elim
    · exact (c1 ⟨c2.1, hsp.mp c2.2⟩).elim
    · exact ⟨by rw [hm.eq_core], hm.parents⟩
  | some i =>
    unfold AbsentAt AbsentItem at hp hq
    rw [hm.op_fallback] at hq
    cases hfb : OperationFallback pm with
    | some fb =>
      rw [hfb] at hp hq; subst hp; subst hq
      exact ⟨by rw [hm.eq_core], hm.parents⟩
    | none =>
      rw [hfb] at hp hq
      have hv : VerdictOf qm (some i) = VerdictOf pm (some i) := hm.verdict_of (some i)
      have hdom : qm.domain = pm.domain := by rw [hm.eq_core]
      have hst : qm.statuses = pm.statuses := by rw [hm.eq_core]
      rcases hp with ⟨c1, rfl⟩ | ⟨c1, hp⟩ <;> rcases hq with ⟨c2, rfl⟩ | ⟨c2, hq⟩
      · exact ⟨by rw [hm.eq_core], hm.parents⟩
      · exact (c2 ⟨c1.1, hv.symm ▸ c1.2⟩).elim
      · exact (c1 ⟨c2.1, hv ▸ c2.2⟩).elim
      · unfold AbsentSlot at hp hq
        rw [hst, hdom] at hq
        rcases hp with ⟨d1, rfl⟩ | ⟨d1, rfl⟩ <;> rcases hq with ⟨d2, rfl⟩ | ⟨d2, rfl⟩
        · exact hm
        · exact (d2 d1).elim
        · exact (d1 d2).elim
        · exact ⟨by rw [hm.eq_core], hm.parents⟩

theorem SameStep.loses {p q p' q' : Pending} (h : SameStep p q) {item addressed}
    (hp : Loses p item addressed p') (hq : Loses q item addressed q') : SameStep p' q' := by
  have hu : Undisclosed (VerdictOf q item) ↔ Undisclosed (VerdictOf p item) := by rw [h.verdict_of]
  rcases hp with ⟨c1, rfl⟩ | ⟨c1, hp⟩ <;> rcases hq with ⟨c2, rfl⟩ | ⟨c2, hq⟩
  · exact h.refuse_now item
  · exact (c2 ⟨c1.1, hu.mpr c1.2⟩).elim
  · exact (c1 ⟨c2.1, hu.mp c2.2⟩).elim
  · exact h.lacks hp hq

theorem SameStep.observes_need_eq {p q p' q' : Pending} (h : SameStep p q)
    {row1 row2 : server.Observation} {n : Need}
    (hpass : Enforcement.Passes p n.key row1 ↔ Enforcement.Passes q n.key row2)
    (habs : AbsentRow row1 = AbsentRow row2)
    (hp : ObservesNeed row1 (AbsentRow row1) n p p')
    (hq : ObservesNeed row2 (AbsentRow row2) n q q') : SameStep p' q' := by
  have hstop : Stopped q n.item ↔ Stopped p n.item := by unfold Stopped; rw [h.verdict_of]
  have hmay : MayLose q n ↔ MayLose p n := by unfold MayLose Upserts; rw [h.eq_core]
  rcases hp with ⟨hs1, hp⟩ | ⟨hs1, hp⟩ <;> rcases hq with ⟨hs2, hq⟩ | ⟨hs2, hq⟩
  · rcases hp with ⟨⟨ha1, hn1⟩, hp⟩ | ⟨c1, rfl⟩ <;> rcases hq with ⟨⟨ha2, hn2⟩, hq⟩ | ⟨c2, rfl⟩
    · exact h.lacks hp hq
    · exact (c2 ⟨habs ▸ ha1, mt hstop.mp hn1⟩).elim
    · exact (c1 ⟨habs.symm ▸ ha2, mt hstop.mpr hn2⟩).elim
    · exact h
  · exact (hs2 hs1).elim
  · exact (hs1 hs2).elim
  · rcases hp with ⟨gp1, rfl⟩ | ⟨gp1, hp⟩ <;> rcases hq with ⟨gp2, rfl⟩ | ⟨gp2, hq⟩
    · exact h
    · exact (gp2 (hpass.mp gp1)).elim
    · exact (gp1 (hpass.mpr gp2)).elim
    · rcases hp with ⟨hh1, hp⟩ | ⟨hh1, hp⟩ <;> rcases hq with ⟨hh2, hq⟩ | ⟨hh2, hq⟩
      · exact h.loses hp hq
      · exact (hh2 hh1).elim
      · exact (hh1 hh2).elim
      · rcases hp with ⟨⟨ha1, hm1⟩, hp⟩ | ⟨c1, rfl⟩ <;> rcases hq with ⟨⟨ha2, hm2⟩, hq⟩ | ⟨c2, rfl⟩
        · have hk : SameStep (Kept p n) (Kept q n) := by
            unfold Kept; split
            · exact h.explained ..
            · exact h
          rcases hp with ⟨hw1, rfl⟩ | ⟨hw1, hp⟩ <;> rcases hq with ⟨hw2, rfl⟩ | ⟨hw2, hq⟩
          · exact hk
          · exact (hw2 hw1).elim
          · exact (hw1 hw2).elim
          · exact hk.loses hp hq
        · exact (c2 ⟨habs ▸ ha1, hmay.mpr hm1⟩).elim
        · exact (c1 ⟨habs.symm ▸ ha2, hmay.mp hm2⟩).elim
        · unfold Denies Noted
          split
          · unfold ConcealNow
            have hn := h.explained n.item n.group n.order n.denial
            rw [hn.verdict_of]; exact hn.decided ..
          · exact (h.explained n.item n.group n.order n.denial).refuse_now n.item

/-- For a non-`Subject` need that fails on both rows and has `disclose = false`, `ObservesNeed`
    preserves `SameStep` even when `AbsentRow row1 ≠ AbsentRow row2`. -/
theorem SameStep.observes_need_unseeable {p q p' q' : Pending} (h : SameStep p q)
    {row1 row2 : server.Observation} {n : Need}
    (non_subj : n.role ≠ .Subject) (no_disc : n.disclose = false)
    (fail1 : ¬ Enforcement.Passes p n.key row1) (fail2 : ¬ Enforcement.Passes q n.key row2)
    (hp : ObservesNeed row1 (AbsentRow row1) n p p')
    (hq : ObservesNeed row2 (AbsentRow row2) n q q') : SameStep p' q' := by
  have hj1 := hp.judges non_subj
  have hj2 := hq.judges non_subj
  have nomay1 : ¬ (AbsentRow row1 = true ∧ MayLose p n) := fun ⟨_, hd, _⟩ => by rw [no_disc] at hd; cases hd
  have nomay2 : ¬ (AbsentRow row2 = true ∧ MayLose q n) := fun ⟨_, hd, _⟩ => by rw [no_disc] at hd; cases hd
  rcases hj1 with ⟨gp1, _⟩ | ⟨_, hj1⟩
  · exact (fail1 gp1).elim
  rcases hj2 with ⟨gp2, _⟩ | ⟨_, hj2⟩
  · exact (fail2 gp2).elim
  rcases hj1 with ⟨hh1, hp'⟩ | ⟨hh1, hj1⟩ <;> rcases hj2 with ⟨hh2, hq'⟩ | ⟨hh2, hj2⟩
  · exact h.loses hp' hq'
  · exact (hh2 hh1).elim
  · exact (hh1 hh2).elim
  · rcases hj1 with ⟨m1, _⟩ | ⟨_, rfl⟩
    · exact (nomay1 m1).elim
    rcases hj2 with ⟨m2, _⟩ | ⟨_, rfl⟩
    · exact (nomay2 m2).elim
    unfold Denies Noted
    split
    · unfold ConcealNow
      have hn := h.explained n.item n.group n.order n.denial
      rw [hn.verdict_of]; exact hn.decided ..
    · exact (h.explained n.item n.group n.order n.denial).refuse_now n.item

/-- `Lacks` is idempotent whenever `¬ Stopped q item` and `addressed1 = addressed2`. -/
theorem lacks_idempotent_open {p q r : Pending} {item addressed1 addressed2}
    (at_ : Placed p item) (open_q : ¬ Stopped q item)
    (h1 : Lacks p item addressed1 q) (h2 : Lacks q item addressed2 r)
    (same_addr : addressed1 = addressed2) : r = q := by
  subst same_addr
  have hnotref : (VerdictOf q item).refused = false := by
    cases href : (VerdictOf q item).refused with
    | false => rfl
    | true => exact (open_q href).elim
  have hvm_eq : VerdictOf (MissNow p item) item = (VerdictOf p item).missed := by
    cases item with
    | none => simp [VerdictOf, MissNow, decided_call]
    | some i =>
      have lt : i.val < p.verdicts.val.length := at_.verdict i rfl
      unfold MissNow Decided WithVerdict
      dsimp only
      rw [shown_verdict]
      unfold VerdictOf; dsimp only
      have hlen : (if (VerdictOf p (some i)).missed.refused = true then Deferring p (some i) else p).verdicts.val.length =
          p.verdicts.val.length := by split <;> first | exact (deferring_judged ..).verdicts | rfl
      have hlt' : i.val < (if (VerdictOf p (some i)).missed.refused = true then Deferring p (some i) else p).verdicts.val.length := by
        rw [hlen]; exact lt
      unfold VerdictOf at hlt'
      dsimp only at hlt'
      rw [Slice.set_val, List.getElem?_set_self hlt']
      rfl
  have hvq_eq : VerdictOf q item = (VerdictOf p item).missed := by
    rw [← hvm_eq]
    have h1' := h1
    unfold Lacks at h1'
    cases item with
    | none =>
      rcases h1' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
    | some i =>
      unfold AbsentAt AbsentItem at h1'
      cases hfb : OperationFallback (MissNow p (some i)) with
      | some fb => rw [hfb] at h1'; subst h1'; rfl
      | none =>
        rw [hfb] at h1'
        rcases h1' with ⟨_, rfl⟩ | ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;> rfl
  have miss_noop : MissNow q item = q := by
    unfold MissNow
    have hv : (VerdictOf q item).missed = VerdictOf q item := by
      rw [hvq_eq]
      cases hv0 : VerdictOf p item with
      | mk r0 a0 c0 sp0 f0 =>
        cases c0 <;> cases r0 <;> cases a0 <;> simp [Verdict.missed]
    rw [hv]
    cases item with
    | none => rw [decided_call]; cases q; rfl
    | some i =>
      have lt : i.val < q.verdicts.val.length := (h1.reported.placed at_).verdict i rfl
      unfold Decided WithVerdict
      dsimp only
      have hset : q.verdicts.set i (VerdictOf q (some i)) = q.verdicts := Slice.val_inj (by
        rw [Slice.set_val]
        unfold VerdictOf; dsimp only
        rw [List.getElem?_eq_getElem lt, Option.getD_some, List.set_getElem_self])
      have hnf : ¬ ((VerdictOf q (some i)).refused = true) := by rw [hnotref]; exact Bool.false_ne_true
      rw [ite_eq_right hnf, hset]
      have hqid : ({q with verdicts := q.verdicts} : Pending) = q := by cases q; rfl
      rw [hqid]
      have hsaid : (VerdictOf q (some i)).said = none := by unfold Verdict.said; rw [hnotref]; rfl
      change Shown q i = q
      unfold Shown
      rw [hsaid]
      cases q.partial <;> rfl
  unfold Lacks at h2
  rw [miss_noop] at h2
  cases item with
  | none =>
    rcases h2 with ⟨_, rfl⟩ | ⟨hn2, rfl⟩
    · rfl
    · have hmq : q.missing = true := by
        rcases h1 with ⟨⟨ha1, hsp1⟩, rfl⟩ | ⟨_, rfl⟩
        · exact (hn2 ⟨ha1, hsp1⟩).elim
        · rfl
      cases q; simp_all
  | some i =>
    have hfb_eq : OperationFallback q = OperationFallback (MissNow p (some i)) := by
      have h1' := h1
      unfold Lacks AbsentAt AbsentItem at h1'
      cases hfb : OperationFallback (MissNow p (some i)) with
      | some fb => rw [hfb] at h1'; subst h1'; exact hfb
      | none =>
        rw [hfb] at h1'
        rcases h1' with ⟨_, rfl⟩ | ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;> exact hfb
    unfold Lacks AbsentAt AbsentItem at h1
    unfold AbsentAt AbsentItem at h2
    rw [hfb_eq] at h2
    cases hfb : OperationFallback (MissNow p (some i)) with
    | some fb =>
      rw [hfb] at h1 h2; subst h1; subst h2
      have : ((MissNow p (some i)).statuses.set i (some fb)).set i (some fb) =
          (MissNow p (some i)).statuses.set i (some fb) := Slice.val_inj (by simp)
      rw [this]
    | none =>
      rw [hfb] at h1 h2
      rcases h1 with ⟨⟨ha1, hsp1⟩, rfl⟩ | ⟨hn1, hslot1⟩
      · rcases h2 with ⟨_, rfl⟩ | ⟨hn2, _⟩
        · have : ((MissNow p (some i)).effects.set i .NoChange).set i .NoChange =
              (MissNow p (some i)).effects.set i .NoChange := Slice.val_inj (by simp)
          rw [this]
        · exact (hn2 ⟨ha1, hsp1⟩).elim
      · have hnotsp : ¬ (addressed1 = true ∧ (VerdictOf q (some i)).spares = true) := by
          rintro ⟨ha2, hsp2⟩
          have hqv : VerdictOf q (some i) = VerdictOf (MissNow p (some i)) (some i) := by
            rcases hslot1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
          rw [hqv] at hsp2
          exact hn1 ⟨ha2, hsp2⟩
        rcases h2 with ⟨c2, _⟩ | ⟨_, hslot2⟩
        · exact (hnotsp c2).elim
        · rcases hslot1 with ⟨hd1, rfl⟩ | ⟨_, rfl⟩
          · rcases hslot2 with ⟨_, rfl⟩ | ⟨hd2, _⟩
            · rfl
            · exact (hd2 hd1).elim
          · rcases hslot2 with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · rfl
            · have : ((MissNow p (some i)).statuses.set i (some (Handler.absent (MissNow p (some i)).domain))).set i
                  (some (Handler.absent (MissNow p (some i)).domain)) =
                (MissNow p (some i)).statuses.set i (some (Handler.absent (MissNow p (some i)).domain)) :=
                Slice.val_inj (by simp)
              rw [this]

/-! ## 3. Single-step `World.Says` preservation for `Resolve`, `Filter`, `Policy`, `Batch` -/

/-- `SharedDenials` is commutative and idempotent with respect to `SameStep`, and ordering of
    multiple matches in `ManyMatches` does not change the resulting state (up to `alerts`). -/
theorem shared_denials_same_step {p q : Pending} (h : SameStep p q) (item : Option Std.Usize) (ns : List Need) :
    SameStep (SharedDenials item p ns) (SharedDenials item q ns) := by
  unfold SharedDenials
  induction ns generalizing p q with
  | nil => exact h
  | cons n ns ih =>
    simp only [List.foldl_cons]
    split
    · exact ih (h.explained ..)
    · exact ih h

theorem explains_shared_same_step {p q p' q' : Pending} (h : SameStep p q) {item n}
    (hp : ExplainsShared item n p p') (hq : ExplainsShared item n q q') : SameStep p' q' := by
  obtain ⟨i1, f1, rfl⟩ := hp
  obtain ⟨i2, f2, rfl⟩ := hq
  have ht : q.tasks = p.tasks := by rw [h.eq_core]
  have ho : q.«open» = p.«open» := by rw [h.eq_core]
  rw [ht, ho] at f2
  cases f1.unique f2
  rw [ht]
  cases p.tasks.val[i1]? with
  | none => exact h
  | some t => exact shared_denials_same_step h item t.needs.val

/-- `Denial.Issued` determines the resulting status uniquely. -/
theorem denial_issued_unique {domain key supplied s1 s2}
    (h1 : Denial.Issued domain key supplied s1) (h2 : Denial.Issued domain key supplied s2) : s1 = s2 := by
  obtain ⟨r1, e1, t1, ht1, rfl⟩ := h1
  obtain ⟨r2, e2, t2, ht2, rfl⟩ := h2
  cases NameParse.str_ext (e1.unique e2)
  cases NameParse.str_ext (ht1.trans ht2.symm)
  rfl

/-- `NamedPolicy.Refusal` determines the resulting status uniquely. -/
theorem named_policy_refusal_unique {domain perm res s1 s2}
    (h1 : NamedPolicy.Refusal domain perm res s1) (h2 : NamedPolicy.Refusal domain perm res s2) : s1 = s2 := by
  cases perm with
  | none => exact denial_issued_unique h1 h2
  | some pt =>
    rcases h1 with ⟨c1, i1⟩ | ⟨c1, rfl⟩ <;> rcases h2 with ⟨c2, i2⟩ | ⟨c2, rfl⟩
    · exact denial_issued_unique i1 i2
    · exact (c2 c1).elim
    · exact (c1 c2).elim
    · rfl

/-- `Policy` step preserves `SameStep` / `SameReply` when `w.outcome = w'.outcome`. -/
theorem step_policy {w w' : World} (hout : w.outcome = w'.outcome)
    {p q : Pending} (h : SameStep p q) {t : Task} {id : Str}
    (at_ : p.tasks.val[p.cursor.val]? = some t)
    (work : t.work = .HandlerPolicy id ∨ t.work = .DeploymentPolicy id)
    {e1 e2 : Evidence} {out1 out2 : ApplyResult}
    (s1 : w.Says p e1) (s2 : w'.Says q e2)
    (a1 : AppliesEvidence p e1 out1) (a2 : AppliesEvidence q e2 out2) :
    (out1.1 = .Ok () ∧ out2.1 = .Ok () ∧ SameStep out1.2 out2.2) ∨
    (∃ st1 st2, out1.1 = .Err st1 ∧ out2.1 = .Err st2 ∧ st1.failure = st2.failure ∧ st1.domain = st2.domain) := by
  have atq : q.tasks.val[q.cursor.val]? = some t := by rw [h.eq_core]; exact at_
  have ⟨_, r1⟩ := says_policy at_ work s1 a1
  have ⟨_, r2⟩ := says_policy atq work s2 a2
  rw [← hout] at r2
  cases ho : w.outcome id with
  | Allowed =>
    rw [ho] at r1 r2; dsimp only at r1 r2
    rw [r1, r2]; exact .inl ⟨rfl, rfl, h⟩
  | Denied perm res =>
    rw [ho] at r1 r2; dsimp only at r1 r2
    obtain ⟨st1, ref1, eq1⟩ := r1
    obtain ⟨st2, ref2, eq2⟩ := r2
    have hdom : q.domain = p.domain := by rw [h.eq_core]
    rw [hdom] at ref2
    cases named_policy_refusal_unique ref1 ref2
    rw [eq1, eq2]
    exact .inr ⟨st1, st1, rfl, rfl, rfl, rfl⟩

/-- `FilterParents` step drops unseeable rows and produces `SameParentSet` between `w` and `w'`. -/
theorem selected_rows_mem_iff {valid visible : server.Observation → Prop} {rows : List server.Observation}
    {ns : List name.Name} (h : SelectedRows valid visible rows ns) :
    ∀ n : name.Name, n ∈ ns ↔ ∃ row ∈ rows, visible row ∧ row.name = n := by
  induction h with
  | nil => simp
  | @kept row xs ns _ hvis _ ih =>
    intro n
    simp only [List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨r, mr, hv, heq⟩)
      · exact ⟨row, .inl rfl, hvis, rfl⟩
      · exact ⟨r, .inr mr, hv, heq⟩
    · rintro ⟨r, rfl | mr, hv, heq⟩
      · exact .inl heq.symm
      · exact .inr ⟨r, mr, hv, heq⟩
  | @dropped row xs ns _ hno _ ih =>
    intro n
    simp only [List.mem_cons, ih]
    constructor
    · rintro ⟨r, mr, hv, heq⟩; exact ⟨r, .inr mr, hv, heq⟩
    · rintro ⟨r, rfl | mr, hv, heq⟩
      · exact (hno hv).elim
      · exact ⟨r, mr, hv, heq⟩

/-- `FilterItems` step only mutates `selected`, so `SameStep` is preserved immediately when
    both succeed (`Filters` succeeds whenever every row is `valid`, which `w.Lists` guarantees). -/
theorem filters_of_all_valid {domain : Str} {valid visible : server.Observation → Prop}
    {rows : List server.Observation} {r : FilterReply}
    (all : ∀ row ∈ rows, valid row) (hf : Filters domain valid visible rows r) :
    ∃ names : alloc.vec.Vec name.Name, r = .Ok names ∧ SelectedRows valid visible rows names.val := by
  cases r with
  | Ok names => exact ⟨names, rfl, hf⟩
  | Err e =>
    obtain ⟨_, row, mr, hbad⟩ := hf
    exact (hbad (all row mr)).elim

theorem step_filter_items {w w' : World} {p q : Pending} (h : SameStep p q) {t : Task}
    {key : Str} {ranges : alloc.vec.Vec domain.Pattern}
    (at_ : p.tasks.val[p.cursor.val]? = some t) (work : t.work = .FilterItems key ranges)
    {e1 e2 : Evidence} {out1 out2 : ApplyResult}
    (s1 : w.Says p e1) (s2 : w'.Says q e2)
    (a1 : AppliesEvidence p e1 out1) (a2 : AppliesEvidence q e2 out2) :
    out1.1 = .Ok () ∧ out2.1 = .Ok () ∧ SameStep out1.2 out2.2 := by
  have atq : q.tasks.val[q.cursor.val]? = some t := by rw [h.eq_core]; exact at_
  obtain ⟨rows1, _, hlist1, r1, hf1, eq1⟩ := says_filter_items at_ work s1 a1
  obtain ⟨rows2, _, hlist2, r2, hf2, eq2⟩ := says_filter_items atq work s2 a2
  have hv1 : ∀ row ∈ rows1.val, ItemCandidate p ranges row := fun row mr =>
    let ⟨hb, _, hrev, _⟩ := hlist1.true_ row mr; ⟨hrev, hb⟩
  have hv2 : ∀ row ∈ rows2.val, ItemCandidate q ranges row := fun row mr =>
    let ⟨hb, _, hrev, _⟩ := hlist2.true_ row mr; ⟨hrev, hb⟩
  obtain ⟨ns1, rfl, _⟩ := filters_of_all_valid hv1 hf1
  obtain ⟨ns2, rfl, _⟩ := filters_of_all_valid hv2 hf2
  rw [eq1, eq2]
  exact ⟨rfl, rfl, ⟨by rw [h.eq_core], h.parents⟩⟩

/-- `FilterParents` step preserves `SameStep` (with `SameParentSet`) when `w` and `w'` differ
    only at rows that fail `Passes p key`. -/
theorem step_filter_parents {w w' : World} {p q : Pending} (h : SameStep p q) {t : Task}
    {key : Str} {range : domain.Pattern}
    (at_ : p.tasks.val[p.cursor.val]? = some t) (work : t.work = .FilterParents key range)
    {e1 e2 : Evidence} {out1 out2 : ApplyResult}
    (s1 : w.Says p e1) (s2 : w'.Says q e2)
    (a1 : AppliesEvidence p e1 out1) (a2 : AppliesEvidence q e2 out2)
    (canon1 : ∀ row ∈ (match e1 with | .Parents _ rs => rs.val | _ => []), Canonical row.name)
    (canon2 : ∀ row ∈ (match e2 with | .Parents _ rs => rs.val | _ => []), Canonical row.name)
    (diff_fails : ∀ n, w.rows n ≠ w'.rows n → w'.rows n = .Absent ∧
      ∀ row : server.Observation, row.name = n → row.row = w.rows n → ¬ Enforcement.Passes p key row) :
    out1.1 = .Ok () ∧ out2.1 = .Ok () ∧ SameStep out1.2 out2.2 := by
  have atq : q.tasks.val[q.cursor.val]? = some t := by rw [h.eq_core]; exact at_
  obtain ⟨rows1, he1, hlist1, r1, hf1, eq1⟩ := says_filter_parents at_ work s1 a1
  obtain ⟨rows2, he2, hlist2, r2, hf2, eq2⟩ := says_filter_parents atq work s2 a2
  subst he1; subst he2
  obtain ⟨ns1, rfl, hsel1⟩ := filters_of_all_valid (lists_all_candidates hlist1) hf1
  obtain ⟨ns2, rfl, hsel2⟩ := filters_of_all_valid (lists_all_candidates hlist2) hf2
  rw [eq1, eq2]
  refine ⟨rfl, rfl, ⟨by rw [h.eq_core], ?_⟩⟩
  intro path
  simp only [selected_rows_mem_iff hsel1, selected_rows_mem_iff hsel2]
  constructor
  · rintro ⟨_, ⟨row1, mr1, hpass1, rfl⟩, rfl⟩
    obtain ⟨hb1, hrow1, _, hpres1⟩ := hlist1.true_ row1 mr1
    have hsame : w.rows row1.name = w'.rows row1.name := by
      by_contra hne
      exact (diff_fails row1.name hne).2 row1 rfl hrow1 hpass1
    have hpres2 : w'.Present row1.name := by
      obtain ⟨f, hf⟩ := hpres1; exact ⟨f, hsame.symm.trans hf⟩
    obtain ⟨row2, mr2, hpath2⟩ := hlist2.whole row1.name hb1 hpres2
    have hname2 : row2.name = row1.name := canonical_eq_of_path (canon2 row2 mr2) (canon1 row1 mr1) hpath2
    obtain ⟨_, hrow2, _, _⟩ := hlist2.true_ row2 mr2
    have hobs_pass : Enforcement.Passes q key row2 := by
      rw [h.passes]
      obtain ⟨f, hm1, hall⟩ := hpass1
      exact ⟨f, by rw [hrow2, hname2, ← hsame, ← hrow1, hm1], by rw [hname2]; exact hall⟩
    exact ⟨row2.name, ⟨row2, mr2, hobs_pass, rfl⟩, hpath2⟩
  · rintro ⟨_, ⟨row2, mr2, hpass2, rfl⟩, rfl⟩
    obtain ⟨hb2, hrow2, _, hpres2⟩ := hlist2.true_ row2 mr2
    have hsame : w.rows row2.name = w'.rows row2.name := by
      by_contra hne
      have habs := (diff_fails row2.name hne).1
      obtain ⟨f, hf⟩ := hpres2
      rw [habs] at hf; cases hf
    have hpres1 : w.Present row2.name := by
      obtain ⟨f, hf⟩ := hpres2; exact ⟨f, hsame.trans hf⟩
    obtain ⟨row1, mr1, hpath1⟩ := hlist1.whole row2.name hb2 hpres1
    have hname1 : row1.name = row2.name := canonical_eq_of_path (canon1 row1 mr1) (canon2 row2 mr2) hpath1
    obtain ⟨_, hrow1, _, _⟩ := hlist1.true_ row1 mr1
    have hobs_pass : Enforcement.Passes p key row1 := by
      rw [h.passes] at hpass2
      obtain ⟨f, hm2, hall⟩ := hpass2
      exact ⟨f, by rw [hrow1, hname1, hsame, ← hrow2, hm2], by rw [hname1]; exact hall⟩
    exact ⟨row1.name, ⟨row1, mr1, hobs_pass, rfl⟩, hpath1⟩

/-- `Stopped` is monotone under `ObservesNeed`: once an item/operation is refused, observing
    any further need never clears its refusal. -/
theorem observes_need_preserves_stopped {row absent n p q item}
    (h : ObservesNeed row absent n p q) (hs : Stopped p item) : Stopped q item := by
  have hexp : ∀ (p0 : Pending) it g o d x, Stopped p0 x → Stopped (Explained p0 it g o d) x := by
    intro p0 it g o d x hx
    unfold Stopped at hx ⊢
    unfold Explained
    rcases with_verdict_of p0 ((VerdictOf p0 it).with g o d) it x with e | ⟨rfl, e⟩ <;> rw [e]
    · exact hx
    · rw [verdict_with_refused]; exact hx
  have href : ∀ (p0 : Pending) it x, Stopped p0 x → Stopped (RefuseNow p0 it) x := by
    intro p0 it x hx
    unfold Stopped at hx ⊢
    unfold RefuseNow
    rcases with_verdict_of (Deferring p0 it) {VerdictOf p0 it with refused := true} it x with e | ⟨rfl, e⟩
    · rw [e, deferring_verdict]; exact hx
    · rw [e]
  have hmiss : ∀ (p0 : Pending) it x, Stopped p0 x → Stopped (MissNow p0 it) x := by
    intro p0 it x hx
    unfold Stopped at hx ⊢
    unfold MissNow
    rcases decided_of p0 (VerdictOf p0 it).missed it x with e | ⟨rfl, e⟩ <;> rw [e]
    · exact hx
    · exact verdict_missed_refused hx
  have hconc : ∀ (p0 : Pending) it x, Stopped p0 x → Stopped (ConcealNow p0 it) x := by
    intro p0 it x hx
    unfold Stopped at hx ⊢
    unfold ConcealNow
    rcases decided_of p0 (VerdictOf p0 it).veiled it x with e | ⟨rfl, e⟩ <;> rw [e]
    · exact hx
    · exact verdict_veiled_refused hx
  have hlacks : ∀ {p0 q0 it addr}, Lacks p0 it addr q0 → Stopped p0 item → Stopped q0 item := by
    intro p0 q0 it addr hl hx
    have hm := hmiss p0 it item hx
    unfold Lacks at hl
    cases it with
    | none => rcases hl with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact hm
    | some i =>
      unfold AbsentAt AbsentItem at hl
      cases hfb : OperationFallback (MissNow p0 (some i)) with
      | some fb => rw [hfb] at hl; subst hl; exact hm
      | none =>
        rw [hfb] at hl
        rcases hl with ⟨_, rfl⟩ | ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;> exact hm
  have hloses : ∀ {p0 q0 it addr}, Loses p0 it addr q0 → Stopped p0 item → Stopped q0 item := by
    intro p0 q0 it addr hl hx
    rcases hl with ⟨_, rfl⟩ | ⟨_, hl⟩
    · exact href p0 it item hx
    · exact hlacks hl hx
  rcases h with ⟨_, ⟨_, hl⟩ | ⟨_, rfl⟩⟩ | ⟨_, hj⟩
  · exact hlacks hl hs
  · exact hs
  · rcases hj with ⟨_, rfl⟩ | ⟨_, ⟨_, hl⟩ | ⟨_, ⟨_, ha⟩ | ⟨_, rfl⟩⟩⟩
    · exact hs
    · exact hloses hl hs
    · have hk : Stopped (Kept p n) item := by
        unfold Kept; split
        · exact hexp p n.item n.group n.order n.denial item hs
        · exact hs
      rcases ha with ⟨_, rfl⟩ | ⟨_, hl⟩
      · exact hk
      · exact hloses hl hk
    · unfold Denies Noted; split
      · exact hconc _ _ _ (hexp p n.item n.group n.order n.denial item hs)
      · exact href _ _ _ (hexp p n.item n.group n.order n.denial item hs)

/-- A failing `Known` need with `disclose = false` immediately stops its item/operation. -/
theorem observes_need_known_stops {row absent} {n : Need} {p q : Pending}
    (at_ : Placed p n.item) (hknown : n.role = .Known) (no_disc : n.disclose = false)
    (fail : ¬ Enforcement.Passes p n.key row) (h : ObservesNeed row absent n p q) : Stopped q n.item := by
  have hns : n.role ≠ .Subject := by rw [hknown]; nofun
  have hnh : n.role ≠ .Hidden := by rw [hknown]; nofun
  have hnw : n.role ≠ .Witness := by rw [hknown]; nofun
  have hj := h.judges hns
  rcases hj with ⟨gp, _⟩ | ⟨_, hj⟩
  · exact (fail gp).elim
  rcases hj with ⟨hh, _⟩ | ⟨_, hj⟩
  · exact (hnh hh).elim
  rcases hj with ⟨⟨_, hd, _⟩, _⟩ | ⟨_, rfl⟩
  · rw [no_disc] at hd; cases hd
  unfold Denies Noted
  rw [ite_eq_right hnw]
  have hpl := (explained_judged p n.item n.group n.order n.denial).placed at_
  cases hi : n.item with
  | none => rfl
  | some i =>
    have lt : i.val < (Explained p (some i) n.group n.order n.denial).verdicts.val.length := by
      rw [← hi]; exact hpl.verdict i hi
    unfold Stopped RefuseNow WithVerdict
    dsimp only
    rw [shown_verdict]
    unfold VerdictOf; dsimp only
    have hlen : (Deferring (Explained p (some i) n.group n.order n.denial) (some i)).verdicts.val.length =
        (Explained p (some i) n.group n.order n.denial).verdicts.val.length := (deferring_judged ..).verdicts
    rw [Slice.set_val, List.getElem?_set_self (by omega)]
    rfl

/-- `PartialBatch` step preserves `SameStep` when both worlds supply the same late handler failures. -/
theorem step_batch {w w' : World} {p q : Pending} (h : SameStep p q) {t : Task}
    (at_ : p.tasks.val[p.cursor.val]? = some t) (work : t.work = .PartialBatch)
    {e1 e2 : Evidence} {out1 out2 : ApplyResult}
    (s1 : w.Says p e1) (s2 : w'.Says q e2)
    (a1 : AppliesEvidence p e1 out1) (a2 : AppliesEvidence q e2 out2)
    (same_fail : ∀ f1 f2, e1 = .Batch p.revision f1 → e2 = .Batch q.revision f2 → f1 = f2) :
    (out1.1 = .Ok () ∧ out2.1 = .Ok () ∧ SameStep out1.2 out2.2) ∨
    (∃ st1 st2, out1.1 = .Err st1 ∧ out2.1 = .Err st2 ∧ st1.failure = st2.failure ∧ st1.domain = st2.domain) := by
  have atq : q.tasks.val[q.cursor.val]? = some t := by rw [h.eq_core]; exact at_
  obtain ⟨f1, he1, r1, st1, rec1, eq1⟩ := says_batch at_ work s1 a1
  obtain ⟨f2, he2, r2, st2, rec2, eq2⟩ := says_batch atq work s2 a2
  cases same_fail f1 f2 he1 he2
  have hdom : q.domain = p.domain := by rw [h.eq_core]
  have hst : q.statuses = p.statuses := by rw [h.eq_core]
  rw [hdom, hst] at rec2
  have ⟨_, _, _, _, spec⟩ := records_failures p.domain p.statuses f1
  have huniq : (r1, st1) = (r2, st2) := ((spec _).mp rec1).trans ((spec _).mp rec2).symm
  cases Prod.mk.inj huniq |>.1
  cases Prod.mk.inj huniq |>.2
  rw [eq1, eq2]
  cases r1 with
  | Ok u => cases u; exact .inl ⟨rfl, rfl, ⟨by rw [h.eq_core], h.parents⟩⟩
  | Err s => exact .inr ⟨s, s, rfl, rfl, rfl, rfl⟩

/-- `Read` step on a row where `w.rows d.target = w'.rows d.target` preserves `SameStep`. -/
theorem step_read_same {w w' : World} {p q : Pending} (h : SameStep p q) {t : Task} {d}
    (at_ : p.tasks.val[p.cursor.val]? = some t) (work : t.work = .Read d)
    (same_row : w.rows d.target = w'.rows d.target)
    {e1 e2 : Evidence} {out1 out2 : ApplyResult}
    (s1 : w.Says p e1) (s2 : w'.Says q e2)
    (a1 : AppliesEvidence p e1 out1) (a2 : AppliesEvidence q e2 out2)
    (canon1 : ∀ row, e1 = .Row row → Canonical row.name)
    (canon2 : ∀ row, e2 = .Row row → Canonical row.name) :
    out1.1 = .Ok () ∧ out2.1 = .Ok () ∧ SameStep out1.2 out2.2 := by
  have atq : q.tasks.val[q.cursor.val]? = some t := by rw [h.eq_core]; exact at_
  obtain ⟨row1, p', he1, hp1, hrev1, hrow1, obs1, eq1⟩ := says_read at_ work s1 a1
  obtain ⟨row2, q', he2, hp2, hrev2, hrow2, obs2, eq2⟩ := says_read atq work s2 a2
  have hname : row1.name = row2.name :=
    canonical_eq_of_path (canon1 row1 he1) (canon2 row2 he2) (hp1.trans hp2.symm)
  have hrow_eq : row1.row = row2.row := hrow1.trans (same_row.trans hrow2.symm)
  have habs : AbsentRow row1 = AbsentRow row2 := by unfold AbsentRow; rw [hrow_eq]
  have walk : ∀ {k ns p0 q0 p1 q1}, SameStep p0 q0 →
      Through (fun _ => ObservesNeed row1 (AbsentRow row1)) k ns p0 p1 →
      Through (fun _ => ObservesNeed row2 (AbsentRow row2)) k ns q0 q1 →
      SameStep p1 q1 := by
    intro k ns
    induction ns generalizing k with
    | nil =>
      intro p0 q0 p1 q1 h0 t1 t2
      cases t1; cases t2; exact h0
    | cons n rest ih =>
      intro p0 q0 p1 q1 h0 t1 t2
      cases t1 with
      | cons _ step1 tail1 =>
        cases t2 with
        | cons _ step2 tail2 =>
          have hpass : Enforcement.Passes p0 n.key row1 ↔ Enforcement.Passes q0 n.key row2 := by
            rw [h0.passes]; unfold Enforcement.Passes; rw [hrow_eq, hname]
          exact ih (h0.observes_need_eq hpass habs step1 step2) tail1 tail2
  rw [eq1, eq2]
  exact ⟨rfl, rfl, walk h obs1 obs2⟩

/-- `Read` step on an unseeable row where every `Subject` need is preceded by a failing `Known`
    need on the same item preserves `SameStep`. -/
theorem step_read_unseeable {w w' : World} {pin : server.Pin}
    {p q : Pending} (h : SameStep p q) (safe : Resumable p)
    (hpin : p.rules = pin.authority.rules ∧ p.errors = pin.server.errors ∧
            p.subject = pin.authority.subject ∧ p.revision = pin.authority.revision)
    {t : Task} {d}
    (at_ : p.tasks.val[p.cursor.val]? = some t) (work : t.work = .Read d)
    (unsee : UnseeableRow pin d.target (w.rows d.target)) (abs' : w'.rows d.target = .Absent)
    (silent : ∀ n ∈ t.needs.val, n.role ≠ .Subject → n.disclose = false)
    (after_known : ∀ (k1 : Nat) (n1 : Need), t.needs.val[k1]? = some n1 → n1.role = .Subject →
      ∃ (k0 : Nat) (n0 : Need), k0 < k1 ∧ t.needs.val[k0]? = some n0 ∧ n0.item = n1.item ∧ n0.role = .Known)
    {e1 e2 : Evidence} {out1 out2 : ApplyResult}
    (s1 : w.Says p e1) (s2 : w'.Says q e2)
    (a1 : AppliesEvidence p e1 out1) (a2 : AppliesEvidence q e2 out2)
    (canon1 : ∀ row, e1 = .Row row → Canonical row.name)
    (canon_target : Canonical d.target) :
    out1.1 = .Ok () ∧ out2.1 = .Ok () ∧ SameStep out1.2 out2.2 := by
  have atq : q.tasks.val[q.cursor.val]? = some t := by rw [h.eq_core]; exact at_
  obtain ⟨row1, p', he1, hp1, hrev1, hrow1, obs1, eq1⟩ := says_read at_ work s1 a1
  obtain ⟨row2, q', he2, _, _, hrow2, obs2, eq2⟩ := says_read atq work s2 a2
  have hname1 : row1.name = d.target := canonical_eq_of_path (canon1 row1 he1) canon_target hp1
  have fail1 : ∀ key, ¬ Enforcement.Passes p key row1 := by
    intro key ⟨facts, hm, hall⟩
    unfold Authorizes at hall
    rw [hpin.1, hpin.2.1, hpin.2.2.1, hpin.2.2.2, hname1] at hall
    rcases hall with hest | ⟨_, _, hall⟩
    · exact unsee.no_est key hest
    · exact unsee.no_allow key facts (hrow1.symm.trans hm) hall
  have walk : ∀ (prefix_ suffix_ : List Need) (p0 q0 p1 q1 : Pending),
      t.needs.val = prefix_ ++ suffix_ →
      SameStep p0 q0 →
      (p0.rules = p.rules ∧ p0.errors = p.errors ∧ p0.subject = p.subject ∧ p0.revision = p.revision ∧ p0.predicates = p.predicates) →
      (∀ n ∈ t.needs.val, Placed p0 n.item) →
      (∀ n ∈ prefix_, n.role = .Known → Stopped p0 n.item) →
      Through (fun _ => ObservesNeed row1 (AbsentRow row1)) prefix_.length suffix_ p0 p1 →
      Through (fun _ => ObservesNeed row2 (AbsentRow row2)) prefix_.length suffix_ q0 q1 →
      SameStep p1 q1 := by
    intro prefix_ suffix_
    induction suffix_ generalizing prefix_ with
    | nil =>
      intro p0 q0 p1 q1 _ h0 _ _ _ t1 t2
      cases t1; cases t2; exact h0
    | cons n rest ih =>
      intro p0 q0 p1 q1 hsplit h0 hfix hpl hstopped t1 t2
      cases t1 with
      | cons _ step1 tail1 =>
        rename_i _ pmid' _
        cases t2 with
        | cons _ step2 tail2 =>
          rename_i _ qmid' _
          have hn_mem : n ∈ t.needs.val := by rw [hsplit]; simp
          have hfail1 : ¬ Enforcement.Passes p0 n.key row1 := by
            intro ⟨facts, hm, hall⟩
            unfold Authorizes at hall
            exact fail1 n.key ⟨facts, hm, by unfold Authorizes; rw [← hfix.1, ← hfix.2.1, ← hfix.2.2.1, ← hfix.2.2.2.1, ← hfix.2.2.2.2]; exact hall⟩
          have hfail2 : ¬ Enforcement.Passes q0 n.key row2 := by
            intro ⟨facts, hm, _⟩; rw [hrow2, abs'] at hm; cases hm
          have hstep : SameStep pmid' qmid' := by
            by_cases hs : n.role = .Subject
            · have hat : t.needs.val[prefix_.length]? = some n := by rw [hsplit]; simp
              obtain ⟨k0, n0, hk0, hat0, hitem0, hrole0⟩ := after_known prefix_.length n hat hs
              have hm0 : n0 ∈ prefix_ := by
                rw [hsplit] at hat0
                rw [List.getElem?_append_left hk0] at hat0
                exact List.mem_of_getElem? hat0
              have hstop_p : Stopped p0 n.item := by rw [← hitem0]; exact hstopped n0 hm0 hrole0
              have hstop_q : Stopped q0 n.item := by unfold Stopped; rw [h0.verdict_of]; exact hstop_p
              rcases step1 with ⟨_, ⟨⟨_, hns1⟩, _⟩ | ⟨_, rfl⟩⟩ | ⟨hns, _⟩
              · exact (hns1 hstop_p).elim
              · rcases step2 with ⟨_, ⟨⟨_, hns2⟩, _⟩ | ⟨_, rfl⟩⟩ | ⟨hns, _⟩
                · exact (hns2 hstop_q).elim
                · exact h0
                · exact (hns hs).elim
              · exact (hns hs).elim
            · exact h0.observes_need_unseeable hs (silent n hn_mem hs) hfail1 hfail2 step1 step2
          have hrep1 := step1.reported
          have hfix' : pmid'.rules = p.rules ∧ pmid'.errors = p.errors ∧ pmid'.subject = p.subject ∧
              pmid'.revision = p.revision ∧ pmid'.predicates = p.predicates := by
            have hs1 := hrep1.same
            exact ⟨by rw [hs1]; exact hfix.1, by rw [hs1]; exact hfix.2.1,
                   by rw [hs1]; exact hfix.2.2.1, by rw [hs1]; exact hfix.2.2.2.1,
                   by rw [hs1]; exact hfix.2.2.2.2⟩
          have hpl' := fun m hm => hrep1.placed (hpl m hm)
          have hstopped' : ∀ m ∈ prefix_ ++ [n], m.role = .Known → Stopped pmid' m.item := by
            intro m hm hmk
            rcases List.mem_append.mp hm with hmp | hmn
            · exact observes_need_preserves_stopped step1 (hstopped m hmp hmk)
            · cases List.mem_singleton.mp hmn
              exact observes_need_known_stops (hpl n hn_mem) hmk (silent n hn_mem (by rw [hmk]; nofun)) hfail1 step1
          have hsplit' : t.needs.val = (prefix_ ++ [n]) ++ rest := by rw [hsplit, List.append_assoc]; rfl
          have hlen' : (prefix_ ++ [n]).length = prefix_.length + 1 := by simp
          exact ih (prefix_ ++ [n]) _ _ p1 q1 hsplit' hstep hfix' hpl' hstopped' (hlen'.symm ▸ tail1) (hlen'.symm ▸ tail2)
  have hpl0 : ∀ n ∈ t.needs.val, Placed p n.item := fun n mn =>
    safe.aligned.placed ((safe.aligned.tasks t (List.mem_of_getElem? at_)).needs n mn)
  rw [eq1, eq2]
  exact ⟨rfl, rfl, walk [] t.needs.val p q p' q' rfl h ⟨rfl, rfl, rfl, rfl, rfl⟩ hpl0 (fun _ hm => by cases hm) obs1 obs2⟩

/-- `Resolve` step on an unseeable, sole row (`[row_n]` in `w` vs `[]` in `w'`) preserves `SameStep`. -/
theorem step_resolve_unseeable_sole {w w' : World} {pin : server.Pin}
    {p q : Pending} (h : SameStep p q)
    (hpin : p.rules = pin.authority.rules ∧ p.errors = pin.server.errors ∧
            p.subject = pin.authority.subject ∧ p.revision = pin.authority.revision)
    {t : Task} {key : Str} {range : domain.Pattern} {n : Need} {ns : List Need}
    (at_ : p.tasks.val[p.cursor.val]? = some t) (work : t.work = .Resolve key range)
    (needs : t.needs.val = n :: ns)
    (shy : n.role ≠ .Hidden → n.disclose = false)
    (secret : n.role ≠ .Hidden → n.addressed = true → Undisclosed (VerdictOf p n.item))
    {e1 e2 : Evidence} {out1 out2 : ApplyResult}
    (s1 : w.Says p e1) (s2 : w'.Says q e2)
    (a1 : AppliesEvidence p e1 out1) (a2 : AppliesEvidence q e2 out2)
    {row_n : server.Observation}
    (hrows1 : ∃ rs : alloc.vec.Vec server.Observation, e1 = .Matches p.revision rs ∧ rs.val = [row_n])
    (hrows2 : ∃ rs : alloc.vec.Vec server.Observation, e2 = .Matches q.revision rs ∧ rs.val = [])
    (unsee : UnseeableRow pin row_n.name (w.rows row_n.name)) :
    out1.1 = .Ok () ∧ out2.1 = .Ok () ∧ SameStep out1.2 out2.2 := by
  have atq : q.tasks.val[q.cursor.val]? = some t := by rw [h.eq_core]; exact at_
  obtain ⟨rows1, he1, hlist1, hall1, hres1⟩ := says_resolve at_ work s1 a1
  obtain ⟨rows2, he2, hlist2, hall2, hres2⟩ := says_resolve atq work s2 a2
  have h1val : rows1.val = [row_n] := by
    obtain ⟨rs, h1, hv⟩ := hrows1; rw [he1] at h1; cases h1; exact hv
  have h2val : rows2.val = [] := by
    obtain ⟨rs, h2, hv⟩ := hrows2; rw [he2] at h2; cases h2; exact hv
  have hfail : ¬ Enforcement.Passes p key row_n := by
    intro ⟨facts, hm, hall⟩
    have htr := hlist1.true_ row_n (by rw [h1val]; simp)
    unfold Authorizes at hall
    rw [hpin.1, hpin.2.1, hpin.2.2.1, hpin.2.2.2] at hall
    rcases hall with hest | ⟨_, _, hall⟩
    · exact unsee.no_est key hest
    · exact unsee.no_allow key facts (htr.2.1.symm.trans hm) hall
  rw [h1val] at hres1 hall1
  rw [h2val] at hres2
  unfold ResolvesMatches at hres1 hres2
  rw [needs] at hres1 hres2
  rcases hres1 with ⟨hr1, hm1⟩ | ⟨hr1, hm1⟩ <;> rcases hres2 with ⟨hr2, hm2⟩ | ⟨hr2, hm2⟩
  · rcases hm1 with ⟨_, ⟨gp, _⟩ | ⟨_, p1, hl1, rfl⟩⟩ | ⟨hbad, _⟩
    · exact (hfail gp).elim
    · rcases hm2 with ⟨_, q1, hl2, rfl⟩ | ⟨hbad, _⟩
      · exact ⟨rfl, rfl, h.loses hl1 hl2⟩
      · exact (hbad nofun).elim
    · exact (hbad hall1).elim
  · exact (hr2 hr1).elim
  · exact (hr1 hr2).elim
  · have hshy := shy hr1
    have hsec := secret hr1
    unfold KnownMatches at hm1 hm2
    dsimp only at hm1 hm2
    rcases hm1 with ⟨_, pmid, hsh, ⟨gp, _⟩ | ⟨_, rfl⟩⟩ | ⟨hbad, _⟩
    · exact (hfail gp).elim
    · obtain ⟨q1, hno, rfl⟩ := hm2
      have hq1 : q1 = RefuseNow (if n.addressed then q else Explained q n.item INDEPENDENT n.order n.denial) n.item := by
        rcases hno with ⟨hd, _⟩ | ⟨_, e⟩
        · rw [hshy] at hd; cases hd
        · exact e
      rw [hq1]
      cases haddr : n.addressed with
      | false =>
        rw [haddr] at hsh; simp only [Bool.false_eq_true, ite_false] at hsh ⊢
        subst hsh
        exact ⟨trivial, trivial, (h.explained n.item INDEPENDENT n.order n.denial).refuse_now n.item⟩
      | true =>
        rw [haddr] at hsh; simp only [ite_true] at hsh ⊢
        have hu : Undisclosed (VerdictOf p n.item) := hsec haddr
        have hsh_settled : Undisclosed (VerdictOf pmid n.item) ∧ RefuseNow pmid n.item = RefuseNow p n.item := by
          obtain ⟨i, _, rfl⟩ := hsh
          cases p.tasks.val[i]? with
          | none => exact ⟨hu, rfl⟩
          | some t0 =>
            have go : ∀ (ns0 : List Need) (p0 : Pending), Undisclosed (VerdictOf p0 n.item) →
                Undisclosed (VerdictOf (SharedDenials n.item p0 ns0) n.item) ∧
                RefuseNow (SharedDenials n.item p0 ns0) n.item = RefuseNow p0 n.item := by
              intro ns0
              induction ns0 with
              | nil => intro p0 hu0; exact ⟨hu0, rfl⟩
              | cons m0 ms0 ih =>
                intro p0 hu0
                unfold SharedDenials; simp only [List.foldl_cons]
                split
                · have rest := ih (Explained p0 n.item INDEPENDENT m0.order m0.denial) (hu0.explained ..)
                  exact ⟨rest.1, rest.2.trans (refuse_settled hu0 (by decide) ..)⟩
                · exact ih p0 hu0
            exact go t0.needs.val p hu
        rw [refuse_settled hsh_settled.1 (by decide), hsh_settled.2]
        exact ⟨trivial, trivial, h.refuse_now n.item⟩
    · exact (hbad hall1).elim

/-! ## 4. Multi-step `World.Tells` lockstep induction -/

/-- One `Pending.resume` step from `SameStep` states yields `SameReply` whenever the underlying
    `AppliesEvidence` step produces either matching errors or `SameStep` continuations. -/
theorem resume_same_step {p q : Pending} (_h : SameStep p q)
    (safe_p : Resumable p) (safe_q : Resumable q)
    {e1 e2 : Evidence} (rep1 : EvidenceRepresentation e1) (rep2 : EvidenceRepresentation e2)
    {r1 r2 : Reply}
    (res1 : Pending.resume p e1 = .ok r1) (res2 : Pending.resume q e2 = .ok r2)
    (step : ∀ out1 out2, AppliesEvidence p e1 out1 → AppliesEvidence q e2 out2 →
      (out1.1 = .Ok () ∧ out2.1 = .Ok () ∧ SameStep out1.2 out2.2) ∨
      (∃ st1 st2, out1.1 = .Err st1 ∧ out2.1 = .Err st2 ∧ st1.failure = st2.failure ∧ st1.domain = st2.domain)) :
    SameReply r1 r2 := by
  have hr1 : Resumes p e1 r1 := ((resume safe_p e1 rep1).iff r1).mp res1
  have hr2 : Resumes q e2 r2 := ((resume safe_q e2 rep2).iff r2).mp res2
  obtain ⟨out1, app1, cont1⟩ := hr1
  obtain ⟨out2, app2, cont2⟩ := hr2
  rcases step out1 out2 app1 app2 with ⟨hok1, hok2, hnext⟩ | ⟨st1, st2, herr1, herr2, hf, hd⟩
  · rcases out1 with ⟨v1, p1⟩; rcases out2 with ⟨v2, q1⟩
    dsimp only at hok1 hok2 hnext
    subst hok1; subst hok2
    obtain ⟨i1, hi1, adv1⟩ := cont1
    obtain ⟨i2, hi2, adv2⟩ := cont2
    have hcur : q1.cursor = p1.cursor := by rw [hnext.eq_core]
    have hi : i1 = i2 := UScalar.val_inj (by rw [hi1, hi2, hcur])
    subst hi
    exact advances_same_step (hnext.with_cursor i1) adv1 adv2
  · rcases out1 with ⟨v1, p1⟩; rcases out2 with ⟨v2, q1⟩
    dsimp only at herr1 herr2
    subst herr1; subst herr2
    rw [cont1, cont2]
    exact ⟨hf, hd⟩

/-- Multi-step lockstep induction over `World.Tells` without `.names` moves: if every single
    evidence step preserves `SameStep` (or ends in matching errors), the two runs end with
    identical `EndsAs` for every unit `item`. -/
theorem tells_lockstep_answers {w w' : World} {pin : server.Pin}
    {first1 first2 last1 last2 : Reply} {ms1 ms2 : List Move}
    (h0 : SameReply first1 first2)
    (t1 : w.Tells pin first1 ms1 last1) (t2 : w'.Tells pin first2 ms2 last2)
    (no_names1 : ∀ rev links, Move.names rev links ∉ ms1)
    (no_names2 : ∀ rev links, Move.names rev links ∉ ms2)
    (live1 : ∀ p, first1 = .Ok (.Pending p) → Resumable p)
    (live2 : ∀ q, first2 = .Ok (.Pending q) → Resumable q)
    (rep1 : ∀ e ∈ Answers ms1, EvidenceRepresentation e)
    (rep2 : ∀ e ∈ Answers ms2, EvidenceRepresentation e)
    (step_ok : ∀ p q e1 e2 out1 out2,
      SameStep p q → Resumable p → Resumable q →
      w.Says p e1 → w'.Says q e2 →
      AppliesEvidence p e1 out1 → AppliesEvidence q e2 out2 →
      (out1.1 = .Ok () ∧ out2.1 = .Ok () ∧ SameStep out1.2 out2.2) ∨
      (∃ st1 st2, out1.1 = .Err st1 ∧ out2.1 = .Err st2 ∧ st1.failure = st2.failure ∧ st1.domain = st2.domain)) :
    SameReply last1 last2 := by
  induction t1 generalizing first2 ms2 last2 with
  | @over r1 hstop1 =>
    cases t2 with
    | over _ => exact h0
    | answer _ _ _ =>
      cases r1 with
      | Err _ => simp [SameReply] at h0
      | Ok s1 =>
        cases s1 with
        | Ready _ => simp [SameReply] at h0
        | Pending p => exact (hstop1 p rfl).elim
    | names _ _ _ _ => exact (no_names2 _ _ List.mem_cons_self).elim
  | @answer p e1 r1 ms1' last1' hsays1 hres1 htail1 ih =>
    cases t2 with
    | over hstop2 =>
      cases first2 with
      | Err _ => simp [SameReply] at h0
      | Ok s2 =>
        cases s2 with
        | Ready _ => simp [SameReply] at h0
        | Pending q => exact (hstop2 q rfl).elim
    | @answer q e2 r2 ms2' last2' hsays2 hres2 htail2 =>
      have hsp : Resumable p := live1 p rfl
      have hsq : Resumable q := live2 q rfl
      have hre1 : EvidenceRepresentation e1 := rep1 e1 (by simp [Answers])
      have hre2 : EvidenceRepresentation e2 := rep2 e2 (by simp [Answers])
      have hr : SameReply r1 r2 := resume_same_step h0 hsp hsq hre1 hre2 hres1 hres2
        (fun out1 out2 a1 a2 => step_ok p q e1 e2 out1 out2 h0 hsp hsq hsays1 hsays2 a1 a2)
      have hlive1' : ∀ p', r1 = .Ok (.Pending p') → Resumable p' := fun p' hp' => by
        subst hp'; exact (resume_pending hsp hre1 hres1).1
      have hlive2' : ∀ q', r2 = .Ok (.Pending q') → Resumable q' := fun q' hq' => by
        subst hq'; exact (resume_pending hsq hre2 hres2).1
      have hnn1' : ∀ rev links, Move.names rev links ∉ ms1' := fun rev links hm =>
        no_names1 rev links (List.mem_cons_of_mem _ hm)
      have hnn2' : ∀ rev links, Move.names rev links ∉ ms2' := fun rev links hm =>
        no_names2 rev links (List.mem_cons_of_mem _ hm)
      have hrep1' : ∀ e ∈ Answers ms1', EvidenceRepresentation e := fun e hm =>
        rep1 e (by change e ∈ e1 :: Answers ms1'; exact List.mem_cons_of_mem _ hm)
      have hrep2' : ∀ e ∈ Answers ms2', EvidenceRepresentation e := fun e hm =>
        rep2 e (by change e ∈ e2 :: Answers ms2'; exact List.mem_cons_of_mem _ hm)
      exact ih hr htail2 hnn1' hnn2' hlive1' hlive2' hrep1' hrep2'
    | names _ _ _ _ => exact (no_names2 _ _ List.mem_cons_self).elim
  | names _ _ _ _ => exact (no_names1 _ _ List.mem_cons_self).elim

#print axioms SameReply.ends_as
#print axioms advances_same_step
#print axioms lacks_idempotent_open
#print axioms observes_need_preserves_stopped
#print axioms observes_need_known_stops
#print axioms step_policy
#print axioms step_filter_items
#print axioms step_filter_parents
#print axioms step_batch
#print axioms step_read_same
#print axioms step_read_unseeable
#print axioms step_resolve_unseeable_sole
#print axioms resume_same_step
#print axioms tells_lockstep_answers
end AuthzProof.DisclosureUnlisted
