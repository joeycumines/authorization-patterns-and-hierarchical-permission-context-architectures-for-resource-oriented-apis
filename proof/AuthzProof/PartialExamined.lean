module
public import AuthzProof.ValidatedCall

/-! §4.3. **No finding for a partial-batch item is revealed before every permission.**
    When a batch with partial results is released and reports an item failure `(idx, st)` with
    `Finding st` (INVALID_ARGUMENT, NOT_FOUND, ALREADY_EXISTS or ABORTED), every operation-level
    check was examined, and either:
    - every check of item `idx` was examined (granted, vanished, or unbound with `Told`), or
    - `st = Handler.absent (Domain s)` and an operation-level check hides missing
      (`Enforcement.Hides plan.operation.val`), in which case item `idx`'s denial was masked by
      the operation-level hidden-alias fallback so it cannot contradict the operation. -/

@[expose] public section
open Aeneas.Bounded authz server.flow server.verdict
set_option linter.deprecated.syntax false
set_option autoImplicit false

namespace AuthzProof.Released
open Enforcement Gives SchemaRules Grants Binder
open Authorization (Bound)

/-! ## Denied or operation-fallback-masked item status -/

/-- A status that is either a permission denial, or the operation-level hidden-alias `NOT_FOUND`
    fallback when `p.op_hides_missing = true`. -/
def MaskedStatus (p : Pending) (st : server.Status) : Prop :=
  IsDenial (some st) ∨ p.op_hides_missing = true ∧ st = Handler.absent p.domain

/-- Item `i` currently holds a permission denial or an operation-level hidden-alias fallback. -/
def DeniedOrMasked (p : Pending) (i : Nat) : Prop :=
  ∃ st, p.statuses.val[i]? = some (some st) ∧ MaskedStatus p st

/-- Every item verdict's recorded cause is worded as a permission denial. -/
def ItemWorded (p : Pending) : Prop :=
  ∀ v ∈ p.verdicts.val, ∀ c, v.first = some c → IsDenial (some c.denial)

theorem is_denial_iff_denied_slot (s : Option server.Status) : IsDenial s ↔ DeniedSlot s := by
  obtain ⟨b1, h1, m1⟩ := Enforcement.is_denial s
  obtain ⟨b2, h2, m2⟩ := denied_slot s
  cases Result.ok.inj (h1.symm.trans h2)
  exact m1.symm.trans m2

theorem operation_fallback_masked {p : Pending} (w : Worded p) {fb : server.Status}
    (h : OperationFallback p = some fb) : MaskedStatus p fb := by
  unfold OperationFallback at h
  cases hp : p.partial with
  | false => simp [hp] at h
  | true =>
    simp only [hp, ite_true] at h
    cases hc : p.verdict.concealed with
    | true =>
      simp only [hc, ite_true] at h
      left
      unfold server.verdict.Verdict.reason at h
      obtain ⟨c, at_, rfl⟩ := Option.map_eq_some_iff.mp h
      exact w.first c at_
    | false =>
      simp only [hc, Bool.false_eq_true, ite_false] at h
      cases ho : p.op_hides_missing with
      | true =>
        simp only [ho, ite_true, Option.some.injEq] at h
        exact .inr ⟨ho, h.symm⟩
      | false => simp [ho] at h

theorem fallback_or_denial_masked {p : Pending} (w : Worded p) {d : server.Status}
    (hd : IsDenial (some d)) : MaskedStatus p ((OperationFallback p).getD d) := by
  cases hfb : OperationFallback p with
  | none => exact .inl hd
  | some fb => exact operation_fallback_masked w hfb

theorem faulty_not_masked {p : Pending} {st : server.Status}
    (hf : Faulty (some st)) : ¬ MaskedStatus p st := by
  obtain ⟨s, eq, inv⟩ := hf
  cases Option.some.inj eq
  rintro (⟨_, _, _, den⟩ | ⟨_, abs⟩)
  · rw [den] at inv; cases inv
  · rw [abs] at inv
    change Handler.reason (.Single .NotFound) = .InvalidArgument at inv
    cases inv

theorem item_worded_at {p : Pending} (iw : ItemWorded p) (i : Std.Usize) {c}
    (h : (VerdictOf p (some i)).first = some c) : IsDenial (some c.denial) := by
  unfold VerdictOf at h
  dsimp only at h
  cases at_ : p.verdicts.val[i.val]? with
  | none => rw [at_] at h; cases h
  | some v =>
    rw [at_] at h
    exact iw v (List.mem_of_getElem? at_) c h

theorem item_worded_said {p : Pending} (iw : ItemWorded p) (i : Std.Usize) {d}
    (h : (VerdictOf p (some i)).said = some d) : IsDenial (some d) := by
  unfold server.verdict.Verdict.said server.verdict.Verdict.reason at h
  split at h
  · obtain ⟨c, at_, rfl⟩ := Option.map_eq_some_iff.mp h
    exact item_worded_at iw i at_
  · cases h

theorem denied_or_masked_set_masked {p : Pending} {i : Std.Usize} {st : server.Status}
    (hm : MaskedStatus p st) {j : Nat} (h : DeniedOrMasked p j) :
    DeniedOrMasked {p with statuses := p.statuses.set i (some st)} j := by
  obtain ⟨old, at_, hold⟩ := h
  change ∃ s, (p.statuses.set i (some st)).val[j]? = some (some s) ∧ MaskedStatus p s
  rw [Slice.set_val]
  by_cases eq : i.val = j
  · subst eq
    exact ⟨st, List.getElem?_set_self (List.getElem?_eq_some_iff.mp at_).1, hm⟩
  · exact ⟨old, by rw [List.getElem?_set_ne eq]; exact at_, hold⟩

theorem denied_or_masked_set_other {p : Pending} {i : Std.Usize} {st : server.Status}
    (hno : ¬ DeniedOrMasked p i.val) {j : Nat} (h : DeniedOrMasked p j) :
    DeniedOrMasked {p with statuses := p.statuses.set i (some st)} j := by
  obtain ⟨old, at_, hold⟩ := h
  have ne : i.val ≠ j := fun eq => hno (eq ▸ ⟨old, at_, hold⟩)
  refine ⟨old, ?_, hold⟩
  change (p.statuses.set i (some st)).val[j]? = _
  rw [Slice.set_val, List.getElem?_set_ne ne]
  exact at_

/-! ## Preservation relation `KeepsMasked` -/

/-- A transition that preserves `domain`, `op_hides_missing`, `partial`, `Worded`, `ItemWorded`,
    and every already-`DeniedOrMasked` item slot in partial mode. -/
structure KeepsMasked (p q : Pending) : Prop where
  domain : q.domain = p.domain
  op_hides : q.op_hides_missing = p.op_hides_missing
  mode : q.partial = p.partial
  worded : Worded p → Worded q
  item_worded : Worded p → ItemWorded p → ItemWorded q
  masked : p.partial = true → Worded p → ItemWorded p → Reasoned p →
    ∀ i, DeniedOrMasked p i → DeniedOrMasked q i

theorem KeepsMasked.refl (p : Pending) : KeepsMasked p p :=
  ⟨rfl, rfl, rfl, id, fun _ => id, fun _ _ _ _ _ => id⟩

theorem KeepsMasked.trans {p q r : Pending} (a : KeepsMasked p q) (b : KeepsMasked q r)
    (rs : Reasoned p → Reasoned q) : KeepsMasked p r :=
  ⟨b.domain.trans a.domain, b.op_hides.trans a.op_hides, b.mode.trans a.mode,
   fun w => b.worded (a.worded w),
   fun w iw => b.item_worded (a.worded w) (a.item_worded w iw),
   fun pm w iw rp i dm =>
     b.masked (a.mode.trans pm) (a.worded w) (a.item_worded w iw) (rs rp) i (a.masked pm w iw rp i dm)⟩

theorem KeepsMasked.same {p q : Pending}
    (dom : q.domain = p.domain) (oh : q.op_hides_missing = p.op_hides_missing)
    (pm : q.partial = p.partial) (st : q.statuses = p.statuses) (vs : q.verdicts = p.verdicts)
    (w : Worded p → Worded q) : KeepsMasked p q :=
  ⟨dom, oh, pm, w,
   fun _ iw => by unfold ItemWorded; rw [vs]; exact iw,
   fun _ _ _ _ i ⟨s, at_, ms⟩ => ⟨s, by rw [st]; exact at_, by
     unfold MaskedStatus at ms ⊢; rw [dom, oh]; exact ms⟩⟩

theorem keeps_shown (p : Pending) (i : Std.Usize) : KeepsMasked p (Enforcement.Shown p i) := by
  unfold Enforcement.Shown
  cases hp : p.partial with
  | false => exact .refl p
  | true =>
    cases hs : (VerdictOf p (some i)).said with
    | none => exact .refl p
    | some d =>
      exact ⟨rfl, rfl, hp.symm,
        fun w => ⟨w.first, w.batch, w.after, w.needs, w.primary⟩,
        fun _ iw => iw,
        fun _ w iw _ j dm =>
          denied_or_masked_set_masked (fallback_or_denial_masked w (item_worded_said iw i hs)) dm⟩

private theorem shown_status_ne (p : Pending) (i : Std.Usize) {k : Nat} (ne : k ≠ i.val) :
    (Enforcement.Shown p i).statuses.val[k]? = p.statuses.val[k]? := by
  unfold Enforcement.Shown
  split
  · change (p.statuses.set i _).val[k]? = _
    rw [Slice.set_val, List.getElem?_set_ne (Ne.symm ne)]
  · rfl

private theorem shown_fields (p : Pending) (i : Std.Usize) :
    (Enforcement.Shown p i).domain = p.domain ∧
    (Enforcement.Shown p i).op_hides_missing = p.op_hides_missing ∧
    (Enforcement.Shown p i).partial = p.partial ∧
    (Enforcement.Shown p i).verdicts = p.verdicts := by
  unfold Enforcement.Shown; split <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem keeps_with_verdict_simple (p : Pending) (v : server.verdict.Verdict) (item : Option Std.Usize)
    (hv : Worded p → ItemWorded p → ∀ c, v.first = some c → IsDenial (some c.denial))
    (hw : Worded p → Worded (WithVerdict p v item)) : KeepsMasked p (WithVerdict p v item) := by
  cases item with
  | none => exact .same rfl rfl rfl rfl rfl hw
  | some i =>
    have sf := shown_fields {p with verdicts := p.verdicts.set i v} i
    refine ⟨sf.1, sf.2.1, sf.2.2.1, hw, ?_, ?_⟩
    · intro w iw x mx c hc
      rw [WithVerdict, sf.2.2.2, Slice.set_val] at mx
      rcases List.mem_or_eq_of_mem_set mx with mx | rfl
      · exact iw x mx c hc
      · exact hv w iw c hc
    · intro pm w iw _ j dm
      have iw' : ItemWorded {p with verdicts := p.verdicts.set i v} := fun x mx c hc => by
        rw [Slice.set_val] at mx
        rcases List.mem_or_eq_of_mem_set mx with mx | rfl
        · exact iw x mx c hc
        · exact hv w iw c hc
      have w' : Worded {p with verdicts := p.verdicts.set i v} := ⟨w.first, w.batch, w.after, w.needs, w.primary⟩
      let p' : Pending := {p with verdicts := p.verdicts.set i v}
      change DeniedOrMasked (Enforcement.Shown p' i) j
      unfold Enforcement.Shown
      have hpm' : p'.partial = true := pm
      rw [hpm']
      cases hs : (VerdictOf p' (some i)).said with
      | none => exact dm
      | some d =>
        exact denied_or_masked_set_masked (p := p')
          (fallback_or_denial_masked w' (item_worded_said iw' i hs)) dm

private theorem with_verdict_status_ne (p : Pending) (v : server.verdict.Verdict) (j : Std.Usize)
    {k : Nat} (ne : k ≠ j.val) :
    (WithVerdict p v (some j)).statuses.val[k]? = p.statuses.val[k]? :=
  shown_status_ne {p with verdicts := p.verdicts.set j v} j ne

theorem keeps_explained (p : Pending) (item : Option Std.Usize) (group : Std.U8) (order : Std.Usize)
    {d : server.Status} (ok : IsDenial (some d)) :
    KeepsMasked p (Explained p item group order d) := by
  refine keeps_with_verdict_simple p ((VerdictOf p item).with group order d) item (fun w iw c hc => ?_)
    (Says.explained p item group order ok).worded
  unfold server.verdict.Verdict.with at hc
  split at hc
  · cases hc; exact ok
  · cases item with
    | none => exact w.first c hc
    | some i => exact item_worded_at iw i hc

theorem keeps_explained_if (p : Pending) (item : Option Std.Usize) (group : Std.U8) (order : Std.Usize)
    {d : server.Status} (ok : IsDenial (some d)) (P : Prop) [Decidable P] :
    KeepsMasked p (if P then Explained p item group order d else p) := by
  split
  · exact keeps_explained p item group order ok
  · exact .refl p

theorem keeps_deferring (p : Pending) (item : Option Std.Usize) (of : item ≠ none → p.batch_denial ≠ none) :
    KeepsMasked p (Deferring p item) := by
  cases item with
  | none => exact .refl p
  | some i =>
    unfold Deferring; dsimp only
    split
    · exact .refl p
    · exact .same rfl rfl rfl rfl rfl fun w =>
        ⟨w.first, w.batch, fun o e => by cases e; exact ⟨rfl, of nofun⟩, w.needs, w.primary⟩

theorem keeps_refuse (p : Pending) (item : Option Std.Usize) (of : item ≠ none → p.batch_denial ≠ none) :
    KeepsMasked p (RefuseNow p item) := by
  have d1 := keeps_deferring p item of
  have d2 := keeps_with_verdict_simple (Deferring p item) {VerdictOf p item with refused := true} item
    (fun w' iw' c hc => by
      have dv : VerdictOf (Deferring p item) item = VerdictOf p item := deferring_verdict ..
      rw [← dv] at hc
      cases item with
      | none => exact w'.first c hc
      | some i => exact item_worded_at iw' i hc)
    (fun w' => by
      cases item with
      | none => exact ⟨w'.first, w'.batch, w'.after, w'.needs, w'.primary⟩
      | some i =>
        unfold WithVerdict Enforcement.Shown; dsimp only
        split <;> exact ⟨w'.first, w'.batch, w'.after, w'.needs, w'.primary⟩)
  exact d1.trans d2 (deferring_firm p item).sound

theorem keeps_decided (p : Pending) {v : server.verdict.Verdict} (item : Option Std.Usize)
    (same : v.first = (VerdictOf p item).first) (of : item ≠ none → p.batch_denial ≠ none) :
    KeepsMasked p (Decided p v item) := by
  unfold Decided
  cases hv : v.refused with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    refine keeps_with_verdict_simple p v item (fun w iw c hc => ?_) (fun w => ?_)
    · rw [same] at hc
      cases item with
      | none => exact w.first c hc
      | some i => exact item_worded_at iw i hc
    · have s := (Says.decided p item same of).worded w
      unfold Decided at s; rw [hv] at s; exact s
  | true =>
    simp only [ite_true]
    have d1 := keeps_deferring p item of
    have d2 := keeps_with_verdict_simple (Deferring p item) v item
      (fun w' iw' c hc => by
        rw [same, ← deferring_verdict p item item] at hc
        cases item with
        | none => exact w'.first c hc
        | some i => exact item_worded_at iw' i hc)
      (fun w' => by
        cases item with
        | none =>
          have s := (Says.decided p none same of).worded w'
          unfold Decided Deferring at s; rw [hv] at s; exact s
        | some i =>
          unfold WithVerdict; dsimp only
          unfold Enforcement.Shown
          split <;> exact ⟨w'.first, w'.batch, w'.after, w'.needs, w'.primary⟩)
    exact d1.trans d2 (deferring_firm p item).sound

theorem keeps_absent_at {p item addressed q} (h : AbsentAt p addressed item q) :
    KeepsMasked p q := by
  cases item with
  | none =>
    rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact .refl _
    · exact .same rfl rfl rfl rfl rfl fun w => ⟨w.first, w.batch, w.after, w.needs, w.primary⟩
  | some i =>
    unfold AbsentAt AbsentItem at h
    cases hfb : OperationFallback p with
    | some fb =>
      rw [hfb] at h; cases h
      exact ⟨rfl, rfl, rfl,
        fun w => ⟨w.first, w.batch, w.after, w.needs, w.primary⟩,
        fun _ iw => iw,
        fun _ w _ _ j dm => denied_or_masked_set_masked (operation_fallback_masked w hfb) dm⟩
    | none =>
      rw [hfb] at h
      rcases h with ⟨_, rfl⟩ | ⟨_, ⟨_, rfl⟩ | ⟨noDen, rfl⟩⟩
      · exact .same rfl rfl rfl rfl rfl fun w => ⟨w.first, w.batch, w.after, w.needs, w.primary⟩
      · exact .refl _
      · have not_dm (pm : p.partial = true) (rp : Reasoned p) : ¬ DeniedOrMasked p i.val := by
          have no_op : p.op_hides_missing = false := by
            unfold OperationFallback at hfb
            rw [pm] at hfb
            cases hc : p.verdict.concealed with
            | true =>
              have ne := rp.veiled none hc
              unfold Caused VerdictOf at ne
              simp only [hc, ite_true, server.verdict.Verdict.reason] at hfb
              exact (ne (Option.map_eq_none_iff.mp hfb)).elim
            | false =>
              simp only [hc, Bool.false_eq_true, ite_false] at hfb
              cases ho : p.op_hides_missing with
              | false => rfl
              | true => simp [ho] at hfb
          intro dmi
          obtain ⟨s, ats, ms⟩ := dmi
          have hs : IsDenial (some s) := ms.resolve_right fun ⟨oh, _⟩ => Bool.noConfusion (oh.symm.trans no_op)
          have hjoin : p.statuses.val[i.val]?.join = some s := by rw [ats]; rfl
          apply noDen
          rw [hjoin]
          exact (is_denial_iff_denied_slot (some s)).mp hs
        exact ⟨rfl, rfl, rfl,
          fun w => ⟨w.first, w.batch, w.after, w.needs, w.primary⟩,
          fun _ iw => iw,
          fun pm _ _ rp j dm => denied_or_masked_set_other (not_dm pm rp) dm⟩

theorem keeps_lacks {p item addressed q} (h : Lacks p item addressed q)
    (of : item ≠ none → p.batch_denial ≠ none) : KeepsMasked p q :=
  (keeps_decided p (v := (VerdictOf p item).missed) item rfl of).trans (keeps_absent_at h) (missed_firm p item).sound

theorem keeps_loses {p item addressed q} (h : Loses p item addressed q)
    (of : item ≠ none → p.batch_denial ≠ none) : KeepsMasked p q := by
  rcases h with ⟨_, rfl⟩ | ⟨_, h⟩
  · exact keeps_refuse p item of
  · exact keeps_lacks h of

private theorem absent_item_status_ne {p addressed j q} (h : AbsentItem p addressed j q)
    {k : Nat} (ne : k ≠ j.val) : q.statuses.val[k]? = p.statuses.val[k]? := by
  unfold AbsentItem at h
  cases hfb : OperationFallback p with
  | some fb =>
    rw [hfb] at h; cases h
    change (p.statuses.set j _).val[k]? = _
    rw [Slice.set_val, List.getElem?_set_ne (Ne.symm ne)]
  | none =>
    rw [hfb] at h
    rcases h with ⟨_, rfl⟩ | ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
    · rfl
    · rfl
    · change (p.statuses.set j _).val[k]? = _
      rw [Slice.set_val, List.getElem?_set_ne (Ne.symm ne)]

private theorem decided_status_ne (p : Pending) (v : server.verdict.Verdict) (j : Std.Usize)
    {k : Nat} (ne : k ≠ j.val) : (Decided p v (some j)).statuses.val[k]? = p.statuses.val[k]? := by
  unfold Decided
  split
  · rw [with_verdict_status_ne _ _ j ne]
    unfold Deferring; dsimp only; split <;> rfl
  · exact with_verdict_status_ne _ _ j ne

private theorem refuse_status_ne (p : Pending) (j : Std.Usize) {k : Nat} (ne : k ≠ j.val) :
    (RefuseNow p (some j)).statuses.val[k]? = p.statuses.val[k]? := by
  unfold RefuseNow
  rw [with_verdict_status_ne _ _ j ne]
  unfold Deferring; dsimp only; split <;> rfl

private theorem loses_status_ne {p addressed j q} (h : Loses p (some j) addressed q)
    {k : Nat} (ne : k ≠ j.val) : q.statuses.val[k]? = p.statuses.val[k]? := by
  rcases h with ⟨_, rfl⟩ | ⟨_, h⟩
  · exact refuse_status_ne p j ne
  · exact (absent_item_status_ne h ne).trans (decided_status_ne p _ j ne)

/-! ## Introduction of `DeniedOrMasked` from refusals -/

theorem refuse_masked {p : Pending} {i : Std.Usize}
    (pm : p.partial = true) (cause : Caused p (some i)) (at_ : Placed p (some i))
    (w : Worded p) (iw : ItemWorded p) :
    DeniedOrMasked (RefuseNow p (some i)) i.val := by
  have ltV := at_.verdict i rfl
  have ltS := at_.status i rfl
  obtain ⟨c, first⟩ := Option.ne_none_iff_exists'.mp cause
  have hden : IsDenial (some c.denial) := item_worded_at iw i first
  let p' : Pending := {p with verdicts := p.verdicts.set i {VerdictOf p (some i) with refused := true}}
  have said : (VerdictOf p' (some i)).said = some c.denial := by
    have there : VerdictOf p' (some i) = {VerdictOf p (some i) with refused := true} := by
      change ((p.verdicts.set i _).val[i.val]?).getD _ = _
      rw [Slice.set_val, List.getElem?_set_self ltV]; rfl
    rw [there]
    change (VerdictOf p (some i)).first.map (·.denial) = _
    rw [first]; rfl
  have form : RefuseNow p (some i) = Enforcement.Shown p' i := by
    unfold RefuseNow WithVerdict Deferring
    simp only [pm, ite_true]
    dsimp only [p']; rw [pm]
  rw [form]
  unfold Enforcement.Shown
  have p'm : p'.partial = true := pm
  rw [p'm, said]
  refine ⟨(OperationFallback p').getD c.denial, ?_, ?_⟩
  · change (p'.statuses.set i _).val[i.val]? = _
    rw [Slice.set_val]; exact List.getElem?_set_self ltS
  · exact fallback_or_denial_masked ⟨w.first, w.batch, w.after, w.needs, w.primary⟩ hden

theorem denied_masked {p : Pending} {i : Std.Usize}
    (pm : p.partial = true) (at_ : Placed p (some i))
    (w : Worded p) (iw : ItemWorded p) (group order) {d : server.Status} (ok : IsDenial (some d)) :
    DeniedOrMasked (RefuseNow (Explained p (some i) group order d) (some i)) i.val := by
  have k1 := keeps_explained p (some i) group order ok
  exact refuse_masked (k1.mode.trans pm) (explained_caused at_ group order d)
    ((explained_firm p (some i) group order d).placed at_)
    (k1.worded w) (k1.item_worded w iw)

/-! ## Scheduling items: `KeepsMasked` + `SettledMasked` -/

theorem keeps_read_row {a n need p q} (h : ReadRow a n need p q) (ok : IsDenial (some need.denial))
    (of : need.item ≠ none → p.batch_denial ≠ none) : KeepsMasked p q ∧ q.statuses = p.statuses := by
  have s := Says.read_row h ok of
  obtain ⟨_, place, t, at_, d, work, demand, _, needs, add, rfl⟩ := h
  rcases place.2 with ⟨_, e⟩ | ⟨_, ts, e, eq⟩
  · rw [e] at s ⊢; exact ⟨.same rfl rfl rfl rfl rfl s.worded, rfl⟩
  · rw [eq] at s ⊢; exact ⟨.same rfl rfl rfl rfl rfl s.worded, rfl⟩

theorem keeps_reads_concrete {s a c j i n addressed place role p q}
    (h : ReadsConcrete s a c (some j) i n addressed place role p q)
    (of : p.batch_denial ≠ none) :
    KeepsMasked p q ∧ ∀ k, k ≠ j.val → q.statuses.val[k]? = p.statuses.val[k]? := by
  obtain ⟨d, denial, disclose, _, shared, _, row⟩ := h
  have ok := check_denial denial
  let p1 := if role ≠ .Hidden ∧ Group c addressed role = MATCHED ∧ disclose = false then Explained p (some j) UNDISCLOSED i d else p
  let p2 := if role ≠ .Hidden ∧ shared = true then Explained p1 (some j) INDEPENDENT i d else p1
  have k1 : KeepsMasked p p1 := keeps_explained_if p (some j) UNDISCLOSED i ok _
  have k2 : KeepsMasked p1 p2 := keeps_explained_if p1 (some j) INDEPENDENT i ok _
  have f1 : Firm p p1 := by dsimp only [p1]; split; exact explained_firm ..; exact .refl _
  have f2 : Firm p1 p2 := by dsimp only [p2]; split; exact explained_firm ..; exact .refl _
  have of' : p2.batch_denial ≠ none := by rw [f2.batch, f1.batch]; exact of
  obtain ⟨k3, st3⟩ := keeps_read_row row ok (fun _ => of')
  refine ⟨(k1.trans k2 f1.sound).trans k3 (f1.trans f2).sound, fun k ne => ?_⟩
  rw [st3]
  have s1 : p1.statuses.val[k]? = p.statuses.val[k]? := by
    dsimp only [p1]; split; exact with_verdict_status_ne p _ j ne; rfl
  have s2 : p2.statuses.val[k]? = p1.statuses.val[k]? := by
    dsimp only [p2]; split; exact with_verdict_status_ne p1 _ j ne; rfl
  exact s2.trans s1

theorem keeps_obliged {s a m c j i cs place p out}
    (h : ObligationFor s a m c (some j) i cs place p out)
    (of : p.batch_denial ≠ none) :
    KeepsMasked p out.2 ∧ ∀ k, k ≠ j.val → out.2.statuses.val[k]? = p.statuses.val[k]? := by
  obtain ⟨addressed, _, d, denial, work⟩ := h
  have ok := check_denial denial
  cases addr : c.address <;> rw [addr] at work <;> dsimp only at work
  case Concrete n =>
    rcases work with ⟨_, rfl⟩ | ⟨_, _, reads, rfl⟩
    · exact ⟨.refl p, fun _ _ => rfl⟩
    · exact keeps_reads_concrete reads of
  case Wildcard range =>
    rcases work with ⟨_, disclose, _, primary, prime, _, _, w, ⟨ts, add, rfl⟩, rfl⟩ | ⟨_, ⟨_, w, ⟨ts, add, rfl⟩, rfl⟩ | ⟨_, rfl⟩⟩
    · let p1 := if addressed = true ∧ disclose = false ∧ RoleOf c = .Known then Explained p (some j) UNDISCLOSED i d else p
      have k1 : KeepsMasked p p1 := keeps_explained_if p (some j) UNDISCLOSED i ok _
      have f1 : Firm p p1 := by dsimp only [p1]; split; exact explained_firm ..; exact .refl _
      have s2 : Says p1 {p1 with tasks := ts} := Says.pushed add (fun n mn => by
        cases List.mem_singleton.mp (show n ∈ [_] from mn)
        exact ⟨ok, fun _ => by rw [f1.batch]; exact of⟩)
        (fun _ => by obtain ⟨_, _, _, den, _⟩ := prime; exact check_denial den) trivial
      refine ⟨k1.trans (.same rfl rfl rfl rfl rfl s2.worded) f1.sound, fun k ne => ?_⟩
      change p1.statuses.val[k]? = p.statuses.val[k]?
      dsimp only [p1]; split
      · exact with_verdict_status_ne p _ j ne
      · rfl
    · exact ⟨.same rfl rfl rfl rfl rfl (Says.pushed add nofun (fun _ => ok) trivial).worded, fun _ _ => rfl⟩
    · exact ⟨.refl p, fun _ _ => rfl⟩
  all_goals subst work; exact ⟨.refl p, fun _ _ => rfl⟩

/-- For a check `c` of item `i` in partial mode, scheduling either resolves `c` or sets `DeniedOrMasked`. -/
def SettledMasked (s : server.Server) (a : server.Authority) (m : descriptor.Method)
    (target : Option request.Address) (cs : Checks) (i : Std.Usize) (errors : policy.ErrorPolicy)
    (c : request.Check) (q : Pending) : Prop :=
  MethodPreview m c a.rules.val errors .Allowed ∨
  Asked s a m target cs (some i) c q.tasks ∨
  DeniedOrMasked q i.val ∨
  (c.hidden = none ∧ MethodPreview m c a.rules.val errors .Refuse ∧
    ∀ ps, c.address = .Missing ps → DisclosesZero s.store.catalog a.rules.val (Boundaries s) s.errors c.permission.key ps) ∨
  c.hidden ≠ none

theorem SettledMasked.kept {s a m target cs i errors c p q}
    (h : SettledMasked s a m target cs i errors c p)
    (g : Grown p.tasks q.tasks) (k : KeepsMasked p q)
    (pm : p.partial = true) (w : Worded p) (iw : ItemWorded p) (rp : Reasoned p) :
    SettledMasked s a m target cs i errors c q :=
  h.imp_right fun h => h.imp (·.kept g) (·.imp (k.masked pm w iw rp i.val) id)

theorem keeps_absence {s a c j i addressed place p q}
    (h : ExplainsAbsence s a c (some j) i addressed place p q)
    (of : p.batch_denial ≠ none) :
    KeepsMasked p q ∧ (∀ k, k ≠ j.val → q.statuses.val[k]? = p.statuses.val[k]?) ∧
    (p.partial = true → Placed p (some j) → Worded p → ItemWorded p →
      c.hidden = none → ∀ ps, c.address = .Missing ps →
        DisclosesZero s.store.catalog a.rules.val (Boundaries s) s.errors c.permission.key ps ∨
        DeniedOrMasked q j.val) := by
  obtain ⟨d, denial, h⟩ := h
  have ok := check_denial denial
  dsimp only at h
  cases away : Absent c <;> rw [away] at h <;> dsimp only at h
  case Missing rs =>
    rcases h with ⟨yes, rfl⟩ | ⟨_, rfl⟩
    · refine ⟨by split; exact keeps_explained p (some j) _ i ok; exact .refl p,
        fun k ne => by split; exact with_verdict_status_ne p _ j ne; rfl,
        fun _ _ _ _ plain ps e => .inl ?_⟩
      rw [Absent.plain plain, e] at away; cases away; exact yes
    · by_cases plain : c.hidden = none
      · rw [ite_eq_left plain]
        have k1 := keeps_explained p (some j) (if addressed then UNDISCLOSED else INDEPENDENT) i ok
        have f1 := explained_firm p (some j) (if addressed then UNDISCLOSED else INDEPENDENT) i d
        have k2 := keeps_refuse (Explained p (some j) (if addressed then UNDISCLOSED else INDEPENDENT) i d) (some j)
          (fun _ => by rw [f1.batch]; exact of)
        refine ⟨k1.trans k2 f1.sound,
          fun k ne => (refuse_status_ne _ j ne).trans (with_verdict_status_ne p _ j ne),
          fun pm at_ w iw _ _ _ => .inr (denied_masked pm at_ w iw _ i ok)⟩
      · rw [ite_eq_right plain]
        have k1 := keeps_explained p (some j) (if addressed then UNDISCLOSED else INDEPENDENT) i ok
        have f1 := explained_firm p (some j) (if addressed then UNDISCLOSED else INDEPENDENT) i d
        have k2 := keeps_decided (Explained p (some j) (if addressed then UNDISCLOSED else INDEPENDENT) i d)
          (v := (VerdictOf (Explained p (some j) (if addressed then UNDISCLOSED else INDEPENDENT) i d) (some j)).veiled) (some j) rfl
          (fun _ => by rw [f1.batch]; exact of)
        exact ⟨k1.trans k2 f1.sound,
          fun k ne => (decided_status_ne _ _ j ne).trans (with_verdict_status_ne p _ j ne),
          fun _ _ _ _ hpl => (plain hpl).elim⟩
  case Concrete parent =>
    rcases h with ⟨_, row⟩ | ⟨_, rfl⟩
    · obtain ⟨k, st⟩ := keeps_reads_concrete row of
      exact ⟨k, st, fun _ _ _ _ plain ps e => by rw [Absent.plain plain, e] at away; cases away⟩
    · exact ⟨.refl _, fun _ _ => rfl, fun _ _ _ _ plain ps e => by rw [Absent.plain plain, e] at away; cases away⟩
  all_goals
    subst h
    exact ⟨.refl _, fun _ _ => rfl, fun _ _ _ _ plain ps e => by rw [Absent.plain plain, e] at away; cases away⟩

theorem keeps_one {s a m target c j i cs place p out}
    (h : ScheduleOne s a m c (some j) i cs place p out)
    (here : Near m target cs place) (mc : c ∈ cs.val) (at_ : Placed p (some j))
    (o : OuterFirst p) (of : p.batch_denial ≠ none) :
    KeepsMasked p out.2 ∧ (∀ k, k ≠ j.val → out.2.statuses.val[k]? = p.statuses.val[k]?) ∧
    (p.partial = true → Worded p → ItemWorded p → Reasoned p → out.1 = .Ok () →
      SettledMasked s a m target cs j p.errors c out.2) := by
  obtain ⟨addressed, own, q, first, view, preview, h⟩ := h
  obtain ⟨k1, st1, abs_m⟩ := keeps_absence first of
  obtain ⟨adds1, _, _⟩ := absence (m := m) (cs := cs) first at_ (fun _ => o)
  have sameErr : q.errors = p.errors := by rw [adds1.reported.same]
  rw [sameErr] at preview
  have at' := adds1.firm.placed at_
  have o' := adds1.firm.ordered o
  have of' : q.batch_denial ≠ none := by rw [adds1.firm.batch]; exact of
  rcases h with ⟨plain, h⟩ | ⟨veiled, ⟨holds, r⟩, pursued, r', last, rfl⟩
  · cases view with
    | Allowed => subst h; exact ⟨k1, st1, fun _ _ _ _ _ => .inl preview⟩
    | Refuse =>
      subst h
      refine ⟨k1, st1, fun pm w iw _ _ => ?_⟩
      by_cases dm : DeniedOrMasked q j.val
      · exact .inr (.inr (.inl dm))
      · exact .inr (.inr (.inr (.inl ⟨plain, preview, fun ps e => (abs_m pm at_ w iw plain ps e).resolve_right dm⟩)))
    | Pending =>
      obtain ⟨k2, st2⟩ := keeps_obliged h of'
      obtain ⟨_, asked⟩ := obliged (target := target) h here mc at' (fun _ => o')
      exact ⟨k1.trans k2 adds1.firm.sound, fun k ne => (st2 k ne).trans (st1 k ne), fun _ _ _ _ ok => .inr (.inl (asked ok))⟩
  · have k2 : KeepsMasked q r ∧ Firm q r ∧ ∀ k, k ≠ j.val → r.statuses.val[k]? = q.statuses.val[k]? := by
      rcases pursued with ⟨_, e⟩ | ⟨_, h⟩
      · cases e; exact ⟨.refl _, .refl _, fun _ _ => rfl⟩
      cases view with
      | Allowed => cases h; exact ⟨.refl _, .refl _, fun _ _ => rfl⟩
      | Refuse => cases h; exact ⟨.refl _, .refl _, fun _ _ => rfl⟩
      | Pending =>
        obtain ⟨⟨u, r'⟩, h, e⟩ := h
        cases e
        obtain ⟨ko, sto⟩ := keeps_obliged h of'
        exact ⟨ko, (obliged (target := target) h .nowhere mc at' (fun _ => o')).1.firm, sto⟩
    have of'' : r.batch_denial ≠ none := by rw [k2.2.1.batch]; exact of'
    rcases last with ⟨_, rfl⟩ | ⟨_, lost⟩
    · exact ⟨k1.trans k2.1 adds1.firm.sound, fun k ne => (k2.2.2 k ne).trans (st1 k ne),
        fun _ _ _ _ _ => .inr (.inr (.inr (.inr veiled)))⟩
    · exact ⟨(k1.trans k2.1 adds1.firm.sound).trans (keeps_loses lost (fun _ => of'')) (adds1.firm.trans k2.2.1).sound,
        fun k ne => (loses_status_ne lost ne).trans ((k2.2.2 k ne).trans (st1 k ne)),
        fun _ _ _ _ _ => .inr (.inr (.inr (.inr veiled)))⟩

theorem keeps_walked_checks {s a m target j cs place n xs p out}
    (walk : Walk (fun i c => ScheduleOne s a m c (some j) i cs place) n xs p out)
    (here : Near m target cs place) (mine : ∀ x ∈ xs, x ∈ cs.val) (at_ : Placed p (some j))
    (o : OuterFirst p) (of : p.batch_denial ≠ none) :
    KeepsMasked p out.2 ∧ (∀ k, k ≠ j.val → out.2.statuses.val[k]? = p.statuses.val[k]?) ∧
    (p.partial = true → Worded p → ItemWorded p → Reasoned p → out.1 = .Ok () →
      ∀ c ∈ xs, SettledMasked s a m target cs j p.errors c out.2) := by
  induction walk with
  | nil => exact ⟨.refl _, fun _ _ => rfl, fun _ _ _ _ _ _ m => absurd m List.not_mem_nil⟩
  | @more i n x xs p t out _ head tail ih =>
    obtain ⟨k1, st1, first⟩ := keeps_one head here (mine x List.mem_cons_self) at_ o of
    obtain ⟨adds1, _, _⟩ := one head here (mine x List.mem_cons_self) at_ (fun _ => o)
    obtain ⟨adds2, _, _⟩ := walked_checks tail here (fun y my => mine y (List.mem_cons_of_mem _ my))
      (adds1.firm.placed at_) (fun _ => adds1.firm.ordered o)
    obtain ⟨k2, st2, rest⟩ := ih (fun y my => mine y (List.mem_cons_of_mem _ my))
      (adds1.firm.placed at_) (adds1.firm.ordered o) (by rw [adds1.firm.batch]; exact of)
    refine ⟨k1.trans k2 adds1.firm.sound, fun k ne => (st2 k ne).trans (st1 k ne), fun pm w iw rp ok c mem => ?_⟩
    have sameErr : t.errors = p.errors := by have := adds1.reported.same; dsimp only at this; rw [this]
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (first pm w iw rp rfl).kept adds2.grown k2 (k1.mode.trans pm) (k1.worded w) (k1.item_worded w iw) (adds1.firm.sound rp)
    · exact sameErr ▸ rest (k1.mode.trans pm) (k1.worded w) (k1.item_worded w iw) (adds1.firm.sound rp) ok c mem
  | stop _ head =>
    obtain ⟨k1, st1, _⟩ := keeps_one head here (mine _ List.mem_cons_self) at_ o of
    exact ⟨k1, st1, nofun⟩

theorem keeps_scheduled {s a m target hidden cs j p out}
    (h : Scheduled s a m target hidden cs (some j) p out)
    (at_ : Placed p (some j)) (o : OuterFirst p) (of : p.batch_denial ≠ none) :
    KeepsMasked p out.2 ∧ (∀ k, k ≠ j.val → out.2.statuses.val[k]? = p.statuses.val[k]?) ∧
    (p.partial = true → Worded p → ItemWorded p → Reasoned p → out.1 = .Ok () →
      ∀ c ∈ cs.val, SettledMasked s a m target cs j p.errors c out.2) := by
  obtain ⟨place, here, q, marks, walk⟩ := h
  have here : Near m target cs place := by
    rcases here with ⟨_, rfl⟩ | ⟨_, here⟩
    · exact .nowhere
    · exact fun n near => ⟨place, here, near⟩
  have ⟨k1, f1, st1, err1⟩ : KeepsMasked p q ∧ Firm p q ∧ (∀ k, k ≠ j.val → q.statuses.val[k]? = p.statuses.val[k]?) ∧ q.errors = p.errors := by
    rcases marks with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨keeps_decided p (v := (VerdictOf p (some j)).missed) (some j) rfl (fun _ => of),
        missed_firm p (some j), fun k ne => decided_status_ne p _ j ne, by unfold MissNow; rw [(decided_judged ..).same]⟩
    · exact ⟨.refl _, .refl _, fun _ _ => rfl, rfl⟩
  obtain ⟨k2, st2, rest⟩ := keeps_walked_checks walk here (fun _ => id) (f1.placed at_) (f1.ordered o) (by rw [f1.batch]; exact of)
  refine ⟨k1.trans k2 f1.sound, fun k ne => (st2 k ne).trans (st1 k ne), fun pm w iw rp ok c mc => ?_⟩
  rw [← err1]
  exact rest (k1.mode.trans pm) (k1.worded w) (k1.item_worded w iw) (f1.sound rp) ok c mc

/-! ## Batch passes: `ScheduleItems`, `MaskUnboundItems`, `RequestsResources`, `Destinations`, `AddPartial` -/

/-- Item `i` is either `DeniedOrMasked` or all of its checks are `SettledMasked`. -/
def OwesMasked (s : server.Server) (a : server.Authority) (m : descriptor.Method)
    (errors : policy.ErrorPolicy) (q : Pending) (i : Nat) (it : request.Item) : Prop :=
  DeniedOrMasked q i ∨ ∃ j : Std.Usize, j.val = i ∧
    ∀ c ∈ it.checks.val, SettledMasked s a m it.address it.checks j errors c q

theorem OwesMasked.kept {s a m errors p q i it} (h : OwesMasked s a m errors p i it)
    (g : Grown p.tasks q.tasks) (k : KeepsMasked p q)
    (pm : p.partial = true) (w : Worded p) (iw : ItemWorded p) (rp : Reasoned p) :
    OwesMasked s a m errors q i it :=
  h.imp (k.masked pm w iw rp i) fun ⟨j, e, all⟩ =>
    ⟨j, e, fun c mc => (all c mc).kept g k pm w iw rp⟩

theorem keeps_items_asked {s a m n xs p} {out : Decisions}
    (h : Pass (ScheduleItem s a m) (fun q => (· = (true, q))) n xs p out)
    (o : OuterFirst p) (of : p.batch_denial ≠ none)
    (places : p.verdicts.val.length = p.statuses.val.length)
    (slots : p.effects.val.length = p.statuses.val.length)
    (len : n + xs.length ≤ p.statuses.val.length) :
    KeepsMasked p out.2 ∧ Follows p out.2 ∧
    (out.1 = true → p.partial = true → Worded p → ItemWorded p → Reasoned p →
      (∀ k, n ≤ k → DeniedOrMasked p k ∨ Review (p.statuses.val[k]?.join)) →
      ∀ (k : Nat) it, xs[k]? = some it → OwesMasked s a m p.errors out.2 (n + k) it) := by
  have put {p : Pending} {i : Std.Usize} (places : p.verdicts.val.length = p.statuses.val.length)
      (slots : p.effects.val.length = p.statuses.val.length) (lt : i.val < p.statuses.val.length) :
      Placed p (some i) :=
    ⟨fun _ e => by cases e; rw [places]; exact lt, fun _ e => by cases e; exact lt,
     fun _ e => by cases e; rw [slots]; exact lt⟩
  induction h with
  | endAt e => cases e; exact ⟨.refl _, .refl _, fun _ _ _ _ _ _ k it at_ => by simp at at_⟩
  | stop at_ step =>
    rw [List.length_cons] at len
    obtain ⟨_, _, ⟨_, ⟨u, r⟩, sch, e⟩ | ⟨_, e⟩⟩ := step
    · cases u with
      | Ok _ => cases e
      | Err d =>
        dsimp only at e
        cases hrp : r.partial <;> simp [hrp] at e
        subst e
        exact ⟨(keeps_scheduled sch (put places slots (by omega)) o of).1,
          (all_asked sch (put places slots (by omega)) (fun _ => o)).1.follows, nofun⟩
    · cases e
  | @more n x p t xs out i at_ step tail ih =>
    rw [List.length_cons] at len
    obtain ⟨status, slot, step'⟩ := step
    have here : KeepsMasked p t ∧ Follows p t ∧ (∀ k, k ≠ i.val → t.statuses.val[k]? = p.statuses.val[k]?) ∧
        (p.partial = true → Worded p → ItemWorded p → Reasoned p →
          (∀ k, n ≤ k → DeniedOrMasked p k ∨ Review (p.statuses.val[k]?.join)) →
          OwesMasked s a m p.errors t n x) := by
      rcases step' with ⟨_, ⟨u, r⟩, sch, e⟩ | ⟨no, e⟩
      · obtain ⟨adds, _, _, _⟩ := all_asked sch (put places slots (by omega)) (fun _ => o)
        obtain ⟨ks, stS, settled_m⟩ := keeps_scheduled sch (put places slots (by omega)) o of
        cases u with
        | Ok _ =>
          cases e
          exact ⟨ks, adds.follows, stS, fun pm w iw rp _ => .inr ⟨i, at_, settled_m pm w iw rp rfl⟩⟩
        | Err d =>
          dsimp only at e
          cases hrp : r.partial with
          | false => simp [hrp] at e
          | true =>
            simp only [hrp, ite_true, Sum.inl.injEq] at e
            subst e
            have hd : IsDenial (some d) := scheduled_error sch (fun _ => of)
            have km : KeepsMasked r (MarkItem r i ((OperationFallback r).getD d)) :=
              ⟨rfl, rfl, rfl,
               fun w => ⟨w.first, w.batch, w.after, w.needs, w.primary⟩,
               fun _ iw => iw,
               fun _ w _ _ j dm => denied_or_masked_set_masked (fallback_or_denial_masked w hd) dm⟩
            refine ⟨ks.trans km adds.firm.sound, adds.follows.trans (.mark r i _), fun k ne => ?_, fun pm w iw rp _ => .inl ?_⟩
            · change (r.statuses.set i _).val[k]? = _
              rw [Slice.set_val, List.getElem?_set_ne (Ne.symm ne)]
              exact stS k ne
            · have ltS : i.val < r.statuses.val.length := by rw [adds.follows.slots]; omega
              refine ⟨(OperationFallback r).getD d, ?_, fallback_or_denial_masked (ks.worded w) hd⟩
              change (r.statuses.set i _).val[n]? = _
              rw [Slice.set_val, ← at_]; exact List.getElem?_set_self ltS
      · cases e
        refine ⟨.refl _, .refl _, fun _ _ => rfl, fun _ _ _ _ rm => .inl ?_⟩
        rw [← at_]
        refine (rm i.val (by omega)).resolve_right fun rv => no ?_
        rw [slot] at rv; exact rv
    obtain ⟨kTail, fTail, rest⟩ := ih (here.2.1.ordered o) (by rw [here.2.1.batch]; exact of)
      (by rw [here.2.1.places, here.2.1.slots]; exact places)
      (by rw [here.2.1.proposals, here.2.1.slots]; exact slots)
      (by rw [here.2.1.slots]; omega)
    refine ⟨here.1.trans kTail here.2.1.sound, here.2.1.trans fTail, fun ok pm w iw rp rm k it atk => ?_⟩
    cases k with
    | zero =>
      cases Option.some.inj atk
      exact (here.2.2.2 pm w iw rp rm).kept fTail.grown kTail (here.1.mode.trans pm) (here.1.worded w)
        (here.1.item_worded w iw) (here.2.1.sound rp)
    | succ k =>
      have e : n + (k + 1) = n + 1 + k := by omega
      rw [e, ← here.2.1.errors]
      refine rest ok (here.1.mode.trans pm) (here.1.worded w) (here.1.item_worded w iw) (here.2.1.sound rp)
        (fun j hj => ?_) k it (by simpa using atk)
      have hne : j ≠ i.val := by omega
      rcases rm j (by omega) with dm | rv
      · exact .inl (here.1.masked pm w iw rp j dm)
      · right; rw [here.2.2.1 j hne]; exact rv

theorem keeps_mask_unbound {m plan p q} (h : BatchSetup.MaskUnboundItems m plan p q) :
    KeepsMasked p q ∧ (Reasoned p → Reasoned q) := by
  suffices go : ∀ {n xs x y},
      Pass (BatchSetup.MaskUnboundTurn m (OperationFallback p)) (fun a b => b = a) n xs x y →
      KeepsMasked x y ∧ (Reasoned x → Reasoned y) from go h
  intro n xs x y hp
  induction hp with
  | endAt e => cases e; exact ⟨.refl _, id⟩
  | stop _ step => obtain ⟨_, _, bad⟩ := step; cases bad
  | @more _ _ s0 t0 _ _ j _ step _ ih =>
    obtain ⟨_, one, e⟩ := step
    cases e
    have stepK : KeepsMasked s0 t0 ∧ (Reasoned s0 → Reasoned t0) := by
      rcases one with ⟨⟨⟨o, ato, hf⟩, _⟩, ⟨_, ho⟩ | ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩⟩ | ⟨_, rfl⟩
      · have not_dm : ¬ DeniedOrMasked s0 j.val := by
          rintro ⟨st, at_, ms⟩
          rw [ato] at at_; cases Option.some.inj at_
          exact faulty_not_masked hf ms
        cases hr : (VerdictOf s0 (some j)).reason with
        | none => rw [hr] at ho; subst ho; exact ⟨.refl _, id⟩
        | some d =>
          rw [hr] at ho; subst ho
          exact ⟨⟨rfl, rfl, rfl,
            fun w => ⟨w.first, w.batch, w.after, w.needs, w.primary⟩,
            fun _ iw => iw,
            fun _ _ _ _ _ dm => denied_or_masked_set_other not_dm dm⟩,
            (failed_firm s0 j _).sound⟩
      · have not_dm : ¬ DeniedOrMasked s0 j.val := by
          rintro ⟨st, at_, ms⟩
          rw [ato] at at_; cases Option.some.inj at_
          exact faulty_not_masked hf ms
        exact ⟨⟨rfl, rfl, rfl,
          fun w => ⟨w.first, w.batch, w.after, w.needs, w.primary⟩,
          fun _ iw => iw,
          fun _ _ _ _ _ dm => denied_or_masked_set_other not_dm dm⟩,
          (failed_firm s0 j _).sound⟩
      · exact ⟨.refl _, id⟩
      · exact ⟨.refl _, id⟩
    exact ⟨stepK.1.trans ih.1 stepK.2, fun rp => ih.2 (stepK.2 rp)⟩

theorem keeps_requested {s a m plan region diag p q}
    (h : RequestsResources s a m plan region diag p q)
    (ok : IsDenial (some diag)) (of : p.batch_denial ≠ none)
    (o : OuterFirst p) (at_ : ∀ i : Std.Usize, i.val < plan.items.val.length → Placed p (some i)) :
    KeepsMasked p q := by
  have adds : Adds m plan.operation p q := requested h o at_
  have same := adds.reported.same
  have hst : q.statuses = p.statuses ∧ q.verdicts = p.verdicts := by
    have go_pres : ∀ {x n d item addr y}, RequestsPresence x n d item addr y → y.statuses = x.statuses ∧ y.verdicts = x.verdicts := by
      intro x n d item addr y hp
      obtain ⟨_, place, _, _, _, _, rfl⟩ := hp
      rcases place.2 with ⟨_, e⟩ | ⟨_, _, _, eq⟩
      · rw [e]; exact ⟨rfl, rfl⟩
      · rw [eq]; exact ⟨rfl, rfl⟩
    have go_named : ∀ {cat m U item addr cs d x y}, RequestsNamed cat m U item addr cs d x y →
        y.statuses = x.statuses ∧ y.verdicts = x.verdicts := fun rn =>
      rn.rel (R := fun x y => y.statuses = x.statuses ∧ y.verdicts = x.verdicts)
        (fun _ => ⟨rfl, rfl⟩) (fun a b => ⟨b.1.trans a.1, b.2.trans a.2⟩) (fun _ hp => go_pres hp)
    have go_op : ∀ {x y}, RequestsByOperation s.store.catalog m plan x y →
        y.statuses = x.statuses ∧ y.verdicts = x.verdicts := fun ⟨_, _, rn⟩ => go_named rn
    have go_par : ∀ {x y}, RequestsParent x s.store.catalog plan diag y →
        y.statuses = x.statuses ∧ y.verdicts = x.verdicts := by
      intro x y hp
      unfold RequestsParent at hp
      repeat' split at hp
      all_goals first
        | exact hp.elim (fun h => go_pres h.2) (fun h => h.2 ▸ ⟨rfl, rfl⟩)
        | (subst hp; exact ⟨rfl, rfl⟩)
    rcases h with ⟨_, rfl⟩ | ⟨_, whole, _, r, op, t, items, last⟩
    · exact ⟨rfl, rfl⟩
    have h1 := op.elim (fun h => go_op h.2) (fun h => h.2 ▸ ⟨rfl, rfl⟩)
    have h2 : t.statuses = r.statuses ∧ t.verdicts = r.verdicts := by
      suffices ∀ {n xs x y}, Pass (ItemRowTurn s.store.catalog m plan whole (OperationFallback p).isSome diag) (fun a b => b = a) n xs x y →
          y.statuses = x.statuses ∧ y.verdicts = x.verdicts from this items
      intro n xs x y hp
      induction hp with
      | endAt e => cases e; exact ⟨rfl, rfl⟩
      | stop _ step => obtain ⟨_, _, bad⟩ := step; cases bad
      | more _ step _ ih =>
        obtain ⟨_, row, e⟩ := step; cases e
        have hr := row.elim (fun h => go_named h.2) (fun h => h.2 ▸ ⟨rfl, rfl⟩)
        exact ⟨ih.1.trans hr.1, ih.2.trans hr.2⟩
    have h3 := last.elim (fun h => go_par h.2) (fun h => h.2 ▸ ⟨rfl, rfl⟩)
    exact ⟨(h3.1.trans h2.1).trans h1.1, (h3.2.trans h2.2).trans h1.2⟩
  exact .same (by rw [same]) (by rw [same]) (by rw [same]) hst.1 hst.2 (rows_say h ok of).worded

theorem keeps_destinations {c m n xs p q}
    (h : Pass (DestinationTurn c m) (fun q => (· = q)) n xs p q) : KeepsMasked p q := by
  induction h with
  | endAt e => cases e; exact .refl _
  | stop _ step => rcases step with ⟨_, _, _, bad⟩ | ⟨_, bad⟩ <;> cases bad
  | @more n it s t xs q i _ step _ ih =>
    have stepF : Follows s t := destination_turn step
    have stepT : Trails s t := by
      rcases step with ⟨free, r, hd, e⟩ | ⟨_, e⟩ <;> cases e
      · exact destinations_trail (.more rfl (.inl ⟨free, t, hd, rfl⟩) (.endAt rfl))
      · exact .refl _
    have stepK : KeepsMasked s t := by
      rcases step with ⟨free, r, hd, e⟩ | ⟨_, e⟩ <;> cases e
      · have not_dm : ¬ DeniedOrMasked s i.val := by
          rintro ⟨st, at_, _⟩; rw [free] at at_; cases at_
        have dest_same : ∀ {p0 target id out}, Destination p0 c m target it.checks id (some i) out →
            out.2.domain = p0.domain ∧ out.2.op_hides_missing = p0.op_hides_missing ∧
            out.2.partial = p0.partial ∧ out.2.statuses = p0.statuses ∧ out.2.verdicts = p0.verdicts := by
          intro p0 target id out hdest
          have col_same : ∀ {ty par nm diag mv o}, Collision p0 c ty par nm (some i) diag mv o →
              o.2.domain = p0.domain ∧ o.2.op_hides_missing = p0.op_hides_missing ∧
              o.2.partial = p0.partial ∧ o.2.statuses = p0.statuses ∧ o.2.verdicts = p0.verdicts := by
            intro ty par nm diag mv o hc
            obtain ⟨ps, _, hc⟩ := hc
            cases ps with
            | none => cases hc; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
            | some _ => obtain ⟨_, _, _, ⟨_, _, rfl⟩, rfl⟩ := hc; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
          unfold Destination at hdest
          cases at_ : m.address <;> rw [at_] at hdest <;> dsimp only at hdest
          · rcases hdest with ⟨_, _, _, _, _, _, ⟨_, h1⟩ | ⟨_, _, _, _, _, h1⟩⟩ | ⟨_, h1⟩
            · rcases h1 with ⟨_, _, _, rfl⟩ | ⟨_, ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, hc⟩⟩
              · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
              · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
              · exact col_same hc
            · exact col_same h1
            · cases h1; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
          · rcases hdest with ⟨_, h1⟩ | ⟨_, h1⟩
            · cases target <;> dsimp only at h1
              case Concrete => obtain ⟨_, _, hc⟩ := h1; exact col_same hc
              all_goals obtain ⟨_, _, _, _, rfl⟩ := h1; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
            · cases h1; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        have settle_k : ∀ {u : Update Pending},
            (u.2.domain = s.domain ∧ u.2.op_hides_missing = s.op_hides_missing ∧
              u.2.partial = s.partial ∧ u.2.statuses = s.statuses ∧ u.2.verdicts = s.verdicts) →
            (Worded s → Worded (Enforcement.Settle i u)) → KeepsMasked s (Enforcement.Settle i u) := by
          intro u ⟨hd1, hd2, hd3, hd4, hd5⟩ hw
          unfold Enforcement.Settle at hw ⊢
          cases hu : u.1 with
          | Ok _ =>
            rw [hu] at hw; dsimp only at hw
            exact .same hd1 hd2 hd3 hd4 hd5 hw
          | Err e =>
            rw [hu] at hw; dsimp only at hw ⊢
            exact ⟨hd1, hd2, hd3, hw, fun _ iw => by unfold ItemWorded MarkItem; rw [hd5]; exact iw,
              fun _ _ _ _ j dm => by
                have dm' : DeniedOrMasked u.2 j := by
                  obtain ⟨st, ats, ms⟩ := dm
                  exact ⟨st, by rw [hd4]; exact ats, by unfold MaskedStatus at ms ⊢; rw [hd1, hd2]; exact ms⟩
                have not_dm' : ¬ DeniedOrMasked u.2 i.val := fun ⟨st, ats, ms⟩ => not_dm ⟨st, by rw [← hd4]; exact ats, by
                  unfold MaskedStatus at ms ⊢; rw [← hd1, ← hd2]; exact ms⟩
                exact denied_or_masked_set_other not_dm' dm'⟩
        unfold ItemDestination at hd
        cases at_ : it.address <;> rw [at_] at hd <;> dsimp only at hd
        · rcases hd with ⟨_, rfl⟩ | ⟨_, ⟨_, rfl⟩ | ⟨_, _, _, _, hdest, rfl⟩⟩
          · exact ⟨rfl, rfl, rfl, stepT.worded, fun _ iw => iw,
              fun _ _ _ _ _ dm => denied_or_masked_set_other not_dm dm⟩
          · exact .refl _
          · exact settle_k (dest_same hdest) stepT.worded
        · obtain ⟨_, hdest, rfl⟩ := hd
          exact settle_k (dest_same hdest) stepT.worded
      · exact .refl _
    exact stepK.trans ih stepF.sound

/-! ## Evidence transitions: `KeepsMasked` on `AppliesFor`, plus `answered_masked` -/

theorem keeps_need_seen {row absent n p q} (h : ObservesNeed row absent n p q)
    (ok : IsDenial (some n.denial)) (of : n.item ≠ none → p.batch_denial ≠ none) : KeepsMasked p q := by
  have kKept : KeepsMasked p (Kept p n) := keeps_explained_if p n.item n.group n.order ok (n.addressed = false ∧ n.group = INDEPENDENT)
  have fKept : Firm p (Kept p n) := by unfold Kept; split; exact explained_firm ..; exact .refl _
  have of' : n.item ≠ none → (Kept p n).batch_denial ≠ none := fun ne => by rw [fKept.batch]; exact of ne
  rcases h with ⟨_, ⟨_, h⟩ | ⟨_, rfl⟩⟩ | ⟨_, h⟩
  · exact keeps_lacks h of
  · exact .refl _
  rcases h with ⟨_, rfl⟩ | ⟨_, ⟨_, h⟩ | ⟨_, ⟨_, ⟨_, rfl⟩ | ⟨_, h⟩⟩ | ⟨_, rfl⟩⟩⟩
  · exact .refl _
  · exact keeps_loses h of
  · exact kKept
  · exact kKept.trans (keeps_loses h of') fKept.sound
  · unfold Denies; split
    · have k1 := keeps_explained p n.item n.group n.order ok
      have f1 := explained_firm p n.item n.group n.order n.denial
      exact k1.trans (keeps_decided _ (v := (VerdictOf _ n.item).veiled) n.item rfl fun ne => by rw [f1.batch]; exact of ne) f1.sound
    · have k1 := keeps_explained p n.item n.group n.order ok
      have f1 := explained_firm p n.item n.group n.order n.denial
      exact k1.trans (keeps_refuse _ n.item fun ne => by rw [f1.batch]; exact of ne) f1.sound

theorem keeps_needs_seen {row absent k ns p q} (h : Through (fun _ => ObservesNeed row absent) k ns p q)
    (ok : ∀ n ∈ ns, IsDenial (some n.denial) ∧ (n.item ≠ none → p.batch_denial ≠ none))
    (at_ : ∀ x ∈ ns, Placed p x.item) (o : ∀ x ∈ ns, x.item ≠ none → OuterFirst p) : KeepsMasked p q := by
  induction h with
  | nil => exact .refl _
  | cons _ step _ ih =>
    have first := need_seen step (at_ _ List.mem_cons_self) (o _ List.mem_cons_self)
    have k1 := keeps_need_seen step (ok _ List.mem_cons_self).1 (ok _ List.mem_cons_self).2
    refine k1.trans (ih (fun x mx => ⟨(ok x (List.mem_cons_of_mem _ mx)).1, fun ne => by rw [first.batch]; exact (ok x (List.mem_cons_of_mem _ mx)).2 ne⟩)
      (fun x mx => first.placed (at_ x (List.mem_cons_of_mem _ mx)))
      (fun x mx ne => first.ordered (o x (List.mem_cons_of_mem _ mx) ne))) first.sound

theorem keeps_shared_denials {item ns} : ∀ {p}, (∀ n ∈ ns, IsDenial (some n.denial)) → KeepsMasked p (SharedDenials item p ns) := by
  unfold SharedDenials
  induction ns with
  | nil => exact fun _ => .refl _
  | cons n ns ih =>
    intro p ok
    simp only [List.foldl_cons]
    split
    · exact (keeps_explained p item INDEPENDENT n.order (ok n List.mem_cons_self)).trans
        (ih fun x mx => ok x (List.mem_cons_of_mem _ mx)) (explained_firm ..).sound
    · exact ih fun x mx => ok x (List.mem_cons_of_mem _ mx)

theorem keeps_explains_shared {item n p q} (h : ExplainsShared item n p q) (w : Worded p) :
    KeepsMasked p q := by
  obtain ⟨i, _, rfl⟩ := h
  split
  · rename_i t at_
    exact keeps_shared_denials fun x mx => (w.needs t (List.mem_of_getElem? at_) x mx).1
  · exact .refl _

theorem keeps_filled {t p n q} (h : Fills t p n (.Ok (), q)) : KeepsMasked p q := by
  rcases h with ⟨_, ⟨_, eq⟩ | ⟨_, eq⟩⟩ | ⟨_, eq⟩ <;> cases eq <;>
    exact .same rfl rfl rfl rfl rfl fun w => ⟨w.first, w.batch, w.after, w.needs, w.primary⟩

theorem keeps_searched {t p key range rows q} (h : ResolvesMatches t p key range rows (.Ok (), q))
    (w : Worded p) (needs : ∀ n ∈ t.needs.val, IsDenial (some n.denial) ∧ (n.item ≠ none → p.batch_denial ≠ none))
    (primary : IsDenial (some t.denial)) : KeepsMasked p q := by
  unfold ResolvesMatches at h
  cases at_ : t.needs.val with
  | nil => rw [at_] at h; cases h
  | cons n ns =>
    rw [at_] at h
    obtain ⟨ok, of⟩ := needs n (at_ ▸ List.mem_cons_self)
    dsimp only at h
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · rcases h with ⟨_, h⟩ | ⟨_, bad⟩
      case inr => cases bad
      match rows, h with
      | [], ⟨_, h, eq⟩ => cases eq; exact keeps_loses h of
      | [_], .inl ⟨_, h⟩ => exact keeps_filled h
      | [_], .inr ⟨_, _, h, eq⟩ => cases eq; exact keeps_loses h of
      | _ :: _ :: _, ⟨alerts, _, _, h, eq⟩ =>
        cases eq
        have k0 : KeepsMasked p {p with alerts} := .same rfl rfl rfl rfl rfl fun w => ⟨w.first, w.batch, w.after, w.needs, w.primary⟩
        exact k0.trans (keeps_loses h of) (Later.alerted p alerts).sound
    unfold KnownMatches at h
    match rows, h with
    | [], ⟨r, h, eq⟩ =>
      cases eq
      have f1 : Firm p (if n.addressed then p else Explained p n.item INDEPENDENT n.order n.denial) := by
        split; exact .refl _; exact explained_firm ..
      have k1' : KeepsMasked p (if n.addressed then p else Explained p n.item INDEPENDENT n.order n.denial) := by
        split; exact .refl _; exact keeps_explained p n.item INDEPENDENT n.order ok
      have of' : n.item ≠ none → (if n.addressed then p else Explained p n.item INDEPENDENT n.order n.denial).batch_denial ≠ none :=
        fun ne => by rw [f1.batch]; exact of ne
      rcases h with ⟨_, h⟩ | ⟨_, rfl⟩
      · exact k1'.trans (keeps_loses h of') f1.sound
      · exact k1'.trans (keeps_refuse _ n.item of') f1.sound
    | [row], h =>
      rcases h with ⟨_, r, seen, h⟩ | ⟨_, bad⟩
      case inr => cases bad
      have ⟨ks, fs⟩ : KeepsMasked p r ∧ Later p r := by
        split at seen
        · exact ⟨keeps_explains_shared seen w, explains_later seen⟩
        · exact ⟨seen ▸ .refl _, seen ▸ .refl _⟩
      rcases h with ⟨_, h⟩ | ⟨_, eq⟩
      · exact ks.trans (keeps_filled h) fs.sound
      · cases eq
        have k2 := keeps_explained r n.item (if n.addressed then MATCHED else INDEPENDENT) n.order ok
        have f2 := explained_firm r n.item (if n.addressed then MATCHED else INDEPENDENT) n.order n.denial
        exact (ks.trans k2 fs.sound).trans (keeps_refuse _ n.item fun ne => by rw [f2.batch, fs.batch]; exact of ne) (fs.toFirm.trans f2).sound
    | _ :: _ :: _, h =>
      rcases h with ⟨_, r, ⟨alerts, _, h⟩, eq⟩ | ⟨_, bad⟩
      case inr => cases bad
      cases eq
      have k0 : KeepsMasked p {p with alerts} := .same rfl rfl rfl rfl rfl fun w => ⟨w.first, w.batch, w.after, w.needs, w.primary⟩
      have f0 : Later p {p with alerts} := .alerted p alerts
      split at h
      · obtain ⟨r, seen, rfl⟩ := h
        have both : Worded r ∧ KeepsMasked {p with alerts} r ∧ Later {p with alerts} r :=
          seen.rel (R := fun a b => Worded a → Worded b ∧ KeepsMasked a b ∧ Later a b)
            (fun _ wa => ⟨wa, .refl _, .refl _⟩)
            (fun f g wa =>
              have ⟨wb, kab, lab⟩ := f wa
              have ⟨wc, kbc, lbc⟩ := g wb
              ⟨wc, kab.trans kbc lab.sound, lab.trans lbc⟩)
            (fun hs wa =>
              have k := keeps_explains_shared hs wa
              ⟨k.worded wa, k, explains_later hs⟩)
            (k0.worded w)
        have k1 := k0.trans both.2.1 f0.sound
        have l1 := f0.trans both.2.2
        have k2 := keeps_explained r n.item MATCHED FirstSlot primary
        have f2 := explained_firm r n.item MATCHED FirstSlot t.denial
        exact (k1.trans k2 l1.sound).trans (keeps_refuse _ n.item fun ne => by rw [f2.batch, l1.batch]; exact of ne) (l1.toFirm.trans f2).sound
      · subst h
        have k2 := keeps_explained {p with alerts} n.item INDEPENDENT n.order ok
        have f2 := explained_firm {p with alerts} n.item INDEPENDENT n.order n.denial
        exact (k0.trans k2 f0.sound).trans (keeps_refuse _ n.item fun ne => by rw [f2.batch, f0.batch]; exact of ne) (f0.toFirm.trans f2).sound

theorem keeps_records_failures {domain slots fs r out} (h : RecordsFailures domain slots fs (r, out))
    {i : Nat} {st : server.Status} (ats : slots.val[i]? = some (some st)) :
    out.val[i]? = some (some st) := by
  generalize eq : ((r, out) : BatchUpdate) = o at h
  induction h with
  | nil => cases eq; exact ats
  | @accepted slots j s rest o free _ ih =>
    have ne : j.val ≠ i := fun hje => by
      subst hje; rw [free.1] at ats; cases ats
    have ats' : (slots.set j (some s)).val[i]? = some (some st) := by
      rw [Slice.set_val, List.getElem?_set_ne ne]; exact ats
    exact ih ats' eq
  | refused => cases eq; exact ats

theorem keeps_applies {p t e q} (h : AppliesFor p t e (.Ok (), q)) (here : t ∈ p.tasks.val)
    (w : Worded p) (rp : Reasoned p) (live : ¬ Skippable p t) (unref : p.verdict.refused = false) :
    KeepsMasked p q := by
  unfold AppliesFor at h
  cases work : t.work <;> cases e <;> simp only [work] at h
  case Read.Row d row =>
    rcases h with ⟨_, r, walk, eq⟩ | ⟨_, h⟩
    · cases eq
      exact keeps_needs_seen walk (w.needs t here)
        (fun x mx => (rp.needs t here x mx).place) (fun x mx => (rp.needs t here x mx).outer)
    · cases h
  case HandlerPolicy.Policy | DeploymentPolicy.Policy =>
    rw [PolicyReport.passed h |>.2.2.2]; exact .refl p
  case Resolve.Matches =>
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · exact keeps_searched h w (w.needs t here) (w.primary t here)
    · cases h
  case FilterParents.Parents | FilterItems.Items =>
    rcases h with ⟨_, r, _, h⟩ | ⟨_, h⟩
    · cases r <;> cases h
      exact .same rfl rfl rfl rfl rfl fun w => ⟨w.first, w.batch, w.after, w.needs, w.primary⟩
    · cases h
  case Destination.Destination parent id ranges item row =>
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    case inr => cases h
    cases present : row.row <;> rw [present] at h <;> dsimp only at h
    case Member =>
      obtain ⟨s, _, h⟩ := h
      unfold CollisionUpdate at h
      cases item with
      | none => cases h
      | some j =>
        rcases h with ⟨mode, h⟩ | ⟨_, h⟩ <;> cases h
        have no_slot : ¬ ∃ s', p.statuses.val[j.val]? = some (some s') := by
          unfold Skippable at live
          rw [unref, work] at live
          exact live
        have not_dm : ¬ DeniedOrMasked p j.val := fun ⟨s', ats, _⟩ => no_slot ⟨s', ats⟩
        exact ⟨rfl, rfl, rfl,
          fun w => ⟨w.first, w.batch, w.after, w.needs, w.primary⟩,
          fun _ iw => iw,
          fun _ _ _ _ _ dm => denied_or_masked_set_other not_dm dm⟩
    all_goals
      obtain ⟨_, result, _, _, h⟩ := h
      cases result <;> cases h
      exact .same rfl rfl rfl rfl rfl fun w => ⟨w.first, w.batch, w.after, w.needs, w.primary⟩
  case PartialBatch.Batch =>
    rcases h with ⟨_, r, statuses, records, eq⟩ | ⟨_, h⟩
    · cases eq
      exact ⟨rfl, rfl, rfl,
        fun w => ⟨w.first, w.batch, w.after, w.needs, w.primary⟩,
        fun _ iw => iw,
        fun _ _ _ _ j ⟨st, ats, ms⟩ => ⟨st, keeps_records_failures records ats, ms⟩⟩
    · cases h
  all_goals cases h

/-! ## Answering one item task in partial mode -/

theorem need_judged_masked {row absent n p q i}
    (h : JudgesNeed row absent n p q) (on : n.item = some i)
    (at_ : Placed p (some i))
    (pm : p.partial = true) (w : Worded p) (iw : ItemWorded p) (ok : IsDenial (some n.denial)) :
    n.role = .Witness ∨ Passes p n.key row ∨ DeniedOrMasked q i.val ∨
      n.role = .Hidden ∨ absent = true ∧ n.disclose = true := by
  rcases h with ⟨passes, rfl⟩ | ⟨_, ⟨veiled, _⟩ | ⟨_, ⟨⟨gone, tell, _⟩, h⟩ | ⟨_, rfl⟩⟩⟩
  · exact .inr (.inl passes)
  · exact .inr (.inr (.inr (.inl veiled)))
  · rcases h with ⟨only, rfl⟩ | ⟨_, _⟩
    · exact .inl only
    · exact .inr (.inr (.inr (.inr ⟨gone, tell⟩)))
  · unfold Denies
    split
    · exact .inl ‹_›
    · unfold Noted; rw [on]
      exact .inr (.inr (.inl (denied_masked pm at_ w iw n.group n.order ok)))

theorem searched_masked {t : server.flow.Task} {p key range rows q n ns i}
    (h : ResolvesMatches t p key range rows (.Ok (), q)) (only : t.needs.val = n :: ns)
    (work : t.work = .Resolve key range) (on : n.item = some i) (sound : Sound p t n)
    (pm : p.partial = true) (w : Worded p) (iw : ItemWorded p)
    (ok : IsDenial (some n.denial)) (primary : IsDenial (some t.denial)) :
    (∃ row, rows = [row] ∧ ParentCandidate p range row ∧ Passes p key row) ∨
    DeniedOrMasked q i.val ∨ n.role = .Hidden ∨ rows = [] ∧ n.disclose = true := by
  obtain ⟨at_, o, excuse⟩ := sound
  rw [on] at at_ o excuse
  unfold ResolvesMatches at h
  rw [only] at h
  rcases h with ⟨veiled, h⟩ | ⟨open_, h⟩
  · exact .inr (.inr (.inl veiled))
  unfold KnownMatches at h
  match rows, h with
  | [], ⟨r, h, eq⟩ =>
    cases eq
    rcases h with ⟨tell, _⟩ | ⟨shy, rfl⟩
    · exact .inr (.inr (.inr ⟨rfl, tell⟩))
    · have k1 : KeepsMasked p (if n.addressed then p else Explained p (some i) INDEPENDENT n.order n.denial) := by
        split; exact .refl _; exact keeps_explained p (some i) INDEPENDENT n.order ok
      have f1 : Firm p (if n.addressed then p else Explained p (some i) INDEPENDENT n.order n.denial) := by
        split; exact .refl _; exact explained_firm ..
      have cause : Caused (if n.addressed then p else Explained p (some i) INDEPENDENT n.order n.denial) (some i) := by
        cases own : n.addressed with
        | true => rw [ite_eq_left rfl]; exact excuse ⟨_, _, work⟩ open_ own (Bool.eq_false_iff.mpr shy)
        | false => rw [ite_eq_right Bool.false_ne_true]; exact explained_caused at_ _ _ _
      rw [on]
      exact .inr (.inl (refuse_masked (k1.mode.trans pm) cause (f1.placed at_) (k1.worded w) (k1.item_worded w iw)))
  | [row], h =>
    rcases h with ⟨fits, r, first, h⟩ | ⟨_, bad⟩
    case inr => cases bad
    have ⟨k1, f1⟩ : KeepsMasked p r ∧ Later p r := by
      split at first
      · exact ⟨keeps_explains_shared first w, explains_later first⟩
      · exact ⟨first ▸ .refl _, first ▸ .refl _⟩
    rcases h with ⟨passes, _⟩ | ⟨_, eq⟩
    · exact .inl ⟨row, rfl, fits row List.mem_cons_self, passes⟩
    · cases eq
      rw [on]
      exact .inr (.inl (denied_masked (k1.mode.trans pm) (f1.placed at_) (k1.worded w) (k1.item_worded w iw)
        (if n.addressed then MATCHED else INDEPENDENT) n.order ok))
  | _ :: _ :: _, h =>
    rcases h with ⟨_, r, ⟨alerts, _, h⟩, eq⟩ | ⟨_, bad⟩
    case inr => cases bad
    cases eq
    have k0 : KeepsMasked p {p with alerts} := .same rfl rfl rfl rfl rfl fun w => ⟨w.first, w.batch, w.after, w.needs, w.primary⟩
    have f0 : Later p {p with alerts} := .alerted p alerts
    split at h
    · obtain ⟨r, seen, rfl⟩ := h
      have both : Worded r ∧ KeepsMasked {p with alerts} r ∧ Later {p with alerts} r :=
        seen.rel (R := fun a b => Worded a → Worded b ∧ KeepsMasked a b ∧ Later a b)
          (fun _ wa => ⟨wa, .refl _, .refl _⟩)
          (fun f g wa =>
            have ⟨wb, kab, lab⟩ := f wa
            have ⟨wc, kbc, lbc⟩ := g wb
            ⟨wc, kab.trans kbc lab.sound, lab.trans lbc⟩)
          (fun hs wa =>
            have k := keeps_explains_shared hs wa
            ⟨k.worded wa, k, explains_later hs⟩)
          (k0.worded w)
      have k1 := k0.trans both.2.1 f0.sound
      have l1 := f0.trans both.2.2
      rw [on]
      exact .inr (.inl (denied_masked (k1.mode.trans pm) (l1.placed at_) (k1.worded w) (k1.item_worded w iw) MATCHED FirstSlot primary))
    · subst h
      rw [on]
      exact .inr (.inl (denied_masked (k0.mode.trans pm) (f0.placed at_) (k0.worded w) (k0.item_worded w iw) INDEPENDENT n.order ok))

/-! ## Walking a run while tracking `Waits` and `KeepsMasked` -/

/-- A task was visited while every step along the run satisfied `KeepsMasked`. -/
def VisitedMasked (p f : Pending) (E : List Evidence) (t : server.flow.Task) : Prop :=
  (∃ q, Later p q ∧ Later q f ∧ KeepsMasked p q ∧ KeepsMasked q f ∧ Skippable q t) ∨
  ∃ e ∈ E, ∃ q q', Later p q ∧ Later q' f ∧ KeepsMasked p q ∧ KeepsMasked q' f ∧ AppliesFor q t e (.Ok (), q')

theorem VisitedMasked.after {p q f E E' t} (h : VisitedMasked q f E t) (l : Later p q)
    (k : KeepsMasked p q) (sub : ∀ e ∈ E, e ∈ E') : VisitedMasked p f E' t := by
  rcases h with ⟨r, a, b, ka, kb, c⟩ | ⟨e, m, r, r', a, b, ka, kb, c⟩
  · exact .inl ⟨r, l.trans a, b, k.trans ka l.sound, kb, c⟩
  · exact .inr ⟨e, sub e m, r, r', l.trans a, b, k.trans ka l.sound, kb, c⟩

theorem KeepsMasked.cursor (p : Pending) (i : Std.Usize) : KeepsMasked p {p with cursor := i} :=
  .same rfl rfl rfl rfl rfl fun w => ⟨w.first, w.batch, w.after, w.needs, w.primary⟩

theorem advanced_masked {p reply} (h : Advances p reply) (E : List Evidence) :
    ∃ i : Std.Usize, Ends True {p with cursor := i} reply ∧
      ∀ (j : Nat) t, p.cursor.val ≤ j → j < i.val → p.tasks.val[j]? = some t →
        VisitedMasked p {p with cursor := i} E t := by
  obtain ⟨i, next, ends⟩ := h
  have stop : p.tasks.val.length ≤ i.val ∨ ∃ t, p.tasks.val[i.val]? = some t ∧ ¬ Skippable p t :=
    next.stop.symm.imp_left (by omega)
  refine ⟨i, ?_, fun j t from_ lt at_ => .inl ⟨p, .refl p, .cursor p i, .refl p, .cursor p i, next.skipped j from_ lt t at_⟩⟩
  match reply, ends with
  | .Ok (.Ready _), ⟨pre, over, gives⟩ => exact ⟨over, pre, gives⟩
  | .Ok (.Pending _), ⟨pre, lt, eq⟩ => exact ⟨eq.symm, fun _ => ⟨pre, stop.resolve_left (Nat.not_le_of_lt lt)⟩⟩
  | .Err _, ⟨s, pre, eq⟩ => exact .inl ⟨s, pre, eq, stop⟩

theorem walked_masked_run {p E ready rest} (h : Histories p E (.Ok (.Ready ready)) rest)
    (rp : Reasoned p) (w : Worded p) (waits : Waits p) :
    ∃ f, Later p f ∧ KeepsMasked p f ∧ Final f ready ∧
      ∀ (j : Nat) t, p.cursor.val ≤ j → p.tasks.val[j]? = some t → VisitedMasked p f E t := by
  generalize eqReply : (.Ok (.Ready ready) : Reply) = reply at h
  suffices go : ∀ {p E reply rest}, Histories p E reply rest → reply = .Ok (.Ready ready) →
      Reasoned p → Worded p → Waits p →
      ∃ f, Later p f ∧ KeepsMasked p f ∧ Final f ready ∧
        ∀ (j : Nat) t, p.cursor.val ≤ j → p.tasks.val[j]? = some t → VisitedMasked p f E t from
    go h eqReply.symm rp w waits
  intro p E reply rest h
  induction h with
  | waiting => intro eq; cases eq
  | refused => intro eq; cases eq
  | @released p e ready' tail used =>
    intro eq rp w waits
    cases eq
    obtain ⟨⟨_ | _, q⟩, used, more⟩ := used
    · obtain ⟨i, inc, adv⟩ := more
      have frame := used.answered
      obtain ⟨t, at_, ap⟩ := used
      have stepL := applied ap (List.mem_of_getElem? at_) rp
      obtain ⟨k, ends, all⟩ := advanced_masked adv tail
      have fin : Final {q with cursor := k} ready := ends
      have unref : p.verdict.refused = false := by
        cases hr : p.verdict.refused with
        | false => rfl
        | true =>
          have later : Later p {q with cursor := k} := stepL.trans (.cursor q k)
          exact (fin.granted ⟨later.refused hr, later.caused none (rp.refused hr)⟩).elim
      have live : ¬ Skippable p t := by
        obtain ⟨_, t', at', hlive⟩ := waits
        cases at_.symm.trans at'; exact hlive
      have stepK := keeps_applies ap (List.mem_of_getElem? at_) w rp live unref
      have lAll : Later p {q with cursor := k} := stepL.trans (.cursor q k)
      have kAll : KeepsMasked p {q with cursor := k} := stepK.trans (.cursor q k) stepL.sound
      refine ⟨_, lAll, kAll, fin, fun j u from_ au => ?_⟩
      have lt : j < k.val := Nat.lt_of_lt_of_le (by rw [← lAll.tasks] at *; exact (List.getElem?_eq_some_iff.mp au).1) fin.over
      by_cases same : p.cursor.val = j
      · subst same; cases at_.symm.trans au
        exact .inr ⟨e, List.mem_cons_self, p, q, .refl p, .cursor q k, .refl p, .cursor q k, ap⟩
      · refine (all j u ?_ lt (by change q.tasks.val[j]? = _; rw [stepL.tasks]; exact au)).after
          (stepL.trans (.cursor q i)) (stepK.trans (.cursor q i) stepL.sound) fun _ m => List.mem_cons_of_mem _ m
        change i.val ≤ j; rw [inc, frame.cursor]; omega
    · cases more
  | @advanced p e next tail reply remaining used rest ih =>
    intro eq rp w waits
    obtain ⟨⟨_ | _, q⟩, used, more⟩ := used
    · obtain ⟨i, inc, adv⟩ := more
      have frame := used.answered
      obtain ⟨t, at_, ap⟩ := used
      have stepL := applied ap (List.mem_of_getElem? at_) rp
      obtain ⟨k, ⟨rfl, waits'⟩, seen⟩ := advanced_masked adv tail
      have wQ : Worded q := (applied_says ap (List.mem_of_getElem? at_) w).worded w
      have wNext : Worded {q with cursor := k} := ⟨wQ.first, wQ.batch, wQ.after, wQ.needs, wQ.primary⟩
      have rpNext : Reasoned {q with cursor := k} := (stepL.trans (.cursor q k)).sound rp
      obtain ⟨f, lRest, kRest, fin, all⟩ := ih eq rpNext wNext (waits' trivial)
      have lFirst : Later p {q with cursor := k} := stepL.trans (.cursor q k)
      have lAll : Later p f := lFirst.trans lRest
      have unref : p.verdict.refused = false := by
        cases hr : p.verdict.refused with
        | false => rfl
        | true => exact (fin.granted ⟨lAll.refused hr, lAll.caused none (rp.refused hr)⟩).elim
      have live : ¬ Skippable p t := by
        obtain ⟨_, t', at', hlive⟩ := waits
        cases at_.symm.trans at'; exact hlive
      have stepK := keeps_applies ap (List.mem_of_getElem? at_) w rp live unref
      have kFirst : KeepsMasked p {q with cursor := k} := stepK.trans (.cursor q k) stepL.sound
      refine ⟨f, lAll, kFirst.trans kRest lFirst.sound, fin, fun j u from_ au => ?_⟩
      by_cases below : j < k.val
      · by_cases same : p.cursor.val = j
        · subst same; cases at_.symm.trans au
          exact .inr ⟨e, List.mem_cons_self, p, q, .refl p, (Later.cursor q k).trans lRest,
            .refl p, (KeepsMasked.cursor q k).trans kRest (Later.cursor q k).sound, ap⟩
        · have v1 : VisitedMasked p {q with cursor := k} (e :: tail) u :=
            (seen j u (by change i.val ≤ j; rw [inc, frame.cursor]; omega) below
              (by change q.tasks.val[j]? = _; rw [stepL.tasks]; exact au)).after
              (stepL.trans (.cursor q i)) (stepK.trans (.cursor q i) stepL.sound) fun _ m => List.mem_cons_of_mem _ m
          rcases v1 with ⟨r, a, b, ka, kb, c⟩ | ⟨x, m, r, r', a, b, ka, kb, c⟩
          · exact .inl ⟨r, a, b.trans lRest, ka, kb.trans kRest b.sound, c⟩
          · exact .inr ⟨x, m, r, r', a, b.trans lRest, ka, kb.trans kRest b.sound, c⟩
      · exact (all j u (Nat.le_of_not_lt below) (by rw [lFirst.tasks]; exact au)).after lFirst kFirst fun _ m => List.mem_cons_of_mem _ m
    · cases more

theorem carried_masked {p reply E ready} (h : Advances p reply) (rp : Reasoned p) (w : Worded p)
    (zero : p.cursor.val = 0) (used : Consume Resumes E reply (.Ok (.Ready ready)) []) :
    ∃ f, Later p f ∧ KeepsMasked p f ∧ Final f ready ∧
      ∀ (j : Nat) t, p.tasks.val[j]? = some t → VisitedMasked p f E t := by
  obtain ⟨i, ends, all⟩ := advanced_masked h E
  match reply, used with
  | .Ok (.Ready ready'), ⟨e, _⟩ =>
    cases e
    have fin : Final {p with cursor := i} ready := ends
    refine ⟨_, .cursor p i, .cursor p i, fin, fun j t at_ =>
      all j t (by omega) (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp at_).1 fin.over) at_⟩
  | .Err _, ⟨e, _⟩ => cases e
  | .Ok (.Pending next), used =>
    obtain ⟨eq, waits⟩ := ends
    subst eq
    have wNext : Worded {p with cursor := i} := ⟨w.first, w.batch, w.after, w.needs, w.primary⟩
    obtain ⟨f, lRest, kRest, fin, rest⟩ := walked_masked_run used (rp.moved rfl rfl rfl rfl rfl (Nat.le_refl _)) wNext (waits trivial)
    refine ⟨f, (Later.cursor p i).trans lRest, (KeepsMasked.cursor p i).trans kRest (Later.cursor p i).sound, fin, fun j t at_ => ?_⟩
    by_cases below : j < i.val
    · rcases all j t (by omega) below at_ with ⟨r, a, b, ka, kb, c⟩ | ⟨x, m, r, r', a, b, ka, kb, c⟩
      · exact .inl ⟨r, a, b.trans lRest, ka, kb.trans kRest b.sound, c⟩
      · exact .inr ⟨x, m, r, r', a, b.trans lRest, ka, kb.trans kRest b.sound, c⟩
    · exact (rest j t (Nat.le_of_not_lt below) at_).after (.cursor p i) (.cursor p i) fun _ m => m

theorem answered_masked {s a m plan p f E target cs i c t ready}
    (l : Launched s a m plan p) (mem : t ∈ p.tasks.val) (asks : Asks s a m target cs (some i) c t)
    (v : VisitedMasked p f E t) (fin : Final f ready)
    (pm : p.partial = true) (w : Worded p) (iw : ItemWorded p)
    (permits : Selectors.Permits a.credential c.permission) :
    Granted s a m E c ∨ Vanished s a E c ∨ DeniedOrMasked f i.val := by
  have some_ : p.tasks.val ≠ [] := List.ne_nil_of_mem mem
  have skipped {q} (before : Later p q) (after : Later q f) (kb : KeepsMasked p q) (ka : KeepsMasked q f)
      (skip : Skippable q t) :
      ((∃ d, t.work = .Read d) ∨ (∃ k r, t.work = .Resolve k r) ∨ (∃ k r, t.work = .FilterParents k r)) →
      t.needs.val ≠ [] ∧ ∀ need ∈ t.needs.val, need.item = some i → DeniedOrMasked f i.val := fun kinds => by
    unfold Skippable at skip
    by_cases refused : q.verdict.refused = true
    · exact (fin.granted (after.turned nofun ⟨refused, (before.sound l.reasoned).1 refused⟩)).elim
    · rw [ite_eq_right refused] at skip
      have all : t.needs.val ≠ [] ∧ ∀ need ∈ t.needs.val, SettledNeed q t need := by
        rcases kinds with ⟨_, w⟩ | ⟨_, _, w⟩ | ⟨_, _, w⟩ <;> rw [w] at skip <;> exact skip
      refine ⟨all.1, fun need mn on => ?_⟩
      obtain ⟨j, it, denied, _⟩ := all.2 need mn
      cases Option.some.inj (on.symm.trans it)
      obtain ⟨st, _, _, _, at_, eqf⟩ := denied
      have dm : DeniedOrMasked q i.val := ⟨st, Option.join_eq_some_iff.mp at_, .inl ⟨_, _, _, by rw [eqf]; rfl⟩⟩
      exact ka.masked (kb.mode.trans pm) (kb.worded w) (kb.item_worded w iw) (before.sound l.reasoned) i.val dm
  unfold Asks at asks
  cases addr : c.address <;> rw [addr] at asks <;> dsimp only at asks
  case Concrete n =>
    obtain ⟨⟨d, work, path⟩, need, mn, key, on, role, discloses, _⟩ := asks
    rcases v with ⟨q, before, after, kb, ka, skip⟩ | ⟨e, me, q, q', before, after, kb, ka, h⟩
    · exact .inr (.inr ((skipped before after kb ka skip (.inl ⟨d, work⟩)).2 need mn on))
    · unfold AppliesFor at h
      cases e <;> simp only [work] at h
      case Row row =>
        rcases h with ⟨⟨same, rev⟩, _, h, eq⟩ | ⟨_, h⟩
        case inr => cases h
        cases eq
        have hmemQ : t ∈ q.tasks.val := by rw [before.tasks]; exact mem
        have sound := (before.sound l.reasoned).needs t hmemQ
        have wQ := kb.worded w
        have find_need : ∀ {k ns x y}, Through (fun _ => ObservesNeed row (AbsentRow row)) k ns x y →
            (∀ z ∈ ns, IsDenial (some z.denial) ∧ (z.item ≠ none → x.batch_denial ≠ none)) →
            (∀ z ∈ ns, Placed x z.item) → (∀ z ∈ ns, z.item ≠ none → OuterFirst x) →
            need ∈ ns →
            ∃ r r', Later x r ∧ Later r' y ∧ KeepsMasked x r ∧ KeepsMasked r' y ∧ ObservesNeed row (AbsentRow row) need r r' := by
          intro k ns x y th
          induction th with
          | nil => intro _ _ _ m; cases m
          | cons _ step tail ih =>
            intro oks ats os m
            have l1 := need_seen step (ats _ List.mem_cons_self) (os _ List.mem_cons_self)
            have k1 := keeps_need_seen step (oks _ List.mem_cons_self).1 (oks _ List.mem_cons_self).2
            rcases List.mem_cons.mp m with rfl | m
            · have l2 := (needs_seen tail (fun u mu => l1.placed (ats u (List.mem_cons_of_mem _ mu)))
                (fun u mu ne => l1.ordered (os u (List.mem_cons_of_mem _ mu) ne))).1
              have k2 := keeps_needs_seen tail
                (fun u mu => ⟨(oks u (List.mem_cons_of_mem _ mu)).1, fun ne => by rw [l1.batch]; exact (oks u (List.mem_cons_of_mem _ mu)).2 ne⟩)
                (fun u mu => l1.placed (ats u (List.mem_cons_of_mem _ mu)))
                (fun u mu ne => l1.ordered (os u (List.mem_cons_of_mem _ mu) ne))
              exact ⟨_, _, .refl _, l2, .refl _, k2, step⟩
            · obtain ⟨r, r', la, lb, kka, kkb, obs⟩ := ih
                (fun u mu => ⟨(oks u (List.mem_cons_of_mem _ mu)).1, fun ne => by rw [l1.batch]; exact (oks u (List.mem_cons_of_mem _ mu)).2 ne⟩)
                (fun u mu => l1.placed (ats u (List.mem_cons_of_mem _ mu)))
                (fun u mu ne => l1.ordered (os u (List.mem_cons_of_mem _ mu) ne)) m
              exact ⟨r, r', l1.trans la, lb, k1.trans kka l1.sound, kkb, obs⟩
        obtain ⟨r, r', hTo, hFrom, kTo, kFrom, observed⟩ := find_need h (wQ.needs t hmemQ)
          (fun x mx => (sound x mx).place) (fun x mx => (sound x mx).outer) mn
        have way := before.trans hTo
        have end_ := hFrom.trans after
        have kWay := kb.trans kTo before.sound
        have kEnd := kFrom.trans ka hFrom.sound
        have named : row.name.path = n.path := same.trans path
        have rev' : row.revision = r.revision := rev.trans hTo.revision.symm
        have lStep := need_seen observed (hTo.placed (sound need mn).place) (fun ne => hTo.ordered ((sound need mn).outer ne))
        rcases need_judged_masked (observed.judges (role ▸ RoleOf.not_subject c)) on
            (by rw [← on]; exact hTo.placed (sound need mn).place)
            (kWay.mode.trans pm) (kWay.worded w) (kWay.item_worded w iw) (wQ.needs t hmemQ need mn).1 with
          bad | passes | dm | veiled | ⟨gone, tell⟩
        · exact (RoleOf.not_witness c (role.symm.trans bad)).elim
        · refine .inl ⟨permits, ?_⟩
          rw [addr]
          exact .inr ⟨row, me, named, by rw [← key]; exact shown_row l some_ way rev' passes⟩
        · have kObs := keeps_need_seen observed (wQ.needs t hmemQ need mn).1 (fun ne => by rw [hTo.batch]; exact (wQ.needs t hmemQ need mn).2 ne)
          exact .inr (.inr (kEnd.masked (lStep.mode.trans (kWay.mode.trans pm))
            (kObs.worded (kWay.worded w))
            (kObs.item_worded (kWay.worded w) (kWay.item_worded w iw))
            (lStep.sound (way.sound l.reasoned)) i.val dm))
        · exact .inr (.inl ⟨permits, .inl (hidden_role (role.symm.trans veiled))⟩)
        · refine .inr (.inl ⟨permits, .inr ?_⟩)
          rw [addr]
          exact ⟨discloses tell, row, me, named, rev'.trans (way.revision.trans l.revision), gone⟩
      all_goals cases h
  case Wildcard pat =>
    rcases asks with ⟨res, work, need, only, on, role, discloses, _⟩ | ⟨search, work, none_⟩
    · have mn : need ∈ t.needs.val := by rw [only]; exact List.mem_cons_self
      rcases v with ⟨q, before, after, kb, ka, skip⟩ | ⟨e, me, q, q', before, after, kb, ka, h⟩
      · exact .inr (.inr ((skipped before after kb ka skip (.inr (.inl ⟨_, _, work⟩))).2 need mn on))
      unfold AppliesFor at h
      cases e <;> simp only [work] at h
      case Matches rev rows =>
        rcases h with ⟨same, h⟩ | ⟨_, h⟩
        case inr => cases h
        have rev' : rev = a.revision := same.trans (before.revision.trans l.revision)
        have hmemQ : t ∈ q.tasks.val := by rw [before.tasks]; exact mem
        have stepL := (searched h only work ((before.sound l.reasoned).needs t hmemQ need mn)).1
        have stepK := keeps_searched h (kb.worded w) ((kb.worded w).needs t hmemQ) ((kb.worded w).primary t hmemQ)
        rcases searched_masked h only work on ((before.sound l.reasoned).needs t hmemQ need mn)
            (kb.mode.trans pm) (kb.worded w) (kb.item_worded w iw)
            ((kb.worded w).needs t hmemQ need mn).1 ((kb.worded w).primary t hmemQ) with
          ⟨row, all, ⟨here, binds⟩, passes⟩ | dm | veiled | ⟨all, tell⟩
        · refine .inl ⟨permits, ?_⟩
          rw [addr]
          exact .inr (.inl ⟨res, rows, row, rev' ▸ me, all, binds, shown_row l some_ before here passes⟩)
        · exact .inr (.inr (ka.masked (stepK.mode.trans (kb.mode.trans pm))
            (stepK.worded (kb.worded w)) (stepK.item_worded (kb.worded w) (kb.item_worded w iw))
            (stepL.sound (before.sound l.reasoned)) i.val dm))
        · exact .inr (.inl ⟨permits, .inl (hidden_role (role.symm.trans veiled))⟩)
        · refine .inr (.inl ⟨permits, .inr ?_⟩)
          rw [addr]
          exact ⟨res, discloses tell, rows, rev' ▸ me, all⟩
      all_goals cases h
    · refine .inl ⟨permits, ?_⟩
      rw [addr]
      rcases v with ⟨q, before, after, kb, ka, skip⟩ | ⟨e, me, q, q', before, after, kb, ka, h⟩
      · exact ((skipped before after kb ka skip (.inr (.inr ⟨_, _, work⟩))).1 none_).elim
      unfold AppliesFor at h
      cases e <;> simp only [work] at h
      case Parents rev rows =>
        rcases h with ⟨same, h⟩ | ⟨_, h⟩
        · exact .inr (.inr ⟨search, rows, same.trans (before.revision.trans l.revision) ▸ me⟩)
        · cases h
      all_goals cases h

/-! ## Extracting the partial-batch item invariant from `Prepare` -/

/-- What `first_look` leaves of item `k` in partial mode: either `DeniedOrMasked` or `Review ∧ Open`. -/
private theorem first_look_masked {b : BatchSetup} {n xs v q}
    (h : Pass b.Turn b.Finish n xs v q) (sized : BatchSetup.Sized n v) (clean : Unjudged v)
    (marked : ∀ it ∈ xs, Marked it.checks.val) (wInit : Worded b.initial) :
    (∃ w, Unjudged w ∧ q = b.deferred (b.frame w)) ∨
    ∃ w : BatchSetup.Slots, Unjudged w ∧ BatchSetup.Sized (n + xs.length) w ∧
      (v.2.1.val <+: w.2.1.val) ∧
      (∀ (k : Nat) it, xs[k]? = some it →
        DeniedOrMasked (b.frame w) (n + k) ∨
        ∃ st, w.2.1.val[n + k]? = some st ∧ Review st ∧
          Open b.server b.method b.authority it
            (ReportsUnbindable b.region it b.authority.rules.val (Boundaries b.server)) (st ≠ none)) ∧
      b.Finish w q := by
  induction h with
  | endAt fin => exact .inr ⟨_, clean, by simpa using sized, List.prefix_refl _, by simp, fin⟩
  | @stop _ _ s0 _ _ _ _ step =>
    obtain ⟨_, _, hd, _, _, _, ⟨_, e⟩ | ⟨_, _, _, _, _, _, _, _, _, e⟩⟩ := step
    · cases e; exact .inl ⟨(s0.1, s0.2.1, s0.2.2.1, s0.2.2.2.1, hd || s0.2.2.2.2), clean, rfl⟩
    · cases e
  | @more n x v t xs q i _ step _ ih =>
    obtain ⟨u, _, hd, _, st, status, ⟨_, e⟩ | ⟨kept, sts, es, order, eo, e, proposed, effects, ee, eq⟩⟩ := step
    · cases e
    cases eq
    have sized' : BatchSetup.Sized (n + 1) (effects, sts, order, u || v.2.2.2.1, hd || v.2.2.2.2) := by
      constructor
      · change effects.val.length = _; rw [ee, List.length_append, sized.effects]; rfl
      · change sts.val.length = _; rw [es, List.length_append, sized.status]; rfl
      · change order.val.length = _; rw [eo, List.length_append, sized.order]; rfl
    have clean' : Unjudged (effects, sts, order, u || v.2.2.2.1, hd || v.2.2.2.2) := fun x mx => by
      change x ∈ order.val at mx
      rw [eo] at mx
      exact (List.mem_append.mp mx).elim (clean x) fun mx => ⟨_, List.mem_singleton.mp mx⟩
    rcases ih sized' clean' (fun it mt => marked it (List.mem_cons_of_mem _ mt)) with h | ⟨w, fresh, sizes, ws, all, fin⟩
    · exact .inl h
    dsimp only at ws
    refine .inr ⟨w, fresh, ?_, (es ▸ List.prefix_append ..).trans ws, fun k it at_ => ?_, fin⟩
    · rw [List.length_cons, show n + (xs.length + 1) = n + 1 + xs.length by omega]; exact sizes
    · cases k with
      | zero =>
        cases Option.some.inj at_
        have atn : w.2.1.val[n + 0]? = some (ItemFallback b.opFallback st x u) := by
          obtain ⟨tail, htail⟩ := ws
          rw [← htail, es, Nat.add_zero, ← sized.status, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
        have orig := opened status (marked _ List.mem_cons_self)
        unfold ItemFallback at atn
        cases hfb : b.opFallback with
        | none =>
          rw [hfb] at atn; dsimp only at atn
          rcases orig with hden | ⟨hrv, hop, _⟩
          · left
            cases st with
            | none => exact hden.elim
            | some s => exact ⟨s, atn, .inl hden⟩
          · exact .inr ⟨st, atn, hrv, hop⟩
        | some fb =>
          rw [hfb] at atn; dsimp only at atn
          have hfbM : MaskedStatus (b.frame w) fb := by
            have hfb' : OperationFallback (b.frame w) = some fb := hfb
            unfold OperationFallback at hfb'
            cases hp : b.partialMode with
            | false => simp [BatchSetup.frame, hp] at hfb'
            | true =>
              simp only [BatchSetup.frame, hp, ite_true] at hfb'
              cases hc : b.initial.verdict.concealed with
              | true =>
                simp only [hc, ite_true] at hfb'
                left
                unfold server.verdict.Verdict.reason at hfb'
                obtain ⟨c, atc, rfl⟩ := Option.map_eq_some_iff.mp hfb'
                exact wInit.first c atc
              | false =>
                simp only [hc, Bool.false_eq_true, ite_false] at hfb'
                cases ho : b.initial.op_hides_missing with
                | true =>
                  simp only [ho, ite_true, Option.some.injEq] at hfb'
                  exact .inr ⟨ho, hfb'.symm⟩
                | false => simp [ho] at hfb'
          rcases Classical.em _ with hc | hc
          · rw [ite_eq_left hc] at atn
            exact .inl ⟨fb, atn, hfbM⟩
          · rw [ite_eq_right hc] at atn
            rcases orig with hden | ⟨hrv, hop, _⟩
            · left
              cases st with
              | none => exact hden.elim
              | some s => exact ⟨s, atn, .inl hden⟩
            · exact .inr ⟨st, atn, hrv, hop⟩
      | succ k => rw [show n + (k + 1) = n + 1 + k by omega]; exact all k it (by simpa using at_)

/-- **§4.3. Partial-batch item findings require permission first.**
    If a call is released with partial results and reports an item failure `(idx, st)` with
    `Finding st`, then:
    1. `idx` is a valid item of `plan`,
    2. every operation-level check was granted or vanished, and
    3. either `st = Handler.absent (Domain s)` and an operation check hides missing
       (`Enforcement.Hides plan.operation.val`), or every check of item `idx` was granted,
       vanished, or unbound with `Told s a m plan it`. -/
theorem partial_item_validated {s : server.Server} {a : server.Authority} {m plan reply E ready rest}
    (prep : Prepare s a m plan reply) (marked : MarkedPlan m plan)
    (consumed : Consume Resumes E reply (.Ok (.Ready ready)) rest)
    {idx : Std.Usize} {st : server.Status} (memF : (idx, st) ∈ ready.failed.val) (found : Finding st) :
    ∃ used it, E = used ++ rest ∧ plan.items.val[idx.val]? = some it ∧
      (∀ c ∈ plan.operation.val, Checked s a m used c) ∧
      ((st = Handler.absent (Domain s) ∧ Enforcement.Hides plan.operation.val) ∨
        ∀ c ∈ it.checks.val, Checked s a m used c ∨ c.address = .Unbound ∧ Told s a m plan it) := by
  obtain ⟨p, arr, adv⟩ := (arranged_any prep marked).resolve_left fun ⟨_, e, _⟩ => by subst e; cases consumed.1
  obtain ⟨used, split, consumed⟩ := consumed_used consumed
  have l := arr.launched
  obtain ⟨f, later, kRun, fin, all⟩ := carried_masked adv l.reasoned arr.worded l.start consumed
  have visited (j : Nat) t (at_ : p.tasks.val[j]? = some t) := all j t at_
  have asked (j : Nat) t (at_ : p.tasks.val[j]? = some t) (_ : Asking t) : Visited p f used t := by
    rcases visited j t at_ with ⟨q, a, b, _, _, c⟩ | ⟨e, me, q, q', a, b, _, _, c⟩
    · exact .inl ⟨q, a, b, c⟩
    · exact .inr ⟨e, me, q, q', a, b, c⟩
  have opsChecked : ∀ c ∈ plan.operation.val, Checked s a m used c := fun c mc =>
    (operation_passes arr later (fin.unrefused nofun) asked c mc).imp_right (·.1)
  have hAtF : idx.val < f.effects.val.length ∧ f.statuses.val[idx.val]?.join = some st :=
    (failures_exact fin.gives idx st).mp memF
  have fFailed : Failed f idx.val := ⟨st, Option.join_eq_some_iff.mp hAtF.2⟩
  have fPart : f.partial = true := by
    cases hp : f.partial with
    | true => rfl
    | false => exact (fin.even hp idx.val fFailed).elim
  have pPart : p.partial = true := later.mode.symm.trans fPart
  obtain ⟨screen, k, invalid, allow, q0, rEnd, rules, predicates, sch0, aim, eqP⟩ := arr.begun
  obtain ⟨adds0, _, _, _⟩ := all_asked sch0 (unplaced _) nofun
  have base0 := adds0.follows
  have rp0 : Reasoned q0 := base0.sound (.mk nofun (fun item yes => by cases item <;> exact Bool.noConfusion yes) fun _ mt => (List.not_mem_nil mt).elim)
  have empty0 : q0.effects.val = [] ∧ q0.statuses.val = [] ∧ q0.verdicts.val = [] := by
    refine ⟨?_, ?_, ?_⟩ <;> apply List.eq_nil_of_length_eq_zero
    · rw [base0.proposals]; rfl
    · rw [base0.slots]; rfl
    · rw [base0.places]; rfl
  have hsame0 := adds0.reported.same
  dsimp only at hsame0
  have dom0 : q0.domain = Domain s := by rw [hsame0]; rfl
  have oh0 : q0.op_hides_missing = false := by rw [hsame0]; rfl
  have w0 : Outermost q0 := (outermost_start rfl rfl rfl rfl rfl).says (scheduled_says sch0 fun no => (no rfl).elim)
  obtain ⟨r0, ⟨missing0, _, veiled0, hveiled, eqR0⟩, aimBody⟩ := aim
  have ohR0 : r0.op_hides_missing = veiled0 := by
    rw [eqR0]; dsimp only; rw [oh0, Bool.or_false]
  have domR0 : r0.domain = Domain s := by rw [eqR0]; exact dom0
  have wR0 : Worded r0 := by rw [eqR0]; exact ⟨w0.worded.first, w0.worded.batch, w0.worded.after, w0.worded.needs, w0.worded.primary⟩
  have rpR0 : Reasoned r0 := by
    rw [eqR0]; exact rp0.moved rfl rfl rfl rfl rfl (Nat.le_refl _)
  rcases aimBody with ⟨isBatch, rB, batch, eqB⟩ | ⟨notBatch, wS, survey, aimS⟩
  case inr =>
    have emptyS : rEnd.statuses.val = [] := by
      have f1 : wS.statuses.val = [] := by rw [survey.same, eqR0]; exact empty0.2.1
      rcases aimS with ⟨_, eq⟩ | ⟨_, one⟩
      · cases eq; exact f1
      · have dest_st : ∀ {x cat target cs id item out}, Destination x cat m target cs id item out → out.2.statuses = x.statuses := by
          intro x cat target cs id item out hd
          have col_st : ∀ {ty par nm diag mv o}, Collision x cat ty par nm item diag mv o → o.2.statuses = x.statuses := by
            intro ty par nm diag mv o hc
            obtain ⟨ps, _, hc⟩ := hc
            cases ps with
            | none => cases hc; rfl
            | some _ => obtain ⟨_, _, _, ⟨_, _, rfl⟩, rfl⟩ := hc; rfl
          unfold Destination at hd
          cases ha : m.address <;> rw [ha] at hd <;> dsimp only at hd
          · rcases hd with ⟨_, _, _, _, _, _, ⟨_, h1⟩ | ⟨_, _, _, _, _, h1⟩⟩ | ⟨_, h1⟩
            · rcases h1 with ⟨_, _, _, eq⟩ | ⟨_, ⟨_, eq⟩ | ⟨_, _, _, _, _, _, _, _, _, _, hc⟩⟩
              · cases eq; rfl
              · cases eq; rfl
              · exact col_st hc
            · exact col_st h1
            · cases h1; rfl
          · rcases hd with ⟨_, h1⟩ | ⟨_, h1⟩
            · cases target <;> dsimp only at h1
              case Concrete => obtain ⟨_, _, hc⟩ := h1; exact col_st hc
              all_goals obtain ⟨_, _, _, _, eq⟩ := h1; cases eq; rfl
            · cases h1; rfl
        obtain ⟨_, _, _, _, _, _, hs⟩ := one
        unfold AtTarget at hs
        cases hl : m.item_filter <;> rw [hl] at hs <;> dsimp only at hs
        · rcases hs with ⟨_, hd⟩ | ⟨_, hs⟩
          · exact (congrArg (·.val) (dest_st hd)).trans f1
          · generalize plan.target.getD _ = target at hs
            cases target <;> dsimp only at hs
            case Concrete =>
              rcases hs with ⟨_, h1⟩ | ⟨_, st1, hm1, hd⟩
              · cases h1; exact f1
              · have st1s : st1.statuses = wS.statuses := by
                  rcases hm1 with ⟨_, eq⟩ | ⟨_, ⟨_, _, hp1⟩ | ⟨_, hp1⟩⟩
                  · cases eq; rfl
                  · rcases hp1.2 with ⟨_, e⟩ | ⟨_, _, _, e⟩ <;> (dsimp only at e; rw [e]; rfl)
                  · obtain ⟨_, hp1, _, _, _, _, rfl⟩ := hp1
                    rcases hp1.2 with ⟨_, e⟩ | ⟨_, _, _, e⟩ <;> (rw [e]; rfl)
                exact (congrArg (·.val) ((dest_st hd).trans st1s)).trans f1
            case Wildcard => rcases hs with ⟨_, h1⟩ | ⟨_, h1⟩ <;> cases h1 <;> exact f1
            all_goals cases hs; exact f1
        · obtain ⟨key, _, hs⟩ := hs
          cases key with
          | none => cases hs
          | some _ => obtain ⟨_, _, eq⟩ := hs; cases eq; exact f1
    have : f.statuses.val.length = 0 := by rw [later.slots, eqP]; exact List.length_eq_zero_iff.mpr emptyS
    obtain ⟨_, atS⟩ := fFailed
    have lt := (List.getElem?_eq_some_iff.mp atS).1
    omega
  cases eqB
  obtain ⟨key, _, denial, issued, mode, _, region, within, hBatch⟩ := batch
  dsimp only at hBatch
  generalize setup : (⟨r0, s, a, m, plan, key, denial, region, mode⟩ : BatchSetup) = b at hBatch
  have hdenB : IsDenial (some b.denial) := by subst setup; exact issued_denial issued
  rcases hBatch with ⟨none_, hEmpty⟩ | ⟨some_, hNonempty⟩
  · have fEmpty : f.statuses.val = [] := by
      have rEmpty : rEnd.statuses.val = [] := by
        have st0 : (b.frame b.start).statuses.val = [] := by subst setup; rw [eqR0]; exact empty0.2.1
        unfold EmptyBatch at hEmpty
        cases hb : b.plan.blank <;> rw [hb] at hEmpty <;> dsimp only at hEmpty
        · rw [hEmpty]; exact st0
        · rcases hEmpty with ⟨_, r1, op1, h1⟩ | ⟨_, rfl⟩
          · have st1 : r1.statuses.val = [] := by
              have go_pres : ∀ {x n d item addr y}, RequestsPresence x n d item addr y → y.statuses = x.statuses := by
                intro x n d item addr y hp
                obtain ⟨_, place, _, _, _, _, rfl⟩ := hp
                rcases place.2 with ⟨_, e⟩ | ⟨_, _, _, eq⟩ <;> [rw [e]; rw [eq]]
              have go_named : ∀ {cat m U item addr cs d x y}, RequestsNamed cat m U item addr cs d x y → y.statuses = x.statuses := fun rn =>
                rn.rel (R := fun x y => y.statuses = x.statuses) (fun _ => rfl) (fun a b => b.trans a) (fun _ hp => go_pres hp)
              obtain ⟨_, _, rn⟩ := op1
              rw [go_named rn]; exact st0
            rcases h1 with ⟨_, rfl⟩ | ⟨_, hp1⟩
            · exact st1
            · unfold RequestsParent at hp1
              repeat' split at hp1
              all_goals first
                | exact hp1.elim (fun h => by
                    obtain ⟨_, place, _, _, _, _, rfl⟩ := h.2
                    rcases place.2 with ⟨_, e⟩ | ⟨_, _, _, eq⟩ <;> [rw [e]; rw [eq]] <;> exact st1) (fun h => h.2 ▸ st1)
                | (subst hp1; exact st1)
          · exact st0
      exact List.eq_nil_of_length_eq_zero (later.slots.trans (by rw [eqP]; exact List.length_eq_zero_iff.mpr rEmpty))
    obtain ⟨_, atS⟩ := fFailed
    rw [fEmpty] at atS; cases atS
  have plan_ : b.plan = plan := by subst setup; rfl
  have method_ : b.method = m := by subst setup; rfl
  have freshB : b.start.1.val = [] ∧ b.start.2.1.val = [] ∧ b.start.2.2.1.val = [] := by
    subst setup; rw [eqR0]; exact empty0
  have startU : Unjudged b.start := fun x mx => by
    subst setup; change x ∈ r0.verdicts.val at mx; rw [eqR0, empty0.2.2] at mx; cases mx
  have wInit : Worded b.initial := by subst setup; exact wR0
  unfold BatchSetup.NonemptyBatch at hNonempty
  rw [plan_] at hNonempty
  rcases first_look_masked hNonempty ⟨by simp [freshB.1], by simp [freshB.2.1], by simp [freshB.2.2]⟩ startU marked.items wInit with
    ⟨wSlots, clean, eqStop⟩ | ⟨wSlots, clean, sized, _, looks, result, sch, finB⟩
  · have hbatch : f.batch_denial ≠ none := by
      rw [later.batch, eqP, eqStop]; exact nofun
    have hstop : Stopped f := by
      have stR : Stopped rEnd := by
        rw [eqStop]
        exact ⟨_, rfl, by rw [alloc.vec.Vec.len_val]; exact Nat.le_refl _⟩
      have oR : OuterFirst rEnd := by
        rw [eqStop]; change b.initial.tasks.len.val ≤ _; rw [alloc.vec.Vec.len_val]; exact Nat.le_refl _
      exact later.stopped (by rw [eqP]; exact oR) (by rw [eqP]; exact stR)
    exact (fin.going hbatch hstop).elim
  simp only [Nat.zero_add] at sized looks
  unfold ScheduleItems at sch
  have wFrame : Worded (b.frame wSlots) := by
    subst setup
    exact ⟨wR0.first, fun s e => by cases e; exact issued_denial issued,
      fun x e => ((w0.worded.after x (by rw [eqR0] at e; exact e)).2 w0.single).elim,
      fun t mt n mn => ⟨(wR0.needs t mt n mn).1, fun _ => nofun⟩, wR0.primary⟩
  have iwFrame : ItemWorded (b.frame wSlots) := fun v mv c hc => by
    obtain ⟨_, rfl⟩ := clean v mv
    cases hc
  have rpFrame : Reasoned (b.frame wSlots) := by
    have : b.initial.verdicts.val = [] := freshB.2.2
    have hrr : Reasoned b.initial := by subst setup; exact rpR0
    exact hrr.bare this rfl rfl fun v mv => by obtain ⟨_, rfl⟩ := clean v mv; rfl
  have firstO : OuterFirst (b.frame wSlots) := by
    change b.initial.tasks.len.val ≤ _
    rw [alloc.vec.Vec.len_val]; exact Nat.le_refl _
  have ofFrame : (b.frame wSlots).batch_denial ≠ none := nofun
  obtain ⟨kSch, fSch, owedM⟩ := keeps_items_asked sch firstO ofFrame
    (sized.order.trans sized.status.symm) (sized.effects.trans sized.status.symm)
    (by rw [Nat.zero_add, plan_]; exact Nat.le_of_eq sized.status.symm)
  unfold BatchSetup.AfterScheduling at finB
  cases hres1 : result.1 with
  | false =>
    rw [hres1] at finB
    subst finB
    have hbatch : f.batch_denial ≠ none := by
      rw [later.batch, eqP]; change result.2.batch_denial ≠ none; rw [fSch.batch]; exact nofun
    have oR : OuterFirst (b.deferred result.2) := by
      change result.2.outer.val ≤ result.2.tasks.val.length
      rw [fSch.outer]; change b.initial.tasks.len.val ≤ _; rw [alloc.vec.Vec.len_val]; exact fSch.grown.length
    have stR : Stopped (b.deferred result.2) :=
      ⟨_, rfl, by rw [alloc.vec.Vec.len_val]; exact fSch.grown.length⟩
    exact (fin.going hbatch (later.stopped (by rw [eqP]; exact oR) (by rw [eqP]; exact stR))).elim
  | true =>
    rw [hres1] at finB
    obtain ⟨m0, masked, r1, rows, r2, place, last⟩ := finB
    have ⟨kMask, rMask, fMask⟩ : KeepsMasked result.2 m0 ∧ (Reasoned result.2 → Reasoned m0) ∧ Follows result.2 m0 := by
      rcases masked with ⟨mode', hm⟩ | ⟨_, rfl⟩
      · obtain ⟨km, rm⟩ := keeps_mask_unbound hm
        have fm : Follows result.2 m0 := by
          suffices ∀ {n xs x y}, Pass (BatchSetup.MaskUnboundTurn b.method (OperationFallback result.2)) (fun a b => b = a) n xs x y → Follows x y from this hm
          intro n xs x y hp
          induction hp with
          | endAt e => cases e; exact .refl _
          | stop _ step => obtain ⟨_, _, bad⟩ := step; cases bad
          | @more _ _ s0 t0 _ _ j _ step _ ih =>
            obtain ⟨_, one, e⟩ := step; cases e
            have sf : Follows s0 t0 := by
              rcases one with ⟨_, ⟨_, ho⟩ | ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩⟩ | ⟨_, rfl⟩
              · cases hr : (VerdictOf s0 (some j)).reason with
                | none => rw [hr] at ho; subst ho; exact .refl _
                | some d => rw [hr] at ho; subst ho; exact .mark s0 j _
              · exact .mark s0 j _
              · exact .refl _
              · exact .refl _
            exact sf.trans ih
        exact ⟨km, rm, fm⟩
      · exact ⟨.refl _, id, .refl _⟩
    have preF := fSch.trans fMask
    have sizesM0 : m0.verdicts.val.length = plan.items.val.length ∧ m0.statuses.val.length = plan.items.val.length ∧
        m0.effects.val.length = plan.items.val.length :=
      ⟨preF.places.trans sized.order, preF.slots.trans sized.status, preF.proposals.trans sized.effects⟩
    have addsRows : Adds m plan.operation m0 r1 := by
      rw [method_, plan_] at rows
      exact requested rows (preF.ordered firstO) fun i lt =>
        ⟨fun _ e => by cases e; rw [sizesM0.1]; exact lt,
         fun _ e => by cases e; rw [sizesM0.2.1]; exact lt,
         fun _ e => by cases e; rw [sizesM0.2.2]; exact lt⟩
    have kRows : KeepsMasked m0 r1 := by
      rw [method_, plan_] at rows
      exact keeps_requested rows hdenB (by rw [preF.batch]; exact nofun) (preF.ordered firstO) fun i lt =>
        ⟨fun _ e => by cases e; rw [sizesM0.1]; exact lt,
         fun _ e => by cases e; rw [sizesM0.2.1]; exact lt,
         fun _ e => by cases e; rw [sizesM0.2.2]; exact lt⟩
    have ⟨kPlace, fPlace⟩ : KeepsMasked r1 r2 ∧ Follows r1 r2 := by
      rcases place with ⟨_, hpl⟩ | ⟨_, rfl⟩
      · exact ⟨keeps_destinations hpl, destinations hpl⟩
      · exact ⟨.refl _, .refl _⟩
    have ⟨kLast, fLast⟩ : KeepsMasked r2 rEnd ∧ Follows r2 rEnd := by
      rcases last with ⟨_, ts, e, rfl⟩ | ⟨_, rfl⟩
      · exact ⟨.same rfl rfl rfl rfl rfl (Trails.pushed e rfl (fun _ => hdenB)).worded, .append e nofun rfl⟩
      · exact ⟨.refl _, .refl _⟩
    have kPost : KeepsMasked result.2 rEnd :=
      ((kMask.trans kRows rMask).trans kPlace fun rp => addsRows.firm.sound (rMask rp)).trans kLast
        fun rp => fPlace.sound (addsRows.firm.sound (rMask rp))
    have fPost : Follows result.2 rEnd := ((fMask.trans addsRows.follows).trans fPlace).trans fLast
    have kAllB : KeepsMasked (b.frame wSlots) rEnd := kSch.trans kPost fSch.sound
    have fAllB : Follows (b.frame wSlots) rEnd := fSch.trans fPost
    have kToP : KeepsMasked (b.frame wSlots) p :=
      kAllB.trans (.same (by rw [eqP]) (by rw [eqP]) (by rw [eqP]) (by rw [eqP]) (by rw [eqP])
        fun w => by rw [eqP]; exact ⟨w.first, w.batch, w.after, w.needs, w.primary⟩) fAllB.sound
    have rpP_from_B : Reasoned (b.frame wSlots) → Reasoned p := fun h => by
      rw [eqP]; exact (fAllB.sound h).moved rfl rfl rfl rfl rfl (Nat.le_refl _)
    have kAll : KeepsMasked (b.frame wSlots) f := kToP.trans kRun rpP_from_B
    have pmFrame : (b.frame wSlots).partial = true := kToP.mode.symm.trans pPart
    have ohF : f.op_hides_missing = veiled0 :=
      kAll.op_hides.trans (by subst setup; exact ohR0)
    have domF : f.domain = Domain s :=
      kAll.domain.trans (by subst setup; exact domR0)
    have ltIdx : idx.val < plan.items.val.length := by
      have hlen : f.effects.val.length = plan.items.val.length :=
        later.proposals.trans (by rw [eqP]; exact fAllB.proposals.trans sized.effects)
      omega
    let it := plan.items.val[idx.val]
    have atIt : plan.items.val[idx.val]? = some it := List.getElem?_eq_getElem ltIdx
    refine ⟨used, it, split, atIt, opsChecked, ?_⟩
    by_cases hdmF : DeniedOrMasked f idx.val
    · left
      obtain ⟨st', atS', ms'⟩ := hdmF
      have hjoin : f.statuses.val[idx.val]?.join = some st' := by rw [atS']; rfl
      cases Option.some.inj (hAtF.2.symm.trans hjoin)
      have hnotDen : ¬ IsDenial (some st) := found.allowed
      obtain ⟨hoh, habs⟩ := ms'.resolve_left hnotDen
      rw [ohF] at hoh
      rw [domF] at habs
      exact ⟨habs, hveiled.mp hoh⟩
    · right
      have hnotB : ¬ DeniedOrMasked (b.frame wSlots) idx.val := fun dm =>
        hdmF (kAll.masked pmFrame wFrame iwFrame rpFrame idx.val dm)
      have hlook := (looks idx.val it atIt).resolve_left hnotB
      obtain ⟨_, _, _, hop⟩ := hlook
      have hrm : ∀ k, 0 ≤ k → DeniedOrMasked (b.frame wSlots) k ∨ Review ((b.frame wSlots).statuses.val[k]?.join) := fun k _ => by
        change DeniedOrMasked (b.frame wSlots) k ∨ Review (wSlots.2.1.val[k]?.join)
        by_cases ltk : k < plan.items.val.length
        · rcases looks k plan.items.val[k] (List.getElem?_eq_getElem ltk) with dm | ⟨st0, ats0, hrv0, _⟩
          · exact .inl dm
          · right; rw [ats0]; exact hrv0
        · right
          rw [List.getElem?_eq_none (by rw [sized.status]; exact Nat.le_of_not_lt ltk)]
          trivial
      have howed : OwesMasked s a m (b.frame wSlots).errors result.2 idx.val it := by
        have := owedM hres1 pmFrame wFrame iwFrame rpFrame hrm idx.val it (by rw [plan_]; exact atIt)
        rw [Nat.zero_add] at this
        subst setup; exact this
      have howedP : OwesMasked s a m s.errors p idx.val it := by
        have errB : (b.frame wSlots).errors = s.errors := by subst setup; rw [eqR0]; exact base0.errors
        rw [errB] at howed
        have kToP' : KeepsMasked result.2 p :=
          kPost.trans (.same (by rw [eqP]) (by rw [eqP]) (by rw [eqP]) (by rw [eqP]) (by rw [eqP])
            fun w => by rw [eqP]; exact ⟨w.first, w.batch, w.after, w.needs, w.primary⟩) fPost.sound
        have gToP' : Grown result.2.tasks p.tasks := by rw [eqP]; exact fPost.grown
        exact howed.kept gToP' kToP' (kSch.mode.trans pmFrame) (kSch.worded wFrame)
          (kSch.item_worded wFrame iwFrame) (fSch.sound rpFrame)
      have hnotP : ¬ DeniedOrMasked p idx.val := fun dm =>
        hdmF (kRun.masked pPart (kToP.worded wFrame) (kToP.item_worded wFrame iwFrame) (rpP_from_B rpFrame) idx.val dm)
      obtain ⟨j, hj, hsettled⟩ := howedP.resolve_left hnotP
      cases UScalar.val_inj hj
      intro c mc
      have ⟨hopen, hbound, _⟩ := hop c mc
      have hopen' : ¬ CheckBlocked s m a true c := by subst setup; exact hopen
      have permits : Selectors.Permits a.credential c.permission :=
        Classical.byContradiction fun no => hopen' (.inl no)
      by_cases hub : c.address = .Unbound
      · right
        refine ⟨hub, ?_⟩
        have ht := (hbound hub).2
        subst setup
        exact ⟨region, within, ht⟩
      · left
        rcases hsettled c mc with hallow | hasked | hdmP | ⟨hplain, href, hzero⟩ | hhid
        · left
          refine ⟨permits, ?_⟩
          unfold MethodPreview PreviewAt at hallow
          cases addr : c.address <;> rw [addr] at hallow <;> dsimp only at hallow ⊢
          case Concrete n => exact .inl hallow
          case Wildcard q => exact .inl hallow.2.2
          all_goals cases hallow
        · obtain ⟨kt, t, atT, hasks⟩ := hasked
          rcases answered_masked l (List.mem_of_getElem? atT) hasks (visited kt t atT) fin
              pPart (kToP.worded wFrame) (kToP.item_worded wFrame iwFrame) permits with
            hgr | hvan | hdmF'
          · exact .inl hgr
          · exact .inr hvan
          · exact (hdmF hdmF').elim
        · exact (hnotP hdmP).elim
        · have hopenAddr : ¬ AddressBlocked s m a true c := fun h => hopen' (.inr h)
          unfold AddressBlocked at hopenAddr
          rw [Absent.plain hplain] at hopenAddr
          unfold MethodPreview at href
          cases addr : c.address <;> rw [addr] at hopenAddr href <;> dsimp only at hopenAddr
          case Unbound => exact (hub addr).elim
          case Missing ps =>
            right
            refine ⟨permits, .inr ?_⟩
            rw [addr]; exact hzero ps addr
          case Unknown => exact (hopenAddr trivial).elim
          case Concrete n => exact (hopenAddr (.inl href)).elim
          case Wildcard q => exact (hopenAddr (.inr (.inr href))).elim
        · exact .inr ⟨permits, .inl hhid⟩

/-- The law for any answer the specification allows: if a partial batch is released with an item
    failure `(idx, st)` satisfying `Finding st`, then the method is registered and declares
    requirements, every operation check was examined, and either `st` is the operation-level
    hidden-alias `NOT_FOUND` fallback or every check of item `idx` was examined. -/
theorem partial_item_validated_call {s : server.Server} {a : server.Authority} {call aliases out E ready rest}
    (marks : ∀ m ∈ s.store.catalog.methods.val, ∀ plan, Bound s.store.catalog m call aliases (some plan) → MarkedPlan m plan)
    (answer : Answer Bound call aliases ⟨s, a⟩ out) (consumed : Consume Resumes E out (.Ok (.Ready ready)) rest)
    {idx : Std.Usize} {st : server.Status} (memF : (idx, st) ∈ ready.failed.val) (found : Finding st) :
    ∃ used m msg plan it, E = used ++ rest ∧
      Scan.Lookup (fun m => m.rpc = call.rpc) s.store.catalog.methods.val (some m) ∧
      m.disposition = .Requirements ∧
      ReadsBody JsonBody s.store.catalog.schema m call msg ∧
      Bound s.store.catalog m call aliases (some plan) ∧
      plan.items.val[idx.val]? = some it ∧
      (∀ c ∈ plan.operation.val, Checked s a m used c) ∧
      ((st = Handler.absent (Domain s) ∧ Enforcement.Hides plan.operation.val) ∨
        (∀ c ∈ it.checks.val, Checked s a m used c ∨ c.address = .Unbound ∧ Told s a m plan it) ∧
        ∀ r ∈ m.requirements.val, (r.binding.per_item = true → ¬ IsEmptyBatch msg m) →
          PlanRequires.Requires msg m (.Verified aliases) r (Checked s a m used)
            (fun i c => i = idx → Checked s a m used c ∨ c.address = .Unbound ∧ Told s a m plan it)) := by
  obtain ⟨r, routed, eq⟩ := answer
  obtain ⟨step, rfl⟩ : ∃ step, r = .Ok step := by
    cases r with
    | Ok step => exact ⟨step, rfl⟩
    | Err _ => subst eq; cases consumed.1
  subst eq
  rcases routed with ⟨_, foundM, look, routed⟩ | ⟨_, bad⟩
  case inr => cases bad
  cases foundM with
  | none => obtain ⟨_, _, bad⟩ := routed; cases bad
  | some m =>
    dsimp only at routed
    unfold Route at routed
    cases disposed : m.disposition <;> rw [disposed] at routed <;> dsimp only at routed
    case Unimplemented => cases routed
    case Undeclared =>
      obtain ⟨_, _, eq⟩ := routed; cases eq
      obtain ⟨_, _, consumed'⟩ := history_used consumed
      obtain ⟨f, later, fin, _⟩ := through consumed' ⟨nofun, fun item yes => by cases item <;> exact Bool.noConfusion yes,
        fun t mt n mn => by cases List.mem_singleton.mp mt; cases mn⟩
      have hst := ((failures_exact fin.gives idx st).mp memF).2
      have hlen : f.statuses.val.length = 0 := later.slots
      have hnone : f.statuses.val[idx.val]? = none := List.getElem?_eq_none (by omega)
      rw [hnone] at hst; cases hst
    case HandlerPolicy =>
      obtain ⟨_, _, eq⟩ := routed; cases eq
      obtain ⟨_, _, consumed'⟩ := history_used consumed
      obtain ⟨f, later, fin, _⟩ := through consumed' ⟨nofun, fun item yes => by cases item <;> exact Bool.noConfusion yes,
        fun t mt n mn => by cases List.mem_singleton.mp mt; cases mn⟩
      have hst := ((failures_exact fin.gives idx st).mp memF).2
      have hlen : f.statuses.val.length = 0 := later.slots
      have hnone : f.statuses.val[idx.val]? = none := List.getElem?_eq_none (by omega)
      rw [hnone] at hst; cases hst
    obtain ⟨_, _, ⟨_, _, _, bad⟩ | ⟨_, bound, binds, prep⟩⟩ := routed
    · cases bad
    cases bound with
    | none => obtain ⟨_, _, bad⟩ := prep; cases bad
    | some plan =>
      have mm := Scan.First.mem (P := fun m : descriptor.Method => m.rpc = call.rpc) look
      obtain ⟨used, it, split, atIt, ops, itemCase⟩ := partial_item_validated prep (marks m mm plan binds) consumed memF found
      have ⟨msg, reads, base, made, fin⟩ := binds
      refine ⟨used, m, msg, plan, it, split, look, disposed, reads, binds, atIt, ops, itemCase.imp_right fun itemAll => ⟨itemAll, ?_⟩⟩
      exact declared_requires made fin ops
        (fun i it' at' c mc eqi => by
          subst eqi; cases atIt.symm.trans at'; exact itemAll c mc)
        (fun _ _ h => h) (fun _ _ _ h => h)

open Publication FromDescriptors Authorization in
/-- **§4.3. Public entry point: no partial-batch item finding is revealed before every permission.**
    Install any descriptors and policy, pin any caller, send any bytes under any name, and resume
    the answer with any evidence. If the public functions release a partial batch with a failed
    item `(idx, st)` where `Finding st` holds, then every operation check was examined, and either
    `st` is the operation-level hidden-alias `NOT_FOUND` fallback or every check of item `idx`
    (including every declared requirement for item `idx`) was examined. -/
theorem partial_item_finding_examined {i : Installation} {caller : server.Caller}
    (inputs : Inputs i caller) {revision : Str} {call : request.Call} {aliases : Mappings}
    (input : CallInput i call aliases) {pin reply}
    (run : PublicCall i caller revision call aliases = .ok (.served pin reply))
    {observations ready rest} (rep : HistoryRepresentation observations)
    (told : ObservationCalls observations reply (.Ok (.Ready ready)) rest)
    {idx : Std.Usize} {st : server.Status} (memF : (idx, st) ∈ ready.failed.val) (found : Finding st) :
    ∃ used m msg plan it, observations = used ++ rest ∧
      Scan.Lookup (fun m => m.rpc = call.rpc) pin.server.store.catalog.methods.val (some m) ∧
      m.disposition = .Requirements ∧
      ReadsBody JsonBody pin.server.store.catalog.schema m call msg ∧
      Bound pin.server.store.catalog m call aliases (some plan) ∧
      plan.items.val[idx.val]? = some it ∧
      (∀ c ∈ plan.operation.val, Checked pin.server pin.authority m used c) ∧
      ((st = Handler.absent (Domain pin.server) ∧ Enforcement.Hides plan.operation.val) ∨
        (∀ c ∈ it.checks.val, Checked pin.server pin.authority m used c ∨
          c.address = .Unbound ∧ Told pin.server pin.authority m plan it) ∧
        ∀ r ∈ m.requirements.val, (r.binding.per_item = true → ¬ IsEmptyBatch msg m) →
          PlanRequires.Requires msg m (.Verified aliases) r (Checked pin.server pin.authority m used)
            (fun j c => j = idx → Checked pin.server pin.authority m used c ∨
              c.address = .Unbound ∧ Told pin.server pin.authority m plan it)) := by
  obtain ⟨known, answer, consumed⟩ := answered_by inputs input run rep told
  exact partial_item_validated_call (fun _ mm _ => bound_marked known mm) answer consumed memF found

#print axioms partial_item_finding_examined
end AuthzProof.Released
