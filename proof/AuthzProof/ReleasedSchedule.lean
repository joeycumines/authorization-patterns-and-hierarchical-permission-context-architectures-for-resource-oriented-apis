module
public import AuthzProof.Preparation
public import AuthzProof.PendingDemand

/-! §4.3. **No open check is forgotten.** A check the rules alone do not settle is put to the host as a task that
    asks exactly that: the same key, the same name or range, and for a batch the same request. Whatever is
    scheduled afterwards leaves the question in place. -/

@[expose] public section
open Aeneas.Bounded authz server.flow
set_option linter.deprecated.syntax false
set_option autoImplicit false

namespace AuthzProof.Released
open Enforcement Gives Grants
open SchemaRules hiding Placed

/-- A task that still asks everything another did: the same one, or a read of the same row for more reasons. -/
def Extends (t u : server.flow.Task) : Prop :=
  u = t ∨ (∀ n ∈ t.needs.val, n ∈ u.needs.val) ∧ ∃ d e, t.work = .Read d ∧ u.work = .Read e ∧ e.target = d.target

def Grown (ts us : Tasks) : Prop := ∀ (j : Nat) t, ts.val[j]? = some t → ∃ u, us.val[j]? = some u ∧ Extends t u

theorem Extends.refl (t : server.flow.Task) : Extends t t := .inl rfl
theorem Extends.trans {t u v : server.flow.Task} (a : Extends t u) (b : Extends u v) : Extends t v := by
  rcases a with rfl | ⟨n, d, e, td, ue, s⟩
  · exact b
  rcases b with rfl | ⟨n', d', e', ud, ve, s'⟩
  · exact .inr ⟨n, d, e, td, ue, s⟩
  · cases ue.symm.trans ud; exact .inr ⟨fun x m => n' x (n x m), d, e', td, ve, s'.trans s⟩
theorem Grown.refl (ts : Tasks) : Grown ts ts := fun _ t h => ⟨t, h, .refl t⟩
theorem Grown.trans {a b c : Tasks} (h : Grown a b) (k : Grown b c) : Grown a c := fun j t at_ => by
  obtain ⟨u, au, e⟩ := h j t at_; obtain ⟨v, av, e'⟩ := k j u au; exact ⟨v, av, e.trans e'⟩
theorem Grown.length {a b : Tasks} (h : Grown a b) : a.val.length ≤ b.val.length := Nat.le_of_not_lt fun lt => by
  obtain ⟨_, at_, _⟩ := h _ _ (List.getElem?_eq_getElem lt)
  exact Nat.lt_irrefl _ (List.getElem?_eq_some_iff.mp at_).1
theorem Grown.append {ts us : Tasks} {t} (h : us.val = ts.val ++ [t]) : Grown ts us := fun j x at_ =>
  ⟨x, by rw [h, List.getElem?_append_left (List.getElem?_eq_some_iff.mp at_).1]; exact at_, .refl x⟩

/-- No task proposes a new resource. -/
def NoDestination (ts : Tasks) : Prop := ∀ t ∈ ts.val, ∀ a b c d, t.work ≠ .Destination a b c d

/-! ## What is decided stays decided -/

/-- An effect that changes nothing. -/
def Quiet (e : server.Effect) : Prop := e = .NoChange ∨ ∃ n, e = .Read n

/-- Request `i` changes nothing, unless the answer about a new resource has yet to say what it does. -/
def Idle (p : Pending) (i : Nat) : Prop := NoDestination p.tasks → ∃ e, p.effects.val[i]? = some e ∧ Quiet e

/-- What request `i` deletes is not there, which the request allows. So it changes nothing. -/
def Forgiven (p : Pending) (i : Std.Usize) : Prop :=
  (VerdictOf p (some i)).spares = true ∧ (VerdictOf p (some i)).absent = true ∧ Idle p i.val

/-- Request `i` of a batch has an error. -/
def Failed (p : Pending) (i : Nat) : Prop := ∃ st, p.statuses.val[i]? = some (some st)
/-- The call is refused once its own checks are through. -/
def Stopped (p : Pending) : Prop := ∃ o, p.refuse_after = some o ∧ o.val ≤ p.tasks.val.length
def OuterFirst (p : Pending) : Prop := p.outer.val ≤ p.tasks.val.length
/-- A refusal of the call, or of one request of it, would have something to say. -/
def Caused (p : Pending) (item : Option Std.Usize) : Prop := (VerdictOf p item).first ≠ none

/-- The call is refused and says why. A request that is refused fails alone where the batch reports partial results. Otherwise the whole batch is refused. -/
def Turned (p : Pending) : Option Std.Usize → Prop
  | none => p.verdict.refused = true ∧ Caused p none
  | some i => p.partial = true ∧ Failed p i.val ∨ Stopped p

/-- Without partial results the step gives no request a denial of its own, and leaves nothing to a handler. What a request is told is that it is
    malformed or that its resource is not there. -/
structure Spares (p q : Pending) : Prop where
  mode : q.partial = p.partial
  review : p.partial = false → ∀ i : Nat, Review (p.statuses.val[i]?.join) → Review (q.statuses.val[i]?.join)
  work : p.partial = false → ∀ t ∈ q.tasks.val, t.work = .PartialBatch → t ∈ p.tasks.val

theorem Spares.refl (p : Pending) : Spares p p := ⟨rfl, fun _ _ => id, fun _ _ h _ => h⟩
theorem Spares.trans {p q r : Pending} (a : Spares p q) (b : Spares q r) : Spares p r :=
  ⟨b.mode.trans a.mode, fun m i h => b.review (a.mode.trans m) i (a.review m i h), fun m t mt w => a.work m t (b.work (a.mode.trans m) t mt w) w⟩
theorem Spares.same {p q : Pending} (mode : q.partial = p.partial) (statuses : q.statuses = p.statuses) (tasks : q.tasks = p.tasks) : Spares p q :=
  ⟨mode, fun _ _ h => statuses ▸ h, fun _ _ h _ => tasks ▸ h⟩
theorem Spares.queued {p : Pending} {ts : Tasks} (new : p.partial = false → ∀ t ∈ ts.val, t ∈ p.tasks.val ∨ t.work ≠ .PartialBatch) : Spares p {p with tasks := ts} :=
  ⟨rfl, fun _ _ => id, fun m t mt w => (new m t mt).resolve_right fun no => no w⟩
theorem Spares.set {p : Pending} (i : Std.Usize) (s : server.Status) (plain : p.partial = false → Review (some s)) : Spares p {p with statuses := p.statuses.set i (some s)} :=
  ⟨rfl, fun m j h => by
    change Review ((p.statuses.set i (some s)).val[j]?.join)
    rw [Slice.set_val]
    by_cases e : i.val = j
    · subst e
      by_cases lt : i.val < p.statuses.val.length
      · rw [List.getElem?_set_self lt]; exact plain m
      · rw [List.getElem?_eq_none (by rw [List.length_set]; exact Nat.le_of_not_lt lt)]; trivial
    · rw [List.getElem?_set_ne e]; exact h, fun _ _ h _ => h⟩

/-- What a requirement that waits needs of the call: a slot for its request, and the call's own checks ahead of it. A search for one resource
    whose emptiness the caller may not learn of already has its cause. -/
structure Sound (p : Pending) (t : server.flow.Task) (n : Need) : Prop where
  place : Placed p n.item
  outer : n.item ≠ none → OuterFirst p
  excuse : (∃ key range, t.work = .Resolve key range) → n.role ≠ .Hidden → n.addressed = true → n.disclose = false → Caused p n.item
/-- **A refusal always says why.** So does the one that a missing row causes beside a concealed name. -/
structure Reasoned (p : Pending) : Prop where
  refused : p.verdict.refused = true → Caused p none
  veiled : ∀ item, (VerdictOf p item).concealed = true → Caused p item
  needs : ∀ t ∈ p.tasks.val, ∀ n ∈ t.needs.val, Sound p t n

theorem Reasoned.moved {p q : Pending} (h : Reasoned p) (tasks : q.tasks = p.tasks) (outer : q.outer = p.outer) (verdict : q.verdict = p.verdict)
    (verdicts : q.verdicts = p.verdicts) (slots : q.statuses.val.length = p.statuses.val.length)
    (effects : p.effects.val.length ≤ q.effects.val.length) : Reasoned q := by
  have same : ∀ item, VerdictOf q item = VerdictOf p item := fun item => by cases item <;> simp only [VerdictOf, verdict, verdicts]
  refine ⟨fun yes => ?_, fun item yes => ?_, fun t mt n mn => ?_⟩
  · unfold Caused; rw [same]; exact h.refused (verdict ▸ yes)
  · unfold Caused; rw [same] at yes ⊢; exact h.veiled item yes
  · obtain ⟨place, first, excuse⟩ := h.needs t (tasks ▸ mt) n mn
    exact ⟨⟨by rw [verdicts]; exact place.verdict, by rw [slots]; exact place.status, fun i e => Nat.lt_of_lt_of_le (place.effect i e) effects⟩, fun ne => by unfold OuterFirst; rw [outer, tasks]; exact first ne,
      fun a b c d => by unfold Caused; rw [same]; exact excuse a b c d⟩

/-- A row that the call itself names is missing. The call will report that, unless the row is its `own` and it is a delete that may find nothing. -/
def Astray (p : Pending) (own : Prop) : Prop := p.verdict.absent = true ∧ (p.missing = true ∨ own)

/-- A name led where the caller may not see. From then on a missing row of the call refuses it. -/
def Veiled (v : server.verdict.Verdict) : Prop := v.concealed = true ∧ (v.absent = true → v.refused = true)

/-- `q` takes back nothing that `p` had decided. -/
structure Firm (p q : Pending) : Prop where
  batch : q.batch_denial = p.batch_denial
  outer : q.outer = p.outer
  mode : q.partial = p.partial
  slots : q.statuses.val.length = p.statuses.val.length
  places : q.verdicts.val.length = p.verdicts.val.length
  proposals : q.effects.val.length = p.effects.val.length
  longer : p.tasks.val.length ≤ q.tasks.val.length
  failed : ∀ i, Failed p i → Failed q i
  stopped : OuterFirst p → Stopped p → Stopped q
  refused : p.verdict.refused = true → q.verdict.refused = true
  caused : ∀ item, Caused p item → Caused q item
  astray : ∀ own, Astray p own → Astray q own
  veiled : Veiled p.verdict → Veiled q.verdict
  sound : Reasoned p → Reasoned q
  allows : ∀ item, (VerdictOf q item).spares = (VerdictOf p item).spares
  gone : ∀ item, (VerdictOf p item).absent = true → (VerdictOf q item).absent = true
  idle : ∀ i, Idle p i → Idle q i

theorem Firm.refl (p : Pending) : Firm p p := ⟨rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, fun _ => id, fun _ => id, id, fun _ => id, fun _ => id, id, id,
  fun _ => rfl, fun _ => id, fun _ => id⟩
theorem Firm.ordered {p q : Pending} (h : Firm p q) (o : OuterFirst p) : OuterFirst q := by
  unfold OuterFirst at o ⊢; rw [h.outer]; exact Nat.le_trans o h.longer
theorem Firm.trans {p q r : Pending} (a : Firm p q) (b : Firm q r) : Firm p r :=
  ⟨b.batch.trans a.batch, b.outer.trans a.outer, b.mode.trans a.mode, b.slots.trans a.slots, b.places.trans a.places, b.proposals.trans a.proposals,
    Nat.le_trans a.longer b.longer, fun i h => b.failed i (a.failed i h), fun o h => b.stopped (a.ordered o) (a.stopped o h), fun h => b.refused (a.refused h),
    fun i h => b.caused i (a.caused i h), fun o h => b.astray o (a.astray o h), fun h => b.veiled (a.veiled h), fun h => b.sound (a.sound h),
    fun i => (b.allows i).trans (a.allows i), fun i h => b.gone i (a.gone i h), fun i h => b.idle i (a.idle i h)⟩
theorem Firm.placed {p q item} (h : Firm p q) (at_ : Placed p item) : Placed q item := ⟨h.places ▸ at_.verdict, h.slots ▸ at_.status, h.proposals ▸ at_.effect⟩
theorem Firm.forgiven {p q i} (h : Firm p q) (f : Forgiven p i) : Forgiven q i := ⟨(h.allows _).trans f.1, h.gone _ f.2.1, h.idle _ f.2.2⟩
theorem Firm.turned {p q item} (h : Firm p q) (o : item ≠ none → OuterFirst p) (t : Turned p item) : Turned q item := by
  cases item with
  | none => exact ⟨h.refused t.1, h.caused _ t.2⟩
  | some i => exact t.imp (fun t => ⟨h.mode.trans t.1, h.failed _ t.2⟩) (h.stopped (o nofun))

theorem set_failed {p : Pending} {i : Std.Usize} {st : server.Status} {j : Nat} (h : Failed p j) :
    ∃ s, (p.statuses.set i (some st)).val[j]? = some (some s) := by
  obtain ⟨s, at_⟩ := h
  rw [Slice.set_val]
  by_cases e : i.val = j
  · subst e; exact ⟨st, List.getElem?_set_self (List.getElem?_eq_some_iff.mp at_).1⟩
  · exact ⟨s, by rw [List.getElem?_set_ne e]; exact at_⟩

theorem shown_failed {p : Pending} (i : Std.Usize) {j : Nat} (h : Failed p j) : Failed (Shown p i) j := by
  unfold Shown; split
  · exact set_failed h
  · exact h

theorem shown_fails {p : Pending} {i : Std.Usize} {d} (mode : p.partial = true) (said : (VerdictOf p (some i)).said = some d)
    (lt : i.val < p.statuses.val.length) : Failed (Shown p i) i.val := by
  unfold Shown
  rw [mode, said]
  refine ⟨(OperationFallback p).getD d, ?_⟩
  change (p.statuses.set i _).val[i.val]? = _
  rw [Slice.set_val]
  exact List.getElem?_set_self lt

theorem shown_same (p : Pending) (i : Std.Usize) : (Shown p i).refuse_after = p.refuse_after ∧ (Shown p i).verdict = p.verdict := by
  unfold Shown; split <;> exact ⟨rfl, rfl⟩

theorem shown_spares (p : Pending) (i : Std.Usize) : Spares p (Shown p i) := by
  unfold Shown; split
  · rename_i mode _
    exact ⟨rfl, fun no => Bool.noConfusion (mode.symm.trans no), fun _ _ h _ => h⟩
  · exact .refl p

theorem verdict_spares (p : Pending) (v : server.verdict.Verdict) (item) : Spares p (WithVerdict p v item) := by
  cases item with
  | none => exact .same rfl rfl rfl
  | some i => exact .trans (q := {p with verdicts := p.verdicts.set i v}) (.same rfl rfl rfl) (shown_spares _ i)
theorem explained_spares (p item group order denial) : Spares p (Explained p item group order denial) := verdict_spares ..
theorem deferring_spares (p item) : Spares p (Deferring p item) := by
  unfold Deferring; split
  · exact .refl p
  · split
    · exact .refl p
    · exact .same rfl rfl rfl
theorem refused_spares (p item) : Spares p (RefuseNow p item) := (deferring_spares ..).trans (verdict_spares ..)
theorem decided_spares (p v item) : Spares p (Decided p v item) := by
  refine .trans ?_ (verdict_spares ..)
  split
  · exact deferring_spares ..
  · exact .refl p

theorem with_verdict_at {p item} (at_ : Placed p item) (v) : VerdictOf (WithVerdict p v item) item = v := by
  cases item with
  | none => rfl
  | some i =>
    unfold WithVerdict
    dsimp only
    rw [shown_verdict]
    unfold VerdictOf
    dsimp only
    rw [Slice.set_val, List.getElem?_set_self (at_.verdict i rfl)]; rfl

theorem missed_at {p item} (at_ : Placed p item) : (VerdictOf (MissNow p item) item).absent = true := by
  unfold MissNow Decided
  split
  · rw [with_verdict_at ((deferring_judged p item).placed at_)]; rfl
  · rw [with_verdict_at at_]; rfl

/-- An effect takes nothing back if it changes nothing where nothing was changed before. -/
theorem effect_firm (p : Pending) (i : Std.Usize) (e : server.Effect)
    (quiet : NoDestination p.tasks → (∃ old, p.effects.val[i.val]? = some old ∧ Quiet old) → Quiet e) : Firm p (WithEffect p i e) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, by simp [WithEffect], Nat.le_refl _, fun _ => id, fun _ => id, id, fun _ => id, fun _ => id, id,
    fun h => h.moved rfl rfl rfl rfl rfl (by simp [WithEffect]), fun _ => rfl, fun _ => id, fun j h no => ?_⟩
  obtain ⟨old, at_, still⟩ := h no
  change ∃ x, (p.effects.set i e).val[j]? = some x ∧ Quiet x
  rw [Slice.set_val]
  by_cases same : i.val = j
  · subst same; exact ⟨e, List.getElem?_set_self (List.getElem?_eq_some_iff.mp at_).1, quiet no ⟨old, at_, still⟩⟩
  · exact ⟨old, by rw [List.getElem?_set_ne same]; exact at_, still⟩

/-- Changing one verdict to another that keeps its cause takes nothing back. -/
theorem firm_verdict {p : Pending} {v : server.verdict.Verdict} {item} (cause : Caused p item → v.first ≠ none)
    (absent : (VerdictOf p item).absent = true → v.absent = true)
    (refused : item = none → (p.verdict.refused = true → v.refused = true) ∧ (Reasoned p → v.refused = true → v.first ≠ none))
    (veiled : Reasoned p → v.concealed = true → v.first ≠ none) (stays : item = none → Veiled p.verdict → Veiled v)
    (allows : v.spares = (VerdictOf p item).spares) : Firm p (WithVerdict p v item) := by
  have same := (with_verdict_judged p v item).same
  have caused : ∀ x, Caused p x → Caused (WithVerdict p v item) x := fun x h => by
    cases item with
    | none => cases x with
      | none => exact cause h
      | some _ => exact h
    | some i =>
      unfold Caused WithVerdict
      rw [shown_verdict]
      cases x with
      | none => exact h
      | some j =>
        unfold Caused VerdictOf at h
        unfold VerdictOf
        dsimp only at h ⊢
        rw [Slice.set_val]
        by_cases e : i.val = j.val
        · cases UScalar.val_inj e
          by_cases lt : i.val < p.verdicts.val.length
          · rw [List.getElem?_set_self lt]; exact cause h
          · rw [List.getElem?_eq_none (Nat.le_of_not_lt lt)] at h; exact (h rfl).elim
        · rw [List.getElem?_set_ne e]; exact h
  have tasks : (WithVerdict p v item).tasks = p.tasks := by rw [same]
  refine ⟨by rw [same], by rw [same], by rw [same], (with_verdict_judged p v item).statuses, (with_verdict_judged p v item).verdicts, by rw [same],
    by rw [tasks]; exact Nat.le_refl _, ?_, fun _ => ?_, ?_, caused, fun own h => ?_, fun h => ?_, fun h => ⟨?_, ?_, ?_⟩, fun x => ?_, fun x h => ?_, fun i h => ?_⟩
  · intro j h
    cases item with
    | none => exact h
    | some i => exact shown_failed i h
  · rintro ⟨o, at_, le⟩
    refine ⟨o, ?_, by rw [tasks]; exact le⟩
    cases item with
    | none => exact at_
    | some i => exact (shown_same _ i).1.trans at_
  · intro h
    cases item with
    | none => exact (refused rfl).1 h
    | some i => exact (congrArg _ (shown_same _ i).2).trans h
  · cases item with
    | none => exact ⟨absent h.1, h.2⟩
    | some i => refine ⟨(congrArg _ (shown_same _ i).2).trans h.1, h.2.imp_left fun gone => ?_⟩; rw [same]; exact gone
  · cases item with
    | none => exact stays rfl h
    | some i => exact (congrArg _ (shown_same _ i).2).mpr h
  · intro yes
    cases item with
    | none => exact (refused rfl).2 h yes
    | some i =>
      exact caused none (h.refused (by change (Shown {p with verdicts := p.verdicts.set i v} i).verdict.refused = true at yes; rw [(shown_same _ i).2] at yes; exact yes))
  · intro x yes
    rcases with_verdict_of p v item x with e | ⟨rfl, e⟩
    · exact caused x (h.veiled x (by rw [← e]; exact yes))
    · unfold Caused; rw [e] at yes ⊢; exact veiled h yes
  · rw [tasks]
    intro t mt n mn
    obtain ⟨place, outer, excuse⟩ := h.needs t mt n mn
    exact ⟨(with_verdict_judged p v item).placed place, fun ne => by unfold OuterFirst; rw [same]; exact outer ne, fun a b c d => caused _ (excuse a b c d)⟩
  · rcases with_verdict_of p v item x with e | ⟨rfl, e⟩ <;> rw [e]
    exact allows
  · rcases with_verdict_of p v item x with e | ⟨rfl, e⟩ <;> rw [e]
    · exact h
    · exact absent h
  · unfold Idle; rw [tasks, same]; exact h

theorem with_caused (v : server.verdict.Verdict) (group order denial) : (v.with group order denial).first ≠ none := by
  unfold server.verdict.Verdict.with; split
  · nofun
  · rename_i no; intro e; exact no (by unfold Yields; rw [e]; trivial)

theorem with_refused (v : server.verdict.Verdict) (group order denial) : (v.with group order denial).refused = v.refused := by
  unfold server.verdict.Verdict.with; split <;> rfl

theorem with_spares (v : server.verdict.Verdict) (group order denial) : (v.with group order denial).spares = v.spares := by
  unfold server.verdict.Verdict.with; split <;> rfl

theorem with_absent (v : server.verdict.Verdict) (group order denial) : (v.with group order denial).absent = v.absent := by
  unfold server.verdict.Verdict.with; split <;> rfl

theorem with_concealed (v : server.verdict.Verdict) (group order denial) : (v.with group order denial).concealed = v.concealed := by
  unfold server.verdict.Verdict.with; split <;> rfl

theorem explained_firm (p item group order denial) : Firm p (Explained p item group order denial) :=
  firm_verdict (fun _ => with_caused _ _ _ _) (fun h => (with_absent ..).trans h) (fun e => by cases e; exact ⟨fun h => (with_refused ..).trans h, fun _ _ => with_caused _ _ _ _⟩)
    (fun _ _ => with_caused _ _ _ _) (fun e h => by subst e; exact ⟨(with_concealed ..).trans h.1, fun gone => (with_refused ..).trans (h.2 ((with_absent ..).symm.trans gone))⟩)
    (with_spares ..)

theorem explained_caused {p item} (at_ : Placed p item) (group order denial) : Caused (Explained p item group order denial) item := by
  unfold Caused Explained
  rw [with_verdict_at at_]
  exact with_caused _ _ _ _

theorem deferring_firm (p item) : Firm p (Deferring p item) := by
  cases item with
  | none => exact .refl p
  | some i =>
    unfold Deferring; dsimp only; split
    · exact .refl p
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, fun _ => id, fun o _ => ⟨p.outer, rfl, o⟩, id, fun _ => id, fun _ => id, id, fun h => h.moved rfl rfl rfl rfl rfl (Nat.le_refl _),
        fun _ => rfl, fun _ => id, fun _ => id⟩

theorem refuse_firm {p item} (cause : Caused p item) : Firm p (RefuseNow p item) :=
  (deferring_firm p item).trans (firm_verdict (fun _ => cause) (fun h => (congrArg _ (deferring_verdict ..)).symm.trans h) (fun _ => ⟨fun _ => rfl, fun _ _ => cause⟩) (fun _ _ => cause)
    (fun e h => by subst e; exact ⟨h.1, fun _ => rfl⟩) (congrArg (·.spares) (deferring_verdict ..)).symm)

/-- A missing row takes nothing back, and if it refuses the call, a concealed name has given the cause. -/
theorem missed_firm (p item) : Firm p (MissNow p item) := by
  have step {q : Pending} (same : VerdictOf q item = VerdictOf p item) : Firm q (WithVerdict q (VerdictOf p item).missed item) := by
    rw [← same]
    have because (r : Reasoned q) (yes : (VerdictOf q item).concealed = true) : (VerdictOf q item).missed.first ≠ none := r.veiled item yes
    refine firm_verdict id (fun _ => rfl) (fun e => ⟨fun h => ?_, fun r h => ?_⟩) because (fun e h => ⟨?_, fun _ => ?_⟩) rfl <;> subst e
    · change (q.verdict.refused || q.verdict.concealed) = true; rw [h]; rfl
    · exact ((Bool.or_eq_true ..).mp h).elim r.refused (because r)
    · exact h.1
    · exact (Bool.or_eq_true ..).mpr (.inr h.1)
  unfold MissNow Decided
  split
  · exact (deferring_firm p item).trans (step (deferring_verdict ..))
  · exact step rfl

theorem concealed_firm {p item} (cause : Caused p item) : Firm p (ConcealNow p item) := by
  have step {q : Pending} (same : VerdictOf q item = VerdictOf p item) : Firm q (WithVerdict q (VerdictOf p item).veiled item) := by
    refine firm_verdict (fun _ => cause) (fun h => (congrArg _ same).symm.trans h) (fun e => ⟨fun h => ?_, fun _ _ => cause⟩) (fun _ _ => cause)
      (fun _ _ => ⟨rfl, fun gone => (Bool.or_eq_true ..).mpr (.inr gone)⟩) (congrArg (·.spares) same).symm
    subst e
    change (p.verdict.refused || p.verdict.absent) = true; rw [← show q.verdict = p.verdict from same, h]; rfl
  unfold ConcealNow Decided
  split
  · exact (deferring_firm p item).trans (step (deferring_verdict ..))
  · exact step rfl

theorem refuse_turned {p item} (cause : Caused p item) (at_ : Placed p item) (o : item ≠ none → OuterFirst p) : Turned (RefuseNow p item) item := by
  cases item with
  | none => exact ⟨rfl, cause⟩
  | some i =>
    cases mode : p.partial with
    | false =>
      refine .inr ⟨p.outer, ?_, ?_⟩
      · unfold RefuseNow WithVerdict Shown Deferring; simp [mode]
      · rw [(refused_judged p (some i)).same]; exact o nofun
    | true =>
      left
      have ltV := at_.verdict i rfl
      have ltS := at_.status i rfl
      obtain ⟨c, first⟩ := Option.ne_none_iff_exists'.mp cause
      have said : (VerdictOf {p with verdicts := p.verdicts.set i {VerdictOf p (some i) with refused := true}} (some i)).said = some c.denial := by
        have there : VerdictOf {p with verdicts := p.verdicts.set i {VerdictOf p (some i) with refused := true}} (some i) = {VerdictOf p (some i) with refused := true} := by
          change ((p.verdicts.set i _).val[i.val]?).getD _ = _
          rw [Slice.set_val, List.getElem?_set_self ltV]; rfl
        rw [there]
        change (VerdictOf p (some i)).first.map (·.denial) = _
        rw [first]; rfl
      have form : RefuseNow p (some i) = Shown {p with verdicts := p.verdicts.set i {VerdictOf p (some i) with refused := true}} i := by
        unfold RefuseNow WithVerdict Deferring; simp only [mode, ite_true]
      rw [form]
      exact ⟨by unfold Shown; split <;> exact mode, shown_fails mode said ltS⟩

/-- A cause and a refusal, as every failed check gives. -/
theorem denied {p item} (at_ : Placed p item) (o : item ≠ none → OuterFirst p) (group order denial) :
    Firm p (RefuseNow (Explained p item group order denial) item) ∧ Turned (RefuseNow (Explained p item group order denial) item) item := by
  have first := explained_firm p item group order denial
  have cause := explained_caused at_ group order denial
  exact ⟨first.trans (refuse_firm cause), refuse_turned cause (first.placed at_) fun ne => first.ordered (o ne)⟩

theorem veiled_now (p : Pending) : Veiled (ConcealNow p none).verdict := by
  unfold ConcealNow; rw [decided_call]; exact ⟨rfl, fun gone => (Bool.or_eq_true ..).mpr (.inr gone)⟩

/-! ### A row that counts as missing -/

theorem missed_absent (p) : (MissNow p none).verdict.absent = true := by unfold MissNow; rw [decided_call]; rfl

theorem gone_firm (p : Pending) : Firm p {p with missing := true} :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, fun _ => id, fun _ => id, id, fun _ => id, fun _ h => ⟨h.1, .inl rfl⟩, id, fun h => h.moved rfl rfl rfl rfl rfl (Nat.le_refl _),
    fun _ => rfl, fun _ => id, fun _ => id⟩
theorem failed_firm (p : Pending) (i : Std.Usize) (s : server.Status) : Firm p {p with statuses := p.statuses.set i (some s)} :=
  ⟨rfl, rfl, rfl, by simp, rfl, rfl, Nat.le_refl _, fun _ => set_failed, fun _ => id, id, fun _ => id, fun _ => id, id, fun h => h.moved rfl rfl rfl rfl (by simp) (Nat.le_refl _),
    fun _ => rfl, fun _ => id, fun _ => id⟩

theorem absent_firm {p item addressed q} (h : AbsentAt p addressed item q) : Firm p q ∧ Spares p q := by
  cases item with
  | none =>
    rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨.refl _, .refl _⟩
    · exact ⟨gone_firm p, .same rfl rfl rfl⟩
  | some i =>
    unfold AbsentAt AbsentItem at h
    cases hfb : OperationFallback p with
    | some fb =>
      rw [hfb] at h
      cases h
      have mode : p.partial = true := by
        unfold OperationFallback at hfb
        cases hp : p.partial with
        | true => rfl
        | false => simp [hp] at hfb
      exact ⟨failed_firm p i _, .set i _ fun no => absurd mode (by rw [no]; decide)⟩
    | none =>
      rw [hfb] at h
      rcases h with ⟨_, rfl⟩ | ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
      · exact ⟨effect_firm p i .NoChange fun _ _ => .inl rfl, .same rfl rfl rfl⟩
      · exact ⟨.refl _, .refl _⟩
      · exact ⟨failed_firm p i _, .set i _ fun _ => .inr rfl⟩

/-- What a request says about a row that it did not find. If that is its `own`, it may be a delete for which the row can be gone. -/
def Without (p : Pending) (i : Std.Usize) (own : Prop) : Prop := Failed p i.val ∨ own ∧ Forgiven p i

theorem absent_without {p : Pending} {i : Std.Usize} {addressed q} (h : AbsentItem p addressed i q) (at_ : Placed p (some i))
    (gone : (VerdictOf p (some i)).absent = true) : Without q i (addressed = true) := by
  unfold AbsentItem at h
  cases hfb : OperationFallback p with
  | some fb =>
    rw [hfb] at h
    cases h
    refine .inl ⟨fb, ?_⟩
    change (p.statuses.set i _).val[i.val]? = _
    rw [Slice.set_val]; exact List.getElem?_set_self (at_.status i rfl)
  | none =>
    rw [hfb] at h
    rcases h with ⟨⟨own, spares⟩, rfl⟩ | ⟨_, ⟨⟨s, _, _, _, there, _⟩, rfl⟩ | ⟨_, rfl⟩⟩
    · refine .inr ⟨own, spares, gone, fun _ => ⟨.NoChange, ?_, .inl rfl⟩⟩
      change (p.effects.set i _).val[i.val]? = _
      rw [Slice.set_val]; exact List.getElem?_set_self (at_.effect i rfl)
    · exact .inl ⟨s, Option.join_eq_some_iff.mp there⟩
    · refine .inl ⟨Handler.absent p.domain, ?_⟩
      change (p.statuses.set i _).val[i.val]? = _
      rw [Slice.set_val]; exact List.getElem?_set_self (at_.status i rfl)

/-- A request that lost a row goes without it. The call that lost one is astray. -/
def Strayed (p : Pending) (item : Option Std.Usize) (own : Prop) : Prop :=
  match item with
  | some i => Without p i own
  | none => Astray p own

theorem Strayed.kept {p q item own} (h : Strayed p item own) (f : Firm p q) : Strayed q item own := by
  cases item with
  | none => exact f.astray own h
  | some i => exact h.imp (f.failed _) (.imp_right f.forgiven)
theorem Strayed.mono {p item own own'} (h : Strayed p item own) (sub : own → own') : Strayed p item own' := by
  cases item with
  | none => exact ⟨h.1, h.2.imp_right sub⟩
  | some i => exact h.imp_right (.imp_left sub)

/-- **A lost row takes nothing back.** It refuses, or it is missing from then on. -/
theorem lost_firm {p item addressed q} (h : Loses p item addressed q) :
    Firm p q ∧ Spares p q ∧ (Placed p item → (item ≠ none → OuterFirst p) → Turned q item ∨ Strayed q item (addressed = true)) := by
  rcases h with ⟨⟨_, c, first, _⟩, rfl⟩ | ⟨_, h⟩
  · have cause : Caused p item := by unfold Caused; rw [first]; nofun
    exact ⟨refuse_firm cause, refused_spares .., fun at_ o => .inl (refuse_turned cause at_ o)⟩
  have first : Firm p (MissNow p item) := missed_firm ..
  have last := absent_firm h
  refine ⟨first.trans last.1, (decided_spares ..).trans last.2, fun at_ _ => .inr ?_⟩
  cases item with
  | some i => exact absent_without h (first.placed at_) (missed_at at_)
  | none =>
    rcases h with ⟨⟨own, _⟩, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨missed_absent p, .inr own⟩
    · exact ⟨missed_absent p, .inl rfl⟩

/-! ## What a check asks -/

/-- Check `c` is about the row that the call addresses: through the addressed field, or through another field that names the same row. -/
def OnTarget (m : descriptor.Method) (target : Option request.Address) (cs : Checks) (c : request.Check) (n : name.Name) : Prop :=
  Enforcement.Addressed m c ∨ ∃ place, AddressedRow target m cs place ∧ Placing place n

/-- The place, if there is one, is the row that the call addresses. -/
def Near (m : descriptor.Method) (target : Option request.Address) (cs : Checks) (place : Option name.Name) : Prop :=
  ∀ n, Placing place n → ∃ place, AddressedRow target m cs place ∧ Placing place n
theorem Near.nowhere {m target cs} : Near m target cs none := fun _ ⟨_, no, _⟩ => by cases no

/-- What the task asks is whether check `c`, one of `cs`, holds on behalf of `item`. -/
def Asks (s : server.Server) (a : server.Authority) (m : descriptor.Method) (target : Option request.Address) (cs : Checks) (item : Option Std.Usize)
    (c : request.Check) (t : server.flow.Task) : Prop :=
  match c.address with
  | .Concrete n => (∃ d, t.work = .Read d ∧ d.target.path = n.path) ∧
      ∃ need ∈ t.needs.val, need.key = c.permission.key ∧ need.item = item ∧ need.role = RoleOf c ∧
        (need.disclose = true → ReportsMissing s a.rules.val n) ∧ (need.addressed = true → OnTarget m target cs c n)
  | .Wildcard q =>
      (ResourceTarget c.target ∧ t.work = .Resolve c.permission.key q ∧ ∃ need, t.needs.val = [need] ∧ need.item = item ∧ need.role = RoleOf c ∧
        (need.disclose = true → DisclosesZero s.store.catalog a.rules.val (Boundaries s) s.errors c.permission.key (singleton q)) ∧
        (need.addressed = true → Enforcement.Addressed m c)) ∨
      (SearchCheck m c ∧ t.work = .FilterParents c.permission.key q ∧ t.needs.val = [])
  | _ => False

theorem Asks.kept {s a m target cs item c t u} (h : Asks s a m target cs item c t) (e : Extends t u) : Asks s a m target cs item c u := by
  rcases e with rfl | ⟨needs, d', e', td, ue, tar⟩
  · exact h
  unfold Asks at h ⊢
  cases addr : c.address <;> rw [addr] at h <;> dsimp only at h ⊢
  case Concrete n =>
    obtain ⟨⟨d, w, p⟩, need, m, rest⟩ := h
    cases w.symm.trans td
    exact ⟨⟨e', ue, by rw [tar]; exact p⟩, need, needs need m, rest⟩
  case Wildcard q => rcases h with ⟨_, w, _⟩ | ⟨_, w, _⟩ <;> cases w.symm.trans td

def Asked (s : server.Server) (a : server.Authority) (m : descriptor.Method) (target : Option request.Address) (cs : Checks) (item : Option Std.Usize)
    (c : request.Check) (ts : Tasks) : Prop := ∃ (j : Nat) (t : _), ts.val[j]? = some t ∧ Asks s a m target cs item c t
theorem Asked.kept {s a m target cs item c ts us} (h : Asked s a m target cs item c ts) (g : Grown ts us) : Asked s a m target cs item c us := by
  obtain ⟨j, t, at_, k⟩ := h; obtain ⟨u, au, e⟩ := g j t at_; exact ⟨j, u, au, k.kept e⟩

/-- **How a check stands once it is scheduled.** The rules allow it, or a task asks for what they lack, or the call or request is refused.
    Otherwise it was the screening's to refuse, and if the name led nowhere the caller may know that. A name that led where the caller may not see
    counts as unknown if its requirement cannot hold there. -/
def Settled (s : server.Server) (a : server.Authority) (m : descriptor.Method) (target : Option request.Address) (cs : Checks) (item : Option Std.Usize)
    (errors : policy.ErrorPolicy) (c : request.Check) (q : Pending) : Prop :=
  MethodPreview m c a.rules.val errors .Allowed ∨ Asked s a m target cs item c q.tasks ∨ Turned q item ∨
    (c.hidden = none ∧ MethodPreview m c a.rules.val errors .Refuse ∧
      ∀ ps, c.address = .Missing ps → DisclosesZero s.store.catalog a.rules.val (Boundaries s) s.errors c.permission.key ps) ∨
    (c.hidden ≠ none ∧ Strayed q item (Enforcement.Addressed m c))

/-- What a check may ask for: a row, the one resource a wildcard names, or the parents that a search check covers. -/
def Ordinary (m : descriptor.Method) (cs : Checks) (t : server.flow.Task) : Prop :=
  match t.work with
  | .Read _ | .Resolve _ _ => True
  | .FilterParents key q => t.needs.val = [] ∧ ∃ c ∈ cs.val, SearchCheck m c ∧ c.address = .Wildcard q ∧ c.permission.key = key
  | _ => False

/-- The step adds tasks and drops none, the new ones ask what a check may ask, and apart from them it only explains, refuses and
    notes what is missing. -/
structure Adds (m : descriptor.Method) (cs : Checks) (p q : Pending) : Prop where
  reported : Reported {p with tasks := q.tasks} q
  grown : Grown p.tasks q.tasks
  fresh : ∀ t ∈ q.tasks.val, t ∈ p.tasks.val ∨ Ordinary m cs t
  firm : Firm p q
  spares : Spares p q
theorem Adds.of_firm {m cs p q} (h : Reported p q) (f : Firm p q) (s : Spares p q) : Adds m cs p q := by
  have same : q.tasks = p.tasks := by rw [h.same]
  exact ⟨by rw [same]; exact h, by rw [same]; exact .refl _, fun t mt => .inl (same ▸ mt), f, s⟩
theorem Adds.refl {m cs} (p : Pending) : Adds m cs p p := .of_firm (.refl p) (.refl p) (.refl p)
theorem Adds.explained {m cs} (p item group order denial) : Adds m cs p (Explained p item group order denial) :=
  .of_firm (explained_judged ..).reported (explained_firm ..) (explained_spares ..)
theorem Adds.denied {m cs p item} (at_ : Placed p item) (o : item ≠ none → OuterFirst p) (group order denial) :
    Adds m cs p (RefuseNow (Explained p item group order denial) item) :=
  .of_firm ((explained_judged ..).trans (refused_judged ..)).reported (Released.denied at_ o group order denial).1 ((explained_spares ..).trans (refused_spares ..))
theorem Adds.missed {m cs} (p item) : Adds m cs p (MissNow p item) := .of_firm (decided_judged ..).reported (missed_firm ..) (decided_spares ..)
theorem Adds.concealed {m cs p item} (at_ : Placed p item) (group order denial) : Adds m cs p (ConcealNow (Explained p item group order denial) item) :=
  .of_firm ((explained_judged ..).trans (decided_judged ..)).reported ((explained_firm ..).trans (concealed_firm (explained_caused at_ group order denial)))
    ((explained_spares ..).trans (decided_spares ..))
theorem Adds.lost {m cs p item addressed q} (h : Loses p item addressed q) : Adds m cs p q := .of_firm h.reported (lost_firm h).1 (lost_firm h).2.1
theorem Adds.trans {m cs} {p q r : Pending} (a : Adds m cs p q) (b : Adds m cs q r) : Adds m cs p r :=
  ⟨⟨by rw [b.reported.same, a.reported.same], b.reported.verdicts.trans a.reported.verdicts, b.reported.statuses.trans a.reported.statuses,
      b.reported.effects.trans a.reported.effects⟩, a.grown.trans b.grown,
    fun t mt => (b.fresh t mt).elim (a.fresh t) .inr, a.firm.trans b.firm, a.spares.trans b.spares⟩
theorem Settled.kept {s a m target cs item errors c p q} (h : Settled s a m target cs item errors c p) (g : Grown p.tasks q.tasks) (f : Firm p q)
    (o : item ≠ none → OuterFirst p) : Settled s a m target cs item errors c q := h.imp_right fun h => h.imp (·.kept g) (.imp (f.turned o) (.imp_right (.imp_right (·.kept f))))

/-- No task lists anything. -/
def NoItems (ts : Tasks) : Prop := ∀ t ∈ ts.val, ∀ a b, t.work ≠ .FilterItems a b
theorem Ordinary.keeps {m cs t} (h : Ordinary m cs t) : (∀ a b c d, t.work ≠ .Destination a b c d) ∧ ∀ a b, t.work ≠ .FilterItems a b := by
  unfold Ordinary at h
  exact ⟨fun _ _ _ _ e => by rw [e] at h; exact h, fun _ _ e => by rw [e] at h; exact h⟩
theorem Adds.no_destination {m cs p q} (h : Adds m cs p q) (old : NoDestination p.tasks) : NoDestination q.tasks := fun t mt => (h.fresh t mt).elim (old t) (·.keeps.1)
theorem Adds.no_items {m cs p q} (h : Adds m cs p q) (old : NoItems p.tasks) : NoItems q.tasks := fun t mt => (h.fresh t mt).elim (old t) (·.keeps.2)

theorem appended {P : server.flow.Task → Prop} {ts us : Tasks} {t} (e : us.val = ts.val ++ [t]) (h : P t) : ∀ x ∈ us.val, x ∈ ts.val ∨ P x := fun x mx => by
  rw [e] at mx
  exact (List.mem_append.mp mx).imp_right fun mx => by cases List.mem_singleton.mp mx; exact h

/-- New tasks take nothing back, if their requirements are sound. -/
theorem Firm.queued {p : Pending} {ts : Tasks} (le : p.tasks.val.length ≤ ts.val.length) (old : NoDestination ts → NoDestination p.tasks)
    (new : Reasoned p → ∀ t ∈ ts.val, t ∈ p.tasks.val ∨ ∀ n ∈ t.needs.val, Sound p t n) : Firm p {p with tasks := ts} :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, le, fun _ => id, fun _ ⟨o, at_, small⟩ => ⟨o, at_, Nat.le_trans small le⟩, id, fun _ => id, fun _ => id, id,
    fun h => ⟨h.refused, h.veiled, fun t mt n mn => by
      obtain ⟨place, outer, excuse⟩ := (new h t mt).elim (fun old => h.needs t old n mn) (· n mn)
      exact ⟨⟨place.verdict, place.status, place.effect⟩, fun ne => Nat.le_trans (outer ne) le, excuse⟩⟩, fun _ => rfl, fun _ => id, fun _ h no => h (old no)⟩

theorem Firm.pushed {p : Pending} {ts : Tasks} {t} (e : ts.val = p.tasks.val ++ [t]) (new : ∀ n ∈ t.needs.val, Sound p t n) : Firm p {p with tasks := ts} :=
  .queued (by rw [e, List.length_append]; exact Nat.le_add_right _ _) (fun no x mx => no x (by rw [e]; exact List.mem_append_left _ mx)) fun _ => appended e new

theorem Ordinary.plain {m cs t} (h : Ordinary m cs t) : t.work ≠ .PartialBatch := fun e => by unfold Ordinary at h; rw [e] at h; exact h

theorem Spares.pushed {p : Pending} {ts : Tasks} {t} (e : ts.val = p.tasks.val ++ [t]) (own : p.partial = false → t.work ≠ .PartialBatch) : Spares p {p with tasks := ts} :=
  .queued fun m => appended (P := fun t => t.work ≠ .PartialBatch) e (own m)

theorem add_task {m cs} {p q : Pending} {t} (h : AddTask p t q) (ok : Ordinary m cs t) (new : ∀ n ∈ t.needs.val, Sound p t n) :
    Adds m cs p q ∧ ∃ j : Nat, q.tasks.val[j]? = some t := by
  obtain ⟨ts, e, rfl⟩ := h
  exact ⟨⟨.refl _, .append e, appended e ok, .pushed e new, .pushed e fun _ => ok.plain⟩, p.tasks.val.length, by change ts.val[_]? = _; rw [e]; simp⟩

theorem placed {m cs} {p : Pending} {n diag out} (h : Placement p n diag out) : Adds m cs p out.2 := by
  rcases h.2 with ⟨_, e⟩ | ⟨_, ts, e, eq⟩
  · rw [e]; exact .refl p
  · rw [eq]; exact ⟨.refl _, .append e, appended e trivial, .pushed e fun _ m => absurd m List.not_mem_nil, .pushed e nofun⟩

/-- A row that is read for more reasons takes nothing back. -/
theorem reread {m cs} {p : Pending} {k : Std.Usize} {t u : server.flow.Task} {d e} (there : p.tasks.val[k.val]? = some t) (was : t.work = .Read d) (is : u.work = .Read e)
    (same : e.target = d.target) (more : ∀ n ∈ t.needs.val, n ∈ u.needs.val)
    (sound : Reasoned p → ∀ n ∈ u.needs.val, Placed p n.item ∧ (n.item ≠ none → OuterFirst p)) : Adds m cs p {p with tasks := p.tasks.set k u} := by
  have known {P : server.flow.Task → Prop} (h : P u) : ∀ x ∈ (p.tasks.set k u).val, x ∈ p.tasks.val ∨ P x := fun x mx => by
    rw [Slice.set_val] at mx
    rcases List.mem_or_eq_of_mem_set mx with mx | rfl
    · exact .inl mx
    · exact .inr h
  refine ⟨.refl _, fun j x at_ => ?_, known (by unfold Ordinary; rw [is]; trivial), .queued ?_ (fun no x mx => ?_) fun old => known fun x mx => ?_,
    .queued fun _ => known (P := fun t => t.work ≠ .PartialBatch) (by rw [is]; nofun)⟩
  · by_cases eq : k.val = j
    · subst eq; cases there.symm.trans at_
      exact ⟨u, by rw [Slice.set_val]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp there).1, .inr ⟨more, d, e, was, is, same⟩⟩
    · refine ⟨x, ?_, .refl x⟩
      change (p.tasks.set k _).val[j]? = _
      rw [Slice.set_val, List.getElem?_set_ne eq]; exact at_
  · rw [Slice.set_val, List.length_set]; exact Nat.le_refl _
  · obtain ⟨j, at_⟩ := List.mem_iff_getElem?.mp mx
    by_cases eq : k.val = j
    · subst eq; cases there.symm.trans at_; rw [was]; nofun
    · exact no x (List.mem_of_getElem? (i := j) (by rw [Slice.set_val, List.getElem?_set_ne eq]; exact at_))
  · exact ⟨(sound old x mx).1, (sound old x mx).2, fun ⟨_, _, bad⟩ => by rw [is] at bad; cases bad⟩

theorem read_row {a m cs n need p q} (h : ReadRow a n need p q) (at_ : Placed p need.item) (o : need.item ≠ none → OuterFirst p) :
    Adds m cs p q ∧ ∃ (j : Nat) (t : _), q.tasks.val[j]? = some t ∧ (∃ d, t.work = .Read d ∧ d.target.path = n.path) ∧ need ∈ t.needs.val := by
  obtain ⟨⟨k, q⟩, place, t, atT, d, read, demand, req, needs, add, rfl⟩ := h
  have target := (required req).1
  have there : q.tasks.val[k.val]? = some t := atT
  have first : Adds m cs p q := placed place
  refine ⟨first.trans (reread there read rfl target (fun x mx => ?_) fun old x mx => ?_), k.val, {t with work := .Read demand, needs}, ?_, ⟨demand, rfl, ?_⟩, ?_⟩
  · change x ∈ needs.val; rw [add]; exact List.mem_append_left _ mx
  · change x ∈ needs.val at mx
    rw [add] at mx
    rcases List.mem_append.mp mx with mx | mx
    · have := old.needs t (List.mem_of_getElem? there) x mx; exact ⟨this.place, this.outer⟩
    · cases List.mem_singleton.mp mx; exact ⟨first.firm.placed at_, fun ne => first.firm.ordered (o ne)⟩
  · change (q.tasks.set k _).val[k.val]? = _
    rw [Slice.set_val]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp there).1
  · rw [target]
    obtain ⟨t', d', at', w, path⟩ := place.read
    cases atT.symm.trans at'; cases read.symm.trans w; exact path
  · change need ∈ needs.val; rw [add]; exact List.mem_append_right _ List.mem_cons_self

section
variable {s : server.Server} {a : server.Authority} {m : descriptor.Method} {target : Option request.Address} {cs : Checks} {place : Option name.Name}
  {item : Option Std.Usize} {i : Std.Usize} {c : request.Check} {p q : Pending}

theorem read_concrete {n addressed role} (h : ReadsConcrete s a c item i n addressed place role p q) (at_ : Placed p item) (o : item ≠ none → OuterFirst p) :
    Adds m cs p q ∧ ∃ (j : Nat) (t : _), q.tasks.val[j]? = some t ∧ (∃ d, t.work = .Read d ∧ d.target.path = n.path) ∧
      ∃ need ∈ t.needs.val, need.key = c.permission.key ∧ need.item = item ∧ need.role = role ∧
        (need.disclose = true → ReportsMissing s a.rules.val n) ∧ (need.addressed = true → addressed = true ∨ Placing place n) := by
  obtain ⟨d, _, disclose, visible, shared, near, row⟩ := h
  dsimp only at row
  have noted {r group} (P : Prop) [Decidable P] : Adds m cs r (if P then Explained r item group i d else r) := by
    split
    · exact .explained ..
    · exact .refl _
  have before := (noted (r := p) (group := server.verdict.UNDISCLOSED) (role ≠ .Hidden ∧ Group c addressed role = server.verdict.MATCHED ∧ disclose = false)).trans
    (noted (group := server.verdict.INDEPENDENT) (role ≠ .Hidden ∧ shared = true))
  obtain ⟨adds, j, t, atT, reads, mem⟩ := read_row (m := m) (cs := cs) row (before.firm.placed at_) fun ne => before.firm.ordered (o ne)
  refine ⟨before.trans adds, j, t, atT, reads, _, mem, rfl, rfl, rfl, visible.mp, fun yes => ?_⟩
  simp only [Bool.or_eq_true, decide_eq_true_eq] at yes
  refine yes.imp (fun matched => ?_) fun yes => (near.mp yes).2
  unfold Group at matched
  cases addressed
  · cases matched
  · rfl

/-- The name of check `c` led where the caller may not see, and the caller may not learn that it leads nowhere as written. -/
def Hides (s : server.Server) (a : server.Authority) (c : request.Check) : Prop :=
  c.hidden ≠ none ∧ ∃ ps, Absent c = .Missing ps ∧ ¬ DisclosesZero s.store.catalog a.rules.val (Boundaries s) s.errors c.permission.key ps

/-- The first look at a check refuses a name that leads nowhere, if the caller may not learn that. -/
theorem absence {addressed} (h : ExplainsAbsence s a c item i addressed place p q) (at_ : Placed p item) (o : item ≠ none → OuterFirst p) :
    Adds m cs p q ∧ (c.hidden = none → ∀ ps, c.address = .Missing ps →
      DisclosesZero s.store.catalog a.rules.val (Boundaries s) s.errors c.permission.key ps ∨ Turned q item) ∧
      (item = none → Hides s a c → Veiled q.verdict) := by
  obtain ⟨d, _, h⟩ := h
  dsimp only at h
  have noted (group) : Adds m cs p (Explained p item group i d) := .explained ..
  cases away : Absent c <;> rw [away] at h <;> dsimp only at h
  case Missing rs =>
    rcases h with ⟨yes, rfl⟩ | ⟨_, rfl⟩
    · refine ⟨by split <;> first | exact noted _ | exact .refl _, fun plain ps e => .inl ?_, fun _ ⟨_, _, e, no⟩ => ?_⟩
      · rw [Absent.plain plain, e] at away; cases away; exact yes
      · cases away.symm.trans e; exact (no yes).elim
    · by_cases plain : c.hidden = none
      · rw [ite_eq_left plain]
        have refused := denied at_ o (if addressed then server.verdict.UNDISCLOSED else server.verdict.INDEPENDENT) i d
        exact ⟨.denied at_ o _ _ _, fun _ _ _ => .inr refused.2, fun _ yes => (yes.1 plain).elim⟩
      · rw [ite_eq_right plain]; exact ⟨.concealed at_ .., fun yes => (plain yes).elim, fun e _ => by subst e; exact veiled_now _⟩
  all_goals
    refine ⟨?_, fun plain ps e => (by rw [Absent.plain plain, e] at away; cases away), fun _ ⟨_, _, e, _⟩ => (by cases away.symm.trans e)⟩
  case Concrete parent =>
    rcases h with ⟨_, row⟩ | ⟨_, rfl⟩
    · exact (read_concrete row at_ o).1
    · exact .refl _
  all_goals exact h ▸ .refl _

theorem ranged {range need primary rel} (h : AddRange range need primary rel p q) (known : need.role ≠ .Hidden → need.role = .Known) (at_ : Placed p need.item)
    (o : need.item ≠ none → OuterFirst p) :
    Adds m cs p q ∧ ∃ j : Nat, q.tasks.val[j]? = some {TaskFor (.Resolve need.key range) primary with needs := singleton need, release := rel} := by
  unfold AddRange at h
  have first := explained_firm p need.item server.verdict.UNDISCLOSED need.order need.denial
  by_cases shy : need.addressed = true ∧ need.disclose = false ∧ need.role = .Known
  · rw [ite_eq_left shy] at h
    obtain ⟨adds, there⟩ := add_task (m := m) (cs := cs) h trivial fun n mn => by
      cases List.mem_singleton.mp (show n ∈ [need] from mn)
      exact ⟨first.placed at_, fun ne => first.ordered (o ne), fun _ _ _ _ => explained_caused at_ _ _ _⟩
    exact ⟨(Adds.explained ..).trans adds, there⟩
  · rw [ite_eq_right shy] at h
    exact add_task h trivial fun n mn => by
      cases List.mem_singleton.mp (show n ∈ [need] from mn)
      exact ⟨at_, o, fun _ open_ own no => (shy ⟨own, no, known open_⟩).elim⟩

/-- What a check waits for is asked, unless the round of checks ends here. -/
theorem obliged {out} (h : ObligationFor s a m c item i cs place p out) (here : Near m target cs place) (mc : c ∈ cs.val) (at_ : Placed p item)
    (o : item ≠ none → OuterFirst p) : Adds m cs p out.2 ∧ (out.1 = .Ok () → Asked s a m target cs item c out.2.tasks) := by
  obtain ⟨addressed, own, d, _, work⟩ := h
  cases addr : c.address <;> rw [addr] at work <;> dsimp only at work
  case Concrete n =>
    rcases work with ⟨_, rfl⟩ | ⟨_, r, reads, rfl⟩
    · exact ⟨.refl _, nofun⟩
    obtain ⟨more, j, t, there, read, need, mem, key, on, role, discloses, near⟩ := read_concrete (m := m) (cs := cs) reads at_ o
    refine ⟨more, fun _ => ⟨j, t, there, ?_⟩⟩
    unfold Asks; rw [addr]
    exact ⟨read, need, mem, key, on, role, discloses, fun yes => (near yes).imp own.mp (here n)⟩
  case Wildcard range =>
    rcases work with ⟨res, disclose, visible, primary, _, _, _, r, add, rfl⟩ | ⟨_, ⟨search, r, add, rfl⟩ | ⟨_, rfl⟩⟩
    · obtain ⟨more, j, there⟩ := ranged (m := m) (cs := cs) add
        (fun open_ => RoleOf.known (Classical.byContradiction fun no => open_ (RoleOf.hidden no))) at_ o
      refine ⟨more, fun _ => ⟨j, _, there, ?_⟩⟩
      unfold Asks; rw [addr]
      exact .inl ⟨res, rfl, _, rfl, rfl, rfl, visible.mp, own.mp⟩
    · obtain ⟨more, j, there⟩ := add_task (m := m) (cs := cs) add ⟨rfl, c, mc, search, addr, rfl⟩ fun _ m => absurd m List.not_mem_nil
      refine ⟨more, fun _ => ⟨j, _, there, ?_⟩⟩
      unfold Asks; rw [addr]
      exact .inr ⟨search, rfl, rfl⟩
    · exact ⟨.refl _, nofun⟩
  all_goals subst work; exact ⟨.refl _, nofun⟩

/-- One check. Even a round of checks that ends early keeps what was asked before. -/
theorem one {out} (h : ScheduleOne s a m c item i cs place p out) (here : Near m target cs place) (mc : c ∈ cs.val) (at_ : Placed p item)
    (o : item ≠ none → OuterFirst p) : Adds m cs p out.2 ∧ (out.1 = .Ok () → Settled s a m target cs item p.errors c out.2) ∧
      (item = none → Hides s a c → Veiled out.2.verdict) := by
  obtain ⟨addressed, own, q, first, view, preview, h⟩ := h
  obtain ⟨adds, gone, veil⟩ := absence (m := m) (cs := cs) first at_ o
  have same : q.errors = p.errors := by rw [adds.reported.same]
  rw [same] at preview
  have at' := adds.firm.placed at_
  have o' := fun ne => adds.firm.ordered (o ne)
  rcases h with ⟨plain, h⟩ | ⟨veiled, ⟨holds, r⟩, pursued, r', last, rfl⟩
  · cases view with
    | Allowed => subst h; exact ⟨adds, fun _ => .inl preview, veil⟩
    | Refuse =>
      subst h
      refine ⟨adds, fun _ => ?_, veil⟩
      by_cases turned : Turned q item
      · exact .inr (.inr (.inl turned))
      · exact .inr (.inr (.inr (.inl ⟨plain, preview, fun ps e => (gone plain ps e).resolve_right turned⟩)))
    | Pending =>
      obtain ⟨more, asked⟩ := obliged (target := target) h here mc at' o'
      exact ⟨adds.trans more, fun ok => .inr (.inl (asked ok)), fun e v => more.firm.veiled (veil e v)⟩
  -- What the name led to may still answer the requirement. If it cannot, the name counts as unknown.
  have tried : Adds m cs q r ∧ (holds = true → MethodPreview m c a.rules.val p.errors .Allowed ∨ Asked s a m target cs item c r.tasks) := by
    rcases pursued with ⟨_, e⟩ | ⟨_, h⟩
    · cases e; exact ⟨.refl _, nofun⟩
    cases view with
    | Allowed => cases h; exact ⟨.refl _, fun _ => .inl preview⟩
    | Refuse => cases h; exact ⟨.refl _, nofun⟩
    | Pending =>
      obtain ⟨⟨u, r'⟩, h, e⟩ := h
      cases e
      obtain ⟨more, asked⟩ := obliged (target := target) h .nowhere mc at' o'
      refine ⟨more, fun yes => .inr (asked ?_)⟩
      cases u with
      | Ok u => cases u; rfl
      | Err _ => cases yes
  obtain ⟨more, found⟩ := tried
  rcases last with ⟨yes, rfl⟩ | ⟨_, lost⟩
  · exact ⟨adds.trans more, fun _ => (found yes).imp_right .inl, fun e v => more.firm.veiled (veil e v)⟩
  · have ends := (lost_firm lost).2.2 (more.firm.placed at') fun ne => more.firm.ordered (o' ne)
    exact ⟨(adds.trans more).trans (.lost lost), fun _ => .inr (.inr (ends.imp_right fun gone => .inr ⟨veiled, gone.mono own.mp⟩)),
      fun e v => (lost_firm lost).1.veiled (more.firm.veiled (veil e v))⟩

theorem walked_checks {n xs p out} (walk : Walk (fun i c => ScheduleOne s a m c item i cs place) n xs p out) (here : Near m target cs place)
    (mine : ∀ x ∈ xs, x ∈ cs.val) (at_ : Placed p item) (o : item ≠ none → OuterFirst p) :
    Adds m cs p out.2 ∧ (out.1 = .Ok () → ∀ c ∈ xs, Settled s a m target cs item p.errors c out.2) ∧
      (out.1 = .Ok () → item = none → ∀ c ∈ xs, Hides s a c → Veiled out.2.verdict) := by
  induction walk with
  | nil => exact ⟨.refl _, fun _ _ m => absurd m List.not_mem_nil, fun _ _ _ m => absurd m List.not_mem_nil⟩
  | @more i n x xs p t out _ head _ ih =>
    obtain ⟨adds, first, veil⟩ := one head here (mine x List.mem_cons_self) at_ o
    obtain ⟨more, rest, veils⟩ := ih (fun y my => mine y (List.mem_cons_of_mem _ my)) (adds.firm.placed at_) fun ne => adds.firm.ordered (o ne)
    refine ⟨adds.trans more, fun ok c mem => ?_, fun ok e c mem v => (List.mem_cons.mp mem).elim
      (fun same => more.firm.veiled (veil e (same ▸ v))) (veils ok e c · v)⟩
    have same : t.errors = p.errors := by have := adds.reported.same; dsimp only at this; rw [this]
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (first rfl).kept more.grown more.firm fun ne => adds.firm.ordered (o ne)
    · exact same ▸ rest ok c mem
  | stop _ head => exact ⟨(one head here (mine _ List.mem_cons_self) at_ o).1, nofun, nofun⟩

/-- **Every check is settled or asked**, and a name that led nowhere, or where the caller may not see, is noted. -/
theorem all_asked {hidden out} (h : Scheduled s a m target hidden cs item p out) (at_ : Placed p item) (o : item ≠ none → OuterFirst p) : Adds m cs p out.2 ∧
    (out.1 = .Ok () → ∀ c ∈ cs.val, Settled s a m target cs item p.errors c out.2) ∧ (NamesNothing target cs.val → (VerdictOf out.2 item).absent = true) ∧
    (out.1 = .Ok () → item = none → ∀ c ∈ cs.val, Hides s a c → Veiled out.2.verdict) := by
  obtain ⟨place, here, q, marks, h⟩ := h
  have here : Near m target cs place := by
    rcases here with ⟨_, rfl⟩ | ⟨_, here⟩
    · exact .nowhere
    · exact fun n near => ⟨place, here, near⟩
  have first : Adds m cs p q := by
    rcases marks with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact .missed ..
    · exact .refl _
  obtain ⟨more, settled, veils⟩ := walked_checks h here (fun _ => id) (first.firm.placed at_) fun ne => first.firm.ordered (o ne)
  rw [show q.errors = p.errors by rw [first.reported.same]] at settled
  refine ⟨first.trans more, settled, fun gone => more.firm.gone item ?_, veils⟩
  rcases marks with ⟨_, rfl⟩ | ⟨no, _⟩
  · exact missed_at at_
  · exact (no gone).elim
end

#print axioms all_asked
end AuthzProof.Released
