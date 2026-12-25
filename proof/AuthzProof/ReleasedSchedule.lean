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

/-! ## What is decided stays decided -/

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
  excuse : (∃ key range, t.work = .Resolve key range) → n.addressed = true → n.disclose = false → Caused p n.item
/-- **A refusal always says why.** So does the one that a missing row causes beside a concealed name. -/
structure Reasoned (p : Pending) : Prop where
  refused : p.verdict.refused = true → Caused p none
  veiled : ∀ item, (VerdictOf p item).concealed = true → Caused p item
  needs : ∀ t ∈ p.tasks.val, ∀ n ∈ t.needs.val, Sound p t n

theorem Reasoned.moved {p q : Pending} (h : Reasoned p) (tasks : q.tasks = p.tasks) (outer : q.outer = p.outer) (verdict : q.verdict = p.verdict)
    (verdicts : q.verdicts = p.verdicts) (slots : q.statuses.val.length = p.statuses.val.length) : Reasoned q := by
  have same : ∀ item, VerdictOf q item = VerdictOf p item := fun item => by cases item <;> simp only [VerdictOf, verdict, verdicts]
  refine ⟨fun yes => ?_, fun item yes => ?_, fun t mt n mn => ?_⟩
  · unfold Caused; rw [same]; exact h.refused (verdict ▸ yes)
  · unfold Caused; rw [same] at yes ⊢; exact h.veiled item yes
  · obtain ⟨place, first, excuse⟩ := h.needs t (tasks ▸ mt) n mn
    exact ⟨⟨by rw [verdicts]; exact place.verdict, by rw [slots]; exact place.status⟩, fun ne => by unfold OuterFirst; rw [outer, tasks]; exact first ne,
      fun a b c => by unfold Caused; rw [same]; exact excuse a b c⟩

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
  sound : Reasoned p → Reasoned q

theorem Firm.refl (p : Pending) : Firm p p := ⟨rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, fun _ => id, fun _ => id, id, fun _ => id, id⟩
theorem Firm.ordered {p q : Pending} (h : Firm p q) (o : OuterFirst p) : OuterFirst q := by
  unfold OuterFirst at o ⊢; rw [h.outer]; exact Nat.le_trans o h.longer
theorem Firm.trans {p q r : Pending} (a : Firm p q) (b : Firm q r) : Firm p r :=
  ⟨b.batch.trans a.batch, b.outer.trans a.outer, b.mode.trans a.mode, b.slots.trans a.slots, b.places.trans a.places, b.proposals.trans a.proposals,
    Nat.le_trans a.longer b.longer, fun i h => b.failed i (a.failed i h), fun o h => b.stopped (a.ordered o) (a.stopped o h), fun h => b.refused (a.refused h),
    fun i h => b.caused i (a.caused i h), fun h => b.sound (a.sound h)⟩
theorem Firm.placed {p q item} (h : Firm p q) (at_ : Placed p item) : Placed q item := ⟨h.places ▸ at_.verdict, h.slots ▸ at_.status⟩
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
  refine ⟨d, ?_⟩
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

/-- Changing one verdict to another that keeps its cause takes nothing back. -/
theorem firm_verdict {p : Pending} {v : server.verdict.Verdict} {item} (cause : Caused p item → v.first ≠ none)
    (refused : item = none → (p.verdict.refused = true → v.refused = true) ∧ (Reasoned p → v.refused = true → v.first ≠ none))
    (veiled : Reasoned p → v.concealed = true → v.first ≠ none) : Firm p (WithVerdict p v item) := by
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
    by rw [tasks]; exact Nat.le_refl _, ?_, fun _ => ?_, ?_, caused, fun h => ⟨?_, ?_, ?_⟩⟩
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
    exact ⟨(with_verdict_judged p v item).placed place, fun ne => by unfold OuterFirst; rw [same]; exact outer ne, fun a b c => caused _ (excuse a b c)⟩

theorem with_caused (v : server.verdict.Verdict) (group order denial) : (v.with group order denial).first ≠ none := by
  unfold server.verdict.Verdict.with; split
  · nofun
  · rename_i no; intro e; exact no (by unfold Yields; rw [e]; trivial)

theorem with_refused (v : server.verdict.Verdict) (group order denial) : (v.with group order denial).refused = v.refused := by
  unfold server.verdict.Verdict.with; split <;> rfl

theorem explained_firm (p item group order denial) : Firm p (Explained p item group order denial) :=
  firm_verdict (fun _ => with_caused _ _ _ _) (fun e => by cases e; exact ⟨fun h => (with_refused ..).trans h, fun _ _ => with_caused _ _ _ _⟩)
    fun _ _ => with_caused _ _ _ _

theorem explained_caused {p item} (at_ : Placed p item) (group order denial) : Caused (Explained p item group order denial) item := by
  unfold Caused Explained WithVerdict
  cases item with
  | none => exact with_caused _ _ _ _
  | some i =>
    dsimp only
    rw [shown_verdict]
    unfold VerdictOf
    dsimp only
    rw [Slice.set_val, List.getElem?_set_self (at_.verdict i rfl)]
    exact with_caused _ _ _ _

theorem deferring_firm (p item) : Firm p (Deferring p item) := by
  cases item with
  | none => exact .refl p
  | some i =>
    unfold Deferring; dsimp only; split
    · exact .refl p
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, fun _ => id, fun o _ => ⟨p.outer, rfl, o⟩, id, fun _ => id, fun h => h.moved rfl rfl rfl rfl rfl⟩

theorem refuse_firm {p item} (cause : Caused p item) : Firm p (RefuseNow p item) :=
  (deferring_firm p item).trans (firm_verdict (fun _ => cause) (fun _ => ⟨fun _ => rfl, fun _ _ => cause⟩) fun _ _ => cause)

/-- A missing row takes nothing back, and if it refuses the call, a concealed name has given the cause. -/
theorem missed_firm (p item) : Firm p (MissNow p item) := by
  have step {q : Pending} (same : VerdictOf q item = VerdictOf p item) : Firm q (WithVerdict q (VerdictOf p item).missed item) := by
    rw [← same]
    have because (r : Reasoned q) (yes : (VerdictOf q item).concealed = true) : (VerdictOf q item).missed.first ≠ none := r.veiled item yes
    refine firm_verdict id (fun e => ⟨fun h => ?_, fun r h => ?_⟩) because <;> subst e
    · change (q.verdict.refused || q.verdict.concealed) = true; rw [h]; rfl
    · exact ((Bool.or_eq_true ..).mp h).elim r.refused (because r)
  unfold MissNow Decided
  split
  · exact (deferring_firm p item).trans (step (deferring_verdict ..))
  · exact step rfl

theorem concealed_firm {p item} (cause : Caused p item) : Firm p (ConcealNow p item) := by
  have step {q : Pending} (same : VerdictOf q item = VerdictOf p item) : Firm q (WithVerdict q (VerdictOf p item).veiled item) := by
    refine firm_verdict (fun _ => cause) (fun e => ⟨fun h => ?_, fun _ _ => cause⟩) fun _ _ => cause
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

/-! ## What a check asks -/

/-- Check `c` is about the row that the call addresses: through the addressed field, or through another field that names the same row. -/
def OnTarget (m : descriptor.Method) (target : Option request.Address) (cs : Checks) (c : request.Check) (n : name.Name) : Prop :=
  Enforcement.Addressed m c ∨ ∃ place, AddressedRow target m cs place ∧ Placing place n

/-- What the task asks is whether check `c`, one of `cs`, holds on behalf of `item`. -/
def Asks (s : server.Server) (a : server.Authority) (m : descriptor.Method) (target : Option request.Address) (cs : Checks) (item : Option Std.Usize)
    (c : request.Check) (t : server.flow.Task) : Prop :=
  match c.address with
  | .Concrete n => (∃ d, t.work = .Read d ∧ d.target.path = n.path) ∧
      ∃ need ∈ t.needs.val, need.key = c.permission.key ∧ need.item = item ∧ need.witness = false ∧
        (need.disclose = true → DisclosesAbsence s a c n) ∧ (need.addressed = true → OnTarget m target cs c n)
  | .Wildcard q =>
      (ResourceTarget c.target ∧ t.work = .Resolve c.permission.key q ∧ ∃ need, t.needs.val = [need] ∧ need.item = item ∧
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
    Otherwise it was the screening's to refuse, and if the name led nowhere the caller may know that. -/
def Settled (s : server.Server) (a : server.Authority) (m : descriptor.Method) (target : Option request.Address) (cs : Checks) (item : Option Std.Usize)
    (errors : policy.ErrorPolicy) (c : request.Check) (q : Pending) : Prop :=
  MethodPreview m c a.rules.val errors .Allowed ∨ Asked s a m target cs item c q.tasks ∨ Turned q item ∨
    (c.hidden = none ∧ MethodPreview m c a.rules.val errors .Refuse ∧
      ∀ ps, c.address = .Missing ps → DisclosesZero s.store.catalog a.rules.val (Boundaries s) s.errors c.permission.key ps)

/-- What a check may ask for: a row, the one resource a wildcard names, or the parents that a search check covers. -/
def Ordinary (m : descriptor.Method) (cs : Checks) (t : server.flow.Task) : Prop :=
  match t.work with
  | .Read _ | .Resolve _ _ => True
  | .FilterParents key q => t.needs.val = [] ∧ ∃ c ∈ cs.val, SearchCheck m c ∧ c.address = .Wildcard q ∧ c.permission.key = key
  | _ => False

/-- The step adds tasks and drops none, the new ones ask what a check may ask, and apart from them it only explains and refuses. -/
structure Adds (m : descriptor.Method) (cs : Checks) (p q : Pending) : Prop where
  judged : Judged {p with tasks := q.tasks} q
  grown : Grown p.tasks q.tasks
  fresh : ∀ t ∈ q.tasks.val, t ∈ p.tasks.val ∨ Ordinary m cs t
  firm : Firm p q
  spares : Spares p q
theorem Adds.of_firm {m cs p q} (h : Judged p q) (f : Firm p q) (s : Spares p q) : Adds m cs p q := by
  have same : q.tasks = p.tasks := by rw [h.same]
  exact ⟨by rw [same]; exact h, by rw [same]; exact .refl _, fun t mt => .inl (same ▸ mt), f, s⟩
theorem Adds.refl {m cs} (p : Pending) : Adds m cs p p := .of_firm (.refl p) (.refl p) (.refl p)
theorem Adds.explained {m cs} (p item group order denial) : Adds m cs p (Explained p item group order denial) :=
  .of_firm (explained_judged ..) (explained_firm ..) (explained_spares ..)
theorem Adds.denied {m cs p item} (at_ : Placed p item) (o : item ≠ none → OuterFirst p) (group order denial) :
    Adds m cs p (RefuseNow (Explained p item group order denial) item) :=
  .of_firm ((explained_judged ..).trans (refused_judged ..)) (Released.denied at_ o group order denial).1 ((explained_spares ..).trans (refused_spares ..))
theorem Adds.missed {m cs} (p item) : Adds m cs p (MissNow p item) := .of_firm (decided_judged ..) (missed_firm ..) (decided_spares ..)
theorem Adds.concealed {m cs p item} (at_ : Placed p item) (group order denial) : Adds m cs p (ConcealNow (Explained p item group order denial) item) :=
  .of_firm ((explained_judged ..).trans (decided_judged ..)) ((explained_firm ..).trans (concealed_firm (explained_caused at_ group order denial)))
    ((explained_spares ..).trans (decided_spares ..))
theorem Adds.trans {m cs} {p q r : Pending} (a : Adds m cs p q) (b : Adds m cs q r) : Adds m cs p r :=
  ⟨⟨by rw [b.judged.same, a.judged.same], b.judged.verdicts.trans a.judged.verdicts, b.judged.statuses.trans a.judged.statuses⟩, a.grown.trans b.grown,
    fun t mt => (b.fresh t mt).elim (a.fresh t) .inr, a.firm.trans b.firm, a.spares.trans b.spares⟩
theorem Settled.kept {s a m target cs item errors c p q} (h : Settled s a m target cs item errors c p) (g : Grown p.tasks q.tasks) (f : Firm p q)
    (o : item ≠ none → OuterFirst p) : Settled s a m target cs item errors c q := h.imp_right fun h => h.imp (·.kept g) (·.imp_left (f.turned o))

/-- No task proposes a new resource. -/
def NoDestination (ts : Tasks) : Prop := ∀ t ∈ ts.val, ∀ a b c d, t.work ≠ .Destination a b c d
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
theorem Firm.queued {p : Pending} {ts : Tasks} (le : p.tasks.val.length ≤ ts.val.length)
    (new : Reasoned p → ∀ t ∈ ts.val, t ∈ p.tasks.val ∨ ∀ n ∈ t.needs.val, Sound p t n) : Firm p {p with tasks := ts} :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, le, fun _ => id, fun _ ⟨o, at_, small⟩ => ⟨o, at_, Nat.le_trans small le⟩, id, fun _ => id,
    fun h => ⟨h.refused, h.veiled, fun t mt n mn => by
      obtain ⟨place, outer, excuse⟩ := (new h t mt).elim (fun old => h.needs t old n mn) (· n mn)
      exact ⟨⟨place.verdict, place.status⟩, fun ne => Nat.le_trans (outer ne) le, excuse⟩⟩⟩

theorem Firm.pushed {p : Pending} {ts : Tasks} {t} (e : ts.val = p.tasks.val ++ [t]) (new : ∀ n ∈ t.needs.val, Sound p t n) : Firm p {p with tasks := ts} :=
  .queued (by rw [e, List.length_append]; exact Nat.le_add_right _ _) fun _ => appended e new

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

theorem read_row {a m cs n need p q} (h : ReadRow a n need p q) (at_ : Placed p need.item) (o : need.item ≠ none → OuterFirst p) :
    Adds m cs p q ∧ ∃ (j : Nat) (t : _), q.tasks.val[j]? = some t ∧ (∃ d, t.work = .Read d ∧ d.target.path = n.path) ∧ need ∈ t.needs.val := by
  obtain ⟨⟨k, q⟩, place, t, atT, d, read, demand, req, needs, add, rfl⟩ := h
  have target := (required req).1
  have there : q.tasks.val[k.val]? = some t := atT
  have lt' := (List.getElem?_eq_some_iff.mp there).1
  have grown : Extends t {t with work := .Read demand, needs} :=
    .inr ⟨fun x mx => by change x ∈ needs.val; rw [add]; exact List.mem_append_left _ mx, d, demand, read, rfl, target⟩
  have put : (q.tasks.set k {t with work := .Read demand, needs}).val[k.val]? = some {t with work := .Read demand, needs} := by
    rw [Slice.set_val]; exact List.getElem?_set_self lt'
  have was {P : server.flow.Task → Prop} (h : P {t with work := .Read demand, needs}) :
      ∀ x ∈ (q.tasks.set k {t with work := .Read demand, needs}).val, x ∈ q.tasks.val ∨ P x := fun x mx => by
    rw [Slice.set_val] at mx
    rcases List.mem_or_eq_of_mem_set mx with mx | rfl
    · exact .inl mx
    · exact .inr h
  have first : Adds m cs p q := placed place
  refine ⟨first.trans ⟨.refl _, fun j x at_ => ?_, was trivial, .queued ?_ fun old => was fun x mx => ?_, .queued fun _ => was (P := fun t => t.work ≠ .PartialBatch) nofun⟩, k.val, _, put, ⟨demand, rfl, ?_⟩, ?_⟩
  · by_cases e : k.val = j
    · subst e; cases there.symm.trans at_; exact ⟨_, put, grown⟩
    · refine ⟨x, ?_, .refl x⟩
      change (q.tasks.set k _).val[j]? = _
      rw [Slice.set_val, List.getElem?_set_ne e]; exact at_
  · rw [Slice.set_val, List.length_set]; exact Nat.le_refl _
  · suffices all : Placed q x.item ∧ (x.item ≠ none → OuterFirst q) from ⟨all.1, all.2, fun ⟨_, _, bad⟩ => by cases bad⟩
    change x ∈ needs.val at mx
    rw [add] at mx
    rcases List.mem_append.mp mx with mx | mx
    · have := old.needs t (List.mem_of_getElem? there) x mx; exact ⟨this.place, this.outer⟩
    · cases List.mem_singleton.mp mx; exact ⟨first.firm.placed at_, fun ne => first.firm.ordered (o ne)⟩
  · rw [target]
    obtain ⟨t', d', at', w, path⟩ := place.read
    cases atT.symm.trans at'; cases read.symm.trans w; exact path
  · change need ∈ needs.val; rw [add]; exact List.mem_append_right _ List.mem_cons_self

section
variable {s : server.Server} {a : server.Authority} {m : descriptor.Method} {target : Option request.Address} {cs : Checks} {place : Option name.Name}
  {item : Option Std.Usize} {i : Std.Usize} {c : request.Check} {p q : Pending}

/-- The first look at a check refuses a name that leads nowhere, if the caller may not learn that. -/
theorem absence {addressed} (h : ExplainsAbsence s a c item i addressed p q) (at_ : Placed p item) (o : item ≠ none → OuterFirst p) :
    Adds m cs p q ∧ (c.hidden = none → ∀ ps, c.address = .Missing ps →
      DisclosesZero s.store.catalog a.rules.val (Boundaries s) s.errors c.permission.key ps ∨ Turned q item) := by
  obtain ⟨d, _, h⟩ := h
  dsimp only at h
  have noted (group) : Adds m cs p (Explained p item group i d) := .explained ..
  cases away : Absent c <;> rw [away] at h <;> dsimp only at h
  case Missing rs =>
    rcases h with ⟨yes, rfl⟩ | ⟨_, rfl⟩
    · refine ⟨by split <;> first | exact noted _ | exact .refl _, fun plain ps e => .inl ?_⟩
      rw [Absent.plain plain, e] at away; cases away; exact yes
    · by_cases plain : c.hidden = none
      · rw [ite_eq_left plain]
        have refused := denied at_ o (if addressed then server.verdict.UNDISCLOSED else server.verdict.INDEPENDENT) i d
        exact ⟨.denied at_ o _ _ _, fun _ _ _ => .inr refused.2⟩
      · rw [ite_eq_right plain]; exact ⟨.concealed at_ .., fun yes => (plain yes).elim⟩
  all_goals
    refine ⟨?_, fun plain ps e => by rw [Absent.plain plain, e] at away; cases away⟩
  case Concrete parent =>
    rcases h with ⟨_, ⟨_, _, _, row⟩ | ⟨_, rfl⟩⟩ | ⟨_, rfl⟩
    · exact (read_row row at_ o).1
    all_goals exact .refl _
  all_goals exact h ▸ .refl _

theorem read_concrete {n addressed} (h : ReadsConcrete s a c item i n addressed place p q) (addr : c.address = .Concrete n)
    (own : addressed = true ↔ Enforcement.Addressed m c) (here : AddressedRow target m cs place) (at_ : Placed p item) (o : item ≠ none → OuterFirst p) :
    Adds m cs p q ∧ (Asked s a m target cs item c q.tasks ∨ Turned q item) := by
  obtain ⟨d, _, ⟨_, rfl⟩ | ⟨_, disclose, visible, shared, near, row⟩⟩ := h
  · have refused := denied at_ o (Group c addressed) i d
    exact ⟨.denied at_ o _ _ _, .inr refused.2⟩
  dsimp only at row
  have noted {r group} (P : Prop) [Decidable P] : Adds m cs r (if P then Explained r item group i d else r) := by
    split
    · exact .explained ..
    · exact .refl _
  have before := (noted (r := p) (group := server.verdict.UNDISCLOSED) (c.hidden = none ∧ Group c addressed = server.verdict.MATCHED ∧ disclose = false)).trans
    (noted (group := server.verdict.INDEPENDENT) (c.hidden = none ∧ shared = true))
  obtain ⟨adds, j, t, atT, reads, mem⟩ := read_row (m := m) (cs := cs) row (before.firm.placed at_) fun ne => before.firm.ordered (o ne)
  refine ⟨before.trans adds, .inl ⟨j, t, atT, ?_⟩⟩
  unfold Asks; rw [addr]
  refine ⟨reads, _, mem, rfl, rfl, rfl, visible.mp, fun yes => ?_⟩
  simp only [Bool.or_eq_true, decide_eq_true_eq] at yes
  rcases yes with matched | yes
  · refine .inl (own.mp ?_)
    unfold Group at matched
    cases addressed
    · cases matched
    · rfl
  · exact .inr ⟨place, here, (near.mp yes).2⟩

theorem ranged {range need primary rel} (h : AddRange range need primary rel p q) (at_ : Placed p need.item) (o : need.item ≠ none → OuterFirst p) :
    Adds m cs p q ∧ ∃ j : Nat, q.tasks.val[j]? = some {TaskFor (.Resolve need.key range) primary with needs := singleton need, release := rel} := by
  unfold AddRange at h
  have first := explained_firm p need.item server.verdict.UNDISCLOSED need.order need.denial
  by_cases shy : need.addressed = true ∧ need.disclose = false
  · rw [ite_eq_left shy] at h
    obtain ⟨adds, there⟩ := add_task (m := m) (cs := cs) h trivial fun n mn => by
      cases List.mem_singleton.mp (show n ∈ [need] from mn)
      exact ⟨first.placed at_, fun ne => first.ordered (o ne), fun _ _ _ => explained_caused at_ _ _ _⟩
    exact ⟨(Adds.explained ..).trans adds, there⟩
  · rw [ite_eq_right shy] at h
    exact add_task h trivial fun n mn => by
      cases List.mem_singleton.mp (show n ∈ [need] from mn)
      exact ⟨at_, o, fun _ own no => (shy ⟨own, no⟩).elim⟩

/-- One check. Even a round of checks that ends early keeps what was asked before. -/
theorem one {out} (h : ScheduleOne s a m c item i cs place p out) (here : AddressedRow target m cs place) (mc : c ∈ cs.val) (at_ : Placed p item)
    (o : item ≠ none → OuterFirst p) : Adds m cs p out.2 ∧ (out.1 = .Ok () → Settled s a m target cs item p.errors c out.2) := by
  obtain ⟨addressed, own, q, first, view, preview, h⟩ := h
  obtain ⟨adds, gone⟩ := absence (m := m) (cs := cs) first at_ o
  have same : q.errors = p.errors := by rw [adds.judged.same]
  rw [same] at preview
  have at' := adds.firm.placed at_
  have o' := fun ne => adds.firm.ordered (o ne)
  cases view with
  | Allowed => subst h; exact ⟨adds, fun _ => .inl preview⟩
  | Refuse =>
    rcases h with ⟨plain, rfl⟩ | ⟨_, d, _, rfl⟩
    · refine ⟨adds, fun _ => ?_⟩
      by_cases turned : Turned q item
      · exact .inr (.inr (.inl turned))
      · exact .inr (.inr (.inr ⟨plain, preview, fun ps e => (gone plain ps e).resolve_right turned⟩))
    · have refused := denied at' o' (Group c addressed) i d
      exact ⟨adds.trans (.denied at' o' _ _ _), fun _ => .inr (.inr (.inl refused.2))⟩
  | Pending =>
    obtain ⟨addressed, own, d, _, work⟩ := h
    cases addr : c.address <;> rw [addr] at work <;> dsimp only at work
    case Concrete n =>
      obtain ⟨r, reads, rfl⟩ := work
      obtain ⟨more, ends⟩ := read_concrete (m := m) (cs := cs) reads addr own here at' o'
      exact ⟨adds.trans more, fun _ => .inr (ends.imp_right .inl)⟩
    case Wildcard range =>
      rcases work with ⟨res, disclose, visible, primary, _, _, _, r, add, rfl⟩ | ⟨_, ⟨search, r, add, rfl⟩ | ⟨_, rfl⟩⟩
      · obtain ⟨more, j, there⟩ := ranged (m := m) (cs := cs) add at' o'
        refine ⟨adds.trans more, fun _ => .inr (.inl ⟨j, _, there, ?_⟩)⟩
        unfold Asks; rw [addr]
        exact .inl ⟨res, rfl, _, rfl, rfl, visible.mp, own.mp⟩
      · obtain ⟨more, j, there⟩ := add_task (m := m) (cs := cs) add ⟨rfl, c, mc, search, addr, rfl⟩ fun _ m => absurd m List.not_mem_nil
        refine ⟨adds.trans more, fun _ => .inr (.inl ⟨j, _, there, ?_⟩)⟩
        unfold Asks; rw [addr]
        exact .inr ⟨search, rfl, rfl⟩
      · exact ⟨adds, nofun⟩
    all_goals subst work; exact ⟨adds, nofun⟩

/-- **Every check is settled or asked.** -/
theorem all_asked {out} (h : Scheduled s a m target cs item p out) (at_ : Placed p item) (o : item ≠ none → OuterFirst p) : Adds m cs p out.2 ∧
    (out.1 = .Ok () → ∀ c ∈ cs.val, Settled s a m target cs item p.errors c out.2) := by
  obtain ⟨place, here, q, marks, h⟩ := h
  have first : Adds m cs p q := by
    rcases marks with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact .missed ..
    · exact .refl _
  suffices rest : Adds m cs q out.2 ∧ (out.1 = .Ok () → ∀ c ∈ cs.val, Settled s a m target cs item q.errors c out.2) by
    refine ⟨first.trans rest.1, ?_⟩
    rw [show q.errors = p.errors by rw [first.judged.same]] at rest; exact rest.2
  have at_ := first.firm.placed at_
  have o := fun ne => first.firm.ordered (o ne)
  suffices go : ∀ {n xs p out}, Walk (fun i c => ScheduleOne s a m c item i cs place) n xs p out → (∀ x ∈ xs, x ∈ cs.val) → Placed p item →
      (item ≠ none → OuterFirst p) → Adds m cs p out.2 ∧ (out.1 = .Ok () → ∀ c ∈ xs, Settled s a m target cs item p.errors c out.2) from
    go h (fun _ => id) at_ o
  intro n xs p out walk
  induction walk with
  | nil => exact fun _ _ _ => ⟨.refl _, fun _ _ m => absurd m List.not_mem_nil⟩
  | @more i n x xs p t out _ head _ ih =>
    intro mine at_ o
    obtain ⟨adds, first⟩ := one head here (mine x List.mem_cons_self) at_ o
    obtain ⟨more, rest⟩ := ih (fun y my => mine y (List.mem_cons_of_mem _ my)) (adds.firm.placed at_) fun ne => adds.firm.ordered (o ne)
    refine ⟨adds.trans more, fun ok c mem => ?_⟩
    have same : t.errors = p.errors := by have := adds.judged.same; dsimp only at this; rw [this]
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (first rfl).kept more.grown more.firm fun ne => adds.firm.ordered (o ne)
    · exact same ▸ rest ok c mem
  | stop _ head => exact fun mine at_ o => ⟨(one head here (mine _ List.mem_cons_self) at_ o).1, nofun⟩
end

#print axioms all_asked
end AuthzProof.Released
