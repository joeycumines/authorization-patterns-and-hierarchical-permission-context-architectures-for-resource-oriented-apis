module
public import AuthzProof.Chain
public import AuthzProof.PhasedBatch

/-! §4.3. **Commutative verdict tally algebra and multi-step `World.Tells` preservation.**

    A `Verdict` is the free join-semilattice closure of `(refused, absent, concealed, causes)`
    under the rule `refused := refused ∨ (absent ∧ concealed)` and minimum cause by
    lexicographic `(group, order)`. Because joins are commutative, associative, and idempotent,
    the final verdict and refusal status of a call depend only on the set of causes and flags
    contributed under a `World`, independent of task grouping, read deduplication, or phase split. -/

@[expose] public section
open Aeneas.Bounded authz server.flow server.verdict
open alloc.vec (Vec)
set_option linter.deprecated.syntax false
set_option autoImplicit false

namespace AuthzProof.RunTally
open Enforcement Gives SchemaRules Grants Chain

/-! ## 1. The commutative Verdict semilattice -/

/-- Order-independent summary of what a single `Verdict` has accumulated. -/
structure Tally where
  refused : Prop
  absent : Prop
  concealed : Prop
  causes : Cause → Prop

namespace Tally

def empty : Tally := ⟨False, False, False, fun _ => False⟩
def ofCause (c : Cause) : Tally := ⟨False, False, False, (· = c)⟩
def ofRefuse : Tally := ⟨True, False, False, fun _ => False⟩
def ofAbsent : Tally := ⟨False, True, False, fun _ => False⟩
def ofConceal : Tally := ⟨False, False, True, fun _ => False⟩

def join (a b : Tally) : Tally :=
  ⟨a.refused ∨ b.refused, a.absent ∨ b.absent, a.concealed ∨ b.concealed, fun c => a.causes c ∨ b.causes c⟩

def Equiv (a b : Tally) : Prop :=
  (a.refused ↔ b.refused) ∧ (a.absent ↔ b.absent) ∧ (a.concealed ↔ b.concealed) ∧
    ∀ c, a.causes c ↔ b.causes c

theorem Equiv.refl (a : Tally) : Equiv a a := ⟨Iff.rfl, Iff.rfl, Iff.rfl, fun _ => Iff.rfl⟩
theorem Equiv.symm {a b : Tally} (h : Equiv a b) : Equiv b a := ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, fun c => (h.2.2.2 c).symm⟩
theorem Equiv.trans {a b c : Tally} (h : Equiv a b) (k : Equiv b c) : Equiv a c :=
  ⟨h.1.trans k.1, h.2.1.trans k.2.1, h.2.2.1.trans k.2.2.1, fun x => (h.2.2.2 x).trans (k.2.2.2 x)⟩

theorem join_comm (a b : Tally) : Equiv (join a b) (join b a) :=
  ⟨or_comm, or_comm, or_comm, fun _ => or_comm⟩

theorem join_assoc (a b c : Tally) : Equiv (join (join a b) c) (join a (join b c)) :=
  ⟨or_assoc, or_assoc, or_assoc, fun _ => or_assoc⟩

theorem join_idem (a : Tally) : Equiv (join a a) a :=
  ⟨by simp [join], by simp [join], by simp [join], fun _ => by simp [join]⟩

theorem join_empty_left (a : Tally) : Equiv (join empty a) a :=
  ⟨by simp [join, empty], by simp [join, empty], by simp [join, empty], fun _ => by simp [join, empty]⟩

theorem join_empty_right (a : Tally) : Equiv (join a empty) a :=
  ⟨by simp [join, empty], by simp [join, empty], by simp [join, empty], fun _ => by simp [join, empty]⟩

/-- The closed refusal predicate: refused directly, or both absent and concealed. -/
def isRefused (t : Tally) : Prop := t.refused ∨ (t.absent ∧ t.concealed)

end Tally

/-- `o` is a minimum cause in `P` under lexicographic `(group, order)`. -/
def MinCause (P : Cause → Prop) : Option Cause → Prop
  | none => ∀ c, ¬ P c
  | some c => P c ∧ ∀ d, P d → ¬ Before d.group d.order c

/-- A set of causes is position-functional when `(group, order)` uniquely determines `denial`. -/
def Functional (P : Cause → Prop) : Prop :=
  ∀ a b, P a → P b → a.group = b.group → a.order = b.order → a.denial = b.denial

theorem Cause.ext_fields {a b : Cause} (g : a.group = b.group) (o : a.order = b.order) (d : a.denial = b.denial) : a = b := by
  cases a; cases b; cases g; cases o; cases d; rfl

theorem MinCause.unique {P : Cause → Prop} {x y : Option Cause} (fn : Functional P)
    (hx : MinCause P x) (hy : MinCause P y) : x = y := by
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some c => exact (hx c hy.1).elim
  | some a =>
    cases y with
    | none => exact (hy a hx.1).elim
    | some b =>
      obtain ⟨hg, ho⟩ := Before.level (hy.2 a hx.1) (hx.2 b hy.1)
      exact congrArg some (Cause.ext_fields hg ho (fn a b hx.1 hy.1 hg ho))

theorem MinCause.iff {P Q : Cause → Prop} {x : Option Cause} (h : ∀ c, P c ↔ Q c) (mx : MinCause P x) :
    MinCause Q x := by
  cases x with
  | none => intro c qc; exact mx c ((h c).mpr qc)
  | some c => exact ⟨(h c).mp mx.1, fun d qd => mx.2 d ((h d).mpr qd)⟩

theorem Before.total_or_eq (a b : Cause) :
    Before a.group a.order b ∨ Before b.group b.order a ∨ (a.group = b.group ∧ a.order = b.order) := by
  unfold Before
  by_cases h1 : a.group.val < b.group.val
  · exact .inl (.inl h1)
  by_cases h2 : b.group.val < a.group.val
  · exact .inr (.inl (.inl h2))
  have hg : a.group = b.group := UScalar.val_inj (by omega)
  by_cases h3 : a.order.val < b.order.val
  · exact .inl (.inr ⟨hg, h3⟩)
  by_cases h4 : b.order.val < a.order.val
  · exact .inr (.inl (.inr ⟨hg.symm, h4⟩))
  exact .inr (.inr ⟨hg, UScalar.val_inj (by omega)⟩)

theorem MinCause.with {P : Cause → Prop} {v : Verdict} (h : MinCause P v.first) (g : Std.U8) (o : Std.Usize)
    (d : server.Status) : MinCause (fun x => P x ∨ x = ⟨g, o, d⟩) (v.with g o d).first := by
  unfold Verdict.with
  cases hf : v.first with
  | none =>
    rw [hf] at h
    simp only [Yields, hf, ite_true]
    refine ⟨.inr rfl, fun x hx => ?_⟩
    rcases hx with px | rfl
    · exact (h x px).elim
    · exact Before.irrefl _
  | some c =>
    rw [hf] at h
    simp only [Yields, hf]
    by_cases hy : Before g o c
    · simp only [hy, ite_true]
      refine ⟨.inr rfl, fun x hx => ?_⟩
      rcases hx with px | rfl
      · intro hb; exact h.2 x px (Before.trans hb hy)
      · exact Before.irrefl _
    · simp only [hy, ite_false]
      rw [hf]
      refine ⟨.inl h.1, fun x hx => ?_⟩
      rcases hx with px | rfl
      · exact h.2 x px
      · exact hy

/-- Exact correspondence between a runtime `Verdict` and an order-independent `Tally`. -/
structure MatchesVerdict (v : Verdict) (t : Tally) : Prop where
  refused : v.refused = true ↔ t.isRefused
  absent : v.absent = true ↔ t.absent
  concealed : v.concealed = true ↔ t.concealed
  first : MinCause t.causes v.first

theorem MatchesVerdict.equiv {v : Verdict} {a b : Tally} (h : MatchesVerdict v a) (e : Tally.Equiv a b) :
    MatchesVerdict v b where
  refused := h.refused.trans (by unfold Tally.isRefused; exact or_congr e.1 (and_congr e.2.1 e.2.2.1))
  absent := h.absent.trans e.2.1
  concealed := h.concealed.trans e.2.2.1
  first := h.first.iff e.2.2.2

theorem MatchesVerdict.open (spares : Bool) : MatchesVerdict (Unheard spares) Tally.empty where
  refused := by simp [Tally.isRefused, Tally.empty]
  absent := by simp [Tally.empty]
  concealed := by simp [Tally.empty]
  first := fun _ h => h

theorem MatchesVerdict.with {v : Verdict} {t : Tally} (h : MatchesVerdict v t) (g : Std.U8) (o : Std.Usize)
    (d : server.Status) : MatchesVerdict (v.with g o d) (t.join (Tally.ofCause ⟨g, o, d⟩)) where
  refused := by
    have : (v.with g o d).refused = v.refused := by unfold Verdict.with; split <;> rfl
    rw [this]; exact h.refused.trans (by simp [Tally.isRefused, Tally.join, Tally.ofCause])
  absent := by
    have : (v.with g o d).absent = v.absent := by unfold Verdict.with; split <;> rfl
    rw [this]; exact h.absent.trans (by simp [Tally.join, Tally.ofCause])
  concealed := by
    have : (v.with g o d).concealed = v.concealed := by unfold Verdict.with; split <;> rfl
    rw [this]; exact h.concealed.trans (by simp [Tally.join, Tally.ofCause])
  first := h.first.with g o d

theorem MatchesVerdict.refuse {v : Verdict} {t : Tally} (h : MatchesVerdict v t) :
    MatchesVerdict {v with refused := true} (t.join Tally.ofRefuse) where
  refused := by simp [Tally.isRefused, Tally.join, Tally.ofRefuse]
  absent := h.absent.trans (by simp [Tally.join, Tally.ofRefuse])
  concealed := h.concealed.trans (by simp [Tally.join, Tally.ofRefuse])
  first := h.first.iff (by simp [Tally.join, Tally.ofRefuse])

theorem MatchesVerdict.missed {v : Verdict} {t : Tally} (h : MatchesVerdict v t) :
    MatchesVerdict v.missed (t.join Tally.ofAbsent) where
  refused := by
    unfold Verdict.missed
    simp only [Bool.or_eq_true, h.refused, h.concealed, Tally.isRefused, Tally.join, Tally.ofAbsent, or_true, true_and]
    tauto
  absent := by simp [Verdict.missed, Tally.join, Tally.ofAbsent]
  concealed := h.concealed.trans (by simp [Tally.join, Tally.ofAbsent])
  first := h.first.iff (by simp [Tally.join, Tally.ofAbsent])

theorem MatchesVerdict.veiled {v : Verdict} {t : Tally} (h : MatchesVerdict v t) :
    MatchesVerdict v.veiled (t.join Tally.ofConceal) where
  refused := by
    unfold Verdict.veiled
    simp only [Bool.or_eq_true, h.refused, h.absent, Tally.isRefused, Tally.join, Tally.ofConceal, or_true, and_true]
    tauto
  absent := h.absent.trans (by simp [Tally.join, Tally.ofConceal])
  concealed := by simp [Verdict.veiled, Tally.join, Tally.ofConceal]
  first := h.first.iff (by simp [Tally.join, Tally.ofConceal])

/-- Two verdicts matching equivalent functional tallies agree on every observable field. -/
theorem MatchesVerdict.eq_said {v1 v2 : Verdict} {t1 t2 : Tally}
    (h1 : MatchesVerdict v1 t1) (h2 : MatchesVerdict v2 t2)
    (eq : Tally.Equiv t1 t2) (fn : Functional t1.causes) :
    v1.refused = v2.refused ∧ v1.absent = v2.absent ∧ v1.concealed = v2.concealed ∧
      v1.first = v2.first ∧ v1.reason = v2.reason ∧ v1.said = v2.said := by
  have h2' := h2.equiv eq.symm
  have hr : v1.refused = v2.refused := Bool.eq_iff_iff.mpr (h1.refused.trans h2'.refused.symm)
  have ha : v1.absent = v2.absent := Bool.eq_iff_iff.mpr (h1.absent.trans h2'.absent.symm)
  have hc : v1.concealed = v2.concealed := Bool.eq_iff_iff.mpr (h1.concealed.trans h2'.concealed.symm)
  have hf : v1.first = v2.first := MinCause.unique fn h1.first h2'.first
  have hre : v1.reason = v2.reason := by unfold Verdict.reason; rw [hf]
  have hs : v1.said = v2.said := by unfold Verdict.said; rw [hr, hre]
  exact ⟨hr, ha, hc, hf, hre, hs⟩

/-- A `Verdict` with an `UNDISCLOSED` cause stays `Undisclosed` under any further updates,
    and no non-`UNDISCLOSED` cause can ever displace its minimum cause. -/
theorem MinCause.undisclosed_wins {P : Cause → Prop} {c : Cause} (_h : MinCause P (some c))
    (u : c.group = UNDISCLOSED) {g : Std.U8} (other : g ≠ UNDISCLOSED) (o : Std.Usize) :
    ¬ Before g o c := by
  unfold Before
  rw [u]
  rintro (lt | ⟨eq, _⟩)
  · exact Nat.not_lt_zero _ lt
  · exact other eq

/-! ## 2. Skippable tasks cannot change settled causes -/

/-- When an operation is already refused and a task `t` is skipped, no operation-level need
    of `t` can improve `p.verdict.first`. -/
theorem skippable_refused_no_better {p : Pending} {t : Task} (ref : p.verdict.refused = true)
    (skip : Skippable p t) :
    ∀ need ∈ t.needs.val, need.item = none → ¬ Betters p.verdict t need := by
  unfold Skippable at skip
  rw [ite_eq_left ref] at skip
  intro need mn hitem hb
  exact skip ⟨need, mn, hitem, hb⟩

/-- When an operation is not refused and a task `t` is skipped, either `t` is a failed item's
    `Destination` or every need of `t` belongs to an already-denied item whose minimum cause
    cannot be improved by `t`. -/
theorem skippable_open_settled {p : Pending} {t : Task} (open_ : p.verdict.refused = false)
    (skip : Skippable p t) :
    (∃ parent id ps i s, t.work = .Destination parent id ps (some i) ∧ p.statuses.val[i.val]? = some (some s)) ∨
    (t.needs.val ≠ [] ∧ ∀ need ∈ t.needs.val, ∃ i, need.item = some i ∧
      DeniedSlot (p.statuses.val[i.val]?.join) ∧ ¬ Betters (VerdictOf p (some i)) t need) := by
  unfold Skippable at skip
  rw [ite_eq_right (by rw [open_]; exact Bool.false_ne_true)] at skip
  cases hw : t.work with
  | Destination parent id ps item =>
    rw [hw] at skip
    cases item with
    | none => exact .inr skip
    | some i =>
      obtain ⟨s, hs⟩ := skip
      exact .inl ⟨parent, id, ps, i, s, rfl, hs⟩
  | _ =>
    rw [hw] at skip
    exact .inr skip

/-- If `¬ Betters v t need`, adding `need`'s own denial `(need.group, need.order)` does not
    change `v` (unless `t` is an addressed `Resolve`, in which case even `(INDEPENDENT, 0)`
    does not change `v`!). -/
theorem not_betters_keeps_own {v : Verdict} {t : Task} {need : Need} (nb : ¬ Betters v t need)
    (non_undisclosed : need.addressed = true → (∃ key range, t.work = .Resolve key range) →
      INDEPENDENT.val ≤ need.group.val) :
    ¬ Yields v need.group need.order := by
  unfold Betters at nb
  by_cases hres : need.addressed = true ∧ ∃ key range, t.work = .Resolve key range
  · have hny : ¬ Yields v INDEPENDENT FirstSlot := fun y => nb (.inl ⟨hres, y⟩)
    cases hf : v.first with
    | none => exact (hny (by simp [Yields, hf])).elim
    | some c =>
      rw [Yields, hf] at hny ⊢
      have hge := non_undisclosed hres.1 hres.2
      unfold Before at hny ⊢
      rintro (hlt | ⟨heq, hord⟩)
      · exact hny (.inl (Nat.lt_of_le_of_lt hge hlt))
      · rw [heq] at hge
        rcases Nat.lt_or_eq_of_le hge with hlt | heq'
        · exact hny (.inl hlt)
        · have hcg : INDEPENDENT = c.group := UScalar.val_inj heq'
          have hcz : FirstSlot.val < c.order.val := Nat.lt_of_le_of_lt (Nat.zero_le _) hord
          exact hny (.inr ⟨hcg, hcz⟩)
  · intro y; exact nb (.inr ⟨hres, y⟩)

/-- For an addressed `Resolve` task, `¬ Betters v t need` also prevents any `INDEPENDENT`
    shared-row cause `(INDEPENDENT, order)` from changing `v`. -/
theorem not_betters_keeps_shared {v : Verdict} {t : Task} {need : Need} (nb : ¬ Betters v t need)
    (addr : need.addressed = true) (res : ∃ key range, t.work = .Resolve key range) (order : Std.Usize) :
    ¬ Yields v INDEPENDENT order := by
  unfold Betters at nb
  have hny : ¬ Yields v INDEPENDENT FirstSlot := fun y => nb (.inl ⟨⟨addr, res⟩, y⟩)
  cases hf : v.first with
  | none => exact (hny (by simp [Yields, hf])).elim
  | some c =>
    rw [Yields, hf] at hny ⊢
    unfold Before at hny ⊢
    rintro (hlt | ⟨heq, hord⟩)
    · exact hny (.inl hlt)
    · exact hny (.inr ⟨heq, Nat.lt_of_le_of_lt (Nat.zero_le _) hord⟩)

/-! ## 3. Multi-step `World.Tells` execution and final `EndsAs` characterization -/

private theorem answers_cons (e : Evidence) (ms : List Move) :
    Answers (.answer e :: ms) = e :: Answers ms := rfl

/-- One-step `World.Tells` with an `.answer` move corresponds to `Resumes` when `p` is resumable
    and the evidence is well-represented. -/
theorem tells_answer_resumes {w : World} {p : Pending} {e : Evidence} {r : Reply}
    (safe : Resumable p) (rep : EvidenceRepresentation e) (hsays : w.Says p e)
    (step : Pending.resume p e = .ok r) :
    Resumes p e r ∧ w.Says p e :=
  ⟨((resume safe e rep).iff r).mp step, hsays⟩

/-- Exact characterization of `EndsAs` for every possible finished `Reply`. -/
theorem ends_as_err_single {ref : server.Refusal} {dom : Str} {alerts : alloc.vec.Vec policy.Alert}
    {item : Option Std.Usize} {e : End} :
    EndsAs (.Err ⟨.Single ref, dom, alerts⟩) item e ↔ e = .refused ⟨.Single ref, dom, Vec.new _⟩ := by
  cases item <;> simp [EndsAs, bare]

theorem ends_as_err_all_failed {msg : Str} {fs : alloc.vec.Vec server.ItemFailure} {dom : Str}
    {alerts : alloc.vec.Vec policy.Alert} {i : Std.Usize} {e : End} :
    EndsAs (.Err ⟨.AllFailed msg fs, dom, alerts⟩) (some i) e ↔
      ∃ f ∈ fs.val, f.index = i ∧ e = .refused ⟨.Single f.refusal, f.domain, Vec.new _⟩ := by
  simp [EndsAs]

theorem ends_as_ready_whole {ready : Ready} {e : End} :
    EndsAs (.Ok (.Ready ready)) none e ↔ e = .released ready.effects.val := by
  simp [EndsAs]

theorem ends_as_ready_item {ready : Ready} {i : Std.Usize} {e : End} :
    EndsAs (.Ok (.Ready ready)) (some i) e ↔
      (∃ s, (i, s) ∈ ready.failed.val ∧ e = .refused (bare s)) ∨
      (∀ s, (i, s) ∉ ready.failed.val) ∧ ∃ x, Ready.effect_of ready i = .ok (some x) ∧ e = .released [x] := by
  simp [EndsAs]

/-- If two final `Reply` values are both `.Err` with the same bare status (same failure and domain,
    possibly different operator alerts), they satisfy the exact same `EndsAs` for every `item`. -/
theorem ends_as_of_same_err {s1 s2 : server.Status} (hf : s1.failure = s2.failure) (hd : s1.domain = s2.domain)
    (item : Option Std.Usize) (e : End) :
    EndsAs (.Err s1) item e ↔ EndsAs (.Err s2) item e := by
  rcases s1 with ⟨f1, d1, a1⟩
  rcases s2 with ⟨f2, d2, a2⟩
  dsimp only at hf hd; subst hf; subst hd
  cases f1 <;> cases item <;> simp [EndsAs, bare]

/-- If a partial batch failed with `AllFailed` whose entry for item `i` has single failure `ref`
    and domain `dom`, then `EndsAs` at `some i` matches a whole-call refusal with `⟨.Single ref, dom, _⟩`. -/
theorem ends_as_all_failed_matches_single {msg : Str} {fs : alloc.vec.Vec server.ItemFailure}
    {dom1 dom2 : Str} {al1 al2 : alloc.vec.Vec policy.Alert} {i : Std.Usize} {ref : server.Refusal}
    (only : ∀ f ∈ fs.val, f.index = i → f.refusal = ref ∧ f.domain = dom2)
    (e : End) (h : EndsAs (.Err ⟨.AllFailed msg fs, dom1, al1⟩) (some i) e) :
    EndsAs (.Err ⟨.Single ref, dom2, al2⟩) (some i) e := by
  obtain ⟨f, mf, rfl, rfl⟩ := h
  obtain ⟨href, hdom⟩ := only f mf rfl
  simp [EndsAs, bare, href, hdom]

/-- If a `Ready` partial batch recorded failure `(i, s)` with bare status matching a single refusal `s0`,
    then `EndsAs` at `some i` matches `.Err s0`. -/
theorem ends_as_ready_failed_matches_err {ready : Ready} {i : Std.Usize} {s s0 : server.Status}
    (mem : (i, s) ∈ ready.failed.val)
    (uniq : ∀ s', (i, s') ∈ ready.failed.val → bare s' = bare s0)
    (single : ∀ msg fs, s0.failure ≠ .AllFailed msg fs)
    (e : End) (h : EndsAs (.Ok (.Ready ready)) (some i) e) :
    EndsAs (.Err s0) (some i) e := by
  rcases h with ⟨s', ms', rfl⟩ | ⟨no, _⟩
  · have hb := uniq s' ms'
    rcases s0 with ⟨f0, d0, a0⟩
    cases f0 with
    | AllFailed msg fs => exact (single msg fs rfl).elim
    | Single ref =>
      rw [ends_as_err_single]
      simpa [bare] using hb
  · exact (no s mem).elim

/-- A `World.Tells` run from a `Pending` state whose moves are all `.answer` moves is a
    `Consume Resumes` trace where every answer obeys `w.Says`. -/
theorem tells_answers_consume {w : World} {pin : server.Pin} {first last : Reply} {ms : List Move}
    (tells : w.Tells pin first ms last)
    (no_names : ∀ rev links, Move.names rev links ∉ ms)
    (live : ∀ p, first = .Ok (.Pending p) → Resumable p)
    (rep : ∀ e ∈ Answers ms, EvidenceRepresentation e) :
    Consume Resumes (Answers ms) first last [] ∧
      ∀ p, last ≠ .Ok (.Pending p) := by
  induction tells with
  | @over r0 hstop =>
    cases r0 with
    | Err _ => exact ⟨⟨rfl, rfl⟩, hstop⟩
    | Ok s0 =>
      cases s0 with
      | Ready _ => exact ⟨⟨rfl, rfl⟩, hstop⟩
      | Pending p => exact (hstop p rfl).elim
  | @answer p e r ms' last' hsays hres htail ih =>
    have hrep_e : EvidenceRepresentation e := rep e (by simp [Answers])
    have hsafe : Resumable p := live p rfl
    have ⟨hresume, _⟩ := tells_answer_resumes hsafe hrep_e hsays hres
    cases r with
    | Err s =>
      cases htail with
      | over hstop => exact ⟨.refused hresume, hstop⟩
    | Ok step =>
      cases step with
      | Ready ready =>
        cases htail with
        | over hstop => exact ⟨.released hresume, hstop⟩
      | Pending next =>
        have hlive_r : ∀ q, (.Ok (.Pending next) : Reply) = .Ok (.Pending q) → Resumable q := fun q hq => by
          cases hq; exact (Resumes.pending hsafe hresume).1
        have hno_names' : ∀ rev links, Move.names rev links ∉ ms' := fun rev links hm =>
          no_names rev links (List.mem_cons_of_mem _ hm)
        have hrep' : ∀ e' ∈ Answers ms', EvidenceRepresentation e' := fun e' hm =>
          rep e' (by rw [answers_cons]; exact List.mem_cons_of_mem _ hm)
        obtain ⟨hcons, hdone⟩ := ih hno_names' hlive_r hrep'
        exact ⟨.advanced hresume hcons, hdone⟩
  | names _ _ _ _ =>
    exact (no_names _ _ List.mem_cons_self).elim

/-- Every `World.Tells` run ends at a non-`Pending` reply (`Over last`). -/
theorem World.Tells.over_last {w : World} {pin : server.Pin} {first last : Reply} {ms : List Move}
    (h : w.Tells pin first ms last) : Released.Over last := by
  induction h with
  | @over r0 hstop =>
    cases r0 with
    | Err _ => trivial
    | Ok step =>
      cases step with
      | Ready _ => trivial
      | Pending p => exact (hstop p rfl).elim
  | answer _ _ _ ih => exact ih
  | names _ _ _ _ ih => exact ih

/-- A `World.Tells` run either has no `.names` moves at all (single-phase / post-resolution),
    or splits cleanly at its first `.names` move into a phase-1 answer prefix, one `resolve_batch`
    call, and a phase-2 `World.Tells` suffix. -/
theorem World.Tells.split_first_names {w : World} {pin : server.Pin} {first last : Reply} {ms : List Move}
    (h : w.Tells pin first ms last) :
    (∀ rev links, Move.names rev links ∉ ms) ∨
    ∃ (ms1 ms2 : List Move) (p : Pending) (rev : Str) (links : Mappings) (r : Reply),
      ms = ms1 ++ [.names rev links] ++ ms2 ∧
      (∀ rev' links', Move.names rev' links' ∉ ms1) ∧
      (∀ e ∈ ms1, ∃ ev, e = .answer ev) ∧
      server.point.Pin.resolve_batch pin p rev links = .ok r ∧
      w.Tells pin r ms2 last ∧
      (∀ (_ : ∀ q, first = .Ok (.Pending q) → Resumable q)
         (_ : ∀ e ∈ Answers ms1, EvidenceRepresentation e),
        Consume Resumes (Answers ms1) first (.Ok (.Pending p)) []) := by
  induction h with
  | over _ => exact .inl (fun _ _ hm => by cases hm)
  | @answer p e r ms' last' hsays hres htail ih =>
    rcases ih with hno | ⟨ms1, ms2, p', rev, links, r', hsplit, hno1, hans1, hrb, htail2, hcons⟩
    · exact .inl (fun rev links hm => by
        rcases List.mem_cons.mp hm with hbad | hm'
        · cases hbad
        · exact hno rev links hm')
    · refine .inr ⟨.answer e :: ms1, ms2, p', rev, links, r', by rw [hsplit]; rfl, ?_, ?_, hrb, htail2, ?_⟩
      · intro rev' links' hm
        rcases List.mem_cons.mp hm with hbad | hm'
        · cases hbad
        · exact hno1 rev' links' hm'
      · intro x mx
        rcases List.mem_cons.mp mx with rfl | mx'
        · exact ⟨e, rfl⟩
        · exact hans1 x mx'
      · intro live rep
        have hsafe : Resumable p := live p rfl
        have hrep_e : EvidenceRepresentation e := rep e (by simp [Answers])
        have ⟨hresume, _⟩ := tells_answer_resumes hsafe hrep_e hsays hres
        cases r with
        | Err s =>
          cases htail with
          | over _ => simp at hsplit
        | Ok step =>
          cases step with
          | Ready _ =>
            cases htail with
            | over _ => simp at hsplit
          | Pending next =>
            have hlive_r : ∀ q, (.Ok (.Pending next) : Reply) = .Ok (.Pending q) → Resumable q := fun q hq => by
              cases hq; exact (Resumes.pending hsafe hresume).1
            have hrep' : ∀ e' ∈ Answers ms1, EvidenceRepresentation e' := fun e' hm =>
              rep e' (by rw [answers_cons]; exact List.mem_cons_of_mem _ hm)
            exact .advanced hresume (hcons hlive_r hrep')
  | @names p rev links r ms' last' _ _ hrb htail _ =>
    refine .inr ⟨[], ms', p, rev, links, r, rfl, ?_, ?_, hrb, htail, ?_⟩
    · intro _ _ hm; cases hm
    · intro _ hm; cases hm
    · intro _ _; exact .waiting

/-! ## 4. `World.Says` deterministic step lemmas and verdict monotonicity -/

theorem verdict_with_refused (v : Verdict) (g : Std.U8) (o : Std.Usize) (d : server.Status) :
    (v.with g o d).refused = v.refused := by unfold Verdict.with; split <;> rfl

theorem verdict_with_absent (v : Verdict) (g : Std.U8) (o : Std.Usize) (d : server.Status) :
    (v.with g o d).absent = v.absent := by unfold Verdict.with; split <;> rfl

theorem verdict_with_concealed (v : Verdict) (g : Std.U8) (o : Std.Usize) (d : server.Status) :
    (v.with g o d).concealed = v.concealed := by unfold Verdict.with; split <;> rfl

theorem verdict_with_reason_ne_none (v : Verdict) (g : Std.U8) (o : Std.Usize) (d : server.Status) :
    (v.with g o d).reason ≠ none := by
  unfold Verdict.with Verdict.reason
  split
  · simp
  · rename_i hy
    cases hf : v.first with
    | none => exact (hy (by simp [Yields, hf])).elim
    | some c => simp

theorem verdict_missed_refused {v : Verdict} (h : v.refused = true) : v.missed.refused = true := by
  simp [Verdict.missed, h]

theorem verdict_veiled_refused {v : Verdict} (h : v.refused = true) : v.veiled.refused = true := by
  simp [Verdict.veiled, h]

theorem verdict_missed_concealed {v : Verdict} (h : v.concealed = true) :
    v.missed.concealed = true ∧ v.missed.refused = true := by
  simp [Verdict.missed, h]

theorem verdict_veiled_absent {v : Verdict} (h : v.absent = true) :
    v.veiled.absent = true ∧ v.veiled.refused = true := by
  simp [Verdict.veiled, h]

/-- Under `w.Lists`, every returned row satisfies `ParentCandidate` for `range`. -/
theorem lists_all_candidates {w : World} {p : Pending} {range : domain.Pattern}
    {rows : List server.Observation} (h : w.Lists p.revision (Hierarchy.Binds range) rows) :
    AllCandidates p range rows := fun row mr =>
  let ⟨hb, _, hrev, _⟩ := h.true_ row mr
  ⟨hrev, hb⟩

/-- Under `w.Says`, a `Read` task receives `.Row row` matching the world and succeeds with `ObservesRow`. -/
theorem says_read {w : World} {p : Pending} {t : Task} {d} {e : Evidence} {out : ApplyResult}
    (at_ : p.tasks.val[p.cursor.val]? = some t) (work : t.work = .Read d)
    (hsays : w.Says p e) (app : AppliesEvidence p e out) :
    ∃ row q, e = .Row row ∧ row.name.path = d.target.path ∧ row.revision = p.revision ∧
      row.row = w.rows d.target ∧ ObservesRow t row p q ∧ out = (.Ok (), q) := by
  obtain ⟨t1, at1, body⟩ := hsays
  obtain ⟨t2, at2, app1⟩ := app
  cases Option.some.inj (at1.symm.trans at_)
  cases Option.some.inj (at2.symm.trans at_)
  cases e with
  | Row row =>
    simp only [work] at body app1
    obtain ⟨_, hpath, hrev, hrow⟩ := body
    simp only [AppliesFor, work, Gives.Pick] at app1
    rcases app1 with ⟨_, q, hobs, rfl⟩ | ⟨hbad, _⟩
    · exact ⟨row, q, rfl, hpath, hrev, hrow, hobs, rfl⟩
    · exact (hbad ⟨hpath, hrev⟩).elim
  | _ => simp [work] at body

/-- Under `w.Says`, a `Resolve` task receives `.Matches p.revision rows` obeying `w.Lists` and applies `ResolvesMatches`. -/
theorem says_resolve {w : World} {p : Pending} {t : Task} {key : Str} {range : domain.Pattern}
    {e : Evidence} {out : ApplyResult}
    (at_ : p.tasks.val[p.cursor.val]? = some t) (work : t.work = .Resolve key range)
    (hsays : w.Says p e) (app : AppliesEvidence p e out) :
    ∃ rows, e = .Matches p.revision rows ∧ w.Lists p.revision (Hierarchy.Binds range) rows.val ∧
      AllCandidates p range rows.val ∧ ResolvesMatches t p key range rows.val out := by
  obtain ⟨t1, at1, body⟩ := hsays
  obtain ⟨t2, at2, app1⟩ := app
  cases Option.some.inj (at1.symm.trans at_)
  cases Option.some.inj (at2.symm.trans at_)
  cases e with
  | Matches rev rows =>
    simp only [work] at body app1
    obtain ⟨rfl, hlist⟩ := body
    simp only [AppliesFor, work, Gives.Pick] at app1
    rcases app1 with ⟨_, hres⟩ | ⟨hbad, _⟩
    · exact ⟨rows, rfl, hlist, lists_all_candidates hlist, hres⟩
    · exact (hbad trivial).elim
  | _ => simp [work] at body

/-- Under `w.Says`, a `HandlerPolicy` or `DeploymentPolicy` task applies `PolicyReport` with the world's outcome. -/
theorem says_policy {w : World} {p : Pending} {t : Task} {id : Str} {e : Evidence} {out : ApplyResult}
    (at_ : p.tasks.val[p.cursor.val]? = some t)
    (work : t.work = .HandlerPolicy id ∨ t.work = .DeploymentPolicy id)
    (hsays : w.Says p e) (app : AppliesEvidence p e out) :
    e = .Policy id p.revision (w.outcome id) ∧
      match w.outcome id with
      | .Allowed => out = (.Ok (), p)
      | .Denied permission resource => ∃ s, NamedPolicy.Refusal p.domain permission resource s ∧ out = (.Err s, p) := by
  obtain ⟨t1, at1, body⟩ := hsays
  obtain ⟨t2, at2, app1⟩ := app
  cases Option.some.inj (at1.symm.trans at_)
  cases Option.some.inj (at2.symm.trans at_)
  rcases work with hw | hw <;> cases e with
  | Policy n rev outcome =>
    simp only [hw] at body app1
    obtain ⟨rfl, rfl, rfl⟩ := body
    simp only [AppliesFor, hw, PolicyReport, Gives.Pick] at app1
    rcases app1 with ⟨_, hok⟩ | ⟨hbad, _⟩
    · exact ⟨rfl, hok⟩
    · exact (hbad ⟨trivial, trivial⟩).elim
  | _ => simp [hw] at body

/-- Under `w.Says`, a `Destination` task receives `.Destination row` with `DestinationFits` and `row.row = w.rows row.name`. -/
theorem says_destination {w : World} {p : Pending} {t : Task} {parent : name.Name} {id : Str}
    {ranges : alloc.vec.Vec domain.Pattern} {item : Option Std.Usize} {e : Evidence} {out : ApplyResult}
    (at_ : p.tasks.val[p.cursor.val]? = some t) (work : t.work = .Destination parent id ranges item)
    (hsays : w.Says p e) (app : AppliesEvidence p e out) :
    ∃ row, e = .Destination row ∧ DestinationFits p parent id ranges row ∧ row.row = w.rows row.name ∧
      DestinationUpdate t p parent id ranges item row out := by
  obtain ⟨t1, at1, body⟩ := hsays
  obtain ⟨t2, at2, app1⟩ := app
  cases Option.some.inj (at1.symm.trans at_)
  cases Option.some.inj (at2.symm.trans at_)
  cases e with
  | Destination row =>
    simp only [work] at body app1
    obtain ⟨_, hfits, hrow⟩ := body
    simp only [AppliesFor, work] at app1
    exact ⟨row, rfl, hfits, hrow, app1⟩
  | _ => simp [work] at body

/-- Under `w.Says`, a `PartialBatch` task receives `.Batch p.revision failures` and applies `BatchUpdateResult`. -/
theorem says_batch {w : World} {p : Pending} {t : Task} {e : Evidence} {out : ApplyResult}
    (at_ : p.tasks.val[p.cursor.val]? = some t) (work : t.work = .PartialBatch)
    (hsays : w.Says p e) (app : AppliesEvidence p e out) :
    ∃ failures, e = .Batch p.revision failures ∧ BatchUpdateResult p failures out := by
  obtain ⟨t1, at1, body⟩ := hsays
  obtain ⟨t2, at2, app1⟩ := app
  cases Option.some.inj (at1.symm.trans at_)
  cases Option.some.inj (at2.symm.trans at_)
  cases e with
  | Batch rev failures =>
    simp only [work] at body app1
    obtain ⟨rfl, _⟩ := body
    simp only [AppliesFor, work, Gives.Pick] at app1
    rcases app1 with ⟨_, hres⟩ | ⟨hbad, _⟩
    · exact ⟨failures, rfl, hres⟩
    · exact (hbad trivial).elim
  | _ => simp [work] at body

/-- Under `w.Says`, a `FilterParents` task receives `.Parents p.revision rows` obeying `w.Lists` and applies `FilterUpdate`. -/
theorem says_filter_parents {w : World} {p : Pending} {t : Task} {key : Str} {range : domain.Pattern}
    {e : Evidence} {out : ApplyResult}
    (at_ : p.tasks.val[p.cursor.val]? = some t) (work : t.work = .FilterParents key range)
    (hsays : w.Says p e) (app : AppliesEvidence p e out) :
    ∃ rows, e = .Parents p.revision rows ∧ w.Lists p.revision (Hierarchy.Binds range) rows.val ∧
      FilterUpdate p (ParentCandidate p range) (Passes p key) rows.val (fun names => {p with parents := some names}) out := by
  obtain ⟨t1, at1, body⟩ := hsays
  obtain ⟨t2, at2, app1⟩ := app
  cases Option.some.inj (at1.symm.trans at_)
  cases Option.some.inj (at2.symm.trans at_)
  cases e with
  | Parents rev rows =>
    simp only [work] at body app1
    obtain ⟨rfl, hlist⟩ := body
    simp only [AppliesFor, work, Gives.Pick] at app1
    rcases app1 with ⟨_, hres⟩ | ⟨hbad, _⟩
    · exact ⟨rows, rfl, hlist, hres⟩
    · exact (hbad trivial).elim
  | _ => simp [work] at body

/-- Under `w.Says`, a `FilterItems` task receives `.Items p.revision rows` obeying `w.Lists` and applies `FilterUpdate`. -/
theorem says_filter_items {w : World} {p : Pending} {t : Task} {key : Str} {ranges : alloc.vec.Vec domain.Pattern}
    {e : Evidence} {out : ApplyResult}
    (at_ : p.tasks.val[p.cursor.val]? = some t) (work : t.work = .FilterItems key ranges)
    (hsays : w.Says p e) (app : AppliesEvidence p e out) :
    ∃ rows, e = .Items p.revision rows ∧
      w.Lists p.revision (fun n => ∃ q ∈ ranges.val, Hierarchy.Binds q n) rows.val ∧
      FilterUpdate p (ItemCandidate p ranges) (VisibleItem p key) rows.val (fun names => {p with selected := names}) out := by
  obtain ⟨t1, at1, body⟩ := hsays
  obtain ⟨t2, at2, app1⟩ := app
  cases Option.some.inj (at1.symm.trans at_)
  cases Option.some.inj (at2.symm.trans at_)
  cases e with
  | Items rev rows =>
    simp only [work] at body app1
    obtain ⟨rfl, hlist⟩ := body
    simp only [AppliesFor, work, Gives.Pick] at app1
    rcases app1 with ⟨_, hres⟩ | ⟨hbad, _⟩
    · exact ⟨rows, rfl, hlist, hres⟩
    · exact (hbad trivial).elim
  | _ => simp [work] at body

#print axioms MatchesVerdict.eq_said
#print axioms skippable_refused_no_better
#print axioms skippable_open_settled
#print axioms not_betters_keeps_own
#print axioms not_betters_keeps_shared
#print axioms tells_answers_consume
#print axioms World.Tells.split_first_names
#print axioms says_read
#print axioms says_resolve
#print axioms says_policy
#print axioms says_destination
#print axioms says_batch
#print axioms says_filter_parents
#print axioms says_filter_items
end AuthzProof.RunTally
