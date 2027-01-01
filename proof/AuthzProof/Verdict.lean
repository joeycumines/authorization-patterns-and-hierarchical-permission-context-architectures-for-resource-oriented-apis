module
public import AuthzProof.HandlerScan

/-! §4.3. Which denial explains a refusal. Every cause has a position: its group, then its place among the
    declared requirements. The cause in the first position speaks for them all, whatever order the lookups
    that found them ran in. A cause alone refuses nothing. Nor does a missing row alone, or a name that the caller
    may not see through. Found together, in either order, they refuse. -/
@[expose] public section
open Aeneas.Bounded authz server.verdict
namespace AuthzProof.Enforcement
open Grants

def Before (group : Std.U8) (order : Std.Usize) (c : Cause) : Prop :=
  group.val < c.group.val ∨ (group = c.group ∧ order.val < c.order.val)

instance (group order c) : Decidable (Before group order c) := inferInstanceAs (Decidable (_ ∨ _))

/-- A denial at this position would be the one to report. -/
def Yields (v : Verdict) (group : Std.U8) (order : Std.Usize) : Prop :=
  match v.first with
  | none => True
  | some c => Before group order c

instance (v group order) : Decidable (Yields v group order) := by
  unfold Yields; cases v.first <;> exact inferInstance

def _root_.authz.server.verdict.Verdict.with (v : Verdict) (group : Std.U8) (order : Std.Usize)
    (denial : server.Status) : Verdict :=
  if Yields v group order then {v with first := some ⟨group, order, denial⟩} else v

/-- The caller may not learn that the addressed row is absent. -/
def Undisclosed (v : Verdict) : Prop := ∃ c, v.first = some c ∧ c.group = UNDISCLOSED

/-- What a refusal would say now. -/
def _root_.authz.server.verdict.Verdict.reason (v : Verdict) : Option server.Status := v.first.map (·.denial)

/-- What it does say. -/
def _root_.authz.server.verdict.Verdict.said (v : Verdict) : Option server.Status :=
  if v.refused then v.reason else none

/-- Nothing is known yet. An item may say that its row can be gone already. -/
abbrev Unheard (spares : Bool) : Verdict := ⟨spares, false, false, false, none⟩
abbrev NoVerdict : Verdict := Unheard false

/-- A row that the request names is absent. To report that would show that a concealed name led somewhere. -/
def _root_.authz.server.verdict.Verdict.missed (v : Verdict) : Verdict :=
  {v with absent := true, refused := v.refused || v.concealed}

/-- A name led to something that the caller may not see, and the request would be refused if it led nowhere. -/
def _root_.authz.server.verdict.Verdict.veiled (v : Verdict) : Verdict :=
  {v with concealed := true, refused := v.refused || v.absent}

theorem verdict_open (spares : Bool) : Verdict.open spares = .ok (Unheard spares) := rfl
theorem verdict_spares (v : Verdict) : Verdict.impl.spares v = .ok v.spares := rfl
theorem verdict_is_absent (v : Verdict) : Verdict.is_absent v = .ok v.absent := rfl
theorem verdict_is_concealed (v : Verdict) : Verdict.is_concealed v = .ok v.concealed := rfl
theorem verdict_is_refused (v : Verdict) : Verdict.is_refused v = .ok v.refused := rfl
theorem verdict_refuse (v : Verdict) : Verdict.refuse v = .ok {v with refused := true} := rfl

theorem verdict_mark_absent (v : Verdict) : Verdict.mark_absent v = .ok v.missed := by
  unfold Verdict.mark_absent Verdict.missed; cases v.refused <;> rfl
theorem verdict_conceal (v : Verdict) : Verdict.conceal v = .ok v.veiled := by
  unfold Verdict.conceal Verdict.veiled; cases v.refused <;> rfl

theorem yields_to (v : Verdict) (group : Std.U8) (order : Std.Usize) :
    Tests (Verdict.yields_to v group order) (Yields v group order) := by
  unfold Verdict.yields_to Yields
  cases v.first with
  | none => exact ⟨true, rfl, by simp⟩
  | some c =>
    have less : group < c.group ↔ group.val < c.group.val := Iff.rfl
    have early : order < c.order ↔ order.val < c.order.val := Iff.rfl
    by_cases lt : group.val < c.group.val
    · exact ⟨true, by simp [less, lt], by simp [Before, lt]⟩
    by_cases same : group = c.group
    · refine ⟨decide (order < c.order), ?_, by simp [Before, same, early]⟩
      dsimp only
      rw [ite_eq_right (fun h => lt (less.mp h)), ite_eq_left same]
    · exact ⟨false, by simp [less, lt, same], by simp [Before, lt, same]⟩

theorem is_undisclosed (v : Verdict) : Tests (Verdict.is_undisclosed v) (Undisclosed v) := by
  unfold Verdict.is_undisclosed Undisclosed
  cases v.first with
  | none => exact ⟨false, rfl, by simp⟩
  | some c => exact ⟨decide (c.group = UNDISCLOSED), rfl, by simp⟩

theorem verdict_add (v : Verdict) (group : Std.U8) (order : Std.Usize) (denial : server.Status) :
    Verdict.add v group order denial = .ok (v.with group order denial) := by
  obtain ⟨b, run, iff⟩ := yields_to v group order
  unfold Verdict.add Verdict.with
  cases b <;> simp [run, ← iff, Handler.statusClone]

theorem verdict_cause (v : Verdict) : Verdict.cause v = .ok v.reason := by
  unfold Verdict.cause Verdict.reason
  cases v.first <;> rfl

theorem verdict_refusal (v : Verdict) : Verdict.refusal v = .ok v.said := by
  unfold Verdict.refusal Verdict.said
  cases v.refused <;> simp [verdict_cause]

/-! ## The order of discovery does not matter -/

/-- **A missing row and a concealed name refuse together**, whichever is found first. -/
theorem Verdict.meet (v : Verdict) : v.missed.veiled = v.veiled.missed ∧ v.missed.veiled.refused = true := by
  obtain ⟨s, r, a, c, f⟩ := v
  cases r <;> cases a <;> cases c <;> exact ⟨rfl, rfl⟩

def _root_.authz.server.verdict.Verdict.all (v : Verdict) (cs : List Cause) : Verdict :=
  cs.foldl (fun v c => v.with c.group c.order c.denial) v

/-- The first position among some causes, and one that holds it. -/
structure Foremost (cs : List Cause) (c : Cause) : Prop where
  found : c ∈ cs
  least : ∀ d ∈ cs, ¬ Before d.group d.order c

theorem Before.irrefl (c : Cause) : ¬ Before c.group c.order c := by simp [Before]

theorem Before.trans {a b c : Cause} (h : Before a.group a.order b) (k : Before b.group b.order c) :
    Before a.group a.order c := by
  unfold Before at *
  rcases h with h | ⟨h, h'⟩ <;> rcases k with k | ⟨k, k'⟩
  · exact .inl (Nat.lt_trans h k)
  · exact .inl (k ▸ h)
  · exact .inl (h ▸ k)
  · exact .inr ⟨h.trans k, Nat.lt_trans h' k'⟩

/-- Two causes neither of which is before the other hold one position. -/
theorem Before.level {a b : Cause} (h : ¬ Before a.group a.order b) (k : ¬ Before b.group b.order a) :
    a.group = b.group ∧ a.order = b.order := by
  unfold Before at *
  have group : a.group = b.group := UScalar.val_inj (by omega)
  simp only [group, true_and, Nat.lt_irrefl, false_or] at h k
  exact ⟨group, UScalar.val_inj (by omega)⟩

/-- **The report is the first cause.** It is one of those found, and none of them comes before it. -/
theorem Verdict.leads (cs : List Cause) {v : Verdict} (fresh : v.first = none) :
    match (v.all cs).first with
    | none => cs = []
    | some c => Foremost cs c := by
  suffices aux : ∀ (cs seen : List Cause) (v : Verdict),
      (match v.first with | none => seen = [] | some c => Foremost seen c) →
      match (v.all cs).first with | none => seen ++ cs = [] | some c => Foremost (seen ++ cs) c by
    simpa using aux cs [] v (by rw [fresh])
  clear fresh v
  intro cs
  induction cs with
  | nil => intro seen v h; simpa [Verdict.all] using h
  | cons c cs ih =>
    intro seen v h
    have step : match (v.with c.group c.order c.denial).first with
        | none => seen ++ [c] = [] | some d => Foremost (seen ++ [c]) d := by
      unfold Verdict.with
      cases now : v.first with
      | none =>
        rw [now] at h
        simp only at h
        subst h
        simp only [Yields, now, ite_true]
        exact ⟨by simp, by simpa using Before.irrefl c⟩
      | some d =>
        rw [now] at h
        by_cases first : Before c.group c.order d
        · simp only [Yields, now, first, ite_true]
          refine ⟨by simp, fun e mem => ?_⟩
          rcases List.mem_append.mp mem with old | last
          · exact fun k => h.least e old (Before.trans (b := ⟨c.group, c.order, c.denial⟩) k first)
          · cases List.mem_singleton.mp last; exact Before.irrefl c
        · simp only [Yields, now, first, ite_false]
          refine ⟨by simp [h.found], fun e mem => ?_⟩
          rcases List.mem_append.mp mem with old | last
          · exact h.least e old
          · cases List.mem_singleton.mp last; exact first
    simpa [Verdict.all] using ih (seen ++ [c]) _ step

/-- **One answer.** The same causes found in any order, any number of times, give the same report. -/
theorem Verdict.reordered {cs ds : List Cause} {v : Verdict} (fresh : v.first = none) (same : ∀ c, c ∈ cs ↔ c ∈ ds)
    (one : ∀ c ∈ cs, ∀ d ∈ cs, c.group = d.group → c.order = d.order → c.denial = d.denial) :
    (v.all cs).reason = (v.all ds).reason := by
  have a := Verdict.leads cs fresh
  have b := Verdict.leads ds fresh
  unfold Verdict.reason
  cases x : (v.all cs).first <;> cases y : (v.all ds).first <;>
    rw [x] at a <;> rw [y] at b <;> dsimp only at a b
  · subst a; exact absurd ((same _).mpr b.found) (by simp)
  · subst b; exact absurd ((same _).mp a.found) (by simp)
  · rename_i c d
    obtain ⟨group, order⟩ := Before.level (b.least c ((same c).mp a.found)) (a.least d ((same d).mpr b.found))
    simp [one c a.found d ((same d).mpr b.found) group order]

#print axioms Verdict.meet
#print axioms Verdict.reordered
end AuthzProof.Enforcement
