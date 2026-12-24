module
public import AuthzProof.Laws

/-!
Induction rules for generated forward scans. The step hypotheses concern
the emitted loop body, including the exact successor iterator. No evaluator
is defined here. In particular the last `next` is part of the bound.
-/
@[expose] public section
open Aeneas.Bounded
open core.slice.iter
namespace AuthzProof.Scan

def First (P : α → Prop) (xs : List α) (value : α) : Prop :=
  P value ∧ ∃ before after, xs = before ++ value :: after ∧ ∀ x ∈ before, ¬ P x

theorem First.mem {P : α → Prop} {xs : List α} {x} (h : First P xs x) : x ∈ xs := by
  obtain ⟨_, _, _, rfl, _⟩ := h
  simp

theorem First.cons {P : α → Prop} {xs : List α} {x y} :
    First P (x :: xs) y ↔ (y = x ∧ P x) ∨ (¬ P x ∧ First P xs y) := by
  constructor
  · rintro ⟨py, before, after, eq, earlier⟩
    cases before with
    | nil => cases eq; exact .inl ⟨rfl, py⟩
    | cons z zs =>
      simp only [List.cons_append, List.cons.injEq] at eq
      obtain ⟨rfl, tail⟩ := eq
      exact .inr ⟨earlier _ List.mem_cons_self, py, zs, after, tail,
        fun a h => earlier a (List.mem_cons_of_mem _ h)⟩
  · rintro (⟨rfl, py⟩ | ⟨no, py, before, after, eq, earlier⟩)
    · exact ⟨py, [], xs, rfl, by simp⟩
    · exact ⟨py, x :: before, after, by simp [eq], by simpa [no] using earlier⟩

theorem First.unique {P : α → Prop} {xs : List α} {x y}
    (hx : First P xs x) (hy : First P xs y) : x = y := by
  induction xs with
  | nil => cases hx.mem
  | cons z zs ih =>
    rw [First.cons] at hx hy
    grind

def Lookup (P : α → Prop) (xs : List α) : Option α → Prop
  | some value => First P xs value
  | none => ∀ x ∈ xs, ¬ P x

theorem Lookup.unique {P : α → Prop} {xs : List α} {x y}
    (hx : Lookup P xs x) (hy : Lookup P xs y) : x = y := by
  cases x <;> cases y <;> simp only [Lookup] at hx hy
  · rfl
  · exact (hx _ hy.mem hy.1).elim
  · exact (hy _ hx.mem hx.1).elim
  · exact congrArg some (hx.unique hy)

theorem lookup (body : Iter α → Result (ControlFlow (Iter α) (Option α)))
    (P : α → Prop) (empty : body ⟨[]⟩ = .ok (.done none))
    (hit : ∀ x xs, P x → body ⟨x :: xs⟩ = .ok (.done (some x)))
    (skip : ∀ x xs, ¬ P x → body ⟨x :: xs⟩ = .ok (.cont ⟨xs⟩)) (xs : List α) :
    ∃ value, loop body ⟨xs⟩ = .ok value ∧ Lookup P xs value := by
  suffices ∃ n value, n ≤ xs.length + 1 ∧ Runs body ⟨xs⟩ n (.ok value) ∧ Lookup P xs value by
    obtain ⟨_, value, bound, run, spec⟩ := this
    exact ⟨value, run.iterate_eq bound, spec⟩
  induction xs with
  | nil => exact ⟨1, none, Nat.le_refl _, .done empty, by simp [Lookup]⟩
  | cons x xs ih =>
    by_cases h : P x
    · exact ⟨1, some x, by omega, .done (hit x xs h), First.cons.mpr (.inl ⟨rfl, h⟩)⟩
    obtain ⟨n, value, bound, run, result⟩ := ih
    refine ⟨n + 1, value, Nat.succ_le_succ bound, .cont (skip x xs h) run, ?_⟩
    cases value <;> simpa [Lookup, First.cons, h] using result

theorem any (body : Iter α → Result (ControlFlow (Iter α) Bool))
    (P : α → Prop) (empty : body ⟨[]⟩ = .ok (.done false))
    (step : ∀ x xs, (P x ∧ body ⟨x :: xs⟩ = .ok (.done true)) ∨
      (¬ P x ∧ body ⟨x :: xs⟩ = .ok (.cont ⟨xs⟩))) (xs : List α) :
    ∃ b, loop body ⟨xs⟩ = .ok b ∧ (b = true ↔ ∃ x ∈ xs, P x) := by
  induction xs with
  | nil => exact ⟨false, (Runs.done empty).iterate_eq (Nat.le_refl 1), by simp⟩
  | cons x xs ih =>
    rcases step x xs with ⟨yes, stop⟩ | ⟨no, more⟩
    · exact ⟨true, (Runs.done stop).iterate_eq (Nat.succ_le_succ (Nat.zero_le _)),
        by simp [yes]⟩
    obtain ⟨b, eq, spec⟩ := ih
    refine ⟨b, ?_, by simp [spec, no]⟩
    change iterate body (xs.length + 1 + 1) _ = _
    rw [iterate, more]
    exact eq

theorem all (body : Iter α → Result (ControlFlow (Iter α) Bool))
    (P : α → Prop) (empty : body ⟨[]⟩ = .ok (.done true))
    (step : ∀ x xs, (¬ P x ∧ body ⟨x :: xs⟩ = .ok (.done false)) ∨
      (P x ∧ body ⟨x :: xs⟩ = .ok (.cont ⟨xs⟩))) (xs : List α) :
    ∃ b, loop body ⟨xs⟩ = .ok b ∧ (b = true ↔ ∀ x ∈ xs, P x) := by
  induction xs with
  | nil => exact ⟨true, (Runs.done empty).iterate_eq (Nat.le_refl 1), by simp⟩
  | cons x xs ih =>
    rcases step x xs with ⟨no, stop⟩ | ⟨yes, more⟩
    · exact ⟨false, (Runs.done stop).iterate_eq (Nat.succ_le_succ (Nat.zero_le _)),
        by simp [no]⟩
    obtain ⟨b, eq, spec⟩ := ih
    refine ⟨b, ?_, by simp [spec, yes]⟩
    change iterate body (xs.length + 1 + 1) _ = _
    rw [iterate, more]
    exact eq

theorem Lookup.found {α : Type} {P : α → Prop} {xs : List α} {o} (h : Lookup P xs o) : o.isSome = true ↔ ∃ x ∈ xs, P x := by
  cases o with
  | none => exact ⟨Bool.noConfusion, fun ⟨x, m, p⟩ => (h x m p).elim⟩
  | some x => exact ⟨fun _ => ⟨x, First.mem (P := P) h, (show First P xs x from h).1⟩, fun _ => rfl⟩

theorem Lookup.find {α : Type} {P : α → Prop} [DecidablePred P] {xs : List α} {o} (h : Lookup P xs o) :
    o = xs.find? (fun x => decide (P x)) := by
  cases o with
  | none => exact (List.find?_eq_none.mpr (by simpa [Lookup] using h)).symm
  | some x =>
    obtain ⟨p, before, after, e, no⟩ := h
    refine (List.find?_eq_some_iff_append.mpr ⟨by simpa using p, before, after, e, ?_⟩).symm
    simpa using no

end AuthzProof.Scan
