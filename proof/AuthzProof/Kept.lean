module
public import AuthzProof.Scan

/-! Lists made from the entries of another one, in its order. -/
@[expose] public section
open Aeneas.Bounded authz core.slice.iter
set_option autoImplicit false
namespace AuthzProof.Evolution

/-- `ys` holds, in order, what `R` gives for the entries of `xs`. An entry for
    which `R` gives nothing is left out. -/
inductive Kept {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Kept R [] []
  | keep {x y xs ys} : R x y → Kept R xs ys → Kept R (x :: xs) (y :: ys)
  | skip {x xs ys} : (∀ y, ¬ R x y) → Kept R xs ys → Kept R (x :: xs) ys

theorem Kept.unique {α β : Type} {R : α → β → Prop} (one : ∀ {x a b}, R x a → R x b → a = b) {xs ys zs} (h : Kept R xs ys) (k : Kept R xs zs) : ys = zs := by
  induction h generalizing zs with
  | nil => cases k; rfl
  | keep r _ ih => cases k with
    | keep r' k => rw [one r r', ih k]
    | skip no => exact (no _ r).elim
  | skip no _ ih => cases k with
    | keep r => exact (no _ r).elim
    | skip _ k => exact ih k

theorem Kept.length {α β : Type} {R : α → β → Prop} {xs ys} (h : Kept R xs ys) : ys.length ≤ xs.length := by
  induction h with
  | nil => exact Nat.le_refl _
  | keep _ _ ih => simp; omega
  | skip _ _ ih => simp; omega

/-- An entry is in the result exactly when some source entry gives it. -/
theorem Kept.mem {α β : Type} {R : α → β → Prop} (one : ∀ {x a b}, R x a → R x b → a = b) {xs ys} (h : Kept R xs ys) (y : β) : y ∈ ys ↔ ∃ x ∈ xs, R x y := by
  induction h with
  | nil => simp
  | @keep x z _ _ r _ ih =>
    simp only [List.mem_cons, ih, exists_eq_or_imp]
    exact or_congr ⟨fun e => e ▸ r, fun r' => one r' r⟩ Iff.rfl
  | skip no _ ih => simp only [ih, List.mem_cons, exists_eq_or_imp, no, false_or]

theorem Kept.append {α β : Type} {R : α → β → Prop} {xs xs' ys ys'} (h : Kept R xs ys) (k : Kept R xs' ys') : Kept R (xs ++ xs') (ys ++ ys') := by
  induction h with
  | nil => exact k
  | keep r _ ih => exact .keep r ih
  | skip no _ ih => exact .skip no ih

theorem Kept.plain {α β : Type} {R : α → β → Prop} : ∀ {xs : List α} {n : Nat} {ys}, Kept (fun p : α × Nat => R p.1) (xs.zipIdx n) ys → Kept R xs ys
  | [], _, _, h => by cases h; exact .nil
  | _ :: xs, _, _, h => by
    rw [List.zipIdx_cons] at h
    cases h with
    | keep r h => exact .keep r h.plain
    | skip no h => exact .skip no h.plain

/-- A loop that visits every entry with its position and keeps some of them.
    `St` ties the loop state to the position and the results so far. -/
theorem keeps {α β σ : Type} {R : α × Nat → β → Prop} {body : Iter α × σ → Result (ControlFlow (Iter α × σ) (alloc.vec.Vec β))}
    (St : Nat → List β → σ → Prop)
    (stop : ∀ {i ys s}, St i ys s → ∃ out, body (⟨[]⟩, s) = .ok (.done out) ∧ out.val = ys)
    (step : ∀ {i ys s x} xs, St i ys s → i + 1 < UScalarTy.Usize.size → ys.length ≤ i → ∃ s', body (⟨x :: xs⟩, s) = .ok (.cont (⟨xs⟩, s')) ∧
      ((∃ y, R (x, i) y ∧ St (i + 1) (ys ++ [y]) s') ∨ (∀ y, ¬ R (x, i) y) ∧ St (i + 1) ys s')) :
    ∀ xs i ys s, St i ys s → i + xs.length < UScalarTy.Usize.size → ys.length ≤ i →
      ∃ n out more, n ≤ xs.length + 1 ∧ Runs body (⟨xs⟩, s) n (.ok out) ∧ out.val = ys ++ more ∧ Kept R (xs.zipIdx i) more := by
  intro xs
  induction xs with
  | nil =>
    intro i ys s h _ _
    obtain ⟨out, e, same⟩ := stop h
    exact ⟨1, out, [], Nat.le_refl _, .done e, by simpa using same, .nil⟩
  | cons x xs ih =>
    intro i ys s h room few
    simp only [List.length_cons] at room
    obtain ⟨s', e, next⟩ := step xs h (by omega) few
    rw [List.zipIdx_cons]
    rcases next with ⟨y, r, h⟩ | ⟨no, h⟩
    · obtain ⟨n, out, more, le, run, same, kept⟩ := ih _ _ _ h (by omega) (by simp; omega)
      exact ⟨n + 1, out, y :: more, by simp; omega, .cont e run, by simpa using same, .keep r kept⟩
    · obtain ⟨n, out, more, le, run, same, kept⟩ := ih _ _ _ h (by omega) (by omega)
      exact ⟨n + 1, out, more, by simp; omega, .cont e run, same, .skip no kept⟩

theorem grown {β : Type} (v : alloc.vec.Vec β) (x : β) (room : v.val.length + 1 < UScalarTy.Usize.size) : ∃ t, alloc.vec.Vec.push v x = .ok t ∧ t.val = v.val ++ [x] :=
  ⟨_, alloc.vec.Vec.push_of_lt v x room, rfl⟩

end AuthzProof.Evolution
