module
public import AuthzProof.Composition

/-! Filtering and mapping an iterator in declaration order. Each item
    contributes its unique matching result, or none if there is no match.
    The length bound covers the final `next` and every intermediate push. -/
@[expose] public section
open Aeneas.Bounded core.slice.iter
namespace AuthzProof

inductive Collected (P : α → β → Prop) : List α → List β → Prop
  | nil : Collected P [] []
  | keep (yes : P x y) (tail : Collected P xs ys) : Collected P (x :: xs) (y :: ys)
  | skip (no : ¬ ∃ y, P x y) (tail : Collected P xs ys) : Collected P (x :: xs) ys

theorem Collected.unique {P : α → β → Prop}
    (single : ∀ ⦃x y z⦄, P x y → P x z → y = z) {xs ys zs}
    (a : Collected P xs ys) (b : Collected P xs zs) : ys = zs := by
  induction a generalizing zs with
  | nil => cases b; rfl
  | keep y _ ih =>
    cases b with
    | keep z rest => rw [single y z, ih rest]
    | skip no => exact (no ⟨_, y⟩).elim
  | skip no _ ih =>
    cases b with
    | keep yes => exact (no ⟨_, yes⟩).elim
    | skip _ rest => exact ih rest

theorem Collected.mem_iff {P : α → β → Prop}
    (single : ∀ ⦃x y z⦄, P x y → P x z → y = z) {xs ys}
    (h : Collected P xs ys) (y : β) : y ∈ ys ↔ ∃ x ∈ xs, P x y := by
  have cons (x : α) (tail : List α) :
      (∃ a ∈ x :: tail, P a y) ↔ P x y ∨ ∃ a ∈ tail, P a y := by simp
  induction h with
  | nil => simp
  | keep head _ ih =>
    exact List.mem_cons.trans ((or_congr
      ⟨by rintro rfl; exact head, fun z => single z head⟩ ih).trans (cons _ _).symm)
  | skip no _ ih =>
    exact ih.trans ((or_iff_right (fun h => no ⟨_, h⟩)).symm.trans (cons _ _).symm)

theorem Collected.bound {P : α → β → Prop} {xs ys} (h : Collected P xs ys) :
    ys.length ≤ xs.length := by induction h <;> simp_all <;> omega

namespace Collect

abbrev Step (α β : Type) := Iter α × Slice β → Result (ControlFlow (Iter α × Slice β) (Slice β))

def Emits (P : α → β → Prop) (body : Step α β) (x : α) (xs : List α) (acc : Slice β) : Prop :=
  let observed := body (⟨x :: xs⟩, acc)
  (¬ (∃ y, P x y) ∧ observed = .ok (.cont (⟨xs⟩, acc))) ∨
    (∃ y out, P x y ∧ observed = .ok (.cont (⟨xs⟩, out)) ∧ out.val = acc.val ++ [y])

theorem run (P : α → β → Prop) (body : Step α β)
    (stop : ∀ acc, body (⟨[]⟩, acc) = .ok (.done acc))
    (step : ∀ x xs acc, acc.val.length + 1 < UScalarTy.Usize.size → Emits P body x xs acc)
    (xs : List α) (acc : Slice β) (fits : acc.val.length + xs.length < UScalarTy.Usize.size) :
    ∃ out more, Runs body (⟨xs⟩, acc) (xs.length + 1) (.ok out) ∧
      Collected P xs more ∧ out.val = acc.val ++ more := by
  induction xs generalizing acc with
  | nil => exact ⟨acc, [], .done (stop acc), .nil, by simp⟩
  | cons x xs ih =>
    simp only [List.length_cons] at fits
    rcases step x xs acc (by omega) with ⟨no, skip⟩ | ⟨y, next, yes, keep, order⟩
    · obtain ⟨out, more, trace, spec, finish⟩ := ih acc (by omega)
      exact ⟨out, more, .cont skip trace, .skip no spec, finish⟩
    · have size : next.val.length = acc.val.length + 1 := by simp [order]
      obtain ⟨out, more, trace, spec, finish⟩ := ih next (by rw [size]; omega)
      exact ⟨out, y :: more, .cont keep trace, .keep yes spec, by simp [finish, order]⟩

theorem exact_result (P : α → β → Prop) (body : Step α β)
    (single : ∀ ⦃x y z⦄, P x y → P x z → y = z)
    (stop : ∀ acc, body (⟨[]⟩, acc) = .ok (.done acc))
    (step : ∀ x xs acc, acc.val.length + 1 < UScalarTy.Usize.size → Emits P body x xs acc)
    (items : Slice α) :
    Exact (loop body (⟨items.val⟩, alloc.vec.Vec.new _)) (fun out => Collected P items.val out.val) := by
  obtain ⟨out, more, trace, spec, eq⟩ := run P body stop step items.val (alloc.vec.Vec.new _)
    (by simpa using items.bound)
  refine .of_total ⟨out, trace.iterate_eq (Nat.le_refl _), ?_⟩ ?_
  · simpa [eq] using spec
  · exact fun _ _ a b => Slice.val_inj (a.unique single b)

end Collect
end AuthzProof
