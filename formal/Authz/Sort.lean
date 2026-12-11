import Lean

/-!
Structural sorting with kernel reduction in mind. `List.mergeSort` is fast in
compiled code but uses well-founded recursion, which the kernel cannot unfold.
The insertion sort below is structural; it inserts AFTER the last equal element,
so it is stable like `mergeSort`, and it is intended to replace `mergeSort` in
kernel-reducible paths behind a proved exact-equality lemma.
-/

namespace Authz

/-- Insert `x` into a list that is sorted by `le`, after the last element equal
to it, so equal elements keep their order. -/
def List.insertStable (le : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if le y x then y :: List.insertStable le x ys else x :: y :: ys

/-- Insertion sort as a fold of the stable insert. -/
def insertionSort (le : α → α → Bool) (xs : List α) : List α :=
  xs.foldl (fun acc x => List.insertStable le x acc) []

theorem List.insertStable_perm (le : α → α → Bool) (x : α) :
    ∀ ys, (List.insertStable le x ys).Perm (x :: ys)
  | [] => List.Perm.refl _
  | y :: ys => by
    by_cases h : le y x
    · simp only [List.insertStable, h, ite_true]
      exact (List.insertStable_perm le x ys).cons y |>.trans (List.Perm.swap x y ys)
    · simp only [List.insertStable, h, Bool.false_eq_true, ite_false]
      exact List.Perm.refl _

theorem List.foldl_insertStable_perm (le : α → α → Bool) :
    ∀ (acc xs : List α), (xs.foldl (fun acc x => List.insertStable le x acc) acc).Perm (acc ++ xs)
  | acc, [] => by simp
  | acc, x :: xs => by
    have step := List.foldl_insertStable_perm le (List.insertStable le x acc) xs
    have move : (List.insertStable le x acc ++ xs).Perm (acc ++ x :: xs) :=
      (List.Perm.append_right xs (List.insertStable_perm le x acc)).trans (by
        have shifted := List.Perm.append_right xs (List.perm_append_comm (l₁ := acc) (l₂ := [x]))
        simpa only [List.singleton_append, List.cons_append, List.nil_append, List.append_assoc] using shifted.symm)
    exact step.trans move

theorem insertionSort_perm (le : α → α → Bool) (xs : List α) : (insertionSort le xs).Perm xs := by
  simpa [insertionSort] using List.foldl_insertStable_perm le [] xs

theorem List.insertStable_pairwise (le : α → α → Bool)
    (trans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (total : ∀ a b, le a b = true ∨ le b a = true) :
    ∀ {x ys}, ys.Pairwise (fun a b => le a b = true) →
      (List.insertStable le x ys).Pairwise (fun a b => le a b = true)
  | x, [], _ => List.Pairwise.cons (by simp) List.Pairwise.nil
  | x, y :: ys, sorted => by
    have head : ∀ z ∈ ys, le y z = true := fun z hz => List.rel_of_pairwise_cons sorted hz
    have tail := (List.pairwise_cons.mp sorted).2
    by_cases h : le y x
    · simp only [List.insertStable, h, ite_true]
      apply List.Pairwise.cons
      · intro z hz
        have hz' := (List.insertStable_perm le x ys).mem_iff.mp hz
        rcases List.mem_cons.mp hz' with rfl | hy
        · simpa using h
        · exact head z hy
      · exact List.insertStable_pairwise le trans total tail
    · have hf : le y x = false := by
        cases eq : le y x
        · rfl
        · exact absurd eq h
      simp only [List.insertStable, hf, Bool.false_eq_true, ite_false]
      have hxy : le x y = true := by
        rcases total x y with hxy | hyx
        · exact hxy
        · rw [hf] at hyx
          exact Bool.noConfusion hyx
      apply List.Pairwise.cons
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hxy
        · exact trans x y z hxy (head z hz)
      · exact sorted

theorem List.foldl_insertStable_pairwise (le : α → α → Bool)
    (trans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (total : ∀ a b, le a b = true ∨ le b a = true) :
    ∀ (xs acc : List α), acc.Pairwise (fun a b => le a b = true) →
      (xs.foldl (fun acc x => List.insertStable le x acc) acc).Pairwise (fun a b => le a b = true)
  | [], acc, sorted => sorted
  | x :: xs, acc, sorted => by
    exact List.foldl_insertStable_pairwise le trans total xs _
      (List.insertStable_pairwise le trans total sorted)

theorem insertionSort_pairwise (le : α → α → Bool)
    (trans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (total : ∀ a b, le a b = true ∨ le b a = true) (xs : List α) :
    (insertionSort le xs).Pairwise (fun a b => le a b = true) := by
  simpa [insertionSort] using List.foldl_insertStable_pairwise le trans total xs [] List.Pairwise.nil

/-- An insert that passes no element leaves the list unchanged and appends. -/
theorem List.insertStable_of_forall (le : α → α → Bool) {x : α} :
    ∀ {ys : List α}, (∀ y ∈ ys, le y x = true) → List.insertStable le x ys = ys ++ [x]
  | [], _ => rfl
  | y :: ys, h => by
    simp only [List.insertStable, h y (by simp), ite_true, List.cons_append]
    rw [List.insertStable_of_forall le (fun z hz => h z (List.mem_cons_of_mem _ hz))]

/-- Folding inserts over a sorted list reproduces it after the accumulator. -/
theorem List.foldl_insertStable_of_sorted (le : α → α → Bool)
    (trans : ∀ a b c, le a b = true → le b c = true → le a c = true) :
    ∀ {xs : List α}, xs.Pairwise (fun a b => le a b = true) → ∀ {acc : List α},
      acc.Pairwise (fun a b => le a b = true) →
      (∀ a ∈ acc, ∀ b ∈ xs, le a b = true) →
      xs.foldl (fun acc x => List.insertStable le x acc) acc = acc ++ xs
  | [], _, _, _, _ => by simp
  | x :: xs, sorted, acc, accSorted, bounds => by
    rw [List.foldl_cons]
    have hx : ∀ a ∈ acc, le a x = true := fun a ha => bounds a ha x (by simp)
    have inserted : List.insertStable le x acc = acc ++ [x] := List.insertStable_of_forall le hx
    rw [inserted]
    have step := List.foldl_insertStable_of_sorted le trans
      ((List.pairwise_cons.mp sorted).2) (acc := acc ++ [x]) (by
        rw [List.pairwise_append]
        exact ⟨accSorted, List.pairwise_singleton _ _, by
          intro a ha b hb
          rw [List.mem_singleton.mp hb]
          exact hx a ha⟩)
      (by
        intro a ha b hb
        rcases List.mem_append.mp ha with ha | ha
        · exact bounds a ha b (List.mem_cons_of_mem _ hb)
        · rw [List.mem_singleton.mp ha]
          exact (List.pairwise_cons.mp sorted).1 b hb)
    rw [step, List.append_assoc]
    simp

theorem insertionSort_sorted_id (le : α → α → Bool)
    (trans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    {xs : List α} (sorted : xs.Pairwise (fun a b => le a b = true)) :
    insertionSort le xs = xs := by
  simpa [insertionSort] using List.foldl_insertStable_of_sorted le trans sorted
    (acc := []) (by simp) (by simp)

end Authz
