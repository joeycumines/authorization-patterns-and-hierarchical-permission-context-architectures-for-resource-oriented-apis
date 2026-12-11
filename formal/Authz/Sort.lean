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

/-- A singleton merged before a list whose elements are all above it is the cons. -/
theorem List.merge_singleton_left (le : α → α → Bool) {y : α} :
    ∀ {ys : List α}, (∀ z ∈ ys, le y z = true) → [y].merge ys le = y :: ys
  | [], _ => by
    rw [List.merge.eq_2]
    simp
  | z :: zs, h => by
    rw [List.merge.eq_3]
    simp [h z (by simp)]

/-- Merging a singleton on the right is exactly the stable insert. -/
theorem List.merge_singleton_right (le : α → α → Bool) :
    ∀ (xs : List α) (y : α), xs.merge [y] le = List.insertStable le y xs
  | [], y => by rw [List.merge.eq_1]; rfl
  | x :: xs, y => by
    rw [List.merge.eq_3]
    by_cases h : le x y
    · rw [List.merge_singleton_right le xs y]
      simp only [List.insertStable, h, ite_true]
    · rw [List.merge_singleton_right le xs y]
      simp only [List.insertStable, h, Bool.false_eq_true, ite_false]
      rw [List.merge.eq_2]
      simp

/-- Merging is a permutation of the concatenation. -/
theorem List.merge_perm (le : α → α → Bool) :
    ∀ (xs ys : List α), (xs.merge ys le).Perm (xs ++ ys)
  | [], ys => by
    rw [List.merge.eq_1]
    exact List.Perm.refl _
  | x :: xs, [] => by
    rw [List.merge.eq_2]
    · simp
    · simp
  | x :: xs, y :: ys => by
    rw [List.merge.eq_3]
    by_cases h : le x y
    · simp only [h, ite_true]
      exact (List.merge_perm le xs (y :: ys)).cons x
    · have hf : le x y = false := by
        cases hb : le x y
        · rfl
        · exact absurd hb h
      simp only [hf, Bool.false_eq_true, ite_false]
      refine (List.merge_perm le (x :: xs) ys).cons y |>.trans ?_
      rw [List.cons_append]
      refine (List.Perm.swap x y (xs ++ ys)).trans ?_
      apply List.Perm.cons
      have hgoal := List.Perm.append_right ys (List.perm_append_comm (l₁ := xs) (l₂ := [y])).symm
      rw [List.append_assoc, List.append_assoc] at hgoal
      exact hgoal

/-- Merging two sorted lists is sorted. -/
theorem List.merge_sorted (le : α → α → Bool)
    (trans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (total : ∀ a b, le a b = true ∨ le b a = true) :
    ∀ {xs ys : List α}, xs.Pairwise (fun a b => le a b = true) →
      ys.Pairwise (fun a b => le a b = true) →
      (xs.merge ys le).Pairwise (fun a b => le a b = true)
  | [], ys, _, sorted => by rw [List.merge.eq_1]; exact sorted
  | x :: xs, [], sorted, _ => by
    rw [List.merge.eq_2]
    · exact sorted
    · simp
  | x :: xs, y :: ys, sortedX, sortedY => by
    rw [List.merge.eq_3]
    have hx : ∀ a ∈ xs, le x a = true := fun a ha => List.rel_of_pairwise_cons sortedX ha
    have hy : ∀ a ∈ ys, le y a = true := fun a ha => List.rel_of_pairwise_cons sortedY ha
    have tx := (List.pairwise_cons.mp sortedX).2
    have ty := (List.pairwise_cons.mp sortedY).2
    by_cases h : le x y
    · simp only [h, ite_true]
      apply List.Pairwise.cons
      · intro z hz
        have z' := (List.merge_perm le xs (y :: ys)).mem_iff.mp hz
        rcases List.mem_append.mp z' with hxs | hys
        · exact hx z hxs
        · rcases List.mem_cons.mp hys with rfl | hys
          · exact h
          · exact trans x y z h (hy z hys)
      · exact List.merge_sorted le trans total tx sortedY
    · have hyx : le y x = true := by
        rcases total y x with h' | h'
        · exact h'
        · exact absurd h' h
      have hf : le x y = false := by
        cases hb : le x y
        · rfl
        · exact absurd hb h
      simp only [hf, Bool.false_eq_true, ite_false]
      apply List.Pairwise.cons
      · intro z hz
        have z' := (List.merge_perm le (x :: xs) ys).mem_iff.mp hz
        rcases List.mem_append.mp z' with hxs | hys
        · rcases List.mem_cons.mp hxs with rfl | hxs
          · exact hyx
          · exact trans y x z hyx (hx z hxs)
        · exact hy z hys
      · exact List.merge_sorted le trans total sortedX ty

/-- The two halves of a split concatenate back to the input. -/
theorem splitInTwo_append {α : Type} {n : Nat} (l : { l : List α // l.length = n }) :
    (List.MergeSort.Internal.splitInTwo l).fst.val ++ (List.MergeSort.Internal.splitInTwo l).snd.val = l.val := by
  unfold List.MergeSort.Internal.splitInTwo
  simp only
  simp

theorem List.mergeSort_perm (le : α → α → Bool) (xs : List α) : (xs.mergeSort le).Perm xs := by
  refine List.mergeSort.induct (motive := fun (xs : List α) (le : α → α → Bool) => (xs.mergeSort le).Perm xs) ?_ ?_ ?_ xs le
  · intro le
    rw [List.mergeSort.eq_1]
  · intro le a
    rw [List.mergeSort.eq_2]
  · intro a b xs le lr lenr lenl ihFst ihSnd
    rw [List.mergeSort.eq_3]
    have split : lr.fst.val ++ lr.snd.val = a :: b :: xs := by
      simp [lr, List.MergeSort.Internal.splitInTwo]
    exact (List.merge_perm le (lr.fst.val.mergeSort le) (lr.snd.val.mergeSort le)).trans
      ((ihFst.append ihSnd).trans (by rw [split]))

theorem List.mergeSort_sorted (le : α → α → Bool)
    (trans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (total : ∀ a b, le a b = true ∨ le b a = true) (xs : List α) :
    (xs.mergeSort le).Pairwise (fun a b => le a b = true) := by
  refine List.mergeSort.induct (motive := fun (xs : List α) (le : α → α → Bool) =>
      (∀ a b c, le a b = true → le b c = true → le a c = true) →
      (∀ a b, le a b = true ∨ le b a = true) →
      (xs.mergeSort le).Pairwise (fun a b => le a b = true)) ?_ ?_ ?_ xs le trans total
  · intro le _ _
    rw [List.mergeSort.eq_1]
    exact List.Pairwise.nil
  · intro le a _ _
    rw [List.mergeSort.eq_2]
    exact List.pairwise_singleton _ _
  · intro a b xs le lr lenr lenl ihFst ihSnd
    intro trans total
    rw [List.mergeSort.eq_3]
    exact List.merge_sorted le trans total (ihFst trans total) (ihSnd trans total)

theorem head_le_of_pairwise (le : α → α → Bool) (total : ∀ a b, le a b = true ∨ le b a = true) :
    ∀ {a : α} {as : List α}, (a :: as).Pairwise (fun a b => le a b = true) → ∀ z ∈ a :: as, le a z = true
  | _, _, sorted, z, hz => by
    rcases List.mem_cons.mp hz with rfl | hz
    · rcases total z z with h | h <;> exact h
    · exact List.rel_of_pairwise_cons sorted hz

/-- Two sorted permutations of one list are equal under a total, transitive and
antisymmetric comparator: the heads are each their list's least element. -/
theorem List.eq_of_pairwise_perm (le : α → α → Bool)
    (trans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (total : ∀ a b, le a b = true ∨ le b a = true)
    (antisym : ∀ a b, le a b = true → le b a = true → a = b) :
    ∀ {a b : List α}, a.Pairwise (fun a b => le a b = true) → b.Pairwise (fun a b => le a b = true) →
      a.Perm b → a = b
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, perm => by simp at perm
  | _ :: _, [], _, _, perm => by simp at perm
  | x :: xs, y :: ys, sortedA, sortedB, perm => by
    have hxy : le x y = true := head_le_of_pairwise le total sortedA y (perm.mem_iff.mpr (by simp))
    have hyx : le y x = true := head_le_of_pairwise le total sortedB x (perm.symm.mem_iff.mpr (by simp))
    have eq : x = y := antisym x y hxy hyx
    subst eq
    have tailPerm : xs.Perm ys := (List.Perm.cons_inv perm)
    rw [List.eq_of_pairwise_perm le trans total antisym ((List.pairwise_cons.mp sortedA).2)
      ((List.pairwise_cons.mp sortedB).2) tailPerm]

/-- The structural insertion sort equals `List.mergeSort` under a total,
transitive and antisymmetric comparator. This is the exact-equality lemma that
lets a kernel-reducible path use the structural sort while the compiled oracle
keeps the fast one. -/
theorem insertionSort_eq_mergeSort (le : α → α → Bool)
    (trans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (total : ∀ a b, le a b = true ∨ le b a = true)
    (antisym : ∀ a b, le a b = true → le b a = true → a = b) (xs : List α) :
    insertionSort le xs = List.mergeSort xs le :=
  List.eq_of_pairwise_perm le trans total antisym (insertionSort_pairwise le trans total xs)
    (List.mergeSort_sorted le trans total xs)
    ((insertionSort_perm le xs).trans (List.mergeSort_perm le xs).symm)

@[simp] theorem List.mem_mergeSort (le : α → α → Bool) {a : α} {xs : List α} :
    a ∈ xs.mergeSort le ↔ a ∈ xs :=
  (List.mergeSort_perm le xs).mem_iff

@[simp] theorem mem_insertionSort (le : α → α → Bool) {a : α} {xs : List α} :
    a ∈ insertionSort le xs ↔ a ∈ xs :=
  (insertionSort_perm le xs).mem_iff

end Authz
