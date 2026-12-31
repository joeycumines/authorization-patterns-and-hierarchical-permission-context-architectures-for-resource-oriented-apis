module
public import AuthzProof.Laws

/-! What a Boolean call decides, and the comparison of two lists entry by entry. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.Grants

def Tests (x : Result Bool) (P : Prop) := ∃ b, x = .ok b ∧ (b = true ↔ P)

theorem Tests.same {x P Q} (t : Tests x P) (iff : P ↔ Q) : Tests x Q := by
  obtain ⟨b,run,spec⟩ := t;exact ⟨b,run,spec.trans iff⟩

theorem Tests.iff {x P} (t : Tests x P) : x = .ok true ↔ P := by
  obtain ⟨b,run,spec⟩ := t;rw [run,Result.ok.injEq,spec]

theorem Tests.pass {x P} (t : Tests x P) (h : P) : x = .ok true := t.iff.mpr h

theorem Tests.reject {x P} (t : Tests x P) (h : ¬ P) : x = .ok false := by
  obtain ⟨b,run,spec⟩ := t;rw [run,Bool.eq_false_iff.mpr (mt spec.mp h)]

theorem Tests.step {α : Type} {P : Prop} {x : Result Bool} {xs : List α} (t : Tests x P) :
    (P ∧ (x >>= fun b => if b then Result.ok (ControlFlow.done true)
      else Result.ok (ControlFlow.cont (⟨xs⟩ : core.slice.iter.Iter α))) = .ok (.done true)) ∨
    (¬ P ∧ (x >>= fun b => if b then Result.ok (ControlFlow.done true)
      else Result.ok (ControlFlow.cont (⟨xs⟩ : core.slice.iter.Iter α))) = .ok (.cont ⟨xs⟩)) := by
  obtain ⟨b,run,spec⟩ := t
  cases b
  · exact .inr ⟨mt spec.mpr Bool.false_ne_true,by rw [run];rfl⟩
  · exact .inl ⟨spec.mp rfl,by rw [run];rfl⟩

end AuthzProof.Grants

open AuthzProof.Grants (Tests)
set_option autoImplicit false
namespace AuthzProof.Comparison

theorem text (a b : Str) : Tests (alloc.string.String.eq a b) (a = b) := ⟨_, textEquality a b, by simp⟩

theorem text_ne (a b : Str) : core.cmp.PartialEq.ne.trait_default alloc.string.PartialEqString a b = .ok (decide (a ≠ b)) := by
  simp only [core.cmp.PartialEq.ne.trait_default]
  change (do let r ← alloc.string.String.eq a b; pure !r) = _
  rw [textEquality, bind_ok]
  by_cases h : a = b <;> simp [h] <;> rfl

theorem yes {b : Bool} {P : Prop} (h : b = true ↔ P) : Tests (.ok b) P := ⟨b, rfl, h⟩

/-- A second test that runs only after the first one passed. -/
theorem both {x y : Result Bool} {P Q : Prop} (t : Tests x P) (u : Tests y Q) :
    Tests (x >>= fun b => if b then y else .ok false) (P ∧ Q) := by
  obtain ⟨b, run, spec⟩ := t
  rw [run, bind_ok]
  cases b with
  | true => exact u.same ⟨fun q => ⟨spec.mp rfl, q⟩, And.right⟩
  | false => exact yes ⟨fun h => (by cases h), fun h => (Bool.false_ne_true (spec.mpr h.1)).elim⟩

/-- A cursor over two lists of one length that compares `f` of each pair. -/
theorem entries {α κ : Type} (f : α → κ) (xs ys : Slice α) {body : Std.Usize → Result (ControlFlow Std.Usize Bool)}
    (len : xs.val.length = ys.val.length) (stop : ∀ i : Std.Usize, ¬ i.val < xs.val.length → body i = .ok (.done true))
    (step : ∀ (i next : Std.Usize) (h : i.val < xs.val.length), i + (⟨1, by decide⟩ : Std.Usize) = Result.ok next →
      ∃ b, (b = true ↔ f xs.val[i.val] = f (ys.val[i.val]'(len ▸ h))) ∧ body i = .ok (if b then .cont next else .done false)) :
    Tests (loop body ⟨0, by decide⟩) (xs.val.map f = ys.val.map f) := by
  have fits := xs.bound
  suffices ∀ k (i : Std.Usize), i.val + k = xs.val.length →
      ∃ n b, n ≤ k + 1 ∧ Runs body i n (.ok b) ∧ (b = true ↔ (xs.val.map f).drop i.val = (ys.val.map f).drop i.val) by
    obtain ⟨n, b, le, run, spec⟩ := this xs.val.length ⟨0, by decide⟩ (Nat.zero_add _)
    exact ⟨b, run.iterate_eq (Nat.le_trans le (by change _ ≤ UScalarTy.Usize.size - 0; omega)), by simpa using spec⟩
  intro k
  induction k with
  | zero =>
    intro i at_
    refine ⟨1, true, Nat.le_refl _, .done (stop i (by omega)), ?_⟩
    rw [List.drop_of_length_le (by simp; omega), List.drop_of_length_le (by simp; omega)]
    simp
  | succ k ih =>
    intro i at_
    have h : i.val < xs.val.length := by omega
    let next : Std.Usize := ⟨i.val + 1, by omega⟩
    obtain ⟨b, spec, go⟩ := step i next h (UScalar.add_eq_ok_iff.mpr rfl)
    rw [List.drop_eq_getElem_cons (l := xs.val.map f) (by simpa using h), List.drop_eq_getElem_cons (l := ys.val.map f) (by simp; omega),
      List.getElem_map, List.getElem_map, List.cons.injEq, ← spec]
    cases b with
    | true =>
      obtain ⟨n, b, le, rest, law⟩ := ih next (by dsimp only [next]; omega)
      exact ⟨n + 1, b, by omega, .cont go rest, by rw [law]; simp [next]⟩
    | false => exact ⟨1, false, by omega, .done go, by simp⟩

theorem lengths {α : Type} (xs ys : Slice α) : (Slice.len xs != Slice.len ys) = decide (xs.val.length ≠ ys.val.length) := by
  have : Slice.len xs = Slice.len ys ↔ xs.val.length = ys.val.length :=
    ⟨fun h => by simpa only [Slice.len_val] using congrArg UScalar.val h, fun h => UScalar.val_inj (by simpa only [Slice.len_val] using h)⟩
  by_cases h : xs.val.length = ys.val.length
  · simp [h, this.mpr h]
  · simp [h, mt this.mp h]

/-- The comparison of whole lists: first their lengths, then `entries`. -/
theorem lists {α κ : Type} (f : α → κ) (xs ys : Slice α) {x : Result Bool}
    (t : xs.val.length = ys.val.length → Tests x (xs.val.map f = ys.val.map f)) :
    Tests (if (Slice.len xs != Slice.len ys) = true then .ok false else x) (xs.val.map f = ys.val.map f) := by
  rw [lengths]
  by_cases h : xs.val.length = ys.val.length
  · simpa [h] using t h
  · simp only [h, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
    exact yes ⟨fun e => (Bool.false_ne_true e).elim, fun e => (h (by simpa using congrArg List.length e)).elim⟩

theorem inside {α : Type} (xs : Slice α) (i : Std.Usize) : i < Slice.len xs ↔ i.val < xs.val.length := by
  change i.val < (Slice.len xs).val ↔ _; rw [Slice.len_val]

theorem texts (xs ys : Slice Str) : Tests (descriptor.register.same_texts xs ys) (xs = ys) := by
  refine (lists id xs ys fun len => entries id xs ys (body := descriptor.register.same_texts_loop.body xs ys) len (fun i no => ?_) (fun i next h add => ?_)).same ?_
  · simp only [descriptor.register.same_texts_loop.body, inside, no, ite_false]
  · refine ⟨decide (xs.val[i.val] = ys.val[i.val]'(len ▸ h)), by simp, ?_⟩
    simp only [descriptor.register.same_texts_loop.body, inside, h, ite_true, Slice.index_usize_of_lt _ _ h, Slice.index_usize_of_lt ys i (len ▸ h), bind_ok, text_ne, add]
    by_cases e : xs.val[i.val] = ys.val[i.val]'(len ▸ h) <;> simp [e]
  · simp only [List.map_id]; exact ⟨fun h => Slice.val_inj h, fun h => by rw [h]⟩

/-- One step of a cursor whose test `t` decides whether the two entries match. -/
theorem turn {P : Prop} {x : Result Bool} (t : Tests x P) {i next : Std.Usize} (add : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok next) :
    ∃ b, (b = true ↔ P) ∧ (x >>= fun b => if b then (do let i2 ← i + (⟨1, by decide⟩ : Std.Usize); .ok (.cont i2)) else .ok (.done false)) =
      Result.ok (if b then ControlFlow.cont next else .done false) := by
  obtain ⟨b, run, spec⟩ := t
  exact ⟨b, spec, by rw [run, bind_ok, add]; cases b <;> rfl⟩

theorem pattern (p q : domain.Pattern) : Tests (domain.Pattern.is_same p q) (p = q) := by
  refine (lists id p.atoms q.atoms fun len => entries id p.atoms q.atoms (body := domain.Pattern.is_same_loop.body p.atoms q.atoms) len
    (fun i no => ?_) (fun i next h add => ?_)).same ?_
  · have no : ¬ i < alloc.vec.Vec.len p.atoms := mt (inside p.atoms i).mp no
    simp only [domain.Pattern.is_same_loop.body, no, ite_false]
  · have h' : i < alloc.vec.Vec.len p.atoms := (inside p.atoms i).mpr h
    simp only [domain.Pattern.is_same_loop.body, h', ite_true, alloc.vec.Vec.index_usize_eq, alloc.vec.Vec.deref_eq,
      Slice.index_usize_of_lt _ _ h, Slice.index_usize_of_lt q.atoms i (len ▸ h), bind_ok, id]
    generalize p.atoms.val[i.val] = a; generalize q.atoms.val[i.val]'(len ▸ h) = b
    cases a <;> cases b <;> simp only [domain.Atom.Literal.injEq, domain.Atom.Id.injEq, reduceCtorEq] <;>
      first | exact turn (text _ _) add | exact ⟨false, by simp, rfl⟩
  · obtain ⟨p⟩ := p; obtain ⟨q⟩ := q
    simp only [List.map_id, domain.Pattern.mk.injEq]; exact ⟨fun h => Slice.val_inj h, fun h => by rw [h]⟩

theorem patterns (xs ys : Slice domain.Pattern) : Tests (domain.same_patterns xs ys) (xs = ys) := by
  refine (lists id xs ys fun len => entries id xs ys (body := domain.same_patterns_loop.body xs ys) len (fun i no => ?_) (fun i next h add => ?_)).same ?_
  · simp only [domain.same_patterns_loop.body, inside, no, ite_false]
  · simp only [domain.same_patterns_loop.body, inside, h, ite_true, Slice.index_usize_of_lt _ _ h, Slice.index_usize_of_lt ys i (len ▸ h), bind_ok]
    exact turn (pattern _ _) add
  · simp only [List.map_id]; exact ⟨fun h => Slice.val_inj h, fun h => by rw [h]⟩

end AuthzProof.Comparison
