module
public import AuthzProof.Advance

/-! §4.3. A partial batch lists the effects of the requests that passed, so a position in that list is not a request index.
    `Ready::effect_of` answers by request. -/

@[expose] public section
open Aeneas.Bounded authz server.flow
set_option autoImplicit false
namespace AuthzProof.Enforcement

/-- What request `i` may do: its own effect, nothing at all if it failed or there is no such request. A dry run changes nothing,
    nor does a delete whose resource may be gone, and is. -/
def EffectFor (p : Pending) (i : Nat) : Option server.Effect :=
  match p.statuses.val[i]?.join with
  | some _ => none
  | none => p.effects.val[i]?.map fun e => if NoEffects p then .NoChange else e

/-- How many failures come before request `i`. -/
def Skipped (fs : List (Std.Usize × server.Status)) (i : Nat) : Nat := (fs.filter fun f => decide (f.1.val < i)).length

/-- The failures and effects of a release, read by request index. -/
theorem ReleasedSlots.at_ {dry : Bool} {statuses : List (Option server.Status)} {i : Nat} {xs es : List server.Effect}
    {fs : List (Std.Usize × server.Status)} (h : ReleasedSlots dry statuses i xs es fs) {r : Nat} (le : i ≤ r) :
    (∀ f ∈ fs, i ≤ f.1.val) ∧ Skipped fs r ≤ r - i ∧
      (∀ s, (∃ j : Std.Usize, j.val = r ∧ (j, s) ∈ fs) ↔ r - i < xs.length ∧ statuses[r]?.join = some s) ∧
      ((∀ f ∈ fs, f.1.val ≠ r) → es[r - i - Skipped fs r]? = xs[r - i]?.map fun e => if dry then .NoChange else e) := by
  induction h generalizing r with
  | nil => simp [Skipped]
  | @permitted i xs es fs e live tail ih =>
    have later : ∀ f ∈ fs, i + 1 ≤ f.1.val := (ih (Nat.le_refl _)).1
    refine ⟨fun f m => Nat.le_of_succ_le (later f m), ?_⟩
    rcases Nat.eq_or_lt_of_le le with rfl | lt
    · have none_ : Skipped fs i = 0 := by
        simp only [Skipped, List.length_eq_zero_iff, List.filter_eq_nil_iff, decide_eq_true_eq]
        intro f m; have := later f m; omega
      refine ⟨by omega, fun s => ⟨?_, fun ⟨_, bad⟩ => by rw [live] at bad; cases bad⟩, fun _ => by simp [none_]⟩
      rintro ⟨j, e, m⟩; have := later _ m; dsimp only at this; omega
    · obtain ⟨_, few, who, what⟩ := ih (r := r) lt
      have shift : r - i = r - (i + 1) + 1 := by omega
      refine ⟨by omega, fun s => (who s).trans ?_, fun no => ?_⟩
      · rw [shift, List.length_cons, Nat.add_lt_add_iff_right]
      · rw [shift, List.getElem?_cons_succ, ← what no, show r - (i + 1) + 1 - Skipped fs r = r - (i + 1) - Skipped fs r + 1 by omega, List.getElem?_cons_succ]
  | @failed i s xs es fs e j here dead tail ih =>
    have later : ∀ f ∈ fs, i + 1 ≤ f.1.val := (ih (Nat.le_refl _)).1
    refine ⟨fun f m => ?_, ?_⟩
    · rcases List.mem_cons.mp m with rfl | m
      · exact Nat.le_of_eq here.symm
      · exact Nat.le_of_succ_le (later f m)
    rcases Nat.eq_or_lt_of_le le with rfl | lt
    · have none_ : Skipped ((j, s) :: fs) i = 0 := by
        simp only [Skipped, List.length_eq_zero_iff, List.filter_eq_nil_iff, decide_eq_true_eq]
        intro f m
        rcases List.mem_cons.mp m with rfl | m
        · dsimp only; omega
        · have := later f m; omega
      refine ⟨by omega, fun t => ⟨?_, fun ⟨_, same⟩ => ?_⟩, fun no => absurd here (no (j, s) List.mem_cons_self)⟩
      · rintro ⟨k, eq, m⟩
        rcases List.mem_cons.mp m with same | m
        · cases same; exact ⟨by simp, dead⟩
        · have := later _ m; dsimp only at this; omega
      · cases Option.some.inj (dead.symm.trans same)
        exact ⟨j, here, List.mem_cons_self⟩
    · obtain ⟨_, few, who, what⟩ := ih (r := r) lt
      have shift : r - i = r - (i + 1) + 1 := by omega
      have one : Skipped ((j, s) :: fs) r = Skipped fs r + 1 := by
        have : j.val < r := by omega
        simp [Skipped, this]
      refine ⟨by omega, fun t => ?_, fun no => ?_⟩
      · rw [shift, List.length_cons, Nat.add_lt_add_iff_right, ← who t]
        refine exists_congr fun k => and_congr_right fun eq => ⟨fun m => ?_, List.mem_cons_of_mem _⟩
        rcases List.mem_cons.mp m with same | m
        · cases same; omega
        · exact m
      · rw [one, shift, List.getElem?_cons_succ, ← what fun f m => no f (List.mem_cons_of_mem _ m), Nat.add_sub_add_right]

/-- The scan: a failure at the request ends it, and every earlier failure moves the effect one place down. -/
private theorem scan (v : alloc.vec.Vec server.Effect) (request : Std.Usize) (fs : List (Std.Usize × server.Status)) (skipped : Std.Usize)
    (room : skipped.val + fs.length < UScalarTy.Usize.size) :
    iterate (fun (x : core.slice.iter.Iter (Std.Usize × server.Status) × Std.Usize) => Ready.effect_of_loop.body v request x.1 x.2) (fs.length + 1) (⟨fs⟩, skipped) =
      .ok (if ∃ f ∈ fs, f.1.val = request.val then none
        else if skipped.val + Skipped fs request.val ≤ request.val then v.val[request.val - (skipped.val + Skipped fs request.val)]? else none) := by
  induction fs generalizing skipped with
  | nil =>
    refine SchemaRules.iterate_done ?_
    simp only [Ready.effect_of_loop.body, core.slice.iter.IteratorSliceIter.next_nil, bind_ok, List.not_mem_nil, false_and, exists_false, ite_false]
    by_cases past : skipped > request
    · have : ¬ skipped.val + Skipped [] request.val ≤ request.val := Nat.not_le.mpr past
      rw [ite_eq_left past, ite_eq_right this]
    · have le : skipped.val + Skipped [] request.val ≤ request.val := Nat.not_lt.mp past
      rw [ite_eq_right past, ite_eq_left le]
      obtain ⟨at_, sub, eq⟩ : ∃ d : Std.Usize, request - skipped = Result.ok d ∧ d.val = request.val - (skipped.val + Skipped [] request.val) :=
        ⟨⟨request.val - skipped.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) request.bound⟩, UScalar.sub_of_le _ _ le, rfl⟩
      simp only [sub, bind_ok, ← eq]
      by_cases lt : at_.val < v.val.length
      · have more : at_ < alloc.vec.Vec.len v := ShapeBound.below.mpr lt
        have read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice server.Effect) v at_ = .ok v.val[at_.val] :=
          (alloc.vec.Vec.index_usize_eq v at_).trans (Slice.index_usize_of_lt v at_ lt)
        simp only [more, ite_true, read, bind_ok, List.getElem?_eq_getElem lt]
      · have more : ¬ at_ < alloc.vec.Vec.len v := mt ShapeBound.below.mp lt
        simp only [more, ite_false, List.getElem?_eq_none (Nat.not_lt.mp lt)]
  | cons f fs ih =>
    obtain ⟨failed, status⟩ := f
    rw [List.length_cons] at room ⊢
    by_cases here : failed = request
    · subst here
      rw [SchemaRules.iterate_done (y := none) (by simp [Ready.effect_of_loop.body, core.slice.iter.IteratorSliceIter.next_cons])]
      simp
    have apart : failed.val ≠ request.val := fun e => here (UScalar.val_inj e)
    have only : (∃ f ∈ (failed, status) :: fs, f.1.val = request.val) ↔ ∃ f ∈ fs, f.1.val = request.val := by simp [apart]
    by_cases before : failed < request
    · let next : Std.Usize := ⟨skipped.val + 1, by omega⟩
      have inc : skipped + (⟨1, by decide⟩ : Std.Usize) = Result.ok next := UScalar.add_of_lt _ _ (by change skipped.val + 1 < _; omega)
      rw [SchemaRules.iterate_step (x' := (⟨fs⟩, next)) (by
        simp [Ready.effect_of_loop.body, core.slice.iter.IteratorSliceIter.next_cons, here, before, inc]), ih next (by change skipped.val + 1 + _ < _; omega)]
      have more : skipped.val + Skipped ((failed, status) :: fs) request.val = next.val + Skipped fs request.val := by
        have : failed.val < request.val := before
        simp only [Skipped, List.filter_cons, this, decide_true, ite_true, List.length_cons]; change _ = skipped.val + 1 + _; omega
      simp only [only, more]
    · rw [SchemaRules.iterate_step (x' := (⟨fs⟩, skipped)) (by
        simp [Ready.effect_of_loop.body, core.slice.iter.IteratorSliceIter.next_cons, here, before]), ih skipped (by omega)]
      have more : Skipped ((failed, status) :: fs) request.val = Skipped fs request.val := by
        have : ¬ failed.val < request.val := before
        simp only [Skipped, List.filter_cons, this, decide_false, Bool.false_eq_true, ite_false]
      simp only [only, more]

/-- **§4.3. The effect of a request.** For every request index, a released call gives that request's own effect, and nothing exactly when
    the request failed or does not exist. -/
theorem effect_of_exact {p : Pending} {ready : Ready} (h : Releases p ready) (request : Std.Usize) :
    Ready.effect_of ready request = .ok (EffectFor p request.val) := by
  obtain ⟨_, few, who, what⟩ := h.2.2.2.at_ (Nat.zero_le request.val)
  simp only [Nat.sub_zero] at few who what
  have few' : ready.failed.val.length + 0 < UScalarTy.Usize.size := ready.failed.bound
  unfold Ready.effect_of
  refine (scan ready.effects request ready.failed.val ⟨0, by decide⟩ (by change 0 + _ < _; omega)).trans ?_
  congr 1
  have zero (n : Nat) : (⟨0, by decide⟩ : Std.Usize).val + n = n := Nat.zero_add n
  simp only [zero, few, ite_true, EffectFor]
  cases at_ : p.statuses.val[request.val]?.join with
  | none =>
    have no : ∀ f ∈ ready.failed.val, f.1.val ≠ request.val := fun f m e => by
      have := ((who f.2).mp ⟨f.1, e, m⟩).2; rw [at_] at this; cases this
    rw [ite_eq_right (fun ⟨f, m, e⟩ => no f m e)]
    exact what no
  | some s =>
    dsimp only
    split
    · rfl
    rename_i no
    refine (what fun f m e => no ⟨f, m, e⟩).trans ?_
    have : ¬ request.val < p.effects.val.length := fun lt => by
      obtain ⟨j, e, m⟩ := (who s).mpr ⟨lt, at_⟩; exact no ⟨_, m, e⟩
    rw [List.getElem?_eq_none (Nat.not_lt.mp this)]; rfl

/-- Each failure is listed once, under its own request index, with its own status. -/
theorem failures_exact {p : Pending} {ready : Ready} (h : Releases p ready) (i : Std.Usize) (s : server.Status) :
    (i, s) ∈ ready.failed.val ↔ i.val < p.effects.val.length ∧ p.statuses.val[i.val]?.join = some s := by
  have := ((h.2.2.2.at_ (Nat.zero_le i.val)).2.2.1 s)
  rw [Nat.sub_zero] at this
  rw [← this]
  exact ⟨fun m => ⟨i, rfl, m⟩, fun ⟨j, e, m⟩ => UScalar.val_inj e ▸ m⟩

#print axioms effect_of_exact
#print axioms failures_exact
end AuthzProof.Enforcement
