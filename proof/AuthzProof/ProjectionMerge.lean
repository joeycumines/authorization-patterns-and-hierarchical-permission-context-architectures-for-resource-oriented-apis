module
public import AuthzProof.ProjectionCells

/-! §3.6. Merging runs from the deepest enclosing cell upward. Afterwards each
    cell keeps exactly the nearest cells below it whose verdict differs, and a
    cell is gone exactly when its enclosing cell took it in. A grant-shaped cell
    takes in its children only when nothing below it differs. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
set_option linter.deprecated.syntax false

namespace AuthzProof.ProjectionMerge
open Triple NameOrder ProjectionTree ProjectionCells

theorem kindTest (a b : context.Kind) :
    ∃ r, context.Kind.Insts.CoreCmpPartialEqKind.eq a b = .ok r ∧ (r = true ↔ a = b) := by
  cases a <;> cases b <;> exact ⟨_, rfl, by first | (simp; done) | (simp; decide)⟩

theorem profileTest (a b : context.Profile) :
    ∃ r, context.Profile.Insts.CoreCmpPartialEqProfile.eq a b = .ok r ∧ (r = true ↔ a = b) := by
  cases a <;> cases b <;> exact ⟨_, rfl, by first | (simp; done) | (simp; decide)⟩

theorem known {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α} (at_ : v.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = .ok x := by
  obtain ⟨y, run, got⟩ := total (vec_index_spec v i) (List.getElem?_eq_some_iff.mp at_).1
  rw [at_] at got; cases got; exact run

theorem copied (src : Slice Std.Usize) : context.copy_usize_vec src = .ok src := by
  have walk : ⦃⌜True⌝⦄ context.copy_usize_vec_loop src (alloc.vec.Vec.new Std.Usize) ⟨0, by decide⟩
      ⦃⇓ out => ⌜out.val = src.val⌝⦄ := by
    refine loop_total (σ := alloc.vec.Vec Std.Usize × Std.Usize)
      (fun s => s.2.val ≤ src.val.length ∧ s.1.val = src.val.take s.2.val) (fun s => src.val.length - s.2.val)
      (fun out : alloc.vec.Vec Std.Usize => out.val = src.val) ?_ _ ⟨Nat.zero_le _, by simp⟩
      (by have := src.bound; simp [LoopBound.steps]; omega)
    rintro ⟨out, i⟩ ⟨le, took⟩
    dsimp only at le took ⊢
    have bound := src.bound
    refine total_iff.mpr fun _ => ?_
    unfold context.copy_usize_vec_loop.body
    by_cases lt : i < Slice.len src
    · have within : i.val < src.val.length := (inside src i).mp lt
      obtain ⟨x, run, got⟩ := total (slice_index_spec src i) within
      have size : out.val.length = i.val := by rw [took, List.length_take, Nat.min_eq_left le]
      have push := alloc.vec.Vec.push_of_lt out x (by omega)
      have next := UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) (by show i.val + 1 < _; omega)
      simp only [lt, ite_true, run, push, next, bind_ok]
      refine ⟨_, rfl, ⟨within, ?_⟩, by show _ - (i.val + 1) < _; omega⟩
      show out.val ++ [x] = src.val.take (i.val + 1)
      rw [List.take_add_one, got, took]; rfl
    · have : src.val.length ≤ i.val := outside (v := src) lt
      simp only [lt, ite_false]
      exact ⟨_, rfl, took.trans (List.take_of_length_le this)⟩
  obtain ⟨out, run, same⟩ := total walk trivial
  rw [context.copy_usize_vec, run, Slice.val_inj same]

theorem unremoved (cells : alloc.vec.Vec context.Cell) (room : cells.val.length + 1 < UScalarTy.Usize.size) :
    ∃ out, context.project_key_loop3 cells (alloc.vec.Vec.new Bool) ⟨0, by decide⟩ = .ok out ∧
      out.val = List.replicate cells.val.length false := by
  have walk : ⦃⌜True⌝⦄ context.project_key_loop3 cells (alloc.vec.Vec.new Bool) ⟨0, by decide⟩
      ⦃⇓ out => ⌜out.val = List.replicate cells.val.length false⌝⦄ := by
    refine loop_total (σ := alloc.vec.Vec Bool × Std.Usize)
      (fun s => s.2.val ≤ cells.val.length ∧ s.1.val = List.replicate s.2.val false)
      (fun s => cells.val.length - s.2.val)
      (fun out : alloc.vec.Vec Bool => out.val = List.replicate cells.val.length false) ?_ _
      ⟨Nat.zero_le _, by simp⟩ (by simp [LoopBound.steps]; omega)
    rintro ⟨out, i⟩ ⟨le, filled⟩
    dsimp only at le filled ⊢
    refine total_iff.mpr fun _ => ?_
    unfold context.project_key_loop3.body
    by_cases lt : i < cells.len
    · have within := (inside _ _).mp lt
      have push := alloc.vec.Vec.push_of_lt out false (by rw [filled, List.length_replicate]; omega)
      have next := UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) (by show i.val + 1 < _; omega)
      simp only [lt, ite_true, push, next, bind_ok]
      refine ⟨_, rfl, ⟨within, ?_⟩, by show _ - (i.val + 1) < _; omega⟩
      show out.val ++ [false] = List.replicate (i.val + 1) false
      rw [filled, List.replicate_succ']
    · have := outside lt
      simp only [lt, ite_false]
      exact ⟨_, rfl, by show out.val = _; rw [filled, Nat.le_antisymm le this]⟩
  exact total walk trivial

/-- Children that agree with the enclosing cell, and those that do not. -/
private theorem parted (cells : alloc.vec.Vec context.Cell) (removed : alloc.vec.Vec Bool) (p : Std.Usize)
    (agree : Std.Usize → Bool) (kids : List Std.Usize) (few : kids.length + 1 < UScalarTy.Usize.size)
    (here : ∀ c ∈ kids, removed.val[c.val]? = some false ∧ ∃ a b, cells.val[c.val]? = some a ∧
      cells.val[p.val]? = some b ∧ (agree c = true ↔ a.kind = b.kind)) :
    ∃ same diff, context.project_key_loop4_loop0 ⟨kids⟩ cells removed p (alloc.vec.Vec.new Std.Usize)
        (alloc.vec.Vec.new Std.Usize) = .ok (same, diff) ∧
      same.val = kids.filter agree ∧ diff.val = kids.filter (fun c => !agree c) := by
  have walk : ⦃⌜True⌝⦄ context.project_key_loop4_loop0 ⟨kids⟩ cells removed p (alloc.vec.Vec.new Std.Usize)
        (alloc.vec.Vec.new Std.Usize)
      ⦃⇓ r => ⌜r.1.val = kids.filter agree ∧ r.2.val = kids.filter (fun c => !agree c)⌝⦄ := by
    refine loop_total (σ := core.slice.iter.Iter Std.Usize × alloc.vec.Vec Std.Usize × alloc.vec.Vec Std.Usize)
      (fun s => ∃ seen, kids = seen ++ s.1.remaining ∧ s.2.1.val = seen.filter agree ∧
        s.2.2.val = seen.filter (fun c => !agree c))
      (fun s => s.1.remaining.length)
      (fun r : alloc.vec.Vec Std.Usize × alloc.vec.Vec Std.Usize =>
        r.1.val = kids.filter agree ∧ r.2.val = kids.filter (fun c => !agree c)) ?_ _
      ⟨[], by simp, by simp, by simp⟩ (by simp [LoopBound.steps])
    rintro ⟨⟨rest⟩, same, diff⟩ ⟨seen, split, hs, hd⟩
    dsimp only at split hs hd ⊢
    refine total_iff.mpr fun _ => ?_
    unfold context.project_key_loop4_loop0.body
    cases rest with
    | nil => exact ⟨_, rfl, by rw [split, List.append_nil]; exact ⟨hs, hd⟩⟩
    | cons c rest =>
      obtain ⟨stay, a, b, ha, hb, law⟩ := here c (by rw [split]; simp)
      have size := congrArg List.length split
      simp at size
      have ls : same.val.length ≤ seen.length := hs ▸ List.length_filter_le _ _
      have ld : diff.val.length ≤ seen.length := hd ▸ List.length_filter_le _ _
      obtain ⟨r, test, means⟩ := kindTest a.kind b.kind
      simp only [core.slice.iter.IteratorSliceIter.next_cons, bind_ok, known stay, known ha, known hb, test,
        Bool.false_eq_true, ite_false]
      have tail : kids = (seen ++ [c]) ++ rest := by simp [split]
      cases r with
      | true =>
        have yes : agree c = true := law.mpr (means.mp rfl)
        simp only [ite_true, alloc.vec.Vec.push_of_lt same c (by omega), bind_ok]
        exact ⟨_, rfl, ⟨_, tail, by simp [hs, yes], by simp [hd, yes]⟩, by simp⟩
      | false =>
        have no : agree c = false := by
          cases h : agree c with
          | false => rfl
          | true => exact (Bool.false_ne_true (means.mpr (law.mp h))).elim
        simp only [Bool.false_eq_true, ite_false, alloc.vec.Vec.push_of_lt diff c (by omega), bind_ok]
        exact ⟨_, rfl, ⟨_, tail, by simp [hs, no], by simp [hd, no]⟩, by simp⟩
  obtain ⟨⟨same, diff⟩, run, law⟩ := total walk trivial
  exact ⟨same, diff, run, law⟩

private theorem gathered (removed : alloc.vec.Vec Bool) (kids : List Std.Usize) (diff : alloc.vec.Vec Std.Usize)
    (room : diff.val.length + kids.length + 1 < UScalarTy.Usize.size)
    (stay : ∀ g ∈ kids, removed.val[g.val]? = some false) :
    ∃ out, context.project_key_loop4_loop1_loop0 ⟨kids⟩ removed diff = .ok out ∧ out.val = diff.val ++ kids := by
  have walk : ⦃⌜True⌝⦄ context.project_key_loop4_loop1_loop0 ⟨kids⟩ removed diff
      ⦃⇓ out => ⌜out.val = diff.val ++ kids⌝⦄ := by
    refine loop_total (σ := core.slice.iter.Iter Std.Usize × alloc.vec.Vec Std.Usize)
      (fun s => ∃ seen, kids = seen ++ s.1.remaining ∧ s.2.val = diff.val ++ seen)
      (fun s => s.1.remaining.length) (fun out : alloc.vec.Vec Std.Usize => out.val = diff.val ++ kids) ?_ _
      ⟨[], by simp, by simp⟩ (by simp [LoopBound.steps])
    rintro ⟨⟨rest⟩, out⟩ ⟨seen, split, has⟩
    dsimp only at split has ⊢
    refine total_iff.mpr fun _ => ?_
    unfold context.project_key_loop4_loop1_loop0.body
    cases rest with
    | nil => exact ⟨_, rfl, by rw [split, List.append_nil]; exact has⟩
    | cons g rest =>
      have size := congrArg List.length split
      have size' := congrArg List.length has
      simp at size size'
      simp only [core.slice.iter.IteratorSliceIter.next_cons, bind_ok, known (stay g (by rw [split]; simp)),
        Bool.false_eq_true, ite_false, alloc.vec.Vec.push_of_lt out g (by omega)]
      exact ⟨_, rfl, ⟨seen ++ [g], by simp [split], by simp [has]⟩, by simp⟩
  exact total walk trivial

/-- The children of cell `c`. -/
def kidsOf (cells : List context.Cell) (c : Std.Usize) : List Std.Usize :=
  ((cells[c.val]?).map (·.children.val)).getD []

private theorem marked {v : List Bool} {c : Nat} {i : Nat} {b : Bool} (lt : c < v.length) :
    (v.set c b)[i]? = if i = c then some b else v[i]? := by
  by_cases e : c = i
  · subst e; simp [lt]
  · rw [List.getElem?_set_ne e, ite_eq_right (fun h => e h.symm)]

private theorem absorbed (cells : alloc.vec.Vec context.Cell) (removed : alloc.vec.Vec Bool)
    (same : List Std.Usize) (diff : alloc.vec.Vec Std.Usize)
    (room : diff.val.length + (same.flatMap (kidsOf cells.val)).length + 1 < UScalarTy.Usize.size)
    (inCells : ∀ c ∈ same, c.val < cells.val.length) (inFlags : ∀ c ∈ same, c.val < removed.val.length)
    (stay : ∀ c ∈ same, ∀ g ∈ kidsOf cells.val c, removed.val[g.val]? = some false ∧ g ∉ same) :
    ∃ flags out, context.project_key_loop4_loop1 ⟨same⟩ cells removed diff = .ok (flags, out) ∧
      out.val = diff.val ++ same.flatMap (kidsOf cells.val) ∧ flags.val.length = removed.val.length ∧
      ∀ i : Std.Usize, flags.val[i.val]? = if i ∈ same then some true else removed.val[i.val]? := by
  have walk : ⦃⌜True⌝⦄ context.project_key_loop4_loop1 ⟨same⟩ cells removed diff
      ⦃⇓ r => ⌜r.2.val = diff.val ++ same.flatMap (kidsOf cells.val) ∧ r.1.val.length = removed.val.length ∧
        ∀ i : Std.Usize, r.1.val[i.val]? = if i ∈ same then some true else removed.val[i.val]?⌝⦄ := by
    refine loop_total (σ := core.slice.iter.Iter Std.Usize × alloc.vec.Vec Bool × alloc.vec.Vec Std.Usize)
      (fun s => ∃ seen, same = seen ++ s.1.remaining ∧ s.2.2.val = diff.val ++ seen.flatMap (kidsOf cells.val) ∧
        s.2.1.val.length = removed.val.length ∧
        ∀ i : Std.Usize, s.2.1.val[i.val]? = if i ∈ seen then some true else removed.val[i.val]?)
      (fun s => s.1.remaining.length)
      (fun r : alloc.vec.Vec Bool × alloc.vec.Vec Std.Usize =>
        r.2.val = diff.val ++ same.flatMap (kidsOf cells.val) ∧ r.1.val.length = removed.val.length ∧
        ∀ i : Std.Usize, r.1.val[i.val]? = if i ∈ same then some true else removed.val[i.val]?) ?_ _
      ⟨[], by simp, by simp, rfl, by simp⟩ (by simp [LoopBound.steps])
    rintro ⟨⟨rest⟩, flags, out⟩ ⟨seen, split, has, size, law⟩
    dsimp only at split has size law ⊢
    refine total_iff.mpr fun _ => ?_
    unfold context.project_key_loop4_loop1.body
    cases rest with
    | nil =>
      rw [List.append_nil] at split
      exact ⟨_, rfl, by rw [split]; exact ⟨has, size, law⟩⟩
    | cons c rest =>
      have cin : c ∈ same := by rw [split]; simp
      have lf : c.val < flags.val.length := size ▸ inFlags c cin
      have hc := List.getElem?_eq_getElem (inCells c cin)
      generalize cells.val[c.val]'(inCells c cin) = cell at hc
      have kids : kidsOf cells.val c = cell.children.val := by simp [kidsOf, hc]
      obtain ⟨⟨old, back⟩, mut_, _, set⟩ := total (vec_index_mut_spec flags c) lf
      dsimp only at set
      have now : ∀ i : Std.Usize, (back true).val[i.val]? =
          if i ∈ seen ++ [c] then some true else removed.val[i.val]? := by
        intro i
        rw [set, marked lf, law]
        by_cases e : i = c
        · subst e; simp
        · have : i.val ≠ c.val := fun h => e (UScalar.val_inj h)
          simp [this, e]
      have lens := congrArg List.length split
      have total_ : diff.val.length + (seen.flatMap (kidsOf cells.val)).length + cell.children.val.length + 1
          < UScalarTy.Usize.size := by
        rw [split] at room
        simp only [List.flatMap_append, List.flatMap_cons, List.length_append, kids] at room; omega
      obtain ⟨out', run, grown⟩ := gathered (back true) cell.children.val out
        (by have := congrArg List.length has
            simp only [List.length_append] at this; omega)
        (fun g m => by
          obtain ⟨un, not⟩ := stay c cin g (kids ▸ m)
          rw [now, ite_eq_right (fun h => not (by rw [split]; simp at h ⊢; tauto))]; exact un)
      simp only [core.slice.iter.IteratorSliceIter.next_cons, bind_ok, mut_, known hc, alloc.vec.Vec.deref_eq,
        core.slice.Slice.iter, run]
      refine ⟨_, rfl, ⟨seen ++ [c], by simp [split], ?_, ?_, now⟩, by simp⟩
      · simp [grown, has, kids]
      · show (back true).val.length = _
        rw [set]; simpa using size
  obtain ⟨⟨flags, out⟩, run, law⟩ := total walk trivial
  exact ⟨flags, out, run, law⟩

private theorem restored (removed : alloc.vec.Vec Bool) (same : List Std.Usize)
    (inFlags : ∀ c ∈ same, c.val < removed.val.length) :
    ∃ flags, context.project_key_loop4_loop2 ⟨same⟩ removed = .ok flags ∧
      flags.val.length = removed.val.length ∧
      ∀ i : Std.Usize, flags.val[i.val]? = if i ∈ same then some false else removed.val[i.val]? := by
  have walk : ⦃⌜True⌝⦄ context.project_key_loop4_loop2 ⟨same⟩ removed
      ⦃⇓ flags => ⌜flags.val.length = removed.val.length ∧
        ∀ i : Std.Usize, flags.val[i.val]? = if i ∈ same then some false else removed.val[i.val]?⌝⦄ := by
    refine loop_total (σ := core.slice.iter.Iter Std.Usize × alloc.vec.Vec Bool)
      (fun s => ∃ seen, same = seen ++ s.1.remaining ∧ s.2.val.length = removed.val.length ∧
        ∀ i : Std.Usize, s.2.val[i.val]? = if i ∈ seen then some false else removed.val[i.val]?)
      (fun s => s.1.remaining.length)
      (fun flags : alloc.vec.Vec Bool => flags.val.length = removed.val.length ∧
        ∀ i : Std.Usize, flags.val[i.val]? = if i ∈ same then some false else removed.val[i.val]?) ?_ _
      ⟨[], by simp, rfl, by simp⟩ (by simp [LoopBound.steps])
    rintro ⟨⟨rest⟩, flags⟩ ⟨seen, split, size, law⟩
    dsimp only at split size law ⊢
    refine total_iff.mpr fun _ => ?_
    unfold context.project_key_loop4_loop2.body
    cases rest with
    | nil =>
      rw [List.append_nil] at split
      exact ⟨_, rfl, by rw [split]; exact ⟨size, law⟩⟩
    | cons c rest =>
      have lf : c.val < flags.val.length := size ▸ inFlags c (by rw [split]; simp)
      obtain ⟨⟨old, back⟩, mut_, _, set⟩ := total (vec_index_mut_spec flags c) lf
      dsimp only at set
      simp only [core.slice.iter.IteratorSliceIter.next_cons, bind_ok, mut_]
      refine ⟨_, rfl, ⟨seen ++ [c], by simp [split], ?_, fun i => ?_⟩, by simp⟩
      · show (back false).val.length = _
        rw [set]; simpa using size
      · show (back false).val[i.val]? = _
        rw [set, marked lf, law]
        by_cases e : i = c
        · subst e; simp
        · have : i.val ≠ c.val := fun h => e (UScalar.val_inj h)
          simp [this, e]
  exact total walk trivial

/-- The state once every cell from `p` on has been merged. -/
structure Merged (whole : Bool) (base : List context.Cell) (p : Nat) (cells : List context.Cell)
    (removed : List Bool) : Prop where
  filled : Filled base (fun q d => if p ≤ q then Rest whole (Above base) (Verdict base) q d
    else Parent (Above base) q d) cells
  size : removed.length = base.length
  gone : ∀ c r, removed[c]? = some r → (r = true ↔
    ∃ q, p ≤ q ∧ Parent (Above base) q c ∧ Joins whole (Above base) (Verdict base) q c)


section
variable {base : List context.Cell} {whole : Bool}

private theorem index_of {n q : Nat} (lt : q < n) (room : n + 2 < UScalarTy.Usize.size) :
    ∃ i : Std.Usize, i.val = q := ⟨⟨q, by omega⟩, rfl⟩

theorem Verdict.of {q : Nat} {b : context.Cell} (h : base[q]? = some b) : Verdict base q = some b.kind := by
  simp [Verdict, h]

theorem step (fo : Forest base.length (Above base)) (room : base.length + 2 < UScalarTy.Usize.size)
    (profile : context.Profile) (is : whole = true ↔ profile = .GrantShaped)
    (cells : alloc.vec.Vec context.Cell) (removed : alloc.vec.Vec Bool) (at_ p : Std.Usize)
    (next : at_.val = p.val + 1) (lt : p.val < base.length)
    (inv : Merged whole base at_.val cells.val removed.val) :
    ∃ cells' removed', context.project_key_loop4.body profile cells removed at_ =
        .ok (.cont (cells', removed', p)) ∧ Merged whole base p.val cells'.val removed'.val := by
  classical
  have hb := List.getElem?_eq_getElem lt
  generalize base[p.val] = b at hb
  obtain ⟨cell, hcell, nm, kd, nodup, kidMem⟩ := inv.filled.get hb
  have kidMem : ∀ d : Std.Usize, d ∈ cell.children.val ↔ Parent (Above base) p.val d.val := fun d => by
    have h := kidMem d
    rwa [ite_eq_right (by omega)] at h
  -- flags
  have flag : ∀ i, i < base.length → ∃ r, removed.val[i]? = some r := fun i h =>
    ⟨_, List.getElem?_eq_getElem (inv.size ▸ h)⟩
  have stays : ∀ i, i < base.length → (∀ q, at_.val ≤ q → Parent (Above base) q i →
      ¬ Joins whole (Above base) (Verdict base) q i) → removed.val[i]? = some false := fun i h no => by
    obtain ⟨r, hr⟩ := flag i h
    cases r with
    | false => exact hr
    | true => obtain ⟨q, l, par, j⟩ := (inv.gone i _ hr).mp rfl; exact (no q l par j).elim
  have here : removed.val[p.val]? = some false := stays _ lt fun q l par _ => by
    have := (fo.lt par.1).1; omega
  have kidStays : ∀ d ∈ cell.children.val, removed.val[d.val]? = some false := fun d m => by
    have par := (kidMem d).mp m
    exact stays _ (fo.lt par.1).2 fun q l par' _ => by have := fo.unique par par'; omega
  -- children of children
  have grand : ∀ c ∈ cell.children.val, (kidsOf cells.val c).Nodup ∧
      ∀ d : Std.Usize, d ∈ kidsOf cells.val c ↔ Rest whole (Above base) (Verdict base) c.val d.val := fun c m => by
    have par := (kidMem c).mp m
    have l := fo.lt par.1
    obtain ⟨x, hx, _, _, nd, law⟩ := inv.filled.get (List.getElem?_eq_getElem l.2)
    have e : kidsOf cells.val c = x.children.val := by simp [kidsOf, hx]
    rw [e]
    refine ⟨nd, fun d => ?_⟩
    have h := law d
    rwa [ite_eq_left (by omega)] at h
  let agree : Std.Usize → Bool := fun d => decide (Verdict base d.val = Verdict base p.val)
  let same := cell.children.val.filter agree
  let left := cell.children.val.filter (fun c => !agree c)
  let all := left ++ same.flatMap (kidsOf cells.val)
  have sameMem : ∀ c, c ∈ same ↔ Parent (Above base) p.val c.val ∧ Verdict base c.val = Verdict base p.val :=
    fun c => by simp [same, agree, kidMem]
  have leftMem : ∀ c, c ∈ left ↔ Parent (Above base) p.val c.val ∧ Verdict base c.val ≠ Verdict base p.val :=
    fun c => by simp [left, agree, kidMem]
  have sameKid : ∀ c ∈ same, c ∈ cell.children.val := fun c m => List.mem_of_mem_filter m
  have allMem : ∀ d : Std.Usize, d ∈ all ↔ Collected whole (Above base) (Verdict base) p.val d.val := by
    intro d
    simp only [all, List.mem_append, leftMem, List.mem_flatMap, Collected]
    refine or_congr Iff.rfl ⟨fun ⟨c, m, g⟩ => ?_, fun ⟨c, par, e, rest⟩ => ?_⟩
    · obtain ⟨par, e⟩ := (sameMem c).mp m
      exact ⟨c.val, par, e, ((grand c (sameKid c m)).2 d).mp g⟩
    · obtain ⟨i, rfl⟩ := index_of (fo.lt par.1).2 room
      have m := (sameMem i).mpr ⟨par, e⟩
      exact ⟨i, m, ((grand i (sameKid i m)).2 d).mpr rest⟩
  have allNodup : all.Nodup := by
    refine List.nodup_append.mpr ⟨nodup.filter _, List.nodup_flatMap.mpr
      ⟨fun c m => (grand c (sameKid c m)).1, ?_⟩, ?_⟩
    · refine (nodup.filter agree).pairwise_of_forall_ne fun a ma b mb ne => ?_
      intro d da db
      have ga := ((grand a (sameKid a ma)).2 d).mp da
      have gb := ((grand b (sameKid b mb)).2 d).mp db
      exact ne (UScalar.val_inj (fo.apart ((sameMem a).mp ma).1 ((sameMem b).mp mb).1 (.inr ga.below) (.inr gb.below)))
    · intro d dl e m eq
      subst eq
      obtain ⟨c, mc, g⟩ := List.mem_flatMap.mp m
      have below := (((grand c (sameKid c mc)).2 d).mp g).below
      have pd := ((leftMem d).mp dl).1
      have pc := ((sameMem c).mp mc).1
      have := fo.apart pc pd (.inr below) (.inl rfl)
      have := (fo.lt below).1; omega
  have allFew : all.length ≤ base.length := few allNodup fun d m => (fo.lt (((allMem d).mp m).below fo)).2
  have kidsFew : cell.children.val.length ≤ base.length :=
    few nodup fun d m => (fo.lt ((kidMem d).mp m).1).2
  have cellsLen : cells.val.length = base.length := inv.filled.1
  have flagsLen : removed.val.length = base.length := inv.size
  obtain ⟨sv, dv, split, hs, hd⟩ := parted cells removed p agree cell.children.val (by omega) (fun c m => by
    have l := (fo.lt ((kidMem c).mp m).1).2
    have hbc := List.getElem?_eq_getElem l
    obtain ⟨x, hx, _, kx, _⟩ := inv.filled.get hbc
    refine ⟨kidStays c m, x, cell, hx, hcell, ?_⟩
    simp only [agree, decide_eq_true_eq, Verdict.of hbc, Verdict.of hb, Option.some.injEq, kx, kd])
  have hs : sv.val = same := hs
  have hd : dv.val = left := hd
  have sub : (at_ - (⟨1, by decide⟩ : Std.Usize) : Result Std.Usize) = .ok p := by
    obtain ⟨r, run, val⟩ := total (sub_spec at_ (⟨1, by decide⟩ : Std.Usize)) (by show 1 ≤ at_.val; omega)
    rw [run]; congr 1; apply UScalar.val_inj; rw [val]; show at_.val - 1 = p.val; omega
  have positive : at_ > (⟨0, by decide⟩ : Std.Usize) := by show 0 < at_.val; omega
  -- what the merged state must say once `p` is settled
  have finish (cells' : List context.Cell) (removed' : List Bool)
      (hc : ∀ q x, cells'[q]? = some x → if q = p.val then x.name = cell.name ∧ x.kind = cell.kind ∧
        x.children.val.Nodup ∧ ∀ d : Std.Usize, d ∈ x.children.val ↔ Rest whole (Above base) (Verdict base) p.val d.val
        else cells.val[q]? = some x)
      (lc : cells'.length = cells.val.length) (lr : removed'.length = removed.val.length)
      (hr : ∀ i : Std.Usize, removed'[i.val]? = if Parent (Above base) p.val i.val ∧
        Joins whole (Above base) (Verdict base) p.val i.val then some true else removed.val[i.val]?) :
      Merged whole base p.val cells' removed' := by
    refine ⟨⟨by omega, fun q x hx => ?_⟩, by omega, fun c r hx => ?_⟩
    · have h := hc q x hx
      by_cases e : q = p.val
      · subst e
        rw [ite_eq_left rfl] at h
        exact ⟨b, hb, h.1.trans nm, h.2.1.trans kd, h.2.2.1, fun d => by
          beta_reduce; rw [ite_eq_left (Nat.le_refl _)]; exact h.2.2.2 d⟩
      · rw [ite_eq_right e] at h
        obtain ⟨y, hy, n1, k1, nd, law⟩ := inv.filled.2 q x h
        refine ⟨y, hy, n1, k1, nd, fun d => (law d).trans ?_⟩
        beta_reduce
        by_cases l : p.val ≤ q
        · rw [ite_eq_left (by omega : at_.val ≤ q), ite_eq_left l]
        · rw [ite_eq_right (by omega : ¬ at_.val ≤ q), ite_eq_right l]
    · have lc : c < base.length := by have := (List.getElem?_eq_some_iff.mp hx).1; omega
      obtain ⟨i, rfl⟩ := index_of lc room
      have h := hr i
      rw [hx] at h
      by_cases t : Parent (Above base) p.val i.val ∧ Joins whole (Above base) (Verdict base) p.val i.val
      · rw [ite_eq_left t] at h; cases h
        exact ⟨fun _ => ⟨_, Nat.le_refl _, t⟩, fun _ => rfl⟩
      · rw [ite_eq_right t] at h
        rw [inv.gone _ _ h.symm]
        constructor
        · rintro ⟨q, l, j⟩; exact ⟨q, by omega, j⟩
        · rintro ⟨q, l, j⟩
          refine ⟨q, ?_, j⟩
          have : q ≠ p.val := fun e => t (e ▸ j)
          omega
  have restEq (d : Std.Usize) : whole = false ∨ (whole = true ∧ all = []) →
      (d ∈ all ↔ Rest whole (Above base) (Verdict base) p.val d.val) := by
    rintro (e | ⟨e, none⟩)
    · subst e; rw [allMem]; exact (turns_iff fo).symm
    · subst e
      rw [none]
      refine ⟨nofun, fun r => ?_⟩
      obtain ⟨d, h⟩ := (mixed_iff fo).mp r.1
      obtain ⟨i, rfl⟩ := index_of (fo.lt (h.below fo)).2 room
      exact absurd ((allMem i).mpr h) (none ▸ List.not_mem_nil)
  -- cells and flags as they were
  have unchanged (mixed : whole = true → Mixed (Above base) (Verdict base) p.val) (none : whole = false → same = [])
      (flags : List Bool) (lf : flags.length = removed.val.length)
      (hf : ∀ i : Std.Usize, flags[i.val]? = removed.val[i.val]?) : Merged whole base p.val cells.val flags := by
    refine finish _ _ (fun q x hx => ?_) rfl lf fun i => ?_
    · by_cases e : q = p.val
      · subst e; rw [hcell] at hx; cases hx
        rw [ite_eq_left rfl]
        refine ⟨rfl, rfl, nodup, fun d => (kidMem d).trans ?_⟩
        cases whole with
        | true => exact ⟨fun h => ⟨mixed rfl, h⟩, (·.2)⟩
        | false =>
          refine ⟨fun h => (turns_iff fo).mpr (.inl ⟨h, fun e => ?_⟩), fun h => ?_⟩
          · exact absurd ((sameMem d).mpr ⟨h, e⟩) (none rfl ▸ List.not_mem_nil)
          · rcases (turns_iff fo).mp h with h | ⟨c, par, e, _⟩
            · exact h.1
            · obtain ⟨i, rfl⟩ := index_of (fo.lt par.1).2 room
              exact absurd ((sameMem i).mpr ⟨par, e⟩) (none rfl ▸ List.not_mem_nil)
      · rw [ite_eq_right e]; exact hx
    · rw [hf, ite_eq_right]
      rintro ⟨par, j⟩
      cases whole with
      | true => exact j (mixed rfl)
      | false => exact absurd ((sameMem i).mpr ⟨par, j⟩) (none rfl ▸ List.not_mem_nil)
  unfold context.project_key_loop4.body
  simp only [positive, ite_true, sub, bind_ok, known here, Bool.false_eq_true, ite_false, known hcell, copied,
    alloc.vec.Vec.deref_eq, core.slice.Slice.iter, split]
  obtain ⟨emptySame, testSame, sameLaw⟩ : ∃ r, alloc.vec.Vec.is_empty sv = .ok r ∧ (r = true ↔ same = []) :=
    ⟨sv.val.isEmpty, by rw [alloc.vec.Vec.is_empty, alloc.vec.Vec.len_val]; cases sv.val <;> rfl, by rw [hs]; simp⟩
  simp only [testSame, bind_ok]
  cases emptySame with
  | true =>
    have none := sameLaw.mp rfl
    refine ⟨cells, removed, by simp, ?_⟩
    by_cases kids : cell.children.val = []
    · refine finish _ _ (fun q x hx => ?_) rfl rfl fun i => ?_
      · by_cases e : q = p.val
        · subst e; rw [hcell] at hx; cases hx
          rw [ite_eq_left rfl]
          refine ⟨rfl, rfl, nodup, fun d => ?_⟩
          rw [kids]
          refine ⟨nofun, fun r => ?_⟩
          obtain ⟨c, par, _⟩ := fo.toward r.below
          obtain ⟨i, rfl⟩ := index_of (fo.lt par.1).2 room
          exact absurd ((kidMem i).mpr par) (kids ▸ List.not_mem_nil)
        · rw [ite_eq_right e]; exact hx
      · rw [ite_eq_right]
        rintro ⟨par, _⟩
        exact absurd ((kidMem i).mpr par) (kids ▸ List.not_mem_nil)
    · obtain ⟨d, m⟩ := List.exists_mem_of_ne_nil _ kids
      have par := (kidMem d).mp m
      have ne : Verdict base d.val ≠ Verdict base p.val := fun e =>
        absurd ((sameMem d).mpr ⟨par, e⟩) (none ▸ List.not_mem_nil)
      exact unchanged (fun _ => ⟨_, par.1, ne⟩) (fun _ => none) _ rfl fun _ => rfl
  | false =>
    obtain ⟨flags, out, run, grown, lenF, setF⟩ := absorbed cells removed same dv
      (by rw [hd, ← List.length_append]; show all.length + 1 < _; omega)
      (fun c m => by rw [cellsLen]; exact (fo.lt ((sameMem c).mp m).1.1).2)
      (fun c m => by rw [flagsLen]; exact (fo.lt ((sameMem c).mp m).1.1).2)
      (fun c m g mg => by
        have rest := ((grand c (sameKid c m)).2 g).mp mg
        refine ⟨stays _ (fo.lt rest.below).2 fun q _ par => rest.stands fo par, fun mg' => ?_⟩
        have := fo.apart ((sameMem c).mp m).1 ((sameMem g).mp mg').1 (.inr rest.below) (.inl rfl)
        have := (fo.lt rest.below).1; omega)
    have grown : out.val = all := by rw [grown, hd]
    obtain ⟨gs, testP, lawP⟩ := profileTest profile .GrantShaped
    obtain ⟨⟨old, back⟩, mut_, got, set⟩ := total (vec_index_mut_spec cells p) (List.getElem?_eq_some_iff.mp hcell).1
    dsimp only at got set
    rw [hcell] at got; cases got
    have write (ok : whole = false ∨ (whole = true ∧ all = [])) :
        Merged whole base p.val (back { cell with children := out }).val flags.val := by
      refine finish _ _ (fun q x hx => ?_) (by rw [set]; simp) lenF fun i => ?_
      · rw [set] at hx
        by_cases e : q = p.val
        · subst e
          rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hcell).1] at hx; cases hx
          rw [ite_eq_left rfl]
          exact ⟨rfl, rfl, grown ▸ allNodup, fun d => by
            show d ∈ out.val ↔ _; rw [grown]; exact restEq d ok⟩
        · rw [List.getElem?_set_ne (Ne.symm e)] at hx
          rw [ite_eq_right e]; exact hx
      · rw [setF]
        have : i ∈ same ↔ Parent (Above base) p.val i.val ∧ Joins whole (Above base) (Verdict base) p.val i.val := by
          rw [sameMem]
          refine and_congr_right fun par => ?_
          rcases ok with rfl | ⟨rfl, none⟩
          · exact Iff.rfl
          · have pure_ : ¬ Mixed (Above base) (Verdict base) p.val := fun m => by
              obtain ⟨d, h⟩ := (mixed_iff fo).mp m
              obtain ⟨j, rfl⟩ := index_of (fo.lt (h.below fo)).2 room
              exact absurd ((allMem j).mpr h) (none ▸ List.not_mem_nil)
            exact ⟨fun _ => pure_, fun _ => Classical.byContradiction fun ne => pure_ ⟨_, par.1, ne⟩⟩
        simp only [this]
    have run' : context.project_key_loop4_loop1 ⟨sv.val⟩ cells removed dv = .ok (flags, out) := by rw [hs]; exact run
    simp only [Bool.false_eq_true, ite_false, run', bind_ok, testP]
    cases gs with
    | false =>
      have w : whole = false := by
        cases whole with
        | false => rfl
        | true => exact absurd (lawP.mpr (is.mp rfl)) (by simp)
      simp only [Bool.false_eq_true, ite_false, mut_, bind_ok]
      exact ⟨_, _, rfl, write (.inl w)⟩
    | true =>
      have w : whole = true := is.mpr (lawP.mp rfl)
      obtain ⟨emptyAll, testAll, allLaw⟩ : ∃ r, alloc.vec.Vec.is_empty out = .ok r ∧ (r = true ↔ all = []) :=
        ⟨out.val.isEmpty, by rw [alloc.vec.Vec.is_empty, alloc.vec.Vec.len_val]; cases out.val <;> rfl,
          by rw [grown]; simp⟩
      simp only [ite_true, testAll, bind_ok]
      cases emptyAll with
      | true =>
        simp only [ite_true, mut_, bind_ok]
        exact ⟨_, _, rfl, write (.inr ⟨w, allLaw.mp rfl⟩)⟩
      | false =>
        obtain ⟨flags', undo, lenF', setF'⟩ := restored flags same
          (fun c m => by rw [lenF, flagsLen]; exact (fo.lt ((sameMem c).mp m).1.1).2)
        have undo' : context.project_key_loop4_loop2 ⟨sv.val⟩ flags = .ok flags' := by rw [hs]; exact undo
        simp only [Bool.false_eq_true, ite_false, undo', bind_ok]
        refine ⟨_, _, rfl, unchanged (fun _ => ?_) (fun e => by rw [w] at e; cases e) _ (lenF'.trans lenF) fun i => ?_⟩
        · have ne : all ≠ [] := fun e => by have := allLaw.mpr e; cases this
          obtain ⟨d, m⟩ := List.exists_mem_of_ne_nil _ ne
          subst w
          exact (mixed_iff fo).mpr ⟨_, (allMem d).mp m⟩
        · rw [setF', setF]
          by_cases m : i ∈ same
          · simp only [m, ite_true]; exact (kidStays i (sameKid i m)).symm
          · simp only [m, ite_false]

/-- **Merging is exact in both profiles.** -/
theorem merged (fo : Forest base.length (Above base)) (room : 2 * base.length + 2 < UScalarTy.Usize.size)
    (profile : context.Profile) (is : whole = true ↔ profile = .GrantShaped)
    (cells : alloc.vec.Vec context.Cell) (removed : alloc.vec.Vec Bool)
    (fill : Filled base (Parent (Above base)) cells.val)
    (fresh : removed.val = List.replicate cells.val.length false) :
    ∃ cells' removed', context.project_key_loop4 profile cells removed cells.len = .ok (cells', removed') ∧
      Merged whole base 0 cells'.val removed'.val := by
  have walk : ⦃⌜True⌝⦄ context.project_key_loop4 profile cells removed cells.len
      ⦃⇓ r => ⌜Merged whole base 0 r.1.val r.2.val⌝⦄ := by
    refine loop_total (σ := alloc.vec.Vec context.Cell × alloc.vec.Vec Bool × Std.Usize)
      (fun s => s.2.2.val ≤ base.length ∧ Merged whole base s.2.2.val s.1.val s.2.1.val)
      (fun s => s.2.2.val)
      (fun r : alloc.vec.Vec context.Cell × alloc.vec.Vec Bool => Merged whole base 0 r.1.val r.2.val) ?_ _
      ⟨?_, ?_⟩ ?_
    · rintro ⟨cells, removed, p⟩ ⟨le, inv⟩
      dsimp only at le inv ⊢
      refine total_iff.mpr fun _ => ?_
      by_cases pos : 0 < p.val
      · obtain ⟨q, hq⟩ : ∃ q : Std.Usize, p.val = q.val + 1 := ⟨⟨p.val - 1, by have := p.bound; omega⟩, by
          show p.val = p.val - 1 + 1; omega⟩
        obtain ⟨c', r', run, inv'⟩ := step fo (by omega) profile is cells removed p q hq (by omega) inv
        exact ⟨_, run, ⟨by show q.val ≤ base.length; omega, inv'⟩, by show q.val < p.val; omega⟩
      · have no : ¬ p > (⟨0, by decide⟩ : Std.Usize) := pos
        have zero : p.val = 0 := by omega
        unfold context.project_key_loop4.body
        simp only [no, ite_false]
        exact ⟨_, rfl, zero ▸ inv⟩
    · show cells.len.val ≤ _; rw [cells.len_val, fill.1]
    · show Merged whole base cells.len.val cells.val removed.val
      rw [cells.len_val, fill.1]
      refine ⟨⟨fill.1, fun q c h => ?_⟩, by rw [fresh, List.length_replicate, fill.1], fun c r h => ?_⟩
      · obtain ⟨b, hb, n1, k1, nd, law⟩ := fill.2 q c h
        have := (List.getElem?_eq_some_iff.mp hb).1
        exact ⟨b, hb, n1, k1, nd, fun d => by
          beta_reduce; rw [ite_eq_right (by omega)]; exact law d⟩
      · rw [fresh, List.getElem?_replicate] at h
        split at h <;> cases h
        refine ⟨nofun, fun ⟨q, l, par, _⟩ => ?_⟩
        have := fo.lt par.1; omega
    · simp only [LoopBound.steps]; rw [cells.len_val, fill.1]; omega
  obtain ⟨⟨c, r⟩, run, law⟩ := total walk trivial
  exact ⟨c, r, run, law⟩
end

end AuthzProof.ProjectionMerge
