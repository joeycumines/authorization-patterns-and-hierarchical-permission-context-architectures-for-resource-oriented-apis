module
public import AuthzProof.NameTables

/-! One order puts every file after the files it imports.

    Files are known by position here. A file waits until all it imports is in
    the order. What never gets a place imports itself, directly or through
    others, so the order is complete exactly if no import is circular. -/

@[expose] public section
open Aeneas.Bounded authz authz.descriptor
open core.slice.iter (Iter)
open alloc.vec (Vec)
namespace AuthzProof.ImportOrder

/-- The positions in one list of a list of lists. -/
def row (v : List (Vec Std.Usize)) (f : Nat) : List Nat := (v[f]?.map fun u => u.val.map (·.val)).getD []

/-- The number at one position. -/
def entry (v : List Std.Usize) (f : Nat) : Nat := (v[f]?.map (·.val)).getD 0

/-- A file has a place in some order: all it imports has one. -/
inductive Settles (imports : Nat → List Nat) (n : Nat) : Nat → Prop
  | file {f} : f < n → (∀ j ∈ imports f, Settles imports n j) → Settles imports n f

/-- Each file comes after all it imports. -/
inductive Ordered (imports : Nat → List Nat) : List Nat → Prop
  | nil : Ordered imports []
  | next {order f} : Ordered imports order → (∀ j ∈ imports f, j ∈ order) → Ordered imports (order ++ [f])

theorem Ordered.before {imports order} (h : Ordered imports order) {a f b} (e : order = a ++ f :: b) : ∀ j ∈ imports f, j ∈ a := by
  induction h generalizing a f b with
  | nil => simp at e
  | @next order g _ all ih =>
    rcases List.eq_nil_or_concat b with rfl | ⟨b, x, rfl⟩
    · obtain ⟨same, last⟩ := List.append_inj' e rfl
      cases last; exact same ▸ all
    · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at e
      exact ih (List.append_inj' e rfl).1

/-! ## Loops that cannot fail -/

variable {α σ γ : Type}

theorem over {body : Iter α × σ → Result (ControlFlow (Iter α × σ) σ)} (Inv : List α → σ → Prop)
    (last : ∀ s, Inv [] s → body (⟨[]⟩, s) = .ok (.done s))
    (turn : ∀ x xs s, Inv (x :: xs) s → ∃ s', body (⟨x :: xs⟩, s) = .ok (.cont (⟨xs⟩, s')) ∧ Inv xs s')
    (xs : List α) (s : σ) (inv : Inv xs s) : ∃ s', loop body (⟨xs⟩, s) = .ok s' ∧ Inv [] s' := by
  change ∃ s', iterate body (xs.length + 1) (⟨xs⟩, s) = .ok s' ∧ _
  induction xs generalizing s with
  | nil => exact ⟨s, by simp [iterate, last s inv], inv⟩
  | cons x xs ih =>
    obtain ⟨s', e, inv'⟩ := turn x xs s inv
    rw [List.length_cons, iterate, e]; exact ih s' inv'

/-- A loop that counts up and stops before it passes `n`. -/
theorem counted {body : σ × Std.Usize → Result (ControlFlow (σ × Std.Usize) γ)} (n : Nat) (small : n < UScalarTy.Usize.size)
    (Inv : σ → Nat → Prop) (post : γ → Prop)
    (step : ∀ s (i : Std.Usize), Inv s i.val → i.val ≤ n ∧ ((∃ r, body (s, i) = .ok (.done r) ∧ post r) ∨
      ∃ s' j, body (s, i) = .ok (.cont (s', j)) ∧ j.val = i.val + 1 ∧ Inv s' j.val))
    (s : σ) (i : Std.Usize) (inv : Inv s i.val) : ∃ r, loop body (s, i) = .ok r ∧ post r := by
  change ∃ r, iterate body (UScalarTy.Usize.size - i.val) (s, i) = .ok r ∧ post r
  suffices aux : ∀ k s (i : Std.Usize), n - i.val < k → Inv s i.val → ∃ r, iterate body k (s, i) = .ok r ∧ post r from
    aux _ s i (by have := (step s i inv).1; omega) inv
  intro k
  induction k with
  | zero => intro _ _ lt; omega
  | succ k ih =>
    intro s i lt inv
    obtain ⟨le, ⟨r, e, p⟩ | ⟨s', j, e, jv, inv'⟩⟩ := step s i inv
    · exact ⟨r, by simp [iterate, e], p⟩
    · have := (step s' j inv').1
      rw [iterate, e]; exact ih s' j (by omega) inv'

theorem next_of_lt {i : Std.Usize} {n : Nat} (lt : i.val < n) (small : n < UScalarTy.Usize.size) :
    ∃ j : Std.Usize, (i + (⟨1, by decide⟩ : Std.Usize) : Result Std.Usize) = .ok j ∧ j.val = i.val + 1 :=
  ⟨_, UScalar.add_of_lt i ⟨1, by decide⟩ (by dsimp only; omega), rfl⟩

/-! ## Changing one place -/

theorem row_set (v : Vec (Vec Std.Usize)) (i : Std.Usize) (lt : i.val < v.val.length) (u : Vec Std.Usize) (j : Nat) :
    row (Slice.set v i u).val j = if j = i.val then u.val.map (·.val) else row v.val j := by
  simp only [row, Slice.set_val, List.getElem?_set]
  by_cases e : j = i.val
  · subst e; simp [lt]
  · simp [e, Ne.symm e]

theorem entry_set (v : Vec Std.Usize) (i : Std.Usize) (lt : i.val < v.val.length) (x : Std.Usize) (j : Nat) :
    entry (Slice.set v i x).val j = if j = i.val then x.val else entry v.val j := by
  simp only [entry, Slice.set_val, List.getElem?_set]
  by_cases e : j = i.val
  · subst e; simp [lt]
  · simp [e, Ne.symm e]

theorem row_at {v : List (Vec Std.Usize)} {i : Nat} (lt : i < v.length) : row v i = v[i].val.map (·.val) := by
  simp [row, List.getElem?_eq_getElem lt]
theorem entry_at {v : List Std.Usize} {i : Nat} (lt : i < v.length) : entry v i = v[i].val := by
  simp [entry, List.getElem?_eq_getElem lt]

/-! ## Who imports a file -/

theorem add_importer_row (users : Vec (Vec Std.Usize)) (imports : Slice Std.Usize) (file : Std.Usize)
    (inside : ∀ x ∈ imports.val, x.val < users.val.length)
    (room : ∀ j, (row users.val j).length + imports.val.length < UScalarTy.Usize.size) :
    ∃ users', schema.imports.add_importer users imports file = .ok users' ∧ users'.val.length = users.val.length ∧
      ∀ j, row users'.val j = row users.val j ++ List.replicate ((imports.val.map (·.val)).count j) file.val := by
  refine (over (body := fun x => schema.imports.add_importer_loop.body file x.1 x.2)
    (fun xs u => u.val.length = users.val.length ∧ (∀ x ∈ xs, x.val < users.val.length) ∧
      ∀ j, row u.val j ++ List.replicate ((xs.map (·.val)).count j) file.val =
        row users.val j ++ List.replicate ((imports.val.map (·.val)).count j) file.val)
    (fun _ _ => rfl) (fun x xs u ⟨len, within, same⟩ => ?turn) imports.val users ⟨rfl, inside, fun _ => rfl⟩).elim
    fun u ⟨run, len, _, same⟩ => ?done
  case done => exact ⟨u, run, len, fun j => by simpa using same j⟩
  have lt : x.val < u.val.length := len ▸ within x (by simp)
  have fits : u.val[x.val].val.length + 1 < UScalarTy.Usize.size := by
    have e := congrArg List.length (same x.val)
    simp only [row_at lt, List.map_cons, List.count_cons_self, List.length_append, List.length_map, List.length_replicate] at e
    have := room x.val
    have := List.count_le_length (a := x.val) (l := imports.val.map (·.val))
    rw [List.length_map] at this
    omega
  refine ⟨Slice.set u x ⟨u.val[x.val].val ++ [file], by simpa using fits⟩, ?_, by simpa using len, fun y m => within y (by simp [m]), fun j => ?_⟩
  · unfold schema.imports.add_importer_loop.body
    refine (bind_ok ..).trans ?_
    dsimp only
    rw [alloc.vec.Vec.index_mut_usize_eq, Slice.index_mut_usize_of_lt _ _ (by simpa using lt), bind_ok]
    exact congrArg (· >>= _) (alloc.vec.Vec.push_of_lt _ file fits)
  · rw [row_set u x lt, ← same j]
    by_cases e : j = x.val
    · subst e
      simp [row_at lt, List.replicate_succ]
    · simp [e, Ne.symm e]

/-- Every file is listed with each import, once for every time it imports it. -/
theorem importers_row (imports : Slice (Vec Std.Usize)) (most : Nat)
    (inside : ∀ f, ∀ j ∈ row imports.val f, j < imports.val.length)
    (few : ∀ f, (row imports.val f).length ≤ most) (room : (imports.val.length + 1) * most < UScalarTy.Usize.size) :
    ∃ users, schema.imports.importers imports = .ok users ∧ users.val.length = imports.val.length ∧
      ∀ j f, (row users.val j).count f = (row imports.val f).count j := by
  have none (l : List (Vec Std.Usize)) (h : ∀ v ∈ l, v.val = []) (j) : row l j = [] := by
    unfold row
    cases e : l[j]? with
    | none => rfl
    | some v => simp [h v (List.mem_of_getElem? e)]
  obtain ⟨empty, run0, len0, all0⟩ := over (body := fun x => schema.imports.importers_loop0.body x.1 x.2)
    (fun xs u => u.val.length + xs.length = imports.val.length ∧ ∀ v ∈ u.val, v.val = []) (fun _ _ => rfl)
    (fun x xs u ⟨len, all⟩ => by
      simp only [List.length_cons] at len
      have := imports.bound
      refine ⟨⟨u.val ++ [Vec.new _], by simp; omega⟩, ?_, by simp; omega, fun v m => ?_⟩
      · unfold schema.imports.importers_loop0.body
        refine (bind_ok ..).trans ?_
        dsimp only
        rw [alloc.vec.Vec.push_of_lt _ _ (by omega)]; rfl
      · rcases List.mem_append.mp m with m | m
        · exact all v m
        · rw [List.mem_singleton.mp m]; rfl) imports.val (Vec.new _) ⟨by simp, by simp⟩
  have run0 : schema.imports.importers_loop0 ⟨imports.val⟩ (Vec.new _) = .ok empty := run0
  refine (counted (body := fun x => schema.imports.importers_loop1.body imports x.1 x.2)
    imports.val.length imports.bound
    (fun u i => i ≤ imports.val.length ∧ u.val.length = imports.val.length ∧ (∀ j, (row u.val j).length ≤ i * most) ∧
      ∀ j f, (row u.val j).count f = if f < i then (row imports.val f).count j else 0)
    (fun u => u.val.length = imports.val.length ∧ ∀ j f, (row u.val j).count f = (row imports.val f).count j)
    (fun u i ⟨le, len, lens, same⟩ => ⟨le, ?turn⟩) empty ⟨0, by decide⟩
    ⟨Nat.zero_le _, by simpa using len0, by simp [none _ all0], by simp [none _ all0]⟩).elim fun users ⟨run1, len, same⟩ => ?done
  case done =>
    have run1 : schema.imports.importers_loop1 imports empty ⟨0, by decide⟩ = .ok users := run1
    refine ⟨users, ?_, len, same⟩
    unfold schema.imports.importers
    refine (bind_ok ..).trans ?_
    rw [run0, bind_ok, run1]
  case turn =>
    by_cases lt : i.val < imports.val.length
    · right
      have grows : (i.val + 1) * most ≤ (imports.val.length + 1) * most := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at grows
      have mine := few i.val
      obtain ⟨u', run, len', rows⟩ := add_importer_row u (alloc.vec.Vec.deref imports.val[i.val]) i
        (fun x m => len ▸ inside i.val _ (by rw [row_at lt]; exact List.mem_map.mpr ⟨x, m, rfl⟩))
        (fun j => by have := lens j; rw [row_at lt, List.length_map] at mine; simp; omega)
      obtain ⟨k, sum, kv⟩ := next_of_lt lt imports.bound
      refine ⟨u', k, ?_, kv, by omega, len'.trans len, fun j => ?_, fun j f => ?_⟩
      · unfold schema.imports.importers_loop1.body
        dsimp only
        rw [ite_eq_left (Table.below.mpr lt), Slice.index_usize_of_lt _ _ lt, bind_ok, run, bind_ok, sum]; rfl
      · have := lens j
        have := List.count_le_length (a := j) (l := row imports.val i.val)
        rw [rows, List.length_append, List.length_replicate, kv, Nat.succ_mul]
        rw [row_at lt] at this mine
        simp only [alloc.vec.Vec.deref_eq] at *
        omega
      · rw [rows, List.count_append, same, List.count_replicate, kv]
        by_cases e : f = i.val
        · subst e; simp [row_at lt]
        · have : (i.val == f) = false := by simpa using Ne.symm e
          simp only [this, Bool.false_eq_true, ite_false, Nat.add_zero]
          simp only [show (f < i.val + 1) = (f < i.val) from propext ⟨fun h => by omega, fun h => by omega⟩]
    · left
      refine ⟨u, ?_, len, fun j f => ?_⟩
      · unfold schema.imports.importers_loop1.body
        dsimp only
        rw [ite_eq_right (fun h => lt (Table.below.mp h))]
      · rw [same]
        by_cases h : f < i.val
        · simp [h]
        · have : row imports.val f = [] := by simp [row, List.getElem?_eq_none (show imports.val.length ≤ f by omega)]
          simp [h, this]

/-! ## The queue -/

/-- The positions in a list. -/
abbrev places (v : Vec Std.Usize) : List Nat := v.val.map (·.val)

/-- Files whose imports are all in the order are in it too, and every other file knows how many are missing. The files in `us` are
yet to hear that one of their imports has its place. -/
structure Waits (imports : Nat → List Nat) (n : Nat) (done us : List Nat) (q : schema.imports.Queue) : Prop where
  size : q.waiting.val.length = n
  left : ∀ f < n, entry q.waiting.val f = (imports f).countP (fun j => decide (j ∉ done)) + us.count f
  once : (places q.order).Nodup
  ready : ∀ f, f ∈ places q.order ↔ f < n ∧ entry q.waiting.val f = 0
  ordered : Ordered imports (places q.order)
  placed : ∀ j ∈ done, j ∈ places q.order

theorem below_length {l : List Nat} {n : Nat} (once : l.Nodup) (inside : ∀ x ∈ l, x < n) : l.length ≤ n := by
  induction n generalizing l with
  | zero => cases l with
    | nil => simp
    | cons x _ => exact absurd (inside x (by simp)) (Nat.not_lt_zero _)
  | succ n ih =>
    have := ih (l := l.erase n) (once.erase n) fun x m => by
      have ne := (once.mem_erase_iff.mp m).1
      have := inside x (List.mem_of_mem_erase m); omega
    have := List.length_erase_le (a := n) (l := l)
    by_cases h : n ∈ l
    · have := List.length_erase_of_mem h; have := List.length_pos_of_mem h; omega
    · rw [List.erase_of_not_mem h] at *; omega

theorem Waits.short {imports n done us q} (h : Waits imports n done us q) : q.order.val.length ≤ n := by
  have := below_length h.once fun x m => ((h.ready x).mp m).1
  simpa using this

theorem release_waits {imports : Nat → List Nat} {n : Nat} {done : List Nat} (q : schema.imports.Queue) (users : Slice Std.Usize)
    (small : n < UScalarTy.Usize.size) (inside : ∀ x ∈ users.val, x.val < n) (h : Waits imports n done (users.val.map (·.val)) q) :
    ∃ q', schema.imports.Queue.release q users = .ok q' ∧ Waits imports n done [] q' ∧ ∃ more, q'.order.val = q.order.val ++ more := by
  refine (over (body := fun x => schema.imports.Queue.release_loop.body x.1 x.2)
    (fun xs r => (∀ x ∈ xs, x.val < n) ∧ Waits imports n done (xs.map (·.val)) r ∧ ∃ more, r.order.val = q.order.val ++ more)
    (fun _ _ => rfl) (fun x xs r ⟨within, w, more, grown⟩ => ?turn) users.val q ⟨inside, h, [], by simp⟩).elim
    fun r ⟨run, _, w, more⟩ => ⟨r, run, w, more⟩
  have lt : x.val < r.waiting.val.length := w.size ▸ within x (by simp)
  have here := w.left x.val (within x (by simp))
  rw [List.map_cons, List.count_cons_self] at here
  have some_ : 1 ≤ r.waiting.val[x.val].val := by rw [← entry_at lt]; omega
  obtain ⟨less, sub, lessv⟩ : ∃ d : Std.Usize, (r.waiting.val[x.val] - (⟨1, by decide⟩ : Std.Usize) : Result Std.Usize) = .ok d ∧
      d.val = r.waiting.val[x.val].val - 1 := ⟨_, UScalar.sub_of_le _ _ some_, rfl⟩
  let waiting : Vec Std.Usize := Slice.set r.waiting x less
  have now : ∀ f, entry waiting.val f = if f = x.val then less.val else entry r.waiting.val f := entry_set r.waiting x lt less
  have size : waiting.val.length = n := by simpa [waiting] using w.size
  have left : ∀ f < n, entry waiting.val f = (imports f).countP (fun j => decide (j ∉ done)) + (xs.map (·.val)).count f := by
    intro f hf
    have := w.left f hf
    rw [now]
    by_cases e : f = x.val
    · subst e; rw [ite_eq_left rfl, lessv, ← entry_at lt]; omega
    · rw [ite_eq_right e, this, List.map_cons, List.count_cons_of_ne (Ne.symm e)]
  have absent : x.val ∉ places r.order := fun m => by have := ((w.ready _).mp m).2; omega
  have within' : ∀ y ∈ xs, y.val < n := fun y m => within y (by simp [m])
  have start : ∀ k : Result (ControlFlow (Iter Std.Usize × schema.imports.Queue) schema.imports.Queue),
      (do let i2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) waiting x
          if i2 = (⟨0, by decide⟩ : Std.Usize) then do
            let v1 ← alloc.vec.Vec.push r.order x
            .ok (.cont (⟨xs⟩, { waiting := waiting, order := v1 }))
          else .ok (.cont (⟨xs⟩, { r with waiting := waiting }))) = k →
      schema.imports.Queue.release_loop.body ⟨x :: xs⟩ r = k := by
    intro k hk
    unfold schema.imports.Queue.release_loop.body
    refine (bind_ok ..).trans ?_
    dsimp only
    rw [alloc.vec.Vec.index_mut_usize_eq, Slice.index_mut_usize_of_lt _ _ (by simpa using lt), bind_ok]
    exact (congrArg (· >>= _) sub).trans hk
  have read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) waiting x = .ok less := by
    refine NameTables.taken ?_
    simp [waiting, Slice.set_val, lt]
  by_cases zero : less.val = 0
  · have fits : r.order.val.length + 1 < UScalarTy.Usize.size := by
      have := below_length (l := places r.order ++ [x.val]) (n := n) (by
        rw [List.nodup_append]; exact ⟨w.once, by simp, fun a ha b hb => by simp at hb; subst hb; exact fun e => absent (e ▸ ha)⟩)
        (fun y m => by
          rcases List.mem_append.mp m with m | m
          · exact ((w.ready y).mp m).1
          · rw [List.mem_singleton.mp m]; exact within x (by simp))
      simp at this; omega
    let order : Vec Std.Usize := ⟨r.order.val ++ [x], by simpa using fits⟩
    have shape : places order = places r.order ++ [x.val] := by simp [places, order]
    refine ⟨⟨waiting, order⟩, start _ ?_, within', ⟨size, left, ?_, fun f => ?_, ?_, fun j m => ?_⟩, more ++ [x], by simp [order, grown]⟩
    · rw [read, bind_ok, ite_eq_left (UScalar.val_inj zero), alloc.vec.Vec.push_of_lt _ _ fits]; rfl
    · dsimp only; rw [shape, List.nodup_append]
      exact ⟨w.once, by simp, fun a ha b hb => by simp at hb; subst hb; exact fun e => absent (e ▸ ha)⟩
    · dsimp only
      rw [shape, List.mem_append, List.mem_singleton, w.ready, now]
      by_cases e : f = x.val
      · subst e; simp [zero, within x (by simp)]
      · simp [e]
    · dsimp only; rw [shape]
      refine .next w.ordered fun j m => w.placed j ?_
      have := left x.val (within x (by simp))
      rw [now, ite_eq_left rfl, zero] at this
      have := List.countP_eq_zero.mp (show (imports x.val).countP (fun j => decide (j ∉ done)) = 0 by omega) j m
      simpa using this
    · dsimp only; rw [shape]; exact List.mem_append_left _ (w.placed j m)
  · refine ⟨⟨waiting, r.order⟩, start _ ?_, within', ⟨size, left, w.once, fun f => ?_, w.ordered, w.placed⟩, more, grown⟩
    · rw [read, bind_ok, ite_eq_right (fun e => zero (congrArg UScalar.val e))]
    · dsimp only
      rw [now]
      by_cases e : f = x.val
      · subst e; simp [zero, absent]
      · rw [ite_eq_right e]; exact w.ready f

/-! ## The order -/

theorem crossed {done : List Nat} {p : Nat} (new : p ∉ done) (l : List Nat) :
    l.countP (fun j => decide (j ∉ done)) = l.countP (fun j => decide (j ∉ done ++ [p])) + l.count p := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.countP_cons, List.countP_cons, List.count_cons, ih]
    by_cases e : x = p
    · subst e; simp [new]; omega
    · simp [e]; omega

theorem arrange_loop0_waits (imports : Slice (Vec Std.Usize)) :
    ∃ q, schema.imports.arrange_loop0 imports { waiting := .new _, order := .new _ } ⟨0, by decide⟩ = .ok q ∧
      Waits (row imports.val) imports.val.length [] [] q := by
  refine counted (body := fun x => schema.imports.arrange_loop0.body imports x.1 x.2) imports.val.length imports.bound
    (fun q i => i ≤ imports.val.length ∧ Waits (row imports.val) i [] [] q) _ (fun q i ⟨le, w⟩ => ⟨le, ?_⟩) _ ⟨0, by decide⟩
    ⟨Nat.zero_le _, rfl, nofun, .nil, by simp, .nil, nofun⟩
  by_cases lt : i.val < imports.val.length
  · right
    obtain ⟨k, sum, kv⟩ := next_of_lt lt imports.bound
    let count := alloc.vec.Vec.len imports.val[i.val]
    have fits : q.waiting.val.length + 1 < UScalarTy.Usize.size := by have := w.size; have := imports.bound; omega
    let waiting : Vec Std.Usize := ⟨q.waiting.val ++ [count], by simpa using fits⟩
    have now : ∀ f, entry waiting.val f = if f = i.val then count.val else entry q.waiting.val f := fun f => by
      simp only [entry, waiting]
      rcases Nat.lt_trichotomy f i.val with h | h | h
      · rw [List.getElem?_append_left (by rw [w.size]; exact h), ite_eq_right (by omega)]
      · subst h; rw [List.getElem?_append_right (by rw [w.size]; exact Nat.le_refl _), w.size]; simp
      · rw [ite_eq_right (by omega), List.getElem?_eq_none (by simp [w.size]; omega), List.getElem?_eq_none (by rw [w.size]; omega)]
    have size : waiting.val.length = k.val := by simp [waiting, w.size, kv]
    have left : ∀ f < k.val, entry waiting.val f = (row imports.val f).countP (fun j => decide (j ∉ [])) + [].count f := by
      intro f hf
      rw [now]
      by_cases e : f = i.val
      · subst e; simp [row_at lt, count]
      · rw [ite_eq_right e]; exact w.left f (by omega)
    have absent : i.val ∉ places q.order := fun m => by have := ((w.ready _).mp m).1; omega
    have start : schema.imports.arrange_loop0.body imports q i = (do
        let q ← schema.imports.Queue.add q i count
        let file1 ← i + (⟨1, by decide⟩ : Std.Usize)
        .ok (.cont (q, file1))) := by
      unfold schema.imports.arrange_loop0.body
      dsimp only
      rw [ite_eq_left (Table.below.mpr lt), Slice.index_usize_of_lt _ _ lt, bind_ok]
    by_cases zero : count.val = 0
    · have fits' : q.order.val.length + 1 < UScalarTy.Usize.size := by have := w.short; have := imports.bound; omega
      let order : Vec Std.Usize := ⟨q.order.val ++ [i], by simpa using fits'⟩
      have shape : places order = places q.order ++ [i.val] := by simp [places, order]
      refine ⟨⟨waiting, order⟩, k, ?_, kv, by omega, size, left, ?_, fun f => ?_, ?_, nofun⟩
      · dsimp only
        rw [start]
        unfold schema.imports.Queue.add
        rw [alloc.vec.Vec.push_of_lt _ _ fits, bind_ok, ite_eq_left (UScalar.val_inj zero), alloc.vec.Vec.push_of_lt _ _ fits', bind_ok,
          bind_ok, sum]; rfl
      · dsimp only; rw [shape, List.nodup_append]
        exact ⟨w.once, by simp, fun a ha b hb => by simp at hb; subst hb; exact fun e => absent (e ▸ ha)⟩
      · dsimp only
        rw [shape, List.mem_append, List.mem_singleton, w.ready, now, kv]
        by_cases e : f = i.val
        · subst e; simp [zero]
        · simp only [e, or_false, ite_false]
          exact ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨by omega, h.2⟩⟩
      · dsimp only; rw [shape]
        refine .next w.ordered fun j m => ?_
        rw [row_at lt, List.eq_nil_of_length_eq_zero (l := imports.val[i.val].val) (by simpa [count] using zero)] at m
        cases m
    · refine ⟨⟨waiting, q.order⟩, k, ?_, kv, by omega, size, left, w.once, fun f => ?_, w.ordered, nofun⟩
      · dsimp only
        rw [start]
        unfold schema.imports.Queue.add
        rw [alloc.vec.Vec.push_of_lt _ _ fits, bind_ok, ite_eq_right (fun e => zero (congrArg UScalar.val e)), bind_ok, sum]; rfl
      · dsimp only
        rw [now, kv]
        by_cases e : f = i.val
        · subst e; simp [zero, absent]
        · rw [ite_eq_right e, w.ready]
          exact ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨by omega, h.2⟩⟩
  · left
    refine ⟨q, ?_, (show i.val = imports.val.length by omega) ▸ w⟩
    unfold schema.imports.arrange_loop0.body
    dsimp only
    rw [ite_eq_right (fun h => lt (Table.below.mp h))]

/-- The order holds each file that can have a place once, after all it imports. -/
theorem arrange_exact (imports : Slice (Vec Std.Usize)) (most : Nat)
    (inside : ∀ f, ∀ j ∈ row imports.val f, j < imports.val.length)
    (few : ∀ f, (row imports.val f).length ≤ most) (room : (imports.val.length + 1) * most < UScalarTy.Usize.size) :
    ∃ order, schema.imports.arrange imports = .ok order ∧ (places order).Nodup ∧ Ordered (row imports.val) (places order) ∧
      ∀ f, f ∈ places order ↔ Settles (row imports.val) imports.val.length f := by
  obtain ⟨users, run, len, listed⟩ := importers_row imports most inside few room
  obtain ⟨q, run0, w⟩ := arrange_loop0_waits imports
  refine (counted (body := fun x => schema.imports.arrange_loop1.body users x.1 x.2) imports.val.length imports.bound
    (fun q k => k ≤ q.order.val.length ∧ Waits (row imports.val) imports.val.length ((places q.order).take k) [] q)
    (fun order => ∃ q : schema.imports.Queue, q.order = order ∧ Waits (row imports.val) imports.val.length (places order) [] q)
    (fun q k ⟨le, w⟩ => ⟨Nat.le_trans le w.short, ?turn⟩) q ⟨0, by decide⟩ ⟨Nat.zero_le _, by simpa using w⟩).elim
    fun order ⟨run1, q, same, w⟩ => ?done
  case done =>
    subst same
    have run1 : schema.imports.arrange_loop1 users _ ⟨0, by decide⟩ = .ok q.order := run1
    refine ⟨q.order, by unfold schema.imports.arrange; rw [run, bind_ok, run0, bind_ok, run1], w.once, w.ordered, fun f => ⟨fun m => ?_, fun s => ?_⟩⟩
    · have all : ∀ {l}, Ordered (row imports.val) l → (∀ f ∈ l, f < imports.val.length) → ∀ f ∈ l, Settles (row imports.val) imports.val.length f := by
        intro l h
        induction h with
        | nil => exact fun _ => nofun
        | next _ before ih =>
          intro inside f m
          have ih := ih fun f m => inside f (List.mem_append_left _ m)
          rcases List.mem_append.mp m with m | m
          · exact ih f m
          · rw [List.mem_singleton.mp m] at *
            exact .file (inside _ (by simp)) fun j m => ih j (before j m)
      exact all w.ordered (fun f m => ((w.ready f).mp m).1) f m
    · induction s with
      | @file f lt _ ih =>
        refine (w.ready f).mpr ⟨lt, ?_⟩
        rw [w.left f lt, List.count_nil, Nat.add_zero]
        exact List.countP_eq_zero.mpr fun j m => by simpa using ih j m
  case turn =>
    by_cases lt : k.val < q.order.val.length
    · right
      have most_ := w.short
      obtain ⟨k', sum, kv⟩ := next_of_lt (Nat.lt_of_lt_of_le lt most_) imports.bound
      let p := q.order.val[k.val]
      have cut : (places q.order).take (k.val + 1) = (places q.order).take k.val ++ [p.val] := by
        rw [List.take_succ_eq_append_getElem (by simpa using lt)]; simp [p]
      have pin : p.val ∈ places q.order := List.mem_map.mpr ⟨p, List.getElem_mem lt, rfl⟩
      have plt : p.val < users.val.length := len ▸ ((w.ready _).mp pin).1
      have new : p.val ∉ (places q.order).take k.val := by
        intro m
        have nd := w.once
        rw [← List.take_append_drop (k.val + 1) (places q.order), cut, List.append_assoc] at nd
        exact (List.nodup_append.mp nd).2.2 _ m _ (by simp) rfl
      refine (release_waits (imports := row imports.val) (n := imports.val.length)
        (done := (places q.order).take k.val ++ [p.val]) q (alloc.vec.Vec.deref users.val[p.val]) imports.bound (fun x m => ?within)
        ⟨w.size, fun f hf => ?left, w.once, w.ready, w.ordered, fun j m => ?placed⟩).elim fun q' ⟨run', w', more, grown⟩ => ?on
      case on =>
        have grown' : places q'.order = places q.order ++ more.map (·.val) := by simp [places, grown]
        refine ⟨q', k', ?_, kv, by rw [kv, grown, List.length_append]; omega, ?_⟩
        · unfold schema.imports.arrange_loop1.body
          dsimp only
          rw [ite_eq_left (show k < alloc.vec.Vec.len q.order from Table.below.mpr lt), NameTables.taken (List.getElem?_eq_getElem lt), bind_ok,
            NameTables.taken (List.getElem?_eq_getElem plt), bind_ok, run', bind_ok, sum]; rfl
        · rw [kv, grown', List.take_append_of_le_length (by rw [List.length_map]; exact lt), cut]; exact w'
      case within =>
        have mem : x.val ∈ row users.val p.val := by rw [row_at plt]; exact List.mem_map.mpr ⟨x, m, rfl⟩
        have := List.count_pos_iff.mpr mem
        rw [listed] at this
        by_cases h : x.val < imports.val.length
        · exact h
        · rw [row, List.getElem?_eq_none (by omega)] at this; simp at this
      case left =>
        rw [w.left f hf, crossed new, List.count_nil, Nat.add_zero]
        have := listed p.val f
        rw [row_at plt] at this
        rw [← this]; rfl
      case placed =>
        rcases List.mem_append.mp m with m | m
        · exact List.mem_of_mem_take m
        · rw [List.mem_singleton.mp m]; exact pin
    · left
      refine ⟨q.order, ?_, q, rfl, ?_⟩
      · unfold schema.imports.arrange_loop1.body
        dsimp only
        rw [ite_eq_right (show ¬ k < alloc.vec.Vec.len q.order from fun h => lt (Table.below.mp h))]
      · rwa [List.take_of_length_le (by simp; omega)] at w

end AuthzProof.ImportOrder
