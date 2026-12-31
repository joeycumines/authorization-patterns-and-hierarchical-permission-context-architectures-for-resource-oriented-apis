module
public import AuthzProof.NameTables

/-! The keys of a table in byte order.

    A walk that takes the zero side of every fork first meets the keys in the
    order of the first bit where they differ. That order depends on what the
    keys spell, not on when they arrived. -/

@[expose] public section
open Aeneas.Bounded authz.descriptor.schema
namespace AuthzProof.Table

/-- `a` has a zero at the first bit where the two differ. -/
def Before (a b : Bytes) : Prop := ∃ n, Agree a b n ∧ bit a n = false ∧ bit b n = true

theorem Before.asymm {a b : Bytes} (h : Before a b) (g : Before b a) : False := by
  obtain ⟨n, same, zero, one⟩ := h
  obtain ⟨m, same', zero', one'⟩ := g
  rcases Nat.lt_trichotomy n m with less | rfl | less
  · have := same' n less; rw [zero, one] at this; cases this
  · rw [zero] at one'; cases one'
  · have := same m less; rw [zero', one'] at this; cases this

/-- Two lists of the same keys in this order are one list. -/
theorem ordered_unique {xs ys : List Bytes} (perm : xs.Perm ys) (hx : xs.Pairwise Before) (hy : ys.Pairwise Before) : xs = ys :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ h g => (h.asymm g).elim) hx hy perm

theorem Sorted.ordered {K : Nat → Bytes} {lo : Nat} {s : Shape} (h : Sorted K lo s) : (s.keys.map K).Pairwise Before := by
  induction s generalizing lo with
  | key x i => simp [Shape.keys]
  | fork x b i l r hl hr =>
    obtain ⟨_, _, agree, zeros, ones, sl, sr⟩ := h
    rw [Shape.keys, List.map_append, List.pairwise_append]
    refine ⟨hl sl, hr sr, fun a ha b hb => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j', hj', rfl⟩ := List.mem_map.mp hb
    exact ⟨_, (agree j (List.mem_append_left _ hj)).trans (agree j' (List.mem_append_right _ hj')).symm, zeros j hj, ones j' hj'⟩

theorem Shape.slots_pos (s : Shape) : 1 ≤ s.slots.length := by cases s <;> simp [Shape.slots]

theorem Shape.twice (s : Shape) : s.slots.length + 1 = 2 * s.keys.length := by
  induction s with
  | key => rfl
  | fork _ _ _ _ _ hl hr => simp only [Shape.slots, Shape.keys, List.length_cons, List.length_append]; omega

private theorem all_drawn (todo : List Shape) : todo.length ≤ (todo.flatMap Shape.slots).length := by
  induction todo with
  | nil => simp
  | cons s todo ih => have := s.slots_pos; simp only [List.length_cons, List.flatMap_cons, List.length_append]; omega

private theorem sorted_runs (v : alloc.vec.Vec table.Node) : ∀ (left : Nat) (todo : List Shape) (order pending : alloc.vec.Vec Std.Usize) (visited : Std.Usize),
    (todo.flatMap Shape.slots).length = left → visited.val + left = v.val.length → order.val.length ≤ visited.val →
    pending.val = (todo.map Shape.slot).reverse → (∀ s ∈ todo, Drawn v.val s) →
    ∃ k out, k ≤ left + 1 ∧ Runs (fun z : alloc.vec.Vec Std.Usize × alloc.vec.Vec Std.Usize × Std.Usize => table.Table.sorted_loop.body v z.1 z.2.1 z.2.2)
      (order, pending, visited) k (.ok out) ∧ out.val.map UScalar.val = order.val.map UScalar.val ++ todo.flatMap Shape.keys := by
  have room := v.bound
  have count := alloc.vec.Vec.len_val v
  intro left
  induction left with
  | zero =>
    intro todo order pending visited size total few stack drawn
    cases todo with
    | cons s _ => have := s.slots_pos; simp only [List.flatMap_cons, List.length_append] at size; omega
    | nil =>
      have stop : ¬ visited < v.len := by change ¬ visited.val < v.len.val; omega
      exact ⟨1, order, Nat.le_refl _, .done (by simp only [table.Table.sorted_loop.body, stop, ite_false]), by simp⟩
  | succ left ih =>
    intro todo order pending visited size total few stack drawn
    cases todo with
    | nil => simp at size
    | cons s todo =>
      have go : visited < v.len := by change visited.val < v.len.val; omega
      let next : Std.Usize := ⟨visited.val + 1, by omega⟩
      have inc : visited + (⟨1, by decide⟩ : Std.Usize) = Result.ok next := UScalar.add_eq_ok_iff.mpr rfl
      simp only [List.map_cons, List.reverse_cons] at stack
      have few' := all_drawn todo
      let rest : alloc.vec.Vec Std.Usize := ⟨(todo.map Shape.slot).reverse, by
        have := pending.bound; rw [stack, List.length_append] at this; exact Nat.lt_of_le_of_lt (Nat.le_add_right ..) this⟩
      have pop : alloc.vec.Vec.pop pending = .ok (some s.slot, rest) := by
        rw [alloc.vec.Vec.pop_eq]
        exact congrArg Result.ok (Prod.ext (by simp [stack]) (Slice.val_inj (by simp [stack, rest])))
      have here := drawn s List.mem_cons_self
      have below : ∀ s ∈ todo, Drawn v.val s := fun s m => drawn s (List.mem_cons_of_mem _ m)
      simp only [List.flatMap_cons, List.length_append] at size
      cases s with
      | key x i =>
        let more : alloc.vec.Vec Std.Usize := ⟨order.val ++ [i], by simp; omega⟩
        have push : alloc.vec.Vec.push order i = .ok more := alloc.vec.Vec.push_of_lt _ _ (by omega)
        have read := NameTables.taken (show v.val[(Shape.key x i).slot.val]? = some (.Key i) from here)
        obtain ⟨k, out, le, run, eq⟩ := ih todo more rest next (by simp only [Shape.slots, List.length_singleton] at size; omega) (by dsimp only [next]; omega)
          (by simp [more, next]; omega) rfl below
        refine ⟨k + 1, out, by omega, .cont ?_ run, by rw [eq]; simp [more, Shape.keys]⟩
        simp only [table.Table.sorted_loop.body, go, ite_true, pop, bind_ok, read, push, inc]
      | fork x b i l r =>
        have slim := l.slots_pos
        have slim' := r.slots_pos
        simp only [Shape.slots, List.length_cons, List.length_append] at size
        let one : alloc.vec.Vec Std.Usize := ⟨rest.val ++ [r.slot], by simp [rest]; omega⟩
        let two : alloc.vec.Vec Std.Usize := ⟨one.val ++ [l.slot], by simp [one, rest]; omega⟩
        have push : alloc.vec.Vec.push rest r.slot = .ok one := alloc.vec.Vec.push_of_lt _ _ (by simp [rest]; omega)
        have push' : alloc.vec.Vec.push one l.slot = .ok two := alloc.vec.Vec.push_of_lt _ _ (by simp [one, rest]; omega)
        have read := NameTables.taken (show v.val[(Shape.fork x b i l r).slot.val]? = some (.Fork b i l.slot r.slot) from here.1)
        obtain ⟨k, out, le, run, eq⟩ := ih (l :: r :: todo) order two next (by simp only [List.flatMap_cons, List.length_append]; omega)
          (by dsimp only [next]; omega) (by dsimp only [next]; omega) (by simp [two, one, rest])
          (fun s m => by rcases List.mem_cons.mp m with rfl | m
                         · exact here.2.1
                         · rcases List.mem_cons.mp m with rfl | m
                           · exact here.2.2
                           · exact below s m)
        refine ⟨k + 1, out, by omega, .cont ?_ run, by rw [eq]; simp [Shape.keys]⟩
        simp only [table.Table.sorted_loop.body, go, ite_true, pop, bind_ok, read, push, push', inc]

/-- `sorted` gives the position of every key once, in byte order of the keys. -/
theorem sorted_exact {t : table.Table} (h : Holds t) : ∃ order, table.Table.sorted t = .ok order ∧
    (order.val.map UScalar.val).Perm (List.range (spelled t).length) ∧
    (order.val.map fun i => named (spelled t) i.val).Pairwise Before := by
  rcases h.2 with ⟨e, empty⟩ | ⟨s, root, drawn, apart, sorted, all, size⟩
  · refine ⟨alloc.vec.Vec.new _, ?_, by rw [e]; exact .refl _, by simp⟩
    rw [table.Table.sorted, alloc.vec.Vec.is_empty_eq_ok_true_iff.mpr (by simp [empty])]
    have stop : ¬ (⟨0, by decide⟩ : Std.Usize) < t.nodes.len := by change ¬ 0 < t.nodes.len.val; rw [alloc.vec.Vec.len_val, empty]; simp
    have run : Runs (fun z : alloc.vec.Vec Std.Usize × alloc.vec.Vec Std.Usize × Std.Usize => table.Table.sorted_loop.body t.nodes z.1 z.2.1 z.2.2)
      (alloc.vec.Vec.new _, alloc.vec.Vec.new _, ⟨0, by decide⟩) 1 (.ok (alloc.vec.Vec.new _)) := .done (by simp only [table.Table.sorted_loop.body, stop, ite_false])
    simp only [bind_ok, ite_true]
    exact run.iterate_eq (by decide)
  · -- The tree has as many nodes as the vector: twice the keys, less one.
    have distinct : s.keys.Nodup := by
      have := sorted.ordered
      rw [List.pairwise_map] at this
      exact this.imp fun h e => by subst e; exact h.asymm h
    have perm : s.keys.Perm (List.range (spelled t).length) :=
      (List.perm_ext_iff_of_nodup distinct List.nodup_range).mpr fun i => (all i).trans List.mem_range.symm
    have twice := s.twice
    have total : (List.flatMap Shape.slots [s]).length = t.nodes.val.length := by
      have := perm.length_eq
      rw [List.length_range] at this
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]; omega
    have room := t.nodes.bound
    let start : alloc.vec.Vec Std.Usize := ⟨[⟨0, by decide⟩], (by decide : 1 < UScalarTy.Usize.size)⟩
    obtain ⟨k, out, le, run, eq⟩ := sorted_runs t.nodes _ [s] (alloc.vec.Vec.new _) start ⟨0, by decide⟩ total (by simp) (Nat.zero_le _)
      (by simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append]
          exact congrArg (· :: []) (UScalar.val_inj root.symm)) (by simpa using drawn)
    simp only [alloc.vec.Vec.new_val, List.map_nil, List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at eq
    refine ⟨out, ?_, eq ▸ perm, ?_⟩
    · rw [table.Table.sorted, alloc.vec.Vec.is_empty_eq_ok_iff.mpr (List.isEmpty_eq_false_iff.mpr fun e => by
        have := drawn.lt _ s.slot_mem; rw [e] at this; exact Nat.not_lt_zero _ this)]
      have push : alloc.vec.Vec.push (alloc.vec.Vec.new Std.Usize) (⟨0, by decide⟩ : Std.Usize) = .ok start := alloc.vec.Vec.push_of_lt _ _ (by decide)
      simp only [bind_ok, Bool.false_eq_true, ite_false, push]
      exact run.iterate_eq (Nat.le_trans le (by change _ ≤ UScalarTy.Usize.size - 0; omega))
    · have := sorted.ordered
      rw [← eq, List.map_map] at this
      exact this

#print axioms sorted_exact
end AuthzProof.Table
