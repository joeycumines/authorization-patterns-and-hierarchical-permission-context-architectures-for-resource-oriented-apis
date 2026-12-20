module
public import AuthzProof.GuardsWrite

/-! Every message below a whole one is whole, and the guards on written fields come back in
    declaration order, each key once (§4.5). -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
open scoped Classical

set_option linter.deprecated.syntax false

namespace AuthzProof.GuardsScan
open Triple GuardRules RequestTree GuardsSplit GuardsStand GuardsWrite
open GuardsTotal (Members)

/-- These message types, and every type below them. -/
inductive Under (ms : List Members) (W : Nat → Prop) : Nat → Prop
  | top {i} : W i → Under ms W i
  | child {i j at_ m c} : Under ms W i → Holds ms i at_ m → m.child = some c → c.val = j → Under ms W j

theorem insert_index_end (values : alloc.vec.Vec Std.Usize) (x : Std.Usize) :
    ⦃⌜True⌝⦄ guards.insert_index values x
    ⦃⇓? r => ⌜x ∈ r.val ∧ (r.val = values.val ∨ r.val = values.val ++ [x])⌝⦄ := by
  have walk := loop_partial
    (body := fun it => guards.contains_index_loop.body x it)
    (fun it => x ∈ values.val ↔ x ∈ it.remaining) (fun r => r = true ↔ x ∈ values.val)
    (by
      intro it inv
      unfold guards.contains_index_loop.body
      values <;> grind)
    ⟨values.deref.val⟩ Iff.rfl
  unfold guards.insert_index guards.contains_index guards.contains_index_loop
  values [walk] <;> grind

/-- The children of some members were added at the end. -/
def Children (xs : List guards.Member) (a b : List Std.Usize) : Prop :=
  (∃ more, b = a ++ more ∧ ∀ c ∈ more, ∃ x ∈ xs, x.child = some c) ∧ ∀ x ∈ xs, ∀ c, x.child = some c → c ∈ b

theorem close_row_any (xs : List guards.Member) (v : alloc.vec.Vec Std.Usize) :
    ⦃⌜True⌝⦄ guards.Shape.close_loop0_loop0 ⟨xs⟩ v ⦃⇓? r => ⌜Children xs v.val r.val⌝⦄ := by
  have one := insert_index_end
  have walk := loop_partial
    (body := fun (s : core.slice.iter.Iter guards.Member × alloc.vec.Vec Std.Usize) => guards.Shape.close_loop0_loop0.body s.1 s.2)
    (fun s => ∃ ys, xs = ys ++ s.1.remaining ∧ Children ys v.val s.2.val) (fun r => Children xs v.val r.val)
    (by
      rintro ⟨it, v'⟩ ⟨ys, split, ⟨more, grown, from_⟩, all⟩
      dsimp only at split grown from_ all ⊢
      unfold guards.Shape.close_loop0_loop0.body
      values [one]
      · have over := finished ‹_› ‹_›
        rw [over, List.append_nil] at split
        exact split ▸ ⟨⟨more, grown, from_⟩, all⟩
      · have next := advanced ‹_› ‹_›
        refine ⟨_, by rw [split, next]; exact List.append_cons .., ⟨more, grown, fun c h => ?_⟩, ?_⟩
        · obtain ⟨x, hx, e⟩ := from_ c h; exact ⟨x, by simp [hx], e⟩
        · intro x hx c e
          rcases List.mem_append.mp hx with h | h
          · exact all x h c e
          · rw [List.mem_singleton.mp h] at e; simp_all
      · have next := advanced ‹_› ‹_›
        rename_i x _ c child _ _ put
        obtain ⟨here, put⟩ := put
        have keep : ∀ y ∈ v'.val, y ∈ (_ : alloc.vec.Vec Std.Usize).val := fun y h => by
          rcases put with e | e <;> rw [e]
          · exact h
          · exact List.mem_append_left _ h
        refine ⟨_, by rw [split, next]; exact List.append_cons .., ?_, ?_⟩
        · rcases put with e | e
          · exact ⟨more, e.trans grown, fun c h => let ⟨x, hx, e⟩ := from_ c h; ⟨x, by simp [hx], e⟩⟩
          · refine ⟨more ++ [c], by rw [e, grown, List.append_assoc], fun d h => ?_⟩
            rcases List.mem_append.mp h with h | h
            · obtain ⟨x, hx, e⟩ := from_ d h; exact ⟨x, by simp [hx], e⟩
            · exact ⟨x, by simp, by rw [List.mem_singleton.mp h]; exact child⟩
        · intro y hy d e
          rcases List.mem_append.mp hy with h | h
          · exact keep _ (all y h d e)
          · rw [List.mem_singleton.mp h, child] at e; cases e; exact here)
    (⟨xs⟩, v) ⟨[], rfl, ⟨[], by simp, by simp⟩, by simp⟩
  exact walk

theorem close_any (sh : guards.Shape) (w : guards.Written) :
    ⦃⌜True⌝⦄ guards.Shape.close sh w
    ⦃⇓? r => ⌜r.fields = w.fields ∧
      ∀ i : Std.Usize, i ∈ r.whole.val ↔ Under sh.messages.val (fun n => ∃ x ∈ w.whole.val, x.val = n) i.val⌝⦄ := by
  have row := fun (v : Members) => close_row_any v.val
  have walk := loop_partial
    (body := fun (s : guards.Written × Std.Usize) => guards.Shape.close_loop0.body sh s.1 s.2)
    (fun s => s.1.fields = w.fields ∧ (∀ i ∈ w.whole.val, i ∈ s.1.whole.val) ∧
      (∀ i ∈ s.1.whole.val, Under sh.messages.val (fun n => ∃ x ∈ w.whole.val, x.val = n) i.val) ∧
      ∀ k < s.2.val, ∀ i, s.1.whole.val[k]? = some i → ∀ at_ m c, Holds sh.messages.val i.val at_ m → m.child = some c → c ∈ s.1.whole.val)
    (fun r => r.1 = w.fields ∧
      ∀ i : Std.Usize, i ∈ r.2.val ↔ Under sh.messages.val (fun n => ∃ x ∈ w.whole.val, x.val = n) i.val)
    (by
      rintro ⟨w', n⟩ ⟨same, start, under, done⟩
      dsimp only at same start under done ⊢
      unfold guards.Shape.close_loop0.body
      values [row]
      · rename_i i at_n v at_i ws _ n' e
        obtain ⟨⟨more, grown, from_⟩, all⟩ := ‹Children ..›
        have keep : ∀ y ∈ w'.whole.val, y ∈ ws.val := fun y h => by rw [grown]; exact List.mem_append_left _ h
        have len := (List.getElem?_eq_some_iff.mp at_n).1
        refine ⟨same, fun i h => keep i (start i h), fun j h => ?_, fun k lt j at_k at_ m c held child => ?_⟩
        · rw [grown] at h
          rcases List.mem_append.mp h with h | h
          · exact under j h
          · obtain ⟨x, hx, e⟩ := from_ j h
            obtain ⟨at_, hx⟩ := List.mem_iff_getElem?.mp hx
            exact .child (under i (List.mem_of_getElem? at_n)) ⟨v, at_i, hx⟩ e rfl
        · rw [grown, List.getElem?_append_left (by omega)] at at_k
          by_cases last : k = n.val
          · subst last
            rw [at_n] at at_k; cases at_k
            obtain ⟨_, e, hx⟩ := held
            rw [at_i] at e; cases e
            exact all m (List.mem_of_getElem? hx) c child
          · exact keep _ (done k (by omega) j at_k at_ m c held child)
      · rename_i over
        have over : w'.whole.val.length ≤ n.val := by
          rw [Primitives.uscalar_lt_iff] at over; simpa +zetaDelta using over
        refine ⟨same, fun i => ⟨under i, fun h => ?_⟩⟩
        have all : ∀ j, Under sh.messages.val (fun n => ∃ x ∈ w.whole.val, x.val = n) j → ∃ x ∈ w'.whole.val, x.val = j := by
          intro j h
          induction h with
          | top h => obtain ⟨x, hx, e⟩ := h; exact ⟨x, start x hx, e⟩
          | child _ held child last ih =>
            subst last
            obtain ⟨x, hx, rfl⟩ := ih
            obtain ⟨k, at_k⟩ := List.mem_iff_getElem?.mp hx
            have := (List.getElem?_eq_some_iff.mp at_k).1
            exact ⟨_, done k (by omega) x at_k _ _ _ held child, rfl⟩
        obtain ⟨x, hx, e⟩ := all _ h
        exact UScalar.val_inj e ▸ hx)
    (w, ⟨0, by decide⟩) ⟨rfl, fun _ => id, fun i h => .top ⟨i, h, rfl⟩, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  unfold guards.Shape.close guards.Shape.close_loop0
  values [walk]

/-! ## The guards, in order -/

theorem firsts_keys {xs : List descriptor.Permission} {k} : (∃ q ∈ firsts xs, q.key = k) ↔ ∃ q ∈ xs, q.key = k := by
  induction xs with
  | nil => simp [firsts]
  | cons p xs ih =>
    by_cases h : p.key = k
    · exact ⟨fun _ => ⟨p, by simp, h⟩, fun _ => ⟨p, by simp [firsts], h⟩⟩
    · constructor
      · rintro ⟨q, hq, e⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact absurd e h
        · obtain ⟨r, hr, e⟩ := ih.mp ⟨q, (List.mem_filter.mp hq).1, e⟩
          exact ⟨r, by simp [hr], e⟩
      · rintro ⟨q, hq, e⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact absurd e h
        · obtain ⟨r, hr, e⟩ := ih.mpr ⟨q, hq, e⟩
          exact ⟨r, List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hr, by simpa [e] using Ne.symm h⟩), e⟩

theorem firsts_more {xs : List descriptor.Permission} {p} :
    firsts (xs ++ [p]) = if ∃ q ∈ xs, q.key = p.key then firsts xs else firsts xs ++ [p] := by
  induction xs with
  | nil => simp [firsts]
  | cons q xs ih =>
    rw [List.cons_append, firsts, ih, firsts]
    by_cases same : q.key = p.key
    · rw [if_pos (⟨q, by simp, same⟩ : ∃ r ∈ q :: xs, r.key = p.key)]
      split
      · rfl
      · simp [same]
    · by_cases h : ∃ r ∈ xs, r.key = p.key
      · rw [if_pos h, if_pos (let ⟨r, hr, e⟩ := h; ⟨r, by simp [hr], e⟩ : ∃ r ∈ q :: xs, r.key = p.key)]
      · rw [if_neg h, if_neg (by rintro ⟨r, hr, e⟩; exact (List.mem_cons.mp hr).elim (fun x => same (x ▸ e)) fun hr => h ⟨r, hr, e⟩)]
        simp [List.filter_append, show ¬ p.key = q.key from fun e => same e.symm]

theorem contains_any (xs : Slice Std.Usize) (x : Std.Usize) :
    ⦃⌜True⌝⦄ guards.contains_index xs x ⦃⇓? r => ⌜r = true ↔ x ∈ xs.val⌝⦄ := by
  have walk := loop_partial
    (body := fun it => guards.contains_index_loop.body x it)
    (fun it => x ∈ xs.val ↔ x ∈ it.remaining) (fun r => r = true ↔ x ∈ xs.val)
    (by
      intro it inv
      unfold guards.contains_index_loop.body
      values <;> grind)
    ⟨xs.val⟩ Iff.rfl
  exact walk

theorem contains_permission_any (gs : Slice descriptor.Permission) (p : descriptor.Permission) :
    ⦃⌜True⌝⦄ guards.contains_permission gs p ⦃⇓? r => ⌜r = true ↔ ∃ q ∈ gs.val, q.key = p.key⌝⦄ := by
  have walk := loop_partial
    (body := fun it => guards.contains_permission_loop.body p it)
    (fun it => (∃ q ∈ gs.val, q.key = p.key) ↔ ∃ q ∈ it.remaining, q.key = p.key) (fun r => r = true ↔ ∃ q ∈ gs.val, q.key = p.key)
    (by
      intro it inv
      unfold guards.contains_permission_loop.body
      values <;> grind)
    ⟨gs.val⟩ Iff.rfl
  exact walk

theorem has_field_any (w : guards.Written) (i j : Std.Usize) :
    ⦃⌜True⌝⦄ guards.Written.has_field w i j ⦃⇓? r => ⌜r = true ↔ (i, j) ∈ w.fields.val⌝⦄ := by
  have walk := loop_partial
    (body := fun it => guards.Written.has_field_loop.body i j it)
    (fun it => (i, j) ∈ w.fields.val ↔ (i, j) ∈ it.remaining) (fun r => r = true ↔ (i, j) ∈ w.fields.val)
    (by
      intro it inv
      unfold guards.Written.has_field_loop.body
      values <;> grind)
    ⟨w.fields.deref.val⟩ Iff.rfl
  exact walk

/-- The guards of one message type, with their fields. -/
def row (i : Nat) (xs : List guards.Member) : List ((Nat × Nat) × descriptor.Permission) :=
  xs.zipIdx.filterMap fun (m, at_) => m.guard.map fun g => ((i, at_), g)

theorem row_more {i : Nat} {xs : List guards.Member} {j : Nat} {m} (h : xs[j]? = some m) :
    row i (xs.take (j + 1)) = row i (xs.take j) ++ (m.guard.map fun g => ((i, j), g)).toList := by
  have len : (xs.take j).length = j := by have := (List.getElem?_eq_some_iff.mp h).1; simp; omega
  rw [List.take_add_one, h, row, row, Option.toList_some, List.zipIdx_append, List.filterMap_append, len]
  cases g : m.guard <;> simp [g]

theorem declared_more {ms : List Members} {i : Nat} {v} (h : ms[i]? = some v) :
    declared (ms.take (i + 1)) = declared (ms.take i) ++ row i v.val := by
  have len : (ms.take i).length = i := by have := (List.getElem?_eq_some_iff.mp h).1; simp; omega
  rw [List.take_add_one, h, declared, declared, Option.toList_some, List.zipIdx_append, List.flatMap_append, len]
  simp [row]

/-- The guards picked from some of the declared ones. -/
noncomputable def picked (P : Nat → Nat → Prop) (ds : List ((Nat × Nat) × descriptor.Permission)) : List descriptor.Permission :=
  firsts ((ds.filter fun g => decide (P g.1.1 g.1.2)).map (·.2))

theorem picked_skip {P ds i j} {g : descriptor.Permission} (h : ¬ P i j) : picked P (ds ++ [((i, j), g)]) = picked P ds := by
  simp [picked, h]
theorem picked_more {P ds i j} {g : descriptor.Permission} (h : P i j) : picked P (ds ++ [((i, j), g)]) =
    if ∃ q ∈ picked P ds, q.key = g.key then picked P ds else picked P ds ++ [g] := by
  simp only [picked, List.filter_append, List.map_append, firsts_keys]
  simp only [List.filter_cons, h, decide_true, if_true, List.filter_nil, List.map_cons, List.map_nil]
  exact firsts_more

theorem triggered_any (sh : guards.Shape) (w : guards.Written) (P : Nat → Nat → Prop)
    (right : ∀ (i j : Std.Usize), (∃ m, Holds sh.messages.val i.val j.val m) → (P i.val j.val ↔ i ∈ w.whole.val ∨ (i, j) ∈ w.fields.val)) :
    ⦃⌜True⌝⦄ guards.Shape.triggered sh w ⦃⇓? r => ⌜r.val = picked P (declared sh.messages.val)⌝⦄ := by
  have one := contains_permission_any
  have two := has_field_any
  have three := insert_index_any
  have inner := fun (i : Std.Usize) (v : Members) (here : sh.messages.val[i.val]? = some v) (whole : Bool)
      (mark : whole = true ↔ i ∈ w.whole.val) (first : alloc.vec.Vec descriptor.Permission)
      (start : first.val = picked P (declared (sh.messages.val.take i.val))) => loop_partial
    (body := fun (s : alloc.vec.Vec descriptor.Permission × Std.Usize) =>
      guards.Shape.triggered_loop0_loop0.body sh.messages w.fields w.whole i whole s.1 s.2)
    (fun s => s.1.val = picked P (declared (sh.messages.val.take i.val) ++ row i.val (v.val.take s.2.val)))
    (fun r => r.val = picked P (declared (sh.messages.val.take (i.val + 1))))
    (by
      rintro ⟨gs, j⟩ inv
      dsimp only at inv ⊢
      have at_i : ∀ v', sh.messages.val[i.val]? = some v' → v' = v := fun v' e => by rw [here] at e; exact (Option.some.inj e).symm
      have none : ∀ m (j' : Std.Usize), v.val[j.val]? = some m → j'.val = j.val + 1 → m.guard = none →
          gs.val = picked P (declared (sh.messages.val.take i.val) ++ row i.val (v.val.take j'.val)) := by
        intro m j' at_j e g
        rw [e, row_more at_j, g]; simpa using inv
      have pick : ∀ m g (j' : Std.Usize), v.val[j.val]? = some m → j'.val = j.val + 1 → m.guard = some g →
          picked P (declared (sh.messages.val.take i.val) ++ row i.val (v.val.take j'.val)) =
            if (i ∈ w.whole.val ∨ (i, j) ∈ w.fields.val) ∧ ¬ ∃ q ∈ gs.val, q.key = g.key then gs.val ++ [g] else gs.val := by
        intro m g j' at_j e h
        rw [e, row_more at_j, h]
        simp only [Option.map_some, Option.toList_some, ← List.append_assoc]
        have right := right i j ⟨m, v, here, at_j⟩
        by_cases yes : P i.val j.val
        · have marked := right.mp yes
          simp only [picked_more yes, ← inv, marked, true_and]
          by_cases h : ∃ q ∈ gs.val, q.key = g.key <;> simp only [h, if_true, if_false, not_true, not_false_iff]
        · rw [picked_skip yes, ← inv, if_neg fun h => yes (right.mpr h.1)]
      unfold guards.Shape.triggered_loop0_loop0.body
      values [one, two]
      all_goals obtain rfl := at_i _ ‹_›
      · exact none _ _ ‹_› ‹_› ‹_›
      all_goals try rw [pick _ _ _ ‹_› ‹_› ‹guards.Member.guard _ = some _›]
      case vc7.success.isFalse =>
        have over := ‹¬ j < _›
        rw [Primitives.uscalar_lt_iff] at over
        rw [declared_more here]
        have all : List.take j.val _ = _ := List.take_of_length_le (by simpa +zetaDelta using over)
        rwa [all] at inv
      all_goals
        clear pick none right one two three inv start
        simp_all)
    (first, ⟨0, by decide⟩) (by simpa [row] using start)
  have walk := loop_partial
    (body := fun (s : alloc.vec.Vec descriptor.Permission × Std.Usize) => guards.Shape.triggered_loop0.body sh w s.1 s.2)
    (fun s => s.1.val = picked P (declared (sh.messages.val.take s.2.val)))
    (fun r => r.val = picked P (declared sh.messages.val))
    (by
      rintro ⟨gs, i⟩ inv
      dsimp only at inv ⊢
      have contains := contains_any
      by_cases lt : i.val < sh.messages.val.length
      · have here := List.getElem?_eq_getElem lt
        have inner := inner i _ here
        unfold guards.Shape.triggered_loop0.body guards.Shape.triggered_loop0_loop0
        values [contains, inner]
        all_goals first | assumption | skip
        · have next : (_ : UScalar .Usize).val = i.val + 1 := ‹_›
          rw [next]; assumption
      · unfold guards.Shape.triggered_loop0.body
        values
        · rwa [List.take_of_length_le (by omega)] at inv)
    (alloc.vec.Vec.new _, ⟨0, by decide⟩) (by simp [picked, declared, firsts])
  unfold guards.Shape.triggered guards.Shape.triggered_loop0
  values [walk]

end AuthzProof.GuardsScan
