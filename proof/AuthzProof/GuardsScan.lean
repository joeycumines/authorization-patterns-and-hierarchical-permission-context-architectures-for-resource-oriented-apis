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
  unfold guards.insert_index
  values <;> grind

/-- The children of some members were added at the end. -/
def Children (xs : List descriptor.WriteField) (a b : List Std.Usize) : Prop :=
  (∃ more, b = a ++ more ∧ ∀ c ∈ more, ∃ x ∈ xs, x.child = some c) ∧ ∀ x ∈ xs, ∀ c, x.child = some c → c ∈ b

theorem close_row_any (xs : List descriptor.WriteField) (v : alloc.vec.Vec Std.Usize) :
    ⦃⌜True⌝⦄ guards.Shape.close_loop0_loop0 ⟨xs⟩ v ⦃⇓? r => ⌜Children xs v.val r.val⌝⦄ := by
  have one := insert_index_end
  have walk := loop_partial
    (body := fun (s : core.slice.iter.Iter descriptor.WriteField × alloc.vec.Vec Std.Usize) => guards.Shape.close_loop0_loop0.body s.1 s.2)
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

theorem close_any (sh : descriptor.Shape) (w : guards.Written) :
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
    · rw [ite_eq_left (⟨q, by simp, same⟩ : ∃ r ∈ q :: xs, r.key = p.key)]
      split
      · rfl
      · simp [same]
    · by_cases h : ∃ r ∈ xs, r.key = p.key
      · rw [ite_eq_left h, ite_eq_left (let ⟨r, hr, e⟩ := h; ⟨r, by simp [hr], e⟩ : ∃ r ∈ q :: xs, r.key = p.key)]
      · rw [ite_eq_right h, ite_eq_right (by rintro ⟨r, hr, e⟩; exact (List.mem_cons.mp hr).elim (fun x => same (x ▸ e)) fun hr => h ⟨r, hr, e⟩)]
        simp [List.filter_append, show ¬ p.key = q.key from fun e => same e.symm]

theorem contains_any (xs : Slice Std.Usize) (x : Std.Usize) :
    ⦃⌜True⌝⦄ core.slice.Slice.contains core.cmp.PartialEqUsize xs x
    ⦃⇓? r => ⌜r = true ↔ x ∈ xs.val⌝⦄ :=
  partial_iff.mpr fun _ r e => by rw [Membership.usize] at e; cases e; simp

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

/-- The writable fields of one message type. -/
def row (i : Nat) (xs : List descriptor.WriteField) : List ((Nat × Nat) × descriptor.WriteField) :=
  xs.zipIdx.filterMap fun (m, at_) => if m.excluded then none else some ((i, at_), m)

theorem row_more {i : Nat} {xs : List descriptor.WriteField} {j : Nat} {m} (h : xs[j]? = some m) :
    row i (xs.take (j + 1)) = row i (xs.take j) ++ (if m.excluded then [] else [((i, j), m)]) := by
  have len : (xs.take j).length = j := by have := (List.getElem?_eq_some_iff.mp h).1; simp; omega
  rw [List.take_add_one, h, row, row, Option.toList_some, List.zipIdx_append, List.filterMap_append, len]
  cases g : m.excluded <;> simp [g]

theorem writable_more {ms : List Members} {i : Nat} {v} (h : ms[i]? = some v) :
    writable (ms.take (i + 1)) = writable (ms.take i) ++ row i v.val := by
  have len : (ms.take i).length = i := by have := (List.getElem?_eq_some_iff.mp h).1; simp; omega
  rw [List.take_add_one, h, writable, writable, Option.toList_some, List.zipIdx_append, List.flatMap_append, len]
  simp [row]

/-- The guards picked from some of the declared ones. -/
noncomputable def picked (P : Nat → Nat → Prop) (ds : List ((Nat × Nat) × descriptor.Permission)) : List descriptor.Permission :=
  firsts ((ds.filter fun g => decide (P g.1.1 g.1.2)).map (·.2))

theorem picked_skip {P ds i j} {g : descriptor.Permission} (h : ¬ P i j) : picked P (ds ++ [((i, j), g)]) = picked P ds := by
  simp [picked, h]
theorem picked_more {P ds i j} {g : descriptor.Permission} (h : P i j) : picked P (ds ++ [((i, j), g)]) =
    if ∃ q ∈ picked P ds, q.key = g.key then picked P ds else picked P ds ++ [g] := by
  simp only [picked, List.filter_append, List.map_append, firsts_keys]
  simp only [List.filter_cons, h, decide_true, ite_true, List.filter_nil, List.map_cons, List.map_nil]
  exact firsts_more

abbrev FieldVec := alloc.vec.Vec (Std.Usize × Std.Usize)
abbrev GuardVec := alloc.vec.Vec descriptor.Permission

structure Scanned (P : Nat → Nat → Prop) (rows : List ((Nat × Nat) × descriptor.WriteField))
    (fs : FieldVec) (gs : GuardVec) : Prop where
  fields : (fs.val.map fun (i, j) => (i.val, j.val)) =
    (rows.filter fun f => decide (P f.1.1 f.1.2)).map (·.1)
  guards : gs.val = picked P (rows.filterMap fun (at_, m) => m.guard.map fun g => (at_, g))

theorem Scanned.skip {P rows fs gs ij m} (h : Scanned P rows fs gs) (no : ¬ P ij.1 ij.2) :
    Scanned P (rows ++ [(ij, m)]) fs gs := by
  refine ⟨by simpa [no] using h.fields, ?_⟩
  obtain ⟨i, j⟩ := ij
  cases e : m.guard <;> simpa [e, List.filterMap_append, picked_skip no] using h.guards

theorem add_guard_any (gs : GuardVec) (m : descriptor.WriteField) :
    ⦃⌜True⌝⦄ guards.add_guard gs m
    ⦃⇓? r => ⌜r.val = match m.guard with
      | none => gs.val
      | some g => if ∃ q ∈ gs.val, q.key = g.key then gs.val else gs.val ++ [g]⌝⦄ := by
  unfold guards.add_guard
  values [contains_permission_any]
  · simp [‹m.guard = none›]
  · have yes := (‹_ = true ↔ ∃ q ∈ gs.deref.val, q.key = _›).mp ‹_›
    rw [‹m.guard = some _›]
    exact (ite_eq_left yes).symm
  · have no := mt (‹_ = true ↔ ∃ q ∈ gs.deref.val, q.key = _›).mpr ‹¬ _ = true›
    have absent : ¬ ∃ q ∈ gs.val, q.key = _ := no
    simp [‹m.guard = some _›, absent]

theorem Scanned.more {P rows fs fs' gs gs' m} {i j : Std.Usize}
    (h : Scanned P rows fs gs) (yes : P i.val j.val) (fields : fs'.val = fs.val ++ [(i, j)])
    (guards : gs'.val = match m.guard with
      | none => gs.val
      | some g => if ∃ q ∈ gs.val, q.key = g.key then gs.val else gs.val ++ [g]) :
    Scanned P (rows ++ [((i.val, j.val), m)]) fs' gs' := by
  refine ⟨by simp [fields, h.fields, yes], ?_⟩
  rw [guards]
  cases e : m.guard with
  | none => simpa [List.filterMap_append, e] using h.guards
  | some g =>
    simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil, e, Option.map_some]
    rw [picked_more yes, h.guards]

theorem triggered_any (sh : descriptor.Shape) (w : guards.Written) (P : Nat → Nat → Prop)
    (right : ∀ (i j : Std.Usize), (∃ m, Holds sh.messages.val i.val j.val m) → (P i.val j.val ↔ i ∈ w.whole.val ∨ (i, j) ∈ w.fields.val)) :
    ⦃⌜True⌝⦄ guards.Shape.triggered sh w (alloc.vec.Vec.new _)
    ⦃⇓? r => ⌜Scanned P (writable sh.messages.val) r.2 r.1⌝⦄ := by
  have inner := fun (i : Std.Usize) (v : Members) (here : sh.messages.val[i.val]? = some v) (whole : Bool)
      (mark : whole = true ↔ i ∈ w.whole.val) (fs : FieldVec) (gs : GuardVec)
      (start : Scanned P (writable (sh.messages.val.take i.val)) fs gs) => loop_partial
    (body := fun (s : FieldVec × GuardVec × Std.Usize) =>
      guards.Shape.triggered_loop0_loop0.body sh.messages w.fields w.whole i whole s.1 s.2.1 s.2.2)
    (fun s => Scanned P (writable (sh.messages.val.take i.val) ++ row i.val (v.val.take s.2.2.val)) s.1 s.2.1)
    (fun r => Scanned P (writable (sh.messages.val.take (i.val + 1))) r.1 r.2)
    (by
      rintro ⟨fs, gs, j⟩ inv
      dsimp only at inv ⊢
      have at_i : ∀ v', sh.messages.val[i.val]? = some v' → v' = v := fun v' e => by rw [here] at e; exact (Option.some.inj e).symm
      have at_j : ∀ m m', v.val[j.val]? = some m → v.val[j.val]? = some m' → m = m' := by grind
      have named : ∀ m, v.val[j.val]? = some m → (P i.val j.val ↔ i ∈ w.whole.val ∨ (i, j) ∈ w.fields.val) :=
        fun m e => right i j ⟨m, v, here, e⟩
      have advance : ∀ (j' : Std.Usize) m (fs' : FieldVec) (gs' : GuardVec),
          v.val[j.val]? = some m → j'.val = j.val + 1 →
          Scanned P ((writable (sh.messages.val.take i.val) ++ row i.val (v.val.take j.val)) ++
            (if m.excluded then [] else [((i.val, j.val), m)])) fs' gs' →
          Scanned P (writable (sh.messages.val.take i.val) ++ row i.val (v.val.take j'.val)) fs' gs' := by
        intro j' m fs' gs' hit next s
        rwa [next, row_more hit, ← List.append_assoc]
      have keep : ∀ m m' (fs' : FieldVec) (gs' : GuardVec),
          v.val[j.val]? = some m → v.val[j.val]? = some m' → P i.val j.val →
          fs'.val = fs.val ++ [(i, j)] →
          (gs'.val = match m'.guard with
            | none => gs.val
            | some g => if ∃ q ∈ gs.val, q.key = g.key then gs.val else gs.val ++ [g]) →
          Scanned P ((writable (sh.messages.val.take i.val) ++ row i.val (v.val.take j.val)) ++
            [((i.val, j.val), m)]) fs' gs' := by
        intro m m' fs' gs' h h' yes fields gsEq
        obtain rfl := at_j m m' h h'
        exact inv.more yes fields gsEq
      have complete : ∀ v : Members, ¬ j < v.len → v.val.take j.val = v.val := by
        intro v over
        rw [Primitives.uscalar_lt_iff] at over
        exact List.take_of_length_le (by simpa using over)
      unfold guards.Shape.triggered_loop0_loop0.body
      values [has_field_any, add_guard_any]
      all_goals obtain rfl := at_i _ ‹_›
      · apply advance _ _ _ _ (by assumption) (by assumption)
        simpa only [‹descriptor.WriteField.excluded _ = true›, ite_true, List.append_nil] using inv
      · apply advance _ _ _ _ (by assumption) (by assumption)
        rw [ite_eq_right (by grind : ¬ descriptor.WriteField.excluded _ = true)]
        rename_i again at_again _ guardEq _ _
        exact keep _ again _ _ ‹_› at_again ((named _ ‹_›).mpr (.inl (mark.mp ‹_›))) ‹_› guardEq
      · apply advance _ _ _ _ (by assumption) (by assumption)
        rw [ite_eq_right (by grind : ¬ descriptor.WriteField.excluded _ = true)]
        rename_i again at_again _ guardEq _ _
        exact keep _ again _ _ ‹_› at_again ((named _ ‹_›).mpr (.inr ((‹_ = true ↔ _›).mp ‹_›))) ‹_› guardEq
      · apply advance _ _ _ _ (by assumption) (by assumption)
        rw [ite_eq_right ‹¬ descriptor.WriteField.excluded _ = true›]
        exact inv.skip (fun yes => by have := (named _ ‹_›).mp yes; grind)
      · rw [writable_more here]
        rwa [complete _ ‹_›] at inv)
    (fs, gs, ⟨0, by decide⟩) (by simpa [row] using start)
  have walk := loop_partial
    (body := fun (s : FieldVec × GuardVec × Std.Usize) => guards.Shape.triggered_loop0.body sh w s.1 s.2.1 s.2.2)
    (fun s => Scanned P (writable (sh.messages.val.take s.2.2.val)) s.1 s.2.1)
    (fun r => Scanned P (writable sh.messages.val) r.2 r.1)
    (by
      rintro ⟨fs, gs, i⟩ inv
      dsimp only at inv ⊢
      have contains := contains_any
      by_cases lt : i.val < sh.messages.val.length
      · have here := List.getElem?_eq_getElem lt
        have inner := inner i _ here
        have before : i < sh.messages.len := (Primitives.uscalar_lt_iff ..).mpr (by simpa using lt)
        unfold guards.Shape.triggered_loop0.body guards.Shape.triggered_loop0_loop0
        simp only [ite_eq_left before]
        values [contains, inner]
        · have next : (_ : UScalar .Usize).val = i.val + 1 := ‹_›
          rw [next]; assumption
      · have over : ¬ i < sh.messages.len := fun h => lt (by simpa using (Primitives.uscalar_lt_iff ..).mp h)
        unfold guards.Shape.triggered_loop0.body
        simp only [ite_eq_right over]
        values
        have all : sh.messages.val.take i.val = sh.messages.val := List.take_of_length_le (Nat.le_of_not_gt lt)
        rwa [all] at inv)
    (alloc.vec.Vec.new _, alloc.vec.Vec.new _, ⟨0, by decide⟩) ⟨by simp [writable], by simp [picked, writable, firsts]⟩
  unfold guards.Shape.triggered guards.Shape.triggered_loop0
  values [walk]

end AuthzProof.GuardsScan
