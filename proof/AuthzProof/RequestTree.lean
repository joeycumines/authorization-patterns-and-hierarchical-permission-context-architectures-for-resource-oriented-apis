module
public import AuthzProof.RequestPaths

/-! Decoding keeps a message a tree.

    Counting references is enough: no row is referred to twice if every step
    adds at most one reference, and only to the row it has just made. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do

set_option linter.deprecated.syntax false

namespace AuthzProof.RequestTree
open Triple RequestPaths

/-- How often a field, a row, or a list of rows refers to row `x`. -/
def inField (f : request.Field) (x : Std.Usize) : Nat := (children f).count x
def inRow (r : request.Row) (x : Std.Usize) : Nat := (r.fields.val.flatMap children).count x
def inRows (rows : List request.Row) (x : Std.Usize) : Nat := (references rows).count x

/-- Whether a value refers to row `x`. -/
def refers (v : request.Value) (x : Std.Usize) : Nat := (child v).toList.count x

@[simp, grind =] theorem refers_bytes (b x) : refers (.Bytes b) x = 0 := rfl
@[simp, grind =] theorem refers_word (w x) : refers (.Word w) x = 0 := rfl
@[simp, grind =] theorem refers_message (c x) : refers (.Message c) x = if c = x then 1 else 0 := by
  simp [refers, child, List.count_singleton]

theorem inField_values {f : request.Field} {vs : List request.Value} (h : f.values.val = vs) (x) :
    inField f x = (vs.filterMap child).count x := by simp [inField, children, h]

@[grind =] theorem inField_empty {f : request.Field} (h : f.values.val = []) (x) : inField f x = 0 := by
  simp [inField, children, h]

theorem inField_push {f g : request.Field} {v : request.Value}
    (h : g.values.val = f.values.val ++ [v]) (x) : inField g x = inField f x + refers v x := by
  simp only [inField, children, h, List.filterMap_append, List.count_append, refers]
  cases hv : child v <;> simp [hv]

theorem inField_same {f g : request.Field} (h : g.values.val = f.values.val) (x) :
    inField g x = inField f x := by simp [inField, children, h]

private theorem count_flatMap_set {α β : Type} [BEq β] (f : α → List β) (x : β) :
    ∀ (l : List α) (i : Nat) (a b : α), l[i]? = some a →
      ((l.set i b).flatMap f).count x + (f a).count x = (l.flatMap f).count x + (f b).count x
  | [], _, _, _, h => by simp at h
  | y :: ys, 0, a, b, h => by
    obtain rfl : y = a := by simpa using h
    simp only [List.set_cons_zero, List.flatMap_cons, List.count_append]; omega
  | y :: ys, i + 1, a, b, h => by
    have := count_flatMap_set f x ys i a b (by simpa using h)
    simp only [List.set_cons_succ, List.flatMap_cons, List.count_append]; omega

theorem inRow_set {r s : request.Row} {i : Nat} {f g : request.Field}
    (h : r.fields.val[i]? = some f) (e : s.fields.val = r.fields.val.set i g) (x) :
    inRow s x + inField f x = inRow r x + inField g x := by
  simp only [inRow, inField, e]; exact count_flatMap_set _ _ _ _ _ _ h

theorem inRow_push {r s : request.Row} {f : request.Field}
    (e : s.fields.val = r.fields.val ++ [f]) (x) : inRow s x = inRow r x + inField f x := by
  simp [inRow, inField, e, List.count_append]

theorem inRow_same {r s : request.Row} (e : s.fields.val = r.fields.val) (x) : inRow s x = inRow r x := by
  simp [inRow, e]

@[grind =] theorem inRow_empty {r : request.Row} (h : r.fields.val = []) (x) : inRow r x = 0 := by
  simp [inRow, h]

theorem inRows_set {rows : List request.Row} {i : Nat} {r s : request.Row}
    (h : rows[i]? = some r) (x) : inRows (rows.set i s) x + inRow r x = inRows rows x + inRow s x :=
  count_flatMap_set _ _ _ _ _ _ h

theorem inRows_push (rows : List request.Row) (r) (x) : inRows (rows ++ [r]) x = inRows rows x + inRow r x := by
  simp [inRows, inRow, references, List.count_append]

/-- At most one reference to any row, and none to the root or a row not made yet. -/
structure Once (rows : List request.Row) : Prop where
  root : 0 < rows.length
  single : ∀ x, inRows rows x ≤ 1
  made : ∀ x : Std.Usize, x.val = 0 ∨ rows.length ≤ x.val → inRows rows x = 0

theorem Once.tree {m : request.Message} (h : Once m.rows.val) : Tree m where
  root := h.root
  inside c hc := by
    have := List.count_pos_iff.mpr hc
    have := h.made c
    simp only [inRows] at this
    omega
  single := List.nodup_iff_count.mpr h.single
  top c hc zero := by
    have := List.count_pos_iff.mpr hc
    have := h.made c (.inl zero)
    simp only [inRows] at this
    omega

theorem Once.first {r : request.Row} (h : r.fields.val = []) : Once [r] where
  root := by simp
  single x := by have := inRows_push [] r x; simp [inRows, references] at this ⊢; simp [h]
  made x _ := by simp [inRows, references, h]

/-- A step that gives a row no new reference. -/
theorem Once.keep {rows : List request.Row} (h : Once rows) {i : Nat} {r s : request.Row}
    (hr : rows[i]? = some r) (le : ∀ x, inRow s x ≤ inRow r x) : Once (rows.set i s) where
  root := by simpa using h.root
  single x := by have := inRows_set hr (s := s) x; have := le x; have := h.single x; omega
  made x hx := by
    have := inRows_set hr (s := s) x; have := le x
    have := h.made x (by simpa using hx); omega

/-- A step that makes rows. -/
theorem Once.make {rows : List request.Row} (h : Once rows) {r : request.Row}
    (empty : ∀ x, inRow r x = 0) : Once (rows ++ [r]) where
  root := by simp
  single x := by have := inRows_push rows r x; have := empty x; have := h.single x; omega
  made x hx := by
    have := inRows_push rows r x; have := empty x
    have := h.made x (by simp at hx; omega); omega

/-- A step that refers once to a row nothing refers to yet. -/
theorem Once.refer {rows : List request.Row} (h : Once rows) {i : Nat} {r s : request.Row}
    {new : Std.Usize} (hr : rows[i]? = some r) (inside : new.val < rows.length)
    (below : new.val ≠ 0) (fresh : inRows rows new = 0)
    (le : ∀ x, inRow s x ≤ inRow r x + refers (.Message new) x) : Once (rows.set i s) where
  root := by simpa using h.root
  single x := by
    have a := inRows_set hr (s := s) x; have b := le x; have c := h.single x
    rw [refers_message] at b
    split at b
    · rename_i e; subst e; omega
    · omega
  made x hx := by
    have a := inRows_set hr (s := s) x; have b := le x
    have c := h.made x (by simpa using hx)
    rw [refers_message, ite_eq_right (by rintro rfl; simp at hx; omega)] at b
    omega

/-! ## What the operations return, when they return -/

section
variable {α β : Type} {t : UScalarTy}

theorem weaken {r : Aeneas.Bounded.Result α} {P : Prop} {Q : α → Prop}
    (h : ⦃⌜P⌝⦄ r ⦃⇓ a => ⌜Q a⌝⦄) (p : P) : ⦃⌜True⌝⦄ r ⦃⇓? a => ⌜Q a⌝⦄ := by
  obtain ⟨a, e, q⟩ := total h p
  exact partial_iff.mpr fun _ b e' => by cases e.symm.trans e'; exact q

theorem any (r : Aeneas.Bounded.Result α) : ⦃⌜True⌝⦄ r ⦃⇓? _ => ⌜True⌝⦄ :=
  partial_iff.mpr fun _ _ _ => trivial

theorem add_any (a b : UScalar t) : ⦃⌜True⌝⦄ (a + b : Aeneas.Bounded.Result (UScalar t))
    ⦃⇓? c => ⌜c.val = a.val + b.val⌝⦄ :=
  partial_iff.mpr fun _ _ e => UScalar.add_eq_ok_iff.mp e

theorem sub_any (a b : UScalar t) : ⦃⌜True⌝⦄ (a - b : Aeneas.Bounded.Result (UScalar t))
    ⦃⇓? _ => ⌜True⌝⦄ := any _

theorem push_any (v : alloc.vec.Vec α) (x : α) : ⦃⌜True⌝⦄ alloc.vec.Vec.push v x
    ⦃⇓? w => ⌜w.val = v.val ++ [x]⌝⦄ :=
  partial_iff.mpr fun _ _ e => alloc.vec.Vec.push_eq_ok_iff.mp e

theorem index_any (v : alloc.vec.Vec α) (i : Std.Usize) :
    ⦃⌜True⌝⦄ alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i
    ⦃⇓? x => ⌜v.val[i.val]? = some x⌝⦄ :=
  partial_iff.mpr fun _ _ e => by
    rw [alloc.vec.Vec.index_usize_eq,alloc.vec.Vec.deref_eq] at e
    obtain ⟨h, rfl⟩ := Slice.index_usize_eq_ok_iff.mp e
    exact List.getElem?_eq_getElem h

theorem at_any {α : Type} (s : Slice α) (i : Std.Usize) : ⦃⌜True⌝⦄ Slice.index_usize s i ⦃⇓? x => ⌜s.val[i.val]? = some x⌝⦄ := by
  simpa only [alloc.vec.Vec.index_usize_eq,alloc.vec.Vec.deref_eq] using index_any s i

theorem index_mut_any (v : alloc.vec.Vec α) (i : Std.Usize) :
    ⦃⌜True⌝⦄ alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i
    ⦃⇓? r => ⌜v.val[i.val]? = some r.1 ∧ ∀ y, (r.2 y).val = v.val.set i.val y⌝⦄ := by
  by_cases h : i.val < v.val.length
  · exact weaken (vec_index_mut_spec v i) h
  · refine partial_iff.mpr fun _ _ e => ?_
    have := Slice.index_mut_usize_eq_fail_iff (s := v) (i := i) (e := .arrayOutOfBounds)
    simp_all [alloc.vec.Vec.index_mut_usize_eq]
end

/-- Reason about the values a step returns, leaving aside whether it returns. -/
syntax "returned" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| returned) => `(tactic| returned [])
  | `(tactic| returned [$more,*]) => `(tactic|
    mvcgen [-Triple.add_spec, -Triple.sub_spec, -Triple.push_spec, -Triple.vec_index_spec,
      -Triple.vec_index_mut_spec, -Triple.slice_index_spec, -Triple.split_at_spec,
      add_any, sub_any, push_any, index_any, index_mut_any, at_any, $more,*])

/-! ## Writing rows back -/

/-- A row that exists and that nothing refers to yet. -/
def Fresh (rows : List request.Row) (x : Std.Usize) : Prop :=
  (x.val ≠ 0 ∧ x.val < rows.length) ∧ inRows rows x = 0

/-- A new empty row is fresh, and older fresh rows stay fresh. -/
theorem add_back {base : alloc.vec.Vec request.Row} (once : Once base.val) {r : request.Row}
    (none : ∀ x, inRow r x = 0) {grown : alloc.vec.Vec request.Row} (g : grown.val = base.val ++ [r]) :
    Once grown.val ∧ Fresh grown.val base.len ∧
      ∀ x, Fresh base.val x → Fresh grown.val x ∧ x ≠ base.len := by
  have len : base.len.val = base.val.length := by simp
  have more := fun x => inRows_push base.val r x
  rw [← g] at more
  have some := once.root
  refine ⟨g ▸ once.make none, ⟨⟨by omega, by rw [g, len]; simp⟩, ?_⟩,
    fun x h => ⟨⟨⟨h.1.1, ?_⟩, ?_⟩, ?_⟩⟩
  · rw [more, none, once.made _ (.inr (Nat.le_of_eq len.symm))]
  · rw [g]; simp; exact Nat.lt_succ_of_lt h.1.2
  · rw [more, none, h.2]
  · rintro rfl; have := h.1.2; omega

theorem make_back {base : alloc.vec.Vec request.Row} (once : Once base.val) {r : request.Row}
    (none : r.fields.val = []) {grown : alloc.vec.Vec request.Row} (g : grown.val = base.val ++ [r]) :
    Once grown.val ∧ Fresh grown.val base.len ∧
      ∀ x, Fresh base.val x → Fresh grown.val x ∧ x ≠ base.len := add_back once (inRow_empty none) g

/-- Writing back a row without a new reference. -/
theorem keep_back {rows : List request.Row} (once : Once rows) {i : Nat}
    {m : request.Row × (request.Row → alloc.vec.Vec request.Row)}
    (h : rows[i]? = some m.1 ∧ ∀ y, (m.2 y).val = rows.set i y) {s : request.Row}
    (le : ∀ x, inRow s x ≤ inRow m.1 x) :
    Once (m.2 s).val ∧ ∀ x, Fresh rows x → Fresh (m.2 s).val x := by
  rw [h.2]
  refine ⟨once.keep h.1 le, fun x f => ⟨⟨f.1.1, by simpa using f.1.2⟩, ?_⟩⟩
  have := inRows_set h.1 (s := s) x; have := le x; have := f.2; omega

/-- Writing back a row that now refers to a fresh row. -/
theorem refer_back {rows : List request.Row} (once : Once rows) {new : Std.Usize}
    (fresh : Fresh rows new) {i : Nat} {m : request.Row × (request.Row → alloc.vec.Vec request.Row)}
    (h : rows[i]? = some m.1 ∧ ∀ y, (m.2 y).val = rows.set i y) {s : request.Row}
    (le : ∀ x, inRow s x ≤ inRow m.1 x + refers (.Message new) x) :
    Once (m.2 s).val ∧ ∀ x, Fresh rows x → x ≠ new → Fresh (m.2 s).val x := by
  rw [h.2]
  refine ⟨once.refer h.1 fresh.1.2 fresh.1.1 fresh.2 le, fun x f ne => ⟨⟨f.1.1, by simpa using f.1.2⟩, ?_⟩⟩
  have := inRows_set h.1 (s := s) x; have := le x; have := f.2
  rw [refers_message, ite_eq_right (Ne.symm ne)] at *; omega

end AuthzProof.RequestTree
