module
public import AuthzProof.RequestPaths

/-! Decoding keeps a message a tree.

    Counting references is enough: no row is referred to twice if every step
    adds at most one reference, and only to the row it has just made. -/

@[expose] public section
open Aeneas.Bounded authz

namespace AuthzProof.RequestTree
open RequestPaths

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

/-- At most one reference to any row, and none to a row not made yet. -/
structure Once (rows : List request.Row) : Prop where
  root : 0 < rows.length
  single : ∀ x, inRows rows x ≤ 1
  made : ∀ x : Std.Usize, rows.length ≤ x.val → inRows rows x = 0

theorem Once.tree {m : request.Message} (h : Once m.rows.val) : Tree m where
  root := h.root
  inside c hc := by
    have := List.count_pos_iff.mpr hc
    have := h.made c
    simp only [inRows] at this
    omega
  single := List.nodup_iff_count.mpr h.single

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
    (fresh : inRows rows new = 0)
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
    rw [refers_message, if_neg (by rintro rfl; simp at hx; omega)] at b
    omega

end AuthzProof.RequestTree
