module
public import AuthzProof.JsonLookup
public import AuthzProof.RequestBinaryBound

/-! The rows a JSON message decodes into weigh no more than the document pays for.

    Every node pays for the fields and rows made while reading it, and for the
    task that reads it. What is left is the slack of a `Room`. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do

set_option linter.deprecated.syntax false

namespace AuthzProof.JsonRows
open Triple JsonText JsonParse JsonLookup
open RequestBinaryBound (fieldWeight rowWeight rowsWeight)

/-! ## One row -/

/-- Every value in a row is slim. -/
def SlimRow (most : Nat) (r : request.Row) : Prop :=
  ∀ f ∈ r.fields.val, ∀ v ∈ f.values.val, Slim most v

/-- A row with one more value costs at most three. -/
structure Filled (a o : request.Row) (cost : Nat) (vs : List request.Value) : Prop where
  light : rowWeight o ≤ rowWeight a + cost
  slim : ∀ most, SlimRow most a → (∀ v ∈ vs, Slim most v) → SlimRow most o

theorem field_le {r : request.Row} {f : request.Field} (h : f ∈ r.fields.val) : fieldWeight f ≤ rowWeight r := by
  unfold rowWeight
  obtain ⟨s, t, e⟩ := List.append_of_mem h
  simp [e]; omega

theorem fields_le (r : request.Row) : r.fields.val.length < rowWeight r := by
  unfold rowWeight
  have : ∀ l : List request.Field, l.length ≤ (l.map fieldWeight).sum := by
    intro l; induction l with
    | nil => simp
    | cons x xs ih => simp [fieldWeight]; omega
  have := this r.fields.val; omega

theorem rowWeight_set {r : request.Row} {i : Nat} {f g : request.Field} (h : r.fields.val[i]? = some f)
    {o : request.Row} (e : o.fields.val = r.fields.val.set i g) {c : Nat}
    (le : fieldWeight g ≤ fieldWeight f + c) : rowWeight o ≤ rowWeight r + c := by
  obtain ⟨s, t, e1, rfl⟩ := List.getElem?_eq_some_iff.mp h |> fun ⟨lt, eq⟩ =>
    (⟨r.fields.val.take i, r.fields.val.drop (i+1), by rw [← eq]; simp, by simp; omega⟩ :
      ∃ s t, r.fields.val = s ++ f :: t ∧ i = s.length)
  unfold rowWeight; rw [e, e1]; simp; omega

theorem SlimRow.set {most r i f g} (slim : SlimRow most r) (h : r.fields.val[i]? = some f)
    {o : request.Row} (e : o.fields.val = r.fields.val.set i g)
    (new : ∀ v ∈ g.values.val, v ∈ f.values.val ∨ Slim most v) : SlimRow most o := by
  intro x hx v hv
  rw [e] at hx
  rcases List.mem_or_eq_of_mem_set hx with hx | rfl
  · exact slim x hx v hv
  · exact (new v hv).elim (slim f (List.mem_of_getElem? h) v) id

theorem Filled.replace {r o : request.Row} {i : Nat} {f g : request.Field} {v : request.Value}
    (h : r.fields.val[i]? = some f) (e : o.fields.val = r.fields.val.set i g)
    (gv : g.values.val = f.values.val ++ [v]) (go : g.occurrences.val = f.occurrences.val + 1) :
    Filled r o 3 [v] where
  light := rowWeight_set h e (by simp [fieldWeight, gv, go]; omega)
  slim most old new := old.set h e fun x hx => by
    rw [gv] at hx; simp at hx
    exact hx.imp id fun e => new x (by simp [e])

theorem Filled.append {r o : request.Row} {g : request.Field} {vs : List request.Value} {c : Nat}
    (e : o.fields.val = r.fields.val ++ [g]) (gv : g.values.val = vs)
    (go : 1 + vs.length + g.occurrences.val ≤ c) : Filled r o c vs where
  light := by simp [rowWeight, e, fieldWeight, gv]; omega
  slim most old new := by
    intro f hf v hv
    rw [e] at hf; simp at hf
    rcases hf with hf | rfl
    · exact old f hf v hv
    · exact new v (gv ▸ hv)

/-- What was just written is what is read back. -/
theorem read_back {α : Type} {l a : List α} {i : Nat} {f g m : α} (h : l[i]? = some f)
    (e : a = l.set i g) (b : a[i]? = some m) : m = g := by
  subst e
  have := (List.getElem?_eq_some_iff.mp h).1
  simp [List.getElem?_set, this] at b; exact b.symm

set_option maxHeartbeats 2000000 in
@[spec] theorem push_field_spec (r : request.Row) (c v p) :
    ⦃⌜rowWeight r < 2 ^ 40⌝⦄ request.json.push_field r c v p ⦃⇓ o => ⌜Filled r o 3 [v]⌝⦄ := by
  refine total_iff.mpr fun small => total (P := True) ?_ trivial
  have each : ∀ f ∈ r.fields.val, f.values.val.length + 1 < 2 ^ 41 ∧ f.occurrences.val + 1 < 2 ^ 41 := by
    intro f h; have := field_le h; unfold fieldWeight at this; omega
  have count := fields_le r
  have size := size_big
  have walk : ⦃⌜True⌝⦄ request.json.push_field_loop r c v p ⟨0, by decide⟩
      ⦃⇓ o => ⌜Filled r ⟨o.1, o.2⟩ 3 [v]⌝⦄ := by
    refine loop_total (body := fun i => request.json.push_field_loop.body r c v p i)
      (fun i : Std.Usize => i.val ≤ r.fields.val.length) (fun i => r.fields.val.length - i.val)
      (fun o : alloc.vec.Vec request.Field × Bool => Filled r ⟨o.1, o.2⟩ 3 [v]) ?_ _ (Nat.zero_le _) ?_
    · intro i inv
      unfold request.json.push_field_loop.body
      mvcgen -trivial
      all_goals try grind
      · rename_i one _ _ _ two _ _ _ _ three
        have e2 := read_back one.1 (one.2 _) two.1
        have s2 := fun y => (two.2 y).trans (by rw [one.2, List.set_set])
        have e3 := read_back one.1 (s2 _) three.1
        exact Filled.replace one.1 ((three.2 _).trans (by rw [s2, List.set_set]))
          (by simp [*]) (by simp [*])
      · rename_i one _ _ _ two _ _ _
        have e2 := read_back one.1 (one.2 _) two.1
        have s2 := fun y => (two.2 y).trans (by rw [one.2, List.set_set])
        exact Filled.replace one.1 (s2 _) (by simp [*]) (by simp [*])
      · rename_i e
        exact Filled.append e (by simp [*]) (by simp)
    · simp only [LoopBound.steps]; omega
  unfold request.json.push_field
  mvcgen [walk]
  

@[spec] theorem push_synthetic_text_spec (r : request.Row) (n vs p) :
    ⦃⌜rowWeight r < 2 ^ 40⌝⦄ request.json.push_synthetic_text_field r n vs p
    ⦃⇓ o => ⌜Filled r o (1 + 2 * vs.val.length) vs.val⌝⦄ := by
  refine total_iff.mpr fun small => total (P := True) ?_ trivial
  have count := fields_le r
  have size := size_big
  unfold request.json.push_synthetic_text_field
  mvcgen
  · omega
  · rename_i e
    exact Filled.append e rfl (by simp; omega)

@[spec] theorem push_synthetic_spec (r : request.Row) (n : Str) (vs p) :
    ⦃⌜rowWeight r < 2 ^ 40⌝⦄ request.json.push_synthetic_field r n vs p
    ⦃⇓ o => ⌜Filled r o (1 + 2 * vs.val.length) vs.val⌝⦄ := by
  refine total_iff.mpr fun small => total (P := True) ?_ trivial
  have count := fields_le r
  have size := size_big
  unfold request.json.push_synthetic_field
  mvcgen
  · omega
  · rename_i e
    exact Filled.append e rfl (by simp; omega)

/-! ## The whole message -/

/-- The document being decoded, and the limits the rows must respect. -/
structure Site where
  messages : Nat
  nodes : List json.Value
  most : Nat
  cap : Nat

/-- What a waiting task may still spend. -/
def due (s : Site) (t : request.json.Task) : Nat := 20 * weight s.nodes t.node_idx.val - 12

structure Task.Ok (s : Site) (rows : Nat) (t : request.json.Task) : Prop where
  message : t.message_idx.val < s.messages
  row : t.row_idx.val < rows
  node : t.node_idx.val < s.nodes.length
  fits : 2 * weight s.nodes t.node_idx.val ≤ s.most

/-- `slack` more may be spent on these rows and tasks, of which `gone` were read. -/
structure Room (s : Site) (gone : Nat) (rows : List request.Row) (work : List request.json.Task)
    (slack : Nat) : Prop where
  light : (rows.map rowWeight).sum + work.length + ((work.map (due s)).drop gone).sum + slack ≤ s.cap
  started : gone ≤ work.length
  tasks : ∀ t ∈ work, Task.Ok s rows.length t
  slim : ∀ r ∈ rows, SlimRow s.most r

variable {s : Site} {d : Nat} {rows : List request.Row} {work : List request.json.Task}

theorem sum_set {rows : List request.Row} {i : Nat} {a b : request.Row} (h : rows[i]? = some a) {c : Nat}
    (le : rowWeight b ≤ rowWeight a + c) :
    ((rows.set i b).map rowWeight).sum ≤ (rows.map rowWeight).sum + c := by
  obtain ⟨x, y, e1, rfl⟩ := List.getElem?_eq_some_iff.mp h |> fun ⟨lt, eq⟩ =>
    (⟨rows.take i, rows.drop (i+1), by rw [← eq]; simp, by simp; omega⟩ :
      ∃ x y, rows = x ++ a :: y ∧ i = x.length)
  rw [e1]; simp; omega

theorem row_le {r : request.Row} (h : r ∈ rows) : rowWeight r ≤ (rows.map rowWeight).sum := by
  obtain ⟨x, y, e⟩ := List.append_of_mem h
  simp [e]; omega

theorem rows_le (rows : List request.Row) : rows.length ≤ (rows.map rowWeight).sum := by
  induction rows with
  | nil => simp
  | cons x xs ih => simp [rowWeight]; omega

theorem Task.Ok.mono {a b t} (h : Task.Ok s a t) (le : a ≤ b) : Task.Ok s b t :=
  ⟨h.message, Nat.lt_of_lt_of_le h.row le, h.node, h.fits⟩

/-- Every row is light, and there are few rows and tasks. -/
theorem Room.small {k} (room : Room s d rows work k) (cap : s.cap < 2 ^ 39) :
    rows.length < 2 ^ 39 ∧ work.length < 2 ^ 39 ∧ ∀ (i : Nat) r, rows[i]? = some r → rowWeight r < 2 ^ 39 := by
  have := room.light
  have := rows_le rows
  refine ⟨by omega, by omega, fun i r h => ?_⟩
  have := row_le (List.mem_of_getElem? h); omega

theorem Room.drop {k j} (room : Room s d rows work k) (le : j ≤ k) : Room s d rows work j :=
  ⟨by have := room.light; omega, room.started, room.tasks, room.slim⟩

theorem Room.row {k} (room : Room s d rows work (k + 1)) {r : request.Row} (none : r.fields.val = []) :
    Room s d (rows ++ [r]) work k where
  light := by have := room.light; simp [rowWeight, none]; omega
  started := room.started
  tasks t h := (room.tasks t h).mono (by simp)
  slim x h := by
    simp at h
    rcases h with h | rfl
    · exact room.slim x h
    · intro f hf; simp [none] at hf

theorem Room.write {k c i a b vs} (room : Room s d rows work (k + c)) (h : rows[i]? = some a)
    (new : Filled a b c vs) (slim : ∀ v ∈ vs, Slim s.most v) : Room s d (rows.set i b) work k where
  light := by have := room.light; have := sum_set h new.light; omega
  started := room.started
  tasks t h := (room.tasks t h).mono (by simp)
  slim x hx := by
    rcases List.mem_or_eq_of_mem_set hx with hx | rfl
    · exact room.slim x hx
    · exact new.slim _ (room.slim a (List.mem_of_getElem? h)) slim

theorem Room.assign {k t} (room : Room s d rows work (k + 1 + due s t)) (ok : Task.Ok s rows.length t) :
    Room s d rows (work ++ [t]) k where
  light := by
    have := room.light
    rw [List.map_append, List.drop_append_of_le_length (by simpa using room.started)]; simp; omega
  started := by have := room.started; simp; omega
  tasks x h := by
    simp at h
    rcases h with h | rfl
    · exact room.tasks x h
    · exact ok
  slim := room.slim

/-- Reading the next task frees what it may spend. -/
theorem Room.take {k t} (room : Room s d rows work k) (h : work[d]? = some t) :
    Room s (d + 1) rows work (k + due s t) where
  light := by
    have := room.light
    have lt := (List.getElem?_eq_some_iff.mp h)
    rw [List.drop_eq_getElem_cons (by simpa using lt.1), List.getElem_map, lt.2] at this
    simp only [List.sum_cons] at this; omega
  started := (List.getElem?_eq_some_iff.mp h).1
  tasks := room.tasks
  slim := room.slim

end AuthzProof.JsonRows
