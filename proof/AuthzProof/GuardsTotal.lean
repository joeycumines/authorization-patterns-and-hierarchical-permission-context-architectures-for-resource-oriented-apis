module
public import AuthzProof.RequestAddress

/-! Choosing the guards a write triggers returns for every shape whose members
    refer to messages it has, and for every path that fits.

    A position, and what a request writes, name each message or field once, so
    none can outgrow the shape. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do

set_option linter.deprecated.syntax false

namespace AuthzProof.GuardsTotal

theorem size_big : UScalarTy.Usize.size = 2 ^ 64 := by decide
open Triple RequestPaths RequestAddress

/-- Messages named once each. -/
structure Chosen (n : Nat) (xs : List Std.Usize) : Prop where
  inside : ∀ x ∈ xs, x.val < n
  once : xs.Nodup

@[grind →] theorem Chosen.length_le {n xs} (h : Chosen n xs) : xs.length ≤ n := by
  have hn : (xs.map (·.val)).Nodup :=
    List.pairwise_map.mpr (h.once.imp fun ne e => ne (UScalar.val_inj e))
  have hs : ∀ m ∈ xs.map (·.val), m ∈ List.range n := by
    intro m hm
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    exact List.mem_range.mpr (h.inside x hx)
  simpa using List.Nodup.length_le_of_subset hn hs

@[grind .] theorem Chosen.nil (n) : Chosen n [] := ⟨by simp, by simp⟩
theorem Chosen.push {n xs} (h : Chosen n xs) {x : Std.Usize} (hx : x.val < n) (new : x ∉ xs) :
    Chosen n (xs ++ [x]) :=
  ⟨by simpa [or_imp, forall_and] using ⟨h.inside, hx⟩, by
    rw [List.nodup_append]; exact ⟨h.once, by simp, by simp; rintro a ha rfl; exact new ha⟩⟩
theorem Chosen.sub {n xs ys} (h : Chosen n ys) (s : xs.Sublist ys) : Chosen n xs :=
  ⟨fun x hx => h.inside x (s.subset hx), h.once.sublist s⟩
theorem Chosen.skip {n a x b} (h : Chosen n (a ++ x :: b)) : Chosen n (a ++ b) :=
  h.sub (List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self _ _))

abbrev Members := alloc.vec.Vec guards.Member

/-- How many members the messages have. -/
def size (ms : List Members) : Nat := (ms.map (·.val.length)).sum

theorem size_take {ms : List Members} {i : Nat} {m} (h : ms[i]? = some m) :
    size (ms.take (i + 1)) = size (ms.take i) + m.val.length := by
  rw [size, List.take_add_one, h]; simp [size]
theorem size_take_le (ms : List Members) (i : Nat) : size (ms.take i) ≤ size ms := by
  have : size ms = size (ms.take i) + size (ms.drop i) := by
    rw [size, size, size, ← List.sum_append, ← List.map_append, List.take_append_drop]
  omega

/-- Every member refers to a message the shape has, and there is room to list
    every member. -/
structure Grounded (ms : List Members) : Prop where
  child : ∀ m ∈ ms, ∀ x ∈ m.val, ∀ c, x.child = some c → c.val < ms.length
  few : size ms + 1 < UScalarTy.Usize.size
  short : ms.length + 1 < UScalarTy.Usize.size

/-- Fields named once each. -/
structure Cells (ms : List Members) (fs : List (Std.Usize × Std.Usize)) : Prop where
  inside : ∀ f ∈ fs, ∃ m, ms[f.1.val]? = some m ∧ f.2.val < m.val.length
  once : fs.Nodup

@[grind →] theorem Cells.length_le {ms fs} (h : Cells ms fs) : fs.length ≤ size ms := by
  let all := (List.range ms.length).flatMap fun i =>
    (List.range ((ms[i]?.map (·.val.length)).getD 0)).map fun j => (i, j)
  have hn : (fs.map fun f => (f.1.val, f.2.val)).Nodup := List.pairwise_map.mpr (h.once.imp fun ne e => by
    obtain ⟨a, b⟩ := Prod.mk.inj e
    exact ne (Prod.ext (UScalar.val_inj a) (UScalar.val_inj b)))
  have hs : ∀ p ∈ fs.map fun f => (f.1.val, f.2.val), p ∈ all := by
    intro p hp
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hp
    obtain ⟨m, e, lt⟩ := h.inside f hf
    refine List.mem_flatMap.mpr ⟨f.1.val, List.mem_range.mpr (List.getElem?_eq_some_iff.mp e).1, ?_⟩
    exact List.mem_map.mpr ⟨f.2.val, by simpa [e] using lt, rfl⟩
  have len : all.length = size ms := by
    simp only [all, size, List.length_flatMap, List.length_map, List.length_range]
    congr 1
    refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
    simp at h₁ ⊢; simp [h₁]
  simpa [len] using List.Nodup.length_le_of_subset hn hs

@[grind .] theorem Cells.nil (ms) : Cells ms [] := ⟨by simp, by simp⟩
theorem Cells.push {ms fs} (h : Cells ms fs) {i j : Std.Usize} {m}
    (e : ms[i.val]? = some m) (lt : j.val < m.val.length) (new : (i, j) ∉ fs) : Cells ms (fs ++ [(i, j)]) :=
  ⟨by simpa [or_imp, forall_and] using ⟨fun a b hf => h.inside (a, b) hf, ⟨m, e, lt⟩⟩, by
    rw [List.nodup_append]; exact ⟨h.once, by simp, by simp; rintro a b ha rfl rfl; exact new ha⟩⟩

/-- What a request writes names fields and messages of the shape. -/
structure Marked (ms : List Members) (w : guards.Written) : Prop where
  fields : Cells ms w.fields.val
  whole : Chosen ms.length w.whole.val

/-- Where a path may stand. -/
structure Stand (n : Nat) (p : guards.Position) : Prop where
  messages : Chosen n p.messages.val
  elements : Chosen n p.elements.val

attribute [grind →] Grounded.few Grounded.short Marked.fields Marked.whole Stand.messages Stand.elements
attribute [grind ←] Chosen.push
grind_pattern Cells.push => Cells ms (fs ++ [(i, j)]), ms[i.val]?, Slice.val m
grind_pattern Marked.mk => Cells ms w.fields.val, Marked ms w
grind_pattern Stand.mk => Chosen n p.messages.val, Stand n p

/-! ## Messages -/

@[spec] theorem contains_index_spec (values : Slice Std.Usize) (x : Std.Usize) :
    ⦃⌜True⌝⦄ guards.contains_index values x ⦃⇓ b => ⌜b = true ↔ x ∈ values.val⌝⦄ := by
  have walk := loop_total (body := fun it => guards.contains_index_loop.body x it)
    (fun it => x ∈ values.val ↔ x ∈ it.remaining) (fun it => it.remaining.length)
    (fun b => b = true ↔ x ∈ values.val)
    (by intro it inv; unfold guards.contains_index_loop.body; mvcgen <;> grind)
    ⟨values.val⟩ Iff.rfl (Nat.lt_succ_self _)
  exact walk

@[spec] theorem insert_index_spec (values : alloc.vec.Vec Std.Usize) (x : Std.Usize) :
    ⦃⌜values.val.length + 1 < UScalarTy.Usize.size⌝⦄ guards.insert_index values x
    ⦃⇓ r => ⌜∀ n, Chosen n values.val → x.val < n → Chosen n r.val⌝⦄ := by
  unfold guards.insert_index
  mvcgen <;> grind

/-- Some number bounds the messages already chosen and those to add. -/
def Enough (values xs : List Std.Usize) : Prop :=
  ∃ n, n + 1 < UScalarTy.Usize.size ∧ Chosen n values ∧ ∀ x ∈ xs, x.val < n

theorem Enough.of {n values xs} (room : n + 1 < UScalarTy.Usize.size) (h : Chosen n values)
    (inside : ∀ x ∈ xs, x.val < n) : Enough values xs := ⟨n, room, h, inside⟩
grind_pattern Enough.of => Enough values xs, Chosen n values

@[spec] theorem insert_indices_spec (values : alloc.vec.Vec Std.Usize) (xs : Slice Std.Usize) :
    ⦃⌜Enough values.val xs.val⌝⦄
    guards.insert_indices values xs
    ⦃⇓ r => ⌜∀ n, n + 1 < UScalarTy.Usize.size → Chosen n values.val → (∀ x ∈ xs.val, x.val < n) →
      Chosen n r.val⌝⦄ := by
  refine total_iff.mpr fun ⟨n, room, start, inside⟩ => total (P := True) ?_ trivial
  have walk := loop_total
    (body := fun (s : core.slice.iter.Iter Std.Usize × alloc.vec.Vec Std.Usize) =>
      guards.insert_indices_loop.body s.1 s.2)
    (fun s => ∀ m, (Chosen m values.val ∧ ∀ x ∈ xs.val, x.val < m) →
      Chosen m s.2.val ∧ ∀ x ∈ s.1.remaining, x.val < m)
    (fun s => s.1.remaining.length)
    (fun r => ∀ m, (Chosen m values.val ∧ ∀ x ∈ xs.val, x.val < m) → Chosen m r.val)
    (by
      rintro ⟨it, vs⟩ inv
      have now := inv n ⟨start, inside⟩
      dsimp only at inv now ⊢
      unfold guards.insert_indices_loop.body
      mvcgen <;> grind)
    (⟨xs.val⟩, values) (fun _ h => h) (Nat.lt_succ_self _)
  obtain ⟨r, run, q⟩ := total walk trivial
  exact total_iff.mpr fun _ => ⟨r, run, fun m _ a b => q m ⟨a, b⟩⟩

@[spec] theorem no_position_spec {Q : PostCond _ Triple.Shape} :
    ⦃Q.1 ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _, false⟩⦄ guards.no_position ⦃Q⦄ := fun h => h

/-! ## Fields -/

@[spec] theorem add_field_spec (w : guards.Written) (message member : Std.Usize) :
    ⦃⌜w.fields.val.length + 1 < UScalarTy.Usize.size⌝⦄ guards.Written.add_field w message member
    ⦃⇓ r => ⌜r.whole = w.whole ∧ ∀ ms m, Cells ms w.fields.val → ms[message.val]? = some m →
      member.val < m.val.length → Cells ms r.fields.val⌝⦄ := by
  refine total_iff.mpr fun room => total (P := True) ?_ trivial
  have walk := loop_total
    (body := fun it => guards.Written.add_field_loop.body w.fields message member it)
    (fun it => (message, member) ∈ w.fields.val ↔ (message, member) ∈ it.remaining)
    (fun it => it.remaining.length)
    (fun r => r = w.fields ∨ (message, member) ∉ w.fields.val ∧ r.val = w.fields.val ++ [(message, member)])
    (by
      intro it inv
      unfold guards.Written.add_field_loop.body
      mvcgen <;> grind)
    ⟨w.fields.deref.val⟩ Iff.rfl (Nat.lt_succ_self _)
  unfold guards.Written.add_field guards.Written.add_field_loop
  mvcgen [walk] <;> grind

@[spec] theorem add_member_spec (w : guards.Written) (message member : Std.Usize) (x : guards.Member) :
    ⦃⌜w.fields.val.length + 1 < UScalarTy.Usize.size ∧ w.whole.val.length + 1 < UScalarTy.Usize.size⌝⦄
    guards.Written.add_member w message member x
    ⦃⇓ r => ⌜∀ ms m, Marked ms w → ms[message.val]? = some m → member.val < m.val.length →
      (∀ c, x.child = some c → c.val < ms.length) → Marked ms r⌝⦄ := by
  unfold guards.Written.add_member
  mvcgen <;> grind [Marked]

@[spec] theorem in_oneof_spec (x : guards.Member) (g : name.Text) :
    ⦃⌜True⌝⦄ guards.in_oneof x g ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold guards.in_oneof
  mvcgen

@[spec] theorem names_spec (t : name.Text) (x : guards.Member) :
    ⦃⌜True⌝⦄ guards.names t x ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold guards.names
  mvcgen

@[spec] theorem continues_spec (x : guards.Member) (p : guards.Position) :
    ⦃⌜True⌝⦄ guards.continues x p ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold guards.continues
  mvcgen

theorem Grounded.at {ms} (h : Grounded ms) {i j : Nat} {m x} (hm : ms[i]? = some m)
    (hx : m.val[j]? = some x) : ∀ c, x.child = some c → c.val < ms.length :=
  h.child m (List.mem_of_getElem? hm) x (List.mem_of_getElem? hx)

@[spec] theorem clear_siblings_spec (sh : guards.Shape) (message member : Std.Usize) (w : guards.Written) :
    ⦃⌜Grounded sh.messages.val ∧ Marked sh.messages.val w ∧
      ∃ m, sh.messages.val[message.val]? = some m ∧ member.val < m.val.length⌝⦄
    guards.Shape.clear_siblings sh message member w
    ⦃⇓ r => ⌜Marked sh.messages.val r.2⌝⦄ := by
  refine total_iff.mpr fun ⟨good, start, m, here, lt⟩ => total (P := True) ?_ trivial
  have len := m.bound
  have inside := (List.getElem?_eq_some_iff.mp here).1
  have walk (g : name.Text) := loop_total
    (body := fun (s : guards.Written × Bool × Std.Usize) =>
      guards.Shape.clear_siblings_loop.body sh.messages message member g s.1 s.2.1 s.2.2)
    (fun s => Marked sh.messages.val s.1 ∧ s.2.2.val ≤ m.val.length)
    (fun s => m.val.length - s.2.2.val) (fun r => Marked sh.messages.val r.2)
    (by
      rintro ⟨w, c, i⟩ ⟨inv, hi⟩
      have child := fun j x => good.at (j := j) (x := x) here
      dsimp only at inv hi ⊢
      unfold guards.Shape.clear_siblings_loop.body
      mvcgen <;> grind)
    (w, false, ⟨0, by decide⟩) ⟨start, by simp⟩ (by simp only [LoopBound.steps]; grind)
  unfold guards.Shape.clear_siblings guards.Shape.clear_siblings_loop
  mvcgen [walk] <;> grind

@[spec] theorem writes_in_spec (sh : guards.Shape) (message : Std.Usize) (t : name.Text)
    (after : guards.Position) (clears : Bool) (w : guards.Written) :
    ⦃⌜Grounded sh.messages.val ∧ Marked sh.messages.val w ∧ message.val < sh.messages.val.length⌝⦄
    guards.Shape.writes_in sh message t after clears w
    ⦃⇓ r => ⌜Marked sh.messages.val r.2⌝⦄ := by
  refine total_iff.mpr fun ⟨good, start, inside⟩ => total (P := True) ?_ trivial
  obtain ⟨m, here⟩ : ∃ m, sh.messages.val[message.val]? = some m := ⟨_, List.getElem?_eq_getElem inside⟩
  have len := m.bound
  have walk := loop_total
    (body := fun (s : guards.Written × Bool × Bool × Std.Usize) =>
      guards.Shape.writes_in_loop.body sh message t after clears s.1 s.2.1 s.2.2.1 s.2.2.2)
    (fun s => Marked sh.messages.val s.1 ∧ s.2.2.2.val ≤ m.val.length)
    (fun s => m.val.length - s.2.2.2.val) (fun r => Marked sh.messages.val r.1)
    (by
      rintro ⟨w, a, b, i⟩ ⟨inv, hi⟩
      dsimp only at inv hi ⊢
      unfold guards.Shape.writes_in_loop.body
      mvcgen <;> grind [Marked])
    (w, false, false, ⟨0, by decide⟩) ⟨start, by simp⟩ (by simp only [LoopBound.steps]; grind)
  unfold guards.Shape.writes_in guards.Shape.writes_in_loop
  mvcgen [walk] <;> grind

/-! ## Splitting a path -/

@[spec] theorem is_star_spec (b : Slice Std.U8) :
    ⦃⌜True⌝⦄ guards.is_star_bytes b ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold guards.is_star_bytes
  mvcgen <;> grind

@[spec] theorem push_split_spec (parts : alloc.vec.Vec name.Text) (cur : Slice Std.U8) (star : Bool) :
    ⦃⌜parts.val.length + 1 < UScalarTy.Usize.size⌝⦄ guards.push_split_part parts cur star
    ⦃⇓ r => ⌜r.2.val.length ≤ parts.val.length + 1⌝⦄ := by
  unfold guards.push_split_part
  mvcgen <;> grind

@[spec] theorem split_step_spec (b : Std.U8) (parts : alloc.vec.Vec name.Text)
    (cur : alloc.vec.Vec Std.U8) (q star : Bool) :
    ⦃⌜parts.val.length + cur.val.length + 1 < UScalarTy.Usize.size⌝⦄
    guards.split_path_step b parts cur q star
    ⦃⇓ r => ⌜r.1 = true → r.2.1.val.length + r.2.2.1.val.length ≤ parts.val.length + cur.val.length + 1⌝⦄ := by
  unfold guards.split_path_step
  mvcgen <;> grind

@[spec] theorem split_path_spec (t : name.Text) :
    ⦃⌜t.val.length + 1 < UScalarTy.Usize.size⌝⦄ guards.split_path t
    ⦃⇓ r => ⌜∀ ps, r = some ps → ps.val.length ≤ t.val.length⌝⦄ := by
  refine total_iff.mpr fun room => total (P := True) ?_ trivial
  have walk := loop_total
    (body := fun (s : alloc.vec.Vec name.Text × alloc.vec.Vec Std.U8 × Bool × Bool × Std.Usize) =>
      guards.split_path_loop.body t s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2)
    (fun s => s.2.2.2.2.val ≤ t.val.length ∧ s.1.val.length + s.2.1.val.length ≤ s.2.2.2.2.val)
    (fun s => t.val.length - s.2.2.2.2.val)
    (fun r => ∀ ps, r = some ps → ps.val.length ≤ t.val.length)
    (by
      rintro ⟨parts, cur, q, star, i⟩ ⟨hi, few⟩
      have some_byte : ¬cur.val.isEmpty = true → 0 < cur.val.length := by
        cases cur.val <;> simp
      dsimp only at hi few ⊢
      unfold guards.split_path_loop.body
      mvcgen <;> grind)
    (alloc.vec.Vec.new _, alloc.vec.Vec.new _, false, false, ⟨0, by decide⟩) (by simp)
    (by simp only [LoopBound.steps]; grind)
  unfold guards.split_path guards.split_path_loop
  mvcgen [walk]

/-! ## Positions -/

@[spec] theorem step_spec (sh : guards.Shape) (p : guards.Position) (t : name.Text) :
    ⦃⌜Grounded sh.messages.val ∧ Stand sh.messages.val.length p⌝⦄ guards.Shape.step sh p t
    ⦃⇓ r => ⌜Stand sh.messages.val.length r⌝⦄ := by
  refine total_iff.mpr fun ⟨good, stand⟩ => total (P := True) ?_ trivial
  have enter (first : guards.Position) (h : Stand sh.messages.val.length first) := loop_total
    (body := fun (s : core.slice.iter.Iter Std.Usize × guards.Position) =>
      guards.Shape.step_loop0.body s.1 s.2)
    (fun s => Stand sh.messages.val.length s.2 ∧ ∀ x ∈ s.1.remaining, x.val < sh.messages.val.length)
    (fun s => s.1.remaining.length) (fun r => Stand sh.messages.val.length r)
    (by
      rintro ⟨it, next⟩ ⟨inv, hi⟩
      dsimp only at inv hi ⊢
      unfold guards.Shape.step_loop0.body
      mvcgen <;> grind [Stand])
    (⟨p.elements.deref.val⟩, first) ⟨h, stand.elements.inside⟩ (Nat.lt_succ_self _)
  have follow (m : Members) (hm : m ∈ sh.messages.val) (first : guards.Position)
      (h : Stand sh.messages.val.length first) := loop_total
    (body := fun (s : core.slice.iter.Iter guards.Member × guards.Position) =>
      guards.Shape.step_loop1_loop0.body t s.1 s.2)
    (fun s => Stand sh.messages.val.length s.2 ∧
      ∀ x ∈ s.1.remaining, ∀ c, x.child = some c → c.val < sh.messages.val.length)
    (fun s => s.1.remaining.length) (fun r => Stand sh.messages.val.length r)
    (by
      rintro ⟨it, next⟩ ⟨inv, hi⟩
      dsimp only at inv hi ⊢
      unfold guards.Shape.step_loop1_loop0.body
      mvcgen <;> grind [Stand])
    (⟨m.deref.val⟩, first) ⟨h, good.child m hm⟩ (Nat.lt_succ_self _)
  have every (first : guards.Position) (h : Stand sh.messages.val.length first) := loop_total
    (body := fun (s : core.slice.iter.Iter Std.Usize × guards.Position) =>
      guards.Shape.step_loop1.body sh t s.1 s.2)
    (fun s => Stand sh.messages.val.length s.2 ∧ ∀ x ∈ s.1.remaining, x.val < sh.messages.val.length)
    (fun s => s.1.remaining.length) (fun r => Stand sh.messages.val.length r)
    (by
      rintro ⟨it, next⟩ ⟨inv, hi⟩
      dsimp only at inv hi ⊢
      unfold guards.Shape.step_loop1.body guards.Shape.step_loop1_loop0
      mvcgen [follow] <;> grind [List.mem_of_getElem?])
    (⟨p.messages.deref.val⟩, first) ⟨h, stand.messages.inside⟩ (Nat.lt_succ_self _)
  unfold guards.Shape.step guards.Shape.step_loop0 guards.Shape.step_loop1
  mvcgen [enter, every] <;> grind [Stand]

@[spec] theorem depth_spec {Q : PostCond _ Triple.Shape} :
    ⦃Q.1 ⟨8, by decide⟩⦄ guards.wildcard_depth_limit ⦃Q⦄ := fun h => h

theorem stand_first {ms : List Members} (h : ms.isEmpty = false) (v : alloc.vec.Vec Std.Usize)
    (e : v.val = (alloc.vec.Vec.new Std.Usize).val ++ [⟨0, by decide⟩]) : Chosen ms.length v.val := by
  rw [e]; exact (Chosen.nil _).push (by cases ms <;> simp_all) (by simp)

@[spec] theorem positions_spec (sh : guards.Shape) (segments : Slice name.Text) :
    ⦃⌜Grounded sh.messages.val ∧ segments.val.length + 2 < UScalarTy.Usize.size⌝⦄
    guards.Shape.positions sh segments
    ⦃⇓ r => ⌜∀ ps, r = some ps → ps.val.length = segments.val.length + 1 ∧
      ∀ p ∈ ps.val, Stand sh.messages.val.length p⌝⦄ := by
  refine total_iff.mpr fun ⟨good, room⟩ => total (P := True) ?_ trivial
  have walk (first : alloc.vec.Vec guards.Position)
      (h : first.val.length = 1 ∧ ∀ p ∈ first.val, Stand sh.messages.val.length p) := loop_total
    (body := fun (s : core.slice.iter.Iter name.Text × alloc.vec.Vec guards.Position × Std.Usize) =>
      guards.Shape.positions_loop.body sh.messages s.1 s.2.1 s.2.2)
    (fun s => s.2.1.val.length + s.1.remaining.length = segments.val.length + 1 ∧
      0 < s.2.1.val.length ∧ s.2.2.val ≤ 8 ∧ ∀ p ∈ s.2.1.val, Stand sh.messages.val.length p)
    (fun s => s.1.remaining.length)
    (fun r => ∀ ps, r = some ps → ps.val.length = segments.val.length + 1 ∧
      ∀ p ∈ ps.val, Stand sh.messages.val.length p)
    (by
      rintro ⟨it, ps, n⟩ ⟨total, pos, few, stand⟩
      have big := size_big
      dsimp only at total pos few stand ⊢
      unfold guards.Shape.positions_loop.body
      mvcgen <;> grind [List.mem_of_getElem?])
    (⟨segments.val⟩, first, ⟨0, by decide⟩) ⟨by simp [h.1]; omega, by simp [h.1], by simp, h.2⟩
    (Nat.lt_succ_self _)
  have first := @stand_first sh.messages.val
  unfold guards.Shape.positions guards.Shape.positions_loop
  mvcgen [walk] <;> grind [Stand]

/-! ## Walking a path back -/

@[spec] theorem step_back_spec (sh : guards.Shape) (p : guards.Position) (t : name.Text)
    (after : guards.Position) (clears : Bool) (w : guards.Written) :
    ⦃⌜Grounded sh.messages.val ∧ Marked sh.messages.val w ∧ Stand sh.messages.val.length p⌝⦄
    guards.Shape.step_back sh p t after clears w
    ⦃⇓ r => ⌜Stand sh.messages.val.length r.1 ∧ Marked sh.messages.val r.2⌝⦄ := by
  refine total_iff.mpr fun ⟨good, start, stand⟩ => total (P := True) ?_ trivial
  have keep := loop_total
    (body := fun (s : core.slice.iter.Iter Std.Usize × guards.Position) =>
      guards.Shape.step_back_loop0.body after s.1 s.2)
    (fun s => s.2.messages.val = [] ∧ Chosen sh.messages.val.length (s.2.elements.val ++ s.1.remaining))
    (fun s => s.1.remaining.length)
    (fun r => r.2.messages.val = [] ∧ Chosen sh.messages.val.length r.2.elements.val)
    (by
      rintro ⟨it, b⟩ ⟨none, inv⟩
      have skip := fun x xs (e : it.remaining = x :: xs) => Chosen.skip (e ▸ inv)
      have more := inv.length_le
      have short := good.short
      rw [List.length_append] at more
      dsimp only at none inv skip more ⊢
      unfold guards.Shape.step_back_loop0.body
      mvcgen <;> grind)
    (⟨p.elements.deref.val⟩, ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _, false⟩)
    ⟨by simp, by simpa using stand.elements⟩ (Nat.lt_succ_self _)
  have write (a b : guards.Position) (h : b.messages.val = []) (e : Chosen sh.messages.val.length b.elements.val) :=
    loop_total
    (body := fun (s : core.slice.iter.Iter Std.Usize × guards.Written × guards.Position) =>
      guards.Shape.step_back_loop1.body sh t a clears s.1 s.2.1 s.2.2)
    (fun s => Marked sh.messages.val s.2.1 ∧ s.2.2.elements = b.elements ∧
      Chosen sh.messages.val.length (s.2.2.messages.val ++ s.1.remaining))
    (fun s => s.1.remaining.length)
    (fun r => Stand sh.messages.val.length r.1 ∧ Marked sh.messages.val r.2)
    (by
      rintro ⟨it, w, b'⟩ ⟨marked, same, inv⟩
      have skip := fun x xs (e : it.remaining = x :: xs) => Chosen.skip (e ▸ inv)
      have more := inv.length_le
      have inside := inv.inside
      have short := good.short
      rw [List.length_append] at more
      dsimp only at marked same inv skip more inside ⊢
      unfold guards.Shape.step_back_loop1.body
      mvcgen <;> grind [Stand])
    (⟨p.messages.deref.val⟩, w, b) ⟨start, rfl, by simpa [h] using stand.messages⟩ (Nat.lt_succ_self _)
  unfold guards.Shape.step_back guards.Shape.step_back_loop0 guards.Shape.step_back_loop1
  mvcgen [keep, write] <;> grind

@[spec] theorem walk_back_spec (sh : guards.Shape) (segments : Slice name.Text)
    (ps : Slice guards.Position) (clears : Bool) (w : guards.Written) :
    ⦃⌜Grounded sh.messages.val ∧ Marked sh.messages.val w ∧
      ps.val.length = segments.val.length + 1 ∧ 2 * segments.val.length < UScalarTy.Usize.size ∧
      ∀ p ∈ ps.val, Stand sh.messages.val.length p⌝⦄
    guards.Shape.walk_back sh segments ps clears w
    ⦃⇓ r => ⌜Marked sh.messages.val r⌝⦄ := by
  refine total_iff.mpr fun ⟨good, start, same, room, stand⟩ => total (P := True) ?_ trivial
  have walk (first : guards.Position) := loop_total
    (body := fun (s : guards.Written × Std.Usize × guards.Position) =>
      guards.Shape.walk_back_loop.body sh segments ps clears s.1 s.2.1 s.2.2)
    (fun s => Marked sh.messages.val s.1 ∧ s.2.1.val ≤ segments.val.length)
    (fun s => s.2.1.val) (fun r => Marked sh.messages.val r)
    (by
      rintro ⟨w, i, a⟩ ⟨marked, hi⟩
      dsimp only at marked hi ⊢
      unfold guards.Shape.walk_back_loop.body
      mvcgen <;> grind [List.mem_of_getElem?])
    (w, Slice.len segments, first) ⟨start, by simp⟩
    (by simp only [LoopBound.steps]; grind)
  have last : ∀ p, ps.val[segments.len.val]? = some p → Stand sh.messages.val.length p :=
    fun p h => stand p (List.mem_of_getElem? h)
  have empty : Chosen sh.messages.val.length (alloc.vec.Vec.new Std.Usize).val := .nil _
  have short := good.short
  unfold guards.Shape.walk_back guards.Shape.walk_back_loop
  mvcgen [walk] <;> grind [→ List.mem_of_getElem?, → Chosen.inside]

/-! ## What a request writes -/

@[spec] theorem write_path_spec (sh : guards.Shape) (path : name.Text) (clears : Bool) (w : guards.Written) :
    ⦃⌜Grounded sh.messages.val ∧ Marked sh.messages.val w ∧ 2 * path.val.length + 2 < UScalarTy.Usize.size⌝⦄
    guards.Shape.write_path sh path clears w
    ⦃⇓ r => ⌜Marked sh.messages.val r.2⌝⦄ := by
  refine total_iff.mpr fun ⟨good, start, room⟩ => total (P := True) ?_ trivial
  have short := good.short
  unfold guards.Shape.write_path
  mvcgen <;> grind [→ Chosen.inside, → List.mem_of_getElem?, Marked]

/-- Every path fits twice over. -/
def Short (paths : List name.Text) : Prop := ∀ t ∈ paths, 2 * t.val.length + 2 < UScalarTy.Usize.size

@[spec] theorem write_paths_spec (sh : guards.Shape) (paths : Slice name.Text) (clears : Bool)
    (w : guards.Written) :
    ⦃⌜Grounded sh.messages.val ∧ Marked sh.messages.val w ∧ Short paths.val⌝⦄
    guards.Shape.write_paths sh paths clears w
    ⦃⇓ r => ⌜Marked sh.messages.val r.2⌝⦄ := by
  refine total_iff.mpr fun ⟨good, start, short⟩ => total (P := True) ?_ trivial
  unfold Short at short
  have walk := loop_total
    (body := fun (s : core.slice.iter.Iter name.Text × guards.Written) =>
      guards.Shape.write_paths_loop.body sh clears s.1 s.2)
    (fun s => Marked sh.messages.val s.2 ∧ ∀ t ∈ s.1.remaining, 2 * t.val.length + 2 < UScalarTy.Usize.size)
    (fun s => s.1.remaining.length) (fun r => Marked sh.messages.val r.2)
    (by
      rintro ⟨it, w⟩ ⟨marked, fits⟩
      dsimp only at marked fits ⊢
      unfold guards.Shape.write_paths_loop.body
      mvcgen <;> grind)
    (⟨paths.val⟩, w) ⟨start, short⟩ (Nat.lt_succ_self _)
  exact walk

@[spec] theorem write_all_spec (sh : guards.Shape) (w : guards.Written) :
    ⦃⌜Grounded sh.messages.val ∧ Marked sh.messages.val w⌝⦄ guards.Shape.write_all sh w
    ⦃⇓ r => ⌜Marked sh.messages.val r⌝⦄ := by
  have some_message : sh.messages.val.isEmpty = false → 0 < sh.messages.val.length := by
    cases sh.messages.val <;> simp
  unfold guards.Shape.write_all
  mvcgen <;> grind [Marked]

@[spec] theorem replaces_spec (mask : Slice name.Text) :
    ⦃⌜True⌝⦄ guards.replaces_everything mask ⦃⇓ _ => ⌜True⌝⦄ := by
  have walk := loop_total (body := fun it => guards.replaces_everything_loop.body it)
    (fun _ => True) (fun it => it.remaining.length) (fun _ => True)
    (by intro it _; unfold guards.replaces_everything_loop.body; mvcgen <;> grind)
    ⟨mask.val⟩ trivial (Nat.lt_succ_self _)
  exact walk

@[spec] theorem mask_limit_spec {Q : PostCond _ Triple.Shape} :
    ⦃Q.1 ⟨1024, by decide⟩⦄ guards.mask_limit ⦃Q⦄ := fun h => h
@[spec] theorem populated_limit_spec {Q : PostCond _ Triple.Shape} :
    ⦃Q.1 ⟨10000, by decide⟩⦄ guards.populated_limit ⦃Q⦄ := fun h => h
@[spec] theorem nothing_spec {Q : PostCond _ Triple.Shape} :
    ⦃Q.1 ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩⦄ guards.nothing_written ⦃Q⦄ := fun h => h

theorem Marked.none (ms) : Marked ms ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩ :=
  ⟨.nil _, .nil _⟩

@[spec] theorem write_mask_spec (wr : guards.Writer) (mask : Slice name.Text) (w : guards.Written) :
    ⦃⌜Grounded wr.shape.messages.val ∧ Marked wr.shape.messages.val w ∧ Short mask.val⌝⦄
    guards.Writer.write_mask wr mask w ⦃⇓ r => ⌜Marked wr.shape.messages.val r.2⌝⦄ := by
  unfold guards.Writer.write_mask
  mvcgen <;> grind

@[spec] theorem write_population_spec (wr : guards.Writer) (ps : Option (alloc.vec.Vec name.Text))
    (w : guards.Written) :
    ⦃⌜Grounded wr.shape.messages.val ∧ Marked wr.shape.messages.val w ∧ ∀ p, ps = some p → Short p.val⌝⦄
    guards.Writer.write_population wr ps w ⦃⇓ r => ⌜Marked wr.shape.messages.val r⌝⦄ := by
  unfold guards.Writer.write_population
  mvcgen <;> grind

/-! ## The guards -/

@[spec] theorem close_spec (sh : guards.Shape) (w : guards.Written) :
    ⦃⌜Grounded sh.messages.val ∧ Marked sh.messages.val w⌝⦄ guards.Shape.close sh w
    ⦃⇓ r => ⌜Marked sh.messages.val r⌝⦄ := by
  refine total_iff.mpr fun ⟨good, start⟩ => total (P := True) ?_ trivial
  have follow (m : Members) (hm : m ∈ sh.messages.val) (first : alloc.vec.Vec Std.Usize)
      (h : Chosen sh.messages.val.length first.val) := loop_total
    (body := fun (s : core.slice.iter.Iter guards.Member × alloc.vec.Vec Std.Usize) =>
      guards.Shape.close_loop0_loop0.body s.1 s.2)
    (fun s => Chosen sh.messages.val.length s.2.val ∧
      ∀ x ∈ s.1.remaining, ∀ c, x.child = some c → c.val < sh.messages.val.length)
    (fun s => s.1.remaining.length) (fun r => Chosen sh.messages.val.length r.val)
    (by
      rintro ⟨it, next⟩ ⟨inv, hi⟩
      dsimp only at inv hi ⊢
      unfold guards.Shape.close_loop0_loop0.body
      mvcgen <;> grind)
    (⟨m.deref.val⟩, first) ⟨h, good.child m hm⟩ (Nat.lt_succ_self _)
  have walk := loop_total
    (body := fun (s : guards.Written × Std.Usize) => guards.Shape.close_loop0.body sh s.1 s.2)
    (fun s => Marked sh.messages.val s.1 ∧ s.2.val ≤ sh.messages.val.length)
    (fun s => sh.messages.val.length - s.2.val)
    (fun r => Cells sh.messages.val r.1.val ∧ Chosen sh.messages.val.length r.2.val)
    (by
      rintro ⟨w, i⟩ ⟨marked, hi⟩
      have short := good.short
      have inside := marked.whole.inside
      dsimp only at marked hi inside ⊢
      unfold guards.Shape.close_loop0.body guards.Shape.close_loop0_loop0
      mvcgen [follow] <;> grind [List.mem_of_getElem?, Marked])
    (w, ⟨0, by decide⟩) ⟨start, by simp⟩
    (by have := good.short; simp only [LoopBound.steps]; grind)
  unfold guards.Shape.close guards.Shape.close_loop0
  mvcgen [walk] <;> grind [Marked]

@[spec] theorem contains_permission_spec (gs : Slice descriptor.Permission) (p : descriptor.Permission) :
    ⦃⌜True⌝⦄ guards.contains_permission gs p ⦃⇓ _ => ⌜True⌝⦄ := by
  have walk := loop_total (body := fun it => guards.contains_permission_loop.body p it)
    (fun _ => True) (fun it => it.remaining.length) (fun _ => True)
    (by intro it _; unfold guards.contains_permission_loop.body; mvcgen <;> grind)
    ⟨gs.val⟩ trivial (Nat.lt_succ_self _)
  exact walk

@[spec] theorem has_field_spec (w : guards.Written) (message member : Std.Usize) :
    ⦃⌜True⌝⦄ guards.Written.has_field w message member ⦃⇓ _ => ⌜True⌝⦄ := by
  have walk := loop_total (body := fun it => guards.Written.has_field_loop.body message member it)
    (fun _ => True) (fun it => it.remaining.length) (fun _ => True)
    (by intro it _; unfold guards.Written.has_field_loop.body; mvcgen <;> grind)
    ⟨w.fields.deref.val⟩ trivial (Nat.lt_succ_self _)
  exact walk

/-- A guard some member declares. -/
def Declared (ms : List Members) (g : descriptor.Permission) : Prop :=
  ∃ m ∈ ms, ∃ x ∈ m.val, x.guard = some g

theorem Declared.at {ms : List Members} {i j : Nat} {m x g} (hm : ms[i]? = some m)
    (hx : m.val[j]? = some x) (hg : x.guard = some g) : Declared ms g :=
  ⟨m, List.mem_of_getElem? hm, x, List.mem_of_getElem? hx, hg⟩

@[spec] theorem triggered_spec (sh : guards.Shape) (w : guards.Written) :
    ⦃⌜Grounded sh.messages.val⌝⦄ guards.Shape.triggered sh w
    ⦃⇓ r => ⌜r.val.length ≤ size sh.messages.val ∧ ∀ g ∈ r.val, Declared sh.messages.val g⌝⦄ := by
  refine total_iff.mpr fun good => total (P := True) ?_ trivial
  have few := good.few
  have short := good.short
  have inner (i : Std.Usize) (m : Members) (here : sh.messages.val[i.val]? = some m) (whole : Bool)
      (first : alloc.vec.Vec descriptor.Permission)
      (h : first.val.length ≤ size (sh.messages.val.take i.val) ∧ ∀ g ∈ first.val, Declared sh.messages.val g) :=
    loop_total
    (body := fun (s : alloc.vec.Vec descriptor.Permission × Std.Usize) =>
      guards.Shape.triggered_loop0_loop0.body sh.messages w.fields w.whole i whole s.1 s.2)
    (fun s => s.2.val ≤ m.val.length ∧ s.1.val.length ≤ size (sh.messages.val.take i.val) + s.2.val ∧
      ∀ g ∈ s.1.val, Declared sh.messages.val g)
    (fun s => m.val.length - s.2.val)
    (fun r => r.val.length ≤ size (sh.messages.val.take (i.val + 1)) ∧ ∀ g ∈ r.val, Declared sh.messages.val g)
    (by
      rintro ⟨gs, j⟩ ⟨hj, count, known⟩
      have len := m.bound
      have sum := size_take here
      have most := size_take_le sh.messages.val (i.val + 1)
      have declared := fun x g => Declared.at (j := j.val) (x := x) (g := g) here
      have inside := (List.getElem?_eq_some_iff.mp here).1
      dsimp only at hj count known ⊢
      unfold guards.Shape.triggered_loop0_loop0.body
      mvcgen <;> grind)
    (first, ⟨0, by decide⟩) ⟨by simp, by simpa using h.1, h.2⟩
    (by have := m.bound; simp only [LoopBound.steps]; grind)
  have walk := loop_total
    (body := fun (s : alloc.vec.Vec descriptor.Permission × Std.Usize) =>
      guards.Shape.triggered_loop0.body sh w s.1 s.2)
    (fun s => s.2.val ≤ sh.messages.val.length ∧ s.1.val.length ≤ size (sh.messages.val.take s.2.val) ∧
      ∀ g ∈ s.1.val, Declared sh.messages.val g)
    (fun s => sh.messages.val.length - s.2.val)
    (fun r => r.val.length ≤ size sh.messages.val ∧ ∀ g ∈ r.val, Declared sh.messages.val g)
    (by
      rintro ⟨gs, i⟩ ⟨hi, count, known⟩
      have most := size_take_le sh.messages.val i.val
      have here : i.val < sh.messages.val.length → ∃ m, sh.messages.val[i.val]? = some m :=
        fun h => ⟨_, List.getElem?_eq_getElem h⟩
      dsimp only at hi count known most here ⊢
      unfold guards.Shape.triggered_loop0.body guards.Shape.triggered_loop0_loop0
      by_cases lt : i.val < sh.messages.val.length
      · obtain ⟨m, at_m⟩ := here lt
        have inner := inner i m at_m
        mvcgen [inner] <;> grind
      · mvcgen <;> grind)
    (alloc.vec.Vec.new _, ⟨0, by decide⟩) (by simp) (by simp only [LoopBound.steps]; grind)
  unfold guards.Shape.triggered guards.Shape.triggered_loop0
  mvcgen [walk]

/-- A request's masks and populated fields all fit. -/
structure Fitting (s : guards.Selection) : Prop where
  masks : ∀ m ∈ s.masks.val, Short m.val
  populated : ∀ p, s.populated = some p → Short p.val

/-- **Termination and bounds.** Choosing guards returns, and returns only guards
    the shape declares, at most one for each member. -/
@[spec] theorem select_spec (wr : guards.Writer) (s : guards.Selection) :
    ⦃⌜Grounded wr.shape.messages.val ∧ Fitting s⌝⦄ guards.Writer.select wr s
    ⦃⇓ r => ⌜r.guards.val.length ≤ size wr.shape.messages.val ∧
      ∀ g ∈ r.guards.val, Declared wr.shape.messages.val g⌝⦄ := by
  refine total_iff.mpr fun ⟨good, fits⟩ => total (P := True) ?_ trivial
  have populated := fits.populated
  have none := Marked.none wr.shape.messages.val
  have walk := loop_total
    (body := fun (s : core.slice.iter.Iter (alloc.vec.Vec name.Text) × guards.Written × Bool) =>
      guards.Writer.select_loop.body wr s.1 s.2.1 s.2.2)
    (fun s => Marked wr.shape.messages.val s.2.1 ∧ ∀ m ∈ s.1.remaining, Short m.val)
    (fun s => s.1.remaining.length) (fun r => Marked wr.shape.messages.val r.1)
    (by
      rintro ⟨it, w, v⟩ ⟨marked, short⟩
      dsimp only at marked short ⊢
      unfold guards.Writer.select_loop.body
      mvcgen <;> grind)
    (⟨s.masks.deref.val⟩, ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩, true) ⟨none, fits.masks⟩
    (Nat.lt_succ_self _)
  unfold guards.Writer.select guards.Writer.select_loop
  mvcgen [walk] <;> grind

end AuthzProof.GuardsTotal
