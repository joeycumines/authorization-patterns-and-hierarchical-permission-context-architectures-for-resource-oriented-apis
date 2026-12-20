module
public import AuthzProof.BindingParts
public import AuthzProof.DecodedSound
public import AuthzProof.ServerCapacity

/-! Binding collects at most two checks from a requirement, and two from a
    guard, for each item. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do

set_option linter.deprecated.syntax false

namespace AuthzProof.BindingTotal
open Triple RequestPaths RequestAddress GuardsTotal BindingReads BindingParts DecodedSound

/-! ## What has been collected -/

/-- A check whose texts are short. -/
def Capped (c : request.Check) : Prop :=
  c.supplied.val.length ≤ 1073741824 ∧ c.permission.key.val.length ≤ 1073741824 ∧
    c.reported.val.length ≤ 1073741824

def AllCapped (cs : List request.Check) : Prop := ∀ c ∈ cs, Capped c
def ItemsCapped (l : List request.Item) : Prop := ∀ it ∈ l, AllCapped it.checks.val

theorem Fresh.capped {p c} (h : Fresh p c) (k : Key p) : Capped c := by
  obtain ⟨rfl, e, s⟩ := h
  unfold Key at k
  exact ⟨by omega, k, e ▸ k⟩

/-- How many checks item `k` has. -/
def load (l : List request.Item) (k : Nat) : Nat := (l[k]?.map fun it => it.checks.val.length).getD 0

/-- Checks grew by at most `n`. -/
structure Extends (n : Nat) (a b : List request.Check) : Prop where
  length : b.length ≤ a.length + n
  capped : AllCapped a → AllCapped b

/-- Item `i` gained at most `n` checks; no other item did. -/
structure Step (i n : Nat) (a b : List request.Item) : Prop where
  load : ∀ k, load b k ≤ load a k + if k = i then n else 0
  capped : ItemsCapped a → ItemsCapped b
  longer : a.length ≤ b.length
  length : b.length ≤ max a.length (i + 1)

/-- Each item below `i` gained at most `n` checks; no other item did. -/
structure Spread (i n : Nat) (a b : List request.Item) : Prop where
  load : ∀ k, load b k ≤ load a k + if k < i then n else 0
  capped : ItemsCapped a → ItemsCapped b
  length : b.length ≤ max a.length i

theorem Extends.refl (n a) : Extends n a a := ⟨by omega, id⟩
theorem Extends.trans {n m a b c} (h : Extends n a b) (g : Extends m b c) : Extends (n + m) a c :=
  ⟨by have := h.length; have := g.length; omega, g.capped ∘ h.capped⟩
theorem Extends.mono {n m a b} (h : Extends n a b) (le : n ≤ m) : Extends m a b :=
  ⟨by have := h.length; omega, h.capped⟩
theorem Extends.push {a c} (h : Capped c) : Extends 1 a (a ++ [c]) :=
  ⟨by simp, fun g x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · exact g x hx
    · simp at hx; exact hx ▸ h⟩

theorem Step.refl (i n a) : Step i n a a := ⟨fun k => by omega, id, Nat.le_refl _, by omega⟩
theorem Step.trans {i n m a b c} (h : Step i n a b) (g : Step i m b c) : Step i (n + m) a c where
  load k := by have := h.load k; have := g.load k; split <;> simp_all <;> omega
  capped := g.capped ∘ h.capped
  longer := Nat.le_trans h.longer g.longer
  length := by have := h.length; have := g.length; omega
theorem Step.mono {i n m a b} (h : Step i n a b) (le : n ≤ m) : Step i m a b where
  load k := by have := h.load k; split <;> simp_all <;> omega
  capped := h.capped
  longer := h.longer
  length := h.length

theorem Spread.refl (n a) : Spread 0 n a a := ⟨fun k => by simp, id, by omega⟩
theorem Spread.step {i n a b c} (h : Spread i n a b) (g : Step i n b c) : Spread (i + 1) n a c where
  load k := by
    have := h.load k; have := g.load k
    grind
  capped := g.capped ∘ h.capped
  length := by have := h.length; have := g.length; omega
theorem Spread.wide {i j n m a b} (h : Spread i n a b) (le : i ≤ j) (more : n ≤ m) : Spread j m a b where
  load k := by
    have := h.load k
    by_cases lt : k < i
    · rw [if_pos lt] at this; rw [if_pos (by omega)]; omega
    · rw [if_neg lt] at this; split <;> omega
  capped := h.capped
  length := by have := h.length; omega
theorem Spread.trans {i n m a b c} (h : Spread i n a b) (g : Spread i m b c) : Spread i (n + m) a c where
  load k := by have := h.load k; have := g.load k; split <;> simp_all <;> omega
  capped := g.capped ∘ h.capped
  length := by have := h.length; have := g.length; omega

theorem load_at {l : List request.Item} {i : Nat} {it} (h : l[i]? = some it) : load l i = it.checks.val.length := by
  simp [load, h]

theorem load_set {l : List request.Item} {i : Nat} (inside : i < l.length) (it : request.Item) (k : Nat) :
    load (l.set i it) k = if k = i then it.checks.val.length else load l k := by
  unfold load
  rw [List.getElem?_set]
  by_cases e : k = i
  · subst e; simp [inside]
  · rw [if_neg (Ne.symm e), if_neg e]

/-- Replacing one item's checks by at most `n` more. -/
theorem Step.set {l : List request.Item} {i n : Nat} {it new : request.Item} (h : l[i]? = some it)
    (e : Extends n it.checks.val new.checks.val) : Step i n l (l.set i new) where
  load k := by
    rw [load_set (List.getElem?_eq_some_iff.mp h).1]
    by_cases k_i : k = i
    · subst k_i; rw [if_pos rfl, if_pos rfl, load_at h]; exact e.length
    · rw [if_neg k_i, if_neg k_i]; omega
  capped g x hx := by
    rcases List.mem_or_eq_of_mem_set hx with hx | rfl
    · exact g x hx
    · exact e.capped (g it (List.mem_of_getElem? h))
  longer := by simp
  length := by simp; omega

def blankItem : request.Item := ⟨alloc.vec.Vec.new _, none, false⟩
theorem Step.blank {l : List request.Item} {i : Nat} (h : l.length ≤ i) : Step i 0 l (l ++ [blankItem]) where
  load k := by
    unfold BindingTotal.load
    rw [List.getElem?_append]
    split
    · omega
    · rcases Nat.lt_or_ge (k - l.length) 1 with lt | ge
      · have e : k - l.length = 0 := by omega
        simp [e, blankItem]
      · simp [List.getElem?_eq_none (l := [blankItem]) (by simpa using ge)]
  capped g x hx := by
    rcases List.mem_append.mp hx with hx | hx
    · exact g x hx
    · simp at hx; subst hx; intro c hc; simp [blankItem] at hc
  longer := by simp
  length := by simp; omega

theorem load_le_of_spread {i n a b} (h : Spread i n a b) (k : Nat) : load b k ≤ load a k + n := by
  have := h.load k; split at this <;> omega
theorem load_le_of_step {i n a b} (h : Step i n a b) (k : Nat) : load b k ≤ load a k + n := by
  have := h.load k; split at this <;> omega

@[spec] theorem ensure_spec (items : alloc.vec.Vec request.Item) (i : Std.Usize) :
    ⦃⌜items.val.length + 1 < UScalarTy.Usize.size ∧ i.val + 2 < UScalarTy.Usize.size⌝⦄ request.ensure_item items i
    ⦃⇓ r => ⌜Step i.val 0 items.val r.2.val ∧ i.val < r.2.val.length⌝⦄ := by
  refine total_iff.mpr fun ⟨few, room⟩ => total (P := True) ?_ trivial
  have size := big
  have walk := loop_total
    (body := fun (s : alloc.vec.Vec request.Item × Std.Usize) => request.ensure_item_loop.body i s.1 s.2)
    (fun s => s.2.val = s.1.val.length ∧ Step i.val 0 items.val s.1.val)
    (fun s => i.val + 1 - s.2.val) (fun r => Step i.val 0 items.val r.val ∧ i.val < r.val.length)
    (by
      rintro ⟨cur, j⟩ ⟨e, step⟩
      have blank := fun (le : cur.val.length ≤ i.val) => step.trans (Step.blank le)
      unfold blankItem at blank
      dsimp only at e step ⊢
      unfold request.ensure_item_loop.body
      mvcgen <;> grind)
    (items, items.len) ⟨by simp, .refl ..⟩ (by simp only [LoopBound.steps]; grind)
  unfold request.ensure_item request.ensure_item_loop
  mvcgen [walk]

/-! ## Guards a write triggers -/

@[spec] theorem push_writer_spec (w : guards.Writer) (i : Std.Usize) (c : request.Check)
    (op : alloc.vec.Vec request.Check) (items : alloc.vec.Vec request.Item) :
    ⦃⌜Capped c ∧ op.val.length + 1 < UScalarTy.Usize.size ∧ items.val.length + 1 < UScalarTy.Usize.size ∧
      i.val + 2 < UScalarTy.Usize.size ∧ load items.val i.val + 1 < UScalarTy.Usize.size⌝⦄
    request.push_writer_check w i c op items
    ⦃⇓ r => ⌜Extends 1 op.val r.1.val ∧ Step i.val 1 items.val r.2.val ∧
      (w.binding.per_item = true → r.1 = op) ∧ (w.binding.per_item = false → r.2 = items)⌝⦄ := by
  refine total_iff.mpr fun ⟨capped, room, few, small, light⟩ => total (P := True) ?_ trivial
  have push := fun a => Extends.push (a := a) capped
  have onto : ∀ (l : List request.Item) it (v : alloc.vec.Vec request.Check), Step i.val 0 items.val l →
      l[i.val]? = some it → v.val = it.checks.val ++ [c] →
      Step i.val 1 items.val (l.set i.val { it with checks := v }) := by
    intro l it v s h e
    have := s.trans (Step.set (n := 1) (new := { it with checks := v }) h (by rw [e]; exact push _))
    simpa using this
  have room' : ∀ (l : List request.Item) it, Step i.val 0 items.val l → l[i.val]? = some it →
      it.checks.val.length + 1 < UScalarTy.Usize.size := by
    intro l it s h
    have := load_le_of_step s i.val; rw [load_at h] at this; omega
  have keep := Extends.refl 1 op.val
  have same := Step.refl i.val 1 items.val
  unfold request.push_writer_check
  mvcgen <;> grind

@[spec] theorem writer_guards_spec (m : request.Message) (w : guards.Writer) (i : Std.Usize)
    (upsert : Bool) (gs : Slice descriptor.Permission) (t : name.Text) (op : alloc.vec.Vec request.Check)
    (items : alloc.vec.Vec request.Item) (aliases : Slice alias.Alias) :
    ⦃⌜(∀ g ∈ gs.val, Key g) ∧ t.val.length ≤ 16777216 ∧ Aliases aliases.val ∧
      op.val.length + 2 * gs.val.length + 1 < UScalarTy.Usize.size ∧ items.val.length ≤ 268435456 ∧
      i.val ≤ 268435456 ∧ load items.val i.val + 2 * gs.val.length + 1 < UScalarTy.Usize.size⌝⦄
    request.apply_writer_guards m w i upsert gs t op items aliases
    ⦃⇓ r => ⌜Extends (2 * gs.val.length) op.val r.1.val ∧ Step i.val (2 * gs.val.length) items.val r.2.val ∧
      (w.binding.per_item = true → r.1 = op) ∧ (w.binding.per_item = false → r.2 = items)⌝⦄ := by
  refine total_iff.mpr fun ⟨keys, short, names, room, few, small, light⟩ => total (P := True) ?_ trivial
  have size := big
  have capped : ∀ p c, p ∈ gs.val → Made p t.val c → Capped c := by
    intro p c hp made
    exact Fresh.capped ⟨made.1, made.2.1, by rw [made.2.2]; exact short⟩ (keys p hp)
  have walk := loop_total
    (body := fun (s : guards.Writer × alloc.vec.Vec request.Check × alloc.vec.Vec request.Item × Std.Usize) =>
      request.apply_writer_guards_loop.body m i upsert gs t aliases s.1 s.2.1 s.2.2.1 s.2.2.2)
    (fun s => s.2.2.2.val ≤ gs.val.length ∧ s.1.binding.per_item = w.binding.per_item ∧
      Extends (2 * s.2.2.2.val) op.val s.2.1.val ∧ Step i.val (2 * s.2.2.2.val) items.val s.2.2.1.val ∧
      (w.binding.per_item = true → s.2.1 = op) ∧ (w.binding.per_item = false → s.2.2.1 = items))
    (fun s => gs.val.length - s.2.2.2.val)
    (fun r => Extends (2 * gs.val.length) op.val r.1.val ∧ Step i.val (2 * gs.val.length) items.val r.2.val ∧
      (w.binding.per_item = true → r.1 = op) ∧ (w.binding.per_item = false → r.2 = items))
    (by
      rintro ⟨w', op', items', j⟩ ⟨hj, per, ext, step, same, still⟩
      dsimp only at hj per ext step same still ⊢
      have l1 := ext.length
      have l2 := step.length
      have l3 := load_le_of_step step i.val
      have once : ∀ op1 (items1 : alloc.vec.Vec request.Item), Extends 1 op'.val op1 → Step i.val 1 items'.val items1.val →
          op1.length ≤ op'.val.length + 1 ∧ items1.val.length ≤ max items'.val.length (i.val + 1) ∧
          load items1.val i.val ≤ load items'.val i.val + 1 ∧
          Extends (2 * (j.val + 1)) op.val op1 ∧ Step i.val (2 * (j.val + 1)) items.val items1.val := by
        intro op1 items1 e s
        exact ⟨e.length, s.length, load_le_of_step s i.val, (ext.trans e).mono (by omega), (step.trans s).mono (by omega)⟩
      have twice : ∀ op1 op2 items1 items2, Extends 1 op'.val op1 → Step i.val 1 items'.val items1 →
          Extends 1 op1 op2 → Step i.val 1 items1 items2 →
          Extends (2 * (j.val + 1)) op.val op2 ∧ Step i.val (2 * (j.val + 1)) items.val items2 := by
        intro op1 op2 items1 items2 e s e' s'
        exact ⟨((ext.trans e).trans e').mono (by omega), ((step.trans s).trans s').mono (by omega)⟩
      unfold request.apply_writer_guards_loop.body
      mvcgen <;> grind [→ List.mem_of_getElem?])
    (w, op, items, ⟨0, by decide⟩) ⟨by simp, rfl, .refl .., .refl .., fun _ => rfl, fun _ => rfl⟩
    (by simp only [LoopBound.steps]; grind)
  unfold request.apply_writer_guards request.apply_writer_guards_loop
  mvcgen [walk] <;> grind

/-- The guards of one write, for each name it supplies. -/
theorem writer_names_total (m : request.Message) (w : guards.Writer) (i : Std.Usize)
    (upsert : Bool) (gs : Slice descriptor.Permission) (ts : Slice name.Text) (op : alloc.vec.Vec request.Check)
    (items : alloc.vec.Vec request.Item) (aliases : Slice alias.Alias) (n : Nat) :
    ⦃⌜(∀ g ∈ gs.val, Key g) ∧ (∀ t ∈ ts.val, t.val.length ≤ 16777216) ∧ Aliases aliases.val ∧
      ts.val.length * (2 * gs.val.length) ≤ n ∧
      op.val.length + n + 1 < UScalarTy.Usize.size ∧ items.val.length ≤ 268435456 ∧
      i.val < 268435456 ∧ load items.val i.val + n + 1 < UScalarTy.Usize.size⌝⦄
    request.apply_writer_names m w i upsert gs ts op items aliases
    ⦃⇓ r => ⌜Extends n op.val r.1.val ∧ Step i.val n items.val r.2.val ∧
      (w.binding.per_item = true → r.1 = op) ∧ (w.binding.per_item = false → r.2 = items)⌝⦄ := by
  refine total_iff.mpr fun ⟨keys, short, names, much, room, few, small, light⟩ => total (P := True) ?_ trivial
  have size := big
  generalize hg : 2 * gs.val.length = g at much
  have walk := loop_total
    (body := fun (s : core.slice.iter.Iter name.Text × alloc.vec.Vec request.Check × alloc.vec.Vec request.Item) =>
      request.apply_writer_names_loop.body m w i upsert gs aliases s.1 s.2.1 s.2.2)
    (fun s => ∃ k, k + s.1.remaining.length = ts.val.length ∧ (∀ t ∈ s.1.remaining, t ∈ ts.val) ∧
      Extends (k * g) op.val s.2.1.val ∧ Step i.val (k * g) items.val s.2.2.val ∧
      (w.binding.per_item = true → s.2.1 = op) ∧ (w.binding.per_item = false → s.2.2 = items))
    (fun s => s.1.remaining.length)
    (fun r => Extends n op.val r.1.val ∧ Step i.val n items.val r.2.val ∧
      (w.binding.per_item = true → r.1 = op) ∧ (w.binding.per_item = false → r.2 = items))
    (by
      rintro ⟨it, op', items'⟩ ⟨k, count, among, ext, step, same, still⟩
      dsimp only at count among ext step same still ⊢
      have le : k * g ≤ n := Nat.le_trans (Nat.mul_le_mul_right g (by omega)) much
      have more : k < ts.val.length → k * g + g ≤ n := fun h => by
        have := Nat.mul_le_mul_right g (show k + 1 ≤ ts.val.length from h)
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      have l1 := ext.length
      have l2 := step.length
      have l3 := load_le_of_step step i.val
      have next : ∀ a b, Extends (2 * gs.val.length) op'.val a → Step i.val (2 * gs.val.length) items'.val b →
          Extends ((k + 1) * g) op.val a ∧ Step i.val ((k + 1) * g) items.val b := by
        intro a b e s
        rw [hg] at e s
        rw [Nat.add_mul, Nat.one_mul]; exact ⟨ext.trans e, step.trans s⟩
      have done := ext.mono le
      have done' := step.mono le
      unfold request.apply_writer_names_loop.body
      mvcgen <;> grind)
    (⟨ts.val⟩, op, items) ⟨0, by simp, fun _ h => h, by simpa using .refl .., by simpa using .refl .., fun _ => rfl, fun _ => rfl⟩
    (Nat.lt_succ_self _)
  unfold request.apply_writer_names request.apply_writer_names_loop
  mvcgen [walk] <;> grind

@[spec] theorem apply_names_spec (m : request.Message) (w : guards.Writer) (i : Std.Usize)
    (upsert : Bool) (gs : Slice descriptor.Permission) (ts : Slice name.Text) (op : alloc.vec.Vec request.Check)
    (items : alloc.vec.Vec request.Item) (aliases : Slice alias.Alias) :
    ⦃⌜(∀ g ∈ gs.val, Key g) ∧ (∀ t ∈ ts.val, t.val.length ≤ 16777216) ∧ Aliases aliases.val ∧
      op.val.length + ts.val.length * (2 * gs.val.length) + 1 < UScalarTy.Usize.size ∧ items.val.length ≤ 268435456 ∧
      i.val < 268435456 ∧ load items.val i.val + ts.val.length * (2 * gs.val.length) + 1 < UScalarTy.Usize.size⌝⦄
    request.apply_writer_names m w i upsert gs ts op items aliases
    ⦃⇓ r => ⌜Extends (ts.val.length * (2 * gs.val.length)) op.val r.1.val ∧
      Step i.val (ts.val.length * (2 * gs.val.length)) items.val r.2.val ∧
      (w.binding.per_item = true → r.1 = op) ∧ (w.binding.per_item = false → r.2 = items)⌝⦄ :=
  total_iff.mpr fun ⟨a, b, c, d⟩ => total (writer_names_total m w i upsert gs ts op items aliases _) ⟨a, b, c, Nat.le_refl _, d⟩

/-- At most this many guards are declared for a method's write. -/
def guardCount (d : descriptor.Method) : Nat := d.writer.elim 0 fun w => size w.shape.messages.val

@[spec] theorem writer_step_spec (m : request.Message) (d : descriptor.Method) (i : Std.Usize)
    (op : alloc.vec.Vec request.Check) (items : alloc.vec.Vec request.Item) (aliases : Slice alias.Alias)
    (w : guards.Writer) (here : d.writer = some w) :
    ⦃⌜Sound m ∧ WriterReady w ∧ Aliases aliases.val ∧
      op.val.length + 4 * size w.shape.messages.val + 1 < UScalarTy.Usize.size ∧ items.val.length ≤ 268435456 ∧
      i.val < 268435456 ∧ load items.val i.val + 4 * size w.shape.messages.val + 1 < UScalarTy.Usize.size⌝⦄
    request.apply_writer_step m d i op items aliases
    ⦃⇓ r => ⌜Extends (2 * size w.shape.messages.val) op.val r.2.1.val ∧
      Step i.val (4 * size w.shape.messages.val) items.val r.2.2.val ∧
      (w.binding.per_item = true → r.2.1 = op) ∧ (w.binding.per_item = false → r.2.2 = items)⌝⦄ := by
  refine total_iff.mpr fun ⟨sound, ready, names, room, few, small, light⟩ => total (P := True) ?_ trivial
  have shape := ready.shape
  have keys := ready.keys
  have ext := fun n a b (h : Extends n a b) (le : n ≤ 2 * size w.shape.messages.val) => h.mono le
  have step := fun n a b (h : Step i.val n a b) (le : n ≤ 4 * size w.shape.messages.val) => h.mono le
  have none := Extends.refl (2 * size w.shape.messages.val) op.val
  have once : ∀ a b : Nat, a = 1 → b ≤ size w.shape.messages.val → a * (2 * b) ≤ 2 * size w.shape.messages.val := by
    intro a b h le; subst h; omega
  have most : ∀ a b : Nat, a = 1 ∨ a = 2 → b ≤ size w.shape.messages.val → a * (2 * b) ≤ 4 * size w.shape.messages.val := by
    intro a b h le; rcases h with rfl | rfl <;> omega
  unfold request.apply_writer_step
  simp only [here]
  mvcgen <;> grind

@[spec] theorem apply_writer_spec (m : request.Message) (d : descriptor.Method)
    (op : alloc.vec.Vec request.Check) (items : alloc.vec.Vec request.Item) (aliases : Slice alias.Alias) :
    ⦃⌜Sound m ∧ Ready d ∧ Aliases aliases.val ∧
      op.val.length + 4 * guardCount d + 1 < UScalarTy.Usize.size ∧ items.val.length ≤ 268435456 ∧
      ∀ k, load items.val k + 4 * guardCount d + 1 < UScalarTy.Usize.size⌝⦄
    request.apply_writer m d op items aliases
    ⦃⇓ r => ⌜Extends (2 * guardCount d) op.val r.2.1.val ∧
      Spread 268435456 (4 * guardCount d) items.val r.2.2.val⌝⦄ := by
  refine total_iff.mpr fun ⟨sound, ready, names, room, few, light⟩ => total (P := True) ?_ trivial
  have size := big
  have batch := ready.batch
  unfold request.apply_writer request.apply_writer_loop
  cases here : d.writer with
  | none =>
    simp only
    have a := Extends.refl (2 * guardCount d) op.val
    have b := (Spread.refl 0 items.val).wide (j := 268435456) (m := 4 * guardCount d) (by omega) (by omega)
    mvcgen
  | some w =>
    simp only
    have writer := ready.writer w here
    have body := writer.body
    have same : guardCount d = GuardsTotal.size w.shape.messages.val := by simp [guardCount, here]
    rw [same] at room light ⊢
    generalize hg : GuardsTotal.size w.shape.messages.val = g at room light ⊢
    have one := writer_step_spec m d (w := w) (here := here)
    rw [hg] at one
    have walk (count : Std.Usize) (limit : count.val ≤ 268435456) (single : w.binding.per_item = false → count.val = 1) :=
      loop_total
      (body := fun (s : alloc.vec.Vec request.Check × alloc.vec.Vec request.Item × Bool × Std.Usize) =>
        request.apply_writer_loop.body m d.rpc d.input d.disposition d.effect d.requirements d.address d.batch
          d.item_filter d.server_streaming (some w) aliases count w.binding.per_item s.1 s.2.1 s.2.2.1 s.2.2.2)
      (fun s => s.2.2.2.val ≤ count.val ∧ Extends (2 * g) op.val s.1.val ∧
        (s.2.2.2.val = 0 ∨ w.binding.per_item = true → s.1 = op) ∧ Spread s.2.2.2.val (4 * g) items.val s.2.1.val)
      (fun s => count.val - s.2.2.2.val)
      (fun r => Extends (2 * g) op.val r.2.1.val ∧ Spread 268435456 (4 * g) items.val r.2.2.val)
      (by
        rintro ⟨op', items', bad, i⟩ ⟨hi, ext, still, spread⟩
        dsimp only at hi ext still spread ⊢
        have one := one i op' items' aliases
        rw [← here]
        have l1 := spread.length
        have l2 := spread.load i.val
        have l3 := light i.val
        have next : ∀ it (l : List request.Item), l[i.val]? = some it → Step i.val (4 * g) items'.val l →
            Spread (i.val + 1) (4 * g) items.val (l.set i.val { it with invalid := true }) := by
          intro it l h s
          exact spread.step (Step.mono (n := 4 * g + 0) (s.trans (Step.set (n := 0) h (.refl ..))) (by omega))
        have marked : ∀ it (l l' : List request.Item), Step i.val (4 * g) items'.val l → Step i.val 0 l l' → l'[i.val]? = some it →
            Spread (i.val + 1) (4 * g) items.val (l'.set i.val { it with invalid := true }) :=
          fun it l l' s s' h => next it l' h (s.trans s')
        have next' : ∀ l : List request.Item, Step i.val (4 * g) items'.val l → Spread (i.val + 1) (4 * g) items.val l :=
          fun l s => spread.step s
        have last := spread.wide (j := 268435456) (m := 4 * g) (by omega) (by omega)
        have grown : ∀ l : List request.Item, Step i.val (4 * g) items'.val l → l.length ≤ 268435457 := by
          intro l s; have := s.length; omega
        have whole : (⟨d.rpc, d.input, d.disposition, d.effect, d.requirements, d.address, d.batch, d.item_filter,
            d.server_streaming, d.writer⟩ : descriptor.Method) = d := rfl
        unfold request.apply_writer_loop.body
        simp only [whole]
        mvcgen [one, -writer_step_spec] <;> grind)
      (op, items, false, ⟨0, by decide⟩)
      ⟨by simp, .refl .., fun _ => rfl, Spread.wide (Spread.refl 0 _) (by simp) (by omega)⟩
      (by simp only [LoopBound.steps]; grind)
    mvcgen [walk] <;> grind

/-! ## Requirements -/

@[spec] theorem item_checks_spec (m : request.Message) (d : descriptor.Method) (r : descriptor.Requirement)
    (c : name.Text) (i : Std.Usize) (items : alloc.vec.Vec request.Item) (aliases : Slice alias.Alias) :
    ⦃⌜Sound m ∧ RequirementReady r ∧ Aliases aliases.val ∧ c.val.length ≤ 67108864 ∧ i.val < items.val.length ∧
      load items.val i.val + 3 < UScalarTy.Usize.size⌝⦄
    request.bind_item_checks m d r c i items aliases ⦃⇓ o => ⌜Step i.val 2 items.val o.val⌝⦄ := by
  refine total_iff.mpr fun ⟨sound, ready, names, short, inside, light⟩ => total (P := True) ?_ trivial
  obtain ⟨permission, ⟨target, patterns, per, open_⟩, condition⟩ := r
  have size := big
  have bound := ready.binding
  have key := ready.key
  dsimp only at bound key
  have path : ∀ p, pathOf target = some p → p.val.length ≤ 67108864 := bound
  have onto : ∀ n (l : List request.Item) it (v : alloc.vec.Vec request.Check) c, Step i.val n items.val l →
      l[i.val]? = some it → Capped c → v.val = it.checks.val ++ [c] →
      Step i.val (n + 1) items.val (l.set i.val { it with checks := v }) := by
    intro n l it v c s h good e
    exact s.trans (Step.set (n := 1) (new := { it with checks := v }) h (by rw [e]; exact Extends.push good))
  have room : ∀ n (l : List request.Item) it, Step i.val n items.val l → l[i.val]? = some it →
      it.checks.val.length ≤ load items.val i.val + n := by
    intro n l it s h
    have := load_le_of_step s i.val; rwa [load_at h] at this
  have start := Step.refl i.val 0 items.val
  have walk (values : alloc.vec.Vec name.Text) (two : values.val.length = 1 ∨ values.val.length = 2)
      (small : ∀ t ∈ values.val, t.val.length ≤ 16777216) := loop_total
    (body := fun (s : core.slice.iter.Iter name.Text × alloc.vec.Vec request.Item) =>
      request.bind_item_checks_loop.body m permission target patterns per
        open_ i aliases s.1 s.2)
    (fun s => (∀ t ∈ s.1.remaining, t.val.length ≤ 16777216) ∧ s.1.remaining.length ≤ 2 ∧
      Step i.val (2 - s.1.remaining.length) items.val s.2.val)
    (fun s => s.1.remaining.length) (fun o => Step i.val 2 items.val o.val)
    (by
      rintro ⟨it, cur⟩ ⟨small, few, step⟩
      dsimp only at small few step ⊢
      have longer := step.longer
      have capped : ∀ t c, t ∈ it.remaining → Made permission t.val c → Capped c := by
        intro t c ht made
        exact Fresh.capped ⟨made.1, made.2.1, by rw [made.2.2]; exact small t ht⟩ key
      have done := step.mono (m := 2) (by omega)
      have room := room (2 - it.remaining.length) cur.val
      have next : ∀ (t : name.Text) l (x : request.Item × (request.Item → alloc.vec.Vec request.Item))
          (v : alloc.vec.Vec request.Check) c, it.remaining = t :: l →
          cur.val[i.val]? = some x.1 → (∀ y, (x.2 y).val = cur.val.set i.val y) → Made permission t.val c →
          v.val = x.1.checks.val ++ [c] →
          ((∀ u ∈ l, u.val.length ≤ 16777216) ∧ l.length ≤ 2 ∧
            Step i.val (2 - l.length) items.val (x.2 { x.1 with checks := v }).val) ∧
            l.length < it.remaining.length := by
        intro t l x v c e h whole made eq
        rw [whole]
        have good := capped t c (by simp [e]) made
        have more := onto _ _ _ v c step h good eq
        rw [e] at few small more ⊢
        simp only [List.length_cons] at few more ⊢
        have same : 2 - (l.length + 1) + 1 = 2 - l.length := by omega
        rw [same] at more
        exact ⟨⟨fun u hu => small u (List.mem_cons_of_mem _ hu), by omega, more⟩, by omega⟩
      have first : ∀ t l, it.remaining = t :: l → t.val.length ≤ 16777216 := fun t l e => small t (by simp [e])
      clear onto capped start path
      unfold request.bind_item_checks_loop.body
      mvcgen <;> grind)
    (⟨values.deref.val⟩, items)
    ⟨small, by simp; omega, Step.mono (Step.refl i.val 0 _) (by omega)⟩ (Nat.lt_succ_self _)
  have fresh : ∀ c, Fresh permission c → Capped c := fun c h => Fresh.capped h key
  have done : ∀ l, Step i.val 1 items.val l → Step i.val 2 items.val l := fun l h => h.mono (by omega)
  have onto := onto 0 items.val
  have room := room 0 items.val
  unfold request.bind_item_checks request.bind_item_checks_loop
  mvcgen [walk] <;> grind

@[spec] theorem collect_requirement_spec (m : request.Message) (d : descriptor.Method) (r : descriptor.Requirement)
    (op : alloc.vec.Vec request.Check) (items : alloc.vec.Vec request.Item) (aliases : Slice alias.Alias) :
    ⦃⌜Sound m ∧ (∀ b, d.batch = some b → BatchReady b) ∧ RequirementReady r ∧ Aliases aliases.val ∧
      op.val.length + 1 < UScalarTy.Usize.size ∧ items.val.length ≤ 268435456 ∧
      ∀ k, load items.val k + 3 < UScalarTy.Usize.size⌝⦄
    request.collect_requirement m d r op items aliases
    ⦃⇓ o => ⌜Extends 1 op.val o.1.val ∧ Spread 268435456 2 items.val o.2.val⌝⦄ := by
  refine total_iff.mpr fun ⟨sound, batch, ready, names, room, few, light⟩ => total (P := True) ?_ trivial
  obtain ⟨permission, ⟨target, patterns, per, open_⟩, condition⟩ := r
  have size := big
  have bound := ready.binding
  have key := ready.key
  dsimp only at bound key
  have walk (c : name.Text) (short : c.val.length ≤ 67108864) (count : Std.Usize) (limit : count.val ≤ 268435456) :=
    loop_total
    (body := fun (s : alloc.vec.Vec request.Item × Std.Usize) =>
      request.collect_requirement_loop.body m d permission target patterns per
        open_ condition aliases c count s.1 s.2)
    (fun s => s.2.val ≤ count.val ∧ Spread s.2.val 2 items.val s.1.val) (fun s => count.val - s.2.val)
    (fun o => Spread 268435456 2 items.val o.val)
    (by
      rintro ⟨cur, i⟩ ⟨hi, spread⟩
      dsimp only at hi spread ⊢
      have l1 := spread.length
      have l2 := spread.load i.val
      have l3 := light i.val
      have l4 : ∀ l, Step i.val 0 cur.val l → load l i.val + 3 < UScalarTy.Usize.size := by
        intro l s; have := s.load i.val; simp at this l2; omega
      have next : ∀ a b : List request.Item, Step i.val 0 cur.val a → Step i.val 2 a b →
          Spread (i.val + 1) 2 items.val b := fun a b s t => spread.step (by simpa using s.trans t)
      have next' : ∀ a : List request.Item, Step i.val 0 cur.val a → Spread (i.val + 1) 2 items.val a :=
        fun a s => spread.step (s.mono (by omega))
      have last := spread.wide (j := 268435456) (m := 2) (by omega) (by omega)
      unfold request.collect_requirement_loop.body
      mvcgen <;> grind)
    (items, ⟨0, by decide⟩) ⟨by simp, Spread.wide (Spread.refl 0 _) (by simp) (by omega)⟩
    (by simp only [LoopBound.steps]; grind)
  have fresh : ∀ c, Fresh permission c → Extends 1 op.val (op.val ++ [c]) :=
    fun c h => .push (Fresh.capped h key)
  have empty : ∀ c : request.Check, c.permission = permission → c.reported = permission.key → c.supplied.val = [] →
      Extends 1 op.val (op.val ++ [c]) :=
    fun c a b s => .push (Fresh.capped ⟨a, b, by simp [s]⟩ key)
  have same := Extends.refl 1 op.val
  have still := (Spread.refl 0 items.val).wide (j := 268435456) (m := 2) (by omega) (by omega)
  unfold request.collect_requirement request.collect_requirement_loop
  mvcgen [walk] <;> grind

/-! ## After the checks are collected -/

@[spec] theorem reserve_spec (m : request.Message) (d : descriptor.Method) (items : alloc.vec.Vec request.Item) :
    ⦃⌜Sound m ∧ (∀ b, d.batch = some b → BatchReady b) ∧ items.val.length ≤ 268435456⌝⦄
    request.reserve_items m d items ⦃⇓ r => ⌜Spread 268435456 0 items.val r.val⌝⦄ := by
  refine total_iff.mpr fun ⟨sound, batch, few⟩ => total (P := True) ?_ trivial
  have size := big
  have items_short := fun b h => (batch b h).items
  have same := (Spread.refl 0 items.val).wide (j := 268435456) (m := 0) (by omega) (by omega)
  have one : ∀ i l, i < 268435456 → Step i 0 items.val l → Spread 268435456 0 items.val l := by
    intro i l h s
    exact ⟨fun k => by have := s.load k; split <;> simp_all, s.capped, by have := s.length; omega⟩
  unfold request.reserve_items
  mvcgen <;> grind

@[spec] theorem name_item_spec (items : alloc.vec.Vec request.Item) (i : Std.Usize) (a : request.Address) :
    ⦃⌜items.val.length + 1 < UScalarTy.Usize.size ∧ i.val + 2 < UScalarTy.Usize.size⌝⦄ request.name_item items i a
    ⦃⇓ r => ⌜Step i.val 0 items.val r.val⌝⦄ := by
  have next : ∀ it (l : List request.Item), l[i.val]? = some it → Step i.val 0 items.val l →
      Step i.val 0 items.val (l.set i.val { it with address := some a }) := by
    intro it l h s
    exact Step.mono (n := 0 + 0) (s.trans (Step.set (n := 0) h (.refl ..))) (by omega)
  unfold request.name_item
  mvcgen <;> grind

@[spec] theorem item_address_spec (m : request.Message) (d : descriptor.Method) (b : descriptor.Binding)
    (c : name.Text) (i : Std.Usize) (aliases : Slice alias.Alias) :
    ⦃⌜Sound m ∧ Bound b ∧ c.val.length ≤ 67108864 ∧ Aliases aliases.val ∧ 0 < d.requirements.val.length⌝⦄
    request.item_address m d b c i aliases ⦃⇓ _ => ⌜True⌝⦄ := by
  have size := big
  unfold request.item_address
  mvcgen <;> grind [Bound, → List.mem_of_getElem?]

@[spec] theorem name_items_spec (m : request.Message) (d : descriptor.Method) (b : descriptor.Binding)
    (c : name.Text) (items : alloc.vec.Vec request.Item) (aliases : Slice alias.Alias) :
    ⦃⌜Sound m ∧ (∀ b, d.batch = some b → BatchReady b) ∧ Bound b ∧ c.val.length ≤ 67108864 ∧
      Aliases aliases.val ∧ 0 < d.requirements.val.length ∧ items.val.length ≤ 268435456⌝⦄
    request.name_items m d b c items aliases ⦃⇓ r => ⌜Spread 268435456 0 items.val r.val⌝⦄ := by
  refine total_iff.mpr fun ⟨sound, batch, bound, short, names, some_req, few⟩ => total (P := True) ?_ trivial
  have size := big
  have walk (count : Std.Usize) (limit : count.val ≤ 268435456) := loop_total
    (body := fun (s : alloc.vec.Vec request.Item × Std.Usize) =>
      request.name_items_loop.body m d b c aliases count s.1 s.2)
    (fun s => s.2.val ≤ count.val ∧ Spread s.2.val 0 items.val s.1.val) (fun s => count.val - s.2.val)
    (fun o => Spread 268435456 0 items.val o.val)
    (by
      rintro ⟨cur, i⟩ ⟨hi, spread⟩
      dsimp only at hi spread ⊢
      have l1 := spread.length
      have next : ∀ l, Step i.val 0 cur.val l → Spread (i.val + 1) 0 items.val l := fun l s => spread.step s
      have last := spread.wide (j := 268435456) (m := 0) (by omega) (by omega)
      unfold request.name_items_loop.body
      mvcgen <;> grind)
    (items, ⟨0, by decide⟩) ⟨by simp, .refl ..⟩ (by simp only [LoopBound.steps]; grind)
  unfold request.name_items request.name_items_loop
  mvcgen [walk] <;> grind

@[spec] theorem addresses_spec (m : request.Message) (d : descriptor.Method)
    (items : alloc.vec.Vec request.Item) (aliases : Slice alias.Alias) :
    ⦃⌜Sound m ∧ Ready d ∧ Aliases aliases.val ∧ items.val.length ≤ 268435456⌝⦄
    request.bind_item_addresses m d items aliases ⦃⇓ r => ⌜Spread 268435456 0 items.val r.val⌝⦄ := by
  refine total_iff.mpr fun ⟨sound, ready, names, few⟩ => total (P := True) ?_ trivial
  have batch := ready.batch
  have address := ready.address
  have some_part : ∀ l : List descriptor.Requirement, ¬l.isEmpty = true → 0 < l.length := by intro l; cases l <;> simp
  have same := (Spread.refl 0 items.val).wide (j := 268435456) (m := 0) (by omega) (by omega)
  unfold request.bind_item_addresses
  mvcgen <;> grind

/-! ## Reporting an update -/

@[spec] theorem any_indirect_spec (cs : Slice request.Check) :
    ⦃⌜True⌝⦄ request.any_indirect cs ⦃⇓ _ => ⌜True⌝⦄ := by
  have walk := loop_total (body := fun it => request.any_indirect_loop.body it)
    (fun _ => True) (fun it => it.remaining.length) (fun _ => True)
    (by intro it _; unfold request.any_indirect_loop.body; mvcgen <;> grind)
    ⟨cs.val⟩ trivial (Nat.lt_succ_self _)
  unfold request.any_indirect request.any_indirect_loop
  mvcgen [walk]

@[spec] theorem method_key_spec (d : descriptor.Method) :
    ⦃⌜∀ r ∈ d.requirements.val, Key r.permission⌝⦄ server.method_key d
    ⦃⇓ k => ⌜k.val.length ≤ 1073741824⌝⦄ := by
  refine total_iff.mpr fun keys => total (P := True) ?_ trivial
  unfold Key at keys
  have walk (none : name.Text) (empty : none.val = []) := loop_total
    (body := fun (s : core.slice.iter.Iter descriptor.Requirement × name.Text × Bool × name.Text × Bool) =>
      server.method_key_loop.body s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2)
    (fun s => (∀ r ∈ s.1.remaining, r.permission.key.val.length ≤ 1073741824) ∧
      s.2.1.val.length ≤ 1073741824 ∧ s.2.2.2.1.val.length ≤ 1073741824)
    (fun s => s.1.remaining.length)
    (fun r => r.1.val.length ≤ 1073741824 ∧ r.2.2.1.val.length ≤ 1073741824)
    (by
      rintro ⟨it, a, b, c, e⟩ ⟨keys, ha, hc⟩
      dsimp only at keys ha hc ⊢
      unfold server.method_key_loop.body
      mvcgen <;> grind)
    (⟨d.requirements.deref.val⟩, none, false, none, false) ⟨keys, by simp [empty], by simp [empty]⟩
    (Nat.lt_succ_self _)
  unfold server.method_key server.method_key_loop
  mvcgen [walk] <;> grind

@[spec] theorem report_update_spec (d : descriptor.Method) (cs : alloc.vec.Vec request.Check) :
    ⦃⌜∀ r ∈ d.requirements.val, Key r.permission⌝⦄ request.report_update d cs
    ⦃⇓ r => ⌜Extends 0 cs.val r.val⌝⦄ := by
  refine total_iff.mpr fun keys => total (P := True) ?_ trivial
  have len := cs.bound
  have set : ∀ (key : name.Text) (l : List request.Check) i c, key.val.length ≤ 1073741824 → l[i]? = some c →
      Extends 0 cs.val l → Extends 0 cs.val (l.set i { c with reported := key }) := by
    intro key l i c small h e
    refine ⟨by have := e.length; simpa using this, fun g x hx => ?_⟩
    rcases List.mem_or_eq_of_mem_set hx with hx | rfl
    · exact e.capped g x hx
    · have := e.capped g c (List.mem_of_getElem? h)
      exact ⟨this.1, this.2.1, small⟩
  have walk (key : name.Text) (small : key.val.length ≤ 1073741824) := loop_total
    (body := fun (s : alloc.vec.Vec request.Check × Std.Usize) => request.report_update_loop.body key s.1 s.2)
    (fun s => s.1.val.length = cs.val.length ∧ s.2.val ≤ cs.val.length ∧ Extends 0 cs.val s.1.val)
    (fun s => cs.val.length - s.2.val) (fun r => Extends 0 cs.val r.val)
    (by
      rintro ⟨cur, i⟩ ⟨same, hi, e⟩
      have set := set key cur.val i.val
      dsimp only at same hi e ⊢
      unfold request.report_update_loop.body
      mvcgen <;> grind)
    (cs, ⟨0, by decide⟩) ⟨rfl, by simp, .refl ..⟩ (by simp only [LoopBound.steps]; grind)
  have same := Extends.refl 0 cs.val
  unfold request.report_update request.report_update_loop
  mvcgen [walk] <;> grind

@[spec] theorem report_items_spec (m : request.Message) (d : descriptor.Method) (items : alloc.vec.Vec request.Item) :
    ⦃⌜Sound m ∧ Ready d ∧ items.val.length ≤ 268435456⌝⦄ request.report_item_updates m d items
    ⦃⇓ r => ⌜Spread 268435456 0 items.val r.val⌝⦄ := by
  refine total_iff.mpr fun ⟨sound, ready, few⟩ => total (P := True) ?_ trivial
  have size := big
  have keys := fun r h => (ready.requirements r h).key
  have bodies := fun w h => (ready.writer w h).body
  have walk (w : guards.Writer) (body : w.body.val.length ≤ 67108864) := loop_total
    (body := fun (s : alloc.vec.Vec request.Item × Std.Usize) =>
      request.report_each_update_loop.body m d w s.1 s.2)
    (fun s => s.1.val.length = items.val.length ∧ s.2.val ≤ items.val.length ∧ Spread s.2.val 0 items.val s.1.val)
    (fun s => items.val.length - s.2.val) (fun r => Spread 268435456 0 items.val r.val)
    (by
      rintro ⟨cur, i⟩ ⟨same, hi, spread⟩
      dsimp only at same hi spread ⊢
      have still : Spread (i.val + 1) 0 items.val cur.val := spread.step (.refl ..)
      have next : ∀ (x : request.Item) (v : alloc.vec.Vec request.Check), cur.val[i.val]? = some x →
          Extends 0 x.checks.val v.val → Spread (i.val + 1) 0 items.val (cur.val.set i.val { x with checks := v }) :=
        fun x v h e => spread.step (Step.set h e)
      have last := spread.wide (j := 268435456) (m := 0) (by omega) (by omega)
      unfold request.report_each_update_loop.body request.report_item_update
      mvcgen <;> grind)
    (items, ⟨0, by decide⟩) ⟨rfl, by simp, .refl ..⟩ (by simp only [LoopBound.steps]; grind)
  have same := (Spread.refl 0 items.val).wide (j := 268435456) (m := 0) (by omega) (by omega)
  unfold request.report_item_updates request.report_each_update request.report_each_update_loop
  mvcgen [walk] <;> grind

/-! ## The operation's own names -/

@[spec] theorem batch_parent_spec (m : request.Message) (d : descriptor.Method) (aliases : Slice alias.Alias) :
    ⦃⌜Sound m ∧ Ready d ∧ Aliases aliases.val⌝⦄ request.batch_parent m d aliases
    ⦃⇓ r => ⌜∀ c, r = some c → Capped c⌝⦄ := by
  refine total_iff.mpr fun ⟨sound, ready, names⟩ => total (P := True) ?_ trivial
  have parent := fun b h => (ready.batch b h).parent
  have keys : ∀ (i : Nat) r, d.requirements.val[i]? = some r → ∀ c, Fresh r.permission c → Capped c :=
    fun i r h c f => Fresh.capped f (ready.requirements r (List.mem_of_getElem? h)).key
  have some_part : ∀ l : List descriptor.Requirement, ¬l.isEmpty = true → 0 < l.length := by intro l; cases l <;> simp
  unfold request.batch_parent
  mvcgen <;> grind

@[spec] theorem singular_spec (m : request.Message) (d : descriptor.Method) (aliases : Slice alias.Alias) :
    ⦃⌜Sound m ∧ Ready d ∧ Aliases aliases.val⌝⦄ request.singular_target m d aliases ⦃⇓ _ => ⌜True⌝⦄ := by
  refine total_iff.mpr fun ⟨sound, ready, names⟩ => total (P := True) ?_ trivial
  have address := ready.address
  have some_part : ∀ l : List descriptor.Requirement, ¬l.isEmpty = true → 0 < l.length := by intro l; cases l <;> simp
  unfold request.singular_target
  mvcgen <;> grind

/-! ## Binding -/

/-- What every plan satisfies. -/
structure Planned (d : descriptor.Method) (p : request.Plan) : Prop where
  operation : AllCapped p.operation.val
  count : p.operation.val.length ≤ d.requirements.val.length + 2 * guardCount d
  items : ItemsCapped p.items.val
  few : p.items.val.length ≤ 268435456
  parent : ∀ c, p.parent = some c → Capped c

/-- Every requirement, in order. -/
theorem requirements_spec (m : request.Message) (d : descriptor.Method) (aliases : Slice alias.Alias)
    (sound : Sound m) (ready : Ready d) (names : Aliases aliases.val) :
    ∃ (op : alloc.vec.Vec request.Check) (items : alloc.vec.Vec request.Item),
      request.bind_message_with_aliases_loop0 d m aliases (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) ⟨0, by decide⟩ =
        .ok (d.rpc, d.input, d.disposition, d.effect, d.requirements, d.address, d.batch, d.item_filter,
          d.server_streaming, d.writer, op, items) ∧
      AllCapped op.val ∧ op.val.length ≤ d.requirements.val.length ∧
      Spread 268435456 (2 * d.requirements.val.length) [] items.val := by
  have size := big
  have few := ready.few
  have batch := ready.batch
  have reqs := ready.requirements
  have walk := loop_total
    (body := fun (s : alloc.vec.Vec request.Check × alloc.vec.Vec request.Item × Std.Usize) =>
      request.bind_message_with_aliases_loop0.body d m aliases s.1 s.2.1 s.2.2)
    (fun s => s.2.2.val ≤ d.requirements.val.length ∧ Extends s.2.2.val [] s.1.val ∧
      Spread 268435456 (2 * s.2.2.val) [] s.2.1.val)
    (fun s => d.requirements.val.length - s.2.2.val)
    (fun r => ∃ (op : alloc.vec.Vec request.Check) (items : alloc.vec.Vec request.Item),
      r = (d.rpc, d.input, d.disposition, d.effect, d.requirements, d.address, d.batch, d.item_filter,
          d.server_streaming, d.writer, op, items) ∧
      Extends d.requirements.val.length [] op.val ∧ Spread 268435456 (2 * d.requirements.val.length) [] items.val)
    (by
      rintro ⟨op, items, i⟩ ⟨hi, ext, spread⟩
      dsimp only at hi ext spread ⊢
      have l1 := ext.length
      have l2 := spread.length
      simp only [List.length_nil] at l1 l2
      have l3 : ∀ k, load items.val k ≤ 2 * i.val := by
        intro k; have := load_le_of_spread spread k; simpa [load] using this
      have next : ∀ a b, Extends 1 op.val a → Spread 268435456 2 items.val b →
          Extends (i.val + 1) [] a ∧ Spread 268435456 (2 * (i.val + 1)) [] b :=
        fun a b e s => ⟨ext.trans e, spread.trans s⟩
      have finish : i.val = d.requirements.val.length → Extends d.requirements.val.length [] op.val ∧
          Spread 268435456 (2 * d.requirements.val.length) [] items.val := fun e => e ▸ ⟨ext, spread⟩
      unfold request.bind_message_with_aliases_loop0.body
      mvcgen <;> grind [→ List.mem_of_getElem?])
    (alloc.vec.Vec.new _, alloc.vec.Vec.new _, ⟨0, by decide⟩)
    ⟨by simp, .refl .., Spread.wide (Spread.refl 0 _) (by omega) (by omega)⟩
    (by simp only [LoopBound.steps]; grind)
  obtain ⟨r, eq, op, items, rfl, e, s⟩ := total_iff.mp walk trivial
  exact ⟨op, items, eq, e.capped (by intro c hc; simp at hc), by simpa using e.length, s⟩

/-- Every item, checked against the batch. -/
theorem mark_items_spec (d : descriptor.Method) (m : request.Message) (parent : Option request.Check)
    (items : alloc.vec.Vec request.Item) (bad some_of_it : Bool) :
    ⦃⌜Sound m ∧ Ready d⌝⦄
    request.bind_message_with_aliases_loop1 d.rpc d.input d.disposition d.effect d.requirements d.address d.batch
      d.item_filter d.server_streaming d.writer m items bad parent some_of_it ⟨0, by decide⟩
    ⦃⇓ r => ⌜(ItemsCapped items.val → ItemsCapped r.1.val) ∧ r.1.val.length = items.val.length⌝⦄ := by
  refine total_iff.mpr fun ⟨sound, ready⟩ => total (P := True) ?_ trivial
  have batch : ∀ b, d.batch = some b → b.items.val.length ≤ 67108864 ∧
      ∀ i, b.item_id = some i → i.val.length ≤ 67108864 := fun b h => ⟨(ready.batch b h).items, (ready.batch b h).id⟩
  have len := items.bound
  have walk := loop_total
    (body := fun (s : alloc.vec.Vec request.Item × Bool × Std.Usize) =>
      request.bind_message_with_aliases_loop1.body d.rpc d.input d.disposition d.effect d.requirements d.address d.batch
        d.item_filter d.server_streaming d.writer m parent some_of_it s.1 s.2.1 s.2.2)
    (fun s => s.2.2.val ≤ items.val.length ∧ (ItemsCapped items.val → ItemsCapped s.1.val) ∧
      s.1.val.length = items.val.length)
    (fun s => items.val.length - s.2.2.val)
    (fun r => (ItemsCapped items.val → ItemsCapped r.1.val) ∧ r.1.val.length = items.val.length)
    (by
      rintro ⟨cur, bad, i⟩ ⟨hi, capped, same⟩
      dsimp only at hi capped same ⊢
      have set : ∀ x, cur.val[i.val]? = some x → ItemsCapped items.val →
          ItemsCapped (cur.val.set i.val { x with invalid := true }) :=
        fun x h g => (Step.set (n := 0) (new := { x with invalid := true }) h (.refl ..)).capped (capped g)
      unfold request.bind_message_with_aliases_loop1.body
      mvcgen <;> grind)
    (items, bad, ⟨0, by decide⟩) ⟨by simp, id, rfl⟩ (by simp only [LoopBound.steps]; grind)
  exact walk

/-- **Termination and bounds.** Binding any sound message returns, and bounds its plan. -/
@[spec] theorem bind_message_spec (d : descriptor.Method) (m : request.Message) (aliases : Slice alias.Alias) :
    ⦃⌜Sound m ∧ Ready d ∧ Aliases aliases.val⌝⦄ request.bind_message_with_aliases d m aliases
    ⦃⇓ p => ⌜Planned d p⌝⦄ := by
  refine total_iff.mpr fun ⟨sound, ready, names⟩ => total (P := True) ?_ trivial
  have size := big
  obtain ⟨op, items, eq, capped, count, spread⟩ := requirements_spec m d aliases sound ready names
  have few : 2 * d.requirements.val.length + 4 * guardCount d + 2 < UScalarTy.Usize.size := by
    have := ready.few; unfold guardCount; cases h : d.writer <;> simp_all
  have keys := fun r h => (ready.requirements r h).key
  have batch := ready.batch
  have l1 : items.val.length ≤ 268435456 := by simpa using spread.length
  have l2 : ∀ k, load items.val k ≤ 2 * d.requirements.val.length := by
    intro k; have := load_le_of_spread spread k; simpa [load] using this
  have good : ItemsCapped items.val := spread.capped (by intro c hc; simp at hc)
  have onward : ∀ n a b, Spread 268435456 n a b → ItemsCapped a → a.length ≤ 268435456 →
      ItemsCapped b ∧ b.length ≤ 268435456 := fun n a b s g l => ⟨s.capped g, by have := s.length; omega⟩
  have checks : ∀ n b, n ≤ 2 * guardCount d → Extends n op.val b →
      AllCapped b ∧ b.length ≤ d.requirements.val.length + 2 * guardCount d :=
    fun n b le e => ⟨e.capped capped, by have := e.length; omega⟩
  have both : ∀ n k a b, Extends n op.val a → Extends k a b → Extends (n + k) op.val b := fun n k a b e f => e.trans f
  have shorter : ∀ l : List request.Item, ItemsCapped l → l.length ≤ 268435456 →
      ItemsCapped l.dropLast ∧ l.dropLast.length ≤ 268435456 :=
    fun l g h => ⟨fun x hx => g x (List.dropLast_subset _ hx), by simp; omega⟩
  unfold request.bind_message_with_aliases
  rw [eq]
  obtain ⟨rpc, input, disposition, effect, requirements, address, batching, filter, streaming, writer⟩ := d
  have mark := mark_items_spec
    ⟨rpc, input, disposition, effect, requirements, address, batching, filter, streaming, writer⟩ m
  dsimp only at mark
  simp only [bind_ok]
  mvcgen [mark] <;> grind [Planned]

/-- **Termination and bounds**, for every body. Binding returns on arbitrary bytes, and bounds every plan. -/
@[spec] theorem bind_with_aliases_spec (schema : descriptor.schema.Schema) (d : descriptor.Method)
    (body : request.Body) (aliases : Slice alias.Alias) :
    ⦃⌜Ready d ∧ Aliases aliases.val⌝⦄ request.bind_with_aliases schema d body aliases
    ⦃⇓ r => ⌜∀ p, r = .Ok p → Planned d p⌝⦄ := by
  unfold request.bind_with_aliases
  mvcgen <;> grind

/-- A plan for a ready method keeps within what the flow needs. -/
theorem Planned.bound {d : descriptor.Method} {p : request.Plan} (h : Planned d p) (ready : Ready d)
    {key : name.Text} (keyed : server.method_key d = .ok key) : ServerCapacity.PlanBound p key := by
  have few : 2 * d.requirements.val.length + 4 * guardCount d + 2 < UScalarTy.Usize.size := by
    have := ready.few; unfold guardCount; cases h : d.writer <;> simp_all
  have count := h.count
  obtain ⟨k, eq, small⟩ := total_iff.mp (method_key_spec d) fun r hr => (ready.requirements r hr).key
  cases eq.symm.trans keyed
  exact ⟨h.operation, h.items, by omega, small, h.parent⟩

end AuthzProof.BindingTotal
