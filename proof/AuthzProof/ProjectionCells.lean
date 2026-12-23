module
public import AuthzProof.ProjectionTree

/-! §3.6. One cell starts at the anchor and one at each disclosed rule scope
    strictly below it. The cells are listed once each in name order, carry their
    exact verdict, and know their direct children. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
set_option linter.deprecated.syntax false

namespace AuthzProof.ProjectionCells
open Triple ContextWire ContextProjectionGeometry ContextLaws NameOrder ProjectionTree Hierarchy

theorem strict_iff {a b : name.Name} (ha : Canonical a) (hb : Canonical b) :
    StrictBelow a b ↔ a.path ≠ b.path ∧ Covers a b := by
  constructor
  · intro h
    refine ⟨fun e => ?_, h.1⟩
    exact before_irrefl _ (show Before (path a) (path a) from (by
      have := before_below ha hb h
      simpa only [Lt, path, e] using this))
  · rintro ⟨ne, cov⟩
    refine StrictBelow.of_cover_not_back cov fun back => ne ?_
    have same : a.segments.val = b.segments.val := cov.eq_of_length_le back.length_le
    have : path a = path b := (represented ha).trans ((congrArg spelling same).trans (represented hb).symm)
    exact text_inj this

theorem cuts_mono {rs rs' : List policy.Rule} {key anchor n} (sub : ∀ r ∈ rs, r ∈ rs')
    (h : Cuts rs key anchor n) : Cuts rs' key anchor n :=
  ⟨h.1, let ⟨r, m, s⟩ := h.2; ⟨r, sub r m, s⟩⟩

theorem descendants (rules : Slice policy.Rule) (key : Str) (anchor : name.Name) (ca : Canonical anchor)
    (canon : ∀ r ∈ rules.val, Canonical r.scope) (room : rules.val.length + 2 < UScalarTy.Usize.size) :
    ∃ ds, context.descendant_scopes rules key anchor = .ok ds ∧ ds.val.Pairwise (Lt path) ∧
      (∀ n, n ∈ ds.val ↔ Cuts rules.val key anchor n) ∧ ds.val.length ≤ rules.val.length := by
  have walk : ⦃⌜True⌝⦄ context.descendant_scopes_loop ⟨rules.val⟩ key anchor (alloc.vec.Vec.new name.Name)
      ⦃⇓ ds => ⌜ds.val.Pairwise (Lt path) ∧ (∀ n, n ∈ ds.val ↔ Cuts rules.val key anchor n) ∧
        ds.val.length ≤ rules.val.length⌝⦄ := by
    refine loop_total (σ := core.slice.iter.Iter policy.Rule × alloc.vec.Vec name.Name)
      (fun s => ∃ seen, rules.val = seen ++ s.1.remaining ∧ s.2.val.Pairwise (Lt path) ∧
        (∀ n, n ∈ s.2.val ↔ Cuts seen key anchor n) ∧ s.2.val.length ≤ seen.length)
      (fun s => s.1.remaining.length)
      (fun ds : alloc.vec.Vec name.Name => ds.val.Pairwise (Lt path) ∧
        (∀ n, n ∈ ds.val ↔ Cuts rules.val key anchor n) ∧ ds.val.length ≤ rules.val.length) ?_ _
      ⟨[], by simp, .nil, by simp [Cuts], by simp⟩ (by simp [LoopBound.steps])
    rintro ⟨⟨rest⟩, out⟩ ⟨seen, split, sorted, mem, size⟩
    dsimp only at split sorted mem size ⊢
    refine total_iff.mpr fun _ => ?_
    unfold context.descendant_scopes_loop.body
    cases rest with
    | nil =>
      refine ⟨_, rfl, sorted, ?_, ?_⟩ <;> simp only [split, List.append_nil]
      · exact mem
      · exact size
    | cons r rest =>
      have rin : r ∈ rules.val := by rw [split]; simp
      obtain ⟨below, test, cover⟩ := prefixTest anchor r.scope
      have ne : core.cmp.PartialEq.ne.trait_default name.Name.Insts.CoreCmpPartialEqName r.scope anchor =
          .ok (!decide (r.scope.path = anchor.path)) := by
        simp [core.cmp.PartialEq.ne.trait_default, nameEquality]
      have skip (no : ¬ (key ∈ r.keys.val ∧ StrictBelow anchor r.scope)) :
          ∀ n, n ∈ out.val ↔ Cuts (seen ++ [r]) key anchor n := by
        intro n
        rw [mem]
        refine ⟨cuts_mono fun _ => List.mem_append_left _, fun ⟨st, q, m, k, e⟩ => ⟨st, q, ?_, k, e⟩⟩
        rcases List.mem_append.mp m with m | m
        · exact m
        · rw [List.mem_singleton.mp m] at k e; exact (no ⟨k, e ▸ st⟩).elim
      have tail : rules.val = (seen ++ [r]) ++ rest := by simp [split]
      have pass (no : ¬ (key ∈ r.keys.val ∧ StrictBelow anchor r.scope)) :
          (∃ seen, rules.val = seen ++ rest ∧ out.val.Pairwise (Lt path) ∧
            (∀ n, n ∈ out.val ↔ Cuts seen key anchor n) ∧ out.val.length ≤ seen.length) ∧
            rest.length < (r :: rest).length :=
        ⟨⟨_, tail, sorted, skip no, by simp; omega⟩, by simp⟩
      simp only [core.slice.iter.IteratorSliceIter.next_cons, bind_ok, alloc.string.String.deref,
        alloc.string.String.as_str, Evidence.selects textEquality r key, ne, test]
      by_cases sel : key ∈ r.keys.val
      case neg => simp only [sel, decide_false]; exact ⟨_, rfl, pass (sel ·.1)⟩
      have strict := strict_iff ca (canon r rin)
      by_cases same : r.scope.path = anchor.path
      · simp only [sel, same, decide_true, Bool.not_true, ite_true]
        exact ⟨_, rfl, pass fun h => (strict.mp h.2).1 same.symm⟩
      cases below with
      | false =>
        simp only [sel, same, decide_true, decide_false, Bool.not_false, ite_true]
        exact ⟨_, rfl, pass fun h => Bool.false_ne_true (cover.mpr h.2.1)⟩
      | true =>
        have st : StrictBelow anchor r.scope := strict.mpr ⟨fun e => same e.symm, cover.mp rfl⟩
        have room' : out.val.length + 2 < UScalarTy.Usize.size := by
          have := congrArg List.length split; simp at this; omega
        obtain ⟨ys, run, sorted', mem', size'⟩ := insert_name out r.scope
          (fun n m => by obtain ⟨_, q, qm, _, rfl⟩ := (mem n).mp m; exact canon q (by rw [split]; simp [qm]))
          (canon r rin) sorted room'
        simp only [sel, same, decide_true, decide_false, Bool.not_false, ite_true, run, bind_ok]
        refine ⟨_, rfl, ⟨_, tail, sorted', fun n => ?_, by simp; omega⟩, by simp⟩
        rw [mem', mem]
        constructor
        · rintro (h | rfl)
          · exact cuts_mono (fun _ => List.mem_append_left _) h
          · exact ⟨st, r, by simp, sel, rfl⟩
        · rintro ⟨h, q, m, k, e⟩
          rcases List.mem_append.mp m with m | m
          · exact .inl ⟨h, q, m, k, e⟩
          · exact .inr (e ▸ by rw [List.mem_singleton.mp m])
  unfold context.descendant_scopes
  exact total walk trivial

/-- A cell starts at the anchor and at every rule scope for the key strictly below it. -/
def Starts (rules : List policy.Rule) (key : Str) (anchor n : name.Name) : Prop :=
  n = anchor ∨ Cuts rules key anchor n

theorem Starts.canonical {rules key anchor n} (ca : Canonical anchor)
    (canon : ∀ r ∈ rules, Canonical r.scope) (h : Starts rules key anchor n) : Canonical n := by
  rcases h with rfl | ⟨_, r, m, _, rfl⟩
  · exact ca
  · exact canon r m

theorem names (ds : alloc.vec.Vec name.Name) (anchor : name.Name) (ca : Canonical anchor)
    (canon : ∀ n ∈ ds.val, Canonical n) (room : ds.val.length + 4 < UScalarTy.Usize.size)
    (start : alloc.vec.Vec name.Name) (one : start.val = [anchor]) :
    ∃ ns, context.project_key_loop0 ⟨ds.val⟩ start = .ok ns ∧ ns.val.Pairwise (Lt path) ∧
      (∀ n, n ∈ ns.val ↔ n = anchor ∨ n ∈ ds.val) ∧ ns.val.length ≤ ds.val.length + 1 := by
  have walk : ⦃⌜True⌝⦄ context.project_key_loop0 ⟨ds.val⟩ start
      ⦃⇓ ns => ⌜ns.val.Pairwise (Lt path) ∧ (∀ n, n ∈ ns.val ↔ n = anchor ∨ n ∈ ds.val) ∧
        ns.val.length ≤ ds.val.length + 1⌝⦄ := by
    refine loop_total (σ := core.slice.iter.Iter name.Name × alloc.vec.Vec name.Name)
      (fun s => ∃ seen, ds.val = seen ++ s.1.remaining ∧ s.2.val.Pairwise (Lt path) ∧
        (∀ n, n ∈ s.2.val ↔ n = anchor ∨ n ∈ seen) ∧ s.2.val.length ≤ seen.length + 1)
      (fun s => s.1.remaining.length)
      (fun ns : alloc.vec.Vec name.Name => ns.val.Pairwise (Lt path) ∧
        (∀ n, n ∈ ns.val ↔ n = anchor ∨ n ∈ ds.val) ∧ ns.val.length ≤ ds.val.length + 1) ?_ _
      ⟨[], by simp, by simp [one], by simp [one], by simp [one]⟩ (by simp [LoopBound.steps])
    rintro ⟨⟨rest⟩, out⟩ ⟨seen, split, sorted, mem, size⟩
    dsimp only at split sorted mem size ⊢
    refine total_iff.mpr fun _ => ?_
    unfold context.project_key_loop0.body
    cases rest with
    | nil =>
      refine ⟨_, rfl, sorted, ?_, ?_⟩ <;> simp only [split, List.append_nil]
      · exact mem
      · exact size
    | cons d rest =>
      have len := congrArg List.length split
      simp at len
      obtain ⟨ys, run, sorted', mem', size'⟩ := insert_name out d
        (fun n m => by
          rcases (mem n).mp m with rfl | m
          · exact ca
          · exact canon n (by rw [split]; simp [m]))
        (canon d (by rw [split]; simp)) sorted (by omega)
      simp only [core.slice.iter.IteratorSliceIter.next_cons, bind_ok, run]
      refine ⟨_, rfl, ⟨seen ++ [d], by simp [split], sorted', fun n => ?_, by simp; omega⟩, by simp⟩
      rw [mem', mem]; simp [or_assoc]
  exact total walk trivial

/-- Cells before their children are known. -/
theorem classified (rules : Slice policy.Rule) (key : Str) (ns : alloc.vec.Vec name.Name)
    (room : ns.val.length + 1 < UScalarTy.Usize.size) :
    ∃ cells, context.project_key_loop1 rules key ns (alloc.vec.Vec.new context.Cell) ⟨0, by decide⟩ = .ok cells ∧
      cells.val.map (·.name) = ns.val ∧
      ∀ c ∈ cells.val, CellVerdict rules.val key c.name c.kind ∧ c.children.val = [] := by
  have walk : ⦃⌜True⌝⦄ context.project_key_loop1 rules key ns (alloc.vec.Vec.new context.Cell) ⟨0, by decide⟩
      ⦃⇓ cells => ⌜cells.val.map (·.name) = ns.val ∧
        ∀ c ∈ cells.val, CellVerdict rules.val key c.name c.kind ∧ c.children.val = []⌝⦄ := by
    refine loop_total (σ := alloc.vec.Vec context.Cell × Std.Usize)
      (fun s => s.2.val ≤ ns.val.length ∧ s.1.val.map (·.name) = ns.val.take s.2.val ∧
        ∀ c ∈ s.1.val, CellVerdict rules.val key c.name c.kind ∧ c.children.val = [])
      (fun s => ns.val.length - s.2.val)
      (fun cells : alloc.vec.Vec context.Cell => cells.val.map (·.name) = ns.val ∧
        ∀ c ∈ cells.val, CellVerdict rules.val key c.name c.kind ∧ c.children.val = []) ?_ _
      ⟨Nat.zero_le _, by simp, by simp⟩ (by simp [LoopBound.steps]; omega)
    rintro ⟨out, i⟩ ⟨le, took, facts⟩
    dsimp only at le took facts ⊢
    refine total_iff.mpr fun _ => ?_
    unfold context.project_key_loop1.body
    by_cases lt : i < ns.len
    · have within := (inside _ _).mp lt
      obtain ⟨n, at_, get⟩ := total (vec_index_spec ns i) within
      obtain ⟨k, kind, verdict⟩ := cell_kind_exact rules key n
      have size : out.val.length = i.val := by
        have := congrArg List.length took
        simpa [Nat.min_eq_left le] using this
      have push := alloc.vec.Vec.push_of_lt out (⟨n, k, alloc.vec.Vec.new Std.Usize⟩ : context.Cell) (by omega)
      have next := UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) (by show i.val + 1 < _; omega)
      simp only [lt, ite_true, at_, bind_ok, kind, nameClone, push, next]
      refine ⟨_, rfl, ⟨within, ?_, ?_⟩, ?_⟩
      · show List.map _ (out.val ++ [_]) = ns.val.take (i.val + 1)
        rw [List.map_append, took, List.take_add_one, get]; rfl
      · intro c m
        rcases List.mem_append.mp m with m | m
        · exact facts c m
        · rw [List.mem_singleton.mp m]; exact ⟨verdict, rfl⟩
      · show ns.val.length - (i.val + 1) < _; omega
    · have := outside lt
      simp only [lt, ite_false]
      exact ⟨_, rfl, by rw [took, List.take_of_length_le this], facts⟩
  exact total walk trivial

/-- The cells of one key under one anchor: one per start, in name order, each with its verdict. -/
structure Roster (rules : List policy.Rule) (key : Str) (anchor : name.Name) (cells : List context.Cell) :
    Prop where
  sorted : (cells.map (·.name)).Pairwise (Lt path)
  mem : ∀ n, n ∈ cells.map (·.name) ↔ Starts rules key anchor n
  verdict : ∀ c ∈ cells, CellVerdict rules key c.name c.kind

/-- Cell `r` strictly contains cell `d`. -/
def Above (cells : List context.Cell) (r d : Nat) : Prop :=
  ∃ a b, cells[r]? = some a ∧ cells[d]? = some b ∧ StrictBelow a.name b.name

/-- The verdict of a cell. -/
def Verdict (cells : List context.Cell) (q : Nat) : Option context.Kind := (cells[q]?).map (·.kind)

variable {rules : List policy.Rule} {key : Str} {anchor : name.Name} {cells : List context.Cell}

theorem strict_trans {a b c : name.Name} (h : StrictBelow a b) (g : StrictBelow b c) : StrictBelow a c :=
  ⟨cover_trans h.1 g.1, Nat.lt_trans h.2 g.2⟩

theorem differ {a b : name.Name} (lt : Lt path a b) (eq : a = b) : False :=
  before_irrefl _ (show Before (path b) (path b) by simpa only [Lt, eq] using lt)

theorem slen {α : Type} (v : alloc.vec.Vec α) : (Slice.len v).val = v.val.length := v.len_val

theorem Roster.order (ro : Roster rules key anchor cells) {i j : Nat} {a b : context.Cell} (hi : cells[i]? = some a)
    (hj : cells[j]? = some b) (lt : i < j) : Lt path a.name b.name := by
  obtain ⟨li, ei⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨lj, ej⟩ := List.getElem?_eq_some_iff.mp hj
  have := List.pairwise_iff_getElem.mp ro.sorted i j (by simpa using li) (by simpa using lj) lt
  simpa [ei, ej] using this

theorem Roster.start (ro : Roster rules key anchor cells) {i : Nat} {a : context.Cell} (hi : cells[i]? = some a) :
    Starts rules key anchor a.name :=
  (ro.mem _).mp (List.mem_map.mpr ⟨a, List.mem_of_getElem? hi, rfl⟩)

theorem Roster.index (ro : Roster rules key anchor cells) {i j : Nat} {a b : context.Cell} (hi : cells[i]? = some a)
    (hj : cells[j]? = some b) (lt : Lt path a.name b.name) : i < j := by
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact h
  · subst h; rw [hi] at hj; cases hj; exact (before_irrefl _ lt).elim
  · exact (before_irrefl _ (before_trans lt (ro.order hj hi h))).elim

theorem Roster.same (ro : Roster rules key anchor cells) {i j : Nat} {a b : context.Cell} (hi : cells[i]? = some a)
    (hj : cells[j]? = some b) (eq : a.name = b.name) : i = j := by
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact (differ (ro.order hi hj h) eq).elim
  · exact h
  · exact (differ (ro.order hj hi h) eq.symm).elim

theorem Roster.first (ro : Roster rules key anchor cells) (ca : Canonical anchor)
    (canon : ∀ r ∈ rules, Canonical r.scope) : ∃ c, cells[0]? = some c ∧ c.name = anchor := by
  obtain ⟨c, m, e⟩ := List.mem_map.mp ((ro.mem anchor).mpr (.inl rfl))
  obtain ⟨i, hi⟩ := List.getElem?_of_mem m
  cases h : cells[0]? with
  | none => simp only [List.getElem?_eq_none_iff] at h; have := (List.getElem?_eq_some_iff.mp hi).1; omega
  | some a =>
    refine ⟨a, rfl, ?_⟩
    rcases ro.start h with same | cut
    · exact same
    · have := ro.index hi h (e ▸ before_below ca ((ro.start h).canonical ca canon) cut.1)
      omega

theorem Roster.forest (ro : Roster rules key anchor cells) (ca : Canonical anchor)
    (canon : ∀ r ∈ rules, Canonical r.scope) : Forest cells.length (Above cells) where
  lt := fun ⟨a, b, ha, hb, h⟩ => ⟨ro.index ha hb (before_below ((ro.start ha).canonical ca canon)
    ((ro.start hb).canonical ca canon) h), (List.getElem?_eq_some_iff.mp hb).1⟩
  trans := fun ⟨a, b, ha, hb, h⟩ ⟨b', c, hb', hc, g⟩ => by
    rw [hb] at hb'; cases hb'; exact ⟨a, c, ha, hc, strict_trans h g⟩
  linear := fun {i j k} ⟨a, c, ha, hc, h⟩ ⟨b, c', hb, hc', g⟩ => by
    rw [hc] at hc'; cases hc'
    have ne (e : a.name = b.name) : i = j := ro.same ha hb e
    have ka := (ro.start ha).canonical ca canon
    have kb := (ro.start hb).canonical ca canon
    by_cases e : a.name = b.name
    · exact .inl (ne e)
    have pe : a.name.path ≠ b.name.path := fun p => e (name_inj ka kb (congrArg (·.bytes.val) p))
    rcases cover_linear h.1 g.1 with u | u
    · exact .inr (.inl ⟨a, b, ha, hb, (strict_iff ka kb).mpr ⟨pe, u⟩⟩)
    · exact .inr (.inr ⟨b, a, hb, ha, (strict_iff kb ka).mpr ⟨pe.symm, u⟩⟩)
  root := fun {d} pos lt => by
    obtain ⟨c, h0, e⟩ := ro.first ca canon
    have hd := List.getElem?_eq_getElem lt
    refine ⟨c, _, h0, hd, ?_⟩
    rcases ro.start hd with same | cut
    · exact absurd (ro.same h0 hd (e.trans same.symm)) (by omega)
    · exact e ▸ cut.1

/-- The same cells, with children described by `R`. -/
def Filled (base : List context.Cell) (R : Nat → Nat → Prop) (cells : List context.Cell) : Prop :=
  cells.length = base.length ∧ ∀ q c, cells[q]? = some c → ∃ b, base[q]? = some b ∧ c.name = b.name ∧
    c.kind = b.kind ∧ c.children.val.Nodup ∧ ∀ d : Std.Usize, d ∈ c.children.val ↔ R q d.val

theorem Filled.get {base R cells} (h : Filled base R cells) {q : Nat} {b : context.Cell} (at_ : base[q]? = some b) :
    ∃ c, cells[q]? = some c ∧ c.name = b.name ∧ c.kind = b.kind ∧ c.children.val.Nodup ∧
      ∀ d : Std.Usize, d ∈ c.children.val ↔ R q d.val := by
  have lt : q < cells.length := h.1 ▸ (List.getElem?_eq_some_iff.mp at_).1
  obtain ⟨b', hb, rest⟩ := h.2 q _ (List.getElem?_eq_getElem lt)
  rw [at_] at hb; cases hb
  exact ⟨_, List.getElem?_eq_getElem lt, rest⟩

/-- Distinct indices below `n` number at most `n`. -/
theorem few {l : List Std.Usize} {n : Nat} (nodup : l.Nodup) (lt : ∀ d ∈ l, d.val < n) : l.length ≤ n := by
  have inj : (l.map (·.val)).Nodup := nodup.map fun _ _ => UScalar.val_inj
  have sub : l.map (·.val) ⊆ List.range n := fun x m => by
    obtain ⟨d, md, rfl⟩ := List.mem_map.mp m; exact List.mem_range.mpr (lt d md)
  simpa using (inj.subperm sub).length_le

private theorem search (base : List context.Cell) (cells : alloc.vec.Vec context.Cell) {R}
    (fill : Filled base R cells.val) (child parent depth : Std.Usize) (b : context.Cell)
    (at_ : base[child.val]? = some b) :
    ∃ p, context.project_key_loop2_loop0_loop0 cells child parent depth ⟨0, by decide⟩ = .ok p ∧
      ((p.val < child.val ∧ ∃ a, base[p.val]? = some a ∧ a.name.segments.val.length = depth.val ∧
          Covers a.name b.name) ∨
        p = parent ∧ ∀ q < child.val, ∀ a, base[q]? = some a → a.name.segments.val.length = depth.val →
          ¬ Covers a.name b.name) := by
  have inBase := (List.getElem?_eq_some_iff.mp at_).1
  obtain ⟨cc, hcc, nc, _⟩ := fill.get at_
  have walk : ⦃⌜True⌝⦄ context.project_key_loop2_loop0_loop0 cells child parent depth ⟨0, by decide⟩
      ⦃⇓ p => ⌜(p.val < child.val ∧ ∃ a, base[p.val]? = some a ∧ a.name.segments.val.length = depth.val ∧
          Covers a.name b.name) ∨
        p = parent ∧ ∀ q < child.val, ∀ a, base[q]? = some a → a.name.segments.val.length = depth.val →
          ¬ Covers a.name b.name⌝⦄ := by
    refine loop_total (σ := Std.Usize)
      (fun p => p.val ≤ child.val ∧ ∀ q < p.val, ∀ a, base[q]? = some a →
        a.name.segments.val.length = depth.val → ¬ Covers a.name b.name)
      (fun p => child.val - p.val) (fun p : Std.Usize => (p.val < child.val ∧ ∃ a, base[p.val]? = some a ∧
          a.name.segments.val.length = depth.val ∧ Covers a.name b.name) ∨
        p = parent ∧ ∀ q < child.val, ∀ a, base[q]? = some a → a.name.segments.val.length = depth.val →
          ¬ Covers a.name b.name) ?_ _ ⟨Nat.zero_le _, by simp⟩
      (by have := child.bound; simp [LoopBound.steps]; omega)
    rintro p ⟨le, none⟩
    refine total_iff.mpr fun _ => ?_
    unfold context.project_key_loop2_loop0_loop0.body
    by_cases lt : p < child
    case neg =>
      have : child.val ≤ p.val := Nat.le_of_not_lt lt
      simp only [lt, ite_false]
      exact ⟨_, rfl, .inr ⟨rfl, fun q hq => none q (by omega)⟩⟩
    have lt' : p.val < child.val := lt
    have hb := List.getElem?_eq_getElem (l := base) (i := p.val) (by omega)
    obtain ⟨c, hc, nm, _⟩ := fill.get hb
    obtain ⟨c', get, got⟩ := total (vec_index_spec cells p) (List.getElem?_eq_some_iff.mp hc).1
    rw [hc] at got; cases got
    obtain ⟨cc', get', got⟩ := total (vec_index_spec cells child) (List.getElem?_eq_some_iff.mp hcc).1
    rw [hcc] at got; cases got
    have next := UScalar.add_of_lt p (⟨1, by decide⟩ : Std.Usize)
      (by have := child.bound; show p.val + 1 < _; omega)
    obtain ⟨cov, test, law⟩ := prefixTest c.name cc.name
    have len : (Slice.len c.name.segments = depth) ↔ (base[p.val]'(by omega)).name.segments.val.length = depth.val := by
      rw [← nm, ← c.name.segments.len_val]; exact ⟨congrArg _, UScalar.val_inj⟩
    have go (no : (base[p.val]'(by omega)).name.segments.val.length = depth.val →
        ¬ Covers (base[p.val]'(by omega)).name b.name) :
        (p.val + 1 ≤ child.val ∧ ∀ q < p.val + 1, ∀ a, base[q]? = some a →
          a.name.segments.val.length = depth.val → ¬ Covers a.name b.name) ∧
          child.val - (p.val + 1) < child.val - p.val := by
      refine ⟨⟨lt', fun q hq a ha => ?_⟩, by omega⟩
      by_cases e : q = p.val
      · subst e; rw [hb] at ha; cases ha; exact no
      · exact none q (by omega) a ha
    simp only [lt, ite_true, get, bind_ok, nameSegments]
    by_cases d : Slice.len c.name.segments = depth
    case neg =>
      simp only [d, ite_false, next, bind_ok]
      exact ⟨_, rfl, go fun e => absurd (len.mpr e) d⟩
    simp only [d, ite_true, get', bind_ok, test]
    cases cov with
    | true => exact ⟨_, rfl, .inl ⟨lt', _, hb, len.mp d, nm ▸ nc ▸ law.mp rfl⟩⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false, next, bind_ok]
      exact ⟨_, rfl, go fun _ c => Bool.false_ne_true (law.mpr (nm ▸ nc ▸ c))⟩
  exact total walk trivial

private theorem locate (ro : Roster rules key anchor cells) (ca : Canonical anchor)
    (canon : ∀ r ∈ rules, Canonical r.scope) (now : alloc.vec.Vec context.Cell) {R}
    (fill : Filled cells R now.val) (child : Std.Usize) (pos : 0 < child.val)
    (lt : child.val < cells.length) :
    ∃ p, context.project_key_loop2_loop0 now child ⟨0, by decide⟩ (Slice.len anchor.segments) = .ok p ∧
      Parent (Above cells) p.val child.val := by
  have fo := ro.forest ca canon
  have at_ := List.getElem?_eq_getElem lt
  generalize cells[child.val] = b at at_
  obtain ⟨cc, hcc, nc, _⟩ := fill.get at_
  have cb := (ro.start at_).canonical ca canon
  have atAnchor : ∀ (q : Nat) (a : context.Cell), cells[q]? = some a → Covers anchor a.name := fun q a h => by
    rcases ro.start h with e | cut
    · exact e ▸ List.prefix_rfl
    · exact cut.1.1
  have walk : ⦃⌜True⌝⦄ context.project_key_loop2_loop0 now child ⟨0, by decide⟩ (Slice.len anchor.segments)
      ⦃⇓ p => ⌜Parent (Above cells) p.val child.val⌝⦄ := by
    refine loop_total (σ := Std.Usize × Std.Usize)
      (fun s => s.2.val ≤ b.name.segments.val.length ∧ Above cells s.1.val child.val ∧
        ∀ q, Above cells q child.val → (∃ a, cells[q]? = some a ∧ a.name.segments.val.length < s.2.val) →
          q = s.1.val ∨ Above cells q s.1.val)
      (fun s => b.name.segments.val.length - s.2.val)
      (fun p : Std.Usize => Parent (Above cells) p.val child.val) ?_ _ ⟨?_, fo.root pos lt, ?_⟩ ?_
    · rintro ⟨parent, depth⟩ ⟨le, above, near⟩
      dsimp only at le above near ⊢
      refine total_iff.mpr fun _ => ?_
      unfold context.project_key_loop2_loop0.body
      obtain ⟨cc', get, got⟩ := total (vec_index_spec now child) (List.getElem?_eq_some_iff.mp hcc).1
      rw [hcc] at got; cases got
      have len : (Slice.len cc.name.segments).val = b.name.segments.val.length := by
        rw [slen, nc]
      simp only [get, bind_ok, nameSegments]
      by_cases more : depth < Slice.len cc.name.segments
      case neg =>
        have : (Slice.len cc.name.segments).val ≤ depth.val := Nat.le_of_not_lt more
        simp only [more, ite_false]
        refine ⟨_, rfl, above, fun q up => near q up ?_⟩
        obtain ⟨a, c, ha, hc, st⟩ := up
        rw [at_] at hc; cases hc
        exact ⟨a, ha, by have := st.2; omega⟩
      have more' : depth.val < b.name.segments.val.length := len ▸ more
      obtain ⟨p, run, law⟩ := search cells now fill child parent depth b at_
      have next := UScalar.add_of_lt depth (⟨1, by decide⟩ : Std.Usize)
        (by have := b.name.segments.bound; show depth.val + 1 < _; omega)
      simp only [more, ite_true, run, next, bind_ok]
      refine ⟨_, rfl, ⟨more', ?_⟩, by show _ - (depth.val + 1) < _; omega⟩
      show Above cells p.val child.val ∧ ∀ q, Above cells q child.val →
        (∃ a, cells[q]? = some a ∧ a.name.segments.val.length < depth.val + 1) → q = p.val ∨ Above cells q p.val
      rcases law with ⟨_, a, ha, da, cov⟩ | ⟨rfl, none⟩
      · have up : Above cells p.val child.val := ⟨a, b, ha, at_, cov, by omega⟩
        refine ⟨up, fun q hq ⟨a', ha', short⟩ => ?_⟩
        rcases fo.linear hq up with e | e | ⟨x, y, hx, hy, st⟩
        · exact .inl e
        · exact .inr e
        · rw [ha] at hx; cases hx; rw [ha'] at hy; cases hy
          have := st.2; omega
      · refine ⟨above, fun q hq ⟨a', ha', short⟩ => near q hq ⟨a', ha', ?_⟩⟩
        have lq := (fo.lt hq).1
        obtain ⟨x, y, hx, hy, st⟩ := hq
        rw [ha'] at hx; cases hx; rw [at_] at hy; cases hy
        have : a'.name.segments.val.length ≠ depth.val := fun e => none q lq _ ha' e st.1
        omega
    · show (Slice.len anchor.segments).val ≤ _
      rw [slen]; exact (atAnchor _ _ at_).length_le
    · rintro q _ ⟨a, ha, short⟩
      have short' : a.name.segments.val.length < (Slice.len anchor.segments).val := short
      rw [slen] at short'
      have := (atAnchor q a ha).length_le; omega
    · have := b.name.segments.bound
      simp only [LoopBound.steps]; rw [slen]; 
      have := (atAnchor _ _ at_).length_le; omega
  exact total walk trivial

/-- The children of a cell are exactly the cells whose nearest containing cell it is. -/
theorem adopted (ro : Roster rules key anchor cells) (ca : Canonical anchor)
    (canon : ∀ r ∈ rules, Canonical r.scope) (now : alloc.vec.Vec context.Cell) (same : now.val = cells)
    (bare : ∀ c ∈ cells, c.children.val = []) (room : cells.length + 2 < UScalarTy.Usize.size) :
    ∃ out, context.project_key_loop2 anchor now ⟨1, by decide⟩ = .ok out ∧
      Filled cells (Parent (Above cells)) out.val := by
  have fo := ro.forest ca canon
  have some_ : 1 ≤ cells.length := by
    obtain ⟨c, h, _⟩ := ro.first ca canon; exact (List.getElem?_eq_some_iff.mp h).1
  have walk : ⦃⌜True⌝⦄ context.project_key_loop2 anchor now ⟨1, by decide⟩
      ⦃⇓ out => ⌜Filled cells (Parent (Above cells)) out.val⌝⦄ := by
    refine loop_total (σ := alloc.vec.Vec context.Cell × Std.Usize)
      (fun s => 1 ≤ s.2.val ∧ s.2.val ≤ cells.length ∧
        Filled cells (fun q d => Parent (Above cells) q d ∧ d < s.2.val) s.1.val)
      (fun s => cells.length - s.2.val)
      (fun out : alloc.vec.Vec context.Cell => Filled cells (Parent (Above cells)) out.val) ?_ _ ⟨Nat.le_refl _, some_, ?_⟩ ?_
    · rintro ⟨now, child⟩ ⟨pos, le, fill⟩
      dsimp only at pos le fill ⊢
      refine total_iff.mpr fun _ => ?_
      unfold context.project_key_loop2.body
      by_cases lt : child < now.len
      case neg =>
        have := outside lt
        have size := fill.1
        simp only [lt, ite_false]
        refine ⟨_, rfl, fill.1, fun q c h => ?_⟩
        obtain ⟨b, hb, nm, kd, nodup, mem⟩ := fill.2 q c h
        refine ⟨b, hb, nm, kd, nodup, fun d => (mem d).trans ⟨(·.1), fun p => ⟨p, ?_⟩⟩⟩
        have := (fo.lt p.1).2; omega
      have lt' : child.val < cells.length := fill.1 ▸ (inside _ _).mp lt
      obtain ⟨p, run, par⟩ := locate ro ca canon now fill child pos lt'
      have pin : p.val < now.val.length := by have := (fo.lt par.1).1; rw [fill.1]; omega
      obtain ⟨⟨c, back⟩, mut_, got, set⟩ := total (vec_index_mut_spec now p) pin
      dsimp only at got set
      obtain ⟨b, hb, nm, kd, nodup, mem⟩ := fill.2 _ _ got
      have count : c.children.val.length ≤ child.val := few nodup fun d m => ((mem d).mp m).2
      have push := alloc.vec.Vec.push_of_lt c.children child (by omega)
      have next := UScalar.add_of_lt child (⟨1, by decide⟩ : Std.Usize) (by show child.val + 1 < _; omega)
      simp only [lt, ite_true, nameSegments, bind_ok, run, mut_, push, next]
      refine ⟨_, rfl, ⟨by show 1 ≤ child.val + 1; omega, lt', ?_⟩, by show _ - (child.val + 1) < _; omega⟩
      dsimp only
      rw [set]
      refine ⟨by simpa using fill.1, fun q x hx => ?_⟩
      show ∃ b, cells[q]? = some b ∧ x.name = b.name ∧ x.kind = b.kind ∧ x.children.val.Nodup ∧
        ∀ d : Std.Usize, d ∈ x.children.val ↔ Parent (Above cells) q d.val ∧ d.val < child.val + 1
      by_cases e : p.val = q
      · subst e
        rw [List.getElem?_set_self pin] at hx; cases hx
        refine ⟨b, hb, nm, kd, ?_, fun d => ?_⟩
        · exact List.nodup_append.mpr ⟨nodup, by simp, fun a ma b mb e => by
            rw [List.mem_singleton.mp mb] at e; have := ((mem a).mp ma).2; rw [e] at this; omega⟩
        · show d ∈ c.children.val ++ [child] ↔ _
          rw [List.mem_append, mem, List.mem_singleton]
          constructor
          · rintro (⟨h, g⟩ | rfl)
            · exact ⟨h, by omega⟩
            · exact ⟨par, by omega⟩
          · rintro ⟨h, g⟩
            by_cases e : d.val = child.val
            · exact .inr (UScalar.val_inj e)
            · exact .inl ⟨h, by omega⟩
      · rw [List.getElem?_set_ne e] at hx
        obtain ⟨b, hb, nm, kd, nodup, mem⟩ := fill.2 q x hx
        refine ⟨b, hb, nm, kd, nodup, fun d => (mem d).trans ⟨fun h => ⟨h.1, by omega⟩, fun h => ⟨h.1, ?_⟩⟩⟩
        have : d.val ≠ child.val := fun e' => e (fo.unique par (e' ▸ h.1))
        omega
    · refine ⟨by rw [same], fun q c h => ⟨c, same ▸ h, rfl, rfl, ?_, fun d => ?_⟩⟩
      · rw [bare c (same ▸ List.mem_of_getElem? h)]; exact .nil
      · rw [bare c (same ▸ List.mem_of_getElem? h)]
        refine ⟨nofun, fun ⟨par, lt⟩ => ?_⟩
        have := (fo.lt par.1).1
        have lt' : d.val < 1 := lt
        omega
    · show cells.length - 1 < _ - 1; omega
  exact total walk trivial

end AuthzProof.ProjectionCells
