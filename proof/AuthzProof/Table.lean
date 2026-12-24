module
public import AuthzProof.TableShape

/-! The table numbers byte strings in order of arrival and finds them again.

    `Holds` is what `new` establishes and `insert` keeps. Under it `find`
    returns the position of a key in the list of all keys, or nothing if it is
    not there, and `insert` appends the keys that are new. -/

@[expose] public section
open Aeneas.Bounded authz.descriptor.schema
namespace AuthzProof.Table

/-- The keys in order of arrival. -/
def spelled (t : table.Table) : List Bytes := t.keys.val.map (·.val)

/-- The key at a position. -/
def named (ks : List Bytes) (i : Nat) : Bytes := (ks[i]?).getD []

/-- The bits of a key and the nine after them have numbers. -/
def Short (k : Bytes) : Prop := 9 * (k.length + 1) < UScalarTy.Usize.size

/-- The nodes draw a sorted tree of exactly the keys, with its root in front. -/
def Holds (t : table.Table) : Prop :=
  (∀ k ∈ spelled t, Short k) ∧
    (spelled t = [] ∧ t.nodes.val = [] ∨
      ∃ s : Shape, s.slot.val = 0 ∧ Drawn t.nodes.val s ∧ s.slots.Nodup ∧
        Sorted (named (spelled t)) 0 s ∧ (∀ i, i ∈ s.keys ↔ i < (spelled t).length) ∧
        t.nodes.val.length + 1 = 2 * (spelled t).length)

theorem named_of_getElem? {ks : List Bytes} {i : Nat} {k : Bytes} (h : ks[i]? = some k) :
    named ks i = k := by rw [named, h]; rfl

theorem getElem?_named {ks : List Bytes} {i : Nat} (h : i < ks.length) :
    ks[i]? = some (named ks i) := by rw [named, List.getElem?_eq_getElem h]; rfl

theorem below {α : Type} {s : Slice α} {n : Std.Usize} : n < s.len ↔ n.val < s.val.length := by
  change n.val < s.len.val ↔ _
  rw [Slice.len_val]

/-! ## Reading bits -/

/-- One of the nine bits of the byte at `p`, given its weight. -/
private theorem weighed (k : Slice Std.U8) (n p w : Std.Usize) (at_p : p.val = n.val / 9)
    (inside : p.val < k.val.length) (power : w.val = 2 ^ (8 - n.val % 9)) : (do
      let i2 ← Slice.index_usize k p
      let i3 ← lift (UScalar.cast .Usize i2)
      let i4 ← i3 + (⟨1, by decide⟩ : Std.Usize)
      let i5 ← i4 / w
      let i6 ← i5 % (⟨2, by decide⟩ : Std.Usize)
      Result.ok (decide (i6 = (⟨1, by decide⟩ : Std.Usize)))) = .ok (bit k.val n.val) := by
  have byte : (k.val[p.val]).val < 256 := UScalar.bound _
  have cast : (UScalar.cast .Usize k.val[p.val]).val = (k.val[p.val]).val :=
    UScalar.cast_val_of_bits_le _ (by decide)
  have positive : w.val ≠ 0 := power ▸ Nat.ne_of_gt (Nat.pow_pos (by decide))
  rw [Slice.index_usize_of_lt k p inside]
  simp only [bind_ok, lift]
  rw [UScalar.add_of_lt _ _ (by
    rw [cast]; exact Nat.lt_trans (Nat.add_lt_add_right byte 1) (by decide))]
  simp only [bind_ok]
  rw [UScalar.div_of_ne_zero _ _ positive]
  simp only [bind_ok]
  rw [UScalar.mod_of_ne_zero _ _ (by decide)]
  simp only [bind_ok, cast, power]
  rw [bit, ← at_p, List.getElem?_eq_getElem inside]
  refine congrArg Result.ok ?_
  rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq]
  exact ⟨fun h => congrArg UScalar.val h, fun h => UScalar.val_inj h⟩

theorem test_eq (k : Slice Std.U8) (n : Std.Usize) : table.test k n = .ok (bit k.val n.val) := by
  have fits : n.val / 9 < UScalarTy.Usize.size :=
    Nat.lt_of_le_of_lt (Nat.div_le_self ..) n.bound
  rw [table.test, UScalar.div_of_ne_zero n _ (by decide)]
  simp only [bind_ok]
  by_cases past : k.val.length ≤ n.val / 9
  · rw [ite_eq_left (c := (⟨n.val / 9, fits⟩ : Std.Usize) ≥ k.len)
      (show k.len.val ≤ n.val / 9 by rw [Slice.len_val]; exact past)]
    rw [bit, List.getElem?_eq_none past]
  · rw [ite_eq_right (c := (⟨n.val / 9, fits⟩ : Std.Usize) ≥ k.len)
      (show ¬ k.len.val ≤ n.val / 9 by rw [Slice.len_val]; exact past),
      UScalar.mod_of_ne_zero n _ (by decide)]
    simp only [bind_ok]
    have nine : n.val % 9 = 0 ∨ n.val % 9 = 1 ∨ n.val % 9 = 2 ∨ n.val % 9 = 3 ∨ n.val % 9 = 4 ∨
        n.val % 9 = 5 ∨ n.val % 9 = 6 ∨ n.val % 9 = 7 ∨ n.val % 9 = 8 := by omega
    rcases nine with h | h | h | h | h | h | h | h | h <;> simp only [h] <;>
      exact weighed k n ⟨n.val / 9, fits⟩ _ rfl (Nat.lt_of_not_ge past) (by rw [h])

/-! ## Comparing two keys -/

theorem shared_eq (a b : Slice Std.U8) :
    ∃ n : Std.Usize, table.shared a b = .ok n ∧ n.val ≤ a.val.length ∧ n.val ≤ b.val.length ∧
      (∀ i < n.val, a.val[i]? = b.val[i]?) ∧
      (n.val < a.val.length → n.val < b.val.length → a.val[n.val]? ≠ b.val[n.val]?) := by
  have run : ∀ (m : Nat) (n : Std.Usize), a.val.length - n.val = m → n.val ≤ a.val.length →
      n.val ≤ b.val.length → (∀ i < n.val, a.val[i]? = b.val[i]?) →
      ∃ (c : Nat) (r : Std.Usize), c ≤ m + 1 ∧
        Runs (fun at1 => table.shared_loop.body a b at1) n c (.ok r) ∧
        r.val ≤ a.val.length ∧ r.val ≤ b.val.length ∧ (∀ i < r.val, a.val[i]? = b.val[i]?) ∧
        (r.val < a.val.length → r.val < b.val.length → a.val[r.val]? ≠ b.val[r.val]?) := by
    intro m
    induction m with
    | zero =>
      intro n hm ha hb same
      refine ⟨1, n, Nat.le_refl _, .done ?_, ha, hb, same, fun h => by omega⟩
      rw [table.shared_loop.body]
      exact ite_eq_right (show ¬ n.val < a.len.val by rw [Slice.len_val]; omega)
    | succ m ih =>
      intro n hm ha hb same
      have la : n.val < a.val.length := by omega
      by_cases lb : n.val < b.val.length
      · by_cases eq : a.val[n.val] = b.val[n.val]
        · have fit : n.val + 1 < UScalarTy.Usize.size := Nat.lt_of_le_of_lt la a.bound
          obtain ⟨c, r, hc, rest, post⟩ := ih ⟨n.val + 1, fit⟩ (by change _ - (n.val + 1) = _; omega)
            la lb (fun i hi => by
              by_cases e : i = n.val
              · rw [e, List.getElem?_eq_getElem la, List.getElem?_eq_getElem lb, eq]
              · exact same i (by change i < n.val + 1 at hi; omega))
          refine ⟨c + 1, r, by omega, .cont ?_ rest, post⟩
          rw [table.shared_loop.body]
          simp only
          rw [ite_eq_left (below.mpr la),
            ite_eq_left (below.mpr lb),
            Slice.index_usize_of_lt a n la, Slice.index_usize_of_lt b n lb]
          simp only [bind_ok]
          rw [ite_eq_left eq, UScalar.add_of_lt n ⟨1, by decide⟩ fit]
          rfl
        · refine ⟨1, n, by omega, .done ?_, ha, hb, same, fun _ _ e => eq ?_⟩
          · rw [table.shared_loop.body]
            simp only
            rw [ite_eq_left (below.mpr la),
              ite_eq_left (below.mpr lb),
              Slice.index_usize_of_lt a n la, Slice.index_usize_of_lt b n lb]
            simp only [bind_ok]
            rw [ite_eq_right eq]
          · rw [List.getElem?_eq_getElem la, List.getElem?_eq_getElem lb] at e
            exact Option.some.inj e
      · refine ⟨1, n, by omega, .done ?_, ha, hb, same, fun _ h => absurd h lb⟩
        rw [table.shared_loop.body]
        simp only
        rw [ite_eq_left (below.mpr la),
          ite_eq_right (fun h => lb (below.mp h))]
  obtain ⟨c, r, hc, runs, post⟩ := run _ ⟨0, by decide⟩ rfl (Nat.zero_le _) (Nat.zero_le _)
    (fun i hi => absurd hi (Nat.not_lt_zero i))
  refine ⟨r, runs.iterate_eq (k := UScalarTy.Usize.size - 0) ?_, post⟩
  have := a.bound
  change c ≤ (a.val.length - 0) + 1 at hc
  omega

theorem split_eq (a b : Slice Std.U8) (start : Std.Usize) (e : Nat) (le : start.val ≤ e)
    (fit : e < UScalarTy.Usize.size) (apart : bit a.val e ≠ bit b.val e) :
    ∃ d : Std.Usize, table.split a b start = .ok d ∧ start.val ≤ d.val ∧
      (∀ i, start.val ≤ i → i < d.val → bit a.val i = bit b.val i) ∧
      bit a.val d.val ≠ bit b.val d.val := by
  have run : ∀ (m : Nat) (n : Std.Usize), e - n.val = m → n.val ≤ e →
      ∃ (c : Nat) (d : Std.Usize), c ≤ m + 1 ∧
        Runs (fun at1 => table.split_loop.body a b at1) n c (.ok d) ∧ n.val ≤ d.val ∧
        (∀ i, n.val ≤ i → i < d.val → bit a.val i = bit b.val i) ∧
        bit a.val d.val ≠ bit b.val d.val := by
    intro m
    induction m with
    | zero =>
      intro n hm hn
      have at_e : n.val = e := by omega
      refine ⟨1, n, Nat.le_refl _, .done ?_, Nat.le_refl _, fun i _ _ => by omega, at_e ▸ apart⟩
      rw [table.split_loop.body, test_eq, test_eq]
      simp only [bind_ok]
      exact ite_eq_right (at_e ▸ apart)
    | succ m ih =>
      intro n hm hn
      by_cases same : bit a.val n.val = bit b.val n.val
      · have room : n.val + 1 < UScalarTy.Usize.size := by omega
        obtain ⟨c, d, hc, rest, ld, before, differ⟩ :=
          ih ⟨n.val + 1, room⟩ (by change e - (n.val + 1) = m; omega) (by change n.val + 1 ≤ e; omega)
        change n.val + 1 ≤ d.val at ld
        refine ⟨c + 1, d, by omega, .cont ?_ rest, by omega, fun i hi hd => ?_, differ⟩
        · rw [table.split_loop.body, test_eq, test_eq]
          simp only [bind_ok]
          rw [ite_eq_left same, UScalar.add_of_lt n ⟨1, by decide⟩ room]
          rfl
        · by_cases h : i = n.val
          · exact h ▸ same
          · exact before i (by change n.val + 1 ≤ i; omega) hd
      · refine ⟨1, n, by omega, .done ?_, Nat.le_refl _, fun i _ _ => by omega, same⟩
        rw [table.split_loop.body, test_eq, test_eq]
        simp only [bind_ok]
        exact ite_eq_right same
  obtain ⟨c, d, hc, runs, post⟩ := run _ start rfl le
  exact ⟨d, runs.iterate_eq (k := UScalarTy.Usize.size - start.val) (by omega), post⟩

/-- Two keys are equal, or have a first bit where they differ. -/
theorem difference_eq (a b : Slice Std.U8) (short : Short a.val) :
    table.difference a b = .ok none ∧ a.val = b.val ∨
    ∃ d, table.difference a b = .ok (some d) ∧ Agree a.val b.val d.val ∧
      bit a.val d.val ≠ bit b.val d.val := by
  obtain ⟨n, eq, la, lb, same, stop⟩ := shared_eq a b
  have num {s : Slice Std.U8} : n = s.len ↔ n.val = s.val.length := by
    rw [← Slice.len_val]; exact ⟨fun h => congrArg _ h, UScalar.val_inj⟩
  rw [Short] at short
  by_cases whole : n.val = a.val.length ∧ n.val = b.val.length
  · refine .inl ⟨?_, List.ext_getElem? fun i => ?_⟩
    · rw [table.difference, eq]
      simp only [bind_ok]
      rw [ite_eq_left (num.mpr whole.1), ite_eq_left (num.mpr whole.2)]
    · by_cases hi : i < n.val
      · exact same i hi
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  · have differ : a.val[n.val]? ≠ b.val[n.val]? := by
      by_cases ha : n.val < a.val.length
      · by_cases hb : n.val < b.val.length
        · exact stop ha hb
        · rw [List.getElem?_eq_getElem ha, List.getElem?_eq_none (by omega)]; nofun
      · have hb : n.val < b.val.length := by omega
        rw [List.getElem?_eq_none (by omega), List.getElem?_eq_getElem hb]; nofun
    obtain ⟨r, hr, parted⟩ : ∃ r < 9, bit a.val (9 * n.val + r) ≠ bit b.val (9 * n.val + r) := by
      apply Classical.byContradiction
      intro none
      exact differ (position_eq n.val fun r hr => Classical.byContradiction fun h =>
        none ⟨r, hr, h⟩)
    have room : 9 * n.val < UScalarTy.Usize.size := by omega
    obtain ⟨d, found, ld, before, apart⟩ := split_eq a b ⟨9 * n.val, room⟩ (9 * n.val + r)
      (Nat.le_add_right ..) (by omega) parted
    change 9 * n.val ≤ d.val at ld
    refine .inr ⟨d, ?_, fun i hi => ?_, apart⟩
    · have mul : (⟨9, by decide⟩ : Std.Usize) * n = Result.ok ⟨9 * n.val, room⟩ :=
        UScalar.mul_of_lt ⟨9, by decide⟩ n room
      rw [table.difference, eq]
      simp only [bind_ok]
      by_cases ha : n.val = a.val.length
      · rw [ite_eq_left (num.mpr ha), ite_eq_right (fun h => whole ⟨ha, num.mp h⟩), mul]
        simp only [bind_ok, found]
      · rw [ite_eq_right (fun h => ha (num.mp h)), mul]
        simp only [bind_ok, found]
    · by_cases early : i < 9 * n.val
      · have := same (i / 9) (by omega)
        rw [bit, bit, this]
      · exact before i (by change 9 * n.val ≤ i; omega) hi

/-! ## Walking down -/

/-- A walk runs its loop at most once for every bit before the limit, and once
    more to stop, whatever other keys there are. -/
theorem descend_runs (t : table.Table) (k : Slice Std.U8) (limit : Std.Usize) {K : Nat → Bytes}
    {s : Shape} (root : s.slot.val = 0) (drawn : Drawn t.nodes.val s) (sorted : Sorted K 0 s) :
    ∃ c, c ≤ limit.val + 1 ∧
      Runs (fun (x : Std.Usize × Std.Usize) =>
        match x with
        | (at1, index1) => table.Table.descend_loop.body t k limit at1 index1)
        (⟨0, by decide⟩, ⟨0, by decide⟩) c (.ok (s.walk k.val limit.val).slot) := by
  have run : ∀ (s : Shape) (n : Std.Usize), Drawn t.nodes.val s → Sorted K n.val s →
      ∃ c, c ≤ (limit.val - n.val) + 1 ∧
        Runs (fun (x : Std.Usize × Std.Usize) =>
          match x with
          | (at1, index1) => table.Table.descend_loop.body t k limit at1 index1)
          (n, s.slot) c (.ok (s.walk k.val limit.val).slot) := by
    intro s
    induction s with
    | key x i =>
      intro n drawn _
      refine ⟨1, by omega, .done ?_⟩
      simp only [table.Table.descend_loop.body, Shape.slot, Shape.walk]
      by_cases more : n < limit
      · obtain ⟨hx, node⟩ := List.getElem?_eq_some_iff.mp (show t.nodes.val[x.val]? = _ from drawn)
        rw [ite_eq_left more, alloc.vec.Vec.index_usize_eq, alloc.vec.Vec.deref_eq,
          Slice.index_usize_of_lt _ _ hx, node]
        rfl
      · rw [ite_eq_right more]
    | fork x b i l r hl hr =>
      intro n drawn sorted
      obtain ⟨here, dl, dr⟩ := drawn
      obtain ⟨le, _, _, _, _, sl, sr⟩ := sorted
      obtain ⟨hx, node⟩ := List.getElem?_eq_some_iff.mp here
      by_cases more : n.val < limit.val
      · by_cases stop : limit.val ≤ b.val
        · refine ⟨1, by omega, .done ?_⟩
          simp only [table.Table.descend_loop.body, Shape.slot]
          rw [ite_eq_left (show n < limit from more), alloc.vec.Vec.index_usize_eq,
            alloc.vec.Vec.deref_eq, Slice.index_usize_of_lt _ _ hx, node]
          simp only [bind_ok]
          rw [ite_eq_left (show b ≥ limit from stop), Shape.walk, ite_eq_left stop]
        · have room : b.val + 1 < UScalarTy.Usize.size := by have := limit.bound; omega
          have step : table.Table.descend_loop.body t k limit n x =
              .ok (.cont (⟨b.val + 1, room⟩, if bit k.val b.val then r.slot else l.slot)) := by
            rw [table.Table.descend_loop.body, ite_eq_left (show n < limit from more),
              alloc.vec.Vec.index_usize_eq, alloc.vec.Vec.deref_eq,
              Slice.index_usize_of_lt _ _ hx, node]
            simp only [bind_ok]
            rw [ite_eq_right (show ¬ b ≥ limit from stop), test_eq]
            simp only [bind_ok]
            rw [UScalar.add_of_lt b ⟨1, by decide⟩ room]
            split <;> rfl
          rw [Shape.walk, ite_eq_right stop]
          by_cases side : bit k.val b.val
          · rw [ite_eq_left side] at step ⊢
            obtain ⟨c, hc, rest⟩ := hr ⟨b.val + 1, room⟩ dr sr
            change c ≤ limit.val - (b.val + 1) + 1 at hc
            exact ⟨c + 1, by omega, .cont step rest⟩
          · rw [ite_eq_right side] at step ⊢
            obtain ⟨c, hc, rest⟩ := hl ⟨b.val + 1, room⟩ dl sl
            change c ≤ limit.val - (b.val + 1) + 1 at hc
            exact ⟨c + 1, by omega, .cont step rest⟩
      · refine ⟨1, by omega, .done ?_⟩
        simp only [table.Table.descend_loop.body, Shape.slot]
        rw [ite_eq_right (show ¬ n < limit from more), Shape.walk, ite_eq_left (by omega)]
  obtain ⟨c, hc, runs⟩ := run s ⟨0, by decide⟩ drawn sorted
  have start : s.slot = (⟨0, by decide⟩ : Std.Usize) := UScalar.val_inj root
  rw [start] at runs
  exact ⟨c, hc, runs⟩

theorem descend_eq (t : table.Table) (k : Slice Std.U8) (limit : Std.Usize) {K : Nat → Bytes}
    {s : Shape} (root : s.slot.val = 0) (drawn : Drawn t.nodes.val s) (sorted : Sorted K 0 s) :
    table.Table.descend t k limit = .ok (s.walk k.val limit.val).slot := by
  obtain ⟨c, hc, runs⟩ := descend_runs t k limit root drawn sorted
  refine runs.iterate_eq (k := UScalarTy.Usize.size - 0) ?_
  have := limit.bound
  omega

/-- A lookup compares the key that stands where the walk for the bits of `k`
    stops. The limit is exact for every key short enough to be in a table. -/
theorem nearest_eq (t : table.Table) (k : Slice Std.U8) {K : Nat → Bytes} {s : Shape}
    (root : s.slot.val = 0) (drawn : Drawn t.nodes.val s) (sorted : Sorted K 0 s) :
    ∃ limit : Nat, (Short k.val → limit = 9 * (k.val.length + 1)) ∧
      table.Table.nearest t k = .ok (s.walk k.val limit).index := by
  have finish (limit : Std.Usize) : (do
      let i2 ← table.Table.descend t k limit
      let n ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice table.Node) t.nodes i2
      match n with
      | table.Node.Key near => Result.ok near
      | table.Node.Fork _ near _ _ => Result.ok near) =
      .ok (s.walk k.val limit.val).index := by
    rw [descend_eq t k limit root drawn sorted]
    simp only [bind_ok]
    have stopped := drawn.walk k.val limit.val
    generalize s.walk k.val limit.val = e at stopped
    cases e with
    | key x i =>
      obtain ⟨hx, node⟩ := List.getElem?_eq_some_iff.mp (show t.nodes.val[x.val]? = _ from stopped)
      rw [alloc.vec.Vec.index_usize_eq, alloc.vec.Vec.deref_eq,
        Slice.index_usize_of_lt _ _ (show (Shape.key x i).slot.val < _ from hx)]
      simp only [Shape.slot, bind_ok, node, Shape.index]
    | fork x b i l r =>
      obtain ⟨hx, node⟩ := List.getElem?_eq_some_iff.mp stopped.1
      rw [alloc.vec.Vec.index_usize_eq, alloc.vec.Vec.deref_eq,
        Slice.index_usize_of_lt _ _ (show (Shape.fork x b i l r).slot.val < _ from hx)]
      simp only [Shape.slot, bind_ok, node, Shape.index]
  have size : UScalarTy.Usize.size = 18446744073709551616 := by decide
  have max : core.num.Usize.MAX.val = 18446744073709551615 := by decide
  rw [table.Table.nearest, UScalar.div_of_ne_zero core.num.Usize.MAX _ (by decide)]
  simp only [bind_ok]
  by_cases fits : k.val.length < core.num.Usize.MAX.val / 9
  · have one : k.len.val + 1 < UScalarTy.Usize.size := by rw [Slice.len_val]; omega
    have nine : 9 * (k.len.val + 1) < UScalarTy.Usize.size := by rw [Slice.len_val]; omega
    refine ⟨9 * (k.val.length + 1), fun _ => rfl, ?_⟩
    rw [ite_eq_left (c := k.len < _) (show k.len.val < _ by rw [Slice.len_val]; exact fits),
      UScalar.add_of_lt k.len ⟨1, by decide⟩ one]
    simp only [bind_ok]
    rw [UScalar.mul_of_lt ⟨9, by decide⟩ ⟨k.len.val + 1, one⟩ nine]
    simp only [bind_ok]
    refine (finish _).trans ?_
    simp only [Slice.len_val]
  · refine ⟨core.num.Usize.MAX.val, fun h => absurd h (by rw [Short]; omega), ?_⟩
    rw [ite_eq_right (c := k.len < _) (show ¬ k.len.val < _ by rw [Slice.len_val]; exact fits)]
    exact finish core.num.Usize.MAX

/-- The stored key that a lookup compares, which is `k` itself if `k` is there. -/
private theorem compared {t : table.Table} (short : ∀ k ∈ spelled t, Short k) {s : Shape}
    (sorted : Sorted (named (spelled t)) 0 s) (all : ∀ i, i ∈ s.keys ↔ i < (spelled t).length)
    (k : Slice Std.U8) {limit : Nat} (exact_limit : Short k.val → limit = 9 * (k.val.length + 1)) :
    ∃ v : alloc.vec.Vec Std.U8,
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec Std.U8)) t.keys
        (s.walk k.val limit).index = .ok v ∧
      (spelled t)[(s.walk k.val limit).index.val]? = some v.val ∧
      v.val = named (spelled t) (s.walk k.val limit).index.val ∧ Short v.val ∧
      (k.val ∈ spelled t → v.val = k.val) := by
  have inside := (all _).mp (sorted.walk_index k.val limit)
  have inside' : (s.walk k.val limit).index.val < t.keys.val.length := by
    simpa [spelled] using inside
  have at_near : (spelled t)[(s.walk k.val limit).index.val]? =
      some (t.keys.val[(s.walk k.val limit).index.val]).val := by
    rw [spelled, List.getElem?_map, List.getElem?_eq_getElem inside']; rfl
  have name := (named_of_getElem? at_near).symm
  refine ⟨_, ?_, at_near, name, short _ (List.mem_of_getElem? at_near), fun mem => ?_⟩
  · rw [alloc.vec.Vec.index_usize_eq, alloc.vec.Vec.deref_eq, Slice.index_usize_of_lt _ _ inside']
  · obtain ⟨j, hj, at_j⟩ := List.getElem_of_mem mem
    have spelling : named (spelled t) j = k.val :=
      named_of_getElem? (by rw [List.getElem?_eq_getElem hj, at_j])
    have under := sorted.walk_mem (limit := limit) ((all j).mpr hj)
    rw [spelling] at under
    have alike := sorted.walk_agree under
    rw [spelling, exact_limit (short _ mem)] at alike
    rw [name]
    rw [exact_limit (short _ mem)]
    exact alike.symm.eq

private theorem nodes_empty {t : table.Table} (h : t.nodes.val = []) :
    alloc.vec.Vec.is_empty t.nodes = .ok true :=
  alloc.vec.Vec.is_empty_eq_ok_iff.mpr (by rw [h]; rfl)

private theorem nodes_present {t : table.Table} {s : Shape} (h : Drawn t.nodes.val s) :
    alloc.vec.Vec.is_empty t.nodes = .ok false := by
  refine alloc.vec.Vec.is_empty_eq_ok_iff.mpr (List.isEmpty_eq_false_iff.mpr fun e => ?_)
  have := h.lt _ s.slot_mem
  rw [e] at this
  exact Nat.not_lt_zero _ this

/-! ## What a caller sees -/

theorem new_exact : ∃ t, table.Table.new = .ok t ∧ spelled t = [] ∧ Holds t :=
  ⟨_, rfl, rfl, nofun, .inl ⟨rfl, rfl⟩⟩

theorem len_exact (t : table.Table) :
    ∃ n, table.Table.len t = .ok n ∧ n.val = (spelled t).length :=
  ⟨_, rfl, by rw [alloc.vec.Vec.len_val, spelled, List.length_map]⟩

/-- No key is numbered twice. -/
theorem Holds.distinct {t : table.Table} (h : Holds t) : (spelled t).Nodup := by
  rcases h.2 with ⟨e, _⟩ | ⟨s, _, _, _, sorted, all, _⟩
  · rw [e]; exact List.nodup_nil
  · refine List.pairwise_iff_getElem.mpr fun i j hi hj less same => ?_
    have := sorted.injective ((all i).mpr hi) ((all j).mpr hj) (by
      rw [named_of_getElem? (List.getElem?_eq_getElem hi),
        named_of_getElem? (List.getElem?_eq_getElem hj), same])
    omega

theorem Holds.position_unique {t : table.Table} (h : Holds t) {i j : Nat} {k : Bytes}
    (hi : (spelled t)[i]? = some k) (hj : (spelled t)[j]? = some k) : i = j := by
  obtain ⟨li, ei⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨lj, ej⟩ := List.getElem?_eq_some_iff.mp hj
  have apart := List.pairwise_iff_getElem.mp h.distinct
  rcases Nat.lt_trichotomy i j with less | same | less
  · exact absurd (ei.trans ej.symm) (apart i j li lj less)
  · exact same
  · exact absurd (ej.trans ei.symm) (apart j i lj li less)

theorem find_total {t : table.Table} (h : Holds t) (k : Slice Std.U8) :
    ∃ r, table.Table.find t k = .ok r ∧ (∀ i, r = some i → (spelled t)[i.val]? = some k.val) ∧
      (r = none → k.val ∉ spelled t) := by
  rcases h.2 with ⟨e, empty⟩ | ⟨s, root, drawn, _, sorted, all, _⟩
  · refine ⟨none, ?_, nofun, fun _ => by rw [e]; exact List.not_mem_nil⟩
    rw [table.Table.find, nodes_empty empty]
    rfl
  · obtain ⟨limit, exact_limit, near⟩ := nearest_eq t k root drawn sorted
    obtain ⟨v, read, at_near, _, short, equal⟩ := compared h.1 sorted all k exact_limit
    have start : table.Table.find t k = (do
        let o ← table.difference v k
        match o with
        | none => Result.ok (some (s.walk k.val limit).index)
        | some _ => Result.ok none) := by
      rw [table.Table.find, nodes_present drawn]
      simp only [bind_ok, Bool.false_eq_true, ite_false]
      rw [near]
      simp only [bind_ok, read, alloc.vec.Vec.deref_eq]
      rfl
    rcases difference_eq v k short with ⟨eq, same⟩ | ⟨d, eq, _, apart⟩
    · refine ⟨some (s.walk k.val limit).index, by rw [start, eq]; rfl, fun i hi => ?_, nofun⟩
      cases hi
      rw [at_near, same]
    · refine ⟨none, by rw [start, eq]; rfl, nofun, fun _ mem => apart ?_⟩
      rw [equal mem]

/-- `find` returns `i` exactly if `k` is the key at `i`. -/
theorem find_some_iff {t : table.Table} (h : Holds t) (k : Slice Std.U8) (i : Std.Usize) :
    table.Table.find t k = .ok (some i) ↔ (spelled t)[i.val]? = some k.val := by
  obtain ⟨r, eq, found, missing⟩ := find_total h k
  rw [eq]
  constructor
  · intro e; exact found i (Result.ok.inj e)
  · intro here
    cases r with
    | none => exact absurd (List.mem_of_getElem? here) (missing rfl)
    | some j => rw [UScalar.val_inj (h.position_unique (found j rfl) here)]

/-- `find` returns nothing exactly if `k` is not in the table. -/
theorem find_none_iff {t : table.Table} (h : Holds t) (k : Slice Std.U8) :
    table.Table.find t k = .ok none ↔ k.val ∉ spelled t := by
  obtain ⟨r, eq, found, missing⟩ := find_total h k
  rw [eq]
  constructor
  · intro e; exact missing (Result.ok.inj e)
  · intro absent
    cases r with
    | none => rfl
    | some i => exact absurd (List.mem_of_getElem? (found i rfl)) absent

/-- `find` is the search through the list of keys. -/
theorem find_exact {t : table.Table} (h : Holds t) (k : Slice Std.U8) :
    (Option.map UScalar.val <$> table.Table.find t k) = .ok ((spelled t).idxOf? k.val) := by
  obtain ⟨r, eq, found, missing⟩ := find_total h k
  rw [eq, map_ok]
  cases r with
  | none => rw [List.idxOf?_eq_none_iff.mpr (missing rfl)]; rfl
  | some i =>
    obtain ⟨inside, here⟩ := List.getElem?_eq_some_iff.mp (found i rfl)
    refine congrArg Result.ok (Eq.symm ?_)
    change List.findIdx? (· == k.val) (spelled t) = some i.val
    rw [List.findIdx?_eq_some_iff_getElem]
    refine ⟨inside, by simp [here], fun j hj same => ?_⟩
    have at_j : (spelled t)[j]? = some k.val := by
      rw [List.getElem?_eq_getElem (Nat.lt_trans hj inside)]
      exact congrArg some (by simpa using same)
    exact Nat.ne_of_lt hj (h.position_unique at_j (found i rfl))

/-! ## Adding a key -/

/-- `attach` draws the tree with the new key joined where the walk stops. -/
theorem attach_eq (t : table.Table) (k : Slice Std.U8) (d new : Std.Usize) {K : Nat → Bytes}
    {s : Shape} (root : s.slot.val = 0) (drawn : Drawn t.nodes.val s) (apart : s.slots.Nodup)
    (sorted : Sorted K 0 s) (room : t.nodes.val.length + 2 < UScalarTy.Usize.size) :
    ∃ (nodes : alloc.vec.Vec table.Node) (old leaf : Std.Usize),
      table.Table.attach t k d new = .ok { t with nodes := nodes } ∧
      nodes.val.length = t.nodes.val.length + 2 ∧ old.val = t.nodes.val.length ∧
      leaf.val = t.nodes.val.length + 1 ∧
      Drawn nodes.val (s.graft k.val d new old leaf) := by
  have inside : (s.walk k.val d.val).slot.val < t.nodes.val.length :=
    drawn.lt _ (s.walk_slot k.val d.val)
  generalize at_x : (s.walk k.val d.val).slot = x at inside
  have old_val : (alloc.vec.Vec.len t.nodes).val = t.nodes.val.length := alloc.vec.Vec.len_val _
  have leaf_fits : (alloc.vec.Vec.len t.nodes).val + 1 < UScalarTy.Usize.size := by omega
  let old := alloc.vec.Vec.len t.nodes
  let leaf : Std.Usize := ⟨(alloc.vec.Vec.len t.nodes).val + 1, leaf_fits⟩
  let pushed : alloc.vec.Vec table.Node := ⟨t.nodes.val ++ [t.nodes.val[x.val]], by simp; omega⟩
  let longer : alloc.vec.Vec table.Node := ⟨pushed.val ++ [table.Node.Key new], by
    simp [pushed]; omega⟩
  let fork := if bit k.val d.val then table.Node.Fork d new old leaf
    else table.Node.Fork d new leaf old
  have x_longer : x.val < longer.val.length := by simp [longer, pushed]; omega
  refine ⟨longer.set x fork, old, leaf, ?_, by simp [longer, pushed], old_val,
    congrArg (· + 1) old_val, ?_⟩
  · have push1 : alloc.vec.Vec.push t.nodes t.nodes.val[x.val] = .ok pushed :=
      alloc.vec.Vec.push_of_lt _ _ (by omega)
    have push2 : alloc.vec.Vec.push pushed (table.Node.Key new) = .ok longer :=
      alloc.vec.Vec.push_of_lt _ _ (by simp [pushed]; omega)
    rw [table.Table.attach, descend_eq t k d root drawn sorted, at_x]
    simp only [bind_ok]
    rw [alloc.vec.Vec.index_usize_eq, alloc.vec.Vec.deref_eq, Slice.index_usize_of_lt _ _ inside]
    simp only [bind_ok, push1, push2, test_eq]
    rw [UScalar.add_of_lt (alloc.vec.Vec.len t.nodes) ⟨1, by decide⟩ leaf_fits,
      alloc.vec.Vec.index_mut_usize_eq, alloc.vec.Vec.deref_eq,
      Slice.index_mut_usize_of_lt _ _ x_longer]
    simp only [bind_ok]
    by_cases side : bit k.val d.val <;> simp [side, fork, old, leaf]
  · have value : (longer.set x fork).val =
        (t.nodes.val ++ [t.nodes.val[x.val]] ++ [table.Node.Key new]).set x.val fork :=
      Slice.set_val ..
    have at_old : old.val = t.nodes.val.length := old_val
    have at_leaf : leaf.val = t.nodes.val.length + 1 := congrArg (· + 1) old_val
    rw [value]
    refine drawn.graft apart (x := x.val) (by rw [at_x]) (fun y hy ne => ?_) ?_ ?_ ?_
    · rw [List.getElem?_set_ne (Ne.symm ne), List.getElem?_append_left (by simp; omega),
        List.getElem?_append_left hy]
    · rw [List.getElem?_set_ne (by omega), List.getElem?_append_left (by simp; omega),
        List.getElem?_append_right (by omega), List.getElem?_eq_getElem inside]
      simp [at_old]
    · rw [List.getElem?_set_ne (by omega), List.getElem?_append_right (by simp; omega)]
      simp [at_leaf]
    · rw [List.getElem?_set_self (by simp; omega)]

private theorem copied (k : Slice Std.U8) :
    alloc.slice.Slice.to_vec core.clone.CloneU8 k = .ok k :=
  alloc.slice.Slice.to_vec_eq_self_iff.mpr fun _ _ => rfl

private theorem spelled_push {t : table.Table} {keys : alloc.vec.Vec (alloc.vec.Vec Std.U8)}
    {nodes : alloc.vec.Vec table.Node} {k : Slice Std.U8} (h : keys.val = t.keys.val ++ [k]) :
    spelled ⟨keys, nodes⟩ = spelled t ++ [k.val] := by
  simp [spelled, h]

/-- A key that is there keeps its position, and the table is unchanged. -/
theorem insert_known {t : table.Table} (h : Holds t) (k : Slice Std.U8) {i : Std.Usize}
    (here : (spelled t)[i.val]? = some k.val) :
    table.Table.insert t k = .ok ((i, false), t) := by
  have mem := List.mem_of_getElem? here
  rcases h.2 with ⟨e, _⟩ | ⟨s, root, drawn, _, sorted, all, _⟩
  · rw [e] at mem; exact absurd mem List.not_mem_nil
  · obtain ⟨limit, exact_limit, near⟩ := nearest_eq t k root drawn sorted
    obtain ⟨v, read, at_near, _, short, equal⟩ := compared h.1 sorted all k exact_limit
    have position : (s.walk k.val limit).index = i :=
      UScalar.val_inj (h.position_unique (by rw [at_near, equal mem]) here)
    rw [table.Table.insert, nodes_present drawn]
    simp only [bind_ok, Bool.false_eq_true, ite_false]
    rw [near]
    simp only [bind_ok, read, alloc.vec.Vec.deref_eq]
    rcases difference_eq v k short with ⟨eq, _⟩ | ⟨d, _, _, apart⟩
    · rw [eq, position]; rfl
    · exact absurd (by rw [equal mem]) apart

/-- A key that is not there is appended, if one more key and its two nodes fit
    in memory indices and the bits of the key have numbers. -/
theorem insert_new {t : table.Table} (h : Holds t) (k : Slice Std.U8) (absent : k.val ∉ spelled t)
    (room : 2 * (spelled t).length + 1 < UScalarTy.Usize.size)
    (short : 9 * (k.val.length + 1) < UScalarTy.Usize.size) :
    ∃ (i : Std.Usize) (t' : table.Table), table.Table.insert t k = .ok ((i, true), t') ∧
      i.val = (spelled t).length ∧ spelled t' = spelled t ++ [k.val] ∧ Holds t' := by
  have count : (spelled t).length = t.keys.val.length := by rw [spelled, List.length_map]
  have new_val : (alloc.vec.Vec.len t.keys).val = (spelled t).length := by
    rw [alloc.vec.Vec.len_val, count]
  have shorts : ∀ x ∈ spelled t ++ [k.val], Short x := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h.1 x hx
    · rw [List.mem_singleton.mp hx]; exact short
  let keys : alloc.vec.Vec (alloc.vec.Vec Std.U8) := ⟨t.keys.val ++ [k], by simp; omega⟩
  have push : alloc.vec.Vec.push t.keys k = .ok keys :=
    alloc.vec.Vec.push_of_lt _ _ (by have := h.2; omega)
  have grown (nodes) : spelled ⟨keys, nodes⟩ = spelled t ++ [k.val] := spelled_push rfl
  rcases h.2 with ⟨e, empty⟩ | ⟨s, root, drawn, apart, sorted, all, size⟩
  · have first : (alloc.vec.Vec.len t.keys).val = 0 := by rw [new_val, e]; rfl
    let nodes : alloc.vec.Vec table.Node :=
      ⟨t.nodes.val ++ [.Key (alloc.vec.Vec.len t.keys)], by
        rw [empty]; exact (by decide : 1 < UScalarTy.Usize.size)⟩
    have push' : alloc.vec.Vec.push t.nodes (.Key (alloc.vec.Vec.len t.keys)) = .ok nodes :=
      alloc.vec.Vec.push_of_lt _ _ (by rw [empty]; decide)
    refine ⟨_, ⟨keys, nodes⟩, ?_, new_val, grown nodes, by rw [grown]; exact shorts, .inr ?_⟩
    · rw [table.Table.insert, nodes_empty empty]
      simp only [bind_ok, ite_true, push', copied, push]
    · rw [grown, e]
      refine ⟨.key ⟨0, by decide⟩ (alloc.vec.Vec.len t.keys), rfl, ?_, by simp [Shape.slots],
        trivial, fun i => ?_, ?_⟩
      · change nodes.val[0]? = _
        simp [nodes, empty]
      · rw [Shape.keys, List.mem_singleton, first]; simp
      · simp [nodes, empty]
  · obtain ⟨limit, exact_limit, near⟩ := nearest_eq t k root drawn sorted
    obtain ⟨v, read, at_near, name, short_v, _⟩ := compared h.1 sorted all k exact_limit
    rcases difference_eq v k short_v with ⟨_, same⟩ | ⟨d, eq, agree, differ⟩
    · exact absurd (same ▸ List.mem_of_getElem? at_near) absent
    have within : d.val < limit := by
      apply Classical.byContradiction
      intro far
      rw [exact_limit short] at far
      exact differ (by rw [(agree.mono (Nat.le_of_not_lt far)).eq])
    obtain ⟨nodes, old, leaf, attached, length, old_val, leaf_val, redrawn⟩ :=
      attach_eq t k d (alloc.vec.Vec.len t.keys) root drawn apart sorted (by omega)
    refine ⟨_, ⟨keys, nodes⟩, ?_, new_val, grown nodes, by rw [grown]; exact shorts, .inr ?_⟩
    · rw [table.Table.insert, nodes_present drawn]
      simp only [bind_ok, Bool.false_eq_true, ite_false]
      rw [near]
      simp only [bind_ok, read, alloc.vec.Vec.deref_eq, eq, attached, copied, push]
    · rw [grown]
      have old_names : ∀ i ∈ s.keys, named (spelled t ++ [k.val]) i = named (spelled t) i := by
        intro i hi
        rw [named, named, List.getElem?_append_left ((all i).mp hi)]
      have new_name : named (spelled t ++ [k.val]) (alloc.vec.Vec.len t.keys).val = k.val := by
        rw [named, new_val, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
      have sorted' := sorted.congr old_names
      have near_name := old_names _ (sorted.walk_index k.val limit)
      obtain ⟨under, parts⟩ := sorted'.parting (k := k.val) within
        (by rw [near_name, ← name]; exact agree) (by rw [near_name, ← name]; exact differ)
      refine ⟨s.graft k.val d (alloc.vec.Vec.len t.keys) old leaf, by rw [Shape.graft_slot, root],
        redrawn, ?_, sorted'.graft new_name (Nat.zero_le _) under parts, fun i => ?_, ?_⟩
      · refine (Shape.slots_graft ..).nodup_iff.mpr ?_
        have bound := drawn.lt
        refine List.nodup_cons.mpr ⟨fun mem => ?_, List.nodup_cons.mpr ⟨fun mem => ?_, apart⟩⟩
        · rcases List.mem_cons.mp mem with e | mem
          · omega
          · have := bound _ mem; omega
        · have := bound _ mem; omega
      · rw [Shape.mem_graft, all, new_val, List.length_append, List.length_singleton]; omega
      · rw [length, List.length_append, List.length_singleton]; omega

/-- `insert` either finds the key or appends it, and keeps the table sound. -/
theorem insert_exact {t : table.Table} (h : Holds t) (k : Slice Std.U8)
    (room : 2 * (spelled t).length + 1 < UScalarTy.Usize.size)
    (short : 9 * (k.val.length + 1) < UScalarTy.Usize.size) :
    ∃ (i : Std.Usize) (t' : table.Table),
      table.Table.insert t k = .ok ((i, decide (k.val ∉ spelled t)), t') ∧ Holds t' ∧
      (spelled t')[i.val]? = some k.val ∧
      (k.val ∈ spelled t → t' = t) ∧
      (k.val ∉ spelled t → i.val = (spelled t).length ∧ spelled t' = spelled t ++ [k.val]) := by
  by_cases mem : k.val ∈ spelled t
  · obtain ⟨j, hj, at_j⟩ := List.getElem_of_mem mem
    have fits : j < UScalarTy.Usize.size := by omega
    have here : (spelled t)[(⟨j, fits⟩ : Std.Usize).val]? = some k.val := by
      rw [List.getElem?_eq_getElem hj, at_j]
    exact ⟨⟨j, fits⟩, t, by rw [insert_known h k here]; simp [mem], h, here, fun _ => rfl,
      fun absent => absurd mem absent⟩
  · obtain ⟨i, t', eq, i_val, grown, holds⟩ := insert_new h k mem room short
    refine ⟨i, t', by rw [eq]; simp [mem], holds, ?_, fun m => absurd m mem, fun _ => ⟨i_val, grown⟩⟩
    rw [grown, i_val, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl

end AuthzProof.Table
