module
public import Generated
public import Aeneas.Bounded.CollectionLaws
public import Aeneas.Bounded.ScalarLaws

/-! The tree a table draws in its vector of nodes, apart from any code.

    A key is a string of bits, nine for each byte position. A `Shape` is the
    tree itself with the slot of every node. `Drawn` says that a vector holds
    it, and `Sorted` that every fork parts its keys at the first bit where they
    differ. -/

@[expose] public section
open Aeneas.Bounded authz.descriptor.schema
namespace AuthzProof.Table

abbrev Bytes := List Std.U8

/-! ## Bits -/

/-- Bit `n` of a key: bit `n % 9`, from the top, of the byte at `n / 9` plus
    one, and zero past the end. -/
def bit (k : Bytes) (n : Nat) : Bool :=
  match k[n / 9]? with
  | some b => (b.val + 1) / 2 ^ (8 - n % 9) % 2 == 1
  | none => false

/-- Two keys have the same bits before `n`. -/
def Agree (a b : Bytes) (n : Nat) : Prop := ∀ i < n, bit a i = bit b i

theorem Agree.symm {a b n} (h : Agree a b n) : Agree b a n := fun i hi => (h i hi).symm

theorem Agree.trans {a b c n} (h : Agree a b n) (g : Agree b c n) : Agree a c n :=
  fun i hi => (h i hi).trans (g i hi)

theorem Agree.mono {a b m n} (h : Agree a b n) (le : m ≤ n) : Agree a b m :=
  fun i hi => h i (Nat.lt_of_lt_of_le hi le)

private theorem nine_bits {m n : Nat} (hm : m < 512) (hn : n < 512)
    (h : ∀ r < 9, (m / 2 ^ (8 - r) % 2 == 1) = (n / 2 ^ (8 - r) % 2 == 1)) : m = n := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 9
  · have := h (8 - i) (by omega)
    rw [show 8 - (8 - i) = i by omega] at this
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    exact this
  · have big : 512 ≤ 2 ^ i := Nat.pow_le_pow_right (n := 2) (by decide) (show 9 ≤ i by omega)
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

/-- The nine bits of a position determine whether it holds a byte, and which. -/
theorem position_eq {a b : Bytes} (i : Nat)
    (h : ∀ r < 9, bit a (9 * i + r) = bit b (9 * i + r)) : a[i]? = b[i]? := by
  have h' : ∀ r < 9, (match a[i]? with
        | some b => (b.val + 1) / 2 ^ (8 - r) % 2 == 1 | none => false) =
      (match b[i]? with
        | some b => (b.val + 1) / 2 ^ (8 - r) % 2 == 1 | none => false) := by
    intro r hr
    have := h r hr
    simpa only [bit, show (9 * i + r) / 9 = i by omega, show (9 * i + r) % 9 = r by omega]
      using this
  have bound (x : Std.U8) : x.val < 256 := x.bound
  cases ha : a[i]? with
  | none =>
    cases hb : b[i]? with
    | none => rfl
    | some y =>
      have := nine_bits (m := 0) (n := y.val + 1) (by omega) (by have := bound y; omega)
        (fun r hr => by have := h' r hr; simp only [ha, hb] at this; simpa using this)
      omega
  | some x =>
    cases hb : b[i]? with
    | none =>
      have := nine_bits (m := x.val + 1) (n := 0) (by have := bound x; omega) (by omega)
        (fun r hr => by have := h' r hr; simp only [ha, hb] at this; simpa using this)
      omega
    | some y =>
      have := nine_bits (m := x.val + 1) (n := y.val + 1) (by have := bound x; omega)
        (by have := bound y; omega)
        (fun r hr => by have := h' r hr; simp only [ha, hb] at this; exact this)
      exact congrArg some (UScalar.val_inj (by omega))

/-- A key is determined by its own bits and the nine after them. -/
theorem Agree.eq {a b : Bytes} (h : Agree a b (9 * (b.length + 1))) : a = b := by
  have same : ∀ i ≤ b.length, a[i]? = b[i]? :=
    fun i hi => position_eq i fun r hr => h _ (by omega)
  have short : a.length ≤ b.length := by simpa using same b.length (Nat.le_refl _)
  apply List.ext_getElem?
  intro i
  by_cases hi : i ≤ b.length
  · exact same i hi
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-! ## Trees -/

inductive Shape where
  | key (slot index : Std.Usize)
  | fork (slot bit index : Std.Usize) (zero one : Shape)

namespace Shape

/-- Where the root is drawn. -/
def slot : Shape → Std.Usize
  | key x _ => x
  | fork x _ _ _ _ => x

/-- The key that stands for all below the root. -/
def index : Shape → Std.Usize
  | key _ i => i
  | fork _ _ i _ _ => i

def slots : Shape → List Nat
  | key x _ => [x.val]
  | fork x _ _ l r => x.val :: (l.slots ++ r.slots)

def keys : Shape → List Nat
  | key _ i => [i.val]
  | fork _ _ _ l r => l.keys ++ r.keys

/-- The part where a walk along `k` stops: at a key, or at a fork that tests
    bit `limit` or a later one. -/
def walk (k : Bytes) (limit : Nat) : Shape → Shape
  | key x i => key x i
  | fork x b i l r =>
    if limit ≤ b.val then fork x b i l r
    else if bit k b.val then r.walk k limit else l.walk k limit

/-- The same tree with its root drawn at `x`. -/
def move (x : Std.Usize) : Shape → Shape
  | key _ i => key x i
  | fork _ b i l r => fork x b i l r

/-- A fork at bit `d` in place of `s`, between `s` moved to `old` and the key
    `k`, numbered `new` and drawn at `leaf`. -/
def join (k : Bytes) (d new old leaf : Std.Usize) (s : Shape) : Shape :=
  if bit k d.val then fork s.slot d new (s.move old) (key leaf new)
  else fork s.slot d new (key leaf new) (s.move old)

/-- The tree with `k` joined where a walk to bit `d` stops. -/
def graft (k : Bytes) (d new old leaf : Std.Usize) : Shape → Shape
  | key x i => join k d new old leaf (key x i)
  | fork x b i l r =>
    if d.val ≤ b.val then join k d new old leaf (fork x b i l r)
    else if bit k b.val then fork x b i l (r.graft k d new old leaf)
    else fork x b i (l.graft k d new old leaf) r

theorem slot_mem (s : Shape) : s.slot.val ∈ s.slots := by
  cases s <;> simp [slot, slots]

theorem walk_slot (k : Bytes) (limit : Nat) (s : Shape) :
    (s.walk k limit).slot.val ∈ s.slots := by
  induction s with
  | key x i => simp [walk, slot, slots]
  | fork x b i l r hl hr =>
    rw [walk]
    split
    · exact slot_mem _
    · split <;> simp [slots, hl, hr]

@[simp] theorem graft_slot (k : Bytes) (d new old leaf : Std.Usize) (s : Shape) :
    (s.graft k d new old leaf).slot = s.slot := by
  cases s with
  | key x i => rw [graft, join]; split <;> rfl
  | fork x b i l r =>
    rw [graft]
    split
    · rw [join]; split <;> rfl
    · split <;> rfl

theorem mem_join {k : Bytes} {d new old leaf : Std.Usize} {s : Shape} {i : Nat} :
    i ∈ (s.join k d new old leaf).keys ↔ i ∈ s.keys ∨ i = new.val := by
  have same : (s.move old).keys = s.keys := by cases s <;> rfl
  rw [join]
  split
  · simp [keys, same]
  · simp [keys, same, or_comm]

theorem mem_graft {k : Bytes} {d new old leaf : Std.Usize} {s : Shape} {i : Nat} :
    i ∈ (s.graft k d new old leaf).keys ↔ i ∈ s.keys ∨ i = new.val := by
  induction s with
  | key x j => exact mem_join
  | fork x b j l r hl hr =>
    rw [graft]
    split
    · exact mem_join
    · split
      · simp only [keys, List.mem_append, hr, or_assoc]
      · simp only [keys, List.mem_append, hl, or_assoc, or_comm (a := i = new.val)]

theorem slots_join (k : Bytes) (d new old leaf : Std.Usize) (s : Shape) :
    (s.join k d new old leaf).slots.Perm (old.val :: leaf.val :: s.slots) := by
  rw [join, List.perm_iff_count]
  intro a
  split <;> cases s <;>
    simp only [slots, move, slot, List.count_cons, List.count_append, List.count_nil] <;> omega

/-- Joining a key draws two more nodes. -/
theorem slots_graft (k : Bytes) (d new old leaf : Std.Usize) (s : Shape) :
    (s.graft k d new old leaf).slots.Perm (old.val :: leaf.val :: s.slots) := by
  induction s with
  | key x j => exact slots_join ..
  | fork x b j l r hl hr =>
    rw [graft]
    split
    · exact slots_join ..
    · rw [List.perm_iff_count] at hl hr ⊢
      intro a
      have hl := hl a
      have hr := hr a
      split <;> simp only [slots, List.count_cons, List.count_append] at hl hr ⊢ <;> omega

end Shape

/-! ## Drawings -/

/-- The nodes of a tree are in their slots. -/
def Drawn (nodes : List table.Node) : Shape → Prop
  | .key x i => nodes[x.val]? = some (.Key i)
  | .fork x b i l r =>
    nodes[x.val]? = some (.Fork b i l.slot r.slot) ∧ Drawn nodes l ∧ Drawn nodes r

namespace Drawn
variable {nodes nodes' : List table.Node}

theorem lt {s : Shape} (h : Drawn nodes s) : ∀ x ∈ s.slots, x < nodes.length := by
  induction s with
  | key x i =>
    intro y hy
    simp only [Shape.slots, List.mem_singleton] at hy
    exact hy ▸ (List.getElem?_eq_some_iff.mp h).1
  | fork x b i l r hl hr =>
    intro y hy
    simp only [Shape.slots, List.mem_cons, List.mem_append] at hy
    rcases hy with rfl | hy | hy
    · exact (List.getElem?_eq_some_iff.mp h.1).1
    · exact hl h.2.1 y hy
    · exact hr h.2.2 y hy

/-- A drawing only depends on its own slots. -/
theorem frame {s : Shape} (h : Drawn nodes s)
    (same : ∀ x ∈ s.slots, nodes'[x]? = nodes[x]?) : Drawn nodes' s := by
  induction s with
  | key x i => exact (same x.val (by simp [Shape.slots])).trans h
  | fork x b i l r hl hr =>
    refine ⟨(same x.val (by simp [Shape.slots])).trans h.1, hl h.2.1 ?_, hr h.2.2 ?_⟩ <;>
      intro y hy <;> exact same y (by simp [Shape.slots, hy])

theorem walk {s : Shape} (h : Drawn nodes s) (k : Bytes) (limit : Nat) :
    Drawn nodes (s.walk k limit) := by
  induction s with
  | key x i => exact h
  | fork x b i l r hl hr =>
    rw [Shape.walk]
    split
    · exact h
    · split
      · exact hr h.2.2
      · exact hl h.2.1

variable {k : Bytes} {d new old leaf : Std.Usize} {x : Nat}

/-- Overwriting the slot where the walk stops, with the node it held copied to
    a new slot, draws the grafted tree. -/
theorem graft {s : Shape} (h : Drawn nodes s) (apart : s.slots.Nodup)
    (at_x : (s.walk k d.val).slot.val = x)
    (kept : ∀ y < nodes.length, y ≠ x → nodes'[y]? = nodes[y]?)
    (moved : nodes'[old.val]? = nodes[x]?)
    (added : nodes'[leaf.val]? = some (.Key new))
    (forked : nodes'[x]? = some
      (if bit k d.val then .Fork d new old leaf else .Fork d new leaf old)) :
    Drawn nodes' (s.graft k d new old leaf) := by
  induction s with
  | key y i =>
    subst at_x
    simp only [Shape.walk, Shape.slot] at moved forked
    rw [Shape.graft, Shape.join]
    split <;> rename_i side <;> simp only [side, ite_true, ite_false, Bool.false_eq_true] at forked
    · exact ⟨forked, moved.trans h, added⟩
    · exact ⟨forked, added, moved.trans h⟩
  | fork y b i l r hl hr =>
    have bounds := h.lt
    simp only [Shape.slots, List.nodup_cons, List.mem_append, List.nodup_append, not_or,
      List.mem_cons] at apart bounds
    obtain ⟨⟨yl, yr⟩, nl, nr, lr⟩ := apart
    rw [Shape.graft]
    rw [Shape.walk] at at_x
    by_cases stop : d.val ≤ b.val
    · rw [ite_eq_left stop] at at_x ⊢
      subst at_x
      simp only [Shape.slot] at moved forked kept
      have left : Drawn nodes' l := h.2.1.frame fun z hz =>
        kept z (bounds z (.inr (.inl hz))) (fun e => yl (e ▸ hz))
      have right : Drawn nodes' r := h.2.2.frame fun z hz =>
        kept z (bounds z (.inr (.inr hz))) (fun e => yr (e ▸ hz))
      rw [Shape.join]
      split <;> rename_i side <;> simp only [side, ite_true, ite_false, Bool.false_eq_true] at forked
      · exact ⟨forked, ⟨moved.trans h.1, left, right⟩, added⟩
      · exact ⟨forked, added, ⟨moved.trans h.1, left, right⟩⟩
    · rw [ite_eq_right stop] at at_x ⊢
      split <;> rename_i side <;> simp only [side, ite_true, ite_false, Bool.false_eq_true] at at_x
      · have on : x ∈ r.slots := at_x ▸ Shape.walk_slot k d.val r
        refine ⟨?_, h.2.1.frame fun z hz => ?_, hr h.2.2 nr at_x⟩
        · rw [Shape.graft_slot, kept _ (bounds _ (.inl rfl)) (fun e => yr (e ▸ on))]
          exact h.1
        · exact kept z (bounds z (.inr (.inl hz))) (fun e => lr _ hz _ on e)
      · have on : x ∈ l.slots := at_x ▸ Shape.walk_slot k d.val l
        refine ⟨?_, hl h.2.1 nl at_x, h.2.2.frame fun z hz => ?_⟩
        · rw [Shape.graft_slot, kept _ (bounds _ (.inl rfl)) (fun e => yl (e ▸ on))]
          exact h.1
        · exact kept z (bounds z (.inr (.inr hz))) (fun e => lr _ on _ hz e.symm)

end Drawn

/-! ## Order -/

/-- Every fork tests bit `lo` or a later one, and a later one than the forks
    above it. The keys below it agree before that bit, and the bit parts them. -/
def Sorted (K : Nat → Bytes) : Nat → Shape → Prop
  | _, .key _ _ => True
  | lo, .fork _ b i l r =>
    lo ≤ b.val ∧ i.val ∈ l.keys ++ r.keys ∧
      (∀ j ∈ l.keys ++ r.keys, Agree (K j) (K i.val) b.val) ∧
      (∀ j ∈ l.keys, bit (K j) b.val = false) ∧ (∀ j ∈ r.keys, bit (K j) b.val = true) ∧
      Sorted K (b.val + 1) l ∧ Sorted K (b.val + 1) r

namespace Sorted
variable {K K' : Nat → Bytes} {k : Bytes} {lo limit : Nat}

theorem congr {s : Shape} (h : Sorted K lo s) (same : ∀ i ∈ s.keys, K' i = K i) :
    Sorted K' lo s := by
  induction s generalizing lo with
  | key x i => trivial
  | fork x b i l r hl hr =>
    obtain ⟨le, mem, agree, zeros, ones, sl, sr⟩ := h
    have same : ∀ i ∈ l.keys ++ r.keys, K' i = K i := same
    have left : ∀ i ∈ l.keys, K' i = K i := fun i hi => same i (List.mem_append_left _ hi)
    have right : ∀ i ∈ r.keys, K' i = K i := fun i hi => same i (List.mem_append_right _ hi)
    refine ⟨le, mem, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, hl sl left, hr sr right⟩
    · rw [same j hj, same _ mem]; exact agree j hj
    · rw [left j hj]; exact zeros j hj
    · rw [right j hj]; exact ones j hj

theorem index_mem {s : Shape} (h : Sorted K lo s) : s.index.val ∈ s.keys := by
  cases s with
  | key x i => simp [Shape.index, Shape.keys]
  | fork x b i l r => exact h.2.1

theorem walk {s : Shape} (h : Sorted K lo s) (k : Bytes) (limit : Nat) :
    ∃ lo', Sorted K lo' (s.walk k limit) := by
  induction s generalizing lo with
  | key x i => exact ⟨0, trivial⟩
  | fork x b i l r hl hr =>
    rw [Shape.walk]
    split
    · exact ⟨lo, h⟩
    · split
      · exact hr h.2.2.2.2.2.2
      · exact hl h.2.2.2.2.2.1

theorem walk_subset (s : Shape) (k : Bytes) (limit : Nat) :
    ∀ i ∈ (s.walk k limit).keys, i ∈ s.keys := by
  induction s with
  | key x i => exact fun _ h => h
  | fork x b i l r hl hr =>
    intro j hj
    rw [Shape.walk] at hj
    split at hj
    · exact hj
    · split at hj
      · exact List.mem_append_right _ (hr j hj)
      · exact List.mem_append_left _ (hl j hj)

theorem walk_index {s : Shape} (h : Sorted K lo s) (k : Bytes) (limit : Nat) :
    (s.walk k limit).index.val ∈ s.keys :=
  have ⟨_, w⟩ := h.walk k limit
  walk_subset s k limit _ w.index_mem

/-- A walk along a key of the tree stops above that key. -/
theorem walk_mem {s : Shape} (h : Sorted K lo s) {j : Nat} (hj : j ∈ s.keys) :
    j ∈ (s.walk (K j) limit).keys := by
  induction s generalizing lo with
  | key x i => exact hj
  | fork x b i l r hl hr =>
    obtain ⟨_, _, _, zeros, ones, sl, sr⟩ := h
    rw [Shape.walk]
    split
    · exact hj
    · rcases List.mem_append.mp hj with hj | hj
      · rw [ite_eq_right (by simp [zeros j hj])]; exact hl sl hj
      · rw [ite_eq_left (ones j hj)]; exact hr sr hj

/-- All keys below the place where a walk stops agree before its limit. -/
theorem walk_agree {s : Shape} (h : Sorted K lo s) {j : Nat}
    (hj : j ∈ (s.walk k limit).keys) :
    Agree (K j) (K (s.walk k limit).index.val) limit := by
  induction s generalizing lo with
  | key x i =>
    simp only [Shape.walk, Shape.keys, List.mem_singleton] at hj
    subst hj
    exact fun _ _ => rfl
  | fork x b i l r hl hr =>
    obtain ⟨_, _, agree, _, _, sl, sr⟩ := h
    rw [Shape.walk] at hj ⊢
    split at hj <;> rename_i stop
    · rw [ite_eq_left stop]; exact (agree j hj).mono stop
    · rw [ite_eq_right stop]
      split at hj <;> rename_i side
      · rw [ite_eq_left side]; exact hr sr hj
      · rw [ite_eq_right side]; exact hl sl hj

/-- Two keys of the tree with different numbers are spelled differently. -/
theorem injective {s : Shape} (h : Sorted K lo s) {i j : Nat} (hi : i ∈ s.keys)
    (hj : j ∈ s.keys) (same : K i = K j) : i = j := by
  induction s generalizing lo with
  | key x n =>
    simp only [Shape.keys, List.mem_singleton] at hi hj
    rw [hi, hj]
  | fork x b n l r hl hr =>
    obtain ⟨_, _, _, zeros, ones, sl, sr⟩ := h
    rcases List.mem_append.mp hi with hi | hi <;> rcases List.mem_append.mp hj with hj | hj
    · exact hl sl hi hj
    · have := zeros i hi; rw [same, ones j hj] at this; cases this
    · have := ones i hi; rw [same, zeros j hj] at this; cases this
    · exact hr sr hi hj

variable {d new old leaf : Std.Usize}

/-- If the key found for `k` first differs from it at `d`, then so does every
    key below the place where a walk to `d` stops, and no fork tests `d`. -/
theorem parting {s : Shape} (h : Sorted K lo s) (within : d.val < limit)
    (agree : Agree (K (s.walk k limit).index.val) k d.val)
    (differ : bit (K (s.walk k limit).index.val) d.val ≠ bit k d.val) :
    Sorted K (d.val + 1) (s.walk k d.val) ∧ ∀ i ∈ (s.walk k d.val).keys,
      Agree (K i) k d.val ∧ bit (K i) d.val ≠ bit k d.val := by
  induction s generalizing lo with
  | key x i =>
    refine ⟨trivial, fun j hj => ?_⟩
    simp only [Shape.walk, Shape.keys, List.mem_singleton] at hj
    subst hj
    exact ⟨agree, differ⟩
  | fork x b i l r hl hr =>
    have near := h.walk_index k limit
    have whole := h
    obtain ⟨_, mem, alike, zeros, ones, sl, sr⟩ := h
    by_cases stop : d.val ≤ b.val
    · have later : d.val ≠ b.val := by
        intro e
        rw [Shape.walk, ite_eq_right (by omega)] at differ
        split at differ <;> rename_i side
        · exact differ (by rw [e, side]; exact ones _ (sr.walk_index k limit))
        · exact differ (by rw [e, zeros _ (sl.walk_index k limit)]; simpa using side)
      rw [Shape.walk, ite_eq_left stop]
      refine ⟨⟨by omega, mem, alike, zeros, ones, sl, sr⟩, fun j hj => ?_⟩
      have both : Agree (K j) (K _) b.val := (alike j hj).trans (alike _ near).symm
      exact ⟨(both.mono stop).trans agree, by rw [both d.val (by omega)]; exact differ⟩
    · have on : ¬ limit ≤ b.val := by omega
      rw [Shape.walk, ite_eq_right on] at agree differ
      rw [Shape.walk, ite_eq_right stop]
      split <;> rename_i side <;> simp only [side, ite_true, ite_false, Bool.false_eq_true] at agree differ
      · exact hr sr agree differ
      · exact hl sl agree differ

theorem move {s : Shape} (h : Sorted K lo s) (x : Std.Usize) : Sorted K lo (s.move x) := by
  cases s <;> exact h

theorem join {s : Shape} (named : K new.val = k) (h : Sorted K (d.val + 1) s)
    (parts : ∀ i ∈ s.keys, Agree (K i) k d.val ∧ bit (K i) d.val ≠ bit k d.val)
    (le : lo ≤ d.val) : Sorted K lo (s.join k d new old leaf) := by
  have keys : (s.move old).keys = s.keys := by cases s <;> rfl
  have alike : ∀ i, i ∈ s.keys ∨ i = new.val → Agree (K i) (K new.val) d.val := by
    rintro i (hi | rfl)
    · rw [named]; exact (parts i hi).1
    · exact fun _ _ => rfl
  rw [Shape.join]
  split <;> rename_i side
  · refine ⟨le, by simp [Shape.keys], fun i hi => alike i ?_, fun i hi => ?_, fun i hi => ?_,
      h.move old, trivial⟩
    · simpa [Shape.keys, keys] using hi
    · have := (parts i (keys ▸ hi)).2; rw [side] at this; simpa using this
    · simp only [Shape.keys, List.mem_singleton] at hi; rw [hi, named]; exact side
  · refine ⟨le, by simp [Shape.keys], fun i hi => alike i ?_, fun i hi => ?_, fun i hi => ?_,
      trivial, h.move old⟩
    · simpa [Shape.keys, keys, or_comm] using hi
    · simp only [Shape.keys, List.mem_singleton] at hi; rw [hi, named]; simpa using side
    · have := (parts i (keys ▸ hi)).2
      cases hb : bit (K i) d.val
      · rw [hb] at this; exact absurd (by simpa using side) (Ne.symm this)
      · rfl

theorem graft {s : Shape} (h : Sorted K lo s) (named : K new.val = k) (le : lo ≤ d.val)
    (below : Sorted K (d.val + 1) (s.walk k d.val))
    (parts : ∀ i ∈ (s.walk k d.val).keys, Agree (K i) k d.val ∧ bit (K i) d.val ≠ bit k d.val) :
    Sorted K lo (s.graft k d new old leaf) := by
  induction s generalizing lo with
  | key x i => exact join named below parts le
  | fork x b i l r hl hr =>
    have witness := below.index_mem
    have inside := walk_subset _ k d.val _ witness
    have close := (parts _ witness).1
    obtain ⟨lb, mem, alike, zeros, ones, sl, sr⟩ := h
    rw [Shape.walk] at below parts
    rw [Shape.graft]
    by_cases stop : d.val ≤ b.val
    · rw [ite_eq_left stop] at below parts ⊢
      exact join named below parts le
    · rw [ite_eq_right stop] at below parts ⊢
      have fresh : Agree (K new.val) (K i.val) b.val := by
        rw [named]; exact (close.mono (by omega)).symm.trans (alike _ inside)
      split <;> rename_i side <;> simp only [side, ite_true, ite_false, Bool.false_eq_true] at below parts
      · refine ⟨lb, ?_, fun j hj => ?_, zeros, fun j hj => ?_, sl,
          hr sr (by omega) below parts⟩
        · rcases List.mem_append.mp mem with m | m
          · exact List.mem_append_left _ m
          · exact List.mem_append_right _ (Shape.mem_graft.mpr (.inl m))
        · rcases List.mem_append.mp hj with m | m
          · exact alike j (List.mem_append_left _ m)
          · rcases Shape.mem_graft.mp m with m | rfl
            · exact alike j (List.mem_append_right _ m)
            · exact fresh
        · rcases Shape.mem_graft.mp hj with m | rfl
          · exact ones j m
          · rw [named]; exact side
      · refine ⟨lb, ?_, fun j hj => ?_, fun j hj => ?_, ones,
          hl sl (by omega) below parts, sr⟩
        · rcases List.mem_append.mp mem with m | m
          · exact List.mem_append_left _ (Shape.mem_graft.mpr (.inl m))
          · exact List.mem_append_right _ m
        · rcases List.mem_append.mp hj with m | m
          · rcases Shape.mem_graft.mp m with m | rfl
            · exact alike j (List.mem_append_left _ m)
            · exact fresh
          · exact alike j (List.mem_append_right _ m)
        · rcases Shape.mem_graft.mp hj with m | rfl
          · exact zeros j m
          · rw [named]; simpa using side

end Sorted
end AuthzProof.Table
