module
public import AuthzProof.ContextCodecOrdering
public import AuthzProof.ContextProjectionGeometry

/-! Names, keys and holes are sent in UTF-16 order of their complete spelling.
    A name comes before everything beneath it. Inserting into a sorted list keeps
    it sorted and adds exactly the new entry. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
set_option linter.deprecated.syntax false

namespace AuthzProof.NameOrder
open Triple ContextWire ContextProjectionGeometry

abbrev Before (a b : Bytes) : Prop := KeyCompare a b .lt

theorem before_append (a : Bytes) {b : Bytes} (more : b ≠ []) : Before a (a ++ b) := by
  induction a with
  | nil => cases b with
    | nil => exact absurd rfl more
    | cons => exact .shortLeft
  | cons x xs ih => exact .equalHead ih

theorem before_irrefl (a : Bytes) : ¬ Before a a := by
  induction a with
  | nil => intro h; cases h
  | cons x xs ih =>
    intro h; cases h with
    | less p => omega
    | equalHead t => exact ih t

theorem before_trans {a b c : Bytes} (h : Before a b) (g : Before b c) : Before a c := by
  induction a generalizing b c with
  | nil => cases h; cases g <;> exact .shortLeft
  | cons x xs ih =>
    cases h with
    | less p => cases g with
      | less q => exact .less (by omega)
      | equalHead t => exact .less p
    | equalHead t => cases g with
      | less q => exact .less q
      | equalHead u => exact .equalHead (ih t u)

theorem compare_swap {a b : Bytes} {k} (h : KeyCompare a b k) (gt : k = .gt) : Before b a := by
  induction h with
  | empty | shortLeft | less => cases gt
  | shortRight => exact .shortLeft
  | greater p => exact .less p
  | equalHead _ ih => exact .equalHead (ih gt)

theorem compare_eq {a b : Bytes} {k} (h : KeyCompare a b k) (eq : k = .eq) : a = b := by
  induction h with
  | empty => rfl
  | shortLeft | less | shortRight | greater => cases eq
  | equalHead _ ih => rw [ih eq]

abbrev Lt {α : Type} (f : α → Bytes) (a b : α) : Prop := Before (f a) (f b)

/-- A sorted list is determined by its members. -/
theorem sorted_unique {α : Type} {f : α → Bytes} {xs ys : List α} (hx : xs.Pairwise (Lt f))
    (hy : ys.Pairwise (Lt f)) (same : ∀ a, a ∈ xs ↔ a ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => rfl
    | cons y ys => exact absurd ((same y).mpr List.mem_cons_self) List.not_mem_nil
  | cons x xs ih =>
    cases ys with
    | nil => exact absurd ((same x).mp List.mem_cons_self) List.not_mem_nil
    | cons y ys =>
      obtain ⟨xa, xr⟩ := List.pairwise_cons.mp hx
      obtain ⟨ya, yr⟩ := List.pairwise_cons.mp hy
      have head : x = y := by
        rcases List.mem_cons.mp ((same x).mp List.mem_cons_self) with h | h
        · exact h
        rcases List.mem_cons.mp ((same y).mpr List.mem_cons_self) with g | g
        · exact g.symm
        exact (before_irrefl _ (before_trans (xa _ g) (ya _ h))).elim
      subst head
      rw [ih xr yr fun a => ?_]
      constructor
      · intro h
        rcases List.mem_cons.mp ((same a).mp (List.mem_cons_of_mem _ h)) with rfl | g
        · exact (before_irrefl _ (xa _ h)).elim
        · exact g
      · intro h
        rcases List.mem_cons.mp ((same a).mpr (List.mem_cons_of_mem _ h)) with rfl | g
        · exact (before_irrefl _ (ya _ h)).elim
        · exact g

theorem Sorted.nodup {α : Type} {f : α → Bytes} {xs : List α} (h : xs.Pairwise (Lt f)) : xs.Nodup :=
  List.Pairwise.imp (fun {a b} (lt : Lt f a b) (eq : a = b) => before_irrefl _ (eq ▸ lt)) h

/-- The part of a sorted list copied so far, and whether the new entry is in it. -/
structure Placing {α : Type} (f : α → Bytes) (xs : List α) (x : α) (i : Nat) (placed : Bool)
    (out : List α) : Prop where
  le : i ≤ xs.length
  size : out.length ≤ i + 1
  start : placed = false → out.length = i
  sorted : out.Pairwise (Lt f)
  mem : ∀ a, a ∈ out ↔ a ∈ xs.take i ∨ (placed = true ∧ a = x)
  ahead : ∀ a ∈ out, ∀ b ∈ xs.drop i, Lt f a b
  below : placed = false → ∀ a ∈ out, Lt f a x

section
variable {α : Type} {f : α → Bytes} {xs : List α} {x b : α} {i : Nat} {placed : Bool} {out : List α}

theorem Placing.nil : Placing f xs x 0 false [] :=
  ⟨Nat.zero_le _, by simp, fun _ => rfl, .nil, by simp, by simp, by simp⟩

private theorem after (sorted : xs.Pairwise (Lt f)) (at_ : xs[i]? = some b) :
    ∀ c ∈ xs.drop (i + 1), Lt f b c := by
  have lt := (List.getElem?_eq_some_iff.mp at_).1
  have cut : xs.drop i = b :: xs.drop (i + 1) := by
    rw [List.drop_eq_getElem_cons lt, (List.getElem?_eq_some_iff.mp at_).2]
  exact (List.pairwise_cons.mp (cut ▸ sorted.sublist (List.drop_sublist i xs))).1

private theorem split_at (at_ : xs[i]? = some b) : xs.drop i = b :: xs.drop (i + 1) := by
  have lt := (List.getElem?_eq_some_iff.mp at_).1
  rw [List.drop_eq_getElem_cons lt, (List.getElem?_eq_some_iff.mp at_).2]

private theorem sorted_push (h : out.Pairwise (Lt f)) (last : ∀ a ∈ out, Lt f a b) :
    (out ++ [b]).Pairwise (Lt f) :=
  List.pairwise_append.mpr ⟨h, List.pairwise_singleton .., fun a m c n => by
    rw [List.mem_singleton.mp n]; exact last a m⟩

theorem Placing.insert (h : Placing f xs x i false out) (sorted : xs.Pairwise (Lt f))
    (at_ : xs[i]? = some b) (lt : Lt f x b) : Placing f xs x i true (out ++ [x]) := by
  refine ⟨h.le, by have := h.start rfl; simp; omega, nofun, sorted_push h.sorted (h.below rfl), ?_, ?_, nofun⟩
  · intro a; simp [h.mem]
  · intro a m c n
    rcases List.mem_append.mp m with m | m
    · exact h.ahead a m c n
    · rw [List.mem_singleton.mp m]
      rw [split_at at_] at n
      rcases List.mem_cons.mp n with rfl | n
      · exact lt
      · exact before_trans lt (after sorted at_ c n)

theorem Placing.keep (h : Placing f xs x i placed out) (sorted : xs.Pairwise (Lt f))
    (at_ : xs[i]? = some b) (lt : placed = false → Lt f b x) :
    Placing f xs x (i + 1) placed (out ++ [b]) := by
  have bound := (List.getElem?_eq_some_iff.mp at_).1
  have here : ∀ a ∈ out, Lt f a b := fun a m => h.ahead a m b (by rw [split_at at_]; exact List.mem_cons_self)
  refine ⟨bound, by have := h.size; simp; omega, fun e => by have := h.start e; simp; omega,
    sorted_push h.sorted here, ?_, ?_, ?_⟩
  · intro a
    rw [List.take_add_one, at_]
    simp only [List.mem_append, h.mem, Option.toList_some]
    grind
  · intro a m c n
    rcases List.mem_append.mp m with m | m
    · exact h.ahead a m c (by rw [split_at at_]; exact List.mem_cons_of_mem _ n)
    · rw [List.mem_singleton.mp m]; exact after sorted at_ c n
  · intro e a m
    rcases List.mem_append.mp m with m | m
    · exact h.below e a m
    · rw [List.mem_singleton.mp m]; exact lt e

theorem Placing.step (h : Placing f xs x i placed out) (sorted : xs.Pairwise (Lt f)) (at_ : xs[i]? = some b)
    {order} (cmp : KeyCompare (f b) (f x) order) (fits : placed = false → order = .lt)
    {j : Nat} {ys : List α} (next : j = i + 1) (grown : ys = out ++ [b]) :
    Placing f xs x j placed ys ∧ xs.length - j < xs.length - i := by
  subst next grown
  exact ⟨h.keep sorted at_ fun e => by cases fits e; exact cmp, by have := (List.getElem?_eq_some_iff.mp at_).1; omega⟩

theorem Placing.pass (h : Placing f xs x i placed out) (sorted : xs.Pairwise (Lt f)) (at_ : xs[i]? = some b)
    (in_ : placed = true) {j : Nat} {ys : List α} (next : j = i + 1) (grown : ys = out ++ [b]) :
    Placing f xs x j placed ys ∧ xs.length - j < xs.length - i := by
  subst next grown in_
  exact ⟨h.keep sorted at_ nofun, by have := (List.getElem?_eq_some_iff.mp at_).1; omega⟩

theorem Placing.both (h : Placing f xs x i false out) (sorted : xs.Pairwise (Lt f)) (at_ : xs[i]? = some b)
    (cmp : KeyCompare (f b) (f x) .gt) {j : Nat} {ys zs : List α} (next : j = i + 1)
    (put : ys = out ++ [x]) (grown : zs = ys ++ [b]) :
    Placing f xs x j true zs ∧ xs.length - j < xs.length - i := by
  subst next put grown
  exact ⟨(h.insert sorted at_ (compare_swap cmp rfl)).keep sorted at_ nofun,
    by have := (List.getElem?_eq_some_iff.mp at_).1; omega⟩

/-- The sorted list with one entry more. -/
def Added (f : α → Bytes) (xs : List α) (x : α) (ys : List α) : Prop :=
  ys.Pairwise (Lt f) ∧ (∀ a, a ∈ ys ↔ a ∈ xs ∨ a = x) ∧ ys.length ≤ xs.length + 1

theorem Placing.done (h : Placing f xs x i true out) (last : xs.length ≤ i) : Added f xs x out :=
  ⟨h.sorted, fun a => by rw [h.mem, List.take_of_length_le last]; simp, by have := h.size; have := h.le; omega⟩

theorem Placing.close (h : Placing f xs x i false out) (last : xs.length ≤ i) {ys : List α}
    (put : ys = out ++ [x]) : Added f xs x ys :=
  put ▸ ⟨sorted_push h.sorted (h.below rfl), fun a => by simp [h.mem, List.take_of_length_le last],
    by have := h.size; have := h.start rfl; have := h.le; simp; omega⟩

theorem added_same (sorted : xs.Pairwise (Lt f)) (m : x ∈ xs) : Added f xs x xs :=
  ⟨sorted, fun a => ⟨.inl, fun h => h.elim id (· ▸ m)⟩, by omega⟩
end

abbrev path (n : name.Name) : Bytes := n.path.bytes.val

theorem name_inj {a b : name.Name} (ha : Canonical a) (hb : Canonical b) (same : path a = path b) : a = b := by
  refine (nameEqualityTrue ha hb).mp ?_
  have eq : a.path = b.path := by
    rcases ea : a.path with ⟨x⟩
    rcases eb : b.path with ⟨y⟩
    simp only [path, ea, eb] at same
    rw [Slice.val_inj same]
  simp [nameEquality, eq]

/-- A name comes before every name strictly beneath it. -/
theorem before_below {a b : name.Name} (ha : Canonical a) (hb : Canonical b) (h : StrictBelow a b) :
    Lt path a b := by
  obtain ⟨tail, eq⟩ := spelling_prefix h.1
  have pa : path a = _ := represented ha
  have pb : path b = _ := represented hb
  show Before _ _
  rw [pb, ← eq, ← pa]
  refine before_append _ fun none => ?_
  have same : a = b := name_inj ha hb (by rw [pb, ← eq, ← pa, none, List.append_nil])
  exact Nat.lt_irrefl _ (same ▸ h.2)

@[spec] theorem name_order_spec (l r : name.Name) :
    ⦃⌜True⌝⦄ context.name_order l r ⦃⇓ k => ⌜KeyCompare (path l) (path r) k⌝⦄ := by
  have h := utf16_compare_spec l.path r.path
  unfold context.name_order
  simpa [name.Name.as_str, alloc.string.String.deref, alloc.string.String.as_str] using h

theorem inside {α : Type} (v : alloc.vec.Vec α) (i : Std.Usize) : i < v.len ↔ i.val < v.val.length := by
  rw [← v.len_val]; exact Iff.rfl

theorem outside {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} (h : ¬ i < v.len) : v.val.length ≤ i.val :=
  Nat.le_of_not_lt (mt (inside v i).mpr h)

theorem insert_name (xs : alloc.vec.Vec name.Name) (x : name.Name)
    (canon : ∀ n ∈ xs.val, Canonical n) (cx : Canonical x) (sorted : xs.val.Pairwise (Lt path))
    (room : xs.val.length + 2 < UScalarTy.Usize.size) :
    ∃ ys, context.insert_sorted_name xs x = .ok ys ∧ Added path xs.val x ys.val := by
  have walk : ⦃⌜True⌝⦄ context.insert_sorted_name_loop xs x (alloc.vec.Vec.new name.Name) false ⟨0, by decide⟩
      ⦃⇓ ys => ⌜Added path xs.val x ys.val⌝⦄ := by
    refine loop_total (σ := alloc.vec.Vec name.Name × Bool × Std.Usize)
      (fun s => Placing path xs.val x s.2.2.val s.2.1 s.1.val) (fun s => xs.val.length - s.2.2.val)
      (fun ys : alloc.vec.Vec name.Name => Added path xs.val x ys.val) ?_ _ .nil ?_
    · rintro ⟨out, placed, i⟩ inv
      dsimp only at inv ⊢
      have le := inv.le
      have size := inv.size
      unfold context.insert_sorted_name_loop.body
      simp only [nameClone]
      mvcgen
      all_goals
        first
          | (have within : i.val < xs.val.length := (inside _ _).mp ‹_›
             first
               | exact within
               | (simp only [‹_ = _ ++ [x]›, List.length_append, List.length_singleton]
                  have := inv.start (by simpa using ‹¬placed = true›); omega)
               | omega)
          | (have := inv.start (by simpa using ‹¬placed = true›); omega)
          | exact inv.step sorted ‹_› ‹_› (by grind) ‹_› ‹_›
          | (obtain rfl : placed = false := by simpa using ‹¬placed = true›
             exact inv.both sorted ‹_› ‹_› ‹_› ‹_› ‹_›)
          | exact added_same sorted (name_inj (canon _ (List.mem_of_getElem? ‹_›)) cx (compare_eq ‹_› rfl) ▸
              List.mem_of_getElem? ‹_›)
          | (obtain rfl : placed = true := ‹_›; exact inv.done (outside ‹_›))
          | (obtain rfl : placed = false := by simpa using ‹¬placed = true›
             exact inv.close (outside ‹_›) ‹_›)
    · simp only [LoopBound.steps]; simp; omega
  exact total walk trivial

abbrev text (s : Str) : Bytes := s.bytes.val

theorem text_inj {a b : Str} (same : text a = text b) : a = b := by
  rcases a with ⟨x⟩; rcases b with ⟨y⟩
  rw [Slice.val_inj (show x.val = y.val from same)]

theorem insert_text (xs : alloc.vec.Vec Str) (x : Str)
    (sorted : xs.val.Pairwise (Lt text))
    (room : xs.val.length + 2 < UScalarTy.Usize.size) :
    ∃ ys, context.insert_sorted_text xs x = .ok ys ∧ Added text xs.val x ys.val := by
  have walk : ⦃⌜True⌝⦄ context.insert_sorted_text_loop xs x (alloc.vec.Vec.new Str) false ⟨0, by decide⟩
      ⦃⇓ ys => ⌜Added text xs.val x ys.val⌝⦄ := by
    refine loop_total (σ := alloc.vec.Vec Str × Bool × Std.Usize)
      (fun s => Placing text xs.val x s.2.2.val s.2.1 s.1.val) (fun s => xs.val.length - s.2.2.val)
      (fun ys : alloc.vec.Vec Str => Added text xs.val x ys.val) ?_ _ .nil ?_
    · rintro ⟨out, placed, i⟩ inv
      dsimp only at inv ⊢
      have le := inv.le
      have size := inv.size
      unfold context.insert_sorted_text_loop.body
      simp only [alloc.string.String.deref, alloc.string.String.as_str, bind_ok]
      mvcgen
      all_goals
        first
          | (have within : i.val < xs.val.length := (inside _ _).mp ‹_›
             first
               | exact within
               | (simp only [‹_ = _ ++ [x]›, List.length_append, List.length_singleton]
                  have := inv.start (by simpa using ‹¬placed = true›); omega)
               | omega)
          | (have := inv.start (by simpa using ‹¬placed = true›); omega)
          | exact inv.step sorted ‹_› ‹_› (by grind) ‹_› ‹_›
          | (obtain rfl : placed = false := by simpa using ‹¬placed = true›
             exact inv.both sorted ‹_› ‹_› ‹_› ‹_› ‹_›)
          | exact added_same sorted (text_inj (compare_eq ‹_› rfl) ▸
              List.mem_of_getElem? ‹_›)
          | (obtain rfl : placed = true := ‹_›; exact inv.done (outside ‹_›))
          | (obtain rfl : placed = false := by simpa using ‹¬placed = true›
             exact inv.close (outside ‹_›) ‹_›)
    · simp only [LoopBound.steps]; simp; omega
  exact total walk trivial


abbrev holeKey (h : context.Scope) : Bytes := path (ScopeName h)

theorem scopeClone (s : context.Scope) : context.Scope.Insts.CoreCloneClone.clone s = .ok s := by
  cases s <;> simp [context.Scope.Insts.CoreCloneClone.clone, nameClone]

theorem insert_hole (xs : alloc.vec.Vec context.Scope) (x : context.Scope)
    (sorted : xs.val.Pairwise (Lt holeKey)) (fresh : ∀ h ∈ xs.val, holeKey h ≠ holeKey x)
    (room : xs.val.length + 2 < UScalarTy.Usize.size) :
    ∃ ys, context.insert_sorted_hole xs x = .ok ys ∧ Added holeKey xs.val x ys.val := by
  have walk : ⦃⌜True⌝⦄ context.insert_sorted_hole_loop xs x (ScopeName x) (alloc.vec.Vec.new context.Scope) false ⟨0, by decide⟩
      ⦃⇓ r => ⌜Placing holeKey xs.val x xs.val.length r.2 r.1.val⌝⦄ := by
    refine loop_total (σ := alloc.vec.Vec context.Scope × Bool × Std.Usize)
      (fun s => Placing holeKey xs.val x s.2.2.val s.2.1 s.1.val) (fun s => xs.val.length - s.2.2.val)
      (fun r : alloc.vec.Vec context.Scope × Bool => Placing holeKey xs.val x xs.val.length r.2 r.1.val) ?_ _ .nil ?_
    · rintro ⟨out, placed, i⟩ inv
      dsimp only at inv ⊢
      have le := inv.le
      have size := inv.size
      unfold context.insert_sorted_hole_loop.body
      simp only [scope_name_exact, scopeClone, bind_ok]
      mvcgen
      all_goals
        first
          | (have within : i.val < xs.val.length := (inside _ _).mp ‹_›
             first
               | exact within
               | (simp only [‹_ = _ ++ [x]›, List.length_append, List.length_singleton]
                  have := inv.start (by simpa using ‹¬placed = true›); omega)
               | omega)
          | exact inv.step sorted ‹_› (order := .lt) (by assumption) (by grind) ‹_› ‹_›
          | exact inv.pass sorted ‹_› ‹_› ‹_› ‹_›
          | (obtain rfl : placed = false := by simpa using ‹¬placed = true›
             exact inv.both sorted ‹_› ‹_› ‹_› ‹_› ‹_›)
          | exact absurd (compare_eq ‹_› rfl) (fresh _ (List.mem_of_getElem? ‹_›))
          | (obtain done : i.val = xs.val.length := Nat.le_antisymm le (outside ‹_›)
             exact done ▸ inv)
    · simp only [LoopBound.steps]; simp; omega
  obtain ⟨⟨out, placed⟩, run, law⟩ := total walk trivial
  unfold context.insert_sorted_hole
  simp only [scope_name_exact, bind_ok, run]
  cases placed with
  | true => exact ⟨_, rfl, law.done (Nat.le_refl _)⟩
  | false =>
    have start : out.val.length = _ := law.start rfl
    exact ⟨_, alloc.vec.Vec.push_of_lt out x (by omega), law.close (Nat.le_refl _) rfl⟩

end AuthzProof.NameOrder
