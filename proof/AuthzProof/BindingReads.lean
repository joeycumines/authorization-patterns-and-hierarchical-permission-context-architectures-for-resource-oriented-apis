module
public import AuthzProof.GuardsTotal
public import AuthzProof.RequestBinaryBound

/-! Everything binding reads from a decoded message.

    Rows reached from the root are never reached twice, so no walk through a
    message repeats, and what it collects is bounded by the message. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do

set_option linter.deprecated.syntax false

namespace AuthzProof.BindingReads
open Triple RequestPaths RequestAddress GuardsTotal
open RequestBinaryBound (rowWeight fieldWeight)

/-! ## Rows reached from the root -/

/-- Row `x` is reached from the root through `n` references. -/
inductive Reach (m : request.Message) : Nat → Std.Usize → Prop
  | root {x : Std.Usize} (zero : x.val = 0) : Reach m 0 x
  | step {n p c row} (above : Reach m n p) (here : m.rows.val[p.val]? = some row)
      (to : c ∈ row.fields.val.flatMap children) : Reach m (n + 1) c

def Under (m : request.Message) (x : Std.Usize) : Prop := ∃ n, Reach m n x

theorem refers_mem {m : request.Message} {p : Nat} {row c} (here : m.rows.val[p]? = some row)
    (to : c ∈ row.fields.val.flatMap children) : c ∈ references m.rows.val :=
  List.mem_flatMap.mpr ⟨row, List.mem_of_getElem? here, to⟩

theorem above_unique {m : request.Message} (tree : Tree m) {p q c : Std.Usize} {row row'}
    (hp : m.rows.val[p.val]? = some row) (hq : m.rows.val[q.val]? = some row')
    (cp : c ∈ row.fields.val.flatMap children) (cq : c ∈ row'.fields.val.flatMap children) : p = q := by
  apply UScalar.val_inj
  have apart := (List.pairwise_flatMap.mp tree.single).2
  rw [List.pairwise_iff_getElem] at apart
  obtain ⟨hl, er⟩ := List.getElem?_eq_some_iff.mp hp
  obtain ⟨hl', er'⟩ := List.getElem?_eq_some_iff.mp hq
  rcases Nat.lt_trichotomy p.val q.val with lt | e | lt
  · exact absurd rfl (apart _ _ hl hl' lt c (er ▸ cp) c (er' ▸ cq))
  · exact e
  · exact absurd rfl (apart _ _ hl' hl lt c (er' ▸ cq) c (er ▸ cp))

theorem Reach.depth {m : request.Message} (tree : Tree m) {n k x} (h : Reach m n x) (h' : Reach m k x) :
    n = k := by
  induction h generalizing k with
  | root zero => cases h' with
    | root => rfl
    | step _ here to => exact absurd zero (tree.top _ (refers_mem here to))
  | step _ here to ih => cases h' with
    | root zero => exact absurd zero (tree.top _ (refers_mem here to))
    | step above' here' to' =>
      cases above_unique tree here here' to to'
      rw [ih above']

theorem Reach.inside {m : request.Message} (tree : Tree m) {n x} (h : Reach m n x) :
    x.val < m.rows.val.length := by
  cases h with
  | root zero => rw [zero]; exact tree.root
  | step _ here to => exact tree.inside _ (refers_mem here to)

theorem Under.root (m : request.Message) : Under m ⟨0, by decide⟩ := ⟨0, .root rfl⟩

/-! ## A sound message -/

/-- What every accepted message satisfies, whichever decoder read it. -/
structure Sound (m : request.Message) : Prop where
  tree : Tree m
  few : (m.rows.val.map rowWeight).sum ≤ 268435456
  slim : ∀ r ∈ m.rows.val, ∀ f ∈ r.fields.val, ∀ b, .Bytes b ∈ f.values.val → b.val.length ≤ 16777216

theorem sum_mem {α : Type} (w : α → Nat) {l : List α} {a : α} (h : a ∈ l) : w a ≤ (l.map w).sum := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem h
  simp; omega
theorem sum_len {α : Type} (w : α → Nat) (l : List α) (one : ∀ a, 1 ≤ w a) : l.length ≤ (l.map w).sum := by
  induction l with
  | nil => simp
  | cons a l ih => have := one a; simp; omega

theorem Sound.rows {m} (h : Sound m) : m.rows.val.length ≤ 268435456 :=
  Nat.le_trans (sum_len rowWeight _ fun _ => by unfold rowWeight; omega) h.few
theorem Sound.fields {m} (h : Sound m) {r} (hr : r ∈ m.rows.val) : r.fields.val.length ≤ 268435456 := by
  have a := sum_mem rowWeight hr
  have b := sum_len fieldWeight r.fields.val fun _ => by unfold fieldWeight; omega
  have c := h.few
  have d : rowWeight r = 1 + (r.fields.val.map fieldWeight).sum := rfl
  omega

/-- What a field read from a row reached from the root holds. -/
structure Held (m : request.Message) (f : request.Field) : Prop where
  few : f.values.val.length ≤ 268435456
  slim : ∀ b, .Bytes b ∈ f.values.val → b.val.length ≤ 16777216
  under : ∀ c, .Message c ∈ f.values.val → Under m c

theorem Sound.held {m} (h : Sound m) {x : Std.Usize} (ux : Under m x) {r} (here : m.rows.val[x.val]? = some r)
    {f} (hf : f ∈ r.fields.val) : Held m f where
  few := by
    have a := sum_mem rowWeight (List.mem_of_getElem? here)
    have b := sum_mem fieldWeight hf
    have c := h.few
    have d : rowWeight r = 1 + (r.fields.val.map fieldWeight).sum := rfl
    have e : fieldWeight f = 1 + f.values.val.length + f.occurrences.val := rfl
    omega
  slim := h.slim r (List.mem_of_getElem? here) f hf
  under c hc := by
    obtain ⟨n, hn⟩ := ux
    exact ⟨n + 1, .step hn here (List.mem_flatMap.mpr ⟨f, hf, List.mem_filterMap.mpr ⟨_, hc, rfl⟩⟩)⟩

theorem named_mem {r : request.Row} {n f} (h : named r n = some f) : f ∈ r.fields.val :=
  List.mem_of_find?_eq_some h

theorem Sound.get {m} (h : Sound m) {x : Std.Usize} {r n f} (here : m.rows.val[x.val]? = some r)
    (hf : named r n = some f) (ux : Under m x) : Held m f := h.held ux here (named_mem hf)
theorem Sound.get_root {m} (h : Sound m) {r n f} (here : m.rows.val[0]? = some r)
    (hf : named r n = some f) : Held m f := h.held (x := ⟨0, by decide⟩) (.root m) here (named_mem hf)
theorem Under.inside {m x} (h : Under m x) (s : Sound m) : x.val < m.rows.val.length :=
  have ⟨_, r⟩ := h; r.inside s.tree
theorem Sound.slim_at {m} (h : Sound m) {x : Nat} {r} (here : m.rows.val[x]? = some r) :
    ∀ f ∈ r.fields.val, ∀ b, .Bytes b ∈ f.values.val → b.val.length ≤ 16777216 :=
  h.slim r (List.mem_of_getElem? here)

grind_pattern Sound.get => Sound m, m.rows.val[x.val]?, named r n, some f
grind_pattern Sound.get_root => Sound m, m.rows.val[0]?, named r n, some f
grind_pattern Under.inside => Under m x, Sound m
attribute [grind →] Sound.tree Sound.rows Held.few Tree.root
attribute [grind .] Under.root

@[grind →] theorem Rows.bound {m xs} (h : Rows m xs) : ∀ x ∈ xs, x.val < m.rows.val.length := h.inside

theorem vec_len_eq {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.len v).val = v.val.length := Slice.len_val v
grind_pattern vec_len_eq => alloc.vec.Vec.len v
theorem no_bytes (a b) : (Str.ofBytes [] a b).bytes.val = [] := rfl
attribute [grind =] no_bytes

@[grind ←] theorem under_zero (m : request.Message) (h) : Under m ⟨0, h⟩ := ⟨0, .root rfl⟩

@[spec] theorem equal_spec (a b : Slice Std.U8) {Q : PostCond _ Triple.Shape} :
    ⦃Q.1 (decide (a = b))⦄ name.equal a b ⦃Q⦄ := text_eq_spec a b

theorem big : UScalarTy.Usize.size = 18446744073709551616 := rfl

/-! ## One value -/

@[spec] theorem parse_opt_spec (b : Slice Std.U8) :
    ⦃⌜True⌝⦄ request.parse_text_opt b ⦃⇓ r => ⌜∀ t, r = some t → t.val = b.val⌝⦄ := by
  unfold request.parse_text_opt
  mvcgen <;> grind

@[spec] theorem first_message_spec (f : request.Field) :
    ⦃⌜True⌝⦄ request.first_message_row f ⦃⇓ r => ⌜∀ c, r = some c → .Message c ∈ f.values.val⌝⦄ := by
  have some_value : ¬f.values.val.isEmpty = true → 0 < f.values.val.length := by cases f.values.val <;> simp
  unfold request.first_message_row
  mvcgen <;> grind [→ List.mem_of_getElem?]

@[spec] theorem field_text_spec (f : request.Field) :
    ⦃⌜True⌝⦄ request.field_text f ⦃⇓ r => ⌜∀ t, r = some t → ∃ b, .Bytes b ∈ f.values.val ∧ t.val = b.val⌝⦄ := by
  unfold request.field_text
  mvcgen <;> grind [→ List.mem_of_getElem?]

@[spec] theorem string_spec (r : request.Row) (n : name.Text) :
    ⦃⌜True⌝⦄ request.Row.string r n
    ⦃⇓ o => ⌜∀ t, o = .Ok t → t.val = [] ∨ ∃ f ∈ r.fields.val, ∃ b, .Bytes b ∈ f.values.val ∧ t.val = b.val⌝⦄ := by
  have from_row := fun k f => @named_mem r k f
  unfold request.Row.string
  mvcgen <;> grind [→ List.mem_of_getElem?]

/-! ## Paths -/

@[spec] theorem row_string_spec (m : request.Message) (start : Std.Usize) (path : name.Text) :
    ⦃⌜Sound m ∧ Under m start ∧ path.val.length ≤ 67108864⌝⦄ request.row_string m start path
    ⦃⇓ o => ⌜∀ t, o = .Ok t → t.val.length ≤ 16777216⌝⦄ := by
  refine total_iff.mpr fun ⟨sound, under, short⟩ => total (P := True) ?_ trivial
  have size := big
  have slim := fun x r => @Sound.slim_at m sound x r
  have some_part : ∀ l : List request.Segment, ¬l.isEmpty = true → 0 < l.length := by intro l; cases l <;> simp
  unfold request.row_string
  mvcgen <;> grind [→ List.mem_of_getElem?]

@[spec] theorem row_string_or_empty_spec (m : request.Message) (start : Std.Usize) (path : name.Text) :
    ⦃⌜Sound m ∧ Under m start ∧ path.val.length ≤ 67108864⌝⦄ request.row_string_or_empty m start path
    ⦃⇓ t => ⌜t.val.length ≤ 16777216⌝⦄ := by
  unfold request.row_string_or_empty
  mvcgen <;> grind

@[spec] theorem container_field_spec (m : request.Message) (c : name.Text) :
    ⦃⌜Sound m ∧ c.val.length ≤ 67108864⌝⦄ request.container_field m c
    ⦃⇓ r => ⌜∀ f, r = some f → Held m f⌝⦄ := by
  refine total_iff.mpr fun ⟨sound, short⟩ => total (P := True) ?_ trivial
  have size := big
  have walk (parts : alloc.vec.Vec name.Text) (few : parts.val.length ≤ 67108865) := loop_total
    (body := fun (s : Std.Usize × Std.Usize) => request.container_field_loop.body m parts s.1 s.2)
    (fun s => Under m s.1 ∧ s.2.val ≤ parts.val.length) (fun s => parts.val.length - s.2.val)
    (fun r => ∀ f, r = some f → Held m f)
    (by
      rintro ⟨row, i⟩ ⟨under, hi⟩
      dsimp only at under hi ⊢
      unfold request.container_field_loop.body
      mvcgen <;> grind [Held])
    (⟨0, by decide⟩, ⟨0, by decide⟩) ⟨.root m, by simp⟩ (by simp only [LoopBound.steps]; grind)
  unfold request.container_field request.container_field_loop
  mvcgen [walk] <;> grind

@[spec] theorem item_row_spec (m : request.Message) (c : name.Text) (i : Std.Usize) :
    ⦃⌜Sound m ∧ c.val.length ≤ 67108864⌝⦄ request.item_row m c i
    ⦃⇓ r => ⌜∀ x, r = some x → Under m x⌝⦄ := by
  unfold request.item_row
  mvcgen <;> grind [Held, → List.mem_of_getElem?]

@[spec] theorem scalar_item_spec (m : request.Message) (c : name.Text) (i : Std.Usize) :
    ⦃⌜Sound m ∧ c.val.length ≤ 67108864⌝⦄ request.scalar_item m c i
    ⦃⇓ r => ⌜∀ t, r = some t → t.val.length ≤ 16777216⌝⦄ := by
  unfold request.scalar_item
  mvcgen <;> grind [Held, → List.mem_of_getElem?]

@[spec] theorem count_items_spec (m : request.Message) (c : name.Text) :
    ⦃⌜Sound m ∧ c.val.length ≤ 67108864⌝⦄ request.count_items m c ⦃⇓ n => ⌜n.val ≤ 268435456⌝⦄ := by
  unfold request.count_items
  mvcgen <;> grind

@[spec] theorem flag_spec (m : request.Message) (n : Slice Std.U8) :
    ⦃⌜Sound m⌝⦄ request.flag m n ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold request.flag
  mvcgen <;> grind

@[spec] theorem header_bool_spec (m : request.Message) (n : Slice Std.U8) :
    ⦃⌜Sound m⌝⦄ request.header_bool m n ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold request.header_bool
  mvcgen <;> grind

@[spec] theorem top_parent_spec (m : request.Message) :
    ⦃⌜Sound m⌝⦄ request.top_parent_text m ⦃⇓ r => ⌜∀ t, r = some t → t.val.length ≤ 16777216⌝⦄ := by
  unfold request.top_parent_text
  mvcgen <;> grind [Held]

/-! ## Masks -/

@[spec] theorem push_mask_value_spec (v : request.Value) (paths : alloc.vec.Vec name.Text) :
    ⦃⌜paths.val.length + 1 < UScalarTy.Usize.size⌝⦄ request.maybe_push_mask_value v paths
    ⦃⇓ r => ⌜r.val.length ≤ paths.val.length + 1 ∧
      ∀ t ∈ r.val, t ∈ paths.val ∨ ∃ b, v = .Bytes b ∧ t.val = b.val⌝⦄ := by
  unfold request.maybe_push_mask_value
  mvcgen <;> grind

/-- Every path in a mask is one value of the message. -/
def Paths (l : List name.Text) : Prop := ∀ t ∈ l, t.val.length ≤ 16777216

@[spec] theorem append_paths_spec (r : request.Row) (paths : alloc.vec.Vec name.Text) :
    ⦃⌜(∀ f ∈ r.fields.val, f.values.val.length ≤ 268435456 ∧
        ∀ b, .Bytes b ∈ f.values.val → b.val.length ≤ 16777216) ∧
      Paths paths.val ∧ paths.val.length + 268435456 < UScalarTy.Usize.size⌝⦄
    request.append_mask_paths r paths
    ⦃⇓ o => ⌜Paths o.val ∧ o.val.length ≤ paths.val.length + 268435456⌝⦄ := by
  refine total_iff.mpr fun ⟨light, start, room⟩ => total (P := True) ?_ trivial
  have size := big
  unfold Paths at *
  have from_row := fun k f => @named_mem r k f
  have walk (f : request.Field) (hf : f ∈ r.fields.val) := loop_total
    (body := fun (s : alloc.vec.Vec name.Text × Std.Usize) => request.append_mask_paths_loop.body f s.1 s.2)
    (fun s => s.2.val ≤ f.values.val.length ∧ s.1.val.length ≤ paths.val.length + s.2.val ∧
      ∀ t ∈ s.1.val, t.val.length ≤ 16777216)
    (fun s => f.values.val.length - s.2.val)
    (fun o => (∀ t ∈ o.val, t.val.length ≤ 16777216) ∧ o.val.length ≤ paths.val.length + 268435456)
    (by
      rintro ⟨ps, j⟩ ⟨hj, few, short⟩
      have ⟨a, b⟩ := light f hf
      dsimp only at hj few short ⊢
      unfold request.append_mask_paths_loop.body
      mvcgen <;> grind [→ List.mem_of_getElem?])
    (paths, ⟨0, by decide⟩) ⟨by simp, by simp, start⟩
    (by have := light f hf; simp only [LoopBound.steps]; grind)
  unfold request.append_mask_paths request.append_mask_paths_loop
  mvcgen [walk] <;> grind

theorem Sound.light {m} (h : Sound m) {x : Std.Usize} {r} (here : m.rows.val[x.val]? = some r)
    (ux : Under m x) : ∀ f ∈ r.fields.val, f.values.val.length ≤ 268435456 ∧
      ∀ b, .Bytes b ∈ f.values.val → b.val.length ≤ 16777216 :=
  fun _ hf => have a := h.held ux here hf; ⟨a.few, a.slim⟩

@[spec] theorem mask_from_field_spec (m : request.Message) (f : request.Field) :
    ⦃⌜Sound m ∧ Held m f⌝⦄ request.mask_from_field m f
    ⦃⇓ r => ⌜∀ p, r = some p → Paths p.val⌝⦄ := by
  refine total_iff.mpr fun ⟨sound, held⟩ => total (P := True) ?_ trivial
  have size := big
  have few := held.few
  have walk := loop_total
    (body := fun (s : request.Message × alloc.vec.Vec name.Text × Bool × Std.Usize) =>
      request.mask_from_field_loop.body f s.1 s.2.1 s.2.2.1 s.2.2.2)
    (fun s => s.1 = m ∧ s.2.2.2.val ≤ f.values.val.length ∧
      s.2.1.val.length ≤ s.2.2.2.val * 268435456 ∧ Paths s.2.1.val)
    (fun s => f.values.val.length - s.2.2.2.val) (fun r => Paths r.1.val)
    (by
      rintro ⟨m', ps, b, i⟩ ⟨rfl, hi, count, short⟩
      have light := fun x r => @Sound.light m' sound x r
      have under := held.under
      dsimp only at hi count short ⊢
      unfold request.mask_from_field_loop.body
      mvcgen <;> grind [→ List.mem_of_getElem?])
    (m, alloc.vec.Vec.new _, false, ⟨0, by decide⟩) ⟨rfl, by simp, by simp, by simp [Paths]⟩
    (by simp only [LoopBound.steps]; grind)
  unfold request.mask_from_field request.mask_from_field_loop
  mvcgen [walk] <;> grind

/-! ## Text taken from a declared path -/

@[spec] theorem per_item_container_spec (p : name.Text) :
    ⦃⌜p.val.length ≤ 67108864⌝⦄ request.per_item_container p
    ⦃⇓ r => ⌜∀ t, r = some t → t.val.length ≤ p.val.length⌝⦄ := by
  refine total_iff.mpr fun short => total (P := True) ?_ trivial
  have size := big
  have walk := loop_total (body := fun i => request.per_item_container_loop.body p i)
    (fun i => i.val ≤ p.val.length) (fun i => p.val.length - i.val)
    (fun r => ∀ t, r = some t → t.val.length ≤ p.val.length)
    (by
      intro i hi
      unfold request.per_item_container_loop.body
      mvcgen <;> grind)
    ⟨0, by decide⟩ (by simp) (by simp only [LoopBound.steps]; grind)
  unfold request.per_item_container request.per_item_container_loop
  mvcgen [walk]

theorem requests_len (a b) : (Str.ofBytes [114, 101, 113, 117, 101, 115, 116, 115] a b).bytes.val.length = 8 := rfl
attribute [grind =] requests_len

@[spec] theorem writer_container_spec (p : name.Text) :
    ⦃⌜p.val.length ≤ 67108864⌝⦄ request.writer_container p
    ⦃⇓ t => ⌜t.val.length ≤ 67108864⌝⦄ := by
  unfold request.writer_container
  mvcgen <;> grind

@[spec] theorem match_at_spec (h : Slice Std.U8) (i : Std.Usize) (n : Slice Std.U8) :
    ⦃⌜i.val + n.val.length < UScalarTy.Usize.size⌝⦄ request.bytes_match_at h i n ⦃⇓ _ => ⌜True⌝⦄ := by
  refine total_iff.mpr fun room => total (P := True) ?_ trivial
  have len := n.bound
  have walk (fits : i.val + n.val.length ≤ h.val.length) := loop_total
    (body := fun k => request.bytes_match_at_loop.body h i n k)
    (fun k => k.val ≤ n.val.length) (fun k => n.val.length - k.val) (fun _ => True)
    (by
      intro k hk
      unfold request.bytes_match_at_loop.body
      mvcgen <;> grind)
    ⟨0, by decide⟩ (by simp) (by simp only [LoopBound.steps]; grind)
  unfold request.bytes_match_at request.bytes_match_at_loop
  mvcgen [walk] <;> grind

@[spec] theorem item_field_spec (p c : name.Text) :
    ⦃⌜p.val.length ≤ 67108864 ∧ c.val.length ≤ 67108864⌝⦄ request.item_field p c
    ⦃⇓ t => ⌜t.val.length ≤ p.val.length⌝⦄ := by
  refine total_iff.mpr fun ⟨short, small⟩ => total (P := True) ?_ trivial
  have size := big
  have walk := loop_total (body := fun i => request.item_field_loop.body p p c i)
    (fun i => i.val ≤ p.val.length) (fun i => p.val.length - i.val)
    (fun t => t.val.length ≤ p.val.length)
    (by
      intro i hi
      unfold request.item_field_loop.body
      mvcgen <;> grind)
    ⟨0, by decide⟩ (by simp) (by simp only [LoopBound.steps]; grind)
  unfold request.item_field request.item_field_loop
  mvcgen [walk]

@[spec] theorem first_segment_spec (b : Slice Std.U8) :
    ⦃⌜True⌝⦄ request.first_segment_bytes b ⦃⇓ _ => ⌜True⌝⦄ := by
  have len := b.bound
  have walk := loop_total
    (body := fun (s : core.slice.iter.Iter Std.U8 × alloc.vec.Vec Std.U8) =>
      request.first_segment_bytes_loop.body s.1 s.2)
    (fun s => s.2.val.length + s.1.remaining.length = b.val.length)
    (fun s => s.1.remaining.length) (fun _ => True)
    (by
      rintro ⟨it, t⟩ inv
      dsimp only at inv ⊢
      unfold request.first_segment_bytes_loop.body
      mvcgen <;> grind)
    (⟨b.val⟩, alloc.vec.Vec.new _) (by simp) (Nat.lt_succ_self _)
  exact walk

@[spec] theorem contains_text_spec (l : Slice name.Text) (t : name.Text) :
    ⦃⌜True⌝⦄ request.contains_text l t ⦃⇓ _ => ⌜True⌝⦄ := by
  have walk := loop_total (body := fun it => request.contains_text_loop.body t it)
    (fun _ => True) (fun it => it.remaining.length) (fun _ => True)
    (by intro it _; unfold request.contains_text_loop.body; mvcgen <;> grind)
    ⟨l.val⟩ trivial (Nat.lt_succ_self _)
  exact walk

@[spec] theorem join_path_spec (a b : name.Text) :
    ⦃⌜a.val.length + b.val.length + 1 < UScalarTy.Usize.size⌝⦄ request.join_path_text a b
    ⦃⇓ t => ⌜t.val.length ≤ a.val.length + b.val.length + 1⌝⦄ := by
  unfold request.join_path_text
  mvcgen <;> grind

/-! ## The fields a write populates -/

@[spec] theorem populated_spec (m : request.Message) (x : Std.Usize) :
    ⦃⌜x.val < m.rows.val.length⌝⦄ request.row_has_populated m x ⦃⇓ _ => ⌜True⌝⦄ := by
  refine total_iff.mpr fun inside => total (P := True) ?_ trivial
  obtain ⟨r, here⟩ : ∃ r, m.rows.val[x.val]? = some r := ⟨_, List.getElem?_eq_getElem inside⟩
  have len := r.fields.bound
  have walk := loop_total (body := fun i => request.row_has_populated_loop.body m x i)
    (fun i => i.val ≤ r.fields.val.length) (fun i => r.fields.val.length - i.val) (fun _ => True)
    (by
      intro i hi
      unfold request.row_has_populated_loop.body
      mvcgen <;> grind)
    ⟨0, by decide⟩ (by simp) (by simp only [LoopBound.steps]; grind)
  exact walk

@[spec] theorem member_spec (sh : guards.Shape) (i : Std.Usize) (n : name.Text) :
    ⦃⌜True⌝⦄ guards.Shape.member sh i n
    ⦃⇓ r => ⌜∀ x, r = some x → ∃ ms ∈ sh.messages.val, x ∈ ms.val ∧ x.name = n⌝⦄ := by
  have walk (ms : Members) := loop_total (body := fun it => guards.Shape.member_loop.body n it)
    (fun it => ∀ x ∈ it.remaining, x ∈ ms.val) (fun it => it.remaining.length)
    (fun r => ∀ x, r = some x → x ∈ ms.val ∧ x.name = n)
    (by intro it inv; unfold guards.Shape.member_loop.body; mvcgen <;> grind)
    ⟨ms.deref.val⟩ (fun _ h => h) (Nat.lt_succ_self _)
  unfold guards.Shape.member guards.Shape.member_loop
  mvcgen [walk] <;> grind [→ List.mem_of_getElem?]

/-- Every name a writer's shape declares is short. -/
def Named (w : guards.Writer) : Prop :=
  ∀ ms ∈ w.shape.messages.val, ∀ x ∈ ms.val, x.name.val.length ≤ 67108864

/-- What one field adds: at most one row to read, which it refers to, or one path. -/
structure Grown (f : request.Field) (most : Nat) (queue : List request.Populated) (out : List name.Text)
    (r : alloc.vec.Vec request.Populated × alloc.vec.Vec name.Text) : Prop where
  queue : r.1.val = queue ∨ ∃ p, r.1.val = queue ++ [p] ∧ .Message p.row ∈ f.values.val ∧
    p.path.val.length ≤ most
  out : r.2.val = out ∨ ∃ t, r.2.val = out ++ [t] ∧ t.val.length ≤ most

@[spec] theorem collect_field_spec (m : request.Message) (f : request.Field) (cur : request.Populated)
    (w : guards.Writer) (queue : alloc.vec.Vec request.Populated) (out : alloc.vec.Vec name.Text) :
    ⦃⌜Sound m ∧ Held m f ∧ Named w ∧ cur.path.val.length + 67108865 < UScalarTy.Usize.size ∧
      queue.val.length + 1 < UScalarTy.Usize.size ∧ out.val.length + 1 < UScalarTy.Usize.size⌝⦄
    request.collect_populated_field m f cur w queue out
    ⦃⇓ r => ⌜Grown f (cur.path.val.length + 67108865) queue.val out.val r⌝⦄ := by
  refine total_iff.mpr fun ⟨sound, held, named, path, more, room⟩ => total (P := True) ?_ trivial
  unfold Named at named
  have under := held.under
  unfold request.collect_populated_field
  mvcgen <;> grind [Grown]

/-- The rows still to read, or already read, when `done` of them have been read
    and `part` of the fields of the next. -/
structure Queue (m : request.Message) (n done : Nat) (part : List request.Field) (xs : List Std.Usize) : Prop where
  once : xs.Nodup
  first : ∃ r rest, xs = r :: rest ∧ Reach m n r ∧ ∀ x ∈ rest, (∃ k, n < k ∧ Reach m k x) ∧
    ((∃ p ∈ xs.take done, ∃ row, m.rows.val[p.val]? = some row ∧ x ∈ row.fields.val.flatMap children) ∨
      x ∈ part.flatMap children)

theorem Queue.under {m n done part xs} (h : Queue m n done part xs) : ∀ x ∈ xs, ∃ k, n ≤ k ∧ Reach m k x := by
  obtain ⟨r, rest, rfl, top, below⟩ := h.first
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ⟨n, Nat.le_refl _, top⟩
  · obtain ⟨⟨k, lt, hk⟩, _⟩ := below x hx
    exact ⟨k, Nat.le_of_lt lt, hk⟩

theorem Queue.length_le {m n done part xs} (tree : Tree m) (h : Queue m n done part xs) :
    xs.length ≤ m.rows.val.length :=
  Rows.length_le ⟨fun x hx => have ⟨_, _, r⟩ := h.under x hx; r.inside tree, h.once⟩

theorem Queue.same {m n done part xs} (h : Queue m n done part xs) (f : request.Field) :
    Queue m n done (part ++ [f]) xs := by
  obtain ⟨once, r, rest, e, top, below⟩ := h
  refine ⟨once, r, rest, e, top, fun x hx => ⟨(below x hx).1, (below x hx).2.imp id fun h => ?_⟩⟩
  rw [List.flatMap_append]; exact List.mem_append_left _ h

theorem Queue.push {m n done part xs} (tree : Tree m) (h : Queue m n done part xs) {cur : Std.Usize}
    (at_cur : xs[done]? = some cur) {row : request.Row} (here : m.rows.val[cur.val]? = some row)
    {f rest} (split : row.fields.val = part ++ f :: rest) {c} (hc : .Message c ∈ f.values.val) :
    Queue m n done (part ++ [f]) (xs ++ [c]) := by
  have kid : c ∈ children f := List.mem_filterMap.mpr ⟨_, hc, rfl⟩
  have to : c ∈ row.fields.val.flatMap children := by
    rw [split]; simp only [List.flatMap_append, List.flatMap_cons, List.mem_append]; exact .inr (.inl kid)
  obtain ⟨k, le, above⟩ := h.under cur (List.mem_of_getElem? at_cur)
  have reach : Reach m (k + 1) c := .step above here to
  have wider := h.same f
  obtain ⟨once, r, tail, rfl, top, below⟩ := h
  obtain ⟨_, r', tail', e, _, below'⟩ := wider
  obtain ⟨rfl, rfl⟩ := List.cons.inj e
  have lt : done < (r :: tail).length := (List.getElem?_eq_some_iff.mp at_cur).1
  have new : c ∉ r :: tail := by
    intro hx
    rcases List.mem_cons.mp hx with rfl | hx
    · have := reach.depth tree top; omega
    · rcases (below c hx).2 with ⟨p, hp, row', hr, to'⟩ | seen
      · cases above_unique tree here hr to to'
        obtain ⟨i, hi, e⟩ := List.mem_take_iff_getElem.mp hp
        have hi' : i < (r :: tail).length := by omega
        have same : (r :: tail)[i]? = (r :: tail)[done]? := by
          rw [at_cur, List.getElem?_eq_getElem hi', e]
        have := (List.Nodup.getElem?_inj hi' once).mp same
        omega
      · have single : (row.fields.val.flatMap children).Nodup :=
          (List.pairwise_flatMap.mp tree.single).1 row (List.mem_of_getElem? here)
        rw [split, List.flatMap_append, List.nodup_append] at single
        exact single.2.2 c seen c (by simp [kid]) rfl
  refine ⟨?_, r, tail ++ [c], by simp, top, fun x hx => ?_⟩
  · rw [List.nodup_append]; exact ⟨once, by simp, by rintro a ha b hb rfl; simp at hb; subst hb; exact new ha⟩
  · rcases List.mem_append.mp hx with hx | hx
    · refine ⟨(below' x hx).1, (below' x hx).2.imp ?_ id⟩
      rintro ⟨p, hp, q⟩
      exact ⟨p, by rw [List.take_append_of_le_length (by omega)]; exact hp, q⟩
    · simp at hx; subst hx
      exact ⟨⟨k + 1, by omega, reach⟩, .inr (by simp [kid])⟩

theorem Queue.next {m n done xs} {cur : Std.Usize} {row : request.Row} {part}
    (h : Queue m n done part xs) (at_cur : xs[done]? = some cur) (here : m.rows.val[cur.val]? = some row)
    (all : row.fields.val = part) : Queue m n (done + 1) [] xs := by
  obtain ⟨once, r, rest, e, top, below⟩ := h
  refine ⟨once, r, rest, e, top, fun x hx => ⟨(below x hx).1, .inl ?_⟩⟩
  rcases (below x hx).2 with ⟨p, hp, q⟩ | seen
  · exact ⟨p, List.take_subset_take_left _ (Nat.le_succ _) hp, q⟩
  · refine ⟨cur, ?_, row, here, all ▸ seen⟩
    rw [List.take_add_one, at_cur]; simp

/-- Every path is short when `k` rows have been read. -/
def Near (k : Nat) (paths : List name.Text) : Prop := ∀ t ∈ paths, t.val.length ≤ k * 67108865

abbrev rowsOf (q : alloc.vec.Vec request.Populated) : List Std.Usize := q.val.map (·.row)
abbrev pathsOf (q : alloc.vec.Vec request.Populated) : List name.Text := q.val.map (·.path)

/-- The state while one row's fields are read. -/
structure Reading (m : request.Message) (n at_ : Nat) (row : request.Row)
    (it : List request.Field) (out : alloc.vec.Vec name.Text) (q : alloc.vec.Vec request.Populated) : Prop where
  part : ∃ part, row.fields.val = part ++ it ∧ Queue m n at_ part (rowsOf q) ∧
    out.val.length ≤ at_ * 268435456 + part.length
  near : Near (at_ + 2) (pathsOf q) ∧ Near (at_ + 2) out.val

theorem Reading.more {m n at_ row f rest out q} (tree : Tree m) (h : Reading m n at_ row (f :: rest) out q)
    {cur : Std.Usize} (at_cur : (rowsOf q)[at_]? = some cur) (here : m.rows.val[cur.val]? = some row) {most}
    (le : most ≤ (at_ + 2) * 67108865) {r} (g : Grown f most q.val out.val r) :
    Reading m n at_ row rest r.2 r.1 := by
  obtain ⟨⟨part, split, queue, count⟩, near, nears⟩ := h
  refine ⟨⟨part ++ [f], by simp [split], ?_, ?_⟩, ?_, ?_⟩
  · rcases g.queue with e | ⟨p, e, hc, _⟩
    · simp only [rowsOf, e]; exact queue.same f
    · simp only [rowsOf, e, List.map_append, List.map_cons, List.map_nil]
      exact queue.push tree at_cur here split hc
  · rcases g.out with e | ⟨t, e, _⟩ <;> rw [e] <;> simp <;> omega
  · rcases g.queue with e | ⟨p, e, _, short⟩
    · simpa only [pathsOf, e] using near
    · simp only [pathsOf, e, List.map_append, List.map_cons, List.map_nil]
      intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · exact near t ht
      · simp at ht; subst ht; omega
  · rcases g.out with e | ⟨t, e, short⟩
    · rwa [e]
    · rw [e]; intro t' ht
      rcases List.mem_append.mp ht with ht | ht
      · exact nears t' ht
      · simp at ht; subst ht; omega

theorem rowsOf_at {q : alloc.vec.Vec request.Populated} {i : Nat} {p} (h : q.val[i]? = some p) :
    (rowsOf q)[i]? = some p.row := by simp [rowsOf, h]
theorem Near.mono {a b l} (h : Near a l) (le : a ≤ b) : Near b l := fun t ht =>
  Nat.le_trans (h t ht) (Nat.mul_le_mul_right _ le)

theorem one_row (m : request.Message) (w : guards.Writer) (sound : Sound m) (named : Named w) {n : Nat}
    (k : Nat) (hk : k < 268435456) (p : request.Populated) (row : request.Row)
    (here : m.rows.val[p.row.val]? = some row) (short : p.path.val.length ≤ (k + 1) * 67108865)
    (out : alloc.vec.Vec name.Text) (q : alloc.vec.Vec request.Populated)
    (at_cur : (rowsOf q)[k]? = some p.row) (start : Reading m n k row row.fields.val out q) :
    ⦃⌜True⌝⦄ loop (fun (s : core.slice.iter.Iter request.Field × alloc.vec.Vec name.Text × alloc.vec.Vec request.Populated) =>
        request.collect_populated_loop0_loop0.body m.rows w p.row p.message p.path s.1 s.2.1 s.2.2)
      (⟨row.fields.deref.val⟩, out, q)
    ⦃⇓ r => ⌜Reading m n k row [] r.1 r.2 ∧ (rowsOf r.2)[k]? = some p.row⌝⦄ := by
  have size := big
  have rows := sound.rows
  obtain ⟨all⟩ := m
  dsimp only at *
  exact loop_total
    (body := fun (s : core.slice.iter.Iter request.Field × alloc.vec.Vec name.Text × alloc.vec.Vec request.Populated) =>
      request.collect_populated_loop0_loop0.body all w p.row p.message p.path s.1 s.2.1 s.2.2)
    (fun s => Reading ⟨all⟩ n k row s.1.remaining s.2.1 s.2.2 ∧ (rowsOf s.2.2)[k]? = some p.row)
    (fun s => s.1.remaining.length) (fun r => Reading ⟨all⟩ n k row [] r.1 r.2 ∧ (rowsOf r.2)[k]? = some p.row)
    (by
      rintro ⟨it, out, q⟩ ⟨reading, at_cur⟩
      dsimp only at reading at_cur ⊢
      have under : Under ⟨all⟩ p.row := by
        obtain ⟨part, _, queue, _⟩ := reading.part
        have ⟨k, _, r⟩ := queue.under _ (List.mem_of_getElem? at_cur); exact ⟨k, r⟩
      have fields := sound.fields (List.mem_of_getElem? here)
      have bounds : q.val.length ≤ 268435456 ∧ out.val.length ≤ k * 268435456 + 268435456 := by
        obtain ⟨part, split, queue, count⟩ := reading.part
        have a := queue.length_le sound.tree
        have b := congrArg List.length split
        simp at a b; omega
      have held : ∀ f ∈ it.remaining, Held ⟨all⟩ f := by
        obtain ⟨part, split, _, _⟩ := reading.part
        exact fun f hf => sound.held under here (by rw [split]; exact List.mem_append_right _ hf)
      have more := fun f rest (e : it.remaining = f :: rest) r =>
        Reading.more (r := r) (most := p.path.val.length + 67108865) sound.tree (e ▸ reading) at_cur here (by omega)
      have keep : ∀ f r most, Grown f most q.val out.val r → (rowsOf r.1)[k]? = some p.row := by
        intro f r most g
        rcases g.queue with e | ⟨x, e, _⟩
        · simpa only [rowsOf, e] using at_cur
        · have lt := (List.getElem?_eq_some_iff.mp at_cur).1
          simp only [rowsOf, e, List.map_append] at *
          rw [List.getElem?_append_left lt]; exact at_cur
      unfold request.collect_populated_loop0_loop0.body
      mvcgen <;> grind)
    (⟨row.fields.deref.val⟩, out, q) ⟨start, at_cur⟩ (Nat.lt_succ_self _)

theorem row_read {m : request.Message} (sound : Sound m) {n : Nat} {i : Std.Usize}
    {k : Nat} (e : k = i.val) : ∀ (p : request.Populated) row, m.rows.val[p.row.val]? = some row →
    ∀ r : alloc.vec.Vec name.Text × alloc.vec.Vec request.Populated, Reading m n k row [] r.1 r.2 →
      (rowsOf r.2)[k]? = some p.row →
      Queue m n (k + 1) [] (rowsOf r.2) ∧ k + 1 ≤ r.2.val.length ∧
        r.1.val.length ≤ (k + 1) * 268435456 ∧ Near (k + 1 + 1) (pathsOf r.2) ∧ Near (k + 1 + 1) r.1.val := by
  rintro p row here r ⟨⟨part, split, queue, count⟩, a, b⟩ at_cur
  have fields := sound.fields (List.mem_of_getElem? here)
  rw [List.append_nil] at split
  have lt := (List.getElem?_eq_some_iff.mp at_cur).1
  simp at lt
  exact ⟨queue.next at_cur here split, by omega, by rw [split] at fields; omega, a, b⟩

/-- **Termination and bounds.** Collecting what a request populates visits each
    row under the resource once. -/
@[spec] theorem collect_populated_spec (m : request.Message) (start : Std.Usize) (w : guards.Writer) :
    ⦃⌜Sound m ∧ Under m start ∧ Named w⌝⦄ request.collect_populated m start w
    ⦃⇓ out => ⌜Short out.val⌝⦄ := by
  refine total_iff.mpr fun ⟨sound, ⟨n, top⟩, named⟩ => total (P := True) ?_ trivial
  have size := big
  have rows := sound.rows
  have inner := @one_row m w sound named n
  have walk (q : alloc.vec.Vec request.Populated) (first : Queue m n 0 [] (rowsOf q)) (near : Near 1 (pathsOf q)) :=
    loop_total
    (body := fun (s : alloc.vec.Vec name.Text × alloc.vec.Vec request.Populated × Std.Usize) =>
      request.collect_populated_loop0.body m w s.1 s.2.1 s.2.2)
    (fun s => Queue m n s.2.2.val [] (rowsOf s.2.1) ∧ s.2.2.val ≤ s.2.1.val.length ∧
      s.1.val.length ≤ s.2.2.val * 268435456 ∧ Near (s.2.2.val + 1) (pathsOf s.2.1) ∧ Near (s.2.2.val + 1) s.1.val)
    (fun s => m.rows.val.length - s.2.2.val) (fun out => Near (m.rows.val.length + 1) out.val)
    (by
      rintro ⟨out, q, i⟩ ⟨queue, hi, count, near, nears⟩
      dsimp only at queue hi count near nears ⊢
      have few : q.val.length ≤ m.rows.val.length := by
        have := queue.length_le sound.tree; simpa using this
      have inner := fun (lt : i.val < q.val.length) p (hp : q.val[i.val]? = some p) row here =>
        inner i.val (by omega) p row here
          (near _ (List.mem_map.mpr ⟨p, List.mem_of_getElem? hp, rfl⟩)) out q (rowsOf_at hp)
          ⟨⟨[], rfl, queue, Nat.le_trans count (Nat.le_add_right _ _)⟩, near.mono (by omega), nears.mono (by omega)⟩
      have inside : ∀ p, q.val[i.val]? = some p → p.row.val < m.rows.val.length := fun p hp =>
        have ⟨_, _, r⟩ := queue.under p.row (List.mem_of_getElem? (rowsOf_at hp)); r.inside sound.tree
      unfold request.collect_populated_loop0.body request.collect_populated_loop0_loop0
      by_cases lt : i.val < q.val.length
      · have inner := fun p row => total_iff.mpr fun (h : q.val[i.val]? = some p ∧ m.rows.val[p.row.val]? = some row) =>
          total_iff.mp (inner lt p h.1 row h.2) trivial
        have close := @row_read m sound n i i.val rfl
        mvcgen [inner] <;> grind
      · have done := nears.mono (b := m.rows.val.length + 1) (by omega)
        mvcgen <;> grind)
    (alloc.vec.Vec.new _, q, ⟨0, by decide⟩) ⟨first, by simp, by simp, near, by simp [Near]⟩
    (by simp only [LoopBound.steps]; grind)
  have start : ∀ q : alloc.vec.Vec request.Populated, ∀ t : name.Text, t.val = [] →
      q.val = (alloc.vec.Vec.new request.Populated).val ++ [⟨start, ⟨0, by decide⟩, t⟩] →
      Queue m n 0 [] (rowsOf q) ∧ Near 1 (pathsOf q) := by
    intro q t none e
    simp only [rowsOf, pathsOf, e]
    exact ⟨⟨by simp, start, [], by simp, top, by simp⟩, by simp [Near, none]⟩
  have finish : ∀ out : alloc.vec.Vec name.Text, Near (m.rows.val.length + 1) out.val → Short out.val := by
    intro out h t ht; have := h t ht; omega
  unfold request.collect_populated request.collect_populated_loop0
  mvcgen [walk] <;> grind

end AuthzProof.BindingReads
