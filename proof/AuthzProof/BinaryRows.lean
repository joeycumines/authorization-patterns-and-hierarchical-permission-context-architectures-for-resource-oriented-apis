module
public import AuthzProof.BinaryStep
public import AuthzProof.RequestTree
public import AuthzProof.Lookup

/-! What the binary decoder's operations on one row return is what the grammar says of them, and a refusal
    means the grammar has no reading. Each law speaks only of what is returned; that something is returned
    is proved elsewhere. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
open scoped Classical

set_option linter.deprecated.syntax false

namespace AuthzProof.BinaryRules
open Triple RequestTree

/-! ## Finding and filling a field -/

/-- The field's place, found or added, before anything is counted. -/
def Spot (c : descriptor.schema.Column) (r r' : request.Row) (i : Nat) : Prop :=
  (r.fields.val.findIdx? (fun f => decide (f.name = c.name)) = some i ∧ r' = r) ∨
  (r.fields.val.findIdx? (fun f => decide (f.name = c.name)) = none ∧ i = r.fields.val.length ∧
    r'.fields.val = r.fields.val ++ [blank c] ∧ r'.unknown = r.unknown)

theorem clone_option (o : Option name.Text) : core.option.Option.clone name.Text.Insts.CoreCloneClone o = .ok o := by
  cases o with
  | none => rfl
  | some t => simp only [core.option.Option.clone, textClone]; rfl

theorem slot_any (r : request.Row) (c : descriptor.schema.Column) :
    ⦃⌜True⌝⦄ request.binary.Row.slot r c ⦃⇓? o => ⌜Spot c r o.2 o.1.val⌝⦄ := by
  have walk := loop_partial (body := fun i => request.binary.Row.slot_loop.body r c i)
    (fun i => i.val ≤ r.fields.val.length ∧ ∀ j f, j < i.val → r.fields.val[j]? = some f → f.name ≠ c.name)
    (fun o : Std.Usize × alloc.vec.Vec request.Field × Bool => Spot c r ⟨o.2.1, o.2.2⟩ o.1.val)
    (by
      rintro i ⟨le, no⟩
      unfold request.binary.Row.slot_loop.body
      rw [clone_option]
      returned
      · rename_i lt f at' h
        refine .inl ⟨?_, rfl⟩
        rw [List.findIdx?_eq_some_iff_getElem]
        obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp at'
        refine ⟨lt, by simpa using h, fun j hj => ?_⟩
        simpa using no j _ hj (List.getElem?_eq_getElem (by omega))
      · rename_i lt f at' h j e
        have lt : i.val < r.fields.val.length := lt
        refine ⟨by omega, fun k g hk hg => ?_⟩
        by_cases same : k = i.val
        · subst same; cases at'.symm.trans hg; simpa using h
        · exact no k g (by omega) hg
      · rename_i lt v e
        have lt : ¬ i.val < r.fields.val.length := lt
        refine .inr ⟨?_, by omega, e, rfl⟩
        rw [List.findIdx?_eq_none_iff]
        intro f mem
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
        simpa using no j _ (by omega) (List.getElem?_eq_getElem hj))
    ⟨0, by decide⟩ ⟨Nat.zero_le _, fun j f h => absurd h (Nat.not_lt_zero j)⟩
  unfold request.binary.Row.slot request.binary.Row.slot_loop
  mvcgen [walk]

theorem count_any (r : request.Row) (i n : Std.Usize) :
    ⦃⌜True⌝⦄ request.binary.Row.count r i n ⦃⇓? o => ⌜∃ f, r.fields.val[i.val]? = some f ∧ match o.1 with
      | .Ok _ => f.occurrences.val ≠ n.val ∧ o.2.unknown = r.unknown ∧ ∃ k : Std.Usize, k.val = f.occurrences.val + 1 ∧
          o.2.fields.val = r.fields.val.set i.val { f with occurrences := k }
      | .Err _ => f.occurrences.val = n.val⌝⦄ := by
  unfold request.binary.Row.count
  returned
  · rename_i f h e; exact ⟨_, e.1, congrArg UScalar.val h⟩
  · rename_i f h e k hk
    exact ⟨_, e.1, fun h' => h (UScalar.val_inj h'), trivial, k, hk, e.2 _⟩

/-- The place of a field, whichever way it was found. -/
theorem Spot.parts {c r r' i} (h : Spot c r r' i) : ∃ f,
    ((r.fields.val.findIdx? (fun f => decide (f.name = c.name)) = some i ∧ r'.fields.val = r.fields.val) ∨
      (r.fields.val.findIdx? (fun f => decide (f.name = c.name)) = none ∧ i = r.fields.val.length ∧
        r'.fields.val = r.fields.val ++ [blank c])) ∧ r'.fields.val[i]? = some f ∧ r'.unknown = r.unknown := by
  rcases h with ⟨h, rfl⟩ | ⟨h, rfl, e, u⟩
  · obtain ⟨lt, _⟩ := List.findIdx?_eq_some_iff_getElem.mp h
    exact ⟨_, .inl ⟨h, rfl⟩, List.getElem?_eq_getElem lt, rfl⟩
  · exact ⟨blank c, .inr ⟨h, rfl, e⟩, by rw [e]; simp, u⟩

theorem set_same {α : Type} {l : List α} {i : Nat} {x : α} (h : l[i]? = some x) : l.set i x = l := by
  obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp h; exact List.set_getElem_self _

/-- A singular field is not counted. -/
theorem Spot.single {limit c r r' i} (h : Spot c r r' i) (one : c.repeated = false) :
    ∃ f, Slot limit c r r' i f ∧ r'.fields.val[i]? = some f := by
  obtain ⟨f, place, at', u⟩ := h.parts
  refine ⟨f, ⟨r'.fields.val, f, ?_, at', by simp [one], rfl, rfl, rfl, rfl, (set_same at').symm, u⟩, at'⟩
  rcases place with ⟨a, b⟩ | ⟨a, b, e⟩
  · exact .inl ⟨a, b⟩
  · exact .inr ⟨a, b, e⟩

theorem Spot.counted {c r r₁ r' i} {n k : Std.Usize} (h : Spot c r r₁ i) (many : c.repeated = true) {f : request.Field}
    (at' : r₁.fields.val[i]? = some f) (room : f.occurrences.val ≠ n.val) (u : r'.unknown = r₁.unknown)
    (hk : k.val = f.occurrences.val + 1) (e : r'.fields.val = r₁.fields.val.set i { f with occurrences := k }) :
    Slot n.val c r r' i { f with occurrences := k } := by
  obtain ⟨g, place, at'', u'⟩ := h.parts
  refine ⟨r₁.fields.val, f, ?_, at', by rw [ite_eq_left many]; exact ⟨room, hk⟩, rfl, rfl, rfl, rfl, e, u.trans u'⟩
  rcases place with ⟨a, b⟩ | ⟨a, b, e⟩
  · exact .inl ⟨a, b⟩
  · exact .inr ⟨a, b, e⟩

theorem Spot.full {c r r₁ i} {n : Std.Usize} (h : Spot c r r₁ i) (many : c.repeated = true) {f : request.Field}
    (at' : r₁.fields.val[i]? = some f) (full : f.occurrences.val = n.val) {r' j g} : ¬ Slot n.val c r r' j g := by
  rintro ⟨fs, f₀, place', at₂, count, _⟩
  rw [ite_eq_left many] at count
  obtain ⟨_, place, _, _⟩ := h.parts
  have same : i = j ∧ r₁.fields.val = fs := by
    rcases place with ⟨h', e⟩ | ⟨h', rfl, e⟩ <;> rcases place' with ⟨k, rfl⟩ | ⟨k, rfl, rfl⟩ <;>
      rw [h'] at k <;> simp_all
  obtain ⟨rfl, rfl⟩ := same
  cases at'.symm.trans at₂
  exact count.1 full

/-! ## Storing a value -/

/-- A sibling of the chosen member loses its value. -/
def Cleared (sel : Nat) (g : name.Text) (upto : Nat) (r r' : request.Row) : Prop :=
  r'.unknown = r.unknown ∧ r'.fields.val.length = r.fields.val.length ∧
  ∀ j f, r.fields.val[j]? = some f → ∃ f', r'.fields.val[j]? = some f' ∧
    f'.name = f.name ∧ f'.oneof = f.oneof ∧ f'.occurrences = f.occurrences ∧
    if j < upto ∧ j ≠ sel ∧ f.oneof = some g then f'.values.val = [] ∧ f'.populated = false else f' = f

theorem Cleared.start (sel g r) : Cleared sel g 0 r r :=
  ⟨rfl, rfl, fun _ f h => ⟨f, h, rfl, rfl, rfl, by simp⟩⟩

theorem Cleared.pass {sel g n r r'} (h : Cleared sel g n r r') (skip : ∀ f, r'.fields.val[n]? = some f →
    ¬ (n ≠ sel ∧ f.oneof = some g)) : Cleared sel g (n + 1) r r' := by
  refine ⟨h.1, h.2.1, fun j f e => ?_⟩
  obtain ⟨f', e', a, b, c, w⟩ := h.2.2 j f e
  refine ⟨f', e', a, b, c, ?_⟩
  by_cases here : j = n
  · subst here
    have := skip f' e'
    rw [b] at this
    rw [ite_eq_right (by omega)] at w
    rwa [ite_eq_right fun x => this x.2]
  · have : (j < n + 1 ∧ j ≠ sel ∧ f.oneof = some g) ↔ (j < n ∧ j ≠ sel ∧ f.oneof = some g) := by
      constructor <;> rintro ⟨a, b⟩ <;> exact ⟨by omega, b⟩
    simpa only [this] using w

theorem Cleared.wipe {sel g n r r'} (h : Cleared sel g n r r') {f f' : request.Field} (at' : r'.fields.val[n]? = some f)
    (ne : n ≠ sel) (o : f.oneof = some g) (hn : f'.name = f.name) (ho : f'.oneof = f.oneof)
    (hc : f'.occurrences = f.occurrences) (hv : f'.values.val = []) (hp : f'.populated = false) {r₂ : request.Row}
    (e : r₂.fields.val = r'.fields.val.set n f') (u : r₂.unknown = r'.unknown) : Cleared sel g (n + 1) r r₂ := by
  refine ⟨u.trans h.1, by rw [e, List.length_set]; exact h.2.1, fun j k ej => ?_⟩
  obtain ⟨k', e', a, b, c, w⟩ := h.2.2 j k ej
  by_cases here : j = n
  · subst here
    cases at'.symm.trans e'
    refine ⟨f', ?_, hn.trans a, ho.trans b, hc.trans c, ?_⟩
    · rw [e]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1
    · rw [ite_eq_left ⟨by omega, ne, b.symm.trans o⟩]; exact ⟨hv, hp⟩
  · refine ⟨k', by rw [e, List.getElem?_set_ne (Ne.symm here)]; exact e', a, b, c, ?_⟩
    have : (j < n + 1 ∧ j ≠ sel ∧ k.oneof = some g) ↔ (j < n ∧ j ≠ sel ∧ k.oneof = some g) := by
      constructor <;> rintro ⟨a, b⟩ <;> exact ⟨by omega, b⟩
    simpa only [this] using w

theorem clear_any (r : request.Row) (i : Std.Usize) (g : name.Text) :
    ⦃⌜True⌝⦄ request.binary.Row.clear_siblings r i g ⦃⇓? o => ⌜Cleared i.val g r.fields.val.length r o⌝⦄ := by
  have walk := loop_partial
    (body := fun (s : request.Row × Std.Usize) => request.binary.Row.clear_siblings_loop.body i g s.1 s.2)
    (fun s => s.2.val ≤ r.fields.val.length ∧ Cleared i.val g s.2.val r s.1)
    (fun o : alloc.vec.Vec request.Field × Bool => Cleared i.val g r.fields.val.length r ⟨o.1, o.2⟩)
    (by
      rintro ⟨s, j⟩ ⟨le, inv⟩
      dsimp only at le inv ⊢
      have len := inv.2.1
      have pass : ∀ k : Std.Usize, k.val = j.val + 1 → j.val < s.fields.val.length →
          (∀ f, s.fields.val[j.val]? = some f → ¬ (j.val ≠ i.val ∧ f.oneof = some g)) →
          k.val ≤ r.fields.val.length ∧ Cleared i.val g k.val r ⟨s.fields, s.unknown⟩ := fun k hk lt skip =>
        ⟨by omega, hk ▸ inv.pass skip⟩
      have wipe : ∀ (k : Std.Usize) (f a : request.Field) (v w : alloc.vec.Vec request.Field), k.val = j.val + 1 →
          s.fields.val[j.val]? = some f → j.val ≠ i.val → f.oneof = some g →
          v.val = s.fields.val.set j.val { f with values := alloc.vec.Vec.new _ } → v.val[j.val]? = some a →
          w.val = v.val.set j.val { a with populated := false } →
          k.val ≤ r.fields.val.length ∧ Cleared i.val g k.val r ⟨w, s.unknown⟩ := by
        intro k f a v w hk h ne o ev ha ew
        have lt := (List.getElem?_eq_some_iff.mp h).1
        rw [ev, List.getElem?_set_self lt] at ha
        cases ha
        refine ⟨by omega, hk ▸ inv.wipe h ne o (f' := { f with values := alloc.vec.Vec.new _, populated := false })
          rfl rfl rfl rfl rfl ?_ rfl⟩
        rw [ew, ev, List.set_set]
      have finish : ¬ j.val < s.fields.len.val → Cleared i.val g r.fields.val.length r ⟨s.fields, s.unknown⟩ := by
        intro h
        have : j.val = r.fields.val.length := by simp at h; omega
        exact this ▸ inv
      unfold request.binary.Row.clear_siblings_loop.body
      returned
      all_goals simp only [Primitives.uscalar_lt_iff, alloc.vec.Vec.len_val] at *
      all_goals grind)
    (r, ⟨0, by decide⟩) ⟨Nat.zero_le _, .start _ _ _⟩
  unfold request.binary.Row.clear_siblings request.binary.Row.clear_siblings_loop
  mvcgen [walk]

/-- The last write of a value, once its siblings are cleared. -/
theorem Put.finish {c v r r₁ r'} {i : Nat} {f f' : request.Field}
    (clear : match c.real_oneof with | none => r₁ = r | some g => Cleared i g r.fields.val.length r r₁)
    (at' : r₁.fields.val[i]? = some f) (hn : f'.name = f.name) (ho : f'.oneof = f.oneof)
    (hc : f'.occurrences = f.occurrences) (hv : f'.values.val = (if c.repeated then f.values.val else []) ++ [v])
    (hp : f'.populated = true ↔ Present c v) (e : r'.fields.val = r₁.fields.val.set i f')
    (u : r'.unknown = r₁.unknown) : Put c v i r r' := by
  have base : r₁.unknown = r.unknown ∧ r₁.fields.val.length = r.fields.val.length ∧
      ∀ j k, r.fields.val[j]? = some k → ∃ k', r₁.fields.val[j]? = some k' ∧ k'.name = k.name ∧ k'.oneof = k.oneof ∧
        k'.occurrences = k.occurrences ∧ if j ≠ i ∧ c.real_oneof.isSome ∧ k.oneof = c.real_oneof then
          k'.values.val = [] ∧ k'.populated = false else k' = k := by
    cases o : c.real_oneof with
    | none => rw [o] at clear; cases clear; exact ⟨rfl, rfl, fun j k h => ⟨k, h, rfl, rfl, rfl, by simp⟩⟩
    | some g =>
      rw [o] at clear
      refine ⟨clear.1, clear.2.1, fun j k h => ?_⟩
      obtain ⟨k', a, b, c', d', w⟩ := clear.2.2 j k h
      refine ⟨k', a, b, c', d', ?_⟩
      have lt := (List.getElem?_eq_some_iff.mp h).1
      simpa [lt] using w
  obtain ⟨b, len, each⟩ := base
  refine ⟨u.trans b, by rw [e, List.length_set]; exact len, fun j k h => ?_⟩
  obtain ⟨k', a, n, o, oc, w⟩ := each j k h
  by_cases here : j = i
  · subst here
    cases at'.symm.trans a
    rw [ite_eq_right (by simp)] at w; subst w
    refine ⟨f', by rw [e]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1, hn, ho, hc, ?_⟩
    rw [ite_eq_left rfl]; exact ⟨hv, hp⟩
  · refine ⟨k', by rw [e, List.getElem?_set_ne (Ne.symm here)]; exact a, n, o, oc, ?_⟩
    rw [ite_eq_right here]
    simpa [here] using w

theorem word_set (n : Std.U64) : n = ⟨0, by decide⟩ ↔ n.val = 0 :=
  ⟨fun h => h ▸ rfl, fun h => UScalar.val_inj h⟩

theorem put_any (r : request.Row) (i : Std.Usize) (c : descriptor.schema.Column) (v : request.Value) :
    ⦃⌜True⌝⦄ request.binary.Row.put r i c v ⦃⇓? o => ⌜Put c v i.val r o⌝⦄ := by
  unfold request.binary.Row.put
  returned [clear_any]
  all_goals
    rename (_ ∧ ∀ _, (_ : alloc.vec.Vec request.Field).val = _) => borrow
    refine Put.finish ?_ borrow.1 ?_ ?_ ?_ ?_ ?_ (borrow.2 _) rfl <;>
      first | rfl | (simp_all [Present]; done) | (cases v <;> simp_all [Present, word_set])

/-! ## Numbers -/

theorem little_exact {bs : Bytes} {n} (h : Fixed.Little bs n) : little bs = n := by
  induction h with
  | empty => rfl
  | cons _ _ ih => simp [little, ih]

theorem slice_split_any {α : Type} (s : Slice α) (i : Std.Usize) : ⦃⌜True⌝⦄ core.slice.Slice.split_at s i
    ⦃⇓? o => ⌜i.val ≤ s.val.length ∧ o.1.val = s.val.take i.val ∧ o.2.val = s.val.drop i.val⌝⦄ := by
  by_cases h : i.val ≤ s.val.length
  · exact partial_iff.mpr fun _ _ e => by
      obtain ⟨_, e', q⟩ := total (split_at_spec s i) h
      cases e.symm.trans e'; exact ⟨h, q⟩
  · refine partial_iff.mpr fun _ _ e => ?_
    rw [core.slice.Slice.split_at, ite_eq_right h] at e; cases e

/-- Nothing satisfies the rule. -/
def Barren {α : Type} (P : α → Prop) : Prop := ∀ x, ¬ P x
def Unworded (wire : Nat) (bytes : Bytes) : Prop := ∀ v rest, ¬ Scalar wire bytes v rest

/-- A number of this encoding, or no reading at all. -/
def Worded (wire : Nat) (bytes : Bytes) : core.result.Result (Std.Usize × Std.U64) request.DecodeError → Prop
  | .Ok (n, v) => 0 < n.val ∧ n.val ≤ bytes.length ∧ Scalar wire bytes v.val (bytes.drop n.val)
  | .Err _ => Unworded wire bytes

theorem word_any (bytes : Slice Std.U8) (e : Std.U8) :
    ⦃⌜True⌝⦄ request.binary.word bytes e ⦃⇓? r => ⌜Worded e.val bytes.val r⌝⦄ := by
  have var : ⦃⌜True⌝⦄ wire.varint bytes ⦃⇓? r => ⌜Varint.Meaning bytes.val r⌝⦄ :=
    partial_iff.mpr fun _ r h => (Varint.exact_result bytes r).mp h
  have fixed : ∀ w : Std.Usize, w.val ≤ 8 → ⦃⌜True⌝⦄ wire.fixed bytes w ⦃⇓? r => ⌜Fixed.Meaning bytes.val w.val r⌝⦄ :=
    fun w h => partial_iff.mpr fun _ r e => (Fixed.exact_result bytes w h r).mp e
  have eight := fixed ⟨8, by decide⟩ (by decide)
  have four := fixed ⟨4, by decide⟩ (by decide)
  unfold request.binary.word
  split
  · returned [var]
    · rename Varint.Meaning _ _ => m
      have := m.consumption (by decide)
      exact ⟨this.1, this.2.1, .varint m⟩
    · rename Varint.Meaning _ _ => m
      intro v rest sc
      cases sc with
      | varint k => cases m.unique k
  · returned [eight, four]
    all_goals try exact absurd (congrArg UScalar.val ‹_ = (⟨1, _⟩ : Std.U8)›) (by simp)
    all_goals try exact (‹¬ _› rfl).elim
    · rename Fixed.Meaning _ _ _ => m
      have := Scalar.fixed64 (rest := bytes.val.drop 8) (bs := bytes.val.take 8) (by rw [List.length_take]; exact Nat.min_eq_left m.1)
      rw [List.take_append_drop, little_exact m.2] at this
      exact ⟨by decide, m.1, this⟩
    · rename Fixed.Meaning _ _ _ => m
      intro v rest sc
      generalize e : bytes.val = input at sc
      cases sc with
      | fixed64 k => have := m.1; simp [e, k] at this; omega
  · returned [eight, four]
    all_goals try exact absurd (congrArg UScalar.val ‹_ = (⟨1, _⟩ : Std.U8)›) (by simp)
    · rename Fixed.Meaning _ _ _ => m
      have := Scalar.fixed32 (rest := bytes.val.drop 4) (bs := bytes.val.take 4) (by rw [List.length_take]; exact Nat.min_eq_left m.1)
      rw [List.take_append_drop, little_exact m.2] at this
      exact ⟨by decide, m.1, this⟩
    · rename Fixed.Meaning _ _ _ => m
      intro v rest sc
      generalize e : bytes.val = input at sc
      cases sc with
      | fixed32 k => have := m.1; simp [e, k] at this; omega
  · rename_i a b c
    returned
    intro v rest sc
    obtain ⟨n, hn⟩ := e
    generalize bytes.val = input at sc
    cases sc
    · exact a _ rfl
    · exact b _ rfl
    · exact c _ rfl

theorem minus_any {t : UScalarTy} (a b : UScalar t) : ⦃⌜True⌝⦄ (a - b : Aeneas.Bounded.Result (UScalar t))
    ⦃⇓? c => ⌜c.val + b.val = a.val⌝⦄ :=
  partial_iff.mpr fun _ c e => by have := UScalar.sub_eq_ok_iff.mp e; omega

theorem low (n : Std.U64) : (UScalar.cast .U64 (UScalar.cast .U32 n)).val = n.val % 2 ^ 32 := by
  have : (UScalar.cast .U32 n).val = n.val % 2 ^ 32 := rfl
  have e : (UScalar.cast .U64 (UScalar.cast .U32 n)).val = (UScalar.cast .U32 n).val % 2 ^ 64 := rfl
  rw [e, this]; omega

theorem normalized_any (k : Std.U8) (n : Std.U64) :
    ⦃⌜True⌝⦄ request.binary.normalized k n ⦃⇓? v => ⌜v.val = stored k.val n.val⌝⦄ := by
  have l := low n
  have top : (UScalar.cast .U64 core.num.U32.MAX).val = 2 ^ 32 - 1 := rfl
  have top' : core.num.U64.MAX.val = 2 ^ 64 - 1 := rfl
  have zero : ∀ x : Std.U64, x = ⟨0, by decide⟩ ↔ x.val = 0 := word_set
  obtain ⟨v, hv⟩ := k
  by_cases h : v = 17
  · subst h
    unfold request.binary.normalized
    dsimp only
    mvcgen [-Triple.sub_spec, minus_any] <;> simp_all [stored] <;> omega
  by_cases h : v = 18
  · subst h
    have e : request.binary.normalized ⟨18, hv⟩ n = (do
        let i ← n % (⟨2, by decide⟩ : Std.U64)
        if i = (⟨0, by decide⟩ : Std.U64)
        then n / (⟨2, by decide⟩ : Std.U64)
        else do
          let i1 ← n / (⟨2, by decide⟩ : Std.U64)
          core.num.U64.MAX - i1) := rfl
    rw [e]
    mvcgen [-Triple.sub_spec, minus_any] <;> simp_all [stored] <;> omega
  refine partial_iff.mpr fun _ r e => ?_
  by_cases h : v = 8
  · subst h
    have e' : request.binary.normalized ⟨8, hv⟩ n = .ok (UScalar.cast_fromBool .U64 (n != (⟨0, by decide⟩ : Std.U64))) := rfl
    cases e'.symm.trans e
    by_cases z : n.val = 0
    · have := UScalar.val_inj (a := n) (b := ⟨0, by decide⟩) z; subst this; rfl
    · have : (n != ⟨0, by decide⟩) = true := by simpa [zero] using z
      rw [this]; simp [stored, z]
  by_cases h : v = 5
  · subst h; cases (show request.binary.normalized ⟨5, hv⟩ n = .ok _ from rfl).symm.trans e; simpa [stored] using l
  by_cases h : v = 13
  · subst h; cases (show request.binary.normalized ⟨13, hv⟩ n = .ok _ from rfl).symm.trans e; simpa [stored] using l
  by_cases h : v = 14
  · subst h; cases (show request.binary.normalized ⟨14, hv⟩ n = .ok _ from rfl).symm.trans e; simpa [stored] using l
  have e' : request.binary.normalized ⟨v, hv⟩ n = .ok n := by
    unfold request.binary.normalized
    split <;> (try simp_all) <;> try (split <;> simp_all)
  cases e'.symm.trans e
  simp [stored, *]

/-! ## Enumerations -/

theorem lookup_find {α : Type} {P : α → Prop} [DecidablePred P] {xs : List α} {o} (h : Scan.Lookup P xs o) :
    o = xs.find? (fun x => decide (P x)) := by
  cases o with
  | none => exact (List.find?_eq_none.mpr (by simpa [Scan.Lookup] using h)).symm
  | some x =>
    obtain ⟨p, before, after, e, no⟩ := h
    refine (List.find?_eq_some_iff_append.mpr ⟨by simpa using p, before, after, e, ?_⟩).symm
    simpa using no

theorem enumeration_any (s : descriptor.schema.Schema) (t) : ⦃⌜True⌝⦄ descriptor.schema.Schema.enumeration s t
    ⦃⇓? o => ⌜o = s.enums.val.find? (fun e => decide (e.name = t))⌝⦄ := partial_iff.mpr fun _ o e => by
  obtain ⟨_, e', l⟩ := Lookup.enumeration s t
  cases e.symm.trans e'; exact lookup_find l

theorem declared_any (vs : Slice (name.Text × Std.I32)) (n : Std.I32) :
    ⦃⌜True⌝⦄ request.binary.declared vs n ⦃⇓? b => ⌜b = true ↔ ∃ v ∈ vs.val, v.2 = n⌝⦄ := by
  have ⟨b, e, h⟩ := Scan.any (request.binary.declared_loop.body n) (fun v => v.2 = n) rfl (by
    intro x xs
    by_cases h : x.2 = n
    · exact .inl ⟨h, by simp [request.binary.declared_loop.body, h]⟩
    · exact .inr ⟨h, by simp [request.binary.declared_loop.body, h]⟩) vs.val
  refine partial_iff.mpr fun _ b' e' => ?_
  cases (show request.binary.declared vs n = .ok b from e).symm.trans e'; exact h

theorem signed_iff (n : Std.U64) (v : Std.I32) (small : n.val < 2 ^ 32) : v = UScalar.hcast .I32 n ↔ v.val % 2 ^ 32 = (n.val : Int) := by
  have b := v.bound
  have half : IScalarTy.I32.half = 2 ^ 31 := rfl
  have w : (UScalar.hcast .I32 n).val % 2 ^ 32 = (n.val : Int) := by
    have e : (UScalar.hcast .I32 n).val =
        ((n.val : Int) + IScalarTy.I32.half) % (2 * IScalarTy.I32.half) - IScalarTy.I32.half := rfl
    rw [e, half]; omega
  have b' := (UScalar.hcast .I32 n).bound
  rw [half] at b b'
  constructor
  · rintro rfl; exact w
  · intro h
    have : v.val = (UScalar.hcast .I32 n).val := by omega
    cases v; cases e : UScalar.hcast .I32 n; simp_all

/-- `Recognized`, said of a decision. -/
def Known (s : descriptor.schema.Schema) (c : descriptor.schema.Column) (n : Nat) (b : Bool) : Prop := Recognized s c n (b = true)
def Undecided (s : descriptor.schema.Schema) (c : descriptor.schema.Column) (n : Nat) : Prop := ∀ p, ¬ Recognized s c n p

theorem recognized_any (s : descriptor.schema.Schema) (c : descriptor.schema.Column) (n : Std.U64) :
    ⦃⌜True⌝⦄ request.binary.recognized s c n ⦃⇓? r => ⌜(c.kind.val = 14 → n.val < 2 ^ 32) → match r with
      | .Ok b => Known s c n.val b
      | .Err _ => Undecided s c n.val⌝⦄ := by
  have kind : c.kind = ⟨14, by decide⟩ ↔ c.kind.val = 14 := ⟨fun h => h ▸ rfl, fun h => UScalar.val_inj h⟩
  unfold request.binary.recognized
  returned [enumeration_any, declared_any] <;> intro small <;> simp only [Known, Undecided]
  · rename (c.kind != _) = true => h
    have : c.kind.val ≠ 14 := fun e => by simp [kind.mpr e] at h
    simp [Recognized, this]
  all_goals
    rename ¬ (c.kind != _) = true => h
    have is : c.kind.val = 14 := kind.mp (by simpa using h)
    have small := small is
    simp only [Recognized, ite_eq_left is]
  · rintro p ⟨_, _, e, _⟩; simp_all
  · rintro p ⟨_, _, e, f, _⟩; simp_all
  · rename some _ = List.find? _ _ => found
    rename (_ = true ↔ ∃ v ∈ _, _) => listed
    refine ⟨_, _, ‹_›, found.symm, listed.trans ?_⟩
    simp only [signed_iff _ _ small]
    simp_all
  · rename some _ = List.find? _ _ => found
    exact ⟨_, _, ‹_›, found.symm, by simp_all⟩

/-! ## One record of a row -/

theorem stored_small (raw : Nat) : stored 14 raw < 2 ^ 32 := by simp [stored]; omega

section
variable (s : descriptor.schema.Schema) (limit : Std.Usize) (c : descriptor.schema.Column)

/-- A step on a row: what it leaves satisfies the rule, or the rule has no outcome. -/
def Did (P : request.Row → Prop) (o : core.result.Result Unit request.DecodeError × request.Row) : Prop :=
  match o.1 with
  | .Ok _ => P o.2
  | .Err _ => Barren P

end

/-- A repeated field is counted once its place is found, unless it is full. -/
theorem Spot.tally {c r r₁ r' i} {n : Std.Usize} {x : core.result.Result Unit request.DecodeError} (spot : Spot c r r₁ i)
    (many : c.repeated = true) (h : ∃ f, r₁.fields.val[i]? = some f ∧ match x with
      | .Ok _ => f.occurrences.val ≠ n.val ∧ r'.unknown = r₁.unknown ∧ ∃ k : Std.Usize, k.val = f.occurrences.val + 1 ∧
          r'.fields.val = r₁.fields.val.set i { f with occurrences := k }
      | .Err _ => f.occurrences.val = n.val) :
    match (generalizing := false) x with
      | .Ok _ => ∃ f, Slot n.val c r r' i f
      | .Err _ => ∀ r' i f, ¬ Slot n.val c r r' i f := by
  obtain ⟨f, at', h⟩ := h
  cases x with
  | Ok => obtain ⟨room, u, k, hk, e⟩ := h; exact ⟨_, spot.counted many at' room u hk e⟩
  | Err => exact fun _ _ _ => spot.full many at' h

/-- Finding a field's place settles a singular one. -/
theorem place_any (limit : Nat) (r : request.Row) (c : descriptor.schema.Column) :
    ⦃⌜True⌝⦄ request.binary.Row.slot r c ⦃⇓? o => ⌜Spot c r o.2 o.1.val ∧
      (¬ c.repeated = true → ∃ f, Slot limit c r o.2 o.1.val f ∧ o.2.fields.val[o.1.val]? = some f)⌝⦄ :=
  partial_iff.mpr fun _ _ e =>
    have spot := of_ok (slot_any r c) trivial e
    ⟨spot, fun one => spot.single (by simpa using one)⟩

/-- Counting settles a repeated one. -/
theorem seat_any (r : request.Row) (i n : Std.Usize) :
    ⦃⌜True⌝⦄ request.binary.Row.count r i n ⦃⇓? o => ⌜∀ c r₀, Spot c r₀ r i.val → c.repeated = true →
      (∀ u, o.1 = .Ok u → ∃ f, Slot n.val c r₀ o.2 i.val f) ∧ (∀ e, o.1 = .Err e → ∀ r' j f, ¬ Slot n.val c r₀ r' j f)⌝⦄ :=
  partial_iff.mpr fun _ o e c r₀ spot many => by
    have seat := spot.tally many (of_ok (count_any r i n) trivial e)
    constructor <;> intro _ e <;> rw [e] at seat <;> exact seat

section
variable (s : descriptor.schema.Schema) (limit : Std.Usize) (c : descriptor.schema.Column)

theorem numeric_any (r : request.Row) (raw : Std.U64) :
    ⦃⌜True⌝⦄ request.binary.Row.numeric r s c raw limit ⦃⇓? o => ⌜Did (Number s limit.val c raw.val r) o⌝⦄ := by
  have small : ∀ {n : Std.U64}, n.val = stored c.kind.val raw.val → c.kind.val = 14 → n.val < 2 ^ 32 :=
    fun e k => by rw [e, k]; exact stored_small _
  have put : ∀ {x : request.Row} {i f b r'} {n : Std.U64}, Slot limit.val c r x i f → n.val = stored c.kind.val raw.val →
      Known s c n.val b → b = true → Put c (.Word n) i x r' → Number s limit.val c raw.val r r' :=
    fun slot e known y h => ⟨_, _, _, _, _, e, slot, known, .inl ⟨y, h⟩⟩
  have mark : ∀ {x : request.Row} {i f b} {n : Std.U64}, Slot limit.val c r x i f → n.val = stored c.kind.val raw.val →
      Known s c n.val b → ¬ b = true → Number s limit.val c raw.val r ⟨x.fields, true⟩ :=
    fun slot e known y => ⟨_, _, _, _, _, e, slot, known, .inr ⟨y, rfl, rfl⟩⟩
  have no : ∀ {n : Std.U64}, n.val = stored c.kind.val raw.val →
      Undecided s c n.val → Barren (Number s limit.val c raw.val r) := by
    rintro n e unknown r' ⟨n', p, _, _, _, e', _, known, _⟩
    cases UScalar.val_inj (e.trans e'.symm)
    exact unknown _ known
  have full : (∀ r' i f, ¬ Slot limit.val c r r' i f) → Barren (Number s limit.val c raw.val r) := by
    rintro h r' ⟨_, _, _, _, _, _, slot, _⟩; exact h _ _ _ slot
  unfold request.binary.Row.numeric
  have place := fun r c => place_any limit.val r c
  returned [place, seat_any, normalized_any, recognized_any, put_any] <;> grind [Did]

/-- The value a byte-string record stores. -/
def Stored (c : descriptor.schema.Column) (limit : Nat) (b : Slice Std.U8) (r r' : request.Row) : Prop :=
  ∃ r₁ i f, Slot limit c r r₁ i f ∧ (c.kind.val = 9 → c.verify_utf8 = true → Utf8Valid b.val) ∧ Put c (.Bytes b) i r₁ r'

theorem bytes_any (r : request.Row) (b : Slice Std.U8) :
    ⦃⌜True⌝⦄ request.binary.Row.bytes r c b limit ⦃⇓? o => ⌜Did (Stored c limit.val b r) o⌝⦄ := by
  have kind : c.kind = ⟨9, by decide⟩ ↔ c.kind.val = 9 := ⟨fun h => h ▸ rfl, fun h => UScalar.val_inj h⟩
  have utf : ⦃⌜True⌝⦄ name.valid_utf8 b ⦃⇓? x => ⌜x = true ↔ Utf8Valid b.val⌝⦄ := partial_iff.mpr fun _ x e => by
    obtain ⟨_, e', h⟩ := utf8Test b
    cases e.symm.trans e'; exact h
  have put : ∀ {x : request.Row} {i f r'}, Slot limit.val c r x i f → (c.kind.val = 9 → c.verify_utf8 = true → Utf8Valid b.val) →
      Put c (.Bytes b) i x r' → Stored c limit.val b r r' := fun slot u h => ⟨_, _, _, slot, u, h⟩
  have bad : c.kind.val = 9 → c.verify_utf8 = true → ¬ Utf8Valid b.val → Barren (Stored c limit.val b r) :=
    fun k v no _ ⟨_, _, _, _, u, _⟩ => no (u k v)
  have full : (∀ r' i f, ¬ Slot limit.val c r r' i f) → Barren (Stored c limit.val b r) :=
    fun h _ ⟨_, _, _, slot, _⟩ => h _ _ _ slot
  unfold request.binary.Row.bytes
  have place := fun r c => place_any limit.val r c
  returned [place, seat_any, utf, put_any] <;> grind [Did]

theorem packed_any (r : request.Row) (b : Slice Std.U8) (w : Std.U8) :
    ⦃⌜True⌝⦄ request.binary.Row.packed r s c b w limit
    ⦃⇓? o => ⌜Did (Packed s limit.val c w.val b.val r) o⌝⦄ := by
  have walk := loop_partial
    (body := fun (x : request.Row × Std.Usize) => request.binary.Row.packed_loop.body s c b w limit x.1 x.2)
    (fun x => x.2.val ≤ b.val.length ∧ ∀ r', Packed s limit.val c w.val b.val r r' ↔
      Packed s limit.val c w.val (b.val.drop x.2.val) x.1 r')
    (fun o => Did (Packed s limit.val c w.val b.val r) o)
    (by
      rintro ⟨x, i⟩ ⟨le, same⟩
      dsimp only at le same ⊢
      have ne : i.val < b.val.length → b.val.drop i.val ≠ [] := fun h e => by
        have := List.drop_eq_nil_iff.mp e; omega
      have step : ∀ {n v x'}, i.val < b.val.length → Scalar w.val (b.val.drop i.val) v ((b.val.drop i.val).drop n) →
          Number s limit.val c v x x' → ∀ r', Packed s limit.val c w.val b.val r r' ↔
            Packed s limit.val c w.val (b.val.drop (i.val + n)) x' r' := by
        intro n v x' lt sc num r'
        rw [same, ← List.drop_drop]
        constructor
        · intro h
          generalize e : b.val.drop i.val = input at h sc
          cases h with
          | none => exact (ne lt e).elim
          | more _ sc' num' rest =>
            obtain ⟨rfl, rfl⟩ := sc.unique sc'; cases num.unique num'; exact rest
        · exact fun h => .more (ne lt) sc num h
      have stuck : i.val < b.val.length → Unworded w.val (b.val.drop i.val) →
          Barren (Packed s limit.val c w.val b.val r) := by
        intro lt no r' h
        rw [same] at h
        generalize e : b.val.drop i.val = input at h no
        cases h with
        | none => exact ne lt e
        | more _ sc => exact no _ _ sc
      have stuck' : ∀ {n v}, i.val < b.val.length → Scalar w.val (b.val.drop i.val) v ((b.val.drop i.val).drop n) →
          Barren (Number s limit.val c v x) → Barren (Packed s limit.val c w.val b.val r) := by
        intro n v lt sc no r' h
        rw [same] at h
        generalize e : b.val.drop i.val = input at h sc
        cases h with
        | none => exact ne lt e
        | more _ sc' num => obtain ⟨rfl, _⟩ := sc.unique sc'; exact no _ num
      have last : ¬ i.val < b.val.length → Packed s limit.val c w.val b.val r x := by
        intro h
        rw [same, List.drop_eq_nil_iff.mpr (by omega)]; exact .none
      have len : (b.val.drop i.val).length = b.val.length - i.val := List.length_drop
      unfold request.binary.Row.packed_loop.body
      returned [word_any, numeric_any, slice_split_any]
      all_goals try (rename core.result.Result (Std.Usize × Std.U64) _ => num; rcases num with ⟨_, _⟩ | _)
      all_goals grind [Did, Worded])
    (r, ⟨0, by decide⟩) ⟨Nat.zero_le _, fun r' => by simp⟩
  unfold request.binary.Row.packed request.binary.Row.packed_loop
  mvcgen [walk]
end
end AuthzProof.BinaryRules
