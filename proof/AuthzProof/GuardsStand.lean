module
public import AuthzProof.GuardsSplit

/-! Where a mask path stands after each of its segments, and when its wildcards are allowed (§4.5). -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
open scoped Classical

set_option linter.deprecated.syntax false

namespace AuthzProof.GuardsStand
open Triple GuardRules RequestTree GuardsSplit
open GuardsTotal (Members)

/-! ## An iterator's next element -/

theorem finished {α : Type} {xs : List α} {r : Option α × core.slice.iter.Iter α}
    (h : (r.1 = none → xs = []) ∧ ∀ x, r.1 = some x → xs = x :: r.2.remaining) (e : r.1 = none) : xs = [] := h.1 e
theorem advanced {α : Type} {xs : List α} {r : Option α × core.slice.iter.Iter α} {x}
    (h : (r.1 = none → xs = []) ∧ ∀ x, r.1 = some x → xs = x :: r.2.remaining) (e : r.1 = some x) :
    xs = x :: r.2.remaining := h.2 x e

/-! ## Sets of messages -/

theorem insert_index_any (values : alloc.vec.Vec Std.Usize) (x : Std.Usize) :
    ⦃⌜True⌝⦄ guards.insert_index values x ⦃⇓? r => ⌜∀ y, y ∈ r.val ↔ y ∈ values.val ∨ y = x⌝⦄ := by
  unfold guards.insert_index
  values <;> grind

theorem insert_indices_any (values : alloc.vec.Vec Std.Usize) (xs : Slice Std.Usize) :
    ⦃⌜True⌝⦄ guards.insert_indices values xs ⦃⇓? r => ⌜∀ y, y ∈ r.val ↔ y ∈ values.val ∨ y ∈ xs.val⌝⦄ := by
  have one := insert_index_any
  have walk := loop_partial
    (body := fun (s : core.slice.iter.Iter Std.Usize × alloc.vec.Vec Std.Usize) => guards.insert_indices_loop.body s.1 s.2)
    (fun s => ∀ y, (y ∈ s.2.val ∨ y ∈ s.1.remaining) ↔ y ∈ values.val ∨ y ∈ xs.val)
    (fun r => ∀ y, y ∈ r.val ↔ y ∈ values.val ∨ y ∈ xs.val)
    (by
      rintro ⟨it, vs⟩ inv
      dsimp only at inv ⊢
      unfold guards.insert_indices_loop.body
      values [one] <;> grind)
    (⟨xs.val⟩, values) (fun _ => Iff.rfl)
  exact walk

/-- The places a position covers. -/
def At (p : guards.Position) : Place → Prop
  | .message i => ∃ x ∈ p.messages.val, x.val = i
  | .element i => ∃ x ∈ p.elements.val, x.val = i

theorem At.message {p : guards.Position} {x : Std.Usize} : At p (.message x.val) ↔ x ∈ p.messages.val :=
  ⟨fun ⟨_, h, e⟩ => UScalar.val_inj e ▸ h, fun h => ⟨x, h, rfl⟩⟩
theorem At.element {p : guards.Position} {x : Std.Usize} : At p (.element x.val) ↔ x ∈ p.elements.val :=
  ⟨fun ⟨_, h, e⟩ => UScalar.val_inj e ▸ h, fun h => ⟨x, h, rfl⟩⟩

theorem wild_eq (t : Str) : t = Str.ofBytes [42] ↔ Wild t :=
  ⟨fun e => congrArg (fun s : Str => s.bytes.val) e, fun h => text_ext h⟩

theorem names_any (t : Str) (x : descriptor.WriteField) :
    ⦃⌜True⌝⦄ guards.names t x ⦃⇓? r => ⌜r = true ↔ Names t x⌝⦄ := by
  unfold guards.names
  values
  all_goals simp_all [Names, wild_eq]

/-! ## One segment -/

/-- What following `t` through some members of a message adds to a position. -/
structure Follows (xs : List descriptor.WriteField) (t : Str) (a b : guards.Position) : Prop where
  messages : ∀ y, y ∈ b.messages.val ↔ y ∈ a.messages.val ∨ ∃ x ∈ xs, Names t x ∧ x.child = some y ∧ x.collection = false
  elements : ∀ y, y ∈ b.elements.val ↔ y ∈ a.elements.val ∨ ∃ x ∈ xs, Names t x ∧ x.child = some y ∧ x.collection = true
  singular : b.singular = true ↔ a.singular = true ∨ ∃ x ∈ xs, Names t x ∧ x.collection = false

theorem Follows.none (t a) : Follows [] t a a := ⟨by simp, by simp, by simp⟩

theorem Follows.append {xs ys t a b c} (h : Follows xs t a b) (g : Follows ys t b c) : Follows (xs ++ ys) t a c where
  messages y := by simp only [g.messages, h.messages, List.mem_append, or_and_right, exists_or, or_assoc]
  elements y := by simp only [g.elements, h.elements, List.mem_append, or_and_right, exists_or, or_assoc]
  singular := by simp only [g.singular, h.singular, List.mem_append, or_and_right, exists_or, or_assoc]

theorem follow_any (xs : List descriptor.WriteField) (t : Str) (first : guards.Position) :
    ⦃⌜True⌝⦄ guards.Shape.step_loop1_loop0 ⟨xs⟩ t first ⦃⇓? r => ⌜Follows xs t first r⌝⦄ := by
  have one := names_any
  have two := insert_index_any
  have walk := loop_partial
    (body := fun (s : core.slice.iter.Iter descriptor.WriteField × guards.Position) => guards.Shape.step_loop1_loop0.body t s.1 s.2)
    (fun s => ∃ ys, xs = ys ++ s.1.remaining ∧ Follows ys t first s.2) (fun r => Follows xs t first r)
    (by
      rintro ⟨it, next⟩ ⟨ys, split, sofar⟩
      dsimp only at split sofar ⊢
      have onward : ∀ x rest b, it.remaining = x :: rest → Follows [x] t next b →
          ∃ ys, xs = ys ++ rest ∧ Follows ys t first b := fun x rest b e f =>
        ⟨ys ++ [x], by rw [split, e]; simp, sofar.append f⟩
      unfold guards.Shape.step_loop1_loop0.body
      values [one, two]
      · have over := finished ‹_› ‹_›
        rw [over, List.append_nil] at split
        exact split ▸ sofar
      all_goals
        refine onward _ _ _ (advanced ‹_› ‹_›) ⟨?_, ?_, ?_⟩ <;> clear onward sofar split one two <;> grind)
    (⟨xs⟩, first) ⟨[], rfl, .none ..⟩
  exact walk

/-- What following `t` from some messages adds to a position. -/
structure Enters (ms : List Members) (xs : List Std.Usize) (t : Str) (a b : guards.Position) : Prop where
  messages : ∀ y, y ∈ b.messages.val ↔ y ∈ a.messages.val ∨
    ∃ i ∈ xs, ∃ at_ m, Holds ms i.val at_ m ∧ Names t m ∧ m.child = some y ∧ m.collection = false
  elements : ∀ y, y ∈ b.elements.val ↔ y ∈ a.elements.val ∨
    ∃ i ∈ xs, ∃ at_ m, Holds ms i.val at_ m ∧ Names t m ∧ m.child = some y ∧ m.collection = true
  singular : b.singular = true ↔ a.singular = true ∨ ∃ i ∈ xs, ∃ at_ m, Holds ms i.val at_ m ∧ Names t m ∧ m.collection = false

theorem Enters.none (ms t a) : Enters ms [] t a a := ⟨by simp, by simp, by simp⟩

theorem Enters.append {ms xs ys t a b c} (h : Enters ms xs t a b) (g : Enters ms ys t b c) : Enters ms (xs ++ ys) t a c where
  messages y := by simp only [g.messages, h.messages, List.mem_append, or_and_right, exists_or, or_assoc]
  elements y := by simp only [g.elements, h.elements, List.mem_append, or_and_right, exists_or, or_assoc]
  singular := by simp only [g.singular, h.singular, List.mem_append, or_and_right, exists_or, or_assoc]

theorem holds_at {ms : List Members} {i : Std.Usize} {v : Members} (h : ms[i.val]? = some v) {p : descriptor.WriteField → Prop} :
    (∃ x ∈ v.val, p x) ↔ ∃ i' ∈ [i], ∃ at_ m, Holds ms i'.val at_ m ∧ p m := by
  simp only [List.mem_singleton, exists_eq_left, Holds, h, Option.some.injEq, exists_eq_left']
  exact ⟨fun ⟨x, hx, g⟩ => let ⟨n, e⟩ := List.mem_iff_getElem?.mp hx; ⟨n, x, e, g⟩,
    fun ⟨_, x, e, g⟩ => ⟨x, List.mem_of_getElem? e, g⟩⟩

theorem Follows.enters {ms : List Members} {i : Std.Usize} {v : Members} {t a b} (h : ms[i.val]? = some v)
    (f : Follows v.val t a b) : Enters ms [i] t a b where
  messages y := (f.messages y).trans (or_congr_right (holds_at h))
  elements y := (f.elements y).trans (or_congr_right (holds_at h))
  singular := f.singular.trans (or_congr_right (holds_at h))

theorem step_any (sh : descriptor.Shape) (p : guards.Position) (t : Str) :
    ⦃⌜True⌝⦄ guards.Shape.step sh p t
    ⦃⇓? r => ⌜(∀ q, At r q ↔ ∃ p', At p p' ∧ Step sh.messages.val p' t q) ∧
      (r.singular = true ↔ ∃ i at_ m, At p (.message i) ∧ Holds sh.messages.val i at_ m ∧ Names t m ∧ m.collection = false)⌝⦄ := by
  have two := insert_index_any
  have enter := loop_partial
    (body := fun (s : core.slice.iter.Iter Std.Usize × guards.Position) => guards.Shape.step_loop0.body s.1 s.2)
    (fun s => s.2.elements.val = [] ∧ s.2.singular = false ∧
      ∀ y, (y ∈ s.2.messages.val ∨ y ∈ s.1.remaining) ↔ y ∈ p.elements.val)
    (fun r => r.elements.val = [] ∧ r.singular = false ∧ ∀ y, y ∈ r.messages.val ↔ y ∈ p.elements.val)
    (by
      rintro ⟨it, next⟩ ⟨none, not, inv⟩
      dsimp only at none not inv ⊢
      unfold guards.Shape.step_loop0.body
      values [two] <;> grind)
    (⟨p.elements.deref.val⟩, ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _, false⟩) ⟨rfl, rfl, by simp⟩
  have follow := fun v => follow_any v t
  have every := fun first => loop_partial
    (body := fun (s : core.slice.iter.Iter Std.Usize × guards.Position) => guards.Shape.step_loop1.body sh t s.1 s.2)
    (fun s => ∃ ys, p.messages.val = ys ++ s.1.remaining ∧ Enters sh.messages.val ys t first s.2)
    (fun r => Enters sh.messages.val p.messages.val t first r)
    (by
      rintro ⟨it, next⟩ ⟨ys, split, sofar⟩
      dsimp only at split sofar ⊢
      unfold guards.Shape.step_loop1.body
      values [follow]
      · have over := finished ‹_› ‹_›
        rw [over, List.append_nil] at split
        exact split ▸ sofar
      · have next := advanced ‹_› ‹_›
        exact ⟨_, by rw [split, next]; exact List.append_cons .., sofar.append (Follows.enters ‹_› ‹_›)⟩)
    (⟨p.messages.deref.val⟩, first) ⟨[], rfl, .none ..⟩
  unfold guards.Shape.step guards.Shape.step_loop0 guards.Shape.step_loop1
  values [enter, every]
  rename_i middle _ last
  obtain ⟨no_elements, not_singular, keys⟩ := ‹_ ∧ _ ∧ _›
  intro enters
  have singular : last.singular = true ↔
      ∃ i at_ m, At p (.message i) ∧ Holds sh.messages.val i at_ m ∧ Names t m ∧ m.collection = false := by
    rw [enters.singular, not_singular]
    constructor
    · rintro (h | ⟨i, hi, at_, m, h⟩)
      · cases h
      · exact ⟨i.val, at_, m, At.message.mpr hi, h⟩
    · rintro ⟨_, at_, m, ⟨i, hi, rfl⟩, h⟩
      exact .inr ⟨i, hi, at_, m, h⟩
  refine ⟨fun q => ?_, singular⟩
  constructor
  · cases q with
    | message j =>
      rintro ⟨y, hy, rfl⟩
      rcases (enters.messages y).mp hy with h | ⟨i, hi, at_, m, h, n, e, c⟩
      · exact ⟨.element y.val, At.element.mpr ((keys y).mp h), .key⟩
      · refine ⟨.message i.val, At.message.mpr hi, ?_⟩
        have := Step.field h n e
        rwa [into, c] at this
    | element j =>
      rintro ⟨y, hy, rfl⟩
      rcases (enters.elements y).mp hy with h | ⟨i, hi, at_, m, h, n, e, c⟩
      · rw [no_elements] at h; cases h
      · refine ⟨.message i.val, At.message.mpr hi, ?_⟩
        have := Step.field h n e
        rwa [into, c] at this
  · rintro ⟨_, at_p, step⟩
    cases step with
    | key =>
      obtain ⟨y, hy, rfl⟩ := at_p
      exact At.message.mpr ((enters.messages y).mpr (.inl ((keys y).mpr hy)))
    | @field _ at_ m _ c h n e =>
      obtain ⟨i, hi, rfl⟩ := at_p
      unfold into
      split
      · exact At.element.mpr ((enters.elements c).mpr (.inr ⟨i, hi, at_, m, h, n, e, ‹_›⟩))
      · exact At.message.mpr ((enters.messages c).mpr (.inr ⟨i, hi, at_, m, h, n, e, by simpa using ‹¬ m.collection = true›⟩))

/-! ## A whole path -/

/-- The position stands where these segments lead. -/
def Stood (ms : List Members) (ts : List Str) (p : guards.Position) : Prop :=
  (∀ q, At p q ↔ Stands ms ts q) ∧ (p.singular = true ↔ Singular ms ts)

/-- The wildcards of a path are few, and none is below a singular field. -/
def Allowed (ms : List Members) (ts : List Str) : Prop :=
  (ts.filter (fun t => decide (Wild t))).length ≤ 8 ∧
    ∀ before t after, ts = before ++ t :: after → Wild t → ¬ Singular ms before

theorem append_one {xs ys : List α} {x y : α} : xs ++ [x] = ys ++ [y] ↔ xs = ys ∧ x = y := by
  rw [← List.concat_eq_append, ← List.concat_eq_append]; simp

theorem stands_more {ms before t q} : Stands ms (before ++ [t]) q ↔ ∃ p, Stands ms before p ∧ Step ms p t q := by
  constructor
  · intro h
    generalize e : before ++ [t] = ts at h
    cases h with
    | resource _ => simp at e
    | next h s => obtain ⟨rfl, rfl⟩ := append_one.mp e; exact ⟨_, h, s⟩
  · rintro ⟨p, h, s⟩; exact .next h s

theorem singular_more {ms before t} : Singular ms (before ++ [t]) ↔
    ∃ i at_ m, Stands ms before (.message i) ∧ Holds ms i at_ m ∧ Names t m ∧ m.collection = false := by
  constructor
  · rintro ⟨_, _, i, at_, m, e, h⟩
    obtain ⟨rfl, rfl⟩ := append_one.mp e; exact ⟨i, at_, m, h⟩
  · rintro ⟨i, at_, m, h⟩; exact ⟨before, t, i, at_, m, rfl, h⟩

theorem not_singular_nil {ms} : ¬ Singular ms [] := by rintro ⟨_, _, _, _, _, e, _⟩; simp at e

theorem stands_nil {ms q} : Stands ms [] q ↔ ms ≠ [] ∧ q = .message 0 := by
  constructor
  · intro h
    generalize e : ([] : List Str) = ts at h
    cases h with
    | resource h => exact ⟨h, rfl⟩
    | next h s => simp at e
  · rintro ⟨h, rfl⟩; exact .resource h

theorem allowed_nil {ms} : Allowed ms [] := ⟨by simp, by simp⟩

theorem allowed_more {ms before t} : Allowed ms (before ++ [t]) ↔ Allowed ms before ∧
    (Wild t → (before.filter (fun t => decide (Wild t))).length < 8 ∧ ¬ Singular ms before) := by
  have count : ((before ++ [t]).filter (fun t => decide (Wild t))).length =
      (before.filter (fun t => decide (Wild t))).length + if Wild t then 1 else 0 := by
    rw [List.filter_append, List.length_append]; split <;> simp [*]
  constructor
  · rintro ⟨few, below⟩
    rw [count] at few
    refine ⟨⟨by omega, fun b u a e => below b u (a ++ [t]) (by simp [e])⟩, fun w => ⟨?_, below before t [] rfl w⟩⟩
    rw [ite_eq_left w] at few; omega
  · rintro ⟨⟨few, below⟩, last⟩
    refine ⟨?_, fun b u a e w => ?_⟩
    · rw [count]; split
      · have := (last ‹_›).1; omega
      · omega
    · rcases List.eq_nil_or_concat a with rfl | ⟨a, x, rfl⟩
      · obtain ⟨rfl, rfl⟩ := append_one.mp e; exact (last w).2
      · have : before ++ [t] = (b ++ u :: a) ++ [x] := by simpa using e
        exact below b u a (append_one.mp this).1 w

/-- A prefix of an allowed path is allowed. -/
theorem allowed_prefix {ms xs ys} (h : Allowed ms (xs ++ ys)) : Allowed ms xs := by
  refine ⟨?_, fun b t a e => h.2 b t (a ++ ys) (by simp [e])⟩
  have := h.1; rw [List.filter_append, List.length_append] at this; omega

theorem Stood.start {ms} {p : guards.Position} (m : p.messages.val = if ms = [] then [] else [⟨0, by decide⟩])
    (e : p.elements.val = []) (s : p.singular = false) : Stood ms [] p := by
  refine ⟨fun q => ?_, by simp [s, not_singular_nil]⟩
  rw [stands_nil]
  cases q with
  | message i => by_cases h : ms = [] <;> simp [At, m, h, eq_comm]
  | element i => simp [At, e]

theorem Stood.step {sh : descriptor.Shape} {ts t} {p r : guards.Position} (h : Stood sh.messages.val ts p)
    (s : (∀ q, At r q ↔ ∃ p', At p p' ∧ Step sh.messages.val p' t q) ∧
      (r.singular = true ↔ ∃ i at_ m, At p (.message i) ∧ Holds sh.messages.val i at_ m ∧ Names t m ∧ m.collection = false)) :
    Stood sh.messages.val (ts ++ [t]) r := by
  refine ⟨fun q => ?_, ?_⟩
  · rw [s.1, stands_more]; simp only [h.1]
  · rw [s.2, singular_more]; simp only [h.1]

theorem positions_any (sh : descriptor.Shape) (segments : Slice Str) :
    ⦃⌜True⌝⦄ guards.Shape.positions sh segments
    ⦃⇓? r => ⌜match r with
      | some ps => Allowed sh.messages.val segments.val ∧ ps.val.length = segments.val.length + 1 ∧
          ∀ k p, ps.val[k]? = some p → Stood sh.messages.val (segments.val.take k) p
      | none => ¬ Allowed sh.messages.val segments.val⌝⦄ := by
  have one := step_any
  have star : (Array.make (⟨1, by decide⟩ : Std.Usize) [(⟨42, by decide⟩ : Std.U8)]).to_slice.val = [Star] := rfl
  have walk := fun (first : alloc.vec.Vec guards.Position) (h : ∃ p, first.val = [p] ∧ Stood sh.messages.val [] p) => loop_partial
    (body := fun (s : core.slice.iter.Iter Str × alloc.vec.Vec guards.Position × Std.Usize) =>
      guards.Shape.positions_loop.body sh.messages s.1 s.2.1 s.2.2)
    (fun s => ∃ before, segments.val = before ++ s.1.remaining ∧ Allowed sh.messages.val before ∧
      s.2.1.val.length = before.length + 1 ∧ s.2.2.val = (before.filter (fun t => decide (Wild t))).length ∧
      ∀ k p, s.2.1.val[k]? = some p → Stood sh.messages.val (before.take k) p)
    (fun r => match r with
      | some ps => Allowed sh.messages.val segments.val ∧ ps.val.length = segments.val.length + 1 ∧
          ∀ k p, ps.val[k]? = some p → Stood sh.messages.val (segments.val.take k) p
      | none => ¬ Allowed sh.messages.val segments.val)
    (by
      rintro ⟨it, ps, n⟩ ⟨before, split, allowed, long, count, stood⟩
      dsimp only at split allowed long count stood ⊢
      have stop : ∀ t rest, it.remaining = t :: rest → ¬ Allowed sh.messages.val (before ++ [t]) →
          ¬ Allowed sh.messages.val segments.val := fun t rest e no h =>
        no (allowed_prefix (ys := rest) (by rw [split, e] at h; simpa using h))
      have onward : ∀ t rest p (next : guards.Position) (ps' : alloc.vec.Vec guards.Position), it.remaining = t :: rest →
          Allowed sh.messages.val (before ++ [t]) → ps.val[before.length]? = some p →
          (Stood sh.messages.val before p → Stood sh.messages.val (before ++ [t]) next) → ps'.val = ps.val ++ [next] →
          segments.val = (before ++ [t]) ++ rest ∧ Allowed sh.messages.val (before ++ [t]) ∧
          ps'.val.length = (before ++ [t]).length + 1 ∧
          ∀ k p, ps'.val[k]? = some p → Stood sh.messages.val ((before ++ [t]).take k) p := by
        intro t rest p next ps' e ok at_p step grown
        refine ⟨by rw [split, e]; simp, ok, by simp [grown, long], fun k q hq => ?_⟩
        rw [grown] at hq
        by_cases lt : k < ps.val.length
        · rw [List.getElem?_append_left lt] at hq
          have := stood k q hq
          rwa [List.take_append_of_le_length (by omega)]
        · have same : k = ps.val.length := by
            have := (List.getElem?_eq_some_iff.mp hq).1
            simp at this; omega
          subst same
          simp at hq; subst hq
          rw [List.take_of_length_le (by simp [long])]
          exact step (by simpa using stood _ _ at_p)
      unfold guards.Shape.positions_loop.body
      have wild : ∀ t : Str, decide (t = Str.ofBytes [42]) = true ↔ Wild t := fun t => by simp [wild_eq]
      have last : ∀ (i : Std.Usize) p, i.val + 1 = ps.len.val → ps.val[i.val]? = some p → ps.val[before.length]? = some p := by
        intro i p e h
        rw [alloc.vec.Vec.len_val, long] at e
        rwa [show i.val = before.length by omega] at h
      have now := fun p h => by simpa using stood before.length p h
      have more := @allowed_more sh.messages.val before
      have starred : ∀ {t}, Wild t → (before.filter (fun t => decide (Wild t))).length < 8 → ¬ Singular sh.messages.val before →
          Allowed sh.messages.val (before ++ [t]) := fun _ a b => more.mpr ⟨allowed, fun _ => ⟨a, b⟩⟩
      have named : ∀ {t}, ¬ Wild t → Allowed sh.messages.val (before ++ [t]) := fun h => more.mpr ⟨allowed, fun w => (h w).elim⟩
      values [one]
      · have over := finished ‹_› ‹_›
        rw [over, List.append_nil] at split
        exact split ▸ ⟨allowed, long, stood⟩
      all_goals
        have here := last _ _ ‹_› ‹_›
        have stands := now _ here
        have next := advanced ‹_› ‹_›
      · refine stop _ _ next fun ok => (((more.mp ok).2 ((wild _).mp ‹_›)).2 (stands.2.mp ‹_›))
      · refine stop _ _ next fun ok => ?_
        have few := ((more.mp ok).2 ((wild _).mp ‹_›)).1
        have over := (Primitives.uscalar_lt_iff ..).mp (‹_ > (⟨8, _⟩ : Std.Usize)› : (⟨8, _⟩ : Std.Usize) < _)
        have step : (_ : UScalar .Usize).val = n.val + 1 := ‹_›
        rw [step, count] at over
        change 8 < _ at over
        omega
      · have star := (wild _).mp ‹_›
        have step : (_ : UScalar .Usize).val = n.val + 1 := ‹_›
        have few : ¬ _ < _ := fun h => ‹¬ _ > (⟨8, _⟩ : Std.Usize)› ((Primitives.uscalar_lt_iff ..).mpr h)
        rw [step, count] at few
        change ¬ 8 < _ at few
        have ok := starred star (by omega) fun h => ‹¬ guards.Position.singular _ = true› (stands.2.mpr h)
        obtain ⟨a, b, c, d⟩ := onward _ _ _ _ _ next ok here (fun s => s.step ‹_›) ‹_›
        refine ⟨_, a, b, c, ?_, d⟩
        rw [step, count, List.filter_append, List.length_append]; simp [star]
      · have plain := mt (wild _).mpr ‹¬ decide _ = true›
        have ok := named plain
        obtain ⟨a, b, c, d⟩ := onward _ _ _ _ _ next ok here (fun s => s.step ‹_›) ‹_›
        refine ⟨_, a, b, c, ?_, d⟩
        rw [count, List.filter_append, List.length_append]; simp [plain])
    (⟨segments.val⟩, first, ⟨0, by decide⟩)
    (by
      obtain ⟨p, e, g⟩ := h
      refine ⟨[], rfl, allowed_nil, by simp [e], by simp, fun k q hq => ?_⟩
      rw [e] at hq
      cases k <;> simp at hq
      subst hq; exact g)
  unfold guards.Shape.positions guards.Shape.positions_loop
  values [walk]
  · have none := List.isEmpty_iff.mp ‹_›
    exact ⟨_, ‹_›, .start (by rw [ite_eq_left none]; rfl) rfl rfl⟩
  · have some_message : sh.messages.val ≠ [] := fun h => ‹¬ _› (List.isEmpty_iff.mpr h)
    exact ⟨_, ‹_ = (alloc.vec.Vec.new guards.Position).val ++ _›, .start (by rw [ite_eq_right some_message]; assumption) rfl rfl⟩

end AuthzProof.GuardsStand
