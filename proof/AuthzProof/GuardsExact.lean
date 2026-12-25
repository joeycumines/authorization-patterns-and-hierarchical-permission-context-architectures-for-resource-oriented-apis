module
public import AuthzProof.GuardsRun
public import AuthzProof.GuardsScan
public import AuthzProof.GuardsReach

/-! **The guards a write triggers are exactly those on the fields it writes** (§4.5). -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
open scoped Classical

set_option linter.deprecated.syntax false

namespace AuthzProof.GuardsExact
open Triple GuardRules RequestTree GuardsSplit GuardsStand GuardsWrite GuardsBack GuardsRun GuardsScan GuardsReach
open GuardsTotal (Members written_copy)

/-- What one segment writes in one message type. -/
def Stepwise (sh : descriptor.Shape) (clears : Bool) : Prop :=
  ∀ (i : Std.Usize) (t : Str) (after : guards.Position) (w : guards.Written),
    ⦃⌜True⌝⦄ guards.Shape.writes_in sh i t after clears w
    ⦃⇓? r => ⌜(r.1 = true ↔ Back sh.messages.val clears t (At after) (.message i.val)) ∧
      Grew (fun i' j => i' = i.val ∧ ∃ k, Records sh.messages.val clears t (At after) i.val k j)
        (fun j => ∃ k, Empties sh.messages.val clears t i.val k j) w r.2⌝⦄

def Zero (ms : List Members) (i : Nat) : Prop := ms ≠ [] ∧ i = 0

theorem _root_.AuthzProof.GuardsRun.Within.same {p : Prop} {F W G V a b} (h : Within p F W a b) (f : ∀ i j, F i j ↔ G i j) (w : ∀ i, W i ↔ V i) : Within p G V a b := by
  obtain rfl : F = G := funext fun i => funext fun j => propext (f i j)
  obtain rfl : W = V := funext fun i => propext (w i)
  exact h

theorem write_all_any (sh : descriptor.Shape) (w : guards.Written) :
    ⦃⌜True⌝⦄ guards.Shape.write_all sh w ⦃⇓? r => ⌜Grew (fun _ _ => False) (Zero sh.messages.val) w r⌝⦄ := by
  have one := insert_index_any
  unfold guards.Shape.write_all
  values [one]
  · exact .none (fun _ _ => id) (fun _ h => h.1 (List.isEmpty_iff.mp ‹_›)) _
  · have some_message : sh.messages.val ≠ [] := fun h => ‹¬ _› (List.isEmpty_iff.mpr h)
    have put := ‹∀ y : Std.Usize, _›
    refine ⟨fun i j => by simp, fun i => (put i).trans (or_congr_right ⟨fun h => ⟨some_message, by rw [h]⟩, fun h => UScalar.val_inj h.2⟩)⟩

theorem replaces_any (mask : Slice Str) :
    ⦃⌜True⌝⦄ guards.replaces_everything mask ⦃⇓? r => ⌜r = true ↔ ∃ p ∈ mask.val, Wild p⌝⦄ := by
  have star : (Array.make (⟨1, by decide⟩ : Std.Usize) [(⟨42, by decide⟩ : Std.U8)]).to_slice.val = [Star] := rfl
  have walk := loop_partial (body := fun it => guards.replaces_everything_loop.body it)
    (fun it => (∃ p ∈ mask.val, Wild p) ↔ ∃ p ∈ it.remaining, Wild p) (fun r => r = true ↔ ∃ p ∈ mask.val, Wild p)
    (by
      intro it inv
      have wild : ∀ t : Str, decide (t = Str.ofBytes [42]) = true ↔ Wild t := fun t => by simp [wild_eq]
      unfold guards.replaces_everything_loop.body
      values
      · have e := finished ‹_› ‹_›
        rw [e] at inv; simpa using inv
      · have e := advanced ‹_› ‹_›
        rw [e] at inv
        exact iff_of_true trivial (inv.mpr ⟨_, List.mem_cons_self .., (wild _).mp ‹_›⟩)
      · have e := advanced ‹_› ‹_›
        rw [e] at inv
        rw [inv]; simp [mt (wild _).mpr ‹¬ decide _ = true›])
    ⟨mask.val⟩ Iff.rfl
  exact walk

/-! ## Masks -/

/-- The whole messages one mask writes. -/
def Covered (ms : List Members) (mask : List Str) (i : Nat) : Prop :=
  Filled ms true mask i ∨ Zero ms i ∧ ∃ p ∈ mask, Wild p

theorem write_mask_any (wr : descriptor.Writer) (step : Stepwise wr.shape true) (mask : Slice Str) (w : guards.Written) :
    ⦃⌜True⌝⦄ guards.Writer.write_mask wr mask w
    ⦃⇓? r => ⌜(r.1 = true ↔ GoodMask wr.shape.messages.val mask.val) ∧
      Within (r.1 = true) (Fielded wr.shape.messages.val true mask.val) (Covered wr.shape.messages.val mask.val) w r.2⌝⦄ := by
  have one := fun w => write_paths_any _ wr.shape rfl mask true w step
  have two := replaces_any
  have three := write_all_any
  unfold guards.Writer.write_mask
  values [one, two, three]
  · have over := (Primitives.uscalar_lt_iff ..).mp ‹_ > _›
    have over : 1024 < mask.val.length := by simpa +zetaDelta using over
    exact ⟨⟨fun h => (by cases h), fun g => absurd g.1 (by omega)⟩, .none fun h => (by cases h)⟩
  all_goals
    obtain ⟨good, now⟩ := ‹_ ∧ Within ..›
    have fits : mask.val.length ≤ 1024 := by
      have := fun h => ‹¬ _ > _› ((Primitives.uscalar_lt_iff ..).mpr h)
      simpa +zetaDelta using this
    refine ⟨good.trans ⟨fun g => ⟨fits, g⟩, fun g => g.2⟩, ?_⟩
  · have wild := (‹_ = true ↔ ∃ p ∈ mask.val, Wild p›).mp ‹_›
    exact now.trans (.of_grew ‹Grew ..› True) (by simp) (fun i => by rw [Covered, and_iff_left wild]) fun h => ⟨h, trivial⟩
  · have tame := mt (‹_ = true ↔ ∃ p ∈ mask.val, Wild p›).mpr ‹_›
    exact now.same (fun _ _ => Iff.rfl) fun i => by simp only [Covered, tame, and_false, or_false]

def MasksField (ms : List Members) (masks : List (alloc.vec.Vec Str)) (i j : Nat) : Prop := ∃ m ∈ masks, Fielded ms true m.val i j
def MasksWhole (ms : List Members) (masks : List (alloc.vec.Vec Str)) (i : Nat) : Prop := ∃ m ∈ masks, Covered ms m.val i

/-- Reading more masks after those already read, whose effect is recorded from `w` to `w'`. -/
theorem masks_any (wr : descriptor.Writer) (step : Stepwise wr.shape true) (masks : Slice (alloc.vec.Vec Str))
    (before : List (alloc.vec.Vec Str)) (w w' : guards.Written) (valid : Bool)
    (good : valid = true ↔ ∀ m ∈ before, GoodMask wr.shape.messages.val m.val)
    (sofar : Within (valid = true) (MasksField wr.shape.messages.val before) (MasksWhole wr.shape.messages.val before) w w') :
    ⦃⌜True⌝⦄ guards.Writer.select_loop ⟨masks.val⟩ wr w' valid
    ⦃⇓? r => ⌜(r.2 = true ↔ ∀ m ∈ before ++ masks.val, GoodMask wr.shape.messages.val m.val) ∧
      Within (r.2 = true) (MasksField wr.shape.messages.val (before ++ masks.val))
        (MasksWhole wr.shape.messages.val (before ++ masks.val)) w r.1⌝⦄ := by
  have one := write_mask_any wr step
  have walk := loop_partial
    (body := fun (s : core.slice.iter.Iter (alloc.vec.Vec Str) × guards.Written × Bool) => guards.Writer.select_loop.body wr s.1 s.2.1 s.2.2)
    (fun s => ∃ ys, before ++ masks.val = ys ++ s.1.remaining ∧ (s.2.2 = true ↔ ∀ m ∈ ys, GoodMask wr.shape.messages.val m.val) ∧
      Within (s.2.2 = true) (MasksField wr.shape.messages.val ys) (MasksWhole wr.shape.messages.val ys) w s.2.1)
    (fun r => (r.2 = true ↔ ∀ m ∈ before ++ masks.val, GoodMask wr.shape.messages.val m.val) ∧
      Within (r.2 = true) (MasksField wr.shape.messages.val (before ++ masks.val))
        (MasksWhole wr.shape.messages.val (before ++ masks.val)) w r.1)
    (by
      rintro ⟨it, w', valid⟩ ⟨ys, split, good, sofar⟩
      dsimp only at split good sofar ⊢
      have onward : ∀ m rest (ok valid' : Bool) w'', it.remaining = m :: rest → (valid' = true ↔ valid = true ∧ ok = true) →
          (ok = true ↔ GoodMask wr.shape.messages.val m.val) ∧
            Within (ok = true) (Fielded wr.shape.messages.val true m.val) (Covered wr.shape.messages.val m.val) w' w'' →
          ∃ ys, before ++ masks.val = ys ++ rest ∧ (valid' = true ↔ ∀ m ∈ ys, GoodMask wr.shape.messages.val m.val) ∧
            Within (valid' = true) (MasksField wr.shape.messages.val ys) (MasksWhole wr.shape.messages.val ys) w w'' := by
        rintro m rest ok valid' w'' e both ⟨ok_iff, now⟩
        refine ⟨ys ++ [m], by rw [split, e]; simp, ?_, sofar.trans now (fun i j => ?_) (fun i => ?_) both.mp⟩
        · rw [both, good, ok_iff]; simp [or_imp, forall_and]
        · simp [MasksField, or_and_right, exists_or]
        · simp [MasksWhole, or_and_right, exists_or]
      unfold guards.Writer.select_loop.body
      values [one]
      · have over := finished ‹_› ‹_›
        rw [over, List.append_nil] at split
        exact split ▸ ⟨good, sofar⟩
      · have now := ‹_ ∧ Within ..›
        refine onward _ _ _ valid _ (advanced ‹_› ‹_›) ?_ now.1 now.2
        simp [*]
      · have now := ‹_ ∧ Within ..›
        refine onward _ _ _ false _ (advanced ‹_› ‹_›) ?_ now.1 now.2
        simp [*])
    (⟨masks.val⟩, w', valid) ⟨before, rfl, good, sofar⟩
  exact walk

/-- A batch's own mask, read once for all its writes: whether there is one, whether it is well formed and what
    it writes. -/
structure BatchRead (wr : descriptor.Writer) (shared : Option (alloc.vec.Vec Str)) (b : guards.BatchMask) : Prop where
  present : b.present = shared.isSome
  valid : b.valid = true ↔ ∀ m ∈ shared.toList, GoodMask wr.shape.messages.val m.val
  written : Within (b.valid = true) (MasksField wr.shape.messages.val shared.toList)
    (MasksWhole wr.shape.messages.val shared.toList) ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩ b.written

theorem read_batch_mask_any (wr : descriptor.Writer) (step : Stepwise wr.shape true) (shared : Option (alloc.vec.Vec Str)) :
    ⦃⌜True⌝⦄ guards.Writer.read_batch_mask wr shared ⦃⇓? b => ⌜BatchRead wr shared b⌝⦄ := by
  have one := write_mask_any wr step
  unfold guards.Writer.read_batch_mask guards.nothing_written
  cases shared with
  | none =>
    values
    exact ⟨rfl, by simp, .none fun _ => ⟨by simp [MasksField], by simp [MasksWhole]⟩⟩
  | some mask =>
    values [one]
    obtain ⟨good, now⟩ := ‹_ ∧ Within ..›
    exact ⟨rfl, by simpa using good, now.same (by simp [MasksField]) (by simp [MasksWhole])⟩

/-! ## Populated fields -/

section
variable (op : descriptor.Write) (ms : List Members) (populated : Option (alloc.vec.Vec Str))
def PopulatedField (i j : Nat) : Prop := ∃ ps, populated = some ps ∧ Fielded ms (decide (op ≠ .Create)) ps.val i j
def PopulatedWhole (i : Nat) : Prop := ∃ ps, populated = some ps ∧ Filled ms (decide (op ≠ .Create)) ps.val i
def Known : Prop := ∃ ps, populated = some ps ∧ ps.val.length ≤ 10000 ∧ ∀ p ∈ ps.val, Valid ms p
end

/-- What a request's populated fields record. An unknown population writes everything. -/
def Populated (op : descriptor.Write) (ms : List Members) (populated : Option (alloc.vec.Vec Str)) (a b : guards.Written) : Prop :=
  (Known ms populated ∧ Within True (PopulatedField op ms populated) (PopulatedWhole op ms populated) a b) ∨
  (¬ Known ms populated ∧ (ms ≠ [] → ⟨0, by decide⟩ ∈ b.whole.val) ∧
    Within False (PopulatedField op ms populated) (fun i => PopulatedWhole op ms populated i ∨ Zero ms i) a b)

theorem Populated.unknown {op ms populated a b c} {p : Prop} (no : ¬ Known ms populated)
    (now : Within p (PopulatedField op ms populated) (PopulatedWhole op ms populated) a b)
    (all : Grew (fun _ _ => False) (Zero ms) b c) : Populated op ms populated a c :=
  .inr ⟨no, fun h => (all.whole _).mpr (.inr ⟨h, rfl⟩),
    now.trans (.of_grew all True) (by simp) (fun _ => Iff.rfl) fun h => h.elim⟩

theorem write_population_any (wr : descriptor.Writer) (step : ∀ clears, Stepwise wr.shape clears) (populated : Option (alloc.vec.Vec Str))
    (w : guards.Written) :
    ⦃⌜True⌝⦄ guards.Writer.write_population wr populated w
    ⦃⇓? r => ⌜Populated wr.operation wr.shape.messages.val populated w r⌝⦄ := by
  have one := fun ps clears w => write_paths_any _ wr.shape rfl ps clears w (step clears)
  have three := write_all_any
  have field : ∀ ps i j, PopulatedField wr.operation wr.shape.messages.val (some ps) i j ↔
      Fielded wr.shape.messages.val (decide (wr.operation ≠ .Create)) ps.val i j := fun ps i j => by simp [PopulatedField]
  have whole : ∀ ps i, PopulatedWhole wr.operation wr.shape.messages.val (some ps) i ↔
      Filled wr.shape.messages.val (decide (wr.operation ≠ .Create)) ps.val i := fun ps i => by simp [PopulatedWhole]
  have nothing : ∀ r, Grew (fun _ _ => False) (Zero wr.shape.messages.val) w r → Populated wr.operation wr.shape.messages.val none w r :=
    fun r g => .unknown (p := True) (by simp [Known]) (.none (by simp [PopulatedField, PopulatedWhole])) g
  have many : ∀ (ps : alloc.vec.Vec Str) r, ¬ ps.val.length ≤ 10000 → Grew (fun _ _ => False) (Zero wr.shape.messages.val) w r →
      Populated wr.operation wr.shape.messages.val (some ps) w r :=
    fun ps r over g => .unknown (p := False) (by simp [Known, over]) (.none False.elim) g
  have bad : ∀ (ps : alloc.vec.Vec Str) (b : Bool) w' r, ¬ b = true → (b = true ↔ ∀ p ∈ ps.val, Valid wr.shape.messages.val p) →
      Within (b = true) (Fielded wr.shape.messages.val (decide (wr.operation ≠ .Create)) ps.val)
        (Filled wr.shape.messages.val (decide (wr.operation ≠ .Create)) ps.val) w w' →
      Grew (fun _ _ => False) (Zero wr.shape.messages.val) w' r → Populated wr.operation wr.shape.messages.val (some ps) w r := by
    intro ps b w' r no good now g
    refine .unknown ?_ (now.same (fun i j => (field ps i j).symm) fun i => (whole ps i).symm) g
    rintro ⟨_, e, _, all⟩; cases e; exact no (good.mpr all)
  have fine : ∀ (ps : alloc.vec.Vec Str) (b : Bool) w', b = true → ps.val.length ≤ 10000 → (b = true ↔ ∀ p ∈ ps.val, Valid wr.shape.messages.val p) →
      Within (b = true) (Fielded wr.shape.messages.val (decide (wr.operation ≠ .Create)) ps.val)
        (Filled wr.shape.messages.val (decide (wr.operation ≠ .Create)) ps.val) w w' →
      Populated wr.operation wr.shape.messages.val (some ps) w w' := by
    intro ps b w' yes few good now
    subst yes
    obtain ⟨G, V, g, g1, g2, g3⟩ := now
    exact .inl ⟨⟨ps, rfl, few, good.mp rfl⟩, Within.same ⟨G, V, g, g1, g2, fun _ => g3 rfl⟩ (fun i j => (field ps i j).symm) fun i => (whole ps i).symm⟩
  have few : ∀ (ps : alloc.vec.Vec Str), ps.len ≤ (⟨10000, by decide⟩ : Std.Usize) ↔ ps.val.length ≤ 10000 := fun ps => by
    rw [Primitives.uscalar_le_iff]; simp
  clear field whole
  unfold guards.Writer.write_population
  cases op : wr.operation <;>
  · simp only [op, ne_eq, reduceCtorEq, not_true, not_false_eq_true, decide_true, decide_false] at nothing many bad fine
    values [one, three]
    · exact nothing _
    · have now := ‹_ ∧ Within ..›
      exact fine _ _ _ ‹_ = true› ((few _).mp ‹_›) now.1 now.2
    · have now := ‹_ ∧ Within ..›
      exact bad _ _ _ _ ‹¬ _ = true› now.1 now.2
    · exact many _ _ (mt (few _).mpr ‹_›)

/-! ## What is written in the end -/

section
variable (op : descriptor.Write) (ms : List Members) (s : Asked)

def CountedField (i j : Nat) : Prop :=
  ∃ p clears ts, Counts op s p clears ∧ Path p.bytes.val ts ∧ (Named ms clears ts i j ∨ Cleared ms clears ts i j)
def CountedWhole (i : Nat) : Prop := ∃ p clears ts, Counts op s p clears ∧ Path p.bytes.val ts ∧ Fills ms clears ts i

/-- Either everything is written and recorded from the resource down, or just what the paths that count write is. -/
inductive Outcome (w : guards.Written) : Prop
  | everything : Everything op ms s → (ms ≠ [] → ⟨0, by decide⟩ ∈ w.whole.val) →
      (∀ i j : Std.Usize, (i, j) ∈ w.fields.val → Reach ms i.val) → (∀ i ∈ w.whole.val, Reach ms i.val) → Outcome w
  | counted : ¬ Everything op ms s → (∀ i j : Std.Usize, (i, j) ∈ w.fields.val ↔ CountedField op ms s i.val j.val) →
      (∀ i : Std.Usize, i ∈ w.whole.val ↔ CountedWhole op ms s i.val) → Outcome w
end

theorem reach_usize {ms i} (h : Reach ms i) : ∃ x : Std.Usize, x.val = i := by
  cases h with
  | resource => exact ⟨⟨0, by decide⟩, rfl⟩
  | inner => exact ⟨_, rfl⟩

theorem Outcome.whole {op ms s w} (h : Outcome op ms s w) (some_message : ms ≠ []) {i : Nat} :
    Whole op ms s i ↔ Under ms (fun n => ∃ x ∈ w.whole.val, x.val = n) i := by
  cases h with
  | everything all zero _ whole =>
    rw [whole_everything all some_message]
    constructor
    · intro h
      induction h with
      | resource some_message => exact .top ⟨_, zero some_message, rfl⟩
      | inner _ held child ih => exact .child ih held child rfl
    · intro h
      induction h with
      | top h => obtain ⟨x, hx, rfl⟩ := h; exact whole x hx
      | child _ held child e ih => exact e ▸ ih.inner held child
  | counted not_all _ whole =>
    constructor
    · intro h
      induction h with
      | everything h => exact (not_all h).elim
      | filled a b c =>
        obtain ⟨x, rfl⟩ := reach_usize (fills_reach c)
        exact .top ⟨x, (whole x).mpr ⟨_, _, _, a, b, c⟩, rfl⟩
      | inner _ held child ih => exact .child ih held child rfl
    · intro h
      induction h with
      | top h =>
        obtain ⟨x, hx, rfl⟩ := h
        obtain ⟨_, _, _, a, b, c⟩ := (whole x).mp hx
        exact .filled a b c
      | child _ held child e ih => exact e ▸ .inner ih held child

theorem Outcome.right {op ms s w} (h : Outcome op ms s w) {i j : Std.Usize} {m} (held : Holds ms i.val j.val m) :
    Written op ms s i.val j.val ↔ Under ms (fun n => ∃ x ∈ w.whole.val, x.val = n) i.val ∨ (i, j) ∈ w.fields.val := by
  have whole := h.whole (holds_some held) (i := i.val)
  cases h with
  | everything all zero fields _ =>
    rw [← whole, written_everything all held, whole_everything all (holds_some held)]
    exact ⟨.inl, fun h => h.elim id (fields i j)⟩
  | counted not_all fields _ =>
    rw [fields, ← whole]; exact Iff.rfl

/-! ## Nothing recorded lies outside the resource -/

theorem fielded_reach {ms clears ps i j} (h : Fielded ms clears ps i j) : Reach ms i := by
  obtain ⟨_, _, _, _, h | h⟩ := h
  · exact named_reach h
  · exact cleared_reach h
theorem filled_reach {ms clears ps i} (h : Filled ms clears ps i) : Reach ms i := by
  obtain ⟨_, _, _, _, h⟩ := h; exact fills_reach h
theorem zero_reach {ms i} (h : Zero ms i) : Reach ms i := h.2 ▸ .resource h.1
theorem masks_field_reach {ms masks i j} (h : MasksField ms masks i j) : Reach ms i := by
  obtain ⟨_, _, h⟩ := h; exact fielded_reach h
theorem masks_whole_reach {ms masks i} (h : MasksWhole ms masks i) : Reach ms i := by
  obtain ⟨_, _, h | h⟩ := h
  · exact filled_reach h
  · exact zero_reach h.1
theorem populated_field_reach {op ms ps i j} (h : PopulatedField op ms ps i j) : Reach ms i := by
  obtain ⟨_, _, h⟩ := h; exact fielded_reach h
theorem populated_whole_reach {op ms ps i} (h : PopulatedWhole op ms ps i) : Reach ms i := by
  obtain ⟨_, _, h⟩ := h; exact filled_reach h

/-- Everything recorded lies in the resource. -/
def Sound (ms : List Members) (w : guards.Written) : Prop :=
  (∀ i j : Std.Usize, (i, j) ∈ w.fields.val → Reach ms i.val) ∧ ∀ i ∈ w.whole.val, Reach ms i.val

theorem Sound.within {ms p F W a b} (h : Sound ms a) (g : Within p F W a b) (f : ∀ i j, F i j → Reach ms i) (w : ∀ i, W i → Reach ms i) :
    Sound ms b := by
  obtain ⟨G, V, g, g1, g2, _⟩ := g
  exact ⟨fun i j x => ((g.fields i j).mp x).elim (h.1 i j) fun x => f _ _ (g1 _ _ x),
    fun i x => ((g.whole i).mp x).elim (h.2 i) fun x => w _ (g2 _ x)⟩
theorem Sound.all {ms a b} (h : Sound ms a) (g : Grew (fun _ _ => False) (Zero ms) a b) : Sound ms b :=
  h.within (.of_grew g True) (fun _ _ => False.elim) fun _ => zero_reach
theorem Sound.populated {op ms ps a b} (h : Sound ms a) (g : Populated op ms ps a b) : Sound ms b := by
  rcases g with ⟨_, g⟩ | ⟨_, _, g⟩
  · exact h.within g (fun _ _ => populated_field_reach) fun _ => populated_whole_reach
  · exact h.within g (fun _ _ => populated_field_reach) fun _ h => h.elim populated_whole_reach zero_reach

theorem zero_all {ms : List Members} {a b} (g : Grew (fun _ _ => False) (Zero ms) a b) : ms ≠ [] → (⟨0, by decide⟩ : Std.Usize) ∈ b.whole.val :=
  fun h => (g.whole _).mpr (.inr ⟨h, rfl⟩)

theorem nothing_sound {ms} : Sound ms ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩ := ⟨by simp, by simp⟩

/-- From nothing, what is recorded in full is all there is. -/
theorem from_nothing {F W w} (h : Within True F W ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩ w) :
    (∀ i j : Std.Usize, (i, j) ∈ w.fields.val ↔ F i.val j.val) ∧ ∀ i : Std.Usize, i ∈ w.whole.val ↔ W i.val := by
  obtain ⟨G, V, g, g1, g2, g3⟩ := h
  obtain ⟨f, w⟩ := g3 trivial
  exact ⟨fun i j => by rw [g.fields]; simpa using ⟨g1 _ _, f _ _⟩, fun i => by rw [g.whole]; simpa using ⟨g2 _, w _⟩⟩

/-! ## Choosing the guards -/

section
variable {op : descriptor.Write} {ms : List Members} {s : Asked} {w : guards.Written}

theorem known_iff : Known ms s.populated ↔ KnownPopulation ms s := Iff.rfl

/-- Everything is written once the resource itself is recorded as whole. -/
theorem Outcome.all (all : Everything op ms s) (zero : ms ≠ [] → ⟨0, by decide⟩ ∈ w.whole.val) (sound : Sound ms w) : Outcome op ms s w :=
  .everything all zero sound.1 sound.2

theorem counts_create {p clears} : Counts .Create s p clears ↔ clears = false ∧ ∃ ps, s.populated = some ps ∧ p ∈ ps.val := by
  simp [Counts, Populates]

/-- A Create records what its populated fields write; its masks count only when malformed. -/
theorem outcome_create (good : ∀ m ∈ s.masks, GoodMask ms m.val)
    (h : Populated .Create ms s.populated ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩ w) : Outcome .Create ms s w := by
  have sound := nothing_sound.populated h
  rcases h with ⟨known, h⟩ | ⟨unknown, zero, _⟩
  · obtain ⟨fields, whole⟩ := from_nothing h
    refine .counted ?_ (fun i j => (fields i j).trans ?_) fun i => (whole i).trans ?_
    · rintro (⟨m, hm, bad⟩ | ⟨no, _⟩ | ⟨no, _⟩ | ⟨_, no⟩)
      · exact bad (good m hm)
      · exact no rfl
      · cases no
      · exact no known
    · simp only [PopulatedField, Fielded, CountedField, counts_create, ne_eq, not_true, decide_false]
      constructor
      · rintro ⟨ps, e, p, hp, ts, x⟩; exact ⟨p, _, ts, ⟨rfl, ps, e, hp⟩, x⟩
      · rintro ⟨p, _, ts, ⟨rfl, ps, e, hp⟩, x⟩; exact ⟨ps, e, p, hp, ts, x⟩
    · simp only [PopulatedWhole, Filled, CountedWhole, counts_create, ne_eq, not_true, decide_false]
      constructor
      · rintro ⟨ps, e, p, hp, ts, x⟩; exact ⟨p, _, ts, ⟨rfl, ps, e, hp⟩, x⟩
      · rintro ⟨p, _, ts, ⟨rfl, ps, e, hp⟩, x⟩; exact ⟨ps, e, p, hp, ts, x⟩
  · exact .all (.inr (.inr (.inr ⟨.inl rfl, unknown⟩))) zero sound

theorem counts_change {p clears} (changes : op ≠ .Create) : Counts op s p clears ↔ clears = true ∧
    ((∃ m ∈ s.masks, p ∈ m.val) ∨ Populates op s ∧ ∃ ps, s.populated = some ps ∧ p ∈ ps.val) := by
  simp only [Counts, ne_eq, changes, not_false_eq_true, true_and, decide_true]
  constructor
  · rintro (⟨a, b⟩ | ⟨a, b, c⟩)
    · exact ⟨a, .inl b⟩
    · exact ⟨b, .inr ⟨a, c⟩⟩
  · rintro ⟨a, b | ⟨b, c⟩⟩
    · exact .inl ⟨a, b⟩
    · exact .inr ⟨b, a, c⟩

/-- An Update or Replace records what its masks write, and beside them what its populated fields write when they count. -/
theorem outcome_change (changes : op ≠ .Create) (some_mask : op = .Replace → s.masks ≠ [])
    (good : ∀ m ∈ s.masks, GoodMask ms m.val) (known : Populates op s → KnownPopulation ms s)
    (h : Within True (fun i j => MasksField ms s.masks i j ∨ Populates op s ∧ PopulatedField op ms s.populated i j)
      (fun i => MasksWhole ms s.masks i ∨ Populates op s ∧ PopulatedWhole op ms s.populated i)
      ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩ w) : Outcome op ms s w := by
  have sound := nothing_sound.within h
    (fun _ _ h => h.elim masks_field_reach fun h => populated_field_reach h.2)
    (fun _ h => h.elim masks_whole_reach fun h => populated_whole_reach h.2)
  obtain ⟨fields, whole⟩ := from_nothing h
  by_cases wild : ∃ m ∈ s.masks, ∃ p ∈ m.val, Wild p
  · refine .all (.inr (.inl ⟨changes, wild⟩)) (fun some_message => ?_) sound
    obtain ⟨m, hm, w⟩ := wild
    exact (whole _).mpr (.inl ⟨m, hm, .inr ⟨⟨some_message, rfl⟩, w⟩⟩)
  have clears : decide (op ≠ .Create) = true := by simp [changes]
  refine .counted ?_ (fun i j => (fields i j).trans ?_) fun i => (whole i).trans ?_
  · rintro (⟨m, hm, bad⟩ | ⟨_, w⟩ | ⟨r, none⟩ | ⟨p, no⟩)
    · exact bad (good m hm)
    · exact wild w
    · exact some_mask r none
    · exact no (known p)
  · simp only [MasksField, PopulatedField, Fielded, CountedField, counts_change changes, clears]
    constructor
    · rintro (⟨m, hm, p, hp, ts, x⟩ | ⟨pop, ps, e, p, hp, ts, x⟩)
      · exact ⟨p, _, ts, ⟨rfl, .inl ⟨m, hm, hp⟩⟩, x⟩
      · exact ⟨p, _, ts, ⟨rfl, .inr ⟨pop, ps, e, hp⟩⟩, x⟩
    · rintro ⟨p, _, ts, ⟨rfl, ⟨m, hm, hp⟩ | ⟨pop, ps, e, hp⟩⟩, x⟩
      · exact .inl ⟨m, hm, p, hp, ts, x⟩
      · exact .inr ⟨pop, ps, e, p, hp, ts, x⟩
  · simp only [MasksWhole, Covered, PopulatedWhole, Filled, CountedWhole, counts_change changes, clears]
    constructor
    · rintro (⟨m, hm, ⟨p, hp, ts, x⟩ | ⟨_, w⟩⟩ | ⟨pop, ps, e, p, hp, ts, x⟩)
      · exact ⟨p, _, ts, ⟨rfl, .inl ⟨m, hm, hp⟩⟩, x⟩
      · exact (wild ⟨m, hm, w⟩).elim
      · exact ⟨p, _, ts, ⟨rfl, .inr ⟨pop, ps, e, hp⟩⟩, x⟩
    · rintro ⟨p, _, ts, ⟨rfl, ⟨m, hm, hp⟩ | ⟨pop, ps, e, hp⟩⟩, x⟩
      · exact .inl ⟨m, hm, .inl ⟨p, hp, ts, x⟩⟩
      · exact .inr ⟨pop, ps, e, p, hp, ts, x⟩

theorem masks_sound {p : Prop} (h : Within p (MasksField ms s.masks) (MasksWhole ms s.masks) ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩ w) :
    Sound ms w := nothing_sound.within h (fun _ _ => masks_field_reach) fun _ => masks_whole_reach

theorem outcome_masks (changes : op ≠ .Create) (some_mask : op = .Replace → s.masks ≠ []) (alone : ¬ Populates op s)
    (good : ∀ m ∈ s.masks, GoodMask ms m.val)
    (h : Within True (MasksField ms s.masks) (MasksWhole ms s.masks) ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩ w) : Outcome op ms s w :=
  outcome_change changes some_mask good (fun h => (alone h).elim) (h.same (by simp [alone]) (by simp [alone]))

theorem outcome_both (changes : op ≠ .Create) (populates : Populates op s) (some_mask : op = .Replace → s.masks ≠ [])
    (good : ∀ m ∈ s.masks, GoodMask ms m.val) {w'}
    (h : Within True (MasksField ms s.masks) (MasksWhole ms s.masks) ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩ w')
    (g : Populated op ms s.populated w' w) : Outcome op ms s w := by
  rcases g with ⟨known, g⟩ | ⟨unknown, zero, g⟩
  · exact outcome_change changes some_mask good (fun _ => known) (h.trans g (by simp [populates]) (by simp [populates]) fun _ => ⟨trivial, trivial⟩)
  · refine .all (.inr (.inr (.inr ⟨populates, unknown⟩))) zero ?_
    exact (nothing_sound.within h (fun _ _ => masks_field_reach) fun _ => masks_whole_reach).populated (.inr ⟨unknown, zero, g⟩)

/-- A malformed mask, like a Replace without one, writes everything. -/
theorem outcome_all {a} (all : Everything op ms s) (sound : Sound ms a) (g : Grew (fun _ _ => False) (Zero ms) a w) : Outcome op ms s w :=
  .all all (zero_all g) (sound.all g)
end

theorem _root_.AuthzProof.GuardsRun.Within.all {p : Prop} {F W a b} (h : Within p F W a b) (yes : p) : Within True F W a b := by
  obtain ⟨G, V, g, g1, g2, g3⟩ := h; exact ⟨G, V, g, g1, g2, fun _ => g3 yes⟩

/-- What `triggered` reads is exactly what is written. -/
def Settled (wr : descriptor.Writer) (s : Asked) (w : guards.Written) : Prop :=
  ∀ (i j : Std.Usize), (∃ m, Holds wr.shape.messages.val i.val j.val m) →
    (Written wr.operation wr.shape.messages.val s i.val j.val ↔ i ∈ w.whole.val ∨ (i, j) ∈ w.fields.val)

theorem select_any (wr : descriptor.Writer) (step : ∀ clears, Stepwise wr.shape clears)
    (shared : Option (alloc.vec.Vec Str)) (s : guards.Selection) {b : guards.BatchMask} (read : BatchRead wr shared b) :
    ⦃⌜True⌝⦄ guards.Writer.select wr s b ⦃⇓? r => ⌜Triggered wr (s.asked shared) r⌝⦄ := by
  let a := s.asked shared
  have one := masks_any wr (step true) s.masks shared.toList _ b.written b.valid read.valid read.written
  have two := fun op ps w => write_population_any ⟨op, wr.body, wr.binding, wr.shape, wr.upsert_declared⟩ step ps w
  have three := write_all_any wr.shape
  have four : ∀ w, ⦃⌜True⌝⦄ guards.Shape.close wr.shape w
      ⦃⇓? r => ⌜Outcome wr.operation wr.shape.messages.val a w → Settled wr a r⌝⦄ := fun w =>
    partial_iff.mpr fun _ r e o i j ⟨_, held⟩ => by
      have closed := partial_iff.mp (close_any wr.shape w) trivial r e
      rw [o.right held, closed.1, closed.2]
  have five : ∀ w, ⦃⌜True⌝⦄ guards.Shape.triggered wr.shape w (alloc.vec.Vec.new _)
      ⦃⇓? r => ⌜Settled wr a w → Scanned (Written wr.operation wr.shape.messages.val a)
        (writable wr.shape.messages.val) r.2 r.1⌝⦄ := fun w =>
    partial_iff.mpr fun _ r e settled => partial_iff.mp (triggered_any wr.shape w _ settled) trivial r e
  have finish : ∀ (valid : Bool) w w' (gs : GuardVec) (fs : FieldVec),
      (valid = true ↔ ∀ m ∈ a.masks, GoodMask wr.shape.messages.val m.val) →
      Outcome wr.operation wr.shape.messages.val a w → (Outcome wr.operation wr.shape.messages.val a w → Settled wr a w') →
      (Settled wr a w' → Scanned (Written wr.operation wr.shape.messages.val a) (writable wr.shape.messages.val) fs gs) →
      Triggered wr a ⟨gs, fs, !valid⟩ := by
    intro valid w w' gs fs good o x y
    have scan := y (x o)
    refine ⟨scan.guards, scan.fields, ?_⟩
    have bad : (!valid) = true ↔ ¬ valid = true := by cases valid <;> simp
    rw [bad, good]; simp
  have every : ∀ {valid : Bool}, ¬ valid = true → (valid = true ↔ ∀ m ∈ a.masks, GoodMask wr.shape.messages.val m.val) →
      Everything wr.operation wr.shape.messages.val a := by
    intro valid no good
    rw [good] at no
    exact .inl (by simpa using no)
  have masked : a.masks = [] ↔ b.present = false ∧ s.masks.val.isEmpty = true := by
    change shared.toList ++ s.masks.val = [] ↔ _
    rw [read.present, List.append_eq_nil_iff, List.isEmpty_iff]
    cases shared <;> simp
  have alone : ∀ op, op ≠ descriptor.Write.Create → a.masks ≠ [] → ¬ s.upsert = true → ¬ Populates op a := by
    rintro op no some_mask plain (h | ⟨h, _⟩ | ⟨_, h⟩)
    · exact no h
    · exact some_mask h
    · exact plain h
  unfold guards.Writer.select guards.nothing_written
  simp only [written_copy, bind_ok, alloc.vec.Vec.deref_eq]
  have empties : s.masks.is_empty = .ok s.masks.val.isEmpty := by
    rw [alloc.vec.Vec.is_empty, alloc.vec.Vec.len_val]; cases s.masks.val <;> rfl
  have shapes : (b.present = true ∧ ¬ a.masks = []) ∨
      (b.present = false ∧ s.masks.val.isEmpty = true ∧ a.masks = []) ∨
      (b.present = false ∧ s.masks.val.isEmpty = false ∧ ¬ a.masks = []) := by
    rw [masked]; cases b.present <;> cases s.masks.val.isEmpty <;> simp
  rcases shapes with ⟨here, blank⟩ | ⟨here, none_, blank⟩ | ⟨here, none_, blank⟩ <;>
    simp only [*, ite_true, ite_false, Bool.false_eq_true, Bool.not_true, Bool.not_false, bind_ok] <;>
    clear masked empties <;> cases op : wr.operation
  all_goals
    simp only [op] at finish every four five
    values [one, two, three, four, five]
    all_goals
      have marked : (_ ↔ ∀ m ∈ a.masks, GoodMask wr.shape.messages.val m.val) ∧
          Within _ (MasksField wr.shape.messages.val a.masks) (MasksWhole wr.shape.messages.val a.masks) _ _ := ‹_ ∧ Within ..›
      refine finish _ _ _ _ _ marked.1 ?_ ‹Outcome .. → _› ‹Settled .. → _›
      first
      | exact absurd (marked.1.mpr (by simp [blank])) ‹_›
      | exact outcome_create (marked.1.mp ‹_›) ‹Populated ..›
      | exact outcome_all (every ‹_› marked.1) (nothing_sound.populated ‹Populated ..›) ‹Grew ..›
      | exact outcome_all (every ‹_› marked.1) ((masks_sound marked.2).populated ‹Populated ..›) ‹Grew ..›
      | exact outcome_all (every ‹_› marked.1) (masks_sound marked.2) ‹Grew ..›
      | exact outcome_both (by simp) (.inr (.inl ⟨by simpa using blank, by simp⟩)) (by simp) (marked.1.mp ‹_›) (marked.2.all ‹_›) ‹Populated ..›
      | exact outcome_both (by simp) (.inr (.inr ⟨by simpa using blank, (‹s.upsert = true› :)⟩)) (fun _ => by simpa using blank) (marked.1.mp ‹_›) (marked.2.all ‹_›) ‹Populated ..›
      | exact outcome_masks (by simp) (fun _ => by simpa using blank) (alone _ (by simp) (by simpa using blank) ‹_›) (marked.1.mp ‹_›) (marked.2.all ‹_›)
      | exact outcome_all (.inr (.inr (.inl ⟨rfl, by simpa using blank⟩))) (masks_sound marked.2) ‹Grew ..›

/-- **Exactness.** A write over a grounded shape triggers the guards on the fields it writes, and no others. A
    batch's own mask counts for each of its writes. -/
theorem select_exact (wr : descriptor.Writer) (step : ∀ clears, Stepwise wr.shape clears)
    (shared : Option (alloc.vec.Vec Str)) (s : guards.Selection)
    (good : GuardsTotal.Grounded wr.shape.messages.val) (short : ∀ m ∈ shared, GuardsTotal.Short m.val)
    (fits : GuardsTotal.Fitting s) :
    ∃ b r, guards.Writer.read_batch_mask wr shared = .ok b ∧ guards.Writer.select wr s b = .ok r ∧
      Triggered wr (s.asked shared) r := by
  obtain ⟨b, call, marked⟩ := total_iff.mp (GuardsTotal.read_batch_mask_spec wr shared) ⟨good, short⟩
  have read := partial_iff.mp (read_batch_mask_any wr (step true) shared) trivial b call
  obtain ⟨r, e, _⟩ := total_iff.mp (GuardsTotal.select_spec wr s b) ⟨good, fits, marked⟩
  exact ⟨b, r, call, e, partial_iff.mp (select_any wr step shared s read) trivial r e⟩

end AuthzProof.GuardsExact
