module
public import AuthzProof.GatewayPath

/-! The grammar of a route template (`google/api/http.proto`):

    Template = "/" Segments [ Verb ]
    Segments = Segment { "/" Segment }
    Variable = "{" FieldPath [ "=" Segments ] "}"
    Verb     = ":" LITERAL

    A slash inside braces belongs to the variable. -/
@[expose] public section
open Aeneas.Bounded authz Std.Do request.gateway
set_option linter.deprecated.syntax false
set_option autoImplicit false
namespace AuthzProof.Transcoding
open SchemaRules Grants Triple

variable {α β : Type}

def opening : Std.U8 := ⟨123, by decide⟩
def closing : Std.U8 := ⟨125, by decide⟩
def colon : Std.U8 := ⟨58, by decide⟩
def noName : Str := Str.ofBytes []

/-- A variable without `=` is one segment. -/
def Bound : Option (List Std.U8) → List Part → Prop
  | none, ps => ps = [.Single]
  | some raw, ps => Spec raw ps

inductive FieldText (raw : List Std.U8) (f : PathField) : Prop
  | plain {p} : PartText raw p → f.name = noName → f.path.val = [p] → FieldText raw f
  | capture {inside name spec} : raw = opening :: (inside ++ [closing]) → Cut inside equals name spec → Dotted name →
      f.name.bytes.val = name → Utf8Valid name → Bound spec f.path.val → FieldText raw f

/-! ## Uniqueness, and what a field text cannot contain -/

theorem lined_unique {Q : Bool → List Std.U8 → α → Prop} (one : ∀ {l x a b}, Q l x a → Q l x b → a = b) {xs as bs} (h : Lined Q xs as) (g : Lined Q xs bs) : as = bs := by
  induction h generalizing bs with
  | nil => cases g; rfl
  | cons p _ ih => cases g with | cons q g => rw [one p q, ih g]

theorem Spec.unique {raw a b} (h : Spec raw a) (g : Spec raw b) : a = b := lined_unique (fun p q => p.1.unique q.1) h g
theorem Bound.unique {raw a b} (h : Bound raw a) (g : Bound raw b) : a = b := by
  cases raw with
  | none => exact h.trans g.symm
  | some => exact Spec.unique h g

/-- A piece between separators has no brace and no slash. -/
def Flat (raw : List Std.U8) : Prop := opening ∉ raw ∧ closing ∉ raw

theorem PartText.flat {raw p} (h : PartText raw p) : Flat raw ∧ slash ∉ raw := by
  cases h with
  | rest => exact ⟨by unfold Flat; decide, by decide⟩
  | single => exact ⟨by unfold Flat; decide, by decide⟩
  | literal l s =>
    refine ⟨⟨fun m => (l.2 _ m).1 rfl, fun m => (l.2 _ m).2.1 rfl⟩, fun m => ?_⟩
    have d := s.decoded
    -- A slash is no hexadecimal digit, so it is never part of an escape.
    have stays : ∀ {raw out}, Decoded false raw out → slash ∈ raw → slash ∈ out := by
      intro raw out d
      induction d with
      | nil => simp
      | @escape x y v a b rest out p q _ _ ih =>
        intro m
        simp only [List.mem_cons] at m
        rcases m with m | m | m | m
        · cases m
        · rw [← m] at p; simp [JsonRules.Hex, slash] at p
        · rw [← m] at q; simp [JsonRules.Hex, slash] at q
        · exact List.mem_cons.mpr (.inr (ih m))
      | plus q => cases q
      | plain _ _ _ ih =>
        intro m
        rcases List.mem_cons.mp m with m | m
        · rw [m]; simp
        · exact List.mem_cons.mpr (.inr (ih m))
    have m := stays d m
    rcases s.plain with h | h
    · exact (h.2.2.2.2 _ m).2.1 rfl
    · rw [h] at m; revert m; decide

private theorem joined_flat {c : Std.U8} (sep : Std.U8) (ne : c ≠ sep) {raw : List Std.U8} (h : ∀ part ∈ raw.splitOn sep, c ∉ part) : c ∉ raw := by
  have joined : [sep].intercalate (raw.splitOn sep) = raw := List.intercalate_splitOn _
  rw [← joined]
  generalize raw.splitOn sep = xs at h
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simpa using h
    | cons y ys =>
      rw [List.intercalate_cons_cons]
      simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨⟨h x (by simp), ne⟩, ih fun p m => h p (by simp [List.mem_cons] at m ⊢; exact .inr m)⟩

theorem lined_mem {Q : Bool → List Std.U8 → α → Prop} {xs as} (h : Lined Q xs as) : ∀ x ∈ xs, ∃ l a, Q l x a := by
  induction h with
  | nil => simp
  | cons q _ ih =>
    intro x m
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_, _, q⟩
    · exact ih x m

theorem Spec.flat {raw ps} (h : Spec raw ps) : Flat raw :=
  ⟨joined_flat slash (by decide) fun p m => by obtain ⟨_, _, q⟩ := lined_mem h p m; exact q.1.flat.1.1,
   joined_flat slash (by decide) fun p m => by obtain ⟨_, _, q⟩ := lined_mem h p m; exact q.1.flat.1.2⟩

theorem Dotted.plain {bs} (h : Dotted bs) (b) (m : b ∈ bs) : BodyChar true b ∨ b = period := by
  by_cases e : b = period
  · exact .inr e
  refine .inl (Classical.byContradiction fun no => ?_)
  refine joined_flat period e (fun part inside m => no ?_) m
  have c := h part inside
  cases part with
  | nil => simp at m
  | cons x xs =>
    rcases List.mem_cons.mp m with rfl | m
    · exact .inl c.1
    · exact c.2 _ m

theorem Dotted.text {bs} (h : Dotted bs) : Utf8Valid bs := .of_ascii fun b m => by
  rcases h.plain b m with c | c
  · unfold BodyChar Lower Upper Digit at c; omega
  · rw [c]; decide

theorem Dotted.flat {bs} (h : Dotted bs) : Flat bs := by
  constructor <;> intro m <;> rcases h.plain _ m with c | c <;> first | (revert c; decide) | (simp [BodyChar, Lower, Upper, Digit, opening, closing] at c)

theorem Dotted.nonempty {bs} (h : Dotted bs) : bs ≠ [] := fun e => by
  have := h [] (by rw [e, List.splitOn_nil]; simp)
  exact this

private theorem inside_flat {inside name spec ps} (c : Cut inside equals name spec) (d : Dotted name) (b : Bound spec ps) : Flat inside := by
  cases spec with
  | none => rw [c.1]; exact d.flat
  | some back =>
    have f := d.flat; have g := Spec.flat b
    rw [c.1]
    constructor
    · simp only [List.mem_append, List.mem_cons, not_or]; exact ⟨f.1, by decide, g.1⟩
    · simp only [List.mem_append, List.mem_cons, not_or]; exact ⟨f.2, by decide, g.2⟩

theorem FieldText.unique {raw f g} (h : FieldText raw f) (k : FieldText raw g) : f = g := by
  have ext : ∀ {f g : PathField}, f.name.bytes.val = g.name.bytes.val → f.path.val = g.path.val → f = g := by
    rintro ⟨a, b⟩ ⟨c, d⟩ x y; cases NameParse.str_ext x; cases Slice.val_inj y; rfl
  cases h with
  | plain p n a =>
    cases k with
    | plain q m b => cases p.unique q; exact ext (by rw [n, m]) (a.trans b.symm)
    | capture e => exact (p.flat.1.1 (by rw [e]; simp)).elim
  | capture e c d n _ b =>
    cases k with
    | plain q => exact (q.flat.1.1 (by rw [e]; simp)).elim
    | capture e' c' d' n' _ b' =>
      have := e.symm.trans e'
      simp only [List.cons.injEq, true_and, List.append_cancel_right_eq] at this
      subst this
      obtain ⟨rfl, rfl⟩ := c.unique c'
      exact ext (n.trans n'.symm) (b.unique b')

/-! ## One field -/

private theorem one_part {p : Part} : ∃ v, alloc.vec.Vec.push (alloc.vec.Vec.new Part) p = .ok v ∧ v.val = [p] :=
  ⟨_, alloc.vec.Vec.push_of_lt _ _ (by change 0 + 1 < _; decide), rfl⟩

theorem field_finds (stem : Slice Std.U8) (start i : Std.Usize) (le : start.val ≤ i.val) (inside : i.val ≤ stem.val.length) (live : Live stem.val) :
    Finds (parse_gateway_template_part stem start i) (FieldText (piece stem.val start.val i.val)) := by
  unfold parse_gateway_template_part
  by_cases same : i = start
  · rw [ite_eq_left same]
    have none_ : piece stem.val start.val i.val = [] := by simp [piece, same]
    rw [none_]
    refine .none fun f h => ?_
    cases h with
    | plain p => cases p with | literal l => exact l.1 rfl
    | capture e => cases e
  rw [ite_eq_right same]
  have ne : i.val ≠ start.val := fun h => same (UScalar.val_inj h)
  obtain ⟨_, tail, n, chunk, _, r₁, r₂, r₃, whole⟩ := piece_cut le inside
  have live' : Live chunk.val := by unfold Live at live ⊢; rw [whole]; exact Nat.le_trans piece_length live
  have size : chunk.val.length = i.val - start.val := by rw [whole, piece, List.length_take, List.length_drop]; omega
  simp only [r₁, r₂, r₃, bind_ok]
  rw [← whole]
  cases shape : chunk.val with
  | nil => rw [shape] at size; simp at size; omega
  | cons b bs =>
  have at_ : Slice.index_usize chunk (⟨0, by decide⟩ : Std.Usize) = .ok b := Slice.index_usize_eq_ok_iff.mpr (List.getElem?_eq_some_iff.mp (by rw [shape]; rfl))
  rw [at_, bind_ok]
  by_cases open_ : b = (⟨123, by decide⟩ : Std.U8)
  case neg =>
    rw [ite_eq_right open_]
    have found := part_finds chunk live'
    rw [shape] at found
    refine (Finds.step (Q := fun (p : Part) (f : PathField) => f.name = noName ∧ f.path.val = [p]) found rfl fun p _ => ?_).same fun f => ?_
    · obtain ⟨v, r, e⟩ := one_part (p := p)
      simp only [r, bind_ok]
      refine .some fun f => ⟨fun ⟨a, c⟩ => ?_, fun h => h ▸ ⟨rfl, e⟩⟩
      obtain ⟨m, q⟩ := f
      cases a; cases Slice.val_inj (c.trans e.symm); rfl
    · constructor
      · intro h
        cases h with
        | plain p n e => exact ⟨_, p, n, e⟩
        | capture e => exact (open_ (List.cons.inj e).1).elim
      · rintro ⟨p, h, n, e⟩; exact .plain h n e
  rw [ite_eq_left open_]
  have startsOpen {f} (h : FieldText (b :: bs) f) : ∃ inside name spec, bs = inside ++ [closing] ∧ Cut inside equals name spec ∧ Dotted name ∧
      f.name.bytes.val = name ∧ Bound spec f.path.val := by
    cases h with
    | plain p => exact (p.flat.1.1 (by rw [open_]; simp [opening])).elim
    | capture e c d n _ s => exact ⟨_, _, _, (List.cons.inj e).2, c, d, n, s⟩
  have len : chunk.len.val = bs.length + 1 := by rw [Slice.len_val, shape]; rfl
  by_cases short : bs = []
  · rw [ite_eq_left (show chunk.len < (⟨2, by decide⟩ : Std.Usize) by change chunk.len.val < 2; rw [len, short]; decide)]
    refine .none fun f h => ?_
    obtain ⟨inside, _, _, e, _⟩ := startsOpen h
    rw [short] at e; simp at e
  have pos : 0 < bs.length := List.length_pos_iff.mpr short
  rw [ite_eq_right (show ¬ chunk.len < (⟨2, by decide⟩ : Std.Usize) by change ¬ chunk.len.val < 2; rw [len]; omega)]
  have fits : bs.length + 1 < UScalarTy.Usize.size := by rw [← len]; exact chunk.len.bound
  let lastAt : Std.Usize := ⟨bs.length, by omega⟩
  let width : Std.Usize := ⟨bs.length - 1, by omega⟩
  have m₁ : chunk.len - (⟨1, by decide⟩ : Std.Usize) = Result.ok lastAt := UScalar.sub_eq_ok_iff.mpr (by rw [len])
  have m₂ : chunk.len - (⟨2, by decide⟩ : Std.Usize) = Result.ok width := UScalar.sub_eq_ok_iff.mpr (by rw [len]; dsimp [width]; omega)
  obtain ⟨init, c, tailShape⟩ : ∃ init c, bs = init ++ [c] := ⟨bs.dropLast, bs.getLast short, (List.dropLast_concat_getLast short).symm⟩
  have at_last : Slice.index_usize chunk lastAt = .ok c := Slice.index_usize_eq_ok_iff.mpr (List.getElem?_eq_some_iff.mp (by
    rw [shape, tailShape]; dsimp [lastAt]; rw [tailShape]; simp))
  simp only [m₁, bind_ok, at_last]
  by_cases close : c = (⟨125, by decide⟩ : Std.U8)
  case neg =>
    rw [ite_eq_left (by simpa using close)]
    refine .none fun f h => ?_
    obtain ⟨inside, _, _, e, _⟩ := startsOpen h
    rw [tailShape] at e
    exact close (by have := (List.append_inj' e rfl).2; simpa [closing] using this)
  rw [ite_eq_right (by simp [close])]
  obtain ⟨_, innerTail, s₁, _, h₁⟩ := split_bytes chunk ⟨1, by decide⟩ (by rw [shape]; simp)
  have innerIs : innerTail.val = bs := by rw [h₁, shape]; rfl
  obtain ⟨inner, _, s₂, h₂, _⟩ := split_bytes innerTail width (by rw [innerIs]; dsimp [width]; omega)
  have innerShape : inner.val = init := by
    rw [h₂, innerIs, tailShape]; dsimp [width]; rw [tailShape]; simp
  obtain ⟨j, s₃, first⟩ := find_byte_first inner equals
  obtain ⟨nameBytes, rest, s₄, h₄, h₅⟩ := split_bytes inner j first.1
  have cut := first.cut
  have s₃' : find_byte inner (⟨61, by decide⟩ : Std.U8) = .ok j := s₃
  have innerShort : inner.val.length ≤ chunk.val.length := by rw [innerShape, shape, tailShape]; simp; omega
  have liveInner : Live inner.val := Nat.le_trans innerShort live'
  have liveName : Live nameBytes.val := by unfold Live at liveInner ⊢; rw [h₄]; simp only [List.length_take]; omega
  simp only [s₁, m₂, s₂, s₃', s₄, bind_ok]
  obtain ⟨on, rn, ln⟩ := text_finds nameBytes liveName
  obtain ⟨bn, rd, ld⟩ := dotted nameBytes liveName.room
  have opened {f} (h : FieldText (b :: bs) f) : Dotted nameBytes.val ∧ f.name.bytes.val = nameBytes.val ∧
      Bound (if j.val < inner.val.length then some (inner.val.drop (j.val + 1)) else none) f.path.val := by
    obtain ⟨inside, name, spec, e, c', d, n, s⟩ := startsOpen h
    rw [tailShape] at e
    have : init = inside := (List.append_inj' e rfl).1
    rw [← this, ← innerShape] at c'
    obtain ⟨x, y⟩ := cut.unique c'
    exact ⟨by rw [h₄, x]; exact d, by rw [h₄, x]; exact n, by rw [y]; exact s⟩
  rw [rn, bind_ok]
  cases on with
  | none =>
    refine .none fun f h => ?_
    cases (ln ⟨nameBytes⟩).mpr ⟨(opened h).1.text, rfl⟩
  | some name =>
  have named := (ln name).mp rfl
  simp only [rd, bind_ok]
  cases bn with
  | false => exact .none fun f h => by cases ld.mpr (opened h).1
  | true =>
  have good := ld.mp rfl
  have full : name.bytes.val ≠ [] := by rw [named.2]; exact good.nonempty
  rw [ite_eq_left rfl, textIsEmpty, bind_ok, ite_eq_right (by simpa using full), Primitives.slice_is_empty_exact, bind_ok]
  have build {f} (n : f.name.bytes.val = nameBytes.val) (s : Bound (if j.val < inner.val.length then some (inner.val.drop (j.val + 1)) else none) f.path.val) :
      FieldText (b :: bs) f := by
    refine .capture (inside := init) (by rw [open_, tailShape, close]; rfl) (by rw [← innerShape]; exact cut) (h₄ ▸ good) (by rw [n, h₄]) (by rw [← h₄]; exact named.1) s
  by_cases more : j.val < inner.val.length
  · rw [ite_eq_right (by simp [h₅]; omega)]
    obtain ⟨_, specBytes, s₆, _, h₆⟩ := split_bytes rest ⟨1, by decide⟩ (by rw [h₅, List.length_drop]; change 1 ≤ _; omega)
    have specIs : specBytes.val = inner.val.drop (j.val + 1) := by rw [h₆, h₅, List.drop_drop]
    have liveSpec : Live specBytes.val := by unfold Live at liveInner ⊢; rw [specIs, List.length_drop]; omega
    simp only [s₆, bind_ok]
    refine (Finds.step (spec_finds specBytes liveSpec) rfl (Q := fun (v : alloc.vec.Vec Part) (f : PathField) => f = ⟨name, v⟩) fun v _ => .some fun f => Iff.rfl).same fun f => ⟨fun h => ?_, ?_⟩
    · obtain ⟨_, n, s⟩ := opened h
      rw [ite_eq_left more] at s
      refine ⟨f.path, specIs ▸ s, ?_⟩
      obtain ⟨m, q⟩ := f
      cases NameParse.str_ext (n.trans named.2.symm); rfl
    · rintro ⟨v, s, rfl⟩
      exact build named.2 (by rw [ite_eq_left more, ← specIs]; exact s)
  · rw [ite_eq_left (by simp [h₅]; omega)]
    obtain ⟨v, r, e⟩ := one_part (p := .Single)
    simp only [r, bind_ok]
    refine .some fun f => ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨_, n, s⟩ := opened h
      rw [ite_eq_right more] at s
      obtain ⟨m, q⟩ := f
      cases NameParse.str_ext (n.trans named.2.symm)
      cases Slice.val_inj (Eq.trans s e.symm); rfl
    · rw [h]; exact build named.2 (by rw [ite_eq_right more]; exact e)

/-! ## All fields -/

/-- How a left-to-right scan cuts a stem. Inside braces a slash is text. -/
inductive Stem : Bool → List Std.U8 → List Std.U8 → List (List Std.U8) → Prop
  | last {cur} : Stem false cur [] [cur]
  | cut {cur rest ps} : Stem false [] rest ps → Stem false cur (slash :: rest) (cur :: ps)
  | opens {cur rest ps} : Stem true (cur ++ [opening]) rest ps → Stem false cur (opening :: rest) ps
  | closes {cur rest ps} : Stem false (cur ++ [closing]) rest ps → Stem true cur (closing :: rest) ps
  | text {inner cur b rest ps} : b ≠ opening → b ≠ closing → (inner = true ∨ b ≠ slash) → Stem inner (cur ++ [b]) rest ps → Stem inner cur (b :: rest) ps

/-- The fields of a stem, one for each piece between slashes. -/
def Stemmed (raw : List Std.U8) (fs : List PathField) : Prop :=
  ∃ ps, ps ≠ [] ∧ raw = [slash].intercalate ps ∧ List.Forall₂ FieldText ps fs

theorem Stem.joined {o cur rest ps} (h : Stem o cur rest ps) : ps ≠ [] ∧ [slash].intercalate ps = cur ++ rest := by
  induction h with
  | last => simp
  | @cut cur rest ps _ ih =>
    refine ⟨by simp, ?_⟩
    obtain ⟨some_, e⟩ := ih
    cases ps with
    | nil => exact (some_ rfl).elim
    | cons y ys => rw [List.intercalate_cons_cons, e]; simp
  | opens _ ih => exact ⟨ih.1, by rw [ih.2]; simp⟩
  | closes _ ih => exact ⟨ih.1, by rw [ih.2]; simp⟩
  | text _ _ _ _ ih => exact ⟨ih.1, by rw [ih.2]; simp⟩

private theorem run_flat {o} : ∀ {xs cur rest ps}, Flat xs → (o = true ∨ slash ∉ xs) → Stem o (cur ++ xs) rest ps → Stem o cur (xs ++ rest) ps := by
  intro xs
  induction xs with
  | nil => intro cur rest ps _ _ h; simpa using h
  | cons b xs ih =>
    intro cur rest ps flat plain h
    simp only [Flat, List.mem_cons, not_or] at flat plain
    refine .text (Ne.symm flat.1.1) (Ne.symm flat.2.1) (plain.imp id fun p => Ne.symm p.1) ?_
    exact ih ⟨flat.1.2, flat.2.2⟩ (plain.imp id fun p => p.2) (by simpa using h)

theorem FieldText.scanned {raw f} (h : FieldText raw f) {rest ps} (k : Stem false raw rest ps) : Stem false [] (raw ++ rest) ps := by
  cases h with
  | plain p => exact run_flat p.flat.1 (.inr p.flat.2) k
  | @capture inside name spec e c d _ _ s =>
    subst e
    rw [show opening :: (inside ++ [closing]) ++ rest = opening :: (inside ++ (closing :: rest)) by simp]
    exact .opens (run_flat (inside_flat c d s) (.inl rfl) (.closes (by simpa using k)))

theorem stem_iff {raw fs} : (∃ ps, Stem false [] raw ps ∧ List.Forall₂ FieldText ps fs) ↔ Stemmed raw fs := by
  constructor
  · rintro ⟨ps, h, f⟩; exact ⟨ps, h.joined.1, h.joined.2.symm, f⟩
  · rintro ⟨ps, some_, rfl, f⟩
    refine ⟨ps, ?_, f⟩
    induction f with
    | nil => exact (some_ rfl).elim
    | @cons p g ps gs one rest ih =>
      cases ps with
      | nil => simpa using one.scanned (rest := []) .last
      | cons q qs =>
        rw [List.intercalate_cons_cons, List.append_assoc]
        exact one.scanned (.cut (ih (by simp)))

abbrev Fields := alloc.vec.Vec PathField
abbrev StemState := Fields × Std.Usize × Std.Usize × Std.Usize
def nest (o : Bool) : Std.Usize := if o then ⟨1, by decide⟩ else ⟨0, by decide⟩

set_option maxHeartbeats 2000000 in
private theorem stem_run (raw : Slice Std.U8) (live : Live raw.val) : ∀ (rest cur : List Std.U8) (o : Bool) (fields : Fields) (start i : Std.Usize) (fuel : Nat),
    raw.val.drop start.val = cur ++ rest → start.val ≤ raw.val.length → i.val = start.val + cur.length → fields.val.length ≤ start.val → rest.length + 1 < fuel →
    Finds (iterate (fun s : StemState => parse_gateway_fields_loop.body raw s.1 s.2.1 s.2.2.1 s.2.2.2) fuel (fields, nest o, start, i))
      (fun v => ∃ ps fs, Stem o cur rest ps ∧ List.Forall₂ FieldText ps fs ∧ v.val = fields.val ++ fs) := by
  have wide := live.room
  intro rest
  induction rest with
  | nil =>
    intro cur o fields start i fuel eq le at_ few room
    have len := congrArg List.length eq
    simp only [List.length_drop, List.append_nil] at len
    have last : i = raw.len := UScalar.val_inj (by rw [Slice.len_val]; omega)
    have inside : i ≤ raw.len := by change i.val ≤ raw.len.val; rw [last]; omega
    have stop : ¬ i < raw.len := by rw [last]; exact Nat.lt_irrefl _
    let j : Std.Usize := ⟨i.val + 1, by rw [last, Slice.len_val]; omega⟩
    have after : ¬ j ≤ raw.len := by change ¬ j.val ≤ raw.len.val; rw [← last]; dsimp [j]; omega
    have whole : piece raw.val start.val i.val = cur := by
      rw [piece, eq, List.append_nil, List.take_of_length_le (by omega)]
    have fits : fields.val.length + 1 < UScalarTy.Usize.size := by omega
    have found := field_finds raw start i (by omega) (by rw [last, Slice.len_val]; omega) live
    rw [whole] at found
    have only {f g} := @Finds.unique _ _ _ f g found
    obtain ⟨p, run, law⟩ := found
    match fuel, room with
    | n + 2, _ =>
    cases p with
    | none =>
      rw [iterate_done (y := none) (by simp only [parse_gateway_fields_loop.body, inside, ite_true, ite_eq_left last, run, bind_ok])]
      refine .none fun v ⟨ps, fs, st, fw, _⟩ => ?_
      cases st with | last => cases fw with | cons a _ => cases (law _).mpr a
    | some f =>
      have good := (law f).mp rfl
      have size : (fields.val ++ [f]).length < UScalarTy.Usize.size := by simpa using fits
      have step : parse_gateway_fields_loop.body raw fields (nest o) start i = .ok (.cont (⟨fields.val ++ [f], by simpa using fits⟩, nest o, j, j)) := by
        simp only [parse_gateway_fields_loop.body, inside, ite_true, ite_eq_left last, run, bind_ok, alloc.vec.Vec.push_of_lt fields f fits, advance_known i j rfl, stop, ite_false]
      rw [iterate_step step]
      cases o with
      | true =>
        rw [iterate_done (y := none) (by simp only [parse_gateway_fields_loop.body, after, ite_false]; rfl)]
        exact .none fun v ⟨ps, fs, st, _⟩ => by cases st
      | false =>
        rw [iterate_done (y := some ⟨fields.val ++ [f], size⟩) (by simp only [parse_gateway_fields_loop.body, after, ite_false]; try rfl)]
        refine .some fun v => ⟨fun ⟨ps, fs, st, fw, e⟩ => ?_, fun h => ⟨[cur], [f], .last, .cons good .nil, by rw [h]⟩⟩
        cases st with | last => cases fw with | cons a b => cases b; cases only a good; exact Slice.val_inj e
  | cons b rest ih =>
    intro cur o fields start i fuel eq le at_ few room
    simp only [List.length_cons] at room
    have len := congrArg List.length eq
    simp only [List.length_drop, List.length_append, List.length_cons] at len
    have lt : i.val < raw.val.length := by omega
    have here : raw.val[i.val] = b := by
      have : (raw.val.drop start.val)[cur.length]? = some b := by rw [eq]; simp
      rw [List.getElem?_drop, ← at_, List.getElem?_eq_getElem lt] at this
      exact Option.some.inj this
    have read : Slice.index_usize raw i = .ok b := by rw [Slice.index_usize_of_lt _ _ lt, here]
    have inside : i ≤ raw.len := by change i.val ≤ raw.len.val; rw [Slice.len_val]; omega
    have more : i < raw.len := ShapeBound.below.mpr lt
    have mid : ¬ i = raw.len := fun h => by have := congrArg UScalar.val h; rw [Slice.len_val] at this; omega
    let j : Std.Usize := ⟨i.val + 1, by omega⟩
    match fuel, room with
    | n + 1, room =>
    have deeper : (⟨0, by decide⟩ : Std.Usize) + (⟨1, by decide⟩ : Std.Usize) = Result.ok (⟨1, by decide⟩ : Std.Usize) := rfl
    have deepest : (⟨1, by decide⟩ : Std.Usize) + (⟨1, by decide⟩ : Std.Usize) = Result.ok (⟨2, by decide⟩ : Std.Usize) := rfl
    have back : (⟨1, by decide⟩ : Std.Usize) - (⟨1, by decide⟩ : Std.Usize) = Result.ok (⟨0, by decide⟩ : Std.Usize) := rfl
    have go (o' : Bool) (step : parse_gateway_fields_loop.body raw fields (nest o) start i = .ok (.cont (fields, nest o', start, j))) :
        Finds (iterate (fun s : StemState => parse_gateway_fields_loop.body raw s.1 s.2.1 s.2.2.1 s.2.2.2) (n + 1) (fields, nest o, start, i))
          (fun v => ∃ ps fs, Stem o' (cur ++ [b]) rest ps ∧ List.Forall₂ FieldText ps fs ∧ v.val = fields.val ++ fs) := by
      rw [iterate_step step]
      exact ih (cur ++ [b]) o' fields start j n (by simpa using eq) le (by simp [j, at_]; omega) few (by omega)
    by_cases isOpen : b = opening
    · subst isOpen
      have ns : ¬ opening = (⟨47, by decide⟩ : Std.U8) := by decide
      have yes : opening = (⟨123, by decide⟩ : Std.U8) := rfl
      cases o with
      | false =>
        refine (go true ?_).same fun v => exists_congr fun ps => exists_congr fun fs => and_congr_left fun _ => ⟨fun h => ?_, .opens⟩
        · simp only [parse_gateway_fields_loop.body, inside, ite_true, ite_eq_right mid, read, bind_ok, ite_eq_right ns, more, ite_eq_left yes, nest, Bool.false_eq_true, ite_false, deeper, advance_known i j rfl]
          rfl
        · cases h with
          | opens h => exact h
          | text no => exact (no rfl).elim
      | true =>
        rw [iterate_done (y := none) (by
          simp only [parse_gateway_fields_loop.body, inside, ite_true, ite_eq_right mid, read, bind_ok, ite_eq_right ns, more, ite_eq_left yes, nest, deepest]
          rfl)]
        exact .none fun v ⟨ps, fs, st, _⟩ => by cases st with | text no => exact no rfl
    by_cases isClose : b = closing
    · subst isClose
      have ns : ¬ closing = (⟨47, by decide⟩ : Std.U8) := by decide
      have no₁ : ¬ closing = (⟨123, by decide⟩ : Std.U8) := by decide
      have yes : closing = (⟨125, by decide⟩ : Std.U8) := rfl
      cases o with
      | false =>
        rw [iterate_done (y := none) (by
          simp only [parse_gateway_fields_loop.body, inside, ite_true, ite_eq_right mid, read, bind_ok, ite_eq_right ns, more, ite_eq_right no₁, ite_eq_left yes, nest, Bool.false_eq_true, ite_false])]
        exact .none fun v ⟨ps, fs, st, _⟩ => by cases st with | text _ no => exact no rfl
      | true =>
        refine (go false ?_).same fun v => exists_congr fun ps => exists_congr fun fs => and_congr_left fun _ => ⟨fun h => ?_, .closes⟩
        · simp only [parse_gateway_fields_loop.body, inside, ite_true, ite_eq_right mid, read, bind_ok, ite_eq_right ns, more, ite_eq_right no₁, ite_eq_left yes, nest, back, advance_known i j rfl]
          rfl
        · cases h with
          | closes h => exact h
          | text _ no => exact (no rfl).elim
    have no₁ : ¬ b = (⟨123, by decide⟩ : Std.U8) := isOpen
    have no₂ : ¬ b = (⟨125, by decide⟩ : Std.U8) := isClose
    by_cases sep : b = slash ∧ o = false
    case neg =>
      have plain : o = true ∨ b ≠ slash := by
        cases o with
        | true => exact .inl rfl
        | false => exact .inr fun h => sep ⟨h, rfl⟩
      refine (go o ?_).same fun v => exists_congr fun ps => exists_congr fun fs => and_congr_left fun _ => ⟨fun h => ?_, .text isOpen isClose plain⟩
      · by_cases s : b = (⟨47, by decide⟩ : Std.U8)
        · have : o = true := plain.resolve_right fun h => h s
          subst this
          simp only [parse_gateway_fields_loop.body, inside, ite_true, ite_eq_right mid, read, bind_ok, ite_eq_left s, more, ite_eq_right no₁, ite_eq_right no₂, nest, advance_known i j rfl]
          rfl
        · simp only [parse_gateway_fields_loop.body, inside, ite_true, ite_eq_right mid, read, bind_ok, ite_eq_right s, more, ite_eq_right no₁, ite_eq_right no₂, advance_known i j rfl]
      · cases h with
        | cut => exact (sep ⟨rfl, rfl⟩).elim
        | opens => exact (isOpen rfl).elim
        | closes => exact (isClose rfl).elim
        | text _ _ _ h => exact h
    obtain ⟨rfl, rfl⟩ := sep
    have s : slash = (⟨47, by decide⟩ : Std.U8) := rfl
    have whole : piece raw.val start.val i.val = cur := by
      rw [piece, eq, show i.val - start.val = cur.length by omega, List.take_left]
    have fits : fields.val.length + 1 < UScalarTy.Usize.size := by omega
    have found := field_finds raw start i (by omega) (by omega) live
    rw [whole] at found
    have only {f g} := @Finds.unique _ _ _ f g found
    obtain ⟨p, run, law⟩ := found
    cases p with
    | none =>
      rw [iterate_done (y := none) (by
        simp only [parse_gateway_fields_loop.body, inside, ite_true, ite_eq_right mid, read, bind_ok, ite_eq_left s, nest, Bool.false_eq_true, ite_false, run])]
      refine .none fun v ⟨ps, fs, st, fw, _⟩ => ?_
      cases st with
      | cut => cases fw with | cons a _ => cases (law _).mpr a
      | text _ _ no => exact no.elim (fun h => by cases h) fun h => h rfl
    | some f =>
      have good := (law f).mp rfl
      have step : parse_gateway_fields_loop.body raw fields (nest false) start i = .ok (.cont (⟨fields.val ++ [f], by simpa using fits⟩, nest false, j, j)) := by
        simp only [parse_gateway_fields_loop.body, inside, ite_true, ite_eq_right mid, read, bind_ok, ite_eq_left s, nest, Bool.false_eq_true, ite_false, run,
          alloc.vec.Vec.push_of_lt fields f fits, advance_known i j rfl, more, ite_eq_right no₁, ite_eq_right no₂]
      rw [iterate_step step]
      refine (ih [] false _ j j n ?_ (by dsimp [j]; omega) rfl (by simp [j]; omega) (by omega)).same fun v => ⟨fun ⟨ps, fs, st, fw, e⟩ => ?_, fun ⟨ps, fs, st, fw, e⟩ => ⟨cur :: ps, f :: fs, .cut st, .cons good fw, by rw [e]; simp⟩⟩
      · have : j.val = start.val + (cur.length + 1) := by dsimp [j]; omega
        rw [this, ← List.drop_drop, eq, ← List.drop_drop, List.drop_append_length]; rfl
      · cases st with
        | cut st => cases fw with | cons a fw => cases only a good; exact ⟨_, _, st, fw, by rw [e]; simp⟩
        | text _ _ no => exact (no.elim (fun h => by cases h) fun h => h rfl).elim

theorem fields_finds (raw : Slice Std.U8) (live : Live raw.val) : Finds (parse_gateway_fields raw) (fun v => Stemmed raw.val v.val) := by
  refine (stem_run raw live raw.val [] false (alloc.vec.Vec.new _) ⟨0, by decide⟩ ⟨0, by decide⟩ _ rfl (Nat.zero_le _) rfl (Nat.le_refl _) (by
    have := live.room; simp only [LoopBound.steps]; omega)).same fun v => ?_
  rw [← stem_iff]
  exact ⟨fun ⟨ps, h, f⟩ => ⟨ps, _, h, f, rfl⟩, fun ⟨ps, fs, h, f, e⟩ => ⟨ps, h, by rw [show v.val = fs from e]; exact f⟩⟩

/-! ## The whole template -/

/-- A verb begins with a letter and has letters and digits. -/
def VerbText : Option (List Std.U8) → Option Str → Prop
  | none, s => s = none
  | some raw, s => raw ≠ [] ∧ Suffix raw ∧ ∃ t : Str, s = some t ∧ t.bytes.val = raw

/-- `fields` and `suffix` are what a template declares. -/
structure Template (raw : List Std.U8) (fields : List PathField) (suffix : Option Str) : Prop where
  reads : ∃ stem verb, (∃ rest, raw = slash :: rest ∧ Cut rest colon stem verb) ∧ Stemmed stem fields ∧ VerbText verb suffix

theorem suffix_text {raw : List Std.U8} (h : Suffix raw) : Utf8Valid raw := .of_ascii fun b m => by
  cases raw with
  | nil => cases m
  | cons x xs =>
    have : AlphaNum b := by
      rcases List.mem_cons.mp m with rfl | m
      · exact .inl h.1
      · exact h.2 b m
    unfold AlphaNum Letter Lower Upper Digit at this; omega

theorem template_finds (template : Str) (live : Live template.bytes.val) :
    Finds (template_parts template) (fun p => Template template.bytes.val p.1.val p.2) := by
  rw [template_parts, core.str.Str.as_bytes, bind_ok, Primitives.slice_is_empty_exact, bind_ok]
  cases shape : template.bytes.val with
  | nil =>
    rw [ite_eq_left (by simp)]
    exact .none fun p ⟨_, _, ⟨_, e, _⟩, _⟩ => by cases e
  | cons b bs =>
  rw [ite_eq_right (by simp)]
  have at_ : Slice.index_usize template.bytes (⟨0, by decide⟩ : Std.Usize) = .ok b := Slice.index_usize_eq_ok_iff.mpr (List.getElem?_eq_some_iff.mp (by rw [shape]; rfl))
  rw [at_, bind_ok]
  by_cases lead : b = (⟨47, by decide⟩ : Std.U8)
  case neg =>
    rw [ite_eq_left (by simpa using lead)]
    exact .none fun p ⟨_, _, ⟨_, e, _⟩, _⟩ => lead (List.cons.inj e).1
  rw [ite_eq_right (by simp [lead])]
  obtain ⟨_, rest, r₁, _, h₁⟩ := split_bytes template.bytes ⟨1, by decide⟩ (by rw [shape]; simp)
  have restIs : rest.val = bs := by rw [h₁, shape]; rfl
  have liveRest : Live rest.val := by unfold Live at live ⊢; rw [shape] at live; rw [restIs]; simp at live; omega
  obtain ⟨j, r₂, first⟩ := find_byte_first rest colon
  have r₂' : find_byte rest (⟨58, by decide⟩ : Std.U8) = .ok j := r₂
  have cut := first.cut
  have opened {fields suffix} (h : Template (b :: bs) fields suffix) : Stemmed (rest.val.take j.val) fields ∧
      VerbText (if j.val < rest.val.length then some (rest.val.drop (j.val + 1)) else none) suffix := by
    obtain ⟨stem, verb, ⟨rest', e, c⟩, st, v⟩ := h
    have : bs = rest' := (List.cons.inj e).2
    rw [← this, ← restIs] at c
    obtain ⟨x, y⟩ := cut.unique c
    exact ⟨x ▸ st, y ▸ v⟩
  have build {fields suffix} (st : Stemmed (rest.val.take j.val) fields)
      (v : VerbText (if j.val < rest.val.length then some (rest.val.drop (j.val + 1)) else none) suffix) : Template (b :: bs) fields suffix :=
    ⟨_, _, ⟨bs, by rw [lead]; rfl, by rw [← restIs]; exact cut⟩, st, v⟩
  simp only [r₁, r₂', bind_ok]
  by_cases more : j.val < rest.val.length
  · rw [ite_eq_left (show j < rest.len from ShapeBound.below.mpr more)]
    rw [ite_eq_left more] at opened build
    obtain ⟨stem, tailColon, r₃, h₃, h₄⟩ := split_bytes rest j (by omega)
    obtain ⟨_, verb, r₄, _, h₅⟩ := split_bytes tailColon ⟨1, by decide⟩ (by rw [h₄, List.length_drop]; change 1 ≤ _; omega)
    have verbIs : verb.val = rest.val.drop (j.val + 1) := by rw [h₅, h₄, List.drop_drop]
    have liveStem : Live stem.val := by unfold Live at liveRest ⊢; rw [h₃]; simp only [List.length_take]; omega
    have liveVerb : verb.val.length ≤ Capacity.isizeMax := by unfold Live at liveRest; rw [verbIs, List.length_drop]; omega
    simp only [r₃, r₄, bind_ok, Primitives.slice_is_empty_exact]
    rw [← verbIs] at opened build
    by_cases bare : verb.val = []
    · rw [ite_eq_left (decide_eq_true bare)]
      exact .none fun p h => (opened h).2.1 bare
    rw [ite_eq_right (by simp [bare])]
    obtain ⟨c, r₅, l₅⟩ := suffix verb
    rw [r₅, bind_ok]
    cases c with
    | false => rw [ite_eq_right (by simp)]; exact .none fun p h => by cases l₅.mpr (opened h).2.2.1
    | true =>
    have good := l₅.mp rfl
    obtain ⟨o, r₆, l₆⟩ := text_finds verb liveVerb
    cases o with
    | none => cases (l₆ ⟨verb⟩).mpr ⟨suffix_text good, rfl⟩
    | some t =>
    have named := (l₆ t).mp rfl
    simp only [ite_true, r₆, bind_ok]
    refine (Finds.step (fields_finds stem liveStem) rfl (Q := fun (v : Fields) (p : Fields × Option Str) => p = (v, some t)) fun v _ => .some fun p => Iff.rfl).same fun p => ⟨fun h => ?_, ?_⟩
    · obtain ⟨st, _, _, t', e, same⟩ := opened h
      refine ⟨p.1, h₃ ▸ st, Prod.ext rfl ?_⟩
      rw [e, NameParse.str_ext (same.trans named.2.symm)]
    · rintro ⟨v, st, rfl⟩
      exact build (h₃ ▸ st) ⟨bare, good, t, rfl, named.2⟩
  · rw [ite_eq_right (show ¬ j < rest.len from mt ShapeBound.below.mp more)]
    rw [ite_eq_right more, List.take_of_length_le (by omega)] at opened build
    refine (Finds.step (fields_finds rest liveRest) rfl (Q := fun (v : Fields) (p : Fields × Option Str) => p = (v, none)) fun v _ => .some fun p => Iff.rfl).same fun p => ⟨fun h => ?_, ?_⟩
    · exact ⟨p.1, (opened h).1, Prod.ext rfl (opened h).2⟩
    · rintro ⟨v, st, rfl⟩
      exact build st rfl

#print axioms field_finds
#print axioms template_finds
end AuthzProof.Transcoding
