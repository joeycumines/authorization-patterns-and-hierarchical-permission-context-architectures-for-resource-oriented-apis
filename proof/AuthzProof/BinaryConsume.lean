module
public import AuthzProof.BinaryTake

/-! What the decoder does with one located record: the step the grammar takes, or an error when it has none. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do request.binary
open scoped Classical

set_option linter.deprecated.syntax false

namespace AuthzProof.BinaryRules
open Triple RequestTree

def here (f : Frame) : Option Nat := f.message.map (·.val)

/-- The grammar has no step from here. -/
def Refuses (s : descriptor.schema.Schema) (d : descriptor.Method) (bytes : Bytes) (f : Frame) (off : Nat) (rs : Rows) : Prop :=
  ∀ a, ¬ Step s d (here f) f.row.val f.delimiter.val (win bytes off f.end.val) rs a

def Took (s : descriptor.schema.Schema) (d : descriptor.Method) (bytes : Bytes) (f : Frame) (fs : List Frame) (off : Nat)
    (rs : Rows) (stack : List Frame) (off' : Nat) (rs' : Rows) : Prop :=
  ∃ a, Step s d (here f) f.row.val f.delimiter.val (win bytes off f.end.val) rs a ∧ Lands bytes f fs stack off' rs' a

/-- A result of the decoder agrees with the grammar. -/
def Agrees (s : descriptor.schema.Schema) (d : descriptor.Method) (bytes : Bytes) (f : Frame) (fs : List Frame) (off : Nat)
    (rs : Rows) (o : core.result.Result Std.Usize wire.DecodeError × Decoder) : Prop :=
  match o.1 with
  | .Ok off' => Took s d bytes f fs off rs o.2.frames.val.reverse off'.val o.2.rows.val
  | .Err _ => Refuses s d bytes f off rs

section
variable {s : descriptor.schema.Schema} {d : descriptor.Method} {bytes : Bytes} {f : Frame} {fs : List Frame} {off : Nat}
  {t : Occurrence} {after : Bytes} {rs : Rows} {r r' : request.Row} {i : Std.Usize} {m : descriptor.schema.Message}
  {c : descriptor.schema.Column} {own : Std.U8}

theorem Located.skip (loc : Located bytes off f.end.val t after) (h3 : t.encoding.val ≠ 3) (h4 : t.encoding.val ≠ 4) :
    Skip t.encoding.val after (win bytes t.end.val f.end.val) := by
  by_cases h : t.encoding.val = 2
  · rw [h]; exact .bytes (loc.sized h)
  · exact .number (loc.number h h3 h4)

theorem took_unknown (loc : Located bytes off f.end.val t after) (h3 : t.encoding.val ≠ 3) (h4 : t.encoding.val ≠ 4)
    (no : Foreign s (here f) t.number.val t.encoding.val) (h : rs[f.row.val]? = some r) :
    Took s d bytes f fs off rs (f :: fs) t.end.val (rs.set f.row.val ⟨r.fields, true⟩) :=
  ⟨_, .unknown (r' := ⟨r.fields, true⟩) loc.tag h3 h4 no (loc.skip h3 h4) h ⟨rfl, rfl⟩, rfl, loc.inside, rfl, rfl⟩

theorem took_unknown_group (loc : Located bytes off f.end.val t after) (h3 : t.encoding.val = 3)
    (no : Foreign s (here f) t.number.val t.encoding.val) (h : rs[f.row.val]? = some r) :
    Took s d bytes f fs off rs (⟨none, f.row, f.end, t.number⟩ :: f :: fs) t.end.val (rs.set f.row.val ⟨r.fields, true⟩) := by
  obtain ⟨e, w⟩ := loc.marker (.inl h3)
  have tag := loc.tag
  rw [h3] at tag no
  exact ⟨_, .unknownGroup (r' := ⟨r.fields, true⟩) tag no h ⟨rfl, rfl⟩, _, rfl, rfl, rfl, rfl, rfl, loc.inside, by rw [e]; exact w, rfl⟩

theorem took_field (loc : Located bytes off f.end.val t after) (msg : f.message = some i) (at' : s.messages.val[i.val]? = some m)
    (dec : Declares m t.number.val c) (k : c.kind.val ≠ 11) (h4 : t.encoding.val ≠ 4) (h : rs[f.row.val]? = some r)
    (record : Record s (most d f.row.val c) c t.encoding.val after (win bytes t.end.val f.end.val) r r') :
    Took s d bytes f fs off rs (f :: fs) t.end.val (rs.set f.row.val r') := by
  have e : here f = some i.val := by rw [here, msg]; rfl
  have step := Step.field (d := d) (n := f.delimiter.val) at' loc.tag h4 dec k h record
  rw [← e] at step
  exact ⟨_, step, rfl, loc.inside, rfl, rfl⟩

theorem took_group {rs' : Rows} {j : Std.Usize} {n : Std.Usize} {p : Prop} (loc : Located bytes off f.end.val t after)
    (msg : f.message = some i) (at' : s.messages.val[i.val]? = some m)
    (dec : Declares m t.number.val c) (k : c.kind.val = 11) (h3 : t.encoding.val = 3) (child : ChildType s m c j.val p) (hp : p)
    (opens : Opens (most d f.row.val c) c f.row.val rs rs' n.val) :
    Took s d bytes f fs off rs (⟨some j, n, f.end, t.number⟩ :: f :: fs) t.start.val rs' := by
  have e : here f = some i.val := by rw [here, msg]; rfl
  obtain ⟨se, w⟩ := loc.marker (.inl h3)
  have step := Step.group (n := f.delimiter.val) at' (h3 ▸ loc.tag) dec k child hp opens
  rw [← e] at step
  exact ⟨_, step, _, rfl, rfl, rfl, rfl, rfl, by rw [← se]; exact loc.inside, w, rfl⟩

theorem took_sized {rs' : Rows} {j : Std.Usize} {n : Std.Usize} {p : Prop} (loc : Located bytes off f.end.val t after)
    (msg : f.message = some i) (at' : s.messages.val[i.val]? = some m)
    (dec : Declares m t.number.val c) (k : c.kind.val = 11) (h2 : t.encoding.val = 2) (child : ChildType s m c j.val p) (hp : ¬ p)
    (opens : Opens (most d f.row.val c) c f.row.val rs rs' n.val) :
    Took s d bytes f fs off rs (⟨some j, n, t.end, ⟨0, by decide⟩⟩ :: f :: fs) t.start.val rs' := by
  have e : here f = some i.val := by rw [here, msg]; rfl
  have step := Step.message (n := f.delimiter.val) at' (h2 ▸ loc.tag) dec k child hp (loc.sized h2) opens
  rw [← e] at step
  exact ⟨_, step, _, rfl, rfl, rfl, rfl, loc.order, loc.inside, rfl, rfl, rfl⟩

theorem refuses_field (loc : Located bytes off f.end.val t after) (msg : f.message = some i) (at' : s.messages.val[i.val]? = some m)
    (dec : Declares m t.number.val c) (k : c.kind.val ≠ 11) (h4 : t.encoding.val ≠ 4)
    (known : ¬ Foreign s (some i.val) t.number.val t.encoding.val)
    (no : ∀ r rest r', rs[f.row.val]? = some r → ¬ Record s (most d f.row.val c) c t.encoding.val after rest r r') : Refuses s d bytes f off rs := by
  intro a step
  rw [here, msg] at step
  have tag := loc.tag
  cases step with
  | closes tag' => exact h4 (tag.unique tag').2.1
  | field e tag' _ dec' _ h' record =>
    cases at'.symm.trans e; obtain ⟨rfl, rfl, rfl⟩ := tag.unique tag'
    cases dec.symm.trans dec'
    exact no _ _ _ h' record
  | message e tag' dec' k' | group e tag' dec' k' =>
    cases at'.symm.trans e; obtain ⟨rfl, _, _⟩ := tag.unique tag'
    cases dec.symm.trans dec'; exact k k'
  | unknown tag' _ _ no' => obtain ⟨rfl, rfl, rfl⟩ := tag.unique tag'; exact known no'
  | unknownGroup tag' no' => obtain ⟨rfl, e, rfl⟩ := tag.unique tag'; rw [← e] at no'; exact known no'

theorem refuses_child (loc : Located bytes off f.end.val t after) (msg : f.message = some i) (at' : s.messages.val[i.val]? = some m)
    (dec : Declares m t.number.val c) (k : c.kind.val = 11) (h4 : t.encoding.val ≠ 4)
    (known : ¬ Foreign s (some i.val) t.number.val t.encoding.val)
    (no : ∀ j p rs' n, ChildType s m c j p → ¬ Opens (most d f.row.val c) c f.row.val rs rs' n) : Refuses s d bytes f off rs := by
  intro a step
  rw [here, msg] at step
  have tag := loc.tag
  cases step with
  | closes tag' => exact h4 (tag.unique tag').2.1
  | field e tag' _ dec' k' =>
    cases at'.symm.trans e; obtain ⟨rfl, rfl, rfl⟩ := tag.unique tag'
    cases dec.symm.trans dec'; exact k' k
  | message e tag' dec' _ child _ _ opens | group e tag' dec' _ child _ opens =>
    cases at'.symm.trans e; obtain ⟨rfl, _, _⟩ := tag.unique tag'
    cases dec.symm.trans dec'; exact no _ _ _ _ child opens
  | unknown tag' _ _ no' => obtain ⟨rfl, rfl, rfl⟩ := tag.unique tag'; exact known no'
  | unknownGroup tag' no' => obtain ⟨rfl, e, rfl⟩ := tag.unique tag'; rw [← e] at no'; exact known no'

/-- Another message reads this field, or this one writes it another way. -/
theorem foreign_column (at' : s.messages.val[i.val]? = some m) (dec : Declares m t.number.val c) :
    Foreign s (some i.val) t.number.val t.encoding.val ↔
      ((c.kind.val = 11 ∧ ∃ j group, ChildType s m c j group ∧ t.encoding.val ≠ if group then 3 else 2) ∨
        (c.kind.val ≠ 11 ∧ ∃ own : Std.U8, Binary.WireEncoding c.kind.val (.Ok own) ∧ t.encoding.val ≠ own.val ∧
          ¬ (t.encoding.val = 2 ∧ c.repeated = true))) := by
  constructor
  · rintro (h | ⟨_, _, e, f, h⟩)
    · cases h
    cases e; cases at'.symm.trans f
    rcases h with none | ⟨c', dec', h⟩
    · exact (none c dec).elim
    · cases dec.symm.trans dec'; exact h
  · exact fun h => .inr ⟨_, _, rfl, at', .inr ⟨c, dec, h⟩⟩

theorem foreign_absent (at' : s.messages.val[i.val]? = some m) (none : ∀ c, ¬ Declares m t.number.val c) :
    Foreign s (some i.val) t.number.val t.encoding.val := .inr ⟨_, _, rfl, at', .inl none⟩
end

/-! ## The decoder's parts -/

section
variable {s : descriptor.schema.Schema} {d : descriptor.Method} {bytes : Bytes} {f : Frame} {fs : List Frame} {off : Nat}
  {t : Occurrence} {after : Bytes} {dec : Decoder}

theorem skip_any (loc : Located bytes off f.end.val t after) (stack : dec.frames.val.reverse = f :: fs) :
    ⦃⌜True⌝⦄ request.binary.Decoder.skip dec f t ⦃⇓? o => ⌜t.encoding.val ≠ 4 → Foreign s (here f) t.number.val t.encoding.val →
      Agrees s d bytes f fs off dec.rows.val (.Ok o.1, o.2)⌝⦄ := by
  unfold request.binary.Decoder.skip
  returned
  · rename_i a e ha v hv
    intro _ no
    simp only [Agrees, hv, ha.2, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, stack]
    exact took_unknown_group loc (congrArg UScalar.val e) no ha.1
  · rename_i a e ha
    intro h4 no
    simp only [Agrees, ha.2, stack]
    exact took_unknown loc (fun h => e (UScalar.val_inj h)) h4 no ha.1

theorem nested_any [NameTables.Indexed s] {m : descriptor.schema.Message} (c : descriptor.schema.Column) (limit : Std.Usize)
    (loc : Located bytes off f.end.val t after) (stack : dec.frames.val.reverse = f :: fs) :
    ⦃⌜True⌝⦄ request.binary.Decoder.nested dec s f m.map_entry c t limit ⦃⇓? o => ⌜∀ i, f.message = some i →
      s.messages.val[i.val]? = some m → Declares m t.number.val c → c.kind.val = 11 → limit.val = most d f.row.val c →
      t.encoding.val ≠ 4 → Agrees s d bytes f fs off dec.rows.val o⌝⦄ := by
  have skip := skip_any (s := s) (d := d) loc stack
  have eight : ∀ {a b : Std.U8}, ((a != b) = true) ↔ a.val ≠ b.val := fun {a b} => by
    rw [bne_iff_ne]; exact not_congr ⟨fun h => h ▸ rfl, fun h => UScalar.val_inj h⟩
  -- A child of a known kind decides whether the record is unknown.
  have settled : ∀ {i : Std.Usize} {j p}, s.messages.val[i.val]? = some m → Declares m t.number.val c → c.kind.val = 11 →
      ChildType s m c j p → t.encoding.val = (if p then 3 else 2) → ¬ Foreign s (some i.val) t.number.val t.encoding.val := by
    intro i j p at' dc k child e no
    exact no.not_child at' dc k child e
  have foreign : ∀ {i : Std.Usize} {j p}, f.message = some i → s.messages.val[i.val]? = some m → Declares m t.number.val c →
      c.kind.val = 11 → ChildType s m c j p → t.encoding.val ≠ (if p then 3 else 2) →
      Foreign s (here f) t.number.val t.encoding.val := by
    intro i j p msg at' dc k child ne
    rw [here, msg]; exact (foreign_column at' dc).mpr (.inl ⟨k, _, _, child, ne⟩)
  unfold request.binary.Decoder.nested
  returned [child_type_any, child_any, skip]
  all_goals intro i msg at' dc k lim h4
  · rename_i kid hk j ej jp g enc o ho
    cases took.mp ej
    exact ho h4 (foreign msg at' dc k hk (by rw [ite_eq_left g]; exact eight.mp enc))
  · rename_i kid hk j ej jp g enc o ho n en g₁ g₂ w hw
    cases took.mp ej
    obtain ⟨same, ho⟩ := ho
    rw [took.mp en] at ho
    have e3 : t.encoding.val = 3 := Decidable.not_not.mp fun ne => enc (eight.mpr ne)
    simp only [Agrees, hw, same, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, stack]
    exact took_group loc msg at' dc k e3 hk g (lim ▸ ho)
  · rename_i kid hk j ej jp g enc o ho res er
    cases took.mp ej
    obtain ⟨_, eo, rfl⟩ := broke.mp er
    obtain ⟨_, ho⟩ := ho
    rw [eo] at ho
    have e3 : t.encoding.val = 3 := Decidable.not_not.mp fun ne => enc (eight.mpr ne)
    exact refuses_child loc msg at' dc k h4 (settled at' dc k hk (by rw [ite_eq_left g]; exact e3))
      fun _ _ _ _ _ opens => ho _ _ (lim ▸ opens)
  · rename_i kid hk j ej jp g enc o ho
    cases took.mp ej
    exact ho h4 (foreign msg at' dc k hk (by rw [ite_eq_right g]; exact eight.mp enc))
  · rename_i kid hk j ej jp g enc o ho n en g₁ g₂ w hw
    cases took.mp ej
    obtain ⟨same, ho⟩ := ho
    rw [took.mp en] at ho
    have e2 : t.encoding.val = 2 := Decidable.not_not.mp fun ne => enc (eight.mpr ne)
    simp only [Agrees, hw, same, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, stack]
    exact took_sized loc msg at' dc k e2 hk g (lim ▸ ho)
  · rename_i kid hk j ej jp g enc o ho res er
    cases took.mp ej
    obtain ⟨_, eo, rfl⟩ := broke.mp er
    obtain ⟨_, ho⟩ := ho
    rw [eo] at ho
    have e2 : t.encoding.val = 2 := Decidable.not_not.mp fun ne => enc (eight.mpr ne)
    exact refuses_child loc msg at' dc k h4 (settled at' dc k hk (by rw [ite_eq_right g]; exact e2))
      fun _ _ _ _ _ opens => ho _ _ (lim ▸ opens)
  · rename_i kid hk res er
    obtain ⟨_, eo, rfl⟩ := broke.mp er
    rw [eo] at hk
    refine refuses_child loc msg at' dc k h4 (fun no => ?_) fun _ _ _ _ child => (hk _ _ child).elim
    rcases (foreign_column at' dc).mp no with ⟨_, _, _, child, _⟩ | ⟨h, _⟩
    · exact hk _ _ child
    · exact h k

/-! ## One record -/

theorem pop_any {α : Type} (v : alloc.vec.Vec α) : ⦃⌜True⌝⦄ alloc.vec.Vec.pop v ⦃⇓? o => ⌜o.2.val = v.val.dropLast⌝⦄ :=
  partial_iff.mpr fun _ _ e => by simp only [alloc.vec.Vec.pop_eq, Result.ok.injEq] at e; subst e; rfl

theorem encoding_any (k : Std.U8) : ⦃⌜True⌝⦄ request.binary.encoding k ⦃⇓? r => ⌜Binary.WireEncoding k.val r⌝⦄ :=
  partial_iff.mpr fun _ r e => (Binary.encoding_iff k r).mp e

theorem closes_any (loc : Located bytes off f.end.val t after) (stack : dec.frames.val.reverse = f :: fs) (h : t.encoding.val = 4) :
    (f.delimiter = t.number → Took s d bytes f fs off dec.rows.val dec.frames.val.dropLast.reverse t.end.val dec.rows.val) ∧
    (f.delimiter ≠ t.number → Refuses s d bytes f off dec.rows.val) := by
  obtain ⟨e, w⟩ := loc.marker (.inr h)
  have tag := loc.tag
  rw [h] at tag
  simp only [Took, Refuses]
  generalize here f = msg
  constructor
  · intro same
    refine ⟨_, .closes (same ▸ tag), ?_, loc.inside, by rw [e]; exact w, rfl⟩
    have := congrArg List.tail stack
    rwa [List.tail_reverse] at this
  · intro ne a step
    have no : ∀ {n w after'}, Tagged (win bytes off f.end.val) n w after' → w = 4 ∧ n = t.number.val := fun x =>
      ⟨(tag.unique x).2.1.symm, (tag.unique x).1.symm⟩
    cases step with
    | closes x => exact ne (UScalar.val_inj (no x).2)
    | field _ x h' => exact h' (no x).1
    | message _ x | group _ x | unknownGroup x => cases (no x).1
    | unknown x _ h' => exact h' (no x).1

theorem record_bytes {c : descriptor.schema.Column} {own : Std.U8} {limit : Nat} {body : Slice Std.U8} {r : request.Row}
    (loc : Located bytes off f.end.val t after) (h2 : t.encoding.val = 2) (e : Binary.WireEncoding c.kind.val (.Ok own))
    (own2 : own.val = 2) (hb : body.val = win bytes t.start.val t.end.val) (rest r') :
    Record s limit c t.encoding.val after rest r r' ↔ rest = win bytes t.end.val f.end.val ∧ Stored c limit body r r' := by
  have sized := loc.sized h2
  cases UScalar.val_inj (show own.val = (⟨2, by decide⟩ : Std.U8).val from own2)
  constructor
  · intro h
    cases h with
    | bytes _ _ sized' slot utf put =>
      obtain ⟨b, rfl⟩ := sized.unique sized'
      cases Slice.val_inj (hb.trans b); exact ⟨rfl, _, _, _, slot, utf, put⟩
    | packed e' ne => cases own_unique e e'; exact (ne rfl).elim
    | number e' ne => cases own_unique e e'; exact (ne rfl).elim
  · rintro ⟨rfl, _, _, _, slot, utf, put⟩
    exact .bytes e h2 (hb ▸ sized) slot utf put

theorem record_packed {c : descriptor.schema.Column} {own : Std.U8} {limit : Nat} {body : Bytes} {r : request.Row}
    (loc : Located bytes off f.end.val t after) (h2 : t.encoding.val = 2) (e : Binary.WireEncoding c.kind.val (.Ok own))
    (ne : own.val ≠ 2) (rep : c.repeated = true) (hb : body = win bytes t.start.val t.end.val) (rest r') :
    Record s limit c t.encoding.val after rest r r' ↔ rest = win bytes t.end.val f.end.val ∧ Packed s limit c own.val body r r' := by
  have sized := loc.sized h2
  constructor
  · intro h
    cases h with
    | bytes e' => cases own_unique e e'; exact (ne rfl).elim
    | packed e' _ _ _ sized' p =>
      cases own_unique e e'; obtain ⟨rfl, rfl⟩ := sized.unique sized'; exact ⟨rfl, hb ▸ p⟩
    | number e' _ w => cases own_unique e e'; exact (ne (w.symm.trans h2)).elim
  · rintro ⟨rfl, p⟩; exact .packed e ne rep h2 sized (hb ▸ p)

theorem record_number {c : descriptor.schema.Column} {own : Std.U8} {limit : Nat} {r : request.Row}
    (loc : Located bytes off f.end.val t after) (e : Binary.WireEncoding c.kind.val (.Ok own)) (ne : own.val ≠ 2)
    (w : t.encoding.val = own.val) (rest r') :
    Record s limit c t.encoding.val after rest r r' ↔ rest = win bytes t.end.val f.end.val ∧ Number s limit c t.word.val r r' := by
  have n3 : t.encoding.val ≠ 3 ∧ t.encoding.val ≠ 4 := by
    rw [w]; generalize c.kind.val = k at e; cases e <;> decide
  have scalar := loc.number (w ▸ ne) n3.1 n3.2
  constructor
  · intro h
    cases h with
    | bytes e' => cases own_unique e e'; exact (ne rfl).elim
    | packed e' _ _ h2 => exact (ne (w.symm.trans h2)).elim
    | number e' _ _ sc n => obtain ⟨rfl, rfl⟩ := scalar.unique sc; exact ⟨rfl, n⟩
  · rintro ⟨rfl, n⟩; exact .number e ne w scalar n

/-- A row write that follows the record rule agrees with the grammar, whether it succeeds or fails. -/
theorem written {c : descriptor.schema.Column} {own : Std.U8} {i : Std.Usize} {m : descriptor.schema.Message} {r : request.Row}
    {P : request.Row → Prop} {x : core.result.Result Unit wire.DecodeError × request.Row}
    (loc : Located bytes off f.end.val t after) (stack : dec.frames.val.reverse = f :: fs) (msg : f.message = some i)
    (at' : s.messages.val[i.val]? = some m) (dc : Declares m t.number.val c) (k : c.kind.val ≠ 11) (h4 : t.encoding.val ≠ 4)
    (h : dec.rows.val[f.row.val]? = some r) (e : Binary.WireEncoding c.kind.val (.Ok own))
    (reads : t.encoding.val = own.val ∨ t.encoding.val = 2 ∧ c.repeated = true)
    (rule : ∀ rest r', Record s (most d f.row.val c) c t.encoding.val after rest r r' ↔ rest = win bytes t.end.val f.end.val ∧ P r')
    (did : Did P x) :
    (∀ u, x.1 = .Ok u → ∀ rows : alloc.vec.Vec request.Row, rows.val = dec.rows.val.set f.row.val x.2 →
      Agrees s d bytes f fs off dec.rows.val (.Ok t.end, { dec with rows })) ∧
    (∀ e', x.1 = .Err e' → Refuses s d bytes f off dec.rows.val) := by
  constructor
  · intro u ok rows hr
    simp only [Did, ok] at did
    simp only [Agrees, hr, stack]
    exact took_field loc msg at' dc k h4 h ((rule _ _).mpr ⟨rfl, did⟩)
  · intro _ bad
    simp only [Did, bad] at did
    refine refuses_field loc msg at' dc k h4 (fun no => ?_) fun _ _ _ h' record => by
      cases h.symm.trans h'; exact did _ ((rule _ _).mp record).2
    rcases (foreign_column at' dc).mp no with ⟨k', _⟩ | ⟨_, own', e', ne, no⟩
    · exact k k'
    · cases own_unique e e'
      rcases reads with w | w
      · exact ne w
      · exact no w

theorem refuses_unencoded {c : descriptor.schema.Column} {i : Std.Usize} {m : descriptor.schema.Message} {er}
    (loc : Located bytes off f.end.val t after) (msg : f.message = some i)
    (at' : s.messages.val[i.val]? = some m) (dc : Declares m t.number.val c) (k : c.kind.val ≠ 11) (h4 : t.encoding.val ≠ 4)
    {rs : Rows} (e : Binary.WireEncoding c.kind.val (.Err er)) :
    Refuses s d bytes f off rs := by
  refine refuses_field loc msg at' dc k h4 (fun no => ?_) fun _ _ _ _ record => ?_
  · rcases (foreign_column at' dc).mp no with ⟨k', _⟩ | ⟨_, _, e', _⟩
    · exact k k'
    · cases e.unique e'
  · cases record with
    | bytes e' | packed e' | number e' => cases e.unique e'

theorem consume_any [NameTables.Indexed s] (bs : Slice Std.U8) (loc : Located bs.val off f.end.val t after) (stack : dec.frames.val.reverse = f :: fs) :
    ⦃⌜True⌝⦄ request.binary.Decoder.consume dec s d bs f t ⦃⇓? o => ⌜Agrees s d bs.val f fs off dec.rows.val o⌝⦄ := by
  have skip := skip_any (s := s) (d := d) loc stack
  have nested := fun {m} c limit => nested_any (s := s) (d := d) (m := m) c limit loc stack
  have eight : ∀ {a b : Std.U8}, a = b ↔ a.val = b.val := fun {a b} => ⟨fun h => h ▸ rfl, fun h => UScalar.val_inj h⟩
  have foreign : ∀ {i : Std.Usize} {m c own}, f.message = some i → s.messages.val[i.val]? = some m → Declares m t.number.val c →
      c.kind.val ≠ 11 → Binary.WireEncoding c.kind.val (.Ok own) → t.encoding.val ≠ own.val →
      ¬ (t.encoding.val = 2 ∧ c.repeated = true) → Foreign s (here f) t.number.val t.encoding.val := by
    intro i m c own msg at' dc k e ne no
    rw [here, msg]; exact (foreign_column at' dc).mpr (.inr ⟨k, _, e, ne, no⟩)
  unfold request.binary.Decoder.consume
  mvcgen [-Triple.sub_spec, -Triple.vec_index_spec, -Triple.vec_index_mut_spec, -Triple.split_at_spec,
    minus_any, index_any, index_mut_any, skip, nested, field_any, item_limit_any, encoding_any,
    pop_any, slice_split_any, bytes_any, packed_any, numeric_any]
  · rename_i h4 ne
    exact (closes_any loc stack (congrArg UScalar.val h4)).2 (by simpa using ne)
  · rename_i h4 ne p hp
    simp only [Agrees, hp.2]
    exact (closes_any loc stack (congrArg UScalar.val h4)).1 (by simpa using ne)
  · rename_i h4 msg o ho
    exact ho (fun h => h4 (eight.mpr h)) (.inl (by rw [here, msg]; rfl))
  · rename_i h4 i msg m at' q eq no o ho
    refine ho (fun h => h4 (eight.mpr h)) ?_
    rw [here, msg]; exact foreign_absent at' fun c dc => by cases (no c).mpr dc
  · rename_i h4 i msg m at' q c eq dc lim k hl o
    intro h
    exact h i msg at' ((dc c).mp rfl) (congrArg UScalar.val k) hl fun h => h4 (eight.mpr h)
  · rename_i h4 i msg m at' q c eq dc lim k hl w hw own ew h2 o2 A hA size count B _ hB a ha x did u ex
    rw [took.mp ew] at hw
    exact (written loc stack msg at' ((dc c).mp rfl) (fun h => k (eight.mpr h)) (fun h => h4 (eight.mpr h)) ha.1 hw
      (.inl (by rw [h2, o2])) (record_bytes loc (congrArg UScalar.val h2) hw (congrArg UScalar.val o2)
        (window hA.2.2 count hB.2.1))
      (hl ▸ did)).1 _ (took.mp ex) _ (ha.2 _)
  · rename_i h4 i msg m at' q c eq dc lim k hl w hw own ew h2 o2 A hA size count B _ hB a ha x did u ex
    rw [took.mp ew] at hw
    obtain ⟨_, er, rfl⟩ := broke.mp ex
    exact (written loc stack msg at' ((dc c).mp rfl) (fun h => k (eight.mpr h)) (fun h => h4 (eight.mpr h)) ha.1 hw
      (.inl (by rw [h2, o2])) (record_bytes loc (congrArg UScalar.val h2) hw (congrArg UScalar.val o2)
        (window hA.2.2 count hB.2.1))
      (hl ▸ did)).2 _ er
  · rename_i h4 i msg m at' q c eq dc lim k hl w hw own ew h2 o2 rep A hA size count B _ hB a ha x did u ex
    rw [took.mp ew] at hw
    exact (written loc stack msg at' ((dc c).mp rfl) (fun h => k (eight.mpr h)) (fun h => h4 (eight.mpr h)) ha.1 hw
      (.inr ⟨congrArg UScalar.val h2, rep⟩)
      (record_packed loc (congrArg UScalar.val h2) hw (fun h => o2 (eight.mpr h)) rep (window hA.2.2 count hB.2.1))
      (hl ▸ did)).1 _ (took.mp ex) _ (ha.2 _)
  · rename_i h4 i msg m at' q c eq dc lim k hl w hw own ew h2 o2 rep A hA size count B _ hB a ha x did u ex
    rw [took.mp ew] at hw
    obtain ⟨_, er, rfl⟩ := broke.mp ex
    exact (written loc stack msg at' ((dc c).mp rfl) (fun h => k (eight.mpr h)) (fun h => h4 (eight.mpr h)) ha.1 hw
      (.inr ⟨congrArg UScalar.val h2, rep⟩)
      (record_packed loc (congrArg UScalar.val h2) hw (fun h => o2 (eight.mpr h)) rep (window hA.2.2 count hB.2.1))
      (hl ▸ did)).2 _ er
  · rename_i h2 o2 _ same _ _ _ _ _ _; exact (o2 (same.symm.trans h2)).elim
  · rename_i h2 o2 _ same _ _ _ _ _ _; exact (o2 (same.symm.trans h2)).elim
  · rename_i h4 i msg m at' q c eq dc lim k hl w hw own ew h2 o2 rep ne o ho
    rw [took.mp ew] at hw
    exact ho (fun h => h4 (eight.mpr h)) (foreign msg at' ((dc c).mp rfl) (fun h => k (eight.mpr h)) hw
      (fun h => ne (eight.mpr h)) fun h => rep h.2)
  · rename_i h4 i msg m at' q c eq dc lim k hl w hw own ew h2 same a ha x did u ex
    rw [took.mp ew] at hw
    exact (written loc stack msg at' ((dc c).mp rfl) (fun h => k (eight.mpr h)) (fun h => h4 (eight.mpr h)) ha.1 hw
      (.inl (congrArg UScalar.val same))
      (record_number loc hw (fun h => h2 (same.trans (eight.mpr h))) (congrArg UScalar.val same))
      (hl ▸ did)).1 _ (took.mp ex) _ (ha.2 _)
  · rename_i h4 i msg m at' q c eq dc lim k hl w hw own ew h2 same a ha x did u ex
    rw [took.mp ew] at hw
    obtain ⟨_, er, rfl⟩ := broke.mp ex
    exact (written loc stack msg at' ((dc c).mp rfl) (fun h => k (eight.mpr h)) (fun h => h4 (eight.mpr h)) ha.1 hw
      (.inl (congrArg UScalar.val same))
      (record_number loc hw (fun h => h2 (same.trans (eight.mpr h))) (congrArg UScalar.val same))
      (hl ▸ did)).2 _ er
  · rename_i h4 i msg m at' q c eq dc lim k hl w hw own ew h2 ne o ho
    rw [took.mp ew] at hw
    exact ho (fun h => h4 (eight.mpr h)) (foreign msg at' ((dc c).mp rfl) (fun h => k (eight.mpr h)) hw
      (fun h => ne (eight.mpr h)) fun h => h2 (eight.mpr h.1))
  · rename_i h4 i msg m at' q c eq dc lim k hl w hw res ew
    obtain ⟨_, er, rfl⟩ := broke.mp ew
    rw [er] at hw
    exact refuses_unencoded loc msg at' ((dc c).mp rfl) (fun h => k (eight.mpr h)) (fun h => h4 (eight.mpr h)) hw
end
end AuthzProof.BinaryRules
