module
public import AuthzProof.JsonBase64
public import AuthzProof.JsonOverflow
public import AuthzProof.ProtoJsonMapExact

/-! The exact value that each scalar kind reads from a JSON value. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do

set_option linter.deprecated.syntax false

namespace AuthzProof.ProtoJson
open Triple JsonDigits JsonRules JsonDecimal JsonOverflow JsonDouble

/-- The text of a value that may spell a number. -/
inductive Spells : json.Value → Bytes → Prop
  | bare (raw : alloc.vec.Vec Std.U8) : Spells (.Number raw) raw.val
  | quoted (text : Str) : Spells (.String text) text.bytes.val

theorem Spells.unique {v a b} (h : Spells v a) (h' : Spells v b) : a = b := by cases h; cases h'; rfl; cases h'; rfl

/-! ## Integers -/

/-- An integer field takes a number or a string that writes one. -/
inductive IntegerField (c : descriptor.schema.Column) (v : json.Value) : ScalarResult → Prop
  | value {raw present} {w : Std.U64} (text : Spells v raw)
      (read : IntegerText raw (integerWidth c.kind.val) (integerUnsigned c.kind.val) (.Ok w))
      (pop : present = true ↔ Populated c (w.val ≠ 0)) : IntegerField c v (.Ok (.Word w, present))
  | outside {raw e} (text : Spells v raw)
      (read : IntegerText raw (integerWidth c.kind.val) (integerUnsigned c.kind.val) (.Err e)) :
      IntegerField c v (.Err e)
  | malformed (none : ∀ raw, ¬ Spells v raw) : IntegerField c v (.Err .Malformed)

private theorem bool_same {b b' : Bool} {P : Prop} (h : b = true ↔ P) (h' : b' = true ↔ P) : b = b' :=
  Bool.eq_iff_iff.mpr (h.trans h'.symm)

theorem IntegerField.unique {c v a b} (h : IntegerField c v a) (h' : IntegerField c v b) : a = b := by
  cases h with
  | value text read pop =>
    cases h' with
    | value text' read' pop' =>
      cases text.unique text'; cases read.unique read'; rw [bool_same pop pop']
    | outside text' read' => cases text.unique text'; cases read.unique read'
    | malformed none => exact (none _ text).elim
  | outside text read =>
    cases h' with
    | value text' read' pop' => cases text.unique text'; cases read.unique read'
    | outside text' read' => cases text.unique text'; cases read.unique read'; rfl
    | malformed none => exact (none _ text).elim
  | malformed none =>
    cases h' with
    | value text _ _ => exact (none _ text).elim
    | outside text _ => exact (none _ text).elim
    | malformed _ => rfl

/-! ## Doubles -/

def NotANumberText : Str := Str.ofBytes [78, 97, 78]
def InfinityText : Str := Str.ofBytes [73, 110, 102, 105, 110, 105, 116, 121]
def MinusInfinityText : Str := Str.ofBytes [45, 73, 110, 102, 105, 110, 105, 116, 121]

def NamedDouble (text : Str) : Prop :=
  text = NotANumberText ∨ text = InfinityText ∨ text = MinusInfinityText

/-- Whether a double is written, and whether it is other than the default. -/
inductive DoubleText : json.Value → core.result.Result Bool wire.DecodeError → Prop
  | named {text} (one : NamedDouble text) : DoubleText (.String text) (.Ok true)
  | bare {raw : alloc.vec.Vec Std.U8} {nondefault} (fits : ¬ Overflows raw.val)
      (zero : nondefault = true ↔ ¬ DefaultFloat raw.val) : DoubleText (.Number raw) (.Ok nondefault)
  | bareLarge {raw : alloc.vec.Vec Std.U8} (large : Overflows raw.val) : DoubleText (.Number raw) (.Err .Malformed)
  | quoted {text : Str} {nondefault} (other : ¬ NamedDouble text) (number : Number text.bytes.val [])
      (fits : ¬ Overflows text.bytes.val) (zero : nondefault = true ↔ ¬ DefaultFloat text.bytes.val) :
      DoubleText (.String text) (.Ok nondefault)
  | quotedWrong {text : Str} (other : ¬ NamedDouble text)
      (wrong : ¬ Number text.bytes.val [] ∨ Overflows text.bytes.val) : DoubleText (.String text) (.Err .Malformed)
  | malformed {v} (none : ∀ raw, ¬ Spells v raw) : DoubleText v (.Err .Malformed)

theorem DoubleText.unique {v a b} (h : DoubleText v a) (h' : DoubleText v b) : a = b := by
  cases h <;> cases h' <;> first
    | rfl
    | contradiction
    | (rename_i none; exact (none _ (.bare _)).elim)
    | (rename_i none; exact (none _ (.quoted _)).elim)
    | (rename_i none _; exact (none _ (.bare _)).elim)
    | (rename_i none _ _; exact (none _ (.bare _)).elim)
    | (rename_i none _; exact (none _ (.quoted _)).elim)
    | (rename_i none _ _; exact (none _ (.quoted _)).elim)
    | (rename_i none _ _ _ _; exact (none _ (.quoted _)).elim)
    | exact congrArg _ (bool_same (by assumption) (by assumption))
    | grind

inductive DoubleField (c : descriptor.schema.Column) (v : json.Value) : ScalarResult → Prop
  | value {nondefault present : Bool} {w : Std.U64} (read : DoubleText v (.Ok nondefault))
      (word : w.val = nondefault.toNat) (pop : present = true ↔ Populated c (nondefault = true)) :
      DoubleField c v (.Ok (.Word w, present))
  | refused {e} (read : DoubleText v (.Err e)) : DoubleField c v (.Err e)

theorem DoubleField.unique {c v a b} (h : DoubleField c v a) (h' : DoubleField c v b) : a = b := by
  cases h with
  | value read word pop =>
    cases h' with
    | value read' word' pop' =>
      cases read.unique read'; rw [bool_same pop pop', UScalar.val_inj (word.trans word'.symm)]
    | refused read' => cases read.unique read'
  | refused read =>
    cases h' with
    | value read' _ _ => cases read.unique read'
    | refused read' => cases read.unique read'; rfl

/-! ## Bytes -/

inductive BytesField (c : descriptor.schema.Column) : json.Value → ScalarResult → Prop
  | value {text : Str} {out present} (read : JsonBase64.Base64 text.bytes.val (.Ok out))
      (pop : present = true ↔ Populated c (out.val ≠ [])) : BytesField c (.String text) (.Ok (.Bytes out, present))
  | refused {text : Str} {e} (read : JsonBase64.Base64 text.bytes.val (.Err e)) : BytesField c (.String text) (.Err e)
  | malformed {v} (wrong : ∀ t, v ≠ .String t) : BytesField c v (.Err .Malformed)

theorem BytesField.unique {c v a b} (h : BytesField c v a) (h' : BytesField c v b) : a = b := by
  cases h with
  | value read pop =>
    cases h' with
    | value read' pop' => cases read.unique read'; rw [bool_same pop pop']
    | refused read' => cases read.unique read'
    | malformed wrong => exact (wrong _ rfl).elim
  | refused read =>
    cases h' with
    | value read' _ => cases read.unique read'
    | refused read' => cases read.unique read'; rfl
    | malformed wrong => exact (wrong _ rfl).elim
  | malformed wrong =>
    cases h' with
    | value _ _ => exact (wrong _ rfl).elim
    | refused _ => exact (wrong _ rfl).elim
    | malformed _ => rfl

/-! ## Enums -/

/-- A signed 32-bit number as its word. -/
def Word32 (n : Std.I32) (w : Std.U64) : Prop := (w.val : Int) = n.val % 2 ^ 32

/-- The number of an enum, by its name or by its value. -/
inductive EnumValue (name : Str) (type : descriptor.schema.Enum) : json.Value → core.result.Result Std.I32 wire.DecodeError → Prop
  | null {n : Std.I32} (is : name = NullValueName) (zero : n.val = 0) : EnumValue name type .Null (.Ok n)
  | named {text n} (known : EnumName type.values.val text = some n) : EnumValue name type (.String text) (.Ok n)
  | number {raw : alloc.vec.Vec Std.U8} {n : Std.I32} (written : Denotes raw.val n.val)
      (listed : type.closed = true → EnumNumber type.values.val n) : EnumValue name type (.Number raw) (.Ok n)
  | notNull (is : name ≠ NullValueName) : EnumValue name type .Null (.Err .Malformed)
  | unnamed {text} (unknown : EnumName type.values.val text = none) : EnumValue name type (.String text) (.Err .Malformed)
  | outside {raw : alloc.vec.Vec Std.U8} (none : ¬ ∃ v, Denotes raw.val v ∧ InRange ⟨32, by decide⟩ false v) :
      EnumValue name type (.Number raw) (.Err .Malformed)
  | unlisted {raw : alloc.vec.Vec Std.U8} {n : Std.I32} (written : Denotes raw.val n.val) (closed : type.closed = true)
      (absent : ¬ EnumNumber type.values.val n) : EnumValue name type (.Number raw) (.Err .Malformed)
  | malformed {v} (wrong : v ≠ .Null) (none : ∀ raw, ¬ Spells v raw) : EnumValue name type v (.Err .Malformed)

private theorem word_range (n : Std.I32) : InRange ⟨32, by decide⟩ false n.val := by
  have := n.bound
  have h : (2 : Int) ^ 31 = 2147483648 := by decide
  simp only [InRange, bits, IScalarTy.half, IScalarTy.bits] at *
  simp at *; omega

theorem EnumValue.unique {name type v a b} (h : EnumValue name type v a) (h' : EnumValue name type v b) : a = b := by
  have same {raw : Bytes} {n m : Std.I32} (h : Denotes raw n.val) (h' : Denotes raw m.val) : n = m :=
    IScalar.val_inj (h.unique h')
  have range := word_range
  cases h <;> cases h' <;> first
    | rfl
    | contradiction
    | (rename_i none; exact (none _ (.bare _)).elim)
    | (rename_i none; exact (none _ (.quoted _)).elim)
    | (rename_i none _; exact (none _ (.bare _)).elim)
    | (rename_i none _ _; exact (none _ (.bare _)).elim)
    | (rename_i none _; exact (none _ (.quoted _)).elim)
    | grind [IScalar.val_inj]

inductive EnumField (schema : descriptor.schema.Schema) (c : descriptor.schema.Column) (v : json.Value) :
    ScalarResult → Prop
  | untyped (absent : c.type_name = none) : EnumField schema c v (.Err .UnknownType)
  | unknown {name} (named : c.type_name = some name) (missing : EnumType schema name = none) :
      EnumField schema c v (.Err .UnknownType)
  | value {name type n present} {w : Std.U64} (named : c.type_name = some name) (found : EnumType schema name = some type)
      (read : EnumValue name type v (.Ok n)) (word : Word32 n w) (pop : present = true ↔ Populated c (n.val ≠ 0)) :
      EnumField schema c v (.Ok (.Word w, present))
  | refused {name type e} (named : c.type_name = some name) (found : EnumType schema name = some type)
      (read : EnumValue name type v (.Err e)) : EnumField schema c v (.Err e)

theorem EnumField.unique {schema c v a b} (h : EnumField schema c v a) (h' : EnumField schema c v b) : a = b := by
  have words {n : Std.I32} {w w' : Std.U64} (h : Word32 n w) (h' : Word32 n w') : w = w' :=
    UScalar.val_inj (Int.ofNat.inj (h.trans h'.symm))
  cases h <;> cases h' <;> first
    | rfl
    | (rename_i named found read word pop _ _ _ _ named' found' read' word' pop'
       cases named.symm.trans named'; cases found.symm.trans found'; cases read.unique read'
       rw [words word word', bool_same pop pop'])
    | grind [→ EnumValue.unique]

/-! ## Every kind -/

/-- The exact value of a field that is not a message, or why it has none. -/
inductive Scalar (schema : descriptor.schema.Schema) (c : descriptor.schema.Column) (v : json.Value) :
    ScalarResult → Prop
  | double {r} (kind : c.kind.val = 1 ∨ c.kind.val = 2) (read : DoubleField c v r) : Scalar schema c v r
  | integer {r} (kind : IntegerKind c.kind.val) (read : IntegerField c v r) : Scalar schema c v r
  | boolean {r} (kind : c.kind.val = 8) (read : BooleanField c v r) : Scalar schema c v r
  | text {r} (kind : c.kind.val = 9) (read : TextField c v r) : Scalar schema c v r
  | bytes {r} (kind : c.kind.val = 12) (read : BytesField c v r) : Scalar schema c v r
  | enum {r} (kind : c.kind.val = 14) (read : EnumField schema c v r) : Scalar schema c v r
  | unknown (kind : c.kind.val < 1 ∨ c.kind.val = 10 ∨ c.kind.val = 11 ∨ 18 < c.kind.val) :
      Scalar schema c v (.Err .UnknownType)

theorem scalar_deterministic (schema : descriptor.schema.Schema) : ScalarDeterministic (Scalar schema) := by
  intro c v a b h h'
  cases h <;> cases h' <;> first
    | rfl
    | (unfold IntegerKind at *; omega)
    | (rename_i r _ r'; exact r.unique r')

/-- A value short enough to have come from an accepted request. -/
def ShortValue (v : json.Value) : Prop := ∀ raw, Spells v raw → raw.length ≤ 8388608

private theorem populated_or (c : descriptor.schema.Column) (b : Bool) {P : Prop} (h : b = true ↔ P) :
    (c.explicit || (c.repeated || b)) = true ↔ Populated c P := by
  simp [Populated, h]

private theorem ran {α β : Type} {x : Aeneas.Bounded.Result α} {f : α → Aeneas.Bounded.Result β} {a : α}
    {r : Aeneas.Bounded.Result β} (one : x = .ok a) (rest : f a = r) : (x >>= f) = r := by subst one; exact rest

private theorem integer_word {w : Std.U64} :
    (w != (⟨0, by decide⟩ : Std.U64)) = true ↔ w.val ≠ 0 := by
  simp [Primitives.uscalar_eq_iff]

private theorem integer_run (schema : descriptor.schema.Schema) (c : descriptor.schema.Column) (v : json.Value)
    (raw : Slice Std.U8) (is : v = .Number raw ∨ ∃ text : Str, v = .String text ∧ text.bytes = raw)
    (kind : IntegerKind c.kind.val) {r}
    (run : json.scalar.parse_integer raw (integerWidth c.kind.val) (integerUnsigned c.kind.val) = .ok r) :
    request.json.decode_scalar schema c v = .ok (match r with
      | .Ok w => .Ok (.Word w, c.explicit || (c.repeated || w != ⟨0, by decide⟩))
      | .Err e => .Err e) := by
  cases c with
  | mk name jsonName number k type repeated oneof explicit utf8 delimited options =>
    dsimp only at *
    have cases' : k.val = 3 ∨ k.val = 4 ∨ k.val = 5 ∨ k.val = 6 ∨ k.val = 7 ∨ k.val = 13 ∨ k.val = 15 ∨
      k.val = 16 ∨ k.val = 17 ∨ k.val = 18 := by unfold IntegerKind at kind; omega
    obtain ⟨n, bound⟩ := k
    dsimp only at *
    rcases cases' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · rcases is with rfl | ⟨text, rfl, rfl⟩ <;>
      · refine (show Bind.bind (json.scalar.parse_integer _ _ _) (fun r => _) = _ from ran run ?_)
        cases r <;> cases explicit <;> cases repeated <;> rfl

theorem integer_field_exact (schema : descriptor.schema.Schema) (c : descriptor.schema.Column) (v : json.Value)
    (kind : IntegerKind c.kind.val) :
    ⦃⌜ShortValue v⌝⦄ request.json.decode_scalar schema c v ⦃⇓ r => ⌜IntegerField c v r⌝⦄ := by
  refine total_iff.mpr fun short => ?_
  have read (raw : Slice Std.U8) (spells : Spells v raw.val)
      (is : v = .Number raw ∨ ∃ text : Str, v = .String text ∧ text.bytes = raw) :
      ∃ r, request.json.decode_scalar schema c v = .ok r ∧ IntegerField c v r := by
    obtain ⟨r, run, h⟩ := total (parse_integer_exact raw (integerWidth c.kind.val) (integerUnsigned c.kind.val))
      (short _ spells)
    refine ⟨_, integer_run schema c v raw is kind run, ?_⟩
    cases r with
    | Ok w => exact .value spells h (populated_or c _ integer_word)
    | Err e => exact .outside spells h
  have wrong (none : ∀ raw, ¬ Spells v raw) (run : request.json.decode_scalar schema c v = .ok (.Err .Malformed)) :
      ∃ r, request.json.decode_scalar schema c v = .ok r ∧ IntegerField c v r := ⟨_, run, .malformed none⟩
  cases v with
  | Number raw => exact read raw (.bare raw) (.inl rfl)
  | String text => exact read text.bytes (.quoted text) (.inr ⟨text, rfl, rfl⟩)
  | _ =>
    refine wrong (fun _ h => by cases h) ?_
    cases c with
    | mk name jsonName number k type repeated oneof explicit utf8 delimited options =>
      dsimp only at *
      have cases' : k.val = 3 ∨ k.val = 4 ∨ k.val = 5 ∨ k.val = 6 ∨ k.val = 7 ∨ k.val = 13 ∨ k.val = 15 ∨
        k.val = 16 ∨ k.val = 17 ∨ k.val = 18 := by unfold IntegerKind at kind; omega
      obtain ⟨n, bound⟩ := k
      dsimp only at *
      rcases cases' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem double_text_exact (v : json.Value) :
    ⦃⌜ShortValue v⌝⦄ request.json.validate_float v ⦃⇓ r => ⌜DoubleText v r⌝⦄ := by
  refine total_iff.mpr fun short => total (P := True) ?_ trivial
  have flipped {b : Bool} {P : Prop} (h : b = true ↔ P) : (!b) = true ↔ ¬ P := by simp [← h]
  cases v with
  | Number raw =>
    have small := short _ (.bare raw)
    have over : ⦃⌜True⌝⦄ request.json.json_number_overflows_double raw.deref
        ⦃⇓ b => ⌜b = true ↔ Overflows raw.val⌝⦄ := total_iff.mpr fun _ => total (overflows_exact raw) small
    have zero : ⦃⌜True⌝⦄ request.json.is_default_float raw.deref ⦃⇓ b => ⌜b = true ↔ DefaultFloat raw.val⌝⦄ :=
      is_default_float_spec raw
    unfold request.json.validate_float
    mvcgen [over, zero, -json_number_overflows_double_spec, -is_default_float_spec]
    · rename_i yes h; exact .bareLarge (h.mp yes)
    · rename_i no h _ z; exact .bare (fun o => no (h.mpr o)) (flipped z)
  | String text =>
    have small := short _ (.quoted text)
    have over := total_iff.mpr fun _ : True => total (overflows_exact text.bytes) small
    have zero := is_default_float_spec text.bytes
    have scan : ⦃⌜True⌝⦄ json.scan_number text.bytes ⟨0, by decide⟩ ⦃⇓ r => ⌜Scanned text.bytes.val 0 r⌝⦄ := by
      refine total_iff.mpr fun _ => ?_
      obtain ⟨r, run, _⟩ := JsonScanNumber.scan_number_spec text.bytes ⟨0, by decide⟩ (Nat.zero_le _)
      exact ⟨r, run, of_ok (number_any text.bytes _) trivial run⟩
    have ended {stop : Std.Usize} (h : Scanned text.bytes.val 0 (.Ok stop)) :
        Number text.bytes.val [] ↔ stop = text.bytes.len := by
      obtain ⟨first, room, read⟩ := h
      have len : text.bytes.len.val = text.bytes.val.length := by simp
      constructor
      · intro valid
        have := List.drop_eq_nil_iff.mp (Number.unique read valid)
        exact UScalar.val_inj (by omega)
      · rintro rfl
        unfold NumberAt at read
        rwa [len, List.drop_length] at read
    unfold request.json.validate_float
    refine cut (fun s : Str => s = text) (by mvcgen) fun s hs => ?_
    subst hs
    refine cut (fun b : Bool => b = true ↔ s = NotANumberText) (by mvcgen; simp [NotANumberText]) fun a ha => ?_
    refine arms (fun h => total_iff.mpr fun _ => ⟨_, rfl, .named (.inl (ha.mp h))⟩) fun na => ?_
    refine cut (fun b : Bool => b = true ↔ s = InfinityText) (by mvcgen; simp [InfinityText]) fun b hb => ?_
    refine arms (fun h => total_iff.mpr fun _ => ⟨_, rfl, .named (.inr (.inl (hb.mp h)))⟩) fun nb => ?_
    refine cut (fun b : Bool => b = true ↔ s = MinusInfinityText) (by mvcgen; simp [MinusInfinityText]) fun c hc => ?_
    refine arms (fun h => total_iff.mpr fun _ => ⟨_, rfl, .named (.inr (.inr (hc.mp h)))⟩) fun nc => ?_
    have other : ¬ NamedDouble s := by
      rintro (h | h | h)
      · exact na (ha.mpr h)
      · exact nb (hb.mpr h)
      · exact nc (hc.mpr h)
    refine cut (fun t : Slice Std.U8 => t = s.bytes) (by mvcgen) fun t ht => ?_
    subst ht
    refine cut _ scan fun r hr => ?_
    cases r with
    | Err e => exact total_iff.mpr fun _ => ⟨_, rfl, .quotedWrong other (.inl (hr []))⟩
    | Ok stop =>
      refine cut (fun n : Std.Usize => n = s.bytes.len) (by mvcgen) fun n hn => ?_
      subst hn
      refine arms (fun differ => total_iff.mpr fun _ => ⟨_, rfl, .quotedWrong other (.inl fun n => ?_)⟩) fun same => ?_
      · exact (bne_iff_ne.mp differ) ((ended hr).mp n)
      have number := (ended hr).mpr (by simpa using same)
      refine cut _ over fun b hb => ?_
      refine arms (fun h => total_iff.mpr fun _ => ⟨_, rfl, .quotedWrong other (.inr (hb.mp h))⟩) fun h => ?_
      refine cut _ zero fun z hz => ?_
      exact total_iff.mpr fun _ => ⟨_, rfl, .quoted other number (fun o => h (hb.mpr o)) (flipped hz)⟩
  | _ => exact total_iff.mpr fun _ => ⟨_, rfl, .malformed fun _ h => by cases h⟩

private theorem double_run (schema : descriptor.schema.Schema) (c : descriptor.schema.Column) (v : json.Value)
    (kind : c.kind.val = 1 ∨ c.kind.val = 2) {r} (run : request.json.validate_float v = .ok r) :
    request.json.decode_scalar schema c v = .ok (match r with
      | .Ok b => .Ok (.Word (if b then ⟨1, by decide⟩ else ⟨0, by decide⟩), c.explicit || (c.repeated || b))
      | .Err e => .Err e) := by
  cases c with
  | mk name jsonName number k type repeated oneof explicit utf8 delimited options =>
    obtain ⟨n, bound⟩ := k
    dsimp only at kind
    rcases kind with rfl | rfl <;>
    · change Bind.bind (request.json.validate_float _) (fun r => _) = _
      exact ran run (by
        rcases r with b | e
        · cases b <;> cases explicit <;> cases repeated <;> rfl
        · rfl)

theorem double_field_exact (schema : descriptor.schema.Schema) (c : descriptor.schema.Column) (v : json.Value)
    (kind : c.kind.val = 1 ∨ c.kind.val = 2) :
    ⦃⌜ShortValue v⌝⦄ request.json.decode_scalar schema c v ⦃⇓ r => ⌜DoubleField c v r⌝⦄ := by
  refine total_iff.mpr fun short => ?_
  obtain ⟨r, run, h⟩ := total (double_text_exact v) short
  refine ⟨_, double_run schema c v kind run, ?_⟩
  cases r with
  | Ok b => exact .value h (by cases b <;> rfl) (populated_or c b Iff.rfl)
  | Err e => exact .refused h

private theorem bytes_run (schema : descriptor.schema.Schema) (c : descriptor.schema.Column) (text : Str)
    (kind : c.kind.val = 12) {r} (run : request.json.decode_base64 text.bytes = .ok r) :
    request.json.decode_scalar schema c (.String text) = .ok (match r with
      | .Ok out => .Ok (.Bytes out, c.explicit || (c.repeated || !decide (out.val = [])))
      | .Err e => .Err e) := by
  cases c with
  | mk name jsonName number k type repeated oneof explicit utf8 delimited options =>
    obtain ⟨n, bound⟩ := k
    dsimp only at kind
    subst kind
    change Bind.bind (request.json.decode_base64 _) (fun r => _) = _
    exact ran run (by
      rcases r with b | e
      · have empty : alloc.vec.Vec.is_empty b = .ok (decide (b.val = [])) := by
          unfold alloc.vec.Vec.is_empty; cases h : b.val <;> simp [h]
        cases explicit <;> cases repeated <;> simp [core.result.Result.Insts.CoreOpsTry.branch, empty]
      · rfl)

theorem bytes_field_exact (schema : descriptor.schema.Schema) (c : descriptor.schema.Column) (v : json.Value)
    (kind : c.kind.val = 12) :
    ⦃⌜ShortValue v⌝⦄ request.json.decode_scalar schema c v ⦃⇓ r => ⌜BytesField c v r⌝⦄ := by
  refine total_iff.mpr fun short => ?_
  cases v with
  | String text =>
    have small := short _ (.quoted text)
    obtain ⟨r, run, h⟩ := total (JsonBase64.decode_base64_exact text.bytes) (by omega)
    refine ⟨_, bytes_run schema c text kind run, ?_⟩
    cases r with
    | Ok b => exact .value h (populated_or c _ (by simp))
    | Err e => exact .refused h
  | _ =>
    cases c with
    | mk name jsonName number k type repeated oneof explicit utf8 delimited options =>
      obtain ⟨n, bound⟩ := k
      dsimp only at kind
      subst kind
      exact ⟨_, rfl, .malformed (by intro t e; cases e)⟩

private theorem word_number {v : Int} {word : Std.U64} (range : InRange ⟨32, by decide⟩ false v)
    (stored : (word.val : Int) = v % 2 ^ bits ⟨32, by decide⟩) :
    (UScalar.hcast .I32 (UScalar.cast .U32 word)).val = v ∧ Word32 (UScalar.hcast .I32 (UScalar.cast .U32 word)) word := by
  have := word.bound
  have a : UScalarTy.U32.size = 4294967296 := by decide
  have b : IScalarTy.I32.half = 2147483648 := by decide
  have c : (2 : Int) ^ (32 - 1) = 2147483648 := by decide
  have d : (2 : Int) ^ 32 = 4294967296 := by decide
  simp only [InRange, bits, Word32, UScalar.hcast, UScalar.cast, IScalar.wrap, UScalar.wrap, a, b, c, d, ite_true,
    Bool.false_eq_true, ite_false] at *
  omega

private theorem number_word (n : Std.I32) : Word32 n (UScalar.cast .U64 (IScalar.hcast .U32 n)) := by
  have := n.bound
  have a : UScalarTy.U32.size = 4294967296 := by decide
  have b : IScalarTy.I32.half = 2147483648 := by decide
  have c : UScalarTy.U64.size = 18446744073709551616 := by decide
  have d : (2 : Int) ^ 32 = 4294967296 := by decide
  simp only [Word32, UScalar.cast, IScalar.hcast, UScalar.wrap, a, b, c, d] at *
  omega

theorem enum_field_exact (schema : descriptor.schema.Schema) [NameTables.Indexed schema] (c : descriptor.schema.Column) (v : json.Value)
    (kind : c.kind.val = 14) :
    ⦃⌜ShortValue v⌝⦄ request.json.decode_scalar schema c v ⦃⇓ r => ⌜EnumField schema c v r⌝⦄ := by
  refine total_iff.mpr fun short => total (P := True) ?_ trivial
  have same : request.json.decode_scalar schema c v = request.json.decode_enum schema c v := by
    cases c with
    | mk name jsonName number k type repeated oneof explicit utf8 delimited options =>
      obtain ⟨n, bound⟩ := k
      dsimp only at kind
      subst kind
      rfl
  rw [same]
  unfold request.json.decode_enum
  rcases named : c.type_name with _ | name
  · exact total_iff.mpr fun _ => ⟨_, rfl, .untyped named⟩
  simp only [alloc.string.String.deref, alloc.string.String.as_str, bind_ok]
  refine cut (fun o => o = EnumType schema name) (enum_type_spec schema name) fun o ho => ?_
  rcases found : EnumType schema name with _ | type
  · rw [ho, found]; exact total_iff.mpr fun _ => ⟨_, rfl, .unknown named found⟩
  rw [ho, found]
  have finish {n : Std.I32} {w : Std.U64} {b : Bool} (read : EnumValue name type v (.Ok n)) (word : Word32 n w)
      (is : b = true ↔ n.val ≠ 0) : ⦃⌜True⌝⦄ (if c.explicit
        then .ok (.Ok (.Word w, true))
        else if c.repeated then .ok (.Ok (.Word w, true)) else .ok (.Ok (.Word w, b)) : Aeneas.Bounded.Result ScalarResult)
      ⦃⇓ r => ⌜EnumField schema c v r⌝⦄ :=
    arms (fun e => total_iff.mpr fun _ => ⟨_, rfl, .value named found read word (by simp [Populated, e])⟩) fun e =>
      arms (fun p => total_iff.mpr fun _ => ⟨_, rfl, .value named found read word (by simp [Populated, p])⟩) fun p =>
        total_iff.mpr fun _ => ⟨_, rfl, .value named found read word (by simp [Populated, e, p, is])⟩
  have refuse {e} (read : EnumValue name type v (.Err e)) :
      ⦃⌜True⌝⦄ (.ok (.Err e) : Aeneas.Bounded.Result ScalarResult) ⦃⇓ r => ⌜EnumField schema c v r⌝⦄ :=
    total_iff.mpr fun _ => ⟨_, rfl, .refused named found read⟩
  have nonzero (n : Std.I32) : (n != (⟨0, by decide⟩ : Std.I32)) = true ↔ n.val ≠ 0 := by
    rw [bne_iff_ne]; exact ⟨fun h e => h (IScalar.val_inj e), fun h e => h (congrArg IScalar.val e)⟩
  cases v with
  | Null =>
    refine cut (fun b : Bool => b = true ↔ name = NullValueName) (by mvcgen; simp [NullValueName]) fun b hb => ?_
    refine arms (fun yes => ?_) fun no => refuse (.notNull fun h => no (hb.mpr h))
    have read : EnumValue name type .Null (.Ok ⟨0, by decide⟩) := .null (hb.mp yes) rfl
    have word : Word32 ⟨0, by decide⟩ ⟨0, by decide⟩ := rfl
    refine arms (fun e => total_iff.mpr fun _ => ⟨_, rfl, .value named found read word (by simp [Populated, e])⟩) fun e =>
      total_iff.mpr fun _ => ⟨_, rfl, .value named found read word (by simp [Populated, e])⟩
  | String text =>
    refine cut (fun o => o = EnumName type.values.val text) (enum_name_spec type.values text) fun o ho => ?_
    rcases known : EnumName type.values.val text with _ | n
    · rw [ho, known]; exact refuse (.unnamed known)
    rw [ho, known]
    exact finish (.named known) (number_word n) (nonzero n)
  | Number raw =>
    refine cut (fun r => IntegerText raw.val ⟨32, by decide⟩ false r)
      (total_iff.mpr fun _ => total (parse_integer_exact raw _ _) (short _ (.bare raw))) fun r hr => ?_
    cases hr with
    | malformed none => exact refuse (.outside none)
    | @value n word written range stored =>
      obtain ⟨is, holds⟩ := word_number range stored
      rw [← is] at written
      refine arms (fun closed => ?_) fun opened =>
        finish (.number written fun closed => (opened closed).elim) holds (nonzero _)
      refine cut (fun b => b = true ↔ EnumNumber type.values.val _) (enum_number_spec type.values _) fun b hb => ?_
      exact arms (fun yes => finish (.number written fun _ => hb.mp yes) holds (nonzero _)) fun no =>
        refuse (.unlisted written closed fun h => no (hb.mpr h))
  | _ => exact refuse (.malformed (fun h => by cases h) fun _ h => by cases h)

/-- Every scalar kind reads exactly the value written, or refuses it for the exact reason. -/
theorem scalar_exact (schema : descriptor.schema.Schema) [NameTables.Indexed schema] (c : descriptor.schema.Column) (v : json.Value) :
    ⦃⌜ShortValue v⌝⦄ request.json.decode_scalar schema c v ⦃⇓ r => ⌜Scalar schema c v r⌝⦄ := by
  refine total_iff.mpr fun short => ?_
  have take {Q : ScalarResult → Prop} (h : ⦃⌜ShortValue v⌝⦄ request.json.decode_scalar schema c v ⦃⇓ r => ⌜Q r⌝⦄)
      (is : ∀ r, Q r → Scalar schema c v r) : ∃ r, request.json.decode_scalar schema c v = .ok r ∧ Scalar schema c v r := by
    obtain ⟨r, run, q⟩ := total h short
    exact ⟨r, run, is r q⟩
  by_cases k1 : c.kind.val = 1 ∨ c.kind.val = 2
  · exact take (double_field_exact schema c v k1) fun _ => .double k1
  by_cases k2 : IntegerKind c.kind.val
  · exact take (integer_field_exact schema c v k2) fun _ => .integer k2
  by_cases k3 : c.kind.val = 8
  · exact take (total_iff.mpr fun _ => total (boolean_field_spec schema c v k3) trivial) fun _ => .boolean k3
  by_cases k4 : c.kind.val = 9
  · exact take (total_iff.mpr fun _ => total (text_field_spec schema c v k4) trivial) fun _ => .text k4
  by_cases k5 : c.kind.val = 12
  · exact take (bytes_field_exact schema c v k5) fun _ => .bytes k5
  by_cases k6 : c.kind.val = 14
  · exact take (enum_field_exact schema c v k6) fun _ => .enum k6
  have rest : c.kind.val < 1 ∨ c.kind.val = 10 ∨ c.kind.val = 11 ∨ 18 < c.kind.val := by
    unfold IntegerKind at k2; omega
  refine ⟨_, ?_, .unknown rest⟩
  unfold IntegerKind at k2
  have run : ⦃⌜True⌝⦄ request.json.decode_scalar schema c v ⦃⇓ r => ⌜r = .Err .UnknownType⌝⦄ := by
    unfold request.json.decode_scalar
    split
    all_goals first
      | (rename_i h; have := congrArg UScalar.val h; dsimp only at this; omega)
      | skip
    refine arms (fun a => arms (fun b => ?_) fun _ => arms (fun a => arms (fun b => ?_) fun _ => ?_) fun _ => ?_)
      fun _ => arms (fun a => arms (fun b => ?_) fun _ => ?_) fun _ => ?_
    all_goals first
      | exact total_iff.mpr fun _ => ⟨_, rfl, rfl⟩
      | (exfalso; have a : _ ≤ c.kind.val := a; have b : c.kind.val ≤ _ := b; dsimp only at a b; omega)
  obtain ⟨_, run, rfl⟩ := total run trivial
  exact run

end AuthzProof.ProtoJson
