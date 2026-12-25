module
public import AuthzProof.RequestTree
public import AuthzProof.Varint
public import AuthzProof.Binary
public import AuthzProof.Utf8

/-! Which bytes are a request, and which message they mean (§§4.1, 4.4).

    This is protobuf's own grammar, read recursively: a message is a run of
    records, and a record may hold a message. Rows are numbered in the order
    their messages first open, row zero being the request. Bytes that no rule
    reads are malformed, and the request is refused. -/

@[expose] public section
open Aeneas.Bounded authz
open scoped Classical

namespace AuthzProof.BinaryRules

abbrev Bytes := List Std.U8
abbrev Rows := List request.Row

/-! ## Numbers and tags -/

def little : Bytes → Nat
  | [] => 0
  | b :: bs => b.val + 256 * little bs

/-- The tag of a record: a field number and how its value is written. -/
def Tagged (input : Bytes) (number wire : Nat) (rest : Bytes) : Prop :=
  ∃ width tag, Varint.Spelling 0 input (.Ok (width, tag)) ∧ width ≤ 5 ∧ 8 ≤ tag ∧ tag < 2 ^ 32 ∧
    number = tag / 8 ∧ wire = tag % 8 ∧ rest = input.drop width

inductive Scalar : Nat → Bytes → Nat → Bytes → Prop
  | varint {input width v} : Varint.Spelling 0 input (.Ok (width, v)) → Scalar 0 input v (input.drop width)
  | fixed64 {bs rest} : bs.length = 8 → Scalar 1 (bs ++ rest) (little bs) rest
  | fixed32 {bs rest} : bs.length = 4 → Scalar 5 (bs ++ rest) (little bs) rest

def Sized (input body rest : Bytes) : Prop :=
  ∃ width, Varint.Spelling 0 input (.Ok (width, body.length)) ∧ input.drop width = body ++ rest

/-- The word a number is kept as: its declared width in two's complement, with zigzag undone. -/
def stored (kind raw : Nat) : Nat :=
  if kind = 5 ∨ kind = 13 ∨ kind = 14 then raw % 2 ^ 32
  else if kind = 8 then (if raw = 0 then 0 else 1)
  else if kind = 17 then (if raw % 2 = 0 then raw % 2 ^ 32 / 2 else 2 ^ 32 - 1 - raw % 2 ^ 32 / 2)
  else if kind = 18 then (if raw % 2 = 0 then raw / 2 else 2 ^ 64 - 1 - raw / 2)
  else raw

/-! ## The schema -/

/-- The first message type of this name. -/
def TypeAt (s : descriptor.schema.Schema) (name : Str) (i : Nat) : Prop :=
  s.messages.val.findIdx? (fun m => decide (m.name = name)) = some i

/-- The first field of this number. -/
def Declares (m : descriptor.schema.Message) (number : Nat) (c : descriptor.schema.Column) : Prop :=
  m.fields.val.find? (fun c => decide (c.number.val = number)) = some c

/-- A value of a closed enum that its declaration does not list is unknown data. -/
def Recognized (s : descriptor.schema.Schema) (c : descriptor.schema.Column) (n : Nat) (known : Prop) : Prop :=
  if c.kind.val = 14 then
    ∃ name e, c.type_name = some name ∧ s.enums.val.find? (fun e => decide (e.name = name)) = some e ∧
      (known ↔ e.closed = false ∨ ∃ v ∈ e.values.val, v.2.val % 2 ^ 32 = (n : Int))
  else known

/-- The type of a message field, and whether it is written as a group. Map entries never are. -/
def ChildType (s : descriptor.schema.Schema) (m : descriptor.schema.Message) (c : descriptor.schema.Column)
    (i : Nat) (group : Prop) : Prop :=
  ∃ name child, c.type_name = some name ∧ TypeAt s name i ∧ s.messages.val[i]? = some child ∧
    (group ↔ c.delimited = true ∧ m.map_entry = false ∧ child.map_entry = false)

/-- Entries a repeated field may hold: the items of a batch are fewer. -/
noncomputable def most (d : descriptor.Method) (row : Nat) (c : descriptor.schema.Column) : Nat :=
  if row = 0 ∧ ∃ b, d.batch = some b ∧ b.items = c.name then 1000 else 10000

/-! ## One field of a row -/

def blank (c : descriptor.schema.Column) : request.Field :=
  ⟨c.name, alloc.vec.Vec.new _, false, c.real_oneof, ⟨0, by decide⟩⟩

def emptyRow : request.Row := ⟨alloc.vec.Vec.new _, false⟩

/-- Find or add the field's place, and count one more entry of a repeated one. -/
def Slot (limit : Nat) (c : descriptor.schema.Column) (r r' : request.Row) (i : Nat) (f : request.Field) : Prop :=
  ∃ fields f₀,
    ((r.fields.val.findIdx? (fun f => decide (f.name = c.name)) = some i ∧ fields = r.fields.val) ∨
      (r.fields.val.findIdx? (fun f => decide (f.name = c.name)) = none ∧ i = r.fields.val.length ∧
        fields = r.fields.val ++ [blank c])) ∧
    fields[i]? = some f₀ ∧
    (if c.repeated then f₀.occurrences.val ≠ limit ∧ f.occurrences.val = f₀.occurrences.val + 1
      else f.occurrences = f₀.occurrences) ∧
    f.name = f₀.name ∧ f.values = f₀.values ∧ f.populated = f₀.populated ∧ f.oneof = f₀.oneof ∧
    r'.fields.val = fields.set i f ∧ r'.unknown = r.unknown

/-- Whether holding this value counts as setting the field. -/
def Present (c : descriptor.schema.Column) : request.Value → Prop
  | .Word n => c.explicit = true ∨ c.repeated = true ∨ n.val ≠ 0
  | .Bytes b => c.explicit = true ∨ c.repeated = true ∨ b.val ≠ []
  | .Message _ => True

/-- Store a value. A singular field keeps the last, a repeated one all, and a oneof only one member. -/
def Put (c : descriptor.schema.Column) (v : request.Value) (i : Nat) (r r' : request.Row) : Prop :=
  r'.unknown = r.unknown ∧ r'.fields.val.length = r.fields.val.length ∧
  ∀ j f, r.fields.val[j]? = some f → ∃ f', r'.fields.val[j]? = some f' ∧
    f'.name = f.name ∧ f'.oneof = f.oneof ∧ f'.occurrences = f.occurrences ∧
    if j = i then f'.values.val = (if c.repeated then f.values.val else []) ++ [v] ∧ (f'.populated = true ↔ Present c v)
    else if c.real_oneof.isSome ∧ f.oneof = c.real_oneof then f'.values.val = [] ∧ f'.populated = false
    else f' = f

def Marked (r r' : request.Row) : Prop := r'.fields = r.fields ∧ r'.unknown = true

/-- §4.5. An undeclared number of a closed enum is no value of the field, but the field counts as written: some runtimes
    keep the number, so a guard on the field must run. -/
def Undeclared (i : Nat) (r r' : request.Row) : Prop :=
  ∃ f, r.fields.val[i]? = some f ∧ r'.fields.val = r.fields.val.set i { f with populated := true } ∧ r'.unknown = true

/-! ## One record of a field that holds no message -/

section
variable (s : descriptor.schema.Schema) (limit : Nat) (c : descriptor.schema.Column)

def Number (raw : Nat) (r r' : request.Row) : Prop :=
  ∃ (n : Std.U64) (known : Prop) (r₁ : request.Row) (i : Nat) (f : request.Field),
    n.val = stored c.kind.val raw ∧ Slot limit c r r₁ i f ∧ Recognized s c n.val known ∧
    ((known ∧ Put c (.Word n) i r₁ r') ∨ (¬ known ∧ Undeclared i r₁ r'))

inductive Packed (wire : Nat) : Bytes → request.Row → request.Row → Prop
  | none {r} : Packed wire [] r r
  | more {input raw rest r r₁ r'} : input ≠ [] → Scalar wire input raw rest → Number s limit c raw r r₁ →
      Packed wire rest r₁ r' → Packed wire input r r'

/-- A record the field reads: alone, or for a repeated number also packed. -/
inductive Record (wire : Nat) (input rest : Bytes) (r r' : request.Row) : Prop
  | bytes {body : alloc.vec.Vec Std.U8} {r₁ i f} : Binary.WireEncoding c.kind.val (.Ok ⟨2, by decide⟩) → wire = 2 →
      Sized input body.val rest → Slot limit c r r₁ i f →
      (c.kind.val = 9 → c.verify_utf8 = true → Utf8Valid body.val) → Put c (.Bytes body) i r₁ r' → Record wire input rest r r'
  | packed {own : Std.U8} {body} : Binary.WireEncoding c.kind.val (.Ok own) → own.val ≠ 2 → c.repeated = true →
      wire = 2 → Sized input body rest → Packed s limit c own.val body r r' → Record wire input rest r r'
  | number {own : Std.U8} {raw} : Binary.WireEncoding c.kind.val (.Ok own) → own.val ≠ 2 → wire = own.val →
      Scalar wire input raw rest → Number s limit c raw r r' → Record wire input rest r r'
end

/-! ## A run of records -/

/-- Open the message of a field: the one it already holds if it is singular, otherwise a new row. -/
inductive Opens (limit : Nat) (c : descriptor.schema.Column) (row : Nat) (rs : Rows) : Rows → Nat → Prop
  | merges {r i f} {id : Std.Usize} : rs[row]? = some r → c.repeated = false → Slot limit c r r i f →
      f.values.val[0]? = some (.Message id) → Opens limit c row rs rs id.val
  | fresh {r r₁ r₂ i f} {id : Std.Usize} : rs[row]? = some r → Slot limit c r r₁ i f →
      (c.repeated = true ∨ ∀ id, f.values.val[0]? ≠ some (.Message id)) → id.val = rs.length →
      Put c (.Message id) i r₁ r₂ → Opens limit c row rs ((rs ++ [emptyRow]).set row r₂) id.val

/-- The type being read does not read this record: it has no such field, or writes it another way. -/
def Foreign (s : descriptor.schema.Schema) (type : Option Nat) (number wire : Nat) : Prop :=
  type = none ∨ ∃ i m, type = some i ∧ s.messages.val[i]? = some m ∧
    ((∀ c, ¬ Declares m number c) ∨ ∃ c, Declares m number c ∧
      ((c.kind.val = 11 ∧ ∃ j group, ChildType s m c j group ∧ wire ≠ if group then 3 else 2) ∨
        (c.kind.val ≠ 11 ∧ ∃ own : Std.U8, Binary.WireEncoding c.kind.val (.Ok own) ∧ wire ≠ own.val ∧
          ¬ (wire = 2 ∧ c.repeated = true))))

inductive Skip : Nat → Bytes → Bytes → Prop
  | number {wire input raw rest} : Scalar wire input raw rest → Skip wire input rest
  | bytes {input body rest} : Sized input body rest → Skip 2 input rest

/-- `Run type row closing input rest before after`: from `input`, read records of `type` into `row` until the
    group `closing` ends, leaving `rest`. Group zero is no group, and ends with the bytes. An unknown group
    has no type, and what it holds is unknown data of the row around it. -/
inductive Run (s : descriptor.schema.Schema) (d : descriptor.Method) :
    Option Nat → Nat → Nat → Bytes → Bytes → Rows → Rows → Prop
  | ends {type row rs} : Run s d type row 0 [] [] rs rs
  | closes {type row number input rest rs} : Tagged input number 4 rest → Run s d type row number input rest rs rs
  | field {i m row closing input number wire after after' rest c r r' rs rs'} :
      s.messages.val[i]? = some m → Tagged input number wire after → wire ≠ 4 → Declares m number c → c.kind.val ≠ 11 →
      rs[row]? = some r → Record s (most d row c) c wire after after' r r' →
      Run s d (some i) row closing after' rest (rs.set row r') rs' → Run s d (some i) row closing input rest rs rs'
  | message {i m row closing input number after body after' rest c j group k rs rs₁ rs₂ rs'} :
      s.messages.val[i]? = some m → Tagged input number 2 after → Declares m number c → c.kind.val = 11 →
      ChildType s m c j group → ¬ group → Sized after body after' → Opens (most d row c) c row rs rs₁ k →
      Run s d (some j) k 0 body [] rs₁ rs₂ → Run s d (some i) row closing after' rest rs₂ rs' →
      Run s d (some i) row closing input rest rs rs'
  | group {i m row closing input number after after' rest c j group k rs rs₁ rs₂ rs'} :
      s.messages.val[i]? = some m → Tagged input number 3 after → Declares m number c → c.kind.val = 11 →
      ChildType s m c j group → group → Opens (most d row c) c row rs rs₁ k →
      Run s d (some j) k number after after' rs₁ rs₂ → Run s d (some i) row closing after' rest rs₂ rs' →
      Run s d (some i) row closing input rest rs rs'
  | unknown {type row closing input number wire after after' rest r r' rs rs'} :
      Tagged input number wire after → wire ≠ 3 → wire ≠ 4 → Foreign s type number wire → Skip wire after after' →
      rs[row]? = some r → Marked r r' → Run s d type row closing after' rest (rs.set row r') rs' →
      Run s d type row closing input rest rs rs'
  | unknownGroup {type row closing input number after after' rest r r' rs rs₁ rs'} :
      Tagged input number 3 after → Foreign s type number 3 → rs[row]? = some r → Marked r r' →
      Run s d none row number after after' (rs.set row r') rs₁ → Run s d type row closing after' rest rs₁ rs' →
      Run s d type row closing input rest rs rs'

/-- The bytes are a request of this method, and mean this message. -/
def Reads (s : descriptor.schema.Schema) (d : descriptor.Method) (bytes : Bytes) (m : request.Message) : Prop :=
  bytes.length ≤ 4194304 ∧ ∃ i, TypeAt s d.input i ∧ Run s d (some i) 0 0 bytes [] [emptyRow] m.rows.val

end AuthzProof.BinaryRules
