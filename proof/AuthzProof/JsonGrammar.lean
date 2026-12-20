module
public import AuthzProof.Utf8

/-! What text is a JSON document, and which one (RFC 8259, with the size limits of §4.4).

A document is the list of its values, each after the values it contains, so its root is last. An array
holds the places of its items, and an object its names as written with the places of their values.
Names may repeat here; which names a message allows is for ProtoJSON to say. -/

@[expose] public section
open Aeneas.Bounded authz

namespace AuthzProof.JsonRules

abbrev Bytes := List Std.U8
abbrev Nodes := List json.Value

/-! ## Numbers -/

def Digit (b : Std.U8) : Prop := 48 ≤ b.val ∧ b.val ≤ 57
instance (b) : Decidable (Digit b) := inferInstanceAs (Decidable (_ ∧ _))

/-- What follows the digits at the front. -/
def digits (l : Bytes) : Bytes := l.dropWhile (fun b => decide (Digit b))

/-- A whole part without a leading zero. -/
inductive Whole : Bytes → Bytes → Prop
  | zero {z rest} : z.val = 48 → (∀ b t, rest = b :: t → ¬ Digit b) → Whole (z :: rest) rest
  | more {b rest} : Digit b → b.val ≠ 48 → Whole (b :: rest) (digits rest)

/-- A dot with at least one digit after it, if there is a dot. -/
inductive Fraction : Bytes → Bytes → Prop
  | none {l} : (∀ b t, l = b :: t → b.val ≠ 46) → Fraction l l
  | some {b l} : b.val = 46 → digits l ≠ l → Fraction (b :: l) (digits l)

inductive Sign (P : Std.U8 → Prop) : Bytes → Bytes → Prop
  | none {l} : (∀ b t, l = b :: t → ¬ P b) → Sign P l l
  | some {b l} : P b → Sign P (b :: l) l

/-- An `e` with at least one digit after its optional sign, if there is an `e`. -/
inductive Exponent : Bytes → Bytes → Prop
  | none {l} : (∀ b t, l = b :: t → b.val ≠ 101 ∧ b.val ≠ 69) → Exponent l l
  | some {b l m} : b.val = 101 ∨ b.val = 69 → Sign (fun b => b.val = 43 ∨ b.val = 45) l m → digits m ≠ m →
      Exponent (b :: l) (digits m)

/-- The longest number at the front, and what follows it. -/
def Number (l rest : Bytes) : Prop :=
  ∃ a b c, Sign (fun b => b.val = 45) l a ∧ Whole a b ∧ Fraction b c ∧ Exponent c rest

/-! ## Strings -/

/-- A hexadecimal digit and its value. -/
def Hex (b : Std.U8) (n : Nat) : Prop :=
  (48 ≤ b.val ∧ b.val ≤ 57 ∧ n = b.val - 48) ∨ (97 ≤ b.val ∧ b.val ≤ 102 ∧ n = b.val - 87) ∨
    (65 ≤ b.val ∧ b.val ≤ 70 ∧ n = b.val - 55)

/-- Four hexadecimal digits and the number they spell. -/
def Hex4 (l : Bytes) (n : Nat) (rest : Bytes) : Prop :=
  ∃ a b c d p q r s, l = a :: b :: c :: d :: rest ∧ Hex a p ∧ Hex b q ∧ Hex c r ∧ Hex d s ∧
    n = p * 4096 + q * 256 + r * 16 + s

/-- The UTF-8 bytes of a code point. -/
def utf8 (n : Nat) : List Nat :=
  if n < 0x80 then [n]
  else if n < 0x800 then [0xC0 + n / 64, 0x80 + n % 64]
  else if n < 0x10000 then [0xE0 + n / 4096, 0x80 + n / 64 % 64, 0x80 + n % 64]
  else [0xF0 + n / 262144, 0x80 + n / 4096 % 64, 0x80 + n / 64 % 64, 0x80 + n % 64]

/-- The character a one-letter escape stands for. -/
def Escape (b : Std.U8) (n : Nat) : Prop :=
  (b.val = 34 ∧ n = 34) ∨ (b.val = 92 ∧ n = 92) ∨ (b.val = 47 ∧ n = 47) ∨ (b.val = 98 ∧ n = 8) ∨
    (b.val = 102 ∧ n = 12) ∨ (b.val = 110 ∧ n = 10) ∨ (b.val = 114 ∧ n = 13) ∨ (b.val = 116 ∧ n = 9)

/-- The inside of a string up to its closing quote, the bytes it stands for, and what follows. -/
inductive Chars : Bytes → List Nat → Bytes → Prop
  | close {q rest} : q.val = 34 → Chars (q :: rest) [] rest
  | plain {b l out rest} : 32 ≤ b.val → b.val ≠ 34 → b.val ≠ 92 → Chars l out rest → Chars (b :: l) (b.val :: out) rest
  | escape {s e l n out rest} : s.val = 92 → Escape e n → Chars l out rest → Chars (s :: e :: l) (n :: out) rest
  | unicode {s u l n m out rest} : s.val = 92 → u.val = 117 → Hex4 l n m → ¬ (0xD800 ≤ n ∧ n ≤ 0xDFFF) →
      Chars m out rest → Chars (s :: u :: l) (utf8 n ++ out) rest
  | pair {s u l hi m s' u' l' lo m' out rest} : s.val = 92 → u.val = 117 → Hex4 l hi m → 0xD800 ≤ hi → hi ≤ 0xDBFF →
      m = s' :: u' :: l' → s'.val = 92 → u'.val = 117 → Hex4 l' lo m' → 0xDC00 ≤ lo → lo ≤ 0xDFFF →
      Chars m' out rest → Chars (s :: u :: l) (utf8 (0x10000 + (hi - 0xD800) * 1024 + (lo - 0xDC00)) ++ out) rest

/-- A quoted string and its text. -/
def Quoted (l : Bytes) (t : name.Text) (rest : Bytes) : Prop :=
  ∃ q m, l = q :: m ∧ q.val = 34 ∧ Chars m (t.val.map UScalar.val) rest ∧ Utf8Valid t.val

/-! ## Values -/

def Space (b : Std.U8) : Prop := b.val = 32 ∨ b.val = 9 ∨ b.val = 10 ∨ b.val = 13
instance (b) : Decidable (Space b) := inferInstanceAs (Decidable (_ ∨ _))

/-- What follows the white space at the front. -/
def trim (l : Bytes) : Bytes := l.dropWhile (fun b => decide (Space b))

/-- `l` begins with these characters, and `rest` follows them. -/
def Word (word : List Nat) (l rest : Bytes) : Prop := ∃ w, w.map UScalar.val = word ∧ l = w ++ rest

/-- A value that contains no other, other than an empty array or object. -/
inductive Leaf (l : Bytes) : json.Value → Bytes → Prop
  | string {t rest} : Quoted l t rest → Leaf l (.String t) rest
  | null {rest} : Word [110, 117, 108, 108] l rest → Leaf l .Null rest
  | yes {rest} : Word [116, 114, 117, 101] l rest → Leaf l (.Bool true) rest
  | no {rest} : Word [102, 97, 108, 115, 101] l rest → Leaf l (.Bool false) rest
  | number {raw : alloc.vec.Vec Std.U8} {rest} : Number l rest → l = raw.val ++ rest → Leaf l (.Number raw) rest

/-- A name and its colon, up to the value. -/
def Named (l : Bytes) (t : name.Text) (rest : Bytes) : Prop :=
  ∃ a c m, Quoted l t a ∧ trim a = c :: m ∧ c.val = 58 ∧ rest = trim m

/-- What is being read: a value, or the rest of an array or object after one of its values. -/
inductive Part where
  | value
  | items (soFar : alloc.vec.Vec Std.Usize)
  | members (soFar : alloc.vec.Vec (name.Text × Std.Usize))

/-- `Parse part depth l before rest after`: from `l`, inside `depth` open arrays and objects, read `part` and
    stop at `rest`, adding the values it contains to `before`. -/
inductive Parse (limit : Nat) : Part → Nat → Bytes → Nodes → Bytes → Nodes → Prop
  | leaf {d l v rest ns} : Leaf l v rest → Parse limit .value d l ns rest (ns ++ [v])
  | noItems {d b l e rest ns} : b.val = 91 → d < 64 → trim l = e :: rest → e.val = 93 →
      Parse limit .value d (b :: l) ns rest (ns ++ [.Array (alloc.vec.Vec.new _)])
  | items {d b l m rest ns₀ ns₁ ns₂ first} {one : alloc.vec.Vec Std.Usize} : b.val = 91 → d < 64 → 0 < limit →
      (∀ e t, trim l = e :: t → e.val ≠ 93) → Parse limit .value (d + 1) (trim l) ns₀ m ns₁ →
      first.val + 1 = ns₁.length → one.val = [first] → Parse limit (.items one) d m ns₁ rest ns₂ →
      Parse limit .value d (b :: l) ns₀ rest ns₂
  | lastItem {d l b rest ns} {xs : alloc.vec.Vec Std.Usize} : trim l = b :: rest → b.val = 93 →
      Parse limit (.items xs) d l ns rest (ns ++ [.Array xs])
  | nextItem {d l b m a rest ns₀ ns₁ ns₂ next} {xs ys : alloc.vec.Vec Std.Usize} : trim l = b :: m → b.val = 44 →
      xs.val.length < limit → Parse limit .value (d + 1) (trim m) ns₀ a ns₁ → next.val + 1 = ns₁.length →
      ys.val = xs.val ++ [next] → Parse limit (.items ys) d a ns₁ rest ns₂ → Parse limit (.items xs) d l ns₀ rest ns₂
  | noMembers {d b l e rest ns} : b.val = 123 → d < 64 → trim l = e :: rest → e.val = 125 →
      Parse limit .value d (b :: l) ns rest (ns ++ [.Object (alloc.vec.Vec.new _)])
  | members {d b l t k m rest ns₀ ns₁ ns₂ first} {one : alloc.vec.Vec (name.Text × Std.Usize)} : b.val = 123 → d < 64 →
      Named (trim l) t k → Parse limit .value (d + 1) k ns₀ m ns₁ →
      first.val + 1 = ns₁.length → one.val = [(t, first)] → Parse limit (.members one) d m ns₁ rest ns₂ →
      Parse limit .value d (b :: l) ns₀ rest ns₂
  | lastMember {d l b rest ns} {xs : alloc.vec.Vec (name.Text × Std.Usize)} : trim l = b :: rest → b.val = 125 →
      Parse limit (.members xs) d l ns rest (ns ++ [.Object xs])
  | nextMember {d l b m t k a rest ns₀ ns₁ ns₂ next} {xs ys : alloc.vec.Vec (name.Text × Std.Usize)} :
      trim l = b :: m → b.val = 44 → xs.val.length < 4096 → Named (trim m) t k →
      Parse limit .value (d + 1) k ns₀ a ns₁ → next.val + 1 = ns₁.length → ys.val = xs.val ++ [(t, next)] →
      Parse limit (.members ys) d a ns₁ rest ns₂ → Parse limit (.members xs) d l ns₀ rest ns₂

/-- The bytes are one JSON document with arrays of at most `limit` items, and it is `doc`. -/
def Reads (limit : Nat) (bytes : Bytes) (doc : json.Document) : Prop :=
  bytes.length ≤ 4194304 ∧ Utf8Valid bytes ∧ ∃ rest, Parse limit .value 0 (trim bytes) [] rest doc.nodes.val ∧
    trim rest = [] ∧ doc.root.val + 1 = doc.nodes.val.length
end AuthzProof.JsonRules
