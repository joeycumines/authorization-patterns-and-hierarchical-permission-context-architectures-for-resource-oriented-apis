import Generated

/-!
The text form of a call trace, and the values that both the compiled crate
and its translation can write in that form. Nothing here knows an
authorization rule: a value is a tree of constructors, numbers and bytes, and
an object that Rust keeps private is a numbered slot.
-/
open Aeneas.Bounded

namespace Replay

inductive Val where
  | num (value : Int)
  | bytes (value : ByteArray)
  | list (items : List Val)
  | con (name : String) (args : List Val)
  | slot (index : Nat)
deriving Inhabited

namespace Val

def unit : Val := .con "unit" []

def hex (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

/-- Printable ASCII stands for itself. Every other byte is two hex digits. -/
def writeBytes (out : String) (bs : ByteArray) : String :=
  (bs.foldl (init := out.push '"') fun out b =>
    if b == 34 || b == 92 then (out.push '\\').push (Char.ofNat b.toNat)
    else if 32 ≤ b && b < 127 then out.push (Char.ofNat b.toNat)
    else ((out ++ "\\x").push (hex (b.toNat / 16))).push (hex (b.toNat % 16))).push '"'

mutual
def write (out : String) : Val → String
  | .num n => out ++ toString n
  | .bytes b => writeBytes out b
  | .slot n => out ++ "#" ++ toString n
  | .list [] => out ++ "[]"
  | .list (x :: xs) => (writeRest (write (out.push '[') x) xs).push ']'
  | .con name [] => out ++ name
  | .con name (x :: xs) => (writeRest (out.push '(' ++ name) (x :: xs)).push ')'
def writeRest (out : String) : List Val → String
  | [] => out
  | x :: xs => writeRest (write (out.push ' ') x) xs
end

end Val

/-! ### Reading a line -/

/-- Files named by a trace, read before the line is evaluated. -/
abbrev Files := List (String × ByteArray)

inductive Token where
  | word (s : String)
  | bytes (b : ByteArray)
  | file (path : ByteArray)
  | mark (c : Char)

private def isWord (c : UInt8) : Bool :=
  c != 32 && c != 40 && c != 41 && c != 91 && c != 93 && c != 34

private def unhex (c : UInt8) : Option UInt8 :=
  if 48 ≤ c && c ≤ 57 then some (c - 48) else if 97 ≤ c && c ≤ 102 then some (c - 87) else none

private partial def quoted (s : ByteArray) (i : Nat) (out : ByteArray) :
    Except String (ByteArray × Nat) :=
  if h : i < s.size then
    match s[i] with
    | 34 => .ok (out, i + 1)
    | 92 => match s[i + 1]? with
      | some 120 => match (s[i + 2]?.bind unhex), (s[i + 3]?.bind unhex) with
        | some a, some b => quoted s (i + 4) (out.push (a * 16 + b))
        | _, _ => .error "invalid escape"
      | some c => quoted s (i + 2) (out.push c)
      | none => .error "invalid escape"
    | c => quoted s (i + 1) (out.push c)
  else .error "unterminated string"

private partial def scan (s : ByteArray) (i : Nat) (out : Array Token) :
    Except String (Array Token) := do
  if h : i < s.size then
    match s[i] with
    | 32 => scan s (i + 1) out
    | 34 => let (b, j) ← quoted s (i + 1) .empty; scan s j (out.push (.bytes b))
    | c =>
      if c == 64 && s[i + 1]? == some 34 then
        let (b, j) ← quoted s (i + 2) .empty; scan s j (out.push (.file b))
      else if !isWord c then scan s (i + 1) (out.push (.mark (Char.ofNat c.toNat)))
      else
        let rec stop (j : Nat) : Nat := if h : j < s.size then if isWord s[j] then stop (j + 1) else j else j
        let j := stop i
        scan s j (out.push (.word (String.fromUTF8! (s.extract i j))))
  else return out

def tokens (line : String) : Except String (Array Token) := scan line.toUTF8 0 #[]

private def atom (w : String) : Except String Val :=
  if w.startsWith "#" || w.startsWith "!" then
    match (w.drop 1).toNat? with
    | some n => .ok (.slot n)
    | none => .error s!"invalid slot {w}"
  else match w.toInt? with
    | some n => .ok (.num n)
    | none => .ok (.con w [])

mutual
private partial def item (files : Files) (ts : Array Token) (i : Nat) : Except String (Val × Nat) :=
  match ts[i]? with
  | some (.word w) => return (← atom w, i + 1)
  | some (.bytes b) => .ok (.bytes b, i + 1)
  | some (.file path) => match (String.fromUTF8? path).bind (List.lookup · files) with
    | some b => .ok (.bytes b, i + 1)
    | none => .error "unreadable file"
  | some (.mark '[') => do
    let (xs, j) ← items files ts (i + 1) ']' #[]
    return (.list xs, j)
  | some (.mark '(') => match ts[i + 1]? with
    | some (.word name) => do
      let (xs, j) ← items files ts (i + 2) ')' #[]
      return (.con name xs, j)
    | _ => .error "missing constructor"
  | _ => .error "unexpected end of a value"
private partial def items (files : Files) (ts : Array Token) (i : Nat) (close : Char)
    (out : Array Val) : Except String (List Val × Nat) :=
  match ts[i]? with
  | some (.mark c) => if c == close then .ok (out.toList, i + 1) else do
    let (x, j) ← item files ts i; items files ts j close (out.push x)
  | none => .error "unterminated list"
  | _ => do let (x, j) ← item files ts i; items files ts j close (out.push x)
end

/-- What becomes of an object in a result. -/
inductive Mode where
  /-- The caller owns it: it gets a slot. -/
  | keep
  /-- It is borrowed: only what its accessors show is written. -/
  | look
  /-- It is an argument of an outer call: it gets a slot until that returns. -/
  | temp
deriving BEq

structure Env (O : Type) where
  objects : Array O := #[]
  mode : Mode := .keep

/-- Evaluation with the live objects of one trace. -/
abbrev M (O : Type) := StateT (Env O) (Except String)

/-- One call: the function, the slot it updates in place, and its arguments.
    A function written `&f` returns a borrow. -/
structure Request where
  function : String
  mode : Mode
  updates : Option Nat
  args : List Val

def request (files : Files) (ts : Array Token) : Except String Request := do
  let some (Token.word function) := ts[0]? | throw "missing function"
  let updates := ts.findSome? fun
    | Token.word w => if w.startsWith "!" then (w.drop 1).toNat? else none
    | _ => none
  let rec go (i fuel : Nat) (out : Array Val) : Except String (List Val) := match fuel with
    | 0 => .ok out.toList
    | fuel + 1 => if i < ts.size then do
        let (x, j) ← item files ts i; go j fuel (out.push x)
      else .ok out.toList
  let args ← go 1 ts.size #[]
  if function.startsWith "&" then return ⟨(function.drop 1).toString, .look, updates, args⟩
  return ⟨function, .keep, updates, args⟩

/-- An argument can be a call, `(f a b)`, whose `Ok` or `some` is unwrapped,
    or an element of a list, `(at xs i)`. A borrowed value is named by the
    call that borrows it, so it never outlives its owner. -/
partial def resolve (call : String → List Val → M O Val) : Val → M O Val
  | .con "at" [xs, .num i] => do
    let .list xs ← resolve call xs | throw "only a list has elements"
    let some x := xs[i.toNat]? | throw "no such element"
    return x
  | .con name args => do
    let args ← args.mapM (resolve call)
    if !name.contains ':' then return .con name args
    match ← call name args with
    | .con "Ok" [x] | .con "some" [x] => return x
    | .con "Err" _ | .con "none" _ => throw s!"the argument {name} has no value"
    | x => return x
  | .list xs => return .list (← xs.mapM (resolve call))
  | v => return v

def Val.mapSlots (f : Nat → Nat) : Val → Val
  | .slot n => .slot (f n)
  | .con name xs => .con name (xs.map (mapSlots f))
  | .list xs => .list (xs.map (mapSlots f))
  | v => v

/-- Evaluate one request. Slots of its arguments' calls are not kept. -/
def Request.eval (r : Request) (call : String → Option Nat → List Val → M O Val) : M O Val := do
  let base := (← get).objects.size
  modify ({ · with mode := .temp })
  let args ← r.args.mapM (resolve (call · none))
  let temps := (← get).objects.size - base
  modify ({ · with mode := r.mode })
  let v ← call r.function r.updates args
  if temps == 0 then return v
  modify fun e => { e with objects := e.objects.extract 0 base ++ e.objects.extract (base + temps) e.objects.size }
  return v.mapSlots (· - temps)

/-! ### Encoding and decoding -/

class Enc (O α : Type) where
  enc : α → M O Val
class Dec (O α : Type) where
  dec : Val → M O α
export Enc (enc)
export Dec (dec)

/-- Give an object a slot. -/
def hold (x : O) : M O Val := do
  let e ← get
  set { e with objects := e.objects.push x }
  return .slot e.objects.size

/-- Write an object with a slot, a view or both, as its owner requires. -/
def place (slot : M O Val) (keeps : Bool) (view : Option (M O Val)) : M O Val := do
  match (← get).mode, view with
  | .temp, _ => slot
  | .look, none => return .con "_" []
  | .look, some view => view
  | .keep, none => slot
  | .keep, some view => do
    if !keeps then
      return ← view
    let n ← slot
    modify ({ · with mode := .look })
    let v ← view
    modify ({ · with mode := .keep })
    return .con "new" [n, v]

def Val.head : Val → String
  | .num _ => "a number" | .bytes _ => "bytes" | .list _ => "a list"
  | .con name xs => s!"{name}/{xs.length}" | .slot n => s!"slot {n}"

def unexpected (type : String) (v : Val) : M O α := throw s!"{v.head} is not a value of {type}"

/-- A panic or exhausted bound of the translation is never a result. -/
def run : Aeneas.Bounded.Result α → M O α
  | .ok x => pure x
  | .fail e => throw s!"the translation failed: {reprStr e}"
  | .exhausted => throw "the translation exhausted a bound"

instance : Enc O (UScalar t) := ⟨fun x => pure (.num x.val)⟩
instance : Dec O (UScalar t) := ⟨fun
  | .num (.ofNat n) => if h : n < t.size then pure ⟨n, h⟩ else throw "number out of range"
  | v => unexpected "an unsigned integer" v⟩
instance : Enc O (IScalar t) := ⟨fun x => pure (.num x.val)⟩
instance : Dec O (IScalar t) := ⟨fun
  | .num n => if h : -t.half ≤ n ∧ n < t.half then pure ⟨n, h⟩ else throw "number out of range"
  | v => unexpected "a signed integer" v⟩

instance : Enc O Bool := ⟨fun b => pure (.con (if b then "true" else "false") [])⟩
instance : Dec O Bool := ⟨fun
  | .con "true" [] => pure true | .con "false" [] => pure false | v => unexpected "bool" v⟩
instance : Enc O Unit := ⟨fun _ => pure .unit⟩
instance : Enc O PUnit := ⟨fun _ => pure .unit⟩

instance [Enc O α] : Enc O (Option α) := ⟨fun
  | none => pure (.con "none" []) | some x => return .con "some" [← enc x]⟩
instance [Dec O α] : Dec O (Option α) := ⟨fun
  | .con "none" [] => pure none | .con "some" [x] => return some (← dec x)
  | v => unexpected "Option" v⟩

instance [Enc O α] [Enc O β] : Enc O (α × β) := ⟨fun p =>
  return .con "pair" [← enc p.1, ← enc p.2]⟩
instance [Dec O α] [Dec O β] : Dec O (α × β) := ⟨fun
  | .con "pair" [a, b] => return (← dec a, ← dec b) | v => unexpected "a pair" v⟩

instance [Enc O α] [Enc O ε] : Enc O (Aeneas.Bounded.core.result.Result α ε) := ⟨fun
  | .Ok x => return .con "Ok" [← enc x] | .Err e => return .con "Err" [← enc e]⟩

def toSlice (xs : List α) : M O (Slice α) :=
  if h : xs.length < UScalarTy.Usize.size then pure ⟨xs, h⟩ else throw "list too long"

instance (priority := low) [Enc O α] : Enc O (Slice α) := ⟨fun s =>
  return .list (← s.val.mapM enc)⟩
instance (priority := low) [Dec O α] : Dec O (Slice α) := ⟨fun
  | .list xs => do toSlice (← xs.mapM dec) | v => unexpected "a slice" v⟩

instance : Enc O (Slice Std.U8) := ⟨fun s =>
  pure (.bytes (s.val.foldl (init := .empty) fun out b => out.push (.ofNat b.val)))⟩
/-- Bytes, `cat` of several or `repeat` of one. Descriptor sets concatenate, so one can name a
    file and go on from it, and a long input can be written as a count. -/
partial def contents : Val → M O ByteArray
  | .bytes b => pure b
  | .con "cat" parts => parts.foldlM (init := .empty) fun out part => return out ++ (← contents part)
  | .con "repeat" [.num (.ofNat n), part] => do
    let b ← contents part
    return n.fold (init := .empty) fun _ _ out => out ++ b
  | v => unexpected "bytes" v
instance : Dec O (Slice Std.U8) := ⟨fun v => do
  let b ← contents v
  toSlice (b.data.foldr (init := []) fun x xs => ⟨x.toNat, x.toNat_lt⟩ :: xs)⟩
instance : Enc O Str := ⟨fun s => enc s.bytes⟩
instance : Dec O Str := ⟨fun v => return ⟨← dec v⟩⟩

/-- A sink is given by its answers, `true` for success, and read back as the
    text of each write in order. -/
instance : Dec O core.fmt.Formatter := ⟨fun v => do
  let answers : List Bool ← match v with
    | .list xs => xs.mapM dec
    | v => unexpected "sink answers" v
  return ⟨answers.map fun ok => if ok then .Ok () else .Err (), []⟩⟩
instance : Enc O core.fmt.Formatter := ⟨fun f => return .list (← f.calls.mapM enc)⟩

end Replay
