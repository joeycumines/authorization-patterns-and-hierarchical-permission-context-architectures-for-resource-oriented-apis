import Lean
import Replay.Codec

/-!
`replay_bridge` derives the whole bridge from the translation: a codec for
each public value type, one constructor per object type, and one entry per
public function. An entry decodes the arguments, calls the generated function
and encodes its result, so there is no list of functions or fields to keep in
step with the Rust.

A type with private state is declared as one of
* `slot T`: kept by number and never written out;
* `both T [f, …]`: kept, and written as the results of its accessors `f, …`;
* `view T [f, …]`: written like that, and never kept past one call.
-/
open Lean Elab Command Meta

namespace Replay.Derive

/-- `authz::policy::{impl core::clone::Clone for authz::policy::Rule}::clone`
    becomes `policy::Rule::Clone::clone`. Aeneas prints Rust paths with the
    module of the `impl`; name the type instead, as Rust callers do. -/
def rustKey (path : String) : String := Id.run do
  let strip (s : String) : String := ((s.splitOn "<").head!.replace "authz::" "").trimAscii.toString
  match path.splitOn "::{" with
  | [_, rest] =>
    let parts := rest.splitOn "}::"
    let (head, method) := (parts.head!, "}::".intercalate parts.tail!)
    let head := if head.startsWith "impl " then (head.drop 5).toString else head
    match head.splitOn " for " with
    | [trait, type] =>
      let trait := ((trait.splitOn "<").head!.splitOn "::").getLast!
      return s!"{strip type}::{trait}::{method}"
    | _ => return s!"{strip head}::{method}"
  | _ => return path.replace "authz::" ""

structure Function where
  key : String
  name : Name
  args : Array Expr
  result : Expr
  fallible : Bool

/-- The authz types a signature needs codecs for, dependencies first, or
    `none` if some part of it has no text form. -/
partial def codecTypes (objects : NameSet) (e : Expr) (stack : List Name) (acc : Array Name) :
    MetaM (Option (Array Name)) := do
  let e ← whnfR e
  let f := e.getAppFn
  let .const n _ := f | return none
  let all (es : Array Expr) := do
    let mut acc := acc
    for x in es do
      let some next ← codecTypes objects x stack acc | return none
      acc := next
    return some acc
  if [``Aeneas.Bounded.UScalar, ``Aeneas.Bounded.IScalar, ``Aeneas.Bounded.Str, ``Bool, ``Unit,
      ``PUnit, ``Aeneas.Bounded.core.fmt.Formatter].contains n then return some acc
  if [``Aeneas.Bounded.Slice, ``Option, ``Prod, ``Aeneas.Bounded.core.result.Result].contains n then
    return ← all e.getAppArgs
  if !(`authz).isPrefixOf n || !e.getAppArgs.isEmpty then return none
  if objects.contains n || acc.contains n then return some acc
  if stack.contains n then return none
  let some (.inductInfo info) := (← getEnv).find? n | return none
  let mut acc := acc
  for c in info.ctors do
    let some next ← forallTelescope (← getConstInfo c).type fun xs _ => do
        let mut acc := acc
        for x in xs do
          let some next ← codecTypes objects (← inferType x) (n :: stack) acc | return none
          acc := next
        return some acc
      | return none
    acc := next
  return some (acc.push n)

def command (text : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command text "<replay_bridge>" with
  | .ok stx => elabCommand stx
  | .error e => throwError "{e}\n{text}"

def last (n : Name) : String := n.componentsRev.head!.toString (escape := false)

def vars (prefix_ : String) (n : Nat) : List String := (List.range n).map fun i => s!"{prefix_}{i}"

/-- Generate the codecs of one structure or enumeration. -/
def codec (type : Name) : CommandElabM String := do
  let some (.inductInfo info) := (← getEnv).find? type | throwError "not a type: {type}"
  let env ← getEnv
  let mut enc := ""
  let mut dec := ""
  let mut shape := #[]
  for c in info.ctors do
    let .ctorInfo ctor ← getConstInfo c | throwError "not a constructor: {c}"
    let label := if isStructure env type then last type else last c
    let xs := vars "a" ctor.numFields
    let args := " ".intercalate xs
    enc := enc ++ s!"\n  | @{c} {args} => do return .con \"{label}\" [{", ".intercalate (xs.map (s!"← Replay.enc {·}"))}]"
    dec := dec ++ s!"\n  | .con \"{label}\" [{", ".intercalate xs}] => do return @{c} {" ".intercalate (xs.map (s!"(← Replay.dec {·})"))}"
    let fields := if isStructure env type
      then (getStructureFields env type).toList.map (·.toString (escape := false))
      else xs.map fun _ => "_"
    shape := shape.push s!"{label}({",".intercalate fields})"
  command s!"instance : Replay.Enc Obj {type} := ⟨fun{enc}⟩"
  command s!"instance : Replay.Dec Obj {type} := ⟨fun{dec}\n  | v => Replay.unexpected \"{type}\" v⟩"
  return s!"{type} {"|".intercalate shape.toList}"

def functions (objects : NameSet) : CommandElabM (Array Function × Array Name × Array String) := do
  let text ← IO.FS.readFile ".lake/translation/translation.json"
  let json ← ofExcept (Json.parse text)
  let entries ← ofExcept (json.getObjVal? "functions" >>= Json.getArr?)
  let mut out := #[]
  let mut types := #[]
  let mut skipped := #[]
  for entry in entries do
    unless (entry.getObjValAs? Bool "is_local").toOption == some true do continue
    let name := (← ofExcept (entry.getObjValAs? String "lean_name")).toName
    let some info := (← getEnv).find? name | continue
    let some doc ← findDocString? (← getEnv) name | continue
    if (doc.splitOn "Visibility: public").length < 2 then continue
    if (name.toString.splitOn "_loop").length > 1 then continue
    let key := rustKey (← ofExcept (entry.getObjValAs? String "rust_name"))
    let known := types
    let found ← liftTermElabM <| forallTelescope info.type fun xs r => do
      let mut acc := known
      let mut args := #[]
      for x in xs do
        let t ← inferType x
        let some next ← codecTypes objects t [] acc | return none
        acc := next; args := args.push t
      let (fallible, r) := if r.isAppOfArity ``Aeneas.Bounded.Result 1 then (true, r.appArg!) else (false, r)
      let some next ← codecTypes objects r [] acc | return none
      return some ({ key, name, args, result := r, fallible }, next)
    match found with
    | some (f, next) => out := out.push f; types := next
    | none => skipped := skipped.push key
  return (out, types, skipped)

syntax object := ident ident ("[" ident,* "]")?
syntax "replay_bridge" object* : command

structure Object where
  type : Name
  keeps : Bool
  view : Option (Array String)

def typeKey (type : Name) : String :=
  "::".intercalate ((type.components.drop 1).map (·.toString (escape := false)))

elab_rules : command
  | `(replay_bridge $items:object*) => do
    let mut objects : Array Object := #[]
    for item in items do
      let `(object| $kind:ident $type:ident $[[$accessors,*]]?) := item | throwUnsupportedSyntax
      let type ← liftCoreM (realizeGlobalConstNoOverloadWithInfo type.raw)
      let view := accessors.map (·.getElems.map (·.getId.toString (escape := false)))
      let keeps ← match kind.getId with
        | `slot => pure true | `both => pure true | `view => pure false
        | k => throwError "unknown kind {k}"
      objects := objects.push { type, keeps, view }
    let numbered := objects.toList.zipIdx
    command s!"inductive Obj where{"".intercalate (numbered.map fun (o, i) => s!"\n  | o{i} : {o.type} → Obj")}"
    let set := objects.foldl (·.insert ·.type) {}
    let (fs, types, skipped) ← functions set
    let mut shapes := #[]
    let mut done : NameSet := {}
    for (o, i) in numbered do
      let mut view := "none"
      if let some accessors := o.view then
        let mut body := ""
        for a in accessors do
          let key := s!"{typeKey o.type}::{a}"
          let some f := fs.find? (·.key == key) | throwError "no public function {key}"
          let some needed ← liftTermElabM (codecTypes set f.result [] #[]) | throwError "no text form for {key}"
          for t in needed do
            unless done.contains t do
              done := done.insert t
              shapes := shapes.push (← codec t)
          let call := if f.fallible then s!"← Replay.run (@{f.name} x)" else s!"@{f.name} x"
          body := body ++ s!"\n  let r := {call}\n  let out := out.push (← Replay.enc r)"
        command s!"partial def view{i} (x : {o.type}) : Replay.M Obj Replay.Val := do
  let _self : Replay.Enc Obj {o.type} := ⟨view{i}⟩
  let _ := x
  let out : Array Replay.Val := #[]{body}
  return .con \"{last o.type}\" out.toList"
        shapes := shapes.push s!"{o.type} {last o.type}({",".intercalate accessors.toList})"
        view := s!"(some (view{i} x))"
      command s!"instance : Replay.Enc Obj {o.type} := ⟨fun x => Replay.place (Replay.hold (.o{i} x)) {o.keeps} {view}⟩"
      command s!"instance : Replay.Dec Obj {o.type} := ⟨fun
  | .slot n => do
    match (← get).objects[n]? with
    | some (.o{i} x) => return x
    | _ => throw s!\"slot \{n} is not a live {o.type}\"
  | v => Replay.unexpected \"{o.type}\" v⟩"
    for t in types do
      unless done.contains t do shapes := shapes.push (← codec t)
    let index (e : Expr) : Option Nat := e.constName?.bind fun n => numbered.findSome? fun (o, i) => if o.type == n then some i else none
    let mut table := #[]
    for (f, i) in fs.toList.zipIdx do
      let xs := vars "a" f.args.size
      let decode := "".intercalate (xs.map fun x => s!"    let {x} ← Replay.dec {x}\n")
      let call := s!"@{f.name} {" ".intercalate xs}"
      let call := if f.fallible then s!"← Replay.run ({call})" else call
      let store (k : Nat) (r : String) := s!"modify fun e => \{ e with objects := e.objects.setIfInBounds n (.o{k} {r}) }"
      let update := match index f.result with
        | some k => s!"do {store k "r"}; return .unit"
        | none => match f.result.isAppOfArity ``Prod 2, index f.result.appArg! with
          | true, some k => s!"do {store k "r.2"}; Replay.enc r.1"
          | _, _ => ""
      let finish := if update.isEmpty
        then "    if updates.isSome then throw \"this call does not update an object\"\n    Replay.enc r"
        else s!"    match updates with\n    | none => Replay.enc r\n    | some n => {update}"
      command s!"def call{i} (updates : Option Nat) : List Replay.Val → Replay.M Obj Replay.Val
  | [{", ".intercalate xs}] => do
{decode}    let r := {call}
{finish}
  | _ => throw \"wrong number of arguments\""
      table := table.push s!"(\"{f.key}\", call{i})"
    -- One array literal of this size would be elaborated as one term.
    let chunk := 64
    let parts := (table.size + chunk - 1) / chunk
    for p in [0:parts] do
      command s!"def part{p} : Array (String × (Option Nat → List Replay.Val → Replay.M Obj Replay.Val)) := #[{",\n  ".intercalate (table.extract (p * chunk) ((p + 1) * chunk)).toList}]"
    command s!"def table := #[{", ".intercalate ((List.range parts).map (s!"part{·}"))}].flatten"
    command s!"def shapes : Array String := #[{", ".intercalate (shapes.toList.map (·.quote))}]"
    unless skipped.isEmpty do throwError "public functions without a text form: {skipped}"

end Replay.Derive
