import Replay.Table
import Aeneas.Bounded.LayoutCheck
import Std.Data.HashMap

/-!
Replays call traces of the Rust crate on its translation. The input is a call
on each line and the crate's `= value` on the next, which is passed over. The
output is a line for each call: `= value`, or `! reason` if it has none.
`reset` drops the objects of the last trace, `roster` lists what can be called
and `types` the shape of every value.
-/
open Replay

abbrev Call := Option Nat → List Val → M Table.Obj Val

structure State where
  objects : Array Table.Obj := #[]
  files : Files := []
  /-- Recent results of calls that read a file and no object. Interpreting the
      same descriptors for every trace would dominate a replay. -/
  known : Std.HashMap String (Val × Array Table.Obj) := {}

def answer (out : IO.FS.Stream) (r : Except String Val) : IO Unit := do
  match r with
  | .ok v => out.putStrLn (v.write "= ")
  | .error e => out.putStrLn ("! " ++ e.replace "\n" " ")
  out.flush

def step (fixtures : System.FilePath) (calls : Std.HashMap String Call) (line : String) (state : State) :
    IO (Except String Val × State) := do
  let mut state := state
  let .ok ts := tokens line | return (.error "unreadable line", state)
  let mut reads := false
  let mut closed := true
  for t in ts do
    match t with
    | .file path =>
      reads := true
      let some path := String.fromUTF8? path | return (.error "unreadable file", state)
      if (List.lookup path state.files).isNone then
        state := { state with files := (path, ← IO.FS.readBinFile (fixtures / path)) :: state.files }
    | .word w => if w.startsWith "#" || w.startsWith "!" then closed := false
    | _ => pure ()
  let .ok r := request state.files ts | return (.error "unreadable call", state)
  let call name updates args := match calls[name]? with
    | some f => f updates args
    | none => throw s!"unknown function {name}"
  if reads && closed then
    -- Slots in a remembered result count from the first new object.
    let (v, new) ← match state.known[line]? with
      | some known => pure known
      | none => match (r.eval call).run {} with
        | .ok (v, e) =>
          let known := if state.known.size < 64 then state.known else {}
          state := { state with known := known.insert line (v, e.objects) }
          pure (v, e.objects)
        | .error e => return (.error e, state)
    let base := state.objects.size
    return (.ok (v.mapSlots (· + base)), { state with objects := state.objects ++ new })
  match (r.eval call).run { objects := state.objects } with
  | .ok (v, e) => return (.ok v, { state with objects := e.objects })
  | .error e => return (.error e, state)

partial def serve (fixtures : System.FilePath) (calls : Std.HashMap String Call) (input output : IO.FS.Stream) (state : State) :
    IO Unit := do
  let line := (← input.getLine).trimAsciiEnd.toString
  if line.isEmpty then return
  if line.startsWith "=" then serve fixtures calls input output state
  else match line with
  | "reset" => serve fixtures calls input output { state with objects := #[] }
  | "roster" =>
    output.putStrLn (" ".intercalate (Table.table.toList.map (·.1)))
    output.flush; serve fixtures calls input output state
  | "types" =>
    for s in Table.shapes do output.putStrLn s
    output.putStrLn ""; output.flush; serve fixtures calls input output state
  | _ =>
    let (r, state) ← step fixtures calls line state
    answer output r
    serve fixtures calls input output state

/-- Lean gives its own threads a stack large enough for deep recursion over
    lists. The process's first thread has only the system's. -/
def main (args : List String) : IO Unit := do
  let [fixtures] := args | throw (.userError "usage: replay <fixture directory>")
  let calls := Std.HashMap.ofList Table.table.toList
  IO.ofExcept (← IO.wait (← IO.asTask (prio := .dedicated) do
    serve fixtures calls (← IO.getStdin) (← IO.getStdout) {}))

-- A `match` on a slice would read its compiled layout wrongly.
run_meta Aeneas.Bounded.Layout.check ``main
