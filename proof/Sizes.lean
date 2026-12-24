import Suite.Catalog

/-! One input of a chosen size through a generated entry point, reduced by the kernel in a process of its own. The
    command fails unless the call returns the answer stated here for that size. `gmake proof.sizes` names the inputs,
    and prints the kernel, the time and the memory that each took.

    Each workload is a function of the size alone. The kernel builds the input as well, which costs little beside
    reading it. What one size takes says nothing about a larger one that was not run. A size over a limit of the library is
    refused, so its check fails: a batch holds 1,000 requests, a query 1,024 anchors and an array 10,000 items. -/

open Aeneas.Bounded authz
namespace Sizes
set_option Elab.async false
set_option maxRecDepth 1000000000
set_option maxHeartbeats 0

/-! ## Inputs -/

theorem few (n : Nat) (h : n < 1000000 := by decide) : n < UScalarTy.Usize.size := Nat.lt_trans h (by decide)
def one {α : Type} (x : α) : Slice α := ⟨[x],few 1⟩
def nil {α : Type} : Slice α := ⟨[],few 0⟩
/-- The slice of a list that fits one, and nothing otherwise, which no workload accepts. -/
def slice {α : Type} (xs : List α) : Slice α :=
  if h : xs.length < UScalarTy.Usize.size then Slice.window xs xs.length rfl h else nil
def byte (n : Nat) : Std.U8 := UScalar.wrap .U8 n
/-- `item 0`, …, `item (n - 1)` before `rest`. -/
noncomputable def each {α : Type} (item : Nat → List α) (rest : List α) (n : Nat) : List α :=
  Nat.rec (fun _ => rest) (fun _ more k => item k ++ more (k + 1)) n 0
noncomputable def copies {α : Type} (item : List α) (n : Nat) : List α := each (fun _ => item) [] n
def letter (n : Nat) : Std.U8 := byte (97 + n % 26)
/-- Five letters that no smaller number spells. -/
def spell (n : Nat) : List Std.U8 := [letter (n / 456976),letter (n / 17576),letter (n / 676),letter (n / 26),letter n]
def varint (n : Nat) : List Std.U8 :=
  if n < 128 then [byte n] else if n < 16384 then [byte (n % 128 + 128),byte (n / 128)]
  else if n < 2097152 then [byte (n % 128 + 128),byte (n / 128 % 128 + 128),byte (n / 16384)]
  else [byte (n % 128 + 128),byte (n / 128 % 128 + 128),byte (n / 16384 % 128 + 128),byte (n / 2097152)]
/-- A length-delimited field whose value has the length given. -/
def field (tag length : Nat) (value : List Std.U8) : List Std.U8 := byte tag :: (varint length ++ value)

def teamName : List Std.U8 := (b%"companies/A/teams/B").val
/-- A widget of the team, 33 bytes long. -/
def widgetName (n : Nat) : List Std.U8 := (b%"companies/A/teams/B/widgets/").val ++ spell n
def named (path : List Std.U8) (segments : List (List Std.U8)) : name.Name :=
  ⟨⟨slice path⟩,slice (segments.map fun s => ⟨slice s⟩)⟩
def team : name.Name := ⟨t%"companies/A/teams/B",⟨[t%"companies",t%"A",t%"teams",t%"B"],few 4⟩⟩
def widget (n : Nat) : name.Name :=
  named (widgetName n) [(b%"companies").val,(b%"A").val,(b%"teams").val,(b%"B").val,(b%"widgets").val,spell n]

/-! ## A service and its answers -/

def grant (resource : name.Name) (op : descriptor.AccessClass) : policy.Grant :=
  ⟨resource,.Selectors (one ⟨.Exact Suite.widgetType,.Class op⟩),.Permit,.Unrestricted,none,false,false⟩
/-- What Alice may do, and what other people may. -/
def policyOf (others : List policy.document.Assignment) : policy.document.Policy :=
  ⟨nil,slice (⟨.Subject t%"alice",grant team .Read⟩ :: ⟨.Subject t%"alice",grant team .Update⟩ :: others),nil,nil,nil,nil,nil⟩
def handlers : server.Handlers := ⟨nil,nil,one t%"suite.v1.WidgetService/SearchWidgets",nil,nil,nil⟩

def pinned (policy_ : policy.document.Policy) : Result (Option server.Pin) := do
  match ← store.Store.new Suite.expected policy_ (.Indexed .GrantShaped none) with
  | .Err _ => return none
  | .Ok store => match ← server.Server.register store handlers .FailClosed with
    | .Err _ => return none
    | .Ok srv => match ← server.Caller.new ⟨t%"alice",t%"alice/1"⟩ with
      | .Err _ => return none
      | .Ok alice => match ← server.Server.pin srv alice t%"r1" with
        | .Err _ => return none
        | .Ok pin => return some pin

/-- Answer every read with a widget that exists, for as many rows as the call can have. -/
def finish : List name.Name → server.flow.Step → Result (Option server.flow.Ready)
  | _,.Ready ready => return some ready
  | [],.Pending _ => return none
  | row :: rows,.Pending work => do
    match ← server.flow.Pending.resume work (.Row ⟨row,t%"r1",.Member (← policy.Facts.unknown)⟩) with
    | .Err _ => return none
    | .Ok step => finish rows step

/-- The number of effects that a call may have, or none where it is refused. -/
def effects (others : List policy.document.Assignment) (rpc : Str) (rows : List name.Name) (body : List Std.U8)
    (encode : Str → Slice Std.U8 → Result request.Call := request.Call.protobuf) : Option Nat :=
  let run : Result (Option Nat) := do
    match ← pinned (policyOf others) with
    | none => return none
    | some pin => match ← server.point.Pin.authorize pin (← encode rpc (slice body)) with
      | .Err _ => return none
      | .Ok step => match ← finish rows step with
        | none => return none
        | some ready => return if ready.failed.val.isEmpty then some ready.effects.val.length else none
  match run with | .ok n => n | _ => none

/-! ## Workloads -/

/-- A record of `n` fields, two bytes each. -/
noncomputable def record (n : Nat) : Bool :=
  match wire.decode (slice (copies [byte 8,byte 1] n)) .Message with | .ok (.Ok fields) => fields.val.length == n | _ => false
/-- `n` bytes of UTF-8. -/
noncomputable def text (n : Nat) : Bool :=
  match core.str.converts.from_utf8 (slice (copies [byte 97] n)) with | .ok (.Ok s) => s.bytes.val.length == n | _ => false
/-- A JSON array of `n` numbers, and one of `n` objects. -/
noncomputable def numbers (n : Nat) : Bool :=
  match json.parse (slice (byte 91 :: byte 48 :: (copies [byte 44,byte 48] (n - 1) ++ [byte 93]))) false with
  | .ok (.Ok doc) => doc.nodes.val.length == n + 1
  | _ => false
noncomputable def objects (n : Nat) : Bool :=
  match json.parse (slice (byte 91 :: ((b%"{\"a\":0}").val ++ (copies (b%",{\"a\":0}").val (n - 1) ++ [byte 93])))) false with
  | .ok (.Ok doc) => doc.nodes.val.length == 2 * n + 1
  | _ => false
/-- An empty JSON array behind `n` spaces, and a JSON string of `n` letters. -/
noncomputable def spaces (n : Nat) : Bool :=
  match json.parse (slice (copies [byte 32] n ++ [byte 91,byte 93])) false with | .ok (.Ok doc) => doc.nodes.val.length == 1 | _ => false
noncomputable def letters (n : Nat) : Bool :=
  match json.parse (slice (byte 34 :: (copies [byte 97] n ++ [byte 34]))) false with | .ok (.Ok doc) => doc.nodes.val.length == 1 | _ => false

/-- One widget read by a request that carries a note of `n` bytes. -/
noncomputable def note (n : Nat) : Bool :=
  effects [] t%"suite.v1.WidgetService/GetWidget" [widget 0]
    (field 10 33 (widgetName 0) ++ field 82 n (copies [byte 97] n)) == some 1
/-- The same request in ProtoJSON. -/
noncomputable def note_json (n : Nat) : Bool :=
  effects [] t%"suite.v1.WidgetService/GetWidget" [widget 0]
    ((b%"{\"name\":\"").val ++ (widgetName 0 ++ ((b%"\",\"note\":\"").val ++ (copies [byte 97] n ++ (b%"\"}").val)))) request.Call.proto_json == some 1
/-- One widget updated with a summary of `n` bytes. -/
noncomputable def summary (n : Nat) : Bool :=
  let head := field 10 33 (widgetName 0)
  let long := field 26 n (copies [byte 97] n)
  effects [] t%"suite.v1.WidgetService/UpdateWidget" [widget 0]
    (field 10 (head.length + (varint n).length + 1 + n) (head ++ long) ++ field 18 9 (field 10 7 (b%"summary").val)) == some 1
/-- A batch that reads `n` different widgets. -/
noncomputable def batch (n : Nat) : Bool :=
  effects [] t%"suite.v1.WidgetService/BatchGetWidgets" (each (fun k => [widget k]) [] n)
    (each (fun k => field 10 35 (field 10 33 (widgetName k))) [] n) == some n
/-- One widget read under a policy that also binds `n` other people. -/
noncomputable def bindings (n : Nat) : Bool :=
  effects (each (fun k => [⟨.Subject ⟨slice (spell k)⟩,grant team .Read⟩]) [] n) t%"suite.v1.WidgetService/GetWidget"
    [widget 0] (field 10 33 (widgetName 0)) == some 1

/-- One query for the contexts of `n` widgets. -/
noncomputable def contexts (n : Nat) : Bool :=
  let run : Result (Option Nat) := do
    match ← pinned (policyOf []) with
    | none => return none
    | some pin =>
      let at_ (s : Nat) : freshness.Timestamp := ⟨UScalar.hcast .I64 (UScalar.wrap .U64 s),⟨0,by decide⟩⟩
      match ← server.point.Pin.query_permission_contexts pin
          ⟨t%"widgets.example",slice (each (fun k => [widget k]) [] n),.GrantShaped,none⟩ ⟨⟨t%"t1",none⟩,at_ 2000,at_ 1500⟩ with
      | .Err _ => return none
      | .Ok out => return some (← server.QueryOutput.impl.response out).contexts.val.length
  match run with | .ok (some m) => m == n | _ => false

/-- The suite's descriptors beside a file that declares `n` more messages. All of its methods register. -/
noncomputable def messages (n : Nat) : Bool :=
  let more := each (fun k => field 34 7 (field 10 5 (spell k))) [] n
  let file := field 10 8 (b%"more.txt").val ++ (field 98 6 (b%"proto3").val ++ more)
  match descriptor.register.Catalog.interpret (slice (field 10 (18 + 9 * n) file ++ suiteDescriptors)) t%"suite.v1.WidgetService" with
  | .ok (.Ok c) => c.methods.val.length == 8
  | _ => false

open Lean Elab Command Term Meta in
run_cmd liftTermElabM do
  let some size ← IO.getEnv "SIZE" | throwError "Set SIZE to a workload and a number, such as batch.100"
  let [workload,digits] := size.splitOn "." | throwError "'{size}' is not a workload and a number"
  let some n := digits.toNat? | throwError "'{digits}' is not a number"
  let f := `Sizes ++ .mkSimple workload
  unless [``record,``text,``numbers,``objects,``spaces,``letters,
      ``note,``note_json,``summary,``batch,``bindings,``contexts,``messages].contains f do
    throwError "'{workload}' is not a workload"
  let claim ← mkEq (mkApp (mkConst f) (mkRawNatLit n)) (mkConst ``Bool.true)
  addDecl (.thmDecl { name := `Sizes.reduced, levelParams := [], type := claim, value := ← mkEqRefl (mkConst ``Bool.true) })
end Sizes
