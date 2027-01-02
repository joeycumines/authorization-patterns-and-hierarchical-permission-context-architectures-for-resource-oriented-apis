import Generated
import Lean
import AuthzProof.KernelReduction
import AuthzProof.ComputationAudit

/-! §§4.2 and 4.3. What the service's own code decides. A named policy reads the
    operation's name as the caller wrote it, though no resource name can hold a
    percent sign, and its refusal says only that text and the permission that
    was missing. Then a batch whose host looks up item names only once the
    operation is authorized: it is decided as if they had been known at once. -/
open Aeneas.Bounded authz
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 1500000000
set_option pp.structureInstances false
set_option pp.deepTerms true
set_option pp.maxSteps 2000000
namespace HandlerPolicyCheck

open Lean Elab Term in
elab "descriptorBytes" : term => do
  let file ← IO.FS.readBinFile "../tests/fixtures/partials.pb"
  let byte := mkApp (mkConst ``UScalar.wrap) (mkConst ``UScalarTy.U8)
  Meta.mkListLit (mkConst ``Std.U8) (file.data.toList.map fun b => mkApp byte (mkNatLit b.toNat))

open Lean in
macro:max "t%" text:str : term => do
  let bytes := text.getString.toUTF8.data.map fun b => Syntax.mkNumLit (toString b.toNat)
  `(Str.ofBytes [$bytes,*])
macro:max "b%" text:str : term => `((t% $text).bytes)

def fds : Slice Std.U8 := ⟨descriptorBytes, by decide +kernel⟩
def nil {α : Type} : Slice α := ⟨[],by change 0 < UScalarTy.Usize.size; decide⟩
def one {α : Type} (x : α) : Slice α := ⟨[x],by change 1 < UScalarTy.Usize.size; decide⟩
def two {α : Type} (x y : α) : Slice α := ⟨[x,y],by change 2 < UScalarTy.Usize.size; decide⟩
def zero : Std.Usize := ⟨0,by decide⟩

def widget : Str := t%"widgets.example/Widget"
def service : Str := t%"widgets.example"
def recheck : Str := t%"operation_creator_recheck"
def get : Str := t%"google.longrunning.Operations/GetOperation"
def renew : Str := t%"partials.v1.WidgetService/RenewWidgets"
def team : name.Name := ⟨t%"teams/A",⟨[t%"teams",t%"A"],by decide⟩⟩
def mine : name.Name := ⟨t%"teams/mine",⟨[t%"teams",t%"mine"],by decide⟩⟩
def first : name.Name := ⟨t%"teams/A/widgets/w1",⟨[t%"teams",t%"A",t%"widgets",t%"w1"],by decide⟩⟩
def second : name.Name := ⟨t%"teams/A/widgets/w2",⟨[t%"teams",t%"A",t%"widgets",t%"w2"],by decide⟩⟩

/-- Alice may renew the widgets of Team A, and nothing else. -/
def document : policy.document.Policy := ⟨nil,one ⟨.Subject t%"alice",
  ⟨team,.Selectors (one ⟨.Exact widget,.Operation t%"renew"⟩),.Permit,.Unrestricted,none,false,false⟩⟩,nil,nil,nil,nil,nil⟩
/-- The policy, and the batches that can succeed in part. -/
def handlers : server.Handlers := ⟨nil,one recheck,nil,nil,⟨[t%"partials.v1.WidgetService/BatchDeleteWidgets",
  t%"partials.v1.WidgetService/PublishWidgets",t%"partials.v1.WidgetService/RetireWidgets"],by change 3 < UScalarTy.Usize.size; decide⟩,nil⟩

def pinned {α : Type} (next : server.Pin → Result α) (limit : server.Caller → Result server.Caller := .ok) : Result α := do
  match ← descriptor.register.Catalog.interpret fds t%"partials.v1.WidgetService" with
  | .Err _ => .fail .panic
  | .Ok catalog => match ← store.Store.new catalog document .Declarations with
  | .Err _ => .fail .panic
  | .Ok store => match ← server.Server.register store handlers .FailClosed with
  | .Err _ => .fail .panic
  | .Ok srv => match ← server.Caller.new ⟨t%"alice",t%"alice/1"⟩ with
  | .Err _ => .fail .panic
  | .Ok alice => match ← server.Server.pin srv (← limit alice) t%"r1" with
  | .Err _ => .fail .panic
  | .Ok pin => next pin

def fault : server.Status := ⟨.Single .ServerFault,service,nil⟩
def refusal (message permission resource : Str) : server.Status := ⟨.Single (.Denied message permission resource),service,nil⟩

/-! ## A named policy -/

def operation : Slice Std.U8 := b%"\x0a\x0eoperations/a%b"
abbrev Texts := core.result.Result (alloc.vec.Vec server.named.ReportSpelling) server.Status
abbrev Answer := core.result.Result server.flow.Step server.Status
structure Named where
  waits : server.Obligation
  texts : List Texts
  answers : List Answer

def read (pin : server.Pin) (rpc : Str) (body : Slice Std.U8) (path : Str) : Result Texts := do
  match ← server.named.Pin.named_call pin ⟨rpc,.Protobuf,body⟩ with
  | .Err e => return .Err e
  | .Ok named => server.named.NamedCall.texts named path

def named : Result Named := pinned fun pin => do
  match ← server.point.Pin.authorize pin ⟨get,.Protobuf,operation⟩ with
  | .Err _ | .Ok (.Ready _) => .fail .panic
  | .Ok (.Pending p) =>
  let decide := fun revision outcome => server.flow.Pending.resume p (.Policy recheck revision outcome)
  let missing := match ← server.point.Pin.check pin t%"widgets.delete" (some first) with
    | .Denied status => some status
    | _ => none
  let texts ← read pin get operation t%"name"
  let spelling := match texts with
    | .Ok found => found.val.head?
    | .Err _ => none
  return {
    waits := ← server.flow.Pending.obligation p
    -- A name that is left out is an empty text.
    texts := [texts,← read pin get nil t%"name",
      -- A path to no text, an RPC that the interceptor decides, one that is not there, and a body that breaks off.
      ← read pin get operation t%"id",← read pin renew nil t%"parent",← read pin t%"partials.v1.WidgetService/Gone" nil t%"name",
      ← read pin get b%"\x0a" t%"name"]
    answers := [← decide t%"r1" .Allowed,← decide t%"r1" (.Denied none none),← decide t%"r1" (.Denied none spelling),
      ← decide t%"r1" (.Denied missing none),← decide t%"r1" (.Denied missing spelling),
      ← decide t%"r1" (.Denied (some fault) none),← decide t%"r2" .Allowed] }

kernel_reduction decided : named = .ok {
  waits := .HandlerPolicy recheck
  texts := [.Ok (one ⟨t%"operations/a%b"⟩),.Ok (one ⟨t%""⟩),.Err fault,.Err fault,
    .Err (refusal t%"Permission denied (or the resource might not exist)." t%"" t%""),
    .Err (refusal t%"Permission denied (or the resource might not exist)." t%"" t%"")]
  answers := [.Ok (.Ready ⟨one .NoChange,nil,nil,none,nil⟩),
    .Err (refusal t%"Permission denied (or the resource might not exist)." t%"" t%""),
    .Err (refusal t%"Permission denied on resource 'operations/a%b' (or it might not exist)." t%"" t%"operations/a%b"),
    .Err (refusal t%"Permission 'widgets.delete' denied (or the resource might not exist)." t%"widgets.delete" t%""),
    .Err (refusal t%"Permission 'widgets.delete' denied on resource 'operations/a%b' (or it might not exist)."
      t%"widgets.delete" t%"operations/a%b"),
    .Err fault,.Err fault] }

/-! ## A batch in two phases -/

/-- The second widget is named through an alias of the team. -/
def items : request.Call := ⟨renew,.Protobuf,b%"\x12\x12teams/A/widgets/w1\x12\x15teams/mine/widgets/w2"⟩
/-- One widget of the same team, which the batch names as well. -/
def parented : request.Call := ⟨renew,.Protobuf,b%"\x0a\x0ateams/mine\x12\x15teams/mine/widgets/w2"⟩
def to (visibility : alias.Visibility) : Slice alias.Alias := one (.Resolved mine team visibility)
def phased (pin : server.Pin) (revision : Str) (aliases : Slice alias.Alias) (call := items) (after := pin) : Result Answer := do
  match ← server.point.Pin.authorize_in_phases pin call nil with
  | .Err e => return .Err e
  | .Ok (.Ready _) => .fail .panic
  | .Ok (.Pending p) => match ← server.flow.Pending.obligation p with
    | .BatchAliases => server.point.Pin.resolve_batch after p revision aliases
    | _ => .fail .panic
/-- Says that each row is there, for exactly these questions. -/
def found : List name.Name → Answer → Result Answer
  | [], answer => return answer
  | n :: ns, .Ok (.Pending p) => do match ← server.flow.Pending.obligation p with
    | .Read demand => do
      if ← name.Name.Insts.CoreCmpPartialEqName.eq demand.target n then found ns (← server.flow.Pending.resume p (.Row ⟨n,t%"r1",.Member (← policy.Facts.unknown)⟩))
      else .fail .panic
    | _ => .fail .panic
  | _ :: _, _ => .fail .panic
structure Phases where
  late : List Answer
  early : List Answer
/-- Alice, whose credential lets her update every widget: no more than her policy takes from her. -/
def limited : Result server.Pin := pinned .ok fun alice =>
  server.Caller.with_ceiling alice (.Restricted (one ⟨.Exact widget,.Update⟩))
def batch : Result Phases := pinned fun pin => do
  return {
    late := [← phased pin t%"r1" (to .OwnResource),← found [first,second] (← phased pin t%"r1" (to .Hidden)),← phased pin t%"r1" (one (.Missing mine)),
      ← phased pin t%"r2" (to .OwnResource),← phased pin t%"r1" (two (.Missing mine) (.Missing mine)),
      ← phased pin t%"r1" (to .OwnResource) parented,← phased pin t%"r1" (to .OwnResource) items (← limited)]
    early := [← server.point.Pin.authorize_with_aliases pin items (to .OwnResource),
      ← found [first,second] (← server.point.Pin.authorize_with_aliases pin items (to .Hidden)),
      ← server.point.Pin.authorize_with_aliases pin items (one (.Missing mine))] }

def permission : descriptor.Permission := ⟨t%"widgets.renew",widget,t%"renew",.Update,false⟩
/-- An item of the batch: what its name was, and the widget that this is. A name through an alias
    whose target is hidden also keeps what it would mean if that alias were unknown. -/
def item (supplied : Str) (through : Bool) (name : name.Name) (unknown : Option request.Address := none) : request.Item :=
  ⟨t%"",one ⟨permission,.Resource t%"names[]",t%"widgets.renew",supplied,through,false,.Concrete name,unknown⟩,none,false,false,false⟩
/-- `w2` in any team. -/
def anywhere : domain.Pattern := ⟨⟨[.Literal t%"teams",.Id t%"team",.Literal t%"widgets",.Literal t%"w2"],by decide⟩⟩
/-- Both widgets may be written. No permission needs a row, since the permit has no condition. -/
def allowed (unknown : Option request.Address) : Answer := .Ok (.Ready
  ⟨two (.Write first) (.Write second),nil,nil,
    some ⟨nil,two (item t%"teams/A/widgets/w1" false first) (item t%"teams/mine/widgets/w2" true second unknown),
      t%"",nil,none,none,none,false,none,false,false,false,false⟩,nil⟩)
/-- The batch of a caller for whom one name leads nowhere. -/
def nowhere : Answer := .Err (refusal
  t%"Permission 'widgets.renew' denied (or the resource might not exist)." t%"widgets.renew" t%"")

/- §4.3: aliases that come later give the answer that they give at the start. A hidden one does not
    stop a call that every requirement permits, once the host has found the widget that the other item names:
    if that were missing, the answer would show that the alias led somewhere. An unknown one refuses the whole batch without
    saying which item it was. It is a fault if the aliases are of another revision, are two of one name, or apply to
    the parent that the batch names, or if the pin is not the one that began the call. -/
kernel_reduction phases : batch = .ok {
  late := [allowed none,allowed (some (.Missing (one anywhere))),nowhere,.Err fault,.Err fault,.Err fault,.Err fault]
  early := [allowed none,allowed (some (.Missing (one anywhere))),nowhere] }

#print axioms decided
#print axioms phases
run_cmd Lean.Elab.Command.liftTermElabM (AuthzProof.inspectComputations #[``named,``batch])
#reduce (implicits := true) named
end HandlerPolicyCheck
