import Suite.Catalog
import Suite.Etag

/-! §§3.3 and 4.3. What one sign-in adds to the stored policy. A plan limits a
    company to reads: a role held there keeps its reads only. A plan below the
    place where the role is held cannot narrow it, so the session is refused,
    unless its credential already withheld what the plan withholds. Then what
    the served reads of the API show a caller of one widget. -/
open Aeneas.Bounded authz
namespace SessionCheck
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 1500000000
set_option pp.structureInstances false
set_option pp.deepTerms true
set_option pp.maxSteps 2000000

def nil {α : Type} : Slice α := ⟨[],by change 0 < UScalarTy.Usize.size; decide⟩
def one {α : Type} (x : α) : Slice α := ⟨[x],by change 1 < UScalarTy.Usize.size; decide⟩
def two {α : Type} (x y : α) : Slice α := ⟨[x,y],by change 2 < UScalarTy.Usize.size; decide⟩
def company : name.Name := ⟨t%"companies/A",⟨[t%"companies",t%"A"],by decide⟩⟩
def team : name.Name := ⟨t%"companies/A/teams/B",⟨[t%"companies",t%"A",t%"teams",t%"B"],by decide⟩⟩
def widget : name.Name :=
  ⟨t%"companies/A/teams/B/widgets/w1",⟨[t%"companies",t%"A",t%"teams",t%"B",t%"widgets",t%"w1"],by decide⟩⟩
def abroad : name.Name :=
  ⟨t%"companies/Z/teams/B/widgets/w1",⟨[t%"companies",t%"Z",t%"teams",t%"B",t%"widgets",t%"w1"],by decide⟩⟩
def handlers : server.Handlers := ⟨nil,nil,one t%"suite.v1.WidgetService/SearchWidgets",nil,nil,one t%"owner"⟩
def may (scope : name.Name) (operations : Slice policy.Selector) (when : Option Str) : policy.document.Assignment :=
  ⟨.Subject t%"alice",⟨scope,.Selectors operations,.Permit,.Unrestricted,when,false,false⟩⟩
def to (operation : Str) : policy.Selector := ⟨.Exact Suite.widgetType,.Operation operation⟩
def document (assignments : Slice policy.document.Assignment) : policy.document.Policy := ⟨nil,assignments,nil,nil,nil,nil,nil⟩

/-- Alice's session, or why every call in it fails. -/
def session {α : Type} (stored : policy.document.Policy) (credential : policy.Ceiling) (sites : Slice policy.ScopedCeiling)
    (next : server.Pin → Result α) : Result (core.result.Result α server.Status) := do
  match ← store.Store.new Suite.expected stored .Declarations with
  | .Err _ => .fail .panic
  | .Ok store => match ← server.Server.register store handlers .FailClosed with
  | .Err _ => .fail .panic
  | .Ok srv => match ← server.Caller.new ⟨t%"alice",t%"alice/1"⟩ with
  | .Err _ => .fail .panic
  | .Ok alice =>
    let alice ← server.Caller.with_scoped_ceilings (← server.Caller.with_ceiling alice credential) sites
    match ← server.Server.pin srv alice t%"r1" with
    | .Err e => return .Err e
    | .Ok pin => return .Ok (← next pin)

/-! ## A plan for one company or team -/

def editor : policy.document.Policy := document (one (may company (two (to t%"get") (to t%"update")) none))
def reads : policy.Ceiling := .Restricted (one ⟨.Exact Suite.widgetType,.Read⟩)
def both (pin : server.Pin) : Result (server.point.Point × server.point.Point) := do
  return (← server.point.Pin.check pin t%"widgets.get" (some widget),← server.point.Pin.check pin t%"widgets.update" (some widget))
def plans := do return [
  ← session editor .Unrestricted nil both,
  ← session editor .Unrestricted (one ⟨company,reads⟩) both,
  ← session editor .Unrestricted (one ⟨team,reads⟩) both,
  ← session editor reads (one ⟨team,reads⟩) both,
  -- A type is spelled in full. A plan that names none of this API's types is broken.
  ← session editor .Unrestricted (one ⟨company,.Restricted (one ⟨.Exact t%"Widget",.Read⟩)⟩) both]

def yes : server.point.Point := .Allowed nil
def no : server.point.Point := .Denied ⟨.Single (.Denied
  t%"Permission 'widgets.update' denied on resource 'companies/A/teams/B/widgets/w1' (or it might not exist)."
  t%"widgets.update" widget.path),t%"widgets.example",nil⟩
def fault (alerts : Slice policy.Alert) : server.Status := ⟨.Single .ServerFault,t%"widgets.example",alerts⟩
/-- Only the operator learns which permit reaches over the plan, and with which key. -/
def over : Slice policy.Alert := one ⟨t%"widgets.update",company,.BroaderThanCeiling⟩
kernel_reduction planned : plans = .ok [.Ok (yes,yes),.Ok (yes,no),.Err (fault over),.Ok (yes,no),.Err (fault nil)]

/-! ## What the served reads show -/

/-- She can get what she owns in the team, and list nothing. -/
def owner : policy.document.Policy := document (one (may team (one (to t%"get")) (some t%"owner")))
/-- She can list the team, but get nothing. -/
def lister : policy.document.Policy := document (one (may team (one (to t%"list")) none))

inductive Shown where
  | readable
  | hidden
  | asks (demand : server.point.Demand) (revision : Str) (answers : List (core.result.Result Bool server.Status))

def owned (yes : Bool) : server.Presence := .Member ⟨one (t%"owner",yes),nil⟩
def observed : List server.Observation := [⟨widget,t%"r1",owned true⟩,⟨widget,t%"r1",owned false⟩,⟨widget,t%"r1",.Member ⟨nil,nil⟩⟩,
  ⟨widget,t%"r1",.Absent⟩,⟨widget,t%"r2",owned true⟩,⟨abroad,t%"r1",owned true⟩]
def shown (target : name.Name) (pin : server.Pin) : Result (Shown × Bool) := do
  let missing ← server.point.Pin.may_report_missing pin target
  match ← server.point.Pin.check_served_read pin target with
  | .Readable => return (.readable,missing)
  | .Hidden => return (.hidden,missing)
  | .NeedsFacts read =>
    let answers ← observed.mapM fun observation => do
      match ← server.point.ReadCheck.finish read observation with
      | .Ok .Readable => return .Ok true
      | .Ok .Hidden => return .Ok false
      | .Ok (.NeedsFacts _) => .fail .panic
      | .Err e => return .Err e
    return (.asks (← server.point.ReadCheck.impl.demand read) (← server.point.ReadCheck.revision read) answers,missing)
def served := do return [
  ← session owner .Unrestricted nil (shown widget),
  ← session owner .Unrestricted nil (shown abroad),
  ← session lister .Unrestricted nil (shown widget),
  ← session lister .Unrestricted nil (shown abroad),
  -- A team is no widget, and this API serves no read of teams.
  ← session lister .Unrestricted nil (shown team)]
kernel_reduction seen : served = .ok [
  .Ok (.asks ⟨widget,one t%"owner",nil⟩ t%"r1" [.Ok true,.Ok false,.Ok false,.Ok false,.Err (fault nil),.Err (fault nil)],false),
  .Ok (.hidden,false),.Ok (.readable,true),.Ok (.hidden,false),.Ok (.hidden,false)]

#print axioms planned
#print axioms seen
run_cmd Lean.Elab.Command.liftTermElabM (AuthzProof.inspectComputations #[``plans,``served])
#reduce (implicits := true) plans
#reduce (implicits := true) served
end SessionCheck
