import Generated
import Lean
import Suite
import Suite.Catalog
import AuthzProof.KernelReduction
import AuthzProof.ComputationAudit

/-! The checked values an adopter builds and compares: names, patterns,
    regions, selectors, ceilings, times and catalog lookups (§§3.1 to 3.4,
    3.8). Each list holds an accepted case beside the nearest one that a
    plausible mistake would confuse with it. -/
open Aeneas.Bounded authz
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 600000000
namespace PublicValuesCheck

local macro "u(" n:num ")" : term => `((⟨$n,by decide⟩ : Std.Usize))
def vec {α : Type} (xs : List α) (h : xs.length < 1000 := by decide) : Slice α :=
  ⟨xs,Nat.lt_trans h (by decide)⟩

/-! ## Names (§3.1) -/

def widgetPath := t%"companies/A/teams/B/widgets/w1"
def widget : name.Name := ⟨widgetPath,vec [t%"companies",t%"A",t%"teams",t%"B",t%"widgets",t%"w1"]⟩
def team : name.Name := ⟨t%"companies/A/teams/B",vec [t%"companies",t%"A",t%"teams",t%"B"]⟩
def longer : name.Name := ⟨t%"companies/A/teams/B2",vec [t%"companies",t%"A",t%"teams",t%"B2"]⟩
def teams : name.Name := ⟨t%"companies/A/teams",vec [t%"companies",t%"A",t%"teams"]⟩
def company : name.Name := ⟨t%"companies/A",vec [t%"companies",t%"A"]⟩
def root : name.Name := ⟨t%"",vec []⟩

kernel_reduction parsed_names : [widgetPath,t%"",t%"companies//A",t%"companies/..",t%"companies/%41"].mapM name.Name.parse =
  .ok [.Ok widget,.Err .InvalidSegment,.Err .InvalidSegment,.Err .InvalidSegment,.Err .InvalidSegment]
def nameParts (n : name.Name) : Result (Str × Str × Slice Str × Bool) := do
  return (← name.Name.as_str n,← name.Name.into_string n,← name.Name.impl.segments n,← name.Name.is_root n)
kernel_reduction name_parts : [widget,root].mapM nameParts =
  .ok [(widgetPath,widgetPath,widget.segments,false),(t%"",t%"",vec [],true)]
kernel_reduction no_name : name.Name.root = .ok root
-- A sibling whose ID merely starts the same is not below the team.
kernel_reduction name_covers : [(team,widget),(team,team),(team,longer),(widget,team),(root,widget),(widget,root)].mapM
  (fun (a,b) => name.Name.covers a b) = .ok [true,true,false,false,true,false]

/-! ## Patterns and regions (§§3.1, 3.4) -/

def singleton : domain.Pattern := ⟨vec [.Literal t%"teams",.Id t%"team",.Literal t%"settings"]⟩
def renamed : domain.Pattern := ⟨vec [.Literal t%"teams",.Id t%"group",.Literal t%"settings"]⟩
def other : domain.Pattern := ⟨vec [.Literal t%"teams",.Id t%"team",.Literal t%"members"]⟩
def settings : name.Name := ⟨t%"teams/a/settings",vec [t%"teams",t%"a",t%"settings"]⟩
def aTeam : name.Name := ⟨t%"teams/a",vec [t%"teams",t%"a"]⟩
kernel_reduction parsed_patterns : [t%"teams/{team}/settings",t%"teams/blue/settings",t%"teams/{team}/parts/{team}",t%"teams/{team",t%""].mapM
    domain.Pattern.parse =
  .ok [.Ok singleton,.Err .InvalidSegment,.Err .RepeatedVariable,.Err .InvalidSegment,.Err .InvalidSegment]
kernel_reduction pattern_matches : [settings,aTeam,team,root].mapM (domain.Pattern.matches singleton) = .ok [true,false,false,false]
kernel_reduction pattern_overlaps : [singleton,renamed,other,Suite.widget].mapM (domain.Pattern.overlaps singleton) = .ok [true,true,false,false]
def around : domain.Region := ⟨company,vec [team]⟩
kernel_reduction region_covers : [company,longer,team,widget,root].mapM (domain.Region.covers around) = .ok [true,true,false,false,false]

/-! ## Selectors and ceilings (§3.3) -/

def explicitGet : descriptor.Permission := {Suite.getKey with explicit_only := true}
def byClass (r : policy.ResourceType) (c : descriptor.AccessClass) : policy.Selector := ⟨r,.Class c⟩
def byName (o : Str) : policy.Selector := ⟨.Exact Suite.widgetType,.Operation o⟩
-- A permit by class never reaches an explicit-grant-only key, but a forbid does.
kernel_reduction selected : [
    (byClass .Any .Read,Suite.getKey,policy.Effect.Permit),(byClass .Any .Update,Suite.getKey,.Permit),
    (byClass (.Exact t%"other.example/Widget") .Read,Suite.getKey,.Permit),
    (byClass .Any .Read,explicitGet,.Permit),(byClass .Any .Read,explicitGet,.Forbid),
    (byName t%"get",explicitGet,.Permit),(byName t%"list",Suite.getKey,.Permit)].mapM
  (fun (s,p,e) => policy.Selector.selects s p e) = .ok [true,false,false,false,true,true,false]

def limited (xs : List policy.Limit) (h : xs.length < 1000 := by decide) : policy.Ceiling := .Restricted (vec xs h)
def reads := limited [⟨.Any,.Read⟩]
def updates := limited [⟨.Exact Suite.widgetType,.Read⟩,⟨.Exact Suite.widgetType,.Update⟩]
def nothing := limited []
def ceiling (c : policy.Ceiling) : Result (Bool × Bool × Bool × core.result.Result Unit policy.expand.PolicyError) := do
  return (← policy.Ceiling.permits c Suite.getKey,← policy.Ceiling.permits c Suite.updateKey,← policy.Ceiling.read_only c,
    ← policy.expand.Ceiling.validate c)
-- An empty restriction permits nothing and is read-only; no restriction is neither.
kernel_reduction ceilings : [.Unrestricted,reads,updates,nothing,limited [⟨.Exact t%"Widget",.Read⟩]].mapM ceiling =
  .ok [(true,true,false,.Ok ()),(true,false,true,.Ok ()),(true,true,false,.Ok ()),(false,false,true,.Ok ()),
    (false,false,true,.Err .InvalidResourceType)]

def lists : List (Slice policy.Selector) := [vec [byName t%"get",byClass .Any .Admin],vec [],vec [byName t%"gte"],
  vec [byName t%"Get"],vec [byClass (.Exact t%"widgets.example/Gadget") .Read],vec [byClass (.Exact t%"widgets.example/service") .Read]]
kernel_reduction validated : lists.mapM (policy.expand.Catalog.validate_selectors Suite.expected) =
  .ok [.Ok (),.Err .EmptySelection,.Err .InvalidOperation,.Err .InvalidOperation,.Err .InvalidResourceType,.Ok ()]

/-- A method known to be unavailable before any evidence about the caller. -/
def available (rpc : Str) (c : policy.Ceiling) : Result (Option (core.result.Result Unit client.Unavailable)) := do
  match ← descriptor.Catalog.method Suite.expected rpc with
  | none => return none
  | some m => return some (← client.Method.availability m c)
def getRpc := t%"suite.v1.WidgetService/GetWidget"
def updateRpc := t%"suite.v1.WidgetService/UpdateWidget"
kernel_reduction availability : [(getRpc,reads),(getRpc,nothing),(updateRpc,reads),(updateRpc,updates),(updateRpc,.Unrestricted)].mapM
  (fun (rpc,c) => available rpc c) = .ok [some (.Ok ()),some (.Err .Ceiling),some (.Err .Ceiling),some (.Ok ()),some (.Ok ())]

/-! ## A catalog's names and keys -/

kernel_reduction service_name : descriptor.Catalog.api_service Suite.expected = .ok (some t%"widgets.example")
def rosters : Result (List Str × List Str) := do
  return ((← descriptor.Catalog.impl.methods Suite.expected).val.map (·.rpc),
    (← descriptor.Catalog.impl.keys Suite.expected).val.map (·.permission.key))
kernel_reduction listed : rosters = .ok (
  [getRpc,t%"suite.v1.WidgetService/ListWidgets",t%"suite.v1.WidgetService/CreateWidget",updateRpc,
    t%"suite.v1.WidgetService/InspectWidget",t%"suite.v1.WidgetService/SearchWidgets",
    t%"suite.v1.WidgetService/BatchGetWidgets",t%"suite.v1.WidgetService/BatchUpdateWidgets"],
  Suite.keys.val.map (·.permission.key))
-- A parent this service does not serve is still a resource; a collection is not.
kernel_reduction places : [widget,team,company,teams,root,settings].mapM
    (fun n => do return (← descriptor.Catalog.is_resource Suite.expected n,← descriptor.Catalog.is_collection Suite.expected n)) =
  .ok [(true,false),(true,false),(true,false),(false,true),(false,false),(false,false)]
def bound (key : Str) : Result (Option (Slice domain.Pattern × List Bool)) := do
  match ← descriptor.Catalog.key Suite.expected key with
  | none => return none
  | some k => return some (← descriptor.Key.impl.patterns k,← [root,company,team,widget,settings].mapM (descriptor.Key.reaches k))
-- The list key is checked at teams and never below one.
kernel_reduction bindings : [t%"widgets.list",t%"widgets.get",t%"widgets.none"].mapM bound =
  .ok [some (Suite.parents,[true,true,true,false,false]),some (Suite.widgets,[true,true,true,true,false]),none]

/-- An organization's own option numbers. The descriptors decide whether they fit. A
    server must not serve guarded writers with Field Guards off (§4.5). -/
def withTags (method service : Std.U32) (field : Option Std.U32) : Result (core.result.Result (List Str) descriptor.RegistrationError) := do
  match ← descriptor.register.Catalog.interpret_with ⟨suiteDescriptors,by decide +kernel⟩ t%"suite.v1.WidgetService" ⟨method,service,field⟩ with
  | .Err e => return .Err e
  | .Ok c => return .Ok (c.keys.val.map (·.permission.key))
def m := (⟨51001,by decide⟩ : Std.U32)
def s := (⟨51002,by decide⟩ : Std.U32)
def f := (⟨51003,by decide⟩ : Std.U32)
kernel_reduction option_numbers : [(m,s,some f),(m,s,none),(s,m,some f),(m,s,some (⟨51004,by decide⟩ : Std.U32)),(⟨49999,by decide⟩,s,some f)].mapM
    (fun (a,b,c) => withTags a b c) =
  .ok [.Ok (Suite.keys.val.map (·.permission.key)),
    .Err .InvalidExtension,.Err .InvalidExtension,.Err .InvalidExtension,.Err .InvalidExtension]

/-! ## Time and profiles (§§3.5, 3.8) -/

def at_ (s : Std.I64) (n : Std.U32) : freshness.Timestamp := ⟨s,n⟩
def early := at_ ⟨5,by decide⟩ ⟨999999999,by decide⟩
def late := at_ ⟨6,by decide⟩ ⟨0,by decide⟩
kernel_reduction earlier : [(early,late),(late,early),(early,early)].mapM (fun (a,b) => freshness.Timestamp.earlier a b) = .ok [early,early,early]
-- A deadline has passed at its own instant (AIP-214).
kernel_reduction expired : [(early,late),(late,late),(late,early)].mapM (fun (a,b) => freshness.Timestamp.is_expired_at a b) = .ok [true,true,false]
def token : Result (Option Str) := do
  match ← freshness.SnapshotToken.new t%"r1" with
  | .Err _ => return none
  | .Ok t => return some (← freshness.SnapshotToken.as_str t)
kernel_reduction token_text : token = .ok (some t%"r1")
def expiries : Result (List freshness.Timestamp) := do
  match ← freshness.Source.current t%"r1" with
  | .Err _ => return []
  | .Ok source => return [← context.Snapshot.expires ⟨source,early,late⟩,← context.Snapshot.expires ⟨source,late,early⟩]
kernel_reduction deadline : expiries = .ok [early,early]
kernel_reduction negotiated : [(context.Profile.ScopedClaims,context.Profile.ScopedClaims),(.ScopedClaims,.GrantShaped),
    (.GrantShaped,.ScopedClaims),(.GrantShaped,.GrantShaped)].mapM (fun (a,b) => context.Profile.negotiate a b) =
  .ok [.ScopedClaims,.GrantShaped,.GrantShaped,.GrantShaped]

kernel_reduction no_handlers : server.Handlers.none = .ok ⟨vec [],vec [],vec [],vec [],vec [],vec []⟩
def alert : policy.Alert := ⟨t%"widgets.get",team,.PrivateRule⟩
kernel_reduction ready_alerts : server.flow.Ready.impl.alerts ⟨vec [],vec [],vec [alert],none,vec []⟩ = .ok (vec [alert])

#print axioms parsed_names
#print axioms name_covers
#print axioms parsed_patterns
#print axioms selected
#print axioms ceilings
#print axioms validated
#print axioms availability
#print axioms bindings
#print axioms option_numbers
#print axioms expired
#print axioms deadline
run_cmd Lean.Elab.Command.liftTermElabM (AuthzProof.inspectComputations #[``nameParts,``ceiling,``available,``rosters,``bound,``token,``expiries,``withTags])
end PublicValuesCheck
