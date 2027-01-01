import Suite.Catalog
import Suite.Etag

/-! §§3.6, 3.7, 4.1. Whole answers of the permission-context query on a
    registered server: nearest-turn holes, a conditional claim, a private
    boundary, key sets shared between anchors, the budget, the grant-shaped
    profile and refusals. Expected claims are read off the policy below. -/
open Aeneas.Bounded authz
namespace Projection
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 1500000000
set_option pp.structureInstances false
set_option pp.deepTerms true
set_option pp.maxSteps 2000000

def root : name.Name := ⟨t%"",⟨[],by decide⟩⟩
def outer : name.Name :=
  ⟨t%"companies/A/teams/B",⟨[t%"companies",t%"A",t%"teams",t%"B"],by decide⟩⟩
def other : name.Name :=
  ⟨t%"companies/A/teams/C",⟨[t%"companies",t%"A",t%"teams",t%"C"],by decide⟩⟩
def inner : name.Name :=
  ⟨t%"companies/A/teams/B/widgets/w1",
    ⟨[t%"companies",t%"A",t%"teams",t%"B",t%"widgets",t%"w1"],by decide⟩⟩

def selector (op : Str) : policy.Selector := ⟨.Exact Suite.widgetType,.Operation op⟩
def grant (scope : name.Name) (ops : Slice policy.Selector) (effect : policy.Effect) (predicate : Option Str) :
    policy.document.Assignment :=
  ⟨.Subject t%"alice",⟨scope,.Selectors ops,effect,.Unrestricted,predicate,false,false⟩⟩
/-- Alice may name both teams, so a rule there need not be private. -/
def document (visible : Slice policy.document.VisibleParent) : policy.document.Policy :=
  ⟨⟨[],by decide⟩,⟨[
      grant root ⟨[selector t%"get",selector t%"list",selector t%"compare"],by decide⟩ .Permit none,
      grant other ⟨[selector t%"get"],by decide⟩ .Forbid none,
      grant outer ⟨[selector t%"inspect"],by decide⟩ .Permit (some t%"owner")],by decide⟩,
    ⟨[],by decide⟩,⟨[⟨t%"widgets.compare",Suite.parent⟩],by decide⟩,visible,⟨[],by decide⟩,⟨[],by decide⟩⟩
def handlers : server.Handlers :=
  ⟨⟨[],by decide⟩,⟨[],by decide⟩,⟨[t%"suite.v1.WidgetService/SearchWidgets"],by decide⟩,
    ⟨[],by decide⟩,⟨[],by decide⟩,⟨[t%"owner"],by decide⟩⟩

inductive Answer where
  | invalid (error : policy.expand.PolicyError)
  | answer (result : core.result.Result server.QueryOutput server.QueryError)

def seconds (n : Nat)  : freshness.Timestamp :=
  ⟨UScalar.hcast .I64 (UScalar.wrap .U64 n),⟨0,by decide⟩⟩
def snapshot : context.Snapshot := ⟨⟨t%"t1",.Current none⟩,seconds 2000,seconds 1500⟩

def teams : Slice policy.document.VisibleParent := ⟨[⟨t%"alice",outer⟩,⟨t%"alice",other⟩],by decide⟩
def ask (mode : context.Projection) (query : context.Query)
    (visible : Slice policy.document.VisibleParent := teams) : Result Answer := do
  match ← store.Store.new Suite.expected (document visible) mode with
  | .Err e => return .invalid e
  | .Ok store =>
    match ← server.Server.register store handlers .FailClosed with
    | .Err e => return .invalid e
    | .Ok srv =>
      match ← server.Caller.new ⟨t%"alice",t%"alice/1"⟩ with
      | .Err e => return .invalid e
      | .Ok alice => return .answer (← server.Server.query_permission_contexts srv alice query snapshot)

def one (key : Str) : Slice Str := ⟨[key],by change 1 < UScalarTy.Usize.size; decide⟩
/-- No rule permits these, so each is denied everywhere. -/
def unheld : List Str := [t%"widgets.create",t%"widgets.search",t%"widgets.setDisplayName",
  t%"widgets.setItemLabel",t%"widgets.setItemOwner",t%"widgets.setOwner",t%"widgets.setReaderOwner",
  t%"widgets.setReviewer",t%"widgets.setSummary",t%"widgets.update"]
def none_ : Slice context.Scope := ⟨[],by decide⟩
def hole (n : name.Name) : Slice context.Scope := ⟨[.Resource n],by change 1 < UScalarTy.Usize.size; decide⟩
def self (n : name.Name) : Slice name.Name := ⟨[n],by change 1 < UScalarTy.Usize.size; decide⟩
def stamp : context.Stamp := ⟨t%"widgets.example",Suite.expectedTag,t%"alice/1",t%"t1",seconds 1500⟩
/-- Every context is computed, since no proof was handed in. -/
def first : Slice Std.Usize := ⟨[⟨0,by decide⟩],by change 1 < UScalarTy.Usize.size; decide⟩
def both : Slice Std.Usize := ⟨[⟨0,by decide⟩,⟨1,by decide⟩],by change 2 < UScalarTy.Usize.size; decide⟩
def reply (profile : context.Profile) (sets : Slice context.KeySet) (contexts : Slice context.Context) (computed : Slice Std.Usize := both) : Answer :=
  .answer (.Ok ⟨⟨stamp,profile,sets,contexts,⟨0,by decide⟩⟩,⟨[],by decide⟩,t%"",computed,seconds 2000⟩)

/-- §3.6 at the root: `get` turns to DENY at team C, `inspect` to CONDITIONAL at
    team B, and `compare` may be private below, so it is absent. The widget's
    own anchor is past that boundary and does show `compare`. -/
def full := ask (.Indexed .ScopedClaims none) ⟨t%"widgets.example",⟨[inner,root],by decide⟩,.ScopedClaims,none⟩
def fullReply : Answer := reply .ScopedClaims
  ⟨[⟨⟨1,by decide⟩,one t%"widgets.get"⟩,⟨⟨2,by decide⟩,one t%"widgets.list"⟩,
    ⟨⟨3,by decide⟩,⟨unheld,by change 10 < UScalarTy.Usize.size; decide⟩⟩,⟨⟨4,by decide⟩,one t%"widgets.inspect"⟩,
    ⟨⟨5,by decide⟩,⟨[t%"widgets.compare",t%"widgets.get"],by change 2 < UScalarTy.Usize.size; decide⟩⟩,
    ⟨⟨6,by decide⟩,⟨unheld.drop 2,by change 8 < UScalarTy.Usize.size; decide⟩⟩],by change 6 < UScalarTy.Usize.size; decide⟩
  ⟨[⟨root,self root,⟨[
      ⟨.Root,⟨1,by decide⟩,.Allow,hole other⟩,
      ⟨.Resource other,⟨1,by decide⟩,.Deny,none_⟩,
      ⟨.Root,⟨2,by decide⟩,.Allow,none_⟩,
      ⟨.Root,⟨3,by decide⟩,.Deny,none_⟩,
      ⟨.Root,⟨4,by decide⟩,.Deny,hole outer⟩,
      ⟨.Resource outer,⟨4,by decide⟩,.Conditional,none_⟩],by change 6 < UScalarTy.Usize.size; decide⟩,false⟩,
    ⟨inner,self inner,⟨[
      ⟨.Resource inner,⟨5,by decide⟩,.Allow,none_⟩,
      ⟨.Resource inner,⟨6,by decide⟩,.Deny,none_⟩,
      ⟨.Resource inner,⟨4,by decide⟩,.Conditional,none_⟩],by change 3 < UScalarTy.Usize.size; decide⟩,false⟩],
    by change 2 < UScalarTy.Usize.size; decide⟩

/-- A grant-shaped answer keeps only ALLOW over scopes with no turn beneath. -/
def plain := ask (.Indexed .ScopedClaims none) ⟨t%"widgets.example",⟨[inner,root],by decide⟩,.GrantShaped,none⟩
def plainReply : Answer := reply .GrantShaped
  ⟨[⟨⟨1,by decide⟩,one t%"widgets.list"⟩,
    ⟨⟨2,by decide⟩,⟨[t%"widgets.compare",t%"widgets.get"],by change 2 < UScalarTy.Usize.size; decide⟩⟩],
    by change 2 < UScalarTy.Usize.size; decide⟩
  ⟨[⟨root,self root,⟨[⟨.Root,⟨1,by decide⟩,.Allow,none_⟩],by change 1 < UScalarTy.Usize.size; decide⟩,false⟩,
    ⟨inner,self inner,⟨[⟨.Resource inner,⟨2,by decide⟩,.Allow,none_⟩],by change 1 < UScalarTy.Usize.size; decide⟩,false⟩],
    by change 2 < UScalarTy.Usize.size; decide⟩

/-- With no descendants budgeted, the two keys that turn are left out and flagged. -/
def capped := ask (.Indexed .ScopedClaims (some ⟨0,by decide⟩)) ⟨t%"widgets.example",self root,.ScopedClaims,none⟩
def cappedReply : Answer := reply .ScopedClaims
  ⟨[⟨⟨1,by decide⟩,one t%"widgets.list"⟩,⟨⟨2,by decide⟩,⟨unheld,by change 10 < UScalarTy.Usize.size; decide⟩⟩],
    by change 2 < UScalarTy.Usize.size; decide⟩
  ⟨[⟨root,self root,⟨[⟨.Root,⟨1,by decide⟩,.Allow,none_⟩,⟨.Root,⟨2,by decide⟩,.Deny,none_⟩],
      by change 2 < UScalarTy.Usize.size; decide⟩,true⟩],by change 1 < UScalarTy.Usize.size; decide⟩ first

def refusals : Result (List Answer) := do
  return [
    ← ask (.Indexed .ScopedClaims none) ⟨t%"widgets.example",⟨[root,root],by decide⟩,.ScopedClaims,none⟩,
    ← ask (.Indexed .ScopedClaims none) ⟨t%"other.example",self root,.ScopedClaims,none⟩,
    ← ask .Declarations ⟨t%"widgets.example",self root,.ScopedClaims,none⟩,
    ← ask (.Indexed .ScopedClaims none) ⟨t%"widgets.example",self root,.ScopedClaims,none⟩ ⟨[],by decide⟩]
def refused (kind : context.ContextError) : Answer := .answer (.Err ⟨kind,⟨[],by decide⟩⟩)

kernel_reduction full_answer : full = .ok fullReply
kernel_reduction plain_answer : plain = .ok plainReply
kernel_reduction capped_answer : capped = .ok cappedReply
kernel_reduction refused_answers : refusals =
  .ok [refused .InvalidQuery,refused .InvalidQuery,refused .Disabled,.invalid .InvalidPrivacy]

#print axioms full_answer
#print axioms plain_answer
#print axioms capped_answer
#print axioms refused_answers
run_cmd Lean.Elab.Command.liftTermElabM (AuthzProof.inspectComputations #[``full,``plain,``capped,``refusals])
#reduce (implicits := true) full
#reduce (implicits := true) plain
#reduce (implicits := true) capped
#reduce (implicits := true) refusals
end Projection
