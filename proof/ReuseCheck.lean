import Suite.Catalog
import Suite.Etag

/-! §§3.4 and 3.8. A team reached by the alias `latest`, on both sides of the
    projection cache. The alias is resolved afresh for enforcement and for the
    query, the shared proof forgets it, and a later session gets the proof back
    under its own token and the earliest deadline. A moved alias, a changed
    claim or a passed deadline is a miss, and a hidden target is not disclosed. -/
open Aeneas.Bounded authz
namespace ReuseCheck
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 1500000000
set_option pp.structureInstances false
set_option pp.deepTerms true
set_option pp.maxSteps 2000000

def nil {α : Type} : Slice α := ⟨[],by change 0 < UScalarTy.Usize.size; decide⟩
def one {α : Type} (x : α) : Slice α := ⟨[x],by change 1 < UScalarTy.Usize.size; decide⟩
def company : name.Name := ⟨t%"companies/A",⟨[t%"companies",t%"A"],by decide⟩⟩
def teamB : name.Name := ⟨t%"companies/A/teams/B",⟨[t%"companies",t%"A",t%"teams",t%"B"],by decide⟩⟩
def teamC : name.Name := ⟨t%"companies/A/teams/C",⟨[t%"companies",t%"A",t%"teams",t%"C"],by decide⟩⟩
def latest : name.Name := ⟨t%"companies/A/teams/latest",⟨[t%"companies",t%"A",t%"teams",t%"latest"],by decide⟩⟩
def document : policy.document.Policy := ⟨nil,one ⟨.Subject t%"alice",
  ⟨company,.Selectors (one ⟨.Exact Suite.widgetType,.Operation t%"list"⟩),.Permit,.Unrestricted,none,false,false⟩⟩,
  nil,nil,nil,nil,nil⟩
def handlers : server.Handlers := ⟨nil,nil,one t%"suite.v1.WidgetService/SearchWidgets",nil,nil,nil⟩
def seconds (n : Nat) : freshness.Timestamp := ⟨UScalar.hcast .I64 (UScalar.wrap .U64 n),⟨0,by decide⟩⟩

def to (n : name.Name) (v : alias.Visibility) : Slice alias.Alias := one (.Resolved latest n v)
def gone : Slice alias.Alias := one (.Missing latest)
def query : context.Query := ⟨t%"widgets.example",one latest,.ScopedClaims,none⟩
def first : context.Snapshot := ⟨⟨t%"t1",none⟩,seconds 2000,seconds 1500⟩
def second : context.Snapshot := ⟨⟨t%"t2",none⟩,seconds 3000,seconds 1800⟩
def deps (claims : Str := t%"c1") : server.cache.Dependencies := ⟨⟨t%"auth",⟨1,by decide⟩,⟨4,by decide⟩⟩,claims⟩

/-- Alice, pinned at `r1`. -/
def pinned : Result (core.result.Result server.Pin server.Status) := do
  match ← store.Store.new Suite.expected document (.Indexed .ScopedClaims none) with
  | .Err _ => .fail .panic
  | .Ok store => match ← server.Server.register store handlers .FailClosed with
  | .Err _ => .fail .panic
  | .Ok srv => match ← server.Caller.new ⟨t%"alice",t%"alice/1"⟩ with
  | .Err _ => .fail .panic
  | .Ok alice => server.Server.pin srv alice t%"r1"

abbrev Enforced := core.result.Result server.flow.Step server.Status
def lists (aliases : Slice alias.Alias) : Result Enforced := do
  match ← pinned with
  | .Err e => return .Err e
  | .Ok pin =>
    server.point.Pin.authorize_with_aliases pin
      (← request.Call.protobuf t%"suite.v1.WidgetService/ListWidgets" b%"\x0a\x18companies/A/teams/latest") aliases
def calls := do return [← lists (to teamB .Readable),← lists gone]
def plan (address : request.Address) : request.Plan :=
  ⟨one ⟨Suite.listKey,.Parent t%"parent",t%"widgets.list",latest.path,true,false,address,none⟩,nil,t%"",nil,none,none,
    some address,false,none,false,false,false,false⟩
/-- Every sibling of a missing team is allowed, so its absence may be told. -/
def callAnswers : List Enforced := [
  .Ok (.Ready ⟨one (.List teamB),nil,nil,some (plan (.Concrete teamB)),nil⟩),
  .Err ⟨.Single .NotFound,t%"widgets.example",nil⟩]

abbrev Reused := core.result.Result (Option context.Response) server.QueryError
abbrev Life := core.result.Result server.QueryOutput server.QueryError × Option Str ×
  Option (server.cache.SharedProof × Str × freshness.Timestamp × Slice policy.Alert) × List (Option Str) × List Reused
def life : Result (Option Life) := do
  match ← pinned with
  | .Err _ => return none
  | .Ok pin =>
  let miss ← server.cache.Pin.cache_key pin query (to teamB .Readable) (deps)
  let served ← server.point.Pin.query_with_aliases pin query first (to teamB .Readable)
  match served with
  | .Err _ => return none
  | .Ok output =>
  let proof ← server.cache.QueryOutput.shared_proof output (deps)
  match proof with
  | none => return none
  | some proof =>
  let hit := fun aliases claims now => server.cache.Pin.restamp pin proof query aliases second (deps claims) (seconds now)
  let keys := [← server.cache.Pin.cache_key pin query (to teamB .Hidden) (deps),
    ← server.cache.Pin.cache_key pin query nil (deps t%""),
    ← server.cache.Pin.cache_key pin query (to ⟨t%"",nil⟩ .Readable) (deps)]
  return some (served,miss,some (proof,← server.cache.SharedProof.impl.key proof,← server.cache.SharedProof.expires proof,← server.QueryOutput.impl.alerts output),keys,[
    ← hit (to teamB .Readable) t%"c1" 1000,← hit (to teamC .Readable) t%"c1" 1000,
    ← hit (to teamB .Readable) t%"c2" 1000,← hit (to teamB .Readable) t%"c1" 1800,
    ← hit (to ⟨t%"",nil⟩ .Readable) t%"c1" 1000])

def sets : Slice context.KeySet := ⟨[
  ⟨⟨1,by decide⟩,⟨[t%"widgets.compare",t%"widgets.create",t%"widgets.get",t%"widgets.inspect",t%"widgets.search",
    t%"widgets.setDisplayName",t%"widgets.setItemLabel",t%"widgets.setItemOwner",t%"widgets.setOwner",
    t%"widgets.setReaderOwner",t%"widgets.setReviewer",t%"widgets.setSummary",t%"widgets.update"],by change 13 < UScalarTy.Usize.size; decide⟩⟩,
  ⟨⟨2,by decide⟩,one t%"widgets.list"⟩],by change 2 < UScalarTy.Usize.size; decide⟩
def contexts (requested : Slice name.Name) : Slice context.Context := one ⟨teamB,requested,
  ⟨[⟨.Resource teamB,⟨1,by decide⟩,.Deny,nil⟩,⟨.Resource teamB,⟨2,by decide⟩,.Allow,nil⟩],by change 2 < UScalarTy.Usize.size; decide⟩,false⟩
def reply (token : Str) (expires : freshness.Timestamp) : context.Response :=
  ⟨⟨t%"widgets.example",Suite.expectedTag,t%"alice/1",token,expires⟩,.ScopedClaims,sets,contexts (one latest),⟨0,by decide⟩⟩
/-- Each part is length-prefixed; the tag is 7848 bytes long. -/
def key : Str := ⟨⟨b%"proof/1:0:15:widgets.example7848:".val ++ Suite.expectedTag.bytes.val ++
  b%"11:v1:auth:1:45:alice2:c119:companies/A/teams/Bscoped".val,by decide +kernel⟩⟩
def whole : Life := (.Ok ⟨reply t%"t1" (seconds 1500),nil,t%"alice",seconds 2000,⟨0,by decide⟩⟩,some key,
  some (⟨key,.ScopedClaims,sets,contexts nil,seconds 2000⟩,key,seconds 2000,nil),[none,none,none],
  [.Ok (some (reply t%"t2" (seconds 1800))),.Ok none,.Ok none,.Ok none,.Err ⟨.Fault,nil⟩])

kernel_reduction alias_calls : calls = .ok callAnswers
kernel_reduction cached_life : life = .ok (some whole)

#print axioms alias_calls
#print axioms cached_life
run_cmd Lean.Elab.Command.liftTermElabM (AuthzProof.inspectComputations #[``calls,``life])
#reduce (implicits := true) calls
#reduce (implicits := true) life
end ReuseCheck
