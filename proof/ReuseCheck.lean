import Suite.Catalog
import Suite.Etag

/-! §§3.4 and 3.8. A team reached by the alias `latest`, on both sides of the
    projection cache. The alias is resolved afresh for enforcement and for the
    query, the shared proof forgets it, and a later session is answered from the
    proof under its own token and the earliest deadline. After a moved alias, a
    changed claim or a passed deadline the answer is computed again, and a
    hidden target has no key. -/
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
def state : freshness.Standing := .Current (some ⟨t%"auth",⟨1,by decide⟩,⟨4,by decide⟩⟩)
def first : context.Snapshot := ⟨⟨t%"t1",state⟩,seconds 2000,seconds 1500⟩
def second : context.Snapshot := ⟨⟨t%"t2",state⟩,seconds 3000,seconds 1800⟩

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

abbrev Answer := core.result.Result server.QueryOutput server.QueryError
abbrev Life := List (Slice Str) × Answer × Slice server.cache.SharedProof × List (Str × freshness.Timestamp) × List Answer
def life : Result (Option Life) := do
  match ← pinned with
  | .Err _ => return none
  | .Ok pin =>
  let keys := fun aliases claims => server.cache.Pin.cache_keys pin query first aliases claims
  let served ← server.cache.Pin.query_with_proofs pin query first (to teamB .Readable) ⟨t%"c1",nil,seconds 1000⟩
  match served with
  | .Err _ => return none
  | .Ok output =>
  let proofs ← server.cache.QueryOutput.shared_proofs output
  let again := fun aliases claims now => server.cache.Pin.query_with_proofs pin query second aliases ⟨claims,proofs,seconds now⟩
  return some ([← keys (to teamB .Readable) t%"c1",← keys (to teamB .Hidden) t%"c1",← keys (to teamB .Readable) t%"",
      ← keys (to ⟨t%"",nil⟩ .Readable) t%"c1"],served,proofs,
    ← proofs.val.mapM (fun proof => do return (← server.cache.SharedProof.key proof,← server.cache.SharedProof.impl.expires proof)),[
    ← again (to teamB .Readable) t%"c1" 1999,← again (to teamC .Readable) t%"c1" 1999,
    ← again (to teamB .Readable) t%"c2" 1999,← again (to teamB .Readable) t%"c1" 2000,
    ← again (to ⟨t%"",nil⟩ .Readable) t%"c1" 1999])

def sets : Slice context.KeySet := ⟨[
  ⟨⟨1,by decide⟩,⟨[t%"widgets.compare",t%"widgets.create",t%"widgets.get",t%"widgets.inspect",t%"widgets.search",
    t%"widgets.setDisplayName",t%"widgets.setItemLabel",t%"widgets.setItemOwner",t%"widgets.setOwner",
    t%"widgets.setReaderOwner",t%"widgets.setReviewer",t%"widgets.setSummary",t%"widgets.update"],by change 13 < UScalarTy.Usize.size; decide⟩⟩,
  ⟨⟨2,by decide⟩,one t%"widgets.list"⟩],by change 2 < UScalarTy.Usize.size; decide⟩
def claims (team : name.Name) : Slice context.Group :=
  ⟨[⟨.Resource team,⟨1,by decide⟩,.Deny,nil⟩,⟨.Resource team,⟨2,by decide⟩,.Allow,nil⟩],by change 2 < UScalarTy.Usize.size; decide⟩
def reply (token : Str) (expires : freshness.Timestamp) (team : name.Name) : context.Response :=
  ⟨⟨t%"widgets.example",Suite.expectedTag,t%"alice/1",token,expires⟩,.ScopedClaims,sets,one ⟨team,one latest,claims team,false⟩,⟨0,by decide⟩⟩
/-- What Alice's answers rest on. Each part follows its length; the tag is 66 bytes long. She brought neither grants nor
    limits, which is spelled `-0:+0:` and has this SHA-256 digest. -/
def basis (digest : Str) : List Std.U8 := b%"proof/2:0:15:widgets.example66:".val ++ Suite.expectedTag.bytes.val ++
  b%"11:v1:auth:1:45:alice66:\"d61f5d6544b98224707406cad371b977897ff77e2683edc6535f220f19ed3877\"2:".val ++ digest.bytes.val ++ b%"s".val
def c1 : Str := ⟨⟨basis t%"c1",by decide +kernel⟩⟩
def c2 : Str := ⟨⟨basis t%"c2",by decide +kernel⟩⟩
def key : Str := ⟨⟨basis t%"c1" ++ b%"19:companies/A/teams/B".val,by decide +kernel⟩⟩
def computed : Slice Std.Usize := one ⟨0,by decide⟩
def whole : Life := ([one key,nil,nil,nil],
  .Ok ⟨reply t%"t1" (seconds 1500) teamB,nil,c1,computed,seconds 2000⟩,
  one ⟨c1,teamB,claims teamB,sets,seconds 2000⟩,[(key,seconds 2000)],[
  .Ok ⟨reply t%"t2" (seconds 1800) teamB,nil,c1,nil,seconds 3000⟩,
  .Ok ⟨reply t%"t2" (seconds 1800) teamC,nil,c1,computed,seconds 3000⟩,
  .Ok ⟨reply t%"t2" (seconds 1800) teamB,nil,c2,computed,seconds 3000⟩,
  .Ok ⟨reply t%"t2" (seconds 1800) teamB,nil,c1,computed,seconds 3000⟩,
  .Err ⟨.Fault,nil⟩])

kernel_reduction alias_calls : calls = .ok callAnswers
kernel_reduction cached_life : life = .ok (some whole)

#print axioms alias_calls
#print axioms cached_life
run_cmd Lean.Elab.Command.liftTermElabM (AuthzProof.inspectComputations #[``calls,``life])
#reduce (implicits := true) calls
#reduce (implicits := true) life
end ReuseCheck
