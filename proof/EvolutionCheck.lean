import Suite.Catalog

/-! §3.7 and §3.8. Reviewing a release against the roles in use, and fencing a
    replica by revision. The next release retires `compare`, adds `export`,
    and lets InspectWidget change state. A viewer can no longer call it. The first
    release is compared with nothing. -/
open Aeneas.Bounded authz
namespace EvolutionCheck
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 1500000000
set_option pp.structureInstances false
set_option pp.deepTerms true
set_option pp.maxSteps 2000000

def nil {α : Type} : Slice α := ⟨[],by change 0 < UScalarTy.Usize.size; decide⟩
def one {α : Type} (x : α) : Slice α := ⟨[x],by change 1 < UScalarTy.Usize.size; decide⟩
def exportKey : descriptor.Permission := ⟨t%"widgets.export",Suite.widgetType,t%"export",.Read,false⟩
def inspect := t%"suite.v1.WidgetService/InspectWidget"
def next : descriptor.Catalog := {Suite.expected with
  keys := ⟨(Suite.keys.val.take 12) ++ [⟨exportKey,Suite.widgets⟩] ++ Suite.keys.val.drop 13,by decide⟩
  methods := ⟨Suite.methods.val.map fun m => if m.rpc.bytes.val.map (·.val) = inspect.bytes.val.map (·.val) then {m with effect := .Mutating} else m,by decide⟩}

def viewer : policy.document.Role := ⟨t%"viewer",one ⟨.Exact Suite.widgetType,.Class .Read⟩⟩
def comparer : policy.document.Role := ⟨t%"comparer",one ⟨.Exact Suite.widgetType,.Operation t%"compare"⟩⟩
def retired : policy.document.Role := ⟨t%"retired",⟨[⟨.Exact Suite.widgetType,.Operation t%"get"⟩,
  ⟨.Exact t%"widgets.example/Gone",.Class .Read⟩],by change 2 < UScalarTy.Usize.size; decide⟩⟩
def empty : policy.document.Role := ⟨t%"empty",nil⟩
def roles : Slice policy.document.Role := ⟨[viewer,comparer,retired,empty],by change 4 < UScalarTy.Usize.size; decide⟩

def diff := policy.evolution.Catalog.capability_diff next (some Suite.expected) roles
/-- A type that is gone voids its whole role on both sides, so nothing moved. -/
def changes : policy.evolution.CapabilityDiff := ⟨none,⟨[
    ⟨t%"viewer",one t%"widgets.export",one t%"widgets.compare",nil,one inspect,nil⟩,
    ⟨t%"comparer",nil,one t%"widgets.compare",nil,nil,one (.Invalid ⟨0,by decide⟩ .InvalidOperation)⟩,
    ⟨t%"retired",nil,nil,nil,nil,one (.Invalid ⟨1,by decide⟩ .InvalidResourceType)⟩,
    ⟨t%"empty",nil,nil,nil,nil,one .EmptySelection⟩],by change 4 < UScalarTy.Usize.size; decide⟩,
  one ⟨inspect,.ReadOnly,.Mutating⟩,nil,
  ⟨[⟨t%"widgets.compare",.Removed,nil⟩,⟨t%"widgets.export",.Added,nil⟩],by change 2 < UScalarTy.Usize.size; decide⟩,nil⟩

def launch := policy.evolution.Catalog.capability_diff Suite.expected none (one viewer)
def launched : policy.evolution.CapabilityDiff := ⟨some ⟨none,some t%"widgets.example"⟩,
  one ⟨t%"viewer",⟨[t%"widgets.get",t%"widgets.list",t%"widgets.inspect",t%"widgets.compare",t%"widgets.search"],by change 5 < UScalarTy.Usize.size; decide⟩,nil,
    ⟨[t%"suite.v1.WidgetService/GetWidget",t%"suite.v1.WidgetService/ListWidgets",inspect,
      t%"suite.v1.WidgetService/SearchWidgets",t%"suite.v1.WidgetService/BatchGetWidgets"],by change 5 < UScalarTy.Usize.size; decide⟩,nil,nil⟩,
  nil,⟨Suite.methods.val.map fun m => ⟨m.rpc,.Added,nil⟩,by decide⟩,⟨Suite.keys.val.map fun k => ⟨k.permission.key,.Added,nil⟩,by decide⟩,
  one ⟨Suite.widgetType,.Added,nil⟩⟩

def expand := policy.evolution.Catalog.expand_role
def expansions : Result (List (core.result.Result (Slice Str) policy.expand.PolicyError)) := do
  return [← expand Suite.expected viewer,← expand next comparer,← expand next retired,← expand next empty,
    ← expand next {viewer with name := t%""}]
def expanded : List (core.result.Result (Slice Str) policy.expand.PolicyError) := [
  .Ok ⟨[t%"widgets.get",t%"widgets.list",t%"widgets.inspect",t%"widgets.compare",t%"widgets.search"],by change 5 < UScalarTy.Usize.size; decide⟩,
  .Err .InvalidOperation,.Err .InvalidResourceType,.Err .EmptySelection,.Err .InvalidRole]

open freshness
def rev (epoch counter : Nat) : Revision := ⟨t%"auth",UScalar.wrap .U64 epoch,UScalar.wrap .U64 counter⟩
def limit : Std.U64 := ⟨9007199254740991,by decide⟩
def parse := Revision.Insts.CoreStrTraitsFromStrSourceError.from_str
def revisions : Result (List (core.result.Result Revision SourceError)) := do
  let token ← Revision.to_token (rev 2 7)
  return [← Revision.new t%"auth" ⟨2,by decide⟩ ⟨7,by decide⟩,← parse token,
    ← Revision.new t%"auth" ⟨1,by decide⟩ limit,← Revision.new t%"auth" ⟨1,by decide⟩ ⟨9007199254740992,by decide⟩,
    ← Revision.new t%"" ⟨1,by decide⟩ ⟨1,by decide⟩,← Revision.new t%"a:b" ⟨1,by decide⟩ ⟨1,by decide⟩,
    ← Revision.new t%"auth" ⟨0,by decide⟩ ⟨1,by decide⟩,← parse t%"v1:auth:02:7",← parse t%"v1:auth:2:7:"]

def ask (source : core.result.Result Source SourceError) : List (Option Str) →
    Result (core.result.Result (List (core.result.Result SnapshotToken FenceError)) SourceError)
  | [] => match source with
    | .Ok _ => return .Ok []
    | .Err e => return .Err e
  | floor :: rest => do match source with
    | .Err e => return .Err e
    | .Ok s =>
      let head ← Source.fence s floor
      match ← ask source rest with
      | .Ok tail => return .Ok (head :: tail)
      | .Err e => return .Err e
def fences := do
  return [← ask (← Source.impl.replica (rev 2 7) ⟨2,by decide⟩ .Active)
      [none,some t%"",some t%"v1:auth:2:7",some t%"v1:auth:2:8",some t%"v1:auth:3:0",some t%"v1:auth:1:9",
        some t%"v1:other:9:9",some t%"v1:auth:2"],
    ← ask (← Source.impl.replica (rev 2 7) ⟨2,by decide⟩ .FloorUnplaceable) [none,some t%"v1:auth:2:1",some t%"v1:auth:1:9"],
    ← ask (← Source.impl.replica (rev 2 7) ⟨3,by decide⟩ .Active) [none,some t%"junk"],
    ← ask (← Source.impl.replica (rev 2 7) ⟨1,by decide⟩ .Active) [none],
    ← ask (← Source.current t%"opaque") [some t%"junk"],
    ← ask (← Source.current t%"") [none]]
def held : core.result.Result SnapshotToken FenceError := .Ok t%"v1:auth:2:7"

kernel_reduction review : diff = .ok changes
kernel_reduction first_release : launch = .ok launched
kernel_reduction role_keys : expansions = .ok expanded
kernel_reduction revision_codec : revisions = .ok [.Ok (rev 2 7),.Ok (rev 2 7),.Ok (rev 1 9007199254740991),
  .Err .InvalidRevision,.Err .InvalidRevision,.Err .InvalidRevision,.Err .InvalidRevision,.Err .InvalidRevision,.Err .InvalidRevision]
kernel_reduction fencing : fences = .ok [
  .Ok [held,held,held,.Err .Unavailable,.Err .Unavailable,held,held,.Err .InvalidFloor],
  .Ok [held,.Err .Unavailable,held],.Ok [.Err .Unavailable,.Err .InvalidFloor],.Err .InvalidEpoch,
  .Ok [.Ok t%"opaque"],.Err .EmptyToken]

#print axioms review
#print axioms first_release
#print axioms role_keys
#print axioms revision_codec
#print axioms fencing
run_cmd Lean.Elab.Command.liftTermElabM (AuthzProof.inspectComputations #[``diff,``launch,``expansions,``revisions,``fences])
#reduce (implicits := true) diff
#reduce (implicits := true) launch
#reduce (implicits := true) expansions
#reduce (implicits := true) revisions
#reduce (implicits := true) fences
end EvolutionCheck
