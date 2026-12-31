import Suite

/-! One more annotation. The two descriptor sets differ only in ListWidgets, so
    the build-time review names exactly the key the viewer role gains, and the
    same policy then serves the call. -/
open Aeneas.Bounded authz
namespace ListWidgets
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 1500000000
set_option pp.structureInstances false
set_option pp.deepTerms true
set_option pp.maxSteps 2000000

open Lean Elab Term in
elab "bundle% " path:str : term => do
  let file ← IO.FS.readBinFile path.getString
  let byte := mkApp (mkConst ``UScalar.wrap) (mkConst ``UScalarTy.U8)
  Meta.mkListLit (mkConst ``Std.U8) (file.data.toList.map fun b => mkApp byte (mkNatLit b.toNat))

def service := t%"widgets.v1.WidgetService"
def widgetType := t%"widgets.example/Widget"
def team : name.Name :=
  ⟨t%"companies/A/teams/B",⟨[t%"companies",t%"A",t%"teams",t%"B"],by decide⟩⟩
def viewer : policy.document.Role := ⟨t%"viewer",⟨[⟨.Exact widgetType,.Class .Read⟩],by decide⟩⟩
def grants : policy.document.Policy :=
  ⟨⟨[viewer],by decide⟩,⟨[⟨.Subject t%"alice",
      ⟨team,.Roles ⟨[t%"viewer"],by decide⟩,.Permit,.Unrestricted,none,false,false⟩⟩],by decide⟩,
    ⟨[],by decide⟩,⟨[],by decide⟩,⟨[],by decide⟩,⟨[],by decide⟩,⟨[],by decide⟩⟩
def first : Slice Std.U8 := ⟨bundle% "../tests/fixtures/get.pb",by decide +kernel⟩
def second : Slice Std.U8 := ⟨bundle% "../tests/fixtures/widgets.pb",by decide +kernel⟩

inductive Release where
  | invalidBefore (error : descriptor.RegistrationError)
  | invalidAfter (error : descriptor.RegistrationError)
  | invalidPolicy (diff : policy.evolution.CapabilityDiff) (error : policy.expand.PolicyError)
  | deployed (diff : policy.evolution.CapabilityDiff) (call : core.result.Result server.flow.Step server.Status)

def upgrade : Result Release := do
  match ← descriptor.register.Catalog.interpret first service with
  | .Err e => return .invalidBefore e
  | .Ok before =>
    match ← descriptor.register.Catalog.interpret second service with
    | .Err e => return .invalidAfter e
    | .Ok after =>
      let report ← policy.evolution.Catalog.capability_diff after (some before) grants.roles
      match ← server.Server.new after grants with
      | .Err e => return .invalidPolicy report e
      | .Ok api =>
        match ← server.Caller.new ⟨t%"alice",t%"alice/1"⟩ with
        | .Err e => return .invalidPolicy report e
        | .Ok alice =>
          let call ← request.Call.protobuf t%"widgets.v1.WidgetService/ListWidgets" b%"\x0a\x13companies/A/teams/B"
          return .deployed report (← server.Server.authorize api alice call)

def listing := t%"widgets.v1.WidgetService/ListWidgets"
def change : policy.evolution.RoleChange :=
  ⟨t%"viewer",⟨[t%"widgets.list"],by decide⟩,⟨[],by decide⟩,⟨[listing],by decide⟩,⟨[],by decide⟩,⟨[],by decide⟩⟩
def plan : request.Plan :=
  ⟨⟨[⟨⟨t%"widgets.list",widgetType,t%"list",.Read,false⟩,.Parent t%"parent",t%"widgets.list",team.path,false,false,
      .Concrete team,none⟩],by decide⟩,
    ⟨[],by decide⟩,t%"",⟨[],by decide⟩,none,none,some (.Concrete team),false,none,false,false,false,false⟩
def expected : Release := .deployed
  ⟨none,⟨[change],by decide⟩,⟨[],by decide⟩,⟨[⟨listing,.Added,⟨[],by decide⟩⟩],by decide⟩,⟨[⟨t%"widgets.list",.Added,⟨[],by decide⟩⟩],by decide⟩,⟨[],by decide⟩⟩
  (.Ok (.Ready ⟨⟨[.List team],by decide⟩,⟨[],by decide⟩,⟨[],by decide⟩,some plan,⟨[],by decide⟩⟩))

kernel_reduction one_annotation : upgrade = .ok expected
#print axioms one_annotation
run_cmd Lean.Elab.Command.liftTermElabM (AuthzProof.inspectComputations #[``upgrade,``expected])
#reduce (implicits := true) upgrade
end ListWidgets
