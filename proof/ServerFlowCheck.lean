import Generated
import Lean

/-! Closed kernel reductions of the generated `Server.authorize`,
    `Server.authorize_with_aliases` and `Read.finish` entry points over
    concrete, independently constructed catalogs, callers, calls and
    observations. Each theorem compares the full constructor value directly
    by `rfl`, covering custom streaming, read demand, batch/partial batch,
    alias validation, handler-policy refusal and the finish outcome/refusal,
    validate-only, invalid, disclosure and extra-key permission cases. -/
open Aeneas.Bounded authz
set_option maxRecDepth 200000
set_option maxHeartbeats 400000000

open Lean in
macro "utf8% " text:str : term => do
  let bytes := text.getString.toUTF8.data.map fun b => Syntax.mkNumLit (toString b.toNat)
  `(Str.ofBytes [$bytes,*])

def txt (s : Str) : name.Text := s.bytes
def rootName : name.Name := ⟨⟨[], by decide⟩⟩
def emptyBytes : alloc.vec.Vec Std.U8 := ⟨[], by decide⟩
def emptyChecks : alloc.vec.Vec request.Check := ⟨[], by decide⟩
def emptyItems : alloc.vec.Vec request.Item := ⟨[], by decide⟩
def emptyTexts : alloc.vec.Vec name.Text := ⟨[], by decide⟩
def emptyPatterns : alloc.vec.Vec domain.Pattern := ⟨[], by decide⟩
def emptyFields : alloc.vec.Vec request.Field := ⟨[], by decide⟩
def emptyMessages : alloc.vec.Vec descriptor.schema.Message := ⟨[], by decide⟩
def emptyKey : descriptor.Permission :=
  ⟨txt (utf8% "k"), txt (utf8% ""), txt (utf8% "get"), .Read, false⟩
def emptyBinding : descriptor.Binding :=
  ⟨.Root, emptyPatterns, false, emptyTexts⟩
def emptyRequirement : descriptor.Requirement :=
  ⟨emptyKey, emptyBinding, none⟩
def emptyWriter : Option guards.Writer := none
def rootMessage : descriptor.schema.Message :=
  ⟨⟨0, by decide⟩, txt (utf8% "In"), ⟨[], by decide⟩, false, ⟨⟨[], by decide⟩⟩⟩
def schemaOne : descriptor.schema.Schema :=
  ⟨⟨[], by decide⟩, ⟨[rootMessage], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩⟩
def baseMethod (address : Option descriptor.Address) (batch : Option descriptor.Batch)
    (filter : Option descriptor.Permission) (streaming : Bool) : descriptor.Method :=
  ⟨txt (utf8% "s/M"), txt (utf8% "In"), .Requirements, .ReadOnly,
   ⟨[emptyRequirement], by decide⟩, address, batch, filter, streaming, emptyWriter⟩
def emptyPolicy : store.Policy :=
  ⟨⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩,
    ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩⟩
def emptyHandlers : server.Handlers :=
  ⟨⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩⟩
def emptyCatalog (methods : alloc.vec.Vec descriptor.Method)
    (keys : alloc.vec.Vec descriptor.Key) : descriptor.Catalog :=
  ⟨none, ⟨[], by decide⟩, methods, keys, schemaOne⟩
def baseServer (methods : alloc.vec.Vec descriptor.Method) (keys : alloc.vec.Vec descriptor.Key) : server.Server :=
  ⟨emptyCatalog methods keys, emptyPolicy, .Direct, emptyHandlers, .FailClosed⟩
def callM : request.Call :=
  ⟨txt (utf8% "s/M"), .Protobuf emptyBytes⟩
def rev : Str := utf8% "r1"
def selRead : policy.Selector :=
  ⟨.Any, .Class .Read⟩
def rootGrant : policy.Grant :=
  ⟨rootName, .Selectors ⟨[selRead], by decide⟩, .Permit, .Unrestricted, none, false, false, false⟩
def keyEntry : descriptor.Key :=
  ⟨emptyKey, ⟨[domain.Pattern.mk ⟨[], by decide⟩], by decide⟩⟩

def alice : server.Caller :=
  ⟨txt (utf8% "alice"), txt (utf8% "s1"), .Unrestricted, ⟨[rootGrant], by decide⟩⟩

def customMethod := baseMethod none none none true
def customServer := baseServer (⟨[customMethod], by decide⟩) (⟨[keyEntry], by decide⟩)

-- Direct finish case
def ruleAllow : policy.Rule :=
  ⟨rootName, ⟨[txt (utf8% "k")], by decide⟩, .Permit, none, false, false, false, ⟨0, by decide⟩⟩
def obsAbsent : server.Observation := ⟨rootName, txt (utf8% "r1"), .Absent⟩
def readAbsentValid : server.Read :=
  { «name» := rootName, revision := txt (utf8% "r1"), subject := txt (utf8% "s1"),
    predicates := ⟨[], by decide⟩, evaluations := ⟨[], by decide⟩,
    rules := ⟨[ruleAllow], by decide⟩, errors := .FailClosed,
    denial := ⟨.PermissionDenied, txt (utf8% "d"), txt (utf8% "r"), txt (utf8% "s"), txt (utf8% "k"), txt (utf8% "res")⟩,
    disclose_missing := false, kind := .Write, allow_missing := true, validate_only := false,
    invalid := false, extra_keys := ⟨[], by decide⟩ }

theorem finishReadAbsent :
    server.Read.finish readAbsentValid obsAbsent =
      .ok (.Ok ⟨⟨[server.Effect.Write rootName], by decide⟩, ⟨[], by decide⟩⟩) := rfl

#print axioms finishReadAbsent

-- custom streaming authorize reduction
theorem authorize_custom_stream :
    server.Server.authorize customServer alice callM rev =
      .ok (.Ok ⟨⟨[], by decide⟩,
        server.Step.Complete ⟨⟨[server.Effect.OpenStream], by decide⟩, ⟨[], by decide⟩⟩⟩) := rfl

#print axioms authorize_custom_stream



def getAddress : descriptor.Address :=
  ⟨.Get, txt (utf8% ""), emptyBinding⟩
def readMethod := baseMethod (some getAddress) none none false
def readServer := baseServer (⟨[readMethod], by decide⟩) (⟨[keyEntry], by decide⟩)
def expandedRule : policy.Rule :=
  ⟨rootName, ⟨[txt (utf8% "k")], by decide⟩, .Permit, none, false, false, false, ⟨0, by decide⟩⟩
def expectedRead : server.Read :=
  { «name» := rootName, revision := txt (utf8% "r1"), subject := txt (utf8% "s1"),
    predicates := ⟨[], by decide⟩, evaluations := ⟨[], by decide⟩,
    rules := ⟨[expandedRule], by decide⟩, errors := .FailClosed,
    denial := ⟨.PermissionDenied,
      txt (utf8% "Permission 'k' denied (or the resource might not exist)."),
      txt (utf8% "PERMISSION_DENIED"), txt (utf8% ""), txt (utf8% "k"), txt (utf8% "")⟩,
    disclose_missing := true, kind := .Read, allow_missing := false, validate_only := false,
    invalid := false, extra_keys := ⟨[], by decide⟩ }
theorem authorize_read_demand :
    server.Server.authorize readServer alice callM rev =
      .ok (.Ok ⟨⟨[], by decide⟩, server.Step.Read expectedRead⟩) := rfl
#print axioms authorize_read_demand

def invalidArgumentStatus : server.Status :=
  ⟨.InvalidArgument, txt (utf8% "Invalid argument."), txt (utf8% "INVALID_ARGUMENT"),
   txt (utf8% ""), txt (utf8% ""), txt (utf8% "")⟩

def batchAlways : descriptor.Batch :=
  ⟨txt (utf8% "requests"), none, ⟨[], by decide⟩, .Always⟩
def partialMethod := baseMethod none (some batchAlways) none false
def partialServer := baseServer (⟨[partialMethod], by decide⟩) (⟨[keyEntry], by decide⟩)
theorem authorize_partial_missing_handler :
    server.Server.authorize partialServer alice callM rev =
      .ok (.Err ⟨.PermissionDenied,
        txt (utf8% "Permission 'k' denied (or the resource might not exist)."),
        txt (utf8% "PERMISSION_DENIED"), txt (utf8% ""), txt (utf8% "k"), txt (utf8% "")⟩) := rfl
#print axioms authorize_partial_missing_handler

def batchNever : descriptor.Batch :=
  ⟨txt (utf8% "requests"), none, ⟨[], by decide⟩, .Never⟩
def batchMethod := baseMethod none (some batchNever) none false
def batchServer := baseServer (⟨[batchMethod], by decide⟩) (⟨[keyEntry], by decide⟩)
theorem authorize_batch_empty_invalid :
    server.Server.authorize batchServer alice callM rev =
      .ok (.Err invalidArgumentStatus) := rfl
#print axioms authorize_batch_empty_invalid


def partialHandlers : server.Handlers :=
  ⟨⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[txt (utf8% "s/M")], by decide⟩, ⟨[], by decide⟩⟩
def partialHandlerServer : server.Server :=
  { partialServer with handlers := partialHandlers }
theorem authorize_partial_handler_invalid :
    server.Server.authorize partialHandlerServer alice callM rev =
      .ok (.Err invalidArgumentStatus) := rfl
#print axioms authorize_partial_handler_invalid

def validAlias : alias.Alias := ⟨rootName, some rootName, true, true⟩
def validAliases : alloc.vec.Vec alias.Alias := ⟨[validAlias], by decide⟩
theorem authorize_valid_alias_read :
    server.Server.authorize_with_aliases readServer alice callM rev validAliases =
      .ok (.Ok ⟨⟨[], by decide⟩, server.Step.Read expectedRead⟩) := rfl
#print axioms authorize_valid_alias_read

def denialBase : server.Status :=
  ⟨.PermissionDenied, txt (utf8% "d"), txt (utf8% "r"), txt (utf8% "s"), txt (utf8% "k"), txt (utf8% "")⟩
def memberFacts : policy.Facts := ⟨⟨[], by decide⟩, ⟨[], by decide⟩⟩
def mkRead (rules : alloc.vec.Vec policy.Rule) (denial : server.Status)
    (disclose : Bool) (kind : server.ReadKind) (allowMissing validateOnly invalid : Bool)
    (extra : alloc.vec.Vec name.Text) : server.Read :=
  { «name» := rootName, revision := txt (utf8% "r1"), subject := txt (utf8% "s1"),
    predicates := ⟨[], by decide⟩, evaluations := ⟨[], by decide⟩, rules := rules,
    errors := .FailClosed, denial := denial, disclose_missing := disclose, kind := kind,
    allow_missing := allowMissing, validate_only := validateOnly, invalid := invalid,
    extra_keys := extra }
def obsMember : server.Observation := ⟨rootName, txt (utf8% "r1"), .Member memberFacts⟩
theorem finish_member_allow_read :
    server.Read.finish (mkRead ⟨[expandedRule], by decide⟩ denialBase true .Read false false false ⟨[], by decide⟩) obsMember =
      .ok (.Ok ⟨⟨[server.Effect.Read rootName], by decide⟩, ⟨[], by decide⟩⟩) := rfl
#print axioms finish_member_allow_read

theorem finish_member_deny :
    server.Read.finish (mkRead ⟨[], by decide⟩ denialBase true .Read false false false ⟨[], by decide⟩) obsMember =
      .ok (.Err denialBase) := rfl
#print axioms finish_member_deny

def notFoundStatus : server.Status :=
  ⟨.NotFound, txt (utf8% "Resource not found."), txt (utf8% "NOT_FOUND"),
   txt (utf8% "s"), txt (utf8% ""), txt (utf8% "")⟩
theorem finish_absent_disclose :
    server.Read.finish (mkRead ⟨[], by decide⟩ denialBase true .Read false false false ⟨[], by decide⟩) obsAbsent =
      .ok (.Err notFoundStatus) := rfl
#print axioms finish_absent_disclose

theorem finish_validate_only :
    server.Read.finish (mkRead ⟨[expandedRule], by decide⟩ denialBase true .Read false true false ⟨[], by decide⟩) obsMember =
      .ok (.Ok ⟨⟨[server.Effect.NoChange], by decide⟩, ⟨[], by decide⟩⟩) := rfl
#print axioms finish_validate_only

def invalidStatus : server.Status :=
  ⟨.InvalidArgument, txt (utf8% "Invalid argument."), txt (utf8% "INVALID_ARGUMENT"),
   txt (utf8% "s"), txt (utf8% ""), txt (utf8% "")⟩
theorem finish_invalid_argument :
    server.Read.finish (mkRead ⟨[expandedRule], by decide⟩ denialBase true .Read false false true ⟨[], by decide⟩) obsMember =
      .ok (.Err invalidStatus) := rfl
#print axioms finish_invalid_argument

def extraKey : name.Text := txt (utf8% "x")
theorem finish_extra_permission_denied :
    server.Read.finish (mkRead ⟨[expandedRule], by decide⟩ denialBase true .Read false false false ⟨[extraKey], by decide⟩) obsMember =
      .ok (.Err ⟨.PermissionDenied,
        txt (utf8% "Permission 'x' denied (or the resource might not exist)."),
        txt (utf8% "PERMISSION_DENIED"), txt (utf8% "s"), txt (utf8% "x"), txt (utf8% "")⟩) := rfl
#print axioms finish_extra_permission_denied


theorem finish_absent_write_allow :
    server.Read.finish (mkRead ⟨[expandedRule], by decide⟩ denialBase false .Write true false false ⟨[], by decide⟩) obsAbsent =
      .ok (.Ok ⟨⟨[server.Effect.Write rootName], by decide⟩, ⟨[], by decide⟩⟩) := rfl
#print axioms finish_absent_write_allow

theorem finish_absent_write_denied :
    server.Read.finish (mkRead ⟨[], by decide⟩ denialBase false .Write true false false ⟨[], by decide⟩) obsAbsent =
      .ok (.Err denialBase) := rfl
#print axioms finish_absent_write_denied

theorem finish_absent_delete_disclose :
    server.Read.finish (mkRead ⟨[], by decide⟩ denialBase true .Delete true true false ⟨[], by decide⟩) obsAbsent =
      .ok (.Ok ⟨⟨[server.Effect.NoChange], by decide⟩, ⟨[], by decide⟩⟩) := rfl
#print axioms finish_absent_delete_disclose

def policyName : name.Text := txt (utf8% "p")
def handlerPolicyMethod : descriptor.Method :=
  ⟨txt (utf8% "s/M"), txt (utf8% "In"), .HandlerPolicy policyName, .ReadOnly,
   ⟨[], by decide⟩, none, none, none, false, emptyWriter⟩
def handlerPolicyServer : server.Server :=
  baseServer (⟨[handlerPolicyMethod], by decide⟩) (⟨[], by decide⟩)
theorem authorize_handler_policy_unregistered :
    server.Server.authorize handlerPolicyServer alice callM rev =
      .ok (.Err ⟨.PermissionDenied,
        txt (utf8% "Permission '' denied (or the resource might not exist)."),
        txt (utf8% "PERMISSION_DENIED"), txt (utf8% ""), txt (utf8% ""), txt (utf8% "")⟩) := rfl
#print axioms authorize_handler_policy_unregistered
