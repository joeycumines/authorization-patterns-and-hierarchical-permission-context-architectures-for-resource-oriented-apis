module
import Lean
public import AuthzProof.Server
public import AuthzProof.Construction
public import AuthzProof.Primitives

/-! Public server entry points beyond the read lifecycle: status
    constructors, handler-policy obligations and `Proceed::begin`/obligation
    projections. Closed reductions inspect full status/proceed values. -/
@[expose] public section
open Aeneas.Bounded authz
open Lean in
macro "utf8% " text:str : term => do
  let bytes := text.getString.toUTF8.data.map fun b => Syntax.mkNumLit (toString b.toNat)
  `(Str.ofBytes [$bytes,*])
namespace AuthzProof.ServerLaws
open AuthzProof

theorem status_error_exact (domain : name.Text) (code : server.Code)
    (reason message : Str) :
    server.Status.error domain code reason message =
      .ok ⟨code, message.bytes, reason.bytes, domain,
        (Str.ofBytes []).bytes, (Str.ofBytes []).bytes⟩ := by
  unfold server.Status.error
  have hm : name.Text.Insts.CoreConvertFromShared0Str.from message = .ok message.bytes :=
    textFrom message
  have hr : name.Text.Insts.CoreConvertFromShared0Str.from reason = .ok reason.bytes :=
    textFrom reason
  have he : name.Text.Insts.CoreConvertFromShared0Str.from (Str.ofBytes []) =
      .ok (Str.ofBytes []).bytes := textFrom (Str.ofBytes [])
  simp only [hm, hr, textClone, he, bind_ok]

theorem invalid_argument_exact (domain : name.Text) :
    server.Status.invalid_argument domain =
      .ok ⟨.InvalidArgument, (utf8% "Invalid argument.").bytes,
        (utf8% "INVALID_ARGUMENT").bytes, domain,
        (Str.ofBytes []).bytes, (Str.ofBytes []).bytes⟩ := by
  exact status_error_exact domain .InvalidArgument _ _

theorem not_found_exact (domain : name.Text) :
    server.Status.not_found domain =
      .ok ⟨.NotFound, (utf8% "Resource not found.").bytes,
        (utf8% "NOT_FOUND").bytes, domain,
        (Str.ofBytes []).bytes, (Str.ofBytes []).bytes⟩ := by
  exact status_error_exact domain .NotFound _ _

theorem already_exists_exact (domain : name.Text) :
    server.Status.already_exists domain =
      .ok ⟨.AlreadyExists, (utf8% "Resource already exists.").bytes,
        (utf8% "ALREADY_EXISTS").bytes, domain,
        (Str.ofBytes []).bytes, (Str.ofBytes []).bytes⟩ := by
  exact status_error_exact domain .AlreadyExists _ _

theorem failed_precondition_exact (domain : name.Text) :
    server.Status.failed_precondition domain =
      .ok ⟨.FailedPrecondition, (utf8% "Failed precondition.").bytes,
        (utf8% "FAILED_PRECONDITION").bytes, domain,
        (Str.ofBytes []).bytes, (Str.ofBytes []).bytes⟩ := by
  exact status_error_exact domain .FailedPrecondition _ _

theorem aborted_exact (domain : name.Text) :
    server.Status.aborted domain =
      .ok ⟨.Aborted, (utf8% "Operation aborted.").bytes,
        (utf8% "ABORTED").bytes, domain,
        (Str.ofBytes []).bytes, (Str.ofBytes []).bytes⟩ := by
  exact status_error_exact domain .Aborted _ _

theorem unimplemented_exact (domain : name.Text) :
    server.Status.unimplemented domain =
      .ok ⟨.Unimplemented, (utf8% "Method not implemented.").bytes,
        (utf8% "UNIMPLEMENTED").bytes, domain,
        (Str.ofBytes []).bytes, (Str.ofBytes []).bytes⟩ := by
  exact status_error_exact domain .Unimplemented _ _

theorem unavailable_exact (domain : name.Text) :
    server.Status.unavailable domain =
      .ok ⟨.Unavailable, (utf8% "Service unavailable.").bytes,
        (utf8% "UNAVAILABLE").bytes, domain,
        (Str.ofBytes []).bytes, (Str.ofBytes []).bytes⟩ := by
  exact status_error_exact domain .Unavailable _ _

section
private def txt (s : Str) : name.Text := s.bytes

private def emptyCatalog : descriptor.Catalog :=
  ⟨none, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩,
    ⟨⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩⟩⟩

private def emptyPolicy : store.Policy :=
  ⟨⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩,
    ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩⟩

private def policyName : name.Text := txt (utf8% "recheck")

private def handlerMethod : descriptor.Method :=
  ⟨txt (utf8% "s/M"), txt (utf8% "s/MRequest"),
   .HandlerPolicy policyName, .ReadOnly, ⟨[], by decide⟩, none, none, none,
   false, none⟩

private def handlerCatalog : descriptor.Catalog :=
  ⟨some (txt (utf8% "s.example")), ⟨[], by decide⟩,
   ⟨[handlerMethod], by decide⟩, ⟨[], by decide⟩,
   ⟨⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩⟩⟩

private def handlerServer : server.Server :=
  ⟨handlerCatalog, emptyPolicy, .Direct,
   ⟨⟨[policyName], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩,
    ⟨[], by decide⟩, ⟨[], by decide⟩⟩, .FailClosed⟩

private def aliceCaller : server.Caller :=
  ⟨txt (utf8% "alice"), txt (utf8% "alice/session-1"), .Unrestricted, ⟨[], by decide⟩⟩

private def handlerCall : request.Call :=
  ⟨txt (utf8% "s/M"), .Protobuf ⟨[], by decide⟩⟩

private theorem invalid_argument_reduce :
    server.Status.invalid_argument (txt (utf8% "s.example")) =
      .ok ⟨.InvalidArgument, (utf8% "Invalid argument.").bytes,
        (utf8% "INVALID_ARGUMENT").bytes, (utf8% "s.example").bytes,
        (Str.ofBytes []).bytes, (Str.ofBytes []).bytes⟩ := rfl

private theorem handler_policy_reduce :
    (do
      let r ← server.Server.authorize handlerServer aliceCaller handlerCall (utf8% "r1")
      match r with
      | .Err _ => pure (none : Option (List server.Obligation × server.Step))
      | .Ok gate =>
        let obligations ← server.Proceed.impl.obligations gate
        let step ← server.Proceed.begin gate
        pure (some (obligations.val, step))) =
    .ok (some (
      [server.Obligation.HandlerPolicy policyName],
      .Complete ⟨⟨[server.Effect.NoChange], by decide⟩, ⟨[], by decide⟩⟩)) := rfl

#print axioms status_error_exact
#print axioms invalid_argument_exact
#print axioms handler_policy_reduce
end
end AuthzProof.ServerLaws
