module
public import Generated

/-! Server enforcement and projection entry points (§§4.3–4.5):
    unknown RPC refusal with zero reads, read-kind mapping, dry-run/invalid
    member completion, authoritative denial, and closed kernel reductions. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.Server

theorem authorize_uses_empty_aliases (service : server.Server) (caller : server.Caller)
    (call : request.Call) (revision : Str) :
    server.Server.authorize service caller call revision =
      server.Server.authorize_with_aliases service caller call revision ⟨[], by decide⟩ := rfl

theorem read_kind_for_total (op : descriptor.Standard) :
    ∃ k, server.read_kind_for op = .ok k ∧
      (op = .Get ∨ op = .BatchGet → k = .Read) ∧
      (op = .Create ∨ op = .Update ∨ op = .BatchCreate ∨ op = .BatchUpdate → k = .Write) ∧
      (op = .Delete ∨ op = .BatchDelete → k = .Delete) ∧
      (op = .List → k = .List) := by
  cases op <;> simp [server.read_kind_for]

theorem read_kind_for_method_streaming (op : descriptor.Standard) :
    server.read_kind_for_method true op = .ok .OpenStream := by
  rfl

theorem read_kind_for_method_unary (op : descriptor.Standard) :
    server.read_kind_for_method false op = server.read_kind_for op := by
  rfl

theorem finish_allow_invalid_refuses (kind : server.ReadKind) (validateOnly : Bool)
    (domain : name.Text) (target : name.Name) :
    ∃ st, server.finish_allow kind validateOnly true domain target = .ok (.Err st) ∧
      st.code = .InvalidArgument := by
  have hclone : name.Text.Insts.CoreCloneClone.clone domain = .ok domain := by
    cases domain with
    | mk l p =>
      have h : ∀ xs : List Std.U8, alloc.vec.cloneElements core.clone.CloneU8 xs = .ok xs := by
        intro xs; induction xs with
        | nil => rfl
        | cons x xs ih =>
          rw [alloc.vec.cloneElements]
          show (do let y ← Result.ok x; let ys ← alloc.vec.cloneElements core.clone.CloneU8 xs; Result.ok (y :: ys)) = .ok (x :: xs)
          rw [ih]; rfl
      unfold name.Text.Insts.CoreCloneClone.clone alloc.vec.CloneVec.clone
      dsimp only
      split
      · rename_i ys hys; rw [h l] at hys; cases hys; rfl
      · rename_i e he; rw [h l] at he; cases he
      · rename_i he; rw [h l] at he; cases he
  unfold server.finish_allow server.Status.invalid_argument server.Status.error
  have hm : name.Text.Insts.CoreConvertFromShared0Str.from
      (Str.ofBytes [73, 110, 118, 97, 108, 105, 100, 32, 97, 114, 103, 117, 109, 101, 110, 116, 46]) =
      .ok (Str.ofBytes [73, 110, 118, 97, 108, 105, 100, 32, 97, 114, 103, 117, 109, 101, 110, 116, 46]).bytes := rfl
  have hr : name.Text.Insts.CoreConvertFromShared0Str.from
      (Str.ofBytes [73, 78, 86, 65, 76, 73, 68, 95, 65, 82, 71, 85, 77, 69, 78, 84]) =
      .ok (Str.ofBytes [73, 78, 86, 65, 76, 73, 68, 95, 65, 82, 71, 85, 77, 69, 78, 84]).bytes := rfl
  have he : name.Text.Insts.CoreConvertFromShared0Str.from (Str.ofBytes []) = .ok (Str.ofBytes []).bytes := rfl
  refine ⟨{ code := .InvalidArgument,
            message := (Str.ofBytes [73, 110, 118, 97, 108, 105, 100, 32, 97, 114, 103, 117, 109, 101, 110, 116, 46]).bytes,
            reason := (Str.ofBytes [73, 78, 86, 65, 76, 73, 68, 95, 65, 82, 71, 85, 77, 69, 78, 84]).bytes,
            domain := domain,
            permission := (Str.ofBytes []).bytes,
            resource := (Str.ofBytes []).bytes }, ?_, rfl⟩
  simp [hm, hr, hclone, he]

theorem finish_allow_validate_only_no_effect (kind : server.ReadKind)
    (domain : name.Text) (target : name.Name) :
    server.finish_allow kind true false domain target =
      .ok (.Ok ⟨⟨[.NoChange], by decide⟩, ⟨[], by decide⟩⟩) := by
  rfl

section
private def txt (bytes : List Nat) (fits : bytes.length < UScalarTy.Usize.size := by decide)
    (byteRange : ∀ x ∈ bytes, x < 256 := by decide) : name.Text :=
  (Str.ofBytes bytes fits byteRange).bytes

private def emptyCatalog : descriptor.Catalog :=
  ⟨none, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩,
    ⟨⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩⟩⟩

private def emptyPolicy : store.Policy :=
  ⟨⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩,
    ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩⟩

private def noHandlers : server.Handlers :=
  ⟨⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩⟩

private def emptyServer : server.Server :=
  ⟨emptyCatalog, emptyPolicy, .Direct, noHandlers, .FailClosed⟩

private def alice : server.Caller :=
  ⟨txt [97, 108, 105, 99, 101], txt [115, 49], .Unrestricted, ⟨[], by decide⟩⟩

private def unknownCall : request.Call :=
  ⟨txt [115, 47, 77], .Protobuf ⟨[], by decide⟩⟩

private theorem unknown_rpc_denied_zero_reads :
    (do
      let res ← server.Server.authorize emptyServer alice unknownCall (Str.ofBytes [114, 49] (by decide) (by decide))
      match res with
      | .Err st => Result.ok st.code
      | .Ok _ => Result.ok server.Code.NotFound) =
    .ok server.Code.PermissionDenied := rfl

private def rootName : name.Name := ⟨⟨[], by decide⟩⟩

private def rawName : name.Name := ⟨⟨[txt [97]], by decide⟩⟩

private def malformedAlias : alias.Alias :=
  ⟨rootName, some rawName, true, true⟩

private theorem malformed_alias_fault_reduce :
    (do
      let result ← server.Server.authorize_with_aliases emptyServer alice unknownCall
        (Str.ofBytes [114, 49] (by decide) (by decide))
        ⟨[malformedAlias], by decide⟩
      match result with
      | .Err status =>
        Result.ok (status.code, status.message, status.reason, status.domain,
          status.permission, status.resource)
      | .Ok _ =>
        Result.ok (server.Code.PermissionDenied, txt [], txt [], txt [], txt [], txt [])) =
    .ok (server.Code.ServerFault, txt [65, 117, 116, 104, 111, 114, 105, 122, 97, 116, 105, 111, 110, 32, 117, 110, 97, 118, 97, 105, 108, 97, 98, 108, 101, 46], txt [65, 85, 84, 72, 79, 82, 73, 90, 65, 84, 73, 79, 78, 95, 69, 82, 82, 79, 82], txt [], txt [], txt []) := rfl

private theorem catalog_etag_reduce :
    descriptor.Catalog.etag emptyCatalog =
      .ok (txt [34, 118, 49, 45, 82, 48, 91, 93, 75, 48, 91, 93, 77, 48, 91, 93, 34]) := rfl

#reduce descriptor.Catalog.etag emptyCatalog
#reduce server.Server.authorize emptyServer alice unknownCall (Str.ofBytes [114, 49] (by decide) (by decide))

#print axioms authorize_uses_empty_aliases
#print axioms read_kind_for_total
#print axioms read_kind_for_method_streaming
#print axioms finish_allow_invalid_refuses
#print axioms finish_allow_validate_only_no_effect
#print axioms unknown_rpc_denied_zero_reads
#print axioms malformed_alias_fault_reduce
#print axioms catalog_etag_reduce
end

end AuthzProof.Server
