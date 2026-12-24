module
public import AuthzProof.JsonScanBound
public import AuthzProof.JsonDecode
public import AuthzProof.RequestJsonTree

/-! Totality and the accepted-message invariants of the request decoder. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do

set_option linter.deprecated.syntax false

namespace AuthzProof.RequestJsonComplete
open Triple

def Decoded (bytes : Slice Std.U8) (message : request.Message) : Prop :=
  JsonDecode.Light bytes message ∧ RequestPaths.Tree message

private theorem with_tree {schema : descriptor.schema.Schema} {method : descriptor.Method}
    {bytes : Slice Std.U8}
    (returns : ⦃⌜True⌝⦄ request.json.decode schema method bytes ⦃⇓ r =>
      ⌜∀ m, r = .Ok m → JsonDecode.Light bytes m⌝⦄) :
    ⦃⌜True⌝⦄ request.json.decode schema method bytes ⦃⇓ r => ⌜∀ m, r = .Ok m → Decoded bytes m⌝⦄ := by
  refine total_iff.mpr fun _ => ?_
  obtain ⟨r, run, bounds⟩ := total returns trivial
  refine ⟨r, run, fun m accepted => ⟨bounds m accepted, ?_⟩⟩
  exact RequestJsonTree.decode_tree (run.trans (congrArg Result.ok accepted))

theorem decode_total (schema : descriptor.schema.Schema) [NameTables.Indexed schema] (method : descriptor.Method) (bytes : Slice Std.U8) :
    ⦃⌜True⌝⦄ request.json.decode schema method bytes
    ⦃⇓ r => ⌜∀ m, r = .Ok m → Decoded bytes m⌝⦄ :=
  with_tree (JsonDecode.decode_spec schema method bytes)

theorem decode_document_total (schema : descriptor.schema.Schema) [NameTables.Indexed schema] (method : descriptor.Method)
    (bytes : Slice Std.U8) (doc : json.Document)
    (parsed : json.parse bytes false = .ok (.Ok doc)) (short : bytes.val.length ≤ 4194304)
    (bounded : JsonParse.Bounded doc (2 * bytes.val.length)) :
    ⦃⌜True⌝⦄ request.json.decode schema method bytes
    ⦃⇓ r => ⌜∀ m, r = .Ok m → Decoded bytes m⌝⦄ :=
  with_tree (JsonDecode.decode_document_spec schema method bytes doc parsed short bounded)

theorem json_scan_number_loop0_bounded (bytes : Slice Std.U8)
    (start pos : Std.Usize) (hlo : start.val ≤ pos.val)
    (hhi : pos.val ≤ bytes.val.length) :
    ∃ endp : Std.Usize,
      json.scan_number_loop0 bytes pos = .ok endp ∧
      start.val ≤ endp.val ∧ endp.val ≤ bytes.val.length := by
  obtain ⟨endp, run, progressed, within⟩ := JsonScanBound.scan_number_loop0_spec bytes pos hhi
  exact ⟨endp, run, Nat.le_trans hlo progressed, within⟩

#print axioms decode_total
#print axioms decode_document_total

end AuthzProof.RequestJsonComplete
