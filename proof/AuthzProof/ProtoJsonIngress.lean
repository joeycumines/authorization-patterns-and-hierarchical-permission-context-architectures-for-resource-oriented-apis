module
public import AuthzProof.ProtoJsonSchedule
public import AuthzProof.RawJsonBody

/-! Connecting the raw grammar to exact document outcomes. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do

set_option linter.deprecated.syntax false

namespace AuthzProof.ProtoJson
open Triple

theorem decode_accepts_iff_of_tasks (schema : descriptor.schema.Schema) [NameTables.Indexed schema] (method : descriptor.Method)
    (bytes : Slice Std.U8) (reading : json.Document → TaskReading)
    (task : ∀ doc, bytes.val.length ≤ 4194304 → JsonParse.Bounded doc (2 * bytes.val.length) →
      TaskSound schema method doc (reading doc))
    (deterministic : ∀ doc, TaskDeterministic (reading doc)) (m : request.Message) :
    request.json.decode schema method bytes = .ok (.Ok m) ↔
      ∃ doc, JsonRules.Reads 10000 bytes.val doc ∧ DocumentOutcome schema method doc (reading doc) (.Ok m) := by
  have grammar (doc : json.Document) :
      json.parse bytes false = .ok (.Ok doc) ↔ JsonRules.Reads 10000 bytes.val doc :=
    JsonRules.parse_ok_iff bytes false doc
  obtain ⟨parsed, parse, bounded⟩ := total (JsonParse.parse_spec bytes false) trivial
  cases parsed with
  | Err raw =>
    obtain ⟨err, _, maps⟩ := map_json_error_total raw
    have failure := decode_header_refusal (schema := schema) (method := method) parse (.badJson maps)
    constructor
    · intro run
      cases Result.ok.inj (failure.symm.trans run)
    · rintro ⟨doc, reads, _⟩
      cases Result.ok.inj (parse.symm.trans ((grammar doc).mpr reads))
  | Ok doc =>
    have ⟨short, bounds⟩ := bounded doc rfl
    rw [decode_document_iff schema method bytes doc (reading doc) parse short bounds
      (task doc short bounds) (deterministic doc)]
    constructor
    · exact fun meaning => ⟨doc, (grammar doc).mp parse, meaning⟩
    · rintro ⟨other, reads, meaning⟩
      have same := core.result.Result.Ok.inj (Result.ok.inj (parse.symm.trans ((grammar other).mpr reads)))
      subst other
      exact meaning

theorem decode_refuses_iff_of_tasks (schema : descriptor.schema.Schema) [NameTables.Indexed schema] (method : descriptor.Method)
    (bytes : Slice Std.U8) (reading : json.Document → TaskReading)
    (task : ∀ doc, bytes.val.length ≤ 4194304 → JsonParse.Bounded doc (2 * bytes.val.length) →
      TaskSound schema method doc (reading doc))
    (deterministic : ∀ doc, TaskDeterministic (reading doc)) :
    (∃ e, request.json.decode schema method bytes = .ok (.Err e)) ↔
      ¬ ∃ doc m, JsonRules.Reads 10000 bytes.val doc ∧ DocumentOutcome schema method doc (reading doc) (.Ok m) := by
  obtain ⟨actual, run, _⟩ := total (JsonDecode.decode_spec schema method bytes) trivial
  constructor
  · rintro ⟨e, refused⟩ ⟨doc, m, reads, meaning⟩
    have accepted :=
      (decode_accepts_iff_of_tasks schema method bytes reading task deterministic m).mpr ⟨doc, reads, meaning⟩
    cases Result.ok.inj (refused.symm.trans accepted)
  · intro noMeaning
    cases actual with
    | Err e => exact ⟨e, run⟩
    | Ok m =>
      obtain ⟨doc, reads, meaning⟩ :=
        (decode_accepts_iff_of_tasks schema method bytes reading task deterministic m).mp run
      exact (noMeaning ⟨doc, m, reads, meaning⟩).elim

theorem decode_iff_of_tasks_and_raw_errors (schema : descriptor.schema.Schema) [NameTables.Indexed schema]
    (method : descriptor.Method) (bytes : Slice Std.U8) (rawRefuses : List Std.U8 → json.Error → Prop)
    (reading : json.Document → TaskReading)
    (refuses : ∀ err, json.parse bytes false = .ok (.Err err) ↔ rawRefuses bytes.val err)
    (task : ∀ doc, bytes.val.length ≤ 4194304 → JsonParse.Bounded doc (2 * bytes.val.length) →
      TaskSound schema method doc (reading doc))
    (deterministic : ∀ doc, TaskDeterministic (reading doc)) (r : DecodeResult) :
    request.json.decode schema method bytes = .ok r ↔
      BytesOutcome rawRefuses schema method bytes.val reading r :=
  decode_iff_of_readers schema method bytes rawRefuses reading
    (JsonRules.parse_ok_iff bytes false) refuses task deterministic r

end AuthzProof.ProtoJson
