module
public import AuthzProof.ProtoJson
public import AuthzProof.ProtoJsonWalk
public import AuthzProof.JsonDecode
public import AuthzProof.JsonGrammar
public import AuthzProof.RequestTree

/-! Document outcomes are obtained by taking the root task, then visiting
    children in the order their parent fields schedule them. The first refusal
    is returned to the caller. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do

set_option linter.deprecated.syntax false

namespace AuthzProof.ProtoJson
open Triple RequestTree

abbrev TaskReading :=
  request.json.Task → alloc.vec.Vec request.Row →
    Answer (alloc.vec.Vec request.Row × List request.json.Task) wire.DecodeError → Prop

abbrev DecodeResult := Answer request.Message wire.DecodeError

inductive Schedule (visit : TaskReading) :
    List request.json.Task → alloc.vec.Vec request.Row → DecodeResult → Prop
  | finished {rows} : Schedule visit [] rows (.Ok ⟨rows⟩)
  | stopped {t waiting rows e} (refused : visit t rows (.Err e)) :
      Schedule visit (t :: waiting) rows (.Err e)
  | completed {t waiting rows updated children result} (one : visit t rows (.Ok (updated, children)))
      (later : Schedule visit (waiting ++ children) updated result) :
      Schedule visit (t :: waiting) rows result

def TaskDeterministic (visit : TaskReading) : Prop :=
  ∀ t rows a b, visit t rows a → visit t rows b → a = b

theorem Schedule.unique {visit : TaskReading} (deterministic : TaskDeterministic visit)
    {waiting rows a b} (h : Schedule visit waiting rows a) (h' : Schedule visit waiting rows b) : a = b := by
  induction h generalizing b with
  | finished => cases h'; rfl
  | stopped refused =>
    cases h' with
    | stopped other =>
      cases deterministic _ _ _ _ refused other
      rfl
    | completed other _ => cases deterministic _ _ _ _ refused other
  | completed one later ih =>
    cases h' with
    | stopped other => cases deterministic _ _ _ _ one other
    | completed other later' =>
      have same := core.result.Result.Ok.inj (deterministic _ _ _ _ one other)
      cases same
      exact ih later'

abbrev TaskReturn :=
  Answer Unit wire.DecodeError × alloc.vec.Vec request.Row × alloc.vec.Vec request.json.Task

def TaskReport (visit : TaskReading) (t : request.json.Task) (rows : alloc.vec.Vec request.Row)
    (work : alloc.vec.Vec request.json.Task) (o : TaskReturn) : Prop :=
  match o.1 with
  | .Err e => visit t rows (.Err e)
  | .Ok _ => ∃ children, o.2.2.val = work.val ++ children ∧ visit t rows (.Ok (o.2.1, children))

def TaskSound (schema : descriptor.schema.Schema) (method : descriptor.Method) (doc : json.Document)
    (visit : TaskReading) : Prop :=
  ∀ rows work t, ⦃⌜True⌝⦄ request.json.decode_task schema method doc rows work t
    ⦃⇓? o => ⌜TaskReport visit t rows work o⌝⦄

abbrev DecoderCursor :=
  alloc.vec.Vec request.Row × alloc.vec.Vec request.json.Task × Std.Usize

def pending (s : DecoderCursor) : List request.json.Task := s.2.1.val.drop s.2.2.val

private def ScheduleMeaning (visit : TaskReading) (s : DecoderCursor) :
    ControlFlow DecoderCursor DecodeResult → Prop
  | .cont next => ∃ t waiting children, pending s = t :: waiting ∧
      pending next = waiting ++ children ∧ visit t s.1 (.Ok (next.1, children))
  | .done r => Schedule visit (pending s) s.1 r

private theorem pendingHead {work : alloc.vec.Vec request.json.Task} {i : Std.Usize} {t : request.json.Task}
    (h : work.val[i.val]? = some t) :
    work.val.drop i.val = t :: work.val.drop (i.val + 1) := by
  obtain ⟨valid, ht⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.drop_eq_getElem_cons valid, ht]

private theorem continue_schedule {visit : TaskReading} {rows : alloc.vec.Vec request.Row}
    {work : alloc.vec.Vec request.json.Task} {i : Std.Usize} {t : request.json.Task}
    {o : TaskReturn} {j : Std.Usize}
    (read : work.val[i.val]? = some t) (post : TaskReport visit t rows work o)
    (good : o.1 = .Ok ()) (advance : j.val = i.val + 1) :
    ScheduleMeaning visit (rows, work, i) (.cont (o.2.1, o.2.2, j)) := by
  unfold TaskReport at post
  rw [good] at post
  obtain ⟨children, grow, took⟩ := post
  refine ⟨t, work.val.drop (i.val + 1), children, pendingHead read, ?_, took⟩
  change o.2.2.val.drop j.val = work.val.drop (i.val + 1) ++ children
  rw [grow, advance, List.drop_append_of_le_length]
  have := (List.getElem?_eq_some_iff.mp read).1
  omega

private theorem stop_schedule {visit : TaskReading} {rows : alloc.vec.Vec request.Row}
    {work : alloc.vec.Vec request.json.Task} {i : Std.Usize} {t : request.json.Task}
    {o : TaskReturn} {e : wire.DecodeError}
    (read : work.val[i.val]? = some t) (post : TaskReport visit t rows work o) (error : o.1 = .Err e) :
    ScheduleMeaning visit (rows, work, i) (.done (.Err e)) := by
  unfold TaskReport at post
  rw [error] at post
  change Schedule visit (work.val.drop i.val) rows (.Err e)
  rw [pendingHead read]
  exact .stopped post

private theorem body_sound (schema : descriptor.schema.Schema) (method : descriptor.Method)
    (doc : json.Document) (visit : TaskReading) (task : TaskSound schema method doc visit)
    (s : DecoderCursor) :
    ⦃⌜True⌝⦄ request.json.decode_loop.body schema method.rpc method.input method.disposition method.effect
      method.requirements method.address method.batch method.item_filter method.server_streaming method.writer
      doc.nodes doc.root s.1 s.2.1 s.2.2
    ⦃⇓? flow => ⌜ScheduleMeaning visit s flow⌝⦄ := by
  rcases s with ⟨rows, work, i⟩
  have visits (rs : alloc.vec.Vec request.Row) (ws : alloc.vec.Vec request.json.Task)
      (t : request.json.Task) :
      ⦃⌜True⌝⦄ request.json.decode_task schema
        ⟨method.rpc, method.input, method.disposition, method.effect, method.requirements, method.address,
          method.batch, method.item_filter, method.server_streaming, method.writer⟩
        ⟨doc.nodes, doc.root⟩ rs ws { t with row_idx := t.row_idx, node_idx := t.node_idx }
      ⦃⇓? o => ⌜TaskReport visit t rs ws o⌝⦄ := task rs ws t
  unfold request.json.decode_loop.body
  returned [visits]
  all_goals try
    first
    | (rename_i residual _
       let _ : Answer Never wire.DecodeError := residual
       cases residual)
    | (rename_i residual _ _
       let _ : Answer Never wire.DecodeError := residual
       cases residual)
    all_goals try exact False.elim (by cases ‹Never›)
  all_goals try dsimp only
  all_goals first
    | exact continue_schedule (by with_reducible assumption) (by with_reducible assumption) (by grind) (by assumption)
    | (let out : TaskReturn := by assumption
       exact stop_schedule (o := out) (by with_reducible assumption) (by assumption) (by grind))
    | (change Schedule visit (work.val.drop i.val) rows (.Ok ⟨rows⟩)
       rw [List.drop_eq_nil_iff.mpr (by grind)]
       exact .finished)

theorem schedule_sound (schema : descriptor.schema.Schema) (method : descriptor.Method)
    (doc : json.Document) (visit : TaskReading) (task : TaskSound schema method doc visit)
    (s : DecoderCursor) :
    ⦃⌜True⌝⦄ request.json.decode_loop schema method.rpc method.input method.disposition method.effect
      method.requirements method.address method.batch method.item_filter method.server_streaming method.writer
      doc.nodes doc.root s.1 s.2.1 s.2.2
    ⦃⇓? r => ⌜Schedule visit (pending s) s.1 r⌝⦄ := by
  let body := fun t : DecoderCursor => request.json.decode_loop.body schema method.rpc method.input
    method.disposition method.effect method.requirements method.address method.batch method.item_filter
    method.server_streaming method.writer doc.nodes doc.root t.1 t.2.1 t.2.2
  have finite {start count a} (run : Runs body start count a) :
      ∀ r, a = .ok r → Schedule visit (pending start) start.1 r := by
    induction run with
    | done run =>
      intro r eq
      cases eq
      exact of_ok (body_sound schema method doc visit task _) trivial run
    | fail _ => intro _ e; cases e
    | cont run _ ih =>
      intro r eq
      obtain ⟨t, waiting, children, head, next, here⟩ :=
        of_ok (body_sound schema method doc visit task _) trivial run
      have rest := ih r eq
      rw [next] at rest
      rw [head]
      exact .completed here rest
  refine partial_iff.mpr fun _ r run => ?_
  obtain ⟨_, _, trace⟩ := iterate_sound (body := body) (x := s) run (by intro h; cases h)
  exact finite trace r rfl

def RootRows : alloc.vec.Vec request.Row := ⟨[⟨alloc.vec.Vec.new _, false⟩], by decide⟩

inductive DocumentOutcome (schema : descriptor.schema.Schema) (method : descriptor.Method)
    (doc : json.Document) (visit : TaskReading) : DecodeResult → Prop
  | unknown (root : ResolvesMessage schema method.input (.Err .UnknownType)) :
      DocumentOutcome schema method doc visit (.Err .UnknownType)
  | read {i r} (root : ResolvesMessage schema method.input (.Ok i))
      (whole : Schedule visit [⟨i, ⟨0, by decide⟩, doc.root⟩] RootRows r) :
      DocumentOutcome schema method doc visit r

theorem DocumentOutcome.unique {schema method doc visit a b}
    (deterministic : TaskDeterministic visit)
    (h : DocumentOutcome schema method doc visit a) (h' : DocumentOutcome schema method doc visit b) :
    a = b := by
  cases h with
  | unknown absent =>
    cases h' with
    | unknown _ => rfl
    | read actual _ => cases absent.unique actual
  | read actual one =>
    cases h' with
    | unknown absent => cases actual.unique absent
    | read actual' other =>
      have same := core.result.Result.Ok.inj (actual.unique actual')
      subst_vars
      exact one.unique deterministic other

theorem document_outcome_sound {schema : descriptor.schema.Schema} [NameTables.Indexed schema] {method : descriptor.Method}
    {bytes : Slice Std.U8} {doc : json.Document} {visit : TaskReading}
    (parse : json.parse bytes false = .ok (.Ok doc)) (task : TaskSound schema method doc visit) :
    ⦃⌜True⌝⦄ request.json.decode schema method bytes
    ⦃⇓? r => ⌜DocumentOutcome schema method doc visit r⌝⦄ := by
  obtain ⟨root, run, resolved⟩ := total (message_id_spec schema method.input) trivial
  simp only [request.json.decode, parse, bind_ok, alloc.string.String.deref, alloc.string.String.as_str, run]
  cases resolved with
  | refused missing =>
    refine partial_iff.mpr fun _ _ eq => ?_
    cases eq
    exact .unknown (.refused missing)
  | @found i named first =>
    let init : request.json.Task := ⟨i, ⟨0, by decide⟩, doc.root⟩
    let work : alloc.vec.Vec request.json.Task := ⟨[init], by change 1 < UScalarTy.Usize.size; decide⟩
    let zero : Std.Usize := ⟨0, by decide⟩
    refine partial_iff.mpr fun _ out exec => ?_
    change request.json.decode_loop schema method.rpc method.input method.disposition method.effect
      method.requirements method.address method.batch method.item_filter method.server_streaming method.writer
      doc.nodes doc.root RootRows work zero = .ok out at exec
    have result := of_ok (schedule_sound schema method doc visit task (RootRows, work, zero)) trivial exec
    exact .read (.found named first) result

theorem decode_document_iff (schema : descriptor.schema.Schema) [NameTables.Indexed schema] (method : descriptor.Method)
    (bytes : Slice Std.U8) (doc : json.Document) (visit : TaskReading)
    (parsed : json.parse bytes false = .ok (.Ok doc))
    (short : bytes.val.length ≤ 4194304) (bounded : JsonParse.Bounded doc (2 * bytes.val.length))
    (task : TaskSound schema method doc visit) (deterministic : TaskDeterministic visit) (r : DecodeResult) :
    request.json.decode schema method bytes = .ok r ↔ DocumentOutcome schema method doc visit r := by
  obtain ⟨actual, run, _⟩ := total (JsonDecode.decode_document_spec schema method bytes doc parsed short bounded) trivial
  have meaning := of_ok (document_outcome_sound parsed task) trivial run
  rw [run, Result.ok.injEq]
  exact ⟨fun same => same ▸ meaning, meaning.unique deterministic⟩

inductive BytesOutcome (rawRefuses : List Std.U8 → json.Error → Prop)
    (schema : descriptor.schema.Schema) (method : descriptor.Method) (bytes : List Std.U8)
    (reading : json.Document → TaskReading) : DecodeResult → Prop
  | parseError {raw err} (refused : rawRefuses bytes raw) (maps : MappedError raw err) :
      BytesOutcome rawRefuses schema method bytes reading (.Err err)
  | document {doc r} (reads : JsonRules.Reads 10000 bytes doc)
      (outcome : DocumentOutcome schema method doc (reading doc) r) :
      BytesOutcome rawRefuses schema method bytes reading r

/-- Composition of exact raw ingress and exact task readings. Byte rejection
    is part of the theorem: no parsed document or successful message is assumed. -/
theorem decode_iff_of_readers (schema : descriptor.schema.Schema) [NameTables.Indexed schema] (method : descriptor.Method)
    (bytes : Slice Std.U8) (rawRefuses : List Std.U8 → json.Error → Prop)
    (reading : json.Document → TaskReading)
    (accepts : ∀ doc, json.parse bytes false = .ok (.Ok doc) ↔ JsonRules.Reads 10000 bytes.val doc)
    (refuses : ∀ err, json.parse bytes false = .ok (.Err err) ↔ rawRefuses bytes.val err)
    (task : ∀ doc, bytes.val.length ≤ 4194304 → JsonParse.Bounded doc (2 * bytes.val.length) →
      TaskSound schema method doc (reading doc))
    (deterministic : ∀ doc, TaskDeterministic (reading doc))
    (r : DecodeResult) :
    request.json.decode schema method bytes = .ok r ↔
      BytesOutcome rawRefuses schema method bytes.val reading r := by
  obtain ⟨parsed, parse, bounded⟩ := total (JsonParse.parse_spec bytes false) trivial
  cases parsed with
  | Err raw =>
    obtain ⟨err, _, maps⟩ := map_json_error_total raw
    rw [decode_header_refusal parse (.badJson maps), Result.ok.injEq]
    constructor
    · intro eq
      exact eq ▸ BytesOutcome.parseError ((refuses raw).mp parse) maps
    · intro outcome
      cases outcome with
      | parseError reason other =>
        have same := Result.ok.inj (parse.symm.trans ((refuses _).mpr reason))
        cases same
        exact congrArg core.result.Result.Err (maps.unique other)
      | document reads _ =>
        cases Result.ok.inj (parse.symm.trans ((accepts _).mpr reads))
  | Ok doc =>
    have ⟨short, bounds⟩ := bounded doc rfl
    rw [decode_document_iff schema method bytes doc (reading doc) parse short bounds
      (task doc short bounds) (deterministic doc)]
    constructor
    · exact .document ((accepts doc).mp parse)
    · intro outcome
      cases outcome with
      | parseError reason _ =>
        cases Result.ok.inj (parse.symm.trans ((refuses _).mpr reason))
      | document reads decoded =>
        have same := Result.ok.inj (parse.symm.trans ((accepts _).mpr reads))
        cases same
        exact decoded

end AuthzProof.ProtoJson
