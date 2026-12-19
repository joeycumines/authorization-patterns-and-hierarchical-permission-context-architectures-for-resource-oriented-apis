module
public import AuthzProof.FlowSupport
public import AuthzProof.Record
public import AuthzProof.Frame
public import AuthzProof.Policy

/-! Additional universal laws for descriptor records/schema, the advisory
    client state machine, and gateway routing/normalization. -/

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.ClientGatewayLaws

open AuthzProof.Record (Answer Payload occurrences ByteValue bytes_exact)

-- ---------------------------------------------------------------------------
-- Descriptor record parsing and submessage accessors.

namespace RecordParse

abbrev Decoded := core.result.Result descriptor.record.Record descriptor.RegistrationError

inductive Meaning (bytes : Slice Std.U8) : Answer descriptor.record.Record → Prop
  | parsed {fields : alloc.vec.Vec wire.Field}
      (reads : AuthzProof.Frame.Meaning .Descriptor bytes.val (.Ok fields)) :
      Meaning bytes (.Ok ⟨fields⟩)
  | tooLarge
      (reads : AuthzProof.Frame.Meaning .Descriptor bytes.val (.Err .TooLarge)) :
      Meaning bytes (.Err .TooLarge)
  | malformed {error : wire.Error} (different : error ≠ .TooLarge)
      (reads : AuthzProof.Frame.Meaning .Descriptor bytes.val (.Err error)) :
      Meaning bytes (.Err .MalformedDescriptor)

theorem meaning_unique {bytes : Slice Std.U8} {a b : Answer descriptor.record.Record}
    (left : Meaning bytes a) (right : Meaning bytes b) : a = b := by
  cases left with
  | parsed l =>
    cases right with
    | parsed r =>
      have eq := AuthzProof.Frame.Meaning.unique l r
      exact congrArg core.result.Result.Ok
        (congrArg descriptor.record.Record.mk (core.result.Result.Ok.inj eq))
    | tooLarge r =>
      have eq := AuthzProof.Frame.Meaning.unique l r
      cases eq
    | malformed different r =>
      have eq := AuthzProof.Frame.Meaning.unique l r
      cases eq
  | tooLarge l =>
    cases right with
    | parsed r =>
      have eq := AuthzProof.Frame.Meaning.unique l r
      cases eq
    | tooLarge r => rfl
    | malformed different r =>
      have eq := AuthzProof.Frame.Meaning.unique l r
      injection eq with same
      exact (different same.symm).elim
  | malformed different l =>
    cases right with
    | parsed r =>
      have eq := AuthzProof.Frame.Meaning.unique l r
      cases eq
    | tooLarge r =>
      have eq := AuthzProof.Frame.Meaning.unique l r
      injection eq with same
      exact (different same).elim
    | malformed _ r => rfl

theorem total (bytes : Slice Std.U8) :
    ∃ answer, descriptor.record.Record.parse bytes = .ok answer ∧ Meaning bytes answer := by
  obtain ⟨decoded, eq, spec⟩ := AuthzProof.Frame.total bytes .Descriptor
  unfold descriptor.record.Record.parse
  rw [eq]
  cases decoded with
  | Ok fields =>
    exact ⟨.Ok ⟨fields⟩, rfl, .parsed spec⟩
  | Err error =>
    cases error with
    | TooLarge => exact ⟨.Err .TooLarge, rfl, .tooLarge spec⟩
    | Truncated | Overflow | InvalidTag | InvalidGroup =>
      exact ⟨.Err .MalformedDescriptor, rfl, .malformed (by intro h; cases h) spec⟩

theorem exact (bytes : Slice Std.U8) (answer : Answer descriptor.record.Record) :
    descriptor.record.Record.parse bytes = .ok answer ↔ Meaning bytes answer := by
  obtain ⟨actual, eq, spec⟩ := total bytes
  rw [eq, Result.ok.injEq]
  exact ⟨fun same => same ▸ spec,
    fun other => (meaning_unique (bytes := bytes) (a := answer) (b := actual) other spec).symm⟩

end RecordParse

-- ---------------------------------------------------------------------------
-- Record.option: optional submessage selection with duplicate refusal.

namespace RecordOption

open descriptor.record (Record)

inductive MeaningList (number : Std.U32) : List wire.Field → Answer (Option Record) → Prop
  | none {fields : List wire.Field} (empty : occurrences fields number = []) :
      MeaningList number fields (.Ok none)
  | some {fields : List wire.Field} {field : wire.Field} {rest : List wire.Field}
      {data : Slice Std.U8} {parsed : Record}
      (occ : occurrences fields number = field :: rest)
      (bytes : field.value = .Bytes data)
      (only : rest = [])
      (parseEq : Record.parse data = .ok (.Ok parsed)) :
      MeaningList number fields (.Ok (some parsed))
  | duplicate {fields : List wire.Field} {field : wire.Field} {rest : List wire.Field}
      {data : Slice Std.U8} {parsed : Record}
      (occ : occurrences fields number = field :: rest)
      (bytes : field.value = .Bytes data)
      (more : rest ≠ [])
      (parseEq : Record.parse data = .ok (.Ok parsed)) :
      MeaningList number fields (.Err .DuplicateOption)
  | error {fields : List wire.Field} {field : wire.Field} {rest : List wire.Field}
      {data : Slice Std.U8} {error : descriptor.RegistrationError}
      (occ : occurrences fields number = field :: rest)
      (bytes : field.value = .Bytes data)
      (parseEq : Record.parse data = .ok (.Err error)) :
      MeaningList number fields (.Err error)

def Meaning (record : Record) (number : Std.U32)
    (answer : Answer (Option Record)) : Prop :=
  MeaningList number record.fields.val answer

private theorem meaningList_of_same_occ {number : Std.U32} {fields fields' : List wire.Field}
    {answer : Answer (Option Record)}
    (same : occurrences fields number = occurrences fields' number)
    (spec : MeaningList number fields' answer) : MeaningList number fields answer := by
  cases spec with
  | none empty => exact .none (same.trans empty)
  | some occ bytes only parsed => exact .some (same.trans occ) bytes only parsed
  | duplicate occ bytes more parsed => exact .duplicate (same.trans occ) bytes more parsed
  | error occ bytes parseEq => exact .error (same.trans occ) bytes parseEq

private theorem meaningList_unique {number : Std.U32} {fields : List wire.Field}
    {a b : Answer (Option Record)}
    (left : MeaningList number fields a) (right : MeaningList number fields b) : a = b := by
  cases left with
  | none empty =>
    cases right with
    | none _ => rfl
    | @some f r d p occ bytes only parseEq =>
      rw [empty] at occ; simp at occ
    | @duplicate f r d p occ bytes more parseEq =>
      rw [empty] at occ; simp at occ
    | @error f r d e occ bytes parseEq =>
      rw [empty] at occ; simp at occ
  | @some f r d p occ bytes only parseEq =>
    cases right with
    | none empty => rw [empty] at occ; simp at occ
    | @some fR rR dR pR occR bytesR onlyR parseEqR =>
      have hcons := occ.symm.trans occR
      simp only [List.cons.injEq] at hcons
      obtain ⟨rfl, hrest⟩ := hcons
      have sameData : d = dR := by injection bytes.symm.trans bytesR
      subst sameData
      have key : Result.ok (.Ok p : Answer Record) = Result.ok (.Ok pR) :=
        parseEq.symm.trans parseEqR
      injection key with inner
      injection inner with same
      subst same
      rfl
    | @duplicate fR rR dR pR occR bytesR moreR parseEqR =>
      have hcons := occ.symm.trans occR
      simp only [List.cons.injEq] at hcons
      obtain ⟨hfield, hrest⟩ := hcons
      subst hfield
      rw [only] at hrest
      exact (moreR hrest.symm).elim
    | @error fR rR dR eR occR bytesR parseEqR =>
      have hcons := occ.symm.trans occR
      simp only [List.cons.injEq] at hcons
      obtain ⟨hfield, hrest⟩ := hcons
      subst hfield
      have sameData : d = dR := by injection bytes.symm.trans bytesR
      subst sameData
      have key : Result.ok (.Ok p : Answer Record) = Result.ok (.Err eR) :=
        parseEq.symm.trans parseEqR
      cases key
  | @duplicate f r d p occ bytes more parseEq =>
    cases right with
    | none empty => rw [empty] at occ; simp at occ
    | @some fR rR dR pR occR bytesR onlyR parseEqR =>
      have hcons := occ.symm.trans occR
      simp only [List.cons.injEq] at hcons
      obtain ⟨hfield, hrest⟩ := hcons
      subst hfield
      rw [onlyR] at hrest
      exact (more hrest).elim
    | @duplicate fR rR dR pR occR bytesR moreR parseEqR =>
      have hcons := occ.symm.trans occR
      simp only [List.cons.injEq] at hcons
      obtain ⟨hfield, hrest⟩ := hcons
      subst hfield
      have sameData : d = dR := by injection bytes.symm.trans bytesR
      subst sameData
      have key : Result.ok (.Ok p : Answer Record) = Result.ok (.Ok pR) :=
        parseEq.symm.trans parseEqR
      injection key with inner
      injection inner with same
      subst same
      rfl
    | @error fR rR dR eR occR bytesR parseEqR =>
      have hcons := occ.symm.trans occR
      simp only [List.cons.injEq] at hcons
      obtain ⟨hfield, hrest⟩ := hcons
      subst hfield
      have sameData : d = dR := by injection bytes.symm.trans bytesR
      subst sameData
      have key : Result.ok (.Ok p : Answer Record) = Result.ok (.Err eR) :=
        parseEq.symm.trans parseEqR
      cases key
  | @error f r d e occ bytes parseEq =>
    cases right with
    | none empty => rw [empty] at occ; simp at occ
    | @some fR rR dR pR occR bytesR onlyR parseEqR =>
      have hcons := occ.symm.trans occR
      simp only [List.cons.injEq] at hcons
      obtain ⟨hfield, hrest⟩ := hcons
      subst hfield
      have sameData : d = dR := by injection bytes.symm.trans bytesR
      subst sameData
      have key : Result.ok (.Err e : Answer Record) = Result.ok (.Ok pR) :=
        parseEq.symm.trans parseEqR
      cases key
    | @duplicate fR rR dR pR occR bytesR moreR parseEqR =>
      have hcons := occ.symm.trans occR
      simp only [List.cons.injEq] at hcons
      obtain ⟨hfield, hrest⟩ := hcons
      subst hfield
      have sameData : d = dR := by injection bytes.symm.trans bytesR
      subst sameData
      have key : Result.ok (.Err e : Answer Record) = Result.ok (.Ok pR) :=
        parseEq.symm.trans parseEqR
      cases key
    | @error fR rR dR eR occR bytesR parseEqR =>
      have hcons := occ.symm.trans occR
      simp only [List.cons.injEq] at hcons
      obtain ⟨hfield, hrest⟩ := hcons
      subst hfield
      have sameData : d = dR := by injection bytes.symm.trans bytesR
      subst sameData
      have key : Result.ok (.Err e : Answer Record) = Result.ok (.Err eR) :=
        parseEq.symm.trans parseEqR
      injection key with inner
      injection inner with same
      subst same
      rfl

private def body (number : Std.U32) :=
  fun (state : core.slice.iter.Iter wire.Field × Option Record) =>
    Record.option_loop.body number state.1 state.2

private theorem runs_some (number : Std.U32) (fields : List wire.Field) (parsed : Record) :
    ∃ steps answer, steps ≤ fields.length + 1 ∧
      Runs (body number) (⟨fields⟩, some parsed) steps (.ok answer) ∧
      answer = if occurrences fields number = [] then
          .Ok (some parsed) else .Err .DuplicateOption := by
  induction fields with
  | nil =>
    refine ⟨1, .Ok (some parsed), by simp, ?_, by simp [occurrences]⟩
    apply Runs.done
    simp [body, Record.option_loop.body, core.slice.iter.IteratorSliceIter.next]
  | cons field rest ih =>
    by_cases selected : Payload field number
    · have nonempty : occurrences (field :: rest) number ≠ [] := by
        simp [occurrences, selected]
      refine ⟨1, .Err .DuplicateOption, by simp, ?_, by simp [nonempty]⟩
      apply Runs.done
      have hp := AuthzProof.Record.payload field number
      simp [body, Record.option_loop.body, core.slice.iter.IteratorSliceIter.next,
        hp, selected, core.option.Option.is_some]
    · obtain ⟨steps, answer, bound, run, spec⟩ := ih
      have same : occurrences (field :: rest) number = occurrences rest number := by
        simp [occurrences, selected]
      refine ⟨steps + 1, answer, by simpa using Nat.succ_le_succ bound, ?_, by simpa [same] using spec⟩
      apply Runs.cont (x' := (⟨rest⟩, some parsed))
      · have hp := AuthzProof.Record.payload field number
        have hfalse : decide (Payload field number) = false := decide_eq_false selected
        simp [body, Record.option_loop.body, core.slice.iter.IteratorSliceIter.next, hp, hfalse]
      · exact run

private theorem runs_none (number : Std.U32) (fields : List wire.Field) :
    ∃ steps answer, steps ≤ fields.length + 1 ∧
      Runs (body number) (⟨fields⟩, none) steps (.ok answer) ∧
      MeaningList number fields answer := by
  induction fields with
  | nil =>
    refine ⟨1, .Ok none, by simp, ?_, .none (by simp [occurrences])⟩
    apply Runs.done
    simp [body, Record.option_loop.body, core.slice.iter.IteratorSliceIter.next]
  | cons field rest ih =>
    by_cases selected : Payload field number
    · obtain ⟨data, dataEq⟩ := selected.2
      obtain ⟨parsedAnswer, parseEq, _⟩ := RecordParse.total data
      have hp := AuthzProof.Record.payload field number
      have htrue : decide (Payload field number) = true := decide_eq_true selected
      have byteRead : descriptor.record.bytes field = .ok (.Ok data) :=
        (bytes_exact field (.Ok data)).mpr dataEq
      have occ : occurrences (field :: rest) number = field :: occurrences rest number := by
        simp [occurrences, selected]
      cases parsedAnswer with
      | Ok parsed =>
        obtain ⟨steps, answer, bound, run, spec⟩ := runs_some number rest parsed
        have hsome : MeaningList number (field :: rest)
            (if occurrences rest number = [] then .Ok (some parsed)
             else .Err .DuplicateOption) := by
          by_cases empty : occurrences rest number = []
          · simp only [empty, ite_true]
            exact .some (by simpa [empty] using occ) dataEq rfl (by simpa using parseEq)
          · simp only [empty, ite_false]
            exact .duplicate occ dataEq empty (by simpa using parseEq)
        refine ⟨steps + 1, answer, by simpa using Nat.succ_le_succ bound, ?_, ?_⟩
        · apply Runs.cont (x' := (⟨rest⟩, some parsed))
          · simp [body, Record.option_loop.body, core.slice.iter.IteratorSliceIter.next,
              hp, htrue, byteRead, parseEq,
              core.result.Result.Insts.CoreOpsTry.branch, core.option.Option.is_some]
          · exact run
        · rw [spec]; exact hsome
      | Err error =>
        have hErr : MeaningList number (field :: rest) (.Err error) :=
          .error occ dataEq (by simpa using parseEq)
        refine ⟨1, .Err error, by simp, ?_, hErr⟩
        apply Runs.done
        simp [body, Record.option_loop.body, core.slice.iter.IteratorSliceIter.next,
          hp, htrue, byteRead, parseEq,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame, core.option.Option.is_some]
    · obtain ⟨steps, answer, bound, run, spec⟩ := ih
      have same : occurrences (field :: rest) number = occurrences rest number := by
        simp [occurrences, selected]
      refine ⟨steps + 1, answer, by simpa using Nat.succ_le_succ bound, ?_,
        meaningList_of_same_occ same spec⟩
      apply Runs.cont (x' := (⟨rest⟩, none))
      · have hp := AuthzProof.Record.payload field number
        have hfalse : decide (Payload field number) = false := decide_eq_false selected
        simp [body, Record.option_loop.body, core.slice.iter.IteratorSliceIter.next, hp, hfalse]
      · exact run

theorem total (record : Record) (number : Std.U32) :
    ∃ answer, Record.option record number = .ok answer ∧ Meaning record number answer := by
  obtain ⟨steps, answer, bound, run, spec⟩ := runs_none number record.fields.val
  have eq : Record.option record number = .ok answer := by
    unfold Record.option
    have hiter : core.slice.Slice.iter (alloc.vec.Vec.deref record.fields) =
        .ok ⟨record.fields.val⟩ := rfl
    simp only [hiter, bind_ok]
    exact run.iterate_eq bound
  exact ⟨answer, eq, spec⟩

theorem exact (record : Record) (number : Std.U32)
    (answer : Answer (Option Record)) :
    Record.option record number = .ok answer ↔ Meaning record number answer := by
  obtain ⟨actual, eq, spec⟩ := total record number
  rw [eq, Result.ok.injEq]
  exact ⟨fun same => same ▸ spec, fun other => meaningList_unique spec other⟩

end RecordOption

-- ---------------------------------------------------------------------------
-- Record.messages: parse every selected length-delimited submessage in order.

namespace RecordMessages

open descriptor.record (Record)

def ParseReading (field : wire.Field) (answer : Answer Record) : Prop :=
  match field.value with
  | .Bytes data => Record.parse data = .ok answer
  | _ => answer = .Err .MalformedDescriptor

theorem parse_reading_unique {field : wire.Field} {a b : Answer Record}
    (left : ParseReading field a) (right : ParseReading field b) : a = b := by
  cases field with
  | mk number value =>
    cases value <;> simp only [ParseReading] at left right
    · exact left.trans right.symm
    · exact left.trans right.symm
    · exact Result.ok.inj (left.symm.trans right)
    · exact left.trans right.symm
    · exact left.trans right.symm
    · exact left.trans right.symm

def Meaning (record : Record) (number : Std.U32)
    (answer : Answer (alloc.vec.Vec Record)) : Prop :=
  AuthzProof.Record.Meaning ParseReading
    (fun values out => out.val = values) (occurrences record.fields.val number) answer

theorem total (record : Record) (number : Std.U32) :
    ∃ answer, Record.messages record number = .ok answer ∧ Meaning record number answer := by
  have runs := AuthzProof.Record.scan (read := ParseReading)
    (body := fun (iter, acc) => Record.messages_loop.body number iter acc)
    (output := fun values out => out.val = values)
    (InState := fun acc seen => acc.val = seen) number
    (xs := record.fields.val) (acc := alloc.vec.Vec.new Record) (seen := [])
    (inv := rfl) (fits := by simpa using record.fields.bound)
  obtain ⟨steps, answer, bound, run, spec⟩ := runs (by
    intro field
    cases hv : field.value with
    | Bytes data =>
      obtain ⟨parsed, eq, _⟩ := RecordParse.total data
      exact ⟨parsed, by simp [ParseReading, hv, eq]⟩
    | Varint _ | Fixed64 _ | Start | End | Fixed32 _ =>
      exact ⟨.Err .MalformedDescriptor, by simp [ParseReading, hv]⟩) (by
    intro acc seen inv
    refine ⟨acc, ?_, inv⟩
    simp [Record.messages_loop.body, core.slice.iter.IteratorSliceIter.next]) (by
    intro field xs acc selected
    have hp := AuthzProof.Record.payload field number
    have hfalse : decide (Payload field number) = false := decide_eq_false selected
    simp [Record.messages_loop.body, core.slice.iter.IteratorSliceIter.next, hp, hfalse]) (by
    intro field xs acc seen value selected good inv room
    obtain ⟨data, dataEq⟩ := selected.2
    have htrue : decide (Payload field number) = true := decide_eq_true selected
    have hp := AuthzProof.Record.payload field number
    have byteRead : descriptor.record.bytes field = .ok (.Ok data) :=
      (bytes_exact field (.Ok data)).mpr dataEq
    have parseEq : Record.parse data = .ok (.Ok value) := by
      have := good
      unfold ParseReading at this
      rw [dataEq] at this
      exact this
    have capacity : acc.val.length + 1 < UScalarTy.Usize.size := by rw [inv]; exact room
    let next : alloc.vec.Vec Record := ⟨acc.val ++ [value], by simpa using capacity⟩
    have pushed : acc.push value = .ok next := alloc.vec.Vec.push_eq_ok_iff.mpr rfl
    refine ⟨next, ?_, ?_⟩
    · simp [Record.messages_loop.body, core.slice.iter.IteratorSliceIter.next,
        hp, htrue, byteRead, parseEq, core.result.Result.Insts.CoreOpsTry.branch,
        pushed]
    · change acc.val ++ [value] = seen ++ [value]
      rw [inv]) (by
    intro field xs acc error selected bad
    obtain ⟨data, dataEq⟩ := selected.2
    have htrue : decide (Payload field number) = true := decide_eq_true selected
    have hp := AuthzProof.Record.payload field number
    have byteRead : descriptor.record.bytes field = .ok (.Ok data) :=
      (bytes_exact field (.Ok data)).mpr dataEq
    have parseEq : Record.parse data = .ok (.Err error) := by
      have := bad
      unfold ParseReading at this
      rw [dataEq] at this
      exact this
    simp [Record.messages_loop.body, core.slice.iter.IteratorSliceIter.next,
      hp, htrue, byteRead, parseEq, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame])
  refine ⟨answer, ?_, ?_⟩
  · unfold Record.messages
    have hiter : core.slice.Slice.iter (alloc.vec.Vec.deref record.fields) =
        .ok ⟨record.fields.val⟩ := rfl
    simp only [hiter, bind_ok]
    exact run.iterate_eq bound
  · exact spec

private theorem readings_unique {fields : List wire.Field}
    {a b : Answer (List Record)}
    (left : AuthzProof.Record.Readings ParseReading fields a)
    (right : AuthzProof.Record.Readings ParseReading fields b) : a = b := by
  induction fields generalizing a b with
  | nil =>
    cases left; cases right; rfl
  | cons field fields ih =>
    cases left with
    | keep head tail =>
      cases right with
      | keep other rest =>
        have hv : _ = _ := core.result.Result.Ok.inj (parse_reading_unique head other)
        subst hv
        have hvs : _ = _ := core.result.Result.Ok.inj (ih tail rest)
        subst hvs
        rfl
      | first other =>
        have h := parse_reading_unique head other
        cases h
      | later other tailErr =>
        have h := ih tail tailErr
        cases h
    | first head =>
      cases right with
      | keep other _ =>
        have h := parse_reading_unique head other
        cases h
      | later other _ =>
        have h := parse_reading_unique head other
        cases h
      | first other =>
        cases parse_reading_unique head other
        rfl
    | later head tail =>
      cases right with
      | keep other tailOk =>
        have h := ih tail tailOk
        cases h
      | first other =>
        have h := parse_reading_unique head other
        cases h
      | later _ rest => exact ih tail rest


private theorem meaning_unique {fields : List wire.Field}
    {a b : Answer (alloc.vec.Vec Record)}
    (left : AuthzProof.Record.Meaning ParseReading
      (fun values out => out.val = values) fields a)
    (right : AuthzProof.Record.Meaning ParseReading
      (fun values out => out.val = values) fields b) : a = b := by
  unfold AuthzProof.Record.Meaning at left
  unfold AuthzProof.Record.Meaning at right
  cases a with
  | Ok va =>
    obtain ⟨vals, reads, outa⟩ := left
    cases b with
    | Ok vb =>
      obtain ⟨valsb, readsb, outb⟩ := right
      have hv : vals = valsb := core.result.Result.Ok.inj (readings_unique reads readsb)
      subst hv
      have outEq : va.val = vb.val := outa.trans outb.symm
      have vecEq : va = vb := Slice.val_inj outEq
      exact congrArg core.result.Result.Ok vecEq
    | Err eb =>
      have readsErr : AuthzProof.Record.Readings ParseReading fields (.Err eb) :=
        AuthzProof.Record.Readings.firstFault_iff.mpr right
      have h := readings_unique reads readsErr
      cases h
  | Err ea =>
    change AuthzProof.Record.FirstFault ParseReading fields ea at left
    have faults : AuthzProof.Record.FirstFault ParseReading fields ea := left
    cases b with
    | Ok vb =>
      obtain ⟨vals, reads, _⟩ := right
      have h := readings_unique reads (AuthzProof.Record.Readings.firstFault_iff.mpr faults)
      cases h
    | Err eb =>
      change AuthzProof.Record.FirstFault ParseReading fields eb at right
      have sameErr := readings_unique
        (AuthzProof.Record.Readings.firstFault_iff.mpr faults)
        (AuthzProof.Record.Readings.firstFault_iff.mpr right)
      have he : ea = eb := core.result.Result.Err.inj sameErr
      subst he
      rfl

theorem exact (record : Record) (number : Std.U32)
    (answer : Answer (alloc.vec.Vec Record)) :
    Record.messages record number = .ok answer ↔ Meaning record number answer := by
  obtain ⟨actual, eq, spec⟩ := total record number
  rw [eq, Result.ok.injEq]
  constructor
  · intro same; exact same ▸ spec
  · intro other
    exact meaning_unique spec other

end RecordMessages


-- ---------------------------------------------------------------------------
-- Record.merged: parse selected submessages and concatenate their fields.

namespace RecordMerged

open descriptor.record (Record)

def allBytes : List wire.Field → Nat
  | [] => 0
  | field :: rest =>
      (match field.value with
       | .Bytes data => data.val.length
       | _ => 0) + allBytes rest

def flatten (values : List Record) : List wire.Field :=
  (values.map fun record => record.fields.val).flatten

theorem fieldClone (field : wire.Field) :
    wire.Field.Insts.CoreCloneClone.clone field = .ok field := by
  obtain ⟨number, value⟩ := field
  cases value with
  | Varint x =>
    simp [wire.Field.Insts.CoreCloneClone.clone,
      wire.Value.Insts.CoreCloneClone.clone, Aeneas.Bounded.lift,
      core.clone.impls.CloneU32.clone, core.clone.impls.CloneU64.clone]
  | Fixed64 x =>
    simp [wire.Field.Insts.CoreCloneClone.clone,
      wire.Value.Insts.CoreCloneClone.clone, Aeneas.Bounded.lift,
      core.clone.impls.CloneU32.clone, core.clone.impls.CloneU64.clone]
  | Bytes data =>
    have copy : alloc.vec.CloneVec.clone core.clone.CloneU8 data = .ok data :=
      alloc.vec.CloneVec.clone_eq_self_iff.mpr (by intros; rfl)
    simp [wire.Field.Insts.CoreCloneClone.clone,
      wire.Value.Insts.CoreCloneClone.clone, Aeneas.Bounded.lift,
      core.clone.impls.CloneU32.clone, copy]
  | Start =>
    simp [wire.Field.Insts.CoreCloneClone.clone,
      wire.Value.Insts.CoreCloneClone.clone, Aeneas.Bounded.lift,
      core.clone.impls.CloneU32.clone]
  | End =>
    simp [wire.Field.Insts.CoreCloneClone.clone,
      wire.Value.Insts.CoreCloneClone.clone, Aeneas.Bounded.lift,
      core.clone.impls.CloneU32.clone]
  | Fixed32 x =>
    simp [wire.Field.Insts.CoreCloneClone.clone,
      wire.Value.Insts.CoreCloneClone.clone, Aeneas.Bounded.lift,
      core.clone.impls.CloneU32.clone]

private theorem parsed_fields_le_data {data : Slice Std.U8} {parsed : Record}
    (h : Record.parse data = .ok (.Ok parsed)) :
    parsed.fields.val.length ≤ data.val.length := by
  obtain ⟨answer, eq, spec⟩ := RecordParse.total data
  have same : answer = .Ok parsed := Result.ok.inj (eq.symm.trans h)
  subst same
  cases spec with
  | parsed reads => exact (AuthzProof.Frame.Meaning.success_bounds reads).1

def Meaning (record : Record) (number : Std.U32) (answer : Answer Record) : Prop :=
  AuthzProof.Record.Meaning RecordMessages.ParseReading
    (fun values out => out.fields.val = flatten values)
    (occurrences record.fields.val number) answer

private def body (number : Std.U32) :=
  fun (state : core.slice.iter.Iter wire.Field × alloc.vec.Vec wire.Field) =>
    Record.merged_loop.body number state.1 state.2

private theorem merged_runs (number : Std.U32) (fields : List wire.Field)
    (input : alloc.vec.Vec wire.Field)
    (room : input.val.length + allBytes fields < UScalarTy.Usize.size) :
    ∃ steps answer, steps ≤ fields.length + 1 ∧
      Runs (body number) (⟨fields⟩, input) steps (.ok answer) ∧
      AuthzProof.Record.Meaning RecordMessages.ParseReading
        (fun values out => out.fields.val = input.val ++ flatten values)
        (occurrences fields number) answer := by
  induction fields generalizing input with
  | nil =>
    refine ⟨1, .Ok ⟨input⟩, by simp, ?_, ?_⟩
    · apply Runs.done
      simp [body, Record.merged_loop.body, core.slice.iter.IteratorSliceIter.next]
    · exact ⟨[], .nil, by simp [flatten]⟩
  | cons field rest ih =>
    by_cases selected : Payload field number
    · obtain ⟨data, dataEq⟩ := selected.2
      have hp := AuthzProof.Record.payload field number
      have htrue : decide (Payload field number) = true := decide_eq_true selected
      have byteRead : descriptor.record.bytes field = .ok (.Ok data) :=
        (bytes_exact field (.Ok data)).mpr dataEq
      have occ : occurrences (field :: rest) number =
          field :: occurrences rest number := by
        simp [occurrences, selected]
      have allCons : allBytes (field :: rest) = data.val.length + allBytes rest := by
        simp [allBytes, dataEq]
      obtain ⟨parsedAnswer, parseEq, _⟩ := RecordParse.total data
      cases parsedAnswer with
      | Ok parsed =>
        have lenBound : parsed.fields.val.length ≤ data.val.length :=
          parsed_fields_le_data (by simpa using parseEq)
        have roomExtend : input.val.length + parsed.fields.val.length <
            UScalarTy.Usize.size := by
          rw [allCons] at room
          omega
        let next : alloc.vec.Vec wire.Field :=
          ⟨input.val ++ parsed.fields.val, by simpa using roomExtend⟩
        have extendEq : alloc.vec.Vec.extend_from_slice
            wire.Field.Insts.CoreCloneClone input parsed.fields = .ok next :=
          alloc.vec.Vec.extend_from_slice_of_identity (v := input) (out := next)
            (s := parsed.fields) (fun x _ => fieldClone x) roomExtend rfl
        have headRead : RecordMessages.ParseReading field (.Ok parsed) := by
          unfold RecordMessages.ParseReading
          rw [dataEq]
          exact parseEq
        have room' : next.val.length + allBytes rest < UScalarTy.Usize.size := by
          change (input.val ++ parsed.fields.val).length + allBytes rest < _
          rw [List.length_append]
          rw [allCons] at room
          omega
        obtain ⟨steps, answer, bound, run, spec⟩ := ih next room'
        refine ⟨steps + 1, answer, by simpa using Nat.succ_le_succ bound, ?_, ?_⟩
        · apply Runs.cont (x' := (⟨rest⟩, next))
          · simp [body, Record.merged_loop.body, core.slice.iter.IteratorSliceIter.next,
              hp, htrue, byteRead, parseEq, core.result.Result.Insts.CoreOpsTry.branch,
              extendEq]
          · exact run
        · unfold AuthzProof.Record.Meaning at spec ⊢
          cases answer with
          | Ok out =>
            obtain ⟨values, reads, outSpec⟩ := spec
            rw [occ]
            refine ⟨parsed :: values, .keep headRead reads, ?_⟩
            change out.fields.val = input.val ++ flatten (parsed :: values)
            have nextVal : next.val = input.val ++ parsed.fields.val := rfl
            rw [nextVal] at outSpec
            rw [outSpec]
            simp [flatten, List.append_assoc]
          | Err error =>
            obtain ⟨before, bad, after, values, heq, reads, fault⟩ := spec
            rw [occ]
            apply AuthzProof.Record.Readings.firstFault_iff.mp
            apply AuthzProof.Record.Readings.later headRead
            exact AuthzProof.Record.Readings.firstFault_iff.mpr
              ⟨before, bad, after, values, heq, reads, fault⟩
      | Err error =>
        have headRead : RecordMessages.ParseReading field (.Err error) := by
          unfold RecordMessages.ParseReading
          rw [dataEq]
          exact parseEq
        refine ⟨1, .Err error, by simp, ?_, ?_⟩
        · apply Runs.done
          simp [body, Record.merged_loop.body, core.slice.iter.IteratorSliceIter.next,
            hp, htrue, byteRead, parseEq,
            core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame]
        · unfold AuthzProof.Record.Meaning
          rw [occ]
          apply AuthzProof.Record.Readings.firstFault_iff.mp
          exact .first headRead
    · have allTail : allBytes rest ≤ allBytes (field :: rest) := by
        cases hv : field.value <;> simp [allBytes, hv] <;> omega
      have room' : input.val.length + allBytes rest < UScalarTy.Usize.size := by
        omega
      obtain ⟨steps, answer, bound, run, spec⟩ := ih input room'
      have same : occurrences (field :: rest) number = occurrences rest number := by
        simp [occurrences, selected]
      refine ⟨steps + 1, answer, by simpa using Nat.succ_le_succ bound, ?_, ?_⟩
      · apply Runs.cont (x' := (⟨rest⟩, input))
        · have hp := AuthzProof.Record.payload field number
          have hfalse : decide (Payload field number) = false := decide_eq_false selected
          simp [body, Record.merged_loop.body, core.slice.iter.IteratorSliceIter.next,
            hp, hfalse]
        · exact run
      · unfold AuthzProof.Record.Meaning at spec ⊢
        rw [same]
        exact spec

theorem total (record : Record) (number : Std.U32)
    (room : allBytes record.fields.val < UScalarTy.Usize.size) :
    ∃ answer, Record.merged record number = .ok answer ∧ Meaning record number answer := by
  have runs := merged_runs number record.fields.val (alloc.vec.Vec.new wire.Field)
    (by simpa using room)
  obtain ⟨steps, answer, bound, run, spec⟩ := runs
  have eq : Record.merged record number = .ok answer := by
    unfold Record.merged
    have hiter : core.slice.Slice.iter (alloc.vec.Vec.deref record.fields) =
        .ok ⟨record.fields.val⟩ := rfl
    simp only [hiter, bind_ok]
    exact run.iterate_eq bound
  refine ⟨answer, eq, ?_⟩
  unfold Meaning
  unfold AuthzProof.Record.Meaning at spec
  exact spec

private theorem readings_unique {fields : List wire.Field}
    {a b : Answer (List Record)}
    (left : AuthzProof.Record.Readings RecordMessages.ParseReading fields a)
    (right : AuthzProof.Record.Readings RecordMessages.ParseReading fields b) : a = b := by
  induction fields generalizing a b with
  | nil => cases left; cases right; rfl
  | cons field fields ih =>
    cases left with
    | keep head tail =>
      cases right with
      | keep other rest =>
        have hv : _ = _ :=
          core.result.Result.Ok.inj (RecordMessages.parse_reading_unique head other)
        subst hv
        have hvs : _ = _ := core.result.Result.Ok.inj (ih tail rest)
        subst hvs
        rfl
      | first other =>
        have h := RecordMessages.parse_reading_unique head other
        cases h
      | later other tailErr =>
        have h := ih tail tailErr
        cases h
    | first head =>
      cases right with
      | keep other _ =>
        have h := RecordMessages.parse_reading_unique head other
        cases h
      | later other _ =>
        have h := RecordMessages.parse_reading_unique head other
        cases h
      | first other =>
        cases RecordMessages.parse_reading_unique head other
        rfl
    | later head tail =>
      cases right with
      | keep other tailOk =>
        have h := ih tail tailOk
        cases h
      | first other =>
        have h := RecordMessages.parse_reading_unique head other
        cases h
      | later _ rest => exact ih tail rest

private theorem meaning_unique {fields : List wire.Field}
    {a b : Answer Record}
    (left : AuthzProof.Record.Meaning RecordMessages.ParseReading
      (fun values out => out.fields.val = flatten values) fields a)
    (right : AuthzProof.Record.Meaning RecordMessages.ParseReading
      (fun values out => out.fields.val = flatten values) fields b) : a = b := by
  unfold AuthzProof.Record.Meaning at left right
  cases a with
  | Ok ra =>
    obtain ⟨vals, reads, outa⟩ := left
    cases b with
    | Ok rb =>
      obtain ⟨valsb, readsb, outb⟩ := right
      have hv : vals = valsb := core.result.Result.Ok.inj (readings_unique reads readsb)
      subst hv
      have fieldsEq : ra.fields.val = rb.fields.val := outa.trans outb.symm
      have fieldsEq' : ra.fields = rb.fields := Slice.val_inj fieldsEq
      have raEq : ra = rb := by
        cases ra
        cases rb
        exact congrArg descriptor.record.Record.mk fieldsEq'
      exact congrArg core.result.Result.Ok raEq
    | Err eb =>
      have readsErr : AuthzProof.Record.Readings RecordMessages.ParseReading fields (.Err eb) :=
        AuthzProof.Record.Readings.firstFault_iff.mpr right
      have h := readings_unique reads readsErr
      cases h
  | Err ea =>
    change AuthzProof.Record.FirstFault RecordMessages.ParseReading fields ea at left
    cases b with
    | Ok rb =>
      obtain ⟨vals, reads, _⟩ := right
      have h := readings_unique reads
        (AuthzProof.Record.Readings.firstFault_iff.mpr left)
      cases h
    | Err eb =>
      change AuthzProof.Record.FirstFault RecordMessages.ParseReading fields eb at right
      have sameErr := readings_unique
        (AuthzProof.Record.Readings.firstFault_iff.mpr left)
        (AuthzProof.Record.Readings.firstFault_iff.mpr right)
      have he : ea = eb := core.result.Result.Err.inj sameErr
      subst he
      rfl

theorem exact (record : Record) (number : Std.U32)
    (answer : Answer Record)
    (room : allBytes record.fields.val < UScalarTy.Usize.size) :
    Record.merged record number = .ok answer ↔ Meaning record number answer := by
  obtain ⟨actual, eq, spec⟩ := total record number room
  rw [eq, Result.ok.injEq]
  constructor
  · intro same; exact same ▸ spec
  · intro other
    exact meaning_unique spec other

end RecordMerged

-- ---------------------------------------------------------------------------
-- Schema.decode: immediate exact outcomes of descriptor framing.

namespace SchemaDecode

def emptySchema : descriptor.schema.Schema :=
  { files := alloc.vec.Vec.new descriptor.schema.File
    messages := alloc.vec.Vec.new descriptor.schema.Message
    enums := alloc.vec.Vec.new descriptor.schema.Enum
    services := alloc.vec.Vec.new descriptor.schema.Service
    extensions := alloc.vec.Vec.new descriptor.schema.Extension }

theorem parse_error (bytes : Slice Std.U8) (error : descriptor.RegistrationError)
    (hparse : descriptor.record.Record.parse bytes = .ok (.Err error)) :
    descriptor.schema.Schema.decode bytes = .ok (.Err error) := by
  unfold descriptor.schema.Schema.decode
  rw [hparse]
  simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame]

theorem parse_ok (bytes : Slice Std.U8) (record : descriptor.record.Record)
    (hparse : descriptor.record.Record.parse bytes = .ok (.Ok record)) :
    descriptor.schema.Schema.decode bytes =
      descriptor.schema.Schema.decode_loop ⟨record.fields.val⟩ emptySchema := by
  unfold descriptor.schema.Schema.decode
  rw [hparse]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  rfl

private theorem loop_done_with_pos {σ α : Type} [LoopBound σ]
    (body : σ → Result (ControlFlow σ α)) (x : σ) (y : α)
    (h : body x = .ok (.done y)) (hpos : 0 < LoopBound.steps x) :
    loop body x = .ok y := by
  have hpos' : LoopBound.steps x = (LoopBound.steps x - 1) + 1 := by omega
  unfold loop
  rw [hpos']
  simp [iterate, h]

private theorem check_imports_empty :
    descriptor.schema.files.Schema.check_imports emptySchema = .ok (.Ok ()) := by
  unfold descriptor.schema.files.Schema.check_imports
  unfold descriptor.schema.files.Schema.check_imports_loop
  apply loop_done_with_pos
  · have hlen : alloc.vec.Vec.len emptySchema.files = (⟨0, by decide⟩ : Std.Usize) := by
      apply UScalar.val_inj
      rfl
    have hnot : ¬ ((⟨0, by decide⟩ : Std.Usize) < alloc.vec.Vec.len emptySchema.files) := by
      rw [hlen]
      simp [AuthzProof.Primitives.uscalar_lt_iff]
    simp [descriptor.schema.files.Schema.check_imports_loop.body, hnot]
  · change 0 < UScalarTy.Usize.size - 0
    decide

theorem decode_empty :
    descriptor.schema.Schema.decode (⟨[], by decide⟩ : Slice Std.U8) =
      .ok (.Ok emptySchema) := by
  have decodeEmpty : wire.decode (⟨[], by decide⟩ : Slice Std.U8) .Descriptor =
      .ok (.Ok ⟨[], by decide⟩) := by
    have hempty : (Str.ofBytes []).bytes = (⟨[], by decide⟩ : Slice Std.U8) := by
      apply Slice.val_inj
      rfl
    rw [← hempty]
    exact AuthzProof.Frame.empty.2
  have parseEmpty : descriptor.record.Record.parse (⟨[], by decide⟩ : Slice Std.U8) =
      .ok (.Ok ⟨⟨[], by decide⟩⟩) := by
    unfold descriptor.record.Record.parse
    rw [decodeEmpty]
    rfl
  unfold descriptor.schema.Schema.decode
  rw [parseEmpty]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  change descriptor.schema.Schema.decode_loop ⟨[]⟩ emptySchema = .ok (.Ok emptySchema)
  unfold descriptor.schema.Schema.decode_loop
  apply loop_done_with_pos
  · have hcheck := check_imports_empty
    simp [descriptor.schema.Schema.decode_loop.body,
      core.slice.iter.IteratorSliceIter.next, hcheck,
        core.result.Result.Insts.CoreOpsTry.branch]
  · change 0 < 0 + 1
    decide

end SchemaDecode


-- ---------------------------------------------------------------------------
-- Advisory client state machine laws beyond Client/ClientLaws.

namespace ClientExtra

private theorem loop_done_pos {σ α : Type} [LoopBound σ]
    (body : σ → Result (ControlFlow σ α)) (x : σ) (y : α)
    (h : body x = .ok (.done y)) (hpos : 0 < LoopBound.steps x) :
    loop body x = .ok y := by
  have hpos' : LoopBound.steps x = (LoopBound.steps x - 1) + 1 := by omega
  unfold loop
  rw [hpos']
  simp [iterate, h]

theorem reject_current_after_pending_single (self : client.Client)
    (maximum : context.Profile) (response : context.Response)
    (now : freshness.Timestamp) (h : self.retention = .Single) :
    client.Client.reject_current_after_pending self maximum response now =
      .ok (⟨false, true, client.RefreshAction.None, ⟨0, by decide⟩⟩,
        { self with history := alloc.vec.Vec.new client.Frame }) := by
  unfold client.Client.reject_current_after_pending
  simp [h]

theorem reject_current_after_pending_multi (self : client.Client)
    (maximum : context.Profile) (response : context.Response)
    (now : freshness.Timestamp) (h : self.retention = .Multi) :
    client.Client.reject_current_after_pending self maximum response now =
      .ok (⟨false, true, client.RefreshAction.None, ⟨0, by decide⟩⟩, self) := by
  cases self with
  | mk catalog session retention generation pending subject floor loaded_etag history =>
    simp at h
    subst h
    simp [client.Client.reject_current_after_pending]

theorem receive_not_current (c : client.Client) (t : client.Ticket)
    (resp : context.Response) (now : freshness.Timestamp)
    (hconsumed : t.consumed = false)
    (hcurrent : client.Client.current_ticket c { t with consumed := true } = .ok false) :
    client.Client.receive c t resp now =
      .ok (⟨false, false, client.RefreshAction.None, ⟨0, by decide⟩⟩, c) := by
  unfold client.Client.receive
  simp [hconsumed, hcurrent]

theorem receive_no_service (c : client.Client) (t : client.Ticket)
    (resp : context.Response) (now : freshness.Timestamp)
    (hconsumed : t.consumed = false)
    (hcurrent : client.Client.current_ticket c { t with consumed := true } = .ok true)
    (hservice : c.catalog.service = none) :
    client.Client.receive c t resp now =
      .ok (⟨false, true, client.RefreshAction.None, ⟨0, by decide⟩⟩,
        { c with pending := false }) := by
  unfold client.Client.receive
  have hnone : descriptor.Catalog.impl.service c.catalog = .ok none := by
    simp [descriptor.Catalog.impl.service, core.option.Option.as_ref, hservice]
  simp [hconsumed, hcurrent, hnone]

theorem receive_empty_token (c : client.Client) (t : client.Ticket)
    (resp : context.Response) (now : freshness.Timestamp) (service : name.Text)
    (hconsumed : t.consumed = false)
    (hcurrent : client.Client.current_ticket c { t with consumed := true } = .ok true)
    (hservice : c.catalog.service = some service)
    (htoken : resp.stamp.token.val = []) :
    client.Client.receive c t resp now =
      client.Client.reject_current_after_pending { c with pending := false }
        t.maximum resp now := by
  unfold client.Client.receive
  have hsome : descriptor.Catalog.impl.service c.catalog = .ok (some service) := by
    simp [descriptor.Catalog.impl.service, core.option.Option.as_ref, hservice]
  have hempty : name.Text.is_empty resp.stamp.token = .ok true := by
    rw [AuthzProof.textIsEmpty]
    simp [htoken]
  simp [hconsumed, hcurrent, hsome, textClone, hempty]

theorem receive_empty_token_single (c : client.Client) (t : client.Ticket)
    (resp : context.Response) (now : freshness.Timestamp) (service : name.Text)
    (hconsumed : t.consumed = false)
    (hcurrent : client.Client.current_ticket c { t with consumed := true } = .ok true)
    (hservice : c.catalog.service = some service)
    (htoken : resp.stamp.token.val = [])
    (hret : c.retention = .Single) :
    client.Client.receive c t resp now =
      .ok (⟨false, true, client.RefreshAction.None, ⟨0, by decide⟩⟩,
        { c with pending := false, history := alloc.vec.Vec.new client.Frame }) := by
  rw [receive_empty_token c t resp now service hconsumed hcurrent hservice htoken]
  have hs := reject_current_after_pending_single { c with pending := false }
    t.maximum resp now hret
  rw [hs]

theorem receive_empty_token_multi (c : client.Client) (t : client.Ticket)
    (resp : context.Response) (now : freshness.Timestamp) (service : name.Text)
    (hconsumed : t.consumed = false)
    (hcurrent : client.Client.current_ticket c { t with consumed := true } = .ok true)
    (hservice : c.catalog.service = some service)
    (htoken : resp.stamp.token.val = [])
    (hret : c.retention = .Multi) :
    client.Client.receive c t resp now =
      .ok (⟨false, true, client.RefreshAction.None, ⟨0, by decide⟩⟩,
        { c with pending := false }) := by
  rw [receive_empty_token c t resp now service hconsumed hcurrent hservice htoken]
  rw [reject_current_after_pending_multi { c with pending := false }
    t.maximum resp now hret]

theorem usable_methods_empty (c : client.Client) (scope : Option name.Name)
    (ceiling : policy.Ceiling) (now : freshness.Timestamp)
    (h : c.catalog.methods.val = []) :
    client.Client.usable_methods c scope ceiling now =
      .ok (alloc.vec.Vec.new client.UsableMethod) := by
  unfold client.Client.usable_methods
  unfold client.Client.usable_methods_loop
  apply loop_done_pos
  · simp [client.Client.usable_methods_loop.body, h,
      AuthzProof.Primitives.uscalar_lt_iff, descriptor.Catalog.impl.methods]
  · change 0 < UScalarTy.Usize.size - 0
    decide

theorem allowed_keys_root_empty (c : client.Client) (target : name.Name)
    (now : freshness.Timestamp)
    (hroot : name.Name.is_root target = .ok true)
    (hkeys : c.catalog.keys.val = []) :
    client.Client.allowed_keys c target now =
      .ok (alloc.vec.Vec.new name.Text) := by
  unfold client.Client.allowed_keys
  have hloop : client.Client.allowed_keys_loop0 c target now
      (alloc.vec.Vec.new name.Text) (⟨0, by decide⟩ : Std.Usize) =
      .ok (alloc.vec.Vec.new name.Text) := by
    unfold client.Client.allowed_keys_loop0
    apply loop_done_pos
    · simp [client.Client.allowed_keys_loop0.body, hkeys,
        AuthzProof.Primitives.uscalar_lt_iff, descriptor.Catalog.impl.keys]
    · change 0 < UScalarTy.Usize.size - 0
      decide
  simp [hroot, hloop]

theorem allowed_keys_resource_empty (c : client.Client) (target : name.Name)
    (now : freshness.Timestamp)
    (hroot : name.Name.is_root target = .ok false)
    (hres : descriptor.Catalog.is_resource c.catalog target = .ok true)
    (hkeys : c.catalog.keys.val = []) :
    client.Client.allowed_keys c target now =
      .ok (alloc.vec.Vec.new name.Text) := by
  unfold client.Client.allowed_keys
  have hloop : client.Client.allowed_keys_loop1 c.catalog c.session c.retention
      c.generation c.pending c.subject c.floor c.loaded_etag c.history
      target now (alloc.vec.Vec.new name.Text) (⟨0, by decide⟩ : Std.Usize) =
      .ok (alloc.vec.Vec.new name.Text) := by
    unfold client.Client.allowed_keys_loop1
    apply loop_done_pos
    · simp [client.Client.allowed_keys_loop1.body, hkeys,
        AuthzProof.Primitives.uscalar_lt_iff, descriptor.Catalog.impl.keys]
    · change 0 < UScalarTy.Usize.size - 0
      decide
  simp [hroot, hres, hloop]


theorem offer_with_aliases_unknown_read_only (c : client.Client)
    (call : request.Call) (ceiling : policy.Ceiling)
    (now : freshness.Timestamp) (aliases : Slice alias.Alias)
    (hlookup : descriptor.Catalog.lookup c.catalog call.rpc = .ok none)
    (hread : policy.Ceiling.read_only ceiling = .ok true) :
    client.Client.offer_with_aliases c call ceiling now aliases =
      .ok (.Err client.Unavailable.Effect) := by
  unfold client.Client.offer_with_aliases
  simp [AuthzProof.textAsBytes, hlookup, hread, bind_ok]

theorem offer_with_aliases_unknown_unrestricted (c : client.Client)
    (call : request.Call) (ceiling : policy.Ceiling)
    (now : freshness.Timestamp) (aliases : Slice alias.Alias)
    (hlookup : descriptor.Catalog.lookup c.catalog call.rpc = .ok none)
    (hread : policy.Ceiling.read_only ceiling = .ok false) :
    client.Client.offer_with_aliases c call ceiling now aliases =
      .ok (.Ok (.Atomic .Defer)) := by
  unfold client.Client.offer_with_aliases
  simp [AuthzProof.textAsBytes, hlookup, hread, bind_ok]

theorem offer_with_aliases_availability_error (c : client.Client)
    (call : request.Call) (ceiling : policy.Ceiling)
    (now : freshness.Timestamp) (aliases : Slice alias.Alias)
    (method : descriptor.Method) (error : client.Unavailable)
    (hlookup : descriptor.Catalog.lookup c.catalog call.rpc = .ok (some method))
    (havail : client.Method.availability method ceiling = .ok (.Err error)) :
    client.Client.offer_with_aliases c call ceiling now aliases = .ok (.Err error) := by
  unfold client.Client.offer_with_aliases
  simp [AuthzProof.textAsBytes, hlookup, havail, AuthzProof.Primitives.branch_exact,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame, bind_ok]

theorem offer_with_aliases_unimplemented (c : client.Client)
    (call : request.Call) (ceiling : policy.Ceiling)
    (now : freshness.Timestamp) (aliases : Slice alias.Alias)
    (method : descriptor.Method)
    (hlookup : descriptor.Catalog.lookup c.catalog call.rpc = .ok (some method))
    (hdisp : method.disposition = .Unimplemented) :
    client.Client.offer_with_aliases c call ceiling now aliases =
      .ok (.Err client.Unavailable.Unimplemented) := by
  apply offer_with_aliases_availability_error c call ceiling now aliases method
    client.Unavailable.Unimplemented hlookup
  exact AuthzProof.FlowSupport.availability_unimplemented method ceiling hdisp

theorem offer_with_aliases_handler_policy_defer (c : client.Client)
    (call : request.Call) (ceiling : policy.Ceiling)
    (now : freshness.Timestamp) (aliases : Slice alias.Alias)
    (method : descriptor.Method) (policyName : name.Text)
    (hlookup : descriptor.Catalog.lookup c.catalog call.rpc = .ok (some method))
    (havail : client.Method.availability method ceiling = .ok (.Ok ()))
    (hdisp : method.disposition = .HandlerPolicy policyName) :
    client.Client.offer_with_aliases c call ceiling now aliases =
      .ok (.Ok (.Atomic .Defer)) := by
  unfold client.Client.offer_with_aliases
  simp [AuthzProof.textAsBytes, hlookup, havail, hdisp, AuthzProof.Primitives.branch_exact, bind_ok]

theorem offer_with_aliases_undeclared_defer (c : client.Client)
    (call : request.Call) (ceiling : policy.Ceiling)
    (now : freshness.Timestamp) (aliases : Slice alias.Alias)
    (method : descriptor.Method)
    (hlookup : descriptor.Catalog.lookup c.catalog call.rpc = .ok (some method))
    (havail : client.Method.availability method ceiling = .ok (.Ok ()))
    (hdisp : method.disposition = .Undeclared) :
    client.Client.offer_with_aliases c call ceiling now aliases =
      .ok (.Ok (.Atomic .Defer)) := by
  unfold client.Client.offer_with_aliases
  simp [AuthzProof.textAsBytes, hlookup, havail, hdisp, AuthzProof.Primitives.branch_exact, bind_ok]

theorem offer_with_aliases_ceiling_deny (c : client.Client)
    (call : request.Call) (ceiling : policy.Ceiling)
    (now : freshness.Timestamp) (aliases : Slice alias.Alias)
    (method : descriptor.Method)
    (hlookup : descriptor.Catalog.lookup c.catalog call.rpc = .ok (some method))
    (havail : client.Method.availability method ceiling = .ok (.Ok ()))
    (hdisp : method.disposition = .Requirements)
    (hdeny : client.unconditional_ceiling_denies method ceiling
      (⟨0, by decide⟩ : Std.Usize) = .ok true) :
    client.Client.offer_with_aliases c call ceiling now aliases =
      .ok (.Ok (.Atomic .DenyCeiling)) := by
  unfold client.Client.offer_with_aliases
  simp [AuthzProof.textAsBytes, hlookup, havail, hdisp, hdeny,
    AuthzProof.Primitives.branch_exact, bind_ok]

theorem offer_with_aliases_bind_error_defer (c : client.Client)
    (call : request.Call) (ceiling : policy.Ceiling)
    (now : freshness.Timestamp) (aliases : Slice alias.Alias)
    (method : descriptor.Method) (decodeError : request.DecodeError)
    (hlookup : descriptor.Catalog.lookup c.catalog call.rpc = .ok (some method))
    (havail : client.Method.availability method ceiling = .ok (.Ok ()))
    (hdisp : method.disposition = .Requirements)
    (hdeny : client.unconditional_ceiling_denies method ceiling
      (⟨0, by decide⟩ : Std.Usize) = .ok false)
    (hbind : request.bind_with_aliases c.catalog.schema method call.body aliases =
      .ok (.Err decodeError)) :
    client.Client.offer_with_aliases c call ceiling now aliases =
      .ok (.Ok (.Atomic .Defer)) := by
  unfold client.Client.offer_with_aliases
  simp [AuthzProof.textAsBytes, hlookup, havail, hdisp, hdeny, hbind,
    AuthzProof.Primitives.branch_exact, bind_ok]

theorem offer_with_aliases_invalid_plan_defer (c : client.Client)
    (call : request.Call) (ceiling : policy.Ceiling)
    (now : freshness.Timestamp) (aliases : Slice alias.Alias)
    (method : descriptor.Method) (plan : request.Plan)
    (hlookup : descriptor.Catalog.lookup c.catalog call.rpc = .ok (some method))
    (havail : client.Method.availability method ceiling = .ok (.Ok ()))
    (hdisp : method.disposition = .Requirements)
    (hdeny : client.unconditional_ceiling_denies method ceiling
      (⟨0, by decide⟩ : Std.Usize) = .ok false)
    (hbind : request.bind_with_aliases c.catalog.schema method call.body aliases =
      .ok (.Ok plan))
    (hbatch : method.batch = none)
    (hpartial : plan.partial = false)
    (hinvalid : plan.invalid = true)
    (checks checks1 : alloc.vec.Vec request.Check)
    (hpush : client.push_checks (alloc.vec.Vec.new request.Check)
      (alloc.vec.Vec.deref plan.operation) (⟨0, by decide⟩ : Std.Usize) = .ok checks)
    (hloop : client.Client.atomic_batch_verdict_loop plan.items checks false
      (⟨0, by decide⟩ : Std.Usize) = .ok (checks1, false))
    (hceil : client.ceiling_denies (alloc.vec.Vec.deref checks1) ceiling
      (⟨0, by decide⟩ : Std.Usize) = .ok false) :
    client.Client.offer_with_aliases c call ceiling now aliases =
      .ok (.Ok (.Atomic .Defer)) := by
  unfold client.Client.offer_with_aliases
  simp only [AuthzProof.textAsBytes, hlookup, havail, hdisp, hdeny, hbind, hbatch, hpartial,
    hinvalid, client.Client.atomic_batch_verdict, alloc.vec.Vec.deref_eq,
    AuthzProof.Primitives.branch_exact, bind_ok, Bool.not_true, Bool.false_eq_true, ite_false] at *
  rw [hpush, bind_ok, hloop, bind_ok, hceil, bind_ok]
  rfl

theorem dispatch_invalid_anchor (c : client.Client)
    (anchors : alloc.vec.Vec name.Name) (maximum : context.Profile)
    (service : name.Text) (error : client.ClientError)
    (hservice : c.catalog.service = some service)
    (hnonempty : anchors.val ≠ [])
    (hmax : anchors.val.length ≤ 1024)
    (hvalidate : client.Client.validate_anchors c anchors = .ok (.Err error)) :
    client.Client.dispatch c anchors maximum = .ok (.Err error, c) := by
  unfold client.Client.dispatch
  have hs : descriptor.Catalog.impl.service c.catalog = .ok (some service) := by
    simp [descriptor.Catalog.impl.service, core.option.Option.as_ref, hservice]
  have hempty : alloc.vec.Vec.is_empty anchors = .ok false := by
    simp [alloc.vec.Vec.is_empty, hnonempty]
  have hnotbig : ¬ (alloc.vec.Vec.len anchors > (⟨1024, by decide⟩ : Std.Usize)) := by
    show ¬ (1024 < anchors.val.length)
    omega
  simp [hs, textClone, hempty, hnotbig, client.max_anchors, hvalidate,
    AuthzProof.Primitives.branch_exact,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame, bind_ok]

theorem dispatch_advance_error (c : client.Client) (c1 : client.Client)
    (anchors : alloc.vec.Vec name.Name) (maximum : context.Profile)
    (service : name.Text) (error : client.ClientError)
    (hservice : c.catalog.service = some service)
    (hnonempty : anchors.val ≠ [])
    (hmax : anchors.val.length ≤ 1024)
    (hvalidate : client.Client.validate_anchors c anchors = .ok (.Ok ()))
    (hadvance : client.Client.advance_generation c = .ok (.Err error, c1)) :
    client.Client.dispatch c anchors maximum = .ok (.Err error, c1) := by
  unfold client.Client.dispatch
  have hs : descriptor.Catalog.impl.service c.catalog = .ok (some service) := by
    simp [descriptor.Catalog.impl.service, core.option.Option.as_ref, hservice]
  have hempty : alloc.vec.Vec.is_empty anchors = .ok false := by
    simp [alloc.vec.Vec.is_empty, hnonempty]
  have hnotbig : ¬ (alloc.vec.Vec.len anchors > (⟨1024, by decide⟩ : Std.Usize)) := by
    show ¬ (1024 < anchors.val.length)
    omega
  simp [hs, textClone, hempty, hnotbig, client.max_anchors, hvalidate, hadvance,
    AuthzProof.Primitives.branch_exact,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame, bind_ok]

end ClientExtra


-- ---------------------------------------------------------------------------
-- Gateway routing and normalization.

namespace GatewayLaws

def noRoute : Str := Str.ofBytes [78, 79, 95, 82, 79, 85, 84, 69]
def invalidMetadata : Str :=
  Str.ofBytes [73, 78, 86, 65, 76, 73, 68, 95, 77, 69, 84, 65, 68, 65, 84, 65]
def invalidQuery : Str :=
  Str.ofBytes [73, 78, 86, 65, 76, 73, 68, 95, 81, 85, 69, 82, 89]
def conflictingField : Str :=
  Str.ofBytes [67, 79, 78, 70, 76, 73, 67, 84, 73, 78, 71, 95, 70, 73, 69, 76, 68]
def unknownField : Str :=
  Str.ofBytes [85, 78, 75, 78, 79, 87, 78, 95, 70, 73, 69, 76, 68]

theorem strOfBytes_bytes_eq (xs : List Nat)
    (h1 : xs.length < UScalarTy.Usize.size) (v1 : ∀ x ∈ xs, x < 256)
    (h2 : xs.length < UScalarTy.Usize.size) (v2 : ∀ x ∈ xs, x < 256) :
    (Str.ofBytes xs h1 v1).bytes = (Str.ofBytes xs h2 v2).bytes := by
  apply Slice.val_inj
  simp [Str.ofBytes]

theorem gateway_error_exact (request1 : request.GatewayRequest) (message : Str) :
    request.gateway_error request1 message =
      .ok { request1 with ok := false, error := some message.bytes } := by
  unfold request.gateway_error
  have hfrom : name.Text.Insts.CoreConvertFromShared0Str.from message = .ok message.bytes :=
    AuthzProof.textFrom message
  simp [hfrom, bind_ok]

theorem normalize_no_route (g : request.Gateway) (method target : name.Text)
    (body : Slice (name.Text × name.Text)) (headers : Slice (name.Text × name.Text))
    (hroute : request.Gateway.route g method target = .ok none) :
    request.Gateway.normalize g method target body headers =
      .ok { rpc := g.rpc, request := alloc.vec.Vec.new (name.Text × name.Text),
            metadata := alloc.vec.Vec.new (name.Text × name.Text), ok := false,
            error := some noRoute.bytes } := by
  unfold request.Gateway.normalize
  simp [AuthzProof.textClone, hroute, gateway_error_exact, bind_ok]
  exact strOfBytes_bytes_eq [78, 79, 95, 82, 79, 85, 84, 69] _ _ _ _

theorem normalize_invalid_metadata (g : request.Gateway) (method target : name.Text)
    (body : Slice (name.Text × name.Text)) (headers : Slice (name.Text × name.Text))
    (routed : alloc.vec.Vec (name.Text × name.Text))
    (hroute : request.Gateway.route g method target = .ok (some routed))
    (hheaders : request.normalize_headers headers = .ok none) :
    request.Gateway.normalize g method target body headers =
      .ok { rpc := g.rpc, request := alloc.vec.Vec.new (name.Text × name.Text),
            metadata := alloc.vec.Vec.new (name.Text × name.Text), ok := false,
            error := some invalidMetadata.bytes } := by
  unfold request.Gateway.normalize
  simp [AuthzProof.textClone, hroute, hheaders, gateway_error_exact, bind_ok]
  exact strOfBytes_bytes_eq [73, 78, 86, 65, 76, 73, 68, 95, 77, 69, 84, 65, 68, 65, 84, 65] _ _ _ _

theorem normalize_invalid_query (g : request.Gateway) (method target : name.Text)
    (body : Slice (name.Text × name.Text)) (headers : Slice (name.Text × name.Text))
    (routed : alloc.vec.Vec (name.Text × name.Text)) (normalized : alloc.vec.Vec (name.Text × name.Text))
    (index : Std.Usize) (front queryRaw : Slice Std.U8)
    (hroute : request.Gateway.route g method target = .ok (some routed))
    (hheaders : request.normalize_headers headers = .ok (some normalized))
    (hfind : request.find_query_start target = .ok index)
    (hsplit : core.slice.Slice.split_at target index = .ok (front, queryRaw))
    (hquery : request.query_pairs queryRaw = .ok none) :
    request.Gateway.normalize g method target body headers =
      .ok { rpc := g.rpc, request := alloc.vec.Vec.new (name.Text × name.Text),
            metadata := normalized, ok := false, error := some invalidQuery.bytes } := by
  unfold request.Gateway.normalize
  simp [AuthzProof.textAsBytes, AuthzProof.textClone, hroute, hheaders, hfind, hsplit, hquery,
    gateway_error_exact, bind_ok]
  exact strOfBytes_bytes_eq [73, 78, 86, 65, 76, 73, 68, 95, 81, 85, 69, 82, 89] _ _ _ _

theorem normalize_conflict_body (g : request.Gateway) (method target : name.Text)
    (body : Slice (name.Text × name.Text)) (headers : Slice (name.Text × name.Text))
    (routed : alloc.vec.Vec (name.Text × name.Text)) (normalized : alloc.vec.Vec (name.Text × name.Text))
    (queryPairs : alloc.vec.Vec (name.Text × name.Text))
    (index : Std.Usize) (front queryRaw : Slice Std.U8) (discarded : alloc.vec.Vec (name.Text × name.Text))
    (hroute : request.Gateway.route g method target = .ok (some routed))
    (hheaders : request.normalize_headers headers = .ok (some normalized))
    (hfind : request.find_query_start target = .ok index)
    (hsplit : core.slice.Slice.split_at target index = .ok (front, queryRaw))
    (hquery : request.query_pairs queryRaw = .ok (some queryPairs))
    (hbody : request.apply_body_fields body routed = .ok (false, discarded)) :
    request.Gateway.normalize g method target body headers =
      .ok { rpc := g.rpc, request := alloc.vec.Vec.new (name.Text × name.Text),
            metadata := normalized, ok := false, error := some conflictingField.bytes } := by
  unfold request.Gateway.normalize
  simp [AuthzProof.textAsBytes, AuthzProof.textClone, hroute, hheaders, hfind, hsplit, hquery,
    hbody, gateway_error_exact, bind_ok]
  exact strOfBytes_bytes_eq [67, 79, 78, 70, 76, 73, 67, 84, 73, 78, 71, 95, 70, 73, 69, 76, 68] _ _ _ _

theorem normalize_conflict_query (g : request.Gateway) (method target : name.Text)
    (body : Slice (name.Text × name.Text)) (headers : Slice (name.Text × name.Text))
    (routed : alloc.vec.Vec (name.Text × name.Text)) (normalized : alloc.vec.Vec (name.Text × name.Text))
    (queryPairs : alloc.vec.Vec (name.Text × name.Text))
    (index : Std.Usize) (front queryRaw : Slice Std.U8)
    (afterBody afterQuery : alloc.vec.Vec (name.Text × name.Text))
    (hroute : request.Gateway.route g method target = .ok (some routed))
    (hheaders : request.normalize_headers headers = .ok (some normalized))
    (hfind : request.find_query_start target = .ok index)
    (hsplit : core.slice.Slice.split_at target index = .ok (front, queryRaw))
    (hquery : request.query_pairs queryRaw = .ok (some queryPairs))
    (hbody : request.apply_body_fields body routed = .ok (true, afterBody))
    (hsecond : request.apply_body_fields queryPairs afterBody = .ok (false, afterQuery)) :
    request.Gateway.normalize g method target body headers =
      .ok { rpc := g.rpc, request := alloc.vec.Vec.new (name.Text × name.Text),
            metadata := normalized, ok := false, error := some conflictingField.bytes } := by
  unfold request.Gateway.normalize
  simp [AuthzProof.textAsBytes, AuthzProof.textClone, hroute, hheaders, hfind, hsplit, hquery,
    hbody, hsecond, gateway_error_exact, bind_ok]
  exact strOfBytes_bytes_eq [67, 79, 78, 70, 76, 73, 67, 84, 73, 78, 71, 95, 70, 73, 69, 76, 68] _ _ _ _

theorem normalize_unknown_field (g : request.Gateway) (method target : name.Text)
    (body : Slice (name.Text × name.Text)) (headers : Slice (name.Text × name.Text))
    (routed : alloc.vec.Vec (name.Text × name.Text)) (normalized : alloc.vec.Vec (name.Text × name.Text))
    (queryPairs : alloc.vec.Vec (name.Text × name.Text))
    (index : Std.Usize) (front queryRaw : Slice Std.U8)
    (afterBody afterQuery : alloc.vec.Vec (name.Text × name.Text))
    (hroute : request.Gateway.route g method target = .ok (some routed))
    (hheaders : request.normalize_headers headers = .ok (some normalized))
    (hfind : request.find_query_start target = .ok index)
    (hsplit : core.slice.Slice.split_at target index = .ok (front, queryRaw))
    (hquery : request.query_pairs queryRaw = .ok (some queryPairs))
    (hbody : request.apply_body_fields body routed = .ok (true, afterBody))
    (hsecond : request.apply_body_fields queryPairs afterBody = .ok (true, afterQuery))
    (hnotallowed : request.all_fields_allowed g.fields afterQuery = .ok false) :
    request.Gateway.normalize g method target body headers =
      .ok { rpc := g.rpc, request := alloc.vec.Vec.new (name.Text × name.Text),
            metadata := normalized, ok := false, error := some unknownField.bytes } := by
  unfold request.Gateway.normalize
  simp [AuthzProof.textAsBytes, AuthzProof.textClone, hroute, hheaders, hfind, hsplit, hquery,
    hbody, hsecond, hnotallowed, gateway_error_exact, bind_ok]
  exact strOfBytes_bytes_eq [85, 78, 75, 78, 79, 87, 78, 95, 70, 73, 69, 76, 68] _ _ _ _

theorem normalize_success (g : request.Gateway) (method target : name.Text)
    (body : Slice (name.Text × name.Text)) (headers : Slice (name.Text × name.Text))
    (routed : alloc.vec.Vec (name.Text × name.Text)) (normalized : alloc.vec.Vec (name.Text × name.Text))
    (queryPairs : alloc.vec.Vec (name.Text × name.Text))
    (index : Std.Usize) (front queryRaw : Slice Std.U8)
    (afterBody afterQuery : alloc.vec.Vec (name.Text × name.Text))
    (hroute : request.Gateway.route g method target = .ok (some routed))
    (hheaders : request.normalize_headers headers = .ok (some normalized))
    (hfind : request.find_query_start target = .ok index)
    (hsplit : core.slice.Slice.split_at target index = .ok (front, queryRaw))
    (hquery : request.query_pairs queryRaw = .ok (some queryPairs))
    (hbody : request.apply_body_fields body routed = .ok (true, afterBody))
    (hsecond : request.apply_body_fields queryPairs afterBody = .ok (true, afterQuery))
    (hallowed : request.all_fields_allowed g.fields afterQuery = .ok true) :
    request.Gateway.normalize g method target body headers =
      .ok { rpc := g.rpc, request := afterQuery, metadata := normalized, ok := true,
            error := none } := by
  unfold request.Gateway.normalize
  simp [AuthzProof.textAsBytes, AuthzProof.textClone, hroute, hheaders, hfind, hsplit, hquery,
    hbody, hsecond, hallowed, bind_ok]


theorem normalize_success_iff (g : request.Gateway) (method target : name.Text)
    (body : Slice (name.Text × name.Text)) (headers : Slice (name.Text × name.Text))
    (routed : alloc.vec.Vec (name.Text × name.Text))
    (normalized : alloc.vec.Vec (name.Text × name.Text))
    (queryPairs : alloc.vec.Vec (name.Text × name.Text))
    (index : Std.Usize) (front queryRaw : Slice Std.U8)
    (hroute : request.Gateway.route g method target = .ok (some routed))
    (hheaders : request.normalize_headers headers = .ok (some normalized))
    (hfind : request.find_query_start target = .ok index)
    (hsplit : core.slice.Slice.split_at target index = .ok (front, queryRaw))
    (hquery : request.query_pairs queryRaw = .ok (some queryPairs))
    (result : request.GatewayRequest) :
    request.Gateway.normalize g method target body headers = .ok result ∧
      result.error = none ↔
    ∃ afterBody afterQuery : alloc.vec.Vec (name.Text × name.Text),
      request.apply_body_fields body routed = .ok (true, afterBody) ∧
      request.apply_body_fields queryPairs afterBody = .ok (true, afterQuery) ∧
      request.all_fields_allowed g.fields afterQuery = .ok true ∧
      result = { rpc := g.rpc, request := afterQuery, metadata := normalized, ok := true,
                 error := none } := by
  constructor
  · rintro ⟨hres, herr⟩
    have hres0 := hres
    unfold request.Gateway.normalize at hres
    simp only [AuthzProof.textAsBytes, AuthzProof.textClone, hroute, hheaders, hfind, hsplit,
      hquery, alloc.vec.Vec.deref, bind_ok] at hres
    cases hbody : request.apply_body_fields body routed with
    | fail e =>
      rw [hbody] at hres
      simp [bind_fail] at hres
    | exhausted =>
      rw [hbody] at hres
      simp [bind_exhausted] at hres
    | ok pair =>
      rcases pair with ⟨b, afterBody⟩
      cases b
      · have hnorm := normalize_conflict_body g method target body headers routed normalized
          queryPairs index front queryRaw afterBody hroute hheaders hfind hsplit hquery hbody
        rw [hnorm] at hres0
        have same := Result.ok.inj hres0
        subst same
        simp [conflictingField] at herr
      · rw [hbody] at hres
        simp only [bind_ok] at hres
        cases hsecond : request.apply_body_fields queryPairs afterBody with
        | fail e =>
          rw [hsecond] at hres
          simp [bind_fail] at hres
        | exhausted =>
          rw [hsecond] at hres
          simp [bind_exhausted] at hres
        | ok pair2 =>
          rcases pair2 with ⟨b2, afterQuery⟩
          cases b2
          · have hnorm := normalize_conflict_query g method target body headers routed
              normalized queryPairs index front queryRaw afterBody afterQuery
              hroute hheaders hfind hsplit hquery hbody hsecond
            rw [hnorm] at hres0
            have same := Result.ok.inj hres0
            subst same
            simp [conflictingField] at herr
          · rw [hsecond] at hres
            simp only [bind_ok] at hres
            cases hallowed : request.all_fields_allowed g.fields afterQuery with
            | fail e =>
              rw [hallowed] at hres
              simp [bind_fail] at hres
            | exhausted =>
              rw [hallowed] at hres
              simp [bind_exhausted] at hres
            | ok allowed =>
              cases allowed
              · have hnorm := normalize_unknown_field g method target body headers routed
                  normalized queryPairs index front queryRaw afterBody afterQuery
                  hroute hheaders hfind hsplit hquery hbody hsecond hallowed
                rw [hnorm] at hres0
                have same := Result.ok.inj hres0
                subst same
                simp [unknownField] at herr
              · have hnorm := normalize_success g method target body headers routed
                  normalized queryPairs index front queryRaw afterBody afterQuery
                  hroute hheaders hfind hsplit hquery hbody hsecond hallowed
                rw [hnorm] at hres0
                have same := Result.ok.inj hres0
                subst same
                exact ⟨afterBody, afterQuery, rfl, hsecond, hallowed, rfl⟩
  · rintro ⟨afterBody, afterQuery, hbody, hsecond, hallowed, rfl⟩
    refine ⟨?_, rfl⟩
    exact normalize_success g method target body headers routed normalized queryPairs index
      front queryRaw afterBody afterQuery hroute hheaders hfind hsplit hquery hbody hsecond hallowed

theorem normalize_conflict_iff (g : request.Gateway) (method target : name.Text)
    (body : Slice (name.Text × name.Text)) (headers : Slice (name.Text × name.Text))
    (routed : alloc.vec.Vec (name.Text × name.Text))
    (normalized : alloc.vec.Vec (name.Text × name.Text))
    (queryPairs : alloc.vec.Vec (name.Text × name.Text))
    (index : Std.Usize) (front queryRaw : Slice Std.U8)
    (hroute : request.Gateway.route g method target = .ok (some routed))
    (hheaders : request.normalize_headers headers = .ok (some normalized))
    (hfind : request.find_query_start target = .ok index)
    (hsplit : core.slice.Slice.split_at target index = .ok (front, queryRaw))
    (hquery : request.query_pairs queryRaw = .ok (some queryPairs)) :
    (∃ result : request.GatewayRequest,
      request.Gateway.normalize g method target body headers = .ok result ∧
      result.error = some conflictingField.bytes) ↔
    (∃ discarded : alloc.vec.Vec (name.Text × name.Text),
      request.apply_body_fields body routed = .ok (false, discarded)) ∨
    (∃ afterBody discarded : alloc.vec.Vec (name.Text × name.Text),
      request.apply_body_fields body routed = .ok (true, afterBody) ∧
      request.apply_body_fields queryPairs afterBody = .ok (false, discarded)) := by
  constructor
  · rintro ⟨result, hres, herr⟩
    have hres0 := hres
    unfold request.Gateway.normalize at hres
    simp only [AuthzProof.textAsBytes, AuthzProof.textClone, hroute, hheaders, hfind, hsplit,
      hquery, alloc.vec.Vec.deref, bind_ok] at hres
    cases hbody : request.apply_body_fields body routed with
    | fail e =>
      rw [hbody] at hres
      simp [bind_fail] at hres
    | exhausted =>
      rw [hbody] at hres
      simp [bind_exhausted] at hres
    | ok pair =>
      rcases pair with ⟨b, afterBody⟩
      cases b
      · left
        exact ⟨afterBody, rfl⟩
      · rw [hbody] at hres
        simp only [bind_ok] at hres
        cases hsecond : request.apply_body_fields queryPairs afterBody with
        | fail e =>
          rw [hsecond] at hres
          simp [bind_fail] at hres
        | exhausted =>
          rw [hsecond] at hres
          simp [bind_exhausted] at hres
        | ok pair2 =>
          rcases pair2 with ⟨b2, afterQuery⟩
          cases b2
          · right
            refine ⟨afterBody, afterQuery, rfl, hsecond⟩
          · rw [hsecond] at hres
            simp only [bind_ok] at hres
            cases hallowed : request.all_fields_allowed g.fields afterQuery with
            | fail e =>
              rw [hallowed] at hres
              simp [bind_fail] at hres
            | exhausted =>
              rw [hallowed] at hres
              simp [bind_exhausted] at hres
            | ok allowed =>
              cases allowed
              · have hnorm := normalize_unknown_field g method target body headers routed
                  normalized queryPairs index front queryRaw afterBody afterQuery
                  hroute hheaders hfind hsplit hquery hbody hsecond hallowed
                rw [hnorm] at hres0
                have same := Result.ok.inj hres0
                subst same
                have bytes := congrArg (fun t : name.Text => t.val)
                  (Option.some.inj herr)
                simp [unknownField, conflictingField, Str.ofBytes] at bytes
              · have hnorm := normalize_success g method target body headers routed
                  normalized queryPairs index front queryRaw afterBody afterQuery
                  hroute hheaders hfind hsplit hquery hbody hsecond hallowed
                rw [hnorm] at hres0
                have same := Result.ok.inj hres0
                subst same
                simp at herr
  · rintro (⟨discarded, hbody⟩ | ⟨afterBody, discarded, hbody, hsecond⟩)
    · let witness : request.GatewayRequest :=
        { rpc := g.rpc, request := alloc.vec.Vec.new (name.Text × name.Text),
          metadata := normalized, ok := false, error := some conflictingField.bytes }
      refine ⟨witness, ?_, rfl⟩
      exact normalize_conflict_body g method target body headers routed normalized queryPairs
        index front queryRaw discarded hroute hheaders hfind hsplit hquery hbody
    · let witness : request.GatewayRequest :=
        { rpc := g.rpc, request := alloc.vec.Vec.new (name.Text × name.Text),
          metadata := normalized, ok := false, error := some conflictingField.bytes }
      refine ⟨witness, ?_, rfl⟩
      exact normalize_conflict_query g method target body headers routed normalized queryPairs
        index front queryRaw afterBody discarded hroute hheaders hfind hsplit hquery hbody hsecond


theorem slice_split_at_len {α : Type} (s : Slice α) :
    ∃ tail : Slice α,
      core.slice.Slice.split_at s (Slice.len s) = .ok (s, tail) := by
  obtain ⟨left, right, eq, append, hlen⟩ :=
    Aeneas.Bounded.split_at_spec s (Slice.len s) (Nat.le_refl _)
  change left.val.length = s.val.length at hlen
  have lengths := congrArg List.length append
  simp only [List.length_append] at lengths
  have rightLen : right.val.length = 0 := by omega
  have rightNil : right.val = [] := by
    cases hv : right.val with
    | nil => rfl
    | cons x xs => simp [hv] at rightLen
  have leftVal : left.val = s.val := by
    rw [← append, rightNil, List.append_nil]
  have leftEq : left = s := Slice.val_inj leftVal
  rw [leftEq] at eq
  exact ⟨right, eq⟩

private theorem route_loop_runs_aux (raw : Slice Std.U8) (remaining : Nat) :
    ∀ (i : Std.Usize), i.val ≤ raw.val.length →
      raw.val.length - i.val = remaining →
      ∃ steps finish, steps ≤ raw.val.length - i.val + 1 ∧
        Runs (fun j => request.Gateway.route_loop.body raw (Slice.len raw) j)
          i steps (.ok finish) ∧ finish.val ≤ raw.val.length := by
  induction remaining using Nat.strongRecOn with
  | ind remaining ih =>
    intro i hle hrem
    by_cases hlt : i.val < raw.val.length
    · have hidx : Slice.index_usize raw i = .ok raw.val[i.val] :=
        Slice.index_usize_of_lt raw i hlt
      have hlt' : i < Slice.len raw := hlt
      by_cases q : raw.val[i.val].val = 63
      · refine ⟨1, i, by omega, ?_, hle⟩
        apply Runs.done
        unfold request.Gateway.route_loop.body
        rw [ite_eq_left hlt']
        simp only [hidx, bind_ok]
        rw [ite_eq_left ((AuthzProof.Primitives.uscalar_eq_iff _ _).mpr q)]
      · have hnext : i.val + 1 < UScalarTy.Usize.size := by
          have := raw.bound
          omega
        let j : Std.Usize := ⟨i.val + 1, hnext⟩
        have hadd : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok j :=
          UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) hnext
        have hjle : j.val ≤ raw.val.length := by
          dsimp [j]
          omega
        have hremj : raw.val.length - j.val < remaining := by
          rw [← hrem]
          dsimp [j]
          omega
        obtain ⟨steps, finish, bound, run, finishLe⟩ :=
          ih (raw.val.length - j.val) hremj j hjle rfl
        refine ⟨steps + 1, finish, ?_, ?_, finishLe⟩
        · dsimp [j] at bound
          omega
        · apply Runs.cont (x' := j)
          · unfold request.Gateway.route_loop.body
            rw [ite_eq_left hlt']
            simp only [hidx, bind_ok]
            have hfalse : ¬ (raw.val[i.val] = (⟨63, by decide⟩ : Std.U8)) := by
              intro h
              exact q (congrArg UScalar.val h)
            rw [ite_eq_right hfalse]
            simp [hadd]
          · exact run
    · refine ⟨1, Slice.len raw, by omega, ?_, by simp [Slice.len]⟩
      apply Runs.done
      have hnotlt : ¬ (i < Slice.len raw) := hlt
      simp [request.Gateway.route_loop.body, hnotlt]

theorem route_loop_total (raw : Slice Std.U8) (i : Std.Usize)
    (hle : i.val ≤ raw.val.length) :
    ∃ finish, request.Gateway.route_loop raw (Slice.len raw) i = .ok finish ∧
      finish.val ≤ raw.val.length := by
  obtain ⟨steps, finish, bound, run, finishLe⟩ :=
    route_loop_runs_aux raw (raw.val.length - i.val) i hle rfl
  have ibound : steps ≤ UScalarTy.Usize.size - i.val := by
    have hb := raw.bound
    omega
  exact ⟨finish, run.iterate_eq ibound, finishLe⟩

theorem gateway_route_not_slash (g : request.Gateway) (target : name.Text)
    (first : Std.U8) (rest : List Std.U8)
    (htarget : target.val = first :: rest)
    (hslash : first ≠ (⟨47, by decide⟩ : Std.U8)) :
    request.Gateway.route g g.method target = .ok none := by
  have hne : core.cmp.PartialEq.ne.trait_default
      name.Text.Insts.CoreCmpPartialEqText g.method g.method = .ok false := by
    unfold core.cmp.PartialEq.ne.trait_default
    simp [AuthzProof.textEquality g.method g.method]
  have hemp : core.slice.Slice.is_empty target = .ok false := by
    change Result.ok target.val.isEmpty = .ok false
    simp [htarget]
  have hidx : Slice.index_usize target (⟨0, by decide⟩ : Std.Usize) = .ok first := by
    have h0 := Slice.index_usize_of_lt target (⟨0, by decide⟩ : Std.Usize)
      (by simp [htarget])
    simpa [htarget] using h0
  have hvalNe : first.val ≠ 47 := by
    intro same
    exact hslash (UScalar.val_inj same)
  unfold request.Gateway.route
  simp [hne, AuthzProof.textAsBytes, hemp, hidx,
    AuthzProof.Primitives.uscalar_eq_iff, hvalNe, bind_ok]


theorem gateway_route_suffix_none_exact (g : request.Gateway) (method target : name.Text)
    (first : Std.U8) (rest : List Std.U8) (pathEnd pathIndex : Std.Usize)
    (head afterSlash pathOnly discarded : Slice Std.U8)
    (hsame : g.method = method)
    (htarget : target.val = first :: rest)
    (hfirst : first.val = 47)
    (hsize : target.val.length ≤ 4194304)
    (hloop : request.Gateway.route_loop target (Slice.len target)
      (⟨1, by decide⟩ : Std.Usize) = .ok pathEnd)
    (hsub : pathEnd - (⟨1, by decide⟩ : Std.Usize) = Result.ok pathIndex)
    (hsplit1 : core.slice.Slice.split_at target (⟨1, by decide⟩ : Std.Usize) =
      .ok (head, afterSlash))
    (hsplit2 : core.slice.Slice.split_at afterSlash pathIndex = .ok (pathOnly, discarded))
    (hsuffix : g.suffix = none) :
    request.Gateway.route g method target =
      request.match_gateway_path g.fields pathOnly := by
  have heqText : name.Text.Insts.CoreCmpPartialEqText.eq g.method method = .ok true := by
    rw [AuthzProof.textEquality]
    simp [hsame]
  have hne : core.cmp.PartialEq.ne.trait_default
      name.Text.Insts.CoreCmpPartialEqText g.method method = .ok false := by
    unfold core.cmp.PartialEq.ne.trait_default
    simp only [heqText, bind_ok]
    rfl
  have hemp : core.slice.Slice.is_empty target = .ok false := by
    change Result.ok target.val.isEmpty = .ok false
    simp [htarget]
  have hidx : Slice.index_usize target (⟨0, by decide⟩ : Std.Usize) =
      .ok first := by
    have h0 := Slice.index_usize_of_lt target (⟨0, by decide⟩ : Std.Usize)
      (by simp [htarget])
    simpa [htarget] using h0
  have hfirstEq : first = (⟨47, by decide⟩ : Std.U8) :=
    (AuthzProof.Primitives.uscalar_eq_iff _ _).mpr hfirst
  have hbneFalse : (first != (⟨47, by decide⟩ : Std.U8)) = false := by
    simp [hfirstEq]
  have hslash : ¬ Slice.len target > (⟨4194304, by decide⟩ : Std.Usize) := by
    show ¬ (4194304 < target.val.length)
    omega
  obtain ⟨tail, hself⟩ := slice_split_at_len pathOnly
  unfold request.Gateway.route
  simp only [hne, bind_ok, Bool.false_eq_true, ite_false, AuthzProof.textAsBytes,
    hemp, hidx, hbneFalse, hslash, hloop, hsub,
    hsplit1, hsplit2, hsuffix, hself]
  cases hpath : request.match_gateway_path g.fields pathOnly with
  | ok result =>
    cases result <;> simp [hpath]
  | fail error => simp [hpath]
  | exhausted => simp [hpath]

theorem gateway_route_suffix_none_accepts_iff (g : request.Gateway)
    (method target : name.Text) (first : Std.U8) (rest : List Std.U8)
    (pathEnd pathIndex : Std.Usize)
    (head afterSlash pathOnly discarded : Slice Std.U8)
    (hsame : g.method = method)
    (htarget : target.val = first :: rest)
    (hfirst : first.val = 47)
    (hsize : target.val.length ≤ 4194304)
    (hloop : request.Gateway.route_loop target (Slice.len target)
      (⟨1, by decide⟩ : Std.Usize) = .ok pathEnd)
    (hsub : pathEnd - (⟨1, by decide⟩ : Std.Usize) = Result.ok pathIndex)
    (hsplit1 : core.slice.Slice.split_at target (⟨1, by decide⟩ : Std.Usize) =
      .ok (head, afterSlash))
    (hsplit2 : core.slice.Slice.split_at afterSlash pathIndex = .ok (pathOnly, discarded))
    (hsuffix : g.suffix = none) :
    (∃ pairs, request.Gateway.route g method target = .ok (some pairs)) ↔
      ∃ pairs, request.match_gateway_path g.fields pathOnly = .ok (some pairs) := by
  rw [gateway_route_suffix_none_exact g method target first rest pathEnd pathIndex head afterSlash
    pathOnly discarded hsame htarget hfirst hsize hloop hsub hsplit1 hsplit2 hsuffix]

theorem gateway_route_suffix_none_refusal_iff (g : request.Gateway)
    (method target : name.Text) (first : Std.U8) (rest : List Std.U8)
    (pathEnd pathIndex : Std.Usize)
    (head afterSlash pathOnly discarded : Slice Std.U8)
    (hsame : g.method = method)
    (htarget : target.val = first :: rest)
    (hfirst : first.val = 47)
    (hsize : target.val.length ≤ 4194304)
    (hloop : request.Gateway.route_loop target (Slice.len target)
      (⟨1, by decide⟩ : Std.Usize) = .ok pathEnd)
    (hsub : pathEnd - (⟨1, by decide⟩ : Std.Usize) = Result.ok pathIndex)
    (hsplit1 : core.slice.Slice.split_at target (⟨1, by decide⟩ : Std.Usize) =
      .ok (head, afterSlash))
    (hsplit2 : core.slice.Slice.split_at afterSlash pathIndex = .ok (pathOnly, discarded))
    (hsuffix : g.suffix = none) :
    request.Gateway.route g method target = .ok none ↔
      request.match_gateway_path g.fields pathOnly = .ok none := by
  rw [gateway_route_suffix_none_exact g method target first rest pathEnd pathIndex head afterSlash
    pathOnly discarded hsame htarget hfirst hsize hloop hsub hsplit1 hsplit2 hsuffix]


theorem gateway_parse_not_slash (method rpc template : name.Text)
    (first : Std.U8) (rest : List Std.U8)
    (htemplate : template.val = first :: rest)
    (hnot : first.val ≠ 47) :
    request.Gateway.parse method rpc template = .ok none := by
  have hemp : core.slice.Slice.is_empty template = .ok false := by
    change Result.ok template.val.isEmpty = .ok false
    simp [htemplate]
  have hidx : Slice.index_usize template (⟨0, by decide⟩ : Std.Usize) = .ok first := by
    have h0 := Slice.index_usize_of_lt template (⟨0, by decide⟩ : Std.Usize)
      (by simp [htemplate])
    simpa [htemplate] using h0
  unfold request.Gateway.parse
  simp [AuthzProof.textAsBytes, hemp, hidx,
    AuthzProof.Primitives.uscalar_eq_iff, hnot, bind_ok]

theorem gateway_parse_slash_only (method rpc : name.Text) :
    request.Gateway.parse method rpc
      (⟨[⟨47, by decide⟩], by decide⟩ : name.Text) = .ok none := rfl


theorem gateway_route_suffix_some_exact (g : request.Gateway) (method target : name.Text)
    (first : Std.U8) (rest : List Std.U8) (suffix : name.Text)
    (pathEnd pathIndex sumLength suffixLength pathLength : Std.Usize)
    (head afterSlash pathOnly discardedPath path pathTail : Slice Std.U8)
    (colon : Std.U8)
    (hsame : g.method = method)
    (htarget : target.val = first :: rest)
    (hfirst : first.val = 47)
    (hsize : target.val.length ≤ 4194304)
    (hloop : request.Gateway.route_loop target (Slice.len target)
      (⟨1, by decide⟩ : Std.Usize) = .ok pathEnd)
    (hsubPrefix : pathEnd - (⟨1, by decide⟩ : Std.Usize) = Result.ok pathIndex)
    (hsplit1 : core.slice.Slice.split_at target (⟨1, by decide⟩ : Std.Usize) =
      .ok (head, afterSlash))
    (hsplit2 : core.slice.Slice.split_at afterSlash pathIndex = .ok (pathOnly, discardedPath))
    (hsuffix : g.suffix = some suffix)
    (hsum : Slice.len suffix + (⟨1, by decide⟩ : Std.Usize) = Result.ok sumLength)
    (hmore : ¬ Slice.len pathOnly ≤ sumLength)
    (hsubSuffix : Slice.len pathOnly - Slice.len suffix = Result.ok suffixLength)
    (hsubPath : suffixLength - (⟨1, by decide⟩ : Std.Usize) = Result.ok pathLength)
    (hcolonIndex : Slice.index_usize pathOnly pathLength = .ok colon)
    (hcolonVal : colon.val = 58)
    (hbytes : request.bytes_match_at pathOnly suffixLength suffix = .ok true)
    (hpathSplit : core.slice.Slice.split_at pathOnly pathLength = .ok (path, pathTail)) :
    request.Gateway.route g method target =
      request.match_gateway_path g.fields path := by
  have heqText : name.Text.Insts.CoreCmpPartialEqText.eq g.method method = .ok true := by
    rw [AuthzProof.textEquality]
    simp [hsame]
  have hne : core.cmp.PartialEq.ne.trait_default
      name.Text.Insts.CoreCmpPartialEqText g.method method = .ok false := by
    unfold core.cmp.PartialEq.ne.trait_default
    simp only [heqText, bind_ok]
    rfl
  have hemp : core.slice.Slice.is_empty target = .ok false := by
    change Result.ok target.val.isEmpty = .ok false
    simp [htarget]
  have hidx : Slice.index_usize target (⟨0, by decide⟩ : Std.Usize) = .ok first := by
    have h0 := Slice.index_usize_of_lt target (⟨0, by decide⟩ : Std.Usize)
      (by simp [htarget])
    simpa [htarget] using h0
  have hfirstEq : first = (⟨47, by decide⟩ : Std.U8) :=
    (AuthzProof.Primitives.uscalar_eq_iff _ _).mpr hfirst
  have hbneFalse : (first != (⟨47, by decide⟩ : Std.U8)) = false := by
    simp [hfirstEq]
  have hcolonEq : colon = (⟨58, by decide⟩ : Std.U8) :=
    (AuthzProof.Primitives.uscalar_eq_iff _ _).mpr hcolonVal
  have hcolonBne : (colon != (⟨58, by decide⟩ : Std.U8)) = false := by
    simp [hcolonEq]
  have hslash : ¬ Slice.len target > (⟨4194304, by decide⟩ : Std.Usize) := by
    show ¬ (4194304 < target.val.length)
    omega
  unfold request.Gateway.route
  simp only [hne, bind_ok, Bool.false_eq_true, ite_false, AuthzProof.textAsBytes,
    hemp, hidx, hbneFalse, ite_true, hslash, hloop, hsubPrefix,
    hsplit1, hsplit2, hsuffix, hsum, hmore, hsubSuffix, hsubPath, hcolonIndex,
    hcolonBne, hbytes, hpathSplit]
  cases hpath : request.match_gateway_path g.fields path with
  | ok result =>
    cases result <;> simp [hpath]
  | fail error => simp [hpath]
  | exhausted => simp [hpath]

theorem gateway_route_suffix_some_accepts_iff (g : request.Gateway)
    (method target : name.Text) (first : Std.U8) (rest : List Std.U8)
    (suffix : name.Text) (pathEnd pathIndex sumLength suffixLength pathLength : Std.Usize)
    (head afterSlash pathOnly discardedPath path pathTail : Slice Std.U8)
    (colon : Std.U8)
    (hsame : g.method = method)
    (htarget : target.val = first :: rest)
    (hfirst : first.val = 47)
    (hsize : target.val.length ≤ 4194304)
    (hloop : request.Gateway.route_loop target (Slice.len target)
      (⟨1, by decide⟩ : Std.Usize) = .ok pathEnd)
    (hsubPrefix : pathEnd - (⟨1, by decide⟩ : Std.Usize) = Result.ok pathIndex)
    (hsplit1 : core.slice.Slice.split_at target (⟨1, by decide⟩ : Std.Usize) =
      .ok (head, afterSlash))
    (hsplit2 : core.slice.Slice.split_at afterSlash pathIndex = .ok (pathOnly, discardedPath))
    (hsuffix : g.suffix = some suffix)
    (hsum : Slice.len suffix + (⟨1, by decide⟩ : Std.Usize) = Result.ok sumLength)
    (hmore : ¬ Slice.len pathOnly ≤ sumLength)
    (hsubSuffix : Slice.len pathOnly - Slice.len suffix = Result.ok suffixLength)
    (hsubPath : suffixLength - (⟨1, by decide⟩ : Std.Usize) = Result.ok pathLength)
    (hcolonIndex : Slice.index_usize pathOnly pathLength = .ok colon)
    (hcolonVal : colon.val = 58)
    (hbytes : request.bytes_match_at pathOnly suffixLength suffix = .ok true)
    (hpathSplit : core.slice.Slice.split_at pathOnly pathLength = .ok (path, pathTail)) :
    (∃ pairs, request.Gateway.route g method target = .ok (some pairs)) ↔
      ∃ pairs, request.match_gateway_path g.fields path = .ok (some pairs) := by
  rw [gateway_route_suffix_some_exact g method target first rest suffix pathEnd pathIndex
    sumLength suffixLength pathLength head afterSlash pathOnly discardedPath path pathTail
    colon hsame htarget hfirst hsize hloop hsubPrefix hsplit1 hsplit2 hsuffix hsum hmore
    hsubSuffix hsubPath hcolonIndex hcolonVal hbytes hpathSplit]


theorem gateway_route_suffix_some_refusal_iff (g : request.Gateway)
    (method target : name.Text) (first : Std.U8) (rest : List Std.U8)
    (suffix : name.Text) (pathEnd pathIndex sumLength suffixLength pathLength : Std.Usize)
    (head afterSlash pathOnly discardedPath path pathTail : Slice Std.U8)
    (colon : Std.U8)
    (hsame : g.method = method)
    (htarget : target.val = first :: rest)
    (hfirst : first.val = 47)
    (hsize : target.val.length ≤ 4194304)
    (hloop : request.Gateway.route_loop target (Slice.len target)
      (⟨1, by decide⟩ : Std.Usize) = .ok pathEnd)
    (hsubPrefix : pathEnd - (⟨1, by decide⟩ : Std.Usize) = Result.ok pathIndex)
    (hsplit1 : core.slice.Slice.split_at target (⟨1, by decide⟩ : Std.Usize) =
      .ok (head, afterSlash))
    (hsplit2 : core.slice.Slice.split_at afterSlash pathIndex = .ok (pathOnly, discardedPath))
    (hsuffix : g.suffix = some suffix)
    (hsum : Slice.len suffix + (⟨1, by decide⟩ : Std.Usize) = Result.ok sumLength)
    (hmore : ¬ Slice.len pathOnly ≤ sumLength)
    (hsubSuffix : Slice.len pathOnly - Slice.len suffix = Result.ok suffixLength)
    (hsubPath : suffixLength - (⟨1, by decide⟩ : Std.Usize) = Result.ok pathLength)
    (hcolonIndex : Slice.index_usize pathOnly pathLength = .ok colon)
    (hcolonVal : colon.val = 58)
    (hbytes : request.bytes_match_at pathOnly suffixLength suffix = .ok true)
    (hpathSplit : core.slice.Slice.split_at pathOnly pathLength = .ok (path, pathTail)) :
    request.Gateway.route g method target = .ok none ↔
      request.match_gateway_path g.fields path = .ok none := by
  rw [gateway_route_suffix_some_exact g method target first rest suffix pathEnd pathIndex
    sumLength suffixLength pathLength head afterSlash pathOnly discardedPath path pathTail
    colon hsame htarget hfirst hsize hloop hsubPrefix hsplit1 hsplit2 hsuffix hsum hmore
    hsubSuffix hsubPath hcolonIndex hcolonVal hbytes hpathSplit]

end GatewayLaws


section Closed

set_option maxRecDepth 8192

private abbrev fieldOne : Std.U32 := ⟨1, by decide⟩
private abbrev fieldTwo : Std.U32 := ⟨2, by decide⟩
private abbrev octet (n : Nat) (fits : n < UScalarTy.U8.size := by decide) : Std.U8 :=
  ⟨n, fits⟩
private abbrev data (xs : List Std.U8)
    (fits : xs.length < UScalarTy.Usize.size := by decide) : Slice Std.U8 :=
  ⟨xs, fits⟩
private abbrev record (fields : List wire.Field)
    (fits : fields.length < UScalarTy.Usize.size := by decide) :
    descriptor.record.Record := ⟨⟨fields, fits⟩⟩

private abbrev emptyData : Slice Std.U8 := data []
private abbrev emptyRecord : descriptor.record.Record := record []
private abbrev oneEmpty : wire.Field := ⟨fieldOne, wire.Value.Bytes emptyData⟩
private abbrev oneVarint : wire.Field := ⟨fieldOne, wire.Value.Varint ⟨0, by decide⟩⟩

private theorem option_reduce :
    descriptor.record.Record.option (record []) fieldOne = .ok (.Ok none) ∧
    descriptor.record.Record.option (record [oneEmpty]) fieldOne =
      .ok (.Ok (some emptyRecord)) ∧
    descriptor.record.Record.option (record [oneEmpty, oneEmpty]) fieldOne =
      .ok (.Err .DuplicateOption) ∧
    descriptor.record.Record.option (record [oneVarint]) fieldOne = .ok (.Ok none) :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem messages_reduce :
    descriptor.record.Record.messages (record [oneEmpty]) fieldOne =
      .ok (.Ok ⟨[emptyRecord], by decide⟩) ∧
    descriptor.record.Record.messages
      (record [⟨fieldOne, wire.Value.Bytes (data [octet 0])⟩]) fieldOne =
      .ok (.Err .MalformedDescriptor) :=
  ⟨rfl, rfl⟩

private abbrev innerField : wire.Field := ⟨fieldTwo, wire.Value.Bytes emptyData⟩
private abbrev innerBytes : Slice Std.U8 := data [octet 18, octet 0]
private abbrev outerField : wire.Field := ⟨fieldOne, wire.Value.Bytes innerBytes⟩

private theorem merged_reduce :
    descriptor.record.Record.merged (record [outerField]) fieldOne =
      .ok (.Ok (record [innerField])) := rfl

private theorem schema_empty_reduce :
    descriptor.schema.Schema.decode (⟨[], by decide⟩ : Slice Std.U8) =
      .ok (.Ok SchemaDecode.emptySchema) := rfl

end Closed

end AuthzProof.ClientGatewayLaws
