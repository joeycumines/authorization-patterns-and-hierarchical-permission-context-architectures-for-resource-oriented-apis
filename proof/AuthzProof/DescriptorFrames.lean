module
public import AuthzProof.Record
public import AuthzProof.Frame

/-! §4.2. The first read of the descriptor set and the selection, merging
and rejection of embedded messages, starting at untrusted wire bytes. -/

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.DescriptorFrames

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

end Closed

#print axioms RecordParse.exact
#print axioms RecordOption.exact
#print axioms RecordMessages.exact
#print axioms RecordMerged.exact
end AuthzProof.DescriptorFrames
