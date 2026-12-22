module
public import AuthzProof.Utf8

/-!
Descriptor accessors (§4.2) select by number *and* wire encoding. Earlier
ill-formed strings still fail when a later occurrence supplies a valid value.

The termination claims concern modeled live elements. At the pinned Rust
revision, `Vec::deref` borrows the live slice (`alloc/src/vec/mod.rs:4087`).
`Result::branch` moves the payload or the error and `FromResidual` converts
the error using identity `From` here (`core/src/result.rs:2171–2195`,
`core/src/convert/mod.rs:787`). The empty default borrows no string bytes
(`core/src/str/mod.rs:515`) and its byte copy needs no allocation.

The remaining collection and UTF-8 correspondence premises are those of
`CollectionLaws` and `StringLaws`. In particular, the element-count
invariant justifies each modeled `Vec::push`. Rust also requires the actual
amortized capacity to fit in `isize::MAX` bytes (`alloc/src/raw_vec/mod.rs:524–594`)
and successful allocation when a nonempty text is copied or the vector grows.
The allocator and storage release are outside the live-element model.
-/

@[expose] public section
open Aeneas.Bounded authz
open Aeneas.Bounded.core.slice.iter

namespace AuthzProof.Record

open descriptor.record (Record)

abbrev Answer (α : Type) := core.result.Result α descriptor.RegistrationError

def Payload (field : wire.Field) (number : Std.U32) : Prop :=
  field.number = number ∧ ∃ data, field.value = .Bytes data

instance (field : wire.Field) (number : Std.U32) : Decidable (Payload field number) := by
  obtain ⟨tag, value⟩ := field
  cases value <;> simp [Payload] <;> infer_instance

theorem payload (field : wire.Field) (number : Std.U32) :
    descriptor.record.Field.payload field number = .ok (decide (Payload field number)) := by
  obtain ⟨tag, value⟩ := field
  cases value <;> by_cases h : tag = number <;>
    simp [descriptor.record.Field.payload, h, Payload]

/-- All length-delimited occurrences, in wire order. -/
def occurrences (fields : List wire.Field) (number : Std.U32) : List wire.Field :=
  fields.filter (fun field => decide (Payload field number))

def ByteValue (field : wire.Field) (data : Slice Std.U8) : Prop :=
  field.value = .Bytes data

def ByteFault (field : wire.Field) (error : descriptor.RegistrationError) : Prop :=
  error = .MalformedDescriptor ∧ ¬ ∃ data, ByteValue field data

def TextValue (field : wire.Field) (value : Str) : Prop :=
  ByteValue field value.bytes ∧ Utf8Valid value.bytes.val

def TextFault (field : wire.Field) (error : descriptor.RegistrationError) : Prop :=
  ByteFault field error ∨
    (error = .InvalidUtf8 ∧ ∃ data, ByteValue field data ∧ ¬ Utf8Valid data.val)

theorem bytes_total (field : wire.Field) :
    ∃ result, descriptor.record.bytes field = .ok result ∧
      match result with
      | .Ok data => ByteValue field data
      | .Err error => ByteFault field error := by
  obtain ⟨number, value⟩ := field
  cases value <;>
    first | exact ⟨.Ok _, rfl, rfl⟩
          | exact ⟨.Err .MalformedDescriptor, rfl, ⟨rfl, by simp [ByteValue]⟩⟩

theorem bytes_exact (field : wire.Field) (result : Answer (Slice Std.U8)) :
    descriptor.record.bytes field = .ok result ↔
      match result with
      | .Ok data => ByteValue field data
      | .Err error => ByteFault field error := by
  obtain ⟨number, value⟩ := field
  cases value <;> cases result <;>
    simp [descriptor.record.bytes, ByteValue, ByteFault, eq_comm]

theorem text_total (field : wire.Field) :
    ∃ result, descriptor.record.text field = .ok result ∧
      match result with
      | .Ok value => TextValue field value
      | .Err error => TextFault field error := by
  obtain ⟨result, bytes_read, spec⟩ := bytes_total field
  cases result with
  | Err error =>
    exact ⟨.Err error, by rw [descriptor.record.text, bytes_read]; rfl, .inl spec⟩
  | Ok data =>
    rcases StringBytes.parse_total data with ⟨valid, parsed⟩ | ⟨invalid, _, parsed⟩
    · refine ⟨.Ok ⟨data⟩, ?_, ⟨spec, valid⟩⟩
      simp [descriptor.record.text, bytes_read, core.result.Result.Insts.CoreOpsTry.branch,
        StringBytes.copy, parsed]
    · refine ⟨.Err .InvalidUtf8, ?_, .inr ⟨rfl, data, spec, invalid⟩⟩
      simp [descriptor.record.text, bytes_read, core.result.Result.Insts.CoreOpsTry.branch,
        StringBytes.copy, parsed]

theorem text_exact (field : wire.Field) (result : Answer Str) :
    descriptor.record.text field = .ok result ↔
      match result with
      | .Ok value => TextValue field value
      | .Err error => TextFault field error := by
  constructor
  · intro actual
    obtain ⟨out, observed, spec⟩ := text_total field
    exact Result.ok.inj (observed.symm.trans actual) ▸ spec
  · cases result with
    | Ok value =>
      rintro ⟨data, valid⟩
      simp [descriptor.record.text, (bytes_exact field (.Ok value.bytes)).mpr data,
        core.result.Result.Insts.CoreOpsTry.branch, StringBytes.copy,
        alloc.string.String.from_utf8_ok_iff.mpr (show value.bytes = value.bytes ∧ _ from ⟨rfl,valid⟩)]
    | Err error =>
      rintro (wrong_kind | ⟨rfl, data, spelling, invalid⟩)
      · rw [descriptor.record.text, (bytes_exact field (.Err error)).mpr wrong_kind]
        rfl
      · obtain ⟨_,failed⟩ := StringBytes.failure data invalid
        simp [descriptor.record.text, (bytes_exact field (.Ok data)).mpr spelling,
          core.result.Result.Insts.CoreOpsTry.branch, StringBytes.copy, failed]

private theorem has_runs (xs : List wire.Field) (number : Std.U32) :
    ∃ steps b, steps ≤ xs.length + 1 ∧
      Runs (Record.has_bytes_loop.body number) ⟨xs⟩ steps (.ok b) ∧
      (b = true ↔ ∃ field ∈ xs, Payload field number) := by
  induction xs with
  | nil => exact ⟨1, false, by simp, .done rfl, by simp⟩
  | cons field xs ih =>
    by_cases selected : Payload field number
    · refine ⟨1, true, by simp, .done ?_, by simp [selected]⟩
      simp [Record.has_bytes_loop.body, payload, selected]
    · obtain ⟨steps, b, bound, run, spec⟩ := ih
      refine ⟨steps + 1, b, by simpa using Nat.succ_le_succ bound, .cont ?_ run, ?_⟩
      · simp [Record.has_bytes_loop.body, payload, selected]
      · simpa [List.mem_cons, selected] using spec

theorem has_total (record : Record) (number : Std.U32) :
    ∃ b, Record.has_bytes record number = .ok b ∧
      (b = true ↔ ∃ field ∈ record.fields.val, Payload field number) := by
  obtain ⟨steps, b, bound, run, spec⟩ := has_runs record.fields.val number
  exact ⟨b, run.iterate_eq bound, spec⟩

theorem has_exact (record : Record) (number : Std.U32) (b : Bool) :
    Record.has_bytes record number = .ok b ↔
      (b = true ↔ ∃ field ∈ record.fields.val, Payload field number) := by
  obtain ⟨out, run, spec⟩ := has_total record number
  rw [run, Result.ok.injEq]
  cases out <;> cases b <;> simp_all

private abbrev zeroSize : Std.Usize := ⟨0, by decide⟩
private abbrev oneSize : Std.Usize := ⟨1, by decide⟩

private theorem count_runs (xs : List wire.Field) (number : Std.U32) (count : Std.Usize)
    (fits : count.val + xs.length < UScalarTy.Usize.size) :
    ∃ out, Runs (fun (iter, n) => Record.count_bytes_loop.body number iter n)
      (⟨xs⟩, count) (xs.length + 1) (.ok out) ∧
      out.val = count.val + (occurrences xs number).length := by
  induction xs generalizing count with
  | nil => exact ⟨count, .done rfl, rfl⟩
  | cons field xs ih =>
    by_cases selected : Payload field number
    · have room : count.val + 1 < UScalarTy.Usize.size := by
        simp only [List.length_cons] at fits
        omega
      let next : Std.Usize := ⟨count.val + 1, room⟩
      have step : count + oneSize = Result.ok next := UScalar.add_of_lt count oneSize room
      obtain ⟨out, run, spec⟩ := ih next (by
        simp only [next, List.length_cons] at *
        omega)
      refine ⟨out, .cont ?_ run, ?_⟩
      · simp [Record.count_bytes_loop.body, payload, selected, step]
      · simp only [occurrences, List.filter_cons, selected, decide_true, ite_true,
          List.length_cons, next] at *
        omega
    · obtain ⟨out, run, spec⟩ := ih count (by
        simp only [List.length_cons] at fits
        omega)
      exact ⟨out, .cont (by simp [Record.count_bytes_loop.body, payload, selected]) run,
        by simpa [occurrences, selected] using spec⟩

theorem count_total (record : Record) (number : Std.U32) :
    ∃ count, Record.count_bytes record number = .ok count ∧
      count.val = (occurrences record.fields.val number).length := by
  obtain ⟨count, run, spec⟩ := count_runs record.fields.val number zeroSize
    (by simpa using record.fields.bound)
  exact ⟨count, run.iterate_eq (Nat.le_refl _), by simpa using spec⟩

theorem count_exact (record : Record) (number : Std.U32) (count : Std.Usize) :
    Record.count_bytes record number = .ok count ↔
      count.val = (occurrences record.fields.val number).length := by
  obtain ⟨out, run, spec⟩ := count_total record number
  rw [run, Result.ok.injEq, ← spec]
  exact ⟨fun h => h.symm ▸ rfl, fun h => UScalar.val_inj h.symm⟩

theorem count_bound {record : Record} {number : Std.U32} {count : Std.Usize}
    (read : Record.count_bytes record number = .ok count) : count.val ≤ record.fields.val.length :=
  (count_exact ..).mp read ▸ List.length_filter_le ..

/-- One verdict for a selected field, before any scalar default is applied. -/
def TextReading (field : wire.Field) (answer : Answer Str) : Prop :=
  match answer with
  | .Ok value => TextValue field value
  | .Err error => TextFault field error

/-- A complete, ordered list of values, or a fault with every preceding
occurrence readable. There is no restriction on the suffix after the fault. -/
inductive Readings (read : wire.Field → Answer α → Prop) :
    List wire.Field → Answer (List α) → Prop
  | nil : Readings read [] (.Ok [])
  | keep (head : read field (.Ok value)) (tail : Readings read fields (.Ok values)) :
      Readings read (field :: fields) (.Ok (value :: values))
  | first (head : read field (.Err error)) :
      Readings read (field :: fields) (.Err error)
  | later (head : read field (.Ok value)) (tail : Readings read fields (.Err error)) :
      Readings read (field :: fields) (.Err error)

def FirstFault (read : wire.Field → Answer α → Prop) (fields : List wire.Field)
    (error : descriptor.RegistrationError) : Prop :=
  ∃ before field after values, fields = before ++ field :: after ∧
    Readings read before (.Ok values) ∧ read field (.Err error)

theorem Readings.firstFault_iff {read : wire.Field → Answer α → Prop} {fields error} :
    Readings read fields (.Err error) ↔ FirstFault read fields error := by
  constructor
  · intro h
    induction fields with
    | nil => cases h
    | cons field fields ih =>
      cases h with
      | first bad => exact ⟨[], field, fields, [], rfl, .nil, bad⟩
      | later good tail =>
        obtain ⟨before, bad, after, values, rfl, earlier, fault⟩ := ih tail
        exact ⟨field :: before, bad, after, _ :: values, rfl, .keep good earlier, fault⟩
  · rintro ⟨before, field, after, values, rfl, earlier, fault⟩
    induction before generalizing values with
    | nil => exact .first fault
    | cons head before ih =>
      cases earlier with
      | keep good rest => exact .later good (ih _ rest)

theorem Readings.length_eq {read : wire.Field → Answer α → Prop} {fields values}
    (h : Readings read fields (.Ok values)) : values.length = fields.length := by
  induction fields generalizing values with
  | nil => cases h; rfl
  | cons field fields ih =>
    cases h with
    | keep _ tail => simp [ih tail]

theorem Readings.atIndex {read : wire.Field → Answer α → Prop} {fields values}
    (h : Readings read fields (.Ok values)) {i : Nat} {field : wire.Field} {value : α}
    (source : fields[i]? = some field) (target : values[i]? = some value) :
    read field (.Ok value) := by
  induction fields generalizing values i with
  | nil => simp at source
  | cons f fields ih =>
    cases h with
    | keep head tail =>
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at source target
        exact source ▸ target ▸ head
      | succ i => exact ih tail source target

private theorem Readings.unique {read : wire.Field → Answer α → Prop}
    (single : ∀ ⦃f a b⦄, read f a → read f b → a = b)
    {fields a b} (left : Readings read fields a) (right : Readings read fields b) : a = b := by
  induction fields generalizing a b with
  | nil => cases left; cases right; rfl
  | cons field fields ih =>
    cases left with
    | keep head tail =>
      cases right with
      | keep other rest =>
        cases single head other
        cases ih tail rest
        rfl
      | first other => cases single head other
      | later _ rest => cases ih tail rest
    | first head =>
      cases right with
      | keep other _ | later other _ => cases single head other
      | first other => cases single head other; rfl
    | later head tail =>
      cases right with
      | keep _ rest => cases ih tail rest
      | later _ rest => exact ih tail rest
      | first other => cases single head other

def Meaning (read : wire.Field → Answer α → Prop) (output : List α → β → Prop)
    (fields : List wire.Field) (answer : Answer β) : Prop :=
  match answer with
  | .Ok out => ∃ values, Readings read fields (.Ok values) ∧ output values out
  | .Err error => FirstFault read fields error

private theorem Meaning.unique {read : wire.Field → Answer α → Prop}
    {output : List α → β → Prop} {fields a b}
    (left : Meaning read output fields a) (right : Meaning read output fields b)
    (single : ∀ ⦃f a b⦄, read f a → read f b → a = b)
    (determined : ∀ ⦃values a b⦄, output values a → output values b → a = b) :
    a = b := by
  cases a with
  | Ok a =>
    obtain ⟨as, ha, outa⟩ := left
    cases b with
    | Ok b =>
      obtain ⟨bs, hb, outb⟩ := right
      have same := core.result.Result.Ok.inj (ha.unique single hb)
      exact congrArg core.result.Result.Ok (determined outa (same ▸ outb))
    | Err b =>
      cases ha.unique single (Readings.firstFault_iff.mpr right)
  | Err a =>
    have ha := Readings.firstFault_iff.mpr left
    cases b with
    | Ok b =>
      obtain ⟨_, hb, _⟩ := right
      cases ha.unique single hb
    | Err b =>
      exact congrArg core.result.Result.Err
        (core.result.Result.Err.inj (ha.unique single (Readings.firstFault_iff.mpr right)))

private theorem text_reading_unique {field : wire.Field} {a b : Answer Str}
    (left : TextReading field a) (right : TextReading field b) : a = b :=
  Result.ok.inj (((text_exact field a).mpr left).symm.trans
    ((text_exact field b).mpr right))

/-- Relate an actual iterator body to the readings of the selected suffix.
`InState` associates the generated accumulator with the values read so far.
The length budget puts a bound on every intermediate accumulator extension. -/
theorem scan
    {read : wire.Field → Answer α → Prop} {output : List α → β → Prop}
    {body : Iter wire.Field × σ → Result (ControlFlow (Iter wire.Field × σ) (Answer β))}
    {InState : σ → List α → Prop} (number : Std.U32)
    (kind : ∀ field, ∃ answer, read field answer)
    (finish : ∀ {acc seen}, InState acc seen →
      ∃ out, body (⟨[]⟩, acc) = .ok (.done (.Ok out)) ∧ output seen out)
    (skip : ∀ {field xs acc}, ¬ Payload field number →
      body (⟨field :: xs⟩, acc) = .ok (.cont (⟨xs⟩, acc)))
    (accept : ∀ {field xs acc seen value}, Payload field number →
      read field (.Ok value) → InState acc seen → seen.length + 1 < UScalarTy.Usize.size →
      ∃ next, body (⟨field :: xs⟩, acc) = .ok (.cont (⟨xs⟩, next)) ∧
        InState next (seen ++ [value]))
    (refuse : ∀ {field xs acc error}, Payload field number → read field (.Err error) →
      body (⟨field :: xs⟩, acc) = .ok (.done (.Err error)))
    (xs : List wire.Field) (acc : σ) (seen : List α) (inv : InState acc seen)
    (fits : seen.length + xs.length < UScalarTy.Usize.size) :
    ∃ steps answer, steps ≤ xs.length + 1 ∧ Runs body (⟨xs⟩, acc) steps (.ok answer) ∧
      Meaning read (fun values out => output (seen ++ values) out)
        (occurrences xs number) answer := by
  induction xs generalizing acc seen with
  | nil =>
    obtain ⟨out, done, spec⟩ := finish inv
    exact ⟨1, .Ok out, by simp, .done done, [], .nil, by simpa⟩
  | cons field xs ih =>
    by_cases selected : Payload field number
    · obtain ⟨answer, spec⟩ := kind field
      have room : seen.length + 1 < UScalarTy.Usize.size := by
        simp only [List.length_cons] at fits
        omega
      cases answer with
      | Err error =>
        refine ⟨1, .Err error, by simp, .done (refuse selected spec), ?_⟩
        apply Readings.firstFault_iff.mp
        simpa [occurrences, selected] using
          (Readings.first spec : Readings read (field :: occurrences xs number) (.Err error))
      | Ok value =>
        obtain ⟨next, step, nextInv⟩ := accept selected spec inv room
        have remainingFits : (seen ++ [value]).length + xs.length < UScalarTy.Usize.size := by
          simp only [List.length_append, List.length_cons, List.length_nil] at fits ⊢
          omega
        obtain ⟨steps, answer, bound, run, meaning⟩ := ih next _ nextInv remainingFits
        refine ⟨steps + 1, answer, by simpa using Nat.succ_le_succ bound, .cont step run, ?_⟩
        cases answer with
        | Err error =>
          apply Readings.firstFault_iff.mp
          simpa [occurrences, selected] using
            Readings.later spec (Readings.firstFault_iff.mpr meaning)
        | Ok out =>
          obtain ⟨values, reads, spec'⟩ := meaning
          refine ⟨value :: values, ?_, ?_⟩
          · simpa [occurrences, selected] using Readings.keep spec reads
          · simpa [List.append_assoc] using spec'
    · obtain ⟨steps, answer, bound, run, meaning⟩ := ih acc seen inv (by
        simp only [List.length_cons] at fits
        omega)
      exact ⟨steps + 1, answer, by simpa using Nat.succ_le_succ bound,
        .cont (skip selected) run, by simpa [occurrences, selected] using meaning⟩

def Integers (fields : List wire.Field) (number : Std.U32) : List Std.U64 :=
  fields.filterMap fun f => match f.value with
    | .Varint n => if f.number = number then some n else none
    | _ => none

def StringMeaning (record : Record) (number : Std.U32) (answer : Answer Str) : Prop :=
  Meaning TextReading (fun values out => out = values.getLast?.getD (Str.ofBytes []))
    (occurrences record.fields.val number) answer

def StringsMeaning (record : Record) (number : Std.U32)
    (answer : Answer (alloc.vec.Vec Str)) : Prop :=
  Meaning TextReading (fun values out => out.val = values)
    (occurrences record.fields.val number) answer

theorem StringMeaning.valid {r number s} (h : StringMeaning r number (.Ok s)) :
    Utf8Valid s.bytes.val := by
  obtain ⟨values, read, rfl⟩ := h
  generalize occurrences r.fields.val number = fields at read
  induction fields generalizing values with
  | nil => cases read; exact .nil
  | cons f fields ih =>
    cases read with
    | @keep _ v _ vs head tail =>
      cases vs with
      | nil => exact (show TextValue f v from head).2
      | cons x xs => simpa using ih _ tail

private theorem integer_runs (number : Std.U32) (xs : List wire.Field) (prior : List Std.U64) :
    Runs (fun (it, value) => Record.integer_loop.body number it value)
      (⟨xs⟩, prior.getLast?) (xs.length + 1) (.ok (prior ++ Integers xs number).getLast?) := by
  induction xs generalizing prior with
  | nil =>
    simp only [Integers, List.filterMap_nil, List.append_nil]
    exact .done rfl
  | cons field xs ih =>
    by_cases h : field.number = number
    · cases hv : field.value with
      | Varint n =>
        have more := ih (prior ++ [n])
        simp only [List.getLast?_concat, List.append_assoc, List.singleton_append] at more
        refine Runs.cont (x' := (⟨xs⟩, some n)) (by simp [Record.integer_loop.body, h, hv]) ?_
        simpa [Integers, h, hv] using more
      | _ =>
        refine Runs.cont (x' := (⟨xs⟩, prior.getLast?)) (by simp [Record.integer_loop.body, h, hv]) ?_
        simpa [Integers, hv] using ih prior
    · refine Runs.cont (x' := (⟨xs⟩, prior.getLast?)) (by simp [Record.integer_loop.body, h]) ?_
      cases hv : field.value <;> simpa [Integers, h, hv] using ih prior

theorem integer_total (record : Record) (number : Std.U32) :
    Record.integer record number = .ok (Integers record.fields.val number).getLast? :=
  (integer_runs number record.fields.val []).iterate_eq (Nat.le_refl _)

theorem number_total (record : Record) (number : Std.U32) :
    Record.number record number =
      .ok ((Integers record.fields.val number).getLast?.getD ⟨0, by decide⟩) := by
  rw [Record.number, integer_total]
  cases (Integers record.fields.val number).getLast? <;> rfl

theorem string_total (record : Record) (number : Std.U32) :
    ∃ answer, Record.string record number = .ok answer ∧ StringMeaning record number answer := by
  let empty : Str := Str.ofBytes []
  have runs := scan (read := TextReading)
    (body := fun (iter, acc) => Record.string_loop.body number iter acc)
    (output := fun values out => out = values.getLast?.getD empty)
    (InState := fun acc seen => acc = seen.getLast?.getD empty) number
    (xs := record.fields.val) (acc := empty) (seen := [])
    (inv := rfl) (fits := by simpa using record.fields.bound)
  obtain ⟨steps, answer, bound, run, spec⟩ := runs (by
    intro field
    exact (text_total field).imp fun _ h => h.2) (by
    intro acc seen inv
    exact ⟨acc, rfl, inv⟩) (by
    intro field xs acc selected
    simp [Record.string_loop.body, payload, selected]) (by
    intro field xs acc seen value selected good _ _
    refine ⟨value, ?_, by simp⟩
    simp [Record.string_loop.body, payload, selected, (text_exact field (.Ok value)).mpr good,
      core.result.Result.Insts.CoreOpsTry.branch]) (by
    intro field xs acc error selected bad
    simp [Record.string_loop.body, payload, selected, (text_exact field (.Err error)).mpr bad]
    rfl)
  exact ⟨answer, run.iterate_eq bound, spec⟩

theorem strings_total (record : Record) (number : Std.U32) :
    ∃ answer, Record.strings record number = .ok answer ∧ StringsMeaning record number answer := by
  have runs := scan (read := TextReading)
    (body := fun (iter, acc) => Record.strings_loop.body number iter acc)
    (output := fun values out => out.val = values)
    (InState := fun acc seen => acc.val = seen) number
    (xs := record.fields.val) (acc := alloc.vec.Vec.new Str) (seen := [])
    (inv := rfl) (fits := by simpa using record.fields.bound)
  obtain ⟨steps, answer, bound, run, spec⟩ := runs (by
    intro field
    exact (text_total field).imp fun _ h => h.2) (by
    intro acc seen inv
    exact ⟨acc, rfl, inv⟩) (by
    intro field xs acc selected
    simp [Record.strings_loop.body, payload, selected]) (by
    intro field xs acc seen value selected good inv room
    have capacity : acc.val.length + 1 < UScalarTy.Usize.size := by rw [inv]; exact room
    let next : alloc.vec.Vec Str := ⟨acc.val ++ [value], by simpa using capacity⟩
    have pushed : acc.push value = Result.ok next := alloc.vec.Vec.push_eq_ok_iff.mpr rfl
    refine ⟨next, ?_, ?_⟩
    · simp [Record.strings_loop.body, payload, selected, (text_exact field (.Ok value)).mpr good,
        core.result.Result.Insts.CoreOpsTry.branch, pushed]
    · change acc.val ++ [value] = seen ++ [value]
      rw [inv]) (by
    intro field xs acc error selected bad
    simp [Record.strings_loop.body, payload, selected, (text_exact field (.Err error)).mpr bad]
    rfl)
  exact ⟨answer, run.iterate_eq bound, spec⟩

private theorem exact_of_total {call : Result α} {spec : α → Prop}
    (total : ∃ answer, call = .ok answer ∧ spec answer)
    (unique : ∀ ⦃a b⦄, spec a → spec b → a = b) (answer : α) :
    call = .ok answer ↔ spec answer := by
  obtain ⟨out, observed, valid⟩ := total
  rw [observed, Result.ok.injEq]
  exact ⟨fun same => same ▸ valid, unique valid⟩

theorem integer_exact (record : Record) (number : Std.U32) (answer : Option Std.U64) :
    Record.integer record number = .ok answer ↔
      (Integers record.fields.val number).getLast? = answer := by
  rw [integer_total, Result.ok.injEq]

/-- Absence is an optional result only for a physically absent tag. A
present zero yields `some 0` when it is the last readable occurrence. -/
theorem integer_none_iff (record : Record) (number : Std.U32) :
    Record.integer record number = .ok none ↔
      Integers record.fields.val number = [] := by
  rw [integer_exact, List.getLast?_eq_none_iff]

theorem number_exact (record : Record) (number : Std.U32) (answer : Std.U64) :
    Record.number record number = .ok answer ↔
      (Integers record.fields.val number).getLast?.getD ⟨0, by decide⟩ = answer := by
  rw [number_total, Result.ok.injEq]

theorem string_exact (record : Record) (number : Std.U32) (answer : Answer Str) :
    Record.string record number = .ok answer ↔ StringMeaning record number answer :=
  exact_of_total (string_total record number)
    (by
      intro _ _ left right
      unfold StringMeaning at left right
      exact Meaning.unique left right (fun _ _ _ h k => text_reading_unique h k)
        (fun _ _ _ h k => h.trans k.symm)) answer

theorem strings_exact (record : Record) (number : Std.U32)
    (answer : Answer (alloc.vec.Vec Str)) :
    Record.strings record number = .ok answer ↔ StringsMeaning record number answer :=
  exact_of_total (strings_total record number)
    (by
      intro _ _ left right
      unfold StringsMeaning at left right
      exact Meaning.unique left right (fun _ _ _ h k => text_reading_unique h k)
        (fun _ _ _ h k => Slice.val_inj (h.trans k.symm))) answer

theorem strings_length {record : Record} {number : Std.U32} {values : alloc.vec.Vec Str}
    (read : Record.strings record number = .ok (.Ok values)) :
    values.val.length = (occurrences record.fields.val number).length := by
  obtain ⟨_, readings, out⟩ := (strings_exact ..).mp read
  rw [out]
  exact readings.length_eq

theorem strings_bound {record : Record} {number : Std.U32} {values : alloc.vec.Vec Str}
    (read : Record.strings record number = .ok (.Ok values)) :
    values.val.length ≤ record.fields.val.length :=
  strings_length read ▸ List.length_filter_le ..

theorem strings_atIndex {record : Record} {number : Std.U32} {values : alloc.vec.Vec Str}
    (read : Record.strings record number = .ok (.Ok values)) {i : Nat}
    {field : wire.Field} {value : Str}
    (source : (occurrences record.fields.val number)[i]? = some field)
    (target : values.val[i]? = some value) :
    field.value = .Bytes value.bytes ∧ Utf8Valid value.bytes.val := by
  obtain ⟨_, readings, out⟩ := (strings_exact ..).mp read
  rw [out] at target
  exact readings.atIndex source target

private abbrev fieldOne : Std.U32 := ⟨1, by decide⟩
private abbrev fieldTwo : Std.U32 := ⟨2, by decide⟩
private abbrev scalar (n : Nat) (fits : n < UScalarTy.U64.size := by decide) : Std.U64 := ⟨n, fits⟩
private abbrev octet (n : Nat) (fits : n < UScalarTy.U8.size := by decide) : Std.U8 := ⟨n, fits⟩
private abbrev data (xs : List Std.U8) (fits : xs.length < UScalarTy.Usize.size := by decide) :
    Slice Std.U8 := ⟨xs, fits⟩
private abbrev sample (xs : List wire.Field) (fits : xs.length < UScalarTy.Usize.size := by decide) :
    Record := ⟨⟨xs, fits⟩⟩

private theorem empty_reduce :
    let record := sample []
    (Record.has_bytes record fieldOne, Record.count_bytes record fieldOne, Record.integer record fieldOne,
      Record.number record fieldOne, Record.string record fieldOne, Record.strings record fieldOne) =
    (.ok false, .ok zeroSize, .ok none, .ok (scalar 0), .ok (.Ok (Str.ofBytes [])),
      .ok (.Ok ⟨[], by decide⟩)) := rfl

private theorem mixed_tags_reduce :
    let record := sample [⟨fieldOne, .Bytes (data [])⟩, ⟨fieldOne, .Varint (scalar 9)⟩]
    (Record.has_bytes record fieldOne, Record.count_bytes record fieldOne,
      Record.integer record fieldOne, Record.number record fieldOne) =
    (.ok true, .ok oneSize, .ok (some (scalar 9)), .ok (scalar 9)) := rfl

private theorem last_zero_reduce :
    let record := sample [⟨fieldOne, .Varint (scalar 9)⟩, ⟨fieldTwo, .Bytes (data [])⟩,
      ⟨fieldOne, .Varint (scalar 0)⟩]
    (Record.has_bytes record fieldOne, Record.count_bytes record fieldOne,
      Record.integer record fieldOne, Record.number record fieldOne) =
    (.ok false, .ok zeroSize, .ok (some (scalar 0)), .ok (scalar 0)) := rfl

private theorem bytes_do_not_decode_reduce :
    let bad := data [octet 0x80]
    let field : wire.Field := ⟨fieldOne, .Bytes bad⟩
    (descriptor.record.bytes field, descriptor.record.text field) =
    (.ok (.Ok bad), .ok (.Err .InvalidUtf8)) := rfl

private theorem wrong_kind_reduce :
    -- FileDescriptorProto.name (field 1) carried as a varint: 08 00.
    let field : wire.Field := ⟨fieldOne, .Varint (scalar 0)⟩
    (descriptor.record.bytes field, descriptor.record.text field,
      Record.string (sample [field]) fieldOne) =
    (.ok (.Err .MalformedDescriptor), .ok (.Err .MalformedDescriptor),
      .ok (.Ok (Str.ofBytes []))) := rfl

private theorem invalid_utf8_then_valid_reduce :
    let record := sample [⟨fieldOne, .Bytes (data [octet 0x80])⟩,
      ⟨fieldOne, .Bytes (data [octet 0x61])⟩]
    (Record.string record fieldOne, Record.strings record fieldOne) =
    (.ok (.Err .InvalidUtf8), .ok (.Err .InvalidUtf8)) := rfl

private theorem fault_order_reduce :
    let malformed : wire.Field := ⟨fieldOne, .Varint (scalar 0)⟩
    let invalid : wire.Field := ⟨fieldOne, .Bytes (data [octet 0x80])⟩
    let valid : wire.Field := ⟨fieldOne, .Bytes (data [])⟩
    let firstKind := sample [malformed, invalid, valid]
    let firstUtf8 := sample [invalid, malformed, valid]
    (Record.string firstKind fieldOne, Record.strings firstKind fieldOne,
      Record.string firstUtf8 fieldOne, Record.strings firstUtf8 fieldOne) =
    (.ok (.Err .InvalidUtf8), .ok (.Err .InvalidUtf8),
      .ok (.Err .InvalidUtf8), .ok (.Err .InvalidUtf8)) := rfl

private theorem duplicates_and_empty_reduce :
    -- Distinct valid spellings of "é"; preserve both, including repeated bytes.
    let composed := data [octet 0xC3, octet 0xA9]
    let decomposed := data [octet 0x65, octet 0xCC, octet 0x81]
    let blank := data []
    let record := sample [⟨fieldOne, .Bytes composed⟩, ⟨fieldTwo, .Varint (scalar 3)⟩,
      ⟨fieldOne, .Bytes decomposed⟩, ⟨fieldOne, .Bytes composed⟩, ⟨fieldOne, .Bytes blank⟩]
    (Record.has_bytes record fieldOne, Record.count_bytes record fieldOne,
      Record.string record fieldOne, Record.strings record fieldOne) =
    (.ok true, .ok ⟨4, by decide⟩, .ok (.Ok ⟨blank⟩),
      .ok (.Ok ⟨[⟨composed⟩, ⟨decomposed⟩, ⟨composed⟩, ⟨blank⟩], by decide⟩)) := rfl

#reduce Record.strings (sample [⟨fieldOne, .Bytes (data [octet 65])⟩,
  ⟨fieldOne, .Bytes (data [])⟩, ⟨fieldOne, .Bytes (data [octet 65])⟩]) fieldOne
#reduce Record.string (sample [⟨fieldOne, .Bytes (data [octet 0x80])⟩,
  ⟨fieldOne, .Bytes (data [])⟩]) fieldOne

#print axioms bytes_total
#print axioms bytes_exact
#print axioms text_total
#print axioms text_exact
#print axioms has_total
#print axioms has_exact
#print axioms count_total
#print axioms count_exact
#print axioms count_bound
#print axioms Readings.firstFault_iff
#print axioms Readings.length_eq
#print axioms Readings.atIndex
#print axioms integer_total
#print axioms integer_exact
#print axioms integer_none_iff
#print axioms number_total
#print axioms number_exact
#print axioms string_total
#print axioms string_exact
#print axioms strings_total
#print axioms strings_exact
#print axioms strings_length
#print axioms strings_bound
#print axioms strings_atIndex
#print axioms empty_reduce
#print axioms mixed_tags_reduce
#print axioms last_zero_reduce
#print axioms bytes_do_not_decode_reduce
#print axioms wrong_kind_reduce
#print axioms invalid_utf8_then_valid_reduce
#print axioms fault_order_reduce
#print axioms duplicates_and_empty_reduce

end AuthzProof.Record
