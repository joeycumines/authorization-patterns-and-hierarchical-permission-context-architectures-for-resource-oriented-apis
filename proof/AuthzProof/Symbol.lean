module
public import AuthzProof.Record
public import AuthzProof.Lookup
public import AuthzProof.Text

/-!
Protobuf descriptor symbols (§4.2). The grammar describes whole components;
the bounded-run proof connects it to the actual byte iterator.

At the pinned Rust revision, shared-slice `IntoIterator` calls `Iter::new`,
which records the live slice's start and end. For these nonzero-size
elements, `next` compares the pointers and advances by one only when they
differ (`core/src/slice/iter.rs:23,99` and `iter/macros.rs:157`).

The nonempty branch justifies indexing at zero. `str::split_at` checks
both range and UTF-8 validity of the cut. A leading ASCII dot is a
whole scalar and has width one. The suffix copy cannot exceed the
input vector. Allocation success for nonempty copies and the general
translation correspondence remain outside the Lean model.
-/

@[expose] public section
open Aeneas.Bounded authz
open Aeneas.Bounded.core.slice.iter

namespace AuthzProof.Symbol

abbrev octet (n : Nat) (fits : n < UScalarTy.U8.size := by decide) : Std.U8 :=
  ⟨n, fits⟩

def Letter (b : Std.U8) : Prop :=
  (65 ≤ b.val ∧ b.val ≤ 90) ∨ (97 ≤ b.val ∧ b.val ≤ 122) ∨ b.val = 95

def Digit (b : Std.U8) : Prop :=
  48 ≤ b.val ∧ b.val ≤ 57

def ComponentTail (bytes : List Std.U8) : Prop :=
  ∀ b ∈ bytes, Letter b ∨ Digit b

def Component : List Std.U8 → Prop
  | [] => False
  | b :: rest => Letter b ∧ ComponentTail rest

def separator (qualified : Bool) (b : Std.U8) : Bool :=
  qualified && decide (b = octet 46)

def Components (qualified : Bool) (bytes : List Std.U8) : List (List Std.U8) :=
  bytes.splitOnP (separator qualified)

def IdentifierBytes (bytes : List Std.U8) (qualified : Bool) : Prop :=
  ∀ part ∈ Components qualified bytes, Component part

def Identifier (t : Str) (qualified : Bool) : Prop :=
  IdentifierBytes t.bytes.val qualified

theorem identifier_local (t : Str) : Identifier t false ↔ Component t.bytes.val := by
  have unsplit : Components false t.bytes.val = [t.bytes.val] :=
    List.splitOnP_eq_singleton (fun _ _ => rfl)
  simp [Identifier, IdentifierBytes, unsplit]

theorem identifier_qualified (t : Str) :
    Identifier t true ↔ ∀ part ∈ t.bytes.val.splitOnP (fun b => decide (b = octet 46)),
      Component part := by
  rfl

private theorem byte_le (a b : Std.U8) : a ≤ b ↔ a.val ≤ b.val := Iff.rfl
private theorem byte_lt (a b : Std.U8) : a < b ↔ a.val < b.val := Iff.rfl

theorem letter (b : Std.U8) :
    ∃ out, descriptor.schema.letter b = .ok out ∧ (out = true ↔ Letter b) := by
  unfold descriptor.schema.letter
  simp only [byte_le]
  by_cases underscore : b.val = 95
  · have eq : b = octet 95 := UScalar.val_inj underscore
    subst b
    exact ⟨true, rfl, by simp [Letter]⟩
  by_cases lower : 97 ≤ b.val <;> by_cases upper : 65 ≤ b.val <;>
    by_cases lowerEnd : b.val ≤ 122 <;> by_cases upperEnd : b.val ≤ 90 <;>
    simp only [lower, upper, lowerEnd, upperEnd, ite_true, ite_false] <;>
    first
    | refine ⟨true, rfl, ?_⟩
      simp [Letter] <;> omega
    | split
      · contradiction
      · refine ⟨false, rfl, ?_⟩
        simp [Letter] <;> omega

/-- On a suffix, only the first component may already have its leading byte. -/
private def Remaining (q first : Bool) (xs : List Std.U8) : Prop :=
  ∃ part rest, Components q xs = part :: rest ∧
    (if first then Component part else ComponentTail part) ∧
    ∀ p ∈ rest, Component p

private theorem remaining_at {q first : Bool} {xs part : List Std.U8}
    {rest : List (List Std.U8)} (h : Components q xs = part :: rest) :
    Remaining q first xs ↔ (if first then Component part else ComponentTail part) ∧
      ∀ p ∈ rest, Component p := by
  constructor
  · rintro ⟨p, ps, eq, legal, others⟩
    obtain ⟨rfl, rfl⟩ := List.cons.inj (eq.symm.trans h)
    exact ⟨legal, others⟩
  · exact fun ⟨legal, others⟩ => ⟨part, rest, h, legal, others⟩

private theorem remaining_first (q : Bool) (xs : List Std.U8) :
    Remaining q true xs ↔ IdentifierBytes xs q := by
  have nonempty : Components q xs ≠ [] := List.splitOnP_ne_nil (separator q) xs
  cases h : Components q xs with
  | nil => exact (nonempty h).elim
  | cons part rest => simp [remaining_at h, IdentifierBytes, h]

private theorem remaining_empty (q first : Bool) : Remaining q first [] ↔ first = false := by
  have pieces : Components q [] = [[]] := List.splitOnP_nil
  cases first <;> simp [remaining_at pieces, Component, ComponentTail]

private theorem remaining_cons (q first : Bool) (b : Std.U8) (xs : List Std.U8) :
    Remaining q first (b :: xs) ↔
      if q = true ∧ b = octet 46 then first = false ∧ Remaining q true xs
      else (Letter b ∨ first = false ∧ Digit b) ∧ Remaining q false xs := by
  have nonempty : Components q xs ≠ [] := List.splitOnP_ne_nil (separator q) xs
  have splitHead := List.splitOnP_cons_eq_ite_modifyHead (p := separator q) b xs
  change Components q (b :: xs) =
    (if separator q b then [] :: Components q xs
      else (Components q xs).modifyHead (List.cons b)) at splitHead
  by_cases sep : q = true ∧ b = octet 46
  · have isSep : separator q b = true := by simpa [separator] using sep
    have pieces : Components q (b :: xs) = [] :: Components q xs :=
      splitHead.trans (ite_eq_left isSep)
    rw [ite_eq_left sep, remaining_at pieces, remaining_first]
    cases first <;> simp [Component, ComponentTail, IdentifierBytes]
  · have notSep : separator q b = false := by simpa [separator] using sep
    cases h : Components q xs with
    | nil => exact (nonempty h).elim
    | cons part rest =>
      have pieces : Components q (b :: xs) = (b :: part) :: rest := by
        simp [splitHead, notSep, h, List.modifyHead]
      rw [ite_eq_right sep, remaining_at pieces, remaining_at h]
      cases first <;> simp [Component, ComponentTail, and_assoc]

private abbrev idStep (q : Bool) :=
  fun (iter, first) => descriptor.schema.identifier_loop.body q iter first

private theorem separator_step (q first : Bool) (b : Std.U8) (xs : List Std.U8)
    (sep : q = true ∧ b = octet 46) :
    idStep q (⟨b :: xs⟩, first) =
      .ok (if first then .done false else .cont (⟨xs⟩, true)) := by
  rcases sep with ⟨rfl, rfl⟩
  cases first <;> rfl

private theorem component_step (q first : Bool) (b : Std.U8) (xs : List Std.U8)
    (notSep : ¬ (q = true ∧ b = octet 46)) :
    let allowed := Letter b ∨ first = false ∧ Digit b
    (allowed ∧ idStep q (⟨b :: xs⟩, first) = .ok (.cont (⟨xs⟩, false))) ∨
      (¬ allowed ∧ idStep q (⟨b :: xs⟩, first) = .ok (.done false)) := by
  obtain ⟨out, checked, spec⟩ := letter b
  have step : idStep q (⟨b :: xs⟩, first) =
      (if out then .ok (.cont (⟨xs⟩, false))
        else if first then .ok (.done false)
        else if b.val < 48 then .ok (.done false)
        else if 57 < b.val then .ok (.done false)
        else .ok (.cont (⟨xs⟩, false))) := by
    cases q <;>
      simp_all only [idStep, descriptor.schema.identifier_loop.body, IteratorSliceIter.next_cons,
        bind_ok, Bool.false_eq_true, ite_false, ite_true, true_and, false_and, not_false_eq_true,
        byte_lt]
  dsimp only
  rw [step]
  cases out
  · have notLetter : ¬ Letter b := by simpa using spec.symm
    by_cases low : b.val < 48 <;> by_cases high : 57 < b.val <;> cases first <;>
      simp only [notLetter, false_or, Bool.false_eq_true, Bool.true_eq_false, ite_false,
        ite_true, low, high, Digit, true_and, false_and, not_false_eq_true, and_true] <;>
      omega
  · exact .inl ⟨.inl (spec.mp rfl), rfl⟩

private theorem identifier_runs (q : Bool) (xs : List Std.U8) (first : Bool) :
    ∃ steps out, steps ≤ xs.length + 1 ∧ Runs (idStep q) (⟨xs⟩, first) steps (.ok out) ∧
      (out = true ↔ Remaining q first xs) := by
  induction xs generalizing first with
  | nil =>
    refine ⟨1, !first, Nat.le_refl _, .done rfl, ?_⟩
    cases first <;> simp [remaining_empty]
  | cons b xs ih =>
    by_cases sep : q = true ∧ b = octet 46
    · have step := separator_step q first b xs sep
      cases first with
      | true =>
        exact ⟨1, false, by simp, .done step, by simp [remaining_cons, sep]⟩
      | false =>
        obtain ⟨steps, out, bound, run, spec⟩ := ih true
        exact ⟨steps + 1, out, Nat.succ_le_succ bound, .cont step run,
          by simpa [remaining_cons, sep] using spec⟩
    · rcases component_step q first b xs sep with ⟨legal, step⟩ | ⟨illegal, step⟩
      · obtain ⟨steps, out, bound, run, spec⟩ := ih false
        exact ⟨steps + 1, out, Nat.succ_le_succ bound, .cont step run,
          by simpa [remaining_cons, sep, legal] using spec⟩
      · exact ⟨1, false, by simp, .done step, by simp [remaining_cons, sep, illegal]⟩

theorem identifier (t : Str) (q : Bool) :
    ∃ b, descriptor.schema.identifier t q = .ok b ∧ (b = true ↔ Identifier t q) := by
  obtain ⟨steps, out, bound, run, spec⟩ := identifier_runs q t.bytes.val true
  exact ⟨out, run.iterate_eq bound, spec.trans (remaining_first q t.bytes.val)⟩

theorem identifier_iff (t : Str) (q : Bool) :
    descriptor.schema.identifier t q = .ok true ↔ Identifier t q := by
  obtain ⟨out, eq, spec⟩ := identifier t q
  simpa only [eq, Result.ok.injEq] using spec

/-- Remove the leading separator when present, preserving every other byte. -/
def WithoutLeadingDot (input output : List Std.U8) : Prop :=
  input = octet 46 :: output ∨ (input.head? ≠ some (octet 46) ∧ output = input)

theorem WithoutLeadingDot.unique {input a b : List Std.U8}
    (left : WithoutLeadingDot input a) (right : WithoutLeadingDot input b) : a = b := by
  rcases left with left | ⟨left, rfl⟩ <;> rcases right with right | ⟨right, rfl⟩
  · exact (List.cons.inj (left.symm.trans right)).2
  · simp [left] at right
  · simp [right] at left
  · rfl

theorem WithoutLeadingDot.length_le {input out : List Std.U8}
    (spelling : WithoutLeadingDot input out) : out.length ≤ input.length := by
  rcases spelling with rfl | ⟨_, rfl⟩
  · exact Nat.le_succ _
  · exact Nat.le_refl _

/-- The leading dot is ASCII, so byte one must be a character boundary.
    This is not true at an arbitrary nonempty protobuf string. -/
private theorem dot_suffix {xs : List Std.U8} (h : Utf8Valid (octet 46 :: xs)) :
    Utf8Valid xs := by
  generalize eq : octet 46 :: xs = bytes at h
  cases h with
  | nil => cases eq
  | cons unit tail =>
    cases unit with
    | ascii _ => exact (List.cons.inj eq).2.symm ▸ tail
    | two h _ | three h _ _ _ _ | four h _ _ _ _ =>
      have first := (List.cons.inj eq).1
      rw [← first] at h
      exact False.elim (by have : (octet 46).val = 46 := rfl; omega)


inductive Checked (q : Bool) (t : Str) : Record.Answer Str → Prop
  | valid : Identifier t q → Checked q t (.Ok t)
  | invalid : ¬ Identifier t q → Checked q t (.Err .InvalidIdentifier)

private theorem Checked.unique {q : Bool} {t : Str} {a b : Record.Answer Str}
    (left : Checked q t a) (right : Checked q t b) : a = b := by
  cases left <;> cases right
  · rfl
  · contradiction
  · contradiction
  · rfl

inductive NameMeaning (r : descriptor.record.Record) (number : Std.U32) (q : Bool)
    (Spelling : List Std.U8 → List Std.U8 → Prop) : Record.Answer Str → Prop
  | readError : Record.StringMeaning r number (.Err error) → NameMeaning r number q Spelling (.Err error)
  | checked :
    Record.StringMeaning r number (.Ok original) → Spelling original.bytes.val normalized.bytes.val →
    Checked q normalized result → NameMeaning r number q Spelling result

private abbrev oneTag : Std.U32 := ⟨1, by decide⟩

def LocalMeaning (r : descriptor.record.Record) (result : Record.Answer Str) : Prop :=
  NameMeaning r ⟨1, by decide⟩ false Eq result

def TypeMeaning (r : descriptor.record.Record) (number : Std.U32)
    (result : Record.Answer Str) : Prop :=
  NameMeaning r number true WithoutLeadingDot result

private theorem one_reading {r : descriptor.record.Record} {number : Std.U32}
    {a b : Record.Answer Str}
    (left : Record.StringMeaning r number a) (right : Record.StringMeaning r number b) :
    a = b :=
  Result.ok.inj (((Record.string_exact r number a).mpr left).symm.trans
    ((Record.string_exact r number b).mpr right))

private theorem NameMeaning.unique {r : descriptor.record.Record} {number : Std.U32}
    {q : Bool} {Spelling : List Std.U8 → List Std.U8 → Prop} {a b : Record.Answer Str}
    (unique : ∀ ⦃input out other⦄, Spelling input out → Spelling input other → out = other)
    (left : NameMeaning r number q Spelling a) (right : NameMeaning r number q Spelling b) :
    a = b := by
  cases left with
  | readError read =>
    cases right with
    | readError read' => exact one_reading read read'
    | checked read' _ _ => cases one_reading read read'
  | @checked original normalized result read spelling check =>
    cases right with
    | readError read' => cases one_reading read read'
    | @checked original' normalized' result' read' spelling' check' =>
      cases core.result.Result.Ok.inj (one_reading read read')
      have eq : normalized = normalized' := NameParse.str_ext (unique spelling spelling')
      cases eq
      exact check.unique check'

theorem local_total (r : descriptor.record.Record) :
    ∃ result, descriptor.schema.local r = .ok result ∧ LocalMeaning r result := by
  obtain ⟨answer, read, meaning⟩ := Record.string_total r oneTag
  cases answer with
  | Err error =>
    refine ⟨.Err error, ?_, .readError meaning⟩
    rw [descriptor.schema.local, read]
    rfl
  | Ok raw =>
    obtain ⟨ok, grammar, spec⟩ := identifier raw false
    cases ok
    · refine ⟨.Err .InvalidIdentifier, ?_, .checked meaning rfl (.invalid (by simpa using spec.symm))⟩
      simp [descriptor.schema.local, read, core.result.Result.Insts.CoreOpsTry.branch, alloc.string.String.deref, alloc.string.String.as_str, grammar]
    · refine ⟨.Ok raw, ?_, .checked meaning rfl (.valid (spec.mp rfl))⟩
      simp [descriptor.schema.local, read, core.result.Result.Insts.CoreOpsTry.branch, alloc.string.String.deref, alloc.string.String.as_str, grammar]

theorem type_total (r : descriptor.record.Record) (number : Std.U32) :
    ∃ result, descriptor.schema.type_name r number = .ok result ∧ TypeMeaning r number result := by
  obtain ⟨answer, read, meaning⟩ := Record.string_total r number
  cases answer with
  | Err error =>
    refine ⟨.Err error, ?_, .readError meaning⟩
    rw [descriptor.schema.type_name, read]
    rfl
  | Ok raw =>
    have valid := Record.StringMeaning.valid meaning
    have strip : ∃ t : Str, WithoutLeadingDot raw.bytes.val t.bytes.val ∧
        descriptor.schema.type_name r number = (do
          let ok ← descriptor.schema.identifier t true
          if ok then Result.ok (.Ok t) else Result.ok (.Err .InvalidIdentifier)) := by
      unfold descriptor.schema.type_name
      simp only [read, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, textIsEmpty, textAsBytes, alloc.string.String.deref, alloc.string.String.as_str]
      cases e : raw.bytes.val with
      | nil =>
        refine ⟨raw,.inr ⟨by simp,e⟩,?_⟩
        simp only [decide_true, ite_true]
      | cons b bs =>
        have index : Slice.index_usize raw.bytes ⟨0, by decide⟩ = .ok b := by
          rw [Slice.index_usize_of_lt _ _ (by simp [e])]
          simp [e]
        simp only [List.cons_ne_nil,decide_false,Bool.false_eq_true,ite_false,index,bind_ok]
        by_cases dot : b = octet 46
        · subst b
          let one : Std.Usize := ⟨1, by decide⟩
          have hb : Utf8Boundary raw.bytes.val one.val := by
            rw [e]
            exact ⟨Nat.succ_le_succ (Nat.zero_le _), .cons (.ascii (by decide)) .nil,
              dot_suffix (e ▸ valid)⟩
          obtain ⟨_,t,split,_,rest⟩ := (core.str.Str.split_spec raw one valid).elim
            And.right (fun h => (h.1 hb).elim)
          rw [e] at rest
          refine ⟨t,.inl (by rw [rest]; rfl),?_⟩
          dsimp only [one] at split
          simp only [ite_true, bind_ok, split, alloc.string.String.from_str]
        · refine ⟨raw,.inr ⟨by simpa using dot,e⟩,?_⟩
          simp only [ite_eq_right dot]
    obtain ⟨t,spelling,stripped⟩ := strip
    rw [stripped]
    obtain ⟨ok,grammar,spec⟩ := identifier t true
    rw [grammar,bind_ok]
    cases ok
    · exact ⟨.Err .InvalidIdentifier,rfl,.checked meaning spelling (.invalid (by simpa using spec.symm))⟩
    · exact ⟨.Ok t,rfl,.checked meaning spelling (.valid (spec.mp rfl))⟩


theorem local_iff (r : descriptor.record.Record) (result : Record.Answer Str) :
    descriptor.schema.local r = .ok result ↔ LocalMeaning r result := by
  obtain ⟨actual, eq, meaning⟩ := local_total r
  rw [eq, Result.ok.injEq]
  exact ⟨fun same => same ▸ meaning, fun other =>
    NameMeaning.unique (Spelling := Eq) (fun _ _ _ a b => a.symm.trans b) meaning other⟩

theorem type_iff (r : descriptor.record.Record) (number : Std.U32)
    (result : Record.Answer Str) :
    descriptor.schema.type_name r number = .ok result ↔ TypeMeaning r number result := by
  obtain ⟨actual, eq, meaning⟩ := type_total r number
  rw [eq, Result.ok.injEq]
  exact ⟨fun same => same ▸ meaning, fun other =>
    NameMeaning.unique (Spelling := WithoutLeadingDot) (fun _ _ _ a b => a.unique b) meaning other⟩

private abbrev twoTag : Std.U32 := ⟨2, by decide⟩

private abbrev text (bytes : List Std.U8) (fits : bytes.length < UScalarTy.Usize.size := by decide) :
    Str := ⟨⟨bytes, fits⟩⟩

private abbrev record (fields : List wire.Field)
    (fits : fields.length < UScalarTy.Usize.size := by decide) :
    descriptor.record.Record := ⟨⟨fields, fits⟩⟩

private theorem letter_boundaries_reduce :
    ([octet 64, octet 65, octet 90, octet 91, octet 94, octet 95,
      octet 96, octet 97, octet 122, octet 123].map descriptor.schema.letter) =
    [.ok false, .ok true, .ok true, .ok false, .ok false, .ok true,
      .ok false, .ok true, .ok true, .ok false] := rfl

private theorem identifier_boundaries_reduce :
    (descriptor.schema.identifier (text [octet 95, octet 48, octet 57]) false,
      descriptor.schema.identifier (text [octet 48]) false,
      descriptor.schema.identifier (text [octet 65, octet 47]) false,
      descriptor.schema.identifier (text [octet 65, octet 58]) false,
      descriptor.schema.identifier (text []) true,
      descriptor.schema.identifier (text [octet 65, octet 46]) true,
      descriptor.schema.identifier (text [octet 65, octet 46, octet 48]) true,
      descriptor.schema.identifier (text [octet 65, octet 46, octet 95]) true,
      descriptor.schema.identifier (text [octet 65, octet 46, octet 95]) false) =
    (.ok true, .ok false, .ok false, .ok false, .ok false, .ok false, .ok false, .ok true,
      .ok false) := rfl

private theorem local_order_reduce :
    let a0 := text [octet 65, octet 48]
    let badName := text [octet 48]
    let badUtf8 := text [octet 0x80]
    let badEarlier := record [⟨oneTag, .Bytes badName.bytes⟩, ⟨twoTag, .Bytes badUtf8.bytes⟩,
      ⟨oneTag, .Bytes a0.bytes⟩, ⟨oneTag, .Varint ⟨0, by decide⟩⟩]
    let firstFault := record [⟨oneTag, .Bytes badUtf8.bytes⟩, ⟨oneTag, .Bytes badName.bytes⟩,
      ⟨oneTag, .Bytes a0.bytes⟩]
    let badLast := record [⟨oneTag, .Bytes a0.bytes⟩, ⟨oneTag, .Bytes badName.bytes⟩]
    (descriptor.schema.local badEarlier, descriptor.schema.local firstFault,
      descriptor.schema.local badLast, descriptor.schema.local (record [])) =
    (.ok (.Ok a0), .ok (.Err .InvalidUtf8), .ok (.Err .InvalidIdentifier),
      .ok (.Err .InvalidIdentifier)) := rfl

private theorem type_spelling_reduce :
    let qualified := text [octet 65, octet 46, octet 95]
    let dotQualified := text [octet 46, octet 65, octet 46, octet 95]
    let doubleDot := text [octet 46, octet 46, octet 65]
    let emptyPart := text [octet 65, octet 46, octet 46, octet 95]
    let dotOnly := text [octet 46]
    let unrelated : wire.Field := ⟨oneTag, .Bytes (text [octet 0x80]).bytes⟩
    (descriptor.schema.type_name (record [unrelated, ⟨twoTag, .Bytes dotQualified.bytes⟩]) twoTag,
      descriptor.schema.type_name (record [⟨twoTag, .Bytes qualified.bytes⟩]) twoTag,
      descriptor.schema.type_name (record [⟨twoTag, .Bytes doubleDot.bytes⟩]) twoTag,
      descriptor.schema.type_name (record [⟨twoTag, .Bytes emptyPart.bytes⟩]) twoTag,
      descriptor.schema.type_name (record [⟨twoTag, .Bytes dotOnly.bytes⟩]) twoTag,
      descriptor.schema.type_name (record [⟨twoTag, .Bytes (text [octet 0xC3, octet 0xA9]).bytes⟩]) twoTag,
      descriptor.schema.type_name (record [⟨twoTag, .Bytes (text [octet 0xFF]).bytes⟩,
        ⟨twoTag, .Bytes qualified.bytes⟩]) twoTag) =
    (.ok (.Ok qualified), .ok (.Ok qualified), .ok (.Err .InvalidIdentifier),
      .ok (.Err .InvalidIdentifier), .ok (.Err .InvalidIdentifier), .ok (.Err .InvalidIdentifier),
      .ok (.Err .InvalidUtf8)) := rfl

private theorem contains_reduce :
    let upper := text [octet 65]
    let lower := text [octet 97]
    let longer := text [octet 65, octet 95]
    let noMatch : Slice Str := ⟨[lower, longer], by decide⟩
    let matchTwice : Slice Str := ⟨[lower, upper, longer, upper], by decide⟩
    (core.slice.Slice.contains alloc.string.PartialEqString noMatch upper, core.slice.Slice.contains alloc.string.PartialEqString matchTwice upper,
      core.slice.Slice.contains alloc.string.PartialEqString ⟨[], by decide⟩ upper) = (.ok false, .ok true, .ok false) := rfl

#reduce descriptor.schema.type_name
  (record [⟨twoTag, .Bytes (text [octet 46, octet 65, octet 46, octet 95]).bytes⟩]) twoTag
#reduce descriptor.schema.local
  (record [⟨oneTag, .Bytes (text [octet 0x80]).bytes⟩, ⟨oneTag, .Bytes (text [octet 65]).bytes⟩])

#print axioms letter
#print axioms identifier_local
#print axioms identifier_qualified
#print axioms identifier
#print axioms identifier_iff
#print axioms containsString
#print axioms WithoutLeadingDot.length_le
#print axioms local_total
#print axioms local_iff
#print axioms type_total
#print axioms type_iff
#print axioms letter_boundaries_reduce
#print axioms identifier_boundaries_reduce
#print axioms local_order_reduce
#print axioms type_spelling_reduce
#print axioms contains_reduce

end AuthzProof.Symbol
