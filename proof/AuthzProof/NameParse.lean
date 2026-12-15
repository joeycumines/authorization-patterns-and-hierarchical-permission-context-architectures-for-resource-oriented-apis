module
public import AuthzProof.Segments

/-! The name grammar in §3.4 and the byte and segment limits in §4.4.
    The refusal relation uses positions in the slash-delimited fields.
    UTF-8 validity is checked on the whole input before any field is inspected. -/
@[expose] public section
open Aeneas.Bounded authz
open alloc.vec
namespace AuthzProof.NameParse

abbrev Parsed := core.result.Result name.Name name.NameError

/-- Slash-delimited fields include empty fields, including the sole field
    of an empty input. The first 256 fields can fail the segment check;
    a 256th delimiter is a count error only if all those fields are valid. -/
def Refusal (bytes : List Std.U8) : name.NameError → Prop
  | .TooLong => 65536 < bytes.length
  | .InvalidUtf8 => bytes.length ≤ 65536 ∧ ¬ Utf8Valid bytes
  | .InvalidSegment =>
      bytes.length ≤ 65536 ∧ Utf8Valid bytes ∧
      ¬ (∀ part ∈ (bytes.splitOn Slash).take 256, Segment part)
  | .TooManySegments =>
      bytes.length ≤ 65536 ∧ Utf8Valid bytes ∧ 256 < (bytes.splitOn Slash).length ∧
      (∀ part ∈ (bytes.splitOn Slash).take 256, Segment part)

def Meaning (bytes : List Std.U8) : Parsed → Prop
  | .Ok path => Spells bytes path
  | .Err error => Refusal bytes error

private theorem slash_free {bytes : List Std.U8} (valid : Segment bytes) :
    Slash ∉ bytes := fun mem => (valid.2.2.2.2 _ mem).2.1 rfl

private theorem spells_iff_fields {bytes : List Std.U8} {path : name.Name} :
    Spells bytes path ↔ bytes.length ≤ 65536 ∧ Utf8Valid bytes ∧
      path.segments.val.map Slice.val = bytes.splitOn Slash ∧
      (bytes.splitOn Slash).length ≤ 256 ∧ (∀ part ∈ bytes.splitOn Slash, Segment part) := by
  constructor
  · rintro ⟨size, utf8, nonempty, count, valid, spelling⟩
    have eq : path.segments.val.map Slice.val = bytes.splitOn Slash := by
      rw [spelling]
      exact (List.splitOn_intercalate Slash
        (by simpa only [List.forall_mem_map] using fun p hp => slash_free (valid p hp))
        (by simpa using nonempty)).symm
    exact ⟨size, utf8, eq, by simpa [← eq] using count,
      by simpa [← eq, List.forall_mem_map] using valid⟩
  · rintro ⟨size, utf8, eq, count, valid⟩
    refine ⟨size, utf8, ?_, ?_, ?_, ?_⟩
    · intro empty
      rw [empty] at eq
      exact List.splitOn_ne_nil Slash bytes eq.symm
    · simpa [← eq] using count
    · simpa [← eq, List.forall_mem_map] using valid
    · rw [eq, List.intercalate_splitOn]

private theorem path_ext {a b : name.Name}
    (h : a.segments.val.map Slice.val = b.segments.val.map Slice.val) : a = b := by
  cases a
  cases b
  congr 1
  apply Slice.val_inj
  exact (List.map_inj_right (fun _ _ => Slice.val_inj)).mp h

private theorem spelled_not_refused {bytes : List Std.U8} {path : name.Name}
    (spelling : Spells bytes path) (error : name.NameError) : ¬ Refusal bytes error := by
  obtain ⟨size, utf8, _, count, fields⟩ := spells_iff_fields.mp spelling
  cases error with
  | TooLong => exact Nat.not_lt_of_ge size
  | TooManySegments => exact fun refuses => Nat.not_lt_of_ge count refuses.2.2.1
  | InvalidUtf8 => exact fun refuses => refuses.2 utf8
  | InvalidSegment =>
    intro refuses
    exact refuses.2.2 (by rw [List.take_of_length_le count]; exact fields)

private theorem Meaning.unique {bytes : List Std.U8} {a b : Parsed}
    (ha : Meaning bytes a) (hb : Meaning bytes b) : a = b := by
  cases a with
  | Ok a =>
    cases b with
    | Ok b =>
      exact congrArg _ (path_ext ((spells_iff_fields.mp ha).2.2.1.trans
        (spells_iff_fields.mp hb).2.2.1.symm))
    | Err b => exact False.elim (spelled_not_refused ha b hb)
  | Err a =>
    cases b with
    | Ok b => exact False.elim (spelled_not_refused hb a ha)
    | Err b =>
      cases a <;> cases b <;> simp only [Meaning, Refusal] at ha hb <;> grind

private def ScanMeaning (done : List name.Text) (fields : List (List Std.U8)) : Parsed → Prop
  | .Ok path =>
      done.length + fields.length ≤ 256 ∧ (∀ part ∈ fields, Segment part) ∧
      path.segments.val.map Slice.val = done.map Slice.val ++ fields
  | .Err .InvalidSegment =>
      ¬ (∀ part ∈ fields.take (256 - done.length), Segment part)
  | .Err .TooManySegments =>
      256 < done.length + fields.length ∧
      (∀ part ∈ fields.take (256 - done.length), Segment part)
  | _ => False

private theorem scan_advance {done : List name.Text} {part : name.Text} {tail : List (List Std.U8)}
    {answer : Parsed} (room : done.length < 255) (valid : Segment part.val)
    (rest : ScanMeaning (done ++ [part]) tail answer) :
    ScanMeaning done (part.val :: tail) answer := by
  have budget : 256 - done.length = (256 - (done ++ [part]).length) + 1 := by
    simp only [List.length_append, List.length_singleton]
    omega
  cases answer with
  | Ok path =>
    simpa [ScanMeaning, valid, List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      using rest
  | Err error =>
    cases error with
    | TooLong | InvalidUtf8 => exact rest
    | TooManySegments | InvalidSegment =>
      simp only [ScanMeaning, budget, List.take_succ_cons]
      simpa [ScanMeaning, valid, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using rest

private theorem scan_invalid {done : List name.Text} {part : List Std.U8} {tail : List (List Std.U8)}
    (room : done.length ≤ 255) (invalid : ¬ Segment part) :
    ScanMeaning done (part :: tail) (.Err .InvalidSegment) := by
  have budget : 256 - done.length = (255 - done.length) + 1 := by omega
  simp [ScanMeaning, budget, invalid]

private abbrev State := core.slice.iter.Iter Std.U8 × Vec name.Text × Vec Std.U8

private abbrev step : State → Result (ControlFlow State Parsed) :=
  fun (iter, parts, current) => name.Name.parse_loop.body iter parts current

/-- The represented byte count includes bytes in finished fields, delimiters
    already consumed, the current field and all bytes left to visit. -/
private def footprint (done : List name.Text) (current rest : List Std.U8) : Nat :=
  (done.map Slice.val).flatten.length + done.length + current.length + rest.length

private theorem scan_runs (xs : List Std.U8) (parts : Vec name.Text) (current : Vec Std.U8)
    (count : parts.val.length ≤ 255) (clean : Slash ∉ current.val)
    (size : footprint parts.val current.val xs ≤ 65536) :
    ∃ steps answer, steps ≤ xs.length + 1 ∧
      Runs step (⟨xs⟩, parts, current) steps (.ok answer) ∧
      ScanMeaning parts.val ((current.val ++ xs).splitOn Slash) answer := by
  induction xs generalizing parts current with
  | nil =>
    rw [List.append_nil, List.splitOn_eq_singleton clean]
    obtain ⟨b, test, spec⟩ := segmentTest current
    cases b with
    | false =>
      refine ⟨1, .Err .InvalidSegment, by simp, .done ?_, scan_invalid count (by simpa using spec)⟩
      simp [name.Name.parse_loop.body, step, test]
    | true =>
      have room : parts.val.length + 1 < UScalarTy.Usize.size := by
        exact Nat.lt_trans (Nat.lt_succ_of_le (Nat.succ_le_succ count))
          (show 257 < UScalarTy.Usize.size by decide)
      refine ⟨1, .Ok ⟨⟨parts.val ++ [current], by simpa using room⟩⟩, by simp, .done ?_, ?_⟩
      · simp [name.Name.parse_loop.body, step, test, Vec.push_of_lt _ _ room]
      · simpa [ScanMeaning, spec.mp rfl] using Nat.succ_le_succ count
  | cons x xs ih =>
    by_cases delimiter : x = Slash
    · subst x
      rw [List.splitOn_append_cons_self_of_not_mem clean]
      obtain ⟨b, test, spec⟩ := segmentTest current
      cases b with
      | false =>
        refine ⟨1, .Err .InvalidSegment, by simp, .done ?_, scan_invalid count (by simpa using spec)⟩
        simp [name.Name.parse_loop.body, step, test, Slash]
      | true =>
        have valid := spec.mp rfl
        by_cases full : parts.val.length = 255
        · have stop : parts.len = (⟨255, by decide⟩ : Std.Usize) := UScalar.val_inj full
          refine ⟨1, .Err .TooManySegments, by simp, .done ?_, ?_⟩
          · simp [name.Name.parse_loop.body, step, test, Slash, stop]
          · have tail := List.length_pos_iff.mpr (List.splitOn_ne_nil Slash xs)
            simp only [ScanMeaning, full, List.length_cons, List.take_succ_cons, List.take_zero,
              List.mem_singleton, forall_eq, valid, and_true]
            omega
        · have roomCount : parts.val.length + 1 ≤ 255 := by omega
          have room : parts.val.length + 1 < UScalarTy.Usize.size :=
            Nat.lt_of_le_of_lt roomCount (by decide)
          have more : parts.len ≠ (⟨255, by decide⟩ : Std.Usize) :=
            fun eq => full (congrArg UScalar.val eq)
          let next : Vec name.Text := ⟨parts.val ++ [current], by simpa using room⟩
          let empty := Vec.new Std.U8
          have nextCount : next.val.length ≤ 255 := by simpa [next] using roomCount
          have nextSize : footprint next.val empty.val xs ≤ 65536 := by
            simp [footprint, next, empty] at size ⊢
            omega
          obtain ⟨n, answer, bound, run, meaning⟩ := ih next empty nextCount (by simp [empty]) nextSize
          refine ⟨n + 1, answer, by simpa using Nat.succ_le_succ bound, .cont ?_ run, ?_⟩
          · simp [name.Name.parse_loop.body, step, test, Slash, more, Vec.push_of_lt _ _ room, next, empty]
          · exact scan_advance (by omega) valid (by simpa [next, empty] using meaning)
    · have byteRoom : current.val.length + 1 ≤ 65536 := by
        simp only [footprint, List.length_cons] at size
        omega
      have room := Nat.lt_of_le_of_lt byteRoom (show 65536 < UScalarTy.Usize.size by decide)
      let next : Vec Std.U8 := ⟨current.val ++ [x], by simpa using room⟩
      have nextClean : Slash ∉ next.val := by simpa [next, delimiter, Ne.symm delimiter] using clean
      have nextSize : footprint parts.val next.val xs ≤ 65536 := by
        simp [footprint, next] at size ⊢
        omega
      obtain ⟨n, answer, bound, run, meaning⟩ := ih parts next count nextClean nextSize
      refine ⟨n + 1, answer, by simpa using Nat.succ_le_succ bound, .cont ?_ run, ?_⟩
      · simp [name.Name.parse_loop.body, step,
          show x ≠ (⟨47, by decide⟩ : Std.U8) from delimiter, Vec.push_of_lt _ _ room, next]
      · simpa [next, List.append_assoc] using meaning

theorem total (utf8 : Utf8Test) (bytes : Slice Std.U8) :
    ∃ answer, name.Name.parse bytes = .ok answer ∧ Meaning bytes.val answer := by
  unfold name.Name.parse
  by_cases long : bytes.val.length > 65536
  · rw [ite_eq_left (show bytes.len > (⟨65536, by decide⟩ : Std.Usize) from long)]
    exact ⟨_, rfl, long⟩
  rw [ite_eq_right (show ¬ bytes.len > (⟨65536, by decide⟩ : Std.Usize) from long)]
  obtain ⟨b, test, spec⟩ := utf8 bytes
  rw [test, bind_ok]
  have size := Nat.le_of_not_gt long
  cases b with
  | false => exact ⟨_, rfl, ⟨size, by simpa using spec⟩⟩
  | true =>
    obtain ⟨steps, answer, bound, run, meaning⟩ :=
      scan_runs bytes.val (Vec.new name.Text) (Vec.new Std.U8) (by simp) (by simp)
        (by simpa [footprint] using size)
    refine ⟨answer, run.iterate_eq bound, ?_⟩
    have valid := spec.mp rfl
    cases answer with
    | Ok path =>
      have h : (bytes.val.splitOn Slash).length ≤ 256 ∧
          (∀ part ∈ bytes.val.splitOn Slash, Segment part) ∧
          path.segments.val.map Slice.val = bytes.val.splitOn Slash := by
        simpa [ScanMeaning] using meaning
      exact spells_iff_fields.mpr ⟨size, valid, h.2.2, h.1, h.2.1⟩
    | Err error =>
      cases error with
      | TooLong | InvalidUtf8 => exact False.elim meaning
      | TooManySegments | InvalidSegment =>
        exact ⟨size, valid, by simpa only [ScanMeaning, Vec.new_val, List.nil_append,
          List.length_nil, Nat.zero_add, Nat.sub_zero] using meaning⟩

theorem exact_result (utf8 : Utf8Test) (bytes : Slice Std.U8) (answer : Parsed) :
    name.Name.parse bytes = .ok answer ↔ Meaning bytes.val answer := by
  obtain ⟨actual, eq, spec⟩ := total utf8 bytes
  rw [eq, Result.ok.injEq]
  exact ⟨fun same => same ▸ spec, spec.unique⟩

theorem success (utf8 : Utf8Test) (bytes : Slice Std.U8) (path : name.Name) :
    name.Name.parse bytes = .ok (.Ok path) ↔ Spells bytes.val path :=
  exact_result utf8 bytes (.Ok path)

theorem refusal (utf8 : Utf8Test) (bytes : Slice Std.U8) (error : name.NameError) :
    name.Name.parse bytes = .ok (.Err error) ↔ Refusal bytes.val error :=
  exact_result utf8 bytes (.Err error)

private theorem first_invalid (fields : List (List Std.U8)) (limit : Nat) :
    (¬ ∀ part ∈ fields.take limit, Segment part) ↔
      ∃ i, ∃ hi : i < fields.length, i < limit ∧
        (∀ part ∈ fields.take i, Segment part) ∧ ¬ Segment fields[i] := by
  constructor
  · induction fields generalizing limit with
    | nil => simp
    | cons x xs ih =>
      cases limit with
      | zero => simp
      | succ limit =>
        intro bad
        by_cases valid : Segment x
        · have badTail : ¬ ∀ part ∈ xs.take limit, Segment part := by simpa [valid] using bad
          obtain ⟨i, hi, within, earlier, invalid⟩ := ih limit badTail
          exact ⟨i + 1, by simpa using hi, Nat.succ_lt_succ within,
            by simpa [valid] using And.intro valid earlier, invalid⟩
        · exact ⟨0, by simp, by omega, by simp, valid⟩
  · rintro ⟨i, hi, within, _, invalid⟩ allValid
    exact invalid (allValid _ (List.mem_take_iff_getElem.mpr ⟨i, by omega, rfl⟩))

/-- `i` is the first bad field, counted from zero. A bad field at index 255
    wins even if followed by a slash; fields from index 256 onward cannot
    cause `InvalidSegment`. -/
theorem invalid_segment_iff_first (utf8 : Utf8Test) (bytes : Slice Std.U8) :
    name.Name.parse bytes = .ok (.Err .InvalidSegment) ↔
      let fields := bytes.val.splitOn Slash
      bytes.val.length ≤ 65536 ∧ Utf8Valid bytes.val ∧
        ∃ i, ∃ hi : i < fields.length, i < 256 ∧
          (∀ part ∈ fields.take i, Segment part) ∧ ¬ Segment fields[i] := by
  rw [refusal utf8, Refusal, first_invalid]

private theorem joined_length (fields : List (List Std.U8)) :
    ([Slash].intercalate fields).length = fields.flatten.length + (fields.length - 1) := by
  induction fields with
  | nil => rfl
  | cons field rest ih =>
    cases rest with
    | nil => simp
    | cons a as =>
      rw [List.intercalate_cons_cons]
      rw [List.length_append, List.length_append, ih]
      simp only [List.length_cons, List.length_nil, List.flatten_cons, List.length_append]
      omega

private theorem length_le_contents {parts : List name.Text} {part : name.Text}
    (mem : part ∈ parts) : part.val.length ≤ (parts.map Slice.val).flatten.length := by
  induction parts with
  | nil => simp at mem
  | cons a as ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append]
    rcases List.mem_cons.mp mem with rfl | later
    · omega
    · exact Nat.le_add_left_of_le (ih later)

theorem output_bounds (utf8 : Utf8Test) (bytes : Slice Std.U8) (path : name.Name)
    (parsed : name.Name.parse bytes = .ok (.Ok path)) :
    Canonical path ∧ 0 < path.segments.val.length ∧ path.segments.val.length ≤ 256 ∧
      (path.segments.val.map Slice.val).flatten.length + (path.segments.val.length - 1) =
        bytes.val.length ∧ bytes.val.length ≤ 65536 ∧
      ∀ part ∈ path.segments.val, 0 < part.val.length ∧ part.val.length ≤ bytes.val.length := by
  have spelling := (success utf8 bytes path).mp parsed
  have canonical : Canonical path := .inr ⟨bytes.val, spelling⟩
  rcases spelling with ⟨size, _, nonempty, count, valid, joined⟩
  have length := congrArg List.length joined
  rw [joined_length, List.length_map] at length
  refine ⟨canonical, List.length_pos_iff.mpr nonempty, count, length.symm, size, ?_⟩
  intro part mem
  have fits := length_le_contents mem
  exact ⟨List.length_pos_iff.mpr (valid part mem).1, by omega⟩

private theorem strip_slash {back : List Std.U8} (valid : Utf8Valid (Slash :: back)) :
    Utf8Valid back := by
  generalize eq : Slash :: back = bytes at valid
  cases valid with
  | nil => cases eq
  | cons unit tail =>
    cases unit with
    | ascii h =>
      exact (List.cons.inj eq).2.symm ▸ tail
    | two h _ | three h _ _ _ _ | four h _ _ _ _ =>
      have first := (List.cons.inj eq).1
      rw [← first] at h
      exact False.elim (by have small : Slash.val = 47 := rfl; omega)

private theorem split_utf8 {front back : List Std.U8}
    (valid : Utf8Valid (front ++ Slash :: back)) : Utf8Valid front ∧ Utf8Valid back := by
  obtain ⟨_, left, right⟩ := (valid.boundary_iff front.length).mpr
    ⟨by simp, by simp [Slash]⟩
  rw [List.take_append_length] at left
  rw [List.drop_append_length] at right
  exact ⟨left, strip_slash right⟩

private theorem fields_utf8 {fields : List (List Std.U8)}
    (valid : Utf8Valid ([Slash].intercalate fields)) :
    ∀ part ∈ fields, Utf8Valid part := by
  induction fields with
  | nil => simp
  | cons front rest ih =>
    intro part mem
    cases rest with
    | nil =>
      have eq : part = front := by simpa using mem
      simpa [eq] using valid
    | cons a as =>
      rw [List.intercalate_cons_cons, List.append_assoc] at valid
      have ⟨left, right⟩ := split_utf8 valid
      rcases List.mem_cons.mp mem with rfl | later
      · exact left
      · exact ih right _ later

/-- Every returned `Text` is still valid UTF-8: ASCII slash can only occur
    at a scalar boundary. -/
theorem output_utf8 (utf8 : Utf8Test) (bytes : Slice Std.U8) (path : name.Name)
    (parsed : name.Name.parse bytes = .ok (.Ok path)) :
    ∀ part ∈ path.segments.val, Utf8Valid part.val := by
  have ⟨_, valid, _, _, _, joined⟩ := (success utf8 bytes path).mp parsed
  rw [joined] at valid
  simpa only [List.forall_mem_map] using fields_utf8 valid

/-- Once past the byte and UTF-8 checks, the emitted iterator loop needs at
    most one body execution per byte, plus the end test. -/
theorem loop_bound (bytes : Slice Std.U8) (size : bytes.val.length ≤ 65536) :
    ∃ steps answer, steps ≤ bytes.val.length + 1 ∧
      Runs (fun (iter, done, current) => name.Name.parse_loop.body iter done current)
        (⟨bytes.val⟩, Vec.new name.Text, Vec.new Std.U8) steps (.ok (answer : Parsed)) := by
  obtain ⟨steps, answer, bound, run, _⟩ :=
    scan_runs bytes.val (Vec.new name.Text) (Vec.new Std.U8) (by simp) (by simp)
      (by simpa [footprint] using size)
  exact ⟨steps, answer, bound, run⟩

/-! `Vec` in the bounded model tracks live elements, not allocation. In the
    pinned Rust source, `Vec::new` has capacity zero and `Vec::push` calls
    `RawVecInner::grow_amortized` only when `len = cap`. For this use its
    requested capacity is `max floor (max (2 * len) (len + 1))`. These
    arithmetic bounds are independent of allocator success. -/
private theorem growth_capacity {len limit floor : Nat}
    (pushing : len < limit) (initial : floor ≤ 2 * limit) :
    max floor (max (2 * len) (len + 1)) ≤ 2 * limit := by omega

theorem byte_growth_size {len : Nat} (pushing : len < 65536) :
    max 8 (max (2 * len) (len + 1)) ≤ 131072 := growth_capacity pushing (by decide)

/-- For the pinned target with 24-byte `Text` elements, the requested layout
    is below the `isize::MAX` ceiling (alignment divides the element size).
    The layout and successful allocation/reallocation are runtime premises;
    a failing global allocator is outside the translated result type. -/
theorem segment_growth_size {len : Nat} (pushing : len < 256) :
    max 4 (max (2 * len) (len + 1)) * 24 ≤ 12288 := by
  have cap := growth_capacity pushing (floor := 4) (by decide)
  omega

/-! Closed checks of the whole parser result. Expected names are built from
    their individual fields, including the original UTF-8 byte sequences. -/
namespace Checks

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

abbrev input (bytes : List Nat)
    (len : bytes.length < UScalarTy.Usize.size := by decide)
    (valid : ∀ x ∈ bytes, x < 256 := by decide) := (Str.ofBytes bytes len valid).bytes

abbrev path (parts : List name.Text)
    (fits : parts.length < UScalarTy.Usize.size := by decide) : name.Name :=
  ⟨⟨parts, fits⟩⟩

theorem empty_and_slashes :
    [input [], input [47], input [97, 47], input [47, 97], input [97, 47, 47, 98]].map
      name.Name.parse =
      List.replicate 5 (.ok (.Err .InvalidSegment)) := rfl

theorem rejected_fields :
    [input [97, 47, 46], input [97, 47, 46, 46], input [97, 47, 45],
      input [97, 47, 37, 50, 69, 37, 50, 69, 47, 67], input [97, 37, 50, 53, 50, 70, 98],
      input [97, 92, 98]].map name.Name.parse =
      List.replicate 6 (.ok (.Err .InvalidSegment)) := rfl

theorem exact_unicode :
    [name.Name.parse (input [97, 47, 195, 169]), name.Name.parse (input [97, 47, 101, 204, 129])] =
      [.ok (.Ok (path [input [97], input [195, 169]])),
        .ok (.Ok (path [input [97], input [101, 204, 129]]))] := rfl

theorem malformed_utf8 :
    [input [128], input [192, 175], input [224, 159, 128], input [237, 160, 128],
      input [240, 143, 128, 128], input [244, 144, 128, 128], input [245, 128, 128, 128],
      input [194], input [225, 128], input [241, 128, 128]].map name.Name.parse =
      List.replicate 10 (.ok (.Err .InvalidUtf8)) := rfl

theorem scalar_boundaries :
    [input [194, 128], input [224, 160, 128], input [237, 159, 191], input [238, 128, 128],
      input [240, 144, 128, 128], input [244, 143, 191, 191]].map name.Name.parse =
      [.ok (.Ok (path [input [194, 128]])), .ok (.Ok (path [input [224, 160, 128]])),
        .ok (.Ok (path [input [237, 159, 191]])), .ok (.Ok (path [input [238, 128, 128]])),
        .ok (.Ok (path [input [240, 144, 128, 128]])),
        .ok (.Ok (path [input [244, 143, 191, 191]]))] := rfl

abbrev withDelimiters (n : Nat) (last : List Std.U8)
    (fits : ((List.replicate n [⟨97, by decide⟩, Slash]).flatten ++ last).length <
      UScalarTy.Usize.size := by decide) : Slice Std.U8 :=
  ⟨(List.replicate n [⟨97, by decide⟩, Slash]).flatten ++ last, fits⟩

theorem segment_limit :
    [name.Name.parse (withDelimiters 254 (input [97]).val),
      name.Name.parse (withDelimiters 255 (input [97]).val),
      name.Name.parse (withDelimiters 256 (input [97]).val)] =
      [.ok (.Ok (path (List.replicate 255 (input [97])))),
        .ok (.Ok (path (List.replicate 256 (input [97])))),
        .ok (.Err .TooManySegments)] := rfl

theorem refusal_order :
    [name.Name.parse (withDelimiters 255 (input [47, 97]).val),
      name.Name.parse (withDelimiters 256 (input [46]).val),
      name.Name.parse (withDelimiters 256 (input [128]).val), name.Name.parse (input [47, 128])] =
      [.ok (.Err .InvalidSegment), .ok (.Err .TooManySegments),
        .ok (.Err .InvalidUtf8), .ok (.Err .InvalidUtf8)] := rfl

abbrev asciiA : Std.U8 := ⟨97, by decide⟩

abbrev repeatedAscii (n : Nat) (size : n ≤ 65537 := by decide) : name.Text :=
  ⟨List.replicate n asciiA, by
    rw [List.length_replicate]
    exact Nat.lt_of_le_of_lt size (by decide)⟩

-- Each of the first 255 fields is 255 bytes followed by one slash.
def byteBoundaryInput (last : Nat) (size : last ≤ 256 := by decide) : Slice Std.U8 :=
  ⟨(List.replicate 255 (List.replicate 255 asciiA ++ [Slash])).flatten ++
      List.replicate last asciiA, by
    simp only [List.length_append, List.length_flatten, List.map_replicate,
      List.length_replicate, List.length_singleton]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_left size 65280) (by decide)⟩

def byteBoundaryPath (last : Nat) (size : last ≤ 256 := by decide) : name.Name :=
  path (List.replicate 255 (repeatedAscii 255) ++ [repeatedAscii last (by omega)])
    (by simp only [List.length_append, List.length_replicate, List.length_singleton]; decide)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem byte_limit_minus_one :
    name.Name.parse (byteBoundaryInput 255) = .ok (.Ok (byteBoundaryPath 255)) := rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem byte_limit :
    name.Name.parse (byteBoundaryInput 256) = .ok (.Ok (byteBoundaryPath 256)) := rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem byte_limit_plus_one :
    name.Name.parse (repeatedAscii 65537) = .ok (.Err .TooLong) := rfl

end Checks

end AuthzProof.NameParse
