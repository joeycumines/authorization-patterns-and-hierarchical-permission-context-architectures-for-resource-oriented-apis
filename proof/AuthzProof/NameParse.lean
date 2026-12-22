module
public import AuthzProof.NameFields

/-! The name grammar in §3.4 and the byte and segment limits in §4.4.
    The refusal relation uses positions in the slash-delimited fields.
    UTF-8 validity is checked on the whole input before any field is inspected. -/
@[expose] public section
open Aeneas.Bounded authz
open alloc.vec
namespace AuthzProof.NameParse
open NameFields (octets)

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

theorem spells_iff_fields {bytes : List Std.U8} {path : name.Name} :
    Spells bytes path ↔ bytes.length ≤ 65536 ∧ Utf8Valid bytes ∧
      path.path.bytes.val = bytes ∧ path.segments.val.map octets = bytes.splitOn Slash ∧
      (bytes.splitOn Slash).length ≤ 256 ∧ (∀ part ∈ bytes.splitOn Slash, Segment part) := by
  constructor
  · rintro ⟨size, utf8, nonempty, count, valid, stored, spelling⟩
    have eq : path.segments.val.map octets = bytes.splitOn Slash := by
      rw [spelling]
      exact (List.splitOn_intercalate Slash
        (by simpa only [List.forall_mem_map, octets] using fun p hp => slash_free (valid p hp))
        (by simpa using nonempty)).symm
    exact ⟨size, utf8, stored, eq, by simpa [← eq] using count,
      by simpa [← eq, List.forall_mem_map, octets] using valid⟩
  · rintro ⟨size, utf8, stored, eq, count, valid⟩
    refine ⟨size, utf8, ?_, ?_, ?_, stored, ?_⟩
    · intro empty
      rw [empty] at eq
      exact List.splitOn_ne_nil Slash bytes eq.symm
    · simpa [← eq] using count
    · simpa [← eq, List.forall_mem_map, octets] using valid
    · change bytes = [Slash].intercalate (path.segments.val.map octets)
      rw [eq, List.intercalate_splitOn]

theorem str_ext {a b : Str} (h : octets a = octets b) : a = b := by
  cases a
  cases b
  exact congrArg Str.mk (Slice.val_inj h)

theorem path_ext {a b : name.Name} (stored : octets a.path = octets b.path)
    (h : a.segments.val.map octets = b.segments.val.map octets) : a = b := by
  cases a; cases b
  rw [name.Name.mk.injEq]
  exact ⟨str_ext stored, Slice.val_inj ((List.map_inj_right (fun _ _ => str_ext)).mp h)⟩

private theorem spelled_not_refused {bytes : List Std.U8} {path : name.Name}
    (spelling : Spells bytes path) (error : name.NameError) : ¬ Refusal bytes error := by
  obtain ⟨size, utf8, _, _, count, fields⟩ := spells_iff_fields.mp spelling
  cases error with
  | TooLong => exact Nat.not_lt_of_ge size
  | TooManySegments => exact fun refuses => Nat.not_lt_of_ge count refuses.2.2.1
  | InvalidUtf8 => exact fun refuses => refuses.2 utf8
  | InvalidSegment =>
    intro refuses
    exact refuses.2.2 (by rw [List.take_of_length_le count]; exact fields)

theorem Meaning.unique {bytes : List Std.U8} {a b : Parsed}
    (ha : Meaning bytes a) (hb : Meaning bytes b) : a = b := by
  cases a with
  | Ok a =>
    cases b with
    | Ok b =>
      obtain ⟨_,_,left,parts,_⟩ := spells_iff_fields.mp ha
      obtain ⟨_,_,right,parts',_⟩ := spells_iff_fields.mp hb
      exact congrArg _ (path_ext (left.trans right.symm) (parts.trans parts'.symm))
    | Err b => exact False.elim (spelled_not_refused ha b hb)
  | Err a =>
    cases b with
    | Ok b => exact False.elim (spelled_not_refused hb a ha)
    | Err b =>
      cases a <;> cases b <;> simp only [Meaning, Refusal] at ha hb <;> grind

private def Checked (s : Str) (all : Vec Str) (depth : Nat) (rest : List Str) : Parsed → Prop
  | .Ok path => path = ⟨s,all⟩ ∧ depth + rest.length ≤ 256 ∧ ∀ p ∈ rest, Segment (octets p)
  | .Err .TooManySegments =>
    256 < depth + rest.length ∧ ∀ p ∈ rest.take (256 - depth), Segment (octets p)
  | .Err .InvalidSegment => ¬ ∀ p ∈ rest.take (256 - depth), Segment (octets p)
  | _ => False

private abbrev State := core.slice.iter.Iter Str × Std.Usize
private abbrev step (s : Str) (all : Vec Str) : State → Result (ControlFlow State Parsed) :=
  fun (it,i) => name.Name.parse_loop.body s all it i

private theorem checked (s : Str) (all : Vec Str) (rest : List Str) (i : Std.Usize)
    (depth : i.val ≤ 256) :
    ∃ n r, n ≤ rest.length + 1 ∧ Runs (step s all) (⟨rest⟩,i) n (.ok r) ∧
      Checked s all i.val rest r := by
  induction rest generalizing i with
  | nil => exact ⟨1, .Ok ⟨s,all⟩, Nat.le_refl _, .done rfl, by simp [Checked, depth]⟩
  | cons p ps ih =>
    by_cases full : i.val = 256
    · have he : i = (⟨256, by decide⟩ : Std.Usize) := UScalar.val_inj full
      refine ⟨1, .Err .TooManySegments, by omega, .done ?_, ?_⟩
      · simp only [step, name.Name.parse_loop.body, core.slice.iter.IteratorSliceIter.next_cons,
          bind_ok, ite_eq_left he]
      · simp [Checked, full]
    have room : i.val + 1 ≤ 256 := by omega
    have ne : i ≠ (⟨256, by decide⟩ : Std.Usize) :=
      fun h => full (congrArg UScalar.val h)
    have budget : 256 - i.val = 256 - (i.val + 1) + 1 := by omega
    obtain ⟨b,call,meaning⟩ := segmentTest p.bytes
    cases b with
    | false =>
      have bad : ¬ Segment (octets p) := fun h => Bool.false_ne_true (meaning.mpr h)
      refine ⟨1, .Err .InvalidSegment, by omega, .done ?_, ?_⟩
      · simp [step, name.Name.parse_loop.body, ne, alloc.string.String.as_bytes, call]
      · simp [Checked, budget, bad]
    | true =>
      have good : Segment (octets p) := meaning.mp rfl
      let j : Std.Usize := ⟨i.val + 1, Nat.lt_of_le_of_lt room (by decide)⟩
      have inc : i + (⟨1,by decide⟩ : Std.Usize) = Result.ok j :=
        UScalar.add_eq_ok_iff.mpr rfl
      obtain ⟨n,r,bound,run,post⟩ := ih j room
      refine ⟨n+1,r,Nat.succ_le_succ bound,.cont ?_ run,?_⟩
      · simp [step, name.Name.parse_loop.body, ne, alloc.string.String.as_bytes, call, inc]
      · have add : i.val + (p :: ps).length = j.val + ps.length := by simp [j]; omega
        cases r with
        | Ok => simpa only [Checked, add, List.forall_mem_cons, good, true_and] using post
        | Err e =>
          cases e <;> simp only [Checked, add, budget, List.take_succ_cons, List.forall_mem_cons,
            good, true_and] <;> exact post

/-- The borrowed string entry takes valid Rust `str`; the byte entry below
does not make even that assumption. -/
theorem parse_total (s : Str) (valid : Utf8Valid s.bytes.val) :
    ∃ r, name.Name.parse s = .ok r ∧ Meaning s.bytes.val r := by
  unfold name.Name.parse
  simp only [core.str.Str.len,bind_ok]
  by_cases large : s.bytes.len > (⟨65536,by decide⟩ : Std.Usize)
  · rw [ite_eq_left large]
    refine ⟨.Err .TooLong,rfl,?_⟩
    change 65536 < s.bytes.val.length
    rw [← s.bytes.len_val]; exact large
  rw [ite_eq_right large]
  have size : s.bytes.val.length ≤ 65536 := by
    rw [← s.bytes.len_val]; exact Nat.le_of_not_gt large
  obtain ⟨parts,run,split⟩ := NameFields.split s valid
    (Nat.lt_of_le_of_lt (Nat.succ_le_succ size) (by decide))
  obtain ⟨_,answer,bound,steps,post⟩ :=
    checked s parts parts.val ⟨0,by decide⟩ (Nat.zero_le _)
  have scan : name.Name.parse_loop ⟨parts.val⟩ s parts ⟨0,by decide⟩ = .ok answer :=
    steps.iterate_eq bound
  refine ⟨answer, ?_, ?_⟩
  · simp only [run, bind_ok, Vec.deref, core.slice.Slice.iter, scan]
  · cases answer with
    | Ok path =>
      obtain ⟨rfl,depth,all⟩ := post
      exact spells_iff_fields.mpr ⟨size,valid,rfl,split,by simpa [← split] using depth,
        by simpa [← split,List.forall_mem_map] using all⟩
    | Err error =>
      cases error <;> simp only [Meaning, Refusal, size, valid, true_and, ← split,
        List.length_map, ← List.map_take, List.forall_mem_map] <;>
        simp [Checked] at post ⊢ <;> exact post

theorem parse_iff (s : Str) (valid : Utf8Valid s.bytes.val) (a : Parsed) :
    name.Name.parse s = .ok a ↔ Meaning s.bytes.val a := by
  obtain ⟨r,call,meaning⟩ := parse_total s valid
  rw [call, Result.ok.injEq]
  exact ⟨fun h => h ▸ meaning,meaning.unique⟩

theorem from_str (s : Str) (valid : Utf8Valid s.bytes.val) (a : Parsed) :
    name.Name.Insts.CoreStrTraitsFromStrNameError.from_str s = .ok a ↔ Meaning s.bytes.val a :=
  parse_iff s valid a

theorem total (bytes : Slice Std.U8) :
    ∃ r, name.Name.from_bytes bytes = .ok r ∧ Meaning bytes.val r := by
  unfold name.Name.from_bytes
  by_cases large : bytes.len > (⟨65536,by decide⟩ : Std.Usize)
  · rw [ite_eq_left large]
    refine ⟨.Err .TooLong,rfl,?_⟩
    change 65536 < bytes.val.length
    rw [← bytes.len_val]; exact large
  rw [ite_eq_right large]
  rcases core.str.converts.from_utf8_spec bytes with ⟨ok,valid⟩ | ⟨error,fail,broken⟩
  · rw [ok,bind_ok]
    exact parse_total ⟨bytes⟩ valid
  · rw [fail,bind_ok]
    refine ⟨.Err .InvalidUtf8,rfl,?_,?_⟩
    · rw [← bytes.len_val]; exact Nat.le_of_not_gt large
    · intro valid
      have good := Utf8.scan_complete (fuel := bytes.len.val) (offset := 0)
        (by simp : bytes.val.length ≤ bytes.len.val) valid
      simp only [core.str.converts.from_utf8,good,bind_ok] at fail
      cases fail

theorem exact_result (bytes : Slice Std.U8) (answer : Parsed) :
    name.Name.from_bytes bytes = .ok answer ↔ Meaning bytes.val answer := by
  obtain ⟨r,call,meaning⟩ := total bytes
  rw [call, Result.ok.injEq]
  exact ⟨fun h => h ▸ meaning,meaning.unique⟩

theorem success (bytes : Slice Std.U8) (path : name.Name) :
    name.Name.from_bytes bytes = .ok (.Ok path) ↔ Spells bytes.val path :=
  exact_result ..

theorem refusal (bytes : Slice Std.U8) (error : name.NameError) :
    name.Name.from_bytes bytes = .ok (.Err error) ↔ Refusal bytes.val error :=
  exact_result ..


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
theorem invalid_segment_iff_first (bytes : Slice Std.U8) :
    name.Name.from_bytes bytes = .ok (.Err .InvalidSegment) ↔
      let fields := bytes.val.splitOn Slash
      bytes.val.length ≤ 65536 ∧ Utf8Valid bytes.val ∧
        ∃ i, ∃ hi : i < fields.length, i < 256 ∧
          (∀ part ∈ fields.take i, Segment part) ∧ ¬ Segment fields[i] := by
  rw [refusal, Refusal, first_invalid]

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

theorem fields_utf8 {fields : List (List Std.U8)}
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

/-- Every returned segment is still valid UTF-8: ASCII slash can only occur
    at a scalar boundary. -/
theorem output_utf8 (bytes : Slice Std.U8) (path : name.Name)
    (parsed : name.Name.from_bytes bytes = .ok (.Ok path)) :
    ∀ part ∈ path.segments.val, Utf8Valid part.bytes.val := by
  have ⟨_, valid, _, _, _, _, joined⟩ := (success bytes path).mp parsed
  rw [joined] at valid
  simpa only [List.forall_mem_map] using fields_utf8 valid

private theorem growth_capacity {len limit floor : Nat}
    (pushing : len < limit) (initial : floor ≤ 2 * limit) :
    max floor (max (2 * len) (len + 1)) ≤ 2 * limit := by omega

theorem byte_growth_size {len : Nat} (pushing : len < 65536) :
    max 8 (max (2 * len) (len + 1)) ≤ 131072 := growth_capacity pushing (by decide)

/-- For the pinned target with 24-byte `String` elements, the requested layout
    is below the `isize::MAX` ceiling (alignment divides the element size).
    The layout and successful allocation/reallocation are runtime premises;
    a failing global allocator is outside the translated result type. -/
theorem segment_growth_size {len : Nat} (pushing : len < 65537) :
    max 4 (max (2 * len) (len + 1)) * 24 ≤ 3145776 := by
  have cap := growth_capacity pushing (floor := 4) (by decide)
  omega


#print axioms exact_result
end AuthzProof.NameParse
