module
public import AuthzProof.FencingRanges
public import AuthzProof.Gives

/-! The reference decoder distinguishes invalid reference spellings from opaque
identities. Both cuts of the authority are at UTF-8 boundaries. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.FreshnessComplete
open Gives
set_option linter.unusedSimpArgs false

def Field (bytes : List Std.U8) (first last : Nat) : List Std.U8 :=
  (bytes.drop first).take (last - first)

def DecimalField (bytes : List Std.U8) (value : Std.U64) : Prop :=
  CanonicalDecimalBytes bytes ∧ value.val = DigitValue bytes

def RevisionFields (bytes : List Std.U8) (first second third : Nat) (r : freshness.Revision) : Prop :=
  Field bytes 0 first = [⟨118, by decide⟩, ⟨49, by decide⟩] ∧
  AuthorityValid (Field bytes (first+1) second) ∧
  r.authority.bytes.val = Field bytes (first+1) second ∧
  DecimalField (Field bytes (second+1) third) r.epoch ∧ r.epoch.val ≠ 0 ∧
  DecimalField (Field bytes (third+1) bytes.length) r.counter

def SpellsRevision (bytes : List Std.U8) (r : freshness.Revision) : Prop :=
  ∃ first second third, Colons 0 bytes = [first, second, third] ∧
    RevisionFields bytes first second third r

def DecodesRevision (bytes : List Std.U8) : Option freshness.Revision → Prop
  | none => ¬ ∃ r, SpellsRevision bytes r
  | some r => SpellsRevision bytes r

private theorem decimal_field (xs : Slice Std.U8) :
    ∃ result, freshness.decimal_component xs = .ok result ∧
      ∀ v, DecimalField xs.val v ↔ result = some v := by
  by_cases valid : CanonicalDecimalBytes xs.val
  · obtain ⟨got, run, spec⟩ := (decimal_component_canonical xs).1 valid
    exact ⟨some got, run, fun v => ⟨fun h => congrArg some (UScalar.val_inj (spec.trans h.2.symm)),
      fun h => ⟨valid, (Option.some.inj h) ▸ spec⟩⟩⟩
  · exact ⟨none, (decimal_component_canonical xs).2 valid, fun _ => by simp [DecimalField, valid]⟩

private theorem checked_field (bytes : Slice Std.U8) (ranges : Slice (Std.Usize × Std.Usize))
    (i : Std.Usize) (first last : Nat) (atI : (RangePairs ranges.val)[i.val]? = some (first,last))
    (order : first ≤ last) (limit : last ≤ bytes.val.length) :
    ∃ p : Std.Usize × Std.Usize, ∃ f,
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) ranges i = .ok p ∧
      freshness.subslice bytes p.1 p.2 = .ok f ∧
      p.1.val = first ∧ p.2.val = last ∧ f.val = Field bytes.val first last := by
  have inside : i.val < ranges.val.length := by
    have h := (List.getElem?_eq_some_iff.mp atI).1
    simpa [RangePairs] using h
  let pos := ranges.val[i.val]
  have pair : (pos.1.val, pos.2.val) = (first,last) := by
    simpa [RangePairs, List.getElem?_map, List.getElem?_eq_getElem inside, pos] using atI
  have start : pos.1.val = first := congrArg Prod.fst pair
  have finish : pos.2.val = last := congrArg Prod.snd pair
  obtain ⟨f, run, eq⟩ := subslice_exact bytes pos.1 pos.2 (by omega) (by omega)
  refine ⟨pos, f, ?_, run, start, finish, by simpa [Field, start, finish] using eq⟩
  simpa only [alloc.vec.Vec.index_usize_eq, alloc.vec.Vec.deref_eq] using Slice.index_usize_of_lt ranges i inside

private theorem after_colon {suffix : List Std.U8} (h : Utf8Valid (Colon :: suffix)) :
    Utf8Valid suffix := by
  generalize eq : Colon :: suffix = xs at h
  cases h with
  | nil => cases eq
  | cons unit tail =>
    cases unit with
    | ascii _ => exact (List.cons.inj eq).2.symm ▸ tail
    | two lo _ | three lo _ _ _ _ | four lo _ _ _ _ _ =>
      have head := congrArg UScalar.val (List.cons.inj eq).1
      change 58 = _ at head
      omega

private theorem valid_after {bytes : List Std.U8} {i : Nat}
    (valid : Utf8Valid bytes) (colon : bytes[i]? = some Colon) :
    Utf8Valid (bytes.drop (i+1)) := by
  have hi := (List.getElem?_eq_some_iff.mp colon).1
  have head : (bytes.drop i).head?.any (fun b => 128 ≤ b.val && b.val < 192) = false := by
    rw [List.head?_drop, colon]
    rfl
  have boundary := (valid.boundary_iff i).mpr ⟨Nat.le_of_lt hi, head⟩
  have split : bytes.drop i = Colon :: bytes.drop (i+1) := by
    rw [List.drop_eq_getElem_cons hi, (List.getElem?_eq_some_iff.mp colon).2]
  apply after_colon
  simpa only [← split] using boundary.2.2

theorem split_text (t : Str) (i : Std.Usize) (within : i.val ≤ t.bytes.val.length)
    (atBoundary : (t.bytes.val.drop i.val).head?.any (fun b => 128 ≤ b.val && b.val < 192) = false) :
    ∃ front rest, core.str.Str.split_at t i = .ok (front,rest) ∧
      front.bytes.val = t.bytes.val.take i.val ∧ rest.bytes.val = t.bytes.val.drop i.val := by
  let front : Str := ⟨⟨t.bytes.val.take i.val, Nat.lt_of_le_of_lt (List.length_take_le' ..) t.bytes.bound⟩⟩
  let rest : Str := ⟨⟨t.bytes.val.drop i.val, by rw [List.length_drop]; exact Nat.lt_of_le_of_lt (Nat.sub_le ..) t.bytes.bound⟩⟩
  refine ⟨front, rest, ?_, rfl, rfl⟩
  unfold core.str.Str.split_at
  rw [split_at_exact t.bytes i within]
  change (if (t.bytes.val.drop i.val).head?.any Utf8.cont then Result.fail .panic
    else Result.ok (front, rest)) = _
  rw [show (t.bytes.val.drop i.val).head?.any Utf8.cont = false from atBoundary]
  rfl

private theorem authority_text (text : Str) (valid : Utf8Valid text.bytes.val)
    (first second : Nat) (i width : Std.Usize)
    (start : i.val = first+1) (span : width.val = second - (first+1))
    (ordered : first < second) (a : text.bytes.val[first]? = some Colon)
    (b : text.bytes.val[second]? = some Colon) :
    ∃ front tail authority rest,
      core.str.Str.split_at text i = .ok (front, tail) ∧
      core.str.Str.split_at tail width = .ok (authority, rest) ∧
      authority.bytes.val = Field text.bytes.val (first + 1) second := by
  have size := (List.getElem?_eq_some_iff.mp b).1
  have suffix := valid_after valid a
  have startBoundary : Utf8Boundary (text.bytes.val.drop (first+1)) 0 :=
    ⟨Nat.zero_le _, .nil, by simpa using suffix⟩
  have head := ((suffix.boundary_iff 0).mp startBoundary).2
  obtain ⟨front, tail, firstSplit, _, suffixBytes⟩ := split_text text i (by omega)
    (by simpa [start] using head)
  have within : width.val ≤ tail.bytes.val.length := by
    rw [suffixBytes, List.length_drop]; omega
  have atBoundary :
      (tail.bytes.val.drop width.val).head?.any (fun c => 128 ≤ c.val && c.val < 192) = false := by
    rw [suffixBytes, List.drop_drop, show i.val + width.val = second by omega, List.head?_drop, b]
    rfl
  obtain ⟨authority, rest, secondSplit, eq, _⟩ := split_text tail width within atBoundary
  exact ⟨front, tail, authority, rest, firstSplit, secondSplit, by rw [eq, suffixBytes, start, span]; rfl⟩

private theorem exactly_three {xs : List Nat} (size : xs.length = 3) :
    ∃ a b c, xs = [a,b,c] := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩ <;> simp_all

private theorem locations_size (a b : Nat) (xs : List Nat) :
    (Locations a b xs).length = xs.length + 1 := by
  simp [Locations, Nat.add_comm]

theorem token_parts (text : Str) (valid : Utf8Valid text.bytes.val) :
    Gives Eq (freshness.token_parts text) (DecodesRevision text.bytes.val) := by
  obtain ⟨ranges, scan, content⟩ := parse_token_ranges_exact text.bytes
  unfold freshness.token_parts
  simp only [core.str.Str.as_bytes, bind_ok, scan]
  have measures : (RangePairs ranges.val).length = ranges.val.length := List.length_map _
  have count : (alloc.vec.Vec.len ranges = (⟨4, by decide⟩ : Std.Usize)) ↔ ranges.val.length = 4 :=
    ⟨fun e => by simpa using congrArg UScalar.val e, fun e => UScalar.val_inj (by simpa using e)⟩
  by_cases width : (Colons 0 text.bytes.val).length = 3
  case neg =>
    have notFour : ranges.val.length ≠ 4 := by
      have eq := congrArg List.length content
      by_cases many : 3 < (Colons 0 text.bytes.val).length
      · rw [ite_eq_left many, measures, List.length_nil] at eq
        omega
      · rw [ite_eq_right many, measures, locations_size] at eq
        omega
    have no : ¬ ∃ r, SpellsRevision text.bytes.val r := by
      rintro ⟨r, first, second, third, split, _⟩
      exact width (by rw [split]; rfl)
    simp only [bne_iff_ne.mpr (mt count.mp notFour), ite_true]
    exact (ret rfl).same (by intro o; cases o <;> simp [DecodesRevision, no, SpellsRevision] <;> grind)
  obtain ⟨first, second, third, cuts⟩ := exactly_three width
  have hs₁ : first ∈ Colons 0 text.bytes.val := by simp [cuts]
  have hs₂ : second ∈ Colons 0 text.bytes.val := by simp [cuts]
  have hs₃ : third ∈ Colons 0 text.bytes.val := by simp [cuts]
  obtain ⟨_, _, col₁⟩ := colons_bounds hs₁
  obtain ⟨_, _, col₂⟩ := colons_bounds hs₂
  obtain ⟨_, last, col₃⟩ := colons_bounds hs₃
  have order := colons_sorted 0 text.bytes.val
  rw [cuts] at order
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, and_true] at order
  have f12 : first < second := by grind [List.pairwise_cons]
  have f23 : second < third := by grind [List.pairwise_cons]
  have data : RangePairs ranges.val = [(0,first), (first+1,second), (second+1,third), (third+1,text.bytes.val.length)] := by
    rw [cuts] at content
    exact content
  have four : ranges.val.length = 4 := by rw [← measures, data]; rfl
  let n := text.bytes.val.length
  obtain ⟨p0, f0, index0, read0, _, _, val0⟩ := checked_field text.bytes ranges ⟨0, by decide⟩ 0 first
    (by rw [data]; rfl) (by omega) (by omega)
  obtain ⟨p1, f1, index1, read1, start1, _, val1⟩ := checked_field text.bytes ranges ⟨1, by decide⟩ (first+1) second
    (by rw [data]; rfl) (by omega) (by omega)
  obtain ⟨p2, f2, index2, read2, _, _, val2⟩ := checked_field text.bytes ranges ⟨2, by decide⟩ (second+1) third
    (by rw [data]; rfl) (by omega) (by omega)
  obtain ⟨p3, f3, index3, read3, _, _, val3⟩ := checked_field text.bytes ranges ⟨3, by decide⟩ (third+1) n
    (by rw [data]; rfl) (by dsimp [n]; omega) (Nat.le_refl _)
  have authWidth : f1.val.length = second - (first+1) := by
    rw [val1, Field, List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
  have room : f1.val.length + 1 < UScalarTy.Usize.size := by
    have := text.bytes.bound
    omega
  obtain ⟨b, auth⟩ := authority_valid_total f1 room
  have authRule := (authority_valid_exact f1 room b).mp auth
  obtain ⟨ep, epoch, epochRule⟩ := decimal_field f2
  obtain ⟨ct, counterRun, counterRule⟩ := decimal_field f3
  obtain ⟨front, tail, authority, rest, split₁, split₂, valAuth⟩ := authority_text
    text valid first second p1.1 (Slice.len f1) start1 (by simpa) f12 (by simpa using col₁) (by simpa using col₂)
  have exactSpelling (r : freshness.Revision) :
      SpellsRevision text.bytes.val r ↔
        f0.val = [⟨118, by decide⟩, ⟨49, by decide⟩] ∧ b = true ∧
        r.authority.bytes.val = authority.bytes.val ∧ ep = some r.epoch ∧ r.epoch.val ≠ 0 ∧ ct = some r.counter := by
    have pinned : SpellsRevision text.bytes.val r ↔ RevisionFields text.bytes.val first second third r := by
      refine ⟨?_, fun h => ⟨first, second, third, cuts, h⟩⟩
      rintro ⟨i, j, k, same, h⟩
      rw [cuts] at same
      simp only [List.cons.injEq, and_true] at same
      obtain ⟨rfl, rfl, rfl⟩ := same
      exact h
    rw [pinned, RevisionFields, ← val0, ← val1, ← val2, ← val3, ← authRule, epochRule, counterRule,
      val1.trans valAuth.symm]
  simp only [count.mpr four, bne_self_eq_false, Bool.false_eq_true, ite_false, index0,
    read0, is_v1_bytes_exact, index1, read1, auth, index2, read2, epoch, index3, read3, counterRun,
    split₁, split₂, alloc.string.String.from_str, bind_ok]
  by_cases header : f0.val = [⟨118, by decide⟩, ⟨49, by decide⟩]
  case neg =>
    simp only [header, decide_false, Bool.false_eq_true, ite_false]
    have no : ∀ r, ¬ SpellsRevision text.bytes.val r := fun r h => header ((exactSpelling r).mp h).1
    exact (ret rfl).same (by intro o; cases o <;> simp [DecodesRevision, no])
  simp only [header, decide_true, ite_true]
  cases b with
  | false =>
    have no : ∀ r, ¬ SpellsRevision text.bytes.val r := fun r h => Bool.false_ne_true ((exactSpelling r).mp h).2.1
    exact (ret rfl).same (by intro o; cases o <;> simp [DecodesRevision, no])
  | true =>
    simp only [ite_true]
    cases ep with
    | none =>
      have no : ∀ r, ¬ SpellsRevision text.bytes.val r := fun r h => by cases ((exactSpelling r).mp h).2.2.2.1
      exact (ret rfl).same (by intro o; cases o <;> simp [DecodesRevision, no])
    | some e =>
      by_cases zero : e = (⟨0, by decide⟩ : Std.U64)
      · simp only [zero, ite_true]
        have no : ∀ r, ¬ SpellsRevision text.bytes.val r := by
          intro r h
          obtain ⟨_, _, _, eq, nz, _⟩ := (exactSpelling r).mp h
          exact nz (by rw [← Option.some.inj eq, zero])
        exact (ret rfl).same (by intro o; cases o <;> simp [DecodesRevision, no])
      simp only [ite_eq_right zero]
      cases ct with
      | none =>
        have no : ∀ r, ¬ SpellsRevision text.bytes.val r := fun r h => by cases ((exactSpelling r).mp h).2.2.2.2.2
        exact (ret rfl).same (by intro o; cases o <;> simp [DecodesRevision, no])
      | some counterValue =>
        let result : freshness.Revision := ⟨authority, e, counterValue⟩
        have nz : e.val ≠ 0 := fun eq => zero (UScalar.val_inj eq)
        have only (r) : SpellsRevision text.bytes.val r ↔ r = result := by
          rw [exactSpelling r]
          refine ⟨?_, fun eq => by subst r; simp [result, header, nz]⟩
          rintro ⟨_, _, bytes, epoch, _, counter⟩
          have same : r.authority = authority := by
            exact congrArg Str.mk (Slice.val_inj (s := r.authority.bytes) (t := authority.bytes) bytes)
          cases r
          simp only [result, freshness.Revision.mk.injEq]
          exact ⟨same, (Option.some.inj epoch).symm, (Option.some.inj counter).symm⟩
        exact (ret rfl).same (by intro o; cases o <;> simp [DecodesRevision, only, result])

def ParsesRevision (bytes : List Std.U8) : core.result.Result freshness.Revision freshness.SourceError → Prop
  | .Ok r => SpellsRevision bytes r
  | .Err e => e = .InvalidRevision ∧ ¬ ∃ r, SpellsRevision bytes r

theorem revision_from_str (text : Str) (valid : Utf8Valid text.bytes.val) :
    Gives Eq (freshness.Revision.Insts.CoreStrTraitsFromStrSourceError.from_str text)
      (ParsesRevision text.bytes.val) := by
  obtain ⟨r, _, run, rfl, law⟩ := token_parts text valid
  unfold freshness.Revision.Insts.CoreStrTraitsFromStrSourceError.from_str
  rw [run, bind_ok]
  cases r with
  | none =>
    have no := (law none).mpr rfl
    exact (ret rfl).same (by intro o; cases o <;> simp [ParsesRevision, DecodesRevision] at no ⊢ <;> grind)
  | some r =>
    exact (ret rfl).same (by intro o; cases o <;> simp [ParsesRevision, ← show
      ∀ u, some u = some r ↔ SpellsRevision text.bytes.val u from fun u => (law (some u)).symm])

#print axioms token_parts
#print axioms revision_from_str
end AuthzProof.FreshnessComplete
