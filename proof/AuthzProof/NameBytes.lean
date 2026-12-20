module
public import AuthzProof.Laws
import all Aeneas.Bounded.Capacity

/-! Exact byte spelling of a canonical name, within one service (§§3.4, 4.4). -/
@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
open core.slice.iter
namespace AuthzProof.NameBytes

private abbrev joined (parts : List name.Text) : List Std.U8 :=
  List.intercalate [Slash] (parts.map Slice.val)

private theorem joinedSingle (part : name.Text) : joined [part] = part.val :=
  List.intercalate_singleton

private theorem joinedCons (part second : name.Text) (rest : List name.Text) :
    joined (part :: second :: rest) = part.val ++ Slash :: joined (second :: rest) := by
  change ([Slash].intercalate (part.val :: second.val :: rest.map Slice.val)) = _
  rw [List.intercalate_cons_cons, List.append_assoc]
  rfl

private theorem canonicalFacts {path : name.Name} (h : Canonical path) :
    (joined path.segments.val).length ≤ 65536 ∧
    Utf8Valid (joined path.segments.val) ∧
    path.segments.val.length ≤ 256 ∧
    ∀ part ∈ path.segments.val, Segment part.val := by
  rcases h with empty | ⟨_, count, valid, _, depth, segments, rfl⟩
  · rw [empty]
    exact ⟨by decide, .nil, by decide, by simp⟩
  · exact ⟨count, valid, depth, segments⟩

private theorem byteCountFits {n : Nat} (h : n ≤ 65536) : n < UScalarTy.Usize.size :=
  Nat.lt_of_le_of_lt h (by decide)

private abbrev ByteCapacity (live capacity : Nat) : Prop :=
  Capacity.VecState 1 live capacity ∧ capacity ≤ 131072

-- For the pinned Rust Vec<u8>, both the slash push and the slice append use
-- amortized growth; its one-byte layout requires no padding. Only a full
-- vector grows on push, and extend_from_slice reserves before copying.
-- The allocator must still satisfy the requested layout.
private theorem reserveBytes {live cap additional : Nat} (old : ByteCapacity live cap)
    (fits : live + additional ≤ 65536) :
    ∃ next, Capacity.AmortizedReserve 1 live cap additional next ∧
      ByteCapacity (live + additional) next := by
  have uniform : Capacity.UniformAmortizedBound 1 (live + additional) := by
    exact (show Capacity.UniformAmortizedBound 1 65536 from ⟨by decide, by decide⟩).mono fits
  obtain ⟨next, reserve⟩ := Capacity.amortized_reserve_of_uniform_bound old.1 uniform
  refine ⟨next, reserve, reserve.post old.1, ?_⟩
  cases reserve with
  | spare => exact old.2
  | grow grows choice _ _ =>
    obtain ⟨minimum, chosen, rfl⟩ := choice
    have minFits := chosen.le_eight
    exact Nat.max_le.mpr ⟨by omega, Nat.max_le.mpr ⟨by omega, by omega⟩⟩

private theorem pushSlash (acc : Vec Std.U8) (fits : acc.val.length + 1 ≤ 65536) :
    acc.push Slash = .ok ⟨acc.val ++ [Slash], by simpa using byteCountFits fits⟩ :=
  Vec.push_of_lt acc Slash (byteCountFits fits)

private theorem extendBytes (acc part : Vec Std.U8)
    (fits : acc.val.length + part.val.length ≤ 65536) :
    acc.extend_from_slice core.clone.CloneU8 part =
      .ok ⟨acc.val ++ part.val, by simpa using byteCountFits fits⟩ :=
  Vec.extend_from_slice_of_identity (fun _ _ => rfl) (byteCountFits fits) rfl

private abbrev body (state : Iter name.Text × Vec Std.U8) :=
  name.Name.to_bytes_loop.body state.1 state.2

private theorem stepFirst (part : name.Text) (rest : List name.Text)
    (fits : part.val.length ≤ 65536) :
    body (⟨part :: rest⟩, Vec.new Std.U8) = .ok (.cont (⟨rest⟩, part)) := by
  have extend := extendBytes (Vec.new Std.U8) part (by simpa using fits)
  have same : (⟨(Vec.new Std.U8).val ++ part.val, by simpa using byteCountFits fits⟩ :
      Vec Std.U8) = part := Slice.val_inj rfl
  rw [same] at extend
  simp only [body, name.Name.to_bytes_loop.body, IteratorSliceIter.next_cons, bind_ok,
    Vec.is_empty_new, ite_true, show name.Text.as_bytes part = .ok part from rfl, extend]

private theorem stepLater (part : name.Text) (rest : List name.Text) (acc : Vec Std.U8)
    (nonempty : acc.val ≠ []) (fits : ((acc.val ++ [Slash]) ++ part.val).length ≤ 65536) :
    body (⟨part :: rest⟩, acc) =
      .ok (.cont (⟨rest⟩, ⟨(acc.val ++ [Slash]) ++ part.val, byteCountFits fits⟩)) := by
  have notEmpty : acc.is_empty = .ok false :=
    Vec.is_empty_eq_ok_false_iff.mpr (List.length_pos_iff.mpr nonempty)
  have pushFits : acc.val.length + 1 ≤ 65536 := by
    simp only [List.length_append, List.length_cons, List.length_nil] at fits
    omega
  have extend := extendBytes ⟨acc.val ++ [Slash], by simpa using byteCountFits pushFits⟩ part
    (by simpa only [List.length_append] using fits)
  simp only [body, name.Name.to_bytes_loop.body, IteratorSliceIter.next_cons, bind_ok,
    notEmpty, Bool.false_eq_true, ite_false, show name.Text.as_bytes part = .ok part from rfl,
    show (⟨47, by decide⟩ : Std.U8) = Slash from rfl, pushSlash acc pushFits, extend]

-- The accumulator is nonempty after the first segment. The bound is inherited
-- from the final spelling at every append, including the separate slash push.
private theorem runsLater (rest : List name.Text) (acc : Vec Std.U8)
    (nonempty : acc.val ≠ []) (fits : (joined (acc :: rest)).length ≤ 65536)
    {cap : Nat} (capacity : ByteCapacity acc.val.length cap) :
    ∃ out, Runs body (⟨rest⟩, acc) (rest.length + 1) (.ok out) ∧
      out.val = joined (acc :: rest) := by
  induction rest generalizing acc cap with
  | nil => exact ⟨acc, .done rfl, (joinedSingle acc).symm⟩
  | cons part rest ih =>
    have prefixBytes : (acc.val ++ [Slash] ++ part.val) <+:
        joined (acc :: part :: rest) := by
      cases rest <;> simp [joinedSingle, joinedCons, List.append_assoc]
    have stepFits := Nat.le_trans prefixBytes.length_le fits
    have addFits : acc.val.length + 1 + part.val.length ≤ 65536 := by
      simpa only [List.length_append, List.length_cons, List.length_nil] using stepFits
    obtain ⟨_, _, afterSlash⟩ :=
      reserveBytes (additional := 1) capacity (by omega)
    obtain ⟨newCap, _, afterPart⟩ := reserveBytes afterSlash addFits
    let next : Vec Std.U8 := ⟨(acc.val ++ [Slash]) ++ part.val, byteCountFits stepFits⟩
    have same : joined (next :: rest) = joined (acc :: part :: rest) := by
      cases rest <;> simp [next, joinedSingle, joinedCons, List.append_assoc]
    have nextNonempty : next.val ≠ [] := by simp [next]
    have nextCapacity : ByteCapacity next.val.length newCap := by
      simpa only [next, List.length_append, List.length_cons, List.length_nil] using afterPart
    obtain ⟨out, run, hout⟩ :=
      ih next nextNonempty (by simpa only [same] using fits) nextCapacity
    exact ⟨out, .cont (stepLater part rest acc nonempty stepFits) run, hout.trans same⟩

private theorem runsFirst (parts : List name.Text)
    (valid : ∀ part ∈ parts, Segment part.val) (fits : (joined parts).length ≤ 65536) :
    ∃ out, Runs body (⟨parts⟩, Vec.new Std.U8) (parts.length + 1) (.ok out) ∧
      out.val = joined parts := by
  cases parts with
  | nil => exact ⟨Vec.new Std.U8, .done rfl, rfl⟩
  | cons part rest =>
    have prefixBytes : part.val <+: joined (part :: rest) := by
      cases rest <;> simp [joinedSingle, joinedCons]
    have firstFits := Nat.le_trans prefixBytes.length_le fits
    have emptyCapacity : ByteCapacity 0 0 :=
      ⟨⟨Nat.le_refl _, ⟨by decide, by decide⟩, by decide⟩, by decide⟩
    obtain ⟨_, _, afterFirst⟩ := reserveBytes emptyCapacity
      (show 0 + part.val.length ≤ 65536 by simpa using firstFits)
    obtain ⟨out, run, hout⟩ := runsLater rest part (valid part List.mem_cons_self).1 fits
      (by simpa only [Nat.zero_add] using afterFirst)
    exact ⟨out, .cont (stepFirst part rest firstFits) run, hout⟩

/-- The generated loop takes exactly one body execution per segment and one
final end test; every vector operation succeeds on the canonical domain. -/
theorem bytes (path : name.Name) (h : Canonical path) :
    ∃ out, name.Name.to_bytes path = .ok out ∧
      out.val = List.intercalate [Slash] (path.segments.val.map Slice.val) := by
  obtain ⟨fits, _, _, valid⟩ := canonicalFacts h
  obtain ⟨out, run, hout⟩ := runsFirst path.segments.val valid fits
  have exec : name.Name.to_bytes_loop ⟨path.segments.val⟩ (Vec.new Std.U8) = .ok out :=
    run.iterate_eq (Nat.le_refl _)
  refine ⟨out, ?_, hout⟩
  simpa only [name.Name.to_bytes,
    show name.Name.impl.segments path = .ok path.segments from rfl,
    core.slice.iter.into_iter_eq_ok, bind_ok] using exec

private theorem joinedLength (parts : List name.Text) :
    (joined parts).length = (parts.map (fun part => part.val.length)).sum + (parts.length - 1) := by
  induction parts with
  | nil => rfl
  | cons part rest ih =>
    cases rest with
    | nil => simp [joined]
    | cons second rest =>
      change ([Slash].intercalate (part.val :: second.val :: rest.map Slice.val)).length = _
      rw [List.intercalate_cons_cons]
      change (part.val ++ [Slash] ++ joined (second :: rest)).length = _
      rw [List.length_append, List.length_append, ih]
      simp only [List.map_cons, List.sum_cons, List.length_cons, List.length_nil]
      omega

theorem length {path : name.Name} (h : Canonical path) {out : Vec Std.U8}
    (serialized : name.Name.to_bytes path = .ok out) :
    out.val.length =
      (path.segments.val.map (fun part => part.val.length)).sum + (path.segments.val.length - 1) ∧
    out.val.length ≤ 65536 ∧ path.segments.val.length ≤ 256 := by
  obtain ⟨actual, ran, val⟩ := bytes path h
  have same := Result.ok.inj (serialized.symm.trans ran)
  subst actual
  obtain ⟨fits, _, depth, _⟩ := canonicalFacts h
  exact ⟨(congrArg List.length val).trans (joinedLength _),
    by simpa only [val] using fits, depth⟩

/-- Serialization undoes parsing on the independent spelling relation. The
root is separate: no byte string `Spells` the synthetic root. -/
theorem roundTrip {input : Slice Std.U8} {path : name.Name} (h : Spells input.val path) :
    name.Name.to_bytes path = .ok input := by
  obtain ⟨out, serialized, val⟩ := bytes path (Or.inr ⟨input.val, h⟩)
  rw [serialized, Slice.val_inj (val.trans h.2.2.2.2.2.symm)]

private theorem validAfterAscii {byte : Std.U8} {tail : List Std.U8}
    (ascii : byte.val < 128) (valid : Utf8Valid (byte :: tail)) : Utf8Valid tail := by
  generalize heq : byte :: tail = bytes at valid
  cases valid with
  | nil => contradiction
  | cons head rest =>
    cases head <;> simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
    · obtain ⟨_, rfl⟩ := heq
      exact rest
    all_goals
      obtain ⟨rfl, _⟩ := heq
      omega

-- An ASCII slash cannot occur inside a multi-byte UTF-8 scalar.
private theorem atSlash {part tail : List Std.U8} (valid : Utf8Valid (part ++ Slash :: tail)) :
    Utf8Valid part ∧ Utf8Valid tail := by
  have boundary := (valid.boundary_iff part.length).2 ⟨by simp, by
    simp only [List.drop_append_length, List.head?_cons, Option.any]
    decide⟩
  exact ⟨by simpa using boundary.2.1, validAfterAscii (by decide : Slash.val < 128)
    (by simpa using boundary.2.2)⟩

private theorem validOfJoined {parts : List name.Text} (h : Utf8Valid (joined parts)) :
    ∀ part ∈ parts, Utf8Valid part.val := by
  induction parts with
  | nil => simp
  | cons head rest ih =>
    intro part member
    cases rest with
    | nil =>
      have eq : part = head := by simpa using member
      subst part
      simpa [joined] using h
    | cons second rest =>
      have valid : Utf8Valid (head.val ++ Slash :: joined (second :: rest)) := by
        simpa only [joinedCons] using h
      obtain ⟨headValid, restValid⟩ := atSlash valid
      rcases List.mem_cons.mp member with rfl | member
      · exact headValid
      · exact ih restValid part member

theorem segmentUtf8 {path : name.Name} (h : Canonical path) {part : name.Text}
    (member : part ∈ path.segments.val) : Utf8Valid part.val :=
  validOfJoined (canonicalFacts h).2.1 part member

private theorem utf8Append {left right : List Std.U8}
    (hl : Utf8Valid left) (hr : Utf8Valid right) : Utf8Valid (left ++ right) := by
  induction hl with
  | nil => exact hr
  | cons head _ ih => simpa only [List.append_assoc] using Utf8Valid.cons head ih

private theorem validJoined {parts : List name.Text} (valid : ∀ part ∈ parts, Utf8Valid part.val) :
    Utf8Valid (joined parts) := by
  induction parts with
  | nil => exact .nil
  | cons head rest ih =>
    have headValid := valid head List.mem_cons_self
    cases rest with
    | nil => simpa [joined] using headValid
    | cons second rest =>
      have restValid := ih (fun part member => valid part (List.mem_cons_of_mem head member))
      simpa only [joinedCons, List.singleton_append] using
        utf8Append headValid (Utf8Valid.cons (.ascii (by decide : Slash.val < 128)) restValid)

theorem validBytes (path : name.Name) (h : Canonical path) {out : Vec Std.U8}
    (serialized : name.Name.to_bytes path = .ok out) : Utf8Valid out.val := by
  obtain ⟨actual, ran, val⟩ := bytes path h
  have same := Result.ok.inj (serialized.symm.trans ran)
  subst actual
  rw [val]
  exact validJoined (fun part member => segmentUtf8 h member)

private theorem joinedPrefix {parts full : List name.Text} (h : parts <+: full) :
    joined parts <+: joined full := by
  induction parts generalizing full with
  | nil => simp [joined]
  | cons head rest ih =>
    cases full with
    | nil => simp at h
    | cons first tail =>
      obtain ⟨same, hp⟩ := List.cons_prefix_cons.mp h
      subst first
      cases rest with
      | nil => cases tail <;> simp [joinedSingle, joinedCons]
      | cons second rest =>
        cases tail with
        | nil => simp at hp
        | cons next tail =>
          obtain ⟨after, eq⟩ := ih hp
          refine ⟨after, ?_⟩
          rw [joinedCons, joinedCons, List.append_assoc, List.cons_append, eq]

theorem canonicalPrefix {scope path : name.Name} (h : Canonical path) (within : Covers scope path) :
    Canonical scope := by
  by_cases root : scope.segments.val = []
  · exact Or.inl root
  · obtain ⟨fits, _, depth, valid⟩ := canonicalFacts h
    refine Or.inr ⟨joined scope.segments.val, Nat.le_trans (joinedPrefix within).length_le fits,
      validJoined (fun _ member => segmentUtf8 h (within.mem member)), root,
      Nat.le_trans within.length_le depth, fun part member => valid part (within.mem member), rfl⟩

private theorem firstPart (part : name.Text) (rest : List name.Text) (valid : Segment part.val) :
    (joined (part :: rest)).takeWhile (fun b => b.val != 47) = part.val := by
  have keep : ∀ b ∈ part.val, (b.val != 47) = true :=
    fun b member => by simp [(valid.2.2.2.2 b member).2.1]
  cases rest with
  | nil =>
    rw [joinedSingle]
    simpa only [List.append_nil, List.takeWhile_nil] using
      List.takeWhile_append_of_pos (l₂ := []) keep
  | cons second rest =>
    rw [joinedCons, List.takeWhile_append_of_pos keep]
    simp [Slash]

private theorem joinedConsNonempty (part : name.Text) (rest : List name.Text)
    (valid : Segment part.val) : joined (part :: rest) ≠ [] := by
  intro empty
  have first := firstPart part rest valid
  rw [empty] at first
  exact valid.1 first.symm

private theorem joinedInjective {left right : List name.Text}
    (lv : ∀ p ∈ left, Segment p.val) (rv : ∀ p ∈ right, Segment p.val)
    (same : joined left = joined right) : left = right := by
  induction left generalizing right with
  | nil =>
    cases right with
    | nil => rfl
    | cons part rest => exact (joinedConsNonempty part rest (rv _ List.mem_cons_self) same.symm).elim
  | cons part rest ih =>
    cases right with
    | nil => exact (joinedConsNonempty part rest (lv _ List.mem_cons_self) same).elim
    | cons other tail =>
      have heads : part = other := by
        apply Slice.val_inj
        rw [← firstPart part rest (lv _ List.mem_cons_self), same,
          firstPart other tail (rv _ List.mem_cons_self)]
      subst other
      congr 1
      cases rest with
      | nil =>
        cases tail with
        | nil => rfl
        | cons next tail =>
          rw [joinedSingle, joinedCons] at same
          have empty := List.append_cancel_left ((List.append_nil part.val).trans same)
          contradiction
      | cons next rest =>
        cases tail with
        | nil =>
          rw [joinedCons, joinedSingle] at same
          have empty := List.append_cancel_left ((List.append_nil part.val).trans same.symm)
          contradiction
        | cons after tail =>
          apply ih (fun p member => lv p (List.mem_cons_of_mem part member))
            (fun p member => rv p (List.mem_cons_of_mem part member))
          rw [joinedCons, joinedCons] at same
          exact (List.cons.inj (List.append_cancel_left same)).2

theorem segmentsOfSpelling {a b : name.Name} (ha : Canonical a) (hb : Canonical b)
    (same : List.intercalate [Slash] (a.segments.val.map Slice.val) =
      List.intercalate [Slash] (b.segments.val.map Slice.val)) : a.segments.val = b.segments.val :=
  joinedInjective (canonicalFacts ha).2.2.2 (canonicalFacts hb).2.2.2 same

theorem segmentsOfBytes {a b : name.Name} (ha : Canonical a) (hb : Canonical b)
    {left right : Vec Std.U8} (al : name.Name.to_bytes a = .ok left)
    (br : name.Name.to_bytes b = .ok right) (same : left.val = right.val) :
    a.segments.val = b.segments.val := by
  obtain ⟨aOut, aRun, aExact⟩ := bytes a ha
  obtain ⟨bOut, bRun, bExact⟩ := bytes b hb
  have aEq := Result.ok.inj (al.symm.trans aRun)
  have bEq := Result.ok.inj (br.symm.trans bRun)
  subst aOut bOut
  exact segmentsOfSpelling ha hb (aExact.symm.trans (same.trans bExact))

example : (name.Name.root >>= name.Name.to_bytes) = .ok ⟨[], by decide⟩ := rfl

example : name.Name.parse ⟨[], by decide⟩ = .ok (.Err .InvalidSegment) := rfl

local notation "u8(" n ")" => (⟨n, by decide⟩ : Std.U8)

-- U+00E9 and U+1F600 use complete UTF-8 scalars on opposite sides of '/'.
example : name.Name.to_bytes
    ⟨⟨[⟨[u8(195), u8(169)], by decide⟩, ⟨[u8(240), u8(159), u8(152), u8(128)], by decide⟩],
      by decide⟩⟩ =
    .ok ⟨[u8(195), u8(169), u8(47), u8(240), u8(159), u8(152), u8(128)], by decide⟩ := rfl

-- Preserve uppercase, spaces, '@', and decomposed e + U+0301 verbatim.
example : name.Name.to_bytes
    ⟨⟨[⟨[u8(65), u8(32), u8(64)], by decide⟩, ⟨[u8(101), u8(204), u8(129)], by decide⟩],
      by decide⟩⟩ =
    .ok ⟨[u8(65), u8(32), u8(64), u8(47), u8(101), u8(204), u8(129)], by decide⟩ := rfl

private def oneBytePart : name.Text := ⟨[u8(65)], by decide⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
example : name.Name.to_bytes ⟨⟨List.replicate 256 oneBytePart, by decide⟩⟩ =
    .ok ⟨(List.replicate 255 [u8(65), u8(47)]).flatten ++ [u8(65)], by decide⟩ := rfl

end AuthzProof.NameBytes
