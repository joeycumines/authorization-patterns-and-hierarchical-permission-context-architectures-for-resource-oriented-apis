module
public import AuthzProof.GatewayQuery
public import AuthzProof.Segments

/-! AIP-127 and `google/api/http.proto`: `Segment = "*" | "**" | LITERAL |
    Variable`. A literal is percent-encoded like the target it must match. A
    decoded segment that some reader would split, or take for a dot segment,
    is refused. Whether a name may hold it is another question (§3.4). -/
@[expose] public section
open Aeneas.Bounded authz Std.Do request.gateway
set_option linter.deprecated.syntax false
set_option autoImplicit false
namespace AuthzProof.Transcoding
open SchemaRules Grants Triple

variable {α β : Type}

abbrev Part := request.gateway.GatewaySegment
abbrev PathField := request.gateway.GatewayField

/-- The largest text an allocation can hold. -/
def Live (bs : List Std.U8) : Prop := bs.length ≤ Capacity.isizeMax
theorem Live.room {bs : List Std.U8} (h : Live bs) : bs.length + 1 < UScalarTy.Usize.size := by
  have : Capacity.isizeMax + 1 < UScalarTy.Usize.size := by decide
  unfold Live at h; omega

theorem Finds.append {x : Result (Option α)} {Q : List Std.U8 → α → Prop} {chunk} {out : alloc.vec.Vec α} (h : Finds x (Q chunk))
    (few : out.val.length + 1 < UScalarTy.Usize.size) :
    ∃ o, x = .ok o ∧ Appended Q chunk out (o.map fun a => ⟨out.val ++ [a], by simpa using few⟩) := by
  have u : ∀ {a b}, Q chunk a → Q chunk b → a = b := h.unique
  obtain ⟨o, r, l⟩ := h
  refine ⟨o, r, fun t => ?_⟩
  cases o with
  | none => exact ⟨fun h => (by cases h), fun ⟨a, q, _⟩ => by cases (l a).mpr q⟩
  | some a =>
    refine ⟨fun h => by cases h; exact ⟨a, (l a).mp rfl, rfl⟩, fun ⟨b, q, e⟩ => ?_⟩
    cases u q ((l a).mp rfl)
    simp only [Option.map_some, Option.some.injEq]
    exact Slice.val_inj e.symm

/-! ## One segment -/

def star : Std.U8 := ⟨42, by decide⟩
def slash : Std.U8 := ⟨47, by decide⟩

theorem single_bytes (bs : Slice Std.U8) : Tests (is_single_bytes bs) (bs.val = [star]) := by
  change Tests (if (bs.len != (⟨1, by decide⟩ : Std.Usize)) = true then Result.ok false else
    Slice.index_usize bs (⟨0, by decide⟩ : Std.Usize) >>= fun i => Result.ok (decide (i = star))) _
  by_cases one : bs.val.length = 1
  · obtain ⟨x, e⟩ := List.length_eq_one_iff.mp one
    have l : bs.len = (⟨1, by decide⟩ : Std.Usize) := UScalar.val_inj (by rw [Slice.len_val, one])
    have at_ : Slice.index_usize bs (⟨0, by decide⟩ : Std.Usize) = .ok x := Slice.index_usize_eq_ok_iff.mpr (List.getElem?_eq_some_iff.mp (by rw [e]; rfl))
    rw [ite_eq_right (by simp [l]), at_, bind_ok, e]
    exact ⟨_, rfl, by simp⟩
  · have l : ¬ bs.len = (⟨1, by decide⟩ : Std.Usize) := fun h => one (by rw [← Slice.len_val, h])
    rw [ite_eq_left (by simpa using l)]
    exact ⟨_, rfl, by simp; intro h; rw [h] at one; exact one rfl⟩

theorem rest_bytes (bs : Slice Std.U8) : Tests (is_rest_bytes bs) (bs.val = [star, star]) := by
  unfold is_rest_bytes
  by_cases two : bs.val.length = 2
  · obtain ⟨x, y, e⟩ : ∃ x y, bs.val = [x, y] := by
      generalize bs.val = l at two
      match l, two with
      | [x, y], _ => exact ⟨x, y, rfl⟩
    have l : bs.len = (⟨2, by decide⟩ : Std.Usize) := UScalar.val_inj (by rw [Slice.len_val, two])
    have a : Slice.index_usize bs (⟨0, by decide⟩ : Std.Usize) = .ok x := Slice.index_usize_eq_ok_iff.mpr (List.getElem?_eq_some_iff.mp (by rw [e]; rfl))
    have b : Slice.index_usize bs (⟨1, by decide⟩ : Std.Usize) = .ok y := Slice.index_usize_eq_ok_iff.mpr (List.getElem?_eq_some_iff.mp (by rw [e]; rfl))
    dsimp only
    rw [ite_eq_right (by simp [l]), a, b, e]
    simp only [bind_ok]
    by_cases h : x = (⟨42, by decide⟩ : Std.U8)
    · rw [ite_eq_left h]; exact ⟨_, rfl, by simp [star, h]⟩
    · rw [ite_eq_right h]; exact ⟨_, rfl, by simp [star, h]⟩
  · have l : ¬ bs.len = (⟨2, by decide⟩ : Std.Usize) := fun h => two (by rw [← Slice.len_val, h])
    dsimp only
    rw [ite_eq_left (by simpa using l)]
    exact ⟨_, rfl, by simp; intro h; rw [h] at two; exact two rfl⟩

/-- Every reader of a path sees one segment here, and the same one. -/
def OneSegment (bs : List Std.U8) : Prop :=
  bs ≠ [] ∧ bs.map UScalar.val ≠ [46] ∧ bs.map UScalar.val ≠ [46, 46] ∧ ∀ b ∈ bs, b.val ≠ 47 ∧ b.val ≠ 92

private theorem unsplit (xs : List Std.U8) : Tests (is_one_segment_loop0 ⟨xs⟩) (∀ b ∈ xs, b.val ≠ 47 ∧ b.val ≠ 92) := by
  induction xs with
  | nil => exact ⟨true, rfl, by simp⟩
  | cons x xs ih =>
    have turn : (x.val ≠ 47 ∧ x.val ≠ 92) ∧ is_one_segment_loop0.body ⟨x :: xs⟩ = .ok (.cont ⟨xs⟩) ∨
        ¬ (x.val ≠ 47 ∧ x.val ≠ 92) ∧ is_one_segment_loop0.body ⟨x :: xs⟩ = .ok (.done false) := by
      rcases x with ⟨n, h⟩
      simp only [is_one_segment_loop0.body, core.slice.iter.IteratorSliceIter.next, bind_ok]
      split <;> simp_all [show UScalarTy.U8.size = 256 by decide]
    change Tests (iterate _ (xs.length + 1 + 1) _) _
    rcases turn with ⟨ok, step⟩ | ⟨bad, step⟩
    · rw [iterate_step step]
      exact Tests.same ih (by simp [ok])
    · rw [iterate_done step]
      exact ⟨false, rfl, by simpa using fun a b => (bad ⟨a, b⟩).elim⟩

theorem one_segment (bs : Slice Std.U8) : Tests (is_one_segment bs) (OneSegment bs.val) := by
  rcases bs with @⟨xs, h, view⟩
  cases Subsingleton.elim view (instReverseView xs)
  obtain ⟨b, run, plain⟩ := unsplit xs
  let dot : Std.U8 := ⟨46, by decide⟩
  match xs, h with
  | [], h => exact ⟨false, rfl, by simp [OneSegment]⟩
  | [x], h =>
    by_cases at_ : x = dot
    · subst at_; exact ⟨false, rfl, by simp [OneSegment, dot]⟩
    · have other : x.val ≠ 46 := fun e => at_ (UScalar.val_inj e)
      refine ⟨b, ?_, by simp [OneSegment, other, plain]⟩
      exact (ite_eq_right at_).trans run
  | [x, y], h =>
    by_cases at_ : x = dot
    · by_cases also : y = dot
      · subst at_ also; exact ⟨false, rfl, by simp [OneSegment, dot]⟩
      · have other : y.val ≠ 46 := fun e => also (UScalar.val_inj e)
        refine ⟨b, ?_, by simp [OneSegment, other, plain]⟩
        exact (ite_eq_left at_).trans ((ite_eq_right also).trans run)
    · have other : x.val ≠ 46 := fun e => at_ (UScalar.val_inj e)
      refine ⟨b, ?_, by simp [OneSegment, other, plain]⟩
      exact (ite_eq_right at_).trans run
  | x :: y :: z :: tail, h => exact ⟨b, run, by simp [OneSegment, plain]⟩

/-- `t` is the segment that the raw text stands for. -/
structure SegmentText (raw : List Std.U8) (t : Str) : Prop where
  decoded : Decoded false raw t.bytes.val
  plain : OneSegment t.bytes.val
  text : Utf8Valid t.bytes.val

theorem SegmentText.unique {raw s t} (h : SegmentText raw s) (g : SegmentText raw t) : s = t :=
  NameParse.str_ext (h.decoded.unique g.decoded)

theorem SegmentText.nonempty {raw t} (h : SegmentText raw t) : t.bytes.val ≠ [] := h.plain.1

theorem segment_finds (raw : Slice Std.U8) (live : Live raw.val) : Finds (decode_segment raw) (SegmentText raw.val) := by
  unfold decode_segment
  refine (Finds.step (percent_decode_finds raw false live.room) rfl (Q := fun (v : alloc.vec.Vec Std.U8) (t : Str) => OneSegment v.val ∧ Utf8Valid v.val ∧ t.bytes.val = v.val)
    fun v d => ?_).same fun t => ⟨fun h => ⟨t.bytes, h.decoded, h.plain, h.text, rfl⟩, fun ⟨v, a, b, c, e⟩ => ⟨by rw [e]; exact a, by rw [e]; exact b, by rw [e]; exact c⟩⟩
  have small := d.length
  have live' : v.val.length ≤ Capacity.isizeMax := Nat.le_trans small live
  exact Finds.test (one_segment v) (fun _ => text_finds v live') (fun _ => rfl)

/-! ## The segments of a target -/

/-- The path after its first slash. An empty path has no segment at all. -/
def PathText (raw : List Std.U8) (ts : List Str) : Prop :=
  if raw = [] then ts = [] else List.Forall₂ SegmentText (raw.splitOn slash) ts

theorem PathText.unique {raw a b} (h : PathText raw a) (g : PathText raw b) : a = b := by
  unfold PathText at h g
  split at h
  · rename_i e; rw [ite_eq_left e] at g; rw [h, g]
  · rename_i e; rw [ite_eq_right e] at g
    generalize raw.splitOn slash = xs at h g
    induction h generalizing b with
    | nil => cases g; rfl
    | cons p _ ih => cases g with | cons q g => rw [p.unique q, ih g]

private theorem collect_step (raw : Slice Std.U8) (sep : Std.U8) {P : Prop} (i : Std.Usize) (inside : i.val ≤ raw.val.length) (at_ : i.val = raw.val.length ∨ raw.val[i.val]? = some sep)
    (last : i = raw.len → P) (mid : ¬ i = raw.len → Slice.index_usize raw i = .ok sep → P) : i ≤ raw.len ∧ P := by
  refine ⟨by change i.val ≤ raw.len.val; rw [Slice.len_val]; omega, ?_⟩
  by_cases h : i = raw.len
  · exact last h
  · obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.mp (at_.resolve_left fun e => h (UScalar.val_inj (e.trans (Slice.len_val _).symm)))
    exact mid h (by rw [Slice.index_usize_of_lt _ _ lt, e])

theorem path_finds (raw : Slice Std.U8) (live : Live raw.val) : Finds (split_gateway_segments raw) (fun v => PathText raw.val v.val) := by
  rw [split_gateway_segments, Primitives.slice_is_empty_exact, bind_ok]
  by_cases empty : raw.val = []
  · rw [ite_eq_left (decide_eq_true empty)]
    exact .some fun v => by rw [PathText, ite_eq_left empty]; exact ⟨fun h => Slice.val_inj h, fun h => h ▸ rfl⟩
  rw [ite_eq_right (by simp [empty])]
  refine (collects (Q := fun _ => SegmentText) (body := fun s => split_gateway_segments_loop.body raw s.1 s.2.1 s.2.2) raw slash live.room ?_ ?_ ?_
    (fuel := LoopBound.steps ((alloc.vec.Vec.new _, ⟨0, by decide⟩, ⟨0, by decide⟩) : Collecting Str)) (by have := live.room; simp only [LoopBound.steps]; omega)).same
    fun v => by rw [PathText, ite_eq_right empty, lined_plain]
  · intro out start i j x here next other
    obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.mp here
    have a : i ≤ raw.len := by change i.val ≤ raw.len.val; rw [Slice.len_val]; omega
    have b : ¬ i = raw.len := fun h => by have := congrArg UScalar.val h; rw [Slice.len_val] at this; omega
    have c : ¬ x = (⟨47, by decide⟩ : Std.U8) := other
    simp only [split_gateway_segments_loop.body, a, b, ite_true, ite_false, Slice.index_usize_of_lt _ _ lt, e, c, bind_ok, advance_known i j next]
  · intro out start i j le inside next at_ grown
    have room := live.room
    have few : out.val.length + 1 < UScalarTy.Usize.size := by omega
    obtain ⟨_, tail, n, chunk, _, r₁, r₂, r₃, whole⟩ := piece_cut le inside
    have live' : Live chunk.val := by unfold Live at live ⊢; rw [whole]; exact Nat.le_trans piece_length live
    obtain ⟨o, run, reads⟩ := (segment_finds chunk live').append few
    rw [whole] at reads
    refine ⟨_, ?_, reads⟩
    have push : push_gateway_segment raw start i out = .ok (match o with | none => (false, out) | some t => (true, ⟨out.val ++ [t], by simpa using few⟩)) := by
      simp only [push_gateway_segment, r₁, r₂, r₃, run, bind_ok]
      cases o <;> simp only [alloc.vec.Vec.push_of_lt out _ few, bind_ok]
    obtain ⟨a, shape⟩ : i ≤ raw.len ∧ split_gateway_segments_loop.body raw out start i = (push_gateway_segment raw start i out >>= fun r =>
        if r.1 = true then i + (⟨1, by decide⟩ : Std.Usize) >>= fun s => .ok (.cont (r.2, s, s)) else .ok (.done none)) := by
      have a : i ≤ raw.len := by change i.val ≤ raw.len.val; rw [Slice.len_val]; omega
      refine collect_step raw slash i inside at_ (fun h => ?_) (fun h g => ?_)
      · simp only [split_gateway_segments_loop.body, a, ite_true, ite_eq_left h]
      · have s : slash = (⟨47, by decide⟩ : Std.U8) := rfl
        simp only [split_gateway_segments_loop.body, a, h, ite_true, ite_false, g, bind_ok, s]
    rw [shape, push]
    cases o <;> simp only [bind_ok, Option.map_none, Option.map_some, Bool.false_eq_true, ite_true, ite_false, advance_known i j next]
  · intro out i e
    have a : ¬ i ≤ raw.len := by change ¬ i.val ≤ raw.len.val; rw [Slice.len_val]; omega
    simp only [split_gateway_segments_loop.body, a, ite_false]

/-! ## The pieces of a template -/

inductive PartText : List Std.U8 → Part → Prop
  | rest : PartText [star, star] .Rest
  | single : PartText [star] .Single
  | literal {raw t} : Literal raw → SegmentText raw t → PartText raw (.Literal t)

private theorem literal_no_star {xs : List Std.U8} (h : Literal xs) : star ∉ xs := fun m => (h.2 star m).2.2.2.2 rfl

theorem PartText.unique {raw p q} (h : PartText raw p) (g : PartText raw q) : p = q := by
  cases h with
  | rest => cases g with | rest => rfl | literal l => exact (literal_no_star l (by simp)).elim
  | single => cases g with | single => rfl | literal l => exact (literal_no_star l (by simp)).elim
  | literal l s => cases g with
    | rest => exact (literal_no_star l (by simp)).elim
    | single => exact (literal_no_star l (by simp)).elim
    | literal _ s' => rw [s.unique s']

theorem part_finds (raw : Slice Std.U8) (live : Live raw.val) : Finds (parse_gateway_part raw) (PartText raw.val) := by
  unfold parse_gateway_part
  obtain ⟨b, r, i⟩ := rest_bytes raw
  rw [r, bind_ok]
  cases b with
  | true => rw [ite_eq_left rfl, i.mp rfl]; exact .some fun p => ⟨fun h => h.unique .rest, fun h => h ▸ .rest⟩
  | false =>
  have noRest : raw.val ≠ [star, star] := fun h => by cases i.mpr h
  rw [ite_eq_right (by simp)]
  obtain ⟨b, r, i⟩ := single_bytes raw
  rw [r, bind_ok]
  cases b with
  | true => rw [ite_eq_left rfl, i.mp rfl]; exact .some fun p => ⟨fun h => h.unique .single, fun h => h ▸ .single⟩
  | false =>
  have noSingle : raw.val ≠ [star] := fun h => by cases i.mpr h
  rw [ite_eq_right (by simp)]
  refine (Finds.test (literal raw) (P := fun p => ∃ t, SegmentText raw.val t ∧ p = .Literal t) (fun _ => ?_) (fun _ => rfl)).same fun p => ?_
  · exact Finds.step (segment_finds raw live) rfl fun t _ => .some fun p => Iff.rfl
  · constructor
    · intro h
      generalize e : raw.val = bs at h noRest noSingle
      cases h with
      | rest => exact (noRest rfl).elim
      | single => exact (noSingle rfl).elim
      | literal l s => exact ⟨l, _, s, rfl⟩
    · rintro ⟨l, t, s, rfl⟩; exact .literal l s

/-- `**` closes a path. -/
def ClosingPart (last : Bool) (raw : List Std.U8) (p : Part) : Prop := PartText raw p ∧ (p = .Rest → last = true)

/-- What a variable spells after its `=`. -/
def Spec (raw : List Std.U8) (ps : List Part) : Prop := Lined ClosingPart (raw.splitOn slash) ps

theorem spec_finds (raw : Slice Std.U8) (live : Live raw.val) : Finds (parse_gateway_path raw) (fun v => Spec raw.val v.val) := by
  rw [parse_gateway_path, Primitives.slice_is_empty_exact, bind_ok]
  by_cases empty : raw.val = []
  · rw [ite_eq_left (decide_eq_true empty)]
    refine .none fun v h => ?_
    rw [Spec, empty, List.splitOn_nil] at h
    generalize v.val = ps at h
    cases h with
    | cons p _ => cases p.1 with | literal l _ => exact l.1 rfl
  rw [ite_eq_right (by simp [empty])]
  refine (collects (Q := ClosingPart) (body := fun s => parse_gateway_path_loop.body raw s.1 s.2.1 s.2.2) raw slash live.room ?_ ?_ ?_
    (fuel := LoopBound.steps ((alloc.vec.Vec.new _, ⟨0, by decide⟩, ⟨0, by decide⟩) : Collecting Part)) (by have := live.room; simp only [LoopBound.steps]; omega))
  · intro out start i j x here next other
    obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.mp here
    have a : i ≤ raw.len := by change i.val ≤ raw.len.val; rw [Slice.len_val]; omega
    have b : ¬ i = raw.len := fun h => by have := congrArg UScalar.val h; rw [Slice.len_val] at this; omega
    have c : ¬ x = (⟨47, by decide⟩ : Std.U8) := other
    simp only [parse_gateway_path_loop.body, a, b, ite_true, ite_false, Slice.index_usize_of_lt _ _ lt, e, c, bind_ok, advance_known i j next]
  · intro out start i j le inside next at_ grown
    have room := live.room
    have few : out.val.length + 1 < UScalarTy.Usize.size := by omega
    obtain ⟨_, tail, n, chunk, _, r₁, r₂, r₃, whole⟩ := piece_cut le inside
    have live' : Live chunk.val := by unfold Live at live ⊢; rw [whole]; exact Nat.le_trans piece_length live
    have found : Finds (parse_gateway_segment raw start i) (ClosingPart (decide (i.val = raw.val.length)) (piece raw.val start.val i.val)) := by
      simp only [parse_gateway_segment, r₁, r₂, r₃, bind_ok]
      rw [← whole]
      obtain ⟨b, r, l⟩ := rest_bytes chunk
      rw [r, bind_ok]
      cases b with
      | false =>
        rw [ite_eq_right (by simp)]
        exact (part_finds chunk live').same fun p => ⟨fun h => h.1, fun h => ⟨h, fun e => by
          subst e
          generalize chunk.val = bs at h l
          cases h; cases l.mpr rfl⟩⟩
      | true =>
        rw [ite_eq_left rfl]
        by_cases h : i = raw.len
        · rw [ite_eq_right (by simp [h])]
          have : i.val = raw.val.length := by rw [h, Slice.len_val]
          exact (part_finds chunk live').same fun p => ⟨fun h => h.1, fun h => ⟨h, fun _ => decide_eq_true this⟩⟩
        · rw [ite_eq_left (by simpa using h)]
          have : ¬ i.val = raw.val.length := fun e => h (UScalar.val_inj (e.trans (Slice.len_val _).symm))
          refine .none fun p ⟨q, c⟩ => ?_
          rw [l.mp rfl] at q
          have := c (q.unique .rest)
          simp_all
    obtain ⟨o, run, reads⟩ := found.append (Q := ClosingPart (decide (i.val = raw.val.length))) few
    refine ⟨_, ?_, reads⟩
    obtain ⟨a, shape⟩ : i ≤ raw.len ∧ parse_gateway_path_loop.body raw out start i = (parse_gateway_segment raw start i >>= fun o => match o with
        | none => .ok (.done none)
        | some p => alloc.vec.Vec.push out p >>= fun t => i + (⟨1, by decide⟩ : Std.Usize) >>= fun s => .ok (.cont (t, s, s))) := by
      have a : i ≤ raw.len := by change i.val ≤ raw.len.val; rw [Slice.len_val]; omega
      refine collect_step raw slash i inside at_ (fun h => ?_) (fun h g => ?_)
      · simp only [parse_gateway_path_loop.body, a, ite_true, ite_eq_left h, run, bind_ok]; cases o <;> rfl
      · have s : slash = (⟨47, by decide⟩ : Std.U8) := rfl
        simp only [parse_gateway_path_loop.body, a, h, ite_true, ite_false, g, bind_ok, s, run]; cases o <;> rfl
    rw [shape, run]
    cases o <;> simp only [bind_ok, Option.map_none, Option.map_some, alloc.vec.Vec.push_of_lt out _ few, advance_known i j next]
  · intro out i e
    have a : ¬ i ≤ raw.len := by change ¬ i.val ≤ raw.len.val; rw [Slice.len_val]; omega
    simp only [parse_gateway_path_loop.body, a, ite_false]

#print axioms path_finds
#print axioms spec_finds
end AuthzProof.Transcoding
