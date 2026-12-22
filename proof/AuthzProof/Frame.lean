module
public import AuthzProof.Field

/-! Physical protobuf framing (§4.2 and §4.4). The grammar keeps every
    occurrence, including unknown fields and both delimiter markers. Schema
    interpretation and application presence are separate from framing. -/

@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)

namespace AuthzProof.Frame

open Varint (Bytes)

abbrev Decoded := core.result.Result (Vec wire.Field) wire.Error
abbrev Occurrences := core.result.Result (List wire.Field) wire.Error

def limit : wire.Frame → Nat
  | .Descriptor => 16777216
  | .Message => 4194304

/-- The head of the stack is the innermost unmatched opening. Only a
    message can open or close a delimiter. -/
inductive Delimiter : wire.Frame → wire.Field → List Std.U32 → List Std.U32 → Prop
  | ordinary (notStart : value ≠ .Start) (notEnd : value ≠ .End) :
      Delimiter frame ⟨number, value⟩ stack stack
  | opens : Delimiter .Message ⟨number, .Start⟩ stack (number :: stack)
  | closes : Delimiter .Message ⟨number, .End⟩ (number :: stack) stack

theorem Delimiter.unique {frame field stack a b}
    (left : Delimiter frame field stack a) (right : Delimiter frame field stack b) : a = b := by
  cases left <;> cases right <;> first | rfl | contradiction

def prepend (field : wire.Field) : Occurrences → Occurrences
  | .Ok fields => .Ok (field :: fields)
  | .Err reason => .Err reason

/-- A derivation consumes successive fields from the left. A refusal has a
    prefix of valid occurrences followed by the first malformed field or
    unmatched marker, or by end of input with an opening still on the stack. -/
inductive Suffix (frame : wire.Frame) : Bytes → List Std.U32 → Occurrences → Prop
  | complete : Suffix frame [] [] (.Ok [])
  | unterminated : Suffix frame [] (number :: stack) (.Err .InvalidGroup)
  | malformed (nonempty : xs ≠ []) (bad : Field.Meaning xs (.Err reason)) :
      Suffix frame xs stack (.Err reason)
  | rejected (part : Field.Meaning xs (.Ok (width, field)))
      (bad : ∀ after, ¬ Delimiter frame field stack after) :
      Suffix frame xs stack (.Err .InvalidGroup)
  | more (part : Field.Meaning xs (.Ok (width, field)))
      (marks : Delimiter frame field stack after)
      (rest : Suffix frame (xs.drop width.val) after answer) :
      Suffix frame xs stack (prepend field answer)

private theorem noFieldAtEnd (part : Field.Meaning [] (.Ok (width, field))) : False :=
  Nat.not_lt_of_ge part.consumption.2 part.consumption.1

theorem Suffix.unique {frame xs stack a b}
    (left : Suffix frame xs stack a) (right : Suffix frame xs stack b) : a = b := by
  induction left generalizing b with
  | complete | unterminated =>
    cases right <;> first
      | rfl
      | rename_i nonempty _
        exact (nonempty rfl).elim
      | exfalso
        apply noFieldAtEnd
        assumption
  | malformed nonempty bad =>
    cases right with
    | complete | unterminated => exact (nonempty rfl).elim
    | malformed _ other =>
      cases bad.unique other
      rfl
    | rejected part _ | more part _ _ => cases bad.unique part
  | rejected part bad =>
    cases right with
    | complete | unterminated =>
      exact (noFieldAtEnd part).elim
    | malformed _ other => cases part.unique other
    | rejected _ _ => rfl
    | more other marks _ =>
      cases part.unique other
      exact (bad _ marks).elim
  | more part marks _ ih =>
    cases right with
    | complete | unterminated =>
      exact (noFieldAtEnd part).elim
    | malformed _ bad => cases part.unique bad
    | rejected other bad =>
      cases part.unique other
      exact (bad _ marks).elim
    | more other marks' rest =>
      cases part.unique other
      cases marks.unique marks'
      exact congrArg _ (ih rest)

private theorem Suffix.occurrence_bound {frame xs stack answer} (read : Suffix frame xs stack answer) :
    match answer with
    | .Ok fields => fields.length ≤ xs.length
    | .Err _ => True := by
  induction read with
  | complete => exact Nat.le_refl _
  | unterminated | malformed | rejected => trivial
  | @more xs width field stack after answer part marks rest ih =>
    cases answer with
    | Err => trivial
    | Ok fields =>
      have used : 1 ≤ width.val := part.consumption.1
      change fields.length ≤ (xs.drop width.val).length at ih
      change (field :: fields).length ≤ xs.length
      simp only [List.length_cons, List.length_drop] at ih ⊢
      calc
        fields.length + 1 ≤ (xs.length - width.val) + 1 := Nat.succ_le_succ ih
        _ ≤ (xs.length - width.val) + width.val := Nat.add_le_add_left used _
        _ = xs.length := Nat.sub_add_cancel part.consumption.2

/-- The physical size limit applies even if the first byte is malformed. -/
inductive Meaning (frame : wire.Frame) (xs : Bytes) : Decoded → Prop
  | oversized (size : limit frame < xs.length) : Meaning frame xs (.Err .TooLarge)
  | refused (size : xs.length ≤ limit frame) (reads : Suffix frame xs [] (.Err reason)) :
      Meaning frame xs (.Err reason)
  | decoded (size : xs.length ≤ limit frame) (reads : Suffix frame xs [] (.Ok out.val)) :
      Meaning frame xs (.Ok out)

theorem Meaning.unique {frame xs a b}
    (left : Meaning frame xs a) (right : Meaning frame xs b) : a = b := by
  cases left with
  | oversized big =>
    cases right with
    | oversized => rfl
    | refused fits _ | decoded fits _ => exact (Nat.not_le_of_gt big fits).elim
  | refused fits reads =>
    cases right with
    | oversized big => exact (Nat.not_le_of_gt big fits).elim
    | refused _ other =>
      cases reads.unique other
      rfl
    | decoded _ other => cases reads.unique other
  | decoded fits reads =>
    cases right with
    | oversized big => exact (Nat.not_le_of_gt big fits).elim
    | refused _ other => cases reads.unique other
    | decoded _ other =>
      exact congrArg core.result.Result.Ok
        (Slice.val_inj (core.result.Result.Ok.inj (reads.unique other)))

theorem Meaning.success_bounds (meaning : Meaning frame xs (.Ok out)) :
    out.val.length ≤ xs.length ∧ xs.length ≤ limit frame := by
  cases meaning with
  | decoded fits reads => exact ⟨reads.occurrence_bound, fits⟩

abbrev State := wire.Frame × Std.Usize × Vec wire.Field × Vec Std.U32

/-- The position is within the input. Each emitted occurrence consumed at
    least one byte; each live opener corresponds to an emitted occurrence.
    The Rust vector stores openings from oldest to newest. -/
structure Invariant (input : Slice Std.U8) (frame : wire.Frame) (offset : Std.Usize)
    (fields : Vec wire.Field) (groups : Vec Std.U32) : Prop where
  position : offset.val ≤ input.val.length
  occurrences : fields.val.length ≤ offset.val
  openings : groups.val.length ≤ fields.val.length
  descriptor : frame = .Descriptor → groups.val = []

theorem Invariant.groups_le_consumed
    (inv : Invariant input frame offset fields groups) : groups.val.length ≤ offset.val :=
  Nat.le_trans inv.openings inv.occurrences

/-- Exact view of a call starting inside the loop. Any success appends the
    remaining occurrences to the existing prefix. A refusal yields no
    partial result. -/
def LoopMeaning (frame : wire.Frame) (xs : Bytes) (fields : List wire.Field)
    (stack : List Std.U32) (answer : Decoded) : Prop :=
  match answer with
  | .Ok out => ∃ tail, Suffix frame xs stack (.Ok tail) ∧ out.val = fields ++ tail
  | .Err reason => Suffix frame xs stack (.Err reason)

theorem LoopMeaning.unique {frame xs fields stack a b}
    (left : LoopMeaning frame xs fields stack a) (right : LoopMeaning frame xs fields stack b) :
    a = b := by
  cases a <;> cases b
  · obtain ⟨a, reads, out⟩ := left
    obtain ⟨b, other, out'⟩ := right
    have eq := core.result.Result.Ok.inj (reads.unique other)
    exact congrArg core.result.Result.Ok (Slice.val_inj (out.trans (eq ▸ out').symm))
  · obtain ⟨_, reads, _⟩ := left
    cases reads.unique right
  · obtain ⟨_, reads, _⟩ := right
    cases reads.unique left
  · cases Suffix.unique left right
    rfl

abbrev body (input : Slice Std.U8) : State → Result (ControlFlow State Decoded) :=
  fun (frame, offset, fields, groups) => wire.decode_loop.body input frame offset fields groups

/-- The machine step is related to either the exact terminal answer or one
    grammatical occurrence, with evidence of the byte position and both
    updated vectors. -/
inductive Step (input : Slice Std.U8) (frame : wire.Frame) (offset : Std.Usize)
    (fields : Vec wire.Field) (groups : Vec Std.U32) : ControlFlow State Decoded → Prop
  | stop (answer : LoopMeaning frame (input.val.drop offset.val) fields.val groups.val.reverse r) :
      Step input frame offset fields groups (.done r)
  | next (part : Field.Meaning (input.val.drop offset.val) (.Ok (width, field)))
      (marks : Delimiter frame field groups.val.reverse groups'.val.reverse)
      (position : offset'.val = offset.val + width.val) (kept : fields'.val = fields.val ++ [field])
      (inv : Invariant input frame offset' fields' groups') :
      Step input frame offset fields groups (.cont (frame, offset', fields', groups'))

private theorem split_at (input : Slice Std.U8) (offset : Std.Usize)
    (fits : offset.val ≤ input.val.length) :
    ∃ front rest, core.slice.Slice.split_at input offset = .ok (front, rest) ∧
      rest.val = input.val.drop offset.val := by
  rw [core.slice.Slice.split_at, dite_eq_left (show offset.val ≤ input.len.val by simpa using fits)]
  exact ⟨_, _, rfl, suffix_eq_drop _ _⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem body_total (input : Slice Std.U8) (frame : wire.Frame) (offset : Std.Usize)
    (fields : Vec wire.Field) (groups : Vec Std.U32) (inv : Invariant input frame offset fields groups) :
    ∃ flow, body input (frame, offset, fields, groups) = .ok flow ∧
      Step input frame offset fields groups flow := by
  by_cases pending : offset < input.len
  · obtain ⟨front, rest, split, suffix⟩ := split_at input offset inv.position
    obtain ⟨answer, got, reading⟩ := Field.total rest
    rw [suffix] at reading
    have moreBytes : input.val.drop offset.val ≠ [] := by
      intro noBytes
      have len := congrArg List.length noBytes
      rw [List.length_drop] at len
      change offset.val < input.len.val at pending
      rw [Slice.len_val] at pending
      simp only [List.length_nil] at len
      omega
    unfold body wire.decode_loop.body
    simp only [ite_eq_left pending, split, bind_ok, got]
    cases answer with
    | Err reason => exact ⟨_, rfl, .stop (.malformed moreBytes reading)⟩
    | Ok pair =>
      obtain ⟨width, ⟨number, value⟩⟩ := pair
      have consumed := reading.consumption
      rw [List.length_drop] at consumed
      have atNext : offset.val + width.val ≤ input.val.length := by omega
      have room := input.bound
      let next : Std.Usize := ⟨offset.val + width.val, by omega⟩
      have advance : offset + width = Result.ok next := UScalar.add_eq_ok_iff.mpr rfl
      have fieldRoom : fields.val.length + 1 < UScalarTy.Usize.size := by
        have := inv.occurrences
        omega
      let field : wire.Field := ⟨number, value⟩
      let out : Vec wire.Field := ⟨fields.val ++ [field], by simpa using fieldRoom⟩
      have pushField : fields.push field = .ok out := Vec.push_of_lt fields field fieldRoom
      have outLen : out.val.length = fields.val.length + 1 := by simp [out]
      have kept : out.val.length ≤ next.val := by
        rw [outLen]
        have := inv.occurrences
        change _ ≤ offset.val + width.val
        omega
      dsimp only [field] at pushField
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      cases value with
      | Start =>
        cases frame with
        | Descriptor =>
          refine ⟨_, rfl, .stop (.rejected reading ?_)⟩
          intro after allowed
          cases allowed with
          | ordinary h _ => exact h rfl
        | Message =>
          have groupRoom : groups.val.length + 1 < UScalarTy.Usize.size :=
            Nat.lt_of_le_of_lt (Nat.succ_le_succ inv.openings) fieldRoom
          let opened : Vec Std.U32 := ⟨groups.val ++ [number], by simpa using groupRoom⟩
          have pushGroup : groups.push number = .ok opened := Vec.push_of_lt groups number groupRoom
          have allowed : Delimiter .Message ⟨number, .Start⟩ groups.val.reverse opened.val.reverse := by
            simp only [opened, List.reverse_append, List.reverse_singleton, List.singleton_append]
            exact .opens
          refine ⟨.cont (.Message, next, out, opened), ?_, .next reading allowed rfl rfl
            ⟨atNext, kept, ?_, by intro h; cases h⟩⟩
          · simp only [pushGroup, advance, bind_ok, pushField]
          · simpa [opened, out] using inv.openings
      | End =>
        by_cases empty : groups.val = []
        · have pop : groups.pop = .ok (none, groups) := by
            rw [show groups = Vec.new Std.U32 from Slice.val_inj empty]
            rfl
          refine ⟨.done (.Err .InvalidGroup), ?_, .stop (.rejected reading ?_)⟩
          · simp only [pop, bind_ok]
          · intro after allowed
            rw [empty] at allowed
            cases allowed with
            | ordinary _ h => exact h rfl
        · cases stackEq : groups.val.reverse with
          | nil => exact (empty (List.reverse_eq_nil_iff.mp stackEq)).elim
          | cons opener stack =>
            have stackLen : stack.length ≤ groups.val.length := by
              have eq := congrArg List.length stackEq
              simp at eq
              omega
            let closed : Vec Std.U32 :=
              ⟨stack.reverse, by simpa using Nat.lt_of_le_of_lt stackLen groups.bound⟩
            have snoc : groups.val = closed.val ++ [opener] := by
              simpa [closed] using congrArg List.reverse stackEq
            have pop : groups.pop = .ok (some opener, closed) := by
              have fits : (closed.val ++ [opener]).length < UScalarTy.Usize.size := snoc ▸ groups.bound
              have eq : groups = (⟨closed.val ++ [opener], fits⟩ : Vec Std.U32) := Slice.val_inj snoc
              rw [eq]
              exact Vec.pop_snoc closed opener fits
            have message : frame = .Message := by
              cases frame with
              | Message => rfl
              | Descriptor => exact (empty (inv.descriptor rfl)).elim
            by_cases matched : opener = number
            · have allowed : Delimiter frame ⟨number, .End⟩ groups.val.reverse closed.val.reverse := by
                rw [message, stackEq, ← matched]
                simpa [closed] using (Delimiter.closes (number := opener) (stack := stack))
              refine ⟨.cont (frame, next, out, closed), ?_, .next reading allowed rfl rfl
                ⟨atNext, kept, ?_, by rw [message]; intro h; cases h⟩⟩
              · simp only [pop, bind_ok, ite_eq_left matched, advance, pushField]
              · have := inv.openings
                simp only [closed, List.length_reverse, outLen]
                omega
            · refine ⟨.done (.Err .InvalidGroup), ?_, .stop (.rejected reading ?_)⟩
              · simp only [pop, bind_ok, ite_eq_right matched]
              · intro after allowed
                rw [stackEq] at allowed
                cases allowed with
                | ordinary _ h => exact h rfl
                | closes => exact matched rfl
      | Varint | Fixed64 | Bytes | Fixed32 =>
        all_goals
          refine ⟨.cont (frame, next, out, groups), ?_,
            .next reading (.ordinary (by intro h; cases h) (by intro h; cases h)) rfl rfl
              ⟨atNext, kept, ?_, inv.descriptor⟩⟩
          · simp only [advance, bind_ok, pushField]
          · rw [outLen]
            exact Nat.le_trans inv.openings (Nat.le_succ _)
  · have noBytes : input.val.drop offset.val = [] := by
      change ¬ offset.val < input.len.val at pending
      rw [Slice.len_val] at pending
      exact List.drop_eq_nil_of_le (Nat.le_of_not_gt pending)
    by_cases empty : groups.val = []
    · have test : groups.is_empty = .ok true := by simp [Vec.is_empty, empty]
      refine ⟨.done (.Ok fields), ?_, .stop ?_⟩
      · simp [body, wire.decode_loop.body, pending, test]
      · rw [noBytes, empty]
        exact ⟨[], .complete, (List.append_nil _).symm⟩
    · have test : groups.is_empty = .ok false := by
        cases h : groups.val with
        | nil => exact (empty h).elim
        | cons => simp [Vec.is_empty, h]
      refine ⟨.done (.Err .InvalidGroup), ?_, .stop ?_⟩
      · simp [body, wire.decode_loop.body, pending, test]
      · rw [noBytes]
        cases h : groups.val.reverse with
        | nil => exact (empty (List.reverse_eq_nil_iff.mp h)).elim
        | cons => exact .unterminated

theorem body_progress (h : body input (frame, offset, fields, groups) =
    .ok (.cont (frame', offset', fields', groups'))) (inv : Invariant input frame offset fields groups) :
    frame' = frame ∧ offset.val < offset'.val ∧
      Invariant input frame' offset' fields' groups' := by
  obtain ⟨_, eq, spec⟩ := body_total input frame offset fields groups inv
  rw [h] at eq
  cases eq
  cases spec with
  | next part _ position _ nextInv =>
    exact ⟨rfl, by rw [position]; exact Nat.lt_add_of_pos_right part.consumption.1, nextInv⟩

private theorem prepend_meaning {frame : wire.Frame} {input : Slice Std.U8}
    {offset next width : Std.Usize} {groups groups' : Vec Std.U32}
    {fields fields' : Vec wire.Field} {field : wire.Field} {answer : Decoded}
    (part : Field.Meaning (input.val.drop offset.val) (.Ok (width, field)))
    (marks : Delimiter frame field groups.val.reverse groups'.val.reverse)
    (position : next.val = offset.val + width.val) (kept : fields'.val = fields.val ++ [field])
    (tail : LoopMeaning frame (input.val.drop next.val) fields'.val groups'.val.reverse answer) :
    LoopMeaning frame (input.val.drop offset.val) fields.val groups.val.reverse answer := by
  rw [position, ← List.drop_drop] at tail
  cases answer with
  | Ok out =>
    obtain ⟨rest, reads, layout⟩ := tail
    exact ⟨field :: rest, .more part marks reads, by simp [layout, kept, List.append_assoc]⟩
  | Err reason => exact .more part marks tail

/-- A finite run counts only body executions, including the final test or
    refusal. The byte bound is stronger than the translator's index budget. -/
theorem loop_runs (input : Slice Std.U8) (frame : wire.Frame) (offset : Std.Usize)
    (fields : Vec wire.Field) (groups : Vec Std.U32) (inv : Invariant input frame offset fields groups) :
    ∃ steps answer, steps ≤ input.val.length - offset.val + 1 ∧
      Runs (body input) (frame, offset, fields, groups) steps (.ok answer) ∧
      LoopMeaning frame (input.val.drop offset.val) fields.val groups.val.reverse answer := by
  generalize remainingEq : input.val.length - offset.val = remaining
  induction remaining using Nat.strongRecOn generalizing offset fields groups with
  | ind remaining ih =>
    obtain ⟨_, got, spec⟩ := body_total input frame offset fields groups inv
    cases spec with
    | stop terminal => exact ⟨1, _, by omega, .done got, terminal⟩
    | @next width field offset' fields' groups' part marks position kept nextInv =>
      have progress := part.consumption.1
      have pos := nextInv.position
      have fewer : input.val.length - offset'.val < remaining := by omega
      obtain ⟨steps, answer, bound, run, tail⟩ :=
        ih (input.val.length - offset'.val) fewer offset' fields' groups' nextInv rfl
      exact ⟨steps + 1, answer, by omega, .cont got run,
        prepend_meaning part marks position kept tail⟩

theorem loop_total (input : Slice Std.U8) (frame : wire.Frame) (offset : Std.Usize)
    (fields : Vec wire.Field) (groups : Vec Std.U32) (inv : Invariant input frame offset fields groups) :
    ∃ answer, wire.decode_loop input frame offset fields groups = .ok answer ∧
      LoopMeaning frame (input.val.drop offset.val) fields.val groups.val.reverse answer := by
  obtain ⟨steps, answer, bound, run, result⟩ := loop_runs input frame offset fields groups inv
  refine ⟨answer, run.iterate_eq ?_, result⟩
  change steps ≤ UScalarTy.Usize.size - offset.val
  apply Nat.le_trans bound
  rw [← Nat.sub_add_comm inv.position]
  exact Nat.sub_le_sub_right input.bound offset.val

theorem loop_exact_result (input : Slice Std.U8) (frame : wire.Frame) (offset : Std.Usize)
    (fields : Vec wire.Field) (groups : Vec Std.U32) (inv : Invariant input frame offset fields groups)
    (answer : Decoded) :
    wire.decode_loop input frame offset fields groups = .ok answer ↔
      LoopMeaning frame (input.val.drop offset.val) fields.val groups.val.reverse answer := by
  obtain ⟨actual, eq, meaning⟩ := loop_total input frame offset fields groups inv
  rw [eq, Result.ok.injEq]
  exact ⟨fun same => same ▸ meaning, meaning.unique⟩

private theorem decode_with_limit (input : Slice Std.U8) (frame : wire.Frame) :
    wire.decode input frame =
      if limit frame < input.val.length then .ok (.Err .TooLarge)
      else wire.decode_loop input frame ⟨0, by decide⟩ (Vec.new wire.Field) (Vec.new Std.U32) := by
  rw [← input.len_val]
  cases frame <;> rfl

theorem total (input : Slice Std.U8) (frame : wire.Frame) :
    ∃ answer, wire.decode input frame = .ok answer ∧ Meaning frame input.val answer := by
  rw [decode_with_limit]
  by_cases tooLarge : limit frame < input.val.length
  · exact ⟨_, ite_eq_left tooLarge, .oversized tooLarge⟩
  rw [ite_eq_right tooLarge]
  have fits := Nat.le_of_not_gt tooLarge
  obtain ⟨answer, eq, spec⟩ := loop_total input frame ⟨0, by decide⟩
    (Vec.new wire.Field) (Vec.new Std.U32) ⟨Nat.zero_le _, Nat.le_refl _, Nat.le_refl _, fun _ => rfl⟩
  refine ⟨answer, eq, ?_⟩
  cases answer with
  | Err reason => exact .refused fits spec
  | Ok out =>
    obtain ⟨tail, reads, same⟩ := spec
    exact .decoded fits (same.symm ▸ reads)

theorem exact_result (input : Slice Std.U8) (frame : wire.Frame) (answer : Decoded) :
    wire.decode input frame = .ok answer ↔ Meaning frame input.val answer := by
  obtain ⟨actual, eq, meaning⟩ := total input frame
  rw [eq, Result.ok.injEq]
  exact ⟨fun same => same ▸ meaning, meaning.unique⟩

theorem no_backend_fault (input : Slice Std.U8) (frame : wire.Frame) :
    (∀ fault, wire.decode input frame ≠ .fail fault) ∧ wire.decode input frame ≠ .exhausted := by
  obtain ⟨_, eq, _⟩ := total input frame
  rw [eq]
  constructor
  · intro _ h
    cases h
  · intro h
    cases h

section Closed

private def mixed : Slice Std.U8 :=
  (Str.ofBytes [0x88, 0, 0xac, 2, 17, 1, 2, 3, 4, 5, 6, 7, 8, 10, 0x82, 0, 0, 0xff, 29, 9, 10, 11, 12]).bytes

private def firstField : wire.Field := ⟨⟨1, by decide⟩, .Varint ⟨300, by decide⟩⟩
private def secondField : wire.Field := ⟨⟨2, by decide⟩, .Fixed64 ⟨0x0807060504030201, by decide⟩⟩
private def thirdField : wire.Field := ⟨⟨1, by decide⟩, .Bytes (Str.ofBytes [0, 255]).bytes⟩
private def fourthField : wire.Field := ⟨⟨3, by decide⟩, .Fixed32 ⟨0x0c0b0a09, by decide⟩⟩

private theorem ordered :
    wire.decode mixed .Descriptor =
      .ok (.Ok ⟨[firstField, secondField, thirdField, fourthField], by decide⟩) := rfl

private def mixedPrefix (len : Nat) : Slice Std.U8 :=
  ⟨mixed.val.take len, by rw [List.length_take]; exact Nat.lt_of_le_of_lt (Nat.min_le_right ..) mixed.bound⟩

private theorem exact_cuts :
    wire.decode (mixedPrefix 4) .Descriptor = .ok (.Ok ⟨[firstField], by decide⟩) ∧
    wire.decode (mixedPrefix 13) .Descriptor = .ok (.Ok ⟨[firstField, secondField], by decide⟩) ∧
    wire.decode (mixedPrefix 18) .Descriptor = .ok (.Ok ⟨[firstField, secondField, thirdField], by decide⟩) :=
  ⟨rfl, rfl, rfl⟩

private def cutTruncated (len : Nat) : Prop :=
  wire.decode (mixedPrefix len) .Descriptor = .ok (.Err .Truncated)

private theorem truncated_cuts :
    cutTruncated 1 ∧ cutTruncated 2 ∧ cutTruncated 3 ∧
    cutTruncated 5 ∧ cutTruncated 6 ∧ cutTruncated 7 ∧ cutTruncated 8 ∧
    cutTruncated 9 ∧ cutTruncated 10 ∧ cutTruncated 11 ∧ cutTruncated 12 ∧
    cutTruncated 14 ∧ cutTruncated 15 ∧ cutTruncated 16 ∧ cutTruncated 17 ∧
    cutTruncated 19 ∧ cutTruncated 20 ∧ cutTruncated 21 ∧ cutTruncated 22 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem malformed_tags :
    wire.decode (Str.ofBytes [0]).bytes .Message = .ok (.Err .InvalidTag) ∧
    wire.decode (Str.ofBytes [14]).bytes .Message = .ok (.Err .InvalidTag) ∧
    wire.decode (Str.ofBytes [15]).bytes .Message = .ok (.Err .InvalidTag) ∧
    wire.decode (Str.ofBytes [0x88, 0x80, 0x80, 0x80, 0x80, 0, 0]).bytes .Message =
      .ok (.Err .InvalidTag) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem empty :
    wire.decode (Str.ofBytes []).bytes .Message = .ok (.Ok ⟨[], by decide⟩) ∧
    wire.decode (Str.ofBytes []).bytes .Descriptor = .ok (.Ok ⟨[], by decide⟩) :=
  ⟨rfl, rfl⟩

theorem delimited :
    wire.decode (Str.ofBytes [11, 19, 8, 1, 20, 12]).bytes .Message =
      .ok (.Ok ⟨[⟨⟨1, by decide⟩, .Start⟩, ⟨⟨2, by decide⟩, .Start⟩,
        ⟨⟨1, by decide⟩, .Varint ⟨1, by decide⟩⟩,
        ⟨⟨2, by decide⟩, .End⟩, ⟨⟨1, by decide⟩, .End⟩], by decide⟩) ∧
    wire.decode (Str.ofBytes [11, 19, 8, 1, 20, 12]).bytes .Descriptor = .ok (.Err .InvalidGroup) :=
  ⟨rfl, rfl⟩

theorem invalid_group :
    wire.decode (Str.ofBytes [11]).bytes .Message = .ok (.Err .InvalidGroup) ∧
    wire.decode (Str.ofBytes [12]).bytes .Message = .ok (.Err .InvalidGroup) ∧
    wire.decode (Str.ofBytes [11, 20]).bytes .Message = .ok (.Err .InvalidGroup) ∧
    wire.decode (Str.ofBytes [11, 19, 12, 20]).bytes .Message = .ok (.Err .InvalidGroup) ∧
    wire.decode (Str.ofBytes [12]).bytes .Descriptor = .ok (.Err .InvalidGroup) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem first_error :
    wire.decode (Str.ofBytes [12, 0]).bytes .Message = .ok (.Err .InvalidGroup) ∧
    wire.decode (Str.ofBytes [0, 12]).bytes .Message = .ok (.Err .InvalidTag) ∧
    wire.decode (Str.ofBytes [11, 8]).bytes .Message = .ok (.Err .Truncated) ∧
    wire.decode (Str.ofBytes [11, 8, 128, 128, 128, 128, 128, 128, 128, 128, 128, 2, 12]).bytes
      .Message = .ok (.Err .Overflow) :=
  ⟨rfl, rfl, rfl, rfl⟩

-- The limit vectors have millions of list cells. Check their complete results
-- using the universal law without asking conversion to expand those cells.
private def zeros (n : Nat) : Bytes := List.replicate n ⟨0, by decide⟩

private theorem limit_fits_usize (frame : wire.Frame) : limit frame < UScalarTy.Usize.size := by
  cases frame <;> decide

private def largeBlob (frame : wire.Frame) (lo hi : Std.U8) (n : Nat)
    (fits : n + 5 ≤ limit frame) : Slice Std.U8 :=
  ⟨⟨10, by decide⟩ :: lo :: ⟨255, by decide⟩ :: ⟨255, by decide⟩ :: hi :: zeros n,
    by simpa [zeros, Nat.add_assoc] using Nat.lt_of_le_of_lt fits (limit_fits_usize frame)⟩

private def blobField (frame : wire.Frame) (n : Nat) (fits : n + 5 ≤ limit frame) : wire.Field :=
  ⟨⟨1, by decide⟩, .Bytes ⟨zeros n, by
    simpa [zeros] using Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.le_add_right n 5) fits) (limit_fits_usize frame)⟩⟩

private theorem large_blob (frame : wire.Frame) (lo hi : Std.U8) (n : Nat)
    (fits : n + 5 ≤ limit frame) (more : 128 ≤ lo.val) (last : hi.val < 128)
    (size : n = lo.val - 128 + 128 * (127 + 128 * (127 + 128 * hi.val))) :
    wire.decode (largeBlob frame lo hi n fits) frame =
      .ok (.Ok ⟨[blobField frame n fits], by change 1 < UScalarTy.Usize.size; decide⟩) := by
  let input := largeBlob frame lo hi n fits
  have physical : input.val.length = n + 5 := by simp [input, largeBlob, zeros, Nat.add_assoc]
  have header : Varint.Spelling 0 input.val (.Ok (1, 10)) :=
    .last (by decide) (by decide)
  have bytes : Varint.Spelling 0 (input.val.drop 1) (.Ok (4, n)) := by
    rw [size]
    -- Keep the payload fixed when substituting its numerical length.
    generalize zeros n = payload
    exact .digit (.digit (.digit (.last last (by intro h; cases h))
      (by decide) (by decide)) (by decide) (by decide)) (by decide) more
  have consumes : Field.Meaning input.val
      (.Ok (input.len, blobField frame n fits)) := by
    refine .success header (by unfold Field.Header; decide) (.bytes bytes ?_ ?_) ?_ rfl
    · rw [List.length_drop, physical]
      omega
    · show zeros n = (List.drop 4 (List.drop 1 input.val)).take n
      change zeros n = (zeros n).take n
      rw [List.take_of_length_le (by simp [zeros])]
    · rw [Slice.len_val]
      omega
  apply (exact_result input frame _).mpr
  refine .decoded (physical.symm ▸ fits) (.more (answer := .Ok []) consumes
    (.ordinary (by intro h; cases h) (by intro h; cases h)) ?_)
  rw [Slice.len_val, List.drop_eq_nil_of_le (Nat.le_refl input.val.length)]
  exact .complete

private theorem at_message_limit :
    wire.decode (largeBlob .Message ⟨251, by decide⟩ ⟨1, by decide⟩ 4194299 (by decide)) .Message =
      .ok (.Ok ⟨[blobField .Message 4194299 (by decide)], by decide⟩) :=
  large_blob .Message _ _ _ (by decide) (by decide) (by decide) (by decide)

private theorem below_message_limit :
    wire.decode (largeBlob .Message ⟨250, by decide⟩ ⟨1, by decide⟩ 4194298 (by decide)) .Message =
      .ok (.Ok ⟨[blobField .Message 4194298 (by decide)], by decide⟩) :=
  large_blob .Message _ _ _ (by decide) (by decide) (by decide) (by decide)

private theorem at_descriptor_limit :
    wire.decode (largeBlob .Descriptor ⟨251, by decide⟩ ⟨7, by decide⟩ 16777211 (by decide)) .Descriptor =
      .ok (.Ok ⟨[blobField .Descriptor 16777211 (by decide)], by decide⟩) :=
  large_blob .Descriptor _ _ _ (by decide) (by decide) (by decide) (by decide)

private theorem below_descriptor_limit :
    wire.decode (largeBlob .Descriptor ⟨250, by decide⟩ ⟨7, by decide⟩ 16777210 (by decide)) .Descriptor =
      .ok (.Ok ⟨[blobField .Descriptor 16777210 (by decide)], by decide⟩) :=
  large_blob .Descriptor _ _ _ (by decide) (by decide) (by decide) (by decide)

private def overLimit (frame : wire.Frame) : Slice Std.U8 :=
  let high : Std.U8 := match frame with
    | .Descriptor => ⟨7, by decide⟩
    | .Message => ⟨1, by decide⟩
  ⟨⟨0, by decide⟩ :: ⟨252, by decide⟩ :: ⟨255, by decide⟩ :: ⟨255, by decide⟩ ::
    high :: zeros (limit frame - 4), by
    simp only [List.length_cons, zeros, List.length_replicate]
    cases frame <;> simp only [limit] <;> decide⟩

private theorem above_limits (frame : wire.Frame) :
    wire.decode (overLimit frame) frame = .ok (.Err .TooLarge) :=
  (exact_result _ _ _).mpr (.oversized (by
    dsimp only [overLimit]
    simp only [List.length_cons, zeros, List.length_replicate]
    cases frame <;> simp only [limit] <;> decide))

end Closed

#print axioms body_progress
#print axioms loop_runs
#print axioms loop_exact_result
#print axioms total
#print axioms exact_result
#print axioms no_backend_fault
#print axioms Meaning.success_bounds
#print axioms wire.decode
#print axioms wire.decode_loop
#print axioms ordered
#print axioms exact_cuts
#print axioms truncated_cuts
#print axioms malformed_tags
#print axioms empty
#print axioms delimited
#print axioms invalid_group
#print axioms first_error
#print axioms at_message_limit
#print axioms below_message_limit
#print axioms at_descriptor_limit
#print axioms below_descriptor_limit
#print axioms above_limits

end AuthzProof.Frame
