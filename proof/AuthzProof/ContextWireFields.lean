module
public import AuthzProof.ContextWireFraming

/-! Occurrences of a declared field, in protobuf order. Unknown tags have no
    effect. A matching tag with the wrong payload is a wire error. -/

@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
open core.slice.iter (Iter)

namespace AuthzProof.ContextWire

def occurrences (number : Std.U32) (fields : List wire.Field) : List wire.Value :=
  (fields.filter fun f => f.number == number).map (·.value)

theorem occurrences_hit (number : Std.U32) (fields : List wire.Field) (value : wire.Value) :
    occurrences number (⟨number, value⟩ :: fields) = value :: occurrences number fields := by
  simp [occurrences]

theorem occurrences_skip {number : Std.U32} {field : wire.Field} {fields : List wire.Field}
    (other : field.number ≠ number) :
    occurrences number (field :: fields) = occurrences number fields := by
  simp [occurrences, other]

/-- Exactly the repeated bytes payloads or the first wrong wire type. -/
inductive ByteFields : List wire.Value → Answer (List (Vec Std.U8)) → Prop
  | empty : ByteFields [] (.Ok [])
  | append (tail : ByteFields values (.Ok items)) :
      ByteFields (.Bytes bytes :: values) (.Ok (bytes :: items))
  | rejected (tail : ByteFields values (.Err err)) :
      ByteFields (.Bytes bytes :: values) (.Err err)
  | wrong (notBytes : ∀ b, value ≠ .Bytes b) :
      ByteFields (value :: values) (.Err .MalformedWire)

theorem ByteFields.unique {values : List wire.Value} {a b}
    (left : ByteFields values a) (right : ByteFields values b) : a = b := by
  induction left generalizing b with
  | empty => cases right; rfl
  | append _ ih =>
    cases right with
    | append h => cases ih h; rfl
    | rejected h => cases ih h
    | wrong bad => exact (bad _ rfl).elim
  | rejected _ ih =>
    cases right with
    | append h => cases ih h
    | rejected h => exact ih h
    | wrong bad => exact (bad _ rfl).elim
  | wrong bad =>
    cases right with
    | append | rejected => exact (bad _ rfl).elim
    | wrong _ => rfl

def ByteSelection (number : Std.U32) (fields : List wire.Field) : Answer ByteVectors → Prop
  | .Ok out => ByteFields (occurrences number fields) (.Ok out.val)
  | .Err err => ByteFields (occurrences number fields) (.Err err)

theorem ByteSelection.unique {number fields a b} (h : ByteSelection number fields a)
    (g : ByteSelection number fields b) : a = b := by
  cases a <;> cases b
  · exact congrArg core.result.Result.Ok (Slice.val_inj (core.result.Result.Ok.inj (ByteFields.unique h g)))
  · cases ByteFields.unique h g
  · cases ByteFields.unique h g
  · exact congrArg core.result.Result.Err (core.result.Result.Err.inj (ByteFields.unique h g))

private def WithPrefix (number : Std.U32) (fields : List wire.Field) (out : List (Vec Std.U8)) :
    Answer ByteVectors → Prop
  | .Err e => ByteFields (occurrences number fields) (.Err e)
  | .Ok all => ∃ suffix, ByteFields (occurrences number fields) (.Ok suffix) ∧ all.val = out ++ suffix

private theorem clone_bytes (v : Vec Std.U8) :
    alloc.vec.CloneVec.clone core.clone.CloneU8 v = .ok v :=
  alloc.vec.CloneVec.clone_eq_self_iff.mpr (by intros; rfl)

private theorem bytes_runs (number : Std.U32) (fields : List wire.Field) (out : ByteVectors)
    (fits : out.val.length + fields.length < UScalarTy.Usize.size) :
    ∃ steps r, steps ≤ fields.length + 1 ∧
      Runs (fun (it, acc) => context.codec.decode_bytes_loop.body number it acc)
        ((⟨fields⟩ : Iter wire.Field), out) steps (.ok r) ∧ WithPrefix number fields out.val r := by
  induction fields generalizing out with
  | nil => exact ⟨1, .Ok out, by simp, .done rfl, [], .empty, by simp⟩
  | cons field fields ih =>
    by_cases selected : field.number = number
    · obtain ⟨tag, value⟩ := field
      dsimp at selected
      subst tag
      cases value with
      | Bytes bytes =>
        have safe : out.val.length + 1 < UScalarTy.Usize.size := by simp at fits; omega
        let newer : ByteVectors := ⟨out.val ++ [bytes], by simp; exact safe⟩
        have push : alloc.vec.Vec.push out bytes = .ok newer := by
          apply alloc.vec.Vec.push_eq_ok_iff.mpr
          rfl
        obtain ⟨steps, r, bound, run, meaning⟩ := ih newer (by simp [newer] at fits ⊢; omega)
        refine ⟨steps + 1, r, by simp; omega, .cont ?_ run, ?_⟩
        · simp [context.codec.decode_bytes_loop.body, clone_bytes, push]
        · cases r with
          | Ok all =>
            obtain ⟨suffix, read, values⟩ := meaning
            simp only [WithPrefix, occurrences_hit]
            exact ⟨bytes :: suffix, .append read, by simpa [newer, List.append_assoc] using values⟩
          | Err err =>
            simpa only [WithPrefix, occurrences_hit] using ByteFields.rejected (bytes := bytes) meaning
      | Varint | Fixed64 | Start | End | Fixed32 =>
        all_goals
          refine ⟨1, .Err .MalformedWire, by simp, .done (by simp [context.codec.decode_bytes_loop.body]), ?_⟩
          change ByteFields (occurrences number (_ :: fields)) _
          rw [occurrences_hit]
          exact .wrong (by simp)
    · obtain ⟨steps, r, bound, run, meaning⟩ := ih out (by simp at fits; omega)
      refine ⟨steps + 1, r, by simp; omega, .cont ?_ run, ?_⟩
      · simp [context.codec.decode_bytes_loop.body, selected]
      · cases r <;> simpa only [WithPrefix, occurrences_skip selected] using meaning

theorem bytes_total (fields : Slice wire.Field) (number : Std.U32) :
    ∃ r, context.codec.decode_bytes fields number = .ok r ∧ ByteSelection number fields.val r := by
  obtain ⟨steps, r, count, run, meaning⟩ := bytes_runs number fields.val (Vec.new _) (by
    simpa using fields.bound)
  refine ⟨r, ?_, ?_⟩
  · unfold context.codec.decode_bytes context.codec.decode_bytes_loop
    simp only [core.slice.Slice.iter, bind_ok]
    exact run.iterate_eq (Nat.le_trans count (by simp [LoopBound.steps]))
  · cases r with
    | Err err => exact meaning
    | Ok all =>
      obtain ⟨suffix, read, values⟩ := meaning
      simp at values
      simpa only [ByteSelection, values] using read

theorem bytes_exact (fields : Slice wire.Field) (number : Std.U32) (r : Answer ByteVectors) :
    context.codec.decode_bytes fields number = .ok r ↔ ByteSelection number fields.val r := by
  obtain ⟨found, eq, read⟩ := bytes_total fields number
  rw [eq, Result.ok.injEq]
  exact ⟨fun same => same ▸ read, read.unique⟩

/-- The first failure of a singular field is authoritative. For strings the
    second occurrence must be decoded before it can be called a duplicate. -/
inductive Singular (atom : wire.Value → Answer α → Prop) :
    List wire.Value → Option α → Answer (Option α) → Prop
  | empty : Singular atom [] prior (.Ok prior)
  | first (valid : atom value (.Ok a)) (rest : Singular atom vs (some a) r) :
      Singular atom (value :: vs) none r
  | duplicate (valid : atom value (.Ok a)) :
      Singular atom (value :: vs) (some earlier) (.Err .MalformedWire)
  | malformed (bad : atom value (.Err error)) :
      Singular atom (value :: vs) earlier (.Err error)

theorem Singular.unique {atom : wire.Value → Answer α → Prop}
    (atomUnique : ∀ v a b, atom v a → atom v b → a = b)
    {values earlier a b} (left : Singular atom values earlier a)
    (right : Singular atom values earlier b) : a = b := by
  induction left generalizing b with
  | empty => cases right; rfl
  | first valid _ ih =>
    cases right with
    | first valid' tail => cases atomUnique _ _ _ valid valid'; exact ih tail
    | malformed bad => cases atomUnique _ _ _ valid bad
  | duplicate valid =>
    cases right with
    | duplicate => rfl
    | malformed bad => cases atomUnique _ _ _ valid bad
  | malformed bad =>
    cases right with
    | first valid _ | duplicate valid => cases atomUnique _ _ _ bad valid
    | malformed bad' => exact core.result.Result.Err.inj (atomUnique _ _ _ bad bad') ▸ rfl

def VarintValue : wire.Value → Answer Std.U64 → Prop
  | .Varint word, result => result = .Ok word
  | _, result => result = .Err .MalformedWire

def StringValue : wire.Value → Answer Str → Prop
  | .Bytes data, .Ok text => text.bytes = data ∧ Utf8Valid data.val
  | .Bytes data, .Err error => error = .InvalidUtf8 ∧ ¬ Utf8Valid data.val
  | _, result => result = .Err .MalformedWire

theorem varint_unique (v : wire.Value) (a b : Answer Std.U64)
    (h : VarintValue v a) (g : VarintValue v b) : a = b := by
  cases v <;> exact h.trans g.symm

theorem string_unique (v : wire.Value) (a b : Answer Str)
    (h : StringValue v a) (g : StringValue v b) : a = b := by
  cases v with
  | Bytes bytes =>
    cases a <;> cases b
    · obtain ⟨same, _⟩ := h
      obtain ⟨same', _⟩ := g
      cases ‹Str›; cases ‹Str›
      simp_all
    · exact (g.2 h.2).elim
    · exact (h.2 g.2).elim
    · exact congrArg core.result.Result.Err (h.1.trans g.1.symm)
  | Varint | Fixed64 | Start | End | Fixed32 => exact h.trans g.symm

private abbrev OneState (α : Type) := Iter wire.Field × Option α

private def recordAtom (tail : Iter wire.Field) (prior : Option α) :
    Answer α → ControlFlow (OneState α) (Answer (Option α))
  | .Err err => .done (.Err err)
  | .Ok value => match prior with
    | none => .cont (tail, some value)
    | some _ => .done (.Err .MalformedWire)

private theorem single_runs {α : Type} (number : Std.U32) (atom : wire.Value → Answer α → Prop)
    (body : OneState α → Result (ControlFlow (OneState α) (Answer (Option α))))
    (eof : ∀ prior, body (⟨[]⟩, prior) = .ok (.done (.Ok prior)))
    (skip : ∀ f tail prior, f.number ≠ number →
      body (⟨f :: tail⟩, prior) = .ok (.cont (⟨tail⟩, prior)))
    (hit : ∀ value tail prior, ∃ a, atom value a ∧
      body (⟨⟨number, value⟩ :: tail⟩, prior) = .ok (recordAtom ⟨tail⟩ prior a))
    (fields : List wire.Field) (prior : Option α) :
    ∃ steps r, steps ≤ fields.length + 1 ∧ Runs body (⟨fields⟩, prior) steps (.ok r) ∧
      Singular atom (occurrences number fields) prior r := by
  induction fields generalizing prior with
  | nil => exact ⟨1, .Ok prior, by simp, .done (eof prior), .empty⟩
  | cons f tail ih =>
    by_cases tag : f.number = number
    · obtain ⟨n, value⟩ := f
      change n = number at tag
      subst n
      obtain ⟨a, reads, step⟩ := hit value tail prior
      rw [occurrences_hit]
      cases a with
      | Err err => exact ⟨1, .Err err, by simp, .done step, .malformed reads⟩
      | Ok a =>
        cases prior with
        | some older => exact ⟨1, .Err .MalformedWire, by simp, .done step, .duplicate reads⟩
        | none =>
          obtain ⟨steps, r, bound, run, res⟩ := ih (some a)
          exact ⟨steps + 1, r, by simp; omega, .cont step run, .first reads res⟩
    · obtain ⟨steps, r, bound, run, res⟩ := ih prior
      rw [occurrences_skip tag]
      exact ⟨steps + 1, r, by simp; omega, .cont (skip f tail prior tag) run, res⟩

theorem varint_total (fields : Slice wire.Field) (number : Std.U32) :
    ∃ r, context.codec.decode_varint fields number = .ok r ∧
      Singular VarintValue (occurrences number fields.val) none r := by
  let body := fun s : OneState Std.U64 => context.codec.decode_varint_loop.body number s.1 s.2
  obtain ⟨steps, r, bound, run, spec⟩ := single_runs number VarintValue body (fun _ => rfl)
    (by intro f tail prior neq; simp [body, context.codec.decode_varint_loop.body, neq])
    (by
      intro v tail prior
      cases v with
      | Varint value =>
        exact ⟨.Ok value, rfl, by cases prior <;> simp [body, context.codec.decode_varint_loop.body, recordAtom,
          core.option.Option.is_some]⟩
      | Fixed64 | Bytes | Start | End | Fixed32 =>
        exact ⟨.Err .MalformedWire, rfl, by simp [body, context.codec.decode_varint_loop.body, recordAtom]⟩)
    fields.val none
  exact ⟨r, run.iterate_eq (Nat.le_trans bound (by simp [LoopBound.steps])), spec⟩

theorem varint_exact (fields : Slice wire.Field) (number : Std.U32) (r : Answer (Option Std.U64)) :
    context.codec.decode_varint fields number = .ok r ↔
      Singular VarintValue (occurrences number fields.val) none r := by
  obtain ⟨found, eq, read⟩ := varint_total fields number
  rw [eq, Result.ok.injEq]
  exact ⟨fun h => h ▸ read, read.unique varint_unique⟩

theorem string_total (fields : Slice wire.Field) (number : Std.U32) :
    ∃ r, context.codec.decode_string fields number = .ok r ∧
      Singular StringValue (occurrences number fields.val) none r := by
  let body := fun s : OneState Str => context.codec.decode_string_loop.body number s.1 s.2
  obtain ⟨steps, r, bound, run, spec⟩ := single_runs number StringValue body (fun _ => rfl)
    (by intro f tail prior neq; simp [body, context.codec.decode_string_loop.body, neq])
    (by
      intro v tail prior
      cases v with
      | Bytes data =>
        rcases StringBytes.parse_total data with ⟨valid, ok⟩ | ⟨invalid, _, err⟩
        · refine ⟨.Ok ⟨data⟩, ⟨rfl, valid⟩, ?_⟩
          cases prior <;> simp [body, context.codec.decode_string_loop.body, StringBytes.copy, ok, recordAtom,
            core.option.Option.is_some, Vec.deref]
        · exact ⟨.Err .InvalidUtf8, ⟨rfl, invalid⟩, by
            simp [body, context.codec.decode_string_loop.body, StringBytes.copy, err, recordAtom, Vec.deref]⟩
      | Varint | Fixed64 | Start | End | Fixed32 =>
        exact ⟨.Err .MalformedWire, rfl, by simp [body, context.codec.decode_string_loop.body, recordAtom]⟩)
    fields.val none
  exact ⟨r, run.iterate_eq (Nat.le_trans bound (by simp [LoopBound.steps])), spec⟩

theorem string_exact (fields : Slice wire.Field) (number : Std.U32) (r : Answer (Option Str)) :
    context.codec.decode_string fields number = .ok r ↔
      Singular StringValue (occurrences number fields.val) none r := by
  obtain ⟨found, eq, read⟩ := string_total fields number
  rw [eq, Result.ok.injEq]
  exact ⟨fun h => h ▸ read, read.unique string_unique⟩

end AuthzProof.ContextWire
