module
public import AuthzProof.RawJsonStack
public import AuthzProof.JsonLex

/-! Lift a local parser-step law to the complete document and its refusal. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
set_option linter.deprecated.syntax false

namespace AuthzProof.JsonRules
open Triple JsonParse

abbrev ParserState := alloc.vec.Vec json.Value × alloc.vec.Vec json.Container × Std.Usize × Bool × Option Std.Usize
abbrev ParserResult := core.result.Result json.Document json.Error

def Remaining (limit : Nat) (bytes : Bytes) (s : ParserState) (doc : json.Document) : Prop :=
  Unwinds limit s.2.1.val.reverse (bytes.drop s.2.2.1.val) s.1.val s.2.2.2.1 s.2.2.2.2 doc

def Report (P : json.Document → Prop) (r : ParserResult) : Prop :=
  ∀ doc, r = .Ok doc ↔ P doc

def StepMeaning (limit : Nat) (bytes : Bytes) (s : ParserState) :
    ControlFlow ParserState ParserResult → Prop
  | .cont next => ∀ doc, Remaining limit bytes next doc ↔ Remaining limit bytes s doc
  | .done r => Report (Remaining limit bytes s) r

theorem report_refusal {P : json.Document → Prop} {r : ParserResult} (h : Report P r) :
    (∃ err, r = .Err err) ↔ ¬ ∃ doc, P doc := by
  cases r with
  | Err err =>
    simp only [core.result.Result.Err.injEq, exists_eq', true_iff]
    rintro ⟨doc, read⟩
    cases (h doc).mpr read
  | Ok doc =>
    constructor
    · rintro ⟨_, bad⟩; cases bad
    · intro none
      exact (none ⟨doc, (h doc).mp rfl⟩).elim

def BodyExact : Prop :=
  ∀ (bytes : Slice Std.U8) (limit : Std.Usize) (s : ParserState),
    bytes.val.length ≤ 4194304 → Reading bytes s.1 s.2.1 s.2.2.1 s.2.2.2.2 →
    ⦃⌜True⌝⦄ json.parse_loop.body bytes limit s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2
    ⦃⇓? flow => ⌜StepMeaning limit.val bytes.val s flow⌝⦄

theorem loop_exact (body : BodyExact) (bytes : Slice Std.U8) (size : bytes.val.length ≤ 4194304)
    (limit : Std.Usize) (start : ParserState) (initial : Reading bytes start.1 start.2.1 start.2.2.1 start.2.2.2.2) :
    ⦃⌜True⌝⦄ json.parse_loop bytes limit start.1 start.2.1 start.2.2.1 start.2.2.2.1 start.2.2.2.2
    ⦃⇓ r => ⌜Report (Remaining limit.val bytes.val start) r⌝⦄ := by
  refine loop_total
    (body := fun s : ParserState => json.parse_loop.body bytes limit s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2)
    (fun s => Reading bytes s.1 s.2.1 s.2.2.1 s.2.2.2.2 ∧
      ∀ doc, Remaining limit.val bytes.val s doc ↔ Remaining limit.val bytes.val start doc)
    (fun s => bytes.val.length - s.2.2.1.val) (fun r => Report (Remaining limit.val bytes.val start) r)
    ?_ start ⟨initial, fun _ => Iff.rfl⟩ ?_
  · intro s ⟨inv, same⟩
    refine total_iff.mpr fun _ => ?_
    obtain ⟨flow, eq, bound⟩ := total
      (parse_step bytes (by omega) limit s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 inv) trivial
    have meaning := of_ok (body bytes limit s size inv) trivial eq
    refine ⟨flow, eq, ?_⟩
    cases flow with
    | done r => exact fun doc => (meaning doc).trans (same doc)
    | cont next =>
      have inside := bound.1.inside
      have on := bound.2
      exact ⟨⟨bound.1, fun doc => (meaning doc).trans (same doc)⟩, by omega⟩
  · have := initial.inside
    simp only [LoopBound.steps]
    rw [size_big]
    omega

def arrayLimit (response : Bool) : Nat := if response then 4194304 else 10000

theorem parse_from_step (body : BodyExact) (bytes : Slice Std.U8) (response : Bool) :
    ∃ r, json.parse bytes response = .ok r ∧
      (∀ doc, r = .Ok doc ↔ Reads (arrayLimit response) bytes.val doc) ∧
      ((∃ err, r = .Err err) ↔ ¬ ∃ doc, Reads (arrayLimit response) bytes.val doc) := by
  suffices ⦃⌜True⌝⦄ json.parse bytes response ⦃⇓ r => ⌜Report (Reads (arrayLimit response) bytes.val) r⌝⦄ by
    obtain ⟨r, eq, exact⟩ := total this trivial
    exact ⟨r, eq, exact, report_refusal exact⟩
  have shortLoop (limit cursor : Std.Usize) (lim : limit.val = arrayLimit response)
      (fits : bytes.val.length ≤ 4194304) (valid : Utf8Valid bytes.val)
      (inside : cursor.val ≤ bytes.val.length) (start : bytes.val.drop cursor.val = trim bytes.val) :
      ⦃⌜True⌝⦄ json.parse_loop bytes limit (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) cursor true none
      ⦃⇓ r => ⌜Report (Reads (arrayLimit response) bytes.val) r⌝⦄ := by
    have inv : Reading bytes (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) cursor none :=
      ⟨inside, by simp, by simp, ⟨by simp [Grounded], by simp, by simp⟩, by simp, by simp⟩
    refine total_iff.mpr fun _ => ?_
    obtain ⟨r, eq, reads⟩ := total (loop_exact body bytes fits limit (_, _, cursor, true, none) inv) trivial
    refine ⟨r, eq, fun doc => (reads doc).trans ?_⟩
    simpa [Remaining, lim, start] using initial_unwinds (limit := arrayLimit response) (doc := doc) fits valid
  have skip (cursor : Std.Usize) :
      ⦃⌜JsonText.Short bytes ∧ cursor.val ≤ bytes.val.length⌝⦄ json.skip_space bytes cursor
      ⦃⇓ j => ⌜j.val ≤ bytes.val.length ∧ bytes.val.drop j.val = trim (bytes.val.drop cursor.val)⌝⦄ := by
    refine total_iff.mpr fun pre => ?_
    obtain ⟨j, eq, _, inside⟩ := total (JsonText.skip_space_spec bytes cursor) pre
    exact ⟨j, eq, inside, (of_ok (space_any bytes cursor) trivial eq).left⟩
  unfold json.parse json.max_bytes json.max_array_items
  cases response <;> mvcgen [-JsonText.skip_space_spec, skip, shortLoop] <;>
    grind [arrayLimit, size_big, Report, Reads]

end AuthzProof.JsonRules
