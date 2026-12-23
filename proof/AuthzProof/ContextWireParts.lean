module
public import AuthzProof.ContextWireLists
public import AuthzProof.ContextProtoWriter
public import AuthzProof.FreshnessComplete

/-! The parts of a response message (§4.4): scopes, claims, key sets and the
    expiry time. Each law names the first field that can refuse, so the error
    returned is exact as well as the value. -/

@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
set_option linter.deprecated.syntax false

namespace AuthzProof.ContextWire
open Triple

/-! ## Reading a message in stages -/

/-- A program and the law of its answer. -/
def Runs1 {α : Type} (p : Result α) (law : α → Prop) : Prop := ∃ r, p = .ok r ∧ law r

/-- A law with room for one answer. -/
def Sole {α : Type} (law : α → Prop) : Prop := ∀ a b, law a → law b → a = b

theorem exact_of {α : Type} {p : Result α} {law : α → Prop} (h : Runs1 p law) (sole : Sole law) (r : α) :
    p = .ok r ↔ law r := by
  obtain ⟨found, eq, holds⟩ := h
  rw [eq, Result.ok.injEq]
  exact ⟨fun h => h ▸ holds, sole _ _ holds⟩

theorem Sole.stage {α β : Type} {read : Answer α → Prop} {next : α → Answer β → Prop}
    (first : Sole read) (rest : ∀ a, Sole (next a)) : Sole (Then read next) := fun _ _ h g =>
  Then.unique (first _ _) (fun a => rest a _ _) h g

theorem stage_ok {α β : Type} {p : Result (Answer β)} {read : Answer α → Prop} {next : α → Answer β → Prop} {a : α}
    (found : read (.Ok a)) (h : Runs1 p (next a)) : Runs1 p (Then read next) :=
  h.imp fun _ ⟨e, l⟩ => ⟨e, .ok found l⟩

theorem stage_err {α β : Type} {p : Result (Answer β)} {read : Answer α → Prop} {next : α → Answer β → Prop} {e}
    (failed : read (.Err e)) (h : p = .ok (.Err e)) : Runs1 p (Then read next) := ⟨_, h, .err failed⟩

abbrev FieldLaw (α : Type) := List wire.Field → Answer α → Prop

abbrev manyBytes (n : Nat) (fits : n < UScalarTy.U32.size := by decide) : FieldLaw ByteVectors := ByteSelection (tag n fits)
abbrev oneWord (n : Nat) (fits : n < UScalarTy.U32.size := by decide) : FieldLaw (Option Std.U64) :=
  fun fs => Singular VarintValue (occurrences (tag n fits) fs) none
abbrev oneText (n : Nat) (fits : n < UScalarTy.U32.size := by decide) : FieldLaw (Option Str) :=
  fun fs => Singular StringValue (occurrences (tag n fits) fs) none

/-- Bytes that do not frame are malformed whatever message they were for. -/
def Message {α : Type} (law : FieldLaw α) (bytes : Bytes) (out : Answer α) : Prop :=
  (∃ fs, Framed bytes fs ∧ law fs.val out) ∨ ((¬ ∃ fs, Framed bytes fs) ∧ out = .Err .MalformedWire)

theorem sole_bytes (n fits fs) : Sole (manyBytes n fits fs) := fun _ _ => ByteSelection.unique
theorem sole_word (n fits fs) : Sole (oneWord n fits fs) := fun _ _ => Singular.unique varint_unique
theorem sole_text (n fits fs) : Sole (oneText n fits fs) := fun _ _ => Singular.unique string_unique

theorem Sole.message {α : Type} {law : FieldLaw α} (single : ∀ fs, Sole (law fs)) (bytes : Bytes) :
    Sole (Message law bytes) := by
  intro a b h g
  rcases h with ⟨f, p, x⟩ | ⟨bad, rfl⟩ <;> rcases g with ⟨f', p', y⟩ | ⟨bad', rfl⟩
  · cases core.result.Result.Ok.inj (Frame.Meaning.unique p p'); exact single _ _ _ x y
  · exact (bad' ⟨_, p⟩).elim
  · exact (bad ⟨_, p'⟩).elim
  · rfl

/-- The one occurrence a required field must have. -/
def Only (error : context.ContextError) (all : ByteVectors) : Answer (Vec Std.U8) → Prop
  | .Ok v => all.val = [v]
  | .Err e => e = error ∧ all.val.length ≠ 1

theorem sole_only (error all) : Sole (Only error all) := by
  intro a b h g
  cases a <;> cases b <;> simp_all [Only]

/-! ## Texts are UTF-8 -/

theorem text_valid {values : List wire.Value} {prior : Option Str} {s : Str}
    (h : Singular StringValue values prior (.Ok (some s))) (old : ∀ t, prior = some t → Utf8Valid t.bytes.val) :
    Utf8Valid s.bytes.val := by
  generalize e : (core.result.Result.Ok (some s) : Answer (Option Str)) = r at h
  induction h with
  | empty => cases e; exact old _ rfl
  | first valid _ ih =>
    refine ih (fun t same => ?_) e
    cases same
    cases ‹wire.Value› with
    | Bytes data => exact valid.1 ▸ valid.2
    | Varint | Fixed64 | Start | End | Fixed32 => cases valid
  | duplicate | malformed => cases e

/-! ## Scopes -/

/-- A resource or collection scope carries one valid name. -/
def NamedScope (text : Str) (make : name.Name → context.Scope) : Answer context.Scope → Prop
  | .Ok s => ∃ n, Spells text.bytes.val n ∧ s = make n
  | .Err e => e = .InvalidContext ∧ ¬ ∃ n, Spells text.bytes.val n

theorem sole_named (text make) : Sole (NamedScope text make) := by
  intro a b h g
  cases a <;> cases b
  · obtain ⟨n, p, rfl⟩ := h; obtain ⟨m, q, rfl⟩ := g
    cases core.result.Result.Ok.inj (NameParse.Meaning.unique (a := .Ok n) (b := .Ok m) p q); rfl
  · obtain ⟨n, p, _⟩ := h; exact (g.2 ⟨n, p⟩).elim
  · obtain ⟨n, p, _⟩ := g; exact (h.2 ⟨n, p⟩).elim
  · exact congrArg core.result.Result.Err (h.1.trans g.1.symm)

/-- Exactly one arm of the oneof, counting every ServiceRoot occurrence. -/
def ScopeArms (roots : ByteVectors) (resource collection : Option Str) (out : Answer context.Scope) : Prop :=
  match roots.val, resource, collection with
  | [root], none, none => out = if root.val = [] then .Ok .Root else .Err .MalformedWire
  | [], some n, none => NamedScope n .Resource out
  | [], none, some n => NamedScope n .Collection out
  | _, _, _ => out = .Err .InvalidContext

theorem sole_arms (roots r c) : Sole (ScopeArms roots r c) := by
  intro a b h g
  unfold ScopeArms at h g
  generalize roots.val = rs at h g
  rcases rs with _ | ⟨root, _ | ⟨_, _⟩⟩ <;> cases r <;> cases c <;>
    first | exact Eq.trans h (Eq.symm g) | exact sole_named _ _ _ _ h g

def ScopeFields : FieldLaw context.Scope := fun fs =>
  Then (manyBytes 1 (by decide) fs) fun roots => Then (oneText 2 (by decide) fs) fun resource =>
    Then (oneText 3 (by decide) fs) (ScopeArms roots resource)
abbrev ScopeReads := Message ScopeFields

theorem sole_scope (bytes : Bytes) : Sole (ScopeReads bytes) := .message (fun fs =>
  (sole_bytes 1 _ fs).stage fun _ => (sole_text 2 _ fs).stage fun _ => (sole_text 3 _ fs).stage fun _ =>
    sole_arms _ _ _) _

private theorem named_scope (text : Str) (valid : Utf8Valid text.bytes.val) :
    ∃ r, context.codec.parse_name text = .ok r ∧ ∀ make, NamedScope text make (match r with
      | .Ok n => .Ok (make n)
      | .Err e => .Err e) := by
  obtain ⟨parsed, call, law⟩ := NameParse.parse_total text valid
  simp only [context.codec.parse_name, call, bind_ok]
  cases parsed with
  | Ok n => exact ⟨_, rfl, fun _ => ⟨n, law, rfl⟩⟩
  | Err e =>
    refine ⟨_, rfl, fun _ => ⟨rfl, ?_⟩⟩
    rintro ⟨n, h⟩
    cases NameParse.Meaning.unique (a := .Err e) (b := .Ok n) law h

theorem frame_cases (input : Slice Std.U8) :
    (∃ fs, wire.decode input .Message = .ok (.Ok fs) ∧ Framed input.val fs ∧ fs.val.length ≤ 4194304) ∨
    (∃ e, wire.decode input .Message = .ok (.Err e) ∧ ¬ ∃ fs, Framed input.val fs) := by
  obtain ⟨r, eq, m⟩ := Frame.total input .Message
  cases r with
  | Ok fs => exact .inl ⟨fs, eq, m, Nat.le_trans m.success_bounds.1 m.success_bounds.2⟩
  | Err e => exact .inr ⟨e, eq, (framing_refusal input).mp ⟨e, eq⟩⟩

theorem message_ok {α : Type} {p : Result (Answer α)} {law : FieldLaw α} {bytes : Bytes} {fs}
    (framed : Framed bytes fs) (h : Runs1 p (law fs.val)) : Runs1 p (Message law bytes) :=
  h.imp fun _ ⟨e, l⟩ => ⟨e, .inl ⟨fs, framed, l⟩⟩

private theorem two_bits (x y : Nat) (n : Std.Usize) (small : n.val ≤ 4194304)
    (hx : x < UScalarTy.Usize.size := by decide) (hy : y < UScalarTy.Usize.size := by decide)
    (tiny : x + y ≤ 2 := by decide) :
    ∃ a b : Std.Usize, n + (⟨x, hx⟩ : Std.Usize) = Result.ok a ∧ a + (⟨y, hy⟩ : Std.Usize) = Result.ok b ∧
      b.val = n.val + x + y := by
  have big : 4194310 < UScalarTy.Usize.size := by decide
  exact ⟨⟨n.val + x, by omega⟩, ⟨n.val + x + y, by omega⟩, UScalar.add_eq_ok_iff.mpr rfl,
    UScalar.add_eq_ok_iff.mpr rfl, rfl⟩

theorem scope_total (input : Slice Std.U8) :
    Runs1 (context.codec.decode_scope_bytes input) (ScopeReads input.val) := by
  unfold context.codec.decode_scope_bytes
  rcases (frame_cases input).symm with ⟨e, decode, bad⟩ | ⟨fs, decode, framed, size⟩
  · exact ⟨.Err .MalformedWire, by rw [decode]; rfl, .inr ⟨bad, rfl⟩⟩
  refine message_ok framed ?_
  obtain ⟨roots, first, rootLaw⟩ := bytes_total fs.deref (tag 1)
  obtain ⟨resource, second, resourceLaw⟩ := string_total fs.deref (tag 2)
  obtain ⟨collection, third, collectionLaw⟩ := string_total fs.deref (tag 3)
  simp only [tag] at first second third
  simp only [decode, first, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  cases roots with
  | Err e => exact stage_err rootLaw rfl
  | Ok roots =>
  refine stage_ok rootLaw ?_
  simp only [second, bind_ok]
  cases resource with
  | Err e => exact stage_err resourceLaw rfl
  | Ok resource =>
  refine stage_ok resourceLaw ?_
  simp only [third, bind_ok]
  cases collection with
  | Err e => exact stage_err collectionLaw rfl
  | Ok collection =>
  refine stage_ok collectionLaw ?_
  have count := rootLaw.count
  change roots.val.length ≤ fs.val.length at count
  have small : roots.len.val ≤ 4194304 := by simp; omega
  have len : roots.len.val = roots.val.length := by simp
  have validR := fun s (e : resource = some s) => text_valid (s := s) (by rw [← e]; exact resourceLaw) (by simp)
  have validC := fun s (e : collection = some s) => text_valid (s := s) (by rw [← e]; exact collectionLaw) (by simp)
  cases resource with
  | none =>
    cases collection with
    | none =>
      obtain ⟨a, b, s1, s2, sum⟩ := two_bits 0 0 roots.len small
      simp only [core.option.Option.is_some, bind_ok, s1, s2]
      by_cases one : roots.val.length = 1
      · obtain ⟨root, shape⟩ := List.length_eq_one_iff.mp one
        have idx := SchemaRules.index_known (v := roots) (i := (⟨0, by decide⟩ : Std.Usize)) (x := root) (by rw [shape]; rfl)
        have b1 : b = (⟨1, by decide⟩ : Std.Usize) := UScalar.val_inj (by rw [sum, len, one])
        have l1 : roots.len = (⟨1, by decide⟩ : Std.Usize) := UScalar.val_inj (by rw [len, one])
        simp only [b1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, l1, bind_ok, idx]
        by_cases empty : root.val = []
        · exact ⟨.Ok .Root, by simp [Vec.is_empty, empty], by simp [ScopeArms, shape, empty]⟩
        · exact ⟨.Err .MalformedWire, by simp [Vec.is_empty, empty], by simp [ScopeArms, shape, empty]⟩
      · have b1 : b ≠ (⟨1, by decide⟩ : Std.Usize) := fun e => one (by rw [← len]; simpa [e] using sum.symm)
        refine ⟨.Err .InvalidContext, by simp [b1], ?_⟩
        unfold ScopeArms
        split <;> simp_all
    | some n =>
      obtain ⟨a, b, s1, s2, sum⟩ := two_bits 0 1 roots.len small
      simp only [core.option.Option.is_some, bind_ok, s1, s2]
      by_cases none : roots.val = []
      · have b1 : b = (⟨1, by decide⟩ : Std.Usize) := UScalar.val_inj (by rw [sum, len, none]; rfl)
        have l1 : roots.len ≠ (⟨1, by decide⟩ : Std.Usize) := fun e => by rw [e, none] at len; simp at len
        obtain ⟨r, run, law⟩ := named_scope n (validC n rfl)
        simp only [b1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, l1, alloc.string.String.deref,
          alloc.string.String.as_str, bind_ok, run]
        have named := law .Collection
        cases r <;> exact ⟨_, rfl, by simpa only [ScopeArms, none] using named⟩
      · have b1 : b ≠ (⟨1, by decide⟩ : Std.Usize) := fun e =>
          none (List.eq_nil_of_length_eq_zero (by rw [← len]; rw [e] at sum; simp at sum ⊢; omega))
        refine ⟨.Err .InvalidContext, by simp [b1], ?_⟩
        unfold ScopeArms
        split <;> simp_all
  | some n =>
    cases collection with
    | none =>
      obtain ⟨a, b, s1, s2, sum⟩ := two_bits 1 0 roots.len small
      simp only [core.option.Option.is_some, bind_ok, s1, s2]
      by_cases none : roots.val = []
      · have b1 : b = (⟨1, by decide⟩ : Std.Usize) := UScalar.val_inj (by rw [sum, len, none]; rfl)
        have l1 : roots.len ≠ (⟨1, by decide⟩ : Std.Usize) := fun e => by rw [e, none] at len; simp at len
        obtain ⟨r, run, law⟩ := named_scope n (validR n rfl)
        simp only [b1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, l1, alloc.string.String.deref,
          alloc.string.String.as_str, bind_ok, run]
        have named := law .Resource
        cases r <;> exact ⟨_, rfl, by simpa only [ScopeArms, none] using named⟩
      · have b1 : b ≠ (⟨1, by decide⟩ : Std.Usize) := fun e =>
          none (List.eq_nil_of_length_eq_zero (by rw [← len]; rw [e] at sum; simp at sum ⊢; omega))
        refine ⟨.Err .InvalidContext, by simp [b1], ?_⟩
        unfold ScopeArms
        split <;> simp_all
    | some m =>
      obtain ⟨a, b, s1, s2, sum⟩ := two_bits 1 1 roots.len small
      simp only [core.option.Option.is_some, bind_ok, s1, s2]
      have b1 : b ≠ (⟨1, by decide⟩ : Std.Usize) := fun e => by rw [e] at sum; simp at sum
      refine ⟨.Err .InvalidContext, by simp [b1], ?_⟩
      unfold ScopeArms
      split <;> simp_all

theorem scope_exact (input : Slice Std.U8) (r : Answer context.Scope) :
    context.codec.decode_scope_bytes input = .ok r ↔ ScopeReads input.val r :=
  exact_of (scope_total input) (sole_scope _) r

/-! ## Expiry time -/

/-- An absent integer is zero. -/
def orZero : Option Std.U64 → Nat
  | none => 0
  | some v => v.val

/-- The wire carries the seconds as a two's complement word. -/
def Instant (seconds nanos : Option Std.U64) : Answer freshness.Timestamp → Prop
  | .Ok t => Time.Valid t ∧ t.seconds.val = (BitVec.ofNat 64 (orZero seconds)).toInt ∧ t.nanos.val = orZero nanos
  | .Err e => e = .MalformedWire ∧ ¬ ∃ t : freshness.Timestamp, Time.Valid t ∧
      t.seconds.val = (BitVec.ofNat 64 (orZero seconds)).toInt ∧ t.nanos.val = orZero nanos

theorem sole_instant (s n) : Sole (Instant s n) := by
  intro a b h g
  cases a <;> cases b
  · rename_i t u
    obtain ⟨ts, tn⟩ := t; obtain ⟨us, un⟩ := u
    have e₁ : ts = us := IScalar.val_inj (h.2.1.trans g.2.1.symm)
    have e₂ : tn = un := UScalar.val_inj (h.2.2.trans g.2.2.symm)
    rw [e₁, e₂]
  · exact (g.2 ⟨_, h⟩).elim
  · exact (h.2 ⟨_, g⟩).elim
  · exact congrArg core.result.Result.Err (h.1.trans g.1.symm)

def ExpiryLaw : FieldLaw freshness.Timestamp := fun fs =>
  Then (manyBytes 5 (by decide) fs) fun all => Then (Only .MalformedWire all) fun raw =>
    Message (fun inner => Then (oneWord 1 (by decide) inner) fun s =>
      Then (oneWord 2 (by decide) inner) (Instant s)) raw.val

theorem sole_expiry (fs) : Sole (ExpiryLaw fs) :=
  (sole_bytes 5 _ fs).stage fun _ => (sole_only _ _).stage fun raw => .message (fun inner =>
    (sole_word 1 _ inner).stage fun _ => (sole_word 2 _ inner).stage fun _ => sole_instant _ _) raw.val

/-- The length test and the only element, together. -/
theorem only_total (error : context.ContextError) (all : ByteVectors) :
    ((all.len != (⟨1, by decide⟩ : Std.Usize)) = true ∧ Only error all (.Err error)) ∨
    ∃ v, (all.len != (⟨1, by decide⟩ : Std.Usize)) = false ∧ Only error all (.Ok v) ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Vec Std.U8)) all (⟨0, by decide⟩ : Std.Usize) = .ok v := by
  by_cases one : all.val.length = 1
  · obtain ⟨v, shape⟩ := List.length_eq_one_iff.mp one
    have len : all.len = (⟨1, by decide⟩ : Std.Usize) := UScalar.val_inj (by simp [one])
    exact .inr ⟨v, by rw [len]; exact bne_self_eq_false _, shape, SchemaRules.index_known (by rw [shape]; rfl)⟩
  · exact .inl ⟨bne_iff_ne.mpr fun e => one (by simpa using congrArg UScalar.val e), rfl, one⟩

private theorem clock (seconds nanos : Option Std.U64) (sv nv : Std.U64)
    (hs : sv.val = orZero seconds) (hn : nv.val = orZero nanos) :
    Runs1 (do
      let s ← lift (UScalar.hcast .I64 sv)
      let top ← lift (UScalar.cast .U64 core.num.U32.MAX)
      if nv > top then .ok (.Err .MalformedWire)
      else
        let n ← lift (UScalar.cast .U32 nv)
        let o ← freshness.Timestamp.new s n
        match o with
        | none => .ok (.Err .MalformedWire)
        | some ts => .ok (.Ok ts)) (Instant seconds nanos) := by
  have top : (UScalar.cast .U64 core.num.U32.MAX).val = 4294967295 := by decide
  have u32 : UScalarTy.U32.size = 4294967296 := by decide
  have sec : (UScalar.hcast .I64 sv).val = (BitVec.ofNat 64 (orZero seconds)).toInt := by
    rw [UScalar.hcast_val, hs]; rfl
  rw [lift, bind_ok, lift, bind_ok]
  by_cases over : nv > UScalar.cast .U64 core.num.U32.MAX
  · rw [ite_eq_left over]
    refine ⟨_, rfl, rfl, ?_⟩
    rintro ⟨t, _, _, n⟩
    have := t.nanos.bound
    change (UScalar.cast .U64 core.num.U32.MAX).val < nv.val at over
    omega
  · rw [ite_eq_right over, lift, bind_ok]
    have small : nv.val < UScalarTy.U32.size := by
      change ¬ (UScalar.cast .U64 core.num.U32.MAX).val < nv.val at over
      omega
    have nan : (UScalar.cast .U32 nv).val = orZero nanos := (UScalar.cast_val_of_lt nv small).trans hn
    by_cases valid : Time.Valid ⟨UScalar.hcast .I64 sv, UScalar.cast .U32 nv⟩
    · rw [Time.new_of_valid _ _ valid]
      exact ⟨_, rfl, valid, sec, nan⟩
    · rw [(Time.new_none_iff _ _).mpr valid]
      refine ⟨_, rfl, rfl, ?_⟩
      rintro ⟨⟨s', n'⟩, v, a, b⟩
      have e₁ : s' = UScalar.hcast .I64 sv := IScalar.val_inj (a.trans sec.symm)
      have e₂ : n' = UScalar.cast .U32 nv := UScalar.val_inj (b.trans nan.symm)
      exact valid (e₁ ▸ e₂ ▸ v)

theorem expiry_total (fields : Slice wire.Field) :
    Runs1 (context.codec.decode_timestamp_field fields) (ExpiryLaw fields.val) := by
  unfold context.codec.decode_timestamp_field
  obtain ⟨all, run, law⟩ := bytes_total fields (tag 5)
  rw [run, bind_ok]
  cases all with
  | Err e => exact stage_err law rfl
  | Ok all =>
  refine stage_ok law ?_
  rw [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  dsimp only
  rcases only_total .MalformedWire all with ⟨many, bad⟩ | ⟨raw, one, only, idx⟩
  · exact stage_err bad (by rw [many]; rfl)
  refine stage_ok only ?_
  rw [one, ite_eq_right Bool.false_ne_true, idx, bind_ok, Vec.deref_eq]
  rcases (frame_cases raw).symm with ⟨e, decode, bad⟩ | ⟨fs, decode, framed, _⟩
  · exact ⟨.Err .MalformedWire, by rw [decode]; rfl, .inr ⟨bad, rfl⟩⟩
  refine message_ok framed ?_
  obtain ⟨seconds, first, secondsLaw⟩ := varint_total fs (tag 1)
  obtain ⟨nanos, second, nanosLaw⟩ := varint_total fs (tag 2)
  rw [decode, bind_ok]
  dsimp only [Vec.deref_eq]
  rw [first, bind_ok]
  cases seconds with
  | Err e => exact stage_err secondsLaw rfl
  | Ok seconds =>
  refine stage_ok secondsLaw ?_
  rw [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  dsimp only
  cases seconds with
  | none =>
    dsimp only
    rw [bind_ok, second, bind_ok]
    cases nanos with
    | Err e => exact stage_err nanosLaw rfl
    | Ok nanos =>
    refine stage_ok nanosLaw ?_
    rw [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    cases nanos with
    | none =>
      dsimp only
      rw [bind_ok]
      exact clock none none ⟨0, by decide⟩ ⟨0, by decide⟩ rfl rfl
    | some n =>
      dsimp only
      rw [bind_ok]
      exact clock none (some n) ⟨0, by decide⟩ n rfl rfl
  | some s =>
    dsimp only
    rw [bind_ok, second, bind_ok]
    cases nanos with
    | Err e => exact stage_err nanosLaw rfl
    | Ok nanos =>
    refine stage_ok nanosLaw ?_
    rw [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    cases nanos with
    | none =>
      dsimp only
      rw [bind_ok]
      exact clock (some s) none s ⟨0, by decide⟩ rfl rfl
    | some n =>
      dsimp only
      rw [bind_ok]
      exact clock (some s) (some n) s n rfl rfl

theorem expiry_exact (fields : Slice wire.Field) (r : Answer freshness.Timestamp) :
    context.codec.decode_timestamp_field fields = .ok r ↔ ExpiryLaw fields.val r :=
  exact_of (expiry_total fields) (sole_expiry _) r

/-! ## Repeated messages -/

theorem ListReads.snoc {α β : Type} {read : α → Answer β → Prop} {xs : List α} {ys : List β} {x : α} {y : β}
    (before : ListReads read xs (.Ok ys)) (last : read x (.Ok y)) :
    ListReads read (xs ++ [x]) (.Ok (ys ++ [y])) := by
  induction xs generalizing ys with
  | nil => cases before; exact .readOne last .empty
  | cons a as ih => cases before with | readOne h t => exact .readOne h (ih t)

theorem ListReads.fails {α β : Type} {read : α → Answer β → Prop} {xs rest : List α} {ys : List β} {x : α} {e}
    (before : ListReads read xs (.Ok ys)) (last : read x (.Err e)) :
    ListReads read (xs ++ x :: rest) (.Err e) := by
  induction xs generalizing ys with
  | nil => exact .stop last
  | cons a as ih => cases before with | readOne h t => exact .badTail h (ih t)

/-- Every occurrence in order, or the refusal of the first that has one. -/
def Each {α β : Type} (read : α → Answer β → Prop) (items : List α) : Answer (Vec β) → Prop
  | .Ok all => ListReads read items (.Ok all.val)
  | .Err e => ListReads read items (.Err e)

theorem sole_each {α β : Type} {read : α → Answer β → Prop} (single : ∀ x, Sole (read x)) (items : List α) :
    Sole (Each read items) := by
  intro a b h g
  cases a <;> cases b
  · exact congrArg core.result.Result.Ok (Slice.val_inj (core.result.Result.Ok.inj
      (ListReads.unique (fun x => single x _ _) h g)))
  · cases ListReads.unique (fun x => single x _ _) h g
  · cases ListReads.unique (fun x => single x _ _) h g
  · exact congrArg core.result.Result.Err (core.result.Result.Err.inj
      (ListReads.unique (fun x => single x _ _) h g))

/-- The loop every repeated field is read with. -/
theorem each_total {β γ : Type} (raw : ByteVectors) {read : Vec Std.U8 → Answer β → Prop}
    (single : Vec Std.U8 → Result (Answer β)) (reads : ∀ v, Runs1 (single v) (read v))
    {body : Vec β × Std.Usize → Result (ControlFlow (Vec β × Std.Usize) (Answer γ))} (finish : Vec β → γ)
    (stop : ∀ acc i, raw.val.length ≤ i.val → body (acc, i) = .ok (.done (.Ok (finish acc))))
    (turn : ∀ acc i v, raw.val[i.val]? = some v → body (acc, i) = (do
      let r ← single v
      match r with
      | .Ok b => do
        let next ← alloc.vec.Vec.push acc b
        let j ← i + (⟨1, by decide⟩ : Std.Usize)
        .ok (.cont (next, j))
      | .Err e => .ok (.done (.Err e)))) :
    Runs1 (loop body (Vec.new β, (⟨0, by decide⟩ : Std.Usize)))
      (Then (Each read raw.val) fun all r => r = .Ok (finish all)) := by
  have bound := raw.bound
  refine total (loop_total (body := body)
    (fun s => ∃ pre rest, raw.val = pre ++ rest ∧ s.2.val = pre.length ∧ s.1.val.length = pre.length ∧
      ListReads read pre (.Ok s.1.val))
    (fun s => raw.val.length - s.2.val) _ ?_ (Vec.new β, (⟨0, by decide⟩ : Std.Usize))
    ⟨[], raw.val, rfl, rfl, rfl, .empty⟩ (by change raw.val.length - 0 < UScalarTy.Usize.size - 0; omega)) trivial
  rintro ⟨acc, i⟩ ⟨pre, rest, split, at_, count, inv⟩
  dsimp only at at_ count inv
  refine total_iff.mpr fun _ => ?_
  cases rest with
  | nil =>
    refine ⟨_, stop acc i (by rw [split, at_]; simp), ?_⟩
    exact .ok (show Each read raw.val (.Ok acc) by rw [split, List.append_nil]; exact inv) rfl
  | cons v rest =>
    have here : raw.val[i.val]? = some v := by rw [split, at_]; simp
    have long : raw.val.length = pre.length + (rest.length + 1) := by rw [split]; simp
    obtain ⟨r, run, law⟩ := reads v
    rw [turn acc i v here, run, bind_ok]
    cases r with
    | Err e => exact ⟨_, rfl, .err (show ListReads read raw.val (.Err e) by rw [split]; exact inv.fails law)⟩
    | Ok b =>
      dsimp only
      rw [alloc.vec.Vec.push_of_lt acc b (by omega), bind_ok,
        show i + (⟨1, by decide⟩ : Std.Usize) = Result.ok ⟨i.val + 1, by omega⟩ from UScalar.add_eq_ok_iff.mpr rfl, bind_ok]
      refine ⟨_, rfl, ⟨pre ++ [v], rest, by simp [split], by simp [at_], by simp [count], inv.snoc law⟩, ?_⟩
      change raw.val.length - (i.val + 1) < raw.val.length - i.val
      omega

/-! ## Claims -/

/-- Key set ids are positive int32 values. -/
def KeyId (error : context.ContextError) (word : Option Std.U64) : Answer Std.I32 → Prop
  | .Ok id => 0 < id.val ∧ ∃ v, word = some v ∧ id.val = v.val
  | .Err e => e = error ∧ ¬ ∃ id : Std.I32, 0 < id.val ∧ ∃ v, word = some v ∧ id.val = v.val

theorem sole_key_id (error word) : Sole (KeyId error word) := by
  intro a b h g
  cases a <;> cases b
  · obtain ⟨_, v, e, x⟩ := h; obtain ⟨_, w, f, y⟩ := g
    cases e.symm.trans f
    rw [IScalar.val_inj (x.trans y.symm)]
  · exact (g.2 ⟨_, h⟩).elim
  · exact (h.2 ⟨_, g⟩).elim
  · exact congrArg core.result.Result.Err (h.1.trans g.1.symm)

/-- An absent or unknown kind is a local error. -/
def KindOf (word : Option Std.U64) : Answer context.Kind → Prop
  | .Ok k => ContextProto.kindNumber k = orZero word
  | .Err e => e = .InvalidContext ∧ ¬ ∃ k, ContextProto.kindNumber k = orZero word

theorem sole_kind (word) : Sole (KindOf word) := by
  intro a b h g
  cases a <;> cases b
  · have same := Eq.trans h (Eq.symm g)
    rename_i k l
    cases k <;> cases l <;> first | rfl | cases same
  · exact (g.2 ⟨_, h⟩).elim
  · exact (h.2 ⟨_, g⟩).elim
  · exact congrArg core.result.Result.Err (h.1.trans g.1.symm)

theorem key_id_cases (error : context.ContextError) (v : Std.U64) :
    (v = (⟨0, by decide⟩ : Std.U64) ∧ KeyId error (some v) (.Err error)) ∨
    (v ≠ (⟨0, by decide⟩ : Std.U64) ∧ v > (⟨2147483647, by decide⟩ : Std.U64) ∧ KeyId error (some v) (.Err error)) ∨
    (v ≠ (⟨0, by decide⟩ : Std.U64) ∧ ¬ v > (⟨2147483647, by decide⟩ : Std.U64) ∧
      KeyId error (some v) (.Ok (UScalar.hcast .I32 v))) := by
  have half : IScalarTy.I32.half = 2147483648 := by decide
  by_cases zero : v = (⟨0, by decide⟩ : Std.U64)
  · refine .inl ⟨zero, rfl, ?_⟩
    rintro ⟨id, pos, w, same, eq⟩
    cases same; subst zero
    change id.val = 0 at eq
    omega
  have pos : 0 < v.val := Nat.pos_of_ne_zero fun h => zero (UScalar.val_inj h)
  by_cases big : v > (⟨2147483647, by decide⟩ : Std.U64)
  · refine .inr (.inl ⟨zero, big, rfl, ?_⟩)
    rintro ⟨id, _, w, same, eq⟩
    cases same
    have := id.bound
    change 2147483647 < v.val at big
    rw [half] at this
    omega
  · have fits : (UScalar.hcast .I32 v).val = v.val :=
      UScalar.hcast_val_of_lt v (by change ¬ 2147483647 < v.val at big; rw [half]; omega)
    exact .inr (.inr ⟨zero, big, by rw [fits]; omega, v, rfl, fits⟩)

theorem kind_total (v : Std.U64) (word : Option Std.U64) (same : v.val = orZero word) :
    Runs1 (context.codec.decode_kind v) (KindOf word) := by
  unfold context.codec.decode_kind
  obtain ⟨n, bound⟩ := v
  change n = _ at same
  split
  · rename_i h; cases h; exact ⟨_, rfl, same⟩
  · rename_i h; cases h; exact ⟨_, rfl, same⟩
  · rename_i h; cases h; exact ⟨_, rfl, same⟩
  · rename_i a b c
    refine ⟨_, rfl, rfl, ?_⟩
    rintro ⟨k, h⟩
    rw [← same] at h
    cases k <;> simp only [ContextProto.kindNumber] at h <;> subst h
    · exact a _ rfl
    · exact b _ rfl
    · exact c _ rfl

def ClaimFields : FieldLaw context.Group := fun fs =>
  Then (manyBytes 1 (by decide) fs) fun scopes => Then (Only .InvalidContext scopes) fun raw =>
    Then (ScopeReads raw.val) fun scope => Then (oneWord 2 (by decide) fs) fun set =>
      Then (KeyId .InvalidContext set) fun id => Then (oneWord 3 (by decide) fs) fun word =>
        Then (KindOf word) fun kind => Then (manyBytes 4 (by decide) fs) fun holes =>
          Then (Each (fun v : Vec Std.U8 => ScopeReads v.val) holes.val) fun all r => r = .Ok ⟨scope, id, kind, all⟩
abbrev ClaimReads := Message ClaimFields

theorem sole_eq {α : Type} (x : α) : Sole (· = x) := fun _ _ h g => h.trans g.symm

theorem sole_claim (bytes : Bytes) : Sole (ClaimReads bytes) := .message (fun fs =>
  (sole_bytes 1 _ fs).stage fun _ => (sole_only _ _).stage fun raw => (sole_scope raw.val).stage fun _ =>
    (sole_word 2 _ fs).stage fun _ => (sole_key_id _ _).stage fun _ => (sole_word 3 _ fs).stage fun _ =>
      (sole_kind _).stage fun _ => (sole_bytes 4 _ fs).stage fun _ =>
        (sole_each (fun v : Vec Std.U8 => sole_scope v.val) _).stage fun _ => sole_eq _) _

theorem holes_total (scope : context.Scope) (id : Std.I32) (kind : context.Kind) (raw : ByteVectors) :
    Runs1 (context.codec.decode_group_loop scope id kind raw (Vec.new _) ⟨0, by decide⟩)
      (Then (Each (fun v : Vec Std.U8 => ScopeReads v.val) raw.val) fun all r => r = .Ok ⟨scope, id, kind, all⟩) := by
  refine each_total raw (fun v => context.codec.decode_scope_bytes v) scope_total
    (body := fun s => context.codec.decode_group_loop.body scope id kind raw s.1 s.2)
    (fun all => (⟨scope, id, kind, all⟩ : context.Group)) ?_ ?_
  · intro acc i past
    have h : ¬ i < alloc.vec.Vec.len raw := by change ¬ i.val < raw.len.val; simp; omega
    simp only [context.codec.decode_group_loop.body, h, ↓reduceIte]
  · intro acc i v here
    have h : i < alloc.vec.Vec.len raw := by
      change i.val < raw.len.val; simpa using (List.getElem?_eq_some_iff.mp here).1
    simp only [context.codec.decode_group_loop.body, h, ↓reduceIte, SchemaRules.index_known here, bind_ok, Vec.deref_eq]
    obtain ⟨r, run, _⟩ := scope_total v
    rw [run]
    cases r <;> rfl

theorem claim_total (input : Slice Std.U8) :
    Runs1 (context.codec.decode_group input) (ClaimReads input.val) := by
  unfold context.codec.decode_group
  rcases (frame_cases input).symm with ⟨e, decode, bad⟩ | ⟨fs, decode, framed, _⟩
  · exact ⟨.Err .MalformedWire, by rw [decode]; rfl, .inr ⟨bad, rfl⟩⟩
  refine message_ok framed ?_
  obtain ⟨scopes, r1, l1⟩ := bytes_total fs (tag 1)
  rw [decode, bind_ok]
  dsimp only [Vec.deref_eq]
  rw [r1, bind_ok]
  cases scopes with
  | Err e => exact stage_err l1 rfl
  | Ok scopes =>
  refine stage_ok l1 ?_
  rw [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  dsimp only
  rcases only_total .InvalidContext scopes with ⟨many, bad⟩ | ⟨raw, one, only, idx⟩
  · exact stage_err bad (by rw [many]; rfl)
  refine stage_ok only ?_
  obtain ⟨scope, r2, l2⟩ := scope_total raw
  rw [one, ite_eq_right Bool.false_ne_true, idx, bind_ok, r2, bind_ok]
  cases scope with
  | Err e => exact stage_err l2 rfl
  | Ok scope =>
  refine stage_ok l2 ?_
  obtain ⟨set, r3, l3⟩ := varint_total fs (tag 2)
  rw [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  dsimp only
  rw [r3, bind_ok]
  cases set with
  | Err e => exact stage_err l3 rfl
  | Ok set =>
  refine stage_ok l3 ?_
  rw [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  cases set with
  | none => exact stage_err ⟨rfl, by simp⟩ rfl
  | some v =>
  dsimp only
  rcases key_id_cases .InvalidContext v with ⟨zero, bad⟩ | ⟨zero, big, bad⟩ | ⟨zero, big, good⟩
  · exact stage_err bad (by rw [ite_eq_left zero])
  · exact stage_err bad (by rw [ite_eq_right zero, ite_eq_left big])
  refine stage_ok good ?_
  obtain ⟨word, r4, l4⟩ := varint_total fs (tag 3)
  rw [ite_eq_right zero, ite_eq_right big, lift, bind_ok, r4, bind_ok]
  cases word with
  | Err e => exact stage_err l4 rfl
  | Ok word =>
  refine stage_ok l4 ?_
  rw [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  dsimp only
  have tail : ∀ kv : Std.U64, kv.val = orZero word → Runs1 (do
      let r5 ← context.codec.decode_kind kv
      let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf4 with
      | .Continue kind => do
        let r6 ← context.codec.decode_bytes fs (tag 4)
        let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r6
        match cf5 with
        | .Continue holes =>
          context.codec.decode_group_loop scope (UScalar.hcast .I32 v) kind holes (Vec.new _) ⟨0, by decide⟩
        | .Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual context.Group (core.convert.FromSame context.ContextError) residual
      | .Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual context.Group (core.convert.FromSame context.ContextError) residual :
        Result (Answer context.Group))
      (Then (KindOf word) fun kind => Then (manyBytes 4 (by decide) fs.val) fun holes =>
          Then (Each (fun v : Vec Std.U8 => ScopeReads v.val) holes.val) fun all r =>
            r = .Ok ⟨scope, UScalar.hcast .I32 v, kind, all⟩) := by
    intro kv same
    obtain ⟨kind, r5, l5⟩ := kind_total kv word same
    rw [r5, bind_ok]
    cases kind with
    | Err e => exact stage_err l5 rfl
    | Ok kind =>
    refine stage_ok l5 ?_
    obtain ⟨holes, r6, l6⟩ := bytes_total fs (tag 4)
    rw [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    dsimp only
    rw [r6, bind_ok]
    cases holes with
    | Err e => exact stage_err l6 rfl
    | Ok holes => exact stage_ok l6 (holes_total _ _ _ _)
  cases word with
  | none => dsimp only; rw [bind_ok]; exact tail ⟨0, by decide⟩ rfl
  | some w => dsimp only; rw [bind_ok]; exact tail w rfl

theorem claim_exact (input : Slice Std.U8) (r : Answer context.Group) :
    context.codec.decode_group input = .ok r ↔ ClaimReads input.val r :=
  exact_of (claim_total input) (sole_claim _) r

/-! ## Key sets -/

/-- A key is text. Its spelling is checked when the client installs it. -/
def KeyText (v : Vec Std.U8) : Answer Str → Prop := StringValue (.Bytes v)

def KeySetFields : FieldLaw context.KeySet := fun fs =>
  Then (oneWord 1 (by decide) fs) fun word => Then (KeyId .MalformedWire word) fun id =>
    Then (manyBytes 2 (by decide) fs) fun keys => Then (Each KeyText keys.val) fun all r => r = .Ok ⟨id, all⟩
abbrev KeySetReads := Message KeySetFields

theorem sole_key_set (bytes : Bytes) : Sole (KeySetReads bytes) := .message (fun fs =>
  (sole_word 1 _ fs).stage fun _ => (sole_key_id _ _).stage fun _ => (sole_bytes 2 _ fs).stage fun _ =>
    (sole_each (fun v : Vec Std.U8 => string_unique (.Bytes v)) _).stage fun _ => sole_eq _) _

theorem key_text_total (v : Vec Std.U8) : Runs1 (do
    match ← alloc.string.String.from_utf8 v with
    | .Ok t => .ok (.Ok t)
    | .Err _ => .ok (.Err .InvalidUtf8) : Result (Answer Str)) (KeyText v) := by
  rcases StringBytes.parse_total v with ⟨valid, eq⟩ | ⟨invalid, e, eq⟩
  · exact ⟨.Ok ⟨v⟩, by rw [eq]; rfl, rfl, valid⟩
  · exact ⟨.Err .InvalidUtf8, by rw [eq]; rfl, rfl, invalid⟩

theorem keys_total (id : Std.I32) (raw : ByteVectors) :
    Runs1 (context.codec.decode_key_set_loop id raw (Vec.new _) ⟨0, by decide⟩)
      (Then (Each KeyText raw.val) fun all r => r = .Ok ⟨id, all⟩) := by
  refine each_total raw _ key_text_total (body := fun s => context.codec.decode_key_set_loop.body id raw s.1 s.2)
    (fun all => (⟨id, all⟩ : context.KeySet)) ?_ ?_
  · intro acc i past
    have h : ¬ i < alloc.vec.Vec.len raw := by change ¬ i.val < raw.len.val; simp; omega
    simp only [context.codec.decode_key_set_loop.body, h, ↓reduceIte]
  · intro acc i v here
    have h : i < alloc.vec.Vec.len raw := by
      change i.val < raw.len.val; simpa using (List.getElem?_eq_some_iff.mp here).1
    simp only [context.codec.decode_key_set_loop.body, h, ↓reduceIte, SchemaRules.index_known here, bind_ok,
      Vec.deref_eq, StringBytes.copy]
    rcases StringBytes.parse_total v with ⟨_, eq⟩ | ⟨_, e, eq⟩ <;> rw [eq] <;> rfl

theorem key_set_total (input : Slice Std.U8) :
    Runs1 (context.codec.decode_key_set input) (KeySetReads input.val) := by
  unfold context.codec.decode_key_set
  rcases (frame_cases input).symm with ⟨e, decode, bad⟩ | ⟨fs, decode, framed, _⟩
  · exact ⟨.Err .MalformedWire, by rw [decode]; rfl, .inr ⟨bad, rfl⟩⟩
  refine message_ok framed ?_
  obtain ⟨word, r1, l1⟩ := varint_total fs (tag 1)
  rw [decode, bind_ok]
  dsimp only [Vec.deref_eq]
  rw [r1, bind_ok]
  cases word with
  | Err e => exact stage_err l1 rfl
  | Ok word =>
  refine stage_ok l1 ?_
  rw [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  cases word with
  | none => exact stage_err ⟨rfl, by simp⟩ rfl
  | some v =>
  dsimp only
  rcases key_id_cases .MalformedWire v with ⟨zero, bad⟩ | ⟨zero, big, bad⟩ | ⟨zero, big, good⟩
  · exact stage_err bad (by rw [ite_eq_left zero])
  · exact stage_err bad (by rw [ite_eq_right zero, ite_eq_left big])
  refine stage_ok good ?_
  obtain ⟨keys, r2, l2⟩ := bytes_total fs (tag 2)
  rw [ite_eq_right zero, ite_eq_right big, lift, bind_ok, r2, bind_ok]
  cases keys with
  | Err e => exact stage_err l2 rfl
  | Ok keys => exact stage_ok l2 (keys_total _ _)

theorem key_set_exact (input : Slice Std.U8) (r : Answer context.KeySet) :
    context.codec.decode_key_set input = .ok r ↔ KeySetReads input.val r :=
  exact_of (key_set_total input) (sole_key_set _) r

theorem list_total {β : Type} (raw : ByteVectors) {read : Vec Std.U8 → Answer β → Prop}
    {single : Vec Std.U8 → Result (Answer β)} (reads : ∀ v, Runs1 (single v) (read v))
    {body : Vec β × Std.Usize → Result (ControlFlow (Vec β × Std.Usize) (Answer (Vec β)))}
    (stop : ∀ acc i, raw.val.length ≤ i.val → body (acc, i) = .ok (.done (.Ok acc)))
    (turn : ∀ acc i v, raw.val[i.val]? = some v → body (acc, i) = (do
      let r ← single v
      match r with
      | .Ok b => do
        let next ← alloc.vec.Vec.push acc b
        let j ← i + (⟨1, by decide⟩ : Std.Usize)
        .ok (.cont (next, j))
      | .Err e => .ok (.done (.Err e)))) :
    Runs1 (loop body (Vec.new β, (⟨0, by decide⟩ : Std.Usize))) (Each read raw.val) := by
  obtain ⟨r, run, law⟩ := each_total raw single reads (fun all => all) stop turn
  refine ⟨r, run, ?_⟩
  cases law with
  | ok found same => cases same; exact found
  | err failed => exact failed

theorem claims_total (raw : ByteVectors) : Runs1 (context.codec.decode_groups_list raw)
    (Each (fun v : Vec Std.U8 => ClaimReads v.val) raw.val) := by
  refine list_total raw claim_total (body := fun s => context.codec.decode_groups_list_loop.body raw s.1 s.2) ?_ ?_
  · intro acc i past
    have h : ¬ i < Slice.len raw := by change ¬ i.val < (Slice.len raw).val; simp; omega
    simp only [context.codec.decode_groups_list_loop.body, h, ↓reduceIte]
  · intro acc i v here
    obtain ⟨lt, at_⟩ := List.getElem?_eq_some_iff.mp here
    have h : i < Slice.len raw := by change i.val < (Slice.len raw).val; simpa using lt
    simp only [context.codec.decode_groups_list_loop.body, h, ↓reduceIte, Slice.index_usize_of_lt raw i lt, at_, bind_ok, Vec.deref_eq]
    obtain ⟨r, run, _⟩ := claim_total v
    rw [run]
    cases r <;> rfl

theorem key_sets_total (raw : ByteVectors) : Runs1 (context.codec.decode_key_sets_list raw)
    (Each (fun v : Vec Std.U8 => KeySetReads v.val) raw.val) := by
  refine list_total raw key_set_total (body := fun s => context.codec.decode_key_sets_list_loop.body raw s.1 s.2) ?_ ?_
  · intro acc i past
    have h : ¬ i < Slice.len raw := by change ¬ i.val < (Slice.len raw).val; simp; omega
    simp only [context.codec.decode_key_sets_list_loop.body, h, ↓reduceIte]
  · intro acc i v here
    obtain ⟨lt, at_⟩ := List.getElem?_eq_some_iff.mp here
    have h : i < Slice.len raw := by change i.val < (Slice.len raw).val; simpa using lt
    simp only [context.codec.decode_key_sets_list_loop.body, h, ↓reduceIte, Slice.index_usize_of_lt raw i lt, at_, bind_ok, Vec.deref_eq]
    obtain ⟨r, run, _⟩ := key_set_total v
    rw [run]
    cases r <;> rfl

end AuthzProof.ContextWire

#print axioms AuthzProof.ContextWire.claims_total
#print axioms AuthzProof.ContextWire.key_sets_total
#print axioms AuthzProof.ContextWire.expiry_exact
