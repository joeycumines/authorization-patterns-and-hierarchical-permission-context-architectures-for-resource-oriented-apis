module
public import AuthzProof.ContextWireContexts

/-! §4.1, §4.4. The two protobuf messages of a permission context exchange,
    decoded from any bytes at all. -/

@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
set_option linter.deprecated.syntax false

namespace AuthzProof.ContextWire
open Triple

/-- Oversized input is refused before it is read. -/
def Sized {α : Type} (law : Bytes → Answer α → Prop) (bytes : Bytes) (out : Answer α) : Prop :=
  (4194304 < bytes.length ∧ out = .Err .TooLarge) ∨ (bytes.length ≤ 4194304 ∧ law bytes out)

theorem sole_sized {α : Type} {law : Bytes → Answer α → Prop} (bytes : Bytes) (inner : Sole (law bytes)) :
    Sole (Sized law bytes) := by
  rintro a b (⟨big, rfl⟩ | ⟨fits, h⟩) (⟨big', rfl⟩ | ⟨fits', g⟩)
  · rfl
  · omega
  · omega
  · exact inner _ _ h g

theorem size_cases (input : Slice Std.U8) :
    (4194304 < input.val.length ∧ input.len > (⟨4194304, by decide⟩ : Std.Usize)) ∨
    (input.val.length ≤ 4194304 ∧ ¬ input.len > (⟨4194304, by decide⟩ : Std.Usize)) := by
  have : (input.len > (⟨4194304, by decide⟩ : Std.Usize)) ↔ 4194304 < input.val.length := by
    change 4194304 < input.len.val ↔ _; rw [input.len_val]
  rw [this]
  omega

/-! ## Query -/

/-- Zero and absent both mean grant-shaped. Any other number is unknown. -/
def MaximumOf (word : Option Std.U64) : Answer context.Profile → Prop
  | .Ok .GrantShaped => orZero word ≤ 1
  | .Ok .ScopedClaims => orZero word = 2
  | .Err e => e = .UnknownProfile ∧ 2 < orZero word

theorem sole_maximum (word) : Sole (MaximumOf word) := by
  intro a b h g
  rcases a with (_ | _) | _ <;> rcases b with (_ | _) | _ <;> simp only [MaximumOf] at h g <;>
    first | rfl | omega | exact congrArg core.result.Result.Err (h.1.trans g.1.symm)

/-- The service must be present, though it may still be empty. -/
def Present (text : Option Str) : Answer Str → Prop
  | .Ok s => text = some s
  | .Err e => e = .InvalidQuery ∧ text = none

theorem sole_present (text) : Sole (Present text) := by
  intro a b h g
  cases a <;> cases b <;> simp_all [Present]

def Bounded (raw : List (Vec Std.U8)) : Answer Unit → Prop
  | .Ok () => raw.length ≤ 1024
  | .Err e => e = .InvalidQuery ∧ 1024 < raw.length

theorem sole_bounded (raw) : Sole (Bounded raw) := by
  intro a b h g
  rcases a with ⟨⟩ | _ <;> rcases b with ⟨⟩ | _ <;> simp only [Bounded] at h g <;>
    first | rfl | omega | exact congrArg core.result.Result.Err (h.1.trans g.1.symm)

/-- In a query a bad anchor is the caller's mistake, not one context's. -/
def queryError : context.ContextError → context.ContextError
  | .InvalidContext => .InvalidQuery
  | e => e

def QueryAnchors (raw : List (Vec Std.U8)) : Answer Names → Prop
  | .Ok all => Each (fun v : Vec Std.U8 => AnchorReads v.val) raw (.Ok all)
  | .Err e => ∃ e', Each (fun v : Vec Std.U8 => AnchorReads v.val) raw (.Err e') ∧ e = queryError e'

theorem sole_anchors_each (raw : List (Vec Std.U8)) : Sole (Each (fun v : Vec Std.U8 => AnchorReads v.val) raw) :=
  sole_each (fun v : Vec Std.U8 => sole_anchor v.val) raw

theorem sole_query_anchors (raw) : Sole (QueryAnchors raw) := by
  intro a b h g
  cases a <;> cases b
  · exact sole_anchors_each _ _ _ h g
  · obtain ⟨_, g, _⟩ := g; cases sole_anchors_each raw (.Ok _) _ h g
  · obtain ⟨_, h, _⟩ := h; cases sole_anchors_each raw _ (.Ok _) h g
  · obtain ⟨_, h, rfl⟩ := h; obtain ⟨_, g, rfl⟩ := g
    cases sole_anchors_each _ _ _ h g; rfl

def QueryFields : FieldLaw context.Query := fun fs =>
  Then (TextOf (tag 1) fs) fun text => Then (Present text) fun service =>
    Then (Bounded (payloads (tag 2) fs)) fun _ => Then (QueryAnchors (payloads (tag 2) fs)) fun anchors =>
      Then (MaximumOf (lastWord (tag 3) fs)) fun maximum => Then (TextOf (tag 4) fs) fun floor =>
        QueryAnswer service anchors maximum floor
abbrev QueryReads := Sized (Message QueryFields)

theorem sole_query_answer (s a m f) : Sole (QueryAnswer s a m f) := fun _ _ => QueryAnswer.unique

theorem sole_query (bytes : Bytes) : Sole (QueryReads bytes) := sole_sized bytes (.message (fun fs =>
  (sole_text _ fs).stage fun _ => (sole_present _).stage fun _ => (sole_bounded _).stage fun _ =>
    (sole_query_anchors _).stage fun _ => (sole_maximum _).stage fun _ => (sole_text _ fs).stage fun _ =>
      sole_query_answer _ _ _ _) _)

theorem query_total (input : Slice Std.U8) :
    Runs1 (context.codec.Query.decode_protobuf input) (QueryReads input.val) := by
  unfold context.codec.Query.decode_protobuf
  rcases size_cases input with ⟨big, over⟩ | ⟨fits, over⟩
  · exact ⟨_, by dsimp only; rw [ite_eq_left over], .inl ⟨big, rfl⟩⟩
  dsimp only
  rw [ite_eq_right over]
  suffices h : Runs1 _ (Message QueryFields input.val) from h.imp fun _ ⟨e, l⟩ => ⟨e, .inr ⟨fits, l⟩⟩
  obtain ⟨r, run, flat⟩ := flat_total input
  rw [run, bind_ok]
  cases r with
  | Err e => exact stage_err flat rfl
  | Ok fs =>
  refine stage_ok flat ?_
  obtain ⟨text, r1, l1⟩ := string_total fs (tag 1)
  rw [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  dsimp only [Vec.deref_eq]
  rw [r1, bind_ok]
  cases text with
  | Err e => exact stage_err l1 rfl
  | Ok text =>
  refine stage_ok l1 ?_
  rw [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  cases text with
  | none => exact stage_err ⟨rfl, rfl⟩ rfl
  | some service =>
  refine stage_ok (a := service) rfl ?_
  obtain ⟨raw, r2, l2⟩ := bytes_total fs (tag 2)
  dsimp only
  rw [r2, bind_ok]
  change Runs1 _ (Then (Bounded (payloads (tag 2) fs.val)) fun _ => Then (QueryAnchors (payloads (tag 2) fs.val)) _)
  rw [← l2]
  have count : (alloc.vec.Vec.len raw > (⟨1024, by decide⟩ : Std.Usize)) ↔ 1024 < raw.val.length := by
    change 1024 < raw.len.val ↔ _; rw [alloc.vec.Vec.len_val]
  by_cases many : alloc.vec.Vec.len raw > (⟨1024, by decide⟩ : Std.Usize)
  · exact stage_err ⟨rfl, count.mp many⟩ (by rw [ite_eq_left many])
  refine stage_ok (a := ()) (show raw.val.length ≤ 1024 by have := mt count.mpr many; omega) ?_
  obtain ⟨anchors, r3, l3⟩ := anchors_each raw
  rw [ite_eq_right many, r3, bind_ok]
  cases anchors with
  | Err e =>
    refine stage_err (e := queryError e) ⟨e, l3, rfl⟩ ?_
    cases e <;> rfl
  | Ok anchors =>
  refine stage_ok (read := QueryAnchors raw.val) l3 ?_
  dsimp only
  rw [varint_total, bind_ok]
  change Runs1 _ (Then (MaximumOf (lastWord (tag 3) fs.val)) _)
  generalize lastWord (tag 3) fs.val = word
  obtain ⟨floor, r5, l5⟩ := string_total fs (tag 4)
  have finish : ∀ maximum, Runs1 (do
      let r5 ← context.codec.decode_string fs (tag 4)
      let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf3 with
      | .Continue floor => context.codec.decoded_query service anchors maximum floor
      | .Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual context.Query (core.convert.FromSame context.ContextError) residual :
        Result (Answer context.Query))
      (Then (TextOf (tag 4) fs.val) fun floor => QueryAnswer service anchors maximum floor) := by
    intro maximum
    rw [r5, bind_ok]
    cases floor with
    | Err e => exact stage_err l5 rfl
    | Ok floor =>
      refine stage_ok l5 ?_
      obtain ⟨r, run, law⟩ := total (query_finish_spec service anchors maximum floor) trivial
      exact ⟨r, run, law⟩
  cases word with
  | none => exact stage_ok (a := .GrantShaped) (Nat.zero_le _) (finish _)
  | some v =>
  obtain ⟨n, bound⟩ := v
  dsimp only
  split
  · rename_i h; cases h; exact stage_ok (a := .GrantShaped) (Nat.zero_le _) (finish _)
  · rename_i h; cases h; exact stage_ok (a := .GrantShaped) (Nat.le_refl _) (finish _)
  · rename_i h; cases h; exact stage_ok (a := .ScopedClaims) rfl (finish _)
  · rename_i a b c
    refine stage_err ⟨rfl, ?_⟩ rfl
    change 2 < n
    have : n ≠ 0 := fun h => by subst h; exact a _ rfl
    have : n ≠ 1 := fun h => by subst h; exact b _ rfl
    have : n ≠ 2 := fun h => by subst h; exact c _ rfl
    omega

/-- §4.1. Every byte string has one answer: the query it spells, or the first
    refusal in the order the fields are read. -/
theorem query_decode_exact (input : Slice Std.U8) (r : Answer context.Query) :
    context.codec.Query.decode_protobuf input = .ok r ↔ QueryReads input.val r :=
  exact_of (query_total input) (sole_query _) r

/-! ## Response -/

/-- A response must name its profile. -/
def ProfileOf (word : Option Std.U64) : Answer context.Profile → Prop
  | .Ok p => ContextProto.profileNumber p = orZero word
  | .Err e => e = .UnknownProfile ∧ ¬ ∃ p, ContextProto.profileNumber p = orZero word

theorem sole_profile (word) : Sole (ProfileOf word) := by
  intro a b h g
  cases a <;> cases b
  · have same := Eq.trans h (Eq.symm g)
    rename_i k l
    cases k <;> cases l <;> first | rfl | cases same
  · exact (g.2 ⟨_, h⟩).elim
  · exact (h.2 ⟨_, g⟩).elim
  · exact congrArg core.result.Result.Err (h.1.trans g.1.symm)

/-- An absent string is empty. -/
def orEmpty (text : Option Str) : Str := text.getD ⟨Vec.new Std.U8⟩

def ContextsOf (raw : List (Vec Std.U8)) (out : Answer (Vec context.Context × Std.Usize)) : Prop :=
  ContextsRead raw ([], []) (plain out)

theorem sole_contexts_of (raw) : Sole (ContextsOf raw) := by
  intro a b h g
  have same := sole_contexts _ _ _ _ h g
  rcases a with ⟨cs, n⟩ | e <;> rcases b with ⟨ds, m⟩ | f <;> simp only [plain] at same
  · have := core.result.Result.Ok.inj same
    rw [Prod.mk.injEq] at this
    rw [Slice.val_inj this.1, UScalar.val_inj this.2]
  · cases same
  · cases same
  · exact congrArg core.result.Result.Err (core.result.Result.Err.inj same)

def ResponseFields : FieldLaw context.Response := fun fs =>
  Then (TextOf (tag 1) fs) fun service => Then (TextOf (tag 2) fs) fun etag =>
  Then (TextOf (tag 3) fs) fun subject => Then (TextOf (tag 4) fs) fun token =>
  Then (ExpiryLaw fs) fun expires => Then (ProfileOf (lastWord (tag 6) fs)) fun profile =>
  Then (Each (fun v : Vec Std.U8 => KeySetReads v.val) (payloads (tag 7) fs)) fun sets =>
  Then (TableChecked sets.val) fun _ => Then (ContextsOf (payloads (tag 8) fs)) fun contexts r =>
    r = .Ok ⟨⟨orEmpty service, orEmpty etag, orEmpty subject, orEmpty token, expires⟩, profile, sets,
      contexts.1, contexts.2⟩
abbrev ResponseReads := Sized (Message ResponseFields)

theorem sole_response (bytes : Bytes) : Sole (ResponseReads bytes) := sole_sized bytes (.message (fun fs =>
  (sole_text _ fs).stage fun _ => (sole_text _ fs).stage fun _ => (sole_text _ fs).stage fun _ =>
  (sole_text _ fs).stage fun _ => (sole_expiry fs).stage fun _ => (sole_profile _).stage fun _ =>
  (sole_each (fun v : Vec Std.U8 => sole_key_set v.val) _).stage fun _ => (sole_table _).stage fun _ =>
  (sole_contexts_of _).stage fun _ => sole_eq _) _)

private theorem text_step {α : Type} {k : Str → Result α} {law : α → Prop} (text : Option Str)
    (h : Runs1 (k (orEmpty text)) law) :
    Runs1 (match text with
      | none => do let s ← alloc.string.String.new; k s
      | some s => do let s ← .ok s; k s) law := by
  cases text <;> exact h

private theorem word_step {α : Type} {k : Std.U64 → Result α} {law : α → Prop} (word : Option Std.U64)
    (h : ∀ v : Std.U64, v.val = orZero word → Runs1 (k v) law) :
    Runs1 (match word with
      | none => do let v ← .ok (⟨0, by decide⟩ : Std.U64); k v
      | some v => do let v ← .ok v; k v) law := by
  cases word with
  | none => exact h ⟨0, by decide⟩ rfl
  | some v => exact h v rfl

/-- What follows the scalar fields. The translation repeats it per profile. -/
private theorem tables_total (fs : Vec wire.Field) (small : fs.val.length ≤ 4194304) (stamp : context.Stamp) (profile : context.Profile) :
    Runs1 (do
      let ks ← context.codec.decode_bytes fs (tag 7)
      let r8 ← context.codec.decode_key_sets_list ks
      let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r8
      match cf7 with
      | .Continue val7 => do
        let r9 ← context.codec.validate_response_key_sets val7
        let cf8 ← core.result.Result.Insts.CoreOpsTry.branch r9
        match cf8 with
        | .Continue _ => do
          let cs ← context.codec.decode_bytes fs (tag 8)
          let r11 ← context.codec.decode_contexts_list cs
          let cf10 ← core.result.Result.Insts.CoreOpsTry.branch r11
          match cf10 with
          | .Continue val9 =>
            let (contexts, discarded) := val9
            .ok (.Ok ⟨stamp, profile, val7, contexts, discarded⟩)
          | .Break residual =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual context.Response (core.convert.FromSame context.ContextError) residual
        | .Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual context.Response (core.convert.FromSame context.ContextError) residual
      | .Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual context.Response (core.convert.FromSame context.ContextError) residual :
      Result (Answer context.Response))
    (Then (Each (fun v : Vec Std.U8 => KeySetReads v.val) (payloads (tag 7) fs.val)) fun sets =>
      Then (TableChecked sets.val) fun _ => Then (ContextsOf (payloads (tag 8) fs.val)) fun contexts r =>
        r = .Ok ⟨stamp, profile, sets, contexts.1, contexts.2⟩) := by
  obtain ⟨raw, r7, l7⟩ := bytes_total fs (tag 7)
  obtain ⟨sets, r8, l8⟩ := key_sets_total raw
  rw [r7, bind_ok, r8, bind_ok]
  rw [l7] at l8
  cases sets with
  | Err e => exact stage_err l8 rfl
  | Ok sets =>
  refine stage_ok l8 ?_
  obtain ⟨valid, r9, l9⟩ := table_total sets
  rw [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  dsimp only
  rw [r9, bind_ok]
  cases valid with
  | Err e => exact stage_err l9 rfl
  | Ok u =>
  refine stage_ok l9 ?_
  obtain ⟨raws, r10, l10⟩ := bytes_total fs (tag 8)
  have few := payloads_length (tag 8) fs.val
  obtain ⟨contexts, r11, l11⟩ := contexts_total raws (by rw [l10]; omega)
  rw [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  dsimp only
  rw [r10, bind_ok, r11, bind_ok]
  rw [l10] at l11
  cases contexts with
  | Err e => exact stage_err (read := ContextsOf (payloads (tag 8) fs.val)) l11 rfl
  | Ok contexts =>
  refine stage_ok (read := ContextsOf (payloads (tag 8) fs.val)) l11 ?_
  exact ⟨_, rfl, rfl⟩

theorem response_total (input : Slice Std.U8) :
    Runs1 (context.codec.Response.decode_protobuf input) (ResponseReads input.val) := by
  unfold context.codec.Response.decode_protobuf
  rcases size_cases input with ⟨big, over⟩ | ⟨fits, over⟩
  · exact ⟨_, by dsimp only; rw [ite_eq_left over], .inl ⟨big, rfl⟩⟩
  dsimp only
  rw [ite_eq_right over]
  suffices h : Runs1 _ (Message ResponseFields input.val) from h.imp fun _ ⟨e, l⟩ => ⟨e, .inr ⟨fits, l⟩⟩
  obtain ⟨r, run, flat⟩ := flat_total input
  rw [run, bind_ok]
  cases r with
  | Err e => exact stage_err flat rfl
  | Ok fs =>
  refine stage_ok flat ?_
  have small : fs.val.length ≤ 4194304 := FlatRead.small flat
  obtain ⟨service, r1, l1⟩ := string_total fs (tag 1)
  obtain ⟨etag, r2, l2⟩ := string_total fs (tag 2)
  obtain ⟨subject, r3, l3⟩ := string_total fs (tag 3)
  obtain ⟨token, r4, l4⟩ := string_total fs (tag 4)
  obtain ⟨expires, r5, l5⟩ := expiry_total fs small
  rw [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  dsimp only [Vec.deref_eq]
  rw [r1, bind_ok]
  cases service with
  | Err e => exact stage_err l1 rfl
  | Ok service =>
  refine stage_ok l1 ?_
  rw [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  dsimp only
  refine text_step service ?_
  rw [r2, bind_ok]
  cases etag with
  | Err e => exact stage_err l2 rfl
  | Ok etag =>
  refine stage_ok l2 ?_
  rw [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  dsimp only
  refine text_step etag ?_
  rw [r3, bind_ok]
  cases subject with
  | Err e => exact stage_err l3 rfl
  | Ok subject =>
  refine stage_ok l3 ?_
  rw [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  dsimp only
  refine text_step subject ?_
  rw [r4, bind_ok]
  cases token with
  | Err e => exact stage_err l4 rfl
  | Ok token =>
  refine stage_ok l4 ?_
  rw [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  dsimp only
  refine text_step token ?_
  rw [r5, bind_ok]
  cases expires with
  | Err e => exact stage_err l5 rfl
  | Ok expires =>
  refine stage_ok l5 ?_
  rw [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  dsimp only
  rw [varint_total, bind_ok]
  change Runs1 _ (Then (ProfileOf (lastWord (tag 6) fs.val)) _)
  generalize lastWord (tag 6) fs.val = word
  refine word_step word fun v same => ?_
  obtain ⟨n, bound⟩ := v
  change n = _ at same
  split
  · rename_i h; cases h
    exact stage_ok (a := .GrantShaped) same (tables_total fs small _ _)
  · rename_i h; cases h
    exact stage_ok (a := .ScopedClaims) same (tables_total fs small _ _)
  · rename_i a b
    refine stage_err ⟨rfl, ?_⟩ rfl
    rintro ⟨p, h⟩
    rw [← same] at h
    cases p <;> simp only [ContextProto.profileNumber] at h <;> subst h
    · exact a _ rfl
    · exact b _ rfl

/-- §4.4. The same for a response. Its contexts are kept or counted as
    dropped one by one; every other fault refuses the whole message. -/
theorem response_decode_exact (input : Slice Std.U8) (r : Answer context.Response) :
    context.codec.Response.decode_protobuf input = .ok r ↔ ResponseReads input.val r :=
  exact_of (response_total input) (sole_response _) r

end AuthzProof.ContextWire

#print axioms AuthzProof.ContextWire.query_decode_exact
#print axioms AuthzProof.ContextWire.response_decode_exact
