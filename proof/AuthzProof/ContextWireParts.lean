module
public import AuthzProof.ContextWireAnchor
public import AuthzProof.ContextProtoWriter
public import AuthzProof.FreshnessComplete

/-! The parts of a response message (§4.4): claims, key sets and the expiry
    time. Each law names the first field that can refuse, so the error returned
    is exact as well as the value. -/

@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
set_option linter.deprecated.syntax false

namespace AuthzProof.ContextWire
open Triple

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
  Then (Embedded .MalformedWire (tag 5) fs) fun inner => Instant (lastWord (tag 1) inner) (lastWord (tag 2) inner)

theorem sole_expiry (fs) : Sole (ExpiryLaw fs) := (sole_embedded _ _ fs).stage fun _ => sole_instant _ _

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

theorem expiry_total (fields : Slice wire.Field) (small : fields.val.length ≤ 4194304) :
    Runs1 (context.codec.decode_timestamp_field fields) (ExpiryLaw fields.val) := by
  unfold context.codec.decode_timestamp_field
  obtain ⟨r, run, law⟩ := embedded_total fields (tag 5) small
  have law := law .MalformedWire
  rw [run, bind_ok]
  rcases r with (_ | inner) | e
  · exact stage_err law rfl
  rotate_left
  · exact stage_err law rfl
  refine stage_ok law ?_
  rw [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  dsimp only [Vec.deref_eq]
  rw [varint_total, bind_ok, varint_total]
  change Runs1 _ (Instant (lastWord (tag 1) inner.val) (lastWord (tag 2) inner.val))
  generalize lastWord (tag 1) inner.val = seconds
  generalize lastWord (tag 2) inner.val = nanos
  cases seconds with
  | none => cases nanos with
    | none => dsimp only; rw [bind_ok, bind_ok]; dsimp only; rw [bind_ok]; exact clock none none ⟨0, by decide⟩ ⟨0, by decide⟩ rfl rfl
    | some n => dsimp only; rw [bind_ok, bind_ok]; dsimp only; rw [bind_ok]; exact clock none (some n) ⟨0, by decide⟩ n rfl rfl
  | some s => cases nanos with
    | none => dsimp only; rw [bind_ok, bind_ok]; dsimp only; rw [bind_ok]; exact clock (some s) none s ⟨0, by decide⟩ rfl rfl
    | some n => dsimp only; rw [bind_ok, bind_ok]; dsimp only; rw [bind_ok]; exact clock (some s) (some n) s n rfl rfl

theorem expiry_exact (fields : Slice wire.Field) (small : fields.val.length ≤ 4194304) (r : Answer freshness.Timestamp) :
    context.codec.decode_timestamp_field fields = .ok r ↔ ExpiryLaw fields.val r :=
  exact_of (expiry_total fields small) (sole_expiry _) r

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
  Then (Embedded .InvalidContext (tag 1) fs) fun inner => Then (TargetReads true inner) fun scope =>
    Then (KeyId .InvalidContext (lastWord (tag 2) fs)) fun id => Then (KindOf (lastWord (tag 3) fs)) fun kind =>
      Then (Each (fun v : Vec Std.U8 => ScopeReads v.val) (payloads (tag 4) fs)) fun all r => r = .Ok ⟨scope, id, kind, all⟩
abbrev ClaimReads := Message ClaimFields

theorem sole_claim (bytes : Bytes) : Sole (ClaimReads bytes) := .message (fun fs =>
  (sole_embedded _ _ fs).stage fun inner => (sole_target true inner).stage fun _ => (sole_key_id _ _).stage fun _ =>
    (sole_kind _).stage fun _ => (sole_each (fun v : Vec Std.U8 => sole_scope v.val) _).stage fun _ => sole_eq _) _

theorem holes_total (scope : context.Scope) (id : Std.I32) (kind : context.Kind) (raw : ByteVectors) :
    Runs1 (context.codec.decode_group_loop scope id kind raw (Vec.new _) ⟨0, by decide⟩)
      (Then (Each (fun v : Vec Std.U8 => ScopeReads v.val) raw.val) fun all r => r = .Ok ⟨scope, id, kind, all⟩) := by
  refine each_total raw (fun v => framedThen (fun fs => context.codec.decode_target fs true) v)
    (fun v => framed_total (fun fs => target_total fs true) v)
    (body := fun s => context.codec.decode_group_loop.body scope id kind raw s.1 s.2)
    (fun all => (⟨scope, id, kind, all⟩ : context.Group)) ?_ ?_
  · intro acc i past
    have h : ¬ i < alloc.vec.Vec.len raw := by change ¬ i.val < raw.len.val; simp; omega
    simp only [context.codec.decode_group_loop.body, h, ↓reduceIte]
  · intro acc i v here
    have h : i < alloc.vec.Vec.len raw := by
      change i.val < raw.len.val; simpa using (List.getElem?_eq_some_iff.mp here).1
    simp only [context.codec.decode_group_loop.body, h, ↓reduceIte, SchemaRules.index_known here, bind_ok, Vec.deref_eq, framedThen]
    obtain ⟨r, run, _⟩ := flat_total v
    rw [run]
    cases r with
    | Err e => rfl
    | Ok fs =>
      obtain ⟨r, run, _⟩ := target_total fs true
      simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch, run]
      cases r <;> rfl

theorem claim_total (input : Slice Std.U8) :
    Runs1 (context.codec.decode_group input) (ClaimReads input.val) := by
  unfold context.codec.decode_group
  obtain ⟨r, run, flat⟩ := flat_total input
  rw [run, bind_ok]
  cases r with
  | Err e => exact stage_err flat rfl
  | Ok fs =>
  refine stage_ok flat ?_
  obtain ⟨r, r1, l1⟩ := embedded_total fs (tag 1) (FlatRead.small flat)
  have l1 := l1 .InvalidContext
  rw [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  dsimp only [Vec.deref_eq]
  rw [r1, bind_ok]
  rcases r with (_ | inner) | e
  · exact stage_err l1 rfl
  rotate_left
  · exact stage_err l1 rfl
  refine stage_ok l1 ?_
  obtain ⟨scope, r2, l2⟩ := target_total inner true
  rw [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  dsimp only [Vec.deref_eq]
  rw [r2, bind_ok]
  cases scope with
  | Err e => exact stage_err l2 rfl
  | Ok scope =>
  refine stage_ok l2 ?_
  rw [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  dsimp only
  rw [varint_total, bind_ok]
  change Runs1 _ (Then (KeyId .InvalidContext (lastWord (tag 2) fs.val)) _)
  generalize lastWord (tag 2) fs.val = set
  cases set with
  | none => exact stage_err ⟨rfl, by simp⟩ rfl
  | some v =>
  dsimp only
  rcases key_id_cases .InvalidContext v with ⟨zero, bad⟩ | ⟨zero, big, bad⟩ | ⟨zero, big, good⟩
  · exact stage_err bad (by rw [ite_eq_left zero])
  · exact stage_err bad (by rw [ite_eq_right zero, ite_eq_left big])
  refine stage_ok good ?_
  rw [ite_eq_right zero, ite_eq_right big, lift, bind_ok, varint_total, bind_ok]
  have tail : ∀ (word : Option Std.U64) (kv : Std.U64), kv.val = orZero word → Runs1 (do
      let r5 ← context.codec.decode_kind kv
      let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf4 with
      | .Continue kind => do
        let holes ← context.codec.decode_bytes fs (tag 4)
        context.codec.decode_group_loop scope (UScalar.hcast .I32 v) kind holes (Vec.new _) ⟨0, by decide⟩
      | .Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual context.Group (core.convert.FromSame context.ContextError) residual :
        Result (Answer context.Group))
      (Then (KindOf word) fun kind => Then (Each (fun v : Vec Std.U8 => ScopeReads v.val) (payloads (tag 4) fs.val)) fun all r =>
            r = .Ok ⟨scope, UScalar.hcast .I32 v, kind, all⟩) := by
    intro word kv same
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
    change Runs1 _ (Then (Each (fun v : Vec Std.U8 => ScopeReads v.val) (payloads (tag 4) fs.val)) _)
    rw [← l6]
    exact holes_total _ _ _ _
  change Runs1 _ (Then (KindOf (lastWord (tag 3) fs.val)) _)
  generalize lastWord (tag 3) fs.val = word
  cases word with
  | none => dsimp only; rw [bind_ok]; exact tail _ ⟨0, by decide⟩ rfl
  | some w => dsimp only; rw [bind_ok]; exact tail _ w rfl

theorem claim_exact (input : Slice Std.U8) (r : Answer context.Group) :
    context.codec.decode_group input = .ok r ↔ ClaimReads input.val r :=
  exact_of (claim_total input) (sole_claim _) r

/-! ## Key sets -/

/-- A key is text. Its spelling is checked when the client installs it. -/
def KeyText (v : Vec Std.U8) : Answer Str → Prop
  | .Ok text => text.bytes = v ∧ Utf8Valid v.val
  | .Err e => e = .InvalidUtf8 ∧ ¬ Utf8Valid v.val

theorem sole_key_text (v) : Sole (KeyText v) := by
  intro a b h g
  rcases a with ⟨s⟩ | _ <;> rcases b with ⟨t⟩ | _
  · exact congrArg (fun b => core.result.Result.Ok (Str.mk b)) (h.1.trans g.1.symm)
  · exact (g.2 h.2).elim
  · exact (h.2 g.2).elim
  · exact congrArg core.result.Result.Err (h.1.trans g.1.symm)

def KeySetFields : FieldLaw context.KeySet := fun fs =>
  Then (KeyId .MalformedWire (lastWord (tag 1) fs)) fun id =>
    Then (Each KeyText (payloads (tag 2) fs)) fun all r => r = .Ok ⟨id, all⟩
abbrev KeySetReads := Message KeySetFields

theorem sole_key_set (bytes : Bytes) : Sole (KeySetReads bytes) := .message (fun _ =>
  (sole_key_id _ _).stage fun _ => (sole_each sole_key_text _).stage fun _ => sole_eq _) _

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
  obtain ⟨r, run, flat⟩ := flat_total input
  rw [run, bind_ok]
  cases r with
  | Err e => exact stage_err flat rfl
  | Ok fs =>
  refine stage_ok flat ?_
  rw [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  dsimp only [Vec.deref_eq]
  rw [varint_total, bind_ok]
  change Runs1 _ (Then (KeyId .MalformedWire (lastWord (tag 1) fs.val)) _)
  generalize lastWord (tag 1) fs.val = word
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
  change Runs1 _ (Then (Each KeyText (payloads (tag 2) fs.val)) _)
  rw [← l2]
  exact keys_total _ _

theorem key_set_exact (input : Slice Std.U8) (r : Answer context.KeySet) :
    context.codec.decode_key_set input = .ok r ↔ KeySetReads input.val r :=
  exact_of (key_set_total input) (sole_key_set _) r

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
