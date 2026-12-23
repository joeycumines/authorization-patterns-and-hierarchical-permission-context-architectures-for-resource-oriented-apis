module
public import AuthzProof.ContextJsonScope
public import AuthzProof.ProtoJsonSpecial

/-! Integers, enumerations, instants, claims and key sets in ProtoJSON
    (§§4.1, 4.4). An integer may be quoted. An enumeration is a declared name,
    one of the short names, or its number. -/

@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
open core.slice.iter (Iter)
set_option linter.deprecated.syntax false
set_option autoImplicit false

namespace AuthzProof.ContextJson
open Triple ContextWire
open JsonDecimal (Denotes)
open JsonClock (Timestamp)

/-- One meaning, or one refusal when there is none. -/
def Decided {α : Type} (means : α → Prop) (e : context.ContextError) : Answer α → Prop
  | .Ok a => means a
  | .Err e' => e' = e ∧ ¬ ∃ a, means a

theorem sole_decided {α : Type} {means : α → Prop} {e} (one : ∀ a b, means a → means b → a = b) : Sole (Decided means e) := by
  intro a b h g
  cases a <;> cases b
  · exact congrArg _ (one _ _ h g)
  · exact (g.2 ⟨_, h⟩).elim
  · exact (h.2 ⟨_, g⟩).elim
  · exact congrArg _ (h.1.trans g.1.symm)

/-- The value of a node that is there. -/
def Node {α : Type} (doc : json.Document) (i : Std.Usize) (law : json.Value → Answer α → Prop) (r : Answer α) : Prop :=
  ∃ v, At doc i v ∧ law v r

theorem sole_node {α : Type} {doc i} {law : json.Value → Answer α → Prop} (h : ∀ v, Sole (law v)) : Sole (Node doc i law) := by
  rintro a b ⟨v, x, p⟩ ⟨w, y, q⟩
  cases x.unique y; exact h _ _ _ p q

theorem node_total {α : Type} {doc : json.Document} (sound : Sound doc) {i} (h : Here doc i) {law : json.Value → Answer α → Prop}
    {f : json.Value → Result (Answer α)} (each : ∀ v, JsonParse.own v ≤ 8388608 → Runs1 (f v) (law v)) : Runs1 (do
    let v ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice json.Value) doc.nodes i
    f v) (Node doc i law) := by
  obtain ⟨v, a⟩ := h.at_
  rw [a.index, bind_ok]
  exact (each v (sound.light v (List.mem_of_getElem? a))).imp fun r ⟨e, l⟩ => ⟨e, v, a, l⟩

/-- A required field: its value, or a refusal when it is absent. -/
def Needed {α : Type} (e : context.ContextError) (law : Std.Usize → Answer α → Prop) : Option Std.Usize → Answer α → Prop
  | none => (· = .Err e)
  | some i => law i

theorem sole_needed {α : Type} {e} {law : Std.Usize → Answer α → Prop} (h : ∀ i, Sole (law i)) (o) : Sole (Needed e law o) := by
  cases o
  · exact sole_eq _
  · exact h _

/-! ## Integers -/

/-- The digits of an integer, quoted or not. -/
def digitsOf : json.Value → Option (List Std.U8)
  | .String t => some t.bytes.val
  | .Number raw => some raw.val
  | _ => none

def IntegerIs (v : json.Value) (n : Std.I32) : Prop := ∃ raw, digitsOf v = some raw ∧ Denotes raw n.val

theorem IntegerIs.unique {v a b} (h : IntegerIs v a) (g : IntegerIs v b) : a = b := by
  obtain ⟨_, x, p⟩ := h; obtain ⟨_, y, q⟩ := g
  cases Option.some.inj (x.symm.trans y)
  exact IScalar.val_inj (p.unique q)

private theorem in_range {v : Int} : JsonDecimal.InRange ⟨32, by decide⟩ false v ↔ -2147483648 ≤ v ∧ v < 2147483648 := by
  simp [JsonDecimal.InRange, JsonDecimal.bits]

private theorem half : IScalarTy.I32.half = 2147483648 := by decide

private theorem integer_total (raw : Slice Std.U8) (short : raw.val.length ≤ 8388608) :
    Runs1 (do
      let r ← json.scalar.parse_integer raw (⟨32, by decide⟩ : Std.U8) false
      match r with
      | .Ok word =>
        let i ← lift (UScalar.cast .U32 word)
        let i1 ← lift (UScalar.hcast .I32 i)
        .ok (.Ok i1)
      | .Err _ => .ok (.Err .MalformedWire)) (Decided (fun n : Std.I32 => Denotes raw.val n.val) .MalformedWire) := by
  obtain ⟨r, run, law⟩ := total (JsonDecimal.parse_integer_exact raw ⟨32, by decide⟩ false) short
  rw [run, bind_ok]
  cases law with
  | @value v word written range stored =>
    rw [in_range] at range
    refine ⟨_, rfl, ?_⟩
    change Denotes raw.val (UScalar.hcast .I32 (UScalar.cast .U32 word)).val
    have small : word.val < UScalarTy.U32.size := by
      have : UScalarTy.U32.size = 4294967296 := by decide
      have b : JsonDecimal.bits ⟨32, by decide⟩ = 32 := rfl
      rw [b] at stored; omega
    have same : (UScalar.hcast .I32 (UScalar.cast .U32 word)).val = v := by
      rw [UScalar.hcast_val, UScalar.cast_val_of_lt word small]
      have b : JsonDecimal.bits ⟨32, by decide⟩ = 32 := rfl
      rw [b] at stored
      change (BitVec.ofNat 32 word.val).toInt = v
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
      split <;> omega
    rw [same]; exact written
  | malformed none =>
    refine ⟨_, rfl, rfl, fun ⟨n, d⟩ => none ⟨_, d, in_range.mpr ?_⟩⟩
    have := n.bound; rw [half] at this; exact this

theorem i32_total (v : json.Value) (light : JsonParse.own v ≤ 8388608) :
    Runs1 (context.codec.json_i32 v) (Decided (IntegerIs v) .MalformedWire) := by
  unfold context.codec.json_i32
  cases v with
  | Null | Bool _ | Array _ | Object _ => exact ⟨_, rfl, rfl, fun ⟨_, _, h, _⟩ => by cases h⟩
  | Number raw =>
    obtain ⟨r, run, law⟩ := integer_total raw (by simp only [JsonParse.own] at light; omega)
    refine ⟨r, run, ?_⟩
    cases r with
    | Ok n => exact ⟨_, rfl, law⟩
    | Err e => exact ⟨law.1, fun ⟨n, _, h, d⟩ => law.2 ⟨n, by cases h; exact d⟩⟩
  | String t =>
    obtain ⟨r, run, law⟩ := integer_total t.bytes (by simp only [JsonParse.own] at light; omega)
    refine ⟨r, run, ?_⟩
    cases r with
    | Ok n => exact ⟨_, rfl, law⟩
    | Err e => exact ⟨law.1, fun ⟨n, _, h, d⟩ => law.2 ⟨n, by cases h; exact d⟩⟩

/-- Key set numbers start at one. -/
def Positive (e : context.ContextError) (n : Std.I32) (r : Answer Unit) : Prop :=
  r = if 0 < n.val then .Ok () else .Err e

theorem sole_integer (doc i) : Sole (Node doc i fun v => Decided (IntegerIs v) .MalformedWire) :=
  sole_node fun _ => sole_decided fun _ _ => IntegerIs.unique

/-! ## Enumerations -/

/-- The unquoted number of an enumeration, when it is a whole one that fits. -/
theorem number_total (raw : Vec Std.U8) (short : raw.val.length ≤ 8388608) :
    ∃ o, context.codec.json_enum_number (.Number raw) = .ok o ∧
      ∀ n : Nat, n < 2147483648 → ((∃ w, o = some w ∧ w.val = n) ↔ Denotes raw.val n) := by
  obtain ⟨r, run, law⟩ := total (JsonDecimal.parse_integer_exact raw ⟨32, by decide⟩ false) short
  simp only [context.codec.json_enum_number, Vec.deref_eq, run, bind_ok]
  cases law with
  | @value v word written range stored =>
    rw [in_range] at range
    refine ⟨_, rfl, fun n small => ⟨?_, fun d => ⟨_, rfl, ?_⟩⟩⟩
    · rintro ⟨w, h, same⟩
      cases h
      have : v = n := by
        have b : JsonDecimal.bits ⟨32, by decide⟩ = 32 := rfl
        rw [b] at stored; omega
      rw [← this]; exact written
    · cases written.unique d
      have b : JsonDecimal.bits ⟨32, by decide⟩ = 32 := rfl
      rw [b] at stored; omega
  | malformed none =>
    exact ⟨_, rfl, fun n small => ⟨fun ⟨_, h, _⟩ => (by cases h), fun d => (none ⟨(n : Int), d, in_range.mpr ⟨by omega, by omega⟩⟩).elim⟩⟩

def kindWords : context.Kind → List (List Std.U8)
  | .Allow => [(bytes% "ALLOW").val, (bytes% "CLAIM_KIND_ALLOW").val, (bytes% "allow").val]
  | .Deny => [(bytes% "DENY").val, (bytes% "CLAIM_KIND_DENY").val, (bytes% "deny").val]
  | .Conditional => [(bytes% "CONDITIONAL").val, (bytes% "CLAIM_KIND_CONDITIONAL").val, (bytes% "conditional").val]

def profileWords : context.Profile → List (List Std.U8)
  | .GrantShaped => [(bytes% "PROFILE_GRANT_SHAPED").val, (bytes% "GRANT_SHAPED").val, (bytes% "grantShaped").val]
  | .ScopedClaims => [(bytes% "PROFILE_SCOPED_CLAIMS").val, (bytes% "SCOPED_CLAIMS").val, (bytes% "scopedClaims").val]

/-- One of the names of a member, or its number. -/
def Member {α : Type} (words : α → List (List Std.U8)) (number : α → Nat) (v : json.Value) (a : α) : Prop :=
  match v with
  | .String t => t.bytes.val ∈ words a
  | .Number raw => Denotes raw.val (number a)
  | _ => False

abbrev KindIs := Member kindWords ContextProto.kindNumber
abbrev ProfileIs := Member profileWords ContextProto.profileNumber

theorem KindIs.unique {v a b} (h : KindIs v a) (g : KindIs v b) : a = b := by
  cases v with
  | Null | Bool _ | Array _ | Object _ => exact h.elim
  | Number raw =>
    have := Denotes.unique h g
    cases a <;> cases b <;> first | rfl | exact absurd this (by decide)
  | String t =>
    have apart : ∀ a b, a ≠ b → ∀ w ∈ kindWords a, w ∉ kindWords b := by
      intro a b; cases a <;> cases b <;> first | (intro h; exact (h rfl).elim) | (intro _; decide)
    exact Classical.byContradiction fun ne => apart a b ne _ h g

theorem ProfileIs.unique {v a b} (h : ProfileIs v a) (g : ProfileIs v b) : a = b := by
  cases v with
  | Null | Bool _ | Array _ | Object _ => exact h.elim
  | Number raw =>
    have := Denotes.unique h g
    cases a <;> cases b <;> first | rfl | exact absurd this (by decide)
  | String t =>
    have apart : ∀ a b, a ≠ b → ∀ w ∈ profileWords a, w ∉ profileWords b := by
      intro a b; cases a <;> cases b <;> first | (intro h; exact (h rfl).elim) | (intro _; decide)
    exact Classical.byContradiction fun ne => apart a b ne _ h g

theorem text_eq (s t : Str) : Str.eq s t = .ok (decide (s.bytes.val = t.bytes.val)) := by
  by_cases h : s.bytes.val = t.bytes.val <;> simp [Str.eq, h]

private theorem past {α : Type} {P : Prop} [Decidable P] {x y : Result (Answer α)} {law : Answer α → Prop} (yes : P → Runs1 x law) (no : ¬ P → Runs1 y law) :
    Runs1 (if decide P = true then x else y) law := by
  by_cases h : P
  · rw [ite_eq_left (decide_eq_true h)]; exact yes h
  · rw [ite_eq_right (by simp [h])]; exact no h

theorem kind_total (v : json.Value) (light : JsonParse.own v ≤ 8388608) :
    Runs1 (context.codec.json_kind v) (Decided (KindIs v) .InvalidContext) := by
  unfold context.codec.json_kind
  cases v with
  | Null | Bool _ | Array _ | Object _ => exact ⟨_, rfl, rfl, fun ⟨_, h⟩ => h⟩
  | Number raw =>
    obtain ⟨o, run, law⟩ := number_total raw (by simp only [JsonParse.own] at light; omega)
    simp only [run, bind_ok]
    cases o with
    | none => exact ⟨_, rfl, rfl, fun ⟨k, h⟩ => by
        obtain ⟨_, h, _⟩ := (law (ContextProto.kindNumber k) (by cases k <;> decide)).mpr h; cases h⟩
    | some w =>
      obtain ⟨n, bound⟩ := w
      dsimp only
      split
      · rename_i h; cases h; exact ⟨_, rfl, (law 1 (by decide)).mp ⟨_, rfl, rfl⟩⟩
      · rename_i h; cases h; exact ⟨_, rfl, (law 2 (by decide)).mp ⟨_, rfl, rfl⟩⟩
      · rename_i h; cases h; exact ⟨_, rfl, (law 3 (by decide)).mp ⟨_, rfl, rfl⟩⟩
      · rename_i a b c
        refine ⟨_, rfl, rfl, fun ⟨k, h⟩ => ?_⟩
        obtain ⟨_, h, same⟩ := (law (ContextProto.kindNumber k) (by cases k <;> decide)).mpr h
        cases h
        change n = _ at same
        subst same
        cases k
        · exact a _ rfl
        · exact b _ rfl
        · exact c _ rfl
  | String t =>
    simp only [alloc.string.String.as_str, bind_ok, text_eq]
    have hit : ∀ k, t.bytes.val ∈ kindWords k → Runs1 (Result.ok (.Ok k)) (Decided (KindIs (.String t)) .InvalidContext) := fun k h => ⟨_, rfl, h⟩
    refine past (fun h => hit .Allow (by simp [kindWords, h])) fun a₁ => ?_
    refine past (fun h => hit .Allow (by simp [kindWords, h])) fun a₂ => ?_
    refine past (fun h => hit .Allow (by simp [kindWords, h])) fun a₃ => ?_
    refine past (fun h => hit .Deny (by simp [kindWords, h])) fun b₁ => ?_
    refine past (fun h => hit .Deny (by simp [kindWords, h])) fun b₂ => ?_
    refine past (fun h => hit .Deny (by simp [kindWords, h])) fun b₃ => ?_
    refine past (fun h => hit .Conditional (by simp [kindWords, h])) fun c₁ => ?_
    refine past (fun h => hit .Conditional (by simp [kindWords, h])) fun c₂ => ?_
    refine past (fun h => hit .Conditional (by simp [kindWords, h])) fun c₃ => ?_
    refine ⟨_, rfl, rfl, fun ⟨k, h⟩ => ?_⟩
    change t.bytes.val ∈ kindWords k at h
    cases k <;> simp only [kindWords, List.mem_cons, List.not_mem_nil, or_false] at h
    · exact h.elim a₁ (·.elim a₂ a₃)
    · exact h.elim b₁ (·.elim b₂ b₃)
    · exact h.elim c₁ (·.elim c₂ c₃)

theorem profile_total (v : json.Value) (light : JsonParse.own v ≤ 8388608) :
    Runs1 (context.codec.parse_profile_value v) (Decided (ProfileIs v) .UnknownProfile) := by
  unfold context.codec.parse_profile_value
  cases v with
  | Null | Bool _ | Array _ | Object _ => exact ⟨_, rfl, rfl, fun ⟨_, h⟩ => h⟩
  | Number raw =>
    obtain ⟨o, run, law⟩ := number_total raw (by simp only [JsonParse.own] at light; omega)
    simp only [run, bind_ok]
    cases o with
    | none => exact ⟨_, rfl, rfl, fun ⟨k, h⟩ => by
        obtain ⟨_, h, _⟩ := (law (ContextProto.profileNumber k) (by cases k <;> decide)).mpr h; cases h⟩
    | some w =>
      obtain ⟨n, bound⟩ := w
      dsimp only
      split
      · rename_i h; cases h; exact ⟨_, rfl, (law 1 (by decide)).mp ⟨_, rfl, rfl⟩⟩
      · rename_i h; cases h; exact ⟨_, rfl, (law 2 (by decide)).mp ⟨_, rfl, rfl⟩⟩
      · rename_i a b
        refine ⟨_, rfl, rfl, fun ⟨k, h⟩ => ?_⟩
        obtain ⟨_, h, same⟩ := (law (ContextProto.profileNumber k) (by cases k <;> decide)).mpr h
        cases h
        change n = _ at same
        subst same
        cases k
        · exact a _ rfl
        · exact b _ rfl
  | String t =>
    simp only [alloc.string.String.as_str, bind_ok, text_eq]
    have hit : ∀ k, t.bytes.val ∈ profileWords k → Runs1 (Result.ok (.Ok k)) (Decided (ProfileIs (.String t)) .UnknownProfile) := fun k h => ⟨_, rfl, h⟩
    refine past (fun h => hit .GrantShaped (by simp [profileWords, h])) fun a₁ => ?_
    refine past (fun h => hit .GrantShaped (by simp [profileWords, h])) fun a₂ => ?_
    refine past (fun h => hit .GrantShaped (by simp [profileWords, h])) fun a₃ => ?_
    refine past (fun h => hit .ScopedClaims (by simp [profileWords, h])) fun b₁ => ?_
    refine past (fun h => hit .ScopedClaims (by simp [profileWords, h])) fun b₂ => ?_
    refine past (fun h => hit .ScopedClaims (by simp [profileWords, h])) fun b₃ => ?_
    refine ⟨_, rfl, rfl, fun ⟨k, h⟩ => ?_⟩
    change t.bytes.val ∈ profileWords k at h
    cases k <;> simp only [profileWords, List.mem_cons, List.not_mem_nil, or_false] at h
    · exact h.elim a₁ (·.elim a₂ a₃)
    · exact h.elim b₁ (·.elim b₂ b₃)

/-! ## Instants -/

def InstantIs (t : Str) (at_ : freshness.Timestamp) : Prop := Timestamp t.bytes.val at_.seconds.val at_.nanos.val

theorem InstantIs.unique {t a b} (h : InstantIs t a) (g : InstantIs t b) : a = b := by
  obtain ⟨x, y⟩ := Timestamp.unique h g
  cases a; cases b
  cases IScalar.val_inj x; cases UScalar.val_inj (Int.ofNat.inj y); rfl

theorem instant_total (t : Str) (light : t.bytes.val.length ≤ 8388608) :
    Runs1 (context.codec.parse_ts_text t) (Decided (InstantIs t) .MalformedWire) := by
  unfold context.codec.parse_ts_text
  obtain ⟨r, run, law⟩ := total (JsonClock.timestamp_exact t.bytes) (show t.bytes.val.length < 2 ^ 40 by omega)
  simp only [textAsBytes, bind_ok, run]
  cases law with
  | @value p h =>
    obtain ⟨s, ns⟩ := p
    have h : Timestamp t.bytes.val s.val ns.val := h
    have few : 0 ≤ ns.val ∧ ns.val < 1000000000 := by
      obtain ⟨_, _, _, sub, _⟩ := h
      generalize ns.val = n at sub
      cases sub with
      | none _ => omega
      | digits _ value => exact ProtoJson.nanos_small value
    have same : ((IScalar.hcast .U32 ns).val : Int) = ns.val := by
      have wide : (UScalarTy.U32.size : Int) = 4294967296 := by decide
      rw [IScalar.hcast_val, wide]
      omega
    have valid : Time.Valid ⟨s, IScalar.hcast .U32 ns⟩ := by
      obtain ⟨_, _, _, _, _, _, low, high⟩ := h
      exact ⟨low, high, by dsimp only; omega, by dsimp only; omega⟩
    refine ⟨.Ok ⟨s, IScalar.hcast .U32 ns⟩, ?_, ?_⟩
    · simp only [lift, bind_ok, Time.new_of_valid _ _ valid]
    · change Timestamp _ _ _; dsimp only; rw [same]; exact h
  | malformed none =>
    refine ⟨_, rfl, rfl, fun ⟨a, h⟩ => ?_⟩
    obtain ⟨p, x, y⟩ := ProtoJson.held (ProtoJson.timestamp_small h)
    exact none ⟨p, by change Timestamp _ _ _; rw [x, y]; exact h⟩

/-! ## Claims -/

/-- The four fields of a claim, read in one order whatever order the document has them in. -/
def ClaimAt (doc : json.Document) (i : Std.Usize) : Answer context.Group → Prop :=
  Then (Pairs_ doc i) fun pairs =>
    Then (Field doc pairs.val (bytes% "scope").val (bytes% "scope").val) fun scope =>
    Then (Field doc pairs.val (bytes% "keySet").val (bytes% "key_set").val) fun keySet =>
    Then (Field doc pairs.val (bytes% "kind").val (bytes% "kind").val) fun kind =>
    Then (Field doc pairs.val (bytes% "holes").val (bytes% "holes").val) fun holes =>
    Then (Needed .InvalidContext (ScopeAt doc) scope) fun scope =>
    Then (Needed .InvalidContext (fun i => Node doc i fun v => Decided (IntegerIs v) .MalformedWire) keySet) fun number =>
    Then (Positive .InvalidContext number) fun _ =>
    Then (Needed .InvalidContext (fun i => Node doc i fun v => Decided (KindIs v) .InvalidContext) kind) fun kind =>
    Then (Items doc holes) fun items => Then (Each (ScopeAt doc) items.val) fun holes r =>
      r = .Ok ⟨scope, number, kind, holes⟩

theorem sole_kind (doc i) : Sole (Node doc i fun v => Decided (KindIs v) .InvalidContext) :=
  sole_node fun v => sole_decided fun _ _ h g => KindIs.unique (v := v) h g

theorem sole_claim_at (doc i) : Sole (ClaimAt doc i) :=
  (sole_pairs _ _).stage fun _ => (sole_field _ _ _ _).stage fun _ => (sole_field _ _ _ _).stage fun _ =>
  (sole_field _ _ _ _).stage fun _ => (sole_field _ _ _ _).stage fun _ =>
  (sole_needed (sole_scope_at doc) _).stage fun _ => (sole_needed (sole_integer doc) _).stage fun _ => (sole_eq _).stage fun _ =>
  (sole_needed (sole_kind doc) _).stage fun _ =>
  (sole_items _ _).stage fun _ => (sole_each (sole_scope_at doc) _).stage fun _ => sole_eq _

/-- Read the value of a node and go on. -/
theorem node_stage {α β : Type} {doc : json.Document} (sound : Sound doc) {i} (h : Here doc i) {law : json.Value → Answer α → Prop}
    {f : json.Value → Result (Answer α)} (each : ∀ v, JsonParse.own v ≤ 8388608 → Runs1 (f v) (law v))
    {k : Answer α → Result (Answer β)} {next : α → Answer β → Prop}
    (ok : ∀ a, Node doc i law (.Ok a) → Runs1 (k (.Ok a)) (next a)) (err : ∀ e, k (.Err e) = .ok (.Err e)) :
    Runs1 (do
      let v ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice json.Value) doc.nodes i
      let r ← f v
      k r) (Then (Node doc i law) next) := by
  obtain ⟨r, run, v, a, law⟩ := node_total sound h each
  rw [a.index, bind_ok] at run ⊢
  rw [run, bind_ok]
  cases r with
  | Ok x => exact stage_ok (read := Node doc i _) ⟨v, a, law⟩ (ok x ⟨v, a, law⟩)
  | Err e => exact stage_err (read := Node doc i _) ⟨v, a, law⟩ (err e)

/-- The check that a key set number is positive. -/
theorem positive_stage {β : Type} (e : context.ContextError) (n : Std.I32) {yes : Result (Answer β)} {next : Answer β → Prop}
    (ok : Runs1 yes next) :
    Runs1 (if n <= (⟨0, by decide⟩ : Std.I32) then .ok (.Err e) else yes) (Then (Positive e n) fun _ => next) := by
  by_cases h : 0 < n.val
  · have : ¬ n ≤ (⟨0, by decide⟩ : Std.I32) := fun g => by have g : n.val ≤ 0 := g; omega
    rw [ite_eq_right this]
    exact stage_ok (a := ()) (by rw [Positive, ite_eq_left h]) ok
  · have : n ≤ (⟨0, by decide⟩ : Std.I32) := by change n.val ≤ 0; omega
    rw [ite_eq_left this]
    exact stage_err (by rw [Positive, ite_eq_right h]) rfl

theorem claim_at_total {doc : json.Document} (sound : Sound doc) {i} (h : Here doc i) :
    Runs1 (context.codec.parse_group_json doc i) (ClaimAt doc i) := by
  unfold context.codec.parse_group_json
  refine object_stage h (fun pairs a => ?_) (fun _ => rfl)
  have led := sound.led a
  refine stage_bind (field_total doc pairs _ _ led) (fun scope f => ?_) (fun _ => rfl)
  refine stage_bind (field_total doc pairs _ _ led) (fun number g => ?_) (fun _ => rfl)
  refine stage_bind (field_total doc pairs _ _ led) (fun kind k => ?_) (fun _ => rfl)
  refine stage_bind (field_total doc pairs _ _ led) (fun holes l => ?_) (fun _ => rfl)
  have f := f.inside led; have g := g.inside led; have k := k.inside led; have l := l.inside led
  cases scope with
  | none => exact stage_err rfl rfl
  | some scope =>
  refine stage_bind (scope_at_total sound (f _ rfl)) (fun scope _ => ?_) (fun _ => rfl)
  cases number with
  | none => exact stage_err rfl rfl
  | some number =>
  refine node_stage sound (g _ rfl) i32_total (fun number _ => ?_) (fun _ => rfl)
  refine positive_stage _ number ?_
  cases kind with
  | none => exact stage_err rfl rfl
  | some kind =>
  refine node_stage sound (k _ rfl) kind_total (fun kind _ => ?_) (fun _ => rfl)
  refine stage_bind (items_total l) (fun items m => ?_) (fun _ => rfl)
  exact list_stage (holes_filled sound items (m.here sound)) (fun holes _ => ⟨_, rfl, rfl⟩) (fun _ _ => rfl)

theorem claims_filled {doc : json.Document} (sound : Sound doc) (items : Slice Std.Usize) (inside : ∀ i ∈ items.val, Here doc i) :
    Runs1 (context.codec.parse_groups_json doc items (Vec.new _)) (Filled (ClaimAt doc) items.val) := by
  unfold context.codec.parse_groups_json context.codec.parse_groups_json_loop
  rw [core.slice.Slice.iter, bind_ok]
  change Runs1 (loop (fun s : Iter Std.Usize × Vec context.Group => context.codec.parse_groups_json_loop.body doc s.1 s.2) (⟨items.val⟩, Vec.new _)) _
  refine fill_total items (context.codec.parse_group_json doc) (fun i m => claim_at_total sound (inside i m))
    (body := fun s => context.codec.parse_groups_json_loop.body doc s.1 s.2) (fun _ => rfl) (fun i rest acc => ?_)
  simp only [context.codec.parse_groups_json_loop.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok]
  refine congrArg _ (funext fun r => ?_)
  cases r <;> rfl

/-! ## Key sets -/

def KeySetAt (doc : json.Document) (i : Std.Usize) : Answer context.KeySet → Prop :=
  Then (Pairs_ doc i) fun pairs =>
    Then (Field doc pairs.val (bytes% "id").val (bytes% "id").val) fun id =>
    Then (Field doc pairs.val (bytes% "keys").val (bytes% "keys").val) fun keys =>
    Then (Needed .MalformedWire (fun i => Node doc i fun v => Decided (IntegerIs v) .MalformedWire) id) fun id =>
    Then (Positive .MalformedWire id) fun _ =>
    Then (Items doc keys) fun items => Then (Each (Text doc) items.val) fun keys r => r = .Ok ⟨id, keys⟩

theorem sole_key_set_at (doc i) : Sole (KeySetAt doc i) :=
  (sole_pairs _ _).stage fun _ => (sole_field _ _ _ _).stage fun _ => (sole_field _ _ _ _).stage fun _ =>
  (sole_needed (sole_integer doc) _).stage fun _ => (sole_eq _).stage fun _ =>
  (sole_items _ _).stage fun _ => (sole_each (sole_text doc) _).stage fun _ => sole_eq _

theorem keys_filled {doc : json.Document} (items : Slice Std.Usize) (inside : ∀ i ∈ items.val, Here doc i) :
    Runs1 (context.codec.parse_key_set_keys_json doc items (Vec.new _)) (Filled (Text doc) items.val) := by
  unfold context.codec.parse_key_set_keys_json context.codec.parse_key_set_keys_json_loop
  rw [core.slice.Slice.iter, bind_ok]
  change Runs1 (loop (fun s : Iter Std.Usize × Vec Str => context.codec.parse_key_set_keys_json_loop.body doc s.1 s.2) (⟨items.val⟩, Vec.new _)) _
  refine fill_total items (fun i => do
      let v ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice json.Value) doc.nodes i
      context.codec.json_text v) (fun i m => text_total (inside i m))
    (body := fun s => context.codec.parse_key_set_keys_json_loop.body doc s.1 s.2) (fun _ => rfl) (fun i rest acc => ?_)
  simp only [context.codec.parse_key_set_keys_json_loop.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok, bind_assoc]
  refine congrArg _ (funext fun v => congrArg _ (funext fun r => ?_))
  cases r <;> rfl

theorem key_set_at_total {doc : json.Document} (sound : Sound doc) {i} (h : Here doc i) :
    Runs1 (context.codec.parse_one_key_set_json doc i) (KeySetAt doc i) := by
  unfold context.codec.parse_one_key_set_json
  refine object_stage h (fun pairs a => ?_) (fun _ => rfl)
  have led := sound.led a
  refine stage_bind (field_total doc pairs _ _ led) (fun id f => ?_) (fun _ => rfl)
  refine stage_bind (field_total doc pairs _ _ led) (fun keys g => ?_) (fun _ => rfl)
  have f := f.inside led; have g := g.inside led
  cases id with
  | none => exact stage_err rfl rfl
  | some id =>
  refine node_stage sound (f _ rfl) i32_total (fun id _ => ?_) (fun _ => rfl)
  refine positive_stage _ id ?_
  refine stage_bind (items_total g) (fun items m => ?_) (fun _ => rfl)
  exact list_stage (keys_filled items (m.here sound)) (fun keys _ => ⟨_, rfl, rfl⟩) (fun _ _ => rfl)

theorem key_sets_filled {doc : json.Document} (sound : Sound doc) (items : Slice Std.Usize) (inside : ∀ i ∈ items.val, Here doc i) :
    Runs1 (context.codec.parse_key_sets_json doc items (Vec.new _)) (Filled (KeySetAt doc) items.val) := by
  unfold context.codec.parse_key_sets_json context.codec.parse_key_sets_json_loop
  rw [core.slice.Slice.iter, bind_ok]
  change Runs1 (loop (fun s : Iter Std.Usize × Vec context.KeySet => context.codec.parse_key_sets_json_loop.body doc s.1 s.2) (⟨items.val⟩, Vec.new _)) _
  refine fill_total items (context.codec.parse_one_key_set_json doc) (fun i m => key_set_at_total sound (inside i m))
    (body := fun s => context.codec.parse_key_sets_json_loop.body doc s.1 s.2) (fun _ => rfl) (fun i rest acc => ?_)
  simp only [context.codec.parse_key_sets_json_loop.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok]
  refine congrArg _ (funext fun r => ?_)
  cases r <;> rfl

end AuthzProof.ContextJson
