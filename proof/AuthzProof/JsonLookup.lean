module
public import AuthzProof.JsonTime
public import AuthzProof.JsonDouble
public import AuthzProof.JsonInteger
public import AuthzProof.JsonParse
public import AuthzProof.ProtoJsonColumns

/-! Looking up types, fields and single values while decoding JSON returns on every input. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do

set_option linter.deprecated.syntax false

namespace AuthzProof.JsonLookup
open Triple JsonText JsonParse

/-! ## Names -/

@[spec] theorem oneof_clone_spec (o : Option Str) :
    ⦃⌜True⌝⦄ core.option.Option.clone alloc.string.CloneString o ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold core.option.Option.clone
  cases o <;> mvcgen

@[spec] theorem is_wrapper_spec (c) : ⦃⌜True⌝⦄ request.json.is_wrapper c ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold request.json.is_wrapper; mvcgen
@[spec] theorem classify_wkt_spec (c) : ⦃⌜True⌝⦄ request.json.classify_wkt c ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold request.json.classify_wkt; mvcgen
@[spec] theorem value_arm_name_spec (c) : ⦃⌜True⌝⦄ request.json.value_arm_name c ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold request.json.value_arm_name; mvcgen
@[spec] theorem map_json_error_spec (c) : ⦃⌜True⌝⦄ request.json.map_json_error c ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold request.json.map_json_error; mvcgen
@[spec] theorem item_limit_spec (m r f) : ⦃⌜True⌝⦄ request.Method.item_limit m r f ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold request.Method.item_limit; mvcgen

/-! ## Searches -/

@[spec] theorem message_id_spec (schema : descriptor.schema.Schema) (n : Str) :
    ⦃⌜True⌝⦄ request.json.message_id schema n
    ⦃⇓ r => ⌜∀ i, r = .Ok i → i.val < schema.messages.val.length⌝⦄ := by
  refine total_iff.mpr fun _ => ?_
  obtain ⟨r, run, spec⟩ := total (ProtoJson.message_id_spec schema n) trivial
  refine ⟨r, run, fun i h => ?_⟩
  subst r
  cases spec with
  | found named _ =>
    obtain ⟨_, read, _⟩ := named
    exact (List.getElem?_eq_some_iff.mp read).1

@[spec] theorem field_spec (m : descriptor.schema.Message) (n : Std.U32) :
    ⦃⌜True⌝⦄ descriptor.schema.Message.field m n ⦃⇓ r => ⌜∀ c, r = some c → c ∈ m.fields.val⌝⦄ := by
  unfold descriptor.schema.Message.field
  mvcgen
  unfold descriptor.schema.Message.field_loop
  refine (loop_total (body := fun it => descriptor.schema.Message.field_loop.body n it)
    (fun it : core.slice.iter.Iter descriptor.schema.Column => ∀ c ∈ it.remaining, c ∈ m.fields.val)
    (fun it => it.remaining.length) (fun r => ∀ c, r = some c → c ∈ m.fields.val) ?_ _ ?_ (Nat.lt_succ_self _)) trivial
  · intro it inv
    unfold descriptor.schema.Message.field_loop.body
    mvcgen <;> grind
  · exact fun c h => h

@[spec] theorem enum_by_name_spec (v n) : ⦃⌜True⌝⦄ request.json.enum_by_name v n ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold request.json.enum_by_name
  mvcgen
  unfold request.json.enum_by_name_loop
  refine (loop_total (body := fun it => request.json.enum_by_name_loop.body n it) (fun _ => True)
    (fun it => it.remaining.length) (fun _ => True) ?_ _ trivial (Nat.lt_succ_self _)) trivial
  intro it _; unfold request.json.enum_by_name_loop.body; mvcgen <;> grind

@[spec] theorem enum_has_value_spec (v n) : ⦃⌜True⌝⦄ request.json.enum_has_value v n ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold request.json.enum_has_value
  mvcgen
  unfold request.json.enum_has_value_loop
  refine (loop_total (body := fun it => request.json.enum_has_value_loop.body n it) (fun _ => True)
    (fun it => it.remaining.length) (fun _ => True) ?_ _ trivial (Nat.lt_succ_self _)) trivial
  intro it _; unfold request.json.enum_has_value_loop.body; mvcgen <;> grind

@[spec] theorem enumeration_spec (s n) : ⦃⌜True⌝⦄ descriptor.schema.Schema.enumeration s n ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold descriptor.schema.Schema.enumeration
  mvcgen
  unfold descriptor.schema.Schema.enumeration_loop
  refine (loop_total (body := fun it => descriptor.schema.Schema.enumeration_loop.body n it) (fun _ => True)
    (fun it => it.remaining.length) (fun _ => True) ?_ _ trivial (Nat.lt_succ_self _)) trivial
  intro it _; unfold descriptor.schema.Schema.enumeration_loop.body; mvcgen <;> grind

/-- Seen sets grow by at most one member at a time. -/
@[spec] theorem presence_room_spec (c v) (ns : alloc.vec.Vec Std.U32) (gs : alloc.vec.Vec Str) :
    ⦃⌜ns.val.length + 1 < UScalarTy.Usize.size ∧ gs.val.length + 1 < UScalarTy.Usize.size⌝⦄
      request.json.field_present c v ns gs
    ⦃⇓ r => ⌜r.2.1.val.length ≤ ns.val.length + 1 ∧ r.2.2.val.length ≤ gs.val.length + 1⌝⦄ := by
  refine total_iff.mpr fun room => ?_
  obtain ⟨⟨r, ns', gs'⟩, run, branch⟩ := total (ProtoJson.field_present_spec c v ns gs) room
  refine ⟨(r, ns', gs'), run, ?_⟩
  have grows {r numbers groups} (h : ProtoJson.MemberPresence c v ns.val gs.val r numbers groups) :
      numbers.length ≤ ns.val.length + 1 ∧ groups.length ≤ gs.val.length + 1 := by
    cases h <;> simp
  exact grows branch

/-- What an optional index found so far, and the position, satisfy. -/
def Found (below : Nat) (s : Option Std.Usize × Std.Usize) (stop : Nat) : Prop :=
  s.2.val ≤ stop ∧ ∀ i, s.1 = some i → i.val < below

@[spec] theorem resolve_column_spec (fields : Slice descriptor.schema.Column) (n : Str) :
    ⦃⌜True⌝⦄ request.json.resolve_column fields n
    ⦃⇓ r => ⌜∀ i, r = .Ok i → i.val < fields.val.length⌝⦄ := by
  refine total_iff.mpr fun _ => ?_
  obtain ⟨r, run, spec⟩ := total (ProtoJson.resolve_column_spec fields n) trivial
  refine ⟨r, run, fun i h => ?_⟩
  subst r
  cases spec with
  | found only =>
    obtain ⟨_, read, _⟩ := only.1
    exact (List.getElem?_eq_some_iff.mp read).1

@[spec] theorem is_json_string_spec (doc : json.Document) (i : Std.Usize) :
    ⦃⌜i.val < doc.nodes.val.length⌝⦄ request.json.is_json_string doc i ⦃⇓ _ => ⌜True⌝⦄ := by
  refine total_iff.mpr fun h => total (P := True) ?_ trivial
  unfold request.json.is_json_string; mvcgen

@[spec] theorem find_any_type_spec (doc : json.Document) (entries : Slice (Str × Std.Usize)) :
    ⦃⌜∀ e ∈ entries.val, e.2.val < doc.nodes.val.length⌝⦄ request.json.find_any_type doc entries
    ⦃⇓ r => ⌜∀ i, r = .Ok i → i.val < doc.nodes.val.length⌝⦄ := by
  refine total_iff.mpr fun inside => total (P := True) ?_ trivial
  unfold request.json.find_any_type request.json.find_any_type_loop
  have size := entries.bound
  refine loop_total (body := fun (s : Option Std.Usize × Std.Usize) =>
      request.json.find_any_type_loop.body doc entries s.1 s.2)
    (fun s => Found doc.nodes.val.length s entries.val.length)
    (fun s => entries.val.length - s.2.val)
    (fun r => ∀ i, r = .Ok i → i.val < doc.nodes.val.length) ?_ _ ⟨Nat.zero_le _, by simp⟩ ?_
  · rintro ⟨f, i⟩ ⟨le, found⟩
    dsimp only at le found ⊢
    have at_ : ∀ (j : Nat) e, entries.val[j]? = some e → e.2.val < doc.nodes.val.length :=
      fun j e h => inside e (List.mem_of_getElem? h)
    unfold request.json.find_any_type_loop.body
    mvcgen <;> grind [Found]
  · simp only [LoopBound.steps]; omega

@[spec] theorem rsplit_slash_spec (bytes : Slice Std.U8) :
    ⦃⌜bytes.val.length < 2 ^ 40⌝⦄ request.json.rsplit_slash bytes
    ⦃⇓ r => ⌜∀ i, r = some i → i.val ≤ bytes.val.length⌝⦄ := by
  refine total_iff.mpr fun short => total (P := True) ?_ trivial
  unfold request.json.rsplit_slash request.json.rsplit_slash_loop
  refine loop_total (body := fun i => request.json.rsplit_slash_loop.body bytes i)
    (fun i : Std.Usize => i.val ≤ bytes.val.length) (fun i => i.val)
    (fun r => ∀ i, r = some i → i.val ≤ bytes.val.length) ?_ _ (by simp) ?_
  · intro i inv
    unfold request.json.rsplit_slash_loop.body
    mvcgen <;> grind
  · have : (Slice.len bytes).val = bytes.val.length := by simp
    simp only [LoopBound.steps]; grind

/-! ## Single values -/

/-- A value holding at most `most` bytes. -/
def Slim (most : Nat) (v : request.Value) : Prop := ∀ b, v = .Bytes b → b.val.length ≤ most

@[grind ←] theorem slim_word (m w) : Slim m (.Word w) := fun _ h => by cases h
@[grind ←] theorem slim_message (m w) : Slim m (.Message w) := fun _ h => by cases h
@[grind ←] theorem slim_bytes {m : Nat} {b : alloc.vec.Vec Std.U8} (h : b.val.length ≤ m) : Slim m (.Bytes b) :=
  fun _ e => by cases e; exact h
theorem Slim.mono {m n v} (h : Slim m v) (le : m ≤ n) : Slim n v := fun b e => Nat.le_trans (h b e) le

@[spec] theorem decode_enum_spec (s c) (v : json.Value) :
    ⦃⌜own v < 2 ^ 40⌝⦄ request.json.decode_enum s c v
    ⦃⇓ r => ⌜∀ p, r = .Ok p → Slim (own v) p.1⌝⦄ := by
  refine total_iff.mpr fun short => total (P := True) ?_ trivial
  unfold request.json.decode_enum
  mvcgen -trivial
  all_goals grind [own]

set_option maxHeartbeats 4000000 in
@[spec] theorem decode_scalar_spec (s c) (v : json.Value) :
    ⦃⌜own v < 2 ^ 40⌝⦄ request.json.decode_scalar s c v
    ⦃⇓ r => ⌜∀ p, r = .Ok p → Slim (own v) p.1⌝⦄ := by
  refine total_iff.mpr fun short => total (P := True) ?_ trivial
  unfold request.json.decode_scalar
  mvcgen -trivial
  all_goals grind [own]

end AuthzProof.JsonLookup
