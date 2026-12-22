module
public import AuthzProof.ContextWireFields
public import AuthzProof.ContextCodecAnchors

/-! The protobuf anchor has exactly one arm. A nonempty ServiceRoot
    payload is malformed wire; an invalid resource name is a local error. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
open alloc.vec (Vec)
set_option linter.deprecated.syntax false

namespace AuthzProof.ContextWire
open Triple

abbrev tag (n : Nat) (fits : n < UScalarTy.U32.size := by decide) : Std.U32 := ⟨n, fits⟩

/-- A field may refuse; the next stage reads only a successful field. -/
inductive Then (read : Answer α → Prop) (next : α → Answer β → Prop) : Answer β → Prop
  | ok (found : read (.Ok a)) (further : next a r) : Then read next r
  | err (failed : read (.Err err)) : Then read next (.Err err)

theorem Then.unique {read : Answer α → Prop} {next : α → Answer β → Prop}
    (rUnique : ∀ {a b}, read a → read b → a = b)
    (nUnique : ∀ x {a b}, next x a → next x b → a = b) {a b}
    (left : Then read next a) (right : Then read next b) : a = b := by
  cases left with
  | ok found further =>
    cases right with
    | ok found' further' => cases rUnique found found'; exact nUnique _ further further'
    | err failed => cases rUnique found failed
  | err failed =>
    cases right with
    | ok found _ => cases rUnique failed found
    | err failed' => exact congrArg core.result.Result.Err (core.result.Result.Err.inj (rUnique failed failed'))

theorem ByteFields.count {values : List wire.Value} {out : List (Vec Std.U8)}
    (h : ByteFields values (.Ok out)) : out.length = values.length := by
  induction h with
  | empty => rfl
  | append _ ih => simp [ih]

theorem ByteSelection.count {number fields out} (h : ByteSelection number fields (.Ok out)) :
    out.val.length ≤ fields.length := by
  calc
    _ = (occurrences number fields).length := ByteFields.count h
    _ ≤ fields.length := by simp [occurrences, List.length_filter_le]

def rootName : name.Name := ⟨Str.ofBytes [], Vec.new Str⟩

theorem root_name : name.Name.root = .ok rootName := rfl

def NamedResource (raw : Bytes) : Answer name.Name → Prop
  | .Ok name => Spells raw name
  | .Err .InvalidUtf8 => ¬ Utf8Valid raw
  | .Err .InvalidContext => Utf8Valid raw ∧ ¬ ∃ n, Spells raw n
  | .Err _ => False

theorem named_resource_unique {raw a b} (ha : NamedResource raw a) (hb : NamedResource raw b) : a = b := by
  cases a <;> cases b
  · exact NameParse.Meaning.unique (bytes := raw) ha hb
  · rename_i n e
    cases e <;> simp_all [NamedResource, Spells]
    · exact (hb ⟨n, ha⟩).elim
  · rename_i e n
    cases e <;> simp_all [NamedResource, Spells]
    · exact (ha ⟨n, hb⟩).elim
  · rename_i e f
    cases e <;> cases f <;> simp_all [NamedResource]

/-- Empty ServiceRoot or one valid resource name, including the error
    distinction needed to decide whether to discard a context. -/
def AnchorArms (roots resources : ByteVectors) (answer : Answer name.Name) : Prop :=
  if roots.val.length + resources.val.length = 1 then
    if roots.val.length = 1 then
      ∃ root ∈ roots.val, answer =
        (if root.val = [] then .Ok rootName else .Err .MalformedWire)
    else ∃ raw ∈ resources.val, NamedResource raw.val answer
  else answer = .Err .InvalidContext

theorem AnchorArms.unique {roots resources a b}
    (h : AnchorArms roots resources a) (g : AnchorArms roots resources b) : a = b := by
  unfold AnchorArms at h g
  split at h
  · rename_i sum
    rw [ite_eq_left sum] at g
    split at h
    · rename_i one
      rw [ite_eq_left one] at g
      obtain ⟨x, hx, rfl⟩ := h
      obtain ⟨y, hy, rfl⟩ := g
      obtain ⟨z, only⟩ := List.length_eq_one_iff.mp one
      simp [only] at hx hy
      rw [hx, hy]
    · rename_i notRoot
      rw [ite_eq_right notRoot] at g
      obtain ⟨x, hx, ha⟩ := h
      obtain ⟨y, hy, hb⟩ := g
      obtain ⟨z, only⟩ := List.length_eq_one_iff.mp (show resources.val.length = 1 by omega)
      simp [only] at hx hy
      exact named_resource_unique (hx ▸ ha) (hy ▸ hb)
  · rename_i wrong
    rw [ite_eq_right wrong] at g
    exact h.trans g.symm

def AnchorFields (fields : Vec wire.Field) :=
  Then (ByteSelection (tag 1) fields.val) fun roots =>
    Then (ByteSelection (tag 2) fields.val) (AnchorArms roots)

def AnchorReads (bytes : Bytes) (out : Answer name.Name) : Prop :=
  (∃ fs, Framed bytes fs ∧ AnchorFields fs out) ∨
  ((¬ ∃ fs, Framed bytes fs) ∧ out = .Err .MalformedWire)

theorem AnchorReads.unique {bytes a b} (h : AnchorReads bytes a) (g : AnchorReads bytes b) : a = b := by
  rcases h with ⟨fields, parsed, reading⟩ | ⟨bad, rfl⟩
  · rcases g with ⟨other, parsed', reading'⟩ | ⟨bad, _⟩
    · have same := core.result.Result.Ok.inj (Frame.Meaning.unique parsed parsed')
      cases same
      exact reading.unique ByteSelection.unique (fun _ h g => h.unique ByteSelection.unique (fun _ => AnchorArms.unique) g) reading'
    · exact (bad ⟨fields, parsed⟩).elim
  · rcases g with ⟨other, parsed, _⟩ | ⟨_, rfl⟩
    · exact (bad ⟨other, parsed⟩).elim
    · rfl

private theorem parse_name_spec (s : Str) :
    ⦃⌜Utf8Valid s.bytes.val⌝⦄ name.Name.parse s
    ⦃⇓ r => ⌜NameParse.Meaning s.bytes.val r⌝⦄ :=
  total_iff.mpr (NameParse.parse_total s)

private theorem bytes_spec (fs : Slice wire.Field) (n : Std.U32) :
    ⦃⌜True⌝⦄ context.codec.decode_bytes fs n
    ⦃⇓ r => ⌜ByteSelection n fs.val r ∧ ∀ out, r = .Ok out → out.val.length ≤ fs.val.length⌝⦄ := by
  refine total_iff.mpr fun _ => ?_
  obtain ⟨r, eq, read⟩ := bytes_total fs n
  exact ⟨r, eq, read, fun _ same => by cases same; exact read.count⟩

theorem wire_frame_spec (input : Slice Std.U8) :
    ⦃⌜True⌝⦄ wire.decode input .Message
    ⦃⇓ r => ⌜Frame.Meaning .Message input.val r ∧
      ∀ fields, r = .Ok fields → fields.val.length ≤ 4194304⌝⦄ := by
  refine total_iff.mpr fun _ => ?_
  obtain ⟨r, eq, meaning⟩ := Frame.total input .Message
  refine ⟨r, eq, meaning, fun fs same => ?_⟩
  cases same
  exact Nat.le_trans meaning.success_bounds.1 meaning.success_bounds.2

@[spec] theorem string_from_utf8 (data : Vec Std.U8) :
    ⦃⌜True⌝⦄ alloc.string.String.from_utf8 data
    ⦃⇓ r => ⌜match r with | .Ok s => s.bytes = data ∧ Utf8Valid data.val
                          | .Err _ => ¬ Utf8Valid data.val⌝⦄ := by
  refine total_iff.mpr fun _ => ?_
  rcases StringBytes.parse_total data with ⟨valid, eq⟩ | ⟨invalid, e, eq⟩
  · exact ⟨_, eq, rfl, valid⟩
  · exact ⟨_, eq, invalid⟩

theorem anchor_spec (input : Slice Std.U8) :
    ⦃⌜True⌝⦄ context.codec.decode_anchor_bytes input ⦃⇓ r => ⌜AnchorReads input.val r⌝⦄ := by
  unfold context.codec.decode_anchor_bytes
  mvcgen [wire_frame_spec, bytes_spec, parse_name_spec, root_name, StringBytes.copy]
  all_goals try solve | grind [Nat.ne_of_lt]
  all_goals try
    apply Or.inl
    refine ⟨_, by assumption, ?_⟩
    apply Then.ok (by assumption)
    apply Then.ok (by assumption)
    unfold AnchorArms
  all_goals try grind

theorem anchor_exact (input : Slice Std.U8) (out : Answer name.Name) :
    context.codec.decode_anchor_bytes input = .ok out ↔ AnchorReads input.val out := by
  obtain ⟨found, eq, read⟩ := total (anchor_spec input) trivial
  rw [eq, Result.ok.injEq]
  exact ⟨fun h => h ▸ read, read.unique⟩

end AuthzProof.ContextWire
