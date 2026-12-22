module
public import AuthzProof.Triple

/-! Field identity, null presence, and oneof selection in a ProtoJSON object. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do

set_option linter.deprecated.syntax false

namespace AuthzProof.ProtoJson
open Triple

@[spec] theorem str_eq_spec (a b : Str) {Q : PostCond _ Shape} :
    ⦃Q.1 (decide (a = b))⦄ Str.eq a b ⦃Q⦄ := by
  change ⦃Q.1 (decide (a = b))⦄ alloc.string.String.eq a b ⦃Q⦄
  exact text_eq_spec a b

@[spec] theorem string_len_spec (a : Str) {Q : PostCond _ Shape} :
    ⦃Q.1 a.bytes.len⦄ alloc.string.String.len a ⦃Q⦄ := fun h => h

@[spec] theorem contains_number_spec (xs : Slice Std.U32) (x : Std.U32)
    {Q : PostCond _ Shape} :
    ⦃Q.1 (decide (x ∈ xs.val))⦄ core.slice.Slice.contains core.cmp.PartialEqU32 xs x ⦃Q⦄ := by
  rw [Membership.u32]
  exact fun h => h

@[spec] theorem contains_string_spec (xs : Slice Str) (x : Str) {Q : PostCond _ Shape} :
    ⦃Q.1 (decide (x ∈ xs.val))⦄ core.slice.Slice.contains alloc.string.PartialEqString xs x ⦃Q⦄ := by
  rw [containsString]
  exact fun h => h

def NullValueName : Str :=
  Str.ofBytes [103, 111, 111, 103, 108, 101, 46, 112, 114, 111, 116, 111, 98, 117, 102, 46,
    78, 117, 108, 108, 86, 97, 108, 117, 101]

def ValueName : Str :=
  Str.ofBytes [103, 111, 111, 103, 108, 101, 46, 112, 114, 111, 116, 111, 98, 117, 102, 46,
    86, 97, 108, 117, 101]

def CarriesNull (c : descriptor.schema.Column) : Prop :=
  c.type_name = some NullValueName ∨ c.type_name = some ValueName

def IsNull : json.Value → Prop
  | .Null => True
  | _ => False

def Unset (c : descriptor.schema.Column) (v : json.Value) : Prop :=
  IsNull v ∧ (c.repeated = true ∨ ¬ CarriesNull c)

/-- Recording a JSON member refers to its protobuf field number. A null that
does not carry presence still consumes the number, but selects no oneof arm. -/
inductive MemberPresence (c : descriptor.schema.Column) (v : json.Value)
    (numbers : List Std.U32) (oneofs : List Str) :
    core.result.Result Bool wire.DecodeError → List Std.U32 → List Str → Prop
  | duplicate (used : c.number ∈ numbers) :
      MemberPresence c v numbers oneofs (.Err .Malformed) numbers oneofs
  | unset (fresh : c.number ∉ numbers) (empty : Unset c v) :
      MemberPresence c v numbers oneofs (.Ok false) (numbers ++ [c.number]) oneofs
  | plain (fresh : c.number ∉ numbers) (set : ¬ Unset c v) (group : c.real_oneof = none) :
      MemberPresence c v numbers oneofs (.Ok true) (numbers ++ [c.number]) oneofs
  | conflict (fresh : c.number ∉ numbers) (set : ¬ Unset c v) {g : Str}
      (group : c.real_oneof = some g) (used : g ∈ oneofs) :
      MemberPresence c v numbers oneofs (.Err .Malformed) (numbers ++ [c.number]) oneofs
  | select (fresh : c.number ∉ numbers) (set : ¬ Unset c v) {g : Str}
      (group : c.real_oneof = some g) (unused : g ∉ oneofs) :
      MemberPresence c v numbers oneofs (.Ok true) (numbers ++ [c.number]) (oneofs ++ [g])

attribute [local grind ←] MemberPresence.duplicate MemberPresence.unset MemberPresence.plain
  MemberPresence.select

@[local grind ←] theorem conflict_of_seen {c v numbers oneofs}
    (fresh : c.number ∉ numbers) (set : ¬ Unset c v)
    (used : ∃ g, c.real_oneof = some g ∧ g ∈ oneofs) :
    MemberPresence c v numbers oneofs (.Err .Malformed) (numbers ++ [c.number]) oneofs := by
  obtain ⟨g, group, used⟩ := used
  exact .conflict fresh set group used

theorem MemberPresence.unique {c v ns gs r r' ns' ns'' gs' gs''}
    (h : MemberPresence c v ns gs r ns' gs')
    (h' : MemberPresence c v ns gs r' ns'' gs'') :
    r = r' ∧ ns' = ns'' ∧ gs' = gs'' := by
  cases h <;> cases h' <;> simp_all

@[spec] theorem is_null_present_spec (c) :
    ⦃⌜True⌝⦄ request.json.is_null_present c ⦃⇓ b => ⌜b = true ↔ CarriesNull c⌝⦄ := by
  unfold request.json.is_null_present
  mvcgen <;> simp_all [CarriesNull, NullValueName, ValueName]

theorem field_present_spec (c) (v : json.Value) (ns : alloc.vec.Vec Std.U32)
    (gs : alloc.vec.Vec Str) :
    ⦃⌜ns.val.length + 1 < UScalarTy.Usize.size ∧ gs.val.length + 1 < UScalarTy.Usize.size⌝⦄
    request.json.field_present c v ns gs
    ⦃⇓ r => ⌜MemberPresence c v ns.val gs.val r.1 r.2.1.val r.2.2.val⌝⦄ := by
  unfold request.json.field_present
  cases v <;> mvcgen -trivial <;> grind [Unset, IsNull]

theorem field_present_iff (c v) (ns : alloc.vec.Vec Std.U32) (gs : alloc.vec.Vec Str)
    (room : ns.val.length + 1 < UScalarTy.Usize.size ∧ gs.val.length + 1 < UScalarTy.Usize.size)
    (r : core.result.Result Bool wire.DecodeError) (ns' : alloc.vec.Vec Std.U32)
    (gs' : alloc.vec.Vec Str) :
    request.json.field_present c v ns gs = .ok (r, ns', gs') ↔
      MemberPresence c v ns.val gs.val r ns'.val gs'.val := by
  obtain ⟨⟨actual, numbers, oneofs⟩, run, valid⟩ := total (field_present_spec c v ns gs) room
  rw [run]
  constructor
  · intro same
    cases same
    exact valid
  · intro spec
    obtain ⟨answer, numbersEq, oneofsEq⟩ := valid.unique spec
    change actual = r at answer
    change numbers.val = ns'.val at numbersEq
    change oneofs.val = gs'.val at oneofsEq
    rw [answer, Slice.val_inj numbersEq, Slice.val_inj oneofsEq]

end AuthzProof.ProtoJson
