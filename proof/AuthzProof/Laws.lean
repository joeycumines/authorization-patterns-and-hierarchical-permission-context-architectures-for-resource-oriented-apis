module
public import Generated
public import Aeneas.Bounded.CollectionLaws
public import Aeneas.Bounded.ScalarLaws
public import Aeneas.Bounded.FormatLaws
public import Aeneas.Bounded.StringLaws
public import Aeneas.Bounded.Membership

/-! Shared logical vocabulary. These are predicates over the representation
    at a single service, not implementations of the Rust checks. -/
@[expose] public section
open Aeneas.Bounded authz
deriving instance DecidableEq for Aeneas.Bounded.Str

namespace AuthzProof

def Segment (bytes : List Std.U8) : Prop :=
  bytes ≠ [] ∧ bytes.map UScalar.val ≠ [46] ∧ bytes.map UScalar.val ≠ [46, 46] ∧
  bytes.map UScalar.val ≠ [45] ∧
  ∀ b ∈ bytes, b.val ≠ 37 ∧ b.val ≠ 47 ∧ b.val ≠ 92

def Covers (scope target : name.Name) : Prop :=
  scope.segments.val <+: target.segments.val

def Slash : Std.U8 := ⟨47, by decide⟩

/-- A relation between relative wire bytes and a non-root path. The empty
    segment list denotes only the separately tagged service root. -/
def Spells (bytes : List Std.U8) (path : name.Name) : Prop :=
  bytes.length ≤ 65536 ∧ Utf8Valid bytes ∧ path.segments.val ≠ [] ∧
  path.segments.val.length ≤ 256 ∧ (∀ part ∈ path.segments.val, Segment part.bytes.val) ∧
  path.path.bytes.val = bytes ∧
  bytes = List.intercalate [Slash] (path.segments.val.map (·.bytes.val))

def Canonical (path : name.Name) : Prop :=
  (path.segments.val = [] ∧ path.path.bytes.val = []) ∨ ∃ bytes, Spells bytes path

def TextEquality : Prop :=
  ∀ a b : Str, alloc.string.String.eq a b = .ok (decide (a = b))

theorem textEquality : TextEquality := by
  intro a b
  by_cases h : a = b
  · subst b
    exact (Str.eq_iff a a).mpr rfl |>.trans (by simp)
  have ne : a.bytes.val ≠ b.bytes.val := by
    intro e
    apply h
    cases a; cases b
    exact congrArg Str.mk (Slice.val_inj e)
  simp [alloc.string.String.eq, Str.eq, ne, h]

theorem containsString (xs : Slice Str) (s : Str) :
    core.slice.Slice.contains alloc.string.PartialEqString xs s = .ok (decide (s ∈ xs.val)) :=
  Membership.contains alloc.string.PartialEqString (fun a b => textEquality a b) xs s

theorem containsName (xs : Slice name.Name) (n : name.Name) :
    ∃ b, core.slice.Slice.contains name.Name.Insts.CoreCmpPartialEqName xs n = .ok b ∧
      (b = true ↔ ∃ m ∈ xs.val, m.path = n.path) :=
  Membership.total _ _ _ _ (fun m _ => ⟨_,textEquality m.path n.path,by simp⟩)

def SegmentTest : Prop :=
  ∀ bytes : Slice Std.U8, ∃ b, name.valid_segment bytes = .ok b ∧ (b = true ↔ Segment bytes.val)

def PrefixTest : Prop :=
  ∀ scope target : name.Name, ∃ b, name.Name.covers scope target = .ok b ∧
    (b = true ↔ Covers scope target)

def Agrees (pairs : List (α × β)) (key : α) (value : β) : Prop :=
  (key, value) ∈ pairs ∧ ∀ other, (key, other) ∈ pairs → other = value

def Matches (rule : policy.Rule) (key : Str) (target : name.Name) : Prop :=
  Covers rule.scope target ∧ key ∈ rule.keys.val

end AuthzProof
