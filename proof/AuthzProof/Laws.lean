module
public import Generated
public import Aeneas.Bounded.CollectionLaws
public import Aeneas.Bounded.ScalarLaws
public import Aeneas.Bounded.FormatLaws

/-! Shared logical vocabulary. These are predicates over the representation
    at a single service, not implementations of the Rust checks. -/
@[expose] public section
open Aeneas.Bounded authz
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
  path.segments.val.length ≤ 256 ∧ (∀ part ∈ path.segments.val, Segment part.val) ∧
  bytes = List.intercalate [Slash] (path.segments.val.map Slice.val)

def Canonical (path : name.Name) : Prop :=
  path.segments.val = [] ∨ ∃ bytes, Spells bytes path

def TextEquality : Prop :=
  ∀ a b : name.Text, name.Text.Insts.CoreCmpPartialEqText.eq a b = .ok (decide (a = b))

def SegmentTest : Prop :=
  ∀ bytes : Slice Std.U8, ∃ b, name.valid_segment bytes = .ok b ∧ (b = true ↔ Segment bytes.val)

def Utf8Test : Prop :=
  ∀ bytes : Slice Std.U8, ∃ b, name.valid_utf8 bytes = .ok b ∧ (b = true ↔ Utf8Valid bytes.val)

def PrefixTest : Prop :=
  ∀ scope target : name.Name, ∃ b, name.Name.covers scope target = .ok b ∧
    (b = true ↔ Covers scope target)

def Agrees (pairs : List (α × β)) (key : α) (value : β) : Prop :=
  (key, value) ∈ pairs ∧ ∀ other, (key, other) ∈ pairs → other = value

def Matches (rule : policy.Rule) (key : name.Text) (target : name.Name) : Prop :=
  Covers rule.scope target ∧ key ∈ rule.keys.val

end AuthzProof
