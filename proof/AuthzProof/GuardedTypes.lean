module
public import AuthzProof.AvailableReads
public import AuthzProof.GuardedResource

/-! §§4.2, 4.5. A type whose definitions do not agree can stay in the descriptors as long as no declaration refers to it. A write to
    it could need a guard, so a disputed type with guarded fields is refused at once. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives DescriptorSize

def GuardedTypes (s : Schema) (a : KnownTypes) : Ans Unit → Prop :=
  Goes (fun (_ : Unit) r =>
    Pick (r.resource_type ∈ a.disputed.val)
      (Then (HasGuard s r) fun guarded => Pick (guarded = true) (Refuse .ConflictingResource) (Ok ()))
      (Ok ())) Ok () a.resources.val

/-- Every resource that a requirement can name. -/
def AvailableResources (s : Schema) (own : Vec Resource) : Ans KnownTypes → Prop :=
  Then (Gathers s own) fun a => Then (GuardedTypes s a) fun _ => Ok a

theorem AvailableResources.gathers {s own a} (h : AvailableResources s own (.Ok a)) : Gathers s own (.Ok a) := by
  obtain ⟨_, h, rest⟩ := Then.ok h
  obtain ⟨_, _, same⟩ := Then.ok rest
  cases same; exact h

theorem guarded_types_give {s : Schema} {a : KnownTypes} (valid : ∀ r ∈ a.resources.val, ShapeInput s r)
    (fields : SchemaTotalBound.schemaFields s ≤ 16777216) :
    Gives Eq (descriptor.register.Schema.check_guarded_types s a) (GuardedTypes s a) := by
  refine known (d := ⟨a.resources.val⟩) rfl (walk (body := fun i => descriptor.register.Schema.check_guarded_types_loop.body s a.disputed i)
    a.resources.val (known rfl (ret (.done rfl))) fun r mem xs => ?_)
  refine known rfl (known (containsString _ _) (pick_known (fun _ => ?_) fun _ => ret .on))
  exact tries (guarded_gives (valid r mem) fields) (fun _ _ => pick (fun _ => ret (.err rfl)) fun _ => ret .on) (by passes)

theorem available_gives {s : Schema} (linked : Ready s) (own : Vec Resource) (small : own.val.length ≤ 2048 * 1099511627776)
    (fields : SchemaTotalBound.schemaFields s ≤ 16777216) (valid : ∀ a, Gathers s own (.Ok a) → ∀ r ∈ a.resources.val, ShapeInput s r) :
    Gives Eq (descriptor.register.Schema.available_resources s (alloc.vec.Vec.deref own)) (AvailableResources s own) := by
  have big : 2048 * 1099511627776 + 1099511627776 + 16777216 * 16777216 < UScalarTy.Usize.size := by decide
  have wide := linked.wide.messages
  have few := linked.few
  have none_ : (OwnTypes own).disputed.val.length = 0 := rfl
  have all : (OwnTypes own).resources.val.length = own.val.length := rfl
  have local_ : (OwnTypes own).local.val ≤ (OwnTypes own).resources.val.length := Nat.le_of_eq (Slice.len_val _)
  refine known (alloc.slice.Slice.to_vec_eq_self_iff.mpr fun r _ => CatalogReady.resource_same r) ?_
  unfold AvailableResources Gathers
  rw [then_then]
  refine tries_state (messages_give linked (OwnTypes own) ⟨local_, by omega, by omega⟩) (fun a ha => ?_) (by passes)
  have grown := messages_grown ha
  refine tries_state (files_give linked a ⟨by rw [grown.own]; exact Nat.le_trans local_ grown.kept, by have := grown.resources; omega, by have := grown.disputed; omega⟩) (fun b hb => ?_) (by passes)
  exact tries (guarded_types_give (valid b (.inl ⟨a, ha, hb⟩)) fields) (fun _ _ => ret rfl) (by passes)

#print axioms available_gives
end AuthzProof.SchemaRules
