module
public import AuthzProof.StandardKey

/-! §4.2. A wildcard identifies a variable of the parent, not the leaf.
    A batch may wildcard the header parent but never an item's address. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives

def ParentVariable (r : Resource) (v : Str) : Prop :=
  ∃ p ∈ r.patterns.val, domain.Atom.Id v ∈
    p.atoms.val.take (p.atoms.val.length - if p.atoms.val.length % 2 = 0 then 2 else 1)

theorem wildcard_known (r : Resource) (v : Str) :
    ∃ b, descriptor.geometry.Resource.allows_wildcard r v = .ok b ∧ (b = true ↔ ParentVariable r v) := by
  refine Scan.any (descriptor.geometry.Resource.allows_wildcard_loop.body v)
    (fun p => domain.Atom.Id v ∈ p.atoms.val.take
      (p.atoms.val.length - if p.atoms.val.length % 2 = 0 then 2 else 1)) rfl ?_ r.patterns.val
  intro p ps
  let atoms : Vec domain.Atom :=
    ⟨p.atoms.val.take (p.atoms.val.length - if p.atoms.val.length % 2 = 0 then 2 else 1),
      Nat.lt_of_le_of_lt (List.length_take_le' ..) p.atoms.bound⟩
  have parent : domain.Pattern.parent p = .ok ⟨atoms⟩ := pattern_parent p
  obtain ⟨b,test,hit⟩ := declares_known atoms v
  simp only [descriptor.geometry.Resource.allows_wildcard_loop.body,
    core.slice.iter.IteratorSliceIter.next_cons,bind_ok,parent,alloc.string.String.deref,
    alloc.string.String.as_str,test]
  cases b with
  | true => exact .inl ⟨hit.mp rfl,rfl⟩
  | false => exact .inr ⟨fun m => Bool.false_ne_true (hit.mpr m),rfl⟩

def WildcardVariables (r : Resource) (vs : List Str) : Ans Unit → Prop :=
  Pick (∀ v ∈ vs, ParentVariable r v) (Ok ()) (Refuse .InvalidWildcard)

private theorem wildcard_scan (r : Resource) (vs : List Str) :
    Gives Eq (descriptor.register.validate_wildcards_loop ⟨vs⟩ r) (WildcardVariables r vs) := by
  unfold WildcardVariables
  induction vs with
  | nil => rw [pick_true (by simp)]; exact ret rfl
  | cons v vs ih =>
    obtain ⟨b,test,spec⟩ := wildcard_known r v
    change Gives Eq (iterate (descriptor.register.validate_wildcards_loop.body r) (vs.length+1+1) ⟨v::vs⟩) _
    rw [iterate]
    simp only [descriptor.register.validate_wildcards_loop.body,core.slice.iter.IteratorSliceIter.next_cons,
      test,bind_ok,List.forall_mem_cons,← spec]
    cases b with
    | true => simp only [true_and];exact ih
    | false => rw [pick_false (by simp)];exact ret rfl

theorem wildcard_gives (r : Resource) (vs : Slice Str) :
    Gives Eq (descriptor.register.validate_wildcards r vs) (WildcardVariables r vs.val) :=
  wildcard_scan r vs.val

def MayWildcard (input : Message) (a : descriptor.Address) : Prop :=
  if a.binding.per_item then ∃ c ∈ input.fields.val, c.name = pb%"parent"
  else (a.operation = .Get ∨ a.operation = .List) ∧ a.binding.target ≠ .Root

theorem may_wildcard (input : Message) (a : descriptor.Address) :
    ∃ b, descriptor.register.takes_wildcards input a = .ok b ∧ (b = true ↔ MayWildcard input a) := by
  unfold descriptor.register.takes_wildcards MayWildcard
  cases a.binding.per_item with
  | false =>
    cases a.operation <;> cases a.binding.target <;>
      first | exact ⟨true,rfl,by simp⟩ | exact ⟨false,rfl,by simp⟩
  | true =>
    obtain ⟨c,run,spec⟩ := Lookup.named input (pb%"parent").bytes
    simp only [ite_true]
    refine ⟨core.option.Option.is_some c,?_,?_⟩
    · change (descriptor.schema.Message.named input (pb%"parent").bytes >>= _) = _
      rw [run]; rfl
    cases c with
    | none =>
      exact ⟨(by intro h; cases h),fun ⟨c,h,e⟩ =>
        (spec c h (congrArg (fun n : Str => n.bytes.val) e)).elim⟩
    | some c =>
      simp only [Scan.Lookup] at spec
      exact ⟨fun _ => ⟨c,spec.mem,NameParse.str_ext spec.1⟩,fun _ => rfl⟩

def WithVariables (a : descriptor.Address) (vs : Vec Str) : descriptor.Address :=
  { a with binding := { a.binding with wildcard_variables :=
    if a.binding.per_item then a.binding.wildcard_variables else vs } }

theorem strings_copy (vs : Slice Str) : alloc.vec.CloneVec.clone alloc.string.CloneString vs = .ok vs :=
  alloc.vec.CloneVec.clone_eq_self_iff.mpr fun _ _ => rfl

theorem binding_copy (b : descriptor.Binding) :
    descriptor.Binding.Insts.CoreCloneClone.clone b = .ok b := by
  have copy (t : descriptor.Target) : descriptor.Target.Insts.CoreCloneClone.clone t = .ok t := by
    cases t <;> rfl
  simp only [descriptor.Binding.Insts.CoreCloneClone.clone,copy,patterns_copy,strings_copy,bind_ok]
  rfl

#print axioms wildcard_gives
#print axioms may_wildcard
end AuthzProof.SchemaRules
