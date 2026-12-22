module
public import AuthzProof.BinderChecks
public import AuthzProof.RequestAddress

/-! Use the verified alias resolution rule for concrete binder checks.
    Diagnostic spelling and resolved names come from the same input value. -/

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.Binder
open Gives PlanAddress RequestAddress

abbrev AddressRead : NameRead := fun b text aliases => ResolvedName b text.bytes.val aliases

theorem address_real {b text aliases named} (read : AddressRead b text aliases named) : Real named.address := by
  unfold AddressRead ResolvedName at read
  split at read
  · exact PlanAddress.Located.real read.2
  obtain ⟨_, _, branch⟩ := read
  split at branch
  · rw [branch.2]
    trivial
  obtain ⟨_, _, _, routed⟩ := branch
  unfold Routed at routed
  split at routed
  · rw [routed]
    trivial
  split at routed
  · exact PlanAddress.Located.real routed
  · exact AddressBindingRanges.Candidate.real routed

theorem resolve (b : descriptor.Binding) (text : Str) (aliases : alias.Aliases)
    (utf8 : Utf8Valid text.bytes.val) (targets : PlanNames.Targets aliases)
    (room : b.wildcard_variables.val.length + 256 < UScalarTy.Usize.size) :
    Gives Eq (request.resolve_name b text aliases) (AddressRead b text aliases) := by
  obtain ⟨out, run, meaning, _⟩ := resolve_name_exact b text aliases utf8 targets room
  exact of_total ⟨out, run, meaning⟩ fun _ _ h k => ResolvedName.unique h k

theorem direct (m : request.Message) (readable : Readable m) (b : descriptor.Binding)
    (p : descriptor.Permission) (aliases : alias.Aliases)
    (path : ∀ t, PathOf b t → Utf8Valid t.bytes.val ∧ t.bytes.val.length + 1 < UScalarTy.Usize.size)
    (targets : PlanNames.Targets aliases)
    (room : b.wildcard_variables.val.length + 256 < UScalarTy.Usize.size) :
    Gives Eq (request.collect_permission m b p aliases) (DirectCheck AddressRead m b p aliases) := by
  refine collect_permission AddressRead m b p aliases (fun t ht => ?_) (fun _ _ text seen => ?_)
    (fun _ _ => address_real)
  · obtain ⟨utf8, fits⟩ := path t ht
    exact read_text m _ t readable.tree readable.tree.root readable.room utf8 fits
  · exact resolve b text aliases (path_text_input readable seen).1 targets room

#print axioms direct

end AuthzProof.Binder
