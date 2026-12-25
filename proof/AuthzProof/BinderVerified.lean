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

private theorem routed_real {b aliases r a} (h : Routed b aliases r a) : Real a := by
  unfold Routed at h
  split at h
  · rw [h]
    trivial
  split at h
  · exact PlanAddress.Located.real h
  · exact AddressBindingRanges.Candidate.real h

private theorem routed_gone {b aliases r a ps} (h : Routed b aliases r a) (none_ : a = .Missing ps) : ¬ r.missing.val = [] := by
  unfold Routed at h
  split at h
  · exact nomatch h.symm.trans none_
  split at h
  · exact (PlanAddress.Located.present h ps none_).elim
  · assumption

theorem address_real {b text aliases named} (read : AddressRead b text aliases named) : Honest named := by
  unfold AddressRead ResolvedName at read
  split at read
  · exact ⟨PlanAddress.Located.real read.2.2.2, by simp [read.2.1], fun ps h => (PlanAddress.Located.present read.2.2.2 ps h).elim⟩
  obtain ⟨_, _, branch⟩ := read
  split at branch
  · exact ⟨by rw [branch.2.2.2]; trivial, by simp [branch.2.1], fun ps h => nomatch branch.2.2.2.symm.trans h⟩
  obtain ⟨r, _, settled⟩ := branch
  unfold Settles at settled
  split at settled
  · exact ⟨routed_real settled.2.2.2, by simp [settled.1], fun ps h => by simp [settled.2.2.1, routed_gone settled.2.2.2 h]⟩
  obtain ⟨absent, candidate, _, rest⟩ := settled
  have real := AddressBindingRanges.Candidate.real candidate
  split at rest
  · obtain ⟨found, located, rest⟩ := rest
    split at rest
    · exact ⟨rest.1 ▸ real, by simp [rest.2.1], fun _ _ => rest.2.2⟩
    · exact ⟨rest.1 ▸ PlanAddress.Located.real located, fun a h => Option.some.inj (rest.2.1.symm.trans h) ▸ real,
        fun ps h => (PlanAddress.Located.present located ps (rest.1.symm.trans h)).elim⟩
  · exact ⟨rest.1 ▸ real, by simp [rest.2.1], fun _ _ => rest.2.2⟩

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
