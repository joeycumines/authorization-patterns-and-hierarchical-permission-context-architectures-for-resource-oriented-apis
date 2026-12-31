module
public import AuthzProof.MethodAssembly

/-! A merged entry remains an actual declaration of some member, so its
    method string is valid UTF-8 and its options fit the descriptor bound.
    Count even repeated declarations when reserving room. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives

private theorem merge_sound {es e out} (step : MergeImport es e (.Ok out))
    (prior : ∀ x ∈ es.val, SoundEntry x) (new : SoundEntry e) :
    ∀ x ∈ out.val, SoundEntry x := by
  unfold MergeImport at step
  cases h : es.val.find? (fun x => decide (x.method = e.method)) <;> rw [h] at step
  · obtain ⟨_,eq,same⟩ := step
    cases same
    simp only [eq,List.mem_append,List.mem_singleton]
    exact fun x h => h.elim (prior x) (fun same => same.symm ▸ new)
  · obtain ⟨_,_,⟨_,same⟩ | ⟨_,bad⟩⟩ := Then.ok step
    · cases same; exact prior
    · cases bad

theorem roster_bound {s ms advisory readers required methods imports}
    (count : ms.val.length ≤ 16777216)
    (facts : MemberFacts s ms.val)
    (sizes : ∀ svc ∈ s.services.val, svc.methods.val.length ≤ 16777216)
    (run : MethodsOf s ms advisory readers (.Ok (required,methods,imports))) :
    methods.val.length ≤ 16777216 * 16777216 ∧
    imports.val.length ≤ 16777216 * 16777216 ∧
    ∀ e ∈ imports.val, SoundEntry e := by
  have known : ∀ m ∈ ms.val, ∃ svc, ServiceDeclares s svc (.Ok m.2.1) := by
    intro m mem; obtain ⟨_,svc,_,decl⟩ := facts m mem; exact ⟨svc,decl⟩
  refine ⟨?_,?_,?_⟩
  · have size := traversal_bound run (fun v => v.1.val.length) 16777216 methods.val.length
      (fun v stop => by cases stop; exact Nat.le_refl _) (fun m _ v w step => ?_)
    · simpa using Nat.le_trans size (Nat.add_le_add_left (Nat.mul_le_mul_right 16777216 count) 0)
    obtain ⟨svc,here,step⟩ := step
    obtain ⟨added,localMethods,step⟩ := Then.ok step
    obtain ⟨_,_,done⟩ := Then.ok step
    cases done
    obtain ⟨_,_,localMethods⟩ := localMethods
    obtain ⟨_,_,localMethods⟩ := Then.ok localMethods
    have lim := traversal_bound localMethods (fun v => v.val.length) 1 added.val.length
      (fun v eq => by cases eq;exact Nat.le_refl _) (fun _ _ _ _ st => Nat.le_of_eq (appended_length st))
    have few := sizes _ (List.mem_of_getElem? here)
    simp at lim ⊢;omega
  · have size := traversal_bound run (fun v => v.2.1.val.length) 16777216 imports.val.length
      (fun v stop => by cases stop; exact Nat.le_refl _) (fun m hm v w step => ?_)
    · simpa using Nat.le_trans size (Nat.add_le_add_left (Nat.mul_le_mul_right 16777216 count) 0)
    obtain ⟨_,_,step⟩ := step
    obtain ⟨_,_,step⟩ := Then.ok step
    obtain ⟨es,merged,done⟩ := Then.ok step
    cases done
    have lim := traversal_bound merged (fun v => v.val.length) 1 es.val.length
      (fun v eq => by cases eq;exact Nat.le_refl _) (fun _ _ _ _ st => merge_import_length st)
    obtain ⟨_,decl⟩ := known m hm
    have few := service_import_bound decl
    simp at lim ⊢;omega
  · have inv := Goes.through run (fun st => ∀ e ∈ st.2.1.val, SoundEntry e)
      (by simp) (fun m mem v w prior step => ?_)
    · obtain ⟨st,good,done⟩ := inv; cases done; exact good
    obtain ⟨_,_,step⟩ := step
    obtain ⟨_,_,step⟩ := Then.ok step
    obtain ⟨es,merged,done⟩ := Then.ok step
    cases done
    obtain ⟨_,decl⟩ := known m mem
    obtain ⟨_,ok,eq⟩ := Goes.through merged (fun es => ∀ e ∈ es.val, SoundEntry e) prior
      (fun e member _ _ inv step => merge_sound step inv (entry_sound decl e member))
    cases eq
    exact ok

#print axioms roster_bound
end AuthzProof.SchemaRules
