module
public import AuthzProof.CatalogFacts
public import AuthzProof.Proposition

/-! §§3.1, 4.2. The roster may contain several requirements for one
    operation. Collecting those occurrences never creates two meanings
    for the same key, including when adding writer guards at two sites. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives

def Unambiguous (ks : Keys) :=
  ∀ k ∈ ks.val, ∀ l ∈ ks.val, l.permission.key = k.permission.key → l.permission = k.permission

theorem unique_contribution {keys p ps out} (prior : Unambiguous keys)
    (h : Contributes keys p ps (.Ok out)) : Unambiguous out := by
  obtain ⟨_,rel,view⟩ := h
  cases view
  cases rel with
  | pushOk _ fresh eq =>
    have newKey : ∀ k ∈ keys.val, k.permission.key ≠ p.key := by
      intro k mem
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mem
      exact fresh i hi
    intro k hk l hl same
    rw [eq,List.mem_append,List.mem_singleton] at hk hl
    rcases hk with old | rfl <;> rcases hl with other | rfl
    · exact prior k old l other same
    · exact (newKey k old same.symm).elim
    · exact (newKey l other same).elim
    · rfl
  | mergeOk i hi _ _ _ _ _ _ eq =>
    have was : ∀ k ∈ out.val, ∃ old ∈ keys.val, k.permission = old.permission := by
      intro k hk
      rw [eq] at hk
      rcases List.mem_or_eq_of_mem_set hk with old | rfl
      · exact ⟨k,old,rfl⟩
      exact ⟨_,List.getElem_mem hi,rfl⟩
    intro k hk l hl same
    obtain ⟨a,ha,x⟩ := was k hk
    obtain ⟨b,hb,y⟩ := was l hl
    rw [x,y] at same ⊢
    exact prior a ha b hb same

theorem one_meaning {c} (facts : CatalogFacts c) {k} (mem : k ∈ c.keys.val) :
    Proposition.OneMeaning c k := by
  suffices h : Unambiguous c.keys from ⟨mem,h k mem⟩
  refine Goes.keeps (fun _ v => Unambiguous v) (fun m _ v w prior step => ?_)
    (by simp [Unambiguous]) facts.keys
  obtain ⟨mid,reqs,writer⟩ := Then.ok step
  have ok : Unambiguous mid := Goes.keeps (fun _ v => Unambiguous v)
    (fun _ _ _ _ prev h => by obtain ⟨_,_,add⟩ := h;exact unique_contribution prev add) prior reqs
  unfold WriterKeys at writer
  cases heq : m.writer <;> rw [heq] at writer
  case none => cases writer;exact ok
  obtain ⟨_,_,guards⟩ := writer
  refine Goes.keeps (fun _ v => Unambiguous v) (fun _ _ _ _ prev h => ?_) ok guards
  obtain ⟨_,add,⟨_,again⟩ | ⟨_,done⟩⟩ := Then.ok h
  · exact unique_contribution (unique_contribution prev add) again
  cases done;exact unique_contribution prev add

#print axioms one_meaning
end AuthzProof.SchemaRules
