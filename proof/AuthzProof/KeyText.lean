module
public import AuthzProof.KeyPatterns
public import AuthzProof.CatalogMethodInputs

/-! §4.2. Every key of an accepted catalog is text with something in it, so any
    key the server lists can be sent and read back. -/

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives CatalogRegisterMethodsKeys
open Binder (Spoken catalog_method_inputs)

def SpokenKeys (keys : Keys) : Prop := ∀ k ∈ keys.val, Spoken k.permission.key

theorem contribution_spoken {keys p ps w} (old : SpokenKeys keys) (new : Spoken p.key) (h : Contributes keys p ps (.Ok w)) : SpokenKeys w := by
  obtain ⟨_,rel,view⟩ := h
  cases view
  intro k m
  cases rel with
  | pushOk _ _ eq =>
    rw [eq] at m
    rcases List.mem_append.mp m with m | m
    · exact old k m
    · cases List.mem_singleton.mp m; exact new
  | mergeOk i hi merged _ _ _ _ step eq =>
    rw [eq] at m
    rcases List.mem_or_eq_of_mem_set m with m | rfl
    · exact old k m
    · have kept := old _ (List.getElem_mem hi); exact kept

theorem collected_spoken {ms : Slice descriptor.Method} {out} (own : ∀ m ∈ ms.val, ∀ p ∈ ChecksOf m, Spoken p.key) (h : CollectedKeys ms (.Ok out)) : SpokenKeys out := by
  obtain ⟨_,good,same⟩ := Goes.through h SpokenKeys (by simp [SpokenKeys]) fun m hm v w old step => by
    obtain ⟨x,reqs,writer⟩ := Then.ok step
    have mid : SpokenKeys x := by
      obtain ⟨_,good,same⟩ := Goes.through reqs SpokenKeys old fun r hr _ _ old step => by
        obtain ⟨_,_,add⟩ := step
        exact contribution_spoken old (own m hm _ (List.mem_append_left _ (List.mem_map.mpr ⟨r,hr,rfl⟩))) add
      cases same; exact good
    unfold WriterKeys at writer
    cases wr : m.writer with
    | none => rw [wr] at writer; cases writer; exact mid
    | some w =>
      rw [wr] at writer
      obtain ⟨parents,_,walk⟩ := writer
      obtain ⟨_,good,same⟩ := Goes.through walk SpokenKeys mid fun g hg _ _ old step => by
        have new := own m hm g (List.mem_append_right _ (by rw [wr]; exact hg))
        obtain ⟨_,first,rest⟩ := Then.ok step
        have next := contribution_spoken old new first
        rcases rest with ⟨_,add⟩ | ⟨_,same⟩
        · exact contribution_spoken next new add
        · cases same; exact next
      cases same; exact good
  cases same; exact good

/-- **No descriptor the interpreter accepts has a key that is empty or not text.** -/
theorem catalog_spoken {bytes service tags advisory lite c}
    (h : CatalogMeaning MethodReaders bytes service tags advisory lite (.Ok c)) : SpokenKeys c.keys :=
  collected_spoken (fun m hm => (catalog_method_inputs h m hm).1.keys) (catalog_facts h).2.2.2.keys

#print axioms catalog_spoken
end AuthzProof.SchemaRules
