module
public import AuthzProof.CatalogFacts

/-! §4.2. Every pattern of an accepted catalog's keys came from a declared one, so it
    looks like one, and is no longer than a name can be. -/

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives CatalogRegisterMethodsKeys

def RegularKeys (keys : Keys) : Prop := ∀ k ∈ keys.val, ∀ p ∈ k.patterns.val, Regular p

private theorem one_regular {v : Vec Pattern} {p xs w} (old : ∀ p ∈ v.val, Regular p) (new : Regular p) (h : MergeOneSpec v p xs (.ok (.Ok (),w))) :
    ∀ p ∈ w.val, Regular p := by
  induction xs with
  | nil =>
    rcases h with ⟨_,same,eq⟩ | ⟨bad,_⟩
    · cases same
      intro q m
      rw [eq] at m
      rcases List.mem_append.mp m with m | m
      · exact old q m
      · cases List.mem_singleton.mp m; exact new
    · cases bad
  | cons x xs ih =>
    rcases h with ⟨_,⟨_,bad⟩ | ⟨_,same⟩⟩ | ⟨_,rest⟩
    · cases bad
    · cases same; exact old
    · exact ih rest

private theorem merge_regular {v : Vec Pattern} {xs w} (old : ∀ p ∈ v.val, Regular p) (new : ∀ p ∈ xs, Regular p) (h : MergePatternsRel v xs (.ok (.Ok (),w))) : ∀ p ∈ w.val, Regular p := by
  induction xs generalizing v with
  | nil => cases h; exact old
  | cons x xs ih =>
    cases h with
    | pushOk step tail => exact ih (one_regular old (new x List.mem_cons_self) step) (fun q m => new q (List.mem_cons_of_mem _ m)) tail

theorem contribution_regular {keys p ps w} (old : RegularKeys keys) (new : ∀ q ∈ ps.val, Regular q) (h : Contributes keys p ps (.Ok w)) : RegularKeys w := by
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
    · exact merge_regular (old _ (List.getElem_mem hi)) new step

private theorem targets_regular {b ps} (small : SmallBinding b) (h : Targets b ps) : ∀ p ∈ ps.val, Regular p := by
  unfold Targets at h
  split at h
  · exact parents_regular h (by simp) small.2
  · subst h; exact small.2

/-- Every pattern of an accepted catalog's keys looks like a declared one. -/
theorem collected_regular {ms : Slice descriptor.Method} {out} (small : ∀ m ∈ ms.val, SmallMethod m) (h : CollectedKeys ms (.Ok out)) : RegularKeys out := by
  obtain ⟨_,good,same⟩ := Goes.through h RegularKeys (by simp [RegularKeys]) fun m hm v w old step => by
    obtain ⟨x,reqs,writer⟩ := Then.ok step
    have mid : RegularKeys x := by
      obtain ⟨_,good,same⟩ := Goes.through reqs RegularKeys old fun r hr _ _ old step => by
        obtain ⟨_,targets,add⟩ := step
        exact contribution_regular old (targets_regular ((small m hm).2.1 r hr) targets) add
      cases same; exact good
    unfold WriterKeys at writer
    cases wr : m.writer with
    | none => rw [wr] at writer; cases writer; exact mid
    | some w =>
      rw [wr] at writer
      obtain ⟨parents,par,walk⟩ := writer
      have own := ((small m hm).2.2.1 w wr).1.2
      obtain ⟨_,good,same⟩ := Goes.through walk RegularKeys mid fun g _ _ _ old step => by
        obtain ⟨_,first,rest⟩ := Then.ok step
        have next := contribution_regular old own first
        rcases rest with ⟨_,add⟩ | ⟨_,same⟩
        · exact contribution_regular next (parents_regular par (by simp) own) add
        · cases same; exact next
      cases same; exact good
  cases same; exact good

theorem CatalogFacts.regular {c} (facts : CatalogFacts c) : RegularKeys c.keys := collected_regular facts.methods facts.keys

#print axioms CatalogFacts.regular
end AuthzProof.SchemaRules
