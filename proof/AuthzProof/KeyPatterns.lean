module
public import AuthzProof.CatalogFacts

/-! §4.2. Every pattern of an accepted catalog's keys came from a declared one,
    so none is longer than a name can be. -/

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives CatalogRegisterMethodsKeys

def Brief (ps : List Pattern) : Prop := ∀ p ∈ ps, p.atoms.val.length ≤ 256
def BriefKeys (keys : Keys) : Prop := ∀ k ∈ keys.val, Brief k.patterns.val

private theorem one_brief {v : Vec Pattern} {p xs w} (old : Brief v.val) (new : p.atoms.val.length ≤ 256) (h : MergeOneSpec v p xs (.ok (.Ok (),w))) :
    Brief w.val := by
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

private theorem merge_brief {v : Vec Pattern} {xs w} (old : Brief v.val) (new : Brief xs) (h : MergePatternsRel v xs (.ok (.Ok (),w))) : Brief w.val := by
  induction xs generalizing v with
  | nil => cases h; exact old
  | cons x xs ih =>
    cases h with
    | pushOk step tail => exact ih (one_brief old (new x List.mem_cons_self) step) (fun q m => new q (List.mem_cons_of_mem _ m)) tail

theorem contribution_brief {keys p ps w} (old : BriefKeys keys) (new : Brief ps.val) (h : Contributes keys p ps (.Ok w)) : BriefKeys w := by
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
    · exact merge_brief (old _ (List.getElem_mem hi)) new step

private theorem targets_brief {b ps} (small : SmallBinding b) (h : Targets b ps) : Brief ps.val := by
  unfold Targets at h
  split at h
  · exact parents_brief h (by simp) small.brief
  · subst h; exact small.brief

/-- No key of an accepted catalog has a pattern of more than 256 segments. -/
theorem collected_brief {ms : Slice descriptor.Method} {out} (small : ∀ m ∈ ms.val, SmallMethod m) (h : CollectedKeys ms (.Ok out)) : BriefKeys out := by
  obtain ⟨_,good,same⟩ := Goes.through h BriefKeys (by simp [BriefKeys]) fun m hm v w old step => by
    obtain ⟨x,reqs,writer⟩ := Then.ok step
    have mid : BriefKeys x := by
      obtain ⟨_,good,same⟩ := Goes.through reqs BriefKeys old fun r hr _ _ old step => by
        obtain ⟨_,targets,add⟩ := step
        exact contribution_brief old (targets_brief ((small m hm).2.1 r hr) targets) add
      cases same; exact good
    unfold WriterKeys at writer
    cases wr : m.writer with
    | none => rw [wr] at writer; cases writer; exact mid
    | some w =>
      rw [wr] at writer
      obtain ⟨parents,par,walk⟩ := writer
      have own := ((small m hm).2.2.1 w wr).1.brief
      obtain ⟨_,good,same⟩ := Goes.through walk BriefKeys mid fun g _ _ _ old step => by
        obtain ⟨_,first,rest⟩ := Then.ok step
        have next := contribution_brief old own first
        rcases rest with ⟨_,add⟩ | ⟨_,same⟩
        · exact contribution_brief next (parents_brief par (by simp) own) add
        · cases same; exact next
      cases same; exact good
  cases same; exact good

theorem CatalogFacts.brief {c} (facts : CatalogFacts c) : BriefKeys c.keys := collected_brief facts.methods facts.keys

#print axioms CatalogFacts.brief
end AuthzProof.SchemaRules
