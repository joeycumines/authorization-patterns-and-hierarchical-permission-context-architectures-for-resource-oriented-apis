module
public import AuthzProof.ImportRoster
public import AuthzProof.SchemaExtent

/-! The file options across all files share one descriptor budget. Multiplying
    the maximum file count by the maximum option count would lose that fact.
    It matters when checking every available type's writable fields. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives DescriptorSize
open SchemaTotalBound (allCost allCost_cons fieldCost)

def fileSpace (files : List descriptor.schema.File) :=
  (files.map fun f => allCost f.options.fields.val).sum

private theorem file_space {s bytes t k} (w : Wide s (bytes.val.length + 1 + k)) (h : FileDecl s bytes (.Ok t)) :
    fileSpace t.files.val ≤ fileSpace s.files.val + bytes.val.length := by
  obtain ⟨r,parse,h⟩ := Then.ok h
  obtain ⟨f,header,h⟩ := Then.ok h
  obtain ⟨size,cost⟩ := parse_cost parse
  have fit : Fit r := Nat.le_trans cost size
  have package := (header_fit fit header).1
  have split := parts r.fields.val
  have options : allCost f.options.fields.val ≤ bytes.val.length := by
    cases header with
    | success _ _ _ _ _ _ _ opt =>
      have le := SchemaOptionsBound.record_merged_allCost_le (((merged_gives _ fit).iff _).mpr opt)
      exact Nat.le_trans le (Nat.le_trans (SchemaTotalBound.allBytes_le_allCost _) cost)
  suffices files : t.files.val = s.files.val ++ [f] by
    rw [files]
    simp [fileSpace,options]
  rcases h with ⟨_,headerOnly⟩ | ⟨_,h⟩
  · obtain ⟨_,_,_,eq,same⟩ := Then.ok headerOnly
    cases same; exact eq
  obtain ⟨_,_,h⟩ := Then.ok h
  obtain ⟨_,_,h⟩ := Then.ok h
  obtain ⟨_,types,h⟩ := Then.ok h
  obtain ⟨_,services,_,eq,same⟩ := Then.ok h
  cases same
  have lt : (alloc.vec.Vec.len s.files).val < s.files.val.length + 1 := by simp
  rw [((types_add (k := 0) lt package fit (w.less (by omega)) types).then (services_add lt (by omega) fit services)).1] at eq
  exact eq

theorem descriptor_file_space {bytes tags s} (decl : Declares bytes tags (.Ok s)) :
    fileSpace s.files.val ≤ 16777216 := by
  obtain ⟨set,parse,run⟩ := Then.ok decl
  obtain ⟨size,cost⟩ := parse_cost parse
  suffices aux : ∀ {xs t},
      Goes SetField Settle t xs (.Ok s) → Reading xs t →
      fileSpace t.files.val + allCost xs ≤ 16777216 → fileSpace s.files.val ≤ 16777216 by
    exact aux run (reading_start (Nat.le_trans cost size)) (by simpa [fileSpace,blank] using Nat.le_trans cost size)
  intro xs
  induction xs with
  | nil =>
    intro t h _ small
    cases h with
    | nil stop =>
      obtain ⟨_,_,_,rfl⟩ := settle_ok stop
      simpa [SchemaTotalBound.allCost_nil] using small
  | cons x xs ih =>
    intro t h reads small
    rw [allCost_cons] at small
    cases h with
    | on step tail =>
      refine ih tail (reads.keep step) ?_
      obtain ⟨n,v⟩ := x
      cases v with
      | Bytes payload =>
        rcases step with ⟨_,file⟩ | ⟨_,same⟩
        · have room := reads.wide
          rw [allCost_cons] at room
          have := file_space (k := allCost xs) (room.less (by simp [fieldCost]; omega)) file
          simp [fieldCost] at small; omega
        · cases same; omega
      | _ => cases step; omega

private theorem from_files {s a files w} (run : Goes (FileResource s) Ok a files (.Ok w)) :
    w.resources.val.length ≤ a.resources.val.length + fileSpace files := by
  induction files generalizing a with
  | nil => cases run with | nil eq => cases eq; simp [fileSpace]
  | cons f fs ih =>
    cases run with
    | on step tail =>
      obtain ⟨defs,read,offer⟩ := Then.ok step
      have count : defs.val.length ≤ allCost f.options.fields.val := by
        rcases read with ⟨_,kids⟩ | ⟨_,empty⟩
        · exact Nat.le_trans (kids_count kids) (SchemaTotalBound.allCostAt_le_allCost _ _)
        · cases empty; simp
      have := (offers_grown offer).resources
      have := ih tail
      simp only [fileSpace,List.map_cons,List.sum_cons] at *
      omega

theorem gathered_bound {bytes tags raw} (decl : Declares bytes tags (.Ok raw))
    (package : Str) (lite : Bool) (a : descriptor.extensions.Annotators) {own w}
    (size : own.val.length ≤ 2048 * 16777216)
    (run : Gathers {raw with extension_package := package, core_client := lite, annotators := a} own (.Ok w)) :
    w.resources.val.length ≤ 2050 * 16777216 := by
  obtain ⟨v,fromMessages,fromFiles⟩ := Then.ok run
  have msgs := (messages_grown fromMessages).resources
  have files := from_files fromFiles
  have bound := descriptor_file_space decl
  have ⟨_,_,_,limit,used⟩ := SchemaTotalBound.declared_budget decl
  unfold SchemaTotalBound.schemaBudget at used
  dsimp only [OwnTypes] at msgs files
  omega

#print axioms gathered_bound
end AuthzProof.SchemaRules
