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

private theorem file_space {s bytes t} (h : FileDecl s bytes (.Ok t)) :
    fileSpace t.files.val ≤ fileSpace s.files.val + bytes.val.length := by
  obtain ⟨r,parse,h⟩ := Then.ok h
  obtain ⟨f,header,h⟩ := Then.ok h
  obtain ⟨size,cost⟩ := parse_cost parse
  have fit : Fit r := Nat.le_trans cost size
  have options : allCost f.options.fields.val ≤ bytes.val.length := by
    cases header with
    | success _ _ _ _ _ _ _ opt =>
      have le := SchemaOptionsBound.record_merged_allCost_le (((merged_gives _ fit).iff _).mpr opt)
      exact Nat.le_trans le (Nat.le_trans (SchemaTotalBound.allBytes_le_allCost _) cost)
  suffices files : t.files.val = s.files.val ++ [f] by
    rw [files]
    simp [fileSpace,options]
  rcases h with ⟨_,bad⟩ | ⟨_,⟨_,headerOnly⟩ | ⟨_,h⟩⟩
  · cases bad
  · obtain ⟨_,_,_,eq,same⟩ := Then.ok headerOnly
    cases same; exact eq
  obtain ⟨_,_,h⟩ := Then.ok h
  obtain ⟨_,_,h⟩ := Then.ok h
  obtain ⟨_,types,h⟩ := Then.ok h
  obtain ⟨_,services,_,eq,same⟩ := Then.ok h
  cases same
  have lt : (alloc.vec.Vec.len s.files).val < s.files.val.length + 1 := by simp
  rw [((types_add lt types).then (services_add lt services)).1] at eq
  exact eq

theorem descriptor_file_space {bytes tags s} (decl : Declares bytes tags (.Ok s)) :
    fileSpace s.files.val ≤ 16777216 := by
  obtain ⟨set,parse,run⟩ := Then.ok decl
  obtain ⟨size,cost⟩ := parse_cost parse
  suffices aux : ∀ {xs t},
      Goes SetField (fun sc => Pick (Complete sc.files.val) (Ok sc) (Refuse .InvalidImport)) t xs (.Ok s) →
      fileSpace t.files.val + allCost xs ≤ 16777216 → fileSpace s.files.val ≤ 16777216 by
    exact aux run (by simpa [fileSpace] using Nat.le_trans cost size)
  intro xs
  induction xs with
  | nil =>
    intro t h small
    cases h with
    | nil stop =>
      rcases stop with ⟨_,same⟩ | ⟨_,bad⟩
      · cases same; simpa [SchemaTotalBound.allCost_nil] using small
      · cases bad
  | cons x xs ih =>
    intro t h small
    rw [allCost_cons] at small
    cases h with
    | on step tail =>
      refine ih tail ?_
      obtain ⟨n,v⟩ := x
      cases v with
      | Bytes payload =>
        rcases step with ⟨_,file⟩ | ⟨_,same⟩
        · have := file_space file; simp [fieldCost] at small; omega
        · cases same; omega
      | _ => cases step; omega

private theorem from_files {s v files out} (run : Goes (FileResource s) Ok v files (.Ok out)) :
    out.val.length ≤ v.val.length + fileSpace files := by
  induction files generalizing v with
  | nil => cases run with | nil eq => cases eq; simp [fileSpace]
  | cons f fs ih =>
    cases run with
    | on step tail =>
      obtain ⟨defs,read,offer⟩ := Then.ok step
      have count : defs.val.length ≤ allCost f.options.fields.val := by
        rcases read with ⟨_,kids⟩ | ⟨_,empty⟩
        · exact Nat.le_trans (kids_count kids) (SchemaTotalBound.allCostAt_le_allCost _ _)
        · cases empty; simp
      have := offers_length _ offer
      have := ih tail
      simp only [fileSpace,List.map_cons,List.sum_cons] at *
      omega

theorem available_bound {bytes tags raw} (decl : Declares bytes tags (.Ok raw))
    (package : Str) (lite : Bool) {own available}
    (size : own.val.length ≤ 2048 * 16777216)
    (run : AvailableResources {raw with extension_package := package, core_client := lite} own (.Ok available)) :
    available.val.length ≤ 2050 * 16777216 := by
  obtain ⟨v,fromMessages,fromFiles⟩ := Then.ok run
  have msgs := messages_length v fromMessages
  have files := from_files fromFiles
  have bound := descriptor_file_space decl
  have ⟨_,_,_,limit,used⟩ := SchemaTotalBound.declared_budget decl
  unfold SchemaTotalBound.schemaBudget at used
  dsimp only at msgs files
  omega

#print axioms available_bound
end AuthzProof.SchemaRules
