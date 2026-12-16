module
public import AuthzProof.Pattern

/-! Shared symbolic-alias resolution (§3.4). `valid_canonical` accepts
    exactly the service root or an interpreted local resource; malformed
    resolved names fail closed in projection, server enforcement and client
    advice. Concrete reductions exercise find, find_text and the validator. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.Alias
open AuthzProof.Hierarchy

theorem valid_canonical_iff (catalog : descriptor.Catalog) (name1 : name.Name) :
    ∃ b, alias.valid_canonical catalog name1 = .ok b ∧
      (b = true ↔ name1.segments.val = [] ∨ IsResource catalog name1) := by
  by_cases root : name1.segments.val = []
  · refine ⟨true, ?_, by simp [root]⟩
    simp [alias.valid_canonical, nameIsRoot, root]
  · obtain ⟨b, exec, meaning⟩ := catalog_is_resource catalog name1
    refine ⟨b, ?_, by simp [root, meaning]⟩
    simp [alias.valid_canonical, nameIsRoot, root, exec]

section Closed

private def txt (bytes : List Nat) (fits : bytes.length < UScalarTy.Usize.size := by decide)
    (byteRange : ∀ x ∈ bytes, x < 256 := by decide) : name.Text :=
  (Str.ofBytes bytes fits byteRange).bytes

private def rootName : name.Name :=
  ⟨⟨[], by decide⟩⟩

private def rawName : name.Name :=
  ⟨⟨[txt [97]], by decide⟩⟩

private def emptyCatalog : descriptor.Catalog :=
  ⟨none, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩,
    ⟨⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩⟩⟩

private def firstAlias : alias.Alias :=
  ⟨rootName, none, false, false⟩

private def malformedAlias : alias.Alias :=
  ⟨rawName, some rawName, true, true⟩

private theorem valid_canonical_root_reduce :
    alias.valid_canonical emptyCatalog rootName = .ok true := rfl

private theorem valid_canonical_nonresource_reduce :
    alias.valid_canonical emptyCatalog rawName = .ok false := rfl

private theorem find_reduce :
    alias.find ⟨[firstAlias, malformedAlias], by decide⟩ rootName =
      .ok (some firstAlias) := rfl

private theorem find_text_malformed_reduce :
    alias.find_text ⟨[firstAlias], by decide⟩ ⟨[⟨128, by decide⟩], by decide⟩ = .ok none := rfl

private theorem valid_for_catalog_malformed_reduce :
    alias.valid_for_catalog emptyCatalog ⟨[malformedAlias], by decide⟩ = .ok false := rfl

private theorem valid_for_catalog_unresolved_reduce :
    alias.valid_for_catalog emptyCatalog ⟨[firstAlias], by decide⟩ = .ok true := rfl

#reduce alias.find ⟨[firstAlias, malformedAlias], by decide⟩ rootName
#reduce alias.valid_for_catalog emptyCatalog ⟨[malformedAlias], by decide⟩

#print axioms valid_canonical_iff
#print axioms valid_canonical_root_reduce
#print axioms valid_canonical_nonresource_reduce
#print axioms find_reduce
#print axioms find_text_malformed_reduce
#print axioms valid_for_catalog_malformed_reduce
#print axioms valid_for_catalog_unresolved_reduce
end Closed

end AuthzProof.Alias
