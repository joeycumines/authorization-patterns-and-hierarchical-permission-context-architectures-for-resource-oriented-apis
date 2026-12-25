module
public import AuthzProof.CatalogEtagNested
public import AuthzProof.GatewayHeaders

/-! §3.7 and §4.3. A client sends back the ETag it was given. The gateway
    refuses a value that two joined headers could have made, so an issued
    ETag must never look like one. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.Etag

theorem issued_passes_gateway {c : descriptor.Catalog} (facts : SchemaRules.CatalogFacts c)
    (fits : Resident c) :
    ∃ out, server.etag.descriptor_etag c = .ok out ∧
      request.gateway.valid_header_value out.bytes = .ok true := by
  obtain ⟨out,run,eq,_⟩ := quoted c (writer_indices facts fits) (StorageCost.fits fits)
  obtain ⟨b,check,iff⟩ := Transcoding.header_value out.bytes
  refine ⟨out,run,check.trans (congrArg _ (iff.mpr fun x mem => ?_))⟩
  rw [eq,CatalogExtraLaws.etagSpec] at mem
  have := CatalogExtraLaws.escapeBytes_one_value _ x mem
  exact ⟨by omega,by omega,by omega,this.2⟩

#print axioms issued_passes_gateway
end AuthzProof.Etag
