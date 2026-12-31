module
public import AuthzProof.Install
public import AuthzProof.GatewayHeaders

/-! §3.7 and §4.3. A client sends back the version it was given. The gateway
    refuses a value that two joined headers could have made, so an issued
    version must never look like one. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.Etag

theorem issued_passes_gateway {c : descriptor.Catalog} (facts : SchemaRules.CatalogFacts c)
    (fits : Resident c) :
    ∃ out, server.etag.descriptor_etag c = .ok out ∧
      request.gateway.valid_header_value out.bytes = .ok true := by
  obtain ⟨out,_,run,rfl,only⟩ := exact_tag facts fits
  obtain ⟨b,check,iff⟩ := Transcoding.header_value out.bytes
  refine ⟨out,run,check.trans (congrArg _ (iff.mpr fun x mem => ?_))⟩
  have := ((only out).mpr rfl).ascii x mem
  unfold Transcoding.HeaderChar; omega

#print axioms issued_passes_gateway
end AuthzProof.Etag
