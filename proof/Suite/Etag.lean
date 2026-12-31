import Suite

/-! The tag of the API in tests/fixtures/suite.proto: the quoted SHA-256 digest
    of its canonical form (§3.8), in lowercase hexadecimal. The digest was taken
    with another implementation of SHA-256, from the bytes that the laws in
    `AuthzProof.Canonical` spell for the catalog in `Suite.Catalog`. -/
open Aeneas.Bounded authz
namespace Suite

def expectedTag : Str := t%"\"f9d18ad17810bda0b145dd7a024ee017e60fa77fc50ed8ca92a672ecbb75a2a1\""

end Suite
