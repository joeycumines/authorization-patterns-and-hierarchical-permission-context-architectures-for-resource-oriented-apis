import Lake
open Lake DSL

package authzProof

require aeneas from "../toolchain/aeneas/backends/lean"

@[default_target] lean_lib Generated where
  srcDir := ".lake/translation"

@[default_target] lean_lib AuthzProof

-- Fixture data only. Run the expensive closed checks in separate Lean processes.
lean_lib Suite
