import Lake
open Lake DSL

package authzProof

require aeneas from "../toolchain/aeneas/backends/lean"

@[default_target] lean_lib Generated where
  srcDir := ".lake/translation"

@[default_target] lean_lib AuthzProof

-- Fixture data only. Run the expensive closed checks in separate Lean processes.
lean_lib Suite

-- Replays traces of the Rust crate on its translation. It imports no proofs.
lean_lib ReplayBridge where
  roots := #[`Replay.Codec, `Replay.Derive, `Replay.Table]

lean_exe replay where
  root := `Replay
