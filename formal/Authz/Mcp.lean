import Authz.Descriptor

/-! MCP 2026-07-28 tool-annotation hints (§3.3, TH-26).

An agent host maps a method's derived effect into MCP `ToolAnnotations` for
consent UI. Omitted hints default fail-safe in MCP: `readOnlyHint = false`,
`destructiveHint = true`, `idempotentHint = false`, `openWorldHint = true`.
Descriptors carry no idempotency or open-world evidence, so those two keep
their fail-safe defaults. The hints are untrusted server metadata, never
authorization: descriptor authenticity is TH-26's concern and the server
remains the sole enforcer. -/

namespace Authz

structure McpAnnotations where
  readOnlyHint : Bool
  destructiveHint : Bool
  idempotentHint : Bool
  openWorldHint : Bool
  deriving DecidableEq, Repr, Lean.FromJson, Lean.ToJson

/-- The annotation hints for one derived method effect. -/
def mcpToolAnnotations (effect : MethodEffect) : McpAnnotations :=
  let readOnly := effect == .readOnly
  { readOnlyHint := readOnly, destructiveHint := !readOnly && effect != .mutating,
    idempotentHint := false, openWorldHint := true }

end Authz
