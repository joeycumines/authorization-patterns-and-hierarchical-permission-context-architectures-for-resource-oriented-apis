module
meta import Lean
import all Generated
import all AuthzProof
import all AuthzProof.Alias
import all AuthzProof.FreshnessLaws
import all AuthzProof.ContextLaws
import all AuthzProof.ArchetypeSummary
import all AuthzProof.FieldGuards
import all AuthzProof.Reduction
import all AuthzProof.Varint
import all AuthzProof.Fixed
import all AuthzProof.Field
import all AuthzProof.Frame
import all AuthzProof.Json
import all AuthzProof.ProtoJson
import all AuthzProof.Binary
import all AuthzProof.Guards
import all AuthzProof.RequestBind
import all AuthzProof.Segments
import all AuthzProof.Laws
import all AuthzProof.Utf8
import all AuthzProof.NameBytes
import all AuthzProof.NameParse
import all AuthzProof.Pattern
import all AuthzProof.Region
import all AuthzProof.Evidence
import all AuthzProof.Decision
import all AuthzProof.Preview
import all AuthzProof.Hierarchy
import all AuthzProof.Prefix
import all AuthzProof.Policy
import all AuthzProof.Scan
import all AuthzProof.Lookup
import all AuthzProof.Record
import all AuthzProof.Symbol
import all AuthzProof.Service
import all AuthzProof.Time
import all AuthzProof.Text
import all AuthzProof.Selectors
import all AuthzProof.Selection
import all AuthzProof.Expansion
import all AuthzProof.Proposition
import all AuthzProof.Assignments
import all AuthzProof.Ceiling
import all AuthzProof.Registration
import all AuthzProof.Storage
import all AuthzProof.Construction
import all AuthzProof.Composition
import all AuthzProof.Collect
import all AuthzProof.Authoring
import all AuthzProof.Roles
import all AuthzProof.RoleDiff
import all AuthzProof.Evolution
import all AuthzProof.Admission
import all AuthzProof.Resolver
import all AuthzProof.StoreLaws
import all AuthzProof.ClientLaws
import all AuthzProof.ServerLaws
import all AuthzProof.Primitives

/-!
This command inspects declarations, never evaluates a Rust call. Check types
and proofs for extra axioms, then walk the data dependencies separately: an
opaque theorem proving an arithmetic side condition is not an executable
primitive. Use `import all` to include private auxiliaries in the review.
-/
open Lean Meta Elab Command
set_option maxHeartbeats 10000000

private def moduleOf (env : Environment) (n : Name) : Name := Id.run do
  let some i := env.getModuleIdxFor? n | return .anonymous
  return env.header.moduleNames[i.toNat]!

private def foundation (n : Name) : Bool :=
  [``propext, ``Quot.sound, ``Classical.choice].contains n

-- `autoParam P syntax` reduces to `P`. The second argument is the tactic's
-- syntax, not its result; check the actual proof at the call site.
private def dependencies (e : Expr) : Array Name :=
  (e.replace fun t =>
    if t.isAppOfArity ``autoParam 2 then some t.appFn!.appArg! else none).getUsedConstants

private def inspect (roots : Array Name) : MetaM Unit := do
  let env ← getEnv
  let mut work := roots.map fun root => (root, ([] : List Name))
  let mut seen : NameSet := {}
  let mut blocked : NameSet := {}
  let mut models : NameSet := {}
  while let some (n, path) := work.back? do
    work := work.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some d := env.find? n | throwError "missing declaration {n}"
    if d.isUnsafe then throwError "unsafe dependency {n} reached from {path.reverse}"
    if ← isProp d.type then continue
    if (`Aeneas.Bounded).isPrefixOf n && !n.isInternal then
      models := models.insert n
    let deps ← match d with
      | .defnInfo v => pure (dependencies v.value ++ dependencies v.type)
      | .axiomInfo _ | .opaqueInfo _ =>
        logInfo m!"{n} reached from {path.reverse}"
        blocked := blocked.insert n
        pure #[]
      | .thmInfo _ => throwError "non-propositional theorem {n}"
      | _ => pure (dependencies d.type)
    work := work ++ deps.map fun dep => (dep, n :: path)
  logInfo m!"{roots.size} computational roots, {seen.size} dependencies (including roots), \
    {models.size} bounded model declarations"
  unless blocked.isEmpty do
    throwError "opaque or axiomatic computation dependencies: {blocked.toList}"

run_cmd do
  let env ← getEnv
  let mut roots : Array Name := #[]
  let mut theorems : Nat := 0
  let mut inspected : Nat := 0
  for (n, d) in env.constants do
    let m := moduleOf env n
    unless m == `Generated || (`AuthzProof).isPrefixOf m do continue
    for a in ← collectAxioms n do
      unless foundation a do throwError "unexpected axiom {a} in {n}"
    inspected := inspected + 1
    -- Lean also creates an unsafe VM replacement for each `ctorIdx`.
    -- It is not a kernel definition. Reject any reference to it above.
    if m == `Generated && d.isDefinition then
      if d.isUnsafe then
        unless (`ctorIdx._impl).isSuffixOf n do throwError "unexpected unsafe root {n}"
      else roots := roots.push n
    if (`AuthzProof).isPrefixOf m && d.isTheorem then theorems := theorems + 1
  unless roots.size > 0 && theorems > 0 do
    throwError "empty verification closure: {roots.size} roots, {theorems} laws, {inspected} declarations"
  logInfo m!"{inspected} declarations including {theorems} proof theorems"
  liftTermElabM (inspect roots)
