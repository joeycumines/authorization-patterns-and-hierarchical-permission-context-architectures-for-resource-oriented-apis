module
public meta import Lean

/-! Reject opaque or axiomatic data dependencies while allowing separate
    propositional proofs of primitive side conditions. -/
public meta section
open Lean Meta
namespace AuthzProof

-- `autoParam P syntax` reduces to `P`. The second argument is the tactic's
-- syntax, not its result; check the actual proof at the call site.
private def dependencies (e : Expr) : Array Name :=
  (e.replace fun t =>
    if t.isAppOfArity ``autoParam 2 then some t.appFn!.appArg! else none).getUsedConstants

def inspectComputations (roots : Array Name) : MetaM Unit := do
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
    if let some impl := Compiler.getImplementedBy? env n then
      let m := match env.getModuleIdxFor? n with
        | some i => env.header.moduleNames[i.toNat]!
        | none => .anonymous
      if m == `Generated || (`AuthzProof).isPrefixOf m || (`Replay).isPrefixOf m then
        unless (`ctorIdx).isSuffixOf n do
          throwError "@[implemented_by {impl}] dependency {n} reached from {path.reverse}"
    if isExtern env n then
      let m := match env.getModuleIdxFor? n with
        | some i => env.header.moduleNames[i.toNat]!
        | none => .anonymous
      if m == `Generated || (`AuthzProof).isPrefixOf m || (`Replay).isPrefixOf m then
        throwError "@[extern] dependency {n} reached from {path.reverse}"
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

end AuthzProof
