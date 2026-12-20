module
public meta import Lean.Elab.Command

/-! A closed computation, reduced by the kernel itself.

`theorem t : f x = y := rfl` first unifies both sides in the elaborator, which runs out of recursion
depth long before the kernel does. This command hands the kernel the same proof, `Eq.refl (f x)`,
without that step. The kernel alone decides whether `f x` reduces to `y`; nothing is assumed and no
compiled code runs. -/

public meta section
open Lean Elab Command Term Meta

namespace AuthzProof

/-- `kernel_reduction name : f x = y` adds the theorem `name` if the kernel reduces `f x` to `y`. -/
elab "kernel_reduction " name:ident " : " claim:term : command => do
  let space ← getCurrNamespace
  liftTermElabM do
    let claim ← elabTermEnsuringType claim (mkSort .zero)
    synthesizeSyntheticMVarsNoPostponing
    let claim ← instantiateMVars claim
    let some (_, computed, _) := claim.eq? | throwErrorAt name "not an equation"
    if claim.hasMVar || claim.hasFVar then throwErrorAt name "not a closed equation"
    addDecl (.thmDecl { name := space ++ name.getId, levelParams := [], type := claim, value := ← mkEqRefl computed })

end AuthzProof
