import Suite
import AuthzProof.KernelReduction

/-! Larger inputs for the generated `json.parse`: long containers, which exercise its stack hardest. Each size is
    one kernel reduction, checked for the number of nodes it finds, and the command fails if one does not reduce.
    The kernel work printed beside it is information, not a condition: inputs are bounded, so what matters is
    that they reduce, not how the cost grows. These sizes are below the parser's limits and say nothing about
    inputs at them. Run with `gmake proof.sizes`. -/

open Aeneas.Bounded authz
open Lean Elab Command Term Meta
namespace Sizes
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 1500000000

/-- `n` copies of `item`, separated by commas, between `left` and `right`. -/
def container (left right item : String) (n : Nat) : List UInt8 :=
  (left ++ ",".intercalate (List.replicate n item) ++ right).toUTF8.toList

def bytes (text : List UInt8) : MetaM Expr :=
  let byte := mkApp (mkConst ``UScalar.wrap) (mkConst ``UScalarTy.U8)
  mkListLit (mkConst ``Std.U8) (text.map fun b => mkApp byte (mkNatLit b.toNat))

/-- Parsing succeeds and finds this many nodes. -/
def Finds (input : List Std.U8) (few : input.length < UScalarTy.Usize.size) (nodes : Nat) : Bool :=
  match json.parse ⟨input, few⟩ false with
  | .ok (.Ok doc) => doc.nodes.val.length == nodes
  | _ => false

def work (name : Name) (text : List UInt8) (nodes : Nat) : TermElabM Nat := do
  let input ← bytes text
  let bound ← mkAppM ``LT.lt #[← mkAppM ``List.length #[input], mkApp (mkConst ``UScalarTy.size) (mkConst ``UScalarTy.Usize)]
  let few := mkApp3 (mkConst ``of_decide_eq_true) bound (← synthInstance (mkApp (mkConst ``Decidable) bound))
    (← mkEqRefl (mkConst ``Bool.true))
  let claim ← mkEq (mkApp3 (mkConst ``Finds) input few (mkNatLit nodes)) (mkConst ``Bool.true)
  let start ← IO.getNumHeartbeats
  addDecl (.thmDecl { name, levelParams := [], type := claim, value := ← mkEqRefl (mkConst ``Bool.true) })
  return (← IO.getNumHeartbeats) - start

elab "reduces " title:str left:str right:str item:str each:num sizes:num* : command => liftTermElabM do
  for size in sizes do
    let n := size.getNat
    let cost ← work (`Sizes ++ .mkSimple s!"{title.getString} {n}") (container left.getString right.getString item.getString n) (1 + each.getNat * n)
    logInfo m!"{title.getString}, {n} items: {cost / 1000} thousand heartbeats"

reduces "JSON array of numbers" "[" "]" "0" 1 500 1000 2000 4000
reduces "JSON array of objects" "[" "]" "{\"a\":0}" 2 250 500 1000 2000
end Sizes
