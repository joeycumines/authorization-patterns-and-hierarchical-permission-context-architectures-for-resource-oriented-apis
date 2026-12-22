module
public import Generated
public meta import Lean.Elab.Tactic

/-! Spelling a byte sequence in a law or a closed input. No application
    computation is performed by this macro. -/
public meta section
open Aeneas.Bounded Lean

macro:max "pb%" text:str : term => do
  let bytes := text.getString.toUTF8.data.map fun b => Syntax.mkNumLit (toString b.toNat)
  `(Str.ofBytes [$bytes,*])
