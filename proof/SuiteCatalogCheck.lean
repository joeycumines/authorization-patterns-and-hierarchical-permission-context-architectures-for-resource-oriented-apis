import Suite.Catalog

open Aeneas.Bounded authz
namespace Suite
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 1500000000
set_option pp.structureInstances false
set_option pp.deepTerms true
set_option pp.maxSteps 2000000

def fds : Slice Std.U8 := ⟨suiteDescriptors, by decide +kernel⟩
def catalog := descriptor.register.Catalog.interpret fds (t% "suite.v1.WidgetService")

/-- The answer without the two search trees over the names. Their layout is private to `Table`, so `answer` shows what they find. -/
def plain (c : descriptor.Catalog) : descriptor.Catalog :=
  { c with schema := { c.schema with
      file_names := { c.schema.file_names with nodes := ⟨[], by decide⟩ }
      symbols := { c.schema.symbols with nodes := ⟨[], by decide⟩ } } }

def lookups (t : descriptor.schema.table.Table) : List (Slice Std.U8) → Result (List (Option Nat))
  | [] => return []
  | x :: xs => do return ((← descriptor.schema.table.Table.find t x).map (·.val)) :: (← lookups t xs)

/-- The catalog, and the place at which it finds each file, each symbol, and a name that nothing declares. -/
def answer : Result (core.result.Result (descriptor.Catalog × List (Option Nat) × List (Option Nat)) descriptor.RegistrationError) := do
  match ← catalog with
  | .Ok c => return .Ok (plain c, ← lookups c.schema.file_names (schema.file_names.keys.val ++ [t%"suite".bytes]),
      ← lookups c.schema.symbols (schema.symbols.keys.val ++ [t%"suite.v1.Widge".bytes]))
  | .Err e => return .Err e

-- Includes the selected symbol, extension mapping, retained schema and every writer node.
kernel_reduction interpreted : answer = .ok (.Ok (expected, (List.range 13).map some ++ [none], (List.range 55).map some ++ [none]))

#print axioms interpreted
run_cmd Lean.Elab.Command.liftTermElabM (AuthzProof.inspectComputations #[``answer, ``expected])
#reduce (implicits := true) catalog
end Suite
