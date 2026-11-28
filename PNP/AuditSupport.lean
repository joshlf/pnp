import Lean

/-! Environment-based audit: checks every declaration defined in each selected
module, including generated definitions, private declarations and instances.
This is build tooling, not a mathematical theorem or an added axiom. -/

open Lean Elab Command

namespace PNP.Audit

def permitted : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

def checkModules (modulePrefix : Name) : CommandElabM Unit := do
  let env ← getEnv
  let mut count : Nat := 0
  let mut seen : Array Name := #[]
  for (name, _) in env.constants.toList do
    let owner := match env.getModuleIdxFor? name with
      | some i => env.header.moduleNames[i.toNat]!
      | none => env.header.mainModule
    if modulePrefix.isPrefixOf owner then
      count := count + 1
      let deps ← Lean.collectAxioms name
      for a in deps do
        if !permitted.contains a then
          throwError "Axiom audit rejected {name}: unexpected axiom {a}"
        if !seen.contains a then
          seen := seen.push a
  if count == 0 then
    throwError "Axiom audit found no declarations for {modulePrefix}"
  logInfo m!"AXIOM_AUDIT_OK declarations={count} allowed={seen}"

end PNP.Audit
