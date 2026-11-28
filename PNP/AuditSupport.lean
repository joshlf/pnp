import Lean

/-!
# Environment-Level Axiom Audit Helper (`PNP.AuditSupport`)

This module provides build-time Lean metaprogramming tooling (`checkModules`)
that inspects every constant in the current environment owned by modules under a
given namespace prefix—including compiler-generated definitions, private
declarations, and typeclass instances—and verifies that none depends on any
axiom outside Lean's standard three (`propext`, `Classical.choice`,
`Quot.sound`).

**Scope boundary:** This is a verification utility executed during build/audit
checks, not a mathematical theorem and not an added axiom.
-/

open Lean Elab Command

namespace PNP.Audit

/-- The exact set of kernel axioms permitted in audited modules: propositional
extensionality, classical choice, and quotient soundness. -/
def permitted : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

/-- Audits every constant in the current Lean environment whose owning module
name starts with `modulePrefix`. Collects transitive axiom dependencies via
`Lean.collectAxioms`, throws an elaboration error if any unexpected axiom
appears or if zero matching declarations are found, and otherwise logs the
checked declaration count and the subset of `permitted` axioms observed. -/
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
