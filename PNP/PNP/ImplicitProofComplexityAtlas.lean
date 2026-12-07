/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ImplicitEFAndQuantifiedGBridge

/-!
# Atlas of Implicit Proof Complexity

This module collects, in one statement (`krajicek_implicit_proofs_grand_atlas`), the results of
`PNP.ImplicitProofSystemsCore`, `PNP.ImplicitResExponentialSpeedup` and
`PNP.ImplicitEFAndQuantifiedGBridge`, which formalize Jan Krajíček's implicit proof systems
(*Implicit proofs*, *The Journal of Symbolic Logic* 69(2):387–397, 2004,
`doi:10.2178/jsl/1082418532`) in a layered model.

## The lattice

Writing `A ≤_p B` for "`B` `p`-simulates `A`" and `A <_p B` for "`A ≤_p B` and not `B ≤_p A`":

```
TreeRes <_p [TreeRes, EF] ≤_p [DAGRes, EF] ≤_p iEF
   ≤_p          ≥_p              ≥_p
DAGRes  <_p     EF        ≤_p    iEF          DAGRes <_p [DAGRes, EF],  DAGRes <_p iEF
ER = T₀ ≤_p T₁ = [DAGRes, ER] ≤_p T₂ ≤_p …    (every T_j strictly above DAGRes)
```

Here `EF` is Extended Frege measured by symbol size, `iEF` is the extension-header stand-in
`[ER, EF]` for Krajíček's `[EF, EF]` (see `PNP.ImplicitEFAndQuantifiedGBridge`), and all
separations are unconditional, witnessed by the pigeonhole CNFs `phpCNF n`: they have
polynomial-size implicit refutations (`iTreeRes_php_poly`) but require superpolynomial DAG
resolution refutations (`dagRes_php_superpoly_lower_bound`).

## What is not covered

The `V¹₂` correspondence for `iEF` and the simulation of the quantified propositional calculus
`G` by `iEF` (Krajíček 2004) are not formalized; the quantified-propositional part of the atlas is
the `Π₁` bridge `qbfRefutes_true_iff`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

namespace PNP.ImplicitProofs

open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ExtendedFregeTFNPWitnessing hiding Word
open PNP.BussFregePHP
open PNP.ExtendedResAndPR
open PNP.QuantifiedFregeG (qEval)

/-- **Grand atlas of implicit proof complexity.**
1. Unconditional soundness of `[P, Q]` for every local format `P` and every `CNFProofSystem` `Q`.
2. Monotonicity: `[P, Q₁] ≤_p [P, Q₂]` when `Q₁ ≤_p Q₂`, and tree-shaped `≤_p` DAG-shaped.
3. `TreeRes <_p [TreeRes, EF]` and `DAGRes <_p [DAGRes, EF]` (unconditional).
4. `[TreeRes, EF] ≤_p [DAGRes, EF] ≤_p iEF`, `EF ≤_p [TreeRes, EF]`, `EF ≤_p iEF`, and
   `DAGRes <_p iEF`.
5. Polynomial-size `[TreeRes, ER]`-refutations of `phpCNF n`.
6. The implicit tower over `ER` is increasing and each level is strictly above DAG resolution.
7. `Π₁` bridge: `∀x̄. ¬τ` is true iff `τ` is unsatisfiable. -/
theorem krajicek_implicit_proofs_grand_atlas :
    (∀ (P : LocalFormat) (Q : CNFProofSystem) (shape : Shape) {n : Nat} (τ : CNF n),
        ImplicitProof P Q shape τ → τ.Unsatisfiable) ∧
    (∀ (P : LocalFormat) (shape : Shape) (Q₁ Q₂ : CNFProofSystem), PSimulates Q₂ Q₁ →
        PSimulates (implicitSystem P Q₂ shape) (implicitSystem P Q₁ shape)) ∧
    (∀ (P : LocalFormat) (Q : CNFProofSystem),
        PSimulates (implicitSystem P Q .dag) (implicitSystem P Q .tree)) ∧
    (PSimulates (iTreeResSystem efSystem) treeResSystem ∧
        ¬ PSimulates treeResSystem (iTreeResSystem efSystem)) ∧
    (PSimulates (iResSystem efSystem) dagResSystem ∧
        ¬ PSimulates dagResSystem (iResSystem efSystem)) ∧
    PSimulates (iResSystem efSystem) (iTreeResSystem efSystem) ∧
    PSimulates iEFSystem (iResSystem efSystem) ∧
    PSimulates (iTreeResSystem efSystem) efSymbolSystem ∧
    PSimulates iEFSystem efSymbolSystem ∧
    (PSimulates iEFSystem dagResSystem ∧ ¬ PSimulates dagResSystem iEFSystem) ∧
    (∃ C K : Nat, ∀ n : Nat, ∃ π : (iTreeResSystem erSystem).Proof (phpCNF n),
        (iTreeResSystem erSystem).size π ≤ C * (n + 2) ^ K) ∧
    (∀ j : Nat, PSimulates (implicitTower erSystem (j + 1)) (implicitTower erSystem j) ∧
        PSimulates (implicitTower erSystem j) dagResSystem ∧
        ¬ PSimulates dagResSystem (implicitTower erSystem j)) ∧
    (∀ {n : Nat} (τ : CNF n) (ρ : Nat → Bool), qEval ρ (qbfRefutes τ) = true ↔ τ.Unsatisfiable) :=
  ⟨fun _ _ _ _ _ π => implicitProof_sound π,
    fun P shape _ _ h => implicit_mono_cert P shape h,
    fun P Q => implicit_tree_le_dag P Q,
    treeRes_strictly_p_dominated_by_iTreeRes,
    dagRes_strictly_p_dominated_by_iRes,
    iRes_ef_p_simulates_iTreeRes_ef,
    iER_p_simulates_iRes efSystem,
    iTreeRes_ef_p_simulates_ef,
    ef_p_simulates_in_iEF,
    dagRes_strictly_p_dominated_by_iEF,
    iTreeRes_php_poly,
    fun j => ⟨implicitTower_step j, implicitTower_strictly_above_dagRes j⟩,
    fun τ ρ => qbfRefutes_true_iff τ ρ⟩

/-- **Exponential compression for `PHP`:** for every `n`, the pigeonhole CNF `phpCNF n` over
`N = (n + 1) * n` variables has a tree-shaped implicit resolution refutation with `ER`
certificates that unfolds into `(N + 1) * 2 ^ N` locally correct resolution lines while its own
size is bounded by a fixed polynomial in `n`; every DAG resolution refutation of `phpCNF n` has
superpolynomial size. -/
theorem krajicek_php_exponential_compression :
    (∃ C K : Nat, ∀ n : Nat,
      ∃ ρ : ImplicitProof resFormat erSystem .tree (phpCNF n),
        ρ.k = (n + 1) * n ∧ ρ.L = (n + 1) * n ∧
        Fintype.card (Fin (ρ.L + 1) × (Fin ρ.k → Bool)) = ((n + 1) * n + 1) * 2 ^ ((n + 1) * n) ∧
        ρ.size ≤ 2 * ((n + 1) * n) + 1 +
          ((n + 1) * n + 1) * (4 * ((n + 1) * n) + (C * (n + 2) ^ K + 5 * (4 * (n + 2) ^ 3) + 1))) ∧
    (∀ K C : Nat, ∃ n : Nat, 2 ≤ n ∧ ∀ π : DAGResProof (phpCNF n), C * (n + 2) ^ K < π.size) :=
  ⟨php_implicit_exponential_unfolding, PNP.TreeCPCommunicationCore.dagRes_php_superpoly_lower_bound⟩

end PNP.ImplicitProofs
