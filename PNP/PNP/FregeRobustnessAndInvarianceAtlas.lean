/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PNP.GeneralFregeSystemsAndBasesCore
import PNP.BasisFormulaBalancing
import PNP.ReckhowBasisIndependenceTheorem
import PNP.BalancedTreeFregeDivConq
import PNP.BonetBussTreeFregeAndDeductionSim
import PNP.LeastNumberPrincipleSeparations
import PNP.RegularVsDAGResolution
import PNP.TreeCPVsDAGCP
import PNP.TreeResXorAndAtlas
import PNP.BussFregePHPPolyProof
import PNP.ExtendedAndSubstitutionFregeEquiv
import PNP.ExtendedResEquivEF
import PNP.OptimalProofSystems
import PNP.PigeonholeTreeResolution

/-!
# Frege Robustness, Proof-Geometry Equivalence, and Cook–Reckhow Invariance Atlas

This module synthesizes the robustness and invariance theory of propositional Frege systems across
bases, schematic rule sets, proof geometries, and neighboring proof-complexity tiers:

1. **Universal Frege Basis and Rule-Set Invariance (Reckhow 1976):**
   - Arbitrary sound, implicationally complete Frege systems `(B₁, R₁)` and `(B₂, R₂)` over
     arbitrary finite functionally complete Boolean bases `B₁, B₂` polynomially simulate one another
     (`reckhow_all_complete_frege_systems_p_equiv`), including canonical extracted operators
     `extractBasisOps` and the four concrete universal bases `{¬, ∧, ∨}`, `{¬, →}`, `{NAND}`, and
     `{⊕, ∧, ⊤}`.
   - Over a single fixed basis `B`, changing the finite schematic rule set yields linear `O(L)`
     line simulation for DAG proofs and linear `O(S)` symbol simulation for trees and
     bounded-fanout DAGs (`fixedBasis_ruleSet_p_simulates`).
   - By contrast, naive homomorphic translation of nested XOR chains into the De Morgan basis
     incurs a `2^n` formula-size blowup (`naive_homomorphic_translation_exp_blowup`), establishing
     that Spira-balanced translation (`PNP.BasisFormulaBalancing`) is structurally essential.

2. **Proof-Geometry Robustness (`Tree-Frege ≡_p DAG-Frege ≡_p Deduction-Frege`,
   Bonet–Buss 1993/1994, Krajíček 1994):**
   - Every `S`-symbol `DAG-Frege` proof over an arbitrary complete `(B, R, ops)` compiles into a
     balanced `Tree-Frege` proof of simultaneous `O(log S)` proof depth, `O(log S)` formula depth,
     and polynomial symbol size (`dagToBalancedLogDepthTree_exists`).
   - Fitch-style nested hypothetical-box `Deduction-Frege` compiles into flat `DAG-Frege` in
     `O(L · log k)` lines (hence `O(L · k)` and `O(L²)` lines) and polynomial symbol size
     (`deductionToDAG_bounds`).
   - Consequently, across all complete bases `(B₁, R₁, ops₁)` and `(B₂, R₂, ops₂)`, all three proof
     geometries (`Tree-Frege`, `DAG-Frege`, `Deduction-Frege`) are pairwise `p`-equivalent
     (`all_frege_geometries_and_bases_p_equiv`).

3. **Tree-vs-DAG Proof-Complexity Phase-Transition Atlas:**
   - Contrasts the complete arbitrary-basis Frege collapse (`Tree-Frege ≡_p DAG-Frege ≡_p
     Deduction-Frege`) against the exponential tree-vs-DAG separations below Frege:
     `TreeRes ⊊_p RegularRes ⊊_p DAGRes` (via `lnpCNF`, `gtCNF`, and `ajpuGtCNF`),
     `TreeCP ⊊_p DAG-CP`, `TreeCP ⋈_p DAGRes`, `TreeRes(⊕) ⊊_p DAG-Res(⊕)`, and
     `TreeRes, AC⁰-Frege ⊊_p Frege` on `phpCNF`.

4. **Extended/Substitution Frege Upper Tier and Cook–Reckhow Invariance:**
   - Unifies the upper tier `EF ≡_p SF ≡_p SF₀₁ ≡_p CF ≡_p ER` with universal polynomial-boundedness
     invariance for Frege (`frege_polyBounded_universal_invariance`), universal `unSatWord`
     soundness (`frege_systems_sound_unSatWord`), and the Cook–Reckhow / Krajíček–Pudlák
     characterizations (`NP = coNP` iff a polynomially bounded proof system exists, and optimal /
     `p`-optimal proof systems imply `CoNP_Q4_Model`), demonstrating that the existence of
     super-polynomial Frege lower bounds is a canonical, basis- and geometry-independent problem.

## Primary References
- R. A. Reckhow, *On the Lengths of Proofs in the Propositional Calculus*, PhD Thesis / Tech.
  Report 87, University of Toronto, 1976.
- S. A. Cook and R. A. Reckhow, *The relative efficiency of propositional proof systems*,
  J. Symbolic Logic 44(1):36–50, 1979.
- M. L. Bonet and S. R. Buss, *The deduction rule and linear and near-linear proof simulations*,
  J. Symbolic Logic 58(2):688–709, 1993.
- M. L. Bonet and S. R. Buss, *Size-depth tradeoffs for Boolean formulae*,
  Inf. Process. Lett. 49(3):151–156, 1994.
- J. Krajíček, *Lower bounds to the size of constant-depth propositional proofs*,
  J. Symbolic Logic 59(1):73–86, 1994.
-/

namespace PNP.FregeRobustnessAtlas

open PNP.GeneralFregeRobustness
open PNP.BasisFormulaBalancing
open PNP.ReckhowBasisIndependence
open PNP.BalancedTreeFregeDivConq
open PNP.BonetBussTreeFregeAndDeduction
open PNP.PigeonholeTreeResolution (CNF)
open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem)
open PNP.BussFregePHP (PSimulates cnfSize)

/-! ## Section 1: Universal Polynomial-Boundedness Invariance and `unSatWord` Soundness -/

section UniversalInvariance

/-- A `CNFProofSystem` `S` is **polynomially bounded** if there exist constants `C, K` such that
every unsatisfiable `n`-variable CNF `cnf` has an `S`-proof of size at most
`C * (cnfSize cnf + n + 2) ^ K`. -/
def CNFPolyBounded (S : CNFProofSystem) : Prop :=
  ∃ C K : Nat, ∀ {n : Nat} (cnf : CNF n), cnf.Unsatisfiable →
    ∃ π : S.Proof cnf, S.size π ≤ C * (cnfSize cnf + n + 2) ^ K

/-- Transitivity of polynomial simulation (`PSimulates`) on `CNFProofSystem`s. -/
theorem pSimulates_trans {S₁ S₂ S₃ : CNFProofSystem}
    (h12 : PSimulates S₁ S₂) (h23 : PSimulates S₂ S₃) : PSimulates S₁ S₃ := by
  obtain ⟨c1, k1, f1⟩ := h12
  obtain ⟨c2, k2, f2⟩ := h23
  refine ⟨c1 * (c2 + 1) ^ k1, (k2 + 1) * k1, fun {n cnf} π => ?_⟩
  obtain ⟨π2, h2⟩ := f2 π
  obtain ⟨π1, h1⟩ := f1 π2
  refine ⟨π1, Nat.le_trans h1 ?_⟩
  let Z := S₃.size π + cnfSize cnf + n + 2
  have hZ1 : 1 ≤ Z := by dsimp only [Z]; omega
  have hZp1 : Z ^ k2 ≤ Z ^ (k2 + 1) := Nat.pow_le_pow_right hZ1 (Nat.le_succ _)
  have hZ1p : Z ≤ Z ^ (k2 + 1) := by
    calc Z = Z ^ 1 := (Nat.pow_one Z).symm
      _ ≤ Z ^ (k2 + 1) := Nat.pow_le_pow_right hZ1 (Nat.succ_pos _)
  have hsum : S₂.size π2 + cnfSize cnf + n + 2 ≤ (c2 + 1) * Z ^ (k2 + 1) := by
    have h2' : S₂.size π2 ≤ c2 * Z ^ (k2 + 1) := Nat.le_trans h2 (Nat.mul_le_mul_left c2 hZp1)
    have hrest : cnfSize cnf + n + 2 ≤ Z ^ (k2 + 1) :=
      Nat.le_trans (by dsimp only [Z]; omega) hZ1p
    rw [Nat.add_mul, Nat.one_mul]; clear * - h2' hrest; omega
  have hpow := Nat.pow_le_pow_left hsum k1
  rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
  exact Nat.le_trans (Nat.mul_le_mul_left c1 hpow) (le_of_eq (Nat.mul_assoc c1 _ _).symm)

/-- Symmetry of polynomial equivalence (`CNFPEquiv`). -/
theorem cnfPEquiv_symm {S₁ S₂ : CNFProofSystem} (h : CNFPEquiv S₁ S₂) : CNFPEquiv S₂ S₁ :=
  ⟨h.2, h.1⟩

/-- Transitivity of polynomial equivalence (`CNFPEquiv`). -/
theorem cnfPEquiv_trans {S₁ S₂ S₃ : CNFProofSystem}
    (h12 : CNFPEquiv S₁ S₂) (h23 : CNFPEquiv S₂ S₃) : CNFPEquiv S₁ S₃ :=
  ⟨pSimulates_trans h12.1 h23.1, pSimulates_trans h23.2 h12.2⟩

/-- Polynomial simulation preserves `CNFPolyBounded`: if `S₁` `p`-simulates `S₂` and `S₂` is
polynomially bounded, then `S₁` is polynomially bounded. -/
theorem pSimulates_preserves_cnfPolyBounded {S₁ S₂ : CNFProofSystem}
    (hsim : PSimulates S₁ S₂) (h2 : CNFPolyBounded S₂) : CNFPolyBounded S₁ := by
  obtain ⟨c1, k1, f1⟩ := hsim
  obtain ⟨c2, k2, f2⟩ := h2
  refine ⟨c1 * (c2 + 1) ^ k1, (k2 + 1) * k1, fun {n} cnf hunsat => ?_⟩
  obtain ⟨π2, hπ2⟩ := f2 cnf hunsat
  obtain ⟨π1, hπ1⟩ := f1 π2
  refine ⟨π1, Nat.le_trans hπ1 ?_⟩
  let Z := cnfSize cnf + n + 2
  have hZ1 : 1 ≤ Z := by dsimp only [Z]; omega
  have hZp1 : Z ^ k2 ≤ Z ^ (k2 + 1) := Nat.pow_le_pow_right hZ1 (Nat.le_succ _)
  have hZ1p : Z ≤ Z ^ (k2 + 1) := by
    calc Z = Z ^ 1 := (Nat.pow_one Z).symm
      _ ≤ Z ^ (k2 + 1) := Nat.pow_le_pow_right hZ1 (Nat.succ_pos _)
  have hsum : S₂.size π2 + cnfSize cnf + n + 2 ≤ (c2 + 1) * Z ^ (k2 + 1) := by
    have h2' : S₂.size π2 ≤ c2 * Z ^ (k2 + 1) := Nat.le_trans hπ2 (Nat.mul_le_mul_left c2 hZp1)
    have hrest : cnfSize cnf + n + 2 ≤ Z ^ (k2 + 1) := hZ1p
    rw [Nat.add_mul, Nat.one_mul]; clear * - h2' hrest; omega
  have hpow := Nat.pow_le_pow_left hsum k1
  rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
  exact Nat.le_trans (Nat.mul_le_mul_left c1 hpow) (le_of_eq (Nat.mul_assoc c1 _ _).symm)

/-- Polynomial equivalence preserves `CNFPolyBounded` in both directions. -/
theorem cnfPEquiv_preserves_cnfPolyBounded {S₁ S₂ : CNFProofSystem}
    (heq : CNFPEquiv S₁ S₂) : CNFPolyBounded S₁ ↔ CNFPolyBounded S₂ :=
  ⟨pSimulates_preserves_cnfPolyBounded heq.2, pSimulates_preserves_cnfPolyBounded heq.1⟩

/-- **Cross-Basis and Cross-Geometry Frege Equivalence (`all_frege_geometries_and_bases_p_equiv`):**
For ANY two complete Frege systems `(B₁, R₁, ops₁)` and `(B₂, R₂, ops₂)`, every pair chosen from
`{Tree-Frege, DAG-Frege, Deduction-Frege}` across the two systems is polynomially equivalent. -/
theorem all_frege_geometries_and_bases_p_equiv
    {B₁ B₂ : ConnectiveSig} {R₁ : List (FregeRule B₁)} {R₂ : List (FregeRule B₂)}
    (sys₁ : FregeSystem B₁ R₁) (ops₁ : BasisOps B₁)
    (sys₂ : FregeSystem B₂ R₂) (ops₂ : BasisOps B₂) :
    CNFPEquiv (fregeCNFSystem sys₁ ops₁) (fregeCNFSystem sys₂ ops₂) ∧
    CNFPEquiv (treeFregeCNFSystem sys₁ ops₁) (fregeCNFSystem sys₂ ops₂) ∧
    CNFPEquiv (deductionFregeCNFSystem sys₁ ops₁) (fregeCNFSystem sys₂ ops₂) ∧
    CNFPEquiv (treeFregeCNFSystem sys₁ ops₁) (treeFregeCNFSystem sys₂ ops₂) ∧
    CNFPEquiv (deductionFregeCNFSystem sys₁ ops₁) (deductionFregeCNFSystem sys₂ ops₂) ∧
    CNFPEquiv (treeFregeCNFSystem sys₁ ops₁) (deductionFregeCNFSystem sys₂ ops₂) := by
  have hDD : CNFPEquiv (fregeCNFSystem sys₁ ops₁) (fregeCNFSystem sys₂ ops₂) :=
    reckhow_all_complete_frege_systems_p_equiv.1 sys₁ ops₁ sys₂ ops₂
  have hT1 : CNFPEquiv (treeFregeCNFSystem sys₁ ops₁) (fregeCNFSystem sys₁ ops₁) :=
    treeFrege_p_equiv_dagFrege sys₁ ops₁
  have hT2 : CNFPEquiv (treeFregeCNFSystem sys₂ ops₂) (fregeCNFSystem sys₂ ops₂) :=
    treeFrege_p_equiv_dagFrege sys₂ ops₂
  have hDed1 : CNFPEquiv (deductionFregeCNFSystem sys₁ ops₁) (fregeCNFSystem sys₁ ops₁) :=
    deductionFrege_p_equiv_frege sys₁ ops₁
  have hDed2 : CNFPEquiv (deductionFregeCNFSystem sys₂ ops₂) (fregeCNFSystem sys₂ ops₂) :=
    deductionFrege_p_equiv_frege sys₂ ops₂
  have hT1D2 := cnfPEquiv_trans hT1 hDD
  have hDed1D2 := cnfPEquiv_trans hDed1 hDD
  exact ⟨hDD, hT1D2, hDed1D2, cnfPEquiv_trans hT1D2 (cnfPEquiv_symm hT2),
    cnfPEquiv_trans hDed1D2 (cnfPEquiv_symm hDed2),
    cnfPEquiv_trans hT1D2 (cnfPEquiv_symm hDed2)⟩

/-- **Universal Polynomial-Boundedness and Super-Polynomial Lower-Bound Invariance for Frege
(`frege_polyBounded_universal_invariance`):**
Across ALL finite functionally complete Boolean bases `B₁, B₂`, sound implicationally complete rule
sets `R₁, R₂`, derived operators `ops₁, ops₂`, and all three proof geometries (`DAG-Frege`,
`Tree-Frege`, `Deduction-Frege`), polynomial boundedness—and equivalently the existence of
super-polynomial lower bounds—is invariant. -/
theorem frege_polyBounded_universal_invariance
    {B₁ B₂ : ConnectiveSig} {R₁ : List (FregeRule B₁)} {R₂ : List (FregeRule B₂)}
    (sys₁ : FregeSystem B₁ R₁) (ops₁ : BasisOps B₁)
    (sys₂ : FregeSystem B₂ R₂) (ops₂ : BasisOps B₂) :
    (CNFPolyBounded (fregeCNFSystem sys₁ ops₁) ↔
      CNFPolyBounded (fregeCNFSystem sys₂ ops₂)) ∧
    (CNFPolyBounded (treeFregeCNFSystem sys₁ ops₁) ↔
      CNFPolyBounded (fregeCNFSystem sys₂ ops₂)) ∧
    (CNFPolyBounded (deductionFregeCNFSystem sys₁ ops₁) ↔
      CNFPolyBounded (fregeCNFSystem sys₂ ops₂)) ∧
    (CNFPolyBounded (treeFregeCNFSystem sys₁ ops₁) ↔
      CNFPolyBounded (deductionFregeCNFSystem sys₂ ops₂)) ∧
    (¬ CNFPolyBounded (fregeCNFSystem sys₁ ops₁) ↔
      ¬ CNFPolyBounded (fregeCNFSystem sys₂ ops₂)) := by
  have h := all_frege_geometries_and_bases_p_equiv sys₁ ops₁ sys₂ ops₂
  have hDD := cnfPEquiv_preserves_cnfPolyBounded h.1
  exact ⟨hDD,
    cnfPEquiv_preserves_cnfPolyBounded h.2.1,
    cnfPEquiv_preserves_cnfPolyBounded h.2.2.1,
    cnfPEquiv_preserves_cnfPolyBounded h.2.2.2.2.2,
    not_congr hDD⟩

/-- **Universal `unSatWord` Soundness of Arbitrary-Basis Frege Geometries
(`frege_systems_sound_unSatWord`):**
Every `DAG-Frege`, `Tree-Frege`, or `Deduction-Frege` refutation of `cnf : CNF n` over ANY complete
Frege system `(B, R, ops)` certifies membership of `CNF.toFormula cnf` in the canonical
Cook–Reckhow coNP-complete language `OptimalProofSystems.unSatWord`. -/
theorem frege_systems_sound_unSatWord
    {B : ConnectiveSig} {R : List (FregeRule B)}
    (sys : FregeSystem B R) (ops : BasisOps B) {n : Nat} (cnf : CNF n) :
    ((fregeCNFSystem sys ops).Proof cnf →
      OptimalProofSystems.unSatWord (SATCertificate.encodeFormula (CNF.toFormula cnf)) = true) ∧
    ((treeFregeCNFSystem sys ops).Proof cnf →
      OptimalProofSystems.unSatWord (SATCertificate.encodeFormula (CNF.toFormula cnf)) = true) ∧
    ((deductionFregeCNFSystem sys ops).Proof cnf →
      OptimalProofSystems.unSatWord (SATCertificate.encodeFormula (CNF.toFormula cnf)) = true) :=
  ⟨fun π => (PigeonholeTreeResolution.CNF.unsat_iff_unSatWord cnf).mp
      ((fregeCNFSystem sys ops).sound π),
   fun π => (PigeonholeTreeResolution.CNF.unsat_iff_unSatWord cnf).mp
      ((treeFregeCNFSystem sys ops).sound π),
   fun π => (PigeonholeTreeResolution.CNF.unsat_iff_unSatWord cnf).mp
      ((deductionFregeCNFSystem sys ops).sound π)⟩

end UniversalInvariance

/-! ## Section 2: Headline Synthesis Theorems and Grand Atlas -/

section GrandAtlas

/-- **Pillar 1 — Universal Frege Robustness Synthesis (`frege_universal_robustness_synthesis`):**
Combines Reckhow's basis/rule-set invariance across arbitrary complete `(B, R)` and the four
concrete universal bases, fixed-basis linear/near-linear rule simulation, the naive XOR-to-De-Morgan
`2^n` counterexample, simultaneous `O(log S)` proof- and formula-depth balanced `Tree-Frege`
compilation, `O(L · log k)` / `O(L · k)` / `O(L²)` Deduction elimination, and full cross-basis,
cross-geometry `Tree-Frege ≡_p DAG-Frege ≡_p Deduction-Frege` equivalence. -/
theorem frege_universal_robustness_synthesis :
    -- (1) Reckhow's universal basis & rule-set equivalence (arbitrary, extracted ops, 4 bases)
    ((∀ {B₁ B₂ : ConnectiveSig} {R₁ : List (FregeRule B₁)} {R₂ : List (FregeRule B₂)}
          (sys₁ : FregeSystem B₁ R₁) (ops₁ : BasisOps B₁)
          (sys₂ : FregeSystem B₂ R₂) (ops₂ : BasisOps B₂),
        CNFPEquiv (fregeCNFSystem sys₁ ops₁) (fregeCNFSystem sys₂ ops₂)) ∧
      (∀ {B₁ B₂ : ConnectiveSig} {R₁ : List (FregeRule B₁)} {R₂ : List (FregeRule B₂)}
          (sys₁ : FregeSystem B₁ R₁) (sys₂ : FregeSystem B₂ R₂),
        CNFPEquiv
          (fregeCNFSystem sys₁ (extractBasisOps sys₁.funcComplete))
          (fregeCNFSystem sys₂ (extractBasisOps sys₂.funcComplete))) ∧
      (CNFPEquiv (fregeCNFSystem deMorganFregeSystem deMorganOps)
          (fregeCNFSystem implicationNegFregeSystem implicationNegOps) ∧
       CNFPEquiv (fregeCNFSystem implicationNegFregeSystem implicationNegOps)
          (fregeCNFSystem nandFregeSystem nandOps) ∧
       CNFPEquiv (fregeCNFSystem nandFregeSystem nandOps)
          (fregeCNFSystem xorAndOneFregeSystem xorAndOneOps) ∧
       CNFPEquiv (fregeCNFSystem deMorganFregeSystem deMorganOps)
          (fregeCNFSystem xorAndOneFregeSystem xorAndOneOps))) ∧
    -- (2) Fixed-basis rule-set p-equivalence with linear O(L) lines
    (∀ {B : ConnectiveSig} {R₁ R₂ : List (FregeRule B)},
        FregeSystem B R₁ → FregeSystem B R₂ →
      (∃ cLines cSym : Nat, 1 ≤ cLines ∧ 1 ≤ cSym ∧
        ∀ {Γ : List (BasisForm B)} {φ : BasisForm B} (d : DAGFregeDeriv B R₁ Γ φ),
          ∃ d' : DAGFregeDeriv B R₂ Γ φ,
            d'.dagLines ≤ cLines * d.dagLines ∧
            d'.dagSymbolSize ≤ cSym * (1 + maxRulePrems R₁ * d.dagLines) * d.dagSymbolSize) ∧
      (∃ cLines cSym : Nat, 1 ≤ cLines ∧ 1 ≤ cSym ∧
        ∀ {Γ : List (BasisForm B)} {φ : BasisForm B} (d : DAGFregeDeriv B R₂ Γ φ),
          ∃ d' : DAGFregeDeriv B R₁ Γ φ,
            d'.dagLines ≤ cLines * d.dagLines ∧
            d'.dagSymbolSize ≤ cSym * (1 + maxRulePrems R₂ * d.dagLines) * d.dagSymbolSize)) ∧
    -- (3) Naive homomorphic XOR-to-De-Morgan exponential 2^n blowup counterexample
    (∀ (g : BasisForm deMorganBasis),
        g.Computes 2 (fun a => xor (a 0) (a 1)) → ∀ n : Nat,
      (xorChain n).formSize = 2 * n + 1 ∧ 2 ^ n ≤ (homXorToDeMorgan g n).formSize) ∧
    -- (4) Simultaneous O(log S) proof-depth and O(log S) formula-depth balanced Tree-Frege
    (∀ {B : ConnectiveSig} {R : List (FregeRule B)},
        FregeSystem B R → ∀ (ops : BasisOps B),
      ∃ C_d D_d C_f D_f C_s E_s : Nat,
        ∀ {φ : BasisForm B} (d : DAGFregeProof B R φ),
          ∃ t : TreeFregeProof B R (spiraBasisTranslate ops φ),
            t.treeProofDepth ≤ C_d * Nat.log2 (d.dagSymbolSize + 1) + D_d ∧
            t.treeMaxFormulaDepth ≤ C_f * Nat.log2 (d.dagSymbolSize + 1) + D_f ∧
            t.treeSymbolSize ≤ C_s * (d.dagSymbolSize + 1) ^ E_s) ∧
    -- (5) Bonet–Buss O(L log k) / O(L k) / O(L²) line & poly-symbol Deduction elimination
    (∀ {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
        (kk : KalmarKernel B R ops) (hsound : ruleSetSound R)
        {Γ : List (BasisForm B)} {φ : BasisForm B} (d : DeductionFregeDeriv B R ops Γ φ),
      let out := deductionToDAG kk hsound d
      out.dagLines ≤ dedLineConst kk hsound * (d.dedLines + 1) * (Nat.log2 d.dedMaxBoxDepth + 1) ∧
      out.dagLines ≤ dedLineConst kk hsound * (d.dedLines + 1) * (d.dedMaxBoxDepth + 1) ∧
      out.dagLines ≤ dedLineConst kk hsound * (d.dedLines + 1) ^ 2 ∧
      out.dagSymbolSize ≤ dedSymConst kk hsound * (d.dedSymbolSize + 1) ^ dedSymExp ops) ∧
    -- (6) Three-way geometry equivalence across ALL complete bases and rule sets
    (∀ {B₁ B₂ : ConnectiveSig} {R₁ : List (FregeRule B₁)} {R₂ : List (FregeRule B₂)}
        (sys₁ : FregeSystem B₁ R₁) (ops₁ : BasisOps B₁)
        (sys₂ : FregeSystem B₂ R₂) (ops₂ : BasisOps B₂),
      CNFPEquiv (fregeCNFSystem sys₁ ops₁) (fregeCNFSystem sys₂ ops₂) ∧
      CNFPEquiv (treeFregeCNFSystem sys₁ ops₁) (fregeCNFSystem sys₂ ops₂) ∧
      CNFPEquiv (deductionFregeCNFSystem sys₁ ops₁) (fregeCNFSystem sys₂ ops₂) ∧
      CNFPEquiv (treeFregeCNFSystem sys₁ ops₁) (treeFregeCNFSystem sys₂ ops₂) ∧
      CNFPEquiv (deductionFregeCNFSystem sys₁ ops₁) (deductionFregeCNFSystem sys₂ ops₂) ∧
      CNFPEquiv (treeFregeCNFSystem sys₁ ops₁) (deductionFregeCNFSystem sys₂ ops₂)) :=
  ⟨reckhow_all_complete_frege_systems_p_equiv,
   fun hsys₁ hsys₂ => fixedBasis_ruleSet_p_equiv hsys₁ hsys₂,
   fun g hg n => naive_homomorphic_translation_exp_blowup g hg n,
   fun sys ops => dagToBalancedLogDepthTree_exists sys ops,
   fun {_ _ _} kk hsound {_ _} d => deductionToDAG_bounds kk hsound d,
   fun sys₁ ops₁ sys₂ ops₂ => all_frege_geometries_and_bases_p_equiv sys₁ ops₁ sys₂ ops₂⟩

/-- **Pillar 2 — Tree-vs-DAG Proof-Complexity Phase-Transition Atlas
(`tree_vs_dag_proof_complexity_phase_transition_atlas`):**
Contrasts the universal arbitrary-basis collapse `Tree-Frege ≡_p DAG-Frege ≡_p Deduction-Frege`
against the unconditional exponential separations below Frege:
1. `TreeRes ⊊_p RegularRes` on `lnpCNF` and `gtCNF`, and `RegularRes ⊊_p DAGRes` on `ajpuGtCNF`;
2. `TreeCP ⊊_p DAG-CP` and `TreeCP ⋈_p DAGRes`;
3. `TreeRes(⊕) ⊊_p DAG-Res(⊕)` (and `TreeRes(⊕) ≰_p DAGRes`);
4. `TreeRes ⊊_p Frege` and `AC⁰-Frege ⊊_p Frege` via Buss's polynomial Frege `phpCNF` refutations. -/
theorem tree_vs_dag_proof_complexity_phase_transition_atlas :
    -- (1) Universal arbitrary-basis Frege collapse
    (∀ {B : ConnectiveSig} {R : List (FregeRule B)}
        (sys : FregeSystem B R) (ops : BasisOps B),
      CNFPEquiv (treeFregeCNFSystem sys ops) (fregeCNFSystem sys ops) ∧
      CNFPEquiv (deductionFregeCNFSystem sys ops) (fregeCNFSystem sys ops) ∧
      CNFPEquiv (treeFregeCNFSystem sys ops) (deductionFregeCNFSystem sys ops)) ∧
    -- (2) TreeRes ⊊_p RegularRes on LNP_n
    ((∀ {n : Nat} {cnf : CNF n} (t : PigeonholeTreeResolution.TreeResProof cnf),
        ∃ π : RegularResAndROBP.RegularResProof cnf, π.size ≤ 2 * t.tree.size) ∧
      (∀ c k : Nat, ∃ n : Nat, 2 ≤ n ∧
        (LeastNumberPrincipleSeparations.lnpCNF n).Unsatisfiable ∧
        OptimalProofSystems.unSatWord
          (SATCertificate.encodeFormula (LeastNumberPrincipleSeparations.lnpFormula n)) = true ∧
        (∃ π : RegularResAndROBP.RegularResProof
            (LeastNumberPrincipleSeparations.lnpCNF n), π.size ≤ 3 * n ^ 3 + 3 * n) ∧
        (∃ δ : DAGResolutionWidthSize.DAGResProof
            (LeastNumberPrincipleSeparations.lnpCNF n), δ.size ≤ 3 * n ^ 3 + 3 * n) ∧
        (∀ t : PigeonholeTreeResolution.TreeResProof
            (LeastNumberPrincipleSeparations.lnpCNF n),
          c * (3 * n ^ 3 + 3 * n + 1) ^ k < t.tree.size))) ∧
    -- (3) Resolution hierarchy (GT_n, AJPU GT'_n), TreeCP vs DAG-CP, TreeCP vs DAGRes, TreeRes(⊕)
    ((∀ c d : Nat, ∃ k : Nat, 1 ≤ k ∧
        (RegularVsDAGResolution.ajpuGtCNF k).Unsatisfiable ∧
        OptimalProofSystems.unSatWord
          (SATCertificate.encodeFormula (RegularVsDAGResolution.ajpuGtFormula k)) = true ∧
        (∃ δ : DAGResolutionWidthSize.DAGResProof
            (RegularVsDAGResolution.ajpuGtCNF k), δ.size ≤ 300000 * k ^ 3) ∧
        (∀ π : RegularResAndROBP.RegularResProof
            (RegularVsDAGResolution.ajpuGtCNF k), c * (300000 * k ^ 3 + 1) ^ d < π.size)) ∧
      (PSimulates BoundedDepthFregeAndInterpolation.cuttingPlanesSystem
          TreeCPCommunicationCore.treeCPSystem ∧
        ¬ PSimulates TreeCPCommunicationCore.treeCPSystem
          BoundedDepthFregeAndInterpolation.cuttingPlanesSystem) ∧
      (¬ PSimulates TreeCPCommunicationCore.treeCPSystem
          BoundedDepthFregeAndInterpolation.dagResSystem ∧
        ¬ PSimulates BoundedDepthFregeAndInterpolation.dagResSystem
          TreeCPCommunicationCore.treeCPSystem) ∧
      (PSimulates ResXorLinearAlgebraCore.dagResXorSystem
          ResXorLinearAlgebraCore.treeResXorSystem ∧
        ¬ PSimulates ResXorLinearAlgebraCore.treeResXorSystem
          ResXorLinearAlgebraCore.dagResXorSystem ∧
        ¬ PSimulates ResXorLinearAlgebraCore.treeResXorSystem
          BoundedDepthFregeAndInterpolation.dagResSystem)) ∧
    -- (4) Frege strictly stronger than TreeRes and AC⁰-Frege via polynomial PHP proofs
    ((∀ n : Nat, ∃ π : BussFregePHP.FregeRefutation (PigeonholeTreeResolution.phpCNF n),
        π.symbolSize ≤ 2 ^ 49 * (n + 2) ^ 19) ∧
      (∀ d : Nat,
        PSimulates BussFregePHP.pkFregeSystem
          (ParisWilkieAC0FregeIndependence.ac0PKFregeSystem d) ∧
        ¬ PSimulates (ParisWilkieAC0FregeIndependence.ac0PKFregeSystem d)
          BussFregePHP.pkFregeSystem) ∧
      (PSimulates BussFregePHP.pkFregeSystem BussFregePHP.treeResSystem ∧
        ¬ PSimulates BussFregePHP.treeResSystem BussFregePHP.pkFregeSystem) ∧
      PSimulates BussFregePHP.pkFregeSystem
        BoundedDepthFregeAndInterpolation.dagResSystem) :=
  let hLnp := LeastNumberPrincipleSeparations.treeRes_strictly_p_dominated_by_regularRes_on_lnp
  let hAtl := TreeResXorAndAtlas.master_tree_vs_dag_phase_transition_atlas
  ⟨fun sys ops => tree_dag_deduction_frege_p_equiv sys ops,
   ⟨hLnp.1, hLnp.2.2⟩,
   ⟨hAtl.2.1.2, hAtl.2.2.1, hAtl.2.2.2.1, hAtl.2.2.2.2.1⟩,
   BussFregePHP.buss_frege_php_unconditional_separation_synthesis⟩

/-- **Pillar 3 — Extended, Substitution, and Circuit Frege Upper Tier Synthesis
(`extended_and_substitution_frege_tier_synthesis`):**
Pairs the robust arbitrary-basis Frege tier (`Frege_{B₁,R₁} ≡_p Frege_{B₂,R₂}` and
`Tree-Frege ≡_p DAG-Frege ≡_p Deduction-Frege`) with the canonical upper tier
`EF ≡_p SF ≡_p SF₀₁ ≡_p CF ≡_p ER` and its polynomial-boundedness transfer equivalences. -/
theorem extended_and_substitution_frege_tier_synthesis :
    -- (1) EF ≡_p SF
    ((∀ {goal : ExtendedAndSubstitutionFrege.PForm}
          (π : ExtendedAndSubstitutionFrege.PEFDeriv [] goal),
        ∃ π' : ExtendedAndSubstitutionFrege.SFDeriv goal,
          π'.proofSize ≤ ExtendedAndSubstitutionFrege.cookReckhowEFToSFConst *
            (π.proofSize + 1) ^ 3) ∧
      (∀ {goal : ExtendedAndSubstitutionFrege.PForm}
          (π : ExtendedAndSubstitutionFrege.SFDeriv goal),
        ∃ π' : ExtendedAndSubstitutionFrege.PEFDeriv [] goal,
          π'.proofSize ≤ ExtendedAndSubstitutionFrege.sfToEFConst *
            (π.proofSize + 1) ^ 4)) ∧
    -- (2) EF ≡_p SF₀₁
    ((∀ {goal : ExtendedAndSubstitutionFrege.PForm}
          (π : ExtendedAndSubstitutionFrege.PEFDeriv [] goal),
        ∃ π' : ExtendedAndSubstitutionFrege.SF01Deriv goal,
          π'.proofSize ≤ ExtendedAndSubstitutionFrege.cookReckhowEFToSFConst *
            (π.proofSize + 1) ^ 3) ∧
      (∀ {goal : ExtendedAndSubstitutionFrege.PForm}
          (π : ExtendedAndSubstitutionFrege.SF01Deriv goal),
        ∃ π' : ExtendedAndSubstitutionFrege.PEFDeriv [] goal,
          π'.proofSize ≤ ExtendedAndSubstitutionFrege.sfToEFConst *
            (π.proofSize + 1) ^ 4)) ∧
    -- (3) EF ≡_p CF
    ((∀ {goal : ExtendedAndSubstitutionFrege.PForm}
          (π : ExtendedAndSubstitutionFrege.PEFDeriv [] goal),
        ∃ π' : ExtendedAndSubstitutionFrege.CFDeriv goal,
          π'.proofSize ≤ ExtendedAndSubstitutionFrege.efToCFConst * (π.proofSize + 1)) ∧
      (∀ {goal : ExtendedAndSubstitutionFrege.PForm}
          (π : ExtendedAndSubstitutionFrege.CFDeriv goal),
        ∃ π' : ExtendedAndSubstitutionFrege.PEFDeriv [] goal,
          π'.proofSize ≤ ExtendedAndSubstitutionFrege.cfToEFConst *
            (π.proofSize + goal.formSize + 1) ^ 2)) ∧
    -- (4) ER ≡_p EF on CNFs
    (PSimulates ExtendedResAndPR.efSymbolSystem ExtendedResAndPR.erSystem ∧
      PSimulates ExtendedResAndPR.erSystem ExtendedResAndPR.efSymbolSystem) ∧
    -- (5) Polynomial-boundedness equivalences across EF, SF, SF₀₁, and CF
    (∀ (F : Nat → ExtendedAndSubstitutionFrege.PForm),
      ((∃ c d : Nat, ∀ n, ∃ π : ExtendedAndSubstitutionFrege.PEFDeriv [] (F n),
          π.proofSize ≤ c * (n + 1) ^ d) ↔
       (∃ c d : Nat, ∀ n, ∃ π : ExtendedAndSubstitutionFrege.SFDeriv (F n),
          π.proofSize ≤ c * (n + 1) ^ d)) ∧
      ((∃ c d : Nat, ∀ n, ∃ π : ExtendedAndSubstitutionFrege.PEFDeriv [] (F n),
          π.proofSize ≤ c * (n + 1) ^ d) ↔
       (∃ c d : Nat, ∀ n, ∃ π : ExtendedAndSubstitutionFrege.SF01Deriv (F n),
          π.proofSize ≤ c * (n + 1) ^ d))) ∧
    (∀ (F : Nat → ExtendedAndSubstitutionFrege.PForm),
      (∃ cF dF : Nat, ∀ n, (F n).formSize ≤ cF * (n + 1) ^ dF) →
      ((∃ c d : Nat, ∀ n, ∃ π : ExtendedAndSubstitutionFrege.PEFDeriv [] (F n),
          π.proofSize ≤ c * (n + 1) ^ d) ↔
       (∃ c d : Nat, ∀ n, ∃ π : ExtendedAndSubstitutionFrege.CFDeriv (F n),
          π.proofSize ≤ c * (n + 1) ^ d))) ∧
    -- (6) Universal Frege basis & geometry polynomial-boundedness invariance
    (∀ {B₁ B₂ : ConnectiveSig} {R₁ : List (FregeRule B₁)} {R₂ : List (FregeRule B₂)}
        (sys₁ : FregeSystem B₁ R₁) (ops₁ : BasisOps B₁)
        (sys₂ : FregeSystem B₂ R₂) (ops₂ : BasisOps B₂),
      (CNFPolyBounded (fregeCNFSystem sys₁ ops₁) ↔
        CNFPolyBounded (fregeCNFSystem sys₂ ops₂)) ∧
      (CNFPolyBounded (treeFregeCNFSystem sys₁ ops₁) ↔
        CNFPolyBounded (fregeCNFSystem sys₂ ops₂)) ∧
      (CNFPolyBounded (deductionFregeCNFSystem sys₁ ops₁) ↔
        CNFPolyBounded (fregeCNFSystem sys₂ ops₂))) :=
  ⟨ExtendedAndSubstitutionFrege.ef_p_equiv_sf,
   ExtendedAndSubstitutionFrege.ef_p_equiv_sf01,
   ExtendedAndSubstitutionFrege.ef_p_equivalent_cf,
   ExtendedResAndPR.er_p_equiv_ef,
   fun F => ExtendedAndSubstitutionFrege.ef_poly_bounded_iff_sf_poly_bounded F,
   fun F hF => ExtendedAndSubstitutionFrege.ef_poly_bounded_iff_cf_poly_bounded F hF,
   fun sys₁ ops₁ sys₂ ops₂ =>
     let h := frege_polyBounded_universal_invariance sys₁ ops₁ sys₂ ops₂
     ⟨h.1, h.2.1, h.2.2.1⟩⟩

/-- **Pillar 4 — Cook–Reckhow Frege Invariance Grand Atlas (`cook_reckhow_frege_invariance_atlas`):**
Unifies the universal basis- and geometry-invariance of Frege polynomial boundedness and
super-polynomial lower bounds with `unSatWord` soundness and the Cook–Reckhow / Krajíček–Pudlák
theorems characterizing `NP = coNP` and optimal / `p`-optimal proof systems. -/
theorem cook_reckhow_frege_invariance_atlas :
    -- (1) Universal Frege polynomial-boundedness & lower-bound invariance
    (∀ {B₁ B₂ : ConnectiveSig} {R₁ : List (FregeRule B₁)} {R₂ : List (FregeRule B₂)}
        (sys₁ : FregeSystem B₁ R₁) (ops₁ : BasisOps B₁)
        (sys₂ : FregeSystem B₂ R₂) (ops₂ : BasisOps B₂),
      (CNFPolyBounded (fregeCNFSystem sys₁ ops₁) ↔
        CNFPolyBounded (fregeCNFSystem sys₂ ops₂)) ∧
      (CNFPolyBounded (treeFregeCNFSystem sys₁ ops₁) ↔
        CNFPolyBounded (fregeCNFSystem sys₂ ops₂)) ∧
      (CNFPolyBounded (deductionFregeCNFSystem sys₁ ops₁) ↔
        CNFPolyBounded (fregeCNFSystem sys₂ ops₂)) ∧
      (CNFPolyBounded (treeFregeCNFSystem sys₁ ops₁) ↔
        CNFPolyBounded (deductionFregeCNFSystem sys₂ ops₂)) ∧
      (¬ CNFPolyBounded (fregeCNFSystem sys₁ ops₁) ↔
        ¬ CNFPolyBounded (fregeCNFSystem sys₂ ops₂))) ∧
    -- (2) Universal unSatWord soundness across DAG-Frege, Tree-Frege, and Deduction-Frege
    (∀ {B : ConnectiveSig} {R : List (FregeRule B)}
        (sys : FregeSystem B R) (ops : BasisOps B) {n : Nat} (cnf : CNF n),
      ((fregeCNFSystem sys ops).Proof cnf →
        OptimalProofSystems.unSatWord
          (SATCertificate.encodeFormula (CNF.toFormula cnf)) = true) ∧
      ((treeFregeCNFSystem sys ops).Proof cnf →
        OptimalProofSystems.unSatWord
          (SATCertificate.encodeFormula (CNF.toFormula cnf)) = true) ∧
      ((deductionFregeCNFSystem sys ops).Proof cnf →
        OptimalProofSystems.unSatWord
          (SATCertificate.encodeFormula (CNF.toFormula cnf)) = true)) ∧
    -- (3) Cook–Reckhow theorem: coSAT ∈ NP ↔ UNSAT ∈ NP ↔ ∃ poly-bounded proof system
    ((SATCertificate.InNP OptimalProofSystems.coSatWord ↔
        ∃ V : OptimalProofSystems.CookReckhowVerifier,
          OptimalProofSystems.PolyBoundedProofs V) ∧
      (SATCertificate.InNP OptimalProofSystems.unSatWord ↔
        ∃ S : OptimalProofSystems.CookReckhowSystem,
          OptimalProofSystems.PolyBoundedFor S) ∧
      (SATCertificate.InNP OptimalProofSystems.unSatWord ↔
        SATCertificate.InNP OptimalProofSystems.coSatWord)) ∧
    -- (4) NP = coNP characterization via Cook–Levin reductions
    (((∀ L : SATCertificate.Word → Bool,
          SATCertificate.InNP L →
            OptimalProofSystems.PolyTimeReduces L SATCertificate.satWord) →
        ((∀ L : SATCertificate.Word → Bool,
          SATCertificate.InNP L → SATCertificate.InNP (fun x => !L x)) ↔
        (∃ S : OptimalProofSystems.CookReckhowSystem,
          OptimalProofSystems.PolyBoundedFor S))) ∧
      ((∀ L : SATCertificate.Word → Bool,
          SATCertificate.InNP L →
            OptimalProofSystems.PolyTimeReduces L SATCertificate.satWord) →
        ((∀ L : SATCertificate.Word → Bool,
          SATCertificate.InNP L → SATCertificate.InNP (fun x => !L x)) ↔
        (∃ V : OptimalProofSystems.CookReckhowVerifier,
          OptimalProofSystems.PolyBoundedProofs V)))) ∧
    -- (5) Krajíček–Pudlák: optimal and p-optimal proof systems imply CoNP_Q4_Model
    ((∀ (U : OptimalProofSystems.CookReckhowVerifier),
        OptimalProofSystems.IsOptimalProofSystem U →
          OptimalProofSystems.CoNP_Q4_Model) ∧
      (∀ (U : OptimalProofSystems.CookReckhowVerifier),
        OptimalProofSystems.IsPOptimalProofSystem U →
          OptimalProofSystems.CoNP_Q4_Model)) :=
  ⟨fun sys₁ ops₁ sys₂ ops₂ => frege_polyBounded_universal_invariance sys₁ ops₁ sys₂ ops₂,
   fun {_ _} sys ops {_} cnf => frege_systems_sound_unSatWord sys ops cnf,
   ⟨OptimalProofSystems.inNP_coSatWord_iff_exists_polyBounded_verifier,
    OptimalProofSystems.inNP_unSatWord_iff_polyBounded_proofSystem,
    OptimalProofSystems.inNP_unSatWord_iff_inNP_coSatWord⟩,
   ⟨fun hCL => OptimalProofSystems.np_closed_under_complement_iff_of_polyTimeReduces hCL,
    fun hCL => OptimalProofSystems.np_closed_under_complement_iff hCL⟩,
   ⟨fun U hU => OptimalProofSystems.optimal_proofSystem_implies_coNP_Q4 U hU,
    fun U hU => OptimalProofSystems.pOptimal_proofSystem_implies_coNP_Q4 U hU⟩⟩

end GrandAtlas

end PNP.FregeRobustnessAtlas
