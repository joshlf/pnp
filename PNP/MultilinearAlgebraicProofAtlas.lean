/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MultilinearTseitinAndSeparations
import PNP.MultilinearAlgFregeSimulation

/-!
# Atlas of Syntactic Multilinear Algebraic Proofs (Raz–Tzameret)

This module collects, in one place, the main results of the syntactic multilinear calculus
development (`fMC_F`, after Raz and Tzameret, *STOC 2006* / *SICOMP 2008* / *APAL 2008*):

1. **Soundness and lower simulations:** every `fMC_F` refutation of a CNF certifies
   unsatisfiability, and `fMC_F` polynomially simulates DAG Resolution, Polynomial Calculus, and
   the algebraic Nullstellensatz system over every nontrivial commutative ring.
2. **Pigeonhole principle:** extension-free `fMC_ℚ` refutations of `phpCNF n` of size
   `O((n + 4)^7)`, and extension-free `fMC_F` refutations of size `n^{O(log n)}` over every
   commutative ring; consequently `{NS_F, PC_F} ⊊_p fMC_F` over every field.
3. **Tseitin and expander separations:** polynomial-size extension-free `fMC_F` refutations of
   `benSassonTseitin n` over every field, hence `DAGRes ⊊_p fMC_F`, and no constant-depth
   `AC⁰`-Frege system `p`-simulates `fMC_F`.
4. **Raz partial-derivative barrier:** every syntactic multilinear formula computing the
   `n × n` determinant has size at least `n^{⌊log₂ n⌋ / 256}`, although the determinant family
   lies in `VNC² ⊆ VP` by Berkowitz's algorithm.
5. **Upward chain:** `fMC_F ≤_p AlgFrege_F ≤_p IPS_F`, where `AlgFrege_F` is equational algebraic
   Frege and `IPS_F` is the Ideal Proof System.

## Honest scope of the upward chain

`fMCProof.size` counts proof-tree nodes and charges no cost for the formulas carried by the
equality certificates inside a single step. Under that measure a constant-size step can assert an
equality between arbitrarily large formulas, so no simulation of `fmcCNFSystem F` by
`algFregeCNFSystem F` can be proved for that measure. Item 5 therefore uses
`fmcHonestCNFSystem F`, which also charges the endpoint sizes of every equality certificate node.
The node-count system is simulated by the honest one (`fmc_p_simulates_fmcHonest`), so every
lower bound and separation stated for `fmcCNFSystem F` remains meaningful, and algebraic Frege
simulates the honest system (`algFrege_p_simulates_fmcHonest`). The separations in items 2 and 3
are proved for the node-count measure `fmcCNFSystem F`.
-/

set_option linter.unusedSectionVars false

namespace PNP.MultilinearAlgebraicProofAtlas

open PNP.PigeonholeTreeResolution hiding Word
open PNP.BoundedDepthFregeAndInterpolation (dagResSystem)
open PNP.ParisWilkieAC0FregeIndependence (ac0PKFregeSystem)
open PNP.AC02FregeWRPBarrier (ac0FregeSystem)
open PNP.BussFregePHP (PSimulates)
open PNP.AC0FregeTseitinCore
open PNP.AC0FregeTseitinSeparations (StrictPSimulates)
open PNP.AlgebraicProofCore (algNSCNFSystem)
open PNP.MultilinearFormulaAndLogProdCore (detPoly)
open PNP.RazPermanentDeterminantMultilinearLB (razThreshold)
open PNP.BerkowitzNC2Determinant (InVNC2)
open PNP.IdealProofSystem (InVP ipsCNFSystem linearIPSCNFSystem)
open PNP.MultilinearCircuitVsFormulaAtlas (detFamily)
open PNP.SyntacticMultilinearCalculusCore
open PNP.RazTzameretMultilinearPHPProof (treeSymBound)
open PNP.AlgebraicEquationalFrege (algFregeCNFSystem)
open PNP.MultilinearAlgFregeSimulation (fmcHonestCNFSystem)

/-! ## Item 1: Soundness and Lower Simulations -/

/-- **Soundness and Lower Simulations of `fMC_F`:**
over every nontrivial commutative ring `F`, every `fMC_F` refutation of a CNF certifies that the
CNF is unsatisfiable, and `fMC_F` `p`-simulates DAG Resolution, Polynomial Calculus, and the
algebraic Nullstellensatz system. -/
theorem fmc_sound_and_lower_simulations (F : Type) [CommRing F] [Nontrivial F] :
    (∀ {n : Nat} {cnf : CNF n}, fMCProof F (cnfToMLForms F cnf) → cnf.Unsatisfiable) ∧
    PSimulates (fmcCNFSystem F) dagResSystem ∧
    PSimulates (fmcCNFSystem F) (PNP.AlgebraicProofCore.pcCNFSystem F) ∧
    PSimulates (fmcCNFSystem F) (algNSCNFSystem F) :=
  ⟨fun π => fmc_cnf_sound π, fmc_p_simulates_dagRes F, fmc_p_simulates_pc F,
    fmc_p_simulates_algNS F⟩

/-! ## Item 2: The Pigeonhole Principle -/

/-- **Extension-Free `fMC` Refutations of the Pigeonhole Principle:**
over the rationals, `phpCNF n` has an `fMC_ℚ` refutation of size at most
`802000 * (n + 4)^7`; over every commutative ring `F`, it has an `fMC_F` refutation of size at
most `2000 * (n + 4)^4 * (treeSymBound n + n + 4)`, which is `n^{O(log n)}`. -/
theorem fmc_php_upper_bounds :
    (∀ n : Nat, ∃ π : fMCProof Rat (cnfToMLForms Rat (phpCNF n)),
      π.size ≤ 802000 * (n + 4) ^ 7) ∧
    (∀ (F : Type) [CommRing F] (n : Nat), ∃ π : fMCProof F (cnfToMLForms F (phpCNF n)),
      π.size ≤ 2000 * (n + 4) ^ 4 * (treeSymBound n + n + 4)) :=
  ⟨PNP.RazTzameretMultilinearPHPProof.raz_tzameret_php_poly_rat,
    fun F _ n => PNP.RazTzameretMultilinearPHPProof.fmc_quasipoly_php_all_rings F n⟩

/-! ## Item 3: Tseitin Refutations and Separations -/

/-- **Tseitin Upper Bound and Separations From Weaker Systems:**
over every field `F`, `benSassonTseitin n` has polynomial-size extension-free `fMC_F`
refutations; `fMC_F` strictly `p`-simulates DAG Resolution, the algebraic Nullstellensatz system,
and both Polynomial Calculus formalizations; and for every depth `d`, neither Hilbert-style nor
Gentzen-style depth-`d` `AC⁰`-Frege `p`-simulates `fMC_F`. -/
theorem fmc_tseitin_and_separations (F : Type) [Field F] :
    (∃ C K : Nat, 1 ≤ K ∧ ∀ n : Nat, 1 ≤ n →
      ∃ π : fMCProof F (cnfToMLForms F (benSassonTseitin n)), π.size ≤ C * (n + 2) ^ K) ∧
    StrictPSimulates (fmcCNFSystem F) dagResSystem ∧
    StrictPSimulates (fmcCNFSystem F) (algNSCNFSystem F) ∧
    StrictPSimulates (fmcCNFSystem F) (PNP.AlgebraicProofCore.pcCNFSystem F) ∧
    StrictPSimulates (fmcCNFSystem F) (PolynomialCalculusPHP.pcCNFSystem F) ∧
    (∀ d : Nat, ¬ PSimulates (ac0FregeSystem d) (fmcCNFSystem F) ∧
      ¬ PSimulates (ac0PKFregeSystem d) (fmcCNFSystem F)) :=
  let hns := PNP.RazTzameretMultilinearPHPProof.ns_pc_strictly_below_fmc_all_fields F
  ⟨PNP.MultilinearTseitinAndSeparations.fmc_tseitin_poly_all_fields F,
    PNP.MultilinearTseitinAndSeparations.dagRes_strictly_below_fmc_all_fields F,
    hns.1, hns.2.1, hns.2.2,
    PNP.MultilinearTseitinAndSeparations.ac0Frege_cannot_p_simulate_fmc_all_fields F⟩

/-! ## Item 4: The Raz Partial-Derivative Barrier -/

/-- **Raz Barrier for Syntactic Multilinear Formulas vs. Berkowitz:**
over every field `F`, the determinant family lies in `VNC²` and in `VP`, yet syntactic
multilinear formulas computing `detPoly F n` have superpolynomial size, with the explicit lower
bound `n^{⌊log₂ n⌋ / 256}` once `n ≥ razThreshold`. -/
theorem raz_barrier_vs_berkowitz (F : Type) [Field F] :
    (InVNC2 F (detFamily F) ∧ InVP F (detFamily F)) ∧
    (∀ c k : Nat, ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n →
      ∀ Φ : SynMultilinearForm F (n * n), Φ.toMvPoly = detPoly F n →
        c * (n + 2) ^ k < Φ.size) ∧
    (∀ {n : Nat}, razThreshold ≤ n →
      ∀ Φ : SynMultilinearForm F (n * n), Φ.toMvPoly = detPoly F n →
        n ^ (Nat.log 2 n / 256) ≤ Φ.size) :=
  PNP.MultilinearTseitinAndSeparations.raz_partial_deriv_barrier_vs_berkowitz_vp_vnc2 F

/-! ## Item 5: The Upward Chain `fMC_F ≤_p AlgFrege_F ≤_p IPS_F` -/

/-- **Upward Chain Through Algebraic Frege and the Ideal Proof System:**
over every nontrivial commutative ring `F`, the honest-size system `fmcHonestCNFSystem F`
`p`-simulates node-count `fMC_F`, equational algebraic Frege `p`-simulates `fmcHonestCNFSystem F`,
and both the Ideal Proof System and its linear variant `p`-simulate algebraic Frege. -/
theorem fmc_upward_chain (F : Type) [CommRing F] [Nontrivial F] :
    PSimulates (fmcCNFSystem F) (fmcHonestCNFSystem F) ∧
    PSimulates (algFregeCNFSystem F) (fmcHonestCNFSystem F) ∧
    PSimulates (ipsCNFSystem F) (algFregeCNFSystem F) ∧
    PSimulates (linearIPSCNFSystem F) (algFregeCNFSystem F) :=
  PNP.MultilinearAlgFregeSimulation.fmc_algFrege_ips_chain F

/-! ## Combined Atlas -/

/-- **Multilinear Algebraic Proof Complexity Atlas:**
over every field `F`, the hierarchy `{DAGRes, NS_F, PC_F} ⊊_p fMC_F ≤_p AlgFrege_F ≤_p IPS_F`
holds, where the separations use node-count `fMC_F` and the simulation by algebraic Frege uses
the honest-size measure `fmcHonestCNFSystem F` (which `p`-simulates node-count `fMC_F`).
The atlas also records soundness, the pigeonhole and Tseitin upper bounds, the separation from
constant-depth `AC⁰`-Frege, and the Raz barrier against Berkowitz's determinant circuits. -/
theorem multilinear_algebraic_proof_complexity_atlas (F : Type) [Field F] :
    -- Item 1: soundness and simulation of DAG Resolution, PC, and NS.
    ((∀ {n : Nat} {cnf : CNF n}, fMCProof F (cnfToMLForms F cnf) → cnf.Unsatisfiable) ∧
      PSimulates (fmcCNFSystem F) dagResSystem ∧
      PSimulates (fmcCNFSystem F) (PNP.AlgebraicProofCore.pcCNFSystem F) ∧
      PSimulates (fmcCNFSystem F) (algNSCNFSystem F)) ∧
    -- Item 2: pigeonhole upper bounds.
    ((∀ n : Nat, ∃ π : fMCProof Rat (cnfToMLForms Rat (phpCNF n)),
        π.size ≤ 802000 * (n + 4) ^ 7) ∧
      (∀ n : Nat, ∃ π : fMCProof F (cnfToMLForms F (phpCNF n)),
        π.size ≤ 2000 * (n + 4) ^ 4 * (treeSymBound n + n + 4))) ∧
    -- Item 3: Tseitin upper bound and strict separations.
    ((∃ C K : Nat, 1 ≤ K ∧ ∀ n : Nat, 1 ≤ n →
        ∃ π : fMCProof F (cnfToMLForms F (benSassonTseitin n)), π.size ≤ C * (n + 2) ^ K) ∧
      StrictPSimulates (fmcCNFSystem F) dagResSystem ∧
      StrictPSimulates (fmcCNFSystem F) (algNSCNFSystem F) ∧
      StrictPSimulates (fmcCNFSystem F) (PNP.AlgebraicProofCore.pcCNFSystem F) ∧
      StrictPSimulates (fmcCNFSystem F) (PolynomialCalculusPHP.pcCNFSystem F) ∧
      (∀ d : Nat, ¬ PSimulates (ac0FregeSystem d) (fmcCNFSystem F) ∧
        ¬ PSimulates (ac0PKFregeSystem d) (fmcCNFSystem F))) ∧
    -- Item 4: Raz barrier against Berkowitz.
    ((InVNC2 F (detFamily F) ∧ InVP F (detFamily F)) ∧
      (∀ c k : Nat, ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n →
        ∀ Φ : SynMultilinearForm F (n * n), Φ.toMvPoly = detPoly F n →
          c * (n + 2) ^ k < Φ.size) ∧
      (∀ {n : Nat}, razThreshold ≤ n →
        ∀ Φ : SynMultilinearForm F (n * n), Φ.toMvPoly = detPoly F n →
          n ^ (Nat.log 2 n / 256) ≤ Φ.size)) ∧
    -- Item 5: upward chain through algebraic Frege and IPS (honest-size measure).
    (PSimulates (fmcCNFSystem F) (fmcHonestCNFSystem F) ∧
      PSimulates (algFregeCNFSystem F) (fmcHonestCNFSystem F) ∧
      PSimulates (ipsCNFSystem F) (algFregeCNFSystem F) ∧
      PSimulates (linearIPSCNFSystem F) (algFregeCNFSystem F)) :=
  ⟨fmc_sound_and_lower_simulations F,
    ⟨fmc_php_upper_bounds.1, fun n => fmc_php_upper_bounds.2 F n⟩,
    fmc_tseitin_and_separations F,
    raz_barrier_vs_berkowitz F,
    fmc_upward_chain F⟩

end PNP.MultilinearAlgebraicProofAtlas
