/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import PNP.MorgensternBoundedCoeffLinearLB
import PNP.AlgebraicChasmAndVPBarrierAtlas
import PNP.IdealProofSystemAndValiant
import PNP.AlgebraicFormulaVsMonomialGrandAtlas
import PNP.Raz03BoundedCoeffArithCircuitCore
import PNP.Raz03MatrixProductRankPotentialCore
import PNP.Raz03MatMulN2LogNLowerBoundTheorem

/-!
# Raz (2003) Matrix-Product Complexity & Algebraic Circuit Horizon Atlas

This capstone atlas synthesizes the complete 4-module formalization of **Ran Raz**,
*"On the Complexity of Matrix Product"*, *SIAM J. Comput.* 32(5):1356–1369 (2003),
`doi:10.1137/s0097539702402147` (preliminary *STOC 2002*, pp. 144–153,
`doi:10.1145/509931.509932`), and bridges it to four surrounding algebraic-complexity
and algebraic-proof-complexity pillars in this repository:

1. **Bounded-Coefficient Circuit Model & Exact Bilinearization
   (`PNP.Raz03BoundedCoeffArithCircuitCore`):**
   - General bounded-coefficient arithmetic circuits `MatMulArithCirc ℝ n` over `ℝ`
     have `2 n²` variable inputs `(X, Y)`, no standalone constant inputs, fan-in-2
     linear combination gates `α · u + β · v` with `|α|, |β| ≤ c` (`c ≥ 1`), and
     unrestricted fan-in-2 multiplication gates `u · v` of arbitrary depth.
   - As proved in `repeatedSquaring_growth`, adding standalone constant inputs to
     unrestricted product gates allows `k` gates to compute `2 ^ (2 ^ k)`, which is
     why both Morgenstern (1973) and Raz (2003) exclude standalone constant inputs.
   - Exact zero-scalar-blowup bilinearization (`MatMulArithCirc.bilinearize_spec`)
     reduces any `c`-bounded general arithmetic circuit `C` computing `X * Y` to a
     `c`-bounded bilinear circuit `B` with `leftCirc.size ≤ C.size`,
     `rightCirc.size ≤ C.size`, `numMul ≤ 2 * C.size`, `outCirc.size ≤ C.size`, and
     `B.size ≤ 5 * C.size`.
2. **Orthonormal Hadamard Matrix Basis & Spectral/Minor Potential
   (`PNP.Raz03MatrixProductRankPotentialCore`):**
   - For `n = 2 ^ q`, `{B_{a,b} / n : a, b ∈ Fin n}` (`hadamardBasisMatrix`) is an
     explicit orthonormal basis of `ℝ^{n × n}` in which every basis matrix is a `±1`
     Hadamard matrix satisfying `B_{a,b}ᵀ B_{a,b} = n I_n` and
     `|det(I_n ⊗ B_{a,b})| = n^{n² / 2}`.
   - Combining Frobenius Parseval averaging (`hadamardBasisMatrix_parseval`), spectral
     minor pruning (`exists_pruned_large_minor`), Cauchy–Binet determinant bounds, and
     Morgenstern's minor potential yields the master inequality
     `raz03_bilinear_master_ineq`.
3. **Unconditional `Ω_c(n² log n)` Lower Bound & Matching `c = 1` Upper Bounds
   (`PNP.Raz03MatMulN2LogNLowerBoundTheorem`):**
   - Explicit zero-threshold constants: `40` for bilinear circuits at `n = 2 ^ q`
     (`raz03_bilinear_pow2_lb`), `80` for general arithmetic circuits at `n = 2 ^ q`
     (`raz03_arith_pow2_lb`), and `640` for **every** `n ≥ 2` and `c ≥ 1`
     (`raz03_matmul_n2_log_n_lb`, `raz03_bilinear_n2_log_n_lb`).
   - Explicit non-vacuous unit-coefficient (`c = 1`) upper bounds: the naive `O(n³)`
     circuit `naiveMatMulCircuit n` (`size = n³ + n² (n - 1) ≤ 2 n³`) and Strassen's
     recursive `O(n^{log₂ 7})` circuit `strassenMatMulCircuit q`
     (`numMul = 7^q`, `size = 7 * 7^q - 6 * 4^q ≤ 7 * n^{log₂ 7}`), packaged in
     `raz03_matmul_sandwich`.
4. **Published Algebraic Complexity & Proof-Complexity Bridges:**
   - **Morgenstern (1973) Linear-Circuit Contrast (`PNP.MorgensternBoundedCoeffLinearLB`):**
     Lifts Morgenstern's `Θ(n log n)` Walsh–Hadamard linear-circuit bound to a
     superlinear `Ω_c(n² log n)` lower bound for non-linear `2 n²`-input arithmetic
     circuits (`raz03_vs_morgenstern_contrast`).
   - **Valiant `VP ⊆ VNP`, Permanent in `VNP`, & Grochow–Pitassi `IPS` Bridge
     (`PNP.IdealProofSystemAndValiant`):** Places Raz's unconditional superlinear
     bounded-coefficient lower bound alongside Valiant's algebraic complexity classes
     and conditional `IPS` triggers for `VP ≠ VNP`.
   - **Depth-Reduction Chasms & Algebraic Barriers
     (`PNP.AlgebraicChasmAndVPBarrierAtlas`):** Connects Raz's bounded-coefficient
     unconditional regime to monotone algebraic separations (`mVP ⊊ mVNP`, `mVP ⊊ VP`),
     VSBR log-depth reduction, AVKT depth-4 and GKKS depth-3 chasms, and the Algebraic
     Natural Proofs barrier.
   - **Algebraic Proof-Complexity Hierarchy
     (`PNP.AlgebraicFormulaVsMonomialGrandAtlas`):** Connects to the `NS ⊊ PC ≤ PCR ⊊
     ExtPC ≤ IPS_LIN ≤ IPS` simulation chain and restricted `IPS_LIN` separations.

## Scope & Open Problem Notes

- All lower bounds in this package hold unconditionally for bounded-coefficient
  arithmetic circuits (`MatMulArithCirc ℝ n`, `|α|, |β| ≤ c`, `c ≥ 1`, arbitrary
  depth, unrestricted fan-in-2 product gates, no standalone constant inputs) and
  bounded-coefficient bilinear circuits (`BilinMatMulCirc ℝ n`).
- Removing the scalar coefficient bound `|α|, |β| ≤ c` to obtain an unconditional
  `Ω(n² log n)` (or any superlinear `ω(n²)`) lower bound for general unbounded-scalar
  arithmetic circuits computing `n × n` matrix product over `ℝ` or `ℂ` remains a
  major open problem in algebraic complexity theory.
-/

namespace PNP.MatrixProductLBRaz03Atlas

open scoped BigOperators Matrix
open PNP.MorgensternBoundedCoeffLinearLB
open PNP.MonotoneAlgebraicCore (InMVP InMVNP)
open PNP.AlgebraicNaturalProofsCore (ArithDAG Depth3SPS AlgCircuitClass monomialDim)
open PNP.AlgebraicNaturalProofs (SuccinctHittingSet AlgNaturalProof)
open PNP.BussFregePHP (PSimulates)
open PNP.ExtendedPolynomialCalculus (extPCCNFSystem)
open PNP.AlgebraicChasmAndVPBarrierAtlas
open PNP.IdealProofSystem
open PNP.AlgebraicFormulaVsMonomialGrandAtlas
open PNP.Raz03BoundedCoeffArithCircuitCore
open PNP.Raz03MatrixProductRankPotentialCore
open PNP.Raz03MatMulN2LogNLowerBoundTheorem

/-- **Pillar I–II Bridge (`raz03_core_and_potential_synthesis`):**
Summarizes the foundational circuit-model and potential-method theorems:
1. Exact zero-scalar-blowup bilinearization of bounded-coefficient general arithmetic
   circuits computing `n × n` matrix product (`MatMulArithCirc.bilinearize_spec`),
2. Repeated squaring shows why standalone constant inputs plus unrestricted product
   gates generate doubly exponential scalars `2 ^ (2 ^ k)` in `k` gates
   (`repeatedSquaring_growth`),
3. Orthonormality and Hadamard determinant orthogonality of the explicit matrix basis
   `{B_{a,b} / n : a, b ∈ Fin (2^q)}` (`hadamardBasisMatrix_mul_transpose`,
   `hadamardBasisMatrix_parseval`),
4. Raz's master determinant-potential inequality (`raz03_bilinear_master_ineq`). -/
theorem raz03_core_and_potential_synthesis :
    (∀ {n : Nat} (_hn : 1 ≤ n) (C : MatMulArithCirc ℝ n),
      C.WellFormed = true → ∀ (c : ℝ), 1 ≤ c → C.AllSymBounded c → C.ComputesMatMul →
      let B := C.bilinearize
      B.WellFormed = true ∧ B.AllSymBounded c ∧ B.ComputesMatMul ∧
      B.leftCirc.size ≤ C.size ∧ B.rightCirc.size ≤ C.size ∧
      B.numMul ≤ 2 * C.size ∧ B.outCirc.size ≤ C.size ∧ B.size ≤ 5 * C.size) ∧
    (∀ k : Nat,
      (evalArithWiresFrom [(2 : ℝ)] (repeatedSquaringGates (R := ℝ) k)).length = k + 1 ∧
      (evalArithWiresFrom [(2 : ℝ)] (repeatedSquaringGates (R := ℝ) k)).getD k 0 =
        (2 : ℝ) ^ (2 ^ k)) ∧
    (∀ (q : Nat) (a b : Fin (2 ^ q)),
      hadamardBasisMatrix (R := ℝ) q a b * (hadamardBasisMatrix (R := ℝ) q a b)ᵀ =
        ((2 ^ q : Nat) : ℝ) • (1 : Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) ℝ)) ∧
    (∀ (q : Nat) (w : Fin (2 ^ q * 2 ^ q) → ℝ),
      (∑ a : Fin (2 ^ q), ∑ b : Fin (2 ^ q),
        (w ⬝ᵥ matToVec (hadamardBasisMatrix (R := ℝ) q a b)) ^ 2) =
        ((2 ^ q : Nat) : ℝ) ^ 2 * (w ⬝ᵥ w)) ∧
    (∀ {q : Nat} (_hq : 2 ≤ q) (B : BilinMatMulCirc ℝ (2 ^ q)),
      B.WellFormed = true → ∀ (c : ℝ), 1 ≤ c → B.AllSymBounded c → B.ComputesMatMul →
      let n : Nat := 2 ^ q
      ((n : ℝ) ^ (n * n / 2)) ≤
        (2 : ℝ) ^ (10 * (n * n)) *
          (2 * c) ^ (8 * B.leftCirc.size + 4 * B.numMul +
            2 * B.rightCirc.size + 2 * B.outCirc.size)) :=
  ⟨fun hn C hWF c hc1 hb hcomp => C.bilinearize_spec hn hWF c hc1 hb hcomp,
   fun k => repeatedSquaring_growth (R := ℝ) k,
   fun q a b => hadamardBasisMatrix_mul_transpose (R := ℝ) q a b,
   fun q w => hadamardBasisMatrix_parseval q w,
   fun hq B hWF c hc1 hb hcomp => raz03_bilinear_master_ineq hq B hWF c hc1 hb hcomp⟩

/-- **Pillar III Bridge (`raz03_bounds_and_witnesses_synthesis`):**
Combines all unconditional lower bounds and matching `c = 1` upper-bound witnesses:
1. All-`n ≥ 2` general arithmetic circuit lower bound with explicit constant `640`
   (`raz03_matmul_n2_log_n_lb`),
2. All-`n ≥ 2` bilinear circuit lower bound with explicit constant `640`
   (`raz03_bilinear_n2_log_n_lb`),
3. Sharper power-of-two constants `40` (bilinear) and `80` (general arithmetic)
   (`raz03_bilinear_pow2_lb`, `raz03_arith_pow2_lb`),
4. Non-vacuous `c = 1` naive `O(n³)` witness (`naiveMatMulCircuit_spec`) for all
   `n ≥ 1`, and recursive Strassen `O(n^{log₂ 7})` witness
   (`strassenMatMulCircuit_spec`, `strassenMatMulCircuit_rpow_bound`) for all `q : Nat`,
5. Complete sandwich theorem (`raz03_matmul_sandwich`) for all `q ≥ 1`. -/
theorem raz03_bounds_and_witnesses_synthesis :
    (∀ {n : Nat}, 2 ≤ n → ∀ (C : MatMulArithCirc ℝ n),
      C.WellFormed = true → ∀ (c : ℝ), 1 ≤ c → C.AllSymBounded c → C.ComputesMatMul →
      ((n : ℝ) ^ 2) * Real.log (n : ℝ) ≤ 640 * (C.size : ℝ) * Real.log (2 * c) ∧
      ((n : ℝ) ^ 2) * Real.logb 2 (n : ℝ) / (640 * Real.logb 2 (2 * c)) ≤ (C.size : ℝ)) ∧
    (∀ {n : Nat}, 2 ≤ n → ∀ (B : BilinMatMulCirc ℝ n),
      B.WellFormed = true → ∀ (c : ℝ), 1 ≤ c → B.AllSymBounded c → B.ComputesMatMul →
      ((n : ℝ) ^ 2) * Real.log (n : ℝ) ≤ 640 * (B.size : ℝ) * Real.log (2 * c) ∧
      ((n : ℝ) ^ 2) * Real.logb 2 (n : ℝ) / (640 * Real.logb 2 (2 * c)) ≤ (B.size : ℝ)) ∧
    (∀ {q : Nat}, 1 ≤ q → ∀ (B : BilinMatMulCirc ℝ (2 ^ q)),
      B.WellFormed = true → ∀ (c : ℝ), 1 ≤ c → B.AllSymBounded c → B.ComputesMatMul →
      let n : Nat := 2 ^ q
      ((n : ℝ) ^ 2) * Real.log (n : ℝ) ≤ 40 * (B.size : ℝ) * Real.log (2 * c)) ∧
    (∀ {q : Nat}, 1 ≤ q → ∀ (C : MatMulArithCirc ℝ (2 ^ q)),
      C.WellFormed = true → ∀ (c : ℝ), 1 ≤ c → C.AllSymBounded c → C.ComputesMatMul →
      let n : Nat := 2 ^ q
      ((n : ℝ) ^ 2) * Real.log (n : ℝ) ≤ 80 * (C.size : ℝ) * Real.log (2 * c)) ∧
    (∀ {n : Nat}, 1 ≤ n →
      let B := naiveMatMulCircuit n
      B.WellFormed = true ∧ B.AllSymBounded 1 ∧ B.ComputesMatMul ∧
      B.numMul = n ^ 3 ∧ B.size = n ^ 3 + n ^ 2 * (n - 1) ∧ B.size ≤ 2 * n ^ 3) ∧
    (∀ q : Nat,
      let B := strassenMatMulCircuit q
      B.WellFormed = true ∧ B.AllSymBounded 1 ∧ B.ComputesMatMul ∧
      B.numMul = 7 ^ q ∧ B.size + 6 * 4 ^ q = 7 * 7 ^ q ∧
      (B.size : ℝ) ≤ 7 * ((2 ^ q : Nat) : ℝ) ^ (Real.logb 2 7)) :=
  ⟨fun hn C hWF c hc1 hb hcomp => raz03_matmul_n2_log_n_lb hn C hWF c hc1 hb hcomp,
   fun hn B hWF c hc1 hb hcomp => raz03_bilinear_n2_log_n_lb hn B hWF c hc1 hb hcomp,
   fun hq B hWF c hc1 hb hcomp => (raz03_bilinear_pow2_lb hq B hWF c hc1 hb hcomp).1,
   fun hq C hWF c hc1 hb hcomp => (raz03_arith_pow2_lb hq C hWF c hc1 hb hcomp).1,
   fun hn => naiveMatMulCircuit_spec hn,
   fun q =>
     let h := strassenMatMulCircuit_spec q
     ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, strassenMatMulCircuit_rpow_bound q⟩⟩

/-- **Unified Capstone Atlas (`matrix_product_lb_raz03_atlas`):**
Integrates the complete Raz (2003) bounded-coefficient matrix-product package with
all four published algebraic-complexity and proof-complexity pillars:

1. **Raz (2003) Core, Bilinearization, Hadamard Basis, & Potential:**
   `raz03_core_and_potential_synthesis`.
2. **Raz (2003) Unconditional `Ω_c(n² log n)` Lower Bounds & `c = 1` Witnesses:**
   `raz03_bounds_and_witnesses_synthesis` plus the `q ≥ 1` complexity sandwich
   `raz03_matmul_sandwich`.
3. **Morgenstern (1973) Linear-Circuit Contrast (`PNP.MorgensternBoundedCoeffLinearLB`):**
   `raz03_vs_morgenstern_contrast` linking Morgenstern's `Θ(n log n)` linear-circuit
   barrier and bounded-vs-unbounded scalar dichotomy to Raz's non-linear `Ω_c(n² log n)`
   lift.
4. **Valiant `VP ⊆ VNP`, Permanent in `VNP`, & Grochow–Pitassi `IPS` Bridge
   (`PNP.IdealProofSystemAndValiant`):**
   `inVP_subset_inVNP`, `permanent_in_vnp`, and `ips_hierarchy_synthesis`.
5. **Algebraic Depth-Reduction Chasms & Barriers
   (`PNP.AlgebraicChasmAndVPBarrierAtlas`):**
   `vp_ne_vnp_conditional_chasm_suite` (condensing monotone separations, VSBR/AVKT/GKKS
   chasms, and conditional `VP ≠ VNP` triggers) together with the full 7-pillar
   `algebraic_chasm_and_vp_vnp_horizon_atlas`.
6. **Algebraic Proof-Complexity Hierarchy
   (`PNP.AlgebraicFormulaVsMonomialGrandAtlas`):**
   `ips_lin_p_simulates_extPC`, `ips_p_simulates_linearIPS`, `ips_p_simulates_extPC`,
   and the full `algebraic_formula_vs_monomial_grand_atlas`. -/
theorem matrix_product_lb_raz03_atlas :
    -- Pillar 1: Bounded-coefficient bilinearization, repeated squaring, Hadamard basis & potential
    ((∀ {n : Nat} (_hn : 1 ≤ n) (C : MatMulArithCirc ℝ n),
        C.WellFormed = true → ∀ (c : ℝ), 1 ≤ c → C.AllSymBounded c → C.ComputesMatMul →
        let B := C.bilinearize
        B.WellFormed = true ∧ B.AllSymBounded c ∧ B.ComputesMatMul ∧
        B.leftCirc.size ≤ C.size ∧ B.rightCirc.size ≤ C.size ∧
        B.numMul ≤ 2 * C.size ∧ B.outCirc.size ≤ C.size ∧ B.size ≤ 5 * C.size) ∧
      (∀ k : Nat,
        (evalArithWiresFrom [(2 : ℝ)] (repeatedSquaringGates (R := ℝ) k)).length = k + 1 ∧
        (evalArithWiresFrom [(2 : ℝ)] (repeatedSquaringGates (R := ℝ) k)).getD k 0 =
          (2 : ℝ) ^ (2 ^ k)) ∧
      (∀ (q : Nat) (a b : Fin (2 ^ q)),
        hadamardBasisMatrix (R := ℝ) q a b * (hadamardBasisMatrix (R := ℝ) q a b)ᵀ =
          ((2 ^ q : Nat) : ℝ) • (1 : Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) ℝ)) ∧
      (∀ {q : Nat} (_hq : 2 ≤ q) (B : BilinMatMulCirc ℝ (2 ^ q)),
        B.WellFormed = true → ∀ (c : ℝ), 1 ≤ c → B.AllSymBounded c → B.ComputesMatMul →
        let n : Nat := 2 ^ q
        ((n : ℝ) ^ (n * n / 2)) ≤
          (2 : ℝ) ^ (10 * (n * n)) *
            (2 * c) ^ (8 * B.leftCirc.size + 4 * B.numMul +
              2 * B.rightCirc.size + 2 * B.outCirc.size))) ∧
    -- Pillar 2: Unconditional all-`n ≥ 2` `Ω_c(n² log n)` lower bound & matching `c = 1` witnesses
    ((∀ {n : Nat}, 2 ≤ n → ∀ (C : MatMulArithCirc ℝ n),
        C.WellFormed = true → ∀ (c : ℝ), 1 ≤ c → C.AllSymBounded c → C.ComputesMatMul →
        ((n : ℝ) ^ 2) * Real.log (n : ℝ) ≤ 640 * (C.size : ℝ) * Real.log (2 * c) ∧
        ((n : ℝ) ^ 2) * Real.logb 2 (n : ℝ) / (640 * Real.logb 2 (2 * c)) ≤ (C.size : ℝ)) ∧
      (∀ {q : Nat} (_hq : 1 ≤ q),
        let n : Nat := 2 ^ q
        (∀ (C : MatMulArithCirc ℝ n) (c : ℝ),
          C.WellFormed = true → 1 ≤ c → C.AllSymBounded c → C.ComputesMatMul →
          ((n : ℝ) ^ 2) * (q : ℝ) / (80 * Real.logb 2 (2 * c)) ≤ (C.size : ℝ)) ∧
        (∃ C : MatMulArithCirc ℝ n,
          C.WellFormed = true ∧ C.AllSymBounded 1 ∧ C.ComputesMatMul ∧
          (C.size : ℝ) ≤ 7 * (n : ℝ) ^ (Real.logb 2 7)) ∧
        (∃ C : MatMulArithCirc ℝ n,
          C.WellFormed = true ∧ C.AllSymBounded 1 ∧ C.ComputesMatMul ∧
          C.size ≤ 2 * n ^ 3))) ∧
    -- Pillar 3: Direct Morgenstern (1973) linear vs. Raz (2003) non-linear contrast
    (∀ {q : Nat} (_hq : 1 ≤ q),
      let n : Nat := 2 ^ q
      ((fastWHTCirc ℝ q).size = q * n ∧
        (∀ C : LinFormCirc ℝ n n,
          C.WellFormed = true → C.AllAsymBounded 1 → C.toMatrix = sylvesterHad q →
          q * n ≤ 2 * C.size)) ∧
      ((diagScaleCirc (fun _ : Fin n => ((n : Nat) : ℝ))).size = n ∧
        Matrix.det (diagScaleCirc (fun _ : Fin n => ((n : Nat) : ℝ))).toMatrix =
          (2 : ℝ) ^ (q * n)) ∧
      (∀ (C : MatMulArithCirc ℝ n) (c : ℝ),
        C.WellFormed = true → 1 ≤ c → C.AllSymBounded c → C.ComputesMatMul →
        ((n : ℝ) ^ 2) * Real.log (n : ℝ) ≤ 80 * (C.size : ℝ) * Real.log (2 * c)) ∧
      ((strassenMatMulCircuit q).size : ℝ) ≤ 7 * (n : ℝ) ^ (Real.logb 2 7)) ∧
    -- Pillar 4: Valiant `VP ⊆ VNP`, Permanent in `VNP`, & Grochow–Pitassi `IPS` bridge
    ((∀ (R : Type) [CommRing R] (P : PNP.IdealProofSystem.PolyFamily R),
        PNP.IdealProofSystem.InVP R P → PNP.IdealProofSystem.InVNP R P) ∧
      (∀ (R : Type) [CommRing R], PNP.IdealProofSystem.InVNP R (permanentFamily R)) ∧
      (∀ (R : Type) [CommRing R] (F : ExplicitUnsatCNFFamily),
        (RequiresSuperpolyIPS R F → VNPNotInAlgPolySize R ∧ VPNeVNP R) ∧
        (RequiresSuperpolyPolyDegIPS R F → VPNeVNP R))) ∧
    -- Pillar 5: Algebraic chasms (`VSBR`, `AVKT`, `GKKS`) & Algebraic Natural Proofs barrier
    (((∀ F : PNP.MonotoneAlgebraicCore.PolyFamily, InMVP F → InMVNP F) ∧
        (∃ F : PNP.MonotoneAlgebraicCore.PolyFamily,
          F.IsMonotone ∧ InMVNP F ∧ ¬ InMVP F)) ∧
      (∀ {n : Nat} (C : ArithDAG ℚ n),
        C.WellFormed → ∀ d : Nat, C.toMvPoly.totalDegree ≤ d →
        ∃ C3 : Depth3SPS ℚ n,
          C3.toMvPoly = C.toMvPoly ∧
          C3.HasProdDegreeBound ((C.size + d + 2) ^ (190 * (Nat.sqrt d + 1))) ∧
          C3.size ≤ (C.size + d + 2) ^ (600 * (Nat.sqrt d + 1))) ∧
      (∀ (F : Type) [CommSemiring F] (n d S_vp S_D d_D : Nat),
        SuccinctHittingSet F n d
          (AlgCircuitClass F n S_vp d)
          (AlgCircuitClass F (monomialDim n d) S_D d_D) →
        IsEmpty (AlgNaturalProof F n d
          (AlgCircuitClass F n S_vp d)
          (AlgCircuitClass F (monomialDim n d) S_D d_D)))) ∧
    -- Pillar 6: Algebraic proof-complexity hierarchy (`ExtPC ≤_p IPS_LIN ≤_p IPS` & grand atlas)
    (∀ (R : Type) [CommRing R] [Nontrivial R],
      PSimulates (linearIPSCNFSystem R) (extPCCNFSystem R) ∧
      PSimulates (ipsCNFSystem R) (linearIPSCNFSystem R) ∧
      PSimulates (ipsCNFSystem R) (extPCCNFSystem R)) := by
  have hcore := raz03_core_and_potential_synthesis
  have hbnd := raz03_bounds_and_witnesses_synthesis
  have hips := ips_hierarchy_synthesis
  have hchasm := algebraic_chasm_and_vp_vnp_horizon_atlas
  have hgrand := algebraic_formula_vs_monomial_grand_atlas
  refine ⟨⟨hcore.1, hcore.2.1, hcore.2.2.1, hcore.2.2.2.2⟩,
    ⟨hbnd.1, fun hq => raz03_matmul_sandwich hq⟩,
    fun hq => raz03_vs_morgenstern_contrast hq,
    ⟨fun _ _ _ h => inVP_subset_inVNP h, hips.2.2.2.2.2.1, hips.2.2.2.2.2.2.1⟩,
    ⟨hchasm.1.1, hchasm.2.2.2.2.2.1.2.2.2.2, hchasm.2.2.1.2.1⟩,
    fun R _ _ =>
      let h := hgrand.2.1 R
      ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩⟩

end PNP.MatrixProductLBRaz03Atlas
