/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Nisan91NonCommABPCore
import PNP.HWYNCStructureAndTensorDecompCore
import PNP.CH23NonCommWeightedChainRuleCore
import PNP.CH23BivariateAndMultivarCircuitLBCore
import PNP.CH23OrderedSetSplittingAndKaratsubaTheorem
import PNP.NonCommABPNisan91Atlas
import PNP.AlgebraicGradientAndSuperlinearAtlas
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.AlgebraicNaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Homogeneous Non-Commutative Circuit Lower Bounds Synthesis Atlas

This atlas unifies our four-module formalization of Prerona Chatterjee and Pavel Hrubeš (*CCC 2023*,
*"New Lower Bounds Against Homogeneous Non-Commutative Circuits"*,
`https://doi.org/10.4230/LIPIcs.CCC.2023.13`, 10 pp.) over **every** field `F` (including `𝔽₂`)
with Nisan's non-commutative ABP theory, Baur–Strassen/Strassen/Morgenstern algebraic lower bounds,
and the unconditional and `Peano`-relativized barrier landscape:

1. **Weighted First-Position Chain Rule & Interval-Projection Measure
   (`ch23_weighted_chain_rule_and_interval_measure_pillar`):**
   - Zero-weight chain-rule counterexample and characteristic-`2` leaf-cancellation witness explaining
     why strictly positive weights (`∀ i, 0 < w i`) and semantic zero-gate normalization
     (`toSyntacticWHomogDAG`) are essential.
   - Constructive weighted first-position Baur–Strassen compiler `claim12_wHomog_firstDeriv`
     (`nonInput ≤ 3 * s`, `nonScalar ≤ 2 * s`) and live `HWY.HomogNCCircuit` bridge
     `lemma11_homogNCCircuit_firstDeriv`.
   - Interval-projection measure `μ_ℓ`, subadditivity bound `lemma6_homog_muPoly_le`
     (`μ_ℓ ≤ (ℓ - 1) * s_×` for `ℓ ≥ 2`), live `HWY.HomogNCCircuit` bridge, and `remark7_muPoly_upper_bound`.

2. **Bivariate & Multivariate Superlinear Circuit Lower Bounds
   (`ch23_bivariate_multivar_circuit_lb_pillar`):**
   - `prop8_monomial_sq_lb`: `n^2 ≤ s_×` for `∏_{i,j < n} (x_i x_j)`.
   - **Theorem 1** (`thm1_bivariate_homog_lb`, `thm1_bivariate_homogNCCircuit_lb`): explicit bivariate
     degree-`d` homogeneous polynomial requiring `(d : ℝ) ≤ 2 * log₂ d * s_×` (`Ω(d / log d)`).
   - **Remark 10** (`remark10_multivar_monomial_lb`, `remark10_monomial_ub`): tight `Θ(d log n / log d)`
     single-monomial non-commutative complexity.
   - **Theorem 2** (`thm2_multivar_homog_lb`, `thm2_multivar_homogNCCircuit_lb`): `n - 1 ≤ s_×` at `d = 2`,
     `n * (d - 2) ≤ 2 * s_×` (`3 ≤ d ≤ n`), `n * d ≤ 8 * Nat.clog n d * s_×`, and `Ω(n d log n / log d)`
     for `n < d`.

3. **Ordered Symmetric Polynomials `OS_n^d`: `Θ(n^2)` vs. Subquadratic Karatsuba & `O(n log n)`
   Vandermonde Bounds (`ch23_ordered_sym_quadratic_vs_subquadratic_pillar`):**
   - **Remark 13**, **Theorem 14**, **Theorem 3**: exact characteristic-independent quadratic lower
     bounds `(n - k) * (k - 1) ≤ 2 * s_×` and `n^2 ≤ 20 * s_×` at `d = n / 2` (plus live
     `HWY.HomogNCCircuit` bridges).
   - **Proposition 4a** & **Remark 5**: `O(n^2)` homogeneous DP vs. `O(n)` non-homogeneous
     `∏ (1 + x_i)` vs. `HWY.NCCircuit.homogenize_spec` `Ω(n^3)` homogenization blowup.
   - **Proposition 4b**: pure wire-vector Karatsuba `O(n^{log₂ 3})` (including `ZMod 2` via
     `prop4b_karatsuba_char2_ub`), concrete `3^5 < 2^8` separation `prop4b_karatsuba_separates_homog_centrally`
     against every homogeneous circuit for `OS_n^{n/2}`, and `O(n log n)` non-scalar `Matrix.vandermonde`
     upper bound `prop4b_vandermonde_nonscalar_ub`.

4. **Cross-Landscape Synthesis & Barrier Comparison
   (`homog_noncomm_vs_abp_gradient_and_barriers_atlas`, `homog_noncomm_circuit_lb_grand_capstone`):**
   - Places Chatterjee–Hrubeš homogeneous non-commutative circuit lower bounds alongside Nisan's exact
     `NCABP` rank characterization (`2^n` for `ncDet`, `ncPerm`, and `n^m` for `ncPal`), Baur–Strassen/
     Strassen/Morgenstern commutative algebraic lower bounds, and the unconditional Boolean/algebraic/bounded-
     arithmetic barrier landscape, isolating `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`
     strictly to the final grand capstone combining `GrandBarrierSynthesis`.
-/

namespace PNP.HomogNonCommCircuitLowerBoundsAtlas

open PNP.Nisan91NonCommABPCore
open PNP.HWYNCStructureAndTensorDecompCore
open PNP.CH23NonCommWeightedChainRuleCore
open PNP.CH23BivariateAndMultivarCircuitLBCore
open PNP.CH23OrderedSetSplittingAndKaratsubaTheorem

/-- **Pillar I (Weighted First-Position Chain Rule & Interval Measure):**
Unifies the zero-weight and characteristic-`2` counterexamples, the repaired weighted Baur–Strassen
first-position derivative compiler `claim12_wHomog_firstDeriv`, the live `HWY.HomogNCCircuit` bridge
`lemma11_homogNCCircuit_firstDeriv`, and the interval-projection subadditivity and dimension upper
bounds (`lemma6_homog_muPoly_le`, `lemma6_homogNCCircuit_mu_le`, `remark7_muPoly_upper_bound`). -/
theorem ch23_weighted_chain_rule_and_interval_measure_pillar :
    (∀ (F : Type*) [Field F],
      let w : Fin 2 → Nat := ![0, 1];
      let w' : Fin 3 → Nat := Fin.cases 0 w;
      let vhat : NCPoly F 2 := ncVar F 0 + 1;
      let f' : NCPoly F 3 := ncVar F 0 * ncVar F 2;
      IsWHomogDeg w 0 vhat ∧
      IsWHomogDeg w' 1 f' ∧
      IsWHomogDeg w 1 (substVar0 vhat f') ∧
      firstDeriv (1 : Fin 2) (substVar0 vhat f') ≠
        substVar0 vhat (firstDeriv (2 : Fin 3) f') +
          firstDeriv (1 : Fin 2) vhat * substVar0 vhat (firstDeriv (0 : Fin 3) f')) ∧
    (let C : NCArithDAG (ZMod 2) 2 := ⟨[.var 0, .var 0, .add 0 1]⟩;
      C.WellFormed = true ∧ C.IsHomogCircuit ∧
      C.gates[2]? = some (.add 0 1) ∧ C.evalWire 2 = 0 ∧ NCArithDAG.IsConstNCPoly (C.evalWire 2)) ∧
    (∀ (F : Type*) [Field F] {n : Nat} (w : Fin n → Nat), (∀ i, 0 < w i) →
      ∀ (C : NCArithDAG F n), C.WellFormed = true → C.IsWHomogCircuit w →
      ∀ out < C.gates.length,
        ∃ (C' : NCArithDAG F n) (outs : Fin n → Nat),
          C'.WellFormed = true ∧ C'.IsWHomogCircuit w ∧
          C'.nonInputSize ≤ 3 * C.nonInputSize ∧
          C'.nonScalarSize ≤ 2 * C.nonScalarSize ∧
          ComputesFirstDerivs C' (C.evalWire out) outs) ∧
    (∀ (F : Type*) [Field F] {n d : Nat} (C : HomogNCCircuit F n d),
      ∃ (C' : NCArithDAG F n) (outs : Fin n → Nat),
        C'.WellFormed = true ∧ C'.IsHomogCircuit ∧
        C'.nonInputSize ≤ 3 * NCArithDAG.ncCircuitNonInputSize C.toNCCircuit ∧
        C'.nonScalarSize ≤ 2 * NCArithDAG.ncCircuitNonScalarSize C.toNCCircuit ∧
        ComputesFirstDerivs C' C.toNCCircuit.evalOut outs) ∧
    (∀ (F : Type*) [Field F] {n : Nat} (ℓ : Nat), 2 ≤ ℓ →
      ∀ (C : NCArithDAG F n), C.WellFormed = true → C.IsHomogCircuit →
      ∀ {d : Nat} {f : NCPoly F n}, IsHomogNCPoly d f → C.Computes f →
        muPoly ℓ d f ≤ (ℓ - 1) * C.nonScalarSize) ∧
    (∀ (F : Type*) [Field F] {n d : Nat} (ℓ : Nat), 2 ≤ ℓ →
      ∀ (C : HomogNCCircuit F n d),
        muPoly ℓ d C.toNCCircuit.evalOut ≤
          (ℓ - 1) * NCArithDAG.ncCircuitNonScalarSize C.toNCCircuit) ∧
    (∀ (F : Type*) [Field F] {n d ℓ : Nat} {f : NCPoly F n},
      IsHomogNCPoly d f →
      muPoly ℓ d f ≤ (if ℓ ≤ d then d - ℓ + 1 else 0) ∧ muPoly ℓ d f ≤ n ^ ℓ) :=
  ⟨fun F _ => claim12_zero_weight_chain_rule_counterexample F,
    claim12_char2_leaf_cancellation_witness,
    fun _ _ {_} w hw C hWF hHom out hout => claim12_wHomog_firstDeriv w hw C hWF hHom out hout,
    fun _ _ {_ _} C => lemma11_homogNCCircuit_firstDeriv C,
    fun _ _ {_} ℓ hℓ C hWF hHom {_ _} hf hcomp => lemma6_homog_muPoly_le ℓ hℓ C hWF hHom hf hcomp,
    fun _ _ {_ _} ℓ hℓ C => lemma6_homogNCCircuit_mu_le ℓ hℓ C,
    fun _ _ {_ _ _ _} hf => remark7_muPoly_upper_bound hf⟩

/-- **Pillar II (Bivariate & Multivariate Homogeneous Non-Commutative Lower Bounds):**
Unifies `prop8_monomial_sq_lb`, Theorem 1 (`thm1_bivariate_homog_lb`,
`thm1_bivariate_homogNCCircuit_lb`), Remark 10 (`remark10_multivar_monomial_lb`,
`remark10_monomial_ub`), `orderedSym2_nonScalarSize_lb`, and Theorem 2
(`thm2_multivar_homog_lb`, `thm2_multivar_homogNCCircuit_lb`) over every field `F`. -/
theorem ch23_bivariate_multivar_circuit_lb_pillar :
    (∀ (F : Type*) [Field F] {n : Nat} (C : NCArithDAG F n),
      C.WellFormed = true → C.IsHomogCircuit → C.Computes (sqAllPairsMonomial F n) →
      n * n ≤ C.nonScalarSize) ∧
    (∀ (F : Type*) [Field F] (d : Nat), 2 ≤ d →
      ∃ f : NCPoly F 2, IsHomogNCPoly d f ∧
        ∀ C : NCArithDAG F 2, C.WellFormed = true → C.IsHomogCircuit → C.Computes f →
          (d : ℝ) ≤ 2 * Real.logb 2 (d : ℝ) * (C.nonScalarSize : ℝ) ∧
          (d : ℝ) ≤ 2 * Real.logb 2 (d : ℝ) * (C.nonInputSize : ℝ)) ∧
    (∀ (F : Type*) [Field F] (d : Nat), 2 ≤ d →
      ∃ f : NCPoly F 2, IsHomogNCPoly d f ∧
        ∀ C : HomogNCCircuit F 2 d, C.toNCCircuit.evalOut = f →
          (d : ℝ) ≤ 2 * Real.logb 2 (d : ℝ) *
            (NCArithDAG.ncCircuitNonScalarSize C.toNCCircuit : ℝ)) ∧
    (∀ (F : Type*) [Field F] {n d : Nat}, 2 ≤ n → n ≤ d →
      ∃ f : NCPoly F n, IsHomogNCPoly d f ∧
        ∀ C : NCArithDAG F n, C.WellFormed = true → C.IsHomogCircuit → C.Computes f →
          (n < d → d - Nat.clog n d + 1 ≤ (Nat.clog n d - 1) * C.nonScalarSize) ∧
          (d : ℝ) * (Real.log n / Real.log d) ≤ 2 * (C.nonScalarSize : ℝ)) ∧
    (∀ (F : Type*) [Field F] {n : Nat}, 2 ≤ n →
      ∀ (α : List (Fin n)), 2 ≤ α.length →
        (∀ k : Nat, 1 ≤ k → ∃ C : NCArithDAG F n,
          C.WellFormed = true ∧ C.IsHomogCircuit ∧
          C.nonInputSize ≤ (∑ t ∈ Finset.Ico 2 (k + 1), n ^ t) + α.length / k ∧
          C.Computes (ncMonomial α 1)) ∧
        (∃ C : NCArithDAG F n,
          C.WellFormed = true ∧ C.IsHomogCircuit ∧
          (C.nonInputSize : ℝ) ≤ 6 * (α.length : ℝ) / Real.logb (n : ℝ) (α.length : ℝ) ∧
          C.Computes (ncMonomial α 1))) ∧
    (∀ (F : Type*) [Field F] {n d : Nat}, 2 ≤ n → 2 ≤ d →
      ∃ f : NCPoly F n, IsHomogNCPoly d f ∧
        ∀ C : NCArithDAG F n, C.WellFormed = true → C.IsHomogCircuit → C.Computes f →
          (d = 2 → n - 1 ≤ C.nonScalarSize) ∧
          (3 ≤ d → d ≤ n → n * (d - 2) ≤ 2 * C.nonScalarSize) ∧
          (3 ≤ d → n * d ≤ 8 * Nat.clog n d * C.nonScalarSize) ∧
          (n < d → (n * d : ℝ) * (Real.log n / Real.log d) ≤ 16 * (C.nonScalarSize : ℝ))) ∧
    (∀ (F : Type*) [Field F] {n d : Nat}, 2 ≤ n → 2 ≤ d →
      ∃ f : NCPoly F n, IsHomogNCPoly d f ∧
        ∀ C : HomogNCCircuit F n d, C.toNCCircuit.evalOut = f →
          (d = 2 → n - 1 ≤ NCArithDAG.ncCircuitNonScalarSize C.toNCCircuit) ∧
          (3 ≤ d → d ≤ n → n * (d - 2) ≤ 2 * NCArithDAG.ncCircuitNonScalarSize C.toNCCircuit) ∧
          (3 ≤ d → n * d ≤ 8 * Nat.clog n d * NCArithDAG.ncCircuitNonScalarSize C.toNCCircuit) ∧
          (n < d → (n * d : ℝ) * (Real.log n / Real.log d) ≤
            16 * (NCArithDAG.ncCircuitNonScalarSize C.toNCCircuit : ℝ))) :=
  ⟨fun _ _ {_} C hWF hHom hcomp => prop8_monomial_sq_lb C hWF hHom hcomp,
    fun F _ d hd => thm1_bivariate_homog_lb F d hd,
    fun F _ d hd => thm1_bivariate_homogNCCircuit_lb F d hd,
    fun F _ {_ _} hn hdn => remark10_multivar_monomial_lb F hn hdn,
    fun _ _ {_} hn α hlen => remark10_monomial_ub hn α hlen,
    fun F _ {_ _} hn hd => thm2_multivar_homog_lb F hn hd,
    fun F _ {_ _} hn hd => thm2_multivar_homogNCCircuit_lb F hn hd⟩

/-- **Pillar III (Ordered Symmetric Polynomials `OS_n^d`: Quadratic Lower Bounds vs. Subquadratic
Karatsuba & `O(n log n)` Non-Scalar Upper Bounds):**
Unifies Remark 13, Theorem 14, central `Ω(n^2)` Theorem 3 (with live `HWY.HomogNCCircuit` bridges),
the `O(n^2)` homogeneous DP (`prop4a_orderedSymPoly_homog_ub`), the `O(n)` vs. `Θ(n^2)` vs. `Ω(n^3)`
homogenization gap (`remark5_homogenization_gap`), arbitrary-ring Karatsuba `O(n^{log₂ 3})` (including
explicit `ZMod 2`), the `3^5 < 2^8` strict central separation against every homogeneous circuit, and
the `O(n log n)` non-scalar `Matrix.vandermonde` upper bound. -/
theorem ch23_ordered_sym_quadratic_vs_subquadratic_pillar :
    (∀ (F : Type*) [Field F] {n : Nat}, 2 ≤ n →
      ∀ C : NCArithDAG F n, C.WellFormed = true → C.IsHomogCircuit →
        C.Computes (orderedSymPoly F n 2) → n - 1 ≤ C.nonScalarSize) ∧
    (∀ (F : Type*) [Field F] {n k : Nat}, 1 < k → k < n →
      ∀ C : NCArithDAG F n, C.WellFormed = true → C.IsHomogCircuit →
        C.Computes (orderedSymPoly F n (k + 1)) → (n - k) * (k - 1) ≤ 2 * C.nonScalarSize) ∧
    (∀ (F : Type*) [Field F] {n : Nat}, 4 ≤ n →
      ∀ C : NCArithDAG F n, C.WellFormed = true → C.IsHomogCircuit →
        C.Computes (orderedSymPoly F n (n / 2)) → n * n ≤ 20 * C.nonScalarSize) ∧
    (∀ (F : Type*) [Field F] {n : Nat}, 4 ≤ n →
      ∀ C : HomogNCCircuit F n (n / 2), C.toNCCircuit.evalOut = orderedSymPoly F n (n / 2) →
        n * n ≤ 20 * NCArithDAG.ncCircuitNonScalarSize C.toNCCircuit) ∧
    (∀ (F : Type*) [Semiring F] (n : Nat),
      ∃ C : NCArithDAG F n,
        C.WellFormed = true ∧ C.IsHomogCircuit ∧
        C.nonInputSize ≤ 2 * n * n ∧ C.nonScalarSize ≤ n * n ∧
        C.ComputesFamily (fun d : Fin (n + 1) => orderedSymPoly F n d.val)) ∧
    (∀ (F : Type*) [Field F] {n : Nat} (hn : 4 ≤ n),
      (∃ C_lin : NCCircuit F n,
        C_lin.evalOut = ∑ d : Fin (n + 1), orderedSymPoly F n d.val ∧
        NCArithDAG.ncCircuitNonInputSize C_lin ≤ 2 * n ∧
        let d := n / 2;
        let C_hom := C_lin.homogenize (by omega) d (by omega);
        C_hom.toNCCircuit.evalOut = orderedSymPoly F n d ∧
        C_hom.size = (d + 2) + C_lin.size * (d + 1) * (2 * d + 1) ∧
        n * n * n ≤ 4 * C_hom.size) ∧
      (∃ C_dp : NCArithDAG F n,
        C_dp.WellFormed = true ∧ C_dp.IsHomogCircuit ∧
        C_dp.nonInputSize ≤ 2 * n * n ∧ C_dp.nonScalarSize ≤ n * n ∧
        C_dp.ComputesFamily (fun d : Fin (n + 1) => orderedSymPoly F n d.val)) ∧
      (∀ C_h : NCArithDAG F n, C_h.WellFormed = true → C_h.IsHomogCircuit →
        C_h.Computes (orderedSymPoly F n (n / 2)) → n * n ≤ 20 * C_h.nonScalarSize)) ∧
    (∀ (F : Type*) [Ring F] {n : Nat}, 1 ≤ n →
      ∃ C : NCArithDAG F n,
        C.WellFormed = true ∧
        (C.nonInputSize : ℝ) ≤ 117 * (n : ℝ) ^ Real.logb 2 3 ∧
        C.ComputesFamily (fun d : Fin (n + 1) => orderedSymPoly F n d.val)) ∧
    (∀ {n : Nat}, 1 ≤ n →
      ∃ C : NCArithDAG (ZMod 2) n,
        C.WellFormed = true ∧
        (C.nonInputSize : ℝ) ≤ 117 * (n : ℝ) ^ Real.logb 2 3 ∧
        C.ComputesFamily (fun d : Fin (n + 1) => orderedSymPoly (ZMod 2) n d.val)) ∧
    (∀ (F : Type*) [Field F] {s : Nat}, 5 ≤ s →
      3 ^ 5 < 2 ^ 8 ∧
      let n : Nat := 2 ^ (5 * s);
      ∃ C_nonhomog : NCArithDAG F n,
        C_nonhomog.WellFormed = true ∧
        C_nonhomog.nonInputSize ≤ 39 * 3 ^ (5 * s) ∧
        C_nonhomog.ComputesFamily (fun d : Fin (n + 1) => orderedSymPoly F n d.val) ∧
        ∀ C_homog : NCArithDAG F n,
          C_homog.WellFormed = true → C_homog.IsHomogCircuit →
          C_homog.Computes (orderedSymPoly F n (n / 2)) →
          C_nonhomog.nonInputSize < C_homog.nonScalarSize ∧
          C_nonhomog.nonInputSize < C_homog.nonInputSize) ∧
    (∀ (F : Type*) [Field F] {n : Nat}, 1 ≤ n → (Fin (n + 1) ↪ F) →
      ∃ C : NCArithDAG F n,
        C.WellFormed = true ∧
        C.nonScalarSize ≤ n * Nat.clog 2 n + 2 * n ∧
        C.ComputesFamily (fun d : Fin (n + 1) => orderedSymPoly F n d.val)) :=
  ⟨fun _ _ {_} hn C hWF hHom hcomp => remark13_orderedSymPoly_deg2_lb hn C hWF hHom hcomp,
    fun _ _ {_ _} hk1 hkn C hWF hHom hcomp => thm14_orderedSymPoly_lb hk1 hkn C hWF hHom hcomp,
    fun _ _ {_} hn C hWF hHom hcomp => thm3_central_orderedSymPoly_quadratic_lb hn C hWF hHom hcomp,
    fun _ _ {_} hn C hev => thm3_central_orderedSymPoly_homogNCCircuit_lb hn C hev,
    fun F _ n => prop4a_orderedSymPoly_homog_ub F n,
    fun F _ {_} hn => remark5_homogenization_gap F hn,
    fun F _ {_} hn => prop4b_karatsuba_ub F hn,
    fun {_} hn => prop4b_karatsuba_char2_ub hn,
    fun F _ {_} hs => prop4b_karatsuba_separates_homog_centrally F hs,
    fun _ _ {_} hn pts => prop4b_vandermonde_nonscalar_ub hn pts⟩

/-- **Cross-Landscape Unconditional Synthesis (Zero `Peano` Consistency Assumption):**
Places the full three-pillar Chatterjee–Hrubeš homogeneous non-commutative circuit theory alongside:
1. Nisan's exact non-commutative ABP/formula rank characterization and `2^n` `ncDet`/`ncPerm` lower
   bounds (`PNP.NonCommABPNisan91Atlas.noncomm_abp_nisan91_atlas`);
2. Baur–Strassen reverse-mode algebraic gradient, Strassen `Ω(n log n)`, Morgenstern `Θ(N log N)`,
   and Valiant `VP` vs. `VNP` chasm triggers
   (`PNP.AlgebraicGradientAndSuperlinearAtlas.algebraic_gradient_superlinear_landscape_atlas`);
3. The unconditional relativization, Boolean natural-proofs, and algebrization barriers
   (`PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis`);
4. The unconditional algebraic natural proofs barrier, win–win dichotomy, and `ZMod p` density
   (`PNP.AlgebraicNaturalProofsBarrier.five_barriers_p_vs_np_and_vp_synthesis`);
5. Pich's unconditional `V⁰` witnessing impossibility and `VTC⁰` / `VNC¹` collapse
   (`PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast`).

Notice this theorem requires **no** consistency axiom (`Peano` consistency is isolated exclusively to
`homog_noncomm_circuit_lb_grand_capstone` below). -/
theorem homog_noncomm_vs_abp_gradient_and_barriers_atlas :
    -- I. Chatterjee–Hrubeš (*CCC '23*) Weighted Chain Rule & Interval Measure Pillar
    (∀ (F : Type*) [Field F] {n : Nat} (w : Fin n → Nat), (∀ i, 0 < w i) →
      ∀ (C : NCArithDAG F n), C.WellFormed = true → C.IsWHomogCircuit w →
      ∀ out < C.gates.length,
        ∃ (C' : NCArithDAG F n) (outs : Fin n → Nat),
          C'.WellFormed = true ∧ C'.IsWHomogCircuit w ∧
          C'.nonInputSize ≤ 3 * C.nonInputSize ∧
          C'.nonScalarSize ≤ 2 * C.nonScalarSize ∧
          ComputesFirstDerivs C' (C.evalWire out) outs) ∧
    -- II. Chatterjee–Hrubeš Bivariate `Ω(d / log d)` & Multivariate `Ω(n d log n / log d)` Pillars
    (∀ (F : Type*) [Field F] (d : Nat), 2 ≤ d →
      ∃ f : NCPoly F 2, IsHomogNCPoly d f ∧
        ∀ C : HomogNCCircuit F 2 d, C.toNCCircuit.evalOut = f →
          (d : ℝ) ≤ 2 * Real.logb 2 (d : ℝ) *
            (NCArithDAG.ncCircuitNonScalarSize C.toNCCircuit : ℝ)) ∧
    (∀ (F : Type*) [Field F] {n d : Nat}, 2 ≤ n → 2 ≤ d →
      ∃ f : NCPoly F n, IsHomogNCPoly d f ∧
        ∀ C : HomogNCCircuit F n d, C.toNCCircuit.evalOut = f →
          (d = 2 → n - 1 ≤ NCArithDAG.ncCircuitNonScalarSize C.toNCCircuit) ∧
          (3 ≤ d → d ≤ n → n * (d - 2) ≤ 2 * NCArithDAG.ncCircuitNonScalarSize C.toNCCircuit) ∧
          (3 ≤ d → n * d ≤ 8 * Nat.clog n d * NCArithDAG.ncCircuitNonScalarSize C.toNCCircuit) ∧
          (n < d → (n * d : ℝ) * (Real.log n / Real.log d) ≤
            16 * (NCArithDAG.ncCircuitNonScalarSize C.toNCCircuit : ℝ))) ∧
    -- III. Ordered Symmetric `OS_n^d`: `Ω(n^2)` Homog vs. `O(n^{log₂ 3})` Karatsuba & `O(n log n)` Vandermonde
    (∀ (F : Type*) [Field F] {s : Nat}, 5 ≤ s →
      3 ^ 5 < 2 ^ 8 ∧
      let n : Nat := 2 ^ (5 * s);
      ∃ C_nonhomog : NCArithDAG F n,
        C_nonhomog.WellFormed = true ∧
        C_nonhomog.nonInputSize ≤ 39 * 3 ^ (5 * s) ∧
        C_nonhomog.ComputesFamily (fun d : Fin (n + 1) => orderedSymPoly F n d.val) ∧
        ∀ C_homog : NCArithDAG F n,
          C_homog.WellFormed = true → C_homog.IsHomogCircuit →
          C_homog.Computes (orderedSymPoly F n (n / 2)) →
          C_nonhomog.nonInputSize < C_homog.nonScalarSize ∧
          C_nonhomog.nonInputSize < C_homog.nonInputSize) ∧
    (∀ (F : Type*) [Field F] {n : Nat}, 1 ≤ n → (Fin (n + 1) ↪ F) →
      ∃ C : NCArithDAG F n,
        C.WellFormed = true ∧
        C.nonScalarSize ≤ n * Nat.clog 2 n + 2 * n ∧
        C.ComputesFamily (fun d : Fin (n + 1) => orderedSymPoly F n d.val)) ∧
    -- IV. Nisan (1991) Exact `NCABP` `2^n` Det/Perm & `n^m` Palindrome Characterization
    (∀ (F : Type) [Field F] (n : Nat),
      (∀ B : NCABP F (n * n) n,
        B.evalPoly = PNP.Nisan91ExpDetPermLowerBoundTheorem.ncDet F n → 2 ^ n ≤ B.totalSize) ∧
      (∀ B : NCABP F (n * n) n,
        B.evalPoly = PNP.Nisan91ExpDetPermLowerBoundTheorem.ncPerm F n → 2 ^ n ≤ B.totalSize) ∧
      (PNP.Nisan91ExactRankCharCore.minNCABPSize F n
          (PNP.Nisan91ExpDetPermLowerBoundTheorem.ncDet F n) = 2 ^ n ∧
        PNP.Nisan91ExactRankCharCore.minNCABPSize F n
          (PNP.Nisan91ExpDetPermLowerBoundTheorem.ncPerm F n) = 2 ^ n)) ∧
    -- V. Commutative Baur–Strassen Reverse-Mode Gradient & Unconditional `Ω(n log n)` Bounds
    ((∀ {R : Type} [CommRing R] {n : Nat} (C : PNP.BaurStrassenReverseGradientCore.LinArithDAG R n),
        C.WellFormed = true →
        let G := PNP.BaurStrassenReverseGradientCore.gradCircuit C;
        G.WellFormed = true ∧ G.size ≤ 5 * C.size ∧ G.multCost ≤ 3 * C.multCost ∧
        G.toMvPolyVec 0 = C.toMvPoly ∧
        (∀ i : Fin n, G.toMvPolyVec i.succ = MvPolynomial.pderiv i C.toMvPoly)) ∧
      (∀ {F : Type} [Field F] [CharZero F] {n : Nat}, 1 ≤ n →
        ∀ (C : PNP.IdealProofSystem.AlgCircuit F n), C.WellFormed = true →
        C.toMvPoly = ∑ i : Fin n, MvPolynomial.X i ^ (n + 1) →
        (n : ℝ) * Real.logb 2 n ≤ 3 * (C.size : ℝ))) ∧
    -- VI. Unconditional Relativization, Boolean/Algebraic Natural Proofs, Algebrization & Bounded Arithmetic
    ((∀ {S invDenom : Nat → Nat} (F_prf : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F_prf invDenom →
        ∀ P_b : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P_b ∧
              PNP.NaturalProofsBarrier.LargeDensity P_b invDenom ∧
              PNP.NaturalProofsBarrier.UsefulAgainstBitSize P_b S)) ∧
      (∀ (F : Type) [CommSemiring F] (n d S_vp S_D d_D : Nat),
        PNP.AlgebraicNaturalProofs.SuccinctHittingSet F n d
          (PNP.AlgebraicNaturalProofsCore.AlgCircuitClass F n S_vp d)
          (PNP.AlgebraicNaturalProofsCore.AlgCircuitClass F
            (PNP.AlgebraicNaturalProofsCore.monomialDim n d) S_D d_D) →
        IsEmpty (PNP.AlgebraicNaturalProofs.AlgNaturalProof F n d
          (PNP.AlgebraicNaturalProofsCore.AlgCircuitClass F n S_vp d)
          (PNP.AlgebraicNaturalProofsCore.AlgCircuitClass F
            (PNP.AlgebraicNaturalProofsCore.monomialDim n d) S_D d_D))) ∧
      (∀ L : List Bool → Bool,
        PNP.OracleComplexityClasses.InNPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L →
        PNP.OracleComplexityClasses.InPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L) ∧
      (∀ (lenTerm : PNP.ParisWilkieAC0FregeIndependence.NumTerm)
          (fBit : PNP.ParisWilkieAC0FregeIndependence.SigmaB0Form),
        (∀ n : Nat,
          let N := n + (5 * n + 1) + 2 +
            PNP.SecondOrderBoundedArith.circuitEncLen n (5 * n + 1);
          n + (5 * n + 1) ≤ lenTerm.evalLen (fun _ => 0)
            (PNP.ParisWilkieAC0FregeIndependence.singleLen N)) →
        IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
          [.bExStr 1 lenTerm (PNP.PichVTC0AndVNC1Unprovability.witnessedCircuitLBMatrix fBit)]))) := by
  have hnisan := PNP.NonCommABPNisan91Atlas.noncomm_abp_nisan91_atlas
  have hgrad := PNP.AlgebraicGradientAndSuperlinearAtlas.algebraic_gradient_superlinear_landscape_atlas
  have halg := PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis
  have hanp := PNP.AlgebraicNaturalProofs.five_barriers_p_vs_np_and_vp_synthesis
  have hpich := PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast
  refine ⟨fun _ _ {_} w hw C hWF hHom out hout => claim12_wHomog_firstDeriv w hw C hWF hHom out hout,
    fun F _ d hd => thm1_bivariate_homogNCCircuit_lb F d hd,
    fun F _ {_ _} hn hd => thm2_multivar_homogNCCircuit_lb F hn hd,
    fun F _ {_} hs => prop4b_karatsuba_separates_homog_centrally F hs,
    fun _ _ {_} hn pts => prop4b_vandermonde_nonscalar_ub hn pts,
    ?_, ?_, ?_⟩
  · intro F _ n
    have hn := hnisan.2.2.1 F n
    exact ⟨hn.2.1, hn.2.2.1, hn.2.2.2.2.2.1⟩
  · exact ⟨hgrad.1.1, hgrad.2.1.2.1⟩
  · exact ⟨halg.2.1.1, hanp.2.2.2.2.1, halg.2.2.2.2.1, hpich.2.1⟩

/-- **Grand Capstone — Homogeneous Non-Commutative Circuit Lower Bounds & Full Barrier Synthesis
(Sole Theorem Using `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`):**
Combines all three Chatterjee–Hrubeš homogeneous non-commutative circuit pillars (`Prop 4a`, `Prop 4b`,
`Remark 5/7/10/13`, `Claim 12`, `Lemma 6/11`, `Theorem 1/2/3/14`, and live `HWY.HomogNCCircuit`
bridges) with the unconditional algebraic/bounded-arithmetic synthesis AND the `Peano`-consistent
four-barrier and non-extensional counterexample synthesis
(`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem homog_noncomm_circuit_lb_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ (F : Type*) [Field F] {n d : Nat}, 2 ≤ n → 2 ≤ d →
      ∃ f : NCPoly F n, IsHomogNCPoly d f ∧
        ∀ C : HomogNCCircuit F n d, C.toNCCircuit.evalOut = f →
          (d = 2 → n - 1 ≤ NCArithDAG.ncCircuitNonScalarSize C.toNCCircuit) ∧
          (3 ≤ d → d ≤ n → n * (d - 2) ≤ 2 * NCArithDAG.ncCircuitNonScalarSize C.toNCCircuit) ∧
          (3 ≤ d → n * d ≤ 8 * Nat.clog n d * NCArithDAG.ncCircuitNonScalarSize C.toNCCircuit) ∧
          (n < d → (n * d : ℝ) * (Real.log n / Real.log d) ≤
            16 * (NCArithDAG.ncCircuitNonScalarSize C.toNCCircuit : ℝ))) ∧
    (∀ (F : Type*) [Field F] {s : Nat}, 5 ≤ s →
      3 ^ 5 < 2 ^ 8 ∧
      let n : Nat := 2 ^ (5 * s);
      ∃ C_nonhomog : NCArithDAG F n,
        C_nonhomog.WellFormed = true ∧
        C_nonhomog.nonInputSize ≤ 39 * 3 ^ (5 * s) ∧
        C_nonhomog.ComputesFamily (fun d : Fin (n + 1) => orderedSymPoly F n d.val) ∧
        ∀ C_homog : NCArithDAG F n,
          C_homog.WellFormed = true → C_homog.IsHomogCircuit →
          C_homog.Computes (orderedSymPoly F n (n / 2)) →
          C_nonhomog.nonInputSize < C_homog.nonScalarSize ∧
          C_nonhomog.nonInputSize < C_homog.nonInputSize) ∧
    (∀ {n : Nat}, 1 ≤ n →
      ∃ C : NCArithDAG (ZMod 2) n,
        C.WellFormed = true ∧
        (C.nonInputSize : ℝ) ≤ 117 * (n : ℝ) ^ Real.logb 2 3 ∧
        C.ComputesFamily (fun d : Fin (n + 1) => orderedSymPoly (ZMod 2) n d.val)) ∧
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4 ∧
      (∀ q : PNP.BinaryMachine.Word,
        PNP.OracleCounterexample.counterexampleOracle q = PNP.CircuitClosureOracle.bstar q) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
      (∀ (p : PNP.BinaryMachine.Program) (x : PNP.BinaryMachine.Word) (m T : Nat),
        20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
          (PNP.SATCertificate.compileTableauFormula p x m T)).card ∧
        200 * T ^ 4 ≤ (PNP.SATCertificate.compileTableauWord p x m T).length) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
          False)) := by
  have hgb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨fun F _ {_ _} hn hd => thm2_multivar_homogNCCircuit_lb F hn hd,
    fun F _ {_} hs => prop4b_karatsuba_separates_homog_centrally F hs,
    fun {_} hn => prop4b_karatsuba_char2_ub hn,
    hgb.1.1, hgb.2.2.1.1, hgb.2.2.2.1⟩

end PNP.HomogNonCommCircuitLowerBoundsAtlas
