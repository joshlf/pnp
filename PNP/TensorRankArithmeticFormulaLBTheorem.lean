/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ExtendedSetMultilinearSynRankCore
import PNP.MultilinearFormulaAndLogProdCore
import PNP.HK71BilinearTensorRankCore
import PNP.AlgebraicChasmAndVPBarrierAtlas
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Tensor-Rank Lower Bounds Imply Superpolynomial General `{+, *}` Arithmetic Formula Lower Bounds

This top-level theorem module proves Ran Raz's main superpolynomial lower bound theorem
(*STOC* 2010, `doi:10.1145/1806689.1806780`; *J. ACM* **60**(6), Art. 40, 2013,
`doi:10.1145/2535928`) connecting high-rank explicit order-`r` tensors (`r ≤ O(log n / log log n)`)
to superpolynomial size lower bounds for general unrestricted `{+, *}` arithmetic formulas, and
bridges the result to the repository's algebraic circuit and complexity-barrier frameworks:

1. **General Formula Lower Bounds from Explicit Tensor Rank (`Section 1`):**
   - `raz13_sublog_regime_size_bound` proves that in the sublogarithmic order regime
     `r * ceilLog2 (4 * d * ceilLog2 n + 2) ≤ Nat.log 2 n` (`1 ≤ r ≤ n`, `2 ≤ n`), any
     `ArithFormula R (r * n)` of leaf size `≤ (r * n) ^ d` compiles via centroid balancing and
     top-down set-multilinearization to an `SMFormula` of leaf size `≤ n ^ (4 * d + 2)`.
   - `raz13_log_div_loglog_regime_witness` proves constructively that this `Θ(log n / log log n)`
     regime is non-vacuous for every polynomial degree `d` and arbitrary target order `r₀`.
   - `raz13_explicit_formula_lb_of_high_tensor_rank` and `raz13_main_superpoly_formula_lb_of_tensor_rank`
     deduce that explicit order-`r` tensors of rank `> n ^ (r - r / 2 ^ (8 * d + 6))` (in
     particular `n ^ (r - o(r))`) require superpolynomial general `{+, *}` arithmetic formula
     size `(r * n) ^ d < F.leafSize` (and `< F.nodeSize`).
2. **Algebraic Formula, Multilinear Formula, and `HK71` Order-3 Tensor Bridges (`Section 2`):**
   - `rawMLFormulaToArithFormula` embeds `MultilinearFormulaAndLogProdCore.RawMLFormula` and
     `MultilinearFormula` into `ArithFormula` with `leafSize ≤ Φ.size`, lifting Raz's general
     `{+, *}` formula lower bound directly onto `RawMLFormula` / `MultilinearFormula` and pairing
     with `raz_log_product_decomposition`.
   - `arithCircToArithFormula` and `arithFormulaToArithCirc` establish an exact bijection between
     `ArithCirc` (`AlgebraicNaturalProofsCore`) and `ArithFormula` (`nodeSize = size`).
   - `tensor3ToOrder3Tensor` and `bilinearRank_eq_orderRTensorRank` prove exact equality between
     `HK71BilinearTensorRankCore.bilinearRank` and `orderRTensorRank` at `r = 3`, contrasting
     constant-order `matMulTensor` with the growing-order `Θ(log n / log log n)` regime.
   - `bridge_algebraic_chasm_and_vp_vnp` links `AlgCircuit` / `ArithDAG` depth-reduction chasms
     and conditional `VP ≠ VNP` triggers from `PNP.AlgebraicChasmAndVPBarrierAtlas`.
3. **Complexity-Barrier Synthesis & Isolated `Peano` Capstone (`Section 3`):**
   - `bridge_four_peano_free_complexity_barriers` and
     `raz13_tensor_rank_arithmetic_formula_lb_atlas` assemble all unconditional results and all
     four Peano-free complexity barriers (`AlgebrizationBarrier`, `NaturalProofsBarrier`,
     `PichVTC0AndVNC1Unprovability`, and `GrandBarrierSynthesis`).
   - `raz13_tensor_rank_arithmetic_formula_peano_capstone` is the **sole** declaration assuming
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.
-/

namespace PNP.TensorRankArithmeticFormulaLBTheorem

open scoped BigOperators
open PNP.ArithmeticFormulaCentroidBalancingCore
open PNP.FormulaHomogenizationAndSetMultilitCore
open PNP.ExtendedSetMultilinearSynRankCore
open PNP.MultilinearFormulaAndLogProdCore
open PNP.AlgebraicNaturalProofsCore
open PNP.HK71BilinearTensorRankCore
open PNP.AlgebraicChasmAndVPBarrierAtlas

/-! ## Section 1: Raz (2013) Sublogarithmic Regime & Superpolynomial Formula Lower Bound -/

/-- **General `{+, *}` Tensor-Rank Upper Bound (`raz13_general_arithFormula_tensorRank_ub`):**
If a general `{+, *}` formula `F : ArithFormula R (r * n)` computes `polyOfTensor A` (`1 ≤ r`,
`2 ≤ n`) and `(2 * ceilLog2 F.leafSize + 2) ^ r * (2 * F.leafSize ^ 2) ≤ n ^ c`, then
`orderRTensorRank A ≤ n ^ (r - r / 2 ^ (2 * c + 2))`. -/
theorem raz13_general_arithFormula_tensorRank_ub {R : Type*} [CommSemiring R]
    {r n c : Nat} (hr : 1 ≤ r) (hn : 2 ≤ n) (A : OrderRTensor R r n)
    (F : ArithFormula R (r * n)) (hpol : F.toMvPoly = polyOfTensor A)
    (hsz : (2 * ceilLog2 F.leafSize + 2) ^ r * (2 * F.leafSize ^ 2) ≤ n ^ c) :
    (orderRTensorRank A : ℝ) ≤ (n : ℝ) ^ ((r : ℝ) - (r : ℝ) / (2 : ℝ) ^ (2 * c + 2)) :=
  raz_thm5_arithFormula_tensorRank_ub hr hn A F hpol hsz

/-- **Sublogarithmic `r ≤ O(log n / log log n)` Size-Collapse Bound
(`raz13_sublog_regime_size_bound`):**
Whenever `1 ≤ r`, `r ≤ n`, `2 ≤ n`, `F.leafSize ≤ (r * n) ^ d`, and
`r * ceilLog2 (4 * d * ceilLog2 n + 2) ≤ Nat.log 2 n`, the balanced set-multilinearization
envelope `(2 * ceilLog2 F.leafSize + 2) ^ r * (2 * F.leafSize ^ 2)` is bounded by `n ^ (4 * d + 2)`. -/
theorem raz13_sublog_regime_size_bound {R : Type*} {r n d : Nat}
    (hr : 1 ≤ r) (hrn : r ≤ n) (hn : 2 ≤ n) (F : ArithFormula R (r * n))
    (hF : F.leafSize ≤ (r * n) ^ d)
    (hreg : r * ceilLog2 (4 * d * ceilLog2 n + 2) ≤ Nat.log 2 n) :
    (2 * ceilLog2 F.leafSize + 2) ^ r * (2 * F.leafSize ^ 2) ≤ n ^ (4 * d + 2) := by
  have _ := hr
  have hrn_sq : r * n ≤ n ^ 2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul_right n hrn
  have hF_n : F.leafSize ≤ n ^ (2 * d) := by
    calc
      F.leafSize ≤ (r * n) ^ d := hF
      _ ≤ (n ^ 2) ^ d := Nat.pow_le_pow_left hrn_sq d
      _ = n ^ (2 * d) := (Nat.pow_mul n 2 d).symm
  have hcl_F : ceilLog2 F.leafSize ≤ 2 * d * ceilLog2 n :=
    (ceilLog2_mono hF_n).trans (ceilLog2_pow_le n (2 * d))
  have hcl_2 : 2 * ceilLog2 F.leafSize ≤ 4 * d * ceilLog2 n := by
    calc
      2 * ceilLog2 F.leafSize ≤ 2 * (2 * d * ceilLog2 n) := Nat.mul_le_mul_left 2 hcl_F
      _ = 4 * d * ceilLog2 n := by ring
  have hbase : 2 * ceilLog2 F.leafSize + 2 ≤ 4 * d * ceilLog2 n + 2 := by omega
  have hpow_pref : (2 * ceilLog2 F.leafSize + 2) ^ r ≤ n := by
    calc
      (2 * ceilLog2 F.leafSize + 2) ^ r
          ≤ (4 * d * ceilLog2 n + 2) ^ r := Nat.pow_le_pow_left hbase r
      _ ≤ (2 ^ ceilLog2 (4 * d * ceilLog2 n + 2)) ^ r :=
          Nat.pow_le_pow_left (le_pow_ceilLog2 _) r
      _ = 2 ^ (ceilLog2 (4 * d * ceilLog2 n + 2) * r) := (Nat.pow_mul 2 _ r).symm
      _ = 2 ^ (r * ceilLog2 (4 * d * ceilLog2 n + 2)) := by rw [Nat.mul_comm]
      _ ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right (by omega) hreg
      _ ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hF_sq : F.leafSize ^ 2 ≤ n ^ (4 * d) := by
    calc
      F.leafSize ^ 2 ≤ (n ^ (2 * d)) ^ 2 := Nat.pow_le_pow_left hF_n 2
      _ = n ^ (4 * d) := by rw [← Nat.pow_mul]; congr 1; omega
  have hF_quad : 2 * F.leafSize ^ 2 ≤ n ^ (4 * d + 1) := by
    calc
      2 * F.leafSize ^ 2 ≤ n * n ^ (4 * d) := Nat.mul_le_mul hn hF_sq
      _ = n ^ (4 * d) * n := Nat.mul_comm _ _
      _ = n ^ (4 * d + 1) := (Nat.pow_succ n (4 * d)).symm
  calc
    (2 * ceilLog2 F.leafSize + 2) ^ r * (2 * F.leafSize ^ 2)
        ≤ n * n ^ (4 * d + 1) := Nat.mul_le_mul hpow_pref hF_quad
    _ = n ^ (4 * d + 1) * n := Nat.mul_comm _ _
    _ = n ^ (4 * d + 2) := (Nat.pow_succ n (4 * d + 1)).symm

private theorem two_mul_sq_le_two_pow : ∀ m : Nat, 8 ≤ m → 2 * m ^ 2 ≤ 2 ^ m
  | 0, hm => by omega
  | 1, hm => by omega
  | 2, hm => by omega
  | 3, hm => by omega
  | 4, hm => by omega
  | 5, hm => by omega
  | 6, hm => by omega
  | 7, hm => by omega
  | 8, _ => by decide
  | m + 9, _ => by
      have ih := two_mul_sq_le_two_pow (m + 8) (by omega)
      have hsq : 4 * (m + 8) + 2 ≤ (m + 8) ^ 2 := by
        have h8 : 8 * (m + 8) ≤ (m + 8) * (m + 8) := Nat.mul_le_mul_right (m + 8) (by omega)
        rw [Nat.pow_two]
        omega
      calc
        2 * (m + 9) ^ 2 = 2 * (m + 8) ^ 2 + (4 * (m + 8) + 2) := by ring
        _ ≤ 2 * (m + 8) ^ 2 + (m + 8) ^ 2 := Nat.add_le_add_left hsq _
        _ ≤ 2 * (m + 8) ^ 2 + 2 * (m + 8) ^ 2 := by omega
        _ ≤ 2 ^ (m + 8) + 2 ^ (m + 8) := Nat.add_le_add ih ih
        _ = 2 ^ (m + 9) := by rw [Nat.pow_succ]; ring

/-- **Constructive Non-Vacuity of the `Θ(log n / log log n)` Regime
(`raz13_log_div_loglog_regime_witness`):**
For every polynomial degree `d : Nat` and minimum tensor order `r₀ : Nat`, there exist `r, n : Nat`
such that `r₀ ≤ r`, `1 ≤ r`, `r ≤ n`, `2 ≤ n`, and
`r * ceilLog2 (4 * d * ceilLog2 n + 2) ≤ Nat.log 2 n`. -/
theorem raz13_log_div_loglog_regime_witness (d r₀ : Nat) :
    ∃ r n : Nat,
      r₀ ≤ r ∧ 1 ≤ r ∧ r ≤ n ∧ 2 ≤ n ∧
      r * ceilLog2 (4 * d * ceilLog2 n + 2) ≤ Nat.log 2 n := by
  let k := ceilLog2 (4 * d + 2)
  let M := max (max r₀ k) 8
  let E := 2 ^ M
  let n := 2 ^ E
  let r := E / (2 * M)
  have hM8 : 8 ≤ M := le_max_right _ _
  have hr₀M : r₀ ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hkM : k ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have h2M_pos : 0 < 2 * M := by omega
  have hM_sq : 2 * M ^ 2 ≤ E := two_mul_sq_le_two_pow M hM8
  have hM_sq' : M * (2 * M) ≤ E := by
    rw [show M * (2 * M) = 2 * M ^ 2 by ring]
    exact hM_sq
  have hr₀_mul : r₀ * (2 * M) ≤ E :=
    (Nat.mul_le_mul_right (2 * M) hr₀M).trans hM_sq'
  have hr₀_le : r₀ ≤ r := (Nat.le_div_iff_mul_le h2M_pos).mpr hr₀_mul
  have hM_le_r : M ≤ r := (Nat.le_div_iff_mul_le h2M_pos).mpr hM_sq'
  have hr_pos : 1 ≤ r := le_trans (by omega : 1 ≤ M) hM_le_r
  have hE_pos : 1 ≤ E := Nat.one_le_pow M 2 (by omega)
  have hEn : E ≤ n := Nat.lt_pow_self (by omega : 1 < 2) |>.le
  have hrn : r ≤ n := (Nat.div_le_self E (2 * M)).trans hEn
  have hn2 : 2 ≤ n := by
    calc
      2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ E := Nat.pow_le_pow_right (by omega) hE_pos
  have hcl_n : ceilLog2 n ≤ E := ceilLog2_le_of_le_pow (le_refl n)
  have hlog_n : Nat.log 2 n = E := Nat.log_pow (by omega : 1 < 2) E
  have h4d_pow : 4 * d + 2 ≤ 2 ^ k := le_pow_ceilLog2 (4 * d + 2)
  have harg_le : 4 * d * ceilLog2 n + 2 ≤ 2 ^ (2 * M) := by
    calc
      4 * d * ceilLog2 n + 2 ≤ 4 * d * E + 2 := by
          exact Nat.add_le_add_right (Nat.mul_le_mul_left (4 * d) hcl_n) 2
      _ ≤ 4 * d * E + 2 * E := Nat.add_le_add_left (by omega) _
      _ = (4 * d + 2) * E := (Nat.add_mul (4 * d) 2 E).symm
      _ ≤ 2 ^ k * 2 ^ M := Nat.mul_le_mul_right E h4d_pow
      _ = 2 ^ (k + M) := (Nat.pow_add 2 k M).symm
      _ ≤ 2 ^ (2 * M) := Nat.pow_le_pow_right (by omega) (by omega)
  have hcl_arg : ceilLog2 (4 * d * ceilLog2 n + 2) ≤ 2 * M :=
    ceilLog2_le_of_le_pow harg_le
  have hreg : r * ceilLog2 (4 * d * ceilLog2 n + 2) ≤ Nat.log 2 n := by
    calc
      r * ceilLog2 (4 * d * ceilLog2 n + 2)
          ≤ r * (2 * M) := Nat.mul_le_mul_left r hcl_arg
      _ ≤ E := Nat.div_mul_le_self E (2 * M)
      _ = Nat.log 2 n := hlog_n.symm
  exact ⟨r, n, hr₀_le, hr_pos, hrn, hn2, hreg⟩

/-- **Raz (2013) Explicit Tensor-Rank Formula Lower Bound
(`raz13_explicit_formula_lb_of_high_tensor_rank`):**
For any commutative semiring `R`, parameters `r, n, d : Nat` in the sublogarithmic order regime
`r * ceilLog2 (4 * d * ceilLog2 n + 2) ≤ Nat.log 2 n` (`1 ≤ r ≤ n`, `2 ≤ n`), and any order-`r`
tensor `A : OrderRTensor R r n` satisfying
`(n : ℝ) ^ (r - r / 2 ^ (8 * d + 6)) < (orderRTensorRank A : ℝ)`, every general `{+, *}`
arithmetic formula `F : ArithFormula R (r * n)` computing `polyOfTensor A` MUST satisfy
`(r * n) ^ d < F.leafSize` and `(r * n) ^ d < F.nodeSize`. -/
theorem raz13_explicit_formula_lb_of_high_tensor_rank {R : Type*} [CommSemiring R]
    {r n d : Nat} (hr : 1 ≤ r) (hrn : r ≤ n) (hn : 2 ≤ n)
    (A : OrderRTensor R r n)
    (hreg : r * ceilLog2 (4 * d * ceilLog2 n + 2) ≤ Nat.log 2 n)
    (hrank : (n : ℝ) ^ ((r : ℝ) - (r : ℝ) / (2 : ℝ) ^ (8 * d + 6)) < (orderRTensorRank A : ℝ))
    (F : ArithFormula R (r * n)) (hpol : F.toMvPoly = polyOfTensor A) :
    (r * n) ^ d < F.leafSize ∧ (r * n) ^ d < F.nodeSize := by
  have hls : (r * n) ^ d < F.leafSize := by
    by_contra hnot
    have hF : F.leafSize ≤ (r * n) ^ d := Nat.le_of_not_lt hnot
    have hsz : (2 * ceilLog2 F.leafSize + 2) ^ r * (2 * F.leafSize ^ 2) ≤ n ^ (4 * d + 2) :=
      raz13_sublog_regime_size_bound hr hrn hn F hF hreg
    have hc : 2 * (4 * d + 2) + 2 = 8 * d + 6 := by omega
    have hlt := raz_thm5_formula_size_lb_of_tensorRank_rpow_gt hr hn A F hpol (c := 4 * d + 2)
      (by simpa [hc] using hrank)
    omega
  exact ⟨hls, lt_of_lt_of_le hls F.leafSize_le_nodeSize⟩

/-- **Raz (2013) Main Superpolynomial General Arithmetic Formula Lower Bound
(`raz13_main_superpoly_formula_lb_of_tensor_rank`):**
For any tensor family `A : (k : Nat) → OrderRTensor R (r k) (n k)` entering the
`r(k) ≤ O(log n(k) / log log n(k))` regime with explicit tensor rank
`orderRTensorRank (A k) > n(k) ^ (r(k) - o(r(k)))` (specifically surpassing
`n(k) ^ (r(k) - r(k) / 2 ^ (8 * d + 6))` for every polynomial exponent `d`), NO polynomial-size
general `{+, *}` arithmetic formula family can compute `polyOfTensor (A k)`. -/
theorem raz13_main_superpoly_formula_lb_of_tensor_rank {R : Type*} [CommSemiring R]
    (r n : Nat → Nat) (A : ∀ k : Nat, OrderRTensor R (r k) (n k))
    (hhigh : ∀ d : Nat, ∃ k : Nat,
      1 ≤ r k ∧ r k ≤ n k ∧ 2 ≤ n k ∧
      r k * ceilLog2 (4 * d * ceilLog2 (n k) + 2) ≤ Nat.log 2 (n k) ∧
      ((n k : ℝ) ^ ((r k : ℝ) - (r k : ℝ) / (2 : ℝ) ^ (8 * d + 6)) <
        (orderRTensorRank (A k) : ℝ))) :
    ∀ d : Nat, ∃ k : Nat,
      ∀ F : ArithFormula R (r k * n k),
        F.toMvPoly = polyOfTensor (A k) →
        (r k * n k) ^ d < F.leafSize ∧ (r k * n k) ^ d < F.nodeSize := by
  intro d
  obtain ⟨k, hr, hrn, hn, hreg, hrank⟩ := hhigh d
  exact ⟨k, fun F hpol =>
    raz13_explicit_formula_lb_of_high_tensor_rank hr hrn hn (A k) hreg hrank F hpol⟩

/-! ## Section 2: Bridges to Multilinear Formulas, `ArithCirc`, `HK71`, and `VP` vs. `VNP` Chasms -/

/-- Compile a `MultilinearFormulaAndLogProdCore.RawMLFormula F n` into an `ArithFormula F n`. -/
def rawMLFormulaToArithFormula {F : Type} {n : Nat} : RawMLFormula F n → ArithFormula F n
  | .const c => .const c
  | .var i => .var i
  | .smul c a => .mul (.const c) (rawMLFormulaToArithFormula a)
  | .add a b => .add (rawMLFormulaToArithFormula a) (rawMLFormulaToArithFormula b)
  | .mul a b => .mul (rawMLFormulaToArithFormula a) (rawMLFormulaToArithFormula b)

/-- `rawMLFormulaToArithFormula` preserves formal multivariate polynomials and satisfies
`leafSize ≤ Φ.size` (`nodeSize ≤ 2 * Φ.size`). -/
theorem rawMLFormulaToArithFormula_spec {F : Type} [CommSemiring F] {n : Nat} :
    ∀ Φ : RawMLFormula F n,
      (rawMLFormulaToArithFormula Φ).toMvPoly = Φ.toMvPoly ∧
      (rawMLFormulaToArithFormula Φ).leafSize ≤ Φ.size ∧
      (rawMLFormulaToArithFormula Φ).nodeSize ≤ 2 * Φ.size
  | .const c => by simp [rawMLFormulaToArithFormula, ArithFormula.toMvPoly, ArithFormula.evalRing,
      RawMLFormula.toMvPoly_const, ArithFormula.leafSize, ArithFormula.nodeSize, RawMLFormula.size]
  | .var i => by simp [rawMLFormulaToArithFormula, ArithFormula.toMvPoly, ArithFormula.evalRing,
      RawMLFormula.toMvPoly_var, ArithFormula.leafSize, ArithFormula.nodeSize, RawMLFormula.size]
  | .smul c a => by
      have ih := rawMLFormulaToArithFormula_spec a
      refine ⟨?_, ?_, ?_⟩
      · simp [rawMLFormulaToArithFormula, ArithFormula.toMvPoly_mul, ArithFormula.toMvPoly_const,
          RawMLFormula.toMvPoly_smul, ih.1]
      · simp only [rawMLFormulaToArithFormula, ArithFormula.leafSize, RawMLFormula.size]
        omega
      · simp only [rawMLFormulaToArithFormula, ArithFormula.nodeSize, RawMLFormula.size]
        omega
  | .add a b => by
      have iha := rawMLFormulaToArithFormula_spec a
      have ihb := rawMLFormulaToArithFormula_spec b
      refine ⟨?_, ?_, ?_⟩
      · simp [rawMLFormulaToArithFormula, iha.1, ihb.1]
      · simp only [rawMLFormulaToArithFormula, ArithFormula.leafSize, RawMLFormula.size]
        omega
      · simp only [rawMLFormulaToArithFormula, ArithFormula.nodeSize, RawMLFormula.size]
        omega
  | .mul a b => by
      have iha := rawMLFormulaToArithFormula_spec a
      have ihb := rawMLFormulaToArithFormula_spec b
      refine ⟨?_, ?_, ?_⟩
      · simp [rawMLFormulaToArithFormula, iha.1, ihb.1]
      · simp only [rawMLFormulaToArithFormula, ArithFormula.leafSize, RawMLFormula.size]
        omega
      · simp only [rawMLFormulaToArithFormula, ArithFormula.nodeSize, RawMLFormula.size]
        omega

/-- **Bridge to `MultilinearFormulaAndLogProdCore`:**
Lifts `raz13_explicit_formula_lb_of_high_tensor_rank` onto `RawMLFormula` and bundled syntactic
`MultilinearFormula`, paired with `raz_log_product_decomposition`. -/
theorem bridge_multilinearFormula_and_logProd {F : Type} [CommSemiring F]
    {r n d : Nat} (hr : 1 ≤ r) (hrn : r ≤ n) (hn : 2 ≤ n)
    (A : OrderRTensor F r n)
    (hreg : r * ceilLog2 (4 * d * ceilLog2 n + 2) ≤ Nat.log 2 n)
    (hrank : (n : ℝ) ^ ((r : ℝ) - (r : ℝ) / (2 : ℝ) ^ (8 * d + 6)) < (orderRTensorRank A : ℝ)) :
    (∀ Φ : RawMLFormula F (r * n), Φ.toMvPoly = polyOfTensor A → (r * n) ^ d < Φ.size) ∧
    (∀ Φ : MultilinearFormula F (r * n),
      Φ.toMvPoly = polyOfTensor A →
      (r * n) ^ d < Φ.size ∧
      ∀ Δ : Nat, 1 ≤ Δ →
        ∃ terms : List (BlockProd F (r * n)),
          terms.length ≤ Φ.size ∧
          (∀ P ∈ terms, P.covered.card + Δ ≤ r * n ∨ logSteps (r * n) Δ ≤ P.largeBlockCount Δ) ∧
          Φ.toMvPoly = (terms.map BlockProd.eval).sum) := by
  have hraw : ∀ Φ : RawMLFormula F (r * n), Φ.toMvPoly = polyOfTensor A → (r * n) ^ d < Φ.size := by
    intro Φ hpol
    have hsp := rawMLFormulaToArithFormula_spec Φ
    have hlb := (raz13_explicit_formula_lb_of_high_tensor_rank hr hrn hn A hreg hrank
      (rawMLFormulaToArithFormula Φ) (hsp.1.trans hpol)).1
    omega
  refine ⟨hraw, fun Φ hpol => ⟨hraw Φ.raw hpol, fun Δ hΔ =>
    raz_log_product_decomposition Φ Δ hΔ⟩⟩

/-- Convert an `AlgebraicNaturalProofsCore.ArithCirc F n` to an `ArithFormula F n`. -/
def arithCircToArithFormula {F : Type} {n : Nat} : ArithCirc F n → ArithFormula F n
  | .const c => .const c
  | .var i => .var i
  | .add a b => .add (arithCircToArithFormula a) (arithCircToArithFormula b)
  | .mul a b => .mul (arithCircToArithFormula a) (arithCircToArithFormula b)

/-- Convert an `ArithFormula F n` to an `AlgebraicNaturalProofsCore.ArithCirc F n`. -/
def arithFormulaToArithCirc {F : Type} {n : Nat} : ArithFormula F n → ArithCirc F n
  | .const c => .const c
  | .var i => .var i
  | .add a b => .add (arithFormulaToArithCirc a) (arithFormulaToArithCirc b)
  | .mul a b => .mul (arithFormulaToArithCirc a) (arithFormulaToArithCirc b)

/-- Exact isomorphism between `ArithCirc` and `ArithFormula` (`toMvPoly` and `nodeSize = size`). -/
theorem arithCirc_arithFormula_iso {F : Type} [CommSemiring F] {n : Nat} :
    (∀ C : ArithCirc F n,
      (arithCircToArithFormula C).toMvPoly = C.toMvPoly ∧
      (arithCircToArithFormula C).nodeSize = C.size ∧
      arithFormulaToArithCirc (arithCircToArithFormula C) = C) ∧
    (∀ G : ArithFormula F n,
      (arithFormulaToArithCirc G).toMvPoly = G.toMvPoly ∧
      (arithFormulaToArithCirc G).size = G.nodeSize ∧
      arithCircToArithFormula (arithFormulaToArithCirc G) = G) := by
  constructor
  · intro C
    induction C with
    | const c => simp [arithCircToArithFormula, arithFormulaToArithCirc, ArithFormula.toMvPoly,
        ArithFormula.evalRing, ArithCirc.toMvPoly, ArithCirc.evalRing, ArithFormula.nodeSize,
        ArithCirc.size]
    | var i => simp [arithCircToArithFormula, arithFormulaToArithCirc, ArithFormula.toMvPoly,
        ArithFormula.evalRing, ArithCirc.toMvPoly, ArithCirc.evalRing, ArithFormula.nodeSize,
        ArithCirc.size]
    | add a b iha ihb =>
        refine ⟨?_, ?_, ?_⟩
        · simp [arithCircToArithFormula, ArithCirc.toMvPoly, ArithCirc.evalRing, iha.1, ihb.1]
        · simp [arithCircToArithFormula, ArithFormula.nodeSize, ArithCirc.size, iha.2.1, ihb.2.1]
        · simp [arithCircToArithFormula, arithFormulaToArithCirc, iha.2.2, ihb.2.2]
    | mul a b iha ihb =>
        refine ⟨?_, ?_, ?_⟩
        · simp [arithCircToArithFormula, ArithCirc.toMvPoly, ArithCirc.evalRing, iha.1, ihb.1]
        · simp [arithCircToArithFormula, ArithFormula.nodeSize, ArithCirc.size, iha.2.1, ihb.2.1]
        · simp [arithCircToArithFormula, arithFormulaToArithCirc, iha.2.2, ihb.2.2]
  · intro G
    induction G with
    | const c => simp [arithCircToArithFormula, arithFormulaToArithCirc, ArithFormula.toMvPoly,
        ArithFormula.evalRing, ArithCirc.toMvPoly, ArithCirc.evalRing, ArithFormula.nodeSize,
        ArithCirc.size]
    | var i => simp [arithCircToArithFormula, arithFormulaToArithCirc, ArithFormula.toMvPoly,
        ArithFormula.evalRing, ArithCirc.toMvPoly, ArithCirc.evalRing, ArithFormula.nodeSize,
        ArithCirc.size]
    | add a b iha ihb =>
        refine ⟨?_, ?_, ?_⟩
        · simp only [ArithCirc.toMvPoly] at iha ihb
          simp [arithFormulaToArithCirc, ArithCirc.toMvPoly, ArithCirc.evalRing, iha.1, ihb.1]
        · simp [arithFormulaToArithCirc, ArithFormula.nodeSize, ArithCirc.size, iha.2.1, ihb.2.1]
        · simp [arithCircToArithFormula, arithFormulaToArithCirc, iha.2.2, ihb.2.2]
    | mul a b iha ihb =>
        refine ⟨?_, ?_, ?_⟩
        · simp only [ArithCirc.toMvPoly] at iha ihb
          simp [arithFormulaToArithCirc, ArithCirc.toMvPoly, ArithCirc.evalRing, iha.1, ihb.1]
        · simp [arithFormulaToArithCirc, ArithFormula.nodeSize, ArithCirc.size, iha.2.1, ihb.2.1]
        · simp [arithCircToArithFormula, arithFormulaToArithCirc, iha.2.2, ihb.2.2]

/-- Embed a cubic 3-tensor `Tensor3 F n n n` (`PNP.HK71BilinearTensorRankCore`) as an order-3
tensor `OrderRTensor F 3 n`. -/
def tensor3ToOrder3Tensor {F : Type*} {n : Nat} (T : Tensor3 F n n n) : OrderRTensor F 3 n :=
  fun f => T (f 0) (f 1) (f 2)

/-- Project an order-3 tensor `OrderRTensor F 3 n` back to `Tensor3 F n n n`. -/
def order3TensorToTensor3 {F : Type*} {n : Nat} (A : OrderRTensor F 3 n) : Tensor3 F n n n :=
  fun i j k => A (fun p => if p = 0 then i else if p = 1 then j else k)

/-- Exact equivalence between `HK71BilinearTensorRankCore.HasBilinearDecomp` and order-3
`HasTensorRankAtMost`. -/
theorem hasBilinearDecomp_iff_hasTensorRankAtMost {F : Type*} [CommSemiring F] {n r : Nat}
    (T : Tensor3 F n n n) :
    HasBilinearDecomp T r ↔ HasTensorRankAtMost (tensor3ToOrder3Tensor T) r := by
  constructor
  · rintro ⟨D⟩
    refine ⟨fun _ => 1,
      fun t p i => if p = 0 then D.left t i else if p = 1 then D.mid t i else D.right t i,
      fun f => ?_⟩
    simp only [tensor3ToOrder3Tensor, D.decomp (f 0) (f 1) (f 2), one_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [Fin.prod_univ_succ, mul_assoc]
  · rintro ⟨c, u, hu⟩
    refine ⟨⟨fun t i => c t * u t 0 i, fun t j => u t 1 j, fun t k => u t 2 k,
      fun i j k => ?_⟩⟩
    let f : Fin 3 → Fin n := fun p => match p.1 with | 0 => i | 1 => j | _ => k
    have h := hu f
    change T i j k = ∑ t, c t * ∏ p, u t p (f p) at h
    rw [h]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [Fin.prod_univ_succ, f, mul_assoc]

/-- **Exact `HK71` Order-3 Tensor-Rank Equivalence (`bilinearRank_eq_orderRTensorRank`):**
For every cubic 3-tensor `T : Tensor3 F n n n` over any commutative semiring `F`,
`bilinearRank T = orderRTensorRank (tensor3ToOrder3Tensor T)`, and over any field `F`, the square
matrix-multiplication tensor `matMulTensor F n n n` satisfies `n ^ 2 ≤ orderRTensorRank`. -/
theorem bilinearRank_eq_orderRTensorRank {F : Type*} [CommSemiring F] {n : Nat}
    (T : Tensor3 F n n n) :
    bilinearRank T = orderRTensorRank (tensor3ToOrder3Tensor T) := by
  classical
  apply le_antisymm
  · rw [bilinearRank_le_iff]
    exact (hasBilinearDecomp_iff_hasTensorRankAtMost T).mpr
      ((orderRTensorRank_le_iff (tensor3ToOrder3Tensor T)).mp (le_refl _))
  · rw [orderRTensorRank_le_iff]
    exact (hasBilinearDecomp_iff_hasTensorRankAtMost T).mp
      ((bilinearRank_le_iff T).mp (le_refl _))

/-- Matrix multiplication `matMulTensor F n n n` (`r = 3`, ambient side `n * n`) satisfies
`n ^ 2 ≤ orderRTensorRank` over every field `F` (`n ≥ 1`), contrasting constant-order `r = 3`
bilinear tensors with Raz's growing-order `r = Θ(log n / log log n)` formula-rank regime. -/
theorem matMulTensor_order3_rank_ge {F : Type*} [Field F] {n : Nat} (hn : 1 ≤ n) :
    n ^ 2 ≤ orderRTensorRank (tensor3ToOrder3Tensor (matMulTensor F n n n)) := by
  rw [← bilinearRank_eq_orderRTensorRank]
  have hlb := matMulTensor_trivial_lower_bounds (F := F) hn hn hn
  have hsq : n ^ 2 = n * n := Nat.pow_two n
  omega

/-- **Bridge to `PNP.AlgebraicChasmAndVPBarrierAtlas` (`bridge_algebraic_chasm_and_vp_vnp`):**
Pairs `algCircuit_depth_reduction_cascade`, `vp_ne_vnp_conditional_chasm_suite`, and
`algebraic_chasm_and_vp_vnp_horizon_atlas` cleanly with Raz's tensor-rank formula lower bound. -/
theorem bridge_algebraic_chasm_and_vp_vnp :
    (type_of% @algCircuit_depth_reduction_cascade) ∧
    (type_of% vp_ne_vnp_conditional_chasm_suite) ∧
    (type_of% algebraic_chasm_and_vp_vnp_horizon_atlas) :=
  ⟨@algCircuit_depth_reduction_cascade,
   vp_ne_vnp_conditional_chasm_suite,
   algebraic_chasm_and_vp_vnp_horizon_atlas⟩

/-! ## Section 3: Four Peano-Free Complexity Barriers & Single Isolated `Peano` Capstone -/

/-- **Bridge to All Four Peano-Free Complexity Barriers
(`bridge_four_peano_free_complexity_barriers`):**
Connects the Raz tensor-rank lower-bound framework to all four Peano-free complexity barriers in
the repository (`AlgebrizationBarrier`, `NaturalProofsBarrier`, `PichVTC0AndVNC1Unprovability`, and
`GrandBarrierSynthesis`) without assuming any `Peano`-consistency hypothesis. -/
theorem bridge_four_peano_free_complexity_barriers :
    (type_of% PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis) ∧
    (type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant) ∧
    (type_of% PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast) ∧
    (type_of% PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence) ∧
    (type_of% PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) :=
  ⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant,
   PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

/-- **Unconditional Peano-Free Master Synthesis (`raz13_tensor_rank_arithmetic_formula_lb_atlas`):**
Synthesizes:
1. Centroid balancing (`balanceFormula_spec`), Raz Theorem 1 homogenization (`raz_thm1_homogAt_spec`,
   `raz_thm1_balanced_homogenization`), Raz Theorem 3 set-multilinearization
   (`raz_thm3_balanced_setMultilin`), and strict sharpness over `smCost ^ d`
   (`raz_thm3_sharper_than_smCost_pow_depth`);
2. Extended set-multilinear `synRank` soundness (`orderRTensorRank_le_synRank`), heavy-level
   pigeonhole decomposition (`heavy_level_path_pigeonhole_decomposition`), Raz Theorem 5
   (`raz_thm5_smFormula_tensorRank_le`), non-vacuity of the `Θ(log n / log log n)` regime
   (`raz13_log_div_loglog_regime_witness`), and Raz's superpolynomial general `{+, *}` formula
   lower bound (`raz13_main_superpoly_formula_lb_of_tensor_rank`);
3. Live algebraic bridges (`bridge_multilinearFormula_and_logProd`, `arithCirc_arithFormula_iso`,
   `bilinearRank_eq_orderRTensorRank`, `matMulTensor_order3_rank_ge`, and
   `bridge_algebraic_chasm_and_vp_vnp`);
4. All four Peano-free complexity barriers (`bridge_four_peano_free_complexity_barriers`). -/
theorem raz13_tensor_rank_arithmetic_formula_lb_atlas :
    -- (1) Balancing, Homogenization (Thm 1), Set-Multilinearization (Thm 3), & Sharpness:
    ((∀ {R : Type*} [CommSemiring R] {n : Nat} (F : ArithFormula R n),
        (balanceFormula F).toMvPoly = F.toMvPoly ∧
        (balanceFormula F).leafSize ≤ 2 * F.leafSize ^ 2 ∧
        (balanceFormula F).depth ≤ 3 * ceilLog2 F.leafSize ∧
        (balanceFormula F).prodDepth ≤ 2 * ceilLog2 F.leafSize) ∧
     (type_of% @raz_thm1_balanced_homogenization) ∧
     (type_of% @raz_thm3_balanced_setMultilin) ∧
     (∀ {r d smCost : Nat}, 1 ≤ r → 3 ≤ d → 2 ^ r ≤ smCost →
        (d + 1) ^ r ≤ (d + 2) ^ r ∧ (d + 2) ^ r < smCost ^ d)) ∧
    -- (2) Extended Set-Multilinear `synRank`, Raz Thm 5, Regime Non-Vacuity, & Main Formula LB:
    ((type_of% @heavy_level_path_pigeonhole_decomposition) ∧
     (type_of% @raz_thm5_smFormula_tensorRank_le) ∧
     (type_of% raz13_log_div_loglog_regime_witness) ∧
     (type_of% @raz13_main_superpoly_formula_lb_of_tensor_rank)) ∧
    -- (3) Live Repository Algebraic Bridges (`MultilinearFormula`, `ArithCirc`, `HK71`, `VP/VNP`):
    ((type_of% @bridge_multilinearFormula_and_logProd) ∧
     (∀ (F : Type) [CommSemiring F] (n : Nat) (T : Tensor3 F n n n),
        bilinearRank T = orderRTensorRank (tensor3ToOrder3Tensor T)) ∧
     (∀ (F : Type) [Field F] {n : Nat}, 1 ≤ n →
        n ^ 2 ≤ orderRTensorRank (tensor3ToOrder3Tensor (matMulTensor F n n n))) ∧
     (type_of% bridge_algebraic_chasm_and_vp_vnp)) ∧
    -- (4) Four Peano-Free Complexity Barriers:
    (type_of% bridge_four_peano_free_complexity_barriers) :=
  ⟨⟨fun F =>
      let h := balanceFormula_spec F
      ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1⟩,
    @raz_thm1_balanced_homogenization,
    @raz_thm3_balanced_setMultilin,
    fun hr hd hsm => raz_thm3_sharper_than_smCost_pow_depth hr hd hsm⟩,
   ⟨@heavy_level_path_pigeonhole_decomposition,
    @raz_thm5_smFormula_tensorRank_le,
    raz13_log_div_loglog_regime_witness,
    @raz13_main_superpoly_formula_lb_of_tensor_rank⟩,
   ⟨@bridge_multilinearFormula_and_logProd,
    fun _ _ _ T => bilinearRank_eq_orderRTensorRank T,
    fun _ _ {_} hn => matMulTensor_order3_rank_ge hn,
    bridge_algebraic_chasm_and_vp_vnp⟩,
   bridge_four_peano_free_complexity_barriers⟩

/-- **Single Isolated `Peano`-Consistency Grand Barrier Capstone
(`raz13_tensor_rank_arithmetic_formula_peano_capstone`):**
The **sole** declaration in this module assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing
`raz13_tensor_rank_arithmetic_formula_lb_atlas` with
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. Unconditional explicit
superpolynomial tensor-rank lower bounds `orderRTensorRank (A_k) ≥ n^{r - o(r)}` remain open and
are not claimed. -/
theorem raz13_tensor_rank_arithmetic_formula_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% raz13_tensor_rank_arithmetic_formula_lb_atlas) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
      (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
     (FFL.FirstOrder.Arithmetic.Peano ⊬
      PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) := by
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨raz13_tensor_rank_arithmetic_formula_lb_atlas,
    ⟨hbar.1.1.1, hbar.1.1.2.2.2.2.2.2⟩⟩

end PNP.TensorRankArithmeticFormulaLBTheorem
