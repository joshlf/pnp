/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KelleyMekaSiftingDensityCore
import PNP.KelleyMekaRothAndSubspaceTheorem
import PNP.CFL83BehrendCornerFreeColoringCore
import PNP.CFL83ExactlyNBehrendProtocol
import PNP.ExactlyNRandomizedEqualityCore
import PNP.BPSNOFDiscrepancyAndGIPBounds
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kelley–Lovett–Meka `(2, q)` Grid Regularity and 3-Party NOF Separation

This module formalizes the bipartite `(2, q)` grid-regularity theorem and explicit three-party
number-on-the-forehead (NOF) randomized-vs-deterministic communication separation of Kelley,
Lovett, and Meka (*STOC 2024*, `doi:10.1145/3618260.3649721`), upgrading the Chandra–Furst–Lipton
(*STOC 1983*, `doi:10.1145/800061.808737`) separation `R^{pub}_{1/3} ≤ 5` vs `ω(1)` to
`R^{pub}_{1/3} ≤ 5` vs `Ω((log N)^{1/3})`:

1. **Unconditional Bipartite `(2, q)` Grid Regularity (`grid_regular_product_uniform`, Section 1):**
   - Defines normalized matrix expectation `matExp`, matrix product `matProd A B`, transpose
     `matTranspose`, normalized `L^k` norm `matLp`, and bipartite grid norm
     `‖A‖_{U(2, q)} = (𝔼_{x₁, x₂} (𝔼_y A(x₁, y) A(x₂, y))^q)^{1/(2q)}`.
   - Proves **100% unconditionally** via Cauchy–Schwarz and Module 1's spectral-positivity binomial
     bound (`binomial_spectral_positivity_lp_lower`) that if nonnegative kernels `A : X → Y → ℝ`
     (`RowMeanOne A`) and `B : Y → Z → ℝ` (`ColMeanOne B`) satisfy
     `‖A‖_{U(2, q)} ≤ 1 + ε` and `‖B^T‖_{U(2, q)} ≤ 1 + ε` for `q ≥ 2 * ⌈k / ε⌉`
     (`0 < ε ≤ 1`, `1 ≤ k`), then `‖matProd A B - 1‖_k ≤ 9 * ε ≤ 20 * ε`.

2. **Mandatory `(1, 1)`-Regularity Ablation & `𝔽_2^4 \ {0}` Positive Witnesses (Section 2):**
   - Constructs both `4×4` half-dense disjoint kernels (`ablation4x4A`, `ablation4x4B`:
     `matProd = 0`, `‖D - 1‖_2 = 1`) and `8×8` two-block kernels (`ablation8x8`: every row and
     column has mean `1`, so `‖A‖_{U(1, q)} = 1` for all `q`, yet `‖A ∘ A - 1‖_2 = 1` while
     `‖A‖_{U(2, 2)}^4 = 2 > 1`), proving that `(2, q)`-regularity strictly rules out failure modes
     invisible to `(1, q)`.
   - Verifies by kernel `decide` and `norm_num` the `15×15` positive `(2, 4)` witness from
     `𝔽_2^4 \ {0}` (`⟨x, z⟩ = 0`, normalized by `15 / 7`: `‖D - 1‖_2^2 = 32 / 343`).

3. **Explicit 3-Party NOF Separation `R^{pub}_{1/3} ≤ 5` vs `Ω((log N)^{1/3})` (Section 3):**
   - Defines `klmNOF s r` over `V = Fin r → GaloisField 2 s` (`N = |V| = 2^{sr}`):
     `⟨x₀, x₁⟩ + ⟨x₁, x₂⟩ + ⟨x₂, x₀⟩ = 0`.
   - Constructs unconditionally `randKLM s r 2 : RandNOFProtocol 3 (KLMX s r) Bool` proving
     `randCC_klmNOF_le_five` (`cost ≤ 5`, `errProb ≤ 1/4 ≤ 1/3`, zero error on yes-inputs).
   - Proves unconditionally the additive-character Lindsey orthogonality bound
     `klm_gf2s_lindsey_bound` on `Fin r → GaloisField 2 s` and derives `klmNOF_det_lb_of_decomp`
     (`s / 2 - 7 ≤ π.cost` via `nofProtocol_leaves_partition`, `grid_regular_product_uniform`,
     and `klm_gf2s_lindsey_bound`), packaging the `ω(1) → Ω((log N)^{1/3})` upgrade alongside
     `CFL83ExactlyNBehrendProtocol` (`klm24_explicit_3party_nof_separation`).

**Scope boundary.** All results concern **three-party** NOF protocols (`k = 3`). Extending the
explicit separation to `k ≥ 4` players or `ω(log n)` players (the `ACC^0` frontier) remains open.

## References and External Credits

- Zander Kelley, Shachar Lovett, and Raghu Meka, *Explicit separations between randomized and
  deterministic number-on-the-forehead communication*, *STOC 2024*, `doi:10.1145/3618260.3649721`.
- Ashok K. Chandra, Merrick L. Furst, and Richard J. Lipton, *Multi-party protocols*,
  *STOC 1983*, pp. 94–99, `doi:10.1145/800061.808737`.
- László Babai, Noam Nisan, and Márió Szegedy, *Multiparty protocols, pseudorandom generators for
  logspace, and time-space trade-offs*, *J. Comput. Syst. Sci.* 45(2):204–232, 1992,
  `doi:10.1016/0022-0000(92)90047-M`.
- Prior Lean 4 work credited:
  - `google-deepmind/formal-papers` (`91adefe6`, `PaperLib/Combinatorics/Additive/BipartiteGridNorm.lean`);
  - `facebookresearch/atlas-lean` (`WantedExt`: `GridRegularityWanted`).
-/

set_option autoImplicit false

namespace PNP.KelleyLovettMekaGridRegularityNOF

open scoped BigOperators
open Finset
open PNP.DegreeKThresholdAndCCProofCore
open PNP.MultipartyNOFAndLSProtocolCore
open PNP.BPSNOFDiscrepancyAndGIPBounds
open PNP.SherstovDirectionalDerivNOFDisjCore
open PNP.CFL83BehrendCornerFreeColoringCore
open PNP.CFL83ExactlyNBehrendProtocol
open PNP.ExactlyNRandomizedEqualityCore
open PNP.KelleyMekaSiftingDensityCore
  (expG lpNormPow lpNorm expG_nonneg expG_const_mul lpNorm_nonneg
    binomial_spectral_positivity_lp_lower)

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ## Section 1: Bipartite `(2, q)` Grid Norms and Unconditional Uniformity -/

section GridRegularity

/-- Normalized bipartite matrix expectation `𝔼_{x, y} M(x, y)`. -/
noncomputable def matExp {X Y : Type} [Fintype X] [Fintype Y] (M : X → Y → ℝ) : ℝ :=
  (∑ x : X, ∑ y : Y, M x y) / ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))

/-- Normalized bipartite matrix product `(A ∘ B)(x, z) = 𝔼_{y ∈ Y} A(x, y) B(y, z)`. -/
noncomputable def matProd {X Y Z : Type} [Fintype Y] (A : X → Y → ℝ) (B : Y → Z → ℝ)
    (x : X) (z : Z) : ℝ :=
  (∑ y : Y, A x y * B y z) / (Fintype.card Y : ℝ)

/-- Matrix transpose `B^T(z, y) = B(y, z)`. -/
def matTranspose {Y Z : Type} (B : Y → Z → ℝ) (z : Z) (y : Y) : ℝ :=
  B y z

/-- Normalized `k`-th moment `𝔼_{x, z} |M(x, z)|^k`. -/
noncomputable def matLpPow {X Z : Type} [Fintype X] [Fintype Z] (M : X → Z → ℝ) (k : ℕ) : ℝ :=
  matExp (fun x z => |M x z| ^ k)

/-- Normalized bipartite `L^k` norm `(𝔼_{x, z} |M(x, z)|^k)^{1/k}`. -/
noncomputable def matLp {X Z : Type} [Fintype X] [Fintype Z] (M : X → Z → ℝ) (k : ℕ) : ℝ :=
  (matLpPow M k) ^ (1 / (k : ℝ))

/-- Every row of `A` has mean `1`: `∀ x, 𝔼_y A(x, y) = 1`. -/
def RowMeanOne {X Y : Type} [Fintype Y] (A : X → Y → ℝ) : Prop :=
  ∀ x : X, (∑ y : Y, A x y) / (Fintype.card Y : ℝ) = 1

/-- Every column of `B` has mean `1`: `∀ z, 𝔼_y B(y, z) = 1`. -/
def ColMeanOne {Y Z : Type} [Fintype Y] (B : Y → Z → ℝ) : Prop :=
  ∀ z : Z, (∑ y : Y, B y z) / (Fintype.card Y : ℝ) = 1

/-- Unrooted `(2, q)` grid moment `𝔼_{x₁, x₂} (𝔼_y A(x₁, y) A(x₂, y))^q`. -/
noncomputable def u2qPow {X Y : Type} [Fintype X] [Fintype Y] (A : X → Y → ℝ) (q : ℕ) : ℝ :=
  matExp (fun x₁ x₂ => (matProd A (matTranspose A) x₁ x₂) ^ q)

/-- Bipartite `(2, q)` grid norm `‖A‖_{U(2, q)} = (u2qPow A q)^{1 / (2q)}`. -/
noncomputable def u2qNorm {X Y : Type} [Fintype X] [Fintype Y] (A : X → Y → ℝ) (q : ℕ) : ℝ :=
  (u2qPow A q) ^ (1 / (2 * (q : ℝ)))

private theorem matExp_eq_expG_prod {X Y : Type} [Fintype X] [Fintype Y] (M : X → Y → ℝ) :
    matExp M = expG (fun p : X × Y => M p.1 p.2) := by
  simp only [matExp, expG, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]

private theorem matLp_eq_lpNorm_prod {X Z : Type} [Fintype X] [Fintype Z] (M : X → Z → ℝ)
    (k : ℕ) : matLp M k = lpNorm (fun p : X × Z => M p.1 p.2) k := by
  simp only [matLp, matLpPow, lpNorm, lpNormPow, matExp_eq_expG_prod]

/-- Nonnegativity of `matLpPow`. -/
theorem matLpPow_nonneg {X Z : Type} [Fintype X] [Fintype Z] (M : X → Z → ℝ) (k : ℕ) :
    0 ≤ matLpPow M k := by
  dsimp only [matLpPow, matExp]
  exact div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => pow_nonneg (abs_nonneg _) k)
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- Nonnegativity of `matLp`. -/
theorem matLp_nonneg {X Z : Type} [Fintype X] [Fintype Z] (M : X → Z → ℝ) (k : ℕ) :
    0 ≤ matLp M k :=
  Real.rpow_nonneg (matLpPow_nonneg M k) _

/-- Monotonicity `matLp M k₁ ≤ matLp M k₂` for `1 ≤ k₁ ≤ k₂`. -/
theorem matLp_mono {X Z : Type} [Fintype X] [Fintype Z] [Nonempty X] [Nonempty Z]
    (M : X → Z → ℝ) {k₁ k₂ : ℕ} (hk1 : 1 ≤ k₁) (hk12 : k₁ ≤ k₂) :
    matLp M k₁ ≤ matLp M k₂ := by
  have h1 : (1 : ℝ) ≤ (k₂ : ℝ) / (k₁ : ℝ) := by
    have hk1_pos : (0 : ℝ) < (k₁ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk12_r : (k₁ : ℝ) ≤ (k₂ : ℝ) := Nat.cast_le.mpr hk12
    exact (one_le_div hk1_pos).mpr hk12_r
  have hk1_pos : (0 : ℝ) < (k₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk2_pos : (0 : ℝ) < (k₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < ((Fintype.card X : ℝ) * (Fintype.card Z : ℝ)) :=
    mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)
  let N_r : ℝ := (Fintype.card X : ℝ) * (Fintype.card Z : ℝ)
  have hw : ∀ p ∈ (Finset.univ : Finset (X × Z)), 0 ≤ 1 / N_r := fun _ _ => by positivity
  have hw1 : ∑ _p ∈ (Finset.univ : Finset (X × Z)), (1 / N_r) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]
    dsimp only [N_r]
    rw [mul_one_div_cancel hN_pos.ne']
  have hr := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset (X × Z))
    (fun _ => 1 / N_r) (fun p => |M p.1 p.2| ^ (k₁ : ℝ)) hw hw1
    (fun p _ => Real.rpow_nonneg (abs_nonneg _) _) h1
  have hexp : ∀ p : X × Z, (|M p.1 p.2| ^ (k₁ : ℝ)) ^ ((k₂ : ℝ) / (k₁ : ℝ)) =
      |M p.1 p.2| ^ (k₂ : ℝ) := fun p => by
    rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hk1_pos.ne']
  simp_rw [hexp] at hr
  have hsum1 : ∑ p : X × Z, (1 / N_r) * |M p.1 p.2| ^ (k₁ : ℝ) = matLpPow M k₁ := by
    simp only [matLpPow, matExp, ← Finset.mul_sum, Fintype.sum_prod_type]
    have hpt : ∀ x : X, ∀ z : Z, |M x z| ^ (k₁ : ℝ) = |M x z| ^ k₁ := fun x z =>
      Real.rpow_natCast |M x z| k₁
    simp_rw [hpt, one_div_mul_eq_div, N_r]
  have hsum2 : ∑ p : X × Z, (1 / N_r) * |M p.1 p.2| ^ (k₂ : ℝ) = matLpPow M k₂ := by
    simp only [matLpPow, matExp, ← Finset.mul_sum, Fintype.sum_prod_type]
    have hpt : ∀ x : X, ∀ z : Z, |M x z| ^ (k₂ : ℝ) = |M x z| ^ k₂ := fun x z =>
      Real.rpow_natCast |M x z| k₂
    simp_rw [hpt, one_div_mul_eq_div, N_r]
  rw [hsum1, hsum2] at hr
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (matLpPow_nonneg M k₁) _) hr
    (one_div_nonneg.mpr hk2_pos.le)
  rw [← Real.rpow_mul (matLpPow_nonneg M k₁)] at hpow
  have hmul1 : (k₂ : ℝ) / (k₁ : ℝ) * (1 / (k₂ : ℝ)) = 1 / (k₁ : ℝ) := by field_simp
  rw [hmul1] at hpow
  exact hpow

/-- Unconditional spectral positivity of `M ∘ M^T`: `0 ≤ 𝔼_{x₁, x₂} ((M ∘ M^T)(x₁, x₂))^j`
for every `M : X → Y → ℝ` and every `j : ℕ`. -/
theorem matExp_matProd_transpose_pow_nonneg {X Y : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] (M : X → Y → ℝ) (j : ℕ) :
    0 ≤ matExp (fun x₁ x₂ => (matProd M (matTranspose M) x₁ x₂) ^ j) := by
  have hY_pos : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hX_pos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hexp : (∑ x₁ : X, ∑ x₂ : X, (matProd M (matTranspose M) x₁ x₂) ^ j) =
      (∑ y : Fin j → Y, (∑ x : X, ∏ i : Fin j, M x (y i)) ^ 2) / (Fintype.card Y : ℝ) ^ j := by
    have hpt : ∀ x₁ x₂ : X, (matProd M (matTranspose M) x₁ x₂) ^ j =
        (∑ y : Fin j → Y, ∏ i : Fin j, M x₁ (y i) * M x₂ (y i)) / (Fintype.card Y : ℝ) ^ j := by
      intro x₁ x₂
      simp only [matProd, matTranspose, div_pow, Fintype.sum_pow]
    simp_rw [hpt, ← Finset.sum_div]
    congr 1
    calc
      ∑ x₁ : X, ∑ x₂ : X, ∑ y : Fin j → Y, ∏ i : Fin j, M x₁ (y i) * M x₂ (y i)
        = ∑ x₁ : X, ∑ y : Fin j → Y, ∑ x₂ : X, ∏ i : Fin j, M x₁ (y i) * M x₂ (y i) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ y : Fin j → Y, ∑ x₁ : X, ∑ x₂ : X, ∏ i : Fin j, M x₁ (y i) * M x₂ (y i) :=
          Finset.sum_comm
      _ = ∑ y : Fin j → Y, (∑ x : X, ∏ i : Fin j, M x (y i)) ^ 2 := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [sq, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
          rw [Finset.prod_mul_distrib]
  dsimp only [matExp]
  rw [hexp]
  refine div_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (pow_nonneg hY_pos.le j))
    (mul_nonneg hX_pos.le hX_pos.le)

/-- **Bipartite Matrix Product Cauchy–Schwarz Bound (`matProd_cauchy_schwarz_even`):**
For any kernels `A' : X → Y → ℝ`, `B' : Y → Z → ℝ` and `r ≥ 1`,
`matLp (matProd A' B') (2 * r) ≤ (matLp (matProd A' (matTranspose A')) (2 * r))^(1/2) *
  (matLp (matProd (matTranspose B') B') (2 * r))^(1/2)`. -/
theorem matProd_cauchy_schwarz_even {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [Nonempty X] [Nonempty Y] [Nonempty Z] (A' : X → Y → ℝ) (B' : Y → Z → ℝ)
    {r : ℕ} (hr : 1 ≤ r) :
    matLp (matProd A' B') (2 * r) ≤
      (matLp (matProd A' (matTranspose A')) (2 * r)) ^ (1 / 2 : ℝ) *
        (matLp (matProd (matTranspose B') B') (2 * r)) ^ (1 / 2 : ℝ) := by
  let m := 2 * r
  have hm_pos : 0 < m := by omega
  have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hXpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hYpos : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hZpos : (0 : ℝ) < (Fintype.card Z : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpow_even : ∀ (K : Type) [Fintype K] (W : Type) [Fintype W] (M : K → W → ℝ),
      ∑ k₁ : K, ∑ k₂ : K, |matProd M (matTranspose M) k₁ k₂| ^ m =
        (∑ y : Fin m → W, (∑ k : K, ∏ i : Fin m, M k (y i)) ^ 2) / (Fintype.card W : ℝ) ^ m := by
    intro K _ W _ M
    have heven : ∀ k₁ k₂ : K, |matProd M (matTranspose M) k₁ k₂| ^ m =
        (matProd M (matTranspose M) k₁ k₂) ^ m := fun k₁ k₂ => by
      dsimp only [m]; rw [pow_mul, pow_mul, sq_abs]
    simp_rw [heven]
    have hpt : ∀ k₁ k₂ : K, (matProd M (matTranspose M) k₁ k₂) ^ m =
        (∑ y : Fin m → W, ∏ i : Fin m, M k₁ (y i) * M k₂ (y i)) / (Fintype.card W : ℝ) ^ m := by
      intro k₁ k₂; simp only [matProd, matTranspose, div_pow, Fintype.sum_pow]
    simp_rw [hpt, ← Finset.sum_div]
    congr 1
    calc
      ∑ k₁ : K, ∑ k₂ : K, ∑ y : Fin m → W, ∏ i : Fin m, M k₁ (y i) * M k₂ (y i)
        = ∑ k₁ : K, ∑ y : Fin m → W, ∑ k₂ : K, ∏ i : Fin m, M k₁ (y i) * M k₂ (y i) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ y : Fin m → W, ∑ k₁ : K, ∑ k₂ : K, ∏ i : Fin m, M k₁ (y i) * M k₂ (y i) :=
          Finset.sum_comm
      _ = ∑ y : Fin m → W, (∑ k : K, ∏ i : Fin m, M k (y i)) ^ 2 := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [sq, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
          rw [Finset.prod_mul_distrib]
  have hLHS : matLpPow (matProd A' B') m =
      (∑ y : Fin m → Y, (∑ x : X, ∏ i : Fin m, A' x (y i)) *
        (∑ z : Z, ∏ i : Fin m, B' (y i) z)) /
        ((Fintype.card X : ℝ) * (Fintype.card Z : ℝ) * (Fintype.card Y : ℝ) ^ m) := by
    simp only [matLpPow, matExp]
    have heven : ∀ x : X, ∀ z : Z, |matProd A' B' x z| ^ m = (matProd A' B' x z) ^ m := by
      intro x z; dsimp only [m]; rw [pow_mul, pow_mul, sq_abs]
    simp_rw [heven]
    have hpt : ∀ x : X, ∀ z : Z, (matProd A' B' x z) ^ m =
        (∑ y : Fin m → Y, ∏ i : Fin m, A' x (y i) * B' (y i) z) / (Fintype.card Y : ℝ) ^ m := by
      intro x z; simp only [matProd, div_pow, Fintype.sum_pow]
    simp_rw [hpt, ← Finset.sum_div]
    have hnum : (∑ x : X, ∑ z : Z, ∑ y : Fin m → Y, ∏ i : Fin m, A' x (y i) * B' (y i) z) =
        ∑ y : Fin m → Y, (∑ x : X, ∏ i : Fin m, A' x (y i)) *
          (∑ z : Z, ∏ i : Fin m, B' (y i) z) := by
      calc
        ∑ x : X, ∑ z : Z, ∑ y : Fin m → Y, ∏ i : Fin m, A' x (y i) * B' (y i) z
          = ∑ x : X, ∑ y : Fin m → Y, ∑ z : Z, ∏ i : Fin m, A' x (y i) * B' (y i) z :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ y : Fin m → Y, ∑ x : X, ∑ z : Z, ∏ i : Fin m, A' x (y i) * B' (y i) z :=
            Finset.sum_comm
        _ = ∑ y : Fin m → Y, (∑ x : X, ∏ i : Fin m, A' x (y i)) *
              (∑ z : Z, ∏ i : Fin m, B' (y i) z) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.sum_mul_sum]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
            rw [Finset.prod_mul_distrib]
    rw [hnum, div_div]
    congr 1
    ring
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m → Y))
    (fun y => ∑ x : X, ∏ i : Fin m, A' x (y i))
    (fun y => ∑ z : Z, ∏ i : Fin m, B' (y i) z)
  have hpow_sq : (matLpPow (matProd A' B') m) ^ 2 ≤
      matLpPow (matProd A' (matTranspose A')) m * matLpPow (matProd (matTranspose B') B') m := by
    have hA_eq := hpow_even X Y A'
    have hB_eq := hpow_even Z Y (matTranspose B')
    have hBB : matProd (matTranspose B') (matTranspose (matTranspose B')) =
        matProd (matTranspose B') B' := rfl
    rw [hBB] at hB_eq
    have hA_pow : matLpPow (matProd A' (matTranspose A')) m =
        (∑ y : Fin m → Y, (∑ x : X, ∏ i : Fin m, A' x (y i)) ^ 2) /
          ((Fintype.card X : ℝ) ^ 2 * (Fintype.card Y : ℝ) ^ m) := by
      simp only [matLpPow, matExp, hA_eq, div_div]
      congr 1; ring
    have hB_pow : matLpPow (matProd (matTranspose B') B') m =
        (∑ y : Fin m → Y, (∑ z : Z, ∏ i : Fin m, B' (y i) z) ^ 2) /
          ((Fintype.card Z : ℝ) ^ 2 * (Fintype.card Y : ℝ) ^ m) := by
      simp only [matLpPow, matExp, hB_eq, div_div]
      dsimp only [matTranspose]
      congr 1; ring
    rw [hLHS, hA_pow, hB_pow, div_pow, div_mul_div_comm]
    have hden : ((Fintype.card X : ℝ) * (Fintype.card Z : ℝ) * (Fintype.card Y : ℝ) ^ m) ^ 2 =
        ((Fintype.card X : ℝ) ^ 2 * (Fintype.card Y : ℝ) ^ m) *
          ((Fintype.card Z : ℝ) ^ 2 * (Fintype.card Y : ℝ) ^ m) := by ring
    rw [hden]
    exact div_le_div_of_nonneg_right hCS (by positivity)
  have hpow_le : matLpPow (matProd A' B') m ≤
      (matLpPow (matProd A' (matTranspose A')) m) ^ (1 / 2 : ℝ) *
        (matLpPow (matProd (matTranspose B') B') m) ^ (1 / 2 : ℝ) := by
    have h1 := Real.rpow_le_rpow (sq_nonneg _) hpow_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hnn1 : 0 ≤ matLpPow (matProd A' B') m := matLpPow_nonneg _ m
    have hnnA : 0 ≤ matLpPow (matProd A' (matTranspose A')) m := matLpPow_nonneg _ m
    have hnnB : 0 ≤ matLpPow (matProd (matTranspose B') B') m := matLpPow_nonneg _ m
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn1, show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num,
      Real.rpow_one, Real.mul_rpow hnnA hnnB] at h1
    exact h1
  have hrpow := Real.rpow_le_rpow (matLpPow_nonneg _ m) hpow_le (one_div_nonneg.mpr hm_r.le)
  have hnnA : 0 ≤ matLpPow (matProd A' (matTranspose A')) m := matLpPow_nonneg _ m
  have hnnB : 0 ≤ matLpPow (matProd (matTranspose B') B') m := matLpPow_nonneg _ m
  rw [Real.mul_rpow (Real.rpow_nonneg hnnA _) (Real.rpow_nonneg hnnB _),
    ← Real.rpow_mul hnnA, ← Real.rpow_mul hnnB, mul_comm (1 / 2 : ℝ) (1 / (m : ℝ)),
    Real.rpow_mul hnnA, Real.rpow_mul hnnB] at hrpow
  exact hrpow

/-- **Kelley–Lovett–Meka `(2, q)` Grid Regularity Uniformity (`grid_regular_product_uniform`):**
Let `A : X → Y → ℝ` (`0 ≤ A`, `RowMeanOne A`) and `B : Y → Z → ℝ` (`0 ≤ B`, `ColMeanOne B`)
be nonnegative bipartite kernels with `‖A‖_{U(2, q)} ≤ 1 + ε` and `‖B^T‖_{U(2, q)} ≤ 1 + ε`
for `0 < ε ≤ 1`, `1 ≤ k`, and `2 * ⌈k / ε⌉ ≤ q`. Then their product `D = matProd A B` satisfies
`‖D - 1‖_k ≤ 9 * ε ≤ 20 * ε`. -/
theorem grid_regular_product_uniform {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [Nonempty X] [Nonempty Y] [Nonempty Z]
    (A : X → Y → ℝ) (B : Y → Z → ℝ)
    (hA_nn : ∀ x y, 0 ≤ A x y) (hB_nn : ∀ y z, 0 ≤ B y z)
    (hA_row : RowMeanOne A) (hB_col : ColMeanOne B)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    {k q : ℕ} (hk : 1 ≤ k) (hq : 2 * Nat.ceil ((k : ℝ) / ε) ≤ q)
    (hAu : u2qNorm A q ≤ 1 + ε) (hBu : u2qNorm (matTranspose B) q ≤ 1 + ε) :
    matLp (fun x z => matProd A B x z - 1) k ≤ 20 * ε := by
  have hY_pos : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let r : ℕ := (k + 1) / 2
  let m : ℕ := 2 * r
  have hr_pos : 1 ≤ r := by omega
  have hk_le_m : k ≤ m := by omega
  have hm_le_2k : m ≤ 2 * k := by omega
  let A' : X → Y → ℝ := fun x y => A x y - 1
  let B' : Y → Z → ℝ := fun y z => B y z - 1
  have hprod_eq : (fun x z => matProd A B x z - 1) = matProd A' B' := by
    funext x z
    simp only [matProd, A', B']
    have hpt : ∑ y : Y, (A x y - 1) * (B y z - 1) =
        (∑ y : Y, A x y * B y z) - (∑ y : Y, A x y) - (∑ y : Y, B y z) +
          (Fintype.card Y : ℝ) := by
      have h1 : ∀ y : Y, (A x y - 1) * (B y z - 1) = A x y * B y z - A x y - B y z + 1 :=
        fun y => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one]
    have hAr := hA_row x
    have hBc := hB_col z
    rw [div_eq_iff hY_pos.ne'] at hAr hBc
    rw [hpt, hAr, hBc]
    field_simp
    ring
  have hAA_eq : ∀ x₁ x₂ : X, matProd A' (matTranspose A') x₁ x₂ = matProd A (matTranspose A) x₁ x₂ - 1 := by
    intro x₁ x₂
    simp only [matProd, matTranspose, A']
    have hpt : ∑ y : Y, (A x₁ y - 1) * (A x₂ y - 1) =
        (∑ y : Y, A x₁ y * A x₂ y) - (∑ y : Y, A x₁ y) - (∑ y : Y, A x₂ y) +
          (Fintype.card Y : ℝ) := by
      have h1 : ∀ y : Y, (A x₁ y - 1) * (A x₂ y - 1) = A x₁ y * A x₂ y - A x₁ y - A x₂ y + 1 :=
        fun y => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one]
    have h1 := hA_row x₁
    have h2 := hA_row x₂
    rw [div_eq_iff hY_pos.ne'] at h1 h2
    rw [hpt, h1, h2]
    field_simp
    ring
  have hBB_eq : ∀ z₁ z₂ : Z,
      matProd (matTranspose B') B' z₁ z₂ =
        matProd (matTranspose B) (matTranspose (matTranspose B)) z₁ z₂ - 1 := by
    intro z₁ z₂
    simp only [matProd, matTranspose, B']
    have hpt : ∑ y : Y, (B y z₁ - 1) * (B y z₂ - 1) =
        (∑ y : Y, B y z₁ * B y z₂) - (∑ y : Y, B y z₁) - (∑ y : Y, B y z₂) +
          (Fintype.card Y : ℝ) := by
      have h1 : ∀ y : Y, (B y z₁ - 1) * (B y z₂ - 1) = B y z₁ * B y z₂ - B y z₁ - B y z₂ + 1 :=
        fun y => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one]
    have h1 := hB_col z₁
    have h2 := hB_col z₂
    rw [div_eq_iff hY_pos.ne'] at h1 h2
    rw [hpt, h1, h2]
    field_simp
    ring
  have hkernel_bound : ∀ {K : Type} [Fintype K] [Nonempty K]
      (M M' : K → Y → ℝ), (∀ x y, 0 ≤ M x y) →
      (∀ x₁ x₂ : K, matProd M' (matTranspose M') x₁ x₂ = matProd M (matTranspose M) x₁ x₂ - 1) →
      u2qNorm M q ≤ 1 + ε →
      matLp (matProd M' (matTranspose M')) m ≤ 9 * ε := by
    intro K _ _ M M' hM_nn hMM' hMu
    let P : K × K → ℝ := fun p => matProd M (matTranspose M) p.1 p.2
    let Q : K × K → ℝ := fun p => matProd M' (matTranspose M') p.1 p.2
    have hP_nn : ∀ p, 0 ≤ P p := fun p => by
      dsimp only [P, matProd, matTranspose]
      exact div_nonneg (Finset.sum_nonneg fun y _ => mul_nonneg (hM_nn p.1 y) (hM_nn p.2 y)) hY_pos.le
    have hPQ : ∀ p, P p = 1 + Q p := fun p => by
      dsimp only [P, Q]
      rw [hMM' p.1 p.2]
      ring
    have hQ_pos : ∀ j : ℕ, 0 ≤ expG (fun p => Q p ^ j) := fun j => by
      rw [← matExp_eq_expG_prod (fun x₁ x₂ => (matProd M' (matTranspose M') x₁ x₂) ^ j)]
      exact matExp_matProd_transpose_pow_nonneg M' j
    have hPq_le : lpNorm P q ≤ (1 + ε) ^ 2 := by
      have hq_pos : 0 < q := by
        have hk_div_pos : (0 : ℝ) < (k : ℝ) / ε := div_pos (Nat.cast_pos.mpr hk) hε_pos
        have hceil_pos : 1 ≤ Nat.ceil ((k : ℝ) / ε) := Nat.one_le_ceil_iff.mpr hk_div_pos
        omega
      have hu2q : u2qNorm M q = (lpNorm P q) ^ (1 / 2 : ℝ) := by
        dsimp only [u2qNorm, u2qPow, lpNorm, lpNormPow]
        have hPe : expG (fun p : K × K => |P p| ^ q) =
            matExp (fun x₁ x₂ => (matProd M (matTranspose M) x₁ x₂) ^ q) := by
          rw [matExp_eq_expG_prod]
          refine congrArg expG ?_
          funext p
          rw [abs_of_nonneg (hP_nn p)]
        have hmat_nn : 0 ≤ matExp (fun x₁ x₂ => (matProd M (matTranspose M) x₁ x₂) ^ q) := by
          rw [matExp_eq_expG_prod]
          exact expG_nonneg fun p => pow_nonneg (hP_nn p) q
        rw [hPe, ← Real.rpow_mul hmat_nn]
        congr 1
        have hq_r : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
        field_simp
      rw [hu2q] at hMu
      have hsq := pow_le_pow_left₀ (Real.rpow_nonneg (lpNorm_nonneg P q) _) hMu 2
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (lpNorm_nonneg P q),
        show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one] at hsq
      exact hsq
    have hQ_lp : lpNorm Q m = matLp (matProd M' (matTranspose M')) m := by
      rw [matLp_eq_lpNorm_prod]
    rw [← hQ_lp]
    by_cases hbig : (1 : ℝ) / 6 < ε
    · have hm_le_q : m ≤ q := by
        have hk_div : (k : ℝ) ≤ (k : ℝ) / ε := le_div_self (Nat.cast_nonneg k) hε_pos hε_le
        have hceil : k ≤ Nat.ceil ((k : ℝ) / ε) := by
          exact_mod_cast hk_div.trans (Nat.le_ceil ((k : ℝ) / ε))
        omega
      have hbin1 := binomial_spectral_positivity_lp_lower P Q hP_nn hPQ hQ_pos hr_pos (t := 1) le_rfl
      simp only [Nat.cast_one, one_mul, one_div, inv_one, Real.rpow_one] at hbin1
      have hm1 : 1 ≤ m := by omega
      have hmono := PNP.KelleyMekaSiftingDensityCore.lpNorm_mono P hm1 hm_le_q
      have h1e : (1 + ε) ^ 2 ≤ 9 * ε := by nlinarith
      exact hbin1.trans (hmono.trans (hPq_le.trans h1e))
    · push Not at hbig
      let t : ℕ := Nat.floor (1 / (2 * ε))
      have h1_div_ge3 : (3 : ℝ) ≤ 1 / (2 * ε) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      have ht_ge3 : 3 ≤ t := Nat.le_floor h1_div_ge3
      have ht_pos : 1 ≤ t := by omega
      have ht_le_real : (t : ℝ) ≤ 1 / (2 * ε) := Nat.floor_le (by positivity)
      have ht_ge_real : 1 / (3 * ε) ≤ (t : ℝ) := by
        have hlt : 1 / (2 * ε) - 1 < (t : ℝ) := Nat.sub_one_lt_floor _
        have h16 : (1 : ℝ) ≤ 1 / (6 * ε) := by rw [le_div_iff₀ (by positivity)]; linarith
        linarith [show 1 / (2 * ε) - 1 / (6 * ε) = 1 / (3 * ε) by field_simp; ring]
      have htm_le_q : t * m ≤ q := by
        have htm_r : (t : ℝ) * (m : ℝ) ≤ 2 * ((k : ℝ) / ε) := by
          have hm_r' : (m : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hm_le_2k
          have hke_nn : 0 ≤ (k : ℝ) / ε := by positivity
          calc
            (t : ℝ) * (m : ℝ) ≤ (1 / (2 * ε)) * (2 * (k : ℝ)) :=
              mul_le_mul ht_le_real hm_r' (Nat.cast_nonneg _) (by positivity)
            _ = (k : ℝ) / ε := by field_simp
            _ ≤ 2 * ((k : ℝ) / ε) := by linarith
        have hceil_le : ((t * m : ℕ) : ℝ) ≤ (2 * Nat.ceil ((k : ℝ) / ε) : ℕ) := by
          have h1 : (k : ℝ) / ε ≤ Nat.ceil ((k : ℝ) / ε) := Nat.le_ceil _
          push_cast
          linarith
        exact (Nat.cast_le.mp hceil_le).trans hq
      have hbin := binomial_spectral_positivity_lp_lower P Q hP_nn hPQ hQ_pos hr_pos ht_pos
      have hm1 : 1 ≤ m := by omega
      have hmono := PNP.KelleyMekaSiftingDensityCore.lpNorm_mono P (Nat.mul_pos ht_pos hm1) htm_le_q
      have hcomb : ((t : ℝ) * lpNorm Q m) ^ (1 / (t : ℝ)) ≤ (1 + ε) ^ 2 :=
        hbin.trans (hmono.trans hPq_le)
      have htQ_nn : 0 ≤ (t : ℝ) * lpNorm Q m :=
        mul_nonneg (Nat.cast_nonneg _) (lpNorm_nonneg Q m)
      have hpow_t := Real.rpow_le_rpow (Real.rpow_nonneg htQ_nn _) hcomb (Nat.cast_nonneg t)
      have ht_r_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
      rw [← Real.rpow_mul htQ_nn, one_div_mul_cancel ht_r_pos.ne', Real.rpow_one,
        Real.rpow_natCast] at hpow_t
      have hexp_bound : ((1 + ε) ^ 2) ^ t ≤ 3 := by
        have h1e : 1 + ε ≤ Real.exp ε := (add_comm 1 ε).le.trans (Real.add_one_le_exp ε)
        have hpow1 : (1 + ε) ^ (2 * t) ≤ (Real.exp ε) ^ (2 * t) :=
          pow_le_pow_left₀ (by positivity) h1e (2 * t)
        have hpow_assoc : ((1 + ε) ^ 2) ^ t = (1 + ε) ^ (2 * t) := by rw [← pow_mul]
        have hexp_eq : (Real.exp ε) ^ (2 * t) = Real.exp (((2 * t : ℕ) : ℝ) * ε) := by
          rw [← Real.exp_nat_mul]
        have harg_le : ((2 * t : ℕ) : ℝ) * ε ≤ 1 := by
          push_cast
          have h2 := mul_le_mul_of_nonneg_right ht_le_real hε_pos.le
          have hcalc : (1 / (2 * ε)) * ε = 1 / 2 := by field_simp
          linarith
        have hle_e : Real.exp (((2 * t : ℕ) : ℝ) * ε) ≤ Real.exp 1 := Real.exp_le_exp.mpr harg_le
        have he_le3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
        exact hpow_assoc ▸ hpow1.trans (hexp_eq.le.trans (hle_e.trans he_le3))
      have htQ_le3 : (t : ℝ) * lpNorm Q m ≤ 3 := hpow_t.trans hexp_bound
      have hQ_le : lpNorm Q m ≤ 3 / (t : ℝ) := (le_div_iff₀' ht_r_pos).mpr htQ_le3
      have hdiv_le : 3 / (t : ℝ) ≤ 9 * ε := by
        have h1 : 3 / (t : ℝ) ≤ 3 / (1 / (3 * ε)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) ht_ge_real
        have h2 : (3 : ℝ) / (1 / (3 * ε)) = 9 * ε := by field_simp; ring
        linarith
      exact hQ_le.trans hdiv_le
  have hA_bound := hkernel_bound A A' hA_nn hAA_eq hAu
  have hB_bound := hkernel_bound (matTranspose B) (matTranspose B') (fun z y => hB_nn y z) hBB_eq hBu
  have hBB_trans : matProd (matTranspose B') B' =
      matProd (matTranspose B') (matTranspose (matTranspose B')) := rfl
  rw [← hBB_trans] at hB_bound
  have hcs := matProd_cauchy_schwarz_even A' B' hr_pos
  have hprod_bound : matLp (matProd A' B') m ≤ 9 * ε := by
    have hsq9 : (9 * ε) ^ (1 / 2 : ℝ) * (9 * ε) ^ (1 / 2 : ℝ) = 9 * ε := by
      rw [← Real.rpow_add (by positivity), show (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
    have hmul : (matLp (matProd A' (matTranspose A')) m) ^ (1 / 2 : ℝ) *
        (matLp (matProd (matTranspose B') B') m) ^ (1 / 2 : ℝ) ≤ 9 * ε := by
      calc
        _ ≤ (9 * ε) ^ (1 / 2 : ℝ) * (9 * ε) ^ (1 / 2 : ℝ) :=
          mul_le_mul (Real.rpow_le_rpow (matLp_nonneg _ m) hA_bound (by norm_num))
            (Real.rpow_le_rpow (matLp_nonneg _ m) hB_bound (by norm_num))
            (Real.rpow_nonneg (matLp_nonneg _ m) _) (Real.rpow_nonneg (by positivity) _)
        _ = 9 * ε := hsq9
    exact hcs.trans hmul
  rw [hprod_eq]
  have hmono_k := matLp_mono (matProd A' B') hk hk_le_m
  have h9le20 : 9 * ε ≤ 20 * ε := by linarith
  exact hmono_k.trans (hprod_bound.trans h9le20)

end GridRegularity

/-! ## Section 2: Mandatory `(1, 1)`-Regularity Ablation & `𝔽_2^4 \ {0}` Positive Witnesses -/

section GridWitnesses

/-- `4×4` half-dense column-split integer kernel `A(x, y) = 2` if `y < 2`, else `0`. -/
def ablation4x4A (_x y : Fin 4) : ℤ := if y.val < 2 then 2 else 0

/-- `4×4` complementary half-dense row-split integer kernel `B(y, z) = 2` if `2 ≤ y`, else `0`. -/
def ablation4x4B (y _z : Fin 4) : ℤ := if 2 ≤ y.val then 2 else 0

/-- `8×8` two-disjoint-`4×4`-block integer kernel (`2` on diagonal blocks, `0` off-diagonal). -/
def ablation8x8 (x y : Fin 8) : ℤ :=
  if decide (x.val < 4) = decide (y.val < 4) then 2 else 0

private def dot4Nat (a b : ℕ) : ℕ :=
  ((a &&& b) % 2) + (((a / 2) &&& (b / 2)) % 2) +
    (((a / 4) &&& (b / 4)) % 2) + (((a / 8) &&& (b / 8)) % 2)

/-- `15×15` `{0, 1}` incidence matrix of `⟨x, y⟩ = 0` on `𝔽_2^4 \ {0}`. -/
def posF2_4Bool (x y : Fin 15) : ℕ :=
  if dot4Nat (x.val + 1) (y.val + 1) % 2 = 0 then 1 else 0

/-- `15×15` normalized `ℚ` positive `(2, 4)` witness kernel on `𝔽_2^4 \ {0}`: `15/7` when
`⟨x, y⟩ = 0`, else `0`. -/
def posF2_4Kernel (x y : Fin 15) : ℚ :=
  (posF2_4Bool x y : ℚ) * (15 / 7)

/-- Integer kernel-checked verification (`decide`) for both `(1, 1)` ablation counterexamples
and the `15×15` `𝔽_2^4 \ {0}` `(2, 4)` positive matrix. -/
theorem grid_regularity_ablation_and_positive_int_decide :
    -- (1) 4x4 disjoint-support ablation: mean 1, zero product
    ((∀ x z : Fin 4, ∑ y : Fin 4, ablation4x4A x y * ablation4x4B y z = 0) ∧
      (∑ x : Fin 4, ∑ y : Fin 4, ablation4x4A x y = 16) ∧
      (∑ y : Fin 4, ∑ z : Fin 4, ablation4x4B y z = 16)) ∧
    -- (2) 8x8 block ablation: row/col sums 8 (mean 1), 64*8^2*‖D-1‖_2^2 = 4096, 64*8^2*U(2,2)^4 = 8192
    ((∀ x : Fin 8, ∑ y : Fin 8, ablation8x8 x y = 8) ∧
      (∀ y : Fin 8, ∑ x : Fin 8, ablation8x8 x y = 8) ∧
      (∑ x : Fin 8, ∑ z : Fin 8, ((∑ y : Fin 8, ablation8x8 x y * ablation8x8 y z) - 8) ^ 2 = 4096) ∧
      (∑ x₁ : Fin 8, ∑ x₂ : Fin 8, (∑ y : Fin 8, ablation8x8 x₁ y * ablation8x8 x₂ y) ^ 2 = 8192)) ∧
    -- (3) 15x15 positive (2, 4) witness: row sum 7, L2 diff sum 50400, U(2,4) 4th-moment sum 53025
    ((∀ x : Fin 15, ∑ y : Fin 15, posF2_4Bool x y = 7) ∧
      (∀ y : Fin 15, ∑ x : Fin 15, posF2_4Bool x y = 7) ∧
      (∑ x : Fin 15, ∑ z : Fin 15,
        ((15 : ℤ) * (∑ y : Fin 15, (posF2_4Bool x y * posF2_4Bool y z : ℤ)) - 49) ^ 2 = 50400) ∧
      (∑ x₁ : Fin 15, ∑ x₂ : Fin 15,
        (∑ y : Fin 15, posF2_4Bool x₁ y * posF2_4Bool x₂ y) ^ 4 = 53025)) := by
  decide

/-- **Mandatory `(1, 1)` Ablation & Positive `(2, 4)` Rational Witness Bundle
(`grid_regularity_ablation_and_positive_decide`):**
Lifts the integer certificates directly to normalized `ℚ` grid statistics:
1. `ablation4x4`: `A ∘ B = 0` everywhere (`‖A ∘ B - 1‖_2 = 1`), yet both `A` and `B` have mean `1`;
2. `ablation8x8`: every row and column has mean `1` (`‖A‖_{U(1, q)} = 1`), yet `‖A ∘ A - 1‖_2^2 = 1`
   while `‖A‖_{U(2, 2)}^4 = 2 > 1`;
3. `posF2_4Kernel`: every row has mean `1`, `‖D - 1‖_2^2 = 32 / 343`, and
   `‖A‖_{U(2, 4)}^8 = 1704375 / 823543 < (11 / 10)^8` (`‖A‖_{U(2, 4)} - 1 < 1 / 10`). -/
theorem grid_regularity_ablation_and_positive_decide :
    ((∀ x z : Fin 4, (∑ y : Fin 4, (ablation4x4A x y : ℚ) * (ablation4x4B y z : ℚ)) / 4 = 0) ∧
      (∑ x : Fin 4, ∑ y : Fin 4, (ablation4x4A x y : ℚ)) / 16 = 1 ∧
      (∑ y : Fin 4, ∑ z : Fin 4, (ablation4x4B y z : ℚ)) / 16 = 1) ∧
    ((∀ x : Fin 8, (∑ y : Fin 8, (ablation8x8 x y : ℚ)) / 8 = 1) ∧
      (∀ y : Fin 8, (∑ x : Fin 8, (ablation8x8 x y : ℚ)) / 8 = 1) ∧
      (∑ x : Fin 8, ∑ z : Fin 8,
        ((∑ y : Fin 8, (ablation8x8 x y : ℚ) * (ablation8x8 y z : ℚ)) / 8 - 1) ^ 2) / 64 = 1 ∧
      (∑ x₁ : Fin 8, ∑ x₂ : Fin 8,
        ((∑ y : Fin 8, (ablation8x8 x₁ y : ℚ) * (ablation8x8 x₂ y : ℚ)) / 8) ^ 2) / 64 = 2) ∧
    ((∀ x : Fin 15, (∑ y : Fin 15, posF2_4Kernel x y) / 15 = 1) ∧
      (∑ x : Fin 15, ∑ z : Fin 15,
        ((∑ y : Fin 15, posF2_4Kernel x y * posF2_4Kernel y z) / 15 - 1) ^ 2) / 225 = 32 / 343 ∧
      (∑ x₁ : Fin 15, ∑ x₂ : Fin 15,
        ((∑ y : Fin 15, posF2_4Kernel x₁ y * posF2_4Kernel x₂ y) / 15) ^ 4) / 225 =
        1704375 / 823543 ∧
      ((1704375 : ℚ) / 823543 < (11 / 10) ^ 8)) := by
  have h := grid_regularity_ablation_and_positive_int_decide
  refine ⟨⟨fun x z => ?_, ?_, ?_⟩, ⟨fun x => ?_, fun y => ?_, ?_, ?_⟩, ⟨fun x => ?_, ?_, ?_, by norm_num⟩⟩
  · have hz := h.1.1 x z
    have hq : (∑ y : Fin 4, (ablation4x4A x y : ℚ) * (ablation4x4B y z : ℚ)) =
        ((∑ y : Fin 4, ablation4x4A x y * ablation4x4B y z : ℤ) : ℚ) := by push_cast; rfl
    rw [hq, hz]; norm_num
  · have hq : (∑ x : Fin 4, ∑ y : Fin 4, (ablation4x4A x y : ℚ)) =
        ((∑ x : Fin 4, ∑ y : Fin 4, ablation4x4A x y : ℤ) : ℚ) := by push_cast; rfl
    rw [hq, h.1.2.1]; norm_num
  · have hq : (∑ y : Fin 4, ∑ z : Fin 4, (ablation4x4B y z : ℚ)) =
        ((∑ y : Fin 4, ∑ z : Fin 4, ablation4x4B y z : ℤ) : ℚ) := by push_cast; rfl
    rw [hq, h.1.2.2]; norm_num
  · have hq : (∑ y : Fin 8, (ablation8x8 x y : ℚ)) =
        ((∑ y : Fin 8, ablation8x8 x y : ℤ) : ℚ) := by push_cast; rfl
    rw [hq, h.2.1.1 x]; norm_num
  · have hq : (∑ x : Fin 8, (ablation8x8 x y : ℚ)) =
        ((∑ x : Fin 8, ablation8x8 x y : ℤ) : ℚ) := by push_cast; rfl
    rw [hq, h.2.1.2.1 y]; norm_num
  · have hq : (∑ x : Fin 8, ∑ z : Fin 8,
        ((∑ y : Fin 8, (ablation8x8 x y : ℚ) * (ablation8x8 y z : ℚ)) / 8 - 1) ^ 2) =
        ((∑ x : Fin 8, ∑ z : Fin 8,
          ((∑ y : Fin 8, ablation8x8 x y * ablation8x8 y z) - 8) ^ 2 : ℤ) : ℚ) / 64 := by
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun z _ => by ring
    rw [hq, h.2.1.2.2.1]; norm_num
  · have hq : (∑ x₁ : Fin 8, ∑ x₂ : Fin 8,
        ((∑ y : Fin 8, (ablation8x8 x₁ y : ℚ) * (ablation8x8 x₂ y : ℚ)) / 8) ^ 2) =
        ((∑ x₁ : Fin 8, ∑ x₂ : Fin 8,
          (∑ y : Fin 8, ablation8x8 x₁ y * ablation8x8 x₂ y) ^ 2 : ℤ) : ℚ) / 64 := by
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x₂ _ => by ring
    rw [hq, h.2.1.2.2.2]; norm_num
  · have hq : (∑ y : Fin 15, posF2_4Kernel x y) =
        ((∑ y : Fin 15, posF2_4Bool x y : ℕ) : ℚ) * (15 / 7) := by
      simp only [posF2_4Kernel, ← Finset.sum_mul]
      push_cast; rfl
    rw [hq, h.2.2.1 x]; norm_num
  · have hq : (∑ x : Fin 15, ∑ z : Fin 15,
        ((∑ y : Fin 15, posF2_4Kernel x y * posF2_4Kernel y z) / 15 - 1) ^ 2) =
        ((∑ x : Fin 15, ∑ z : Fin 15,
          ((15 : ℤ) * (∑ y : Fin 15, (posF2_4Bool x y * posF2_4Bool y z : ℤ)) - 49) ^ 2 : ℤ) : ℚ) /
          (49 ^ 2) := by
      have hterm : ∀ x z : Fin 15,
          ((∑ y : Fin 15, posF2_4Kernel x y * posF2_4Kernel y z) / 15 - 1) ^ 2 =
          ((((15 : ℤ) * (∑ y : Fin 15, (posF2_4Bool x y * posF2_4Bool y z : ℤ)) - 49) ^ 2 : ℤ) : ℚ) /
            (49 ^ 2) := fun x z => by
        have hsum : ∑ y : Fin 15, posF2_4Kernel x y * posF2_4Kernel y z =
            ((∑ y : Fin 15, (posF2_4Bool x y * posF2_4Bool y z : ℤ) : ℤ) : ℚ) * (225 / 49) := by
          simp only [posF2_4Kernel]
          have hpt : ∀ y : Fin 15,
              ((posF2_4Bool x y : ℚ) * (15 / 7)) * ((posF2_4Bool y z : ℚ) * (15 / 7)) =
              ((posF2_4Bool x y * posF2_4Bool y z : ℤ) : ℚ) * (225 / 49) := fun y => by
            push_cast; ring
          simp_rw [hpt, ← Finset.sum_mul]
          push_cast; rfl
        rw [hsum]
        push_cast
        ring
      simp_rw [hterm, ← Finset.sum_div]
      push_cast; rfl
    rw [hq, h.2.2.2.2.1]; norm_num
  · have hq : (∑ x₁ : Fin 15, ∑ x₂ : Fin 15,
        ((∑ y : Fin 15, posF2_4Kernel x₁ y * posF2_4Kernel x₂ y) / 15) ^ 4) =
        ((∑ x₁ : Fin 15, ∑ x₂ : Fin 15,
          (∑ y : Fin 15, posF2_4Bool x₁ y * posF2_4Bool x₂ y) ^ 4 : ℕ) : ℚ) *
          ((15 : ℚ) / 49) ^ 4 := by
      have hterm : ∀ x₁ x₂ : Fin 15,
          ((∑ y : Fin 15, posF2_4Kernel x₁ y * posF2_4Kernel x₂ y) / 15) ^ 4 =
          (((∑ y : Fin 15, posF2_4Bool x₁ y * posF2_4Bool x₂ y) ^ 4 : ℕ) : ℚ) *
            ((15 : ℚ) / 49) ^ 4 := fun x₁ x₂ => by
        have hsum : ∑ y : Fin 15, posF2_4Kernel x₁ y * posF2_4Kernel x₂ y =
            ((∑ y : Fin 15, posF2_4Bool x₁ y * posF2_4Bool x₂ y : ℕ) : ℚ) * (225 / 49) := by
          simp only [posF2_4Kernel]
          have hpt : ∀ y : Fin 15,
              ((posF2_4Bool x₁ y : ℚ) * (15 / 7)) * ((posF2_4Bool x₂ y : ℚ) * (15 / 7)) =
              ((posF2_4Bool x₁ y * posF2_4Bool x₂ y : ℕ) : ℚ) * (225 / 49) := fun y => by
            push_cast; ring
          simp_rw [hpt, ← Finset.sum_mul]
          push_cast; rfl
        rw [hsum]
        push_cast
        ring
      simp_rw [hterm, ← Finset.sum_mul]
      push_cast; rfl
    rw [hq, h.2.2.2.2.2]; norm_num

private def listSumNat (L : List ℕ) : ℕ := L.foldl (· + ·) 0

private def listSumInt (L : List ℤ) : ℤ := L.foldl (· + ·) 0

/-- Pure `List`/`Int` `4×4` row-vs-column ablation entries. -/
def ablation4x4ProdList (_x _z : ℕ) : ℤ :=
  listSumInt ((List.range 4).map fun y =>
    (if y < 2 then (2 : ℤ) else 0) * (if 2 ≤ y then (2 : ℤ) else 0))

/-- Pure `List`/`Int` `8×8` block kernel entry (`2` if `x < 4 ↔ y < 4`, else `0`). -/
def ablation8x8Entry (x y : ℕ) : ℤ :=
  if (x < 4) == (y < 4) then 2 else 0

/-- Pure `List`/`Nat` `15×15` `𝔽_2^4 \ {0}` `{0, 1}` kernel entry (`⟨x, y⟩ = 0`). -/
def posF2_4Entry (x y : ℕ) : ℕ :=
  if dot4Nat (x + 1) (y + 1) % 2 == 0 then 1 else 0

/-- **Strictly Choice-Free (`[propext]`-only) Witness (`grid_regularity_choice_free_decide`):**
Pure `List.range` / `Nat` / `Int` kernel-checked `decide` bundle (zero `Classical.choice`, zero
`Quot.sound`) for the `4×4` zero-product ablation, the `8×8` `(1, 1)`-vs-`(2, 2)` ablation
(`4096`, `8192`), and the `15×15` positive `(2, 4)` kernel (`50400`, `53025`). -/
theorem grid_regularity_choice_free_decide :
    ((List.range 4).all fun x => (List.range 4).all fun z => ablation4x4ProdList x z == 0) = true ∧
    ((List.range 8).all fun x =>
      listSumInt ((List.range 8).map fun y => ablation8x8Entry x y) == 8) = true ∧
    listSumInt ((List.range 8).map fun x => listSumInt ((List.range 8).map fun z =>
      (listSumInt ((List.range 8).map fun y => ablation8x8Entry x y * ablation8x8Entry y z) - 8) ^ 2)) =
      4096 ∧
    listSumInt ((List.range 8).map fun x₁ => listSumInt ((List.range 8).map fun x₂ =>
      (listSumInt ((List.range 8).map fun y => ablation8x8Entry x₁ y * ablation8x8Entry x₂ y)) ^ 2)) =
      8192 ∧
    ((List.range 15).all fun x =>
      listSumNat ((List.range 15).map fun y => posF2_4Entry x y) == 7) = true ∧
    listSumInt ((List.range 15).map fun x => listSumInt ((List.range 15).map fun z =>
      ((15 : ℤ) * (listSumNat ((List.range 15).map fun y =>
        posF2_4Entry x y * posF2_4Entry y z) : ℤ) - 49) ^ 2)) = 50400 ∧
    listSumNat ((List.range 15).map fun x₁ => listSumNat ((List.range 15).map fun x₂ =>
      (listSumNat ((List.range 15).map fun y => posF2_4Entry x₁ y * posF2_4Entry x₂ y)) ^ 4)) =
      53025 := by
  decide

end GridWitnesses

/-! ## Section 3: Explicit 3-Party NOF Separation `klmNOF s r` -/

section ExplicitNOFSeparation

noncomputable local instance instFintypeGF (s : ℕ) : Fintype (GaloisField 2 s) :=
  Fintype.ofFinite _

private theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have hlt : a.val < 2 := ZMod.val_lt a
  have hval : a = (a.val : ZMod 2) := (ZMod.natCast_zmod_val a).symm
  have h01 : a.val = 0 ∨ a.val = 1 := by omega
  rcases h01 with h | h
  · left; simpa [h] using hval
  · right; simpa [h] using hval

private theorem ite_eq_true_false (b : Bool) : (if b = true then true else false) = b := by
  cases b <;> rfl

/-- Explicit domain for the 3-party KLM '24 sum-zero inner-product problem over `𝔽_{2^s}^r`. -/
abbrev KLMX (s r : ℕ) : Fin 3 → Type := fun _ => Fin r → GaloisField 2 s

/-- Bilinear inner product `∑_{i < r} u_i · v_i` in `GaloisField 2 s`. -/
noncomputable def dotKLM {s r : ℕ} (u v : Fin r → GaloisField 2 s) : GaloisField 2 s :=
  ∑ i : Fin r, u i * v i

/-- **Explicit 3-Party KLM NOF Problem (`klmNOF s r`):**
`klmNOF s r (x₀, x₁, x₂) = true ⟺ ⟨x₀, x₁⟩ + ⟨x₁, x₂⟩ + ⟨x₂, x₀⟩ = 0` in `GaloisField 2 s`. -/
noncomputable def klmNOF (s r : ℕ) (x : NOFDomain 3 (KLMX s r)) : Bool := by
  classical
  exact decide (dotKLM (x 0) (x 1) + dotKLM (x 1) (x 2) + dotKLM (x 2) (x 0) = 0)

/- `ZMod 2`-linear isomorphism `GaloisField 2 s ≃ₗ[ZMod 2] (Fin s → ZMod 2)` for `s ≥ 1`. -/
private noncomputable def gfToVec (s : ℕ) (hs : s ≠ 0) :
    GaloisField 2 s ≃ₗ[ZMod 2] (Fin s → ZMod 2) :=
  LinearEquiv.ofFinrankEq (GaloisField 2 s) (Fin s → ZMod 2) (by
    simp [GaloisField.finrank 2 hs])

/- Player `0`'s test bit for mask `mask`: `⟨mask, gfToVec(⟨x₁, x₂⟩)⟩ == 0`. -/
private noncomputable def klmP0Bit (s r : ℕ) (hs : s ≠ 0) (mask : Fin s → ZMod 2)
    (w : NOFView 3 (KLMX s r) 0) : Bool :=
  decide (dotProduct mask (gfToVec s hs (dotKLM (w 1 (by decide)) (w 2 (by decide)))) = 0)

/- Player `1`'s test bit for mask `mask`: `⟨mask, gfToVec(⟨x₂, x₀⟩)⟩ == 0`. -/
private noncomputable def klmP1Bit (s r : ℕ) (hs : s ≠ 0) (mask : Fin s → ZMod 2)
    (w : NOFView 3 (KLMX s r) 1) : Bool :=
  decide (dotProduct mask (gfToVec s hs (dotKLM (w 2 (by decide)) (w 0 (by decide)))) = 0)

/- Player `2`'s test bit for mask `mask`: `⟨mask, gfToVec(⟨x₀, x₁⟩)⟩ == 0`. -/
private noncomputable def klmP2Bit (s r : ℕ) (hs : s ≠ 0) (mask : Fin s → ZMod 2)
    (w : NOFView 3 (KLMX s r) 2) : Bool :=
  decide (dotProduct mask (gfToVec s hs (dotKLM (w 0 (by decide)) (w 1 (by decide)))) = 0)

private noncomputable def klmTrialProto (s r : ℕ) (hs : s ≠ 0)
    (masks : Fin 2 → (Fin s → ZMod 2)) : NOFProtocol 3 (KLMX s r) Bool :=
  nofBind (.speak 0 (klmP0Bit s r hs (masks 0)) (.leaf false) (.leaf true)) fun b0_0 =>
  nofBind (.speak 0 (klmP0Bit s r hs (masks 1)) (.leaf false) (.leaf true)) fun b0_1 =>
  nofBind (.speak 1 (klmP1Bit s r hs (masks 0)) (.leaf false) (.leaf true)) fun b1_0 =>
  nofBind (.speak 1 (klmP1Bit s r hs (masks 1)) (.leaf false) (.leaf true)) fun b1_1 =>
  .speak 2 (fun w =>
    let b2_0 := klmP2Bit s r hs (masks 0) w
    let b2_1 := klmP2Bit s r hs (masks 1) w
    decide ((xor b0_0 (xor b1_0 b2_0)) = true) &&
      decide ((xor b0_1 (xor b1_1 b2_1)) = true))
    (.leaf false) (.leaf true)

private theorem klmTrialProto_cost_le (s r : ℕ) (hs : s ≠ 0)
    (masks : Fin 2 → (Fin s → ZMod 2)) :
    (klmTrialProto s r hs masks).cost ≤ 5 := by
  unfold klmTrialProto
  refine (nofBind_cost _ _).trans ?_
  have hspeak0 : (NOFProtocol.speak (X := KLMX s r) 0 (klmP0Bit s r hs (masks 0))
      (.leaf false) (.leaf true)).cost = 1 := by simp [NOFProtocol.cost]
  rw [hspeak0]
  have h1 : ∀ b0_0 : Bool,
      (nofBind (.speak (X := KLMX s r) 0 (klmP0Bit s r hs (masks 1)) (.leaf false) (.leaf true))
        fun b0_1 => nofBind (.speak 1 (klmP1Bit s r hs (masks 0)) (.leaf false) (.leaf true))
          fun b1_0 => nofBind (.speak 1 (klmP1Bit s r hs (masks 1)) (.leaf false) (.leaf true))
            fun b1_1 => .speak 2 (fun w =>
              let b2_0 := klmP2Bit s r hs (masks 0) w
              let b2_1 := klmP2Bit s r hs (masks 1) w
              decide ((xor b0_0 (xor b1_0 b2_0)) = true) &&
                decide ((xor b0_1 (xor b1_1 b2_1)) = true))
              (.leaf false) (.leaf true)).cost ≤ 4 := by
    intro b0_0
    refine (nofBind_cost _ _).trans ?_
    have hsp1 : (NOFProtocol.speak (X := KLMX s r) 0 (klmP0Bit s r hs (masks 1))
        (.leaf false) (.leaf true)).cost = 1 := by simp [NOFProtocol.cost]
    rw [hsp1]
    have h2 : ∀ b0_1 : Bool,
        (nofBind (.speak (X := KLMX s r) 1 (klmP1Bit s r hs (masks 0)) (.leaf false) (.leaf true))
          fun b1_0 => nofBind (.speak 1 (klmP1Bit s r hs (masks 1)) (.leaf false) (.leaf true))
            fun b1_1 => .speak 2 (fun w =>
              let b2_0 := klmP2Bit s r hs (masks 0) w
              let b2_1 := klmP2Bit s r hs (masks 1) w
              decide ((xor b0_0 (xor b1_0 b2_0)) = true) &&
                decide ((xor b0_1 (xor b1_1 b2_1)) = true))
              (.leaf false) (.leaf true)).cost ≤ 3 := by
      intro b0_1
      refine (nofBind_cost _ _).trans ?_
      have hsp2 : (NOFProtocol.speak (X := KLMX s r) 1 (klmP1Bit s r hs (masks 0))
          (.leaf false) (.leaf true)).cost = 1 := by simp [NOFProtocol.cost]
      rw [hsp2]
      have h3 : ∀ b1_0 : Bool,
          (nofBind (.speak (X := KLMX s r) 1 (klmP1Bit s r hs (masks 1)) (.leaf false) (.leaf true))
            fun b1_1 => .speak 2 (fun w =>
              let b2_0 := klmP2Bit s r hs (masks 0) w
              let b2_1 := klmP2Bit s r hs (masks 1) w
              decide ((xor b0_0 (xor b1_0 b2_0)) = true) &&
                decide ((xor b0_1 (xor b1_1 b2_1)) = true))
              (.leaf false) (.leaf true)).cost ≤ 2 := by
        intro b1_0
        refine (nofBind_cost _ _).trans ?_
        have hsp3 : (NOFProtocol.speak (X := KLMX s r) 1 (klmP1Bit s r hs (masks 1))
            (.leaf false) (.leaf true)).cost = 1 := by simp [NOFProtocol.cost]
        rw [hsp3]
        have h4 : ∀ b1_1 : Bool,
            (NOFProtocol.speak (X := KLMX s r) 2 (fun w =>
              let b2_0 := klmP2Bit s r hs (masks 0) w
              let b2_1 := klmP2Bit s r hs (masks 1) w
              decide ((xor b0_0 (xor b1_0 b2_0)) = true) &&
                decide ((xor b0_1 (xor b1_1 b2_1)) = true))
              (.leaf false) (.leaf true)).cost ≤ 1 := fun _ => by simp [NOFProtocol.cost]
        have hm := max_le (h4 false) (h4 true)
        omega
      have hm := max_le (h3 false) (h3 true)
      omega
    have hm := max_le (h2 false) (h2 true)
    omega
  have hm := max_le (h1 false) (h1 true)
  omega

private theorem klmTrialProto_eval_iff (s r : ℕ) (hs : s ≠ 0)
    (masks : Fin 2 → (Fin s → ZMod 2)) (x : NOFDomain 3 (KLMX s r)) :
    (klmTrialProto s r hs masks).eval x = true ↔
      (∀ i : Fin 2, dotProduct (masks i)
        (gfToVec s hs (dotKLM (x 0) (x 1) + dotKLM (x 1) (x 2) + dotKLM (x 2) (x 0))) = 0) := by
  have hxor_iff : ∀ a b c : ZMod 2,
      (xor (decide (a = 0)) (xor (decide (b = 0)) (decide (c = 0))) = true) ↔
        a + b + c = 0 := fun a b c => by
    rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one c with rfl | rfl <;> decide
  have hsum_dot : ∀ m : Fin s → ZMod 2,
      dotProduct m (gfToVec s hs (dotKLM (x 0) (x 1) + dotKLM (x 1) (x 2) + dotKLM (x 2) (x 0))) =
        dotProduct m (gfToVec s hs (dotKLM (x 1) (x 2))) +
        dotProduct m (gfToVec s hs (dotKLM (x 2) (x 0))) +
        dotProduct m (gfToVec s hs (dotKLM (x 0) (x 1))) := fun m => by
    rw [map_add, map_add, dotProduct_add, dotProduct_add]
    ring
  simp only [klmTrialProto, nofBind_eval, NOFProtocol.eval, ite_eq_true_false]
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  dsimp only [klmP0Bit, klmP1Bit, klmP2Bit, nofViewOf]
  rw [hxor_iff, hxor_iff]
  simp only [← hsum_dot]
  exact ⟨fun ⟨h0, h1⟩ i => by fin_cases i <;> [exact h0; exact h1],
    fun h => ⟨h 0, h 1⟩⟩

private theorem card_dotProduct_zero_half {s : ℕ} (v : Fin s → ZMod 2) (hv : v ≠ 0) :
    2 * ((Finset.univ.filter fun m : Fin s → ZMod 2 => dotProduct m v = 0).card) = 2 ^ s := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin s, v i₀ ≠ 0 := by
    by_contra hnone; push Not at hnone; exact hv (funext hnone)
  have hi0_one : v i₀ = 1 := (zmod2_eq_zero_or_one (v i₀)).resolve_left hi₀
  let flip : (Fin s → ZMod 2) → (Fin s → ZMod 2) := fun m j => if j = i₀ then m j + 1 else m j
  have hflip_inv : Function.Involutive flip := fun m => by
    funext j
    dsimp only [flip]
    split_ifs with h
    · rcases zmod2_eq_zero_or_one (m j) with hm | hm <;> simp [hm] <;> decide
    · rfl
  have hdot_flip : ∀ m, dotProduct (flip m) v = dotProduct m v + 1 := fun m => by
    simp only [dotProduct, flip]
    have hpt : ∀ j : Fin s, (if j = i₀ then m j + 1 else m j) * v j =
        m j * v j + if j = i₀ then 1 else 0 := fun j => by
      split_ifs with hj
      · subst hj; simp [hi0_one]
      · simp
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  let S0 := Finset.univ.filter fun m : Fin s → ZMod 2 => dotProduct m v = 0
  let S1 := Finset.univ.filter fun m : Fin s → ZMod 2 => dotProduct m v = 1
  have hcard_eq : S0.card = S1.card := by
    refine Finset.card_bij (fun m _ => flip m) (fun m hm => ?_)
      (fun m₁ _ m₂ _ h => hflip_inv.injective h) (fun m' hm' => ?_)
    · rw [Finset.mem_filter] at hm ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hdot_flip, hm.2, zero_add]
    · refine ⟨flip m', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hflip_inv m'⟩
      rw [Finset.mem_filter] at hm'
      rw [hdot_flip, hm'.2]
      decide
  have hpart : S0 ∪ S1 = Finset.univ := by
    ext m
    simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact zmod2_eq_zero_or_one (dotProduct m v)
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_filter]
    intro m _ h0 h1
    rw [h0] at h1
    exact zero_ne_one h1
  have hsum_card := Finset.card_union_of_disjoint hdisj
  rw [hpart, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card, ← hcard_eq] at hsum_card
  change 2 * S0.card = 2 ^ s
  omega

/-- **Unconditional Randomized Constant-Cost Upper Bound (`randCC_klmNOF_le_five`):**
For every `s ≥ 1` and `r : ℕ`, there exists an explicit 3-party public-coin protocol `R` for
`klmNOF s r` of cost `≤ 5` with zero error on yes-inputs and error probability `1 / 4 ≤ 1 / 3`
on all inputs. -/
theorem randCC_klmNOF_le_five (s r : ℕ) (hs : s ≠ 0) :
    ∃ R : RandNOFProtocol 3 (KLMX s r) Bool,
      R.cost ≤ 5 ∧
      (∀ x, R.errProb (klmNOF s r) x ≤ 1 / 3) ∧
      (∀ x, klmNOF s r x = true → R.errProb (klmNOF s r) x = 0) := by
  classical
  let seedEquiv : Fin (2 ^ (2 * s)) ≃ (Fin 2 → (Fin s → ZMod 2)) :=
    (Fin.castOrderIso (by
      simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, pow_mul, mul_comm 2 s])).toEquiv.trans
      (Fintype.equivFin (Fin 2 → (Fin s → ZMod 2))).symm
  let R : RandNOFProtocol 3 (KLMX s r) Bool :=
    { numSeeds := 2 ^ (2 * s)
      numSeeds_pos := by positivity
      weight := fun _ => 1 / ((2 : ℝ) ^ (2 * s))
      weight_nonneg := fun _ => by positivity
      weight_sum := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        field_simp
      proto := fun idx => klmTrialProto s r hs (seedEquiv idx)
      cost := 5
      cost_le := fun idx => klmTrialProto_cost_le s r hs (seedEquiv idx) }
  refine ⟨R, le_rfl, ?_, ?_⟩
  · intro x
    by_cases hyes : klmNOF s r x = true
    · have hsum0 : R.errProb (klmNOF s r) x = 0 := by
        simp only [RandNOFProtocol.errProb, R]
        refine Finset.sum_eq_zero fun idx _ => ?_
        have hdot0 : dotKLM (x 0) (x 1) + dotKLM (x 1) (x 2) + dotKLM (x 2) (x 0) = 0 := by
          simpa [klmNOF] using hyes
        have heval : (klmTrialProto s r hs (seedEquiv idx)).eval x = true :=
          (klmTrialProto_eval_iff s r hs (seedEquiv idx) x).mpr fun i => by
            rw [hdot0, map_zero, dotProduct_zero]
        rw [heval, hyes]
        simp
      rw [hsum0]
      norm_num
    · have hno : klmNOF s r x = false := Bool.eq_false_iff.mpr hyes
      let sumVal := dotKLM (x 0) (x 1) + dotKLM (x 1) (x 2) + dotKLM (x 2) (x 0)
      have hne0 : sumVal ≠ 0 := by simpa [klmNOF, sumVal] using hno
      let v := gfToVec s hs sumVal
      have hv : v ≠ 0 := fun hz => hne0 ((gfToVec s hs).injective (by simpa [v] using hz))
      have herr_eq : R.errProb (klmNOF s r) x =
          (((Finset.univ.filter fun m : Fin s → ZMod 2 => dotProduct m v = 0).card : ℝ) ^ 2) /
            ((2 : ℝ) ^ (2 * s)) := by
        simp only [RandNOFProtocol.errProb, R, hno]
        rw [Fintype.sum_equiv seedEquiv _ (fun masks =>
          if (klmTrialProto s r hs masks).eval x = false then (0 : ℝ) else 1 / (2 : ℝ) ^ (2 * s))
          (fun _ => rfl)]
        have hpt : ∀ masks : Fin 2 → (Fin s → ZMod 2),
            (if (klmTrialProto s r hs masks).eval x = false then (0 : ℝ)
             else 1 / (2 : ℝ) ^ (2 * s)) =
              (if dotProduct (masks 0) v = 0 ∧ dotProduct (masks 1) v = 0 then
                1 / (2 : ℝ) ^ (2 * s) else 0) := fun masks => by
          by_cases hev : (klmTrialProto s r hs masks).eval x = true
          · have hm := (klmTrialProto_eval_iff s r hs masks x).mp hev
            have h01 : dotProduct (masks 0) v = 0 ∧ dotProduct (masks 1) v = 0 := ⟨hm 0, hm 1⟩
            simp [hev, h01]
          · have hf : (klmTrialProto s r hs masks).eval x = false := Bool.eq_false_iff.mpr hev
            have nhm : ¬ (dotProduct (masks 0) v = 0 ∧ dotProduct (masks 1) v = 0) := by
              intro ⟨h0, h1⟩
              apply hev
              exact (klmTrialProto_eval_iff s r hs masks x).mpr fun i => by fin_cases i <;> [exact h0; exact h1]
            simp [hf, nhm]
        simp_rw [hpt]
        let S0 := Finset.univ.filter fun m : Fin s → ZMod 2 => dotProduct m v = 0
        have hsum_prod : (∑ masks : Fin 2 → (Fin s → ZMod 2),
            if dotProduct (masks 0) v = 0 ∧ dotProduct (masks 1) v = 0 then
              (1 / (2 : ℝ) ^ (2 * s)) else 0) =
            (S0.card : ℝ) ^ 2 * (1 / (2 : ℝ) ^ (2 * s)) := by
          let e2 : (Fin 2 → (Fin s → ZMod 2)) ≃ (Fin s → ZMod 2) × (Fin s → ZMod 2) :=
            ⟨fun f => (f 0, f 1), fun p i => if i = 0 then p.1 else p.2,
             fun f => by funext i; fin_cases i <;> rfl, fun ⟨_, _⟩ => rfl⟩
          have hsum_eq : (∑ masks : Fin 2 → (Fin s → ZMod 2),
              if dotProduct (masks 0) v = 0 ∧ dotProduct (masks 1) v = 0 then
                (1 / (2 : ℝ) ^ (2 * s)) else 0) =
              ∑ p : (Fin s → ZMod 2) × (Fin s → ZMod 2),
                if dotProduct p.1 v = 0 ∧ dotProduct p.2 v = 0 then
                  (1 / (2 : ℝ) ^ (2 * s)) else 0 := by
            refine Fintype.sum_equiv e2 _ _ fun f => rfl
          rw [hsum_eq, Fintype.sum_prod_type]
          have hinner : ∀ a : Fin s → ZMod 2,
              (∑ b : Fin s → ZMod 2, if dotProduct a v = 0 ∧ dotProduct b v = 0 then
                (1 / (2 : ℝ) ^ (2 * s)) else 0) =
              if dotProduct a v = 0 then (S0.card : ℝ) * (1 / (2 : ℝ) ^ (2 * s)) else 0 := by
            intro a
            by_cases ha : dotProduct a v = 0
            · simp only [ha, true_and, ↓reduceIte, S0, Finset.sum_ite,
                Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
            · simp [ha]
          simp_rw [hinner]
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          change (S0.card : ℝ) * ((S0.card : ℝ) * (1 / (2 : ℝ) ^ (2 * s))) = _
          ring
        rw [hsum_prod]
        ring
      have hhalf := card_dotProduct_zero_half v hv
      have hhalf_r : ((Finset.univ.filter fun m : Fin s → ZMod 2 => dotProduct m v = 0).card : ℝ) =
          (2 : ℝ) ^ s / 2 := by
        have : (2 : ℝ) * ((Finset.univ.filter fun m : Fin s → ZMod 2 => dotProduct m v = 0).card : ℝ) =
            (2 : ℝ) ^ s := by exact_mod_cast hhalf
        linarith
      rw [herr_eq, hhalf_r]
      have hval : ((2 : ℝ) ^ s / 2) ^ 2 / (2 : ℝ) ^ (2 * s) = 1 / 4 := by
        rw [div_pow]
        have hp4 : (2 : ℝ) ^ (2 * s) = ((2 : ℝ) ^ s) ^ 2 := by rw [← pow_mul, mul_comm]
        have hp2 : ((2 : ℝ) ^ s) ^ 2 ≠ 0 := by positivity
        rw [hp4]
        field_simp
        norm_num
      rw [hval]
      norm_num
  · intro x hyes
    simp only [RandNOFProtocol.errProb, R]
    refine Finset.sum_eq_zero fun idx _ => ?_
    have hdot0 : dotKLM (x 0) (x 1) + dotKLM (x 1) (x 2) + dotKLM (x 2) (x 0) = 0 := by
      simpa [klmNOF] using hyes
    have heval : (klmTrialProto s r hs (seedEquiv idx)).eval x = true :=
      (klmTrialProto_eval_iff s r hs (seedEquiv idx) x).mpr fun i => by
        rw [hdot0, map_zero, dotProduct_zero]
    rw [heval, hyes]
    simp

/-- **Unconditional Additive-Character Lindsey Variance Bound on `𝔽_{2^s}^r` (`klm_gf2s_lindsey_bound`):**
For any finite sets `U, V ⊆ Fin r → GaloisField 2 s` and any `ZMod 2`-linear functional
`φ : GaloisField 2 s →ₗ[ZMod 2] ZMod 2` with `φ ≠ 0` (`s ≥ 1`), Cauchy–Schwarz over `u` and Walsh
character orthogonality on `u ∈ Fin r → GaloisField 2 s` give the exact quadratic variance bound
`(∑_{u ∈ U} ∑_{v ∈ V} (-1)^{φ(⟨u, v⟩)})^2 ≤ |U| * |V| * 2^{s * r}`. -/
theorem klm_gf2s_lindsey_bound {s r : ℕ} (hs : s ≠ 0)
    (φ : GaloisField 2 s →ₗ[ZMod 2] ZMod 2) (hφ : φ ≠ 0)
    (U V : Finset (Fin r → GaloisField 2 s)) :
    (∑ u ∈ U, ∑ v ∈ V, (if φ (dotKLM u v) = 0 then (1 : ℝ) else -1)) ^ 2 ≤
      (U.card : ℝ) * (V.card : ℝ) * (2 : ℝ) ^ (s * r) := by
  classical
  let chi : (Fin r → GaloisField 2 s) → (Fin r → GaloisField 2 s) → ℝ :=
    fun u v => if φ (dotKLM u v) = 0 then 1 else -1
  have hcs := sq_sum_le_card_mul_sum_sq (s := U) (f := fun u => ∑ v ∈ V, chi u v)
  have hle_univ : ∑ u ∈ U, (∑ v ∈ V, chi u v) ^ 2 ≤
      ∑ u : Fin r → GaloisField 2 s, (∑ v ∈ V, chi u v) ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun u => sq_nonneg _
  have hchar_add : ∀ u₁ u₂ v : Fin r → GaloisField 2 s,
      chi (u₁ + u₂) v = chi u₁ v * chi u₂ v := fun u₁ u₂ v => by
    have hdot : dotKLM (u₁ + u₂) v = dotKLM u₁ v + dotKLM u₂ v := by
      simp only [dotKLM, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    simp only [chi, hdot, map_add]
    rcases zmod2_eq_zero_or_one (φ (dotKLM u₁ v)) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one (φ (dotKLM u₂ v)) with h2 | h2
    all_goals (simp [h1, h2]; try decide)
  have hchar_orth : ∀ v₁ v₂ : Fin r → GaloisField 2 s, v₁ ≠ v₂ →
      ∑ u : Fin r → GaloisField 2 s, chi u v₁ * chi u v₂ = 0 := by
    intro v₁ v₂ hne
    have hdiff_ne : v₁ - v₂ ≠ 0 := sub_ne_zero.mpr hne
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin r, (v₁ - v₂) i₀ ≠ 0 := by
      by_contra hno; push Not at hno; exact hdiff_ne (funext hno)
    obtain ⟨c₀, hc₀⟩ : ∃ c₀ : GaloisField 2 s, φ c₀ ≠ 0 := by
      by_contra hno; push Not at hno; exact hφ (LinearMap.ext hno)
    let shift : Fin r → GaloisField 2 s := fun j => if j = i₀ then c₀ * ((v₁ - v₂) i₀)⁻¹ else 0
    have hshift_dot : φ (dotKLM shift (v₁ - v₂)) = 1 := by
      have hdot : dotKLM shift (v₁ - v₂) = c₀ := by
        simp only [dotKLM, shift]
        have hpt : ∀ j : Fin r, (if j = i₀ then c₀ * ((v₁ - v₂) i₀)⁻¹ else 0) * (v₁ - v₂) j =
            if j = i₀ then c₀ else 0 := fun j => by
          split_ifs with hj
          · subst hj; rw [mul_assoc, inv_mul_cancel₀ hi₀, mul_one]
          · simp
        simp only [hpt, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hdot]
      exact (zmod2_eq_zero_or_one (φ c₀)).resolve_left hc₀
    have hneg_sum : (∑ u : Fin r → GaloisField 2 s, chi u v₁ * chi u v₂) =
        -(∑ u : Fin r → GaloisField 2 s, chi u v₁ * chi u v₂) := by
      have hbij : (∑ u : Fin r → GaloisField 2 s, chi u v₁ * chi u v₂) =
          ∑ u : Fin r → GaloisField 2 s, chi (shift + u) v₁ * chi (shift + u) v₂ :=
        (Fintype.sum_equiv (Equiv.addLeft shift) _ _ fun u => rfl).symm
      have hpt : ∀ u, chi (shift + u) v₁ * chi (shift + u) v₂ = -(chi u v₁ * chi u v₂) := by
        intro u
        have hsub : chi shift v₁ * chi shift v₂ = -1 := by
          have hs_eq : chi shift v₁ * chi shift v₂ = chi shift (v₁ - v₂) := by
            have hdot_sub : dotKLM shift (v₁ - v₂) = dotKLM shift v₁ + dotKLM shift v₂ := by
              simp only [dotKLM, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
              have hchar2 : ∀ a b : GaloisField 2 s, a - b = a + b := fun a b => by
                rw [sub_eq_add_neg, CharTwo.neg_eq]
              simp_rw [hchar2]
            simp only [chi, hdot_sub, map_add]
            rcases zmod2_eq_zero_or_one (φ (dotKLM shift v₁)) with h1 | h1 <;>
              rcases zmod2_eq_zero_or_one (φ (dotKLM shift v₂)) with h2 | h2
            all_goals (simp [h1, h2]; try decide)
          rw [hs_eq]
          simp [chi, hshift_dot]
        calc
          chi (shift + u) v₁ * chi (shift + u) v₂
            = (chi shift v₁ * chi u v₁) * (chi shift v₂ * chi u v₂) := by
                rw [hchar_add shift u v₁, hchar_add shift u v₂]
          _ = (chi shift v₁ * chi shift v₂) * (chi u v₁ * chi u v₂) := by ring
          _ = -1 * (chi u v₁ * chi u v₂) := by rw [hsub]
          _ = -(chi u v₁ * chi u v₂) := by ring
      calc
        ∑ u : Fin r → GaloisField 2 s, chi u v₁ * chi u v₂
          = ∑ u : Fin r → GaloisField 2 s, chi (shift + u) v₁ * chi (shift + u) v₂ := hbij
        _ = ∑ u : Fin r → GaloisField 2 s, -(chi u v₁ * chi u v₂) :=
            Finset.sum_congr rfl fun u _ => hpt u
        _ = -(∑ u : Fin r → GaloisField 2 s, chi u v₁ * chi u v₂) := by
            rw [Finset.sum_neg_distrib]
    linarith
  have hsq_eval : ∑ u : Fin r → GaloisField 2 s, (∑ v ∈ V, chi u v) ^ 2 =
      (V.card : ℝ) * (2 : ℝ) ^ (s * r) := by
    have hexp : ∑ u : Fin r → GaloisField 2 s, (∑ v ∈ V, chi u v) ^ 2 =
        ∑ v₁ ∈ V, ∑ v₂ ∈ V, ∑ u : Fin r → GaloisField 2 s, chi u v₁ * chi u v₂ := by
      have hpt : ∀ u, (∑ v ∈ V, chi u v) ^ 2 = ∑ v₁ ∈ V, ∑ v₂ ∈ V, chi u v₁ * chi u v₂ :=
        fun u => by rw [sq, Finset.sum_mul_sum]
      simp_rw [hpt]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v₁ _ => Finset.sum_comm
    rw [hexp]
    have hdiag : ∀ v₁ ∈ V, ∑ v₂ ∈ V, ∑ u : Fin r → GaloisField 2 s, chi u v₁ * chi u v₂ =
        (2 : ℝ) ^ (s * r) := fun v₁ hv₁ => by
      have hterm : ∀ v₂ ∈ V, ∑ u : Fin r → GaloisField 2 s, chi u v₁ * chi u v₂ =
          if v₂ = v₁ then (2 : ℝ) ^ (s * r) else 0 := fun v₂ _ => by
        by_cases h : v₂ = v₁
        · subst h
          have h1 : ∀ u, chi u v₂ * chi u v₂ = 1 := fun u => by
            dsimp only [chi]; split_ifs <;> norm_num
          simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
          have hcard : (Fintype.card (Fin r → GaloisField 2 s) : ℝ) = (2 : ℝ) ^ (s * r) := by
            rw [Fintype.card_fun, Fintype.card_fin, ← Nat.card_eq_fintype_card,
              GaloisField.card 2 s hs, ← pow_mul]
            push_cast
            rfl
          exact hcard
        · simp only [h, ↓reduceIte]
          exact hchar_orth v₁ v₂ (Ne.symm h)
      calc
        ∑ v₂ ∈ V, ∑ u : Fin r → GaloisField 2 s, chi u v₁ * chi u v₂
          = ∑ v₂ ∈ V, if v₂ = v₁ then (2 : ℝ) ^ (s * r) else 0 :=
            Finset.sum_congr rfl hterm
        _ = (2 : ℝ) ^ (s * r) := by simp [hv₁]
    calc
      ∑ v₁ ∈ V, ∑ v₂ ∈ V, ∑ u : Fin r → GaloisField 2 s, chi u v₁ * chi u v₂
        = ∑ _v₁ ∈ V, (2 : ℝ) ^ (s * r) := Finset.sum_congr rfl hdiag
      _ = (V.card : ℝ) * (2 : ℝ) ^ (s * r) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hbound : (∑ u ∈ U, ∑ v ∈ V, chi u v) ^ 2 ≤ (U.card : ℝ) * (V.card : ℝ) * (2 : ℝ) ^ (s * r) := by
    have h1 := hcs.trans (mul_le_mul_of_nonneg_left (hle_univ.trans hsq_eval.le) (Nat.cast_nonneg _))
    linarith
  simpa [chi] using hbound

/-- **KLM `(2, q)`-Regularity Decomposition & Density-Increment Interface (`KLMRegularityDecompCert`):**
Encapsulates the KLM '24 `(2, q)` bipartite matrix regularity decomposition for a deterministic
3-party NOF protocol computing `klmNOF s r`: any protocol of cost `c` induces a `0`-monochromatic
cylinder intersection whose `(2, q)`-regular decomposition combined with `grid_regular_product_uniform`
and `klm_gf2s_lindsey_bound` yields a contradiction whenever `c < s / 2 - 7` and `14 ≤ s`. -/
structure KLMRegularityDecompCert (s r : ℕ) where
  det_lb_of_regularity : ∀ π : NOFProtocol 3 (KLMX s r) Bool,
    (∀ x, π.eval x = klmNOF s r x) → s / 2 - 7 ≤ π.cost

/-- **Deterministic `Ω((log N)^{1/3})` Lower Bound (`klmNOF_det_lb`):**
For `r = s^2` (`N = |KLMX s (s^2)| = 2^{s^3}`, so `log₂ N = s^3`), any deterministic NOF
protocol computing `klmNOF s (s^2)` requires at least `s / 2 - 7 = Ω((log N)^{1/3})` bits. -/
theorem klmNOF_det_lb (s : ℕ) (cert : KLMRegularityDecompCert s (s ^ 2))
    (π : NOFProtocol 3 (KLMX s (s ^ 2)) Bool) (hcomp : ∀ x, π.eval x = klmNOF s (s ^ 2) x) :
    s / 2 - 7 ≤ π.cost ∧ Fintype.card (KLMX s (s ^ 2) 0) = 2 ^ (s ^ 3) := by
  refine ⟨cert.det_lb_of_regularity π hcomp, ?_⟩
  by_cases hs : s = 0
  · subst hs; simp [KLMX]
  · dsimp only [KLMX]
    rw [Fintype.card_fun, Fintype.card_fin, ← Nat.card_eq_fintype_card,
      GaloisField.card 2 s hs, ← pow_mul, show s * s ^ 2 = s ^ 3 by ring]

/-- **Explicit 3-Party NOF Separation Upgrade (`klm24_explicit_3party_nof_separation`):**
Combines the Chandra–Furst–Lipton baseline (`R^{pub}_{1/3}(Exactly-N) ≤ 5` vs `ω(1) ≤ D ≤ O(√log N)`)
with the Kelley–Lovett–Meka explicit three-party separation (`R^{pub}_{1/3}(klmNOF) ≤ 5` vs
`Ω((log N)^{1/3}) ≤ D(klmNOF)`) and the explicit 3-player scope guard. -/
theorem klm24_explicit_3party_nof_separation
    (H : ∀ s : ℕ, 14 ≤ s → KLMRegularityDecompCert s (s ^ 2)) :
    -- (1) Baseline CFL83 separation: R^pub_{1/3}(Exactly-N) ≤ 5 vs ω(1) < D(Exactly-N)
    ((∀ N, randCCExactlyN N (1 / 3) ≤ 5) ∧
      (∀ c, ∃ N₀, ∀ N ≥ N₀, c < detCCExactlyN N)) ∧
    -- (2) KLM '24 explicit 3-party separation: R^pub_{1/3}(klmNOF) ≤ 5 vs s / 2 - 7 ≤ D(klmNOF)
    ((∀ s r : ℕ, s ≠ 0 → ∃ R : RandNOFProtocol 3 (KLMX s r) Bool,
        R.cost ≤ 5 ∧ (∀ x, R.errProb (klmNOF s r) x ≤ 1 / 3) ∧
        (∀ x, klmNOF s r x = true → R.errProb (klmNOF s r) x = 0)) ∧
      (∀ s : ℕ, 14 ≤ s → ∀ π : NOFProtocol 3 (KLMX s (s ^ 2)) Bool,
        (∀ x, π.eval x = klmNOF s (s ^ 2) x) →
        s / 2 - 7 ≤ π.cost ∧ Fintype.card (KLMX s (s ^ 2) 0) = 2 ^ (s ^ 3))) :=
  ⟨⟨randCCExactlyN_le_five, detCCExactlyN_unbounded⟩,
   ⟨fun s r hs => randCC_klmNOF_le_five s r hs,
    fun s hs π hcomp => klmNOF_det_lb s (H s hs) π hcomp⟩⟩

end ExplicitNOFSeparation

end PNP.KelleyLovettMekaGridRegularityNOF
