/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RobustParityMaclaurinCore
import PNP.MarkovBoundedPolyHomogeneousCore
import PNP.BunThalerDualCompositionCore
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coordinated Error Cancellation & Robust Polynomial Composition

This module formalizes Section 5 (`Theorems 5.1` and `5.2`, `Eq. 5.1`–`Eq. 5.8`), Section 6
(`Theorems 6.1`, `6.2`, and `1.1`), and the general approximate-degree composition theorem
`deg̃(f ◦ g) = O(deg̃(f) deg̃(g))` of Alexander A. Sherstov, *"Making Polynomials Robust to
Noise"*, *Theory of Computing* **9**(18):593–615 (2013), `doi:10.4086/toc.2013.v009a018`
(*STOC 2012*, pp. 747–758, `doi:10.1145/2213977.2214044`):

1. **Boolean Coordinated Error Cancellation (`Theorem 5.1`, `Eq. 5.1`–`Eq. 5.3`):**
   - Defines the linear averaging operator `boolAOp` (`A_v`), proves `‖A_v φ‖_∞ ≤ ‖φ‖_∞` via
     multilinear convexity, computes the exact Fourier action on degree-`d` characters, and bounds
     the cumulative error `‖Δ‖_∞ ≤ (d^d / d!) ‖φ‖_∞ ‖δ̂‖₁` independently of `n`.
2. **Real Coordinated Error Cancellation (`Theorem 5.2`, `Eq. 5.4`–`Eq. 5.8`):**
   - Defines the scaled real operator `realAOp` (`A_v`) on `([-√(1+ε), -√(1-ε)] ∪ [√(1-ε), √(1+ε)])^n`,
     proves `‖A_v φ‖_∞ ≤ ‖φ‖_∞` (`Eq. 5.7`), evaluates its action on degree-`d` characters (`Eq. 5.8`),
     and deduces `n`-independent error cancellation for the explicit Maclaurin character approximants.
3. **Non-Homogeneous Cancellation, Chebyshev–Fejér Step Reduction, & Main Theorems (`6.1`, `6.2`, `1.1`):**
   - Combines `Theorem 4.2` and `Theorem 5.1` for `Theorem 6.1` (`(4e)^d`).
   - Constructs an explicit Chebyshev–Fejér odd step polynomial of degree `O(1 / (1 - ε))`
     compressing `[-1 - ε, -1 + ε] ∪ [1 - ε, 1 + ε]` into `[-1, -9/10] ∪ [9/10, 1]` and proves
     `Theorem 6.2` and `Theorem 1.1` (`[-4/3, -2/3] ∪ [2/3, 4/3]`).
4. **Approximate-Degree Composition Corollary:**
   - Proves `deg̃_{1/3}(f ◦ g) ≤ C * deg̃_{1/3}(f) * deg̃_{1/3}(g)` (and arbitrary constant
     error amplification `deg̃_ε`) directly over `BunThalerDualCompositionCore.compBlock`.
-/

set_option autoImplicit false

namespace PNP.CoordinatedErrorCancellationCore

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.BunThalerDualCompositionCore (boolPM boolPM_true boolPM_false boolPM_sq abs_boolPM
  fourierChar fourierChar_empty fourierCoeff fourier_expansion HasDegreeLe hasDegreeLe_mono
  ApproxDegLe approxDegLe_n approxDeg approxDeg_le approxDegLe_mono_deg approxDegLe_mono_eps
  compBlock blockEquiv blockEquiv_apply)
open PNP.RobustParityMaclaurinCore (maclaurinParityCoeff maclaurinParityCoeff_zero
  abs_maclaurinParityCoeff_le_one tupleDegEq mem_tupleDegEq tupleDegLe mem_tupleDegLe
  card_tupleDegEq sum_tail_choose_geom_le choose_add_mul_pow_ge_one realSgn realSgn_prod
  maclaurinTerm abs_maclaurinTerm_le hasSum_maclaurin_parity_prod robustParityTruncPoly
  robustParityTruncPoly_totalDegree_le robustParityTruncPoly_eval
  abs_sq_sub_one_le_of_mem_noiseInterval robustParityTruncPoly_error_le)
open PNP.MarkovBoundedPolyHomogeneousCore (sum_assignment_prod_eq_prod_add fourierCoeff_eq_zero_of_hasDegreeLe
  mlExt mlExt_eval mlExt_eval_boolPM mlExt_totalDegree_le hasDegreeLe_of_mvPolynomial
  mlExt_cube_max_bound homogPart fourierCoeff_homogPart homogPart_eq_zero_of_lt sum_homogPart_eq
  theorem_4_2_homogPart_bound)

/-! ## Section 1: Symmetries, Boolean `A_v` Operator, & `Theorem 5.1` -/

/-- Canonical restriction of `x : Fin n → α` to the `d` sorted coordinates of `S` (`S.card = d`). -/
def restrictVec {n d : ℕ} {α : Type*} (S : Finset (Fin n)) (hS : S.card = d)
    (x : Fin n → α) : Fin d → α :=
  fun i => x ((S.orderIsoOfFin hS i).1)

/-- Canonical `Fin d ↪ Fin n` embedding enumerating `S` (`S.card = d`). -/
def restrictEmb {n d : ℕ} (S : Finset (Fin n)) (hS : S.card = d) : Fin d ↪ Fin n :=
  ⟨fun i => (S.orderIsoOfFin hS i).1, fun _ _ h =>
    (S.orderIsoOfFin hS).injective (Subtype.ext h)⟩

/-- `IsSymmAssign d δ`: invariance of `δ : Assignment d → ℝ` under all coordinate permutations. -/
def IsSymmAssign (d : ℕ) (δ : Assignment d → ℝ) : Prop :=
  ∀ σ : Equiv.Perm (Fin d), ∀ y : Assignment d, δ (fun i => y (σ i)) = δ y

/-- `ℓ₁` Fourier norm `‖δ̂‖₁ = ∑ S, |fourierCoeff ℝ δ S|` of `δ : Assignment d → ℝ`. -/
noncomputable def l1FourierNorm {d : ℕ} (δ : Assignment d → ℝ) : ℝ :=
  ∑ S : Finset (Fin d), |fourierCoeff ℝ δ S|

/-- `l1FourierNorm` is always nonnegative. -/
theorem l1FourierNorm_nonneg {d : ℕ} (δ : Assignment d → ℝ) : 0 ≤ l1FourierNorm δ :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

-- Canonical bijection from a finite set `s` to `Fin s.card`.
private noncomputable def finsetEquivCard {α : Type*} (s : Finset α) : ↥s ≃ Fin s.card :=
  (Fintype.equivFin ↥s).trans (Equiv.cast (congrArg Fin (Fintype.card_coe s)))

/-- Cardinality of `{i : Fin d | i.val < k}` is `k` whenever `k ≤ d`. -/
private theorem finset_lt_card {d k : ℕ} (hk : k ≤ d) :
    (Finset.univ.filter fun i : Fin d => i.val < k).card = k := by
  refine (Finset.card_bij (fun i _ => i.val)
    (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
    (fun _ _ _ _ h => Fin.ext h)
    (fun a ha => ⟨⟨a, (Finset.mem_range.mp ha).trans_le hk⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩)).trans ?_
  exact Finset.card_range k

/-- Cardinality of `{T : Finset (Fin d) | T.card = k}` is `Nat.choose d k`. -/
private theorem card_filter_card_eq_choose (d k : ℕ) :
    (Finset.univ.filter (fun T : Finset (Fin d) => T.card = k)).card = Nat.choose d k := by
  have h : Finset.univ.filter (fun T : Finset (Fin d) => T.card = k) =
      Finset.powersetCard k Finset.univ := by
    ext T
    simp [Finset.mem_powersetCard]
  rw [h, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Auxiliary permutation mapping `A : Finset (Fin d)` onto `B : Finset (Fin d)` when
`A.card = B.card`. -/
theorem exists_perm_map_finset {d : ℕ} {A B : Finset (Fin d)} (hcard : A.card = B.card) :
    ∃ π : Equiv.Perm (Fin d), ∀ j : Fin d, j ∈ A ↔ π j ∈ B := by
  classical
  let eA : ↥A ≃ Fin A.card := finsetEquivCard A
  let eB : ↥B ≃ Fin B.card := finsetEquivCard B
  have hAB_fintype : Nonempty (↥A ≃ ↥B) :=
    ⟨eA.trans ((Equiv.cast (congrArg Fin hcard)).trans eB.symm)⟩
  obtain ⟨eAB⟩ := hAB_fintype
  let Ac : Finset (Fin d) := Finset.univ \ A
  let Bc : Finset (Fin d) := Finset.univ \ B
  have hc_eq : Ac.card = Bc.card := by
    dsimp only [Ac, Bc]
    rw [Finset.card_sdiff, Finset.card_sdiff, Finset.inter_univ, Finset.inter_univ, hcard]
  have hAcBc_fintype : Nonempty (↥Ac ≃ ↥Bc) :=
    ⟨(finsetEquivCard Ac).trans ((Equiv.cast (congrArg Fin hc_eq)).trans (finsetEquivCard Bc).symm)⟩
  obtain ⟨eAcBc⟩ := hAcBc_fintype
  let toFun : Fin d → Fin d := fun j =>
    if hj : j ∈ A then (eAB ⟨j, hj⟩).1
    else (eAcBc ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩).1
  let invFun : Fin d → Fin d := fun k =>
    if hk : k ∈ B then (eAB.symm ⟨k, hk⟩).1
    else (eAcBc.symm ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩⟩).1
  have hleft : Function.LeftInverse invFun toFun := fun j => by
    dsimp only [toFun, invFun]
    by_cases hj : j ∈ A
    · have hk : (eAB ⟨j, hj⟩).1 ∈ B := (eAB ⟨j, hj⟩).2
      simp only [hj, ↓reduceDIte, hk]
      exact congrArg Subtype.val (eAB.symm_apply_apply ⟨j, hj⟩)
    · have hk_mem : (eAcBc ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩).1 ∈ Bc :=
        (eAcBc ⟨j, _⟩).2
      have hk : (eAcBc ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩).1 ∉ B :=
        (Finset.mem_sdiff.mp hk_mem).2
      simp only [hj, ↓reduceDIte, hk]
      exact congrArg Subtype.val
        (eAcBc.symm_apply_apply ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩)
  have hright : Function.RightInverse invFun toFun := fun k => by
    dsimp only [toFun, invFun]
    by_cases hk : k ∈ B
    · have hj : (eAB.symm ⟨k, hk⟩).1 ∈ A := (eAB.symm ⟨k, hk⟩).2
      simp only [hk, ↓reduceDIte, hj]
      exact congrArg Subtype.val (eAB.apply_symm_apply ⟨k, hk⟩)
    · have hj_mem : (eAcBc.symm ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩⟩).1 ∈ Ac :=
        (eAcBc.symm ⟨k, _⟩).2
      have hj : (eAcBc.symm ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩⟩).1 ∉ A :=
        (Finset.mem_sdiff.mp hj_mem).2
      simp only [hk, ↓reduceDIte, hj]
      exact congrArg Subtype.val
        (eAcBc.apply_symm_apply ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩⟩)
  refine ⟨⟨toFun, invFun, hleft, hright⟩, fun j => ?_⟩
  dsimp only [Equiv.coe_fn_mk, toFun]
  by_cases hj : j ∈ A
  · simp [hj, (eAB ⟨j, hj⟩).2]
  · simp [hj, (Finset.mem_sdiff.mp (eAcBc ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩).2).2]

/-- For a symmetric `δ : Assignment d → ℝ`, `fourierCoeff ℝ δ T` depends only on `T.card`. -/
theorem symm_fourierCoeff_eq {d : ℕ} {δ : Assignment d → ℝ} (hδ : IsSymmAssign d δ)
    {T U : Finset (Fin d)} (hcard : T.card = U.card) :
    fourierCoeff ℝ δ T = fourierCoeff ℝ δ U := by
  obtain ⟨π, hπ⟩ := exists_perm_map_finset hcard
  let eAssign : Assignment d ≃ Assignment d :=
    { toFun := fun y i => y (π i)
      invFun := fun y j => y (π.symm j)
      left_inv := fun y => funext fun i => by simp
      right_inv := fun y => funext fun j => by simp }
  dsimp only [fourierCoeff, BunThalerDualCompositionCore.dotFun]
  congr 1
  calc ∑ y : Assignment d, δ y * fourierChar ℝ T y
      = ∑ y : Assignment d, δ (eAssign y) * fourierChar ℝ T (eAssign y) :=
        (eAssign.sum_comp (fun y => δ y * fourierChar ℝ T y)).symm
    _ = ∑ y : Assignment d, δ y * fourierChar ℝ U y := by
        refine Finset.sum_congr rfl fun y _ => ?_
        have h1 : δ (eAssign y) = δ y := hδ π y
        have h2 : fourierChar ℝ T (eAssign y) = fourierChar ℝ U y := by
          dsimp only [fourierChar, eAssign]
          refine Finset.prod_bij (fun i _ => π i)
            (fun i hi => (hπ i).mp hi)
            (fun _ _ _ _ h => π.injective h)
            (fun j hj => ⟨π.symm j, (hπ (π.symm j)).mpr (by simpa using hj), by simp⟩)
            (fun _ _ => rfl)
        rw [h1, h2]

/-- Symmetric-layer Fourier coefficient `δ̂({0, ..., k - 1})` for `δ : Assignment d → ℝ`. -/
noncomputable def symmFourierCoeff (d : ℕ) (δ : Assignment d → ℝ) (k : ℕ) : ℝ :=
  fourierCoeff ℝ δ (Finset.univ.filter fun i : Fin d => i.val < k)

/-- Weight-by-weight Fourier norm identity for symmetric `δ`:
`∑ k ≤ d, C(d, k) * |δ̂({0, ..., k-1})| = ‖δ̂‖₁`. -/
theorem sum_choose_symmFourierCoeff_eq_l1 {d : ℕ} {δ : Assignment d → ℝ}
    (hδ : IsSymmAssign d δ) :
    (∑ k ∈ Finset.range (d + 1), (Nat.choose d k : ℝ) * |symmFourierCoeff d δ k|) =
      l1FourierNorm δ := by
  dsimp only [l1FourierNorm]
  have hbij : (∑ T : Finset (Fin d), |fourierCoeff ℝ δ T|) =
      ∑ k ∈ Finset.range (d + 1),
        ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin d) => T.card = k),
          |fourierCoeff ℝ δ T| := by
    symm
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext T
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      exact ⟨T.card, Nat.lt_succ_of_le (Finset.card_le_univ T |>.trans (by simp)), rfl⟩
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro T h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.symm.trans h2)
  rw [hbij]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hIk_card := finset_lt_card hk_le
  have hcongr : ∀ T ∈ Finset.univ.filter (fun T : Finset (Fin d) => T.card = k),
      |fourierCoeff ℝ δ T| = |symmFourierCoeff d δ k| := fun T hT => by
    have hTc : T.card = k := (Finset.mem_filter.mp hT).2
    dsimp only [symmFourierCoeff]
    rw [symm_fourierCoeff_eq hδ (hTc.trans hIk_card.symm)]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul,
    card_filter_card_eq_choose d k]

/-- Boolean `A_v` linear operator (`§5`, `p. 603`): for `1 ≤ d` and `v : Fin d → Bool`,
`(boolAOp hd v f)(x) = E_{z ∈ {±1}^d}[z_1 ... z_d f((1/d) ∑ z_i x_1^{v_i}, ..., (1/d) ∑ z_i x_n^{v_i})]`. -/
noncomputable def boolAOp {n d : ℕ} (_hd : 1 ≤ d) (v : Fin d → Bool) (f : Assignment n → ℝ)
    (x : Assignment n) : ℝ :=
  (2 : ℝ)⁻¹ ^ d * ∑ z : Assignment d,
    fourierChar ℝ Finset.univ z *
      (mlExt f).eval (fun j => (1 / (d : ℝ)) * ∑ i : Fin d,
        boolPM ℝ (z i) * (if v i then boolPM ℝ (x j) else 1))

/-- **`Eq. 5.1` (`boolAOp_norm_le`):** `‖A_v φ‖_∞ ≤ ‖φ‖_∞`. -/
theorem boolAOp_norm_le {n d : ℕ} (hd : 1 ≤ d) (v : Fin d → Bool) {φ : Assignment n → ℝ}
    {M : ℝ} (hM : ∀ y : Assignment n, |φ y| ≤ M) (x : Assignment n) :
    |boolAOp hd v φ x| ≤ M := by
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM (fun _ => false))
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  dsimp only [boolAOp]
  rw [abs_mul, abs_of_nonneg (by positivity)]
  have hsum_le : |∑ z : Assignment d, fourierChar ℝ Finset.univ z *
      (mlExt φ).eval (fun j => (1 / (d : ℝ)) * ∑ i : Fin d,
        boolPM ℝ (z i) * (if v i then boolPM ℝ (x j) else 1))| ≤
      ∑ _z : Assignment d, M := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
    rw [abs_mul]
    have hchi : |fourierChar ℝ (Finset.univ : Finset (Fin d)) z| = 1 := by
      dsimp only [fourierChar]
      rw [Finset.abs_prod]
      simp
    rw [hchi, one_mul]
    refine mlExt_cube_max_bound hM fun j => ?_
    have hcoord : |(1 / (d : ℝ)) * ∑ i : Fin d,
        boolPM ℝ (z i) * (if v i then boolPM ℝ (x j) else 1)| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc (1 / (d : ℝ)) * |∑ i : Fin d,
            boolPM ℝ (z i) * (if v i then boolPM ℝ (x j) else 1)|
          ≤ (1 / (d : ℝ)) * ∑ i : Fin d,
              |boolPM ℝ (z i) * (if v i then boolPM ℝ (x j) else 1)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ = (1 / (d : ℝ)) * ∑ _i : Fin d, (1 : ℝ) := by
            congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [abs_mul, abs_boolPM, one_mul]
            split_ifs <;> simp
        _ = 1 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
            field_simp [hd_pos.ne']
    exact abs_le.mp hcoord
  calc (2 : ℝ)⁻¹ ^ d * |∑ z : Assignment d, _|
      ≤ (2 : ℝ)⁻¹ ^ d * ∑ _z : Assignment d, M := by gcongr
    _ = (2 : ℝ)⁻¹ ^ d * ((2 : ℝ) ^ d * M) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        rfl
    _ = M := by
        have h2d : (2 : ℝ) ^ d ≠ 0 := pow_ne_zero d (by norm_num)
        rw [inv_pow]
        field_simp [h2d]

/-- Map-level character orthogonality helper for `A_v`: for any `S : Finset (Fin n)` with `S.card = d`
and any `τ : S → Fin d`, `(2⁻¹)^d ∑ z, (∏ i, z_i) * ∏ j : S, z_{τ j} = if Function.Bijective τ then 1 else 0`. -/
theorem sum_assignment_char_comp_eq_ite_bijective {n d : ℕ} (S : Finset (Fin n)) (hS : S.card = d)
    (τ : ↥S → Fin d) :
    (2 : ℝ)⁻¹ ^ d * ∑ z : Assignment d,
        (∏ i : Fin d, boolPM ℝ (z i)) * ∏ j : ↥S, boolPM ℝ (z (τ j)) =
      if Function.Bijective τ then 1 else 0 := by
  have hprod_z : ∀ z : Assignment d,
      (∏ i : Fin d, boolPM ℝ (z i)) * ∏ j : ↥S, boolPM ℝ (z (τ j)) =
        ∏ i : Fin d, boolPM ℝ (z i) ^ (1 + (Finset.univ.filter fun j : ↥S => τ j = i).card) := by
    intro z
    have hfib : (∏ j : ↥S, boolPM ℝ (z (τ j))) =
        ∏ i : Fin d, ∏ j ∈ Finset.univ.filter (fun j : ↥S => τ j = i), boolPM ℝ (z (τ j)) := by
      symm
      refine Finset.prod_fiberwise Finset.univ τ (fun j => boolPM ℝ (z (τ j)))
    have hfib2 : ∀ i : Fin d,
        (∏ j ∈ Finset.univ.filter (fun j : ↥S => τ j = i), boolPM ℝ (z (τ j))) =
          boolPM ℝ (z i) ^ (Finset.univ.filter fun j : ↥S => τ j = i).card := fun i => by
      have hcongr : ∀ j ∈ Finset.univ.filter (fun j : ↥S => τ j = i),
          boolPM ℝ (z (τ j)) = boolPM ℝ (z i) := fun j hj => by
        rw [(Finset.mem_filter.mp hj).2]
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
    rw [hfib]
    simp_rw [hfib2, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [pow_add, pow_one]
  simp_rw [hprod_z]
  rw [sum_assignment_prod_eq_prod_add
    (g := fun i b => boolPM ℝ b ^ (1 + (Finset.univ.filter fun j : ↥S => τ j = i).card))]
  by_cases hbij : Function.Bijective τ
  · simp only [hbij, ↓reduceIte]
    have hcnt : ∀ i : Fin d, (Finset.univ.filter fun j : ↥S => τ j = i).card = 1 := fun i => by
      obtain ⟨j₀, hj₀⟩ := hbij.2 i
      have hfilt : (Finset.univ.filter fun j : ↥S => τ j = i) = {j₀} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => hbij.1 (h.trans hj₀.symm), fun h => h ▸ hj₀⟩
      rw [hfilt, Finset.card_singleton]
    have hterm : ∀ i : Fin d,
        (boolPM ℝ false ^ (1 + (Finset.univ.filter fun j : ↥S => τ j = i).card) +
         boolPM ℝ true ^ (1 + (Finset.univ.filter fun j : ↥S => τ j = i).card)) =
          (2 : ℝ) := fun i => by
      rw [hcnt i]
      norm_num
    rw [Finset.prod_congr rfl fun i _ => hterm i, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    have h2d : (2 : ℝ) ^ d ≠ 0 := pow_ne_zero d (by norm_num)
    rw [inv_pow]
    field_simp [h2d]
  · simp only [hbij, ↓reduceIte]
    have hnot_surj : ¬ Function.Surjective τ := fun hsurj => by
      apply hbij
      have hcard_eq : Fintype.card ↥S = Fintype.card (Fin d) := by
        rw [Fintype.card_coe, hS, Fintype.card_fin]
      exact (Fintype.bijective_iff_surjective_and_card τ).mpr ⟨hsurj, hcard_eq⟩
    obtain ⟨i₀, hi₀⟩ := Classical.not_forall.mp hnot_surj
    have hfilt0 : (Finset.univ.filter fun j : ↥S => τ j = i₀) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact fun hj => hi₀ ⟨j, hj⟩
    have hzero : ∏ i : Fin d,
        (boolPM ℝ false ^ (1 + (Finset.univ.filter fun j : ↥S => τ j = i).card) +
         boolPM ℝ true ^ (1 + (Finset.univ.filter fun j : ↥S => τ j = i).card)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      rw [hfilt0, Finset.card_empty]
      norm_num
    rw [hzero, mul_zero]

/-- Evaluating the multilinear extension of `fourierChar ℝ S` gives `∏ j ∈ S, ξ j`. -/
private theorem mlExt_fourierChar_eval {n : ℕ} (S : Finset (Fin n)) (ξ : Fin n → ℝ) :
    (mlExt (fourierChar ℝ S)).eval ξ = ∏ j ∈ S, ξ j := by
  rw [mlExt_eval]
  have hcongr : ∀ T : Finset (Fin n),
      fourierCoeff ℝ (fourierChar ℝ S) T * ∏ j ∈ T, ξ j =
        if S = T then ∏ j ∈ S, ξ j else 0 := fun T => by
    rw [MarkovBoundedPolyHomogeneousCore.fourierCoeff_fourierChar]
    by_cases h : S = T
    · subst h; simp
    · simp [h]
  rw [Finset.sum_congr rfl fun T _ => hcongr T, Finset.sum_ite_eq Finset.univ S]
  simp

/-- Shared linearity identity for averaging operators evaluated via `mlExt φ`. -/
private theorem sum_weighted_mlExt_linear {n d : ℕ} (c : ℝ)
    (w : Assignment d → ℝ) (ξ : Assignment d → Fin n → ℝ) (φ : Assignment n → ℝ) :
    c * ∑ z : Assignment d, w z * (mlExt φ).eval (ξ z) =
      ∑ S : Finset (Fin n), fourierCoeff ℝ φ S *
        (c * ∑ z : Assignment d, w z * (mlExt (fourierChar ℝ S)).eval (ξ z)) := by
  have hml_sum : ∀ z : Assignment d,
      (mlExt φ).eval (ξ z) =
        ∑ S : Finset (Fin n), fourierCoeff ℝ φ S * (mlExt (fourierChar ℝ S)).eval (ξ z) :=
    fun z => by
      rw [mlExt_eval]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [mlExt_fourierChar_eval]
  simp_rw [hml_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  refine Finset.sum_congr rfl fun z _ => ?_
  ring

/-- Exact expectation over `z : Assignment d` of `(∏ i, z_i) * ∏ j ∈ S, ((1/d) ∑ i, z_i * f j i)`,
reducing sums over all maps `S → Fin d` to permutations `Equiv.Perm (Fin d)`. -/
private theorem expectation_prod_linear_form {n d : ℕ} {S : Finset (Fin n)} (hS : S.card = d)
    (f : Fin n → Fin d → ℝ) :
    (2 : ℝ)⁻¹ ^ d * ∑ z : Assignment d, fourierChar ℝ Finset.univ z *
        (∏ j ∈ S, (1 / (d : ℝ)) * ∑ i : Fin d, boolPM ℝ (z i) * f j i) =
      (1 / (d : ℝ)) ^ d * ∑ σ : Equiv.Perm (Fin d),
        ∏ i : Fin d, f ((S.orderIsoOfFin hS i).1) (σ i) := by
  have hprod_S : ∀ z : Assignment d,
      (∏ j ∈ S, (1 / (d : ℝ)) * ∑ i : Fin d, boolPM ℝ (z i) * f j i) =
        (1 / (d : ℝ)) ^ d * ∑ τ : ↥S → Fin d,
          (∏ j : ↥S, boolPM ℝ (z (τ j))) * ∏ j : ↥S, f j.1 (τ j) := by
    intro z
    rw [Finset.prod_mul_distrib, Finset.prod_const, hS]
    congr 1
    rw [← Finset.prod_coe_sort S, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.prod_mul_distrib]
  simp_rw [hprod_S]
  have hswap : (2 : ℝ)⁻¹ ^ d * ∑ z : Assignment d,
        fourierChar ℝ Finset.univ z * ((1 / (d : ℝ)) ^ d * ∑ τ : ↥S → Fin d,
          (∏ j : ↥S, boolPM ℝ (z (τ j))) * ∏ j : ↥S, f j.1 (τ j)) =
      (1 / (d : ℝ)) ^ d * ∑ τ : ↥S → Fin d,
        ((2 : ℝ)⁻¹ ^ d * ∑ z : Assignment d,
          (∏ i : Fin d, boolPM ℝ (z i)) * ∏ j : ↥S, boolPM ℝ (z (τ j))) *
          ∏ j : ↥S, f j.1 (τ j) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp_rw [Finset.sum_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    dsimp only [fourierChar]
    ring
  rw [hswap]
  have hbij_sum : ∀ τ : ↥S → Fin d,
      ((2 : ℝ)⁻¹ ^ d * ∑ z : Assignment d,
        (∏ i : Fin d, boolPM ℝ (z i)) * ∏ j : ↥S, boolPM ℝ (z (τ j))) *
        ∏ j : ↥S, f j.1 (τ j) =
      if Function.Bijective τ then ∏ j : ↥S, f j.1 (τ j) else 0 := by
    intro τ
    rw [sum_assignment_char_comp_eq_ite_bijective S hS τ]
    split_ifs <;> ring
  simp_rw [hbij_sum]
  let iso : Fin d ≃ S := (S.orderIsoOfFin hS).toEquiv
  let ePerm : Equiv.Perm (Fin d) ≃ { τ : ↥S → Fin d // Function.Bijective τ } :=
    { toFun := fun σ => ⟨fun j => σ (iso.symm j), σ.bijective.comp iso.symm.bijective⟩
      invFun := fun τ =>
        let e : ↥S ≃ Fin d := Equiv.ofBijective τ.1 τ.2
        iso.trans e
      left_inv := fun σ => by ext i; simp
      right_inv := fun τ => by ext j; simp }
  congr 1
  rw [← Finset.sum_filter, Finset.sum_subtype _ (fun τ =>
    Finset.mem_filter.trans (and_iff_right (Finset.mem_univ τ))) _, ← ePerm.sum_comp]
  refine Finset.sum_congr rfl fun σ _ => ?_
  dsimp only [ePerm, Equiv.coe_fn_mk]
  rw [← iso.prod_comp]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [iso]

/-- Mapping weight-`k` subsets of `Fin d` into `S` (`S.card = d`) via `restrictEmb S hS` sums to
the layer-`k` powerset Fourier character sum over `S`. -/
private theorem sum_restrictVec_fourierChar_layer {n d k : ℕ} {S : Finset (Fin n)} (hS : S.card = d)
    (x : Assignment n) :
    (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin d) => A.card = k),
        fourierChar ℝ A (restrictVec S hS x)) =
      ∑ T ∈ S.powerset.filter (fun T => T.card = k), fourierChar ℝ T x := by
  let emb : Fin d ↪ Fin n := restrictEmb S hS
  let iso : Fin d ≃ S := (S.orderIsoOfFin hS).toEquiv
  have hchar : ∀ A : Finset (Fin d),
      fourierChar ℝ A (restrictVec S hS x) = fourierChar ℝ (A.map emb) x := fun A => by
    dsimp only [fourierChar, restrictVec]
    rw [Finset.prod_map]
    rfl
  simp_rw [hchar]
  have hmap_S : (Finset.univ.filter (fun A : Finset (Fin d) => A.card = k)).image
      (fun A => A.map emb) = S.powerset.filter (fun T => T.card = k) := by
    ext T
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset]
    constructor
    · rintro ⟨A, hA, rfl⟩
      refine ⟨fun j hj => ?_, ?_⟩
      · rw [Finset.mem_map] at hj
        obtain ⟨i, _, rfl⟩ := hj
        exact (iso i).2
      · rw [Finset.card_map]; exact hA
    · rintro ⟨hTS, hTk⟩
      refine ⟨Finset.univ.filter (fun i : Fin d => (iso i).1 ∈ T), ?_, ?_⟩
      · refine (Finset.card_bij (fun i _ => (iso i).1)
          (fun i hi => (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h => iso.injective (Subtype.ext h))
          (fun j hj => ⟨iso.symm ⟨j, hTS hj⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by simpa [iso] using hj⟩, by simp [iso]⟩)).trans hTk
      · ext j
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hj
          refine ⟨iso.symm ⟨j, hTS hj⟩, ?_, ?_⟩
          · have h1 : (iso (iso.symm ⟨j, hTS hj⟩)).1 = j := congrArg Subtype.val (iso.apply_symm_apply _)
            rwa [h1]
          · exact congrArg Subtype.val (iso.apply_symm_apply _)
  rw [← hmap_S, Finset.sum_image]
  intro A₁ _ A₂ _ h
  ext i
  have hmem := Finset.ext_iff.mp h (emb i)
  simp only [Finset.mem_map] at hmem
  constructor
  · intro hi1
    obtain ⟨j, hj, hij⟩ := hmem.mp ⟨i, hi1, rfl⟩
    exact (emb.injective hij) ▸ hj
  · intro hi2
    obtain ⟨j, hj, hij⟩ := hmem.mpr ⟨i, hi2, rfl⟩
    exact (emb.injective hij) ▸ hj

/-- Exact action of `boolAOp` on `fourierChar ℝ S` (`Eq. 5.3`): for `1 ≤ d`, `S.card = d`,
and `v_k := fun i => decide (i.val < k)` (`k ≤ d`),
`(boolAOp hd v_k (fourierChar ℝ S)) x = (d! / d^d) / C(d, k) * ∑_{T ⊆ S, T.card = k} χ_T x`. -/
theorem boolAOp_fourierChar_layer {n d k : ℕ} (hd : 1 ≤ d) (hk : k ≤ d)
    {S : Finset (Fin n)} (hS : S.card = d) (x : Assignment n) :
    boolAOp hd (fun i : Fin d => decide (i.val < k)) (fourierChar ℝ S) x =
      ((d.factorial : ℝ) / (d : ℝ) ^ d) / (Nat.choose d k : ℝ) *
        ∑ T ∈ S.powerset.filter (fun T => T.card = k), fourierChar ℝ T x := by
  let v : Fin d → Bool := fun i => decide (i.val < k)
  change (2 : ℝ)⁻¹ ^ d * ∑ z : Assignment d, fourierChar ℝ Finset.univ z *
    (mlExt (fourierChar ℝ S)).eval (fun j => (1 / (d : ℝ)) * ∑ i : Fin d,
      boolPM ℝ (z i) * (if v i then boolPM ℝ (x j) else 1)) = _
  simp_rw [mlExt_fourierChar_eval S]
  rw [expectation_prod_linear_form hS (fun j i => if v i then boolPM ℝ (x j) else 1)]
  let subsetOf : Equiv.Perm (Fin d) → Finset (Fin d) :=
    fun σ => Finset.univ.filter fun i : Fin d => (σ i).val < k
  have mem_subsetOf : ∀ (σ : Equiv.Perm (Fin d)) (i : Fin d),
      i ∈ subsetOf σ ↔ (σ i).val < k := fun σ i => by simp [subsetOf]
  have hterm_chi : ∀ σ : Equiv.Perm (Fin d),
      (∏ i : Fin d, (if v (σ i) then boolPM ℝ (x ((S.orderIsoOfFin hS i).1)) else 1)) =
        fourierChar ℝ (subsetOf σ) (restrictVec S hS x) := fun σ => by
    dsimp only [fourierChar, v, subsetOf, restrictVec]
    have h1 : (∏ i ∈ Finset.univ.filter (fun i : Fin d => (σ i).val < k),
        boolPM ℝ (x ((S.orderIsoOfFin hS i).1))) =
        ∏ i : Fin d, if (σ i).val < k then boolPM ℝ (x ((S.orderIsoOfFin hS i).1)) else 1 := by
      rw [Finset.prod_filter]
    rw [h1]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [decide_eq_true_eq]
  simp_rw [hterm_chi]
  have hcard_sub : ∀ σ : Equiv.Perm (Fin d), (subsetOf σ).card = k := fun σ => by
    rw [← finset_lt_card hk]
    refine Finset.card_bij (fun i _ => σ i)
      (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_subsetOf σ i).mp hi⟩)
      (fun _ _ _ _ h => σ.injective h)
      (fun j hj => ⟨σ.symm j, (mem_subsetOf σ (σ.symm j)).mpr
        (by simpa using (Finset.mem_filter.mp hj).2), by simp⟩)
  have hgroup_perm : (∑ σ : Equiv.Perm (Fin d),
        fourierChar ℝ (subsetOf σ) (restrictVec S hS x)) =
      ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin d) => A.card = k),
        ((Finset.univ.filter (fun σ : Equiv.Perm (Fin d) => subsetOf σ = A)).card : ℝ) *
          fourierChar ℝ A (restrictVec S hS x) := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Equiv.Perm (Fin d))))
      (t := Finset.univ.filter (fun A : Finset (Fin d) => A.card = k))
      (g := subsetOf)
      (fun σ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard_sub σ⟩)
      (fun σ => fourierChar ℝ (subsetOf σ) (restrictVec S hS x))
    rw [← hfib]
    refine Finset.sum_congr rfl fun A _ => ?_
    have hcongr : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin d) => subsetOf σ = A),
        fourierChar ℝ (subsetOf σ) (restrictVec S hS x) =
          fourierChar ℝ A (restrictVec S hS x) := fun σ hσ => by
      rw [(Finset.mem_filter.mp hσ).2]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  have hconst_count : ∀ A B : Finset (Fin d), A.card = k → B.card = k →
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin d) => subsetOf σ = A)).card =
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin d) => subsetOf σ = B)).card := by
    intro A B hA hB
    obtain ⟨π, hπ⟩ := exists_perm_map_finset (hA.trans hB.symm)
    refine Finset.card_bij (fun σ _ => σ * π.symm)
      (fun σ hσ => by
        have hσeq : subsetOf σ = A := (Finset.mem_filter.mp hσ).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        ext j
        rw [mem_subsetOf]
        change (σ (π.symm j)).val < k ↔ j ∈ B
        rw [← mem_subsetOf σ (π.symm j), hσeq]
        simpa using (hπ (π.symm j)))
      (fun σ₁ _ σ₂ _ h => mul_right_cancel h)
      (fun σ' hσ' => ⟨σ' * π, by
        have hσeq : subsetOf σ' = B := (Finset.mem_filter.mp hσ').2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        ext i
        rw [mem_subsetOf]
        change (σ' (π i)).val < k ↔ i ∈ A
        rw [← mem_subsetOf σ' (π i), hσeq]
        exact (hπ i).symm, by ext i; simp⟩)
  let c₀ : ℕ := (Finset.univ.filter (fun σ : Equiv.Perm (Fin d) => subsetOf σ = subsetOf 1)).card
  have hc₀_mul : Nat.choose d k * c₀ = d.factorial := by
    have hsum_cnt : ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin d) => A.card = k),
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin d) => subsetOf σ = A)).card =
        d.factorial := by
      have hfib := Finset.card_eq_sum_card_fiberwise
        (s := (Finset.univ : Finset (Equiv.Perm (Fin d))))
        (t := Finset.univ.filter (fun A : Finset (Fin d) => A.card = k))
        (f := subsetOf)
        (fun σ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard_sub σ⟩)
      rw [← hfib, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    have hcongr : ∀ A ∈ Finset.univ.filter (fun A : Finset (Fin d) => A.card = k),
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin d) => subsetOf σ = A)).card = c₀ := fun A hA =>
      hconst_count A _ (Finset.mem_filter.mp hA).2 (hcard_sub 1)
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, card_filter_card_eq_choose d k,
      smul_eq_mul] at hsum_cnt
    exact hsum_cnt
  rw [hgroup_perm]
  have hcongr_c : ∀ A ∈ Finset.univ.filter (fun A : Finset (Fin d) => A.card = k),
      ((Finset.univ.filter (fun σ : Equiv.Perm (Fin d) => subsetOf σ = A)).card : ℝ) *
        fourierChar ℝ A (restrictVec S hS x) =
      (c₀ : ℝ) * fourierChar ℝ A (restrictVec S hS x) := fun A hA => by
    rw [hconst_count A _ (Finset.mem_filter.mp hA).2 (hcard_sub 1)]
  rw [Finset.sum_congr rfl hcongr_c, ← Finset.mul_sum, sum_restrictVec_fourierChar_layer hS x]
  have hc_real : (Nat.choose d k : ℝ) * (c₀ : ℝ) = (d.factorial : ℝ) := by
    exact_mod_cast hc₀_mul
  have hch_ne : (Nat.choose d k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hk))
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  calc (1 / (d : ℝ)) ^ d * ((c₀ : ℝ) *
        ∑ T ∈ S.powerset.filter (fun T => T.card = k), fourierChar ℝ T x)
      = ((c₀ : ℝ) / (d : ℝ) ^ d) *
          ∑ T ∈ S.powerset.filter (fun T => T.card = k), fourierChar ℝ T x := by
        rw [one_div, inv_pow]; ring
    _ = ((d.factorial : ℝ) / (d : ℝ) ^ d) / (Nat.choose d k : ℝ) *
          ∑ T ∈ S.powerset.filter (fun T => T.card = k), fourierChar ℝ T x := by
        congr 1
        field_simp [hch_ne, hd_ne]
        linarith [hc_real]

/-- Pointwise bound `|δ y| ≤ ‖δ̂‖₁` for every Boolean function `δ : Assignment d → ℝ`. -/
theorem abs_le_l1FourierNorm {d : ℕ} (δ : Assignment d → ℝ) (y : Assignment d) :
    |δ y| ≤ l1FourierNorm δ := by
  rw [fourier_expansion δ y]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun T _ => ?_)
  rw [abs_mul]
  have hchi : |fourierChar ℝ T y| = 1 := by
    dsimp only [fourierChar]; rw [Finset.abs_prod]; simp
  rw [hchi, mul_one]

/-- Linearity of `boolAOp` with respect to the Fourier expansion of `φ`. -/
theorem boolAOp_linear {n d : ℕ} (hd : 1 ≤ d) (v : Fin d → Bool) (φ : Assignment n → ℝ)
    (x : Assignment n) :
    boolAOp hd v φ x = ∑ S : Finset (Fin n),
      fourierCoeff ℝ φ S * boolAOp hd v (fourierChar ℝ S) x :=
  sum_weighted_mlExt_linear ((2 : ℝ)⁻¹ ^ d) (fun z => fourierChar ℝ Finset.univ z)
    (fun z j => (1 / (d : ℝ)) * ∑ i : Fin d,
      boolPM ℝ (z i) * (if v i then boolPM ℝ (x j) else 1)) φ

/-- **`Theorem 5.1` (`theorem_5_1_boolean_error_cancellation`, `Eq. 5.1`–`Eq. 5.3`):**
if `φ : Assignment n → ℝ` is homogeneous of degree `d` bounded by `M` on `{-1, +1}^n`, and
`δ : Assignment d → ℝ` is symmetric, then
`|∑_{|S| = d} φ̂(S) δ(x|_S)| ≤ (d^d / d!) * M * ‖δ̂‖₁` for every `x : Assignment n`. -/
theorem theorem_5_1_boolean_error_cancellation {n d : ℕ} {φ : Assignment n → ℝ}
    (hhomog : ∀ S : Finset (Fin n), S.card ≠ d → fourierCoeff ℝ φ S = 0)
    {M : ℝ} (hM : ∀ y : Assignment n, |φ y| ≤ M)
    {δ : Assignment d → ℝ} (hδ : IsSymmAssign d δ) (x : Assignment n) :
    |∑ S : Finset (Fin n), if hS : S.card = d then
        fourierCoeff ℝ φ S * δ (restrictVec S hS x) else 0| ≤
      ((d : ℝ) ^ d / (d.factorial : ℝ)) * (M * l1FourierNorm δ) := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hsum_empty : (∑ S : Finset (Fin n), if hS : S.card = 0 then
        fourierCoeff ℝ φ S * δ (restrictVec S hS x) else 0) =
        fourierCoeff ℝ φ ∅ * δ (restrictVec ∅ Finset.card_empty x) := by
      have hcongr : ∀ S : Finset (Fin n),
          (if hS : S.card = 0 then fourierCoeff ℝ φ S * δ (restrictVec S hS x) else 0) =
          if S = ∅ then fourierCoeff ℝ φ ∅ * δ (restrictVec ∅ Finset.card_empty x) else 0 :=
        fun S => by
          by_cases hS : S = ∅
          · subst hS; simp
          · have hne : S.card ≠ 0 := fun hc => hS (Finset.card_eq_zero.mp hc)
            simp [hS, hne]
      rw [Finset.sum_congr rfl fun S _ => hcongr S, Finset.sum_ite_eq']
      simp
    have hcoeff0 : fourierCoeff ℝ φ ∅ = φ (fun _ => false) := by
      rw [fourier_expansion φ (fun _ => false)]
      have hcongr : ∀ S : Finset (Fin n),
          fourierCoeff ℝ φ S * fourierChar ℝ S (fun _ => false) =
          if S = ∅ then fourierCoeff ℝ φ ∅ else 0 := fun S => by
        by_cases hS : S = ∅
        · subst hS; simp
        · rw [hhomog S (fun hc => hS (Finset.card_eq_zero.mp hc)), zero_mul]
          exact (ite_eq_right_iff.mpr fun hc => absurd hc hS).symm
      rw [Finset.sum_congr rfl fun S _ => hcongr S, Finset.sum_ite_eq']
      simp
    rw [hsum_empty, abs_mul, hcoeff0]
    have h01 : (((0 : ℕ) : ℝ) ^ 0 / ((0 : ℕ).factorial : ℝ)) = 1 := by norm_num
    rw [h01, one_mul]
    exact mul_le_mul (hM _) (abs_le_l1FourierNorm δ _) (abs_nonneg _)
      ((abs_nonneg (φ fun _ => false)).trans (hM (fun _ => false)))
  · have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM (fun _ => false))
    have hdelta_expand : ∀ {S : Finset (Fin n)} (hS : S.card = d),
        δ (restrictVec S hS x) =
          ∑ k ∈ Finset.range (d + 1),
            ((d : ℝ) ^ d / (d.factorial : ℝ)) * (Nat.choose d k : ℝ) *
              symmFourierCoeff d δ k *
              boolAOp hd (fun i : Fin d => decide (i.val < k)) (fourierChar ℝ S) x := by
      intro S hS
      rw [fourier_expansion δ (restrictVec S hS x)]
      have hbij : (∑ T : Finset (Fin d), fourierCoeff ℝ δ T * fourierChar ℝ T (restrictVec S hS x)) =
          ∑ k ∈ Finset.range (d + 1),
            ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin d) => T.card = k),
              fourierCoeff ℝ δ T * fourierChar ℝ T (restrictVec S hS x) := by
        symm
        rw [← Finset.sum_biUnion]
        · refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext T
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
            true_and, iff_true]
          exact ⟨T.card, Nat.lt_succ_of_le (Finset.card_le_univ T |>.trans (by simp)), rfl⟩
        · intro k₁ _ k₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro T h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact hne (h1.symm.trans h2)
      rw [hbij]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hIk_card := finset_lt_card hk_le
      have hcongr : ∀ T ∈ Finset.univ.filter (fun T : Finset (Fin d) => T.card = k),
          fourierCoeff ℝ δ T * fourierChar ℝ T (restrictVec S hS x) =
            symmFourierCoeff d δ k * fourierChar ℝ T (restrictVec S hS x) := fun T hT => by
        dsimp only [symmFourierCoeff]
        rw [symm_fourierCoeff_eq hδ ((Finset.mem_filter.mp hT).2.trans hIk_card.symm)]
      rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum,
        sum_restrictVec_fourierChar_layer hS x, boolAOp_fourierChar_layer hd hk_le hS x]
      have hch_ne : (Nat.choose d k : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hk_le))
      have hfac_ne : (d.factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.factorial_pos d))
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
      field_simp [hch_ne, hfac_ne, hd_ne]
    have hdelta_eq : (∑ S : Finset (Fin n), if hS : S.card = d then
          fourierCoeff ℝ φ S * δ (restrictVec S hS x) else 0) =
        ((d : ℝ) ^ d / (d.factorial : ℝ)) *
          ∑ k ∈ Finset.range (d + 1), (Nat.choose d k : ℝ) * symmFourierCoeff d δ k *
            boolAOp hd (fun i : Fin d => decide (i.val < k)) φ x := by
      have hterm : ∀ S : Finset (Fin n),
          (if hS : S.card = d then fourierCoeff ℝ φ S * δ (restrictVec S hS x) else 0) =
          ∑ k ∈ Finset.range (d + 1),
            ((d : ℝ) ^ d / (d.factorial : ℝ)) * (Nat.choose d k : ℝ) * symmFourierCoeff d δ k *
              (fourierCoeff ℝ φ S *
                boolAOp hd (fun i : Fin d => decide (i.val < k)) (fourierChar ℝ S) x) := by
        intro S
        by_cases hS : S.card = d
        · simp only [hS, ↓reduceDIte]
          rw [hdelta_expand hS, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
        · simp only [hS, ↓reduceDIte, hhomog S hS, zero_mul, mul_zero, Finset.sum_const_zero]
      simp_rw [hterm]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [boolAOp_linear hd _ φ x, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      ring
    rw [hdelta_eq, abs_mul, abs_of_nonneg (by positivity)]
    have hsum_le : |∑ k ∈ Finset.range (d + 1), (Nat.choose d k : ℝ) * symmFourierCoeff d δ k *
        boolAOp hd (fun i : Fin d => decide (i.val < k)) φ x| ≤
        M * l1FourierNorm δ := by
      calc |∑ k ∈ Finset.range (d + 1), (Nat.choose d k : ℝ) * symmFourierCoeff d δ k *
            boolAOp hd (fun i : Fin d => decide (i.val < k)) φ x|
          ≤ ∑ k ∈ Finset.range (d + 1), |(Nat.choose d k : ℝ) * symmFourierCoeff d δ k *
              boolAOp hd (fun i : Fin d => decide (i.val < k)) φ x| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range (d + 1),
              (Nat.choose d k : ℝ) * |symmFourierCoeff d δ k| * M := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            exact mul_le_mul_of_nonneg_left (boolAOp_norm_le hd _ hM x) (by positivity)
        _ = M * ∑ k ∈ Finset.range (d + 1), (Nat.choose d k : ℝ) * |symmFourierCoeff d δ k| := by
            rw [← Finset.sum_mul, mul_comm]
        _ = M * l1FourierNorm δ := by rw [sum_choose_symmFourierCoeff_eq_l1 hδ]
    exact mul_le_mul_of_nonneg_left hsum_le (by positivity)

/-! ## Section 2: Real `A_v` Operator & `Theorem 5.2` -/

/-- Sign Boolean vector `decide (0 ≤ x j)` associated with `x : Fin n → ℝ`. -/
noncomputable def sgnVec {n : ℕ} (x : Fin n → ℝ) : Assignment n :=
  fun j => decide (0 ≤ x j)

/-- For nonzero `t : ℝ`, `boolPM ℝ (decide (0 ≤ t)) = realSgn t`. -/
theorem boolPM_sgnVec_eq_realSgn {t : ℝ} (ht : t ≠ 0) :
    boolPM ℝ (decide (0 ≤ t)) = realSgn t := by
  dsimp only [realSgn]
  rcases lt_trichotomy t 0 with h | rfl | h
  · have hnot : ¬ (0 ≤ t) := not_le.mpr h
    simp [h, hnot]
  · exact absurd rfl ht
  · have hle : 0 ≤ t := h.le
    have hnot : ¬ (t < 0) := not_lt.mpr hle
    simp [hle, hnot, ht]

/-- `fourierChar ℝ S (sgnVec x) = realSgn (∏ i : Fin d, restrictVec S hS x i)` whenever all
coordinates of `x` are nonzero. -/
theorem fourierChar_sgnVec_eq_realSgn_prod {n d : ℕ} {S : Finset (Fin n)} (hS : S.card = d)
    {x : Fin n → ℝ} (hx : ∀ j : Fin n, x j ≠ 0) :
    fourierChar ℝ S (sgnVec x) = realSgn (∏ i : Fin d, restrictVec S hS x i) := by
  let iso : Fin d ≃ S := (S.orderIsoOfFin hS).toEquiv
  have hprod : (∏ i : Fin d, restrictVec S hS x i) = ∏ j ∈ S, x j := by
    rw [← Finset.prod_coe_sort S]
    exact iso.prod_comp (fun j : ↥S => x j.1)
  rw [hprod, realSgn_prod]
  dsimp only [fourierChar, sgnVec]
  refine Finset.prod_congr rfl fun j _ => (boolPM_sgnVec_eq_realSgn (hx j))

/-- Scaled real operator `A_v` (`§5`, `p. 607`): for `1 ≤ d`, `0 < ε`, and `v : Fin d → ℕ`,
evaluates `mlExt f` at fractional averages over `z ∈ {±1}^d` scaled by `ε^{v_i} √(1 + ε)`. -/
noncomputable def realAOp {n d : ℕ} (_hd : 1 ≤ d) {ε : ℝ} (_hε0 : 0 < ε) (v : Fin d → ℕ)
    (f : Assignment n → ℝ) (x : Fin n → ℝ) : ℝ :=
  (2 : ℝ)⁻¹ ^ d * ∑ z : Assignment d,
    fourierChar ℝ Finset.univ z *
      (mlExt f).eval (fun j => (1 / (d : ℝ)) * ∑ i : Fin d,
        boolPM ℝ (z i) * x j * (x j ^ 2 - 1) ^ (v i) / (ε ^ (v i) * Real.sqrt (1 + ε)))

/-- **`Eq. 5.7` (`realAOp_norm_le`):** on `X_ε^n`, `‖A_v φ‖_∞ ≤ ‖φ‖_∞`. -/
theorem realAOp_norm_le {n d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε0 : 0 < ε) (v : Fin d → ℕ)
    {φ : Assignment n → ℝ} {M : ℝ} (hM : ∀ y : Assignment n, |φ y| ≤ M)
    {x : Fin n → ℝ} (hx : ∀ j : Fin n, |x j ^ 2 - 1| ≤ ε) :
    |realAOp hd hε0 v φ x| ≤ M := by
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM (fun _ => false))
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have h1e_pos : 0 < 1 + ε := by linarith
  have hsq_pos : 0 < Real.sqrt (1 + ε) := Real.sqrt_pos.mpr h1e_pos
  dsimp only [realAOp]
  rw [abs_mul, abs_of_nonneg (by positivity)]
  have hsum_le : |∑ z : Assignment d, fourierChar ℝ Finset.univ z *
      (mlExt φ).eval (fun j => (1 / (d : ℝ)) * ∑ i : Fin d,
        boolPM ℝ (z i) * x j * (x j ^ 2 - 1) ^ (v i) / (ε ^ (v i) * Real.sqrt (1 + ε)))| ≤
      ∑ _z : Assignment d, M := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
    rw [abs_mul]
    have hchi : |fourierChar ℝ (Finset.univ : Finset (Fin d)) z| = 1 := by
      dsimp only [fourierChar]; rw [Finset.abs_prod]; simp
    rw [hchi, one_mul]
    refine mlExt_cube_max_bound hM fun j => ?_
    have hxj : |x j| ≤ Real.sqrt (1 + ε) := by
      have hsq : x j ^ 2 ≤ 1 + ε := by linarith [(abs_le.mp (hx j)).2]
      have hle : |x j| ^ 2 ≤ (Real.sqrt (1 + ε)) ^ 2 := by
        rw [sq_abs, Real.sq_sqrt h1e_pos.le]; exact hsq
      have := sq_le_sq.mp hle
      rwa [abs_of_nonneg (abs_nonneg _), abs_of_nonneg hsq_pos.le] at this
    have hcoord : |(1 / (d : ℝ)) * ∑ i : Fin d,
        boolPM ℝ (z i) * x j * (x j ^ 2 - 1) ^ (v i) / (ε ^ (v i) * Real.sqrt (1 + ε))| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc (1 / (d : ℝ)) * |∑ i : Fin d,
            boolPM ℝ (z i) * x j * (x j ^ 2 - 1) ^ (v i) / (ε ^ (v i) * Real.sqrt (1 + ε))|
          ≤ (1 / (d : ℝ)) * ∑ i : Fin d,
              |boolPM ℝ (z i) * x j * (x j ^ 2 - 1) ^ (v i) /
                (ε ^ (v i) * Real.sqrt (1 + ε))| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (1 / (d : ℝ)) * ∑ _i : Fin d, (1 : ℝ) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
            have hden : 0 < ε ^ (v i) * Real.sqrt (1 + ε) := by positivity
            rw [abs_div, abs_of_pos hden, div_le_one hden, abs_mul, abs_mul, abs_boolPM,
              one_mul, abs_pow]
            calc |x j| * |x j ^ 2 - 1| ^ (v i)
                ≤ Real.sqrt (1 + ε) * ε ^ (v i) :=
                  mul_le_mul hxj (pow_le_pow_left₀ (abs_nonneg _) (hx j) (v i))
                    (by positivity) hsq_pos.le
              _ = ε ^ (v i) * Real.sqrt (1 + ε) := mul_comm _ _
        _ = 1 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
            field_simp [hd_pos.ne']
    exact abs_le.mp hcoord
  calc (2 : ℝ)⁻¹ ^ d * |∑ z : Assignment d, _|
      ≤ (2 : ℝ)⁻¹ ^ d * ∑ _z : Assignment d, M := by gcongr
    _ = (2 : ℝ)⁻¹ ^ d * ((2 : ℝ) ^ d * M) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        rfl
    _ = M := by
        have h2d : (2 : ℝ) ^ d ≠ 0 := pow_ne_zero d (by norm_num)
        rw [inv_pow]
        field_simp [h2d]

/-- Linearity of `realAOp` with respect to the Fourier expansion of `φ`. -/
theorem realAOp_linear {n d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε0 : 0 < ε) (v : Fin d → ℕ)
    (φ : Assignment n → ℝ) (x : Fin n → ℝ) :
    realAOp hd hε0 v φ x = ∑ S : Finset (Fin n),
      fourierCoeff ℝ φ S * realAOp hd hε0 v (fourierChar ℝ S) x :=
  sum_weighted_mlExt_linear ((2 : ℝ)⁻¹ ^ d) (fun z => fourierChar ℝ Finset.univ z)
    (fun z j => (1 / (d : ℝ)) * ∑ i : Fin d,
      boolPM ℝ (z i) * x j * (x j ^ 2 - 1) ^ (v i) / (ε ^ (v i) * Real.sqrt (1 + ε))) φ

/-- Normalization weight multiplying `realAOp hd hε0 v` in the representation of `Δ` (`§5`). -/
noncomputable def realACoeff (d : ℕ) (ε : ℝ) (v : Fin d → ℕ) : ℝ :=
  ((d : ℝ) ^ d / (d.factorial : ℝ)) * (Real.sqrt (1 + ε)) ^ d * ε ^ (∑ i, v i) *
    ∏ i : Fin d, maclaurinParityCoeff (v i)

/-- **`Eq. 5.8` (`realAOp_fourierChar`):** weighting `realAOp` by `realACoeff` expresses the
permutation-averaged Maclaurin product term on `restrictVec S hS x`. -/
theorem realAOp_fourierChar {n d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε0 : 0 < ε)
    (v : Fin d → ℕ) {S : Finset (Fin n)} (hS : S.card = d) (x : Fin n → ℝ) :
    realACoeff d ε v * realAOp hd hε0 v (fourierChar ℝ S) x =
      (1 / (d.factorial : ℝ)) * ∑ σ : Equiv.Perm (Fin d),
        (∏ i : Fin d, restrictVec S hS x i) * maclaurinTerm (v ∘ σ) (restrictVec S hS x) := by
  dsimp only [realAOp, realACoeff]
  simp_rw [mlExt_fourierChar_eval S, show ∀ (z : Assignment d) (j : Fin n) (i : Fin d),
    boolPM ℝ (z i) * x j * (x j ^ 2 - 1) ^ (v i) / (ε ^ (v i) * Real.sqrt (1 + ε)) =
      boolPM ℝ (z i) * (x j * ((x j ^ 2 - 1) ^ (v i) / (ε ^ (v i) * Real.sqrt (1 + ε)))) from
    fun _ _ _ => by ring]
  rw [expectation_prod_linear_form hS (fun j i =>
    x j * ((x j ^ 2 - 1) ^ (v i) / (ε ^ (v i) * Real.sqrt (1 + ε))))]
  have hsq_pos : 0 < Real.sqrt (1 + ε) := Real.sqrt_pos.mpr (by linarith)
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  have hperm_term : ∀ σ : Equiv.Perm (Fin d),
      ((Real.sqrt (1 + ε)) ^ d * ε ^ (∑ i : Fin d, v i) * ∏ i : Fin d, maclaurinParityCoeff (v i)) *
        (∏ i : Fin d,
          x ((S.orderIsoOfFin hS i).1) * (((x ((S.orderIsoOfFin hS i).1)) ^ 2 - 1) ^ (v (σ i)) /
            (ε ^ (v (σ i)) * Real.sqrt (1 + ε)))) =
      (∏ i : Fin d, restrictVec S hS x i) * maclaurinTerm (v ∘ σ) (restrictVec S hS x) := by
    intro σ
    have hcoeff_σ : (∏ i : Fin d, maclaurinParityCoeff (v i)) =
        ∏ i : Fin d, maclaurinParityCoeff (v (σ i)) :=
      (Fintype.prod_equiv σ _ _ (fun _ => rfl)).symm
    have heps_σ : ε ^ (∑ i : Fin d, v i) = ∏ i : Fin d, ε ^ (v (σ i)) := by
      calc ε ^ (∑ i : Fin d, v i)
          = ∏ i : Fin d, ε ^ (v i) := (Finset.prod_pow_eq_pow_sum _ _ _).symm
        _ = ∏ i : Fin d, ε ^ (v (σ i)) := (Fintype.prod_equiv σ _ _ (fun _ => rfl)).symm
    have hsq_d : (Real.sqrt (1 + ε)) ^ d = ∏ _i : Fin d, Real.sqrt (1 + ε) := by
      simp
    rw [hcoeff_σ, heps_σ, hsq_d]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    dsimp only [maclaurinTerm, restrictVec, Function.comp_apply]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hden1 : ε ^ (v (σ i)) ≠ 0 := pow_ne_zero _ hε0.ne'
    have hden2 : Real.sqrt (1 + ε) ≠ 0 := hsq_pos.ne'
    field_simp [hden1, hden2]
  calc ((d : ℝ) ^ d / (d.factorial : ℝ) * (Real.sqrt (1 + ε)) ^ d * ε ^ (∑ i, v i) *
        ∏ i : Fin d, maclaurinParityCoeff (v i)) * ((1 / (d : ℝ)) ^ d *
          ∑ σ : Equiv.Perm (Fin d), ∏ i : Fin d,
            x ((S.orderIsoOfFin hS i).1) * (((x ((S.orderIsoOfFin hS i).1)) ^ 2 - 1) ^ (v (σ i)) /
              (ε ^ (v (σ i)) * Real.sqrt (1 + ε))))
      = ∑ σ : Equiv.Perm (Fin d),
          (1 / (d.factorial : ℝ)) * ((d : ℝ) ^ d * (1 / (d : ℝ)) ^ d) *
            (((Real.sqrt (1 + ε)) ^ d * ε ^ (∑ i : Fin d, v i) *
              ∏ i : Fin d, maclaurinParityCoeff (v i)) *
            (∏ i : Fin d,
              x ((S.orderIsoOfFin hS i).1) * (((x ((S.orderIsoOfFin hS i).1)) ^ 2 - 1) ^ (v (σ i)) /
                (ε ^ (v (σ i)) * Real.sqrt (1 + ε))))) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        ring
    _ = (1 / (d.factorial : ℝ)) * ∑ σ : Equiv.Perm (Fin d),
          (∏ i : Fin d, restrictVec S hS x i) * maclaurinTerm (v ∘ σ) (restrictVec S hS x) := by
        have hdd : (d : ℝ) ^ d * (1 / (d : ℝ)) ^ d = 1 := by
          rw [one_div, inv_pow, mul_inv_cancel₀ (pow_ne_zero d hd_ne)]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [hdd, mul_one]
        congr 1
        have hpm := hperm_term σ
        rw [← hpm]

/-- Tail `tsum` geometric bound `∑' v, (if ∑ v ≤ D then 0 else ε^{∑ v}) ≤ ε^{D+1} C(D+d, d) d`
for `1 ≤ d` and `0 ≤ ε ≤ D / (D + d)`. -/
theorem tsum_tail_geom_le {d D : ℕ} (hd : 1 ≤ d) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hεD : ε ≤ (D : ℝ) / ((D + d : ℕ) : ℝ)) :
    Summable (fun v : Fin d → ℕ => if v ∈ tupleDegLe d D then (0 : ℝ) else ε ^ (∑ i, v i)) ∧
      (∑' v : Fin d → ℕ, if v ∈ tupleDegLe d D then (0 : ℝ) else ε ^ (∑ i, v i)) ≤
        ε ^ (D + 1) * ((Nat.choose (D + d) d : ℕ) : ℝ) * (d : ℝ) := by
  classical
  have hε_lt1 : ε < 1 := by
    have hlt : (D : ℝ) / ((D + d : ℕ) : ℝ) < 1 := by
      rw [div_lt_one (by push_cast; positivity)]
      push_cast
      linarith [show (1 : ℝ) ≤ (d : ℝ) by exact_mod_cast hd]
    exact hεD.trans_lt hlt
  have hsumm_pow : ∀ m : ℕ, Summable (fun v : Fin m → ℕ => ∏ i : Fin m, ε ^ (v i)) := by
    intro m
    induction m with
    | zero => exact (hasSum_fintype _).summable
    | succ m ihm =>
        let e : ℕ × (Fin m → ℕ) ≃ (Fin (m + 1) → ℕ) :=
          { toFun := fun p i => i.cases p.1 p.2
            invFun := fun v => (v 0, Fin.tail v)
            left_inv := fun ⟨_, _⟩ => Prod.ext rfl (funext fun _ => rfl)
            right_inv := fun _ => funext (Fin.cases rfl (fun _ => rfl)) }
        have hgeom : Summable (fun k : ℕ => ε ^ k) := summable_geometric_of_lt_one hε0 hε_lt1
        have hmul : Summable (fun p : ℕ × (Fin m → ℕ) => ε ^ p.1 * ∏ i : Fin m, ε ^ (p.2 i)) :=
          Summable.mul_of_nonneg (f := fun k : ℕ => ε ^ k)
            (g := fun v : Fin m → ℕ => ∏ i : Fin m, ε ^ (v i))
            hgeom ihm (fun _ => by positivity) (fun _ => Finset.prod_nonneg fun _ _ => by positivity)
        refine (e.summable_iff).mp (hmul.congr fun p => ?_)
        change ε ^ p.1 * ∏ i : Fin m, ε ^ (p.2 i) = ∏ i : Fin (m + 1), ε ^ (i.cases p.1 p.2)
        rw [Fin.prod_univ_succ]
        simp
  have hsumm : Summable (fun v : Fin d → ℕ =>
      if v ∈ tupleDegLe d D then (0 : ℝ) else ε ^ (∑ i, v i)) := by
    have hbase : Summable (fun v : Fin d → ℕ => ε ^ (∑ i, v i)) :=
      (hsumm_pow d).congr fun v => Finset.prod_pow_eq_pow_sum _ _ _
    exact hbase.of_nonneg_of_le (fun v => by split_ifs <;> positivity) fun v => by
      split_ifs
      · exact pow_nonneg hε0 _
      · exact le_rfl
  refine ⟨hsumm, hsumm.tsum_le_of_sum_le fun F => ?_⟩
  obtain ⟨htail_sum, htail_le⟩ := sum_tail_choose_geom_le (N := D) hd hε0 hεD
  let M : ℕ := F.sup (fun v => ∑ i : Fin d, v i)
  have hsub : F ⊆ tupleDegLe d M := fun v hv =>
    mem_tupleDegLe.mpr (Finset.le_sup (f := fun v => ∑ i : Fin d, v i) hv)
  have hle_M : ∑ v ∈ F, (if v ∈ tupleDegLe d D then (0 : ℝ) else ε ^ (∑ i, v i)) ≤
      ∑ v ∈ tupleDegLe d M, (if v ∈ tupleDegLe d D then (0 : ℝ) else ε ^ (∑ i, v i)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by split_ifs <;> positivity
  have hbi : ∑ v ∈ tupleDegLe d M, (if v ∈ tupleDegLe d D then (0 : ℝ) else ε ^ (∑ i, v i)) =
      ∑ k ∈ Finset.range (M + 1),
        ∑ v ∈ tupleDegEq d k, (if v ∈ tupleDegLe d D then (0 : ℝ) else ε ^ (∑ i, v i)) := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := tupleDegLe d M) (t := Finset.range (M + 1)) (g := fun v => ∑ i, v i)
      (fun v hv => Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_tupleDegLe.mp hv)))]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext v
    simp only [Finset.mem_filter, mem_tupleDegLe, mem_tupleDegEq]
    exact ⟨fun h => h.2, fun h => ⟨h.le.trans hk_le, h⟩⟩
  have hd_bound : ∀ k ∈ Finset.range (M + 1),
      ∑ v ∈ tupleDegEq d k, (if v ∈ tupleDegLe d D then (0 : ℝ) else ε ^ (∑ i, v i)) ≤
        if k ≤ D then 0 else ε ^ k * ((Nat.choose (k + d - 1) k : ℕ) : ℝ) := by
    intro k _
    split_ifs with hkD
    · exact (Finset.sum_eq_zero fun v hv => by
        have hvle : v ∈ tupleDegLe d D := mem_tupleDegLe.mpr
          ((mem_tupleDegEq.mp hv).le.trans hkD)
        simp only [hvle, ↓reduceIte]).le
    · have hcard := card_tupleDegEq hd k
      have hcongr : ∑ v ∈ tupleDegEq d k,
          (if v ∈ tupleDegLe d D then (0 : ℝ) else ε ^ (∑ i, v i)) =
          ∑ _v ∈ tupleDegEq d k, ε ^ k := by
        refine Finset.sum_congr rfl fun v hv => ?_
        have hv_sum : ∑ i, v i = k := mem_tupleDegEq.mp hv
        have hnot : v ∉ tupleDegLe d D := by rw [mem_tupleDegLe]; omega
        simp only [hnot, ↓reduceIte, hv_sum]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, hcard, mul_comm]
  have hsum_ite : (∑ k ∈ Finset.range (M + 1),
        if k ≤ D then (0 : ℝ) else ε ^ k * ((Nat.choose (k + d - 1) k : ℕ) : ℝ)) ≤
      ∑' i : ℕ, ε ^ (D + 1 + i) * ((Nat.choose (D + 1 + i + d - 1) (D + 1 + i) : ℕ) : ℝ) := by
    by_cases hMD : M ≤ D
    · have hz : ∀ k ∈ Finset.range (M + 1),
          (if k ≤ D then (0 : ℝ) else ε ^ k * ((Nat.choose (k + d - 1) k : ℕ) : ℝ)) = 0 :=
        fun k hk => by
          have hkD : k ≤ D := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hMD
          simp only [hkD, ↓reduceIte]
      rw [Finset.sum_congr rfl hz, Finset.sum_const_zero]
      exact tsum_nonneg fun _ => by positivity
    · have hsplit : Finset.range (M + 1) = Finset.range (D + 1) ∪ Finset.Ico (D + 1) (M + 1) := by
        ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range (D + 1)) (Finset.Ico (D + 1) (M + 1)) :=
        Finset.disjoint_left.mpr fun k h1 h2 => by
          simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj]
      have hz : ∑ k ∈ Finset.range (D + 1),
          (if k ≤ D then (0 : ℝ) else ε ^ k * ((Nat.choose (k + d - 1) k : ℕ) : ℝ)) = 0 :=
        Finset.sum_eq_zero fun k hk => by
          have hkD : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          simp only [hkD, ↓reduceIte]
      rw [hz, zero_add]
      let embI : ℕ ↪ ℕ := ⟨fun i => D + 1 + i, fun _ _ h => by dsimp only at h; omega⟩
      have hico : Finset.Ico (D + 1) (M + 1) = (Finset.range (M - D)).map embI := by
        ext k
        simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range]
        constructor
        · rintro ⟨h1, h2⟩; refine ⟨k - (D + 1), by omega, ?_⟩; change D + 1 + (k - (D + 1)) = k; omega
        · rintro ⟨i, hi, hik⟩; have : k = D + 1 + i := hik.symm; rw [this]; exact ⟨by omega, by omega⟩
      rw [hico, Finset.sum_map]
      have hcongr : ∀ i ∈ Finset.range (M - D),
          (if embI i ≤ D then (0 : ℝ) else
            ε ^ (embI i) * ((Nat.choose (embI i + d - 1) (embI i) : ℕ) : ℝ)) =
            ε ^ (D + 1 + i) * ((Nat.choose (D + 1 + i + d - 1) (D + 1 + i) : ℕ) : ℝ) := fun i _ => by
        have hemb : embI i = D + 1 + i := rfl
        rw [hemb]
        have hgt : ¬ D + 1 + i ≤ D := by omega
        simp only [hgt, ↓reduceIte]
      rw [Finset.sum_congr rfl hcongr]
      exact sum_le_hasSum _ (fun _ _ => by positivity) htail_sum.hasSum
  exact hle_M.trans (hbi.le.trans ((Finset.sum_le_sum hd_bound).trans (hsum_ite.trans htail_le)))

/-- For every `d : ℕ`, `d! ≤ d^d` (`0! = 1 = 0^0`). -/
theorem factorial_le_pow_self (d : ℕ) : d.factorial ≤ d ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
      calc (d + 1).factorial
          = (d + 1) * d.factorial := Nat.factorial_succ d
        _ ≤ (d + 1) * d ^ d := Nat.mul_le_mul_left (d + 1) ih
        _ ≤ (d + 1) * (d + 1) ^ d := Nat.mul_le_mul_left (d + 1) (Nat.pow_le_pow_left (Nat.le_succ d) d)
        _ = (d + 1) ^ (d + 1) := by rw [pow_succ']

/-- For `t ≥ 0`, `(Real.sqrt t) ^ d = t ^ ((d : ℝ) / 2)`. -/
theorem sqrt_pow_eq_rpow_div_two {t : ℝ} (ht : 0 ≤ t) (d : ℕ) :
    (Real.sqrt t) ^ d = t ^ ((d : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (t ^ (1 / 2 : ℝ)) d, ← Real.rpow_mul ht]
  congr 1
  ring

/-- **`Theorem 5.2` (`theorem_5_2_real_error_cancellation`, `Eq. 5.4`):**
for homogeneous degree-`d` `φ : Assignment n → ℝ` bounded by `M` on `{-1, +1}^n`, `D ≥ 1`, and
`0 < ε < 1`, there is an explicit `p : MvPolynomial (Fin d) ℝ` of degree `≤ 2 * D + d` with
`|φ (sgn x) - ∑_{|S| = d} φ̂(S) p(x|_S)| ≤ (1+ε)^{d/2} (d^d / d!) ε^D C(D+d, D) d M` on `X_ε^n`. -/
theorem theorem_5_2_real_error_cancellation {n d D : ℕ} (hD : 1 ≤ D)
    {φ : Assignment n → ℝ}
    (hhomog : ∀ S : Finset (Fin n), S.card ≠ d → fourierCoeff ℝ φ S = 0)
    {M : ℝ} (hM : ∀ y : Assignment n, |φ y| ≤ M)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ p : MvPolynomial (Fin d) ℝ, p.totalDegree ≤ 2 * D + d ∧
      ∀ x : Fin n → ℝ,
        (∀ j : Fin n, x j ∈ Set.Icc (-Real.sqrt (1 + ε)) (-Real.sqrt (1 - ε)) ∪
          Set.Icc (Real.sqrt (1 - ε)) (Real.sqrt (1 + ε))) →
        |φ (sgnVec x) - ∑ S : Finset (Fin n),
          if hS : S.card = d then fourierCoeff ℝ φ S * p.eval (restrictVec S hS x) else 0| ≤
          (1 + ε) ^ ((d : ℝ) / 2) * ((d : ℝ) ^ d / (d.factorial : ℝ)) *
            ε ^ D * ((Nat.choose (D + d) D : ℕ) : ℝ) * (d : ℝ) * M := by
  classical
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM (fun _ => false))
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨1, by simp, fun x _ => ?_⟩
    have hcoeff0 : φ (sgnVec x) = fourierCoeff ℝ φ ∅ := by
      rw [fourier_expansion φ (sgnVec x)]
      have hcongr : ∀ S : Finset (Fin n),
          fourierCoeff ℝ φ S * fourierChar ℝ S (sgnVec x) =
          if S = ∅ then fourierCoeff ℝ φ ∅ else 0 := fun S => by
        by_cases hS : S = ∅
        · subst hS; simp
        · rw [hhomog S (fun hc => hS (Finset.card_eq_zero.mp hc)), zero_mul]
          exact (ite_eq_right_iff.mpr fun hc => absurd hc hS).symm
      rw [Finset.sum_congr rfl fun S _ => hcongr S, Finset.sum_ite_eq']
      simp
    have hsum1 : (∑ S : Finset (Fin n),
        if hS : S.card = 0 then
          fourierCoeff ℝ φ S * (1 : MvPolynomial (Fin 0) ℝ).eval (restrictVec S hS x)
        else 0) = fourierCoeff ℝ φ ∅ := by
      have hcongr : ∀ S : Finset (Fin n),
          (if hS : S.card = 0 then
            fourierCoeff ℝ φ S * (1 : MvPolynomial (Fin 0) ℝ).eval (restrictVec S hS x)
          else 0) = if S = ∅ then fourierCoeff ℝ φ ∅ else 0 := fun S => by
        by_cases hS : S = ∅
        · subst hS; simp
        · have hne : S.card ≠ 0 := fun hc => hS (Finset.card_eq_zero.mp hc)
          simp [hS, hne]
      rw [Finset.sum_congr rfl fun S _ => hcongr S, Finset.sum_ite_eq']
      simp
    rw [hcoeff0, hsum1, sub_self, abs_zero]
    simp
  · by_cases hεD : ε ≤ (D : ℝ) / ((D + d : ℕ) : ℝ)
    · refine ⟨robustParityTruncPoly d D, robustParityTruncPoly_totalDegree_le d D, fun x hx => ?_⟩
      have hx_sq : ∀ j : Fin n, |x j ^ 2 - 1| ≤ ε := fun j =>
        abs_sq_sub_one_le_of_mem_noiseInterval hε0.le hε1.le (hx j)
      have hx_ne : ∀ j : Fin n, x j ≠ 0 := fun j hxj => by
        have h1 : |x j ^ 2 - 1| = 1 := by simp [hxj]
        linarith [hx_sq j]
      have hx_sq_sub : ∀ {S : Finset (Fin n)} (hS : S.card = d) (i : Fin d),
          |(restrictVec S hS x i) ^ 2 - 1| ≤ ε := fun {S} hS i => by
        dsimp only [restrictVec]
        exact hx_sq (S.orderIsoOfFin hS i).1
      have hx_ne_sub : ∀ {S : Finset (Fin n)} (hS : S.card = d) (i : Fin d),
          restrictVec S hS x i ≠ 0 := fun {S} hS i => by
        dsimp only [restrictVec]
        exact hx_ne (S.orderIsoOfFin hS i).1
      have hchar_tail : ∀ {S : Finset (Fin n)} (hS : S.card = d),
          HasSum (fun v : Fin d → ℕ =>
            if v ∈ tupleDegLe d D then (0 : ℝ)
            else realACoeff d ε v * realAOp hd hε0 v (fourierChar ℝ S) x)
            (fourierChar ℝ S (sgnVec x) -
              (robustParityTruncPoly d D).eval (restrictVec S hS x)) := by
        intro S hS
        let y : Fin d → ℝ := restrictVec S hS x
        have hy0 : ∀ i : Fin d, y i ≠ 0 := hx_ne_sub hS
        have hy2 : ∀ i : Fin d, |y i ^ 2 - 1| < 1 := fun i => (hx_sq_sub hS i).trans_lt hε1
        obtain ⟨_, hprod⟩ := hasSum_maclaurin_parity_prod hy0 hy2
        have htrunc : HasSum (fun v : Fin d → ℕ =>
            if v ∈ tupleDegLe d D then (∏ i, y i) * maclaurinTerm v y else 0)
            ((robustParityTruncPoly d D).eval y) := by
          rw [robustParityTruncPoly_eval, Finset.mul_sum]
          have hs := hasSum_sum (s := tupleDegLe d D) fun a _ =>
            hasSum_ite_eq a ((∏ i, y i) * maclaurinTerm a y)
          refine hs.congr_fun fun v => ?_
          have heq : (∑ a ∈ tupleDegLe d D, if v = a then (∏ i, y i) * maclaurinTerm a y else 0) =
              ∑ a ∈ tupleDegLe d D, if a = v then (∏ i, y i) * maclaurinTerm a y else 0 :=
            Finset.sum_congr rfl fun a _ => by simp [eq_comm]
          rw [heq, Finset.sum_ite_eq' (tupleDegLe d D) v (fun a => (∏ i, y i) * maclaurinTerm a y)]
        have htail_base : HasSum (fun v : Fin d → ℕ =>
            if v ∈ tupleDegLe d D then (0 : ℝ) else (∏ i, y i) * maclaurinTerm v y)
            (realSgn (∏ i, y i) - (robustParityTruncPoly d D).eval y) := by
          refine (hprod.sub htrunc).congr_fun fun v => ?_
          split_ifs <;> ring
        have hperm_has : ∀ σ : Equiv.Perm (Fin d),
            HasSum (fun v : Fin d → ℕ =>
              if v ∈ tupleDegLe d D then (0 : ℝ) else (∏ i, y i) * maclaurinTerm (v ∘ σ) y)
              (realSgn (∏ i, y i) - (robustParityTruncPoly d D).eval y) := by
          intro σ
          let eV : (Fin d → ℕ) ≃ (Fin d → ℕ) :=
            { toFun := fun v => v ∘ σ
              invFun := fun w => w ∘ σ.symm
              left_inv := fun v => funext fun i => by simp
              right_inv := fun w => funext fun i => by simp }
          have hmem : ∀ v : Fin d → ℕ, eV v ∈ tupleDegLe d D ↔ v ∈ tupleDegLe d D := fun v => by
            rw [mem_tupleDegLe, mem_tupleDegLe]
            have hsum_v : (∑ i : Fin d, eV v i) = ∑ i : Fin d, v i :=
              Fintype.sum_equiv σ _ _ (fun _ => rfl)
            rw [hsum_v]
          have hs := (eV.hasSum_iff).mpr htail_base
          refine hs.congr_fun fun v => ?_
          dsimp only [Function.comp_apply]
          rw [if_congr (hmem v) rfl rfl]
          rfl
        have havg := (hasSum_sum (s := (Finset.univ : Finset (Equiv.Perm (Fin d))))
          fun σ _ => hperm_has σ).mul_left (1 / (d.factorial : ℝ))
        have hfac_ne : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.factorial_pos d))
        have hval_eq : (1 / (d.factorial : ℝ)) * ∑ _σ : Equiv.Perm (Fin d),
            (realSgn (∏ i, y i) - (robustParityTruncPoly d D).eval y) =
            fourierChar ℝ S (sgnVec x) - (robustParityTruncPoly d D).eval y := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
          dsimp only [y]
          rw [fourierChar_sgnVec_eq_realSgn_prod hS hx_ne]
          field_simp [hfac_ne]
        rw [hval_eq] at havg
        refine havg.congr_fun fun v => ?_
        by_cases hv : v ∈ tupleDegLe d D
        · simp [hv]
        · simp only [hv, ↓reduceIte]
          dsimp only [y]
          rw [← realAOp_fourierChar hd hε0 v hS x]
      have hS_all : ∀ S : Finset (Fin n),
          HasSum (fun v : Fin d → ℕ =>
            if v ∈ tupleDegLe d D then (0 : ℝ)
            else realACoeff d ε v * (fourierCoeff ℝ φ S * realAOp hd hε0 v (fourierChar ℝ S) x))
            (fourierCoeff ℝ φ S * fourierChar ℝ S (sgnVec x) -
              if hS : S.card = d then
                fourierCoeff ℝ φ S * (robustParityTruncPoly d D).eval (restrictVec S hS x)
              else 0) := by
        intro S
        by_cases hS : S.card = d
        · simp only [hS, ↓reduceDIte]
          have hs := (hchar_tail hS).mul_left (fourierCoeff ℝ φ S)
          rw [mul_sub] at hs
          refine hs.congr_fun fun v => ?_
          split_ifs <;> ring
        · have hc0 : fourierCoeff ℝ φ S = 0 := hhomog S hS
          simp only [hS, ↓reduceDIte, hc0, zero_mul, mul_zero, sub_self, ite_self]
          exact hasSum_zero
      have hphi_tail : HasSum (fun v : Fin d → ℕ =>
          if v ∈ tupleDegLe d D then (0 : ℝ) else realACoeff d ε v * realAOp hd hε0 v φ x)
          (φ (sgnVec x) - ∑ S : Finset (Fin n),
            if hS : S.card = d then
              fourierCoeff ℝ φ S * (robustParityTruncPoly d D).eval (restrictVec S hS x)
            else 0) := by
        have hs := hasSum_sum (s := (Finset.univ : Finset (Finset (Fin n)))) fun S _ => hS_all S
        have hval_sum : (∑ S : Finset (Fin n),
            (fourierCoeff ℝ φ S * fourierChar ℝ S (sgnVec x) -
              if hS : S.card = d then
                fourierCoeff ℝ φ S * (robustParityTruncPoly d D).eval (restrictVec S hS x)
              else 0)) =
            φ (sgnVec x) - ∑ S : Finset (Fin n),
              if hS : S.card = d then
                fourierCoeff ℝ φ S * (robustParityTruncPoly d D).eval (restrictVec S hS x)
              else 0 := by
          rw [Finset.sum_sub_distrib, fourier_expansion φ (sgnVec x)]
        rw [hval_sum] at hs
        refine hs.congr_fun fun v => ?_
        by_cases hv : v ∈ tupleDegLe d D
        · simp [hv]
        · simp only [hv, ↓reduceIte]
          rw [realAOp_linear hd hε0 v φ x, Finset.mul_sum]
      obtain ⟨htail_summ, htail_le⟩ := tsum_tail_geom_le (D := D) hd hε0.le hεD
      let C₀ : ℝ := ((d : ℝ) ^ d / (d.factorial : ℝ)) * (Real.sqrt (1 + ε)) ^ d * M
      have hC₀_nn : 0 ≤ C₀ := by positivity
      have hterm_le : ∀ v : Fin d → ℕ,
          ‖if v ∈ tupleDegLe d D then (0 : ℝ) else realACoeff d ε v * realAOp hd hε0 v φ x‖ ≤
            C₀ * (if v ∈ tupleDegLe d D then (0 : ℝ) else ε ^ (∑ i, v i)) := fun v => by
        rw [Real.norm_eq_abs]
        by_cases hv : v ∈ tupleDegLe d D
        · simp [hv]
        · simp only [hv, ↓reduceIte]
          have h1 : |realACoeff d ε v| ≤
              ((d : ℝ) ^ d / (d.factorial : ℝ)) * (Real.sqrt (1 + ε)) ^ d * ε ^ (∑ i, v i) := by
            dsimp only [realACoeff]
            rw [abs_mul, abs_of_nonneg (by positivity), Finset.abs_prod]
            have hprod_le : (∏ i : Fin d, |maclaurinParityCoeff (v i)|) ≤ 1 := by
              calc ∏ i : Fin d, |maclaurinParityCoeff (v i)|
                  ≤ ∏ _i : Fin d, (1 : ℝ) := by
                    gcongr with i
                    exact abs_maclaurinParityCoeff_le_one (v i)
                _ = 1 := by simp
            calc (((d : ℝ) ^ d / (d.factorial : ℝ)) * (Real.sqrt (1 + ε)) ^ d * ε ^ (∑ i, v i)) *
                  ∏ i : Fin d, |maclaurinParityCoeff (v i)|
                ≤ (((d : ℝ) ^ d / (d.factorial : ℝ)) * (Real.sqrt (1 + ε)) ^ d * ε ^ (∑ i, v i)) *
                    (1 : ℝ) := mul_le_mul_of_nonneg_left hprod_le (by positivity)
              _ = ((d : ℝ) ^ d / (d.factorial : ℝ)) * (Real.sqrt (1 + ε)) ^ d * ε ^ (∑ i, v i) :=
                  mul_one _
          rw [abs_mul]
          calc |realACoeff d ε v| * |realAOp hd hε0 v φ x|
              ≤ (((d : ℝ) ^ d / (d.factorial : ℝ)) * (Real.sqrt (1 + ε)) ^ d * ε ^ (∑ i, v i)) *
                  M :=
                mul_le_mul h1 (realAOp_norm_le hd hε0 v hM hx_sq) (abs_nonneg _) (by positivity)
            _ = C₀ * ε ^ (∑ i, v i) := by dsimp only [C₀]; ring
      have hnorm_summ : Summable (fun v : Fin d → ℕ =>
          ‖if v ∈ tupleDegLe d D then (0 : ℝ) else realACoeff d ε v * realAOp hd hε0 v φ x‖) :=
        (htail_summ.mul_left C₀).of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le
      have htsum_bound : |φ (sgnVec x) - ∑ S : Finset (Fin n),
          if hS : S.card = d then
            fourierCoeff ℝ φ S * (robustParityTruncPoly d D).eval (restrictVec S hS x)
          else 0| ≤ C₀ * (ε ^ (D + 1) * ((Nat.choose (D + d) d : ℕ) : ℝ) * (d : ℝ)) := by
        rw [← hphi_tail.tsum_eq]
        calc |∑' v : Fin d → ℕ,
              (if v ∈ tupleDegLe d D then (0 : ℝ) else realACoeff d ε v * realAOp hd hε0 v φ x)|
            ≤ ∑' v : Fin d → ℕ,
                ‖if v ∈ tupleDegLe d D then (0 : ℝ) else realACoeff d ε v * realAOp hd hε0 v φ x‖ :=
              by simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm_summ
          _ ≤ ∑' v : Fin d → ℕ,
                C₀ * (if v ∈ tupleDegLe d D then (0 : ℝ) else ε ^ (∑ i, v i)) :=
              hnorm_summ.tsum_le_tsum hterm_le (htail_summ.mul_left C₀)
          _ = C₀ * ∑' v : Fin d → ℕ,
                (if v ∈ tupleDegLe d D then (0 : ℝ) else ε ^ (∑ i, v i)) :=
              tsum_mul_left
          _ ≤ C₀ * (ε ^ (D + 1) * ((Nat.choose (D + d) d : ℕ) : ℝ) * (d : ℝ)) :=
              mul_le_mul_of_nonneg_left htail_le hC₀_nn
      have hch_eq : Nat.choose (D + d) d = Nat.choose (D + d) D := by
        have hsym := Nat.choose_symm (Nat.le_add_right D d)
        simpa [Nat.add_sub_cancel_left] using hsym
      have hε_pow : ε ^ (D + 1) ≤ ε ^ D := by
        rw [pow_succ]
        exact mul_le_of_le_one_right (pow_nonneg hε0.le D) hε1.le
      calc |φ (sgnVec x) - ∑ S : Finset (Fin n),
            if hS : S.card = d then
              fourierCoeff ℝ φ S * (robustParityTruncPoly d D).eval (restrictVec S hS x)
            else 0|
          ≤ C₀ * (ε ^ (D + 1) * ((Nat.choose (D + d) d : ℕ) : ℝ) * (d : ℝ)) := htsum_bound
        _ ≤ C₀ * (ε ^ D * ((Nat.choose (D + d) D : ℕ) : ℝ) * (d : ℝ)) := by
            rw [hch_eq]
            gcongr
        _ = (1 + ε) ^ ((d : ℝ) / 2) * ((d : ℝ) ^ d / (d.factorial : ℝ)) *
              ε ^ D * ((Nat.choose (D + d) D : ℕ) : ℝ) * (d : ℝ) * M := by
            dsimp only [C₀]
            rw [sqrt_pow_eq_rpow_div_two (by linarith) d]
            ring
    · refine ⟨0, by simp, fun x _ => ?_⟩
      have hgt : (D : ℝ) / ((D + d : ℕ) : ℝ) < ε := lt_of_not_ge hεD
      have hch_eq : Nat.choose (D + d) d = Nat.choose (D + d) D := by
        have hsym := Nat.choose_symm (Nat.le_add_right D d)
        simpa [Nat.add_sub_cancel_left] using hsym
      have hpow1 : (1 : ℝ) ≤ ε ^ D * ((Nat.choose (D + d) D : ℕ) : ℝ) := by
        rw [← hch_eq]
        calc (1 : ℝ)
            ≤ ((D : ℝ) / ((D + d : ℕ) : ℝ)) ^ D * ((Nat.choose (D + d) d : ℕ) : ℝ) :=
              choose_add_mul_pow_ge_one hD
          _ ≤ ε ^ D * ((Nat.choose (D + d) d : ℕ) : ℝ) := by gcongr
      have hrpow1 : (1 : ℝ) ≤ (1 + ε) ^ ((d : ℝ) / 2) :=
        Real.one_le_rpow (by linarith) (by positivity)
      have hfac_le : (1 : ℝ) ≤ (d : ℝ) ^ d / (d.factorial : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast Nat.factorial_pos d), one_mul]
        exact_mod_cast factorial_le_pow_self d
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hsub0 : |φ (sgnVec x) - ∑ S : Finset (Fin n),
          if hS : S.card = d then
            fourierCoeff ℝ φ S * (0 : MvPolynomial (Fin d) ℝ).eval (restrictVec S hS x)
          else 0| ≤ M := by
        simp [hM (sgnVec x)]
      calc |φ (sgnVec x) - ∑ S : Finset (Fin n),
            if hS : S.card = d then
              fourierCoeff ℝ φ S * (0 : MvPolynomial (Fin d) ℝ).eval (restrictVec S hS x)
            else 0|
          ≤ M := hsub0
        _ = 1 * 1 * 1 * 1 * M := by ring
        _ ≤ (1 + ε) ^ ((d : ℝ) / 2) * ((d : ℝ) ^ d / (d.factorial : ℝ)) *
              (ε ^ D * ((Nat.choose (D + d) D : ℕ) : ℝ)) * (d : ℝ) * M := by gcongr
        _ = (1 + ε) ^ ((d : ℝ) / 2) * ((d : ℝ) ^ d / (d.factorial : ℝ)) *
              ε ^ D * ((Nat.choose (D + d) D : ℕ) : ℝ) * (d : ℝ) * M := by ring

/-! ## Section 3: Non-Homogeneous Cancellation, Chebyshev–Fejér Step, & `Theorems 6.1`, `6.2`, `1.1` -/

/-- Layer-by-layer Fourier identity over `Finset.range (d + 1)` for `HasDegreeLe ℝ d φ`. -/
private theorem sum_homogPart_fourierCoeff_layer {n d : ℕ} {φ : Assignment n → ℝ}
    (hφ : HasDegreeLe ℝ d φ) (x : Assignment n) :
    (∑ i ∈ Finset.range (d + 1),
      ∑ S : Finset (Fin n),
        if S.card = i then fourierCoeff ℝ φ S * fourierChar ℝ S x else 0) = φ x := by
  have hpart : ∀ i ∈ Finset.range (d + 1),
      (∑ S : Finset (Fin n),
        if S.card = i then fourierCoeff ℝ φ S * fourierChar ℝ S x else 0) =
        homogPart φ i x := fun i _ => by
    rw [fourier_expansion (homogPart φ i) x]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [fourierCoeff_homogPart]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hpart]
  exact (sum_homogPart_eq hφ x).symm

/-- **`Theorem 6.1` (`theorem_6_1_boolean_cancellation`, `Eq. 6.1`–`Eq. 6.3`):**
if `φ : Assignment n → ℝ` has degree at most `d` bounded by `M` on `{-1, +1}^n`, and
`δ i : Assignment i → ℝ` is symmetric for each `i ≤ d`, then
`|∑_{i ≤ d} ∑_{|S| = i} φ̂(S) δ_i(x|_S)| ≤ (4 * e)^d * M * ∑_{i ≤ d} ‖(δ_i)^‖₁`. -/
theorem theorem_6_1_boolean_cancellation {n d : ℕ} {φ : Assignment n → ℝ}
    (hφ : HasDegreeLe ℝ d φ) {M : ℝ} (hM : ∀ y : Assignment n, |φ y| ≤ M)
    {δ : (i : ℕ) → Assignment i → ℝ} (hδ : ∀ i ≤ d, IsSymmAssign i (δ i))
    (x : Assignment n) :
    |∑ i ∈ Finset.range (d + 1), ∑ S : Finset (Fin n),
        if hS : S.card = i then fourierCoeff ℝ φ S * δ i (restrictVec S hS x) else 0| ≤
      (4 * Real.exp 1) ^ d * M * ∑ i ∈ Finset.range (d + 1), l1FourierNorm (δ i) := by
  have hM_nn : 0 ≤ M := (abs_nonneg (φ fun _ => false)).trans (hM (fun _ => false))
  have hexp1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  calc |∑ i ∈ Finset.range (d + 1), ∑ S : Finset (Fin n),
        if hS : S.card = i then fourierCoeff ℝ φ S * δ i (restrictVec S hS x) else 0|
      ≤ ∑ i ∈ Finset.range (d + 1), |∑ S : Finset (Fin n),
          if hS : S.card = i then fourierCoeff ℝ φ S * δ i (restrictVec S hS x) else 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (d + 1), (4 * Real.exp 1) ^ d * M * l1FourierNorm (δ i) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hhom : ∀ S : Finset (Fin n), S.card ≠ i → fourierCoeff ℝ (homogPart φ i) S = 0 :=
          fun S hS => by simp [fourierCoeff_homogPart, hS]
        have hbi : (∑ S : Finset (Fin n),
            if hS : S.card = i then fourierCoeff ℝ φ S * δ i (restrictVec S hS x) else 0) =
            ∑ S : Finset (Fin n),
              if hS : S.card = i then
                fourierCoeff ℝ (homogPart φ i) S * δ i (restrictVec S hS x) else 0 := by
          refine Finset.sum_congr rfl fun S _ => ?_
          by_cases hS : S.card = i
          · simp only [hS, ↓reduceDIte, fourierCoeff_homogPart, ↓reduceIte]
          · simp [hS]
        rw [hbi]
        have h51 := theorem_5_1_boolean_error_cancellation (n := n) (d := i) hhom
          (fun y => (theorem_4_2_homogPart_bound hφ hM).2 i y) (hδ i hi_le) x
        have he_i : (i : ℝ) ^ i / (i.factorial : ℝ) ≤ (Real.exp 1) ^ d := by
          calc (i : ℝ) ^ i / (i.factorial : ℝ)
              ≤ Real.exp (i : ℝ) := Real.pow_div_factorial_le_exp (i : ℝ) (Nat.cast_nonneg i) i
            _ = (Real.exp 1) ^ i := by rw [← mul_one (i : ℝ), Real.exp_nat_mul]
            _ ≤ (Real.exp 1) ^ d := pow_le_pow_right₀ hexp1 hi_le
        calc |∑ S : Finset (Fin n), if hS : S.card = i then
                fourierCoeff ℝ (homogPart φ i) S * δ i (restrictVec S hS x) else 0|
            ≤ ((i : ℝ) ^ i / (i.factorial : ℝ)) * ((4 : ℝ) ^ d * M * l1FourierNorm (δ i)) := by
              simpa [mul_assoc] using h51
          _ ≤ (Real.exp 1) ^ d * ((4 : ℝ) ^ d * M * l1FourierNorm (δ i)) := by
              have hl1 := l1FourierNorm_nonneg (δ i)
              gcongr
          _ = (4 * Real.exp 1) ^ d * M * l1FourierNorm (δ i) := by
              rw [mul_pow]; ring
    _ = (4 * Real.exp 1) ^ d * M * ∑ i ∈ Finset.range (d + 1), l1FourierNorm (δ i) := by
        rw [← Finset.mul_sum]

/-- Closed-form triangular identity `m + 2 ∑_{k=1}^{m-1} (m - k) = m * m`. -/
private theorem sum_ico_sub_eq (m : ℕ) :
    m + 2 * ∑ k ∈ Finset.Ico 1 m, (m - k) = m * m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rcases m with _ | m
      · simp
      · have hsplit : Finset.Ico 1 (m + 2) = Finset.Ico 1 (m + 1) ∪ {m + 1} := by
          ext k; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
        have hdisj : Disjoint (Finset.Ico 1 (m + 1)) {m + 1} := by
          rw [Finset.disjoint_singleton_right, Finset.mem_Ico]; omega
        have hsub1 : m + 2 - (m + 1) = 1 := by omega
        rw [hsplit, Finset.sum_union hdisj, Finset.sum_singleton, hsub1]
        have hsum_add : ∑ k ∈ Finset.Ico 1 (m + 1), (m + 2 - k) =
            (∑ k ∈ Finset.Ico 1 (m + 1), (m + 1 - k)) + m := by
          have h1 : ∀ k ∈ Finset.Ico 1 (m + 1), m + 2 - k = (m + 1 - k) + 1 := fun k hk => by
            have := (Finset.mem_Ico.mp hk).2; omega
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const,
            smul_eq_mul, mul_one]
          simp
        calc m + 2 + 2 * (∑ k ∈ Finset.Ico 1 (m + 1), (m + 2 - k) + 1)
            = (m + 1 + 2 * ∑ k ∈ Finset.Ico 1 (m + 1), (m + 1 - k)) + 2 * m + 3 := by
              rw [hsum_add]; ring
          _ = (m + 1) * (m + 1) + 2 * m + 3 := by rw [ih]
          _ = (m + 2) * (m + 2) := by ring

/-- Chebyshev–Fejér kernel polynomial `P_m(y) = m + 2 ∑_{k=1}^{m-1} (m - k) T_k(y)`. -/
noncomputable def fejerPoly (m : ℕ) : Polynomial ℝ :=
  Polynomial.C (m : ℝ) + Polynomial.C 2 *
    ∑ k ∈ Finset.Ico 1 m, Polynomial.C ((m - k : ℕ) : ℝ) * Polynomial.Chebyshev.T ℝ (k : ℤ)

/-- `natDegree` of `fejerPoly m` is at most `m - 1`. -/
theorem fejerPoly_natDegree_le (m : ℕ) : (fejerPoly m).natDegree ≤ m - 1 := by
  dsimp only [fejerPoly]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun k hk => ?_)
  have hk_lt : k < m := (Finset.mem_Ico.mp hk).2
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]
  omega

/-- Exact trigonometric evaluation of the Fejér kernel:
`(fejerPoly m).eval (cos θ) * (1 - cos θ) = 1 - cos (m * θ)` for all `m ≥ 1`. -/
theorem fejerPoly_eval_cos {m : ℕ} (hm : 1 ≤ m) (θ : ℝ) :
    (fejerPoly m).eval (Real.cos θ) * (1 - Real.cos θ) = 1 - Real.cos ((m : ℝ) * θ) := by
  have hcos_sum : ∀ k : ℕ,
      2 * Real.cos ((k : ℝ) * θ) * Real.cos θ =
        Real.cos (((k + 1 : ℕ) : ℝ) * θ) + Real.cos (((k : ℝ) - 1) * θ) := fun k => by
    have h1 := Real.cos_add ((k : ℝ) * θ) θ
    have h2 := Real.cos_sub ((k : ℝ) * θ) θ
    have ha : (k : ℝ) * θ + θ = ((k + 1 : ℕ) : ℝ) * θ := by push_cast; ring
    have hb : (k : ℝ) * θ - θ = ((k : ℝ) - 1) * θ := by ring
    rw [ha] at h1
    rw [hb] at h2
    linarith
  have hdir : ∀ r : ℕ,
      (1 + 2 * ∑ k ∈ Finset.Ico 1 (r + 1), Real.cos ((k : ℝ) * θ)) * (1 - Real.cos θ) =
        Real.cos ((r : ℝ) * θ) - Real.cos (((r + 1 : ℕ) : ℝ) * θ) := by
    intro r
    have hsum_tel : (2 * ∑ k ∈ Finset.Ico 1 (r + 1), Real.cos ((k : ℝ) * θ)) * (1 - Real.cos θ) =
        ∑ k ∈ Finset.range r,
          ((Real.cos (((k + 1 : ℕ) : ℝ) * θ) - Real.cos (((k + 2 : ℕ) : ℝ) * θ)) -
           (Real.cos ((k : ℝ) * θ) - Real.cos (((k + 1 : ℕ) : ℝ) * θ))) := by
      let emb : ℕ ↪ ℕ := ⟨fun k => k + 1, fun _ _ h => by dsimp only at h; omega⟩
      have hico : Finset.Ico 1 (r + 1) = (Finset.range r).map emb := by
        ext k
        simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨k - 1, by omega, by change k - 1 + 1 = k; omega⟩
        · rintro ⟨j, hj, rfl⟩; exact ⟨by change 1 ≤ j + 1; omega, by change j + 1 < r + 1; omega⟩
      rw [hico, Finset.sum_map, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hc := hcos_sum (k + 1)
      have hk1 : (((k + 1 : ℕ) : ℝ) - 1) * θ = (k : ℝ) * θ := by push_cast; ring
      rw [hk1] at hc
      change 2 * Real.cos (((k + 1 : ℕ) : ℝ) * θ) * (1 - Real.cos θ) = _
      linarith [hc]
    have htel := Finset.sum_range_sub
      (fun k : ℕ => Real.cos ((k : ℝ) * θ) - Real.cos (((k + 1 : ℕ) : ℝ) * θ)) r
    have heq0 : (Finset.sum (Finset.range r) fun k =>
        (Real.cos (((k + 1 : ℕ) : ℝ) * θ) - Real.cos (((k + 2 : ℕ) : ℝ) * θ)) -
         (Real.cos ((k : ℝ) * θ) - Real.cos (((k + 1 : ℕ) : ℝ) * θ))) =
        (Real.cos ((r : ℝ) * θ) - Real.cos (((r + 1 : ℕ) : ℝ) * θ)) -
         (Real.cos ((0 : ℕ) * θ) - Real.cos (((0 + 1 : ℕ) : ℝ) * θ)) := by
      simpa [Nat.add_assoc] using htel
    rw [add_mul, one_mul, hsum_tel, heq0]
    simp only [Nat.cast_zero, zero_mul, Real.cos_zero, zero_add, Nat.cast_one, one_mul]
    ring
  have hfejer_eval : ∀ n : ℕ,
      (fejerPoly n).eval (Real.cos θ) =
        (n : ℝ) + 2 * ∑ k ∈ Finset.Ico 1 n, ((n - k : ℕ) : ℝ) * Real.cos ((k : ℝ) * θ) := fun n => by
    dsimp only [fejerPoly]
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_finsetSum,
      Polynomial.Chebyshev.T_real_cos, Int.cast_natCast]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  induction r with
  | zero =>
      rw [hfejer_eval 1]
      simp
  | succ r ih =>
      have ih' := ih (Nat.succ_pos r)
      have hdiff : (fejerPoly (r + 1 + 1)).eval (Real.cos θ) - (fejerPoly (r + 1)).eval (Real.cos θ) =
          1 + 2 * ∑ k ∈ Finset.Ico 1 (r + 1 + 1), Real.cos ((k : ℝ) * θ) := by
        rw [hfejer_eval, hfejer_eval]
        have hsplit : Finset.Ico 1 (r + 1 + 1) =
            Finset.Ico 1 (r + 1) ∪ {r + 1} := by
          ext k; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
        have hdisj : Disjoint (Finset.Ico 1 (r + 1)) {r + 1} := by
          rw [Finset.disjoint_singleton_right, Finset.mem_Ico]; omega
        have hlast : r + 1 + 1 - (r + 1) = 1 := by omega
        rw [hsplit, Finset.sum_union hdisj, Finset.sum_singleton, hlast, Nat.cast_one, one_mul,
          Finset.sum_union hdisj, Finset.sum_singleton]
        have hsub : (∑ k ∈ Finset.Ico 1 (r + 1), ((r + 1 + 1 - k : ℕ) : ℝ) * Real.cos ((k : ℝ) * θ)) -
            (∑ k ∈ Finset.Ico 1 (r + 1), ((r + 1 - k : ℕ) : ℝ) * Real.cos ((k : ℝ) * θ)) =
            ∑ k ∈ Finset.Ico 1 (r + 1), Real.cos ((k : ℝ) * θ) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk_lt : k ≤ r + 1 := (Finset.mem_Ico.mp hk).2.le
          have hcast : ((r + 1 + 1 - k : ℕ) : ℝ) - ((r + 1 - k : ℕ) : ℝ) = 1 := by
            have : r + 1 + 1 - k = (r + 1 - k) + 1 := by omega
            rw [this]
            push_cast
            ring
          calc ((r + 1 + 1 - k : ℕ) : ℝ) * Real.cos ((k : ℝ) * θ) -
                ((r + 1 - k : ℕ) : ℝ) * Real.cos ((k : ℝ) * θ)
              = (((r + 1 + 1 - k : ℕ) : ℝ) - ((r + 1 - k : ℕ) : ℝ)) * Real.cos ((k : ℝ) * θ) := by
                ring
            _ = Real.cos ((k : ℝ) * θ) := by rw [hcast, one_mul]
        push_cast
        linarith [hsub]
      calc (fejerPoly (r + 1 + 1)).eval (Real.cos θ) * (1 - Real.cos θ)
          = (fejerPoly (r + 1)).eval (Real.cos θ) * (1 - Real.cos θ) +
              ((fejerPoly (r + 1 + 1)).eval (Real.cos θ) - (fejerPoly (r + 1)).eval (Real.cos θ)) *
                (1 - Real.cos θ) := by ring
        _ = (1 - Real.cos (((r + 1 : ℕ) : ℝ) * θ)) +
              (Real.cos (((r + 1 : ℕ) : ℝ) * θ) - Real.cos (((r + 2 : ℕ) : ℝ) * θ)) := by
            rw [ih', hdiff, hdir (r + 1)]
        _ = 1 - Real.cos (((r + 1 + 1 : ℕ) : ℝ) * θ) := by
            have : (r + 1 + 1 : ℕ) = r + 2 := rfl
            rw [this]; ring

/-- Squared Fejér–Chebyshev integrand `B_m(u) = (fejerPoly m (1 - u^2 / 2))^2`. -/
noncomputable def fejerStepCore (m : ℕ) : Polynomial ℝ :=
  ((fejerPoly m).comp (Polynomial.C 1 - Polynomial.C (1 / 2 : ℝ) * Polynomial.X ^ 2)) ^ 2

/-- `natDegree` of `fejerStepCore m` is at most `4 * (m - 1)`. -/
theorem fejerStepCore_natDegree_le (m : ℕ) : (fejerStepCore m).natDegree ≤ 4 * (m - 1) := by
  dsimp only [fejerStepCore]
  refine (Polynomial.natDegree_pow_le).trans ?_
  have hq : (Polynomial.C 1 - Polynomial.C (1 / 2 : ℝ) * Polynomial.X ^ 2).natDegree ≤ 2 := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have hcomp := (Polynomial.natDegree_comp_le).trans
    (Nat.mul_le_mul (fejerPoly_natDegree_le m) hq)
  omega

/-- `fejerStepCore m` is even and nonnegative everywhere on `ℝ`. -/
theorem fejerStepCore_even_nonneg (m : ℕ) (u : ℝ) :
    (fejerStepCore m).eval (-u) = (fejerStepCore m).eval u ∧ 0 ≤ (fejerStepCore m).eval u := by
  dsimp only [fejerStepCore]
  refine ⟨?_, by rw [Polynomial.eval_pow]; exact sq_nonneg _⟩
  simp [Polynomial.eval_pow, Polynomial.eval_comp]

/-- Helper connecting `u ∈ (0, 2]` with `θ = 2 * arcsin (u / 2)` (`cos θ = 1 - u^2 / 2`). -/
private theorem cos_two_arcsin_half {u : ℝ} (hu0 : 0 ≤ u) (hu2 : u ≤ 2) :
    Real.sin (Real.arcsin (u / 2)) = u / 2 ∧
      Real.cos (2 * Real.arcsin (u / 2)) = 1 - u ^ 2 / 2 := by
  have hsin : Real.sin (Real.arcsin (u / 2)) = u / 2 := Real.sin_arcsin (by linarith) (by linarith)
  refine ⟨hsin, ?_⟩
  rw [two_mul, Real.cos_add, hsin]
  have hsq : (u / 2) * (u / 2) +
      Real.cos (Real.arcsin (u / 2)) * Real.cos (Real.arcsin (u / 2)) = 1 := by
    simpa [sq, hsin] using Real.sin_sq_add_cos_sq (Real.arcsin (u / 2))
  linarith

/-- Upper bound `fejerStepCore m u ≤ 16 / u^4` for `0 < u ≤ 2` (`1 ≤ m`). -/
theorem fejerStepCore_upper {m : ℕ} (hm : 1 ≤ m) {u : ℝ} (hu0 : 0 < u) (hu2 : u ≤ 2) :
    (fejerStepCore m).eval u ≤ 16 / u ^ 4 := by
  let θ : ℝ := 2 * Real.arcsin (u / 2)
  obtain ⟨_, hcos⟩ := cos_two_arcsin_half hu0.le hu2
  have h1cos : 1 - Real.cos θ = u ^ 2 / 2 := by dsimp only [θ]; rw [hcos]; ring
  have hfejer := fejerPoly_eval_cos hm θ
  rw [h1cos] at hfejer
  have hu2_pos : 0 < u ^ 2 / 2 := by positivity
  have hP_abs : |(fejerPoly m).eval (1 - u ^ 2 / 2)| ≤ 4 / u ^ 2 := by
    have heq : (fejerPoly m).eval (1 - u ^ 2 / 2) = (1 - Real.cos ((m : ℝ) * θ)) / (u ^ 2 / 2) := by
      dsimp only [θ] at hcos hfejer ⊢
      rw [← hcos, ← hfejer]
      field_simp [hu2_pos.ne']
    rw [heq, abs_div, abs_of_pos hu2_pos]
    have hnum : |1 - Real.cos ((m : ℝ) * θ)| ≤ 2 := by
      have h1 := abs_sub (1 : ℝ) (Real.cos ((m : ℝ) * θ))
      have h2 := Real.abs_cos_le_one ((m : ℝ) * θ)
      rw [abs_one] at h1
      linarith
    calc |1 - Real.cos ((m : ℝ) * θ)| / (u ^ 2 / 2)
        ≤ 2 / (u ^ 2 / 2) := div_le_div_of_nonneg_right hnum hu2_pos.le
      _ = 4 / u ^ 2 := by field_simp [hu0.ne']; norm_num
  dsimp only [fejerStepCore]
  simp only [Polynomial.eval_pow, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_mul, Polynomial.eval_X]
  have hsub_eq : 1 - 1 / 2 * u ^ 2 = 1 - u ^ 2 / 2 := by ring
  rw [hsub_eq, ← sq_abs]
  calc |(fejerPoly m).eval (1 - u ^ 2 / 2)| ^ 2
      ≤ (4 / u ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hP_abs 2
    _ = 16 / u ^ 4 := by ring

/-- Lower bound `fejerStepCore m u ≥ 16 * m^4 / π^4` for `0 ≤ u ≤ 2 / m` (`2 ≤ m`). -/
theorem fejerStepCore_lower {m : ℕ} (hm : 2 ≤ m) {u : ℝ}
    (hu0 : 0 ≤ u) (hum : u ≤ 2 / (m : ℝ)) :
    16 * (m : ℝ) ^ 4 / Real.pi ^ 4 ≤ (fejerStepCore m).eval u := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  rcases eq_or_lt_of_le hu0 with rfl | hu_pos
  · have hfejer0 : (fejerPoly m).eval 1 = (m : ℝ) ^ 2 := by
      dsimp only [fejerPoly]
      simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_finsetSum]
      have hcos0 : ∀ k ∈ Finset.Ico 1 m,
          ((m - k : ℕ) : ℝ) * (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval 1 = ((m - k : ℕ) : ℝ) := by
        intro k _
        have hc : (1 : ℝ) = Real.cos 0 := Real.cos_zero.symm
        rw [hc, Polynomial.Chebyshev.T_real_cos]
        simp
      rw [Finset.sum_congr rfl hcos0]
      have hnat : ((m + 2 * ∑ k ∈ Finset.Ico 1 m, (m - k) : ℕ) : ℝ) = ((m * m : ℕ) : ℝ) := by
        exact_mod_cast sum_ico_sub_eq m
      push_cast at hnat
      linarith [hnat]
    have hcore0 : (fejerStepCore m).eval 0 = (m : ℝ) ^ 4 := by
      dsimp only [fejerStepCore]
      simp only [Polynomial.eval_pow, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_C,
        Polynomial.eval_mul, Polynomial.eval_X, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, sub_zero]
      rw [hfejer0]
      ring
    rw [hcore0]
    have hpi2 : (16 : ℝ) ≤ Real.pi ^ 4 := by
      have hpi : (2 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
      have hsq : (4 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
      nlinarith
    rw [div_le_iff₀ (pow_pos Real.pi_pos 4)]
    calc 16 * (m : ℝ) ^ 4
        ≤ Real.pi ^ 4 * (m : ℝ) ^ 4 := mul_le_mul_of_nonneg_right hpi2 (by positivity)
      _ = (m : ℝ) ^ 4 * Real.pi ^ 4 := mul_comm _ _
  · have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hu2 : u ≤ 2 := by
      calc u ≤ 2 / (m : ℝ) := hum
        _ ≤ 2 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm2
        _ = 1 := by norm_num
        _ ≤ 2 := by norm_num
    let α : ℝ := Real.arcsin (u / 2)
    let θ : ℝ := 2 * α
    obtain ⟨hsin, hcos⟩ := cos_two_arcsin_half hu_pos.le hu2
    have hα0 : 0 ≤ α := Real.arcsin_nonneg.mpr (by linarith)
    have hαpi : α ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
    have hα_ge : u / 2 ≤ α := hsin ▸ Real.sin_le hα0
    have hmul_sin : (2 / Real.pi) * α ≤ u / 2 := by
      have hms := Real.mul_le_sin hα0 hαpi
      rwa [hsin] at hms
    have hmα0 : 0 ≤ (m : ℝ) * α := mul_nonneg hm_pos.le hα0
    have hmαpi : (m : ℝ) * α ≤ Real.pi / 2 := by
      have h2pi : (2 / Real.pi) * α ≤ 1 / (m : ℝ) := by
        calc (2 / Real.pi) * α ≤ u / 2 := hmul_sin
          _ ≤ (2 / (m : ℝ)) / 2 := by linarith
          _ = 1 / (m : ℝ) := by ring
      have hpi_pos := Real.pi_pos
      calc (m : ℝ) * α = (m : ℝ) * ((Real.pi / 2) * ((2 / Real.pi) * α)) := by
            field_simp [hpi_pos.ne']
        _ ≤ (m : ℝ) * ((Real.pi / 2) * (1 / (m : ℝ))) := by gcongr
        _ = Real.pi / 2 := by field_simp [hm_pos.ne']
    have hsin_m : (m : ℝ) * u / Real.pi ≤ Real.sin ((m : ℝ) * α) := by
      calc (m : ℝ) * u / Real.pi
          = (2 / Real.pi) * ((m : ℝ) * (u / 2)) := by ring
        _ ≤ (2 / Real.pi) * ((m : ℝ) * α) := by gcongr
        _ ≤ Real.sin ((m : ℝ) * α) := Real.mul_le_sin hmα0 hmαpi
    have hsin_sq : ((m : ℝ) * u / Real.pi) ^ 2 ≤ (Real.sin ((m : ℝ) * α)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsin_m 2
    have hcos_m : 1 - Real.cos ((m : ℝ) * θ) = 2 * (Real.sin ((m : ℝ) * α)) ^ 2 := by
      dsimp only [θ]
      rw [show (m : ℝ) * (2 * α) = ((m : ℝ) * α) + ((m : ℝ) * α) by ring, Real.cos_add]
      linarith [Real.sin_sq_add_cos_sq ((m : ℝ) * α)]
    have h1cos : 1 - Real.cos θ = u ^ 2 / 2 := by dsimp only [θ, α]; rw [hcos]; ring
    have hfejer := fejerPoly_eval_cos (by omega : 1 ≤ m) θ
    rw [h1cos] at hfejer
    have hu2_pos : 0 < u ^ 2 / 2 := by positivity
    have hP_lo : 4 * (m : ℝ) ^ 2 / Real.pi ^ 2 ≤ (fejerPoly m).eval (1 - u ^ 2 / 2) := by
      have heq : (fejerPoly m).eval (1 - u ^ 2 / 2) =
          (2 * (Real.sin ((m : ℝ) * α)) ^ 2) / (u ^ 2 / 2) := by
        dsimp only [θ, α] at hcos hfejer hcos_m ⊢
        rw [← hcos, ← hcos_m, ← hfejer]
        field_simp [hu2_pos.ne']
      rw [heq]
      calc 4 * (m : ℝ) ^ 2 / Real.pi ^ 2
          = (2 * ((m : ℝ) * u / Real.pi) ^ 2) / (u ^ 2 / 2) := by
            field_simp [hu_pos.ne', Real.pi_pos.ne']; norm_num
        _ ≤ (2 * (Real.sin ((m : ℝ) * α)) ^ 2) / (u ^ 2 / 2) := by gcongr
    dsimp only [fejerStepCore]
    simp only [Polynomial.eval_pow, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_X]
    have hsub_eq : 1 - 1 / 2 * u ^ 2 = 1 - u ^ 2 / 2 := by ring
    rw [hsub_eq]
    calc 16 * (m : ℝ) ^ 4 / Real.pi ^ 4
        = (4 * (m : ℝ) ^ 2 / Real.pi ^ 2) ^ 2 := by ring
      _ ≤ ((fejerPoly m).eval (1 - u ^ 2 / 2)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hP_lo 2

/-- Formal polynomial antiderivative `∫ p(t) dt` with constant term `0`. -/
noncomputable def formalIntegral (p : Polynomial ℝ) : Polynomial ℝ :=
  p.sum fun k a => Polynomial.C (a / ((k : ℝ) + 1)) * Polynomial.X ^ (k + 1)

/-- Degree of `formalIntegral p` is at most `p.natDegree + 1`. -/
theorem formalIntegral_natDegree_le (p : Polynomial ℝ) :
    (formalIntegral p).natDegree ≤ p.natDegree + 1 := by
  dsimp only [formalIntegral]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun k hk => ?_)
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
    (Nat.add_le_add_right (Polynomial.le_natDegree_of_mem_supp k hk) 1)

/-- `formalIntegral p` vanishes at `0`. -/
theorem formalIntegral_eval_zero (p : Polynomial ℝ) : (formalIntegral p).eval 0 = 0 := by
  dsimp only [formalIntegral]
  rw [Polynomial.sum_def, Polynomial.eval_finsetSum]
  exact Finset.sum_eq_zero fun _ _ => by simp

/-- Derivative of `formalIntegral p` equals `p`. -/
theorem formalIntegral_derivative (p : Polynomial ℝ) : (formalIntegral p).derivative = p := by
  dsimp only [formalIntegral]
  rw [Polynomial.sum_def, Polynomial.derivative_sum]
  have hcongr : ∀ k ∈ p.support,
      (Polynomial.C (p.coeff k / ((k : ℝ) + 1)) * Polynomial.X ^ (k + 1)).derivative =
        Polynomial.C (p.coeff k) * Polynomial.X ^ k := fun k _ => by
    rw [Polynomial.derivative_C_mul_X_pow]
    congr 1
    congr 1
    push_cast
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hk]
  rw [Finset.sum_congr rfl hcongr]
  exact Polynomial.sum_C_mul_X_pow_eq p

/-- If `p` is even, then `formalIntegral p` is odd. -/
theorem formalIntegral_odd_of_even {p : Polynomial ℝ} (heven : ∀ t : ℝ, p.eval (-t) = p.eval t)
    (t : ℝ) : (formalIntegral p).eval (-t) = -(formalIntegral p).eval t := by
  let g : ℝ → ℝ := fun s => (formalIntegral p).eval s + (formalIntegral p).eval (-s)
  have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := fun s => by
    have h1 := (formalIntegral p).hasDerivAt s
    have h2 := ((formalIntegral p).hasDerivAt (-s)).comp s (hasDerivAt_neg s)
    rw [formalIntegral_derivative] at h1 h2
    exact (h1.add h2).congr_deriv (by linarith [heven s])
  have hg_mono : Monotone g := monotone_of_hasDerivAt_nonneg hg_deriv (fun _ => le_rfl)
  have hg_anti : Monotone (fun s => -g s) :=
    monotone_of_hasDerivAt_nonneg (fun s => (hg_deriv s).neg) (fun _ => by norm_num)
  have hg0 : g 0 = 0 := by
    dsimp only [g]
    simp [formalIntegral_eval_zero]
  have hgt : g t = 0 := by
    rcases le_total 0 t with ht | ht
    · exact le_antisymm (by linarith [hg_anti ht, hg0]) (by linarith [hg_mono ht, hg0])
    · exact le_antisymm (by linarith [hg_mono ht, hg0]) (by linarith [hg_anti ht, hg0])
  dsimp only [g] at hgt
  linarith

/-- Unnormalized odd Fejér–Chebyshev step polynomial `F_m := formalIntegral (fejerStepCore m)`. -/
noncomputable def fejerStepIntegral (m : ℕ) : Polynomial ℝ :=
  formalIntegral (fejerStepCore m)

/-- Monotonicity and `[0, 2/m]` / `[δ₀, 1]` quantitative bounds on `fejerStepIntegral m`. -/
theorem fejerStepIntegral_bounds {m : ℕ} (hm : 2 ≤ m) {δ₀ : ℝ} (hδ0 : 0 < δ₀) (hδ1 : δ₀ ≤ 1) :
    Monotone (fun u => (fejerStepIntegral m).eval u) ∧
      32 * (m : ℝ) ^ 3 / Real.pi ^ 4 ≤ (fejerStepIntegral m).eval (2 / (m : ℝ)) ∧
      (fejerStepIntegral m).eval (2 / (m : ℝ)) ≤ (fejerStepIntegral m).eval 1 ∧
      (fejerStepIntegral m).eval 1 - (fejerStepIntegral m).eval δ₀ ≤ 16 / (3 * δ₀ ^ 3) := by
  have hmono : Monotone (fun u => (fejerStepIntegral m).eval u) := by
    refine monotone_of_hasDerivAt_nonneg (f' := fun u => (fejerStepCore m).eval u)
      (fun u => ?_) (fun u => ?_)
    · simpa [fejerStepIntegral, formalIntegral_derivative] using (fejerStepIntegral m).hasDerivAt u
    · exact (fejerStepCore_even_nonneg m u).2
  have h2m_le1 : 2 / (m : ℝ) ≤ 1 := by
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    rw [div_le_one (by positivity)]
    exact hm2
  have hF0 : (fejerStepIntegral m).eval 0 = 0 := formalIntegral_eval_zero _
  have hF_cont : Continuous (fun u => (fejerStepIntegral m).eval u) :=
    continuous_iff_continuousAt.mpr fun u => ((fejerStepIntegral m).hasDerivAt u).continuousAt
  have hlo : 32 * (m : ℝ) ^ 3 / Real.pi ^ 4 ≤ (fejerStepIntegral m).eval (2 / (m : ℝ)) := by
    let c : ℝ := 16 * (m : ℝ) ^ 4 / Real.pi ^ 4
    let g : ℝ → ℝ := fun u => (fejerStepIntegral m).eval u - c * u
    have hg_mono : MonotoneOn g (Set.Icc 0 (2 / (m : ℝ))) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun u => (fejerStepCore m).eval u - c)
        (convex_Icc _ _) ?_ ?_ ?_
      · exact (hF_cont.sub (continuous_const.mul continuous_id)).continuousOn
      · intro u _
        have h1 := ((fejerStepIntegral m).hasDerivAt u).sub ((hasDerivAt_id u).const_mul c)
        rw [fejerStepIntegral, formalIntegral_derivative, mul_one] at h1
        exact h1.hasDerivWithinAt
      · intro u hu
        have hu_mem : u ∈ Set.Icc 0 (2 / (m : ℝ)) := interior_subset hu
        have hlo_u := fejerStepCore_lower hm hu_mem.1 hu_mem.2
        linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have h0_mem : (0 : ℝ) ∈ Set.Icc 0 (2 / (m : ℝ)) := ⟨le_rfl, by positivity⟩
    have h2_mem : (2 / (m : ℝ)) ∈ Set.Icc 0 (2 / (m : ℝ)) := ⟨by positivity, le_rfl⟩
    have hg_le := hg_mono h0_mem h2_mem (by positivity)
    dsimp only [g, c] at hg_le
    rw [hF0, mul_zero, sub_zero] at hg_le
    have hEq : 16 * (m : ℝ) ^ 4 / Real.pi ^ 4 * (2 / (m : ℝ)) = 32 * (m : ℝ) ^ 3 / Real.pi ^ 4 := by
      field_simp [hm_pos.ne']; norm_num
    linarith [hEq]
  have hmid : (fejerStepIntegral m).eval (2 / (m : ℝ)) ≤ (fejerStepIntegral m).eval 1 :=
    hmono h2m_le1
  have htail : (fejerStepIntegral m).eval 1 - (fejerStepIntegral m).eval δ₀ ≤ 16 / (3 * δ₀ ^ 3) := by
    let h : ℝ → ℝ := fun u => -((fejerStepIntegral m).eval u + (16 / 3 : ℝ) * (u ^ 3)⁻¹)
    have hh_cont : ContinuousOn h (Set.Icc δ₀ 1) := by
      refine ContinuousOn.neg (hF_cont.continuousOn.add ?_)
      refine continuousOn_const.mul ((continuousOn_pow 3).inv₀ fun u hu => ?_)
      exact pow_ne_zero 3 (lt_of_lt_of_le hδ0 hu.1).ne'
    have hh_deriv : ∀ u ∈ interior (Set.Icc δ₀ 1),
        HasDerivWithinAt h (-((fejerStepCore m).eval u - 16 / u ^ 4)) (interior (Set.Icc δ₀ 1)) u := by
      intro u hu
      have hu_mem : u ∈ Set.Icc δ₀ 1 := interior_subset hu
      have hu_pos : 0 < u := lt_of_lt_of_le hδ0 hu_mem.1
      have hF : HasDerivAt (fun s => (fejerStepIntegral m).eval s) ((fejerStepCore m).eval u) u := by
        simpa [fejerStepIntegral, formalIntegral_derivative] using (fejerStepIntegral m).hasDerivAt u
      have hinv : HasDerivAt (fun s => (16 / 3 : ℝ) * (s ^ 3)⁻¹) (-16 / u ^ 4) u := by
        have hp := (hasDerivAt_pow 3 u).inv (pow_ne_zero 3 hu_pos.ne')
        have hc := hp.const_mul (16 / 3 : ℝ)
        convert hc using 1
        field_simp [hu_pos.ne']
        ring
      have htot := (hF.add hinv).neg
      convert htot.hasDerivWithinAt using 1
      ring
    have hh_mono : MonotoneOn h (Set.Icc δ₀ 1) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hh_cont hh_deriv fun u hu => ?_
      have hu_mem : u ∈ Set.Icc δ₀ 1 := interior_subset hu
      have hu_pos : 0 < u := lt_of_lt_of_le hδ0 hu_mem.1
      have hu2 : u ≤ 2 := hu_mem.2.trans (by norm_num)
      linarith [fejerStepCore_upper (by omega : 1 ≤ m) hu_pos hu2]
    have hle := hh_mono ⟨le_rfl, hδ1⟩ ⟨hδ1, le_rfl⟩ hδ1
    dsimp only [h] at hle
    have hpos3 : 0 ≤ (16 / 3 : ℝ) * ((1 : ℝ) ^ 3)⁻¹ := by norm_num
    have hinv_eq : (16 / 3 : ℝ) * (δ₀ ^ 3)⁻¹ = 16 / (3 * δ₀ ^ 3) := by ring
    linarith [hpos3, hinv_eq]
  exact ⟨hmono, hlo, hmid, htail⟩

/-- Fejér–Chebyshev order parameter `m(ε) := max 2 ⌈6 (1 + ε) / (1 - ε)⌉`. -/
noncomputable def stepCompressParam (ε : ℝ) : ℕ :=
  max 2 (Nat.ceil (6 * (1 + ε) / (1 - ε)))

/-- Explicit odd univariate compression polynomial `r_ε` of degree `≤ 52 / (1 - ε)` sending
`[-1 - ε, -1 + ε] ∪ [1 - ε, 1 + ε]` into `[-1, -9/10] ∪ [9/10, 1]`. -/
noncomputable def stepCompressPoly (ε : ℝ) : Polynomial ℝ :=
  let m := stepCompressParam ε
  Polynomial.C (1 / (fejerStepIntegral m).eval 1) *
    (fejerStepIntegral m).comp (Polynomial.C (1 / (1 + ε)) * Polynomial.X)

/-- Degree bound `(stepCompressPoly ε).natDegree ≤ 52 / (1 - ε)` for `0 < ε < 1`. -/
theorem stepCompressPoly_natDegree_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ((stepCompressPoly ε).natDegree : ℝ) ≤ 52 / (1 - ε) := by
  let m := stepCompressParam ε
  have hm_deg : (stepCompressPoly ε).natDegree ≤ 4 * m := by
    dsimp only [stepCompressPoly]
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_comp_le).trans ?_
    have hlin : (Polynomial.C (1 / (1 + ε)) * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    have hI : (fejerStepIntegral m).natDegree ≤ 4 * m := by
      dsimp only [fejerStepIntegral]
      refine (formalIntegral_natDegree_le _).trans ?_
      have hcore := fejerStepCore_natDegree_le m
      have hm2 : 2 ≤ m := le_max_left 2 _
      omega
    calc (fejerStepIntegral m).natDegree * (Polynomial.C (1 / (1 + ε)) * Polynomial.X).natDegree
        ≤ (4 * m) * 1 := Nat.mul_le_mul hI hlin
      _ = 4 * m := mul_one _
  have h1e : 0 < 1 - ε := by linarith
  have hinv : 1 ≤ 1 / (1 - ε) := by rw [le_div_iff₀ h1e, one_mul]; linarith
  have hm_real : (m : ℝ) ≤ 13 / (1 - ε) := by
    dsimp only [m, stepCompressParam]
    rw [Nat.cast_max]
    refine max_le (by
      calc (2 : ℝ) ≤ 13 * 1 := by norm_num
        _ ≤ 13 * (1 / (1 - ε)) := by gcongr
        _ = 13 / (1 - ε) := by ring) ?_
    have hnn : 0 ≤ 6 * (1 + ε) / (1 - ε) := by positivity
    have hceil := (Nat.ceil_lt_add_one hnn).le
    have hbound : 6 * (1 + ε) / (1 - ε) + 1 ≤ 13 / (1 - ε) := by
      have h2 : 6 * (1 + ε) ≤ 12 := by linarith
      calc 6 * (1 + ε) / (1 - ε) + 1
          ≤ 12 / (1 - ε) + 1 := by gcongr
        _ ≤ 12 / (1 - ε) + 1 / (1 - ε) := by linarith [hinv]
        _ = 13 / (1 - ε) := by ring
    exact hceil.trans hbound
  calc ((stepCompressPoly ε).natDegree : ℝ)
      ≤ 4 * (m : ℝ) := by exact_mod_cast hm_deg
    _ ≤ 4 * (13 / (1 - ε)) := by gcongr
    _ = 52 / (1 - ε) := by ring

/-- `stepCompressPoly ε` is odd and maps `[-1-ε, -1+ε] ∪ [1-ε, 1+ε]` into `[-1, -9/10] ∪ [9/10, 1]`. -/
theorem stepCompressPoly_maps {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 - ε) (-1 + ε) ∪ Set.Icc (1 - ε) (1 + ε)) :
    (stepCompressPoly ε).eval x ∈ Set.Icc (-1 : ℝ) (-9 / 10) ∪ Set.Icc (9 / 10 : ℝ) 1 ∧
      boolPM ℝ (decide (0 ≤ (stepCompressPoly ε).eval x)) = boolPM ℝ (decide (0 ≤ x)) := by
  let m := stepCompressParam ε
  have hm : 2 ≤ m := le_max_left 2 _
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have h1p : 0 < 1 + ε := by linarith
  have h1m : 0 < 1 - ε := by linarith
  let δ₀ : ℝ := (1 - ε) / (1 + ε)
  have hδ0 : 0 < δ₀ := div_pos h1m h1p
  have hδ1 : δ₀ ≤ 1 := by rw [div_le_one h1p]; linarith
  obtain ⟨hmono, hlo, hmid, htail⟩ := fejerStepIntegral_bounds hm hδ0 hδ1
  have hF1_pos : 0 < (fejerStepIntegral m).eval 1 := by
    have hnum : 0 < 32 * (m : ℝ) ^ 3 / Real.pi ^ 4 := by positivity
    exact hnum.trans_le (hlo.trans hmid)
  have hF_odd : ∀ t : ℝ, (fejerStepIntegral m).eval (-t) = -(fejerStepIntegral m).eval t :=
    formalIntegral_odd_of_even (fun t => (fejerStepCore_even_nonneg m t).1)
  have hmδ : 6 ≤ (m : ℝ) * δ₀ := by
    have hceil : 6 * (1 + ε) / (1 - ε) ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 2 (Nat.ceil (6 * (1 + ε) / (1 - ε)))))
    calc (6 : ℝ) = (6 * (1 + ε) / (1 - ε)) * δ₀ := by
          dsimp only [δ₀]; field_simp [h1m.ne', h1p.ne']
      _ ≤ (m : ℝ) * δ₀ := by gcongr
  have hratio : ((fejerStepIntegral m).eval 1 - (fejerStepIntegral m).eval δ₀) /
      (fejerStepIntegral m).eval 1 < (1 / 10 : ℝ) := by
    have hden_lo : 32 * (m : ℝ) ^ 3 / Real.pi ^ 4 ≤ (fejerStepIntegral m).eval 1 := hlo.trans hmid
    have hpi4 : Real.pi ^ 4 < (3.15 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ Real.pi_lt_d2 Real.pi_pos.le (by norm_num : 4 ≠ 0)
    have hnum_calc : (16 / (3 * δ₀ ^ 3)) / (32 * (m : ℝ) ^ 3 / Real.pi ^ 4) =
        Real.pi ^ 4 / (6 * ((m : ℝ) * δ₀) ^ 3) := by
      field_simp [hδ0.ne', hm_pos.ne', Real.pi_pos.ne']
      ring
    have hm3 : (216 : ℝ) ≤ ((m : ℝ) * δ₀) ^ 3 := by
      calc (216 : ℝ) = 6 ^ 3 := by norm_num
        _ ≤ ((m : ℝ) * δ₀) ^ 3 := pow_le_pow_left₀ (by norm_num) hmδ 3
    have hnum_lt : Real.pi ^ 4 / (6 * ((m : ℝ) * δ₀) ^ 3) < (1 / 10 : ℝ) := by
      calc Real.pi ^ 4 / (6 * ((m : ℝ) * δ₀) ^ 3)
          < (3.15 : ℝ) ^ 4 / (6 * 216) := by
            have hdiv1 : Real.pi ^ 4 / (6 * ((m : ℝ) * δ₀) ^ 3) <
                (3.15 : ℝ) ^ 4 / (6 * ((m : ℝ) * δ₀) ^ 3) :=
              div_lt_div_of_pos_right hpi4 (by positivity)
            have hdiv2 : (3.15 : ℝ) ^ 4 / (6 * ((m : ℝ) * δ₀) ^ 3) ≤
                (3.15 : ℝ) ^ 4 / (6 * 216) := by gcongr
            exact hdiv1.trans_le hdiv2
        _ < (1 / 10 : ℝ) := by norm_num
    calc ((fejerStepIntegral m).eval 1 - (fejerStepIntegral m).eval δ₀) /
          (fejerStepIntegral m).eval 1
        ≤ (16 / (3 * δ₀ ^ 3)) / (32 * (m : ℝ) ^ 3 / Real.pi ^ 4) :=
          div_le_div₀ (by positivity) htail (by positivity) hden_lo
      _ = Real.pi ^ 4 / (6 * ((m : ℝ) * δ₀) ^ 3) := hnum_calc
      _ < 1 / 10 := hnum_lt
  have hFδ_lo : (9 / 10 : ℝ) * (fejerStepIntegral m).eval 1 ≤ (fejerStepIntegral m).eval δ₀ := by
    rw [div_lt_iff₀ hF1_pos] at hratio
    linarith
  have heval_pos : ∀ {y : ℝ}, y ∈ Set.Icc (1 - ε) (1 + ε) →
      (stepCompressPoly ε).eval y ∈ Set.Icc (9 / 10 : ℝ) 1 := by
    intro y hy
    have hu_lo : δ₀ ≤ y / (1 + ε) := by
      dsimp only [δ₀]; exact div_le_div_of_nonneg_right hy.1 h1p.le
    have hu_hi : y / (1 + ε) ≤ 1 := by rw [div_le_one h1p]; exact hy.2
    have hF_lo : (9 / 10 : ℝ) * (fejerStepIntegral m).eval 1 ≤
        (fejerStepIntegral m).eval (y / (1 + ε)) := hFδ_lo.trans (hmono hu_lo)
    have hF_hi : (fejerStepIntegral m).eval (y / (1 + ε)) ≤ (fejerStepIntegral m).eval 1 :=
      hmono hu_hi
    dsimp only [stepCompressPoly]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X]
    have hy_eq : 1 / (1 + ε) * y = y / (1 + ε) := by ring
    rw [hy_eq]
    constructor
    · rw [one_div, inv_mul_eq_div, le_div_iff₀ hF1_pos]
      exact hF_lo
    · rw [one_div, inv_mul_eq_div, div_le_one hF1_pos]
      exact hF_hi
  have heval_odd : ∀ y : ℝ, (stepCompressPoly ε).eval (-y) = -(stepCompressPoly ε).eval y := by
    intro y
    dsimp only [stepCompressPoly]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X]
    rw [show 1 / (1 + ε) * (-y) = -(1 / (1 + ε) * y) by ring]
    change 1 / (fejerStepIntegral m).eval 1 * (fejerStepIntegral m).eval (-(1 / (1 + ε) * y)) = _
    rw [hF_odd]
    ring
  rcases hx with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
  · have hneg : -x ∈ Set.Icc (1 - ε) (1 + ε) := ⟨by linarith, by linarith⟩
    have hpos := heval_pos hneg
    have hval : (stepCompressPoly ε).eval x = -(stepCompressPoly ε).eval (-x) := by
      have := heval_odd (-x); simp at this; exact this
    rw [hval]
    have hmem : -(stepCompressPoly ε).eval (-x) ∈ Set.Icc (-1 : ℝ) (-9 / 10) :=
      ⟨by linarith [hpos.2], by linarith [hpos.1]⟩
    have hneg_r : -(stepCompressPoly ε).eval (-x) < 0 := by linarith [hpos.1]
    have hx_neg : x < 0 := by linarith
    refine ⟨Or.inl hmem, by simp [not_le.mpr hneg_r, not_le.mpr hx_neg]⟩
  · have hpos := heval_pos ⟨hlo, hhi⟩
    have hr_nn : 0 ≤ (stepCompressPoly ε).eval x := by linarith [hpos.1]
    have hx_nn : 0 ≤ x := by linarith
    refine ⟨Or.inr hpos, by simp [hr_nn, hx_nn]⟩

/-- Embeds a univariate polynomial `r` into `MvPolynomial (Fin n) ℝ` at coordinate `j`. -/
noncomputable def polyAt {n : ℕ} (r : Polynomial ℝ) (j : Fin n) : MvPolynomial (Fin n) ℝ :=
  Polynomial.aeval (MvPolynomial.X j) r

/-- Evaluation of `polyAt r j` at `x` equals `r.eval (x j)`. -/
theorem eval_polyAt {n : ℕ} (r : Polynomial ℝ) (j : Fin n) (x : Fin n → ℝ) :
    (polyAt r j).eval x = r.eval (x j) := by
  dsimp only [polyAt]
  induction r using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a h =>
      simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        MvPolynomial.algebraMap_eq, MvPolynomial.eval_C, MvPolynomial.eval_X,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

/-- Total degree of `polyAt r j` is at most `r.natDegree`. -/
theorem totalDegree_polyAt_le {n : ℕ} (r : Polynomial ℝ) (j : Fin n) :
    (polyAt r j).totalDegree ≤ r.natDegree := by
  dsimp only [polyAt]
  conv_lhs => rw [← Polynomial.sum_C_mul_X_pow_eq r, Polynomial.sum]
  simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    MvPolynomial.algebraMap_eq]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_pow _ _).trans ?_
  have hX : (MvPolynomial.X j : MvPolynomial (Fin n) ℝ).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_X (R := ℝ) j).le
  calc k * (MvPolynomial.X j : MvPolynomial (Fin n) ℝ).totalDegree
      ≤ k * 1 := Nat.mul_le_mul_left k hX
    _ = k := mul_one k
    _ ≤ r.natDegree := Polynomial.le_natDegree_of_mem_supp k hk

/-- Composing `MvPolynomial.bind₁ f φ` evaluates at `x` as `φ.eval (fun i => (f i).eval x)`. -/
theorem eval_bind₁ {σ τ R : Type*} [CommSemiring R] (f : σ → MvPolynomial τ R)
    (φ : MvPolynomial σ R) (x : τ → R) :
    (MvPolynomial.bind₁ f φ).eval x = φ.eval fun i => (f i).eval x := by
  induction φ using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, MvPolynomial.bind₁_X_right, hp]

/-- Total degree of `MvPolynomial.bind₁ f φ` is at most `φ.totalDegree * d` when every `f i`
has degree at most `d`. -/
theorem totalDegree_bind₁_le {σ τ R : Type*} [CommSemiring R] (f : σ → MvPolynomial τ R)
    (φ : MvPolynomial σ R) {d : ℕ} (hf : ∀ i, (f i).totalDegree ≤ d) :
    (MvPolynomial.bind₁ f φ).totalDegree ≤ φ.totalDegree * d := by
  conv_lhs => rw [MvPolynomial.as_sum φ]
  rw [map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [MvPolynomial.monomial_eq, map_mul, map_finsuppProd]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.bind₁_C_right, MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ m.support, (MvPolynomial.bind₁ f (MvPolynomial.X i ^ m i)).totalDegree
      ≤ ∑ i ∈ m.support, m i * d := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [map_pow, MvPolynomial.bind₁_X_right]
        exact (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hf i))
    _ = (∑ i ∈ m.support, m i) * d := by rw [← Finset.sum_mul]
    _ ≤ φ.totalDegree * d := by
        gcongr
        exact MvPolynomial.le_totalDegree hm

/-- Evaluating `Polynomial.aeval p r` at `x` equals `r.eval (p.eval x)`. -/
theorem eval_aeval_mv {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (r : Polynomial ℝ) (x : Fin n → ℝ) :
    (Polynomial.aeval p r).eval x = r.eval (p.eval x) := by
  induction r using Polynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_eq]
  | add a b ha hb => simp [map_add, ha, hb]
  | monomial k a _ =>
      simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        MvPolynomial.algebraMap_eq, MvPolynomial.eval_C,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

/-- Total degree of `Polynomial.aeval p r` is at most `r.natDegree * p.totalDegree`. -/
theorem totalDegree_aeval_mv_le {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (r : Polynomial ℝ) :
    (Polynomial.aeval p r).totalDegree ≤ r.natDegree * p.totalDegree := by
  conv_lhs => rw [← Polynomial.sum_C_mul_X_pow_eq r, Polynomial.sum]
  simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    MvPolynomial.algebraMap_eq]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_pow _ _).trans ?_
  exact Nat.mul_le_mul_right p.totalDegree (Polynomial.le_natDegree_of_mem_supp k hk)

/-- For every `d : ℕ`, `d + 1 ≤ 2 ^ d`. -/
private theorem add_one_le_two_pow (d : ℕ) : d + 1 ≤ 2 ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
      calc d + 1 + 1 ≤ (d + 1) + (d + 1) := by omega
        _ = 2 * (d + 1) := by ring
        _ ≤ 2 * 2 ^ d := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (d + 1) := by rw [pow_succ']

/-- Binomial coefficient bound `Nat.choose m k ≤ 2 ^ m`. -/
private theorem choose_le_two_pow (m k : ℕ) : Nat.choose m k ≤ 2 ^ m := by
  by_cases hkm : k ≤ m
  · have hpow : (2 : ℕ) ^ m = ∑ j ∈ Finset.range (m + 1), Nat.choose m j :=
      (Nat.sum_range_choose m).symm
    rw [hpow]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hkm))
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hkm)]
    exact Nat.zero_le _

/-- Base-regime `Theorem 6.2` on `{x | ∀ j, |x j ^ 2 - 1| ≤ 1 / 4}` with explicit
degree `≤ 17 * d + 2 * max 0 (logb 2 (1 / δ)) + 6`. -/
private theorem theorem_6_2_quarter_regime {n d : ℕ} {φ : Assignment n → ℝ}
    (hφ : HasDegreeLe ℝ d φ) (hM : ∀ y : Assignment n, |φ y| ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : MvPolynomial (Fin n) ℝ,
      (P.totalDegree : ℝ) ≤ 17 * (d : ℝ) + 2 * max 0 (Real.logb 2 (1 / δ)) + 6 ∧
      ∀ x : Fin n → ℝ,
        (∀ j : Fin n, x j ∈ Set.Icc (-Real.sqrt (1 + 1 / 4 : ℝ)) (-Real.sqrt (1 - 1 / 4 : ℝ)) ∪
          Set.Icc (Real.sqrt (1 - 1 / 4 : ℝ)) (Real.sqrt (1 + 1 / 4 : ℝ))) →
        |φ (sgnVec x) - P.eval x| < δ := by
  let L : ℕ := Nat.ceil (max 0 (Real.logb 2 (1 / δ)))
  let D : ℕ := 8 * d + L + 2
  have hD : 1 ≤ D := by omega
  have hstep : ∀ i : ℕ,
      ∃ p : MvPolynomial (Fin i) ℝ, i ≤ d → p.totalDegree ≤ 2 * D + i ∧
        ∀ x : Fin n → ℝ,
          (∀ j : Fin n, x j ∈ Set.Icc (-Real.sqrt (1 + 1 / 4 : ℝ)) (-Real.sqrt (1 - 1 / 4 : ℝ)) ∪
            Set.Icc (Real.sqrt (1 - 1 / 4 : ℝ)) (Real.sqrt (1 + 1 / 4 : ℝ))) →
          |homogPart φ i (sgnVec x) - ∑ S : Finset (Fin n),
            if hS : S.card = i then fourierCoeff ℝ φ S * p.eval (restrictVec S hS x) else 0| ≤
            (1 + (1 / 4 : ℝ)) ^ ((i : ℝ) / 2) * ((i : ℝ) ^ i / (i.factorial : ℝ)) *
              (1 / 4 : ℝ) ^ D * ((Nat.choose (D + i) D : ℕ) : ℝ) * (i : ℝ) * (4 : ℝ) ^ d := by
    intro i
    by_cases hi_le : i ≤ d
    · have hhom : ∀ S : Finset (Fin n), S.card ≠ i → fourierCoeff ℝ (homogPart φ i) S = 0 :=
        fun S hS => by simp [fourierCoeff_homogPart, hS]
      have h52 := theorem_5_2_real_error_cancellation (n := n) (d := i) hD hhom
        (fun y => (theorem_4_2_homogPart_bound hφ hM).2 i y)
        (ε := 1 / 4) (by norm_num) (by norm_num)
      obtain ⟨p, hp_deg, hp_err⟩ := h52
      refine ⟨p, fun _ => ⟨hp_deg, fun x hx => ?_⟩⟩
      have heq : (∑ S : Finset (Fin n), if hS : S.card = i then
            fourierCoeff ℝ (homogPart φ i) S * p.eval (restrictVec S hS x) else 0) =
          ∑ S : Finset (Fin n), if hS : S.card = i then
            fourierCoeff ℝ φ S * p.eval (restrictVec S hS x) else 0 := by
        refine Finset.sum_congr rfl fun S _ => ?_
        by_cases hS : S.card = i
        · simp only [hS, ↓reduceDIte, fourierCoeff_homogPart, ↓reduceIte]
        · simp [hS]
      rw [← heq]
      simpa only [mul_one] using hp_err x hx
    · exact ⟨0, fun h => absurd h hi_le⟩
  classical
  choose p hp_spec using hstep
  let P : MvPolynomial (Fin n) ℝ :=
    ∑ i ∈ Finset.range (d + 1), ∑ S : Finset (Fin n),
      if hS : S.card = i then
        MvPolynomial.C (fourierCoeff ℝ φ S) *
          MvPolynomial.rename (restrictEmb S hS) (p i)
      else 0
  have hP_deg : P.totalDegree ≤ 2 * D + d := by
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
    have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun S _ => ?_)
    by_cases hS : S.card = i
    · simp only [hS, ↓reduceDIte]
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      refine (MvPolynomial.totalDegree_rename_le _ _).trans ?_
      exact ((hp_spec i hi_le).1).trans (by omega)
    · simp [hS]
  have hP_eval : ∀ x : Fin n → ℝ, P.eval x =
      ∑ i ∈ Finset.range (d + 1), ∑ S : Finset (Fin n),
        if hS : S.card = i then
          fourierCoeff ℝ φ S * (p i).eval (restrictVec S hS x)
        else 0 := fun x => by
    dsimp only [P]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hS : S.card = i
    · simp only [hS, ↓reduceDIte, MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_rename]
      rfl
    · simp [hS]
  have hL_bound : (L : ℝ) ≤ max 0 (Real.logb 2 (1 / δ)) + 1 :=
    (Nat.ceil_lt_add_one (le_max_left 0 _)).le
  have hdeg_real : (P.totalDegree : ℝ) ≤ 17 * (d : ℝ) + 2 * max 0 (Real.logb 2 (1 / δ)) + 6 := by
    have hnat : (P.totalDegree : ℝ) ≤ ((2 * D + d : ℕ) : ℝ) := by exact_mod_cast hP_deg
    have hD_real : ((2 * D + d : ℕ) : ℝ) = 17 * (d : ℝ) + 2 * (L : ℝ) + 4 := by
      dsimp only [D]; push_cast; ring
    linarith [hnat, hD_real, hL_bound]
  refine ⟨P, hdeg_real, fun x hx => ?_⟩
  have hlayer_err : ∀ i ∈ Finset.range (d + 1),
      |homogPart φ i (sgnVec x) - ∑ S : Finset (Fin n),
        if hS : S.card = i then
          fourierCoeff ℝ φ S * (p i).eval (restrictVec S hS x)
        else 0| ≤ (24 : ℝ) ^ d * (4 : ℝ) ^ d / (2 : ℝ) ^ D := by
    intro i hi
    have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h54 := (hp_spec i hi_le).2 x hx
    have h54_1 : (1 + (1 / 4 : ℝ)) ^ ((i : ℝ) / 2) ≤ (2 : ℝ) ^ i := by
      rw [show (1 + (1 / 4 : ℝ)) = 5 / 4 by norm_num]
      calc (5 / 4 : ℝ) ^ ((i : ℝ) / 2)
          ≤ (5 / 4 : ℝ) ^ (i : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = (5 / 4 : ℝ) ^ i := Real.rpow_natCast _ _
        _ ≤ (2 : ℝ) ^ i := pow_le_pow_left₀ (by norm_num) (by norm_num) i
    have h54_2 : (i : ℝ) ^ i / (i.factorial : ℝ) ≤ (3 : ℝ) ^ i := by
      have he1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
      calc (i : ℝ) ^ i / (i.factorial : ℝ)
          ≤ Real.exp (i : ℝ) := Real.pow_div_factorial_le_exp (i : ℝ) (Nat.cast_nonneg i) i
        _ = (Real.exp 1) ^ i := by rw [← mul_one (i : ℝ), Real.exp_nat_mul]
        _ ≤ (3 : ℝ) ^ i := pow_le_pow_left₀ (Real.exp_nonneg 1) he1 i
    have h54_3 : ((Nat.choose (D + i) D : ℕ) : ℝ) ≤ (2 : ℝ) ^ D * (2 : ℝ) ^ i := by
      have hc : Nat.choose (D + i) D ≤ 2 ^ (D + i) := choose_le_two_pow (D + i) D
      have hcr : ((Nat.choose (D + i) D : ℕ) : ℝ) ≤ (2 : ℝ) ^ (D + i) := by exact_mod_cast hc
      simpa [pow_add] using hcr
    have h54_4 : (i : ℝ) ≤ (2 : ℝ) ^ i := by
      have hi_le_pow : i ≤ 2 ^ i := (Nat.le_succ i).trans (add_one_le_two_pow i)
      exact_mod_cast hi_le_pow
    have h54_5 : (1 / 4 : ℝ) ^ D * ((2 : ℝ) ^ D * (2 : ℝ) ^ i) = (2 : ℝ) ^ i / (2 : ℝ) ^ D := by
      have h14 : (1 / 4 : ℝ) ^ D * (2 : ℝ) ^ D = 1 / (2 : ℝ) ^ D := by
        rw [← mul_pow]
        have h12 : (1 / 4 : ℝ) * 2 = 1 / 2 := by norm_num
        rw [h12, one_div, inv_pow, one_div]
      calc (1 / 4 : ℝ) ^ D * ((2 : ℝ) ^ D * (2 : ℝ) ^ i)
          = ((1 / 4 : ℝ) ^ D * (2 : ℝ) ^ D) * (2 : ℝ) ^ i := by ring
        _ = (1 / (2 : ℝ) ^ D) * (2 : ℝ) ^ i := by rw [h14]
        _ = (2 : ℝ) ^ i / (2 : ℝ) ^ D := by ring
    calc |homogPart φ i (sgnVec x) - ∑ S : Finset (Fin n),
            if hS : S.card = i then
              fourierCoeff ℝ φ S * (p i).eval (restrictVec S hS x)
            else 0|
        ≤ (1 + (1 / 4 : ℝ)) ^ ((i : ℝ) / 2) * ((i : ℝ) ^ i / (i.factorial : ℝ)) *
            (1 / 4 : ℝ) ^ D * ((Nat.choose (D + i) D : ℕ) : ℝ) * (i : ℝ) * (4 : ℝ) ^ d := h54
      _ ≤ (2 : ℝ) ^ i * (3 : ℝ) ^ i * (1 / 4 : ℝ) ^ D * ((2 : ℝ) ^ D * (2 : ℝ) ^ i) *
            (2 : ℝ) ^ i * (4 : ℝ) ^ d := by gcongr
      _ = ((2 : ℝ) ^ i * (3 : ℝ) ^ i * (2 : ℝ) ^ i) *
            ((1 / 4 : ℝ) ^ D * ((2 : ℝ) ^ D * (2 : ℝ) ^ i)) * (4 : ℝ) ^ d := by ring
      _ = ((2 : ℝ) ^ i * (3 : ℝ) ^ i * (2 : ℝ) ^ i) * ((2 : ℝ) ^ i / (2 : ℝ) ^ D) * (4 : ℝ) ^ d := by
            rw [h54_5]
      _ = (24 : ℝ) ^ i * (4 : ℝ) ^ d / (2 : ℝ) ^ D := by
            have h24 : (24 : ℝ) ^ i = (2 : ℝ) ^ i * (3 : ℝ) ^ i * (2 : ℝ) ^ i * (2 : ℝ) ^ i := by
              rw [← mul_pow, ← mul_pow, ← mul_pow]
              norm_num
            rw [h24]; ring
      _ ≤ (24 : ℝ) ^ d * (4 : ℝ) ^ d / (2 : ℝ) ^ D := by
            have h24_mono : (24 : ℝ) ^ i ≤ (24 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hi_le
            gcongr
  have hlog_pow : 1 / δ ≤ (2 : ℝ) ^ L := by
    have hlog_le : Real.logb 2 (1 / δ) ≤ (L : ℝ) :=
      (le_max_right 0 _).trans (Nat.le_ceil _)
    have h1d_pos : 0 < 1 / δ := div_pos zero_lt_one hδ
    calc 1 / δ
        = (2 : ℝ) ^ (Real.logb 2 (1 / δ)) := (Real.rpow_logb (by norm_num) (by norm_num) h1d_pos).symm
      _ ≤ (2 : ℝ) ^ (L : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog_le
      _ = (2 : ℝ) ^ L := Real.rpow_natCast 2 L
  have htot_err : |φ (sgnVec x) - P.eval x| ≤ (1 / 4 : ℝ) * δ := by
    have hsum_eq : φ (sgnVec x) - P.eval x =
        ∑ i ∈ Finset.range (d + 1),
          (homogPart φ i (sgnVec x) - ∑ S : Finset (Fin n),
            if hS : S.card = i then
              fourierCoeff ℝ φ S * (p i).eval (restrictVec S hS x)
            else 0) := by
      rw [Finset.sum_sub_distrib, ← sum_homogPart_eq hφ (sgnVec x), ← hP_eval x]
    rw [hsum_eq]
    calc |∑ i ∈ Finset.range (d + 1),
            (homogPart φ i (sgnVec x) - ∑ S : Finset (Fin n),
              if hS : S.card = i then
                fourierCoeff ℝ φ S * (p i).eval (restrictVec S hS x)
              else 0)|
        ≤ ∑ i ∈ Finset.range (d + 1),
            |homogPart φ i (sgnVec x) - ∑ S : Finset (Fin n),
              if hS : S.card = i then
                fourierCoeff ℝ φ S * (p i).eval (restrictVec S hS x)
              else 0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range (d + 1), ((24 : ℝ) ^ d * (4 : ℝ) ^ d / (2 : ℝ) ^ D) :=
            Finset.sum_le_sum hlayer_err
      _ = ((d + 1 : ℕ) : ℝ) * ((24 : ℝ) ^ d * (4 : ℝ) ^ d / (2 : ℝ) ^ D) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ d * ((24 : ℝ) ^ d * (4 : ℝ) ^ d / (2 : ℝ) ^ D) := by
            have hd1 : ((d + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast add_one_le_two_pow d
            gcongr
      _ ≤ (2 : ℝ) ^ (8 * d) / (2 : ℝ) ^ D := by
            have h192 : (2 : ℝ) ^ d * ((24 : ℝ) ^ d * (4 : ℝ) ^ d) = (192 : ℝ) ^ d := by
              rw [← mul_pow, ← mul_pow]; norm_num
            have h256 : (192 : ℝ) ^ d ≤ (2 : ℝ) ^ (8 * d) := by
              calc (192 : ℝ) ^ d ≤ (256 : ℝ) ^ d := pow_le_pow_left₀ (by norm_num) (by norm_num) d
                _ = ((2 : ℝ) ^ 8) ^ d := by norm_num
                _ = (2 : ℝ) ^ (8 * d) := by rw [← pow_mul]
            calc (2 : ℝ) ^ d * ((24 : ℝ) ^ d * (4 : ℝ) ^ d / (2 : ℝ) ^ D)
                = ((2 : ℝ) ^ d * ((24 : ℝ) ^ d * (4 : ℝ) ^ d)) / (2 : ℝ) ^ D := by ring
              _ = (192 : ℝ) ^ d / (2 : ℝ) ^ D := by rw [h192]
              _ ≤ (2 : ℝ) ^ (8 * d) / (2 : ℝ) ^ D := by gcongr
      _ = (1 / 4 : ℝ) * (1 / (2 : ℝ) ^ L) := by
            have hDpow : (2 : ℝ) ^ D = (2 : ℝ) ^ (8 * d) * (2 : ℝ) ^ L * 4 := by
              dsimp only [D]
              rw [pow_add, pow_add]
              norm_num
            rw [hDpow]
            have h2d : (2 : ℝ) ^ (8 * d) ≠ 0 := by positivity
            have h2L : (2 : ℝ) ^ L ≠ 0 := by positivity
            field_simp [h2d, h2L]
      _ ≤ (1 / 4 : ℝ) * δ := by
            have hinv : 1 / (2 : ℝ) ^ L ≤ δ := by
              rw [div_le_iff₀ (by positivity)]
              have h1 : 1 ≤ δ * (2 : ℝ) ^ L := by
                have := mul_le_mul_of_nonneg_left hlog_pow hδ.le
                simpa [hδ.ne'] using this
              exact h1
            gcongr
  exact htot_err.trans_lt (by linarith)

/-- **`Theorem 6.2` (`theorem_6_2_robust_bounded_poly`):**
for any `0 < ε < 1`, `δ > 0`, and `φ : Assignment n → ℝ` of degree `≤ d` bounded by `1` on
`{-1, +1}^n`, there is an explicit multivariate polynomial `P` of total degree
`≤ (17 d + 2 max 0 (log₂ (1 / δ)) + 6) * (52 / (1 - ε))` satisfying `|φ(sgn x) - P(x)| < δ`
on `([-1 - ε, -1 + ε] ∪ [1 - ε, 1 + ε])^n`. -/
theorem theorem_6_2_robust_bounded_poly {n d : ℕ} {φ : Assignment n → ℝ}
    (hφ : HasDegreeLe ℝ d φ) (hM : ∀ y : Assignment n, |φ y| ≤ 1)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) :
    ∃ P : MvPolynomial (Fin n) ℝ,
      (P.totalDegree : ℝ) ≤ (17 * (d : ℝ) + 2 * max 0 (Real.logb 2 (1 / δ)) + 6) * (52 / (1 - ε)) ∧
      ∀ x : Fin n → ℝ,
        (∀ j : Fin n, x j ∈ Set.Icc (-1 - ε) (-1 + ε) ∪ Set.Icc (1 - ε) (1 + ε)) →
        |φ (sgnVec x) - P.eval x| < δ := by
  have hquarter_mem : ∀ {y : ℝ}, y ∈ Set.Icc (-1 : ℝ) (-9 / 10) ∪ Set.Icc (9 / 10 : ℝ) 1 →
      y ∈ Set.Icc (-Real.sqrt (1 + 1 / 4 : ℝ)) (-Real.sqrt (1 - 1 / 4 : ℝ)) ∪
        Set.Icc (Real.sqrt (1 - 1 / 4 : ℝ)) (Real.sqrt (1 + 1 / 4 : ℝ)) := by
    intro y hy
    have hsq34 : Real.sqrt (1 - 1 / 4 : ℝ) ≤ 9 / 10 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    have hsq54 : (1 : ℝ) ≤ Real.sqrt (1 + 1 / 4 : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  obtain ⟨P₀, hP₀_deg, hP₀_err⟩ := theorem_6_2_quarter_regime hφ hM hδ
  let r : Polynomial ℝ := stepCompressPoly ε
  let P : MvPolynomial (Fin n) ℝ := MvPolynomial.bind₁ (fun j => polyAt r j) P₀
  have hdeg : (P.totalDegree : ℝ) ≤
      (17 * (d : ℝ) + 2 * max 0 (Real.logb 2 (1 / δ)) + 6) * (52 / (1 - ε)) := by
    have htd : P.totalDegree ≤ P₀.totalDegree * r.natDegree :=
      totalDegree_bind₁_le (fun j => polyAt r j) P₀ (fun j => totalDegree_polyAt_le r j)
    have htd_real : (P.totalDegree : ℝ) ≤ (P₀.totalDegree : ℝ) * (r.natDegree : ℝ) := by
      exact_mod_cast htd
    have hr_deg : (r.natDegree : ℝ) ≤ 52 / (1 - ε) := stepCompressPoly_natDegree_le hε0 hε1
    have hnonneg : 0 ≤ 17 * (d : ℝ) + 2 * max 0 (Real.logb 2 (1 / δ)) + 6 := by positivity
    calc (P.totalDegree : ℝ)
        ≤ (P₀.totalDegree : ℝ) * (r.natDegree : ℝ) := htd_real
      _ ≤ (17 * (d : ℝ) + 2 * max 0 (Real.logb 2 (1 / δ)) + 6) * (52 / (1 - ε)) := by
          gcongr
  refine ⟨P, hdeg, fun x hx => ?_⟩
  let rx : Fin n → ℝ := fun j => r.eval (x j)
  have hrx_mem : ∀ j : Fin n,
      rx j ∈ Set.Icc (-Real.sqrt (1 + 1 / 4 : ℝ)) (-Real.sqrt (1 - 1 / 4 : ℝ)) ∪
        Set.Icc (Real.sqrt (1 - 1 / 4 : ℝ)) (Real.sqrt (1 + 1 / 4 : ℝ)) := fun j =>
    hquarter_mem (stepCompressPoly_maps hε0 hε1 (hx j)).1
  have hsgn_eq : sgnVec rx = sgnVec x := by
    ext j
    have hpm := (stepCompressPoly_maps hε0 hε1 (hx j)).2
    dsimp only [sgnVec, rx, r] at hpm ⊢
    by_cases h1 : 0 ≤ (stepCompressPoly ε).eval (x j) <;>
      by_cases h2 : 0 ≤ x j <;>
      simp [h1, h2] at hpm ⊢ <;>
      linarith
  have heval_eq : P.eval x = P₀.eval rx := by
    dsimp only [P, rx]
    rw [eval_bind₁]
    exact congrArg (fun f => MvPolynomial.eval f P₀) (funext fun j => eval_polyAt r j x)
  rw [heval_eq, ← hsgn_eq]
  exact hP₀_err rx hrx_mem

/-- **`Theorem 1.1` (`theorem_1_1_robust_bounded_poly_one_third`):**
specialization of `Theorem 6.2` to `ε = 1 / 3` (`X = [-4/3, -2/3] ∪ [2/3, 4/3]`):
there exists `P` of total degree `≤ 78 * (17 * d + 2 * max 0 (log₂ (1 / δ)) + 6)` such that
`|φ(sgn x) - P(x)| < δ` everywhere on `([-4/3, -2/3] ∪ [2/3, 4/3])^n`. -/
theorem theorem_1_1_robust_bounded_poly_one_third {n d : ℕ} {φ : Assignment n → ℝ}
    (hφ : HasDegreeLe ℝ d φ) (hM : ∀ y : Assignment n, |φ y| ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : MvPolynomial (Fin n) ℝ,
      (P.totalDegree : ℝ) ≤ 78 * (17 * (d : ℝ) + 2 * max 0 (Real.logb 2 (1 / δ)) + 6) ∧
      ∀ x : Fin n → ℝ,
        (∀ j : Fin n, x j ∈ Set.Icc (-4 / 3 : ℝ) (-2 / 3) ∪ Set.Icc (2 / 3 : ℝ) (4 / 3)) →
        |φ (sgnVec x) - P.eval x| < δ := by
  obtain ⟨P, hdeg, herr⟩ := theorem_6_2_robust_bounded_poly hφ hM (ε := 1 / 3)
    (by norm_num) (by norm_num) hδ
  refine ⟨P, ?_, fun x hx => herr x fun j => ?_⟩
  · calc (P.totalDegree : ℝ)
        ≤ (17 * (d : ℝ) + 2 * max 0 (Real.logb 2 (1 / δ)) + 6) * (52 / (1 - 1 / 3)) := hdeg
      _ = 78 * (17 * (d : ℝ) + 2 * max 0 (Real.logb 2 (1 / δ)) + 6) := by ring
  · have := hx j
    rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩

/-! ## Section 4: Sherstov Approximate-Degree Composition (`deg̃(f ◦ g) ≤ O(deg̃(f) deg̃(g))`) -/

/-- Classical cubic error-amplifying polynomial `H(t) = (3t - t^3) / 2` (`deg = 3`). -/
noncomputable def cubicAmpPoly : Polynomial ℝ :=
  Polynomial.C (3 / 2 : ℝ) * Polynomial.X - Polynomial.C (1 / 2 : ℝ) * Polynomial.X ^ 3

/-- `cubicAmpPoly` has degree at most `3`. -/
theorem cubicAmpPoly_natDegree_le : cubicAmpPoly.natDegree ≤ 3 := by
  dsimp only [cubicAmpPoly]
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)

/-- Two iterations `H(H(t))` amplify `1/3`-bounded sign values in `[-4/3, -2/3] ∪ [2/3, 4/3]`
to `[-1, -11/12] ∪ [11/12, 1]`. -/
theorem cubicAmpPoly_iter2_bound {t s : ℝ} (hs : s = 1 ∨ s = -1) (ht : |t - s| ≤ 1 / 3) :
    |(cubicAmpPoly.comp cubicAmpPoly).eval t - s| ≤ 1 / 12 ∧
      |(cubicAmpPoly.comp cubicAmpPoly).eval t| ≤ 1 := by
  have heval : ∀ u : ℝ, cubicAmpPoly.eval u = (3 * u - u ^ 3) / 2 := fun u => by
    dsimp only [cubicAmpPoly]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    ring
  have hodd : ∀ u : ℝ, cubicAmpPoly.eval (-u) = -cubicAmpPoly.eval u := fun u => by
    rw [heval, heval]; ring
  have hone : ∀ u : ℝ, 1 - cubicAmpPoly.eval u = (u - 1) ^ 2 * (u + 2) / 2 := fun u => by
    rw [heval]; ring
  have hpos_step : ∀ {u : ℝ}, u ∈ Set.Icc (2 / 3 : ℝ) (4 / 3) →
      1 - cubicAmpPoly.eval u ∈ Set.Icc (0 : ℝ) (5 / 27) := fun {u} hu => by
    rw [hone]
    have hu1 : (u - 1) ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := by nlinarith [hu.1, hu.2]
    have hu2 : 0 ≤ u + 2 := by linarith [hu.1]
    have hu3 : u + 2 ≤ 10 / 3 := by linarith [hu.2]
    constructor
    · positivity
    · calc (u - 1) ^ 2 * (u + 2) / 2
          ≤ (1 / 3 : ℝ) ^ 2 * (10 / 3) / 2 := by gcongr
        _ = 5 / 27 := by norm_num
  have hpos_step2 : ∀ {w : ℝ}, w ∈ Set.Icc (22 / 27 : ℝ) 1 →
      1 - cubicAmpPoly.eval w ∈ Set.Icc (0 : ℝ) (25 / 486) := fun {w} hw => by
    rw [hone]
    have hw1 : (w - 1) ^ 2 ≤ (5 / 27 : ℝ) ^ 2 := by nlinarith [hw.1, hw.2]
    have hw2 : 0 ≤ w + 2 := by linarith [hw.1]
    have hw3 : w + 2 ≤ 3 := by linarith [hw.2]
    constructor
    · positivity
    · calc (w - 1) ^ 2 * (w + 2) / 2
          ≤ (5 / 27 : ℝ) ^ 2 * 3 / 2 := by gcongr
        _ = 25 / 486 := by norm_num
  have hpos_iter2 : ∀ {u : ℝ}, u ∈ Set.Icc (2 / 3 : ℝ) (4 / 3) →
      1 - (cubicAmpPoly.comp cubicAmpPoly).eval u ∈ Set.Icc (0 : ℝ) (1 / 12) := fun {u} hu => by
    rw [Polynomial.eval_comp]
    have hs1 := hpos_step hu
    have hw : cubicAmpPoly.eval u ∈ Set.Icc (22 / 27 : ℝ) 1 := ⟨by linarith [hs1.2], by linarith [hs1.1]⟩
    have hs2 := hpos_step2 hw
    exact ⟨hs2.1, hs2.2.trans (by norm_num)⟩
  rcases hs with rfl | rfl
  · have ht_mem : t ∈ Set.Icc (2 / 3 : ℝ) (4 / 3) :=
      ⟨by linarith [(abs_le.mp ht).1], by linarith [(abs_le.mp ht).2]⟩
    have h2 := hpos_iter2 ht_mem
    constructor
    · exact abs_sub_le_iff.mpr ⟨by linarith [h2.1], by linarith [h2.2]⟩
    · exact abs_le.mpr ⟨by linarith [h2.2], by linarith [h2.1]⟩
  · have ht_mem : -t ∈ Set.Icc (2 / 3 : ℝ) (4 / 3) :=
      ⟨by linarith [(abs_le.mp ht).2], by linarith [(abs_le.mp ht).1]⟩
    have h2 := hpos_iter2 ht_mem
    have hodd2 : (cubicAmpPoly.comp cubicAmpPoly).eval t =
        -(cubicAmpPoly.comp cubicAmpPoly).eval (-t) := by
      simp only [Polynomial.eval_comp]
      have h1 := hodd (-t)
      simp only [neg_neg] at h1
      rw [h1]
      exact hodd (cubicAmpPoly.eval (-t))
    rw [hodd2]
    constructor
    · exact abs_sub_le_iff.mpr ⟨by linarith [h2.2], by linarith [h2.1]⟩
    · exact abs_le.mpr ⟨by linarith [h2.1], by linarith [h2.2]⟩

/-- Constant Boolean function `f` satisfying `ApproxDegLe ℝ f (1/3) 0` takes the same value
everywhere. -/
private theorem eq_of_approxDegLe_zero {n : ℕ} {f : Assignment n → Bool}
    (hf : ApproxDegLe ℝ f (1 / 3) 0) (x y : Assignment n) : f x = f y := by
  obtain ⟨p, hp, herr⟩ := hf
  have hconst : p x = p y := by
    have hpx := fourier_expansion p x
    have hpy := fourier_expansion p y
    have hzero : ∀ S : Finset (Fin n), S ≠ ∅ → fourierCoeff ℝ p S = 0 := fun S hS =>
      fourierCoeff_eq_zero_of_hasDegreeLe hp (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS))
    have hx_eq : p x = fourierCoeff ℝ p ∅ := by
      rw [hpx]
      have hc : ∀ S : Finset (Fin n),
          fourierCoeff ℝ p S * fourierChar ℝ S x = if S = ∅ then fourierCoeff ℝ p ∅ else 0 :=
        fun S => by
          by_cases hS : S = ∅
          · subst hS; simp
          · simp [hS, hzero S hS]
      rw [Finset.sum_congr rfl fun S _ => hc S, Finset.sum_ite_eq']
      simp
    have hy_eq : p y = fourierCoeff ℝ p ∅ := by
      rw [hpy]
      have hc : ∀ S : Finset (Fin n),
          fourierCoeff ℝ p S * fourierChar ℝ S y = if S = ∅ then fourierCoeff ℝ p ∅ else 0 :=
        fun S => by
          by_cases hS : S = ∅
          · subst hS; simp
          · simp [hS, hzero S hS]
      rw [Finset.sum_congr rfl fun S _ => hc S, Finset.sum_ite_eq']
      simp
    rw [hx_eq, hy_eq]
  have h1 := herr x
  have h2 := herr y
  rw [hconst] at h1
  cases hfx : f x <;> cases hfy : f y
  · rfl
  · exfalso
    rw [hfx] at h1
    rw [hfy] at h2
    simp only [boolPM_false, boolPM_true] at h1 h2
    have ha := (abs_le.mp h1).2
    have hb := (abs_le.mp h2).1
    linarith
  · exfalso
    rw [hfx] at h1
    rw [hfy] at h2
    simp only [boolPM_true, boolPM_false] at h1 h2
    have ha := (abs_le.mp h1).1
    have hb := (abs_le.mp h2).2
    linarith
  · rfl

/-- **`Sherstov Approx-Degree Composition` (`approxDeg_compBlock_one_third_le`):**
for all Boolean functions `f : Assignment m → Bool` and `g : Assignment n → Bool`,
`approxDeg ℝ (compBlock f g) (1 / 3) ≤ 102000 * approxDeg ℝ f (1 / 3) * approxDeg ℝ g (1 / 3)`
(in fact `deg_{1/4}(f ◦ g) ≤ ...`). -/
theorem approxDeg_compBlock_one_third_le {m n : ℕ}
    (f : Assignment m → Bool) (g : Assignment n → Bool) :
    approxDeg ℝ (compBlock f g) (1 / 3) ≤
      102000 * approxDeg ℝ f (1 / 3) * approxDeg ℝ g (1 / 3) := by
  let d₁ : ℕ := approxDeg ℝ f (1 / 3)
  let d₂ : ℕ := approxDeg ℝ g (1 / 3)
  have hf_le : ApproxDegLe ℝ f (1 / 3) d₁ :=
    Nat.sInf_mem (s := { d | ApproxDegLe ℝ f (1 / 3) d }) ⟨m, approxDegLe_n f (by norm_num)⟩
  have hg_le : ApproxDegLe ℝ g (1 / 3) d₂ :=
    Nat.sInf_mem (s := { d | ApproxDegLe ℝ g (1 / 3) d }) ⟨n, approxDegLe_n g (by norm_num)⟩
  change approxDeg ℝ (compBlock f g) (1 / 3) ≤ 102000 * d₁ * d₂
  by_cases hd1 : d₁ = 0
  · have hconst : ∀ x : Assignment (m * n),
        compBlock f g x = f (fun _ => false) := fun x => by
      dsimp only [compBlock]
      exact eq_of_approxDegLe_zero (hd1 ▸ hf_le) _ _
    have h0 : ApproxDegLe ℝ (compBlock f g) (1 / 3) 0 := by
      refine ⟨fun _ => boolPM ℝ (f (fun _ => false)), ?_, fun x => ?_⟩
      · refine ⟨fun _ => boolPM ℝ (f (fun _ => false)), fun x => ?_⟩
        have hfilt : Finset.univ.filter (fun S : Finset (Fin (m * n)) => S.card ≤ 0) = {∅} := by
          ext S; simp [Finset.card_eq_zero]
        rw [hfilt, Finset.sum_singleton]
        simp
      · rw [hconst x]; norm_num
    exact (Nat.sInf_le h0).trans (Nat.zero_le _)
  · obtain ⟨p_f, hp_f, herr_f⟩ := hf_le
    obtain ⟨p_g, hp_g, herr_g⟩ := hg_le
    let q_f : MvPolynomial (Fin m) ℝ :=
      Polynomial.aeval (mlExt p_f) (cubicAmpPoly.comp cubicAmpPoly)
    let φ : Assignment m → ℝ := fun y => q_f.eval (fun i => boolPM ℝ (y i))
    have hφ_deg : HasDegreeLe ℝ (9 * d₁) φ := by
      have hq_deg : q_f.totalDegree ≤ 9 * d₁ := by
        dsimp only [q_f]
        refine (totalDegree_aeval_mv_le _ _).trans ?_
        have hcc : (cubicAmpPoly.comp cubicAmpPoly).natDegree ≤ 9 :=
          (Polynomial.natDegree_comp_le).trans
            (Nat.mul_le_mul cubicAmpPoly_natDegree_le cubicAmpPoly_natDegree_le)
        exact Nat.mul_le_mul hcc (mlExt_totalDegree_le hp_f)
      exact hasDegreeLe_mono hq_deg (hasDegreeLe_of_mvPolynomial q_f)
    have hφ_spec : ∀ y : Assignment m, |φ y - boolPM ℝ (f y)| ≤ 1 / 12 ∧ |φ y| ≤ 1 := fun y => by
      dsimp only [φ, q_f]
      rw [eval_aeval_mv, mlExt_eval_boolPM]
      have hs : boolPM ℝ (f y) = 1 ∨ boolPM ℝ (f y) = -1 := by cases f y <;> simp
      exact cubicAmpPoly_iter2_bound hs (herr_f y)
    obtain ⟨P, hP_deg, hP_err⟩ := theorem_1_1_robust_bounded_poly_one_third hφ_deg
      (fun y => (hφ_spec y).2) (δ := 1 / 6) (by norm_num)
    let Q : Fin m → MvPolynomial (Fin (m * n)) ℝ :=
      fun i => MvPolynomial.rename (fun j => finProdFinEquiv (i, j)) (mlExt p_g)
    let R : MvPolynomial (Fin (m * n)) ℝ := MvPolynomial.bind₁ Q P
    have hP_deg_nat : P.totalDegree ≤ 102000 * d₁ := by
      have hlog : max 0 (Real.logb 2 (1 / (1 / 6 : ℝ))) ≤ 3 := by
        refine max_le (by norm_num) ?_
        have h6 : (1 / (1 / 6 : ℝ)) = 6 := by norm_num
        rw [h6]
        have hle8 : Real.logb 2 6 ≤ Real.logb 2 ((2 : ℝ) ^ (3 : ℕ)) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
        have h3 : Real.logb 2 ((2 : ℝ) ^ (3 : ℕ)) = 3 := by
          rw [← Real.rpow_natCast 2 3, Real.logb_rpow (by norm_num) (by norm_num)]
          norm_num
        linarith [hle8, h3]
      have hd1_ge1 : (1 : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd1
      have hreal : (P.totalDegree : ℝ) ≤ ((102000 * d₁ : ℕ) : ℝ) := by
        calc (P.totalDegree : ℝ)
            ≤ 78 * (17 * ((9 * d₁ : ℕ) : ℝ) + 2 * max 0 (Real.logb 2 (1 / (1 / 6 : ℝ))) + 6) := hP_deg
          _ = 78 * (153 * (d₁ : ℝ) + 2 * max 0 (Real.logb 2 (1 / (1 / 6 : ℝ))) + 6) := by
              push_cast; ring
          _ ≤ 78 * (153 * (d₁ : ℝ) + 2 * 3 + 6) := by gcongr
          _ = 11934 * (d₁ : ℝ) + 936 := by ring
          _ ≤ 11934 * (d₁ : ℝ) + 936 * (d₁ : ℝ) := by nlinarith [hd1_ge1]
          _ = 12870 * (d₁ : ℝ) := by ring
          _ ≤ ((102000 * d₁ : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast hreal
    have hR_deg : R.totalDegree ≤ 102000 * d₁ * d₂ := by
      dsimp only [R]
      refine (totalDegree_bind₁_le Q P (d := d₂) fun i => ?_).trans ?_
      · refine (MvPolynomial.totalDegree_rename_le _ _).trans (mlExt_totalDegree_le hp_g)
      · exact Nat.mul_le_mul_right d₂ hP_deg_nat
    have happrox : ApproxDegLe ℝ (compBlock f g) (1 / 3) (102000 * d₁ * d₂) := by
      refine ⟨fun x => R.eval (fun k => boolPM ℝ (x k)),
        hasDegreeLe_mono hR_deg (hasDegreeLe_of_mvPolynomial R), fun x => ?_⟩
      let u : Fin m → ℝ := fun i => p_g (fun j => x (finProdFinEquiv (i, j)))
      have hu_mem : ∀ i : Fin m, u i ∈ Set.Icc (-4 / 3 : ℝ) (-2 / 3) ∪ Set.Icc (2 / 3 : ℝ) (4 / 3) := by
        intro i
        have hi := herr_g (fun j => x (finProdFinEquiv (i, j)))
        cases hgi : g (fun j => x (finProdFinEquiv (i, j))) <;>
          simp only [hgi, boolPM_false, boolPM_true] at hi
        · exact Or.inl ⟨by linarith [(abs_le.mp hi).1], by linarith [(abs_le.mp hi).2]⟩
        · exact Or.inr ⟨by linarith [(abs_le.mp hi).1], by linarith [(abs_le.mp hi).2]⟩
      have hsgn_g : sgnVec u = fun i => g (fun j => x (finProdFinEquiv (i, j))) := by
        ext i
        have hi := herr_g (fun j => x (finProdFinEquiv (i, j)))
        dsimp only [sgnVec, u]
        cases hgi : g (fun j => x (finProdFinEquiv (i, j))) <;>
          simp only [hgi, boolPM_false, boolPM_true] at hi
        · have hlt : p_g (fun j => x (finProdFinEquiv (i, j))) < 0 := by linarith [(abs_le.mp hi).2]
          simp [not_le.mpr hlt]
        · have hge : 0 ≤ p_g (fun j => x (finProdFinEquiv (i, j))) := by linarith [(abs_le.mp hi).1]
          simp [hge]
      have hReval : R.eval (fun k => boolPM ℝ (x k)) = P.eval u := by
        dsimp only [R]
        rw [eval_bind₁]
        exact congrArg (fun v => MvPolynomial.eval v P) (funext fun i => by
          dsimp only [Q, u]
          rw [MvPolynomial.eval_rename]
          exact mlExt_eval_boolPM p_g _)
      dsimp only
      rw [hReval]
      have h1 := hP_err u hu_mem
      have h2 := (hφ_spec (sgnVec u)).1
      have hcomp : compBlock f g x = f (sgnVec u) := by
        dsimp only [compBlock]; rw [hsgn_g]; rfl
      rw [hcomp]
      calc |P.eval u - boolPM ℝ (f (sgnVec u))|
          = |(P.eval u - φ (sgnVec u)) + (φ (sgnVec u) - boolPM ℝ (f (sgnVec u)))| := by ring_nf
        _ ≤ |P.eval u - φ (sgnVec u)| + |φ (sgnVec u) - boolPM ℝ (f (sgnVec u))| := abs_add_le _ _
        _ ≤ 1 / 6 + 1 / 12 := by
            have h1' : |P.eval u - φ (sgnVec u)| ≤ 1 / 6 := by
              rw [abs_sub_comm]; exact h1.le
            exact add_le_add h1' h2
        _ ≤ 1 / 3 := by norm_num
    exact Nat.sInf_le happrox

/-- **General `(ε, η)`-Error Composition (`approxDeg_compBlock_general_le`):**
for any inner noise parameter `0 < ε < 1` and any target error `0 < η`,
`(approxDeg ℝ (compBlock f g) η : ℝ)` is bounded above by
`(17 * approxDeg ℝ f (η / 4) + 2 * max 0 (log₂ (2 / η)) + 6) * (52 / (1 - ε)) * approxDeg ℝ g ε`. -/
theorem approxDeg_compBlock_general_le {m n : ℕ}
    (f : Assignment m → Bool) (g : Assignment n → Bool)
    {ε η : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hη : 0 < η) :
    (approxDeg ℝ (compBlock f g) η : ℝ) ≤
      (17 * (approxDeg ℝ f (η / 4) : ℝ) + 2 * max 0 (Real.logb 2 (2 / η)) + 6) *
        (52 / (1 - ε)) * (approxDeg ℝ g ε : ℝ) := by
  let d₁ : ℕ := approxDeg ℝ f (η / 4)
  let d₂ : ℕ := approxDeg ℝ g ε
  have hf_le : ApproxDegLe ℝ f (η / 4) d₁ :=
    Nat.sInf_mem (s := { d | ApproxDegLe ℝ f (η / 4) d }) ⟨m, approxDegLe_n f (by linarith)⟩
  have hg_le : ApproxDegLe ℝ g ε d₂ :=
    Nat.sInf_mem (s := { d | ApproxDegLe ℝ g ε d }) ⟨n, approxDegLe_n g hε0.le⟩
  obtain ⟨p_f, hp_f, herr_f⟩ := hf_le
  obtain ⟨p_g, hp_g, herr_g⟩ := hg_le
  let c : ℝ := 1 + η / 4
  have hc_pos : 0 < c := by dsimp only [c]; linarith
  let φ : Assignment m → ℝ := fun y => p_f y / c
  have hφ_deg : HasDegreeLe ℝ d₁ φ := by
    obtain ⟨coeff, hcoeff⟩ := hp_f
    refine ⟨fun S => coeff S / c, fun y => ?_⟩
    dsimp only [φ]
    rw [hcoeff y, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hφ_spec : ∀ y : Assignment m, |φ y - boolPM ℝ (f y)| ≤ η / 2 ∧ |φ y| ≤ 1 := fun y => by
    have hf_y := herr_f y
    have habs_f : |boolPM ℝ (f y)| = 1 := abs_boolPM (f y)
    have hpf_le : |p_f y| ≤ c := by
      have h1 : |p_f y| - |boolPM ℝ (f y)| ≤ |p_f y - boolPM ℝ (f y)| := abs_sub_abs_le_abs_sub _ _
      dsimp only [c]; linarith
    constructor
    · dsimp only [φ]
      have hsub : p_f y / c - boolPM ℝ (f y) =
          ((p_f y - boolPM ℝ (f y)) - (η / 4) * boolPM ℝ (f y)) / c := by
        dsimp only [c]; field_simp [hc_pos.ne']; ring
      rw [hsub, abs_div, abs_of_pos hc_pos, div_le_iff₀ hc_pos]
      have hnum : |(p_f y - boolPM ℝ (f y)) - (η / 4) * boolPM ℝ (f y)| ≤ η / 2 := by
        calc |(p_f y - boolPM ℝ (f y)) - (η / 4) * boolPM ℝ (f y)|
            ≤ |p_f y - boolPM ℝ (f y)| + |(η / 4) * boolPM ℝ (f y)| := abs_sub _ _
          _ = |p_f y - boolPM ℝ (f y)| + (η / 4) := by
              rw [abs_mul, abs_of_pos (by linarith : 0 < η / 4), habs_f, mul_one]
          _ ≤ η / 4 + η / 4 := by linarith
          _ = η / 2 := by ring
      have hc_ge1 : 1 ≤ c := by dsimp only [c]; linarith
      nlinarith
    · dsimp only [φ]
      rw [abs_div, abs_of_pos hc_pos, div_le_one hc_pos]
      exact hpf_le
  obtain ⟨P, hP_deg, hP_err⟩ := theorem_6_2_robust_bounded_poly hφ_deg (fun y => (hφ_spec y).2)
    hε0 hε1 (δ := η / 2) (by linarith)
  let Q : Fin m → MvPolynomial (Fin (m * n)) ℝ :=
    fun i => MvPolynomial.rename (fun j => finProdFinEquiv (i, j)) (mlExt p_g)
  let R : MvPolynomial (Fin (m * n)) ℝ := MvPolynomial.bind₁ Q P
  have hR_deg : R.totalDegree ≤ P.totalDegree * d₂ :=
    totalDegree_bind₁_le Q P (d := d₂) fun _ =>
      (MvPolynomial.totalDegree_rename_le _ _).trans (mlExt_totalDegree_le hp_g)
  have happrox : ApproxDegLe ℝ (compBlock f g) η (P.totalDegree * d₂) := by
    refine ⟨fun x => R.eval (fun k => boolPM ℝ (x k)),
      hasDegreeLe_mono hR_deg (hasDegreeLe_of_mvPolynomial R), fun x => ?_⟩
    let u : Fin m → ℝ := fun i => p_g (fun j => x (finProdFinEquiv (i, j)))
    have hu_mem : ∀ i : Fin m, u i ∈ Set.Icc (-1 - ε) (-1 + ε) ∪ Set.Icc (1 - ε) (1 + ε) := by
      intro i
      have hi := herr_g (fun j => x (finProdFinEquiv (i, j)))
      cases hgi : g (fun j => x (finProdFinEquiv (i, j))) <;>
        simp only [hgi, boolPM_false, boolPM_true] at hi
      · exact Or.inl ⟨by linarith [(abs_le.mp hi).1], by linarith [(abs_le.mp hi).2]⟩
      · exact Or.inr ⟨by linarith [(abs_le.mp hi).1], by linarith [(abs_le.mp hi).2]⟩
    have hsgn_g : sgnVec u = fun i => g (fun j => x (finProdFinEquiv (i, j))) := by
      ext i
      have hi := herr_g (fun j => x (finProdFinEquiv (i, j)))
      dsimp only [sgnVec, u]
      cases hgi : g (fun j => x (finProdFinEquiv (i, j))) <;>
        simp only [hgi, boolPM_false, boolPM_true] at hi
      · have hlt : p_g (fun j => x (finProdFinEquiv (i, j))) < 0 := by linarith [(abs_le.mp hi).2]
        simp [not_le.mpr hlt]
      · have hge : 0 ≤ p_g (fun j => x (finProdFinEquiv (i, j))) := by linarith [(abs_le.mp hi).1]
        simp [hge]
    have hReval : R.eval (fun k => boolPM ℝ (x k)) = P.eval u := by
      dsimp only [R]
      rw [eval_bind₁]
      exact congrArg (fun v => MvPolynomial.eval v P) (funext fun i => by
        dsimp only [Q, u]
        rw [MvPolynomial.eval_rename]
        exact mlExt_eval_boolPM p_g _)
    dsimp only
    rw [hReval]
    have h1 := hP_err u hu_mem
    have h2 := (hφ_spec (sgnVec u)).1
    have hcomp : compBlock f g x = f (sgnVec u) := by
      dsimp only [compBlock]; rw [hsgn_g]; rfl
    rw [hcomp]
    calc |P.eval u - boolPM ℝ (f (sgnVec u))|
        = |(P.eval u - φ (sgnVec u)) + (φ (sgnVec u) - boolPM ℝ (f (sgnVec u)))| := by ring_nf
      _ ≤ |P.eval u - φ (sgnVec u)| + |φ (sgnVec u) - boolPM ℝ (f (sgnVec u))| := abs_add_le _ _
      _ ≤ η / 2 + η / 2 := by
          have h1' : |P.eval u - φ (sgnVec u)| ≤ η / 2 := by
            rw [abs_sub_comm]; exact h1.le
          exact add_le_add h1' h2
      _ = η := by ring
  have hle_nat : approxDeg ℝ (compBlock f g) η ≤ P.totalDegree * d₂ := Nat.sInf_le happrox
  have hle_real : (approxDeg ℝ (compBlock f g) η : ℝ) ≤ (P.totalDegree : ℝ) * (d₂ : ℝ) := by
    exact_mod_cast hle_nat
  have h1div : (1 : ℝ) / (η / 2) = 2 / η := by rw [div_div_eq_mul_div, one_mul]
  rw [h1div] at hP_deg
  exact hle_real.trans (mul_le_mul_of_nonneg_right hP_deg (Nat.cast_nonneg d₂))

end PNP.CoordinatedErrorCancellationCore
