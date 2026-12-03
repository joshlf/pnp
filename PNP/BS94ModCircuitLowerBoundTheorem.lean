/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BS94PrimePowerAndCompositeDegreeCore
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Complex Exponential Sums & `MOD_m ∘ AND_d` Circuit Lower Bounds (Barrington–Straubing 1994)

This module formalizes the complex exponential-sum analysis and depth-2 modular circuit lower
bounds of David A. Mix Barrington and Howard Straubing (*Comput. Complex.* 4(4):325–338, 1994,
*"Complex Polynomials and Circuit Lower Bounds for Modular Counting"*):

1. **Complex Exponential-Sum Bias & Weyl-Differencing Bounds (`Section 1`):**
   - Defines the exact uniform complex exponential-sum bias
     `expBias P := 2^{-n} · ∑_{x ∈ {0,1}^n} ω_m^{P(x)}` over `ℂ` for any `P : ZModMLPoly m n`.
   - Proves exact factorization `expBias_linear_product` for linear polynomials (`degLe 1`) and
     exponential decay `‖expBias P‖ ≤ (cos(π / m))^k` in the number `k` of nonzero linear
     coefficients.
   - Proves the universal Cauchy–Schwarz variable-peeling inequality `expBias_weyl_step`
     (`‖expBias P‖^2 ≤ (1 + ‖expBias B‖) / 2`) for ALL moduli `m ≥ 2` (prime or composite).
   - Proves by induction the Weyl-differencing bias bound `expBias_nonconstant_degree_bound`:
     every non-constant degree-`≤ d` polynomial `P : ZModMLPoly m n` satisfies
     `‖expBias P‖ ≤ 1 - (1 - cos(π / m)) / 4^{d - 1}`, yielding complex-exponential
     anti-concentration `poly_constant_fraction_upper_bound` and blockwise exponential decay
     `expBias_disjoint_blocks_product`.
   - Packages these together with the BBR94 symmetric-polynomial lower bound in
     `bs94_symmetric_and_exponential_sum_bounds`.
2. **`MOD_m ∘ AND_d` Circuits & Polynomial Equivalence (`Section 2`):**
   - Defines `ModAndCircuit m n` (top `MOD_m` gate of either polarity over bottom `AND` gates)
     with exact `size`, `bottomFanIn`, and Boolean evaluation `ModAndCircuit.eval`.
   - Proves exact bidirectional compilation `ModAndCircuit.toPoly` / `ModAndCircuit.ofPoly`
     between `MOD_m ∘ AND_d` circuits and degree-`≤ d` `ZModMLPoly m n` representations.
3. **Prime-Power, Composite, & Cross-Modulus Circuit Lower Bounds (`Section 3`):**
   - `bs94_mod_p_k_and_circuit_lb`: any `MOD_{p^k} ∘ AND_d` circuit computing `OR_n` or zero-set
     `AND_n` requires linear bottom fan-in `n ≤ (p ^ k - 1) * d` (`d = Ω_{p,k}(n)`).
   - `bs94_mod_pk_and_mod_q_exp_size_lb`: any depth-2 `MOD_{p^k} ∘ AND` circuit (unbounded
     bottom fan-in) computing `MOD_q` for any prime `q ≠ p` (or any `q` having a prime factor
     `q' ≠ p`) requires exponential size `2^{Ω_{p,k}(n)}`, proved via fan-in truncation,
     `primePowZeroIndPoly`, `AdjoinRoot` characteristic-`p` root of unity, Smolensky linear
     dimension bound, and elementary exponential binomial-tail lower bound.
   - `bs94_composite_mod_m_and_circuit_lb`: for EVERY composite `m ≥ 2` with `r ≥ 2` distinct
     prime factors, any `MOD_m ∘ AND_d` circuit computing `OR_n` or zero-set `AND_n` requires
     `Nat.log 2 n < r * (m + 1) * d ^ (r - 1)` (specializing to `n < 6 * d * 2 ^ d` and
     `Nat.log 2 n ≤ 2 * d + 3` at `m = 6`, unconditionally ruling out constant fan-in `O(1)`).
-/

namespace PNP.BS94ModCircuitLowerBoundTheorem

open PNP.ModularBoundedArith
open PNP.CompositeModulusPolynomialCore
open PNP.BBR94Mod6DegreeUpperBound
open PNP.BS94ComplexModPolyCore
open PNP.BS94PrimePowerAndCompositeDegreeCore
open scoped BigOperators

/-! ## Section 1: Complex Exponential-Sum Bias & Weyl-Differencing Bounds (BS94 §2–3) -/

/-- Exact complex exponential-sum bias `𝔼_{x ∈ {0,1}^n} [ω_m^{P(x)}] ∈ ℂ` of a multilinear
polynomial `P : ZModMLPoly m n`. -/
noncomputable def expBias {m n : Nat} (P : ZModMLPoly m n) : ℂ :=
  ((2 : ℂ) ^ n)⁻¹ * ∑ x : Fin n → Bool, complexExpEval P x

/-- Unit norm of `complexExpEval P x` (`‖ω_m^{P(x)}‖ = 1`). -/
theorem complexExpEval_norm {m n : Nat} (P : ZModMLPoly m n) (x : Fin n → Bool) :
    ‖complexExpEval P x‖ = 1 := by
  dsimp only [complexExpEval]
  rw [norm_pow, modRoot_norm, one_pow]

/-- Universal unit upper bound `‖expBias P‖ ≤ 1`. -/
theorem expBias_norm_le_one {m n : Nat} (P : ZModMLPoly m n) :
    ‖expBias P‖ ≤ 1 := by
  dsimp only [expBias]
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_ofNat]
  have htri : ‖∑ x : Fin n → Bool, complexExpEval P x‖ ≤ (2 : ℝ) ^ n := by
    calc
      ‖∑ x : Fin n → Bool, complexExpEval P x‖
        ≤ ∑ x : Fin n → Bool, ‖complexExpEval P x‖ := norm_sum_le _ _
      _ = ∑ _x : Fin n → Bool, (1 : ℝ) := Finset.sum_congr rfl fun x _ => complexExpEval_norm P x
      _ = (2 : ℝ) ^ n := by
          simp [Fintype.card_pi, Fintype.card_bool]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  rw [inv_mul_le_iff₀ hpos, mul_one]
  exact htri

/-- Additive law for `complexExpEval`: `ω_m^{a + b} = ω_m^a · ω_m^b` for `m ≥ 1`. -/
theorem modRoot_zmod_add {m : Nat} (hm : 1 ≤ m) (a b : ZMod m) :
    (modRoot m) ^ (a + b).val = (modRoot m) ^ a.val * (modRoot m) ^ b.val := by
  have : NeZero m := ⟨by omega⟩
  rw [← pow_add]
  apply modRoot_pow_eq_of_modEq hm
  rw [ZMod.val_add, Nat.mod_mod]

/-- Exact real-part identity `‖(1 + w) / 2‖ ^ 2 = (1 + w.re) / 2` for every unit complex number
`‖w‖ = 1`. -/
theorem norm_half_one_add_sq_of_unit {w : ℂ} (hw : ‖w‖ = 1) :
    ‖(1 + w) / 2‖ ^ 2 = (1 + w.re) / 2 := by
  have hnsq : Complex.normSq w = 1 := by
    rw [Complex.normSq_eq_norm_sq, hw, one_pow]
  have hre : w.re ^ 2 + w.im ^ 2 = 1 := by
    have := Complex.normSq_apply w
    rw [hnsq] at this
    nlinarith
  have h1 : ‖(1 + w) / 2‖ ^ 2 = Complex.normSq ((1 + w) / 2) := (Complex.normSq_eq_norm_sq _).symm
  rw [h1, map_div₀, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add,
    Complex.normSq_ofNat]
  nlinarith

/-- Cosine bound for a single nonzero residue modulo `m ≥ 2`:
`‖(1 + ω_m^a) / 2‖ ≤ cos(π / m)`, with `0 ≤ cos(π / m) < 1`. -/
theorem half_one_add_modRoot_norm_le_cos {m : Nat} (hm : 2 ≤ m) {a : ZMod m} (ha : a ≠ 0) :
    ‖(1 + (modRoot m) ^ a.val) / 2‖ ≤ Real.cos (Real.pi / (m : ℝ)) ∧
    0 ≤ Real.cos (Real.pi / (m : ℝ)) ∧
    Real.cos (Real.pi / (m : ℝ)) < 1 := by
  have : NeZero m := ⟨by omega⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hdiv_pos : 0 < Real.pi / (m : ℝ) := div_pos hpi_pos hm_pos
  have hdiv_le_half : Real.pi / (m : ℝ) ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left (le_of_lt hpi_pos) (by norm_num) hm2
  have hcos_nonneg : 0 ≤ Real.cos (Real.pi / (m : ℝ)) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, hdiv_le_half⟩
  have hcos_lt_one : Real.cos (Real.pi / (m : ℝ)) < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, le_of_lt hpi_pos⟩
      ⟨le_of_lt hdiv_pos, by linarith⟩ hdiv_pos
  have hav_pos : 1 ≤ a.val := by
    have hne0 : a.val ≠ 0 := fun h0 => ha ((ZMod.val_eq_zero a).mp h0)
    omega
  have hav_lt : a.val < m := ZMod.val_lt a
  have hre_val : ((modRoot m) ^ a.val).re = Real.cos (2 * Real.pi * (a.val : ℝ) / (m : ℝ)) := by
    rw [modRoot_pow]
    have harg : (a.val : ℂ) * (2 * Real.pi * Complex.I / (m : ℂ)) =
        (((2 * Real.pi * (a.val : ℝ) / (m : ℝ)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I_re]
  have hcos_le : Real.cos (2 * Real.pi * (a.val : ℝ) / (m : ℝ)) ≤
      Real.cos (2 * Real.pi / (m : ℝ)) := by
    by_cases hhalf : 2 * a.val ≤ m
    · apply Real.cos_le_cos_of_nonneg_of_le_pi
      · positivity
      · have hle : (2 * (a.val : ℝ)) ≤ (m : ℝ) := by exact_mod_cast hhalf
        rw [div_le_iff₀ hm_pos]
        nlinarith
      · have h1 : (1 : ℝ) ≤ (a.val : ℝ) := by exact_mod_cast hav_pos
        apply div_le_div_of_nonneg_right _ (le_of_lt hm_pos)
        nlinarith
    · have hgt : m < 2 * a.val := Nat.lt_of_not_ge hhalf
      have hcomp_pos : 1 ≤ m - a.val := by omega
      have hcomp_half : 2 * (m - a.val) ≤ m := by omega
      have hsym : Real.cos (2 * Real.pi * (a.val : ℝ) / (m : ℝ)) =
          Real.cos (2 * Real.pi * ((m - a.val : Nat) : ℝ) / (m : ℝ)) := by
        have hcast : ((m - a.val : Nat) : ℝ) = (m : ℝ) - (a.val : ℝ) :=
          Nat.cast_sub (le_of_lt hav_lt)
        rw [hcast]
        have heq : 2 * Real.pi * ((m : ℝ) - (a.val : ℝ)) / (m : ℝ) =
            2 * Real.pi - 2 * Real.pi * (a.val : ℝ) / (m : ℝ) := by
          field_simp [ne_of_gt hm_pos]
        rw [heq, Real.cos_two_pi_sub]
      rw [hsym]
      apply Real.cos_le_cos_of_nonneg_of_le_pi
      · positivity
      · have hle : (2 * ((m - a.val : Nat) : ℝ)) ≤ (m : ℝ) := by exact_mod_cast hcomp_half
        rw [div_le_iff₀ hm_pos]
        nlinarith
      · have h1 : (1 : ℝ) ≤ ((m - a.val : Nat) : ℝ) := by exact_mod_cast hcomp_pos
        apply div_le_div_of_nonneg_right _ (le_of_lt hm_pos)
        nlinarith
  have hunit : ‖(modRoot m) ^ a.val‖ = 1 := by rw [norm_pow, modRoot_norm, one_pow]
  have hsq : ‖(1 + (modRoot m) ^ a.val) / 2‖ ^ 2 ≤ (Real.cos (Real.pi / (m : ℝ))) ^ 2 := by
    rw [norm_half_one_add_sq_of_unit hunit, hre_val]
    have hdouble : (Real.cos (Real.pi / (m : ℝ))) ^ 2 =
        (1 + Real.cos (2 * Real.pi / (m : ℝ))) / 2 := by
      have h2 : 2 * Real.pi / (m : ℝ) = 2 * (Real.pi / (m : ℝ)) := by ring
      rw [h2, Real.cos_two_mul]
      ring
    rw [hdouble]
    linarith
  have hle : ‖(1 + (modRoot m) ^ a.val) / 2‖ ≤ Real.cos (Real.pi / (m : ℝ)) := by
    nlinarith [norm_nonneg ((1 + (modRoot m) ^ a.val) / 2), hcos_nonneg]
  exact ⟨hle, hcos_nonneg, hcos_lt_one⟩

/-- Peel coordinate `i : Fin (n + 1)` from `P : ZModMLPoly m (n + 1)` into `(A, B)` where
`P(x) = A(x_{-i}) + x_i · B(x_{-i})`. -/
def peelCoordPoly {m n : Nat} (i : Fin (n + 1)) (P : ZModMLPoly m (n + 1)) :
    ZModMLPoly m n × ZModMLPoly m n :=
  (fun S => P (S.map i.succAboveEmb), fun S => P (insert i (S.map i.succAboveEmb)))

/-- Exact evaluation decomposition of `peelCoordPoly`:
`P(x) = A(x ∘ i.succAbove) + (if x i then B(x ∘ i.succAbove) else 0)`. -/
theorem peelCoordPoly_evalBool {m n : Nat} (i : Fin (n + 1)) (P : ZModMLPoly m (n + 1))
    (x : Fin (n + 1) → Bool) :
    P.evalBool x = (peelCoordPoly i P).1.evalBool (x ∘ i.succAbove) +
      if x i = true then (peelCoordPoly i P).2.evalBool (x ∘ i.succAbove) else 0 := by
  let S₀ : Finset (Finset (Fin (n + 1))) := Finset.univ.filter (fun S => i ∉ S)
  let S₁ : Finset (Finset (Fin (n + 1))) := Finset.univ.filter (fun S => i ∈ S)
  have hsplit : ∑ S : Finset (Fin (n + 1)), P S * ∏ k ∈ S, MultilinearPoly.boolVecToRing x k =
      (∑ S ∈ S₀, P S * ∏ k ∈ S, MultilinearPoly.boolVecToRing x k) +
      (∑ S ∈ S₁, P S * ∏ k ∈ S, MultilinearPoly.boolVecToRing x k) := by
    have hu : S₀ ∪ S₁ = Finset.univ := by
      ext S; simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have hd : Disjoint S₀ S₁ := by
      rw [Finset.disjoint_left]
      intro S h0 h1
      exact (Finset.mem_filter.mp h0).2 (Finset.mem_filter.mp h1).2
    rw [← Finset.sum_union hd, hu]
  have hS0 : (∑ S ∈ S₀, P S * ∏ k ∈ S, MultilinearPoly.boolVecToRing x k) =
      (peelCoordPoly i P).1.evalBool (x ∘ i.succAbove) := by
    dsimp only [ZModMLPoly.evalBool, peelCoordPoly, MultilinearPoly.eval]
    symm
    refine Finset.sum_bij (fun T _ => T.map i.succAboveEmb) ?_ ?_ ?_ ?_
    · intro T _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro hi
      obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hi
      exact Fin.succAbove_ne i j hj
    · intro T₁ _ T₂ _ heq
      exact Finset.map_injective i.succAboveEmb heq
    · intro S hS
      have hni : i ∉ S := (Finset.mem_filter.mp hS).2
      refine ⟨Finset.univ.filter (fun j : Fin n => i.succAbove j ∈ S), Finset.mem_univ _, ?_⟩
      ext k
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.succAboveEmb_apply]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact hj
      · intro hk
        have hne : k ≠ i := fun h => hni (h ▸ hk)
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
        exact ⟨j, hk, rfl⟩
    · intro T _
      congr 1
      rw [Finset.prod_map]
      rfl
  have hS1 : (∑ S ∈ S₁, P S * ∏ k ∈ S, MultilinearPoly.boolVecToRing x k) =
      if x i = true then (peelCoordPoly i P).2.evalBool (x ∘ i.succAbove) else 0 := by
    cases hxi : x i with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine Finset.sum_eq_zero fun S hS => ?_
        have hiS : i ∈ S := (Finset.mem_filter.mp hS).2
        have hprod0 : (∏ k ∈ S, MultilinearPoly.boolVecToRing (R := ZMod m) x k) = 0 :=
          Finset.prod_eq_zero hiS (by
            simp [MultilinearPoly.boolVecToRing, MultilinearPoly.boolToRing, hxi])
        rw [hprod0, mul_zero]
    | true =>
        simp only [↓reduceIte]
        dsimp only [ZModMLPoly.evalBool, peelCoordPoly, MultilinearPoly.eval]
        symm
        refine Finset.sum_bij (fun T _ => insert i (T.map i.succAboveEmb)) ?_ ?_ ?_ ?_
        · intro T _
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self i _⟩
        · intro T₁ _ T₂ _ heq
          have h1 : i ∉ T₁.map i.succAboveEmb := by
            intro hi; obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hi; exact Fin.succAbove_ne i j hj
          have h2 : i ∉ T₂.map i.succAboveEmb := by
            intro hi; obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hi; exact Fin.succAbove_ne i j hj
          have her : (insert i (T₁.map i.succAboveEmb)).erase i =
              (insert i (T₂.map i.succAboveEmb)).erase i := congrArg (·.erase i) heq
          rw [Finset.erase_insert h1, Finset.erase_insert h2] at her
          exact Finset.map_injective i.succAboveEmb her
        · intro S hS
          have hiS : i ∈ S := (Finset.mem_filter.mp hS).2
          refine ⟨Finset.univ.filter (fun j : Fin n => i.succAbove j ∈ S), Finset.mem_univ _, ?_⟩
          ext k
          simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
            true_and, Fin.succAboveEmb_apply]
          constructor
          · rintro (rfl | ⟨j, hj, rfl⟩)
            · exact hiS
            · exact hj
          · intro hk
            by_cases hki : k = i
            · exact Or.inl hki
            · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
              exact Or.inr ⟨j, hk, rfl⟩
        · intro T _
          have hni : i ∉ T.map i.succAboveEmb := by
            intro hi; obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hi; exact Fin.succAbove_ne i j hj
          rw [Finset.prod_insert hni, Finset.prod_map]
          have h1 : MultilinearPoly.boolVecToRing (R := ZMod m) x i = 1 := by
            simp [MultilinearPoly.boolVecToRing, MultilinearPoly.boolToRing, hxi]
          rw [h1, one_mul]
          rfl
  dsimp only [ZModMLPoly.evalBool, MultilinearPoly.eval]
  rw [hsplit, hS0, hS1]
  rfl

/-- Degree drop on the `x_i`-coefficient polynomial `(peelCoordPoly i P).2`. -/
theorem peelCoordPoly_snd_degLe {m n d : Nat} (i : Fin (n + 1)) {P : ZModMLPoly m (n + 1)}
    (hP : P.degLe (d + 1)) : (peelCoordPoly i P).2.degLe d := by
  intro S hS
  dsimp only [peelCoordPoly]
  have hni : i ∉ S.map i.succAboveEmb := by
    intro hi; obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hi; exact Fin.succAbove_ne i j hj
  have hcard : (insert i (S.map i.succAboveEmb)).card = S.card + 1 := by
    rw [Finset.card_insert_of_notMem hni, Finset.card_map]
  exact hP _ (by omega)

/-- Degree preservation on the `x_i`-free part `(peelCoordPoly i P).1`. -/
theorem peelCoordPoly_fst_degLe {m n d : Nat} (i : Fin (n + 1)) {P : ZModMLPoly m (n + 1)}
    (hP : P.degLe d) : (peelCoordPoly i P).1.degLe d := by
  intro S hS
  dsimp only [peelCoordPoly]
  have hcard : (S.map i.succAboveEmb).card = S.card := Finset.card_map _
  exact hP _ (by omega)

/-- Sum over `Fin (n + 1) → Bool` splits by coordinate `i` into `(u : Fin n → Bool) × Bool`. -/
private theorem sum_fin_succ_bool {α : Type*} [AddCommMonoid α] {n : Nat} (i : Fin (n + 1))
    (f : (Fin (n + 1) → Bool) → α) :
    (∑ x : Fin (n + 1) → Bool, f x) =
      ∑ u : Fin n → Bool, (f (Fin.insertNth i false u) + f (Fin.insertNth i true u)) := by
  let e : ((Fin n → Bool) × Bool) ≃ (Fin (n + 1) → Bool) :=
    { toFun := fun p => Fin.insertNth i p.2 p.1
      invFun := fun x => (x ∘ i.succAbove, x i)
      left_inv := fun ⟨u, b⟩ => by
        ext k
        · simp
        · simp
      right_inv := fun x => by
        funext k
        refine Fin.succAboveCases (i := i) ?_ ?_ k
        · simp
        · intro j; simp }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Fintype.sum_bool, add_comm]
  rfl

/-- Exact expectation decomposition along coordinate `i`:
`expBias P = 2^{-n} · ∑_u ω_m^{A(u)} · (1 + ω_m^{B(u)}) / 2`. -/
theorem expBias_peel_eq {m n : Nat} (hm : 1 ≤ m) (i : Fin (n + 1)) (P : ZModMLPoly m (n + 1)) :
    expBias P = ((2 : ℂ) ^ n)⁻¹ *
      ∑ u : Fin n → Bool,
        complexExpEval (peelCoordPoly i P).1 u *
          ((1 + complexExpEval (peelCoordPoly i P).2 u) / 2) := by
  dsimp only [expBias]
  rw [sum_fin_succ_bool i]
  have hterm : ∀ u : Fin n → Bool,
      complexExpEval P (Fin.insertNth i false u) + complexExpEval P (Fin.insertNth i true u) =
      2 * (complexExpEval (peelCoordPoly i P).1 u *
        ((1 + complexExpEval (peelCoordPoly i P).2 u) / 2)) := by
    intro u
    have hcompF : Fin.insertNth i false u ∘ i.succAbove = u := by
      funext j; simp
    have hcompT : Fin.insertNth i true u ∘ i.succAbove = u := by
      funext j; simp
    have hF : P.evalBool (Fin.insertNth i false u) = (peelCoordPoly i P).1.evalBool u := by
      rw [peelCoordPoly_evalBool i, hcompF, Fin.insertNth_apply_same]; simp
    have hT : P.evalBool (Fin.insertNth i true u) =
        (peelCoordPoly i P).1.evalBool u + (peelCoordPoly i P).2.evalBool u := by
      rw [peelCoordPoly_evalBool i, hcompT, Fin.insertNth_apply_same]; simp
    dsimp only [complexExpEval]
    rw [hF, hT, modRoot_zmod_add hm]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [pow_succ, mul_inv]
  ring

/-- **Weyl-Differencing / Cauchy–Schwarz Variable-Peeling Inequality (`expBias_weyl_step`):**
For EVERY modulus `m ≥ 1`, coordinate `i : Fin (n + 1)`, and `P : ZModMLPoly m (n + 1)`:
`‖expBias P‖ ^ 2 ≤ (1 + ‖expBias (peelCoordPoly i P).2‖) / 2`. -/
theorem expBias_weyl_step {m n : Nat} (hm : 1 ≤ m) (i : Fin (n + 1)) (P : ZModMLPoly m (n + 1)) :
    ‖expBias P‖ ^ 2 ≤ (1 + ‖expBias (peelCoordPoly i P).2‖) / 2 := by
  let B := (peelCoordPoly i P).2
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  have hcard : ((Finset.univ : Finset (Fin n → Bool)).card : ℝ) = (2 : ℝ) ^ n := by
    simp [Fintype.card_pi, Fintype.card_bool]
  have htri : ‖expBias P‖ ≤
      ((2 : ℝ) ^ n)⁻¹ * ∑ u : Fin n → Bool, ‖(1 + complexExpEval B u) / 2‖ := by
    rw [expBias_peel_eq hm i P, norm_mul, norm_inv, norm_pow, Complex.norm_ofNat]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (le_of_lt hpos))
    calc
      ‖∑ u : Fin n → Bool, complexExpEval (peelCoordPoly i P).1 u *
          ((1 + complexExpEval B u) / 2)‖
        ≤ ∑ u : Fin n → Bool,
            ‖complexExpEval (peelCoordPoly i P).1 u * ((1 + complexExpEval B u) / 2)‖ :=
          norm_sum_le _ _
      _ = ∑ u : Fin n → Bool, ‖(1 + complexExpEval B u) / 2‖ := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [norm_mul, complexExpEval_norm, one_mul]
  have hcs : (∑ u : Fin n → Bool, ‖(1 + complexExpEval B u) / 2‖) ^ 2 ≤
      (2 : ℝ) ^ n * ∑ u : Fin n → Bool, ‖(1 + complexExpEval B u) / 2‖ ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n → Bool)))
      (f := fun u => ‖(1 + complexExpEval B u) / 2‖)
    simpa [hcard] using h
  have hsq_avg : ‖expBias P‖ ^ 2 ≤
      ((2 : ℝ) ^ n)⁻¹ * ∑ u : Fin n → Bool, ‖(1 + complexExpEval B u) / 2‖ ^ 2 := by
    have h1 : ‖expBias P‖ ^ 2 ≤
        (((2 : ℝ) ^ n)⁻¹ * ∑ u : Fin n → Bool, ‖(1 + complexExpEval B u) / 2‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    calc
      ‖expBias P‖ ^ 2
        ≤ (((2 : ℝ) ^ n)⁻¹) ^ 2 * (∑ u : Fin n → Bool, ‖(1 + complexExpEval B u) / 2‖) ^ 2 := by
            simpa [mul_pow] using h1
      _ ≤ (((2 : ℝ) ^ n)⁻¹) ^ 2 *
            ((2 : ℝ) ^ n * ∑ u : Fin n → Bool, ‖(1 + complexExpEval B u) / 2‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = ((2 : ℝ) ^ n)⁻¹ * ∑ u : Fin n → Bool, ‖(1 + complexExpEval B u) / 2‖ ^ 2 := by
            field_simp [ne_of_gt hpos]
  have hre_sum : ((2 : ℝ) ^ n)⁻¹ * ∑ u : Fin n → Bool, ‖(1 + complexExpEval B u) / 2‖ ^ 2 =
      (1 + (expBias B).re) / 2 := by
    have hterm : ∀ u : Fin n → Bool,
        ‖(1 + complexExpEval B u) / 2‖ ^ 2 = (1 + (complexExpEval B u).re) / 2 := fun u =>
      norm_half_one_add_sq_of_unit (complexExpEval_norm B u)
    simp_rw [hterm, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib]
    have hones : (∑ _u : Fin n → Bool, (1 : ℝ)) = (2 : ℝ) ^ n := by
      simp [Fintype.card_pi, Fintype.card_bool]
    have hbias_re : (expBias B).re = ((2 : ℝ) ^ n)⁻¹ * ∑ u : Fin n → Bool, (complexExpEval B u).re := by
      dsimp only [expBias]
      have hcast : ((2 : ℂ) ^ n)⁻¹ = ((((2 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.re_ofReal_mul, Complex.re_sum]
    rw [hones, hbias_re]
    field_simp [ne_of_gt hpos]
  have hre_le : (expBias B).re ≤ ‖expBias B‖ := Complex.re_le_norm (expBias B)
  linarith

/-- Exact product formula for linear (`degLe 1`) polynomials modulo `m ≥ 1`:
`expBias P = ω_m^{P ∅} · ∏_i (1 + ω_m^{P {i}}) / 2`. -/
theorem expBias_linear_product {m : Nat} (hm : 1 ≤ m) :
    ∀ {n : Nat} (P : ZModMLPoly m n), P.degLe 1 →
      expBias P = (modRoot m) ^ (P ∅).val *
        ∏ i : Fin n, ((1 + (modRoot m) ^ (P {i}).val) / 2)
  | 0, P, _ => by
      dsimp only [expBias]
      have huniv : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
        ext x
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        funext i; exact Fin.elim0 i
      have hev : P.evalBool Fin.elim0 = P ∅ := by
        dsimp only [ZModMLPoly.evalBool, MultilinearPoly.eval]
        rw [Finset.sum_eq_single ∅]
        · simp
        · intro S _ hne
          obtain ⟨i, _⟩ := Finset.nonempty_iff_ne_empty.mpr hne
          exact Fin.elim0 i
        · intro h; exact absurd (Finset.mem_univ ∅) h
      have hprod1 : (∏ i : Fin 0, ((1 + (modRoot m) ^ (P {i}).val) / 2)) = 1 :=
        Finset.prod_eq_one fun i _ => Fin.elim0 i
      rw [huniv, Finset.sum_singleton, pow_zero, inv_one, one_mul, hprod1, mul_one]
      simp [complexExpEval, hev]
  | n + 1, P, hdeg => by
      let i0 : Fin (n + 1) := 0
      let A := (peelCoordPoly i0 P).1
      let B := (peelCoordPoly i0 P).2
      have hA_deg : A.degLe 1 := peelCoordPoly_fst_degLe i0 hdeg
      have hB_deg : B.degLe 0 := peelCoordPoly_snd_degLe i0 hdeg
      have hB_const : ∀ u : Fin n → Bool, B.evalBool u = P {i0} := by
        intro u
        dsimp only [ZModMLPoly.evalBool, MultilinearPoly.eval]
        rw [Finset.sum_eq_single ∅]
        · simp [B, peelCoordPoly]
        · intro S _ hne
          rw [hB_deg S (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)), zero_mul]
        · intro h; exact absurd (Finset.mem_univ ∅) h
      have hpeel := expBias_peel_eq hm i0 P
      have hconst_factor : ∀ u : Fin n → Bool,
          complexExpEval B u = (modRoot m) ^ (P {i0}).val := fun u => by
        dsimp only [complexExpEval]
        rw [hB_const u]
      have hpeel' : expBias P = expBias A * ((1 + (modRoot m) ^ (P {i0}).val) / 2) := by
        rw [hpeel]
        have hcf : ∀ u : Fin n → Bool,
            complexExpEval (peelCoordPoly i0 P).2 u = (modRoot m) ^ (P {i0}).val := hconst_factor
        simp_rw [hcf]
        rw [← Finset.sum_mul, ← mul_assoc]
        rfl
      rw [hpeel', expBias_linear_product hm A hA_deg]
      have hAempty : A ∅ = P ∅ := by simp [A, peelCoordPoly]
      have hAsing : ∀ j : Fin n, A {j} = P {i0.succAbove j} := fun j => by
        simp only [A, peelCoordPoly, Finset.map_singleton, Fin.succAboveEmb_apply]
      rw [hAempty, Fin.prod_univ_succ]
      have hprod : (∏ j : Fin n, ((1 + (modRoot m) ^ (A {j}).val) / 2)) =
          ∏ j : Fin n, ((1 + (modRoot m) ^ (P {j.succ}).val) / 2) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [hAsing j]
        rfl
      rw [hprod]
      ring

private theorem real_prod_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
      have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a t)
      have hft : 0 ≤ ∏ i ∈ t, f i :=
        Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hgt : ∏ i ∈ t, f i ≤ ∏ i ∈ t, g i :=
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
      exact mul_le_mul hga hgt hft (le_trans hfa hga)

/-- Exponential bias decay for linear polynomials: if `P : ZModMLPoly m n` (`m ≥ 2`) has `degLe 1`,
then `‖expBias P‖ ≤ (cos(π / m)) ^ k` where `k = |{i | P {i} ≠ 0}|`. -/
theorem expBias_linear_norm_bound {m n : Nat} (hm : 2 ≤ m) {P : ZModMLPoly m n} (hdeg : P.degLe 1) :
    ‖expBias P‖ ≤ (Real.cos (Real.pi / (m : ℝ))) ^
      (Finset.univ.filter fun i : Fin n => P {i} ≠ 0).card := by
  have hm1 : 1 ≤ m := by omega
  rw [expBias_linear_product hm1 P hdeg, norm_mul, norm_pow, modRoot_norm, one_pow, one_mul,
    norm_prod]
  let nz : Finset (Fin n) := Finset.univ.filter fun i : Fin n => P {i} ≠ 0
  have hsplit : (∏ i : Fin n, ‖(1 + (modRoot m) ^ (P {i}).val) / 2‖) =
      (∏ i ∈ nz, ‖(1 + (modRoot m) ^ (P {i}).val) / 2‖) *
      (∏ i ∈ nzᶜ, ‖(1 + (modRoot m) ^ (P {i}).val) / 2‖) :=
    (Finset.prod_mul_prod_compl nz _).symm
  rw [hsplit]
  have hcompl : (∏ i ∈ nzᶜ, ‖(1 + (modRoot m) ^ (P {i}).val) / 2‖) = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    have h0 : P {i} = 0 := by
      have hnot : i ∉ nz := Finset.mem_compl.mp hi
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
    rw [h0, ZMod.val_zero, pow_zero]
    norm_num
  rw [hcompl, mul_one]
  calc
    ∏ i ∈ nz, ‖(1 + (modRoot m) ^ (P {i}).val) / 2‖
      ≤ ∏ _i ∈ nz, Real.cos (Real.pi / (m : ℝ)) :=
        real_prod_le_prod nz _ _ (fun i _ => norm_nonneg _) fun i hi =>
          (half_one_add_modRoot_norm_le_cos hm (Finset.mem_filter.mp hi).2).1
    _ = (Real.cos (Real.pi / (m : ℝ))) ^ nz.card := Finset.prod_const _

/-- **Barrington–Straubing Weyl-Differencing Bias Bound (`expBias_nonconstant_degree_bound`):**
For EVERY modulus `m ≥ 2`, degree `d ≥ 1`, and non-constant polynomial `P : ZModMLPoly m n`
(`∃ S, S.Nonempty ∧ P S ≠ 0`) with `P.degLe d`:
`‖expBias P‖ ≤ 1 - (1 - cos(π / m)) / 4 ^ (d - 1)`. -/
theorem expBias_nonconstant_degree_bound {m : Nat} (hm : 2 ≤ m) :
    ∀ (d : Nat), 1 ≤ d → ∀ {n : Nat} (P : ZModMLPoly m n), P.degLe d →
      (∃ S : Finset (Fin n), S.Nonempty ∧ P S ≠ 0) →
      ‖expBias P‖ ≤ 1 - (1 - Real.cos (Real.pi / (m : ℝ))) / (4 : ℝ) ^ (d - 1)
  | 0, hd, _, _, _, _ => by omega
  | 1, _, n, P, hdeg, ⟨S, hSne, hPS⟩ => by
      have hcard_le : S.card ≤ 1 := by
        by_contra hlt
        exact hPS (hdeg S (Nat.lt_of_not_ge hlt))
      have hcard1 : S.card = 1 := le_antisymm hcard_le (Finset.Nonempty.card_pos hSne)
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard1
      have hnz : 1 ≤ (Finset.univ.filter fun j : Fin n => P {j} ≠ 0).card :=
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hPS⟩⟩
      have hcos_bounds : 0 ≤ Real.cos (Real.pi / (m : ℝ)) ∧ Real.cos (Real.pi / (m : ℝ)) < 1 := by
        have h1ne : (1 : ZMod m) ≠ 0 := zmod_one_ne_zero hm
        have h := half_one_add_modRoot_norm_le_cos hm h1ne
        exact ⟨h.2.1, h.2.2⟩
      have hpow : (Real.cos (Real.pi / (m : ℝ))) ^
          (Finset.univ.filter fun j : Fin n => P {j} ≠ 0).card ≤ Real.cos (Real.pi / (m : ℝ)) := by
        calc
          (Real.cos (Real.pi / (m : ℝ))) ^
              (Finset.univ.filter fun j : Fin n => P {j} ≠ 0).card
            ≤ (Real.cos (Real.pi / (m : ℝ))) ^ 1 :=
              pow_le_pow_of_le_one hcos_bounds.1 (le_of_lt hcos_bounds.2) hnz
          _ = Real.cos (Real.pi / (m : ℝ)) := pow_one _
      have hlin := expBias_linear_norm_bound hm hdeg
      simp only [Nat.sub_self, pow_zero, div_one]
      linarith
  | d + 2, _, n, P, hdeg, hnc => by
      have hcos_lt : Real.cos (Real.pi / (m : ℝ)) < 1 := by
        exact (half_one_add_modRoot_norm_le_cos hm (zmod_one_ne_zero hm)).2.2
      by_cases hlow : P.degLe (d + 1)
      · have hih := expBias_nonconstant_degree_bound hm (d + 1) (by omega) P hlow hnc
        have hd0 : d + 1 - 1 = d := by omega
        have hd1 : d + 2 - 1 = d + 1 := by omega
        rw [hd0] at hih
        rw [hd1]
        have hgap : 0 < 1 - Real.cos (Real.pi / (m : ℝ)) := by linarith
        have hpow_le : (4 : ℝ) ^ d ≤ (4 : ℝ) ^ (d + 1) := by
          rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) d]
        have hdiv_le : (1 - Real.cos (Real.pi / (m : ℝ))) / (4 : ℝ) ^ (d + 1) ≤
            (1 - Real.cos (Real.pi / (m : ℝ))) / (4 : ℝ) ^ d :=
          div_le_div_of_nonneg_left (le_of_lt hgap) (pow_pos (by norm_num) d) hpow_le
        linarith
      · dsimp only [MultilinearPoly.degLe] at hlow
        push Not at hlow
        obtain ⟨S, hSgt, hPS⟩ := hlow
        have hScard_le : S.card ≤ d + 2 := by
          by_contra hlt
          exact hPS (hdeg S (Nat.lt_of_not_ge hlt))
        have hScard : S.card = d + 2 := by omega
        have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨i, hiS⟩ := hSne
        cases n with
        | zero => exact Fin.elim0 i
        | succ n' =>
            let B := (peelCoordPoly i P).2
            have hBdeg : B.degLe (d + 1) := peelCoordPoly_snd_degLe i hdeg
            let T : Finset (Fin n') := Finset.univ.filter fun j : Fin n' => i.succAbove j ∈ S
            have hTins : insert i (T.map i.succAboveEmb) = S := by
              ext k
              simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
                true_and, Fin.succAboveEmb_apply, T]
              constructor
              · rintro (rfl | ⟨j, hj, rfl⟩)
                · exact hiS
                · exact hj
              · intro hk
                by_cases hki : k = i
                · exact Or.inl hki
                · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
                  exact Or.inr ⟨j, hk, rfl⟩
            have hBT : B T ≠ 0 := by
              dsimp only [B, peelCoordPoly]
              rwa [hTins]
            have hTcard : T.card = d + 1 := by
              have hni : i ∉ T.map i.succAboveEmb := by
                intro hi; obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hi; exact Fin.succAbove_ne i j hj
              have hc := congrArg Finset.card hTins
              rw [Finset.card_insert_of_notMem hni, Finset.card_map, hScard] at hc
              omega
            have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
            have hih := expBias_nonconstant_degree_bound hm (d + 1) (by omega) B hBdeg ⟨T, hTne, hBT⟩
            have hweyl := expBias_weyl_step (by omega : 1 ≤ m) i P
            have hnorm1 : ‖expBias P‖ ≤ 1 := expBias_norm_le_one P
            have hnorm0 : 0 ≤ ‖expBias P‖ := norm_nonneg _
            have hsq_gap : 1 - ‖expBias P‖ ^ 2 ≤ 2 * (1 - ‖expBias P‖) := by nlinarith
            have h4 : (4 : ℝ) ^ (d + 1) = 4 * (4 : ℝ) ^ d := by rw [pow_succ]; ring
            have hstep : 1 - ‖expBias P‖ ^ 2 ≥
                (1 - Real.cos (Real.pi / (m : ℝ))) / (2 * (4 : ℝ) ^ d) := by
              have h1 : (1 + ‖expBias B‖) / 2 ≤
                  1 - (1 - Real.cos (Real.pi / (m : ℝ))) / (2 * (4 : ℝ) ^ d) := by
                have hd0 : (d + 1 - 1) = d := by omega
                rw [hd0] at hih
                ring_nf at hih ⊢
                linarith
              linarith
            have hdiv4 : (1 - Real.cos (Real.pi / (m : ℝ))) / (4 : ℝ) ^ (d + 1) =
                ((1 - Real.cos (Real.pi / (m : ℝ))) / (2 * (4 : ℝ) ^ d)) / 2 := by
              rw [h4]; ring
            have hd2 : d + 2 - 1 = d + 1 := by omega
            rw [hd2, hdiv4]
            linarith

/-- **Complex-Exponential Anti-Concentration Over `ZMod m` (`poly_constant_fraction_upper_bound`):**
Every non-constant polynomial `P : ZModMLPoly m n` (`m ≥ 2`, `P.degLe d`, `d ≥ 1`) disagrees with
every constant `c : ZMod m` on at least `((1 - cos(π / m)) / (2 * 4^{d - 1})) * 2^n` Boolean
inputs. -/
theorem poly_constant_fraction_upper_bound {m n d : Nat} (hm : 2 ≤ m) (hd : 1 ≤ d)
    {P : ZModMLPoly m n} (hdeg : P.degLe d)
    (hnc : ∃ S : Finset (Fin n), S.Nonempty ∧ P S ≠ 0) (c : ZMod m) :
    ((1 - Real.cos (Real.pi / (m : ℝ))) / (2 * (4 : ℝ) ^ (d - 1))) * (2 : ℝ) ^ n ≤
      ((Finset.univ.filter fun x : Fin n → Bool => P.evalBool x ≠ c).card : ℝ) := by
  have hm1 : 1 ≤ m := by omega
  let Dset : Finset (Fin n → Bool) := Finset.univ.filter fun x : Fin n → Bool => P.evalBool x ≠ c
  let w0 : ℂ := (modRoot m) ^ c.val
  have hw0_norm : ‖w0‖ = 1 := by dsimp only [w0]; rw [norm_pow, modRoot_norm, one_pow]
  have hdiff_norm : ‖expBias P - w0‖ ≤ 2 * (Dset.card : ℝ) / (2 : ℝ) ^ n := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
    have hcard : ((Finset.univ : Finset (Fin n → Bool)).card : ℂ) = (2 : ℂ) ^ n := by
      simp [Fintype.card_pi, Fintype.card_bool]
    have hrew : expBias P - w0 =
        ((2 : ℂ) ^ n)⁻¹ * ∑ x : Fin n → Bool, (complexExpEval P x - w0) := by
      dsimp only [expBias]
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, mul_sub]
      have hne : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
      field_simp [hne]
    rw [hrew, norm_mul, norm_inv, norm_pow, Complex.norm_ofNat]
    have hsum_le : ‖∑ x : Fin n → Bool, (complexExpEval P x - w0)‖ ≤ 2 * (Dset.card : ℝ) := by
      calc
        ‖∑ x : Fin n → Bool, (complexExpEval P x - w0)‖
          ≤ ∑ x : Fin n → Bool, ‖complexExpEval P x - w0‖ := norm_sum_le _ _
        _ = ∑ x ∈ Dset, ‖complexExpEval P x - w0‖ := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun x _ hnot => ?_
            have hPc : P.evalBool x = c := by
              by_contra hne
              exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne⟩)
            simp [complexExpEval, w0, hPc]
        _ ≤ ∑ _x ∈ Dset, (2 : ℝ) := by
            refine Finset.sum_le_sum fun x _ => ?_
            calc
              ‖complexExpEval P x - w0‖ ≤ ‖complexExpEval P x‖ + ‖w0‖ := norm_sub_le _ _
              _ = 2 := by rw [complexExpEval_norm, hw0_norm]; norm_num
        _ = 2 * (Dset.card : ℝ) := by simp [mul_comm]
    calc
      ((2 : ℝ) ^ n)⁻¹ * ‖∑ x : Fin n → Bool, (complexExpEval P x - w0)‖
        ≤ ((2 : ℝ) ^ n)⁻¹ * (2 * (Dset.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (le_of_lt hpos))
      _ = 2 * (Dset.card : ℝ) / (2 : ℝ) ^ n := by ring
  have hrev : 1 - ‖expBias P‖ ≤ ‖expBias P - w0‖ := by
    have h1 := norm_sub_norm_le w0 (expBias P)
    rw [hw0_norm, norm_sub_rev] at h1
    exact h1
  have hbias := expBias_nonconstant_degree_bound hm d hd P hdeg hnc
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  have hfrac : (1 - Real.cos (Real.pi / (m : ℝ))) / (4 : ℝ) ^ (d - 1) ≤
      2 * (Dset.card : ℝ) / (2 : ℝ) ^ n := by linarith
  have hdiv : (1 - Real.cos (Real.pi / (m : ℝ))) / (2 * (4 : ℝ) ^ (d - 1)) ≤
      (Dset.card : ℝ) / (2 : ℝ) ^ n := by
    calc
      (1 - Real.cos (Real.pi / (m : ℝ))) / (2 * (4 : ℝ) ^ (d - 1))
        = ((1 - Real.cos (Real.pi / (m : ℝ))) / (4 : ℝ) ^ (d - 1)) / 2 := by ring
      _ ≤ (2 * (Dset.card : ℝ) / (2 : ℝ) ^ n) / 2 := by linarith
      _ = (Dset.card : ℝ) / (2 : ℝ) ^ n := by ring
  exact (le_div_iff₀ hpos).mp hdiv

/-- **Blockwise Exponential-Sum Product Decay (`expBias_disjoint_blocks_product`):**
Given `k` independent polynomials `Ps : Fin k → ZModMLPoly m b` acting on disjoint `b`-bit blocks,
the joint expectation `𝔼_{x : Fin k → Fin b → Bool} [ω_m^{∑_j P_j(x_j)}]` factors as the exact
product `∏_j expBias (P_j)`, hence decays exponentially as
`(1 - (1 - cos(π / m)) / 4^{d - 1}) ^ k` whenever every `P_j` is non-constant of degree `≤ d`. -/
theorem expBias_disjoint_blocks_product {m k b d : Nat} (hm : 2 ≤ m) (hd : 1 ≤ d)
    (Ps : Fin k → ZModMLPoly m b)
    (hdeg : ∀ j : Fin k, (Ps j).degLe d)
    (hnc : ∀ j : Fin k, ∃ S : Finset (Fin b), S.Nonempty ∧ Ps j S ≠ 0) :
    (((2 : ℂ) ^ (k * b))⁻¹ *
        ∑ x : Fin k → Fin b → Bool, (modRoot m) ^ (∑ j : Fin k, (Ps j).evalBool (x j)).val) =
      ∏ j : Fin k, expBias (Ps j) ∧
    ‖((2 : ℂ) ^ (k * b))⁻¹ *
        ∑ x : Fin k → Fin b → Bool, (modRoot m) ^ (∑ j : Fin k, (Ps j).evalBool (x j)).val‖ ≤
      (1 - (1 - Real.cos (Real.pi / (m : ℝ))) / (4 : ℝ) ^ (d - 1)) ^ k := by
  have hm1 : 1 ≤ m := by omega
  have hprod_root : ∀ x : Fin k → Fin b → Bool,
      (modRoot m) ^ (∑ j : Fin k, (Ps j).evalBool (x j)).val =
      ∏ j : Fin k, complexExpEval (Ps j) (x j) := by
    intro x
    have hgen : ∀ (s : Finset (Fin k)),
        (modRoot m) ^ (∑ j ∈ s, (Ps j).evalBool (x j)).val =
        ∏ j ∈ s, complexExpEval (Ps j) (x j) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
          rw [Finset.sum_cons, modRoot_zmod_add hm1, Finset.prod_cons, ih]
          rfl
    exact hgen Finset.univ
  have hfactor : (((2 : ℂ) ^ (k * b))⁻¹ *
      ∑ x : Fin k → Fin b → Bool, (modRoot m) ^ (∑ j : Fin k, (Ps j).evalBool (x j)).val) =
      ∏ j : Fin k, expBias (Ps j) := by
    simp_rw [hprod_root]
    rw [← Fintype.prod_sum (fun j u => complexExpEval (Ps j) u)]
    dsimp only [expBias]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [inv_pow, ← pow_mul, mul_comm b k]
  refine ⟨hfactor, ?_⟩
  rw [hfactor, norm_prod]
  calc
    ∏ j : Fin k, ‖expBias (Ps j)‖
      ≤ ∏ _j : Fin k, (1 - (1 - Real.cos (Real.pi / (m : ℝ))) / (4 : ℝ) ^ (d - 1)) :=
        real_prod_le_prod Finset.univ _ _ (fun j _ => norm_nonneg _) fun j _ =>
          expBias_nonconstant_degree_bound hm d hd (Ps j) (hdeg j) (hnc j)
    _ = (1 - (1 - Real.cos (Real.pi / (m : ℝ))) / (4 : ℝ) ^ (d - 1)) ^ k := by
        simp [Finset.prod_const]

/-- **Barrington–Straubing Symmetric & Exponential-Sum Bounds Summary
(`bs94_symmetric_and_exponential_sum_bounds`):**
Combines:
1. Exact linear-polynomial complex exponential-sum decay `‖expBias P‖ ≤ cos(π / m)^k`.
2. General degree-`d` Weyl-differencing bias bound `‖expBias P‖ ≤ 1 - (1 - cos(π / m)) / 4^{d-1}`
   and complex-exponential anti-concentration over arbitrary `ZMod m` (`m ≥ 2`).
3. Matching symmetric-polynomial `Ω(n^{1/r})` lower bound (`bbr94_symmetric_weakRep_lower_bound`). -/
theorem bs94_symmetric_and_exponential_sum_bounds :
    (∀ {m n : Nat}, 2 ≤ m → ∀ P : ZModMLPoly m n, P.degLe 1 →
      ‖expBias P‖ ≤ (Real.cos (Real.pi / (m : ℝ))) ^
        (Finset.univ.filter fun i : Fin n => P {i} ≠ 0).card) ∧
    (∀ {m n d : Nat}, 2 ≤ m → 1 ≤ d → ∀ P : ZModMLPoly m n, P.degLe d →
      (∃ S : Finset (Fin n), S.Nonempty ∧ P S ≠ 0) →
      ‖expBias P‖ ≤ 1 - (1 - Real.cos (Real.pi / (m : ℝ))) / (4 : ℝ) ^ (d - 1) ∧
      ∀ c : ZMod m,
        ((1 - Real.cos (Real.pi / (m : ℝ))) / (2 * (4 : ℝ) ^ (d - 1))) * (2 : ℝ) ^ n ≤
          ((Finset.univ.filter fun x : Fin n → Bool => P.evalBool x ≠ c).card : ℝ)) ∧
    (∀ (ps : List Nat), ps.Nodup → (∀ p ∈ ps, p.Prime) → ∀ n d : Nat,
      ∀ P : ZModMLPoly ps.prod n, IsElemSymPoly ps.prod n d P →
        WeakModPolyRep ps.prod n (orFin n) P → n < ps.prod * (d + 1) ^ ps.length) := by
  refine ⟨fun hm P hdeg => expBias_linear_norm_bound hm hdeg,
    fun {m n d} hm hd P hdeg hnc => ⟨expBias_nonconstant_degree_bound hm d hd P hdeg hnc,
      fun c => poly_constant_fraction_upper_bound hm hd hdeg hnc c⟩,
    fun ps hnd hpr n d P hsym hrep => bbr94_symmetric_weakRep_lower_bound hnd hpr hsym hrep⟩

/-! ## Section 2: `MOD_m ∘ AND_d` Circuits & Exact Equivalence to `ZModMLPoly m n` -/

/-- A depth-2 `MOD_m ∘ AND_d` circuit on `n` Boolean inputs: a top `MOD_m` gate (accepting either
nonzero residues when `acceptZero = false`, or zero residue when `acceptZero = true`, with offset
`offset : ZMod m`) summed over weighted bottom `AND` gates `gates : List (ZMod m × Finset (Fin n))`. -/
structure ModAndCircuit (m n : Nat) where
  -- Constant additive offset of the top `MOD_m` gate.
  offset : ZMod m
  -- Weighted bottom `AND` gates `(weight, inputSubset)`.
  gates : List (ZMod m × Finset (Fin n))
  -- Top `MOD_m` polarity: `false` accepts `sum ≠ 0 (mod m)`, `true` accepts `sum = 0 (mod m)`.
  acceptZero : Bool

/-- Number of bottom `AND` gates in a `MOD_m ∘ AND` circuit. -/
def ModAndCircuit.size {m n : Nat} (C : ModAndCircuit m n) : Nat :=
  C.gates.length

/-- Maximum fan-in `d` among the bottom `AND` gates of `C`. -/
def ModAndCircuit.bottomFanIn {m n : Nat} (C : ModAndCircuit m n) : Nat :=
  C.gates.foldl (fun acc g => max acc g.2.card) 0

/-- Every gate in `C.gates` has fan-in at most `C.bottomFanIn`. -/
theorem ModAndCircuit.gate_card_le_bottomFanIn {m n : Nat} (C : ModAndCircuit m n) :
    ∀ g ∈ C.gates, g.2.card ≤ C.bottomFanIn := by
  have hgen : ∀ (l : List (ZMod m × Finset (Fin n))) (init : Nat),
      init ≤ l.foldl (fun acc g => max acc g.2.card) init ∧
      ∀ g ∈ l, g.2.card ≤ l.foldl (fun acc g => max acc g.2.card) init := by
    intro l
    induction l with
    | nil => intro init; exact ⟨le_rfl, fun _ h => by cases h⟩
    | cons a ls ih =>
        intro init
        have ⟨hinit, hall⟩ := ih (max init a.2.card)
        refine ⟨le_trans (Nat.le_max_left _ _) hinit, fun g hg => ?_⟩
        rcases List.mem_cons.mp hg with rfl | hmem
        · exact le_trans (Nat.le_max_right _ _) hinit
        · exact hall g hmem
  exact (hgen C.gates 0).2

/-- Upper bound on `C.bottomFanIn` when every gate has fan-in `≤ d`. -/
theorem ModAndCircuit.bottomFanIn_le {m n d : Nat} (C : ModAndCircuit m n)
    (h : ∀ g ∈ C.gates, g.2.card ≤ d) : C.bottomFanIn ≤ d := by
  have hgen : ∀ (l : List (ZMod m × Finset (Fin n))) (init : Nat),
      init ≤ d → (∀ g ∈ l, g.2.card ≤ d) →
      l.foldl (fun acc g => max acc g.2.card) init ≤ d := by
    intro l
    induction l with
    | nil => intro init hi _; exact hi
    | cons a ls ih =>
        intro init hi hall
        exact ih (max init a.2.card) (Nat.max_le.mpr ⟨hi, hall a (List.mem_cons_self ..)⟩)
          fun g hg => hall g (List.mem_cons_of_mem _ hg)
  exact hgen C.gates 0 (Nat.zero_le d) h

/-- Modular weighted sum computed inside the top `MOD_m` gate of `C` on input `x`. -/
def ModAndCircuit.evalSum {m n : Nat} (C : ModAndCircuit m n) (x : Fin n → Bool) : ZMod m :=
  C.offset + (C.gates.map fun g => if ∀ i ∈ g.2, x i = true then g.1 else 0).sum

/-- Boolean output of a `MOD_m ∘ AND` circuit `C` on input `x`. -/
def ModAndCircuit.eval {m n : Nat} (C : ModAndCircuit m n) (x : Fin n → Bool) : Bool :=
  if C.acceptZero then decide (C.evalSum x = 0) else decide (C.evalSum x ≠ 0)

/-- Compile a `ModAndCircuit m n` into its exact `ZModMLPoly m n` representation. -/
def ModAndCircuit.toPoly {m n : Nat} (C : ModAndCircuit m n) : ZModMLPoly m n :=
  C.gates.foldl (fun acc g => MultilinearPoly.add acc (MultilinearPoly.smul g.1 (monoPoly g.2)))
    (MultilinearPoly.const C.offset)

/-- `C.toPoly` has exact Boolean evaluation `C.evalSum x`. -/
theorem ModAndCircuit.evalSum_eq_toPoly_evalBool {m n : Nat} (C : ModAndCircuit m n)
    (x : Fin n → Bool) :
    C.evalSum x = C.toPoly.evalBool x := by
  have hgen : ∀ (l : List (ZMod m × Finset (Fin n))) (init : ZModMLPoly m n),
      ZModMLPoly.evalBool
        (l.foldl (fun acc g => MultilinearPoly.add acc (MultilinearPoly.smul g.1 (monoPoly g.2))) init) x =
      init.evalBool x + (l.map fun g => if ∀ i ∈ g.2, x i = true then g.1 else 0).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons g ls ih =>
        intro init
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        rw [ih]
        have hstep : ZModMLPoly.evalBool
            (MultilinearPoly.add init (MultilinearPoly.smul g.1 (monoPoly g.2))) x =
            init.evalBool x + (if ∀ i ∈ g.2, x i = true then g.1 else 0) := by
          dsimp only [ZModMLPoly.evalBool]
          rw [MultilinearPoly.eval_add, MultilinearPoly.eval_smul, eval_monoPoly_bool]
          by_cases hg : ∀ i ∈ g.2, x i = true
          · rw [decide_eq_true hg, ite_eq_left_iff.mpr (fun h => absurd hg h)]
            simp [MultilinearPoly.boolToRing]
          · rw [decide_eq_false hg, ite_eq_right_iff.mpr (fun h => absurd h hg)]
            simp [MultilinearPoly.boolToRing]
        rw [hstep, add_assoc]
  dsimp only [ModAndCircuit.evalSum, ModAndCircuit.toPoly]
  rw [hgen C.gates (MultilinearPoly.const C.offset)]
  simp [ZModMLPoly.evalBool]

/-- `C.toPoly` has degree at most `C.bottomFanIn`. -/
theorem ModAndCircuit.toPoly_degLe_bottomFanIn {m n : Nat} (C : ModAndCircuit m n) :
    C.toPoly.degLe C.bottomFanIn := by
  have hgen : ∀ (l : List (ZMod m × Finset (Fin n))) (init : ZModMLPoly m n),
      init.degLe C.bottomFanIn → (∀ g ∈ l, g.2.card ≤ C.bottomFanIn) →
      (l.foldl (fun acc g => MultilinearPoly.add acc (MultilinearPoly.smul g.1 (monoPoly g.2)))
        init).degLe C.bottomFanIn := by
    intro l
    induction l with
    | nil => intro init hi _; exact hi
    | cons g ls ih =>
        intro init hi hall
        refine ih _ ?_ (fun g' hg' => hall g' (List.mem_cons_of_mem _ hg'))
        have hg_deg : (MultilinearPoly.smul g.1 (monoPoly (R := ZMod m) g.2)).degLe C.bottomFanIn :=
          MultilinearPoly.degLe_smul g.1
            (MultilinearPoly.degLe_mono (degLe_monoPoly g.2) (hall g (List.mem_cons_self ..)))
        simpa [Nat.max_self] using MultilinearPoly.degLe_add hi hg_deg
  exact hgen C.gates (MultilinearPoly.const C.offset)
    (MultilinearPoly.degLe_mono (MultilinearPoly.degLe_const C.offset) (Nat.zero_le _))
    C.gate_card_le_bottomFanIn

/-- Exact equivalence between `ModAndCircuit.eval` and weak / zero-set polynomial representations. -/
theorem ModAndCircuit.computes_iff_polyRep {m n : Nat} (C : ModAndCircuit m n)
    (f : (Fin n → Bool) → Bool) :
    (∀ x, C.eval x = f x) ↔
      if C.acceptZero then ZeroSetWeakModPolyRep m n f C.toPoly
      else WeakModPolyRep m n f C.toPoly := by
  cases hpol : C.acceptZero with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro h x
        have hx := h x
        dsimp only [ModAndCircuit.eval] at hx
        rw [hpol, C.evalSum_eq_toPoly_evalBool] at hx
        simp only [Bool.false_eq_true, ↓reduceIte] at hx
        constructor
        · intro h0
          rw [h0] at hx
          simpa using hx.symm
        · intro hf
          rw [hf] at hx
          by_contra hne
          have ht : decide (C.toPoly.evalBool x ≠ 0) = true := decide_eq_true hne
          rw [ht] at hx; cases hx
      · intro h x
        dsimp only [ModAndCircuit.eval]
        rw [hpol, C.evalSum_eq_toPoly_evalBool]
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hf : f x with
        | false => exact decide_eq_false (not_not.mpr ((h x).mpr hf))
        | true =>
            exact decide_eq_true (fun h0 => by have hf' := (h x).mp h0; rw [hf] at hf'; cases hf')
  | true =>
      simp only [↓reduceIte]
      constructor
      · intro h x
        have hx := h x
        dsimp only [ModAndCircuit.eval] at hx
        rw [hpol, C.evalSum_eq_toPoly_evalBool] at hx
        simp only [↓reduceIte] at hx
        constructor
        · intro h0
          rw [h0] at hx
          simpa using hx.symm
        · intro ht
          rw [ht] at hx
          exact of_decide_eq_true hx
      · intro h x
        dsimp only [ModAndCircuit.eval]
        rw [hpol, C.evalSum_eq_toPoly_evalBool]
        simp only [↓reduceIte]
        cases hf : f x with
        | true => exact decide_eq_true ((h x).mpr hf)
        | false =>
            exact decide_eq_false (fun h0 => by have ht := (h x).mp h0; rw [hf] at ht; cases ht)

/-- Compile any multilinear polynomial `P : ZModMLPoly m n` into an equivalent `ModAndCircuit m n`
of bottom fan-in `≤ P.degree` and size `≤ ∑_{k ≤ P.degree} C(n, k)`. -/
noncomputable def ModAndCircuit.ofPoly {m n : Nat} (P : ZModMLPoly m n) (acceptZero : Bool) :
    ModAndCircuit m n where
  offset := P ∅
  gates := ((Finset.univ.filter fun S : Finset (Fin n) => S ≠ ∅ ∧ P S ≠ 0).toList).map
    fun S => (P S, S)
  acceptZero := acceptZero

/-- `ModAndCircuit.ofPoly` preserves exact evaluation, bottom fan-in `≤ P.degree`, and
monomial-capacity size bound `≤ ∑_{k ≤ P.degree} C(n, k)`. -/
theorem ModAndCircuit.ofPoly_spec {m n : Nat} (P : ZModMLPoly m n) (acceptZero : Bool) :
    (∀ x : Fin n → Bool, (ModAndCircuit.ofPoly P acceptZero).evalSum x = P.evalBool x) ∧
    (ModAndCircuit.ofPoly P acceptZero).bottomFanIn ≤ P.degree ∧
    (ModAndCircuit.ofPoly P acceptZero).size ≤
      ∑ k ∈ Finset.range (P.degree + 1), Nat.choose n k := by
  let supp : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun S : Finset (Fin n) => S ≠ ∅ ∧ P S ≠ 0
  refine ⟨?_, ?_, ?_⟩
  · intro x
    dsimp only [ModAndCircuit.evalSum, ModAndCircuit.ofPoly]
    rw [List.map_map]
    simp only [Function.comp_def]
    have hsum : (supp.toList.map fun S => if ∀ i ∈ S, x i = true then P S else 0).sum =
        ∑ S ∈ supp, (if ∀ i ∈ S, x i = true then P S else 0) := by
      calc
        (supp.toList.map fun S => if ∀ i ∈ S, x i = true then P S else 0).sum
          = ∑ S ∈ supp.toList.toFinset, (if ∀ i ∈ S, x i = true then P S else 0) :=
            (List.sum_toFinset _ (Finset.nodup_toList supp)).symm
        _ = ∑ S ∈ supp, (if ∀ i ∈ S, x i = true then P S else 0) := by rw [Finset.toList_toFinset]
    change P ∅ + (supp.toList.map fun S => if ∀ i ∈ S, x i = true then P S else 0).sum = P.evalBool x
    rw [hsum]
    have hev : P.evalBool x =
        ∑ S : Finset (Fin n), if ∀ i ∈ S, x i = true then P S else 0 := by
      dsimp only [ZModMLPoly.evalBool, MultilinearPoly.eval]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hS : ∀ i ∈ S, x i = true
      · have hprod : (∏ i ∈ S, MultilinearPoly.boolVecToRing (R := ZMod m) x i) = 1 :=
          Finset.prod_eq_one fun i hi => by
            simp [MultilinearPoly.boolVecToRing, MultilinearPoly.boolToRing, hS i hi]
        rw [hprod, mul_one, ite_eq_left_iff.mpr fun h => absurd hS h]
      · push Not at hS
        obtain ⟨i, hiS, hxi⟩ := hS
        have hxf : x i = false := Bool.eq_false_iff.mpr hxi
        have hprod : (∏ i ∈ S, MultilinearPoly.boolVecToRing (R := ZMod m) x i) = 0 :=
          Finset.prod_eq_zero hiS (by
            simp [MultilinearPoly.boolVecToRing, MultilinearPoly.boolToRing, hxf])
        have hnot : ¬ ∀ k ∈ S, x k = true := fun hall => hxi (hall i hiS)
        rw [hprod, mul_zero, ite_eq_right_iff.mpr fun h => absurd h hnot]
    rw [hev]
    have hsplit : (∑ S : Finset (Fin n), if ∀ i ∈ S, x i = true then P S else 0) =
        P ∅ + ∑ S ∈ Finset.univ.erase ∅, if ∀ i ∈ S, x i = true then P S else 0 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ∅)]
      simp
    rw [hsplit]
    congr 1
    refine Finset.sum_subset (fun S hS => Finset.mem_erase.mpr
      ⟨(Finset.mem_filter.mp hS).2.1, Finset.mem_univ S⟩) fun S hS hnot => ?_
    have hne : S ≠ ∅ := (Finset.mem_erase.mp hS).1
    have hP0 : P S = 0 := by
      by_contra hPS
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hne, hPS⟩)
    simp [hP0]
  · refine ModAndCircuit.bottomFanIn_le _ fun g hg => ?_
    obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hg
    exact P.card_le_degree_of_ne_zero (Finset.mem_filter.mp (Finset.mem_toList.mp hS)).2.2
  · dsimp only [ModAndCircuit.size, ModAndCircuit.ofPoly]
    rw [List.length_map, Finset.length_toList, ← MultilinearPoly.dim_multilinear_deg_le]
    refine Finset.card_le_card fun S hS => ?_
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ S,
      P.card_le_degree_of_ne_zero (Finset.mem_filter.mp hS).2.2⟩

/-! ## Section 3: Prime-Power, Composite, & Cross-Modulus `MOD_m ∘ AND_d` Circuit Lower Bounds -/

/-- The `MOD_q` Boolean function on `n` bits: `true` iff `¬ (q ∣ hammingWeightBool x)`. -/
def modQFin (q n : Nat) (x : Fin n → Bool) : Bool :=
  decide (¬ (q ∣ hammingWeightBool x))

/-- **Prime-Power `MOD_{p^k} ∘ AND_d` Linear Bottom Fan-In Lower Bound (`bs94_mod_p_k_and_circuit_lb`):**
For every prime `p`, exponent `k ≥ 1`, and `n : Nat`:
1. Any `MOD_{p^k} ∘ AND_d` circuit computing `OR_n` (`acceptZero = false`) satisfies
   `n ≤ (p ^ k - 1) * C.bottomFanIn`.
2. Any `MOD_{p^k} ∘ AND_d` circuit computing `AND_n` (`acceptZero = true`) satisfies
   `n ≤ (p ^ k - 1) * C.bottomFanIn`.
3. Any `MOD_{p^k} ∘ AND_d` circuit computing `AND_n` (`acceptZero = false`) satisfies
   `n ≤ C.bottomFanIn`. -/
theorem bs94_mod_p_k_and_circuit_lb {p k : Nat} [Fact p.Prime] (hk : 1 ≤ k) (n : Nat) :
    (∀ C : ModAndCircuit (p ^ k) n, C.acceptZero = false → (∀ x, C.eval x = orFin n x) →
      n ≤ (p ^ k - 1) * C.bottomFanIn) ∧
    (∀ C : ModAndCircuit (p ^ k) n, C.acceptZero = true → (∀ x, C.eval x = andFin n x) →
      n ≤ (p ^ k - 1) * C.bottomFanIn) ∧
    (∀ C : ModAndCircuit (p ^ k) n, C.acceptZero = false → (∀ x, C.eval x = andFin n x) →
      n ≤ C.bottomFanIn) := by
  have hwall := bs94_prime_power_and_degree_lb (p := p) hk n
  refine ⟨?_, ?_, ?_⟩
  · intro C hpol hcomp
    have hrep : WeakModPolyRep (p ^ k) n (orFin n) C.toPoly := by
      have h := (C.computes_iff_polyRep (orFin n)).mp hcomp
      simpa [hpol] using h
    have hlb := (hwall.1 C.toPoly hrep).1
    have hdeg := C.toPoly.degree_le_of_degLe C.toPoly_degLe_bottomFanIn
    exact Nat.le_trans hlb (Nat.mul_le_mul_left _ hdeg)
  · intro C hpol hcomp
    have hrep : ZeroSetWeakModPolyRep (p ^ k) n (andFin n) C.toPoly := by
      have h := (C.computes_iff_polyRep (andFin n)).mp hcomp
      simpa [hpol] using h
    have hlb := (hwall.2.1 C.toPoly hrep).1
    have hdeg := C.toPoly.degree_le_of_degLe C.toPoly_degLe_bottomFanIn
    exact Nat.le_trans hlb (Nat.mul_le_mul_left _ hdeg)
  · intro C hpol hcomp
    have hrep : WeakModPolyRep (p ^ k) n (andFin n) C.toPoly := by
      have h := (C.computes_iff_polyRep (andFin n)).mp hcomp
      simpa [hpol] using h
    have heq := hwall.2.2.1 C.toPoly hrep
    have hdeg := C.toPoly.degree_le_of_degLe C.toPoly_degLe_bottomFanIn
    omega

/-- **Composite-Modulus `MOD_m ∘ AND_d` Circuit Lower Bound (`bs94_composite_mod_m_and_circuit_lb`):**
1. For EVERY composite `m ≥ 2` with `r = m.primeFactors.card ≥ 2` distinct prime factors and
   `n ≥ 1`, every `MOD_m ∘ AND_d` circuit computing `OR_n` (`acceptZero = false`) or `AND_n`
   (`acceptZero = true`) satisfies `n < 2 ^ (r * (m + 1) * C.bottomFanIn ^ (r - 1))` and
   `Nat.log 2 n < r * (m + 1) * C.bottomFanIn ^ (r - 1)`.
2. At `m = 6`, every `MOD_6 ∘ AND_d` circuit computing `OR_n` (`acceptZero = false`) or `AND_n`
   (`acceptZero = true`) satisfies `n < 6 * C.bottomFanIn * 2 ^ C.bottomFanIn` and
   `Nat.log 2 n ≤ 2 * C.bottomFanIn + 3` (`Ω(log n)`).
3. Unconditionally rules out constant bottom fan-in `MOD_m ∘ AND_d` for EVERY composite `m ≥ 2`
   and EVERY constant `d`. -/
theorem bs94_composite_mod_m_and_circuit_lb :
    (∀ (m n : Nat), 2 ≤ m → 2 ≤ m.primeFactors.card → 1 ≤ n →
      (∀ C : ModAndCircuit m n, C.acceptZero = false → (∀ x, C.eval x = orFin n x) →
        n < 2 ^ (m.primeFactors.card * (m + 1) * C.bottomFanIn ^ (m.primeFactors.card - 1)) ∧
        Nat.log 2 n < m.primeFactors.card * (m + 1) * C.bottomFanIn ^ (m.primeFactors.card - 1)) ∧
      (∀ C : ModAndCircuit m n, C.acceptZero = true → (∀ x, C.eval x = andFin n x) →
        n < 2 ^ (m.primeFactors.card * (m + 1) * C.bottomFanIn ^ (m.primeFactors.card - 1)) ∧
        Nat.log 2 n < m.primeFactors.card * (m + 1) * C.bottomFanIn ^ (m.primeFactors.card - 1))) ∧
    (∀ n : Nat, 1 ≤ n →
      (∀ C : ModAndCircuit 6 n, C.acceptZero = false → (∀ x, C.eval x = orFin n x) →
        n < 6 * C.bottomFanIn * 2 ^ C.bottomFanIn ∧ Nat.log 2 n ≤ 2 * C.bottomFanIn + 3) ∧
      (∀ C : ModAndCircuit 6 n, C.acceptZero = true → (∀ x, C.eval x = andFin n x) →
        n < 6 * C.bottomFanIn * 2 ^ C.bottomFanIn ∧ Nat.log 2 n ≤ 2 * C.bottomFanIn + 3)) ∧
    (∀ (m d : Nat), 2 ≤ m → 2 ≤ m.primeFactors.card →
      ∃ n₀ : Nat, ∀ n ≥ n₀, ∀ C : ModAndCircuit m n, C.bottomFanIn ≤ d →
        (C.acceptZero = false → ¬ ∀ x, C.eval x = orFin n x) ∧
        (C.acceptZero = true → ¬ ∀ x, C.eval x = andFin n x)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m n hm hr hn
    have hcomp := bs94_composite_mod_degree_lb hm hr hn
    refine ⟨?_, ?_⟩
    · intro C hpol hceval
      have hrep : WeakModPolyRep m n (orFin n) C.toPoly := by
        have h := (C.computes_iff_polyRep (orFin n)).mp hceval
        simpa [hpol] using h
      have hdeg := C.toPoly.degree_le_of_degLe C.toPoly_degLe_bottomFanIn
      have ⟨hlt, _⟩ := hcomp.1 C.toPoly hrep
      have hexp : m.primeFactors.card * (m + 1) * C.toPoly.degree ^ (m.primeFactors.card - 1) ≤
          m.primeFactors.card * (m + 1) * C.bottomFanIn ^ (m.primeFactors.card - 1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hdeg _)
      have hlt' : n < 2 ^ (m.primeFactors.card * (m + 1) * C.bottomFanIn ^ (m.primeFactors.card - 1)) :=
        Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hexp)
      exact ⟨hlt', Nat.log_lt_of_lt_pow (by omega) hlt'⟩
    · intro C hpol hceval
      have hrep : ZeroSetWeakModPolyRep m n (andFin n) C.toPoly := by
        have h := (C.computes_iff_polyRep (andFin n)).mp hceval
        simpa [hpol] using h
      have hdeg := C.toPoly.degree_le_of_degLe C.toPoly_degLe_bottomFanIn
      have ⟨hlt, _⟩ := hcomp.2 C.toPoly hrep
      have hexp : m.primeFactors.card * (m + 1) * C.toPoly.degree ^ (m.primeFactors.card - 1) ≤
          m.primeFactors.card * (m + 1) * C.bottomFanIn ^ (m.primeFactors.card - 1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hdeg _)
      have hlt' : n < 2 ^ (m.primeFactors.card * (m + 1) * C.bottomFanIn ^ (m.primeFactors.card - 1)) :=
        Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hexp)
      exact ⟨hlt', Nat.log_lt_of_lt_pow (by omega) hlt'⟩
  · intro n hn
    have h6 := bs94_mod6_or_log_degree_lb hn
    refine ⟨?_, ?_⟩
    · intro C hpol hceval
      have hrep : WeakModPolyRep 6 n (orFin n) C.toPoly := by
        have h := (C.computes_iff_polyRep (orFin n)).mp hceval
        simpa [hpol] using h
      have hdeg := C.toPoly.degree_le_of_degLe C.toPoly_degLe_bottomFanIn
      have ⟨hlt, hlog⟩ := h6.1 C.toPoly hrep
      have hle : 6 * C.toPoly.degree * 2 ^ C.toPoly.degree ≤
          6 * C.bottomFanIn * 2 ^ C.bottomFanIn :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 6 hdeg) (Nat.pow_le_pow_right (by decide) hdeg)
      exact ⟨Nat.lt_of_lt_of_le hlt hle, by omega⟩
    · intro C hpol hceval
      have hrep : ZeroSetWeakModPolyRep 6 n (andFin n) C.toPoly := by
        have h := (C.computes_iff_polyRep (andFin n)).mp hceval
        simpa [hpol] using h
      have hdeg := C.toPoly.degree_le_of_degLe C.toPoly_degLe_bottomFanIn
      have ⟨hlt, hlog⟩ := h6.2 C.toPoly hrep
      have hle : 6 * C.toPoly.degree * 2 ^ C.toPoly.degree ≤
          6 * C.bottomFanIn * 2 ^ C.bottomFanIn :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 6 hdeg) (Nat.pow_le_pow_right (by decide) hdeg)
      exact ⟨Nat.lt_of_lt_of_le hlt hle, by omega⟩
  · intro m d hm hr
    let n₀ := 2 ^ (m.primeFactors.card * (m + 1) * d ^ (m.primeFactors.card - 1))
    refine ⟨n₀, fun n hn C hbf => ?_⟩
    have hn1 : 1 ≤ n := le_trans (Nat.pow_pos (by decide)) hn
    have hcomp := bs94_composite_mod_degree_lb hm hr hn1
    have hdeg := le_trans (C.toPoly.degree_le_of_degLe C.toPoly_degLe_bottomFanIn) hbf
    have hpow : 2 ^ (m.primeFactors.card * (m + 1) * C.toPoly.degree ^ (m.primeFactors.card - 1)) ≤ n₀ :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hdeg _))
    refine ⟨fun hpol hceval => ?_, fun hpol hceval => ?_⟩
    · have hrep : WeakModPolyRep m n (orFin n) C.toPoly := by
        have h := (C.computes_iff_polyRep (orFin n)).mp hceval
        simpa [hpol] using h
      have hlt := (hcomp.1 C.toPoly hrep).1
      omega
    · have hrep : ZeroSetWeakModPolyRep m n (andFin n) C.toPoly := by
        have h := (C.computes_iff_polyRep (andFin n)).mp hceval
        simpa [hpol] using h
      have hlt := (hcomp.2 C.toPoly hrep).1
      omega

/-! ### Cross-Modulus Exponential Size Lower Bound for `MOD_{p^k} ∘ AND` on `MOD_q` -/

/-- Exact ratio bound between the central binomial coefficient and `C(2m, m + t)`:
`(m - t)^t * C(2m, m) ≤ (m + t)^t * C(2m, m + t)` for `t ≤ m`. -/
private theorem central_choose_le_mul_shift {m : Nat} :
    ∀ t : Nat, t ≤ m →
      (m - t) ^ t * Nat.choose (2 * m) m ≤ (m + t) ^ t * Nat.choose (2 * m) (m + t)
  | 0, _ => by simp
  | t + 1, htle => by
      have hih := central_choose_le_mul_shift (m := m) t (by omega)
      have hstep : (m - t) * Nat.choose (2 * m) (m + t) =
          (m + t + 1) * Nat.choose (2 * m) (m + t + 1) := by
        have h := Nat.choose_succ_right_eq (2 * m) (m + t)
        have hsub : 2 * m - (m + t) = m - t := by omega
        rw [hsub] at h
        linarith
      have h1 : (m - (t + 1)) ^ t ≤ (m - t) ^ t := Nat.pow_le_pow_left (by omega : m - (t + 1) ≤ m - t) t
      have h2 : (m + t) ^ t ≤ (m + (t + 1)) ^ t := Nat.pow_le_pow_left (by omega : m + t ≤ m + (t + 1)) t
      have h3 : m - (t + 1) ≤ m - t := by omega
      have h4 : m + t + 1 = m + (t + 1) := by omega
      calc
        (m - (t + 1)) ^ (t + 1) * Nat.choose (2 * m) m
          = (m - (t + 1)) * ((m - (t + 1)) ^ t * Nat.choose (2 * m) m) := by rw [pow_succ]; ring
        _ ≤ (m - (t + 1)) * ((m - t) ^ t * Nat.choose (2 * m) m) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h1)
        _ ≤ (m - (t + 1)) * ((m + t) ^ t * Nat.choose (2 * m) (m + t)) :=
            Nat.mul_le_mul_left _ hih
        _ = (m + t) ^ t * ((m - (t + 1)) * Nat.choose (2 * m) (m + t)) := by ring
        _ ≤ (m + t) ^ t * ((m - t) * Nat.choose (2 * m) (m + t)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h3)
        _ = (m + t) ^ t * ((m + (t + 1)) * Nat.choose (2 * m) (m + (t + 1))) := by
            rw [hstep, h4]
        _ ≤ (m + (t + 1)) ^ t * ((m + (t + 1)) * Nat.choose (2 * m) (m + (t + 1))) :=
            Nat.mul_le_mul_right _ h2
        _ = (m + (t + 1)) ^ (t + 1) * Nat.choose (2 * m) (m + (t + 1)) := by rw [pow_succ]; ring

/-- Elementary exponential tail lower bound for `C(2m, m + t)`:
if `t ≤ a * d`, `16 * a * a * d ≤ m`, `1 ≤ a`, and `1 ≤ d`, then
`2 ^ (2 * m) ≤ (2 * m + 1) * 2 ^ (d / 2 + 1) * Nat.choose (2 * m) (m + t)`. -/
private theorem choose_tail_exp_lb {m t a d : Nat} (ha : 1 ≤ a) (hd : 1 ≤ d)
    (ht : t ≤ a * d) (hm : 16 * a * a * d ≤ m) :
    2 ^ (2 * m) ≤ (2 * m + 1) * 2 ^ (d / 2 + 1) * Nat.choose (2 * m) (m + t) := by
  have haad : a * d ≤ a * a * d := Nat.mul_le_mul_right d (Nat.le_mul_of_pos_right a ha)
  have h16eq : 16 * (a * a * d) = 16 * a * a * d := by ring
  have h16' : 16 * (a * a * d) ≤ m := h16eq ▸ hm
  have h16ad : 16 * (a * d) ≤ m := le_trans (Nat.mul_le_mul_left 16 haad) h16'
  have ht_le_m : t ≤ m := by omega
  have h2t_le_m : 2 * t ≤ m := by omega
  have ht_lt_m : t < m := by
    have had_pos : 1 ≤ a * d := Nat.mul_pos ha hd
    omega
  have hcentral : 2 ^ (2 * m) ≤ (2 * m + 1) * Nat.choose (2 * m) m := by
    have hsum : ∑ j ∈ Finset.range (2 * m + 1), Nat.choose (2 * m) j = 2 ^ (2 * m) :=
      Nat.sum_range_choose (2 * m)
    rw [← hsum]
    calc
      ∑ j ∈ Finset.range (2 * m + 1), Nat.choose (2 * m) j
        ≤ ∑ _j ∈ Finset.range (2 * m + 1), Nat.choose (2 * m) m :=
          Finset.sum_le_sum fun j _ => by
            simpa [Nat.mul_div_cancel_left m (by decide : 0 < 2)] using
              Nat.choose_le_middle j (2 * m)
      _ = (2 * m + 1) * Nat.choose (2 * m) m := by simp
  have hratio : ((m + t : ℝ) / (m - t : ℝ)) ^ t ≤ (2 : ℝ) ^ (d / 2 + 1) := by
    have hmt_pos : (0 : ℝ) < (m - t : ℝ) := by
      have hcast : (t : ℝ) < (m : ℝ) := by exact_mod_cast ht_lt_m
      linarith
    have hfrac : (m + t : ℝ) / (m - t : ℝ) = 1 + (2 * (t : ℝ) / (m - t : ℝ)) := by
      field_simp [ne_of_gt hmt_pos]; ring
    have hexp1 : 1 + (2 * (t : ℝ) / (m - t : ℝ)) ≤ Real.exp (2 * (t : ℝ) / (m - t : ℝ)) := by
      linarith [Real.add_one_le_exp (2 * (t : ℝ) / (m - t : ℝ))]
    have hexp_pow : ((m + t : ℝ) / (m - t : ℝ)) ^ t ≤
        Real.exp ((t : ℝ) * (2 * (t : ℝ) / (m - t : ℝ))) := by
      rw [hfrac]
      calc
        (1 + 2 * (t : ℝ) / (m - t : ℝ)) ^ t
          ≤ (Real.exp (2 * (t : ℝ) / (m - t : ℝ))) ^ t :=
            pow_le_pow_left₀ (by positivity) hexp1 t
        _ = Real.exp ((t : ℝ) * (2 * (t : ℝ) / (m - t : ℝ))) := by rw [← Real.exp_nat_mul]
    have hexp_arg : (t : ℝ) * (2 * (t : ℝ) / (m - t : ℝ)) ≤ (d : ℝ) / 4 := by
      have ht_real : (t : ℝ) ≤ (a : ℝ) * (d : ℝ) := by exact_mod_cast ht
      have hm_real : (16 : ℝ) * (a : ℝ) * (a : ℝ) * (d : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have h2t_real : 2 * (t : ℝ) ≤ (m : ℝ) := by exact_mod_cast h2t_le_m
      have hmt_ge : 8 * (a : ℝ) * (a : ℝ) * (d : ℝ) ≤ (m - t : ℝ) := by linarith
      have ht_sq : (t : ℝ) * (t : ℝ) ≤ (a : ℝ) * (a : ℝ) * (d : ℝ) * (d : ℝ) := by nlinarith
      rw [show (t : ℝ) * (2 * (t : ℝ) / (m - t : ℝ)) = 2 * ((t : ℝ) * (t : ℝ)) / (m - t : ℝ) by ring]
      rw [div_le_div_iff₀ hmt_pos (by norm_num : (0 : ℝ) < 4)]
      nlinarith
    have he_lt_4 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    have hpow2 : Real.exp ((d : ℝ) / 4) ≤ (2 : ℝ) ^ (d / 2 + 1) := by
      have hd_le : (d : ℝ) / 4 ≤ ((d / 2 + 1 : Nat) : ℝ) / 2 := by
        have hnat : d ≤ 2 * (d / 2 + 1) := by omega
        have hr : (d : ℝ) ≤ 2 * ((d / 2 + 1 : Nat) : ℝ) := by exact_mod_cast hnat
        linarith
      calc
        Real.exp ((d : ℝ) / 4) ≤ Real.exp (((d / 2 + 1 : Nat) : ℝ) / 2) :=
          Real.exp_le_exp.mpr hd_le
        _ = (Real.exp (1 / 2)) ^ (d / 2 + 1) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ (2 : ℝ) ^ (d / 2 + 1) := by
            refine pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) ?_ _
            have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
              rw [← Real.exp_nat_mul]; norm_num
            nlinarith [Real.exp_pos (1 / 2)]
    exact le_trans hexp_pow (le_trans (Real.exp_le_exp.mpr hexp_arg) hpow2)
  have hshift := central_choose_le_mul_shift t ht_le_m
  have hshift_real : ((m - t : ℝ) ^ t) * (Nat.choose (2 * m) m : ℝ) ≤
      ((m + t : ℝ) ^ t) * (Nat.choose (2 * m) (m + t) : ℝ) := by
    have hcast : (((m - t) ^ t * Nat.choose (2 * m) m : Nat) : ℝ) ≤
        (((m + t) ^ t * Nat.choose (2 * m) (m + t) : Nat) : ℝ) := by exact_mod_cast hshift
    simpa [Nat.cast_sub ht_le_m] using hcast
  have hmt_pos : (0 : ℝ) < (m - t : ℝ) := by
    have hcast : (t : ℝ) < (m : ℝ) := by exact_mod_cast ht_lt_m
    linarith
  have hchoose_real : (Nat.choose (2 * m) m : ℝ) ≤
      (2 : ℝ) ^ (d / 2 + 1) * (Nat.choose (2 * m) (m + t) : ℝ) := by
    have hdiv : (Nat.choose (2 * m) m : ℝ) ≤
        ((m + t : ℝ) / (m - t : ℝ)) ^ t * (Nat.choose (2 * m) (m + t) : ℝ) := by
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hmt_pos t), mul_comm]
      exact hshift_real
    exact le_trans hdiv (mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg _))
  have hfinal_real : ((2 ^ (2 * m) : Nat) : ℝ) ≤
      (((2 * m + 1) * 2 ^ (d / 2 + 1) * Nat.choose (2 * m) (m + t) : Nat) : ℝ) := by
    have hcent_r : ((2 ^ (2 * m) : Nat) : ℝ) ≤ ((2 * m + 1 : Nat) : ℝ) * (Nat.choose (2 * m) m : ℝ) := by
      exact_mod_cast hcentral
    push_cast at hcent_r ⊢
    nlinarith
  exact_mod_cast hfinal_real

/-- Smolensky linear-algebra dimension bound over any field `K` with a non-trivial `q`-th root of
unity `ζ ≠ 1`, `ζ^q = 1`: if a degree-`≤ D` multilinear polynomial `R : MultilinearPoly K (2 * m)`
agrees with `ζ^{hw(x)}` on a subset `A ⊆ (Fin (2 * m) → Bool)`, then
`A.card ≤ ∑ j ∈ Finset.range (m + D + 1), (2 * m).choose j`. -/
private theorem smolensky_root_dim_bound {K : Type*} [Field K] {m D q : Nat}
    {ζ : K} (hζ_ne : ζ ≠ 1) (hζ_pow : ζ ^ q = 1) (hq : 1 ≤ q)
    (A : Finset (Fin (2 * m) → Bool)) (R : MultilinearPoly K (2 * m)) (hRdeg : R.degLe D)
    (hRagree : ∀ x ∈ A, evalBoolPoly R x = ζ ^ hammingWeightBool x) :
    A.card ≤ ∑ j ∈ Finset.range (m + D + 1), Nat.choose (2 * m) j := by
  classical
  let Small := { S : Finset (Fin (2 * m)) // S.card ≤ m + D }
  let evalMap : (Small → K) →ₗ[K] (A → K) :=
    { toFun := fun c x => ∑ S : Small, c S * ∏ i ∈ S.1, MultilinearPoly.boolVecToRing (R := K) x.1 i
      map_add' := fun c₁ c₂ => by
        funext x; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        funext x
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum] }
  have hζ_inv : ζ⁻¹ * ζ = 1 := inv_mul_cancel₀ (fun h0 => by
    rw [h0, zero_pow (by omega)] at hζ_pow; exact zero_ne_one hζ_pow)
  let yPoly (i : Fin (2 * m)) : MultilinearPoly K (2 * m) :=
    MultilinearPoly.add (MultilinearPoly.const 1)
      (MultilinearPoly.smul (ζ - 1) (MultilinearPoly.var i))
  let yInvPoly (i : Fin (2 * m)) : MultilinearPoly K (2 * m) :=
    MultilinearPoly.add (MultilinearPoly.const 1)
      (MultilinearPoly.smul (ζ⁻¹ - 1) (MultilinearPoly.var i))
  have hy_eval : ∀ (i : Fin (2 * m)) (x : Fin (2 * m) → Bool),
      evalBoolPoly (yPoly i) x = if x i = true then ζ else 1 := by
    intro i x
    dsimp only [evalBoolPoly, yPoly]
    rw [MultilinearPoly.eval_add, MultilinearPoly.eval_const, MultilinearPoly.eval_smul,
      MultilinearPoly.eval_var]
    cases hx : x i <;> simp [MultilinearPoly.boolVecToRing, MultilinearPoly.boolToRing, hx]
  have hyInv_eval : ∀ (i : Fin (2 * m)) (x : Fin (2 * m) → Bool),
      evalBoolPoly (yInvPoly i) x = if x i = true then ζ⁻¹ else 1 := by
    intro i x
    dsimp only [evalBoolPoly, yInvPoly]
    rw [MultilinearPoly.eval_add, MultilinearPoly.eval_const, MultilinearPoly.eval_smul,
      MultilinearPoly.eval_var]
    cases hx : x i <;> simp [MultilinearPoly.boolVecToRing, MultilinearPoly.boolToRing, hx]
  have hy_deg : ∀ i : Fin (2 * m), (yPoly i).degLe 1 := fun i => by
    have h1 := MultilinearPoly.degLe_mono (MultilinearPoly.degLe_const (n := 2 * m) (1 : K))
      (Nat.zero_le 1)
    have h2 := MultilinearPoly.degLe_smul (ζ - 1) (MultilinearPoly.degLe_var (R := K) i)
    simpa [Nat.max_self] using MultilinearPoly.degLe_add h1 h2
  have hyInv_deg : ∀ i : Fin (2 * m), (yInvPoly i).degLe 1 := fun i => by
    have h1 := MultilinearPoly.degLe_mono (MultilinearPoly.degLe_const (n := 2 * m) (1 : K))
      (Nat.zero_le 1)
    have h2 := MultilinearPoly.degLe_smul (ζ⁻¹ - 1) (MultilinearPoly.degLe_var (R := K) i)
    simpa [Nat.max_self] using MultilinearPoly.degLe_add h1 h2
  have hprod_y : ∀ (S : Finset (Fin (2 * m))) (x : Fin (2 * m) → Bool),
      (∏ i ∈ S, evalBoolPoly (yPoly i) x) = ζ ^ (S.filter fun i => x i = true).card := by
    intro S x
    induction S using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
        rw [Finset.prod_cons, hy_eval, ih, Finset.filter_cons]
        cases hx : x a with
        | true =>
            simp only [↓reduceIte, Finset.card_cons, pow_succ']
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
  have hprod_y_all : ∀ x : Fin (2 * m) → Bool,
      (∏ i : Fin (2 * m), evalBoolPoly (yPoly i) x) = ζ ^ hammingWeightBool x := fun x =>
    hprod_y Finset.univ x
  have hprod_y_mul_inv : ∀ (S : Finset (Fin (2 * m))) (x : Fin (2 * m) → Bool),
      (∏ i ∈ S, evalBoolPoly (yPoly i) x) =
      ζ ^ hammingWeightBool x * ∏ i ∈ Sᶜ, evalBoolPoly (yInvPoly i) x := by
    intro S x
    rw [← hprod_y_all x, ← Finset.prod_mul_prod_compl S (fun i => evalBoolPoly (yPoly i) x),
      mul_assoc]
    have hcancel : (∏ i ∈ Sᶜ, evalBoolPoly (yPoly i) x) *
        (∏ i ∈ Sᶜ, evalBoolPoly (yInvPoly i) x) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun i _ => ?_
      rw [hy_eval, hyInv_eval]
      cases hx : x i with
      | false => simp
      | true =>
          simp only [↓reduceIte]
          rw [mul_comm]
          exact hζ_inv
    rw [hcancel, mul_one]
  -- Every `y`-monomial `∏_{i ∈ S} y_i` agrees on `A` with a polynomial of `x`-degree `≤ m + D`.
  have hy_mono_low : ∀ S : Finset (Fin (2 * m)),
      ∃ Q : MultilinearPoly K (2 * m), Q.degLe (m + D) ∧
        ∀ x ∈ A, evalBoolPoly Q x = ∏ i ∈ S, evalBoolPoly (yPoly i) x := by
    intro S
    by_cases hle : S.card ≤ m
    · let Q := MultilinearPoly.prod01List (S.toList.map yPoly)
      refine ⟨Q, ?_, ?_⟩
      · have hdeg := MultilinearPoly.degLe_prod01List (S.toList.map yPoly) (D := 1) (fun P hP => by
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hP; exact hy_deg i)
        rw [List.length_map, Finset.length_toList, mul_one] at hdeg
        exact MultilinearPoly.degLe_mono hdeg (by omega)
      · intro x _
        dsimp only [evalBoolPoly, Q]
        rw [MultilinearPoly.eval_prod01List _ (MultilinearPoly.boolVecToRing_idempotent x),
          List.map_map]
        simp only [Function.comp_def]
        calc
          (S.toList.map fun i => (yPoly i).eval (MultilinearPoly.boolVecToRing x)).prod
            = ∏ i ∈ S.toList.toFinset, evalBoolPoly (yPoly i) x :=
              (List.prod_toFinset _ (Finset.nodup_toList S)).symm
          _ = ∏ i ∈ S, evalBoolPoly (yPoly i) x := by rw [Finset.toList_toFinset]
    · have hgt : m < S.card := Nat.lt_of_not_ge hle
      have hcompl_card : Sᶜ.card ≤ m := by
        have hc := Finset.card_compl S
        rw [Fintype.card_fin] at hc; omega
      let Qinv := MultilinearPoly.prod01List (Sᶜ.toList.map yInvPoly)
      let Q := MultilinearPoly.mul01 R Qinv
      refine ⟨Q, ?_, ?_⟩
      · have hQinv_deg : Qinv.degLe Sᶜ.card := by
          have hdeg := MultilinearPoly.degLe_prod01List (Sᶜ.toList.map yInvPoly) (D := 1) (fun P hP => by
            obtain ⟨i, _, rfl⟩ := List.mem_map.mp hP; exact hyInv_deg i)
          simpa [List.length_map, Finset.length_toList] using hdeg
        exact MultilinearPoly.degLe_mono (MultilinearPoly.degLe_mul01 hRdeg hQinv_deg) (by omega)
      · intro x hx
        dsimp only [evalBoolPoly, Q]
        rw [MultilinearPoly.eval_mul01 R Qinv _ (MultilinearPoly.boolVecToRing_idempotent x)]
        have hQinv_ev : MultilinearPoly.eval Qinv (MultilinearPoly.boolVecToRing x) =
            ∏ i ∈ Sᶜ, evalBoolPoly (yInvPoly i) x := by
          dsimp only [Qinv]
          rw [MultilinearPoly.eval_prod01List _ (MultilinearPoly.boolVecToRing_idempotent x),
            List.map_map]
          simp only [Function.comp_def]
          calc
            (Sᶜ.toList.map fun i => (yInvPoly i).eval (MultilinearPoly.boolVecToRing x)).prod
              = ∏ i ∈ Sᶜ.toList.toFinset, evalBoolPoly (yInvPoly i) x :=
                (List.prod_toFinset _ (Finset.nodup_toList Sᶜ)).symm
            _ = ∏ i ∈ Sᶜ, evalBoolPoly (yInvPoly i) x := by rw [Finset.toList_toFinset]
        rw [hQinv_ev, show MultilinearPoly.eval R (MultilinearPoly.boolVecToRing x) =
            evalBoolPoly R x from rfl, hRagree x hx, ← hprod_y_mul_inv S x]
        rfl
  -- Every function `A → K` is in `LinearMap.range evalMap`.
  have hsurj : Function.Surjective evalMap := by
    have hpoly_in_range : ∀ Q : MultilinearPoly K (2 * m), Q.degLe (m + D) →
        (fun x : A => evalBoolPoly Q x.1) ∈ LinearMap.range evalMap := by
      intro Q hQ
      refine ⟨fun S => Q S.1, ?_⟩
      funext x
      dsimp only [evalMap, LinearMap.coe_mk, AddHom.coe_mk, evalBoolPoly, MultilinearPoly.eval]
      have hsub_sum : (∑ S : Small, Q S.1 * ∏ i ∈ S.1, MultilinearPoly.boolVecToRing (R := K) x.1 i) =
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (2 * m)) => S.card ≤ m + D),
            Q S * ∏ i ∈ S, MultilinearPoly.boolVecToRing (R := K) x.1 i := by
        exact (Finset.sum_subtype (Finset.univ.filter fun S : Finset (Fin (2 * m)) => S.card ≤ m + D)
          (fun S => by simp)
          (fun S => Q S * ∏ i ∈ S, MultilinearPoly.boolVecToRing (R := K) x.1 i)).symm
      rw [hsub_sum]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun S _ hnot => ?_
      have hgt : m + D < S.card := by
        by_contra hle
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ S, Nat.le_of_not_gt hle⟩)
      rw [hQ S hgt, zero_mul]
    have hmono_in_range : ∀ T : Finset (Fin (2 * m)),
        (fun x : A => ∏ i ∈ T, MultilinearPoly.boolVecToRing (R := K) x.1 i) ∈
          LinearMap.range evalMap := by
      intro T
      have hlin : ∀ (i : Fin (2 * m)) (x : Fin (2 * m) → Bool),
          MultilinearPoly.boolVecToRing (R := K) x i =
            (ζ - 1)⁻¹ * (evalBoolPoly (yPoly i) x + (-1 : K)) := by
        intro i x
        rw [hy_eval]
        have hne : ζ - 1 ≠ 0 := sub_ne_zero.mpr hζ_ne
        cases hx : x i
        · simp [MultilinearPoly.boolVecToRing, MultilinearPoly.boolToRing, hx]
        · simp only [MultilinearPoly.boolVecToRing, MultilinearPoly.boolToRing, hx, ↓reduceIte]
          rw [← sub_eq_add_neg, inv_mul_cancel₀ hne]
      have hexp : ∀ x : A,
          (∏ i ∈ T, MultilinearPoly.boolVecToRing (R := K) x.1 i) =
          ∑ S ∈ T.powerset, (((ζ - 1)⁻¹ ^ T.card * (-1 : K) ^ (T \ S).card) *
            ∏ i ∈ S, evalBoolPoly (yPoly i) x.1) := by
        intro x
        have h1 : (∏ i ∈ T, MultilinearPoly.boolVecToRing (R := K) x.1 i) =
            (ζ - 1)⁻¹ ^ T.card * ∏ i ∈ T, (evalBoolPoly (yPoly i) x.1 + (-1 : K)) := by
          rw [Finset.prod_congr rfl (fun i _ => hlin i x.1), Finset.prod_mul_distrib,
            Finset.prod_const]
        rw [h1, Finset.prod_add, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.prod_const]; ring
      have hfun_eq : (fun x : A => ∏ i ∈ T, MultilinearPoly.boolVecToRing (R := K) x.1 i) =
          ∑ S ∈ T.powerset, (((ζ - 1)⁻¹ ^ T.card * (-1 : K) ^ (T \ S).card) •
            fun x : A => ∏ i ∈ S, evalBoolPoly (yPoly i) x.1) := by
        funext x
        rw [hexp x, Finset.sum_apply]
        refine Finset.sum_congr rfl fun S _ => rfl
      rw [hfun_eq]
      refine Submodule.sum_mem _ fun S _ => Submodule.smul_mem _ _ ?_
      obtain ⟨Q, hQdeg, hQeq⟩ := hy_mono_low S
      have hfeq : (fun x : A => ∏ i ∈ S, evalBoolPoly (yPoly i) x.1) =
          (fun x : A => evalBoolPoly Q x.1) := funext fun x => (hQeq x.1 x.2).symm
      rw [hfeq]
      exact hpoly_in_range Q hQdeg
    intro g
    -- Interpolate `g` as a polynomial over `K` using Möbius inversion.
    let gExt : (Fin (2 * m) → Bool) → K := fun x => if hx : x ∈ A then g ⟨x, hx⟩ else 0
    let G : MultilinearPoly K (2 * m) :=
      fun T => ∑ U ∈ T.powerset, ((-1 : K) ^ (T.card - U.card)) * gExt (indicatorVec U)
    have hG_eval : ∀ x : A, evalBoolPoly G x.1 = g x := by
      intro x
      let V : Finset (Fin (2 * m)) := Finset.univ.filter fun i => x.1 i = true
      have hxV : x.1 = indicatorVec V := by funext i; simp [indicatorVec, V]
      have haux : evalBoolPoly G x.1 = gExt x.1 := by
        rw [hxV]
        dsimp only [evalBoolPoly, G]
        rw [eval_indicatorVec_eq_powerset_sum]
        calc
          ∑ S ∈ V.powerset, ∑ T ∈ S.powerset, ((-1 : K) ^ (S.card - T.card)) * gExt (indicatorVec T)
            = ∑ T ∈ V.powerset,
                (∑ S ∈ V.powerset.filter (fun S => T ⊆ S), (-1 : K) ^ (S.card - T.card)) *
                  gExt (indicatorVec T) := by
              have h1 : ∀ S ∈ V.powerset,
                  ∑ T ∈ S.powerset, ((-1 : K) ^ (S.card - T.card)) * gExt (indicatorVec T) =
                  ∑ T ∈ V.powerset,
                    if T ⊆ S then ((-1 : K) ^ (S.card - T.card)) * gExt (indicatorVec T) else 0 := by
                intro S hS
                have hSV : S ⊆ V := Finset.mem_powerset.mp hS
                rw [← Finset.sum_filter]
                refine Finset.sum_congr ?_ (fun _ _ => rfl)
                ext T
                simp only [Finset.mem_powerset, Finset.mem_filter]
                exact ⟨fun hTS => ⟨hTS.trans hSV, hTS⟩, fun h => h.2⟩
              rw [Finset.sum_congr rfl h1, Finset.sum_comm]
              refine Finset.sum_congr rfl fun T _ => ?_
              rw [Finset.sum_mul, Finset.sum_filter]
          _ = ∑ T ∈ V.powerset, if T = V then gExt (indicatorVec T) else 0 := by
              refine Finset.sum_congr rfl fun T hT => ?_
              have hTV : T ⊆ V := Finset.mem_powerset.mp hT
              by_cases heq : T = V
              · subst heq
                have hfilt : V.powerset.filter (fun S => V ⊆ S) = {V} := by
                  ext S
                  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
                  exact ⟨fun ⟨h1, h2⟩ => Finset.Subset.antisymm h1 h2,
                    fun h => h ▸ ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩⟩
                rw [hfilt]; simp
              · have hne : (V \ T).Nonempty := Finset.sdiff_nonempty.mpr
                  (fun hVT => heq (Finset.Subset.antisymm hTV hVT))
                have hbij :
                    ∑ S ∈ V.powerset.filter (fun S => T ⊆ S), (-1 : K) ^ (S.card - T.card) =
                    ∑ B ∈ (V \ T).powerset, (-1 : K) ^ B.card := by
                  refine Finset.sum_bij (fun S _ => S \ T) ?_ ?_ ?_ ?_
                  · intro S hS
                    have ⟨hSV, _⟩ := Finset.mem_filter.mp hS
                    exact Finset.mem_powerset.mpr
                      (Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp hSV) (Finset.Subset.refl _))
                  · intro S₁ hS₁ S₂ hS₂ heqS
                    have h1 := (Finset.mem_filter.mp hS₁).2
                    have h2 := (Finset.mem_filter.mp hS₂).2
                    rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, heqS]
                  · intro B hB
                    have hBVT : B ⊆ V \ T := Finset.mem_powerset.mp hB
                    refine ⟨B ∪ T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
                      (Finset.union_subset (hBVT.trans Finset.sdiff_subset) hTV),
                      Finset.subset_union_right⟩, ?_⟩
                    exact Finset.union_sdiff_cancel_right
                      (Finset.disjoint_of_subset_left hBVT Finset.sdiff_disjoint)
                  · intro S hS
                    rw [Finset.card_sdiff_of_subset (Finset.mem_filter.mp hS).2]
                have hpow0 : (∑ B ∈ (V \ T).powerset, (-1 : K) ^ B.card) = 0 := by
                  have h := Finset.prod_add (f := fun _ : Fin (2 * m) => (-1 : K))
                    (g := fun _ => (1 : K)) (V \ T)
                  have hlhs : (∏ _i ∈ V \ T, ((-1 : K) + 1)) = 0 := by
                    obtain ⟨a, ha⟩ := hne
                    exact Finset.prod_eq_zero ha (by ring)
                  rw [hlhs] at h
                  symm
                  simpa [Finset.prod_const_one, Finset.prod_const] using h
                rw [hbij, hpow0, zero_mul, ite_eq_right_iff.mpr (fun h => absurd h heq)]
          _ = gExt (indicatorVec V) := by simp
      rw [haux]
      simp [gExt, x.2]
    have hg_eq : g = ∑ T : Finset (Fin (2 * m)),
        G T • (fun x : A => ∏ i ∈ T, MultilinearPoly.boolVecToRing (R := K) x.1 i) := by
      funext x
      rw [← hG_eval x, Finset.sum_apply]
      rfl
    have hg_mem : g ∈ LinearMap.range evalMap := by
      rw [hg_eq]
      exact Submodule.sum_mem _ fun T _ => Submodule.smul_mem _ _ (hmono_in_range T)
    exact hg_mem
  have hrange_top : LinearMap.range evalMap = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hfin_le : Module.finrank K (A → K) ≤ Module.finrank K (Small → K) := by
    have h1 := LinearMap.finrank_range_le evalMap
    rw [hrange_top, finrank_top] at h1
    exact h1
  rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_coe] at hfin_le
  have hsmall_card : Fintype.card Small = ∑ j ∈ Finset.range (m + D + 1), Nat.choose (2 * m) j := by
    rw [← MultilinearPoly.dim_multilinear_deg_le (2 * m) (m + D)]
    exact Fintype.card_subtype _
  omega

/-- Existence of a characteristic-`p` field extension `K` containing a non-trivial `q`-th root of
unity `ζ ≠ 1`, `ζ ^ q = 1`, for every prime `q ≠ p`. -/
private theorem exists_charP_root_of_unity {p q : Nat} [Fact p.Prime] [Fact q.Prime]
    (hne : p ≠ q) :
    ∃ (K : Type) (_ : Field K) (_ : ZMod p →+* K) (ζ : K),
      ζ ≠ 1 ∧ ζ ^ q = 1 ∧ ∀ r : Nat, r < q → r ≠ 0 → ζ ^ r ≠ 1 := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  let Φ : Polynomial (ZMod p) := ∑ i ∈ Finset.range q, Polynomial.X ^ i
  have hXsub : (Polynomial.X - 1 : Polynomial (ZMod p)) * Φ = Polynomial.X ^ q - 1 := by
    dsimp only [Φ]
    rw [mul_comm]
    exact geom_sum_mul Polynomial.X q
  have hΦ_deg : Φ.natDegree = q - 1 := by
    have hlead : Φ.coeff (q - 1) = 1 := by
      dsimp only [Φ]
      rw [Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single (q - 1)]
      · simp [Polynomial.coeff_X_pow]
      · intro i hi hne'
        simp [Polynomial.coeff_X_pow, Ne.symm hne']
      · intro h; exact absurd (Finset.mem_range.mpr (by have := hq.two_le; omega)) h
    have hle : Φ.natDegree ≤ q - 1 := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
      rw [Polynomial.natDegree_X_pow]
      have := Finset.mem_range.mp hi; omega
    have hge : q - 1 ≤ Φ.natDegree := Polynomial.le_natDegree_of_ne_zero (by rw [hlead]; exact one_ne_zero)
    exact le_antisymm hle hge
  have hΦ_pos : 0 < Φ.natDegree := by rw [hΦ_deg]; have := hq.two_le; omega
  obtain ⟨f, hf_irr, hf_dvd⟩ := Polynomial.exists_irreducible_of_natDegree_pos hΦ_pos
  have : Fact (Irreducible f) := ⟨hf_irr⟩
  let K := AdjoinRoot f
  let φ : ZMod p →+* K := AdjoinRoot.of f
  let ζ : K := AdjoinRoot.root f
  have hf_root : Polynomial.eval₂ φ ζ f = 0 := AdjoinRoot.eval₂_root f
  have hΦ_root : Polynomial.eval₂ φ ζ Φ = 0 := by
    obtain ⟨g, hg⟩ := hf_dvd
    rw [hg, Polynomial.eval₂_mul, hf_root, zero_mul]
  have hζ_pow : ζ ^ q = 1 := by
    have h0 : Polynomial.eval₂ φ ζ (Polynomial.X ^ q - 1) = 0 := by
      rw [← hXsub, Polynomial.eval₂_mul, hΦ_root, mul_zero]
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_one] at h0
    exact sub_eq_zero.mp h0
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    have hq0 : (q : K) = 0 := by
      have h := hΦ_root
      dsimp only [Φ] at h
      rw [Polynomial.eval₂_finsetSum] at h
      simpa [h1] using h
    have hqp : (q : ZMod p) = 0 := by
      apply φ.injective
      rw [map_natCast, map_zero]
      exact hq0
    have hdvd : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp hqp
    exact hne ((hq.dvd_iff_eq hp.ne_one).mp hdvd).symm
  refine ⟨K, inferInstance, φ, ζ, hζ_ne, hζ_pow, ?_⟩
  intro r hr hne0 hpow
  have hord : orderOf ζ ∣ q := orderOf_dvd_of_pow_eq_one hζ_pow
  have hord_eq : orderOf ζ = q := by
    rcases (Nat.dvd_prime hq).mp hord with h1 | hq'
    · exact absurd (orderOf_eq_one_iff.mp h1) hζ_ne
    · exact hq'
  have hdvd_r : q ∣ r := hord_eq ▸ orderOf_dvd_of_pow_eq_one hpow
  exact hne0 (Nat.eq_zero_of_dvd_of_lt hdvd_r hr)

/-- **Smolensky / Barrington–Straubing Exponential Size Lower Bound for Depth-2 `MOD_{p^k} ∘ AND`
Computing `MOD_q` (`bs94_mod_pk_and_mod_q_exp_size_lb`):**
For EVERY prime `p`, exponent `k ≥ 1`, prime `q ≠ p`, and `m ≥ 16 * (p ^ k) ^ 2`:
every depth-2 `MOD_{p^k} ∘ AND` circuit `C` (of arbitrary bottom fan-in, either polarity) on
`2 * m + q` variables computing `MOD_q` requires exponential size:
`2 ^ (d / 2) ≤ (2 * m + 1) * C.size` where `d = m / (16 * (p ^ k) ^ 2)`. -/
theorem bs94_mod_pk_and_mod_q_exp_size_lb {p k q m : Nat}
    [Fact p.Prime] [Fact q.Prime] (hne : p ≠ q) (_hk : 1 ≤ k)
    (hm : 16 * (p ^ k) ^ 2 ≤ m)
    (C : ModAndCircuit (p ^ k) (2 * m + q))
    (hcomp : ∀ x : Fin (2 * m + q) → Bool, C.eval x = modQFin q (2 * m + q) x) :
    2 ^ ((m / (16 * (p ^ k) ^ 2)) / 2) ≤ (2 * m + 1) * C.size := by
  classical
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  let a : Nat := p ^ k
  have ha1 : 1 ≤ a := Nat.pow_pos hp.pos
  let d : Nat := m / (16 * a ^ 2)
  have hd1 : 1 ≤ d := by
    dsimp only [d, a]
    exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa [sq] using hm)
  have h16 : 16 * a * a * d ≤ m := by
    have hmul := Nat.div_mul_le_self m (16 * a ^ 2)
    have heq : 16 * a * a * d = d * (16 * a ^ 2) := by ring
    rw [heq]; exact hmul
  -- Split gates by the size of their intersection with the first `2 * m` coordinates.
  let leftPart (S : Finset (Fin (2 * m + q))) : Finset (Fin (2 * m)) :=
    Finset.univ.filter fun i : Fin (2 * m) => Fin.castAdd q i ∈ S
  let heavyGates := C.gates.filter fun g => d < (leftPart g.2).card
  let lightGates := C.gates.filter fun g => (leftPart g.2).card ≤ d
  -- Bad inputs `x : Fin (2 * m) → Bool`: those triggering at least one heavy gate on its left part.
  let A : Finset (Fin (2 * m) → Bool) :=
    Finset.univ.filter fun x => ∀ g ∈ heavyGates, ¬ ∀ i ∈ leftPart g.2, x i = true
  have hA_card : 2 ^ (2 * m) ≤ A.card + C.size * 2 ^ (2 * m - (d + 1)) := by
    let Bad : Finset (Fin (2 * m) → Bool) := Aᶜ
    have hsum : A.card + Bad.card = 2 ^ (2 * m) := by
      have hcc := Finset.card_add_card_compl A
      have htot : Fintype.card (Fin (2 * m) → Bool) = 2 ^ (2 * m) := by
        simp [Fintype.card_pi, Fintype.card_bool]
      dsimp only [Bad]
      omega
    have hbad_le : Bad.card ≤ heavyGates.length * 2 ^ (2 * m - (d + 1)) := by
      have hgate_bad : ∀ g ∈ heavyGates,
          (Finset.univ.filter fun x : Fin (2 * m) → Bool =>
            ∀ i ∈ leftPart g.2, x i = true).card ≤ 2 ^ (2 * m - (d + 1)) := by
        intro g hg
        have hgt : d < (leftPart g.2).card := of_decide_eq_true (List.mem_filter.mp hg).2
        let L := leftPart g.2
        have hcard_eq : (Finset.univ.filter fun x : Fin (2 * m) → Bool =>
            ∀ i ∈ L, x i = true).card = 2 ^ (2 * m - L.card) := by
          have hinj : (Finset.univ.filter fun x : Fin (2 * m) → Bool => ∀ i ∈ L, x i = true).card =
              Fintype.card ((Lᶜ : Finset (Fin (2 * m))) → Bool) := by
            refine Finset.card_bij (fun x _ i => x i.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
            · intro x₁ hx₁ x₂ hx₂ heq
              funext i
              by_cases hi : i ∈ L
              · rw [(Finset.mem_filter.mp hx₁).2 i hi, (Finset.mem_filter.mp hx₂).2 i hi]
              · exact congrFun heq ⟨i, Finset.mem_compl.mpr hi⟩
            · intro v _
              refine ⟨fun i => if h : i ∈ L then true else v ⟨i, Finset.mem_compl.mpr h⟩, ?_, ?_⟩
              · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => by simp [hi]⟩
              · funext ⟨i, hi⟩
                have hni : i ∉ L := Finset.mem_compl.mp hi
                simp [hni]
          rw [hinj, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
            Finset.card_compl, Fintype.card_fin]
          simp [Fintype.card_bool]
        rw [hcard_eq]
        exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left (Nat.succ_le_of_lt hgt) (2 * m))
      have hsub : Bad ⊆ (heavyGates.toFinset).biUnion
          (fun g => Finset.univ.filter fun x : Fin (2 * m) → Bool =>
            ∀ i ∈ leftPart g.2, x i = true) := by
        intro x hx
        have hnotA : x ∉ A := Finset.mem_compl.mp hx
        have hex : ∃ g ∈ heavyGates, ∀ i ∈ leftPart g.2, x i = true := by
          by_contra hall
          exact hnotA (Finset.mem_filter.mpr ⟨Finset.mem_univ x, fun g hg hgx => hall ⟨g, hg, hgx⟩⟩)
        obtain ⟨g, hg, hgx⟩ := hex
        exact Finset.mem_biUnion.mpr ⟨g, List.mem_toFinset.mpr hg,
          Finset.mem_filter.mpr ⟨Finset.mem_univ x, hgx⟩⟩
      calc
        Bad.card
          ≤ ((heavyGates.toFinset).biUnion
              (fun g => Finset.univ.filter fun x : Fin (2 * m) → Bool =>
                ∀ i ∈ leftPart g.2, x i = true)).card := Finset.card_le_card hsub
        _ ≤ ∑ g ∈ heavyGates.toFinset, (Finset.univ.filter fun x : Fin (2 * m) → Bool =>
              ∀ i ∈ leftPart g.2, x i = true).card := Finset.card_biUnion_le
        _ ≤ ∑ _g ∈ heavyGates.toFinset, 2 ^ (2 * m - (d + 1)) :=
            Finset.sum_le_sum fun g hg => hgate_bad g (List.mem_toFinset.mp hg)
        _ = heavyGates.toFinset.card * 2 ^ (2 * m - (d + 1)) := by simp
        _ ≤ heavyGates.length * 2 ^ (2 * m - (d + 1)) :=
            Nat.mul_le_mul_right _ (List.toFinset_card_le heavyGates)
    have hlen_le : heavyGates.length ≤ C.size := List.length_filter_le _ _
    have hmul_le : heavyGates.length * 2 ^ (2 * m - (d + 1)) ≤
        C.size * 2 ^ (2 * m - (d + 1)) := Nat.mul_le_mul_right _ hlen_le
    omega
  -- Pad input `x : Fin (2 * m) → Bool` with `r` ones in the last `q` coordinates.
  let padInput (r : Fin q) (x : Fin (2 * m) → Bool) : Fin (2 * m + q) → Bool :=
    Fin.append x (fun j : Fin q => decide (j.val < r.val))
  have hpad_hw : ∀ (r : Fin q) (x : Fin (2 * m) → Bool),
      hammingWeightBool (padInput r x) = hammingWeightBool x + r.val := by
    intro r x
    dsimp only [hammingWeightBool, padInput]
    have hcard_eq_sum : ∀ {N : Nat} (v : Fin N → Bool),
        (Finset.univ.filter fun i : Fin N => v i = true).card =
        ∑ i : Fin N, if v i = true then 1 else 0 := fun v => by
      rw [Finset.sum_boole]; simp
    rw [hcard_eq_sum, hcard_eq_sum, Fin.sum_univ_add]
    have hleft : (∑ i : Fin (2 * m), if Fin.append x (fun j : Fin q => decide (j.val < r.val))
        (Fin.castAdd q i) = true then 1 else 0) =
        ∑ i : Fin (2 * m), if x i = true then 1 else 0 := by
      refine Finset.sum_congr rfl fun i _ => by simp [Fin.append_left]
    have hright : (∑ j : Fin q, if Fin.append x (fun j : Fin q => decide (j.val < r.val))
        (Fin.natAdd (2 * m) j) = true then 1 else 0) = r.val := by
      have h1 : (∑ j : Fin q, if Fin.append x (fun j : Fin q => decide (j.val < r.val))
          (Fin.natAdd (2 * m) j) = true then 1 else 0) =
          (Finset.univ.filter fun j : Fin q => j.val < r.val).card := by
        rw [Finset.sum_boole]
        simp only [Nat.cast_id]
        congr 1
        ext j
        simp [Fin.append_right]
      rw [h1]
      have hcard : (Finset.univ.filter fun j : Fin q => j.val < r.val).card = r.val := by
        have hinj : (Finset.univ.filter fun j : Fin q => j.val < r.val).card =
            (Finset.range r.val).card := by
          refine Finset.card_bij (fun j _ => j.val)
            (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
            (fun j₁ _ j₂ _ h => Fin.ext h)
            (fun k hk => ⟨⟨k, lt_trans (Finset.mem_range.mp hk) r.isLt⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
        rw [hinj, Finset.card_range]
      exact hcard
    rw [hleft, hright]
  -- For each `r : Fin q`, build the restricted light-gate polynomial `P_r : ZModMLPoly (p ^ k) (2 * m)`.
  let rightTrue (r : Fin q) (S : Finset (Fin (2 * m + q))) : Bool :=
    decide (∀ j : Fin q, Fin.natAdd (2 * m) j ∈ S → j.val < r.val)
  let lightPoly (r : Fin q) : ZModMLPoly (p ^ k) (2 * m) :=
    lightGates.foldl (fun acc g =>
      if rightTrue r g.2 then MultilinearPoly.add acc (MultilinearPoly.smul g.1 (monoPoly (leftPart g.2)))
      else acc) (MultilinearPoly.const C.offset)
  have hlight_deg : ∀ r : Fin q, (lightPoly r).degLe d := by
    intro r
    have hgen : ∀ (l : List (ZMod (p ^ k) × Finset (Fin (2 * m + q))))
        (init : ZModMLPoly (p ^ k) (2 * m)),
        init.degLe d → (∀ g ∈ l, (leftPart g.2).card ≤ d) →
        (l.foldl (fun acc g =>
          if rightTrue r g.2 then
            MultilinearPoly.add acc (MultilinearPoly.smul g.1 (monoPoly (leftPart g.2)))
          else acc) init).degLe d := by
      intro l
      induction l with
      | nil => intro init hi _; exact hi
      | cons g ls ih =>
          intro init hi hall
          refine ih _ ?_ (fun g' hg' => hall g' (List.mem_cons_of_mem _ hg'))
          by_cases hrt : rightTrue r g.2 = true
          · simp only [hrt, ↓reduceIte]
            have hg_deg : (MultilinearPoly.smul g.1 (monoPoly (R := ZMod (p ^ k)) (leftPart g.2))).degLe d :=
              MultilinearPoly.degLe_smul g.1
                (MultilinearPoly.degLe_mono (degLe_monoPoly _) (hall g (List.mem_cons_self ..)))
            simpa [Nat.max_self] using MultilinearPoly.degLe_add hi hg_deg
          · simp only [hrt, Bool.false_eq_true, ↓reduceIte]; exact hi
    exact hgen lightGates (MultilinearPoly.const C.offset)
      (MultilinearPoly.degLe_mono (MultilinearPoly.degLe_const _) (Nat.zero_le d))
      (fun g hg => of_decide_eq_true (List.mem_filter.mp hg).2)
  have hlight_agree : ∀ (r : Fin q) (x : Fin (2 * m) → Bool), x ∈ A →
      (lightPoly r).evalBool x = C.evalSum (padInput r x) := by
    intro r x hxA
    have hgate_eval : ∀ g : ZMod (p ^ k) × Finset (Fin (2 * m + q)),
        (if ∀ i ∈ g.2, padInput r x i = true then g.1 else 0) =
        if rightTrue r g.2 = true then
          (if ∀ i ∈ leftPart g.2, x i = true then g.1 else 0)
        else 0 := by
      intro g
      have hiff : (∀ i ∈ g.2, padInput r x i = true) ↔
          (rightTrue r g.2 = true ∧ ∀ i ∈ leftPart g.2, x i = true) := by
        constructor
        · intro hall
          refine ⟨decide_eq_true fun j hj => ?_, fun i hi => ?_⟩
          · have h := hall (Fin.natAdd (2 * m) j) hj
            simpa [padInput, Fin.append_right] using h
          · have h := hall (Fin.castAdd q i) (Finset.mem_filter.mp hi).2
            simpa [padInput, Fin.append_left] using h
        · rintro ⟨hrt, hl⟩ i hi
          refine Fin.addCases (fun i' => ?_) (fun j' => ?_) i hi
          · intro hi'
            have hmem : i' ∈ leftPart g.2 := Finset.mem_filter.mpr ⟨Finset.mem_univ i', hi'⟩
            simpa [padInput, Fin.append_left] using hl i' hmem
          · intro hj'
            have hlt := of_decide_eq_true hrt j' hj'
            simpa [padInput, Fin.append_right] using hlt
      by_cases hrt : rightTrue r g.2 = true
      · by_cases hl : ∀ i ∈ leftPart g.2, x i = true
        · have hall : ∀ i ∈ g.2, padInput r x i = true := hiff.mpr ⟨hrt, hl⟩
          rw [ite_eq_left_iff.mpr (fun h => absurd hall h),
            ite_eq_left_iff.mpr (fun h => absurd hrt h),
            ite_eq_left_iff.mpr (fun h => absurd hl h)]
        · have hnot : ¬ ∀ i ∈ g.2, padInput r x i = true := fun hall => hl (hiff.mp hall).2
          rw [ite_eq_right_iff.mpr (fun h => absurd h hnot),
            ite_eq_left_iff.mpr (fun h => absurd hrt h),
            ite_eq_right_iff.mpr (fun h => absurd h hl)]
      · have hnot : ¬ ∀ i ∈ g.2, padInput r x i = true := fun hall => hrt (hiff.mp hall).1
        rw [ite_eq_right_iff.mpr (fun h => absurd h hnot),
          ite_eq_right_iff.mpr (fun h => absurd h hrt)]
    have hfold_eval : ∀ (l : List (ZMod (p ^ k) × Finset (Fin (2 * m + q))))
        (init : ZModMLPoly (p ^ k) (2 * m)),
        ZModMLPoly.evalBool
          (l.foldl (fun acc g =>
            if rightTrue r g.2 then
              MultilinearPoly.add acc (MultilinearPoly.smul g.1 (monoPoly (leftPart g.2)))
            else acc) init) x =
        init.evalBool x + (l.map fun g => if ∀ i ∈ g.2, padInput r x i = true then g.1 else 0).sum := by
      intro l
      induction l with
      | nil => intro init; simp
      | cons g ls ih =>
          intro init
          simp only [List.foldl_cons, List.map_cons, List.sum_cons]
          rw [ih, hgate_eval g]
          by_cases hrt : rightTrue r g.2 = true
          · simp only [hrt, ↓reduceIte]
            have hstep : ZModMLPoly.evalBool
                (MultilinearPoly.add init (MultilinearPoly.smul g.1 (monoPoly (leftPart g.2)))) x =
                init.evalBool x + (if ∀ i ∈ leftPart g.2, x i = true then g.1 else 0) := by
              dsimp only [ZModMLPoly.evalBool]
              rw [MultilinearPoly.eval_add, MultilinearPoly.eval_smul, eval_monoPoly_bool]
              by_cases hl : ∀ i ∈ leftPart g.2, x i = true
              · rw [decide_eq_true hl, ite_eq_left_iff.mpr (fun h => absurd hl h)]
                simp [MultilinearPoly.boolToRing]
              · rw [decide_eq_false hl, ite_eq_right_iff.mpr (fun h => absurd h hl)]
                simp [MultilinearPoly.boolToRing]
            rw [hstep, add_assoc]
          · simp [hrt]
    dsimp only [lightPoly, ModAndCircuit.evalSum]
    rw [hfold_eval lightGates (MultilinearPoly.const C.offset)]
    simp only [ZModMLPoly.evalBool, MultilinearPoly.eval_const]
    congr 1
    -- All heavy gates contribute 0 on `x ∈ A`.
    have hsplit_sum : ∀ l : List (ZMod (p ^ k) × Finset (Fin (2 * m + q))),
        (∀ g ∈ l, d < (leftPart g.2).card → ¬ ∀ i ∈ leftPart g.2, x i = true) →
        ((l.filter fun g => (leftPart g.2).card ≤ d).map
          fun g => if ∀ i ∈ g.2, padInput r x i = true then g.1 else 0).sum =
        (l.map fun g => if ∀ i ∈ g.2, padInput r x i = true then g.1 else 0).sum := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons g ls ih =>
          intro hall
          by_cases hle : (leftPart g.2).card ≤ d
          · simp only [List.filter_cons, decide_eq_true hle, ↓reduceIte, List.map_cons, List.sum_cons]
            rw [ih fun g' hg' => hall g' (List.mem_cons_of_mem _ hg')]
          · have hgt : d < (leftPart g.2).card := Nat.lt_of_not_ge hle
            have hnotl : ¬ ∀ i ∈ leftPart g.2, x i = true := hall g (List.mem_cons_self ..) hgt
            have hg0 : (if ∀ i ∈ g.2, padInput r x i = true then g.1 else 0) = 0 := by
              rw [hgate_eval g]
              by_cases hrt : rightTrue r g.2 = true <;> simp [hrt, hnotl]
            simp only [List.filter_cons, decide_eq_false hle, Bool.false_eq_true, ↓reduceIte,
              List.map_cons, List.sum_cons, hg0, zero_add]
            exact ih fun g' hg' => hall g' (List.mem_cons_of_mem _ hg')
    exact hsplit_sum C.gates fun g hg hgt =>
      (Finset.mem_filter.mp hxA).2 g (List.mem_filter.mpr ⟨hg, decide_eq_true hgt⟩)
  -- Lift `lightPoly r` to `ZMod p` zero-indicator `Q_r` of degree `≤ (p ^ k - 1) * d`.
  let Q (r : Fin q) : ZModMLPoly p (2 * m) :=
    if C.acceptZero then
      MultilinearPoly.compl (primePowZeroIndPoly p k (2 * m) (lightPoly r))
    else
      primePowZeroIndPoly p k (2 * m) (lightPoly r)
  have hQ_deg : ∀ r : Fin q, (Q r).degLe ((p ^ k - 1) * d) := by
    intro r
    dsimp only [Q]
    cases C.acceptZero
    · exact primePowZeroIndPoly_degLe (hlight_deg r)
    · exact MultilinearPoly.degLe_compl (primePowZeroIndPoly_degLe (hlight_deg r))
  have hQ_eval : ∀ (r : Fin q) (x : Fin (2 * m) → Bool), x ∈ A →
      (Q r).evalBool x = if q ∣ (hammingWeightBool x + r.val) then (1 : ZMod p) else 0 := by
    intro r x hxA
    have hcomp_r := hcomp (padInput r x)
    have hagree := hlight_agree r x hxA
    have hdiv_iff : C.eval (padInput r x) = false ↔ q ∣ (hammingWeightBool x + r.val) := by
      rw [hcomp_r, modQFin, hpad_hw]
      simp
    dsimp only [Q]
    cases hpol : C.acceptZero with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [primePowZeroIndPoly_evalBool, hagree]
        have h0_iff : C.evalSum (padInput r x) = 0 ↔ q ∣ (hammingWeightBool x + r.val) := by
          rw [← hdiv_iff, ModAndCircuit.eval, hpol]
          simp
        by_cases hdvd : q ∣ (hammingWeightBool x + r.val)
        · simp [hdvd, h0_iff.mpr hdvd]
        · have hne0 : C.evalSum (padInput r x) ≠ 0 := fun h0 => hdvd (h0_iff.mp h0)
          simp [hdvd, hne0]
    | true =>
        simp only [↓reduceIte]
        dsimp only [ZModMLPoly.evalBool]
        rw [MultilinearPoly.eval_compl]
        change 1 - (primePowZeroIndPoly p k (2 * m) (lightPoly r)).evalBool x = _
        rw [primePowZeroIndPoly_evalBool, hagree]
        have hne_iff : C.evalSum (padInput r x) ≠ 0 ↔ q ∣ (hammingWeightBool x + r.val) := by
          rw [← hdiv_iff, ModAndCircuit.eval, hpol]
          simp
        by_cases hdvd : q ∣ (hammingWeightBool x + r.val)
        · simp [hdvd, hne_iff.mpr hdvd]
        · have h0 : C.evalSum (padInput r x) = 0 := by
            by_contra hne0; exact hdvd (hne_iff.mp hne0)
          simp [hdvd, h0]
  -- Adjoin a characteristic-`p` primitive `q`-th root of unity `ζ : K` and form `R(x) = ζ^{hw(x)}`.
  obtain ⟨K, instF, φ, ζ, hζ_ne, hζ_pow, _⟩ := exists_charP_root_of_unity (p := p) (q := q) hne
  let R : MultilinearPoly K (2 * m) :=
    MultilinearPoly.sumFin Finset.univ fun r : Fin q =>
      MultilinearPoly.smul (ζ ^ (q - r.val)) (MultilinearPoly.mapRingHom φ (Q r))
  have hR_deg : R.degLe ((p ^ k - 1) * d) := by
    intro S hS
    dsimp only [R, MultilinearPoly.sumFin, MultilinearPoly.smul, MultilinearPoly.mapRingHom]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [hQ_deg r S hS, map_zero, mul_zero]
  have hR_agree : ∀ x ∈ A, evalBoolPoly R x = ζ ^ hammingWeightBool x := by
    intro x hxA
    have hvec : MultilinearPoly.boolVecToRing (R := K) x =
        fun i => φ (MultilinearPoly.boolVecToRing (R := ZMod p) x i) := by
      funext i
      cases hx : x i <;> simp [MultilinearPoly.boolVecToRing, MultilinearPoly.boolToRing, hx]
    dsimp only [evalBoolPoly, R]
    rw [MultilinearPoly.eval_sumFin]
    have hterm : ∀ r : Fin q,
        MultilinearPoly.eval (MultilinearPoly.smul (ζ ^ (q - r.val))
          (MultilinearPoly.mapRingHom φ (Q r))) (MultilinearPoly.boolVecToRing x) =
        if q ∣ (hammingWeightBool x + r.val) then ζ ^ (q - r.val) else 0 := by
      intro r
      rw [MultilinearPoly.eval_smul, hvec, MultilinearPoly.eval_mapRingHom]
      change ζ ^ (q - r.val) * φ ((Q r).evalBool x) = _
      rw [hQ_eval r x hxA]
      by_cases hdvd : q ∣ (hammingWeightBool x + r.val) <;> simp [hdvd]
    simp_rw [hterm]
    let r₀ : Fin q := ⟨(q - hammingWeightBool x % q) % q, Nat.mod_lt _ hq.pos⟩
    have hr₀_dvd : q ∣ (hammingWeightBool x + r₀.val) := by
      have hmodlt : hammingWeightBool x % q < q := Nat.mod_lt _ hq.pos
      have hsum : (hammingWeightBool x + r₀.val) % q = 0 := by
        dsimp only [r₀]
        by_cases h0 : hammingWeightBool x % q = 0
        · rw [Nat.add_mod, h0]; simp
        · have hlt : q - hammingWeightBool x % q < q := by omega
          rw [Nat.mod_eq_of_lt hlt, Nat.add_mod, Nat.mod_eq_of_lt hlt]
          have : hammingWeightBool x % q + (q - hammingWeightBool x % q) = q := by omega
          rw [this, Nat.mod_self]
      exact Nat.dvd_of_mod_eq_zero hsum
    have huniq : ∀ r : Fin q, q ∣ (hammingWeightBool x + r.val) → r = r₀ := by
      intro r hr
      apply Fin.ext
      have h1 : (hammingWeightBool x + r.val) % q = 0 := Nat.mod_eq_zero_of_dvd hr
      have h2 : (hammingWeightBool x + r₀.val) % q = 0 := Nat.mod_eq_zero_of_dvd hr₀_dvd
      have hrlt : r.val < q := r.isLt
      have hr0lt : r₀.val < q := r₀.isLt
      have hmod1 : (hammingWeightBool x % q + r.val) % q = 0 := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact h1
      have hmod2 : (hammingWeightBool x % q + r₀.val) % q = 0 := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact h2
      have hlt_hw : hammingWeightBool x % q < q := Nat.mod_lt _ hq.pos
      by_cases h0 : hammingWeightBool x % q = 0
      · rw [h0, zero_add, Nat.mod_eq_of_lt hrlt] at hmod1
        rw [h0, zero_add, Nat.mod_eq_of_lt hr0lt] at hmod2
        omega
      · have hsum1 : hammingWeightBool x % q + r.val = q := by
          have hne0 : hammingWeightBool x % q + r.val ≠ 0 := by omega
          have hlt2q : hammingWeightBool x % q + r.val < 2 * q := by omega
          have hd := Nat.dvd_of_mod_eq_zero hmod1
          obtain ⟨c, hc⟩ := hd
          have hc1 : c = 1 := by
            by_cases hc0 : c = 0
            · rw [hc0, mul_zero] at hc; exact absurd hc hne0
            · have : c < 2 := by nlinarith
              omega
          rw [hc, hc1, mul_one]
        have hsum2 : hammingWeightBool x % q + r₀.val = q := by
          have hne0 : hammingWeightBool x % q + r₀.val ≠ 0 := by omega
          have hlt2q : hammingWeightBool x % q + r₀.val < 2 * q := by omega
          have hd := Nat.dvd_of_mod_eq_zero hmod2
          obtain ⟨c, hc⟩ := hd
          have hc1 : c = 1 := by
            by_cases hc0 : c = 0
            · rw [hc0, mul_zero] at hc; exact absurd hc hne0
            · have : c < 2 := by nlinarith
              omega
          rw [hc, hc1, mul_one]
        omega
    rw [Finset.sum_eq_single r₀]
    · simp only [hr₀_dvd, ↓reduceIte]
      have hpow_eq : ζ ^ (q - r₀.val) = ζ ^ hammingWeightBool x := by
        have hrem : (q - r₀.val) % q = hammingWeightBool x % q := by
          have h1 : (hammingWeightBool x + r₀.val) % q = 0 := Nat.mod_eq_zero_of_dvd hr₀_dvd
          have hr0lt : r₀.val < q := r₀.isLt
          have hlt_hw : hammingWeightBool x % q < q := Nat.mod_lt _ hq.pos
          by_cases h0 : hammingWeightBool x % q = 0
          · have hr00 : r₀.val = 0 := by
              have : (hammingWeightBool x % q + r₀.val) % q = 0 := by
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact h1
              rw [h0, zero_add, Nat.mod_eq_of_lt hr0lt] at this; exact this
            simp [hr00, h0]
          · have hsum2 : hammingWeightBool x % q + r₀.val = q := by
              have hmod2 : (hammingWeightBool x % q + r₀.val) % q = 0 := by
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact h1
              obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero hmod2
              have hc1 : c = 1 := by
                by_cases hc0 : c = 0
                · rw [hc0, mul_zero] at hc; omega
                · have : c < 2 := by nlinarith
                  omega
              rw [hc, hc1, mul_one]
            have hqr : q - r₀.val = hammingWeightBool x % q := by omega
            rw [hqr, Nat.mod_eq_of_lt hlt_hw]
        have hmod_pow : ∀ t : Nat, ζ ^ t = ζ ^ (t % q) := fun t => by
          conv_lhs => rw [← Nat.div_add_mod t q, pow_add, pow_mul, hζ_pow, one_pow, one_mul]
        rw [hmod_pow (q - r₀.val), hmod_pow (hammingWeightBool x), hrem]
      exact hpow_eq
    · intro r _ hne_r
      have hndvd : ¬ q ∣ (hammingWeightBool x + r.val) := fun hd => hne_r (huniq r hd)
      simp [hndvd]
    · intro h; exact absurd (Finset.mem_univ r₀) h
  -- Apply Smolensky's dimension bound and combine with the exponential binomial tail bound.
  have hdim := smolensky_root_dim_bound hζ_ne hζ_pow hq.pos A R hR_deg hR_agree
  let D : Nat := (p ^ k - 1) * d
  let t : Nat := D + 1
  have ht_le : t ≤ a * d := by
    dsimp only [t, D, a]
    have hmul_sub : (p ^ k - 1) * d + d = p ^ k * d := by
      have h1 : (p ^ k - 1) * d + 1 * d = (p ^ k - 1 + 1) * d := (Nat.add_mul (p ^ k - 1) 1 d).symm
      rw [Nat.one_mul, Nat.sub_add_cancel ha1] at h1
      exact h1
    omega
  have haad : a * d ≤ a * a * d := Nat.mul_le_mul_right d (Nat.le_mul_of_pos_right a ha1)
  have h16eq : 16 * (a * a * d) = 16 * a * a * d := by ring
  have h16ad : 16 * (a * d) ≤ m := le_trans (Nat.mul_le_mul_left 16 haad) (h16eq ▸ h16)
  have hmt_le : m + t ≤ 2 * m := by omega
  have htail_le : Nat.choose (2 * m) (m + t) ≤ C.size * 2 ^ (2 * m - (d + 1)) := by
    have hsum_all : ∑ j ∈ Finset.range (2 * m + 1), Nat.choose (2 * m) j = 2 ^ (2 * m) :=
      Nat.sum_range_choose (2 * m)
    have hmem : m + t ∈ Finset.range (2 * m + 1) := Finset.mem_range.mpr (by omega)
    have hsub : Finset.range (m + D + 1) ⊆ (Finset.range (2 * m + 1)).erase (m + t) := by
      intro j hj
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_range.mpr ?_⟩
      · have := Finset.mem_range.mp hj; dsimp only [t]; omega
      · have := Finset.mem_range.mp hj; omega
    have hsum_split : (∑ j ∈ Finset.range (m + D + 1), Nat.choose (2 * m) j) +
        Nat.choose (2 * m) (m + t) ≤ 2 ^ (2 * m) := by
      rw [← hsum_all, ← Finset.add_sum_erase _ _ hmem, add_comm (Nat.choose (2 * m) (m + t))]
      exact Nat.add_le_add_right (Finset.sum_le_sum_of_subset hsub) _
    have hdim' : A.card ≤ ∑ j ∈ Finset.range (m + D + 1), Nat.choose (2 * m) j := hdim
    omega
  have hexp := choose_tail_exp_lb ha1 hd1 ht_le h16
  have hmul : 2 ^ (2 * m) ≤ (2 * m + 1) * 2 ^ (d / 2 + 1) * (C.size * 2 ^ (2 * m - (d + 1))) :=
    Nat.le_trans hexp (Nat.mul_le_mul_left _ htail_le)
  have hd_le_2m : d + 1 ≤ 2 * m := by
    have h1 : d ≤ a * d := Nat.le_mul_of_pos_left d ha1
    omega
  have hpow_split : 2 ^ (2 * m) = 2 ^ (d + 1) * 2 ^ (2 * m - (d + 1)) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hd_le_2m]
  have hcancel : 2 ^ (d + 1) ≤ (2 * m + 1) * C.size * 2 ^ (d / 2 + 1) := by
    have hpos2 : 0 < 2 ^ (2 * m - (d + 1)) := Nat.pow_pos (by decide)
    have hrhs : (2 * m + 1) * 2 ^ (d / 2 + 1) * (C.size * 2 ^ (2 * m - (d + 1))) =
        ((2 * m + 1) * C.size * 2 ^ (d / 2 + 1)) * 2 ^ (2 * m - (d + 1)) := by ring
    rw [hpow_split, hrhs] at hmul
    exact Nat.le_of_mul_le_mul_right hmul hpos2
  have hpow_d : 2 ^ (d / 2) * 2 ^ (d / 2 + 1) ≤ 2 ^ (d + 1) := by
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hpos_half : 0 < 2 ^ (d / 2 + 1) := Nat.pow_pos (by decide)
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans hpow_d hcancel) hpos_half

end PNP.BS94ModCircuitLowerBoundTheorem
