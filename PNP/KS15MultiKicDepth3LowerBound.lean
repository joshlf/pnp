/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KS15MultiKicHardPolyCore
import PNP.KS15GreedyColoringAndChernoffCore
import PNP.GKPV12Depth2And3CodeWireBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Multi-`k`-ic Depth-Three Circuit Exponential Lower Bound (`KS '15` Theorem 2)

This module formalizes Sections 5 and 6 of Neeraj Kayal and Chandan Saha (*Multi-k-ic Depth Three
Circuit Lower Bound*, *32nd International Symposium on Theoretical Aspects of Computer Science
(STACS 2015)*, LIPIcs **30**, pp. 527–539, `https://doi.org/10.4230/LIPIcs.STACS.2015.527`):

1. **Gate Component Bounds (`Section 1`, Claim 7, Lemma 8, `[KS15-E3]`):**
   - `ks15_claim7_gateP1_evalDim_le_one`: `evalDim F A (prodGatePoly (evalUGate A (gateP1 P))) ≤ 1`
     over arbitrary `[Field F]`, cleanly handling zeroed linear forms;
   - `ks15_lemma8_gateP3_evalDim_le_two_pow` and `ks15_lemma8_gateP3_evalDim_le_rpow`:
     `evalDim F A (prodGatePoly (evalUGate A (gateP3 c k P))) ≤ 2 ^ (r_3 / (c * k))`;
   - `ks15_gate_evalDim_split_upper`: combines `Claim 7`, `Lemma 8`, and color splitting.
2. **AM-GM, `(1 + C / m)^m` Monotonicity, Lemma 9, & Corollary 10 (`Section 2`, `§5.2.2`):**
   - Proves `one_add_div_rpow_monotoneOn` via `u / (1 + u) ≤ Real.log (1 + u)` and AM-GM via
     `Real.add_one_le_exp` to obtain `ks15_lemma9_tildeGate_evalDim_bound` (`|A| ≤ (1 + δ) n`)
     and `ks15_cor10_gate_evalDim_bound`.
3. **Repaired Lemma 11 (`Section 3`, `§5.3`, `[KS15-E3]`, `[P2-KS15-CATCH-1]`):**
   - Proves `two_rpow_le_one_add` (`0 ≤ t ≤ 1 → (2 : ℝ) ^ t ≤ 1 + t`), the universal repaired
     product factor bound `ks15_e3_catch1_base_factor_le` for **all** `k ≥ 2`, `c ≥ 3`,
     `Δ = 2 ^ (2 * c * k)`, the tighter `k ≥ 4` bound (`ks15_e3_k_ge4_base_factor_le`), the full
     single-term evaluation-dimension bound `ks15_lemma11_term_evalDim_bound`, and explicit
     counterexamples (`ks15_catch1_k1_counterexample` at `k = 1`, `ks15_e3_l1147_typo_counterexample`
     for KS '15 p. 537 line 1147).
4. **Chernoff Union Bound & Main Theorem 2 (`Section 4`, `Lemma 12`, `[KS15-E4]`, `k ≥ 2`):**
   - Sets `c = 3`, `Δ = 2 ^ (6 * k)`, and `δ = ln(1 + 2^{-(3k+2)}) / (2 ln(k + 1))` across the
     two-sided Chernoff union bound (`[KS15-E4]`: `|A| ∉ [(1 - δ)n, (1 + δ)n]` plus all active
     `(j, i)` pairs over all `s` terms), proving `ks15_thm2_multiKic_depth3_exp_lb_of_embedding`,
     `ks15_thm2_multiKic_depth3_nat_lb_of_embedding`, and infinite/finite-field specializations:
     for every `k ≥ 2`, `n ≥ 2 ^ (27 * k)`, and field `F` with `k + 1 ≤ |F|`, every multi-`k`-ic
     depth-three circuit computing `ks15HardPoly F k n` has top fan-in at least
     `2 ^ (n / 2 ^ (25 * k))`.
-/

set_option autoImplicit false

namespace PNP.KS15MultiKicDepth3LowerBound

open scoped BigOperators
open PNP.KNS16ExpanderEvalDimROABPCore
open PNP.KS15MultiKicHardPolyCore
open PNP.KS15GreedyColoringAndChernoffCore
open PNP.GKPV12Depth2And3CodeWireBounds

/-! ## Section 1: Gate Component Bounds (`Claim 7`, `Lemma 8`, & Combined Split) -/

section GateComponentBounds

/-- **KS '15 Claim 7 (`[KS15-E3]` Fixed):**
Every form in `gateP1 P` touches at most `1` `x`-variable, so under `evalUGate A` its product
has `evalDim F A _ ≤ 1` (including `0` if a linear form vanishes identically). -/
theorem ks15_claim7_gateP1_evalDim_le_one {F : Type} [Field F] {n : Nat}
    (A : Finset (Fin (2 * n))) (P : List (AffLinearForm F (4 * n))) :
    evalDim F A (prodGatePoly (evalUGate A (gateP1 P))) ≤ 1 := by
  apply evalDim_prodGatePoly_le_one_of_card_le_one
  intro ℓ' hℓ'
  obtain ⟨ℓ, hℓ, rfl⟩ := List.mem_map.mp hℓ'
  rw [varSupport_restrictX]
  exact mem_gateP1_card hℓ

/-- **KS '15 Lemma 8 (`Nat` exponent form):**
Assuming `1 ≤ c` and `1 ≤ k`, every gate `P` satisfies
`evalDim F A (prodGatePoly (evalUGate A (gateP3 c k P))) ≤ 2 ^ (r_3 / (c * k))`. -/
theorem ks15_lemma8_gateP3_evalDim_le_two_pow {F : Type} [Field F] {n c k : Nat}
    (hc : 1 ≤ c) (hk : 1 ≤ k)
    (A : Finset (Fin (2 * n))) (P : List (AffLinearForm F (4 * n))) :
    evalDim F A (prodGatePoly (evalUGate A (gateP3 c k P))) ≤
      2 ^ (rVarCount (gateP3 c k P) / (c * k)) := by
  calc
    evalDim F A (prodGatePoly (evalUGate A (gateP3 c k P)))
        ≤ 2 ^ (evalUGate A (gateP3 c k P)).length := evalDim_prodGatePoly_le_two_pow F A _
    _ = 2 ^ (gateP3 c k P).length := by simp [evalUGate]
    _ ≤ 2 ^ (rVarCount (gateP3 c k P) / (c * k)) :=
        Nat.pow_le_pow_right (by norm_num)
          ((Nat.le_div_iff_mul_le (Nat.mul_pos hc hk)).mpr (gateP3_length_mul_le_r3 c k P))

/-- **KS '15 Lemma 8 (`Real` exponent form):**
Assuming `1 ≤ c` and `1 ≤ k`, `(evalDim F A (prodGatePoly (evalUGate A (gateP3 c k P))) : ℝ) ≤
(2 : ℝ) ^ ((r_3 : ℝ) / ((c * k : Nat) : ℝ))`. -/
theorem ks15_lemma8_gateP3_evalDim_le_rpow {F : Type} [Field F] {n c k : Nat}
    (hc : 1 ≤ c) (hk : 1 ≤ k)
    (A : Finset (Fin (2 * n))) (P : List (AffLinearForm F (4 * n))) :
    (evalDim F A (prodGatePoly (evalUGate A (gateP3 c k P))) : ℝ) ≤
      (2 : ℝ) ^ ((rVarCount (gateP3 c k P) : ℝ) / ((c * k : Nat) : ℝ)) := by
  have hlen : evalDim F A (prodGatePoly (evalUGate A (gateP3 c k P))) ≤ 2 ^ (gateP3 c k P).length := by
    calc
      evalDim F A (prodGatePoly (evalUGate A (gateP3 c k P)))
          ≤ 2 ^ (evalUGate A (gateP3 c k P)).length := evalDim_prodGatePoly_le_two_pow F A _
      _ = 2 ^ (gateP3 c k P).length := by simp [evalUGate]
  have hlen_real : (evalDim F A (prodGatePoly (evalUGate A (gateP3 c k P))) : ℝ) ≤
      (2 : ℝ) ^ (((gateP3 c k P).length : Nat) : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hlen
  have hck_pos : (0 : ℝ) < ((c * k : Nat) : ℝ) := by exact_mod_cast Nat.mul_pos hc hk
  have hexp : ((gateP3 c k P).length : ℝ) ≤
      (rVarCount (gateP3 c k P) : ℝ) / ((c * k : Nat) : ℝ) := by
    rw [le_div_iff₀ hck_pos]
    exact_mod_cast gateP3_length_mul_le_r3 c k P
  exact hlen_real.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)

/-- Combined split upper bound on `evalDim F A (evalUAlgHom A (prodGatePoly P))` across `P^{(1)}`,
`P̃^{(2)}`, `P'^{(2)}`, and `P^{(3)}`. -/
theorem ks15_gate_evalDim_split_upper {F : Type} [Field F] {n c k q : Nat}
    (hc : 1 ≤ c) (hk : 1 ≤ k) (A : Finset (Fin (2 * n)))
    (P : List (AffLinearForm F (4 * n)))
    (col : Fin (gateP2 c k P).length → Fin q) (tau : Fin q → Nat) :
    (evalDim F A (evalUAlgHom A (prodGatePoly P)) : ℝ) ≤
      (evalDim F A (prodGatePoly (evalUGate A (tildeGate (gateP2 c k P) col tau A))) : ℝ) *
        (2 : ℝ) ^ ((primeGate (gateP2 c k P) col tau A).length : ℝ) *
        (2 : ℝ) ^ ((rVarCount (gateP3 c k P) : ℝ) / ((c * k : Nat) : ℝ)) := by
  have hnat : evalDim F A (evalUAlgHom A (prodGatePoly P)) ≤
      evalDim F A (prodGatePoly (evalUGate A (tildeGate (gateP2 c k P) col tau A))) *
      2 ^ (primeGate (gateP2 c k P) col tau A).length *
      evalDim F A (prodGatePoly (evalUGate A (gateP3 c k P))) := by
    calc
      evalDim F A (evalUAlgHom A (prodGatePoly P))
          ≤ evalDim F A (prodGatePoly (evalUGate A (gateP1 P))) *
              evalDim F A (prodGatePoly (evalUGate A (gateP2 c k P))) *
              evalDim F A (prodGatePoly (evalUGate A (gateP3 c k P))) :=
            evalDim_evalU_gate_le_prod c k A P
      _ ≤ 1 * (evalDim F A (prodGatePoly (evalUGate A (tildeGate (gateP2 c k P) col tau A))) *
              2 ^ (primeGate (gateP2 c k P) col tau A).length) *
              evalDim F A (prodGatePoly (evalUGate A (gateP3 c k P))) := by
            refine Nat.mul_le_mul_right _ (Nat.mul_le_mul ?_ ?_)
            · exact ks15_claim7_gateP1_evalDim_le_one A P
            · exact evalDim_colorSplit_le (gateP2 c k P) col tau A
      _ = evalDim F A (prodGatePoly (evalUGate A (tildeGate (gateP2 c k P) col tau A))) *
            2 ^ (primeGate (gateP2 c k P) col tau A).length *
            evalDim F A (prodGatePoly (evalUGate A (gateP3 c k P))) := by ring
  have hreal : (evalDim F A (evalUAlgHom A (prodGatePoly P)) : ℝ) ≤
      (evalDim F A (prodGatePoly (evalUGate A (tildeGate (gateP2 c k P) col tau A))) : ℝ) *
        (2 : ℝ) ^ ((primeGate (gateP2 c k P) col tau A).length : ℝ) *
        (evalDim F A (prodGatePoly (evalUGate A (gateP3 c k P))) : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hnat
  refine hreal.trans (mul_le_mul_of_nonneg_left (ks15_lemma8_gateP3_evalDim_le_rpow hc hk A P) ?_)
  positivity

end GateComponentBounds

/-! ## Section 2: AM-GM, `(1 + C / m)^m` Monotonicity, `Lemma 9`, & `Corollary 10` -/

section Lemma9AndCor10

/-- Individual-degree monomial bound for `prodGatePoly (evalUGate A T)`:
`evalDim F A (prodGatePoly (evalUGate A T)) ≤ ∏ x ∈ A, (occCount (evalUGate A T) x + 1)`. -/
theorem evalDim_prodGatePoly_evalUGate_le_prod_occCount {F : Type} [Field F] {n : Nat}
    (A : Finset (Fin (2 * n))) (T : List (AffLinearForm F (4 * n))) :
    evalDim F A (prodGatePoly (evalUGate A T)) ≤
      ∏ x ∈ A, (occCount (evalUGate A T) x + 1) := by
  refine (evalDim_le_prod_degreeOf_add_one F A _).trans ?_
  refine Finset.prod_le_prod fun x _ => ?_
  exact Nat.add_le_add_right (prodGatePoly_degreeOf_le_occCount (evalUGate A T) x) 1

/-- Standard logarithmic lower bound `u / (1 + u) ≤ Real.log (1 + u)` for all `0 ≤ u`. -/
theorem div_one_add_le_log {u : ℝ} (hu : 0 ≤ u) : u / (1 + u) ≤ Real.log (1 + u) := by
  have hpos : 0 < (1 + u)⁻¹ := inv_pos.mpr (by linarith)
  have hlog := Real.log_le_sub_one_of_pos hpos
  rw [Real.log_inv] at hlog
  have hid : (1 + u)⁻¹ - 1 = -(u / (1 + u)) := by
    have hne : 1 + u ≠ 0 := by linarith
    field_simp
    ring
  linarith

/-- Monotonicity of `m ↦ (1 + C / m) ^ m` on `m > 0` whenever `C ≥ 0`. -/
theorem one_add_div_rpow_monotoneOn (C : ℝ) (hC : 0 ≤ C) :
    MonotoneOn (fun m : ℝ => (1 + C / m) ^ m) (Set.Ioi 0) := by
  let g : ℝ → ℝ := fun m => m * Real.log (1 + C / m)
  have hderiv : ∀ m ∈ Set.Ioi (0 : ℝ),
      HasDerivAt g (Real.log (1 + C / m) - (C / m) / (1 + C / m)) m := by
    intro m hm
    have hm_pos : 0 < m := hm
    have hm_ne : m ≠ 0 := ne_of_gt hm_pos
    have h1_pos : 0 < 1 + C / m := by positivity
    have h1_ne : 1 + C / m ≠ 0 := ne_of_gt h1_pos
    have hinv : HasDerivAt (fun t : ℝ => 1 + C * t⁻¹) (C * (-(m ^ 2)⁻¹)) m :=
      ((hasDerivAt_inv hm_ne).const_mul C).const_add 1
    have hfun : (fun t : ℝ => 1 + C / t) = fun t : ℝ => 1 + C * t⁻¹ :=
      funext fun t => by rw [div_eq_mul_inv]
    have hdiv : HasDerivAt (fun t : ℝ => 1 + C / t) (C * (-(m ^ 2)⁻¹)) m := by
      rw [hfun]
      exact hinv
    have hlog := hdiv.log h1_ne
    have hprod := (hasDerivAt_id m).mul hlog
    have hval : 1 * Real.log (1 + C / m) + m * (C * (-(m ^ 2)⁻¹) / (1 + C / m)) =
        Real.log (1 + C / m) - (C / m) / (1 + C / m) := by
      field_simp [hm_ne, h1_ne]
      ring
    rw [← hval]
    exact hprod
  have hcont : ContinuousOn g (Set.Ioi 0) :=
    fun m hm => (hderiv m hm).continuousAt.continuousWithinAt
  have hg_mono : MonotoneOn g (Set.Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0) hcont
    · intro m hm
      rw [interior_Ioi] at hm
      exact (hderiv m hm).differentiableAt.differentiableWithinAt
    · intro m hm
      rw [interior_Ioi] at hm
      rw [(hderiv m hm).deriv]
      have hm_pos : 0 < m := hm
      linarith [div_one_add_le_log (show 0 ≤ C / m by positivity)]
  intro m₁ hm₁ m₂ hm₂ hle
  dsimp only
  have h1 : 0 < 1 + C / m₁ := by have := (Set.mem_Ioi.mp hm₁); positivity
  have h2 : 0 < 1 + C / m₂ := by have := (Set.mem_Ioi.mp hm₂); positivity
  rw [Real.rpow_def_of_pos h1, Real.rpow_def_of_pos h2, mul_comm _ m₁, mul_comm _ m₂]
  exact Real.exp_le_exp.mpr (hg_mono hm₁ hm₂ hle)

/-- Self-contained AM-GM inequality on finite nonempty sets via `t ≤ exp(t - 1)`. -/
theorem am_gm_finset_prod_le {ι : Type*} (A : Finset ι) (hne : A.Nonempty)
    (f : ι → ℝ) (hf : ∀ x ∈ A, 0 < f x) :
    (∏ x ∈ A, f x) ≤ ((∑ x ∈ A, f x) / (A.card : ℝ)) ^ A.card := by
  classical
  let m : ℝ := A.card
  have hm_pos : 0 < m := by
    dsimp only [m]
    exact_mod_cast hne.card_pos
  have hsum_pos : 0 < ∑ x ∈ A, f x := Finset.sum_pos (fun x hx => hf x hx) hne
  let μ : ℝ := (∑ x ∈ A, f x) / m
  have hμ_pos : 0 < μ := div_pos hsum_pos hm_pos
  have hle_exp : ∀ x ∈ A, f x / μ ≤ Real.exp (f x / μ - 1) := fun x _ => by
    linarith [Real.add_one_le_exp (f x / μ - 1)]
  have hprod_le : (∏ x ∈ A, (f x / μ)) ≤ ∏ x ∈ A, Real.exp (f x / μ - 1) := by
    have hind : ∀ s : Finset ι, (∀ x ∈ s, 0 ≤ f x / μ) →
        (∀ x ∈ s, f x / μ ≤ Real.exp (f x / μ - 1)) →
        (∏ x ∈ s, (f x / μ)) ≤ ∏ x ∈ s, Real.exp (f x / μ - 1) := by
      intro s
      induction s using Finset.induction with
      | empty => intros; simp
      | insert a s ha ih =>
          intro h0 hle
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (hle a (Finset.mem_insert_self _ _))
            (ih (fun x hx => h0 x (Finset.mem_insert_of_mem hx))
              (fun x hx => hle x (Finset.mem_insert_of_mem hx)))
            (Finset.prod_nonneg fun x hx => h0 x (Finset.mem_insert_of_mem hx))
            (le_of_lt (Real.exp_pos _))
    exact hind A (fun x hx => div_nonneg (le_of_lt (hf x hx)) (le_of_lt hμ_pos)) hle_exp
  have hexp_sum : (∏ x ∈ A, Real.exp (f x / μ - 1)) = 1 := by
    rw [← Real.exp_sum]
    have hsum0 : (∑ x ∈ A, (f x / μ - 1)) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul, mul_one]
      dsimp only [μ, m]
      have hm_ne : m ≠ 0 := ne_of_gt hm_pos
      have hs_ne : (∑ x ∈ A, f x) ≠ 0 := ne_of_gt hsum_pos
      field_simp
      ring
    rw [hsum0, Real.exp_zero]
  have hdiv : (∏ x ∈ A, f x) / μ ^ A.card = ∏ x ∈ A, (f x / μ) := by
    rw [Finset.prod_div_distrib, Finset.prod_const]
  rw [← hdiv, hexp_sum, div_le_one (pow_pos hμ_pos _)] at hprod_le
  exact hprod_le

/-- **KS '15 Lemma 9 (Deterministic AM-GM + Monotonicity Form, `§5.2.2`):**
Whenever `|A| ≤ (1 + δ) n` and the total `tildeGate` occurrence sum across `A` satisfies
`∑ x ∈ A, e_x ≤ (1 + δ) * (1 - 2^{-(M - 1)}) * rQ / 2`, we have
`evalDim F A (prodGatePoly (evalUGate A (tildeGate Q col tau A))) ≤
  ((1 - 2^{-(M - 1)}) * rQ / (2 * n) + 1) ^ ((1 + δ) * n)`.
(Notice Lemma 9 needs ONLY the upper tail `|A| ≤ (1 + δ) * n`, never `|A| ≥ (1 - δ) * n`.) -/
theorem ks15_lemma9_tildeGate_evalDim_bound {F : Type} [Field F] {n M q : Nat}
    (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 ≤ δ)
    (Q : List (AffLinearForm F (4 * n))) (col : Fin Q.length → Fin q)
    (tau : Fin q → Nat) (A : Finset (Fin (2 * n)))
    (hA_ub : (A.card : ℝ) ≤ (1 + δ) * (n : ℝ))
    (hsum_ub : (∑ x ∈ A, (occCount (evalUGate A (tildeGate Q col tau A)) x : ℝ)) ≤
      (1 + δ) * (1 - 1 / (2 : ℝ) ^ (M - 1)) * (rVarCount Q : ℝ) / 2) :
    (evalDim F A (prodGatePoly (evalUGate A (tildeGate Q col tau A))) : ℝ) ≤
      ((1 - 1 / (2 : ℝ) ^ (M - 1)) * (rVarCount Q : ℝ) / (2 * (n : ℝ)) + 1) ^
        ((1 + δ) * (n : ℝ)) := by
  have hM_fac : 0 ≤ 1 - 1 / (2 : ℝ) ^ (M - 1) := by
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (M - 1) := by
      exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hpow,
      show (1 / (1 : ℝ)) = 1 by norm_num]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hbase_ge_one : 1 ≤ (1 - 1 / (2 : ℝ) ^ (M - 1)) * (rVarCount Q : ℝ) / (2 * (n : ℝ)) + 1 := by
    have hnn : 0 ≤ (1 - 1 / (2 : ℝ) ^ (M - 1)) * (rVarCount Q : ℝ) / (2 * (n : ℝ)) := by
      positivity
    linarith
  have hexp_nn : 0 ≤ (1 + δ) * (n : ℝ) := by positivity
  by_cases hAne : A.Nonempty
  · have hnat : evalDim F A (prodGatePoly (evalUGate A (tildeGate Q col tau A))) ≤
        ∏ x ∈ A, (occCount (evalUGate A (tildeGate Q col tau A)) x + 1) :=
      evalDim_prodGatePoly_evalUGate_le_prod_occCount A (tildeGate Q col tau A)
    have hcast : (evalDim F A (prodGatePoly (evalUGate A (tildeGate Q col tau A))) : ℝ) ≤
        ∏ x ∈ A, ((occCount (evalUGate A (tildeGate Q col tau A)) x : ℝ) + 1) := by
      exact_mod_cast hnat
    have hf_pos : ∀ x ∈ A, (0 : ℝ) < (occCount (evalUGate A (tildeGate Q col tau A)) x : ℝ) + 1 :=
      fun x _ => by positivity
    have ham := am_gm_finset_prod_le A hAne
      (fun x => (occCount (evalUGate A (tildeGate Q col tau A)) x : ℝ) + 1) hf_pos
    let S_tilde : ℝ := ∑ x ∈ A, (occCount (evalUGate A (tildeGate Q col tau A)) x : ℝ)
    let C : ℝ := (1 + δ) * (1 - 1 / (2 : ℝ) ^ (M - 1)) * (rVarCount Q : ℝ) / 2
    have hC : 0 ≤ C := by dsimp only [C]; positivity
    have hm_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hAne.card_pos
    have hsum_eq : (∑ x ∈ A, ((occCount (evalUGate A (tildeGate Q col tau A)) x : ℝ) + 1)) /
        (A.card : ℝ) = 1 + S_tilde / (A.card : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hm_ne : (A.card : ℝ) ≠ 0 := ne_of_gt hm_pos
      dsimp only [S_tilde]
      field_simp
      ring
    have hpow_m : ((∑ x ∈ A, ((occCount (evalUGate A (tildeGate Q col tau A)) x : ℝ) + 1)) /
          (A.card : ℝ)) ^ A.card ≤
        (1 + C / (A.card : ℝ)) ^ (A.card : ℝ) := by
      rw [hsum_eq, ← Real.rpow_natCast]
      refine Real.rpow_le_rpow (by positivity) ?_ (le_of_lt hm_pos)
      have hdiv : S_tilde / (A.card : ℝ) ≤ C / (A.card : ℝ) :=
        div_le_div_of_nonneg_right hsum_ub (le_of_lt hm_pos)
      linarith
    have hmono := one_add_div_rpow_monotoneOn C hC hm_pos (by positivity : (0 : ℝ) < (1 + δ) * n) hA_ub
    have hcancel : 1 + C / ((1 + δ) * (n : ℝ)) =
        (1 - 1 / (2 : ℝ) ^ (M - 1)) * (rVarCount Q : ℝ) / (2 * (n : ℝ)) + 1 := by
      dsimp only [C]
      have h1δ : 1 + δ ≠ 0 := by linarith
      have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      field_simp
      ring
    calc
      (evalDim F A (prodGatePoly (evalUGate A (tildeGate Q col tau A))) : ℝ)
          ≤ ∏ x ∈ A, ((occCount (evalUGate A (tildeGate Q col tau A)) x : ℝ) + 1) := hcast
      _ ≤ ((∑ x ∈ A, ((occCount (evalUGate A (tildeGate Q col tau A)) x : ℝ) + 1)) /
            (A.card : ℝ)) ^ A.card := ham
      _ ≤ (1 + C / (A.card : ℝ)) ^ (A.card : ℝ) := hpow_m
      _ ≤ (1 + C / ((1 + δ) * (n : ℝ))) ^ ((1 + δ) * (n : ℝ)) := hmono
      _ = ((1 - 1 / (2 : ℝ) ^ (M - 1)) * (rVarCount Q : ℝ) / (2 * (n : ℝ)) + 1) ^
            ((1 + δ) * (n : ℝ)) := by rw [hcancel]
  · rw [Finset.not_nonempty_iff_eq_empty] at hAne
    subst hAne
    have hle1 : evalDim F (∅ : Finset (Fin (2 * n)))
        (prodGatePoly (evalUGate ∅ (tildeGate Q col tau ∅))) ≤ 1 := by
      have h := evalDim_prodGatePoly_evalUGate_le_prod_occCount (F := F)
        (∅ : Finset (Fin (2 * n))) (tildeGate Q col tau ∅)
      simpa using h
    have hreal1 : (evalDim F (∅ : Finset (Fin (2 * n)))
        (prodGatePoly (evalUGate ∅ (tildeGate Q col tau ∅))) : ℝ) ≤ 1 := by
      exact_mod_cast hle1
    exact hreal1.trans (Real.one_le_rpow hbase_ge_one hexp_nn)

/-- **KS '15 Corollary 10:**
Combined deterministic upper bound on `evalDim F A (evalUAlgHom A (prodGatePoly P))` given
`|A| ≤ (1 + δ) n`, occurrence sum `≤ (1 + δ) (1 - 2^{-(c k - 1)}) r_2 / 2`, and
`thr = n / (q * Δ)`. -/
theorem ks15_cor10_gate_evalDim_bound {F : Type} [Field F] {n c k q : Nat}
    (hn : 1 ≤ n) (hc : 1 ≤ c) (hk : 1 ≤ k) (hq : 1 ≤ q) {δ Δ : ℝ}
    (hδ : 0 ≤ δ) (hΔ : 0 < Δ)
    (A : Finset (Fin (2 * n))) (P : List (AffLinearForm F (4 * n)))
    (col : Fin (gateP2 c k P).length → Fin q)
    (hA_ub : (A.card : ℝ) ≤ (1 + δ) * (n : ℝ))
    (hsum_ub :
      (∑ x ∈ A, (occCount (evalUGate A
        (tildeGate (gateP2 c k P) col
          (fun j => tauThreshold (colorClass (gateP2 c k P) col j) (c * k)
            ((n : ℝ) / ((q : ℝ) * Δ))) A)) x : ℝ)) ≤
        (1 + δ) * (1 - 1 / (2 : ℝ) ^ (c * k - 1)) * (rVarCount (gateP2 c k P) : ℝ) / 2) :
    let Q := gateP2 c k P
    (evalDim F A (evalUAlgHom A (prodGatePoly P)) : ℝ) ≤
      ((1 - 1 / (2 : ℝ) ^ (c * k - 1)) * (rVarCount Q : ℝ) / (2 * (n : ℝ)) + 1) ^
          ((1 + δ) * (n : ℝ)) *
        (2 : ℝ) ^ ((n : ℝ) / Δ) *
        (2 : ℝ) ^ ((rVarCount (gateP3 c k P) : ℝ) / ((c * k : Nat) : ℝ)) := by
  intro Q
  let thr : ℝ := (n : ℝ) / ((q : ℝ) * Δ)
  let tau : Fin q → Nat := fun j => tauThreshold (colorClass Q col j) (c * k) thr
  have hck : 1 ≤ c * k := Nat.mul_pos hc hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hthr_pos : 0 < thr := div_pos hn_pos (mul_pos hq_pos hΔ)
  have hQ_bnd : ∀ ℓ ∈ Q, 2 ≤ (xSupport ℓ).card ∧ (xSupport ℓ).card ≤ c * k := fun ℓ hℓ =>
    mem_gateP2_card hℓ
  have hprime_lt : ((primeGate Q col tau A).length : ℝ) < (q : ℝ) * thr :=
    primeGate_length_lt hq Q col hQ_bnd hthr_pos A
  have hprime_n : ((primeGate Q col tau A).length : ℝ) ≤ (n : ℝ) / Δ := by
    have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
    have hmul : (q : ℝ) * thr = (n : ℝ) / Δ := by
      dsimp only [thr]
      field_simp
    linarith
  have h2prime : (2 : ℝ) ^ ((primeGate Q col tau A).length : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / Δ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hprime_n
  have hlem9 := ks15_lemma9_tildeGate_evalDim_bound (F := F) hn hδ Q col tau A hA_ub hsum_ub
  have hsplit := ks15_gate_evalDim_split_upper (F := F) hc hk A P col tau
  have hfac1 : 0 ≤ ((1 - 1 / (2 : ℝ) ^ (c * k - 1)) * (rVarCount Q : ℝ) / (2 * (n : ℝ)) + 1) ^
      ((1 + δ) * (n : ℝ)) := by
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (c * k - 1) := by exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
    have hfac : 0 ≤ 1 - 1 / (2 : ℝ) ^ (c * k - 1) := by
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hpow,
        show (1 / (1 : ℝ)) = 1 by norm_num]
    have hbase : 0 ≤ (1 - 1 / (2 : ℝ) ^ (c * k - 1)) * (rVarCount Q : ℝ) / (2 * (n : ℝ)) + 1 := by
      positivity
    exact Real.rpow_nonneg hbase _
  have hfac2 : 0 ≤ (2 : ℝ) ^ ((rVarCount (gateP3 c k P) : ℝ) / ((c * k : Nat) : ℝ)) := by positivity
  calc
    (evalDim F A (evalUAlgHom A (prodGatePoly P)) : ℝ)
        ≤ (evalDim F A (prodGatePoly (evalUGate A (tildeGate Q col tau A))) : ℝ) *
            (2 : ℝ) ^ ((primeGate Q col tau A).length : ℝ) *
            (2 : ℝ) ^ ((rVarCount (gateP3 c k P) : ℝ) / ((c * k : Nat) : ℝ)) := hsplit
    _ ≤ ((1 - 1 / (2 : ℝ) ^ (c * k - 1)) * (rVarCount Q : ℝ) / (2 * (n : ℝ)) + 1) ^
            ((1 + δ) * (n : ℝ)) *
          (2 : ℝ) ^ ((n : ℝ) / Δ) *
          (2 : ℝ) ^ ((rVarCount (gateP3 c k P) : ℝ) / ((c * k : Nat) : ℝ)) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul hlem9 h2prime (by positivity) hfac1) hfac2

end Lemma9AndCor10

/-! ## Section 3: Repaired `Lemma 11` (`[KS15-E3]`, `[P2-KS15-CATCH-1]` `k ≥ 2`) & Counterexamples -/

section Lemma11Repaired

/-- Convexity inequality used in `KS '15 §5.3` (`2^t ≤ 1 + t` for `0 ≤ t ≤ 1`). -/
theorem two_rpow_le_one_add {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (2 : ℝ) ^ t ≤ 1 + t := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log 2))
    (by linarith : (0 : ℝ) ≤ 1 - t) ht0 (by ring : (1 - t) + t = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  rw [Real.rpow_def_of_pos (by norm_num), mul_comm (Real.log 2) t]
  have h2 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  rw [h2] at hconv
  linarith

/-- Core `α`-maximization bound for **all `k ≥ 2` and `c ≥ 3`**:
`((1 - 2^{-(c k - 1)}) α k + 1) * (1 + 2 (1 - α) / c) ≤ (k + 1) * (1 - (8 / 9) * 2^{-(c k)})`.
Notice this matches `3 * (1 - (8 / 9) / 64) = 71 / 24` with exact equality at `k = 2, c = 3`. -/
theorem ks15_e3_catch1_universal_quad_le {k c : Nat} (hk : 2 ≤ k) (hc : 3 ≤ c)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ((1 - 1 / (2 : ℝ) ^ (c * k - 1)) * α * (k : ℝ) + 1) * (1 + 2 * (1 - α) / (c : ℝ)) ≤
      ((k : ℝ) + 1) * (1 - (8 / 9 : ℝ) / (2 : ℝ) ^ (c * k)) := by
  have hck6 : 6 ≤ c * k := by nlinarith
  have hpow_ge : (64 : ℝ) ≤ (2 : ℝ) ^ (c * k) := by
    have h64 : 2 ^ 6 ≤ 2 ^ (c * k) := Nat.pow_le_pow_right (by norm_num) hck6
    have : (64 : Nat) ≤ 2 ^ (c * k) := by simpa using h64
    exact_mod_cast this
  let x : ℝ := 1 / (2 : ℝ) ^ (c * k)
  have hx_pos : 0 < x := by dsimp only [x]; positivity
  have hx_le : x ≤ 1 / 64 := by
    dsimp only [x]
    exact one_div_le_one_div_of_le (by norm_num) hpow_ge
  have h2ck1 : 1 / (2 : ℝ) ^ (c * k - 1) = 2 * x := by
    have h1 : c * k = 1 + (c * k - 1) := by omega
    have hpow2 : (2 : ℝ) ^ (c * k) = 2 * (2 : ℝ) ^ (c * k - 1) := by
      conv_lhs => rw [h1, pow_add, pow_one]
    have hpos1 : (2 : ℝ) ^ (c * k - 1) ≠ 0 := by positivity
    dsimp only [x]
    rw [hpow2]
    field_simp
  rw [h2ck1]
  let t : ℝ := 1 - α
  have ht0 : 0 ≤ t := by dsimp only [t]; linarith
  have ht1 : t ≤ 1 := by dsimp only [t]; linarith
  let A : ℝ := (1 - 2 * x) * (k : ℝ)
  have hA_nn : 0 ≤ A := by
    dsimp only [A]
    nlinarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hquad : ((1 - 2 * x) * α * (k : ℝ) + 1) * (1 + 2 * (1 - α) / (c : ℝ)) ≤
      (A + 1) + t * (2 * (A + 1) / (c : ℝ) - A) := by
    have hid : ((1 - 2 * x) * α * (k : ℝ) + 1) * (1 + 2 * (1 - α) / (c : ℝ)) =
        (A + 1) + t * (2 * (A + 1) / (c : ℝ) - A) - (2 * A / (c : ℝ)) * t ^ 2 := by
      dsimp only [A, t]
      have hne : (c : ℝ) ≠ 0 := ne_of_gt hc_pos
      field_simp
      ring
    have hsub : 0 ≤ (2 * A / (c : ℝ)) * t ^ 2 := by positivity
    linarith
  have hck_case : ((c = 3 ∧ k = 2) ∨ 4 ≤ c ∨ 3 ≤ k) := by omega
  rcases hck_case with ⟨rfl, rfl⟩ | hc4 | hk3
  · have h64 : (2 : ℝ) ^ (3 * 2) = 64 := by norm_num
    have hx64 : x = 1 / 64 := by dsimp only [x]; rw [h64]
    have hA64 : A = 31 / 16 := by dsimp only [A]; rw [hx64]; norm_num
    simp only [Nat.cast_ofNat]
    have hrhs : ((2 : ℝ) + 1) * (1 - (8 / 9 : ℝ) / (2 : ℝ) ^ (3 * 2)) = 71 / 24 := by
      rw [h64]; norm_num
    rw [hrhs]
    refine hquad.trans ?_
    rw [hA64]
    norm_num at ht0 ht1 ⊢
    nlinarith
  · have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hc_ge4 : (4 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc4
    have hA_ge1 : (31 / 16 : ℝ) ≤ A := by
      dsimp only [A]
      nlinarith
    have hslope : 2 * (A + 1) / (c : ℝ) - A ≤ 0 := by
      rw [sub_nonpos, div_le_iff₀ hc_pos]
      nlinarith
    have htop : (A + 1) ≤ ((k : ℝ) + 1) * (1 - (8 / 9 : ℝ) * x) := by
      have hid1 : A + 1 = ((k : ℝ) + 1) - 2 * (k : ℝ) * x := by dsimp only [A]; ring
      have hid2 : ((k : ℝ) + 1) * (1 - (8 / 9 : ℝ) * x) = ((k : ℝ) + 1) - (8 / 9 : ℝ) * ((k : ℝ) + 1) * x := by
        ring
      rw [hid1, hid2]
      nlinarith
    have hts : t * (2 * (A + 1) / (c : ℝ) - A) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 hslope
    rw [show (8 / 9 : ℝ) / (2 : ℝ) ^ (c * k) = (8 / 9 : ℝ) * x by dsimp only [x]; ring]
    linarith
  · have hk_ge3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
    have hc_ge3 : (3 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    have hA_ge2 : (2 : ℝ) < A := by
      dsimp only [A]
      nlinarith
    have hslope : 2 * (A + 1) / (c : ℝ) - A ≤ 0 := by
      rw [sub_nonpos, div_le_iff₀ hc_pos]
      nlinarith
    have htop : (A + 1) ≤ ((k : ℝ) + 1) * (1 - (8 / 9 : ℝ) * x) := by
      have hid1 : A + 1 = ((k : ℝ) + 1) - 2 * (k : ℝ) * x := by dsimp only [A]; ring
      have hid2 : ((k : ℝ) + 1) * (1 - (8 / 9 : ℝ) * x) = ((k : ℝ) + 1) - (8 / 9 : ℝ) * ((k : ℝ) + 1) * x := by
        ring
      rw [hid1, hid2]
      nlinarith
    have hts : t * (2 * (A + 1) / (c : ℝ) - A) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 hslope
    rw [show (8 / 9 : ℝ) / (2 : ℝ) ^ (c * k) = (8 / 9 : ℝ) * x by dsimp only [x]; ring]
    linarith

/-- **Repaired Universal Factor Bound (`[KS15-E3]`, `[P2-KS15-CATCH-1]` `k ≥ 2`, `c ≥ 3`):**
`((1 - 2^{-(c k - 1)}) α k + 1) * (1 + 2 (1 - α) / c) * (1 + 2^{-(2 c k)}) ≤
  (k + 1) * (1 - 2^{-(c k + 1)})`. -/
theorem ks15_e3_catch1_base_factor_le {k c : Nat} (hk : 2 ≤ k) (hc : 3 ≤ c)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ((1 - 1 / (2 : ℝ) ^ (c * k - 1)) * α * (k : ℝ) + 1) *
        (1 + 2 * (1 - α) / (c : ℝ)) * (1 + 1 / (2 : ℝ) ^ (2 * c * k)) ≤
      ((k : ℝ) + 1) * (1 - 1 / (2 : ℝ) ^ (c * k + 1)) := by
  have hck6 : 6 ≤ c * k := by nlinarith
  let x : ℝ := 1 / (2 : ℝ) ^ (c * k)
  have hx_pos : 0 < x := by dsimp only [x]; positivity
  have hx_le : x ≤ 1 / 64 := by
    dsimp only [x]
    have h64 : 2 ^ 6 ≤ 2 ^ (c * k) := Nat.pow_le_pow_right (by norm_num) hck6
    have h64r : (64 : ℝ) ≤ (2 : ℝ) ^ (c * k) := by exact_mod_cast show (64 : Nat) ≤ 2 ^ (c * k) by simpa using h64
    exact one_div_le_one_div_of_le (by norm_num) h64r
  have hx2 : 1 / (2 : ℝ) ^ (2 * c * k) = x ^ 2 := by
    dsimp only [x]
    rw [show 2 * c * k = c * k + c * k by ring, pow_add, one_div_pow]
    ring
  have hx_half : 1 / (2 : ℝ) ^ (c * k + 1) = x / 2 := by
    dsimp only [x]
    rw [pow_succ]
    ring
  have hquad := ks15_e3_catch1_universal_quad_le hk hc hα0 hα1
  have hmul : (1 - (8 / 9 : ℝ) * x) * (1 + x ^ 2) ≤ 1 - x / 2 := by
    have hpoly : (1 - (8 / 9 : ℝ) * x) * (1 + x ^ 2) - (1 - x / 2) =
        x * (x * (1 - (8 / 9 : ℝ) * x) - 7 / 18) := by ring
    have hbr : x * (1 - (8 / 9 : ℝ) * x) - 7 / 18 ≤ 0 := by nlinarith
    nlinarith [hx_pos, hbr]
  have hk_pos : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
  rw [hx2, hx_half]
  calc
    ((1 - 1 / (2 : ℝ) ^ (c * k - 1)) * α * (k : ℝ) + 1) *
        (1 + 2 * (1 - α) / (c : ℝ)) * (1 + x ^ 2)
        ≤ (((k : ℝ) + 1) * (1 - (8 / 9 : ℝ) / (2 : ℝ) ^ (c * k))) * (1 + x ^ 2) :=
          mul_le_mul_of_nonneg_right hquad (by positivity)
    _ = ((k : ℝ) + 1) * ((1 - (8 / 9 : ℝ) * x) * (1 + x ^ 2)) := by
          dsimp only [x]; ring
    _ ≤ ((k : ℝ) + 1) * (1 - x / 2) := mul_le_mul_of_nonneg_left hmul hk_pos

/-- **Tighter `[KS15-E3]` `k ≥ 4` strengthening:**
For `4 ≤ k` and `3 ≤ c`, the factor improves to `(k + 1) * (1 - 1 / (2 : ℝ) ^ (c * k))`. -/
theorem ks15_e3_k_ge4_base_factor_le {k c : Nat} (hk : 4 ≤ k) (hc : 3 ≤ c)
    {α : ℝ} (_hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ((1 - 1 / (2 : ℝ) ^ (c * k - 1)) * α * (k : ℝ) + 1) *
        (1 + 2 * (1 - α) / (c : ℝ)) * (1 + 1 / (2 : ℝ) ^ (2 * c * k)) ≤
      ((k : ℝ) + 1) * (1 - 1 / (2 : ℝ) ^ (c * k)) := by
  have hck12 : 12 ≤ c * k := by nlinarith
  let x : ℝ := 1 / (2 : ℝ) ^ (c * k)
  have hx_pos : 0 < x := by dsimp only [x]; positivity
  have hx_le : x ≤ 1 / 4096 := by
    dsimp only [x]
    have h4096 : 2 ^ 12 ≤ 2 ^ (c * k) := Nat.pow_le_pow_right (by norm_num) hck12
    have h4096r : (4096 : ℝ) ≤ (2 : ℝ) ^ (c * k) := by
      exact_mod_cast show (4096 : Nat) ≤ 2 ^ (c * k) by simpa using h4096
    exact one_div_le_one_div_of_le (by norm_num) h4096r
  have h2ck1 : 1 / (2 : ℝ) ^ (c * k - 1) = 2 * x := by
    have h1 : c * k = 1 + (c * k - 1) := by omega
    have hpow2 : (2 : ℝ) ^ (c * k) = 2 * (2 : ℝ) ^ (c * k - 1) := by
      conv_lhs => rw [h1, pow_add, pow_one]
    have hpos1 : (2 : ℝ) ^ (c * k - 1) ≠ 0 := by positivity
    dsimp only [x]; rw [hpow2]; field_simp
  have hx2 : 1 / (2 : ℝ) ^ (2 * c * k) = x ^ 2 := by
    dsimp only [x]; rw [show 2 * c * k = c * k + c * k by ring, pow_add, one_div_pow]; ring
  rw [h2ck1, hx2]
  let t : ℝ := 1 - α
  have ht0 : 0 ≤ t := by dsimp only [t]; linarith
  let A : ℝ := (1 - 2 * x) * (k : ℝ)
  have hk_ge4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hc_ge3 : (3 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hc_pos : (0 : ℝ) < (c : ℝ) := by linarith
  have hA_gt2 : (3 : ℝ) < A := by dsimp only [A]; nlinarith
  have hslope : 2 * (A + 1) / (c : ℝ) - A ≤ 0 := by
    rw [sub_nonpos, div_le_iff₀ hc_pos]; nlinarith
  have hquad : ((1 - 2 * x) * α * (k : ℝ) + 1) * (1 + 2 * (1 - α) / (c : ℝ)) ≤ A + 1 := by
    have hid : ((1 - 2 * x) * α * (k : ℝ) + 1) * (1 + 2 * (1 - α) / (c : ℝ)) =
        (A + 1) + t * (2 * (A + 1) / (c : ℝ) - A) - (2 * A / (c : ℝ)) * t ^ 2 := by
      dsimp only [A, t]; have hne : (c : ℝ) ≠ 0 := ne_of_gt hc_pos; field_simp; ring
    have h1 : 0 ≤ (2 * A / (c : ℝ)) * t ^ 2 := by positivity
    nlinarith [ht0, hslope]
  have htop : (A + 1) ≤ ((k : ℝ) + 1) * (1 - (8 / 5 : ℝ) * x) := by
    have hid1 : A + 1 = ((k : ℝ) + 1) - 2 * (k : ℝ) * x := by dsimp only [A]; ring
    have hid2 : ((k : ℝ) + 1) * (1 - (8 / 5 : ℝ) * x) = ((k : ℝ) + 1) - (8 / 5 : ℝ) * ((k : ℝ) + 1) * x := by
      ring
    rw [hid1, hid2]; nlinarith
  have hmul : (1 - (8 / 5 : ℝ) * x) * (1 + x ^ 2) ≤ 1 - x := by
    have hpoly : (1 - (8 / 5 : ℝ) * x) * (1 + x ^ 2) - (1 - x) =
        x * (x * (1 - (8 / 5 : ℝ) * x) - 3 / 5) := by ring
    have hbr : x * (1 - (8 / 5 : ℝ) * x) - 3 / 5 ≤ 0 := by nlinarith
    nlinarith [hx_pos, hbr]
  have hk_pos : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
  calc
    ((1 - 2 * x) * α * (k : ℝ) + 1) * (1 + 2 * (1 - α) / (c : ℝ)) * (1 + x ^ 2)
        ≤ (((k : ℝ) + 1) * (1 - (8 / 5 : ℝ) * x)) * (1 + x ^ 2) :=
          mul_le_mul_of_nonneg_right (hquad.trans htop) (by positivity)
    _ = ((k : ℝ) + 1) * ((1 - (8 / 5 : ℝ) * x) * (1 + x ^ 2)) := by ring
    _ ≤ ((k : ℝ) + 1) * (1 - x) := mul_le_mul_of_nonneg_left hmul hk_pos

/-- **`[P2-KS15-CATCH-1]` `k = 1` Counterexample:**
Over `k = 1`, `c = 3`: at `α = 1`, including the `1 + 2^{-2c}` factor breaks `(k + 1) * (1 - 2^{-c})`;
moreover, at `α = 1 / 2`, the product factor reaches `11 / 6 > 7 / 4 = 2 * (1 - 2^{-3})` even before
multiplying by `1 + 2^{-6}`. Thus `k ≥ 2` is genuinely necessary for `KS '15 Lemma 11`. -/
theorem ks15_catch1_k1_counterexample :
    (∀ c : Nat, 3 ≤ c →
      ((2 : ℝ) * (1 - 1 / (2 : ℝ) ^ c)) <
        ((1 - 1 / (2 : ℝ) ^ (c * 1 - 1)) * (1 : ℝ) * 1 + 1) *
          (1 + 2 * (1 - (1 : ℝ)) / (c : ℝ)) * (1 + 1 / (2 : ℝ) ^ (2 * c * 1))) ∧
    ((2 : ℝ) * (1 - 1 / (2 : ℝ) ^ (3 * 1))) <
      ((1 - 1 / (2 : ℝ) ^ (3 * 1 - 1)) * (1 / 2 : ℝ) * 1 + 1) *
        (1 + 2 * (1 - (1 / 2 : ℝ)) / (3 : ℝ)) := by
  constructor
  · intro c hc
    have hpow2 : (2 : ℝ) ^ (c * 1) = 2 * (2 : ℝ) ^ (c * 1 - 1) := by
      have h1 : c * 1 = 1 + (c * 1 - 1) := by omega
      conv_lhs => rw [h1, pow_add, pow_one]
    have h1 : ((1 - 1 / (2 : ℝ) ^ (c * 1 - 1)) * (1 : ℝ) * 1 + 1) *
          (1 + 2 * (1 - (1 : ℝ)) / (c : ℝ)) = 2 * (1 - 1 / (2 : ℝ) ^ c) := by
      have hc0 : (c : ℝ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
      have hp0 : (2 : ℝ) ^ (c * 1 - 1) ≠ 0 := by positivity
      have hp1 : c * 1 = c := mul_one c
      rw [← hp1, hpow2]
      field_simp
      ring
    rw [h1]
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * c * 1) := by positivity
    have hbase : 0 < 2 * (1 - 1 / (2 : ℝ) ^ c) := by
      have h2cn : 2 ≤ 2 ^ c := by simpa using Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ c)
      have h2c : (2 : ℝ) ≤ (2 : ℝ) ^ c := by exact_mod_cast h2cn
      have hdiv : 1 / (2 : ℝ) ^ c ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2c
      linarith
    have hgt : (1 : ℝ) < 1 + 1 / (2 : ℝ) ^ (2 * c * 1) := by
      have hp : (0 : ℝ) < 1 / (2 : ℝ) ^ (2 * c * 1) := by positivity
      linarith
    nlinarith
  · norm_num

/-- **`[KS15-E3]` `KS '15` p. 537 Line 1147 Literal Typo Counterexample:**
The literal intermediate inequality `(1 - 2^{-(c k - 1)}) k + 1 ≤ (1 - 2^{-(c k - 1)}) (k + 1)`
written in `KS '15` fails for every `c ≥ 1` and `k ≥ 1` (`1 > 1 - 2^{-(c k - 1)}`). -/
theorem ks15_e3_l1147_typo_counterexample {c k : Nat} (_hc : 1 ≤ c) (_hk : 1 ≤ k) :
    (1 - 1 / (2 : ℝ) ^ (c * k - 1)) * ((k : ℝ) + 1) <
      (1 - 1 / (2 : ℝ) ^ (c * k - 1)) * (k : ℝ) + 1 := by
  have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ (c * k - 1) := by positivity
  linarith

/-- **Repaired KS '15 Lemma 11 (Deterministic Term Bound, `k ≥ 2`, `c ≥ 3`):**
For any multi-`k`-ic gate `P` (`2 ≤ k`, `3 ≤ c`, `1 ≤ n`, `1 ≤ q`, `Δ = 2 ^ (2 * c * k)`),
if `|A| ≤ (1 + δ) n` and the `tildeGate` occurrence sum is at most
`(1 + δ) * (1 - 2^{-(c k - 1)}) * r_2 / 2`, then
`evalDim F A (evalUAlgHom A (prodGatePoly P)) ≤ ((1 - 2^{-(c k + 1)}) * (k + 1))^n * (k + 1)^{δ n}`. -/
theorem ks15_lemma11_term_evalDim_bound {F : Type} [Field F] {n c k q : Nat}
    (hn : 1 ≤ n) (hc : 3 ≤ c) (hk : 2 ≤ k) (hq : 1 ≤ q) {δ : ℝ} (hδ : 0 ≤ δ)
    (A : Finset (Fin (2 * n))) {P : List (AffLinearForm F (4 * n))}
    (hP : IsMultiKicGate k P) (col : Fin (gateP2 c k P).length → Fin q)
    (hA_ub : (A.card : ℝ) ≤ (1 + δ) * (n : ℝ))
    (hsum_ub :
      (∑ x ∈ A, (occCount (evalUGate A
        (tildeGate (gateP2 c k P) col
          (fun j => tauThreshold (colorClass (gateP2 c k P) col j) (c * k)
            ((n : ℝ) / ((q : ℝ) * (2 : ℝ) ^ (2 * c * k)))) A)) x : ℝ)) ≤
        (1 + δ) * (1 - 1 / (2 : ℝ) ^ (c * k - 1)) * (rVarCount (gateP2 c k P) : ℝ) / 2) :
    (evalDim F A (evalUAlgHom A (prodGatePoly P)) : ℝ) ≤
      ((1 - 1 / (2 : ℝ) ^ (c * k + 1)) * ((k : ℝ) + 1)) ^ n *
        ((k : ℝ) + 1) ^ (δ * (n : ℝ)) := by
  let Δ : ℝ := (2 : ℝ) ^ (2 * c * k)
  have hΔ : 0 < Δ := by dsimp only [Δ]; positivity
  have hc1 : 1 ≤ c := by omega
  have hk1 : 1 ≤ k := by omega
  have hcor10 := ks15_cor10_gate_evalDim_bound hn hc1 hk1 hq hδ hΔ A P col hA_ub hsum_ub
  dsimp only at hcor10
  have hr23 : rVarCount (gateP2 c k P) + rVarCount (gateP3 c k P) ≤ 2 * k * n :=
    rVarCount_p2_add_p3_le c k hP
  have hkn_pos : (0 : ℝ) < 2 * (k : ℝ) * (n : ℝ) := by positivity
  let α : ℝ := (rVarCount (gateP2 c k P) : ℝ) / (2 * (k : ℝ) * (n : ℝ))
  have hα0 : 0 ≤ α := by dsimp only [α]; positivity
  have hα1 : α ≤ 1 := by
    dsimp only [α]
    rw [div_le_one hkn_pos]
    have hle : rVarCount (gateP2 c k P) ≤ 2 * k * n := by omega
    exact_mod_cast hle
  have hr2_eq : (rVarCount (gateP2 c k P) : ℝ) / (2 * (n : ℝ)) = α * (k : ℝ) := by
    dsimp only [α]
    have hk_ne : (k : ℝ) ≠ 0 := by positivity
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    field_simp
  have hr3_le : (rVarCount (gateP3 c k P) : ℝ) / ((c * k : Nat) : ℝ) ≤
      (2 * (1 - α) / (c : ℝ)) * (n : ℝ) := by
    have hr3_nat : (rVarCount (gateP3 c k P) : ℝ) ≤
        2 * (k : ℝ) * (n : ℝ) - (rVarCount (gateP2 c k P) : ℝ) := by
      have hcast : (rVarCount (gateP2 c k P) : ℝ) + (rVarCount (gateP3 c k P) : ℝ) ≤
          2 * (k : ℝ) * (n : ℝ) := by exact_mod_cast hr23
      linarith
    have hr3_alpha : (rVarCount (gateP3 c k P) : ℝ) ≤ (1 - α) * (2 * (k : ℝ) * (n : ℝ)) := by
      have hid : (1 - α) * (2 * (k : ℝ) * (n : ℝ)) =
          2 * (k : ℝ) * (n : ℝ) - (rVarCount (gateP2 c k P) : ℝ) := by
        dsimp only [α]
        have hne : 2 * (k : ℝ) * (n : ℝ) ≠ 0 := ne_of_gt hkn_pos
        field_simp
      linarith
    have hck_pos : (0 : ℝ) < ((c * k : Nat) : ℝ) := by exact_mod_cast Nat.mul_pos hc1 hk1
    rw [div_le_iff₀ hck_pos]
    calc
      (rVarCount (gateP3 c k P) : ℝ)
          ≤ (1 - α) * (2 * (k : ℝ) * (n : ℝ)) := hr3_alpha
      _ = (2 * (1 - α) / (c : ℝ)) * (n : ℝ) * ((c * k : Nat) : ℝ) := by
          push_cast
          have hc_ne : (c : ℝ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
          field_simp
  let B₁ : ℝ := (1 - 1 / (2 : ℝ) ^ (c * k - 1)) * α * (k : ℝ) + 1
  have hfac_ck : 0 ≤ 1 - 1 / (2 : ℝ) ^ (c * k - 1) := by
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (c * k - 1) := by
      exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hpow,
      show (1 / (1 : ℝ)) = 1 by norm_num]
  have hB1_ge1 : 1 ≤ B₁ := by
    dsimp only [B₁]
    have : 0 ≤ (1 - 1 / (2 : ℝ) ^ (c * k - 1)) * α * k := by positivity
    linarith
  have hB1_le : B₁ ≤ (k : ℝ) + 1 := by
    dsimp only [B₁]
    have hle1 : 1 - 1 / (2 : ℝ) ^ (c * k - 1) ≤ 1 := by
      have : 0 ≤ 1 / (2 : ℝ) ^ (c * k - 1) := by positivity
      linarith
    nlinarith [show 0 ≤ α * (k : ℝ) by positivity, show 0 ≤ (k : ℝ) by positivity]
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have hsplit_B1 : B₁ ^ ((1 + δ) * (n : ℝ)) = B₁ ^ (n : ℝ) * B₁ ^ (δ * (n : ℝ)) := by
    rw [show (1 + δ) * (n : ℝ) = (n : ℝ) + δ * (n : ℝ) by ring]
    exact Real.rpow_add (by linarith) _ _
  have htail_B1 : B₁ ^ (δ * (n : ℝ)) ≤ ((k : ℝ) + 1) ^ (δ * (n : ℝ)) :=
    Real.rpow_le_rpow (by linarith) hB1_le (by positivity)
  have h2_prime : (2 : ℝ) ^ ((n : ℝ) / Δ) ≤ (1 + 1 / Δ) ^ (n : ℝ) := by
    have h1Δ : 1 ≤ Δ := by
      dsimp only [Δ]
      exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
    have h01 : 0 ≤ 1 / Δ ∧ 1 / Δ ≤ 1 := ⟨by positivity, (div_le_one hΔ).mpr h1Δ⟩
    have hexp : (n : ℝ) / Δ = (1 / Δ) * (n : ℝ) := by ring
    rw [hexp, Real.rpow_mul (by norm_num)]
    exact Real.rpow_le_rpow (by positivity) (two_rpow_le_one_add h01.1 h01.2) hn_nn
  have h2_r3 : (2 : ℝ) ^ ((rVarCount (gateP3 c k P) : ℝ) / ((c * k : Nat) : ℝ)) ≤
      (1 + 2 * (1 - α) / (c : ℝ)) ^ (n : ℝ) := by
    have hrpow : (2 : ℝ) ^ ((rVarCount (gateP3 c k P) : ℝ) / ((c * k : Nat) : ℝ)) ≤
        (2 : ℝ) ^ ((2 * (1 - α) / (c : ℝ)) * (n : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hr3_le
    refine hrpow.trans ?_
    rw [Real.rpow_mul (by norm_num)]
    have hc_ge3 : (3 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    have ht0 : 0 ≤ 2 * (1 - α) / (c : ℝ) := by positivity
    have ht1 : 2 * (1 - α) / (c : ℝ) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    exact Real.rpow_le_rpow (by positivity) (two_rpow_le_one_add ht0 ht1) hn_nn
  have hprod_n : B₁ ^ (n : ℝ) * (1 + 2 * (1 - α) / (c : ℝ)) ^ (n : ℝ) * (1 + 1 / Δ) ^ (n : ℝ) ≤
      ((1 - 1 / (2 : ℝ) ^ (c * k + 1)) * ((k : ℝ) + 1)) ^ n := by
    have hB1_eq : B₁ = (1 - 1 / (2 : ℝ) ^ (c * k - 1)) * α * (k : ℝ) + 1 := rfl
    rw [← Real.mul_rpow (by linarith) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast ((1 - 1 / (2 : ℝ) ^ (c * k + 1)) * ((k : ℝ) + 1)) n]
    refine Real.rpow_le_rpow (by positivity) ?_ hn_nn
    dsimp only [Δ]
    rw [hB1_eq, mul_comm (1 - 1 / (2 : ℝ) ^ (c * k + 1))]
    exact ks15_e3_catch1_base_factor_le hk hc hα0 hα1
  have hB1_rew : ((1 - 1 / (2 : ℝ) ^ (c * k - 1)) * (rVarCount (gateP2 c k P) : ℝ) / (2 * (n : ℝ)) + 1) =
      B₁ := by
    dsimp only [B₁]
    rw [mul_div_assoc, hr2_eq]
    ring
  rw [hB1_rew] at hcor10
  calc
    (evalDim F A (evalUAlgHom A (prodGatePoly P)) : ℝ)
        ≤ B₁ ^ ((1 + δ) * (n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / Δ) *
            (2 : ℝ) ^ ((rVarCount (gateP3 c k P) : ℝ) / ((c * k : Nat) : ℝ)) := hcor10
    _ = (B₁ ^ (n : ℝ) * (2 : ℝ) ^ ((n : ℝ) / Δ) *
            (2 : ℝ) ^ ((rVarCount (gateP3 c k P) : ℝ) / ((c * k : Nat) : ℝ))) *
          B₁ ^ (δ * (n : ℝ)) := by rw [hsplit_B1]; ring
    _ ≤ (B₁ ^ (n : ℝ) * (1 + 1 / Δ) ^ (n : ℝ) * (1 + 2 * (1 - α) / (c : ℝ)) ^ (n : ℝ)) *
          ((k : ℝ) + 1) ^ (δ * (n : ℝ)) := by
        refine mul_le_mul ?_ htail_B1 (by positivity) (by positivity)
        refine mul_le_mul (mul_le_mul_of_nonneg_left h2_prime (by positivity)) h2_r3
          (by positivity) (by positivity)
    _ = (B₁ ^ (n : ℝ) * (1 + 2 * (1 - α) / (c : ℝ)) ^ (n : ℝ) * (1 + 1 / Δ) ^ (n : ℝ)) *
          ((k : ℝ) + 1) ^ (δ * (n : ℝ)) := by ring
    _ ≤ ((1 - 1 / (2 : ℝ) ^ (c * k + 1)) * ((k : ℝ) + 1)) ^ n *
          ((k : ℝ) + 1) ^ (δ * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hprod_n (by positivity)

end Lemma11Repaired

/-! ## Section 4: Chernoff Union Bound (`[KS15-E4]`, `Lemma 12`) & Main `Theorem 2` (`k ≥ 2`) -/

section Lemma12AndTheorem2

/-- Congruence for `FinDist.prob` under pointwise equivalence (invariant across `DecidablePred`). -/
theorem finDist_prob_congr {Ω : Type*} [Fintype Ω] (μ : FinDist Ω)
    {P Q : Ω → Prop} [DecidablePred P] [DecidablePred Q] (h : ∀ ω, P ω ↔ Q ω) :
    μ.prob P = μ.prob Q := by
  unfold FinDist.prob
  congr 1
  ext ω
  simp [h]

/-- Monotonicity of `FinDist.prob` under pointwise implication. -/
theorem finDist_prob_mono {Ω : Type*} [Fintype Ω] (μ : FinDist Ω)
    {P Q : Ω → Prop} [DecidablePred P] [DecidablePred Q] (h : ∀ ω, P ω → Q ω) :
    μ.prob P ≤ μ.prob Q := by
  unfold FinDist.prob
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun ω _ _ => μ.nonneg ω)
  intro ω hω
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
  exact h ω hω

/-- Finite union bound on `FinDist.prob` over an arbitrary `Finset α`. -/
theorem finDist_prob_exists_finset_le {Ω α : Type*} [Fintype Ω] [DecidableEq α]
    (μ : FinDist Ω) (S : Finset α) (E : α → Ω → Prop) [∀ a, DecidablePred (E a)] :
    μ.prob (fun ω => ∃ a ∈ S, E a ω) ≤ ∑ a ∈ S, μ.prob (E a) := by
  induction S using Finset.induction with
  | empty =>
      have h0 : μ.prob (fun ω => ∃ a ∈ (∅ : Finset α), E a ω) = 0 := by
        unfold FinDist.prob
        simp
      rw [h0, Finset.sum_empty]
  | insert a s ha ih =>
      have heq : μ.prob (fun ω => ∃ x ∈ insert a s, E x ω) =
          μ.prob (fun ω => E a ω ∨ ∃ x ∈ s, E x ω) :=
        finDist_prob_congr μ fun ω => by simp [Finset.mem_insert]
      rw [heq, Finset.sum_insert ha]
      exact (μ.prob_or_le (E a) (fun ω => ∃ x ∈ s, E x ω)).trans (add_le_add_right ih _)

/-- For any `t ≥ 0`, `(2 : ℝ) ^ t ≤ Real.exp t` (since `2 ≤ Real.exp 1`). -/
theorem two_rpow_le_exp {t : ℝ} (ht : 0 ≤ t) : (2 : ℝ) ^ t ≤ Real.exp t := by
  have hlog2 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  rw [Real.rpow_def_of_pos (by norm_num)]
  exact Real.exp_le_exp.mpr (by nlinarith)

/-- Elementary threshold inequalities comparing `k`, `3 * k + 5`, `2 ^ (2 * k)`, and
`9 * k ^ 4 * 2 ^ (15 * k + 7)` against `2 ^ (25 * k)` for all `k ≥ 2`. -/
theorem ks15_exp_param_dominance {k : Nat} (hk : 2 ≤ k) :
    3 * k + 5 ≤ 2 ^ (2 * k) ∧
    (18 * (k : ℝ) ^ 3 + 2) < (2 : ℝ) ^ (3 * k + 5) ∧
    2 * (9 * (k : ℝ) ^ 4 * (2 : ℝ) ^ (15 * k + 7)) ≤ (2 : ℝ) ^ (25 * k) := by
  have hk_pow : ∀ m : Nat, m ≤ 2 ^ m := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
        have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by norm_num)
        rw [pow_succ']
        omega
  have h3k5 : 3 * k + 5 ≤ 2 ^ (2 * k) := by
    have hk2 : ∀ m : Nat, 2 ≤ m → 3 * m + 5 ≤ 2 ^ (2 * m) := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
          rcases Nat.eq_or_lt_of_le hm with h2 | hgt
          · rw [← h2]; norm_num
          · have ih' := ih (by omega)
            rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]
            omega
    exact hk2 k hk
  have hk2_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_le_2k : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hk_pow k
  have h18_lt : (18 * (k : ℝ) ^ 3 + 2) < (2 : ℝ) ^ (3 * k + 5) := by
    have hk2_sq : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith [hk2_real]
    have hk3_ge8 : (8 : ℝ) ≤ (k : ℝ) ^ 3 := by nlinarith [hk2_real, hk2_sq]
    have hk3_le : (k : ℝ) ^ 3 ≤ (2 : ℝ) ^ (3 * k) := by
      calc
        (k : ℝ) ^ 3 ≤ ((2 : ℝ) ^ k) ^ 3 := pow_le_pow_left₀ (by positivity) hk_le_2k 3
        _ = (2 : ℝ) ^ (3 * k) := by rw [← pow_mul]; ring_nf
    have h32 : (2 : ℝ) ^ (3 * k + 5) = 32 * (2 : ℝ) ^ (3 * k) := by
      rw [pow_add, show (2 : ℝ) ^ 5 = 32 by norm_num]
      ring
    rw [h32]
    linarith
  have h25_ge : 2 * (9 * (k : ℝ) ^ 4 * (2 : ℝ) ^ (15 * k + 7)) ≤ (2 : ℝ) ^ (25 * k) := by
    have hk4_le : (k : ℝ) ^ 4 ≤ (2 : ℝ) ^ (4 * k) := by
      calc
        (k : ℝ) ^ 4 ≤ ((2 : ℝ) ^ k) ^ 4 := pow_le_pow_left₀ (by positivity) hk_le_2k 4
        _ = (2 : ℝ) ^ (4 * k) := by rw [← pow_mul]; ring_nf
    have h18_32 : (18 : ℝ) ≤ (2 : ℝ) ^ 5 := by norm_num
    have h19k12 : 19 * k + 12 ≤ 25 * k := by omega
    have hpow_le : (2 : ℝ) ^ (19 * k + 12) ≤ (2 : ℝ) ^ (25 * k) := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) h19k12
    calc
      2 * (9 * (k : ℝ) ^ 4 * (2 : ℝ) ^ (15 * k + 7))
          = 18 * (k : ℝ) ^ 4 * (2 : ℝ) ^ (15 * k + 7) := by ring
      _ ≤ (2 : ℝ) ^ 5 * (2 : ℝ) ^ (4 * k) * (2 : ℝ) ^ (15 * k + 7) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul h18_32 hk4_le (by positivity) (by positivity))
            (by positivity)
      _ = (2 : ℝ) ^ (19 * k + 12) := by
          rw [← pow_add, ← pow_add]
          congr 1
          omega
      _ ≤ (2 : ℝ) ^ (25 * k) := hpow_le
  exact ⟨h3k5, h18_lt, h25_ge⟩

private theorem ks15_single_gate_bad_prob {F : Type} [Zero F] {n k M q : Nat}
    (hM_pos : 1 ≤ M) (hM_le : M ≤ 3 * k) (hq_le : q ≤ 3 * k ^ 2)
    (Q : List (AffLinearForm F (4 * n)))
    (hQbnd : ∀ ℓ ∈ Q, 2 ≤ (xSupport ℓ).card ∧ (xSupport ℓ).card ≤ M)
    (col : Fin Q.length → Fin q)
    (hcol : ∀ a b : Fin Q.length, a ≠ b → col a = col b →
      Disjoint (xSupport Q[a.val]) (xSupport Q[b.val]))
    (thr : ℝ) {δ bound_exp : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hexp_dom : bound_exp ≤ δ ^ 2 * thr / (3 * (2 : ℝ) ^ (M - 1))) :
    let tau : Fin q → Nat := fun j => tauThreshold (colorClass Q col j) M thr
    let pairs : Finset (Fin q × Nat) := (Finset.univ : Finset (Fin q)) ×ˢ Finset.Icc 1 (M - 1)
    (uniformCubeDist (2 * n)).prob (fun ω => ∃ p ∈ pairs,
      let Cl := colorClass Q col p.1
      let μ := (uniformCubeDist (2 * n)).expect
        (fun ω' => (rCount Cl (Finset.univ.filter fun v => ω' v = true) p.2 : ℝ))
      p.2 ≤ tau p.1 ∧
      ((rCount Cl (Finset.univ.filter fun v => ω v = true) p.2 : ℝ) ≤ (1 - δ) * μ ∨
        (1 + δ) * μ ≤ (rCount Cl (Finset.univ.filter fun v => ω v = true) p.2 : ℝ))) ≤
      (18 * (k : ℝ) ^ 3) * Real.exp (-bound_exp) := by
  intro tau pairs
  let badPair : (Fin q × Nat) → (Fin (2 * n) → Bool) → Prop := fun p ω =>
    let Cl := colorClass Q col p.1
    let μ := (uniformCubeDist (2 * n)).expect
      (fun ω' => (rCount Cl (Finset.univ.filter fun v => ω' v = true) p.2 : ℝ))
    p.2 ≤ tau p.1 ∧
    ((rCount Cl (Finset.univ.filter fun v => ω v = true) p.2 : ℝ) ≤ (1 - δ) * μ ∨
      (1 + δ) * μ ≤ (rCount Cl (Finset.univ.filter fun v => ω v = true) p.2 : ℝ))
  have h1 := finDist_prob_exists_finset_le (uniformCubeDist (2 * n)) pairs badPair
  have hpair_le : ∀ p ∈ pairs,
      (uniformCubeDist (2 * n)).prob (badPair p) ≤ 2 * Real.exp (-bound_exp) := by
    intro ⟨j, i⟩ hp
    have hi_mem : i ∈ Finset.Icc 1 (M - 1) := (Finset.mem_product.mp hp).2
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi_mem).1
    by_cases hitau : i ≤ tau j
    · have hi_tau : i ∈ Finset.Icc 1 (tau j) := Finset.mem_Icc.mpr ⟨hi1, hitau⟩
      have hM_bnd : ∀ ℓ ∈ colorClass Q col j, (xSupport ℓ).card ≤ M := fun ℓ hℓ => by
        have hmem : ℓ ∈ (List.finRange q).flatMap (colorClass Q col) :=
          List.mem_flatMap.mpr ⟨j, List.mem_finRange j, hℓ⟩
        exact (hQbnd ℓ ((perm_flatMap_colorClass Q col).mem_iff.mp hmem)).2
      have hch := rCount_colorClass_two_sided_chernoff hM_pos Q col hcol j thr hM_bnd hi_tau hδ0 hδ1
      have hmono : (uniformCubeDist (2 * n)).prob (badPair (j, i)) ≤
          (uniformCubeDist (2 * n)).prob (fun ω =>
            (rCount (colorClass Q col j) (Finset.univ.filter fun v => ω v = true) i : ℝ) ≤
              (1 - δ) * (uniformCubeDist (2 * n)).expect
                (fun ω' => (rCount (colorClass Q col j)
                  (Finset.univ.filter fun v => ω' v = true) i : ℝ)) ∨
            (1 + δ) * (uniformCubeDist (2 * n)).expect
                (fun ω' => (rCount (colorClass Q col j)
                  (Finset.univ.filter fun v => ω' v = true) i : ℝ)) ≤
              (rCount (colorClass Q col j) (Finset.univ.filter fun v => ω v = true) i : ℝ)) :=
        finDist_prob_mono _ fun ω hω => hω.2
      refine (hmono.trans hch).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
      linarith
    · have hzero : (uniformCubeDist (2 * n)).prob (badPair (j, i)) = 0 := by
        unfold FinDist.prob
        have hflt : Finset.univ.filter (badPair (j, i)) = ∅ := by
          ext ω
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro h
          exact hitau h.1
        rw [hflt, Finset.sum_empty]
      rw [hzero]
      positivity
  have hcard_pairs : (pairs.card : ℝ) ≤ 9 * (k : ℝ) ^ 3 := by
    have hcard : pairs.card = q * (M - 1) := by
      dsimp only [pairs]
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.card_Icc]
      simp
    have hnat_le : pairs.card ≤ 9 * k ^ 3 := by
      rw [hcard]
      have hM_sub : M - 1 ≤ 3 * k := by omega
      calc
        q * (M - 1) ≤ (3 * k ^ 2) * (3 * k) := Nat.mul_le_mul hq_le hM_sub
        _ = 9 * k ^ 3 := by ring
    exact_mod_cast hnat_le
  calc
    (uniformCubeDist (2 * n)).prob (fun ω => ∃ p ∈ pairs, badPair p ω)
        ≤ ∑ p ∈ pairs, (uniformCubeDist (2 * n)).prob (badPair p) := h1
    _ ≤ ∑ _p ∈ pairs, (2 * Real.exp (-bound_exp)) := Finset.sum_le_sum hpair_le
    _ = (pairs.card : ℝ) * (2 * Real.exp (-bound_exp)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (9 * (k : ℝ) ^ 3) * (2 * Real.exp (-bound_exp)) :=
        mul_le_mul_of_nonneg_right hcard_pairs (by positivity)
    _ = (18 * (k : ℝ) ^ 3) * Real.exp (-bound_exp) := by ring

private theorem ks15_good_A_gate_bound {F : Type} [Field F] {n k q : Nat}
    (hn : 1 ≤ n) (hk : 2 ≤ k) (hq : 1 ≤ q) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (A : Finset (Fin (2 * n))) (hA_ub : (A.card : ℝ) ≤ (1 + δ) * (n : ℝ))
    {P : List (AffLinearForm F (4 * n))} (hP : IsMultiKicGate k P)
    (col : Fin (gateP2 3 k P).length → Fin q)
    (hnot : ∀ j : Fin q, ∀ i ∈ Finset.Icc 1 (3 * k - 1),
      i ≤ tauThreshold (colorClass (gateP2 3 k P) col j) (3 * k)
          ((n : ℝ) / ((q : ℝ) * (2 : ℝ) ^ (6 * k))) →
      (rCount (colorClass (gateP2 3 k P) col j) A i : ℝ) ≤
        (1 + δ) * (uniformCubeDist (2 * n)).expect
          (fun ω' => (rCount (colorClass (gateP2 3 k P) col j)
            (Finset.univ.filter fun v => ω' v = true) i : ℝ))) :
    (evalDim F A (evalUAlgHom A (prodGatePoly P)) : ℝ) ≤
      ((1 - 1 / (2 : ℝ) ^ (3 * k + 1)) * ((k : ℝ) + 1)) ^ n *
        ((k : ℝ) + 1) ^ (δ * (n : ℝ)) := by
  let M : Nat := 3 * k
  let Qg := gateP2 3 k P
  let thr : ℝ := (n : ℝ) / ((q : ℝ) * (2 : ℝ) ^ (6 * k))
  let tau : Fin q → Nat := fun j => tauThreshold (colorClass Qg col j) M thr
  have hM_pos : 1 ≤ M := by dsimp only [M]; omega
  have htau_le : ∀ j : Fin q, tau j ≤ M - 1 := fun j => by
    have hlt := tauThreshold_lt hM_pos (colorClass Qg col j) thr
    dsimp only [tau]
    omega
  have hM_bnd : ∀ j : Fin q, ∀ ℓ ∈ colorClass Qg col j, (xSupport ℓ).card ≤ M := fun j ℓ hℓ => by
    have hmem : ℓ ∈ (List.finRange q).flatMap (colorClass Qg col) :=
      List.mem_flatMap.mpr ⟨j, List.mem_finRange j, hℓ⟩
    exact (mem_gateP2_card ((perm_flatMap_colorClass Qg col).mem_iff.mp hmem)).2
  have hQ_bnd : ∀ ℓ ∈ Qg, 2 ≤ (xSupport ℓ).card ∧ (xSupport ℓ).card ≤ M := fun ℓ hℓ =>
    mem_gateP2_card hℓ
  have hsum_eq := sum_occCount_tildeGate_eq Qg col tau htau_le A
  have heq9 := ks15_eq9_sum_i_mul_expect_le hM_pos Qg hQ_bnd
  have hsum_occ : (∑ x ∈ A, (occCount (evalUGate A (tildeGate Qg col tau A)) x : ℝ)) ≤
      (1 + δ) * (1 - 1 / (2 : ℝ) ^ (3 * k - 1)) * (rVarCount Qg : ℝ) / 2 := by
    calc
      (∑ x ∈ A, (occCount (evalUGate A (tildeGate Qg col tau A)) x : ℝ))
          = ∑ i ∈ Finset.Icc 1 (M - 1), (i : ℝ) *
              ∑ j ∈ Finset.univ.filter (fun j : Fin q => i ≤ tau j),
                (rCount (colorClass Qg col j) A i : ℝ) := by
            have hsum_cast := congrArg (Nat.cast (R := ℝ)) hsum_eq
            push_cast at hsum_cast
            exact hsum_cast
      _ ≤ ∑ i ∈ Finset.Icc 1 (M - 1), (i : ℝ) *
            ∑ j ∈ Finset.univ.filter (fun j : Fin q => i ≤ tau j),
              (1 + δ) * (uniformCubeDist (2 * n)).expect
                (fun ω' => (rCount (colorClass Qg col j)
                  (Finset.univ.filter fun v => ω' v = true) i : ℝ)) := by
            refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun j hj =>
                hnot j i hi (Finset.mem_filter.mp hj).2) (by positivity)
      _ ≤ ∑ i ∈ Finset.Icc 1 (M - 1), (i : ℝ) *
            ∑ j : Fin q,
              (1 + δ) * (uniformCubeDist (2 * n)).expect
                (fun ω' => (rCount (colorClass Qg col j)
                  (Finset.univ.filter fun v => ω' v = true) i : ℝ)) := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ => by
                unfold FinDist.expect
                refine mul_nonneg (by linarith) (Finset.sum_nonneg fun ω' _ =>
                  mul_nonneg ((uniformCubeDist (2 * n)).nonneg ω') (by positivity))) (by positivity)
      _ = (1 + δ) * ∑ i ∈ Finset.Icc 1 (M - 1), (i : ℝ) *
            ∑ l ∈ Finset.Icc (i + 1) M, ((l.choose i : ℝ) / (2 : ℝ) ^ l) * (mFormSize Qg l : ℝ) := by
            have hswap_j : ∀ i : Nat,
                (∑ j : Fin q, (1 + δ) * (uniformCubeDist (2 * n)).expect
                  (fun ω' => (rCount (colorClass Qg col j)
                    (Finset.univ.filter fun v => ω' v = true) i : ℝ))) =
                (1 + δ) * ∑ l ∈ Finset.Icc (i + 1) M,
                  ((l.choose i : ℝ) / (2 : ℝ) ^ l) * (mFormSize Qg l : ℝ) := by
              intro i
              rw [← Finset.mul_sum]
              congr 1
              simp_rw [fun j => rCount_colorClass_expect Qg col j i (hM_bnd j)]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [← Finset.mul_sum, ← Nat.cast_sum, sum_mFormSize_colorClass Qg col l]
            simp_rw [hswap_j]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
      _ ≤ (1 + δ) * ((1 - 1 / (2 : ℝ) ^ (M - 1)) * (rVarCount Qg : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left heq9 (by linarith)
      _ = (1 + δ) * (1 - 1 / (2 : ℝ) ^ (3 * k - 1)) * (rVarCount Qg : ℝ) / 2 := by
          dsimp only [M]
          ring
  exact ks15_lemma11_term_evalDim_bound hn (by norm_num) hk hq hδ0 A hP col hA_ub hsum_occ

private theorem ks15_delta_exp_lb {k n : Nat} (hk : 2 ≤ k) {s : ℝ}
    (hcombined : ((k : ℝ) + 1) ^ ((1 - Real.log (1 + 1 / (2 : ℝ) ^ (3 * k + 2)) /
        (2 * Real.log ((k : ℝ) + 1))) * (n : ℝ)) ≤
      s * (((1 - 1 / (2 : ℝ) ^ (3 * k + 1)) * ((k : ℝ) + 1)) ^ n *
        ((k : ℝ) + 1) ^ (Real.log (1 + 1 / (2 : ℝ) ^ (3 * k + 2)) /
          (2 * Real.log ((k : ℝ) + 1)) * (n : ℝ)))) :
    Real.exp ((n : ℝ) * (1 / (2 : ℝ) ^ (3 * k + 2))) ≤ s := by
  let x_gap : ℝ := 1 / (2 : ℝ) ^ (3 * k + 2)
  let δ : ℝ := Real.log (1 + x_gap) / (2 * Real.log ((k : ℝ) + 1))
  let y : ℝ := 1 / (2 : ℝ) ^ (3 * k + 1)
  have hx_pos : 0 < x_gap := by dsimp only [x_gap]; positivity
  have hlogk_ge : (2 / 3 : ℝ) ≤ Real.log ((k : ℝ) + 1) := by
    have h2 : (2 / 3 : ℝ) * 1 ≤ Real.log (1 + 1) :=
      two_thirds_mul_le_log_one_add (by norm_num) (by norm_num)
    have hle : (2 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (by omega : 2 ≤ k + 1)
    have hmon := Real.log_le_log (by norm_num) hle
    norm_num at h2
    linarith
  have hy_eq : x_gap = y / 2 := by
    dsimp only [x_gap, y]
    rw [show 3 * k + 2 = (3 * k + 1) + 1 by omega, pow_succ]
    ring
  have h1y_pos : 0 < 1 - y := by
    have hpow_n : 2 ≤ 2 ^ (3 * k + 1) := by
      simpa using Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ 3 * k + 1)
    have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (3 * k + 1) := by exact_mod_cast hpow_n
    dsimp only [y]
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hpow]
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by exact_mod_cast (by omega : 0 < k + 1)
  have hk_neg2d : ((k : ℝ) + 1) ^ (-2 * δ) = (1 + x_gap)⁻¹ := by
    rw [Real.rpow_def_of_pos hk1_pos]
    have hexp : Real.log ((k : ℝ) + 1) * (-2 * δ) = -Real.log (1 + x_gap) := by
      dsimp only [δ]
      have hlog_ne : Real.log ((k : ℝ) + 1) ≠ 0 := ne_of_gt (by linarith)
      field_simp
    rw [hexp, Real.exp_neg, Real.exp_log (by linarith)]
  have hprod_y : (1 - y) * (1 + y / 2) ≤ Real.exp (-x_gap) := by
    have h1 : (1 - y) * (1 + y / 2) = 1 - y / 2 - y ^ 2 / 2 := by ring
    have h2 : 1 - x_gap ≤ Real.exp (-x_gap) := by linarith [Real.add_one_le_exp (-x_gap)]
    have hy2 : 1 - y / 2 = 1 - x_gap := by rw [hy_eq]
    nlinarith [sq_nonneg y]
  have hinv_ge : Real.exp x_gap ≤ ((1 - y) * (1 + x_gap))⁻¹ := by
    have hpos : 0 < (1 - y) * (1 + x_gap) := mul_pos h1y_pos (by linarith)
    rw [le_inv_comm₀ (Real.exp_pos _) hpos, ← Real.exp_neg]
    rw [show (1 - y) * (1 + x_gap) = (1 - y) * (1 + y / 2) by rw [hy_eq]]
    exact hprod_y
  have hfac_pos : 0 < ((k : ℝ) + 1) ^ (n : ℝ) * ((k : ℝ) + 1) ^ (δ * (n : ℝ)) := by positivity
  have hdiv_comb : ((k : ℝ) + 1) ^ (-2 * δ * (n : ℝ)) ≤ s * (1 - y) ^ n := by
    have hpow1 : ((k : ℝ) + 1) ^ ((1 - δ) * (n : ℝ)) =
        ((k : ℝ) + 1) ^ (-2 * δ * (n : ℝ)) *
          (((k : ℝ) + 1) ^ (n : ℝ) * ((k : ℝ) + 1) ^ (δ * (n : ℝ))) := by
      rw [← Real.rpow_add hk1_pos, ← Real.rpow_add hk1_pos]
      congr 1
      ring
    have hpow2 : ((1 - y) * ((k : ℝ) + 1)) ^ n =
        (1 - y) ^ n * ((k : ℝ) + 1) ^ (n : ℝ) := by
      rw [mul_pow, Real.rpow_natCast]
    have hcombined' : ((k : ℝ) + 1) ^ (-2 * δ * (n : ℝ)) *
          (((k : ℝ) + 1) ^ (n : ℝ) * ((k : ℝ) + 1) ^ (δ * (n : ℝ))) ≤
        (s * (1 - y) ^ n) *
          (((k : ℝ) + 1) ^ (n : ℝ) * ((k : ℝ) + 1) ^ (δ * (n : ℝ))) := by
      rw [← hpow1]
      calc
        ((k : ℝ) + 1) ^ ((1 - δ) * (n : ℝ))
            ≤ s * (((1 - y) * ((k : ℝ) + 1)) ^ n * ((k : ℝ) + 1) ^ (δ * (n : ℝ))) := by
                exact hcombined
        _ = (s * (1 - y) ^ n) *
              (((k : ℝ) + 1) ^ (n : ℝ) * ((k : ℝ) + 1) ^ (δ * (n : ℝ))) := by
            rw [hpow2]
            ring
    exact le_of_mul_le_mul_right hcombined' hfac_pos
  have hbase_inv : Real.exp ((n : ℝ) * x_gap) ≤ (((k : ℝ) + 1) ^ (-2 * δ * (n : ℝ))) / (1 - y) ^ n := by
    have h1 : Real.exp ((n : ℝ) * x_gap) = (Real.exp x_gap) ^ n := by
      rw [← Real.exp_nat_mul, mul_comm]
    have h2 : (((k : ℝ) + 1) ^ (-2 * δ * (n : ℝ))) / (1 - y) ^ n = ((1 - y) * (1 + x_gap))⁻¹ ^ n := by
      have hpow_l : ((k : ℝ) + 1) ^ (-2 * δ * (n : ℝ)) = (((k : ℝ) + 1) ^ (-2 * δ)) ^ n := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hk1_pos)]
      rw [hpow_l, hk_neg2d, ← div_pow, div_eq_mul_inv, ← mul_inv, mul_comm (1 + x_gap) (1 - y)]
    rw [h1, h2]
    exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hinv_ge n
  exact hbase_inv.trans ((div_le_iff₀ (pow_pos h1y_pos n)).mpr hdiv_comb)

private theorem ks15_exp_dom_ineq {k n q : Nat} (hk : 2 ≤ k) (hq1 : 1 ≤ q) (hq_le : q ≤ 3 * k ^ 2)
    {δ : ℝ} (hδ_lb : 1 / ((k : ℝ) * (2 : ℝ) ^ (3 * k + 4)) ≤ δ) :
    2 * (n : ℝ) / (2 : ℝ) ^ (25 * k) ≤
      δ ^ 2 * ((n : ℝ) / ((q : ℝ) * (2 : ℝ) ^ (6 * k))) / (3 * (2 : ℝ) ^ (3 * k - 1)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hdom := ks15_exp_param_dominance hk
  have hδ_sq : 1 / ((k : ℝ) ^ 2 * (2 : ℝ) ^ (6 * k + 8)) ≤ δ ^ 2 := by
    have hsq : (1 / ((k : ℝ) * (2 : ℝ) ^ (3 * k + 4))) ^ 2 ≤ δ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hδ_lb 2
    have hid : (1 / ((k : ℝ) * (2 : ℝ) ^ (3 * k + 4))) ^ 2 =
        1 / ((k : ℝ) ^ 2 * (2 : ℝ) ^ (6 * k + 8)) := by
      rw [div_pow, one_pow, mul_pow, ← pow_mul, show (3 * k + 4) * 2 = 6 * k + 8 by omega]
    linarith
  have hden_le : 3 * (2 : ℝ) ^ (3 * k - 1) * (q : ℝ) * (2 : ℝ) ^ (6 * k) *
      ((k : ℝ) ^ 2 * (2 : ℝ) ^ (6 * k + 8)) ≤ 9 * (k : ℝ) ^ 4 * (2 : ℝ) ^ (15 * k + 7) := by
    have hq_real : (q : ℝ) ≤ 3 * (k : ℝ) ^ 2 := by exact_mod_cast hq_le
    have hpow_M : (2 : ℝ) ^ (3 * k - 1) * (2 : ℝ) ^ (6 * k) * (2 : ℝ) ^ (6 * k + 8) =
        (2 : ℝ) ^ (15 * k + 7) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    calc
      3 * (2 : ℝ) ^ (3 * k - 1) * (q : ℝ) * (2 : ℝ) ^ (6 * k) *
          ((k : ℝ) ^ 2 * (2 : ℝ) ^ (6 * k + 8))
          = 3 * (q : ℝ) * (k : ℝ) ^ 2 *
              ((2 : ℝ) ^ (3 * k - 1) * (2 : ℝ) ^ (6 * k) * (2 : ℝ) ^ (6 * k + 8)) := by ring
      _ ≤ 3 * (3 * (k : ℝ) ^ 2) * (k : ℝ) ^ 2 * (2 : ℝ) ^ (15 * k + 7) := by
          rw [hpow_M]
          gcongr
      _ = 9 * (k : ℝ) ^ 4 * (2 : ℝ) ^ (15 * k + 7) := by ring
  have hcomb_den : 2 * (9 * (k : ℝ) ^ 4 * (2 : ℝ) ^ (15 * k + 7)) ≤ (2 : ℝ) ^ (25 * k) := hdom.2.2
  have hstep1 : (n : ℝ) / (9 * (k : ℝ) ^ 4 * (2 : ℝ) ^ (15 * k + 7)) ≤
      δ ^ 2 * ((n : ℝ) / ((q : ℝ) * (2 : ℝ) ^ (6 * k))) / (3 * (2 : ℝ) ^ (3 * k - 1)) := by
    have hid : δ ^ 2 * ((n : ℝ) / ((q : ℝ) * (2 : ℝ) ^ (6 * k))) / (3 * (2 : ℝ) ^ (3 * k - 1)) =
        δ ^ 2 * (n : ℝ) / (3 * (2 : ℝ) ^ (3 * k - 1) * (q : ℝ) * (2 : ℝ) ^ (6 * k)) := by ring
    rw [hid]
    have h1 : (n : ℝ) * (1 / ((k : ℝ) ^ 2 * (2 : ℝ) ^ (6 * k + 8))) ≤ δ ^ 2 * (n : ℝ) := by
      nlinarith
    have hpos_d : 0 < 3 * (2 : ℝ) ^ (3 * k - 1) * (q : ℝ) * (2 : ℝ) ^ (6 * k) := by positivity
    have hstep_num : (n : ℝ) / (3 * (2 : ℝ) ^ (3 * k - 1) * (q : ℝ) * (2 : ℝ) ^ (6 * k) *
          ((k : ℝ) ^ 2 * (2 : ℝ) ^ (6 * k + 8))) ≤
        δ ^ 2 * (n : ℝ) / (3 * (2 : ℝ) ^ (3 * k - 1) * (q : ℝ) * (2 : ℝ) ^ (6 * k)) := by
      calc
        (n : ℝ) / (3 * (2 : ℝ) ^ (3 * k - 1) * (q : ℝ) * (2 : ℝ) ^ (6 * k) *
              ((k : ℝ) ^ 2 * (2 : ℝ) ^ (6 * k + 8)))
            = ((n : ℝ) * (1 / ((k : ℝ) ^ 2 * (2 : ℝ) ^ (6 * k + 8)))) /
                (3 * (2 : ℝ) ^ (3 * k - 1) * (q : ℝ) * (2 : ℝ) ^ (6 * k)) := by ring
        _ ≤ (δ ^ 2 * (n : ℝ)) / (3 * (2 : ℝ) ^ (3 * k - 1) * (q : ℝ) * (2 : ℝ) ^ (6 * k)) :=
            div_le_div_of_nonneg_right h1 (le_of_lt hpos_d)
    refine (div_le_div_of_nonneg_left hn_nonneg (by positivity) hden_le).trans hstep_num
  have hstep2 : 2 * (n : ℝ) / (2 : ℝ) ^ (25 * k) ≤
      (n : ℝ) / (9 * (k : ℝ) ^ 4 * (2 : ℝ) ^ (15 * k + 7)) := by
    have hid : 2 * (n : ℝ) / (2 : ℝ) ^ (25 * k) = (n : ℝ) / ((2 : ℝ) ^ (25 * k) / 2) := by ring
    rw [hid]
    refine div_le_div_of_nonneg_left hn_nonneg (by positivity) ?_
    linarith
  exact hstep2.trans hstep1

private theorem ks15_circuit_evalDim_le_sum {F : Type} [Field F] {k n : Nat}
    (A : Finset (Fin (2 * n))) (C : MultiKicDepth3Circuit F (4 * n) k) :
    (evalDim F A (evalUAlgHom A C.toMvPoly) : ℝ) ≤
      ∑ g : Fin C.topFanIn,
        (evalDim F A (evalUAlgHom A (prodGatePoly C.circuit.gates[g.val])) : ℝ) := by
  have heval_sum : evalUAlgHom A C.toMvPoly =
      (C.circuit.gates.map fun P => evalUAlgHom A (prodGatePoly P)).sum := by
    change evalUAlgHom A (C.circuit.gates.map prodGatePoly).sum = _
    rw [map_list_sum, List.map_map]
    rfl
  have hnat_sum : evalDim F A (evalUAlgHom A C.toMvPoly) ≤
      (C.circuit.gates.map fun P => evalDim F A (evalUAlgHom A (prodGatePoly P))).sum := by
    rw [heval_sum]
    exact evalDim_list_sum_le F A C.circuit.gates fun P => evalUAlgHom A (prodGatePoly P)
  have hlist : (C.circuit.gates.map fun P => evalDim F A (evalUAlgHom A (prodGatePoly P))).sum =
      ∑ g : Fin C.topFanIn,
        evalDim F A (evalUAlgHom A (prodGatePoly C.circuit.gates[g.val])) := by
    let L := C.circuit.gates
    change (L.map fun P => evalDim F A (evalUAlgHom A (prodGatePoly P))).sum =
      ∑ g : Fin L.length, evalDim F A (evalUAlgHom A (prodGatePoly L[g.val]))
    rw [Fin.sum_univ_def]
    congr 1
    refine List.ext_getElem (by simp) fun i h1 h2 => by simp
  have hcast : (evalDim F A (evalUAlgHom A C.toMvPoly) : ℝ) ≤
      ((C.circuit.gates.map fun P => evalDim F A (evalUAlgHom A (prodGatePoly P))).sum : ℝ) := by
    exact_mod_cast hnat_sum
  rw [hlist, Nat.cast_sum] at hcast
  exact hcast

/-- **KS '15 Lemma 12 & Theorem 2 (Embedding Form, All `k ≥ 2`, `c = 3`, `Δ = 2^{6k}`):**
Over any field `F` with `k + 1 ≤ |F|` (witnessed by `pts : Fin (k + 1) ↪ F`), for every
`2 ≤ k`, `2 ^ (27 * k) ≤ n`, and every `MultiKicDepth3Circuit F (4 * n) k` computing
`ks15HardPoly F k n`, its top fan-in satisfies `(2 : ℝ) ^ ((n : ℝ) / (2 : ℝ) ^ (25 * k)) ≤ C.topFanIn`.
Incorporates `[KS15-E1]` (`pts`), `[KS15-E2]` (`tauThreshold`), `[KS15-E3]` (`Claim 7` / repaired
`Lemma 11`), `[KS15-E4]` (two-sided Chernoff union bound), and `[P2-KS15-CATCH-1]` (`k ≥ 2`). -/
theorem ks15_thm2_multiKic_depth3_exp_lb_of_embedding (F : Type) [Field F] {k n : Nat}
    (hk : 2 ≤ k) (hn : 2 ^ (27 * k) ≤ n) (pts : Fin (k + 1) ↪ F)
    (C : MultiKicDepth3Circuit F (4 * n) k) (hC : C.toMvPoly = ks15HardPoly F k n) :
    (2 : ℝ) ^ ((n : ℝ) / (2 : ℝ) ^ (25 * k)) ≤ (C.topFanIn : ℝ) := by
  by_contra! hlt
  have hn_pos : 1 ≤ n := by
    have h1 : 1 ≤ 2 ^ (27 * k) := Nat.one_le_pow _ _ (by norm_num)
    omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hn_real : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  let x_gap : ℝ := 1 / (2 : ℝ) ^ (3 * k + 2)
  let δ : ℝ := Real.log (1 + x_gap) / (2 * Real.log ((k : ℝ) + 1))
  have hx_pos : 0 < x_gap := by dsimp only [x_gap]; positivity
  have hx_le1 : x_gap ≤ 1 := by
    dsimp only [x_gap]
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (3 * k + 2) := by exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
    exact (div_le_one (by positivity)).mpr hpow
  have hx_le_256 : x_gap ≤ 1 / 256 := by
    dsimp only [x_gap]
    have h256 : 2 ^ 8 ≤ 2 ^ (3 * k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h256r : (256 : ℝ) ≤ (2 : ℝ) ^ (3 * k + 2) := by
      exact_mod_cast show (256 : Nat) ≤ 2 ^ (3 * k + 2) by simpa using h256
    exact one_div_le_one_div_of_le (by norm_num) h256r
  have hlogk_ge : (2 / 3 : ℝ) ≤ Real.log ((k : ℝ) + 1) := by
    have h2 : (2 / 3 : ℝ) * 1 ≤ Real.log (1 + 1) := two_thirds_mul_le_log_one_add (by norm_num) (by norm_num)
    have hle : (2 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (by omega : 2 ≤ k + 1)
    have hmon := Real.log_le_log (by norm_num) hle
    norm_num at h2
    linarith
  have hlogk_le : Real.log ((k : ℝ) + 1) ≤ (k : ℝ) := by
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    linarith [Real.log_le_sub_one_of_pos hpos]
  have hlogx_ge : (1 / 2 : ℝ) * x_gap ≤ Real.log (1 + x_gap) := by
    have h := two_thirds_mul_le_log_one_add (le_of_lt hx_pos) hx_le1
    linarith
  have hlogx_le : Real.log (1 + x_gap) ≤ x_gap := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x_gap)]
  have hδ0 : 0 < δ := by
    dsimp only [δ]
    exact div_pos (by nlinarith) (by linarith)
  have hδ1 : δ < 1 := by
    dsimp only [δ]
    rw [div_lt_one (by linarith)]
    linarith
  have hδ_lb : 1 / ((k : ℝ) * (2 : ℝ) ^ (3 * k + 4)) ≤ δ := by
    have hden_pos : 0 < (k : ℝ) * (2 : ℝ) ^ (3 * k + 4) := by positivity
    have hlogk_pos : 0 < 2 * Real.log ((k : ℝ) + 1) := by linarith
    dsimp only [δ]
    rw [div_le_div_iff₀ hden_pos hlogk_pos]
    have hx_eq : x_gap = 1 / (2 : ℝ) ^ (3 * k + 2) := rfl
    have hmul : (2 : ℝ) ^ (3 * k + 4) = 4 * (2 : ℝ) ^ (3 * k + 2) := by
      rw [show 3 * k + 4 = (3 * k + 2) + 2 by omega, pow_add, show (2 : ℝ) ^ 2 = 4 by norm_num]
      ring
    have hstep1 : 1 * (2 * Real.log ((k : ℝ) + 1)) ≤ 2 * (k : ℝ) := by linarith
    have hstep2 : 2 * (k : ℝ) ≤ (k : ℝ) * (2 : ℝ) ^ (3 * k + 4) * ((1 / 2 : ℝ) * x_gap) := by
      rw [hx_eq, hmul]
      have hne : (2 : ℝ) ^ (3 * k + 2) ≠ 0 := by positivity
      field_simp
      linarith
    have hstep3 : (k : ℝ) * (2 : ℝ) ^ (3 * k + 4) * ((1 / 2 : ℝ) * x_gap) ≤
        (k : ℝ) * (2 : ℝ) ^ (3 * k + 4) * Real.log (1 + x_gap) :=
      mul_le_mul_of_nonneg_left hlogx_ge (le_of_lt hden_pos)
    linarith
  let M : Nat := 3 * k
  let q : Nat := (k - 1) * (3 * k) + 1
  let Δ : ℝ := (2 : ℝ) ^ (6 * k)
  let thr : ℝ := (n : ℝ) / ((q : ℝ) * Δ)
  have hq1 : 1 ≤ q := by dsimp only [q]; omega
  have hq_le : q ≤ 3 * k ^ 2 := numColors_le_c_mul_k_sq (by norm_num) (by omega)
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; positivity
  have hex_col : ∀ g : Fin C.topFanIn,
      ∃ c : Fin (gateP2 3 k C.circuit.gates[g.val]).length → Fin q,
        ∀ a b : Fin (gateP2 3 k C.circuit.gates[g.val]).length, a ≠ b → c a = c b →
          Disjoint (xSupport (GetElem.getElem (gateP2 3 k C.circuit.gates[g.val]) a.val a.isLt))
            (xSupport (GetElem.getElem (gateP2 3 k C.circuit.gates[g.val]) b.val b.isLt)) := fun g => by
    let Pg := C.circuit.gates[g.val]
    let Qg := gateP2 3 k Pg
    have hPg : IsMultiKicGate k Pg := C.isMultiKic Pg (List.getElem_mem g.isLt)
    have hsize : ∀ ℓ ∈ Qg, (xSupport ℓ).card ≤ 3 * k := fun ℓ hℓ => (mem_gateP2_card hℓ).2
    have hocc : ∀ i : Fin (2 * n), occCount Qg (xVar i) ≤ k := fun i => by
      have hpart := occCount_gate_partition 3 k Pg (xVar i)
      have hle := hPg (xVar i)
      dsimp only [Qg]
      omega
    exact exists_ks15_conflict_coloring Qg hsize hocc
  choose col hcol_valid using hex_col
  let badA : (Fin (2 * n) → Bool) → Prop := fun ω =>
    ((Finset.univ.filter fun v : Fin (2 * n) => ω v = true).card : ℝ) ≤ (1 - δ) * (n : ℝ) ∨
    (1 + δ) * (n : ℝ) ≤ ((Finset.univ.filter fun v : Fin (2 * n) => ω v = true).card : ℝ)
  let pairs : Finset (Fin q × Nat) := (Finset.univ : Finset (Fin q)) ×ˢ Finset.Icc 1 (M - 1)
  let badGate : Fin C.topFanIn → (Fin (2 * n) → Bool) → Prop := fun g ω =>
    ∃ p ∈ pairs,
      let Cl := colorClass (gateP2 3 k C.circuit.gates[g.val]) (col g) p.1
      let μ := (uniformCubeDist (2 * n)).expect
        (fun ω' => (rCount Cl (Finset.univ.filter fun v => ω' v = true) p.2 : ℝ))
      p.2 ≤ tauThreshold Cl M thr ∧
      ((rCount Cl (Finset.univ.filter fun v => ω v = true) p.2 : ℝ) ≤ (1 - δ) * μ ∨
        (1 + δ) * μ ≤ (rCount Cl (Finset.univ.filter fun v => ω v = true) p.2 : ℝ))
  let badTotal : (Fin (2 * n) → Bool) → Prop := fun ω =>
    badA ω ∨ ∃ g : Fin C.topFanIn, badGate g ω
  have hdom := ks15_exp_param_dominance hk
  have h25_pos : (0 : ℝ) < (2 : ℝ) ^ (25 * k) := by positivity
  have hexp_dom : 2 * (n : ℝ) / (2 : ℝ) ^ (25 * k) ≤ δ ^ 2 * thr / (3 * (2 : ℝ) ^ (M - 1)) := by
    dsimp only [M, thr, Δ]
    exact ks15_exp_dom_ineq hk hq1 hq_le hδ_lb
  have hbadA_prob : (uniformCubeDist (2 * n)).prob badA ≤
      2 * Real.exp (-(2 * (n : ℝ) / (2 : ℝ) ^ (25 * k))) := by
    have hch := uniformCube_hamming_two_sided_chernoff (n := 2 * n) hδ0 hδ1
    have hhalf : ((2 * n : Nat) : ℝ) / 2 = (n : ℝ) := by push_cast; ring
    have h6 : δ ^ 2 * ((2 * n : Nat) : ℝ) / 6 = δ ^ 2 * (n : ℝ) / 3 := by push_cast; ring
    rw [hhalf, h6] at hch
    have hthr_le : thr ≤ (n : ℝ) := by
      dsimp only [thr]
      have hqΔ : 1 ≤ (q : ℝ) * Δ := by
        have hq1r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
        have hΔ1r : (1 : ℝ) ≤ Δ := by dsimp only [Δ]; exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
        nlinarith
      exact div_le_self (le_of_lt hn_real) hqΔ
    have h2M_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (M - 1) := by exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
    have h3_ge : δ ^ 2 * thr / (3 * (2 : ℝ) ^ (M - 1)) ≤ δ ^ 2 * (n : ℝ) / 3 := by
      have h1 : δ ^ 2 * thr ≤ δ ^ 2 * (n : ℝ) := mul_le_mul_of_nonneg_left hthr_le (sq_nonneg δ)
      have h2 : δ ^ 2 * thr / (3 * (2 : ℝ) ^ (M - 1)) ≤ δ ^ 2 * thr / 3 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
      linarith
    refine hch.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    linarith
  have hM_pos : 1 ≤ M := by dsimp only [M]; omega
  have hbadGate_prob : ∀ g : Fin C.topFanIn,
      (uniformCubeDist (2 * n)).prob (badGate g) ≤
        (18 * (k : ℝ) ^ 3) * Real.exp (-(2 * (n : ℝ) / (2 : ℝ) ^ (25 * k))) := fun g =>
    ks15_single_gate_bad_prob (M := M) hM_pos (le_refl _) hq_le
      (gateP2 3 k C.circuit.gates[g.val])
      (fun ℓ hℓ => mem_gateP2_card hℓ)
      (col g) (hcol_valid g) thr hδ0 hδ1 hexp_dom
  have hbadTotal_lt1 : (uniformCubeDist (2 * n)).prob badTotal < 1 := by
    have h1 := (uniformCubeDist (2 * n)).prob_or_le badA (fun ω => ∃ g : Fin C.topFanIn, badGate g ω)
    have h2 : (uniformCubeDist (2 * n)).prob (fun ω => ∃ g : Fin C.topFanIn, badGate g ω) ≤
        ∑ g : Fin C.topFanIn, (uniformCubeDist (2 * n)).prob (badGate g) := by
      have hfin := finDist_prob_exists_finset_le (uniformCubeDist (2 * n))
        (Finset.univ : Finset (Fin C.topFanIn)) badGate
      have hmono : (uniformCubeDist (2 * n)).prob (fun ω => ∃ g : Fin C.topFanIn, badGate g ω) ≤
          (uniformCubeDist (2 * n)).prob
            (fun ω => ∃ g ∈ (Finset.univ : Finset (Fin C.topFanIn)), badGate g ω) :=
        finDist_prob_mono (uniformCubeDist (2 * n)) fun ω ⟨g, hg⟩ =>
          ⟨g, Finset.mem_univ g, hg⟩
      exact hmono.trans (by convert hfin)
    have h3 : (∑ g : Fin C.topFanIn, (uniformCubeDist (2 * n)).prob (badGate g)) ≤
        (C.topFanIn : ℝ) * (18 * (k : ℝ) ^ 3 * Real.exp (-(2 * (n : ℝ) / (2 : ℝ) ^ (25 * k)))) := by
      calc
        (∑ g : Fin C.topFanIn, (uniformCubeDist (2 * n)).prob (badGate g))
            ≤ ∑ _g : Fin C.topFanIn, (18 * (k : ℝ) ^ 3) * Real.exp (-(2 * (n : ℝ) / (2 : ℝ) ^ (25 * k))) :=
              Finset.sum_le_sum fun g _ => hbadGate_prob g
        _ = (C.topFanIn : ℝ) * (18 * (k : ℝ) ^ 3 * Real.exp (-(2 * (n : ℝ) / (2 : ℝ) ^ (25 * k)))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hs_exp : (C.topFanIn : ℝ) < Real.exp ((n : ℝ) / (2 : ℝ) ^ (25 * k)) :=
      lt_of_lt_of_le hlt (two_rpow_le_exp (by positivity))
    have hprod_exp : (C.topFanIn : ℝ) * Real.exp (-(2 * (n : ℝ) / (2 : ℝ) ^ (25 * k))) ≤
        Real.exp (-((n : ℝ) / (2 : ℝ) ^ (25 * k))) := by
      have hmul : (C.topFanIn : ℝ) * Real.exp (-(2 * (n : ℝ) / (2 : ℝ) ^ (25 * k))) ≤
          Real.exp ((n : ℝ) / (2 : ℝ) ^ (25 * k)) * Real.exp (-(2 * (n : ℝ) / (2 : ℝ) ^ (25 * k))) :=
        mul_le_mul_of_nonneg_right (le_of_lt hs_exp) (by positivity)
      rw [← Real.exp_add] at hmul
      refine hmul.trans_eq ?_
      congr 1
      ring
    have hexp_dec : Real.exp (-(2 * (n : ℝ) / (2 : ℝ) ^ (25 * k))) ≤
        Real.exp (-((n : ℝ) / (2 : ℝ) ^ (25 * k))) := by
      apply Real.exp_le_exp.mpr
      rw [mul_div_assoc]
      linarith [show (0 : ℝ) ≤ (n : ℝ) / (2 : ℝ) ^ (25 * k) by positivity]
    have hn_div_ge : (3 * k + 5 : ℝ) ≤ (n : ℝ) / (2 : ℝ) ^ (25 * k) := by
      rw [le_div_iff₀ h25_pos]
      have hmul_nat : (3 * k + 5) * 2 ^ (25 * k) ≤ n := by
        calc
          (3 * k + 5) * 2 ^ (25 * k) ≤ 2 ^ (2 * k) * 2 ^ (25 * k) := Nat.mul_le_mul_right _ hdom.1
          _ = 2 ^ (27 * k) := by rw [← pow_add]; congr 1; omega
          _ ≤ n := hn
      exact_mod_cast hmul_nat
    have hexp_gt : (18 * (k : ℝ) ^ 3 + 2) < Real.exp ((n : ℝ) / (2 : ℝ) ^ (25 * k)) := by
      have h2_le_exp : (2 : ℝ) ^ (3 * k + 5) ≤ Real.exp ((3 * k + 5 : Nat) : ℝ) := by
        rw [← Real.rpow_natCast]
        exact two_rpow_le_exp (by positivity)
      have hmono : Real.exp ((3 * k + 5 : Nat) : ℝ) ≤ Real.exp ((n : ℝ) / (2 : ℝ) ^ (25 * k)) := by
        apply Real.exp_le_exp.mpr
        exact_mod_cast hn_div_ge
      calc
        18 * (k : ℝ) ^ 3 + 2 < (2 : ℝ) ^ (3 * k + 5) := hdom.2.1
        _ ≤ Real.exp ((3 * k + 5 : Nat) : ℝ) := h2_le_exp
        _ ≤ Real.exp ((n : ℝ) / (2 : ℝ) ^ (25 * k)) := hmono
    have hsum_le : (uniformCubeDist (2 * n)).prob badTotal ≤
        (18 * (k : ℝ) ^ 3 + 2) * Real.exp (-((n : ℝ) / (2 : ℝ) ^ (25 * k))) := by
      have heq_prob : (uniformCubeDist (2 * n)).prob badTotal =
          (uniformCubeDist (2 * n)).prob (fun ω => badA ω ∨ ∃ g : Fin C.topFanIn, badGate g ω) := rfl
      rw [heq_prob]
      calc
        (uniformCubeDist (2 * n)).prob (fun ω => badA ω ∨ ∃ g : Fin C.topFanIn, badGate g ω)
            ≤ (uniformCubeDist (2 * n)).prob badA +
                (uniformCubeDist (2 * n)).prob (fun ω => ∃ g : Fin C.topFanIn, badGate g ω) := h1
        _ ≤ 2 * Real.exp (-(2 * (n : ℝ) / (2 : ℝ) ^ (25 * k))) +
              (C.topFanIn : ℝ) * (18 * (k : ℝ) ^ 3 * Real.exp (-(2 * (n : ℝ) / (2 : ℝ) ^ (25 * k)))) :=
            add_le_add hbadA_prob (h2.trans h3)
        _ = 2 * Real.exp (-(2 * (n : ℝ) / (2 : ℝ) ^ (25 * k))) +
              18 * (k : ℝ) ^ 3 * ((C.topFanIn : ℝ) * Real.exp (-(2 * (n : ℝ) / (2 : ℝ) ^ (25 * k)))) := by ring
        _ ≤ 2 * Real.exp (-((n : ℝ) / (2 : ℝ) ^ (25 * k))) +
              18 * (k : ℝ) ^ 3 * Real.exp (-((n : ℝ) / (2 : ℝ) ^ (25 * k))) :=
            add_le_add (mul_le_mul_of_nonneg_left hexp_dec (by norm_num))
              (mul_le_mul_of_nonneg_left hprod_exp (by positivity))
        _ = (18 * (k : ℝ) ^ 3 + 2) * Real.exp (-((n : ℝ) / (2 : ℝ) ^ (25 * k))) := by ring
    have hlt_one : (18 * (k : ℝ) ^ 3 + 2) * Real.exp (-((n : ℝ) / (2 : ℝ) ^ (25 * k))) < 1 := by
      rw [Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos _), one_mul]
      exact hexp_gt
    exact hsum_le.trans_lt hlt_one
  have hgood_exists : ∃ ω₀ : Fin (2 * n) → Bool, ¬ badTotal ω₀ := by
    by_contra hnone
    push Not at hnone
    have hprob0 : (uniformCubeDist (2 * n)).prob (fun ω => ¬ badTotal ω) = 0 := by
      unfold FinDist.prob
      have hflt : Finset.univ.filter (fun ω : Fin (2 * n) → Bool => ¬ badTotal ω) = ∅ := by
        ext ω
        simp [hnone ω]
      rw [hflt, Finset.sum_empty]
    have hnot := (uniformCubeDist (2 * n)).prob_not badTotal
    linarith
  obtain ⟨ω₀, hω₀⟩ := hgood_exists
  let A : Finset (Fin (2 * n)) := Finset.univ.filter fun v => ω₀ v = true
  have hnotA : ¬ badA ω₀ := fun h => hω₀ (Or.inl h)
  have hnotG : ∀ g : Fin C.topFanIn, ¬ badGate g ω₀ := fun g h => hω₀ (Or.inr ⟨g, h⟩)
  have hA_bounds : (1 - δ) * (n : ℝ) < (A.card : ℝ) ∧ (A.card : ℝ) < (1 + δ) * (n : ℝ) := by
    dsimp only [badA] at hnotA
    push Not at hnotA
    exact hnotA
  have hAc_lb : (1 - δ) * (n : ℝ) < ((Finset.univ \ A).card : ℝ) := by
    have hsum : A.card + (Finset.univ \ A).card = 2 * n := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      have hle : A.card ≤ 2 * n := by simpa using Finset.card_le_univ A
      omega
    have hsum_r : (A.card : ℝ) + ((Finset.univ \ A).card : ℝ) = 2 * (n : ℝ) := by exact_mod_cast hsum
    linarith
  have hmA_ge : (1 - δ) * (n : ℝ) ≤ ((min A.card (Finset.univ \ A).card : Nat) : ℝ) := by
    rcases le_total A.card (Finset.univ \ A).card with hle | hle
    · rw [min_eq_left hle]; exact le_of_lt hA_bounds.1
    · rw [min_eq_right hle]; exact le_of_lt hAc_lb
  have hk_rpow_lb : ((k : ℝ) + 1) ^ ((1 - δ) * (n : ℝ)) ≤
      (evalDim F A (evalUAlgHom A C.toMvPoly) : ℝ) := by
    rw [hC, ks15_lemma5_evalDim_hardPoly_of_embedding F pts A, Nat.cast_pow, Nat.cast_add, Nat.cast_one,
      ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hmA_ge
  have hterm_ub : ∀ g : Fin C.topFanIn,
      (evalDim F A (evalUAlgHom A (prodGatePoly C.circuit.gates[g.val])) : ℝ) ≤
        ((1 - 1 / (2 : ℝ) ^ (3 * k + 1)) * ((k : ℝ) + 1)) ^ n *
          ((k : ℝ) + 1) ^ (δ * (n : ℝ)) := fun g => by
    refine ks15_good_A_gate_bound hn_pos hk hq1 (le_of_lt hδ0) A (le_of_lt hA_bounds.2)
      (C.isMultiKic _ (List.getElem_mem g.isLt)) (col g) ?_
    intro j i hi hitau
    by_contra! hge
    exact hnotG g ⟨(j, i), Finset.mem_product.mpr ⟨Finset.mem_univ j, hi⟩, hitau, Or.inr (le_of_lt hge)⟩
  have hcircuit_ub : (evalDim F A (evalUAlgHom A C.toMvPoly) : ℝ) ≤
      (C.topFanIn : ℝ) *
        (((1 - 1 / (2 : ℝ) ^ (3 * k + 1)) * ((k : ℝ) + 1)) ^ n *
          ((k : ℝ) + 1) ^ (δ * (n : ℝ))) := by
    calc
      (evalDim F A (evalUAlgHom A C.toMvPoly) : ℝ)
          ≤ ∑ g : Fin C.topFanIn,
              (evalDim F A (evalUAlgHom A (prodGatePoly C.circuit.gates[g.val])) : ℝ) :=
            ks15_circuit_evalDim_le_sum A C
      _ ≤ ∑ _g : Fin C.topFanIn,
            (((1 - 1 / (2 : ℝ) ^ (3 * k + 1)) * ((k : ℝ) + 1)) ^ n *
              ((k : ℝ) + 1) ^ (δ * (n : ℝ))) := Finset.sum_le_sum fun g _ => hterm_ub g
      _ = (C.topFanIn : ℝ) *
            (((1 - 1 / (2 : ℝ) ^ (3 * k + 1)) * ((k : ℝ) + 1)) ^ n *
              ((k : ℝ) + 1) ^ (δ * (n : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hs_ge_exp := ks15_delta_exp_lb hk (hk_rpow_lb.trans hcircuit_ub)
  have h25_ge_3k2 : (2 : ℝ) ^ (3 * k + 2) ≤ (2 : ℝ) ^ (25 * k) := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega : 3 * k + 2 ≤ 25 * k)
  have hnx_ge : (n : ℝ) / (2 : ℝ) ^ (25 * k) ≤ (n : ℝ) * x_gap := by
    dsimp only [x_gap]
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left (le_of_lt hn_real) (by positivity) h25_ge_3k2
  have hfinal : (2 : ℝ) ^ ((n : ℝ) / (2 : ℝ) ^ (25 * k)) ≤ (C.topFanIn : ℝ) := by
    calc
      (2 : ℝ) ^ ((n : ℝ) / (2 : ℝ) ^ (25 * k))
          ≤ Real.exp ((n : ℝ) / (2 : ℝ) ^ (25 * k)) := two_rpow_le_exp (by positivity)
      _ ≤ Real.exp ((n : ℝ) * x_gap) := Real.exp_le_exp.mpr hnx_ge
      _ ≤ (C.topFanIn : ℝ) := hs_ge_exp
  linarith

/-- **`Nat` Top Fan-In Form of KS '15 Theorem 2 (`ks15_thm2_multiKic_depth3_nat_lb_of_embedding`):**
For every `k ≥ 2`, `n ≥ 2 ^ (27 * k)`, and field `F` with `k + 1 ≤ |F|`, every multi-`k`-ic
depth-three circuit computing `ks15HardPoly F k n` satisfies `2 ^ (n / 2 ^ (25 * k)) ≤ C.topFanIn`. -/
theorem ks15_thm2_multiKic_depth3_nat_lb_of_embedding (F : Type) [Field F] {k n : Nat}
    (hk : 2 ≤ k) (hn : 2 ^ (27 * k) ≤ n) (pts : Fin (k + 1) ↪ F)
    (C : MultiKicDepth3Circuit F (4 * n) k) (hC : C.toMvPoly = ks15HardPoly F k n) :
    2 ^ (n / 2 ^ (25 * k)) ≤ C.topFanIn := by
  have hreal := ks15_thm2_multiKic_depth3_exp_lb_of_embedding F hk hn pts C hC
  have hdiv : ((n / 2 ^ (25 * k) : Nat) : ℝ) ≤ (n : ℝ) / (2 : ℝ) ^ (25 * k) := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self n (2 ^ (25 * k))
  have hpow : ((2 ^ (n / 2 ^ (25 * k)) : Nat) : ℝ) ≤ (C.topFanIn : ℝ) := by
    have heq : ((2 ^ (n / 2 ^ (25 * k)) : Nat) : ℝ) =
        (2 : ℝ) ^ ((n / 2 ^ (25 * k) : Nat) : ℝ) := by
      rw [Real.rpow_natCast]
      norm_cast
    rw [heq]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hdiv).trans hreal
  exact_mod_cast hpow

/-- Infinite-field specialization of **KS '15 Theorem 2** (`2 ^ (n / 2 ^ (25 * k)) ≤ C.topFanIn`). -/
theorem ks15_thm2_multiKic_depth3_exp_lb_infinite (F : Type) [Field F] [Infinite F]
    {k n : Nat} (hk : 2 ≤ k) (hn : 2 ^ (27 * k) ≤ n)
    (C : MultiKicDepth3Circuit F (4 * n) k) (hC : C.toMvPoly = ks15HardPoly F k n) :
    2 ^ (n / 2 ^ (25 * k)) ≤ C.topFanIn :=
  ks15_thm2_multiKic_depth3_nat_lb_of_embedding F hk hn (embeddingOfInfinite F k) C hC

/-- Finite-field specialization of **KS '15 Theorem 2** (`k + 1 ≤ Fintype.card F`). -/
theorem ks15_thm2_multiKic_depth3_exp_lb_fintype (F : Type) [Field F] [Fintype F]
    {k n : Nat} (hk : 2 ≤ k) (hn : 2 ^ (27 * k) ≤ n) (hF : k + 1 ≤ Fintype.card F)
    (C : MultiKicDepth3Circuit F (4 * n) k) (hC : C.toMvPoly = ks15HardPoly F k n) :
    2 ^ (n / 2 ^ (25 * k)) ≤ C.topFanIn :=
  ks15_thm2_multiKic_depth3_nat_lb_of_embedding F hk hn (embeddingOfFintype F hF) C hC

/-- **STACS '15 Main Lower Bound (`ks15_thm2_multiKic_depth3_exp_lb`, Closed Explicit `128 * 2^{25k}` Corollary):**
Combines `ks15HardPoly` `VNP` membership (`ks15PolyFamily_inVNP`) with the exponential multi-`k`-ic
depth-three circuit lower bound `2 ^ (n / (128 * 2 ^ (25 * k))) ≤ C.topFanIn` (and sharper
`2 ^ (n / 2 ^ (25 * k)) ≤ C.topFanIn`) for all `k ≥ 2`, `n ≥ 2 ^ (27 * k)`, and all fields `F`
with `k + 1 ≤ |F|`. -/
theorem ks15_thm2_multiKic_depth3_exp_lb (F : Type) [Field F] {k n : Nat}
    (hk : 2 ≤ k) (hn : 2 ^ (27 * k) ≤ n) (pts : Fin (k + 1) ↪ F)
    (C : MultiKicDepth3Circuit F (4 * n) k) (hC : C.toMvPoly = ks15HardPoly F k n) :
    2 ^ (n / (128 * 2 ^ (25 * k))) ≤ C.topFanIn ∧
      2 ^ (n / 2 ^ (25 * k)) ≤ C.topFanIn ∧
      (2 : ℝ) ^ ((n : ℝ) / (2 : ℝ) ^ (25 * k)) ≤ (C.topFanIn : ℝ) := by
  have hnat := ks15_thm2_multiKic_depth3_nat_lb_of_embedding F hk hn pts C hC
  have hreal := ks15_thm2_multiKic_depth3_exp_lb_of_embedding F hk hn pts C hC
  have h128 : n / (128 * 2 ^ (25 * k)) ≤ n / 2 ^ (25 * k) :=
    Nat.div_le_div_left (Nat.le_mul_of_pos_left _ (by norm_num)) (Nat.pow_pos (by norm_num))
  exact ⟨(Nat.pow_le_pow_right (by norm_num) h128).trans hnat, hnat, hreal⟩

end Lemma12AndTheorem2

end PNP.KS15MultiKicDepth3LowerBound
