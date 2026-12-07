/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RossmanThresholdGraphPatternCore
import PNP.RossmanQuasiSunflowersAndBoundedApprox
import PNP.MonotoneKWAndRazborovBarrier
import PNP.MonotoneNCHierarchyCore
import PNP.AC0ParityLowerBound
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Rossman (2014) Average-Case `Ω(n^{k/4})` Monotone Circuit Lower Bounds for `k`-Clique

This module completes the mechanization of Benjamin Rossman's average-case monotone circuit lower
bounds for the `k`-Clique problem on Erdős–Rényi random graphs `G(n, p)` near the clique threshold
`p = Θ(n^{-2/(k-1)})` (*FOCS 2010*, `doi:10.1109/focs.2010.26`; *SIAM J. Comput.*
**43**(1):256–279, 2014, `doi:10.1137/110839059`):

1. **Theorem 1 — Random `k`-Clique vs. Threshold `G(n, p)` Dichotomy & `Ω(n^{k/4 + 1/8})` Lower
   Bound (Section 1):**
   Absorbs all `(log n)^{C(k,2)}` quasi-sunflower factors into the extra `n^{1/4}` potential gap
   from `thresholdPotential_medium_ge` via the elementary bound `(log n)^m ≤ (8 m)^m n^{1/8}`
   (`log_pow_le_rpow`). Proves `rossman_monotone_kclique_dichotomy` (Theorem 1 of Rossman 2014):
   for every constant `k ≥ 4`, `c₀ > 0`, `ε > 0`, and explicit `n ≥ N_0(k, c₀, ε)`, any
   well-formed `MonotoneCircuit (n * n)` of size `≤ (ε / (2 * rossmanConst k c₀)) * n^{k/4 + 1/8}`
   (and in particular any circuit of size `≤ n^{k/4}`) accepting at least an `ε`-fraction of
   uniform `k`-cliques MUST accept `G(n, c₀ n^{-2/(k-1)})` with probability `≥ 1 - n^{-k}`.
   Deduces the unconditional `Ω(n^{k/4 + 1/8})` (hence `> n^{k/4}`) lower bound
   `rossman_monotone_kclique_size_lb` and the single-threshold one-sided / exact average-case
   lower bound `rossman_single_threshold_one_sided_lb` at `p = n^{-2/(k-1)}`.

2. **Theorem 1.2 — Two-Threshold Average-Case `G(n, p)` Monotone Lower Bound (Section 2):**
   Constructs the explicit threshold pair `p₁ = (1 - 1/k²) p_th` and
   `p₂ = p₁ + q - p₁ q ≤ p_th` with `p_th = (k! / 2)^{2/(k(k-1))} n^{-2/(k-1)}`, proving that
   `G(n, p₁)` contains a `k`-clique with probability `≥ 1/16` while `G(n, p₂)` is `k`-clique-free
   with probability `≥ 1/2`. Combining the finite Cauchy–Schwarz planted-clique bridge
   (`planted_clique_false_neg_sq_le`), circuit restriction (`restrictCircuitWithGraph`), exact
   union coupling (`erProb_union_indep`), and Theorem 1 proves `rossman_two_threshold_average_case_lb`:
   every well-formed `MonotoneCircuit (n * n)` achieving false-negative rate `≤ 1/4096` on
   `G(n, p₁)` and false-positive rate `≤ 1/8` on `G(n, p₂)` requires size `> n^{k/4}` (and
   `Ω(n^{k/4 + 1/8})`).

3. **Constant-`k` Formula / `KW` / Monotone `AC⁰` Lower Bounds, `O(n^k)` Brute-Force Upper Bound,
   Fixed-`k` Hierarchy, & Literature Comparison (Section 3):**
   - Lifts the `Ω(n^{k/4})` lower bound to monotone formulas (`rossman_monoFormula_depth_lb`),
     monotone Karchmer–Wigderson protocols (`rossman_kw_depth_lb`), and unbounded-fan-in monotone
     `AC⁰` circuits (`MonoAC0Circuit`, `rossman_monoAC0_wire_lb`).
   - Constructs an explicit well-formed brute-force `MonotoneCircuit (n * n)`
     (`bruteForceKCliqueCircuit n k`) computing `kCliqueBool n k` exactly with size
     `≤ (C(k,2) + 1) * C(n, k) ≤ n^k` and depth `O(k log n)` (placing fixed-`k` `k`-Clique in
     `mNC^1 ⊆ mP`).
   - Proves an unconditional fixed-`k` monotone circuit-size hierarchy
     (`fixed_k_monotone_clique_hierarchy`): for every `k₁ ≥ 2` and `k₂ ≥ 4 k₁ + 1`, `k₁`-Clique
     admits exact size-`≤ n^{k₁}` monotone circuits whereas `k₂`-Clique requires size
     `> n^{k₂/4} > n^{k₁}` even on average over random graphs.
   - Contrasts Rossman (2014) for constant `k ≥ 4` against growing-`k` worst-case
     Razborov/Alon–Boppana (`PNP.MonotoneKWAndRazborovBarrier.razborov_alon_boppana_exp_bound`)
     and constant-depth `AC⁰` complexity (`PNP.AC0ParityLowerBound`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.RossmanAverageCaseKCliqueMonotoneLB

open scoped BigOperators
open PNP.FiniteSearch
open PNP.BoundedDepthFregeAndInterpolation
open PNP.MonotoneKWAndRazborovBarrier
open PNP.MonotoneNCHierarchyCore
open PNP.RossmanThresholdGraphPatternCore
open PNP.RossmanQuasiSunflowersAndBoundedApprox

/-! ## Section 1: Polylog Absorption & Rossman Theorem 1 (`Ω(n^{k/4 + 1/8})` Dichotomy) -/

/-- Elementary polylog-vs-polynomial absorption: for every `m ≥ 1` and `x ≥ 1`,
`(Real.log x) ^ m ≤ (8 * m) ^ m * x ^ (1 / 8)`. -/
theorem log_pow_le_rpow {m : Nat} (hm : 1 ≤ m) {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x) ^ m ≤ (8 * (m : ℝ)) ^ m * x ^ ((1 : ℝ) / 8) := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  let α : ℝ := 1 / (8 * (m : ℝ))
  have hα_pos : 0 < α := div_pos zero_lt_one (by linarith)
  have hlog_le : Real.log (x ^ α) ≤ x ^ α := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos α)
    linarith
  rw [Real.log_rpow hx_pos] at hlog_le
  have hlogx_le : Real.log x ≤ (8 * (m : ℝ)) * x ^ α := by
    dsimp only [α] at hlog_le
    have hmul : 8 * (m : ℝ) * (1 / (8 * (m : ℝ)) * Real.log x) ≤ 8 * (m : ℝ) * x ^ (1 / (8 * (m : ℝ))) :=
      mul_le_mul_of_nonneg_left hlog_le (by linarith)
    have hcancel : 8 * (m : ℝ) * (1 / (8 * (m : ℝ)) * Real.log x) = Real.log x := by
      field_simp [ne_of_gt hm_pos]
    rwa [hcancel] at hmul
  have hlogx_nonneg : 0 ≤ Real.log x := Real.log_nonneg hx
  have hpow := pow_le_pow_left₀ hlogx_nonneg hlogx_le m
  rw [mul_pow] at hpow
  have hpow_r : (x ^ α) ^ m = x ^ (α * (m : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hx_pos)]
  rw [hpow_r] at hpow
  have hexp : α * (m : ℝ) = (1 : ℝ) / 8 := by
    dsimp only [α]
    field_simp [ne_of_gt hm_pos]
  rwa [hexp] at hpow

/-- Explicit `k`- and `c₀`-dependent constant absorbing all Rossman quasi-sunflower & polylog
factors into the `n^{1/8}` half of the `n^{1/4}` medium-pattern potential surplus. -/
noncomputable def rossmanConst (k : Nat) (c₀ : ℝ) : ℝ :=
  let E := k.choose 2
  ((k + 1 : Nat) : ℝ) * ((E + 1 : Nat) : ℝ) *
    (2 ^ (E + 2) * (4 * (k : ℝ) + (k : ℝ) ^ 2) * (8 * (E : ℝ))) ^ E *
    (max 1 c₀⁻¹) ^ E * (k : ℝ) ^ k

/-- Positivity of `rossmanConst k c₀` for all `k ≥ 4`. -/
theorem rossmanConst_pos {k : Nat} (hk : 4 ≤ k) (c₀ : ℝ) : 0 < rossmanConst k c₀ := by
  unfold rossmanConst
  dsimp only
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hE_pos : (0 : ℝ) < ((k.choose 2 : Nat) : ℝ) := by
    have : 1 ≤ k.choose 2 := by
      rw [Nat.choose_two_right]
      have : 4 * 3 ≤ k * (k - 1) := Nat.mul_le_mul hk (by omega)
      omega
    exact_mod_cast this
  have hbase : 0 < (2 : ℝ) ^ (k.choose 2 + 2) * (4 * (k : ℝ) + (k : ℝ) ^ 2) *
      (8 * ((k.choose 2 : Nat) : ℝ)) := by positivity
  have hmax : 0 < max (1 : ℝ) c₀⁻¹ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  positivity

/-- **Rossman (2014) Theorem 1 — Random `k`-Clique vs. Threshold `G(n, p)` Dichotomy:**
Fix `k ≥ 4`, `c₀ > 0`, `ε > 0`, and `n ≥ max (2 * k) 4` such that:
- `p = c₀ * n ^ (-2 / (k - 1)) ≤ 1 / 2`, and
- `2 * rossmanConst k c₀ / ε ≤ n ^ (1 / 8)`.
Then for EVERY well-formed `C : MonotoneCircuit (n * n)` of size
`C.size ≤ (ε / (2 * rossmanConst k c₀)) * n ^ ((k : ℝ) / 4 + 1 / 8)` (which in particular holds
whenever `C.size ≤ n ^ (k / 4)`!), if `C` accepts at least an `ε`-fraction of uniform `k`-cliques
(`randomCliqueProb n k (C = true) ≥ ε`), then `C` MUST accept `G(n, p)` with probability at least
`1 - n ^ (-k)`. -/
theorem rossman_monotone_kclique_dichotomy {n k : Nat} (hk : 4 ≤ k) (hn2k : 2 * k ≤ n)
    {c₀ p ε : ℝ} (hc₀ : 0 < c₀) (hp0 : 0 < p) (hp_half : p ≤ 1 / 2) (hε : 0 < ε)
    (hpeq : p = c₀ * (n : ℝ) ^ (-(2 : ℝ) / ((k : ℝ) - 1)))
    (hn_thresh : 2 * rossmanConst k c₀ / ε ≤ (n : ℝ) ^ ((1 : ℝ) / 8))
    (C : MonotoneCircuit (n * n)) (hWF : C.WellFormed)
    (hsize : (C.size : ℝ) ≤ (ε / (2 * rossmanConst k c₀)) * (n : ℝ) ^ ((k : ℝ) / 4 + 1 / 8))
    (haccept_cliques : ε ≤ randomCliqueProb n k (fun K => C.eval (graphToAssign K) = true)) :
    1 - (n : ℝ) ^ (-(k : ℝ)) ≤ erProb n p (fun G => C.eval (graphToAssign G) = true) := by
  have hn4 : 4 ≤ n := by omega
  have hkn : k ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn4R : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hp1 : p ≤ 1 := by linarith
  have hRC_pos : 0 < rossmanConst k c₀ := rossmanConst_pos hk c₀
  let E := k.choose 2
  have hE1 : 1 ≤ E := by
    dsimp only [E]; rw [Nat.choose_two_right]
    have : 4 * 3 ≤ k * (k - 1) := Nat.mul_le_mul hk (by omega)
    omega
  have hE_le_k2 : E ≤ k * k := by
    dsimp only [E]; rw [Nat.choose_two_right]
    exact le_trans (Nat.div_le_self _ 2) (Nat.mul_le_mul_left k (Nat.sub_le k 1))
  -- Choose closure parameter `γ = (4 * k + k^2) * log n`.
  let γ : ℝ := (4 * (k : ℝ) + (k : ℝ) ^ 2) * Real.log (n : ℝ)
  have hlog4 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hexp_half : Real.exp ((1 : ℝ) / 2) ≤ 2 := by
      have h1 : 1 - (1 : ℝ) / 2 ≤ Real.exp (-((1 : ℝ) / 2)) := by
        linarith [Real.add_one_le_exp (-((1 : ℝ) / 2))]
      rw [Real.exp_neg] at h1
      have hpos : 0 < Real.exp ((1 : ℝ) / 2) := Real.exp_pos _
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hpos)
      rw [inv_mul_cancel₀ (ne_of_gt hpos)] at h2
      linarith
    have he4 : Real.exp 1 ≤ (n : ℝ) := by
      have hsq : Real.exp 1 = Real.exp ((1 : ℝ) / 2) * Real.exp ((1 : ℝ) / 2) := by
        rw [← Real.exp_add]; norm_num
      have hle4 : Real.exp 1 ≤ 4 := by
        rw [hsq]
        have hpos : 0 ≤ Real.exp ((1 : ℝ) / 2) := le_of_lt (Real.exp_pos _)
        nlinarith
      exact le_trans hle4 hn4R
    have := Real.log_le_log (Real.exp_pos 1) he4
    rwa [Real.log_exp] at this
  have hγ1 : 1 ≤ γ := by
    dsimp only [γ]
    have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  have hexp_γ : Real.exp (-γ) = (n : ℝ) ^ (-(4 * (k : ℝ) + (k : ℝ) ^ 2)) := by
    dsimp only [γ]
    rw [Real.rpow_def_of_pos hn_pos]
    congr 1; ring
  have hexp_le_quarter : Real.exp (-γ) ≤ 1 / 4 := by
    rw [hexp_γ]
    have hexp_le : -(4 * (k : ℝ) + (k : ℝ) ^ 2) ≤ -(1 : ℝ) := by
      have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith
    calc (n : ℝ) ^ (-(4 * (k : ℝ) + (k : ℝ) ^ 2))
        ≤ (n : ℝ) ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hn1 hexp_le
      _ = (n : ℝ)⁻¹ := Real.rpow_neg_one (n : ℝ)
      _ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hn4R
      _ = 1 / 4 := by norm_num
  have hgap : p + Real.exp (-γ) < 1 := by linarith
  -- Apply the Master Circuit Approximation Theorem from Module 2!
  obtain ⟨hFP, hFN, hdich⟩ :=
    rossman_circuit_approx_master hk hkn hc₀ hp0 hp1 hγ1 hgap hpeq C hWF
  let A := approxCircuit n k p γ C
  let Mcoeff : ℝ :=
    ((k + 1 : Nat) : ℝ) * ((E + 1 : Nat) : ℝ) *
      (2 ^ (E + 2) * γ) ^ E * (max 1 c₀⁻¹) ^ E * (k : ℝ) ^ k
  -- Bound `Mcoeff ≤ rossmanConst k c₀ * n ^ (1 / 8)`.
  have hMcoeff_le : Mcoeff ≤ rossmanConst k c₀ * (n : ℝ) ^ ((1 : ℝ) / 8) := by
    have hlog_pow := log_pow_le_rpow hE1 hn1
    have hpow_le : (2 ^ (E + 2) * γ) ^ E ≤
        (2 ^ (E + 2) * (4 * (k : ℝ) + (k : ℝ) ^ 2) * (8 * (E : ℝ))) ^ E *
          (n : ℝ) ^ ((1 : ℝ) / 8) := by
      dsimp only [γ]
      have hrew : 2 ^ (E + 2) * ((4 * (k : ℝ) + (k : ℝ) ^ 2) * Real.log (n : ℝ)) =
          (2 ^ (E + 2) * (4 * (k : ℝ) + (k : ℝ) ^ 2)) * Real.log (n : ℝ) := by ring
      rw [hrew, mul_pow]
      have hbase_nonneg : 0 ≤ (2 ^ (E + 2) * (4 * (k : ℝ) + (k : ℝ) ^ 2)) ^ E := by positivity
      calc (2 ^ (E + 2) * (4 * (k : ℝ) + (k : ℝ) ^ 2)) ^ E * (Real.log (n : ℝ)) ^ E
          ≤ (2 ^ (E + 2) * (4 * (k : ℝ) + (k : ℝ) ^ 2)) ^ E *
              ((8 * (E : ℝ)) ^ E * (n : ℝ) ^ ((1 : ℝ) / 8)) :=
            mul_le_mul_of_nonneg_left hlog_pow hbase_nonneg
        _ = (2 ^ (E + 2) * (4 * (k : ℝ) + (k : ℝ) ^ 2) * (8 * (E : ℝ))) ^ E *
              (n : ℝ) ^ ((1 : ℝ) / 8) := by rw [← mul_assoc, ← mul_pow]
    dsimp only [Mcoeff, rossmanConst]
    have hpref_nonneg : 0 ≤ ((k + 1 : Nat) : ℝ) * ((E + 1 : Nat) : ℝ) := by positivity
    have hsuf_nonneg : 0 ≤ (max 1 c₀⁻¹) ^ E * (k : ℝ) ^ k :=
      mul_nonneg (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _) (pow_nonneg (Nat.cast_nonneg _) _)
    have h1 := mul_le_mul_of_nonneg_left hpow_le hpref_nonneg
    have h2 := mul_le_mul_of_nonneg_right h1 hsuf_nonneg
    linarith
  -- Rule out the second branch of `hdich` (`randomCliqueProb (A.trimmed = true) ≤ Mcoeff * n^(-4/3)`).
  rcases hdich with hall_true | hsmall_cliques
  · -- Branch 1: `∀ G, A.trimmed G = true`!
    -- Therefore `erProb n p (C = false) ≤ C.size * |P_SM| * exp(-γ) ≤ n ^ (-k)`.
    have hCfalse_le : erProb n p (fun G => C.eval (graphToAssign G) = false) ≤
        (C.size : ℝ) * ((smallOrMediumPatterns n k).card : ℝ) * Real.exp (-γ) := by
      have heq : (fun G => C.eval (graphToAssign G) = false) =
          (fun G => A.trimmed G = true ∧ C.eval (graphToAssign G) = false) := by
        funext G; simp [A, hall_true G]
      rw [heq]; exact hFP
    -- Bound `C.size ≤ n ^ k` (since `haccept_cliques` forces `ε ≤ 1`).
    have hε_le1 : ε ≤ 1 := by
      have hpr_le1 : randomCliqueProb n k (fun K => C.eval (graphToAssign K) = true) ≤ 1 := by
        unfold randomCliqueProb
        have hch_pos : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
        rw [div_le_one hch_pos]
        refine Nat.cast_le.mpr ?_
        rw [← card_kSubsets n k, Finset.card_filter, Finset.card_eq_sum_ones]
        refine Finset.sum_le_sum fun S _ => ?_
        split_ifs <;> omega
      linarith
    have hCsize_le_nk : (C.size : ℝ) ≤ (n : ℝ) ^ (k : ℝ) := by
      have hcoeff_le1 : ε / (2 * rossmanConst k c₀) ≤ 1 := by
        rw [div_le_one (by linarith)]
        have hRC1 : (1 : ℝ) ≤ rossmanConst k c₀ := by
          unfold rossmanConst
          dsimp only
          have h1 : (1 : ℝ) ≤ ((k + 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
          have h2 : (1 : ℝ) ≤ ((k.choose 2 + 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k.choose 2 + 1)
          have h3 : (1 : ℝ) ≤ (2 ^ (k.choose 2 + 2) * (4 * (k : ℝ) + (k : ℝ) ^ 2) *
              (8 * ((k.choose 2 : Nat) : ℝ))) ^ (k.choose 2) := by
            refine one_le_pow₀ ?_
            have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ (k.choose 2 + 2) := one_le_pow₀ (by norm_num)
            have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            have hER : (1 : ℝ) ≤ ((k.choose 2 : Nat) : ℝ) := by exact_mod_cast hE1
            have h4k : (1 : ℝ) ≤ 4 * (k : ℝ) + (k : ℝ) ^ 2 := by nlinarith
            have h8E : (1 : ℝ) ≤ 8 * ((k.choose 2 : Nat) : ℝ) := by linarith
            exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h2p h4k) h8E
          have h4 : (1 : ℝ) ≤ (max (1 : ℝ) c₀⁻¹) ^ (k.choose 2) := one_le_pow₀ (le_max_left _ _)
          have h5 : (1 : ℝ) ≤ (k : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ k))
          have ha := one_le_mul_of_one_le_of_one_le h1 h2
          have hb := one_le_mul_of_one_le_of_one_le ha h3
          have hc := one_le_mul_of_one_le_of_one_le hb h4
          exact one_le_mul_of_one_le_of_one_le hc h5
        linarith
      have hexp_le : (k : ℝ) / 4 + 1 / 8 ≤ (k : ℝ) := by
        have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      calc (C.size : ℝ)
          ≤ (ε / (2 * rossmanConst k c₀)) * (n : ℝ) ^ ((k : ℝ) / 4 + 1 / 8) := hsize
        _ ≤ 1 * (n : ℝ) ^ ((k : ℝ) / 4 + 1 / 8) :=
            mul_le_mul_of_nonneg_right hcoeff_le1 (Real.rpow_nonneg (le_of_lt hn_pos) _)
        _ = (n : ℝ) ^ ((k : ℝ) / 4 + 1 / 8) := one_mul _
        _ ≤ (n : ℝ) ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 hexp_le
    -- Bound `|smallOrMediumPatterns n k| ≤ n ^ (2 * k + k^2)`.
    have hPSM_le : ((smallOrMediumPatterns n k).card : ℝ) ≤ (n : ℝ) ^ (2 * (k : ℝ) + (k : ℝ) ^ 2) := by
      have hnat := card_smallOrMediumPatterns_le n k
      have h2k : (n + 1) ^ k * 2 ^ E ≤ n ^ (2 * k + k * k) := by
        have h1 : n + 1 ≤ 2 * n := by omega
        have h2 : (n + 1) ^ k ≤ 2 ^ k * n ^ k := by
          rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left h1 k
        have h3 : 2 ^ k ≤ n ^ k := Nat.pow_le_pow_left (by omega) k
        have h4 : 2 ^ E ≤ n ^ (k * k) :=
          le_trans (Nat.pow_le_pow_left (by omega) E) (Nat.pow_le_pow_right (by omega) hE_le_k2)
        calc (n + 1) ^ k * 2 ^ E
            ≤ (2 ^ k * n ^ k) * n ^ (k * k) := Nat.mul_le_mul h2 h4
          _ ≤ (n ^ k * n ^ k) * n ^ (k * k) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h3)
          _ = n ^ (2 * k + k * k) := by rw [← pow_add, ← pow_add, two_mul]
      have hR : ((smallOrMediumPatterns n k).card : ℝ) ≤ ((n ^ (2 * k + k * k) : Nat) : ℝ) :=
        Nat.cast_le.mpr (le_trans hnat h2k)
      rw [Nat.cast_pow, ← Real.rpow_natCast] at hR
      convert hR using 2
      push_cast; ring
    have hFP_nk : (C.size : ℝ) * ((smallOrMediumPatterns n k).card : ℝ) * Real.exp (-γ) ≤
        (n : ℝ) ^ (-(k : ℝ)) := by
      rw [hexp_γ]
      have hmul : (C.size : ℝ) * ((smallOrMediumPatterns n k).card : ℝ) ≤
          (n : ℝ) ^ (k : ℝ) * (n : ℝ) ^ (2 * (k : ℝ) + (k : ℝ) ^ 2) :=
        mul_le_mul hCsize_le_nk hPSM_le (Nat.cast_nonneg _) (Real.rpow_nonneg (le_of_lt hn_pos) _)
      calc (C.size : ℝ) * ((smallOrMediumPatterns n k).card : ℝ) *
            (n : ℝ) ^ (-(4 * (k : ℝ) + (k : ℝ) ^ 2))
          ≤ ((n : ℝ) ^ (k : ℝ) * (n : ℝ) ^ (2 * (k : ℝ) + (k : ℝ) ^ 2)) *
              (n : ℝ) ^ (-(4 * (k : ℝ) + (k : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg (le_of_lt hn_pos) _)
        _ = (n : ℝ) ^ (-(k : ℝ)) := by
            rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
            congr 1; ring
    have hcompl : erProb n p (fun G => C.eval (graphToAssign G) = false) =
        1 - erProb n p (fun G => C.eval (graphToAssign G) = true) := by
      have heq : (fun G => C.eval (graphToAssign G) = false) =
          (fun G => ¬ (C.eval (graphToAssign G) = true)) := by
        funext G; cases C.eval (graphToAssign G) <;> simp
      rw [heq]; exact bernoulliProb_not p _
    linarith
  · -- Branch 2: `Pr_K[A.trimmed K = true] ≤ Mcoeff * n ^ (-4 / 3)` contradicts `haccept_cliques`!
    exfalso
    have hsplit : randomCliqueProb n k (fun K => C.eval (graphToAssign K) = true) ≤
        randomCliqueProb n k (fun K => A.trimmed K = true) +
          randomCliqueProb n k (fun K => C.eval (graphToAssign K) = true ∧ A.trimmed K = false) := by
      have h1 : randomCliqueProb n k (fun K => C.eval (graphToAssign K) = true) ≤
          randomCliqueProb n k (fun K => ∃ b ∈ ({false, true} : Finset Bool),
            if b then A.trimmed K = true else C.eval (graphToAssign K) = true ∧ A.trimmed K = false) := by
        refine randomCliqueProb_mono fun K hCK => ?_
        cases hAK : A.trimmed K
        · exact ⟨false, by simp, by simp [hCK, hAK]⟩
        · exact ⟨true, by simp, by simp [hAK]⟩
      have h2 := le_trans h1 (randomCliqueProb_exists_le ({false, true} : Finset Bool)
        (fun b K => if b then A.trimmed K = true else C.eval (graphToAssign K) = true ∧ A.trimmed K = false))
      rw [Finset.sum_pair (by decide : false ≠ true)] at h2
      simpa [add_comm] using h2
    -- Bound the first term: `Mcoeff * n ^ (-4/3) < ε / 2`.
    have hterm1 : Mcoeff * (n : ℝ) ^ (-(4 : ℝ) / 3) < ε / 2 := by
      have h1 : Mcoeff * (n : ℝ) ^ (-(4 : ℝ) / 3) ≤
          rossmanConst k c₀ * (n : ℝ) ^ (-(1 : ℝ) / 8) * (n : ℝ) ^ (-(13 : ℝ) / 12) := by
        calc Mcoeff * (n : ℝ) ^ (-(4 : ℝ) / 3)
            ≤ (rossmanConst k c₀ * (n : ℝ) ^ ((1 : ℝ) / 8)) * (n : ℝ) ^ (-(4 : ℝ) / 3) :=
              mul_le_mul_of_nonneg_right hMcoeff_le (Real.rpow_nonneg (le_of_lt hn_pos) _)
          _ = rossmanConst k c₀ * ((n : ℝ) ^ ((1 : ℝ) / 8) * (n : ℝ) ^ (-(4 : ℝ) / 3)) := by ring
          _ = rossmanConst k c₀ * ((n : ℝ) ^ (-(1 : ℝ) / 8) * (n : ℝ) ^ (-(13 : ℝ) / 12)) := by
              rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
              congr 2; norm_num
          _ = rossmanConst k c₀ * (n : ℝ) ^ (-(1 : ℝ) / 8) * (n : ℝ) ^ (-(13 : ℝ) / 12) := by ring
      have hrc_n : rossmanConst k c₀ * (n : ℝ) ^ (-(1 : ℝ) / 8) ≤ ε / 2 := by
        have hpos8 : 0 < (n : ℝ) ^ ((1 : ℝ) / 8) := Real.rpow_pos_of_pos hn_pos _
        have h1' : 2 * rossmanConst k c₀ ≤ ε * (n : ℝ) ^ ((1 : ℝ) / 8) := by
          have h := (div_le_iff₀ hε).mp hn_thresh
          linarith
        have hneg : (n : ℝ) ^ (-(1 : ℝ) / 8) = ((n : ℝ) ^ ((1 : ℝ) / 8))⁻¹ := by
          rw [show (-(1 : ℝ) / 8) = -((1 : ℝ) / 8) by ring, Real.rpow_neg (le_of_lt hn_pos)]
        rw [hneg, ← div_eq_mul_inv, div_le_iff₀ hpos8]
        linarith
      have hlt1 : (n : ℝ) ^ (-(13 : ℝ) / 12) < 1 := by
        have hlt := Real.rpow_lt_rpow_of_exponent_lt (by linarith : (1 : ℝ) < (n : ℝ))
          (by norm_num : -(13 : ℝ) / 12 < 0)
        simpa using hlt
      calc Mcoeff * (n : ℝ) ^ (-(4 : ℝ) / 3)
          ≤ rossmanConst k c₀ * (n : ℝ) ^ (-(1 : ℝ) / 8) * (n : ℝ) ^ (-(13 : ℝ) / 12) := h1
        _ ≤ (ε / 2) * (n : ℝ) ^ (-(13 : ℝ) / 12) :=
            mul_le_mul_of_nonneg_right hrc_n (Real.rpow_nonneg (le_of_lt hn_pos) _)
        _ < (ε / 2) * 1 := mul_lt_mul_of_pos_left hlt1 (by linarith)
        _ = ε / 2 := mul_one _
    -- Bound the second term: `C.size * Mcoeff * n ^ (-(k + 1) / 4) ≤ ε / 2`.
    have hterm2 : (C.size : ℝ) * Mcoeff * (n : ℝ) ^ (-(((k : ℝ) + 1) / 4)) ≤ ε / 2 := by
      have hM_nonneg : 0 ≤ Mcoeff := by
        dsimp only [Mcoeff]
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (pow_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (by linarith)) _))
          (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)) (pow_nonneg (Nat.cast_nonneg _) _)
      calc (C.size : ℝ) * Mcoeff * (n : ℝ) ^ (-(((k : ℝ) + 1) / 4))
          ≤ ((ε / (2 * rossmanConst k c₀)) * (n : ℝ) ^ ((k : ℝ) / 4 + 1 / 8)) *
              (rossmanConst k c₀ * (n : ℝ) ^ ((1 : ℝ) / 8)) *
              (n : ℝ) ^ (-(((k : ℝ) + 1) / 4)) := by
            have h1 := mul_le_mul hsize hMcoeff_le hM_nonneg
              (mul_nonneg (div_nonneg (le_of_lt hε) (by linarith)) (Real.rpow_nonneg (le_of_lt hn_pos) _))
            exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (le_of_lt hn_pos) _)
        _ = (ε / 2) * ((n : ℝ) ^ ((k : ℝ) / 4 + 1 / 8) * (n : ℝ) ^ ((1 : ℝ) / 8) *
              (n : ℝ) ^ (-(((k : ℝ) + 1) / 4))) := by
            field_simp [ne_of_gt hRC_pos]
        _ = (ε / 2) * (n : ℝ) ^ (0 : ℝ) := by
            rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
            congr 2; ring
        _ = ε / 2 := by simp
    linarith

/-- **Unconditional `Ω(n^{k/4 + 1/8})` (and `> n^{k/4}`) Monotone Circuit Size Lower Bound:**
Any well-formed `MonotoneCircuit (n * n)` accepting at least an `ε`-fraction of uniform `k`-cliques
while rejecting `G(n, c₀ n^{-2/(k-1)})` with probability `> n^{-k}` MUST have size strictly greater
than `(ε / (2 * rossmanConst k c₀)) * n^{k/4 + 1/8}` — and strictly greater than `n^{k/4}`! -/
theorem rossman_monotone_kclique_size_lb {n k : Nat} (hk : 4 ≤ k) (hn2k : 2 * k ≤ n)
    {c₀ p ε : ℝ} (hc₀ : 0 < c₀) (hp0 : 0 < p) (hp_half : p ≤ 1 / 2) (hε : 0 < ε)
    (hpeq : p = c₀ * (n : ℝ) ^ (-(2 : ℝ) / ((k : ℝ) - 1)))
    (hn_thresh : 2 * rossmanConst k c₀ / ε ≤ (n : ℝ) ^ ((1 : ℝ) / 8))
    (C : MonotoneCircuit (n * n)) (hWF : C.WellFormed)
    (haccept_cliques : ε ≤ randomCliqueProb n k (fun K => C.eval (graphToAssign K) = true))
    (hreject_er : (n : ℝ) ^ (-(k : ℝ)) < erProb n p (fun G => C.eval (graphToAssign G) = false)) :
    (ε / (2 * rossmanConst k c₀)) * (n : ℝ) ^ ((k : ℝ) / 4 + 1 / 8) < (C.size : ℝ) ∧
    (n : ℝ) ^ ((k : ℝ) / 4) < (C.size : ℝ) := by
  have hstrong : (ε / (2 * rossmanConst k c₀)) * (n : ℝ) ^ ((k : ℝ) / 4 + 1 / 8) < (C.size : ℝ) := by
    by_contra hle
    push Not at hle
    have hacc := rossman_monotone_kclique_dichotomy hk hn2k hc₀ hp0 hp_half hε hpeq hn_thresh
      C hWF hle haccept_cliques
    have hcompl : erProb n p (fun G => C.eval (graphToAssign G) = false) =
        1 - erProb n p (fun G => C.eval (graphToAssign G) = true) := by
      have heq : (fun G => C.eval (graphToAssign G) = false) =
          (fun G => ¬ (C.eval (graphToAssign G) = true)) := by
        funext G; cases C.eval (graphToAssign G) <;> simp
      rw [heq]; exact bernoulliProb_not p _
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hRC_pos : 0 < rossmanConst k c₀ := rossmanConst_pos hk c₀
  have hnk4_le : (n : ℝ) ^ ((k : ℝ) / 4) ≤
      (ε / (2 * rossmanConst k c₀)) * (n : ℝ) ^ ((k : ℝ) / 4 + 1 / 8) := by
    rw [Real.rpow_add hn_pos]
    have h1 : (1 : ℝ) ≤ (ε / (2 * rossmanConst k c₀)) * (n : ℝ) ^ ((1 : ℝ) / 8) := by
      have hmul := mul_le_mul_of_nonneg_left hn_thresh
        (by positivity : 0 ≤ ε / (2 * rossmanConst k c₀))
      have hcancel : ε / (2 * rossmanConst k c₀) * (2 * rossmanConst k c₀ / ε) = 1 := by
        field_simp [ne_of_gt hε, ne_of_gt hRC_pos]
      rwa [hcancel] at hmul
    have hnk0 : 0 ≤ (n : ℝ) ^ ((k : ℝ) / 4) := Real.rpow_nonneg (le_of_lt hn_pos) _
    calc (n : ℝ) ^ ((k : ℝ) / 4)
        = (n : ℝ) ^ ((k : ℝ) / 4) * 1 := (mul_one _).symm
      _ ≤ (n : ℝ) ^ ((k : ℝ) / 4) * ((ε / (2 * rossmanConst k c₀)) * (n : ℝ) ^ ((1 : ℝ) / 8)) :=
          mul_le_mul_of_nonneg_left h1 hnk0
      _ = ε / (2 * rossmanConst k c₀) * ((n : ℝ) ^ ((k : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 8)) := by ring
  exact ⟨hstrong, lt_of_le_of_lt hnk4_le hstrong⟩

/-- **Single-Threshold One-Sided / Exact Average-Case Lower Bound at `p = n^{-2/(k-1)}`:**
At the exact clique threshold `p = n^{-2/(k-1)}` (`c₀ = 1`), any well-formed `MonotoneCircuit (n * n)`
that accepts every `k`-clique (or computes `hasClique n k` exactly) and has false-positive rate
`≤ 1/2` on `G(n, n^{-2/(k-1)})` requires size strictly greater than `n ^ (k / 4)` (and
`Ω(n^{k/4 + 1/8})`). -/
theorem rossman_single_threshold_one_sided_lb {n k : Nat} (hk : 4 ≤ k) (hn2k : 2 * k ≤ n)
    (hnt : 2 * rossmanConst k 1 ≤ (n : ℝ) ^ ((1 : ℝ) / 8))
    (C : MonotoneCircuit (n * n)) (hWF : C.WellFormed)
    (hpos_all : ∀ S : Finset (Fin n), S.card = k → C.eval (cliqueAssign S) = true)
    (hfp_le : erProb n ((n : ℝ) ^ (-(2 : ℝ) / ((k : ℝ) - 1)))
      (fun G => C.eval (graphToAssign G) = true ∧ kCliqueBool n k G = false) ≤ 1 / 2) :
    (1 / (2 * rossmanConst k 1)) * (n : ℝ) ^ ((k : ℝ) / 4 + 1 / 8) < (C.size : ℝ) ∧
    (n : ℝ) ^ ((k : ℝ) / 4) < (C.size : ℝ) := by
  let p : ℝ := (n : ℝ) ^ (-(2 : ℝ) / ((k : ℝ) - 1))
  have hn4 : 4 ≤ n := by omega
  have hkn : k ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hp0 : 0 < p := Real.rpow_pos_of_pos hn_pos _
  have hp_half : p ≤ 1 / 2 := by
    -- Wait: `n ^ (1 / 8) ≥ 2 * rossmanConst k 1 ≥ 2 ^ (k.choose 2 + 2) ≥ 2^8`, so `n ≥ 2^k`, hence `p ≤ 1/2`!
    have hRC_ge : (2 : ℝ) ^ k ≤ rossmanConst k 1 := by
      unfold rossmanConst; dsimp only
      have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hE1 : 1 ≤ k.choose 2 := by
        rw [Nat.choose_two_right]; have : 4 * 3 ≤ k * (k - 1) := Nat.mul_le_mul hk (by omega); omega
      have h1 : (1 : ℝ) ≤ ((k + 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
      have h2 : (1 : ℝ) ≤ ((k.choose 2 + 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k.choose 2 + 1)
      have h3 : (1 : ℝ) ≤ (2 ^ (k.choose 2 + 2) * (4 * (k : ℝ) + (k : ℝ) ^ 2) *
          (8 * ((k.choose 2 : Nat) : ℝ))) ^ (k.choose 2) := by
        refine one_le_pow₀ ?_
        have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ (k.choose 2 + 2) := one_le_pow₀ (by norm_num)
        have hER : (1 : ℝ) ≤ ((k.choose 2 : Nat) : ℝ) := by exact_mod_cast hE1
        have h4k : (1 : ℝ) ≤ 4 * (k : ℝ) + (k : ℝ) ^ 2 := by nlinarith
        have h8E : (1 : ℝ) ≤ 8 * ((k.choose 2 : Nat) : ℝ) := by linarith
        exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h2p h4k) h8E
      have h4 : (1 : ℝ) ≤ (max (1 : ℝ) (1 : ℝ)⁻¹) ^ (k.choose 2) := one_le_pow₀ (le_max_left _ _)
      have h5 : (2 : ℝ) ^ k ≤ (k : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) (by linarith) k
      have ha := one_le_mul_of_one_le_of_one_le h1 h2
      have hb := one_le_mul_of_one_le_of_one_le ha h3
      have hc := one_le_mul_of_one_le_of_one_le hb h4
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
    have h2k_le_n : (2 : ℝ) ^ (k - 1) ≤ (n : ℝ) ^ (2 : ℝ) := by
      have hpow1 : (2 : ℝ) ^ k ≤ (n : ℝ) ^ ((1 : ℝ) / 8) := by
        linarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
      have hpow2 : (2 : ℝ) ^ (k - 1) ≤ (2 : ℝ) ^ k :=
        pow_le_pow_right₀ (by norm_num) (Nat.sub_le k 1)
      have hpow3 : (n : ℝ) ^ ((1 : ℝ) / 8) ≤ (n : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      linarith
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have h2_le_n : (2 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / ((k : ℝ) - 1)) := by
      have h1 : ((2 : ℝ) ^ ((k : ℝ) - 1)) ^ (1 / ((k : ℝ) - 1)) ≤
          ((n : ℝ) ^ (2 : ℝ)) ^ (1 / ((k : ℝ) - 1)) := by
        refine Real.rpow_le_rpow (by positivity) ?_ (div_nonneg zero_le_one (le_of_lt hk1_pos))
        have hcast : (2 : ℝ) ^ ((k : ℝ) - 1) = (2 : ℝ) ^ (k - 1) := by
          rw [← Real.rpow_natCast, Nat.cast_sub (by omega), Nat.cast_one]
        rwa [hcast]
      rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (le_of_lt hn_pos)] at h1
      have hc1 : ((k : ℝ) - 1) * (1 / ((k : ℝ) - 1)) = 1 := by field_simp [ne_of_gt hk1_pos]
      have hc2 : (2 : ℝ) * (1 / ((k : ℝ) - 1)) = 2 / ((k : ℝ) - 1) := by ring
      rw [hc1, hc2, Real.rpow_one] at h1
      exact h1
    dsimp only [p]
    rw [show -(2 : ℝ) / ((k : ℝ) - 1) = -((2 : ℝ) / ((k : ℝ) - 1)) by ring,
      Real.rpow_neg (le_of_lt hn_pos)]
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 2) h2_le_n
    linarith
  -- `randomCliqueProb n k (C = true) = 1`.
  have hacc1 : (1 : ℝ) ≤ randomCliqueProb n k (fun K => C.eval (graphToAssign K) = true) := by
    unfold randomCliqueProb
    have hch_pos : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
    rw [one_le_div hch_pos]
    refine Nat.cast_le.mpr ?_
    rw [← card_kSubsets n k, Finset.card_eq_sum_ones, Finset.card_filter]
    refine Finset.sum_le_sum fun S hS => ?_
    have ht : C.eval (graphToAssign (cliqueGraph S)) = true := by
      rw [graphToAssign_cliqueGraph]
      exact hpos_all S (Finset.mem_powersetCard.mp hS).2
    simp [ht]
  -- Upper-bound `Pr[kClique = true]` by `1 / k! ≤ 1 / 24`, hence `Pr[C = false] ≥ 1 - 1/24 - 1/2 > n^(-k)`.
  have hcl_ub : erProb n p (fun G => kCliqueBool n k G = true) ≤ 1 / 24 := by
    have h1 := erProb_kClique_le_expect n k (le_of_lt hp0) (by linarith)
    have hch_le : (n.choose k : ℝ) * (k.factorial : ℝ) ≤ (n : ℝ) ^ k := by
      have hnat : n.choose k * k.factorial ≤ n ^ k := by
        rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow n k
      exact_mod_cast hnat
    have hp_pow : p ^ (k.choose 2) = (n : ℝ) ^ (-(k : ℝ)) := by
      dsimp only [p]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)]
      congr 1
      have h2c : 2 * (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
        rw [Nat.choose_two_right]
        have heven : 2 ∣ k * (k - 1) := Nat.even_mul_pred_self k |>.two_dvd
        rw [Nat.cast_div heven (by norm_num), Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
        norm_num; ring
      have hk1 : (k : ℝ) - 1 ≠ 0 := by
        have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      field_simp [hk1]; linarith
    have hfac24 : (24 : ℝ) ≤ (k.factorial : ℝ) := by
      have hle : (4 : Nat).factorial ≤ k.factorial := Nat.factorial_le hk
      have h24 : (4 : Nat).factorial = 24 := by decide
      rw [h24] at hle
      exact_mod_cast hle
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by linarith
    have hprod : (n.choose k : ℝ) * p ^ (k.choose 2) ≤ 1 / (k.factorial : ℝ) := by
      rw [hp_pow, Real.rpow_neg (le_of_lt hn_pos), Real.rpow_natCast]
      rw [le_div_iff₀ hfac_pos]
      have hmul : (n.choose k : ℝ) * ((n : ℝ) ^ k)⁻¹ * (k.factorial : ℝ) =
          ((n.choose k : ℝ) * (k.factorial : ℝ)) / (n : ℝ) ^ k := by ring
      rw [hmul, div_le_one (pow_pos hn_pos k)]
      exact hch_le
    have hinv : 1 / (k.factorial : ℝ) ≤ 1 / 24 := one_div_le_one_div_of_le (by norm_num) hfac24
    linarith
  have hCtrue_ub : erProb n p (fun G => C.eval (graphToAssign G) = true) ≤ 1 / 24 + 1 / 2 := by
    have hsub : ∀ G, C.eval (graphToAssign G) = true →
        kCliqueBool n k G = true ∨ (C.eval (graphToAssign G) = true ∧ kCliqueBool n k G = false) := by
      intro G hG
      cases hcl : kCliqueBool n k G
      · exact Or.inr ⟨hG, rfl⟩
      · exact Or.inl rfl
    have h1 := le_trans (bernoulliProb_mono (le_of_lt hp0) (by linarith) hsub)
      (bernoulliProb_or_le (le_of_lt hp0) (by linarith) _ _)
    unfold erProb at hcl_ub hfp_le ⊢
    linarith
  have hCfalse_lb : (n : ℝ) ^ (-(k : ℝ)) < erProb n p (fun G => C.eval (graphToAssign G) = false) := by
    have hcompl : erProb n p (fun G => C.eval (graphToAssign G) = false) =
        1 - erProb n p (fun G => C.eval (graphToAssign G) = true) := by
      have heq : (fun G => C.eval (graphToAssign G) = false) =
          (fun G => ¬ (C.eval (graphToAssign G) = true)) := by
        funext G; cases C.eval (graphToAssign G) <;> simp
      rw [heq]; exact bernoulliProb_not p _
    have hnk_lt : (n : ℝ) ^ (-(k : ℝ)) ≤ 1 / 4 := by
      have h1 : (n : ℝ) ^ (-(k : ℝ)) ≤ (n : ℝ) ^ (-(1 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by
          have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          linarith)
      rw [Real.rpow_neg_one] at h1
      have h2 : (n : ℝ)⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hn4)
      linarith
    linarith
  have hpeq1 : p = 1 * (n : ℝ) ^ (-(2 : ℝ) / ((k : ℝ) - 1)) := (one_mul _).symm
  have hnt1 : 2 * rossmanConst k 1 / 1 ≤ (n : ℝ) ^ ((1 : ℝ) / 8) := by simpa using hnt
  have hres := rossman_monotone_kclique_size_lb hk hn2k zero_lt_one hp0 hp_half zero_lt_one
    hpeq1 hnt1 C hWF hacc1 hCfalse_lb
  exact hres

/-! ## Section 2: Rossman Theorem 1.2 — Two-Threshold Average-Case `G(n, p)` Lower Bound -/

/-- Exact threshold constant `c_th(k) = (k! / 2) ^ (2 / (k * (k - 1)))` giving
`c_th(k) ^ C(k, 2) = k! / 2`, so `E[X_k] ≈ 1 / 2` at `p_th = c_th(k) * n ^ (-2 / (k - 1))`. -/
noncomputable def thresholdConst (k : Nat) : ℝ :=
  ((k.factorial : ℝ) / 2) ^ ((2 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)))

/-- Positivity and `≥ 1` lower bound for `thresholdConst k` (`k ≥ 4`). -/
theorem one_le_thresholdConst {k : Nat} (hk : 4 ≤ k) : 1 ≤ thresholdConst k := by
  unfold thresholdConst
  have hfac24 : (24 : ℝ) ≤ (k.factorial : ℝ) := by
    have hle : (4 : Nat).factorial ≤ k.factorial := Nat.factorial_le hk
    have h24 : (4 : Nat).factorial = 24 := by decide
    rw [h24] at hle; exact_mod_cast hle
  have hbase : (1 : ℝ) ≤ (k.factorial : ℝ) / 2 := by linarith
  have hexp : 0 ≤ (2 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
    have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    positivity
  exact Real.one_le_rpow hbase hexp

/-- Exact power identity `(thresholdConst k) ^ (k.choose 2) = k! / 2` for `k ≥ 4`. -/
theorem thresholdConst_pow_choose_two {k : Nat} (hk : 4 ≤ k) :
    (thresholdConst k) ^ (k.choose 2) = (k.factorial : ℝ) / 2 := by
  unfold thresholdConst
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) / 2 := by
    have : 0 < k.factorial := Nat.factorial_pos k
    have hR : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast this
    linarith
  rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hfac_pos)]
  have h2c : 2 * (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
    rw [Nat.choose_two_right]
    have heven : 2 ∣ k * (k - 1) := Nat.even_mul_pred_self k |>.two_dvd
    rw [Nat.cast_div heven (by norm_num), Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
    norm_num; ring
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hk1 : (k : ℝ) - 1 ≠ 0 := by
    have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hexp : (2 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) * (k.choose 2 : ℝ) = 1 := by
    field_simp [hk0, hk1]; linarith
  rw [hexp, Real.rpow_one]

/-- **Rossman (2014) Theorem 1.2 — Two-Threshold Average-Case `G(n, p)` Monotone Lower Bound:**
For every constant `k ≥ 4` and every sufficiently large `n`, define the threshold pair:
- `p_th := thresholdConst k * n ^ (-2 / (k - 1))`,
- `p₁ := (1 - 1 / k²) * p_th`,
- `q := (1 / k²) * p_th`,
- `p₂ := p₁ + q - p₁ * q` (so `p₁ < p₂ ≤ p_th`, all `Θ_k(n^{-2/(k-1)})`).
Then:
1. Both thresholds are genuinely non-trivial:
   `Pr_{G(n, p₁)}[kCliqueBool = true] ≥ 1 / 16` AND `Pr_{G(n, p₂)}[kCliqueBool = false] ≥ 1 / 2`.
2. Every well-formed `MonotoneCircuit (n * n)` achieving false-negative error `≤ 1 / 4096` on
   `G(n, p₁)` and false-positive error `≤ 1 / 8` on `G(n, p₂)` MUST satisfy `C.size > n ^ (k / 4)`
   and `C.size > (1 / (4 * rossmanConst k (thresholdConst k / k²))) * n ^ (k / 4 + 1 / 8)`. -/
theorem rossman_two_threshold_average_case_lb {n k : Nat} (hk : 4 ≤ k)
    (hn_sq : 2 * k * k ≤ n)
    (hp_th_half : thresholdConst k * (n : ℝ) ^ (-(2 : ℝ) / ((k : ℝ) - 1)) ≤ 1 / 2)
    (hn_second : (k : ℝ) ^ (2 * k + 1) * (max 1 ((1 - 1 / (k : ℝ) ^ 2) * thresholdConst k)⁻¹) ^ (k.choose 2) ≤ (n : ℝ))
    (hn_thresh : 4 * rossmanConst k (thresholdConst k / (k : ℝ) ^ 2) ≤ (n : ℝ) ^ ((1 : ℝ) / 8)) :
    let p_th := thresholdConst k * (n : ℝ) ^ (-(2 : ℝ) / ((k : ℝ) - 1))
    let p₁ := (1 - 1 / (k : ℝ) ^ 2) * p_th
    let q := (1 / (k : ℝ) ^ 2) * p_th
    let p₂ := p₁ + q - p₁ * q
    (1 : ℝ) / 16 ≤ erProb n p₁ (fun G => kCliqueBool n k G = true) ∧
    (1 : ℝ) / 2 ≤ erProb n p₂ (fun G => kCliqueBool n k G = false) ∧
    ∀ C : MonotoneCircuit (n * n), C.WellFormed →
      erProb n p₁ (fun G => C.eval (graphToAssign G) = false ∧ kCliqueBool n k G = true) ≤ 1 / 4096 →
      erProb n p₂ (fun G => C.eval (graphToAssign G) = true ∧ kCliqueBool n k G = false) ≤ 1 / 8 →
      (1 / (4 * rossmanConst k (thresholdConst k / (k : ℝ) ^ 2))) *
        (n : ℝ) ^ ((k : ℝ) / 4 + 1 / 8) < (C.size : ℝ) ∧
      (n : ℝ) ^ ((k : ℝ) / 4) < (C.size : ℝ) := by
  intro p_th p₁ q p₂
  have hn2k : 2 * k ≤ n := by nlinarith
  have hkn : k ≤ n := by omega
  have hn4 : 4 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hcth1 : 1 ≤ thresholdConst k := one_le_thresholdConst hk
  have hcth_pos : 0 < thresholdConst k := lt_of_lt_of_le zero_lt_one hcth1
  have hpth_pos : 0 < p_th := mul_pos hcth_pos (Real.rpow_pos_of_pos hn_pos _)
  have hk2_pos : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  have hfrac_pos : 0 < 1 - 1 / (k : ℝ) ^ 2 := by
    have : 1 / (k : ℝ) ^ 2 ≤ 1 / 16 := by
      rw [div_le_div_iff₀ hk2_pos (by norm_num)]; nlinarith
    linarith
  have hfrac_le1 : 1 - 1 / (k : ℝ) ^ 2 ≤ 1 := by
    have : 0 ≤ 1 / (k : ℝ) ^ 2 := by positivity
    linarith
  have hp1_pos : 0 < p₁ := mul_pos hfrac_pos hpth_pos
  have hp1_le_th : p₁ ≤ p_th := by nlinarith
  have hp1_le1 : p₁ ≤ 1 := by linarith
  have hq_pos : 0 < q := mul_pos (div_pos zero_lt_one hk2_pos) hpth_pos
  have hq_half : q ≤ 1 / 2 := by
    have : 1 / (k : ℝ) ^ 2 ≤ 1 := by rw [div_le_one hk2_pos]; nlinarith
    nlinarith
  have hp2_pos : 0 < p₂ := by dsimp only [p₂]; nlinarith
  have hp2_le_th : p₂ ≤ p_th := by
    have hsum : p₁ + q = p_th := by dsimp only [p₁, q]; ring
    dsimp only [p₂]
    nlinarith [mul_nonneg (le_of_lt hp1_pos) (le_of_lt hq_pos)]
  have hp2_le1 : p₂ ≤ 1 := by linarith
  -- Exact identity `p_th ^ C(k,2) = (k! / 2) * n ^ (-k)`.
  have hpth_pow : p_th ^ (k.choose 2) = ((k.factorial : ℝ) / 2) * (n : ℝ) ^ (-(k : ℝ)) := by
    dsimp only [p_th]
    rw [mul_pow, thresholdConst_pow_choose_two hk]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)]
    congr 1
    have h2c : 2 * (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
      rw [Nat.choose_two_right]
      have heven : 2 ∣ k * (k - 1) := Nat.even_mul_pred_self k |>.two_dvd
      rw [Nat.cast_div heven (by norm_num), Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
      norm_num; ring
    have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hk1]; linarith
  -- Upper bound `C(n, k) * p_th ^ C(k, 2) ≤ 1 / 2`.
  have hμth_ub : (n.choose k : ℝ) * p_th ^ (k.choose 2) ≤ 1 / 2 := by
    rw [hpth_pow, Real.rpow_neg (le_of_lt hn_pos), Real.rpow_natCast]
    have hnat : n.choose k * k.factorial ≤ n ^ k := by
      rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow n k
    have hR : (n.choose k : ℝ) * (k.factorial : ℝ) ≤ (n : ℝ) ^ k := by exact_mod_cast hnat
    have hmul : (n.choose k : ℝ) * ((k.factorial : ℝ) / 2 * ((n : ℝ) ^ k)⁻¹) =
        ((n.choose k : ℝ) * (k.factorial : ℝ)) / (2 * (n : ℝ) ^ k) := by ring
    rw [hmul, div_le_iff₀ (mul_pos (by norm_num) (pow_pos hn_pos k))]
    linarith
  have hμ1_ub : (n.choose k : ℝ) * p₁ ^ (k.choose 2) ≤ 1 / 2 :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt hp1_pos) hp1_le_th _)
      (Nat.cast_nonneg _)) hμth_ub
  have hμ2_ub : (n.choose k : ℝ) * p₂ ^ (k.choose 2) ≤ 1 / 2 :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt hp2_pos) hp2_le_th _)
      (Nat.cast_nonneg _)) hμth_ub
  -- Lower bound `C(n, k) * p₁ ^ C(k, 2) ≥ 1 / 8` using Bernoulli's inequality!
  have hbernoulli : ∀ (x : ℝ) (m : Nat), 0 ≤ x → x ≤ 1 → 1 - (m : ℝ) * x ≤ (1 - x) ^ m := by
    intro x m hx0 hx1
    induction m with
    | zero => simp
    | succ m ih =>
        rw [pow_succ, Nat.cast_succ]
        have h1 : (1 - (m : ℝ) * x) * (1 - x) ≤ (1 - x) ^ m * (1 - x) :=
          mul_le_mul_of_nonneg_right ih (by linarith)
        nlinarith [mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ (m : ℝ)) (sq_nonneg x)]
  have hμ1_lb : (1 : ℝ) / 8 ≤ (n.choose k : ℝ) * p₁ ^ (k.choose 2) := by
    -- `(n - k)^k ≤ n.descFactorial k = n.choose k * k!`, and `(1 - k/n)^k ≥ 1 - k^2/n ≥ 1/2`.
    have hdesc_lb : (n - k) ^ k ≤ n.choose k * k.factorial := by
      rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      have hlb : ∀ m a : Nat, a ≤ m → (m - a) ^ a ≤ m.descFactorial a := by
        intro m a
        induction a generalizing m with
        | zero => intro _; simp
        | succ a ih =>
            intro ham
            rw [Nat.descFactorial_succ, pow_succ, Nat.mul_comm (m - a)]
            exact Nat.mul_le_mul (le_trans (Nat.pow_le_pow_left (by omega) a) (ih m (by omega))) (by omega)
      exact hlb n k hkn
    have hdesc_lbR : ((n : ℝ) - (k : ℝ)) ^ k ≤ (n.choose k : ℝ) * (k.factorial : ℝ) := by
      have hcast : ((n - k : Nat) : ℝ) = (n : ℝ) - (k : ℝ) := by
        rw [Nat.cast_sub hkn]
      rw [← hcast, ← Nat.cast_pow]; exact_mod_cast hdesc_lb
    have hkn_half : (1 : ℝ) / 2 ≤ (1 - (k : ℝ) / (n : ℝ)) ^ k := by
      have hkn0 : 0 ≤ (k : ℝ) / (n : ℝ) := by positivity
      have hkn1 : (k : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hkn)
      have hb := hbernoulli ((k : ℝ) / (n : ℝ)) k hkn0 hkn1
      have hsqR : 2 * (k : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_sq
      have hle : (k : ℝ) * ((k : ℝ) / (n : ℝ)) ≤ 1 / 2 := by
        rw [mul_div_assoc', div_le_iff₀ hn_pos]; nlinarith
      linarith
    have hnk_half : (1 : ℝ) / 2 * (n : ℝ) ^ k ≤ (n.choose k : ℝ) * (k.factorial : ℝ) := by
      have hrew : (1 - (k : ℝ) / (n : ℝ)) ^ k * (n : ℝ) ^ k = ((n : ℝ) - (k : ℝ)) ^ k := by
        rw [← mul_pow]; congr 1; field_simp [ne_of_gt hn_pos]
      calc (1 : ℝ) / 2 * (n : ℝ) ^ k
          ≤ (1 - (k : ℝ) / (n : ℝ)) ^ k * (n : ℝ) ^ k :=
            mul_le_mul_of_nonneg_right hkn_half (pow_nonneg (le_of_lt hn_pos) k)
        _ = ((n : ℝ) - (k : ℝ)) ^ k := hrew
        _ ≤ (n.choose k : ℝ) * (k.factorial : ℝ) := hdesc_lbR
    have hfrac_pow : (1 : ℝ) / 2 ≤ (1 - 1 / (k : ℝ) ^ 2) ^ (k.choose 2) := by
      have hb := hbernoulli (1 / (k : ℝ) ^ 2) (k.choose 2) (by positivity)
        (by rw [div_le_one hk2_pos]; nlinarith)
      have hch_le : (k.choose 2 : ℝ) ≤ (k : ℝ) ^ 2 / 2 := by
        have h2c : 2 * (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
          rw [Nat.choose_two_right]
          have heven : 2 ∣ k * (k - 1) := Nat.even_mul_pred_self k |>.two_dvd
          rw [Nat.cast_div heven (by norm_num), Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
          norm_num; ring
        nlinarith
      have hmul : (k.choose 2 : ℝ) * (1 / (k : ℝ) ^ 2) ≤ 1 / 2 := by
        rw [mul_one_div, div_le_iff₀ hk2_pos]; linarith
      linarith
    dsimp only [p₁]
    rw [mul_pow, hpth_pow, Real.rpow_neg (le_of_lt hn_pos), Real.rpow_natCast]
    have h1 : (1 : ℝ) / 4 ≤ (n.choose k : ℝ) * ((k.factorial : ℝ) / 2 * ((n : ℝ) ^ k)⁻¹) := by
      have hrew : (n.choose k : ℝ) * ((k.factorial : ℝ) / 2 * ((n : ℝ) ^ k)⁻¹) =
          ((n.choose k : ℝ) * (k.factorial : ℝ)) / (2 * (n : ℝ) ^ k) := by ring
      rw [hrew, le_div_iff₀ (mul_pos (by norm_num) (pow_pos hn_pos k))]
      linarith
    have hrew2 : (n.choose k : ℝ) * ((1 - 1 / (k : ℝ) ^ 2) ^ k.choose 2 *
        ((k.factorial : ℝ) / 2 * ((n : ℝ) ^ k)⁻¹)) =
        (1 - 1 / (k : ℝ) ^ 2) ^ k.choose 2 *
          ((n.choose k : ℝ) * ((k.factorial : ℝ) / 2 * ((n : ℝ) ^ k)⁻¹)) := by ring
    rw [hrew2]
    nlinarith
  -- Apply `erProb_kClique_theta_one` at `p₁`, and Markov at `p₂`!
  let c₁ : ℝ := (1 - 1 / (k : ℝ) ^ 2) * thresholdConst k
  have hc₁_pos : 0 < c₁ := mul_pos hfrac_pos hcth_pos
  have hp1_eq : p₁ = c₁ * (n : ℝ) ^ (-(2 : ℝ) / ((k : ℝ) - 1)) := by dsimp only [p₁, p_th, c₁]; ring
  have htheta1 := erProb_kClique_theta_one hk hn2k hc₁_pos hp1_pos hp1_le1
    (by norm_num : (0 : ℝ) < 1 / 8) hp1_eq hμ1_lb hμ1_ub hn_second
  have hp1_cl_lb : (1 : ℝ) / 16 ≤ erProb n p₁ (fun G => kCliqueBool n k G = true) := by
    linarith [htheta1.1]
  have hp2_nocl_lb : (1 : ℝ) / 2 ≤ erProb n p₂ (fun G => kCliqueBool n k G = false) := by
    have hcl2 := le_trans (erProb_kClique_le_expect n k (le_of_lt hp2_pos) hp2_le1) hμ2_ub
    have hcompl : erProb n p₂ (fun G => kCliqueBool n k G = false) =
        1 - erProb n p₂ (fun G => kCliqueBool n k G = true) := by
      have heq : (fun G => kCliqueBool n k G = false) = (fun G => ¬ (kCliqueBool n k G = true)) := by
        funext G; cases kCliqueBool n k G <;> simp
      rw [heq]; exact bernoulliProb_not p₂ _
    linarith
  refine ⟨hp1_cl_lb, hp2_nocl_lb, ?_⟩
  -- Now prove the lower bound for ANY well-formed `C` with small errors at `p₁` and `p₂`!
  intro C hWF hFN1 hFP2
  let cq : ℝ := thresholdConst k / (k : ℝ) ^ 2
  have hcq_pos : 0 < cq := div_pos hcth_pos hk2_pos
  have hq_eq : q = cq * (n : ℝ) ^ (-(2 : ℝ) / ((k : ℝ) - 1)) := by
    dsimp only [q, p_th, cq]; ring
  have hRCq_pos : 0 < rossmanConst k cq := rossmanConst_pos hk cq
  have hn_thresh_half : 2 * rossmanConst k cq / (1 / 2) ≤ (n : ℝ) ^ ((1 : ℝ) / 8) := by
    have heq : 2 * rossmanConst k cq / (1 / 2) = 4 * rossmanConst k cq := by ring
    rw [heq]; exact hn_thresh
  -- First prove the strong lower bound by contradiction!
  have hstrong : (1 / (4 * rossmanConst k cq)) * (n : ℝ) ^ ((k : ℝ) / 4 + 1 / 8) < (C.size : ℝ) := by
    by_contra hle
    push Not at hle
    have hsize_half : (C.size : ℝ) ≤ ((1 / 2) / (2 * rossmanConst k cq)) * (n : ℝ) ^ ((k : ℝ) / 4 + 1 / 8) := by
      convert hle using 2; ring
    -- Step 1: Bound second moment `E_{p₁}[X_k²] ≤ 2 * μ₁`.
    let μ₁ := (n.choose k : ℝ) * p₁ ^ (k.choose 2)
    have hsq1 := erExpect_cliqueCount_sq_threshold_le hk hn2k hc₁_pos hp1_pos hp1_le1 hp1_eq
    have herr_le1 : (k : ℝ) ^ (2 * k + 1) * (max 1 c₁⁻¹) ^ (k.choose 2) / (n : ℝ) ≤ 1 :=
      (div_le_one hn_pos).mpr hn_second
    have hsq1_le : erExpect n p₁ (fun G => (cliqueCount n k G : ℝ) ^ 2) ≤ 2 * μ₁ := by
      have h1 : erExpect n p₁ (fun G => (cliqueCount n k G : ℝ) ^ 2) ≤ μ₁ ^ 2 + μ₁ + 1 * μ₁ ^ 2 := by
        refine le_trans hsq1 ?_
        have := mul_le_mul_of_nonneg_right herr_le1 (sq_nonneg μ₁)
        linarith
      nlinarith [hμ1_ub]
    -- Step 2: Planted-clique Cauchy–Schwarz bridge at `p₁`!
    let avgFN : ℝ :=
      (∑ S ∈ kSubsets n k,
        erProb n p₁ (fun G => C.eval (graphToAssign (graphUnion G (cliqueGraph S))) = false)) /
      (n.choose k : ℝ)
    have hch_pos : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
    have hcs := planted_clique_false_neg_sq_le n k (le_of_lt hp1_pos) hp1_le1
      (fun G => C.eval (graphToAssign G) = false)
    have hLHS_eq : p₁ ^ (k.choose 2) *
        (∑ S ∈ kSubsets n k,
          erProb n p₁ (fun G => C.eval (graphToAssign (graphUnion G (cliqueGraph S))) = false)) =
        μ₁ * avgFN := by
      dsimp only [μ₁, avgFN]; field_simp [ne_of_gt hch_pos]
    rw [hLHS_eq] at hcs
    have havgFN_le : avgFN ≤ 1 / 16 := by
      have hsq_bound : (μ₁ * avgFN) ^ 2 ≤ (1 / 4096) * (2 * μ₁) := by
        have h1 := mul_le_mul hFN1 hsq1_le
          (Finset.sum_nonneg fun G _ => mul_nonneg (bernoulliWeight_nonneg (le_of_lt hp1_pos) hp1_le1 G) (sq_nonneg _))
          (by norm_num)
        exact le_trans hcs h1
      have hμ1_pos : 0 < μ₁ := by linarith
      have hmul_mu : μ₁ * (μ₁ * avgFN ^ 2) ≤ μ₁ * (1 / 2048) := by nlinarith
      have hmu_avg2 : μ₁ * avgFN ^ 2 ≤ 1 / 2048 := le_of_mul_le_mul_left hmul_mu hμ1_pos
      have havg2 : avgFN ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith [sq_nonneg avgFN]
      nlinarith
    -- Step 3: Rewrite `avgFN = E_{G₁ ~ G(n, p₁)}[randomCliqueProb n k (C_{G₁} = false)]`.
    have havgFN_fubini : avgFN =
        erExpect n p₁ (fun G₁ =>
          randomCliqueProb n k (fun K => (restrictCircuitWithGraph G₁ C).eval (graphToAssign K) = false)) := by
      dsimp only [avgFN]
      unfold erExpect bernoulliExpect erProb bernoulliProb randomCliqueProb
      simp_rw [← mul_div_assoc, ← Finset.sum_div]
      congr 1
      simp_rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun G₁ _ => Finset.sum_congr rfl fun S _ => ?_
      rw [restrictCircuitWithGraph_eval]
      by_cases h : C.eval (graphToAssign (graphUnion G₁ (cliqueGraph S))) = false
      · simp [h]
      · simp [h]
    -- Step 4: Markov over `G₁ ~ G(n, p₁)` for `Good G₁ := (Pr_K[C_{G₁}(K) = true] ≥ 1 / 2)`.
    let Good (G₁ : UGraph n) : Prop :=
      (1 : ℝ) / 2 ≤ randomCliqueProb n k (fun K => (restrictCircuitWithGraph G₁ C).eval (graphToAssign K) = true)
    have hGood_prob : (7 : ℝ) / 8 ≤ erProb n p₁ Good := by
      have hbad_le : erProb n p₁ (fun G₁ => ¬ Good G₁) ≤ 2 * avgFN := by
        rw [havgFN_fubini]
        unfold erProb bernoulliProb erExpect bernoulliExpect
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun G₁ _ => ?_
        have hw := bernoulliWeight_nonneg (le_of_lt hp1_pos) hp1_le1 G₁
        have hcomp : randomCliqueProb n k (fun K => (restrictCircuitWithGraph G₁ C).eval (graphToAssign K) = true) +
            randomCliqueProb n k (fun K => (restrictCircuitWithGraph G₁ C).eval (graphToAssign K) = false) = 1 := by
          unfold randomCliqueProb
          rw [← add_div, ← Nat.cast_add, div_eq_one_iff_eq (ne_of_gt hch_pos)]
          refine Nat.cast_inj.mpr ?_
          rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib,
            ← card_kSubsets n k, Finset.card_eq_sum_ones]
          refine Finset.sum_congr rfl fun S _ => ?_
          dsimp only
          by_cases h : (restrictCircuitWithGraph G₁ C).eval (graphToAssign (cliqueGraph S)) = true
          · simp [h]
          · have hf : (restrictCircuitWithGraph G₁ C).eval (graphToAssign (cliqueGraph S)) = false :=
              Bool.eq_false_iff.mpr h
            simp [h, hf]
        by_cases hG : Good G₁
        · simp only [hG, not_true_eq_false, ↓reduceIte]
          have hpr0 : 0 ≤ randomCliqueProb n k
              (fun K => (restrictCircuitWithGraph G₁ C).eval (graphToAssign K) = false) :=
            div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          nlinarith
        · simp only [hG, not_false_eq_true, ↓reduceIte]
          dsimp only [Good] at hG
          nlinarith
      have hcompl := bernoulliProb_not p₁ Good
      unfold erProb at hbad_le ⊢
      linarith
    -- Step 5: Apply Theorem 1 (`rossman_monotone_kclique_dichotomy`) to `restrictCircuitWithGraph G₁ C`
    -- for every `Good G₁` at density `q`!
    have hGood_q : ∀ G₁ : UGraph n, Good G₁ →
        (15 : ℝ) / 16 ≤ erProb n q (fun G₂ => C.eval (graphToAssign (graphUnion G₁ G₂)) = true) := by
      intro G₁ hG₁
      have hres := rossman_monotone_kclique_dichotomy hk hn2k hcq_pos hq_pos hq_half
        (by norm_num : (0 : ℝ) < 1 / 2) hq_eq hn_thresh_half
        (restrictCircuitWithGraph G₁ C) (restrictCircuitWithGraph_wellFormed G₁ hWF)
        (by rw [restrictCircuitWithGraph_size]; exact hsize_half) hG₁
      have heval_eq : (fun G₂ => (restrictCircuitWithGraph G₁ C).eval (graphToAssign G₂) = true) =
          (fun G₂ => C.eval (graphToAssign (graphUnion G₁ G₂)) = true) := by
        funext G₂; rw [restrictCircuitWithGraph_eval]
      rw [heval_eq] at hres
      have hnk_le : (n : ℝ) ^ (-(k : ℝ)) ≤ 1 / 16 := by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        have h1 : (n : ℝ) ^ (-(k : ℝ)) ≤ (n : ℝ) ^ (-(2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
        have hn4R : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
        have h2 : (n : ℝ) ^ (-(2 : ℝ)) = ((n : ℝ) ^ 2)⁻¹ := by
          rw [show -(2 : ℝ) = -((2 : Nat) : ℝ) by norm_num, Real.rpow_neg (le_of_lt hn_pos),
            Real.rpow_natCast]
        rw [h2] at h1
        have h3 : ((n : ℝ) ^ 2)⁻¹ ≤ (16 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by nlinarith)
        linarith
      linarith
    -- Step 6: Combine via exact union coupling `erProb_union_indep` (`G₁ ∪ G₂ ~ G(n, p₂)`)!
    have hp2_Ctrue_lb : (105 : ℝ) / 128 ≤ erProb n p₂ (fun G => C.eval (graphToAssign G) = true) := by
      rw [← erProb_union_indep n p₁ q (fun G => C.eval (graphToAssign G) = true)]
      calc (105 : ℝ) / 128
          = ((7 : ℝ) / 8) * ((15 : ℝ) / 16) := by norm_num
        _ ≤ erProb n p₁ Good * ((15 : ℝ) / 16) :=
            mul_le_mul_of_nonneg_right hGood_prob (by norm_num)
        _ = ∑ G₁ : UGraph n, (if Good G₁ then bernoulliWeight p₁ G₁ else 0) * ((15 : ℝ) / 16) := by
            unfold erProb bernoulliProb; rw [Finset.sum_mul]
        _ ≤ ∑ G₁ : UGraph n, bernoulliWeight p₁ G₁ *
              erProb n q (fun G₂ => C.eval (graphToAssign (graphUnion G₁ G₂)) = true) := by
            refine Finset.sum_le_sum fun G₁ _ => ?_
            have hw := bernoulliWeight_nonneg (le_of_lt hp1_pos) hp1_le1 G₁
            by_cases hG₁ : Good G₁
            · simp only [hG₁, ↓reduceIte]
              exact mul_le_mul_of_nonneg_left (hGood_q G₁ hG₁) hw
            · simp only [hG₁, ↓reduceIte, zero_mul]
              exact mul_nonneg hw (bernoulliProb_nonneg (le_of_lt hq_pos) (by linarith) _)
    -- Step 7: Upper-bound `Pr_{p₂}[C = true] ≤ Pr_{p₂}[kClique = true] + Pr_{p₂}[C = true ∧ kClique = false] ≤ 5/8`.
    have hp2_Ctrue_ub : erProb n p₂ (fun G => C.eval (graphToAssign G) = true) ≤ 5 / 8 := by
      have hsub : ∀ G, C.eval (graphToAssign G) = true →
          kCliqueBool n k G = true ∨ (C.eval (graphToAssign G) = true ∧ kCliqueBool n k G = false) := by
        intro G hG
        cases hcl : kCliqueBool n k G
        · exact Or.inr ⟨hG, rfl⟩
        · exact Or.inl rfl
      have h1 := le_trans (bernoulliProb_mono (le_of_lt hp2_pos) hp2_le1 hsub)
        (bernoulliProb_or_le (le_of_lt hp2_pos) hp2_le1 _ _)
      have hcl2 := le_trans (erProb_kClique_le_expect n k (le_of_lt hp2_pos) hp2_le1) hμ2_ub
      unfold erProb at hcl2 hFP2 ⊢
      linarith
    linarith
  -- Deduce `n ^ (k / 4) < C.size` from `hstrong` and `hn_thresh`!
  have hnk4_le : (n : ℝ) ^ ((k : ℝ) / 4) ≤
      (1 / (4 * rossmanConst k cq)) * (n : ℝ) ^ ((k : ℝ) / 4 + 1 / 8) := by
    rw [Real.rpow_add hn_pos]
    have h1 : (1 : ℝ) ≤ (1 / (4 * rossmanConst k cq)) * (n : ℝ) ^ ((1 : ℝ) / 8) := by
      have hmul := mul_le_mul_of_nonneg_left hn_thresh
        (by positivity : 0 ≤ 1 / (4 * rossmanConst k cq))
      have hcancel : 1 / (4 * rossmanConst k cq) * (4 * rossmanConst k cq) = 1 := by
        field_simp [ne_of_gt hRCq_pos]
      rwa [hcancel] at hmul
    have hnk0 : 0 ≤ (n : ℝ) ^ ((k : ℝ) / 4) := Real.rpow_nonneg (le_of_lt hn_pos) _
    calc (n : ℝ) ^ ((k : ℝ) / 4)
        = (n : ℝ) ^ ((k : ℝ) / 4) * 1 := (mul_one _).symm
      _ ≤ (n : ℝ) ^ ((k : ℝ) / 4) * ((1 / (4 * rossmanConst k cq)) * (n : ℝ) ^ ((1 : ℝ) / 8)) :=
          mul_le_mul_of_nonneg_left h1 hnk0
      _ = 1 / (4 * rossmanConst k cq) * ((n : ℝ) ^ ((k : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 8)) := by ring
  exact ⟨hstrong, lt_of_le_of_lt hnk4_le hstrong⟩

/-! ## Section 3: Formula / `KW` / Monotone `AC⁰` Lower Bounds, `O(n^k)` Upper Bound, & Hierarchy -/

/-- Compile a `MonoFormula n` into a well-formed `MonotoneCircuit n` via `MonoBuilder`,
preserving exact semantics and satisfying `size < 2 ^ depth`. -/
def compileMonoFormulaBuilder {n : Nat} (b : MonoBuilder n) :
    (φ : MonoFormula n) →
    { p : MonoBuilder n × MonoWire n //
      p.2.valid p.1.gates.length = true ∧
      b.gates.length ≤ p.1.gates.length ∧
      p.1.gates.length + 1 ≤ b.gates.length + 2 ^ φ.depth ∧
      (∀ (w : MonoWire n), w.valid b.gates.length = true → ∀ z : Assignment n,
        w.eval z (evalMonoGates z p.1.gates []) = w.eval z (evalMonoGates z b.gates [])) ∧
      ∀ z : Assignment n, p.2.eval z (evalMonoGates z p.1.gates []) = φ.eval z }
  | .const c =>
      ⟨(b, .const c), rfl, le_refl _, by simp [MonoFormula.depth], fun _ _ _ => rfl, fun _ => rfl⟩
  | .var v =>
      ⟨(b, .var v), rfl, le_refl _, by simp [MonoFormula.depth], fun _ _ _ => rfl, fun _ => rfl⟩
  | .and l r =>
      let ⟨(b1, wL), hvL, hmono1, hsz1, hpres1, hevL⟩ := compileMonoFormulaBuilder b l
      let ⟨(b2, wR), hvR, hmono2, hsz2, hpres2, hevR⟩ := compileMonoFormulaBuilder b1 r
      let hvL2 : wL.valid b2.gates.length = true := MonoWire.valid_mono hmono2 hvL
      let hg : (MonoGate.and wL wR).valid b2.gates.length = true := by
        simp [MonoGate.valid, hvL2, hvR]
      let res := b2.emit (.and wL wR) hg
      let hspec := b2.emit_spec (.and wL wR) hg
      ⟨res, hspec.2.1, le_trans hmono1 (le_trans hmono2 (by
          have hlen3 : res.1.gates.length = b2.gates.length + 1 := hspec.1
          change b2.gates.length ≤ res.1.gates.length
          omega)),
        by
          have hdl : l.depth ≤ max l.depth r.depth := le_max_left _ _
          have hdr : r.depth ≤ max l.depth r.depth := le_max_right _ _
          have hp1 : 2 ^ l.depth ≤ 2 ^ max l.depth r.depth := Nat.pow_le_pow_right (by norm_num) hdl
          have hp2 : 2 ^ r.depth ≤ 2 ^ max l.depth r.depth := Nat.pow_le_pow_right (by norm_num) hdr
          have hlen3 : res.1.gates.length = b2.gates.length + 1 := hspec.1
          have hsz1' : b1.gates.length + 1 ≤ b.gates.length + 2 ^ l.depth := hsz1
          have hsz2' : b2.gates.length + 1 ≤ b1.gates.length + 2 ^ r.depth := hsz2
          simp only [MonoFormula.depth, pow_succ]
          omega,
        fun w hw z => by
          rw [hspec.2.2.1 z w (MonoWire.valid_mono (le_trans hmono1 hmono2) hw),
            hpres2 w (MonoWire.valid_mono hmono1 hw) z, hpres1 w hw z],
        fun z => by
          rw [hspec.2.2.2.2.1 z]
          simp only [MonoGate.eval, MonoFormula.eval]
          rw [hpres2 wL hvL z, hevL z, hevR z]⟩
  | .or l r =>
      let ⟨(b1, wL), hvL, hmono1, hsz1, hpres1, hevL⟩ := compileMonoFormulaBuilder b l
      let ⟨(b2, wR), hvR, hmono2, hsz2, hpres2, hevR⟩ := compileMonoFormulaBuilder b1 r
      let hvL2 : wL.valid b2.gates.length = true := MonoWire.valid_mono hmono2 hvL
      let hg : (MonoGate.or wL wR).valid b2.gates.length = true := by
        simp [MonoGate.valid, hvL2, hvR]
      let res := b2.emit (.or wL wR) hg
      let hspec := b2.emit_spec (.or wL wR) hg
      ⟨res, hspec.2.1, le_trans hmono1 (le_trans hmono2 (by
          have hlen3 : res.1.gates.length = b2.gates.length + 1 := hspec.1
          change b2.gates.length ≤ res.1.gates.length
          omega)),
        by
          have hdl : l.depth ≤ max l.depth r.depth := le_max_left _ _
          have hdr : r.depth ≤ max l.depth r.depth := le_max_right _ _
          have hp1 : 2 ^ l.depth ≤ 2 ^ max l.depth r.depth := Nat.pow_le_pow_right (by norm_num) hdl
          have hp2 : 2 ^ r.depth ≤ 2 ^ max l.depth r.depth := Nat.pow_le_pow_right (by norm_num) hdr
          have hlen3 : res.1.gates.length = b2.gates.length + 1 := hspec.1
          have hsz1' : b1.gates.length + 1 ≤ b.gates.length + 2 ^ l.depth := hsz1
          have hsz2' : b2.gates.length + 1 ≤ b1.gates.length + 2 ^ r.depth := hsz2
          simp only [MonoFormula.depth, pow_succ]
          omega,
        fun w hw z => by
          rw [hspec.2.2.1 z w (MonoWire.valid_mono (le_trans hmono1 hmono2) hw),
            hpres2 w (MonoWire.valid_mono hmono1 hw) z, hpres1 w hw z],
        fun z => by
          rw [hspec.2.2.2.2.1 z]
          simp only [MonoGate.eval, MonoFormula.eval]
          rw [hpres2 wL hvL z, hevL z, hevR z]⟩

/-- **Constant-`k` Monotone Formula Depth & Size Lower Bound:**
Any `MonoFormula (n * n)` separating an `ε`-fraction of uniform `k`-cliques from `G(n, p)`
satisfies `(n : ℝ) ^ (k / 4) < 2 ^ φ.depth` (hence depth `> (k / 4) * log₂ n`). -/
theorem rossman_monoFormula_depth_lb {n k : Nat} (hk : 4 ≤ k) (hn2k : 2 * k ≤ n)
    {c₀ p ε : ℝ} (hc₀ : 0 < c₀) (hp0 : 0 < p) (hp_half : p ≤ 1 / 2) (hε : 0 < ε)
    (hpeq : p = c₀ * (n : ℝ) ^ (-(2 : ℝ) / ((k : ℝ) - 1)))
    (hn_thresh : 2 * rossmanConst k c₀ / ε ≤ (n : ℝ) ^ ((1 : ℝ) / 8))
    (φ : MonoFormula (n * n))
    (haccept_cliques : ε ≤ randomCliqueProb n k (fun K => φ.eval (graphToAssign K) = true))
    (hreject_er : (n : ℝ) ^ (-(k : ℝ)) < erProb n p (fun G => φ.eval (graphToAssign G) = false)) :
    (n : ℝ) ^ ((k : ℝ) / 4) < ((2 : ℝ) ^ φ.depth) := by
  obtain ⟨⟨b, wOut⟩, hvOut, _, hsz, _, hev⟩ := compileMonoFormulaBuilder (MonoBuilder.empty (n * n)) φ
  let C : MonotoneCircuit (n * n) := b.toCircuit wOut
  have hWF : C.WellFormed := b.toCircuit_wellFormed wOut hvOut
  have hCeval : ∀ z : Assignment (n * n), C.eval z = φ.eval z := hev
  have hlb := rossman_monotone_kclique_size_lb hk hn2k hc₀ hp0 hp_half hε hpeq hn_thresh C hWF
    (by simpa [hCeval] using haccept_cliques) (by simpa [hCeval] using hreject_er)
  have hsz_le : C.size ≤ 2 ^ φ.depth := by
    simp only [C, MonoBuilder.toCircuit, MonotoneCircuit.size]
    simp only [MonoBuilder.empty, List.length_nil, Nat.zero_add] at hsz
    omega
  have hszR : (C.size : ℝ) ≤ (2 : ℝ) ^ φ.depth := by exact_mod_cast hsz_le
  exact lt_of_lt_of_le hlb.2 hszR

/-- **Constant-`k` Monotone Karchmer–Wigderson Game Depth Lower Bound:**
Via the exact monotone Karchmer–Wigderson equivalence (`kw_monotone_depth_iff`), any monotone
`KWProtocol (n * n)` solving any Boolean function `f` that separates an `ε`-fraction of uniform
`k`-cliques from `G(n, p)` satisfies `(n : ℝ) ^ (k / 4) < 2 ^ π.depth` (depth `> (k / 4) log₂ n`). -/
theorem rossman_kw_depth_lb {n k : Nat} (hk : 4 ≤ k) (hn2k : 2 * k ≤ n)
    {c₀ p ε : ℝ} (hc₀ : 0 < c₀) (hp0 : 0 < p) (hp_half : p ≤ 1 / 2) (hε : 0 < ε)
    (hpeq : p = c₀ * (n : ℝ) ^ (-(2 : ℝ) / ((k : ℝ) - 1)))
    (hn_thresh : 2 * rossmanConst k c₀ / ε ≤ (n : ℝ) ^ ((1 : ℝ) / 8))
    (f : Assignment (n * n) → Bool) (π : KWProtocol (n * n)) (hsolves : π.SolvesMonoKW f)
    (haccept_cliques : ε ≤ randomCliqueProb n k (fun K => f (graphToAssign K) = true))
    (hreject_er : (n : ℝ) ^ (-(k : ℝ)) < erProb n p (fun G => f (graphToAssign G) = false)) :
    (n : ℝ) ^ ((k : ℝ) / 4) < ((2 : ℝ) ^ π.depth) := by
  have hn2 : 0 < n * n := Nat.mul_pos (by omega) (by omega)
  obtain ⟨φ, hφ_dep, hφ_eval⟩ := (kw_monotone_depth_iff hn2 f π.depth).mp ⟨π, le_refl _, hsolves⟩
  have hlb := rossman_monoFormula_depth_lb hk hn2k hc₀ hp0 hp_half hε hpeq hn_thresh φ
    (by simpa [hφ_eval] using haccept_cliques) (by simpa [hφ_eval] using hreject_er)
  have hpow : ((2 : ℝ) ^ φ.depth) ≤ (2 : ℝ) ^ π.depth :=
    pow_le_pow_right₀ (by norm_num) hφ_dep
  exact lt_of_lt_of_le hlb hpow

/-- Unbounded-fan-in monotone gate (`AND` or `OR` over an arbitrary list of wires). -/
inductive MonoAC0Gate (n : Nat) where
  | and (inputs : List (MonoWire n))
  | or (inputs : List (MonoWire n))
  deriving DecidableEq, Repr

/-- Unbounded-fan-in monotone circuit (`Monotone AC⁰` / arbitrary-fan-in monotone DAG). -/
structure MonoAC0Circuit (n : Nat) where
  gates : List (MonoAC0Gate n)
  output : MonoWire n
  deriving DecidableEq, Repr

/-- Number of input wires entering a `MonoAC0Gate`. -/
def MonoAC0Gate.fanIn {n : Nat} : MonoAC0Gate n → Nat
  | .and ws => ws.length
  | .or ws => ws.length

/-- Total wire count of a `MonoAC0Circuit` (sum of fan-ins across all gates). -/
def MonoAC0Circuit.wireCount {n : Nat} (C : MonoAC0Circuit n) : Nat :=
  (C.gates.map MonoAC0Gate.fanIn).sum

/-- Evaluate a `MonoAC0Gate` given assignment `z` and previously evaluated gate outputs `vals`. -/
def MonoAC0Gate.eval {n : Nat} (z : Assignment n) (vals : List Bool) : MonoAC0Gate n → Bool
  | .and ws => ws.all fun w => w.eval z vals
  | .or ws => ws.any fun w => w.eval z vals

/-- Sequentially evaluate a list of `MonoAC0Gate`s. -/
def evalMonoAC0Gates {n : Nat} (z : Assignment n) (gs : List (MonoAC0Gate n))
    (acc : List Bool) : List Bool :=
  gs.foldl (fun vals g => vals ++ [g.eval z vals]) acc

/-- Evaluate a `MonoAC0Circuit n` on assignment `z`. -/
def MonoAC0Circuit.eval {n : Nat} (C : MonoAC0Circuit n) (z : Assignment n) : Bool :=
  C.output.eval z (evalMonoAC0Gates z C.gates [])

/-- Validity check for a `MonoAC0Gate` relative to gate-index bound `bound`. -/
def MonoAC0Gate.valid {n : Nat} (bound : Nat) : MonoAC0Gate n → Bool
  | .and ws => ws.all fun w => w.valid bound
  | .or ws => ws.all fun w => w.valid bound

/-- Well-formedness of an unbounded-fan-in `MonoAC0Circuit`. -/
def MonoAC0Circuit.WellFormed {n : Nat} (C : MonoAC0Circuit n) : Prop :=
  C.output.valid C.gates.length = true ∧
    ∀ (i : Nat) (hi : i < C.gates.length), C.gates[i].valid i = true

/-- Remap a `MonoWire` through a table `wireMap` mapping original gate indices to compiled wires. -/
def remapWire {n : Nat} (wireMap : List (MonoWire n)) : MonoWire n → MonoWire n
  | .const b => .const b
  | .var v => .var v
  | .gate idx => wireMap.getD idx (.const false)

/-- Compile a prefix of `MonoAC0Gate`s into fan-in-2 gates inside `MonoBuilder`, preserving exact
semantics and adding at most `fanIn` fan-in-2 gates per unbounded-fan-in gate. -/
def compileMonoAC0Prefix {n : Nat} :
    (gs : List (MonoAC0Gate n)) →
    (∀ (i : Nat) (hi : i < gs.length), gs[i].valid i = true) →
    { r : MonoBuilder n × List (MonoWire n) //
      r.2.length = gs.length ∧
      r.1.gates.length ≤ (gs.map MonoAC0Gate.fanIn).sum ∧
      (∀ w ∈ r.2, w.valid r.1.gates.length = true) ∧
      ∀ (z : Assignment n) (i : Nat), i < gs.length →
        (r.2.getD i (.const false)).eval z (evalMonoGates z r.1.gates []) =
          (evalMonoAC0Gates z gs []).getD i false } := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil =>
      intro _
      exact ⟨(MonoBuilder.empty n, []),
        ⟨rfl, Nat.zero_le _, (fun _ h => nomatch h),
         fun _ _ hi => False.elim (Nat.not_lt_zero _ hi)⟩⟩
  | append_singleton gs g ih =>
      intro hwf
      have hwf_pref : ∀ (i : Nat) (hi : i < gs.length), gs[i].valid i = true := by
        intro i hi
        have hi' : i < (gs ++ [g]).length := by rw [List.length_append, List.length_singleton]; omega
        have h := hwf i hi'
        rwa [List.getElem_append_left hi] at h
      have hg_wf : g.valid gs.length = true := by
        have hi' : gs.length < (gs ++ [g]).length := by
          rw [List.length_append, List.length_singleton]; omega
        have h := hwf gs.length hi'
        simpa [List.getElem_append_right (le_refl gs.length)] using h
      obtain ⟨⟨b, wmap⟩, hlen, hsz, hwval, heval⟩ := ih hwf_pref
      dsimp only at hlen hsz hwval heval
      have hremap_val : ∀ w : MonoWire n, w.valid gs.length = true →
          (remapWire wmap w).valid b.gates.length = true := by
        intro w hw
        cases w with
        | const _ => rfl
        | var _ => rfl
        | gate idx =>
            have hidx : idx < wmap.length := by rw [hlen]; exact of_decide_eq_true hw
            unfold remapWire
            have hmem : wmap.getD idx (.const false) ∈ wmap := by
              simp only [List.getD, List.getElem?_eq_getElem hidx, Option.getD_some]
              exact List.getElem_mem hidx
            exact hwval _ hmem
      have hremap_eval : ∀ (z : Assignment n) (w : MonoWire n), w.valid gs.length = true →
          (remapWire wmap w).eval z (evalMonoGates z b.gates []) =
            w.eval z (evalMonoAC0Gates z gs []) := by
        intro z w hw
        cases w with
        | const _ => rfl
        | var _ => rfl
        | gate idx =>
            have hidx : idx < gs.length := of_decide_eq_true hw
            exact heval z idx hidx
      have hAC0_len : ∀ z : Assignment n, (evalMonoAC0Gates z gs []).length = gs.length := by
        intro z
        have haux : ∀ (l : List (MonoAC0Gate n)) (acc : List Bool),
            (evalMonoAC0Gates z l acc).length = acc.length + l.length := by
          intro l
          induction l with
          | nil => intro acc; simp [evalMonoAC0Gates]
          | cons x xs ihx =>
              intro acc
              simp only [evalMonoAC0Gates, List.foldl_cons] at ihx ⊢
              rw [ihx, List.length_append, List.length_singleton, List.length_cons]; omega
        simpa using haux gs []
      have hAC0_step : ∀ z : Assignment n,
          evalMonoAC0Gates z (gs ++ [g]) [] =
            evalMonoAC0Gates z gs [] ++ [g.eval z (evalMonoAC0Gates z gs [])] := by
        intro z
        simp [evalMonoAC0Gates, List.foldl_append]
      cases g with
      | and ws =>
          have hws_val : ∀ w ∈ ws.map (remapWire wmap), w.valid b.gates.length = true := by
            intro w hw
            obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw
            simp only [MonoAC0Gate.valid, List.all_eq_true] at hg_wf
            exact hremap_val w₀ (hg_wf w₀ hw₀)
          obtain ⟨⟨b', wNew⟩, hvNew, hmono, hsz', hpres, hevNew, _⟩ :=
            b.balancedAnd (ws.map (remapWire wmap)) hws_val
          dsimp only at hvNew hmono hsz' hpres hevNew
          refine ⟨(b', wmap ++ [wNew]), ?_, ?_, ?_, ?_⟩
          · simp [hlen]
          · simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
              MonoAC0Gate.fanIn, List.length_map] at hsz' ⊢
            omega
          · intro w hw
            rw [List.mem_append, List.mem_singleton] at hw
            rcases hw with hprev | rfl
            · exact MonoWire.valid_mono hmono (hwval w hprev)
            · exact hvNew
          · intro z i hi
            rw [List.length_append, List.length_singleton] at hi
            rw [hAC0_step z]
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · have hiw : i < wmap.length := by omega
              have hgetL : (wmap ++ [wNew]).getD i (.const false) = wmap.getD i (.const false) := by
                simp [List.getD, List.getElem?_append_left hiw]
              have hgetR : (evalMonoAC0Gates z gs [] ++
                  [(MonoAC0Gate.and ws).eval z (evalMonoAC0Gates z gs [])]).getD i false =
                  (evalMonoAC0Gates z gs []).getD i false := by
                simp [List.getD, List.getElem?_append_left (by rw [hAC0_len z]; exact hlt)]
              rw [hgetL, hgetR]
              have hmem : wmap.getD i (.const false) ∈ wmap := by
                simp only [List.getD, List.getElem?_eq_getElem hiw, Option.getD_some]
                exact List.getElem_mem hiw
              rw [(hpres _ (hwval _ hmem)).1 z]
              exact heval z i hlt
            · have hgetL : (wmap ++ [wNew]).getD gs.length (.const false) = wNew := by
                simp [List.getD, List.getElem?_append_right (by omega : wmap.length ≤ gs.length), hlen]
              have hgetR : (evalMonoAC0Gates z gs [] ++
                  [(MonoAC0Gate.and ws).eval z (evalMonoAC0Gates z gs [])]).getD gs.length false =
                  (MonoAC0Gate.and ws).eval z (evalMonoAC0Gates z gs []) := by
                simp [List.getD, List.getElem?_append_right (by rw [hAC0_len z]), hAC0_len z]
              rw [hgetL, hgetR, hevNew z]
              simp only [List.all_map, MonoAC0Gate.eval]
              simp only [MonoAC0Gate.valid, List.all_eq_true] at hg_wf
              have hall_eq : ∀ (l : List (MonoWire n)),
                  (∀ w ∈ l, w.valid gs.length = true) →
                  (l.all fun w => (remapWire wmap w).eval z (evalMonoGates z b.gates [])) =
                  (l.all fun w => w.eval z (evalMonoAC0Gates z gs [])) := by
                intro l hl
                induction l with
                | nil => rfl
                | cons x xs ihx =>
                    simp only [List.all_cons]
                    rw [hremap_eval z x (hl x (List.mem_cons_self)),
                      ihx (fun w hw => hl w (List.mem_cons_of_mem x hw))]
              exact hall_eq ws hg_wf
      | or ws =>
          have hws_val : ∀ w ∈ ws.map (remapWire wmap), w.valid b.gates.length = true := by
            intro w hw
            obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw
            simp only [MonoAC0Gate.valid, List.all_eq_true] at hg_wf
            exact hremap_val w₀ (hg_wf w₀ hw₀)
          obtain ⟨⟨b', wNew⟩, hvNew, hmono, hsz', hpres, hevNew, _⟩ :=
            b.balancedOr (ws.map (remapWire wmap)) hws_val
          dsimp only at hvNew hmono hsz' hpres hevNew
          refine ⟨(b', wmap ++ [wNew]), ?_, ?_, ?_, ?_⟩
          · simp [hlen]
          · simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
              MonoAC0Gate.fanIn, List.length_map] at hsz' ⊢
            omega
          · intro w hw
            rw [List.mem_append, List.mem_singleton] at hw
            rcases hw with hprev | rfl
            · exact MonoWire.valid_mono hmono (hwval w hprev)
            · exact hvNew
          · intro z i hi
            rw [List.length_append, List.length_singleton] at hi
            rw [hAC0_step z]
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · have hiw : i < wmap.length := by omega
              have hgetL : (wmap ++ [wNew]).getD i (.const false) = wmap.getD i (.const false) := by
                simp [List.getD, List.getElem?_append_left hiw]
              have hgetR : (evalMonoAC0Gates z gs [] ++
                  [(MonoAC0Gate.or ws).eval z (evalMonoAC0Gates z gs [])]).getD i false =
                  (evalMonoAC0Gates z gs []).getD i false := by
                simp [List.getD, List.getElem?_append_left (by rw [hAC0_len z]; exact hlt)]
              rw [hgetL, hgetR]
              have hmem : wmap.getD i (.const false) ∈ wmap := by
                simp only [List.getD, List.getElem?_eq_getElem hiw, Option.getD_some]
                exact List.getElem_mem hiw
              rw [(hpres _ (hwval _ hmem)).1 z]
              exact heval z i hlt
            · have hgetL : (wmap ++ [wNew]).getD gs.length (.const false) = wNew := by
                simp [List.getD, List.getElem?_append_right (by omega : wmap.length ≤ gs.length), hlen]
              have hgetR : (evalMonoAC0Gates z gs [] ++
                  [(MonoAC0Gate.or ws).eval z (evalMonoAC0Gates z gs [])]).getD gs.length false =
                  (MonoAC0Gate.or ws).eval z (evalMonoAC0Gates z gs []) := by
                simp [List.getD, List.getElem?_append_right (by rw [hAC0_len z]), hAC0_len z]
              rw [hgetL, hgetR, hevNew z]
              simp only [List.any_map, MonoAC0Gate.eval]
              simp only [MonoAC0Gate.valid, List.all_eq_true] at hg_wf
              have hany_eq : ∀ (l : List (MonoWire n)),
                  (∀ w ∈ l, w.valid gs.length = true) →
                  (l.any fun w => (remapWire wmap w).eval z (evalMonoGates z b.gates [])) =
                  (l.any fun w => w.eval z (evalMonoAC0Gates z gs [])) := by
                intro l hl
                induction l with
                | nil => rfl
                | cons x xs ihx =>
                    simp only [List.any_cons]
                    rw [hremap_eval z x (hl x (List.mem_cons_self)),
                      ihx (fun w hw => hl w (List.mem_cons_of_mem x hw))]
              exact hany_eq ws hg_wf

/-- **Constant-`k` Unbounded-Fan-In Monotone `AC⁰` Wire Lower Bound:**
Every well-formed unbounded-fan-in monotone circuit `C : MonoAC0Circuit (n * n)` separating an
`ε`-fraction of uniform `k`-cliques from `G(n, p)` requires strictly more than `n ^ (k / 4)` wires
(and `Ω(n^{k/4 + 1/8})` wires). -/
theorem rossman_monoAC0_wire_lb {n k : Nat} (hk : 4 ≤ k) (hn2k : 2 * k ≤ n)
    {c₀ p ε : ℝ} (hc₀ : 0 < c₀) (hp0 : 0 < p) (hp_half : p ≤ 1 / 2) (hε : 0 < ε)
    (hpeq : p = c₀ * (n : ℝ) ^ (-(2 : ℝ) / ((k : ℝ) - 1)))
    (hn_thresh : 2 * rossmanConst k c₀ / ε ≤ (n : ℝ) ^ ((1 : ℝ) / 8))
    (C : MonoAC0Circuit (n * n)) (hWF : C.WellFormed)
    (haccept_cliques : ε ≤ randomCliqueProb n k (fun K => C.eval (graphToAssign K) = true))
    (hreject_er : (n : ℝ) ^ (-(k : ℝ)) < erProb n p (fun G => C.eval (graphToAssign G) = false)) :
    (ε / (2 * rossmanConst k c₀)) * (n : ℝ) ^ ((k : ℝ) / 4 + 1 / 8) < (C.wireCount : ℝ) ∧
    (n : ℝ) ^ ((k : ℝ) / 4) < (C.wireCount : ℝ) := by
  obtain ⟨⟨b, wmap⟩, hlen, hsz, hwval, heval⟩ := compileMonoAC0Prefix C.gates hWF.2
  dsimp only at hlen hsz hwval heval
  let wOut := remapWire wmap C.output
  have hvOut : wOut.valid b.gates.length = true := by
    cases hco : C.output with
    | const _ => simp only [wOut, hco, remapWire]; rfl
    | var _ => simp only [wOut, hco, remapWire]; rfl
    | gate idx =>
        have hidx : idx < wmap.length := by
          rw [hlen]; have h := hWF.1; rw [hco] at h; exact of_decide_eq_true h
        simp only [wOut, hco, remapWire]
        have hmem : wmap.getD idx (.const false) ∈ wmap := by
          simp only [List.getD, List.getElem?_eq_getElem hidx, Option.getD_some]
          exact List.getElem_mem hidx
        exact hwval _ hmem
  let C2 : MonotoneCircuit (n * n) := b.toCircuit wOut
  have hWF2 : C2.WellFormed := b.toCircuit_wellFormed wOut hvOut
  have hCeval : ∀ z : Assignment (n * n), C2.eval z = C.eval z := by
    intro z
    simp only [C2, MonoBuilder.toCircuit, MonotoneCircuit.eval, MonoAC0Circuit.eval, wOut]
    cases hco : C.output with
    | const _ => rfl
    | var _ => rfl
    | gate idx =>
        have hidx : idx < C.gates.length := by
          have h := hWF.1; rw [hco] at h; exact of_decide_eq_true h
        exact heval z idx hidx
  have hlb := rossman_monotone_kclique_size_lb hk hn2k hc₀ hp0 hp_half hε hpeq hn_thresh C2 hWF2
    (by simpa [hCeval] using haccept_cliques) (by simpa [hCeval] using hreject_er)
  have hszR : (C2.size : ℝ) ≤ (C.wireCount : ℝ) := by
    simp only [C2, MonoBuilder.toCircuit, MonotoneCircuit.size, MonoAC0Circuit.wireCount]
    exact_mod_cast hsz
  exact ⟨lt_of_lt_of_le hlb.1 hszR, lt_of_lt_of_le hlb.2 hszR⟩

/-- **Explicit Brute-Force `O(n^k)` Monotone Circuit Upper Bound for `k`-Clique (in `mNC^1 ⊆ mP`):**
Constructs a well-formed `MonotoneCircuit (n * n)` computing `kCliqueBool n k` EXACTLY on every
undirected graph `G : UGraph n`, with:
- gate count `≤ (k.choose 2 + 1) * n.choose k` (and `≤ n ^ k` for all `k ≥ 2`, `n ≥ k`!),
- DAG depth `≤ (Nat.log 2 (k.choose 2 + 1) + 1) + (Nat.log 2 (n.choose k + 1) + 1)` (`O(k log n)`). -/
theorem bruteForceKCliqueCircuit_exists (n k : Nat) :
    ∃ C : MonotoneCircuit (n * n),
      C.WellFormed ∧
      (∀ G : UGraph n, C.eval (graphToAssign G) = kCliqueBool n k G) ∧
      C.size ≤ (k.choose 2 + 1) * n.choose k ∧
      circuitDepth C ≤ (Nat.log 2 (k.choose 2 + 1) + 1) + (Nat.log 2 (n.choose k + 1) + 1) := by
  classical
  let Ss : List (Finset (Fin n)) := (kSubsets n k).toList
  have hSs_len : Ss.length = n.choose k := by
    simp [Ss, Finset.length_toList, card_kSubsets]
  -- Build a list of `k`-clique indicator wires (one balanced `AND` tree per `S ∈ Ss`).
  have hbuild : ∀ (L : List (Finset (Fin n))), (∀ S ∈ L, S.card = k) →
      ∃ (b : MonoBuilder (n * n)) (ws : List (MonoWire (n * n))),
        ws.length = L.length ∧
        b.gates.length ≤ L.length * k.choose 2 ∧
        (∀ w ∈ ws, w.valid b.gates.length = true) ∧
        (∀ w ∈ ws, wireDepth (evalMonoGateDepths b.gates []) w ≤ Nat.log 2 (k.choose 2 + 1) + 1) ∧
        (∀ G : UGraph n,
          (ws.any fun w => w.eval (graphToAssign G) (evalMonoGates (graphToAssign G) b.gates [])) =
          decide (∃ S ∈ L, containsEdges (cliqueEdges S) G)) := by
    intro L
    induction L with
    | nil =>
        intro _
        refine ⟨MonoBuilder.empty (n * n), [], rfl, Nat.zero_le _, ?_, ?_, fun _ => by simp⟩
        · intro _ h; exact nomatch h
        · intro _ h; exact nomatch h
    | cons S rest ih =>
        intro hcards
        have hScard : S.card = k := hcards S (List.mem_cons_self)
        obtain ⟨b, ws, hlen, hsz, hval, hdep, hev⟩ :=
          ih (fun T hT => hcards T (List.mem_cons_of_mem S hT))
        let edgeWires : List (MonoWire (n * n)) :=
          (cliqueEdges S).toList.map fun e => MonoWire.var (edgeVar n e.val.1 e.val.2)
        have hEW_len : edgeWires.length = k.choose 2 := by
          simp [edgeWires, Finset.length_toList, card_cliqueEdges, hScard]
        have hEW_val : ∀ w ∈ edgeWires, w.valid b.gates.length = true := by
          intro w hw; obtain ⟨e, _, rfl⟩ := List.mem_map.mp hw; rfl
        have hEW_dep : ∀ w ∈ edgeWires, wireDepth (evalMonoGateDepths b.gates []) w ≤ 0 := by
          intro w hw; obtain ⟨e, _, rfl⟩ := List.mem_map.mp hw; exact Nat.zero_le _
        obtain ⟨⟨b', wS⟩, hvS, hmono, hsz', hpres, hevS, hdepS⟩ := b.balancedAnd edgeWires hEW_val
        dsimp only at hvS hmono hsz' hpres hevS hdepS
        refine ⟨b', wS :: ws, by simp [hlen], ?_, ?_, ?_, ?_⟩
        · simp only [List.length_cons, Nat.succ_mul]
          rw [hEW_len] at hsz'; omega
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | hmem
          · exact hvS
          · exact MonoWire.valid_mono hmono (hval w hmem)
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | hmem
          · have hd := hdepS 0 hEW_dep
            rw [hEW_len, Nat.zero_add] at hd; exact hd
          · rw [(hpres w (hval w hmem)).2]; exact hdep w hmem
        · intro G
          simp only [List.any_cons]
          have hwS_eval : wS.eval (graphToAssign G) (evalMonoGates (graphToAssign G) b'.gates []) =
              decide (containsEdges (cliqueEdges S) G) := by
            rw [hevS (graphToAssign G)]
            cases hdec : decide (containsEdges (cliqueEdges S) G)
            · rw [decide_eq_false_iff_not] at hdec
              by_contra hne
              have hall : edgeWires.all
                  (fun w => w.eval (graphToAssign G)
                    (evalMonoGates (graphToAssign G) b.gates [])) = true :=
                Bool.eq_true_of_not_eq_false hne
              rw [List.all_eq_true] at hall
              apply hdec
              intro e he
              have heL : e ∈ (cliqueEdges S).toList := Finset.mem_toList.mpr he
              have hmem : MonoWire.var (edgeVar n e.val.1 e.val.2) ∈ edgeWires :=
                List.mem_map.mpr ⟨e, heL, rfl⟩
              have htr := hall _ hmem
              simp only [MonoWire.eval] at htr
              rw [graphToAssign_edgeVar G (ne_of_lt e.property), mkUndirEdge_endpoints] at htr
              exact htr
            · rw [decide_eq_true_eq] at hdec
              rw [List.all_eq_true]
              intro w hw
              obtain ⟨e, heL, rfl⟩ := List.mem_map.mp hw
              simp only [MonoWire.eval]
              rw [graphToAssign_edgeVar G (ne_of_lt e.property), mkUndirEdge_endpoints]
              exact hdec e (Finset.mem_toList.mp heL)
          have hws_pres : (ws.any fun w => w.eval (graphToAssign G) (evalMonoGates (graphToAssign G) b'.gates [])) =
              (ws.any fun w => w.eval (graphToAssign G) (evalMonoGates (graphToAssign G) b.gates [])) := by
            have haux : ∀ l : List (MonoWire (n * n)), (∀ w ∈ l, w.valid b.gates.length = true) →
                (l.any fun w => w.eval (graphToAssign G) (evalMonoGates (graphToAssign G) b'.gates [])) =
                (l.any fun w => w.eval (graphToAssign G) (evalMonoGates (graphToAssign G) b.gates [])) := by
              intro l hl
              induction l with
              | nil => rfl
              | cons x xs ihx =>
                  simp only [List.any_cons]
                  rw [(hpres x (hl x List.mem_cons_self)).1 (graphToAssign G),
                    ihx (fun w hw => hl w (List.mem_cons_of_mem x hw))]
            exact haux ws hval
          rw [hwS_eval, hws_pres, hev G]
          by_cases h1 : containsEdges (cliqueEdges S) G <;>
          by_cases h2 : ∃ T ∈ rest, containsEdges (cliqueEdges T) G <;>
          simp [h1, h2]
  obtain ⟨b, ws, hlen, hsz, hval, hdep, hev⟩ :=
    hbuild Ss (fun S hS => (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hS)).2)
  obtain ⟨⟨bOut, wOut⟩, hvOut, _, hszOut, _, hevOut, hdepOut⟩ := b.balancedOr ws hval
  dsimp only at hvOut hszOut hevOut hdepOut
  refine ⟨bOut.toCircuit wOut, bOut.toCircuit_wellFormed wOut hvOut, ?_, ?_, ?_⟩
  · intro G
    simp only [MonoBuilder.toCircuit, MonotoneCircuit.eval]
    rw [hevOut (graphToAssign G), hev G]
    unfold kCliqueBool
    apply decide_eq_decide.mpr
    constructor
    · rintro ⟨S, hSSs, hcl⟩
      have hSk := Finset.mem_powersetCard.mp (Finset.mem_toList.mp hSSs)
      exact ⟨S, hSk.2, hcl⟩
    · rintro ⟨S, hScard, hcl⟩
      exact ⟨S, Finset.mem_toList.mpr (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩), hcl⟩
  · simp only [MonoBuilder.toCircuit, MonotoneCircuit.size]
    rw [hlen] at hszOut
    rw [hSs_len] at hszOut hsz
    have : n.choose k * k.choose 2 + n.choose k = (k.choose 2 + 1) * n.choose k := by ring
    omega
  · simp only [MonoBuilder.toCircuit, circuitDepth]
    have hd := hdepOut (Nat.log 2 (k.choose 2 + 1) + 1) hdep
    rwa [hlen, hSs_len] at hd

/-- For `k ≥ 2` and `n ≥ k`, the brute-force `k`-clique circuit size `(C(k,2) + 1) * C(n, k)`
is bounded above by `n ^ k` (for `k ≥ 3`: `(C(k,2) + 1) ≤ k!` directly; for `k = 2`: `(1 + 1) * C(n, 2) ≤ n^2`). -/
theorem bruteForceKClique_size_le_pow {n k : Nat} (hk : 2 ≤ k) :
    (k.choose 2 + 1) * n.choose k ≤ n ^ k := by
  have hle_fac : ∀ m : Nat, 2 ≤ m → m.choose 2 + 1 ≤ m.factorial := by
    intro m hm
    induction m with
    | zero => omega
    | succ r ih =>
        rcases Nat.lt_or_ge r 2 with hrlt | hr2
        · have hr1 : r = 1 := by omega
          subst hr1; decide
        · have ihr := ih hr2
          have hstep : (r + 1).choose 2 + 1 ≤ (r + 1) * (r.choose 2 + 1) := by
            rw [Nat.choose_succ_succ, Nat.choose_one_right]
            have h1 : r.choose 2 ≥ 1 := by
              rw [Nat.choose_two_right]
              have : 2 * 1 ≤ r * (r - 1) := Nat.mul_le_mul hr2 (by omega)
              omega
            nlinarith
          calc (r + 1).choose 2 + 1
              ≤ (r + 1) * (r.choose 2 + 1) := hstep
            _ ≤ (r + 1) * r.factorial := Nat.mul_le_mul_left _ ihr
            _ = (r + 1).factorial := (Nat.factorial_succ r).symm
  have hdesc : n.choose k * k.factorial ≤ n ^ k := by
    rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow n k
  calc (k.choose 2 + 1) * n.choose k
      ≤ k.factorial * n.choose k := Nat.mul_le_mul_right _ (hle_fac k hk)
    _ = n.choose k * k.factorial := Nat.mul_comm _ _
    _ ≤ n ^ k := hdesc

/-- **Unconditional Fixed-`k` Monotone Circuit Size Hierarchy (`k₁`-Clique vs. `k₂`-Clique):**
For every `k₁ ≥ 2` and `k₂ ≥ 4 * k₁ + 1` (so `k₂ / 4 > k₁`), for all sufficiently large `n`:
1. `k₁`-Clique is computed EXACTLY on all undirected graphs by a well-formed `MonotoneCircuit (n * n)`
   of size `≤ n ^ k₁` and depth `O(k₁ log n)` (in `mNC^1 ⊆ mP`),
2. EVERY well-formed `MonotoneCircuit (n * n)` deciding `k₂`-Clique even on average over the
   Rossman threshold pair `(p₁, p₂)` (with `Pr_{p₁}[k₂-Clique] ≥ 1/16`, `Pr_{p₂}[¬k₂-Clique] ≥ 1/2`)
   MUST have size strictly exceeding `n ^ (k₂ / 4) > n ^ k₁`! -/
theorem fixed_k_monotone_clique_hierarchy {n k₁ k₂ : Nat} (hk₁ : 2 ≤ k₁) (hgap_k : 4 * k₁ + 1 ≤ k₂)
    (hn_sq : 2 * k₂ * k₂ ≤ n)
    (hp_th_half : thresholdConst k₂ * (n : ℝ) ^ (-(2 : ℝ) / ((k₂ : ℝ) - 1)) ≤ 1 / 2)
    (hn_second : (k₂ : ℝ) ^ (2 * k₂ + 1) *
      (max 1 ((1 - 1 / (k₂ : ℝ) ^ 2) * thresholdConst k₂)⁻¹) ^ (k₂.choose 2) ≤ (n : ℝ))
    (hn_thresh : 4 * rossmanConst k₂ (thresholdConst k₂ / (k₂ : ℝ) ^ 2) ≤ (n : ℝ) ^ ((1 : ℝ) / 8)) :
    (∃ C₁ : MonotoneCircuit (n * n),
      C₁.WellFormed ∧
      (∀ G : UGraph n, C₁.eval (graphToAssign G) = kCliqueBool n k₁ G) ∧
      C₁.size ≤ n ^ k₁ ∧
      circuitDepth C₁ ≤ (Nat.log 2 (k₁.choose 2 + 1) + 1) + (Nat.log 2 (n.choose k₁ + 1) + 1)) ∧
    (let p_th := thresholdConst k₂ * (n : ℝ) ^ (-(2 : ℝ) / ((k₂ : ℝ) - 1))
     let p₁ := (1 - 1 / (k₂ : ℝ) ^ 2) * p_th
     let q := (1 / (k₂ : ℝ) ^ 2) * p_th
     let p₂ := p₁ + q - p₁ * q
     ∀ C₂ : MonotoneCircuit (n * n), C₂.WellFormed →
       erProb n p₁ (fun G => C₂.eval (graphToAssign G) = false ∧ kCliqueBool n k₂ G = true) ≤ 1 / 4096 →
       erProb n p₂ (fun G => C₂.eval (graphToAssign G) = true ∧ kCliqueBool n k₂ G = false) ≤ 1 / 8 →
       n ^ k₁ < C₂.size) := by
  have hk₂ : 4 ≤ k₂ := by omega
  obtain ⟨C₁, hWF₁, hev₁, hsz₁, hdep₁⟩ := bruteForceKCliqueCircuit_exists n k₁
  have hsz₁_pow : C₁.size ≤ n ^ k₁ := le_trans hsz₁ (bruteForceKClique_size_le_pow hk₁)
  obtain ⟨_, _, hlb₂⟩ :=
    rossman_two_threshold_average_case_lb hk₂ hn_sq hp_th_half hn_second hn_thresh
  refine ⟨⟨C₁, hWF₁, hev₁, hsz₁_pow, hdep₁⟩, ?_⟩
  intro p_th p₁ q p₂ C₂ hWF₂ hFN₁ hFP₂
  have hlt := (hlb₂ C₂ hWF₂ hFN₁ hFP₂).2
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by nlinarith : 1 ≤ n)
  have hnk₁_le : (n : ℝ) ^ (k₁ : ℝ) ≤ (n : ℝ) ^ ((k₂ : ℝ) / 4) := by
    refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
    have hgapR : 4 * (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hgap_k
    linarith
  have hltR : ((n ^ k₁ : Nat) : ℝ) < (C₂.size : ℝ) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast]
    exact lt_of_le_of_lt hnk₁_le hlt
  exact Nat.cast_lt.mp hltR

/-- **Transparent Comparison: Rossman (2014) Constant-`k` Average-Case vs. Alon–Boppana Growing-`k`
Worst-Case & Constant-Depth `AC⁰`:**
Witnesses simultaneously that:
1. For constant `k = 4` (where Alon–Boppana's growing-`k` exponential regime `k = t² + 1` with
   `256 * t^8 ≤ n` does not apply for fixed `k = 4`), Rossman's two-threshold average-case
   monotone lower bound gives `C.size > n` (and `Ω(n^{9/8})`) unconditionally for all sufficiently
   large `n`;
2. For growing `k = t² + 1` (`t ≥ 2`, `256 * t^8 ≤ n`), worst-case Clique–Coloring requires
   `2 ^ Ω(n^{1/8})` monotone gates (`razborov_alon_boppana_exp_bound`);
3. In constant-depth non-monotone `AC⁰`, Rossman (2008, *STOC*) independently proved `Ω(n^{k/4})`
   for constant `k` at a single threshold `p = n^{-2/(k-1)}`, while `PNP.AC0ParityLowerBound`
   mechanizes the Razborov–Smolensky polynomial-method lower bound `PARITY ∉ AC⁰[3] ⊇ AC⁰`. -/
theorem rossman_vs_alon_boppana_and_ac0_comparison {n t : Nat} (ht : 2 ≤ t)
    (hn_ab : 256 * t ^ 8 ≤ n)
    (hn_sq4 : 32 ≤ n)
    (hp4_half : thresholdConst 4 * (n : ℝ) ^ (-(2 : ℝ) / 3) ≤ 1 / 2)
    (hn4_second : (4 : ℝ) ^ 9 * (max 1 ((1 - 1 / (4 : ℝ) ^ 2) * thresholdConst 4)⁻¹) ^ 6 ≤ (n : ℝ))
    (hn4_thresh : 4 * rossmanConst 4 (thresholdConst 4 / (4 : ℝ) ^ 2) ≤ (n : ℝ) ^ ((1 : ℝ) / 8)) :
    (let p_th := thresholdConst 4 * (n : ℝ) ^ (-(2 : ℝ) / 3)
     let p₁ := (1 - 1 / (4 : ℝ) ^ 2) * p_th
     let q := (1 / (4 : ℝ) ^ 2) * p_th
     let p₂ := p₁ + q - p₁ * q
     ∀ C : MonotoneCircuit (n * n), C.WellFormed →
       erProb n p₁ (fun G => C.eval (graphToAssign G) = false ∧ kCliqueBool n 4 G = true) ≤ 1 / 4096 →
       erProb n p₂ (fun G => C.eval (graphToAssign G) = true ∧ kCliqueBool n 4 G = false) ≤ 1 / 8 →
       n < C.size) ∧
    (∀ C : MonotoneCircuit (n * n), SeparatesCliqueColoring n (t ^ 2 + 1) C → 2 ^ t ≤ C.size) := by
  refine ⟨?_, fun _ hsep => razborov_alon_boppana_exp_bound ht hn_ab hsep⟩
  have hnorm : ((4 : Nat) : ℝ) - 1 = 3 := by norm_num
  have hch4 : (4 : Nat).choose 2 = 6 := by decide
  have hp4' : thresholdConst 4 * (n : ℝ) ^ (-(2 : ℝ) / (((4 : Nat) : ℝ) - 1)) ≤ 1 / 2 := by
    rw [hnorm]; exact hp4_half
  have hn4' : ((4 : Nat) : ℝ) ^ (2 * 4 + 1) *
      (max 1 ((1 - 1 / ((4 : Nat) : ℝ) ^ 2) * thresholdConst 4)⁻¹) ^ ((4 : Nat).choose 2) ≤ (n : ℝ) := by
    rw [hch4]; norm_num at hn4_second ⊢; exact hn4_second
  obtain ⟨_, _, hlb4⟩ := rossman_two_threshold_average_case_lb (n := n) (k := 4) (le_refl 4)
    (by omega) hp4' hn4' hn4_thresh
  intro p_th p₁ q p₂ C hWF hFN₁ hFP₂
  have hFN₁' : erProb n ((1 - 1 / ((4 : Nat) : ℝ) ^ 2) *
      (thresholdConst 4 * (n : ℝ) ^ (-(2 : ℝ) / (((4 : Nat) : ℝ) - 1))))
      (fun G => C.eval (graphToAssign G) = false ∧ kCliqueBool n 4 G = true) ≤ 1 / 4096 := by
    rw [hnorm]; simpa [p_th, p₁] using hFN₁
  have hFP₂' : erProb n (((1 - 1 / ((4 : Nat) : ℝ) ^ 2) *
        (thresholdConst 4 * (n : ℝ) ^ (-(2 : ℝ) / (((4 : Nat) : ℝ) - 1)))) +
      (1 / ((4 : Nat) : ℝ) ^ 2) *
        (thresholdConst 4 * (n : ℝ) ^ (-(2 : ℝ) / (((4 : Nat) : ℝ) - 1))) -
      ((1 - 1 / ((4 : Nat) : ℝ) ^ 2) *
        (thresholdConst 4 * (n : ℝ) ^ (-(2 : ℝ) / (((4 : Nat) : ℝ) - 1)))) *
      ((1 / ((4 : Nat) : ℝ) ^ 2) *
        (thresholdConst 4 * (n : ℝ) ^ (-(2 : ℝ) / (((4 : Nat) : ℝ) - 1)))))
      (fun G => C.eval (graphToAssign G) = true ∧ kCliqueBool n 4 G = false) ≤ 1 / 8 := by
    rw [hnorm]; simpa [p_th, p₁, q, p₂] using hFP₂
  have hlt := (hlb4 C hWF hFN₁' hFP₂').2
  have hlt' : (n : ℝ) < (C.size : ℝ) := by
    have h44 : ((4 : Nat) : ℝ) / 4 = 1 := by norm_num
    simpa [h44] using hlt
  exact Nat.cast_lt.mp hlt'

end PNP.RossmanAverageCaseKCliqueMonotoneLB
