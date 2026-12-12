/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.Boppana97AverageSensitivityCore
import PNP.Boppana97DNFInfluenceBoundCore
import PNP.Rossman19CriticalityCore
import PNP.LT21DNFCoverEncodingCore

/-!
# Friedgut Hypergraph Hölder, Read-`k` DNF Structural Bounds, and Fourier Concentration Facts (`LT21`)

This module supplies the zero-black-box analytic and structural pillars underlying Victor Lecomte
and Li-Yang Tan, *"Sharper bounds on the Fourier concentration of DNFs"* (*62nd IEEE FOCS*, 2021,
`https://doi.org/10.1109/FOCS52979.2021.00094`; `https://doi.org/10.48550/arXiv.2109.04525`):

1. **Zero-Black-Box Friedgut Hypergraph Hölder Inequality & `Fact 28` (`Section 1`):**
   - Proves the two-point `k`-fold Hölder inequality (`two_point_k_holder`) and Friedgut's
     hypergraph Hölder inequality (`friedgut_hypergraph_holder`) for read-`k` families of
     nonnegative functions on `Fin n → Bool` by induction on `n`.
   - Applies it to `h_j = 1 - T_j ∈ {0, 1}` (after dropping contradictory terms via `dnfClean`) to
     discharge **`Fact 28`** (`lt21_fact28_st19_readk_dnf`, Servedio–Tan 2019 Lemma 1.1):
     `∑_j 2^{-|T_j|} ≤ k ln(1 / (1 - Pr[F = 1]))` inline with zero external black boxes.
2. **Combinatorial Budget Lemma (`Section 2`, `Lemma 29`):**
   - Proves `sqrt_ge_half_logb2` (`Real.logb 2 x / 2 ≤ Real.sqrt x` for `x > 0`) and
     **`Lemma 29`** (`lt21_lemma29_combinatorial`): `∑ |A_r| ≤ v` and `∑ 2^{-|A_r|} ≤ F` with
     `0 < F < v` imply `l ≤ 4 v / log₂(v / F)`.
3. **Fourier Concentration Calculus, `Fact 3`, and Repaired `Fact 4` (`Section 3`):**
   - Defines `IsFourierConcentrated` and `IsFourierConcentratedOn`, proves **`Fact 3`** in both
     subset-localized (`fact3_subset_one_norm_concentration`) and full-spectrum
     (`lt21_fact3_one_norm_concentration`) forms.
   - Standardizes **`Fact 4`** on `{0, 1}` (`lt21_fact4_zeroOne`, exact `2(ε₁ + ε₂)`), exposes the
     explicit factor-4 `{±1}` version (`lt21_fact4_pm1`, `2(4 ε₁ + ε₂)`), bridges `{0, 1}` ↔ `{±1}`
     concentration (`zeroOne_to_pm1_concentration_bridge`, `pm1_to_zeroOne_concentration_bridge`),
     and proves the formal `AND_2` refutation (`fact4_pm1_naive_factor_refutation`) showing
     `2(ε₁ + ε₂)` fails over `{±1}` (`3/4 > 1/2`).
4. **Width Truncation (`Section 4`, `Fact 5`) & Switching-Criticality Degree Tail (`Section 5`, `Fact 6`):**
   - Discharges **`Fact 5`** (`lt21_fact5_width_truncation`, `lt21_fact5_eps_approx`) directly
     alongside `Boppana97DNFInfluenceBoundCore.boppana97_dnf_truncate_bound`.
   - Proves `dnf_isCritical_max_one_16w` (`IsCritical F.eval (max 1 (16 * w))`, guarding `w = 0`)
     directly from `Boppana97DNFInfluenceBoundCore.{hastad_switching_lemma_rp, cdt_eval}`, and
     plugs into `Rossman19CriticalityCore.rossman19_theorem14_fourier_tail_lmn` to discharge
     **`Fact 6`** (`lt21_fact6_zeroOne_degree_concentration` with explicit constant `C = 32`, and
     `lt21_fact6_pm1_degree_concentration`).
-/

set_option autoImplicit false

namespace PNP.LT21HypergraphHolderReadKCore

open scoped BigOperators
open PNP.Boppana97AverageSensitivityCore
open PNP.Boppana97DNFInfluenceBoundCore
open PNP.Rossman19CriticalityCore
open PNP.LT21DNFCoverEncodingCore

/-! ## Section 1: Friedgut Hypergraph Hölder Inequality and Zero-Black-Box `Fact 28` -/

/-- Uniform expectation `𝔼_x[g x] = 2^{-n} ∑_{x : Fin n → Bool} g x`. -/
noncomputable def unifExp {n : ℕ} (g : (Fin n → Bool) → ℝ) : ℝ :=
  (2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, g x

/-- Uniform expectation is monotone. -/
theorem unifExp_mono {n : ℕ} {f g : (Fin n → Bool) → ℝ} (h : ∀ x, f x ≤ g x) :
    unifExp f ≤ unifExp g := by
  unfold unifExp
  gcongr with x _
  exact h x

/-- Uniform expectation of a nonnegative function is nonnegative. -/
theorem unifExp_nonneg {n : ℕ} {g : (Fin n → Bool) → ℝ} (hg : ∀ x, 0 ≤ g x) :
    0 ≤ unifExp g := by
  unfold unifExp
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => hg x)

/-- Splitting a uniform expectation over `Fin (n + 1) → Bool` on coordinate `0` via `Fin.cons`. -/
theorem unifExp_succ {n : ℕ} (g : (Fin (n + 1) → Bool) → ℝ) :
    unifExp g = unifExp (fun y : Fin n → Bool =>
      (g (Fin.cons false y) + g (Fin.cons true y)) / 2) := by
  unfold unifExp
  have hbij :
      ∑ x : Fin (n + 1) → Bool, g x =
        ∑ y : Fin n → Bool, (g (Fin.cons false y) + g (Fin.cons true y)) := by
    have hpair :
        ∑ p : Bool × (Fin n → Bool), g (Fin.cons p.1 p.2) =
          ∑ x : Fin (n + 1) → Bool, g x := by
      let e : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun x => (x 0, fun i : Fin n => x i.succ)
          left_inv := fun ⟨b, y⟩ => by ext <;> simp
          right_inv := fun x => by funext i; refine Fin.cases ?_ ?_ i <;> simp }
      exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [← hpair, Fintype.sum_prod_type_right]
    apply Finset.sum_congr rfl; intro y _
    rw [Fintype.sum_bool, add_comm]
  rw [hbij, pow_succ]
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  ring

/-- Two-point power-mean monotonicity: for `a, b ≥ 0` and `1 ≤ r ≤ k`,
`((a^r + b^r) / 2)^k ≤ ((a^k + b^k) / 2)^r`. -/
theorem two_point_power_mean_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {r k : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k) :
    ((a ^ r + b ^ r) / 2) ^ k ≤ ((a ^ k + b ^ k) / 2) ^ r := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hrne : (r : ℝ) ≠ 0 := ne_of_gt hrpos
  let p : ℝ := (k : ℝ) / (r : ℝ)
  have hp1 : 1 ≤ p := by
    dsimp only [p]
    rw [one_le_div hrpos]
    exact_mod_cast hrk
  have hconv := (convexOn_rpow hp1).2
    (pow_nonneg ha r) (pow_nonneg hb r)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [smul_eq_mul] at hconv
  have hlhs : (1 / 2 : ℝ) * a ^ r + (1 / 2 : ℝ) * b ^ r = (a ^ r + b ^ r) / 2 := by ring
  have har : (a ^ r) ^ p = a ^ k := by
    rw [← Real.rpow_natCast a r, ← Real.rpow_mul ha]
    have hmul : (r : ℝ) * p = (k : ℝ) := by dsimp only [p]; field_simp [hrne]
    rw [hmul, Real.rpow_natCast]
  have hbr : (b ^ r) ^ p = b ^ k := by
    rw [← Real.rpow_natCast b r, ← Real.rpow_mul hb]
    have hmul : (r : ℝ) * p = (k : ℝ) := by dsimp only [p]; field_simp [hrne]
    rw [hmul, Real.rpow_natCast]
  rw [hlhs, har, hbr] at hconv
  have hmid : ((a ^ r + b ^ r) / 2) ^ p ≤ (a ^ k + b ^ k) / 2 := by linarith
  have hnn : 0 ≤ (a ^ r + b ^ r) / 2 := by positivity
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hnn p) hmid r
  have hsimp : (((a ^ r + b ^ r) / 2) ^ p) ^ r = ((a ^ r + b ^ r) / 2) ^ k := by
    rw [← Real.rpow_natCast _ r, ← Real.rpow_mul hnn]
    have hmul : p * (r : ℝ) = (k : ℝ) := by dsimp only [p]; field_simp [hrne]
    rw [hmul, Real.rpow_natCast]
  rwa [hsimp] at hpow

/-- Monotonicity of finite products of nonnegative real functions. -/
private theorem prod_le_prod_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
            (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
        ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

/-- Two-point `k`-fold Hölder inequality: for `A.card ≤ k` (`1 ≤ k`) and nonnegative `u, v`,
`((∏_{j ∈ A} u j + ∏_{j ∈ A} v j) / 2)^k ≤ ∏_{j ∈ A} ((u j ^ k + v j ^ k) / 2)`. -/
theorem two_point_k_holder {ι : Type*} (A : Finset ι) {k : ℕ} (_hk : 1 ≤ k) (hAk : A.card ≤ k)
    (u v : ι → ℝ) (hu : ∀ j ∈ A, 0 ≤ u j) (hv : ∀ j ∈ A, 0 ≤ v j) :
    ((∏ j ∈ A, u j + ∏ j ∈ A, v j) / 2) ^ k ≤
      ∏ j ∈ A, ((u j ^ k + v j ^ k) / 2) := by
  by_cases hA : A = ∅
  · subst hA; norm_num
  · have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA
    let r : ℕ := A.card
    have hr1 : 1 ≤ r := Finset.card_pos.mpr hAne
    have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
    have hrne : (r : ℝ) ≠ 0 := ne_of_gt hrpos
    -- Step 1: prove the `r`-fold version via AM-GM.
    have hr_bound :
        ((∏ j ∈ A, u j + ∏ j ∈ A, v j) / 2) ^ r ≤ ∏ j ∈ A, ((u j ^ r + v j ^ r) / 2) := by
      by_cases hzero : ∃ j ∈ A, u j = 0 ∧ v j = 0
      · obtain ⟨j₀, hj₀, hu0, hv0⟩ := hzero
        have hpu : ∏ j ∈ A, u j = 0 := Finset.prod_eq_zero hj₀ hu0
        have hpv : ∏ j ∈ A, v j = 0 := Finset.prod_eq_zero hj₀ hv0
        rw [hpu, hpv]
        simp only [add_zero, zero_div, zero_pow (by omega : r ≠ 0)]
        exact Finset.prod_nonneg fun j hj => by
          have := hu j hj; have := hv j hj; positivity
      · push Not at hzero
        let M : ι → ℝ := fun j => (u j ^ r + v j ^ r) / 2
        have hMpos : ∀ j ∈ A, 0 < M j := by
          intro j hj
          dsimp only [M]
          have huj := hu j hj
          have hvj := hv j hj
          by_cases hu0 : u j = 0
          · have hvne : v j ≠ 0 := hzero j hj hu0
            have hvpos : 0 < v j := lt_of_le_of_ne hvj hvne.symm
            have : 0 < v j ^ r := pow_pos hvpos r
            linarith [pow_nonneg huj r]
          · have hupos : 0 < u j := lt_of_le_of_ne huj (Ne.symm hu0)
            have : 0 < u j ^ r := pow_pos hupos r
            linarith [pow_nonneg hvj r]
        let x : ι → ℝ := fun j => u j ^ r / (2 * M j)
        let y : ι → ℝ := fun j => v j ^ r / (2 * M j)
        have hsum_w : ∑ _j ∈ A, ((1 : ℝ) / (r : ℝ)) = 1 := by
          rw [Finset.sum_const, nsmul_eq_mul]
          dsimp only [r]; field_simp [hrne]
        have hxnn : ∀ j ∈ A, 0 ≤ x j := fun j hj =>
          div_nonneg (pow_nonneg (hu j hj) r) (by linarith [hMpos j hj])
        have hynn : ∀ j ∈ A, 0 ≤ y j := fun j hj =>
          div_nonneg (pow_nonneg (hv j hj) r) (by linarith [hMpos j hj])
        have hamx := Real.geom_mean_le_arith_mean_weighted A (fun _ => (1 : ℝ) / (r : ℝ)) x
          (fun _ _ => by positivity) hsum_w hxnn
        have hamy := Real.geom_mean_le_arith_mean_weighted A (fun _ => (1 : ℝ) / (r : ℝ)) y
          (fun _ _ => by positivity) hsum_w hynn
        have hxy1 : ∀ j ∈ A, x j + y j = 1 := by
          intro j hj
          have h2M : 2 * M j = u j ^ r + v j ^ r := by dsimp only [M]; ring
          have hne : u j ^ r + v j ^ r ≠ 0 := by linarith [hMpos j hj]
          dsimp only [x, y]
          rw [h2M, ← add_div, div_self hne]
        have hsum_xy : (∑ j ∈ A, ((1 : ℝ) / (r : ℝ)) * x j) +
            (∑ j ∈ A, ((1 : ℝ) / (r : ℝ)) * y j) = 1 := by
          rw [← Finset.sum_add_distrib]
          calc
            ∑ j ∈ A, (((1 : ℝ) / (r : ℝ)) * x j + ((1 : ℝ) / (r : ℝ)) * y j)
                = ∑ j ∈ A, ((1 : ℝ) / (r : ℝ)) * (x j + y j) := by
                  apply Finset.sum_congr rfl; intro j _; ring
            _ = ∑ j ∈ A, ((1 : ℝ) / (r : ℝ)) * 1 :=
                  Finset.sum_congr rfl fun j hj => by rw [hxy1 j hj]
            _ = 1 := by simp only [mul_one]; exact hsum_w
        have hprod_le_one :
            (∏ j ∈ A, (x j) ^ ((1 : ℝ) / (r : ℝ))) + (∏ j ∈ A, (y j) ^ ((1 : ℝ) / (r : ℝ))) ≤ 1 := by
          linarith
        have hterm_x : ∀ j ∈ A, (x j) ^ ((1 : ℝ) / (r : ℝ)) =
            u j / (2 * M j) ^ ((1 : ℝ) / (r : ℝ)) := by
          intro j hj
          dsimp only [x]
          rw [Real.div_rpow (pow_nonneg (hu j hj) r) (by linarith [hMpos j hj]),
            ← Real.rpow_natCast (u j) r, ← Real.rpow_mul (hu j hj)]
          have h1 : (r : ℝ) * (1 / (r : ℝ)) = 1 := by field_simp [hrne]
          rw [h1, Real.rpow_one]
        have hterm_y : ∀ j ∈ A, (y j) ^ ((1 : ℝ) / (r : ℝ)) =
            v j / (2 * M j) ^ ((1 : ℝ) / (r : ℝ)) := by
          intro j hj
          dsimp only [y]
          rw [Real.div_rpow (pow_nonneg (hv j hj) r) (by linarith [hMpos j hj]),
            ← Real.rpow_natCast (v j) r, ← Real.rpow_mul (hv j hj)]
          have h1 : (r : ℝ) * (1 / (r : ℝ)) = 1 := by field_simp [hrne]
          rw [h1, Real.rpow_one]
        have hdenom_pos : 0 < ∏ j ∈ A, (2 * M j) ^ ((1 : ℝ) / (r : ℝ)) :=
          Finset.prod_pos fun j hj => Real.rpow_pos_of_pos (by linarith [hMpos j hj]) _
        have hpx : ∏ j ∈ A, (x j) ^ ((1 : ℝ) / (r : ℝ)) =
            (∏ j ∈ A, u j) / ∏ j ∈ A, (2 * M j) ^ ((1 : ℝ) / (r : ℝ)) := by
          rw [Finset.prod_congr rfl hterm_x, Finset.prod_div_distrib]
        have hpy : ∏ j ∈ A, (y j) ^ ((1 : ℝ) / (r : ℝ)) =
            (∏ j ∈ A, v j) / ∏ j ∈ A, (2 * M j) ^ ((1 : ℝ) / (r : ℝ)) := by
          rw [Finset.prod_congr rfl hterm_y, Finset.prod_div_distrib]
        rw [hpx, hpy, ← add_div, div_le_one hdenom_pos] at hprod_le_one
        have hdenom_pow : (∏ j ∈ A, (2 * M j) ^ ((1 : ℝ) / (r : ℝ))) ^ r =
            (2 : ℝ) ^ r * ∏ j ∈ A, M j := by
          rw [← Finset.prod_pow]
          have h1 : ∀ j ∈ A, ((2 * M j) ^ ((1 : ℝ) / (r : ℝ))) ^ r = 2 * M j := by
            intro j hj
            rw [← Real.rpow_natCast _ r, ← Real.rpow_mul (by linarith [hMpos j hj])]
            have hrr : 1 / (r : ℝ) * (r : ℝ) = 1 := by field_simp [hrne]
            rw [hrr, Real.rpow_one]
          rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const]
        have hpow_le := pow_le_pow_left₀
          (add_nonneg (Finset.prod_nonneg hu) (Finset.prod_nonneg hv)) hprod_le_one r
        rw [hdenom_pow] at hpow_le
        rw [div_pow]
        exact (div_le_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) r)).mpr (by linarith)
    -- Step 2: lift from `r` to `k ≥ r` using `two_point_power_mean_le`.
    have hpow_rk :
        (((∏ j ∈ A, u j + ∏ j ∈ A, v j) / 2) ^ k) ^ r ≤
          (∏ j ∈ A, ((u j ^ k + v j ^ k) / 2)) ^ r := by
      calc
        (((∏ j ∈ A, u j + ∏ j ∈ A, v j) / 2) ^ k) ^ r
            = (((∏ j ∈ A, u j + ∏ j ∈ A, v j) / 2) ^ r) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ (∏ j ∈ A, ((u j ^ r + v j ^ r) / 2)) ^ k :=
              pow_le_pow_left₀ (by have := Finset.prod_nonneg hu; have := Finset.prod_nonneg hv; positivity)
                hr_bound k
        _ = ∏ j ∈ A, ((u j ^ r + v j ^ r) / 2) ^ k := (Finset.prod_pow _ _ _).symm
        _ ≤ ∏ j ∈ A, ((u j ^ k + v j ^ k) / 2) ^ r :=
              prod_le_prod_nonneg
                (fun j hj => by have := hu j hj; have := hv j hj; positivity)
                (fun j hj => two_point_power_mean_le (hu j hj) (hv j hj) hr1 hAk)
        _ = (∏ j ∈ A, ((u j ^ k + v j ^ k) / 2)) ^ r := Finset.prod_pow _ _ _
    exact le_of_pow_le_pow_left₀ (by omega : r ≠ 0)
      (Finset.prod_nonneg fun j hj => by have := hu j hj; have := hv j hj; positivity) hpow_rk

/-- **Friedgut's Hypergraph Hölder Inequality (Zero-Black-Box, by Induction on `n`):**
If `h : Fin m → (Fin n → Bool) → ℝ` are nonnegative functions where each `h j` depends only on
variables in `vars j` and every variable `i : Fin n` lies in at most `k` sets `vars j` (`1 ≤ k`),
then `(𝔼_x [∏_j h j x])^k ≤ ∏_j 𝔼_x [(h j x)^k]`. -/
theorem friedgut_hypergraph_holder :
    ∀ (n m k : ℕ) (_hk : 1 ≤ k)
      (vars : Fin m → Finset (Fin n)) (h : Fin m → (Fin n → Bool) → ℝ)
      (_hnn : ∀ j x, 0 ≤ h j x)
      (_hdep : ∀ j x y, (∀ i ∈ vars j, x i = y i) → h j x = h j y)
      (_hread : ∀ i : Fin n, (Finset.univ.filter (fun j : Fin m => i ∈ vars j)).card ≤ k),
      (unifExp (fun x => ∏ j : Fin m, h j x)) ^ k ≤
        ∏ j : Fin m, unifExp (fun x => (h j x) ^ k)
  | 0, m, k, _, _, h, _, _, _ => by
      have huniq : ∀ x : Fin 0 → Bool, x = Fin.elim0 := fun x => funext fun i => i.elim0
      have hexp : ∀ g : (Fin 0 → Bool) → ℝ, unifExp g = g Fin.elim0 := by
        intro g
        unfold unifExp
        have hsum : ∑ x : Fin 0 → Bool, g x = g Fin.elim0 := by
          rw [Finset.sum_eq_single Fin.elim0]
          · intro x _ hne; exact absurd (huniq x) hne
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [hsum, pow_zero, one_mul]
      simp_rw [hexp]
      rw [Finset.prod_pow]
  | n + 1, m, k, hk, vars, h, hnn, hdep, hread => by
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hkne : (k : ℝ) ≠ 0 := ne_of_gt hkpos
      let A : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => (0 : Fin (n + 1)) ∈ vars j)
      let B : Finset (Fin m) := Aᶜ
      have hAk : A.card ≤ k := hread 0
      let vars' : Fin m → Finset (Fin n) := fun j =>
        Finset.univ.filter (fun i : Fin n => i.succ ∈ vars j)
      let h' : Fin m → (Fin n → Bool) → ℝ := fun j y =>
        if j ∈ A then
          (((h j (Fin.cons false y)) ^ k + (h j (Fin.cons true y)) ^ k) / 2) ^ ((1 : ℝ) / (k : ℝ))
        else
          h j (Fin.cons false y)
      have hh'_nn : ∀ j y, 0 ≤ h' j y := by
        intro j y
        dsimp only [h']
        split_ifs
        · exact Real.rpow_nonneg (by have := hnn j (Fin.cons false y); have := hnn j (Fin.cons true y); positivity) _
        · exact hnn j (Fin.cons false y)
      have hh'_dep : ∀ j y₁ y₂, (∀ i ∈ vars' j, y₁ i = y₂ i) → h' j y₁ = h' j y₂ := by
        intro j y₁ y₂ hy
        have hcons_eq : ∀ b : Bool, h j (Fin.cons b y₁) = h j (Fin.cons b y₂) := by
          intro b
          apply hdep j
          intro i hi
          refine Fin.cases ?_ (fun i' hi' => ?_) i hi
          · simp
          · simpa using hy i' (Finset.mem_filter.mpr ⟨Finset.mem_univ i', hi'⟩)
        dsimp only [h']
        split_ifs
        · rw [hcons_eq false, hcons_eq true]
        · exact hcons_eq false
      have hread' : ∀ i : Fin n, (Finset.univ.filter (fun j : Fin m => i ∈ vars' j)).card ≤ k := by
        intro i
        have heq : Finset.univ.filter (fun j : Fin m => i ∈ vars' j) =
            Finset.univ.filter (fun j : Fin m => i.succ ∈ vars j) := by
          ext j; simp [vars']
        rw [heq]; exact hread i.succ
      -- Pointwise inequality at each `y : Fin n → Bool` via `two_point_k_holder`.
      have hpt : ∀ y : Fin n → Bool,
          ((∏ j : Fin m, h j (Fin.cons false y)) + (∏ j : Fin m, h j (Fin.cons true y))) / 2 ≤
            ∏ j : Fin m, h' j y := by
        intro y
        have hB_indep : ∀ j ∈ B, h j (Fin.cons true y) = h j (Fin.cons false y) := by
          intro j hjB
          have hjnot : (0 : Fin (n + 1)) ∉ vars j := by
            intro h0
            exact (Finset.mem_compl.mp hjB) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h0⟩)
          apply hdep j
          intro i hi
          refine Fin.cases ?_ (fun _ _ => by simp) i hi
          intro h0; exact absurd h0 hjnot
        have hsplit_prod : ∀ b : Bool,
            ∏ j : Fin m, h j (Fin.cons b y) =
              (∏ j ∈ A, h j (Fin.cons b y)) * (∏ j ∈ B, h j (Fin.cons b y)) := by
          intro b
          rw [← Finset.prod_union disjoint_compl_right, Finset.union_compl]
        have hB_eq : ∏ j ∈ B, h j (Fin.cons true y) = ∏ j ∈ B, h j (Fin.cons false y) :=
          Finset.prod_congr rfl hB_indep
        have hB_h' : ∏ j ∈ B, h' j y = ∏ j ∈ B, h j (Fin.cons false y) := by
          apply Finset.prod_congr rfl; intro j hjB
          have hnot : j ∉ A := Finset.mem_compl.mp hjB
          simp [h', hnot]
        have hA_pow :
            ((∏ j ∈ A, h j (Fin.cons false y) + ∏ j ∈ A, h j (Fin.cons true y)) / 2) ^ k ≤
              (∏ j ∈ A, h' j y) ^ k := by
          have hrhs : (∏ j ∈ A, h' j y) ^ k =
              ∏ j ∈ A, (((h j (Fin.cons false y)) ^ k + (h j (Fin.cons true y)) ^ k) / 2) := by
            rw [← Finset.prod_pow]
            apply Finset.prod_congr rfl; intro j hjA
            simp only [h', hjA, ↓reduceIte]
            have hnn_m : 0 ≤ ((h j (Fin.cons false y)) ^ k + (h j (Fin.cons true y)) ^ k) / 2 := by
              have := hnn j (Fin.cons false y); have := hnn j (Fin.cons true y); positivity
            rw [← Real.rpow_natCast _ k, ← Real.rpow_mul hnn_m]
            have h1 : 1 / (k : ℝ) * (k : ℝ) = 1 := by field_simp [hkne]
            rw [h1, Real.rpow_one]
          rw [hrhs]
          exact two_point_k_holder A hk hAk (fun j => h j (Fin.cons false y))
            (fun j => h j (Fin.cons true y)) (fun j _ => hnn j _) (fun j _ => hnn j _)
        have hA_le :
            (∏ j ∈ A, h j (Fin.cons false y) + ∏ j ∈ A, h j (Fin.cons true y)) / 2 ≤
              ∏ j ∈ A, h' j y :=
          le_of_pow_le_pow_left₀ (by omega : k ≠ 0)
            (Finset.prod_nonneg fun j _ => hh'_nn j y) hA_pow
        have hB_nn : 0 ≤ ∏ j ∈ B, h j (Fin.cons false y) := Finset.prod_nonneg fun j _ => hnn j _
        rw [hsplit_prod false, hsplit_prod true, hB_eq,
          show ∏ j : Fin m, h' j y = (∏ j ∈ A, h' j y) * (∏ j ∈ B, h' j y) by
            rw [← Finset.prod_union disjoint_compl_right, Finset.union_compl],
          hB_h']
        calc
          ((∏ j ∈ A, h j (Fin.cons false y)) * (∏ j ∈ B, h j (Fin.cons false y)) +
              (∏ j ∈ A, h j (Fin.cons true y)) * (∏ j ∈ B, h j (Fin.cons false y))) / 2
              = ((∏ j ∈ A, h j (Fin.cons false y) + ∏ j ∈ A, h j (Fin.cons true y)) / 2) *
                  (∏ j ∈ B, h j (Fin.cons false y)) := by ring
          _ ≤ (∏ j ∈ A, h' j y) * (∏ j ∈ B, h j (Fin.cons false y)) :=
                mul_le_mul_of_nonneg_right hA_le hB_nn
      -- Match each `𝔼_y [(h' j y)^k] = 𝔼_x [(h j x)^k]`.
      have hpow_eq : ∀ j : Fin m,
          unifExp (fun y => (h' j y) ^ k) = unifExp (fun x => (h j x) ^ k) := by
        intro j
        rw [unifExp_succ (fun x => (h j x) ^ k)]
        congr 1; funext y
        dsimp only [h']
        by_cases hjA : j ∈ A
        · simp only [hjA, ↓reduceIte]
          have hnn_m : 0 ≤ ((h j (Fin.cons false y)) ^ k + (h j (Fin.cons true y)) ^ k) / 2 := by
            have := hnn j (Fin.cons false y); have := hnn j (Fin.cons true y); positivity
          rw [← Real.rpow_natCast _ k, ← Real.rpow_mul hnn_m]
          have h1 : 1 / (k : ℝ) * (k : ℝ) = 1 := by field_simp [hkne]
          rw [h1, Real.rpow_one]
        · simp only [hjA, ↓reduceIte]
          have hjnot : (0 : Fin (n + 1)) ∉ vars j := by
            intro h0; exact hjA (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h0⟩)
          have hind : h j (Fin.cons true y) = h j (Fin.cons false y) := by
            apply hdep j; intro i hi
            refine Fin.cases ?_ (fun _ _ => by simp) i hi
            intro h0; exact absurd h0 hjnot
          rw [hind]; ring
      -- Conclude by induction hypothesis on `n`.
      have hih := friedgut_hypergraph_holder n m k hk vars' h' hh'_nn hh'_dep hread'
      calc
        (unifExp (fun x => ∏ j : Fin m, h j x)) ^ k
            = (unifExp (fun y =>
                ((∏ j : Fin m, h j (Fin.cons false y)) +
                  (∏ j : Fin m, h j (Fin.cons true y))) / 2)) ^ k := by
              rw [unifExp_succ]
        _ ≤ (unifExp (fun y => ∏ j : Fin m, h' j y)) ^ k :=
              pow_le_pow_left₀
                (unifExp_nonneg fun y => by
                  have h1 : 0 ≤ ∏ j : Fin m, h j (Fin.cons false y) := Finset.prod_nonneg fun j _ => hnn j _
                  have h2 : 0 ≤ ∏ j : Fin m, h j (Fin.cons true y) := Finset.prod_nonneg fun j _ => hnn j _
                  positivity)
                (unifExp_mono hpt) k
        _ ≤ ∏ j : Fin m, unifExp (fun y => (h' j y) ^ k) := hih
        _ = ∏ j : Fin m, unifExp (fun x => (h j x) ^ k) :=
              Finset.prod_congr rfl fun j _ => hpow_eq j

/-- Exact acceptance probability of a non-contradictory term `T`: `Pr_x[T(x) = 1] = 2^{-|T.vars|}`. -/
theorem term_acceptProb_eq {n : ℕ} (T : Term n) (hnc : T.isContradictory = false) :
    acceptProb (fun x => Term.eval x T) = (2 : ℝ)⁻¹ ^ T.vars.card := by
  have hcons : ∀ l₁ ∈ T, ∀ l₂ ∈ T, l₁.var = l₂.var → l₁.pos = l₂.pos := by
    intro l₁ hl₁ l₂ hl₂ hv
    by_contra hp
    have hc : T.isContradictory = true := by
      unfold Term.isContradictory
      exact List.any_eq_true.mpr
        ⟨l₁, hl₁, List.any_eq_true.mpr ⟨l₂, hl₂, decide_eq_true ⟨hv, hp⟩⟩⟩
    rw [hnc] at hc; cases hc
  have hsat : ∀ l ∈ T, termSatVal T l.var = l.pos := by
    intro l hl
    unfold termSatVal
    cases hf : T.find? (fun l' => decide (l'.var = l.var)) with
    | none =>
        have := List.find?_eq_none.mp hf l hl
        simp at this
    | some l' =>
        have hmem := List.mem_of_find?_eq_some hf
        have hvar : l'.var = l.var :=
          of_decide_eq_true (List.find?_some (p := fun l' : Lit n => decide (l'.var = l.var)) hf)
        exact hcons l' hmem l hl hvar
  have hiff : ∀ x : Fin n → Bool, Term.eval x T = true ↔ ∀ v ∈ T.vars, x v = termSatVal T v := by
    intro x
    unfold Term.eval
    rw [List.all_eq_true]
    constructor
    · intro h v hv
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
      have hlx := h l hl
      rw [hsat l hl]
      cases hp : l.pos <;> simp_all [Lit.eval]
    · intro h l hl
      have hv : l.var ∈ T.vars := List.mem_toFinset.mpr (List.mem_map_of_mem hl)
      have hx := h l.var hv
      rw [hsat l hl] at hx
      cases hp : l.pos <;> simp_all [Lit.eval]
  unfold acceptProb
  rw [card_filter_eq_pow_of_agree T.vars (termSatVal T) _ hiff, Nat.cast_pow, Nat.cast_ofNat]
  have hle : T.vars.card ≤ n := by simpa using Finset.card_le_univ T.vars
  have hsplit : (2 : ℝ)⁻¹ ^ n = (2 : ℝ)⁻¹ ^ (n - T.vars.card) * (2 : ℝ)⁻¹ ^ T.vars.card := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [hsplit]
  calc
    (2 : ℝ)⁻¹ ^ (n - T.vars.card) * (2 : ℝ)⁻¹ ^ T.vars.card * (2 : ℝ) ^ (n - T.vars.card)
        = ((2 : ℝ)⁻¹ ^ (n - T.vars.card) * (2 : ℝ) ^ (n - T.vars.card)) *
            (2 : ℝ)⁻¹ ^ T.vars.card := by ring
    _ = (2 : ℝ)⁻¹ ^ T.vars.card := by rw [← mul_pow]; norm_num

/-- Every term `T` (contradictory or not) satisfies `acceptProb (Term.eval · T) ≤ 2^{-|T.vars|}`. -/
theorem term_acceptProb_le {n : ℕ} (T : Term n) :
    acceptProb (fun x => Term.eval x T) ≤ (2 : ℝ)⁻¹ ^ T.vars.card := by
  cases hc : T.isContradictory
  · exact le_of_eq (term_acceptProb_eq T hc)
  · unfold acceptProb
    have hemp : Finset.univ.filter (fun x : Fin n → Bool => Term.eval x T = true) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      have h := (Finset.mem_filter.mp hx).2
      rw [Term.eval_eq_false_of_contradictory hc x] at h; cases h
    rw [hemp, Finset.card_empty, Nat.cast_zero, mul_zero]
    positivity

/-- **Lecomte–Tan (2021) Fact 28 (Servedio–Tan 2019 Lemma 1.1, Zero-Black-Box):**
For every non-contradictory read-`k` DNF `F` (`1 ≤ k`) with `acceptProb F.eval < 1`,
`∑_{j : Fin F.length} 2^{-|T_j.vars|} ≤ k · ln(1 / (1 - Pr[F = 1]))`. -/
theorem lt21_fact28_st19_readk_dnf {n k : ℕ} (F : DNF n) (hk : 1 ≤ k) (hread : dnfHasRead F k)
    (hnc : ∀ T ∈ F, T.isContradictory = false) (hbias : acceptProb F.eval < 1) :
    ∑ j : Fin F.length, (2 : ℝ)⁻¹ ^ (F.get j).vars.card ≤
      (k : ℝ) * Real.log (1 / (1 - acceptProb F.eval)) := by
  let h : Fin F.length → (Fin n → Bool) → ℝ := fun j x =>
    if Term.eval x (F.get j) then 0 else 1
  have hnn : ∀ j x, 0 ≤ h j x := fun j x => by dsimp only [h]; split_ifs <;> norm_num
  have hdep : ∀ j x y, (∀ i ∈ (F.get j).vars, x i = y i) → h j x = h j y := by
    intro j x y hxy
    dsimp only [h]
    rw [Term.eval_eq_of_eq_on_vars (F.get j) hxy]
  have hholder := friedgut_hypergraph_holder n F.length k hk (fun j => (F.get j).vars) h
    hnn hdep hread
  have hprod_eq : ∀ x : Fin n → Bool, (∏ j : Fin F.length, h j x) = if F.eval x then 0 else 1 := by
    intro x
    by_cases hFx : F.eval x = true
    · rw [ite_eq_left hFx]
      obtain ⟨T, hTF, hTx⟩ := List.any_eq_true.mp hFx
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hTF
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by dsimp only [h]; rw [hTx]; simp)
    · have hFf : F.eval x = false := Bool.eq_false_iff.mpr hFx
      rw [ite_eq_right hFx]
      apply Finset.prod_eq_one; intro j _
      have hTj : Term.eval x (F.get j) = false :=
        Bool.eq_false_iff.mpr (List.any_eq_false.mp hFf (F.get j) (List.get_mem F j))
      dsimp only [h]; rw [hTj]; simp
  have hunif_not : ∀ (f : (Fin n → Bool) → Bool),
      unifExp (fun x => if f x then (0 : ℝ) else 1) = 1 - acceptProb f := by
    intro f
    unfold unifExp acceptProb
    have hsplit : (∑ x : Fin n → Bool, if f x then (0 : ℝ) else 1) +
        ((Finset.univ.filter (fun x : Fin n → Bool => f x = true)).card : ℝ) = (2 : ℝ) ^ n := by
      rw [Finset.card_filter, Nat.cast_sum, ← Finset.sum_add_distrib]
      calc
        ∑ x : Fin n → Bool, ((if f x = true then (0 : ℝ) else 1) +
            ((if f x = true then 1 else 0 : ℕ) : ℝ))
            = ∑ _x : Fin n → Bool, (1 : ℝ) := by
              apply Finset.sum_congr rfl; intro x _; cases f x <;> norm_num
        _ = (2 : ℝ) ^ n := by
              rw [Finset.sum_const, Finset.card_univ, card_boolFun, nsmul_eq_mul, mul_one]
              norm_cast
    have hpow : (2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
    have hmul := congrArg ((2 : ℝ)⁻¹ ^ n * ·) hsplit
    rw [mul_add, hpow] at hmul
    dsimp only
    linarith
  have hlhs : unifExp (fun x => ∏ j : Fin F.length, h j x) = 1 - acceptProb F.eval := by
    simp_rw [hprod_eq]; exact hunif_not F.eval
  have hrhs : ∀ j : Fin F.length,
      unifExp (fun x => (h j x) ^ k) = 1 - (2 : ℝ)⁻¹ ^ (F.get j).vars.card := by
    intro j
    have hpowk : ∀ x, (h j x) ^ k = if Term.eval x (F.get j) then (0 : ℝ) else 1 := by
      intro x; dsimp only [h]; split_ifs
      · exact zero_pow (by omega : k ≠ 0)
      · exact one_pow k
    simp_rw [hpowk, hunif_not, term_acceptProb_eq (F.get j) (hnc (F.get j) (List.get_mem F j))]
  rw [hlhs] at hholder
  simp_rw [hrhs] at hholder
  have hexp_bound : (1 - acceptProb F.eval) ^ k ≤
      Real.exp (-(∑ j : Fin F.length, (2 : ℝ)⁻¹ ^ (F.get j).vars.card)) := by
    calc
      (1 - acceptProb F.eval) ^ k
          ≤ ∏ j : Fin F.length, (1 - (2 : ℝ)⁻¹ ^ (F.get j).vars.card) := hholder
      _ ≤ ∏ j : Fin F.length, Real.exp (-((2 : ℝ)⁻¹ ^ (F.get j).vars.card)) := by
            apply prod_le_prod_nonneg
            · intro j _
              have hle1 : (2 : ℝ)⁻¹ ^ (F.get j).vars.card ≤ 1 :=
                pow_le_one₀ (by norm_num) (by norm_num)
              linarith
            · intro j _
              linarith [Real.add_one_le_exp (-((2 : ℝ)⁻¹ ^ (F.get j).vars.card))]
      _ = Real.exp (∑ j : Fin F.length, -((2 : ℝ)⁻¹ ^ (F.get j).vars.card)) :=
            (Real.exp_sum _ _).symm
      _ = Real.exp (-(∑ j : Fin F.length, (2 : ℝ)⁻¹ ^ (F.get j).vars.card)) := by
            rw [Finset.sum_neg_distrib]
  have hpos : 0 < 1 - acceptProb F.eval := by linarith
  have hlog := Real.log_le_log (pow_pos hpos k) hexp_bound
  rw [Real.log_pow, Real.log_exp] at hlog
  have hlog_inv : Real.log (1 / (1 - acceptProb F.eval)) = -Real.log (1 - acceptProb F.eval) := by
    rw [one_div, Real.log_inv]
  rw [hlog_inv]
  linarith

/-! ## Section 2: Combinatorial Budget Lemma (`Lemma 29`) -/

/-- Elementary inequality `Real.logb 2 x / 2 ≤ Real.sqrt x` for all `x > 0`
(used in `Lemma 29` of Lecomte–Tan 2021). -/
theorem sqrt_ge_half_logb2 {x : ℝ} (hx : 0 < x) :
    Real.logb 2 x / 2 ≤ Real.sqrt x := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt (le_of_lt hx)
  have hlogx : Real.log x = 2 * Real.log (Real.sqrt x) := by
    conv_lhs => rw [← hsq]
    rw [Real.log_pow]; push_cast; ring
  have hlog2_gt : (69 / 100 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have he_gt : (27 / 10 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9; linarith
  have hprod_gt : 1 < Real.exp 1 * Real.log 2 := by nlinarith
  have hlog_prod_pos : 0 < Real.log (Real.exp 1 * Real.log 2) := Real.log_pos hprod_gt
  rw [Real.log_mul (ne_of_gt (Real.exp_pos 1)) (ne_of_gt hlog2_pos), Real.log_exp] at hlog_prod_pos
  have hsub := Real.log_le_sub_one_of_pos (mul_pos ht_pos hlog2_pos)
  rw [Real.log_mul (ne_of_gt ht_pos) (ne_of_gt hlog2_pos)] at hsub
  have hlt : Real.log (Real.sqrt x) ≤ Real.sqrt x * Real.log 2 := by linarith
  unfold Real.logb
  rw [hlogx]
  have heq : 2 * Real.log (Real.sqrt x) / Real.log 2 / 2 = Real.log (Real.sqrt x) / Real.log 2 := by
    field_simp [ne_of_gt hlog2_pos]
  rw [heq, div_le_iff₀ hlog2_pos]
  exact hlt

/-- **Lecomte–Tan (2021) Lemma 29:**
If finite sets indexed by `s : Finset ι` with sizes `sz r` satisfy `∑_{r ∈ s} sz r ≤ v` and
`∑_{r ∈ s} 2^{-sz r} ≤ F` with `0 < F < v`, then `|s| ≤ 4 v / log₂(v / F)`. -/
theorem lt21_lemma29_combinatorial {ι : Type*} (s : Finset ι) (sz : ι → ℕ) {v F : ℝ}
    (hF : 0 < F) (hFv : F < v)
    (hsum1 : ∑ r ∈ s, (sz r : ℝ) ≤ v)
    (hsum2 : ∑ r ∈ s, (2 : ℝ)⁻¹ ^ (sz r) ≤ F) :
    (s.card : ℝ) ≤ 4 * v / Real.logb 2 (v / F) := by
  have hv : 0 < v := hF.trans hFv
  have hratio_gt : 1 < v / F := (one_lt_div hF).mpr hFv
  have hL_pos : 0 < Real.logb 2 (v / F) := Real.logb_pos (by norm_num) hratio_gt
  let L : ℝ := Real.logb 2 (v / F)
  let s1 := s.filter (fun r => L / 2 ≤ (sz r : ℝ))
  let s2 := s.filter (fun r => ¬ (L / 2 ≤ (sz r : ℝ)))
  have hpart : s.card = s1.card + s2.card := by
    dsimp only [s1, s2]
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    symm
    calc
      ∑ x ∈ s, ((if L / 2 ≤ (sz x : ℝ) then 1 else 0) +
          (if ¬L / 2 ≤ (sz x : ℝ) then 1 else 0))
          = ∑ _x ∈ s, (1 : ℕ) :=
            Finset.sum_congr rfl fun x _ => by by_cases h : L / 2 ≤ (sz x : ℝ) <;> simp [h]
      _ = s.card := by simp
  have hs1 : (s1.card : ℝ) ≤ 2 * v / L := by
    rw [le_div_iff₀ hL_pos]
    have h1 : (s1.card : ℝ) * (L / 2) ≤ ∑ r ∈ s1, (sz r : ℝ) := by
      calc
        (s1.card : ℝ) * (L / 2) = ∑ _r ∈ s1, (L / 2) := by simp
        _ ≤ ∑ r ∈ s1, (sz r : ℝ) :=
              Finset.sum_le_sum fun r hr => (Finset.mem_filter.mp hr).2
    have h2 : ∑ r ∈ s1, (sz r : ℝ) ≤ v :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ => Nat.cast_nonneg _).trans hsum1
    linarith
  have hs2 : (s2.card : ℝ) ≤ 2 * v / L := by
    rw [le_div_iff₀ hL_pos]
    have hsqrt := sqrt_ge_half_logb2 (div_pos hv hF)
    have hterm : ∀ r ∈ s2, (L / (2 * v)) * F ≤ (2 : ℝ)⁻¹ ^ (sz r) := by
      intro r hr
      have hlt : (sz r : ℝ) < L / 2 := lt_of_not_ge (Finset.mem_filter.mp hr).2
      have hpow_ge : (2 : ℝ) ^ (-(L / 2)) ≤ (2 : ℝ)⁻¹ ^ (sz r) := by
        rw [inv_eq_one_div, one_div, inv_pow, ← Real.rpow_natCast (2 : ℝ) (sz r),
          ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hpow_eq : (2 : ℝ) ^ (-(L / 2)) = (Real.sqrt (v / F))⁻¹ := by
        have h2L : (2 : ℝ) ^ L = v / F := Real.rpow_logb (by norm_num) (by norm_num) (div_pos hv hF)
        have hhalf : (2 : ℝ) ^ (L / 2) = Real.sqrt (v / F) := by
          rw [Real.sqrt_eq_rpow, ← h2L, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          congr 1; ring
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), hhalf]
      rw [hpow_eq] at hpow_ge
      have hsq_pos : 0 < Real.sqrt (v / F) := Real.sqrt_pos.mpr (div_pos hv hF)
      have hsq_mul : Real.sqrt (v / F) * Real.sqrt (v / F) = v / F :=
        Real.mul_self_sqrt (le_of_lt (div_pos hv hF))
      have hinv_ge : (L / (2 * v)) * F ≤ (Real.sqrt (v / F))⁻¹ := by
        rw [le_inv_comm₀ (by positivity) hsq_pos]
        have heq : ((L / (2 * v)) * F)⁻¹ = (v / F) / (L / 2) := by
          field_simp [ne_of_gt hv, ne_of_gt hF, ne_of_gt hL_pos]
        rw [heq, le_div_iff₀ (by linarith : 0 < L / 2)]
        calc
          Real.sqrt (v / F) * (L / 2) ≤ Real.sqrt (v / F) * Real.sqrt (v / F) :=
            mul_le_mul_of_nonneg_left hsqrt (le_of_lt hsq_pos)
          _ = v / F := hsq_mul
      exact hinv_ge.trans hpow_ge
    have h1 : (s2.card : ℝ) * ((L / (2 * v)) * F) ≤ ∑ r ∈ s2, (2 : ℝ)⁻¹ ^ (sz r) := by
      calc
        (s2.card : ℝ) * ((L / (2 * v)) * F) = ∑ _r ∈ s2, ((L / (2 * v)) * F) := by simp
        _ ≤ ∑ r ∈ s2, (2 : ℝ)⁻¹ ^ (sz r) := Finset.sum_le_sum hterm
    have h2 : ∑ r ∈ s2, (2 : ℝ)⁻¹ ^ (sz r) ≤ F :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ => by positivity).trans hsum2
    have h3 : (s2.card : ℝ) * ((L / (2 * v)) * F) ≤ F := h1.trans h2
    have h4 : (s2.card : ℝ) * (L / (2 * v)) ≤ 1 := by
      have : ((s2.card : ℝ) * (L / (2 * v))) * F ≤ 1 * F := by linarith
      exact le_of_mul_le_mul_right this hF
    have h5 : (s2.card : ℝ) * L / (2 * v) ≤ 1 := by
      simpa [mul_div_assoc] using h4
    exact (div_le_one (by positivity : 0 < 2 * v)).mp h5
  have hcast : (s.card : ℝ) = (s1.card : ℝ) + (s2.card : ℝ) := by exact_mod_cast hpart
  rw [hcast]
  have hsum_eq : 2 * v / L + 2 * v / L = 4 * v / L := by ring
  linarith

/-! ## Section 3: Fourier Concentration Calculus, `Fact 3`, and Repaired `Fact 4` -/

/-- A real function `g` on `{0, 1}^n` is `ε`-concentrated on Fourier coefficient family `𝒮` if
`∑_{S ∉ 𝒮} ĝ(S)² ≤ ε`. -/
def IsFourierConcentrated {n : ℕ} (g : (Fin n → Bool) → ℝ)
    (𝒮 : Finset (Finset (Fin n))) (ε : ℝ) : Prop :=
  ∑ S ∈ 𝒮ᶜ, (fourierCoeff g S) ^ 2 ≤ ε

/-- A real function `g` is `ε`-concentrated on at most `M` Fourier coefficients. -/
def IsFourierConcentratedOn {n : ℕ} (g : (Fin n → Bool) → ℝ) (M ε : ℝ) : Prop :=
  ∃ 𝒮 : Finset (Finset (Fin n)), (𝒮.card : ℝ) ≤ M ∧ IsFourierConcentrated g 𝒮 ε

/-- Monotonicity of `IsFourierConcentratedOn` in both `M` and `ε`. -/
theorem IsFourierConcentratedOn.mono {n : ℕ} {g : (Fin n → Bool) → ℝ} {M₁ M₂ ε₁ ε₂ : ℝ}
    (h : IsFourierConcentratedOn g M₁ ε₁) (hM : M₁ ≤ M₂) (hε : ε₁ ≤ ε₂) :
    IsFourierConcentratedOn g M₂ ε₂ := by
  obtain ⟨𝒮, hcard, hconc⟩ := h
  exact ⟨𝒮, hcard.trans hM, hconc.trans hε⟩

/-- **Subset-Localized `Fact 3` (O'Donnell Exercise 3.16):**
If `∑_{S ∈ ℱ} |ĝ(S)| ≤ M` (`0 ≤ M`) and `0 < ε`, there exists `𝒮 ⊆ ℱ` with `|𝒮| ≤ M² / ε` and
`∑_{S ∈ ℱ \ 𝒮} ĝ(S)² ≤ ε`. -/
theorem fact3_subset_one_norm_concentration {n : ℕ} (g : (Fin n → Bool) → ℝ)
    (ℱ : Finset (Finset (Fin n))) {M ε : ℝ} (hM0 : 0 ≤ M) (hε : 0 < ε)
    (hL1 : ∑ S ∈ ℱ, |fourierCoeff g S| ≤ M) :
    ∃ 𝒮 : Finset (Finset (Fin n)),
      𝒮 ⊆ ℱ ∧ (𝒮.card : ℝ) ≤ M ^ 2 / ε ∧
      ∑ S ∈ ℱ \ 𝒮, (fourierCoeff g S) ^ 2 ≤ ε := by
  classical
  by_cases hM : M = 0
  · refine ⟨∅, Finset.empty_subset _, by rw [hM]; simp, ?_⟩
    rw [Finset.sdiff_empty]
    have hzero : ∀ S ∈ ℱ, fourierCoeff g S = 0 := by
      intro S hS
      have hle : |fourierCoeff g S| ≤ 0 := by
        calc
          |fourierCoeff g S| ≤ ∑ T ∈ ℱ, |fourierCoeff g T| :=
            Finset.single_le_sum (f := fun T => |fourierCoeff g T|) (fun _ _ => abs_nonneg _) hS
          _ ≤ 0 := hM ▸ hL1
      exact abs_nonpos_iff.mp hle
    have hsum0 : ∑ S ∈ ℱ, (fourierCoeff g S) ^ 2 = 0 :=
      Finset.sum_eq_zero fun S hS => by rw [hzero S hS, zero_pow (by norm_num)]
    rw [hsum0]; exact le_of_lt hε
  · have hMpos : 0 < M := lt_of_le_of_ne hM0 (Ne.symm hM)
    let τ : ℝ := ε / M
    have hτpos : 0 < τ := div_pos hε hMpos
    let 𝒮 := ℱ.filter (fun S => τ ≤ |fourierCoeff g S|)
    refine ⟨𝒮, Finset.filter_subset _ _, ?_, ?_⟩
    · have hcard_mul : (𝒮.card : ℝ) * τ ≤ M := by
        calc
          (𝒮.card : ℝ) * τ = ∑ _S ∈ 𝒮, τ := by simp
          _ ≤ ∑ S ∈ 𝒮, |fourierCoeff g S| :=
                Finset.sum_le_sum fun S hS => (Finset.mem_filter.mp hS).2
          _ ≤ ∑ S ∈ ℱ, |fourierCoeff g S| :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  fun _ _ _ => abs_nonneg _
          _ ≤ M := hL1
      rw [le_div_iff₀ hε]
      have h1 : (𝒮.card : ℝ) * (ε / M) * M ≤ M * M :=
        mul_le_mul_of_nonneg_right hcard_mul hM0
      have heq : (𝒮.card : ℝ) * (ε / M) * M = (𝒮.card : ℝ) * ε := by field_simp [ne_of_gt hMpos]
      rw [heq, ← sq] at h1
      exact h1
    · calc
        ∑ S ∈ ℱ \ 𝒮, (fourierCoeff g S) ^ 2
            = ∑ S ∈ ℱ \ 𝒮, |fourierCoeff g S| * |fourierCoeff g S| := by
              apply Finset.sum_congr rfl; intro S _; rw [sq, abs_mul_abs_self]
        _ ≤ ∑ S ∈ ℱ \ 𝒮, τ * |fourierCoeff g S| := by
              apply Finset.sum_le_sum; intro S hS
              have hnot : ¬ (τ ≤ |fourierCoeff g S|) := by
                intro hge
                exact (Finset.mem_sdiff.mp hS).2
                  (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hS).1, hge⟩)
              exact mul_le_mul_of_nonneg_right (le_of_lt (lt_of_not_ge hnot)) (abs_nonneg _)
        _ = τ * ∑ S ∈ ℱ \ 𝒮, |fourierCoeff g S| := (Finset.mul_sum _ _ _).symm
        _ ≤ τ * ∑ S ∈ ℱ, |fourierCoeff g S| :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => abs_nonneg _)
                (le_of_lt hτpos)
        _ ≤ τ * M := mul_le_mul_of_nonneg_left hL1 (le_of_lt hτpos)
        _ = ε := by dsimp only [τ]; field_simp [ne_of_gt hMpos]

/-- **Lecomte–Tan (2021) Fact 3 (Full-Spectrum `L₁` Implies Concentration):**
If `∑_S |ĝ(S)| ≤ M` (`0 ≤ M`) and `0 < ε`, then `g` is `ε`-concentrated on `M² / ε` coefficients. -/
theorem lt21_fact3_one_norm_concentration {n : ℕ} (g : (Fin n → Bool) → ℝ) {M ε : ℝ}
    (hM0 : 0 ≤ M) (hε : 0 < ε) (hL1 : ∑ S : Finset (Fin n), |fourierCoeff g S| ≤ M) :
    IsFourierConcentratedOn g (M ^ 2 / ε) ε := by
  obtain ⟨𝒮, _, hcard, htail⟩ := fact3_subset_one_norm_concentration g Finset.univ hM0 hε hL1
  refine ⟨𝒮, hcard, ?_⟩
  unfold IsFourierConcentrated
  have hce : 𝒮ᶜ = Finset.univ \ 𝒮 := by ext S; simp
  rwa [hce]

/-- Parseval identity for the difference of two real functions on `{0, 1}^n`. -/
theorem parseval_sub {n : ℕ} (g₁ g₂ : (Fin n → Bool) → ℝ) :
    ∑ S : Finset (Fin n), (fourierCoeff g₁ S - fourierCoeff g₂ S) ^ 2 =
      (2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, (g₁ x - g₂ x) ^ 2 := by
  have hlin : ∀ S : Finset (Fin n),
      fourierCoeff (fun x => g₁ x - g₂ x) S = fourierCoeff g₁ S - fourierCoeff g₂ S := by
    intro S
    unfold fourierCoeff
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, mul_sub]
  simp_rw [← hlin]
  exact (parseval_identity (fun x => g₁ x - g₂ x)).symm

/-- Exact `L₂` distance for `{0, 1}` encodings equals `disagreeProb f g`. -/
theorem parseval_sub_bool01 {n : ℕ} (f g : (Fin n → Bool) → Bool) :
    ∑ S : Finset (Fin n), (fourierCoeff (bool01 f) S - fourierCoeff (bool01 g) S) ^ 2 =
      disagreeProb f g := by
  rw [parseval_sub]
  unfold disagreeProb
  congr 1
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl; intro x _
  unfold bool01
  cases f x <;> cases g x <;> norm_num

/-- Exact `L₂` distance for `{±1}` encodings equals `4 * disagreeProb f g`. -/
theorem parseval_sub_pm1 {n : ℕ} (f g : (Fin n → Bool) → Bool) :
    ∑ S : Finset (Fin n), (fourierCoeff (pm1 f) S - fourierCoeff (pm1 g) S) ^ 2 =
      4 * disagreeProb f g := by
  rw [parseval_sub]
  unfold disagreeProb
  have hsum : ∑ x : Fin n → Bool, (pm1 f x - pm1 g x) ^ 2 =
      4 * ((Finset.univ.filter (fun x : Fin n → Bool => f x ≠ g x)).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _
    unfold pm1 boolSign
    cases f x <;> cases g x <;> norm_num
  rw [hsum]; ring

/-- **Lecomte–Tan (2021) Fact 4 (`{0, 1}` Convention, Exact `2(ε₁ + ε₂)`):**
If `disagreeProb f g ≤ ε₁` and `bool01 g` is `ε₂`-concentrated on `𝒮`, then `bool01 f` is
`2 * (ε₁ + ε₂)`-concentrated on `𝒮`. -/
theorem lt21_fact4_zeroOne {n : ℕ} {f g : (Fin n → Bool) → Bool}
    {𝒮 : Finset (Finset (Fin n))} {ε₁ ε₂ : ℝ}
    (happrox : disagreeProb f g ≤ ε₁) (hconc : IsFourierConcentrated (bool01 g) 𝒮 ε₂) :
    IsFourierConcentrated (bool01 f) 𝒮 (2 * (ε₁ + ε₂)) := by
  unfold IsFourierConcentrated at hconc ⊢
  calc
    ∑ S ∈ 𝒮ᶜ, (fourierCoeff (bool01 f) S) ^ 2
        ≤ ∑ S ∈ 𝒮ᶜ, (2 * (fourierCoeff (bool01 f) S - fourierCoeff (bool01 g) S) ^ 2 +
            2 * (fourierCoeff (bool01 g) S) ^ 2) := by
          apply Finset.sum_le_sum; intro S _
          nlinarith [sq_nonneg ((fourierCoeff (bool01 f) S - fourierCoeff (bool01 g) S) -
            fourierCoeff (bool01 g) S)]
    _ = 2 * (∑ S ∈ 𝒮ᶜ, (fourierCoeff (bool01 f) S - fourierCoeff (bool01 g) S) ^ 2) +
          2 * (∑ S ∈ 𝒮ᶜ, (fourierCoeff (bool01 g) S) ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 2 * (∑ S : Finset (Fin n), (fourierCoeff (bool01 f) S - fourierCoeff (bool01 g) S) ^ 2) +
          2 * ε₂ := by
          have hsub : ∑ S ∈ 𝒮ᶜ, (fourierCoeff (bool01 f) S - fourierCoeff (bool01 g) S) ^ 2 ≤
              ∑ S : Finset (Fin n), (fourierCoeff (bool01 f) S - fourierCoeff (bool01 g) S) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
          linarith
    _ = 2 * disagreeProb f g + 2 * ε₂ := by rw [parseval_sub_bool01]
    _ ≤ 2 * (ε₁ + ε₂) := by linarith

/-- **Repaired `Fact 4` (`{±1}` Convention, Exact Factor-4 `2(4 ε₁ + ε₂)`):**
Over `{±1}`, `𝔼[(pm1 f - pm1 g)²] = 4 Pr[f ≠ g]`, so `pm1 f` is `2 * (4 * ε₁ + ε₂)`-concentrated
on `𝒮`. -/
theorem lt21_fact4_pm1 {n : ℕ} {f g : (Fin n → Bool) → Bool}
    {𝒮 : Finset (Finset (Fin n))} {ε₁ ε₂ : ℝ}
    (happrox : disagreeProb f g ≤ ε₁) (hconc : IsFourierConcentrated (pm1 g) 𝒮 ε₂) :
    IsFourierConcentrated (pm1 f) 𝒮 (2 * (4 * ε₁ + ε₂)) := by
  unfold IsFourierConcentrated at hconc ⊢
  calc
    ∑ S ∈ 𝒮ᶜ, (fourierCoeff (pm1 f) S) ^ 2
        ≤ ∑ S ∈ 𝒮ᶜ, (2 * (fourierCoeff (pm1 f) S - fourierCoeff (pm1 g) S) ^ 2 +
            2 * (fourierCoeff (pm1 g) S) ^ 2) := by
          apply Finset.sum_le_sum; intro S _
          nlinarith [sq_nonneg ((fourierCoeff (pm1 f) S - fourierCoeff (pm1 g) S) -
            fourierCoeff (pm1 g) S)]
    _ = 2 * (∑ S ∈ 𝒮ᶜ, (fourierCoeff (pm1 f) S - fourierCoeff (pm1 g) S) ^ 2) +
          2 * (∑ S ∈ 𝒮ᶜ, (fourierCoeff (pm1 g) S) ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 2 * (∑ S : Finset (Fin n), (fourierCoeff (pm1 f) S - fourierCoeff (pm1 g) S) ^ 2) +
          2 * ε₂ := by
          have hsub : ∑ S ∈ 𝒮ᶜ, (fourierCoeff (pm1 f) S - fourierCoeff (pm1 g) S) ^ 2 ≤
              ∑ S : Finset (Fin n), (fourierCoeff (pm1 f) S - fourierCoeff (pm1 g) S) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
          linarith
    _ = 2 * (4 * disagreeProb f g) + 2 * ε₂ := by rw [parseval_sub_pm1]
    _ ≤ 2 * (4 * ε₁ + ε₂) := by linarith

/-- **Explicit `{0, 1}` → `{±1}` Concentration Bridge:**
If `bool01 f` is `ε`-concentrated on `𝒮`, then `pm1 f` is `(4 * ε)`-concentrated on `insert ∅ 𝒮`. -/
theorem zeroOne_to_pm1_concentration_bridge {n : ℕ} {f : (Fin n → Bool) → Bool}
    {𝒮 : Finset (Finset (Fin n))} {ε : ℝ}
    (h : IsFourierConcentrated (bool01 f) 𝒮 ε) :
    IsFourierConcentrated (pm1 f) (insert ∅ 𝒮) (4 * ε) := by
  unfold IsFourierConcentrated at h ⊢
  have hsub : (insert (∅ : Finset (Fin n)) 𝒮)ᶜ ⊆ 𝒮ᶜ := by
    intro S hS
    simp only [Finset.mem_compl, Finset.mem_insert, not_or] at hS ⊢
    exact hS.2
  have hterm : ∀ S ∈ (insert (∅ : Finset (Fin n)) 𝒮)ᶜ,
      (fourierCoeff (pm1 f) S) ^ 2 = 4 * (fourierCoeff (bool01 f) S) ^ 2 := by
    intro S hS
    have hne : S ≠ ∅ := by
      simp only [Finset.mem_compl, Finset.mem_insert, not_or] at hS
      exact hS.1
    rw [fourierCoeff_pm1_eq_neg_two_mul_bool01 f hne]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _).trans h) (by norm_num)

/-- **Explicit `{±1}` → `{0, 1}` Concentration Bridge:**
If `pm1 f` is `ε`-concentrated on `𝒮`, then `bool01 f` is `(ε / 4)`-concentrated on `insert ∅ 𝒮`. -/
theorem pm1_to_zeroOne_concentration_bridge {n : ℕ} {f : (Fin n → Bool) → Bool}
    {𝒮 : Finset (Finset (Fin n))} {ε : ℝ}
    (h : IsFourierConcentrated (pm1 f) 𝒮 ε) :
    IsFourierConcentrated (bool01 f) (insert ∅ 𝒮) (ε / 4) := by
  unfold IsFourierConcentrated at h ⊢
  have hsub : (insert (∅ : Finset (Fin n)) 𝒮)ᶜ ⊆ 𝒮ᶜ := by
    intro S hS
    simp only [Finset.mem_compl, Finset.mem_insert, not_or] at hS ⊢
    exact hS.2
  have hterm : ∀ S ∈ (insert (∅ : Finset (Fin n)) 𝒮)ᶜ,
      (fourierCoeff (bool01 f) S) ^ 2 = (1 / 4 : ℝ) * (fourierCoeff (pm1 f) S) ^ 2 := by
    intro S hS
    have hne : S ≠ ∅ := by
      simp only [Finset.mem_compl, Finset.mem_insert, not_or] at hS
      exact hS.1
    rw [fourierCoeff_pm1_eq_neg_two_mul_bool01 f hne]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hle := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _).trans h
  linarith

/-- Coefficient-count bridge: `bool01 f` being `(ε / 4)`-concentrated on `M` coefficients implies
`pm1 f` is `ε`-concentrated on `M + 1` coefficients. -/
theorem zeroOne_to_pm1_concentratedOn {n : ℕ} {f : (Fin n → Bool) → Bool} {M ε : ℝ}
    (h : IsFourierConcentratedOn (bool01 f) M (ε / 4)) :
    IsFourierConcentratedOn (pm1 f) (M + 1) ε := by
  obtain ⟨𝒮, hcard, hconc⟩ := h
  refine ⟨insert ∅ 𝒮, ?_, ?_⟩
  · have h1 : ((insert (∅ : Finset (Fin n)) 𝒮).card : ℝ) ≤ (𝒮.card : ℝ) + 1 := by
      exact_mod_cast Finset.card_insert_le ∅ 𝒮
    linarith
  · simpa [show 4 * (ε / 4) = ε by ring] using zeroOne_to_pm1_concentration_bridge hconc

/-- Constant Boolean functions are `0`-concentrated on `{∅}` in both `{0, 1}` and `{±1}` forms. -/
theorem const_bool_fourierConcentrated {n : ℕ} (b : Bool) :
    IsFourierConcentrated (bool01 (fun _ : Fin n → Bool => b)) {∅} 0 ∧
    IsFourierConcentrated (pm1 (fun _ : Fin n → Bool => b)) {∅} 0 := by
  have hconst : ∀ (c : ℝ), IsFourierConcentrated (fun _ : Fin n → Bool => c) {∅} 0 := by
    intro c
    unfold IsFourierConcentrated
    have h0 : ∑ S ∈ ({∅} : Finset (Finset (Fin n)))ᶜ,
        (fourierCoeff (fun _ : Fin n → Bool => c) S) ^ 2 = 0 := by
      apply Finset.sum_eq_zero; intro S hS
      have hne : S ≠ ∅ := by simpa using hS
      unfold fourierCoeff
      rw [← Finset.mul_sum, sum_fourierChar S, ite_eq_right hne]
      ring
    linarith
  exact ⟨hconst (if b then 1 else 0), hconst (boolSign b)⟩

/-- **Formal Refutation of Naive `2(ε₁ + ε₂)` over `{±1}` (`AND_2` Counterexample):**
For `f(x) = x_0 ∧ x_1` and `g(x) = false` on `n = 2` variables with `𝒮 = {∅}`:
`disagreeProb f g = 1/4`, `pm1 g` is `0`-concentrated on `{∅}`, yet `pm1 f` has outside Fourier
weight `3/4 > 1/2 = 2 * (1/4 + 0)` (whereas `3/4 ≤ 2 * (4 * (1/4) + 0) = 2` and `bool01 f` has
outside weight `3/16 ≤ 1/2`). -/
theorem fact4_pm1_naive_factor_refutation :
    let f : (Fin 2 → Bool) → Bool := fun x => x 0 && x 1
    let g : (Fin 2 → Bool) → Bool := fun _ => false
    disagreeProb f g = 1 / 4 ∧
    IsFourierConcentrated (pm1 g) {∅} 0 ∧
    (∑ S ∈ ({∅} : Finset (Finset (Fin 2)))ᶜ, (fourierCoeff (pm1 f) S) ^ 2 = 3 / 4) ∧
    (2 * (disagreeProb f g + 0) <
      ∑ S ∈ ({∅} : Finset (Finset (Fin 2)))ᶜ, (fourierCoeff (pm1 f) S) ^ 2) := by
  intro f g
  have hacc : acceptProb f = 1 / 4 := by
    unfold acceptProb
    have hcard : (Finset.univ.filter (fun x : Fin 2 → Bool => f x = true)).card = 1 := by decide
    rw [hcard]; norm_num
  have hdis : disagreeProb f g = 1 / 4 := by
    unfold disagreeProb
    have hcard : (Finset.univ.filter (fun x : Fin 2 → Bool => f x ≠ g x)).card = 1 := by decide
    rw [hcard]; norm_num
  have hpars : ∑ S : Finset (Fin 2), (fourierCoeff (pm1 f) S) ^ 2 = 1 := by
    rw [← parseval_identity]
    have hsq : ∀ x : Fin 2 → Bool, (pm1 f x) ^ 2 = 1 := fun x => by
      unfold pm1 boolSign; cases f x <;> norm_num
    simp_rw [hsq]
    rw [Finset.sum_const, Finset.card_univ, card_boolFun, nsmul_eq_mul, mul_one]
    norm_num
  have hemp : fourierCoeff (pm1 f) ∅ = 1 / 2 := by
    rw [fourierCoeff_pm1_empty, hacc]; norm_num
  have hcompl :
      ∑ S ∈ ({∅} : Finset (Finset (Fin 2)))ᶜ, (fourierCoeff (pm1 f) S) ^ 2 = 3 / 4 := by
    have hsplit : (fourierCoeff (pm1 f) ∅) ^ 2 +
        ∑ S ∈ ({∅} : Finset (Finset (Fin 2)))ᶜ, (fourierCoeff (pm1 f) S) ^ 2 =
        ∑ S : Finset (Fin 2), (fourierCoeff (pm1 f) S) ^ 2 := by
      have h := Finset.add_sum_erase (Finset.univ : Finset (Finset (Fin 2)))
        (fun S => (fourierCoeff (pm1 f) S) ^ 2) (Finset.mem_univ (∅ : Finset (Fin 2)))
      have heq : (Finset.univ : Finset (Finset (Fin 2))).erase ∅ = ({∅} : Finset (Finset (Fin 2)))ᶜ := by
        ext S; simp
      rwa [heq] at h
    rw [hemp, hpars] at hsplit
    linarith
  exact ⟨hdis, (const_bool_fourierConcentrated false).2, hcompl, by linarith⟩

/-! ## Section 4: Width Truncation (`Fact 5`, Bridging `Boppana97DNFInfluenceBoundCore`) -/

/-- Truncated DNF retaining only terms of variable-width at most `w`. -/
def dnfTruncateWidth {n : ℕ} (F : DNF n) (w : ℕ) : DNF n :=
  F.filter (fun T => decide (T.vars.card ≤ w))

/-- **Lecomte–Tan (2021) Fact 5 (Parametric Width Truncation, Unified with Boppana 1997):**
Dropping terms with more than `w` distinct variables yields `Fshort = dnfTruncateWidth F w` with
`hasVarWidth w`, length `≤ F.length`, read `≤ k`, `disagreeProb F Fshort ≤ F.length * 2^{-(w+1)}`,
and simultaneously `avgSens F ≤ w + F.length * (w + 1) * 2^{-w}` via `boppana97_dnf_truncate_bound`. -/
theorem lt21_fact5_width_truncation {n w k : ℕ} (F : DNF n) (hread : dnfHasRead F k) :
    let Fshort := dnfTruncateWidth F w
    Fshort.hasVarWidth w ∧
    Fshort.length ≤ F.length ∧
    dnfHasRead Fshort k ∧
    disagreeProb F.eval Fshort.eval ≤ (F.length : ℝ) * (2 : ℝ)⁻¹ ^ (w + 1) ∧
    avgSens F.eval ≤ (w : ℝ) + (F.length : ℝ) * ((w + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ w := by
  let Fshort := dnfTruncateWidth F w
  have hw : Fshort.hasVarWidth w := fun T hT => of_decide_eq_true (List.mem_filter.mp hT).2
  have hlen : Fshort.length ≤ F.length := List.length_filter_le _ _
  have hr : dnfHasRead Fshort k := dnfHasRead_filter hread _
  have hdis : disagreeProb F.eval Fshort.eval ≤ (F.length : ℝ) * (2 : ℝ)⁻¹ ^ (w + 1) := by
    let Flong := F.filter (fun T => decide (w < T.vars.card))
    have hsub : Finset.univ.filter (fun x : Fin n → Bool => F.eval x ≠ Fshort.eval x) ⊆
        (Finset.univ : Finset (Fin Flong.length)).biUnion (fun j =>
          Finset.univ.filter (fun x : Fin n → Bool => Term.eval x (Flong.get j) = true)) := by
      intro x hx
      have hne := (Finset.mem_filter.mp hx).2
      have hFx : F.eval x = true := by
        by_contra hnf
        have hFf : F.eval x = false := Bool.eq_false_iff.mpr hnf
        have hSf : Fshort.eval x = false := by
          unfold DNF.eval
          apply List.any_eq_false.mpr; intro T hT
          exact List.any_eq_false.mp hFf T (List.mem_filter.mp hT).1
        exact hne (hFf.trans hSf.symm)
      obtain ⟨T, hTF, hTx⟩ := List.any_eq_true.mp hFx
      have hgt : w < T.vars.card := by
        by_contra hle
        have hmem : T ∈ Fshort := List.mem_filter.mpr ⟨hTF, decide_eq_true (Nat.le_of_not_lt hle)⟩
        have hSt : Fshort.eval x = true := List.any_eq_true.mpr ⟨T, hmem, hTx⟩
        exact hne (hFx.trans hSt.symm)
      have hTl : T ∈ Flong := List.mem_filter.mpr ⟨hTF, decide_eq_true hgt⟩
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hTl
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hTx⟩⟩
    have hcard : (Finset.univ.filter (fun x : Fin n → Bool => F.eval x ≠ Fshort.eval x)).card ≤
        ∑ j : Fin Flong.length,
          (Finset.univ.filter (fun x : Fin n → Bool => Term.eval x (Flong.get j) = true)).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hcardR :
        ((Finset.univ.filter (fun x : Fin n → Bool => F.eval x ≠ Fshort.eval x)).card : ℝ) ≤
          ∑ j : Fin Flong.length,
            ((Finset.univ.filter (fun x : Fin n → Bool =>
              Term.eval x (Flong.get j) = true)).card : ℝ) := by
      rw [← Nat.cast_sum]; exact_mod_cast hcard
    unfold disagreeProb
    calc
      (2 : ℝ)⁻¹ ^ n *
          ((Finset.univ.filter (fun x : Fin n → Bool => F.eval x ≠ Fshort.eval x)).card : ℝ)
          ≤ (2 : ℝ)⁻¹ ^ n * ∑ j : Fin Flong.length,
              ((Finset.univ.filter (fun x : Fin n → Bool =>
                Term.eval x (Flong.get j) = true)).card : ℝ) := by gcongr
      _ = ∑ j : Fin Flong.length, acceptProb (fun x => Term.eval x (Flong.get j)) := by
            rw [Finset.mul_sum]; rfl
      _ ≤ ∑ j : Fin Flong.length, (2 : ℝ)⁻¹ ^ (Flong.get j).vars.card :=
            Finset.sum_le_sum fun j _ => term_acceptProb_le (Flong.get j)
      _ ≤ ∑ _j : Fin Flong.length, (2 : ℝ)⁻¹ ^ (w + 1) := by
            apply Finset.sum_le_sum; intro j _
            have hgt : w + 1 ≤ (Flong.get j).vars.card :=
              Nat.succ_le_of_lt (of_decide_eq_true (List.mem_filter.mp (List.get_mem Flong j)).2)
            exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hgt
      _ = (Flong.length : ℝ) * (2 : ℝ)⁻¹ ^ (w + 1) := by simp
      _ ≤ (F.length : ℝ) * (2 : ℝ)⁻¹ ^ (w + 1) := by
            have hfl : (Flong.length : ℝ) ≤ (F.length : ℝ) := by
              exact_mod_cast List.length_filter_le _ _
            gcongr
  exact ⟨hw, hlen, hr, hdis, boppana97_dnf_truncate_bound F w⟩

/-- **`Fact 5` (`ε`-Approximation Corollary):**
For any size-`s` (`F.length ≤ s`, `1 ≤ s`) read-`k` DNF and `0 < ε`, setting
`w ≥ Nat.ceil (Real.logb 2 (s / ε))` ensures `disagreeProb F.eval (dnfTruncateWidth F w).eval ≤ ε`. -/
theorem lt21_fact5_eps_approx {n s k w : ℕ} (F : DNF n) (hs : 1 ≤ s) (hF : F.length ≤ s)
    (hread : dnfHasRead F k) {ε : ℝ} (hε : 0 < ε) (hw : Real.logb 2 ((s : ℝ) / ε) ≤ (w : ℝ)) :
    disagreeProb F.eval (dnfTruncateWidth F w).eval ≤ ε := by
  have h5 := (lt21_fact5_width_truncation (w := w) F hread).2.2.2.1
  have hspos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hpow : (s : ℝ) / ε ≤ (2 : ℝ) ^ w := by
    calc
      (s : ℝ) / ε = (2 : ℝ) ^ Real.logb 2 ((s : ℝ) / ε) :=
        (Real.rpow_logb (by norm_num) (by norm_num) (div_pos hspos hε)).symm
      _ ≤ (2 : ℝ) ^ (w : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hw
      _ = (2 : ℝ) ^ w := Real.rpow_natCast 2 w
  have h2w_pos : (0 : ℝ) < (2 : ℝ) ^ w := by positivity
  have hinv : (s : ℝ) * (2 : ℝ)⁻¹ ^ (w + 1) ≤ ε / 2 := by
    rw [pow_succ, inv_pow]
    have h1 : (s : ℝ) ≤ ε * (2 : ℝ) ^ w := by linarith [(div_le_iff₀ hε).mp hpow]
    have h2 : (s : ℝ) * ((2 : ℝ) ^ w)⁻¹ ≤ ε := by
      rw [← div_eq_mul_inv, div_le_iff₀ h2w_pos]; exact h1
    linarith
  have hFl : (F.length : ℝ) ≤ (s : ℝ) := by exact_mod_cast hF
  calc
    disagreeProb F.eval (dnfTruncateWidth F w).eval
        ≤ (F.length : ℝ) * (2 : ℝ)⁻¹ ^ (w + 1) := h5
    _ ≤ (s : ℝ) * (2 : ℝ)⁻¹ ^ (w + 1) := by gcongr
    _ ≤ ε / 2 := hinv
    _ ≤ ε := by linarith

/-! ## Section 5: Switching Criticality and Zero-Black-Box `Fact 6` (`C = 32`) -/

/-- **DNF Criticality Bridge (`Boppana97` → `Rossman19`):**
Every variable-width-`w` DNF `F` satisfies `IsCritical F.eval (max 1 (16 * w))`, guarding `w = 0`
via `max 1` and passing through `dnfNormalize` to match `hastad_switching_lemma_rp`. -/
theorem dnf_isCritical_max_one_16w {n w : ℕ} (F : DNF n) (hw : F.hasVarWidth w) :
    IsCritical F.eval (max 1 (16 * (w : ℝ))) := by
  let Fn := dnfNormalize F
  have hFn_eval : Fn.eval = F.eval := funext (dnfNormalize_eval F)
  have hFn_w : Fn.hasWidth w := dnfNormalize_hasWidth hw
  rw [← hFn_eval]
  refine ⟨le_max_left 1 _, fun p hp0 hp1 t => ?_⟩
  by_cases hp12 : p ≤ 1 / 2
  · have hdt_le : ∀ ρ : Restriction n, dtDepth (restrictBool Fn.eval ρ) ≤ (cdt Fn ρ).depth := by
      intro ρ
      exact dtDepth_le_of_eval (funext (cdt_eval Fn ρ))
    have hmono :
        restrictProb p (fun ρ => t ≤ dtDepth (restrictBool Fn.eval ρ)) ≤
          restrictProb p (fun ρ => t ≤ (cdt Fn ρ).depth) :=
      restrictProb_mono hp0 hp1 fun ρ h => h.trans (hdt_le ρ)
    have hsum_eq :
        restrictProb p (fun ρ => t ≤ (cdt Fn ρ).depth) =
          ∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => t ≤ (cdt Fn ρ).depth),
            restrictPMF p ρ := by
      classical
      unfold restrictProb
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro ρ _
      by_cases h : t ≤ (cdt Fn ρ).depth <;> simp [h]
    have hsw := hastad_switching_lemma_rp Fn hFn_w hp0 hp12 (t := t)
    have hbase : 16 * (w : ℝ) * p ≤ p * max 1 (16 * (w : ℝ)) := by
      have hm : 16 * (w : ℝ) ≤ max 1 (16 * (w : ℝ)) := le_max_right _ _
      nlinarith
    calc
      restrictProb p (fun ρ => t ≤ dtDepth (restrictBool Fn.eval ρ))
          ≤ restrictProb p (fun ρ => t ≤ (cdt Fn ρ).depth) := hmono
      _ = ∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => t ≤ (cdt Fn ρ).depth),
            restrictPMF p ρ := hsum_eq
      _ ≤ (16 * (w : ℝ) * p) ^ t := hsw
      _ ≤ (p * max 1 (16 * (w : ℝ))) ^ t :=
            pow_le_pow_left₀ (by positivity) hbase t
  · have hp_gt : 1 / 2 < p := lt_of_not_ge hp12
    by_cases hw0 : w = 0
    · subst hw0
      by_cases ht0 : t = 0
      · subst ht0
        simp only [pow_zero]
        exact restrictProb_le_one hp0 hp1 _
      · have hconst : ∀ ρ : Restriction n, dtDepth (restrictBool Fn.eval ρ) = 0 := by
          intro ρ
          have hle : dtDepth (restrictBool Fn.eval ρ) ≤ (cdt Fn ρ).depth :=
            dtDepth_le_of_eval (funext (cdt_eval Fn ρ))
          have hc0 : (cdt Fn ρ).depth = 0 := by
            unfold cdt
            cases numFree ρ with
            | zero =>
                simp only [buildCDT]
                cases Fn.find? (fun T => !(termIsDead ρ T)) with
                | none => rfl
                | some T => by_cases h : (termLiveVars ρ T).isEmpty <;> simp [h, DTree.depth]
            | succ _ =>
                simp only [buildCDT]
                cases hf : Fn.find? (fun T => !(termIsDead ρ T)) with
                | none => rfl
                | some T =>
                    have hT0 : T = [] := List.eq_nil_of_length_eq_zero
                      (Nat.eq_zero_of_le_zero (hFn_w T (List.mem_of_find?_eq_some hf)))
                    simp [hT0, termLiveVars, DTree.depth]
          omega
        have hzero : restrictProb p (fun ρ => t ≤ dtDepth (restrictBool Fn.eval ρ)) = 0 := by
          classical
          unfold restrictProb
          apply Finset.sum_eq_zero; intro ρ _
          have hnt : ¬ (t ≤ dtDepth (restrictBool Fn.eval ρ)) := by rw [hconst ρ]; omega
          simp [hnt]
        rw [hzero]
        positivity
    · have hw1 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hw0
      have hge1 : 1 ≤ p * max 1 (16 * (w : ℝ)) := by
        have hm : 16 * (w : ℝ) ≤ max 1 (16 * (w : ℝ)) := le_max_right _ _
        nlinarith
      exact (restrictProb_le_one hp0 hp1 _).trans (one_le_pow₀ hge1)

/-- **Rossman Theorem 14(4) Exponential Fourier Degree Tail for Variable-Width-`w` DNFs:**
`W^{≥ k}[pm1 F] ≤ 2 exp(-k / (e · max(1, 16 w)))`. -/
theorem lt21_fact6_fourier_tail_lmn {n w : ℕ} (F : DNF n) (hw : F.hasVarWidth w) (k : ℕ) :
    fourierTailWeightGe F.eval k ≤
      2 * Real.exp (-(k : ℝ) / (Real.exp 1 * max 1 (16 * (w : ℝ)))) :=
  (rossman19_theorem14_fourier_tail_lmn (dnf_isCritical_max_one_16w F hw) k).1

/-- Numeric verification `Real.exp 1 * Real.log 2 < 2` (yielding explicit `C = 32` in `Fact 6`). -/
theorem exp_one_mul_log_two_lt_two : Real.exp 1 * Real.log 2 < 2 := by
  have he : Real.exp 1 < 272 / 100 := by have := Real.exp_one_lt_d9; linarith
  have hl : Real.log 2 < 70 / 100 := by have := Real.log_two_lt_d9; linarith
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  nlinarith

/-- **Lecomte–Tan (2021) Fact 6 (`{0, 1}` Form with Explicit Constant `C = 32`):**
For every variable-width-`w` DNF `F` (`1 ≤ w`) and every `0 < ε ≤ 1`, letting
`D = ⌊32 w log₂(3 / ε)⌋`, the `{0, 1}` Fourier weight above degree `D` is at most `ε / 3`. -/
theorem lt21_fact6_zeroOne_degree_concentration {n w : ℕ} (F : DNF n) (hw : F.hasVarWidth w)
    (hw1 : 1 ≤ w) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let D := Nat.floor (32 * (w : ℝ) * Real.logb 2 (3 / ε))
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => D < S.card),
        (fourierCoeff (bool01 F.eval) S) ^ 2 ≤ ε / 3 := by
  intro D
  have hwR : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw1
  have hmax_eq : max (1 : ℝ) (16 * (w : ℝ)) = 16 * (w : ℝ) := max_eq_right (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3e_gt1 : 1 < 3 / ε := by rw [one_lt_div hε0]; linarith
  have hlog_pos : 0 < Real.log (3 / ε) := Real.log_pos h3e_gt1
  have hD_ge : 32 * (w : ℝ) * Real.logb 2 (3 / ε) ≤ ((D + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact le_of_lt (Nat.lt_floor_add_one (32 * (w : ℝ) * Real.logb 2 (3 / ε)))
  -- Relate `{0, 1}` tail above `D` (= `≥ D + 1 ≥ 1`) to `(1 / 4) * fourierTailWeightGe F.eval (D + 1)`.
  have h01_eq :
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => D < S.card),
          (fourierCoeff (bool01 F.eval) S) ^ 2 =
        (1 / 4 : ℝ) * fourierTailWeightGe F.eval (D + 1) := by
    unfold fourierTailWeightGe
    have hfilt :
        (Finset.univ : Finset (Finset (Fin n))).filter (fun S => D < S.card) =
          (Finset.univ : Finset (Finset (Fin n))).filter (fun S => D + 1 ≤ S.card) := by
      ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hfilt, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro S hS
    have hge1 : 1 ≤ S.card := by
      have := (Finset.mem_filter.mp hS).2; omega
    have hne : S ≠ ∅ := by intro h; subst h; simp at hge1
    rw [fourierCoeff_pm1_eq_neg_two_mul_bool01 F.eval hne]
    ring
  rw [h01_eq]
  have htail := lt21_fact6_fourier_tail_lmn F hw (D + 1)
  rw [hmax_eq] at htail
  have hexp_arg :
      Real.log (3 / ε) ≤ ((D + 1 : ℕ) : ℝ) / (Real.exp 1 * (16 * (w : ℝ))) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : Real.exp 1 * (16 * (w : ℝ)) * Real.log (3 / ε) ≤
        32 * (w : ℝ) * (Real.log (3 / ε) / Real.log 2) := by
      have h2 := exp_one_mul_log_two_lt_two
      have hmul : Real.exp 1 * (16 * (w : ℝ)) * Real.log (3 / ε) * Real.log 2 ≤
          32 * (w : ℝ) * Real.log (3 / ε) := by
        have hfac : Real.exp 1 * (16 * (w : ℝ)) * Real.log (3 / ε) * Real.log 2 =
            (Real.exp 1 * Real.log 2) * (16 * (w : ℝ) * Real.log (3 / ε)) := by ring
        rw [hfac]
        have hpos_m : 0 ≤ 16 * (w : ℝ) * Real.log (3 / ε) := by positivity
        nlinarith
      rw [← mul_div_assoc, le_div_iff₀ hlog2_pos]
      linarith
    have hD_ge' : 32 * (w : ℝ) * (Real.log (3 / ε) / Real.log 2) ≤ ((D + 1 : ℕ) : ℝ) := by
      simpa [Real.logb] using hD_ge
    linarith
  have hexp_le :
      Real.exp (-((D + 1 : ℕ) : ℝ) / (Real.exp 1 * (16 * (w : ℝ)))) ≤ ε / 3 := by
    calc
      Real.exp (-((D + 1 : ℕ) : ℝ) / (Real.exp 1 * (16 * (w : ℝ))))
          = Real.exp (-(((D + 1 : ℕ) : ℝ) / (Real.exp 1 * (16 * (w : ℝ))))) := by
            congr 1; ring
      _ ≤ Real.exp (-Real.log (3 / ε)) := Real.exp_le_exp.mpr (neg_le_neg hexp_arg)
      _ = (3 / ε)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
      _ = ε / 3 := by field_simp [ne_of_gt hε0]
  calc
    (1 / 4 : ℝ) * fourierTailWeightGe F.eval (D + 1)
        ≤ (1 / 4 : ℝ) * (2 * Real.exp (-((D + 1 : ℕ) : ℝ) / (Real.exp 1 * (16 * (w : ℝ))))) := by
          gcongr
    _ ≤ (1 / 4 : ℝ) * (2 * (ε / 3)) := by gcongr
    _ ≤ ε / 3 := by linarith

/-- **Lecomte–Tan (2021) Fact 6 (`{±1}` Form):**
For every variable-width-`w` DNF `F` (`1 ≤ w`) and every `0 < ε ≤ 1`, letting
`D = ⌊32 w log₂(6 / ε)⌋`, the `{±1}` Fourier weight above degree `D` is at most `ε / 3`. -/
theorem lt21_fact6_pm1_degree_concentration {n w : ℕ} (F : DNF n) (hw : F.hasVarWidth w)
    (hw1 : 1 ≤ w) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let D := Nat.floor (32 * (w : ℝ) * Real.logb 2 (6 / ε))
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => D < S.card),
        (fourierCoeff (pm1 F.eval) S) ^ 2 ≤ ε / 3 := by
  intro D
  have hwR : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw1
  have hmax_eq : max (1 : ℝ) (16 * (w : ℝ)) = 16 * (w : ℝ) := max_eq_right (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h6e_gt1 : 1 < 6 / ε := by rw [one_lt_div hε0]; linarith
  have hlog_pos : 0 < Real.log (6 / ε) := Real.log_pos h6e_gt1
  have hD_ge : 32 * (w : ℝ) * Real.logb 2 (6 / ε) ≤ ((D + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact le_of_lt (Nat.lt_floor_add_one (32 * (w : ℝ) * Real.logb 2 (6 / ε)))
  have hfilt :
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => D < S.card),
          (fourierCoeff (pm1 F.eval) S) ^ 2 = fourierTailWeightGe F.eval (D + 1) := by
    unfold fourierTailWeightGe
    apply Finset.sum_congr _ fun _ _ => rfl
    ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [hfilt]
  have htail := lt21_fact6_fourier_tail_lmn F hw (D + 1)
  rw [hmax_eq] at htail
  have hexp_arg :
      Real.log (6 / ε) ≤ ((D + 1 : ℕ) : ℝ) / (Real.exp 1 * (16 * (w : ℝ))) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : Real.exp 1 * (16 * (w : ℝ)) * Real.log (6 / ε) ≤
        32 * (w : ℝ) * (Real.log (6 / ε) / Real.log 2) := by
      have h2 := exp_one_mul_log_two_lt_two
      have hmul : Real.exp 1 * (16 * (w : ℝ)) * Real.log (6 / ε) * Real.log 2 ≤
          32 * (w : ℝ) * Real.log (6 / ε) := by
        have hfac : Real.exp 1 * (16 * (w : ℝ)) * Real.log (6 / ε) * Real.log 2 =
            (Real.exp 1 * Real.log 2) * (16 * (w : ℝ) * Real.log (6 / ε)) := by ring
        rw [hfac]
        have hpos_m : 0 ≤ 16 * (w : ℝ) * Real.log (6 / ε) := by positivity
        nlinarith
      rw [← mul_div_assoc, le_div_iff₀ hlog2_pos]
      linarith
    have hD_ge' : 32 * (w : ℝ) * (Real.log (6 / ε) / Real.log 2) ≤ ((D + 1 : ℕ) : ℝ) := by
      simpa [Real.logb] using hD_ge
    linarith
  have hexp_le :
      Real.exp (-((D + 1 : ℕ) : ℝ) / (Real.exp 1 * (16 * (w : ℝ)))) ≤ ε / 6 := by
    calc
      Real.exp (-((D + 1 : ℕ) : ℝ) / (Real.exp 1 * (16 * (w : ℝ))))
          = Real.exp (-(((D + 1 : ℕ) : ℝ) / (Real.exp 1 * (16 * (w : ℝ))))) := by
            congr 1; ring
      _ ≤ Real.exp (-Real.log (6 / ε)) := Real.exp_le_exp.mpr (neg_le_neg hexp_arg)
      _ = (6 / ε)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
      _ = ε / 6 := by field_simp [ne_of_gt hε0]
  calc
    fourierTailWeightGe F.eval (D + 1)
        ≤ 2 * Real.exp (-((D + 1 : ℕ) : ℝ) / (Real.exp 1 * (16 * (w : ℝ)))) := htail
    _ ≤ 2 * (ε / 6) := by gcongr
    _ = ε / 3 := by ring

end PNP.LT21HypergraphHolderReadKCore
