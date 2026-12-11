/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KP17MajorityFormulaPrelimsCore
import PNP.CSS16Depth2AndABFRCore
import PNP.Boppana86ThresholdCollapseCore
import Mathlib.Data.Nat.Log

/-!
# KP17 Asymptotics: Elementary Stirling MVT, LYM, and Lemmas 2–5

Continuation of `PNP.KP17MajorityFormulaPrelimsCore` for
Alexander S. Kulikov and Vladimir V. Podolskii, *"Computing Majority by Constant Depth
Majority Circuits with Low Fan-in Gates"* (*34th STACS*, 2017, LIPIcs Vol. 66, pp. 49:1–49:14,
`doi:10.4230/LIPIcs.STACS.2017.49`; full proofs in ECCC `TR16-158`; *Theory of Computing Systems*,
2019, `doi:10.1007/s00224-018-9900-3`):

1. **Elementary Stirling MVT & Shifted Binomial Estimates (`Section 3`, `Lemma 2`):**
   - Proves `exp(5/6) (n/e)^n √n ≤ n! ≤ e (n/e)^n √n` directly via elementary mean-value
     calculus on `(n + 1/2) log((n+1)/n) - 1` (zero `π` or Wallis products).
   - Anchors `Lemma 2` to `PNP.CSS16Depth2AndABFRCore.central_binom_div_two_pow_le` and
     `PNP.Boppana86ThresholdCollapseCore.two_pow_le_mul_choose_middle`, proving tight two-sided
     central binomial bounds and the corrected `n^{-2 c^2}` shifted tail bound.
2. **LYM Inequality & Hypergeometric Concentration (`Section 4`, `Lemmas 3–5`):**
   - Proves the Lubell–Yamamoto–Meshalkin (`LYM`) inequality on arbitrary `S₀ ⊆ Fin m`,
     discharging `Lemma 3` (`Θ(k^{-1/2})` point mass), `Lemma 4` (`O(k^{-1/2})` antichain
     hitting bound), and `Lemma 5` (`Pr[|T ∩ S₀| ≥ l] ≤ (tk/m)^l`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.KP17HypergeometricBoundsCore

open scoped BigOperators
open Finset
open PNP.IK10MomentMethodChernoffCore
open PNP.CSS16Depth2AndABFRCore
open PNP.Boppana86
open PNP.KP17MajorityFormulaPrelimsCore

/-! ## Section 3: Elementary Stirling MVT & Shifted Binomial Bounds (`Lemma 2`) -/

section StirlingAndLemma2

private noncomputable def stirlingSeq (n : Nat) : ℝ :=
  Real.log (Nat.factorial n : ℝ) - ((n : ℝ) + 1 / 2) * Real.log (n : ℝ) + (n : ℝ)

private theorem log_one_add_div_one_sub_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 3) :
    0 ≤ Real.log ((1 + u) / (1 - u)) - 2 * u ∧
      Real.log ((1 + u) / (1 - u)) - 2 * u ≤ (3 / 4) * u ^ 3 := by
  let g : ℝ → ℝ := fun x => Real.log (1 + x) - Real.log (1 - x) - 2 * x
  let h : ℝ → ℝ := fun x => (3 / 4) * x ^ 3 - g x
  have hg_eq : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 3),
      g x = Real.log ((1 + x) / (1 - x)) - 2 * x := by
    intro x hx
    have hp : 0 < 1 + x := by linarith [hx.1]
    have hm : 0 < 1 - x := by linarith [hx.2]
    simp only [g]
    rw [Real.log_div hp.ne' hm.ne']
  have hg_deriv : ∀ x ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt g (2 * x ^ 2 / (1 - x ^ 2)) x := by
    intro x hx
    have hp : 1 + x ≠ 0 := by linarith [hx.1]
    have hm : 1 - x ≠ 0 := by linarith [hx.2]
    have h1 : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x :=
      ((hasDerivAt_id x).const_add (1 : ℝ)).log hp
    have h2 : HasDerivAt (fun y : ℝ => Real.log (1 - y)) (-1 / (1 - x)) x := by
      have hs : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
      simpa using hs.log hm
    have h3 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    convert (h1.sub h2).sub h3 using 1
    have h1x : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
    field_simp [hp, hm, h1x]
    ring
  have hh_deriv : ∀ x ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt h ((9 / 4) * x ^ 2 - 2 * x ^ 2 / (1 - x ^ 2)) x := by
    intro x hx
    have hpow : HasDerivAt (fun y : ℝ => (3 / 4) * y ^ 3) ((9 / 4) * x ^ 2) x := by
      have hp := hasDerivAt_pow 3 x
      convert hp.const_mul (3 / 4 : ℝ) using 1
      ring
    exact hpow.sub (hg_deriv x hx)
  have hg_mono : MonotoneOn g (Set.Icc (0 : ℝ) (1 / 3)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 3)) ?_ ?_ ?_
    · intro x hx
      have hx' : x ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      exact (hg_deriv x hx').continuousAt.continuousWithinAt
    · intro x hx
      have hxi : x ∈ Set.Icc (0 : ℝ) (1 / 3) := interior_subset hx
      have hx' : x ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
      exact (hg_deriv x hx').differentiableAt.differentiableWithinAt
    · intro x hx
      have hxi : x ∈ Set.Icc (0 : ℝ) (1 / 3) := interior_subset hx
      have hx' : x ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
      rw [(hg_deriv x hx').deriv]
      have hpos : 0 ≤ 1 - x ^ 2 := by nlinarith [hxi.1, hxi.2]
      exact div_nonneg (by positivity) hpos
  have hh_mono : MonotoneOn h (Set.Icc (0 : ℝ) (1 / 3)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 3)) ?_ ?_ ?_
    · intro x hx
      have hx' : x ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      exact (hh_deriv x hx').continuousAt.continuousWithinAt
    · intro x hx
      have hxi : x ∈ Set.Icc (0 : ℝ) (1 / 3) := interior_subset hx
      have hx' : x ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
      exact (hh_deriv x hx').differentiableAt.differentiableWithinAt
    · intro x hx
      have hxi : x ∈ Set.Icc (0 : ℝ) (1 / 3) := interior_subset hx
      have hx' : x ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
      rw [(hh_deriv x hx').deriv]
      have hpos : 0 < 1 - x ^ 2 := by nlinarith [hxi.1, hxi.2]
      have hnum : 0 ≤ x ^ 2 * (1 - 9 * x ^ 2) := by
        refine mul_nonneg (sq_nonneg x) ?_
        nlinarith [hxi.1, hxi.2]
      have hid : (9 / 4 : ℝ) * x ^ 2 - 2 * x ^ 2 / (1 - x ^ 2) =
          (x ^ 2 * (1 - 9 * x ^ 2)) / (4 * (1 - x ^ 2)) := by
        field_simp [hpos.ne']
        ring
      rw [hid]
      exact div_nonneg hnum (by positivity)
  have hg0 : g 0 = 0 := by simp [g]
  have hh0 : h 0 = 0 := by simp [h, g]
  have h1 := hg_mono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu1⟩ hu0
  have h2 := hh_mono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu1⟩ hu0
  rw [hg0] at h1
  rw [hh0] at h2
  rw [← hg_eq u ⟨hu0, hu1⟩]
  exact ⟨h1, by dsimp only [h] at h2; linarith⟩

private theorem stirlingSeq_step {n : Nat} (hn : 1 ≤ n) :
    0 ≤ stirlingSeq n - stirlingSeq (n + 1) ∧
      stirlingSeq n - stirlingSeq (n + 1) ≤
        (3 / 32 : ℝ) * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnp1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hdiff :
      stirlingSeq n - stirlingSeq (n + 1) =
        ((n : ℝ) + 1 / 2) * Real.log (((n : ℝ) + 1) / (n : ℝ)) - 1 := by
    unfold stirlingSeq
    have hcast : ((n + 1 : Nat) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    have hfac : (Nat.factorial (n + 1) : ℝ) = ((n : ℝ) + 1) * (Nat.factorial n : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hcast, hfac, Real.log_mul hnp1_pos.ne' hfac_pos.ne',
      Real.log_div hnp1_pos.ne' hn_pos.ne']
    ring
  let u : ℝ := 1 / (2 * (n : ℝ) + 1)
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 / 3 := by
    dsimp only [u]
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hu_ratio : (1 + u) / (1 - u) = ((n : ℝ) + 1) / (n : ℝ) := by
    dsimp only [u]
    have h2n : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [h2n, hn_pos.ne']
    ring
  have hhalf_u : (n : ℝ) + 1 / 2 = 1 / (2 * u) := by
    dsimp only [u]
    have h2n : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [h2n]
  have hlog_bds := log_one_add_div_one_sub_bounds hu0 hu1
  rw [hu_ratio] at hlog_bds
  have hdiff_u : stirlingSeq n - stirlingSeq (n + 1) =
      (Real.log (((n : ℝ) + 1) / (n : ℝ)) - 2 * u) / (2 * u) := by
    rw [hdiff, hhalf_u]
    have hu_pos : 0 < u := by positivity
    field_simp [hu_pos.ne']
  have hu_pos : 0 < u := by positivity
  rw [hdiff_u]
  refine ⟨div_nonneg hlog_bds.1 (by positivity), ?_⟩
  have hdiv_le : (Real.log (((n : ℝ) + 1) / (n : ℝ)) - 2 * u) / (2 * u) ≤
      ((3 / 4) * u ^ 3) / (2 * u) := div_le_div_of_nonneg_right hlog_bds.2 (by positivity)
  have halg : ((3 / 4 : ℝ) * u ^ 3) / (2 * u) = (3 / 8 : ℝ) * u ^ 2 := by
    field_simp [hu_pos.ne']; ring
  have hsq_le : u ^ 2 ≤ (1 / 4 : ℝ) * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) := by
    dsimp only [u]
    have h1 : 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) = 1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
      field_simp [hn_pos.ne', hnp1_pos.ne']; ring
    rw [h1]
    have hid : (1 / (2 * (n : ℝ) + 1)) ^ 2 = 1 / (2 * (n : ℝ) + 1) ^ 2 := by
      rw [div_pow, one_pow]
    rw [hid]
    have hden : 4 * ((n : ℝ) * ((n : ℝ) + 1)) ≤ (2 * (n : ℝ) + 1) ^ 2 := by nlinarith
    have hpos4 : 0 < 4 * ((n : ℝ) * ((n : ℝ) + 1)) := by positivity
    have hinv : (1 / 4 : ℝ) * (1 / ((n : ℝ) * ((n : ℝ) + 1))) =
        1 / (4 * ((n : ℝ) * ((n : ℝ) + 1))) := by field_simp
    rw [hinv]
    exact one_div_le_one_div_of_le hpos4 hden
  linarith [hdiv_le, halg]

private theorem stirlingSeq_bounds_from_two {n : Nat} (hn : 2 ≤ n) :
    (913 / 1000 : ℝ) ≤ stirlingSeq n ∧ stirlingSeq n ≤ (961 / 1000 : ℝ) := by
  have htele : ∀ m : Nat, 2 ≤ m →
      stirlingSeq m ≤ stirlingSeq 2 ∧
        stirlingSeq 2 - stirlingSeq m ≤ (3 / 32 : ℝ) * (1 / 2 - 1 / (m : ℝ)) := by
    intro m hm
    induction m with
    | zero => omega
    | succ k ih =>
        by_cases hk : k = 1
        · subst hk; norm_num
        · have hk2 : 2 ≤ k := by omega
          have ih' := ih hk2
          have hst := stirlingSeq_step (by omega : 1 ≤ k)
          constructor
          · linarith [ih'.1, hst.1]
          · have hcast : ((k + 1 : Nat) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
            rw [hcast]
            linarith [ih'.2, hst.2]
  have ht := htele n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hinv_nn : 0 ≤ 1 / (n : ℝ) := by positivity
  have hs2 : stirlingSeq 2 = 2 - (3 / 2 : ℝ) * Real.log 2 := by
    unfold stirlingSeq
    norm_num
    ring
  have hlog2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  rw [hs2] at ht
  exact ⟨by linarith [ht.2], by linarith [ht.1]⟩

private theorem one_add_sq_le_exp {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 ≤ Real.exp x := by
  let f : ℝ → ℝ := fun y => Real.exp y - (1 + y + y ^ 2 / 2)
  have hf_deriv : ∀ y : ℝ, HasDerivAt f (Real.exp y - (1 + y)) y := by
    intro y
    have h1 : HasDerivAt (fun z : ℝ => Real.exp z) (Real.exp y) y := Real.hasDerivAt_exp y
    have h2 : HasDerivAt (fun z : ℝ => 1 + z) 1 y := by
      simpa using (hasDerivAt_id y).const_add (1 : ℝ)
    have h3 : HasDerivAt (fun z : ℝ => z ^ 2 / 2) y y := by
      convert (hasDerivAt_pow 2 y).div_const (2 : ℝ) using 1
      ring
    convert h1.sub (h2.add h3) using 1
  have hf_mono : Monotone f := by
    refine monotone_of_deriv_nonneg (fun y => (hf_deriv y).differentiableAt) fun y => ?_
    rw [(hf_deriv y).deriv]
    linarith [Real.add_one_le_exp y]
  have hf0 : f 0 = 0 := by simp [f]
  have hle := hf_mono hx
  rw [hf0] at hle
  dsimp only [f] at hle
  linarith

private theorem one_add_sq_cube_le_exp {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
  let f : ℝ → ℝ := fun y => Real.exp y - (1 + y + y ^ 2 / 2 + y ^ 3 / 6)
  have hf_deriv : ∀ y : ℝ, HasDerivAt f (Real.exp y - (1 + y + y ^ 2 / 2)) y := by
    intro y
    have h1 : HasDerivAt (fun z : ℝ => Real.exp z) (Real.exp y) y := Real.hasDerivAt_exp y
    have h2 : HasDerivAt (fun z : ℝ => 1 + z + z ^ 2 / 2) (1 + y) y := by
      have ha : HasDerivAt (fun z : ℝ => 1 + z) 1 y := by
        simpa using (hasDerivAt_id y).const_add (1 : ℝ)
      have hb : HasDerivAt (fun z : ℝ => z ^ 2 / 2) y y := by
        convert (hasDerivAt_pow 2 y).div_const (2 : ℝ) using 1; ring
      exact ha.add hb
    have h3 : HasDerivAt (fun z : ℝ => z ^ 3 / 6) (y ^ 2 / 2) y := by
      convert (hasDerivAt_pow 3 y).div_const (6 : ℝ) using 1; ring
    convert h1.sub (h2.add h3) using 1
  have hf_mono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · intro y _; exact (hf_deriv y).continuousAt.continuousWithinAt
    · intro y _; exact (hf_deriv y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [(hf_deriv y).deriv]
      have hy0 : 0 ≤ y := le_of_lt (by simpa [interior_Ici] using hy)
      linarith [one_add_sq_le_exp hy0]
  have hf0 : f 0 = 0 := by simp [f]
  have hle := hf_mono (by simp) hx hx
  rw [hf0] at hle
  dsimp only [f] at hle
  linarith

private theorem exp_neg_le_one_sub_sq {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  let g : ℝ → ℝ := fun y => 1 - y + y ^ 2 / 2 - Real.exp (-y)
  have hg_deriv : ∀ y : ℝ, HasDerivAt g (Real.exp (-y) - (1 - y)) y := by
    intro y
    have h1 : HasDerivAt (fun z : ℝ => 1 - z) (-1) y := by
      simpa using (hasDerivAt_id y).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun z : ℝ => z ^ 2 / 2) y y := by
      convert (hasDerivAt_pow 2 y).div_const (2 : ℝ) using 1; ring
    have h3 : HasDerivAt (fun z : ℝ => Real.exp (-z)) (Real.exp (-y) * -1) y :=
      (Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y)
    convert (h1.add h2).sub h3 using 1; ring
  have hg_mono : Monotone g := by
    refine monotone_of_deriv_nonneg (fun y => (hg_deriv y).differentiableAt) fun y => ?_
    rw [(hg_deriv y).deriv]
    linarith [Real.add_one_le_exp (-y)]
  have hg0 : g 0 = 0 := by simp [g]
  have hle := hg_mono hx
  rw [hg0] at hle
  dsimp only [g] at hle
  linarith

private theorem one_sub_sq_cube_le_exp_neg {x : ℝ} (hx : 0 ≤ x) :
    1 - x + x ^ 2 / 2 - x ^ 3 / 6 ≤ Real.exp (-x) := by
  let g : ℝ → ℝ := fun y => Real.exp (-y) - (1 - y + y ^ 2 / 2 - y ^ 3 / 6)
  have hg_deriv : ∀ y : ℝ, HasDerivAt g (1 - y + y ^ 2 / 2 - Real.exp (-y)) y := by
    intro y
    have h1 : HasDerivAt (fun z : ℝ => Real.exp (-z)) (Real.exp (-y) * -1) y :=
      (Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y)
    have h2 : HasDerivAt (fun z : ℝ => 1 - z + z ^ 2 / 2) (-1 + y) y := by
      have ha : HasDerivAt (fun z : ℝ => 1 - z) (-1) y := by
        simpa using (hasDerivAt_id y).const_sub (1 : ℝ)
      have hb : HasDerivAt (fun z : ℝ => z ^ 2 / 2) y y := by
        convert (hasDerivAt_pow 2 y).div_const (2 : ℝ) using 1; ring
      exact ha.add hb
    have h3 : HasDerivAt (fun z : ℝ => z ^ 3 / 6) (y ^ 2 / 2) y := by
      convert (hasDerivAt_pow 3 y).div_const (6 : ℝ) using 1; ring
    convert h1.sub (h2.sub h3) using 1; ring
  have hg_mono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · intro y _; exact (hg_deriv y).continuousAt.continuousWithinAt
    · intro y _; exact (hg_deriv y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [(hg_deriv y).deriv]
      have hy0 : 0 ≤ y := le_of_lt (by simpa [interior_Ici] using hy)
      linarith [exp_neg_le_one_sub_sq hy0]
  have hg0 : g 0 = 0 := by simp [g]
  have hle := hg_mono (by simp) hx hx
  rw [hg0] at hle
  dsimp only [g] at hle
  linarith

private theorem stirlingSeq_bounds {n : Nat} (hn : 1 ≤ n) :
    (5 / 6 : ℝ) ≤ stirlingSeq n ∧ stirlingSeq n ≤ 1 := by
  have htele : ∀ m : Nat, 1 ≤ m →
      stirlingSeq m ≤ 1 ∧ 1 - stirlingSeq m ≤ (3 / 32 : ℝ) * (1 - 1 / (m : ℝ)) := by
    intro m hm
    induction m with
    | zero => omega
    | succ k ih =>
        by_cases hk : k = 0
        · subst hk; have hs1 : stirlingSeq 1 = 1 := by simp [stirlingSeq]
          rw [hs1]; norm_num
        · have hk1 : 1 ≤ k := by omega
          have ih' := ih hk1
          have hst := stirlingSeq_step hk1
          have hcast : ((k + 1 : Nat) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
          exact ⟨by linarith [ih'.1, hst.1], by rw [hcast]; linarith [ih'.2, hst.2]⟩
  have ht := htele n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hinv_nn : 0 ≤ 1 / (n : ℝ) := by positivity
  exact ⟨by linarith [ht.2], ht.1⟩

private theorem stirling_exp_eq {n : Nat} (hn : 1 ≤ n) (c : ℝ) :
    Real.exp (c + ((n : ℝ) + 1 / 2) * Real.log (n : ℝ) - (n : ℝ)) =
      Real.exp c * ((n : ℝ) / Real.exp 1) ^ n * Real.sqrt (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hrew : c + ((n : ℝ) + 1 / 2) * Real.log (n : ℝ) - (n : ℝ) =
      c + ((n : ℝ) * (Real.log (n : ℝ) - 1)) + (1 / 2 : ℝ) * Real.log (n : ℝ) := by ring
  rw [hrew, Real.exp_add, Real.exp_add, Real.exp_nat_mul]
  have hpow : Real.exp (Real.log (n : ℝ) - 1) = (n : ℝ) / Real.exp 1 := by
    rw [Real.exp_sub, Real.exp_log hn_pos]
  have hsq : Real.exp ((1 / 2 : ℝ) * Real.log (n : ℝ)) = Real.sqrt (n : ℝ) := by
    rw [mul_comm, ← Real.rpow_def_of_pos hn_pos, Real.sqrt_eq_rpow]
  rw [hpow, hsq]

/-- **Elementary Stirling Lower Bound via Mean Value Theorem (`[KP17-E7]`):**
For every `n ≥ 1`, `exp(5/6) * (n / e)^n * √n ≤ n!`. -/
theorem stirling_lower_bound {n : Nat} (hn : 1 ≤ n) :
    Real.exp (5 / 6) * ((n : ℝ) / Real.exp 1) ^ n * Real.sqrt (n : ℝ) ≤
      (Nat.factorial n : ℝ) := by
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hsb := (stirlingSeq_bounds hn).1
  unfold stirlingSeq at hsb
  have hexp := Real.exp_le_exp.mpr (by linarith :
    (5 / 6 : ℝ) + ((n : ℝ) + 1 / 2) * Real.log (n : ℝ) - (n : ℝ) ≤ Real.log (Nat.factorial n : ℝ))
  rw [Real.exp_log hfac_pos, stirling_exp_eq hn (5 / 6)] at hexp
  exact hexp

/-- **Elementary Stirling Upper Bound via Mean Value Theorem (`[KP17-E7]`):**
For every `n ≥ 1`, `n! ≤ e * (n / e)^n * √n`. -/
theorem stirling_upper_bound {n : Nat} (hn : 1 ≤ n) :
    (Nat.factorial n : ℝ) ≤
      Real.exp 1 * ((n : ℝ) / Real.exp 1) ^ n * Real.sqrt (n : ℝ) := by
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hsb := (stirlingSeq_bounds hn).2
  unfold stirlingSeq at hsb
  have hexp := Real.exp_le_exp.mpr (by linarith :
    Real.log (Nat.factorial n : ℝ) ≤ 1 + ((n : ℝ) + 1 / 2) * Real.log (n : ℝ) - (n : ℝ))
  rw [Real.exp_log hfac_pos, stirling_exp_eq hn 1] at hexp
  exact hexp

/-- **Lemma 2 (Central Binomial Upper Bound, Anchored to `CSS16Depth2AndABFRCore`):**
`Nat.choose n (n / 2) ≤ 2^n / √(n + 1)`. -/
theorem lemma2_central_binom_le (n : Nat) :
    (Nat.choose n (n / 2) : ℝ) ≤ (2 : ℝ) ^ n / Real.sqrt ((n : ℝ) + 1) := by
  have h := central_binom_div_two_pow_le n
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [div_le_iff₀ h2] at h
  calc (Nat.choose n (n / 2) : ℝ)
      ≤ (1 / Real.sqrt ((n : ℝ) + 1)) * (2 : ℝ) ^ n := h
    _ = (2 : ℝ) ^ n / Real.sqrt ((n : ℝ) + 1) := by ring

/-- **Lemma 2 (Central Binomial Lower Bound via Elementary Stirling MVT):**
For every `n ≥ 1`, `(1 / 4) * 2^n / √(n + 1) ≤ Nat.choose n (n / 2)`. -/
theorem lemma2_central_binom_ge {n : Nat} (hn : 1 ≤ n) :
    (1 / 4 : ℝ) * (2 : ℝ) ^ n / Real.sqrt ((n : ℝ) + 1) ≤ (Nat.choose n (n / 2) : ℝ) := by
  have hsqrt_ge_one : ∀ m : Nat, (1 : ℝ) ≤ Real.sqrt ((m : ℝ) + 1) := by
    intro m
    exact Real.one_le_sqrt.mpr (by linarith [show (0 : ℝ) ≤ (m : ℝ) by positivity])
  have hsmall : ∀ m : Nat, 1 ≤ m → m ≤ 5 →
      (1 / 4 : ℝ) * (2 : ℝ) ^ m / Real.sqrt ((m : ℝ) + 1) ≤ (Nat.choose m (m / 2) : ℝ) := by
    intro m hm1 hm5
    have h1 := hsqrt_ge_one m
    have hdiv : (1 / 4 : ℝ) * (2 : ℝ) ^ m / Real.sqrt ((m : ℝ) + 1) ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ m :=
      div_le_self (by positivity) h1
    refine le_trans hdiv ?_
    have hnat : 2 ^ m ≤ 4 * Nat.choose m (m / 2) := by
      interval_cases m <;> decide
    have hr : (2 : ℝ) ^ m ≤ 4 * (Nat.choose m (m / 2) : ℝ) := by exact_mod_cast hnat
    linarith
  by_cases hn5 : n ≤ 5
  · exact hsmall n hn hn5
  · have hn6 : 6 ≤ n := by omega
    have hexp_lo : (248 / 100 : ℝ) ≤ Real.exp (913 / 1000) := by
      have h1 := one_add_sq_cube_le_exp (x := (913 / 2000 : ℝ)) (by norm_num)
      have hsq : Real.exp (913 / 1000 : ℝ) = (Real.exp (913 / 2000 : ℝ)) ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num
      have hp : (1576 / 1000 : ℝ) ≤ Real.exp (913 / 2000 : ℝ) := by linarith
      rw [hsq]
      nlinarith
    have hexp_hi : Real.exp (961 / 1000) ≤ (262 / 100 : ℝ) := by
      have hneg := one_sub_sq_cube_le_exp_neg (x := (961 / 8000 : ℝ)) (by norm_num)
      have hnum : (8868 / 10000 : ℝ) ≤ Real.exp (-(961 / 8000 : ℝ)) := by linarith
      have hpow : (8868 / 10000 : ℝ) ^ 8 ≤ Real.exp (-(961 / 1000 : ℝ)) := by
        have hid : Real.exp (-(961 / 1000 : ℝ)) = (Real.exp (-(961 / 8000 : ℝ))) ^ 8 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [hid]
        exact pow_le_pow_left₀ (by norm_num) hnum 8
      have hrec : Real.exp (961 / 1000 : ℝ) = (Real.exp (-(961 / 1000 : ℝ)))⁻¹ := by
        rw [Real.exp_neg, inv_inv]
      rw [hrec]
      have hpos : (0 : ℝ) < (8868 / 10000 : ℝ) ^ 8 := by positivity
      calc (Real.exp (-(961 / 1000 : ℝ)))⁻¹
          ≤ ((8868 / 10000 : ℝ) ^ 8)⁻¹ := inv_anti₀ hpos hpow
        _ ≤ (262 / 100 : ℝ) := by norm_num
    have hst_lo : ∀ m : Nat, 2 ≤ m →
        Real.exp (913 / 1000) * ((m : ℝ) / Real.exp 1) ^ m * Real.sqrt (m : ℝ) ≤
          (Nat.factorial m : ℝ) := by
      intro m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hfac_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
      have hsb := (stirlingSeq_bounds_from_two hm).1
      unfold stirlingSeq at hsb
      have hlog : (913 / 1000 : ℝ) + ((m : ℝ) + 1 / 2) * Real.log (m : ℝ) - (m : ℝ) ≤
          Real.log (Nat.factorial m : ℝ) := by linarith
      have hexp := Real.exp_le_exp.mpr hlog
      rw [Real.exp_log hfac_pos] at hexp
      have hlhs := stirling_exp_eq (by omega : 1 ≤ m) (913 / 1000)
      rw [← hlhs]; exact hexp
    have hst_hi : ∀ m : Nat, 2 ≤ m →
        (Nat.factorial m : ℝ) ≤
          Real.exp (961 / 1000) * ((m : ℝ) / Real.exp 1) ^ m * Real.sqrt (m : ℝ) := by
      intro m hm
      have hfac_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
      have hsb := (stirlingSeq_bounds_from_two hm).2
      unfold stirlingSeq at hsb
      have hlog : Real.log (Nat.factorial m : ℝ) ≤
          (961 / 1000 : ℝ) + ((m : ℝ) + 1 / 2) * Real.log (m : ℝ) - (m : ℝ) := by linarith
      have hexp := Real.exp_le_exp.mpr hlog
      rw [Real.exp_log hfac_pos] at hexp
      have hrhs := stirling_exp_eq (by omega : 1 ≤ m) (961 / 1000)
      rw [← hrhs]; exact hexp
    have heven : ∀ r : Nat, 3 ≤ r →
        (Real.exp (913 / 1000) / (Real.exp (961 / 1000)) ^ 2) * (2 : ℝ) ^ (2 * r) *
            (Real.sqrt 2 / Real.sqrt (r : ℝ)) ≤
          (Nat.choose (2 * r) r : ℝ) := by
      intro r hr
      have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
      have hnum := hst_lo (2 * r) (by omega)
      have hden := hst_hi r (by omega)
      have hfac_r_pos : (0 : ℝ) < (Nat.factorial r : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
      have hchoose : (Nat.choose (2 * r) r : ℝ) * ((Nat.factorial r : ℝ) * (Nat.factorial r : ℝ)) =
          (Nat.factorial (2 * r) : ℝ) := by
        exact_mod_cast (by
          have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * r) (k := r) (by omega)
          have hsub : 2 * r - r = r := by omega
          rw [hsub] at h
          rw [← Nat.mul_assoc]
          exact h)
      have hrhs_sq :
          (Real.exp (961 / 1000) * ((r : ℝ) / Real.exp 1) ^ r * Real.sqrt (r : ℝ)) *
            (Real.exp (961 / 1000) * ((r : ℝ) / Real.exp 1) ^ r * Real.sqrt (r : ℝ)) =
          (Real.exp (961 / 1000)) ^ 2 * ((r : ℝ) / Real.exp 1) ^ (2 * r) * (r : ℝ) := by
        have hsq : Real.sqrt (r : ℝ) * Real.sqrt (r : ℝ) = (r : ℝ) :=
          Real.mul_self_sqrt hr_pos.le
        have hpow : ((r : ℝ) / Real.exp 1) ^ r * ((r : ℝ) / Real.exp 1) ^ r =
            ((r : ℝ) / Real.exp 1) ^ (2 * r) := by
          rw [← pow_add, show r + r = 2 * r by omega]
        calc (Real.exp (961 / 1000) * ((r : ℝ) / Real.exp 1) ^ r * Real.sqrt (r : ℝ)) *
              (Real.exp (961 / 1000) * ((r : ℝ) / Real.exp 1) ^ r * Real.sqrt (r : ℝ))
            = (Real.exp (961 / 1000) * Real.exp (961 / 1000)) *
                (((r : ℝ) / Real.exp 1) ^ r * ((r : ℝ) / Real.exp 1) ^ r) *
                (Real.sqrt (r : ℝ) * Real.sqrt (r : ℝ)) := by ring
          _ = (Real.exp (961 / 1000)) ^ 2 * ((r : ℝ) / Real.exp 1) ^ (2 * r) * (r : ℝ) := by
                rw [hpow, hsq]; ring
      have hden_le : (Nat.factorial r : ℝ) * (Nat.factorial r : ℝ) ≤
          (Real.exp (961 / 1000)) ^ 2 * ((r : ℝ) / Real.exp 1) ^ (2 * r) * (r : ℝ) := by
        rw [← hrhs_sq]
        exact mul_le_mul hden hden (Nat.cast_nonneg _) (by positivity)
      have hden_pos : (0 : ℝ) <
          (Real.exp (961 / 1000)) ^ 2 * ((r : ℝ) / Real.exp 1) ^ (2 * r) * (r : ℝ) := by
        positivity
      have hpow2 : ((2 * r : Nat) : ℝ) / Real.exp 1 = 2 * ((r : ℝ) / Real.exp 1) := by
        push_cast; ring
      have hsq2r : Real.sqrt ((2 * r : Nat) : ℝ) = Real.sqrt 2 * Real.sqrt (r : ℝ) := by
        push_cast; rw [Real.sqrt_mul (by norm_num)]
      have hnum' : Real.exp (913 / 1000) * (2 : ℝ) ^ (2 * r) *
            ((r : ℝ) / Real.exp 1) ^ (2 * r) * (Real.sqrt 2 * Real.sqrt (r : ℝ)) ≤
          (Nat.factorial (2 * r) : ℝ) := by
        rw [hpow2, mul_pow, hsq2r] at hnum
        linarith
      have hdiv :
          (Real.exp (913 / 1000) * (2 : ℝ) ^ (2 * r) * ((r : ℝ) / Real.exp 1) ^ (2 * r) *
              (Real.sqrt 2 * Real.sqrt (r : ℝ))) /
            ((Real.exp (961 / 1000)) ^ 2 * ((r : ℝ) / Real.exp 1) ^ (2 * r) * (r : ℝ)) ≤
          (Nat.choose (2 * r) r : ℝ) := by
        have h1 : (Nat.choose (2 * r) r : ℝ) =
            (Nat.factorial (2 * r) : ℝ) / ((Nat.factorial r : ℝ) * (Nat.factorial r : ℝ)) := by
          rw [← hchoose]; field_simp [hfac_r_pos.ne']
        rw [h1]
        calc _ ≤ (Nat.factorial (2 * r) : ℝ) /
                ((Real.exp (961 / 1000)) ^ 2 * ((r : ℝ) / Real.exp 1) ^ (2 * r) * (r : ℝ)) :=
              div_le_div_of_nonneg_right hnum' hden_pos.le
          _ ≤ (Nat.factorial (2 * r) : ℝ) / ((Nat.factorial r : ℝ) * (Nat.factorial r : ℝ)) :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hden_le
      have hsimp :
          (Real.exp (913 / 1000) * (2 : ℝ) ^ (2 * r) * ((r : ℝ) / Real.exp 1) ^ (2 * r) *
              (Real.sqrt 2 * Real.sqrt (r : ℝ))) /
            ((Real.exp (961 / 1000)) ^ 2 * ((r : ℝ) / Real.exp 1) ^ (2 * r) * (r : ℝ)) =
          (Real.exp (913 / 1000) / (Real.exp (961 / 1000)) ^ 2) * (2 : ℝ) ^ (2 * r) *
            (Real.sqrt 2 / Real.sqrt (r : ℝ)) := by
        have hrp : ((r : ℝ) / Real.exp 1) ^ (2 * r) ≠ 0 := by positivity
        have hsr : Real.sqrt (r : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hr_pos).ne'
        have hrr : (r : ℝ) = Real.sqrt (r : ℝ) * Real.sqrt (r : ℝ) :=
          (Real.mul_self_sqrt hr_pos.le).symm
        calc (Real.exp (913 / 1000) * (2 : ℝ) ^ (2 * r) * ((r : ℝ) / Real.exp 1) ^ (2 * r) *
                (Real.sqrt 2 * Real.sqrt (r : ℝ))) /
              ((Real.exp (961 / 1000)) ^ 2 * ((r : ℝ) / Real.exp 1) ^ (2 * r) * (r : ℝ))
            = (Real.exp (913 / 1000) * (2 : ℝ) ^ (2 * r) * ((r : ℝ) / Real.exp 1) ^ (2 * r) *
                (Real.sqrt 2 * Real.sqrt (r : ℝ))) /
              ((Real.exp (961 / 1000)) ^ 2 * ((r : ℝ) / Real.exp 1) ^ (2 * r) *
                (Real.sqrt (r : ℝ) * Real.sqrt (r : ℝ))) := by rw [← hrr]
          _ = (Real.exp (913 / 1000) / (Real.exp (961 / 1000)) ^ 2) * (2 : ℝ) ^ (2 * r) *
                (Real.sqrt 2 / Real.sqrt (r : ℝ)) := by
              field_simp [hrp, hsr, (Real.exp_pos (961 / 1000 : ℝ)).ne']
      rwa [hsimp] at hdiv
    have he_ratio : (248 / 100 : ℝ) / (262 / 100 : ℝ) ^ 2 ≤
        Real.exp (913 / 1000) / (Real.exp (961 / 1000)) ^ 2 := by
      have hsq : (Real.exp (961 / 1000)) ^ 2 ≤ (262 / 100 : ℝ) ^ 2 := by
        have hp := (Real.exp_pos (961 / 1000 : ℝ)).le
        nlinarith
      calc (248 / 100 : ℝ) / (262 / 100 : ℝ) ^ 2
          ≤ Real.exp (913 / 1000) / (262 / 100 : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right hexp_lo (by norm_num)
        _ ≤ Real.exp (913 / 1000) / (Real.exp (961 / 1000)) ^ 2 :=
            div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hsq
    rcases Nat.even_or_odd n with ⟨r, hr_eq⟩ | ⟨r, hr_eq⟩
    · have hr_eq2 : n = 2 * r := by omega
      subst hr_eq2
      have hr3 : 3 ≤ r := by omega
      have hrt : Real.sqrt ((2 * r : ℝ) + 1) ≤ Real.sqrt (7 / 3) * Real.sqrt (r : ℝ) := by
        rw [← Real.sqrt_mul (by norm_num)]
        exact Real.sqrt_le_sqrt (by
          have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr3
          linarith)
      have hratio : Real.sqrt (6 / 7 : ℝ) ≤ Real.sqrt 2 / Real.sqrt (7 / 3) := by
        have hpos : (0 : ℝ) < Real.sqrt (7 / 3) := by positivity
        rw [le_div_iff₀ hpos, ← Real.sqrt_mul (by norm_num)]
        norm_num
      have h92 : (92 / 100 : ℝ) ≤ Real.sqrt (6 / 7 : ℝ) :=
        Real.le_sqrt_of_sq_le (by norm_num)
      have hc : (1 / 4 : ℝ) ≤
          (Real.exp (913 / 1000) / (Real.exp (961 / 1000)) ^ 2) * 2 := by
        have h2 := mul_le_mul_of_nonneg_right he_ratio (by norm_num : (0 : ℝ) ≤ 2)
        linarith [show (1 / 4 : ℝ) ≤ (248 / 100 / (262 / 100) ^ 2 : ℝ) * 2 by norm_num]
      have hsq_ge : Real.sqrt 2 * Real.sqrt (r : ℝ) ≤ Real.sqrt (((2 * r : Nat) : ℝ) + 1) := by
        rw [← Real.sqrt_mul (by norm_num)]
        exact Real.sqrt_le_sqrt (by push_cast; linarith)
      have hsr_pos : (0 : ℝ) < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
      have h1_div : (1 : ℝ) / Real.sqrt (((2 * r : Nat) : ℝ) + 1) ≤
          1 / (Real.sqrt 2 * Real.sqrt (r : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) hsq_ge
      have hmul : (1 / 4 : ℝ) * (2 : ℝ) ^ (2 * r) / Real.sqrt (((2 * r : Nat) : ℝ) + 1) ≤
          (Real.exp (913 / 1000) / (Real.exp (961 / 1000)) ^ 2) * (2 : ℝ) ^ (2 * r) *
            (Real.sqrt 2 / Real.sqrt (r : ℝ)) := by
        have h1 : (1 / 4 : ℝ) * (2 : ℝ) ^ (2 * r) / Real.sqrt (((2 * r : Nat) : ℝ) + 1) ≤
            (1 / 4 : ℝ) * (2 : ℝ) ^ (2 * r) * (1 / (Real.sqrt 2 * Real.sqrt (r : ℝ))) := by
          rw [div_eq_mul_inv, ← one_div]
          exact mul_le_mul_of_nonneg_left h1_div (by positivity)
        have h2 : (1 / 4 : ℝ) * (2 : ℝ) ^ (2 * r) * (1 / (Real.sqrt 2 * Real.sqrt (r : ℝ))) ≤
            (Real.exp (913 / 1000) / (Real.exp (961 / 1000)) ^ 2) * 2 * (2 : ℝ) ^ (2 * r) *
              (1 / (Real.sqrt 2 * Real.sqrt (r : ℝ))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right hc (by positivity)
        have h3 : (Real.exp (913 / 1000) / (Real.exp (961 / 1000)) ^ 2) * 2 * (2 : ℝ) ^ (2 * r) *
              (1 / (Real.sqrt 2 * Real.sqrt (r : ℝ))) =
            (Real.exp (913 / 1000) / (Real.exp (961 / 1000)) ^ 2) * (2 : ℝ) ^ (2 * r) *
              (Real.sqrt 2 / Real.sqrt (r : ℝ)) := by
          have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
          have hne2 : Real.sqrt 2 ≠ 0 := by positivity
          have hner : Real.sqrt (r : ℝ) ≠ 0 := hsr_pos.ne'
          field_simp [hne2, hner]
          nlinarith [hs2]
        linarith [h1, h2, h3]
      have hdiv2 : (2 * r) / 2 = r := by omega
      rw [hdiv2]
      exact le_trans hmul (heven r hr3)
    · have hr_eq2 : n = 2 * r + 1 := by omega
      subst hr_eq2
      have hdiv2 : (2 * r + 1) / 2 = r := by omega
      rw [hdiv2]
      have hr3 : 3 ≤ r := by omega
      have hev := heven r hr3
      have hrel : (Nat.choose (2 * r + 1) r : ℝ) =
          (((2 * r : ℝ) + 1) / ((r : ℝ) + 1)) * (Nat.choose (2 * r) r : ℝ) := by
        have hnat : (r + 1) * Nat.choose (2 * r + 1) r = (2 * r + 1) * Nat.choose (2 * r) r := by
          have h1 := Nat.choose_succ_right_eq (2 * r) r
          have hsub0 : 2 * r - r = r := by omega
          rw [hsub0] at h1
          have h2 := Nat.choose_succ_succ (2 * r) r
          have h3 : Nat.choose (2 * r + 1) (r + 1) * (r + 1) =
              Nat.choose (2 * r) r * (r + 1) + Nat.choose (2 * r) (r + 1) * (r + 1) := by
            rw [h2, Nat.add_mul]
          rw [h1] at h3
          have hsym := Nat.choose_symm (show r ≤ 2 * r + 1 by omega)
          have hsub : 2 * r + 1 - r = r + 1 := by omega
          rw [hsub] at hsym
          rw [← hsym]
          linarith
        have hr1_ne : (r : ℝ) + 1 ≠ 0 := by positivity
        have hcast : ((r : ℝ) + 1) * (Nat.choose (2 * r + 1) r : ℝ) =
            ((2 * r : ℝ) + 1) * (Nat.choose (2 * r) r : ℝ) := by exact_mod_cast hnat
        field_simp [hr1_ne]
        linarith
      have hfrac : (3 / 2 : ℝ) ≤ ((2 * r : ℝ) + 1) / ((r : ℝ) + 1) := by
        rw [le_div_iff₀ (by positivity)]
        have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
        linarith
      have hsq_ge : Real.sqrt 2 * Real.sqrt (r : ℝ) ≤ Real.sqrt (((2 * r + 1 : Nat) : ℝ) + 1) := by
        rw [← Real.sqrt_mul (by norm_num)]
        exact Real.sqrt_le_sqrt (by push_cast; linarith)
      have hsr_pos : (0 : ℝ) < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
      have hdiv_sq : 1 / Real.sqrt (((2 * r + 1 : Nat) : ℝ) + 1) ≤
          1 / (Real.sqrt 2 * Real.sqrt (r : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) hsq_ge
      have hc : (1 / 2 : ℝ) ≤
          (3 : ℝ) * (Real.exp (913 / 1000) / (Real.exp (961 / 1000)) ^ 2) := by
        have h3 := mul_le_mul_of_nonneg_left he_ratio (by norm_num : (0 : ℝ) ≤ 3)
        linarith [show (1 / 2 : ℝ) ≤ 3 * (248 / 100 / (262 / 100) ^ 2 : ℝ) by norm_num]
      calc (1 / 4 : ℝ) * (2 : ℝ) ^ (2 * r + 1) / Real.sqrt (((2 * r + 1 : Nat) : ℝ) + 1)
          = (1 / 2 : ℝ) * (2 : ℝ) ^ (2 * r) *
              (1 / Real.sqrt (((2 * r + 1 : Nat) : ℝ) + 1)) := by
            rw [pow_succ]; ring
        _ ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (2 * r) * (1 / (Real.sqrt 2 * Real.sqrt (r : ℝ))) :=
            mul_le_mul_of_nonneg_left hdiv_sq (by positivity)
        _ ≤ (3 * (Real.exp (913 / 1000) / (Real.exp (961 / 1000)) ^ 2)) *
              (2 : ℝ) ^ (2 * r) * (1 / (Real.sqrt 2 * Real.sqrt (r : ℝ))) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_right hc (by positivity)
        _ = (3 / 2 : ℝ) * ((Real.exp (913 / 1000) / (Real.exp (961 / 1000)) ^ 2) *
              (2 : ℝ) ^ (2 * r) * (Real.sqrt 2 / Real.sqrt (r : ℝ))) := by
            have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
            have hne2 : Real.sqrt 2 ≠ 0 := by positivity
            have hner : Real.sqrt (r : ℝ) ≠ 0 := hsr_pos.ne'
            field_simp [hne2, hner]
            nlinarith [hs2]
        _ ≤ (((2 * r : ℝ) + 1) / ((r : ℝ) + 1)) * (Nat.choose (2 * r) r : ℝ) :=
            mul_le_mul hfrac hev (by positivity) (by positivity)
        _ = (Nat.choose (2 * r + 1) r : ℝ) := hrel.symm

private theorem log_one_add_div_one_sub_ge {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    2 * u ≤ Real.log ((1 + u) / (1 - u)) := by
  let g : ℝ → ℝ := fun x => Real.log (1 + x) - Real.log (1 - x) - 2 * x
  have hg_eq : ∀ x ∈ Set.Icc (0 : ℝ) u, g x = Real.log ((1 + x) / (1 - x)) - 2 * x := by
    intro x hx
    have hp : 0 < 1 + x := by linarith [hx.1]
    have hm : 0 < 1 - x := by linarith [hx.2, hu1]
    simp only [g]
    rw [Real.log_div hp.ne' hm.ne']
  have hg_deriv : ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      HasDerivAt g (2 * x ^ 2 / (1 - x ^ 2)) x := by
    intro x hx
    have hp : 1 + x ≠ 0 := by linarith [hx.1]
    have hm : 1 - x ≠ 0 := by linarith [hx.2]
    have h1 : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x :=
      ((hasDerivAt_id x).const_add (1 : ℝ)).log hp
    have h2 : HasDerivAt (fun y : ℝ => Real.log (1 - y)) (-1 / (1 - x)) x := by
      have hs : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
      simpa using hs.log hm
    have h3 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    convert (h1.sub h2).sub h3 using 1
    have h1x : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
    field_simp [hp, hm, h1x]
    ring
  have hg_mono : MonotoneOn g (Set.Icc (0 : ℝ) u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) ?_ ?_ ?_
    · intro x hx
      have hx' : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2, hu1]⟩
      exact (hg_deriv x hx').continuousAt.continuousWithinAt
    · intro x hx
      have hxi : x ∈ Set.Icc (0 : ℝ) u := interior_subset hx
      have hx' : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hxi.1], by linarith [hxi.2, hu1]⟩
      exact (hg_deriv x hx').differentiableAt.differentiableWithinAt
    · intro x hx
      have hxi : x ∈ Set.Icc (0 : ℝ) u := interior_subset hx
      have hx' : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hxi.1], by linarith [hxi.2, hu1]⟩
      rw [(hg_deriv x hx').deriv]
      have hpos : 0 ≤ 1 - x ^ 2 := by nlinarith [hxi.1, hxi.2, hu1]
      exact div_nonneg (by positivity) hpos
  have hg0 : g 0 = 0 := by simp [g]
  have h1 := hg_mono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  rw [hg0, hg_eq u ⟨hu0, le_rfl⟩] at h1
  linarith

private theorem sub_div_add_le_exp {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    (1 - u) / (1 + u) ≤ Real.exp (-2 * u) := by
  have hlog := log_one_add_div_one_sub_ge hu0 hu1
  have hp : 0 < 1 + u := by linarith
  have hm : 0 < 1 - u := by linarith
  have hexp : Real.exp (2 * u) ≤ (1 + u) / (1 - u) := by
    have h := Real.exp_le_exp.mpr hlog
    rwa [Real.exp_log (div_pos hp hm)] at h
  rw [show (-2 : ℝ) * u = -(2 * u) by ring, Real.exp_neg, ← inv_div ((1 + u)) (1 - u)]
  have h2u : 0 < Real.exp (2 * u) := Real.exp_pos _
  exact inv_anti₀ h2u hexp

/-- Integer step distance from the nearest middle index `{⌊n/2⌋, ⌈n/2⌉}`. -/
def stepDist (n k : Nat) : Nat :=
  if k ≤ n / 2 then n / 2 - k else k - (n + 1) / 2

/-- Identity `Nat.choose n ((n + 1) / 2) = Nat.choose n (n / 2)`. -/
theorem choose_add_one_div_two_eq (n : Nat) :
    Nat.choose n ((n + 1) / 2) = Nat.choose n (n / 2) := by
  have hsum : n - (n / 2) = (n + 1) / 2 := by omega
  rw [← hsum]
  exact Nat.choose_symm (Nat.div_le_self n 2)

/-- **Lemma 2 (Symmetric Near-Middle Binomial Lower Bound):**
For `n ≥ 2`, `(1 / 2) * Nat.choose n (n / 2) ≤ Nat.choose n ((n + 1) / 2 - 1)` and
`(1 / 3) * Nat.choose n (n / 2) ≤ Nat.choose n (n / 2 - 1)`. -/
theorem lemma2_choose_symm_mid_ge {n : Nat} (hn : 2 ≤ n) :
    (1 / 2 : ℝ) * (Nat.choose n (n / 2) : ℝ) ≤ (Nat.choose n ((n + 1) / 2 - 1) : ℝ) ∧
      (1 / 3 : ℝ) * (Nat.choose n (n / 2) : ℝ) ≤ (Nat.choose n (n / 2 - 1) : ℝ) := by
  have hid : ∀ m : Nat, 1 ≤ m → m ≤ n →
      (Nat.choose n m : ℝ) * (m : ℝ) = (Nat.choose n (m - 1) : ℝ) * ((n - m + 1 : Nat) : ℝ) := by
    intro m hm hmn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hnat : Nat.choose n (k + 1) * (k + 1) = Nat.choose n k * (n - k) := by
      have hs := Nat.choose_succ_right_eq n k
      simpa [Nat.mul_comm] using hs
    have hsub : n - (k + 1) + 1 = n - k := by omega
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, hsub]
    exact_mod_cast hnat
  have hbound : ∀ (c : ℝ) (hc0 : 0 ≤ c) (m : Nat),
      1 ≤ m → m ≤ n → c * ((n - m + 1 : Nat) : ℝ) ≤ (m : ℝ) →
      c * (Nat.choose n m : ℝ) ≤ (Nat.choose n (m - 1) : ℝ) := by
    intro c hc0 m hm1 hmn hlin
    have he := hid m hm1 hmn
    have hnm_pos : (0 : ℝ) < ((n - m + 1 : Nat) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 : (Nat.choose n (m - 1) : ℝ) =
        (Nat.choose n m : ℝ) * ((m : ℝ) / ((n - m + 1 : Nat) : ℝ)) := by
      field_simp [hnm_pos.ne']; linarith
    rw [h1]
    have hfrac : c ≤ (m : ℝ) / ((n - m + 1 : Nat) : ℝ) := by
      rw [le_div_iff₀ hnm_pos]; linarith
    calc c * (Nat.choose n m : ℝ)
        ≤ ((m : ℝ) / ((n - m + 1 : Nat) : ℝ)) * (Nat.choose n m : ℝ) :=
          mul_le_mul_of_nonneg_right hfrac (Nat.cast_nonneg _)
      _ = _ := mul_comm _ _
  have h1 : (1 / 2 : ℝ) * (Nat.choose n ((n + 1) / 2) : ℝ) ≤ (Nat.choose n ((n + 1) / 2 - 1) : ℝ) := by
    refine hbound (1 / 2) (by norm_num) ((n + 1) / 2) (by omega) (by omega) ?_
    have hnat : n - (n + 1) / 2 + 1 ≤ 2 * ((n + 1) / 2) := by omega
    have hr : ((n - (n + 1) / 2 + 1 : Nat) : ℝ) ≤ 2 * (((n + 1) / 2 : Nat) : ℝ) := by
      exact_mod_cast hnat
    linarith
  rw [choose_add_one_div_two_eq] at h1
  have h2 : (1 / 3 : ℝ) * (Nat.choose n (n / 2) : ℝ) ≤ (Nat.choose n (n / 2 - 1) : ℝ) := by
    refine hbound (1 / 3) (by norm_num) (n / 2) (by omega) (by omega) ?_
    have hnat : n - n / 2 + 1 ≤ 3 * (n / 2) := by omega
    have hr : ((n - n / 2 + 1 : Nat) : ℝ) ≤ 3 * ((n / 2 : Nat) : ℝ) := by
      exact_mod_cast hnat
    linarith
  exact ⟨h1, h2⟩

/-- **Lemma 2 (Tight Shifted Binomial Exponential Bound):**
For every `k ≤ n`, `Nat.choose n k ≤ Nat.choose n (n / 2) * exp (-2 * (stepDist n k)^2 / (n + 1))`. -/
theorem lemma2_choose_le_central_mul_exp {n k : Nat} (hkn : k ≤ n) :
    (Nat.choose n k : ℝ) ≤
      (Nat.choose n (n / 2) : ℝ) * Real.exp (-2 * (stepDist n k : ℝ) ^ 2 / ((n : ℝ) + 1)) := by
  have hupper : ∀ t : Nat, (n + 1) / 2 + t ≤ n →
      (Nat.choose n ((n + 1) / 2 + t) : ℝ) ≤
        (Nat.choose n (n / 2) : ℝ) * Real.exp (-2 * (t : ℝ) ^ 2 / ((n : ℝ) + 1)) := by
    intro t ht
    induction t with
    | zero =>
        simp [choose_add_one_div_two_eq]
    | succ t ih =>
        have ht0 : (n + 1) / 2 + t ≤ n := by omega
        have ih' := ih ht0
        let a : Nat := (n + 1) / 2 + t
        have hnat : Nat.choose n (a + 1) * (a + 1) = Nat.choose n a * (n - a) := by
          have hs := Nat.choose_succ_right_eq n a
          simpa [Nat.mul_comm] using hs
        have hcast : (Nat.choose n (a + 1) : ℝ) * ((a : ℝ) + 1) =
            (Nat.choose n a : ℝ) * ((n - a : Nat) : ℝ) := by
          exact_mod_cast hnat
        have ha1_pos : (0 : ℝ) < (a : ℝ) + 1 := by positivity
        have hdiv : (Nat.choose n (a + 1) : ℝ) =
            (Nat.choose n a : ℝ) * (((n - a : Nat) : ℝ) / ((a : ℝ) + 1)) := by
          rw [← mul_div_assoc, eq_div_iff ha1_pos.ne']
          exact hcast
        have hratio_le : ((n - a : Nat) : ℝ) / ((a : ℝ) + 1) ≤
            Real.exp (-2 * (((t : ℝ) + 1) ^ 2 - (t : ℝ) ^ 2) / ((n : ℝ) + 1)) := by
          by_cases hev : Even n
          · rcases hev with ⟨r, hr⟩
            have hr2 : n = 2 * r := by omega
            have ha_val : a = r + t := by dsimp only [a]; omega
            have htr : t + 1 ≤ r := by omega
            let u : ℝ := (2 * (t : ℝ) + 1) / ((n : ℝ) + 1)
            have hu0 : 0 ≤ u := by positivity
            have hu1 : u < 1 := by
              dsimp only [u]
              rw [div_lt_one (by positivity)]
              have hle : (2 * t + 1 : Nat) < n + 1 := by omega
              exact_mod_cast hle
            have hfrac_u : ((n - a : Nat) : ℝ) / ((a : ℝ) + 1) = (1 - u) / (1 + u) := by
              dsimp only [u]
              have hna : n - a = r - t := by omega
              rw [hna, ha_val]
              have hsub : ((r - t : Nat) : ℝ) = (r : ℝ) - (t : ℝ) := by
                rw [Nat.cast_sub (by omega)]
              have hn_r : (n : ℝ) = 2 * (r : ℝ) := by exact_mod_cast hr2
              rw [hsub, hn_r]
              have hn1 : 2 * (r : ℝ) + 1 ≠ 0 := by positivity
              have hr1 : (r : ℝ) + (t : ℝ) + 1 ≠ 0 := by positivity
              push_cast
              field_simp [hn1, hr1]
              ring
            rw [hfrac_u]
            refine le_trans (sub_div_add_le_exp hu0 hu1) (Real.exp_le_exp.mpr ?_)
            have hlin : -2 * ((2 * (t : ℝ) + 1) / ((n : ℝ) + 1)) =
                -2 * (((t : ℝ) + 1) ^ 2 - (t : ℝ) ^ 2) / ((n : ℝ) + 1) := by ring
            exact le_of_eq hlin
          · have hodd : Odd n := Nat.not_even_iff_odd.mp hev
            rcases hodd with ⟨r, hr⟩
            have hr2 : n = 2 * r + 1 := by omega
            have ha_val : a = r + 1 + t := by dsimp only [a]; omega
            have htr : t + 1 ≤ r := by omega
            let u : ℝ := (2 * (t : ℝ) + 2) / ((n : ℝ) + 1)
            have hu0 : 0 ≤ u := by positivity
            have hu1 : u < 1 := by
              dsimp only [u]
              rw [div_lt_one (by positivity)]
              have hle : (2 * t + 2 : Nat) < n + 1 := by omega
              exact_mod_cast hle
            have hfrac_u : ((n - a : Nat) : ℝ) / ((a : ℝ) + 1) = (1 - u) / (1 + u) := by
              dsimp only [u]
              have hna : n - a = r - t := by omega
              rw [hna, ha_val]
              have hsub : ((r - t : Nat) : ℝ) = (r : ℝ) - (t : ℝ) := by
                rw [Nat.cast_sub (by omega)]
              have hn_r : (n : ℝ) = 2 * (r : ℝ) + 1 := by exact_mod_cast hr2
              rw [hsub, hn_r]
              have hn1 : (2 * (r : ℝ) + 1) + 1 ≠ 0 := by positivity
              have hr1 : (r : ℝ) + 1 + (t : ℝ) + 1 ≠ 0 := by positivity
              push_cast
              field_simp [hn1, hr1]
              ring
            rw [hfrac_u]
            refine le_trans (sub_div_add_le_exp hu0 hu1) (Real.exp_le_exp.mpr ?_)
            have hlin : -2 * ((2 * (t : ℝ) + 2) / ((n : ℝ) + 1)) ≤
                -2 * (((t : ℝ) + 1) ^ 2 - (t : ℝ) ^ 2) / ((n : ℝ) + 1) := by
              rw [show -2 * ((2 * (t : ℝ) + 2) / ((n : ℝ) + 1)) =
                  (-2 * (2 * (t : ℝ) + 2)) / ((n : ℝ) + 1) by ring]
              exact div_le_div_of_nonneg_right
                (by nlinarith : -2 * (2 * (t : ℝ) + 2) ≤ -2 * (((t : ℝ) + 1) ^ 2 - (t : ℝ) ^ 2))
                (by positivity)
            exact hlin
        have hstep_exp :
            Real.exp (-2 * (t : ℝ) ^ 2 / ((n : ℝ) + 1)) *
              Real.exp (-2 * (((t : ℝ) + 1) ^ 2 - (t : ℝ) ^ 2) / ((n : ℝ) + 1)) =
            Real.exp (-2 * ((t + 1 : Nat) : ℝ) ^ 2 / ((n : ℝ) + 1)) := by
          rw [← Real.exp_add]
          congr 1
          push_cast
          ring
        have hadd : (n + 1) / 2 + (t + 1) = a + 1 := by dsimp only [a]; omega
        rw [hadd, hdiv]
        calc (Nat.choose n a : ℝ) * (((n - a : Nat) : ℝ) / ((a : ℝ) + 1))
            ≤ ((Nat.choose n (n / 2) : ℝ) * Real.exp (-2 * (t : ℝ) ^ 2 / ((n : ℝ) + 1))) *
                Real.exp (-2 * (((t : ℝ) + 1) ^ 2 - (t : ℝ) ^ 2) / ((n : ℝ) + 1)) :=
              mul_le_mul ih' hratio_le (by positivity) (by positivity)
          _ = (Nat.choose n (n / 2) : ℝ) *
                Real.exp (-2 * ((t + 1 : Nat) : ℝ) ^ 2 / ((n : ℝ) + 1)) := by
              rw [mul_assoc, hstep_exp]
  by_cases hlow : k ≤ n / 2
  · have hst : stepDist n k = n / 2 - k := by simp [stepDist, hlow]
    let t : Nat := n / 2 - k
    have hnk_eq : n - k = (n + 1) / 2 + t := by dsimp only [t]; omega
    have hnt_le : (n + 1) / 2 + t ≤ n := by omega
    rw [hst, ← Nat.choose_symm hkn, hnk_eq]
    exact hupper t hnt_le
  · have hst : stepDist n k = k - (n + 1) / 2 := by simp [stepDist, hlow]
    let t : Nat := k - (n + 1) / 2
    have hk_eq : k = (n + 1) / 2 + t := by dsimp only [t]; omega
    have hkt_le : (n + 1) / 2 + t ≤ n := by omega
    rw [hst]
    conv_lhs => rw [hk_eq]
    exact hupper t hkt_le

/-- **Lemma 2 (Centered Shifted Binomial Log Bound, `[KP17-E7]`):**
For `n ≥ 1`, `k ≤ n`, and `0 ≤ c` with `|k - n/2| ≥ c * √(n * log n)`,
`Nat.choose n k ≤ exp (5/2) * (2^n / √(n + 1)) * n^(-2 * c^2)`. -/
theorem lemma2_choose_shifted_log_bound {n k : Nat} {c : ℝ}
    (hn : 1 ≤ n) (hkn : k ≤ n) (hc0 : 0 ≤ c)
    (hshift : c * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ |(k : ℝ) - (n : ℝ) / 2|) :
    (Nat.choose n k : ℝ) ≤
      Real.exp (5 / 2) * ((2 : ℝ) ^ n / Real.sqrt ((n : ℝ) + 1)) * (n : ℝ) ^ (-2 * c ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hstep := lemma2_choose_le_central_mul_exp hkn
  have hmid := lemma2_central_binom_le n
  have hcomb : (Nat.choose n k : ℝ) ≤
      ((2 : ℝ) ^ n / Real.sqrt ((n : ℝ) + 1)) *
        Real.exp (-2 * (stepDist n k : ℝ) ^ 2 / ((n : ℝ) + 1)) :=
    le_trans hstep (mul_le_mul_of_nonneg_right hmid (Real.exp_pos _).le)
  let d : ℝ := |(k : ℝ) - (n : ℝ) / 2|
  have hd_nn : 0 ≤ d := abs_nonneg _
  have hd_half : d ≤ (n : ℝ) / 2 := by
    dsimp only [d]
    rw [abs_le]
    have hkn_r : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
    constructor <;> linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
  have hstep_gap : -2 * (stepDist n k : ℝ) ^ 2 / ((n : ℝ) + 1) ≤
      5 / 2 - 2 * d ^ 2 / (n : ℝ) := by
    by_cases hd1 : 1 ≤ d
    · have hst_ge : d - 1 ≤ (stepDist n k : ℝ) := by
        unfold stepDist
        by_cases hlow : k ≤ n / 2
        · simp only [hlow, ↓reduceIte]
          have hle : (k : ℝ) ≤ (n : ℝ) / 2 := by
            have : 2 * k ≤ n := by omega
            have : (2 * k : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
            linarith
          have hd_eq : d = (n : ℝ) / 2 - (k : ℝ) := by
            dsimp only [d]
            rw [abs_of_nonpos (by linarith)]
            ring
          have hdiv : (n : ℝ) / 2 - 1 / 2 ≤ ((n / 2 : Nat) : ℝ) := by
            rcases Nat.even_or_odd n with ⟨r, hr⟩ | ⟨r, hr⟩
            · have : n / 2 = r := by omega
              rw [this]; have : (n : ℝ) = 2 * (r : ℝ) := by exact_mod_cast (by omega : n = 2 * r)
              linarith
            · have : n / 2 = r := by omega
              rw [this]; have : (n : ℝ) = 2 * (r : ℝ) + 1 := by exact_mod_cast (by omega : n = 2 * r + 1)
              linarith
          rw [Nat.cast_sub hlow, hd_eq]
          linarith
        · simp only [hlow, ↓reduceIte]
          have hgt : (n : ℝ) / 2 < (k : ℝ) := by
            have : n < 2 * k := by omega
            have : (n : ℝ) < 2 * (k : ℝ) := by exact_mod_cast this
            linarith
          have hd_eq : d = (k : ℝ) - (n : ℝ) / 2 := abs_of_pos (by linarith)
          have hsub_le : (n + 1) / 2 ≤ k := by omega
          have hdiv : (((n + 1) / 2 : Nat) : ℝ) ≤ (n : ℝ) / 2 + 1 / 2 := by
            rcases Nat.even_or_odd n with ⟨r, hr⟩ | ⟨r, hr⟩
            · have : (n + 1) / 2 = r := by omega
              rw [this]; have : (n : ℝ) = 2 * (r : ℝ) := by exact_mod_cast (by omega : n = 2 * r)
              linarith
            · have : (n + 1) / 2 = r + 1 := by omega
              rw [this]; have : (n : ℝ) = 2 * (r : ℝ) + 1 := by exact_mod_cast (by omega : n = 2 * r + 1)
              push_cast; linarith
          rw [Nat.cast_sub hsub_le, hd_eq]
          linarith
      have hsq_st : d ^ 2 - (n : ℝ) ≤ (stepDist n k : ℝ) ^ 2 := by
        have h1 : (d - 1) ^ 2 ≤ (stepDist n k : ℝ) ^ 2 := by
          have : 0 ≤ d - 1 := by linarith
          nlinarith
        have h2 : 2 * d ≤ (n : ℝ) := by linarith
        nlinarith
      have hdiv_1 : (2 * (d ^ 2 - (n : ℝ))) / ((n : ℝ) + 1) ≤
          2 * (stepDist n k : ℝ) ^ 2 / ((n : ℝ) + 1) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      have h2dn : 2 * d ^ 2 / (n : ℝ) - 5 / 2 ≤ (2 * (d ^ 2 - (n : ℝ))) / ((n : ℝ) + 1) := by
        have hsub_eq : 2 * d ^ 2 / (n : ℝ) - 5 / 2 =
            (4 * d ^ 2 - 5 * (n : ℝ)) / (2 * (n : ℝ)) := by
          field_simp [hn_pos.ne']
          ring
        rw [hsub_eq, div_le_div_iff₀ (by positivity) (by positivity)]
        have hsq_d : d ^ 2 ≤ (n : ℝ) ^ 2 / 4 := by nlinarith
        have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith
      rw [show -2 * (stepDist n k : ℝ) ^ 2 / ((n : ℝ) + 1) =
          -(2 * (stepDist n k : ℝ) ^ 2 / ((n : ℝ) + 1)) by ring]
      rw [show 5 / 2 - 2 * d ^ 2 / (n : ℝ) = -(2 * d ^ 2 / (n : ℝ) - 5 / 2) by ring]
      linarith [hdiv_1, h2dn]
    · have hd_lt : d < 1 := lt_of_not_ge hd1
      have hsq_lt : 2 * d ^ 2 / (n : ℝ) ≤ 5 / 2 := by
        have hsq : d ^ 2 ≤ 1 := by nlinarith
        have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        rw [div_le_iff₀ hn_pos]
        nlinarith
      have hnn : -2 * (stepDist n k : ℝ) ^ 2 / ((n : ℝ) + 1) ≤ 0 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [sq_nonneg (stepDist n k : ℝ)]
      linarith
  have hd_sq : c ^ 2 * ((n : ℝ) * Real.log (n : ℝ)) ≤ d ^ 2 := by
    have hsq_r : (c * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) ^ 2 ≤ d ^ 2 :=
      pow_le_pow_left₀ (by positivity) hshift 2
    have hmul_sq : (c * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) ^ 2 =
        c ^ 2 * ((n : ℝ) * Real.log (n : ℝ)) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith [hmul_sq, hsq_r]
  have hc_log : -2 * d ^ 2 / (n : ℝ) ≤ -2 * c ^ 2 * Real.log (n : ℝ) := by
    have hdiv : 2 * c ^ 2 * Real.log (n : ℝ) ≤ 2 * d ^ 2 / (n : ℝ) := by
      rw [le_div_iff₀ hn_pos]
      nlinarith
    rw [show -2 * d ^ 2 / (n : ℝ) = -(2 * d ^ 2 / (n : ℝ)) by ring]
    rw [show -2 * c ^ 2 * Real.log (n : ℝ) = -(2 * c ^ 2 * Real.log (n : ℝ)) by ring]
    linarith
  have hexp_all : Real.exp (-2 * (stepDist n k : ℝ) ^ 2 / ((n : ℝ) + 1)) ≤
      Real.exp (5 / 2) * (n : ℝ) ^ (-2 * c ^ 2) := by
    have h1 : 5 / 2 - 2 * d ^ 2 / (n : ℝ) ≤ 5 / 2 + -2 * c ^ 2 * Real.log (n : ℝ) := by
      have hsub_eq : 5 / 2 - 2 * d ^ 2 / (n : ℝ) = 5 / 2 + (-2 * d ^ 2 / (n : ℝ)) := by ring
      linarith only [hc_log, hsub_eq]
    have hle_exp : -2 * (stepDist n k : ℝ) ^ 2 / ((n : ℝ) + 1) ≤
        5 / 2 + -2 * c ^ 2 * Real.log (n : ℝ) :=
      le_trans hstep_gap h1
    calc Real.exp (-2 * (stepDist n k : ℝ) ^ 2 / ((n : ℝ) + 1))
        ≤ Real.exp (5 / 2 + -2 * c ^ 2 * Real.log (n : ℝ)) :=
          Real.exp_le_exp.mpr hle_exp
      _ = Real.exp (5 / 2) * Real.exp (-2 * c ^ 2 * Real.log (n : ℝ)) := Real.exp_add _ _
      _ = Real.exp (5 / 2) * (n : ℝ) ^ (-2 * c ^ 2) := by
          rw [Real.rpow_def_of_pos hn_pos, mul_comm (Real.log (n : ℝ))]
  calc (Nat.choose n k : ℝ)
      ≤ ((2 : ℝ) ^ n / Real.sqrt ((n : ℝ) + 1)) *
          Real.exp (-2 * (stepDist n k : ℝ) ^ 2 / ((n : ℝ) + 1)) := hcomb
    _ ≤ ((2 : ℝ) ^ n / Real.sqrt ((n : ℝ) + 1)) * (Real.exp (5 / 2) * (n : ℝ) ^ (-2 * c ^ 2)) :=
        mul_le_mul_of_nonneg_left hexp_all (by positivity)
    _ = Real.exp (5 / 2) * ((2 : ℝ) ^ n / Real.sqrt ((n : ℝ) + 1)) * (n : ℝ) ^ (-2 * c ^ 2) := by
        ring

end StirlingAndLemma2

/-! ## Section 4: LYM Inequality & Hypergeometric Bounds (`Lemmas 3–5`) -/

section LYMAndHypergeometric

/-- A family `𝒜` of subsets of `Fin m` is an antichain supported on `S₀` if every member of `𝒜`
is contained in `S₀` and no distinct members satisfy `A ⊆ B`. -/
def IsAntichainOn {m : Nat} (S₀ : Finset (Fin m)) (𝒜 : Finset (Finset (Fin m))) : Prop :=
  (∀ A ∈ 𝒜, A ⊆ S₀) ∧ ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ⊆ B → A = B

/-- **Lubell–Yamamoto–Meshalkin (LYM) Inequality on `S₀`:**
For any antichain `𝒜` supported on `S₀`, `∑ A ∈ 𝒜, 1 / Nat.choose S₀.card A.card ≤ 1`. -/
theorem lym_inequality_on {m : Nat} (S₀ : Finset (Fin m)) {𝒜 : Finset (Finset (Fin m))}
    (hanti : IsAntichainOn S₀ 𝒜) :
    ∑ A ∈ 𝒜, (1 : ℝ) / (Nat.choose S₀.card A.card : ℝ) ≤ 1 := by
  let k : Nat := S₀.card
  let e0 : { x : Fin m // x ∈ S₀ } ≃ Fin k := Fintype.equivFinOfCardEq (Fintype.card_coe S₀)
  let e : Fin k ≃ { x : Fin m // x ∈ S₀ } := e0.symm
  let permMatches (σ : Equiv.Perm (Fin k)) (A : Finset (Fin m)) : Prop :=
    ∀ i : Fin k, i.val < A.card → (e (σ i)).1 ∈ A
  let fiberPerm (A : Finset (Fin m)) : Finset (Equiv.Perm (Fin k)) :=
    Finset.univ.filter fun σ => permMatches σ A
  have hdisj : (𝒜 : Set (Finset (Fin m))).PairwiseDisjoint fiberPerm := by
    intro A hA B hB hAB
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro σ hσA hσB
    have hmA := (Finset.mem_filter.mp hσA).2
    have hmB := (Finset.mem_filter.mp hσB).2
    have hpref_sub : ∀ {C D : Finset (Fin m)}, C ∈ 𝒜 → D ∈ 𝒜 →
        permMatches σ C → permMatches σ D → C.card ≤ D.card → C ⊆ D := by
      intro C D hC_mem _ hC hD hCD
      have hCk : C.card ≤ k := Finset.card_le_card (hanti.1 C hC_mem)
      have hinj : Function.Injective (fun i : Fin C.card =>
          (e (σ ⟨i.val, lt_of_lt_of_le i.isLt hCk⟩)).1) := by
        intro a b h
        have h1 : e (σ ⟨a.val, lt_of_lt_of_le a.isLt hCk⟩) =
            e (σ ⟨b.val, lt_of_lt_of_le b.isLt hCk⟩) := Subtype.ext h
        exact Fin.ext (congrArg (Fin.val (n := k)) (σ.injective (e.injective h1)))
      let preC : Finset (Fin m) :=
        (Finset.univ : Finset (Fin C.card)).image fun i =>
          (e (σ ⟨i.val, lt_of_lt_of_le i.isLt hCk⟩)).1
      have hpre_eq : preC = C := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro x hx
          rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
          exact hC ⟨i.val, lt_of_lt_of_le i.isLt hCk⟩ i.isLt
        · rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_fin]
      intro x hx
      rw [← hpre_eq, Finset.mem_image] at hx
      rcases hx with ⟨i, _, rfl⟩
      exact hD ⟨i.val, lt_of_lt_of_le i.isLt hCk⟩ (lt_of_lt_of_le i.isLt hCD)
    rcases le_total A.card B.card with hAB_le | hBA_le
    · exact hAB (hanti.2 A hA B hB (hpref_sub hA hB hmA hmB hAB_le))
    · exact hAB (hanti.2 B hB A hA (hpref_sub hB hA hmB hmA hBA_le)).symm
  have hfib_card : ∀ A ∈ 𝒜, (fiberPerm A).card =
      Nat.factorial (k - A.card) * Nat.factorial A.card := by
    intro A hA
    have hAS : A ⊆ S₀ := hanti.1 A hA
    have hAk : A.card ≤ k := Finset.card_le_card hAS
    let A_idx : Finset (Fin k) := Finset.univ.filter fun y : Fin k => (e y).1 ∈ A
    have hA_idx_card : A_idx.card = A.card := by
      refine Finset.card_bij (fun y _ => (e y).1)
        (fun y hy => (Finset.mem_filter.mp hy).2)
        (fun y₁ _ y₂ _ h => e.injective (Subtype.ext h)) ?_
      intro x hx
      exact ⟨e.symm ⟨x, hAS hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hx]⟩, by simp⟩
    have hfilt : fiberPerm A = Finset.univ.filter fun σ : Equiv.Perm (Fin k) =>
        ∀ i ∈ (Finset.univ : Finset (Fin A.card)),
          σ ⟨i.val, lt_of_lt_of_le i.isLt hAk⟩ ∈ A_idx := by
      ext σ
      simp only [fiberPerm, permMatches, A_idx, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h i _ => h ⟨i.val, lt_of_lt_of_le i.isLt hAk⟩ i.isLt,
        fun h i hi => h ⟨i.val, hi⟩ trivial⟩
    rw [hfilt, card_perm_maps_subset hAk A_idx Finset.univ, Finset.card_univ, Fintype.card_fin,
      hA_idx_card, Nat.descFactorial_self]
  have hsum_le : ∑ A ∈ 𝒜, (Nat.factorial (k - A.card) * Nat.factorial A.card) ≤
      Nat.factorial k := by
    calc ∑ A ∈ 𝒜, (Nat.factorial (k - A.card) * Nat.factorial A.card)
        = ∑ A ∈ 𝒜, (fiberPerm A).card := Finset.sum_congr rfl fun A hA => (hfib_card A hA).symm
      _ = (𝒜.biUnion fiberPerm).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin k))).card := Finset.card_le_univ _
      _ = Nat.factorial k := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hk_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hterm : ∀ A ∈ 𝒜, (1 : ℝ) / (Nat.choose S₀.card A.card : ℝ) =
      ((Nat.factorial (k - A.card) * Nat.factorial A.card : Nat) : ℝ) / (Nat.factorial k : ℝ) := by
    intro A hA
    have hAk : A.card ≤ k := Finset.card_le_card (hanti.1 A hA)
    have hch_pos : (0 : ℝ) < (Nat.choose k A.card : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hAk)
    have hfac : (Nat.choose k A.card : ℝ) *
        ((Nat.factorial (k - A.card) * Nat.factorial A.card : Nat) : ℝ) = (Nat.factorial k : ℝ) := by
      exact_mod_cast (by
        rw [Nat.mul_comm (Nat.factorial (k - A.card)), ← Nat.mul_assoc]
        exact Nat.choose_mul_factorial_mul_factorial hAk)
    change (1 : ℝ) / (Nat.choose k A.card : ℝ) = _
    field_simp [hk_pos.ne', hch_pos.ne']
    linarith only [hfac]
  calc ∑ A ∈ 𝒜, (1 : ℝ) / (Nat.choose S₀.card A.card : ℝ)
      = (∑ A ∈ 𝒜, ((Nat.factorial (k - A.card) * Nat.factorial A.card : Nat) : ℝ)) /
          (Nat.factorial k : ℝ) := by
          rw [Finset.sum_congr rfl hterm, Finset.sum_div]
    _ ≤ (Nat.factorial k : ℝ) / (Nat.factorial k : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hsum_le) hk_pos.le
    _ = 1 := div_self hk_pos.ne'

private theorem descFactorial_mul_factorial_sub {n k : Nat} (hkn : k ≤ n) :
    Nat.descFactorial n k * Nat.factorial (n - k) = Nat.factorial n := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_comm (Nat.factorial k),
    Nat.choose_mul_factorial_mul_factorial hkn]

private theorem descFactorial_choose_quot {m k t l : Nat}
    (hkm : k ≤ m) (hlk : l ≤ k) (hlt : l ≤ t) (htl : t - l ≤ m - k) :
    (Nat.choose (m - k) (t - l) : ℝ) / (Nat.choose m t : ℝ) =
      (Nat.descFactorial t l : ℝ) * (Nat.descFactorial (m - t) (k - l) : ℝ) /
        (Nat.descFactorial m k : ℝ) := by
  have htm : t ≤ m := by omega
  have hkt_mt : k - l ≤ m - t := by omega
  have hch_pos : (0 : ℝ) < (Nat.choose m t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos htm)
  have hmd_pos : (0 : ℝ) < (Nat.descFactorial m k : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hkm)
  rw [div_eq_div_iff hch_pos.ne' hmd_pos.ne']
  have hsub_eq : m - k - (t - l) = m - t - (k - l) := by omega
  have h1 : Nat.choose (m - k) (t - l) * Nat.factorial (t - l) *
      Nat.factorial (m - t - (k - l)) = Nat.factorial (m - k) := by
    simpa [hsub_eq] using Nat.choose_mul_factorial_mul_factorial htl
  have h2 : Nat.choose m t * Nat.factorial t * Nat.factorial (m - t) = Nat.factorial m :=
    Nat.choose_mul_factorial_mul_factorial htm
  have h3 := descFactorial_mul_factorial_sub hkm
  have h4 := descFactorial_mul_factorial_sub hlt
  have h5 := descFactorial_mul_factorial_sub hkt_mt
  have hnat : Nat.choose (m - k) (t - l) * m.descFactorial k =
      t.descFactorial l * (m - t).descFactorial (k - l) * Nat.choose m t := by
    have hf_pos : 0 < Nat.factorial (t - l) * Nat.factorial (m - t - (k - l)) :=
      Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    refine Nat.eq_of_mul_eq_mul_right hf_pos ?_
    calc Nat.choose (m - k) (t - l) * m.descFactorial k *
          (Nat.factorial (t - l) * Nat.factorial (m - t - (k - l)))
        = (Nat.choose (m - k) (t - l) * Nat.factorial (t - l) *
            Nat.factorial (m - t - (k - l))) * m.descFactorial k := by ring
      _ = Nat.factorial (m - k) * m.descFactorial k := by rw [h1]
      _ = Nat.factorial m := by rw [Nat.mul_comm, h3]
      _ = Nat.choose m t * Nat.factorial t * Nat.factorial (m - t) := h2.symm
      _ = Nat.choose m t * (t.descFactorial l * Nat.factorial (t - l)) *
            ((m - t).descFactorial (k - l) * Nat.factorial (m - t - (k - l))) := by rw [h4, h5]
      _ = t.descFactorial l * (m - t).descFactorial (k - l) * Nat.choose m t *
            (Nat.factorial (t - l) * Nat.factorial (m - t - (k - l))) := by ring
  exact_mod_cast hnat

/-- **Lemma 5 (Hypergeometric Upper Tail Bound):**
For `1 ≤ m`, `t ≤ m`, `S₀ ⊆ Fin m`, `Pr[l ≤ |T ∩ S₀|] ≤ (t * |S₀| / m)^l`. -/
theorem lemma5_hypergeom_tail_le {m t l : Nat} (hm : 1 ≤ m) (htm : t ≤ m)
    (S₀ : Finset (Fin m)) :
    probEvent (subsetCardDist htm) (fun T => l ≤ (T.1 ∩ S₀).card) ≤
      ((t : ℝ) * (S₀.card : ℝ) / (m : ℝ)) ^ l := by
  by_cases hlt : l ≤ t
  · have hcov :
        (Finset.univ.filter fun T : SubsetCard m t => l ≤ (T.1 ∩ S₀).card) ⊆
          (S₀.powersetCard l).biUnion fun R =>
            Finset.univ.filter fun T : SubsetCard m t => T.1 ∩ R = R := by
      intro T hT
      obtain ⟨R, hRS, hRl⟩ := Finset.exists_subset_card_eq (Finset.mem_filter.mp hT).2
      refine Finset.mem_biUnion.mpr ⟨R, Finset.mem_powersetCard.mpr
        ⟨Finset.Subset.trans hRS Finset.inter_subset_right, hRl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      ext x
      simp only [Finset.mem_inter]
      exact ⟨fun hx => hx.2, fun hx => ⟨Finset.inter_subset_left (hRS hx), hx⟩⟩
    have hcard_le :
        (Finset.univ.filter fun T : SubsetCard m t => l ≤ (T.1 ∩ S₀).card).card ≤
          Nat.choose S₀.card l * Nat.choose (m - l) (t - l) := by
      calc _ ≤ ((S₀.powersetCard l).biUnion fun R =>
              Finset.univ.filter fun T : SubsetCard m t => T.1 ∩ R = R).card :=
            Finset.card_le_card hcov
        _ ≤ ∑ R ∈ S₀.powersetCard l,
              (Finset.univ.filter fun T : SubsetCard m t => T.1 ∩ R = R).card :=
            Finset.card_biUnion_le
        _ = ∑ _R ∈ S₀.powersetCard l, Nat.choose (m - l) (t - l) := by
            refine Finset.sum_congr rfl fun R hR => ?_
            have hRl := (Finset.mem_powersetCard.mp hR).2
            rw [card_subsetCard_inter_eq R R Finset.Subset.rfl, hRl]
            simp [hlt]
        _ = Nat.choose S₀.card l * Nat.choose (m - l) (t - l) := by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard]
    have hprob_le :
        probEvent (subsetCardDist htm) (fun T => l ≤ (T.1 ∩ S₀).card) ≤
          (Nat.choose S₀.card l : ℝ) *
            ((Nat.choose (m - l) (t - l) : ℝ) / (Nat.choose m t : ℝ)) := by
      unfold probEvent subsetCardDist unifProbDist
      simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_subsetCard,
        ← div_eq_mul_inv]
      have hcard_r :
          ((Finset.univ.filter fun T : SubsetCard m t => l ≤ (T.1 ∩ S₀).card).card : ℝ) ≤
            ((Nat.choose S₀.card l * Nat.choose (m - l) (t - l) : Nat) : ℝ) := by
        exact_mod_cast hcard_le
      have hd := div_le_div_of_nonneg_right hcard_r (Nat.cast_nonneg (Nat.choose m t))
      push_cast at hd
      calc ((Finset.univ.filter fun T : SubsetCard m t => l ≤ (T.1 ∩ S₀).card).card : ℝ) /
              (Nat.choose m t : ℝ)
          ≤ (Nat.choose S₀.card l : ℝ) * (Nat.choose (m - l) (t - l) : ℝ) /
              (Nat.choose m t : ℝ) := hd
        _ = (Nat.choose S₀.card l : ℝ) *
              ((Nat.choose (m - l) (t - l) : ℝ) / (Nat.choose m t : ℝ)) := by ring
    have hlm : l ≤ m := le_trans hlt htm
    have hch_eq : (Nat.choose (m - l) (t - l) : ℝ) / (Nat.choose m t : ℝ) =
        (Nat.descFactorial t l : ℝ) / (Nat.descFactorial m l : ℝ) := by
      have hq := descFactorial_choose_quot hlm le_rfl hlt (by omega)
      simp only [Nat.sub_self, Nat.descFactorial_zero, Nat.cast_one, mul_one] at hq
      exact hq
    have hdesc_rat : (Nat.descFactorial t l : ℝ) / (Nat.descFactorial m l : ℝ) ≤
        ((t : ℝ) / (m : ℝ)) ^ l := by
      have hnat : t.descFactorial l * m ^ l ≤ t ^ l * m.descFactorial l := by
        clear hprob_le hch_eq hcard_le hcov
        induction l with
        | zero => simp
        | succ j ih =>
            have hjt : j ≤ t := by omega
            have hjm : j ≤ m := by omega
            rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.pow_succ, Nat.pow_succ]
            have hstep : (t - j) * m ≤ t * (m - j) := by
              zify [hjt, hjm]
              nlinarith only [show (t : Int) ≤ (m : Int) by exact_mod_cast htm]
            calc (t - j) * t.descFactorial j * (m ^ j * m)
                = ((t - j) * m) * (t.descFactorial j * m ^ j) := by ring
              _ ≤ (t * (m - j)) * (t ^ j * m.descFactorial j) :=
                  Nat.mul_le_mul hstep (ih (by omega) (by omega))
              _ = t ^ j * t * ((m - j) * m.descFactorial j) := by ring
      have hm_pos : (0 : ℝ) < (m : ℝ) ^ l := pow_pos (Nat.cast_pos.mpr hm) l
      have hmd_pos : (0 : ℝ) < (Nat.descFactorial m l : ℝ) :=
        Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hlm)
      rw [div_pow, div_le_div_iff₀ hmd_pos hm_pos]
      exact_mod_cast hnat
    have hch_S₀ : (Nat.choose S₀.card l : ℝ) ≤ (S₀.card : ℝ) ^ l := by
      have hnat : Nat.choose S₀.card l ≤ S₀.card ^ l := calc
        Nat.choose S₀.card l
            ≤ Nat.choose S₀.card l * Nat.factorial l :=
              Nat.le_mul_of_pos_right _ (Nat.factorial_pos l)
        _ = S₀.card.descFactorial l := by
              rw [Nat.mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
        _ ≤ S₀.card ^ l := Nat.descFactorial_le_pow S₀.card l
      exact_mod_cast hnat
    calc probEvent (subsetCardDist htm) (fun T => l ≤ (T.1 ∩ S₀).card)
        ≤ (Nat.choose S₀.card l : ℝ) *
            ((Nat.descFactorial t l : ℝ) / (Nat.descFactorial m l : ℝ)) := by
            rwa [hch_eq] at hprob_le
      _ ≤ (S₀.card : ℝ) ^ l * ((t : ℝ) / (m : ℝ)) ^ l :=
          mul_le_mul hch_S₀ hdesc_rat (by positivity) (by positivity)
      _ = ((t : ℝ) * (S₀.card : ℝ) / (m : ℝ)) ^ l := by rw [← mul_pow]; ring_nf
  · have hempty :
        (Finset.univ.filter fun T : SubsetCard m t => l ≤ (T.1 ∩ S₀).card) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro T _ hT
      have hle : (T.1 ∩ S₀).card ≤ T.1.card := Finset.card_le_card Finset.inter_subset_left
      rw [T.2] at hle
      omega
    have hz : probEvent (subsetCardDist htm) (fun T => l ≤ (T.1 ∩ S₀).card) = 0 := by
      unfold probEvent
      rw [← Finset.sum_filter, hempty, Finset.sum_empty]
    rw [hz]; positivity

private noncomputable def binEnt (x : ℝ) : ℝ :=
  -x * Real.log x - (1 - x) * Real.log (1 - x)

private theorem binEnt_hasDerivAt {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt binEnt (Real.log (1 - x) - Real.log x) x := by
  have h1x : 0 < 1 - x := by linarith
  have hxlog : HasDerivAt (fun y : ℝ => -(y * Real.log y)) (-(1 * Real.log x + x * x⁻¹)) x :=
    ((hasDerivAt_id x).mul (Real.hasDerivAt_log hx0.ne')).neg
  have hsub : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
  have hlog1x : HasDerivAt (fun y : ℝ => Real.log (1 - y)) (-1 / (1 - x)) x := by
    convert hsub.log h1x.ne' using 1
  have h1xlog : HasDerivAt (fun y : ℝ => (1 - y) * Real.log (1 - y))
      ((-1) * Real.log (1 - x) + (1 - x) * (-1 / (1 - x))) x := hsub.mul hlog1x
  convert hxlog.sub h1xlog using 1
  · ext y; simp [binEnt]
  · field_simp [hx0.ne', h1x.ne']; ring

private theorem nonneg_of_deriv_mono_zero {f f' : ℝ → ℝ} {δ p x : ℝ}
    (hsub : Set.Icc δ (1 - δ) ⊆ Set.Ioo 0 1)
    (hp : p ∈ Set.Icc δ (1 - δ)) (hx : x ∈ Set.Icc δ (1 - δ))
    (hderiv : ∀ y ∈ Set.Ioo 0 1, HasDerivAt f (f' y) y)
    (hmono : MonotoneOn f' (Set.Icc δ (1 - δ)))
    (hfp : f p = 0) (hf'p : f' p = 0) : 0 ≤ f x := by
  rcases le_total p x with hpx | hxp
  · have hm : MonotoneOn f (Set.Icc p (1 - δ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc p (1 - δ)) ?_ ?_ ?_
      · intro y hy; exact (hderiv y (hsub ⟨le_trans hp.1 hy.1, hy.2⟩)).continuousAt.continuousWithinAt
      · intro y hy
        exact (hderiv y (hsub ⟨le_trans hp.1 (interior_subset hy).1,
          (interior_subset hy).2⟩)).differentiableAt.differentiableWithinAt
      · intro y hy
        have hyc : y ∈ Set.Icc δ (1 - δ) :=
          ⟨le_trans hp.1 (interior_subset hy).1, (interior_subset hy).2⟩
        rw [(hderiv y (hsub hyc)).deriv, ← hf'p]
        exact hmono hp hyc (interior_subset hy).1
    have hle := hm ⟨le_rfl, hp.2⟩ ⟨hpx, hx.2⟩ hpx
    rwa [hfp] at hle
  · have ha : AntitoneOn f (Set.Icc δ p) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc δ p) ?_ ?_ ?_
      · intro y hy; exact (hderiv y (hsub ⟨hy.1, le_trans hy.2 hp.2⟩)).continuousAt.continuousWithinAt
      · intro y hy
        exact (hderiv y (hsub ⟨(interior_subset hy).1,
          le_trans (interior_subset hy).2 hp.2⟩)).differentiableAt.differentiableWithinAt
      · intro y hy
        have hyc : y ∈ Set.Icc δ (1 - δ) :=
          ⟨(interior_subset hy).1, le_trans (interior_subset hy).2 hp.2⟩
        rw [(hderiv y (hsub hyc)).deriv, ← hf'p]
        exact hmono hyc hp (interior_subset hy).2
    have hle := ha ⟨hx.1, hxp⟩ ⟨hp.1, le_rfl⟩ hxp
    rwa [hfp] at hle

private theorem binEnt_taylor_bounds {δ p x : ℝ} (hδ0 : 0 < δ)
    (hp : p ∈ Set.Icc δ (1 - δ)) (hx : x ∈ Set.Icc δ (1 - δ)) :
    0 ≤ binEnt p + (Real.log (1 - p) - Real.log p) * (x - p) - binEnt x ∧
      binEnt p + (Real.log (1 - p) - Real.log p) * (x - p) - binEnt x ≤
        (1 / δ) * (x - p) ^ 2 := by
  let D : ℝ → ℝ := fun y => binEnt p + (Real.log (1 - p) - Real.log p) * (y - p) - binEnt y
  let D' : ℝ → ℝ := fun y => (Real.log (1 - p) - Real.log p) - (Real.log (1 - y) - Real.log y)
  let φ : ℝ → ℝ := fun y => (1 / δ) * (y - p) ^ 2 - D y
  let φ' : ℝ → ℝ := fun y => (2 / δ) * (y - p) - D' y
  have hIcc_sub : Set.Icc δ (1 - δ) ⊆ Set.Ioo 0 1 := fun y hy =>
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hD_deriv : ∀ y ∈ Set.Ioo 0 1, HasDerivAt D (D' y) y := by
    intro y hy
    have hlin : HasDerivAt (fun z : ℝ => binEnt p + (Real.log (1 - p) - Real.log p) * (z - p))
        (Real.log (1 - p) - Real.log p) y := by
      have ha : HasDerivAt (fun z : ℝ => z - p) 1 y := by
        simpa using (hasDerivAt_id y).sub_const p
      simpa using (ha.const_mul (Real.log (1 - p) - Real.log p)).const_add (binEnt p)
    exact hlin.sub (binEnt_hasDerivAt hy.1 hy.2)
  have hD'_deriv : ∀ y ∈ Set.Ioo 0 1, HasDerivAt D' (1 / (y * (1 - y))) y := by
    intro y hy
    have h1y : 0 < 1 - y := by linarith [hy.2]
    have hlog1 : HasDerivAt (fun z : ℝ => Real.log (1 - z)) (-1 / (1 - y)) y := by
      have hs : HasDerivAt (fun z : ℝ => 1 - z) (-1) y := by
        simpa using (hasDerivAt_id y).const_sub (1 : ℝ)
      convert hs.log h1y.ne' using 1
    convert (hasDerivAt_const y (Real.log (1 - p) - Real.log p)).sub
      (hlog1.sub (Real.hasDerivAt_log hy.1.ne')) using 1
    field_simp [hy.1.ne', h1y.ne']; ring
  have hD'_mono : MonotoneOn D' (Set.Icc δ (1 - δ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc δ (1 - δ)) ?_ ?_ ?_
    · intro y hy; exact (hD'_deriv y (hIcc_sub hy)).continuousAt.continuousWithinAt
    · intro y hy; exact (hD'_deriv y (hIcc_sub (interior_subset hy))).differentiableAt.differentiableWithinAt
    · intro y hy
      have hyi := hIcc_sub (interior_subset hy)
      rw [(hD'_deriv y hyi).deriv]
      exact div_nonneg (by norm_num) (mul_nonneg hyi.1.le (by linarith [hyi.2]))
  have hφ_deriv : ∀ y ∈ Set.Ioo 0 1, HasDerivAt φ (φ' y) y := by
    intro y hy
    have hsq : HasDerivAt (fun z : ℝ => (1 / δ) * (z - p) ^ 2) ((2 / δ) * (y - p)) y := by
      have ha : HasDerivAt (fun z : ℝ => z - p) 1 y := by
        simpa using (hasDerivAt_id y).sub_const p
      convert (ha.pow 2).const_mul (1 / δ) using 1; ring
    exact hsq.sub (hD_deriv y hy)
  have hφ'_deriv : ∀ y ∈ Set.Ioo 0 1, HasDerivAt φ' (2 / δ - 1 / (y * (1 - y))) y := by
    intro y hy
    have ha : HasDerivAt (fun z : ℝ => z - p) 1 y := by
      simpa using (hasDerivAt_id y).sub_const p
    have hlin : HasDerivAt (fun z : ℝ => (2 / δ) * (z - p)) (2 / δ) y := by
      simpa using ha.const_mul (2 / δ)
    exact hlin.sub (hD'_deriv y hy)
  have hφ'_mono : MonotoneOn φ' (Set.Icc δ (1 - δ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc δ (1 - δ)) ?_ ?_ ?_
    · intro y hy; exact (hφ'_deriv y (hIcc_sub hy)).continuousAt.continuousWithinAt
    · intro y hy; exact (hφ'_deriv y (hIcc_sub (interior_subset hy))).differentiableAt.differentiableWithinAt
    · intro y hy
      have hyc := interior_subset hy
      have hyi := hIcc_sub hyc
      rw [(hφ'_deriv y hyi).deriv]
      have hprod : δ / 2 ≤ y * (1 - y) := by
        have hy1 : 0 ≤ y - δ := by linarith [hyc.1]
        have hy2 : 0 ≤ (1 - δ) - y := by linarith [hyc.2]
        nlinarith only [hy1, hy2, hδ0]
      have hdiv_le : 1 / (y * (1 - y)) ≤ 2 / δ := by
        rw [div_le_div_iff₀ (mul_pos hyi.1 (by linarith [hyi.2])) hδ0]
        linarith only [hprod]
      linarith only [hdiv_le]
  have hD_nn := nonneg_of_deriv_mono_zero hIcc_sub hp hx hD_deriv hD'_mono (by simp [D]) (by simp [D'])
  have hφ_nn := nonneg_of_deriv_mono_zero hIcc_sub hp hx hφ_deriv hφ'_mono
    (by simp [φ, D]) (by simp [φ', D'])
  exact ⟨hD_nn, by dsimp only [φ] at hφ_nn; linarith only [hφ_nn]⟩

private theorem exp_binEnt_eq {n r : Nat} (hr : 1 ≤ r) (hrn : r < n) :
    Real.exp ((n : ℝ) * binEnt ((r : ℝ) / (n : ℝ))) =
      ((n : ℝ) / Real.exp 1) ^ n /
        (((r : ℝ) / Real.exp 1) ^ r * (((n - r : Nat) : ℝ) / Real.exp 1) ^ (n - r)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hnr_pos : (0 : ℝ) < ((n - r : Nat) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1sub : (1 : ℝ) - (r : ℝ) / (n : ℝ) = ((n - r : Nat) : ℝ) / (n : ℝ) := by
    rw [Nat.cast_sub (by omega)]; field_simp [hn_pos.ne']
  have hsub : ((n - r : Nat) : ℝ) = (n : ℝ) - (r : ℝ) := Nat.cast_sub (by omega)
  have hlog_eq : (n : ℝ) * binEnt ((r : ℝ) / (n : ℝ)) =
      (n : ℝ) * Real.log (n : ℝ) - (r : ℝ) * Real.log (r : ℝ) -
        ((n - r : Nat) : ℝ) * Real.log ((n - r : Nat) : ℝ) := by
    unfold binEnt
    rw [h1sub, Real.log_div hr_pos.ne' hn_pos.ne', Real.log_div hnr_pos.ne' hn_pos.ne']
    have heq : (n : ℝ) * (-((r : ℝ) / (n : ℝ)) * (Real.log (r : ℝ) - Real.log (n : ℝ)) -
          ((n - r : Nat) : ℝ) / (n : ℝ) * (Real.log ((n - r : Nat) : ℝ) - Real.log (n : ℝ))) =
        ((r : ℝ) + ((n - r : Nat) : ℝ)) * Real.log (n : ℝ) -
          (r : ℝ) * Real.log (r : ℝ) -
          ((n - r : Nat) : ℝ) * Real.log ((n - r : Nat) : ℝ) := by
      field_simp [hn_pos.ne']; ring
    rw [heq, show (r : ℝ) + ((n - r : Nat) : ℝ) = (n : ℝ) by linarith only [hsub]]
  rw [hlog_eq, Real.exp_sub, Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul,
    Real.exp_nat_mul, Real.exp_log hn_pos, Real.exp_log hr_pos, Real.exp_log hnr_pos]
  have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  have he_pow : (Real.exp 1) ^ n = (Real.exp 1) ^ r * (Real.exp 1) ^ (n - r) := by
    rw [← pow_add, Nat.add_sub_cancel' (by omega : r ≤ n)]
  rw [div_pow, div_pow, div_pow, he_pow]
  have hr_ne : (r : ℝ) ^ r ≠ 0 := by positivity
  have hnr_ne : ((n - r : Nat) : ℝ) ^ (n - r) ≠ 0 := by positivity
  field_simp [he_ne, hr_ne, hnr_ne]

private theorem choose_stirling_bounds {n r : Nat} (hr : 1 ≤ r) (hrn : r < n) :
    Real.exp (-(7 / 6)) *
        Real.sqrt ((n : ℝ) / ((r : ℝ) * ((n - r : Nat) : ℝ))) *
        Real.exp ((n : ℝ) * binEnt ((r : ℝ) / (n : ℝ))) ≤ (Nat.choose n r : ℝ) ∧
      (Nat.choose n r : ℝ) ≤
        Real.exp (-(2 / 3)) *
          Real.sqrt ((n : ℝ) / ((r : ℝ) * ((n - r : Nat) : ℝ))) *
          Real.exp ((n : ℝ) * binEnt ((r : ℝ) / (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hnr_pos : (0 : ℝ) < ((n - r : Nat) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hch : (Nat.choose n r : ℝ) =
      (Nat.factorial n : ℝ) / ((Nat.factorial r : ℝ) * (Nat.factorial (n - r) : ℝ)) := by
    have hnat : Nat.choose n r * (Nat.factorial r * Nat.factorial (n - r)) = Nat.factorial n := by
      rw [← Nat.mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial (by omega)
    have hpos : (0 : ℝ) < (Nat.factorial r : ℝ) * (Nat.factorial (n - r) : ℝ) := by positivity
    rw [eq_div_iff hpos.ne']; exact_mod_cast hnat
  have hsqrt_eq : Real.sqrt (n : ℝ) / (Real.sqrt (r : ℝ) * Real.sqrt ((n - r : Nat) : ℝ)) =
      Real.sqrt ((n : ℝ) / ((r : ℝ) * ((n - r : Nat) : ℝ))) := by
    rw [← Real.sqrt_mul hr_pos.le, ← Real.sqrt_div hn_pos.le]
  rw [exp_binEnt_eq hr hrn]
  let P : ℝ := ((n : ℝ) / Real.exp 1) ^ n /
      (((r : ℝ) / Real.exp 1) ^ r * (((n - r : Nat) : ℝ) / Real.exp 1) ^ (n - r))
  change Real.exp (-(7 / 6)) * Real.sqrt ((n : ℝ) / ((r : ℝ) * ((n - r : Nat) : ℝ))) * P ≤
      (Nat.choose n r : ℝ) ∧
    (Nat.choose n r : ℝ) ≤
      Real.exp (-(2 / 3)) * Real.sqrt ((n : ℝ) / ((r : ℝ) * ((n - r : Nat) : ℝ))) * P
  have hfac_r := stirling_lower_bound (n := r) hr
  have hfac_r_hi := stirling_upper_bound (n := r) hr
  have hfac_nr := stirling_lower_bound (n := n - r) (by omega)
  have hfac_nr_hi := stirling_upper_bound (n := n - r) (by omega)
  constructor
  · have hden_le : (Nat.factorial r : ℝ) * (Nat.factorial (n - r) : ℝ) ≤
        (Real.exp 1 * Real.exp 1) *
          (((r : ℝ) / Real.exp 1) ^ r * (((n - r : Nat) : ℝ) / Real.exp 1) ^ (n - r)) *
          (Real.sqrt (r : ℝ) * Real.sqrt ((n - r : Nat) : ℝ)) := by
      have hm := mul_le_mul hfac_r_hi hfac_nr_hi (Nat.cast_nonneg _) (by positivity)
      linarith only [hm]
    have hfac_div := div_le_div₀ (Nat.cast_nonneg _) (stirling_lower_bound (n := n) (by omega))
      (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos r))
        (Nat.cast_pos.mpr (Nat.factorial_pos (n - r)))) hden_le
    rw [← hch] at hfac_div
    have hconst : Real.exp (-(7 / 6)) = Real.exp (5 / 6) / (Real.exp 1 * Real.exp 1) := by
      rw [← Real.exp_add, ← Real.exp_sub]; congr 1; norm_num
    refine le_trans ?_ hfac_div
    rw [hconst, ← hsqrt_eq]
    dsimp only [P]
    have h1 : Real.sqrt (r : ℝ) * Real.sqrt ((n - r : Nat) : ℝ) ≠ 0 := by positivity
    have h2 : ((r : ℝ) / Real.exp 1) ^ r * (((n - r : Nat) : ℝ) / Real.exp 1) ^ (n - r) ≠ 0 := by
      positivity
    have he2 : Real.exp 1 * Real.exp 1 ≠ 0 := by positivity
    field_simp [h1, h2, he2]; exact le_rfl
  · have hden_ge : (Real.exp (5 / 6) * Real.exp (5 / 6)) *
        (((r : ℝ) / Real.exp 1) ^ r * (((n - r : Nat) : ℝ) / Real.exp 1) ^ (n - r)) *
        (Real.sqrt (r : ℝ) * Real.sqrt ((n - r : Nat) : ℝ)) ≤
        (Nat.factorial r : ℝ) * (Nat.factorial (n - r) : ℝ) := by
      have hm := mul_le_mul hfac_r hfac_nr (by positivity) (by positivity)
      linarith only [hm]
    have hden_pos : (0 : ℝ) < (Real.exp (5 / 6) * Real.exp (5 / 6)) *
        (((r : ℝ) / Real.exp 1) ^ r * (((n - r : Nat) : ℝ) / Real.exp 1) ^ (n - r)) *
        (Real.sqrt (r : ℝ) * Real.sqrt ((n - r : Nat) : ℝ)) := by positivity
    have hfac_div := div_le_div₀ (by positivity) (stirling_upper_bound (n := n) (by omega))
      hden_pos hden_ge
    rw [← hch] at hfac_div
    have hconst : Real.exp (-(2 / 3)) = Real.exp 1 / (Real.exp (5 / 6) * Real.exp (5 / 6)) := by
      rw [← Real.exp_add, ← Real.exp_sub]; congr 1; norm_num
    refine le_trans hfac_div ?_
    rw [hconst, ← hsqrt_eq]
    dsimp only [P]
    have h1 : Real.sqrt (r : ℝ) * Real.sqrt ((n - r : Nat) : ℝ) ≠ 0 := by positivity
    have h2 : ((r : ℝ) / Real.exp 1) ^ r * (((n - r : Nat) : ℝ) / Real.exp 1) ^ (n - r) ≠ 0 := by
      positivity
    have he2 : Real.exp (5 / 6) * Real.exp (5 / 6) ≠ 0 := by positivity
    field_simp [h1, h2, he2]; exact le_rfl

private theorem hypergeom_step_cross_mul {m k t j : Nat}
    (hkm : k ≤ m) (hjk : j < k) (hj1_t : j + 1 ≤ t) (htm_j : t - (j + 1) ≤ m - k) :
    (j + 1) * (m - k - (t - (j + 1))) + (k + 1) * (t + 1) =
      (k - j) * (t - j) + (j + 1) * (m + 2) ∧
    ((Nat.choose k j * Nat.choose (m - k) (t - j)) * ((j + 1) * (t - j)) ≤
        (Nat.choose k (j + 1) * Nat.choose (m - k) (t - (j + 1))) * ((j + 1) * (t - j)) ↔
      (j + 1) * (m - k - (t - (j + 1))) ≤ (k - j) * (t - j)) := by
  have h1 : Nat.choose k (j + 1) * (j + 1) = Nat.choose k j * (k - j) := by
    have hs := Nat.choose_succ_right_eq k j; simpa [Nat.mul_comm] using hs
  have h2 : Nat.choose (m - k) (t - j) * (t - j) =
      Nat.choose (m - k) (t - (j + 1)) * (m - k - (t - (j + 1))) := by
    have htj : t - j = t - (j + 1) + 1 := by omega
    rw [htj]
    have hs := Nat.choose_succ_right_eq (m - k) (t - (j + 1))
    simpa [Nat.mul_comm] using hs
  have hident : (j + 1) * (m - k - (t - (j + 1))) + (k + 1) * (t + 1) =
      (k - j) * (t - j) + (j + 1) * (m + 2) := by
    zify [hkm, hjk.le, hj1_t, htm_j, show j ≤ t by omega]
    ring
  refine ⟨hident, ?_⟩
  have hA : (Nat.choose k j * Nat.choose (m - k) (t - j)) * ((j + 1) * (t - j)) =
      (Nat.choose k j * Nat.choose (m - k) (t - (j + 1))) *
        ((j + 1) * (m - k - (t - (j + 1)))) := by
    calc _ = (Nat.choose k j * (j + 1)) * (Nat.choose (m - k) (t - j) * (t - j)) := by ring
      _ = (Nat.choose k j * (j + 1)) *
            (Nat.choose (m - k) (t - (j + 1)) * (m - k - (t - (j + 1)))) := by rw [h2]
      _ = _ := by ring
  have hB : (Nat.choose k (j + 1) * Nat.choose (m - k) (t - (j + 1))) * ((j + 1) * (t - j)) =
      (Nat.choose k j * Nat.choose (m - k) (t - (j + 1))) * ((k - j) * (t - j)) := by
    calc _ = (Nat.choose k (j + 1) * (j + 1)) *
            (Nat.choose (m - k) (t - (j + 1)) * (t - j)) := by ring
      _ = (Nat.choose k j * (k - j)) * (Nat.choose (m - k) (t - (j + 1)) * (t - j)) := by rw [h1]
      _ = _ := by ring
  rw [hA, hB]
  constructor
  · intro hle
    exact Nat.le_of_mul_le_mul_left hle (Nat.mul_pos (Nat.choose_pos hjk.le) (Nat.choose_pos htm_j))
  · exact Nat.mul_le_mul_left _

private theorem hypergeom_unimodal_max {m k t l : Nat} (hkm : k ≤ m) (htm : t ≤ m) :
    hypergeomProb m k t l ≤ hypergeomProb m k t ((k + 1) * (t + 1) / (m + 2)) := by
  let l0 : Nat := (k + 1) * (t + 1) / (m + 2)
  have hstep_inc : ∀ j : Nat, (j + 1) * (m + 2) ≤ (k + 1) * (t + 1) →
      hypergeomProb m k t j ≤ hypergeomProb m k t (j + 1) := by
    intro j hj
    have hj1_t : j + 1 ≤ t := by
      by_contra hgt
      have h1 : (j + 1) * (m + 2) ≤ (m + 1) * (t + 1) :=
        le_trans hj (Nat.mul_le_mul_right _ (by omega))
      nlinarith only [h1, hgt]
    have hjk : j < k := by
      by_contra hge
      have h1 : (j + 1) * (m + 2) ≤ (j + 1) * (m + 1) := by
        have hlt : t ≤ m := htm
        have hjk' : k ≤ j := by omega
        calc (j + 1) * (m + 2) ≤ (k + 1) * (t + 1) := hj
          _ ≤ (j + 1) * (m + 1) := Nat.mul_le_mul (Nat.add_le_add_right hjk' 1)
              (Nat.add_le_add_right hlt 1)
      have h2 : m + 2 ≤ m + 1 := Nat.le_of_mul_le_mul_left h1 (Nat.succ_pos j)
      omega
    by_cases htm_j : t - (j + 1) ≤ m - k
    · unfold hypergeomProb
      simp only [hj1_t, show j ≤ t by omega, ↓reduceIte]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      have hcm := hypergeom_step_cross_mul hkm hjk hj1_t htm_j
      have hnat : (j + 1) * (m - k - (t - (j + 1))) ≤ (k - j) * (t - j) := by
        exact Nat.le_of_add_le_add_right <| calc
          (j + 1) * (m - k - (t - (j + 1))) + (j + 1) * (m + 2)
              ≤ (j + 1) * (m - k - (t - (j + 1))) + (k + 1) * (t + 1) := Nat.add_le_add_left hj _
          _ = (k - j) * (t - j) + (j + 1) * (m + 2) := hcm.1
      exact_mod_cast Nat.le_of_mul_le_mul_right (hcm.2.mpr hnat)
        (Nat.mul_pos (Nat.succ_pos j) (Nat.sub_pos_of_lt hj1_t))
    · have hz : Nat.choose (m - k) (t - j) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      unfold hypergeomProb
      simp only [hj1_t, show j ≤ t by omega, ↓reduceIte, hz, mul_zero, Nat.cast_zero, zero_div]
      positivity
  have hstep_dec : ∀ j : Nat, (k + 1) * (t + 1) ≤ (j + 1) * (m + 2) →
      hypergeomProb m k t (j + 1) ≤ hypergeomProb m k t j := by
    intro j hj
    by_cases hj1_t : j + 1 ≤ t
    · by_cases hjk : j < k
      · by_cases htm_j : t - j ≤ m - k
        · unfold hypergeomProb
          simp only [hj1_t, show j ≤ t by omega, ↓reduceIte]
          refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
          have htm_j1 : t - (j + 1) ≤ m - k := by omega
          have hcm := hypergeom_step_cross_mul hkm hjk hj1_t htm_j1
          have hle : (k - j) * (t - j) ≤ (j + 1) * (m - k - (t - (j + 1))) := by
            exact Nat.le_of_add_le_add_right <| calc
              (k - j) * (t - j) + (k + 1) * (t + 1)
                  ≤ (k - j) * (t - j) + (j + 1) * (m + 2) := Nat.add_le_add_left hj _
              _ = (j + 1) * (m - k - (t - (j + 1))) + (k + 1) * (t + 1) := hcm.1.symm
          have h1 : Nat.choose k (j + 1) * (j + 1) = Nat.choose k j * (k - j) := by
            have hs := Nat.choose_succ_right_eq k j; simpa [Nat.mul_comm] using hs
          have h2 : Nat.choose (m - k) (t - j) * (t - j) =
              Nat.choose (m - k) (t - (j + 1)) * (m - k - (t - (j + 1))) := by
            have htj : t - j = t - (j + 1) + 1 := by omega
            rw [htj]
            have hs := Nat.choose_succ_right_eq (m - k) (t - (j + 1))
            simpa [Nat.mul_comm] using hs
          have hnat : Nat.choose k (j + 1) * Nat.choose (m - k) (t - (j + 1)) ≤
              Nat.choose k j * Nat.choose (m - k) (t - j) := by
            refine Nat.le_of_mul_le_mul_right ?_
              (Nat.mul_pos (Nat.succ_pos j) (Nat.sub_pos_of_lt hj1_t))
            calc (Nat.choose k (j + 1) * Nat.choose (m - k) (t - (j + 1))) * ((j + 1) * (t - j))
                = (Nat.choose k (j + 1) * (j + 1)) *
                    (Nat.choose (m - k) (t - (j + 1)) * (t - j)) := by ring
              _ = (Nat.choose k j * (k - j)) *
                    (Nat.choose (m - k) (t - (j + 1)) * (t - j)) := by rw [h1]
              _ = (Nat.choose k j * Nat.choose (m - k) (t - (j + 1))) * ((k - j) * (t - j)) := by
                    ring
              _ ≤ (Nat.choose k j * Nat.choose (m - k) (t - (j + 1))) *
                    ((j + 1) * (m - k - (t - (j + 1)))) := Nat.mul_le_mul_left _ hle
              _ = (Nat.choose k j * (j + 1)) *
                    (Nat.choose (m - k) (t - (j + 1)) * (m - k - (t - (j + 1)))) := by ring
              _ = (Nat.choose k j * Nat.choose (m - k) (t - j)) * ((j + 1) * (t - j)) := by
                    rw [← h2]; ring
          exact_mod_cast hnat
        · exfalso
          have hk_gt : (j : Int) + 1 ≤ (k : Int) := by exact_mod_cast hjk
          have ht_ge : (m : Int) - (k : Int) + 1 ≤ (t : Int) - (j : Int) := by
            have hnat : m - k + 1 ≤ t - j := by omega
            have h2 := Int.ofNat_le.mpr hnat
            rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hkm, Nat.cast_sub (by omega : j ≤ t)] at h2
            exact h2
          have h1_tj : (1 : Int) ≤ (t : Int) - (j : Int) := by
            linarith only [ht_ge, show (k : Int) ≤ (m : Int) by exact_mod_cast hkm]
          have h1_kj : (1 : Int) ≤ (k : Int) - (j : Int) := by linarith only [hk_gt]
          have hj_ge : (0 : Int) ≤ (j : Int) := Int.natCast_nonneg j
          have hprod_ge : 1 ≤ ((k : Int) - (j : Int)) * ((t : Int) - (j : Int)) := by
            nlinarith only [h1_kj, h1_tj]
          have hrem_le : ((j : Int) + 1) * ((m : Int) - (k : Int) - ((t : Int) - (j : Int) - 1)) ≤ 0 := by
            nlinarith only [ht_ge, hj_ge]
          have hdiff : ((k : Int) + 1) * ((t : Int) + 1) - ((j : Int) + 1) * ((m : Int) + 2) =
              ((k : Int) - (j : Int)) * ((t : Int) - (j : Int)) -
                ((j : Int) + 1) * ((m : Int) - (k : Int) - ((t : Int) - (j : Int) - 1)) := by ring
          linarith only [hprod_ge, hrem_le, hdiff,
            show ((k : Int) + 1) * ((t : Int) + 1) ≤ ((j : Int) + 1) * ((m : Int) + 2) by exact_mod_cast hj]
      · have hz : Nat.choose k (j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        unfold hypergeomProb
        simp only [hj1_t, show j ≤ t by omega, ↓reduceIte, hz, zero_mul, Nat.cast_zero, zero_div]
        positivity
    · unfold hypergeomProb; simp only [hj1_t, ↓reduceIte]; positivity
  have hinc_chain : ∀ b : Nat, b ≤ l0 → ∀ a : Nat, a ≤ b →
      hypergeomProb m k t a ≤ hypergeomProb m k t b := by
    intro b hbl
    induction b with
    | zero =>
        intro a ha
        have ha0 : a = 0 := by omega
        rw [ha0]
    | succ b ih =>
        intro a ha
        by_cases hab : a ≤ b
        · have hjb : (b + 1) * (m + 2) ≤ (k + 1) * (t + 1) :=
            le_trans (Nat.mul_le_mul_right _ hbl) (Nat.div_mul_le_self _ _)
          exact le_trans (ih (by omega) a hab) (hstep_inc b hjb)
        · have hab_eq : a = b + 1 := by omega
          subst hab_eq; exact le_rfl
  have hdec_chain : ∀ d : Nat, hypergeomProb m k t (l0 + d) ≤ hypergeomProb m k t l0 := by
    intro d
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
        have hlt_mode : (k + 1) * (t + 1) < (l0 + 1) * (m + 2) := by
          have hdiv := Nat.lt_div_mul_add (a := (k + 1) * (t + 1)) (Nat.succ_pos (m + 1))
          change (k + 1) * (t + 1) < l0 * (m + 2) + (m + 2) at hdiv
          linarith only [hdiv]
        have hj : (k + 1) * (t + 1) ≤ ((l0 + d) + 1) * (m + 2) :=
          le_trans (le_of_lt hlt_mode) (Nat.mul_le_mul_right _ (by omega))
        exact le_trans (hstep_dec (l0 + d) hj) ih
  rcases le_total l l0 with hl_le | hl_ge
  · exact hinc_chain l0 le_rfl l hl_le
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hl_ge
    exact hdec_chain d

private theorem hypergeom_stirling_bounds {m k t l : Nat}
    (hkm : k ≤ m) (htm : t ≤ m) (hl1 : 1 ≤ l) (hlk : l < k)
    (hr1 : 1 ≤ t - l) (hrmk : t - l < m - k) (ht1 : 1 ≤ t) (ht_lt : t < m) :
    let r := t - l
    let E := (k : ℝ) * binEnt ((l : ℝ) / (k : ℝ)) +
        ((m - k : Nat) : ℝ) * binEnt ((r : ℝ) / ((m - k : Nat) : ℝ)) -
        (m : ℝ) * binEnt ((t : ℝ) / (m : ℝ))
    let S := Real.sqrt ((k : ℝ) / ((l : ℝ) * ((k - l : Nat) : ℝ))) *
        Real.sqrt (((m - k : Nat) : ℝ) / ((r : ℝ) * ((m - k - r : Nat) : ℝ))) *
        (1 / Real.sqrt ((m : ℝ) / ((t : ℝ) * ((m - t : Nat) : ℝ))))
    Real.exp (-(5 / 3)) * Real.exp E * S ≤ hypergeomProb m k t l ∧
      hypergeomProb m k t l ≤ Real.exp E * S := by
  intro r E S
  have hlt : l ≤ t := by omega
  have hprob_eq : hypergeomProb m k t l =
      (Nat.choose k l : ℝ) * (Nat.choose (m - k) r : ℝ) / (Nat.choose m t : ℝ) := by
    unfold hypergeomProb; simp only [hlt, ↓reduceIte]; push_cast; rfl
  have hk_b := choose_stirling_bounds hl1 hlk
  have hmk_b := choose_stirling_bounds hr1 hrmk
  have hm_b := choose_stirling_bounds ht1 ht_lt
  have he_sum : Real.exp ((k : ℝ) * binEnt ((l : ℝ) / (k : ℝ))) *
      Real.exp (((m - k : Nat) : ℝ) * binEnt ((r : ℝ) / ((m - k : Nat) : ℝ))) /
      Real.exp ((m : ℝ) * binEnt ((t : ℝ) / (m : ℝ))) = Real.exp E := by
    dsimp only [E]; rw [← Real.exp_add, ← Real.exp_sub]
  have hden_pos : 0 < Real.sqrt ((m : ℝ) / ((t : ℝ) * ((m - t : Nat) : ℝ))) :=
    Real.sqrt_pos.mpr (div_pos (by exact_mod_cast (by omega : 0 < m))
      (mul_pos (by exact_mod_cast ht1) (by exact_mod_cast (by omega : 0 < m - t))))
  rw [hprob_eq]
  constructor
  · have hmul := mul_le_mul hk_b.1 hmk_b.1 (by positivity) (by positivity)
    have hdiv := div_le_div₀ (by positivity) hmul
      (Nat.cast_pos.mpr (Nat.choose_pos htm)) hm_b.2
    have hconst : Real.exp (-(5 / 3)) =
        Real.exp (-(7 / 6)) * Real.exp (-(7 / 6)) / Real.exp (-(2 / 3)) := by
      rw [← Real.exp_add, ← Real.exp_sub]; congr 1; norm_num
    refine le_trans (le_of_eq ?_) hdiv
    rw [hconst, ← he_sum]
    dsimp only [r, S]
    ring
  · have hmul := mul_le_mul hk_b.2 hmk_b.2 (Nat.cast_nonneg _) (by positivity)
    have hdiv := div_le_div₀ (by positivity) hmul
      (mul_pos (mul_pos (Real.exp_pos _) hden_pos) (Real.exp_pos _)) hm_b.1
    have hconst : Real.exp (-(2 / 3)) * Real.exp (-(2 / 3)) / Real.exp (-(7 / 6)) ≤ 1 := by
      rw [← Real.exp_add, ← Real.exp_sub]
      exact Real.exp_le_one_iff.mpr (by norm_num)
    refine le_trans hdiv ?_
    calc (Real.exp (-(2 / 3)) * Real.sqrt ((k : ℝ) / ((l : ℝ) * ((k - l : Nat) : ℝ))) *
            Real.exp ((k : ℝ) * binEnt ((l : ℝ) / (k : ℝ)))) *
          (Real.exp (-(2 / 3)) * Real.sqrt (((m - k : Nat) : ℝ) / ((r : ℝ) * ((m - k - r : Nat) : ℝ))) *
            Real.exp (((m - k : Nat) : ℝ) * binEnt ((r : ℝ) / ((m - k : Nat) : ℝ)))) /
          (Real.exp (-(7 / 6)) * Real.sqrt ((m : ℝ) / ((t : ℝ) * ((m - t : Nat) : ℝ))) *
            Real.exp ((m : ℝ) * binEnt ((t : ℝ) / (m : ℝ))))
        = (Real.exp (-(2 / 3)) * Real.exp (-(2 / 3)) / Real.exp (-(7 / 6))) *
            (Real.exp ((k : ℝ) * binEnt ((l : ℝ) / (k : ℝ))) *
              Real.exp (((m - k : Nat) : ℝ) * binEnt ((r : ℝ) / ((m - k : Nat) : ℝ))) /
              Real.exp ((m : ℝ) * binEnt ((t : ℝ) / (m : ℝ)))) * S := by
            dsimp only [S]; ring
      _ ≤ 1 * Real.exp E * S := by
            rw [he_sum]
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hconst (by positivity)) (by positivity)
      _ = Real.exp E * S := by ring

/-- **Lemma 3 (Hypergeometric Point-Mass Upper Bound):**
For `1 ≤ k ≤ m / 2` and `ε * m ≤ t ≤ (1 - ε) * m` with `0 < ε`,
`hypergeomProb m k t l ≤ (3 / ε^2) / √k` for all `l`. -/
theorem lemma3_hypergeom_le {m k t l : Nat} {ε : ℝ} (hε0 : 0 < ε)
    (hk1 : 1 ≤ k) (hkm : k ≤ m / 2)
    (hε_lo : ε * (m : ℝ) ≤ (t : ℝ)) (hε_hi : (t : ℝ) ≤ (1 - ε) * (m : ℝ)) :
    hypergeomProb m k t l ≤ (3 / ε ^ 2) / Real.sqrt (k : ℝ) := by
  have hm2 : 2 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hε_half : ε ≤ 1 / 2 := by
    have h2 : ε * (m : ℝ) ≤ (1 - ε) * (m : ℝ) := le_trans hε_lo hε_hi
    linarith only [le_of_mul_le_mul_right h2 hm_pos]
  have htm : t ≤ m := by
    have h1 : (t : ℝ) ≤ (m : ℝ) := le_trans hε_hi (by nlinarith only [hm_pos, hε0])
    exact_mod_cast h1
  by_cases hsmall : (k : ℝ) < 4 / ε
  · have hksq : Real.sqrt (k : ℝ) ≤ 3 / ε ^ 2 := by
      have hk_sq_le : (k : ℝ) ≤ 9 / ε ^ 4 := by
        have h1 : (4 / ε : ℝ) ≤ 9 / ε ^ 4 := by
          rw [div_le_div_iff₀ hε0 (by positivity)]
          have he2 : ε ^ 2 ≤ 1 / 4 := by nlinarith only [hε0, hε_half]
          have he3 : ε ^ 3 ≤ 1 / 8 := by nlinarith only [hε0, hε_half, he2]
          have h4e3 : 4 * ε ^ 3 ≤ 9 := by linarith only [he3]
          nlinarith only [h4e3, hε0.le]
        linarith only [hsmall, h1]
      calc Real.sqrt (k : ℝ) ≤ Real.sqrt (9 / ε ^ 4) := Real.sqrt_le_sqrt hk_sq_le
        _ = 3 / ε ^ 2 := by
            rw [Real.sqrt_div (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num), show ε ^ 4 = (ε ^ 2) ^ 2 by ring,
              Real.sqrt_sq (by positivity)]
    exact le_trans (hypergeomProb_le_one (by omega) htm)
      ((one_le_div (Real.sqrt_pos.mpr hk_pos)).mpr hksq)
  · have hk4 : 4 / ε ≤ (k : ℝ) := le_of_not_gt hsmall
    have h4_eps : 4 ≤ ε * (k : ℝ) := by
      linarith only [show 4 ≤ (k : ℝ) * ε by rwa [div_le_iff₀ hε0] at hk4]
    let l0 : Nat := (k + 1) * (t + 1) / (m + 2)
    have hunimodal := hypergeom_unimodal_max (l := l) (by omega : k ≤ m) htm
    have hl0_div_gt : ((k : ℝ) + 1) * ((t : ℝ) + 1) - ((m : ℝ) + 2) <
        (l0 : ℝ) * ((m : ℝ) + 2) := by
      have hnat : (k + 1) * (t + 1) < (l0 + 1) * (m + 2) := by
        have hdiv := Nat.lt_div_mul_add (a := (k + 1) * (t + 1)) (Nat.succ_pos (m + 1))
        change (k + 1) * (t + 1) < l0 * (m + 2) + (m + 2) at hdiv
        linarith only [hdiv]
      have hr : ((k : ℝ) + 1) * ((t : ℝ) + 1) < ((l0 : ℝ) + 1) * ((m : ℝ) + 2) := by
        exact_mod_cast hnat
      linarith only [hr]
    have hl0_div_le : (l0 : ℝ) * ((m : ℝ) + 2) ≤ ((k : ℝ) + 1) * ((t : ℝ) + 1) := by
      exact_mod_cast Nat.div_mul_le_self ((k + 1) * (t + 1)) (m + 2)
    have hm2_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have h1m : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have h1k : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hl0_lo_r : (ε / 2) * (k : ℝ) ≤ (l0 : ℝ) := by
      have h4m : 4 * (m : ℝ) ≤ ε * (m : ℝ) * (k : ℝ) := by nlinarith only [h4_eps, hm_pos]
      have hkm_lo : ε * (m : ℝ) * (k : ℝ) ≤ (t : ℝ) * (k : ℝ) :=
        mul_le_mul_of_nonneg_right hε_lo hk_pos.le
      have hmul : (ε / 2) * (k : ℝ) * ((m : ℝ) + 2) < (l0 : ℝ) * ((m : ℝ) + 2) := by
        nlinarith only [hl0_div_gt, h4m, hkm_lo, hε_lo, h4_eps, h1m, h1k, hε0, hε_half]
      exact (le_of_mul_le_mul_right hmul.le hm2_pos)
    have hl0_hi_r : (l0 : ℝ) ≤ (1 - ε / 2) * (k : ℝ) := by
      have h4m : 4 * (m : ℝ) ≤ ε * (m : ℝ) * (k : ℝ) := by nlinarith only [h4_eps, hm_pos]
      have hkm_hi : (t : ℝ) * (k : ℝ) ≤ (1 - ε) * (m : ℝ) * (k : ℝ) :=
        mul_le_mul_of_nonneg_right hε_hi hk_pos.le
      have hmul : (l0 : ℝ) * ((m : ℝ) + 2) ≤ (1 - ε / 2) * (k : ℝ) * ((m : ℝ) + 2) := by
        nlinarith only [hl0_div_le, h4m, hkm_hi, hε_hi, h4_eps, h1m, h1k, hε0, hε_half]
      exact le_of_mul_le_mul_right hmul hm2_pos
    have hl0_ge1 : 1 ≤ l0 := by
      have : (1 : ℝ) < (l0 : ℝ) := by nlinarith only [hl0_lo_r, h4_eps]
      exact_mod_cast (by linarith only [this] : (0 : ℝ) < (l0 : ℝ))
    have hl0_lt_k : l0 < k := by
      have : (l0 : ℝ) < (k : ℝ) := by nlinarith only [hl0_hi_r, h4_eps]
      exact_mod_cast this
    have hl0_le_t : l0 ≤ t := by
      have hmul_lt : (k + 1) * (t + 1) < (t + 1) * (m + 2) := by
        calc (k + 1) * (t + 1) < (m + 2) * (t + 1) :=
              Nat.mul_lt_mul_of_pos_right (by omega : k + 1 < m + 2) (Nat.succ_pos t)
          _ = (t + 1) * (m + 2) := Nat.mul_comm _ _
      have hdiv_lt : l0 * (m + 2) < (t + 1) * (m + 2) :=
        lt_of_le_of_lt (Nat.div_mul_le_self _ _) hmul_lt
      have : l0 < t + 1 := Nat.lt_of_mul_lt_mul_right hdiv_lt
      omega
    have hdiff_l0 : -1 ≤ (l0 : ℝ) - (k : ℝ) * (t : ℝ) / (m : ℝ) ∧
        (l0 : ℝ) - (k : ℝ) * (t : ℝ) / (m : ℝ) ≤ 1 := by
      have hkm_r : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : k ≤ m)
      have htm_r : (t : ℝ) ≤ (m : ℝ) := by exact_mod_cast htm
      have hkt_lo : (k : ℝ) * (t : ℝ) * ((m : ℝ) + 2) ≤
          ((k : ℝ) + 1) * ((t : ℝ) + 1) * (m : ℝ) := by
        nlinarith only [show 0 ≤ (k : ℝ) * ((m : ℝ) - (t : ℝ)) by
          exact mul_nonneg hk_pos.le (by linarith only [htm_r]),
          show 0 ≤ (t : ℝ) * ((m : ℝ) - (k : ℝ)) by
          exact mul_nonneg (Nat.cast_nonneg _) (by linarith only [hkm_r]), hm_pos]
      have hkt_hi : ((k : ℝ) + 1) * ((t : ℝ) + 1) * (m : ℝ) ≤
          ((k : ℝ) * (t : ℝ) + (m : ℝ)) * ((m : ℝ) + 2) := by
        nlinarith only [show 0 ≤ ((m : ℝ) - (k : ℝ)) * ((m : ℝ) - (t : ℝ)) by
          exact mul_nonneg (by linarith only [hkm_r]) (by linarith only [htm_r]),
          show 0 ≤ (k : ℝ) * (t : ℝ) by positivity, hm_pos]
      have hl0_m_lo : (k : ℝ) * (t : ℝ) - (m : ℝ) ≤ (l0 : ℝ) * (m : ℝ) := by
        have hmul : ((k : ℝ) * (t : ℝ) - (m : ℝ)) * ((m : ℝ) + 2) <
            (l0 : ℝ) * (m : ℝ) * ((m : ℝ) + 2) := by
          have hmgt : ((k : ℝ) + 1) * ((t : ℝ) + 1) * (m : ℝ) - (m : ℝ) * ((m : ℝ) + 2) <
              (l0 : ℝ) * ((m : ℝ) + 2) * (m : ℝ) := by
            have := mul_lt_mul_of_pos_right hl0_div_gt hm_pos
            linarith only [this]
          nlinarith only [hkt_lo, hmgt]
        exact le_of_mul_le_mul_right hmul.le hm2_pos
      have hl0_m_hi : (l0 : ℝ) * (m : ℝ) ≤ (k : ℝ) * (t : ℝ) + (m : ℝ) := by
        have hmul : (l0 : ℝ) * (m : ℝ) * ((m : ℝ) + 2) ≤
            ((k : ℝ) * (t : ℝ) + (m : ℝ)) * ((m : ℝ) + 2) := by
          have hmle : (l0 : ℝ) * ((m : ℝ) + 2) * (m : ℝ) ≤
              ((k : ℝ) + 1) * ((t : ℝ) + 1) * (m : ℝ) :=
            mul_le_mul_of_nonneg_right hl0_div_le hm_pos.le
          linarith only [hmle, hkt_hi]
        exact le_of_mul_le_mul_right hmul hm2_pos
      constructor
      · rw [le_sub_iff_add_le, show -1 + (k : ℝ) * (t : ℝ) / (m : ℝ) =
            ((k : ℝ) * (t : ℝ) - (m : ℝ)) / (m : ℝ) by field_simp [hm_pos.ne']; ring]
        exact (div_le_iff₀ hm_pos).mpr hl0_m_lo
      · rw [sub_le_iff_le_add, show 1 + (k : ℝ) * (t : ℝ) / (m : ℝ) =
            ((k : ℝ) * (t : ℝ) + (m : ℝ)) / (m : ℝ) by field_simp [hm_pos.ne']; ring]
        exact (le_div_iff₀ hm_pos).mpr hl0_m_hi
    let r0 : Nat := t - l0
    have hmk_ge : (k : ℝ) ≤ ((m - k : Nat) : ℝ) := by exact_mod_cast (by omega : k ≤ m - k)
    have hmk_pos : (0 : ℝ) < ((m - k : Nat) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmk_sub : ((m - k : Nat) : ℝ) = (m : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
    have hr0_eq : (r0 : ℝ) = (t : ℝ) - (l0 : ℝ) := Nat.cast_sub hl0_le_t
    have h2mk : 2 ≤ (ε / 2) * ((m - k : Nat) : ℝ) := by nlinarith only [h4_eps, hmk_ge, hε0.le]
    have ht_mk_lo : ε * ((m - k : Nat) : ℝ) ≤ (t : ℝ) - (k : ℝ) * (t : ℝ) / (m : ℝ) := by
      have heq : (t : ℝ) - (k : ℝ) * (t : ℝ) / (m : ℝ) =
          ((m - k : Nat) : ℝ) * (t : ℝ) / (m : ℝ) := by
        rw [hmk_sub]; field_simp [hm_pos.ne']
      rw [heq, le_div_iff₀ hm_pos]
      calc ε * ((m - k : Nat) : ℝ) * (m : ℝ) = (ε * (m : ℝ)) * ((m - k : Nat) : ℝ) := by ring
        _ ≤ (t : ℝ) * ((m - k : Nat) : ℝ) := mul_le_mul_of_nonneg_right hε_lo hmk_pos.le
        _ = ((m - k : Nat) : ℝ) * (t : ℝ) := by ring
    have ht_mk_hi : (t : ℝ) - (k : ℝ) * (t : ℝ) / (m : ℝ) ≤ (1 - ε) * ((m - k : Nat) : ℝ) := by
      have heq : (t : ℝ) - (k : ℝ) * (t : ℝ) / (m : ℝ) =
          ((m - k : Nat) : ℝ) * (t : ℝ) / (m : ℝ) := by
        rw [hmk_sub]; field_simp [hm_pos.ne']
      rw [heq, div_le_iff₀ hm_pos]
      calc ((m - k : Nat) : ℝ) * (t : ℝ) = (t : ℝ) * ((m - k : Nat) : ℝ) := by ring
        _ ≤ ((1 - ε) * (m : ℝ)) * ((m - k : Nat) : ℝ) := mul_le_mul_of_nonneg_right hε_hi hmk_pos.le
        _ = (1 - ε) * ((m - k : Nat) : ℝ) * (m : ℝ) := by ring
    have hr0_lo_r : (ε / 2) * ((m - k : Nat) : ℝ) ≤ (r0 : ℝ) := by
      linarith only [hr0_eq, hdiff_l0.2, ht_mk_lo, h2mk]
    have hr0_hi_r : (r0 : ℝ) ≤ (1 - ε / 2) * ((m - k : Nat) : ℝ) := by
      linarith only [hr0_eq, hdiff_l0.1, ht_mk_hi, h2mk]
    have hr0_ge1 : 1 ≤ r0 := by
      have : (1 : ℝ) < (r0 : ℝ) := by linarith only [hr0_lo_r, h2mk]
      exact_mod_cast (by linarith only [this] : (0 : ℝ) < (r0 : ℝ))
    have hr0_lt_mk : r0 < m - k := by
      have : (r0 : ℝ) < ((m - k : Nat) : ℝ) := by linarith only [hr0_hi_r, h2mk]
      exact_mod_cast this
    have h8_em : 8 ≤ ε * (m : ℝ) := by nlinarith only [h4_eps, hmk_ge, hmk_sub, hε0.le]
    have ht_ge1 : 1 ≤ t := by
      have : (1 : ℝ) < (t : ℝ) := by linarith only [hε_lo, h8_em]
      exact_mod_cast (by linarith only [this] : (0 : ℝ) < (t : ℝ))
    have ht_lt_m : t < m := by
      have : (t : ℝ) < (m : ℝ) := by linarith only [hε_hi, h8_em]
      exact_mod_cast this
    have hp_icc : ((t : ℝ) / (m : ℝ)) ∈ Set.Icc (ε / 2) (1 - ε / 2) :=
      ⟨by rw [le_div_iff₀ hm_pos]; nlinarith only [hε_lo, hm_pos, hε0],
       by rw [div_le_iff₀ hm_pos]; nlinarith only [hε_hi, hm_pos, hε0]⟩
    have hx1_icc : ((l0 : ℝ) / (k : ℝ)) ∈ Set.Icc (ε / 2) (1 - ε / 2) :=
      ⟨by rw [le_div_iff₀ hk_pos]; linarith only [hl0_lo_r],
       by rw [div_le_iff₀ hk_pos]; linarith only [hl0_hi_r]⟩
    have hx2_icc : ((r0 : ℝ) / ((m - k : Nat) : ℝ)) ∈ Set.Icc (ε / 2) (1 - ε / 2) :=
      ⟨by rw [le_div_iff₀ hmk_pos]; linarith only [hr0_lo_r],
       by rw [div_le_iff₀ hmk_pos]; linarith only [hr0_hi_r]⟩
    have hb1 := (binEnt_taylor_bounds (by positivity) hp_icc hx1_icc).1
    have hb2 := (binEnt_taylor_bounds (by positivity) hp_icc hx2_icc).1
    have hlin_zero : (k : ℝ) * ((l0 : ℝ) / (k : ℝ) - (t : ℝ) / (m : ℝ)) +
        ((m - k : Nat) : ℝ) * ((r0 : ℝ) / ((m - k : Nat) : ℝ) - (t : ℝ) / (m : ℝ)) = 0 := by
      field_simp [hk_pos.ne', hmk_pos.ne', hm_pos.ne']
      rw [hmk_sub, hr0_eq]; ring
    have hexp_kl : (k : ℝ) * binEnt ((l0 : ℝ) / (k : ℝ)) +
        ((m - k : Nat) : ℝ) * binEnt ((r0 : ℝ) / ((m - k : Nat) : ℝ)) -
        (m : ℝ) * binEnt ((t : ℝ) / (m : ℝ)) ≤ 0 := by
      have hsum : 0 ≤ (k : ℝ) * (binEnt ((t : ℝ) / (m : ℝ)) +
            (Real.log (1 - (t : ℝ) / (m : ℝ)) - Real.log ((t : ℝ) / (m : ℝ))) *
              ((l0 : ℝ) / (k : ℝ) - (t : ℝ) / (m : ℝ)) -
            binEnt ((l0 : ℝ) / (k : ℝ))) +
          ((m - k : Nat) : ℝ) * (binEnt ((t : ℝ) / (m : ℝ)) +
            (Real.log (1 - (t : ℝ) / (m : ℝ)) - Real.log ((t : ℝ) / (m : ℝ))) *
              ((r0 : ℝ) / ((m - k : Nat) : ℝ) - (t : ℝ) / (m : ℝ)) -
            binEnt ((r0 : ℝ) / ((m - k : Nat) : ℝ))) :=
        add_nonneg (mul_nonneg hk_pos.le hb1) (mul_nonneg hmk_pos.le hb2)
      have hsum_eq : (k : ℝ) * (binEnt ((t : ℝ) / (m : ℝ)) +
            (Real.log (1 - (t : ℝ) / (m : ℝ)) - Real.log ((t : ℝ) / (m : ℝ))) *
              ((l0 : ℝ) / (k : ℝ) - (t : ℝ) / (m : ℝ)) -
            binEnt ((l0 : ℝ) / (k : ℝ))) +
          ((m - k : Nat) : ℝ) * (binEnt ((t : ℝ) / (m : ℝ)) +
            (Real.log (1 - (t : ℝ) / (m : ℝ)) - Real.log ((t : ℝ) / (m : ℝ))) *
              ((r0 : ℝ) / ((m - k : Nat) : ℝ) - (t : ℝ) / (m : ℝ)) -
            binEnt ((r0 : ℝ) / ((m - k : Nat) : ℝ))) =
          -((k : ℝ) * binEnt ((l0 : ℝ) / (k : ℝ)) +
            ((m - k : Nat) : ℝ) * binEnt ((r0 : ℝ) / ((m - k : Nat) : ℝ)) -
            (m : ℝ) * binEnt ((t : ℝ) / (m : ℝ))) := by
        linear_combination (Real.log (1 - (t : ℝ) / (m : ℝ)) - Real.log ((t : ℝ) / (m : ℝ))) *
          hlin_zero + binEnt ((t : ℝ) / (m : ℝ)) * hmk_sub
      linarith only [hsum, hsum_eq]
    have hst := (hypergeom_stirling_bounds (by omega : k ≤ m) htm hl0_ge1 hl0_lt_k
      hr0_ge1 hr0_lt_mk ht_ge1 ht_lt_m).2
    have hexp_le1 : Real.exp ((k : ℝ) * binEnt ((l0 : ℝ) / (k : ℝ)) +
        ((m - k : Nat) : ℝ) * binEnt ((r0 : ℝ) / ((m - k : Nat) : ℝ)) -
        (m : ℝ) * binEnt ((t : ℝ) / (m : ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr hexp_kl
    have hsq_k : Real.sqrt ((k : ℝ) / ((l0 : ℝ) * ((k - l0 : Nat) : ℝ))) ≤
        (2 / ε) / Real.sqrt (k : ℝ) := by
      have hkl_sub : ((k - l0 : Nat) : ℝ) = (k : ℝ) - (l0 : ℝ) := Nat.cast_sub hl0_lt_k.le
      have hprod : (ε / 2) ^ 2 * (k : ℝ) ^ 2 ≤ (l0 : ℝ) * ((k - l0 : Nat) : ℝ) := by
        have h1e : ε / 2 ≤ 1 - ε / 2 := by linarith only [hε_half]
        have ha : 0 ≤ (l0 : ℝ) - (ε / 2) * (k : ℝ) := by linarith only [hl0_lo_r]
        have hb : 0 ≤ (1 - ε / 2) * (k : ℝ) - (l0 : ℝ) := by linarith only [hl0_hi_r]
        have hmid : (ε / 2) * (1 - ε / 2) * (k : ℝ) ^ 2 ≤ (l0 : ℝ) * ((k : ℝ) - (l0 : ℝ)) := by
          linarith only [mul_nonneg ha hb,
            show ((l0 : ℝ) - (ε / 2) * (k : ℝ)) * ((1 - ε / 2) * (k : ℝ) - (l0 : ℝ)) =
              (l0 : ℝ) * ((k : ℝ) - (l0 : ℝ)) - (ε / 2) * (1 - ε / 2) * (k : ℝ) ^ 2 by ring]
        have hsq : (ε / 2) ^ 2 * (k : ℝ) ^ 2 ≤ (ε / 2) * (1 - ε / 2) * (k : ℝ) ^ 2 := by
          rw [sq]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1e (by positivity : 0 ≤ ε / 2)) (by positivity)
        rw [hkl_sub]; exact le_trans hsq hmid
      have hdiv_r : (k : ℝ) / ((l0 : ℝ) * ((k - l0 : Nat) : ℝ)) ≤ (2 / ε) ^ 2 / (k : ℝ) := by
        rw [div_le_div_iff₀ (mul_pos (Nat.cast_pos.mpr hl0_ge1)
          (Nat.cast_pos.mpr (by omega : 1 ≤ k - l0))) hk_pos]
        have hid : ((2 / ε) ^ 2 : ℝ) * ((ε / 2) ^ 2 * (k : ℝ) ^ 2) = (k : ℝ) ^ 2 := by
          field_simp [hε0.ne']
        have hmul := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ (2 / ε) ^ 2)
        linarith only [hmul, hid]
      calc Real.sqrt ((k : ℝ) / ((l0 : ℝ) * ((k - l0 : Nat) : ℝ)))
          ≤ Real.sqrt ((2 / ε) ^ 2 / (k : ℝ)) := Real.sqrt_le_sqrt hdiv_r
        _ = (2 / ε) / Real.sqrt (k : ℝ) := by
            rw [Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
    have hsq_mk : Real.sqrt (((m - k : Nat) : ℝ) / ((r0 : ℝ) * ((m - k - r0 : Nat) : ℝ))) ≤
        (2 / ε) / Real.sqrt ((m - k : Nat) : ℝ) := by
      have hmkr_sub : ((m - k - r0 : Nat) : ℝ) = ((m - k : Nat) : ℝ) - (r0 : ℝ) :=
        Nat.cast_sub hr0_lt_mk.le
      have hprod : (ε / 2) ^ 2 * ((m - k : Nat) : ℝ) ^ 2 ≤
          (r0 : ℝ) * ((m - k - r0 : Nat) : ℝ) := by
        have h1e : ε / 2 ≤ 1 - ε / 2 := by linarith only [hε_half]
        have ha : 0 ≤ (r0 : ℝ) - (ε / 2) * ((m - k : Nat) : ℝ) := by linarith only [hr0_lo_r]
        have hb : 0 ≤ (1 - ε / 2) * ((m - k : Nat) : ℝ) - (r0 : ℝ) := by linarith only [hr0_hi_r]
        have hmid : (ε / 2) * (1 - ε / 2) * ((m - k : Nat) : ℝ) ^ 2 ≤
            (r0 : ℝ) * (((m - k : Nat) : ℝ) - (r0 : ℝ)) := by
          linarith only [mul_nonneg ha hb,
            show ((r0 : ℝ) - (ε / 2) * ((m - k : Nat) : ℝ)) *
                ((1 - ε / 2) * ((m - k : Nat) : ℝ) - (r0 : ℝ)) =
              (r0 : ℝ) * (((m - k : Nat) : ℝ) - (r0 : ℝ)) -
                (ε / 2) * (1 - ε / 2) * ((m - k : Nat) : ℝ) ^ 2 by ring]
        have hsq : (ε / 2) ^ 2 * ((m - k : Nat) : ℝ) ^ 2 ≤
            (ε / 2) * (1 - ε / 2) * ((m - k : Nat) : ℝ) ^ 2 := by
          rw [sq]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1e (by positivity : 0 ≤ ε / 2)) (by positivity)
        rw [hmkr_sub]; exact le_trans hsq hmid
      have hdiv_r : ((m - k : Nat) : ℝ) / ((r0 : ℝ) * ((m - k - r0 : Nat) : ℝ)) ≤
          (2 / ε) ^ 2 / ((m - k : Nat) : ℝ) := by
        rw [div_le_div_iff₀ (mul_pos (Nat.cast_pos.mpr hr0_ge1)
          (Nat.cast_pos.mpr (by omega : 1 ≤ m - k - r0))) hmk_pos]
        have hid : ((2 / ε) ^ 2 : ℝ) * ((ε / 2) ^ 2 * ((m - k : Nat) : ℝ) ^ 2) =
            ((m - k : Nat) : ℝ) ^ 2 := by
          field_simp [hε0.ne']
        have hmul := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ (2 / ε) ^ 2)
        linarith only [hmul, hid]
      calc Real.sqrt (((m - k : Nat) : ℝ) / ((r0 : ℝ) * ((m - k - r0 : Nat) : ℝ)))
          ≤ Real.sqrt ((2 / ε) ^ 2 / ((m - k : Nat) : ℝ)) := Real.sqrt_le_sqrt hdiv_r
        _ = (2 / ε) / Real.sqrt ((m - k : Nat) : ℝ) := by
            rw [Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
    have hsq_m : (1 : ℝ) / Real.sqrt ((m : ℝ) / ((t : ℝ) * ((m - t : Nat) : ℝ))) ≤
        (1 / 2 : ℝ) * Real.sqrt (m : ℝ) := by
      have hmt_sub : ((m - t : Nat) : ℝ) = (m : ℝ) - (t : ℝ) := Nat.cast_sub htm
      have hprod : (t : ℝ) * ((m - t : Nat) : ℝ) ≤ (m : ℝ) ^ 2 / 4 := by
        rw [hmt_sub]; nlinarith only [sq_nonneg ((t : ℝ) - (m : ℝ) / 2)]
      have hrec : (t : ℝ) * ((m - t : Nat) : ℝ) / (m : ℝ) ≤ (m : ℝ) / 4 := by
        rw [div_le_div_iff₀ hm_pos (by norm_num)]; linarith only [hprod]
      have hid : 1 / Real.sqrt ((m : ℝ) / ((t : ℝ) * ((m - t : Nat) : ℝ))) =
          Real.sqrt ((t : ℝ) * ((m - t : Nat) : ℝ) / (m : ℝ)) := by
        rw [Real.sqrt_div hm_pos.le, one_div_div, ← Real.sqrt_div (by positivity)]
      rw [hid]
      calc Real.sqrt ((t : ℝ) * ((m - t : Nat) : ℝ) / (m : ℝ))
          ≤ Real.sqrt ((m : ℝ) / 4) := Real.sqrt_le_sqrt hrec
        _ = (1 / 2 : ℝ) * Real.sqrt (m : ℝ) := by
            rw [Real.sqrt_div (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]; ring
    have hmk_half : Real.sqrt (m : ℝ) / Real.sqrt ((m - k : Nat) : ℝ) ≤ Real.sqrt 2 := by
      have hmk_ge2 : (m : ℝ) ≤ 2 * ((m - k : Nat) : ℝ) := by exact_mod_cast (by omega : m ≤ 2 * (m - k))
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hmk_pos), ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt hmk_ge2
    have hs2 : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    calc hypergeomProb m k t l ≤ hypergeomProb m k t l0 := hunimodal
      _ ≤ Real.exp _ * (Real.sqrt ((k : ℝ) / ((l0 : ℝ) * ((k - l0 : Nat) : ℝ))) *
            Real.sqrt (((m - k : Nat) : ℝ) / ((r0 : ℝ) * ((m - k - r0 : Nat) : ℝ))) *
            (1 / Real.sqrt ((m : ℝ) / ((t : ℝ) * ((m - t : Nat) : ℝ))))) := hst
      _ ≤ 1 * (((2 / ε) / Real.sqrt (k : ℝ)) * ((2 / ε) / Real.sqrt ((m - k : Nat) : ℝ)) *
            ((1 / 2 : ℝ) * Real.sqrt (m : ℝ))) :=
          mul_le_mul hexp_le1
            (mul_le_mul (mul_le_mul hsq_k hsq_mk (by positivity) (by positivity)) hsq_m
              (by positivity) (by positivity))
            (by positivity) (by positivity)
      _ = (2 / ε ^ 2) * (Real.sqrt (m : ℝ) / Real.sqrt ((m - k : Nat) : ℝ)) / Real.sqrt (k : ℝ) := by
          ring
      _ ≤ (2 / ε ^ 2) * Real.sqrt 2 / Real.sqrt (k : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmk_half (by positivity)) (by positivity)
      _ ≤ (3 / ε ^ 2) / Real.sqrt (k : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have h3 : (2 / ε ^ 2) * Real.sqrt 2 ≤ (2 / ε ^ 2) * (3 / 2) :=
            mul_le_mul_of_nonneg_left hs2 (by positivity)
          linarith only [h3, show (2 / ε ^ 2) * (3 / 2 : ℝ) = 3 / ε ^ 2 by ring]

/-- **Lemma 3 (Hypergeometric Point-Mass Lower Bound Near Mean):**
For `0 < ε` and `0 ≤ d`, there exists `c > 0` depending only on `ε, d` such that whenever
`1 ≤ k ≤ m / 2`, `ε * m ≤ t ≤ (1 - ε) * m`, `l` lies in support, and `|l - t * k / m| ≤ d`,
`c / √k ≤ hypergeomProb m k t l`. -/
theorem lemma3_hypergeom_ge {ε d : ℝ} (hε0 : 0 < ε) (hd0 : 0 ≤ d) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {m k t l : Nat}, 1 ≤ k → k ≤ m / 2 →
        ε * (m : ℝ) ≤ (t : ℝ) → (t : ℝ) ≤ (1 - ε) * (m : ℝ) →
        l ≤ k → l ≤ t → t - l ≤ m - k →
        |(l : ℝ) - (t : ℝ) * (k : ℝ) / (m : ℝ)| ≤ d →
        c / Real.sqrt (k : ℝ) ≤ hypergeomProb m k t l := by
  let N₀ : Nat := Nat.ceil (max (2 * (d + 1) / ε) (4 * d ^ 2 / ε))
  let M₀ : Nat := Nat.ceil (2 * (N₀ : ℝ) / ε)
  let c : ℝ := min (4 * ε * Real.exp (-(8 / 3)))
      (min ((ε / 2) ^ N₀) ((1 : ℝ) / (2 : ℝ) ^ M₀))
  have hc_pos : 0 < c := by positivity
  refine ⟨c, hc_pos, ?_⟩
  intro m k t l hk1 hkm hε_lo hε_hi hlk hlt htl hnear
  have hm2 : 2 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hε_half : ε ≤ 1 / 2 := by
    have h2 : ε * (m : ℝ) ≤ (1 - ε) * (m : ℝ) := le_trans hε_lo hε_hi
    linarith only [le_of_mul_le_mul_right h2 hm_pos]
  have htm : t ≤ m := by omega
  have hsqrt_k_ge : (1 : ℝ) ≤ Real.sqrt (k : ℝ) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast hk1)
  by_cases hkN : N₀ ≤ k
  · have hN0_le : max (2 * (d + 1) / ε) (4 * d ^ 2 / ε) ≤ (N₀ : ℝ) := Nat.le_ceil _
    have hk_r : max (2 * (d + 1) / ε) (4 * d ^ 2 / ε) ≤ (k : ℝ) :=
      le_trans hN0_le (by exact_mod_cast hkN)
    have hk_d1 : 2 * (d + 1) / ε ≤ (k : ℝ) := le_trans (le_max_left _ _) hk_r
    have hk_d2 : 4 * d ^ 2 / ε ≤ (k : ℝ) := le_trans (le_max_right _ _) hk_r
    have hεk_ge : 2 * (d + 1) ≤ ε * (k : ℝ) := by
      linarith only [show 2 * (d + 1) ≤ (k : ℝ) * ε by rwa [div_le_iff₀ hε0] at hk_d1]
    have hd_abs := abs_le.mp hnear
    have htk_lo : ε * (k : ℝ) ≤ (t : ℝ) * (k : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ hm_pos]
      linarith only [mul_le_mul_of_nonneg_right hε_lo hk_pos.le]
    have htk_hi : (t : ℝ) * (k : ℝ) / (m : ℝ) ≤ (1 - ε) * (k : ℝ) := by
      rw [div_le_iff₀ hm_pos]
      linarith only [mul_le_mul_of_nonneg_right hε_hi hk_pos.le]
    have hl_lo : (ε / 2) * (k : ℝ) ≤ (l : ℝ) := by linarith only [hd_abs.1, htk_lo, hεk_ge]
    have hl_hi : (l : ℝ) ≤ (1 - ε / 2) * (k : ℝ) := by linarith only [hd_abs.2, htk_hi, hεk_ge]
    have hl_ge1 : 1 ≤ l := by
      have : (1 : ℝ) ≤ (l : ℝ) := by linarith only [hl_lo, hεk_ge, hd0]
      exact_mod_cast this
    have hl_lt_k : l < k := by
      have : (l : ℝ) < (k : ℝ) := by linarith only [hl_hi, hεk_ge, hd0]
      exact_mod_cast this
    let r : Nat := t - l
    have hr_sub : (r : ℝ) = (t : ℝ) - (l : ℝ) := Nat.cast_sub hlt
    have hmk_ge : (k : ℝ) ≤ ((m - k : Nat) : ℝ) := by exact_mod_cast (by omega : k ≤ m - k)
    have hmk_pos : (0 : ℝ) < ((m - k : Nat) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmk_sub : ((m - k : Nat) : ℝ) = (m : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
    have hεmk : 2 * (d + 1) ≤ ε * ((m - k : Nat) : ℝ) := by
      nlinarith only [hεk_ge, hmk_ge, hε0]
    have ht_mk_lo : ε * ((m - k : Nat) : ℝ) ≤ (t : ℝ) - (t : ℝ) * (k : ℝ) / (m : ℝ) := by
      have heq : (t : ℝ) - (t : ℝ) * (k : ℝ) / (m : ℝ) =
          ((m - k : Nat) : ℝ) * (t : ℝ) / (m : ℝ) := by rw [hmk_sub]; field_simp [hm_pos.ne']
      rw [heq, le_div_iff₀ hm_pos]
      calc ε * ((m - k : Nat) : ℝ) * (m : ℝ) = (ε * (m : ℝ)) * ((m - k : Nat) : ℝ) := by ring
        _ ≤ (t : ℝ) * ((m - k : Nat) : ℝ) := mul_le_mul_of_nonneg_right hε_lo hmk_pos.le
        _ = ((m - k : Nat) : ℝ) * (t : ℝ) := by ring
    have ht_mk_hi : (t : ℝ) - (t : ℝ) * (k : ℝ) / (m : ℝ) ≤ (1 - ε) * ((m - k : Nat) : ℝ) := by
      have heq : (t : ℝ) - (t : ℝ) * (k : ℝ) / (m : ℝ) =
          ((m - k : Nat) : ℝ) * (t : ℝ) / (m : ℝ) := by rw [hmk_sub]; field_simp [hm_pos.ne']
      rw [heq, div_le_iff₀ hm_pos]
      calc ((m - k : Nat) : ℝ) * (t : ℝ) = (t : ℝ) * ((m - k : Nat) : ℝ) := by ring
        _ ≤ ((1 - ε) * (m : ℝ)) * ((m - k : Nat) : ℝ) := mul_le_mul_of_nonneg_right hε_hi hmk_pos.le
        _ = (1 - ε) * ((m - k : Nat) : ℝ) * (m : ℝ) := by ring
    have hr_lo : (ε / 2) * ((m - k : Nat) : ℝ) ≤ (r : ℝ) := by
      linarith only [hr_sub, hd_abs.2, ht_mk_lo, hεmk, hd0]
    have hr_hi : (r : ℝ) ≤ (1 - ε / 2) * ((m - k : Nat) : ℝ) := by
      linarith only [hr_sub, hd_abs.1, ht_mk_hi, hεmk, hd0]
    have hr_ge1 : 1 ≤ r := by
      have : (1 : ℝ) ≤ (r : ℝ) := by linarith only [hr_lo, hεmk, hd0]
      exact_mod_cast this
    have hr_lt_mk : r < m - k := by
      have : (r : ℝ) < ((m - k : Nat) : ℝ) := by linarith only [hr_hi, hεmk, hd0]
      exact_mod_cast this
    have ht_ge1 : 1 ≤ t := by omega
    have h4_em : 4 * (d + 1) ≤ ε * (m : ℝ) := by
      nlinarith only [hεk_ge, hmk_ge, hmk_sub, hε0.le]
    have ht_lt_m : t < m := by
      have : (t : ℝ) < (m : ℝ) := by linarith only [hε_hi, h4_em, hd0]
      exact_mod_cast this
    have hp_icc : ((t : ℝ) / (m : ℝ)) ∈ Set.Icc (ε / 2) (1 - ε / 2) :=
      ⟨by rw [le_div_iff₀ hm_pos]; nlinarith only [hε_lo, hm_pos, hε0],
       by rw [div_le_iff₀ hm_pos]; nlinarith only [hε_hi, hm_pos, hε0]⟩
    have hx1_icc : ((l : ℝ) / (k : ℝ)) ∈ Set.Icc (ε / 2) (1 - ε / 2) :=
      ⟨by rw [le_div_iff₀ hk_pos]; linarith only [hl_lo],
       by rw [div_le_iff₀ hk_pos]; linarith only [hl_hi]⟩
    have hx2_icc : ((r : ℝ) / ((m - k : Nat) : ℝ)) ∈ Set.Icc (ε / 2) (1 - ε / 2) :=
      ⟨by rw [le_div_iff₀ hmk_pos]; linarith only [hr_lo],
       by rw [div_le_iff₀ hmk_pos]; linarith only [hr_hi]⟩
    have hb1 := (binEnt_taylor_bounds (by positivity) hp_icc hx1_icc).2
    have hb2 := (binEnt_taylor_bounds (by positivity) hp_icc hx2_icc).2
    have hlin_zero : (k : ℝ) * ((l : ℝ) / (k : ℝ) - (t : ℝ) / (m : ℝ)) +
        ((m - k : Nat) : ℝ) * ((r : ℝ) / ((m - k : Nat) : ℝ) - (t : ℝ) / (m : ℝ)) = 0 := by
      field_simp [hk_pos.ne', hmk_pos.ne', hm_pos.ne']
      rw [hmk_sub, hr_sub]; ring
    let Δ : ℝ := (l : ℝ) - (t : ℝ) * (k : ℝ) / (m : ℝ)
    have hΔ_sq : Δ ^ 2 ≤ d ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hd0])
    have hx1_sq : (k : ℝ) * ((l : ℝ) / (k : ℝ) - (t : ℝ) / (m : ℝ)) ^ 2 = Δ ^ 2 / (k : ℝ) := by
      dsimp only [Δ]; field_simp [hk_pos.ne', hm_pos.ne']
    have hx2_sq : ((m - k : Nat) : ℝ) * ((r : ℝ) / ((m - k : Nat) : ℝ) - (t : ℝ) / (m : ℝ)) ^ 2 =
        Δ ^ 2 / ((m - k : Nat) : ℝ) := by
      dsimp only [Δ]; field_simp [hmk_pos.ne', hm_pos.ne']
      have h1 : (r : ℝ) * (m : ℝ) - ((m - k : Nat) : ℝ) * (t : ℝ) =
          -((m : ℝ) * (l : ℝ) - (t : ℝ) * (k : ℝ)) := by rw [hmk_sub, hr_sub]; ring
      rw [h1]; ring
    have hexp_gap : (m : ℝ) * binEnt ((t : ℝ) / (m : ℝ)) -
        (k : ℝ) * binEnt ((l : ℝ) / (k : ℝ)) -
        ((m - k : Nat) : ℝ) * binEnt ((r : ℝ) / ((m - k : Nat) : ℝ)) ≤ 1 := by
      have hcomb := add_le_add (mul_le_mul_of_nonneg_left hb1 hk_pos.le)
        (mul_le_mul_of_nonneg_left hb2 hmk_pos.le)
      have hsum_d : (k : ℝ) * (binEnt ((t : ℝ) / (m : ℝ)) +
            (Real.log (1 - (t : ℝ) / (m : ℝ)) - Real.log ((t : ℝ) / (m : ℝ))) *
              ((l : ℝ) / (k : ℝ) - (t : ℝ) / (m : ℝ)) -
            binEnt ((l : ℝ) / (k : ℝ))) +
          ((m - k : Nat) : ℝ) * (binEnt ((t : ℝ) / (m : ℝ)) +
            (Real.log (1 - (t : ℝ) / (m : ℝ)) - Real.log ((t : ℝ) / (m : ℝ))) *
              ((r : ℝ) / ((m - k : Nat) : ℝ) - (t : ℝ) / (m : ℝ)) -
            binEnt ((r : ℝ) / ((m - k : Nat) : ℝ))) =
          (m : ℝ) * binEnt ((t : ℝ) / (m : ℝ)) -
            (k : ℝ) * binEnt ((l : ℝ) / (k : ℝ)) -
            ((m - k : Nat) : ℝ) * binEnt ((r : ℝ) / ((m - k : Nat) : ℝ)) := by
        rw [hmk_sub]
        rw [hmk_sub] at hlin_zero
        linear_combination (Real.log (1 - (t : ℝ) / (m : ℝ)) - Real.log ((t : ℝ) / (m : ℝ))) *
          hlin_zero
      have hsum_sq : Δ ^ 2 / (k : ℝ) + Δ ^ 2 / ((m - k : Nat) : ℝ) ≤ 2 * d ^ 2 / (k : ℝ) := by
        have h2 : Δ ^ 2 / ((m - k : Nat) : ℝ) ≤ d ^ 2 / (k : ℝ) := le_trans
          (div_le_div_of_nonneg_right hΔ_sq hmk_pos.le)
          (div_le_div_of_nonneg_left (sq_nonneg d) hk_pos hmk_ge)
        have h1 : Δ ^ 2 / (k : ℝ) ≤ d ^ 2 / (k : ℝ) :=
          div_le_div_of_nonneg_right hΔ_sq hk_pos.le
        rw [show 2 * d ^ 2 / (k : ℝ) = d ^ 2 / (k : ℝ) + d ^ 2 / (k : ℝ) by ring]
        exact add_le_add h1 h2
      have hk_bound : (1 / (ε / 2)) * (2 * d ^ 2 / (k : ℝ)) ≤ 1 := by
        have hk4' : 4 * d ^ 2 ≤ ε * (k : ℝ) := by
          linarith only [show 4 * d ^ 2 ≤ (k : ℝ) * ε by rwa [div_le_iff₀ hε0] at hk_d2]
        rw [show (1 / (ε / 2 : ℝ)) * (2 * d ^ 2 / (k : ℝ)) = (4 * d ^ 2) / (ε * (k : ℝ)) by
          field_simp [hε0.ne', hk_pos.ne']; ring]
        exact (div_le_one (mul_pos hε0 hk_pos)).mpr hk4'
      have hrhs_le : (k : ℝ) * ((1 / (ε / 2)) * ((l : ℝ) / (k : ℝ) - (t : ℝ) / (m : ℝ)) ^ 2) +
          ((m - k : Nat) : ℝ) * ((1 / (ε / 2)) *
            ((r : ℝ) / ((m - k : Nat) : ℝ) - (t : ℝ) / (m : ℝ)) ^ 2) ≤ 1 := by
        calc _ = (1 / (ε / 2)) * (Δ ^ 2 / (k : ℝ) + Δ ^ 2 / ((m - k : Nat) : ℝ)) := by
              rw [← hx1_sq, ← hx2_sq]; ring
          _ ≤ (1 / (ε / 2)) * (2 * d ^ 2 / (k : ℝ)) :=
              mul_le_mul_of_nonneg_left hsum_sq (by positivity)
          _ ≤ 1 := hk_bound
      linarith only [hcomb, hsum_d, hrhs_le]
    have hst := (hypergeom_stirling_bounds (by omega : k ≤ m) htm hl_ge1 hl_lt_k
      hr_ge1 hr_lt_mk ht_ge1 ht_lt_m).1
    have hsq_k_ge : 2 / Real.sqrt (k : ℝ) ≤
        Real.sqrt ((k : ℝ) / ((l : ℝ) * ((k - l : Nat) : ℝ))) := by
      have hkl_sub : ((k - l : Nat) : ℝ) = (k : ℝ) - (l : ℝ) := Nat.cast_sub hlk
      have hprod : (l : ℝ) * ((k - l : Nat) : ℝ) ≤ (k : ℝ) ^ 2 / 4 := by
        rw [hkl_sub]; nlinarith only [sq_nonneg ((l : ℝ) - (k : ℝ) / 2)]
      have hdiv_r : 4 / (k : ℝ) ≤ (k : ℝ) / ((l : ℝ) * ((k - l : Nat) : ℝ)) := by
        rw [div_le_div_iff₀ hk_pos (mul_pos (Nat.cast_pos.mpr hl_ge1)
          (Nat.cast_pos.mpr (by omega : 1 ≤ k - l)))]
        nlinarith only [hprod]
      calc 2 / Real.sqrt (k : ℝ) = Real.sqrt (4 / (k : ℝ)) := by
            rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]
        _ ≤ Real.sqrt ((k : ℝ) / ((l : ℝ) * ((k - l : Nat) : ℝ))) := Real.sqrt_le_sqrt hdiv_r
    have hsq_mk_ge : 2 / Real.sqrt ((m - k : Nat) : ℝ) ≤
        Real.sqrt (((m - k : Nat) : ℝ) / ((r : ℝ) * ((m - k - r : Nat) : ℝ))) := by
      have hmkr_sub : ((m - k - r : Nat) : ℝ) = ((m - k : Nat) : ℝ) - (r : ℝ) :=
        Nat.cast_sub hr_lt_mk.le
      have hprod : (r : ℝ) * ((m - k - r : Nat) : ℝ) ≤ ((m - k : Nat) : ℝ) ^ 2 / 4 := by
        rw [hmkr_sub]; nlinarith only [sq_nonneg ((r : ℝ) - ((m - k : Nat) : ℝ) / 2)]
      have hdiv_r : 4 / ((m - k : Nat) : ℝ) ≤
          ((m - k : Nat) : ℝ) / ((r : ℝ) * ((m - k - r : Nat) : ℝ)) := by
        rw [div_le_div_iff₀ hmk_pos (mul_pos (Nat.cast_pos.mpr hr_ge1)
          (Nat.cast_pos.mpr (by omega : 1 ≤ m - k - r)))]
        nlinarith only [hprod]
      calc 2 / Real.sqrt ((m - k : Nat) : ℝ) = Real.sqrt (4 / ((m - k : Nat) : ℝ)) := by
            rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]
        _ ≤ Real.sqrt (((m - k : Nat) : ℝ) / ((r : ℝ) * ((m - k - r : Nat) : ℝ))) :=
            Real.sqrt_le_sqrt hdiv_r
    have hsq_m_ge : ε * Real.sqrt (m : ℝ) ≤
        1 / Real.sqrt ((m : ℝ) / ((t : ℝ) * ((m - t : Nat) : ℝ))) := by
      have hid : 1 / Real.sqrt ((m : ℝ) / ((t : ℝ) * ((m - t : Nat) : ℝ))) =
          Real.sqrt ((t : ℝ) * ((m - t : Nat) : ℝ) / (m : ℝ)) := by
        rw [Real.sqrt_div hm_pos.le, one_div_div, ← Real.sqrt_div (by positivity)]
      have hmt_sub : ((m - t : Nat) : ℝ) = (m : ℝ) - (t : ℝ) := Nat.cast_sub htm
      have hprod : ε ^ 2 * (m : ℝ) ^ 2 ≤ (t : ℝ) * ((m - t : Nat) : ℝ) := by
        have hmt_lo : ε * (m : ℝ) ≤ ((m - t : Nat) : ℝ) := by linarith only [hmt_sub, hε_hi]
        rw [show ε ^ 2 * (m : ℝ) ^ 2 = (ε * (m : ℝ)) * (ε * (m : ℝ)) by ring]
        exact mul_le_mul hε_lo hmt_lo (by positivity) (by positivity)
      have hrec : ε ^ 2 * (m : ℝ) ≤ (t : ℝ) * ((m - t : Nat) : ℝ) / (m : ℝ) := by
        rw [le_div_iff₀ hm_pos]; linarith only [hprod]
      rw [hid]
      calc ε * Real.sqrt (m : ℝ) = Real.sqrt (ε ^ 2 * (m : ℝ)) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hε0.le]
        _ ≤ Real.sqrt ((t : ℝ) * ((m - t : Nat) : ℝ) / (m : ℝ)) := Real.sqrt_le_sqrt hrec
    have hc_le_large : c ≤ 4 * ε * Real.exp (-(8 / 3)) := min_le_left _ _
    have hexp_ge : Real.exp (-1) ≤ Real.exp ((k : ℝ) * binEnt ((l : ℝ) / (k : ℝ)) +
        ((m - k : Nat) : ℝ) * binEnt ((r : ℝ) / ((m - k : Nat) : ℝ)) -
        (m : ℝ) * binEnt ((t : ℝ) / (m : ℝ))) :=
      Real.exp_le_exp.mpr (by linarith only [hexp_gap])
    have hm_ge_mk : 1 ≤ Real.sqrt (m : ℝ) / Real.sqrt ((m - k : Nat) : ℝ) := by
      rw [one_le_div (Real.sqrt_pos.mpr hmk_pos)]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : m - k ≤ m))
    calc c / Real.sqrt (k : ℝ)
        ≤ (4 * ε * Real.exp (-(8 / 3))) / Real.sqrt (k : ℝ) :=
          div_le_div_of_nonneg_right hc_le_large (by positivity)
      _ = Real.exp (-(5 / 3)) * Real.exp (-1) * (4 * ε / Real.sqrt (k : ℝ)) := by
          rw [show Real.exp (-(8 / 3)) = Real.exp (-(5 / 3)) * Real.exp (-1) by
            rw [← Real.exp_add]; congr 1; norm_num]; ring
      _ ≤ Real.exp (-(5 / 3)) * Real.exp (-1) *
            ((2 / Real.sqrt (k : ℝ)) * (2 / Real.sqrt ((m - k : Nat) : ℝ)) *
              (ε * Real.sqrt (m : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc 4 * ε / Real.sqrt (k : ℝ)
              = (4 * ε / Real.sqrt (k : ℝ)) * 1 := (mul_one _).symm
            _ ≤ (4 * ε / Real.sqrt (k : ℝ)) * (Real.sqrt (m : ℝ) / Real.sqrt ((m - k : Nat) : ℝ)) :=
                mul_le_mul_of_nonneg_left hm_ge_mk (by positivity)
            _ = _ := by ring
      _ ≤ Real.exp (-(5 / 3)) * Real.exp _ *
            (Real.sqrt ((k : ℝ) / ((l : ℝ) * ((k - l : Nat) : ℝ))) *
              Real.sqrt (((m - k : Nat) : ℝ) / ((r : ℝ) * ((m - k - r : Nat) : ℝ))) *
              (1 / Real.sqrt ((m : ℝ) / ((t : ℝ) * ((m - t : Nat) : ℝ))))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp_ge (by positivity))
            (mul_le_mul (mul_le_mul hsq_k_ge hsq_mk_ge (by positivity) (by positivity))
              hsq_m_ge (by positivity) (by positivity))
            (by positivity) (by positivity)
      _ ≤ hypergeomProb m k t l := hst
  · have hk_lt : k < N₀ := lt_of_not_ge hkN
    by_cases hmM : M₀ ≤ m
    · have hM0_le : 2 * (N₀ : ℝ) / ε ≤ (M₀ : ℝ) := Nat.le_ceil _
      have hm_ge : 2 * (N₀ : ℝ) / ε ≤ (m : ℝ) := le_trans hM0_le (by exact_mod_cast hmM)
      have hk_eps_m : (k : ℝ) ≤ (ε / 2) * (m : ℝ) := by
        have hN_r : (k : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hk_lt.le
        have h2N : 2 * (N₀ : ℝ) ≤ (m : ℝ) * ε := by rwa [div_le_iff₀ hε0] at hm_ge
        linarith only [hN_r, h2N]
      have hquot := descFactorial_choose_quot (by omega : k ≤ m) hlk hlt htl
      have hch_kl : (1 : ℝ) ≤ (Nat.choose k l : ℝ) := by exact_mod_cast Nat.choose_pos hlk
      have hdesc_rat : (ε / 2) ^ k ≤
          (Nat.descFactorial t l : ℝ) * (Nat.descFactorial (m - t) (k - l) : ℝ) /
            (Nat.descFactorial m k : ℝ) := by
        have hdesc_lb : ∀ (n r : Nat), (∀ j < r, (ε / 2) * (m : ℝ) ≤ ((n - j : Nat) : ℝ)) →
            ((ε / 2) * (m : ℝ)) ^ r ≤ (Nat.descFactorial n r : ℝ) := by
          intro n r hrj
          induction r with
          | zero => simp
          | succ r ih =>
              rw [Nat.descFactorial_succ, pow_succ', Nat.cast_mul]
              exact mul_le_mul (hrj r (Nat.lt_succ_self r))
                (ih (fun j hj => hrj j (Nat.lt_trans hj (Nat.lt_succ_self r))))
                (by positivity) (by positivity)
        have htl_lb : ((ε / 2) * (m : ℝ)) ^ l ≤ (Nat.descFactorial t l : ℝ) := by
          refine hdesc_lb t l fun j hj => ?_
          rw [Nat.cast_sub (by omega : j ≤ t)]
          have hj_r : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : j ≤ k)
          linarith only [hε_lo, hk_eps_m, hj_r]
        have hmt_lb : ((ε / 2) * (m : ℝ)) ^ (k - l) ≤ (Nat.descFactorial (m - t) (k - l) : ℝ) := by
          refine hdesc_lb (m - t) (k - l) fun j hj => ?_
          rw [Nat.cast_sub (by omega : j ≤ m - t), Nat.cast_sub htm]
          have hj_r : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : j ≤ k)
          linarith only [hε_hi, hk_eps_m, hj_r]
        have hm_ub : (Nat.descFactorial m k : ℝ) ≤ (m : ℝ) ^ k :=
          by exact_mod_cast Nat.descFactorial_le_pow m k
        have hmd_pos : (0 : ℝ) < (Nat.descFactorial m k : ℝ) :=
          Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
        have hnum_lb : ((ε / 2) * (m : ℝ)) ^ k ≤
            (Nat.descFactorial t l : ℝ) * (Nat.descFactorial (m - t) (k - l) : ℝ) := by
          have hpow : ((ε / 2) * (m : ℝ)) ^ l * ((ε / 2) * (m : ℝ)) ^ (k - l) =
              ((ε / 2) * (m : ℝ)) ^ k := by rw [← pow_add, Nat.add_sub_cancel' hlk]
          rw [← hpow]
          exact mul_le_mul htl_lb hmt_lb (by positivity) (by positivity)
        calc (ε / 2) ^ k = ((ε / 2) * (m : ℝ)) ^ k / (m : ℝ) ^ k := by
              rw [mul_pow, mul_div_cancel_right₀ _ (pow_pos hm_pos k).ne']
          _ ≤ (Nat.descFactorial t l : ℝ) * (Nat.descFactorial (m - t) (k - l) : ℝ) /
                (m : ℝ) ^ k := div_le_div_of_nonneg_right hnum_lb (by positivity)
          _ ≤ (Nat.descFactorial t l : ℝ) * (Nat.descFactorial (m - t) (k - l) : ℝ) /
                (Nat.descFactorial m k : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) hmd_pos hm_ub
      have hpow_mono : (ε / 2) ^ N₀ ≤ (ε / 2) ^ k :=
        pow_le_pow_of_le_one (by positivity) (by linarith only [hε_half]) hk_lt.le
      have hc_le : c ≤ (ε / 2) ^ N₀ := le_trans (min_le_right _ _) (min_le_left _ _)
      have hprob_eq : hypergeomProb m k t l =
          (Nat.choose k l : ℝ) * ((Nat.choose (m - k) (t - l) : ℝ) / (Nat.choose m t : ℝ)) := by
        unfold hypergeomProb; simp only [hlt, ↓reduceIte]; push_cast; ring
      calc c / Real.sqrt (k : ℝ) ≤ c := div_le_self hc_pos.le hsqrt_k_ge
        _ ≤ (ε / 2) ^ N₀ := hc_le
        _ ≤ (ε / 2) ^ k := hpow_mono
        _ ≤ 1 * ((Nat.choose (m - k) (t - l) : ℝ) / (Nat.choose m t : ℝ)) := by
            rw [one_mul, hquot]; exact hdesc_rat
        _ ≤ hypergeomProb m k t l := by
            rw [hprob_eq]; exact mul_le_mul_of_nonneg_right hch_kl (by positivity)
    · have hm_lt : m < M₀ := lt_of_not_ge hmM
      have hch_num : (1 : ℝ) ≤ ((Nat.choose k l * Nat.choose (m - k) (t - l) : Nat) : ℝ) := by
        exact_mod_cast Nat.mul_pos (Nat.choose_pos hlk) (Nat.choose_pos htl)
      have hch_den : (Nat.choose m t : ℝ) ≤ (2 : ℝ) ^ M₀ := by
        have h1 : Nat.choose m t ≤ 2 ^ m := Nat.choose_le_two_pow m t
        exact le_trans (by exact_mod_cast h1) (pow_le_pow_right₀ (by norm_num) hm_lt.le)
      have hch_pos : (0 : ℝ) < (Nat.choose m t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos htm)
      have hc_le : c ≤ 1 / (2 : ℝ) ^ M₀ := le_trans (min_le_right _ _) (min_le_right _ _)
      have hprob_eq : hypergeomProb m k t l =
          ((Nat.choose k l * Nat.choose (m - k) (t - l) : Nat) : ℝ) / (Nat.choose m t : ℝ) := by
        unfold hypergeomProb; simp only [hlt, ↓reduceIte]
      calc c / Real.sqrt (k : ℝ) ≤ c := div_le_self hc_pos.le hsqrt_k_ge
        _ ≤ 1 / (2 : ℝ) ^ M₀ := hc_le
        _ ≤ 1 / (Nat.choose m t : ℝ) := div_le_div_of_nonneg_left (by norm_num) hch_pos hch_den
        _ ≤ hypergeomProb m k t l := by
            rw [hprob_eq]; exact div_le_div_of_nonneg_right hch_num hch_pos.le

/-- **Lemma 4 (Antichain Hypergeometric Bound via LYM & Lemma 3):**
For an antichain `𝒜` supported on `S₀` with `1 ≤ |S₀| ≤ m / 2` and `ε * m ≤ t ≤ (1 - ε) * m`,
`Pr[T ∩ S₀ ∈ 𝒜] ≤ (3 / ε^2) / √(|S₀|)`. -/
theorem lemma4_antichain_hypergeom_le {m t : Nat} {ε : ℝ} (hε0 : 0 < ε) (htm : t ≤ m)
    (S₀ : Finset (Fin m)) (hk1 : 1 ≤ S₀.card) (hkm : S₀.card ≤ m / 2)
    (hε_lo : ε * (m : ℝ) ≤ (t : ℝ)) (hε_hi : (t : ℝ) ≤ (1 - ε) * (m : ℝ))
    {𝒜 : Finset (Finset (Fin m))} (hanti : IsAntichainOn S₀ 𝒜) :
    probEvent (subsetCardDist htm) (fun T => T.1 ∩ S₀ ∈ 𝒜) ≤
      (3 / ε ^ 2) / Real.sqrt (S₀.card : ℝ) := by
  have hpart :
      (Finset.univ.filter fun T : SubsetCard m t => T.1 ∩ S₀ ∈ 𝒜).card =
        ∑ R ∈ 𝒜, (Finset.univ.filter fun T : SubsetCard m t => T.1 ∩ S₀ = R).card := by
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun T : SubsetCard m t => T.1 ∩ S₀)
      (s := Finset.univ.filter fun T : SubsetCard m t => T.1 ∩ S₀ ∈ 𝒜)
      (t := 𝒜)]
    · refine Finset.sum_congr rfl fun R hR => ?_
      congr 1; ext T
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hR, h⟩⟩
    · intro T hT
      exact (Finset.mem_filter.mp hT).2
  have hprob_sum :
      probEvent (subsetCardDist htm) (fun T => T.1 ∩ S₀ ∈ 𝒜) =
        ∑ R ∈ 𝒜,
          ((if R.card ≤ t then Nat.choose (m - S₀.card) (t - R.card) else 0 : Nat) : ℝ) /
            (Nat.choose m t : ℝ) := by
    unfold probEvent subsetCardDist unifProbDist
    simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_subsetCard,
      ← div_eq_mul_inv, hpart, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun R hR => ?_
    rw [card_subsetCard_inter_eq S₀ R (hanti.1 R hR)]
  have hterm_le : ∀ R ∈ 𝒜,
      ((if R.card ≤ t then Nat.choose (m - S₀.card) (t - R.card) else 0 : Nat) : ℝ) /
        (Nat.choose m t : ℝ) ≤
      ((3 / ε ^ 2) / Real.sqrt (S₀.card : ℝ)) * (1 / (Nat.choose S₀.card R.card : ℝ)) := by
    intro R hR
    have hRk : R.card ≤ S₀.card := Finset.card_le_card (hanti.1 R hR)
    have hch_pos : (0 : ℝ) < (Nat.choose S₀.card R.card : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos hRk)
    by_cases hRt : R.card ≤ t
    · have hlem3 := lemma3_hypergeom_le (l := R.card) hε0 hk1 hkm hε_lo hε_hi
      have heq : ((Nat.choose (m - S₀.card) (t - R.card) : Nat) : ℝ) / (Nat.choose m t : ℝ) =
          hypergeomProb m S₀.card t R.card * (1 / (Nat.choose S₀.card R.card : ℝ)) := by
        unfold hypergeomProb; simp only [hRt, ↓reduceIte]; push_cast; field_simp [hch_pos.ne']
      simp only [hRt, ↓reduceIte]; rw [heq]
      exact mul_le_mul_of_nonneg_right hlem3 (by positivity)
    · simp only [hRt, ↓reduceIte, Nat.cast_zero, zero_div]; positivity
  calc probEvent (subsetCardDist htm) (fun T => T.1 ∩ S₀ ∈ 𝒜)
      = ∑ R ∈ 𝒜,
          ((if R.card ≤ t then Nat.choose (m - S₀.card) (t - R.card) else 0 : Nat) : ℝ) /
            (Nat.choose m t : ℝ) := hprob_sum
    _ ≤ ∑ R ∈ 𝒜,
          ((3 / ε ^ 2) / Real.sqrt (S₀.card : ℝ)) * (1 / (Nat.choose S₀.card R.card : ℝ)) :=
        Finset.sum_le_sum hterm_le
    _ = ((3 / ε ^ 2) / Real.sqrt (S₀.card : ℝ)) *
          ∑ R ∈ 𝒜, (1 / (Nat.choose S₀.card R.card : ℝ)) := (Finset.mul_sum _ _ _).symm
    _ ≤ ((3 / ε ^ 2) / Real.sqrt (S₀.card : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left (lym_inequality_on S₀ hanti) (by positivity)
    _ = (3 / ε ^ 2) / Real.sqrt (S₀.card : ℝ) := mul_one _

/-- **Uniform Half-Split Central Window Point-Mass Lower Bound:**
For `16 ≤ k`, `2 * k ≤ m` with `m` even (`m % 2 = 0`), and `|l - k / 2| ≤ √k / 4`,
`(1 / 5 : ℝ) / √k ≤ hypergeomProb m k (m / 2) l`. -/
theorem hypergeom_half_window_ge {m k l : Nat} (hk16 : 16 ≤ k) (h2k : 2 * k ≤ m)
    (hm_even : m % 2 = 0) (hwin : |(l : ℝ) - (k : ℝ) / 2| ≤ Real.sqrt (k : ℝ) / 4) :
    (1 / 5 : ℝ) / Real.sqrt (k : ℝ) ≤ hypergeomProb m k (m / 2) l := by
  let t : Nat := m / 2
  let r : Nat := t - l
  have ht_eq2 : 2 * t = m := by dsimp [t]; omega
  have ht_r : (t : ℝ) = (m : ℝ) / 2 := by
    have : (2 : ℝ) * (t : ℝ) = (m : ℝ) := by exact_mod_cast ht_eq2
    linarith only [this]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hmk_ge : (k : ℝ) ≤ ((m - k : Nat) : ℝ) := by exact_mod_cast (by omega : k ≤ m - k)
  have hmk_pos : (0 : ℝ) < ((m - k : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < m - k)
  have hmk_sub : ((m - k : Nat) : ℝ) = (m : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
  have hsqrt_k : Real.sqrt (k : ℝ) ≤ (k : ℝ) / 4 := by
    have h16 : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk16
    have hsq : (k : ℝ) ≤ ((k : ℝ) / 4) ^ 2 := by nlinarith only [h16, hk_pos]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
  have hwin_abs := abs_le.mp hwin
  have hlk_abs : -(k : ℝ) / 16 ≤ (l : ℝ) - (k : ℝ) / 2 ∧
      (l : ℝ) - (k : ℝ) / 2 ≤ (k : ℝ) / 16 :=
    ⟨by linarith only [hwin_abs.1, hsqrt_k], by linarith only [hwin_abs.2, hsqrt_k]⟩
  have hl_ge1 : 1 ≤ l := by
    have : (1 : ℝ) ≤ (l : ℝ) := by linarith only [hlk_abs.1, show (16 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk16]
    exact_mod_cast this
  have hl_lt_k : l < k := by
    have : (l : ℝ) < (k : ℝ) := by linarith only [hlk_abs.2, hk_pos]
    exact_mod_cast this
  have hlt : l ≤ t := by omega
  have hr_eq : (r : ℝ) = (m : ℝ) / 2 - (l : ℝ) := by
    rw [show (r : ℝ) = (t : ℝ) - (l : ℝ) from Nat.cast_sub hlt, ht_r]
  have hr_shift : (r : ℝ) - ((m - k : Nat) : ℝ) / 2 = (k : ℝ) / 2 - (l : ℝ) := by
    linarith only [hr_eq, hmk_sub]
  have hr_ge1 : 1 ≤ r := by
    have : (1 : ℝ) ≤ (r : ℝ) := by
      linarith only [hr_shift, hlk_abs.2, hmk_ge, show (16 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk16]
    exact_mod_cast this
  have hr_lt_mk : r < m - k := by
    have : (r : ℝ) < ((m - k : Nat) : ℝ) := by
      linarith only [hr_shift, hlk_abs.1, hmk_ge, hk_pos]
    exact_mod_cast this
  have ht_ge1 : 1 ≤ t := by omega
  have ht_lt_m : t < m := by omega
  have hp_icc : ((t : ℝ) / (m : ℝ)) ∈ Set.Icc (1 / 4 : ℝ) (1 - 1 / 4) := by
    rw [show (t : ℝ) / (m : ℝ) = 1 / 2 by rw [ht_r]; field_simp [hm_pos.ne']]
    constructor <;> norm_num
  have hx1_icc : ((l : ℝ) / (k : ℝ)) ∈ Set.Icc (1 / 4 : ℝ) (1 - 1 / 4) := by
    constructor
    · rw [le_div_iff₀ hk_pos]; linarith only [hlk_abs.1, hk_pos]
    · rw [div_le_iff₀ hk_pos]; linarith only [hlk_abs.2, hk_pos]
  have hx2_icc : ((r : ℝ) / ((m - k : Nat) : ℝ)) ∈ Set.Icc (1 / 4 : ℝ) (1 - 1 / 4) := by
    constructor
    · rw [le_div_iff₀ hmk_pos]; linarith only [hr_shift, hlk_abs.2, hmk_ge]
    · rw [div_le_iff₀ hmk_pos]; linarith only [hr_shift, hlk_abs.1, hmk_ge]
  have hb1 := (binEnt_taylor_bounds (δ := (1 / 4 : ℝ)) (by norm_num) hp_icc hx1_icc).2
  have hb2 := (binEnt_taylor_bounds (δ := (1 / 4 : ℝ)) (by norm_num) hp_icc hx2_icc).2
  have hlin_zero : (k : ℝ) * ((l : ℝ) / (k : ℝ) - (t : ℝ) / (m : ℝ)) +
      ((m - k : Nat) : ℝ) * ((r : ℝ) / ((m - k : Nat) : ℝ) - (t : ℝ) / (m : ℝ)) = 0 := by
    field_simp [hk_pos.ne', hmk_pos.ne', hm_pos.ne']
    rw [hmk_sub, Nat.cast_sub hlt, ht_r]; ring
  let Δ : ℝ := (l : ℝ) - (k : ℝ) / 2
  have hΔ_sq : Δ ^ 2 ≤ (k : ℝ) / 16 := by
    have h1 : Δ ^ 2 ≤ (Real.sqrt (k : ℝ) / 4) ^ 2 := by
      refine sq_le_sq.mpr ?_
      rw [show |Real.sqrt (k : ℝ) / 4| = Real.sqrt (k : ℝ) / 4 from
        abs_of_nonneg (by positivity)]
      exact hwin
    calc Δ ^ 2 ≤ (Real.sqrt (k : ℝ) / 4) ^ 2 := h1
      _ = (k : ℝ) / 16 := by rw [div_pow, Real.sq_sqrt hk_pos.le]; norm_num
  have hx1_sq : (k : ℝ) * ((l : ℝ) / (k : ℝ) - (t : ℝ) / (m : ℝ)) ^ 2 = Δ ^ 2 / (k : ℝ) := by
    dsimp only [Δ]; rw [show (t : ℝ) / (m : ℝ) = 1 / 2 by rw [ht_r]; field_simp [hm_pos.ne']]
    field_simp [hk_pos.ne']
  have hx2_sq : ((m - k : Nat) : ℝ) * ((r : ℝ) / ((m - k : Nat) : ℝ) - (t : ℝ) / (m : ℝ)) ^ 2 =
      Δ ^ 2 / ((m - k : Nat) : ℝ) := by
    dsimp only [Δ]; rw [show (t : ℝ) / (m : ℝ) = 1 / 2 by rw [ht_r]; field_simp [hm_pos.ne']]
    field_simp [hmk_pos.ne']
    have h2r : (r : ℝ) * 2 - ((m - k : Nat) : ℝ) = -(2 * (l : ℝ) - (k : ℝ)) := by
      linarith only [hr_shift]
    rw [h2r]; ring
  have hexp_ge : -(1 / 2 : ℝ) ≤ (k : ℝ) * binEnt ((l : ℝ) / (k : ℝ)) +
      ((m - k : Nat) : ℝ) * binEnt ((r : ℝ) / ((m - k : Nat) : ℝ)) -
      (m : ℝ) * binEnt ((t : ℝ) / (m : ℝ)) := by
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left hb1 hk_pos.le)
      (mul_le_mul_of_nonneg_left hb2 hmk_pos.le)
    have hsum_d : (k : ℝ) * (binEnt ((t : ℝ) / (m : ℝ)) +
          (Real.log (1 - (t : ℝ) / (m : ℝ)) - Real.log ((t : ℝ) / (m : ℝ))) *
            ((l : ℝ) / (k : ℝ) - (t : ℝ) / (m : ℝ)) -
          binEnt ((l : ℝ) / (k : ℝ))) +
        ((m - k : Nat) : ℝ) * (binEnt ((t : ℝ) / (m : ℝ)) +
          (Real.log (1 - (t : ℝ) / (m : ℝ)) - Real.log ((t : ℝ) / (m : ℝ))) *
            ((r : ℝ) / ((m - k : Nat) : ℝ) - (t : ℝ) / (m : ℝ)) -
          binEnt ((r : ℝ) / ((m - k : Nat) : ℝ))) =
        (m : ℝ) * binEnt ((t : ℝ) / (m : ℝ)) -
          (k : ℝ) * binEnt ((l : ℝ) / (k : ℝ)) -
          ((m - k : Nat) : ℝ) * binEnt ((r : ℝ) / ((m - k : Nat) : ℝ)) := by
      rw [hmk_sub]; rw [hmk_sub] at hlin_zero
      linear_combination (Real.log (1 - (t : ℝ) / (m : ℝ)) - Real.log ((t : ℝ) / (m : ℝ))) *
        hlin_zero
    have hsum_sq : Δ ^ 2 / (k : ℝ) + Δ ^ 2 / ((m - k : Nat) : ℝ) ≤ 1 / 8 := by
      have h2 : Δ ^ 2 / ((m - k : Nat) : ℝ) ≤ Δ ^ 2 / (k : ℝ) :=
        div_le_div_of_nonneg_left (sq_nonneg Δ) hk_pos hmk_ge
      have h1 : Δ ^ 2 / (k : ℝ) ≤ 1 / 16 := by
        rw [div_le_iff₀ hk_pos]; linarith only [hΔ_sq]
      linarith only [h1, h2]
    have hrhs_le : (k : ℝ) * ((1 / (1 / 4 : ℝ)) * ((l : ℝ) / (k : ℝ) - (t : ℝ) / (m : ℝ)) ^ 2) +
        ((m - k : Nat) : ℝ) * ((1 / (1 / 4 : ℝ)) *
          ((r : ℝ) / ((m - k : Nat) : ℝ) - (t : ℝ) / (m : ℝ)) ^ 2) ≤ 1 / 2 := by
      calc _ = 4 * (Δ ^ 2 / (k : ℝ) + Δ ^ 2 / ((m - k : Nat) : ℝ)) := by
            rw [← hx1_sq, ← hx2_sq]; ring
        _ ≤ 4 * (1 / 8 : ℝ) := mul_le_mul_of_nonneg_left hsum_sq (by norm_num)
        _ = 1 / 2 := by norm_num
    linarith only [hcomb, hsum_d, hrhs_le]
  have hst := (hypergeom_stirling_bounds (by omega : k ≤ m) (by omega : t ≤ m) hl_ge1 hl_lt_k
    hr_ge1 hr_lt_mk ht_ge1 ht_lt_m).1
  have hsq_k_ge : 2 / Real.sqrt (k : ℝ) ≤ Real.sqrt ((k : ℝ) / ((l : ℝ) * ((k - l : Nat) : ℝ))) := by
    have hkl_sub : ((k - l : Nat) : ℝ) = (k : ℝ) - (l : ℝ) := Nat.cast_sub hl_lt_k.le
    have hprod : (l : ℝ) * ((k - l : Nat) : ℝ) ≤ (k : ℝ) ^ 2 / 4 := by
      rw [hkl_sub]; nlinarith only [sq_nonneg ((l : ℝ) - (k : ℝ) / 2)]
    have hdiv_r : 4 / (k : ℝ) ≤ (k : ℝ) / ((l : ℝ) * ((k - l : Nat) : ℝ)) := by
      rw [div_le_div_iff₀ hk_pos (mul_pos (Nat.cast_pos.mpr hl_ge1)
        (Nat.cast_pos.mpr (by omega : 1 ≤ k - l)))]
      nlinarith only [hprod]
    calc 2 / Real.sqrt (k : ℝ) = Real.sqrt (4 / (k : ℝ)) := by
          rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt ((k : ℝ) / ((l : ℝ) * ((k - l : Nat) : ℝ))) := Real.sqrt_le_sqrt hdiv_r
  have hsq_mk_ge : 2 / Real.sqrt ((m - k : Nat) : ℝ) ≤
      Real.sqrt (((m - k : Nat) : ℝ) / ((r : ℝ) * ((m - k - r : Nat) : ℝ))) := by
    have hmkr_sub : ((m - k - r : Nat) : ℝ) = ((m - k : Nat) : ℝ) - (r : ℝ) :=
      Nat.cast_sub hr_lt_mk.le
    have hprod : (r : ℝ) * ((m - k - r : Nat) : ℝ) ≤ ((m - k : Nat) : ℝ) ^ 2 / 4 := by
      rw [hmkr_sub]; nlinarith only [sq_nonneg ((r : ℝ) - ((m - k : Nat) : ℝ) / 2)]
    have hdiv_r : 4 / ((m - k : Nat) : ℝ) ≤
        ((m - k : Nat) : ℝ) / ((r : ℝ) * ((m - k - r : Nat) : ℝ)) := by
      rw [div_le_div_iff₀ hmk_pos (mul_pos (Nat.cast_pos.mpr hr_ge1)
        (Nat.cast_pos.mpr (by omega : 1 ≤ m - k - r)))]
      nlinarith only [hprod]
    calc 2 / Real.sqrt ((m - k : Nat) : ℝ) = Real.sqrt (4 / ((m - k : Nat) : ℝ)) := by
          rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt (((m - k : Nat) : ℝ) / ((r : ℝ) * ((m - k - r : Nat) : ℝ))) :=
          Real.sqrt_le_sqrt hdiv_r
  have hsq_m_ge : (1 / 2 : ℝ) * Real.sqrt (m : ℝ) =
      1 / Real.sqrt ((m : ℝ) / ((t : ℝ) * ((m - t : Nat) : ℝ))) := by
    have hmt_eq : ((m - t : Nat) : ℝ) = (m : ℝ) / 2 := by
      rw [Nat.cast_sub (by omega : t ≤ m), ht_r]; ring
    have hprod : (t : ℝ) * ((m - t : Nat) : ℝ) = (m : ℝ) ^ 2 / 4 := by
      rw [ht_r, hmt_eq]; ring
    rw [hprod, show (m : ℝ) / ((m : ℝ) ^ 2 / 4) = 4 / (m : ℝ) by field_simp [hm_pos.ne'],
      Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      one_div_div]
    ring
  have hm_ge_mk : 1 ≤ Real.sqrt (m : ℝ) / Real.sqrt ((m - k : Nat) : ℝ) := by
    rw [one_le_div (Real.sqrt_pos.mpr hmk_pos)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : m - k ≤ m))
  have hexp_num : (1 / 10 : ℝ) ≤ Real.exp (-(13 / 6 : ℝ)) := by
    have hexp1 : Real.exp (1 : ℝ) < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hadd := Real.add_one_le_exp (-(1 / 6 : ℝ))
    have hexp16 : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by
      rw [Real.exp_neg] at hadd
      have he_pos : 0 < Real.exp (1 / 6 : ℝ) := Real.exp_pos _
      rw [inv_eq_one_div, le_div_iff₀ he_pos] at hadd
      linarith only [hadd]
    have h136 : Real.exp (13 / 6 : ℝ) ≤ 10 := by
      calc Real.exp (13 / 6 : ℝ)
          = Real.exp (1 : ℝ) * Real.exp (1 : ℝ) * Real.exp (1 / 6 : ℝ) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; norm_num
        _ ≤ 2.72 * 2.72 * (6 / 5 : ℝ) := by
              exact mul_le_mul (mul_le_mul hexp1.le hexp1.le (by positivity) (by norm_num))
                hexp16 (by positivity) (by positivity)
        _ ≤ 10 := by norm_num
    rw [show -(13 / 6 : ℝ) = -(13 / 6) by ring, Real.exp_neg, inv_eq_one_div,
      le_div_iff₀ (Real.exp_pos _)]
    linarith only [h136]
  have hexp_e : Real.exp (-(1 / 2 : ℝ)) ≤
      Real.exp ((k : ℝ) * binEnt ((l : ℝ) / (k : ℝ)) +
        ((m - k : Nat) : ℝ) * binEnt ((r : ℝ) / ((m - k : Nat) : ℝ)) -
        (m : ℝ) * binEnt ((t : ℝ) / (m : ℝ))) := Real.exp_le_exp.mpr hexp_ge
  calc (1 / 5 : ℝ) / Real.sqrt (k : ℝ)
      = 2 * (1 / 10 : ℝ) / Real.sqrt (k : ℝ) := by ring
    _ ≤ 2 * Real.exp (-(13 / 6 : ℝ)) / Real.sqrt (k : ℝ) :=
        div_le_div_of_nonneg_right (by linarith only [hexp_num]) (by positivity)
    _ = Real.exp (-(5 / 3)) * Real.exp (-(1 / 2)) * ((2 / Real.sqrt (k : ℝ)) * 1) := by
        rw [← Real.exp_add, show -(5 / 3 : ℝ) + -(1 / 2) = -(13 / 6) by norm_num]; ring
    _ ≤ Real.exp (-(5 / 3)) * Real.exp ((k : ℝ) * binEnt ((l : ℝ) / (k : ℝ)) +
          ((m - k : Nat) : ℝ) * binEnt ((r : ℝ) / ((m - k : Nat) : ℝ)) -
          (m : ℝ) * binEnt ((t : ℝ) / (m : ℝ))) *
          ((2 / Real.sqrt (k : ℝ)) * (Real.sqrt (m : ℝ) / Real.sqrt ((m - k : Nat) : ℝ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hexp_e (by positivity))
          (mul_le_mul_of_nonneg_left hm_ge_mk (by positivity)) (by positivity) (by positivity)
    _ = Real.exp (-(5 / 3)) * Real.exp ((k : ℝ) * binEnt ((l : ℝ) / (k : ℝ)) +
          ((m - k : Nat) : ℝ) * binEnt ((r : ℝ) / ((m - k : Nat) : ℝ)) -
          (m : ℝ) * binEnt ((t : ℝ) / (m : ℝ))) *
          ((2 / Real.sqrt (k : ℝ)) * (2 / Real.sqrt ((m - k : Nat) : ℝ)) *
            ((1 / 2 : ℝ) * Real.sqrt (m : ℝ))) := by ring
    _ ≤ Real.exp (-(5 / 3)) * Real.exp ((k : ℝ) * binEnt ((l : ℝ) / (k : ℝ)) +
          ((m - k : Nat) : ℝ) * binEnt ((r : ℝ) / ((m - k : Nat) : ℝ)) -
          (m : ℝ) * binEnt ((t : ℝ) / (m : ℝ))) *
          (Real.sqrt ((k : ℝ) / ((l : ℝ) * ((k - l : Nat) : ℝ))) *
            Real.sqrt (((m - k : Nat) : ℝ) / ((r : ℝ) * ((m - k - r : Nat) : ℝ))) *
            (1 / Real.sqrt ((m : ℝ) / ((t : ℝ) * ((m - t : Nat) : ℝ))))) :=
        mul_le_mul_of_nonneg_left
          (by rw [hsq_m_ge]
              exact mul_le_mul (mul_le_mul hsq_k_ge hsq_mk_ge (by positivity) (by positivity))
                le_rfl (by positivity) (by positivity))
          (by positivity)
    _ ≤ hypergeomProb m k (m / 2) l := hst

end LYMAndHypergeometric

end PNP.KP17HypergeometricBoundsCore
