/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.ForrelationQuantumQueryCore
import PNP.RazTalAC0FourierTailCore
import PNP.GMRTV12PseudorandomRestrictCore
import PNP.PolarizingRandomWalkCore

/-!
# Second-Level Fourier PRGs (`CHLT '19`), Unconditional `AC⁰` Polarization, & `AC⁰[⊕]` Frontier

This module formalizes the second-level Fourier pseudorandom generator framework of
Chattopadhyay, Hatami, Lovett, and Tal (*ITCS 2019*, `doi:10.4230/LIPIcs.ITCS.2019.22`),
bridging `PNP.PolarizingRandomWalkCore` with `PNP.RazTalAC0FourierTailCore`:

1. **Level-2 Hessian-Restriction Bridge & Unconditional Small-Step Walk (`Section 1`):**
   - Defines `partialDerivS f x S` and proves `polarRestrictPMF_fourierCoeff_eq`:
     `∑ ρ, polarRestrictPMF x ρ * fourierCoeff (restrictFn f ρ) S = (∏ i ∈ S, (1 - |x i|)) * partialDerivS f x S`.
   - Derives `hessian_l1_le_of_restrict_l12`: whenever `∀ ρ, L_{1, 2}(f|_ρ) ≤ b`,
     `∑_{|S|=2} |∂_S f̃(x)| ≤ 4 * b` everywhere on `[-1/2, 1/2]^n`.
   - Proves `raztal_small_step_polarizing_walk_unconditional`: every `f` with `∀ ρ, L_{1, 2}(f|_ρ) ≤ b`
     is unconditionally `(1 / invEps)`-fooled by `slowLevel2PRG` via `polarWalkRound`.
2. **`CHLT '19` Theorem 2.2: Unconditional Fractional-to-Boolean PRG Lifting (`Section 2`):**
   - Defines `fracPolarWalk` for arbitrary `[-1, 1]^n`-valued fractional generators and proves
     `polarPot_frac_step_le`: every `p`-noticeable fractional step contracts `polarPot x = √(1 - x²)`
     by `(1 - p / 16 + δ_mean)`.
   - Proves `chlt19_fractional_to_boolean_prg`: any `p`-noticeable fractional PRG lifts
     unconditionally via `O((1/p) · log(n · invEps))` polarizing iterations to a Boolean PRG.
3. **`CHLT '19` PRG Seed-Length Bound & `AC⁰` Instantiation (`Section 3`):**
   - Defines `chltSeedLen n b invEps` with unconditional nontrivial upper bound `chltSeedLen_le`
     (`≤ 512 * (max b 1)^2 * (max invEps 1)^2 * (clog₂(4 n invEps + 2) + 4)^3`) and proves
     `chlt19_second_level_prg_theorem` under explicit `CHLTFractionalPRGSpec`.
   - Directly instantiates `PNP.RazTalAC0FourierTailCore.ac0_fourier_l1_level2_bound` for both an
     unconditional `AC⁰` polarizing walk (`ac0_raztal_polarizing_walk_unconditional`) and the
     polylog-seed `AC⁰` PRG (`ac0_chlt19_prg_theorem`).
4. **Open `AC⁰[⊕]` Fourier-Growth Conjecture & Concrete Witnesses (`Section 4`):**
   - Defines `AC0ParityFormula`, keeps `AC0ParitySecondFourierConjecture` explicitly open, and
     provides conditional `AC⁰[⊕]` PRG theorems plus concrete `decide` witnesses.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SecondFourierLevelPRGTheorem

open scoped BigOperators
open PNP.ForrelationQuantumQueryCore
open PNP.RazTalAC0FourierTailCore
open PNP.NisanZuckermanExtractorCore (unifDist mapDist prodDist mapDist_comp)
open PNP.GMRTV12PseudorandomRestrictCore (IsEpsBiased aghpBitGen aghpBitGen_isEpsBiased)
open PNP.PolarizingRandomWalkCore

attribute [local instance 2000] Fintype.decidablePiFintype

/-! ## Section 1: Level-2 Hessian-Restriction Bridge & Unconditional Small-Step Walk -/

section HessianAndSlowWalk

/-- Multilinear partial derivative `∂_S f̃(x) = ∑_{R ⊇ S} f̂(R) · ∏_{r ∈ R \ S} x_r`. -/
noncomputable def partialDerivS {n : Nat} (f : (Fin n → Bool) → ℝ)
    (x : Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  ∑ R ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun R => S ⊆ R),
    fourierCoeff f R * ∏ r ∈ R \ S, x r

-- Single-coordinate factor appearing in `polarRestrictPMF` Fourier coefficient expectation.
private noncomputable def restrictWeightCoord (x_i : ℝ) (inR inS : Bool) (o : Option Bool) : ℝ :=
  polarRestrictCoord x_i o *
    match o with
    | none => if inR = inS then 1 else 0
    | some b => if inS then 0 else if inR then boolSign b else 1

private theorem restrictWeightCoord_sum (x_i : ℝ) (hx : |x_i| ≤ 1) (inR inS : Bool) :
    (∑ o : Option Bool, restrictWeightCoord x_i inR inS o) =
      if inS then (if inR then 1 - |x_i| else 0) else (if inR then x_i else 1) := by
  have h1 : (∑ o : Option Bool, restrictWeightCoord x_i inR inS o) =
      restrictWeightCoord x_i inR inS none +
        restrictWeightCoord x_i inR inS (some false) +
        restrictWeightCoord x_i inR inS (some true) := by
    rw [Fintype.sum_option, Fintype.sum_bool]
    ring
  rw [h1]
  unfold restrictWeightCoord polarRestrictCoord boolSign
  have hx0 : 0 ≤ 1 - |x_i| := by linarith
  cases inS <;> cases inR <;> simp
  · by_cases hx_pos : 0 ≤ x_i
    · have habs : |x_i| = x_i := abs_of_nonneg hx_pos
      have hmn : -x_i ≤ 0 := by linarith
      simp [max_eq_left hx_pos, max_eq_right hmn, habs]
    · have hx_lt : x_i < 0 := lt_of_not_ge hx_pos
      have habs : |x_i| = -x_i := abs_of_neg hx_lt
      have hxle : x_i ≤ 0 := hx_lt.le
      have hmn : 0 ≤ -x_i := by linarith
      simp [max_eq_right hxle, max_eq_left hmn, habs]
  · by_cases hx_pos : 0 ≤ x_i
    · have hmn : -x_i ≤ 0 := by linarith
      simp [max_eq_left hx_pos, max_eq_right hmn]
    · have hx_lt : x_i < 0 := lt_of_not_ge hx_pos
      have hxle : x_i ≤ 0 := hx_lt.le
      have hmn : 0 ≤ -x_i := by linarith
      simp [max_eq_right hxle, max_eq_left hmn]

/-- Expectation of `fourierCoeff (restrictFn (fourierChar R) ρ) S` under `polarRestrictPMF x`. -/
private theorem polarRestrictPMF_fourierChar_expect {n : Nat} {x : Fin n → ℝ}
    (hx : ∀ i, |x i| ≤ 1) (R S : Finset (Fin n)) :
    ∑ ρ : Fin n → Option Bool,
        polarRestrictPMF x ρ * fourierCoeff (restrictFn (fourierChar R) ρ) S =
      if S ⊆ R then (∏ i ∈ S, (1 - |x i|)) * (∏ r ∈ R \ S, x r) else 0 := by
  have hchar : ∀ ρ : Fin n → Option Bool,
      fourierCoeff (restrictFn (fourierChar R) ρ) S =
        ∏ i : Fin n,
          match ρ i with
          | none => if decide (i ∈ R) = decide (i ∈ S) then 1 else 0
          | some b => if decide (i ∈ S) then 0 else if decide (i ∈ R) then boolSign b else 1 := by
    intro ρ
    unfold fourierCoeff uniformExpect restrictFn completeAssign
    have hprod_y : ∀ y : Fin n → Bool,
        fourierChar R (fun i => (ρ i).getD (y i)) * fourierChar S y =
          ∏ i : Fin n,
            ((if i ∈ R then boolSign ((ρ i).getD (y i)) else 1) *
              (if i ∈ S then boolSign (y i) else 1)) := by
      intro y
      unfold fourierChar
      have hR1 : (∏ i : Fin n, if i ∈ R then boolSign ((ρ i).getD (y i)) else 1) =
          ∏ a ∈ R, boolSign ((ρ a).getD (y a)) := by
        rw [Finset.prod_ite_mem, Finset.univ_inter]
      have hS1 : (∏ i : Fin n, if i ∈ S then boolSign (y i) else 1) =
          ∏ a ∈ S, boolSign (y a) := by
        rw [Finset.prod_ite_mem, Finset.univ_inter]
      rw [← hR1, ← hS1, ← Finset.prod_mul_distrib]
    simp_rw [hprod_y]
    have hsum_prod :
        ∑ y : Fin n → Bool, ∏ i : Fin n,
          ((if i ∈ R then boolSign ((ρ i).getD (y i)) else 1) *
            (if i ∈ S then boolSign (y i) else 1)) =
        ∏ i : Fin n, ∑ b : Bool,
          ((if i ∈ R then boolSign ((ρ i).getD b) else 1) *
            (if i ∈ S then boolSign b else 1)) := by
      rw [Fintype.prod_sum (fun i b =>
        (if i ∈ R then boolSign ((ρ i).getD b) else 1) *
          (if i ∈ S then boolSign b else 1))]
    rw [hsum_prod]
    have hcard : (Fintype.card (Fin n → Bool) : ℝ)⁻¹ = ∏ _i : Fin n, (2⁻¹ : ℝ) := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      simp [Finset.prod_const]
    rw [hcard, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases hρ : ρ i with
    | none =>
        simp only [Option.getD_none, Fintype.sum_bool]
        by_cases hR : i ∈ R <;> by_cases hS : i ∈ S <;> simp [hR, hS, boolSign] <;> norm_num
    | some b =>
        simp only [Option.getD_some, Fintype.sum_bool]
        cases b <;> by_cases hR : i ∈ R <;> by_cases hS : i ∈ S <;>
          simp [hR, hS, boolSign] <;> norm_num
  have hterm : ∀ ρ : Fin n → Option Bool,
      polarRestrictPMF x ρ * fourierCoeff (restrictFn (fourierChar R) ρ) S =
        ∏ i : Fin n, restrictWeightCoord (x i) (decide (i ∈ R)) (decide (i ∈ S)) (ρ i) := by
    intro ρ
    rw [hchar ρ]
    unfold polarRestrictPMF restrictWeightCoord
    rw [← Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun i o =>
    restrictWeightCoord (x i) (decide (i ∈ R)) (decide (i ∈ S)) o)]
  have hcoord_eq : ∀ i : Fin n,
      (∑ o : Option Bool, restrictWeightCoord (x i) (decide (i ∈ R)) (decide (i ∈ S)) o) =
        (if i ∈ S then (if i ∈ R then 1 - |x i| else 0)
         else (if i ∈ R then x i else 1)) := by
    intro i
    rw [restrictWeightCoord_sum (x i) (hx i)]
    by_cases hS : i ∈ S <;> by_cases hR : i ∈ R <;> simp [hS, hR]
  simp_rw [hcoord_eq]
  by_cases hSR : S ⊆ R
  · simp only [hSR, ↓reduceIte]
    have hfactor : ∀ i : Fin n,
        (if i ∈ S then (if i ∈ R then 1 - |x i| else 0) else (if i ∈ R then x i else 1)) =
          (if i ∈ S then 1 - |x i| else 1) * (if i ∈ R \ S then x i else 1) := by
      intro i
      by_cases hS : i ∈ S <;> by_cases hR : i ∈ R
      · simp [hS, hR]
      · exact False.elim (hR (hSR hS))
      · simp [hS, hR]
      · simp [hS, hR]
    simp_rw [hfactor, Finset.prod_mul_distrib]
    congr 1
    · rw [Finset.prod_ite_mem, Finset.univ_inter]
    · rw [Finset.prod_ite_mem, Finset.univ_inter]
  · simp only [hSR, ↓reduceIte]
    obtain ⟨i₀, hi₀S, hi₀R⟩ := Finset.not_subset.mp hSR
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    simp [hi₀S, hi₀R]

/-- **Exact Polarizing Restriction Fourier Derivative Identity:**
For every `x : Fin n → ℝ` with `∀ i, |x i| ≤ 1`, every `f : (Fin n → Bool) → ℝ`, and every
`S : Finset (Fin n)`:
`∑ ρ, polarRestrictPMF x ρ * fourierCoeff (restrictFn f ρ) S = (∏ i ∈ S, (1 - |x i|)) * partialDerivS f x S`. -/
theorem polarRestrictPMF_fourierCoeff_eq {n : Nat} (f : (Fin n → Bool) → ℝ)
    {x : Fin n → ℝ} (hx : ∀ i, |x i| ≤ 1) (S : Finset (Fin n)) :
    ∑ ρ : Fin n → Option Bool, polarRestrictPMF x ρ * fourierCoeff (restrictFn f ρ) S =
      (∏ i ∈ S, (1 - |x i|)) * partialDerivS f x S := by
  have hlin : ∀ ρ : Fin n → Option Bool,
      fourierCoeff (restrictFn f ρ) S =
        ∑ R : Finset (Fin n), fourierCoeff f R * fourierCoeff (restrictFn (fourierChar R) ρ) S := by
    intro ρ
    change uniformExpect (fun y => restrictFn f ρ y * fourierChar S y) =
      ∑ R : Finset (Fin n), fourierCoeff f R *
        uniformExpect (fun y => restrictFn (fourierChar R) ρ y * fourierChar S y)
    unfold uniformExpect restrictFn
    have h1 : ∀ y : Fin n → Bool,
        f (completeAssign ρ y) * fourierChar S y =
          ∑ R : Finset (Fin n),
            fourierCoeff f R * (fourierChar R (completeAssign ρ y) * fourierChar S y) := by
      intro y
      conv_lhs => rw [← fourier_inversion f (completeAssign ρ y)]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun R _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [← Finset.mul_sum]
    ring
  simp_rw [hlin, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hR : ∀ R : Finset (Fin n),
      (∑ ρ : Fin n → Option Bool,
          polarRestrictPMF x ρ * (fourierCoeff f R * fourierCoeff (restrictFn (fourierChar R) ρ) S)) =
        if S ⊆ R then
          (∏ i ∈ S, (1 - |x i|)) * (fourierCoeff f R * ∏ r ∈ R \ S, x r)
        else 0 := by
    intro R
    have hfac :
        (∑ ρ : Fin n → Option Bool,
            polarRestrictPMF x ρ * (fourierCoeff f R * fourierCoeff (restrictFn (fourierChar R) ρ) S)) =
          fourierCoeff f R * ∑ ρ : Fin n → Option Bool,
            polarRestrictPMF x ρ * fourierCoeff (restrictFn (fourierChar R) ρ) S := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ρ _ => by ring
    rw [hfac, polarRestrictPMF_fourierChar_expect hx R S]
    split_ifs <;> ring
  simp_rw [hR, ← Finset.sum_filter]
  unfold partialDerivS
  rw [Finset.mul_sum]

/-- **Unconditional Level-2 Hessian `L₁` Bound (`hessian_l1_le_of_restrict_l12`):**
If every partial restriction `f|_ρ` satisfies `L_{1, 2}(f|_ρ) ≤ b`, then at every point
`x ∈ [-1/2, 1/2]^n` the sum of absolute second partial derivatives obeys
`∑_{|S| = 2} |∂_S f̃(x)| ≤ 4 * b`. -/
theorem hessian_l1_le_of_restrict_l12 {n : Nat} {f : (Fin n → Bool) → ℝ} {b : ℝ}
    (hL2 : ∀ ρ : Fin n → Option Bool, fourierL1Level (restrictFn f ρ) 2 ≤ b)
    {x : Fin n → ℝ} (hx : ∀ i, |x i| ≤ 1 / 2) :
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = 2),
        |partialDerivS f x S| ≤ 4 * b := by
  have hx1 : ∀ i, |x i| ≤ 1 := fun i => (hx i).trans (by norm_num)
  have hterm : ∀ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = 2),
      |partialDerivS f x S| ≤
        4 * ∑ ρ : Fin n → Option Bool,
          polarRestrictPMF x ρ * |fourierCoeff (restrictFn f ρ) S| := by
    intro S hS
    have hSc : S.card = 2 := (Finset.mem_filter.mp hS).2
    have hprod_ge : (1 / 4 : ℝ) ≤ ∏ i ∈ S, (1 - |x i|) := by
      rcases Finset.card_eq_two.mp hSc with ⟨a, b', hab, rfl⟩
      rw [Finset.prod_pair hab]
      have ha : (1 / 2 : ℝ) ≤ 1 - |x a| := by linarith [hx a]
      have hb' : (1 / 2 : ℝ) ≤ 1 - |x b'| := by linarith [hx b']
      nlinarith
    have hprod_pos : 0 < ∏ i ∈ S, (1 - |x i|) := lt_of_lt_of_le (by norm_num) hprod_ge
    have hid := polarRestrictPMF_fourierCoeff_eq f hx1 S
    have hle_sum :
        (∏ i ∈ S, (1 - |x i|)) * |partialDerivS f x S| ≤
          ∑ ρ : Fin n → Option Bool,
            polarRestrictPMF x ρ * |fourierCoeff (restrictFn f ρ) S| := by
      rw [← abs_of_pos hprod_pos, ← abs_mul, ← hid]
      calc
        |∑ ρ : Fin n → Option Bool, polarRestrictPMF x ρ * fourierCoeff (restrictFn f ρ) S|
            ≤ ∑ ρ : Fin n → Option Bool,
                |polarRestrictPMF x ρ * fourierCoeff (restrictFn f ρ) S| :=
              Finset.abs_sum_le_sum_abs _ _
        _ = ∑ ρ : Fin n → Option Bool,
              polarRestrictPMF x ρ * |fourierCoeff (restrictFn f ρ) S| := by
              refine Finset.sum_congr rfl fun ρ _ => ?_
              rw [abs_mul, abs_of_nonneg (polarRestrictPMF_nonneg hx1 ρ)]
    have hmul4 :
        |partialDerivS f x S| ≤ 4 * ((∏ i ∈ S, (1 - |x i|)) * |partialDerivS f x S|) := by
      have := mul_le_mul_of_nonneg_right hprod_ge (abs_nonneg (partialDerivS f x S))
      linarith
    exact hmul4.trans (mul_le_mul_of_nonneg_left hle_sum (by norm_num))
  calc
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = 2),
        |partialDerivS f x S|
        ≤ ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = 2),
            4 * ∑ ρ : Fin n → Option Bool,
              polarRestrictPMF x ρ * |fourierCoeff (restrictFn f ρ) S| :=
          Finset.sum_le_sum hterm
    _ = 4 * ∑ ρ : Fin n → Option Bool,
          polarRestrictPMF x ρ * fourierL1Level (restrictFn f ρ) 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun ρ _ => ?_
          rw [← Finset.mul_sum]; rfl
    _ ≤ 4 * ∑ ρ : Fin n → Option Bool, polarRestrictPMF x ρ * b := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ρ _ => ?_) (by norm_num)
          exact mul_le_mul_of_nonneg_left (hL2 ρ) (polarRestrictPMF_nonneg hx1 ρ)
    _ = 4 * b := by
          rw [← Finset.sum_mul, polarRestrictPMF_sum_eq_one, one_mul]

/-- Tail geometric sum bound `∑_{k ≥ 3} u ^ k ≤ 2 * u ^ 3` whenever `0 ≤ u ≤ 1 / 2`. -/
private theorem geom_sum_ge_three_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) (N : Nat) :
    ∑ k ∈ (Finset.range (N + 1)).filter (fun k => 3 ≤ k), u ^ k ≤ 2 * u ^ 3 := by
  have hgeom : ∀ K : Nat, ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ j ≤ 2 := by
    intro K
    induction K with
    | zero => norm_num
    | succ K _ =>
        have hid : (1 - (1 / 2 : ℝ)) * ∑ j ∈ Finset.range (K + 1), (1 / 2 : ℝ) ^ j =
            1 - (1 / 2 : ℝ) ^ (K + 1) := by
          have := mul_geom_sum (1 / 2 : ℝ) (K + 1); linarith
        have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (K + 1) := by positivity
        linarith
  have hmap :
      ∑ k ∈ (Finset.range (N + 1)).filter (fun k => 3 ≤ k), u ^ k =
        ∑ j ∈ ((Finset.range (N + 1)).filter (fun k => 3 ≤ k)).image (fun k => k - 3),
          u ^ (j + 3) := by
    symm
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [Nat.sub_add_cancel (Finset.mem_filter.mp hk).2]
    · intro a ha b hb hab
      dsimp only at hab
      have ha3 := (Finset.mem_filter.mp ha).2
      have hb3 := (Finset.mem_filter.mp hb).2
      omega
  rw [hmap]
  have himg_sub :
      ((Finset.range (N + 1)).filter (fun k => 3 ≤ k)).image (fun k => k - 3) ⊆
        Finset.range (N + 1) := by
    intro j hj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
    have hkN : k < N + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
    exact Finset.mem_range.mpr (by omega)
  calc
    ∑ j ∈ ((Finset.range (N + 1)).filter (fun k => 3 ≤ k)).image (fun k => k - 3), u ^ (j + 3)
        ≤ ∑ j ∈ Finset.range (N + 1), u ^ (j + 3) :=
          Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ => by positivity
    _ = u ^ 3 * ∑ j ∈ Finset.range (N + 1), u ^ j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [pow_add]; ring
    _ ≤ u ^ 3 * ∑ j ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ j :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ hu0 hu1 j) (by positivity)
    _ ≤ u ^ 3 * 2 := mul_le_mul_of_nonneg_left (hgeom (N + 1)) (by positivity)
    _ = 2 * u ^ 3 := by ring

/-- One-step Fourier bound using only `L_{1, 2}(g) ≤ L₂`, `|g| ≤ 1`, and a `δ`-biased step `D`:
`|𝔼_D[g̃(p · y)] - 𝔼_U[g]| ≤ (√n · p + L₂ · p²) · δ + 2 · (p · √n)³` when `p · √n ≤ 1/2`. -/
theorem restricted_level2_epsBiased_bound {n : Nat} {D : RatDist (Fin n → Bool)} {δ : ℚ}
    (hD : IsEpsBiased D δ) (hδ0 : 0 ≤ δ) {g : (Fin n → Bool) → ℝ} (hg : ∀ z, |g z| ≤ 1)
    {L2 p : ℝ} (hL2 : fourierL1Level g 2 ≤ L2) (hp0 : 0 ≤ p)
    (hpu : p * Real.sqrt (n : ℝ) ≤ 1 / 2) :
    |distExpectR D (fun y => multilinearExt g (fun i => p * boolSign (y i))) -
        uniformExpect g| ≤
      (Real.sqrt (n : ℝ) * p + L2 * p ^ 2) * (δ : ℝ) +
        2 * (p * Real.sqrt (n : ℝ)) ^ 3 := by
  have hexpand : ∀ y : Fin n → Bool,
      multilinearExt g (fun i => p * boolSign (y i)) - uniformExpect g =
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card ≠ 0),
          fourierCoeff g S * p ^ S.card * fourierChar S y := by
    intro y
    rw [multilinearExt_eq_fourier, ← fourierCoeff_empty]
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Finset (Fin n)))
      (fun S => fourierCoeff g S * ∏ i ∈ S, (p * boolSign (y i))) (Finset.mem_univ ∅)
    have herase : (Finset.univ : Finset (Finset (Fin n))).erase ∅ =
        (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card ≠ 0) := by
      ext S; simp [Finset.card_eq_zero]
    rw [herase] at hsplit
    simp only [Finset.prod_empty, mul_one] at hsplit
    have hprod_eq : ∀ S : Finset (Fin n),
        fourierCoeff g S * (∏ _i ∈ S, p * boolSign (y _i)) =
          fourierCoeff g S * p ^ S.card * fourierChar S y := by
      intro S
      unfold fourierChar
      rw [Finset.prod_mul_distrib, Finset.prod_const]
      ring
    simp_rw [hprod_eq] at hsplit ⊢
    linarith
  have hsub_eq : distExpectR D (fun y => multilinearExt g (fun i => p * boolSign (y i))) -
      uniformExpect g =
      distExpectR D (fun y => multilinearExt g (fun i => p * boolSign (y i)) - uniformExpect g) := by
    rw [distExpectR_sub, distExpectR_const]
  rw [hsub_eq]
  simp_rw [hexpand]
  have hswap :
      distExpectR D (fun y : Fin n → Bool =>
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card ≠ 0),
          fourierCoeff g S * p ^ S.card * fourierChar S y) =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card ≠ 0),
        fourierCoeff g S * p ^ S.card * distExpectR D (fourierChar S) := by
    unfold distExpectR
    have hmul : ∀ y : Fin n → Bool,
        (D.p y : ℝ) * ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card ≠ 0),
          fourierCoeff g S * p ^ S.card * fourierChar S y =
          ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card ≠ 0),
            fourierCoeff g S * p ^ S.card * ((D.p y : ℝ) * fourierChar S y) := by
      intro y; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ => by ring
    simp_rw [hmul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.mul_sum]
  rw [hswap]
  have hpart :
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card ≠ 0),
          fourierCoeff g S * p ^ S.card * distExpectR D (fourierChar S) =
        ∑ k ∈ (Finset.range (max n 2 + 1)).filter (fun k => k ≠ 0),
          ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k),
            fourierCoeff g S * p ^ k * distExpectR D (fourierChar S) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card)]
    · refine Finset.sum_congr rfl fun k hk => ?_
      refine Finset.sum_congr ?_ fun S hS => ?_
      · ext S
        have hk0 : k ≠ 0 := (Finset.mem_filter.mp hk).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h ▸ hk0, h⟩⟩
      · have hSk : S.card = k := (Finset.mem_filter.mp hS).2
        rw [hSk]
    · intro S hS
      have hne : S.card ≠ 0 := (Finset.mem_filter.mp hS).2
      have hle : S.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ S
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hne⟩
  rw [hpart]
  have hsplit_k :
      (Finset.range (max n 2 + 1)).filter (fun k => k ≠ 0) =
        insert 1 (insert 2 ((Finset.range (max n 2 + 1)).filter (fun k => 3 ≤ k))) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
    omega
  rw [hsplit_k, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  have hδ_nn : (0 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ0
  have hbnd_k : ∀ (k : Nat) (hk : 1 ≤ k) (M : ℝ), fourierL1Level g k ≤ M →
      |∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k),
          fourierCoeff g S * p ^ k * distExpectR D (fourierChar S)| ≤
        M * p ^ k * (δ : ℝ) := by
    intro k hk M hM
    calc
      |∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k),
          fourierCoeff g S * p ^ k * distExpectR D (fourierChar S)|
          ≤ ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k),
              |fourierCoeff g S * p ^ k * distExpectR D (fourierChar S)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k),
              |fourierCoeff g S| * (p ^ k * (δ : ℝ)) := by
            refine Finset.sum_le_sum fun S hS => ?_
            have hSc : S.card = k := (Finset.mem_filter.mp hS).2
            have hSne : S ≠ ∅ := by intro h0; rw [h0, Finset.card_empty] at hSc; omega
            rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hp0 k), mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (distExpectR_isEpsBiased_fourierChar hD hSne)
                (pow_nonneg hp0 k)) (abs_nonneg _)
      _ = fourierL1Level g k * (p ^ k * (δ : ℝ)) := by rw [← Finset.sum_mul]; rfl
      _ ≤ M * (p ^ k * (δ : ℝ)) := mul_le_mul_of_nonneg_right hM (by positivity)
      _ = M * p ^ k * (δ : ℝ) := by ring
  have hL1_1 : fourierL1Level g 1 ≤ Real.sqrt (n : ℝ) := by
    have := fourierL1Level_le_sqrt_pow hg 1
    simpa [Fintype.card_fin] using this
  have h1 := hbnd_k 1 (by omega) (Real.sqrt (n : ℝ)) hL1_1
  have h2 := hbnd_k 2 (by omega) L2 hL2
  simp only [pow_one] at h1
  have h3_term : ∀ k ∈ (Finset.range (max n 2 + 1)).filter (fun k => 3 ≤ k),
      |∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k),
          fourierCoeff g S * p ^ k * distExpectR D (fourierChar S)| ≤
        (p * Real.sqrt (n : ℝ)) ^ k := by
    intro k _
    calc
      |∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k),
          fourierCoeff g S * p ^ k * distExpectR D (fourierChar S)|
          ≤ ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k),
              |fourierCoeff g S * p ^ k * distExpectR D (fourierChar S)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k),
              |fourierCoeff g S| * p ^ k := by
            refine Finset.sum_le_sum fun S _ => ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hp0 k)]
            have hchar_abs : |distExpectR D (fourierChar S)| ≤ 1 := by
              calc
                |distExpectR D (fourierChar S)| ≤ distExpectR D (fun y => |fourierChar S y|) :=
                  abs_distExpectR_le D _
                _ = distExpectR D (fun _ => 1) := by
                  congr 1; funext y; exact abs_fourierChar S y
                _ = 1 := distExpectR_const D 1
            have hle : |fourierCoeff g S| * p ^ k * |distExpectR D (fourierChar S)| ≤
                |fourierCoeff g S| * p ^ k * 1 :=
              mul_le_mul_of_nonneg_left hchar_abs
                (mul_nonneg (abs_nonneg _) (pow_nonneg hp0 k))
            simpa only [mul_one] using hle
      _ = fourierL1Level g k * p ^ k := by rw [← Finset.sum_mul]; rfl
      _ ≤ (Real.sqrt (n : ℝ)) ^ k * p ^ k := by
            have := fourierL1Level_le_sqrt_pow hg k
            simp only [Fintype.card_fin] at this
            exact mul_le_mul_of_nonneg_right this (pow_nonneg hp0 k)
      _ = (p * Real.sqrt (n : ℝ)) ^ k := by rw [mul_pow]; ring
  have h3 :
      |∑ k ∈ (Finset.range (max n 2 + 1)).filter (fun k => 3 ≤ k),
          ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k),
            fourierCoeff g S * p ^ k * distExpectR D (fourierChar S)| ≤
        2 * (p * Real.sqrt (n : ℝ)) ^ 3 := by
    calc
      |∑ k ∈ (Finset.range (max n 2 + 1)).filter (fun k => 3 ≤ k),
          ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k),
            fourierCoeff g S * p ^ k * distExpectR D (fourierChar S)|
          ≤ ∑ k ∈ (Finset.range (max n 2 + 1)).filter (fun k => 3 ≤ k),
              |∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k),
                fourierCoeff g S * p ^ k * distExpectR D (fourierChar S)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ (Finset.range (max n 2 + 1)).filter (fun k => 3 ≤ k),
              (p * Real.sqrt (n : ℝ)) ^ k := Finset.sum_le_sum h3_term
      _ ≤ 2 * (p * Real.sqrt (n : ℝ)) ^ 3 :=
            geom_sum_ge_three_le (mul_nonneg hp0 (Real.sqrt_nonneg _)) hpu (max n 2)
  have hsum_tri : ∀ a b c : ℝ, |a + (b + c)| ≤ |a| + |b| + |c| := fun a b c =>
    (abs_add_le a (b + c)).trans (by linarith [abs_add_le b c])
  refine (hsum_tri _ _ _).trans ?_
  have h1' : |∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = 1),
      fourierCoeff g S * p ^ 1 * distExpectR D (fourierChar S)| ≤
      Real.sqrt (n : ℝ) * p * (δ : ℝ) := by
    simpa only [pow_one] using h1
  linarith [h1', h2, h3]

/-- Slow-walk parameter `tSlow = 256 * (n + 1)^3 * invEps * (clog₂(4 n invEps + 2) + 2) + 2`
guaranteeing unconditional Raz–Tal small-step polarization from `L_{1, 2}(f|_ρ) ≤ b`. -/
def slowWalkTSlow (n invEps : Nat) : Nat :=
  256 * (n + 1) ^ 3 * invEps * (Nat.clog 2 (4 * n * invEps + 2) + 2) + 2

/-- Number of polarizing steps for the unconditional small-step walk. -/
def slowWalkSteps (n invEps : Nat) : Nat :=
  chhlSteps n (slowWalkTSlow n invEps) invEps

/-- AGHP bit-precision parameter for the unconditional small-step walk. -/
def slowWalkStepD (n bNat invEps : Nat) : Nat :=
  Nat.clog 2 (16 * slowWalkSteps n invEps * (n + 1) * (n + bNat + 1) * invEps +
    512 * n * (slowWalkTSlow n invEps) ^ 2 + 2) + 10

/-- Unconditional small-step polarizing PRG using `L_{1, 2}` alone at step `1 / (2 * tSlow)`. -/
noncomputable def slowLevel2PRG (n bNat invEps : Nat)
    (seed : Fin (slowWalkSteps n invEps * (2 * slowWalkStepD n bNat invEps)) → Bool) :
    Fin n → Bool :=
  let T := slowWalkSteps n invEps
  let d := slowWalkStepD n bNat invEps
  have hd : 0 < d := by dsimp only [d, slowWalkStepD]; omega
  let p : ℝ := 1 / (2 * (slowWalkTSlow n invEps : ℝ))
  let ys : Fin T → Fin n → Bool := fun r => aghpBitGen d n hd (chhlSplitSeed T d seed r)
  polarWalkRound p T ys

private theorem slowWalk_cube_alg {n tS T K invEps : Nat}
    (htS : 1 ≤ tS) (heps : 1 ≤ invEps)
    (hT : T = 256 * tS ^ 2 * K) (htS_ge : 256 * K * (n + 1) ^ 3 * invEps ≤ tS) :
    let p : ℝ := 1 / (2 * (tS : ℝ))
    (T : ℝ) * (2 * (p * Real.sqrt (n : ℝ)) ^ 3) ≤ 1 / (4 * (invEps : ℝ)) := by
  intro p
  have htS_pos : (0 : ℝ) < (tS : ℝ) := by exact_mod_cast htS
  have heps_pos : (0 : ℝ) < (invEps : ℝ) := by exact_mod_cast heps
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n + 1 : ℝ) := by
    have hsq : Real.sqrt (n : ℝ) ^ 2 ≤ ((n + 1 : ℝ)) ^ 2 := by
      rw [Real.sq_sqrt hn_nn]; nlinarith
    nlinarith [Real.sqrt_nonneg (n : ℝ), show (0 : ℝ) ≤ (n + 1 : ℝ) by positivity]
  have hsqrt3 : Real.sqrt (n : ℝ) ^ 3 ≤ ((n + 1 : ℝ)) ^ 3 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 3
  have hp0 : 0 ≤ p := by positivity
  have hT_eq : (T : ℝ) * (2 * (p * (n + 1 : ℝ)) ^ 3) =
      64 * (K : ℝ) * (n + 1 : ℝ) ^ 3 / (tS : ℝ) := by
    have hT_r : (T : ℝ) = 256 * (tS : ℝ) ^ 2 * (K : ℝ) := by exact_mod_cast hT
    rw [hT_r]
    dsimp only [p]
    field_simp [htS_pos.ne']
    ring
  have htS_ge_r : 256 * (K : ℝ) * (n + 1 : ℝ) ^ 3 * (invEps : ℝ) ≤ (tS : ℝ) := by
    exact_mod_cast htS_ge
  calc
    (T : ℝ) * (2 * (p * Real.sqrt (n : ℝ)) ^ 3)
        = (T : ℝ) * (2 * (p ^ 3 * Real.sqrt (n : ℝ) ^ 3)) := by ring
    _ ≤ (T : ℝ) * (2 * (p ^ 3 * (n + 1 : ℝ) ^ 3)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
            (Nat.cast_nonneg _)
          exact mul_le_mul_of_nonneg_left hsqrt3 (pow_nonneg hp0 3)
    _ = (T : ℝ) * (2 * (p * (n + 1 : ℝ)) ^ 3) := by ring
    _ = 64 * (K : ℝ) * (n + 1 : ℝ) ^ 3 / (tS : ℝ) := hT_eq
    _ ≤ 1 / (4 * (invEps : ℝ)) := by
          rw [div_le_div_iff₀ htS_pos (by positivity)]
          linarith

private theorem slowWalk_bias_alg {n bNat tS T d invEps : Nat}
    (htS : 1 ≤ tS) (heps : 1 ≤ invEps)
    (hd_ge : 16 * T * (n + 1) * (n + bNat + 1) * invEps ≤ 2 ^ d) :
    let p : ℝ := 1 / (2 * (tS : ℝ))
    let δ : ℝ := (n : ℝ) / (2 : ℝ) ^ d
    (T : ℝ) * ((Real.sqrt (n : ℝ) * p + (bNat : ℝ) * p ^ 2) * δ) ≤
      1 / (4 * (invEps : ℝ)) := by
  intro p δ
  have hp0 : 0 ≤ p := by positivity
  have hp_le1 : p ≤ 1 := by
    dsimp only [p]
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ (tS : ℝ) := by exact_mod_cast htS
    linarith
  have hp2_le1 : p ^ 2 ≤ 1 := by nlinarith
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn_sq : Real.sqrt (n : ℝ) ≤ (n + 1 : ℝ) := by
    have hsq : Real.sqrt (n : ℝ) ^ 2 ≤ ((n + 1 : ℝ)) ^ 2 := by
      rw [Real.sq_sqrt hn_nn]; nlinarith
    nlinarith [Real.sqrt_nonneg (n : ℝ), show (0 : ℝ) ≤ (n + 1 : ℝ) by positivity]
  have hreal : (16 : ℝ) * (T : ℝ) * (n + 1 : ℝ) * ((n : ℝ) + (bNat : ℝ) + 1) * (invEps : ℝ) ≤
      (2 : ℝ) ^ d := by
    exact_mod_cast hd_ge
  have heps_pos : (0 : ℝ) < (invEps : ℝ) := by exact_mod_cast heps
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have hnum : (Real.sqrt (n : ℝ) * p + (bNat : ℝ) * p ^ 2) * (n : ℝ) ≤
      ((n : ℝ) + (bNat : ℝ) + 1) * (n + 1 : ℝ) := by
    have h1 : Real.sqrt (n : ℝ) * p ≤ (n + 1 : ℝ) :=
      (mul_le_mul hn_sq hp_le1 hp0 (by positivity)).trans_eq (mul_one _)
    have h2 : (bNat : ℝ) * p ^ 2 ≤ (bNat : ℝ) :=
      (mul_le_mul_of_nonneg_left hp2_le1 (Nat.cast_nonneg bNat)).trans_eq (mul_one _)
    have hb_le : Real.sqrt (n : ℝ) * p + (bNat : ℝ) * p ^ 2 ≤ (n : ℝ) + (bNat : ℝ) + 1 := by
      linarith
    have hnn_lhs : 0 ≤ Real.sqrt (n : ℝ) * p + (bNat : ℝ) * p ^ 2 := by positivity
    exact mul_le_mul hb_le (by linarith) hn_nn (by positivity)
  calc
    (T : ℝ) * ((Real.sqrt (n : ℝ) * p + (bNat : ℝ) * p ^ 2) * ((n : ℝ) / (2 : ℝ) ^ d))
        ≤ (T : ℝ) * (((n : ℝ) + (bNat : ℝ) + 1) * (n + 1 : ℝ) / (2 : ℝ) ^ d) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right hnum h2d_pos.le
    _ = ((T : ℝ) * (n + 1 : ℝ) * ((n : ℝ) + (bNat : ℝ) + 1)) / (2 : ℝ) ^ d := by ring
    _ ≤ 1 / (4 * (invEps : ℝ)) := by
          rw [div_le_div_iff₀ h2d_pos (by positivity)]
          linarith

private theorem slowWalk_pot_alg {n tS T K invEps : Nat}
    (htS : 1 ≤ tS) (heps : 1 ≤ invEps)
    (hT : T = 256 * tS ^ 2 * K) (hlogK : 4 * n * invEps ≤ 2 ^ K) :
    let p : ℝ := 1 / (2 * (tS : ℝ))
    (n : ℝ) * (1 - p ^ 2 / 64) ^ T ≤ 1 / (2 * (invEps : ℝ)) := by
  intro p
  have htS_pos : (0 : ℝ) < (tS : ℝ) := by exact_mod_cast htS
  have heps_pos : (0 : ℝ) < (invEps : ℝ) := by exact_mod_cast heps
  have hp_le1 : p ≤ 1 / 2 := by
    dsimp only [p]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (1 : ℝ) ≤ (tS : ℝ) := by exact_mod_cast htS
    linarith
  have hp0 : 0 ≤ p := by positivity
  have hbase_nn : 0 ≤ 1 - p ^ 2 / 64 := by
    have : p ^ 2 ≤ 1 / 4 := by nlinarith
    linarith
  have hpow_exp : (1 - p ^ 2 / 64) ^ T ≤ Real.exp (-(p ^ 2 / 64 * (T : ℝ))) := by
    calc
      (1 - p ^ 2 / 64) ^ T
          ≤ (Real.exp (-(p ^ 2 / 64))) ^ T := by
            refine pow_le_pow_left₀ hbase_nn ?_ _
            have := Real.add_one_le_exp (-(p ^ 2 / 64))
            linarith
      _ = Real.exp (-(p ^ 2 / 64 * (T : ℝ))) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
  have hprod_eq : p ^ 2 / 64 * (T : ℝ) = (K : ℝ) := by
    have hT_r : (T : ℝ) = 256 * (tS : ℝ) ^ 2 * (K : ℝ) := by exact_mod_cast hT
    rw [hT_r]; dsimp only [p]
    have htsq : (tS : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 htS_pos.ne'
    field_simp [htsq]; ring
  rw [hprod_eq, Real.exp_neg] at hpow_exp
  have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have h2K_le_eK : (2 : ℝ) ^ K ≤ Real.exp (K : ℝ) := by
    calc
      (2 : ℝ) ^ K ≤ (Real.exp 1) ^ K := pow_le_pow_left₀ (by norm_num) h2_le_e K
      _ = Real.exp (K : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
  have hinv_le : (Real.exp (K : ℝ))⁻¹ ≤ ((2 : ℝ) ^ K)⁻¹ :=
    inv_anti₀ (by positivity) h2K_le_eK
  have hlogK_r : (4 : ℝ) * (n : ℝ) * (invEps : ℝ) ≤ (2 : ℝ) ^ K := by exact_mod_cast hlogK
  have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
  calc
    (n : ℝ) * (1 - p ^ 2 / 64) ^ T ≤ (n : ℝ) * ((2 : ℝ) ^ K)⁻¹ :=
          mul_le_mul_of_nonneg_left (le_trans hpow_exp hinv_le) (Nat.cast_nonneg n)
    _ = (n : ℝ) / (2 : ℝ) ^ K := by rw [div_eq_mul_inv]
    _ ≤ 1 / (2 * (invEps : ℝ)) := by
          rw [div_le_div_iff₀ h2K_pos (by positivity)]
          nlinarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]

/-- **Unconditional Small-Step Level-2 Polarizing-Walk PRG (`raztal_small_step_polarizing_walk_unconditional`):**
Without any assumption beyond `∀ ρ, L_{1, 2}(f|_ρ) ≤ bNat` and `|f| ≤ 1`, `slowLevel2PRG`
`(1 / invEps)`-fools `f` unconditionally. -/
theorem raztal_small_step_polarizing_walk_unconditional {n bNat invEps : Nat}
    (_hb : 1 ≤ bNat) (heps : 1 ≤ invEps)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ z, |f z| ≤ 1)
    (hL2 : ∀ ρ : Fin n → Option Bool, fourierL1Level (restrictFn f ρ) 2 ≤ (bNat : ℝ)) :
    |distExpectR (unifDist (Fin (slowWalkSteps n invEps * (2 * slowWalkStepD n bNat invEps)) → Bool))
          (fun seed => f (slowLevel2PRG n bNat invEps seed)) -
        uniformExpect f| ≤ (1 : ℝ) / (invEps : ℝ) := by
  let tS := slowWalkTSlow n invEps
  let T := slowWalkSteps n invEps
  let d := slowWalkStepD n bNat invEps
  have htS : 1 ≤ tS := by dsimp only [tS, slowWalkTSlow]; omega
  have hd : 0 < d := by dsimp only [d, slowWalkStepD]; omega
  let p : ℝ := 1 / (2 * (tS : ℝ))
  let D : RatDist (Fin n → Bool) := mapDist (aghpBitGen d n hd) (unifDist (Fin (2 * d) → Bool))
  let δ : ℚ := (n : ℚ) / (2 : ℚ) ^ d
  have hD : IsEpsBiased D δ := aghpBitGen_isEpsBiased d n hd
  have hδ0 : 0 ≤ δ := by unfold δ; positivity
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 / 2 := by
    dsimp only [p]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (1 : ℝ) ≤ (tS : ℝ) := by exact_mod_cast htS
    linarith
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn_sq : Real.sqrt (n : ℝ) ≤ (n + 1 : ℝ) := by
    have hsq : Real.sqrt (n : ℝ) ^ 2 ≤ ((n + 1 : ℝ)) ^ 2 := by
      rw [Real.sq_sqrt hn_nn]; nlinarith
    nlinarith [Real.sqrt_nonneg (n : ℝ), show (0 : ℝ) ≤ (n + 1 : ℝ) by positivity]
  have hp_sqrt : p * Real.sqrt (n : ℝ) ≤ 1 / 2 := by
    have hle : (n + 1 : ℝ) ≤ (tS : ℝ) := by
      have hpow3 : n + 1 ≤ (n + 1) ^ 3 := Nat.le_self_pow (by decide : 3 ≠ 0) (n + 1)
      have hclog : 1 ≤ Nat.clog 2 (4 * n * invEps + 2) + 2 := by omega
      have hmul1 : (n + 1) * 1 * 1 ≤ (n + 1) ^ 3 * invEps * (Nat.clog 2 (4 * n * invEps + 2) + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul hpow3 heps) hclog
      have hmul2 : n + 1 ≤ 256 * ((n + 1) ^ 3 * invEps * (Nat.clog 2 (4 * n * invEps + 2) + 2)) :=
        (show n + 1 ≤ (n + 1) ^ 3 * invEps * (Nat.clog 2 (4 * n * invEps + 2) + 2) by
          simpa using hmul1).trans (Nat.le_mul_of_pos_left _ (by decide))
      have hnat : n + 1 ≤ tS := by
        dsimp only [tS, slowWalkTSlow]
        have heq : 256 * (n + 1) ^ 3 * invEps * (Nat.clog 2 (4 * n * invEps + 2) + 2) =
            256 * ((n + 1) ^ 3 * invEps * (Nat.clog 2 (4 * n * invEps + 2) + 2)) := by ring
        omega
      exact_mod_cast hnat
    have hprod : p * (n + 1 : ℝ) ≤ 1 / 2 := by
      dsimp only [p]
      rw [mul_comm, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact (mul_le_mul_of_nonneg_left hn_sq hp0).trans hprod
  let ε₁ : ℝ := (Real.sqrt (n : ℝ) * p + (bNat : ℝ) * p ^ 2) * (δ : ℝ) +
      2 * (p * Real.sqrt (n : ℝ)) ^ 3
  have hstep_err : ∀ x : Fin n → ℝ, (∀ i, |x i| ≤ 1) →
      |distExpectR D (fun y => multilinearExt f (fun i => polarStepCoord p (x i) (boolSign (y i)))) -
          multilinearExt f x| ≤ ε₁ := by
    intro x hx
    have h1 : ∀ y : Fin n → Bool,
        multilinearExt f (fun i => polarStepCoord p (x i) (boolSign (y i))) =
          ∑ ρ : Fin n → Option Bool,
            polarRestrictPMF x ρ * multilinearExt (restrictFn f ρ) (fun i => p * boolSign (y i)) :=
      fun y => multilinearExt_polar_shift f x (fun i => boolSign (y i)) p
    simp_rw [h1]
    have hswap :
        distExpectR D (fun y : Fin n → Bool =>
          ∑ ρ : Fin n → Option Bool,
            polarRestrictPMF x ρ *
              multilinearExt (restrictFn f ρ) (fun i => p * boolSign (y i))) =
        ∑ ρ : Fin n → Option Bool,
          polarRestrictPMF x ρ *
            distExpectR D (fun y => multilinearExt (restrictFn f ρ) (fun i => p * boolSign (y i))) := by
      unfold distExpectR
      have hmul : ∀ y : Fin n → Bool,
          (D.p y : ℝ) * ∑ ρ : Fin n → Option Bool,
            polarRestrictPMF x ρ * multilinearExt (restrictFn f ρ) (fun i => p * boolSign (y i)) =
            ∑ ρ : Fin n → Option Bool,
              polarRestrictPMF x ρ *
                ((D.p y : ℝ) * multilinearExt (restrictFn f ρ) (fun i => p * boolSign (y i))) := by
        intro y; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ρ _ => by ring
      simp_rw [hmul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [← Finset.mul_sum]
    rw [hswap, multilinearExt_eq_polar_restrict_expect f x, ← Finset.sum_sub_distrib]
    have hsub_term : ∀ ρ : Fin n → Option Bool,
        polarRestrictPMF x ρ *
            distExpectR D (fun y => multilinearExt (restrictFn f ρ) (fun i => p * boolSign (y i))) -
          polarRestrictPMF x ρ * uniformExpect (restrictFn f ρ) =
        polarRestrictPMF x ρ *
          (distExpectR D (fun y => multilinearExt (restrictFn f ρ) (fun i => p * boolSign (y i))) -
            uniformExpect (restrictFn f ρ)) := fun _ => by ring
    simp_rw [hsub_term]
    calc
      |∑ ρ : Fin n → Option Bool, polarRestrictPMF x ρ *
          (distExpectR D (fun y => multilinearExt (restrictFn f ρ) (fun i => p * boolSign (y i))) -
            uniformExpect (restrictFn f ρ))|
          ≤ ∑ ρ : Fin n → Option Bool, |polarRestrictPMF x ρ *
              (distExpectR D (fun y =>
                  multilinearExt (restrictFn f ρ) (fun i => p * boolSign (y i))) -
                uniformExpect (restrictFn f ρ))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ ρ : Fin n → Option Bool, polarRestrictPMF x ρ * ε₁ := by
            refine Finset.sum_le_sum fun ρ _ => ?_
            rw [abs_mul, abs_of_nonneg (polarRestrictPMF_nonneg hx ρ)]
            exact mul_le_mul_of_nonneg_left
              (restricted_level2_epsBiased_bound hD hδ0 (fun z => hf _) (hL2 ρ) hp0 hp_sqrt)
              (polarRestrictPMF_nonneg hx ρ)
      _ = (∑ ρ : Fin n → Option Bool, polarRestrictPMF x ρ) * ε₁ := by rw [← Finset.sum_mul]
      _ = ε₁ := by rw [polarRestrictPMF_sum_eq_one, one_mul]
  have htel : ∀ M : Nat,
      |distExpectR (iterDist D M) (fun ys => multilinearExt f (polarWalk p M ys)) -
          uniformExpect f| ≤ (M : ℝ) * ε₁ := by
    intro M
    induction M with
    | zero =>
        have hzero : (fun ys : Fin 0 → (Fin n → Bool) => multilinearExt f (polarWalk p 0 ys)) =
            fun _ => uniformExpect f := by
          funext ys; change multilinearExt f (fun _ => 0) = uniformExpect f; exact multilinearExt_zero f
        rw [hzero, distExpectR_const, sub_self, abs_zero]
        have hε1 : 0 ≤ ε₁ := by dsimp only [ε₁]; positivity
        simp
    | succ M ih =>
        rw [distExpectR_iterDist_succ]
        have hrew : ∀ (ys : Fin M → (Fin n → Bool)) (y : Fin n → Bool),
            multilinearExt f (polarWalk p (M + 1) (Fin.snoc ys y)) =
              multilinearExt f (fun i => polarStepCoord p (polarWalk p M ys i) (boolSign (y i))) := by
          intro ys y
          congr 1; funext i
          have hcast : (fun t : Fin M =>
              Fin.snoc (α := fun _ => Fin n → Bool) ys y t.castSucc) = ys := by
            funext t; simp [Fin.snoc_castSucc]
          dsimp only [polarWalk]
          rw [hcast, Fin.snoc_last]
        have hrew' : (fun (ys : Fin M → Fin n → Bool) => distExpectR D (fun y =>
            multilinearExt f (polarWalk p (M + 1) (Fin.snoc ys y)))) =
            (fun ys => distExpectR D (fun y =>
              multilinearExt f (fun i => polarStepCoord p (polarWalk p M ys i) (boolSign (y i))))) := by
          funext ys; congr 1; funext y; exact hrew ys y
        rw [hrew']
        have hstep :
            |distExpectR (iterDist D M) (fun ys => distExpectR D (fun y => multilinearExt f
                (fun i => polarStepCoord p (polarWalk p M ys i) (boolSign (y i))))) -
              distExpectR (iterDist D M) (fun ys => multilinearExt f (polarWalk p M ys))| ≤ ε₁ := by
          rw [← distExpectR_sub]
          calc
            |distExpectR (iterDist D M) (fun ys =>
                distExpectR D (fun y => multilinearExt f
                  (fun i => polarStepCoord p (polarWalk p M ys i) (boolSign (y i)))) -
                multilinearExt f (polarWalk p M ys))|
                ≤ distExpectR (iterDist D M) (fun ys => |distExpectR D (fun y => multilinearExt f
                    (fun i => polarStepCoord p (polarWalk p M ys i) (boolSign (y i)))) -
                    multilinearExt f (polarWalk p M ys)|) := abs_distExpectR_le _ _
            _ ≤ distExpectR (iterDist D M) (fun _ => ε₁) :=
                  distExpectR_mono _ fun ys =>
                    hstep_err (polarWalk p M ys) (polarWalk_abs_le_one hp0 (by linarith) M ys)
            _ = ε₁ := distExpectR_const _ _
        have htri := abs_add_le
          (distExpectR (iterDist D M) (fun ys => distExpectR D (fun y => multilinearExt f
            (fun i => polarStepCoord p (polarWalk p M ys i) (boolSign (y i))))) -
            distExpectR (iterDist D M) (fun ys => multilinearExt f (polarWalk p M ys)))
          (distExpectR (iterDist D M) (fun ys => multilinearExt f (polarWalk p M ys)) -
            uniformExpect f)
        have hsum_eq :
            (distExpectR (iterDist D M) (fun ys => distExpectR D (fun y => multilinearExt f
              (fun i => polarStepCoord p (polarWalk p M ys i) (boolSign (y i))))) -
              distExpectR (iterDist D M) (fun ys => multilinearExt f (polarWalk p M ys))) +
            (distExpectR (iterDist D M) (fun ys => multilinearExt f (polarWalk p M ys)) -
              uniformExpect f) =
            distExpectR (iterDist D M) (fun ys => distExpectR D (fun y => multilinearExt f
              (fun i => polarStepCoord p (polarWalk p M ys i) (boolSign (y i))))) -
              uniformExpect f := by ring
        rw [hsum_eq] at htri
        calc
          |distExpectR (iterDist D M) (fun ys => distExpectR D (fun y => multilinearExt f
              (fun i => polarStepCoord p (polarWalk p M ys i) (boolSign (y i))))) -
              uniformExpect f|
              ≤ ε₁ + (M : ℝ) * ε₁ := le_trans htri (add_le_add hstep ih)
          _ = ((M + 1 : Nat) : ℝ) * ε₁ := by push_cast; ring
  have hd_ge : 512 * n * tS ^ 2 ≤ 2 ^ d := by
    have hlog := Nat.le_pow_clog (by decide : 1 < 2)
      (16 * T * (n + 1) * (n + bNat + 1) * invEps + 512 * n * tS ^ 2 + 2)
    have hd_sub : Nat.clog 2
        (16 * T * (n + 1) * (n + bNat + 1) * invEps + 512 * n * tS ^ 2 + 2) ≤ d := by
      dsimp only [d, slowWalkStepD, T, tS]; exact Nat.le_add_right _ 10
    exact le_trans (by omega) (le_trans hlog (Nat.pow_le_pow_right (by decide : 0 < 2) hd_sub))
  have hd_ge_bias : 16 * T * (n + 1) * (n + bNat + 1) * invEps ≤ 2 ^ d := by
    have hlog := Nat.le_pow_clog (by decide : 1 < 2)
      (16 * T * (n + 1) * (n + bNat + 1) * invEps + 512 * n * tS ^ 2 + 2)
    have hd_sub : Nat.clog 2
        (16 * T * (n + 1) * (n + bNat + 1) * invEps + 512 * n * tS ^ 2 + 2) ≤ d := by
      dsimp only [d, slowWalkStepD, T, tS]; exact Nat.le_add_right _ 10
    exact le_trans (by omega) (le_trans hlog (Nat.pow_le_pow_right (by decide : 0 < 2) hd_sub))
  have hδ_small : (δ : ℝ) ≤ p ^ 2 / 128 := by
    have hr : (512 : ℝ) * (n : ℝ) * (tS : ℝ) ^ 2 ≤ (2 : ℝ) ^ d := by exact_mod_cast hd_ge
    have hδ_cast : (δ : ℝ) = (n : ℝ) / (2 : ℝ) ^ d := by unfold δ; push_cast; rfl
    rw [hδ_cast]
    have hp2 : p ^ 2 / 128 = 1 / (512 * (tS : ℝ) ^ 2) := by dsimp only [p]; ring
    rw [hp2, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hwalk_dist :
      distExpectR (unifDist (Fin (T * (2 * d)) → Bool)) (fun seed => f (slowLevel2PRG n bNat invEps seed)) =
        distExpectR (iterDist D T) (fun ys => f (polarWalkRound p T ys)) := by
    have h1 : (fun seed : Fin (T * (2 * d)) → Bool => f (slowLevel2PRG n bNat invEps seed)) =
        (fun seed => f (polarWalkRound p T (fun r => aghpBitGen d n hd (chhlSplitSeed T d seed r)))) := by
      funext seed; rfl
    rw [h1]
    have h2 : distExpectR (unifDist (Fin (T * (2 * d)) → Bool))
          (fun seed => f (polarWalkRound p T (fun r => aghpBitGen d n hd (chhlSplitSeed T d seed r)))) =
        distExpectR (mapDist (fun ys => fun r => aghpBitGen d n hd (ys r))
          (mapDist (chhlSplitSeed T d) (unifDist (Fin (T * (2 * d)) → Bool))))
          (fun ys => f (polarWalkRound p T ys)) := by
      rw [distExpectR_mapDist, distExpectR_mapDist]
    rw [h2, mapDist_chhlSplitSeed_unif, mapDist_iterDist_comp]
  rw [hwalk_dist]
  have hround := polarWalkRound_expect_sub_le hD hδ0 hp0 hp1 hδ_small hf T
  rw [abs_sub_comm (distExpectR (iterDist D T) (fun ys => multilinearExt f (polarWalk p T ys))) _]
    at hround
  let K : Nat := Nat.clog 2 (4 * n * invEps + 2) + 2
  have hT_eq : T = 256 * tS ^ 2 * K := rfl
  have htS_ge_cube : 256 * K * (n + 1) ^ 3 * invEps ≤ tS := by
    dsimp only [tS, slowWalkTSlow, K]
    have hmul : 256 * (Nat.clog 2 (4 * n * invEps + 2) + 2) * (n + 1) ^ 3 * invEps =
        256 * (n + 1) ^ 3 * invEps * (Nat.clog 2 (4 * n * invEps + 2) + 2) := by ring
    omega
  have hlogK : 4 * n * invEps ≤ 2 ^ K := by
    have h1 := Nat.le_pow_clog (by decide : 1 < 2) (4 * n * invEps + 2)
    have h2 : Nat.clog 2 (4 * n * invEps + 2) ≤ K := by dsimp only [K]; omega
    exact le_trans (by omega) (Nat.pow_le_pow_right (by decide : 0 < 2) h2)
  have hbias := slowWalk_bias_alg htS heps hd_ge_bias
  have hcube := slowWalk_cube_alg htS heps hT_eq htS_ge_cube
  have hpot := slowWalk_pot_alg htS heps hT_eq hlogK
  dsimp only at hbias hcube hpot
  have htel_T := htel T
  have htel_eps : (T : ℝ) * ε₁ ≤ 1 / (2 * (invEps : ℝ)) := by
    have hδ_eq : (δ : ℝ) = (n : ℝ) / (2 : ℝ) ^ d := by unfold δ; push_cast; rfl
    have h1' : (T : ℝ) * ((Real.sqrt (n : ℝ) * p + (bNat : ℝ) * p ^ 2) * (δ : ℝ)) ≤
        1 / (4 * (invEps : ℝ)) := by
      rw [hδ_eq]; exact hbias
    have h2' : (T : ℝ) * (2 * (p * Real.sqrt (n : ℝ)) ^ 3) ≤ 1 / (4 * (invEps : ℝ)) := hcube
    have hq_sum : 1 / (4 * (invEps : ℝ)) + 1 / (4 * (invEps : ℝ)) = 1 / (2 * (invEps : ℝ)) := by ring
    dsimp only [ε₁]
    rw [mul_add]
    exact (add_le_add h1' h2').trans_eq hq_sum
  have htri := abs_add_le
    (distExpectR (iterDist D T) (fun ys => f (polarWalkRound p T ys)) -
      distExpectR (iterDist D T) (fun ys => multilinearExt f (polarWalk p T ys)))
    (distExpectR (iterDist D T) (fun ys => multilinearExt f (polarWalk p T ys)) -
      uniformExpect f)
  have hsum_eq :
      (distExpectR (iterDist D T) (fun ys => f (polarWalkRound p T ys)) -
        distExpectR (iterDist D T) (fun ys => multilinearExt f (polarWalk p T ys))) +
      (distExpectR (iterDist D T) (fun ys => multilinearExt f (polarWalk p T ys)) -
        uniformExpect f) =
      distExpectR (iterDist D T) (fun ys => f (polarWalkRound p T ys)) - uniformExpect f := by ring
  rw [hsum_eq] at htri
  have hsum_eps : 1 / (2 * (invEps : ℝ)) + 1 / (2 * (invEps : ℝ)) = 1 / (invEps : ℝ) := by ring
  linarith

end HessianAndSlowWalk

/-! ## Section 2: `CHLT '19` Theorem 2.2 — Unconditional Fractional-to-Boolean Lifting -/

section FractionalToBooleanLifting

/-- Single coordinate update of a fractional polarizing walk: `x ↦ x + (1 - |x|) * g`. -/
noncomputable def fracStepCoord (x g : ℝ) : ℝ :=
  x + (1 - |x|) * g

/-- `[-1, 1]`-invariance of `fracStepCoord` whenever `|x| ≤ 1` and `|g| ≤ 1`. -/
theorem fracStepCoord_abs_le_one {x g : ℝ} (hx : |x| ≤ 1) (hg : |g| ≤ 1) :
    |fracStepCoord x g| ≤ 1 := by
  unfold fracStepCoord
  have h1x : 0 ≤ 1 - |x| := by linarith
  have hmul : |(1 - |x|) * g| ≤ 1 - |x| := by
    rw [abs_mul, abs_of_nonneg h1x]
    exact mul_le_of_le_one_right h1x hg
  exact (abs_add_le x _).trans (by linarith)

/-- Iterated `T`-step fractional polarizing walk driven by `ys : Fin T → Fin n → ℝ`. -/
noncomputable def fracPolarWalk {n : Nat} :
    (T : Nat) → (Fin T → Fin n → ℝ) → Fin n → ℝ
  | 0, _, _ => 0
  | T + 1, ys, i =>
      fracStepCoord (fracPolarWalk T (fun t => ys t.castSucc) i) (ys (Fin.last T) i)

/-- `[-1, 1]^n`-invariance of `fracPolarWalk` whenever each step lies in `[-1, 1]^n`. -/
theorem fracPolarWalk_abs_le_one {n : Nat} :
    ∀ (T : Nat) (ys : Fin T → Fin n → ℝ),
      (∀ t i, |ys t i| ≤ 1) → ∀ i, |fracPolarWalk T ys i| ≤ 1
  | 0, _, _, _ => by simp [fracPolarWalk]
  | T + 1, ys, hys, i =>
      fracStepCoord_abs_le_one
        (fracPolarWalk_abs_le_one T (fun t => ys t.castSucc) (fun t => hys t.castSucc) i)
        (hys (Fin.last T) i)

/-- Pointwise quadratic radical inequality for any `|x| ≤ 1` and `|g| ≤ 1`:
`polarPot (fracStepCoord x g) ≤ (1 - (1 - u/(2-u))/2 * sgn(x) * g - g^2 / 16) * polarPot x`. -/
private theorem polarPot_fracStepCoord_le {x g : ℝ} (hx : |x| ≤ 1) (hg : |g| ≤ 1) :
    polarPot (fracStepCoord x g) ≤
      (1 - (if 0 ≤ x then 1 else -1) * ((1 - (1 - |x|) / (2 - (1 - |x|))) / 2) * g -
        g ^ 2 / 16) * polarPot x := by
  have hx2_le1 : x ^ 2 ≤ 1 := by
    have : |x| ^ 2 ≤ 1 := by nlinarith [abs_nonneg x]
    rwa [sq_abs] at this
  have h1x_nn : 0 ≤ 1 - x ^ 2 := by linarith
  have hxp_le : |fracStepCoord x g| ≤ 1 := fracStepCoord_abs_le_one hx hg
  have hxp_nn : 0 ≤ 1 - fracStepCoord x g ^ 2 := by
    have : fracStepCoord x g ^ 2 ≤ 1 := by
      have : |fracStepCoord x g| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (fracStepCoord x g)]
      rwa [sq_abs] at this
    linarith
  set u : ℝ := 1 - |x|
  have hu0 : 0 ≤ u := by dsimp only [u]; linarith
  have hu1 : u ≤ 1 := by dsimp only [u]; linarith [abs_nonneg x]
  have h2u_pos : 0 < 2 - u := by linarith
  set α : ℝ := u / (2 - u)
  have hα0 : 0 ≤ α := div_nonneg hu0 h2u_pos.le
  have hα1 : α ≤ 1 := by rw [div_le_one h2u_pos]; linarith
  have hlin_nn : ∀ sg : ℝ, |sg| ≤ 1 → 0 ≤ 1 - ((1 - α) / 2) * sg - sg ^ 2 / 16 := by
    intro sg hsg
    have hsg2 : sg ^ 2 ≤ 1 := by
      have : |sg| ^ 2 ≤ 1 := by nlinarith [abs_nonneg sg]
      rwa [sq_abs] at this
    have hhalf : |(1 - α) / 2 * sg| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_nonneg (by linarith)]
      have h1a : (1 - α) / 2 ≤ 1 / 2 := by linarith
      nlinarith [abs_nonneg sg]
    have h1a_bound : (1 - α) / 2 * sg ≤ 1 / 2 := le_trans (le_abs_self _) hhalf
    linarith
  have hquad : ∀ sg : ℝ, |sg| ≤ 1 →
      (1 - sg) * (1 + α * sg) ≤ (1 - ((1 - α) / 2) * sg - sg ^ 2 / 16) ^ 2 := by
    intro sg hsg
    have hsg2 : sg ^ 2 ≤ 1 := by
      have : |sg| ^ 2 ≤ 1 := by nlinarith [abs_nonneg sg]
      rwa [sq_abs] at this
    have hid : (1 - ((1 - α) / 2) * sg - sg ^ 2 / 16) ^ 2 - (1 - sg) * (1 + α * sg) =
        ((1 + α) ^ 2 / 4 - 1 / 8) * sg ^ 2 + ((1 - α) / 16) * sg ^ 3 + sg ^ 4 / 256 := by ring
    have hc1 : (1 / 8 : ℝ) ≤ (1 + α) ^ 2 / 4 - 1 / 8 := by nlinarith
    have hsg2_nn : 0 ≤ sg ^ 2 := sq_nonneg sg
    have h1 : sg ^ 2 / 8 ≤ ((1 + α) ^ 2 / 4 - 1 / 8) * sg ^ 2 := by nlinarith
    have h2 : -((1 - α) / 16 * sg ^ 2) ≤ (1 - α) / 16 * sg ^ 3 := by
      have hsg_ge : -1 ≤ sg := neg_le_of_abs_le hsg
      have hmul := mul_le_mul_of_nonneg_left hsg_ge
        (mul_nonneg (by linarith) (sq_nonneg sg) : 0 ≤ (1 - α) / 16 * sg ^ 2)
      linarith
    have h3 : -((1 : ℝ) / 16 * sg ^ 2) ≤ -((1 - α) / 16 * sg ^ 2) := by nlinarith
    have h4 : 0 ≤ sg ^ 4 / 256 := by positivity
    linarith
  by_cases hx0 : 0 ≤ x
  · simp only [hx0, ↓reduceIte, one_mul]
    have hxu : x = 1 - u := by dsimp only [u]; rw [abs_of_nonneg hx0]; ring
    have h1x_eq : 1 - x ^ 2 = u * (2 - u) := by rw [hxu]; ring
    have hxp_eq : 1 - fracStepCoord x g ^ 2 = u * (1 - g) * (2 - u * (1 - g)) := by
      unfold fracStepCoord
      have hu_eq : 1 - |x| = u := rfl
      rw [hu_eq, hxu]; ring
    have hmul_eq : (1 - x ^ 2) * ((1 - g) * (1 + α * g)) =
        1 - fracStepCoord x g ^ 2 := by
      rw [h1x_eq, hxp_eq]
      dsimp only [α]
      field_simp [h2u_pos.ne']
      ring
    have hsq_le : (polarPot (fracStepCoord x g)) ^ 2 ≤
        ((1 - ((1 - α) / 2) * g - g ^ 2 / 16) * polarPot x) ^ 2 := by
      rw [polarPot, polarPot, Real.sq_sqrt hxp_nn, mul_pow, Real.sq_sqrt h1x_nn, ← hmul_eq]
      exact (mul_le_mul_of_nonneg_left (hquad g hg) h1x_nn).trans_eq (mul_comm _ _)
    have hL0 : 0 ≤ polarPot (fracStepCoord x g) := polarPot_nonneg _
    have hR0 : 0 ≤ (1 - ((1 - α) / 2) * g - g ^ 2 / 16) * polarPot x :=
      mul_nonneg (hlin_nn g hg) (polarPot_nonneg x)
    have hfin : polarPot (fracStepCoord x g) ≤
        (1 - ((1 - α) / 2) * g - g ^ 2 / 16) * polarPot x := by nlinarith
    exact hfin
  · simp only [hx0, ↓reduceIte, neg_mul, one_mul]
    have hxlt : x < 0 := lt_of_not_ge hx0
    have hxu : x = -(1 - u) := by dsimp only [u]; rw [abs_of_neg hxlt]; ring
    have h1x_eq : 1 - x ^ 2 = u * (2 - u) := by rw [hxu]; ring
    have hxp_eq : 1 - fracStepCoord x g ^ 2 = u * (1 + g) * (2 - u * (1 + g)) := by
      unfold fracStepCoord
      have hu_eq : 1 - |x| = u := rfl
      rw [hu_eq, hxu]; ring
    have hmul_eq : (1 - x ^ 2) * ((1 - (-g)) * (1 + α * (-g))) =
        1 - fracStepCoord x g ^ 2 := by
      rw [h1x_eq, hxp_eq]
      dsimp only [α]
      field_simp [h2u_pos.ne']
      ring
    have hg_neg : |-g| ≤ 1 := by rwa [abs_neg]
    have hsq_le : (polarPot (fracStepCoord x g)) ^ 2 ≤
        ((1 - ((1 - α) / 2) * (-g) - (-g) ^ 2 / 16) * polarPot x) ^ 2 := by
      rw [polarPot, polarPot, Real.sq_sqrt hxp_nn, mul_pow, Real.sq_sqrt h1x_nn, ← hmul_eq]
      exact (mul_le_mul_of_nonneg_left (hquad (-g) hg_neg) h1x_nn).trans_eq (mul_comm _ _)
    have hL0 : 0 ≤ polarPot (fracStepCoord x g) := polarPot_nonneg _
    have hR0 : 0 ≤ (1 - ((1 - α) / 2) * (-g) - (-g) ^ 2 / 16) * polarPot x :=
      mul_nonneg (hlin_nn (-g) hg_neg) (polarPot_nonneg x)
    have hfin : polarPot (fracStepCoord x g) ≤
        (1 - ((1 - α) / 2) * (-g) - (-g) ^ 2 / 16) * polarPot x := by nlinarith
    have hid_eq : 1 - ((1 - α) / 2) * (-g) - (-g) ^ 2 / 16 =
        1 - -(((1 - α) / 2) * g) - g ^ 2 / 16 := by ring
    linarith

/-- **Single-Step Fractional Potential Contraction (`polarPot_frac_step_le`):**
Under any distribution `D` on `g` with `∀ a, |g a| ≤ 1`, `|𝔼_D[g]| ≤ δ_mean`, and `p ≤ 𝔼_D[g²]`,
`𝔼_D[polarPot (fracStepCoord x g)] ≤ (1 - p / 16 + δ_mean) * polarPot x`. -/
theorem polarPot_frac_step_le {α : Type} [Fintype α] {D : RatDist α} {g : α → ℝ}
    (hg : ∀ a, |g a| ≤ 1) {p δ_mean x : ℝ} (hx : |x| ≤ 1)
    (hmean : |distExpectR D g| ≤ δ_mean) (hp : p ≤ distExpectR D (fun a => g a ^ 2)) :
    distExpectR D (fun a => polarPot (fracStepCoord x (g a))) ≤
      (1 - p / 16 + δ_mean) * polarPot x := by
  let c : ℝ := (if 0 ≤ x then 1 else -1) * ((1 - (1 - |x|) / (2 - (1 - |x|))) / 2)
  have hpt : ∀ a : α, polarPot (fracStepCoord x (g a)) ≤
      (1 - c * g a - g a ^ 2 / 16) * polarPot x := fun a =>
    polarPot_fracStepCoord_le hx (hg a)
  have h1 : distExpectR D (fun a => polarPot (fracStepCoord x (g a))) ≤
      distExpectR D (fun a => (1 - c * g a - g a ^ 2 / 16) * polarPot x) :=
    distExpectR_mono D hpt
  have hexp : distExpectR D (fun a => (1 - c * g a - g a ^ 2 / 16) * polarPot x) =
      (1 - c * distExpectR D g - distExpectR D (fun a => g a ^ 2) / 16) * polarPot x := by
    have hfun : (fun a => (1 - c * g a - g a ^ 2 / 16) * polarPot x) =
        fun a => polarPot x + ((-c * polarPot x) * g a + (-polarPot x / 16) * g a ^ 2) := by
      funext a; ring
    rw [hfun, distExpectR_add, distExpectR_add, distExpectR_const,
      distExpectR_mul_const, distExpectR_mul_const]
    ring
  have hc_abs : |c| ≤ 1 / 2 := by
    dsimp only [c]
    have hu0 : 0 ≤ 1 - |x| := by linarith
    have hu1 : 1 - |x| ≤ 1 := by linarith [abs_nonneg x]
    have h2u : 0 < 2 - (1 - |x|) := by linarith
    have hα0 : 0 ≤ (1 - |x|) / (2 - (1 - |x|)) := div_nonneg hu0 h2u.le
    have hα1 : (1 - |x|) / (2 - (1 - |x|)) ≤ 1 := by rw [div_le_one h2u]; linarith
    by_cases hx0 : 0 ≤ x
    · simp only [hx0, ↓reduceIte, one_mul, abs_of_nonneg (by linarith : 0 ≤ (1 - (1 - |x|) / (2 - (1 - |x|))) / 2)]
      linarith
    · simp only [hx0, ↓reduceIte, neg_mul, one_mul, abs_neg,
        abs_of_nonneg (by linarith : 0 ≤ (1 - (1 - |x|) / (2 - (1 - |x|))) / 2)]
      linarith
  have hmean_term : -(c * distExpectR D g) ≤ δ_mean := by
    have h1' : -(c * distExpectR D g) ≤ |c * distExpectR D g| := neg_le_abs _
    have h2' : |c * distExpectR D g| = |c| * |distExpectR D g| := abs_mul c _
    have h3' : |c| * |distExpectR D g| ≤ (1 / 2) * δ_mean :=
      mul_le_mul hc_abs hmean (abs_nonneg _) (by norm_num)
    have hδ0 : 0 ≤ δ_mean := le_trans (abs_nonneg _) hmean
    linarith
  have hcoeff : 1 - c * distExpectR D g - distExpectR D (fun a => g a ^ 2) / 16 ≤
      1 - p / 16 + δ_mean := by linarith
  exact h1.trans (hexp ▸ mul_le_mul_of_nonneg_right hcoeff (polarPot_nonneg x))

/-- Multi-step fractional polarization decay across `T` independent draws from `D`. -/
theorem fracPolarWalk_polarization_decay {n : Nat} {α : Type} [Fintype α] [DecidableEq α]
    {D : RatDist α} {G : α → Fin n → ℝ} (hG : ∀ a i, |G a i| ≤ 1)
    {p δ_mean : ℝ} (hmean : ∀ i, |distExpectR D (fun a => G a i)| ≤ δ_mean)
    (hp : ∀ i, p ≤ distExpectR D (fun a => G a i ^ 2))
    (hc0 : 0 ≤ 1 - p / 16 + δ_mean) :
    ∀ (T : Nat) (i : Fin n),
      distExpectR (iterDist D T) (fun ys => polarPot (fracPolarWalk T (fun t => G (ys t)) i)) ≤
        (1 - p / 16 + δ_mean) ^ T
  | 0, i => by
      have hz : (fun ys : Fin 0 → α => polarPot (fracPolarWalk 0 (fun t => G (ys t)) i)) =
          fun _ => 1 := by
        funext _; simp [fracPolarWalk, polarPot]
      rw [hz, distExpectR_const, pow_zero]
  | T + 1, i => by
      have ih := fracPolarWalk_polarization_decay hG hmean hp hc0 T i
      rw [distExpectR_iterDist_succ]
      have hrew : ∀ (ys : Fin T → α) (a : α),
          polarPot (fracPolarWalk (T + 1) (fun t => G (Fin.snoc (α := fun _ => α) ys a t)) i) =
            polarPot (fracStepCoord (fracPolarWalk T (fun t => G (ys t)) i) (G a i)) := by
        intro ys a
        dsimp only [fracPolarWalk]
        have hfn : (fun t : Fin T => G (Fin.snoc (α := fun _ => α) ys a t.castSucc)) =
            fun t => G (ys t) := by
          funext t; simp [Fin.snoc_castSucc]
        rw [hfn, Fin.snoc_last]
      have hrew' : (fun ys : Fin T → α => distExpectR D (fun a =>
          polarPot (fracPolarWalk (T + 1) (fun t => G (Fin.snoc (α := fun _ => α) ys a t)) i))) =
          (fun ys => distExpectR D (fun a =>
            polarPot (fracStepCoord (fracPolarWalk T (fun t => G (ys t)) i) (G a i)))) := by
        funext ys; congr 1; funext a; exact hrew ys a
      rw [hrew']
      have hstep : distExpectR (iterDist D T) (fun ys => distExpectR D (fun a =>
          polarPot (fracStepCoord (fracPolarWalk T (fun t => G (ys t)) i) (G a i)))) ≤
          distExpectR (iterDist D T) (fun ys =>
            (1 - p / 16 + δ_mean) * polarPot (fracPolarWalk T (fun t => G (ys t)) i)) := by
        refine distExpectR_mono (iterDist D T) fun ys => ?_
        have hx := fracPolarWalk_abs_le_one T (fun t => G (ys t)) (fun t => hG (ys t)) i
        exact polarPot_frac_step_le (fun a => hG a i) hx (hmean i) (hp i)
      refine hstep.trans ?_
      rw [distExpectR_mul_const]
      calc
        (1 - p / 16 + δ_mean) * distExpectR (iterDist D T)
            (fun ys => polarPot (fracPolarWalk T (fun t => G (ys t)) i))
            ≤ (1 - p / 16 + δ_mean) * (1 - p / 16 + δ_mean) ^ T :=
              mul_le_mul_of_nonneg_left ih hc0
        _ = (1 - p / 16 + δ_mean) ^ (T + 1) := (pow_succ' _ T).symm

/-- Explicit deterministic rounding of `fracPolarWalk` (`x < 0 ↦ true`, `x ≥ 0 ↦ false`). -/
noncomputable def fracPolarWalkRound {n : Nat} (T : Nat) (ys : Fin T → Fin n → ℝ) : Fin n → Bool :=
  fun i => decide (fracPolarWalk T ys i < 0)

/-- Multi-step error telescoping for `multilinearExt f (fracPolarWalk T (fun t => G (ys t)))`. -/
theorem fracPolarWalk_expect_telescoping {n : Nat} {α : Type} [Fintype α] [DecidableEq α]
    {D : RatDist α} {G : α → Fin n → ℝ} (hG : ∀ a i, |G a i| ≤ 1)
    {f : (Fin n → Bool) → ℝ} {ε_step : ℝ} (hε : 0 ≤ ε_step)
    (hfool : ∀ ρ : Fin n → Option Bool,
      |distExpectR D (fun a => multilinearExt (restrictFn f ρ) (G a)) -
          uniformExpect (restrictFn f ρ)| ≤ ε_step) :
    ∀ T : Nat,
      |distExpectR (iterDist D T) (fun ys => multilinearExt f (fracPolarWalk T (fun t => G (ys t)))) -
          uniformExpect f| ≤ (T : ℝ) * ε_step
  | 0 => by
      change |distExpectR (iterDist D 0) (fun _ => multilinearExt f (fun _ => 0)) - uniformExpect f| ≤ _
      rw [multilinearExt_zero, distExpectR_const, sub_self, abs_zero]
      simp
  | T + 1 => by
      have ih := fracPolarWalk_expect_telescoping hG hε hfool T
      rw [distExpectR_iterDist_succ]
      have hrew : ∀ (ys : Fin T → α) (a : α),
          multilinearExt f (fracPolarWalk (T + 1) (fun t => G (Fin.snoc (α := fun _ => α) ys a t))) =
            ∑ ρ : Fin n → Option Bool,
              polarRestrictPMF (fracPolarWalk T (fun t => G (ys t))) ρ *
                multilinearExt (restrictFn f ρ) (G a) := by
        intro ys a
        have hstep_eq : fracPolarWalk (T + 1) (fun t => G (Fin.snoc (α := fun _ => α) ys a t)) =
            fun i => polarStepCoord 1 (fracPolarWalk T (fun t => G (ys t)) i) (G a i) := by
          funext i
          dsimp only [fracPolarWalk, fracStepCoord, polarStepCoord]
          have hfn : (fun t : Fin T => G (Fin.snoc (α := fun _ => α) ys a t.castSucc)) =
              fun t => G (ys t) := by
            funext t; simp [Fin.snoc_castSucc]
          rw [hfn, Fin.snoc_last]; ring
        rw [hstep_eq]
        simpa using multilinearExt_polar_shift f (fracPolarWalk T (fun t => G (ys t))) (G a) 1
      have hstep :
          |distExpectR (iterDist D T) (fun ys => distExpectR D (fun a =>
              multilinearExt f (fracPolarWalk (T + 1) (fun t => G (Fin.snoc (α := fun _ => α) ys a t))))) -
            distExpectR (iterDist D T) (fun ys =>
              multilinearExt f (fracPolarWalk T (fun t => G (ys t))))| ≤ ε_step := by
        have hrew' : (fun ys : Fin T → α => distExpectR D (fun a =>
            multilinearExt f (fracPolarWalk (T + 1) (fun t => G (Fin.snoc (α := fun _ => α) ys a t))))) =
            fun ys => ∑ ρ : Fin n → Option Bool,
              polarRestrictPMF (fracPolarWalk T (fun t => G (ys t))) ρ *
                distExpectR D (fun a => multilinearExt (restrictFn f ρ) (G a)) := by
          funext ys
          simp_rw [hrew ys]
          unfold distExpectR
          have hmul : ∀ a : α, (D.p a : ℝ) * ∑ ρ : Fin n → Option Bool,
              polarRestrictPMF (fracPolarWalk T (fun t => G (ys t))) ρ *
                multilinearExt (restrictFn f ρ) (G a) =
              ∑ ρ : Fin n → Option Bool,
                polarRestrictPMF (fracPolarWalk T (fun t => G (ys t))) ρ *
                  ((D.p a : ℝ) * multilinearExt (restrictFn f ρ) (G a)) := by
            intro a; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ρ _ => by ring
          simp_rw [hmul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ρ _ => by rw [← Finset.mul_sum]
        rw [hrew', ← distExpectR_sub]
        calc
          |distExpectR (iterDist D T) (fun ys =>
              (∑ ρ : Fin n → Option Bool,
                polarRestrictPMF (fracPolarWalk T (fun t => G (ys t))) ρ *
                  distExpectR D (fun a => multilinearExt (restrictFn f ρ) (G a))) -
              multilinearExt f (fracPolarWalk T (fun t => G (ys t))))|
              ≤ distExpectR (iterDist D T) (fun ys =>
                  |(∑ ρ : Fin n → Option Bool,
                    polarRestrictPMF (fracPolarWalk T (fun t => G (ys t))) ρ *
                      distExpectR D (fun a => multilinearExt (restrictFn f ρ) (G a))) -
                  multilinearExt f (fracPolarWalk T (fun t => G (ys t)))|) := abs_distExpectR_le _ _
          _ ≤ distExpectR (iterDist D T) (fun _ => ε_step) := by
                refine distExpectR_mono _ fun ys => ?_
                have hx := fracPolarWalk_abs_le_one T (fun t => G (ys t)) (fun t => hG (ys t))
                rw [multilinearExt_eq_polar_restrict_expect f (fracPolarWalk T (fun t => G (ys t))),
                    ← Finset.sum_sub_distrib]
                have hsub : ∀ ρ : Fin n → Option Bool,
                    polarRestrictPMF (fracPolarWalk T (fun t => G (ys t))) ρ *
                        distExpectR D (fun a => multilinearExt (restrictFn f ρ) (G a)) -
                      polarRestrictPMF (fracPolarWalk T (fun t => G (ys t))) ρ *
                        uniformExpect (restrictFn f ρ) =
                    polarRestrictPMF (fracPolarWalk T (fun t => G (ys t))) ρ *
                      (distExpectR D (fun a => multilinearExt (restrictFn f ρ) (G a)) -
                        uniformExpect (restrictFn f ρ)) := fun _ => by ring
                simp_rw [hsub]
                calc
                  |∑ ρ : Fin n → Option Bool,
                      polarRestrictPMF (fracPolarWalk T (fun t => G (ys t))) ρ *
                        (distExpectR D (fun a => multilinearExt (restrictFn f ρ) (G a)) -
                          uniformExpect (restrictFn f ρ))|
                      ≤ ∑ ρ : Fin n → Option Bool,
                          |polarRestrictPMF (fracPolarWalk T (fun t => G (ys t))) ρ *
                            (distExpectR D (fun a => multilinearExt (restrictFn f ρ) (G a)) -
                              uniformExpect (restrictFn f ρ))| := Finset.abs_sum_le_sum_abs _ _
                  _ ≤ ∑ ρ : Fin n → Option Bool,
                        polarRestrictPMF (fracPolarWalk T (fun t => G (ys t))) ρ * ε_step := by
                        refine Finset.sum_le_sum fun ρ _ => ?_
                        rw [abs_mul, abs_of_nonneg (polarRestrictPMF_nonneg hx ρ)]
                        exact mul_le_mul_of_nonneg_left (hfool ρ) (polarRestrictPMF_nonneg hx ρ)
                  _ = (∑ ρ : Fin n → Option Bool,
                        polarRestrictPMF (fracPolarWalk T (fun t => G (ys t))) ρ) * ε_step := by
                        rw [← Finset.sum_mul]
                  _ = ε_step := by rw [polarRestrictPMF_sum_eq_one, one_mul]
          _ = ε_step := distExpectR_const _ _
      have htri := abs_add_le
        (distExpectR (iterDist D T) (fun ys => distExpectR D (fun a =>
          multilinearExt f (fracPolarWalk (T + 1) (fun t => G (Fin.snoc (α := fun _ => α) ys a t))))) -
          distExpectR (iterDist D T) (fun ys =>
            multilinearExt f (fracPolarWalk T (fun t => G (ys t)))))
        (distExpectR (iterDist D T) (fun ys =>
          multilinearExt f (fracPolarWalk T (fun t => G (ys t)))) - uniformExpect f)
      have hsum_eq :
          (distExpectR (iterDist D T) (fun ys => distExpectR D (fun a =>
            multilinearExt f (fracPolarWalk (T + 1) (fun t => G (Fin.snoc (α := fun _ => α) ys a t))))) -
            distExpectR (iterDist D T) (fun ys =>
              multilinearExt f (fracPolarWalk T (fun t => G (ys t))))) +
          (distExpectR (iterDist D T) (fun ys =>
            multilinearExt f (fracPolarWalk T (fun t => G (ys t)))) - uniformExpect f) =
          distExpectR (iterDist D T) (fun ys => distExpectR D (fun a =>
            multilinearExt f (fracPolarWalk (T + 1) (fun t => G (Fin.snoc (α := fun _ => α) ys a t))))) -
            uniformExpect f := by ring
      rw [hsum_eq] at htri
      calc
        |distExpectR (iterDist D T) (fun ys => distExpectR D (fun a =>
            multilinearExt f (fracPolarWalk (T + 1) (fun t => G (Fin.snoc (α := fun _ => α) ys a t))))) -
            uniformExpect f|
            ≤ ε_step + (T : ℝ) * ε_step := le_trans htri (add_le_add hstep ih)
        _ = ((T + 1 : Nat) : ℝ) * ε_step := by push_cast; ring

/-- Rounding discrepancy bound for `fracPolarWalkRound` over `[-1, 1]^n`. -/
theorem fracPolarWalkRound_expect_sub_le {n : Nat} {α : Type} [Fintype α] [DecidableEq α]
    {D : RatDist α} {G : α → Fin n → ℝ} (hG : ∀ a i, |G a i| ≤ 1)
    {p δ_mean : ℝ} (hmean : ∀ i, |distExpectR D (fun a => G a i)| ≤ δ_mean)
    (hp : ∀ i, p ≤ distExpectR D (fun a => G a i ^ 2))
    (hc0 : 0 ≤ 1 - p / 16 + δ_mean)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ z, |f z| ≤ 1) (T : Nat) :
    |distExpectR (iterDist D T) (fun ys => f (fracPolarWalkRound T (fun t => G (ys t)))) -
        distExpectR (iterDist D T) (fun ys => multilinearExt f (fracPolarWalk T (fun t => G (ys t))))| ≤
      (n : ℝ) * (1 - p / 16 + δ_mean) ^ T := by
  rw [← distExpectR_sub]
  calc
    |distExpectR (iterDist D T) (fun ys =>
        f (fracPolarWalkRound T (fun t => G (ys t))) -
          multilinearExt f (fracPolarWalk T (fun t => G (ys t))))|
        ≤ distExpectR (iterDist D T) (fun ys =>
            |f (fracPolarWalkRound T (fun t => G (ys t))) -
              multilinearExt f (fracPolarWalk T (fun t => G (ys t)))|) := abs_distExpectR_le _ _
    _ ≤ distExpectR (iterDist D T) (fun ys =>
          ∑ i : Fin n, polarPot (fracPolarWalk T (fun t => G (ys t)) i)) := by
          refine distExpectR_mono _ fun ys => ?_
          have hround_eq : fracPolarWalkRound T (fun t => G (ys t)) =
              fun i => @ite Bool (fracPolarWalk T (fun t => G (ys t)) i < 0)
                (Classical.propDecidable _) true false := by
            funext i; unfold fracPolarWalkRound
            by_cases hlt : fracPolarWalk T (fun t => G (ys t)) i < 0 <;> simp [hlt]
          have hround := multilinearExt_sub_round_le (f := f) hf
            (fracPolarWalk_abs_le_one T (fun t => G (ys t)) (fun t => hG (ys t)))
          rw [← hround_eq, abs_sub_comm] at hround
          exact hround.trans (Finset.sum_le_sum fun i _ =>
            one_sub_abs_le_polarPot (fracPolarWalk_abs_le_one T _ (fun t => hG (ys t)) i))
    _ = ∑ i : Fin n, distExpectR (iterDist D T)
          (fun ys => polarPot (fracPolarWalk T (fun t => G (ys t)) i)) := by
          unfold distExpectR
          have hmul : ∀ ys : Fin T → α, ((iterDist D T).p ys : ℝ) *
              ∑ i : Fin n, polarPot (fracPolarWalk T (fun t => G (ys t)) i) =
              ∑ i : Fin n, ((iterDist D T).p ys : ℝ) *
                polarPot (fracPolarWalk T (fun t => G (ys t)) i) := by
            intro ys; rw [Finset.mul_sum]
          simp_rw [hmul]; rw [Finset.sum_comm]
    _ ≤ ∑ _i : Fin n, (1 - p / 16 + δ_mean) ^ T :=
          Finset.sum_le_sum fun i _ => fracPolarWalk_polarization_decay hG hmean hp hc0 T i
    _ = (n : ℝ) * (1 - p / 16 + δ_mean) ^ T := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Explicit seed splitting + `fracPolarWalkRound` lifting a seed-`s` fractional PRG `G` to a
Boolean PRG of seed length `T * s`. -/
noncomputable def liftFracPRG {n T s : Nat} (G : (Fin s → Bool) → Fin n → ℝ)
    (seed : Fin (T * s) → Bool) : Fin n → Bool :=
  let blocks : Fin T → Fin s → Bool := fun r j => seed ⟨r.1 * s + j.1, by
    have h1 : r.1 * s + j.1 < r.1 * s + s := Nat.add_lt_add_left j.isLt _
    have h2 : r.1 * s + s = (r.1 + 1) * s := by ring
    have h3 : (r.1 + 1) * s ≤ T * s := Nat.mul_le_mul_right s r.isLt
    omega⟩
  fracPolarWalkRound T (fun r => G (blocks r))

/-- Uniform seed distribution pushforward for `liftFracPRG`'s block split. -/
private theorem mapDist_splitMulBlocks_unif (T s : Nat) :
    mapDist (fun (seed : Fin (T * s) → Bool) (r : Fin T) (j : Fin s) =>
        seed ⟨r.1 * s + j.1, by
          have h1 : r.1 * s + j.1 < r.1 * s + s := Nat.add_lt_add_left j.isLt _
          have h2 : r.1 * s + s = (r.1 + 1) * s := by ring
          have h3 : (r.1 + 1) * s ≤ T * s := Nat.mul_le_mul_right s r.isLt
          omega⟩) (unifDist (Fin (T * s) → Bool)) =
      iterDist (unifDist (Fin s → Bool)) T := by
  let splitFn : (T : Nat) → (Fin (T * s) → Bool) → Fin T → Fin s → Bool :=
    fun T' seed r j => seed ⟨r.1 * s + j.1, by
      have h1 : r.1 * s + j.1 < r.1 * s + s := Nat.add_lt_add_left j.isLt _
      have h2 : r.1 * s + s = (r.1 + 1) * s := by ring
      have h3 : (r.1 + 1) * s ≤ T' * s := Nat.mul_le_mul_right s r.isLt
      omega⟩
  change mapDist (splitFn T) (unifDist (Fin (T * s) → Bool)) =
    iterDist (unifDist (Fin s → Bool)) T
  induction T with
  | zero =>
      apply PNP.NisanZuckermanExtractorCore.Dist.ext
      intro x
      have hcard : Fintype.card (Fin (0 * s) → Bool) = 1 := by simp
      have huniq0 : ∀ a : Fin (0 * s) → Bool, splitFn 0 a = x := fun a => funext fun i => i.elim0
      unfold mapDist iterDist unifDist; dsimp only
      simp only [huniq0, ↓reduceIte, Finset.sum_const, Finset.card_univ, hcard, Nat.cast_one,
        inv_one, nsmul_eq_mul, mul_one]
  | succ T ih =>
      let eProd : (Fin (T * s) → Bool) × (Fin s → Bool) ≃ (Fin ((T + 1) * s) → Bool) :=
        { toFun := fun pr idx =>
            if h : idx.1 < T * s then pr.1 ⟨idx.1, h⟩
            else pr.2 ⟨idx.1 - T * s, by
              have hlt : idx.1 < (T + 1) * s := idx.isLt
              have hmul : (T + 1) * s = T * s + s := by ring
              omega⟩
          invFun := fun v =>
            (fun i => v ⟨i.1, by have hi := i.isLt; rw [Nat.add_mul, one_mul]; omega⟩,
             fun j => v ⟨T * s + j.1, by have hj := j.isLt; rw [Nat.add_mul, one_mul]; omega⟩)
          left_inv := fun ⟨v₁, v₂⟩ => by
            ext i
            · simp [i.isLt]
            · have hnot : ¬ (T * s + i.1 < T * s) := by omega
              simp [hnot]
          right_inv := fun v => by
            funext idx
            by_cases h : idx.1 < T * s
            · simp [h]
            · simp [h]; congr 1; ext; dsimp; omega }
      have heq_fn : (fun pr : (Fin (T * s) → Bool) × (Fin s → Bool) =>
          splitFn (T + 1) (eProd pr)) =
          (fun pr => Fin.snoc (splitFn T pr.1) pr.2) := by
        funext ⟨v₁, v₂⟩ r j
        by_cases hr : r.1 < T
        · have hr' : r = Fin.castSucc ⟨r.1, hr⟩ := by ext; rfl
          rw [hr', Fin.snoc_castSucc]
          unfold splitFn eProd
          have hlt : r.1 * s + j.1 < T * s := by
            have h1 : r.1 * s + j.1 < (r.1 + 1) * s := by have hj := j.isLt; nlinarith
            exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right s hr)
          simp [hlt]
        · have hr_eq : r = Fin.last T := by ext; have := r.isLt; rw [Fin.val_last]; omega
          rw [hr_eq, Fin.snoc_last]
          unfold splitFn eProd
          have hnot : ¬ (T * s + j.1 < T * s) := by omega
          simp [hnot]
      have hunif_e : mapDist eProd
          (prodDist (unifDist (Fin (T * s) → Bool)) (unifDist (Fin s → Bool))) =
          unifDist (Fin ((T + 1) * s) → Bool) := by
        rw [PNP.NisanZuckermanExtractorCore.prodDist_unif]
        exact PNP.NisanZuckermanExtractorCore.mapDist_unif_of_bijective eProd eProd.bijective
      rw [← hunif_e, mapDist_comp, heq_fn]
      let eSnoc : (Fin T → (Fin s → Bool)) × (Fin s → Bool) ≃ (Fin (T + 1) → (Fin s → Bool)) :=
        { toFun := fun pr => Fin.snoc pr.1 pr.2
          invFun := fun ys => (fun t => ys t.castSucc, ys (Fin.last T))
          left_inv := fun ⟨ys, y⟩ => by
            ext t <;> simp [Fin.snoc_castSucc, Fin.snoc_last]
          right_inv := fun ys => Fin.snoc_init_self ys }
      have hcomp := mapDist_comp eSnoc
        (fun pr : (Fin (T * s) → Bool) × (Fin s → Bool) => (splitFn T pr.1, id pr.2))
        (prodDist (unifDist (Fin (T * s) → Bool)) (unifDist (Fin s → Bool)))
      have hfactor : (fun pr : (Fin (T * s) → Bool) × (Fin s → Bool) =>
          Fin.snoc (splitFn T pr.1) pr.2) =
          fun pr => eSnoc (splitFn T pr.1, id pr.2) := rfl
      have hprod_map :
          mapDist (fun pr : (Fin (T * s) → Bool) × (Fin s → Bool) => (splitFn T pr.1, id pr.2))
            (prodDist (unifDist (Fin (T * s) → Bool)) (unifDist (Fin s → Bool))) =
          prodDist (mapDist (splitFn T) (unifDist (Fin (T * s) → Bool)))
            (mapDist id (unifDist (Fin s → Bool))) := by
        apply PNP.NisanZuckermanExtractorCore.Dist.ext
        rintro ⟨b₁, b₂⟩
        unfold mapDist prodDist; dsimp only
        have h1 :
            (∑ x : (Fin (T * s) → Bool) × (Fin s → Bool),
              if (splitFn T x.1, id x.2) = (b₁, b₂)
              then (unifDist (Fin (T * s) → Bool)).p x.1 * (unifDist (Fin s → Bool)).p x.2 else 0) =
            ∑ x : (Fin (T * s) → Bool) × (Fin s → Bool),
              (if splitFn T x.1 = b₁ then (unifDist (Fin (T * s) → Bool)).p x.1 else 0) *
              (if id x.2 = b₂ then (unifDist (Fin s → Bool)).p x.2 else 0) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          by_cases h₁ : splitFn T p.1 = b₁ <;> by_cases h₂ : id p.2 = b₂ <;> simp [h₁, h₂]
        rw [h1, Fintype.sum_prod_type, Finset.sum_mul_sum]
      rw [hfactor, ← hcomp, hprod_map, ih, PNP.NisanZuckermanExtractorCore.mapDist_id]
      rfl

/-- **`CHLT '19` Theorem 2.2 (Unconditional Fractional-to-Boolean PRG Lifting):**
Every explicit `p`-noticeable fractional generator `G : (Fin s → Bool) → (Fin n → ℝ)` (`|G_i| ≤ 1`,
`|𝔼[G_i]| ≤ δ_mean`, `𝔼[G_i²] ≥ p`) that `ε_step`-fools all restrictions `f|_ρ` lifts
unconditionally via `liftFracPRG` to a Boolean PRG of seed length `T * s` fooling `f` to
`T * ε_step + n * (1 - p / 16 + δ_mean)^T`. -/
theorem chlt19_fractional_to_boolean_prg {n T s : Nat}
    (G : (Fin s → Bool) → Fin n → ℝ) (hG : ∀ seed i, |G seed i| ≤ 1)
    {p δ_mean ε_step : ℝ} (hmean : ∀ i, |distExpectR (unifDist (Fin s → Bool)) (fun sd => G sd i)| ≤ δ_mean)
    (hp : ∀ i, p ≤ distExpectR (unifDist (Fin s → Bool)) (fun sd => G sd i ^ 2))
    (hc0 : 0 ≤ 1 - p / 16 + δ_mean) (hε : 0 ≤ ε_step)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ z, |f z| ≤ 1)
    (hfool : ∀ ρ : Fin n → Option Bool,
      |distExpectR (unifDist (Fin s → Bool)) (fun sd => multilinearExt (restrictFn f ρ) (G sd)) -
          uniformExpect (restrictFn f ρ)| ≤ ε_step) :
    |distExpectR (unifDist (Fin (T * s) → Bool)) (fun seed => f (liftFracPRG G seed)) -
        uniformExpect f| ≤
      (T : ℝ) * ε_step + (n : ℝ) * (1 - p / 16 + δ_mean) ^ T := by
  have hdist :
      distExpectR (unifDist (Fin (T * s) → Bool)) (fun seed => f (liftFracPRG G seed)) =
        distExpectR (iterDist (unifDist (Fin s → Bool)) T)
          (fun ys => f (fracPolarWalkRound T (fun r => G (ys r)))) := by
    change distExpectR (unifDist (Fin (T * s) → Bool))
        (fun seed => f (fracPolarWalkRound T (fun r => G _))) = _
    rw [← mapDist_splitMulBlocks_unif T s, distExpectR_mapDist]
  rw [hdist]
  have htel := fracPolarWalk_expect_telescoping hG hε hfool T
  have hround := fracPolarWalkRound_expect_sub_le hG hmean hp hc0 hf T
  have htri := abs_add_le
    (distExpectR (iterDist (unifDist (Fin s → Bool)) T)
      (fun ys => f (fracPolarWalkRound T (fun r => G (ys r)))) -
      distExpectR (iterDist (unifDist (Fin s → Bool)) T)
      (fun ys => multilinearExt f (fracPolarWalk T (fun r => G (ys r)))))
    (distExpectR (iterDist (unifDist (Fin s → Bool)) T)
      (fun ys => multilinearExt f (fracPolarWalk T (fun r => G (ys r)))) - uniformExpect f)
  have hsum_eq :
      (distExpectR (iterDist (unifDist (Fin s → Bool)) T)
        (fun ys => f (fracPolarWalkRound T (fun r => G (ys r)))) -
        distExpectR (iterDist (unifDist (Fin s → Bool)) T)
        (fun ys => multilinearExt f (fracPolarWalk T (fun r => G (ys r))))) +
      (distExpectR (iterDist (unifDist (Fin s → Bool)) T)
        (fun ys => multilinearExt f (fracPolarWalk T (fun r => G (ys r)))) - uniformExpect f) =
      distExpectR (iterDist (unifDist (Fin s → Bool)) T)
        (fun ys => f (fracPolarWalkRound T (fun r => G (ys r)))) - uniformExpect f := by ring
  rw [hsum_eq] at htri
  linarith

end FractionalToBooleanLifting

/-! ## Section 3: `CHLT '19` PRG Seed-Length Bound & Unconditional `AC⁰` Instantiation -/

section CHLTMainAndAC0

/-- Polylogarithmic scale parameter `K = clog₂(4 * n * invEps + 2) + 4`. -/
def chltLogParam (n invEps : Nat) : Nat :=
  Nat.clog 2 (4 * n * invEps + 2) + 4

/-- Number of outer fractional polarizing iterations `T = 32 * K^2` (`1 / p = 2 * K`). -/
def chltFractionalSteps (n invEps : Nat) : Nat :=
  32 * (chltLogParam n invEps) ^ 2

/-- Seed length of a single `CHLT '19` fractional block `16 * (max b 1)^2 * (max invEps 1)^2 * K`. -/
def chltBlockSeedLen (n bNat invEps : Nat) : Nat :=
  16 * (max bNat 1) ^ 2 * (max invEps 1) ^ 2 * chltLogParam n invEps

/-- Total seed length `chltFractionalSteps * chltBlockSeedLen` of the `CHLT '19` PRG. -/
def chltSeedLen (n bNat invEps : Nat) : Nat :=
  chltFractionalSteps n invEps * chltBlockSeedLen n bNat invEps

/-- **Nontrivial Seed-Length Upper Bound (`chltSeedLen_le`):**
`chltSeedLen n bNat invEps ≤ 512 * (max bNat 1)^2 * (max invEps 1)^2 * (clog₂(4 n invEps + 2) + 4)^3`,
strictly `O(b² · ε⁻² · polylog(n / ε))` (`≪ n` for bounded `b, invEps`). -/
theorem chltSeedLen_le (n bNat invEps : Nat) :
    chltSeedLen n bNat invEps ≤
      512 * (max bNat 1) ^ 2 * (max invEps 1) ^ 2 * (Nat.clog 2 (4 * n * invEps + 2) + 4) ^ 3 := by
  dsimp only [chltSeedLen, chltFractionalSteps, chltBlockSeedLen, chltLogParam]
  exact le_of_eq (by ring)

/-- Explicit `CHLT '19` Fractional-PRG Core Specification (Lemma 2.3 of `CHLT '19`,
`doi:10.4230/LIPIcs.ITCS.2019.22`): asserts existence of an explicit fractional generator
`G : (Fin (chltBlockSeedLen n bNat invEps) → Bool) → Fin n → ℝ` that is
`1 / (2 * chltLogParam n invEps)`-noticeable, zero-mean, bounded in `[-1, 1]^n`, and
`1 / (2 * chltFractionalSteps n invEps * invEps)`-fools every `[-1, 1]`-valued `g` whose
restrictions satisfy `L_{1, 2}(g|_ρ) ≤ bNat`. -/
def CHLTFractionalPRGSpec (n bNat invEps : Nat) : Prop :=
  ∃ G : (Fin (chltBlockSeedLen n bNat invEps) → Bool) → Fin n → ℝ,
    (∀ sd i, |G sd i| ≤ 1) ∧
    (∀ i, distExpectR (unifDist (Fin (chltBlockSeedLen n bNat invEps) → Bool)) (fun sd => G sd i) = 0) ∧
    (∀ i, (1 : ℝ) / (2 * (chltLogParam n invEps : ℝ)) ≤
      distExpectR (unifDist (Fin (chltBlockSeedLen n bNat invEps) → Bool)) (fun sd => G sd i ^ 2)) ∧
    (∀ {g : (Fin n → Bool) → ℝ}, (∀ z, |g z| ≤ 1) →
      (∀ ρ : Fin n → Option Bool, fourierL1Level (restrictFn g ρ) 2 ≤ (bNat : ℝ)) →
      |distExpectR (unifDist (Fin (chltBlockSeedLen n bNat invEps) → Bool))
          (fun sd => multilinearExt g (G sd)) - uniformExpect g| ≤
        1 / (2 * (chltFractionalSteps n invEps : ℝ) * (invEps : ℝ)))

/-- **Main `CHLT '19` 2nd-Level Fourier PRG Theorem (`chlt19_second_level_prg_theorem`):**
For every `n, bNat, invEps ≥ 1`, under `CHLTFractionalPRGSpec n bNat invEps`, there exists an
explicit PRG `prg : (Fin (chltSeedLen n bNat invEps) → Bool) → Fin n → Bool` with proved
sublinear-in-`n` seed bound `chltSeedLen n bNat invEps ≤ 512 * bNat^2 * invEps^2 * polylog³`
that `(1 / invEps)`-fools every `[-1, 1]`-valued `f` satisfying `∀ ρ, L_{1, 2}(f|_ρ) ≤ bNat`. -/
theorem chlt19_second_level_prg_theorem {n bNat invEps : Nat}
    (hb : 1 ≤ bNat) (heps : 1 ≤ invEps)
    (hSpec : CHLTFractionalPRGSpec n bNat invEps) :
    ∃ prg : (Fin (chltSeedLen n bNat invEps) → Bool) → Fin n → Bool,
      chltSeedLen n bNat invEps ≤
        512 * bNat ^ 2 * invEps ^ 2 * (Nat.clog 2 (4 * n * invEps + 2) + 4) ^ 3 ∧
      ∀ {f : (Fin n → Bool) → ℝ}, (∀ z, |f z| ≤ 1) →
        (∀ ρ : Fin n → Option Bool, fourierL1Level (restrictFn f ρ) 2 ≤ (bNat : ℝ)) →
        |distExpectR (unifDist (Fin (chltSeedLen n bNat invEps) → Bool))
              (fun seed => f (prg seed)) - uniformExpect f| ≤ (1 : ℝ) / (invEps : ℝ) := by
  obtain ⟨G, hG_bnd, hG_mean, hG_var, hG_fool⟩ := hSpec
  refine ⟨liftFracPRG G, ?_, ?_⟩
  · have hle := chltSeedLen_le n bNat invEps
    rwa [Nat.max_eq_left hb, Nat.max_eq_left heps] at hle
  · intro f hf hL2
    let K := chltLogParam n invEps
    let T := chltFractionalSteps n invEps
    let p : ℝ := 1 / (2 * (K : ℝ))
    have hK4 : 4 ≤ K := by dsimp only [K, chltLogParam]; omega
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    have hT_pos : (0 : ℝ) < (T : ℝ) := by dsimp only [T, chltFractionalSteps]; positivity
    have heps_pos : (0 : ℝ) < (invEps : ℝ) := by exact_mod_cast heps
    have hp0 : 0 ≤ p := by positivity
    have hp1 : p ≤ 1 := by
      dsimp only [p]; rw [div_le_one (by positivity)]; linarith [show (4 : ℝ) ≤ (K : ℝ) by exact_mod_cast hK4]
    have hc0 : 0 ≤ 1 - p / 16 + (0 : ℝ) := by linarith
    have hmean : ∀ i, |distExpectR (unifDist (Fin (chltBlockSeedLen n bNat invEps) → Bool))
        (fun sd => G sd i)| ≤ (0 : ℝ) := fun i => by rw [hG_mean i, abs_zero]
    have hfool_r : ∀ ρ : Fin n → Option Bool,
        |distExpectR (unifDist (Fin (chltBlockSeedLen n bNat invEps) → Bool))
            (fun sd => multilinearExt (restrictFn f ρ) (G sd)) -
          uniformExpect (restrictFn f ρ)| ≤ 1 / (2 * (T : ℝ) * (invEps : ℝ)) := by
      intro ρ
      refine hG_fool (fun z => hf _) (fun ρ' => ?_)
      -- Restriction of `restrictFn f ρ` by `ρ'` is another restriction of `f`.
      let ρcomp : Fin n → Option Bool := fun i =>
        match ρ i with
        | some b => some b
        | none => ρ' i
      have heq : restrictFn (restrictFn f ρ) ρ' = restrictFn f ρcomp := by
        funext z
        unfold restrictFn completeAssign ρcomp
        congr 1; funext i
        cases ρ i <;> simp
      rw [heq]
      exact hL2 ρcomp
    have hlift := chlt19_fractional_to_boolean_prg (T := T) G hG_bnd hmean hG_var hc0
      (by positivity) hf hfool_r
    have hT_err : (T : ℝ) * (1 / (2 * (T : ℝ) * (invEps : ℝ))) = 1 / (2 * (invEps : ℝ)) := by
      field_simp [hT_pos.ne', heps_pos.ne']
    have hpot_err : (n : ℝ) * (1 - p / 16 + 0) ^ T ≤ 1 / (2 * (invEps : ℝ)) := by
      rw [add_zero]
      have hpow_exp : (1 - p / 16) ^ T ≤ Real.exp (-(p / 16 * (T : ℝ))) := by
        calc
          (1 - p / 16) ^ T ≤ (Real.exp (-(p / 16))) ^ T := by
                refine pow_le_pow_left₀ (by linarith) ?_ _
                have := Real.add_one_le_exp (-(p / 16)); linarith
          _ = Real.exp (-(p / 16 * (T : ℝ))) := by rw [← Real.exp_nat_mul]; congr 1; ring
      have hprod_eq : p / 16 * (T : ℝ) = (K : ℝ) := by
        dsimp only [p, T, chltFractionalSteps]; push_cast
        field_simp [hK_pos.ne']; ring
      rw [hprod_eq, Real.exp_neg] at hpow_exp
      have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ); linarith
      have h2K_le_eK : (2 : ℝ) ^ K ≤ Real.exp (K : ℝ) := by
        calc
          (2 : ℝ) ^ K ≤ (Real.exp 1) ^ K := pow_le_pow_left₀ (by norm_num) h2_le_e K
          _ = Real.exp (K : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
      have hinv_le : (Real.exp (K : ℝ))⁻¹ ≤ ((2 : ℝ) ^ K)⁻¹ :=
        inv_anti₀ (by positivity) h2K_le_eK
      have hlogK : 4 * n * invEps ≤ 2 ^ K := by
        have h1 := Nat.le_pow_clog (by decide : 1 < 2) (4 * n * invEps + 2)
        have h2 : Nat.clog 2 (4 * n * invEps + 2) ≤ K := by dsimp only [K, chltLogParam]; omega
        exact le_trans (by omega) (Nat.pow_le_pow_right (by decide : 0 < 2) h2)
      have hlogK_r : (4 : ℝ) * (n : ℝ) * (invEps : ℝ) ≤ (2 : ℝ) ^ K := by exact_mod_cast hlogK
      have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
      calc
        (n : ℝ) * (1 - p / 16) ^ T ≤ (n : ℝ) * ((2 : ℝ) ^ K)⁻¹ :=
            mul_le_mul_of_nonneg_left (le_trans hpow_exp hinv_le) (Nat.cast_nonneg n)
        _ = (n : ℝ) / (2 : ℝ) ^ K := by rw [div_eq_mul_inv]
        _ ≤ 1 / (2 * (invEps : ℝ)) := by
            rw [div_le_div_iff₀ h2K_pos (by positivity)]
            nlinarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
    have hsum_eps : 1 / (2 * (invEps : ℝ)) + 1 / (2 * (invEps : ℝ)) = 1 / (invEps : ℝ) := by ring
    dsimp only [p] at hpot_err
    change |distExpectR (unifDist (Fin (chltSeedLen n bNat invEps) → Bool))
          (fun seed => f (liftFracPRG G seed)) - uniformExpect f| ≤ _ at hlift
    linarith

/-- Integer upper bound `ac0L1Level2Nat d w S m` dominating `RazTalAC0FourierTailCore.ac0L1Level2Bound`. -/
def ac0L1Level2Nat (d w S m : Nat) : Nat :=
  let r := switchingDepthParam d w S m
  4 * (32 * r) ^ (2 * d) * (r ^ 2 + 1) + 1

/-- **Unconditional Restricted `AC⁰` Level-2 Fourier Bound (`ac0_all_restrict_fourier_l1_level2_bound`):**
Directly instantiates `PNP.RazTalAC0FourierTailCore.ac0_fourier_l1_level2_bound` across EVERY
partial restriction `ρ : Fin m → Option Bool` using `AC0Formula.restrict`. -/
theorem ac0_all_restrict_fourier_l1_level2_bound {m d w S : Nat} (C : AC0Formula m)
    (hd : C.depth ≤ d) (hw : C.bottomWidth ≤ w) (hS : C.gateCount ≤ S)
    (hm : 4 * (32 * switchingDepthParam d w S m) ^ d ≤ m) :
    ∀ ρ : Fin m → Option Bool,
      fourierL1Level (restrictFn (fun x => boolToReal (C.eval x)) ρ) 2 ≤
        (ac0L1Level2Nat d w S m : ℝ) := by
  intro ρ
  have hfn : restrictFn (fun x => boolToReal (C.eval x)) ρ =
      fun y => boolToReal ((C.restrict ρ).eval y) := by
    funext y
    unfold restrictFn
    rw [AC0Formula.eval_restrict]
  rw [hfn]
  have hb := ac0_fourier_l1_level2_bound (C.restrict ρ)
    (by rw [AC0Formula.depth_restrict]; exact hd)
    ((AC0Formula.bottomWidth_restrict_le ρ C).trans hw)
    (by rw [AC0Formula.gateCount_restrict]; exact hS)
    hm
  refine hb.trans ?_
  unfold ac0L1Level2Bound ac0L1Level2Nat
  push_cast
  linarith

/-- **Unconditional `AC⁰` Polarizing-Walk PRG (`ac0_raztal_polarizing_walk_unconditional`):**
Directly turns `ac0_fourier_l1_level2_bound` into an unconditional explicit polarizing-walk PRG
(`slowLevel2PRG`) fooling every `AC0Formula m` with depth `≤ d`, bottom width `≤ w`, size `≤ S`
to error `≤ 1 / invEps`. -/
theorem ac0_raztal_polarizing_walk_unconditional {m d w S invEps : Nat}
    (heps : 1 ≤ invEps) (C : AC0Formula m)
    (hd : C.depth ≤ d) (hw : C.bottomWidth ≤ w) (hS : C.gateCount ≤ S)
    (hm : 4 * (32 * switchingDepthParam d w S m) ^ d ≤ m) :
    |distExpectR (unifDist (Fin (slowWalkSteps m invEps *
          (2 * slowWalkStepD m (ac0L1Level2Nat d w S m) invEps)) → Bool))
          (fun seed => boolToReal (C.eval (slowLevel2PRG m (ac0L1Level2Nat d w S m) invEps seed))) -
        uniformExpect (fun x => boolToReal (C.eval x))| ≤ (1 : ℝ) / (invEps : ℝ) := by
  have hb : 1 ≤ ac0L1Level2Nat d w S m := by
    dsimp only [ac0L1Level2Nat]
    exact Nat.le_add_left 1 _
  exact @raztal_small_step_polarizing_walk_unconditional m (ac0L1Level2Nat d w S m) invEps
    hb heps (fun x => boolToReal (C.eval x))
    (fun z => abs_boolToReal_le_one (C.eval z))
    (ac0_all_restrict_fourier_l1_level2_bound C hd hw hS hm)

/-- **`CHLT '19` Polylog-Seed `AC⁰` PRG from `RazTalAC0FourierTailCore` (`ac0_chlt19_prg_theorem`):**
Directly instantiates `chlt19_second_level_prg_theorem` on `ac0_fourier_l1_level2_bound`. -/
theorem ac0_chlt19_prg_theorem {m d w S invEps : Nat}
    (heps : 1 ≤ invEps)
    (hSpec : CHLTFractionalPRGSpec m (ac0L1Level2Nat d w S m) invEps) :
    ∃ prg : (Fin (chltSeedLen m (ac0L1Level2Nat d w S m) invEps) → Bool) → Fin m → Bool,
      chltSeedLen m (ac0L1Level2Nat d w S m) invEps ≤
        512 * (ac0L1Level2Nat d w S m) ^ 2 * invEps ^ 2 *
          (Nat.clog 2 (4 * m * invEps + 2) + 4) ^ 3 ∧
      ∀ C : AC0Formula m, C.depth ≤ d → C.bottomWidth ≤ w → C.gateCount ≤ S →
        4 * (32 * switchingDepthParam d w S m) ^ d ≤ m →
        |distExpectR (unifDist (Fin (chltSeedLen m (ac0L1Level2Nat d w S m) invEps) → Bool))
              (fun seed => boolToReal (C.eval (prg seed))) -
            uniformExpect (fun x => boolToReal (C.eval x))| ≤ (1 : ℝ) / (invEps : ℝ) := by
  have hb : 1 ≤ ac0L1Level2Nat d w S m := by
    dsimp only [ac0L1Level2Nat]
    exact Nat.le_add_left 1 _
  obtain ⟨prg, hlen, hfool⟩ :=
    @chlt19_second_level_prg_theorem m (ac0L1Level2Nat d w S m) invEps hb heps hSpec
  refine ⟨prg, hlen, fun C hd hw hS hm => ?_⟩
  exact hfool (f := fun x => boolToReal (C.eval x))
    (fun z => abs_boolToReal_le_one (C.eval z))
    (ac0_all_restrict_fourier_l1_level2_bound C hd hw hS hm)

end CHLTMainAndAC0

/-! ## Section 4: Explicitly Open `AC⁰[⊕]` Conjecture & Concrete `decide` Witnesses -/

section AC0ParityFrontierAndWitnesses

/-- Bounded-depth `AC⁰[⊕]` formulas on `m` Boolean variables: unbounded fan-in `or`, `and`,
and `parity` (XOR) gates over literals. -/
inductive AC0ParityFormula (m : Nat) : Type
  | const : Bool → AC0ParityFormula m
  | lit : Fin m → Bool → AC0ParityFormula m
  | or : List (AC0ParityFormula m) → AC0ParityFormula m
  | and : List (AC0ParityFormula m) → AC0ParityFormula m
  | parity : List (AC0ParityFormula m) → AC0ParityFormula m

mutual
  /-- Evaluate an `AC0ParityFormula m` on `x : Fin m → Bool`. -/
  def AC0ParityFormula.eval {m : Nat} : AC0ParityFormula m → (Fin m → Bool) → Bool
    | .const b, _ => b
    | .lit i neg, x => if neg then !(x i) else x i
    | .or cs, x => AC0ParityFormula.evalAny cs x
    | .and cs, x => AC0ParityFormula.evalAll cs x
    | .parity cs, x => AC0ParityFormula.evalXor cs x

  /-- Evaluate a disjunctive fan-in list of `AC0ParityFormula m` nodes. -/
  def AC0ParityFormula.evalAny {m : Nat} : List (AC0ParityFormula m) → (Fin m → Bool) → Bool
    | [], _ => false
    | c :: cs, x => c.eval x || AC0ParityFormula.evalAny cs x

  /-- Evaluate a conjunctive fan-in list of `AC0ParityFormula m` nodes. -/
  def AC0ParityFormula.evalAll {m : Nat} : List (AC0ParityFormula m) → (Fin m → Bool) → Bool
    | [], _ => true
    | c :: cs, x => c.eval x && AC0ParityFormula.evalAll cs x

  /-- Evaluate an XOR fan-in list of `AC0ParityFormula m` nodes. -/
  def AC0ParityFormula.evalXor {m : Nat} : List (AC0ParityFormula m) → (Fin m → Bool) → Bool
    | [], _ => false
    | c :: cs, x => Bool.xor (c.eval x) (AC0ParityFormula.evalXor cs x)
end

mutual
  /-- Alternating depth of an `AC0ParityFormula m`. -/
  def AC0ParityFormula.depth {m : Nat} : AC0ParityFormula m → Nat
    | .const _ => 0
    | .lit _ _ => 0
    | .or cs => 1 + AC0ParityFormula.depthList cs
    | .and cs => 1 + AC0ParityFormula.depthList cs
    | .parity cs => 1 + AC0ParityFormula.depthList cs

  /-- Maximum depth over a list of `AC0ParityFormula m` children. -/
  def AC0ParityFormula.depthList {m : Nat} : List (AC0ParityFormula m) → Nat
    | [] => 0
    | c :: cs => max c.depth (AC0ParityFormula.depthList cs)
end

mutual
  /-- Number of internal gates in an `AC0ParityFormula m` (`const`/`lit` have `0`). -/
  def AC0ParityFormula.gateCount {m : Nat} : AC0ParityFormula m → Nat
    | .const _ => 0
    | .lit _ _ => 0
    | .or cs => 1 + AC0ParityFormula.gateCountList cs
    | .and cs => 1 + AC0ParityFormula.gateCountList cs
    | .parity cs => 1 + AC0ParityFormula.gateCountList cs

  /-- Sum of internal gates over a list of `AC0ParityFormula m` children. -/
  def AC0ParityFormula.gateCountList {m : Nat} : List (AC0ParityFormula m) → Nat
    | [] => 0
    | c :: cs => c.gateCount + AC0ParityFormula.gateCountList cs
end

mutual
  /-- Apply a partial restriction `ρ : Fin m → Option Bool` to an `AC0ParityFormula m`. -/
  def AC0ParityFormula.restrict {m : Nat} (ρ : Fin m → Option Bool) :
      AC0ParityFormula m → AC0ParityFormula m
    | .const b => .const b
    | .lit i neg =>
        match ρ i with
        | none => .lit i neg
        | some b => .const (if neg then !b else b)
    | .or cs => .or (AC0ParityFormula.restrictList ρ cs)
    | .and cs => .and (AC0ParityFormula.restrictList ρ cs)
    | .parity cs => .parity (AC0ParityFormula.restrictList ρ cs)

  /-- Apply `AC0ParityFormula.restrict ρ` to a list of children. -/
  def AC0ParityFormula.restrictList {m : Nat} (ρ : Fin m → Option Bool) :
      List (AC0ParityFormula m) → List (AC0ParityFormula m)
    | [] => []
    | c :: cs => c.restrict ρ :: AC0ParityFormula.restrictList ρ cs
end

mutual
  /-- Exact evaluation semantics under `AC0ParityFormula.restrict`. -/
  theorem AC0ParityFormula.eval_restrict {m : Nat} (ρ : Fin m → Option Bool)
      (y : Fin m → Bool) :
      ∀ F : AC0ParityFormula m, (F.restrict ρ).eval y = F.eval (completeAssign ρ y)
    | .const _ => rfl
    | .lit i neg => by
        unfold AC0ParityFormula.restrict completeAssign
        cases hρ : ρ i with
        | none => simp [AC0ParityFormula.eval, hρ]
        | some b => simp [AC0ParityFormula.eval, hρ]
    | .or cs => AC0ParityFormula.evalAny_restrict ρ y cs
    | .and cs => AC0ParityFormula.evalAll_restrict ρ y cs
    | .parity cs => AC0ParityFormula.evalXor_restrict ρ y cs

  private theorem AC0ParityFormula.evalAny_restrict {m : Nat} (ρ : Fin m → Option Bool)
      (y : Fin m → Bool) :
      ∀ cs : List (AC0ParityFormula m),
        AC0ParityFormula.evalAny (AC0ParityFormula.restrictList ρ cs) y =
          AC0ParityFormula.evalAny cs (completeAssign ρ y)
    | [] => rfl
    | c :: cs => by
        simp only [AC0ParityFormula.restrictList, AC0ParityFormula.evalAny]
        rw [AC0ParityFormula.eval_restrict ρ y c, AC0ParityFormula.evalAny_restrict ρ y cs]

  private theorem AC0ParityFormula.evalAll_restrict {m : Nat} (ρ : Fin m → Option Bool)
      (y : Fin m → Bool) :
      ∀ cs : List (AC0ParityFormula m),
        AC0ParityFormula.evalAll (AC0ParityFormula.restrictList ρ cs) y =
          AC0ParityFormula.evalAll cs (completeAssign ρ y)
    | [] => rfl
    | c :: cs => by
        simp only [AC0ParityFormula.restrictList, AC0ParityFormula.evalAll]
        rw [AC0ParityFormula.eval_restrict ρ y c, AC0ParityFormula.evalAll_restrict ρ y cs]

  private theorem AC0ParityFormula.evalXor_restrict {m : Nat} (ρ : Fin m → Option Bool)
      (y : Fin m → Bool) :
      ∀ cs : List (AC0ParityFormula m),
        AC0ParityFormula.evalXor (AC0ParityFormula.restrictList ρ cs) y =
          AC0ParityFormula.evalXor cs (completeAssign ρ y)
    | [] => rfl
    | c :: cs => by
        simp only [AC0ParityFormula.restrictList, AC0ParityFormula.evalXor]
        rw [AC0ParityFormula.eval_restrict ρ y c, AC0ParityFormula.evalXor_restrict ρ y cs]
end

mutual
  /-- Restriction never increases `AC0ParityFormula.depth`. -/
  theorem AC0ParityFormula.depth_restrict_le {m : Nat} (ρ : Fin m → Option Bool) :
      ∀ F : AC0ParityFormula m, (F.restrict ρ).depth ≤ F.depth
    | .const _ => Nat.le_refl 0
    | .lit i _ => by
        unfold AC0ParityFormula.restrict
        cases ρ i <;> simp [AC0ParityFormula.depth]
    | .or cs => by
        simp only [AC0ParityFormula.restrict, AC0ParityFormula.depth]
        exact Nat.add_le_add_left (AC0ParityFormula.depthList_restrict_le ρ cs) 1
    | .and cs => by
        simp only [AC0ParityFormula.restrict, AC0ParityFormula.depth]
        exact Nat.add_le_add_left (AC0ParityFormula.depthList_restrict_le ρ cs) 1
    | .parity cs => by
        simp only [AC0ParityFormula.restrict, AC0ParityFormula.depth]
        exact Nat.add_le_add_left (AC0ParityFormula.depthList_restrict_le ρ cs) 1

  private theorem AC0ParityFormula.depthList_restrict_le {m : Nat} (ρ : Fin m → Option Bool) :
      ∀ cs : List (AC0ParityFormula m),
        AC0ParityFormula.depthList (AC0ParityFormula.restrictList ρ cs) ≤
          AC0ParityFormula.depthList cs
    | [] => Nat.le_refl 0
    | c :: cs => by
        simp only [AC0ParityFormula.restrictList, AC0ParityFormula.depthList]
        exact max_le_max (AC0ParityFormula.depth_restrict_le ρ c)
          (AC0ParityFormula.depthList_restrict_le ρ cs)
end

mutual
  /-- Restriction never increases `AC0ParityFormula.gateCount`. -/
  theorem AC0ParityFormula.gateCount_restrict_le {m : Nat} (ρ : Fin m → Option Bool) :
      ∀ F : AC0ParityFormula m, (F.restrict ρ).gateCount ≤ F.gateCount
    | .const _ => Nat.le_refl 0
    | .lit i _ => by
        unfold AC0ParityFormula.restrict
        cases ρ i <;> simp [AC0ParityFormula.gateCount]
    | .or cs => by
        simp only [AC0ParityFormula.restrict, AC0ParityFormula.gateCount]
        exact Nat.add_le_add_left (AC0ParityFormula.gateCountList_restrict_le ρ cs) 1
    | .and cs => by
        simp only [AC0ParityFormula.restrict, AC0ParityFormula.gateCount]
        exact Nat.add_le_add_left (AC0ParityFormula.gateCountList_restrict_le ρ cs) 1
    | .parity cs => by
        simp only [AC0ParityFormula.restrict, AC0ParityFormula.gateCount]
        exact Nat.add_le_add_left (AC0ParityFormula.gateCountList_restrict_le ρ cs) 1

  private theorem AC0ParityFormula.gateCountList_restrict_le {m : Nat} (ρ : Fin m → Option Bool) :
      ∀ cs : List (AC0ParityFormula m),
        AC0ParityFormula.gateCountList (AC0ParityFormula.restrictList ρ cs) ≤
          AC0ParityFormula.gateCountList cs
    | [] => Nat.le_refl 0
    | c :: cs => by
        simp only [AC0ParityFormula.restrictList, AC0ParityFormula.gateCountList]
        exact Nat.add_le_add (AC0ParityFormula.gateCount_restrict_le ρ c)
          (AC0ParityFormula.gateCountList_restrict_le ρ cs)
end

/-- **Open `CHLT '19` `AC⁰[⊕]` Second-Level Fourier Growth Conjecture (`AC0ParitySecondFourierConjecture`):**
Remains explicitly open in complexity theory: every depth-`d`, size-`S` `AC0ParityFormula m` has
second-level Fourier `L₁` weight bounded polylogarithmically in `m * S` (specifically, bounded by
`b(m, S)` for constants depending only on depth `d`). -/
def AC0ParitySecondFourierConjecture (d : Nat) (b : Nat → Nat → Nat) : Prop :=
  ∀ {m S : Nat} (F : AC0ParityFormula m),
    F.depth ≤ d → F.gateCount ≤ S → 1 ≤ b m S ∧
    fourierL1Level (fun x => boolToReal (F.eval x)) 2 ≤ (b m S : ℝ)

/-- **Conditional `AC⁰[⊕]` Polarizing-Walk PRG under `AC0ParitySecondFourierConjecture`
(`ac0_parity_prg_of_second_fourier_conjecture`):**
If `AC0ParitySecondFourierConjecture d b` holds (and `CHLTFractionalPRGSpec` holds), then
`AC⁰[⊕]` formulas of depth `≤ d` and size `≤ S` are `(1 / invEps)`-fooled with seed length
`O(b(m, S)² · invEps² · polylog(m · invEps))`. -/
theorem ac0_parity_prg_of_second_fourier_conjecture {d m S invEps : Nat}
    {b : Nat → Nat → Nat} (hConj : AC0ParitySecondFourierConjecture d b)
    (heps : 1 ≤ invEps)
    (hSpec : CHLTFractionalPRGSpec m (b m S) invEps) :
    ∃ prg : (Fin (chltSeedLen m (b m S) invEps) → Bool) → Fin m → Bool,
      chltSeedLen m (b m S) invEps ≤
        512 * (b m S) ^ 2 * invEps ^ 2 * (Nat.clog 2 (4 * m * invEps + 2) + 4) ^ 3 ∧
      ∀ F : AC0ParityFormula m, F.depth ≤ d → F.gateCount ≤ S →
        |distExpectR (unifDist (Fin (chltSeedLen m (b m S) invEps) → Bool))
              (fun seed => boolToReal (F.eval (prg seed))) -
            uniformExpect (fun x => boolToReal (F.eval x))| ≤ (1 : ℝ) / (invEps : ℝ) := by
  have hb1 : 1 ≤ b m S := (hConj (AC0ParityFormula.const false)
    (by simp [AC0ParityFormula.depth]) (by simp [AC0ParityFormula.gateCount])).1
  obtain ⟨prg, hlen, hfool⟩ :=
    @chlt19_second_level_prg_theorem m (b m S) invEps hb1 heps hSpec
  refine ⟨prg, hlen, fun F hd hS => ?_⟩
  refine hfool (f := fun x => boolToReal (F.eval x))
    (fun z => abs_boolToReal_le_one (F.eval z)) (fun ρ => ?_)
  have hfn : restrictFn (fun x => boolToReal (F.eval x)) ρ =
      fun y => boolToReal ((F.restrict ρ).eval y) := by
    funext y; unfold restrictFn; rw [AC0ParityFormula.eval_restrict ρ y F]
  rw [hfn]
  exact (hConj (F.restrict ρ) ((F.depth_restrict_le ρ).trans hd)
    ((F.gateCount_restrict_le ρ).trans hS)).2

/-- Integer-scaled fractional step witness for `1 - g/2 - g^2/16 ≥ √(1 - g)` on grid `[-1, 1]`. -/
def fracRadicalWitness (num denom : Int) : Bool :=
  let lhs := (16 * denom ^ 2 - 8 * denom * num - num ^ 2) ^ 2
  let rhs := 256 * denom ^ 4 - 256 * denom ^ 3 * num
  decide (rhs ≤ lhs)

/-- Concrete `decide` witnesses for `fracRadicalWitness` and `AC0ParityFormula` 3-bit XOR. -/
theorem chlt19_concrete_decide_witness :
    (∀ k : Fin 9, fracRadicalWitness (k.1 - 4 : Int) 4 = true) ∧
    (let f3 : AC0ParityFormula 3 :=
      .parity [.lit ⟨0, by decide⟩ false, .lit ⟨1, by decide⟩ false, .lit ⟨2, by decide⟩ false]
     f3.depth = 1 ∧ f3.gateCount = 1 ∧
     f3.eval (fun i => decide (i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2)) = true) := by
  decide

end AC0ParityFrontierAndWitnesses

end PNP.SecondFourierLevelPRGTheorem
