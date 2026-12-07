/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FL05ResourceDimensionAndCompEquivCore

/-!
# Fortnow–Lutz (2005) Sharpness Contrasts and Executable `decide` Witnesses

This module proves the three quantitative sharpness contrasts accompanying the Fortnow–Lutz
(2005) prediction-dimension correspondence (`doi:10.1016/j.jcss.2004.10.007`), together with
five finite executable `decide`-verified witnesses:

1. **Measure Zero Does NOT Force Dimension Zero (`fl05_measure_zero_positive_dim_contrast`):**
   Constructs the explicit half-density Cantor subset `HalfDensitySet := { S | ∀ k, S (2 * k) = false }`
   and proves unconditionally:
   - `HasMeasureZero .p HalfDensitySet` (`μ_p(X_{1/2}) = 0` via an explicit `p`-computable
     martingale growing as `(3 / 2) ^ k`),
   - `dim .p HalfDensitySet = 1 / 2` and `predRate .p HalfDensitySet = 1 / 2` (upper bound
     from `halfDensityPredictor` for all rational `r` with `r ^ 2 > 2`; sharp lower bound
     `dim .p (HalfDensitySet ∩ ClassE) = 1 / 2` by diagonalizing every `p`-computable `r`-gale
     with `r ^ 2 ≤ 2` via `halfAdvSeq`).
2. **Mixture Predictor Additive Overhead Sharpness (`fl05_mixture_predictor_one_bit_overhead`):**
   Proves that exact Bayesian `k`-way likelihood-weighted mixing (`mixPredictorList`) incurs
   exact multiplicative factor `1 / k` (`+ log₂ k` total log-loss bits, `O(1 / n) → 0`
   per-symbol overhead), whereas naive un-weighted probability averaging (`naiveAvgPredictor`)
   fails mixture dominance exponentially (`(2 / 3) ^ n → 0` on `0^n`).
3. **Dimension-`1` Saturation Sharpness (`fl05_uniform_predictor_rate_one`):**
   Proves that `uniformPredictor` (`π(w) = 1 / 2`) achieves exact likelihood `2 ^ (-n)`,
   cumulative log-loss `n`, and average log-loss rate `1` on every sequence, saturating the
   universal upper bound `dim Δ X ≤ 1` (`predRate Δ X ≤ 1`).
4. **Executable `decide` Witnesses (5 `decide`-verified theorems):**
   Exhaustive 3-bit verification of the exact martingale ↔ predictor bijection, `r = 3/2`
   gale conservation, Bayesian mixture dominance, adversary contraction, and naive-averaging
   failure.
-/

namespace PNP.FL05SharpnessAndWitnessTheorem

open PNP.FL05SGaleAndLogLossPredictorCore
open PNP.FL05ResourceDimensionAndCompEquivCore

/-! ## Section 1: Measure Zero with Exact Dimension `1/2` (`HalfDensitySet`) -/

/-- Explicit half-density Cantor subset: sequences whose even coordinates are identically `false`
and whose odd coordinates are unconstrained. -/
def HalfDensitySet : Set BitSeq :=
  { S : BitSeq | ∀ k : Nat, S (2 * k) = false }

/-- Half-density predictor: predicts `true` with probability `ε` (hence `false` with `1 - ε`)
at even prefix lengths and `1 / 2` at odd prefix lengths. -/
def halfDensityPredictor (ε : ℚ) (w : BinStr) : ℚ :=
  if w.length % 2 = 0 then ε else 1 / 2

/-- Concrete `O(1)` `WordProg` computing `halfDensityPredictor ε`. -/
def halfDensityPredictorProg (ε : ℚ) : WordProg :=
  .ifLe (.const (1 / 2)) .isEvenLen (.const ε) (.const (1 / 2))

/-- `halfDensityPredictorProg ε` computes `halfDensityPredictor ε` identically on every `w`. -/
theorem runWordProg_halfDensityPredictorProg (ε : ℚ) (w : BinStr) :
    runWordProg (halfDensityPredictorProg ε) w 0 = halfDensityPredictor ε w := by
  simp only [halfDensityPredictorProg, halfDensityPredictor, runWordProg]
  by_cases h : w.length % 2 = 0
  · simp [h]; norm_num
  · simp [h]

/-- `halfDensityPredictor ε` is `p`-computable (`InResource .p`). -/
theorem inResource_halfDensityPredictor (ε : ℚ) :
    InResource .p (halfDensityPredictor ε) := by
  refine ⟨halfDensityPredictorProg ε, 4, 0, runWordProg_halfDensityPredictorProg ε, fun w => ?_⟩
  simp only [halfDensityPredictorProg, stepCost, resourceBoundFn, Nat.pow_zero, Nat.mul_one]
  split_ifs <;> omega

/-- `halfDensityPredictor ε` is a valid predictor whenever `0 < ε < 1`. -/
theorem isValidPredictor_halfDensityPredictor {ε : ℚ} (h0 : 0 < ε) (h1 : ε < 1) :
    IsValidPredictor (halfDensityPredictor ε) := by
  intro w
  unfold halfDensityPredictor
  split_ifs
  · exact ⟨h0, h1⟩
  · norm_num

/-- Exact two-step growth of `rgaleOfPredictor r 1 (halfDensityPredictor ε)` along any
sequence `S ∈ HalfDensitySet`: every 2 bits multiply capital by `r ^ 2 * (1 - ε) / 2`. -/
theorem halfDensity_two_step_capital (r ε : ℚ) {S : BitSeq} (hS : S ∈ HalfDensitySet) (k : Nat) :
    rgaleOfPredictor r 1 (halfDensityPredictor ε) (prefixOf S (2 * k)) =
      (r ^ 2 * (1 - ε) / 2) ^ k := by
  induction k with
  | zero => simp [rgaleOfPredictor]
  | succ k ih =>
      have heq : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
      rw [heq]
      have hstep2 : rgaleOfPredictor r 1 (halfDensityPredictor ε) (prefixOf S (2 * k + 1 + 1)) =
          r * bitProb (halfDensityPredictor ε) (prefixOf S (2 * k + 1)) (S (2 * k + 1)) *
            rgaleOfPredictor r 1 (halfDensityPredictor ε) (prefixOf S (2 * k + 1)) := by
        rw [prefixOf_succ]
        unfold rgaleOfPredictor
        simp only [List.length_append, List.length_singleton, likelihood_append_singleton, pow_succ]
        ring
      have hstep1 : rgaleOfPredictor r 1 (halfDensityPredictor ε) (prefixOf S (2 * k + 1)) =
          r * bitProb (halfDensityPredictor ε) (prefixOf S (2 * k)) (S (2 * k)) *
            rgaleOfPredictor r 1 (halfDensityPredictor ε) (prefixOf S (2 * k)) := by
        rw [prefixOf_succ]
        unfold rgaleOfPredictor
        simp only [List.length_append, List.length_singleton, likelihood_append_singleton, pow_succ]
        ring
      have hodd : bitProb (halfDensityPredictor ε) (prefixOf S (2 * k + 1)) (S (2 * k + 1)) = 1 / 2 := by
        have hp : halfDensityPredictor ε (prefixOf S (2 * k + 1)) = 1 / 2 := by
          unfold halfDensityPredictor
          rw [prefixOf_length]
          simp
        cases S (2 * k + 1)
        · rw [bitProb_false, hp]; norm_num
        · rw [bitProb_true, hp]
      have heven : bitProb (halfDensityPredictor ε) (prefixOf S (2 * k)) (S (2 * k)) = 1 - ε := by
        rw [hS k, bitProb_false]
        unfold halfDensityPredictor
        rw [prefixOf_length]
        have hev : (2 * k) % 2 = 0 := by omega
        simp [hev]
      rw [hstep2, hstep1, hodd, heven, ih, pow_succ]
      ring

/-- `HalfDensitySet` has `p`-measure zero (`HasMeasureZero .p HalfDensitySet`). -/
theorem halfDensitySet_hasMeasureZero : HasMeasureZero .p HalfDensitySet := by
  set d : RGale := rgaleOfPredictor 2 1 (halfDensityPredictor (1 / 4))
  have hvalid : IsValidPredictor (halfDensityPredictor (1 / 4)) :=
    isValidPredictor_halfDensityPredictor (by norm_num) (by norm_num)
  refine ⟨d, (isPosRGale_rgaleOfPredictor (by norm_num) zero_lt_one hvalid).1.toIsRGale,
    inResource_rgaleOfPredictor 2 1 (inResource_halfDensityPredictor (1 / 4)), ?_⟩
  intro S hS M
  have hq : (1 : ℚ) < 3 / 2 := by norm_num
  obtain ⟨k, hk⟩ := exists_pow_gt_of_one_lt hq M
  refine ⟨2 * k, ?_⟩
  dsimp [d]
  rw [halfDensity_two_step_capital 2 (1 / 4) hS k]
  have hbase : (2 : ℚ) ^ 2 * (1 - 1 / 4) / 2 = 3 / 2 := by norm_num
  rw [hbase]
  exact hk

/-- Upper bound `dim .p HalfDensitySet ≤ 1 / 2`. -/
theorem dim_p_halfDensitySet_le_half : dim .p HalfDensitySet ≤ 1 / 2 := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hpow_lt : (2 : ℝ) ^ ((1 / 2 : ℝ)) < (2 : ℝ) ^ ((1 / 2 : ℝ) + δ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  obtain ⟨r, hr_gt, hr_lt⟩ := exists_rat_btwn hpow_lt
  have h1_lt_sqrt2 : (1 : ℝ) < (2 : ℝ) ^ ((1 / 2 : ℝ)) := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 1 / 2)
  have hr1R : (1 : ℝ) < (r : ℝ) := lt_trans h1_lt_sqrt2 hr_gt
  have hr1 : (1 : ℚ) < r := by exact_mod_cast hr1R
  have hr0 : (0 : ℚ) < r := lt_trans zero_lt_one hr1
  have hr2R : (2 : ℝ) < (r : ℝ) ^ 2 := by
    have hsq : ((2 : ℝ) ^ ((1 / 2 : ℝ))) ^ 2 = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hnonneg : (0 : ℝ) ≤ (2 : ℝ) ^ ((1 / 2 : ℝ)) := by positivity
    nlinarith
  have hr2 : (2 : ℚ) < r ^ 2 := by exact_mod_cast hr2R
  set ε : ℚ := (r ^ 2 - 2) / (2 * r ^ 2)
  have hr2_pos : (0 : ℚ) < r ^ 2 := by positivity
  have hε0 : 0 < ε := div_pos (by linarith) (by linarith)
  have hε1 : ε < 1 := by
    dsimp [ε]
    rw [div_lt_one (by linarith)]
    linarith
  have hvalid : IsValidPredictor (halfDensityPredictor ε) :=
    isValidPredictor_halfDensityPredictor hε0 hε1
  have hbase_gt : 1 < r ^ 2 * (1 - ε) / 2 := by
    dsimp [ε]
    have hne : r ^ 2 ≠ 0 := ne_of_gt hr2_pos
    have heq : r ^ 2 * (1 - (r ^ 2 - 2) / (2 * r ^ 2)) / 2 = (r ^ 2 + 2) / 4 := by
      field_simp; ring
    rw [heq]
    linarith
  have hmem : Real.logb 2 (r : ℝ) ∈ GaleDimSet .p HalfDensitySet := by
    refine ⟨r, rgaleOfPredictor r 1 (halfDensityPredictor ε), le_of_lt hr1, rfl,
      (isPosRGale_rgaleOfPredictor hr0 zero_lt_one hvalid).1.toIsRGale,
      inResource_rgaleOfPredictor r 1 (inResource_halfDensityPredictor ε), ?_⟩
    intro S hS M
    obtain ⟨k, hk⟩ := exists_pow_gt_of_one_lt hbase_gt M
    refine ⟨2 * k, ?_⟩
    rw [halfDensity_two_step_capital r ε hS k]
    exact hk
  have ⟨hGbdd, _⟩ := galeDimSet_bddBelow_and_nonempty .p HalfDensitySet
  have hlog_lt : Real.logb 2 (r : ℝ) < (1 / 2 : ℝ) + δ := by
    have h := (Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 2)
      (lt_trans zero_lt_one hr1R) (Real.rpow_pos_of_pos (by norm_num) ((1 / 2 : ℝ) + δ))).mpr hr_lt
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h
  exact le_trans (csInf_le hGbdd hmem) (le_of_lt hlog_lt)

/-- Sharp lower bound `1 / 2 ≤ dim .p (HalfDensitySet ∩ ClassE)` via half-density adversary
diagonalization (`halfAdvSeq`). -/
theorem half_le_dim_p_halfDensitySet_inter_E :
    (1 / 2 : ℝ) ≤ dim .p (HalfDensitySet ∩ ClassE) := by
  have ⟨_, hGne⟩ := galeDimSet_bddBelow_and_nonempty .p (HalfDensitySet ∩ ClassE)
  refine le_csInf hGne ?_
  rintro s ⟨r, d, hr1, rfl, hd, hres, hsuc⟩
  have hr0 : (0 : ℚ) < r := lt_of_lt_of_le zero_lt_one hr1
  have hmem : halfAdvSeq d ∈ HalfDensitySet ∩ ClassE :=
    ⟨halfAdvSeq_even d, halfAdvSeq_inE_of_inResource_p hres⟩
  have hr2_gt : (2 : ℚ) < r ^ 2 := by
    by_contra hle
    exact halfAdvSeq_not_succeeds (le_of_lt hr0) (not_lt.mp hle) hd (hsuc (halfAdvSeq d) hmem)
  have hr2R : (2 : ℝ) < (r : ℝ) ^ 2 := by exact_mod_cast hr2_gt
  have hlog : Real.logb 2 (2 : ℝ) < Real.logb 2 ((r : ℝ) ^ 2) :=
    (Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 2) (by norm_num) (by positivity)).mpr hr2R
  rw [Real.logb_self_eq_one (by norm_num), Real.logb_pow] at hlog
  push_cast at hlog
  linarith

/-- **Sharpness Contrast 1 (`fl05_measure_zero_positive_dim_contrast`):**
`HalfDensitySet` has `p`-measure zero (`μ_p = 0`), yet exact `p`-dimension `1/2 > 0`, exact
`p`-prediction rate `1/2`, and even `dim_p(HalfDensitySet ∩ E) = 1/2`. -/
theorem fl05_measure_zero_positive_dim_contrast :
    HasMeasureZero .p HalfDensitySet ∧
      dim .p HalfDensitySet = 1 / 2 ∧
      predRate .p HalfDensitySet = 1 / 2 ∧
      dim .p (HalfDensitySet ∩ ClassE) = 1 / 2 := by
  have hlo := half_le_dim_p_halfDensitySet_inter_E
  have hhi := dim_p_halfDensitySet_le_half
  have hmono : dim .p (HalfDensitySet ∩ ClassE) ≤ dim .p HalfDensitySet :=
    dim_mono .p Set.inter_subset_left
  have hdim_eq : dim .p HalfDensitySet = 1 / 2 := le_antisymm hhi (le_trans hlo hmono)
  have hinter_eq : dim .p (HalfDensitySet ∩ ClassE) = 1 / 2 :=
    le_antisymm (le_trans hmono hhi) hlo
  refine ⟨halfDensitySet_hasMeasureZero, hdim_eq, ?_, hinter_eq⟩
  rw [← fl05_resource_dimension_eq_prediction, hdim_eq]

/-! ## Section 2: Mixture Predictor Additive Overhead vs. Naive Averaging Failure -/

/-- Exact `k`-way Bayesian mixture dominance and `log₂ k` cumulative log-loss overhead. -/
theorem cumLogLoss_mixPredictorList_le {ps : List Predictor} (hne : ps ≠ [])
    (hvalid : ∀ p ∈ ps, IsValidPredictor p) {p : Predictor} (hp : p ∈ ps) (w : BinStr) :
    likelihood p w / (ps.length : ℚ) ≤ likelihood (mixPredictorList ps) w ∧
      cumLogLoss (mixPredictorList ps) w ≤ cumLogLoss p w + Real.logb 2 (ps.length : ℝ) := by
  have hlen_pos : (0 : ℚ) < (ps.length : ℚ) :=
    Nat.cast_pos.mpr (List.length_pos_of_ne_nil hne)
  have hmem_le_sum : ∀ (l : List Predictor), p ∈ l → (∀ q ∈ l, 0 ≤ likelihood q w) →
      likelihood p w ≤ (l.map (fun q => likelihood q w)).sum := by
    intro l
    induction l with
    | nil => intro h; cases h
    | cons a as ih =>
        intro hmem hall
        simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hmem with rfl | htail
        · have hrest : 0 ≤ (as.map (fun q => likelihood q w)).sum := by
            apply List.sum_nonneg
            intro x hx
            rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
            exact hall q (List.mem_cons_of_mem _ hq)
          linarith
        · have ha := hall a (List.mem_cons_self ..)
          have hrec := ih htail (fun q hq => hall q (List.mem_cons_of_mem _ hq))
          linarith
  have hsum_ge : likelihood p w ≤ (ps.map (fun q => likelihood q w)).sum :=
    hmem_le_sum ps hp (fun q hq => le_of_lt (likelihood_pos_and_le_one (hvalid q hq) w).1)
  have hdom : likelihood p w / (ps.length : ℚ) ≤ likelihood (mixPredictorList ps) w := by
    rw [likelihood_mixPredictorList hne hvalid w]
    exact div_le_div_of_nonneg_right hsum_ge (le_of_lt hlen_pos)
  refine ⟨hdom, ?_⟩
  have hLp : (0 : ℝ) < (likelihood p w : ℝ) :=
    Rat.cast_pos.mpr (likelihood_pos_and_le_one (hvalid p hp) w).1
  have hlenR : (0 : ℝ) < (ps.length : ℝ) :=
    Nat.cast_pos.mpr (List.length_pos_of_ne_nil hne)
  have hLmix : (0 : ℝ) < (likelihood (mixPredictorList ps) w : ℝ) :=
    Rat.cast_pos.mpr (likelihood_pos_and_le_one (isValidPredictor_mixPredictorList hne hvalid) w).1
  have hdomR : (likelihood p w : ℝ) / (ps.length : ℝ) ≤ (likelihood (mixPredictorList ps) w : ℝ) := by
    exact_mod_cast hdom
  have hlog := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hLmix).mpr hdomR
  rw [Real.logb_div (ne_of_gt hLp) (ne_of_gt hlenR)] at hlog
  unfold cumLogLoss
  linarith

/-- Naive un-weighted probability averaging of two predictors: `(p₁ w + p₂ w) / 2`. -/
def naiveAvgPredictor (p₁ p₂ : Predictor) (w : BinStr) : ℚ :=
  (p₁ w + p₂ w) / 2

/-- Constant `1/4` predictor (predicts `false` with probability `3/4`). -/
def witnessPredA : Predictor := fun _ => 1 / 4

/-- Constant `3/4` predictor (predicts `true` with probability `3/4`). -/
def witnessPredB : Predictor := fun _ => 3 / 4

/-- On `0^n`, naive averaging of `1/4` and `3/4` decays exponentially relative to `1/4`:
for every rational factor `M`, there exists `n` with `M * L_{naive}(0^n) < L_{1/4}(0^n)`. -/
theorem fl05_naive_avg_predictor_fails_dominance :
    (∀ M : ℚ, ∃ n : Nat,
      M * likelihood (naiveAvgPredictor witnessPredA witnessPredB) (List.replicate n false) <
        likelihood witnessPredA (List.replicate n false)) := by
  have hnaive_eq : ∀ n : Nat,
      likelihood (naiveAvgPredictor witnessPredA witnessPredB) (List.replicate n false) =
        (1 / 2 : ℚ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [List.replicate_succ', likelihood_append_singleton, ih, pow_succ]
        have hp : bitProb (naiveAvgPredictor witnessPredA witnessPredB) (List.replicate n false) false = 1 / 2 := by
          unfold bitProb naiveAvgPredictor witnessPredA witnessPredB
          norm_num
        rw [hp]
  have hA_eq : ∀ n : Nat,
      likelihood witnessPredA (List.replicate n false) = (3 / 4 : ℚ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [List.replicate_succ', likelihood_append_singleton, ih, pow_succ]
        have hp : bitProb witnessPredA (List.replicate n false) false = 3 / 4 := by
          unfold bitProb witnessPredA
          norm_num
        rw [hp]
  intro M
  obtain ⟨n, hn⟩ := exists_pow_gt_of_one_lt (show (1 : ℚ) < 3 / 2 by norm_num) M
  refine ⟨n, ?_⟩
  rw [hnaive_eq n, hA_eq n]
  have hpos : (0 : ℚ) < (1 / 2 : ℚ) ^ n := by positivity
  have hmul : M * (1 / 2 : ℚ) ^ n < (3 / 2 : ℚ) ^ n * (1 / 2 : ℚ) ^ n :=
    mul_lt_mul_of_pos_right hn hpos
  have hprod : (3 / 2 : ℚ) ^ n * (1 / 2 : ℚ) ^ n = (3 / 4 : ℚ) ^ n := by
    rw [← mul_pow]; norm_num
  linarith

/-- **Sharpness Contrast 2 (`fl05_mixture_predictor_one_bit_overhead`):**
Combining `k` valid predictors via likelihood-weighted Bayesian mixing incurs at most
`+ log₂ k` total log-loss bits (`+ 1` bit for `k = 2`, hence `≤ 1 / n` per symbol), while
naive probability averaging loses an exponential factor `(3 / 2) ^ n` on `0^n`. -/
theorem fl05_mixture_predictor_one_bit_overhead :
    (∀ (p₁ p₂ : Predictor), IsValidPredictor p₁ → IsValidPredictor p₂ →
      ∀ (S : BitSeq) (n : Nat), 0 < n →
        avgLogLoss (mixPredictor p₁ p₂) S n ≤
          min (avgLogLoss p₁ S n) (avgLogLoss p₂ S n) + 1 / (n : ℝ)) ∧
    (∀ (ps : List Predictor), ps ≠ [] → (∀ p ∈ ps, IsValidPredictor p) →
      ∀ p ∈ ps, ∀ w : BinStr,
        likelihood p w / (ps.length : ℚ) ≤ likelihood (mixPredictorList ps) w ∧
          cumLogLoss (mixPredictorList ps) w ≤ cumLogLoss p w + Real.logb 2 (ps.length : ℝ)) ∧
    (∀ M : ℚ, ∃ n : Nat,
      M * likelihood (naiveAvgPredictor witnessPredA witnessPredB) (List.replicate n false) <
        likelihood witnessPredA (List.replicate n false)) := by
  refine ⟨fun p₁ p₂ h₁ h₂ S n hn => ?_,
    fun ps hne hvalid p hp w => cumLogLoss_mixPredictorList_le hne hvalid hp w,
    fl05_naive_avg_predictor_fails_dominance⟩
  have hcum := cumLogLoss_mixPredictor_le h₁ h₂ (prefixOf S n)
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  unfold avgLogLoss
  rcases min_cases (cumLogLoss p₁ (prefixOf S n)) (cumLogLoss p₂ (prefixOf S n)) with ⟨hm, hle⟩ | ⟨hm, hle⟩
  · have hmin_div : min (cumLogLoss p₁ (prefixOf S n) / (n : ℝ))
        (cumLogLoss p₂ (prefixOf S n) / (n : ℝ)) = cumLogLoss p₁ (prefixOf S n) / (n : ℝ) :=
      min_eq_left (div_le_div_of_nonneg_right hle (le_of_lt hnR))
    rw [hm] at hcum
    rw [hmin_div, ← add_div]
    exact div_le_div_of_nonneg_right hcum (le_of_lt hnR)
  · have hmin_div : min (cumLogLoss p₁ (prefixOf S n) / (n : ℝ))
        (cumLogLoss p₂ (prefixOf S n) / (n : ℝ)) = cumLogLoss p₂ (prefixOf S n) / (n : ℝ) :=
      min_eq_right (div_le_div_of_nonneg_right (le_of_lt hle) (le_of_lt hnR))
    rw [hm] at hcum
    rw [hmin_div, ← add_div]
    exact div_le_div_of_nonneg_right hcum (le_of_lt hnR)

/-! ## Section 3: Dimension-`1` Saturation Sharpness -/

/-- **Sharpness Contrast 3 (`fl05_uniform_predictor_rate_one`):**
The uniform `1 / 2` predictor achieves exact likelihood `2 ^ (-|w|)`, cumulative log-loss `|w|`,
and average log-loss rate `1` on every sequence, saturating `dim Δ X ≤ 1` and `predRate Δ X ≤ 1`
universally across every resource class `Δ` and every Cantor subset `X`. -/
theorem fl05_uniform_predictor_rate_one :
    (∀ w : BinStr, likelihood uniformPredictor w = (1 / 2 : ℚ) ^ w.length ∧
      cumLogLoss uniformPredictor w = (w.length : ℝ)) ∧
    (∀ (S : BitSeq) (n : Nat), 0 < n → avgLogLoss uniformPredictor S n = 1) ∧
    (∀ (Δ : ResourceClass) (X : Set BitSeq), dim Δ X ≤ 1 ∧ predRate Δ X ≤ 1) := by
  refine ⟨fun w => ⟨likelihood_uniformPredictor w, cumLogLoss_uniformPredictor w⟩,
    fun S n hn => avgLogLoss_uniformPredictor S hn,
    fun Δ X => ?_⟩
  have h := (dim_bounds Δ X).2
  rw [← fl05_resource_dimension_eq_prediction Δ X]
  exact ⟨h, h⟩

/-! ## Section 4: Five Executable `decide`-Verified Finite Witnesses -/

/-- Kernel-reducible non-negative rational fraction `num / den` (`den > 0` by convention)
supporting instant `by decide` verification without `Rat.normalize` well-founded recursion. -/
structure QFrac where
  -- Non-negative numerator.
  num : Nat
  -- Positive denominator.
  den : Nat
  deriving DecidableEq

/-- Exact rational value `(f.num : ℚ) / (f.den : ℚ)` of a `QFrac`. -/
def QFrac.toRat (f : QFrac) : ℚ :=
  (f.num : ℚ) / (f.den : ℚ)

/-- Exact cross-multiplied equality test on `QFrac`. -/
def QFrac.eqB (a b : QFrac) : Bool :=
  decide (a.num * b.den = b.num * a.den)

/-- Exact cross-multiplied `≤` test on `QFrac`. -/
def QFrac.leB (a b : QFrac) : Bool :=
  decide (a.num * b.den ≤ b.num * a.den)

/-- Exact cross-multiplied `<` test on `QFrac`. -/
def QFrac.ltB (a b : QFrac) : Bool :=
  decide (a.num * b.den < b.num * a.den)

/-- Exact addition on `QFrac`. -/
def QFrac.add (a b : QFrac) : QFrac :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den⟩

/-- Exact multiplication on `QFrac`. -/
def QFrac.mul (a b : QFrac) : QFrac :=
  ⟨a.num * b.num, a.den * b.den⟩

/-- Exact division on `QFrac` (for positive `b`). -/
def QFrac.div (a b : QFrac) : QFrac :=
  ⟨a.num * b.den, a.den * b.num⟩

/-- Exact complement `1 - a` on `QFrac` (for `a ≤ 1`). -/
def QFrac.oneSub (a : QFrac) : QFrac :=
  ⟨a.den - a.num, a.den⟩

/-- Exact natural-number power `a ^ n` on `QFrac`. -/
def QFrac.pow (a : QFrac) (n : Nat) : QFrac :=
  ⟨a.num ^ n, a.den ^ n⟩

/-- Exact maximum of two `QFrac` values. -/
def QFrac.maxF (a b : QFrac) : QFrac :=
  if QFrac.leB a b then b else a

/-- Exact `QFrac` sum of a list. -/
def QFrac.sumList : List QFrac → QFrac
  | [] => ⟨0, 1⟩
  | x :: xs => QFrac.add x (QFrac.sumList xs)

/-- Soundness of `QFrac.eqB`: for positive denominators, `eqB a b = true ↔ a.toRat = b.toRat`. -/
theorem QFrac.toRat_eq_of_eqB {a b : QFrac} (ha : 0 < a.den) (hb : 0 < b.den)
    (h : QFrac.eqB a b = true) : a.toRat = b.toRat := by
  have heq : a.num * b.den = b.num * a.den := of_decide_eq_true h
  unfold QFrac.toRat
  have haQ : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha)
  have hbQ : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)
  rw [div_eq_div_iff haQ hbQ]
  exact_mod_cast heq

/-- Soundness of `QFrac.leB`: for positive denominators, `leB a b = true → a.toRat ≤ b.toRat`. -/
theorem QFrac.toRat_le_of_leB {a b : QFrac} (ha : 0 < a.den) (hb : 0 < b.den)
    (h : QFrac.leB a b = true) : a.toRat ≤ b.toRat := by
  have hle : a.num * b.den ≤ b.num * a.den := of_decide_eq_true h
  unfold QFrac.toRat
  have haQ : (0 : ℚ) < (a.den : ℚ) := Nat.cast_pos.mpr ha
  have hbQ : (0 : ℚ) < (b.den : ℚ) := Nat.cast_pos.mpr hb
  rw [div_le_div_iff₀ haQ hbQ]
  exact_mod_cast hle

/-- Soundness of `QFrac.ltB`: for positive denominators, `ltB a b = true → a.toRat < b.toRat`. -/
theorem QFrac.toRat_lt_of_ltB {a b : QFrac} (ha : 0 < a.den) (hb : 0 < b.den)
    (h : QFrac.ltB a b = true) : a.toRat < b.toRat := by
  have hlt : a.num * b.den < b.num * a.den := of_decide_eq_true h
  unfold QFrac.toRat
  have haQ : (0 : ℚ) < (a.den : ℚ) := Nat.cast_pos.mpr ha
  have hbQ : (0 : ℚ) < (b.den : ℚ) := Nat.cast_pos.mpr hb
  rw [div_lt_div_iff₀ haQ hbQ]
  exact_mod_cast hlt

/-- Executable `QFrac` bit probability for predictor `πF`. -/
def bitProbF (πF : BinStr → QFrac) (w : BinStr) (b : Bool) : QFrac :=
  if b then πF w else QFrac.oneSub (πF w)

/-- Executable prefix-threaded `QFrac` likelihood helper. -/
def likelihoodAuxF (πF : BinStr → QFrac) : BinStr → BinStr → QFrac
  | _, [] => ⟨1, 1⟩
  | pref, b :: rest => QFrac.mul (bitProbF πF pref b) (likelihoodAuxF πF (pref ++ [b]) rest)

/-- Executable `QFrac` multiplicative likelihood `L_{πF}(w)`. -/
def likelihoodF (πF : BinStr → QFrac) (w : BinStr) : QFrac :=
  likelihoodAuxF πF [] w

/-- Executable `QFrac` `r`-gale induced by predictor `πF`. -/
def rgaleOfPredictorF (r c₀ : QFrac) (πF : BinStr → QFrac) (w : BinStr) : QFrac :=
  QFrac.mul (QFrac.mul c₀ (QFrac.pow r w.length)) (likelihoodF πF w)

/-- Executable `QFrac` predictor extracted from positive `r`-gale `dF`. -/
def predictorOfPosRGaleF (r : QFrac) (dF : BinStr → QFrac) (w : BinStr) : QFrac :=
  QFrac.div (dF (w ++ [true])) (QFrac.mul r (dF w))

/-- Executable `QFrac` Bayesian mixture of two predictors. -/
def mixPredictorF (p₁ p₂ : BinStr → QFrac) (w : BinStr) : QFrac :=
  QFrac.div
    (QFrac.add (QFrac.mul (likelihoodF p₁ w) (p₁ w)) (QFrac.mul (likelihoodF p₂ w) (p₂ w)))
    (QFrac.add (likelihoodF p₁ w) (likelihoodF p₂ w))

/-- Executable `QFrac` greedy adversary bit choice. -/
def advBitF (dF : BinStr → QFrac) (w : BinStr) : Bool :=
  if QFrac.leB (dF (w ++ [false])) (dF (w ++ [true])) then false else true

/-- Concrete biased alternating rational predictor for 3-bit `decide` verification:
predicts `3 / 4` at even lengths and `1 / 3` at odd lengths. -/
def witnessPred3F (w : BinStr) : QFrac :=
  if w.length % 2 = 0 then ⟨3, 4⟩ else ⟨1, 3⟩

/-- Concrete `QFrac` martingale (`r = 2`, `c₀ = 1`) induced by `witnessPred3F`. -/
def witnessMart3F : BinStr → QFrac :=
  rgaleOfPredictorF ⟨2, 1⟩ ⟨1, 1⟩ witnessPred3F

/-- Concrete `QFrac` `r = 3 / 2` gale (`c₀ = 5`) induced by `witnessPred3F`. -/
def witnessRGale32F : BinStr → QFrac :=
  rgaleOfPredictorF ⟨3, 2⟩ ⟨5, 1⟩ witnessPred3F

/-- Concrete `QFrac` constant `1 / 4` predictor. -/
def witnessPredAF : BinStr → QFrac := fun _ => ⟨1, 4⟩

/-- Concrete `QFrac` constant `3 / 4` predictor. -/
def witnessPredBF : BinStr → QFrac := fun _ => ⟨3, 4⟩

/-- Concrete `QFrac` naive unweighted average of `1 / 4` and `3 / 4` (`= 1 / 2`). -/
def witnessNaiveAvgF : BinStr → QFrac :=
  fun w => QFrac.div (QFrac.add (witnessPredAF w) (witnessPredBF w)) ⟨2, 1⟩

/-- **Witness 1 (`decide`):** Exact martingale ↔ predictor bijection
`d w = d [] * 2 ^ |w| * likelihood (predictorOfPosRGale 2 d) w` verified exhaustively across
all `8` 3-bit strings, plus exact martingale conservation at lengths `0, 1, 2`. -/
theorem fl05_witness_martingale_predictor_bijection_3bit :
    (allWords 3).all (fun w =>
      QFrac.eqB (witnessMart3F w)
        (QFrac.mul (QFrac.mul (witnessMart3F []) (QFrac.pow ⟨2, 1⟩ w.length))
          (likelihoodF (predictorOfPosRGaleF ⟨2, 1⟩ witnessMart3F) w))) = true ∧
    (allWords 0 ++ allWords 1 ++ allWords 2).all (fun w =>
      QFrac.eqB (QFrac.add (witnessMart3F (w ++ [false])) (witnessMart3F (w ++ [true])))
        (QFrac.mul ⟨2, 1⟩ (witnessMart3F w))) = true := by
  decide

/-- **Witness 2 (`decide`):** Exact `r`-gale level conservation
`∑_{w ∈ {0,1}^3} d(w) = (3 / 2) ^ 3 * d []` for `r = 3 / 2` and initial capital `5`,
paired with exact Kraft conservation `∑_{w ∈ {0,1}^3} L_π(w) = 1`. -/
theorem fl05_witness_rgale_conservation_3bit :
    QFrac.eqB (QFrac.sumList ((allWords 3).map witnessRGale32F))
      (QFrac.mul (QFrac.pow ⟨3, 2⟩ 3) (witnessRGale32F [])) = true ∧
    QFrac.eqB (QFrac.sumList ((allWords 3).map (likelihoodF witnessPred3F))) ⟨1, 1⟩ = true := by
  decide

/-- **Witness 3 (`decide`):** Exact Bayesian mixture predictor dominance
`L_{mix}(w) ≥ (1 / 2) * max(L_A(w), L_B(w))` verified exhaustively across all `8` 3-bit strings. -/
theorem fl05_witness_mixture_dominance_3bit :
    (allWords 3).all (fun w =>
      QFrac.leB
        (QFrac.mul ⟨1, 2⟩ (QFrac.maxF (likelihoodF witnessPredAF w) (likelihoodF witnessPredBF w)))
        (likelihoodF (mixPredictorF witnessPredAF witnessPredBF) w)) = true := by
  decide

/-- **Witness 4 (`decide`):** Exact greedy adversary diagonalization step choosing `b ∈ {false, true}`
with `d (w ++ [b]) ≤ (3 / 4) * d w < d w` across all strings of lengths `0, 1, 2` for `r = 3 / 2`. -/
theorem fl05_witness_adversary_step_3bit :
    (allWords 0 ++ allWords 1 ++ allWords 2).all (fun w =>
      QFrac.leB (witnessRGale32F (w ++ [advBitF witnessRGale32F w]))
        (QFrac.mul ⟨3, 4⟩ (witnessRGale32F w)) &&
      QFrac.ltB (witnessRGale32F (w ++ [advBitF witnessRGale32F w]))
        (witnessRGale32F w)) = true := by
  decide

/-- **Witness 5 (`decide`):** Concrete 3-bit counterexample where naive unweighted probability
averaging fails `1 / 2`-mixture dominance on `[false, false, false]`. -/
theorem fl05_witness_naive_avg_fails_3bit :
    QFrac.ltB (likelihoodF witnessNaiveAvgF [false, false, false])
      (QFrac.mul ⟨1, 2⟩ (likelihoodF witnessPredAF [false, false, false])) = true := by
  decide

/-- Exact `ℚ` soundness bridge for Witness 5: `(1/2)^3 < (1/2) * (3/4)^3` on `[false, false, false]`. -/
theorem fl05_witness_naive_avg_fails_3bit_rat :
    likelihood (naiveAvgPredictor witnessPredA witnessPredB) [false, false, false] <
      (1 / 2 : ℚ) * likelihood witnessPredA [false, false, false] := by
  have h1 : likelihood (naiveAvgPredictor witnessPredA witnessPredB) [false, false, false] = 1 / 8 := by
    simp [likelihood, likelihoodAux, bitProb, naiveAvgPredictor, witnessPredA, witnessPredB]
    norm_num
  have h2 : likelihood witnessPredA [false, false, false] = 27 / 64 := by
    simp [likelihood, likelihoodAux, bitProb, witnessPredA]
    norm_num
  rw [h1, h2]
  norm_num

end PNP.FL05SharpnessAndWitnessTheorem
