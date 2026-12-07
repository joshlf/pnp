/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Task Correlated Agreement & Endogenous-Effort Peer Prediction

This module formalizes two foundational multi-task peer-prediction mechanisms that defeat blind
constant-report collapse without knowing agents' prior beliefs over individual tasks:

1. **`Dasgupta–Ghosh '13` Endogenous-Effort Strong Truthfulness (`Section 1`):**
   - Formalizes Anirban Dasgupta and Arpita Ghosh, *"Crowdsourced judgement elicitation with
     endogenous proficiency"*, *WWW '13*, pp. 319–330 (2013), `doi:10.1145/2488388.2488417`.
   - Models binary multi-task crowdsourcing where each agent chooses an endogenous effort level
     `e ∈ [0, 1]` (or binary `e ∈ {0, 1}` at cost `c > 0`) together with a randomized reporting
     channel conditional on the observed signal.
   - Proves exact closed-form factorization of the cross-task correlation payment
     (`dg13_expected_payment_eq`), zero-payoff annihilation of blind shirking (`e = 0`) and
     constant reporting (`dg13_shirking_zero_payment`), endogenous-effort strong truthfulness
     above the effort threshold `2 λ Δ > c` (`dg13_endogenous_effort_strong_truthfulness`),
     and a negative-control separation showing that naive same-task output agreement strictly
     collapses to zero-effort constant reporting (`dg13_naive_agreement_collapses_to_shirking`).

2. **`Shnayder–Agarwal–Frongillo–Parkes '16` General `|S| ≥ 3` Multi-Task `CA` (`Section 2`):**
   - Formalizes Victor Shnayder, Arpit Agarwal, Rafael Frongillo, and David C. Parkes,
     *"Informed truthfulness in multi-task peer prediction"*, *EC '16*, pp. 179–196 (2016),
     `doi:10.1145/2940716.2940790`.
   - Defines general `k`-signal joint laws `JointSignalLaw k`, marginals, correlation matrix
     `Δ(i, j) = P(i, j) - p₁(i) p₂(j)` (with vanishing row/column sums), stochastic reporting
     strategies `StochStrategy k`, the two-task Correlated Agreement (`CA`) mechanism
     `caExpectedScore`, and the optimal sign score matrix `T = sign(Δ)` (along with its `{0, 1}`
     positive-indicator counterpart `T₀₁ = 1{Δ > 0}`).
   - Proves the two-task bonus-minus-penalty identity (`caExpectedScore_eq_same_sub_cross`),
     annihilation of arbitrary signal-independent strategies (`caExpectedScore_uninformed_left`,
     `caExpectedScore_uninformed_right`), **informed truthfulness** for every `k ≥ 1` and every
     bounded score matrix `|T| ≤ 1` (`safp16_informed_truthfulness`), strict separation over
     uninformed strategies whenever `Δ ≠ 0` (`safp16_strictly_beats_uninformed`), and strict
     unique best-response truthfulness under diagonally positive `Δ`
     (`safp16_strict_bne_diag_positive`).

3. **Certified `3×3` Witnesses & `C3-FM1` Cross-Task-Penalty Negative Control (`Section 3`):**
   - **Exhaustive `3×3` `729`-pair witness (`safp16_3x3_truthful_beats_all_729_pairs`):** on
     `P₃ₓ₃` (`1/5` diagonal, `1/15` off-diagonal), truthful reporting with `T = sign(Δ)` attains
     `8 / 15`, beating all `729` deterministic strategy pairs `(f, g) : (Fin 3 → Fin 3)²`
     (checked directly by the Lean kernel via integer-scaled `45 · Δ` arithmetic), achieving
     equality strictly on the `6` coordinated permutations while every constant strategy scores `0`.
   - **Full-support rank-`2` singular `3×3` witness (`safp16_rank2_det_zero_attains_one_third`):**
     on `P_rank2` (`[[1/3, 1/12, 1/12], [1/12, 1/12, 1/12], [1/12, 1/12, 1/12]]`), `det(P_rank2) = 0`
     (so determinant-based mechanisms vanish), yet `CA` attains exact positive score `1 / 3 > 0`.
   - **`C3-FM1` cross-task-penalty necessity witness (`c3_fm1_drop_cross_task_collapse_witness`):**
     dropping the cross-task penalty on `P₃ₓ₃` with `T₀₁ = 1{Δ > 0}` causes constant all-`0`
     reporting to score `1 > 3 / 5`, strictly outperforming truthful reporting.

## Prior-Art Attribution & Scope Deduction

- Credits `https://github.com/facebookresearch/atlas-lean`:
  - `MathlibExt/GameTheory/CorrelatedAgreement.lean` formalizes binary `2×2` correlated agreement
    from Feng–Yu–Chen (NeurIPS 2022). Our module strictly extends beyond binary `2×2` to
    `Dasgupta–Ghosh '13` endogenous-effort strong truthfulness and `SAFP '16` general `|S| ≥ 3`
    multi-task `CA` (`T = sign(Δ)`), including the `729`-pair `3×3` witness, singular rank-`2`
    witness, and cross-task penalty ablation.
  - `MathlibExt/GameTheory/BayesianTruthSerum.lean` formalizes `Prelec '04` Bayesian Truth Serum
    (`doi:10.1126/science.1102081`); `Prelec '04` BTS is **strictly excluded** here to avoid
    duplication.
- Credits `https://github.com/cslib-community/cslib-frontier` and
  `https://github.com/google-deepmind/formal-papers` for orthogonal game-theoretic and statistical
  libraries; neither mechanizes multi-task `CA` or endogenous-effort peer prediction.
-/

open scoped BigOperators Matrix

namespace PNP.MultiTaskCorrelatedAgreementCore

/-! ## Section 1: General `k`-Signal Joint Laws, Correlation Matrix, and `SAFP '16` `CA` -/

/-- A finite joint probability distribution over two agents' signals in `Fin k × Fin k`. -/
structure JointSignalLaw (k : ℕ) where
  -- Entry `prob i j` is the joint probability `P(S₁ = i, S₂ = j)`.
  prob : Fin k → Fin k → ℝ
  -- Every joint probability is nonnegative.
  nonneg : ∀ i j, 0 ≤ prob i j
  -- Joint probabilities sum to `1`.
  sum_eq_one : ∑ i : Fin k, ∑ j : Fin k, prob i j = 1

/-- First-agent marginal probability `p₁(i) = ∑_j P(i, j)`. -/
def marg1 {k : ℕ} (P : JointSignalLaw k) (i : Fin k) : ℝ :=
  ∑ j : Fin k, P.prob i j

/-- Second-agent marginal probability `p₂(j) = ∑_i P(i, j)`. -/
def marg2 {k : ℕ} (P : JointSignalLaw k) (j : Fin k) : ℝ :=
  ∑ i : Fin k, P.prob i j

/-- The first-agent marginal is nonnegative. -/
theorem marg1_nonneg {k : ℕ} (P : JointSignalLaw k) (i : Fin k) : 0 ≤ marg1 P i :=
  Finset.sum_nonneg fun j _ => P.nonneg i j

/-- The second-agent marginal is nonnegative. -/
theorem marg2_nonneg {k : ℕ} (P : JointSignalLaw k) (j : Fin k) : 0 ≤ marg2 P j :=
  Finset.sum_nonneg fun i _ => P.nonneg i j

/-- The first-agent marginal probabilities sum to `1`. -/
theorem sum_marg1 {k : ℕ} (P : JointSignalLaw k) : ∑ i : Fin k, marg1 P i = 1 :=
  P.sum_eq_one

/-- The second-agent marginal probabilities sum to `1`. -/
theorem sum_marg2 {k : ℕ} (P : JointSignalLaw k) : ∑ j : Fin k, marg2 P j = 1 := by
  unfold marg2
  rw [Finset.sum_comm]
  exact P.sum_eq_one

/-- The statistical correlation matrix `Δ(i, j) = P(i, j) - p₁(i) p₂(j)` of a joint signal law. -/
def deltaMatrix {k : ℕ} (P : JointSignalLaw k) (i j : Fin k) : ℝ :=
  P.prob i j - marg1 P i * marg2 P j

/-- Each row of `Δ` sums to `0`. -/
theorem sum_deltaMatrix_row {k : ℕ} (P : JointSignalLaw k) (i : Fin k) :
    ∑ j : Fin k, deltaMatrix P i j = 0 := by
  unfold deltaMatrix
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_marg2, mul_one]
  exact sub_self (marg1 P i)

/-- Each column of `Δ` sums to `0`. -/
theorem sum_deltaMatrix_col {k : ℕ} (P : JointSignalLaw k) (j : Fin k) :
    ∑ i : Fin k, deltaMatrix P i j = 0 := by
  unfold deltaMatrix
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_marg1, one_mul]
  exact sub_self (marg2 P j)

/-- The total sum of all entries of `Δ` is `0`. -/
theorem sum_deltaMatrix_all {k : ℕ} (P : JointSignalLaw k) :
    ∑ i : Fin k, ∑ j : Fin k, deltaMatrix P i j = 0 := by
  simp [sum_deltaMatrix_row]

/-- A stochastic (row-stochastic) reporting strategy `F : Fin k → Δ(Fin k)`. -/
structure StochStrategy (k : ℕ) where
  -- `map i r` is the probability of reporting `r` upon observing signal `i`.
  map : Fin k → Fin k → ℝ
  -- All transition probabilities are nonnegative.
  nonneg : ∀ i r, 0 ≤ map i r
  -- Each row sums to `1`.
  row_sum_one : ∀ i, ∑ r : Fin k, map i r = 1

/-- Embed a deterministic reporting function `f : Fin k → Fin k` as a stochastic strategy. -/
def detStrategy {k : ℕ} (f : Fin k → Fin k) : StochStrategy k where
  map i r := if r = f i then 1 else 0
  nonneg i r := by split_ifs <;> norm_num
  row_sum_one i := by simp

/-- The truthful reporting strategy `id : Fin k → Fin k`. -/
def truthfulStrategy (k : ℕ) : StochStrategy k :=
  detStrategy id

/-- The constant reporting strategy always outputting signal `c`. -/
def constStrategy {k : ℕ} (c : Fin k) : StochStrategy k :=
  detStrategy (fun _ => c)

/-- Predicate stating that a stochastic strategy ignores the agent's observed signal. -/
def IsUninformed {k : ℕ} (F : StochStrategy k) : Prop :=
  ∃ q : Fin k → ℝ, ∀ i r, F.map i r = q r

/-- Every constant strategy is uninformed. -/
theorem constStrategy_isUninformed {k : ℕ} (c : Fin k) : IsUninformed (constStrategy c) :=
  ⟨fun r => if r = c then 1 else 0, fun _ _ => rfl⟩

/-- Expected score matrix entry induced when agents observe `(i, j)` and apply `(F, G)`. -/
def expectedScoreEntry {k : ℕ} (T : Fin k → Fin k → ℝ)
    (F G : StochStrategy k) (i j : Fin k) : ℝ :=
  ∑ r : Fin k, ∑ s : Fin k, F.map i r * G.map j s * T r s

/-- For deterministic strategies `(f, g)`, `expectedScoreEntry` collapses to `T (f i) (g j)`. -/
theorem expectedScoreEntry_det {k : ℕ} (T : Fin k → Fin k → ℝ)
    (f g : Fin k → Fin k) (i j : Fin k) :
    expectedScoreEntry T (detStrategy f) (detStrategy g) i j = T (f i) (g j) := by
  unfold expectedScoreEntry detStrategy
  simp

/-- Same-task expected score under joint law `P`, score matrix `T`, and strategies `(F, G)`. -/
def sameTaskScore {k : ℕ} (P : JointSignalLaw k) (T : Fin k → Fin k → ℝ)
    (F G : StochStrategy k) : ℝ :=
  ∑ i : Fin k, ∑ j : Fin k, P.prob i j * expectedScoreEntry T F G i j

/-- Cross-task expected baseline under independent tasks `(p₁ ⊗ p₂)`. -/
def crossTaskScore {k : ℕ} (P : JointSignalLaw k) (T : Fin k → Fin k → ℝ)
    (F G : StochStrategy k) : ℝ :=
  ∑ i : Fin k, ∑ j : Fin k, (marg1 P i * marg2 P j) * expectedScoreEntry T F G i j

/-- Expected multi-task Correlated Agreement (`CA`) payment `∑_{i,j} Δ(i, j) E[T(F(i), G(j))]`. -/
def caExpectedScore {k : ℕ} (P : JointSignalLaw k) (T : Fin k → Fin k → ℝ)
    (F G : StochStrategy k) : ℝ :=
  ∑ i : Fin k, ∑ j : Fin k, deltaMatrix P i j * expectedScoreEntry T F G i j

/-- **Two-Task Identity:** `CA` expected score equals same-task bonus minus independent
cross-task baseline penalty. -/
theorem caExpectedScore_eq_same_sub_cross {k : ℕ} (P : JointSignalLaw k)
    (T : Fin k → Fin k → ℝ) (F G : StochStrategy k) :
    caExpectedScore P T F G = sameTaskScore P T F G - crossTaskScore P T F G := by
  unfold caExpectedScore sameTaskScore crossTaskScore deltaMatrix
  simp_rw [sub_mul, Finset.sum_sub_distrib]

/-- For deterministic strategies `(f, g)`, `caExpectedScore` simplifies to
`∑_{i,j} Δ(i, j) T(f i, g j)`. -/
theorem caExpectedScore_det {k : ℕ} (P : JointSignalLaw k) (T : Fin k → Fin k → ℝ)
    (f g : Fin k → Fin k) :
    caExpectedScore P T (detStrategy f) (detStrategy g) =
      ∑ i : Fin k, ∑ j : Fin k, deltaMatrix P i j * T (f i) (g j) := by
  unfold caExpectedScore
  simp [expectedScoreEntry_det]

/-- Any uninformed (signal-independent) strategy by Agent 1 yields exact expected `CA` score `0`. -/
theorem caExpectedScore_uninformed_left {k : ℕ} (P : JointSignalLaw k)
    (T : Fin k → Fin k → ℝ) {F : StochStrategy k} (hF : IsUninformed F)
    (G : StochStrategy k) :
    caExpectedScore P T F G = 0 := by
  rcases hF with ⟨q, hq⟩
  have hentry : ∀ i j, expectedScoreEntry T F G i j =
      ∑ r : Fin k, ∑ s : Fin k, q r * G.map j s * T r s := by
    intro i j
    unfold expectedScoreEntry
    simp [hq]
  unfold caExpectedScore
  simp_rw [hentry]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.sum_mul, sum_deltaMatrix_col, zero_mul]

/-- Any uninformed (signal-independent) strategy by Agent 2 yields exact expected `CA` score `0`. -/
theorem caExpectedScore_uninformed_right {k : ℕ} (P : JointSignalLaw k)
    (T : Fin k → Fin k → ℝ) (F : StochStrategy k) {G : StochStrategy k}
    (hG : IsUninformed G) :
    caExpectedScore P T F G = 0 := by
  rcases hG with ⟨q, hq⟩
  have hentry : ∀ i j, expectedScoreEntry T F G i j =
      ∑ r : Fin k, ∑ s : Fin k, F.map i r * q s * T r s := by
    intro i j
    unfold expectedScoreEntry
    simp [hq]
  unfold caExpectedScore
  simp_rw [hentry]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.sum_mul, sum_deltaMatrix_row, zero_mul]

/-- Constant reporting by either agent yields exact `CA` score `0`. -/
theorem caExpectedScore_const {k : ℕ} (P : JointSignalLaw k) (T : Fin k → Fin k → ℝ)
    (c : Fin k) (F G : StochStrategy k) :
    caExpectedScore P T (constStrategy c) G = 0 ∧
      caExpectedScore P T F (constStrategy c) = 0 :=
  ⟨caExpectedScore_uninformed_left P T (constStrategy_isUninformed c) G,
   caExpectedScore_uninformed_right P T F (constStrategy_isUninformed c)⟩

/-- Optimal `SAFP '16` sign score matrix `T(i, j) = sign(Δ(i, j)) ∈ {-1, 0, 1}`. -/
noncomputable def signScoreMatrix {k : ℕ} (P : JointSignalLaw k) (i j : Fin k) : ℝ :=
  if 0 < deltaMatrix P i j then 1 else if deltaMatrix P i j < 0 then -1 else 0

/-- Positive-indicator score matrix `T₀₁(i, j) = 1{Δ(i, j) > 0} ∈ {0, 1}`. -/
noncomputable def posIndScoreMatrix {k : ℕ} (P : JointSignalLaw k) (i j : Fin k) : ℝ :=
  if 0 < deltaMatrix P i j then 1 else 0

/-- Every entry of `signScoreMatrix P` satisfies `|T(i, j)| ≤ 1`. -/
theorem abs_signScoreMatrix_le_one {k : ℕ} (P : JointSignalLaw k) (i j : Fin k) :
    |signScoreMatrix P i j| ≤ 1 := by
  unfold signScoreMatrix
  split_ifs <;> norm_num

/-- Multiplying `Δ(i, j)` by `signScoreMatrix P i j` recovers `|Δ(i, j)|`. -/
theorem deltaMatrix_mul_signScoreMatrix {k : ℕ} (P : JointSignalLaw k) (i j : Fin k) :
    deltaMatrix P i j * signScoreMatrix P i j = |deltaMatrix P i j| := by
  unfold signScoreMatrix
  split_ifs with hpos hneg
  · rw [mul_one, abs_of_pos hpos]
  · rw [mul_neg_one, abs_of_neg hneg]
  · have hzero : deltaMatrix P i j = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
    simp [hzero]

/-- Truthful reporting under `T = sign(Δ)` attains exact `ℓ₁` correlation mass `∑_{i,j} |Δ(i, j)|`. -/
theorem caExpectedScore_truthful_sign {k : ℕ} (P : JointSignalLaw k) :
    caExpectedScore P (signScoreMatrix P) (truthfulStrategy k) (truthfulStrategy k) =
      ∑ i : Fin k, ∑ j : Fin k, |deltaMatrix P i j| := by
  unfold truthfulStrategy
  rw [caExpectedScore_det]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact deltaMatrix_mul_signScoreMatrix P i j

/-- Because `∑ Δ = 0`, `∑ |Δ| = 2 ∑ max(Δ, 0)` relates `T = sign(Δ)` to `T₀₁ = 1{Δ > 0}`. -/
theorem sum_abs_deltaMatrix_eq_two_mul_posInd {k : ℕ} (P : JointSignalLaw k) :
    ∑ i : Fin k, ∑ j : Fin k, |deltaMatrix P i j| =
      2 * caExpectedScore P (posIndScoreMatrix P) (truthfulStrategy k) (truthfulStrategy k) := by
  unfold truthfulStrategy
  rw [caExpectedScore_det]
  have hpoint : ∀ i j : Fin k,
      |deltaMatrix P i j| = 2 * (deltaMatrix P i j * posIndScoreMatrix P i j) -
        deltaMatrix P i j := by
    intro i j
    unfold posIndScoreMatrix
    split_ifs with hpos
    · rw [mul_one, abs_of_pos hpos]; ring
    · rw [mul_zero, mul_zero, zero_sub, abs_of_nonpos (not_lt.mp hpos)]
  calc
    ∑ i : Fin k, ∑ j : Fin k, |deltaMatrix P i j|
        = ∑ i : Fin k, ∑ j : Fin k,
            (2 * (deltaMatrix P i j * posIndScoreMatrix P i j) - deltaMatrix P i j) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hpoint i j
    _ = (∑ i : Fin k, ∑ j : Fin k, 2 * (deltaMatrix P i j * posIndScoreMatrix P i j)) -
          (∑ i : Fin k, ∑ j : Fin k, deltaMatrix P i j) := by
          simp_rw [Finset.sum_sub_distrib]
    _ = 2 * ∑ i : Fin k, ∑ j : Fin k, deltaMatrix P i j * posIndScoreMatrix P i j := by
          rw [sum_deltaMatrix_all, sub_zero]
          simp_rw [← Finset.mul_sum]

/-- For any score matrix `|T| ≤ 1` and stochastic strategies `(F, G)`, every induced score entry
lies in `[-1, 1]`. -/
theorem abs_expectedScoreEntry_le_one {k : ℕ} {T : Fin k → Fin k → ℝ}
    (hT : ∀ r s, |T r s| ≤ 1) (F G : StochStrategy k) (i j : Fin k) :
    |expectedScoreEntry T F G i j| ≤ 1 := by
  unfold expectedScoreEntry
  calc
    |∑ r : Fin k, ∑ s : Fin k, F.map i r * G.map j s * T r s|
        ≤ ∑ r : Fin k, |∑ s : Fin k, F.map i r * G.map j s * T r s| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r : Fin k, ∑ s : Fin k, |F.map i r * G.map j s * T r s| :=
          Finset.sum_le_sum fun r _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r : Fin k, ∑ s : Fin k, F.map i r * G.map j s := by
          refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (F.nonneg i r), abs_of_nonneg (G.nonneg j s)]
          have hmul := mul_le_mul_of_nonneg_left (hT r s)
            (mul_nonneg (F.nonneg i r) (G.nonneg j s))
          simpa using hmul
    _ = 1 := by
          simp_rw [← Finset.mul_sum, G.row_sum_one j, mul_one, F.row_sum_one i]

/-- **`SAFP '16` Informed Truthfulness Theorem (`doi:10.1145/2940716.2940790`):**
for every signal alphabet size `k`, every joint law `P`, every score matrix `T` with `|T| ≤ 1`,
and every pair of stochastic reporting strategies `(F, G)`, the expected `CA` score never exceeds
the truthful `T = sign(Δ)` score `∑_{i,j} |Δ(i, j)|`. -/
theorem safp16_informed_truthfulness {k : ℕ} (P : JointSignalLaw k)
    {T : Fin k → Fin k → ℝ} (hT : ∀ r s, |T r s| ≤ 1)
    (F G : StochStrategy k) :
    caExpectedScore P T F G ≤
      caExpectedScore P (signScoreMatrix P) (truthfulStrategy k) (truthfulStrategy k) := by
  rw [caExpectedScore_truthful_sign]
  unfold caExpectedScore
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have habs := abs_expectedScoreEntry_le_one hT F G i j
  calc
    deltaMatrix P i j * expectedScoreEntry T F G i j
        ≤ |deltaMatrix P i j * expectedScoreEntry T F G i j| := le_abs_self _
    _ = |deltaMatrix P i j| * |expectedScoreEntry T F G i j| := abs_mul _ _
    _ ≤ |deltaMatrix P i j| * 1 :=
          mul_le_mul_of_nonneg_left habs (abs_nonneg _)
    _ = |deltaMatrix P i j| := mul_one _

/-- **Strict Informed Truthfulness over Uninformed Strategies:** whenever signals are statistically
correlated (`∃ i j, Δ(i, j) ≠ 0`), truthful `CA` strictly beats every uninformed strategy. -/
theorem safp16_strictly_beats_uninformed {k : ℕ} (P : JointSignalLaw k)
    (hcorr : ∃ i j : Fin k, deltaMatrix P i j ≠ 0)
    {F : StochStrategy k} (hF : IsUninformed F) (G : StochStrategy k) :
    caExpectedScore P (signScoreMatrix P) F G <
      caExpectedScore P (signScoreMatrix P) (truthfulStrategy k) (truthfulStrategy k) := by
  rw [caExpectedScore_uninformed_left P (signScoreMatrix P) hF G, caExpectedScore_truthful_sign]
  rcases hcorr with ⟨i₀, j₀, hne⟩
  have hpos : 0 < |deltaMatrix P i₀ j₀| := abs_pos.mpr hne
  have hinner : |deltaMatrix P i₀ j₀| ≤ ∑ j : Fin k, |deltaMatrix P i₀ j| :=
    Finset.single_le_sum (f := fun j => |deltaMatrix P i₀ j|)
      (fun j _ => abs_nonneg (deltaMatrix P i₀ j)) (Finset.mem_univ j₀)
  have houter : (∑ j : Fin k, |deltaMatrix P i₀ j|) ≤
      ∑ i : Fin k, ∑ j : Fin k, |deltaMatrix P i j| :=
    Finset.single_le_sum (f := fun i => ∑ j : Fin k, |deltaMatrix P i j|)
      (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i₀)
  linarith

/-- **Strict Unilateral Truthfulness (`BNE`) under Diagonally Positive `Δ`:**
when `Δ(i, i) > 0` for all `i` and `Δ(i, j) < 0` for all `i ≠ j`, any stochastic deviation `F`
placing positive probability on a misreport `r ≠ i` strictly lowers Agent 1's expected `CA` score
against a truthful peer. -/
theorem safp16_strict_bne_diag_positive {k : ℕ} (P : JointSignalLaw k)
    (hdiag : ∀ i : Fin k, 0 < deltaMatrix P i i)
    (hoff : ∀ i j : Fin k, i ≠ j → deltaMatrix P i j < 0)
    (F : StochStrategy k) (hdev : ∃ i r : Fin k, r ≠ i ∧ 0 < F.map i r) :
    caExpectedScore P (signScoreMatrix P) F (truthfulStrategy k) <
      caExpectedScore P (signScoreMatrix P) (truthfulStrategy k) (truthfulStrategy k) := by
  rw [caExpectedScore_truthful_sign]
  unfold caExpectedScore
  rcases hdev with ⟨i₀, r₀, hne, hFpos⟩
  have hsign_off : ∀ i j : Fin k, i ≠ j → signScoreMatrix P i j = -1 := fun i j h => by
    unfold signScoreMatrix
    have hlt := hoff i j h
    have hnot : ¬ (0 < deltaMatrix P i j) := not_lt.mpr (le_of_lt hlt)
    simp [hnot, hlt]
  have hterm_le : ∀ i j : Fin k,
      deltaMatrix P i j * expectedScoreEntry (signScoreMatrix P) F (truthfulStrategy k) i j ≤
        |deltaMatrix P i j| := by
    intro i j
    have habs := abs_expectedScoreEntry_le_one (abs_signScoreMatrix_le_one P) F
      (truthfulStrategy k) i j
    calc
      deltaMatrix P i j * expectedScoreEntry (signScoreMatrix P) F (truthfulStrategy k) i j
          ≤ |deltaMatrix P i j *
              expectedScoreEntry (signScoreMatrix P) F (truthfulStrategy k) i j| := le_abs_self _
      _ = |deltaMatrix P i j| *
            |expectedScoreEntry (signScoreMatrix P) F (truthfulStrategy k) i j| := abs_mul _ _
      _ ≤ |deltaMatrix P i j| * 1 := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
      _ = |deltaMatrix P i j| := mul_one _
  have hentry_lt : expectedScoreEntry (signScoreMatrix P) F (truthfulStrategy k) i₀ i₀ < 1 := by
    unfold expectedScoreEntry truthfulStrategy detStrategy
    have hsimp :
        (∑ r : Fin k, ∑ s : Fin k,
            F.map i₀ r * (if s = id i₀ then (1 : ℝ) else 0) * signScoreMatrix P r s) =
          ∑ r : Fin k, F.map i₀ r * signScoreMatrix P r i₀ := by
      refine Finset.sum_congr rfl fun r _ => ?_
      simp
    rw [hsimp]
    have hle_each : ∀ r : Fin k, F.map i₀ r * signScoreMatrix P r i₀ ≤ F.map i₀ r := by
      intro r
      have hs : signScoreMatrix P r i₀ ≤ 1 := (abs_le.mp (abs_signScoreMatrix_le_one P r i₀)).2
      have := mul_le_mul_of_nonneg_left hs (F.nonneg i₀ r)
      simpa using this
    have hlt_r0 : F.map i₀ r₀ * signScoreMatrix P r₀ i₀ < F.map i₀ r₀ := by
      rw [hsign_off r₀ i₀ hne]
      linarith
    have hsum_lt : (∑ r : Fin k, F.map i₀ r * signScoreMatrix P r i₀) <
        ∑ r : Fin k, F.map i₀ r :=
      Finset.sum_lt_sum (fun r _ => hle_each r) ⟨r₀, Finset.mem_univ r₀, hlt_r0⟩
    rwa [F.row_sum_one i₀] at hsum_lt
  have hstrict_i0 :
      deltaMatrix P i₀ i₀ *
          expectedScoreEntry (signScoreMatrix P) F (truthfulStrategy k) i₀ i₀ <
        |deltaMatrix P i₀ i₀| := by
    rw [abs_of_pos (hdiag i₀)]
    have := mul_lt_mul_of_pos_left hentry_lt (hdiag i₀)
    simpa using this
  have hrow_lt :
      (∑ j : Fin k,
          deltaMatrix P i₀ j *
            expectedScoreEntry (signScoreMatrix P) F (truthfulStrategy k) i₀ j) <
        ∑ j : Fin k, |deltaMatrix P i₀ j| :=
    Finset.sum_lt_sum (fun j _ => hterm_le i₀ j) ⟨i₀, Finset.mem_univ i₀, hstrict_i0⟩
  exact Finset.sum_lt_sum
    (fun i _ => Finset.sum_le_sum fun j _ => hterm_le i j)
    ⟨i₀, Finset.mem_univ i₀, hrow_lt⟩

/-! ## Section 2: `Dasgupta–Ghosh '13` Endogenous-Effort Strong Truthfulness -/

/-- An endogenous-effort binary crowdsourcing strategy: effort `e ∈ [0, 1]` paired with a
conditional probability `a₀` (resp. `a₁`) of reporting `1` when observing signal `0` (resp. `1`).
At effort `e = 0`, the agent observes no informative signal (effectively mixing the joint law with
independent marginals in proportion `e`). -/
structure EndogEffortStrategy where
  -- Effort level `e ∈ [0, 1]`.
  effort : ℝ
  -- Probability of reporting `1` upon observing signal `0`.
  pReportOneOn0 : ℝ
  -- Probability of reporting `1` upon observing signal `1`.
  pReportOneOn1 : ℝ
  -- Effort lies in `[0, 1]`.
  effort_mem : 0 ≤ effort ∧ effort ≤ 1
  -- Conditional report probabilities lie in `[0, 1]`.
  p0_mem : 0 ≤ pReportOneOn0 ∧ pReportOneOn0 ≤ 1
  -- Conditional report probabilities lie in `[0, 1]`.
  p1_mem : 0 ≤ pReportOneOn1 ∧ pReportOneOn1 ≤ 1

/-- The full-effort truthful strategy (`e = 1, a₀ = 0, a₁ = 1`). -/
def dg13TruthfulEffort : EndogEffortStrategy where
  effort := 1
  pReportOneOn0 := 0
  pReportOneOn1 := 1
  effort_mem := ⟨by norm_num, le_rfl⟩
  p0_mem := ⟨le_rfl, by norm_num⟩
  p1_mem := ⟨by norm_num, le_rfl⟩

/-- Zero-effort blind constant reporting (`e = 0, a₀ = a₁ = q`). -/
def dg13BlindConst (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : EndogEffortStrategy where
  effort := 0
  pReportOneOn0 := q
  pReportOneOn1 := q
  effort_mem := ⟨le_rfl, by norm_num⟩
  p0_mem := ⟨hq0, hq1⟩
  p1_mem := ⟨hq0, hq1⟩

/-- Effective joint binary signal law under endogenous effort levels `(e₁, e₂) ∈ [0, 1]²`:
with probability `e₁ e₂` both agents exert effort and draw from the correlated law `P`; otherwise
at least one agent's signal is independent of the task, yielding product marginals `p₁ ⊗ p₂`. -/
def dg13EffectiveLaw (P : JointSignalLaw 2) (e₁ e₂ : ℝ)
    (he₁ : 0 ≤ e₁ ∧ e₁ ≤ 1) (he₂ : 0 ≤ e₂ ∧ e₂ ≤ 1) : JointSignalLaw 2 where
  prob i j := e₁ * e₂ * P.prob i j + (1 - e₁ * e₂) * (marg1 P i * marg2 P j)
  nonneg i j := by
    have hprod0 : 0 ≤ e₁ * e₂ := mul_nonneg he₁.1 he₂.1
    have hprod1 : e₁ * e₂ ≤ 1 := by nlinarith
    exact add_nonneg (mul_nonneg hprod0 (P.nonneg i j))
      (mul_nonneg (by linarith) (mul_nonneg (marg1_nonneg P i) (marg2_nonneg P j)))
  sum_eq_one := by
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [P.sum_eq_one]
    simp_rw [sum_marg2, mul_one, sum_marg1]
    ring

/-- The effective correlation matrix under effort `(e₁, e₂)` scales linearly as `e₁ e₂ Δ`. -/
theorem dg13EffectiveLaw_delta (P : JointSignalLaw 2) (e₁ e₂ : ℝ)
    (he₁ : 0 ≤ e₁ ∧ e₁ ≤ 1) (he₂ : 0 ≤ e₂ ∧ e₂ ≤ 1) (i j : Fin 2) :
    deltaMatrix (dg13EffectiveLaw P e₁ e₂ he₁ he₂) i j = e₁ * e₂ * deltaMatrix P i j := by
  have hm1 : marg1 (dg13EffectiveLaw P e₁ e₂ he₁ he₂) i = marg1 P i := by
    unfold marg1 dg13EffectiveLaw
    dsimp only
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, sum_marg2,
      mul_one]
    change e₁ * e₂ * marg1 P i + (1 - e₁ * e₂) * marg1 P i = marg1 P i
    ring
  have hm2 : marg2 (dg13EffectiveLaw P e₁ e₂ he₁ he₂) j = marg2 P j := by
    unfold marg2 dg13EffectiveLaw
    dsimp only
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, sum_marg1,
      one_mul]
    change e₁ * e₂ * marg2 P j + (1 - e₁ * e₂) * marg2 P j = marg2 P j
    ring
  unfold deltaMatrix
  rw [hm1, hm2]
  dsimp [dg13EffectiveLaw]
  ring

/-- Binary stochastic strategy induced by an `EndogEffortStrategy`. -/
def dg13ReportStrategy (s : EndogEffortStrategy) : StochStrategy 2 where
  map i r :=
    if i = 0 then (if r = 0 then 1 - s.pReportOneOn0 else s.pReportOneOn0)
    else (if r = 0 then 1 - s.pReportOneOn1 else s.pReportOneOn1)
  nonneg i r := by
    fin_cases i <;> fin_cases r <;> simp <;>
      linarith [s.p0_mem.1, s.p0_mem.2, s.p1_mem.1, s.p1_mem.2]
  row_sum_one i := by
    fin_cases i <;> simp [Fin.sum_univ_two]

/-- Binary identity agreement score matrix `I₂(r, s) = 1{r = s}` used by `Dasgupta–Ghosh '13`. -/
def dg13AgreeMatrix (r s : Fin 2) : ℝ :=
  if r = s then 1 else 0

/-- Expected `Dasgupta–Ghosh '13` multi-task correlation payment `E[1{R_A = R_B} - 1{R_A = R'_B}]`. -/
def dg13ExpectedPayment (P : JointSignalLaw 2) (s₁ s₂ : EndogEffortStrategy) : ℝ :=
  caExpectedScore (dg13EffectiveLaw P s₁.effort s₂.effort s₁.effort_mem s₂.effort_mem)
    dg13AgreeMatrix (dg13ReportStrategy s₁) (dg13ReportStrategy s₂)

/-- **`DG '13` Exact Factorization Identity:**
under binary joint law `P` with scalar correlation `Δ = Δ(1, 1) = P(1, 1) - p₁(1) p₂(1)`,
the expected `DG '13` payment factors exactly as
`2 · e₁ · e₂ · Δ · (a₁ - a₀) · (b₁ - b₀)`. -/
theorem dg13_expected_payment_eq (P : JointSignalLaw 2) (s₁ s₂ : EndogEffortStrategy) :
    dg13ExpectedPayment P s₁ s₂ =
      2 * s₁.effort * s₂.effort * deltaMatrix P 1 1 *
        (s₁.pReportOneOn1 - s₁.pReportOneOn0) * (s₂.pReportOneOn1 - s₂.pReportOneOn0) := by
  unfold dg13ExpectedPayment caExpectedScore expectedScoreEntry dg13AgreeMatrix dg13ReportStrategy
  simp_rw [dg13EffectiveLaw_delta]
  have hrow0 := sum_deltaMatrix_row P 0
  have hrow1 := sum_deltaMatrix_row P 1
  have hcol1 := sum_deltaMatrix_col P 1
  simp only [Fin.sum_univ_two] at hrow0 hrow1 hcol1 ⊢
  have h10 : deltaMatrix P 1 0 = -deltaMatrix P 1 1 := by linarith
  have h01 : deltaMatrix P 0 1 = -deltaMatrix P 1 1 := by linarith
  have h00 : deltaMatrix P 0 0 = deltaMatrix P 1 1 := by linarith
  simp only [h00, h01, h10]
  norm_num
  ring

/-- Shirking (`e₁ = 0` or `e₂ = 0`) or constant reporting (`a₁ = a₀` or `b₁ = b₀`) annihilates the
`DG '13` expected payment identically to `0`. -/
theorem dg13_shirking_zero_payment (P : JointSignalLaw 2) (s₁ s₂ : EndogEffortStrategy)
    (h : s₁.effort = 0 ∨ s₂.effort = 0 ∨
      s₁.pReportOneOn1 = s₁.pReportOneOn0 ∨ s₂.pReportOneOn1 = s₂.pReportOneOn0) :
    dg13ExpectedPayment P s₁ s₂ = 0 := by
  rw [dg13_expected_payment_eq]
  rcases h with h1 | h2 | h3 | h4
  · simp [h1]
  · simp [h2]
  · rw [h3, sub_self]; ring
  · rw [h4, sub_self]; ring

/-- Agent 1's net utility under linear bonus scaling `λ > 0` and effort cost `c(e) = c · e`. -/
def dg13Utility (P : JointSignalLaw 2) (lam c : ℝ)
    (s₁ s₂ : EndogEffortStrategy) : ℝ :=
  lam * dg13ExpectedPayment P s₁ s₂ - c * s₁.effort

/-- **`Dasgupta–Ghosh '13` Endogenous-Effort Strong Truthfulness (`doi:10.1145/2488388.2488417`):**
when signals are positively correlated (`Δ(1, 1) > 0`) and the bonus satisfies `2 λ Δ(1, 1) > c > 0`:
1. Full-effort truth-telling `(dg13TruthfulEffort, dg13TruthfulEffort)` attains strictly positive
   utility `2 λ Δ(1, 1) - c > 0`, strictly beating every zero-effort / blind constant strategy
   (which earns `0`);
2. `(dg13TruthfulEffort, dg13TruthfulEffort)` **globally maximizes** Agent 1's utility over ALL
   strategy profiles `(s₁, s₂)` (strong truthfulness: no alternative equilibrium can beat it);
3. Full-effort truth-telling is a **strict** best response over all strategies `s₁` with
   `s₁.effort < 1` or `s₁.pReportOneOn1 - s₁.pReportOneOn0 < 1` against a truthful peer; and
4. Every zero-effort blind constant strategy earns exact net utility `0`. -/
theorem dg13_endogenous_effort_strong_truthfulness (P : JointSignalLaw 2) {lam c : ℝ}
    (hΔ : 0 < deltaMatrix P 1 1) (hlam : 0 < lam)
    (hthresh : c < 2 * lam * deltaMatrix P 1 1) :
    (0 < dg13Utility P lam c dg13TruthfulEffort dg13TruthfulEffort) ∧
    (∀ s₁ s₂ : EndogEffortStrategy,
      dg13Utility P lam c s₁ s₂ ≤
        dg13Utility P lam c dg13TruthfulEffort dg13TruthfulEffort) ∧
    (∀ s₁ : EndogEffortStrategy,
      (s₁.effort < 1 ∨ s₁.pReportOneOn1 - s₁.pReportOneOn0 < 1) →
        dg13Utility P lam c s₁ dg13TruthfulEffort <
          dg13Utility P lam c dg13TruthfulEffort dg13TruthfulEffort) ∧
    (∀ q hq0 hq1 (s₂ : EndogEffortStrategy),
      dg13Utility P lam c (dg13BlindConst q hq0 hq1) s₂ = 0) := by
  have htruth : dg13Utility P lam c dg13TruthfulEffort dg13TruthfulEffort =
      2 * lam * deltaMatrix P 1 1 - c := by
    unfold dg13Utility dg13TruthfulEffort
    rw [dg13_expected_payment_eq]
    dsimp
    ring
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · intro s₁ s₂
    rw [htruth]
    unfold dg13Utility
    rw [dg13_expected_payment_eq]
    have hdiff1 : |s₁.pReportOneOn1 - s₁.pReportOneOn0| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [s₁.p0_mem.1, s₁.p0_mem.2, s₁.p1_mem.1, s₁.p1_mem.2]
    have hdiff2 : |s₂.pReportOneOn1 - s₂.pReportOneOn0| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [s₂.p0_mem.1, s₂.p0_mem.2, s₂.p1_mem.1, s₂.p1_mem.2]
    have hprod_le :
        (s₁.pReportOneOn1 - s₁.pReportOneOn0) * (s₂.pReportOneOn1 - s₂.pReportOneOn0) ≤ 1 := by
      calc
        (s₁.pReportOneOn1 - s₁.pReportOneOn0) * (s₂.pReportOneOn1 - s₂.pReportOneOn0)
            ≤ |(s₁.pReportOneOn1 - s₁.pReportOneOn0) * (s₂.pReportOneOn1 - s₂.pReportOneOn0)| :=
              le_abs_self _
        _ = |s₁.pReportOneOn1 - s₁.pReportOneOn0| * |s₂.pReportOneOn1 - s₂.pReportOneOn0| :=
              abs_mul _ _
        _ ≤ 1 * 1 := mul_le_mul hdiff1 hdiff2 (abs_nonneg _) (by norm_num)
        _ = 1 := one_mul 1
    have he2 : s₂.effort ≤ 1 := s₂.effort_mem.2
    have hcoeff : 0 ≤ 2 * lam * s₁.effort * deltaMatrix P 1 1 := by
      have := s₁.effort_mem.1
      positivity
    have hstep1 :
        lam * (2 * s₁.effort * s₂.effort * deltaMatrix P 1 1 *
          (s₁.pReportOneOn1 - s₁.pReportOneOn0) * (s₂.pReportOneOn1 - s₂.pReportOneOn0)) ≤
        (2 * lam * deltaMatrix P 1 1) * s₁.effort := by
      have hsub :
          s₂.effort * ((s₁.pReportOneOn1 - s₁.pReportOneOn0) *
            (s₂.pReportOneOn1 - s₂.pReportOneOn0)) ≤ 1 := by
        calc
          s₂.effort * ((s₁.pReportOneOn1 - s₁.pReportOneOn0) *
              (s₂.pReportOneOn1 - s₂.pReportOneOn0))
              ≤ s₂.effort * 1 := mul_le_mul_of_nonneg_left hprod_le s₂.effort_mem.1
          _ = s₂.effort := mul_one _
          _ ≤ 1 := he2
      have hmul := mul_le_mul_of_nonneg_left hsub hcoeff
      nlinarith
    have hmargin : 0 ≤ (2 * lam * deltaMatrix P 1 1 - c) * (1 - s₁.effort) :=
      mul_nonneg (by linarith) (by linarith [s₁.effort_mem.2])
    nlinarith
  · intro s₁ hstrict
    rw [htruth]
    unfold dg13Utility
    rw [dg13_expected_payment_eq]
    dsimp [dg13TruthfulEffort]
    have hdiff1 : s₁.pReportOneOn1 - s₁.pReportOneOn0 ≤ 1 := by
      linarith [s₁.p0_mem.1, s₁.p1_mem.2]
    rcases hstrict with he1lt | hdifflt
    · have h1 :
          lam * (2 * s₁.effort * 1 * deltaMatrix P 1 1 *
            (s₁.pReportOneOn1 - s₁.pReportOneOn0) * (1 - 0)) ≤
          2 * lam * deltaMatrix P 1 1 * s₁.effort := by
        have hnn : 0 ≤ 2 * lam * deltaMatrix P 1 1 * s₁.effort := by
          have := s₁.effort_mem.1; positivity
        nlinarith
      have hgap : 0 < (2 * lam * deltaMatrix P 1 1 - c) * (1 - s₁.effort) :=
        mul_pos (by linarith) (by linarith)
      nlinarith
    · by_cases he0 : s₁.effort = 0
      · rw [he0]; linarith
      · have hepos : 0 < s₁.effort := lt_of_le_of_ne s₁.effort_mem.1 (Ne.symm he0)
        have hcoeff : 0 < 2 * lam * deltaMatrix P 1 1 * s₁.effort := by positivity
        have hlt1 :
            2 * lam * deltaMatrix P 1 1 * s₁.effort * (s₁.pReportOneOn1 - s₁.pReportOneOn0) <
              2 * lam * deltaMatrix P 1 1 * s₁.effort * 1 :=
          mul_lt_mul_of_pos_left hdifflt hcoeff
        have hgap : 0 ≤ (2 * lam * deltaMatrix P 1 1 - c) * (1 - s₁.effort) :=
          mul_nonneg (by linarith) (by linarith [s₁.effort_mem.2])
        nlinarith
  · intro q hq0 hq1 s₂
    unfold dg13Utility dg13BlindConst
    rw [dg13_shirking_zero_payment P _ s₂ (Or.inl rfl)]
    ring

/-- **Negative Control — Naive Output Agreement Collapses to Shirking:**
without the cross-task baseline subtraction, paying `λ · sameTaskScore` for binary agreement
`I₂` gives zero-effort blind all-`0` reporting utility `λ`, which **strictly exceeds**
full-effort truth-telling utility `λ (P(0, 0) + P(1, 1)) - c` for every effort cost `c > 0`. -/
theorem dg13_naive_agreement_collapses_to_shirking (P : JointSignalLaw 2) {lam c : ℝ}
    (hlam : 0 < lam) (hc : 0 < c) :
    let naiveUtil := fun s₁ s₂ : EndogEffortStrategy =>
      lam * sameTaskScore
        (dg13EffectiveLaw P s₁.effort s₂.effort s₁.effort_mem s₂.effort_mem)
        dg13AgreeMatrix (dg13ReportStrategy s₁) (dg13ReportStrategy s₂) - c * s₁.effort
    naiveUtil dg13TruthfulEffort dg13TruthfulEffort <
      naiveUtil (dg13BlindConst 0 le_rfl (by norm_num))
        (dg13BlindConst 0 le_rfl (by norm_num)) := by
  dsimp only
  have hblind :
      sameTaskScore
        (dg13EffectiveLaw P 0 0 ⟨le_rfl, by norm_num⟩ ⟨le_rfl, by norm_num⟩)
        dg13AgreeMatrix
        (dg13ReportStrategy (dg13BlindConst 0 le_rfl (by norm_num)))
        (dg13ReportStrategy (dg13BlindConst 0 le_rfl (by norm_num))) = 1 := by
    unfold sameTaskScore expectedScoreEntry dg13AgreeMatrix dg13ReportStrategy dg13BlindConst
    have hsum := (dg13EffectiveLaw P 0 0 ⟨le_rfl, by norm_num⟩ ⟨le_rfl, by norm_num⟩).sum_eq_one
    simp only [Fin.sum_univ_two] at hsum ⊢
    norm_num
    linarith
  have htruth_le :
      sameTaskScore
        (dg13EffectiveLaw P 1 1 ⟨by norm_num, le_rfl⟩ ⟨by norm_num, le_rfl⟩)
        dg13AgreeMatrix
        (dg13ReportStrategy dg13TruthfulEffort)
        (dg13ReportStrategy dg13TruthfulEffort) ≤ 1 := by
    unfold sameTaskScore expectedScoreEntry dg13AgreeMatrix dg13ReportStrategy dg13TruthfulEffort
    have hsum := P.sum_eq_one
    have h01 := P.nonneg 0 1
    have h10 := P.nonneg 1 0
    simp only [Fin.sum_univ_two, dg13EffectiveLaw] at hsum ⊢
    norm_num
    linarith
  change lam * sameTaskScore
      (dg13EffectiveLaw P 1 1 ⟨by norm_num, le_rfl⟩ ⟨by norm_num, le_rfl⟩)
      dg13AgreeMatrix
      (dg13ReportStrategy dg13TruthfulEffort)
      (dg13ReportStrategy dg13TruthfulEffort) - c * 1 <
    lam * sameTaskScore
      (dg13EffectiveLaw P 0 0 ⟨le_rfl, by norm_num⟩ ⟨le_rfl, by norm_num⟩)
      dg13AgreeMatrix
      (dg13ReportStrategy (dg13BlindConst 0 le_rfl (by norm_num)))
      (dg13ReportStrategy (dg13BlindConst 0 le_rfl (by norm_num))) - c * 0
  rw [hblind]
  nlinarith

/-! ## Section 3: Certified `3×3` Witnesses & `C3-FM1` Cross-Task-Penalty Negative Control -/

/-- The canonical symmetric `3×3` correlated signal law `P₃ₓ₃`: diagonal `1/5`, off-diagonal `1/15`. -/
noncomputable def sym3Law : JointSignalLaw 3 where
  prob i j := if i = j then (1 : ℝ) / 5 else 1 / 15
  nonneg i j := by split_ifs <;> norm_num
  sum_eq_one := by
    simp [Fin.sum_univ_three]
    norm_num

/-- Each marginal of `sym3Law` is uniform `1/3`. -/
theorem sym3Law_marginals (i : Fin 3) : marg1 sym3Law i = 1 / 3 ∧ marg2 sym3Law i = 1 / 3 := by
  unfold marg1 marg2 sym3Law
  fin_cases i <;> simp [Fin.sum_univ_three] <;> norm_num

/-- Exact correlation matrix of `sym3Law`: `+4/45` on diagonal, `-2/45` off diagonal. -/
theorem sym3Law_delta (i j : Fin 3) :
    deltaMatrix sym3Law i j = if i = j then (4 : ℝ) / 45 else -2 / 45 := by
  unfold deltaMatrix
  rw [(sym3Law_marginals i).1, (sym3Law_marginals j).2]
  dsimp only [sym3Law]
  split_ifs <;> norm_num

/-- Exact sign score matrix of `sym3Law`: `+1` on diagonal, `-1` off diagonal. -/
theorem sym3Law_signScore (i j : Fin 3) :
    signScoreMatrix sym3Law i j = if i = j then 1 else -1 := by
  unfold signScoreMatrix
  rw [sym3Law_delta]
  by_cases h : i = j
  · simp [h]
  · simp [h]; norm_num

/-- Exact positive-indicator score matrix of `sym3Law`: `1` on diagonal, `0` off diagonal. -/
theorem sym3Law_posIndScore (i j : Fin 3) :
    posIndScoreMatrix sym3Law i j = if i = j then 1 else 0 := by
  unfold posIndScoreMatrix
  rw [sym3Law_delta]
  by_cases h : i = j
  · simp [h]
  · simp [h]

/-- Exact integer numerator (`45 · caExpectedScore`) for `sym3Law` on explicit triple-encoded
deterministic strategies `(a₀, a₁, a₂)` and `(b₀, b₁, b₂)` in `(Fin 3)³`. -/
def sym3TupleCAInt (a₀ a₁ a₂ b₀ b₁ b₂ : Fin 3) : ℤ :=
  let s : Fin 3 → Fin 3 → ℤ := fun x y => if x = y then 1 else -1
  4 * (s a₀ b₀ + s a₁ b₁ + s a₂ b₂) -
    2 * (s a₀ b₁ + s a₀ b₂ + s a₁ b₀ + s a₁ b₂ + s a₂ b₀ + s a₂ b₁)

/-- Bridge relating integer-scaled `sym3TupleCAInt` to real `caExpectedScore` on `sym3Law`. -/
theorem sym3Law_caScore_eq_tuple (f g : Fin 3 → Fin 3) :
    caExpectedScore sym3Law (signScoreMatrix sym3Law) (detStrategy f) (detStrategy g) =
      (sym3TupleCAInt (f 0) (f 1) (f 2) (g 0) (g 1) (g 2) : ℝ) / 45 := by
  rw [caExpectedScore_det]
  simp only [Fin.sum_univ_three, sym3Law_delta, sym3Law_signScore]
  unfold sym3TupleCAInt
  simp only [Fin.isValue, ite_true, Fin.reduceEq, ite_false]
  push_cast
  ring

/-- Kernel-checked exhaustive verification over all `3⁶ = 729` deterministic strategy pairs on
`Fin 3`:
1. `sym3TupleCAInt ≤ 24` (`= 45 · 8/15`) for every tuple;
2. equality `24` holds iff `a = b` and `(a₀, a₁, a₂)` are pairwise distinct (`6` permutations);
3. every constant strategy achieves exact scaled score `0`. -/
theorem sym3TupleCAInt_exhaustive_729 :
    (∀ a₀ a₁ a₂ b₀ b₁ b₂ : Fin 3, sym3TupleCAInt a₀ a₁ a₂ b₀ b₁ b₂ ≤ 24) ∧
    (∀ a₀ a₁ a₂ b₀ b₁ b₂ : Fin 3,
      sym3TupleCAInt a₀ a₁ a₂ b₀ b₁ b₂ = 24 ↔
        (a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ ∧ a₀ ≠ a₁ ∧ a₀ ≠ a₂ ∧ a₁ ≠ a₂)) ∧
    (∀ c b₀ b₁ b₂ : Fin 3,
      sym3TupleCAInt c c c b₀ b₁ b₂ = 0 ∧ sym3TupleCAInt b₀ b₁ b₂ c c c = 0) := by
  decide

/-- **`SAFP '16` Certified `3×3` Witness (`729` deterministic pairs):**
on `sym3Law` (`diag 1/5`, `off 1/15`), truthful reporting under `T = sign(Δ)` attains exact
expected score **`8 / 15`**, beating all `729` deterministic strategy pairs `(f, g)` (with
equality strictly on the `6` coordinated permutations), while every constant strategy scores `0`. -/
theorem safp16_3x3_truthful_beats_all_729_pairs :
    caExpectedScore sym3Law (signScoreMatrix sym3Law)
      (truthfulStrategy 3) (truthfulStrategy 3) = 8 / 15 ∧
    (Fintype.card ((Fin 3 → Fin 3) × (Fin 3 → Fin 3)) = 729) ∧
    (∀ f g : Fin 3 → Fin 3,
      caExpectedScore sym3Law (signScoreMatrix sym3Law) (detStrategy f) (detStrategy g) ≤
        8 / 15) ∧
    (∀ f g : Fin 3 → Fin 3,
      caExpectedScore sym3Law (signScoreMatrix sym3Law) (detStrategy f) (detStrategy g) =
          8 / 15 ↔ (f = g ∧ Function.Bijective f)) ∧
    (∀ c : Fin 3, ∀ g : Fin 3 → Fin 3,
      caExpectedScore sym3Law (signScoreMatrix sym3Law)
        (constStrategy c) (detStrategy g) = 0) := by
  have hdec := sym3TupleCAInt_exhaustive_729
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold truthfulStrategy
    rw [sym3Law_caScore_eq_tuple]
    have hid : sym3TupleCAInt 0 1 2 0 1 2 = 24 := by decide
    simp only [id_eq, hid]
    norm_num
  · simp [Fintype.card_prod, Fintype.card_fin]
  · intro f g
    rw [sym3Law_caScore_eq_tuple]
    have hle : (sym3TupleCAInt (f 0) (f 1) (f 2) (g 0) (g 1) (g 2) : ℝ) ≤ 24 := by
      exact_mod_cast hdec.1 (f 0) (f 1) (f 2) (g 0) (g 1) (g 2)
    linarith
  · intro f g
    rw [sym3Law_caScore_eq_tuple]
    have hiff := hdec.2.1 (f 0) (f 1) (f 2) (g 0) (g 1) (g 2)
    constructor
    · intro heq
      have hint : sym3TupleCAInt (f 0) (f 1) (f 2) (g 0) (g 1) (g 2) = 24 := by
        have hreal : (sym3TupleCAInt (f 0) (f 1) (f 2) (g 0) (g 1) (g 2) : ℝ) = (24 : ℤ) := by
          push_cast; linarith
        exact Int.cast_injective hreal
      rcases hiff.mp hint with ⟨h0, h1, h2, h01, h02, h12⟩
      have hfg : f = g := by
        funext i
        fin_cases i
        · exact h0
        · exact h1
        · exact h2
      have hinj : Function.Injective f := by
        intro x y hxy
        fin_cases x <;> fin_cases y <;> simp_all
      exact ⟨hfg, hinj, Finite.injective_iff_surjective.mp hinj⟩
    · rintro ⟨hfg, hbij⟩
      have hinj := hbij.1
      have h01 : f 0 ≠ f 1 := fun h => by have := hinj h; exact absurd this (by decide)
      have h02 : f 0 ≠ f 2 := fun h => by have := hinj h; exact absurd this (by decide)
      have h12 : f 1 ≠ f 2 := fun h => by have := hinj h; exact absurd this (by decide)
      have hint : sym3TupleCAInt (f 0) (f 1) (f 2) (g 0) (g 1) (g 2) = 24 :=
        hiff.mpr ⟨congrFun hfg 0, congrFun hfg 1, congrFun hfg 2, h01, h02, h12⟩
      rw [hint]; norm_num
  · intro c g
    exact (caExpectedScore_const sym3Law (signScoreMatrix sym3Law) c
      (detStrategy g) (detStrategy g)).1

/-- Full-support rank-`2` singular `3×3` joint law (`det = 0`, rows 1 and 2 identical):
`[[1/3, 1/12, 1/12], [1/12, 1/12, 1/12], [1/12, 1/12, 1/12]]`. -/
noncomputable def rank2Singular3Law : JointSignalLaw 3 where
  prob i j := if i = 0 ∧ j = 0 then (1 : ℝ) / 3 else 1 / 12
  nonneg i j := by split_ifs <;> norm_num
  sum_eq_one := by
    simp [Fin.sum_univ_three]
    norm_num

/-- **Rank-`2` Singular `3×3` Separation Witness (`safp16_rank2_det_zero_attains_one_third`):**
`rank2Singular3Law` has strictly positive entries everywhere (`full support`) and exact
determinant `0` (so determinant-based `DMI` yields `0`), yet `SAFP '16` `CA` (`T = sign(Δ)`)
attains exact positive score **`1 / 3 > 0`**. -/
theorem safp16_rank2_det_zero_attains_one_third :
    (∀ i j : Fin 3, 0 < rank2Singular3Law.prob i j) ∧
    Matrix.det (Matrix.of rank2Singular3Law.prob) = 0 ∧
    caExpectedScore rank2Singular3Law (signScoreMatrix rank2Singular3Law)
      (truthfulStrategy 3) (truthfulStrategy 3) = 1 / 3 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    dsimp only [rank2Singular3Law]
    split_ifs <;> norm_num
  · rw [Matrix.det_fin_three]
    dsimp only [rank2Singular3Law]
    norm_num
  · rw [caExpectedScore_truthful_sign]
    have hm1 : ∀ i : Fin 3, marg1 rank2Singular3Law i = if i = 0 then 1 / 2 else 1 / 4 := by
      intro i; unfold marg1 rank2Singular3Law
      fin_cases i <;> simp [Fin.sum_univ_three] <;> norm_num
    have hm2 : ∀ j : Fin 3, marg2 rank2Singular3Law j = if j = 0 then 1 / 2 else 1 / 4 := by
      intro j; unfold marg2 rank2Singular3Law
      fin_cases j <;> simp [Fin.sum_univ_three] <;> norm_num
    simp only [deltaMatrix, hm1, hm2, Fin.sum_univ_three]
    dsimp only [rank2Singular3Law]
    norm_num

/-- **`C3-FM1` Negative Control — Dropping Cross-Task Penalty Causes Constant-Report Collapse:**
on `sym3Law`, dropping the cross-task baseline subtraction with `T₀₁ = 1{Δ > 0}` gives truthful
reporting exact same-task score **`3 / 5`**, whereas constant all-`0` reporting scores
**`1 > 3 / 5`** (and with `T = sign(Δ)`, truthful scores `1 / 5` vs. all-`0` `1 > 1 / 5`). -/
theorem c3_fm1_drop_cross_task_collapse_witness :
    sameTaskScore sym3Law (posIndScoreMatrix sym3Law)
      (truthfulStrategy 3) (truthfulStrategy 3) = 3 / 5 ∧
    sameTaskScore sym3Law (posIndScoreMatrix sym3Law)
      (constStrategy 0) (constStrategy 0) = 1 ∧
    sameTaskScore sym3Law (posIndScoreMatrix sym3Law)
      (truthfulStrategy 3) (truthfulStrategy 3) <
      sameTaskScore sym3Law (posIndScoreMatrix sym3Law)
        (constStrategy 0) (constStrategy 0) ∧
    sameTaskScore sym3Law (signScoreMatrix sym3Law)
      (truthfulStrategy 3) (truthfulStrategy 3) = 1 / 5 ∧
    sameTaskScore sym3Law (signScoreMatrix sym3Law)
      (constStrategy 0) (constStrategy 0) = 1 := by
  have h1 : sameTaskScore sym3Law (posIndScoreMatrix sym3Law)
      (truthfulStrategy 3) (truthfulStrategy 3) = 3 / 5 := by
    unfold sameTaskScore truthfulStrategy
    simp_rw [expectedScoreEntry_det, sym3Law_posIndScore]
    dsimp only [sym3Law]
    simp
    norm_num
  have h2 : sameTaskScore sym3Law (posIndScoreMatrix sym3Law)
      (constStrategy 0) (constStrategy 0) = 1 := by
    unfold sameTaskScore constStrategy
    simp_rw [expectedScoreEntry_det, sym3Law_posIndScore]
    simp only [ite_true, mul_one]
    exact sym3Law.sum_eq_one
  have h3 : sameTaskScore sym3Law (signScoreMatrix sym3Law)
      (truthfulStrategy 3) (truthfulStrategy 3) = 1 / 5 := by
    unfold sameTaskScore truthfulStrategy
    simp_rw [expectedScoreEntry_det, sym3Law_signScore]
    dsimp only [sym3Law]
    simp [Fin.sum_univ_three]
    norm_num
  have h4 : sameTaskScore sym3Law (signScoreMatrix sym3Law)
      (constStrategy 0) (constStrategy 0) = 1 := by
    unfold sameTaskScore constStrategy
    simp_rw [expectedScoreEntry_det, sym3Law_signScore]
    simp only [ite_true, mul_one]
    exact sym3Law.sum_eq_one
  exact ⟨h1, h2, by linarith, h3, h4⟩

/-- Master summary theorem packaging `Dasgupta–Ghosh '13` and `SAFP '16` core results and all
three certified `3×3` witnesses. -/
theorem multitask_ca_and_endogenous_effort_summary :
    (∀ {k : ℕ} (P : JointSignalLaw k) {T : Fin k → Fin k → ℝ},
      (∀ r s, |T r s| ≤ 1) → ∀ F G : StochStrategy k,
        caExpectedScore P T F G ≤
          caExpectedScore P (signScoreMatrix P) (truthfulStrategy k) (truthfulStrategy k)) ∧
    (type_of% safp16_3x3_truthful_beats_all_729_pairs) ∧
    (type_of% safp16_rank2_det_zero_attains_one_third) ∧
    (type_of% c3_fm1_drop_cross_task_collapse_witness) :=
  ⟨fun {_} P {_} hT F G => safp16_informed_truthfulness P hT F G,
   safp16_3x3_truthful_beats_all_729_pairs,
   safp16_rank2_det_zero_attains_one_third,
   c3_fm1_drop_cross_task_collapse_witness⟩

end PNP.MultiTaskCorrelatedAgreementCore
