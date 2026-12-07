/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.WeitzmanPandoraReservationIndexCore

/-!
# Doval (2018) Non-Obligatory Inspection: Two-Threshold Backup Interval & Adaptive Order Reversal

This module formalizes Laura Doval's theory of Pandora's Box with **non-obligatory inspection**
(*Journal of Economic Theory* **175**:127–158, 2018, `doi:10.1016/j.jet.2018.01.005`), where the
decision-maker may claim an unopened box `j` directly without paying its inspection cost `c_j`,
receiving its expected value `μ_j = 𝔼[X_j]`:

1. **Lower Backup Threshold `σ_i^L` & Two-Threshold Interval `(σ_i^L, σ_i^U)` (`Section 1`):**
   Defines `negateBox b` and the lower backup threshold `σ_i^L = backupThreshold b` solving
   `𝔼[max(σ_i^L - X_i, 0)] = c_i`, proves its existence and uniqueness
   (`doval_backup_threshold_exists_unique`), and establishes Doval's exact single-box trichotomy
   (`doval_single_box_two_threshold_trichotomy`):
   - When `c_i < 𝔼[(X_i - μ_i)^+]`: `σ_i^L < μ_i < σ_i^U`, claiming uninspected (`μ_i`) is
     strictly optimal for `v < σ_i^L`, inspecting is strictly optimal for `σ_i^L < v < σ_i^U`,
     and taking the outside option `v` is strictly optimal for `v > σ_i^U`;
   - When `𝔼[(X_i - μ_i)^+] ≤ c_i`: `σ_i^U ≤ μ_i ≤ σ_i^L` (for `c_i > 0`) and inspection is
     never strictly optimal (`inspectVal b v ≤ max v μ_i` for every `v ∈ ℝ`).
2. **General `n`-Box Non-Obligatory Decision Trees & Bellman Dichotomy (`Section 2`):**
   Formalizes arbitrary adaptive non-obligatory decision trees (`NonObligatoryTree`), proves the
   recursive Bellman characterization of both obligatory OPT (`obligOPT`) and non-obligatory OPT
   (`nonObligOPT`), connects `obligOPT` directly to Weitzman's fair-cap benchmark from
   `PNP.WeitzmanPandoraReservationIndexCore`, and proves the **Fundamental Non-Obligatory Bellman
   Dichotomy** (`doval_nonObligatory_bellman_dichotomy`): for every nonempty finite box set `S`
   and every outside option `v₀ ∈ ℝ`,
   `nonObligOPT boxes S v₀ = max (obligOPT boxes S v₀) (nonObligOPTUnconstrained boxes S)`.
3. **`2`-Box Weitzman Order Reversal Witness (`811/50 > 16 > 76/5`, `Section 3`):**
   Exhibits two explicit rational binary boxes `A` (`σ_A^U = 68, σ_A^L = 3, μ_A = 16`) and `B`
   (`σ_B^U = 11/2, σ_B^L = 9/8, μ_B = 2`) where `σ_A^U > σ_B^U`, yet opening `B` first and using
   `A` as an uninspected backup on `X_B = 0` achieves `811/50`, strictly beating both claiming `A`
   uninspected (`16`) and opening `A` first in Weitzman order (`76/5`).
4. **`3`-Box `3`-Point Skipping-Aware Fixed-Order Impossibility (`Section 4`):**
   Exhibits three explicit rational boxes `A, B, C` (`C` having `3`-point support `{0, 15, 26}`
   with `σ_C = 25 > σ_A = 23 > σ_B = 39/2`) where `X_C = 0` demands order `B → A` while
   `X_C = 15` demands order `A → B`, proving by exact rational Bellman evaluation over all `6`
   permutations with skipping allowed that
   `AdaptiveOPT = 2269/125 > BestFixedOrder = 2266/125 > WeitzmanOrder = 2263/125`.

## External Prior-Art Attribution

Non-obligatory Pandora's Box backup thresholds and skipping-aware adaptive order reversals are
absent from external optimal-stopping formalizations, deducting:
- https://github.com/google-deepmind/formal-papers
  (`PaperLib/Probability/OptimalStopping/ReservationThreshold.lean` and `ProphetInequality.lean`);
- https://github.com/cslib-community/cslib-frontier
  (`CslibFrontier/Probability/OptimalStopping/*`);
- https://github.com/nikhgarg/EconCSLib
  (`papers/CGGG20SelectiveInformationAcquisition/MainTheorems.lean`).
-/

set_option autoImplicit false

namespace PNP.DovalNonObligatoryPandoraTwoThresholdCore

open scoped BigOperators
open Finset
open PNP.WeitzmanPandoraReservationIndexCore

/-! ## Section 1: Lower Backup Threshold `σ_i^L` & Doval's Two-Threshold Trichotomy -/

/-- Negate all prize values of a `DiscreteBox` (`X ↦ -X`), preserving probabilities and cost. -/
def negateBox (b : DiscreteBox) : DiscreteBox where
  k := b.k
  hk := b.hk
  val s := -b.val s
  prob := b.prob
  prob_pos := b.prob_pos
  prob_sum := b.prob_sum
  cost := b.cost
  cost_nonneg := b.cost_nonneg

/-- `b.downside σ` equals `(negateBox b).upside (-σ)` identically. -/
theorem downside_eq_negate_upside (b : DiscreteBox) (σ : ℝ) :
    b.downside σ = (negateBox b).upside (-σ) := by
  unfold DiscreteBox.downside DiscreteBox.upside negateBox
  refine Finset.sum_congr rfl fun s _ => ?_
  have hsub : σ - b.val s = -b.val s - -σ := by ring
  rw [hsub]

/-- Expected downside surplus is always nonnegative. -/
theorem downside_nonneg (b : DiscreteBox) (σ : ℝ) : 0 ≤ b.downside σ := by
  rw [downside_eq_negate_upside]
  exact (negateBox b).upside_nonneg (-σ)

/-- Expected downside surplus is monotone non-decreasing in `σ`. -/
theorem downside_monotone (b : DiscreteBox) {σ₁ σ₂ : ℝ} (h : σ₁ ≤ σ₂) :
    b.downside σ₁ ≤ b.downside σ₂ := by
  rw [downside_eq_negate_upside, downside_eq_negate_upside]
  exact (negateBox b).upside_antitone (by linarith)

/-- Expected downside surplus vanishes for every `σ ≤ b.minVal`. -/
theorem downside_eq_zero_of_le_minVal (b : DiscreteBox) {σ : ℝ}
    (hσ : σ ≤ b.minVal) : b.downside σ = 0 := by
  unfold DiscreteBox.downside
  refine Finset.sum_eq_zero fun s _ => ?_
  have hle : σ - b.val s ≤ 0 := by linarith [b.minVal_le_val s]
  rw [max_eq_right hle, mul_zero]

/-- Expected downside surplus is strictly increasing whenever `σ₁ < σ₂` and `b.minVal < σ₂`. -/
theorem downside_strictMono_of_minVal_lt (b : DiscreteBox) {σ₁ σ₂ : ℝ}
    (h12 : σ₁ < σ₂) (hm2 : b.minVal < σ₂) : b.downside σ₁ < b.downside σ₂ := by
  unfold DiscreteBox.downside
  obtain ⟨s₀, hs₀⟩ := b.exists_val_eq_minVal
  refine Finset.sum_lt_sum (fun s _ => ?_) ⟨s₀, Finset.mem_univ s₀, ?_⟩
  · exact mul_le_mul_of_nonneg_left (max_le_max_right 0 (by linarith)) (le_of_lt (b.prob_pos s))
  · refine mul_lt_mul_of_pos_left ?_ (b.prob_pos s₀)
    have hpos : 0 < σ₂ - b.val s₀ := by linarith
    rw [max_eq_left (le_of_lt hpos)]
    exact max_lt (by linarith) hpos

/-- **Doval (2018) Backup Threshold Existence & Uniqueness (`doval_backup_threshold_exists_unique`):**
For every `DiscreteBox` `b` with strictly positive cost `0 < b.cost`, there exists a **unique**
backup threshold `σ^L ∈ ℝ` solving `𝔼[max(σ^L - X, 0)] = b.cost`. -/
theorem doval_backup_threshold_exists_unique (b : DiscreteBox) (hc : 0 < b.cost) :
    ∃! σL : ℝ, b.downside σL = b.cost := by
  obtain ⟨τ, hτ, huniq⟩ := weitzman_reservation_price_exists_unique (negateBox b) hc
  refine ⟨-τ, ?_, fun σ' hσ' => ?_⟩
  · dsimp only
    rw [downside_eq_negate_upside, neg_neg]
    exact hτ
  · have hneg : (negateBox b).upside (-σ') = b.cost := by
      rw [← downside_eq_negate_upside]; exact hσ'
    have heq := huniq (-σ') hneg
    linarith

/-- Doval's lower backup threshold `σ_i^L = -(negateBox b).reservationPrice` of a `DiscreteBox`. -/
noncomputable def backupThreshold (b : DiscreteBox) : ℝ :=
  -(negateBox b).reservationPrice

/-- `backupThreshold b` satisfies `𝔼[max(σ_i^L - X_i, 0)] = c_i` for every `DiscreteBox`. -/
theorem downside_backupThreshold (b : DiscreteBox) :
    b.downside (backupThreshold b) = b.cost := by
  unfold backupThreshold
  rw [downside_eq_negate_upside, neg_neg]
  exact (negateBox b).upside_reservationPrice

/-- For `0 < b.cost`, any `σL` solving `b.downside σL = b.cost` equals `backupThreshold b`. -/
theorem eq_backupThreshold_of_downside (b : DiscreteBox) (hc : 0 < b.cost) {σL : ℝ}
    (hσL : b.downside σL = b.cost) : σL = backupThreshold b := by
  have h1 : (negateBox b).upside (-σL) = b.cost := by
    rw [← downside_eq_negate_upside]; exact hσL
  have h2 := (negateBox b).eq_reservationPrice_of_upside hc h1
  unfold backupThreshold
  linarith

/-- For `0 < b.cost`, `b.minVal < backupThreshold b`. -/
theorem minVal_lt_backupThreshold (b : DiscreteBox) (hc : 0 < b.cost) :
    b.minVal < backupThreshold b := by
  by_contra hle
  push Not at hle
  have hz := downside_eq_zero_of_le_minVal b hle
  have hd := downside_backupThreshold b
  linarith

/-- Expected net utility of inspecting box `b` against deterministic outside option `v`:
`inspectVal b v = 𝔼[max(X, v)] - c`. -/
def inspectVal (b : DiscreteBox) (v : ℝ) : ℝ :=
  (∑ s : Fin b.k, b.prob s * max (b.val s) v) - b.cost

/-- Exact excess of inspecting `b` over stopping with outside option `v`:
`inspectVal b v - v = b.upside v - b.cost`. -/
theorem inspectVal_sub_outside (b : DiscreteBox) (v : ℝ) :
    inspectVal b v - v = b.upside v - b.cost := by
  unfold inspectVal DiscreteBox.upside
  have h1 : ∑ s : Fin b.k, b.prob s * max (b.val s) v =
      v + ∑ s : Fin b.k, b.prob s * max (b.val s - v) 0 := by
    have hpt : ∀ s : Fin b.k, b.prob s * max (b.val s) v =
        b.prob s * v + b.prob s * max (b.val s - v) 0 := fun s => by
      rcases le_total (b.val s) v with h | h
      · rw [max_eq_right h, max_eq_right (by linarith)]; ring
      · rw [max_eq_left h, max_eq_left (by linarith)]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, b.prob_sum, one_mul]
  linarith

/-- Exact excess of inspecting `b` over claiming `b` uninspected (`b.mean`):
`inspectVal b v - b.mean = b.downside v - b.cost`. -/
theorem inspectVal_sub_mean (b : DiscreteBox) (v : ℝ) :
    inspectVal b v - b.mean = b.downside v - b.cost := by
  unfold inspectVal DiscreteBox.downside DiscreteBox.mean
  have h1 : ∑ s : Fin b.k, b.prob s * max (b.val s) v =
      (∑ s : Fin b.k, b.prob s * b.val s) + ∑ s : Fin b.k, b.prob s * max (v - b.val s) 0 := by
    have hpt : ∀ s : Fin b.k, b.prob s * max (b.val s) v =
        b.prob s * b.val s + b.prob s * max (v - b.val s) 0 := fun s => by
      rcases le_total (b.val s) v with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    simp_rw [hpt, Finset.sum_add_distrib]
  linarith

/-- Symmetry of upside and downside surplus at the mean: `b.upside b.mean = b.downside b.mean`. -/
theorem upside_mean_eq_downside_mean (b : DiscreteBox) :
    b.upside b.mean = b.downside b.mean := by
  have h := b.upside_sub_downside b.mean
  linarith

/-- **Doval (2018) Single-Box Two-Threshold Trichotomy (`doval_single_box_two_threshold_trichotomy`):**
For every `DiscreteBox` `b` with `0 < b.cost`, let `σ^L = backupThreshold b`, `μ = b.mean`, and
`σ^U = b.reservationPrice`. Then:
1. **Non-degenerate inspection interval (`b.cost < b.upside μ`):**
   `σ^L < μ < σ^U`, and for any deterministic outside option `v : ℝ`:
   - `v < σ^L` implies claiming `b` uninspected is strictly optimal (`max v (inspectVal b v) < μ`);
   - `σ^L < v < σ^U` implies inspecting `b` is strictly optimal (`max v μ < inspectVal b v`);
   - `σ^U < v` implies taking `v` is strictly optimal (`max μ (inspectVal b v) < v`).
2. **Collapsed interval (`b.upside μ ≤ b.cost`):**
   `σ^U ≤ μ ≤ σ^L`, and inspecting `b` is never strictly optimal
   (`∀ v, inspectVal b v ≤ max v μ`). -/
theorem doval_single_box_two_threshold_trichotomy (b : DiscreteBox) (hc : 0 < b.cost) :
    (b.cost < b.upside b.mean →
      backupThreshold b < b.mean ∧ b.mean < b.reservationPrice ∧
      (∀ v : ℝ, v < backupThreshold b → max v (inspectVal b v) < b.mean) ∧
      (∀ v : ℝ, backupThreshold b < v → v < b.reservationPrice →
        max v b.mean < inspectVal b v) ∧
      (∀ v : ℝ, b.reservationPrice < v → max b.mean (inspectVal b v) < v)) ∧
    (b.upside b.mean ≤ b.cost →
      b.reservationPrice ≤ b.mean ∧ b.mean ≤ backupThreshold b ∧
      (∀ v : ℝ, inspectVal b v ≤ max v b.mean)) := by
  have hsym := upside_mean_eq_downside_mean b
  have hup_eq := b.upside_reservationPrice
  have hdn_eq := downside_backupThreshold b
  have hlt_max := b.reservationPrice_lt_maxVal hc
  have hmin_lt := minVal_lt_backupThreshold b hc
  constructor
  · intro hlt
    have hσL_lt_μ : backupThreshold b < b.mean := by
      by_contra hge
      push Not at hge
      have := downside_monotone b hge
      linarith
    have hμ_lt_σU : b.mean < b.reservationPrice := by
      by_contra hge
      push Not at hge
      have := b.upside_antitone hge
      linarith
    refine ⟨hσL_lt_μ, hμ_lt_σU, ?_, ?_, ?_⟩
    · intro v hv
      have hdn : b.downside v < b.downside (backupThreshold b) :=
        downside_strictMono_of_minVal_lt b hv hmin_lt
      have hinsp := inspectVal_sub_mean b v
      exact max_lt (lt_trans hv hσL_lt_μ) (by linarith)
    · intro v hvL hvU
      have hdn : b.downside (backupThreshold b) < b.downside v :=
        downside_strictMono_of_minVal_lt b hvL (lt_trans hmin_lt hvL)
      have hup : b.upside b.reservationPrice < b.upside v :=
        b.upside_strictAnti_of_lt_maxVal hvU (lt_trans hvU hlt_max)
      have h1 := inspectVal_sub_outside b v
      have h2 := inspectVal_sub_mean b v
      exact max_lt (by linarith) (by linarith)
    · intro v hv
      have hup : b.upside v < b.upside b.reservationPrice :=
        b.upside_strictAnti_of_lt_maxVal hv hlt_max
      have h1 := inspectVal_sub_outside b v
      exact max_lt (lt_trans hμ_lt_σU hv) (by linarith)
  · intro hge
    have hσU_le_μ : b.reservationPrice ≤ b.mean := by
      by_contra hgt
      push Not at hgt
      have hlt_up := b.upside_strictAnti_of_lt_maxVal hgt (lt_trans hgt hlt_max)
      linarith
    have hμ_le_σL : b.mean ≤ backupThreshold b := by
      by_contra hgt
      push Not at hgt
      have hlt_dn := downside_strictMono_of_minVal_lt b hgt (lt_trans hmin_lt hgt)
      linarith
    refine ⟨hσU_le_μ, hμ_le_σL, fun v => ?_⟩
    rcases le_total v b.mean with hv | hv
    · have hdn : b.downside v ≤ b.downside b.mean := downside_monotone b hv
      have h2 := inspectVal_sub_mean b v
      exact le_trans (by linarith) (le_max_right v b.mean)
    · have hup : b.upside v ≤ b.upside b.mean := b.upside_antitone hv
      have h1 := inspectVal_sub_outside b v
      exact le_trans (by linarith) (le_max_left v b.mean)

/-! ## Section 2: General `n`-Box Non-Obligatory Adaptive Trees & Bellman Dichotomy -/

/-- An adaptive non-obligatory-inspection decision tree over `n` boxes:
at each state the decision-maker may stop and claim the best observed prize (`stopClaimObserved`),
stop and claim an unopened box `j` uninspected (`stopClaimUninspected j`), or pay `c_i` to open
box `i` and branch on its realization (`openBox i cont`). -/
inductive NonObligatoryTree (n : ℕ) (k : Fin n → ℕ) where
  -- Stop and claim the current best observed prize (or outside option `v₀`).
  | stopClaimObserved
  -- Stop and claim unopened box `j` uninspected, earning `𝔼[X_j] = μ_j`.
  | stopClaimUninspected (j : Fin n)
  -- Pay `c_i`, inspect box `i`, and continue adaptively according to `cont`.
  | openBox (i : Fin n) (cont : Fin (k i) → NonObligatoryTree n k)

/-- Validity predicate for `NonObligatoryTree`: only boxes in `S` may be opened or claimed
uninspected, and no box is ever opened twice along any path. -/
def NonObligatoryTree.Valid {n : ℕ} {k : Fin n → ℕ} :
    Finset (Fin n) → NonObligatoryTree n k → Prop
  | _, .stopClaimObserved => True
  | S, .stopClaimUninspected j => j ∈ S
  | S, .openBox i cont => i ∈ S ∧ ∀ s, NonObligatoryTree.Valid (S.erase i) (cont s)

/-- Single-backup validity predicate: `t` is valid on `S` AND the only box `t` is permitted to
claim uninspected on any branch is the designated backup box `bStar`. -/
def NonObligatoryTree.SingleBackupValid {n : ℕ} {k : Fin n → ℕ} (bStar : Fin n) :
    Finset (Fin n) → NonObligatoryTree n k → Prop
  | _, .stopClaimObserved => True
  | S, .stopClaimUninspected j => j ∈ S ∧ j = bStar
  | S, .openBox i cont =>
      i ∈ S ∧ ∀ s, NonObligatoryTree.SingleBackupValid bStar (S.erase i) (cont s)

/-- Embedding an `ObligatoryTree` directly into `NonObligatoryTree` (never claiming uninspected). -/
def toNonObligatory {n : ℕ} {k : Fin n → ℕ} :
    ObligatoryTree n k → NonObligatoryTree n k
  | .stop => .stopClaimObserved
  | .openBox i cont => .openBox i fun s => toNonObligatory (cont s)

/-- Exact recursive expected net utility of a `NonObligatoryTree` on independent `boxes` starting
from outside option `v₀ : ℝ`. -/
def NonObligatoryTree.expectedUtility {n : ℕ} (boxes : Fin n → DiscreteBox) :
    NonObligatoryTree n (fun i => (boxes i).k) → ℝ → ℝ
  | .stopClaimObserved, v₀ => v₀
  | .stopClaimUninspected j, _ => (boxes j).mean
  | .openBox i cont, v₀ =>
      -(boxes i).cost +
        ∑ s : Fin (boxes i).k,
          (boxes i).prob s * (cont s).expectedUtility boxes (max v₀ ((boxes i).val s))

/-- Exact recursive expected net utility of an `ObligatoryTree` on independent `boxes` starting
from outside option `v₀ : ℝ`. -/
def expectedUtilityRec {n : ℕ} (boxes : Fin n → DiscreteBox) :
    ObligatoryTree n (fun i => (boxes i).k) → ℝ → ℝ
  | .stop, v₀ => v₀
  | .openBox i cont, v₀ =>
      -(boxes i).cost +
        ∑ s : Fin (boxes i).k,
          (boxes i).prob s * expectedUtilityRec boxes (cont s) (max v₀ ((boxes i).val s))

/-- Recursive expected utility agrees identically with the embedded `NonObligatoryTree` utility. -/
theorem expectedUtilityRec_eq_toNonObligatory {n : ℕ} (boxes : Fin n → DiscreteBox)
    (t : ObligatoryTree n (fun i => (boxes i).k)) (v₀ : ℝ) :
    expectedUtilityRec boxes t v₀ = (toNonObligatory t).expectedUtility boxes v₀ := by
  induction t generalizing v₀ with
  | stop => rfl
  | openBox i cont ih =>
      simp only [expectedUtilityRec, toNonObligatory, NonObligatoryTree.expectedUtility]
      congr 1
      refine Finset.sum_congr rfl fun s _ => by rw [ih s]

/-- Helper: `runWinner` starting from `curBest` has first coordinate independent of `curWin`. -/
private theorem runWinner_fst_eq_max {n : ℕ} (boxes : Fin n → DiscreteBox)
    (t : ObligatoryTree n (fun i => (boxes i).k)) (ω : Outcome boxes)
    (curBest : ℝ) (curWin : Option (Fin n)) :
    (t.runWinner boxes ω curBest curWin).1 = (t.runWinner boxes ω curBest none).1 := by
  induction t generalizing curBest curWin with
  | stop => rfl
  | openBox j cont ih =>
      dsimp only [ObligatoryTree.runWinner]
      split_ifs with hlt
      · rfl
      · exact ih (ω j) curBest curWin

/-- Helper: `claimedVal` of `.openBox i cont` equals `claimedVal` of `cont (ω i)` from
`max v₀ X_i`. -/
private theorem claimedVal_openBox {n : ℕ} (boxes : Fin n → DiscreteBox)
    (i : Fin n) (cont : Fin (boxes i).k → ObligatoryTree n (fun j => (boxes j).k))
    (ω : Outcome boxes) (v₀ : ℝ) :
    (ObligatoryTree.openBox i cont).claimedVal boxes ω v₀ =
      (cont (ω i)).claimedVal boxes ω (max v₀ ((boxes i).val (ω i))) := by
  unfold ObligatoryTree.claimedVal
  dsimp only [ObligatoryTree.runWinner]
  split_ifs with hlt
  · rw [max_eq_right (le_of_lt hlt)]
    exact runWinner_fst_eq_max boxes (cont (ω i)) ω ((boxes i).val (ω i)) (some i)
  · rw [max_eq_left (not_lt.mp hlt)]

/-- Helper: `Valid S t` guarantees `claimedVal` and `totalCost` do not depend on `ω j` when
`j ∉ S`. -/
private theorem claimedVal_totalCost_update_of_not_mem {n : ℕ} (boxes : Fin n → DiscreteBox)
    {S : Finset (Fin n)} {t : ObligatoryTree n (fun i => (boxes i).k)} (hv : t.Valid S)
    (ω : Outcome boxes) (v₀ : ℝ) (j : Fin n) (s : Fin (boxes j).k) (hj : j ∉ S) :
    t.claimedVal boxes (Function.update ω j s) v₀ = t.claimedVal boxes ω v₀ ∧
    t.totalCost boxes (Function.update ω j s) = t.totalCost boxes ω := by
  constructor
  · induction t generalizing S v₀ with
    | stop => rfl
    | openBox m cont ih =>
        rcases hv with ⟨hm, hcont⟩
        have hmj : m ≠ j := fun heq => hj (heq ▸ hm)
        rw [claimedVal_openBox, claimedVal_openBox, Function.update_of_ne hmj]
        exact ih (ω m) (hcont (ω m)) _ (fun hmem => hj (Finset.mem_erase.mp hmem).2)
  · unfold ObligatoryTree.totalCost
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ObligatoryTree.openedInd_update_of_not_mem hv ω i j s hj]

/-- Equivalence between product-space `expectedUtility` and recursive `expectedUtilityRec` for
every valid `ObligatoryTree`. -/
theorem expectedUtility_eq_rec {n : ℕ} (boxes : Fin n → DiscreteBox)
    {S : Finset (Fin n)} {t : ObligatoryTree n (fun i => (boxes i).k)}
    (hv : t.Valid S) (v₀ : ℝ) :
    t.expectedUtility boxes v₀ = expectedUtilityRec boxes t v₀ := by
  classical
  induction t generalizing S v₀ with
  | stop =>
      unfold ObligatoryTree.expectedUtility expectedUtilityRec
        ObligatoryTree.claimedVal ObligatoryTree.runWinner ObligatoryTree.totalCost
        ObligatoryTree.openedInd
      simp only [zero_mul, Finset.sum_const_zero, sub_zero]
      rw [← Finset.sum_mul, sum_prodProb, one_mul]
  | openBox j cont ih =>
      rcases hv with ⟨hj, hcont⟩
      unfold ObligatoryTree.expectedUtility expectedUtilityRec
      have hcost : ∀ ω : Outcome boxes,
          (ObligatoryTree.openBox j cont).totalCost boxes ω =
            (boxes j).cost + (cont (ω j)).totalCost boxes ω := fun ω => by
        unfold ObligatoryTree.totalCost
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
        rw [← Finset.add_sum_erase Finset.univ
          (fun i => (cont (ω j)).openedInd ω i * (boxes i).cost) (Finset.mem_univ j)]
        have hj1 : (ObligatoryTree.openBox j cont).openedInd ω j = 1 := by
          simp [ObligatoryTree.openedInd]
        have hj0 : (cont (ω j)).openedInd ω j = 0 :=
          ObligatoryTree.openedInd_eq_zero_of_not_mem (hcont (ω j)) ω (Finset.notMem_erase j S)
        have hrest :
            ∑ i ∈ Finset.univ.erase j, (ObligatoryTree.openBox j cont).openedInd ω i * (boxes i).cost =
              ∑ i ∈ Finset.univ.erase j, (cont (ω j)).openedInd ω i * (boxes i).cost := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hij : i ≠ j := (Finset.mem_erase.mp hi).1
          simp [ObligatoryTree.openedInd, hij]
        rw [hj1, hj0, hrest]; ring
      have hterm : ∀ ω : Outcome boxes,
          prodProb boxes ω *
            ((ObligatoryTree.openBox j cont).claimedVal boxes ω v₀ -
              (ObligatoryTree.openBox j cont).totalCost boxes ω) =
          -(prodProb boxes ω * (boxes j).cost) +
            ∑ s : Fin (boxes j).k,
              prodProb boxes ω * (if ω j = s then (1 : ℝ) else 0) *
                ((cont s).claimedVal boxes ω (max v₀ ((boxes j).val s)) -
                  (cont s).totalCost boxes ω) := fun ω => by
        rw [claimedVal_openBox, hcost]
        have hsing :
            ∑ s : Fin (boxes j).k,
              prodProb boxes ω * (if ω j = s then (1 : ℝ) else 0) *
                ((cont s).claimedVal boxes ω (max v₀ ((boxes j).val s)) -
                  (cont s).totalCost boxes ω) =
              prodProb boxes ω *
                ((cont (ω j)).claimedVal boxes ω (max v₀ ((boxes j).val (ω j))) -
                  (cont (ω j)).totalCost boxes ω) := by
          rw [Finset.sum_eq_single (ω j)]
          · simp
          · intro s _ hs; simp [Ne.symm hs]
          · intro habs; exact absurd (Finset.mem_univ _) habs
        rw [hsing]; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      have h1 : ∑ ω : Outcome boxes, prodProb boxes ω * (boxes j).cost = (boxes j).cost := by
        rw [← Finset.sum_mul, sum_prodProb, one_mul]
      rw [h1, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      have hind : ∀ ω u,
          ((cont s).claimedVal boxes (Function.update ω j u) (max v₀ ((boxes j).val s)) -
            (cont s).totalCost boxes (Function.update ω j u)) =
          ((cont s).claimedVal boxes ω (max v₀ ((boxes j).val s)) -
            (cont s).totalCost boxes ω) := fun ω u => by
        have hupd := claimedVal_totalCost_update_of_not_mem boxes (hcont s) ω
          (max v₀ ((boxes j).val s)) j u (Finset.notMem_erase j S)
        rw [hupd.1, hupd.2]
      have hfac := sum_prodProb_of_indep_coord boxes j
        (fun ω => (cont s).claimedVal boxes ω (max v₀ ((boxes j).val s)) -
          (cont s).totalCost boxes ω)
        (fun u => if u = s then 1 else 0) hind
      have hp_s : (∑ u : Fin (boxes j).k, (boxes j).prob u * (if u = s then (1 : ℝ) else 0)) =
          (boxes j).prob s := by
        rw [Finset.sum_eq_single s]
        · simp
        · intro u _ hu; simp [hu]
        · intro habs; exact absurd (Finset.mem_univ _) habs
      rw [hp_s] at hfac
      rw [hfac]
      congr 1
      exact ih s (hcont s) (max v₀ ((boxes j).val s))

/-- Helper: `T.fold max base f` is always `≥ base`. -/
private theorem fold_max_ge_base {α : Type} [DecidableEq α] (T : Finset α) (base : ℝ) (f : α → ℝ) :
    base ≤ T.fold max base f := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.fold_insert ha]
      exact le_trans ih (le_max_right _ _)

/-- Helper: `T.fold max base f` is `≥ f x` for every `x ∈ T`. -/
private theorem fold_max_ge_mem {α : Type} [DecidableEq α] (T : Finset α) (base : ℝ) (f : α → ℝ)
    {x : α} (hx : x ∈ T) : f x ≤ T.fold max base f := by
  induction T using Finset.induction_on with
  | empty => cases hx
  | insert a s ha ih =>
      rw [Finset.fold_insert ha]
      rcases Finset.mem_insert.mp hx with rfl | hms
      · exact le_max_left _ _
      · exact le_trans (ih hms) (le_max_right _ _)

/-- Helper: `T.fold max base f ≤ M` whenever `base ≤ M` and `∀ x ∈ T, f x ≤ M`. -/
private theorem fold_max_le {α : Type} [DecidableEq α] (T : Finset α) (base M : ℝ) (f : α → ℝ)
    (hb : base ≤ M) (hf : ∀ x ∈ T, f x ≤ M) : T.fold max base f ≤ M := by
  induction T using Finset.induction_on with
  | empty => simpa using hb
  | insert a s ha ih =>
      rw [Finset.fold_insert ha]
      exact max_le (hf a (Finset.mem_insert_self a s))
        (ih fun y hy => hf y (Finset.mem_insert_of_mem hy))

/-- Exact recursive Bellman optimum for **obligatory** Pandora's Box over subset `S : Finset (Fin n)`
starting from outside option `v₀ : ℝ` (well-founded by `S.card`). -/
noncomputable def obligOPT {n : ℕ} (boxes : Fin n → DiscreteBox) (S : Finset (Fin n))
    (v₀ : ℝ) : ℝ :=
  S.attach.fold max v₀ (fun x : {y // y ∈ S} =>
    -(boxes x.1).cost +
      ∑ s : Fin (boxes x.1).k,
        (boxes x.1).prob s * obligOPT boxes (S.erase x.1) (max v₀ ((boxes x.1).val s)))
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem x.2

/-- `obligOPT boxes S v₀` is always at least the outside option `v₀`. -/
theorem obligOPT_ge_outside {n : ℕ} (boxes : Fin n → DiscreteBox) (S : Finset (Fin n)) (v₀ : ℝ) :
    v₀ ≤ obligOPT boxes S v₀ := by
  rw [obligOPT]
  exact fold_max_ge_base S.attach v₀ _

/-- `obligOPT` dominates opening any box `i ∈ S`. -/
theorem obligOPT_ge_open {n : ℕ} (boxes : Fin n → DiscreteBox) (S : Finset (Fin n)) (v₀ : ℝ)
    {i : Fin n} (hi : i ∈ S) :
    -(boxes i).cost +
      ∑ s : Fin (boxes i).k,
        (boxes i).prob s * obligOPT boxes (S.erase i) (max v₀ ((boxes i).val s)) ≤
      obligOPT boxes S v₀ := by
  conv_rhs => rw [obligOPT]
  exact fold_max_ge_mem S.attach v₀
    (fun x : {y // y ∈ S} =>
      -(boxes x.1).cost +
        ∑ s : Fin (boxes x.1).k,
          (boxes x.1).prob s * obligOPT boxes (S.erase x.1) (max v₀ ((boxes x.1).val s)))
    (Finset.mem_attach S ⟨i, hi⟩)

/-- Upper bound induction: if `v₀ ≤ M` and opening every `i ∈ S` is `≤ M`, then
`obligOPT boxes S v₀ ≤ M`. -/
theorem obligOPT_le {n : ℕ} (boxes : Fin n → DiscreteBox) (S : Finset (Fin n)) (v₀ M : ℝ)
    (hv : v₀ ≤ M)
    (hopen : ∀ i ∈ S, -(boxes i).cost +
      ∑ s : Fin (boxes i).k,
        (boxes i).prob s * obligOPT boxes (S.erase i) (max v₀ ((boxes i).val s)) ≤ M) :
    obligOPT boxes S v₀ ≤ M := by
  conv_lhs => rw [obligOPT]
  exact fold_max_le S.attach v₀ M _ hv fun x _ => hopen x.1 x.2

/-- `obligOPT` is monotone non-decreasing in the outside option `v₀`. -/
theorem obligOPT_monotone {n : ℕ} (boxes : Fin n → DiscreteBox) :
    ∀ (k : ℕ) (S : Finset (Fin n)), S.card = k →
      ∀ {v₁ v₂ : ℝ}, v₁ ≤ v₂ → obligOPT boxes S v₁ ≤ obligOPT boxes S v₂ := by
  intro k
  induction k with
  | zero =>
      intro S hcard v₁ v₂ hv
      have hS : S = ∅ := Finset.card_eq_zero.mp hcard
      subst hS
      exact obligOPT_le boxes ∅ v₁ _ (le_trans hv (obligOPT_ge_outside boxes ∅ v₂))
        (fun _ hi => by cases hi)
  | succ k ih =>
      intro S hcard v₁ v₂ hv
      refine obligOPT_le boxes S v₁ _ (le_trans hv (obligOPT_ge_outside boxes S v₂)) fun i hi => ?_
      have hcard' : (S.erase i).card = k := by
        have := Finset.card_erase_of_mem hi; omega
      refine le_trans ?_ (obligOPT_ge_open boxes S v₂ hi)
      refine add_le_add le_rfl (Finset.sum_le_sum fun s _ => ?_)
      exact mul_le_mul_of_nonneg_left
        (ih (S.erase i) hcard' (max_le_max_right _ hv)) (le_of_lt ((boxes i).prob_pos s))

/-- Soundness of `obligOPT`: every valid `ObligatoryTree` on `S` achieves expected utility at most
`obligOPT boxes S v₀`. -/
theorem expectedUtilityRec_le_obligOPT {n : ℕ} (boxes : Fin n → DiscreteBox)
    {S : Finset (Fin n)} {t : ObligatoryTree n (fun i => (boxes i).k)}
    (hv : t.Valid S) (v₀ : ℝ) :
    expectedUtilityRec boxes t v₀ ≤ obligOPT boxes S v₀ := by
  induction t generalizing S v₀ with
  | stop =>
      exact obligOPT_ge_outside boxes S v₀
  | openBox i cont ih =>
      rcases hv with ⟨hi, hcont⟩
      dsimp only [expectedUtilityRec]
      refine le_trans ?_ (obligOPT_ge_open boxes S v₀ hi)
      refine add_le_add le_rfl (Finset.sum_le_sum fun s _ => ?_)
      exact mul_le_mul_of_nonneg_left (ih s (hcont s) _) (le_of_lt ((boxes i).prob_pos s))

/-- Achievability of `obligOPT`: there exists a valid `ObligatoryTree` on `S` attaining
`obligOPT boxes S v₀` with exact equality. -/
theorem exists_obligatoryTree_eq_obligOPT {n : ℕ} (boxes : Fin n → DiscreteBox) :
    ∀ (k : ℕ) (S : Finset (Fin n)), S.card = k → ∀ v₀ : ℝ,
      ∃ t : ObligatoryTree n (fun i => (boxes i).k),
        t.Valid S ∧ expectedUtilityRec boxes t v₀ = obligOPT boxes S v₀ := by
  intro k
  induction k with
  | zero =>
      intro S hcard v₀
      have hS : S = ∅ := Finset.card_eq_zero.mp hcard
      subst hS
      refine ⟨.stop, trivial, le_antisymm ?_ ?_⟩
      · exact obligOPT_ge_outside boxes ∅ v₀
      · exact obligOPT_le boxes ∅ v₀ v₀ le_rfl (fun _ hi => by cases hi)
  | succ k ih =>
      intro S hcard v₀
      classical
      let f : Fin n → ℝ := fun i =>
        -(boxes i).cost +
          ∑ s : Fin (boxes i).k,
            (boxes i).prob s * obligOPT boxes (S.erase i) (max v₀ ((boxes i).val s))
      have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨iStar, hiStar, hmax⟩ := Finset.exists_max_image S f hS_ne
      by_cases hstop : f iStar ≤ v₀
      · refine ⟨.stop, trivial, le_antisymm (obligOPT_ge_outside boxes S v₀) ?_⟩
        exact obligOPT_le boxes S v₀ v₀ le_rfl fun i hi => le_trans (hmax i hi) hstop
      · push Not at hstop
        have hcard' : (S.erase iStar).card = k := by
          have := Finset.card_erase_of_mem hiStar; omega
        have hsub : ∀ s : Fin (boxes iStar).k,
            ∃ t : ObligatoryTree n (fun j => (boxes j).k),
              t.Valid (S.erase iStar) ∧
                expectedUtilityRec boxes t (max v₀ ((boxes iStar).val s)) =
                  obligOPT boxes (S.erase iStar) (max v₀ ((boxes iStar).val s)) :=
          fun s => ih (S.erase iStar) hcard' (max v₀ ((boxes iStar).val s))
        let cont : Fin (boxes iStar).k → ObligatoryTree n (fun j => (boxes j).k) :=
          fun s => Classical.choose (hsub s)
        refine ⟨.openBox iStar cont, ⟨hiStar, fun s => (Classical.choose_spec (hsub s)).1⟩, ?_⟩
        have heq : expectedUtilityRec boxes (.openBox iStar cont) v₀ = f iStar := by
          dsimp only [expectedUtilityRec, f]
          congr 1
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [(Classical.choose_spec (hsub s)).2]
        rw [heq]
        exact le_antisymm (obligOPT_ge_open boxes S v₀ hiStar)
          (obligOPT_le boxes S v₀ (f iStar) (le_of_lt hstop) fun i hi => hmax i hi)

/-- **Weitzman Equivalence on `Finset.univ` (`obligOPT_univ_eq_expectedMaxCap`):**
The obligatory Bellman optimum `obligOPT boxes Finset.univ v₀` equals Weitzman's expected maximum
fair cap `𝔼[max(v₀, max_i min(X_i, σ_i))]`. -/
theorem obligOPT_univ_eq_expectedMaxCap {n : ℕ} (boxes : Fin n → DiscreteBox) (v₀ : ℝ) :
    obligOPT boxes Finset.univ v₀ =
      expectedMaxCap boxes (fun i => (boxes i).reservationPrice) v₀ := by
  apply le_antisymm
  · obtain ⟨t, hv, heq⟩ := exists_obligatoryTree_eq_obligOPT boxes n Finset.univ
      (by simp) v₀
    rw [← heq, ← expectedUtility_eq_rec boxes hv v₀]
    exact weitzman_upper_bound boxes hv (fun i => (boxes i).reservationPrice)
      (fun i => (boxes i).upside_reservationPrice) v₀
  · rw [← weitzmanTree_expectedUtility_eq_maxCap boxes v₀,
        expectedUtility_eq_rec boxes (weitzmanTree_valid boxes v₀) v₀]
    exact expectedUtilityRec_le_obligOPT boxes (weitzmanTree_valid boxes v₀) v₀

/-- Exact recursive Bellman optimum for **non-obligatory** Pandora's Box over subset
`S : Finset (Fin n)` starting from outside option `v₀ : ℝ`: at each step one may take `v₀`,
claim any `j ∈ S` uninspected (`μ_j`), or open any `i ∈ S`. -/
noncomputable def nonObligOPT {n : ℕ} (boxes : Fin n → DiscreteBox) (S : Finset (Fin n))
    (v₀ : ℝ) : ℝ :=
  let base := S.fold max v₀ (fun j => (boxes j).mean)
  S.attach.fold max base (fun x : {y // y ∈ S} =>
    -(boxes x.1).cost +
      ∑ s : Fin (boxes x.1).k,
        (boxes x.1).prob s * nonObligOPT boxes (S.erase x.1) (max v₀ ((boxes x.1).val s)))
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem x.2

/-- `nonObligOPT` dominates stopping with outside option `v₀`. -/
theorem nonObligOPT_ge_outside {n : ℕ} (boxes : Fin n → DiscreteBox) (S : Finset (Fin n)) (v₀ : ℝ) :
    v₀ ≤ nonObligOPT boxes S v₀ := by
  rw [nonObligOPT]
  exact le_trans (fold_max_ge_base S v₀ _) (fold_max_ge_base S.attach _ _)

/-- `nonObligOPT` dominates claiming any unopened box `j ∈ S` uninspected (`μ_j`). -/
theorem nonObligOPT_ge_uninspected {n : ℕ} (boxes : Fin n → DiscreteBox) (S : Finset (Fin n))
    (v₀ : ℝ) {j : Fin n} (hj : j ∈ S) :
    (boxes j).mean ≤ nonObligOPT boxes S v₀ := by
  rw [nonObligOPT]
  exact le_trans (fold_max_ge_mem S v₀ (fun m => (boxes m).mean) hj)
    (fold_max_ge_base S.attach _ _)

/-- `nonObligOPT` dominates opening any unopened box `i ∈ S`. -/
theorem nonObligOPT_ge_open {n : ℕ} (boxes : Fin n → DiscreteBox) (S : Finset (Fin n))
    (v₀ : ℝ) {i : Fin n} (hi : i ∈ S) :
    -(boxes i).cost +
      ∑ s : Fin (boxes i).k,
        (boxes i).prob s * nonObligOPT boxes (S.erase i) (max v₀ ((boxes i).val s)) ≤
      nonObligOPT boxes S v₀ := by
  conv_rhs => rw [nonObligOPT]
  exact fold_max_ge_mem S.attach (S.fold max v₀ (fun j => (boxes j).mean))
    (fun x : {y // y ∈ S} =>
      -(boxes x.1).cost +
        ∑ s : Fin (boxes x.1).k,
          (boxes x.1).prob s * nonObligOPT boxes (S.erase x.1) (max v₀ ((boxes x.1).val s)))
    (Finset.mem_attach S ⟨i, hi⟩)

/-- Upper bound principle for `nonObligOPT`. -/
theorem nonObligOPT_le {n : ℕ} (boxes : Fin n → DiscreteBox) (S : Finset (Fin n)) (v₀ M : ℝ)
    (hv : v₀ ≤ M) (hun : ∀ j ∈ S, (boxes j).mean ≤ M)
    (hopen : ∀ i ∈ S, -(boxes i).cost +
      ∑ s : Fin (boxes i).k,
        (boxes i).prob s * nonObligOPT boxes (S.erase i) (max v₀ ((boxes i).val s)) ≤ M) :
    nonObligOPT boxes S v₀ ≤ M := by
  conv_lhs => rw [nonObligOPT]
  have hbase : S.fold max v₀ (fun j => (boxes j).mean) ≤ M :=
    fold_max_le S v₀ M (fun j => (boxes j).mean) hv hun
  exact fold_max_le S.attach _ M _ hbase fun x _ => hopen x.1 x.2

/-- `obligOPT boxes S v₀ ≤ nonObligOPT boxes S v₀` always. -/
theorem obligOPT_le_nonObligOPT {n : ℕ} (boxes : Fin n → DiscreteBox) :
    ∀ (k : ℕ) (S : Finset (Fin n)), S.card = k → ∀ v₀ : ℝ,
      obligOPT boxes S v₀ ≤ nonObligOPT boxes S v₀ := by
  intro k
  induction k with
  | zero =>
      intro S hcard v₀
      have hS : S = ∅ := Finset.card_eq_zero.mp hcard
      subst hS
      exact obligOPT_le boxes ∅ v₀ _ (nonObligOPT_ge_outside boxes ∅ v₀) (fun _ hi => by cases hi)
  | succ k ih =>
      intro S hcard v₀
      refine obligOPT_le boxes S v₀ _ (nonObligOPT_ge_outside boxes S v₀) fun i hi => ?_
      have hcard' : (S.erase i).card = k := by
        have := Finset.card_erase_of_mem hi; omega
      refine le_trans ?_ (nonObligOPT_ge_open boxes S v₀ hi)
      refine add_le_add le_rfl (Finset.sum_le_sum fun s _ => ?_)
      exact mul_le_mul_of_nonneg_left (ih (S.erase i) hcard' _) (le_of_lt ((boxes i).prob_pos s))

/-- Soundness of `nonObligOPT`: every valid `NonObligatoryTree` on `S` achieves expected utility
at most `nonObligOPT boxes S v₀`. -/
theorem NonObligatoryTree.expectedUtility_le_nonObligOPT {n : ℕ} (boxes : Fin n → DiscreteBox)
    {S : Finset (Fin n)} {t : NonObligatoryTree n (fun i => (boxes i).k)}
    (hv : t.Valid S) (v₀ : ℝ) :
    t.expectedUtility boxes v₀ ≤ nonObligOPT boxes S v₀ := by
  induction t generalizing S v₀ with
  | stopClaimObserved =>
      exact nonObligOPT_ge_outside boxes S v₀
  | stopClaimUninspected j =>
      exact nonObligOPT_ge_uninspected boxes S v₀ hv
  | openBox i cont ih =>
      rcases hv with ⟨hi, hcont⟩
      dsimp only [NonObligatoryTree.expectedUtility]
      refine le_trans ?_ (nonObligOPT_ge_open boxes S v₀ hi)
      refine add_le_add le_rfl (Finset.sum_le_sum fun s _ => ?_)
      exact mul_le_mul_of_nonneg_left (ih s (hcont s) _) (le_of_lt ((boxes i).prob_pos s))

/-- Achievability of `nonObligOPT`: there exists a valid `NonObligatoryTree` on `S` attaining
`nonObligOPT boxes S v₀` with exact equality. -/
theorem exists_nonObligatoryTree_eq_nonObligOPT {n : ℕ} (boxes : Fin n → DiscreteBox) :
    ∀ (k : ℕ) (S : Finset (Fin n)), S.card = k → ∀ v₀ : ℝ,
      ∃ t : NonObligatoryTree n (fun i => (boxes i).k),
        t.Valid S ∧ t.expectedUtility boxes v₀ = nonObligOPT boxes S v₀ := by
  intro k
  induction k with
  | zero =>
      intro S hcard v₀
      have hS : S = ∅ := Finset.card_eq_zero.mp hcard
      subst hS
      refine ⟨.stopClaimObserved, trivial, le_antisymm (nonObligOPT_ge_outside boxes ∅ v₀) ?_⟩
      exact nonObligOPT_le boxes ∅ v₀ v₀ le_rfl (fun _ hi => by cases hi) (fun _ hi => by cases hi)
  | succ k ih =>
      intro S hcard v₀
      classical
      have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨jStar, hjStar, hmax_mu⟩ := Finset.exists_max_image S (fun j => (boxes j).mean) hS_ne
      let f : Fin n → ℝ := fun i =>
        -(boxes i).cost +
          ∑ s : Fin (boxes i).k,
            (boxes i).prob s * nonObligOPT boxes (S.erase i) (max v₀ ((boxes i).val s))
      obtain ⟨iStar, hiStar, hmax_open⟩ := Finset.exists_max_image S f hS_ne
      let base := max v₀ ((boxes jStar).mean)
      by_cases hbase_win : f iStar ≤ base
      · rcases le_total ((boxes jStar).mean) v₀ with hmu_le | hv_le
        · have hbase_eq : base = v₀ := max_eq_left hmu_le
          refine ⟨.stopClaimObserved, trivial, le_antisymm (nonObligOPT_ge_outside boxes S v₀) ?_⟩
          refine nonObligOPT_le boxes S v₀ v₀ le_rfl
            (fun j hj => le_trans (hmax_mu j hj) hmu_le)
            (fun i hi => le_trans (hmax_open i hi) (hbase_eq ▸ hbase_win))
        · have hbase_eq : base = (boxes jStar).mean := max_eq_right hv_le
          refine ⟨.stopClaimUninspected jStar, hjStar,
            le_antisymm (nonObligOPT_ge_uninspected boxes S v₀ hjStar) ?_⟩
          refine nonObligOPT_le boxes S v₀ ((boxes jStar).mean) hv_le
            (fun j hj => hmax_mu j hj)
            (fun i hi => le_trans (hmax_open i hi) (hbase_eq ▸ hbase_win))
      · push Not at hbase_win
        have hcard' : (S.erase iStar).card = k := by
          have := Finset.card_erase_of_mem hiStar; omega
        have hsub : ∀ s : Fin (boxes iStar).k,
            ∃ t : NonObligatoryTree n (fun j => (boxes j).k),
              t.Valid (S.erase iStar) ∧
                t.expectedUtility boxes (max v₀ ((boxes iStar).val s)) =
                  nonObligOPT boxes (S.erase iStar) (max v₀ ((boxes iStar).val s)) :=
          fun s => ih (S.erase iStar) hcard' (max v₀ ((boxes iStar).val s))
        let cont : Fin (boxes iStar).k → NonObligatoryTree n (fun j => (boxes j).k) :=
          fun s => Classical.choose (hsub s)
        refine ⟨.openBox iStar cont, ⟨hiStar, fun s => (Classical.choose_spec (hsub s)).1⟩, ?_⟩
        have heq : (NonObligatoryTree.openBox iStar cont).expectedUtility boxes v₀ = f iStar := by
          dsimp only [NonObligatoryTree.expectedUtility, f]
          congr 1
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [(Classical.choose_spec (hsub s)).2]
        rw [heq]
        refine le_antisymm (nonObligOPT_ge_open boxes S v₀ hiStar)
          (nonObligOPT_le boxes S v₀ (f iStar)
            (le_trans (le_max_left _ _) (le_of_lt hbase_win))
            (fun j hj => le_trans (hmax_mu j hj) (le_trans (le_max_right _ _) (le_of_lt hbase_win)))
            (fun i hi => hmax_open i hi))

/-- **Unconstrained Non-Obligatory Optimum (`nonObligOPTUnconstrained boxes S`):**
The optimal non-obligatory value on a nonempty set `S` when there is NO outside option (so the
decision-maker must eventually claim some box in `S`, either inspected or uninspected):
- For `|S| = 1` (`S = {i}`): `μ_i = (boxes i).mean`;
- For `|S| ≥ 2`: maximum of claiming any `j ∈ S` uninspected (`μ_j`) or opening any `i ∈ S` and
  continuing on `S.erase i` with outside option `X_i`. -/
noncomputable def nonObligOPTUnconstrained {n : ℕ} (boxes : Fin n → DiscreteBox)
    (S : Finset (Fin n)) (hS : S.Nonempty) : ℝ :=
  let maxMean := S.sup' hS (fun j => (boxes j).mean)
  S.attach.fold max maxMean (fun x : {y // y ∈ S} =>
    if hne : (S.erase x.1).Nonempty then
      have _ : (S.erase x.1).card < S.card := Finset.card_erase_lt_of_mem x.2;
      -(boxes x.1).cost +
        ∑ s : Fin (boxes x.1).k,
          (boxes x.1).prob s *
            max (obligOPT boxes (S.erase x.1) ((boxes x.1).val s))
              (nonObligOPTUnconstrained boxes (S.erase x.1) hne)
    else maxMean)
termination_by S.card

/-- `nonObligOPTUnconstrained` dominates claiming any `j ∈ S` uninspected (`μ_j`). -/
theorem nonObligOPTUnconstrained_ge_mean {n : ℕ} (boxes : Fin n → DiscreteBox)
    (S : Finset (Fin n)) (hS : S.Nonempty) {j : Fin n} (hj : j ∈ S) :
    (boxes j).mean ≤ nonObligOPTUnconstrained boxes S hS := by
  rw [nonObligOPTUnconstrained]
  exact le_trans (Finset.le_sup' (fun m => (boxes m).mean) hj) (fold_max_ge_base S.attach _ _)

/-- `nonObligOPTUnconstrained` dominates opening any `i ∈ S` when `S.erase i` is nonempty. -/
theorem nonObligOPTUnconstrained_ge_open {n : ℕ} (boxes : Fin n → DiscreteBox)
    (S : Finset (Fin n)) (hS : S.Nonempty) {i : Fin n} (hi : i ∈ S)
    (hne : (S.erase i).Nonempty) :
    -(boxes i).cost +
      ∑ s : Fin (boxes i).k,
        (boxes i).prob s *
          max (obligOPT boxes (S.erase i) ((boxes i).val s))
            (nonObligOPTUnconstrained boxes (S.erase i) hne) ≤
      nonObligOPTUnconstrained boxes S hS := by
  conv_rhs => rw [nonObligOPTUnconstrained]
  have h := fold_max_ge_mem S.attach (S.sup' hS (fun j => (boxes j).mean))
    (fun x : {y // y ∈ S} =>
      if hne' : (S.erase x.1).Nonempty then
        -(boxes x.1).cost +
          ∑ s : Fin (boxes x.1).k,
            (boxes x.1).prob s *
              max (obligOPT boxes (S.erase x.1) ((boxes x.1).val s))
                (nonObligOPTUnconstrained boxes (S.erase x.1) hne')
      else S.sup' hS (fun j => (boxes j).mean))
    (Finset.mem_attach S ⟨i, hi⟩)
  simpa [hne] using h

/-- Upper bound principle for `nonObligOPTUnconstrained`. -/
theorem nonObligOPTUnconstrained_le {n : ℕ} (boxes : Fin n → DiscreteBox)
    (S : Finset (Fin n)) (hS : S.Nonempty) (M : ℝ)
    (hmean : ∀ j ∈ S, (boxes j).mean ≤ M)
    (hopen : ∀ i ∈ S, ∀ hne : (S.erase i).Nonempty,
      -(boxes i).cost +
        ∑ s : Fin (boxes i).k,
          (boxes i).prob s *
            max (obligOPT boxes (S.erase i) ((boxes i).val s))
              (nonObligOPTUnconstrained boxes (S.erase i) hne) ≤ M) :
    nonObligOPTUnconstrained boxes S hS ≤ M := by
  conv_lhs => rw [nonObligOPTUnconstrained]
  have hbase : S.sup' hS (fun j => (boxes j).mean) ≤ M :=
    Finset.sup'_le hS _ hmean
  refine fold_max_le S.attach _ M _ hbase fun x _ => ?_
  by_cases hne : (S.erase x.1).Nonempty
  · simpa [hne] using hopen x.1 x.2 hne
  · simpa [hne] using hbase

/-- **Fundamental Non-Obligatory Bellman Dichotomy (`doval_nonObligatory_bellman_dichotomy`):**
For every nonempty finite box set `S : Finset (Fin n)` and every outside option `v₀ : ℝ`,
the optimal non-obligatory utility decomposes **exactly** as the maximum of:
1. the obligatory Weitzman optimum `obligOPT boxes S v₀` (never claiming any box uninspected), and
2. the outside-option-independent unconstrained non-obligatory optimum
   `nonObligOPTUnconstrained boxes S hS`:
   `nonObligOPT boxes S v₀ = max (obligOPT boxes S v₀) (nonObligOPTUnconstrained boxes S hS)`. -/
theorem doval_nonObligatory_bellman_dichotomy {n : ℕ} (boxes : Fin n → DiscreteBox) :
    ∀ (k : ℕ) (S : Finset (Fin n)) (hS : S.Nonempty), S.card = k → ∀ v₀ : ℝ,
      nonObligOPT boxes S v₀ =
        max (obligOPT boxes S v₀) (nonObligOPTUnconstrained boxes S hS) := by
  intro k
  induction k with
  | zero =>
      intro S hS hcard
      have := Finset.card_pos.mpr hS
      omega
  | succ k ih =>
      intro S hS hcard v₀
      apply le_antisymm
      · refine nonObligOPT_le boxes S v₀ _
          (le_trans (obligOPT_ge_outside boxes S v₀) (le_max_left _ _))
          (fun j hj => le_trans (nonObligOPTUnconstrained_ge_mean boxes S hS hj) (le_max_right _ _))
          fun i hi => ?_
        by_cases hne : (S.erase i).Nonempty
        · have hcard' : (S.erase i).card = k := by
            have := Finset.card_erase_of_mem hi; omega
          have hsub : ∀ s : Fin (boxes i).k,
              nonObligOPT boxes (S.erase i) (max v₀ ((boxes i).val s)) =
                max (obligOPT boxes (S.erase i) (max v₀ ((boxes i).val s)))
                  (nonObligOPTUnconstrained boxes (S.erase i) hne) :=
            fun s => ih (S.erase i) hne hcard' (max v₀ ((boxes i).val s))
          simp_rw [hsub]
          set C := nonObligOPTUnconstrained boxes (S.erase i) hne
          rcases le_total C (obligOPT boxes (S.erase i) v₀) with hC_le | hC_ge
          · have hpt : ∀ s : Fin (boxes i).k,
                max (obligOPT boxes (S.erase i) (max v₀ ((boxes i).val s))) C =
                  obligOPT boxes (S.erase i) (max v₀ ((boxes i).val s)) := fun s => by
              have hmono : obligOPT boxes (S.erase i) v₀ ≤
                  obligOPT boxes (S.erase i) (max v₀ ((boxes i).val s)) :=
                obligOPT_monotone boxes k (S.erase i) hcard' (le_max_left _ _)
              exact max_eq_left (le_trans hC_le hmono)
            simp_rw [hpt]
            exact le_trans (obligOPT_ge_open boxes S v₀ hi) (le_max_left _ _)
          · have hpt : ∀ s : Fin (boxes i).k,
                max (obligOPT boxes (S.erase i) (max v₀ ((boxes i).val s))) C =
                  max (obligOPT boxes (S.erase i) ((boxes i).val s)) C := fun s => by
              rcases le_total ((boxes i).val s) v₀ with hxv | hvx
              · rw [max_eq_left hxv]
                have hmono : obligOPT boxes (S.erase i) ((boxes i).val s) ≤
                    obligOPT boxes (S.erase i) v₀ :=
                  obligOPT_monotone boxes k (S.erase i) hcard' hxv
                rw [max_eq_right hC_ge, max_eq_right (le_trans hmono hC_ge)]
              · rw [max_eq_right hvx]
            simp_rw [hpt]
            exact le_trans (nonObligOPTUnconstrained_ge_open boxes S hS hi hne) (le_max_right _ _)
        · have hempty : S.erase i = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
          have hsub : ∀ s : Fin (boxes i).k,
              nonObligOPT boxes (S.erase i) (max v₀ ((boxes i).val s)) =
                obligOPT boxes (S.erase i) (max v₀ ((boxes i).val s)) := fun s => by
            rw [hempty]
            apply le_antisymm
            · exact nonObligOPT_le boxes ∅ _ _ (obligOPT_ge_outside boxes ∅ _)
                (fun _ hj => by cases hj) (fun _ hj => by cases hj)
            · exact obligOPT_le_nonObligOPT boxes 0 ∅ rfl _
          simp_rw [hsub]
          exact le_trans (obligOPT_ge_open boxes S v₀ hi) (le_max_left _ _)
      · refine max_le (obligOPT_le_nonObligOPT boxes (k + 1) S hcard v₀) ?_
        refine nonObligOPTUnconstrained_le boxes S hS _
          (fun j hj => nonObligOPT_ge_uninspected boxes S v₀ hj) fun i hi hne => ?_
        have hcard' : (S.erase i).card = k := by
          have := Finset.card_erase_of_mem hi; omega
        refine le_trans ?_ (nonObligOPT_ge_open boxes S v₀ hi)
        refine add_le_add le_rfl (Finset.sum_le_sum fun s _ => ?_)
        refine mul_le_mul_of_nonneg_left ?_ (le_of_lt ((boxes i).prob_pos s))
        rw [ih (S.erase i) hne hcard' (max v₀ ((boxes i).val s))]
        exact max_le_max_right _
          (obligOPT_monotone boxes k (S.erase i) hcard' (le_max_right _ _))

/-! ## Section 3: Exact Rational `2`-Box Weitzman Reversal (`811/50 > 16 > 76/5`) -/

/-- Exact rational lower backup threshold `σ^L = cost / (1 - p)` for a binary `{0, hi}` box with
`0 < cost < (1 - p) * hi` (solving `(1 - p) · σ^L = cost`). -/
def ratBinSigmaL (b : RatBinBox) : ℚ :=
  b.cost / (1 - b.p)

/-- Exact rational mean `μ = p · hi` for a binary `{0, hi}` box. -/
def ratBinMean (b : RatBinBox) : ℚ :=
  b.p * b.hi

/-- Exact rational single-box non-obligatory optimum on binary box `b` from outside option `v`:
`max(v, μ, -c + (1 - p) · v + p · max(v, hi))`. -/
def ratBinSingleNonObligOPT (b : RatBinBox) (v : ℚ) : ℚ :=
  max (max v (ratBinMean b)) (-b.cost + (1 - b.p) * v + b.p * max v b.hi)

/-- Doval `2`-box Weitzman-reversal witness box `A`: `{0, 80}` w.p. `(4/5, 1/5)`, `c_A = 12/5`
(`μ_A = 16`, `σ_A^U = 68`, `σ_A^L = 3`). -/
def doval2BoxA : RatBinBox := ⟨80, 1 / 5, 12 / 5⟩

/-- Doval `2`-box Weitzman-reversal witness box `B`: `{0, 10}` w.p. `(4/5, 1/5)`, `c_B = 9/10`
(`μ_B = 2`, `σ_B^U = 11/2`, `σ_B^L = 9/8`). -/
def doval2BoxB : RatBinBox := ⟨10, 1 / 5, 9 / 10⟩

/-- Exact rational utility of opening `b₁` first followed by optimal non-obligatory continuation on
`b₂`, starting from outside option `v₀`. -/
def evalTwoBoxOrder (b₁ b₂ : RatBinBox) (v₀ : ℚ) : ℚ :=
  -b₁.cost + (1 - b₁.p) * ratBinSingleNonObligOPT b₂ v₀ +
    b₁.p * ratBinSingleNonObligOPT b₂ (max v₀ b₁.hi)

/-- **Doval (2018) `2`-Box Weitzman Reversal Witness (`witness_doval_2box_weitzman_reversal`):**
On `(doval2BoxA, doval2BoxB)`:
1. `σ_A^U = 68 > 11/2 = σ_B^U`, so Weitzman's obligatory index ranks `A` strictly ahead of `B`;
2. `σ_A^L = 3 < 10 < 68 = σ_A^U`, so `X_B = 0` falls strictly below `σ_A^L` (triggering an
   uninspected claim of `A` at `μ_A = 16`) while `X_B = 10` falls strictly inside `(σ_A^L, σ_A^U)`
   (triggering inspection of `A`);
3. Opening `B` first achieves `811/50`, strictly beating both claiming `A` uninspected (`16`) and
   opening `A` first in Weitzman order (`76/5`): **`811/50 > 16 > 76/5`**! -/
theorem witness_doval_2box_weitzman_reversal :
    ratBinMean doval2BoxA = 16 ∧
    doval2BoxA.sigma = 68 ∧
    ratBinSigmaL doval2BoxA = 3 ∧
    ratBinMean doval2BoxB = 2 ∧
    doval2BoxB.sigma = 11 / 2 ∧
    ratBinSigmaL doval2BoxB = 9 / 8 ∧
    doval2BoxB.sigma < doval2BoxA.sigma ∧
    evalTwoBoxOrder doval2BoxB doval2BoxA 0 = 811 / 50 ∧
    max (ratBinMean doval2BoxA) (ratBinMean doval2BoxB) = 16 ∧
    evalTwoBoxOrder doval2BoxA doval2BoxB 0 = 76 / 5 ∧
    ((76 / 5 : ℚ) < 16) ∧ ((16 : ℚ) < 811 / 50) := by
  refine ⟨by norm_num [doval2BoxA, ratBinMean],
    by norm_num [doval2BoxA, RatBinBox.sigma],
    by norm_num [doval2BoxA, ratBinSigmaL],
    by norm_num [doval2BoxB, ratBinMean],
    by norm_num [doval2BoxB, RatBinBox.sigma],
    by norm_num [doval2BoxB, ratBinSigmaL],
    by norm_num [doval2BoxA, doval2BoxB, RatBinBox.sigma],
    by norm_num [evalTwoBoxOrder, doval2BoxA, doval2BoxB, ratBinSingleNonObligOPT, ratBinMean],
    by norm_num [doval2BoxA, doval2BoxB, ratBinMean],
    by norm_num [evalTwoBoxOrder, doval2BoxA, doval2BoxB, ratBinSingleNonObligOPT, ratBinMean],
    by norm_num, by norm_num⟩

/-! ## Section 4: `3`-Box `3`-Point Skipping-Aware Fixed-Order Impossibility (`2269/125 > 2266/125 > 2263/125`) -/

/-- A general finite-support rational Pandora box for exact Bellman DP verification. -/
structure RatFiniteBox where
  -- List of `(value, probability)` atoms on the support.
  supp : List (ℚ × ℚ)
  -- Rational inspection cost.
  cost : ℚ
  deriving DecidableEq, Repr

/-- Exact rational mean `∑ (v, p) ∈ supp, p · v`. -/
def RatFiniteBox.mean (b : RatFiniteBox) : ℚ :=
  (b.supp.map fun vp => vp.2 * vp.1).sum

/-- Exact rational upside surplus `∑ (v, p) ∈ supp, p · max(v - σ, 0)`. -/
def RatFiniteBox.upside (b : RatFiniteBox) (σ : ℚ) : ℚ :=
  (b.supp.map fun vp => vp.2 * max (vp.1 - σ) 0).sum

/-- Exact rational downside surplus `∑ (v, p) ∈ supp, p · max(σ - v, 0)`. -/
def RatFiniteBox.downside (b : RatFiniteBox) (σ : ℚ) : ℚ :=
  (b.supp.map fun vp => vp.2 * max (σ - vp.1) 0).sum

/-- Concrete `3`-box `3`-point Doval skipping-aware fixed-order impossibility instance:
- Box `0` (`A`): `{0, 30}` w.p. `(4/5, 1/5)`, `c_A = 7/5` (`μ_A = 6`, `σ_A^U = 23`, `σ_A^L = 7/4`);
- Box `1` (`B`): `{0, 20}` w.p. `(3/5, 2/5)`, `c_B = 1/5` (`μ_B = 8`, `σ_B^U = 39/2`, `σ_B^L = 1/3`);
- Box `2` (`C`): `{0, 15, 26}` w.p. `(1/5, 3/5, 1/5)`, `c_C = 1/5` (`μ_C = 71/5`, `σ_C^U = 25`,
  `σ_C^L = 1`). -/
def doval3Boxes : Fin 3 → RatFiniteBox
  | ⟨0, _⟩ => ⟨[(0, 4 / 5), (30, 1 / 5)], 7 / 5⟩
  | ⟨1, _⟩ => ⟨[(0, 3 / 5), (20, 2 / 5)], 1 / 5⟩
  | ⟨2, _⟩ => ⟨[(0, 1 / 5), (15, 3 / 5), (26, 1 / 5)], 1 / 5⟩

/-- Maximum over a list of rationals with default base value `base`. -/
def listMaxQ (base : ℚ) : List ℚ → ℚ
  | [] => base
  | x :: xs => max x (listMaxQ base xs)

/-- Exact computable rational Bellman DP for fully adaptive non-obligatory Pandora on `doval3Boxes`
over remaining unopened box list `rem` and current best observed value `best`. -/
def doval3AdaptiveDP : ℕ → List (Fin 3) → ℚ → ℚ
  | 0, _, best => best
  | fuel + 1, rem, best =>
      let vUninsp := listMaxQ best (rem.map fun j => (doval3Boxes j).mean)
      listMaxQ vUninsp (rem.map fun i =>
        -(doval3Boxes i).cost +
          ((doval3Boxes i).supp.map (fun vp =>
            vp.2 * doval3AdaptiveDP fuel (rem.filter (· ≠ i)) (max best vp.1))).sum)

/-- Exact computable rational Bellman DP for a **skipping-aware fixed-order** non-obligatory policy
processing remaining order `ord`, with previously skipped boxes `skipped` still claimable
uninspected (never re-inspected) and current best observed value `best`. -/
def doval3FixedOrderSkipDP : List (Fin 3) → List (Fin 3) → ℚ → ℚ
  | [], skipped, best =>
      listMaxQ best (skipped.map fun j => (doval3Boxes j).mean)
  | i :: rest, skipped, best =>
      let avail := (i :: rest) ++ skipped
      let vStop := listMaxQ best (avail.map fun j => (doval3Boxes j).mean)
      let vInspect :=
        -(doval3Boxes i).cost +
          ((doval3Boxes i).supp.map (fun vp =>
            vp.2 * doval3FixedOrderSkipDP rest skipped (max best vp.1))).sum
      let vSkip := doval3FixedOrderSkipDP rest (i :: skipped) best
      max vStop (max vInspect vSkip)

/-- Utility of opening box `first` on `{first, second}` followed by optimal non-obligatory
continuation on `second`, from outside option `v`. -/
def doval3OpenAB (first second : Fin 3) (v : ℚ) : ℚ :=
  -(doval3Boxes first).cost +
    ((doval3Boxes first).supp.map (fun vp =>
      vp.2 * doval3AdaptiveDP 1 [second] (max v vp.1))).sum

/-- Integer `5`-scaled support atoms `(value, 5 · prob)` for `doval3Boxes`. -/
def doval3Supp5 : Fin 3 → List (ℤ × ℤ)
  | ⟨0, _⟩ => [(0, 4), (30, 1)]
  | ⟨1, _⟩ => [(0, 3), (20, 2)]
  | ⟨2, _⟩ => [(0, 1), (15, 3), (26, 1)]

/-- Integer `5`-scaled cost `5 · c_i` for `doval3Boxes`. -/
def doval3Cost5 : Fin 3 → ℤ
  | ⟨0, _⟩ => 7
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1

/-- Integer `5`-scaled mean `5 · μ_i` for `doval3Boxes` (`(30, 40, 71)`). -/
def doval3Mean5 : Fin 3 → ℤ
  | ⟨0, _⟩ => 30
  | ⟨1, _⟩ => 40
  | ⟨2, _⟩ => 71

/-- Maximum over a list of integers with base value `base`. -/
def listMaxZ (base : ℤ) : List ℤ → ℤ
  | [] => base
  | x :: xs => max x (listMaxZ base xs)

/-- Exact `5^d`-scaled integer adaptive DP for `doval3Boxes` (so at `d = 3`, equals
`125 · doval3AdaptiveDP 3 rem best`), enabling instant kernel `decide` verification. -/
def doval3AdaptiveInt : ℕ → List (Fin 3) → ℤ → ℤ
  | 0, _, best => best
  | d + 1, rem, best =>
      let scale5 : ℤ := ((5 ^ d : ℕ) : ℤ)
      let vUninsp := listMaxZ (5 * scale5 * best) (rem.map fun j => scale5 * doval3Mean5 j)
      listMaxZ vUninsp (rem.map fun i =>
        -(scale5 * doval3Cost5 i) +
          ((doval3Supp5 i).map (fun vp =>
            vp.2 * doval3AdaptiveInt d (rem.filter (· ≠ i)) (max best vp.1))).sum)

/-- Exact `5^(ord.length)`-scaled integer skipping-aware fixed-order DP for `doval3Boxes`
(at `ord.length = 3`, equals `125 · doval3FixedOrderSkipDP ord skipped best`). -/
def doval3FixedOrderSkipInt : List (Fin 3) → List (Fin 3) → ℤ → ℤ
  | [], skipped, best =>
      listMaxZ best (skipped.map fun j => doval3Mean5 j / 5)
  | i :: rest, skipped, best =>
      let scale5 : ℤ := ((5 ^ rest.length : ℕ) : ℤ)
      let avail := (i :: rest) ++ skipped
      let vStop := listMaxZ (5 * scale5 * best) (avail.map fun j => scale5 * doval3Mean5 j)
      let vInspect :=
        -(scale5 * doval3Cost5 i) +
          ((doval3Supp5 i).map (fun vp =>
            vp.2 * doval3FixedOrderSkipInt rest skipped (max best vp.1))).sum
      let vSkip := 5 * doval3FixedOrderSkipInt rest (i :: skipped) best
      max vStop (max vInspect vSkip)

/-- Bridge lemma: `listMaxQ` on scaled rational casts matches `(listMaxZ : ℚ)`. -/
theorem listMaxZ_cast (base : ℤ) (xs : List ℤ) :
    (listMaxZ base xs : ℚ) = listMaxQ (base : ℚ) (xs.map (Int.cast : ℤ → ℚ)) := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
      simp only [listMaxZ, listMaxQ, List.map_cons, Int.cast_max, ih]

/-- Scaling distributivity of `listMaxQ` by a positive rational `s > 0`. -/
theorem mul_listMaxQ {s : ℚ} (hs : 0 ≤ s) (base : ℚ) (xs : List ℚ) :
    s * listMaxQ base xs = listMaxQ (s * base) (xs.map fun x => s * x) := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
      simp only [listMaxQ, List.map_cons, mul_max_of_nonneg _ _ hs, ih]

/-- Exact bridge `doval3AdaptiveInt d rem best = 5^d · doval3AdaptiveDP d rem best`. -/
theorem doval3AdaptiveInt_eq_rat :
    ∀ (d : ℕ) (rem : List (Fin 3)) (best : ℤ),
      (doval3AdaptiveInt d rem best : ℚ) =
        (5 : ℚ) ^ d * doval3AdaptiveDP d rem (best : ℚ)
  | 0, _, best => by simp [doval3AdaptiveInt, doval3AdaptiveDP]
  | d + 1, rem, best => by
      have hpos : (0 : ℚ) ≤ (5 : ℚ) ^ (d + 1) := by positivity
      have hmean : ∀ j : Fin 3, (5 : ℚ) ^ d * (doval3Mean5 j : ℚ) =
          (5 : ℚ) ^ (d + 1) * (doval3Boxes j).mean := fun j => by
        fin_cases j <;> norm_num [doval3Mean5, doval3Boxes, RatFiniteBox.mean, pow_succ] <;> ring
      dsimp only [doval3AdaptiveInt, doval3AdaptiveDP]
      rw [listMaxZ_cast, mul_listMaxQ hpos]
      congr 1
      · rw [listMaxZ_cast, mul_listMaxQ hpos]
        congr 1
        · push_cast; ring
        · simp only [List.map_map]
          refine List.map_congr_left fun j _ => ?_
          dsimp only [Function.comp_apply]
          push_cast
          exact hmean j
      · simp only [List.map_map]
        refine List.map_congr_left fun i _ => ?_
        dsimp only [Function.comp_apply]
        fin_cases i
        · have ih0 := doval3AdaptiveInt_eq_rat d (rem.filter (· ≠ 0)) (max best 0)
          have ih30 := doval3AdaptiveInt_eq_rat d (rem.filter (· ≠ 0)) (max best 30)
          dsimp only [doval3Supp5, doval3Cost5, doval3Boxes] at ih0 ih30 ⊢
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          push_cast at ih0 ih30 ⊢
          rw [ih0, ih30]; ring
        · have ih0 := doval3AdaptiveInt_eq_rat d (rem.filter (· ≠ 1)) (max best 0)
          have ih20 := doval3AdaptiveInt_eq_rat d (rem.filter (· ≠ 1)) (max best 20)
          dsimp only [doval3Supp5, doval3Cost5, doval3Boxes] at ih0 ih20 ⊢
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          push_cast at ih0 ih20 ⊢
          rw [ih0, ih20]; ring
        · have ih0 := doval3AdaptiveInt_eq_rat d (rem.filter (· ≠ 2)) (max best 0)
          have ih15 := doval3AdaptiveInt_eq_rat d (rem.filter (· ≠ 2)) (max best 15)
          have ih26 := doval3AdaptiveInt_eq_rat d (rem.filter (· ≠ 2)) (max best 26)
          dsimp only [doval3Supp5, doval3Cost5, doval3Boxes] at ih0 ih15 ih26 ⊢
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          push_cast at ih0 ih15 ih26 ⊢
          rw [ih0, ih15, ih26]; ring

/-- Helper: exact rational equality for `doval3FixedOrderSkipInt` scaled by `5^(ord.length + 1)`
(using an extra factor of `5` at leaves so `μ_C = 71/5` stays an exact integer!). -/
def doval3FixedOrderSkipInt5 : List (Fin 3) → List (Fin 3) → ℤ → ℤ
  | [], skipped, best =>
      listMaxZ (5 * best) (skipped.map fun j => doval3Mean5 j)
  | i :: rest, skipped, best =>
      let scale5 : ℤ := ((5 ^ rest.length : ℕ) : ℤ)
      let avail := (i :: rest) ++ skipped
      let vStop := listMaxZ (25 * scale5 * best) (avail.map fun j => 5 * scale5 * doval3Mean5 j)
      let vInspect :=
        -(5 * scale5 * doval3Cost5 i) +
          ((doval3Supp5 i).map (fun vp =>
            vp.2 * doval3FixedOrderSkipInt5 rest skipped (max best vp.1))).sum
      let vSkip := 5 * doval3FixedOrderSkipInt5 rest (i :: skipped) best
      max vStop (max vInspect vSkip)

/-- Exact bridge `doval3FixedOrderSkipInt5 ord skipped best = 5^(ord.length + 1) ·
doval3FixedOrderSkipDP ord skipped best`. -/
theorem doval3FixedOrderSkipInt5_eq_rat :
    ∀ (ord skipped : List (Fin 3)) (best : ℤ),
      (doval3FixedOrderSkipInt5 ord skipped best : ℚ) =
        (5 : ℚ) ^ (ord.length + 1) * doval3FixedOrderSkipDP ord skipped (best : ℚ)
  | [], skipped, best => by
      have hpos : (0 : ℚ) ≤ 5 := by norm_num
      dsimp only [doval3FixedOrderSkipInt5, doval3FixedOrderSkipDP, List.length_nil]
      rw [listMaxZ_cast, zero_add, pow_one, mul_listMaxQ hpos]
      congr 1
      · push_cast; ring
      · simp only [List.map_map]
        refine List.map_congr_left fun j _ => ?_
        dsimp only [Function.comp_apply]
        fin_cases j <;> norm_num [doval3Mean5, doval3Boxes, RatFiniteBox.mean]
  | i :: rest, skipped, best => by
      have hpos : (0 : ℚ) ≤ (5 : ℚ) ^ ((i :: rest).length + 1) := by positivity
      have hmean : ∀ j : Fin 3, 5 * (5 : ℚ) ^ rest.length * (doval3Mean5 j : ℚ) =
          (5 : ℚ) ^ ((i :: rest).length + 1) * (doval3Boxes j).mean := fun j => by
        simp only [List.length_cons]
        fin_cases j <;> norm_num [doval3Mean5, doval3Boxes, RatFiniteBox.mean, pow_succ] <;> ring
      dsimp only [doval3FixedOrderSkipInt5, doval3FixedOrderSkipDP]
      rw [Int.cast_max, Int.cast_max, mul_max_of_nonneg _ _ hpos, mul_max_of_nonneg _ _ hpos]
      congr 1
      · rw [listMaxZ_cast, mul_listMaxQ hpos]
        congr 1
        · simp only [List.length_cons]; push_cast; ring
        · simp only [List.map_map]
          refine List.map_congr_left fun j _ => ?_
          dsimp only [Function.comp_apply]
          push_cast
          exact hmean j
      · congr 1
        · fin_cases i
          · have ih0 := doval3FixedOrderSkipInt5_eq_rat rest skipped (max best 0)
            have ih30 := doval3FixedOrderSkipInt5_eq_rat rest skipped (max best 30)
            dsimp only [doval3Supp5, doval3Cost5, doval3Boxes] at ih0 ih30 ⊢
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
              List.length_cons]
            push_cast at ih0 ih30 ⊢
            rw [ih0, ih30]; ring
          · have ih0 := doval3FixedOrderSkipInt5_eq_rat rest skipped (max best 0)
            have ih20 := doval3FixedOrderSkipInt5_eq_rat rest skipped (max best 20)
            dsimp only [doval3Supp5, doval3Cost5, doval3Boxes] at ih0 ih20 ⊢
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
              List.length_cons]
            push_cast at ih0 ih20 ⊢
            rw [ih0, ih20]; ring
          · have ih0 := doval3FixedOrderSkipInt5_eq_rat rest skipped (max best 0)
            have ih15 := doval3FixedOrderSkipInt5_eq_rat rest skipped (max best 15)
            have ih26 := doval3FixedOrderSkipInt5_eq_rat rest skipped (max best 26)
            dsimp only [doval3Supp5, doval3Cost5, doval3Boxes] at ih0 ih15 ih26 ⊢
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
              List.length_cons]
            push_cast at ih0 ih15 ih26 ⊢
            rw [ih0, ih15, ih26]; ring
        · have ihs := doval3FixedOrderSkipInt5_eq_rat rest (i :: skipped) best
          simp only [List.length_cons]
          push_cast
          rw [ihs]; ring

/-- Instant kernel-checked integer DP evaluation for `doval3Boxes` (adaptive + all `6`
skipping-aware fixed-order permutations). -/
theorem witness_doval_3box_int_decide :
    doval3AdaptiveInt 3 [0, 1, 2] 0 = 2269 ∧
    doval3FixedOrderSkipInt5 [2, 1, 0] [] 0 = 11330 ∧
    doval3FixedOrderSkipInt5 [2, 0, 1] [] 0 = 11315 ∧
    doval3FixedOrderSkipInt5 [1, 2, 0] [] 0 = 11305 ∧
    doval3FixedOrderSkipInt5 [0, 1, 2] [] 0 = 11235 ∧
    doval3FixedOrderSkipInt5 [0, 2, 1] [] 0 = 11215 ∧
    doval3FixedOrderSkipInt5 [1, 0, 2] [] 0 = 11210 := by
  decide

/-- **Doval (2018) `3`-Box `3`-Point Skipping-Aware Fixed-Order Impossibility Witness
(`witness_doval_3box_fixed_order_impossibility`):**
Exact rational verification on `doval3Boxes`:
1. Reservation prices satisfy `σ_C = 25 > σ_A = 23 > σ_B = 39/2` (each solving `upside σ_i = c_i`),
   with lower backup thresholds `σ_A^L = 7/4, σ_B^L = 1/3, σ_C^L = 1`;
2. Conditional adaptive order reversal after inspecting `C`:
   - On `X_C = 0`: opening `B → A` (`291/25`) strictly beats opening `A → B` (`11`);
   - On `X_C = 15`: opening `A → B` (`451/25`) strictly beats opening `B → A` (`18`);
3. Global adaptive optimum: **`AdaptiveOPT = 2269/125`**;
4. Exact skipping-aware fixed-order values across **all `6` permutations**:
   - `(C, B, A) = 2266/125` (`BestFixedOrder`),
   - `(C, A, B) = 2263/125` (`WeitzmanOrder`),
   - `(B, C, A) = 2261/125`, `(A, B, C) = 2247/125`, `(A, C, B) = 2243/125`, `(B, A, C) = 2242/125`;
5. Strict impossibility chain:
   **`AdaptiveOPT = 2269/125 > BestFixedOrder = 2266/125 > WeitzmanOrder = 2263/125`**! -/
theorem witness_doval_3box_fixed_order_impossibility :
    (doval3Boxes 2).upside 25 = (doval3Boxes 2).cost ∧
    (doval3Boxes 0).upside 23 = (doval3Boxes 0).cost ∧
    (doval3Boxes 1).upside (39 / 2) = (doval3Boxes 1).cost ∧
    (doval3Boxes 0).downside (7 / 4) = (doval3Boxes 0).cost ∧
    (doval3Boxes 1).downside (1 / 3) = (doval3Boxes 1).cost ∧
    (doval3Boxes 2).downside 1 = (doval3Boxes 2).cost ∧
    doval3OpenAB 1 0 0 = 291 / 25 ∧
    doval3OpenAB 0 1 0 = 11 ∧
    doval3OpenAB 0 1 15 = 451 / 25 ∧
    doval3OpenAB 1 0 15 = 18 ∧
    doval3AdaptiveDP 3 [0, 1, 2] 0 = 2269 / 125 ∧
    doval3FixedOrderSkipDP [2, 1, 0] [] 0 = 2266 / 125 ∧
    doval3FixedOrderSkipDP [2, 0, 1] [] 0 = 2263 / 125 ∧
    doval3FixedOrderSkipDP [1, 2, 0] [] 0 = 2261 / 125 ∧
    doval3FixedOrderSkipDP [0, 1, 2] [] 0 = 2247 / 125 ∧
    doval3FixedOrderSkipDP [0, 2, 1] [] 0 = 2243 / 125 ∧
    doval3FixedOrderSkipDP [1, 0, 2] [] 0 = 2242 / 125 ∧
    ((2263 / 125 : ℚ) < 2266 / 125) ∧ ((2266 / 125 : ℚ) < 2269 / 125) := by
  obtain ⟨ha, hf1, hf2, hf3, hf4, hf5, hf6⟩ := witness_doval_3box_int_decide
  have hAdapt : doval3AdaptiveDP 3 [0, 1, 2] 0 = 2269 / 125 := by
    have h := doval3AdaptiveInt_eq_rat 3 [0, 1, 2] 0
    rw [ha] at h; norm_num at h; linarith
  have hF1 : doval3FixedOrderSkipDP [2, 1, 0] [] 0 = 2266 / 125 := by
    have h := doval3FixedOrderSkipInt5_eq_rat [2, 1, 0] [] 0
    rw [hf1] at h; norm_num at h; linarith
  have hF2 : doval3FixedOrderSkipDP [2, 0, 1] [] 0 = 2263 / 125 := by
    have h := doval3FixedOrderSkipInt5_eq_rat [2, 0, 1] [] 0
    rw [hf2] at h; norm_num at h; linarith
  have hF3 : doval3FixedOrderSkipDP [1, 2, 0] [] 0 = 2261 / 125 := by
    have h := doval3FixedOrderSkipInt5_eq_rat [1, 2, 0] [] 0
    rw [hf3] at h; norm_num at h; linarith
  have hF4 : doval3FixedOrderSkipDP [0, 1, 2] [] 0 = 2247 / 125 := by
    have h := doval3FixedOrderSkipInt5_eq_rat [0, 1, 2] [] 0
    rw [hf4] at h; norm_num at h; linarith
  have hF5 : doval3FixedOrderSkipDP [0, 2, 1] [] 0 = 2243 / 125 := by
    have h := doval3FixedOrderSkipInt5_eq_rat [0, 2, 1] [] 0
    rw [hf5] at h; norm_num at h; linarith
  have hF6 : doval3FixedOrderSkipDP [1, 0, 2] [] 0 = 2242 / 125 := by
    have h := doval3FixedOrderSkipInt5_eq_rat [1, 0, 2] [] 0
    rw [hf6] at h; norm_num at h; linarith
  refine ⟨by norm_num [doval3Boxes, RatFiniteBox.upside],
    by norm_num [doval3Boxes, RatFiniteBox.upside],
    by norm_num [doval3Boxes, RatFiniteBox.upside],
    by norm_num [doval3Boxes, RatFiniteBox.downside],
    by norm_num [doval3Boxes, RatFiniteBox.downside],
    by norm_num [doval3Boxes, RatFiniteBox.downside],
    by norm_num [doval3OpenAB, doval3AdaptiveDP, doval3Boxes, RatFiniteBox.mean, listMaxQ],
    by norm_num [doval3OpenAB, doval3AdaptiveDP, doval3Boxes, RatFiniteBox.mean, listMaxQ],
    by norm_num [doval3OpenAB, doval3AdaptiveDP, doval3Boxes, RatFiniteBox.mean, listMaxQ],
    by norm_num [doval3OpenAB, doval3AdaptiveDP, doval3Boxes, RatFiniteBox.mean, listMaxQ],
    hAdapt, hF1, hF2, hF3, hF4, hF5, hF6, by norm_num, by norm_num⟩

end PNP.DovalNonObligatoryPandoraTwoThresholdCore
