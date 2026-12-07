/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import PNP.MeyersonOnlineFacilityLocationCore
import PNP.FotakisOnlineFacilityPrimalDualCore
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Lemmas
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Online Facility Location: Tight `Θ(log n / log log n)` HST Lower Bound & Incremental Merging

This module establishes the matching asymptotic lower bound and irrevocability dichotomy for online
metric facility location:

1. **Hierarchically Separated Trees `T_{m, h}` (`HSTNode`, `hstMetric`):**
   An explicit finite tree metric of height `h` and branching factor `m ≥ 2` with exponentially
   decaying level-`r` edge lengths `e_r = f / m^{r+1}` (`0 ≤ r < h`), proved to satisfy all
   metric-space axioms (`MetricData (HSTNode m h)`), exact ancestor-descendant distance formulas,
   and outside-subtree distance lower bounds `m^i · d(v_i, u) ≥ f`.
2. **`Fotakis '08` Tight `Θ(log n / log log n)` Deterministic & Randomized Yao Minimax Lower Bound
   (Dimitris Fotakis, *"On the Competitive Ratio for Online Facility Location"*, Algorithmica
   50(1):1–57, 2008; `doi:10.1007/s00453-007-9049-y`):**
   - **Deep-Opening Cancellation Identity (`fotakis08_deep_opening_cancellation`):**
     For every branching factor `m ≥ 2` and depth offset `d ≥ 0`,
     `∑_{k=0}^d m^{-k} (1 - ∑_{t=1}^{d-k} m^{-t}) = 1 - ∑_{s=2}^d (s - 1) m^{-s} ≤ 1`,
     with exact equality `= 1` at `d ∈ {0, 1}` and strict penalty `> 0` for all `d ≥ 2`.
   - **Universal Deterministic Average-Cost Lower Bound (`fotakis08_det_avg_ge_h_plus_1_f`):**
     Every prefix-adaptive deterministic online algorithm on `T_{m, h}` incurs average cost at
     least `(h + 1) f` over uniformly random root-to-leaf demand paths (`n_i = m^i` demands at
     level `i`), achieved with exact equality `= (h + 1) f` by the canonical root-only algorithm
     (exact DP value **`27 = (2 + 1) · 9`** on `T_{3, 2}`).
   - **Randomized Yao Minimax Lower Bound (`fotakis08_randomized_yao_lower_bound`) & Certified
     Concrete Ratios (`fotakis08_certified_ratios_h5_h7`):**
     At `m = h + 1`, offline `OPT < 2 f`, yielding competitive ratio `> (h + 1) / 2` against every
     randomized online algorithm, certified to **`3.0612 < 46656 / 15241 < 3.0613`** at `h = 5`
     (`m = 6`) and **`4.0412 < 16777216 / 4151505 < 4.0413`** at `h = 7` (`m = 8`), and
     asymptotically **`≥ (1 / 4) · (log n / log log n)`** for all `h ≥ 2`.
   - **Matching `O(log n / log log n)` Deterministic Upper Bound
     (`abuvh04_matched_log_over_loglog_ub`):**
     Balancing the general `B`-scale hierarchical partition algorithm from
     `PNP.FotakisOnlineFacilityPrimalDualCore` at `B = ⌈2 log n / log log n⌉` yields a matching
     `O(log n / log log n)` upper bound (`≤ (64 log n / log log n + 60) · OPT` on the `1D`
     `B`-adic grid for all `n ≥ 16`), closing the tight `Θ(log n / log log n)` characterization.
3. **`Fotakis '06` Incremental Facility Merging (`O(1)`-Competitive, `< 2 f` on `T_{m, h}`,
   Dimitris Fotakis, *"Incremental algorithms for Facility Location and k-Median"*, Theoretical
   Computer Science 361(2–3):275–313, 2006; `doi:10.1016/j.tcs.2006.05.015`):**
   - **Irrevocability Isolation on `T_{m, h}` (`fotakis06_incremental_tmh_lt_two_f`):**
     Permitting strictly-monotone cluster merging (zero splits) collapses the `T_{m, h}` cost from
     `(h + 1) f` (`27`, `46656`, `16777216`) all the way to `OPT < 2 f` (`16 < 18`,
     `15241 < 15552`, `4151505 < 4194304`), isolating irrevocability as the exact driver of
     `Fotakis '08`'s `Ω(log n / log log n)` barrier.
   - **General `(ADD + MERGE)`-Stability `5`-Approximation (`fotakis06_add_merge_five_competitive`):**
     Over any metric space `(X, M)`, any ADD-stable and MERGE-stable clustering satisfies
     `C(ALG) ≤ F(OPT) + C(OPT)`, `F(ALG) ≤ F(OPT) + 2 C(ALG) + 2 C(OPT)`, and
     `F(ALG) + C(ALG) ≤ 4 F(OPT) + 5 C(OPT) ≤ 5 · OPT`.
   - **Monotone Phase-Doubling Coarsening (`fotakis06_monotone_coarsening_geometric_bound`):**
     Exact geometric recurrence proving `E_p ≤ (α r / (r - α)) · OPT(U_p)` (in particular
     `E_p ≤ 6 · OPT` at `α = 3, r = 6`) for strictly-monotone weighted-super-demand coarsening.

## External Prior-Art Credit

Offline LP/hardness, game-theoretic, and Euclidean facility location files exist in external Lean 4
repositories:
- `facebookresearch/atlas-lean`
  (`https://github.com/facebookresearch/atlas-lean/tree/2ad3174227de761d00a1151ad6bd8703c5eaef53`,
  `Domains/OperationsResearch/FacilityLocation/FacilityLocationLP.lean`)
- `google-deepmind/formal-papers`
  (`https://github.com/google-deepmind/formal-papers/tree/91adefe6461210c45db016e24d90cbff62062886`,
  `PaperLib/Computability/Complexity/FacilityLocationHardness.lean`)
- `cslib-community/cslib-frontier`
  (`https://github.com/cslib-community/cslib-frontier/tree/5ccb1db8a18e4f14d3f66bf5d57faf44fe511afa`,
  `CslibFrontier/GameTheory/Mechanism/FacilityLocation/{Basic,Tree}.lean`)
- `zianyan233/circle-facility-location`
  (`https://github.com/zianyan233/circle-facility-location/tree/e12e14279ae050ad888061ac8d9a76e7d40a704b`)
- `zianyan233/euclidean-lp-facility-location`
  (`https://github.com/zianyan233/euclidean-lp-facility-location/tree/2e7a8febf62357664d0da053e3e150258fb88d64`)

None formalize online HST Yao minimax lower bounds (`Fotakis '08`) or incremental facility-merging
competitiveness (`Fotakis '06`); all proofs in this module are original.
-/

open scoped BigOperators

namespace PNP.OnlineFacilityHSTLowerBoundAndIncrementalTheorem

open PNP.MeyersonOnlineFacilityLocationCore
open PNP.FotakisOnlineFacilityPrimalDualCore

/-! ## Section 1: Hierarchically Separated Trees `T_{m, h}` -/

/-- A node of the complete `m`-ary hierarchically separated tree `T_{m, h}` of height `h`:
a level `k ∈ {0, ..., h}` together with the `k`-step branching address `Fin k → Fin m`. -/
abbrev HSTNode (m h : ℕ) := Σ k : Fin (h + 1), (Fin k.val → Fin m)

/-- Extensionality for `HSTNode m h` avoiding heterogeneous equality on dependent addresses. -/
theorem hstNode_ext {m h : ℕ} {u v : HSTNode m h} (hl : u.1 = v.1)
    (hf : ∀ (i : ℕ) (hiu : i < u.1.val) (hiv : i < v.1.val), u.2 ⟨i, hiu⟩ = v.2 ⟨i, hiv⟩) :
    u = v := by
  rcases u with ⟨k, fu⟩
  rcases v with ⟨k', fv⟩
  dsimp only at hl hf
  subst hl
  congr 1
  funext i
  exact hf i.val i.isLt i.isLt

/-- Root node (level `0`) of `T_{m, h}`. -/
def hstRoot (m h : ℕ) : HSTNode m h :=
  ⟨⟨0, Nat.zero_lt_succ h⟩, fun i => Fin.elim0 i⟩

/-- Level-`k` node along a root-to-leaf path `p : Fin h → Fin m`. -/
def pathNode {m h : ℕ} (p : Fin h → Fin m) (k : Fin (h + 1)) : HSTNode m h :=
  ⟨k, fun i => p ⟨i.val, lt_of_lt_of_le i.isLt (Nat.lt_succ_iff.mp k.isLt)⟩⟩

/-- Ancestor of node `u` at level `i ≤ u.1.val`. -/
def prefixNode {m h : ℕ} (u : HSTNode m h) (i : ℕ) (hi : i ≤ u.1.val) : HSTNode m h :=
  ⟨⟨i, lt_of_le_of_lt hi u.1.isLt⟩, fun j => u.2 ⟨j.val, lt_of_lt_of_le j.isLt hi⟩⟩

/-- Smallest index `i < k` where `eq i = false`, or `k` if `eq i = true` for all `i : Fin k`. -/
def firstMismatch : (k : ℕ) → (Fin k → Bool) → ℕ
  | 0, _ => 0
  | k + 1, eq => if eq 0 then 1 + firstMismatch k (fun i => eq i.succ) else 0

/-- `firstMismatch k eq ≤ k`. -/
theorem firstMismatch_le (k : ℕ) (eq : Fin k → Bool) : firstMismatch k eq ≤ k := by
  induction k with
  | zero => exact le_refl 0
  | succ k ih =>
      unfold firstMismatch
      split_ifs
      · have := ih (fun i => eq i.succ); omega
      · omega

/-- Every index strictly below `firstMismatch k eq` satisfies `eq i = true`. -/
theorem firstMismatch_lt_true (k : ℕ) (eq : Fin k → Bool) :
    ∀ i : Fin k, i.val < firstMismatch k eq → eq i = true := by
  induction k with
  | zero => intro i; exact Fin.elim0 i
  | succ k ih =>
      intro i hi
      unfold firstMismatch at hi
      cases h0 : eq 0 with
      | false =>
          simp only [h0, Bool.false_eq_true, ↓reduceIte] at hi
          omega
      | true =>
          simp only [h0, ↓reduceIte] at hi
          cases i using Fin.cases with
          | zero => exact h0
          | succ j =>
              have hj : j.val < firstMismatch k (fun t => eq t.succ) := by
                have : j.succ.val = j.val + 1 := Fin.val_succ j
                omega
              exact ih (fun t => eq t.succ) j hj

/-- If `firstMismatch k eq < k`, then `eq` is `false` at index `firstMismatch k eq`. -/
theorem firstMismatch_at_false (k : ℕ) (eq : Fin k → Bool)
    (hlt : firstMismatch k eq < k) : eq ⟨firstMismatch k eq, hlt⟩ = false := by
  induction k with
  | zero => omega
  | succ k ih =>
      cases h0 : eq 0 with
      | false =>
          have hfm : firstMismatch (k + 1) eq = 0 := by
            simp [firstMismatch, h0]
          have : (⟨firstMismatch (k + 1) eq, hlt⟩ : Fin (k + 1)) = 0 := Fin.ext hfm
          rw [this]; exact h0
      | true =>
          have hfm : firstMismatch (k + 1) eq = 1 + firstMismatch k (fun t => eq t.succ) := by
            simp [firstMismatch, h0]
          have hlt' : firstMismatch k (fun t => eq t.succ) < k := by omega
          have heq_idx : (⟨firstMismatch (k + 1) eq, hlt⟩ : Fin (k + 1)) =
              (⟨firstMismatch k (fun t => eq t.succ), hlt'⟩ : Fin k).succ := by
            apply Fin.ext; simp [hfm]; omega
          rw [heq_idx]
          exact ih (fun t => eq t.succ) hlt'

/-- If `eq i = true` for all `i < t` (with `t ≤ k`), then `t ≤ firstMismatch k eq`. -/
theorem le_firstMismatch_of_all_true (k : ℕ) (eq : Fin k → Bool) {t : ℕ} (ht : t ≤ k)
    (hall : ∀ i : Fin k, i.val < t → eq i = true) : t ≤ firstMismatch k eq := by
  by_contra hlt
  push Not at hlt
  have hfm_lt : firstMismatch k eq < k := lt_of_lt_of_le hlt ht
  have hfalse := firstMismatch_at_false k eq hfm_lt
  have htrue := hall ⟨firstMismatch k eq, hfm_lt⟩ hlt
  rw [htrue] at hfalse
  simp at hfalse

/-- If `eq₁` and `eq₂` agree pointwise, then `firstMismatch k eq₁ = firstMismatch k eq₂`. -/
theorem firstMismatch_congr (k : ℕ) {eq₁ eq₂ : Fin k → Bool} (h : ∀ i, eq₁ i = eq₂ i) :
    firstMismatch k eq₁ = firstMismatch k eq₂ := by
  have heq : eq₁ = eq₂ := funext h
  rw [heq]

/-- Level of the lowest common ancestor (LCA) of two nodes `u, v : HSTNode m h`. -/
def lcaLevel {m h : ℕ} (u v : HSTNode m h) : ℕ :=
  firstMismatch (min u.1.val v.1.val) (fun i =>
    decide (u.2 ⟨i.val, lt_of_lt_of_le i.isLt (Nat.min_le_left _ _)⟩ =
            v.2 ⟨i.val, lt_of_lt_of_le i.isLt (Nat.min_le_right _ _)⟩))

/-- `lcaLevel u v ≤ u.1.val`. -/
theorem lcaLevel_le_left {m h : ℕ} (u v : HSTNode m h) : lcaLevel u v ≤ u.1.val :=
  le_trans (firstMismatch_le _ _) (Nat.min_le_left _ _)

/-- `lcaLevel u v ≤ v.1.val`. -/
theorem lcaLevel_le_right {m h : ℕ} (u v : HSTNode m h) : lcaLevel u v ≤ v.1.val :=
  le_trans (firstMismatch_le _ _) (Nat.min_le_right _ _)

/-- `lcaLevel u u = u.1.val`. -/
theorem lcaLevel_self {m h : ℕ} (u : HSTNode m h) : lcaLevel u u = u.1.val := by
  apply le_antisymm (lcaLevel_le_left u u)
  unfold lcaLevel
  apply le_firstMismatch_of_all_true
  · simp
  · intro i _; simp

/-- `lcaLevel u v = lcaLevel v u`. -/
theorem lcaLevel_comm {m h : ℕ} (u v : HSTNode m h) : lcaLevel u v = lcaLevel v u := by
  unfold lcaLevel
  have hmin : min u.1.val v.1.val = min v.1.val u.1.val := Nat.min_comm _ _
  apply le_antisymm
  · apply le_firstMismatch_of_all_true
    · rw [← hmin]; exact firstMismatch_le _ _
    · intro i hi
      have hi' : i.val < min u.1.val v.1.val := by
        have := firstMismatch_le (min u.1.val v.1.val) (fun j =>
          decide (u.2 ⟨j.val, lt_of_lt_of_le j.isLt (Nat.min_le_left _ _)⟩ =
                  v.2 ⟨j.val, lt_of_lt_of_le j.isLt (Nat.min_le_right _ _)⟩))
        omega
      have ht := firstMismatch_lt_true _ _ ⟨i.val, hi'⟩ hi
      simp only [decide_eq_true_eq] at ht ⊢
      exact ht.symm
  · apply le_firstMismatch_of_all_true
    · rw [hmin]; exact firstMismatch_le _ _
    · intro i hi
      have hi' : i.val < min v.1.val u.1.val := by
        have := firstMismatch_le (min v.1.val u.1.val) (fun j =>
          decide (v.2 ⟨j.val, lt_of_lt_of_le j.isLt (Nat.min_le_left _ _)⟩ =
                  u.2 ⟨j.val, lt_of_lt_of_le j.isLt (Nat.min_le_right _ _)⟩))
        omega
      have ht := firstMismatch_lt_true _ _ ⟨i.val, hi'⟩ hi
      simp only [decide_eq_true_eq] at ht ⊢
      exact ht.symm

/-- Nodes `u` and `v` agree on every address coordinate strictly below `lcaLevel u v`. -/
theorem lcaLevel_agree {m h : ℕ} (u v : HSTNode m h) {i : ℕ} (hi : i < lcaLevel u v) :
    u.2 ⟨i, lt_of_lt_of_le hi (lcaLevel_le_left u v)⟩ =
    v.2 ⟨i, lt_of_lt_of_le hi (lcaLevel_le_right u v)⟩ := by
  have him : i < min u.1.val v.1.val := lt_of_lt_of_le hi (firstMismatch_le _ _)
  have ht := firstMismatch_lt_true _ _ ⟨i, him⟩ hi
  simpa only [decide_eq_true_eq] using ht

/-- Ultrametric LCA transitivity: `min (lcaLevel u v) (lcaLevel v w) ≤ lcaLevel u w`. -/
theorem lcaLevel_min_le_trans {m h : ℕ} (u v w : HSTNode m h) :
    min (lcaLevel u v) (lcaLevel v w) ≤ lcaLevel u w := by
  change min (lcaLevel u v) (lcaLevel v w) ≤
    firstMismatch (min u.1.val w.1.val) (fun i =>
      decide (u.2 ⟨i.val, lt_of_lt_of_le i.isLt (Nat.min_le_left _ _)⟩ =
              w.2 ⟨i.val, lt_of_lt_of_le i.isLt (Nat.min_le_right _ _)⟩))
  apply le_firstMismatch_of_all_true
  · have h1 := lcaLevel_le_left u v
    have h2 := lcaLevel_le_right v w
    omega
  · intro i hi
    have hi1 : i.val < lcaLevel u v := lt_of_lt_of_le hi (Nat.min_le_left _ _)
    have hi2 : i.val < lcaLevel v w := lt_of_lt_of_le hi (Nat.min_le_right _ _)
    have heq1 := lcaLevel_agree u v hi1
    have heq2 := lcaLevel_agree v w hi2
    simp only [decide_eq_true_eq]
    exact heq1.trans heq2

/-- Length `f / m^{r + 1}` of each edge from level `r` to level `r + 1` in `T_{m, h}`. -/
def edgeLen (m : ℕ) (f : ℚ) (r : ℕ) : ℚ :=
  f / (m : ℚ) ^ (r + 1)

/-- Positivity of `edgeLen m f r` when `2 ≤ m` and `0 < f`. -/
theorem edgeLen_pos {m : ℕ} {f : ℚ} (hm : 2 ≤ m) (hf : 0 < f) (r : ℕ) :
    0 < edgeLen m f r := by
  unfold edgeLen
  have hm0 : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (show 0 < m by omega)
  positivity

/-- Tree-path distance in `T_{m, h}`: sum of edge lengths from `u` up to `LCA(u, v)` and down
to `v`. -/
def hstDist {m h : ℕ} (f : ℚ) (u v : HSTNode m h) : ℚ :=
  (∑ r ∈ Finset.Ico (lcaLevel u v) u.1.val, edgeLen m f r) +
  (∑ r ∈ Finset.Ico (lcaLevel u v) v.1.val, edgeLen m f r)

/-- Exact `MetricData` structure on the hierarchically separated tree `T_{m, h}` (`m ≥ 2, f > 0`). -/
def hstMetric (m h : ℕ) (f : ℚ) (hm : 2 ≤ m) (hf : 0 < f) : MetricData (HSTNode m h) where
  dist := hstDist f
  dist_self u := by
    unfold hstDist
    rw [lcaLevel_self u, Finset.Ico_self, Finset.sum_empty, add_zero]
  dist_symm u v := by
    unfold hstDist
    rw [lcaLevel_comm u v, add_comm]
  dist_nonneg u v := by
    unfold hstDist
    have hnn : ∀ r, 0 ≤ edgeLen m f r := fun r => le_of_lt (edgeLen_pos hm hf r)
    exact add_nonneg (Finset.sum_nonneg (fun r _ => hnn r)) (Finset.sum_nonneg (fun r _ => hnn r))
  dist_triangle u v w := by
    unfold hstDist
    have hnn : ∀ r, 0 ≤ edgeLen m f r := fun r => le_of_lt (edgeLen_pos hm hf r)
    set a := lcaLevel u v
    set b := lcaLevel v w
    set c := lcaLevel u w
    have hmin : min a b ≤ c := lcaLevel_min_le_trans u v w
    have hav : a ≤ v.1.val := lcaLevel_le_right u v
    have hbv : b ≤ v.1.val := lcaLevel_le_left v w
    by_cases hab : a ≤ b
    · have hac : a ≤ c := by omega
      have hsub1 : Finset.Ico c u.1.val ⊆ Finset.Ico a u.1.val :=
        Finset.Ico_subset_Ico_left hac
      have hle1 : ∑ r ∈ Finset.Ico c u.1.val, edgeLen m f r ≤
          ∑ r ∈ Finset.Ico a u.1.val, edgeLen m f r :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub1 (fun r _ _ => hnn r)
      have hsub2 : Finset.Ico c w.1.val ⊆ Finset.Ico a v.1.val ∪ Finset.Ico b w.1.val := by
        intro r hr
        simp only [Finset.mem_Ico, Finset.mem_union] at hr ⊢
        by_cases hrb : r < b
        · left; omega
        · right; omega
      have hle2 : ∑ r ∈ Finset.Ico c w.1.val, edgeLen m f r ≤
          (∑ r ∈ Finset.Ico a v.1.val, edgeLen m f r) +
          (∑ r ∈ Finset.Ico b w.1.val, edgeLen m f r) := by
        calc
          ∑ r ∈ Finset.Ico c w.1.val, edgeLen m f r
            ≤ ∑ r ∈ Finset.Ico a v.1.val ∪ Finset.Ico b w.1.val, edgeLen m f r :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun r _ _ => hnn r)
          _ ≤ (∑ r ∈ Finset.Ico a v.1.val, edgeLen m f r) +
              (∑ r ∈ Finset.Ico b w.1.val, edgeLen m f r) := by
              have hui := Finset.sum_union_inter
                (s₁ := Finset.Ico a v.1.val) (s₂ := Finset.Ico b w.1.val) (f := edgeLen m f)
              have hinter_nn : 0 ≤ ∑ r ∈ Finset.Ico a v.1.val ∩ Finset.Ico b w.1.val,
                  edgeLen m f r := Finset.sum_nonneg (fun r _ => hnn r)
              linarith
      have hbv_nn : 0 ≤ ∑ r ∈ Finset.Ico b v.1.val, edgeLen m f r :=
        Finset.sum_nonneg (fun r _ => hnn r)
      linarith
    · have hba : b ≤ a := by omega
      have hbc : b ≤ c := by omega
      have hsub2 : Finset.Ico c w.1.val ⊆ Finset.Ico b w.1.val :=
        Finset.Ico_subset_Ico_left hbc
      have hle2 : ∑ r ∈ Finset.Ico c w.1.val, edgeLen m f r ≤
          ∑ r ∈ Finset.Ico b w.1.val, edgeLen m f r :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun r _ _ => hnn r)
      have hsub1 : Finset.Ico c u.1.val ⊆ Finset.Ico a u.1.val ∪ Finset.Ico b v.1.val := by
        intro r hr
        simp only [Finset.mem_Ico, Finset.mem_union] at hr ⊢
        by_cases hra : r < a
        · right; omega
        · left; omega
      have hle1 : ∑ r ∈ Finset.Ico c u.1.val, edgeLen m f r ≤
          (∑ r ∈ Finset.Ico a u.1.val, edgeLen m f r) +
          (∑ r ∈ Finset.Ico b v.1.val, edgeLen m f r) := by
        calc
          ∑ r ∈ Finset.Ico c u.1.val, edgeLen m f r
            ≤ ∑ r ∈ Finset.Ico a u.1.val ∪ Finset.Ico b v.1.val, edgeLen m f r :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub1 (fun r _ _ => hnn r)
          _ ≤ (∑ r ∈ Finset.Ico a u.1.val, edgeLen m f r) +
              (∑ r ∈ Finset.Ico b v.1.val, edgeLen m f r) := by
              have hui := Finset.sum_union_inter
                (s₁ := Finset.Ico a u.1.val) (s₂ := Finset.Ico b v.1.val) (f := edgeLen m f)
              have hinter_nn : 0 ≤ ∑ r ∈ Finset.Ico a u.1.val ∩ Finset.Ico b v.1.val,
                  edgeLen m f r := Finset.sum_nonneg (fun r _ => hnn r)
              linarith
      have hav_nn : 0 ≤ ∑ r ∈ Finset.Ico a v.1.val, edgeLen m f r :=
        Finset.sum_nonneg (fun r _ => hnn r)
      linarith

/-- Predicate `inSubtree v u`: `u` lies in the subtree rooted at `v` (equivalently `lcaLevel v u =
v.1.val`). -/
def inSubtree {m h : ℕ} (v u : HSTNode m h) : Prop :=
  lcaLevel v u = v.1.val

instance {m h : ℕ} (v u : HSTNode m h) : Decidable (inSubtree v u) :=
  inferInstanceAs (Decidable (lcaLevel v u = v.1.val))

/-- If `inSubtree v u`, then `v.1.val ≤ u.1.val` and `prefixNode u v.1.val hle = v`. -/
theorem inSubtree_prefix {m h : ℕ} {v u : HSTNode m h} (hsub : inSubtree v u) :
    ∃ hle : v.1.val ≤ u.1.val, prefixNode u v.1.val hle = v := by
  have hle : v.1.val ≤ u.1.val := by
    have := lcaLevel_le_right v u; unfold inSubtree at hsub; omega
  refine ⟨hle, ?_⟩
  apply hstNode_ext
  · exact Fin.ext rfl
  · intro i hiu hiv
    have hi : i < lcaLevel v u := by unfold inSubtree at hsub; omega
    exact (lcaLevel_agree v u hi).symm

/-- Converse: if `v.1.val ≤ u.1.val` and `prefixNode u v.1.val hle = v`, then `inSubtree v u`. -/
theorem inSubtree_of_prefix {m h : ℕ} {v u : HSTNode m h} (hle : v.1.val ≤ u.1.val)
    (hp : prefixNode u v.1.val hle = v) : inSubtree v u := by
  unfold inSubtree
  apply le_antisymm (lcaLevel_le_left v u)
  unfold lcaLevel
  apply le_firstMismatch_of_all_true
  · omega
  · intro i hi
    simp only [decide_eq_true_eq]
    rcases v with ⟨kv, fv⟩
    dsimp only [prefixNode] at hp ⊢
    have hfun : (fun j : Fin kv.val => u.2 ⟨j.val, lt_of_lt_of_le j.isLt hle⟩) = fv :=
      eq_of_heq (Sigma.mk.inj_iff.mp hp).2
    exact (congrFun hfun ⟨i.val, hi⟩).symm

/-- `inSubtree` is transitive. -/
theorem inSubtree_trans {m h : ℕ} {a b c : HSTNode m h}
    (hab : inSubtree a b) (hbc : inSubtree b c) : inSubtree a c := by
  unfold inSubtree at hab hbc ⊢
  apply le_antisymm (lcaLevel_le_left a c)
  have h1 := lcaLevel_min_le_trans a b c
  have h2 := lcaLevel_le_right a b
  omega

/-- Every node along a path `p` at level `i ≥ j` lies in the subtree of `pathNode p j`. -/
theorem pathNode_inSubtree {m h : ℕ} (p : Fin h → Fin m) {j i : Fin (h + 1)} (hji : j ≤ i) :
    inSubtree (pathNode p j) (pathNode p i) := by
  apply inSubtree_of_prefix (show (pathNode p j).1.val ≤ (pathNode p i).1.val from hji)
  apply hstNode_ext
  · exact Fin.ext rfl
  · intro t _ _; rfl

/-- Exact ancestor-descendant distance formula in `T_{m, h}`: if `inSubtree v u`, then
`m^{v.1} · hstDist f v u = f · ∑_{t=0}^{u.1 - v.1 - 1} 1 / m^{t + 1}`. -/
theorem hstDist_of_inSubtree {m h : ℕ} {f : ℚ} (hm : 2 ≤ m) {v u : HSTNode m h}
    (hsub : inSubtree v u) :
    (m : ℚ) ^ v.1.val * hstDist f v u =
      f * ∑ t ∈ Finset.range (u.1.val - v.1.val), 1 / (m : ℚ) ^ (t + 1) := by
  have hle : v.1.val ≤ u.1.val := by
    have := lcaLevel_le_right v u; unfold inSubtree at hsub; omega
  have hmne : (m : ℚ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  unfold hstDist
  rw [hsub, Finset.Ico_self, Finset.sum_empty, zero_add]
  rw [Finset.mul_sum, Finset.mul_sum]
  symm
  apply Finset.sum_bij (fun t _ => v.1.val + t)
  · intro t ht
    rw [Finset.mem_range] at ht
    rw [Finset.mem_Ico]; omega
  · intro a _ b _ hab; omega
  · intro r hr
    rw [Finset.mem_Ico] at hr
    exact ⟨r - v.1.val, Finset.mem_range.mpr (by omega), by omega⟩
  · intro t _
    unfold edgeLen
    have hpow : (m : ℚ) ^ (v.1.val + t + 1) = (m : ℚ) ^ v.1.val * (m : ℚ) ^ (t + 1) := by
      rw [add_assoc, pow_add]
    rw [hpow]
    field_simp [hmne]

/-- Outside-subtree distance lower bound: if `¬ inSubtree v u`, then
`f ≤ m^{v.1} · hstDist f v u`, so `u` offers zero connection-cost savings for demands at `v`. -/
theorem hstDist_of_not_inSubtree {m h : ℕ} {f : ℚ} (hm : 2 ≤ m) (hf : 0 < f)
    {v u : HSTNode m h} (hnot : ¬ inSubtree v u) :
    f ≤ (m : ℚ) ^ v.1.val * hstDist f v u := by
  have hlt : lcaLevel v u < v.1.val := lt_of_le_of_ne (lcaLevel_le_left v u) hnot
  have hv_pos : 1 ≤ v.1.val := by omega
  have hmem : v.1.val - 1 ∈ Finset.Ico (lcaLevel v u) v.1.val := by
    rw [Finset.mem_Ico]; omega
  have hnn : ∀ r, 0 ≤ edgeLen m f r := fun r => le_of_lt (edgeLen_pos hm hf r)
  have hterm : edgeLen m f (v.1.val - 1) ≤ hstDist f v u := by
    unfold hstDist
    have h1 : edgeLen m f (v.1.val - 1) ≤
        ∑ r ∈ Finset.Ico (lcaLevel v u) v.1.val, edgeLen m f r :=
      Finset.single_le_sum (f := edgeLen m f) (fun r _ => hnn r) hmem
    have h2 : 0 ≤ ∑ r ∈ Finset.Ico (lcaLevel v u) u.1.val, edgeLen m f r :=
      Finset.sum_nonneg (fun r _ => hnn r)
    linarith
  have hmne : (m : ℚ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hmpos : (0 : ℚ) < (m : ℚ) ^ v.1.val := by
    have : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (show 0 < m by omega)
    positivity
  have heq : (m : ℚ) ^ v.1.val * edgeLen m f (v.1.val - 1) = f := by
    unfold edgeLen
    have hidx : v.1.val - 1 + 1 = v.1.val := by omega
    rw [hidx]
    field_simp [hmne]
  calc
    f = (m : ℚ) ^ v.1.val * edgeLen m f (v.1.val - 1) := heq.symm
    _ ≤ (m : ℚ) ^ v.1.val * hstDist f v u :=
      mul_le_mul_of_nonneg_left hterm (le_of_lt hmpos)

/-- Exact count of root-to-leaf paths passing through any fixed node `w` at level `w.1.val`:
there are exactly `m^{h - w.1.val}` paths `p : Fin h → Fin m` with `pathNode p w.1 = w`. -/
theorem card_paths_through_node {m h : ℕ} (w : HSTNode m h) :
    (Finset.univ.filter (fun p : Fin h → Fin m => pathNode p w.1 = w)).card =
      m ^ (h - w.1.val) := by
  have hcard_fn : (Finset.univ : Finset (Fin (h - w.1.val) → Fin m)).card = m ^ (h - w.1.val) := by
    simp
  rw [← hcard_fn]
  refine Finset.card_bij
    (fun p _ => fun t : Fin (h - w.1.val) => p ⟨w.1.val + t.val, by omega⟩)
    (fun _ _ => Finset.mem_univ _) ?_ ?_
  · intro p₁ hp₁ p₂ hp₂ heq
    have hw₁ : pathNode p₁ w.1 = w := (Finset.mem_filter.mp hp₁).2
    have hw₂ : pathNode p₂ w.1 = w := (Finset.mem_filter.mp hp₂).2
    funext r
    by_cases hr : r.val < w.1.val
    · have heq12 : pathNode p₁ w.1 = pathNode p₂ w.1 := hw₁.trans hw₂.symm
      have hfun := eq_of_heq (Sigma.mk.inj_iff.mp heq12).2
      exact congrFun hfun ⟨r.val, hr⟩
    · set t : Fin (h - w.1.val) := ⟨r.val - w.1.val, by omega⟩
      have ht := congrFun heq t
      have hidx : (⟨w.1.val + t.val, by omega⟩ : Fin h) = r := by
        apply Fin.ext; dsimp only [t]; omega
      rw [hidx] at ht
      exact ht
  · intro q _
    let p : Fin h → Fin m := fun r =>
      if hr : r.val < w.1.val then w.2 ⟨r.val, hr⟩ else q ⟨r.val - w.1.val, by omega⟩
    refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · apply hstNode_ext
      · rfl
      · intro i hiu _
        have hiw : i < w.1.val := hiu
        dsimp only [pathNode, p]
        simp only [hiw, ↓reduceDIte]
    · funext t
      dsimp only [p]
      have hnot : ¬ w.1.val + t.val < w.1.val := by omega
      simp only [hnot, ↓reduceDIte]
      congr 1
      apply Fin.ext; simp

/-! ## Section 2: `Fotakis '08` Deep-Opening Cancellation, Exact DP `27`, & Yao Minimax LB -/

/-- **Exact Deep-Opening Cancellation Identity (`fotakis08_deep_opening_cancellation`):**
For every branching factor `m ≥ 2` and depth offset `d ≥ 0`, the expected total savings fraction
of a facility opened `d` levels below the current arrival node satisfies:
1. `∑_{k=0}^d (1 / m^k) · (1 - ∑_{t=0}^{d-k-1} 1 / m^{t+1}) = 1 - ∑_{s=2}^d (s - 1) / m^s`,
2. this sum is always `≤ 1` (so no facility opening ever pays back more than its own opening
   cost `f`),
3. exact equality `= 1` holds at `d = 0` and `d = 1`, while for every `d ≥ 2` the penalty is
   strictly positive (`< 1`, and equals `1 - 1 / m^2` at `d = 2`). -/
theorem fotakis08_deep_opening_cancellation {m : ℕ} (hm : 2 ≤ m) (d : ℕ) :
    (∑ k ∈ Finset.range (d + 1),
        (1 / (m : ℚ) ^ k) * (1 - ∑ t ∈ Finset.range (d - k), 1 / (m : ℚ) ^ (t + 1))) =
      1 - ∑ s ∈ Finset.Icc 2 d, ((s - 1 : ℕ) : ℚ) / (m : ℚ) ^ s ∧
    (∑ k ∈ Finset.range (d + 1),
        (1 / (m : ℚ) ^ k) * (1 - ∑ t ∈ Finset.range (d - k), 1 / (m : ℚ) ^ (t + 1))) ≤ 1 := by
  have hmne : (m : ℚ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hmpos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (show 0 < m by omega)
  have hid :
      (∑ k ∈ Finset.range (d + 1),
          (1 / (m : ℚ) ^ k) * (1 - ∑ t ∈ Finset.range (d - k), 1 / (m : ℚ) ^ (t + 1))) =
        1 - ∑ s ∈ Finset.Icc 2 d, ((s - 1 : ℕ) : ℚ) / (m : ℚ) ^ s := by
    induction d with
    | zero => simp
    | succ d ih =>
        rw [Finset.sum_range_succ]
        have hlast :
            (1 / (m : ℚ) ^ (d + 1)) * (1 - ∑ t ∈ Finset.range (d + 1 - (d + 1)),
              1 / (m : ℚ) ^ (t + 1)) = 1 / (m : ℚ) ^ (d + 1) := by
          simp
        rw [hlast]
        have hprev :
            ∑ k ∈ Finset.range (d + 1),
              (1 / (m : ℚ) ^ k) * (1 - ∑ t ∈ Finset.range (d + 1 - k), 1 / (m : ℚ) ^ (t + 1)) =
            (∑ k ∈ Finset.range (d + 1),
              (1 / (m : ℚ) ^ k) * (1 - ∑ t ∈ Finset.range (d - k), 1 / (m : ℚ) ^ (t + 1))) -
            ((d + 1 : ℕ) : ℚ) / (m : ℚ) ^ (d + 1) := by
          have hterm : ∀ k ∈ Finset.range (d + 1),
              (1 / (m : ℚ) ^ k) * (1 - ∑ t ∈ Finset.range (d + 1 - k), 1 / (m : ℚ) ^ (t + 1)) =
              (1 / (m : ℚ) ^ k) * (1 - ∑ t ∈ Finset.range (d - k), 1 / (m : ℚ) ^ (t + 1)) -
                1 / (m : ℚ) ^ (d + 1) := by
            intro k hk
            rw [Finset.mem_range] at hk
            have hsub : d + 1 - k = (d - k) + 1 := by omega
            rw [hsub, Finset.sum_range_succ]
            have hpow : (m : ℚ) ^ k * (m : ℚ) ^ (d - k + 1) = (m : ℚ) ^ (d + 1) := by
              rw [← pow_add]; congr 1; omega
            have hmul : (1 / (m : ℚ) ^ k) * (1 / (m : ℚ) ^ (d - k + 1)) =
                1 / (m : ℚ) ^ (d + 1) := by
              rw [one_div_mul_one_div, hpow]
            rw [mul_sub, mul_add, hmul, mul_sub]
            ring
          rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul]
          ring
        rw [hprev, ih]
        cases d with
        | zero =>
            simp
        | succ d' =>
            have hIcc : Finset.Icc 2 (d' + 2) = insert (d' + 2) (Finset.Icc 2 (d' + 1)) := by
              ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hnotmem : d' + 2 ∉ Finset.Icc 2 (d' + 1) := by simp
            rw [hIcc, Finset.sum_insert hnotmem]
            have hsub : ((d' + 2 - 1 : ℕ) : ℚ) = ((d' + 1 : ℕ) : ℚ) := by
              congr 1
            rw [hsub]
            push_cast
            ring
  refine ⟨hid, ?_⟩
  rw [hid]
  have hpen_nn : 0 ≤ ∑ s ∈ Finset.Icc 2 d, ((s - 1 : ℕ) : ℚ) / (m : ℚ) ^ s := by
    apply Finset.sum_nonneg
    intro s _
    positivity
  linarith

/-- Strict deep-opening penalty: equality `= 1` at `d ∈ {0, 1}`, and `< 1` for every `d ≥ 2`
(specifically `= 1 - 1 / m^2` at `d = 2`). -/
theorem fotakis08_deep_opening_strict_penalty {m : ℕ} (hm : 2 ≤ m) :
    (∑ k ∈ Finset.range 1,
        (1 / (m : ℚ) ^ k) * (1 - ∑ t ∈ Finset.range (0 - k), 1 / (m : ℚ) ^ (t + 1))) = 1 ∧
    (∑ k ∈ Finset.range 2,
        (1 / (m : ℚ) ^ k) * (1 - ∑ t ∈ Finset.range (1 - k), 1 / (m : ℚ) ^ (t + 1))) = 1 ∧
    (∑ k ∈ Finset.range 3,
        (1 / (m : ℚ) ^ k) * (1 - ∑ t ∈ Finset.range (2 - k), 1 / (m : ℚ) ^ (t + 1))) =
      1 - 1 / (m : ℚ) ^ 2 ∧
    ∀ d : ℕ, 2 ≤ d →
      (∑ k ∈ Finset.range (d + 1),
        (1 / (m : ℚ) ^ k) * (1 - ∑ t ∈ Finset.range (d - k), 1 / (m : ℚ) ^ (t + 1))) < 1 := by
  have hmpos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (show 0 < m by omega)
  have h0 := (fotakis08_deep_opening_cancellation hm 0).1
  have h1 := (fotakis08_deep_opening_cancellation hm 1).1
  have h2 := (fotakis08_deep_opening_cancellation hm 2).1
  refine ⟨by rw [h0]; simp, by rw [h1]; simp, ?_, ?_⟩
  · rw [h2]; simp
  · intro d hd
    rw [(fotakis08_deep_opening_cancellation hm d).1]
    have h2mem : (2 : ℕ) ∈ Finset.Icc 2 d := Finset.mem_Icc.mpr ⟨le_refl 2, hd⟩
    have hterm_pos : (0 : ℚ) < ((2 - 1 : ℕ) : ℚ) / (m : ℚ) ^ 2 := by positivity
    have hsum_ge : ((2 - 1 : ℕ) : ℚ) / (m : ℚ) ^ 2 ≤
        ∑ s ∈ Finset.Icc 2 d, ((s - 1 : ℕ) : ℚ) / (m : ℚ) ^ s :=
      Finset.single_le_sum (f := fun s => ((s - 1 : ℕ) : ℚ) / (m : ℚ) ^ s)
        (fun s _ => by positivity) h2mem
    linarith

/-- Prefix-adaptive deterministic online facility location algorithm on `T_{m, h}`:
upon observing arrival node `v` (which uniquely determines the prefix path from the root to `v`),
it opens the finite set of facilities `openAt v`. At step `0`, at least one facility is open. -/
structure DetOnlineFLAlg (m h : ℕ) where
  -- Set of facilities opened upon receiving the demands at prefix node `v`.
  openAt : HSTNode m h → Finset (HSTNode m h)
  -- At least one facility is opened at step `0` to serve the root demand.
  root_nonempty : (openAt (hstRoot m h)).Nonempty

/-- Cumulative set of open facilities of `A` after step `i` along path `p`. -/
def detFacSetAt {m h : ℕ} (A : DetOnlineFLAlg m h) (p : Fin h → Fin m) (i : Fin (h + 1)) :
    Finset (HSTNode m h) :=
  (Finset.univ.filter (fun j : Fin (h + 1) => j ≤ i)).biUnion (fun j => A.openAt (pathNode p j))

/-- `detFacSetAt A p i` is always nonempty because `A.openAt (hstRoot m h)` is nonempty. -/
theorem detFacSetAt_nonempty {m h : ℕ} (A : DetOnlineFLAlg m h) (p : Fin h → Fin m)
    (i : Fin (h + 1)) : (detFacSetAt A p i).Nonempty := by
  obtain ⟨u, hu⟩ := A.root_nonempty
  refine ⟨u, Finset.mem_biUnion.mpr ⟨⟨0, Nat.zero_lt_succ h⟩, ?_, ?_⟩⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Fin.zero_le i
  · have hroot : pathNode p ⟨0, Nat.zero_lt_succ h⟩ = hstRoot m h := by
      apply hstNode_ext
      · rfl
      · intro k hk _; exact absurd hk (Nat.not_lt_zero k)
    rw [hroot]; exact hu

/-- Strictly new facilities opened by `A` at prefix node `v` (excluding any facility already
opened at a strict ancestor `prefixNode v j` with `j < v.1.val`). Depends ONLY on `v`. -/
def detNewFacs {m h : ℕ} (A : DetOnlineFLAlg m h) (v : HSTNode m h) : Finset (HSTNode m h) :=
  A.openAt v \
    (Finset.univ.filter (fun j : Fin (h + 1) => j < v.1)).biUnion
      (fun j => if hj : j.val ≤ v.1.val then A.openAt (prefixNode v j.val hj) else ∅)

/-- `detNewFacs A (pathNode p j)` are pairwise disjoint across levels `j : Fin (h + 1)`. -/
theorem detNewFacs_disjoint {m h : ℕ} (A : DetOnlineFLAlg m h) (p : Fin h → Fin m)
    {j₁ j₂ : Fin (h + 1)} (hne : j₁ ≠ j₂) :
    Disjoint (detNewFacs A (pathNode p j₁)) (detNewFacs A (pathNode p j₂)) := by
  rw [Finset.disjoint_left]
  intro u hu₁ hu₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmem₁ : u ∈ A.openAt (pathNode p j₁) := (Finset.mem_sdiff.mp hu₁).1
    have hnot : u ∉ (Finset.univ.filter (fun j : Fin (h + 1) => j < (pathNode p j₂).1)).biUnion
        (fun j => if hj : j.val ≤ (pathNode p j₂).1.val then
          A.openAt (prefixNode (pathNode p j₂) j.val hj) else ∅) :=
      (Finset.mem_sdiff.mp hu₂).2
    apply hnot
    rw [Finset.mem_biUnion]
    refine ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, ?_⟩
    have hjle : j₁.val ≤ (pathNode p j₂).1.val := le_of_lt hlt
    simp only [hjle, ↓reduceDIte]
    have hpre : prefixNode (pathNode p j₂) j₁.val hjle = pathNode p j₁ := by
      apply hstNode_ext (Fin.ext rfl); intro t _ _; rfl
    rw [hpre]; exact hmem₁
  · have hmem₂ : u ∈ A.openAt (pathNode p j₂) := (Finset.mem_sdiff.mp hu₂).1
    have hnot : u ∉ (Finset.univ.filter (fun j : Fin (h + 1) => j < (pathNode p j₁).1)).biUnion
        (fun j => if hj : j.val ≤ (pathNode p j₁).1.val then
          A.openAt (prefixNode (pathNode p j₁) j.val hj) else ∅) :=
      (Finset.mem_sdiff.mp hu₁).2
    apply hnot
    rw [Finset.mem_biUnion]
    refine ⟨j₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, ?_⟩
    have hjle : j₂.val ≤ (pathNode p j₁).1.val := le_of_lt hgt
    simp only [hjle, ↓reduceDIte]
    have hpre : prefixNode (pathNode p j₁) j₂.val hjle = pathNode p j₂ := by
      apply hstNode_ext (Fin.ext rfl); intro t _ _; rfl
    rw [hpre]; exact hmem₂

/-- `detFacSetAt A p i` equals the disjoint union of `detNewFacs A (pathNode p j)` over `j ≤ i`. -/
theorem detFacSetAt_eq_biUnion_new {m h : ℕ} (A : DetOnlineFLAlg m h) (p : Fin h → Fin m)
    (i : Fin (h + 1)) :
    detFacSetAt A p i =
      (Finset.univ.filter (fun j : Fin (h + 1) => j ≤ i)).biUnion
        (fun j => detNewFacs A (pathNode p j)) := by
  ext u
  simp only [detFacSetAt, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hji, hju⟩
    -- Pick the earliest level `j₀ ≤ i` at which `u ∈ A.openAt (pathNode p j₀)`
    let S := Finset.univ.filter (fun r : Fin (h + 1) => r ≤ i ∧ u ∈ A.openAt (pathNode p r))
    have hSne : S.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji, hju⟩⟩
    set j₀ := S.min' hSne
    have hj₀_mem := Finset.mem_filter.mp (Finset.min'_mem S hSne)
    refine ⟨j₀, hj₀_mem.2.1, Finset.mem_sdiff.mpr ⟨hj₀_mem.2.2, ?_⟩⟩
    rw [Finset.mem_biUnion]
    rintro ⟨r, hr, hru⟩
    have hrlt : r < j₀ := (Finset.mem_filter.mp hr).2
    have hrle : r.val ≤ (pathNode p j₀).1.val := le_of_lt hrlt
    simp only [hrle, ↓reduceDIte] at hru
    have hpre : prefixNode (pathNode p j₀) r.val hrle = pathNode p r := by
      apply hstNode_ext (Fin.ext rfl); intro t _ _; rfl
    rw [hpre] at hru
    have hrS : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans (le_of_lt hrlt) hj₀_mem.2.1, hru⟩
    have hmin_le : j₀ ≤ r := Finset.min'_le S r hrS
    exact not_lt_of_ge hmin_le hrlt
  · rintro ⟨j, hji, hju⟩
    exact ⟨j, hji, (Finset.mem_sdiff.mp hju).1⟩

/-- Total cost of deterministic online algorithm `A` on root-to-leaf demand path `p` in `T_{m, h}`:
final number of distinct opened facilities times `f`, plus `∑_{i=0}^h m^i · d(v_i, F_i(p))`. -/
def detAlgCost (m h : ℕ) (f : ℚ) (hm : 2 ≤ m) (hf : 0 < f)
    (A : DetOnlineFLAlg m h) (p : Fin h → Fin m) : ℚ :=
  ((detFacSetAt A p ⟨h, Nat.lt_succ_self h⟩).card : ℚ) * f +
    ∑ i : Fin (h + 1),
      (m : ℚ) ^ i.val *
        minDist (hstMetric m h f hm hf) (detFacSetAt A p i) (detFacSetAt_nonempty A p i)
          (pathNode p i)

/-- Helper: exact path count through a node `w` indexed by any level `i = w.1`. -/
private theorem card_paths_through_node_at {m h : ℕ} (w : HSTNode m h) (i : Fin (h + 1))
    (hi : w.1 = i) :
    (Finset.univ.filter (fun p : Fin h → Fin m => pathNode p i = w)).card = m ^ (h - i.val) := by
  subst hi
  exact card_paths_through_node w

/-- Helper: partial geometric series `∑_{t=0}^{L-1} 1 / m^{t + 1} ≤ 1` for `m ≥ 2`. -/
private theorem hst_geo_sum_le_one {m : ℕ} (hm : 2 ≤ m) (L : ℕ) :
    ∑ t ∈ Finset.range L, 1 / (m : ℚ) ^ (t + 1) ≤ 1 := by
  have hmpos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (show 0 < m by omega)
  have hgeo : ∀ K : ℕ,
      ∑ t ∈ Finset.range K, 1 / (m : ℚ) ^ (t + 1) ≤ 1 - 1 / (m : ℚ) ^ K := by
    intro K
    induction K with
    | zero => simp
    | succ K ihK =>
        rw [Finset.sum_range_succ]
        have hm2 : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
        have hpow_pos : (0 : ℚ) < (m : ℚ) ^ K := pow_pos hmpos K
        have hdiv : 2 / ((m : ℚ) ^ K * (m : ℚ)) ≤ 1 / (m : ℚ) ^ K := by
          rw [div_le_div_iff₀ (mul_pos hpow_pos hmpos) hpow_pos]
          nlinarith
        have h2eq : 2 / ((m : ℚ) ^ K * (m : ℚ)) = 2 * (1 / ((m : ℚ) ^ K * (m : ℚ))) := by ring
        rw [pow_succ]
        linarith
  have h1 := hgeo L
  have hnn : (0 : ℚ) ≤ 1 / (m : ℚ) ^ L := by positivity
  linarith

/-- Helper: outside-subtree distance lower bound specialized to `pathNode p i` (avoiding
dependent `Sigma.fst` reduction). -/
private theorem hstDist_pathNode_of_not_inSubtree {m h : ℕ} {f : ℚ} (hm : 2 ≤ m) (hf : 0 < f)
    {p : Fin h → Fin m} {i : Fin (h + 1)} {u : HSTNode m h}
    (hnot : ¬ inSubtree (pathNode p i) u) :
    f ≤ (m : ℚ) ^ i.val * hstDist f (pathNode p i) u :=
  hstDist_of_not_inSubtree hm hf hnot

/-- Helper: exact level-`i` expected savings sum when `inSubtree v u` and `i.val ≤ u.1.val`. -/
private theorem fotakis08_level_savings_le {m h : ℕ} {f : ℚ} (hm : 2 ≤ m) (hf : 0 < f)
    {v u : HSTNode m h} (hsub : inSubtree v u) {i : Fin (h + 1)} (hji : v.1 ≤ i)
    (hi : i.val ≤ u.1.val) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin h → Fin m => pathNode p v.1 = v),
        max (0 : ℚ) (f - (m : ℚ) ^ i.val * hstDist f (pathNode p i) u) =
      (m : ℚ) ^ (h - i.val) *
        (f * (1 - ∑ t ∈ Finset.range (u.1.val - i.val), 1 / (m : ℚ) ^ (t + 1))) := by
  let w : HSTNode m h := prefixNode u i.val hi
  have hsub_iff : ∀ p : Fin h → Fin m, inSubtree (pathNode p i) u ↔ pathNode p i = w := by
    intro p
    constructor
    · intro hs; obtain ⟨_, hp⟩ := inSubtree_prefix hs; exact hp.symm
    · intro heq; rw [heq]; exact inSubtree_of_prefix hi rfl
  have hPw_sub_Pv :
      ∀ p : Fin h → Fin m, pathNode p i = w → pathNode p v.1 = v := by
    intro p hpi
    obtain ⟨_, hpv⟩ := inSubtree_prefix hsub
    rw [← hpv]
    apply hstNode_ext
    · exact Fin.ext rfl
    · intro t ht _
      have ht' : t < i.val := lt_of_lt_of_le ht hji
      have hfun := eq_of_heq (Sigma.mk.inj_iff.mp hpi).2
      exact congrFun hfun ⟨t, ht'⟩
  have hterm_val : ∀ p : Fin h → Fin m,
      max (0 : ℚ) (f - (m : ℚ) ^ i.val * hstDist f (pathNode p i) u) =
      if pathNode p i = w then
        f * (1 - ∑ t ∈ Finset.range (u.1.val - i.val), 1 / (m : ℚ) ^ (t + 1))
      else 0 := by
    intro p
    by_cases hpw : pathNode p i = w
    · simp only [hpw, ↓reduceIte]
      have hsw : inSubtree w u := inSubtree_of_prefix hi rfl
      have hdist_w : (m : ℚ) ^ i.val * hstDist f w u =
          f * ∑ t ∈ Finset.range (u.1.val - i.val), 1 / (m : ℚ) ^ (t + 1) :=
        hstDist_of_inSubtree (f := f) hm hsw
      rw [hdist_w]
      have hsum_le1 := hst_geo_sum_le_one hm (u.1.val - i.val)
      have hfact :
          f - f * ∑ t ∈ Finset.range (u.1.val - i.val), 1 / (m : ℚ) ^ (t + 1) =
          f * (1 - ∑ t ∈ Finset.range (u.1.val - i.val), 1 / (m : ℚ) ^ (t + 1)) := by
        ring
      rw [hfact, max_eq_right]
      exact mul_nonneg (le_of_lt hf) (by linarith)
    · simp only [hpw, ↓reduceIte]
      have hnot : ¬ inSubtree (pathNode p i) u := fun hs => hpw ((hsub_iff p).mp hs)
      exact max_eq_left (sub_nonpos.mpr (hstDist_pathNode_of_not_inSubtree hm hf hnot))
  have hrew :
      ∑ p ∈ Finset.univ.filter (fun p : Fin h → Fin m => pathNode p v.1 = v),
        max (0 : ℚ) (f - (m : ℚ) ^ i.val * hstDist f (pathNode p i) u) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin h → Fin m => pathNode p i = w),
        (f * (1 - ∑ t ∈ Finset.range (u.1.val - i.val), 1 / (m : ℚ) ^ (t + 1))) := by
    rw [Finset.sum_congr rfl (fun p _ => hterm_val p), Finset.sum_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hpw : pathNode p i = w
    · simp only [hpw, ↓reduceIte, hPw_sub_Pv p hpw]
    · simp only [hpw, ↓reduceIte, ite_self]
  rw [hrew, Finset.sum_const, nsmul_eq_mul, card_paths_through_node_at w i (Fin.ext rfl),
    Nat.cast_pow]

/-- Helper: exact level-`i` expected savings sum is `0` when `u.1.val < i.val`. -/
private theorem fotakis08_level_savings_gt {m h : ℕ} {f : ℚ} (hm : 2 ≤ m) (hf : 0 < f)
    {v u : HSTNode m h} {i : Fin (h + 1)} (hi : ¬ i.val ≤ u.1.val) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin h → Fin m => pathNode p v.1 = v),
        max (0 : ℚ) (f - (m : ℚ) ^ i.val * hstDist f (pathNode p i) u) = 0 := by
  apply Finset.sum_eq_zero
  intro p _
  have hnot : ¬ inSubtree (pathNode p i) u := by
    intro hs
    have := lcaLevel_le_right (pathNode p i) u
    unfold inSubtree at hs
    exact hi (hs ▸ this)
  exact max_eq_left (sub_nonpos.mpr (hstDist_pathNode_of_not_inSubtree hm hf hnot))

/-- Helper: exact level-`i` expected savings sum over all paths extending `v` when `inSubtree v u`. -/
private theorem fotakis08_level_savings_eq {m h : ℕ} {f : ℚ} (hm : 2 ≤ m) (hf : 0 < f)
    {v u : HSTNode m h} (hsub : inSubtree v u) {i : Fin (h + 1)} (hji : v.1 ≤ i) :
    let Pv := Finset.univ.filter (fun p : Fin h → Fin m => pathNode p v.1 = v)
    ∑ p ∈ Pv, max (0 : ℚ) (f - (m : ℚ) ^ i.val * hstDist f (pathNode p i) u) =
    if i.val ≤ u.1.val then
      (m : ℚ) ^ (h - i.val) *
        (f * (1 - ∑ t ∈ Finset.range (u.1.val - i.val), 1 / (m : ℚ) ^ (t + 1)))
    else 0 := by
  intro Pv
  by_cases hi : i.val ≤ u.1.val
  · simp only [hi, ↓reduceIte]
    exact fotakis08_level_savings_le hm hf hsub hji hi
  · simp only [hi, ↓reduceIte]
    exact fotakis08_level_savings_gt hm hf hi

/-- Helper: reindexing the active levels `j ≤ i ≤ u.1` by offset `k = i - j ∈ {0, ..., d}`
recovers the exact `fotakis08_deep_opening_cancellation` sum. -/
private theorem fotakis08_savings_reindex {m h : ℕ} {f : ℚ} (hm : 2 ≤ m)
    {j u_lvl : Fin (h + 1)} (hju : j.val ≤ u_lvl.val) :
    let d := u_lvl.val - j.val
    ∑ i ∈ Finset.univ.filter (fun i : Fin (h + 1) => j ≤ i),
      (if i.val ≤ u_lvl.val then
        (m : ℚ) ^ (h - i.val) *
          (f * (1 - ∑ t ∈ Finset.range (u_lvl.val - i.val), 1 / (m : ℚ) ^ (t + 1)))
      else 0) =
    (m : ℚ) ^ (h - j.val) * f *
      ∑ k ∈ Finset.range (d + 1),
        (1 / (m : ℚ) ^ k) * (1 - ∑ t ∈ Finset.range (d - k), 1 / (m : ℚ) ^ (t + 1)) := by
  intro d
  have hmpos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (show 0 < m by omega)
  rw [Finset.mul_sum]
  have hdrop :
      ∑ i ∈ Finset.univ.filter (fun i : Fin (h + 1) => j ≤ i),
        (if i.val ≤ u_lvl.val then
          (m : ℚ) ^ (h - i.val) *
            (f * (1 - ∑ t ∈ Finset.range (u_lvl.val - i.val), 1 / (m : ℚ) ^ (t + 1)))
        else 0) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (h + 1) => j ≤ i ∧ i.val ≤ u_lvl.val),
        (m : ℚ) ^ (h - i.val) *
          (f * (1 - ∑ t ∈ Finset.range (u_lvl.val - i.val), 1 / (m : ℚ) ^ (t + 1))) := by
    rw [Finset.sum_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hji : j ≤ i <;> by_cases hiu : i.val ≤ u_lvl.val <;> simp [hji, hiu]
  rw [hdrop]
  symm
  apply Finset.sum_bij (fun k hk => ⟨j.val + k, by
    rw [Finset.mem_range] at hk; have := u_lvl.isLt; omega⟩)
  · intro k hk
    rw [Finset.mem_range] at hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val]
    omega
  · intro a _ b _ hab; have := Fin.mk.inj hab; omega
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val] at hi
    refine ⟨i.val - j.val, Finset.mem_range.mpr (by omega), Fin.ext (by dsimp only; omega)⟩
  · intro k hk
    rw [Finset.mem_range] at hk
    have hsub_d : u_lvl.val - (j.val + k) = d - k := by omega
    have hpow : (m : ℚ) ^ (h - j.val) = (m : ℚ) ^ (h - (j.val + k)) * (m : ℚ) ^ k := by
      rw [← pow_add]; congr 1; have := u_lvl.isLt; omega
    have hmk_ne : (m : ℚ) ^ k ≠ 0 := pow_ne_zero k (ne_of_gt hmpos)
    rw [hsub_d, hpow]
    field_simp [hmk_ne]

/-- Per-facility expected savings bound on `T_{m, h}`: for any node `v` at level `j` and any
facility `u : HSTNode m h`, the total connection-cost savings over all `m^{h - j}` root-to-leaf
paths extending `v` and all levels `i ≥ j` is at most `m^{h - j} * f`. -/
private theorem fotakis08_facility_expected_savings_le {m h : ℕ} {f : ℚ} (hm : 2 ≤ m) (hf : 0 < f)
    (v u : HSTNode m h) :
    let j := v.1
    let Pv := Finset.univ.filter (fun p : Fin h → Fin m => pathNode p j = v)
    ∑ i ∈ Finset.univ.filter (fun i : Fin (h + 1) => j ≤ i),
      ∑ p ∈ Pv, max (0 : ℚ) (f - (m : ℚ) ^ i.val * hstDist f (pathNode p i) u) ≤
    (m : ℚ) ^ (h - j.val) * f := by
  intro j Pv
  by_cases hsub : inSubtree v u
  · have hju : j.val ≤ u.1.val := by
      have := lcaLevel_le_right v u; unfold inSubtree at hsub; exact hsub ▸ this
    rw [Finset.sum_congr rfl (fun i hi =>
      fotakis08_level_savings_eq hm hf hsub (Finset.mem_filter.mp hi).2)]
    rw [fotakis08_savings_reindex hm hju]
    have hcan := (fotakis08_deep_opening_cancellation hm (u.1.val - j.val)).2
    have hcoeff_nn : 0 ≤ (m : ℚ) ^ (h - j.val) * f := by positivity
    calc
      (m : ℚ) ^ (h - j.val) * f *
          ∑ k ∈ Finset.range (u.1.val - j.val + 1),
            (1 / (m : ℚ) ^ k) *
              (1 - ∑ t ∈ Finset.range (u.1.val - j.val - k), 1 / (m : ℚ) ^ (t + 1))
        ≤ (m : ℚ) ^ (h - j.val) * f * 1 := mul_le_mul_of_nonneg_left hcan hcoeff_nn
      _ = (m : ℚ) ^ (h - j.val) * f := mul_one _
  · have hzero :
        ∑ i ∈ Finset.univ.filter (fun i : Fin (h + 1) => j ≤ i),
          ∑ p ∈ Pv, max (0 : ℚ) (f - (m : ℚ) ^ i.val * hstDist f (pathNode p i) u) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hji : j ≤ i := (Finset.mem_filter.mp hi).2
      apply Finset.sum_eq_zero
      intro p hp
      have hpj : pathNode p j = v := (Finset.mem_filter.mp hp).2
      have hnot : ¬ inSubtree (pathNode p i) u := by
        intro hsi
        have hsvi : inSubtree v (pathNode p i) := hpj ▸ pathNode_inSubtree p hji
        exact hsub (inSubtree_trans hsvi hsi)
      exact max_eq_left (sub_nonpos.mpr (hstDist_of_not_inSubtree hm hf hnot))
    rw [hzero]
    positivity

/-- **Universal Deterministic Online FL Lower Bound on `T_{m, h}`
(`fotakis08_det_avg_ge_h_plus_1_f`):**
For EVERY branching factor `m ≥ 2`, height `h : ℕ`, opening cost `f > 0`, and EVERY
prefix-adaptive deterministic online algorithm `A`, the uniform average cost over all `m^h`
root-to-leaf paths of `T_{m, h}` is at least `(h + 1) f`. -/
theorem fotakis08_det_avg_ge_h_plus_1_f {m h : ℕ} {f : ℚ} (hm : 2 ≤ m) (hf : 0 < f)
    (A : DetOnlineFLAlg m h) :
    ((h + 1 : ℕ) : ℚ) * f ≤
      (∑ p : Fin h → Fin m, detAlgCost m h f hm hf A p) / (m : ℚ) ^ h := by
  have hmpos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (show 0 < m by omega)
  have hmh_pos : (0 : ℚ) < (m : ℚ) ^ h := pow_pos hmpos h
  rw [le_div_iff₀ hmh_pos]
  -- Step 1: pointwise lower bound on `detAlgCost A p` via per-facility savings decomposition
  have hpoint : ∀ p : Fin h → Fin m,
      ((h + 1 : ℕ) : ℚ) * f +
        ∑ j : Fin (h + 1), ∑ u ∈ detNewFacs A (pathNode p j),
          (f - ∑ i ∈ Finset.univ.filter (fun i : Fin (h + 1) => j ≤ i),
            max (0 : ℚ) (f - (m : ℚ) ^ i.val * hstDist f (pathNode p i) u)) ≤
      detAlgCost m h f hm hf A p := by
    intro p
    unfold detAlgCost
    -- Rewrite total facility count as sum of `detNewFacs` counts
    have hfac_eq :
        ((detFacSetAt A p ⟨h, Nat.lt_succ_self h⟩).card : ℚ) * f =
        ∑ j : Fin (h + 1), ∑ _u ∈ detNewFacs A (pathNode p j), f := by
      have hall : Finset.univ.filter (fun j : Fin (h + 1) => j ≤ ⟨h, Nat.lt_succ_self h⟩) =
          Finset.univ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_iff_val_le_val]
        have := j.isLt; omega
      rw [detFacSetAt_eq_biUnion_new A p ⟨h, Nat.lt_succ_self h⟩, hall]
      rw [Finset.card_biUnion (fun a _ b _ hne => detNewFacs_disjoint A p hne)]
      push_cast
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_const, nsmul_eq_mul]
    -- Lower bound each level-`i` connection cost `m^i * minDist ≥ f - ∑_{u ∈ F_i} max(0, f - m^i d)`
    have hconn_i : ∀ i : Fin (h + 1),
        f - ∑ u ∈ detFacSetAt A p i, max (0 : ℚ) (f - (m : ℚ) ^ i.val * hstDist f (pathNode p i) u) ≤
        (m : ℚ) ^ i.val *
          minDist (hstMetric m h f hm hf) (detFacSetAt A p i) (detFacSetAt_nonempty A p i)
            (pathNode p i) := by
      intro i
      obtain ⟨u_min, hu_min, hmin_eq⟩ :=
        Finset.exists_mem_eq_inf' (detFacSetAt_nonempty A p i)
          (fun u => (hstMetric m h f hm hf).dist (pathNode p i) u)
      have hmd : minDist (hstMetric m h f hm hf) (detFacSetAt A p i) (detFacSetAt_nonempty A p i)
          (pathNode p i) = hstDist f (pathNode p i) u_min := hmin_eq
      rw [hmd]
      have hsingle :
          f - (m : ℚ) ^ i.val * hstDist f (pathNode p i) u_min ≤
          ∑ u ∈ detFacSetAt A p i,
            max (0 : ℚ) (f - (m : ℚ) ^ i.val * hstDist f (pathNode p i) u) := by
        calc
          f - (m : ℚ) ^ i.val * hstDist f (pathNode p i) u_min
            ≤ max (0 : ℚ) (f - (m : ℚ) ^ i.val * hstDist f (pathNode p i) u_min) := le_max_right _ _
          _ ≤ ∑ u ∈ detFacSetAt A p i,
                max (0 : ℚ) (f - (m : ℚ) ^ i.val * hstDist f (pathNode p i) u) :=
              Finset.single_le_sum
                (f := fun u => max (0 : ℚ) (f - (m : ℚ) ^ i.val * hstDist f (pathNode p i) u))
                (fun _ _ => le_max_left 0 _) hu_min
      linarith
    have hsum_conn :
        ((h + 1 : ℕ) : ℚ) * f -
          ∑ i : Fin (h + 1), ∑ u ∈ detFacSetAt A p i,
            max (0 : ℚ) (f - (m : ℚ) ^ i.val * hstDist f (pathNode p i) u) ≤
        ∑ i : Fin (h + 1),
          (m : ℚ) ^ i.val *
            minDist (hstMetric m h f hm hf) (detFacSetAt A p i) (detFacSetAt_nonempty A p i)
              (pathNode p i) := by
      have h1 := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hconn_i i)
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at h1
      exact h1
    -- Swap `(i, j ≤ i, u ∈ newFacs j)` to `(j, u ∈ newFacs j, i ≥ j)`
    have hswap :
        ∑ i : Fin (h + 1), ∑ u ∈ detFacSetAt A p i,
          max (0 : ℚ) (f - (m : ℚ) ^ i.val * hstDist f (pathNode p i) u) =
        ∑ j : Fin (h + 1), ∑ u ∈ detNewFacs A (pathNode p j),
          ∑ i ∈ Finset.univ.filter (fun i : Fin (h + 1) => j ≤ i),
            max (0 : ℚ) (f - (m : ℚ) ^ i.val * hstDist f (pathNode p i) u) := by
      have h1 : ∀ i : Fin (h + 1),
          ∑ u ∈ detFacSetAt A p i,
            max (0 : ℚ) (f - (m : ℚ) ^ i.val * hstDist f (pathNode p i) u) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin (h + 1) => j ≤ i),
            ∑ u ∈ detNewFacs A (pathNode p j),
              max (0 : ℚ) (f - (m : ℚ) ^ i.val * hstDist f (pathNode p i) u) := by
        intro i
        rw [detFacSetAt_eq_biUnion_new A p i]
        exact Finset.sum_biUnion (fun a _ b _ hne => detNewFacs_disjoint A p hne)
      simp_rw [h1, Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      have h2 :
          ∑ i : Fin (h + 1),
            (if j ≤ i then ∑ u ∈ detNewFacs A (pathNode p j),
              max (0 : ℚ) (f - (m : ℚ) ^ i.val * hstDist f (pathNode p i) u) else 0) =
          ∑ i : Fin (h + 1), ∑ u ∈ detNewFacs A (pathNode p j),
            (if j ≤ i then max (0 : ℚ) (f - (m : ℚ) ^ i.val * hstDist f (pathNode p i) u) else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        split_ifs <;> simp
      rw [h2, Finset.sum_comm]
    rw [hfac_eq]
    have hdiff :
        (∑ j : Fin (h + 1), ∑ _u ∈ detNewFacs A (pathNode p j), f) -
        (∑ j : Fin (h + 1), ∑ u ∈ detNewFacs A (pathNode p j),
          ∑ i ∈ Finset.univ.filter (fun i : Fin (h + 1) => j ≤ i),
            max (0 : ℚ) (f - (m : ℚ) ^ i.val * hstDist f (pathNode p i) u)) =
        ∑ j : Fin (h + 1), ∑ u ∈ detNewFacs A (pathNode p j),
          (f - ∑ i ∈ Finset.univ.filter (fun i : Fin (h + 1) => j ≤ i),
            max (0 : ℚ) (f - (m : ℚ) ^ i.val * hstDist f (pathNode p i) u)) := by
      simp_rw [← Finset.sum_sub_distrib]
    linarith
  -- Step 2: sum over all `p : Fin h → Fin m` and prove each `(j, v, u)` net contribution is `≥ 0`
  have hsum_all := Finset.sum_le_sum (fun p (_ : p ∈ Finset.univ) => hpoint p)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, mul_comm ((m : ℚ) ^ h)] at hsum_all
  have hnet_nn :
      0 ≤ ∑ p : Fin h → Fin m, ∑ j : Fin (h + 1), ∑ u ∈ detNewFacs A (pathNode p j),
        (f - ∑ i ∈ Finset.univ.filter (fun i : Fin (h + 1) => j ≤ i),
          max (0 : ℚ) (f - (m : ℚ) ^ i.val * hstDist f (pathNode p i) u)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_nonneg
    intro j _
    -- Group paths `p` by their level-`j` prefix `v = pathNode p j` (range: `Fin j.val → Fin m`)
    have hfiber :
        ∑ p : Fin h → Fin m, ∑ u ∈ detNewFacs A (pathNode p j),
          (f - ∑ i ∈ Finset.univ.filter (fun i : Fin (h + 1) => j ≤ i),
            max (0 : ℚ) (f - (m : ℚ) ^ i.val * hstDist f (pathNode p i) u)) =
        ∑ addr : Fin j.val → Fin m,
          ∑ p ∈ Finset.univ.filter (fun p : Fin h → Fin m => pathNode p j = ⟨j, addr⟩),
            ∑ u ∈ detNewFacs A ⟨j, addr⟩,
              (f - ∑ i ∈ Finset.univ.filter (fun i : Fin (h + 1) => j ≤ i),
                max (0 : ℚ) (f - (m : ℚ) ^ i.val * hstDist f (pathNode p i) u)) := by
      let proj : (Fin h → Fin m) → (Fin j.val → Fin m) :=
        fun p t => p ⟨t.val, lt_of_lt_of_le t.isLt (Nat.lt_succ_iff.mp j.isLt)⟩
      have h1 := (Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset (Fin h → Fin m)))
        (t := (Finset.univ : Finset (Fin j.val → Fin m)))
        (g := proj)
        (fun _ _ => Finset.mem_univ _)
        (fun p => ∑ u ∈ detNewFacs A (pathNode p j),
          (f - ∑ i ∈ Finset.univ.filter (fun i : Fin (h + 1) => j ≤ i),
            max (0 : ℚ) (f - (m : ℚ) ^ i.val * hstDist f (pathNode p i) u)))).symm
      rw [h1]
      apply Finset.sum_congr rfl
      intro addr _
      have hfilt :
          Finset.univ.filter (fun p : Fin h → Fin m => proj p = addr) =
          Finset.univ.filter (fun p : Fin h → Fin m => pathNode p j = ⟨j, addr⟩) := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro heq
          apply hstNode_ext
          · rfl
          · intro t ht _; exact congrFun heq ⟨t, ht⟩
        · intro heq; funext t; exact congrFun (eq_of_heq (Sigma.mk.inj_iff.mp heq).2) t
      rw [hfilt]
      apply Finset.sum_congr rfl
      intro p hp
      rw [(Finset.mem_filter.mp hp).2]
    rw [hfiber]
    apply Finset.sum_nonneg
    intro addr _
    set v : HSTNode m h := ⟨j, addr⟩
    set Pv := Finset.univ.filter (fun p : Fin h → Fin m => pathNode p j = v)
    rw [Finset.sum_comm]
    apply Finset.sum_nonneg
    intro u _
    -- Prove `∑ p ∈ Pv, (f - ∑_{i ≥ j} max(0, f - m^i d(pathNode p i, u))) ≥ 0`
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      show Pv.card = m ^ (h - j.val) from card_paths_through_node v, Nat.cast_pow]
    rw [Finset.sum_comm]
    -- Show total savings over all `p ∈ Pv` and `i ≥ j` is `≤ m^{h - j} * f`
    have hsav := fotakis08_facility_expected_savings_le hm hf v u
    dsimp only at hsav
    linarith
  linarith

/-- Canonical root-only deterministic online algorithm on `T_{m, h}`: opens a single facility at
the root on arrival `0` and never opens another facility. -/
def rootOnlyAlg (m h : ℕ) : DetOnlineFLAlg m h where
  openAt v := if v.1.val = 0 then {hstRoot m h} else ∅
  root_nonempty := by simp [hstRoot]

/-- Canonical level-by-level opening algorithm on `T_{m, h}`: opens a fresh facility at every
arriving node `pathNode p i` (`i = 0, ..., h`), incurring facility cost `(h + 1) f` and zero
connection cost on every root-to-leaf path. -/
def openEveryLevelAlg (m h : ℕ) : DetOnlineFLAlg m h where
  openAt v := {v}
  root_nonempty := Finset.singleton_nonempty _

/-- **Exact DP Achievability (`fotakis08_openEveryLevel_exact_h_plus_1_f`):**
`openEveryLevelAlg m h` achieves exact total cost **`((h + 1 : ℕ) : ℚ) * f`** on EVERY path `p`
of `T_{m, h}` (facility cost `(h + 1) f`, connection cost `0`), proving that the exact minimax DP
value on `T_{m, h}` is identically **`(h + 1) f`**. -/
theorem fotakis08_openEveryLevel_exact_h_plus_1_f {m h : ℕ} {f : ℚ} (hm : 2 ≤ m) (hf : 0 < f)
    (p : Fin h → Fin m) :
    detAlgCost m h f hm hf (openEveryLevelAlg m h) p = ((h + 1 : ℕ) : ℚ) * f := by
  unfold detAlgCost
  have hfac_set : detFacSetAt (openEveryLevelAlg m h) p ⟨h, Nat.lt_succ_self h⟩ =
      Finset.univ.image (fun j : Fin (h + 1) => pathNode p j) := by
    ext u
    simp only [detFacSetAt, openEveryLevelAlg, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_singleton, Finset.mem_image]
    constructor
    · rintro ⟨j, _, rfl⟩; exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩; exact ⟨j, Fin.le_iff_val_le_val.mpr (Nat.lt_succ_iff.mp j.isLt), rfl⟩
  have hinj : Function.Injective (fun j : Fin (h + 1) => pathNode p j) := by
    intro a b hab
    exact congrArg Sigma.fst hab
  have hcard : (detFacSetAt (openEveryLevelAlg m h) p ⟨h, Nat.lt_succ_self h⟩).card = h + 1 := by
    rw [hfac_set, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hconn : ∑ i : Fin (h + 1),
      (m : ℚ) ^ i.val *
        minDist (hstMetric m h f hm hf) (detFacSetAt (openEveryLevelAlg m h) p i)
          (detFacSetAt_nonempty (openEveryLevelAlg m h) p i) (pathNode p i) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hmem : pathNode p i ∈ detFacSetAt (openEveryLevelAlg m h) p i := by
      simp only [detFacSetAt, openEveryLevelAlg, Finset.mem_biUnion, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨i, le_refl i, rfl⟩
    rw [minDist_eq_zero_of_mem (hstMetric m h f hm hf) _ hmem, mul_zero]
  rw [hcard, hconn, add_zero]

/-- **Exact `T_{3, 2}` DP Value = `27 = (h + 1) f` (`fotakis08_t32_exact_dp_27`):**
On `T_{3, 2}` (`m = 3, h = 2, f = 9`), every deterministic online algorithm has uniform average
cost `≥ 27`, and `openEveryLevelAlg 3 2` achieves exact cost `= 27` on every path. -/
theorem fotakis08_t32_exact_dp_27 :
    (∀ A : DetOnlineFLAlg 3 2,
      (27 : ℚ) ≤ (∑ p : Fin 2 → Fin 3, detAlgCost 3 2 9 (by norm_num) (by norm_num) A p) / 9) ∧
    (∀ p : Fin 2 → Fin 3,
      detAlgCost 3 2 9 (by norm_num) (by norm_num) (openEveryLevelAlg 3 2) p = 27) := by
  refine ⟨fun A => ?_, fun p => ?_⟩
  · have h := fotakis08_det_avg_ge_h_plus_1_f (m := 3) (h := 2) (f := 9) (by norm_num) (by norm_num) A
    norm_num at h
    exact h
  · have h := fotakis08_openEveryLevel_exact_h_plus_1_f (m := 3) (h := 2) (f := 9)
      (by norm_num) (by norm_num) p
    norm_num at h
    exact h

/-- **Yao Minimax Randomized Lower Bound on `T_{m, h}` (`fotakis08_randomized_yao_lower_bound`):**
For ANY finite probability distribution `(algs, w)` over deterministic online FL algorithms on
`T_{m, h}` (`m ≥ 2, h : ℕ, f > 0`), there exists a root-to-leaf demand path `p : Fin h → Fin m`
on which the randomized algorithm's expected cost is at least `(h + 1) f`. -/
theorem fotakis08_randomized_yao_lower_bound {m h k : ℕ} {f : ℚ} (hm : 2 ≤ m) (hf : 0 < f)
    (algs : Fin k → DetOnlineFLAlg m h) (w : Fin k → ℚ)
    (hw_nn : ∀ r : Fin k, 0 ≤ w r) (hw_sum : ∑ r : Fin k, w r = 1) :
    ∃ p : Fin h → Fin m,
      ((h + 1 : ℕ) : ℚ) * f ≤ ∑ r : Fin k, w r * detAlgCost m h f hm hf (algs r) p := by
  have hmpos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (show 0 < m by omega)
  have hmh_pos : (0 : ℚ) < (m : ℚ) ^ h := pow_pos hmpos h
  have havg :
      ((h + 1 : ℕ) : ℚ) * f * (m : ℚ) ^ h ≤
        ∑ p : Fin h → Fin m, ∑ r : Fin k, w r * detAlgCost m h f hm hf (algs r) p := by
    rw [Finset.sum_comm]
    calc
      ((h + 1 : ℕ) : ℚ) * f * (m : ℚ) ^ h
        = (∑ r : Fin k, w r) * (((h + 1 : ℕ) : ℚ) * f * (m : ℚ) ^ h) := by rw [hw_sum, one_mul]
      _ = ∑ r : Fin k, w r * (((h + 1 : ℕ) : ℚ) * f * (m : ℚ) ^ h) := by rw [Finset.sum_mul]
      _ ≤ ∑ r : Fin k, w r * (∑ p : Fin h → Fin m, detAlgCost m h f hm hf (algs r) p) := by
          apply Finset.sum_le_sum
          intro r _
          have hr := (le_div_iff₀ hmh_pos).mp (fotakis08_det_avg_ge_h_plus_1_f hm hf (algs r))
          exact mul_le_mul_of_nonneg_left hr (hw_nn r)
      _ = ∑ r : Fin k, ∑ p : Fin h → Fin m, w r * detAlgCost m h f hm hf (algs r) p := by
          apply Finset.sum_congr rfl; intro r _; rw [Finset.mul_sum]
  by_contra hall
  push Not at hall
  have hne : (Finset.univ : Finset (Fin h → Fin m)).Nonempty :=
    ⟨fun _ => ⟨0, by omega⟩, Finset.mem_univ _⟩
  have hlt :
      ∑ p : Fin h → Fin m, ∑ r : Fin k, w r * detAlgCost m h f hm hf (algs r) p <
        ∑ _p : Fin h → Fin m, ((h + 1 : ℕ) : ℚ) * f :=
    Finset.sum_lt_sum_of_nonempty hne (fun p _ => hall p)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, mul_comm ((m : ℚ) ^ h)] at hlt
  linarith

/-- Total offline cost of opening the single leaf `pathNode p h` on `T_{m, h}`:
`f + ∑_{i=0}^{h-1} m^i · d(v_i, v_h)` (independent of `p`). -/
def leafOptCost (m h : ℕ) (f : ℚ) : ℚ :=
  f + ∑ i : Fin h, (m : ℚ) ^ i.val * ∑ r ∈ Finset.Ico i.val h, edgeLen m f r

/-- Positivity of `leafOptCost m h f` when `2 ≤ m` and `0 < f`. -/
theorem leafOptCost_pos {m h : ℕ} {f : ℚ} (hm : 2 ≤ m) (hf : 0 < f) :
    0 < leafOptCost m h f := by
  unfold leafOptCost
  have hnn : 0 ≤ ∑ i : Fin h, (m : ℚ) ^ i.val * ∑ r ∈ Finset.Ico i.val h, edgeLen m f r := by
    apply Finset.sum_nonneg
    intro i _
    apply mul_nonneg (by positivity)
    exact Finset.sum_nonneg (fun r _ => le_of_lt (edgeLen_pos hm hf r))
  linarith

/-- Exact offline cost formula on `T_{m, h}`: the single-leaf offline solution centered at
`pathNode p ⟨h, _⟩` has total cost identically equal to `leafOptCost m h f`. -/
theorem leafOptCost_eq_single_leaf_cost {m h : ℕ} {f : ℚ} (hm : 2 ≤ m) (hf : 0 < f)
    (p : Fin h → Fin m) :
    f + ∑ i : Fin (h + 1),
        (m : ℚ) ^ i.val * (hstMetric m h f hm hf).dist (pathNode p i)
          (pathNode p ⟨h, Nat.lt_succ_self h⟩) =
      leafOptCost m h f := by
  unfold leafOptCost
  congr 1
  rw [Fin.sum_univ_castSucc]
  have hlast : (m : ℚ) ^ h * (hstMetric m h f hm hf).dist
      (pathNode p ⟨h, Nat.lt_succ_self h⟩) (pathNode p ⟨h, Nat.lt_succ_self h⟩) = 0 := by
    rw [(hstMetric m h f hm hf).dist_self, mul_zero]
  change (∑ i : Fin h, (m : ℚ) ^ i.val *
      (hstMetric m h f hm hf).dist (pathNode p i.castSucc) (pathNode p ⟨h, Nat.lt_succ_self h⟩)) +
    (m : ℚ) ^ h * (hstMetric m h f hm hf).dist
      (pathNode p ⟨h, Nat.lt_succ_self h⟩) (pathNode p ⟨h, Nat.lt_succ_self h⟩) = _
  rw [hlast, add_zero]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  have hsub : inSubtree (pathNode p i.castSucc) (pathNode p ⟨h, Nat.lt_succ_self h⟩) :=
    pathNode_inSubtree p (Fin.le_iff_val_le_val.mpr (le_of_lt i.isLt))
  change hstDist f (pathNode p i.castSucc) (pathNode p ⟨h, Nat.lt_succ_self h⟩) = _
  unfold hstDist
  rw [hsub, Finset.Ico_self, Finset.sum_empty, zero_add]
  rfl

/-- **Offline Leaf-Solution Upper Bound `OPT < 2 f` at `m = h + 1` (`fotakis08_opt_lt_two_f`):**
For every height `h ≥ 1` and opening cost `f > 0`, setting branching factor `m = h + 1` makes
`leafOptCost (h + 1) h f < 2 * f`. -/
theorem fotakis08_opt_lt_two_f {h : ℕ} (hh : 1 ≤ h) {f : ℚ} (hf : 0 < f) :
    leafOptCost (h + 1) h f < 2 * f := by
  have hm : 2 ≤ h + 1 := by omega
  have hmpos : (0 : ℚ) < ((h + 1 : ℕ) : ℚ) := by exact_mod_cast (show 0 < h + 1 by omega)
  have hhpos : (0 : ℚ) < (h : ℚ) := by exact_mod_cast hh
  have hterm : ∀ i : Fin h,
      ((h + 1 : ℕ) : ℚ) ^ i.val * ∑ r ∈ Finset.Ico i.val h, edgeLen (h + 1) f r < f / (h : ℚ) := by
    intro i
    -- Rewrite `m^i * ∑_{r=i}^{h-1} f / m^{r+1} = f * ∑_{t=0}^{h-i-1} 1/m^{t+1}`
    have hsub : inSubtree (pathNode (fun _ : Fin h => (⟨0, by omega⟩ : Fin (h + 1))) i.castSucc)
        (pathNode (fun _ : Fin h => (⟨0, by omega⟩ : Fin (h + 1))) ⟨h, Nat.lt_succ_self h⟩) :=
      pathNode_inSubtree _ (Fin.le_iff_val_le_val.mpr (le_of_lt i.isLt))
    have hrew : ((h + 1 : ℕ) : ℚ) ^ i.val * ∑ r ∈ Finset.Ico i.val h, edgeLen (h + 1) f r =
        f * ∑ t ∈ Finset.range (h - i.val), 1 / ((h + 1 : ℕ) : ℚ) ^ (t + 1) := by
      have hd := hstDist_of_inSubtree (f := f) hm hsub
      unfold hstDist at hd
      rw [hsub, Finset.Ico_self, Finset.sum_empty, zero_add] at hd
      exact hd
    rw [hrew]
    -- Exact geometric sum: `(h : ℚ) * ∑_{t=0}^{L-1} 1/(h+1)^{t+1} = 1 - 1/(h+1)^L < 1`
    have hgeo : ∀ L : ℕ,
        (h : ℚ) * ∑ t ∈ Finset.range L, 1 / ((h + 1 : ℕ) : ℚ) ^ (t + 1) =
          1 - 1 / ((h + 1 : ℕ) : ℚ) ^ L := by
      intro L
      induction L with
      | zero => simp
      | succ L ih =>
          rw [Finset.sum_range_succ, mul_add, ih]
          have hpow_ne : ((h + 1 : ℕ) : ℚ) ^ L ≠ 0 := pow_ne_zero L (ne_of_gt hmpos)
          have hne : ((h + 1 : ℕ) : ℚ) ≠ 0 := ne_of_gt hmpos
          rw [pow_succ]
          push_cast
          field_simp [hpow_ne, hne]
          ring
    have h1 := hgeo (h - i.val)
    have hinv_pos : (0 : ℚ) < 1 / ((h + 1 : ℕ) : ℚ) ^ (h - i.val) := by positivity
    have hlt1 : ∑ t ∈ Finset.range (h - i.val), 1 / ((h + 1 : ℕ) : ℚ) ^ (t + 1) < 1 / (h : ℚ) := by
      rw [lt_div_iff₀ hhpos, mul_comm]
      linarith
    calc
      f * ∑ t ∈ Finset.range (h - i.val), 1 / ((h + 1 : ℕ) : ℚ) ^ (t + 1)
        < f * (1 / (h : ℚ)) := mul_lt_mul_of_pos_left hlt1 hf
      _ = f / (h : ℚ) := by ring
  unfold leafOptCost
  have hne : (Finset.univ : Finset (Fin h)).Nonempty := ⟨⟨0, hh⟩, Finset.mem_univ _⟩
  have hsum_lt :
      ∑ i : Fin h, ((h + 1 : ℕ) : ℚ) ^ i.val * ∑ r ∈ Finset.Ico i.val h, edgeLen (h + 1) f r <
        ∑ _i : Fin h, f / (h : ℚ) :=
    Finset.sum_lt_sum_of_nonempty hne (fun i _ => hterm i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel₀ f (ne_of_gt hhpos)] at hsum_lt
  linarith

/-- **Yao Minimax Ratio `> (h + 1) / 2` on `T_{h+1, h}` (`fotakis08_ratio_gt_half_h_plus_1`):**
For every height `h ≥ 1`, opening cost `f > 0`, and EVERY randomized online algorithm `(algs, w)`,
there exists a path `p` whose expected cost divided by `leafOptCost (h + 1) h f` strictly exceeds
`(h + 1) / 2`. -/
theorem fotakis08_ratio_gt_half_h_plus_1 {h k : ℕ} (hh : 1 ≤ h) {f : ℚ} (hf : 0 < f)
    (algs : Fin k → DetOnlineFLAlg (h + 1) h) (w : Fin k → ℚ)
    (hw_nn : ∀ r : Fin k, 0 ≤ w r) (hw_sum : ∑ r : Fin k, w r = 1) :
    ∃ p : Fin h → Fin (h + 1),
      ((h + 1 : ℕ) : ℚ) / 2 <
        (∑ r : Fin k, w r * detAlgCost (h + 1) h f (by omega) hf (algs r) p) /
          leafOptCost (h + 1) h f := by
  obtain ⟨p, hp⟩ := fotakis08_randomized_yao_lower_bound (m := h + 1) (by omega) hf algs w hw_nn hw_sum
  have hopt_pos : 0 < leafOptCost (h + 1) h f := leafOptCost_pos (by omega) hf
  have hopt_lt : leafOptCost (h + 1) h f < 2 * f := fotakis08_opt_lt_two_f hh hf
  refine ⟨p, ?_⟩
  rw [lt_div_iff₀ hopt_pos]
  have hpos_h : (0 : ℚ) < ((h + 1 : ℕ) : ℚ) := by exact_mod_cast (show 0 < h + 1 by omega)
  nlinarith

/-- **Certified Exact Ratios at `h = 5` (`> 3.0612`) and `h = 7` (`> 4.0412`)
(`fotakis08_certified_ratios_h5_h7`):**
1. At `h = 5, m = 6, f = 7776`: `leafOptCost 6 5 7776 = 15241 < 15552 = 2 f`, Yao LB `= 46656`,
   and **`3.0612 < 46656 / 15241 < 3.0613`** (strictly exceeding `3`).
2. At `h = 7, m = 8, f = 2097152`: `leafOptCost 8 7 2097152 = 4151505 < 4194304 = 2 f`,
   Yao LB `= 16777216`, and **`4.0412 < 16777216 / 4151505 < 4.0413`** (strictly exceeding `4`). -/
theorem fotakis08_certified_ratios_h5_h7 :
    leafOptCost 6 5 7776 = 15241 ∧
    (30612 / 10000 : ℚ) < ((5 + 1 : ℕ) : ℚ) * 7776 / leafOptCost 6 5 7776 ∧
    ((5 + 1 : ℕ) : ℚ) * 7776 / leafOptCost 6 5 7776 < (30613 / 10000 : ℚ) ∧
    leafOptCost 8 7 2097152 = 4151505 ∧
    (40412 / 10000 : ℚ) < ((7 + 1 : ℕ) : ℚ) * 2097152 / leafOptCost 8 7 2097152 ∧
    ((7 + 1 : ℕ) : ℚ) * 2097152 / leafOptCost 8 7 2097152 < (40413 / 10000 : ℚ) := by
  have h5 : leafOptCost 6 5 7776 = 15241 := by
    simp only [leafOptCost, edgeLen, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero,
      Fin.val_succ, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have h7 : leafOptCost 8 7 2097152 = 4151505 := by
    simp only [leafOptCost, edgeLen, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero,
      Fin.val_succ, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h5, h7]
  norm_num

/-- Total number of client demands `n(h) = ∑_{i=0}^h (h + 1)^i` along any root-to-leaf path of
`T_{h+1, h}`. -/
def hstDemandCount (h : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (h + 1), (h + 1) ^ i

/-- Exact demand-count sandwich `(h + 1)^h ≤ hstDemandCount h ≤ (h + 1)^{h + 1}` for all `h ≥ 1`. -/
theorem hstDemandCount_bounds {h : ℕ} (hh : 1 ≤ h) :
    (h + 1) ^ h ≤ hstDemandCount h ∧ hstDemandCount h ≤ (h + 1) ^ (h + 1) := by
  unfold hstDemandCount
  constructor
  · exact Finset.single_le_sum (f := fun i => (h + 1) ^ i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_self h))
  · have hle : ∀ i ∈ Finset.range (h + 1), (h + 1) ^ i ≤ (h + 1) ^ h := fun i hi =>
      Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    calc
      ∑ i ∈ Finset.range (h + 1), (h + 1) ^ i
        ≤ ∑ _i ∈ Finset.range (h + 1), (h + 1) ^ h := Finset.sum_le_sum hle
      _ = (h + 1) * (h + 1) ^ h := by simp [smul_eq_mul]
      _ = (h + 1) ^ (h + 1) := by rw [pow_succ, mul_comm]

/-- **Asymptotic `Ω(log n / log log n)` Lower Bound Scaling (`fotakis08_omega_log_over_loglog`):**
For every `h ≥ 2`, letting `n = hstDemandCount h`:
`Real.log (Real.log n) > 0` and
`(1 / 4) * (Real.log n / Real.log (Real.log n)) ≤ ((h + 1 : ℕ) : ℝ) / 2`.
Combined with `fotakis08_ratio_gt_half_h_plus_1`, every randomized online FL algorithm has
competitive ratio strictly exceeding `(1 / 4) · (log n / log log n)` on `T_{h+1, h}`. -/
theorem fotakis08_omega_log_over_loglog {h : ℕ} (hh : 2 ≤ h) :
    let n := hstDemandCount h
    0 < Real.log (Real.log (n : ℝ)) ∧
    (1 / 4 : ℝ) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ≤ ((h + 1 : ℕ) : ℝ) / 2 := by
  intro n
  have hbd := hstDemandCount_bounds (show 1 ≤ h by omega)
  have h1_lt_log3 : (1 : ℝ) < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have hm_ge3 : (3 : ℝ) ≤ ((h + 1 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ h + 1 by omega)
  have hm_pos : (0 : ℝ) < ((h + 1 : ℕ) : ℝ) := by linarith
  have hlogm_gt1 : (1 : ℝ) < Real.log ((h + 1 : ℕ) : ℝ) :=
    lt_of_lt_of_le h1_lt_log3 (Real.log_le_log (by norm_num) hm_ge3)
  have hn_ge : (((h + 1) ^ h : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hbd.1
  have hn_le : (n : ℝ) ≤ (((h + 1) ^ (h + 1) : ℕ) : ℝ) := by exact_mod_cast hbd.2
  have hpow_pos : (0 : ℝ) < (((h + 1) ^ h : ℕ) : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hpow_pos hn_ge
  have hlogn_ge_h : (h : ℝ) ≤ Real.log (n : ℝ) := by
    have h1 : Real.log (((h + 1) ^ h : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log hpow_pos hn_ge
    rw [Nat.cast_pow, Real.log_pow] at h1
    have hh_nn : (0 : ℝ) ≤ (h : ℝ) := by positivity
    nlinarith
  have hlogn_gt1 : (1 : ℝ) < Real.log (n : ℝ) := by
    have : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    linarith
  have hloglog_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlogn_gt1
  -- Key elementary bound: `h + 1 ≤ h^2 ≤ (log n)^2`, hence `log (h + 1) ≤ 2 * log (log n)`
  have hsq : ((h + 1 : ℕ) : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by
    have hh2 : (h + 1 : ℕ) ≤ h * h := by nlinarith
    have hh2r : ((h + 1 : ℕ) : ℝ) ≤ (h : ℝ) ^ 2 := by
      have : ((h + 1 : ℕ) : ℝ) ≤ ((h * h : ℕ) : ℝ) := by exact_mod_cast hh2
      push_cast at this ⊢
      nlinarith
    have hlogn_sq : (h : ℝ) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 := by
      have hh_nn : (0 : ℝ) ≤ (h : ℝ) := by positivity
      nlinarith
    linarith
  have hlogm_le : Real.log ((h + 1 : ℕ) : ℝ) ≤ 2 * Real.log (Real.log (n : ℝ)) := by
    have h1 := Real.log_le_log hm_pos hsq
    rw [Real.log_pow] at h1
    simpa using h1
  have hlogn_le : Real.log (n : ℝ) ≤ 2 * ((h + 1 : ℕ) : ℝ) * Real.log (Real.log (n : ℝ)) := by
    have h1 : Real.log (n : ℝ) ≤ Real.log (((h + 1) ^ (h + 1) : ℕ) : ℝ) :=
      Real.log_le_log hn_pos hn_le
    rw [Nat.cast_pow, Real.log_pow] at h1
    have hpos : (0 : ℝ) ≤ ((h + 1 : ℕ) : ℝ) := by positivity
    nlinarith
  refine ⟨hloglog_pos, ?_⟩
  rw [show (1 / 4 : ℝ) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) =
      Real.log (n : ℝ) / (4 * Real.log (Real.log (n : ℝ))) by ring]
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * Real.log (Real.log (n : ℝ)))]
  linarith

/-- **Scale-Balancing Lemma (`nat_clog_balanced_log_over_loglog`):**
For every `n ≥ 16`, setting `B = ⌈2 · Real.log n / Real.log (Real.log n)⌉₊` gives
`2 ≤ B`, `Nat.clog B n ≤ B`, and `(B : ℝ) ≤ 2 * (Real.log n / Real.log (Real.log n)) + 1`. -/
theorem nat_clog_balanced_log_over_loglog {n : ℕ} (hn : 16 ≤ n) :
    let X : ℝ := 2 * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))
    let B : ℕ := Nat.ceil X
    2 ≤ B ∧ Nat.clog B n ≤ B ∧
      (B : ℝ) ≤ 2 * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) + 1 := by
  intro X B
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h1_lt_log3 : (1 : ℝ) < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have hlog9 : (2 : ℝ) < Real.log (9 : ℝ) := by
    have : (9 : ℝ) = (3 : ℝ) ^ 2 := by norm_num
    rw [this, Real.log_pow]; push_cast; linarith
  have hL_gt2 : (2 : ℝ) < Real.log (n : ℝ) :=
    lt_of_lt_of_le hlog9 (Real.log_le_log (by norm_num) (by exact_mod_cast (show 9 ≤ n by omega)))
  set L : ℝ := Real.log (n : ℝ)
  have hL_pos : 0 < L := by linarith
  have hM_pos : 0 < Real.log L := Real.log_pos (by linarith)
  -- `Real.log L < L` gives `X > 2`
  have hM_lt_L : Real.log L < L := by
    have := Real.log_le_sub_one_of_pos hL_pos; linarith
  have hX_gt2 : 2 < X := by
    change 2 < 2 * L / Real.log L
    rw [lt_div_iff₀ hM_pos]
    linarith
  have hB_ge2 : 2 ≤ B := by
    have : (2 : ℝ) < (B : ℝ) := lt_of_lt_of_le hX_gt2 (Nat.le_ceil X)
    exact_mod_cast (le_of_lt this)
  -- Key inequality: `(Real.log L)^2 ≤ 4 * L` via `Real.log (√L) ≤ √L`
  have hM_sq_le : (Real.log L) ^ 2 ≤ 4 * L := by
    have hs_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
    have hlog_s : Real.log (Real.sqrt L) ≤ Real.sqrt L := by
      have := Real.log_le_sub_one_of_pos hs_pos; linarith
    have hlog_eq : Real.log L = 2 * Real.log (Real.sqrt L) := by
      have hsq_eq : (Real.sqrt L) ^ 2 = L := Real.sq_sqrt (le_of_lt hL_pos)
      conv_lhs => rw [← hsq_eq]
      rw [Real.log_pow]; norm_num
    have hle : Real.log L ≤ 2 * Real.sqrt L := by linarith
    have hsq_rhs : (2 * Real.sqrt L) ^ 2 = 4 * L := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hL_pos)]; ring
    nlinarith
  -- Hence `L ≤ X^2`, so `Real.log L ≤ 2 * Real.log X`, so `L ≤ X * Real.log X ≤ B * Real.log B`
  have hL_le_Xsq : L ≤ X ^ 2 := by
    change L ≤ (2 * L / Real.log L) ^ 2
    rw [div_pow, le_div_iff₀ (sq_pos_of_pos hM_pos)]
    nlinarith
  have hM_le_2logX : Real.log L ≤ 2 * Real.log X := by
    have h1 := Real.log_le_log hL_pos hL_le_Xsq
    rw [Real.log_pow] at h1
    simpa using h1
  have hXlogX : L ≤ X * Real.log X := by
    have hdiv_pos : 0 < L / Real.log L := div_pos hL_pos hM_pos
    have hmul : (L / Real.log L) * Real.log L ≤ (L / Real.log L) * (2 * Real.log X) :=
      mul_le_mul_of_nonneg_left hM_le_2logX (le_of_lt hdiv_pos)
    rw [div_mul_cancel₀ L (ne_of_gt hM_pos)] at hmul
    have hrew : (L / Real.log L) * (2 * Real.log X) = X * Real.log X := by
      change (L / Real.log L) * (2 * Real.log X) = (2 * L / Real.log L) * Real.log X
      ring
    linarith
  have hBlogB : L ≤ (B : ℝ) * Real.log (B : ℝ) := by
    have hXB : X ≤ (B : ℝ) := Nat.le_ceil X
    have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
    have hlogX_le : Real.log X ≤ Real.log (B : ℝ) := Real.log_le_log (by linarith) hXB
    nlinarith
  have hn_le_BB : n ≤ B ^ B := by
    have hB_pos : (0 : ℝ) < (B : ℝ) := by linarith [Nat.le_ceil X]
    have hlog_le : Real.log (n : ℝ) ≤ Real.log (((B ^ B : ℕ) : ℝ)) := by
      rw [Nat.cast_pow, Real.log_pow]
      exact hBlogB
    have hreal_le : (n : ℝ) ≤ ((B ^ B : ℕ) : ℝ) :=
      (Real.log_le_log_iff hn_pos (by positivity)).mp hlog_le
    exact_mod_cast hreal_le
  have hclog : Nat.clog B n ≤ B := (Nat.clog_le_iff_le_pow (by omega : 1 < B)).mpr hn_le_BB
  have hB_ub : (B : ℝ) ≤ 2 * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) + 1 := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ X by linarith)
    have hXeq : X = 2 * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) := by
      change 2 * L / Real.log L = 2 * (L / Real.log L); ring
    linarith
  exact ⟨hB_ge2, hclog, hB_ub⟩

/-- **Matching `O(log n / log log n)` Deterministic Upper Bound (`abuvh04_matched_log_over_loglog_ub`):**
For every `n ≥ 16`, choosing scale base `B = ⌈2 log n / log log n⌉₊ ≥ 2` in the deterministic
`ABUVH '04` `B`-scale hierarchical partition algorithm on `(ℚ, |· - ·|)` (`lineGridPartition B hB`,
multiplicity `β = 3`) yields:
`((abuvhRun (lineGridPartition B hB) f (List.ofFn clients)).totalCost : ℝ) ≤`
`(64 * (Real.log n / Real.log (Real.log n)) + 60) * (opt.totalCost ratLineMetric f : ℝ)`,
matching `Fotakis '08`'s `Ω(log n / log log n)` lower bound up to a constant factor. -/
theorem abuvh04_matched_log_over_loglog_ub {n : ℕ} (hn : 16 ≤ n) {f : ℚ} (hf : 0 < f)
    (clients : Fin n → ℚ) (opt : OptClustering n clients) :
    let B : ℕ := Nat.ceil (2 * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)))
    let hB : 2 ≤ B := (nat_clog_balanced_log_over_loglog hn).1
    ((abuvhRun (lineGridPartition B hB) f (List.ofFn clients)).totalCost : ℝ) ≤
      (64 * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) + 60) *
        (opt.totalCost ratLineMetric f : ℝ) := by
  intro B hB
  have hbal := nat_clog_balanced_log_over_loglog hn
  have hclog_q : (Nat.clog B n : ℚ) ≤ (B : ℚ) := by exact_mod_cast hbal.2.1
  have hab := abuvh04_general_B_competitive (lineGridPartition B hB) hf clients opt
  have hfac0 : 0 ≤ opt.facCost f := by unfold OptClustering.facCost; positivity
  have hconn0 : 0 ≤ opt.connCost ratLineMetric :=
    Finset.sum_nonneg (fun j _ => ratLineMetric.dist_nonneg (clients j) (opt.assign j))
  have hB0 : (0 : ℚ) ≤ (B : ℚ) := by positivity
  have hq : (abuvhRun (lineGridPartition B hB) f (List.ofFn clients)).totalCost ≤
      (32 * (B : ℚ) + 28) * opt.totalCost ratLineMetric f := by
    unfold OptClustering.totalCost
    push_cast at hab
    nlinarith
  have hr : ((abuvhRun (lineGridPartition B hB) f (List.ofFn clients)).totalCost : ℝ) ≤
      (32 * (B : ℝ) + 28) * (opt.totalCost ratLineMetric f : ℝ) := by
    exact_mod_cast hq
  have hopt_nn : (0 : ℝ) ≤ (opt.totalCost ratLineMetric f : ℝ) := by
    have : 0 ≤ opt.totalCost ratLineMetric f := by unfold OptClustering.totalCost; linarith
    exact_mod_cast this
  have hcoeff : 32 * (B : ℝ) + 28 ≤
      64 * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) + 60 := by
    linarith [hbal.2.2]
  nlinarith

/-! ## Section 3: `Fotakis '06` Incremental Facility Merging (`O(1)`-Competitive) -/

/-- A strictly-monotone incremental coarsening trace of length `h + 1` on a client universe `U`:
at each stage `k`, `clusters k` partitions the arrived prefix `arrived k` (via `clusterOf k`),
and whenever `k₁ ≤ k₂`, any two clients placed in the same cluster at stage `k₁` remain in the
same cluster at stage `k₂` (zero splits; clusters only merge). -/
structure IncrementalCoarseningTrace (X : Type*) (h : ℕ) where
  -- Center assigned to each stage-`k` client index (`j ≤ k`, representing the batch at stage `j`).
  centerOf : Fin (h + 1) → Fin (h + 1) → X
  -- Monotone coarsening (zero splits): merged batches stay merged at every later stage.
  monotone_no_split : ∀ {k₁ k₂ : Fin (h + 1)}, k₁ ≤ k₂ → ∀ {j₁ j₂ : Fin (h + 1)},
    j₁ ≤ k₁ → j₂ ≤ k₁ → centerOf k₁ j₁ = centerOf k₁ j₂ → centerOf k₂ j₁ = centerOf k₂ j₂

/-- The `Fotakis '06` single-cluster incremental merging trace on `T_{m, h}` along path `p`:
at stage `k`, all batches `0, ..., k` are merged into a single cluster centered at `pathNode p k`
(relocating/merging the cluster center down the path with zero splits). -/
def fotakis06TMHTrace {m h : ℕ} (p : Fin h → Fin m) :
    IncrementalCoarseningTrace (HSTNode m h) h where
  centerOf k _ := pathNode p k
  monotone_no_split := by intro _ _ _ _ _ _ _ _; rfl

/-- Final cost of an `IncrementalCoarseningTrace` on the `T_{m, h}` path `p` at stage `h`:
distinct opened centers times `f` plus weighted batch connection cost. -/
def incrementalTMHCost (m h : ℕ) (f : ℚ) (hm : 2 ≤ m) (hf : 0 < f)
    (p : Fin h → Fin m) (T : IncrementalCoarseningTrace (HSTNode m h) h) : ℚ :=
  ((Finset.univ.image (T.centerOf ⟨h, Nat.lt_succ_self h⟩)).card : ℚ) * f +
    ∑ i : Fin (h + 1),
      (m : ℚ) ^ i.val *
        (hstMetric m h f hm hf).dist (pathNode p i) (T.centerOf ⟨h, Nat.lt_succ_self h⟩ i)

/-- **`Fotakis '06` Irrevocability Isolation Theorem on `T_{m, h}`
(`fotakis06_incremental_tmh_lt_two_f`):**
Allowing strictly-monotone cluster merging (zero splits) collapses the `T_{h+1, h}` cost from
`Fotakis '08`'s irrevocable lower bound `(h + 1) f` all the way down to exact `OPT = leafOptCost
(h + 1) h f < 2 f` for EVERY `h ≥ 1` and EVERY path `p`, with concrete witnesses:
- `T_{3, 2}` (`f = 9`): incremental `16 < 18 = 2 f` vs. irrevocable online DP `27`,
- `T_{6, 5}` (`f = 7776`): incremental `15241 < 15552 = 2 f` vs. irrevocable online `46656`,
- `T_{8, 7}` (`f = 2097152`): incremental `4151505 < 4194304 = 2 f` vs. irrevocable `16777216`. -/
theorem fotakis06_incremental_tmh_lt_two_f :
    (∀ {h : ℕ} (_hh : 1 ≤ h) {f : ℚ} (hf : 0 < f) (p : Fin h → Fin (h + 1)),
      incrementalTMHCost (h + 1) h f (by omega) hf p (fotakis06TMHTrace p) =
        leafOptCost (h + 1) h f ∧
      incrementalTMHCost (h + 1) h f (by omega) hf p (fotakis06TMHTrace p) < 2 * f) ∧
    (∀ p : Fin 2 → Fin 3,
      incrementalTMHCost 3 2 9 (by norm_num) (by norm_num) p (fotakis06TMHTrace p) = 16 ∧
      (16 : ℚ) < 2 * 9) ∧
    (∀ p : Fin 5 → Fin 6,
      incrementalTMHCost 6 5 7776 (by norm_num) (by norm_num) p (fotakis06TMHTrace p) = 15241 ∧
      (15241 : ℚ) < 2 * 7776) ∧
    (∀ p : Fin 7 → Fin 8,
      incrementalTMHCost 8 7 2097152 (by norm_num) (by norm_num) p (fotakis06TMHTrace p) =
        4151505 ∧
      (4151505 : ℚ) < 2 * 2097152) := by
  have hgen : ∀ {m h : ℕ} {f : ℚ} (hm : 2 ≤ m) (hf : 0 < f) (p : Fin h → Fin m),
      incrementalTMHCost m h f hm hf p (fotakis06TMHTrace p) = leafOptCost m h f := by
    intro m h f hm hf p
    unfold incrementalTMHCost fotakis06TMHTrace
    have himg : (Finset.univ.image (fun _ : Fin (h + 1) => pathNode p ⟨h, Nat.lt_succ_self h⟩)) =
        {pathNode p ⟨h, Nat.lt_succ_self h⟩} := by
      ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨_, hu⟩ => hu.symm, fun hu => ⟨⟨0, Nat.zero_lt_succ h⟩, hu.symm⟩⟩
    rw [himg, Finset.card_singleton, Nat.cast_one, one_mul]
    exact leafOptCost_eq_single_leaf_cost hm hf p
  have ht32 : leafOptCost 3 2 9 = 16 := by
    simp only [leafOptCost, edgeLen, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero,
      Fin.val_succ, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have h57 := fotakis08_certified_ratios_h5_h7
  refine ⟨fun {_} hh {_} hf p => ⟨hgen (by omega) hf p, by
      rw [hgen (by omega) hf p]; exact fotakis08_opt_lt_two_f hh hf⟩,
    fun p => ⟨by rw [hgen (by norm_num) (by norm_num) p, ht32], by norm_num⟩,
    fun p => ⟨by rw [hgen (by norm_num) (by norm_num) p, h57.1], by norm_num⟩,
    fun p => ⟨by rw [hgen (by norm_num) (by norm_num) p, h57.2.2.2.1], by norm_num⟩⟩

/-- `(ADD + MERGE)`-stable clustering of `clients : Fin n → X` in an arbitrary metric space `(X, M)`
with uniform opening cost `f > 0`:
- **ADD-stable:** adding any new facility `w : X` reduces total connection cost by at most `f`,
- **MERGE-stable:** merging any cluster `C_{c₁}` into another open facility `c₂ ∈ centers`
  increases connection cost by at least `f` (zero cluster splits!). -/
structure AddMergeStableClustering {X : Type*} [DecidableEq X] (M : MetricData X) (f : ℚ)
    {n : ℕ} (clients : Fin n → X) extends OptClustering n clients where
  -- ADD-stability: no single facility opening `w` strictly reduces total cost.
  add_stable : ∀ w : X,
    (∑ j : Fin n, max (0 : ℚ) (M.dist (clients j) (assign j) - M.dist (clients j) w)) ≤ f
  -- MERGE-stability: merging any open cluster `c₁` into another open facility `c₂` does not
  -- strictly reduce total cost (preserving zero-split monotonicity).
  merge_stable : ∀ c₁ ∈ centers, ∀ c₂ ∈ centers, c₁ ≠ c₂ →
    f ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n => assign j = c₁),
      (M.dist (clients j) c₂ - M.dist (clients j) c₁)

/-- **`Fotakis '06` General `(ADD + MERGE)`-Stability `5`-Approximation Theorem
(`fotakis06_add_merge_five_competitive`):**
Over ANY metric space `(X, M)`, ANY `f > 0`, and ANY client sequence `clients : Fin n → X`,
every `(ADD + MERGE)`-stable clustering `alg` satisfies against every offline clustering `opt`
with `opt.centers.Nonempty`:
1. `alg.connCost M ≤ opt.facCost f + opt.connCost M`,
2. `alg.facCost f ≤ opt.facCost f + 2 * alg.connCost M + 2 * opt.connCost M`,
3. `alg.totalCost M f ≤ 4 * opt.facCost f + 5 * opt.connCost M ≤ 5 * opt.totalCost M f`. -/
theorem fotakis06_add_merge_five_competitive {X : Type*} [DecidableEq X] (M : MetricData X)
    {f : ℚ} (hf : 0 < f) {n : ℕ} (clients : Fin n → X)
    (alg : AddMergeStableClustering M f clients) (opt : OptClustering n clients)
    (hopt_ne : opt.centers.Nonempty) :
    alg.toOptClustering.connCost M ≤ opt.facCost f + opt.connCost M ∧
    alg.toOptClustering.facCost f ≤
      opt.facCost f + 2 * alg.toOptClustering.connCost M + 2 * opt.connCost M ∧
    alg.toOptClustering.totalCost M f ≤ 5 * opt.totalCost M f := by
  -- Part 1: ADD-stability summed over `w ∈ opt.centers` gives `C(alg) ≤ F(opt) + C(opt)`
  have hconn : alg.toOptClustering.connCost M ≤ opt.facCost f + opt.connCost M := by
    have hsum_add :
        ∑ w ∈ opt.centers,
          ∑ j : Fin n, max (0 : ℚ) (M.dist (clients j) (alg.assign j) - M.dist (clients j) w) ≤
        opt.facCost f := by
      calc
        ∑ w ∈ opt.centers,
            ∑ j : Fin n, max (0 : ℚ) (M.dist (clients j) (alg.assign j) - M.dist (clients j) w)
          ≤ ∑ _w ∈ opt.centers, f := Finset.sum_le_sum (fun w _ => alg.add_stable w)
        _ = (opt.centers.card : ℚ) * f := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = opt.facCost f := rfl
    have hlb : alg.toOptClustering.connCost M - opt.connCost M ≤
        ∑ w ∈ opt.centers,
          ∑ j : Fin n, max (0 : ℚ) (M.dist (clients j) (alg.assign j) - M.dist (clients j) w) := by
      rw [Finset.sum_comm]
      unfold OptClustering.connCost
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro j _
      calc
        M.dist (clients j) (alg.assign j) - M.dist (clients j) (opt.assign j)
          ≤ max (0 : ℚ) (M.dist (clients j) (alg.assign j) - M.dist (clients j) (opt.assign j)) :=
            le_max_right _ _
        _ ≤ ∑ w ∈ opt.centers,
              max (0 : ℚ) (M.dist (clients j) (alg.assign j) - M.dist (clients j) w) :=
            Finset.single_le_sum
              (f := fun w => max (0 : ℚ) (M.dist (clients j) (alg.assign j) - M.dist (clients j) w))
              (fun _ _ => le_max_left 0 _) (opt.assign_mem j)
    linarith
  -- Part 2: MERGE-stability via nearest-optimal-center mapping `φ : X → X`
  have hfac : alg.toOptClustering.facCost f ≤
      opt.facCost f + 2 * alg.toOptClustering.connCost M + 2 * opt.connCost M := by
    -- Map each `c ∈ alg.centers` to a nearest optimal center `φ c ∈ opt.centers`
    have hphi_ex : ∀ c : X, ∃ w ∈ opt.centers, ∀ w' ∈ opt.centers, M.dist c w ≤ M.dist c w' := by
      intro c
      obtain ⟨w, hw, heq⟩ := Finset.exists_mem_eq_inf' hopt_ne (fun w' => M.dist c w')
      exact ⟨w, hw, fun w' hw' => heq ▸ Finset.inf'_le (fun z => M.dist c z) hw'⟩
    choose φ hφ_mem hφ_min using hphi_ex
    -- Partition `alg.centers` into fibers `F_w = {c ∈ alg.centers | φ c = w}` for `w ∈ opt.centers`
    have hcard_fiber :
        alg.centers.card =
        ∑ w ∈ opt.centers, (alg.centers.filter (fun c => φ c = w)).card := by
      have h1 := (Finset.sum_fiberwise_of_maps_to
        (s := alg.centers) (t := opt.centers) (g := φ)
        (fun c _ => hφ_mem c) (fun _ => (1 : ℕ))).symm
      simpa using h1
    -- For each `w ∈ opt.centers`, `|F_w| * f ≤ f + 2 * ∑_{c ∈ F_w} ∑_{j ∈ C_c} (d(j, c) + d(j, opt j))`
    have hper_w : ∀ w ∈ opt.centers,
        ((alg.centers.filter (fun c => φ c = w)).card : ℚ) * f ≤
          f + ∑ c ∈ alg.centers.filter (fun c => φ c = w),
            ∑ j ∈ Finset.univ.filter (fun j : Fin n => alg.assign j = c),
              (2 * M.dist (clients j) c + 2 * M.dist (clients j) (opt.assign j)) := by
      intro w _
      set Fw := alg.centers.filter (fun c => φ c = w)
      by_cases hFw : Fw.Nonempty
      · -- Choose leader `c₀ ∈ Fw` minimizing `M.dist c w`
        obtain ⟨c₀, hc₀_mem, hc₀_eq⟩ := Finset.exists_mem_eq_inf' hFw (fun c => M.dist c w)
        have hc₀_min : ∀ c ∈ Fw, M.dist c₀ w ≤ M.dist c w := fun c hc =>
          hc₀_eq ▸ Finset.inf'_le (fun z => M.dist z w) hc
        have hc₀_alg : c₀ ∈ alg.centers := (Finset.mem_filter.mp hc₀_mem).1
        -- Charge `c₀` to `f`, and charge every other `c ∈ Fw.erase c₀` via MERGE-stability into `c₀`
        have hnonleader : ∀ c ∈ Fw.erase c₀,
            f ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n => alg.assign j = c),
              (2 * M.dist (clients j) c + 2 * M.dist (clients j) (opt.assign j)) := by
          intro c hc
          have hne : c ≠ c₀ := (Finset.mem_erase.mp hc).1
          have hcFw : c ∈ Fw := (Finset.mem_erase.mp hc).2
          have hc_alg : c ∈ alg.centers := (Finset.mem_filter.mp hcFw).1
          have hφc : φ c = w := (Finset.mem_filter.mp hcFw).2
          have hmerge := alg.merge_stable c hc_alg c₀ hc₀_alg hne
          refine le_trans hmerge (Finset.sum_le_sum ?_)
          intro j _
          -- `d(j, c₀) - d(j, c) ≤ d(c, c₀) ≤ d(c, w) + d(w, c₀) ≤ 2 d(c, w) ≤ 2 d(c, opt j) ≤ 2(d(j,c)+d(j,opt j))`
          have ht1 : M.dist (clients j) c₀ ≤ M.dist (clients j) c + M.dist c c₀ :=
            M.dist_triangle _ _ _
          have ht2 : M.dist c c₀ ≤ M.dist c w + M.dist w c₀ := M.dist_triangle _ _ _
          have hsym1 : M.dist w c₀ = M.dist c₀ w := M.dist_symm w c₀
          have hle_lead : M.dist c₀ w ≤ M.dist c w := hc₀_min c hcFw
          have hle_opt : M.dist c w ≤ M.dist c (opt.assign j) := by
            rw [← hφc]; exact hφ_min c (opt.assign j) (opt.assign_mem j)
          have ht3 : M.dist c (opt.assign j) ≤
              M.dist c (clients j) + M.dist (clients j) (opt.assign j) :=
            M.dist_triangle _ _ _
          have hsym2 : M.dist c (clients j) = M.dist (clients j) c := M.dist_symm c (clients j)
          linarith
        have hsum_er := Finset.sum_le_sum hnonleader
        rw [Finset.sum_const, nsmul_eq_mul] at hsum_er
        have hcard_er : (Fw.erase c₀).card + 1 = Fw.card := Finset.card_erase_add_one hc₀_mem
        have hcard_q : ((Fw.erase c₀).card : ℚ) + 1 = (Fw.card : ℚ) := by exact_mod_cast hcard_er
        have hnn_sum :
            ∑ c ∈ Fw.erase c₀,
              ∑ j ∈ Finset.univ.filter (fun j : Fin n => alg.assign j = c),
                (2 * M.dist (clients j) c + 2 * M.dist (clients j) (opt.assign j)) ≤
            ∑ c ∈ Fw,
              ∑ j ∈ Finset.univ.filter (fun j : Fin n => alg.assign j = c),
                (2 * M.dist (clients j) c + 2 * M.dist (clients j) (opt.assign j)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset c₀ Fw)
          intro c _ _
          exact Finset.sum_nonneg (fun j _ => by
            have := M.dist_nonneg (clients j) c
            have := M.dist_nonneg (clients j) (opt.assign j)
            linarith)
        nlinarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hFw
        simp only [hFw, Finset.card_empty, Nat.cast_zero, zero_mul, Finset.sum_empty, add_zero]
        exact le_of_lt hf
    -- Sum `hper_w` over all `w ∈ opt.centers`
    have hsum_w := Finset.sum_le_sum hper_w
    have hlhs :
        ∑ w ∈ opt.centers, ((alg.centers.filter (fun c => φ c = w)).card : ℚ) * f =
          alg.toOptClustering.facCost f := by
      rw [← Finset.sum_mul]
      unfold OptClustering.facCost
      congr 1
      exact_mod_cast hcard_fiber.symm
    have hrhs_c :
        ∑ w ∈ opt.centers, ∑ c ∈ alg.centers.filter (fun c => φ c = w),
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => alg.assign j = c),
            (2 * M.dist (clients j) c + 2 * M.dist (clients j) (opt.assign j)) =
        2 * alg.toOptClustering.connCost M + 2 * opt.connCost M := by
      have h1 := Finset.sum_fiberwise_of_maps_to
        (s := alg.centers) (t := opt.centers) (g := φ)
        (fun c _ => hφ_mem c)
        (fun c => ∑ j ∈ Finset.univ.filter (fun j : Fin n => alg.assign j = c),
          (2 * M.dist (clients j) c + 2 * M.dist (clients j) (opt.assign j)))
      rw [h1]
      have h2 :
          ∑ c ∈ alg.centers, ∑ j ∈ Finset.univ.filter (fun j : Fin n => alg.assign j = c),
            (2 * M.dist (clients j) c + 2 * M.dist (clients j) (opt.assign j)) =
          ∑ c ∈ alg.centers, ∑ j ∈ Finset.univ.filter (fun j : Fin n => alg.assign j = c),
            (2 * M.dist (clients j) (alg.assign j) + 2 * M.dist (clients j) (opt.assign j)) := by
        apply Finset.sum_congr rfl
        intro c _
        apply Finset.sum_congr rfl
        intro j hj
        rw [(Finset.mem_filter.mp hj).2]
      rw [h2, Finset.sum_fiberwise_of_maps_to (fun j _ => alg.assign_mem j)]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      rfl
    rw [hlhs, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hrhs_c] at hsum_w
    unfold OptClustering.facCost at hsum_w ⊢
    linarith
  -- Part 3: Combine `hconn` and `hfac` -> `≤ 4 F(opt) + 5 C(opt) ≤ 5 OPT`
  have hfac_nn : 0 ≤ opt.facCost f := by unfold OptClustering.facCost; positivity
  have htot : alg.toOptClustering.totalCost M f ≤ 5 * opt.totalCost M f := by
    unfold OptClustering.totalCost
    linarith
  exact ⟨hconn, hfac, htot⟩

/-- **Weighted-Super-Demand Coarsening Triangle Inequality (`fotakis06_super_demand_opt_bound`):**
Replacing each client `clients j` by its prior-phase cluster center `priorAssign j` (with prior
connection error `E_prev = ∑_j d(clients j, priorAssign j)`) perturbs the optimal connection cost
to any reference solution `opt` by at most `E_prev`:
`∑_j d(priorAssign j, opt.assign j) ≤ opt.connCost M + ∑_j d(clients j, priorAssign j)`. -/
theorem fotakis06_super_demand_opt_bound {X : Type*} [DecidableEq X] (M : MetricData X)
    {n : ℕ} (clients : Fin n → X) (priorAssign : Fin n → X) (opt : OptClustering n clients) :
    (∑ j : Fin n, M.dist (priorAssign j) (opt.assign j)) ≤
      opt.connCost M + ∑ j : Fin n, M.dist (clients j) (priorAssign j) := by
  unfold OptClustering.connCost
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  have htri := M.dist_triangle (priorAssign j) (clients j) (opt.assign j)
  have hsym := M.dist_symm (priorAssign j) (clients j)
  linarith

/-- **`Fotakis '06` Strictly-Monotone Phase-Doubling Geometric Coarsening Recurrence
(`fotakis06_monotone_coarsening_geometric_bound`):**
Suppose offline `α`-approximation (`α ≥ 1`) is invoked on weighted super-demands at phases
`p = 0, 1, ..., P` with phase-threshold ratio `r > α`, satisfying:
- `E 0 = 0`,
- `E (p + 1) ≤ α * (optVal (p + 1) + E p)` (from `fotakis06_super_demand_opt_bound`), and
- `optVal p ≤ optVal (p + 1) / r` with `optVal p ≥ 0`.
Then for every phase `p`:
1. `E p ≤ (α * r / (r - α)) * optVal p` (exact geometric fixed point), and
2. at `α = 3` (`Jain–Vazirani '01` offline LMP) and `r = 6`, `E p ≤ 6 * optVal p`. -/
theorem fotakis06_monotone_coarsening_geometric_bound {α r : ℚ} (hα : 1 ≤ α) (hr : α < r)
    (E optVal : ℕ → ℚ) (hopt_nn : ∀ p, 0 ≤ optVal p) (hE0 : E 0 = 0)
    (hstep : ∀ p, E (p + 1) ≤ α * (optVal (p + 1) + E p))
    (hgrow : ∀ p, optVal p ≤ optVal (p + 1) / r) :
    ∀ p : ℕ, E p ≤ (α * r / (r - α)) * optVal p := by
  have hr_pos : 0 < r := by linarith
  have hdiff_pos : 0 < r - α := by linarith
  have hcoeff_nn : 0 ≤ α * r / (r - α) := by positivity
  intro p
  induction p with
  | zero =>
      rw [hE0]
      exact mul_nonneg hcoeff_nn (hopt_nn 0)
  | succ p ih =>
      have h1 := hstep p
      have h2 := hgrow p
      have h3 : E p ≤ (α * r / (r - α)) * (optVal (p + 1) / r) :=
        le_trans ih (mul_le_mul_of_nonneg_left h2 hcoeff_nn)
      have hsimp : α * (optVal (p + 1) + (α * r / (r - α)) * (optVal (p + 1) / r)) =
          (α * r / (r - α)) * optVal (p + 1) := by
        field_simp [ne_of_gt hr_pos, ne_of_gt hdiff_pos]
        ring
      have h4 : α * (optVal (p + 1) + E p) ≤
          α * (optVal (p + 1) + (α * r / (r - α)) * (optVal (p + 1) / r)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith

/-- Concrete instantiation of `fotakis06_monotone_coarsening_geometric_bound` at `α = 3` and
`r = 6`: `E p ≤ 6 * optVal p` for every phase `p`. -/
theorem fotakis06_monotone_coarsening_six_opt (E optVal : ℕ → ℚ)
    (hopt_nn : ∀ p, 0 ≤ optVal p) (hE0 : E 0 = 0)
    (hstep : ∀ p, E (p + 1) ≤ 3 * (optVal (p + 1) + E p))
    (hgrow : ∀ p, optVal p ≤ optVal (p + 1) / 6) :
    ∀ p : ℕ, E p ≤ 6 * optVal p := by
  intro p
  have h := fotakis06_monotone_coarsening_geometric_bound (α := 3) (r := 6)
    (by norm_num) (by norm_num) E optVal hopt_nn hE0 hstep hgrow p
  norm_num at h
  exact h

end PNP.OnlineFacilityHSTLowerBoundAndIncrementalTheorem
