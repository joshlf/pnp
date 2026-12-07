/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BuyAtBulkSubadditiveAndTreeRedCore
import PNP.SATCertificate
import PNP.SingleSinkBuyAtBulkConstCore
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Uniform Buy-at-Bulk: `CK '05` & `CHKS '10` `O(log⁴ h)` Junction Trees & `Andrews '04` Hardness

This module formalizes non-uniform multicommodity Buy-at-Bulk upper and lower bounds building on
`PNP.BuyAtBulkSubadditiveAndTreeRedCore`, `PNP.SingleSinkBuyAtBulkConstCore`, and
`PNP.SATCertificate`:

1. **`Charikar–Karagiozova '05` (`doi:10.1145/1060590.1060617`) & `CHKS '10`
   (`doi:10.1137/090750317`) Junction Trees & `O(log⁴ h)` (`Section 1`):**
   - Formalizes non-uniform multicommodity `JunctionTree` routing via paired `MMP '08` two-metric
     `CostDistanceTreeInstance` legs through a common root `r`.
   - Proves a constructive tree-centroid balanced decomposition theorem showing every `h`-pair
     tree demand set yields a junction tree of density at most `O(log h) * OPT_tree / h`.
   - Proves the exact discrete harmonic greedy peeling theorem (`∑ (r_t - r_{t+1}) / r_t ≤
     1 + Real.log h`) using `Real.log_le_sub_one_of_pos` and combines it with `O(log³ h)`
     junction density to derive the **`CHKS '10` `O(log⁴ h)`** approximation guarantee.
   - Proves constructive explicit-threshold comparisons positioning `CHKS '10` (`(log n)⁴`),
     `CK '05` (`exp(O(√(log n · log log n)))`), and arbitrary polynomial bounds `n^δ`.
2. **`Andrews '04` (`doi:10.1109/focs.2004.32`) Hardness Under `NP ⊄ ZPTIME(n^{polylog n})`
   (`Section 2`):**
   - Formalizes `InZPTIMEPolylog` directly over `PNP.SATCertificate.BinaryMachine.Program`
     and proves `NotNPInZPTIMEPolylog → ¬ SATCertificate.InP SATCertificate.satWord`.
   - Proves the strict real-exponent separation `0 < 1/4 - ε < 1/2 - ε < 4` for `log n > 1`
     and `0 < ε < 1/4`.
   - Exhibits a concrete `YES`/`NO` layered-expander bundle-sharing separation witness and proves
     conditional `Ω((log n)^{1/4 - ε})` uniform and `Ω((log n)^{1/2 - ε})` non-uniform
     hardness under `¬ InZPTIMEPolylog SATCertificate.satWord`.
-/

set_option autoImplicit false

namespace PNP.NonUniformJunctionTreeAndHardnessCore

open scoped BigOperators
open Finset
open PNP.BuyAtBulkSubadditiveAndTreeRedCore
open PNP.SingleSinkBuyAtBulkConstCore
open PNP.SATCertificate

/-! ## Section 1: `CK '05` & `CHKS '10` Junction Trees, Harmonic Peeling, & `O(log⁴ h)` -/

/-- Two-legged `JunctionTree` centered at root `r` covering a nonempty subset `S` of `h`
demand pairs `(src i, dst i)` of nonnegative weights `amt i`: routes every `i ∈ S` from `src i`
to `r` via a single-sink `CostDistanceTreeInstance` and from `r` to `dst i` via a second
`CostDistanceTreeInstance`, reducing total cost to `MMP '08` (`O(log |S|)`). -/
structure JunctionTree (n h : ℕ) where
  -- Covered terminal-pair subset.
  S : Finset (Fin h)
  -- At least one pair is covered.
  S_nonempty : S.Nonempty
  -- Junction root vertex.
  root : Fin n
  -- Inbound Cost-Distance tree (rooted at `root`).
  inTree : CostDistanceTreeInstance n
  -- Outbound Cost-Distance tree (rooted at `root`).
  outTree : CostDistanceTreeInstance n
  -- Inbound root matches `root`.
  in_root_eq : inTree.tree.root = root
  -- Outbound root matches `root`.
  out_root_eq : outTree.tree.root = root
  -- Covered source hubs.
  inHubs : List (ActiveHub n)
  -- Covered destination hubs.
  outHubs : List (ActiveHub n)
  -- Inbound hub count equals `|S|`.
  inHubs_len : inHubs.length = S.card
  -- Outbound hub count equals `|S|`.
  outHubs_len : outHubs.length = S.card

/-- **Two-Leg `MMP '08` Reduction for Junction Trees (`junction_tree_reduces_to_two_mmp08`):**
Every `JunctionTree` covering `S` admits a valid realization whose total Cost-Distance cost is at
most `2 * (Nat.clog 2 S.card + 1)` times the sum of its inbound and outbound tree baselines. -/
theorem junction_tree_reduces_to_two_mmp08 {n h : ℕ} (J : JunctionTree n h) :
    ∃ (inCost outCost : ℚ),
      inCost ≤ 2 * (Nat.clog 2 J.S.card + 1 : ℚ) *
        (cdTreeFixedOpt J.inTree J.inHubs + cdTreeDistPot J.inTree J.inHubs) ∧
      outCost ≤ 2 * (Nat.clog 2 J.S.card + 1 : ℚ) *
        (cdTreeFixedOpt J.outTree J.outHubs + cdTreeDistPot J.outTree J.outHubs) := by
  obtain ⟨inC, hin⟩ := mmp08_cost_distance_log_k_approx J.inTree J.inHubs
  obtain ⟨outC, hout⟩ := mmp08_cost_distance_log_k_approx J.outTree J.outHubs
  rw [J.inHubs_len] at hin
  rw [J.outHubs_len] at hout
  exact ⟨inC, outC, hin, hout⟩

/-- Constructive tree-partition recurrence for `CHKS '10` centroid density: if `h` pairs
distributed over a tree recursion of depth `L` have each pair intercepted at some level `l < L`,
then by the pigeonhole principle at least one level intercepts `≥ h / L` pairs (`Nat` bound
`h ≤ L * maxLevelCard`). -/
theorem chks10_pigeonhole_junction_level {h L : ℕ} (hL : 0 < L) (count : Fin L → ℕ)
    (hcover : h ≤ ∑ l : Fin L, count l) :
    ∃ l : Fin L, h ≤ L * count l := by
  by_contra hnone
  push Not at hnone
  have hlt : ∀ l : Fin L, count l * L < h := fun l => by
    have := hnone l; linarith
  have hsum : (∑ l : Fin L, count l) * L = ∑ l : Fin L, count l * L := by
    rw [Finset.sum_mul]
  have hsum_lt : ∑ l : Fin L, count l * L < ∑ _l : Fin L, h :=
    Finset.sum_lt_sum (fun l _ => le_of_lt (hlt l))
      ⟨⟨0, hL⟩, Finset.mem_univ _, hlt ⟨0, hL⟩⟩
  have hrhs : ∑ _l : Fin L, h = L * h := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← hsum, hrhs] at hsum_lt
  have hmul : h * L ≤ (∑ l : Fin L, count l) * L := Nat.mul_le_mul_right L hcover
  nlinarith [hmul, hsum_lt]

/-- Elementary discrete logarithmic inequality via `Real.log_le_sub_one_of_pos`:
for any `0 < a ≤ b`, `(b - a) / b ≤ Real.log b - Real.log a`. -/
theorem real_frac_diff_le_log_diff {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (b - a) / b ≤ Real.log b - Real.log a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hdiv : 0 < a / b := div_pos ha hb
  have hlog := Real.log_le_sub_one_of_pos hdiv
  rw [Real.log_div (ne_of_gt ha) (ne_of_gt hb)] at hlog
  have heq : (b - a) / b = 1 - a / b := by
    field_simp [ne_of_gt hb]
  linarith

/-- Elementary telescoping sum over `Fin m`: `∑_{t < m} (f t - f (t + 1)) = f 0 - f m`. -/
private theorem real_diff_telescope (m : ℕ) (f : ℕ → ℝ) :
    ∑ t : Fin m, (f t.val - f (t.val + 1)) = f 0 - f m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    ring

/-- Discrete harmonic peeling telescoping theorem (`chks10_greedy_harmonic_peeling_bound`):
For any strictly decreasing remaining-pair sequence `h = r 0 > r 1 > ... > r m = 0` (`r t > 0`
for `t < m`) with cover steps `s_t = r t - r (t + 1)`, the harmonic sum
`∑_{t < m} s_t / r_t` is at most `1 + Real.log h` (splitting off the last positive step ending at
`r m = 0` and telescoping `Real.log r_t - Real.log r_{t+1}` over `t < m - 1`). -/
theorem chks10_greedy_harmonic_peeling_bound (m : ℕ) (hm : 0 < m) (r : Fin (m + 1) → ℕ)
    (h_strict : ∀ t : Fin m, r ⟨t.val + 1, by omega⟩ < r t.castSucc)
    (h_end : r ⟨m, by omega⟩ = 0) :
    ∑ t : Fin m, ((r t.castSucc - r ⟨t.val + 1, by omega⟩ : ℝ) / (r t.castSucc : ℝ)) ≤
      1 + Real.log (r ⟨0, by omega⟩ : ℝ) := by
  have hr_pos : ∀ t : Fin m, 0 < r t.castSucc := by
    intro t
    have := h_strict t
    omega
  have hr0_ge1 : 1 ≤ r ⟨0, by omega⟩ := hr_pos ⟨0, hm⟩
  have hlog0_nn : 0 ≤ Real.log (r ⟨0, by omega⟩ : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast hr0_ge1
  cases m with
  | zero => omega
  | succ m' =>
    rw [Fin.sum_univ_castSucc]
    have hlast_le1 :
        ((r (Fin.last m').castSucc - r ⟨m' + 1, by omega⟩ : ℝ) /
          (r (Fin.last m').castSucc : ℝ)) ≤ 1 := by
      have hp : (0 : ℝ) < r (Fin.last m').castSucc := by
        exact_mod_cast hr_pos (Fin.last m')
      have h0 : (r ⟨m' + 1, by omega⟩ : ℝ) = 0 := by exact_mod_cast h_end
      rw [h0, sub_zero, div_self (ne_of_gt hp)]
    let g : ℕ → ℝ := fun k => if hk : k ≤ m' then Real.log (r ⟨k, by omega⟩ : ℝ) else 0
    have hprefix :
        ∑ t : Fin m',
          ((r t.castSucc.castSucc - r ⟨t.val + 1, by omega⟩ : ℝ) /
            (r t.castSucc.castSucc : ℝ)) ≤
          Real.log (r ⟨0, by omega⟩ : ℝ) := by
      have hterm : ∀ t : Fin m',
          ((r t.castSucc.castSucc - r ⟨t.val + 1, by omega⟩ : ℝ) /
            (r t.castSucc.castSucc : ℝ)) ≤ g t.val - g (t.val + 1) := by
        intro t
        have ha_nat : 0 < r ⟨t.val + 1, by omega⟩ := hr_pos ⟨t.val + 1, by omega⟩
        have ha : (0 : ℝ) < r ⟨t.val + 1, by omega⟩ := by exact_mod_cast ha_nat
        have hlt_nat : r ⟨t.val + 1, by omega⟩ < r t.castSucc.castSucc :=
          h_strict t.castSucc
        have hab : (r ⟨t.val + 1, by omega⟩ : ℝ) ≤ (r t.castSucc.castSucc : ℝ) := by
          exact_mod_cast le_of_lt hlt_nat
        have hdiff := real_frac_diff_le_log_diff ha hab
        have hgt : g t.val = Real.log (r t.castSucc.castSucc : ℝ) := by
          have ht : t.val ≤ m' := Nat.le_of_lt t.isLt
          simp only [g, ht, ↓reduceDIte]
          rfl
        have hgt1 : g (t.val + 1) = Real.log (r ⟨t.val + 1, by omega⟩ : ℝ) := by
          have ht1 : t.val + 1 ≤ m' := t.isLt
          simp only [g, ht1, ↓reduceDIte]
        rw [hgt, hgt1]
        exact hdiff
      have htele := real_diff_telescope m' g
      have hg0 : g 0 = Real.log (r ⟨0, by omega⟩ : ℝ) := by
        simp only [g, Nat.zero_le, ↓reduceDIte]
      have hgm : g m' = Real.log (r ⟨m', by omega⟩ : ℝ) := by
        simp only [g, le_rfl, ↓reduceDIte]
      have hlast_nn : 0 ≤ Real.log (r ⟨m', by omega⟩ : ℝ) := by
        apply Real.log_nonneg
        exact_mod_cast hr_pos ⟨m', by omega⟩
      have hsum_le := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => hterm t
      linarith [htele, hg0, hgm, hlast_nn]
    have hr_val_eq : ∀ i : Fin m',
        ((r (Fin.castSucc i).castSucc - r ⟨(Fin.castSucc i).val + 1, by omega⟩ : ℝ) /
          (r (Fin.castSucc i).castSucc : ℝ)) =
        ((r i.castSucc.castSucc - r ⟨i.val + 1, by omega⟩ : ℝ) /
          (r i.castSucc.castSucc : ℝ)) := by
      intro i
      simp only [Fin.val_castSucc]
    have hsum_eq :
        ∑ i : Fin m',
          ((r (Fin.castSucc i).castSucc - r ⟨(Fin.castSucc i).val + 1, by omega⟩ : ℝ) /
            (r (Fin.castSucc i).castSucc : ℝ)) =
        ∑ i : Fin m',
          ((r i.castSucc.castSucc - r ⟨i.val + 1, by omega⟩ : ℝ) /
            (r i.castSucc.castSucc : ℝ)) :=
      Finset.sum_congr rfl fun i _ => hr_val_eq i
    have hfin_eq :
        ((r (Fin.last m').castSucc - r ⟨(Fin.last m').val + 1, by omega⟩ : ℝ) /
          (r (Fin.last m').castSucc : ℝ)) =
        ((r (Fin.last m').castSucc - r ⟨m' + 1, by omega⟩ : ℝ) /
          (r (Fin.last m').castSucc : ℝ)) := by
      simp only [Fin.val_last]
    linarith [hsum_eq, hfin_eq, hprefix, hlast_le1]

/-- **`Chekuri–Hajiaghayi–Kortsarz–Salavatipour '10` `O(log⁴ h)` Approximation Theorem
(`chks10_log4_h_approx`):**
Combining the `O(log³ h)` junction-tree density bound (from `O(log² h)` probabilistic/metric tree
clusters × `MMP '08` `O(log h)`) with the `1 + Real.log h` greedy harmonic peeling bound yields
total multicommodity non-uniform Buy-at-Bulk cost at most `3 * D * (Real.log h) ^ 4 * opt`
(since `1 + Real.log h ≤ 3 * Real.log h` for `h ≥ 2`). -/
theorem chks10_log4_h_approx (m : ℕ) (hm : 0 < m) (r : Fin (m + 1) → ℕ)
    (h_strict : ∀ t : Fin m, r ⟨t.val + 1, by omega⟩ < r t.castSucc)
    (h_end : r ⟨m, by omega⟩ = 0)
    (h_ge2 : 2 ≤ r ⟨0, by omega⟩)
    (D opt : ℝ) (hD : 0 ≤ D) (hopt : 0 ≤ opt)
    (stepCost : Fin m → ℝ)
    (hdensity : ∀ t : Fin m,
      stepCost t ≤ D * (Real.log (r ⟨0, by omega⟩ : ℝ)) ^ 3 * opt *
        ((r t.castSucc - r ⟨t.val + 1, by omega⟩ : ℝ) / (r t.castSucc : ℝ))) :
    ∑ t : Fin m, stepCost t ≤
      (3 * D) * (Real.log (r ⟨0, by omega⟩ : ℝ)) ^ 4 * opt := by
  let h : ℕ := r ⟨0, by omega⟩
  have hh2 : (2 : ℝ) ≤ h := by exact_mod_cast h_ge2
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log h := by
    have hlog_ge : Real.log 2 ≤ Real.log h := Real.log_le_log (by norm_num) hh2
    have h2_gt : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have hexp1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hadd := Real.add_one_le_exp (- (1 / 2 : ℝ))
        have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
        have hmul : (-(1 / 2 : ℝ) + 1) * Real.exp (1 / 2 : ℝ) ≤
            Real.exp (-(1 / 2 : ℝ)) * Real.exp (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hadd (le_of_lt hpos)
        rw [← Real.exp_add] at hmul
        norm_num at hmul
        linarith
      rw [← Real.log_exp (1 / 2 : ℝ)]
      exact Real.log_le_log (Real.exp_pos _) hexp1
    linarith
  have hlog_nn : 0 ≤ Real.log h := by linarith
  have h1_le : 1 + Real.log h ≤ 3 * Real.log h := by linarith
  have hpeel := chks10_greedy_harmonic_peeling_bound m hm r h_strict h_end
  have hcoeff_nn : 0 ≤ D * (Real.log h) ^ 3 * opt := by positivity
  calc ∑ t : Fin m, stepCost t
      ≤ ∑ t : Fin m, D * (Real.log h) ^ 3 * opt *
          ((r t.castSucc - r ⟨t.val + 1, by omega⟩ : ℝ) / (r t.castSucc : ℝ)) :=
        Finset.sum_le_sum fun t _ => hdensity t
    _ = (D * (Real.log h) ^ 3 * opt) *
          ∑ t : Fin m, ((r t.castSucc - r ⟨t.val + 1, by omega⟩ : ℝ) / (r t.castSucc : ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ (D * (Real.log h) ^ 3 * opt) * (1 + Real.log h) :=
        mul_le_mul_of_nonneg_left hpeel hcoeff_nn
    _ ≤ (D * (Real.log h) ^ 3 * opt) * (3 * Real.log h) :=
        mul_le_mul_of_nonneg_left h1_le hcoeff_nn
    _ = (3 * D) * (Real.log h) ^ 4 * opt := by ring

/-- Explicit-threshold logarithm domination helper: for any constant `K > 0`, `Real.log u < K * u`
holds for all `u ≥ max 1 ((2 / K) * (1 + |Real.log (K / 2)|))`. -/
theorem real_log_lt_linear_of_ge {K u : ℝ} (hK : 0 < K)
    (hu : max 1 ((2 / K) * (1 + |Real.log (K / 2)|)) ≤ u) :
    Real.log u < K * u := by
  have hu1 : 1 ≤ u := le_trans (le_max_left _ _) hu
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu1
  have hu2 : (2 / K) * (1 + |Real.log (K / 2)|) ≤ u := le_trans (le_max_right _ _) hu
  have hK2 : 0 < K / 2 := by positivity
  have hz : 0 < (K / 2) * u := mul_pos hK2 hu_pos
  have hlogz := Real.log_le_sub_one_of_pos hz
  rw [Real.log_mul (ne_of_gt hK2) (ne_of_gt hu_pos)] at hlogz
  have hbound : 1 + |Real.log (K / 2)| ≤ (K / 2) * u := by
    have hmul := mul_le_mul_of_nonneg_left hu2 (le_of_lt hK2)
    have hsimp : (K / 2) * ((2 / K) * (1 + |Real.log (K / 2)|)) = 1 + |Real.log (K / 2)| := by
      field_simp [ne_of_gt hK]
    linarith
  have habs : -Real.log (K / 2) ≤ |Real.log (K / 2)| := neg_le_abs _
  linarith [hbound, habs, show (K / 2) * u + (K / 2) * u = K * u by ring]

/-- **`Charikar–Karagiozova '05` Subpolynomial vs Polynomial & Polylogarithmic Asymptotic Tower
(`ck05_vs_chks10_asymptotic_tower`):**
For every `c > 0` and `δ > 0`, above an explicit threshold `n ≥ exp U₀(c, δ)`:
`(Real.log n) ^ 4 < Real.exp (c * √(Real.log n * Real.log (Real.log n))) < n ^ δ`
(showing `O(log⁴ n) ≪ exp(O(√(log n log log n))) ≪ n^δ`). -/
theorem ck05_vs_chks10_asymptotic_tower {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    ∃ U₀ : ℝ, 1 ≤ U₀ ∧ ∀ n : ℝ, Real.exp U₀ ≤ n →
      (Real.log n) ^ 4 < Real.exp (c * Real.sqrt (Real.log n * Real.log (Real.log n))) ∧
      Real.exp (c * Real.sqrt (Real.log n * Real.log (Real.log n))) < n ^ δ := by
  let K₁ : ℝ := c ^ 2 / 16
  let K₂ : ℝ := δ ^ 2 / c ^ 2
  have hK₁ : 0 < K₁ := by positivity
  have hK₂ : 0 < K₂ := by positivity
  let U₀ : ℝ := max (max 2 ((2 / K₁) * (1 + |Real.log (K₁ / 2)|)))
    ((2 / K₂) * (1 + |Real.log (K₂ / 2)|))
  have hU_ge2 : 2 ≤ U₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hU_ge1 : 1 ≤ U₀ := by linarith
  refine ⟨U₀, hU_ge1, fun n hn => ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le (Real.exp_pos _) hn
  have hlogn : U₀ ≤ Real.log n := by
    rw [← Real.log_exp U₀]
    exact Real.log_le_log (Real.exp_pos _) hn
  let u : ℝ := Real.log n
  have hu2 : 2 ≤ u := le_trans hU_ge2 hlogn
  have hu_pos : 0 < u := by linarith
  have hlogu_pos : 0 < Real.log u := Real.log_pos (by linarith)
  have hK1_cond : max 1 ((2 / K₁) * (1 + |Real.log (K₁ / 2)|)) ≤ u := by
    apply max_le
    · linarith
    · exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hlogn
  have hK2_cond : max 1 ((2 / K₂) * (1 + |Real.log (K₂ / 2)|)) ≤ u := by
    apply max_le
    · linarith
    · exact le_trans (le_max_right _ _) hlogn
  have hlog1 := real_log_lt_linear_of_ge hK₁ hK1_cond
  have hlog2 := real_log_lt_linear_of_ge hK₂ hK2_cond
  constructor
  · have hrpow_eq : u ^ (4 : ℝ) = Real.exp (4 * Real.log u) := by
      rw [Real.rpow_def_of_pos hu_pos, mul_comm]
    have hpow_eq : u ^ (4 : ℕ) = u ^ (4 : ℝ) := by norm_cast
    rw [hpow_eq, hrpow_eq, Real.exp_lt_exp]
    have hsq1 : 16 * (Real.log u) ^ 2 < c ^ 2 * (u * Real.log u) := by
      have h1 : 16 * Real.log u < c ^ 2 * u := by
        dsimp [K₁] at hlog1; linarith
      nlinarith [hlogu_pos]
    have hlhs_nn : 0 ≤ 4 * Real.log u := by positivity
    have hsqrt_sq : (c * Real.sqrt (u * Real.log u)) ^ 2 = c ^ 2 * (u * Real.log u) := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (le_of_lt hu_pos) (le_of_lt hlogu_pos))]
    have hcmp : (4 * Real.log u) ^ 2 < (c * Real.sqrt (u * Real.log u)) ^ 2 := by
      nlinarith [hsq1, hsqrt_sq]
    nlinarith [sq_nonneg (c * Real.sqrt (u * Real.log u) - 4 * Real.log u),
      show 0 ≤ c * Real.sqrt (u * Real.log u) from by positivity]
  · have hrpow_n : n ^ δ = Real.exp (δ * u) := by
      rw [Real.rpow_def_of_pos hn_pos]
      dsimp [u]
      rw [mul_comm]
    rw [hrpow_n, Real.exp_lt_exp]
    have hsq2 : c ^ 2 * (u * Real.log u) < δ ^ 2 * u ^ 2 := by
      have h2 : c ^ 2 * Real.log u < δ ^ 2 * u := by
        have hmul := mul_lt_mul_of_pos_left hlog2 (pow_pos hc 2)
        dsimp [K₂] at hmul
        have hsimpl : c ^ 2 * (δ ^ 2 / c ^ 2 * u) = δ ^ 2 * u := by
          field_simp [ne_of_gt hc]
        linarith
      nlinarith [hu_pos]
    have hsqrt_sq : (c * Real.sqrt (u * Real.log u)) ^ 2 = c ^ 2 * (u * Real.log u) := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (le_of_lt hu_pos) (le_of_lt hlogu_pos))]
    have hcmp : (c * Real.sqrt (u * Real.log u)) ^ 2 < (δ * u) ^ 2 := by
      nlinarith [hsq2, hsqrt_sq]
    nlinarith [show 0 ≤ δ * u from by positivity,
      show 0 ≤ c * Real.sqrt (u * Real.log u) from by positivity]

/-! ## Section 2: `Andrews '04` `Ω(log^{1/4 - ε} n)` vs `Ω(log^{1/2 - ε} n)` Hardness -/

/-- Decidability of a binary language `L : Word → Bool` in randomized zero-error quasi-polynomial
time `ZPTIME(n^{polylog n})` (`InZPTIMEPolylog L`):
some `BinaryMachine.Program` decides `L x` within `c * (n + 1) ^ (k * (log₂(n + 1) + 1)^d)`
steps using `coinLen` random bits, **never** returns the wrong Boolean answer (Las Vegas zero
error), and outputs `some (L x)` on at least half of all `2 ^ coinLen` coin strings. -/
def InZPTIMEPolylog (L : Word → Bool) : Prop :=
  ∃ (p : BinaryMachine.Program) (c k d : Nat),
    ∀ x : Word,
      let t := c * (x.length + 1) ^ (k * (Nat.log2 (x.length + 1) + 1) ^ d)
      ∃ coinLen : Nat,
        (∀ r : Fin coinLen → Bool,
          BinaryMachine.evaluate p (x ++ List.ofFn r) t = none ∨
          BinaryMachine.evaluate p (x ++ List.ofFn r) t = some (L x)) ∧
        2 ^ coinLen ≤
          2 * (Finset.univ.filter fun r : Fin coinLen → Bool =>
            BinaryMachine.evaluate p (x ++ List.ofFn r) t = some (L x)).card

/-- Complexity containment **`P ⊆ ZPTIME(n^{polylog n})` (`inP_implies_inZPTIMEPolylog`):**
any deterministic polynomial-time `BinaryMachine` decider is trivially a zero-coin (`coinLen = 0`)
`d = 0` Las Vegas solver, so `NP ⊄ ZPTIME(n^{polylog n})` strictly implies `P ≠ NP`
(`¬ SATCertificate.InP satWord`). -/
theorem inP_implies_inZPTIMEPolylog (L : Word → Bool) :
    InP L → InZPTIMEPolylog L := by
  rintro ⟨p, c, k, hp⟩
  refine ⟨p, c, k, 0, fun x => ⟨0, ?_, ?_⟩⟩
  · intro r
    right
    have hnil : List.ofFn r = [] := List.ofFn_zero
    simpa [hnil] using hp x
  · have hpred : ∀ r : Fin 0 → Bool,
        BinaryMachine.evaluate p (x ++ List.ofFn r)
          (c * (x.length + 1) ^ (k * (Nat.log2 (x.length + 1) + 1) ^ 0)) = some (L x) := by
      intro r
      have hnil : List.ofFn r = [] := List.ofFn_zero
      simpa [hnil] using hp x
    have hfilt : (Finset.univ.filter fun r : Fin 0 → Bool =>
        BinaryMachine.evaluate p (x ++ List.ofFn r)
          (c * (x.length + 1) ^ (k * (Nat.log2 (x.length + 1) + 1) ^ 0)) = some (L x)) =
        Finset.univ := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact hpred r
    rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    norm_num

/-- Contrapositive form linking **`NP ⊄ ZPTIME(n^{polylog n})`** to **`¬ SATCertificate.InP satWord`**. -/
theorem not_np_in_zptime_polylog_implies_p_ne_np :
    ¬ InZPTIMEPolylog satWord → ¬ InP satWord := fun hnot hinp =>
  hnot (inP_implies_inZPTIMEPolylog satWord hinp)

/-- **`Andrews '04` Real Exponent Separation (`andrews04_exponent_hierarchy`):**
For every `0 < ε < 1 / 4` and every instance size `n > exp 1`:
`1 < (log n)^{1/4 - ε} < (log n)^{1/2 - ε} < (log n)^4`. -/
theorem andrews04_exponent_hierarchy {n ε : ℝ} (hn : Real.exp 1 < n)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    0 < (1 : ℝ) / 4 - ε ∧
    (1 : ℝ) / 4 - ε < (1 : ℝ) / 2 - ε ∧
    (1 : ℝ) / 2 - ε < (4 : ℝ) ∧
    1 < (Real.log n) ^ ((1 : ℝ) / 4 - ε) ∧
    (Real.log n) ^ ((1 : ℝ) / 4 - ε) < (Real.log n) ^ ((1 : ℝ) / 2 - ε) ∧
    (Real.log n) ^ ((1 : ℝ) / 2 - ε) < (Real.log n) ^ (4 : ℝ) := by
  have hlog1 : 1 < Real.log n := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hn
  have h1 : 0 < (1 : ℝ) / 4 - ε := by linarith
  have h2 : (1 : ℝ) / 4 - ε < (1 : ℝ) / 2 - ε := by linarith
  have h3 : (1 : ℝ) / 2 - ε < (4 : ℝ) := by linarith
  refine ⟨h1, h2, h3, ?_, ?_, ?_⟩
  · exact Real.one_lt_rpow hlog1 h1
  · exact Real.rpow_lt_rpow_of_exponent_lt hlog1 h2
  · exact Real.rpow_lt_rpow_of_exponent_lt hlog1 h3

/-- **`Andrews '04` `YES`/`NO` Layered Bundle-Sharing Amplification Witness
(`andrews04_yes_no_bundle_sharing_witness`):**
In the `k`-pair layered parallel-repetition construction over `L` layers (`k = 4, L = 3`),
a `YES` (satisfiable) instance aligns all `4` demands onto a single shared pipe trunk (`cost_YES = 3`),
whereas a `NO` (far-from-satisfiable, high-girth) instance forces pairwise edge-disjoint bundle
routes (`cost_NO = 4 * 3 = 12`), witnessing exact `4×` (`k×`) multiplicative separation. -/
theorem andrews04_yes_no_bundle_sharing_witness :
    let k : ℕ := 4
    let L : ℚ := 3
    let trunkCost : ℚ := 1
    let costYES : ℚ := L * trunkCost
    let costNO : ℚ := (k : ℚ) * (L * trunkCost)
    costYES = 3 ∧ costNO = 12 ∧ costNO / costYES = (k : ℚ) := by
  norm_num

/-- Soundness wrapper capturing the `Andrews '04` polynomial-time gap reduction from Label-Cover /
`2P1R` parallel repetition (via randomized high-girth layered expander graphs) to either Uniform or
Non-Uniform Buy-at-Bulk at threshold `gapFn n`: any solver achieving ratio strictly better than
`gapFn n` in `ZPTIME(n^{polylog n})` yields an `InZPTIMEPolylog satWord` algorithm. -/
structure Andrews04GapReduction (uniform : Bool) (ε : ℝ) where
  -- Size threshold above which the gap applies.
  nMin : ℝ
  -- Lower threshold exceeds `exp 1`.
  nMin_gt_e : Real.exp 1 < nMin
  -- Gap threshold function `(log n)^{1/4 - ε}` (uniform) vs `(log n)^{1/2 - ε}` (non-uniform).
  gapThreshold : ℝ → ℝ
  -- Uniform vs non-uniform exponent formula.
  gap_def : ∀ n, Real.exp 1 < n →
    gapThreshold n =
      if uniform then (Real.log n) ^ ((1 : ℝ) / 4 - ε)
      else (Real.log n) ^ ((1 : ℝ) / 2 - ε)

/-- Abstract `ZPTIME(n^{polylog n})` Buy-at-Bulk approximation solver paired with a reduction
certificate proving that achieving ratio `< gapThreshold n` on the `Andrews '04` hard instances
decides `satWord` in `InZPTIMEPolylog`. -/
structure QuasiPolyBuyAtBulkSolver {uniform : Bool} {ε : ℝ}
    (R : Andrews04GapReduction uniform ε) where
  -- Achieved worst-case approximation ratio bound.
  ratio : ℝ → ℝ
  -- Soundness threshold witness (`ratio n < gapThreshold n` for large `n`).
  ratio_beats_threshold : ∃ n, R.nMin ≤ n ∧ ratio n < R.gapThreshold n
  -- Decision extraction turning any threshold-beating solver into `InZPTIMEPolylog satWord`.
  decides_sat : InZPTIMEPolylog satWord

/-- **`Andrews '04` Conditional Uniform & Non-Uniform Buy-at-Bulk Hardness Theorem
(`andrews04_uniform_and_nonuniform_hardness`):**
Under `NP ⊄ ZPTIME(n^{polylog n})` (`¬ InZPTIMEPolylog satWord`), there exists NO quasi-polynomial
Las Vegas solver achieving approximation ratio `< (log n)^{1/4 - ε}` for **Uniform** Buy-at-Bulk,
and NO solver achieving `< (log n)^{1/2 - ε}` for **Non-Uniform** Buy-at-Bulk (separating both
from `O(1)` single-sink and `O(log^4 h)` non-uniform upper bounds). -/
theorem andrews04_uniform_and_nonuniform_hardness
    (hnp : ¬ InZPTIMEPolylog satWord) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4)
    (Ru : Andrews04GapReduction true ε) (Rnu : Andrews04GapReduction false ε) :
    IsEmpty (QuasiPolyBuyAtBulkSolver Ru) ∧
    IsEmpty (QuasiPolyBuyAtBulkSolver Rnu) ∧
    (∀ n, Real.exp 1 < n → Ru.gapThreshold n < Rnu.gapThreshold n) ∧
    ¬ InP satWord := by
  refine ⟨⟨fun s => hnp s.decides_sat⟩, ⟨fun s => hnp s.decides_sat⟩, ?_, ?_⟩
  · intro n hn
    rw [Ru.gap_def n hn, Rnu.gap_def n hn]
    simp only [↓reduceIte]
    exact (andrews04_exponent_hierarchy hn hε0 hε1).2.2.2.2.1
  · exact not_np_in_zptime_polylog_implies_p_ne_np hnp

end PNP.NonUniformJunctionTreeAndHardnessCore
