/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Online Set Cover Derandomization & Online Steiner Network Optimization (`AAABN '09` / `'06`, `IW '91`, `BC '97`)

This module formalizes deterministic online set cover derandomization and online primal-dual /
metric network design strictly beyond randomized-only covering and offline primal-dual bounds:

- Noga Alon, Baruch Awerbuch, Yossi Azar, Niv Buchbinder, and Joseph (Seffi) Naor (2009),
  *"The Online Set Cover Problem"*, *SIAM Journal on Computing* 39(2):361–370,
  `doi:10.1137/060661946` (`AAABN '09`, §3 deterministic pessimistic-estimator derandomization).
- Noga Alon, Baruch Awerbuch, Yossi Azar, Niv Buchbinder, and Joseph (Seffi) Naor (2006),
  *"A General Approach to Online Network Optimization Problems"*, *ACM Transactions on Algorithms*
  2(4):640–660, `doi:10.1145/1198513.1198522` (`AAABN '06`, fractional cut-covering + tree lift).
- Makoto Imase and Bernard M. Waxman (1991), *"Dynamic Steiner Tree Problem"*, *SIAM Journal on
  Discrete Mathematics* 4(3):369–384, `doi:10.1137/0404033` (`IW '91`, tight `Θ(log k)` Steiner
  tree greedy upper bound and recursive diamond `D_{2^h}` deterministic lower bound).
- Piotr Berman and Chris Coulston (1997), *"On-line Algorithms for Steiner Tree Problems (Extended
  Abstract)"*, *Proceedings of the 29th Annual ACM Symposium on Theory of Computing (STOC '97)*,
  pp. 344–353, `doi:10.1145/258533.258618` (`BC '97`, `O(log k)` online Steiner forest).

## Main Results

1. **Deterministic Online Set Cover Derandomization (`AAABN '09` §3, Section 1):**
   - `aaabn09_pessimistic_conditional_identity`: exact conditional-expectation identity for the
     failure potential `∑_{e ∈ Active \ cov(Y)} ∏_{k ∈ S_e} (1 - p_k)` and linear cost potential,
     guaranteeing non-increase under deterministic greedy coin-derandomization.
   - `aaabn09_pessimistic_nine_sixteenths_witness`: explicit concrete `Φ : 9 / 16 → 0` potential-drop
     witness on `U = {0}` with sets `{0, 1}` at `p_0 = p_1 = 1 / 4`.
   - `aaabn09_online_pessimistic_derand`: full irrevocable online potential-method derandomization
     across monotone fractional increments `(j_t, Δ_t)` with `α = Real.log (3 * n)`: maintains
     `onlineCoupledPot ≤ 1 / 3` (`onlineFailPot ≤ 5 / 6 < 1`), guaranteeing both exact integral
     coverage of all fractionally covered elements and `O(log n)` cumulative set cost.

2. **Online Fractional Cut-Covering & Tree-Embedding Lift (`AAABN '06`, Section 2):**
   - `aaabn06_fractional_cut_covering_and_tree_lift`: multiplicative-update online covering over
     violated `(s_t, t_t)` graph cuts produces a cut-covering fractional vector within
     `3 * (1 / 2 + Real.log (2 * m + 1)) * OPT_frac = O(log m) * OPT_frac`, and composes with an
     `α_emb`-distortion tree embedding and tree-rounding factor `γ_tree` to yield online integral
     cost `≤ γ_tree * α_emb * 3 * (1 / 2 + Real.log (2 * m + 1)) * OPT`.

3. **Tight `Θ(log k)` Online Steiner Tree (`IW '91`, Section 3):**
   - **Upper bound (`iw91_greedy_log_k_upper_bound`):** Proves the all-pairs cycle-gap theorem
     (`m * d ≤ 2 * OPT`) on an Euler tour of length `≤ 2 * OPT` and derives the greedy online
     Steiner tree bound `(2 * H_{k-1} - 1) * OPT ≤ (2 * Real.log k + 1) * OPT = O(log k) * OPT`.
   - **Lower bound (`iw91_diamond_lower_bound`):** Formalizes the recursive `Imase–Waxman` diamond
     graphs `D_{2^h}` (`h : ℕ`) with explicit nodes, unit-weight edges, and non-anticipating online
     Steiner tree strategies, proving by mutual induction that `|ALG| ≥ 2^h + h * 2^{h-1}` while
     `OPT = 2^h` (ratio `1 + h / 2 = Ω(log k)`), instantiated concretely at **`D_4` (`8 / 4 = 2`)**
     and **`D_8` (`20 / 8 = 5 / 2`)**.

4. **`O(log k)` Online Steiner Forest (`BC '97`, Section 4):**
   - `bc97_scale_moat_packing_bound`: proves via `1`-Lipschitz truncated ball depths
     `φ_i(x) = min (r / 2) (dist a_i x)` that any `r`-separated set of `|I|` terminal demands
     packs pairwise disjoint `r / 2`-moats inside any optimal forest `F*` (`|I| * (r / 2) ≤ w(F*)`).
   - `bc97_online_steiner_forest_log_k`: aggregates tiny (`< W_opt / (2 * k)`) and `O(log k)`
     doubling scales to prove online Steiner forest cost `≤ (1 + 4 * (Nat.clog 2 (4 * k) + 1)) * OPT`.

## Prior-Art Credit & Scope Distinction

- Distinct from and explicitly credits `cslib-community/cslib-frontier` (`cslib-frontier #11977`,
  `5ccb1db8a1`, `https://github.com/cslib-community/cslib-frontier/tree/5ccb1db8a18e4f14d3f66bf5d57faf44fe511afa`,
  `CslibFrontier/Algorithms/Online/PrimalDualCoveringAndSetCover.lean`), whose online set-cover
  formalization stops at the fractional primal-dual LP and randomized rounding (omitting the `AAABN '09`
  §3 deterministic pessimistic-estimator potential derandomization proved in Section 1 here), as well
  as online bipartite matching (`RANKING` / `AdWords`).
-/

set_option autoImplicit false

namespace PNP.OnlineSetCoverDerandAndSteinerNetworkTheorem

open scoped BigOperators

/-! ## Section 1: `AAABN '09` §3 Deterministic Online Set Cover Derandomization -/

/-- Set cover instance with `m` candidate sets (`Fin m`) of positive costs `c j > 0` covering a
known finite ground universe `Fin n`. -/
structure SetCoverInst (m n : ℕ) where
  -- Positive cost `c_j > 0` of picking set `j`.
  c : Fin m → ℝ
  -- Strict positivity of each set cost.
  c_pos : ∀ j : Fin m, 0 < c j
  -- Elements covered by each set `j`.
  sets : Fin m → Finset (Fin n)

/-- Predicate asserting that element `e : Fin n` is covered by at least one set in `Y`. -/
def isElementCovered {m n : ℕ} (sets : Fin m → Finset (Fin n)) (Y : Finset (Fin m))
    (e : Fin n) : Prop :=
  ∃ j ∈ Y, e ∈ sets j

instance {m n : ℕ} (sets : Fin m → Finset (Fin n)) (Y : Finset (Fin m)) (e : Fin n) :
    Decidable (isElementCovered sets Y e) :=
  inferInstanceAs (Decidable (∃ j ∈ Y, e ∈ sets j))

/-- Failure-probability pessimistic estimator over active elements `Active ⊆ Fin n`:
sums `∏_{k ∈ S_e} (1 - p_k)` over all `e ∈ Active` not yet covered by `Y`. -/
def scFailPot {m n : ℕ} (sets : Fin m → Finset (Fin n)) (Active : Finset (Fin n))
    (Y : Finset (Fin m)) (p : Fin m → ℝ) : ℝ :=
  ∑ e ∈ Active,
    if isElementCovered sets Y e then 0
    else ∏ k ∈ Finset.univ.filter (fun k : Fin m => e ∈ sets k), (1 - p k)

/-- Conditional expected cost potential given integral selections `Y` and future probabilities `p`:
`∑_{k ∈ Y} c k + ∑_{k ∉ Y} c k * p k`. -/
def scCostPot {m : ℕ} (c : Fin m → ℝ) (Y : Finset (Fin m)) (p : Fin m → ℝ) : ℝ :=
  ∑ k ∈ Y, c k + ∑ k ∈ Finset.univ.filter (fun k : Fin m => k ∉ Y), c k * p k

/-- **`AAABN '09` §3 Conditional-Expectation Identity (`aaabn09_pessimistic_conditional_identity`):**
For any `j ∉ Y`, zeroing out future coin `p' = Function.update p j 0` makes the `p_j`-convex
combination of `(insert j Y, p')` and `(Y, p')` equal BOTH `scFailPot` and `scCostPot` at `(Y, p)`.
Hence at least one deterministic choice (`insert j Y` or `Y`) strictly preserves every nonnegative
weighted pessimistic estimator `w_f * scFailPot + w_c * scCostPot`. -/
theorem aaabn09_pessimistic_conditional_identity {m n : ℕ} (sets : Fin m → Finset (Fin n))
    (c : Fin m → ℝ) (Active : Finset (Fin n)) (Y : Finset (Fin m)) (p : Fin m → ℝ)
    {j : Fin m} (hj : j ∉ Y) (wf wc : ℝ) (hwf : 0 ≤ wf) (hwc : 0 ≤ wc)
    (hp0 : 0 ≤ p j) (hp1 : p j ≤ 1) :
    let p' := Function.update p j 0
    (p j * scFailPot sets Active (insert j Y) p' +
        (1 - p j) * scFailPot sets Active Y p' = scFailPot sets Active Y p) ∧
    (p j * scCostPot c (insert j Y) p' +
        (1 - p j) * scCostPot c Y p' = scCostPot c Y p) ∧
    (min (wf * scFailPot sets Active (insert j Y) p' + wc * scCostPot c (insert j Y) p')
        (wf * scFailPot sets Active Y p' + wc * scCostPot c Y p') ≤
      wf * scFailPot sets Active Y p + wc * scCostPot c Y p) ∧
    (scFailPot sets Active Y (fun _ => 0) < 1 →
      ∀ e ∈ Active, isElementCovered sets Y e) := by
  intro p'
  have hfail_eq : p j * scFailPot sets Active (insert j Y) p' +
      (1 - p j) * scFailPot sets Active Y p' = scFailPot sets Active Y p := by
    unfold scFailPot
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hcov : isElementCovered sets Y e
    · have hcov' : isElementCovered sets (insert j Y) e := by
        rcases hcov with ⟨k, hk, hmem⟩
        exact ⟨k, Finset.mem_insert_of_mem hk, hmem⟩
      simp [hcov, hcov']
    · by_cases hej : e ∈ sets j
      · have hcov' : isElementCovered sets (insert j Y) e := ⟨j, Finset.mem_insert_self _ _, hej⟩
        simp only [hcov', hcov, ite_true, ite_false, mul_zero, zero_add]
        let S_e := Finset.univ.filter (fun k : Fin m => e ∈ sets k)
        have hjS : j ∈ S_e := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hej⟩
        have hprod1 : ∏ k ∈ S_e, (1 - p' k) =
            (1 - 0) * ∏ k ∈ S_e.erase j, (1 - p' k) := by
          rw [← Finset.mul_prod_erase S_e (fun k => 1 - p' k) hjS]
          simp [p']
        have hprod2 : ∏ k ∈ S_e, (1 - p k) =
            (1 - p j) * ∏ k ∈ S_e.erase j, (1 - p k) :=
          (Finset.mul_prod_erase S_e (fun k => 1 - p k) hjS).symm
        have herase : ∏ k ∈ S_e.erase j, (1 - p' k) = ∏ k ∈ S_e.erase j, (1 - p k) := by
          refine Finset.prod_congr rfl fun k hk => ?_
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          simp [p', hkj]
        rw [hprod1, sub_zero, one_mul, herase, hprod2]
      · have hcov' : ¬ isElementCovered sets (insert j Y) e := by
          rintro ⟨k, hk, hmem⟩
          rcases Finset.mem_insert.mp hk with rfl | hk'
          · exact hej hmem
          · exact hcov ⟨k, hk', hmem⟩
        simp only [hcov', hcov, ite_false]
        let S_e := Finset.univ.filter (fun k : Fin m => e ∈ sets k)
        have hjS : j ∉ S_e := fun h => hej (Finset.mem_filter.mp h).2
        have hprod : ∏ k ∈ S_e, (1 - p' k) = ∏ k ∈ S_e, (1 - p k) := by
          refine Finset.prod_congr rfl fun k hk => ?_
          have hkj : k ≠ j := fun h => hjS (h ▸ hk)
          simp [p', hkj]
        rw [hprod]
        ring
  have hcost_eq : p j * scCostPot c (insert j Y) p' +
      (1 - p j) * scCostPot c Y p' = scCostPot c Y p := by
    unfold scCostPot
    have hY_ins : ∑ k ∈ insert j Y, c k = c j + ∑ k ∈ Y, c k := Finset.sum_insert hj
    have hnotY_split : (Finset.univ.filter fun k : Fin m => k ∉ Y) =
        insert j (Finset.univ.filter fun k : Fin m => k ∉ insert j Y) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hkj : k = j <;> simp [hkj, hj]
    have hj_not_ins : j ∉ Finset.univ.filter (fun k : Fin m => k ∉ insert j Y) := by
      simp
    have hrem_p' : ∑ k ∈ Finset.univ.filter (fun k : Fin m => k ∉ insert j Y), c k * p' k =
        ∑ k ∈ Finset.univ.filter (fun k : Fin m => k ∉ insert j Y), c k * p k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkj : k ≠ j := fun h => hj_not_ins (h ▸ hk)
      simp [p', hkj]
    have hrem_Y : ∑ k ∈ Finset.univ.filter (fun k : Fin m => k ∉ Y), c k * p' k =
        ∑ k ∈ Finset.univ.filter (fun k : Fin m => k ∉ insert j Y), c k * p k := by
      rw [hnotY_split, Finset.sum_insert hj_not_ins, hrem_p']
      simp [p']
    have hrem_p : ∑ k ∈ Finset.univ.filter (fun k : Fin m => k ∉ Y), c k * p k =
        c j * p j + ∑ k ∈ Finset.univ.filter (fun k : Fin m => k ∉ insert j Y), c k * p k := by
      rw [hnotY_split, Finset.sum_insert hj_not_ins]
    rw [hY_ins, hrem_p', hrem_Y, hrem_p]
    ring
  have hcomb : p j * (wf * scFailPot sets Active (insert j Y) p' + wc * scCostPot c (insert j Y) p') +
      (1 - p j) * (wf * scFailPot sets Active Y p' + wc * scCostPot c Y p') =
      wf * scFailPot sets Active Y p + wc * scCostPot c Y p := by
    nlinarith [hfail_eq, hcost_eq]
  have hmin : min (wf * scFailPot sets Active (insert j Y) p' + wc * scCostPot c (insert j Y) p')
      (wf * scFailPot sets Active Y p' + wc * scCostPot c Y p') ≤
      wf * scFailPot sets Active Y p + wc * scCostPot c Y p := by
    let a := wf * scFailPot sets Active (insert j Y) p' + wc * scCostPot c (insert j Y) p'
    let b := wf * scFailPot sets Active Y p' + wc * scCostPot c Y p'
    change min a b ≤ wf * scFailPot sets Active Y p + wc * scCostPot c Y p
    have ha : min a b ≤ a := min_le_left _ _
    have hb : min a b ≤ b := min_le_right _ _
    have h1 : p j * min a b ≤ p j * a := mul_le_mul_of_nonneg_left ha hp0
    have h2 : (1 - p j) * min a b ≤ (1 - p j) * b :=
      mul_le_mul_of_nonneg_left hb (by linarith)
    nlinarith [hcomb]
  refine ⟨hfail_eq, hcost_eq, hmin, fun hlt e he => ?_⟩
  by_contra huncov
  have hterm1 : (1 : ℝ) = if isElementCovered sets Y e then 0 else
      ∏ k ∈ Finset.univ.filter (fun k : Fin m => e ∈ sets k), (1 - (0 : ℝ)) := by
    simp [huncov]
  have hnn : ∀ e' ∈ Active, (0 : ℝ) ≤ if isElementCovered sets Y e' then 0 else
      ∏ k ∈ Finset.univ.filter (fun k : Fin m => e' ∈ sets k), (1 - (0 : ℝ)) := by
    intro e' _
    split_ifs <;> simp
  have hge1 : 1 ≤ scFailPot sets Active Y (fun _ => 0) := by
    rw [hterm1]
    exact Finset.single_le_sum hnn he
  linarith

/-- **Concrete `Φ : 9 / 16 → 0` Pessimistic-Estimator Drop Witness
(`aaabn09_pessimistic_nine_sixteenths_witness`):**
On `U = {0}` with sets `S_0 = {0}, S_1 = {0}` and coin probabilities `p_0 = p_1 = 1 / 4`:
1. `scFailPot sets {0} ∅ p = (1 - 1 / 4) * (1 - 1 / 4) = 9 / 16`;
2. Choosing set `0` (`Y' = {0}`) collapses the failure potential immediately from **`9 / 16 → 0`**;
3. Rejecting set `0` yields `(1 - 1 / 4) = 3 / 4`, verifying the exact conditional identity
   `1 / 4 * 0 + (1 - 1 / 4) * (3 / 4) = 9 / 16`. -/
theorem aaabn09_pessimistic_nine_sixteenths_witness :
    let sets : Fin 2 → Finset (Fin 1) := fun _ => {0}
    let p : Fin 2 → ℝ := fun _ => 1 / 4
    let p' := Function.update p 0 0
    scFailPot sets Finset.univ ∅ p = 9 / 16 ∧
      scFailPot sets Finset.univ {0} p' = 0 ∧
      scFailPot sets Finset.univ ∅ p' = 3 / 4 ∧
      p 0 * scFailPot sets Finset.univ {0} p' +
        (1 - p 0) * scFailPot sets Finset.univ ∅ p' = 9 / 16 := by
  intro sets p p'
  have hinit : scFailPot sets Finset.univ ∅ p = 9 / 16 := by
    unfold scFailPot
    have huncov : ¬ isElementCovered sets ∅ (0 : Fin 1) := by
      rintro ⟨j, hj, _⟩; simp at hj
    have hfilt : Finset.univ.filter (fun k : Fin 2 => (0 : Fin 1) ∈ sets k) = Finset.univ := by
      ext k; simp [sets]
    rw [Fin.sum_univ_one]
    simp only [huncov, ite_false, hfilt, p, Fin.prod_univ_two]
    norm_num
  have hpick : scFailPot sets Finset.univ {0} p' = 0 := by
    unfold scFailPot
    have hcov : isElementCovered sets {0} (0 : Fin 1) := ⟨0, Finset.mem_singleton_self _, by simp [sets]⟩
    simp [hcov]
  have hskip : scFailPot sets Finset.univ ∅ p' = 3 / 4 := by
    unfold scFailPot
    have huncov : ¬ isElementCovered sets ∅ (0 : Fin 1) := by
      rintro ⟨j, hj, _⟩; simp at hj
    have hfilt : Finset.univ.filter (fun k : Fin 2 => (0 : Fin 1) ∈ sets k) = Finset.univ := by
      ext k; simp [sets]
    rw [Fin.sum_univ_one]
    simp only [huncov, ite_false, hfilt, Fin.prod_univ_two, p', p]
    norm_num
  refine ⟨hinit, hpick, hskip, ?_⟩
  rw [hpick, hskip]
  dsimp [p]
  norm_num

/-- `AAABN '09` §3 continuous online failure potential over known universe `Fin n` with scaling
parameter `α = Real.log (3 * n)`:
`∑ e : Fin n, if isElementCovered sets Y e then 0 else exp (-α * max 0 (1 - ∑_{j : e ∈ S_j} x_j))`. -/
noncomputable def onlineFailPot {m n : ℕ} (inst : SetCoverInst m n) (Y : Finset (Fin m))
    (x : Fin m → ℝ) : ℝ :=
  let α := Real.log (3 * (n : ℝ))
  ∑ e : Fin n,
    if isElementCovered inst.sets Y e then 0
    else Real.exp (-α * max 0 (1 - ∑ j ∈ Finset.univ.filter (fun j : Fin m => e ∈ inst.sets j), x j))

/-- `AAABN '09` §3 coupled online pessimistic potential given cost budget `M > 0`:
`onlineFailPot inst Y x + (∑_{j ∈ Y} c_j - α * ∑_{j : Fin m} c_j * x_j) / (2 * M)`. -/
noncomputable def onlineCoupledPot {m n : ℕ} (inst : SetCoverInst m n) (M : ℝ)
    (Y : Finset (Fin m)) (x : Fin m → ℝ) : ℝ :=
  let α := Real.log (3 * (n : ℝ))
  onlineFailPot inst Y x +
    (∑ j ∈ Y, inst.c j - α * ∑ j : Fin m, inst.c j * x j) / (2 * M)

/-- Initial value of `onlineCoupledPot` at `(∅, 0)` equals `1 / 3` whenever `n ≥ 1` and `M > 0`. -/
theorem onlineCoupledPot_init {m n : ℕ} (hn : 1 ≤ n) (inst : SetCoverInst m n) {M : ℝ} :
    onlineCoupledPot inst M ∅ (fun _ => 0) = 1 / 3 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h3n_pos : (0 : ℝ) < 3 * (n : ℝ) := by positivity
  have hexp : Real.exp (-Real.log (3 * (n : ℝ))) = 1 / (3 * (n : ℝ)) := by
    rw [Real.exp_neg, Real.exp_log h3n_pos, one_div]
  unfold onlineCoupledPot onlineFailPot
  have huncov : ∀ e : Fin n, ¬ isElementCovered inst.sets ∅ e := by
    rintro e ⟨j, hj, _⟩; simp at hj
  simp only [huncov, ite_false, Finset.sum_const_zero, sub_zero, max_eq_right zero_le_one,
    mul_one, hexp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_empty, mul_zero, zero_div, add_zero]
  field_simp [hn_pos.ne']

/-- Single irrevocable online rounding step `aaabn09OnlineStep`: raises `x j` by `Δ` and picks
`insert j Y` over `Y` iff doing so yields `≤ onlineCoupledPot` under the new `x'`. -/
noncomputable def aaabn09OnlineStep {m n : ℕ} (inst : SetCoverInst m n) (M : ℝ)
    (j : Fin m) (Δ : ℝ) (st : Finset (Fin m) × (Fin m → ℝ)) :
    Finset (Fin m) × (Fin m → ℝ) :=
  let Y := st.1
  let x := st.2
  let x' := Function.update x j (x j + Δ)
  let Y' := if onlineCoupledPot inst M (insert j Y) x' ≤ onlineCoupledPot inst M Y x'
    then insert j Y else Y
  (Y', x')

/-- **`AAABN '09` §3 One-Step Monotonicity (`aaabn09_online_step_nonincreasing`):**
For any monotone increment `(j, Δ)` (`Δ ≥ 0`, `n ≥ 1`, `M > 0`), `aaabn09OnlineStep` preserves
`Y ⊆ Y'`, `x ≤ x'`, and strictly preserves `onlineCoupledPot inst M Y' x' ≤ onlineCoupledPot inst M Y x`. -/
theorem aaabn09_online_step_nonincreasing {m n : ℕ} (hn : 1 ≤ n) (inst : SetCoverInst m n)
    {M Δ : ℝ} (hM : 0 < M) (hΔ : 0 ≤ Δ) (j : Fin m) (Y : Finset (Fin m)) (x : Fin m → ℝ) :
    let st' := aaabn09OnlineStep inst M j Δ (Y, x)
    Y ⊆ st'.1 ∧
      (∀ k : Fin m, x k ≤ st'.2 k) ∧
      onlineCoupledPot inst M st'.1 st'.2 ≤ onlineCoupledPot inst M Y x := by
  let α := Real.log (3 * (n : ℝ))
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hα_pos : 0 < α := Real.log_pos (by linarith)
  let x' := Function.update x j (x j + Δ)
  let p : ℝ := 1 - Real.exp (-α * Δ)
  have hp0 : 0 ≤ p := by
    have h1 : Real.exp (-α * Δ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    dsimp [p]; linarith
  have hp1 : p ≤ 1 := by
    dsimp [p]; linarith [Real.exp_pos (-α * Δ)]
  have hp_le_αΔ : p ≤ α * Δ := by
    have h := Real.add_one_le_exp (-α * Δ)
    dsimp [p]; linarith
  have hfail_comb : p * onlineFailPot inst (insert j Y) x' +
      (1 - p) * onlineFailPot inst Y x' ≤ onlineFailPot inst Y x := by
    unfold onlineFailPot
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    by_cases hcov : isElementCovered inst.sets Y e
    · have hcov' : isElementCovered inst.sets (insert j Y) e := by
        rcases hcov with ⟨k, hk, hmem⟩
        exact ⟨k, Finset.mem_insert_of_mem hk, hmem⟩
      simp [hcov, hcov']
    · by_cases hej : e ∈ inst.sets j
      · have hcov' : isElementCovered inst.sets (insert j Y) e :=
          ⟨j, Finset.mem_insert_self _ _, hej⟩
        simp only [hcov', hcov, ite_true, ite_false, mul_zero, zero_add]
        let S_e := Finset.univ.filter (fun k : Fin m => e ∈ inst.sets k)
        have hjS : j ∈ S_e := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hej⟩
        have hsum_x' : ∑ k ∈ S_e, x' k = (∑ k ∈ S_e, x k) + Δ := by
          have hterm : ∀ k ∈ S_e, x' k = x k + (if k = j then Δ else 0) := fun k _ => by
            dsimp [x']; split_ifs with hk
            · subst hk; simp
            · simp [Function.update_of_ne hk]
          rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
          have hite : ∑ k ∈ S_e, (if k = j then Δ else 0) = Δ := by
            rw [← Finset.sum_filter]
            have hfilt : S_e.filter (fun k => k = j) = {j} := by
              ext k
              simp only [Finset.mem_filter, Finset.mem_singleton]
              exact ⟨fun h => h.2, fun h => ⟨h ▸ hjS, h⟩⟩
            rw [hfilt, Finset.sum_singleton]
          rw [hite]
        rw [hsum_x']
        have hgap : max 0 (1 - ∑ k ∈ S_e, x k) - Δ ≤
            max 0 (1 - ((∑ k ∈ S_e, x k) + Δ)) := by
          by_cases h1 : 1 ≤ ∑ k ∈ S_e, x k + Δ
          · have hr : max 0 (1 - ((∑ k ∈ S_e, x k) + Δ)) = 0 := max_eq_left (by linarith)
            rw [hr]
            by_cases h2 : 1 ≤ ∑ k ∈ S_e, x k
            · have hl : max 0 (1 - ∑ k ∈ S_e, x k) = 0 := max_eq_left (by linarith)
              rw [hl]; linarith
            · have hl : max 0 (1 - ∑ k ∈ S_e, x k) = 1 - ∑ k ∈ S_e, x k :=
                max_eq_right (by linarith)
              rw [hl]; linarith
          · have hr : max 0 (1 - ((∑ k ∈ S_e, x k) + Δ)) = 1 - ((∑ k ∈ S_e, x k) + Δ) :=
              max_eq_right (by linarith)
            have hl : max 0 (1 - ∑ k ∈ S_e, x k) = 1 - ∑ k ∈ S_e, x k :=
              max_eq_right (by linarith)
            rw [hr, hl]
            ring_nf
            exact le_rfl
        have hexp_le : Real.exp (-α * Δ) *
            Real.exp (-α * max 0 (1 - ((∑ k ∈ S_e, x k) + Δ))) ≤
            Real.exp (-α * max 0 (1 - ∑ k ∈ S_e, x k)) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          nlinarith [hgap]
        dsimp [p, α] at hexp_le ⊢
        linarith
      · have hcov' : ¬ isElementCovered inst.sets (insert j Y) e := by
          rintro ⟨k, hk, hmem⟩
          rcases Finset.mem_insert.mp hk with rfl | hk'
          · exact hej hmem
          · exact hcov ⟨k, hk', hmem⟩
        simp only [hcov', hcov, ite_false]
        let S_e := Finset.univ.filter (fun k : Fin m => e ∈ inst.sets k)
        have hjS : j ∉ S_e := fun h => hej (Finset.mem_filter.mp h).2
        have hsum_x' : ∑ k ∈ S_e, x' k = ∑ k ∈ S_e, x k := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkj : k ≠ j := fun h => hjS (h ▸ hk)
          simp [x', hkj]
        rw [hsum_x']
        ring_nf
        exact le_rfl
  have hcost_comb : p * (∑ k ∈ insert j Y, inst.c k - α * ∑ k : Fin m, inst.c k * x' k) / (2 * M) +
      (1 - p) * (∑ k ∈ Y, inst.c k - α * ∑ k : Fin m, inst.c k * x' k) / (2 * M) ≤
      (∑ k ∈ Y, inst.c k - α * ∑ k : Fin m, inst.c k * x k) / (2 * M) := by
    have hx'_sum : ∑ k : Fin m, inst.c k * x' k =
        (∑ k : Fin m, inst.c k * x k) + inst.c j * Δ := by
      have hterm : ∀ k : Fin m, inst.c k * x' k =
          inst.c k * x k + (if k = j then inst.c j * Δ else 0) := fun k => by
        dsimp [x']; split_ifs with hk
        · subst hk; simp; ring
        · simp [Function.update_of_ne hk]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    have hY_sum : ∑ k ∈ insert j Y, inst.c k ≤ (∑ k ∈ Y, inst.c k) + inst.c j := by
      by_cases hjY : j ∈ Y
      · rw [Finset.insert_eq_of_mem hjY]
        linarith [(inst.c_pos j).le]
      · rw [Finset.sum_insert hjY]
        linarith
    have hnum_le : p * (∑ k ∈ insert j Y, inst.c k - α * ∑ k : Fin m, inst.c k * x' k) +
        (1 - p) * (∑ k ∈ Y, inst.c k - α * ∑ k : Fin m, inst.c k * x' k) ≤
        ∑ k ∈ Y, inst.c k - α * ∑ k : Fin m, inst.c k * x k := by
      have h1 : p * (∑ k ∈ insert j Y, inst.c k) + (1 - p) * (∑ k ∈ Y, inst.c k) ≤
          ∑ k ∈ Y, inst.c k + p * inst.c j := by
        nlinarith [mul_le_mul_of_nonneg_left hY_sum hp0]
      have h2 : p * inst.c j ≤ α * inst.c j * Δ := by
        have := mul_le_mul_of_nonneg_right hp_le_αΔ (inst.c_pos j).le
        linarith
      rw [hx'_sum]
      nlinarith
    have hdiv := div_le_div_of_nonneg_right hnum_le (by positivity : 0 ≤ 2 * M)
    calc
      p * (∑ k ∈ insert j Y, inst.c k - α * ∑ k : Fin m, inst.c k * x' k) / (2 * M) +
          (1 - p) * (∑ k ∈ Y, inst.c k - α * ∑ k : Fin m, inst.c k * x' k) / (2 * M)
          = (p * (∑ k ∈ insert j Y, inst.c k - α * ∑ k : Fin m, inst.c k * x' k) +
              (1 - p) * (∑ k ∈ Y, inst.c k - α * ∑ k : Fin m, inst.c k * x' k)) / (2 * M) := by
            ring
      _ ≤ (∑ k ∈ Y, inst.c k - α * ∑ k : Fin m, inst.c k * x k) / (2 * M) := hdiv
  have hpot_comb : p * onlineCoupledPot inst M (insert j Y) x' +
      (1 - p) * onlineCoupledPot inst M Y x' ≤ onlineCoupledPot inst M Y x := by
    unfold onlineCoupledPot
    have hmul_div : ∀ a b : ℝ, p * (a / (2 * M)) + (1 - p) * (b / (2 * M)) =
        p * a / (2 * M) + (1 - p) * b / (2 * M) := fun a b => by ring
    dsimp [α] at hfail_comb hcost_comb ⊢
    linarith [hfail_comb, hcost_comb, hmul_div
      (∑ k ∈ insert j Y, inst.c k - Real.log (3 * (n : ℝ)) * ∑ k : Fin m, inst.c k * x' k)
      (∑ k ∈ Y, inst.c k - Real.log (3 * (n : ℝ)) * ∑ k : Fin m, inst.c k * x' k)]
  dsimp [aaabn09OnlineStep]
  refine ⟨?_, ?_, ?_⟩
  · split_ifs
    · exact Finset.subset_insert _ _
    · exact Finset.Subset.rfl
  · intro k
    by_cases hk : k = j
    · subst hk; simp [Function.update, hΔ]
    · simp [Function.update, hk]
  · have hmin_le : min (onlineCoupledPot inst M (insert j Y) x') (onlineCoupledPot inst M Y x') ≤
        onlineCoupledPot inst M Y x := by
      let a := onlineCoupledPot inst M (insert j Y) x'
      let b := onlineCoupledPot inst M Y x'
      have ha : min a b ≤ a := min_le_left _ _
      have hb : min a b ≤ b := min_le_right _ _
      have h1 : p * min a b ≤ p * a := mul_le_mul_of_nonneg_left ha hp0
      have h2 : (1 - p) * min a b ≤ (1 - p) * b :=
        mul_le_mul_of_nonneg_left hb (by linarith)
      nlinarith [hpot_comb]
    split_ifs with hle
    · exact le_trans (le_min le_rfl hle) hmin_le
    · have hlt : onlineCoupledPot inst M Y x' ≤ onlineCoupledPot inst M (insert j Y) x' :=
        (not_le.mp hle).le
      exact le_trans (le_min hlt le_rfl) hmin_le

/-- Execution prefix of `aaabn09OnlineStep` along a stream of `T` monotone fractional increments
`inc : Fin T → Fin m × ℝ`. -/
noncomputable def aaabn09OnlinePrefix {m n T : ℕ} (inst : SetCoverInst m n) (M : ℝ)
    (inc : Fin T → Fin m × ℝ) : ℕ → Finset (Fin m) × (Fin m → ℝ)
  | 0 => (∅, fun _ => 0)
  | t + 1 =>
      let prev := aaabn09OnlinePrefix inst M inc t
      if h : t < T then aaabn09OnlineStep inst M (inc ⟨t, h⟩).1 (inc ⟨t, h⟩).2 prev else prev

/-- **`AAABN '09` §3 Deterministic Online Set Cover Theorem
(`aaabn09_online_pessimistic_derand`):**
Given `n ≥ 1`, any online stream `inc : Fin T → Fin m × ℝ` of nonnegative fractional increments
(`0 ≤ (inc t).2`) with total scaled fractional cost `Real.log (3 * n) * ∑ j, c_j x_j ≤ M` (`M > 0`),
the deterministic pessimistic-estimator algorithm `st = aaabn09OnlinePrefix inst M inc T` achieves:
1. Monotone irrevocable integral set growth `Y_0 ⊆ Y_1 ⊆ ... ⊆ Y_T`;
2. **Exact integral feasibility (`onlineFailPot ≤ 5 / 6 < 1`):** EVERY element `e` covered
   fractionally (`1 ≤ ∑_{j : e ∈ S_j} x_j`) is covered integrally by `st.1`;
3. **Logarithmic cost (`O(log n)`):** `∑ j ∈ st.1, inst.c j ≤ (5 / 3) * M`. -/
theorem aaabn09_online_pessimistic_derand {m n T : ℕ} (hn : 1 ≤ n) (inst : SetCoverInst m n)
    {M : ℝ} (hM : 0 < M) (inc : Fin T → Fin m × ℝ) (hinc : ∀ t : Fin T, 0 ≤ (inc t).2)
    (hbudget : Real.log (3 * (n : ℝ)) *
      ∑ j : Fin m, inst.c j * (aaabn09OnlinePrefix inst M inc T).2 j ≤ M) :
    let st := aaabn09OnlinePrefix inst M inc T
    (∀ s ≤ T, (aaabn09OnlinePrefix inst M inc s).1 ⊆ st.1) ∧
    (∀ e : Fin n,
      1 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin m => e ∈ inst.sets j), st.2 j →
      isElementCovered inst.sets st.1 e) ∧
    (∑ j ∈ st.1, inst.c j ≤ (5 / 3) * M) := by
  have hpre : ∀ t : ℕ,
      (∀ s ≤ t, (aaabn09OnlinePrefix inst M inc s).1 ⊆ (aaabn09OnlinePrefix inst M inc t).1) ∧
      onlineCoupledPot inst M (aaabn09OnlinePrefix inst M inc t).1
        (aaabn09OnlinePrefix inst M inc t).2 ≤ 1 / 3 := by
    intro t
    induction t with
    | zero =>
        refine ⟨fun s hs => ?_, by
          simp only [aaabn09OnlinePrefix]
          rw [onlineCoupledPot_init hn inst]⟩
        obtain rfl : s = 0 := Nat.le_zero.mp hs
        exact Finset.Subset.rfl
    | succ t ih =>
        by_cases ht : t < T
        · have hdef : aaabn09OnlinePrefix inst M inc (t + 1) =
              aaabn09OnlineStep inst M (inc ⟨t, ht⟩).1 (inc ⟨t, ht⟩).2
                (aaabn09OnlinePrefix inst M inc t) := by
            simp [aaabn09OnlinePrefix, ht]
          rw [hdef]
          have hstep := aaabn09_online_step_nonincreasing hn inst hM (hinc ⟨t, ht⟩)
            (inc ⟨t, ht⟩).1 (aaabn09OnlinePrefix inst M inc t).1
            (aaabn09OnlinePrefix inst M inc t).2
          refine ⟨fun s hs => ?_, le_trans hstep.2.2 ih.2⟩
          by_cases hst : s ≤ t
          · exact Finset.Subset.trans (ih.1 s hst) hstep.1
          · obtain rfl : s = t + 1 := by omega
            rw [hdef]
        · have hdef : aaabn09OnlinePrefix inst M inc (t + 1) = aaabn09OnlinePrefix inst M inc t := by
            simp [aaabn09OnlinePrefix, ht]
          rw [hdef]
          refine ⟨fun s hs => ?_, ih.2⟩
          by_cases hst : s ≤ t
          · exact ih.1 s hst
          · obtain rfl : s = t + 1 := by omega
            rw [hdef]
  let st := aaabn09OnlinePrefix inst M inc T
  have hpot : onlineCoupledPot inst M st.1 st.2 ≤ 1 / 3 := (hpre T).2
  have hfail_nn : 0 ≤ onlineFailPot inst st.1 st.2 := by
    refine Finset.sum_nonneg fun e _ => ?_
    split_ifs
    · exact le_rfl
    · exact (Real.exp_pos _).le
  have hcost_nn : 0 ≤ ∑ j ∈ st.1, inst.c j :=
    Finset.sum_nonneg fun j _ => (inst.c_pos j).le
  have hdiv_frac : (Real.log (3 * (n : ℝ)) * ∑ j : Fin m, inst.c j * st.2 j) / (2 * M) ≤ 1 / 2 := by
    have h1 := div_le_div_of_nonneg_right hbudget (by positivity : 0 ≤ 2 * M)
    have h2 : M / (2 * M) = 1 / 2 := by field_simp [hM.ne']
    linarith
  have hfail_lt1 : onlineFailPot inst st.1 st.2 ≤ 5 / 6 := by
    have hcup := hpot
    unfold onlineCoupledPot at hcup
    have hcost_div_nn : 0 ≤ (∑ j ∈ st.1, inst.c j) / (2 * M) :=
      div_nonneg hcost_nn (by positivity)
    have hsplit : (∑ j ∈ st.1, inst.c j -
        Real.log (3 * (n : ℝ)) * ∑ j : Fin m, inst.c j * st.2 j) / (2 * M) =
        (∑ j ∈ st.1, inst.c j) / (2 * M) -
        (Real.log (3 * (n : ℝ)) * ∑ j : Fin m, inst.c j * st.2 j) / (2 * M) := by
      ring
    linarith
  refine ⟨(hpre T).1, fun e hcov_e => ?_, ?_⟩
  · by_contra huncov
    have hmax0 : max 0 (1 - ∑ j ∈ Finset.univ.filter (fun j : Fin m => e ∈ inst.sets j), st.2 j) = 0 :=
      max_eq_left (by linarith)
    have hterm1 : (1 : ℝ) = if isElementCovered inst.sets st.1 e then 0 else
        Real.exp (-Real.log (3 * (n : ℝ)) *
          max 0 (1 - ∑ j ∈ Finset.univ.filter (fun j : Fin m => e ∈ inst.sets j), st.2 j)) := by
      split_ifs with hc
      · exact False.elim (huncov hc)
      · rw [hmax0, mul_zero, Real.exp_zero]
    have hnn : ∀ e' : Fin n, (0 : ℝ) ≤ if isElementCovered inst.sets st.1 e' then 0 else
        Real.exp (-Real.log (3 * (n : ℝ)) *
          max 0 (1 - ∑ j ∈ Finset.univ.filter (fun j : Fin m => e' ∈ inst.sets j), st.2 j)) := by
      intro e'; split_ifs
      · exact le_rfl
      · exact (Real.exp_pos _).le
    have hge1 : 1 ≤ onlineFailPot inst st.1 st.2 := by
      unfold onlineFailPot
      exact le_trans (le_of_eq hterm1)
        (Finset.single_le_sum (fun e' _ => hnn e') (Finset.mem_univ e))
    linarith
  · have hcup := hpot
    unfold onlineCoupledPot at hcup
    have hle_div : (∑ j ∈ st.1, inst.c j -
        Real.log (3 * (n : ℝ)) * ∑ j : Fin m, inst.c j * st.2 j) / (2 * M) ≤ 1 / 3 := by
      linarith
    have hmul := (div_le_iff₀ (by positivity : 0 < 2 * M)).mp hle_div
    linarith

/-! ## Section 2: `AAABN '06` Online Network Design & Tree-Embedding Lift -/

/-- Network design cut-covering instance on `m` edges (`Fin m`) with positive edge costs
`c e > 0` and an online sequence of `k` violated cuts `cuts : Fin k → Finset (Fin m)`. -/
structure CutCoveringNetInst (m k : ℕ) where
  -- Positive edge cost `c e > 0`.
  c : Fin m → ℝ
  -- Strict positivity of edge costs.
  c_pos : ∀ e : Fin m, 0 < c e
  -- Sequence of separating cut edge-sets revealed online (each nonempty).
  cuts : Fin k → Finset (Fin m)
  -- Each revealed cut is nonempty (`OPT` must traverse at least one edge).
  cuts_nonempty : ∀ t : Fin k, (cuts t).Nonempty

/-- Fractional cut-covering feasibility: every revealed cut `cuts t` carries capacity `≥ 1`. -/
def IsCutLPFeasible {m k : ℕ} (inst : CutCoveringNetInst m k) (x : Fin m → ℝ) : Prop :=
  (∀ e : Fin m, 0 ≤ x e) ∧ ∀ t : Fin k, 1 ≤ ∑ e ∈ inst.cuts t, x e

/-- Fractional edge-capacity cost `∑ e, c e * x e`. -/
def cutLPCost {m k : ℕ} (inst : CutCoveringNetInst m k) (x : Fin m → ℝ) : ℝ :=
  ∑ e : Fin m, inst.c e * x e

/-- Multiplicative-update state for `AAABN '06` fractional cut covering: fractional edge
capacities `x e` and non-decreasing dual variables `y t` associated with cut arrivals. -/
structure NetCutState (m k : ℕ) where
  -- Fractional capacity `x e` on each edge.
  x : Fin m → ℝ
  -- Dual weight `y t` for cut `t`.
  y : Fin k → ℝ

/-- Initial zero capacity / zero dual state for `AAABN '06`. -/
def NetCutState.zero (m k : ℕ) : NetCutState m k where
  x := fun _ => 0
  y := fun _ => 0

/-- Single `AAABN '06` multiplicative cut-update step on cut `t` with step parameter `δ > 0`:
updates `x'_e = x_e * exp(δ / c_e) + (exp(δ / c_e) - 1) / (2 * m)` for `e ∈ cuts t`
whenever `∑_{e ∈ cuts t} x_e < 1`, and raises `y'_t = y_t + δ`. -/
noncomputable def aaabn06CutStep {m k : ℕ} (inst : CutCoveringNetInst m k)
    (t : Fin k) (δ : ℝ) (st : NetCutState m k) : NetCutState m k where
  x e :=
    if e ∈ inst.cuts t then
      st.x e * Real.exp (δ / inst.c e) + (Real.exp (δ / inst.c e) - 1) / (2 * (m : ℝ))
    else st.x e
  y r := if r = t then st.y r + δ else st.y r

/-- Fuel-bounded multiplicative loop ensuring cut `t` reaches `1 ≤ ∑_{e ∈ cuts t} x_e`. -/
noncomputable def aaabn06CutLoop {m k : ℕ} (inst : CutCoveringNetInst m k)
    (t : Fin k) (δ : ℝ) : ℕ → NetCutState m k → NetCutState m k
  | 0, st => st
  | fuel + 1, st =>
      if 1 ≤ ∑ e ∈ inst.cuts t, st.x e then st
      else aaabn06CutLoop inst t δ fuel (aaabn06CutStep inst t δ st)

/-- Normalized fractional step bound `δ ≤ (1 / 2) * c_min` ensuring `δ / c_e ≤ 1 / 2` and
`exp(δ / c_e) - 1 ≤ 2 * (δ / c_e)` on all edges `e : Fin m`. -/
noncomputable def aaabn06StepDelta {m k : ℕ} (hm : 1 ≤ m) (inst : CutCoveringNetInst m k) : ℝ :=
  (Finset.univ : Finset (Fin m)).inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ inst.c / 2

/-- Step-delta positivity and per-edge `≤ 1 / 2` bound. -/
theorem aaabn06StepDelta_spec {m k : ℕ} (hm : 1 ≤ m) (inst : CutCoveringNetInst m k) :
    let δ := aaabn06StepDelta hm inst
    0 < δ ∧ ∀ e : Fin m, δ / inst.c e ≤ 1 / 2 := by
  let cmin := (Finset.univ : Finset (Fin m)).inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ inst.c
  have hc_pos : 0 < cmin :=
    (Finset.lt_inf'_iff ⟨⟨0, hm⟩, Finset.mem_univ _⟩).mpr fun e _ => inst.c_pos e
  refine ⟨div_pos hc_pos two_pos, fun e => ?_⟩
  have hle : cmin ≤ inst.c e := Finset.inf'_le inst.c (Finset.mem_univ e)
  dsimp [aaabn06StepDelta]
  rw [div_le_div_iff₀ (inst.c_pos e) two_pos]
  linarith

/-- Loop fuel sufficient for `aaabn06CutLoop` to cover cut `t`. -/
noncomputable def aaabn06Fuel {m k : ℕ} (hm : 1 ≤ m) (inst : CutCoveringNetInst m k) : ℕ :=
  let δ := aaabn06StepDelta hm inst
  let maxC := (Finset.univ : Finset (Fin m)).sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ inst.c
  Nat.ceil ((maxC / δ) * Real.log (2 * (m : ℝ) + 1)) + 1

/-- Online prefix executing `aaabn06CutLoop` across cuts `0, ..., s - 1`. -/
noncomputable def aaabn06Prefix {m k : ℕ} (hm : 1 ≤ m) (inst : CutCoveringNetInst m k) :
    ℕ → NetCutState m k
  | 0 => NetCutState.zero m k
  | s + 1 =>
      let prev := aaabn06Prefix hm inst s
      if h : s < k then aaabn06CutLoop inst ⟨s, h⟩ (aaabn06StepDelta hm inst)
        (aaabn06Fuel hm inst) prev
      else prev

/-- Full `AAABN '06` online fractional cut-covering state. -/
noncomputable def aaabn06Run {m k : ℕ} (hm : 1 ≤ m) (inst : CutCoveringNetInst m k) :
    NetCutState m k :=
  aaabn06Prefix hm inst k

/-- Invariant for `AAABN '06` multiplicative cut updates with `δ = aaabn06StepDelta hm inst`. -/
structure NetCutInvariant {m k : ℕ} (inst : CutCoveringNetInst m k) (st : NetCutState m k) :
    Prop where
  -- Nonnegativity of `x`.
  x_nonneg : ∀ e : Fin m, 0 ≤ st.x e
  -- Nonnegativity of `y`.
  y_nonneg : ∀ t : Fin k, 0 ≤ st.y t
  -- Exponential primal lower bound in terms of incident dual sum.
  exp_lb : ∀ e : Fin m,
    (Real.exp (∑ t ∈ Finset.univ.filter (fun t : Fin k => e ∈ inst.cuts t),
      st.y t / inst.c e) - 1) / (2 * (m : ℝ)) ≤ st.x e
  -- Dual cost upper bound `∑ c_e x_e ≤ 3 * ∑ y_t`.
  cost_le_dual : cutLPCost inst st.x ≤ 3 * ∑ t : Fin k, st.y t
  -- Dual packing bound `∑_{t : e ∈ cuts t} y_t ≤ (1 / 2 + Real.log (2 * m + 1)) * c_e`.
  dual_cap : ∀ e : Fin m,
    (∑ t ∈ Finset.univ.filter (fun t : Fin k => e ∈ inst.cuts t), st.y t) ≤
      (1 / 2 + Real.log (2 * (m : ℝ) + 1)) * inst.c e

/-- Convexity bound for `0 ≤ z ≤ 1 / 2`: `Real.exp z - 1 ≤ 2 * z`. -/
theorem exp_sub_one_le_two_mul_half {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 2) :
    Real.exp z - 1 ≤ 2 * z := by
  have h1 : Real.exp z - 1 ≤ (Real.exp 1 - 1) * z := by
    have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    have ha : 0 ≤ 1 - z := by linarith
    have hz1' : z ≤ 1 := by linarith
    have hab : (1 - z) + z = 1 := by ring
    have hineq := hconv ha hz0 hab
    have harg : (1 - z) • (0 : ℝ) + z • (1 : ℝ) = z := by simp
    rw [harg, smul_eq_mul, smul_eq_mul, Real.exp_zero, mul_one] at hineq
    linarith
  have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  nlinarith

/-- Initial state `NetCutState.zero` satisfies `NetCutInvariant`. -/
theorem netCutInvariant_zero {m k : ℕ} (hm : 1 ≤ m) (inst : CutCoveringNetInst m k) :
    NetCutInvariant inst (NetCutState.zero m k) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlog : 0 < Real.log (2 * (m : ℝ) + 1) := Real.log_pos (by linarith)
  refine ⟨fun _ => le_rfl, fun _ => le_rfl, fun _ => by simp [NetCutState.zero],
    by simp [cutLPCost, NetCutState.zero], fun e => ?_⟩
  simp only [NetCutState.zero, Finset.sum_const_zero]
  exact mul_nonneg (by linarith) (inst.c_pos e).le

/-- Single cut update `aaabn06CutStep` preserves `NetCutInvariant` whenever `∑_{e ∈ cuts t} x_e < 1`. -/
theorem aaabn06CutStep_preserves_invariant {m k : ℕ} (hm : 1 ≤ m) (inst : CutCoveringNetInst m k)
    (t : Fin k) {st : NetCutState m k} (hinv : NetCutInvariant inst st)
    (huncov : ∑ e ∈ inst.cuts t, st.x e < 1) :
    NetCutInvariant inst (aaabn06CutStep inst t (aaabn06StepDelta hm inst) st) := by
  let δ := aaabn06StepDelta hm inst
  have hδ := aaabn06StepDelta_spec hm inst
  have hδ_pos : 0 < δ := hδ.1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let st' := aaabn06CutStep inst t δ st
  have hx_nn : ∀ e : Fin m, 0 ≤ st'.x e := fun e => by
    dsimp [st', aaabn06CutStep]
    split_ifs
    · have hexp : 1 ≤ Real.exp (δ / inst.c e) :=
        Real.one_le_exp (div_nonneg hδ_pos.le (inst.c_pos e).le)
      exact add_nonneg (mul_nonneg (hinv.x_nonneg e) (by linarith))
        (div_nonneg (by linarith) (by positivity))
    · exact hinv.x_nonneg e
  have hy_nn : ∀ r : Fin k, 0 ≤ st'.y r := fun r => by
    dsimp [st', aaabn06CutStep]
    split_ifs <;> linarith [hinv.y_nonneg r]
  have hdual_sum : ∀ e : Fin m,
      (∑ r ∈ Finset.univ.filter (fun r : Fin k => e ∈ inst.cuts r), st'.y r) =
        (∑ r ∈ Finset.univ.filter (fun r : Fin k => e ∈ inst.cuts r), st.y r) +
          if e ∈ inst.cuts t then δ else 0 := by
    intro e
    by_cases he : e ∈ inst.cuts t
    · have ht_mem : t ∈ Finset.univ.filter (fun r : Fin k => e ∈ inst.cuts r) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
      have hterm : ∀ r ∈ Finset.univ.filter (fun r : Fin k => e ∈ inst.cuts r),
          st'.y r = st.y r + if r = t then δ else 0 := fun r _ => by
        dsimp [st', aaabn06CutStep]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      have hite : ∑ r ∈ Finset.univ.filter (fun r : Fin k => e ∈ inst.cuts r),
          (if r = t then δ else 0) = δ := by
        rw [← Finset.sum_filter]
        have hfilt : (Finset.univ.filter (fun r : Fin k => e ∈ inst.cuts r)).filter
            (fun r => r = t) = {t} := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ (Finset.mem_filter.mp ht_mem).2, h⟩⟩
        rw [hfilt, Finset.sum_singleton]
      simp [he, hite]
    · have hterm : ∀ r ∈ Finset.univ.filter (fun r : Fin k => e ∈ inst.cuts r),
          st'.y r = st.y r := fun r hr => by
        have hne : r ≠ t := fun h => he (h ▸ (Finset.mem_filter.mp hr).2)
        simp [st', aaabn06CutStep, hne]
      rw [Finset.sum_congr rfl hterm]
      simp [he]
  have hexp_lb : ∀ e : Fin m,
      (Real.exp (∑ r ∈ Finset.univ.filter (fun r : Fin k => e ∈ inst.cuts r),
        st'.y r / inst.c e) - 1) / (2 * (m : ℝ)) ≤ st'.x e := by
    intro e
    have hsum_div : (∑ r ∈ Finset.univ.filter (fun r : Fin k => e ∈ inst.cuts r),
        st'.y r / inst.c e) =
        (∑ r ∈ Finset.univ.filter (fun r : Fin k => e ∈ inst.cuts r), st'.y r) / inst.c e := by
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    have hsum_div0 : (∑ r ∈ Finset.univ.filter (fun r : Fin k => e ∈ inst.cuts r),
        st.y r / inst.c e) =
        (∑ r ∈ Finset.univ.filter (fun r : Fin k => e ∈ inst.cuts r), st.y r) / inst.c e := by
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    rw [hsum_div, hdual_sum e]
    by_cases he : e ∈ inst.cuts t
    · simp only [st', aaabn06CutStep, he, ite_true]
      rw [add_div, Real.exp_add]
      have hprev := hinv.exp_lb e
      rw [hsum_div0] at hprev
      have hmul := mul_le_mul_of_nonneg_right hprev (Real.exp_pos (δ / inst.c e)).le
      have hdiv : (Real.exp ((∑ r ∈ Finset.univ.filter (fun r : Fin k => e ∈ inst.cuts r), st.y r) /
          inst.c e) - 1) / (2 * (m : ℝ)) * Real.exp (δ / inst.c e) +
          (Real.exp (δ / inst.c e) - 1) / (2 * (m : ℝ)) =
          (Real.exp ((∑ r ∈ Finset.univ.filter (fun r : Fin k => e ∈ inst.cuts r), st.y r) /
            inst.c e) * Real.exp (δ / inst.c e) - 1) / (2 * (m : ℝ)) := by
        ring
      linarith
    · simp only [st', aaabn06CutStep, he, ite_false, add_zero]
      have hprev := hinv.exp_lb e
      rwa [hsum_div0] at hprev
  have hcost : cutLPCost inst st'.x ≤ 3 * ∑ r : Fin k, st'.y r := by
    have hdiff_x : cutLPCost inst st'.x - cutLPCost inst st.x =
        ∑ e ∈ inst.cuts t,
          (inst.c e * st.x e * (Real.exp (δ / inst.c e) - 1) +
            inst.c e * (Real.exp (δ / inst.c e) - 1) / (2 * (m : ℝ))) := by
      unfold cutLPCost
      rw [← Finset.sum_sub_distrib]
      calc
        ∑ e : Fin m, (inst.c e * st'.x e - inst.c e * st.x e)
            = ∑ e : Fin m,
                if e ∈ inst.cuts t then
                  (inst.c e * st.x e * (Real.exp (δ / inst.c e) - 1) +
                    inst.c e * (Real.exp (δ / inst.c e) - 1) / (2 * (m : ℝ)))
                else 0 := by
              refine Finset.sum_congr rfl fun e _ => ?_
              dsimp [st', aaabn06CutStep]
              split_ifs <;> ring
        _ = ∑ e ∈ inst.cuts t,
              (inst.c e * st.x e * (Real.exp (δ / inst.c e) - 1) +
                inst.c e * (Real.exp (δ / inst.c e) - 1) / (2 * (m : ℝ))) := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr (by ext e; simp) fun _ _ => rfl
    have hterm_le : ∀ e ∈ inst.cuts t,
        inst.c e * st.x e * (Real.exp (δ / inst.c e) - 1) +
          inst.c e * (Real.exp (δ / inst.c e) - 1) / (2 * (m : ℝ)) ≤
        2 * δ * st.x e + δ / (m : ℝ) := by
      intro e _
      have hz0 : 0 ≤ δ / inst.c e := div_nonneg hδ_pos.le (inst.c_pos e).le
      have hsec := exp_sub_one_le_two_mul_half hz0 (hδ.2 e)
      have hp1 : inst.c e * st.x e * (Real.exp (δ / inst.c e) - 1) ≤
          2 * δ * st.x e := by
        have h1 := mul_le_mul_of_nonneg_left hsec (mul_nonneg (inst.c_pos e).le (hinv.x_nonneg e))
        have heq : inst.c e * st.x e * (2 * (δ / inst.c e)) = 2 * δ * st.x e := by
          field_simp [(inst.c_pos e).ne']
        linarith
      have hp2 : inst.c e * (Real.exp (δ / inst.c e) - 1) / (2 * (m : ℝ)) ≤ δ / (m : ℝ) := by
        have h1 : inst.c e * (Real.exp (δ / inst.c e) - 1) ≤ 2 * δ := by
          have := mul_le_mul_of_nonneg_left hsec (inst.c_pos e).le
          have heq : inst.c e * (2 * (δ / inst.c e)) = 2 * δ := by
            field_simp [(inst.c_pos e).ne']
          linarith
        have h2 := div_le_div_of_nonneg_right h1 (by positivity : 0 ≤ 2 * (m : ℝ))
        have heq : (2 * δ) / (2 * (m : ℝ)) = δ / (m : ℝ) := by ring
        linarith
      exact add_le_add hp1 hp2
    have hsum_le : cutLPCost inst st'.x - cutLPCost inst st.x ≤ 3 * δ := by
      have hs := Finset.sum_le_sum hterm_le
      have hrhs : ∑ e ∈ inst.cuts t, (2 * δ * st.x e + δ / (m : ℝ)) =
          2 * δ * ∑ e ∈ inst.cuts t, st.x e + ((inst.cuts t).card : ℝ) * (δ / (m : ℝ)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      rw [hrhs] at hs
      have h1 : 2 * δ * ∑ e ∈ inst.cuts t, st.x e ≤ 2 * δ * 1 :=
        mul_le_mul_of_nonneg_left huncov.le (by positivity)
      have hcard : ((inst.cuts t).card : ℝ) ≤ m := by
        exact_mod_cast le_trans (Finset.card_le_univ _) (by simp)
      have h2 : ((inst.cuts t).card : ℝ) * (δ / (m : ℝ)) ≤ (m : ℝ) * (δ / (m : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      have h2' : (m : ℝ) * (δ / (m : ℝ)) = δ := by field_simp [hm_pos.ne']
      linarith
    have hsum_y : ∑ r : Fin k, st'.y r = (∑ r : Fin k, st.y r) + δ := by
      have ht : ∀ r : Fin k, st'.y r = st.y r + (if r = t then δ else 0) := fun r => by
        dsimp [st', aaabn06CutStep]
        split_ifs <;> ring
      simp_rw [ht, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    linarith [hinv.cost_le_dual]
  have hdual_cap : ∀ e : Fin m,
      (∑ r ∈ Finset.univ.filter (fun r : Fin k => e ∈ inst.cuts r), st'.y r) ≤
        (1 / 2 + Real.log (2 * (m : ℝ) + 1)) * inst.c e := by
    intro e
    rw [hdual_sum e]
    split_ifs with he
    · have hxe_lt : st.x e < 1 := lt_of_le_of_lt
        (Finset.single_le_sum (fun e' _ => hinv.x_nonneg e') he) huncov
      have hexp := hinv.exp_lb e
      have hlt : Real.exp (∑ r ∈ Finset.univ.filter (fun r : Fin k => e ∈ inst.cuts r),
          st.y r / inst.c e) < 2 * (m : ℝ) + 1 := by
        have h1 : (Real.exp (∑ r ∈ Finset.univ.filter (fun r : Fin k => e ∈ inst.cuts r),
            st.y r / inst.c e) - 1) / (2 * (m : ℝ)) < 1 := lt_of_le_of_lt hexp hxe_lt
        have h2 := (div_lt_one (by positivity : 0 < 2 * (m : ℝ))).mp h1
        linarith
      have hlog : (∑ r ∈ Finset.univ.filter (fun r : Fin k => e ∈ inst.cuts r),
          st.y r / inst.c e) < Real.log (2 * (m : ℝ) + 1) := by
        calc
          (∑ r ∈ Finset.univ.filter (fun r : Fin k => e ∈ inst.cuts r), st.y r / inst.c e)
              = Real.log (Real.exp (∑ r ∈ Finset.univ.filter (fun r : Fin k => e ∈ inst.cuts r),
                  st.y r / inst.c e)) := (Real.log_exp _).symm
          _ < Real.log (2 * (m : ℝ) + 1) := Real.log_lt_log (Real.exp_pos _) hlt
      have hdiv_sum : (∑ r ∈ Finset.univ.filter (fun r : Fin k => e ∈ inst.cuts r),
          st.y r) / inst.c e < Real.log (2 * (m : ℝ) + 1) := by
        simpa [div_eq_mul_inv, ← Finset.sum_mul] using hlog
      have hS_lt : (∑ r ∈ Finset.univ.filter (fun r : Fin k => e ∈ inst.cuts r), st.y r) <
          Real.log (2 * (m : ℝ) + 1) * inst.c e := (div_lt_iff₀ (inst.c_pos e)).mp hdiv_sum
      have hδ_le : δ ≤ (1 / 2) * inst.c e := by
        have h1 := (div_le_iff₀ (inst.c_pos e)).mp (hδ.2 e)
        linarith
      linarith
    · rw [add_zero]
      exact hinv.dual_cap e
  exact ⟨hx_nn, hy_nn, hexp_lb, hcost, hdual_cap⟩

/-- Loop termination guarantee for `aaabn06CutLoop`. -/
theorem aaabn06CutLoop_terminates {m k : ℕ} (hm : 1 ≤ m) (inst : CutCoveringNetInst m k)
    (t : Fin k) {st : NetCutState m k} (hinv : NetCutInvariant inst st) :
    let out := aaabn06CutLoop inst t (aaabn06StepDelta hm inst) (aaabn06Fuel hm inst) st
    NetCutInvariant inst out ∧
      (∀ e : Fin m, st.x e ≤ out.x e) ∧
      1 ≤ ∑ e ∈ inst.cuts t, out.x e := by
  let δ := aaabn06StepDelta hm inst
  have hδ_spec := aaabn06StepDelta_spec hm inst
  have hδ_pos : 0 < δ := hδ_spec.1
  let maxC := (Finset.univ : Finset (Fin m)).sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ inst.c
  have hmaxC_pos : 0 < maxC := by
    have h0 := Finset.le_sup' inst.c (Finset.mem_univ (⟨0, hm⟩ : Fin m))
    exact lt_of_lt_of_le (inst.c_pos ⟨0, hm⟩) h0
  have hmaxC_ge : ∀ e : Fin m, inst.c e ≤ maxC := fun e =>
    Finset.le_sup' inst.c (Finset.mem_univ e)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hloop_gen : ∀ (fuel : ℕ) (r : ℝ), 0 ≤ r → ∀ (s : NetCutState m k),
      NetCutInvariant inst s →
      (∀ e ∈ inst.cuts t, (Real.exp r - 1) / (2 * (m : ℝ)) ≤ s.x e) →
      let out := aaabn06CutLoop inst t δ fuel s
      NetCutInvariant inst out ∧
        (∀ e : Fin m, s.x e ≤ out.x e) ∧
        (1 ≤ ∑ e ∈ inst.cuts t, out.x e ∨
          ∀ e ∈ inst.cuts t,
            (Real.exp (r + (fuel : ℝ) * (δ / maxC)) - 1) / (2 * (m : ℝ)) ≤ out.x e) := by
    intro fuel
    induction fuel with
    | zero =>
        intro r _ s hs hlow
        simp only [aaabn06CutLoop, Nat.cast_zero, zero_mul, add_zero]
        exact ⟨hs, fun _ => le_rfl, Or.inr hlow⟩
    | succ fuel ih =>
        intro r hr s hs hlow
        by_cases hcov : 1 ≤ ∑ e ∈ inst.cuts t, s.x e
        · dsimp [aaabn06CutLoop]
          split_ifs
          exact ⟨hs, fun _ => le_rfl, Or.inl hcov⟩
        · have hlt : ∑ e ∈ inst.cuts t, s.x e < 1 := not_le.mp hcov
          let s1 := aaabn06CutStep inst t δ s
          have hs1 := aaabn06CutStep_preserves_invariant hm inst t hs hlt
          have hmono1 : ∀ e : Fin m, s.x e ≤ s1.x e := fun e => by
            dsimp [s1, aaabn06CutStep]
            split_ifs
            · have hexp1 : 1 ≤ Real.exp (δ / inst.c e) :=
                Real.one_le_exp (div_nonneg hδ_pos.le (inst.c_pos e).le)
              have hx1 : s.x e ≤ s.x e * Real.exp (δ / inst.c e) :=
                le_mul_of_one_le_right (hs.x_nonneg e) hexp1
              have hp2 : 0 ≤ (Real.exp (δ / inst.c e) - 1) / (2 * (m : ℝ)) :=
                div_nonneg (by linarith) (by positivity)
              linarith
            · exact le_rfl
          have hr1 : 0 ≤ r + δ / maxC := add_nonneg hr (div_nonneg hδ_pos.le hmaxC_pos.le)
          have hlow1 : ∀ e ∈ inst.cuts t,
              (Real.exp (r + δ / maxC) - 1) / (2 * (m : ℝ)) ≤ s1.x e := by
            intro e he
            have hstep_ge : δ / maxC ≤ δ / inst.c e :=
              div_le_div_of_nonneg_left hδ_pos.le (inst.c_pos e) (hmaxC_ge e)
            have hexp_ge : Real.exp (δ / maxC) ≤ Real.exp (δ / inst.c e) :=
              Real.exp_le_exp.mpr hstep_ge
            have hm1 : ((Real.exp r - 1) / (2 * (m : ℝ))) * Real.exp (δ / maxC) ≤
                s.x e * Real.exp (δ / inst.c e) :=
              mul_le_mul (hlow e he) hexp_ge (Real.exp_pos _).le (hs.x_nonneg e)
            have hm2 : (Real.exp (δ / maxC) - 1) / (2 * (m : ℝ)) ≤
                (Real.exp (δ / inst.c e) - 1) / (2 * (m : ℝ)) :=
              div_le_div_of_nonneg_right (by linarith) (by positivity)
            have hid : ((Real.exp r - 1) / (2 * (m : ℝ))) * Real.exp (δ / maxC) +
                (Real.exp (δ / maxC) - 1) / (2 * (m : ℝ)) =
                (Real.exp (r + δ / maxC) - 1) / (2 * (m : ℝ)) := by
              rw [Real.exp_add]; field_simp; ring
            dsimp [s1, aaabn06CutStep]
            simp only [he, ite_true]
            linarith
          have hrec := ih (r + δ / maxC) hr1 s1 hs1 hlow1
          dsimp [aaabn06CutLoop]
          split_ifs
          refine ⟨hrec.1, fun e => le_trans (hmono1 e) (hrec.2.1 e), ?_⟩
          rcases hrec.2.2 with hdone | hpow
          · exact Or.inl hdone
          · right
            intro e he
            have harg : r + ((fuel + 1 : ℕ) : ℝ) * (δ / maxC) =
                r + δ / maxC + (fuel : ℝ) * (δ / maxC) := by push_cast; ring
            rw [harg]
            exact hpow e he
  have hres := hloop_gen (aaabn06Fuel hm inst) 0 le_rfl st hinv
    (fun e _ => by simp [hinv.x_nonneg e])
  refine ⟨hres.1, hres.2.1, ?_⟩
  rcases hres.2.2 with hdone | hpow
  · exact hdone
  · rcases inst.cuts_nonempty t with ⟨e₀, he₀⟩
    have he₀_pow := hpow e₀ he₀
    have hlog_le : Real.log (2 * (m : ℝ) + 1) ≤
        (aaabn06Fuel hm inst : ℝ) * (δ / maxC) := by
      have hceil : (maxC / δ) * Real.log (2 * (m : ℝ) + 1) ≤
          (Nat.ceil ((maxC / δ) * Real.log (2 * (m : ℝ) + 1)) : ℝ) := Nat.le_ceil _
      have hlt : (maxC / δ) * Real.log (2 * (m : ℝ) + 1) ≤ (aaabn06Fuel hm inst : ℝ) := by
        unfold aaabn06Fuel
        push_cast
        linarith
      have hmul := mul_le_mul_of_nonneg_right hlt (div_nonneg hδ_pos.le hmaxC_pos.le)
      have hid : (maxC / δ) * Real.log (2 * (m : ℝ) + 1) * (δ / maxC) =
          Real.log (2 * (m : ℝ) + 1) := by
        field_simp [hmaxC_pos.ne', hδ_pos.ne']
      linarith
    have hexp_ge : 2 * (m : ℝ) + 1 ≤
        Real.exp (0 + (aaabn06Fuel hm inst : ℝ) * (δ / maxC)) := by
      rw [zero_add]
      have hpos : 0 < 2 * (m : ℝ) + 1 := by positivity
      calc
        2 * (m : ℝ) + 1 = Real.exp (Real.log (2 * (m : ℝ) + 1)) := (Real.exp_log hpos).symm
        _ ≤ Real.exp ((aaabn06Fuel hm inst : ℝ) * (δ / maxC)) := Real.exp_le_exp.mpr hlog_le
    have hx_ge1 : 1 ≤ (aaabn06CutLoop inst t δ (aaabn06Fuel hm inst) st).x e₀ := by
      have hdiv : (2 * (m : ℝ)) / (2 * (m : ℝ)) ≤
          (Real.exp (0 + (aaabn06Fuel hm inst : ℝ) * (δ / maxC)) - 1) / (2 * (m : ℝ)) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      have hid : (2 * (m : ℝ)) / (2 * (m : ℝ)) = 1 := by field_simp [hm_pos.ne']
      linarith
    exact le_trans hx_ge1 (Finset.single_le_sum (fun e _ => hres.1.x_nonneg e) he₀)

/-- Prefix invariant for `aaabn06Prefix`. -/
theorem aaabn06Prefix_invariant {m k : ℕ} (hm : 1 ≤ m) (inst : CutCoveringNetInst m k) :
    ∀ s : ℕ, NetCutInvariant inst (aaabn06Prefix hm inst s) ∧
      (∀ t : Fin k, t.1 < s → 1 ≤ ∑ e ∈ inst.cuts t, (aaabn06Prefix hm inst s).x e) := by
  intro s
  induction s with
  | zero =>
      exact ⟨netCutInvariant_zero hm inst, fun t ht => by omega⟩
  | succ s ih =>
      by_cases hsk : s < k
      · have hdef : aaabn06Prefix hm inst (s + 1) =
            aaabn06CutLoop inst ⟨s, hsk⟩ (aaabn06StepDelta hm inst)
              (aaabn06Fuel hm inst) (aaabn06Prefix hm inst s) := by
          simp [aaabn06Prefix, hsk]
        rw [hdef]
        have hterm := aaabn06CutLoop_terminates hm inst ⟨s, hsk⟩ ih.1
        refine ⟨hterm.1, fun t ht => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hts | hteq
        · refine le_trans (ih.2 t hts) (Finset.sum_le_sum fun e _ => hterm.2.1 e)
        · have : t = ⟨s, hsk⟩ := Fin.ext hteq
          subst this
          exact hterm.2.2
      · have hdef : aaabn06Prefix hm inst (s + 1) = aaabn06Prefix hm inst s := by
          simp [aaabn06Prefix, hsk]
        rw [hdef]
        exact ⟨ih.1, fun t ht => ih.2 t (by have := t.2; omega)⟩

/-- **`AAABN '06` Fractional Cut-Covering & Tree-Embedding Lift
(`aaabn06_fractional_cut_covering_and_tree_lift`):**
1. The online multiplicative cut-update algorithm `st = aaabn06Run hm inst` yields a fractional
   edge capacity vector `st.x` feasible for EVERY online cut (`IsCutLPFeasible inst st.x`) with
   cost **`cutLPCost inst st.x ≤ 3 * (1 / 2 + Real.log (2 * m + 1)) * cutLPCost inst x_opt`**;
2. Composing with any `α_emb`-distortion tree embedding (`expectedTreeCost ≤ α_emb * cutLPCost`)
   and any `γ_tree`-competitive online tree algorithm (`algCost ≤ γ_tree * expectedTreeCost`) yields
   overall online network design cost at most
   **`γ_tree * α_emb * (3 * (1 / 2 + Real.log (2 * m + 1))) * cutLPCost inst x_opt`**
   (`O(α_emb log m) * OPT`). -/
theorem aaabn06_fractional_cut_covering_and_tree_lift {m k : ℕ} (hm : 1 ≤ m)
    (inst : CutCoveringNetInst m k) :
    let st := aaabn06Run hm inst
    let fracFactor := 3 * (1 / 2 + Real.log (2 * (m : ℝ) + 1))
    IsCutLPFeasible inst st.x ∧
      (∀ x_opt : Fin m → ℝ, IsCutLPFeasible inst x_opt →
        cutLPCost inst st.x ≤ fracFactor * cutLPCost inst x_opt) ∧
      (∀ {α_emb γ_tree expectedTreeCost algCost : ℝ},
        0 ≤ α_emb → 0 ≤ γ_tree →
        expectedTreeCost ≤ α_emb * cutLPCost inst st.x →
        algCost ≤ γ_tree * expectedTreeCost →
        ∀ x_opt : Fin m → ℝ, IsCutLPFeasible inst x_opt →
          algCost ≤ γ_tree * α_emb * fracFactor * cutLPCost inst x_opt) := by
  have hpre := aaabn06Prefix_invariant hm inst k
  let st := aaabn06Run hm inst
  have hinv : NetCutInvariant inst st := hpre.1
  have hfeas : IsCutLPFeasible inst st.x := ⟨hinv.x_nonneg, fun t => hpre.2 t t.2⟩
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hfac_nn : 0 ≤ 1 / 2 + Real.log (2 * (m : ℝ) + 1) := by
    have : 0 < Real.log (2 * (m : ℝ) + 1) := Real.log_pos (by linarith)
    linarith
  have hcomp : ∀ x_opt : Fin m → ℝ, IsCutLPFeasible inst x_opt →
      cutLPCost inst st.x ≤ 3 * (1 / 2 + Real.log (2 * (m : ℝ) + 1)) * cutLPCost inst x_opt := by
    intro x_opt hx_opt
    have hweak : ∑ t : Fin k, st.y t ≤
        (1 / 2 + Real.log (2 * (m : ℝ) + 1)) * cutLPCost inst x_opt := by
      have h1 : ∑ t : Fin k, st.y t ≤
          ∑ t : Fin k, st.y t * ∑ e ∈ inst.cuts t, x_opt e := by
        refine Finset.sum_le_sum fun t _ => ?_
        exact le_mul_of_one_le_right (hinv.y_nonneg t) (hx_opt.2 t)
      have hswap : ∑ t : Fin k, st.y t * ∑ e ∈ inst.cuts t, x_opt e =
          ∑ e : Fin m, x_opt e *
            ∑ t ∈ Finset.univ.filter (fun t : Fin k => e ∈ inst.cuts t), st.y t := by
        have hite : ∀ t ∈ (Finset.univ : Finset (Fin k)),
            st.y t * ∑ e ∈ inst.cuts t, x_opt e =
              ∑ e : Fin m, if e ∈ inst.cuts t then x_opt e * st.y t else 0 := by
          intro t _
          rw [Finset.mul_sum, ← Finset.sum_filter]
          refine Finset.sum_congr (by ext e; simp) fun e _ => mul_comm _ _
        rw [Finset.sum_congr rfl hite, Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [← Finset.sum_filter, Finset.mul_sum]
      have h2 : ∑ e : Fin m, x_opt e *
            ∑ t ∈ Finset.univ.filter (fun t : Fin k => e ∈ inst.cuts t), st.y t ≤
          (1 / 2 + Real.log (2 * (m : ℝ) + 1)) * cutLPCost inst x_opt := by
        unfold cutLPCost
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun e _ => ?_
        have hm := mul_le_mul_of_nonneg_left (hinv.dual_cap e) (hx_opt.1 e)
        linarith
      linarith
    have hc := hinv.cost_le_dual
    linarith
  refine ⟨hfeas, hcomp, fun {α_emb γ_tree expectedTreeCost algCost} hα hγ htree halg x_opt hx_opt => ?_⟩
  have h1 := hcomp x_opt hx_opt
  have h2 : expectedTreeCost ≤
      α_emb * (3 * (1 / 2 + Real.log (2 * (m : ℝ) + 1)) * cutLPCost inst x_opt) :=
    le_trans htree (mul_le_mul_of_nonneg_left h1 hα)
  have h3 : algCost ≤
      γ_tree * (α_emb * (3 * (1 / 2 + Real.log (2 * (m : ℝ) + 1)) * cutLPCost inst x_opt)) :=
    le_trans halg (mul_le_mul_of_nonneg_left h2 hγ)
  linarith

/-! ## Section 3: `Imase–Waxman '91` Tight `Θ(log k)` Online Steiner Tree -/

/-- Discrete harmonic sum `H_n = ∑_{j = 0}^{n - 1} 1 / (j + 1)`. -/
noncomputable def harmonicReal (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, (1 : ℝ) / ((j : ℝ) + 1)

/-- Elementary logarithmic bound on harmonic numbers: for all `n ≥ 1`,
`harmonicReal n ≤ Real.log n + 1`. -/
theorem harmonicReal_le_log_add_one (n : ℕ) (hn : 1 ≤ n) :
    harmonicReal n ≤ Real.log (n : ℝ) + 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
      by_cases hn0 : n = 0
      · subst hn0
        simp [harmonicReal]
      · have ih' := ih (by omega)
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
        have hstep : (1 : ℝ) / ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) := by
          have hlog := Real.log_le_sub_one_of_pos (div_pos hn_pos hn1_pos)
          rw [Real.log_div hn_pos.ne' hn1_pos.ne'] at hlog
          have hid : (n : ℝ) / ((n : ℝ) + 1) - 1 = - ((1 : ℝ) / ((n : ℝ) + 1)) := by
            field_simp [hn1_pos.ne']
            ring
          linarith
        unfold harmonicReal at ih' ⊢
        rw [Finset.sum_range_succ]
        push_cast
        linarith

/-- `IW '91` circular tour gap lemma: if `m ≥ 1` ordered points along an Euler tour of total
gap sum `≤ 2 * W_opt` all have adjacent gap `≥ d`, then `(m : ℝ) * d ≤ 2 * W_opt`. -/
theorem iw91_all_pairs_gap_bound {m : ℕ} (hm : 1 ≤ m) {W_opt d : ℝ}
    (tourGaps : Fin m → ℝ) (htour : ∑ i : Fin m, tourGaps i ≤ 2 * W_opt)
    (hd_gap : ∀ i : Fin m, d ≤ tourGaps i) :
    (m : ℝ) * d ≤ 2 * W_opt := by
  have hm_nonneg : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have _ := hm
  have hsum : ∑ _i : Fin m, d ≤ ∑ i : Fin m, tourGaps i :=
    Finset.sum_le_sum fun i _ => hd_gap i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  linarith

/-- **`IW '91` Greedy `O(log k)` Online Steiner Tree Upper Bound
(`iw91_greedy_log_k_upper_bound`):**
For `k ≥ 2` terminals arriving online (`k - 1` greedy connection costs `costs : Fin (k - 1) → ℝ`),
if sorting `costs` in descending order via `σ` satisfies `sortedCost 0 ≤ W_opt` and the `IW '91`
Euler-tour all-pairs gap bound `(r + 1) * sortedCost r ≤ 2 * W_opt` (as derived from
`iw91_all_pairs_gap_bound` over the top `r + 1` terminals on the `2 * W_opt` Euler tour of `OPT`),
then total greedy Steiner tree cost satisfies:
`∑ i, costs i ≤ (2 * harmonicReal (k - 1) - 1) * W_opt ≤ (2 * Real.log k + 1) * W_opt`. -/
theorem iw91_greedy_log_k_upper_bound {k : ℕ} (hk : 2 ≤ k) {W_opt : ℝ} (hW : 0 ≤ W_opt)
    (costs : Fin (k - 1) → ℝ) (σ : Equiv.Perm (Fin (k - 1)))
    (hfirst : costs (σ ⟨0, by omega⟩) ≤ W_opt)
    (hgap : ∀ r : Fin (k - 1), ((r.1 + 1 : ℕ) : ℝ) * costs (σ r) ≤ 2 * W_opt) :
    ∑ i : Fin (k - 1), costs i ≤ (2 * harmonicReal (k - 1) - 1) * W_opt ∧
      (2 * harmonicReal (k - 1) - 1) * W_opt ≤ (2 * Real.log (k : ℝ) + 1) * W_opt := by
  have hperm : ∑ i : Fin (k - 1), costs i = ∑ r : Fin (k - 1), costs (σ r) :=
    (Equiv.sum_comp σ costs).symm
  have hterm : ∀ r : Fin (k - 1),
      costs (σ r) ≤ (if r.1 = 0 then 1 else 2 / ((r.1 + 1 : ℕ) : ℝ)) * W_opt := by
    intro r
    by_cases hr0 : r.1 = 0
    · have hr_eq : r = ⟨0, by omega⟩ := Fin.ext hr0
      rw [hr_eq]
      simpa using hfirst
    · simp only [hr0, ite_false]
      have hr_pos : (0 : ℝ) < ((r.1 + 1 : ℕ) : ℝ) := by positivity
      have h1 := (le_div_iff₀' hr_pos).mpr (hgap r)
      linarith [show 2 * W_opt / ((r.1 + 1 : ℕ) : ℝ) = 2 / ((r.1 + 1 : ℕ) : ℝ) * W_opt by ring]
  have hsum_le : ∑ i : Fin (k - 1), costs i ≤
      (∑ r : Fin (k - 1), (if r.1 = 0 then 1 else (2 : ℝ) / ((r.1 + 1 : ℕ) : ℝ))) * W_opt := by
    rw [hperm, Finset.sum_mul]
    exact Finset.sum_le_sum fun r _ => hterm r
  have hharm_eq : (∑ r : Fin (k - 1), (if r.1 = 0 then (1 : ℝ) else 2 / ((r.1 + 1 : ℕ) : ℝ))) =
      2 * harmonicReal (k - 1) - 1 := by
    have hsplit_sum : ∀ r : Fin (k - 1),
        (if r.1 = 0 then (1 : ℝ) else 2 / ((r.1 + 1 : ℕ) : ℝ)) =
        2 * (1 / ((r.1 + 1 : ℕ) : ℝ)) - (if r.1 = 0 then 1 else 0) := by
      intro r
      split_ifs with hr0
      · simp [hr0]; ring
      · ring
    rw [Finset.sum_congr rfl fun r _ => hsplit_sum r, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hs1 : ∑ r : Fin (k - 1), (1 : ℝ) / ((r.1 + 1 : ℕ) : ℝ) = harmonicReal (k - 1) := by
      unfold harmonicReal
      rw [← Fin.sum_univ_eq_sum_range (fun j => (1 : ℝ) / ((j : ℝ) + 1))]
      refine Finset.sum_congr rfl fun r _ => by push_cast; rfl
    have hs2 : ∑ r : Fin (k - 1), (if r.1 = 0 then (1 : ℝ) else 0) = 1 := by
      have heq : (Finset.univ.filter fun r : Fin (k - 1) => r.1 = 0) = {⟨0, by omega⟩} := by
        ext r; simp [Fin.ext_iff]
      rw [← Finset.sum_filter (p := fun r : Fin (k - 1) => r.1 = 0), heq, Finset.sum_singleton]
    rw [hs1, hs2]
  rw [hharm_eq] at hsum_le
  have hharm_le := harmonicReal_le_log_add_one (k - 1) (by omega)
  have hlog_le : Real.log ((k - 1 : ℕ) : ℝ) ≤ Real.log (k : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (by omega : k - 1 ≤ k))
  have hbound : 2 * harmonicReal (k - 1) - 1 ≤ 2 * Real.log (k : ℝ) + 1 := by linarith
  exact ⟨hsum_le, mul_le_mul_of_nonneg_right hbound hW⟩

/-- Undirected finite two-terminal graph `(V, E, endpoints, u, v)` for inductive diamond construction. -/
structure TwoPoleGraph where
  -- Vertex type.
  V : Type
  -- Decidable vertex equality.
  decV : DecidableEq V
  -- Edge type.
  E : Type
  -- Finite edge index.
  finE : Fintype E
  -- Decidable edge equality.
  decE : DecidableEq E
  -- Edge endpoints `(a, b)`.
  endpoints : E → V × V
  -- Source pole `u`.
  u : V
  -- Sink pole `v`.
  v : V
  -- Poles are distinct.
  huv : u ≠ v

attribute [instance] TwoPoleGraph.decV TwoPoleGraph.finE TwoPoleGraph.decE

/-- Edge adjacency in `S ⊆ Finset G.E`, optionally including a virtual external edge `{u, v}`. -/
def tpAdj (G : TwoPoleGraph) (S : Finset G.E) (extUV : Bool) (x y : G.V) : Prop :=
  (∃ e ∈ S, G.endpoints e = (x, y) ∨ G.endpoints e = (y, x)) ∨
    (extUV = true ∧ ((x = G.u ∧ y = G.v) ∨ (x = G.v ∧ y = G.u)))

/-- Reachability between vertices `x, y` in `G` via edges `S` (plus `{u, v}` iff `extUV`). -/
def tpReach (G : TwoPoleGraph) (S : Finset G.E) (extUV : Bool) (x y : G.V) : Prop :=
  Relation.ReflTransGen (tpAdj G S extUV) x y

/-- Symmetry of `tpAdj`. -/
theorem tpAdj_symm (G : TwoPoleGraph) (S : Finset G.E) (extUV : Bool) {x y : G.V}
    (h : tpAdj G S extUV x y) : tpAdj G S extUV y x := by
  rcases h with ⟨e, he, heq | heq⟩ | ⟨hext, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact Or.inl ⟨e, he, Or.inr heq⟩
  · exact Or.inl ⟨e, he, Or.inl heq⟩
  · exact Or.inr ⟨hext, Or.inr ⟨rfl, rfl⟩⟩
  · exact Or.inr ⟨hext, Or.inl ⟨rfl, rfl⟩⟩

/-- Symmetry of `tpReach`. -/
theorem tpReach_symm {G : TwoPoleGraph} {S : Finset G.E} {extUV : Bool} {x y : G.V}
    (h : tpReach G S extUV x y) : tpReach G S extUV y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hxy ih => exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (tpAdj_symm _ _ _ hxy)) ih

/-- Closure principle for `tpReach`. -/
theorem tpReach_closed {G : TwoPoleGraph} {S : Finset G.E} {extUV : Bool} {x₀ : G.V}
    (C : G.V → Prop) (hx₀ : C x₀)
    (hstep : ∀ a b : G.V, C a → tpAdj G S extUV a b → C b) :
    ∀ y : G.V, tpReach G S extUV x₀ y → C y := by
  intro y hy
  induction hy with
  | refl => exact hx₀
  | tail _ hab ih => exact hstep _ _ ih hab

/-- Base single-edge graph `D_0` of weight `1`. -/
def d0Graph : TwoPoleGraph where
  V := Fin 2
  decV := inferInstance
  E := Fin 1
  finE := inferInstance
  decE := inferInstance
  endpoints _ := (0, 1)
  u := 0
  v := 1
  huv := by decide

/-- Series join `L ∪ R` of two identical copies of `G` meeting at midpoint `mid = inl 1`. -/
def seriesJoin (G : TwoPoleGraph) : TwoPoleGraph where
  V := Fin 3 ⊕ G.V ⊕ G.V
  decV := inferInstance
  E := G.E ⊕ G.E
  finE := inferInstance
  decE := inferInstance
  endpoints e :=
    let mapL : G.V → Fin 3 ⊕ G.V ⊕ G.V := fun x =>
      if x = G.u then Sum.inl 0 else if x = G.v then Sum.inl 1 else Sum.inr (Sum.inl x)
    let mapR : G.V → Fin 3 ⊕ G.V ⊕ G.V := fun x =>
      if x = G.u then Sum.inl 1 else if x = G.v then Sum.inl 2 else Sum.inr (Sum.inr x)
    match e with
    | Sum.inl eL => (mapL (G.endpoints eL).1, mapL (G.endpoints eL).2)
    | Sum.inr eR => (mapR (G.endpoints eR).1, mapR (G.endpoints eR).2)
  u := Sum.inl 0
  v := Sum.inl 2
  huv := by intro h; have hv : ((0 : Fin 3) : ℕ) = ((2 : Fin 3) : ℕ) := congrArg Fin.val (Sum.inl.inj h); omega

/-- Parallel join `Top ∪ Bot` of two copies of `H` sharing only poles `{u, v}`. -/
def parJoin (H : TwoPoleGraph) : TwoPoleGraph where
  V := Fin 2 ⊕ H.V ⊕ H.V
  decV := inferInstance
  E := H.E ⊕ H.E
  finE := inferInstance
  decE := inferInstance
  endpoints e :=
    let mapT : H.V → Fin 2 ⊕ H.V ⊕ H.V := fun x =>
      if x = H.u then Sum.inl 0 else if x = H.v then Sum.inl 1 else Sum.inr (Sum.inl x)
    let mapB : H.V → Fin 2 ⊕ H.V ⊕ H.V := fun x =>
      if x = H.u then Sum.inl 0 else if x = H.v then Sum.inl 1 else Sum.inr (Sum.inr x)
    match e with
    | Sum.inl eT => (mapT (H.endpoints eT).1, mapT (H.endpoints eT).2)
    | Sum.inr eB => (mapB (H.endpoints eB).1, mapB (H.endpoints eB).2)
  u := Sum.inl 0
  v := Sum.inl 1
  huv := by intro h; have hv : ((0 : Fin 2) : ℕ) = ((1 : Fin 2) : ℕ) := congrArg Fin.val (Sum.inl.inj h); omega

/-- Recursive `Imase–Waxman '91` diamond graph `D_{2^h}`: `D_0` has 1 edge; `D_{h+1}` connects
two parallel series-pairs of `D_h`. -/
def diamondGraph : ℕ → TwoPoleGraph
  | 0 => d0Graph
  | h + 1 => parJoin (seriesJoin (diamondGraph h))

/-- Vertex embedding helpers for `seriesJoin` and `parJoin`. -/
def serMid (G : TwoPoleGraph) : (seriesJoin G).V := Sum.inl 1

/-- Left-subdiamond vertex embedding into `seriesJoin G`. -/
def serInL (G : TwoPoleGraph) (x : G.V) : (seriesJoin G).V :=
  if x = G.u then Sum.inl 0 else if x = G.v then Sum.inl 1 else Sum.inr (Sum.inl x)

/-- Right-subdiamond vertex embedding into `seriesJoin G`. -/
def serInR (G : TwoPoleGraph) (x : G.V) : (seriesJoin G).V :=
  if x = G.u then Sum.inl 1 else if x = G.v then Sum.inl 2 else Sum.inr (Sum.inr x)

/-- Top-branch vertex embedding into `parJoin H`. -/
def parInT (H : TwoPoleGraph) (x : H.V) : (parJoin H).V :=
  if x = H.u then Sum.inl 0 else if x = H.v then Sum.inl 1 else Sum.inr (Sum.inl x)

/-- Bottom-branch vertex embedding into `parJoin H`. -/
def parInB (H : TwoPoleGraph) (x : H.V) : (parJoin H).V :=
  if x = H.u then Sum.inl 0 else if x = H.v then Sum.inl 1 else Sum.inr (Sum.inr x)

/-- Left/Top edge projection from `S : Finset (E1 ⊕ E2)` to `Finset E1`. -/
def fstEdges {E1 E2 : Type} (S : Finset (E1 ⊕ E2)) : Finset E1 :=
  S.filterMap (fun e => match e with | Sum.inl a => some a | Sum.inr _ => none)
    (fun a b c h1 h2 => by
      cases a with
      | inl a =>
          cases b with
          | inl b => simp only [Option.mem_def, Option.some.injEq] at h1 h2; subst h1; subst h2; rfl
          | inr _ => contradiction
      | inr _ => contradiction)

/-- Right/Bottom edge projection from `S : Finset (E1 ⊕ E2)` to `Finset E2`. -/
def sndEdges {E1 E2 : Type} (S : Finset (E1 ⊕ E2)) : Finset E2 :=
  S.filterMap (fun e => match e with | Sum.inl _ => none | Sum.inr b => some b)
    (fun a b c h1 h2 => by
      cases a with
      | inl _ => contradiction
      | inr a =>
          cases b with
          | inl _ => contradiction
          | inr b =>
              simp only [Option.mem_def, Option.some.injEq] at h1 h2; subst h1; subst h2; rfl)

/-- Left/Top edge membership characterization for `fstEdges`. -/
theorem mem_fstEdges {E1 E2 : Type} {S : Finset (E1 ⊕ E2)} {e : E1} :
    e ∈ fstEdges S ↔ Sum.inl e ∈ S := by
  simp only [fstEdges, Finset.mem_filterMap]
  constructor
  · rintro ⟨x, hx, hx_eq⟩
    cases x with
    | inl a => simp only [Option.some.injEq] at hx_eq; subst hx_eq; exact hx
    | inr _ => contradiction
  · intro h
    exact ⟨Sum.inl e, h, rfl⟩

/-- Right/Bottom edge membership characterization for `sndEdges`. -/
theorem mem_sndEdges {E1 E2 : Type} {S : Finset (E1 ⊕ E2)} {e : E2} :
    e ∈ sndEdges S ↔ Sum.inr e ∈ S := by
  simp only [sndEdges, Finset.mem_filterMap]
  constructor
  · rintro ⟨x, hx, hx_eq⟩
    cases x with
    | inl _ => contradiction
    | inr b => simp only [Option.some.injEq] at hx_eq; subst hx_eq; exact hx
  · intro h
    exact ⟨Sum.inr e, h, rfl⟩

/-- Cardinality decomposition `S.card = (fstEdges S).card + (sndEdges S).card`. -/
theorem sum_edges_card {E1 E2 : Type} [DecidableEq E1] [DecidableEq E2]
    (S : Finset (E1 ⊕ E2)) : S.card = (fstEdges S).card + (sndEdges S).card := by
  let L := (fstEdges S).image (Sum.inl : E1 → E1 ⊕ E2)
  let R := (sndEdges S).image (Sum.inr : E2 → E1 ⊕ E2)
  have hpart : S = L ∪ R := by
    ext e
    rcases e with e1 | e2 <;> simp [L, R, mem_fstEdges, mem_sndEdges]
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro e heL heR
    rcases Finset.mem_image.mp heL with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp heR with ⟨b, _, hb⟩
    cases hb
  conv_lhs => rw [hpart]
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_image_of_injective _ Sum.inr_injective]

/-- Cardinality decomposition specialized to `parJoin H`. -/
theorem parJoin_edges_card {H : TwoPoleGraph} (S : Finset (parJoin H).E) :
    S.card = (fstEdges S).card + (sndEdges S).card :=
  sum_edges_card S

/-- Cardinality decomposition specialized to `seriesJoin G`. -/
theorem seriesJoin_edges_card {G : TwoPoleGraph} (S : Finset (seriesJoin G).E) :
    S.card = (fstEdges S).card + (sndEdges S).card :=
  sum_edges_card S

/-- Parallel-join reachability dichotomy: reaching `v` from `u` without external `{u, v}` forces
`S_T` OR `S_B` to connect `H.u` to `H.v`. -/
theorem parJoin_uv_reach {H : TwoPoleGraph} {S : Finset (parJoin H).E}
    (h : tpReach (parJoin H) S false (parJoin H).u (parJoin H).v) :
    tpReach H (fstEdges S) false H.u H.v ∨ tpReach H (sndEdges S) false H.u H.v := by
  by_contra hnone
  rcases not_or.mp hnone with ⟨hnoT, hnoB⟩
  let C : (parJoin H).V → Prop := fun z => match z with
    | Sum.inl 0 => True
    | Sum.inl 1 => False
    | Sum.inr (Sum.inl x) => tpReach H (fstEdges S) false H.u x
    | Sum.inr (Sum.inr x) => tpReach H (sndEdges S) false H.u x
  have hCT : ∀ x : H.V, C (parInT H x) ↔ tpReach H (fstEdges S) false H.u x := by
    intro x
    by_cases h1 : x = H.u
    · subst h1; simp [parInT, C]
      exact Relation.ReflTransGen.refl
    · by_cases h2 : x = H.v
      · subst h2; simp [parInT, H.huv.symm, C]
        exact hnoT
      · simp [parInT, h1, h2, C]
  have hCB : ∀ x : H.V, C (parInB H x) ↔ tpReach H (sndEdges S) false H.u x := by
    intro x
    by_cases h1 : x = H.u
    · subst h1; simp [parInB, C]
      exact Relation.ReflTransGen.refl
    · by_cases h2 : x = H.v
      · subst h2; simp [parInB, H.huv.symm, C]
        exact hnoB
      · simp [parInB, h1, h2, C]
  have hcl : ∀ a b, C a → tpAdj (parJoin H) S false a b → C b := by
    intro a b ha hab
    rcases hab with ⟨e, heS, heq⟩ | ⟨hf, _⟩
    · rcases e with eT | eB
      · have heT : eT ∈ fstEdges S := mem_fstEdges.mpr heS
        cases heq with
        | inl heq' =>
            have ha1 : a = parInT H (H.endpoints eT).1 := (Prod.ext_iff.mp heq').1.symm
            have hb1 : b = parInT H (H.endpoints eT).2 := (Prod.ext_iff.mp heq').2.symm
            rw [ha1] at ha; rw [hb1, hCT]
            exact Relation.ReflTransGen.trans ((hCT _).mp ha)
              (Relation.ReflTransGen.single (Or.inl ⟨eT, heT, Or.inl rfl⟩))
        | inr heq' =>
            have ha2 : a = parInT H (H.endpoints eT).2 := (Prod.ext_iff.mp heq').2.symm
            have hb2 : b = parInT H (H.endpoints eT).1 := (Prod.ext_iff.mp heq').1.symm
            rw [ha2] at ha; rw [hb2, hCT]
            exact Relation.ReflTransGen.trans ((hCT _).mp ha)
              (Relation.ReflTransGen.single (Or.inl ⟨eT, heT, Or.inr rfl⟩))
      · have heB : eB ∈ sndEdges S := mem_sndEdges.mpr heS
        cases heq with
        | inl heq' =>
            have ha2 : a = parInB H (H.endpoints eB).1 := (Prod.ext_iff.mp heq').1.symm
            have hb2 : b = parInB H (H.endpoints eB).2 := (Prod.ext_iff.mp heq').2.symm
            rw [ha2] at ha; rw [hb2, hCB]
            exact Relation.ReflTransGen.trans ((hCB _).mp ha)
              (Relation.ReflTransGen.single (Or.inl ⟨eB, heB, Or.inl rfl⟩))
        | inr heq' =>
            have ha2 : a = parInB H (H.endpoints eB).2 := (Prod.ext_iff.mp heq').2.symm
            have hb2 : b = parInB H (H.endpoints eB).1 := (Prod.ext_iff.mp heq').1.symm
            rw [ha2] at ha; rw [hb2, hCB]
            exact Relation.ReflTransGen.trans ((hCB _).mp ha)
              (Relation.ReflTransGen.single (Or.inl ⟨eB, heB, Or.inr rfl⟩))
    · simp at hf
  exact tpReach_closed C trivial hcl (parJoin H).v h

/-- Parallel-join restriction lemma for Top (`inT`): external `{u, v}` plus `Top ∪ Bot`
connectivity to `parInT H y` projects strictly to `S_T` plus `{H.u, H.v}`. -/
theorem parJoin_restrict_T {H : TwoPoleGraph} {S : Finset (parJoin H).E} {extUV : Bool}
    (y : H.V) (h : tpReach (parJoin H) S extUV (parJoin H).u (parInT H y)) :
    tpReach H (fstEdges S) true H.u y := by
  let C : (parJoin H).V → Prop := fun z => match z with
    | Sum.inl 0 => True
    | Sum.inl 1 => True
    | Sum.inr (Sum.inl x) => tpReach H (fstEdges S) true H.u x
    | Sum.inr (Sum.inr _) => True
  have hCT : ∀ x : H.V, C (parInT H x) ↔ tpReach H (fstEdges S) true H.u x := by
    intro x
    by_cases h1 : x = H.u
    · subst h1; simp [parInT, C]
      exact Relation.ReflTransGen.refl
    · by_cases h2 : x = H.v
      · subst h2; simp [parInT, H.huv.symm, C]
        exact Relation.ReflTransGen.single (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
      · simp [parInT, h1, h2, C]
  have hB_triv : ∀ z : H.V, C (parInB H z) := fun z => by
    by_cases h1 : z = H.u
    · subst h1; simp [parInB, C]
    · by_cases h2 : z = H.v
      · subst h2; simp [parInB, H.huv.symm, C]
      · simp [parInB, h1, h2, C]
  have hcl : ∀ a b, C a → tpAdj (parJoin H) S extUV a b → C b := by
    intro a b ha hab
    rcases hab with ⟨e, heS, heq⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · rcases e with eT | eB
      · have heT : eT ∈ fstEdges S := mem_fstEdges.mpr heS
        cases heq with
        | inl heq' =>
            have ha2 : a = parInT H (H.endpoints eT).1 := (Prod.ext_iff.mp heq').1.symm
            have hb2 : b = parInT H (H.endpoints eT).2 := (Prod.ext_iff.mp heq').2.symm
            rw [ha2] at ha; rw [hb2, hCT]
            exact Relation.ReflTransGen.trans ((hCT _).mp ha)
              (Relation.ReflTransGen.single (Or.inl ⟨eT, heT, Or.inl rfl⟩))
        | inr heq' =>
            have ha2 : a = parInT H (H.endpoints eT).2 := (Prod.ext_iff.mp heq').2.symm
            have hb2 : b = parInT H (H.endpoints eT).1 := (Prod.ext_iff.mp heq').1.symm
            rw [ha2] at ha; rw [hb2, hCT]
            exact Relation.ReflTransGen.trans ((hCT _).mp ha)
              (Relation.ReflTransGen.single (Or.inl ⟨eT, heT, Or.inr rfl⟩))
      · cases heq with
        | inl heq' =>
            have hb2 : b = parInB H (H.endpoints eB).2 := (Prod.ext_iff.mp heq').2.symm
            rw [hb2]; exact hB_triv _
        | inr heq' =>
            have hb2 : b = parInB H (H.endpoints eB).1 := (Prod.ext_iff.mp heq').1.symm
            rw [hb2]; exact hB_triv _
    · simp [parJoin, C]
    · simp [parJoin, C]
  exact (hCT y).mp (tpReach_closed C trivial hcl (parInT H y) h)

/-- Parallel-join restriction lemma for Bot (`inB`). -/
theorem parJoin_restrict_B {H : TwoPoleGraph} {S : Finset (parJoin H).E} {extUV : Bool}
    (y : H.V) (h : tpReach (parJoin H) S extUV (parJoin H).u (parInB H y)) :
    tpReach H (sndEdges S) true H.u y := by
  let C : (parJoin H).V → Prop := fun z => match z with
    | Sum.inl 0 => True
    | Sum.inl 1 => True
    | Sum.inr (Sum.inl _) => True
    | Sum.inr (Sum.inr x) => tpReach H (sndEdges S) true H.u x
  have hCB : ∀ x : H.V, C (parInB H x) ↔ tpReach H (sndEdges S) true H.u x := by
    intro x
    by_cases h1 : x = H.u
    · subst h1; simp [parInB, C]
      exact Relation.ReflTransGen.refl
    · by_cases h2 : x = H.v
      · subst h2; simp [parInB, H.huv.symm, C]
        exact Relation.ReflTransGen.single (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
      · simp [parInB, h1, h2, C]
  have hT_triv : ∀ z : H.V, C (parInT H z) := fun z => by
    by_cases h1 : z = H.u
    · subst h1; simp [parInT, C]
    · by_cases h2 : z = H.v
      · subst h2; simp [parInT, H.huv.symm, C]
      · simp [parInT, h1, h2, C]
  have hcl : ∀ a b, C a → tpAdj (parJoin H) S extUV a b → C b := by
    intro a b ha hab
    rcases hab with ⟨e, heS, heq⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · rcases e with eT | eB
      · cases heq with
        | inl heq' =>
            have hb2 : b = parInT H (H.endpoints eT).2 := (Prod.ext_iff.mp heq').2.symm
            rw [hb2]; exact hT_triv _
        | inr heq' =>
            have hb2 : b = parInT H (H.endpoints eT).1 := (Prod.ext_iff.mp heq').1.symm
            rw [hb2]; exact hT_triv _
      · have heB : eB ∈ sndEdges S := mem_sndEdges.mpr heS
        cases heq with
        | inl heq' =>
            have ha2 : a = parInB H (H.endpoints eB).1 := (Prod.ext_iff.mp heq').1.symm
            have hb2 : b = parInB H (H.endpoints eB).2 := (Prod.ext_iff.mp heq').2.symm
            rw [ha2] at ha; rw [hb2, hCB]
            exact Relation.ReflTransGen.trans ((hCB _).mp ha)
              (Relation.ReflTransGen.single (Or.inl ⟨eB, heB, Or.inl rfl⟩))
        | inr heq' =>
            have ha2 : a = parInB H (H.endpoints eB).2 := (Prod.ext_iff.mp heq').2.symm
            have hb2 : b = parInB H (H.endpoints eB).1 := (Prod.ext_iff.mp heq').1.symm
            rw [ha2] at ha; rw [hb2, hCB]
            exact Relation.ReflTransGen.trans ((hCB _).mp ha)
              (Relation.ReflTransGen.single (Or.inl ⟨eB, heB, Or.inr rfl⟩))
    · simp [parJoin, C]
    · simp [parJoin, C]
  exact (hCB y).mp (tpReach_closed C trivial hcl (parInB H y) h)

/-- Series-join bottleneck lemma: connecting `u` to `v` in `seriesJoin G` (without external `{u, v}`)
requires BOTH `S_L` and `S_R` to connect `G.u` to `G.v`. -/
theorem seriesJoin_uv_reach {G : TwoPoleGraph} {S : Finset (seriesJoin G).E}
    (h : tpReach (seriesJoin G) S false (seriesJoin G).u (seriesJoin G).v) :
    tpReach G (fstEdges S) false G.u G.v ∧ tpReach G (sndEdges S) false G.u G.v := by
  have hL : tpReach G (fstEdges S) false G.u G.v := by
    by_contra hno
    let C : (seriesJoin G).V → Prop := fun z => match z with
      | Sum.inl 0 => True
      | Sum.inl 1 => False
      | Sum.inl 2 => False
      | Sum.inr (Sum.inl x) => tpReach G (fstEdges S) false G.u x
      | Sum.inr (Sum.inr _) => False
    have hCL : ∀ x : G.V, C (serInL G x) ↔ tpReach G (fstEdges S) false G.u x := by
      intro x
      by_cases h1 : x = G.u
      · subst h1; simp [serInL, C]
        exact Relation.ReflTransGen.refl
      · by_cases h2 : x = G.v
        · subst h2; simp [serInL, G.huv.symm, C]
          exact hno
        · simp [serInL, h1, h2, C]
    have hCR_false : ∀ x : G.V, ¬ C (serInR G x) := by
      intro x
      by_cases h1 : x = G.u
      · subst h1; simp [serInR, C]
      · by_cases h2 : x = G.v
        · subst h2; simp [serInR, G.huv.symm, C]
        · simp [serInR, h1, h2, C]
    have hcl : ∀ a b, C a → tpAdj (seriesJoin G) S false a b → C b := by
      intro a b ha hab
      rcases hab with ⟨e, heS, heq⟩ | ⟨hf, _⟩
      · rcases e with eL | eR
        · have heL : eL ∈ fstEdges S := mem_fstEdges.mpr heS
          cases heq with
          | inl heq' =>
              have ha2 : a = serInL G (G.endpoints eL).1 := (Prod.ext_iff.mp heq').1.symm
              have hb2 : b = serInL G (G.endpoints eL).2 := (Prod.ext_iff.mp heq').2.symm
              rw [ha2] at ha; rw [hb2, hCL]
              exact Relation.ReflTransGen.trans ((hCL _).mp ha)
                (Relation.ReflTransGen.single (Or.inl ⟨eL, heL, Or.inl rfl⟩))
          | inr heq' =>
              have ha2 : a = serInL G (G.endpoints eL).2 := (Prod.ext_iff.mp heq').2.symm
              have hb2 : b = serInL G (G.endpoints eL).1 := (Prod.ext_iff.mp heq').1.symm
              rw [ha2] at ha; rw [hb2, hCL]
              exact Relation.ReflTransGen.trans ((hCL _).mp ha)
                (Relation.ReflTransGen.single (Or.inl ⟨eL, heL, Or.inr rfl⟩))
        · cases heq with
          | inl heq' =>
              have ha2 : a = serInR G (G.endpoints eR).1 := (Prod.ext_iff.mp heq').1.symm
              rw [ha2] at ha; exact False.elim (hCR_false _ ha)
          | inr heq' =>
              have ha2 : a = serInR G (G.endpoints eR).2 := (Prod.ext_iff.mp heq').2.symm
              rw [ha2] at ha; exact False.elim (hCR_false _ ha)
      · simp at hf
    exact tpReach_closed C trivial hcl (seriesJoin G).v h
  have hR : tpReach G (sndEdges S) false G.u G.v := by
    by_contra hno
    let C : (seriesJoin G).V → Prop := fun z => match z with
      | Sum.inl 0 => False
      | Sum.inl 1 => False
      | Sum.inl 2 => True
      | Sum.inr (Sum.inl _) => False
      | Sum.inr (Sum.inr x) => tpReach G (sndEdges S) false G.v x
    have hCR : ∀ x : G.V, C (serInR G x) ↔ tpReach G (sndEdges S) false G.v x := by
      intro x
      by_cases h1 : x = G.u
      · subst h1; simp [serInR, C]
        exact fun hrv => hno (tpReach_symm hrv)
      · by_cases h2 : x = G.v
        · subst h2; simp [serInR, G.huv.symm, C]
          exact Relation.ReflTransGen.refl
        · simp [serInR, h1, h2, C]
    have hCL_false : ∀ x : G.V, ¬ C (serInL G x) := by
      intro x
      by_cases h1 : x = G.u
      · subst h1; simp [serInL, C]
      · by_cases h2 : x = G.v
        · subst h2; simp [serInL, G.huv.symm, C]
        · simp [serInL, h1, h2, C]
    have hcl : ∀ a b, C a → tpAdj (seriesJoin G) S false a b → C b := by
      intro a b ha hab
      rcases hab with ⟨e, heS, heq⟩ | ⟨hf, _⟩
      · rcases e with eL | eR
        · cases heq with
          | inl heq' =>
              have ha2 : a = serInL G (G.endpoints eL).1 := (Prod.ext_iff.mp heq').1.symm
              rw [ha2] at ha; exact False.elim (hCL_false _ ha)
          | inr heq' =>
              have ha2 : a = serInL G (G.endpoints eL).2 := (Prod.ext_iff.mp heq').2.symm
              rw [ha2] at ha; exact False.elim (hCL_false _ ha)
        · have heR : eR ∈ sndEdges S := mem_sndEdges.mpr heS
          cases heq with
          | inl heq' =>
              have ha2 : a = serInR G (G.endpoints eR).1 := (Prod.ext_iff.mp heq').1.symm
              have hb2 : b = serInR G (G.endpoints eR).2 := (Prod.ext_iff.mp heq').2.symm
              rw [ha2] at ha; rw [hb2, hCR]
              exact Relation.ReflTransGen.trans ((hCR _).mp ha)
                (Relation.ReflTransGen.single (Or.inl ⟨eR, heR, Or.inl rfl⟩))
          | inr heq' =>
              have ha2 : a = serInR G (G.endpoints eR).2 := (Prod.ext_iff.mp heq').2.symm
              have hb2 : b = serInR G (G.endpoints eR).1 := (Prod.ext_iff.mp heq').1.symm
              rw [ha2] at ha; rw [hb2, hCR]
              exact Relation.ReflTransGen.trans ((hCR _).mp ha)
                (Relation.ReflTransGen.single (Or.inl ⟨eR, heR, Or.inr rfl⟩))
      · simp at hf
    exact tpReach_closed C trivial hcl (seriesJoin G).u (tpReach_symm h)
  exact ⟨hL, hR⟩

/-- Series-join midpoint bottleneck: connecting `serMid G` to `{u, v}` (even with external `{u, v}`)
forces EITHER `S_L` OR `S_R` to connect `G.u` and `G.v`. -/
theorem seriesJoin_mid_reach {G : TwoPoleGraph} {S : Finset (seriesJoin G).E}
    (h : tpReach (seriesJoin G) S true (seriesJoin G).u (serMid G)) :
    tpReach G (fstEdges S) false G.u G.v ∨ tpReach G (sndEdges S) false G.u G.v := by
  by_contra hnone
  rcases not_or.mp hnone with ⟨hnoL, hnoR⟩
  let C : (seriesJoin G).V → Prop := fun z => match z with
    | Sum.inl 0 => False
    | Sum.inl 1 => True
    | Sum.inl 2 => False
    | Sum.inr (Sum.inl x) => tpReach G (fstEdges S) false G.v x
    | Sum.inr (Sum.inr x) => tpReach G (sndEdges S) false G.u x
  have hCL : ∀ x : G.V, C (serInL G x) ↔ tpReach G (fstEdges S) false G.v x := by
    intro x
    by_cases h1 : x = G.u
    · subst h1; simp [serInL, C]
      exact fun hvu => hnoL (tpReach_symm hvu)
    · by_cases h2 : x = G.v
      · subst h2; simp [serInL, G.huv.symm, C]
        exact Relation.ReflTransGen.refl
      · simp [serInL, h1, h2, C]
  have hCR : ∀ x : G.V, C (serInR G x) ↔ tpReach G (sndEdges S) false G.u x := by
    intro x
    by_cases h1 : x = G.u
    · subst h1; simp [serInR, C]
      exact Relation.ReflTransGen.refl
    · by_cases h2 : x = G.v
      · subst h2; simp [serInR, G.huv.symm, C]
        exact hnoR
      · simp [serInR, h1, h2, C]
  have hcl : ∀ a b, C a → tpAdj (seriesJoin G) S true a b → C b := by
    intro a b ha hab
    rcases hab with ⟨e, heS, heq⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · rcases e with eL | eR
      · have heL : eL ∈ fstEdges S := mem_fstEdges.mpr heS
        cases heq with
        | inl heq' =>
            have ha2 : a = serInL G (G.endpoints eL).1 := (Prod.ext_iff.mp heq').1.symm
            have hb2 : b = serInL G (G.endpoints eL).2 := (Prod.ext_iff.mp heq').2.symm
            rw [ha2] at ha; rw [hb2, hCL]
            exact Relation.ReflTransGen.trans ((hCL _).mp ha)
              (Relation.ReflTransGen.single (Or.inl ⟨eL, heL, Or.inl rfl⟩))
        | inr heq' =>
            have ha2 : a = serInL G (G.endpoints eL).2 := (Prod.ext_iff.mp heq').2.symm
            have hb2 : b = serInL G (G.endpoints eL).1 := (Prod.ext_iff.mp heq').1.symm
            rw [ha2] at ha; rw [hb2, hCL]
            exact Relation.ReflTransGen.trans ((hCL _).mp ha)
              (Relation.ReflTransGen.single (Or.inl ⟨eL, heL, Or.inr rfl⟩))
      · have heR : eR ∈ sndEdges S := mem_sndEdges.mpr heS
        cases heq with
        | inl heq' =>
            have ha2 : a = serInR G (G.endpoints eR).1 := (Prod.ext_iff.mp heq').1.symm
            have hb2 : b = serInR G (G.endpoints eR).2 := (Prod.ext_iff.mp heq').2.symm
            rw [ha2] at ha; rw [hb2, hCR]
            exact Relation.ReflTransGen.trans ((hCR _).mp ha)
              (Relation.ReflTransGen.single (Or.inl ⟨eR, heR, Or.inl rfl⟩))
        | inr heq' =>
            have ha2 : a = serInR G (G.endpoints eR).2 := (Prod.ext_iff.mp heq').2.symm
            have hb2 : b = serInR G (G.endpoints eR).1 := (Prod.ext_iff.mp heq').1.symm
            rw [ha2] at ha; rw [hb2, hCR]
            exact Relation.ReflTransGen.trans ((hCR _).mp ha)
              (Relation.ReflTransGen.single (Or.inl ⟨eR, heR, Or.inr rfl⟩))
    · simp [seriesJoin, C] at ha
    · simp [seriesJoin, C] at ha
  exact tpReach_closed C trivial hcl (seriesJoin G).u (tpReach_symm h)

/-- Series-join left restriction lemma (`serInL y`). -/
theorem seriesJoin_restrict_L {G : TwoPoleGraph} {S : Finset (seriesJoin G).E} {extUV : Bool}
    (y : G.V) (h : tpReach (seriesJoin G) S extUV (seriesJoin G).u (serInL G y)) :
    tpReach G (fstEdges S) true G.u y := by
  let C : (seriesJoin G).V → Prop := fun z => match z with
    | Sum.inl 0 => True
    | Sum.inl 1 => True
    | Sum.inl 2 => True
    | Sum.inr (Sum.inl x) => tpReach G (fstEdges S) true G.u x
    | Sum.inr (Sum.inr _) => True
  have hCL : ∀ x : G.V, C (serInL G x) ↔ tpReach G (fstEdges S) true G.u x := by
    intro x
    by_cases h1 : x = G.u
    · subst h1; simp [serInL, C]
      exact Relation.ReflTransGen.refl
    · by_cases h2 : x = G.v
      · subst h2; simp [serInL, G.huv.symm, C]
        exact Relation.ReflTransGen.single (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
      · simp [serInL, h1, h2, C]
  have hR_triv : ∀ z : G.V, C (serInR G z) := fun z => by
    by_cases h1 : z = G.u
    · subst h1; simp [serInR, C]
    · by_cases h2 : z = G.v
      · subst h2; simp [serInR, G.huv.symm, C]
      · simp [serInR, h1, h2, C]
  have hcl : ∀ a b, C a → tpAdj (seriesJoin G) S extUV a b → C b := by
    intro a b ha hab
    rcases hab with ⟨e, heS, heq⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · rcases e with eL | eR
      · have heL : eL ∈ fstEdges S := mem_fstEdges.mpr heS
        cases heq with
        | inl heq' =>
            have ha2 : a = serInL G (G.endpoints eL).1 := (Prod.ext_iff.mp heq').1.symm
            have hb2 : b = serInL G (G.endpoints eL).2 := (Prod.ext_iff.mp heq').2.symm
            rw [ha2] at ha; rw [hb2, hCL]
            exact Relation.ReflTransGen.trans ((hCL _).mp ha)
              (Relation.ReflTransGen.single (Or.inl ⟨eL, heL, Or.inl rfl⟩))
        | inr heq' =>
            have ha2 : a = serInL G (G.endpoints eL).2 := (Prod.ext_iff.mp heq').2.symm
            have hb2 : b = serInL G (G.endpoints eL).1 := (Prod.ext_iff.mp heq').1.symm
            rw [ha2] at ha; rw [hb2, hCL]
            exact Relation.ReflTransGen.trans ((hCL _).mp ha)
              (Relation.ReflTransGen.single (Or.inl ⟨eL, heL, Or.inr rfl⟩))
      · cases heq with
        | inl heq' =>
            have hb2 : b = serInR G (G.endpoints eR).2 := (Prod.ext_iff.mp heq').2.symm
            rw [hb2]; exact hR_triv _
        | inr heq' =>
            have hb2 : b = serInR G (G.endpoints eR).1 := (Prod.ext_iff.mp heq').1.symm
            rw [hb2]; exact hR_triv _
    · simp [seriesJoin, C]
    · simp [seriesJoin, C]
  exact (hCL y).mp (tpReach_closed C trivial hcl (serInL G y) h)

/-- Series-join right restriction lemma (`serInR y`). -/
theorem seriesJoin_restrict_R {G : TwoPoleGraph} {S : Finset (seriesJoin G).E} {extUV : Bool}
    (y : G.V) (h : tpReach (seriesJoin G) S extUV (seriesJoin G).u (serInR G y)) :
    tpReach G (sndEdges S) true G.u y := by
  let C : (seriesJoin G).V → Prop := fun z => match z with
    | Sum.inl 0 => True
    | Sum.inl 1 => True
    | Sum.inl 2 => True
    | Sum.inr (Sum.inl _) => True
    | Sum.inr (Sum.inr x) => tpReach G (sndEdges S) true G.u x
  have hCR : ∀ x : G.V, C (serInR G x) ↔ tpReach G (sndEdges S) true G.u x := by
    intro x
    by_cases h1 : x = G.u
    · subst h1; simp [serInR, C]
      exact Relation.ReflTransGen.refl
    · by_cases h2 : x = G.v
      · subst h2; simp [serInR, G.huv.symm, C]
        exact Relation.ReflTransGen.single (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
      · simp [serInR, h1, h2, C]
  have hL_triv : ∀ z : G.V, C (serInL G z) := fun z => by
    by_cases h1 : z = G.u
    · subst h1; simp [serInL, C]
    · by_cases h2 : z = G.v
      · subst h2; simp [serInL, G.huv.symm, C]
      · simp [serInL, h1, h2, C]
  have hcl : ∀ a b, C a → tpAdj (seriesJoin G) S extUV a b → C b := by
    intro a b ha hab
    rcases hab with ⟨e, heS, heq⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · rcases e with eL | eR
      · cases heq with
        | inl heq' =>
            have hb2 : b = serInL G (G.endpoints eL).2 := (Prod.ext_iff.mp heq').2.symm
            rw [hb2]; exact hL_triv _
        | inr heq' =>
            have hb2 : b = serInL G (G.endpoints eL).1 := (Prod.ext_iff.mp heq').1.symm
            rw [hb2]; exact hL_triv _
      · have heR : eR ∈ sndEdges S := mem_sndEdges.mpr heS
        cases heq with
        | inl heq' =>
            have ha2 : a = serInR G (G.endpoints eR).1 := (Prod.ext_iff.mp heq').1.symm
            have hb2 : b = serInR G (G.endpoints eR).2 := (Prod.ext_iff.mp heq').2.symm
            rw [ha2] at ha; rw [hb2, hCR]
            exact Relation.ReflTransGen.trans ((hCR _).mp ha)
              (Relation.ReflTransGen.single (Or.inl ⟨eR, heR, Or.inl rfl⟩))
        | inr heq' =>
            have ha2 : a = serInR G (G.endpoints eR).2 := (Prod.ext_iff.mp heq').2.symm
            have hb2 : b = serInR G (G.endpoints eR).1 := (Prod.ext_iff.mp heq').1.symm
            rw [ha2] at ha; rw [hb2, hCR]
            exact Relation.ReflTransGen.trans ((hCR _).mp ha)
              (Relation.ReflTransGen.single (Or.inl ⟨eR, heR, Or.inr rfl⟩))
    · simp [seriesJoin, C]
    · simp [seriesJoin, C]
  exact (hCR y).mp (tpReach_closed C trivial hcl (serInR G y) h)

/-- Shortest `u–v` path length lower bound in `diamondGraph h`: any edge set `S` connecting
`u` and `v` in `diamondGraph h` has at least `2^h` edges. -/
theorem diamond_min_uv_edges : ∀ (h : ℕ) (S : Finset (diamondGraph h).E),
    tpReach (diamondGraph h) S false (diamondGraph h).u (diamondGraph h).v →
    2 ^ h ≤ S.card := by
  intro h
  induction h with
  | zero =>
      intro S hreach
      by_cases hne : S.Nonempty
      · exact Finset.Nonempty.card_pos hne
      · have hemp : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        subst hemp
        have hfalse : ∀ y, tpReach d0Graph ∅ false (d0Graph.u) y → y = d0Graph.u := by
          intro y hy
          induction hy with
          | refl => rfl
          | tail _ hab ih =>
              rcases hab with ⟨e, he, _⟩ | ⟨hf, _⟩
              · simp at he
              · simp at hf
        exact False.elim (d0Graph.huv.symm (hfalse _ hreach))
  | succ h ih =>
      intro S hreach
      dsimp only [diamondGraph] at S hreach ⊢
      have hcard := parJoin_edges_card S
      rcases parJoin_uv_reach hreach with hT | hB
      · have hLR := seriesJoin_uv_reach hT
        have h1 := ih (fstEdges (fstEdges S)) hLR.1
        have h2 := ih (sndEdges (fstEdges S)) hLR.2
        calc 2 ^ (h + 1)
            = 2 ^ h + 2 ^ h := by ring
          _ ≤ (fstEdges (fstEdges S)).card + (sndEdges (fstEdges S)).card :=
              Nat.add_le_add h1 h2
          _ = (fstEdges S).card := (seriesJoin_edges_card (fstEdges S)).symm
          _ ≤ (fstEdges S).card + (sndEdges S).card := Nat.le_add_right _ _
          _ = S.card := (parJoin_edges_card S).symm
      · have hLR := seriesJoin_uv_reach hB
        have h1 := ih (fstEdges (sndEdges S)) hLR.1
        have h2 := ih (sndEdges (sndEdges S)) hLR.2
        calc 2 ^ (h + 1)
            = 2 ^ h + 2 ^ h := by ring
          _ ≤ (fstEdges (sndEdges S)).card + (sndEdges (sndEdges S)).card :=
              Nat.add_le_add h1 h2
          _ = (sndEdges S).card := (seriesJoin_edges_card (sndEdges S)).symm
          _ ≤ (fstEdges S).card + (sndEdges S).card := Nat.le_add_left _ _
          _ = S.card := (parJoin_edges_card S).symm

/-- Deterministic irrevocable non-anticipating online Steiner tree strategy on `(G, extUV)`:
maps any ordered terminal sequence `l` to edge set `pick l` monotonically (`pick l ⊆ pick (l ++ [v])`)
such that every revealed terminal `x ∈ l` is connected to `G.u` (and all others in `l`) when
`extUV = true` (or pairwise connected within `l` when `extUV = false`). -/
structure OnlineSteinerStrategy (G : TwoPoleGraph) (extUV : Bool) where
  -- Edge subset chosen after observing terminal sequence `l`.
  pick : List G.V → Finset G.E
  -- Monotone irrevocability across extensions.
  monotone : ∀ l1 l2 : List G.V, l1 <+: l2 → pick l1 ⊆ pick l2
  -- Steiner connectivity invariant on all revealed terminals (connected to `G.u` when `{u, v}` active,
  -- or pairwise connected among revealed terminals).
  connected : ∀ l : List G.V, ∀ x ∈ l, ∀ y ∈ l, tpReach G (pick l) extUV x y
  -- When `extUV = true`, `G.u` is already part of the active component.
  root_conn : extUV = true → ∀ l : List G.V, ∀ x ∈ l, tpReach G (pick l) true G.u x

/-- Edge-map lift lemma for `tpReach`: any graph homomorphism `(φV, φE)` preserves reachability. -/
theorem tpReach_map {G1 G2 : TwoPoleGraph} (φV : G1.V → G2.V) (φE : G1.E → G2.E)
    (hmap : ∀ e : G1.E, G2.endpoints (φE e) = (φV (G1.endpoints e).1, φV (G1.endpoints e).2))
    {S : Finset G1.E} {x y : G1.V} (h : tpReach G1 S false x y) :
    tpReach G2 (S.image φE) false (φV x) (φV y) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih =>
      refine Relation.ReflTransGen.trans ih (Relation.ReflTransGen.single ?_)
      rcases hab with ⟨e, heS, heq | heq⟩ | ⟨hf, _⟩
      · refine Or.inl ⟨φE e, Finset.mem_image_of_mem φE heS, ?_⟩
        rw [hmap e]
        rcases Prod.ext_iff.mp heq with ⟨h1, h2⟩
        exact Or.inl (Prod.ext (congrArg φV h1) (congrArg φV h2))
      · refine Or.inl ⟨φE e, Finset.mem_image_of_mem φE heS, ?_⟩
        rw [hmap e]
        rcases Prod.ext_iff.mp heq with ⟨h1, h2⟩
        exact Or.inr (Prod.ext (congrArg φV h1) (congrArg φV h2))
      · simp at hf

/-- Exact `2^(h + 1)` path-length lower bound in `seriesJoin (diamondGraph h)`. -/
theorem series_min_uv_edges (h : ℕ) (S : Finset (seriesJoin (diamondGraph h)).E)
    (hreach : tpReach (seriesJoin (diamondGraph h)) S false
      (seriesJoin (diamondGraph h)).u (seriesJoin (diamondGraph h)).v) :
    2 ^ (h + 1) ≤ S.card := by
  have hcard := seriesJoin_edges_card S
  have hLR := seriesJoin_uv_reach hreach
  have h1 := diamond_min_uv_edges h (fstEdges S) hLR.1
  have h2 := diamond_min_uv_edges h (sndEdges S) hLR.2
  have hp : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by ring
  omega

/-- Restrict an `OnlineSteinerStrategy` from `parJoin H` (`pref` already containing `u`)
down to the `Top` branch (`extUV = true`). -/
def restrictParT {H : TwoPoleGraph} {extUV : Bool}
    (alg : OnlineSteinerStrategy (parJoin H) extUV) (pref : List (parJoin H).V)
    (hu : (parJoin H).u ∈ pref) : OnlineSteinerStrategy H true where
  pick l := fstEdges (alg.pick (pref ++ l.map (parInT H)))
  monotone l1 l2 hpre := fun e he => by
    refine mem_fstEdges.mpr ?_
    rcases hpre with ⟨t, rfl⟩
    exact alg.monotone _ _ ⟨t.map (parInT H), by simp⟩ (mem_fstEdges.mp he)
  connected l x hx y hy := by
    have hr1 := alg.connected (pref ++ l.map (parInT H)) _ (List.mem_append_left _ hu) _
      (List.mem_append_right _ (List.mem_map_of_mem hx))
    have hr2 := alg.connected (pref ++ l.map (parInT H)) _ (List.mem_append_left _ hu) _
      (List.mem_append_right _ (List.mem_map_of_mem hy))
    exact Relation.ReflTransGen.trans (tpReach_symm (parJoin_restrict_T x hr1))
      (parJoin_restrict_T y hr2)
  root_conn _ l x hx :=
    parJoin_restrict_T x (alg.connected _ _ (List.mem_append_left _ hu) _
      (List.mem_append_right _ (List.mem_map_of_mem hx)))

/-- Restrict an `OnlineSteinerStrategy` from `parJoin H` (`pref` already containing `u`)
down to the `Bot` branch (`extUV = true`). -/
def restrictParB {H : TwoPoleGraph} {extUV : Bool}
    (alg : OnlineSteinerStrategy (parJoin H) extUV) (pref : List (parJoin H).V)
    (hu : (parJoin H).u ∈ pref) : OnlineSteinerStrategy H true where
  pick l := sndEdges (alg.pick (pref ++ l.map (parInB H)))
  monotone l1 l2 hpre := fun e he => by
    refine mem_sndEdges.mpr ?_
    rcases hpre with ⟨t, rfl⟩
    exact alg.monotone _ _ ⟨t.map (parInB H), by simp⟩ (mem_sndEdges.mp he)
  connected l x hx y hy := by
    have hr1 := alg.connected (pref ++ l.map (parInB H)) _ (List.mem_append_left _ hu) _
      (List.mem_append_right _ (List.mem_map_of_mem hx))
    have hr2 := alg.connected (pref ++ l.map (parInB H)) _ (List.mem_append_left _ hu) _
      (List.mem_append_right _ (List.mem_map_of_mem hy))
    exact Relation.ReflTransGen.trans (tpReach_symm (parJoin_restrict_B x hr1))
      (parJoin_restrict_B y hr2)
  root_conn _ l x hx :=
    parJoin_restrict_B x (alg.connected _ _ (List.mem_append_left _ hu) _
      (List.mem_append_right _ (List.mem_map_of_mem hx)))

/-- Restrict an `OnlineSteinerStrategy` on `seriesJoin G` (`extUV = true`) down to `R = G` (`extUV = true`). -/
def restrictSerR {G : TwoPoleGraph}
    (alg : OnlineSteinerStrategy (seriesJoin G) true) (pref : List (seriesJoin G).V) :
    OnlineSteinerStrategy G true where
  pick l := sndEdges (alg.pick (pref ++ l.map (serInR G)))
  monotone l1 l2 hpre := fun e he => by
    refine mem_sndEdges.mpr ?_
    rcases hpre with ⟨t, rfl⟩
    exact alg.monotone _ _ ⟨t.map (serInR G), by simp⟩ (mem_sndEdges.mp he)
  connected l x hx y hy := by
    have hr1 := alg.root_conn rfl (pref ++ l.map (serInR G)) (serInR G x)
      (List.mem_append_right _ (List.mem_map_of_mem hx))
    have hr2 := alg.root_conn rfl (pref ++ l.map (serInR G)) (serInR G y)
      (List.mem_append_right _ (List.mem_map_of_mem hy))
    exact Relation.ReflTransGen.trans (tpReach_symm (seriesJoin_restrict_R x hr1))
      (seriesJoin_restrict_R y hr2)
  root_conn _ l x hx :=
    seriesJoin_restrict_R x (alg.root_conn rfl _ _
      (List.mem_append_right _ (List.mem_map_of_mem hx)))

/-- Restrict an `OnlineSteinerStrategy` on `seriesJoin G` (`extUV = true`) down to `L = G` (`extUV = true`). -/
def restrictSerL {G : TwoPoleGraph}
    (alg : OnlineSteinerStrategy (seriesJoin G) true) (pref : List (seriesJoin G).V) :
    OnlineSteinerStrategy G true where
  pick l := fstEdges (alg.pick (pref ++ l.map (serInL G)))
  monotone l1 l2 hpre := fun e he => by
    refine mem_fstEdges.mpr ?_
    rcases hpre with ⟨t, rfl⟩
    exact alg.monotone _ _ ⟨t.map (serInL G), by simp⟩ (mem_fstEdges.mp he)
  connected l x hx y hy := by
    have hr1 := alg.root_conn rfl (pref ++ l.map (serInL G)) (serInL G x)
      (List.mem_append_right _ (List.mem_map_of_mem hx))
    have hr2 := alg.root_conn rfl (pref ++ l.map (serInL G)) (serInL G y)
      (List.mem_append_right _ (List.mem_map_of_mem hy))
    exact Relation.ReflTransGen.trans (tpReach_symm (seriesJoin_restrict_L x hr1))
      (seriesJoin_restrict_L y hr2)
  root_conn _ l x hx :=
    seriesJoin_restrict_L x (alg.root_conn rfl _ _
      (List.mem_append_right _ (List.mem_map_of_mem hx)))

/-- Half-diamond lower-bound cost `iwHalfCost h = (h + 1) * 2^h` on `seriesJoin (diamondGraph h)`. -/
def iwHalfCost (h : ℕ) : ℕ := (h + 1) * 2 ^ h

/-- **`IW '91` Half-Diamond Game `A` Lower Bound (`iw91_series_game_lb`):**
For EVERY `h : ℕ` and EVERY online strategy `alg : OnlineSteinerStrategy (seriesJoin (diamondGraph h)) true`,
there exists a finite terminal sequence `l` and an optimal `u–v` edge path `optS` inside
`seriesJoin (diamondGraph h)` of cardinality `≤ 2^(h + 1)` reaching `v` and every `x ∈ l` from `u`
such that `iwHalfCost h = (h + 1) * 2^h ≤ (alg.pick l).card`. -/
theorem iw91_series_game_lb : ∀ (h : ℕ)
    (alg : OnlineSteinerStrategy (seriesJoin (diamondGraph h)) true),
    ∃ (l : List (seriesJoin (diamondGraph h)).V) (optS : Finset (seriesJoin (diamondGraph h)).E),
      optS.card ≤ 2 ^ (h + 1) ∧
      tpReach (seriesJoin (diamondGraph h)) optS false
        (seriesJoin (diamondGraph h)).u (seriesJoin (diamondGraph h)).v ∧
      (∀ x ∈ l, tpReach (seriesJoin (diamondGraph h)) optS false
        (seriesJoin (diamondGraph h)).u x) ∧
      iwHalfCost h ≤ (alg.pick l).card := by
  have hL_reach : ∀ {H : TwoPoleGraph} {S : Finset H.E} {x : H.V},
      tpReach H S false H.u x →
      tpReach (seriesJoin H) (S.image Sum.inl) false (seriesJoin H).u (serInL H x) := by
    intro H S x hrx
    have hu : (seriesJoin H).u = serInL H H.u := by simp [seriesJoin, serInL]
    rw [hu]
    exact tpReach_map (serInL H) Sum.inl (fun _ => rfl) hrx
  have hR_reach : ∀ {H : TwoPoleGraph} {S : Finset H.E} {x : H.V},
      tpReach H S false H.u x →
      tpReach (seriesJoin H) (S.image Sum.inr) false (serMid H) (serInR H x) := by
    intro H S x hrx
    have hu : serMid H = serInR H H.u := by simp [seriesJoin, serMid, serInR]
    rw [hu]
    exact tpReach_map (serInR H) Sum.inr (fun _ => rfl) hrx
  have hT_reach : ∀ {H : TwoPoleGraph} {S : Finset H.E} {x : H.V},
      tpReach H S false H.u x →
      tpReach (parJoin H) (S.image Sum.inl) false (parJoin H).u (parInT H x) := by
    intro H S x hrx
    have hu : (parJoin H).u = parInT H H.u := by simp [parJoin, parInT]
    rw [hu]
    exact tpReach_map (parInT H) Sum.inl (fun _ => rfl) hrx
  have hB_reach : ∀ {H : TwoPoleGraph} {S : Finset H.E} {x : H.V},
      tpReach H S false H.u x →
      tpReach (parJoin H) (S.image Sum.inr) false (parJoin H).u (parInB H x) := by
    intro H S x hrx
    have hu : (parJoin H).u = parInB H H.u := by simp [parJoin, parInB]
    rw [hu]
    exact tpReach_map (parInB H) Sum.inr (fun _ => rfl) hrx
  have tpReach_mono : ∀ {G : TwoPoleGraph} {S1 S2 : Finset G.E} {x y : G.V},
      S1 ⊆ S2 → tpReach G S1 false x y → tpReach G S2 false x y := by
    intro G S1 S2 x y hsub h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hab ih =>
        refine Relation.ReflTransGen.trans ih (Relation.ReflTransGen.single ?_)
        rcases hab with ⟨e, he, hd⟩ | ⟨hf, _⟩
        · exact Or.inl ⟨e, hsub he, hd⟩
        · simp at hf
  intro h
  induction h with
  | zero =>
      intro alg
      let G := seriesJoin (diamondGraph 0)
      let l : List (seriesJoin (diamondGraph 0)).V := [serMid (diamondGraph 0)]
      let e0 : (diamondGraph 0).E := (0 : Fin 1)
      let optS : Finset (seriesJoin (diamondGraph 0)).E := {Sum.inl e0, Sum.inr e0}
      have hreach_m := alg.root_conn rfl l (serMid (diamondGraph 0)) (List.mem_singleton_self _)
      have hmid := seriesJoin_mid_reach hreach_m
      have hcost1 : 1 ≤ (alg.pick l).card := by
        have hcard := seriesJoin_edges_card (alg.pick l)
        rcases hmid with hL | hR
        · have := diamond_min_uv_edges 0 (fstEdges (alg.pick l)) hL; omega
        · have := diamond_min_uv_edges 0 (sndEdges (alg.pick l)) hR; omega
      have hopt_card : optS.card ≤ 2 := by
        have hs : ({Sum.inr e0} : Finset (seriesJoin (diamondGraph 0)).E).card = 1 :=
          Finset.card_singleton _
        exact le_trans (Finset.card_insert_le _ _) (hs ▸ le_rfl)
      have hopt_uv : tpReach G optS false G.u G.v := by
        have h1 : tpAdj G optS false G.u (serMid (diamondGraph 0)) :=
          Or.inl ⟨Sum.inl e0, Finset.mem_insert_self _ _, Or.inl rfl⟩
        have h2 : tpAdj G optS false (serMid (diamondGraph 0)) G.v :=
          Or.inl ⟨Sum.inr e0, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), Or.inl rfl⟩
        exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single h1)
          (Relation.ReflTransGen.single h2)
      refine ⟨l, optS, hopt_card, hopt_uv, fun x hx => ?_, ?_⟩
      · obtain rfl := List.mem_singleton.mp hx
        exact Relation.ReflTransGen.single
          (Or.inl ⟨Sum.inl e0, Finset.mem_insert_self _ _, Or.inl rfl⟩)
      · dsimp [iwHalfCost]; exact hcost1
  | succ h ih =>
      intro alg
      dsimp only [diamondGraph] at alg ⊢
      let Dh := diamondGraph h
      let H := seriesJoin Dh
      let D := parJoin H
      let G := seriesJoin D
      let S1 := alg.pick [serMid D]
      have hreach_m := alg.root_conn rfl [serMid D] (serMid D) (List.mem_singleton_self _)
      have hmid := seriesJoin_mid_reach hreach_m
      -- Build a helper that reduces any `(branchOnLeft : Bool)` once a `2^(h+1)` hit is known.
      have hsub_step : ∀ (onLeft useTop : Bool)
          (hfix : 2 ^ (h + 1) ≤ (if onLeft then
              if useTop then (fstEdges (fstEdges S1)).card else (sndEdges (fstEdges S1)).card
            else
              if useTop then (fstEdges (sndEdges S1)).card else (sndEdges (sndEdges S1)).card)),
          ∃ (l : List G.V) (optS : Finset G.E),
            optS.card ≤ 2 ^ (h + 2) ∧ tpReach G optS false G.u G.v ∧
            (∀ x ∈ l, tpReach G optS false G.u x) ∧ iwHalfCost (h + 1) ≤ (alg.pick l).card := by
        intro onLeft useTop hfix
        by_cases hL : onLeft = true
        · subst hL
          let algL : OnlineSteinerStrategy D true := restrictSerL alg [serMid D]
          by_cases hT : useTop = true
          · subst hT
            -- Left-Top already hit `≥ 2^(h+1)`. Play `ih` on Left-Bot and `ih` on Right-Top.
            let algLB := restrictParB algL [D.u] (List.mem_singleton_self _)
            rcases ih algLB with ⟨lB, optLB, hoptLB_c, hoptLB_uv, hoptLB_x, hcostLB⟩
            let prefB : List G.V := [serMid D] ++ ([D.u] ++ lB.map (parInB H)).map (serInL D)
            let algRT := restrictParT (restrictSerR alg prefB) [D.u] (List.mem_singleton_self _)
            rcases ih algRT with ⟨lR, optRT, hoptRT_c, hoptRT_uv, hoptRT_x, hcostRT⟩
            let lFin : List G.V := prefB ++ ([D.u] ++ lR.map (parInT H)).map (serInR D)
            let optL : Finset D.E := optLB.image Sum.inr
            let optR : Finset D.E := optRT.image Sum.inl
            let optS : Finset G.E := (optL.image Sum.inl) ∪ (optR.image Sum.inr)
            have hpre1 : [serMid D] <+: lFin := ⟨([D.u] ++ lB.map (parInB H)).map (serInL D) ++
              ([D.u] ++ lR.map (parInT H)).map (serInR D), by simp [lFin, prefB]⟩
            have hpre2 : prefB ++ ([D.u] ++ lR.map (parInT H)).map (serInR D) = lFin := rfl
            have hpre3 : ([serMid D] ++ ([D.u] ++ lB.map (parInB H)).map (serInL D)) <+: lFin :=
              ⟨([D.u] ++ lR.map (parInT H)).map (serInR D), by simp [lFin, prefB]⟩
            have h1 : 2 ^ (h + 1) ≤ (fstEdges (fstEdges (alg.pick lFin))).card := by
              refine le_trans (by simpa using hfix) (Finset.card_le_card fun e he => ?_)
              exact mem_fstEdges.mpr (mem_fstEdges.mpr
                (alg.monotone _ _ hpre1 (mem_fstEdges.mp (mem_fstEdges.mp he))))
            have h2 : iwHalfCost h ≤ (sndEdges (fstEdges (alg.pick lFin))).card := by
              refine le_trans hcostLB (Finset.card_le_card fun e he => ?_)
              exact mem_sndEdges.mpr (mem_fstEdges.mpr
                (alg.monotone _ _ hpre3 (mem_fstEdges.mp (mem_sndEdges.mp he))))
            have h3 : iwHalfCost h ≤ (fstEdges (sndEdges (alg.pick lFin))).card := by
              exact hcostRT
            have hcost_fin : iwHalfCost (h + 1) ≤ (alg.pick lFin).card := by
              have hL_sum : (fstEdges (fstEdges (alg.pick lFin))).card +
                  (sndEdges (fstEdges (alg.pick lFin))).card =
                  (fstEdges (alg.pick lFin)).card :=
                (parJoin_edges_card (fstEdges (alg.pick lFin))).symm
              have hR_sum : (fstEdges (sndEdges (alg.pick lFin))).card +
                  (sndEdges (sndEdges (alg.pick lFin))).card =
                  (sndEdges (alg.pick lFin)).card :=
                (parJoin_edges_card (sndEdges (alg.pick lFin))).symm
              have hAll : (fstEdges (alg.pick lFin)).card + (sndEdges (alg.pick lFin)).card =
                  (alg.pick lFin).card := (seriesJoin_edges_card (alg.pick lFin)).symm
              have hid : iwHalfCost (h + 1) = 2 ^ (h + 1) + iwHalfCost h + iwHalfCost h := by
                unfold iwHalfCost; rw [pow_succ']; ring
              calc iwHalfCost (h + 1)
                  = 2 ^ (h + 1) + iwHalfCost h + iwHalfCost h := hid
                _ ≤ ((fstEdges (fstEdges (alg.pick lFin))).card +
                      (sndEdges (fstEdges (alg.pick lFin))).card) +
                      (fstEdges (sndEdges (alg.pick lFin))).card :=
                    Nat.add_le_add (Nat.add_le_add h1 h2) h3
                _ = (fstEdges (alg.pick lFin)).card +
                      (fstEdges (sndEdges (alg.pick lFin))).card :=
                    congrArg (· + (fstEdges (sndEdges (alg.pick lFin))).card) hL_sum
                _ ≤ (fstEdges (alg.pick lFin)).card +
                      ((fstEdges (sndEdges (alg.pick lFin))).card +
                        (sndEdges (sndEdges (alg.pick lFin))).card) :=
                    Nat.add_le_add_left (Nat.le_add_right _ _) _
                _ = (fstEdges (alg.pick lFin)).card + (sndEdges (alg.pick lFin)).card :=
                    congrArg ((fstEdges (alg.pick lFin)).card + ·) hR_sum
                _ = (alg.pick lFin).card := hAll
            have hopt_card : optS.card ≤ 2 ^ (h + 2) := by
              have hcL : (optL.image (Sum.inl : D.E → G.E)).card ≤ 2 ^ (h + 1) :=
                le_trans Finset.card_image_le (le_trans Finset.card_image_le hoptLB_c)
              have hcR : (optR.image (Sum.inr : D.E → G.E)).card ≤ 2 ^ (h + 1) :=
                le_trans Finset.card_image_le (le_trans Finset.card_image_le hoptRT_c)
              have hp : 2 ^ (h + 1) + 2 ^ (h + 1) = 2 ^ (h + 2) := by ring
              have hU : optS.card ≤
                  (optL.image (Sum.inl : D.E → G.E)).card +
                  (optR.image (Sum.inr : D.E → G.E)).card :=
                Finset.card_union_le _ _
              exact le_trans hU (le_trans (Nat.add_le_add hcL hcR) hp.le)
            have hL_um : tpReach G (optL.image Sum.inl) false G.u (serMid D) := by
              have hBm := hB_reach hoptLB_uv
              have hBv : parInB H H.v = D.v := by simp [parInB, D, parJoin, H.huv.symm]
              rw [hBv] at hBm
              have hLm := hL_reach hBm
              have hmid_eq : serInL D D.v = serMid D := by
                simp [seriesJoin, serInL, serMid, D.huv.symm]
              rwa [hmid_eq] at hLm
            have hR_mv : tpReach G (optR.image Sum.inr) false (serMid D) G.v := by
              have hTm := hT_reach hoptRT_uv
              have hTv : parInT H H.v = D.v := by simp [parInT, D, parJoin, H.huv.symm]
              rw [hTv] at hTm
              have hRm := hR_reach hTm
              have hv_eq : serInR D D.v = G.v := by simp [serInR, G, seriesJoin, D.huv.symm]
              rwa [hv_eq] at hRm
            have hopt_uv : tpReach G optS false G.u G.v :=
              Relation.ReflTransGen.trans (tpReach_mono Finset.subset_union_left hL_um)
                (tpReach_mono Finset.subset_union_right hR_mv)
            refine ⟨lFin, optS, hopt_card, hopt_uv, fun x hx => ?_, hcost_fin⟩
            simp only [lFin, prefB, List.mem_append, List.mem_cons, List.mem_map,
              List.not_mem_nil, or_false] at hx
            rcases hx with ((rfl | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩)
            · exact tpReach_mono Finset.subset_union_left hL_um
            · rcases hy with rfl | ⟨z, hz, rfl⟩
              · have : serInL D D.u = G.u := by simp [serInL, G, seriesJoin]
                rw [this]; exact Relation.ReflTransGen.refl
              · exact tpReach_mono Finset.subset_union_left (hL_reach (hB_reach (hoptLB_x z hz)))
            · rcases hy with rfl | ⟨z, hz, rfl⟩
              · have : serInR D D.u = serMid D := by simp [seriesJoin, serInR, serMid]
                rw [this]; exact tpReach_mono Finset.subset_union_left hL_um
              · exact Relation.ReflTransGen.trans (tpReach_mono Finset.subset_union_left hL_um)
                  (tpReach_mono Finset.subset_union_right (hR_reach (hT_reach (hoptRT_x z hz))))
          · -- `useTop = false`: Left-Bot already hit `≥ 2^(h+1)`. Play `ih` on Left-Top and Right-Top.
            let algLT := restrictParT algL [D.u] (List.mem_singleton_self _)
            rcases ih algLT with ⟨lT, optLT, hoptLT_c, hoptLT_uv, hoptLT_x, hcostLT⟩
            let prefT : List G.V := [serMid D] ++ ([D.u] ++ lT.map (parInT H)).map (serInL D)
            let algRT := restrictParT (restrictSerR alg prefT) [D.u] (List.mem_singleton_self _)
            rcases ih algRT with ⟨lR, optRT, hoptRT_c, hoptRT_uv, hoptRT_x, hcostRT⟩
            let lFin : List G.V := prefT ++ ([D.u] ++ lR.map (parInT H)).map (serInR D)
            let optL : Finset D.E := optLT.image Sum.inl
            let optR : Finset D.E := optRT.image Sum.inl
            let optS : Finset G.E := (optL.image Sum.inl) ∪ (optR.image Sum.inr)
            have hpre1 : [serMid D] <+: lFin := ⟨([D.u] ++ lT.map (parInT H)).map (serInL D) ++
              ([D.u] ++ lR.map (parInT H)).map (serInR D), by simp [lFin, prefT]⟩
            have hpre2 : prefT ++ ([D.u] ++ lR.map (parInT H)).map (serInR D) = lFin := rfl
            have hpre3 : ([serMid D] ++ ([D.u] ++ lT.map (parInT H)).map (serInL D)) <+: lFin :=
              ⟨([D.u] ++ lR.map (parInT H)).map (serInR D), by simp [lFin, prefT]⟩
            have h1 : 2 ^ (h + 1) ≤ (sndEdges (fstEdges (alg.pick lFin))).card := by
              refine le_trans (by simpa [hT] using hfix) (Finset.card_le_card fun e he => ?_)
              exact mem_sndEdges.mpr (mem_fstEdges.mpr
                (alg.monotone _ _ hpre1 (mem_fstEdges.mp (mem_sndEdges.mp he))))
            have h2 : iwHalfCost h ≤ (fstEdges (fstEdges (alg.pick lFin))).card := by
              refine le_trans hcostLT (Finset.card_le_card fun e he => ?_)
              exact mem_fstEdges.mpr (mem_fstEdges.mpr
                (alg.monotone _ _ hpre3 (mem_fstEdges.mp (mem_fstEdges.mp he))))
            have h3 : iwHalfCost h ≤ (fstEdges (sndEdges (alg.pick lFin))).card := by
              exact hcostRT
            have hcost_fin : iwHalfCost (h + 1) ≤ (alg.pick lFin).card := by
              have hL_sum : (fstEdges (fstEdges (alg.pick lFin))).card +
                  (sndEdges (fstEdges (alg.pick lFin))).card =
                  (fstEdges (alg.pick lFin)).card :=
                (parJoin_edges_card (fstEdges (alg.pick lFin))).symm
              have hR_sum : (fstEdges (sndEdges (alg.pick lFin))).card +
                  (sndEdges (sndEdges (alg.pick lFin))).card =
                  (sndEdges (alg.pick lFin)).card :=
                (parJoin_edges_card (sndEdges (alg.pick lFin))).symm
              have hAll : (fstEdges (alg.pick lFin)).card + (sndEdges (alg.pick lFin)).card =
                  (alg.pick lFin).card := (seriesJoin_edges_card (alg.pick lFin)).symm
              have hid : iwHalfCost (h + 1) = iwHalfCost h + 2 ^ (h + 1) + iwHalfCost h := by
                unfold iwHalfCost; rw [pow_succ']; ring
              calc iwHalfCost (h + 1)
                  = iwHalfCost h + 2 ^ (h + 1) + iwHalfCost h := hid
                _ ≤ ((fstEdges (fstEdges (alg.pick lFin))).card +
                      (sndEdges (fstEdges (alg.pick lFin))).card) +
                      (fstEdges (sndEdges (alg.pick lFin))).card :=
                    Nat.add_le_add (Nat.add_le_add h2 h1) h3
                _ = (fstEdges (alg.pick lFin)).card +
                      (fstEdges (sndEdges (alg.pick lFin))).card :=
                    congrArg (· + (fstEdges (sndEdges (alg.pick lFin))).card) hL_sum
                _ ≤ (fstEdges (alg.pick lFin)).card +
                      ((fstEdges (sndEdges (alg.pick lFin))).card +
                        (sndEdges (sndEdges (alg.pick lFin))).card) :=
                    Nat.add_le_add_left (Nat.le_add_right _ _) _
                _ = (fstEdges (alg.pick lFin)).card + (sndEdges (alg.pick lFin)).card :=
                    congrArg ((fstEdges (alg.pick lFin)).card + ·) hR_sum
                _ = (alg.pick lFin).card := hAll
            have hopt_card : optS.card ≤ 2 ^ (h + 2) := by
              have hcL : (optL.image (Sum.inl : D.E → G.E)).card ≤ 2 ^ (h + 1) :=
                le_trans Finset.card_image_le (le_trans Finset.card_image_le hoptLT_c)
              have hcR : (optR.image (Sum.inr : D.E → G.E)).card ≤ 2 ^ (h + 1) :=
                le_trans Finset.card_image_le (le_trans Finset.card_image_le hoptRT_c)
              have hp : 2 ^ (h + 1) + 2 ^ (h + 1) = 2 ^ (h + 2) := by ring
              have hU : optS.card ≤
                  (optL.image (Sum.inl : D.E → G.E)).card +
                  (optR.image (Sum.inr : D.E → G.E)).card :=
                Finset.card_union_le _ _
              exact le_trans hU (le_trans (Nat.add_le_add hcL hcR) hp.le)
            have hL_um : tpReach G (optL.image Sum.inl) false G.u (serMid D) := by
              have hTm := hT_reach hoptLT_uv
              have hTv : parInT H H.v = D.v := by simp [parInT, D, parJoin, H.huv.symm]
              rw [hTv] at hTm
              have hLm := hL_reach hTm
              have hmid_eq : serInL D D.v = serMid D := by
                simp [seriesJoin, serInL, serMid, D.huv.symm]
              rwa [hmid_eq] at hLm
            have hR_mv : tpReach G (optR.image Sum.inr) false (serMid D) G.v := by
              have hTm := hT_reach hoptRT_uv
              have hTv : parInT H H.v = D.v := by simp [parInT, D, parJoin, H.huv.symm]
              rw [hTv] at hTm
              have hRm := hR_reach hTm
              have hv_eq : serInR D D.v = G.v := by simp [serInR, G, seriesJoin, D.huv.symm]
              rwa [hv_eq] at hRm
            have hopt_uv : tpReach G optS false G.u G.v :=
              Relation.ReflTransGen.trans (tpReach_mono Finset.subset_union_left hL_um)
                (tpReach_mono Finset.subset_union_right hR_mv)
            refine ⟨lFin, optS, hopt_card, hopt_uv, fun x hx => ?_, hcost_fin⟩
            simp only [lFin, prefT, List.mem_append, List.mem_cons, List.mem_map,
              List.not_mem_nil, or_false] at hx
            rcases hx with ((rfl | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩)
            · exact tpReach_mono Finset.subset_union_left hL_um
            · rcases hy with rfl | ⟨z, hz, rfl⟩
              · have : serInL D D.u = G.u := by simp [serInL, G, seriesJoin]
                rw [this]; exact Relation.ReflTransGen.refl
              · exact tpReach_mono Finset.subset_union_left (hL_reach (hT_reach (hoptLT_x z hz)))
            · rcases hy with rfl | ⟨z, hz, rfl⟩
              · have : serInR D D.u = serMid D := by simp [seriesJoin, serInR, serMid]
                rw [this]; exact tpReach_mono Finset.subset_union_left hL_um
              · exact Relation.ReflTransGen.trans (tpReach_mono Finset.subset_union_left hL_um)
                  (tpReach_mono Finset.subset_union_right (hR_reach (hT_reach (hoptRT_x z hz))))
        · -- `onLeft = false`: Right branch already hit `≥ 2^(h+1)`. Play `ih` on the OTHER half
          -- of Right and `ih` on Left-Top.
          have hLf : onLeft = false := Bool.eq_false_iff.mpr hL
          subst hLf
          let algR : OnlineSteinerStrategy D true := restrictSerR alg [serMid D]
          by_cases hT : useTop = true
          · subst hT
            let algRB := restrictParB algR [D.u] (List.mem_singleton_self _)
            rcases ih algRB with ⟨lB, optRB, hoptRB_c, hoptRB_uv, hoptRB_x, hcostRB⟩
            let prefB : List G.V := [serMid D] ++ ([D.u] ++ lB.map (parInB H)).map (serInR D)
            let algLT := restrictParT (restrictSerL alg prefB) [D.u] (List.mem_singleton_self _)
            rcases ih algLT with ⟨lL, optLT, hoptLT_c, hoptLT_uv, hoptLT_x, hcostLT⟩
            let lFin : List G.V := prefB ++ ([D.u] ++ lL.map (parInT H)).map (serInL D)
            let optL : Finset D.E := optLT.image Sum.inl
            let optR : Finset D.E := optRB.image Sum.inr
            let optS : Finset G.E := (optL.image Sum.inl) ∪ (optR.image Sum.inr)
            have hpre1 : [serMid D] <+: lFin := ⟨([D.u] ++ lB.map (parInB H)).map (serInR D) ++
              ([D.u] ++ lL.map (parInT H)).map (serInL D), by simp [lFin, prefB]⟩
            have hpre2 : prefB ++ ([D.u] ++ lL.map (parInT H)).map (serInL D) = lFin := rfl
            have hpre3 : ([serMid D] ++ ([D.u] ++ lB.map (parInB H)).map (serInR D)) <+: lFin :=
              ⟨([D.u] ++ lL.map (parInT H)).map (serInL D), by simp [lFin, prefB]⟩
            have h1 : 2 ^ (h + 1) ≤ (fstEdges (sndEdges (alg.pick lFin))).card := by
              refine le_trans (by simpa using hfix) (Finset.card_le_card fun e he => ?_)
              exact mem_fstEdges.mpr (mem_sndEdges.mpr
                (alg.monotone _ _ hpre1 (mem_sndEdges.mp (mem_fstEdges.mp he))))
            have h2 : iwHalfCost h ≤ (sndEdges (sndEdges (alg.pick lFin))).card := by
              refine le_trans hcostRB (Finset.card_le_card fun e he => ?_)
              exact mem_sndEdges.mpr (mem_sndEdges.mpr
                (alg.monotone _ _ hpre3 (mem_sndEdges.mp (mem_sndEdges.mp he))))
            have h3 : iwHalfCost h ≤ (fstEdges (fstEdges (alg.pick lFin))).card := by
              exact hcostLT
            have hcost_fin : iwHalfCost (h + 1) ≤ (alg.pick lFin).card := by
              have hL_sum : (fstEdges (fstEdges (alg.pick lFin))).card +
                  (sndEdges (fstEdges (alg.pick lFin))).card =
                  (fstEdges (alg.pick lFin)).card :=
                (parJoin_edges_card (fstEdges (alg.pick lFin))).symm
              have hR_sum : (fstEdges (sndEdges (alg.pick lFin))).card +
                  (sndEdges (sndEdges (alg.pick lFin))).card =
                  (sndEdges (alg.pick lFin)).card :=
                (parJoin_edges_card (sndEdges (alg.pick lFin))).symm
              have hAll : (fstEdges (alg.pick lFin)).card + (sndEdges (alg.pick lFin)).card =
                  (alg.pick lFin).card := (seriesJoin_edges_card (alg.pick lFin)).symm
              have hid : iwHalfCost (h + 1) = iwHalfCost h + (2 ^ (h + 1) + iwHalfCost h) := by
                unfold iwHalfCost; rw [pow_succ']; ring
              calc iwHalfCost (h + 1)
                  = iwHalfCost h + (2 ^ (h + 1) + iwHalfCost h) := hid
                _ ≤ (fstEdges (fstEdges (alg.pick lFin))).card +
                      ((fstEdges (sndEdges (alg.pick lFin))).card +
                        (sndEdges (sndEdges (alg.pick lFin))).card) :=
                    Nat.add_le_add h3 (Nat.add_le_add h1 h2)
                _ = (fstEdges (fstEdges (alg.pick lFin))).card +
                      (sndEdges (alg.pick lFin)).card :=
                    congrArg ((fstEdges (fstEdges (alg.pick lFin))).card + ·) hR_sum
                _ ≤ ((fstEdges (fstEdges (alg.pick lFin))).card +
                        (sndEdges (fstEdges (alg.pick lFin))).card) +
                      (sndEdges (alg.pick lFin)).card :=
                    Nat.add_le_add_right (Nat.le_add_right _ _) _
                _ = (fstEdges (alg.pick lFin)).card + (sndEdges (alg.pick lFin)).card :=
                    congrArg (· + (sndEdges (alg.pick lFin)).card) hL_sum
                _ = (alg.pick lFin).card := hAll
            have hopt_card : optS.card ≤ 2 ^ (h + 2) := by
              have hcL : (optL.image (Sum.inl : D.E → G.E)).card ≤ 2 ^ (h + 1) :=
                le_trans Finset.card_image_le (le_trans Finset.card_image_le hoptLT_c)
              have hcR : (optR.image (Sum.inr : D.E → G.E)).card ≤ 2 ^ (h + 1) :=
                le_trans Finset.card_image_le (le_trans Finset.card_image_le hoptRB_c)
              have hp : 2 ^ (h + 1) + 2 ^ (h + 1) = 2 ^ (h + 2) := by ring
              have hU : optS.card ≤
                  (optL.image (Sum.inl : D.E → G.E)).card +
                  (optR.image (Sum.inr : D.E → G.E)).card :=
                Finset.card_union_le _ _
              exact le_trans hU (le_trans (Nat.add_le_add hcL hcR) hp.le)
            have hL_um : tpReach G (optL.image Sum.inl) false G.u (serMid D) := by
              have hTm := hT_reach hoptLT_uv
              have hTv : parInT H H.v = D.v := by simp [parInT, D, parJoin, H.huv.symm]
              rw [hTv] at hTm
              have hLm := hL_reach hTm
              have hmid_eq : serInL D D.v = serMid D := by
                simp [seriesJoin, serInL, serMid, D.huv.symm]
              rwa [hmid_eq] at hLm
            have hR_mv : tpReach G (optR.image Sum.inr) false (serMid D) G.v := by
              have hBm := hB_reach hoptRB_uv
              have hBv : parInB H H.v = D.v := by simp [parInB, D, parJoin, H.huv.symm]
              rw [hBv] at hBm
              have hRm := hR_reach hBm
              have hv_eq : serInR D D.v = G.v := by simp [serInR, G, seriesJoin, D.huv.symm]
              rwa [hv_eq] at hRm
            have hopt_uv : tpReach G optS false G.u G.v :=
              Relation.ReflTransGen.trans (tpReach_mono Finset.subset_union_left hL_um)
                (tpReach_mono Finset.subset_union_right hR_mv)
            refine ⟨lFin, optS, hopt_card, hopt_uv, fun x hx => ?_, hcost_fin⟩
            simp only [lFin, prefB, List.mem_append, List.mem_cons, List.mem_map,
              List.not_mem_nil, or_false] at hx
            rcases hx with ((rfl | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩)
            · exact tpReach_mono Finset.subset_union_left hL_um
            · rcases hy with rfl | ⟨z, hz, rfl⟩
              · have : serInR D D.u = serMid D := by simp [seriesJoin, serInR, serMid]
                rw [this]; exact tpReach_mono Finset.subset_union_left hL_um
              · exact Relation.ReflTransGen.trans (tpReach_mono Finset.subset_union_left hL_um)
                  (tpReach_mono Finset.subset_union_right (hR_reach (hB_reach (hoptRB_x z hz))))
            · rcases hy with rfl | ⟨z, hz, rfl⟩
              · have : serInL D D.u = G.u := by simp [serInL, G, seriesJoin]
                rw [this]; exact Relation.ReflTransGen.refl
              · exact tpReach_mono Finset.subset_union_left (hL_reach (hT_reach (hoptLT_x z hz)))
          · have hTf : useTop = false := Bool.eq_false_iff.mpr hT
            subst hTf
            let algRT := restrictParT algR [D.u] (List.mem_singleton_self _)
            rcases ih algRT with ⟨lT, optRT, hoptRT_c, hoptRT_uv, hoptRT_x, hcostRT⟩
            let prefT : List G.V := [serMid D] ++ ([D.u] ++ lT.map (parInT H)).map (serInR D)
            let algLT := restrictParT (restrictSerL alg prefT) [D.u] (List.mem_singleton_self _)
            rcases ih algLT with ⟨lL, optLT, hoptLT_c, hoptLT_uv, hoptLT_x, hcostLT⟩
            let lFin : List G.V := prefT ++ ([D.u] ++ lL.map (parInT H)).map (serInL D)
            let optL : Finset D.E := optLT.image Sum.inl
            let optR : Finset D.E := optRT.image Sum.inl
            let optS : Finset G.E := (optL.image Sum.inl) ∪ (optR.image Sum.inr)
            have hpre1 : [serMid D] <+: lFin := ⟨([D.u] ++ lT.map (parInT H)).map (serInR D) ++
              ([D.u] ++ lL.map (parInT H)).map (serInL D), by simp [lFin, prefT]⟩
            have hpre2 : prefT ++ ([D.u] ++ lL.map (parInT H)).map (serInL D) = lFin := rfl
            have hpre3 : ([serMid D] ++ ([D.u] ++ lT.map (parInT H)).map (serInR D)) <+: lFin :=
              ⟨([D.u] ++ lL.map (parInT H)).map (serInL D), by simp [lFin, prefT]⟩
            have h1 : 2 ^ (h + 1) ≤ (sndEdges (sndEdges (alg.pick lFin))).card := by
              refine le_trans (by simpa using hfix) (Finset.card_le_card fun e he => ?_)
              exact mem_sndEdges.mpr (mem_sndEdges.mpr
                (alg.monotone _ _ hpre1 (mem_sndEdges.mp (mem_sndEdges.mp he))))
            have h2 : iwHalfCost h ≤ (fstEdges (sndEdges (alg.pick lFin))).card := by
              refine le_trans hcostRT (Finset.card_le_card fun e he => ?_)
              exact mem_fstEdges.mpr (mem_sndEdges.mpr
                (alg.monotone _ _ hpre3 (mem_sndEdges.mp (mem_fstEdges.mp he))))
            have h3 : iwHalfCost h ≤ (fstEdges (fstEdges (alg.pick lFin))).card := by
              exact hcostLT
            have hcost_fin : iwHalfCost (h + 1) ≤ (alg.pick lFin).card := by
              have hL_sum : (fstEdges (fstEdges (alg.pick lFin))).card +
                  (sndEdges (fstEdges (alg.pick lFin))).card =
                  (fstEdges (alg.pick lFin)).card :=
                (parJoin_edges_card (fstEdges (alg.pick lFin))).symm
              have hR_sum : (fstEdges (sndEdges (alg.pick lFin))).card +
                  (sndEdges (sndEdges (alg.pick lFin))).card =
                  (sndEdges (alg.pick lFin)).card :=
                (parJoin_edges_card (sndEdges (alg.pick lFin))).symm
              have hAll : (fstEdges (alg.pick lFin)).card + (sndEdges (alg.pick lFin)).card =
                  (alg.pick lFin).card := (seriesJoin_edges_card (alg.pick lFin)).symm
              have hid : iwHalfCost (h + 1) = iwHalfCost h + (iwHalfCost h + 2 ^ (h + 1)) := by
                unfold iwHalfCost; rw [pow_succ']; ring
              calc iwHalfCost (h + 1)
                  = iwHalfCost h + (iwHalfCost h + 2 ^ (h + 1)) := hid
                _ ≤ (fstEdges (fstEdges (alg.pick lFin))).card +
                      ((fstEdges (sndEdges (alg.pick lFin))).card +
                        (sndEdges (sndEdges (alg.pick lFin))).card) :=
                    Nat.add_le_add h3 (Nat.add_le_add h2 h1)
                _ = (fstEdges (fstEdges (alg.pick lFin))).card +
                      (sndEdges (alg.pick lFin)).card :=
                    congrArg ((fstEdges (fstEdges (alg.pick lFin))).card + ·) hR_sum
                _ ≤ ((fstEdges (fstEdges (alg.pick lFin))).card +
                        (sndEdges (fstEdges (alg.pick lFin))).card) +
                      (sndEdges (alg.pick lFin)).card :=
                    Nat.add_le_add_right (Nat.le_add_right _ _) _
                _ = (fstEdges (alg.pick lFin)).card + (sndEdges (alg.pick lFin)).card :=
                    congrArg (· + (sndEdges (alg.pick lFin)).card) hL_sum
                _ = (alg.pick lFin).card := hAll
            have hopt_card : optS.card ≤ 2 ^ (h + 2) := by
              have hcL : (optL.image (Sum.inl : D.E → G.E)).card ≤ 2 ^ (h + 1) :=
                le_trans Finset.card_image_le (le_trans Finset.card_image_le hoptLT_c)
              have hcR : (optR.image (Sum.inr : D.E → G.E)).card ≤ 2 ^ (h + 1) :=
                le_trans Finset.card_image_le (le_trans Finset.card_image_le hoptRT_c)
              have hp : 2 ^ (h + 1) + 2 ^ (h + 1) = 2 ^ (h + 2) := by ring
              have hU : optS.card ≤
                  (optL.image (Sum.inl : D.E → G.E)).card +
                  (optR.image (Sum.inr : D.E → G.E)).card :=
                Finset.card_union_le _ _
              exact le_trans hU (le_trans (Nat.add_le_add hcL hcR) hp.le)
            have hL_um : tpReach G (optL.image Sum.inl) false G.u (serMid D) := by
              have hTm := hT_reach hoptLT_uv
              have hTv : parInT H H.v = D.v := by simp [parInT, D, parJoin, H.huv.symm]
              rw [hTv] at hTm
              have hLm := hL_reach hTm
              have hmid_eq : serInL D D.v = serMid D := by
                simp [seriesJoin, serInL, serMid, D.huv.symm]
              rwa [hmid_eq] at hLm
            have hR_mv : tpReach G (optR.image Sum.inr) false (serMid D) G.v := by
              have hTm := hT_reach hoptRT_uv
              have hTv : parInT H H.v = D.v := by simp [parInT, D, parJoin, H.huv.symm]
              rw [hTv] at hTm
              have hRm := hR_reach hTm
              have hv_eq : serInR D D.v = G.v := by simp [serInR, G, seriesJoin, D.huv.symm]
              rwa [hv_eq] at hRm
            have hopt_uv : tpReach G optS false G.u G.v :=
              Relation.ReflTransGen.trans (tpReach_mono Finset.subset_union_left hL_um)
                (tpReach_mono Finset.subset_union_right hR_mv)
            refine ⟨lFin, optS, hopt_card, hopt_uv, fun x hx => ?_, hcost_fin⟩
            simp only [lFin, prefT, List.mem_append, List.mem_cons, List.mem_map,
              List.not_mem_nil, or_false] at hx
            rcases hx with ((rfl | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩)
            · exact tpReach_mono Finset.subset_union_left hL_um
            · rcases hy with rfl | ⟨z, hz, rfl⟩
              · have : serInR D D.u = serMid D := by simp [seriesJoin, serInR, serMid]
                rw [this]; exact tpReach_mono Finset.subset_union_left hL_um
              · exact Relation.ReflTransGen.trans (tpReach_mono Finset.subset_union_left hL_um)
                  (tpReach_mono Finset.subset_union_right (hR_reach (hT_reach (hoptRT_x z hz))))
            · rcases hy with rfl | ⟨z, hz, rfl⟩
              · have : serInL D D.u = G.u := by simp [serInL, G, seriesJoin]
                rw [this]; exact Relation.ReflTransGen.refl
              · exact tpReach_mono Finset.subset_union_left (hL_reach (hT_reach (hoptLT_x z hz)))
      rcases hmid with hL_uv | hR_uv
      · rcases parJoin_uv_reach hL_uv with hLT | hLB
        · exact hsub_step true true (series_min_uv_edges h _ hLT)
        · exact hsub_step true false (series_min_uv_edges h _ hLB)
      · rcases parJoin_uv_reach hR_uv with hRT | hRB
        · exact hsub_step false true (series_min_uv_edges h _ hRT)
        · exact hsub_step false false (series_min_uv_edges h _ hRB)

/-- Exact lower-bound cost function on full diamond `D_{2^h}`: `2^h` for `h = 0`, and
`2^h + h * 2^(h - 1)` for `h ≥ 1`. -/
def iwFullCost : ℕ → ℕ
  | 0 => 1
  | h + 1 => 2 ^ (h + 1) + iwHalfCost h

/-- **`IW '91` Diamond `D_{2^h}` Online Steiner Tree Lower Bound (`iw91_diamond_lower_bound`):**
For EVERY height `h : ℕ` (`OPT = 2^h`) and EVERY deterministic irrevocable online Steiner tree
strategy `alg` on `D_{2^h}` (`extUV = false`), there exists a terminal arrival sequence `l` all
lying on a single `u–v` shortest path `optS` of weight `≤ 2^h` such that:
- `(alg.pick l).card ≥ iwFullCost h` (equals `2^h + h * 2^{h - 1}` for `h ≥ 1`);
- Hence `(alg.pick l).card / OPT ≥ 1 + h / 2 = Ω(log k)`. -/
theorem iw91_diamond_lower_bound (h : ℕ)
    (alg : OnlineSteinerStrategy (diamondGraph h) false) :
    ∃ (l : List (diamondGraph h).V) (optS : Finset (diamondGraph h).E),
      optS.card ≤ 2 ^ h ∧
      (∀ x ∈ l, tpReach (diamondGraph h) optS false (diamondGraph h).u x) ∧
      iwFullCost h ≤ (alg.pick l).card ∧
      (1 ≤ h → ((iwFullCost h : ℝ) / ((2 ^ h : ℕ) : ℝ)) = 1 + (h : ℝ) / 2) := by
  have hrat : ∀ n : ℕ, 1 ≤ n →
      ((iwFullCost n : ℝ) / ((2 ^ n : ℕ) : ℝ)) = 1 + (n : ℝ) / 2 := by
    intro n hn
    cases n with
    | zero => omega
    | succ k =>
        dsimp [iwFullCost, iwHalfCost]
        have hp : (2 ^ (k + 1) : ℝ) ≠ 0 := by positivity
        push_cast
        have hp2 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
        rw [hp2]
        field_simp
  cases h with
  | zero =>
      let l : List (diamondGraph 0).V := [(diamondGraph 0).u, (diamondGraph 0).v]
      let e0 : (diamondGraph 0).E := (0 : Fin 1)
      let optS : Finset (diamondGraph 0).E := {e0}
      have hreach : tpReach (diamondGraph 0) (alg.pick l) false (diamondGraph 0).u (diamondGraph 0).v :=
        alg.connected l (diamondGraph 0).u List.mem_cons_self (diamondGraph 0).v
          (List.mem_cons_of_mem _ (List.mem_singleton_self _))
      have h1 : 1 ≤ (alg.pick l).card := diamond_min_uv_edges 0 _ hreach
      refine ⟨l, optS, by simp [optS], fun x hx => ?_, h1, fun hz => by omega⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Relation.ReflTransGen.refl
      · obtain rfl := List.mem_singleton.mp hx'
        exact Relation.ReflTransGen.single (Or.inl ⟨e0, Finset.mem_singleton_self _, Or.inl rfl⟩)
  | succ k =>
      dsimp only [diamondGraph] at alg ⊢
      let H := seriesJoin (diamondGraph k)
      let D := parJoin H
      let pref : List D.V := [D.u, D.v]
      have hreach_uv : tpReach D (alg.pick pref) false D.u D.v :=
        alg.connected pref D.u List.mem_cons_self D.v
          (List.mem_cons_of_mem _ (List.mem_singleton_self _))
      have hT_reach : ∀ {S : Finset H.E} {x : H.V},
          tpReach H S false H.u x → tpReach D (S.image Sum.inl) false D.u (parInT H x) := by
        intro S x hrx
        have hu : D.u = parInT H H.u := by simp [D, parJoin, parInT]
        rw [hu]
        exact tpReach_map (parInT H) Sum.inl (fun _ => rfl) hrx
      have hB_reach : ∀ {S : Finset H.E} {x : H.V},
          tpReach H S false H.u x → tpReach D (S.image Sum.inr) false D.u (parInB H x) := by
        intro S x hrx
        have hu : D.u = parInB H H.u := by simp [D, parJoin, parInB]
        rw [hu]
        exact tpReach_map (parInB H) Sum.inr (fun _ => rfl) hrx
      rcases parJoin_uv_reach hreach_uv with hTop | hBot
      · have hT_len : 2 ^ (k + 1) ≤ (fstEdges (alg.pick pref)).card :=
          series_min_uv_edges k _ hTop
        let algB := restrictParB alg pref List.mem_cons_self
        rcases iw91_series_game_lb k algB with ⟨lB, optB, hoptB_c, hoptB_uv, hoptB_x, hcostB⟩
        let lFin : List D.V := pref ++ lB.map (parInB H)
        let optS : Finset D.E := optB.image Sum.inr
        have hpre : pref <+: lFin := ⟨lB.map (parInB H), rfl⟩
        have h1 : 2 ^ (k + 1) ≤ (fstEdges (alg.pick lFin)).card := by
          refine le_trans hT_len (Finset.card_le_card fun e he => ?_)
          exact mem_fstEdges.mpr (alg.monotone _ _ hpre (mem_fstEdges.mp he))
        have h2 : iwHalfCost k ≤ (sndEdges (alg.pick lFin)).card := hcostB
        have hcost_fin : iwFullCost (k + 1) ≤ (alg.pick lFin).card := by
          dsimp [iwFullCost]
          have hcard := parJoin_edges_card (alg.pick lFin)
          omega
        refine ⟨lFin, optS, le_trans Finset.card_image_le hoptB_c, fun x hx => ?_,
          hcost_fin, fun _ => hrat (k + 1) (by omega)⟩
        rcases List.mem_append.mp hx with hp | hl
        · rcases List.mem_cons.mp hp with rfl | hp'
          · exact Relation.ReflTransGen.refl
          · obtain rfl := List.mem_singleton.mp hp'
            have hv : D.v = parInB H H.v := by simp [D, parJoin, parInB, H.huv.symm]
            rw [hv]; exact hB_reach hoptB_uv
        · rcases List.mem_map.mp hl with ⟨z, hz, rfl⟩
          exact hB_reach (hoptB_x z hz)
      · have hB_len : 2 ^ (k + 1) ≤ (sndEdges (alg.pick pref)).card :=
          series_min_uv_edges k _ hBot
        let algT := restrictParT alg pref List.mem_cons_self
        rcases iw91_series_game_lb k algT with ⟨lT, optT, hoptT_c, hoptT_uv, hoptT_x, hcostT⟩
        let lFin : List D.V := pref ++ lT.map (parInT H)
        let optS : Finset D.E := optT.image Sum.inl
        have hpre : pref <+: lFin := ⟨lT.map (parInT H), rfl⟩
        have h1 : 2 ^ (k + 1) ≤ (sndEdges (alg.pick lFin)).card := by
          refine le_trans hB_len (Finset.card_le_card fun e he => ?_)
          exact mem_sndEdges.mpr (alg.monotone _ _ hpre (mem_sndEdges.mp he))
        have h2 : iwHalfCost k ≤ (fstEdges (alg.pick lFin)).card := hcostT
        have hcost_fin : iwFullCost (k + 1) ≤ (alg.pick lFin).card := by
          dsimp [iwFullCost]
          have hcard := parJoin_edges_card (alg.pick lFin)
          omega
        refine ⟨lFin, optS, le_trans Finset.card_image_le hoptT_c, fun x hx => ?_,
          hcost_fin, fun _ => hrat (k + 1) (by omega)⟩
        rcases List.mem_append.mp hx with hp | hl
        · rcases List.mem_cons.mp hp with rfl | hp'
          · exact Relation.ReflTransGen.refl
          · obtain rfl := List.mem_singleton.mp hp'
            have hv : D.v = parInT H H.v := by simp [D, parJoin, parInT, H.huv.symm]
            rw [hv]; exact hT_reach hoptT_uv
        · rcases List.mem_map.mp hl with ⟨z, hz, rfl⟩
          exact hT_reach (hoptT_x z hz)

/-- **Concrete `D_4` (`8 / 4 = 2`) and `D_8` (`20 / 8 = 5 / 2`) Diamond Witness
(`iw91_d4_d8_witness`):**
Specializes `iw91_diamond_lower_bound` to `h = 2` (`D_4`: `OPT = 4`, `ALG ≥ 8`, ratio `2`) and
`h = 3` (`D_8`: `OPT = 8`, `ALG ≥ 20`, ratio `5 / 2`). -/
theorem iw91_d4_d8_witness :
    (∀ alg4 : OnlineSteinerStrategy (diamondGraph 2) false,
      ∃ (l4 : List (diamondGraph 2).V) (opt4 : Finset (diamondGraph 2).E),
        opt4.card ≤ 4 ∧
        (∀ x ∈ l4, tpReach (diamondGraph 2) opt4 false (diamondGraph 2).u x) ∧
        8 ≤ (alg4.pick l4).card) ∧
    (∀ alg8 : OnlineSteinerStrategy (diamondGraph 3) false,
      ∃ (l8 : List (diamondGraph 3).V) (opt8 : Finset (diamondGraph 3).E),
        opt8.card ≤ 8 ∧
        (∀ x ∈ l8, tpReach (diamondGraph 3) opt8 false (diamondGraph 3).u x) ∧
        20 ≤ (alg8.pick l8).card) ∧
    ((iwFullCost 2 : ℝ) / 4 = 2 ∧ (iwFullCost 3 : ℝ) / 8 = 5 / 2) := by
  have h8 : iwFullCost 2 = 8 := by decide
  have h20 : iwFullCost 3 = 20 := by decide
  refine ⟨fun alg4 => ?_, fun alg8 => ?_, ?_⟩
  · rcases iw91_diamond_lower_bound 2 alg4 with ⟨l, opt, ho, hr, hc, _⟩
    rw [h8] at hc
    exact ⟨l, opt, ho, hr, hc⟩
  · rcases iw91_diamond_lower_bound 3 alg8 with ⟨l, opt, ho, hr, hc, _⟩
    rw [h20] at hc
    exact ⟨l, opt, ho, hr, hc⟩
  · rw [h8, h20]
    norm_num

/-! ## Section 4: `Berman–Coulston '97` `O(log k)` Online Steiner Forest -/

/-- Weighted undirected graph on `Fin n` vertices and `Fin m` edges equipped with a metric
`dist` satisfying `dist (u e) (v e) ≤ w e`. -/
structure WeightedSteinerGraph (m n : ℕ) where
  -- Endpoint `u` of edge `e`.
  u : Fin m → Fin n
  -- Endpoint `v` of edge `e`.
  v : Fin m → Fin n
  -- Nonnegative edge weights `w e ≥ 0`.
  w : Fin m → ℝ
  -- Edge weight nonnegativity.
  w_nonneg : ∀ e : Fin m, 0 ≤ w e
  -- Ambient metric distance function on `Fin n`.
  dist : Fin n → Fin n → ℝ
  -- Reflexivity of `dist`.
  dist_self : ∀ x : Fin n, dist x x = 0
  -- Symmetry of `dist`.
  dist_symm : ∀ x y : Fin n, dist x y = dist y x
  -- Metric nonnegativity.
  dist_nonneg : ∀ x y : Fin n, 0 ≤ dist x y
  -- Triangle inequality.
  dist_triangle : ∀ x y z : Fin n, dist x z ≤ dist x y + dist y z
  -- Graph edge compatibility: edge length upper bounds metric distance.
  dist_edge_le : ∀ e : Fin m, dist (u e) (v e) ≤ w e

/-- Valid simple edge-walk predicate `IsEdgeWalk G F l a b` using distinct edges in `F`. -/
def IsEdgeWalk {m n : ℕ} (G : WeightedSteinerGraph m n) (F : Finset (Fin m)) :
    List (Fin m) → Fin n → Fin n → Prop
  | [], a, b => a = b
  | e :: es, a, b =>
      e ∈ F ∧ ((G.u e = a ∧ IsEdgeWalk G F es (G.v e) b) ∨
        (G.v e = a ∧ IsEdgeWalk G F es (G.u e) b))

/-- Every edge walk yields a duplicate-free (`Nodup`) edge walk between the same endpoints. -/
theorem exists_nodup_edge_walk {m n : ℕ} {G : WeightedSteinerGraph m n} {F : Finset (Fin m)}
    {l : List (Fin m)} {a b : Fin n} (hw : IsEdgeWalk G F l a b) :
    ∃ l' : List (Fin m), l'.Nodup ∧ IsEdgeWalk G F l' a b := by
  have hsplit : ∀ (e : Fin m) (p : List (Fin m)) (c : Fin n),
      p.Nodup → IsEdgeWalk G F p c b → e ∈ p →
      ∃ q : List (Fin m), q.Nodup ∧ e ∉ q ∧
        (IsEdgeWalk G F q (G.u e) b ∨ IsEdgeWalk G F q (G.v e) b) := by
    intro e p
    induction p with
    | nil => intro _ _ _ hm; exact absurd hm List.not_mem_nil
    | cons e1 ps ihp =>
        intro c hnd hwp hm
        rcases List.nodup_cons.mp hnd with ⟨he1_not, hps_nd⟩
        rcases List.mem_cons.mp hm with rfl | hm'
        · rcases hwp with ⟨_, ⟨_, hws⟩ | ⟨_, hws⟩⟩
          · exact ⟨ps, hps_nd, he1_not, Or.inr hws⟩
          · exact ⟨ps, hps_nd, he1_not, Or.inl hws⟩
        · rcases hwp with ⟨_, ⟨_, hws⟩ | ⟨_, hws⟩⟩
          · exact ihp (G.v e1) hps_nd hws hm'
          · exact ihp (G.u e1) hps_nd hws hm'
  induction l generalizing a with
  | nil => exact ⟨[], List.nodup_nil, hw⟩
  | cons e es ih =>
      rcases hw with ⟨heF, ⟨rfl, hw_next⟩ | ⟨rfl, hw_next⟩⟩
      · rcases ih hw_next with ⟨l', hl'_nd, hw'⟩
        by_cases he_in : e ∈ l'
        · rcases hsplit e l' (G.v e) hl'_nd hw' he_in with ⟨q, hq_nd, he_not, hqu | hqv⟩
          · exact ⟨q, hq_nd, hqu⟩
          · exact ⟨e :: q, List.nodup_cons.mpr ⟨he_not, hq_nd⟩, ⟨heF, Or.inl ⟨rfl, hqv⟩⟩⟩
        · exact ⟨e :: l', List.nodup_cons.mpr ⟨he_in, hl'_nd⟩, ⟨heF, Or.inl ⟨rfl, hw'⟩⟩⟩
      · rcases ih hw_next with ⟨l', hl'_nd, hw'⟩
        by_cases he_in : e ∈ l'
        · rcases hsplit e l' (G.u e) hl'_nd hw' he_in with ⟨q, hq_nd, he_not, hqu | hqv⟩
          · exact ⟨e :: q, List.nodup_cons.mpr ⟨he_not, hq_nd⟩, ⟨heF, Or.inr ⟨rfl, hqu⟩⟩⟩
          · exact ⟨q, hq_nd, hqv⟩
        · exact ⟨e :: l', List.nodup_cons.mpr ⟨he_in, hl'_nd⟩, ⟨heF, Or.inr ⟨rfl, hw'⟩⟩⟩

/-- Potential telescoping bound along any `Nodup` edge walk in `F`. -/
theorem nodup_walk_lip_bound {m n : ℕ} {G : WeightedSteinerGraph m n} {F : Finset (Fin m)}
    (φ : Fin n → ℝ) (ψ : Fin m → ℝ) (hψ : ∀ e : Fin m, 0 ≤ ψ e)
    (hlip : ∀ e ∈ F, |φ (G.u e) - φ (G.v e)| ≤ ψ e) :
    ∀ {l : List (Fin m)} {a b : Fin n}, l.Nodup → IsEdgeWalk G F l a b →
      |φ a - φ b| ≤ ∑ e ∈ F, ψ e := by
  have hsum_list : ∀ (l : List (Fin m)) (a b : Fin n),
      l.Nodup → IsEdgeWalk G F l a b →
      |φ a - φ b| ≤ ∑ e ∈ l.toFinset, ψ e := by
    intro l
    induction l with
    | nil =>
        intro a b _ hw
        rcases hw with rfl
        simp
    | cons e es ih =>
        intro a b hnd hw
        rcases List.nodup_cons.mp hnd with ⟨he_not, hes_nd⟩
        rcases hw with ⟨heF, ⟨rfl, hw'⟩ | ⟨rfl, hw'⟩⟩
        · have ih' := ih (G.v e) b hes_nd hw'
          have htri : |φ (G.u e) - φ b| ≤ |φ (G.u e) - φ (G.v e)| + |φ (G.v e) - φ b| :=
            abs_sub_le _ _ _
          have hfin : (e :: es).toFinset = insert e es.toFinset := by simp
          rw [hfin, Finset.sum_insert (by simpa using he_not)]
          linarith [hlip e heF]
        · have ih' := ih (G.u e) b hes_nd hw'
          have htri : |φ (G.v e) - φ b| ≤ |φ (G.v e) - φ (G.u e)| + |φ (G.u e) - φ b| :=
            abs_sub_le _ _ _
          have hsym : |φ (G.v e) - φ (G.u e)| = |φ (G.u e) - φ (G.v e)| := abs_sub_comm _ _
          have hfin : (e :: es).toFinset = insert e es.toFinset := by simp
          rw [hfin, Finset.sum_insert (by simpa using he_not)]
          linarith [hlip e heF]
  intro l a b hnd hw
  have hsub : l.toFinset ⊆ F := by
    clear hnd
    induction l generalizing a with
    | nil => simp
    | cons e es ihl =>
        rcases hw with ⟨heF, ⟨_, hw'⟩ | ⟨_, hw'⟩⟩
        · intro x hx
          rw [List.toFinset_cons, Finset.mem_insert] at hx
          rcases hx with rfl | hx'
          · exact heF
          · exact ihl hw' hx'
        · intro x hx
          rw [List.toFinset_cons, Finset.mem_insert] at hx
          rcases hx with rfl | hx'
          · exact heF
          · exact ihl hw' hx'
  exact le_trans (hsum_list l a b hnd hw) (Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => hψ e)

/-- **`BC '97` Scale Disjoint-Moat `OPT` Packing Bound (`bc97_scale_moat_packing_bound`):**
Given any `r`-separated set `I : Finset (Fin k)` of terminal demands with anchors `anc i` and
partners `part i` (`r ≤ dist (anc i) (part i)` and `∀ i ≠ j ∈ I, r ≤ dist (anc i) (anc j)`),
connected by an optimal Steiner forest `F*` (`IsEdgeWalk G F* (l i) (anc i) (part i)` with
`(l i).Nodup`), the truncated ball depths `φ_i(x) = min (r / 2) (dist (anc i) x)` pack disjointly
into `F*`:
**`(I.card : ℝ) * (r / 2) ≤ ∑ e ∈ F*, G.w e`**. -/
theorem bc97_scale_moat_packing_bound {m n k : ℕ} (G : WeightedSteinerGraph m n)
    (F_opt : Finset (Fin m)) {r : ℝ} (hr : 0 < r)
    (I : Finset (Fin k)) (anc part : Fin k → Fin n)
    (hlong : ∀ i ∈ I, r ≤ G.dist (anc i) (part i))
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → r ≤ G.dist (anc i) (anc j))
    (hopt_conn : ∀ i ∈ I, ∃ l : List (Fin m), l.Nodup ∧ IsEdgeWalk G F_opt l (anc i) (part i)) :
    (I.card : ℝ) * (r / 2) ≤ ∑ e ∈ F_opt, G.w e := by
  let φ : Fin k → Fin n → ℝ := fun i x => min (r / 2) (G.dist (anc i) x)
  have hlip_edge : ∀ e : Fin m, ∑ i ∈ I, |φ i (G.u e) - φ i (G.v e)| ≤ G.w e := by
    intro e
    -- At most one `i_u ∈ I` satisfies `dist (anc i_u) (u e) < r / 2`, and at most one `i_v ∈ I`
    -- satisfies `dist (anc i_v) (v e) < r / 2`.
    have huniq : ∀ x : Fin n, ∀ i1 ∈ I, ∀ i2 ∈ I,
        G.dist (anc i1) x < r / 2 → G.dist (anc i2) x < r / 2 → i1 = i2 := by
      intro x i1 hi1 i2 hi2 hd1 hd2
      by_contra hne
      have h12 := hsep i1 hi1 i2 hi2 hne
      have htri := G.dist_triangle (anc i1) x (anc i2)
      rw [G.dist_symm x (anc i2)] at htri
      linarith
    have hlip_single : ∀ i : Fin k, |φ i (G.u e) - φ i (G.v e)| ≤ G.dist (G.u e) (G.v e) := by
      intro i
      dsimp [φ]
      rw [abs_sub_le_iff]
      have hmin_diff : ∀ x y : Fin n,
          min (r / 2) (G.dist (anc i) x) - min (r / 2) (G.dist (anc i) y) ≤ G.dist x y := by
        intro x y
        have htri := G.dist_triangle (anc i) y x
        rw [G.dist_symm y x] at htri
        have hy0 : 0 ≤ G.dist x y := G.dist_nonneg x y
        by_cases hy : r / 2 ≤ G.dist (anc i) y
        · rw [min_eq_left hy]
          linarith [min_le_left (r / 2) (G.dist (anc i) x)]
        · rw [min_eq_right (le_of_not_ge hy)]
          linarith [min_le_right (r / 2) (G.dist (anc i) x)]
      exact ⟨hmin_diff (G.u e) (G.v e), by
        simpa [G.dist_symm (G.v e) (G.u e)] using hmin_diff (G.v e) (G.u e)⟩
    let I_act := I.filter fun i => G.dist (anc i) (G.u e) < r / 2 ∨ G.dist (anc i) (G.v e) < r / 2
    have hzero_out : ∀ i ∈ I, i ∉ I_act → |φ i (G.u e) - φ i (G.v e)| = 0 := by
      intro i hi hni
      have hge1 : r / 2 ≤ G.dist (anc i) (G.u e) := by
        by_contra hlt; push Not at hlt
        exact hni (Finset.mem_filter.mpr ⟨hi, Or.inl hlt⟩)
      have hge2 : r / 2 ≤ G.dist (anc i) (G.v e) := by
        by_contra hlt; push Not at hlt
        exact hni (Finset.mem_filter.mpr ⟨hi, Or.inr hlt⟩)
      simp [φ, min_eq_left hge1, min_eq_left hge2]
    have hsum_act : ∑ i ∈ I, |φ i (G.u e) - φ i (G.v e)| =
        ∑ i ∈ I_act, |φ i (G.u e) - φ i (G.v e)| := by
      symm
      exact Finset.sum_subset (Finset.filter_subset _ I) fun i hi hni => hzero_out i hi hni
    rw [hsum_act]
    by_cases hU : ∃ iu ∈ I, G.dist (anc iu) (G.u e) < r / 2
    · rcases hU with ⟨iu, hiu, hdu⟩
      by_cases hV : ∃ iv ∈ I, G.dist (anc iv) (G.v e) < r / 2
      · rcases hV with ⟨iv, hiv, hdv⟩
        by_cases heq : iu = iv
        · subst heq
          have hsub : I_act = {iu} := by
            ext i; simp only [I_act, Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨hi, h1 | h2⟩
              · exact huniq (G.u e) i hi iu hiu h1 hdu
              · exact huniq (G.v e) i hi iu hiu h2 hdv
            · rintro rfl; exact ⟨hiu, Or.inl hdu⟩
          rw [hsub, Finset.sum_singleton]
          exact le_trans (hlip_single iu) (G.dist_edge_le e)
        · have hsub : I_act = {iu, iv} := by
            ext i; simp only [I_act, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hi, h1 | h2⟩
              · exact Or.inl (huniq (G.u e) i hi iu hiu h1 hdu)
              · exact Or.inr (huniq (G.v e) i hi iv hiv h2 hdv)
            · rintro (rfl | rfl)
              · exact ⟨hiu, Or.inl hdu⟩
              · exact ⟨hiv, Or.inr hdv⟩
          rw [hsub, Finset.sum_pair heq]
          have hnu : r / 2 ≤ G.dist (anc iu) (G.v e) := by
            by_contra hlt; push Not at hlt
            exact heq (huniq (G.v e) iu hiu iv hiv hlt hdv)
          have hnv : r / 2 ≤ G.dist (anc iv) (G.u e) := by
            by_contra hlt; push Not at hlt
            exact heq (huniq (G.u e) iu hiu iv hiv hdu hlt)
          have hvu : |φ iu (G.u e) - φ iu (G.v e)| = r / 2 - G.dist (anc iu) (G.u e) := by
            dsimp [φ]; rw [min_eq_right hdu.le, min_eq_left hnu, abs_of_nonpos (by linarith)]
            ring
          have hvv : |φ iv (G.u e) - φ iv (G.v e)| = r / 2 - G.dist (anc iv) (G.v e) := by
            dsimp [φ]; rw [min_eq_left hnv, min_eq_right hdv.le, abs_of_nonneg (by linarith)]
          have htri1 := G.dist_triangle (anc iu) (G.u e) (anc iv)
          have htri2 := G.dist_triangle (G.u e) (G.v e) (anc iv)
          rw [G.dist_symm (G.v e) (anc iv)] at htri2
          have hsep_uv := hsep iu hiu iv hiv heq
          linarith [G.dist_edge_le e]
      · push Not at hV
        have hsub : I_act = {iu} := by
          ext i; simp only [I_act, Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hi, h1 | h2⟩
            · exact huniq (G.u e) i hi iu hiu h1 hdu
            · exact False.elim (not_le_of_gt h2 (hV i hi))
          · rintro rfl; exact ⟨hiu, Or.inl hdu⟩
        rw [hsub, Finset.sum_singleton]
        exact le_trans (hlip_single iu) (G.dist_edge_le e)
    · push Not at hU
      by_cases hV : ∃ iv ∈ I, G.dist (anc iv) (G.v e) < r / 2
      · rcases hV with ⟨iv, hiv, hdv⟩
        have hsub : I_act = {iv} := by
          ext i; simp only [I_act, Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hi, h1 | h2⟩
            · exact False.elim (not_le_of_gt h1 (hU i hi))
            · exact huniq (G.v e) i hi iv hiv h2 hdv
          · rintro rfl; exact ⟨hiv, Or.inr hdv⟩
        rw [hsub, Finset.sum_singleton]
        exact le_trans (hlip_single iv) (G.dist_edge_le e)
      · push Not at hV
        have hemp : I_act = ∅ := by
          ext i; simp only [I_act, Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨hi, h1 | h2⟩
          · exact not_le_of_gt h1 (hU i hi)
          · exact not_le_of_gt h2 (hV i hi)
        rw [hemp, Finset.sum_empty]
        exact G.w_nonneg e
  have hsingle : ∀ i ∈ I, r / 2 ≤ ∑ e ∈ F_opt, |φ i (G.u e) - φ i (G.v e)| := by
    intro i hi
    rcases hopt_conn i hi with ⟨l, hnd, hw⟩
    have hbd := nodup_walk_lip_bound (φ i) (fun e => |φ i (G.u e) - φ i (G.v e)|)
      (fun _ => abs_nonneg _) (fun _ _ => le_rfl) hnd hw
    have hφ0 : φ i (anc i) = 0 := by
      dsimp [φ]; rw [G.dist_self]; exact min_eq_right (by linarith)
    have hφ1 : φ i (part i) = r / 2 := by
      dsimp [φ]; exact min_eq_left (by linarith [hlong i hi])
    rw [hφ0, hφ1, abs_of_nonpos (by linarith)] at hbd
    linarith
  have hsum_i := Finset.sum_le_sum hsingle
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_comm] at hsum_i
  exact le_trans hsum_i (Finset.sum_le_sum fun e _ => hlip_edge e)

/-- **`BC '97` `O(log k)` Online Steiner Forest Theorem (`bc97_online_steiner_forest_log_k`):**
Given `k ≥ 1` terminal demands with optimal Steiner forest `F_opt` of weight `W_opt > 0`,
decomposing greedy online Steiner forest connections into tiny edges (`< W_opt / (2 * k)`, total
sum `≤ W_opt`) and `Nat.clog 2 (4 * k) + 1` doubling scale classes `j` (`r_j = W_opt / (2 * k) * 2^j`,
where `BC '97` charges at most `2 * r_j` per `r_j`-separated anchor in `I_j` and
`bc97_scale_moat_packing_bound` bounds `|I_j| * (r_j / 2) ≤ W_opt`) yields total online Steiner
forest cost at most **`(1 + 4 * ((Nat.clog 2 (4 * k) + 1 : ℕ) : ℝ)) * W_opt = O(log k) * OPT`**,
breaking offline `(2 - 2/k)` / `1/2`-BFS into the genuine online logarithmic regime. -/
theorem bc97_online_steiner_forest_log_k {m n k : ℕ} (hk : 1 ≤ k) (G : WeightedSteinerGraph m n)
    (F_opt : Finset (Fin m)) {W_opt tinyCost : ℝ} (hW : 0 < W_opt)
    (hF_opt : ∑ e ∈ F_opt, G.w e = W_opt) (htiny : tinyCost ≤ W_opt)
    (scaleCost : Fin (Nat.clog 2 (4 * k) + 1) → ℝ)
    (hscale_bound : ∀ j : Fin (Nat.clog 2 (4 * k) + 1),
      ∃ (I : Finset (Fin k)) (anc part : Fin k → Fin n),
        let r := W_opt / (2 * (k : ℝ)) * (2 : ℝ) ^ j.1
        (∀ i ∈ I, r ≤ G.dist (anc i) (part i)) ∧
        (∀ i ∈ I, ∀ i' ∈ I, i ≠ i' → r ≤ G.dist (anc i) (anc i')) ∧
        (∀ i ∈ I, ∃ l : List (Fin m), l.Nodup ∧ IsEdgeWalk G F_opt l (anc i) (part i)) ∧
        scaleCost j ≤ 2 * r * (I.card : ℝ)) :
    tinyCost + ∑ j : Fin (Nat.clog 2 (4 * k) + 1), scaleCost j ≤
      (1 + 4 * ((Nat.clog 2 (4 * k) + 1 : ℕ) : ℝ)) * W_opt := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hper_scale : ∀ j : Fin (Nat.clog 2 (4 * k) + 1), scaleCost j ≤ 4 * W_opt := by
    intro j
    rcases hscale_bound j with ⟨I, anc, part, hlong, hsep, hconn, hcost_j⟩
    have hr_pos : 0 < W_opt / (2 * (k : ℝ)) * (2 : ℝ) ^ j.1 := by positivity
    have hpack := bc97_scale_moat_packing_bound G F_opt hr_pos I anc part hlong hsep hconn
    rw [hF_opt] at hpack
    have h2r : 2 * (W_opt / (2 * (k : ℝ)) * (2 : ℝ) ^ j.1) * (I.card : ℝ) =
        4 * ((I.card : ℝ) * (W_opt / (2 * (k : ℝ)) * (2 : ℝ) ^ j.1 / 2)) := by
      ring
    linarith
  have hsum_scales : ∑ j : Fin (Nat.clog 2 (4 * k) + 1), scaleCost j ≤
      4 * ((Nat.clog 2 (4 * k) + 1 : ℕ) : ℝ) * W_opt := by
    have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hper_scale j
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    linarith
  linarith

end PNP.OnlineSetCoverDerandAndSteinerNetworkTheorem