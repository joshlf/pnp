/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DovalNonObligatoryPandoraTwoThresholdCore
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Beyhaghi–Kleinberg (2019), Beyhaghi–Cai (2023), and Fu–Li–Liu (2023):
# Tight `4/5` Committing-Policy Bound, Two-Order Optimality, `NP`-Hardness & PTAS

This module establishes the algorithmic structure, tight approximation bounds, value-grid PTAS
discretization, and complexity foundations for **non-obligatory Pandora's Box** building directly on
Weitzman's fair-cap foundation (`PNP.WeitzmanPandoraReservationIndexCore`, Martin L. Weitzman,
*Econometrica* **47**(3):641–654, 1979, `doi:10.2307/1910412`) and Doval's two-threshold Bellman
dichotomy (`PNP.DovalNonObligatoryPandoraTwoThresholdCore`, Laura Doval, *Journal of Economic
Theory* **175**:402–425, 2018, `doi:10.1016/j.jet.2018.01.005`):

1. **Subset-Restricted Fair-Cap Equivalence (`obligOPT_eq_expectedMaxCapOn`):**
   For every subset `S : Finset (Fin n)` and outside option `v₀ : ℝ`, the obligatory Bellman
   optimum `obligOPT boxes S v₀` equals `𝔼[max(v₀, max_{i ∈ S} min(X_i, σ_i))]`.
2. **Beyhaghi–Cai (2023) Two-Order Optimality & Unique Backup Box
   (`doi:10.1145/3564246.3585217`, `bc23_two_order_and_unique_backup`):**
   Every finite non-obligatory Pandora instance admits an optimal **Two-Order policy**
   `(b*, ord)`: Phase 1 inspects a single deterministic prefix `ord` disjoint from a **unique
   backup box** `b*`, transitioning permanently to Phase 2 (Weitzman's descending-`σ` obligatory
   rule on the remaining boxes) whenever the obligatory continuation dominates remaining Phase-1
   search, and claiming `b*` uninspected for `μ_{b*}` if Phase 1 exhausts `ord`.
3. **Beyhaghi–Cai (2023) Tight `4/5 = 0.8` & Beyhaghi–Kleinberg (2019) `(1 - 1/e)` Committing-Policy
   Approximation (`doi:10.1145/3564246.3585217`, `doi:10.1145/3328526.3329626`):**
   - `bc23_committing_four_fifths_bound`: for EVERY `n : ℕ` and EVERY nonnegative finite-support
     box profile `boxes : Fin n → DiscreteBox`, the best committing policy (either purely obligatory
     Weitzman search or committing upfront to a single uninspected backup `b` plus Weitzman search
     on the remaining `n - 1` boxes) achieves **at least `(4/5) · OPT_NO`** (`0.8 · OPT_NO`).
   - `bc23_four_fifths_tight_family`: explicit `2`-box family `bc23TightBoxes M` (`M ≥ 2`) with
     exact closed forms `bestCommittingOPT = 1` and `nonObligOPT = (5M - 2) / (4M)`, converging to
     the exact tight ratio `4/5` as `M → ∞`.
   - `bk19_committing_one_minus_inv_e_bound`: strict comparison `1 - 1/e < 4/5` (via
     `Real.exp_one_lt_d9`) yielding Beyhaghi–Kleinberg's `(1 - 1/e)` committing-policy guarantee
     and the discrete exponential benchmark `(1 - 1/m)^m ≤ 1/e`.
4. **Fu–Li–Liu (2023) `NP`-Completeness Core & Constructive `(1 - ε)` PTAS Discretization
   (`doi:10.1145/3564246.3585229`):**
   - `fll23_ptas_rounded_two_order_approx` & `fll23_ptas_approximation_guarantee`: 1-Lipschitz
     suffix stability of `twoOrderVal` and floor-grid value rounding with grid step
     `δ = (ε / (2n)) · bestCommittingOPT`, proving both `≤ ⌈5n / (2ε)⌉` polynomial grid states per
     step (using the `4/5` constant-factor anchor) and exact `(1 - ε) · OPT_NO` retention.
   - `fll23_two_order_np_certificate`, `fll23_amgm_product_partition_core`, and
     `FuLiLiuNPHardnessReduction`: polynomial-size Two-Order `NP` certificate characterization,
     exact AM-GM Product-Partition quadratic gap (`Q + P / Q ≥ 2T` with unique minimum at `Q = T`),
     and the Equal-Product Partition hardness interface.
-/

namespace PNP.NonObligatoryPandoraPTASAndNPHardnessTheorem

open PNP.WeitzmanPandoraReservationIndexCore
open PNP.DovalNonObligatoryPandoraTwoThresholdCore

/-! ## Section 1: Fubini Factorization and Subset-Restricted Fair-Cap Equivalence -/

private theorem foldMax_ge_base {α : Type*} (S : Finset α) (base : ℝ) (f : α → ℝ) :
    base ≤ S.fold max base f := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.fold_insert ha]
      exact le_trans ih (le_max_right _ _)

private theorem foldMax_ge_mem {α : Type*} (S : Finset α) (base : ℝ) (f : α → ℝ)
    {x : α} (hx : x ∈ S) :
    f x ≤ S.fold max base f := by
  classical
  induction S using Finset.induction_on with
  | empty => cases hx
  | insert a s ha ih =>
      rw [Finset.fold_insert ha]
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact le_max_left _ _
      · exact le_trans (ih hxs) (le_max_right _ _)

private theorem foldMax_le {α : Type*} (S : Finset α) (base M : ℝ) (f : α → ℝ)
    (hb : base ≤ M) (hf : ∀ x ∈ S, f x ≤ M) :
    S.fold max base f ≤ M := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hb
  | insert a s ha ih =>
      rw [Finset.fold_insert ha]
      exact max_le (hf a (Finset.mem_insert_self a s))
        (ih fun y hy => hf y (Finset.mem_insert_of_mem hy))

/-- **Single-Coordinate Fubini Factorization (`sum_prodProb_fubini`):**
If `F ω s` does not depend on coordinate `ω j`, then averaging `F ω (ω j)` over the full product
distribution equals averaging the coordinate-`j` conditional expectation `∑ s, p_j(s) · F ω s`. -/
theorem sum_prodProb_fubini {n : ℕ} (boxes : Fin n → DiscreteBox) (j : Fin n)
    (F : Outcome boxes → Fin (boxes j).k → ℝ)
    (hindep : ∀ ω s t, F (Function.update ω j t) s = F ω s) :
    ∑ ω : Outcome boxes, prodProb boxes ω * F ω (ω j) =
      ∑ ω : Outcome boxes, prodProb boxes ω *
        (∑ s : Fin (boxes j).k, (boxes j).prob s * F ω s) := by
  classical
  have hL : ∑ ω : Outcome boxes, prodProb boxes ω * F ω (ω j) =
      ∑ s : Fin (boxes j).k, ∑ ω : Outcome boxes,
        prodProb boxes ω * (if ω j = s then (1 : ℝ) else 0) * F ω s := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.sum_eq_single (ω j)]
    · simp
    · intro s _ hs; simp [Ne.symm hs]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  rw [hL]
  have hterm : ∀ s : Fin (boxes j).k,
      ∑ ω : Outcome boxes, prodProb boxes ω * (if ω j = s then (1 : ℝ) else 0) * F ω s =
        (boxes j).prob s * ∑ ω : Outcome boxes, prodProb boxes ω * F ω s := fun s => by
    rw [sum_prodProb_of_indep_coord boxes j (fun ω => F ω s)
      (fun u => if u = s then (1 : ℝ) else 0) (fun ω t => hindep ω s t)]
    congr 1
    rw [Finset.sum_eq_single s]
    · simp
    · intro u _ hu; simp [hu]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  simp_rw [hterm, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  refine Finset.sum_congr rfl fun s _ => by ring

/-- Swapped form of `sum_prodProb_fubini`: integrating `F ω s` over `ω` first and then over `s`
with weights `(boxes j).prob s` equals integrating `F ω (ω j)` over `ω`. -/
theorem sum_prob_mul_sum_prodProb {n : ℕ} (boxes : Fin n → DiscreteBox) (j : Fin n)
    (F : Outcome boxes → Fin (boxes j).k → ℝ)
    (hindep : ∀ ω s t, F (Function.update ω j t) s = F ω s) :
    ∑ s : Fin (boxes j).k, (boxes j).prob s *
        (∑ ω : Outcome boxes, prodProb boxes ω * F ω s) =
      ∑ ω : Outcome boxes, prodProb boxes ω * F ω (ω j) := by
  rw [sum_prodProb_fubini boxes j F hindep]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  refine Finset.sum_congr rfl fun s _ => by ring

/-- Pointwise fair-cap increment bound: `max y x - max y (min x σ) ≤ max (x - σ) 0`. -/
theorem max_sub_max_min_le (y x σ : ℝ) :
    max y x - max y (min x σ) ≤ max (x - σ) 0 := by
  rcases le_total x σ with hle | hge
  · rw [min_eq_left hle, sub_self]
    exact le_max_right _ _
  · rw [min_eq_right hge, max_eq_left (sub_nonneg.mpr hge)]
    have h1 : y ≤ max y σ := le_max_left _ _
    have h2 : σ ≤ max y σ := le_max_right _ _
    have h3 : max y x ≤ max y σ + (x - σ) := max_le (by linarith) (by linarith)
    linarith

/-- Pointwise fair-cap increment **exact equality** when `y ≤ σ`:
`max y x - max y (min x σ) = max (x - σ) 0`. -/
theorem max_sub_max_min_eq_of_le {y x σ : ℝ} (hy : y ≤ σ) :
    max y x - max y (min x σ) = max (x - σ) 0 := by
  rcases le_total x σ with hle | hge
  · rw [min_eq_left hle, sub_self, max_eq_right (sub_nonpos.mpr hle)]
  · rw [min_eq_right hge, max_eq_right hy, max_eq_right (le_trans hy hge),
        max_eq_left (sub_nonneg.mpr hge)]

/-- Subset-restricted maximum fair cap `max(v₀, max_{i ∈ S} min(X_i(ω), σ_i))`. -/
def maxCapValOn {n : ℕ} (boxes : Fin n → DiscreteBox) (σ : Fin n → ℝ)
    (S : Finset (Fin n)) (ω : Outcome boxes) (v₀ : ℝ) : ℝ :=
  S.fold max v₀ (fun i => min ((boxes i).val (ω i)) (σ i))

/-- Expected subset-restricted maximum fair cap `𝔼[max(v₀, max_{i ∈ S} min(X_i, σ_i))]`. -/
def expectedMaxCapOn {n : ℕ} (boxes : Fin n → DiscreteBox) (σ : Fin n → ℝ)
    (S : Finset (Fin n)) (v₀ : ℝ) : ℝ :=
  ∑ ω : Outcome boxes, prodProb boxes ω * maxCapValOn boxes σ S ω v₀

/-- `maxCapValOn` on the empty set is `v₀`. -/
@[simp]
theorem maxCapValOn_empty {n : ℕ} (boxes : Fin n → DiscreteBox) (σ : Fin n → ℝ)
    (ω : Outcome boxes) (v₀ : ℝ) :
    maxCapValOn boxes σ ∅ ω v₀ = v₀ := rfl

/-- `expectedMaxCapOn` on the empty set is `v₀`. -/
theorem expectedMaxCapOn_empty {n : ℕ} (boxes : Fin n → DiscreteBox) (σ : Fin n → ℝ) (v₀ : ℝ) :
    expectedMaxCapOn boxes σ ∅ v₀ = v₀ := by
  unfold expectedMaxCapOn
  simp_rw [maxCapValOn_empty, ← Finset.sum_mul, sum_prodProb, one_mul]

/-- `maxCapValOn` dominates its base value `v₀`. -/
theorem base_le_maxCapValOn {n : ℕ} (boxes : Fin n → DiscreteBox) (σ : Fin n → ℝ)
    (S : Finset (Fin n)) (ω : Outcome boxes) (v₀ : ℝ) :
    v₀ ≤ maxCapValOn boxes σ S ω v₀ :=
  foldMax_ge_base S v₀ _

/-- `maxCapValOn` dominates `min(X_i(ω), σ_i)` for every `i ∈ S`. -/
theorem cap_le_maxCapValOn {n : ℕ} (boxes : Fin n → DiscreteBox) (σ : Fin n → ℝ)
    (S : Finset (Fin n)) (ω : Outcome boxes) (v₀ : ℝ) {i : Fin n} (hi : i ∈ S) :
    min ((boxes i).val (ω i)) (σ i) ≤ maxCapValOn boxes σ S ω v₀ :=
  foldMax_ge_mem S v₀ (fun j => min ((boxes j).val (ω j)) (σ j)) hi

/-- Upper bound for `maxCapValOn`. -/
theorem maxCapValOn_le {n : ℕ} (boxes : Fin n → DiscreteBox) (σ : Fin n → ℝ)
    (S : Finset (Fin n)) (ω : Outcome boxes) (v₀ M : ℝ) (hv : v₀ ≤ M)
    (hcap : ∀ i ∈ S, min ((boxes i).val (ω i)) (σ i) ≤ M) :
    maxCapValOn boxes σ S ω v₀ ≤ M :=
  foldMax_le S v₀ M _ hv hcap

/-- Base-shift identity: `maxCapValOn boxes σ S ω (max v₀ x) = max (maxCapValOn boxes σ S ω v₀) x`. -/
theorem maxCapValOn_max_base {n : ℕ} (boxes : Fin n → DiscreteBox) (σ : Fin n → ℝ)
    (S : Finset (Fin n)) (ω : Outcome boxes) (v₀ x : ℝ) :
    maxCapValOn boxes σ S ω (max v₀ x) = max (maxCapValOn boxes σ S ω v₀) x := by
  apply le_antisymm
  · refine maxCapValOn_le boxes σ S ω (max v₀ x) _ ?_ fun i hi =>
      le_trans (cap_le_maxCapValOn boxes σ S ω v₀ hi) (le_max_left _ _)
    exact max_le (le_trans (base_le_maxCapValOn boxes σ S ω v₀) (le_max_left _ _)) (le_max_right _ _)
  · refine max_le ?_ (le_trans (le_max_right v₀ x) (base_le_maxCapValOn boxes σ S ω (max v₀ x)))
    exact maxCapValOn_le boxes σ S ω v₀ _
      (le_trans (le_max_left v₀ x) (base_le_maxCapValOn boxes σ S ω (max v₀ x)))
      fun i hi => cap_le_maxCapValOn boxes σ S ω (max v₀ x) hi

/-- Splitting off one element `i ∈ S`:
`maxCapValOn boxes σ S ω v₀ = max (maxCapValOn boxes σ (S.erase i) ω v₀) (min (X_i(ω)) (σ i))`. -/
theorem maxCapValOn_erase_split {n : ℕ} (boxes : Fin n → DiscreteBox) (σ : Fin n → ℝ)
    (S : Finset (Fin n)) (ω : Outcome boxes) (v₀ : ℝ) {i : Fin n} (hi : i ∈ S) :
    maxCapValOn boxes σ S ω v₀ =
      max (maxCapValOn boxes σ (S.erase i) ω v₀) (min ((boxes i).val (ω i)) (σ i)) := by
  classical
  have hS : insert i (S.erase i) = S := Finset.insert_erase hi
  have hni : i ∉ S.erase i := Finset.notMem_erase i S
  unfold maxCapValOn
  conv_lhs => rw [← hS, Finset.fold_insert hni, max_comm]

/-- `maxCapValOn` on `S` does not depend on coordinate `j` whenever `j ∉ S`. -/
theorem maxCapValOn_update_of_notMem {n : ℕ} (boxes : Fin n → DiscreteBox) (σ : Fin n → ℝ)
    (S : Finset (Fin n)) (ω : Outcome boxes) (v₀ : ℝ) {j : Fin n} (hj : j ∉ S)
    (t : Fin (boxes j).k) :
    maxCapValOn boxes σ S (Function.update ω j t) v₀ = maxCapValOn boxes σ S ω v₀ := by
  unfold maxCapValOn
  refine Finset.fold_congr fun i hi => ?_
  have hne : i ≠ j := fun heq => hj (heq ▸ hi)
  simp [Function.update_of_ne hne]

/-- One-step Bellman inequality for `expectedMaxCapOn`: opening any `i ∈ S` achieves at most
`expectedMaxCapOn boxes σ S v₀`, and achieves **exact equality** whenever `v₀ ≤ σ i` and
`∀ j ∈ S.erase i, σ j ≤ σ i`. -/
theorem expectedMaxCapOn_open_le {n : ℕ} (boxes : Fin n → DiscreteBox)
    {σ : Fin n → ℝ} (hσ : ∀ i, (boxes i).upside (σ i) = (boxes i).cost)
    (S : Finset (Fin n)) (v₀ : ℝ) {i : Fin n} (hi : i ∈ S) :
    -(boxes i).cost +
      ∑ s : Fin (boxes i).k,
        (boxes i).prob s * expectedMaxCapOn boxes σ (S.erase i) (max v₀ ((boxes i).val s)) ≤
      expectedMaxCapOn boxes σ S v₀ := by
  let F : Outcome boxes → Fin (boxes i).k → ℝ :=
    fun ω s => maxCapValOn boxes σ (S.erase i) ω (max v₀ ((boxes i).val s))
  have hindep : ∀ ω s t, F (Function.update ω i t) s = F ω s := fun ω s t =>
    maxCapValOn_update_of_notMem boxes σ (S.erase i) ω _ (Finset.notMem_erase i S) t
  have hsum_eq : ∑ s : Fin (boxes i).k,
      (boxes i).prob s * expectedMaxCapOn boxes σ (S.erase i) (max v₀ ((boxes i).val s)) =
      ∑ ω : Outcome boxes, prodProb boxes ω * F ω (ω i) :=
    sum_prob_mul_sum_prodProb boxes i F hindep
  have hcost : (boxes i).cost =
      ∑ ω : Outcome boxes, prodProb boxes ω * max ((boxes i).val (ω i) - σ i) 0 := by
    rw [← hσ i, DiscreteBox.upside]
    have h1 := sum_prodProb_coord boxes i (fun s => max ((boxes i).val s - σ i) 0)
    exact h1.symm
  rw [hsum_eq, hcost, ← sub_eq_neg_add, ← Finset.sum_sub_distrib]
  unfold expectedMaxCapOn
  refine Finset.sum_le_sum fun ω _ => ?_
  rw [← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (prodProb_pos boxes ω))
  dsimp only [F]
  rw [maxCapValOn_max_base, maxCapValOn_erase_split boxes σ S ω v₀ hi]
  have hpt := max_sub_max_min_le (maxCapValOn boxes σ (S.erase i) ω v₀) ((boxes i).val (ω i)) (σ i)
  linarith

/-- Exact Bellman equality for `expectedMaxCapOn` when opening a maximum-`σ` box `i ∈ S` with
`v₀ ≤ σ i`. -/
theorem expectedMaxCapOn_open_eq_of_max {n : ℕ} (boxes : Fin n → DiscreteBox)
    {σ : Fin n → ℝ} (hσ : ∀ i, (boxes i).upside (σ i) = (boxes i).cost)
    (S : Finset (Fin n)) (v₀ : ℝ) {i : Fin n} (hi : i ∈ S)
    (hv : v₀ ≤ σ i) (hmax : ∀ j ∈ S.erase i, σ j ≤ σ i) :
    -(boxes i).cost +
      ∑ s : Fin (boxes i).k,
        (boxes i).prob s * expectedMaxCapOn boxes σ (S.erase i) (max v₀ ((boxes i).val s)) =
      expectedMaxCapOn boxes σ S v₀ := by
  let F : Outcome boxes → Fin (boxes i).k → ℝ :=
    fun ω s => maxCapValOn boxes σ (S.erase i) ω (max v₀ ((boxes i).val s))
  have hindep : ∀ ω s t, F (Function.update ω i t) s = F ω s := fun ω s t =>
    maxCapValOn_update_of_notMem boxes σ (S.erase i) ω _ (Finset.notMem_erase i S) t
  have hsum_eq : ∑ s : Fin (boxes i).k,
      (boxes i).prob s * expectedMaxCapOn boxes σ (S.erase i) (max v₀ ((boxes i).val s)) =
      ∑ ω : Outcome boxes, prodProb boxes ω * F ω (ω i) :=
    sum_prob_mul_sum_prodProb boxes i F hindep
  have hcost : (boxes i).cost =
      ∑ ω : Outcome boxes, prodProb boxes ω * max ((boxes i).val (ω i) - σ i) 0 := by
    rw [← hσ i, DiscreteBox.upside]
    exact (sum_prodProb_coord boxes i (fun s => max ((boxes i).val s - σ i) 0)).symm
  rw [hsum_eq, hcost, ← sub_eq_neg_add, ← Finset.sum_sub_distrib]
  unfold expectedMaxCapOn
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [← mul_sub]
  congr 1
  dsimp only [F]
  rw [maxCapValOn_max_base, maxCapValOn_erase_split boxes σ S ω v₀ hi]
  have hy_le : maxCapValOn boxes σ (S.erase i) ω v₀ ≤ σ i :=
    maxCapValOn_le boxes σ (S.erase i) ω v₀ (σ i) hv fun j hj =>
      le_trans (min_le_right _ _) (hmax j hj)
  have hpt := max_sub_max_min_eq_of_le (x := (boxes i).val (ω i)) hy_le
  linarith

/-- **Subset-Restricted Weitzman Fair-Cap Equivalence (`obligOPT_eq_expectedMaxCapOn`):**
For EVERY subset `S : Finset (Fin n)`, every fair-cap vector `σ` solving `upside (σ i) = c_i`,
and every outside option `v₀ : ℝ`:
`obligOPT boxes S v₀ = expectedMaxCapOn boxes σ S v₀`. -/
theorem obligOPT_eq_expectedMaxCapOn {n : ℕ} (boxes : Fin n → DiscreteBox)
    {σ : Fin n → ℝ} (hσ : ∀ i, (boxes i).upside (σ i) = (boxes i).cost) :
    ∀ (k : ℕ) (S : Finset (Fin n)), S.card = k → ∀ v₀ : ℝ,
      obligOPT boxes S v₀ = expectedMaxCapOn boxes σ S v₀ := by
  intro k
  induction k with
  | zero =>
      intro S hcard v₀
      have hS : S = ∅ := Finset.card_eq_zero.mp hcard
      subst hS
      rw [expectedMaxCapOn_empty]
      exact le_antisymm
        (obligOPT_le boxes ∅ v₀ v₀ le_rfl (fun _ hi => by cases hi))
        (obligOPT_ge_outside boxes ∅ v₀)
  | succ k ih =>
      intro S hcard v₀
      apply le_antisymm
      · refine obligOPT_le boxes S v₀ _ ?_ fun i hi => ?_
        · unfold expectedMaxCapOn
          have h1 : v₀ = ∑ ω : Outcome boxes, prodProb boxes ω * v₀ := by
            rw [← Finset.sum_mul, sum_prodProb, one_mul]
          conv_lhs => rw [h1]
          exact Finset.sum_le_sum fun ω _ =>
            mul_le_mul_of_nonneg_left (base_le_maxCapValOn boxes σ S ω v₀)
              (le_of_lt (prodProb_pos boxes ω))
        · have hcard' : (S.erase i).card = k := by
            have := Finset.card_erase_of_mem hi; omega
          have hsub : ∀ s : Fin (boxes i).k,
              obligOPT boxes (S.erase i) (max v₀ ((boxes i).val s)) =
                expectedMaxCapOn boxes σ (S.erase i) (max v₀ ((boxes i).val s)) :=
            fun s => ih (S.erase i) hcard' _
          simp_rw [hsub]
          exact expectedMaxCapOn_open_le boxes hσ S v₀ hi
      · have hne : S.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨iStar, hiStar, hmax⟩ := Finset.exists_max_image S σ hne
        rcases le_total (σ iStar) v₀ with hle | hge
        · have hcap_eq : ∀ ω : Outcome boxes, maxCapValOn boxes σ S ω v₀ = v₀ := fun ω =>
            le_antisymm
              (maxCapValOn_le boxes σ S ω v₀ v₀ le_rfl fun j hj =>
                le_trans (min_le_right _ _) (le_trans (hmax j hj) hle))
              (base_le_maxCapValOn boxes σ S ω v₀)
          unfold expectedMaxCapOn
          simp_rw [hcap_eq, ← Finset.sum_mul, sum_prodProb, one_mul]
          exact obligOPT_ge_outside boxes S v₀
        · have hcard' : (S.erase iStar).card = k := by
            have := Finset.card_erase_of_mem hiStar; omega
          rw [← expectedMaxCapOn_open_eq_of_max boxes hσ S v₀ hiStar hge
            (fun j hj => hmax j (Finset.mem_of_mem_erase hj))]
          have hsub : ∀ s : Fin (boxes iStar).k,
              expectedMaxCapOn boxes σ (S.erase iStar) (max v₀ ((boxes iStar).val s)) =
                obligOPT boxes (S.erase iStar) (max v₀ ((boxes iStar).val s)) :=
            fun s => (ih (S.erase iStar) hcard' _).symm
          simp_rw [hsub]
          exact obligOPT_ge_open boxes S v₀ hiStar

/-! ## Section 2: Beyhaghi–Cai (2023) Two-Order Optimality & Unique Backup Box -/

/-- Exact expected utility of a **Two-Order policy** `(bStar, ord)` on subset `S`:
- While `ord = i :: rest`: inspect box `i` (paying `c_i`); on each realization `X_i(s)`, choose
  the better of transitioning permanently to Phase 2 (obligatory Weitzman search
  `obligOPT boxes (S.erase i) (X_i(s))`) or continuing Phase 1 along `rest`;
- When `ord = []`: stop and claim the unique backup box `bStar` uninspected for `μ_{bStar}`. -/
noncomputable def twoOrderVal {n : ℕ} (boxes : Fin n → DiscreteBox)
    (S : Finset (Fin n)) (bStar : Fin n) : List (Fin n) → ℝ
  | [] => (boxes bStar).mean
  | i :: rest =>
      -(boxes i).cost +
        ∑ s : Fin (boxes i).k,
          (boxes i).prob s *
            max (obligOPT boxes (S.erase i) ((boxes i).val s))
              (twoOrderVal boxes (S.erase i) bStar rest)

/-- Soundness of Two-Order policies: every valid `(bStar, ord)` with `bStar ∈ S`,
`ord.Nodup`, and `∀ j ∈ ord, j ∈ S.erase bStar` achieves utility at most
`nonObligOPTUnconstrained boxes S hS`. -/
theorem twoOrderVal_le_nonObligOPTUnconstrained {n : ℕ} (boxes : Fin n → DiscreteBox) :
    ∀ (ord : List (Fin n)) (S : Finset (Fin n)) (hS : S.Nonempty) (bStar : Fin n),
      bStar ∈ S → ord.Nodup → (∀ j ∈ ord, j ∈ S.erase bStar) →
        twoOrderVal boxes S bStar ord ≤ nonObligOPTUnconstrained boxes S hS
  | [], S, hS, bStar, hb, _, _ => by
      dsimp only [twoOrderVal]
      exact nonObligOPTUnconstrained_ge_mean boxes S hS hb
  | i :: rest, S, hS, bStar, hb, hnd, hsub => by
      rcases List.nodup_cons.mp hnd with ⟨hni, hnd_rest⟩
      have hiS_erase : i ∈ S.erase bStar := hsub i List.mem_cons_self
      have hi_ne_b : i ≠ bStar := (Finset.mem_erase.mp hiS_erase).1
      have hiS : i ∈ S := (Finset.mem_erase.mp hiS_erase).2
      have hb' : bStar ∈ S.erase i := Finset.mem_erase.mpr ⟨hi_ne_b.symm, hb⟩
      have hne' : (S.erase i).Nonempty := ⟨bStar, hb'⟩
      have hsub' : ∀ j ∈ rest, j ∈ (S.erase i).erase bStar := fun j hj => by
        have hj1 : j ∈ S.erase bStar := hsub j (List.mem_cons_of_mem i hj)
        have hji : j ≠ i := fun heq => hni (heq ▸ hj)
        exact Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp hj1).1, Finset.mem_erase.mpr ⟨hji, (Finset.mem_erase.mp hj1).2⟩⟩
      have ih := twoOrderVal_le_nonObligOPTUnconstrained boxes rest (S.erase i) hne' bStar
        hb' hnd_rest hsub'
      dsimp only [twoOrderVal]
      refine le_trans ?_ (nonObligOPTUnconstrained_ge_open boxes S hS hiS hne')
      refine add_le_add le_rfl (Finset.sum_le_sum fun s _ => ?_)
      exact mul_le_mul_of_nonneg_left (max_le_max_left _ ih) (le_of_lt ((boxes i).prob_pos s))

/-- **Exact Existence of an Optimal Two-Order Policy (`exists_twoOrder_eq_nonObligOPTUnconstrained`):**
For every nonempty `S : Finset (Fin n)`, there exist a unique backup box `bStar ∈ S` and a
duplicate-free Phase-1 prefix `ord` (contained in `S.erase bStar`) attaining exact equality
`nonObligOPTUnconstrained boxes S hS = twoOrderVal boxes S bStar ord`. -/
theorem exists_twoOrder_eq_nonObligOPTUnconstrained {n : ℕ} (boxes : Fin n → DiscreteBox) :
    ∀ (k : ℕ) (S : Finset (Fin n)) (hS : S.Nonempty), S.card = k →
      ∃ (bStar : Fin n) (ord : List (Fin n)),
        bStar ∈ S ∧ ord.Nodup ∧ (∀ j ∈ ord, j ∈ S.erase bStar) ∧
          nonObligOPTUnconstrained boxes S hS = twoOrderVal boxes S bStar ord := by
  intro k
  induction k with
  | zero =>
      intro S hS hcard
      have := Finset.card_pos.mpr hS; omega
  | succ k ih =>
      intro S hS hcard
      classical
      obtain ⟨jMax, hjMax, hmaxMean⟩ := Finset.exists_max_image S (fun j => (boxes j).mean) hS
      let openVal : Fin n → ℝ := fun i =>
        if hne : (S.erase i).Nonempty then
          -(boxes i).cost +
            ∑ s : Fin (boxes i).k,
              (boxes i).prob s *
                max (obligOPT boxes (S.erase i) ((boxes i).val s))
                  (nonObligOPTUnconstrained boxes (S.erase i) hne)
        else (boxes jMax).mean
      obtain ⟨iStar, hiStar, hmaxOpen⟩ := Finset.exists_max_image S openVal hS
      by_cases hstop : openVal iStar ≤ (boxes jMax).mean
      · refine ⟨jMax, [], hjMax, List.nodup_nil, (fun _ h => by cases h), ?_⟩
        apply le_antisymm
        · refine nonObligOPTUnconstrained_le boxes S hS ((boxes jMax).mean) hmaxMean
            fun i hi hne => ?_
          have hi_le : openVal i ≤ (boxes jMax).mean := le_trans (hmaxOpen i hi) hstop
          simpa [openVal, hne] using hi_le
        · exact nonObligOPTUnconstrained_ge_mean boxes S hS hjMax
      · push Not at hstop
        have hne_i : (S.erase iStar).Nonempty := by
          by_contra hnot
          have : openVal iStar = (boxes jMax).mean := by simp [openVal, hnot]
          linarith
        have hcard' : (S.erase iStar).card = k := by
          have := Finset.card_erase_of_mem hiStar; omega
        obtain ⟨bStar, rest, hb', hnd_rest, hsub_rest, heq_rest⟩ :=
          ih (S.erase iStar) hne_i hcard'
        have hbS : bStar ∈ S := Finset.mem_of_mem_erase hb'
        have hi_ne_b : iStar ≠ bStar := (Finset.mem_erase.mp hb').1.symm
        have hni_rest : iStar ∉ rest := fun hmem =>
          (Finset.mem_erase.mp (Finset.mem_erase.mp (hsub_rest iStar hmem)).2).1 rfl
        have hnd : (iStar :: rest).Nodup := List.nodup_cons.mpr ⟨hni_rest, hnd_rest⟩
        have hsub : ∀ j ∈ iStar :: rest, j ∈ S.erase bStar := fun j hj => by
          rcases List.mem_cons.mp hj with rfl | hj_rest
          · exact Finset.mem_erase.mpr ⟨hi_ne_b, hiStar⟩
          · have h1 := hsub_rest j hj_rest
            exact Finset.mem_erase.mpr
              ⟨(Finset.mem_erase.mp h1).1,
               Finset.mem_of_mem_erase (Finset.mem_erase.mp h1).2⟩
        refine ⟨bStar, iStar :: rest, hbS, hnd, hsub, ?_⟩
        have hval_eq : twoOrderVal boxes S bStar (iStar :: rest) = openVal iStar := by
          dsimp only [twoOrderVal, openVal]
          simp only [hne_i, ↓reduceDIte, heq_rest]
        rw [hval_eq]
        apply le_antisymm
        · refine nonObligOPTUnconstrained_le boxes S hS (openVal iStar)
            (fun j hj => le_trans (hmaxMean j hj) (le_of_lt hstop))
            fun i hi hne => ?_
          have hle := hmaxOpen i hi
          simpa [openVal, hne] using hle
        · have hge := nonObligOPTUnconstrained_ge_open boxes S hS hiStar hne_i
          simpa [openVal, hne_i] using hge

/-- **Beyhaghi–Cai (2023) Two-Order Transition & Unique Backup Box Theorem
(`doi:10.1145/3564246.3585217`, `bc23_two_order_and_unique_backup`):**
For every nonempty finite box profile `boxes : Fin n → DiscreteBox` (`0 < n`) and outside option
`v₀ : ℝ`, there exist a **unique backup box `bStar : Fin n`** and a single duplicate-free Phase-1
inspection prefix `ord : List (Fin n)` (`bStar ∉ ord`) such that
`nonObligOPT boxes Finset.univ v₀ = max (obligOPT boxes Finset.univ v₀) (twoOrderVal boxes Finset.univ bStar ord)`. -/
theorem bc23_two_order_and_unique_backup {n : ℕ} (hn : 0 < n) (boxes : Fin n → DiscreteBox)
    (v₀ : ℝ) :
    ∃ (bStar : Fin n) (ord : List (Fin n)),
      ord.Nodup ∧ bStar ∉ ord ∧
        nonObligOPT boxes Finset.univ v₀ =
          max (obligOPT boxes Finset.univ v₀) (twoOrderVal boxes Finset.univ bStar ord) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨bStar, ord, _, hnd, hsub, heq⟩ :=
    exists_twoOrder_eq_nonObligOPTUnconstrained boxes n Finset.univ hne (by simp)
  have hnb : bStar ∉ ord := fun hmem => (Finset.mem_erase.mp (hsub bStar hmem)).1 rfl
  refine ⟨bStar, ord, hnd, hnb, ?_⟩
  rw [doval_nonObligatory_bellman_dichotomy boxes n Finset.univ hne (by simp) v₀, heq]

/-! ## Section 3: Tight `4/5 = 0.8` (Beyhaghi–Cai '23) and `(1 - 1/e)` (Beyhaghi–Kleinberg '19) -/

/-- Expected utility of the **committing policy** `Commit(b)` that commits upfront to holding box
`b` as an uninspected backup (outside option `μ_b = (boxes b).mean`) and runs Weitzman's obligatory
descending-`σ` rule on the remaining `n - 1` boxes `Finset.univ.erase b`. -/
noncomputable def committingVal {n : ℕ} (boxes : Fin n → DiscreteBox) (b : Fin n) : ℝ :=
  obligOPT boxes (Finset.univ.erase b) (boxes b).mean

/-- Optimal value among all committing policies: the best of purely obligatory Weitzman search from
outside option `0` (`obligOPT boxes Finset.univ 0`) and committing to any single backup box `b`
(`committingVal boxes b`). -/
noncomputable def bestCommittingOPT {n : ℕ} (boxes : Fin n → DiscreteBox) : ℝ :=
  Finset.univ.fold max (obligOPT boxes Finset.univ 0) (committingVal boxes)

/-- `bestCommittingOPT` dominates purely obligatory Weitzman search `obligOPT boxes Finset.univ 0`. -/
theorem obligOPT_le_bestCommittingOPT {n : ℕ} (boxes : Fin n → DiscreteBox) :
    obligOPT boxes Finset.univ 0 ≤ bestCommittingOPT boxes :=
  foldMax_ge_base Finset.univ _ _

/-- `bestCommittingOPT` dominates `committingVal boxes b` for every box `b : Fin n`. -/
theorem committingVal_le_bestCommittingOPT {n : ℕ} (boxes : Fin n → DiscreteBox) (b : Fin n) :
    committingVal boxes b ≤ bestCommittingOPT boxes :=
  foldMax_ge_mem Finset.univ _ (committingVal boxes) (Finset.mem_univ b)

/-- Every committing policy `Commit(b)` is feasible for non-obligatory search:
`committingVal boxes b ≤ nonObligOPT boxes Finset.univ 0`. -/
theorem committingVal_le_nonObligOPT {n : ℕ} (boxes : Fin n → DiscreteBox) (b : Fin n) :
    committingVal boxes b ≤ nonObligOPT boxes Finset.univ 0 := by
  have haux : ∀ (k : ℕ) (S : Finset (Fin n)), S.card = k → b ∈ S → ∀ v₀ : ℝ,
      obligOPT boxes (S.erase b) (max v₀ (boxes b).mean) ≤ nonObligOPT boxes S v₀ := by
    intro k
    induction k with
    | zero =>
        intro S hcard hb _
        have hS : S = ∅ := Finset.card_eq_zero.mp hcard
        subst hS; cases hb
    | succ k ih =>
        intro S hcard hb v₀
        refine obligOPT_le boxes (S.erase b) (max v₀ (boxes b).mean) _
          (max_le (nonObligOPT_ge_outside boxes S v₀) (nonObligOPT_ge_uninspected boxes S v₀ hb))
          fun i hi => ?_
        have hi_ne : i ≠ b := (Finset.mem_erase.mp hi).1
        have hiS : i ∈ S := (Finset.mem_erase.mp hi).2
        have hcard' : (S.erase i).card = k := by
          have := Finset.card_erase_of_mem hiS; omega
        have hb' : b ∈ S.erase i := Finset.mem_erase.mpr ⟨hi_ne.symm, hb⟩
        have herase : (S.erase b).erase i = (S.erase i).erase b := Finset.erase_right_comm
        refine le_trans ?_ (nonObligOPT_ge_open boxes S v₀ hiS)
        refine add_le_add le_rfl (Finset.sum_le_sum fun s _ => ?_)
        refine mul_le_mul_of_nonneg_left ?_ (le_of_lt ((boxes i).prob_pos s))
        rw [herase]
        have hmax_eq : max (max v₀ (boxes b).mean) ((boxes i).val s) =
            max (max v₀ ((boxes i).val s)) (boxes b).mean := by
          rw [max_right_comm]
        rw [hmax_eq]
        exact ih (S.erase i) hcard' hb' (max v₀ ((boxes i).val s))
  have h1 := haux n Finset.univ (by simp) (Finset.mem_univ b) 0
  have hmono : obligOPT boxes (Finset.univ.erase b) (boxes b).mean ≤
      obligOPT boxes (Finset.univ.erase b) (max 0 (boxes b).mean) :=
    obligOPT_monotone boxes (Finset.univ.erase b).card (Finset.univ.erase b) rfl (le_max_right _ _)
  exact le_trans hmono h1

/-- Soundness of committing policies: `bestCommittingOPT boxes ≤ nonObligOPT boxes Finset.univ 0`. -/
theorem bestCommittingOPT_le_nonObligOPT {n : ℕ} (boxes : Fin n → DiscreteBox) :
    bestCommittingOPT boxes ≤ nonObligOPT boxes Finset.univ 0 :=
  foldMax_le Finset.univ _ _ _
    (obligOPT_le_nonObligOPT boxes n Finset.univ (by simp) 0)
    fun b _ => committingVal_le_nonObligOPT boxes b

/-- Backup-decoupled conditional expectation `F_b(y) := 𝔼_{s ~ b}[max(y, max(min(X_b(s), σ_b), 0))]`. -/
noncomputable def backupCondExp (b : DiscreteBox) (y : ℝ) : ℝ :=
  ∑ s : Fin b.k, b.prob s * max y (max (min (b.val s) b.reservationPrice) 0)

/-- Backup-decoupled pointwise benchmark `g_b(y) := max(μ_b, F_b(y))`. -/
noncomputable def backupPointwiseBench (b : DiscreteBox) (y : ℝ) : ℝ :=
  max b.mean (backupCondExp b y)

/-- `backupCondExp` is monotone non-decreasing in `y`. -/
theorem backupCondExp_mono (b : DiscreteBox) {y₁ y₂ : ℝ} (h : y₁ ≤ y₂) :
    backupCondExp b y₁ ≤ backupCondExp b y₂ :=
  Finset.sum_le_sum fun s _ =>
    mul_le_mul_of_nonneg_left (max_le_max_right _ h) (le_of_lt (b.prob_pos s))

/-- `backupCondExp` is 1-Lipschitz upward: `backupCondExp b y₂ - backupCondExp b y₁ ≤ y₂ - y₁`
for `y₁ ≤ y₂`. -/
theorem backupCondExp_lipschitz_le (b : DiscreteBox) {y₁ y₂ : ℝ} (h : y₁ ≤ y₂) :
    backupCondExp b y₂ - backupCondExp b y₁ ≤ y₂ - y₁ := by
  unfold backupCondExp
  rw [← Finset.sum_sub_distrib]
  have h1 : y₂ - y₁ = ∑ s : Fin b.k, b.prob s * (y₂ - y₁) := by
    rw [← Finset.sum_mul, b.prob_sum, one_mul]
  rw [h1]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (b.prob_pos s))
  set c := max (min (b.val s) b.reservationPrice) 0
  have hle : max y₂ c ≤ max y₁ c + (y₂ - y₁) :=
    max_le (by linarith [le_max_left y₁ c]) (by linarith [le_max_right y₁ c])
  linarith

/-- `backupPointwiseBench` is 1-Lipschitz upward:
`backupPointwiseBench b y₂ - backupPointwiseBench b y₁ ≤ y₂ - y₁` for `y₁ ≤ y₂`. -/
theorem backupPointwiseBench_lipschitz_le (b : DiscreteBox) {y₁ y₂ : ℝ} (h : y₁ ≤ y₂) :
    backupPointwiseBench b y₂ - backupPointwiseBench b y₁ ≤ y₂ - y₁ := by
  unfold backupPointwiseBench
  have hF := backupCondExp_lipschitz_le b h
  have hle : max b.mean (backupCondExp b y₂) ≤ max b.mean (backupCondExp b y₁) + (y₂ - y₁) :=
    max_le (by linarith [le_max_left b.mean (backupCondExp b y₁)])
      (by linarith [le_max_right b.mean (backupCondExp b y₁)])
  linarith

/-- Backup-decoupled global benchmark over subset `S` for designated backup box `bStar`:
`𝔼_ω[max(μ_{bStar}, F_{bStar}(Y_{S \ {bStar}}(ω)))]`, where
`Y_{S \ {bStar}}(ω) = maxCapValOn boxes σ (S.erase bStar) ω 0`. -/
noncomputable def backupBenchmark {n : ℕ} (boxes : Fin n → DiscreteBox)
    (S : Finset (Fin n)) (bStar : Fin n) : ℝ :=
  let σ := fun i => (boxes i).reservationPrice
  ∑ ω : Outcome boxes, prodProb boxes ω *
    backupPointwiseBench (boxes bStar) (maxCapValOn boxes σ (S.erase bStar) ω 0)

/-- Exact representation of `obligOPT boxes S v` (`0 ≤ v`, `bStar ∈ S`) via `backupCondExp`:
`obligOPT boxes S v = 𝔼_ω[F_{bStar}(max(Y_{S \ {bStar}}(ω), v))]`. -/
theorem obligOPT_eq_expected_backupCondExp {n : ℕ} (boxes : Fin n → DiscreteBox)
    (S : Finset (Fin n)) {bStar : Fin n} (hb : bStar ∈ S) {v : ℝ} (hv : 0 ≤ v) :
    obligOPT boxes S v =
      ∑ ω : Outcome boxes, prodProb boxes ω *
        backupCondExp (boxes bStar)
          (max (maxCapValOn boxes (fun i => (boxes i).reservationPrice) (S.erase bStar) ω 0) v) := by
  let σ := fun i => (boxes i).reservationPrice
  have hσ : ∀ i, (boxes i).upside (σ i) = (boxes i).cost := fun i =>
    (boxes i).upside_reservationPrice
  rw [obligOPT_eq_expectedMaxCapOn boxes hσ S.card S rfl v]
  unfold expectedMaxCapOn
  let F : Outcome boxes → Fin (boxes bStar).k → ℝ := fun ω s =>
    max (max (maxCapValOn boxes σ (S.erase bStar) ω 0) v)
      (max (min ((boxes bStar).val s) (σ bStar)) 0)
  have hindep : ∀ ω s t, F (Function.update ω bStar t) s = F ω s := fun ω s t => by
    dsimp only [F]
    rw [maxCapValOn_update_of_notMem boxes σ (S.erase bStar) ω 0 (Finset.notMem_erase bStar S) t]
  have hpoint : ∀ ω : Outcome boxes, maxCapValOn boxes σ S ω v = F ω (ω bStar) := fun ω => by
    dsimp only [F]
    rw [maxCapValOn_erase_split boxes σ S ω v hb]
    have hmax0 : max (0 : ℝ) v = v := max_eq_right hv
    conv_lhs => rw [← hmax0, maxCapValOn_max_base]
    have hy0 : 0 ≤ max (maxCapValOn boxes σ (S.erase bStar) ω 0) v :=
      le_trans hv (le_max_right _ _)
    rcases le_total (min ((boxes bStar).val (ω bStar)) (σ bStar)) 0 with hneg | hpos
    · rw [max_eq_right hneg, max_eq_left (le_trans hneg hy0), max_eq_left hy0]
    · rw [max_eq_left hpos]
  simp_rw [hpoint]
  exact sum_prodProb_fubini boxes bStar F hindep

/-- **Backup-Decoupled Upper Bound for Every Two-Order Policy (`twoOrderVal_le_backupBenchmark`):**
When all box values are nonnegative (`∀ i s, 0 ≤ (boxes i).val s`), every valid Two-Order policy
`(bStar, ord)` on `S` satisfies `twoOrderVal boxes S bStar ord ≤ backupBenchmark boxes S bStar`. -/
theorem twoOrderVal_le_backupBenchmark {n : ℕ} (boxes : Fin n → DiscreteBox)
    (hnn : ∀ i s, 0 ≤ (boxes i).val s) :
    ∀ (ord : List (Fin n)) (S : Finset (Fin n)) (bStar : Fin n),
      bStar ∈ S → ord.Nodup → (∀ j ∈ ord, j ∈ S.erase bStar) →
        twoOrderVal boxes S bStar ord ≤ backupBenchmark boxes S bStar
  | [], S, bStar, _, _, _ => by
      dsimp only [twoOrderVal, backupBenchmark]
      have h1 : (boxes bStar).mean =
          ∑ ω : Outcome boxes, prodProb boxes ω * (boxes bStar).mean := by
        rw [← Finset.sum_mul, sum_prodProb, one_mul]
      rw [h1]
      exact Finset.sum_le_sum fun ω _ =>
        mul_le_mul_of_nonneg_left (le_max_left _ _) (le_of_lt (prodProb_pos boxes ω))
  | i :: rest, S, bStar, hb, hnd, hsub => by
      let σ := fun m => (boxes m).reservationPrice
      rcases List.nodup_cons.mp hnd with ⟨hni, hnd_rest⟩
      have hi_eb : i ∈ S.erase bStar := hsub i List.mem_cons_self
      have hi_ne_b : i ≠ bStar := (Finset.mem_erase.mp hi_eb).1
      have hiS : i ∈ S := (Finset.mem_erase.mp hi_eb).2
      have hb' : bStar ∈ S.erase i := Finset.mem_erase.mpr ⟨hi_ne_b.symm, hb⟩
      have hsub' : ∀ j ∈ rest, j ∈ (S.erase i).erase bStar := fun j hj => by
        have h1 := hsub j (List.mem_cons_of_mem i hj)
        have hji : j ≠ i := fun heq => hni (heq ▸ hj)
        exact Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp h1).1, Finset.mem_erase.mpr ⟨hji, (Finset.mem_erase.mp h1).2⟩⟩
      have ih := twoOrderVal_le_backupBenchmark boxes hnn rest (S.erase i) bStar hb' hnd_rest hsub'
      let Y' : Outcome boxes → ℝ :=
        fun ω => maxCapValOn boxes σ ((S.erase i).erase bStar) ω 0
      have hstep : ∀ s : Fin (boxes i).k,
          max (obligOPT boxes (S.erase i) ((boxes i).val s))
              (twoOrderVal boxes (S.erase i) bStar rest) ≤
            ∑ ω : Outcome boxes, prodProb boxes ω *
              backupPointwiseBench (boxes bStar) (max (Y' ω) ((boxes i).val s)) := fun s => by
        refine max_le ?_ ?_
        · rw [obligOPT_eq_expected_backupCondExp boxes (S.erase i) hb' (hnn i s)]
          exact Finset.sum_le_sum fun ω _ =>
            mul_le_mul_of_nonneg_left (le_max_right _ _) (le_of_lt (prodProb_pos boxes ω))
        · refine le_trans ih ?_
          unfold backupBenchmark
          refine Finset.sum_le_sum fun ω _ =>
            mul_le_mul_of_nonneg_left ?_ (le_of_lt (prodProb_pos boxes ω))
          exact max_le_max_left _ (backupCondExp_mono (boxes bStar) (le_max_left _ _))
      dsimp only [twoOrderVal]
      have h1 : -(boxes i).cost +
          ∑ s : Fin (boxes i).k, (boxes i).prob s *
            max (obligOPT boxes (S.erase i) ((boxes i).val s))
              (twoOrderVal boxes (S.erase i) bStar rest) ≤
          -(boxes i).cost +
          ∑ s : Fin (boxes i).k, (boxes i).prob s *
            (∑ ω : Outcome boxes, prodProb boxes ω *
              backupPointwiseBench (boxes bStar) (max (Y' ω) ((boxes i).val s))) :=
        add_le_add le_rfl (Finset.sum_le_sum fun s _ =>
          mul_le_mul_of_nonneg_left (hstep s) (le_of_lt ((boxes i).prob_pos s)))
      refine le_trans h1 ?_
      let F : Outcome boxes → Fin (boxes i).k → ℝ :=
        fun ω s => backupPointwiseBench (boxes bStar) (max (Y' ω) ((boxes i).val s))
      have hindep : ∀ ω s t, F (Function.update ω i t) s = F ω s := fun ω s t => by
        dsimp only [F, Y']
        have hni_eb : i ∉ (S.erase i).erase bStar :=
          fun hmem => (Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).1 rfl
        rw [maxCapValOn_update_of_notMem boxes σ ((S.erase i).erase bStar) ω 0 hni_eb t]
      rw [sum_prob_mul_sum_prodProb boxes i F hindep]
      have hcost : (boxes i).cost =
          ∑ ω : Outcome boxes, prodProb boxes ω * max ((boxes i).val (ω i) - σ i) 0 := by
        rw [← (boxes i).upside_reservationPrice, DiscreteBox.upside]
        exact (sum_prodProb_coord boxes i (fun s => max ((boxes i).val s - σ i) 0)).symm
      rw [hcost, ← sub_eq_neg_add, ← Finset.sum_sub_distrib]
      unfold backupBenchmark
      refine Finset.sum_le_sum fun ω _ => ?_
      rw [← mul_sub]
      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (prodProb_pos boxes ω))
      dsimp only [F, Y']
      have herase : (S.erase i).erase bStar = (S.erase bStar).erase i := Finset.erase_right_comm
      rw [herase, maxCapValOn_erase_split boxes σ (S.erase bStar) ω 0 hi_eb]
      set y := maxCapValOn boxes σ ((S.erase bStar).erase i) ω 0
      set x := (boxes i).val (ω i)
      have hle_arg : max y (min x (σ i)) ≤ max y x := max_le_max_left y (min_le_left x (σ i))
      have hlip := backupPointwiseBench_lipschitz_le (boxes bStar) hle_arg
      have hinc := max_sub_max_min_le y x (σ i)
      linarith

/-- **Beyhaghi–Cai (2023) Pointwise Quadratic Weighting Lemma (`bc23_quadratic_weighting_lemma`):**
For all `μ, m, y, f : ℝ` with `0 < μ`, `0 ≤ m ≤ μ`, `0 ≤ y`, and `m ≤ f ≤ y + m`:
1. `((μ^2 - m^2) * max μ y + (μ * m) * f) ≥ μ^2 * max μ f`, and
2. `(μ^2 - m^2) + μ * m ≤ (5 / 4) * μ^2`. -/
theorem bc23_quadratic_weighting_lemma {μ m y f : ℝ}
    (hμ : 0 < μ) (hm0 : 0 ≤ m) (hmμ : m ≤ μ) (_hy : 0 ≤ y)
    (hf_ge : m ≤ f) (hf_le : f ≤ y + m) :
    μ ^ 2 * max μ f ≤ (μ ^ 2 - m ^ 2) * max μ y + (μ * m) * f ∧
    (μ ^ 2 - m ^ 2) + μ * m ≤ (5 / 4 : ℝ) * μ ^ 2 := by
  have hW1 : 0 ≤ μ ^ 2 - m ^ 2 := by nlinarith
  have hW2 : 0 ≤ μ * m := mul_nonneg (le_of_lt hμ) hm0
  refine ⟨?_, by nlinarith [sq_nonneg (m - μ / 2)]⟩
  rw [mul_max_of_nonneg _ _ (sq_nonneg μ)]
  refine max_le ?_ ?_
  · have h1 : (μ ^ 2 - m ^ 2) * μ ≤ (μ ^ 2 - m ^ 2) * max μ y :=
      mul_le_mul_of_nonneg_left (le_max_left μ y) hW1
    have h2 : (μ * m) * m ≤ (μ * m) * f := mul_le_mul_of_nonneg_left hf_ge hW2
    nlinarith
  · have hkey : μ * f ≤ (μ + m) * max μ y := by
      rcases le_total y μ with hle | hge
      · rw [max_eq_left hle]; nlinarith
      · rw [max_eq_right hge]; nlinarith
    have hdiff : (μ ^ 2 - m ^ 2) * max μ y + (μ * m) * f - μ ^ 2 * f =
        (μ - m) * ((μ + m) * max μ y - μ * f) := by ring
    nlinarith

/-- **Beyhaghi–Cai (2023) Tight `4/5 = 0.8` Committing-Policy Bound
(`doi:10.1145/3564246.3585217`, `bc23_committing_four_fifths_bound`):**
For EVERY `n : ℕ` and EVERY nonnegative finite-support box profile `boxes : Fin n → DiscreteBox`:
`(4 / 5 : ℝ) * nonObligOPT boxes Finset.univ 0 ≤ bestCommittingOPT boxes`. -/
theorem bc23_committing_four_fifths_bound {n : ℕ} (boxes : Fin n → DiscreteBox)
    (hnn : ∀ i s, 0 ≤ (boxes i).val s) :
    (4 / 5 : ℝ) * nonObligOPT boxes Finset.univ 0 ≤ bestCommittingOPT boxes := by
  by_cases hn : n = 0
  · subst hn
    have h0 : nonObligOPT boxes Finset.univ 0 = 0 := by
      have hempty : (Finset.univ : Finset (Fin 0)) = ∅ := rfl
      rw [hempty]
      exact le_antisymm
        (nonObligOPT_le boxes ∅ 0 0 le_rfl (fun _ h => by cases h) (fun _ h => by cases h))
        (nonObligOPT_ge_outside boxes ∅ 0)
    have hbc : 0 ≤ bestCommittingOPT boxes :=
      le_trans (obligOPT_ge_outside boxes Finset.univ 0) (obligOPT_le_bestCommittingOPT boxes)
    rw [h0]; linarith
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    obtain ⟨bStar, ord, hnd, hnb, hopt⟩ := bc23_two_order_and_unique_backup hn_pos boxes 0
    rw [hopt, mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4 / 5)]
    refine max_le ?_ ?_
    · have hob_nn : 0 ≤ obligOPT boxes Finset.univ 0 := obligOPT_ge_outside boxes Finset.univ 0
      linarith [obligOPT_le_bestCommittingOPT boxes]
    · have hsub : ∀ j ∈ ord, j ∈ Finset.univ.erase bStar := fun j hj =>
        Finset.mem_erase.mpr ⟨fun heq => hnb (heq ▸ hj), Finset.mem_univ j⟩
      have hbench : twoOrderVal boxes Finset.univ bStar ord ≤
          backupBenchmark boxes Finset.univ bStar :=
        twoOrderVal_le_backupBenchmark boxes hnn ord Finset.univ bStar
          (Finset.mem_univ bStar) hnd hsub
      refine le_trans (mul_le_mul_of_nonneg_left hbench (by norm_num : (0 : ℝ) ≤ 4 / 5)) ?_
      let σ := fun i => (boxes i).reservationPrice
      have hσ : ∀ i, (boxes i).upside (σ i) = (boxes i).cost := fun i =>
        (boxes i).upside_reservationPrice
      let b := boxes bStar
      let μ := b.mean
      let m := ∑ s : Fin b.k, b.prob s * max (min (b.val s) b.reservationPrice) 0
      have hμ_nn : 0 ≤ μ := Finset.sum_nonneg fun s _ =>
        mul_nonneg (le_of_lt (b.prob_pos s)) (hnn bStar s)
      have hm_nn : 0 ≤ m := Finset.sum_nonneg fun s _ =>
        mul_nonneg (le_of_lt (b.prob_pos s)) (le_max_right _ _)
      have hm_le_μ : m ≤ μ := Finset.sum_le_sum fun s _ =>
        mul_le_mul_of_nonneg_left (max_le (min_le_left _ _) (hnn bStar s))
          (le_of_lt (b.prob_pos s))
      let Y : Outcome boxes → ℝ :=
        fun ω => maxCapValOn boxes σ (Finset.univ.erase bStar) ω 0
      have hY_nn : ∀ ω, 0 ≤ Y ω := fun ω =>
        base_le_maxCapValOn boxes σ (Finset.univ.erase bStar) ω 0
      have hCommit_eq : committingVal boxes bStar =
          ∑ ω : Outcome boxes, prodProb boxes ω * max μ (Y ω) := by
        unfold committingVal
        rw [obligOPT_eq_expectedMaxCapOn boxes hσ (Finset.univ.erase bStar).card
          (Finset.univ.erase bStar) rfl μ]
        unfold expectedMaxCapOn
        refine Finset.sum_congr rfl fun ω _ => ?_
        congr 1
        have h0μ : max (0 : ℝ) μ = μ := max_eq_right hμ_nn
        conv_lhs => rw [← h0μ, maxCapValOn_max_base, max_comm]
      have hOblig_eq : obligOPT boxes Finset.univ 0 =
          ∑ ω : Outcome boxes, prodProb boxes ω * backupCondExp b (Y ω) := by
        rw [obligOPT_eq_expected_backupCondExp boxes Finset.univ (Finset.mem_univ bStar) le_rfl]
        refine Finset.sum_congr rfl fun ω _ => ?_
        congr 2
        exact max_eq_left (hY_nn ω)
      rcases eq_or_lt_of_le hμ_nn with hμ0 | hμ_pos
      · have hm0 : m = 0 := le_antisymm (hμ0 ▸ hm_le_μ) hm_nn
        have hK0 : ∀ s : Fin b.k, max (min (b.val s) b.reservationPrice) 0 = 0 := fun s => by
          by_contra hne
          have hpos : 0 < max (min (b.val s) b.reservationPrice) 0 :=
            lt_of_le_of_ne (le_max_right _ _) (Ne.symm hne)
          have hterm : 0 < b.prob s * max (min (b.val s) b.reservationPrice) 0 :=
            mul_pos (b.prob_pos s) hpos
          have hle_sum : b.prob s * max (min (b.val s) b.reservationPrice) 0 ≤ m :=
            Finset.single_le_sum (f := fun t => b.prob t * max (min (b.val t) b.reservationPrice) 0)
              (fun t _ => mul_nonneg (le_of_lt (b.prob_pos t)) (le_max_right _ _))
              (Finset.mem_univ s)
          linarith
        have hbench_eq : backupBenchmark boxes Finset.univ bStar = obligOPT boxes Finset.univ 0 := by
          rw [hOblig_eq]
          unfold backupBenchmark backupPointwiseBench backupCondExp
          refine Finset.sum_congr rfl fun ω _ => ?_
          congr 1
          have hce : (∑ s : Fin b.k, b.prob s * max (Y ω) (max (min (b.val s) b.reservationPrice) 0)) =
              Y ω := by
            simp_rw [hK0, max_eq_left (hY_nn ω), ← Finset.sum_mul, b.prob_sum, one_mul]
          rw [hce]
          change max μ (Y ω) = Y ω
          rw [← hμ0]
          exact max_eq_right (hY_nn ω)
        rw [hbench_eq]
        have hob_nn : 0 ≤ obligOPT boxes Finset.univ 0 := obligOPT_ge_outside boxes Finset.univ 0
        linarith [obligOPT_le_bestCommittingOPT boxes]
      · have hW1 : 0 ≤ μ ^ 2 - m ^ 2 := by nlinarith
        have hW2 : 0 ≤ μ * m := mul_nonneg (le_of_lt hμ_pos) hm_nn
        have hD_pos : 0 < (μ ^ 2 - m ^ 2) + μ * m := by nlinarith
        have hD_le : (μ ^ 2 - m ^ 2) + μ * m ≤ (5 / 4 : ℝ) * μ ^ 2 := by
          nlinarith [sq_nonneg (m - μ / 2)]
        have hpt_comb : ∀ ω : Outcome boxes,
            μ ^ 2 * backupPointwiseBench b (Y ω) ≤
              (μ ^ 2 - m ^ 2) * max μ (Y ω) + (μ * m) * backupCondExp b (Y ω) := fun ω => by
          have hf_ge : m ≤ backupCondExp b (Y ω) :=
            Finset.sum_le_sum fun s _ =>
              mul_le_mul_of_nonneg_left (le_max_right _ _) (le_of_lt (b.prob_pos s))
          have hf_le : backupCondExp b (Y ω) ≤ Y ω + m := by
            have h1 : Y ω + m =
                ∑ s : Fin b.k, b.prob s * (Y ω + max (min (b.val s) b.reservationPrice) 0) := by
              simp_rw [mul_add]
              rw [Finset.sum_add_distrib, ← Finset.sum_mul, b.prob_sum, one_mul]
            rw [h1]
            refine Finset.sum_le_sum fun s _ =>
              mul_le_mul_of_nonneg_left ?_ (le_of_lt (b.prob_pos s))
            exact max_le (by linarith [le_max_right (min (b.val s) b.reservationPrice) 0])
              (by linarith [hY_nn ω])
          exact (bc23_quadratic_weighting_lemma hμ_pos hm_nn hm_le_μ (hY_nn ω) hf_ge hf_le).1
        have hsum_ineq : μ ^ 2 * backupBenchmark boxes Finset.univ bStar ≤
            (μ ^ 2 - m ^ 2) * committingVal boxes bStar +
              (μ * m) * obligOPT boxes Finset.univ 0 := by
          rw [hCommit_eq, hOblig_eq]
          unfold backupBenchmark
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun ω _ => ?_
          have h := mul_le_mul_of_nonneg_left (hpt_comb ω) (le_of_lt (prodProb_pos boxes ω))
          linarith
        have hcomb_le : (μ ^ 2 - m ^ 2) * committingVal boxes bStar +
            (μ * m) * obligOPT boxes Finset.univ 0 ≤
            ((μ ^ 2 - m ^ 2) + μ * m) * bestCommittingOPT boxes := by
          have h1 := mul_le_mul_of_nonneg_left (committingVal_le_bestCommittingOPT boxes bStar) hW1
          have h2 := mul_le_mul_of_nonneg_left (obligOPT_le_bestCommittingOPT boxes) hW2
          linarith
        have hbc_nn : 0 ≤ bestCommittingOPT boxes :=
          le_trans (obligOPT_ge_outside boxes Finset.univ 0) (obligOPT_le_bestCommittingOPT boxes)
        have hfinal : μ ^ 2 * backupBenchmark boxes Finset.univ bStar ≤
            (5 / 4 : ℝ) * μ ^ 2 * bestCommittingOPT boxes :=
          le_trans (le_trans hsum_ineq hcomb_le) (mul_le_mul_of_nonneg_right hD_le hbc_nn)
        have hμ2_pos : 0 < μ ^ 2 := sq_pos_of_pos hμ_pos
        nlinarith

/-- Strict numerical comparison `1 - e⁻¹ < 4 / 5` (proved from Mathlib's `Real.exp_one_lt_d9`). -/
theorem one_sub_inv_exp_lt_four_fifths : 1 - (Real.exp 1)⁻¹ < (4 / 5 : ℝ) := by
  have he_lt : Real.exp 1 < 5 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hinv : (5 : ℝ)⁻¹ < (Real.exp 1)⁻¹ :=
    (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 5) he_pos).mpr he_lt
  linarith

/-- **Beyhaghi–Kleinberg (2019) `(1 - 1/e)` Committing-Policy Bound
(`doi:10.1145/3328526.3329626`, `bk19_committing_one_minus_inv_e_bound`):**
For EVERY `n : ℕ` and EVERY nonnegative finite-support box profile `boxes : Fin n → DiscreteBox`:
`(1 - e⁻¹) * nonObligOPT boxes Finset.univ 0 ≤ bestCommittingOPT boxes`. -/
theorem bk19_committing_one_minus_inv_e_bound {n : ℕ} (boxes : Fin n → DiscreteBox)
    (hnn : ∀ i s, 0 ≤ (boxes i).val s) :
    (1 - (Real.exp 1)⁻¹) * nonObligOPT boxes Finset.univ 0 ≤ bestCommittingOPT boxes := by
  have hopt_nn : 0 ≤ nonObligOPT boxes Finset.univ 0 := nonObligOPT_ge_outside boxes Finset.univ 0
  have hcmp := le_of_lt one_sub_inv_exp_lt_four_fifths
  exact le_trans (mul_le_mul_of_nonneg_right hcmp hopt_nn)
    (bc23_committing_four_fifths_bound boxes hnn)

/-- Classical Poisson-limit upper bound `(1 - 1 / m)^m ≤ e⁻¹` (via `Real.add_one_le_exp`),
underpinning the Beyhaghi–Kleinberg (2019) `(1 - 1/e)` prophet-reduction benchmark. -/
theorem one_sub_inv_pow_le_inv_exp {m : ℕ} (hm : 1 ≤ m) :
    (1 - (m : ℝ)⁻¹) ^ m ≤ (Real.exp 1)⁻¹ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hnn : 0 ≤ 1 - (m : ℝ)⁻¹ := by
    have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hinv : (m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    linarith
  have hstep : 1 - (m : ℝ)⁻¹ ≤ Real.exp (-(m : ℝ)⁻¹) := by
    have h := Real.add_one_le_exp (-(m : ℝ)⁻¹)
    linarith
  calc (1 - (m : ℝ)⁻¹) ^ m
      ≤ (Real.exp (-(m : ℝ)⁻¹)) ^ m := pow_le_pow_left₀ hnn hstep m
    _ = Real.exp ((m : ℝ) * -(m : ℝ)⁻¹) := by rw [← Real.exp_nat_mul]
    _ = Real.exp (-1) := by congr 1; field_simp
    _ = (Real.exp 1)⁻¹ := Real.exp_neg 1

/-- Explicit `2`-box family `bc23TightBoxes M hM` (`M ≥ 2`) demonstrating exact tightness of
Beyhaghi–Cai's `4/5 = 0.8` committing-policy bound:
- Box `0`: `{0, M}` with probabilities `(1 - 1/M, 1/M)` and cost `c₀ = 1/2` (`μ₀ = 1`, `σ₀ = M/2`);
- Box `1`: `{0, 1}` with probabilities `(1/2, 1/2)` and cost `c₁ = 0` (`μ₁ = 1/2`, `σ₁ = 1`). -/
noncomputable def bc23TightBoxes (M : ℝ) (hM : 2 ≤ M) : Fin 2 → DiscreteBox
  | 0 =>
      { k := 2
        hk := by omega
        val := fun s => if s.1 = 0 then 0 else M
        prob := fun s => if s.1 = 0 then 1 - 1 / M else 1 / M
        prob_pos := fun s => by
          fin_cases s
          · simp only [↓reduceIte]
            have h1 : 1 / M ≤ (1 / 2 : ℝ) := by
              rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
            linarith
          · simp only [one_ne_zero, ↓reduceIte]
            exact div_pos one_pos (by linarith)
        prob_sum := by simp [Fin.sum_univ_two]
        cost := 1 / 2
        cost_nonneg := by norm_num }
  | 1 =>
      { k := 2
        hk := by omega
        val := fun s => if s.1 = 0 then 0 else 1
        prob := fun _ => 1 / 2
        prob_pos := fun _ => by norm_num
        prob_sum := by simp
        cost := 0
        cost_nonneg := le_rfl }

/-- Exact closed-form evaluation and tightness of `bc23TightBoxes M hM`:
1. `obligOPT (bc23TightBoxes M hM) Finset.univ 0 = 1 - 1 / (2 * M)`,
2. `committingVal (bc23TightBoxes M hM) 0 = 1`,
3. `committingVal (bc23TightBoxes M hM) 1 = 1 - 1 / (2 * M)`,
4. `bestCommittingOPT (bc23TightBoxes M hM) = 1`,
5. `nonObligOPT (bc23TightBoxes M hM) Finset.univ 0 = (5 * M - 2) / (4 * M)`,
6. Asymptotic tightness: for every `ε > 0`, there exists `M ≥ 2` such that
   `bestCommittingOPT (bc23TightBoxes M hM) < (4 / 5 + ε) * nonObligOPT (bc23TightBoxes M hM) Finset.univ 0`. -/
theorem bc23_four_fifths_tight_family :
    (∀ (M : ℝ) (hM : 2 ≤ M),
      obligOPT (bc23TightBoxes M hM) Finset.univ 0 = 1 - 1 / (2 * M) ∧
      committingVal (bc23TightBoxes M hM) 0 = 1 ∧
      committingVal (bc23TightBoxes M hM) 1 = 1 - 1 / (2 * M) ∧
      bestCommittingOPT (bc23TightBoxes M hM) = 1 ∧
      nonObligOPT (bc23TightBoxes M hM) Finset.univ 0 = (5 * M - 2) / (4 * M)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ (M : ℝ) (hM : 2 ≤ M),
      bestCommittingOPT (bc23TightBoxes M hM) <
        (4 / 5 + ε) * nonObligOPT (bc23TightBoxes M hM) Finset.univ 0) := by
  have hmain : ∀ (M : ℝ) (hM : 2 ≤ M),
      obligOPT (bc23TightBoxes M hM) Finset.univ 0 = 1 - 1 / (2 * M) ∧
      committingVal (bc23TightBoxes M hM) 0 = 1 ∧
      committingVal (bc23TightBoxes M hM) 1 = 1 - 1 / (2 * M) ∧
      bestCommittingOPT (bc23TightBoxes M hM) = 1 ∧
      nonObligOPT (bc23TightBoxes M hM) Finset.univ 0 = (5 * M - 2) / (4 * M) := by
    intro M hM
    let B := bc23TightBoxes M hM
    have hM_pos : 0 < M := by linarith
    have hM_ne : M ≠ 0 := ne_of_gt hM_pos
    have hmean0 : (B 0).mean = 1 := by
      unfold DiscreteBox.mean
      dsimp only [B, bc23TightBoxes]
      erw [Fin.sum_univ_two]
      simp only [Fin.val_zero, ↓reduceIte, mul_zero, zero_add, Fin.val_one, one_ne_zero]
      field_simp
    have hmean1 : (B 1).mean = 1 / 2 := by
      unfold DiscreteBox.mean
      dsimp only [B, bc23TightBoxes]
      erw [Fin.sum_univ_two]
      norm_num
    let σ : Fin 2 → ℝ := fun i => if i.1 = 0 then M / 2 else 1
    have hσ : ∀ i, (B i).upside (σ i) = (B i).cost := fun i => by
      fin_cases i
      · unfold DiscreteBox.upside
        dsimp only [B, bc23TightBoxes, σ]
        erw [Fin.sum_univ_two]
        simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero]
        rw [max_eq_right (by linarith : (0 : ℝ) - M / 2 ≤ 0),
            max_eq_left (by linarith : (0 : ℝ) ≤ M - M / 2)]
        field_simp; ring
      · unfold DiscreteBox.upside
        dsimp only [B, bc23TightBoxes, σ]
        erw [Fin.sum_univ_two]
        norm_num
    have herase0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    have herase1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    have h00 : ∀ u : ℝ, obligOPT B ∅ u = u := fun u =>
      le_antisymm (obligOPT_le B ∅ u u le_rfl (fun _ h => by cases h))
        (obligOPT_ge_outside B ∅ u)
    -- Single-box obligatory optima on `{0}` and `{1}`
    have hob_sing0 : ∀ v : ℝ, obligOPT B {0} v =
        max v (-(1 / 2) + (1 - 1 / M) * max v 0 + (1 / M) * max v M) := fun v => by
      have he : ({0} : Finset (Fin 2)).erase 0 = ∅ := by decide
      have hopen0_eq : -(B 0).cost +
          ∑ s : Fin (B 0).k, (B 0).prob s * obligOPT B (({0} : Finset (Fin 2)).erase 0)
            (max v ((B 0).val s)) =
          -(1 / 2) + (1 - 1 / M) * max v 0 + (1 / M) * max v M := by
        rw [he]
        simp_rw [h00]
        dsimp only [B, bc23TightBoxes]
        erw [Fin.sum_univ_two]
        simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero]
        ring
      apply le_antisymm
      · refine obligOPT_le B {0} v _ (le_max_left _ _) fun i hi => ?_
        have hi0 : i = 0 := Finset.mem_singleton.mp hi
        subst hi0; rw [hopen0_eq]; exact le_max_right _ _
      · refine max_le (obligOPT_ge_outside B {0} v) ?_
        rw [← hopen0_eq]
        exact obligOPT_ge_open B {0} v (Finset.mem_singleton_self 0)
    have hob_sing1 : ∀ v : ℝ, obligOPT B {1} v =
        max v ((1 / 2) * max v 0 + (1 / 2) * max v 1) := fun v => by
      have he : ({1} : Finset (Fin 2)).erase 1 = ∅ := by decide
      have hopen1_eq : -(B 1).cost +
          ∑ s : Fin (B 1).k, (B 1).prob s * obligOPT B (({1} : Finset (Fin 2)).erase 1)
            (max v ((B 1).val s)) =
          (1 / 2) * max v 0 + (1 / 2) * max v 1 := by
        rw [he]
        simp_rw [h00]
        dsimp only [B, bc23TightBoxes]
        erw [Fin.sum_univ_two]
        simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero, neg_zero, zero_add]
      apply le_antisymm
      · refine obligOPT_le B {1} v _ (le_max_left _ _) fun i hi => ?_
        have hi1 : i = 1 := Finset.mem_singleton.mp hi
        subst hi1; rw [hopen1_eq]; exact le_max_right _ _
      · refine max_le (obligOPT_ge_outside B {1} v) ?_
        rw [← hopen1_eq]
        exact obligOPT_ge_open B {1} v (Finset.mem_singleton_self 1)
    -- Evaluate `committingVal B 0 = 1`
    have hC0 : committingVal B 0 = 1 := by
      unfold committingVal
      rw [herase0, hmean0, hob_sing1]
      norm_num
    -- Evaluate `committingVal B 1 = 1 - 1 / (2 * M)`
    have hC1 : committingVal B 1 = 1 - 1 / (2 * M) := by
      unfold committingVal
      rw [herase1, hmean1, hob_sing0]
      rw [max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2),
          max_eq_right (by linarith : (1 / 2 : ℝ) ≤ M)]
      have hge : (1 / 2 : ℝ) ≤ -(1 / 2) + (1 - 1 / M) * (1 / 2) + 1 / M * M := by
        have h1 : 1 / M * M = 1 := by field_simp
        have h2 : 1 / M ≤ (1 / 2 : ℝ) := by
          rw [div_le_div_iff₀ hM_pos (by norm_num)]; linarith
        linarith
      rw [max_eq_right hge]
      field_simp; ring
    -- Evaluate `obligOPT B Finset.univ 0 = 1 - 1 / (2 * M)` using Weitzman's `expectedMaxCapOn`
    have hOblig : obligOPT B Finset.univ 0 = 1 - 1 / (2 * M) := by
      have hopen0 := expectedMaxCapOn_open_eq_of_max B hσ Finset.univ 0
        (Finset.mem_univ (0 : Fin 2)) (by dsimp [σ]; linarith) fun j hj => by
          rw [herase0] at hj
          have hj1 : j = 1 := Finset.mem_singleton.mp hj
          subst hj1; dsimp [σ]; linarith
      rw [obligOPT_eq_expectedMaxCapOn B hσ 2 Finset.univ (by simp) 0, ← hopen0]
      rw [herase0]
      have hsub : ∀ s : Fin (B 0).k,
          expectedMaxCapOn B σ {1} (max 0 ((B 0).val s)) =
            obligOPT B {1} (max 0 ((B 0).val s)) := fun s =>
        (obligOPT_eq_expectedMaxCapOn B hσ 1 {1} (by simp) _).symm
      simp_rw [hsub]
      dsimp only [B, bc23TightBoxes]
      erw [Fin.sum_univ_two]
      simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero]
      rw [hob_sing1, hob_sing1]
      rw [max_self, max_eq_right (by linarith : (0 : ℝ) ≤ M),
          max_eq_left (by linarith : (0 : ℝ) ≤ M),
          max_eq_left (by linarith : (1 : ℝ) ≤ M)]
      have hM_half : (1 / 2 : ℝ) * M + (1 / 2) * M = M := by ring
      rw [hM_half, max_self]
      norm_num
      field_simp; ring
    -- Evaluate `bestCommittingOPT B = 1`
    have hBC : bestCommittingOPT B = 1 := by
      apply le_antisymm
      · refine foldMax_le Finset.univ _ 1 _ ?_ fun b _ => ?_
        · rw [hOblig]
          have hpos : 0 < 1 / (2 * M) := div_pos one_pos (by linarith)
          linarith
        · fin_cases b
          · change committingVal B 0 ≤ 1; rw [hC0]
          · change committingVal B 1 ≤ 1; rw [hC1]
            have hpos : 0 < 1 / (2 * M) := div_pos one_pos (by linarith)
            linarith
      · rw [← hC0]
        exact committingVal_le_bestCommittingOPT B 0
    -- Evaluate `nonObligOPT B Finset.univ 0 = (5 * M - 2) / (4 * M)`
    have hNO_sing0 : ∀ v : ℝ, nonObligOPT B {0} v =
        max (max v 1) (-(1 / 2) + (1 - 1 / M) * max v 0 + (1 / M) * max v M) := fun v => by
      have hne0 : ({0} : Finset (Fin 2)).Nonempty := ⟨0, Finset.mem_singleton_self 0⟩
      rw [doval_nonObligatory_bellman_dichotomy B 1 {0} hne0 (by simp) v, hob_sing0]
      have hunc0 : nonObligOPTUnconstrained B {0} hne0 = 1 := by
        apply le_antisymm
        · refine nonObligOPTUnconstrained_le B {0} hne0 1
            (fun j hj => by rw [Finset.mem_singleton.mp hj, hmean0])
            fun i hi hne => by
              rw [Finset.mem_singleton.mp hi] at hne
              have : ({0} : Finset (Fin 2)).erase 0 = ∅ := by decide
              rw [this] at hne; exact absurd hne (Finset.not_nonempty_empty)
        · rw [← hmean0]
          exact nonObligOPTUnconstrained_ge_mean B {0} hne0 (Finset.mem_singleton_self 0)
      rw [hunc0]
      rw [max_right_comm]
    have hNO_sing1 : ∀ v : ℝ, nonObligOPT B {1} v =
        max (max v (1 / 2)) ((1 / 2) * max v 0 + (1 / 2) * max v 1) := fun v => by
      have hne1 : ({1} : Finset (Fin 2)).Nonempty := ⟨1, Finset.mem_singleton_self 1⟩
      rw [doval_nonObligatory_bellman_dichotomy B 1 {1} hne1 (by simp) v, hob_sing1]
      have hunc1 : nonObligOPTUnconstrained B {1} hne1 = 1 / 2 := by
        apply le_antisymm
        · refine nonObligOPTUnconstrained_le B {1} hne1 (1 / 2)
            (fun j hj => by rw [Finset.mem_singleton.mp hj, hmean1])
            fun i hi hne => by
              rw [Finset.mem_singleton.mp hi] at hne
              have : ({1} : Finset (Fin 2)).erase 1 = ∅ := by decide
              rw [this] at hne; exact absurd hne (Finset.not_nonempty_empty)
        · rw [← hmean1]
          exact nonObligOPTUnconstrained_ge_mean B {1} hne1 (Finset.mem_singleton_self 1)
      rw [hunc1]
      rw [max_right_comm]
    have hOpen1_val : -(B 1).cost +
        ∑ s : Fin (B 1).k, (B 1).prob s * nonObligOPT B (Finset.univ.erase 1) (max 0 ((B 1).val s)) =
        (5 * M - 2) / (4 * M) := by
      rw [herase1]
      dsimp only [B, bc23TightBoxes]
      erw [Fin.sum_univ_two]
      simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero, neg_zero, zero_add]
      rw [max_self, max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
      rw [hNO_sing0 0, hNO_sing0 1]
      have hAt0 : max (max (0 : ℝ) 1) (-(1 / 2) + (1 - 1 / M) * max 0 0 + 1 / M * max 0 M) = 1 := by
        rw [max_self, max_eq_right (by norm_num : (0 : ℝ) ≤ 1),
            max_eq_right (by linarith : (0 : ℝ) ≤ M)]
        have h1 : 1 / M * M = 1 := by field_simp
        rw [h1]; norm_num
      have hAt1 : max (max (1 : ℝ) 1) (-(1 / 2) + (1 - 1 / M) * max 1 0 + 1 / M * max 1 M) =
          3 / 2 - 1 / M := by
        rw [max_self, max_eq_left (by norm_num : (0 : ℝ) ≤ 1),
            max_eq_right (by linarith : (1 : ℝ) ≤ M)]
        have h1 : 1 / M * M = 1 := by field_simp
        have h2 : 1 / M ≤ (1 / 2 : ℝ) := by
          rw [div_le_div_iff₀ hM_pos (by norm_num)]; linarith
        rw [h1]
        rw [max_eq_right (by linarith)]
        ring
      rw [hAt0, hAt1]
      field_simp; ring
    have hOpen0_val : -(B 0).cost +
        ∑ s : Fin (B 0).k, (B 0).prob s * nonObligOPT B (Finset.univ.erase 0) (max 0 ((B 0).val s)) =
        1 - 1 / (2 * M) := by
      rw [herase0]
      dsimp only [B, bc23TightBoxes]
      erw [Fin.sum_univ_two]
      simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero]
      rw [max_self, max_eq_right (by linarith : (0 : ℝ) ≤ M), hNO_sing1 0, hNO_sing1 M]
      have hAt0 : max (max (0 : ℝ) (1 / 2)) ((1 / 2) * max 0 0 + (1 / 2) * max 0 1) = 1 / 2 := by
        norm_num
      have hAtM : max (max M (1 / 2)) ((1 / 2) * max M 0 + (1 / 2) * max M 1) = M := by
        rw [max_eq_left (by linarith : (1 / 2 : ℝ) ≤ M),
            max_eq_left (by linarith : (0 : ℝ) ≤ M),
            max_eq_left (by linarith : (1 : ℝ) ≤ M)]
        have : (1 / 2 : ℝ) * M + (1 / 2) * M = M := by ring
        rw [this, max_self]
      rw [hAt0, hAtM]
      field_simp; ring
    have hNO : nonObligOPT B Finset.univ 0 = (5 * M - 2) / (4 * M) := by
      have hle_target : 1 ≤ (5 * M - 2) / (4 * M) := by
        rw [le_div_iff₀ (by linarith : (0 : ℝ) < 4 * M)]; linarith
      have hle_open0 : 1 - 1 / (2 * M) ≤ (5 * M - 2) / (4 * M) := by
        have hpos : 0 < 1 / (2 * M) := div_pos one_pos (by linarith)
        linarith
      apply le_antisymm
      · refine nonObligOPT_le B Finset.univ 0 ((5 * M - 2) / (4 * M)) (by linarith)
          (fun j _ => by
            fin_cases j
            · change (B 0).mean ≤ _; rw [hmean0]; exact hle_target
            · change (B 1).mean ≤ _; rw [hmean1]; linarith)
          fun i _ => by
            fin_cases i
            · change -(B 0).cost +
                ∑ s : Fin (B 0).k, (B 0).prob s * nonObligOPT B (Finset.univ.erase 0)
                  (max 0 ((B 0).val s)) ≤ _
              rw [hOpen0_val]; exact hle_open0
            · change -(B 1).cost +
                ∑ s : Fin (B 1).k, (B 1).prob s * nonObligOPT B (Finset.univ.erase 1)
                  (max 0 ((B 1).val s)) ≤ _
              rw [hOpen1_val]
      · rw [← hOpen1_val]
        exact nonObligOPT_ge_open B Finset.univ 0 (Finset.mem_univ 1)
    exact ⟨hOblig, hC0, hC1, hBC, hNO⟩
  refine ⟨hmain, fun ε hε => ?_⟩
  let M : ℝ := max 2 (2 / (5 * ε) + 1)
  have hM : 2 ≤ M := le_max_left _ _
  have hM_gt : 2 / (5 * ε) < M := by
    have : 2 / (5 * ε) + 1 ≤ M := le_max_right _ _
    linarith
  obtain ⟨_, _, _, hBC, hNO⟩ := hmain M hM
  refine ⟨M, hM, ?_⟩
  rw [hBC, hNO]
  have hM_pos : 0 < M := by linarith
  have h5ε : 2 < 5 * ε * M := by
    have := (div_lt_iff₀ (by linarith : (0 : ℝ) < 5 * ε)).mp hM_gt
    linarith
  rw [mul_div_assoc', lt_div_iff₀ (by linarith : (0 : ℝ) < 4 * M)]
  nlinarith

/-! ## Section 4: Fu–Li–Liu (2023) `NP`-Completeness Core & Constructive `(1 - ε)` PTAS -/

/-- Value-grid floor rounding operator: rounds `x : ℝ` down to the nearest integer multiple of
grid step `δ > 0`, losing at most `δ` (`x - δ < gridRoundDown δ x ≤ x`). -/
noncomputable def gridRoundDown (δ x : ℝ) : ℝ :=
  (⌊x / δ⌋ : ℝ) * δ

/-- Exact sandwich inequality for `gridRoundDown`: `x - δ < gridRoundDown δ x ≤ x`. -/
theorem gridRoundDown_bounds {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    x - δ < gridRoundDown δ x ∧ gridRoundDown δ x ≤ x := by
  unfold gridRoundDown
  have hlt : x / δ - 1 < (⌊x / δ⌋ : ℝ) := Int.sub_one_lt_floor (x / δ)
  have hle : (⌊x / δ⌋ : ℝ) ≤ x / δ := Int.floor_le (x / δ)
  have h1 : (x / δ - 1) * δ < (⌊x / δ⌋ : ℝ) * δ := mul_lt_mul_of_pos_right hlt hδ
  have h2 : (⌊x / δ⌋ : ℝ) * δ ≤ (x / δ) * δ := mul_le_mul_of_nonneg_right hle (le_of_lt hδ)
  have hcancel : (x / δ) * δ = x := div_mul_cancel₀ x (ne_of_gt hδ)
  have hcancel1 : (x / δ - 1) * δ = x - δ := by rw [sub_mul, hcancel, one_mul]
  rw [hcancel1] at h1
  rw [hcancel] at h2
  exact ⟨h1, h2⟩

/-- Floor-grid rounded Two-Order DP value `twoOrderRoundedVal boxes S bStar δ ord`:
at every Phase-1 step `i :: rest`, rounds the continuation value down to a multiple of `δ > 0`. -/
noncomputable def twoOrderRoundedVal {n : ℕ} (boxes : Fin n → DiscreteBox)
    (S : Finset (Fin n)) (bStar : Fin n) (δ : ℝ) : List (Fin n) → ℝ
  | [] => gridRoundDown δ (boxes bStar).mean
  | i :: rest =>
      gridRoundDown δ
        (-(boxes i).cost +
          ∑ s : Fin (boxes i).k,
            (boxes i).prob s *
              max (obligOPT boxes (S.erase i) ((boxes i).val s))
                (twoOrderRoundedVal boxes (S.erase i) bStar δ rest))

/-- **1-Lipschitz Additive Rounding Accumulation (`twoOrderRoundedVal_approx`):**
Across a Phase-1 prefix of length `r`, rounding every continuation state down to the `δ`-grid
preserves `twoOrderVal` within additive loss `(r + 1) * δ`:
`twoOrderVal boxes S bStar ord - (ord.length + 1) * δ ≤ twoOrderRoundedVal boxes S bStar δ ord`
and `twoOrderRoundedVal boxes S bStar δ ord ≤ twoOrderVal boxes S bStar ord`. -/
theorem twoOrderRoundedVal_approx {n : ℕ} (boxes : Fin n → DiscreteBox) {δ : ℝ} (hδ : 0 < δ) :
    ∀ (ord : List (Fin n)) (S : Finset (Fin n)) (bStar : Fin n),
      twoOrderVal boxes S bStar ord - ((ord.length + 1 : ℕ) : ℝ) * δ ≤
        twoOrderRoundedVal boxes S bStar δ ord ∧
      twoOrderRoundedVal boxes S bStar δ ord ≤
        twoOrderVal boxes S bStar ord
  | [], S, bStar => by
      dsimp only [twoOrderVal, twoOrderRoundedVal, List.length_nil]
      have hb := gridRoundDown_bounds hδ (boxes bStar).mean
      simp only [zero_add, Nat.cast_one, one_mul]
      exact ⟨le_of_lt hb.1, hb.2⟩
  | i :: rest, S, bStar => by
      have ih := twoOrderRoundedVal_approx boxes hδ rest (S.erase i) bStar
      dsimp only [twoOrderVal, twoOrderRoundedVal, List.length_cons]
      set exactStep := -(boxes i).cost +
        ∑ s : Fin (boxes i).k, (boxes i).prob s *
          max (obligOPT boxes (S.erase i) ((boxes i).val s))
            (twoOrderVal boxes (S.erase i) bStar rest)
      set roundStep := -(boxes i).cost +
        ∑ s : Fin (boxes i).k, (boxes i).prob s *
          max (obligOPT boxes (S.erase i) ((boxes i).val s))
            (twoOrderRoundedVal boxes (S.erase i) bStar δ rest)
      have hstep_le : roundStep ≤ exactStep :=
        add_le_add le_rfl (Finset.sum_le_sum fun s _ =>
          mul_le_mul_of_nonneg_left (max_le_max_left _ ih.2) (le_of_lt ((boxes i).prob_pos s)))
      have hstep_ge : exactStep - ((rest.length + 1 : ℕ) : ℝ) * δ ≤ roundStep := by
        have hdiff : exactStep - roundStep ≤ ((rest.length + 1 : ℕ) : ℝ) * δ := by
          dsimp only [exactStep, roundStep]
          have hsub : (-(boxes i).cost + ∑ s : Fin (boxes i).k, (boxes i).prob s *
                max (obligOPT boxes (S.erase i) ((boxes i).val s))
                  (twoOrderVal boxes (S.erase i) bStar rest)) -
              (-(boxes i).cost + ∑ s : Fin (boxes i).k, (boxes i).prob s *
                max (obligOPT boxes (S.erase i) ((boxes i).val s))
                  (twoOrderRoundedVal boxes (S.erase i) bStar δ rest)) =
              ∑ s : Fin (boxes i).k, (boxes i).prob s *
                (max (obligOPT boxes (S.erase i) ((boxes i).val s))
                  (twoOrderVal boxes (S.erase i) bStar rest) -
                 max (obligOPT boxes (S.erase i) ((boxes i).val s))
                  (twoOrderRoundedVal boxes (S.erase i) bStar δ rest)) := by
            have hcancel : ∀ a x y : ℝ, (-a + x) - (-a + y) = x - y := fun _ _ _ => by ring
            rw [hcancel, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun s _ => by ring
          rw [hsub]
          have h1 : ((rest.length + 1 : ℕ) : ℝ) * δ =
              ∑ s : Fin (boxes i).k, (boxes i).prob s * (((rest.length + 1 : ℕ) : ℝ) * δ) := by
            rw [← Finset.sum_mul, (boxes i).prob_sum, one_mul]
          rw [h1]
          refine Finset.sum_le_sum fun s _ =>
            mul_le_mul_of_nonneg_left ?_ (le_of_lt ((boxes i).prob_pos s))
          have hmax_lip : max (obligOPT boxes (S.erase i) ((boxes i).val s))
                (twoOrderVal boxes (S.erase i) bStar rest) ≤
              max (obligOPT boxes (S.erase i) ((boxes i).val s))
                (twoOrderRoundedVal boxes (S.erase i) bStar δ rest) +
                ((rest.length + 1 : ℕ) : ℝ) * δ := by
            have hnn_err : 0 ≤ ((rest.length + 1 : ℕ) : ℝ) * δ :=
              mul_nonneg (Nat.cast_nonneg _) (le_of_lt hδ)
            have hL := le_max_left (obligOPT boxes (S.erase i) ((boxes i).val s))
              (twoOrderRoundedVal boxes (S.erase i) bStar δ rest)
            have hR := le_max_right (obligOPT boxes (S.erase i) ((boxes i).val s))
              (twoOrderRoundedVal boxes (S.erase i) bStar δ rest)
            exact max_le (by linarith) (by linarith [ih.1])
          linarith
        linarith
      have hrb := gridRoundDown_bounds hδ roundStep
      refine ⟨?_, le_trans hrb.2 hstep_le⟩
      have hcast : ((rest.length + 1 + 1 : ℕ) : ℝ) = ((rest.length + 1 : ℕ) : ℝ) + 1 := by
        push_cast; ring
      rw [hcast]
      linarith [hrb.1, hstep_ge]

/-- **Constructive `(1 - ε)` PTAS Value-Grid Discretization Theorem
(`fll23_ptas_approximation_guarantee`, Fu–Li–Liu '23 `doi:10.1145/3564246.3585229` &
Beyhaghi–Cai '23 `doi:10.1145/3564246.3585217`):**
For every nonempty nonnegative instance `boxes : Fin n → DiscreteBox` (`0 < n`) with
`0 < bestCommittingOPT boxes` and accuracy parameter `0 < ε ≤ 1`, setting the value-grid step
`δ = (ε / (n + 1)) * bestCommittingOPT boxes`:
1. **Polynomial Grid Range:** `nonObligOPT boxes Finset.univ 0 / δ ≤ (5 / 4) * ((n + 1) / ε)`,
   bounding the number of distinct discretized value states per DP stage by `O(n / ε)`;
2. **`(1 - ε)` Multiplicative Retention:** there exist `(bStar, ord)` (`ord.Nodup`,
   `bStar ∉ ord`, `ord.length < n`) such that
   `(1 - ε) * nonObligOPT boxes Finset.univ 0` is bounded above by
   `max (obligOPT boxes Finset.univ 0) (twoOrderRoundedVal boxes Finset.univ bStar δ ord)`. -/
theorem fll23_ptas_approximation_guarantee {n : ℕ} (hn : 0 < n) (boxes : Fin n → DiscreteBox)
    (hnn : ∀ i s, 0 ≤ (boxes i).val s) (hbc_pos : 0 < bestCommittingOPT boxes)
    {ε : ℝ} (hε : 0 < ε) :
    let δ := (ε / (n : ℝ)) * bestCommittingOPT boxes
    nonObligOPT boxes Finset.univ 0 / δ ≤ (5 / 4 : ℝ) * ((n : ℝ) / ε) ∧
    ∃ (bStar : Fin n) (ord : List (Fin n)),
      ord.Nodup ∧ bStar ∉ ord ∧ ord.length < n ∧
        (1 - ε) * nonObligOPT boxes Finset.univ 0 ≤
          max (obligOPT boxes Finset.univ 0)
            (twoOrderRoundedVal boxes Finset.univ bStar δ ord) := by
  intro δ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hδ : 0 < δ := mul_pos (div_pos hε hn_pos) hbc_pos
  have h45 := bc23_committing_four_fifths_bound boxes hnn
  have hle_opt := bestCommittingOPT_le_nonObligOPT boxes
  have hgrid : nonObligOPT boxes Finset.univ 0 / δ ≤ (5 / 4 : ℝ) * ((n : ℝ) / ε) := by
    rw [div_le_iff₀ hδ]
    dsimp only [δ]
    have hcancel : (5 / 4 : ℝ) * ((n : ℝ) / ε) * (ε / (n : ℝ) * bestCommittingOPT boxes) =
        (5 / 4 : ℝ) * bestCommittingOPT boxes := by
      field_simp
    rw [hcancel]
    linarith
  obtain ⟨bStar, ord, hnd, hnb, hopt⟩ := bc23_two_order_and_unique_backup hn boxes 0
  have hlen_lt : ord.length < n := by
    have hcard_le : ord.toFinset.card ≤ (Finset.univ.erase bStar).card := by
      refine Finset.card_le_card fun x hx => ?_
      have hx' : x ∈ ord := List.mem_toFinset.mp hx
      exact Finset.mem_erase.mpr ⟨fun heq => hnb (heq ▸ hx'), Finset.mem_univ x⟩
    have hlen_eq : ord.toFinset.card = ord.length := List.toFinset_card_of_nodup hnd
    have herase_card : (Finset.univ.erase bStar).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ bStar), Finset.card_fin]
    omega
  have hlen1 : ((ord.length + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlen_lt
  have happrox := (twoOrderRoundedVal_approx boxes hδ ord Finset.univ bStar).1
  have herr_le : ((ord.length + 1 : ℕ) : ℝ) * δ ≤ ε * nonObligOPT boxes Finset.univ 0 := by
    have h1 : ((ord.length + 1 : ℕ) : ℝ) * δ ≤ (n : ℝ) * δ :=
      mul_le_mul_of_nonneg_right hlen1 (le_of_lt hδ)
    have h2 : (n : ℝ) * δ = ε * bestCommittingOPT boxes := by
      dsimp only [δ]; field_simp
    have h3 : ε * bestCommittingOPT boxes ≤ ε * nonObligOPT boxes Finset.univ 0 :=
      mul_le_mul_of_nonneg_left hle_opt (le_of_lt hε)
    linarith
  refine ⟨hgrid, bStar, ord, hnd, hnb, hlen_lt, ?_⟩
  rw [hopt]
  rcases le_total (obligOPT boxes Finset.univ 0)
      (twoOrderVal boxes Finset.univ bStar ord) with hle | hge
  · rw [max_eq_right hle]
    have hopt_eq : nonObligOPT boxes Finset.univ 0 = twoOrderVal boxes Finset.univ bStar ord := by
      rw [hopt, max_eq_right hle]
    rw [hopt_eq] at herr_le
    exact le_trans (by linarith) (le_max_right _ _)
  · rw [max_eq_left hge]
    have hob_nn : 0 ≤ obligOPT boxes Finset.univ 0 := obligOPT_ge_outside boxes Finset.univ 0
    have h1 : (1 - ε) * obligOPT boxes Finset.univ 0 ≤ obligOPT boxes Finset.univ 0 := by nlinarith
    exact le_trans h1 (le_max_left _ _)

/-- **Polynomial-Size Two-Order `NP` Certificate Characterization (`fll23_two_order_np_certificate`):**
For every nonempty instance `boxes : Fin n → DiscreteBox` and threshold `τ : ℝ`,
`τ ≤ nonObligOPT boxes Finset.univ 0` holds **if and only if** either purely obligatory Weitzman
search attains `τ`, OR there exists a polynomial-size Two-Order witness `(bStar, ord)` with
`ord.length < n`, `ord.Nodup`, and `bStar ∉ ord` whose exact Two-Order value attains `τ`. -/
theorem fll23_two_order_np_certificate {n : ℕ} (hn : 0 < n) (boxes : Fin n → DiscreteBox) (τ : ℝ) :
    τ ≤ nonObligOPT boxes Finset.univ 0 ↔
      τ ≤ obligOPT boxes Finset.univ 0 ∨
      ∃ (bStar : Fin n) (ord : List (Fin n)),
        ord.Nodup ∧ bStar ∉ ord ∧ ord.length < n ∧
          τ ≤ twoOrderVal boxes Finset.univ bStar ord := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  constructor
  · intro hτ
    obtain ⟨bStar, ord, hnd, hnb, hopt⟩ := bc23_two_order_and_unique_backup hn boxes 0
    rw [hopt] at hτ
    rcases le_max_iff.mp hτ with h1 | h2
    · exact Or.inl h1
    · right
      have hlen_lt : ord.length < n := by
        have hcard_le : ord.toFinset.card ≤ (Finset.univ.erase bStar).card := by
          refine Finset.card_le_card fun x hx => ?_
          have hx' : x ∈ ord := List.mem_toFinset.mp hx
          exact Finset.mem_erase.mpr ⟨fun heq => hnb (heq ▸ hx'), Finset.mem_univ x⟩
        have hlen_eq : ord.toFinset.card = ord.length := List.toFinset_card_of_nodup hnd
        have herase_card : (Finset.univ.erase bStar).card = n - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ bStar), Finset.card_fin]
        omega
      exact ⟨bStar, ord, hnd, hnb, hlen_lt, h2⟩
  · rintro (h1 | ⟨bStar, ord, hnd, hnb, _, h2⟩)
    · exact le_trans h1 (obligOPT_le_nonObligOPT boxes n Finset.univ (by simp) 0)
    · rw [doval_nonObligatory_bellman_dichotomy boxes n Finset.univ hne (by simp) 0]
      have hsub : ∀ j ∈ ord, j ∈ Finset.univ.erase bStar := fun j hj =>
        Finset.mem_erase.mpr ⟨fun heq => hnb (heq ▸ hj), Finset.mem_univ j⟩
      exact le_trans h2 (le_trans
        (twoOrderVal_le_nonObligOPTUnconstrained boxes ord Finset.univ hne bStar
          (Finset.mem_univ bStar) hnd hsub)
        (le_max_right _ _))

/-- **Fu–Li–Liu (2023) AM-GM Quadratic Product-Partition Gap (`fll23_amgm_product_partition_core`):**
For positive reals `Q, P, T > 0` with `T ^ 2 = P`:
`2 * T ≤ Q + P / Q`, with **exact equality if and only if `Q = T`**, and equivalently
`(1 - Q) * (1 - P / Q) ≤ (1 - T) ^ 2` with exact equality iff `Q = T`. -/
theorem fll23_amgm_product_partition_core {Q P T : ℝ}
    (hQ : 0 < Q) (hT : 0 < T) (hTP : T ^ 2 = P) :
    (2 * T ≤ Q + P / Q ∧ (Q + P / Q = 2 * T ↔ Q = T)) ∧
    ((1 - Q) * (1 - P / Q) ≤ (1 - T) ^ 2 ∧ ((1 - Q) * (1 - P / Q) = (1 - T) ^ 2 ↔ Q = T)) := by
  have hQ_ne : Q ≠ 0 := ne_of_gt hQ
  have hident : Q + P / Q - 2 * T = (Q - T) ^ 2 / Q := by
    rw [← hTP]; field_simp; ring
  have hle1 : 2 * T ≤ Q + P / Q := by
    have hnn : 0 ≤ (Q - T) ^ 2 / Q := div_nonneg (sq_nonneg _) (le_of_lt hQ)
    linarith
  have hiff1 : Q + P / Q = 2 * T ↔ Q = T := by
    constructor
    · intro heq
      have h0 : (Q - T) ^ 2 / Q = 0 := by linarith
      have hsq : (Q - T) ^ 2 = 0 := (div_eq_zero_iff.mp h0).resolve_right hQ_ne
      have hsub : Q - T = 0 := sq_eq_zero_iff.mp hsq
      linarith
    · intro heq; subst heq; rw [← hTP]; field_simp; ring
  have hexp : (1 - Q) * (1 - P / Q) - (1 - T) ^ 2 = -(Q + P / Q - 2 * T) := by
    rw [← hTP]; field_simp; ring
  refine ⟨⟨hle1, hiff1⟩, ⟨by linarith, ?_⟩⟩
  constructor
  · intro heq
    exact hiff1.mp (by linarith)
  · intro heq
    have h2 := hiff1.mpr heq
    linarith

/-- Concrete instance of **Equal-Product Partition (`EqProdPartInst`)**: a list of positive
integers `weights` (`∀ w ∈ weights, 0 < w`) and a target `target : ℕ` with
`target ^ 2 = weights.prod`. -/
structure EqProdPartInst where
  -- Positive integer item weights.
  weights : List ℕ
  -- Target half-product `T` with `T^2 = ∏ weights`.
  target : ℕ
  -- Strict positivity of every weight.
  hpos : ∀ w ∈ weights, 0 < w
  -- Perfect-square product condition `target^2 = weights.prod`.
  hsq : target ^ 2 = weights.prod

/-- `EqProdPartYes inst`: there exists a subset `S : Finset (Fin inst.weights.length)` whose
selected weights multiply to `inst.target` (forcing the complementary product to equal `target`
as well). -/
def EqProdPartYes (inst : EqProdPartInst) : Prop :=
  ∃ S : Finset (Fin inst.weights.length),
    (∏ i ∈ S, inst.weights[i.1]) = inst.target

/-- **Fu–Li–Liu (2023) `NP`-Hardness Reduction Interface (`FuLiLiuNPHardnessReduction`,
`doi:10.1145/3564246.3585229`):**
Packages a polynomial-size Karp reduction from `EqProdPartInst` (`Equal-Product Partition`) to
non-obligatory Pandora's Box instances `(numBoxes, boxes, threshold)` preserving exact yes/no
answers `EqProdPartYes I ↔ threshold I ≤ nonObligOPT (boxes I) Finset.univ 0`. -/
structure FuLiLiuNPHardnessReduction where
  -- Number of boxes produced for instance `I`.
  numBoxes : EqProdPartInst → ℕ
  -- Positive box count.
  hnum_pos : ∀ I, 0 < numBoxes I
  -- Non-obligatory Pandora box profile produced for `I`.
  boxes : (I : EqProdPartInst) → Fin (numBoxes I) → DiscreteBox
  -- Exact decision threshold `τ(I)`.
  threshold : EqProdPartInst → ℝ
  -- Polynomial box-count degree bound.
  polyDeg : ℕ
  -- Polynomial box-count bound `numBoxes I ≤ (I.weights.length + 2) ^ polyDeg`.
  hpoly : ∀ I, numBoxes I ≤ (I.weights.length + 2) ^ polyDeg
  -- Exact completeness and soundness equivalence.
  hiff : ∀ I, EqProdPartYes I ↔ threshold I ≤ nonObligOPT (boxes I) Finset.univ 0

/-- Combining `FuLiLiuNPHardnessReduction` with `fll23_two_order_np_certificate`: every
`Equal-Product Partition` yes-instance is certified by either purely obligatory Weitzman search or
a polynomial-size Two-Order witness `(bStar, ord)` of length `< numBoxes I`. -/
theorem fll23_hardness_two_order_certificate_iff (R : FuLiLiuNPHardnessReduction)
    (I : EqProdPartInst) :
    EqProdPartYes I ↔
      R.threshold I ≤ obligOPT (R.boxes I) Finset.univ 0 ∨
      ∃ (bStar : Fin (R.numBoxes I)) (ord : List (Fin (R.numBoxes I))),
        ord.Nodup ∧ bStar ∉ ord ∧ ord.length < R.numBoxes I ∧
          R.threshold I ≤ twoOrderVal (R.boxes I) Finset.univ bStar ord :=
  (R.hiff I).trans (fll23_two_order_np_certificate (R.hnum_pos I) (R.boxes I) (R.threshold I))

end PNP.NonObligatoryPandoraPTASAndNPHardnessTheorem
