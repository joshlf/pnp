/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dean–Goemans–Vondrák '08 Stochastic Knapsack: Effective-Value LP & Adaptivity Gap `≤ 4`

This module formalizes the stochastic knapsack framework and adaptivity-gap theory of
**Brian C. Dean, Michel X. Goemans, and Jan Vondrák** (2008), *"Approximating the Stochastic
Knapsack Problem: The Benefit of Adaptivity"*, *Mathematics of Operations Research*
33(4):945–964, `doi:10.1287/moor.1080.0330`.

## Main Components

1. **Product Discrete Size Model & Adaptive Decision Trees (`Section 1`):**
   - Defines `StochKnapsack n m` with capacity `B > 0`, deterministic nonnegative rewards
     `val : Fin n → ℝ`, and independent finite discrete nonnegative size distributions
     `(prob i, size i)` on `Fin m`, inducing the product distribution `omegaProb` on
     `Ω := Fin n → Fin m`.
   - Proves the coordinate-splitting factorization identity (`sum_omega_indep_coord`),
     yielding Wald's optional-stopping identity for arbitrary finite adaptive decision trees
     `AdaptTree n m` (`NoDup` invariant, `attempted`, `fitted`, `reward`, `expectReward`,
     `attemptProb`).
   - Embeds every duplicate-free non-adaptive list `L : List (Fin n)` directly as
     `AdaptTree.ofList L`, unifying pathwise and expectation bounds for adaptive and
     non-adaptive policies.

2. **Effective-Value LP Truncation Guard & Adaptive Upper Bounds (`Section 2`):**
   - Defines the **effective non-overflowing value** `effVal i := val i * Pr[S_i ≤ B]` and
     **mean truncated size** `truncMean i := 𝔼[min(S_i, B)]`.
   - Proves `expectReward_le_sum_effVal_attemptProb` (`𝔼[Val(π)] ≤ ∑ w_i x_i`),
     `sum_truncMean_attemptProb_le_two_B` (`∑ μ_i x_i ≤ 2 B`), and feasibility of `x / 2` in
     the capacity-`B` effective-value LP (`adaptTree_half_attemptProb_lp_B_feasible`).
   - Explicitly certifies why the raw-value LP objective `∑ v_i x_i` fails: on the single-item
     instance `B = 1, v_1 = 100, Pr[S_1 = 2] = 99/100, Pr[S_1 = 0] = 1/100`, `x_1 = 1` is
     capacity-`1` LP-feasible (`μ_1 = 99/100 ≤ 1`), yet raw `∑ v_i x_i = 100` while optimal
     non-adaptive (and adaptive) value is `1`, yielding `RawLP / NonAdap = 100 > 4`, whereas
     the effective-value LP achieves `EffLP = 1 = NonAdap` (`dgv08_raw_lp_blowup_counterexample`).

3. **Polymatroid Truncated-Sum Bound, Lemma 4, & Exact Adaptivity Gap `≤ 4` (`Section 3`):**
   - Defines `hFunc S := 𝔼[min(∑_{i ∈ S} S_i, B)] / B` and proves:
     - Adaptive prefix upper bound (`adaptTree_prefix_trunc_le_two_hFunc`):
       `∑_{i ∈ S} (μ_i / B) x_i ≤ 2 · hFunc S` for every subset `S`.
     - Greedy prefix lower bound (`ofList_prefix_trunc_ge_hFunc`):
       `hFunc P ≤ ∑_{i ∈ P} (μ_i / B) q_i` for every prefix `P` of any `Nodup` list `L`.
     - Product lower bound (`dgv08_lemma4_prod_lower_bound`):
       `1 - ∏_{i ∈ S} (1 - μ_i / B) ≤ hFunc S` (Dean–Goemans–Vondrák '08 Lemma 4).
     - Attempted-vs-fitted decomposition (`ofList_sum_effVal_attemptProb_le`):
       `∑ w_i q_i ≤ 𝔼[Val(ofList L)] + max_i w_i`.
   - Combines zero-mean items, decreasing `w_i / μ_i` sorting, and Abel summation to prove
     the exact **Adaptivity Gap `≤ 4` Theorem** (`dgv08_stochastic_knapsack_adaptivity_gap_le_four`):
     for every instance and every valid adaptive policy `T`, there exists a duplicate-free
     non-adaptive policy `L` (either the greedy `w_i / μ_i` list or the best single item)
     such that `expectReward T ≤ 4 * expectReward (ofList L)`.

4. **Strict Adaptive-Over-Non-Adaptive Separation Witness `71/64 > 1` (`Section 4`):**
   - Exhibits a 3-item, 2-outcome-per-item stochastic knapsack instance (`B = 1`,
     `v = (25, 28, 14)`, sizes `(1/4, 3/4), (3/4, 2), (1/4, 2)` each uniform `(1/2, 1/2)`),
     proving an explicit adaptive policy achieves `71/2`, every duplicate-free non-adaptive
     list achieves `≤ 32` (attained by `[0, 1, 2]`), and the exact adaptivity gap is
     `(71 / 2) / 32 = 71 / 64 > 1` (`dgv08_71_64_adaptivity_gap_witness`).

## References

- Brian C. Dean, Michel X. Goemans, and Jan Vondrák (2008), *"Approximating the Stochastic
  Knapsack Problem: The Benefit of Adaptivity"*, *Mathematics of Operations Research*
  33(4):945–964, `doi:10.1287/moor.1080.0330`.
-/

set_option autoImplicit false

namespace PNP.DeanGoemansVondrakStochasticKnapsackCore

open scoped BigOperators
open Finset

noncomputable section

/-! ## Section 1: Product Discrete Size Model & Adaptive Decision Trees -/

section ModelAndTrees

/-- A finite discrete stochastic knapsack instance with `n` items, capacity `B > 0`,
deterministic nonnegative rewards `val`, and independent item sizes supported on `Fin m`. -/
structure StochKnapsack (n m : ℕ) where
  B : ℝ
  hB : 0 < B
  val : Fin n → ℝ
  val_nonneg : ∀ i, 0 ≤ val i
  prob : Fin n → Fin m → ℝ
  prob_nonneg : ∀ i s, 0 ≤ prob i s
  prob_sum : ∀ i, ∑ s : Fin m, prob i s = 1
  size : Fin n → Fin m → ℝ
  size_nonneg : ∀ i s, 0 ≤ size i s

/-- Product probability weight `∏_{i : Fin n} prob i (ω i)` of a joint realization `ω`. -/
def StochKnapsack.omegaProb {n m : ℕ} (inst : StochKnapsack n m) (ω : Fin n → Fin m) : ℝ :=
  ∏ i : Fin n, inst.prob i (ω i)

/-- Every joint realization has nonnegative product probability. -/
lemma StochKnapsack.omegaProb_nonneg {n m : ℕ} (inst : StochKnapsack n m) (ω : Fin n → Fin m) :
    0 ≤ inst.omegaProb ω :=
  Finset.prod_nonneg fun i _ => inst.prob_nonneg i (ω i)

/-- Coordinate-splitting equivalence separating coordinate `i` from all other coordinates. -/
def piSplitCoord {n m : ℕ} (i : Fin n) :
    (Fin n → Fin m) ≃ Fin m × ({j : Fin n // j ≠ i} → Fin m) where
  toFun ω := (ω i, fun j => ω j.1)
  invFun p j := if h : j = i then p.1 else p.2 ⟨j, h⟩
  left_inv ω := by
    funext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  right_inv p := by
    cases p with
    | mk s rest =>
      apply Prod.ext
      · simp
      · funext j
        simp [j.2]

/-- Product probability factors across coordinate `i` under `piSplitCoord i`. -/
lemma StochKnapsack.omegaProb_split {n m : ℕ} (inst : StochKnapsack n m) (i : Fin n)
    (s : Fin m) (rest : {j : Fin n // j ≠ i} → Fin m) :
    inst.omegaProb ((piSplitCoord i).symm (s, rest)) =
      inst.prob i s * ∏ j : {j : Fin n // j ≠ i}, inst.prob j.1 (rest j) := by
  unfold StochKnapsack.omegaProb
  rw [← Finset.mul_prod_erase Finset.univ (fun k => inst.prob k (((piSplitCoord i).symm (s, rest)) k))
    (Finset.mem_univ i)]
  have hhead : ((piSplitCoord i).symm (s, rest)) i = s := by simp [piSplitCoord]
  rw [hhead]
  congr 1
  have hsub :
      ∏ j : {j : Fin n // j ≠ i}, inst.prob j.1 (rest j) =
      ∏ k ∈ Finset.univ.erase i, inst.prob k (((piSplitCoord i).symm (s, rest)) k) := by
    refine Finset.prod_nbij (fun j : {j : Fin n // j ≠ i} => j.1) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩
    · intro j₁ _ j₂ _ h; exact Subtype.ext h
    · intro k hk
      exact ⟨⟨k, (Finset.mem_erase.mp hk).1⟩, Finset.mem_univ _, rfl⟩
    · intro j _
      have hne : j.1 ≠ i := j.2
      simp [piSplitCoord, hne]
  exact hsub.symm

/-- The product probabilities over `Fin n → Fin m` sum to `1`. -/
lemma StochKnapsack.omegaProb_sum_one {n m : ℕ} (inst : StochKnapsack n m) :
    ∑ ω : Fin n → Fin m, inst.omegaProb ω = 1 := by
  unfold StochKnapsack.omegaProb
  rw [← Fintype.prod_sum (fun i s => inst.prob i s)]
  simp [inst.prob_sum]

/-- Independence factorization: if `f : (Fin n → Fin m) → ℝ` does not depend on coordinate `i`,
then `𝔼[f(ω) · g(ω i)] = 𝔼[f(ω)] · 𝔼[g(S_i)]`. -/
theorem StochKnapsack.sum_omega_indep_coord {n m : ℕ} (inst : StochKnapsack n m) (i : Fin n)
    (f : (Fin n → Fin m) → ℝ) (g : Fin m → ℝ)
    (hind : ∀ ω s, f (Function.update ω i s) = f ω) :
    ∑ ω : Fin n → Fin m, inst.omegaProb ω * (f ω * g (ω i)) =
      (∑ ω : Fin n → Fin m, inst.omegaProb ω * f ω) * (∑ s : Fin m, inst.prob i s * g s) := by
  have hconst : ∀ s₁ s₂ (rest : {j : Fin n // j ≠ i} → Fin m),
      f ((piSplitCoord i).symm (s₁, rest)) = f ((piSplitCoord i).symm (s₂, rest)) := by
    intro s₁ s₂ rest
    have hupd : Function.update ((piSplitCoord i).symm (s₂, rest)) i s₁ =
        (piSplitCoord i).symm (s₁, rest) := by
      funext k
      by_cases hk : k = i
      · subst hk; simp [piSplitCoord]
      · simp [piSplitCoord, hk]
    rw [← hupd, hind]
  have h1 :
      ∑ ω : Fin n → Fin m, inst.omegaProb ω * (f ω * g (ω i)) =
      ∑ p : Fin m × ({j : Fin n // j ≠ i} → Fin m),
        inst.omegaProb ((piSplitCoord i).symm p) *
          (f ((piSplitCoord i).symm p) * g p.1) := by
    refine Fintype.sum_equiv (piSplitCoord i) _ _ fun ω => ?_
    have hsymm : (piSplitCoord i).symm (piSplitCoord i ω) = ω := (piSplitCoord i).symm_apply_apply ω
    rw [hsymm]
    rfl
  have h2 :
      ∑ ω : Fin n → Fin m, inst.omegaProb ω * f ω =
      ∑ p : Fin m × ({j : Fin n // j ≠ i} → Fin m),
        inst.omegaProb ((piSplitCoord i).symm p) * f ((piSplitCoord i).symm p) := by
    refine Fintype.sum_equiv (piSplitCoord i) _ _ fun ω => ?_
    rw [(piSplitCoord i).symm_apply_apply ω]
  rw [h1, h2, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  by_cases hm : m = 0
  · subst hm
    simp
  · let s0 : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
    have hlhs :
        ∑ rest : {j : Fin n // j ≠ i} → Fin m,
          ∑ s : Fin m,
            inst.omegaProb ((piSplitCoord i).symm (s, rest)) *
              (f ((piSplitCoord i).symm (s, rest)) * g s) =
        (∑ rest : {j : Fin n // j ≠ i} → Fin m,
          (∏ j : {j : Fin n // j ≠ i}, inst.prob j.1 (rest j)) *
            f ((piSplitCoord i).symm (s0, rest))) *
        (∑ s : Fin m, inst.prob i s * g s) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun rest _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [inst.omegaProb_split i s rest, hconst s s0 rest]
      ring
    have hrhs :
        ∑ rest : {j : Fin n // j ≠ i} → Fin m,
          ∑ s : Fin m,
            inst.omegaProb ((piSplitCoord i).symm (s, rest)) *
              f ((piSplitCoord i).symm (s, rest)) =
        ∑ rest : {j : Fin n // j ≠ i} → Fin m,
          (∏ j : {j : Fin n // j ≠ i}, inst.prob j.1 (rest j)) *
            f ((piSplitCoord i).symm (s0, rest)) := by
      refine Finset.sum_congr rfl fun rest _ => ?_
      have hinner :
          ∑ s : Fin m,
            inst.omegaProb ((piSplitCoord i).symm (s, rest)) *
              f ((piSplitCoord i).symm (s, rest)) =
          (∑ s : Fin m, inst.prob i s) *
            ((∏ j : {j : Fin n // j ≠ i}, inst.prob j.1 (rest j)) *
              f ((piSplitCoord i).symm (s0, rest))) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [inst.omegaProb_split i s rest, hconst s s0 rest]
        ring
      rw [hinner, inst.prob_sum i, one_mul]
    rw [hlhs, hrhs]

/-- Expected value of any random variable `X : (Fin n → Fin m) → ℝ` under `inst.omegaProb`. -/
def StochKnapsack.expect {n m : ℕ} (inst : StochKnapsack n m)
    (X : (Fin n → Fin m) → ℝ) : ℝ :=
  ∑ ω : Fin n → Fin m, inst.omegaProb ω * X ω

/-- Expectation is monotone on pointwise-ordered random variables. -/
lemma StochKnapsack.expect_mono {n m : ℕ} (inst : StochKnapsack n m)
    {X Y : (Fin n → Fin m) → ℝ} (h : ∀ ω, X ω ≤ Y ω) :
    inst.expect X ≤ inst.expect Y :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (inst.omegaProb_nonneg ω)

/-- Expectation is additive. -/
lemma StochKnapsack.expect_add {n m : ℕ} (inst : StochKnapsack n m)
    (X Y : (Fin n → Fin m) → ℝ) :
    inst.expect (fun ω => X ω + Y ω) = inst.expect X + inst.expect Y := by
  unfold StochKnapsack.expect
  simp only [mul_add, Finset.sum_add_distrib]

/-- Expectation commutes with scalar multiplication. -/
lemma StochKnapsack.expect_const_mul {n m : ℕ} (inst : StochKnapsack n m)
    (c : ℝ) (X : (Fin n → Fin m) → ℝ) :
    inst.expect (fun ω => c * X ω) = c * inst.expect X := by
  unfold StochKnapsack.expect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => by ring

/-- Expectation of a constant function equals that constant. -/
lemma StochKnapsack.expect_const {n m : ℕ} (inst : StochKnapsack n m) (c : ℝ) :
    inst.expect (fun _ => c) = c := by
  unfold StochKnapsack.expect
  rw [← Finset.sum_mul, inst.omegaProb_sum_one, one_mul]

/-- A finite adaptive stochastic knapsack policy tree: at each decision node, either `stop`
or `pick i cont` (inserting item `i` and branching on its realized outcome `ω i : Fin m`
whenever `i` fits in the remaining capacity). -/
inductive AdaptTree (n m : ℕ) where
  | stop : AdaptTree n m
  | pick (i : Fin n) (cont : Fin m → AdaptTree n m) : AdaptTree n m

/-- Validity predicate (`NoDup`): an adaptive policy tree never attempts an item that was
already attempted earlier along the path (`tried`). -/
def AdaptTree.NoDup {n m : ℕ} : Finset (Fin n) → AdaptTree n m → Prop
  | _, .stop => True
  | tried, .pick i cont => i ∉ tried ∧ ∀ s : Fin m, AdaptTree.NoDup (insert i tried) (cont s)

/-- Embed a fixed non-adaptive list `L : List (Fin n)` as an adaptive tree whose continuation
ignores the realized outcome. -/
def AdaptTree.ofList {n m : ℕ} : List (Fin n) → AdaptTree n m
  | [] => .stop
  | i :: rest => .pick i (fun _ => AdaptTree.ofList rest)

/-- Any duplicate-free list `L` disjoint from `tried` embeds as a valid `AdaptTree`. -/
lemma AdaptTree.ofList_noDup {n m : ℕ} :
    ∀ (L : List (Fin n)) (tried : Finset (Fin n)),
      L.Nodup → (∀ x ∈ L, x ∉ tried) → AdaptTree.NoDup tried (AdaptTree.ofList (m := m) L)
  | [], _, _, _ => trivial
  | i :: rest, tried, hnd, hdisj => by
    rw [List.nodup_cons] at hnd
    refine ⟨hdisj i (List.mem_cons_self ..), fun _ => ?_⟩
    refine AdaptTree.ofList_noDup rest (insert i tried) hnd.2 fun x hx hmem => ?_
    rcases Finset.mem_insert.mp hmem with rfl | htr
    · exact hnd.1 hx
    · exact hdisj x (List.mem_cons_of_mem _ hx) htr

/-- The set of items attempted by `T` on realization `ω` starting with remaining capacity `rem`
(stopping immediately upon the first strict overflow `size i (ω i) > rem`). -/
def StochKnapsack.attempted {n m : ℕ} (inst : StochKnapsack n m) :
    AdaptTree n m → ℝ → (Fin n → Fin m) → Finset (Fin n)
  | .stop, _, _ => ∅
  | .pick i cont, rem, ω =>
      insert i (if inst.size i (ω i) ≤ rem then
        inst.attempted (cont (ω i)) (rem - inst.size i (ω i)) ω else ∅)

/-- The set of items successfully fitted by `T` on realization `ω` starting with remaining
capacity `rem` (zero-value-on-overflow semantics: an overflowing item is excluded). -/
def StochKnapsack.fitted {n m : ℕ} (inst : StochKnapsack n m) :
    AdaptTree n m → ℝ → (Fin n → Fin m) → Finset (Fin n)
  | .stop, _, _ => ∅
  | .pick i cont, rem, ω =>
      if inst.size i (ω i) ≤ rem then
        insert i (inst.fitted (cont (ω i)) (rem - inst.size i (ω i)) ω)
      else ∅

/-- Total reward earned by `T` on realization `ω` starting with remaining capacity `rem`. -/
def StochKnapsack.reward {n m : ℕ} (inst : StochKnapsack n m) :
    AdaptTree n m → ℝ → (Fin n → Fin m) → ℝ
  | .stop, _, _ => 0
  | .pick i cont, rem, ω =>
      if inst.size i (ω i) ≤ rem then
        inst.val i + inst.reward (cont (ω i)) (rem - inst.size i (ω i)) ω
      else 0

/-- Every attempted item belongs to the complement of `tried`. -/
lemma StochKnapsack.attempted_disjoint_tried {n m : ℕ} (inst : StochKnapsack n m) :
    ∀ {T : AdaptTree n m} {tried : Finset (Fin n)} (_hnd : T.NoDup tried)
      {rem : ℝ} {ω : Fin n → Fin m} {k : Fin n},
      k ∈ inst.attempted T rem ω → k ∉ tried
  | .stop, _, _, _, _, _, hk => by simp [StochKnapsack.attempted] at hk
  | .pick i cont, tried, hnd, rem, ω, k, hk => by
    simp only [StochKnapsack.attempted, Finset.mem_insert] at hk
    rcases hk with rfl | htail
    · exact hnd.1
    · split_ifs at htail with hle
      · have hnot := inst.attempted_disjoint_tried (hnd.2 (ω i)) htail
        exact fun hmem => hnot (Finset.mem_insert_of_mem hmem)
      · simp at htail

/-- Every fitted item is attempted (`fitted ⊆ attempted`). -/
lemma StochKnapsack.fitted_subset_attempted {n m : ℕ} (inst : StochKnapsack n m) :
    ∀ (T : AdaptTree n m) (rem : ℝ) (ω : Fin n → Fin m),
      inst.fitted T rem ω ⊆ inst.attempted T rem ω
  | .stop, _, _ => Finset.Subset.refl _
  | .pick i cont, rem, ω => by
    simp only [StochKnapsack.fitted, StochKnapsack.attempted]
    split_ifs with hle
    · exact Finset.insert_subset_insert i (inst.fitted_subset_attempted (cont (ω i)) _ ω)
    · exact Finset.empty_subset _

/-- Every fitted item satisfies `size k (ω k) ≤ rem` (hence `≤ B` whenever `rem ≤ B`). -/
lemma StochKnapsack.fitted_size_le {n m : ℕ} (inst : StochKnapsack n m) :
    ∀ {T : AdaptTree n m} {rem : ℝ} {ω : Fin n → Fin m} {k : Fin n},
      k ∈ inst.fitted T rem ω → inst.size k (ω k) ≤ rem
  | .stop, _, _, _, hk => by simp [StochKnapsack.fitted] at hk
  | .pick i cont, rem, ω, k, hk => by
    simp only [StochKnapsack.fitted] at hk
    split_ifs at hk with hle
    · rcases Finset.mem_insert.mp hk with rfl | htail
      · exact hle
      · have hsub := inst.fitted_size_le htail
        linarith [inst.size_nonneg i (ω i)]
    · simp at hk

/-- Pathwise reward equals the sum of deterministic values over all fitted items. -/
lemma StochKnapsack.reward_eq_sum_fitted {n m : ℕ} (inst : StochKnapsack n m) :
    ∀ {T : AdaptTree n m} {tried : Finset (Fin n)} (_hnd : T.NoDup tried)
      (rem : ℝ) (ω : Fin n → Fin m),
      inst.reward T rem ω = ∑ k ∈ inst.fitted T rem ω, inst.val k
  | .stop, _, _, _, _ => by simp [StochKnapsack.reward, StochKnapsack.fitted]
  | .pick i cont, tried, hnd, rem, ω => by
    simp only [StochKnapsack.reward, StochKnapsack.fitted]
    split_ifs with hle
    · have hnot_mem : i ∉ inst.fitted (cont (ω i)) (rem - inst.size i (ω i)) ω := by
        intro hmem
        have hatt := inst.fitted_subset_attempted (cont (ω i)) (rem - inst.size i (ω i)) ω hmem
        exact inst.attempted_disjoint_tried (hnd.2 (ω i)) hatt (Finset.mem_insert_self ..)
      rw [Finset.sum_insert hnot_mem, inst.reward_eq_sum_fitted (hnd.2 (ω i))]
    · simp

/-- Total size of fitted items never exceeds the starting remaining capacity `rem`. -/
lemma StochKnapsack.fitted_sum_size_le {n m : ℕ} (inst : StochKnapsack n m) :
    ∀ {T : AdaptTree n m} {tried : Finset (Fin n)} (_hnd : T.NoDup tried)
      {rem : ℝ} (_hrem : 0 ≤ rem) (ω : Fin n → Fin m),
      ∑ k ∈ inst.fitted T rem ω, inst.size k (ω k) ≤ rem
  | .stop, _, _, rem, hrem, _ => by simp [StochKnapsack.fitted, hrem]
  | .pick i cont, tried, hnd, rem, hrem, ω => by
    simp only [StochKnapsack.fitted]
    split_ifs with hle
    · have hnot_mem : i ∉ inst.fitted (cont (ω i)) (rem - inst.size i (ω i)) ω := by
        intro hmem
        have hatt := inst.fitted_subset_attempted (cont (ω i)) (rem - inst.size i (ω i)) ω hmem
        exact inst.attempted_disjoint_tried (hnd.2 (ω i)) hatt (Finset.mem_insert_self ..)
      rw [Finset.sum_insert hnot_mem]
      have ih := inst.fitted_sum_size_le (hnd.2 (ω i)) (sub_nonneg.mpr hle) ω
      linarith
    · simp [hrem]

/-- At most one item overflows on any sample path: `(attempted \ fitted).card ≤ 1`. -/
lemma StochKnapsack.attempted_sdiff_fitted_card_le_one {n m : ℕ} (inst : StochKnapsack n m) :
    ∀ {T : AdaptTree n m} {tried : Finset (Fin n)} (_hnd : T.NoDup tried)
      (rem : ℝ) (ω : Fin n → Fin m),
      (inst.attempted T rem ω \ inst.fitted T rem ω).card ≤ 1
  | .stop, _, _, _, _ => by simp [StochKnapsack.attempted, StochKnapsack.fitted]
  | .pick i cont, tried, hnd, rem, ω => by
    simp only [StochKnapsack.attempted, StochKnapsack.fitted]
    split_ifs with hle
    · have hsub :
          insert i (inst.attempted (cont (ω i)) (rem - inst.size i (ω i)) ω) \
          insert i (inst.fitted (cont (ω i)) (rem - inst.size i (ω i)) ω) ⊆
          inst.attempted (cont (ω i)) (rem - inst.size i (ω i)) ω \
          inst.fitted (cont (ω i)) (rem - inst.size i (ω i)) ω := by
        intro k hk
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert] at hk
        rcases hk with ⟨rfl | ha, hnf⟩
        · exact (hnf (Or.inl rfl)).elim
        · exact Finset.mem_sdiff.mpr ⟨ha, fun hf => hnf (Or.inr hf)⟩
      exact (Finset.card_le_card hsub).trans
        (inst.attempted_sdiff_fitted_card_le_one (hnd.2 (ω i)) _ ω)
    · simp

/-- Pathwise truncated-size bound (`≤ 2 B`, DGV '08 Lemma 2): on every realization `ω`,
the sum of truncated sizes `min(S_k, B)` over all attempted items is at most `2 * B`. -/
theorem StochKnapsack.attempted_sum_trunc_le_two_B {n m : ℕ} (inst : StochKnapsack n m)
    {T : AdaptTree n m} (hnd : T.NoDup ∅) (ω : Fin n → Fin m) :
    ∑ k ∈ inst.attempted T inst.B ω, min (inst.size k (ω k)) inst.B ≤ 2 * inst.B := by
  have hpart := Finset.sum_sdiff (inst.fitted_subset_attempted T inst.B ω)
    (f := fun k => min (inst.size k (ω k)) inst.B)
  have hfit :
      ∑ k ∈ inst.fitted T inst.B ω, min (inst.size k (ω k)) inst.B ≤ inst.B := by
    calc ∑ k ∈ inst.fitted T inst.B ω, min (inst.size k (ω k)) inst.B
        ≤ ∑ k ∈ inst.fitted T inst.B ω, inst.size k (ω k) :=
          Finset.sum_le_sum fun k _ => min_le_left _ _
      _ ≤ inst.B := inst.fitted_sum_size_le hnd inst.hB.le ω
  have hov :
      ∑ k ∈ inst.attempted T inst.B ω \ inst.fitted T inst.B ω,
        min (inst.size k (ω k)) inst.B ≤ inst.B := by
    calc ∑ k ∈ inst.attempted T inst.B ω \ inst.fitted T inst.B ω,
            min (inst.size k (ω k)) inst.B
        ≤ ∑ _k ∈ inst.attempted T inst.B ω \ inst.fitted T inst.B ω, inst.B :=
          Finset.sum_le_sum fun k _ => min_le_right _ _
      _ = ((inst.attempted T inst.B ω \ inst.fitted T inst.B ω).card : ℝ) * inst.B := by
          simp
      _ ≤ 1 * inst.B := by
          have hc : ((inst.attempted T inst.B ω \ inst.fitted T inst.B ω).card : ℝ) ≤ 1 := by
            exact_mod_cast inst.attempted_sdiff_fitted_card_le_one hnd inst.B ω
          exact mul_le_mul_of_nonneg_right hc inst.hB.le
      _ = inst.B := one_mul _
  linarith

/-- Non-anticipation: whether item `i` is attempted by a valid tree `T` is independent of
the coordinate `ω i`. -/
lemma StochKnapsack.attempted_indep_coord {n m : ℕ} (inst : StochKnapsack n m) :
    ∀ {T : AdaptTree n m} {tried : Finset (Fin n)} (_hnd : T.NoDup tried)
      {i : Fin n} (_hi : i ∉ tried) (rem : ℝ) (ω : Fin n → Fin m) (s : Fin m),
      (i ∈ inst.attempted T rem (Function.update ω i s)) ↔ (i ∈ inst.attempted T rem ω)
  | .stop, _, _, _, _, _, _, _ => by simp [StochKnapsack.attempted]
  | .pick j cont, tried, hnd, i, hi, rem, ω, s => by
    by_cases hij : j = i
    · subst hij
      simp [StochKnapsack.attempted]
    · have hne : j ≠ i := hij
      have hupd : Function.update ω i s j = ω j := Function.update_of_ne hne s ω
      have hi' : i ∉ insert j tried := by
        rw [Finset.mem_insert]
        push Not
        exact ⟨Ne.symm hne, hi⟩
      simp only [StochKnapsack.attempted, hupd, Finset.mem_insert]
      constructor
      · rintro (rfl | htail)
        · exact Or.inl rfl
        · right
          split_ifs at htail ⊢ with hle
          · exact (inst.attempted_indep_coord (hnd.2 (ω j)) hi' _ ω s).mp htail
          · exact htail
      · rintro (rfl | htail)
        · exact Or.inl rfl
        · right
          split_ifs at htail ⊢ with hle
          · exact (inst.attempted_indep_coord (hnd.2 (ω j)) hi' _ ω s).mpr htail
          · exact htail

/-- Expected reward of policy `T` starting from full capacity `B`. -/
def StochKnapsack.expectReward {n m : ℕ} (inst : StochKnapsack n m) (T : AdaptTree n m) : ℝ :=
  inst.expect (fun ω => inst.reward T inst.B ω)

/-- Attempt probability `Pr[i ∈ attempted(T, B, ω)]` for item `i`. -/
def StochKnapsack.attemptProb {n m : ℕ} (inst : StochKnapsack n m)
    (T : AdaptTree n m) (i : Fin n) : ℝ :=
  inst.expect (fun ω => if i ∈ inst.attempted T inst.B ω then 1 else 0)

/-- Attempt probabilities lie in `[0, 1]`. -/
lemma StochKnapsack.attemptProb_bounds {n m : ℕ} (inst : StochKnapsack n m)
    (T : AdaptTree n m) (i : Fin n) :
    0 ≤ inst.attemptProb T i ∧ inst.attemptProb T i ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun ω _ =>
      mul_nonneg (inst.omegaProb_nonneg ω) (by dsimp only; split_ifs <;> norm_num)
  · calc inst.attemptProb T i
        ≤ inst.expect (fun _ => 1) :=
          inst.expect_mono fun ω => by split_ifs <;> norm_num
      _ = 1 := inst.expect_const 1

/-- Wald's identity for adaptive decision trees: for any valid tree `T` and any per-outcome
measurable payoff `g : Fin n → Fin m → ℝ`,
`𝔼[∑_{i ∈ attempted(T)} g i (ω i)] = ∑ i, attemptProb T i * (∑ s, prob i s * g i s)`. -/
theorem StochKnapsack.wald_identity {n m : ℕ} (inst : StochKnapsack n m)
    {T : AdaptTree n m} (hnd : T.NoDup ∅) (g : Fin n → Fin m → ℝ) :
    inst.expect (fun ω => ∑ i ∈ inst.attempted T inst.B ω, g i (ω i)) =
      ∑ i : Fin n, inst.attemptProb T i * (∑ s : Fin m, inst.prob i s * g i s) := by
  have hrewrite :
      inst.expect (fun ω => ∑ i ∈ inst.attempted T inst.B ω, g i (ω i)) =
      ∑ i : Fin n,
        inst.expect (fun ω => (if i ∈ inst.attempted T inst.B ω then (1 : ℝ) else 0) * g i (ω i)) := by
    unfold StochKnapsack.expect
    calc ∑ ω : Fin n → Fin m, inst.omegaProb ω * ∑ i ∈ inst.attempted T inst.B ω, g i (ω i)
        = ∑ ω : Fin n → Fin m,
            ∑ i : Fin n,
              inst.omegaProb ω *
                ((if i ∈ inst.attempted T inst.B ω then (1 : ℝ) else 0) * g i (ω i)) := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [← Finset.mul_sum]
          congr 1
          rw [show (∑ i : Fin n,
                (if i ∈ inst.attempted T inst.B ω then (1 : ℝ) else 0) * g i (ω i)) =
              ∑ i : Fin n, if i ∈ inst.attempted T inst.B ω then g i (ω i) else 0 by
            refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring]
          rw [Finset.sum_ite_mem Finset.univ (inst.attempted T inst.B ω), Finset.univ_inter]
      _ = ∑ i : Fin n,
            ∑ ω : Fin n → Fin m,
              inst.omegaProb ω *
                ((if i ∈ inst.attempted T inst.B ω then (1 : ℝ) else 0) * g i (ω i)) :=
          Finset.sum_comm
  rw [hrewrite]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact inst.sum_omega_indep_coord i
    (fun ω => if i ∈ inst.attempted T inst.B ω then (1 : ℝ) else 0)
    (g i)
    (fun ω s => by simp [inst.attempted_indep_coord hnd (Finset.notMem_empty i) inst.B ω s])

end ModelAndTrees

/-! ## Section 2: Effective-Value LP Truncation Guard & Adaptive Upper Bounds -/

section EffectiveValueLP

/-- Single-item non-overflowing fit probability `Pr[S_i ≤ B]`. -/
def StochKnapsack.fitProb {n m : ℕ} (inst : StochKnapsack n m) (i : Fin n) : ℝ :=
  ∑ s : Fin m, if inst.size i s ≤ inst.B then inst.prob i s else 0

/-- Effective non-overflowing value `w_i := v_i · Pr[S_i ≤ B]` (DGV '08 LP objective). -/
def StochKnapsack.effVal {n m : ℕ} (inst : StochKnapsack n m) (i : Fin n) : ℝ :=
  inst.val i * inst.fitProb i

/-- Mean truncated size `μ_i := 𝔼[min(S_i, B)]`. -/
def StochKnapsack.truncMean {n m : ℕ} (inst : StochKnapsack n m) (i : Fin n) : ℝ :=
  ∑ s : Fin m, inst.prob i s * min (inst.size i s) inst.B

/-- `fitProb i ∈ [0, 1]`. -/
lemma StochKnapsack.fitProb_bounds {n m : ℕ} (inst : StochKnapsack n m) (i : Fin n) :
    0 ≤ inst.fitProb i ∧ inst.fitProb i ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun s _ => by split_ifs; exact inst.prob_nonneg i s; exact le_rfl
  · calc inst.fitProb i
        ≤ ∑ s : Fin m, inst.prob i s :=
          Finset.sum_le_sum fun s _ => by split_ifs; exact le_rfl; exact inst.prob_nonneg i s
      _ = 1 := inst.prob_sum i

/-- `0 ≤ effVal i ≤ val i`. -/
lemma StochKnapsack.effVal_bounds {n m : ℕ} (inst : StochKnapsack n m) (i : Fin n) :
    0 ≤ inst.effVal i ∧ inst.effVal i ≤ inst.val i := by
  have hfp := inst.fitProb_bounds i
  exact ⟨mul_nonneg (inst.val_nonneg i) hfp.1,
    mul_le_of_le_one_right (inst.val_nonneg i) hfp.2⟩

/-- `0 ≤ truncMean i ≤ B`. -/
lemma StochKnapsack.truncMean_bounds {n m : ℕ} (inst : StochKnapsack n m) (i : Fin n) :
    0 ≤ inst.truncMean i ∧ inst.truncMean i ≤ inst.B := by
  constructor
  · exact Finset.sum_nonneg fun s _ =>
      mul_nonneg (inst.prob_nonneg i s) (le_min (inst.size_nonneg i s) inst.hB.le)
  · calc inst.truncMean i
        ≤ ∑ s : Fin m, inst.prob i s * inst.B :=
          Finset.sum_le_sum fun s _ =>
            mul_le_mul_of_nonneg_left (min_le_right _ _) (inst.prob_nonneg i s)
      _ = (∑ s : Fin m, inst.prob i s) * inst.B := (Finset.sum_mul ..).symm
      _ = inst.B := by rw [inst.prob_sum i, one_mul]

/-- Trying single item `[i]` achieves expected reward equal to its effective value `effVal i`. -/
theorem StochKnapsack.expectReward_singleton {n m : ℕ} (inst : StochKnapsack n m) (i : Fin n) :
    inst.expectReward (AdaptTree.ofList [i]) = inst.effVal i := by
  have hrew : ∀ ω : Fin n → Fin m,
      inst.reward (AdaptTree.ofList [i]) inst.B ω =
      (1 : ℝ) * (if inst.size i (ω i) ≤ inst.B then inst.val i else 0) := by
    intro ω
    simp [AdaptTree.ofList, StochKnapsack.reward]
  unfold StochKnapsack.expectReward StochKnapsack.expect
  simp_rw [hrew]
  have hfac := inst.sum_omega_indep_coord i (fun _ => (1 : ℝ))
    (fun s => if inst.size i s ≤ inst.B then inst.val i else 0) (fun _ _ => rfl)
  rw [hfac]
  have h1 : (∑ ω : Fin n → Fin m, inst.omegaProb ω * 1) = 1 := by
    simpa using inst.omegaProb_sum_one
  rw [h1, one_mul]
  unfold StochKnapsack.effVal StochKnapsack.fitProb
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => by split_ifs <;> ring

/-- Effective-value adaptive upper bound: for every valid adaptive policy `T`,
`𝔼[Val(T)] ≤ ∑ i, effVal i * attemptProb T i`. -/
theorem StochKnapsack.expectReward_le_sum_effVal_attemptProb {n m : ℕ} (inst : StochKnapsack n m)
    {T : AdaptTree n m} (hnd : T.NoDup ∅) :
    inst.expectReward T ≤ ∑ i : Fin n, inst.effVal i * inst.attemptProb T i := by
  have hpt : ∀ ω : Fin n → Fin m,
      inst.reward T inst.B ω ≤
      ∑ i ∈ inst.attempted T inst.B ω,
        (if inst.size i (ω i) ≤ inst.B then inst.val i else 0) := by
    intro ω
    rw [inst.reward_eq_sum_fitted hnd inst.B ω]
    calc ∑ i ∈ inst.fitted T inst.B ω, inst.val i
        = ∑ i ∈ inst.fitted T inst.B ω,
            (if inst.size i (ω i) ≤ inst.B then inst.val i else 0) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          simp only [inst.fitted_size_le hi, ↓reduceIte]
      _ ≤ ∑ i ∈ inst.attempted T inst.B ω,
            (if inst.size i (ω i) ≤ inst.B then inst.val i else 0) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg
            (inst.fitted_subset_attempted T inst.B ω) fun i _ _ => ?_
          split_ifs
          · exact inst.val_nonneg i
          · exact le_rfl
  calc inst.expectReward T
      ≤ inst.expect (fun ω =>
          ∑ i ∈ inst.attempted T inst.B ω,
            if inst.size i (ω i) ≤ inst.B then inst.val i else 0) :=
        inst.expect_mono hpt
    _ = ∑ i : Fin n, inst.attemptProb T i *
          (∑ s : Fin m, inst.prob i s *
            if inst.size i s ≤ inst.B then inst.val i else 0) :=
        inst.wald_identity hnd (fun i s => if inst.size i s ≤ inst.B then inst.val i else 0)
    _ = ∑ i : Fin n, inst.effVal i * inst.attemptProb T i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hinner :
            ∑ s : Fin m, inst.prob i s * (if inst.size i s ≤ inst.B then inst.val i else 0) =
            inst.effVal i := by
          unfold StochKnapsack.effVal StochKnapsack.fitProb
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
        rw [hinner, mul_comm]

/-- Expected truncated size of attempted items equals `∑ i, truncMean i * attemptProb T i`,
and is bounded by `2 * B` for every valid adaptive policy `T` (DGV '08 Lemma 2). -/
theorem StochKnapsack.sum_truncMean_attemptProb_le_two_B {n m : ℕ} (inst : StochKnapsack n m)
    {T : AdaptTree n m} (hnd : T.NoDup ∅) :
    ∑ i : Fin n, inst.truncMean i * inst.attemptProb T i ≤ 2 * inst.B := by
  have hw := inst.wald_identity hnd (fun i s => min (inst.size i s) inst.B)
  have hcomm :
      ∑ i : Fin n, inst.truncMean i * inst.attemptProb T i =
      ∑ i : Fin n, inst.attemptProb T i *
        (∑ s : Fin m, inst.prob i s * min (inst.size i s) inst.B) := by
    refine Finset.sum_congr rfl fun i _ => by unfold StochKnapsack.truncMean; ring
  rw [hcomm, ← hw]
  calc inst.expect (fun ω => ∑ i ∈ inst.attempted T inst.B ω, min (inst.size i (ω i)) inst.B)
      ≤ inst.expect (fun _ => 2 * inst.B) :=
        inst.expect_mono (fun ω => inst.attempted_sum_trunc_le_two_B hnd ω)
    _ = 2 * inst.B := inst.expect_const (2 * inst.B)

/-- Feasibility in the DGV '08 truncated-size knapsack LP with capacity budget `cap`. -/
def StochKnapsack.IsLPFeasible {n m : ℕ} (inst : StochKnapsack n m) (cap : ℝ)
    (x : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ∑ i : Fin n, inst.truncMean i * x i ≤ cap

/-- Effective-value LP objective `∑ i, effVal i * x i`. -/
def StochKnapsack.effLPObj {n m : ℕ} (inst : StochKnapsack n m) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, inst.effVal i * x i

/-- Raw-value LP objective `∑ i, val i * x i` (strictly invalid as an adaptivity-gap surrogate
when items can overflow capacity `B`). -/
def StochKnapsack.rawLPObj {n m : ℕ} (inst : StochKnapsack n m) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, inst.val i * x i

/-- For every valid adaptive policy `T`, `x_i := attemptProb T i` is feasible in `LP(2 B)` and
`x_i / 2` is feasible in `LP(B)`, bounding `expectReward T ≤ 2 * effLPObj (x / 2)`. -/
theorem StochKnapsack.adaptTree_half_attemptProb_lp_B_feasible {n m : ℕ}
    (inst : StochKnapsack n m) {T : AdaptTree n m} (hnd : T.NoDup ∅) :
    inst.IsLPFeasible (2 * inst.B) (inst.attemptProb T) ∧
    inst.IsLPFeasible inst.B (fun i => inst.attemptProb T i / 2) ∧
    inst.expectReward T ≤ 2 * inst.effLPObj (fun i => inst.attemptProb T i / 2) := by
  have h2B : inst.IsLPFeasible (2 * inst.B) (inst.attemptProb T) :=
    ⟨fun i => inst.attemptProb_bounds T i, inst.sum_truncMean_attemptProb_le_two_B hnd⟩
  have hB : inst.IsLPFeasible inst.B (fun i => inst.attemptProb T i / 2) := by
    refine ⟨fun i => ?_, ?_⟩
    · have hb := inst.attemptProb_bounds T i
      exact ⟨by linarith, by linarith⟩
    · have hsum :
          ∑ i : Fin n, inst.truncMean i * (inst.attemptProb T i / 2) =
          (∑ i : Fin n, inst.truncMean i * inst.attemptProb T i) / 2 := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsum]
      linarith [h2B.2]
  have hobj : inst.expectReward T ≤ 2 * inst.effLPObj (fun i => inst.attemptProb T i / 2) := by
    have heq : 2 * inst.effLPObj (fun i => inst.attemptProb T i / 2) =
        ∑ i : Fin n, inst.effVal i * inst.attemptProb T i := by
      unfold StochKnapsack.effLPObj
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [heq]
    exact inst.expectReward_le_sum_effVal_attemptProb hnd
  exact ⟨h2B, hB, hobj⟩

/-- Single-item counterexample instance showing why the raw-value LP objective `∑ v_i x_i`
must be replaced by effective non-overflowing value `w_i := v_i · Pr[S_i ≤ B]`:
`B = 1`, `v_0 = 100`, `S_0 = 0` w.p. `1/100` and `S_0 = 2` w.p. `99/100`. -/
def rawLPBlowupInst : StochKnapsack 1 2 where
  B := 1
  hB := by norm_num
  val := fun _ => 100
  val_nonneg := fun _ => by norm_num
  prob := fun _ s => if s = 0 then (1 : ℝ) / 100 else (99 : ℝ) / 100
  prob_nonneg := fun _ s => by fin_cases s <;> norm_num
  prob_sum := fun _ => by simp [Fin.sum_univ_two]; norm_num
  size := fun _ s => if s = 0 then 0 else 2
  size_nonneg := fun _ s => by fin_cases s <;> norm_num

/-- **Mandatory Effective-Value Truncation Counterexample (`dgv08_raw_lp_blowup_counterexample`):**
On `rawLPBlowupInst` (`B = 1`, `v_0 = 100`, `Pr[S_0 = 2 > 1] = 99/100`):
1. `truncMean 0 = 99/100 ≤ 1`, so `x = (1)` is `LP(1)`-feasible;
2. `effVal 0 = 1`, so `effLPObj (1) = 1`;
3. `rawLPObj (1) = 100`;
4. Every duplicate-free non-adaptive list achieves `≤ 1`, and `[0]` attains `1`;
5. Hence `rawLPObj (1) / NonAdap = 100 > 4`, whereas `effLPObj (1) / NonAdap = 1 ≤ 4`. -/
theorem dgv08_raw_lp_blowup_counterexample :
    rawLPBlowupInst.truncMean 0 = 99 / 100 ∧
    rawLPBlowupInst.effVal 0 = 1 ∧
    rawLPBlowupInst.IsLPFeasible 1 (fun _ => 1) ∧
    rawLPBlowupInst.rawLPObj (fun _ => 1) = 100 ∧
    rawLPBlowupInst.effLPObj (fun _ => 1) = 1 ∧
    rawLPBlowupInst.expectReward (AdaptTree.ofList [0]) = 1 ∧
    (∀ L : List (Fin 1), L.Nodup → rawLPBlowupInst.expectReward (AdaptTree.ofList L) ≤ 1) ∧
    rawLPBlowupInst.rawLPObj (fun _ => 1) /
      rawLPBlowupInst.expectReward (AdaptTree.ofList [0]) = 100 ∧
    (4 : ℝ) < rawLPBlowupInst.rawLPObj (fun _ => 1) /
      rawLPBlowupInst.expectReward (AdaptTree.ofList [0]) := by
  have hmu : rawLPBlowupInst.truncMean 0 = 99 / 100 := by
    unfold StochKnapsack.truncMean rawLPBlowupInst
    simp [Fin.sum_univ_two]
  have heff : rawLPBlowupInst.effVal 0 = 1 := by
    unfold StochKnapsack.effVal StochKnapsack.fitProb rawLPBlowupInst
    simp [Fin.sum_univ_two]
  have hfeas : rawLPBlowupInst.IsLPFeasible 1 (fun _ => 1) := by
    refine ⟨fun _ => ⟨by norm_num, le_rfl⟩, ?_⟩
    simp [hmu]
    norm_num
  have hraw : rawLPBlowupInst.rawLPObj (fun _ => 1) = 100 := by
    unfold StochKnapsack.rawLPObj rawLPBlowupInst
    simp
  have hefflp : rawLPBlowupInst.effLPObj (fun _ => 1) = 1 := by
    unfold StochKnapsack.effLPObj
    simp [heff]
  have hna1 : rawLPBlowupInst.expectReward (AdaptTree.ofList [0]) = 1 := by
    rw [rawLPBlowupInst.expectReward_singleton 0, heff]
  have hall : ∀ L : List (Fin 1), L.Nodup →
      rawLPBlowupInst.expectReward (AdaptTree.ofList L) ≤ 1 := by
    intro L hnd
    have hndT := AdaptTree.ofList_noDup (m := 2) L ∅ hnd (fun _ _ => Finset.notMem_empty _)
    calc rawLPBlowupInst.expectReward (AdaptTree.ofList L)
        ≤ ∑ i : Fin 1, rawLPBlowupInst.effVal i *
            rawLPBlowupInst.attemptProb (AdaptTree.ofList L) i :=
          rawLPBlowupInst.expectReward_le_sum_effVal_attemptProb hndT
      _ = 1 * rawLPBlowupInst.attemptProb (AdaptTree.ofList L) 0 := by
          simp [heff]
      _ ≤ 1 * 1 := by
          have hb := (rawLPBlowupInst.attemptProb_bounds (AdaptTree.ofList L) 0).2
          linarith
      _ = 1 := one_mul 1
  refine ⟨hmu, heff, hfeas, hraw, hefflp, hna1, hall, ?_, ?_⟩
  · rw [hraw, hna1]; norm_num
  · rw [hraw, hna1]; norm_num

end EffectiveValueLP

/-! ## Section 3: Polymatroid Truncated-Sum Bound, Lemma 4, & Exact Adaptivity Gap `≤ 4` -/

section AdaptivityGapFour

/-- Normalized truncated subset-sum function `hFunc S := 𝔼[min(∑_{i ∈ S} S_i, B)] / B`. -/
def StochKnapsack.hFunc {n m : ℕ} (inst : StochKnapsack n m) (S : Finset (Fin n)) : ℝ :=
  inst.expect (fun ω => min (∑ i ∈ S, inst.size i (ω i)) inst.B / inst.B)

/-- Elementary overflow truncation lemma: if a sum of nonnegative numbers exceeds `B > 0`,
then the sum of their `B`-truncations is at least `B`. -/
lemma sum_min_ge_of_sum_gt {α : Type*} (S : Finset α) (a : α → ℝ) {B : ℝ}
    (hB : 0 ≤ B) (ha : ∀ i ∈ S, 0 ≤ a i) (hgt : B < ∑ i ∈ S, a i) :
    B ≤ ∑ i ∈ S, min (a i) B := by
  by_cases hex : ∃ i ∈ S, B ≤ a i
  · rcases hex with ⟨i0, hi0, hge⟩
    calc B = min (a i0) B := (min_eq_right hge).symm
      _ ≤ ∑ i ∈ S, min (a i) B :=
        Finset.single_le_sum (fun i hi => le_min (ha i hi) hB) hi0
  · push Not at hex
    have heq : ∑ i ∈ S, min (a i) B = ∑ i ∈ S, a i :=
      Finset.sum_congr rfl fun i hi => min_eq_left (hex i hi).le
    rw [heq]
    exact hgt.le

/-- **Adaptive Prefix Truncated-Mass Upper Bound (`adaptTree_prefix_trunc_le_two_hFunc`):**
for every valid adaptive tree `T` and every subset `S : Finset (Fin n)`,
`∑_{i ∈ S} (μ_i / B) · Pr[i ∈ attempted(T)] ≤ 2 · hFunc S`. -/
theorem StochKnapsack.adaptTree_prefix_trunc_le_two_hFunc {n m : ℕ} (inst : StochKnapsack n m)
    {T : AdaptTree n m} (hnd : T.NoDup ∅) (S : Finset (Fin n)) :
    ∑ i ∈ S, (inst.truncMean i / inst.B) * inst.attemptProb T i ≤ 2 * inst.hFunc S := by
  have hw := inst.wald_identity hnd (fun i s => if i ∈ S then min (inst.size i s) inst.B / inst.B else 0)
  have hlhs :
      ∑ i ∈ S, (inst.truncMean i / inst.B) * inst.attemptProb T i =
      ∑ i : Fin n, inst.attemptProb T i *
        (∑ s : Fin m, inst.prob i s *
          if i ∈ S then min (inst.size i s) inst.B / inst.B else 0) := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun i hi => ?_
      simp only [hi, ↓reduceIte]
      have hsum :
          ∑ s : Fin m, inst.prob i s * (min (inst.size i s) inst.B / inst.B) =
          inst.truncMean i / inst.B := by
        unfold StochKnapsack.truncMean
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun s _ => by ring
      rw [hsum, mul_comm]
    · intro i _ hi
      simp [hi]
  rw [hlhs, ← hw]
  unfold StochKnapsack.hFunc
  rw [← inst.expect_const_mul 2]
  refine inst.expect_mono fun ω => ?_
  have hsum_eq :
      (∑ i ∈ inst.attempted T inst.B ω,
        if i ∈ S then min (inst.size i (ω i)) inst.B / inst.B else 0) =
      (∑ i ∈ inst.attempted T inst.B ω ∩ S, min (inst.size i (ω i)) inst.B) / inst.B := by
    rw [Finset.sum_div, ← Finset.sum_ite_mem (inst.attempted T inst.B ω) S]
  rw [hsum_eq]
  have hBpos : 0 < inst.B := inst.hB
  have hnum :
      ∑ i ∈ inst.attempted T inst.B ω ∩ S, min (inst.size i (ω i)) inst.B ≤
      2 * min (∑ i ∈ S, inst.size i (ω i)) inst.B := by
    by_cases hle : ∑ i ∈ S, inst.size i (ω i) ≤ inst.B
    · rw [min_eq_left hle]
      have h1 :
          ∑ i ∈ inst.attempted T inst.B ω ∩ S, min (inst.size i (ω i)) inst.B ≤
          ∑ i ∈ S, inst.size i (ω i) := by
        calc ∑ i ∈ inst.attempted T inst.B ω ∩ S, min (inst.size i (ω i)) inst.B
            ≤ ∑ i ∈ inst.attempted T inst.B ω ∩ S, inst.size i (ω i) :=
              Finset.sum_le_sum fun i _ => min_le_left _ _
          _ ≤ ∑ i ∈ S, inst.size i (ω i) :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
                fun i _ _ => inst.size_nonneg i (ω i)
      have h0 : 0 ≤ ∑ i ∈ S, inst.size i (ω i) :=
        Finset.sum_nonneg fun i _ => inst.size_nonneg i (ω i)
      linarith
    · push Not at hle
      rw [min_eq_right hle.le]
      calc ∑ i ∈ inst.attempted T inst.B ω ∩ S, min (inst.size i (ω i)) inst.B
          ≤ ∑ i ∈ inst.attempted T inst.B ω, min (inst.size i (ω i)) inst.B :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
              fun i _ _ => le_min (inst.size_nonneg i (ω i)) inst.hB.le
        _ ≤ 2 * inst.B := inst.attempted_sum_trunc_le_two_B hnd ω
  have hdiv := div_le_div_of_nonneg_right hnum hBpos.le
  linarith [show (2 * min (∑ i ∈ S, inst.size i (ω i)) inst.B) / inst.B =
      2 * (min (∑ i ∈ S, inst.size i (ω i)) inst.B / inst.B) by ring]

/-- Pathwise prefix lower bound for any non-adaptive list `P ++ Q`: on every realization `ω`,
the truncated size attempted within prefix `P` is at least `min (∑_{i ∈ P} S_i) rem`. -/
lemma StochKnapsack.ofList_prefix_sum_trunc_ge {n m : ℕ} (inst : StochKnapsack n m) :
    ∀ (P Q : List (Fin n)) (rem : ℝ) (ω : Fin n → Fin m),
      (P ++ Q).Nodup → 0 ≤ rem → rem ≤ inst.B →
      min (∑ i ∈ P.toFinset, inst.size i (ω i)) rem ≤
        ∑ i ∈ inst.attempted (AdaptTree.ofList (P ++ Q)) rem ω ∩ P.toFinset,
          min (inst.size i (ω i)) inst.B
  | [], _, rem, _, _, hrem0, _ => by
    simp [hrem0]
  | a :: P', Q, rem, ω, hnd, hrem0, hremB => by
    rw [List.cons_append, List.nodup_cons] at hnd
    have ha_not_P' : a ∉ P'.toFinset := by
      simp only [List.mem_toFinset]
      exact fun h => hnd.1 (List.mem_append_left Q h)
    have hto : (a :: P').toFinset = insert a P'.toFinset := by simp
    rw [hto, Finset.sum_insert ha_not_P']
    simp only [List.cons_append, AdaptTree.ofList, StochKnapsack.attempted]
    split_ifs with hle
    · have ih := inst.ofList_prefix_sum_trunc_ge P' Q (rem - inst.size a (ω a)) ω
        hnd.2 (sub_nonneg.mpr hle) (by linarith [inst.size_nonneg a (ω a)])
      have ha_not_att : a ∉ inst.attempted (AdaptTree.ofList (P' ++ Q))
          (rem - inst.size a (ω a)) ω := by
        intro hmem
        have hnd' := AdaptTree.ofList_noDup (m := m) (P' ++ Q) {a} hnd.2
          (fun x hx hxa => hnd.1 ((Finset.mem_singleton.mp hxa) ▸ hx))
        exact inst.attempted_disjoint_tried hnd' hmem (Finset.mem_singleton_self a)
      have hinter :
          insert a (inst.attempted (AdaptTree.ofList (P' ++ Q)) (rem - inst.size a (ω a)) ω) ∩
            insert a P'.toFinset =
          insert a (inst.attempted (AdaptTree.ofList (P' ++ Q)) (rem - inst.size a (ω a)) ω ∩
            P'.toFinset) := by
        ext k
        simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨hk | ha, hk' | hp⟩
          · exact Or.inl hk
          · exact Or.inl hk
          · exact Or.inl hk'
          · exact Or.inr ⟨ha, hp⟩
        · rintro (rfl | ⟨ha, hp⟩)
          · exact ⟨Or.inl rfl, Or.inl rfl⟩
          · exact ⟨Or.inr ha, Or.inr hp⟩
      have ha_not_sub : a ∉ inst.attempted (AdaptTree.ofList (P' ++ Q))
          (rem - inst.size a (ω a)) ω ∩ P'.toFinset :=
        fun h => ha_not_att (Finset.mem_inter.mp h).1
      rw [hinter, Finset.sum_insert ha_not_sub]
      have ha_min : min (inst.size a (ω a)) inst.B = inst.size a (ω a) :=
        min_eq_left (hle.trans hremB)
      rw [ha_min]
      have hmin_add :
          min (inst.size a (ω a) + ∑ i ∈ P'.toFinset, inst.size i (ω i)) rem =
          inst.size a (ω a) +
            min (∑ i ∈ P'.toFinset, inst.size i (ω i)) (rem - inst.size a (ω a)) := by
        by_cases hsum : inst.size a (ω a) + ∑ i ∈ P'.toFinset, inst.size i (ω i) ≤ rem
        · rw [min_eq_left hsum, min_eq_left (by linarith)]
        · push Not at hsum
          rw [min_eq_right hsum.le, min_eq_right (by linarith)]
          ring
      rw [hmin_add]
      linarith
    · push Not at hle
      have hinter : insert a (∅ : Finset (Fin n)) ∩ insert a P'.toFinset = {a} := by
        ext k; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.mem_insert,
          Finset.notMem_empty, or_false]
        constructor
        · rintro ⟨rfl, _⟩; rfl
        · rintro rfl; exact ⟨rfl, Or.inl rfl⟩
      rw [hinter, Finset.sum_singleton]
      exact (min_le_right _ _).trans (le_min hle.le hremB)

/-- **Greedy Prefix Truncated-Mass Lower Bound (`ofList_prefix_trunc_ge_hFunc`):**
for any `Nodup` list `P ++ Q`, the expected normalized truncated mass attempted on prefix `P`
is at least `hFunc P.toFinset`. -/
theorem StochKnapsack.ofList_prefix_trunc_ge_hFunc {n m : ℕ} (inst : StochKnapsack n m)
    (P Q : List (Fin n)) (hnd : (P ++ Q).Nodup) :
    inst.hFunc P.toFinset ≤
      ∑ i ∈ P.toFinset, (inst.truncMean i / inst.B) *
        inst.attemptProb (AdaptTree.ofList (P ++ Q)) i := by
  have hndT := AdaptTree.ofList_noDup (m := m) (P ++ Q) ∅ hnd (fun _ _ => Finset.notMem_empty _)
  have hw := inst.wald_identity hndT
    (fun i s => if i ∈ P.toFinset then min (inst.size i s) inst.B / inst.B else 0)
  have hrhs :
      ∑ i ∈ P.toFinset, (inst.truncMean i / inst.B) *
        inst.attemptProb (AdaptTree.ofList (P ++ Q)) i =
      ∑ i : Fin n, inst.attemptProb (AdaptTree.ofList (P ++ Q)) i *
        (∑ s : Fin m, inst.prob i s *
          if i ∈ P.toFinset then min (inst.size i s) inst.B / inst.B else 0) := by
    rw [← Finset.sum_subset (Finset.subset_univ P.toFinset)]
    · refine Finset.sum_congr rfl fun i hi => ?_
      simp only [hi, ↓reduceIte]
      have hsum :
          ∑ s : Fin m, inst.prob i s * (min (inst.size i s) inst.B / inst.B) =
          inst.truncMean i / inst.B := by
        unfold StochKnapsack.truncMean
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun s _ => by ring
      rw [hsum, mul_comm]
    · intro i _ hi
      simp [hi]
  rw [hrhs, ← hw]
  unfold StochKnapsack.hFunc
  refine inst.expect_mono fun ω => ?_
  have hsum_eq :
      (∑ i ∈ inst.attempted (AdaptTree.ofList (P ++ Q)) inst.B ω,
        if i ∈ P.toFinset then min (inst.size i (ω i)) inst.B / inst.B else 0) =
      (∑ i ∈ inst.attempted (AdaptTree.ofList (P ++ Q)) inst.B ω ∩ P.toFinset,
        min (inst.size i (ω i)) inst.B) / inst.B := by
    rw [Finset.sum_div,
      ← Finset.sum_ite_mem (inst.attempted (AdaptTree.ofList (P ++ Q)) inst.B ω) P.toFinset]
  rw [hsum_eq]
  exact div_le_div_of_nonneg_right
    (inst.ofList_prefix_sum_trunc_ge P Q inst.B ω hnd inst.hB.le le_rfl) inst.hB.le

/-- **Dean–Goemans–Vondrák '08 Lemma 4 (`dgv08_lemma4_prod_lower_bound`):**
for every subset `S : Finset (Fin n)`,
`1 - ∏_{i ∈ S} (1 - μ_i / B) ≤ 𝔼[min(∑_{i ∈ S} S_i, B)] / B = hFunc S`. -/
theorem StochKnapsack.dgv08_lemma4_prod_lower_bound {n m : ℕ} (inst : StochKnapsack n m)
    (S : Finset (Fin n)) :
    1 - ∏ i ∈ S, (1 - inst.truncMean i / inst.B) ≤ inst.hFunc S := by
  have hcompl :
      inst.expect (fun ω => 1 - min (∑ i ∈ S, inst.size i (ω i)) inst.B / inst.B) ≤
      ∏ i ∈ S, (1 - inst.truncMean i / inst.B) := by
    refine Finset.induction_on S ?_ ?_
    · simp [StochKnapsack.expect_const, min_eq_left inst.hB.le]
    · intro a S' ha ih
      rw [Finset.prod_insert ha]
      have hpt : ∀ ω : Fin n → Fin m,
          1 - min (∑ i ∈ insert a S', inst.size i (ω i)) inst.B / inst.B ≤
          (1 - min (∑ i ∈ S', inst.size i (ω i)) inst.B / inst.B) *
            (1 - min (inst.size a (ω a)) inst.B / inst.B) := by
        intro ω
        set A : ℝ := min (∑ i ∈ S', inst.size i (ω i)) inst.B / inst.B
        set C : ℝ := min (inst.size a (ω a)) inst.B / inst.B
        have hA0 : 0 ≤ A := div_nonneg
          (le_min (Finset.sum_nonneg fun i _ => inst.size_nonneg i (ω i)) inst.hB.le) inst.hB.le
        have hA1 : A ≤ 1 := (div_le_one inst.hB).mpr (min_le_right _ _)
        have hC0 : 0 ≤ C := div_nonneg (le_min (inst.size_nonneg a (ω a)) inst.hB.le) inst.hB.le
        have hC1 : C ≤ 1 := (div_le_one inst.hB).mpr (min_le_right _ _)
        have hsum_ins : ∑ i ∈ insert a S', inst.size i (ω i) =
            inst.size a (ω a) + ∑ i ∈ S', inst.size i (ω i) := Finset.sum_insert ha
        have hmin_ge : min (A + C) 1 ≤
            min (∑ i ∈ insert a S', inst.size i (ω i)) inst.B / inst.B := by
          rw [hsum_ins]
          by_cases h1 : A + C ≤ 1
          · rw [min_eq_left h1]
            have hleB : min (∑ i ∈ S', inst.size i (ω i)) inst.B +
                min (inst.size a (ω a)) inst.B ≤ inst.B := by
              have hmul := mul_le_mul_of_nonneg_right h1 inst.hB.le
              have heq : (A + C) * inst.B =
                  min (∑ i ∈ S', inst.size i (ω i)) inst.B + min (inst.size a (ω a)) inst.B := by
                dsimp only [A, C]
                field_simp [inst.hB.ne']
              linarith
            have hle_sum : min (∑ i ∈ S', inst.size i (ω i)) inst.B +
                min (inst.size a (ω a)) inst.B ≤
                inst.size a (ω a) + ∑ i ∈ S', inst.size i (ω i) := by
              linarith [min_le_left (∑ i ∈ S', inst.size i (ω i)) inst.B,
                min_le_left (inst.size a (ω a)) inst.B]
            have hle_min := le_min hle_sum hleB
            have hdiv := div_le_div_of_nonneg_right hle_min inst.hB.le
            have heq : (min (∑ i ∈ S', inst.size i (ω i)) inst.B +
                min (inst.size a (ω a)) inst.B) / inst.B = A + C := by
              dsimp only [A, C]; ring
            linarith
          · push Not at h1
            rw [min_eq_right h1.le]
            have hgtB : inst.B < min (∑ i ∈ S', inst.size i (ω i)) inst.B +
                min (inst.size a (ω a)) inst.B := by
              have hmul := mul_lt_mul_of_pos_right h1 inst.hB
              have heq : (A + C) * inst.B =
                  min (∑ i ∈ S', inst.size i (ω i)) inst.B + min (inst.size a (ω a)) inst.B := by
                dsimp only [A, C]
                field_simp [inst.hB.ne']
              linarith
            have hgt_sum : inst.B ≤ inst.size a (ω a) + ∑ i ∈ S', inst.size i (ω i) := by
              linarith [min_le_left (∑ i ∈ S', inst.size i (ω i)) inst.B,
                min_le_left (inst.size a (ω a)) inst.B]
            rw [min_eq_right hgt_sum, div_self inst.hB.ne']
        have h1sub : 1 - min (A + C) 1 ≤ (1 - A) * (1 - C) := by
          by_cases h1 : A + C ≤ 1
          · rw [min_eq_left h1]
            nlinarith
          · push Not at h1
            rw [min_eq_right h1.le]
            nlinarith
        linarith
      have hind_S' : ∀ (ω : Fin n → Fin m) (s : Fin m),
          (1 - min (∑ i ∈ S', inst.size i (Function.update ω a s i)) inst.B / inst.B) =
          (1 - min (∑ i ∈ S', inst.size i (ω i)) inst.B / inst.B) := by
        intro ω s
        have hsum : ∑ i ∈ S', inst.size i (Function.update ω a s i) =
            ∑ i ∈ S', inst.size i (ω i) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hne : i ≠ a := fun h => ha (h ▸ hi)
          rw [Function.update_of_ne hne]
        rw [hsum]
      calc inst.expect (fun ω =>
              1 - min (∑ i ∈ insert a S', inst.size i (ω i)) inst.B / inst.B)
          ≤ inst.expect (fun ω =>
              (1 - min (∑ i ∈ S', inst.size i (ω i)) inst.B / inst.B) *
                (1 - min (inst.size a (ω a)) inst.B / inst.B)) :=
            inst.expect_mono hpt
        _ = inst.expect (fun ω =>
              1 - min (∑ i ∈ S', inst.size i (ω i)) inst.B / inst.B) *
            (∑ s : Fin m, inst.prob a s * (1 - min (inst.size a s) inst.B / inst.B)) := by
            unfold StochKnapsack.expect
            exact inst.sum_omega_indep_coord a
              (fun ω => 1 - min (∑ i ∈ S', inst.size i (ω i)) inst.B / inst.B)
              (fun s => 1 - min (inst.size a s) inst.B / inst.B) hind_S'
        _ = inst.expect (fun ω =>
              1 - min (∑ i ∈ S', inst.size i (ω i)) inst.B / inst.B) *
            (1 - inst.truncMean a / inst.B) := by
            congr 1
            have h1 :
                ∑ s : Fin m, inst.prob a s * (1 - min (inst.size a s) inst.B / inst.B) =
                (∑ s : Fin m, inst.prob a s) -
                  (∑ s : Fin m, inst.prob a s * min (inst.size a s) inst.B) / inst.B := by
              rw [Finset.sum_div, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun s _ => by ring
            rw [h1, inst.prob_sum a]
            rfl
        _ ≤ (∏ i ∈ S', (1 - inst.truncMean i / inst.B)) * (1 - inst.truncMean a / inst.B) := by
            have hfac_nn : 0 ≤ 1 - inst.truncMean a / inst.B := by
              have hb := (inst.truncMean_bounds a).2
              have hdiv : inst.truncMean a / inst.B ≤ 1 := (div_le_one inst.hB).mpr hb
              linarith
            exact mul_le_mul_of_nonneg_right ih hfac_nn
        _ = (1 - inst.truncMean a / inst.B) * ∏ i ∈ S', (1 - inst.truncMean i / inst.B) :=
            mul_comm _ _
  have hlin :
      inst.expect (fun ω => 1 - min (∑ i ∈ S, inst.size i (ω i)) inst.B / inst.B) =
      1 - inst.hFunc S := by
    unfold StochKnapsack.hFunc StochKnapsack.expect
    calc ∑ ω : Fin n → Fin m,
            inst.omegaProb ω * (1 - min (∑ i ∈ S, inst.size i (ω i)) inst.B / inst.B)
        = (∑ ω : Fin n → Fin m, inst.omegaProb ω) -
            ∑ ω : Fin n → Fin m,
              inst.omegaProb ω * (min (∑ i ∈ S, inst.size i (ω i)) inst.B / inst.B) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun ω _ => by ring
      _ = 1 - ∑ ω : Fin n → Fin m,
            inst.omegaProb ω * (min (∑ i ∈ S, inst.size i (ω i)) inst.B / inst.B) := by
          rw [inst.omegaProb_sum_one]
  linarith

/-- Maximum single-item effective value `max_i effVal i` (or `0` when `n = 0`). -/
def StochKnapsack.maxEffVal {n m : ℕ} (inst : StochKnapsack n m) : ℝ :=
  if h : (Finset.univ : Finset (Fin n)).Nonempty then
    Finset.univ.sup' h inst.effVal
  else 0

/-- `maxEffVal` is nonnegative and dominates `effVal i` for every item `i`. -/
lemma StochKnapsack.effVal_le_maxEffVal {n m : ℕ} (inst : StochKnapsack n m) (i : Fin n) :
    inst.effVal i ≤ inst.maxEffVal := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ i⟩
  unfold StochKnapsack.maxEffVal
  simp only [hne, ↓reduceDIte]
  exact Finset.le_sup' inst.effVal (Finset.mem_univ i)

/-- `0 ≤ maxEffVal`. -/
lemma StochKnapsack.maxEffVal_nonneg {n m : ℕ} (inst : StochKnapsack n m) :
    0 ≤ inst.maxEffVal := by
  unfold StochKnapsack.maxEffVal
  split_ifs with hne
  · rcases hne with ⟨i, hi⟩
    exact (inst.effVal_bounds i).1.trans (Finset.le_sup' inst.effVal hi)
  · exact le_rfl

/-- Attempted-vs-fitted decomposition: for every valid policy `T`,
`∑ i, effVal i * attemptProb T i ≤ expectReward T + maxEffVal`. -/
theorem StochKnapsack.sum_effVal_attemptProb_le_expectReward_add_maxEffVal {n m : ℕ}
    (inst : StochKnapsack n m) {T : AdaptTree n m} (hnd : T.NoDup ∅) :
    ∑ i : Fin n, inst.effVal i * inst.attemptProb T i ≤
      inst.expectReward T + inst.maxEffVal := by
  have hw := inst.wald_identity hnd (fun i _ => inst.effVal i)
  have hlhs :
      ∑ i : Fin n, inst.effVal i * inst.attemptProb T i =
      inst.expect (fun ω => ∑ i ∈ inst.attempted T inst.B ω, inst.effVal i) := by
    rw [hw]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsum : ∑ s : Fin m, inst.prob i s * inst.effVal i = inst.effVal i := by
      rw [← Finset.sum_mul, inst.prob_sum i, one_mul]
    rw [hsum, mul_comm]
  rw [hlhs]
  have hrhs : inst.expectReward T + inst.maxEffVal =
      inst.expect (fun ω => inst.reward T inst.B ω + inst.maxEffVal) := by
    rw [inst.expect_add, inst.expect_const]
    rfl
  rw [hrhs]
  refine inst.expect_mono fun ω => ?_
  have hpart := Finset.sum_sdiff (inst.fitted_subset_attempted T inst.B ω) (f := inst.effVal)
  rw [inst.reward_eq_sum_fitted hnd inst.B ω]
  have hfit :
      ∑ i ∈ inst.fitted T inst.B ω, inst.effVal i ≤
      ∑ i ∈ inst.fitted T inst.B ω, inst.val i :=
    Finset.sum_le_sum fun i _ => (inst.effVal_bounds i).2
  have hov :
      ∑ i ∈ inst.attempted T inst.B ω \ inst.fitted T inst.B ω, inst.effVal i ≤
      inst.maxEffVal := by
    calc ∑ i ∈ inst.attempted T inst.B ω \ inst.fitted T inst.B ω, inst.effVal i
        ≤ ∑ _i ∈ inst.attempted T inst.B ω \ inst.fitted T inst.B ω, inst.maxEffVal :=
          Finset.sum_le_sum fun i _ => inst.effVal_le_maxEffVal i
      _ = ((inst.attempted T inst.B ω \ inst.fitted T inst.B ω).card : ℝ) * inst.maxEffVal := by
          simp
      _ ≤ 1 * inst.maxEffVal := by
          have hc : ((inst.attempted T inst.B ω \ inst.fitted T inst.B ω).card : ℝ) ≤ 1 := by
            exact_mod_cast inst.attempted_sdiff_fitted_card_le_one hnd inst.B ω
          exact mul_le_mul_of_nonneg_right hc inst.maxEffVal_nonneg
      _ = inst.maxEffVal := one_mul _
  linarith

/-- Discrete Abel summation comparison: if `ρ` is nonincreasing and nonnegative on a list `L`,
and every prefix sum of `a` is bounded by `c` times the prefix sum of `b`, then
`∑_{i ∈ L} ρ_i a_i ≤ c · ∑_{i ∈ L} ρ_i b_i`. -/
lemma abel_sum_list_le {α : Type*} [DecidableEq α] (ρ a b : α → ℝ) (c : ℝ) :
    ∀ (L : List α),
      L.Nodup →
      L.Pairwise (fun x y => ρ y ≤ ρ x) →
      (∀ x ∈ L, 0 ≤ ρ x) →
      (∀ P Q : List α, P ++ Q = L →
        ∑ x ∈ P.toFinset, a x ≤ c * ∑ x ∈ P.toFinset, b x) →
      ∑ x ∈ L.toFinset, ρ x * a x ≤ c * ∑ x ∈ L.toFinset, ρ x * b x := by
  intro L
  induction L using List.reverseRecOn generalizing ρ with
  | nil =>
    intro _ _ _ _
    simp
  | append_singleton init last ih =>
    intro hnd hpw hnn hpref
    have hnd_init : init.Nodup := (List.nodup_append.mp hnd).1
    have hlast_not : last ∉ init := by
      have hdisj := (List.nodup_append.mp hnd).2.2
      exact fun hm => hdisj last hm last (List.mem_singleton_self _) rfl
    have hlast_not_fs : last ∉ init.toFinset := by
      simpa [List.mem_toFinset] using hlast_not
    have hpw_split := List.pairwise_append.mp hpw
    have hpw_init : init.Pairwise (fun x y => ρ y ≤ ρ x) := hpw_split.1
    have hge_last : ∀ x ∈ init, ρ last ≤ ρ x :=
      fun x hx => hpw_split.2.2 x hx last (List.mem_singleton_self _)
    have hρ_last_nn : 0 ≤ ρ last := hnn last (List.mem_append_right _ (List.mem_singleton_self _))
    -- Subtract `ρ last` from `ρ` on `init` to apply IH!
    let ρ' : α → ℝ := fun x => ρ x - ρ last
    have hpw' : init.Pairwise (fun x y => ρ' y ≤ ρ' x) :=
      hpw_init.imp fun h => by dsimp only [ρ']; linarith
    have hnn' : ∀ x ∈ init, 0 ≤ ρ' x := fun x hx => sub_nonneg.mpr (hge_last x hx)
    have hpref_init : ∀ P Q : List α, P ++ Q = init →
        ∑ x ∈ P.toFinset, a x ≤ c * ∑ x ∈ P.toFinset, b x := by
      intro P Q hPQ
      exact hpref P (Q ++ [last]) (by rw [← List.append_assoc, hPQ])
    have hih := ih ρ' hnd_init hpw' hnn' hpref_init
    have hfull := hpref (init ++ [last]) [] (List.append_nil _)
    have hfs : (init ++ [last]).toFinset = insert last init.toFinset := by
      ext x; simp
    rw [hfs, Finset.sum_insert hlast_not_fs, Finset.sum_insert hlast_not_fs]
    rw [hfs, Finset.sum_insert hlast_not_fs, Finset.sum_insert hlast_not_fs] at hfull
    have hdecomp_a :
        ∑ x ∈ init.toFinset, ρ x * a x =
        (∑ x ∈ init.toFinset, ρ' x * a x) + ρ last * ∑ x ∈ init.toFinset, a x := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by dsimp only [ρ']; ring
    have hdecomp_b :
        ∑ x ∈ init.toFinset, ρ x * b x =
        (∑ x ∈ init.toFinset, ρ' x * b x) + ρ last * ∑ x ∈ init.toFinset, b x := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by dsimp only [ρ']; ring
    rw [hdecomp_a, hdecomp_b]
    have hmul_full := mul_le_mul_of_nonneg_left hfull hρ_last_nn
    linarith

/-- Sort any finite set `S : Finset α` into a duplicate-free list in nonincreasing order of
`key : α → ℝ`. -/
lemma exists_antitone_list {α : Type*} [DecidableEq α] (key : α → ℝ) (S : Finset α) :
    ∃ L : List α, L.Nodup ∧ L.toFinset = S ∧ L.Pairwise (fun x y => key y ≤ key x) := by
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hne : S.Nonempty
    · obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image S key hne
      obtain ⟨L', hnd', hfs', hpw'⟩ := ih (S.erase m) (Finset.erase_ssubset hm)
      refine ⟨m :: L', ?_, ?_, ?_⟩
      · rw [List.nodup_cons]
        refine ⟨fun hm' => ?_, hnd'⟩
        have : m ∈ S.erase m := by rw [← hfs']; exact List.mem_toFinset.mpr hm'
        exact (Finset.mem_erase.mp this).1 rfl
      · simp [hfs', Finset.insert_erase hm]
      · rw [List.pairwise_cons]
        refine ⟨fun y hy => ?_, hpw'⟩
        have hyS : y ∈ S := Finset.mem_of_mem_erase (hfs' ▸ List.mem_toFinset.mpr hy)
        exact hmax y hyS
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨[], List.nodup_nil, by simp, List.Pairwise.nil⟩

/-- Zero-mean items fit with probability `1` and leave the remaining capacity untouched:
if every item in `Z` has `truncMean i = 0`, then on every realization `ω` with `omegaProb ω > 0`,
every item in `Z` has `size i (ω i) = 0`. -/
lemma StochKnapsack.zero_truncMean_size_eq_zero {n m : ℕ} (inst : StochKnapsack n m)
    {i : Fin n} (hmu : inst.truncMean i = 0) {ω : Fin n → Fin m} (hpos : 0 < inst.omegaProb ω) :
    inst.size i (ω i) = 0 := by
  have hpi_pos : 0 < inst.prob i (ω i) := by
    by_contra hle
    push Not at hle
    have h0 : inst.prob i (ω i) = 0 := le_antisymm hle (inst.prob_nonneg i (ω i))
    have hprod0 : inst.omegaProb ω = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) h0
    linarith
  have hterm0 : inst.prob i (ω i) * min (inst.size i (ω i)) inst.B = 0 := by
    have hle := Finset.single_le_sum
      (f := fun s => inst.prob i s * min (inst.size i s) inst.B)
      (fun s _ => mul_nonneg (inst.prob_nonneg i s) (le_min (inst.size_nonneg i s) inst.hB.le))
      (Finset.mem_univ (ω i))
    have hnn := mul_nonneg (inst.prob_nonneg i (ω i)) (le_min (inst.size_nonneg i (ω i)) inst.hB.le)
    unfold StochKnapsack.truncMean at hmu
    linarith
  have hmin0 : min (inst.size i (ω i)) inst.B = 0 :=
    (mul_eq_zero.mp hterm0).resolve_left hpi_pos.ne'
  by_cases hleB : inst.size i (ω i) ≤ inst.B
  · rwa [min_eq_left hleB] at hmin0
  · push Not at hleB
    rw [min_eq_right hleB.le] at hmin0
    linarith [inst.hB]

/-- Prepending zero-size items to any list `L` adds their full rewards with zero capacity loss. -/
lemma StochKnapsack.reward_append_zero_sizes {n m : ℕ} (inst : StochKnapsack n m) :
    ∀ (Z L : List (Fin n)) (rem : ℝ) (ω : Fin n → Fin m),
      Z.Nodup → 0 ≤ rem → (∀ i ∈ Z, inst.size i (ω i) = 0) →
      inst.reward (AdaptTree.ofList (Z ++ L)) rem ω =
        (∑ i ∈ Z.toFinset, inst.val i) + inst.reward (AdaptTree.ofList L) rem ω
  | [], L, rem, ω, _, _, _ => by simp
  | a :: Z', L, rem, ω, hnd, hrem, hzero => by
    rw [List.nodup_cons] at hnd
    have ha0 : inst.size a (ω a) = 0 := hzero a (List.mem_cons_self ..)
    simp only [List.cons_append, AdaptTree.ofList, StochKnapsack.reward, ha0, hrem, ↓reduceIte,
      sub_zero]
    rw [inst.reward_append_zero_sizes Z' L rem ω hnd.2 hrem
      (fun i hi => hzero i (List.mem_cons_of_mem _ hi))]
    have ha_not : a ∉ Z'.toFinset := by simpa [List.mem_toFinset] using hnd.1
    rw [List.toFinset_cons, Finset.sum_insert ha_not]
    ring

/-- **Dean–Goemans–Vondrák '08 Main Theorem (`dgv08_stochastic_knapsack_adaptivity_gap_le_four`):**
For every finite discrete stochastic knapsack instance `inst` and every valid adaptive policy `T`,
there exists a duplicate-free non-adaptive policy `L : List (Fin n)` (specifically either the
greedy `w_i / μ_i` ordering or a single best item) satisfying
`inst.expectReward T ≤ 4 * inst.expectReward (AdaptTree.ofList L)`. -/
theorem StochKnapsack.dgv08_stochastic_knapsack_adaptivity_gap_le_four {n m : ℕ}
    (inst : StochKnapsack n m) {T : AdaptTree n m} (hnd : T.NoDup ∅) :
    ∃ L : List (Fin n), L.Nodup ∧
      inst.expectReward T ≤ 4 * inst.expectReward (AdaptTree.ofList L) := by
  let Z : Finset (Fin n) := Finset.univ.filter fun i => inst.truncMean i = 0
  let P : Finset (Fin n) := Finset.univ.filter fun i => inst.truncMean i ≠ 0
  let ρ : Fin n → ℝ := fun i => inst.effVal i / (inst.truncMean i / inst.B)
  obtain ⟨LP, hndP, hfsP, hpwP⟩ := exists_antitone_list ρ P
  let LZ : List (Fin n) := Z.toList
  have hndZ : LZ.Nodup := Finset.nodup_toList Z
  have hfsZ : LZ.toFinset = Z := by ext x; simp [LZ]
  have hdisj : ∀ x ∈ LZ, ∀ y ∈ LP, x ≠ y := by
    intro x hx y hy hxy
    subst hxy
    have hxZ : x ∈ Z := by rw [← hfsZ]; exact List.mem_toFinset.mpr hx
    have hxP : x ∈ P := by rw [← hfsP]; exact List.mem_toFinset.mpr hy
    exact (Finset.mem_filter.mp hxP).2 (Finset.mem_filter.mp hxZ).2
  have hndGL : (LZ ++ LP).Nodup := List.nodup_append.mpr ⟨hndZ, hndP, hdisj⟩
  -- Step 1 + Step 2 + Abel summation on positive-mean items `P`:
  have habel :
      ∑ i ∈ P, inst.effVal i * inst.attemptProb T i ≤
      2 * ∑ i ∈ P, inst.effVal i * inst.attemptProb (AdaptTree.ofList LP) i := by
    have hρ_nn : ∀ i ∈ LP, 0 ≤ ρ i := fun i hi => by
      have hiP : i ∈ P := by rw [← hfsP]; exact List.mem_toFinset.mpr hi
      have hpos : 0 < inst.truncMean i :=
        lt_of_le_of_ne (inst.truncMean_bounds i).1 (Ne.symm (Finset.mem_filter.mp hiP).2)
      exact div_nonneg (inst.effVal_bounds i).1 (div_nonneg hpos.le inst.hB.le)
    have hpref : ∀ A B' : List (Fin n), A ++ B' = LP →
        ∑ i ∈ A.toFinset, (inst.truncMean i / inst.B) * inst.attemptProb T i ≤
        2 * ∑ i ∈ A.toFinset, (inst.truncMean i / inst.B) *
          inst.attemptProb (AdaptTree.ofList LP) i := by
      intro A B' hAB
      have hndAB : (A ++ B').Nodup := hAB.symm ▸ hndP
      have h1 := inst.adaptTree_prefix_trunc_le_two_hFunc hnd A.toFinset
      have h2 := inst.ofList_prefix_trunc_ge_hFunc A B' hndAB
      rw [hAB] at h2
      linarith
    have hab := abel_sum_list_le ρ
      (fun i => (inst.truncMean i / inst.B) * inst.attemptProb T i)
      (fun i => (inst.truncMean i / inst.B) * inst.attemptProb (AdaptTree.ofList LP) i)
      2 LP hndP hpwP hρ_nn hpref
    rw [hfsP] at hab
    have hsimp : ∀ (q : Fin n → ℝ),
        ∑ i ∈ P, ρ i * ((inst.truncMean i / inst.B) * q i) =
        ∑ i ∈ P, inst.effVal i * q i := by
      intro q
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : inst.truncMean i ≠ 0 := (Finset.mem_filter.mp hi).2
      have hdiv_ne : inst.truncMean i / inst.B ≠ 0 := div_ne_zero hne inst.hB.ne'
      dsimp only [ρ]
      rw [← mul_assoc, div_mul_cancel₀ _ hdiv_ne]
    rw [hsimp (inst.attemptProb T), hsimp (inst.attemptProb (AdaptTree.ofList LP))] at hab
    exact hab
  -- Step 3: Bound `∑_{i ∈ P} effVal i * attemptProb (ofList LP) i` by `expectReward (ofList LP) + maxEffVal`.
  have hndLP : (AdaptTree.ofList (m := m) LP).NoDup ∅ :=
    AdaptTree.ofList_noDup LP ∅ hndP (fun _ _ => Finset.notMem_empty _)
  have hP_le_LP :
      ∑ i ∈ P, inst.effVal i * inst.attemptProb (AdaptTree.ofList LP) i ≤
      inst.expectReward (AdaptTree.ofList LP) + inst.maxEffVal := by
    calc ∑ i ∈ P, inst.effVal i * inst.attemptProb (AdaptTree.ofList LP) i
        ≤ ∑ i : Fin n, inst.effVal i * inst.attemptProb (AdaptTree.ofList LP) i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ P) fun i _ _ =>
            mul_nonneg (inst.effVal_bounds i).1 (inst.attemptProb_bounds _ i).1
      _ ≤ inst.expectReward (AdaptTree.ofList LP) + inst.maxEffVal :=
          inst.sum_effVal_attemptProb_le_expectReward_add_maxEffVal hndLP
  -- Step 4: Exact reward of `LZ ++ LP` equals `(∑_{i ∈ Z} val i) + expectReward (ofList LP)`.
  have hGL_eq :
      inst.expectReward (AdaptTree.ofList (LZ ++ LP)) =
      (∑ i ∈ Z, inst.val i) + inst.expectReward (AdaptTree.ofList LP) := by
    have hpt :
        inst.expect (fun ω => inst.reward (AdaptTree.ofList (LZ ++ LP)) inst.B ω) =
        inst.expect (fun ω => (∑ i ∈ Z, inst.val i) +
          inst.reward (AdaptTree.ofList LP) inst.B ω) := by
      unfold StochKnapsack.expect
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases hpos : 0 < inst.omegaProb ω
      · have hzero : ∀ i ∈ LZ, inst.size i (ω i) = 0 := by
          intro i hi
          have hiZ : i ∈ Z := by rw [← hfsZ]; exact List.mem_toFinset.mpr hi
          exact inst.zero_truncMean_size_eq_zero (Finset.mem_filter.mp hiZ).2 hpos
        dsimp only
        rw [inst.reward_append_zero_sizes LZ LP inst.B ω hndZ inst.hB.le hzero, hfsZ]
      · push Not at hpos
        have h0 : inst.omegaProb ω = 0 := le_antisymm hpos (inst.omegaProb_nonneg ω)
        simp [h0]
    unfold StochKnapsack.expectReward
    rw [hpt, inst.expect_add, inst.expect_const]
  -- Step 5: Split `expectReward T ≤ ∑_{i ∈ Z} val i + ∑_{i ∈ P} effVal i * attemptProb T i`.
  have hT_bound :
      inst.expectReward T ≤
      2 * inst.expectReward (AdaptTree.ofList (LZ ++ LP)) + 2 * inst.maxEffVal := by
    have hsplit :
        ∑ i : Fin n, inst.effVal i * inst.attemptProb T i =
        (∑ i ∈ Z, inst.effVal i * inst.attemptProb T i) +
        (∑ i ∈ P, inst.effVal i * inst.attemptProb T i) := by
      have hunion : Z ∪ P = Finset.univ := by
        ext i; simp [Z, P, em]
      have hdisjZP : Disjoint Z P := by
        rw [Finset.disjoint_left]
        intro i hiZ hiP
        exact (Finset.mem_filter.mp hiP).2 (Finset.mem_filter.mp hiZ).2
      rw [← Finset.sum_union hdisjZP, hunion]
    have hZ_le : ∑ i ∈ Z, inst.effVal i * inst.attemptProb T i ≤ ∑ i ∈ Z, inst.val i := by
      refine Finset.sum_le_sum fun i _ => ?_
      have he := inst.effVal_bounds i
      have ha := inst.attemptProb_bounds T i
      calc inst.effVal i * inst.attemptProb T i
          ≤ inst.val i * 1 := mul_le_mul he.2 ha.2 ha.1 (inst.val_nonneg i)
        _ = inst.val i := mul_one _
    have hZ_nn : 0 ≤ ∑ i ∈ Z, inst.val i :=
      Finset.sum_nonneg fun i _ => inst.val_nonneg i
    have hT0 := inst.expectReward_le_sum_effVal_attemptProb hnd
    linarith
  -- Step 6: Choose the better of `LZ ++ LP` and the single best item `i*`.
  by_cases hcmp : inst.maxEffVal ≤ inst.expectReward (AdaptTree.ofList (LZ ++ LP))
  · exact ⟨LZ ++ LP, hndGL, by linarith⟩
  · push Not at hcmp
    by_cases hne : (Finset.univ : Finset (Fin n)).Nonempty
    · obtain ⟨iStar, _, hiStar⟩ := Finset.exists_max_image Finset.univ inst.effVal hne
      have hmax_eq : inst.maxEffVal = inst.effVal iStar := by
        unfold StochKnapsack.maxEffVal
        simp only [hne, ↓reduceDIte]
        exact le_antisymm
          (Finset.sup'_le hne inst.effVal fun j hj => hiStar j hj)
          (Finset.le_sup' inst.effVal (Finset.mem_univ iStar))
      refine ⟨[iStar], List.nodup_singleton iStar, ?_⟩
      rw [inst.expectReward_singleton iStar]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hmax0 : inst.maxEffVal = 0 := by
        unfold StochKnapsack.maxEffVal
        simp only [show ¬ (Finset.univ : Finset (Fin n)).Nonempty by simp [hne], ↓reduceDIte]
      have hrew0 : 0 ≤ inst.expectReward (AdaptTree.ofList (LZ ++ LP)) := by
        have hLP_nn : 0 ≤ inst.expectReward (AdaptTree.ofList LP) := by
          unfold StochKnapsack.expectReward StochKnapsack.expect
          refine Finset.sum_nonneg fun ω _ => mul_nonneg (inst.omegaProb_nonneg ω) ?_
          dsimp only
          rw [inst.reward_eq_sum_fitted hndLP inst.B ω]
          exact Finset.sum_nonneg fun i _ => inst.val_nonneg i
        have hZ_nn : 0 ≤ ∑ i ∈ Z, inst.val i :=
          Finset.sum_nonneg fun i _ => inst.val_nonneg i
        linarith
      linarith

end AdaptivityGapFour

/-! ## Section 4: Strict Adaptive-Over-Non-Adaptive Separation Witness (`71/64 > 1`) -/

section Witness71Over64

/-- Concrete 3-item, 2-outcome-per-item stochastic knapsack instance (`B = 1`,
`v = (25, 28, 14)`, `S_0 ~ Unif{1/4, 3/4}`, `S_1 ~ Unif{3/4, 2}`, `S_2 ~ Unif{1/4, 2}`)
exhibiting exact adaptivity gap `71 / 64 > 1`. -/
def witness7164Inst : StochKnapsack 3 2 where
  B := 1
  hB := by norm_num
  val := fun i => if i = 0 then 25 else if i = 1 then 28 else 14
  val_nonneg := fun i => by fin_cases i <;> norm_num
  prob := fun _ _ => (1 : ℝ) / 2
  prob_nonneg := fun _ _ => by norm_num
  prob_sum := fun _ => by simp
  size := fun i s =>
    if i = 0 then (if s = 0 then (1 : ℝ) / 4 else (3 : ℝ) / 4)
    else if i = 1 then (if s = 0 then (3 : ℝ) / 4 else 2)
    else (if s = 0 then (1 : ℝ) / 4 else 2)
  size_nonneg := fun i s => by fin_cases i <;> fin_cases s <;> norm_num

/-- Adaptive policy for `witness7164Inst`: try item `0`; if `S_0 = 1/4` (`s = 0`), try item `1`;
if `S_0 = 3/4` (`s = 1`), try item `2`. -/
def witness7164AdaptTree : AdaptTree 3 2 :=
  .pick 0 fun s =>
    if s = 0 then AdaptTree.ofList [1] else AdaptTree.ofList [2]

/-- `witness7164AdaptTree` is a valid duplicate-free adaptive policy. -/
lemma witness7164AdaptTree_noDup : witness7164AdaptTree.NoDup ∅ := by
  refine ⟨Finset.notMem_empty 0, fun s => ?_⟩
  fin_cases s
  · refine ⟨by decide, fun _ => trivial⟩
  · refine ⟨by decide, fun _ => trivial⟩

/-- Helper evaluating `witness7164Inst.expect X` over all `2^3 = 8` realizations `(s0, s1, s2)`. -/
lemma witness7164Inst_expect_eq (X : (Fin 3 → Fin 2) → ℝ) :
    witness7164Inst.expect X =
      ((1 : ℝ) / 8) * ∑ s0 : Fin 2, ∑ s1 : Fin 2, ∑ s2 : Fin 2,
        X (fun i => if i = 0 then s0 else if i = 1 then s1 else s2) := by
  let e : (Fin 3 → Fin 2) ≃ Fin 2 × Fin 2 × Fin 2 :=
    { toFun := fun ω => (ω 0, ω 1, ω 2)
      invFun := fun p i => if i = 0 then p.1 else if i = 1 then p.2.1 else p.2.2
      left_inv := fun ω => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨s0, s1, s2⟩ => rfl }
  unfold StochKnapsack.expect
  have h1 :
      ∑ ω : Fin 3 → Fin 2, witness7164Inst.omegaProb ω * X ω =
      ∑ p : Fin 2 × Fin 2 × Fin 2,
        witness7164Inst.omegaProb (e.symm p) * X (e.symm p) :=
    Fintype.sum_equiv e _ _ fun ω => by rw [e.symm_apply_apply]
  rw [h1, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s0 _ => ?_
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s1 _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s2 _ => ?_
  have hprob : witness7164Inst.omegaProb (e.symm (s0, s1, s2)) = (1 : ℝ) / 8 := by
    unfold StochKnapsack.omegaProb witness7164Inst
    simp
    norm_num
  rw [hprob]
  rfl

/-- Exact adaptive reward of `witness7164AdaptTree` is `71 / 2`. -/
lemma witness7164Inst_adapt_val :
    witness7164Inst.expectReward witness7164AdaptTree = 71 / 2 := by
  unfold StochKnapsack.expectReward
  rw [witness7164Inst_expect_eq]
  simp [Fin.sum_univ_two, witness7164AdaptTree, AdaptTree.ofList, StochKnapsack.reward,
    witness7164Inst]
  norm_num

/-- Exact non-adaptive reward of `[0, 1, 2]` is `32`. -/
lemma witness7164Inst_nonadap_012 :
    witness7164Inst.expectReward (AdaptTree.ofList [0, 1, 2]) = 32 := by
  unfold StochKnapsack.expectReward
  rw [witness7164Inst_expect_eq]
  simp [Fin.sum_univ_two, AdaptTree.ofList, StochKnapsack.reward, witness7164Inst]
  norm_num

/-- Helper: appending more items to a non-adaptive list never decreases reward on `rem ≥ 0`. -/
lemma StochKnapsack.reward_ofList_prefix_le {n m : ℕ} (inst : StochKnapsack n m) :
    ∀ (L₁ L₂ : List (Fin n)) (rem : ℝ) (ω : Fin n → Fin m),
      inst.reward (AdaptTree.ofList L₁) rem ω ≤
        inst.reward (AdaptTree.ofList (L₁ ++ L₂)) rem ω
  | [], L₂, rem, ω => by
    simp only [AdaptTree.ofList, StochKnapsack.reward, List.nil_append]
    have hnn : ∀ (L : List (Fin n)) (r : ℝ), 0 ≤ inst.reward (AdaptTree.ofList L) r ω := by
      intro L
      induction L with
      | nil => intro r; simp [AdaptTree.ofList, StochKnapsack.reward]
      | cons a rest ih =>
        intro r
        simp only [AdaptTree.ofList, StochKnapsack.reward]
        split_ifs
        · exact add_nonneg (inst.val_nonneg a) (ih _)
        · exact le_rfl
    exact hnn L₂ rem
  | a :: L₁', L₂, rem, ω => by
    simp only [List.cons_append, AdaptTree.ofList, StochKnapsack.reward]
    split_ifs
    · linarith [inst.reward_ofList_prefix_le L₁' L₂ (rem - inst.size a (ω a)) ω]
    · exact le_rfl

/-- Every duplicate-free non-adaptive list on `witness7164Inst` has expected reward `≤ 32`. -/
lemma witness7164Inst_all_nonadap_le_32 (L : List (Fin 3)) (hnd : L.Nodup) :
    witness7164Inst.expectReward (AdaptTree.ofList L) ≤ 32 := by
  -- Extend `L` to a full permutation of `Fin 3` by appending missing elements; reward only increases!
  let miss : List (Fin 3) := (List.finRange 3).filter (fun i => i ∉ L)
  let Lfull : List (Fin 3) := L ++ miss
  have hle_full :
      witness7164Inst.expectReward (AdaptTree.ofList L) ≤
      witness7164Inst.expectReward (AdaptTree.ofList Lfull) :=
    witness7164Inst.expect_mono fun ω =>
      witness7164Inst.reward_ofList_prefix_le L miss witness7164Inst.B ω
  have hnd_full : Lfull.Nodup := by
    refine List.nodup_append.mpr ⟨hnd, (List.nodup_finRange 3).filter _, ?_⟩
    intro x hx y hy hxy
    subst hxy
    exact (of_decide_eq_true (List.mem_filter.mp hy).2) hx
  have hlen_full : Lfull.length = 3 := by
    have hfs : Lfull.toFinset = Finset.univ := by
      ext i
      simp only [Finset.mem_univ, iff_true, List.mem_toFinset, Lfull, List.mem_append]
      by_cases hi : i ∈ L
      · exact Or.inl hi
      · right
        exact List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hi⟩
    have hc := List.toFinset_card_of_nodup hnd_full
    rw [hfs, Finset.card_univ, Fintype.card_fin] at hc
    exact hc.symm
  have hfull_le : witness7164Inst.expectReward (AdaptTree.ofList Lfull) ≤ 32 := by
    match hL : Lfull with
    | [a, b, c] =>
      have hab : a ≠ b := by
        rw [List.nodup_cons] at hnd_full
        exact fun h => hnd_full.1 (h ▸ List.mem_cons_self ..)
      have hac : a ≠ c := by
        rw [List.nodup_cons] at hnd_full
        exact fun h => hnd_full.1 (List.mem_cons_of_mem _ (h ▸ List.mem_cons_self ..))
      have hbc : b ≠ c := by
        rw [List.nodup_cons, List.nodup_cons] at hnd_full
        exact fun h => hnd_full.2.1 (h ▸ List.mem_cons_self ..)
      fin_cases a <;> fin_cases b <;> fin_cases c <;>
        first
        | exact absurd rfl hab
        | exact absurd rfl hac
        | exact absurd rfl hbc
        | (unfold StochKnapsack.expectReward
           rw [witness7164Inst_expect_eq]
           simp [Fin.sum_univ_two, AdaptTree.ofList, StochKnapsack.reward, witness7164Inst]
           norm_num)
    | [] => simp at hlen_full
    | [_] => simp at hlen_full
    | [_, _] => simp at hlen_full
    | _ :: _ :: _ :: _ :: _ => simp at hlen_full
  exact hle_full.trans hfull_le

/-- **Certified Strict Adaptivity-Gap Witness (`dgv08_71_64_adaptivity_gap_witness`):**
On `witness7164Inst`:
1. `witness7164AdaptTree` is valid (`NoDup ∅`) and achieves expected reward `71 / 2`;
2. Every duplicate-free non-adaptive list achieves expected reward `≤ 32`, attained by `[0, 1, 2]`;
3. The exact adaptivity ratio equals `(71 / 2) / 32 = 71 / 64`, strictly exceeding `1` and
   satisfying the universal DGV '08 upper bound `≤ 4`. -/
theorem dgv08_71_64_adaptivity_gap_witness :
    witness7164AdaptTree.NoDup ∅ ∧
    witness7164Inst.expectReward witness7164AdaptTree = 71 / 2 ∧
    witness7164Inst.expectReward (AdaptTree.ofList [0, 1, 2]) = 32 ∧
    (∀ L : List (Fin 3), L.Nodup → witness7164Inst.expectReward (AdaptTree.ofList L) ≤ 32) ∧
    witness7164Inst.expectReward witness7164AdaptTree /
      witness7164Inst.expectReward (AdaptTree.ofList [0, 1, 2]) = 71 / 64 ∧
    (1 : ℝ) < 71 / 64 ∧ (71 : ℝ) / 64 ≤ 4 := by
  refine ⟨witness7164AdaptTree_noDup, witness7164Inst_adapt_val, witness7164Inst_nonadap_012,
    witness7164Inst_all_nonadap_le_32, ?_, by norm_num, by norm_num⟩
  rw [witness7164Inst_adapt_val, witness7164Inst_nonadap_012]
  norm_num

end Witness71Over64

end

end PNP.DeanGoemansVondrakStochasticKnapsackCore
