/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import PNP.KornerHypergraphEntropyCore
import PNP.NewmanWigdersonFormulaCoverCore
import PNP.MonotoneKWAndRazborovBarrier
import PNP.KRWBlockCompositionCore
import PNP.SemiMonotoneKRWComposition
import PNP.UniversalRelationKRWLowerBound
import PNP.KRWMonotoneVsNonMonotoneBarrier

/-!
# Newman-Wigderson Formula Size Lower Bounds, Tight `Th^n_2` Constructions, & Razborov `4n` Barrier

Develops the main formula-size lower bounds, matching divide-and-conquer constructions, and
submodular barrier separations of Newman-Wigderson (*SIAM J. Discrete Math.* 8(4):536-542, 1995):

1. **Exact `Θ(n log n)` Monotone Formula Complexity of `Th^n_2` (`Section 1`):**
   - Lower bound `n * log₂ n ≤ minMonoLeafSize (thFn n 2)` (`minMonoLeafSize_th2_lb`) from
     Hansel's lemma via `PNP.NewmanWigdersonFormulaCoverCore`.
   - Constructive divide-and-conquer monotone formula `th2DivConqMonoFormula n` of leaf size
     `≤ n * Nat.clog 2 n` (`minMonoLeafSize_th2_ub`) and depth
     `≤ 2 * Nat.clog 2 n`, establishing the two-sided sandwich `minMonoLeafSize_th2_tight` and
     exact equality `minMonoLeafSize (thFn (2 ^ m) 2) = m * 2 ^ m` on all powers of 2 (`m ≥ 1`).

2. **`Th^n_k`, `Exact_k`, Non-Monotone De Morgan Bounds, & KW Protocol Bridges (`Section 2`):**
   - Uniform `Ω(n log n)` monotone lower bound across all non-trivial thresholds `2 ≤ k ≤ n - 1`
     combining `(k - 2)`-restriction with monotone duality (`minMonoLeafSize_thFn_uniform_lb`).
   - Unconditional De Morgan lower bounds `k * (n - k + 1) ≤ minDeMorganLeafSize (thFn n k)` and
     `minDeMorganLeafSize (exactFn n k)` (`minDeMorganLeafSize_thFn_khrapchenko`,
     `minDeMorganLeafSize_exactFn_khrapchenko`), yielding `Ω(n²)` for majority and `Ω(n log n)`
     for balanced logarithmic thresholds, plus bounded-negation and cover-witness bridges and
     Karchmer-Wigderson protocol leaf-count / depth corollaries. (Honest scope note: fixing
     `k = 2` unconditionally for unrestricted `DeMorganFormula` over `{∧, ∨, ¬}` remains open
     beyond Hodes-Specker / Pudlak `Ω(n log log n)` and is not claimed here.)

3. **Razborov's `4n` Submodular Barrier & Explicit Hypergraph-Entropy Separation (`Section 3`):**
   - Defines `IsSubmodularMeasure` for submodular Boolean-function complexity measures (`μ ≥ 0`,
     `μ(f ∨ g) + μ(f ∧ g) ≤ μ(f) + μ(g)`, `μ(x_i), μ(¬x_i) ≤ 1`, `μ(0) = μ(1) = 0`) and proves
     Razborov's upper barrier **`razborov_submodular_barrier_4n`**: `μ f ≤ 4 * n` for every
     `f : Assignment n → Bool` (and `μ f ≤ 4 * n + 4` for `1 ≤ n` even without `const_zero`).
   - Proves explicit counterexamples showing why `minMonoLeafSize`, `minDeMorganLeafSize`, and
     the Khrapchenko edge-ratio measure `khrapchenkoMeasure` violate submodularity at `n = 2`
     (`formulaSize_not_submodular`, `khrapchenkoMeasure_not_submodular`) and surpass `4n`
     unconditionally (`complexity_measures_break_4n_barrier`).
-/

namespace PNP

namespace NewmanWigdersonFormulaSizeLB

open Finset
open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.MonotoneKWAndRazborovBarrier (MonoFormula parityFn)
open PNP.KRWBlockCompositionCore
  (DeMorganFormula minDeMorganLeafSize minDeMorganLeafSize_achievable
   minDeMorganLeafSize_le_leafSize minDeMorganDepth CommProtocol SolvesKW
   kw_min_leafCount_eq_deMorganLeafSize)
open PNP.KRWMonotoneVsNonMonotoneBarrier (kwMonoRel)
open PNP.SemiMonotoneKRWComposition
  (monoLeafSize minMonoLeafSize minMonoLeafSize_achievable
   minMonoLeafSize_le_leafSize minMonoDepth minMonoDepth_le_depth
   kw_min_leafCount_eq_monoLeafSize)
open PNP.UniversalRelationKRWLowerBound
  (khrapchenkoEdges khrapchenko_leafSize_lb parity_leafSize_lb)
open PNP.NewmanWigdersonFormulaCover

section Th2MonotoneTightness

/-- Monotone leaf-size lower bound for `Th^n_2`: `n * log₂ n ≤ minMonoLeafSize (thFn n 2)`. -/
theorem minMonoLeafSize_th2_lb (n : ℕ) :
    (n : ℝ) * Real.logb 2 n ≤ (minMonoLeafSize (thFn n 2) : ℝ) := by
  obtain ⟨φ, hleaf, hφ⟩ := minMonoLeafSize_achievable (thFn_isMonotone n 2)
  rw [← hleaf]
  exact hansel_monoFormula_th2_lb φ hφ

/-- Hamming weight of assignment `x` restricted to coordinate interval `[a, a + len)`. -/
def rangeWeight {n : ℕ} (x : Assignment n) (a len : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin n => a ≤ i.1 ∧ i.1 < a + len ∧ x i = true).card

/-- `rangeWeight x 0 n = hammingWeight x`. -/
@[simp] theorem rangeWeight_full {n : ℕ} (x : Assignment n) :
    rangeWeight x 0 n = hammingWeight x := by
  unfold rangeWeight hammingWeight
  congr 1
  ext i
  simp

/-- Splitting `rangeWeight` across adjacent intervals `[a, a + m)` and `[a + m, a + m + k)`. -/
theorem rangeWeight_add {n : ℕ} (x : Assignment n) (a m k : ℕ) :
    rangeWeight x a (m + k) = rangeWeight x a m + rangeWeight x (a + m) k := by
  unfold rangeWeight
  let S₁ := Finset.univ.filter fun i : Fin n => a ≤ i.1 ∧ i.1 < a + m ∧ x i = true
  let S₂ := Finset.univ.filter fun i : Fin n => a + m ≤ i.1 ∧ i.1 < a + m + k ∧ x i = true
  have hunion : (Finset.univ.filter fun i : Fin n => a ≤ i.1 ∧ i.1 < a + (m + k) ∧ x i = true) =
      S₁ ∪ S₂ := by
    ext i
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hxi : x i = true
    · simp only [hxi, and_true]; omega
    · simp [hxi]
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    omega
  change (Finset.univ.filter _).card = S₁.card + S₂.card
  rw [hunion, Finset.card_union_of_disjoint hdisj]

private def rangeVarMono (n a : ℕ) : MonoFormula n :=
  if ha : a < n then .var ⟨a, ha⟩ else .const false

private theorem eval_rangeVarMono {n a : ℕ} (x : Assignment n) :
    (rangeVarMono n a).eval x = decide (1 ≤ rangeWeight x a 1) := by
  by_cases ha : a < n
  · have hev : (rangeVarMono n a).eval x = x ⟨a, ha⟩ := by
      simp [rangeVarMono, MonoFormula.eval, ha]
    have hflt : (Finset.univ.filter fun i : Fin n => a ≤ i.1 ∧ i.1 < a + 1 ∧ x i = true) =
        if x ⟨a, ha⟩ = true then {⟨a, ha⟩} else ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hx : x ⟨a, ha⟩ = true
      · simp only [hx, ↓reduceIte, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, h2, _⟩
          have hval : i.1 = a := by omega
          exact Fin.ext hval
        · rintro rfl; exact ⟨le_rfl, Nat.lt_succ_self _, hx⟩
      · have hxf : x ⟨a, ha⟩ = false := Bool.eq_false_iff.mpr hx
        simp only [hxf, Bool.false_eq_true, ↓reduceIte, Finset.notMem_empty, iff_false]
        rintro ⟨h1, h2, hxi⟩
        have hval : i.1 = a := by omega
        have hEq : i = ⟨a, ha⟩ := Fin.ext hval
        exact hx (hEq ▸ hxi)
    have hwt : rangeWeight x a 1 = if x ⟨a, ha⟩ = true then 1 else 0 := by
      unfold rangeWeight
      rw [hflt]
      cases x ⟨a, ha⟩ <;> simp
    rw [hev, hwt]
    cases x ⟨a, ha⟩ <;> simp
  · have hev : (rangeVarMono n a).eval x = false := by
      simp [rangeVarMono, MonoFormula.eval, ha]
    have hflt : (Finset.univ.filter fun i : Fin n => a ≤ i.1 ∧ i.1 < a + 1 ∧ x i = true) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      omega
    have hwt : rangeWeight x a 1 = 0 := by
      unfold rangeWeight
      rw [hflt]
      simp
    rw [hev, hwt]
    simp

/-- Divide-and-conquer monotone OR-tree `Th_1` on interval `[a, a + len)`. -/
def rangeTh1Mono (n a len : ℕ) : MonoFormula n :=
  if _ : len = 0 then .const false
  else if _ : len = 1 then rangeVarMono n a
  else
    let m := len / 2
    .or (rangeTh1Mono n a m) (rangeTh1Mono n (a + m) (len - m))
termination_by len
decreasing_by all_goals omega

/-- Leaf size of `rangeTh1Mono`: `1` when `len = 0`, and exact `len` for `1 ≤ len`. -/
theorem monoLeafSize_rangeTh1Mono (n a len : ℕ) :
    monoLeafSize (rangeTh1Mono n a len) = max 1 len := by
  induction len using Nat.strong_induction_on generalizing a with
  | h len ih =>
      rw [rangeTh1Mono]
      by_cases h0 : len = 0
      · subst h0; simp [monoLeafSize]
      · by_cases h1 : len = 1
        · subst h1
          simp only [Nat.one_ne_zero, ↓reduceDIte, rangeVarMono]
          split_ifs <;> simp [monoLeafSize]
        · have h2 : 2 ≤ len := by omega
          set m := len / 2
          have hm1 : 1 ≤ m := by omega
          have hrm1 : 1 ≤ len - m := by omega
          have ihm := ih m (by omega) a
          have ihr := ih (len - m) (by omega) (a + m)
          simp only [h0, h1, ↓reduceDIte, monoLeafSize]
          rw [ihm, ihr]
          have hmax_m : max 1 m = m := Nat.max_eq_right hm1
          have hmax_r : max 1 (len - m) = len - m := Nat.max_eq_right hrm1
          have hmax_len : max 1 len = len := Nat.max_eq_right (by omega)
          rw [hmax_m, hmax_r, hmax_len]
          omega

/-- Depth bound for `rangeTh1Mono`: `(rangeTh1Mono n a len).depth ≤ Nat.clog 2 len`. -/
theorem depth_rangeTh1Mono_le (n a len : ℕ) :
    (rangeTh1Mono n a len).depth ≤ Nat.clog 2 len := by
  induction len using Nat.strong_induction_on generalizing a with
  | h len ih =>
      rw [rangeTh1Mono]
      by_cases h0 : len = 0
      · subst h0; simp [MonoFormula.depth]
      · by_cases h1 : len = 1
        · subst h1
          simp only [Nat.one_ne_zero, ↓reduceDIte, rangeVarMono]
          split_ifs <;> simp [MonoFormula.depth]
        · have h2 : 2 ≤ len := by omega
          set m := len / 2
          have ihm := ih m (by omega) a
          have ihr := ih (len - m) (by omega) (a + m)
          have hclog_step : Nat.clog 2 len = Nat.clog 2 ((len + 1) / 2) + 1 :=
            Nat.clog_of_two_le Nat.one_lt_two h2
          have hm_le : m ≤ (len + 1) / 2 := by omega
          have hr_eq : len - m = (len + 1) / 2 := by omega
          have hcm : Nat.clog 2 m ≤ Nat.clog 2 ((len + 1) / 2) := Nat.clog_mono_right 2 hm_le
          have hcr : Nat.clog 2 (len - m) = Nat.clog 2 ((len + 1) / 2) := by rw [hr_eq]
          simp only [h0, h1, ↓reduceDIte, MonoFormula.depth]
          omega

/-- Exact semantics of `rangeTh1Mono`: `true` iff `1 ≤ rangeWeight x a len`. -/
theorem eval_rangeTh1Mono {n : ℕ} (x : Assignment n) (a len : ℕ) :
    (rangeTh1Mono n a len).eval x = decide (1 ≤ rangeWeight x a len) := by
  induction len using Nat.strong_induction_on generalizing a with
  | h len ih =>
      rw [rangeTh1Mono]
      by_cases h0 : len = 0
      · subst h0
        have hwt : rangeWeight x a 0 = 0 := by
          unfold rangeWeight
          rw [Finset.filter_eq_empty_iff.mpr (fun i _ => by omega)]
          simp
        simp [MonoFormula.eval, hwt]
      · by_cases h1 : len = 1
        · subst h1
          simp only [Nat.one_ne_zero, ↓reduceDIte]
          exact eval_rangeVarMono x
        · set m := len / 2
          have ihm := ih m (by omega) a
          have ihr := ih (len - m) (by omega) (a + m)
          have hsplit : rangeWeight x a len = rangeWeight x a m + rangeWeight x (a + m) (len - m) := by
            have hadd : m + (len - m) = len := by omega
            conv_lhs => rw [← hadd]
            exact rangeWeight_add x a m (len - m)
          simp only [h0, h1, ↓reduceDIte, MonoFormula.eval, ihm, ihr, hsplit]
          by_cases hA : 1 ≤ rangeWeight x a m <;>
            by_cases hB : 1 ≤ rangeWeight x (a + m) (len - m) <;>
            simp [hA, hB] <;> omega

/-- Divide-and-conquer monotone `Th_2` formula on interval `[a, a + len)`:
`Th_2(L ∪ R) = Th_2(L) ∨ Th_2(R) ∨ (Th_1(L) ∧ Th_1(R))`, using base `Th_2({a, a+1}) = x_a ∧ x_{a+1}`. -/
def rangeTh2Mono (n a len : ℕ) : MonoFormula n :=
  if _ : len ≤ 1 then .const false
  else if _ : len = 2 then .and (rangeVarMono n a) (rangeVarMono n (a + 1))
  else
    let m := len / 2
    .or (.or (rangeTh2Mono n a m) (rangeTh2Mono n (a + m) (len - m)))
        (.and (rangeTh1Mono n a m) (rangeTh1Mono n (a + m) (len - m)))
termination_by len
decreasing_by all_goals omega

/-- Exact semantics of `rangeTh2Mono`: `true` iff `2 ≤ rangeWeight x a len`. -/
theorem eval_rangeTh2Mono {n : ℕ} (x : Assignment n) (a len : ℕ) :
    (rangeTh2Mono n a len).eval x = decide (2 ≤ rangeWeight x a len) := by
  induction len using Nat.strong_induction_on generalizing a with
  | h len ih =>
      rw [rangeTh2Mono]
      by_cases h1 : len ≤ 1
      · have hw_le : rangeWeight x a len ≤ 1 := by
          unfold rangeWeight
          have hsub : (Finset.univ.filter fun i : Fin n => a ≤ i.1 ∧ i.1 < a + len ∧ x i = true).card ≤
              (Finset.range len).card := by
            refine Finset.card_le_card_of_injOn (fun i : Fin n => i.1 - a) ?_ ?_
            · intro i hi
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
              dsimp only
              exact Finset.mem_range.mpr (by omega)
            · intro i hi j hj hEq
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
              dsimp only at hEq
              exact Fin.ext (by omega)
          rw [Finset.card_range] at hsub
          exact hsub.trans h1
        have hnot2 : ¬(2 ≤ rangeWeight x a len) := by omega
        simp [h1, MonoFormula.eval, hnot2]
      · by_cases h2 : len = 2
        · subst h2
          have hw2 : rangeWeight x a 2 = rangeWeight x a 1 + rangeWeight x (a + 1) 1 :=
            rangeWeight_add x a 1 1
          have hw_le : ∀ b : ℕ, rangeWeight x b 1 ≤ 1 := fun b => by
            unfold rangeWeight
            have hsub : (Finset.univ.filter fun i : Fin n => b ≤ i.1 ∧ i.1 < b + 1 ∧ x i = true).card ≤
                (Finset.range 1).card := by
              refine Finset.card_le_card_of_injOn (fun i : Fin n => i.1 - b) ?_ ?_
              · intro i hi
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
                dsimp only
                exact Finset.mem_range.mpr (by omega)
              · intro i hi j hj hEq
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
                dsimp only at hEq
                exact Fin.ext (by omega)
            simpa using hsub
          have hwL := hw_le a
          have hwR := hw_le (a + 1)
          simp only [show ¬(2 ≤ 1) by omega, ↓reduceDIte, MonoFormula.eval, eval_rangeVarMono, hw2]
          by_cases hL : 1 ≤ rangeWeight x a 1 <;>
            by_cases hR : 1 ≤ rangeWeight x (a + 1) 1 <;>
            simp [hL, hR] <;> omega
        · set m := len / 2
          have ihm := ih m (by omega) a
          have ihr := ih (len - m) (by omega) (a + m)
          have hsplit : rangeWeight x a len = rangeWeight x a m + rangeWeight x (a + m) (len - m) := by
            have hadd : m + (len - m) = len := by omega
            conv_lhs => rw [← hadd]
            exact rangeWeight_add x a m (len - m)
          simp only [h1, h2, ↓reduceDIte, MonoFormula.eval, ihm, ihr,
            eval_rangeTh1Mono, hsplit]
          by_cases hL2 : 2 ≤ rangeWeight x a m <;>
            by_cases hR2 : 2 ≤ rangeWeight x (a + m) (len - m) <;>
            by_cases hL1 : 1 ≤ rangeWeight x a m <;>
            by_cases hR1 : 1 ≤ rangeWeight x (a + m) (len - m) <;>
            simp [hL2, hR2, hL1, hR1] <;> omega

/-- Exact `O(n log n)` leaf-size bound for `rangeTh2Mono`: for all `2 ≤ len`,
`monoLeafSize (rangeTh2Mono n a len) ≤ len * Nat.clog 2 len`. -/
theorem monoLeafSize_rangeTh2Mono_le (n a len : ℕ) (hlen : 2 ≤ len) :
    monoLeafSize (rangeTh2Mono n a len) ≤ len * Nat.clog 2 len := by
  induction len using Nat.strong_induction_on generalizing a with
  | h len ih =>
      rw [rangeTh2Mono]
      have hn1 : ¬(len ≤ 1) := by omega
      by_cases h2 : len = 2
      · subst h2
        have hvar : ∀ b : ℕ, monoLeafSize (rangeVarMono n b) = 1 := fun b => by
          unfold rangeVarMono; split_ifs <;> simp [monoLeafSize]
        simp only [hn1, ↓reduceDIte, monoLeafSize, hvar]
        have hc2 : Nat.clog 2 2 = 1 := Nat.clog_eq_one le_rfl le_rfl
        rw [hc2]
      · have h3 : 3 ≤ len := by omega
        by_cases h3eq : len = 3
        · subst h3eq
          have h2rem : 3 - 3 / 2 = 2 := by omega
          have hrec2 : monoLeafSize (rangeTh2Mono n (a + 3 / 2) (3 - 3 / 2)) ≤
              2 * Nat.clog 2 2 := by
            rw [h2rem]; exact ih 2 (by omega) (a + 1) le_rfl
          have hc2 : Nat.clog 2 2 = 1 := Nat.clog_eq_one le_rfl le_rfl
          have hc3 : Nat.clog 2 3 = 2 := by
            rw [Nat.clog_of_two_le Nat.one_lt_two (by omega)]
            simp [hc2]
          have hr1 : monoLeafSize (rangeTh2Mono n a (3 / 2)) = 1 := by
            rw [rangeTh2Mono]
            simp [monoLeafSize]
          simp only [hn1, h2, ↓reduceDIte, monoLeafSize, hr1, monoLeafSize_rangeTh1Mono]
          rw [hc2] at hrec2
          rw [hc3]
          omega
        · have h4 : 4 ≤ len := by omega
          set m := len / 2
          have hm2 : 2 ≤ m := by omega
          have hr2 : 2 ≤ len - m := by omega
          have ihm := ih m (by omega) a hm2
          have ihr := ih (len - m) (by omega) (a + m) hr2
          have hclog_step : Nat.clog 2 len = Nat.clog 2 ((len + 1) / 2) + 1 :=
            Nat.clog_of_two_le Nat.one_lt_two hlen
          have hcm : Nat.clog 2 m ≤ Nat.clog 2 ((len + 1) / 2) :=
            Nat.clog_mono_right 2 (by omega)
          have hcr : Nat.clog 2 (len - m) = Nat.clog 2 ((len + 1) / 2) := by
            congr 1; omega
          set c := Nat.clog 2 ((len + 1) / 2)
          have ihm' : monoLeafSize (rangeTh2Mono n a m) ≤ m * c :=
            ihm.trans (Nat.mul_le_mul_left m hcm)
          have ihr' : monoLeafSize (rangeTh2Mono n (a + m) (len - m)) ≤ (len - m) * c := by
            rwa [hcr] at ihr
          have ht1m : monoLeafSize (rangeTh1Mono n a m) = m := by
            rw [monoLeafSize_rangeTh1Mono, Nat.max_eq_right (by omega)]
          have ht1r : monoLeafSize (rangeTh1Mono n (a + m) (len - m)) = len - m := by
            rw [monoLeafSize_rangeTh1Mono, Nat.max_eq_right (by omega)]
          simp only [hn1, h2, ↓reduceDIte, monoLeafSize, ht1m, ht1r, hclog_step]
          have hcalc : m * c + (len - m) * c + (m + (len - m)) = len * (c + 1) := by
            have hadd : m + (len - m) = len := by omega
            calc
              m * c + (len - m) * c + (m + (len - m))
                  = (m + (len - m)) * c + (m + (len - m)) := by ring
              _ = len * c + len := by rw [hadd]
              _ = len * (c + 1) := by ring
          omega

/-- Logarithmic depth bound `depth ≤ 2 * Nat.clog 2 len` for `rangeTh2Mono`. -/
theorem depth_rangeTh2Mono_le (n a len : ℕ) :
    (rangeTh2Mono n a len).depth ≤ 2 * Nat.clog 2 len := by
  induction len using Nat.strong_induction_on generalizing a with
  | h len ih =>
      rw [rangeTh2Mono]
      by_cases h1 : len ≤ 1
      · simp [h1, MonoFormula.depth]
      · by_cases h2 : len = 2
        · subst h2
          have hvd : ∀ b : ℕ, (rangeVarMono n b).depth = 0 := fun b => by
            unfold rangeVarMono; split_ifs <;> simp [MonoFormula.depth]
          have hc2 : Nat.clog 2 2 = 1 := Nat.clog_eq_one le_rfl le_rfl
          simp only [h1, ↓reduceDIte, MonoFormula.depth, hvd, hc2]
          omega
        · have h3 : 3 ≤ len := by omega
          set m := len / 2
          have ihm := ih m (by omega) a
          have ihr := ih (len - m) (by omega) (a + m)
          have h1m := depth_rangeTh1Mono_le n a m
          have h1r := depth_rangeTh1Mono_le n (a + m) (len - m)
          have hclog_step : Nat.clog 2 len = Nat.clog 2 ((len + 1) / 2) + 1 :=
            Nat.clog_of_two_le Nat.one_lt_two (by omega)
          have hcm : Nat.clog 2 m ≤ Nat.clog 2 ((len + 1) / 2) :=
            Nat.clog_mono_right 2 (by omega)
          have hcr : Nat.clog 2 (len - m) = Nat.clog 2 ((len + 1) / 2) := by
            congr 1; omega
          simp only [h1, h2, ↓reduceDIte, MonoFormula.depth]
          omega

/-- Constructive `O(n log n)` divide-and-conquer monotone formula computing `Th^n_2`. -/
def th2DivConqMonoFormula (n : ℕ) : MonoFormula n :=
  rangeTh2Mono n 0 n

/-- Exact functional correctness of `th2DivConqMonoFormula n` for all `n`. -/
@[simp] theorem eval_th2DivConqMonoFormula (n : ℕ) (x : Assignment n) :
    (th2DivConqMonoFormula n).eval x = thFn n 2 x := by
  rw [th2DivConqMonoFormula, eval_rangeTh2Mono, rangeWeight_full]
  rfl

/-- Upper bound `minMonoLeafSize (thFn n 2) ≤ n * Nat.clog 2 n` (`2 ≤ n`) and exact depth
`(th2DivConqMonoFormula n).depth ≤ 2 * Nat.clog 2 n` for all `n`. -/
theorem minMonoLeafSize_th2_ub {n : ℕ} (hn : 2 ≤ n) :
    minMonoLeafSize (thFn n 2) ≤ n * Nat.clog 2 n ∧
      (th2DivConqMonoFormula n).depth ≤ 2 * Nat.clog 2 n := by
  have hle := minMonoLeafSize_le_leafSize (th2DivConqMonoFormula n) (eval_th2DivConqMonoFormula n)
  exact ⟨hle.trans (monoLeafSize_rangeTh2Mono_le n 0 n hn), depth_rangeTh2Mono_le n 0 n⟩

/-- **Exact `Θ(n log n)` Monotone Formula Complexity of `Th^n_2` (`minMonoLeafSize_th2_tight`):**
For every `2 ≤ n`, `n * log₂ n ≤ minMonoLeafSize (thFn n 2) ≤ n * ⌈log₂ n⌉`, and
`minMonoDepth (thFn n 2) ≤ 2 * ⌈log₂ n⌉`. -/
theorem minMonoLeafSize_th2_tight {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) * Real.logb 2 n ≤ (minMonoLeafSize (thFn n 2) : ℝ) ∧
      (minMonoLeafSize (thFn n 2) : ℝ) ≤ ((n * Nat.clog 2 n : ℕ) : ℝ) ∧
      minMonoDepth (thFn n 2) ≤ 2 * Nat.clog 2 n := by
  obtain ⟨hub, hdp⟩ := minMonoLeafSize_th2_ub hn
  refine ⟨minMonoLeafSize_th2_lb n, by exact_mod_cast hub, ?_⟩
  exact (minMonoDepth_le_depth (th2DivConqMonoFormula n) (eval_th2DivConqMonoFormula n)).trans hdp

/-- **Exact Power-of-2 Equality (`Th^{2^m}_2`):**
Whenever `n = 2 ^ m` (`1 ≤ m`), the monotone formula leaf size of `Th^n_2` equals `m * 2 ^ m`
(`= n * log₂ n`) with zero multiplicative or additive slack. -/
theorem minMonoLeafSize_th2_pow_two_eq {m : ℕ} (hm : 1 ≤ m) :
    minMonoLeafSize (thFn (2 ^ m) 2) = m * 2 ^ m := by
  have hn2 : 2 ≤ 2 ^ m := by
    calc
      2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
  have hclog : Nat.clog 2 (2 ^ m) = m := Nat.clog_pow 2 m Nat.one_lt_two
  obtain ⟨hlb, hub, _⟩ := minMonoLeafSize_th2_tight hn2
  have hlog : Real.logb 2 ((2 ^ m : ℕ) : ℝ) = (m : ℝ) := by
    have hpow_cast : ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ (m : ℝ) := by norm_cast
    rw [hpow_cast, Real.logb_rpow (by norm_num) (by norm_num)]
  rw [hlog] at hlb
  rw [hclog] at hub
  have hlb_nat : 2 ^ m * m ≤ minMonoLeafSize (thFn (2 ^ m) 2) := by exact_mod_cast hlb
  have hub_nat : minMonoLeafSize (thFn (2 ^ m) 2) ≤ 2 ^ m * m := by exact_mod_cast hub
  exact le_antisymm (hub_nat.trans_eq (Nat.mul_comm _ _)) ((Nat.mul_comm _ _).le.trans hlb_nat)

end Th2MonotoneTightness

section ThresholdFormulaBounds

/-- Monotone threshold lower bound via `(k - 2)`-variable restriction:
`((n - k + 2) * log₂(n - k + 2)) ≤ minMonoLeafSize (thFn n k)` for `2 ≤ k ≤ n`. -/
theorem minMonoLeafSize_thFn_lb_restrict {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    ((n - k + 2 : ℕ) : ℝ) * Real.logb 2 (n - k + 2 : ℕ) ≤
      (minMonoLeafSize (thFn n k) : ℝ) := by
  obtain ⟨φ, hleaf, hφ⟩ := minMonoLeafSize_achievable (thFn_isMonotone n k)
  rw [← hleaf]
  exact monoFormula_thk_restrict_lb hk hkn φ hφ

/-- Dual monotone threshold lower bound via `minMonoLeafSize_thFn_dual_eq`:
`((k + 1) * log₂(k + 1)) ≤ minMonoLeafSize (thFn n k)` for `1 ≤ k ≤ n - 1`. -/
theorem minMonoLeafSize_thFn_lb_dual {n k : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n) :
    ((k + 1 : ℕ) : ℝ) * Real.logb 2 (k + 1 : ℕ) ≤
      (minMonoLeafSize (thFn n k) : ℝ) := by
  have hk'2 : 2 ≤ n + 1 - k := by omega
  have hk'n : n + 1 - k ≤ n := by omega
  have hdu := minMonoLeafSize_thFn_dual_eq hk (by omega : k ≤ n)
  rw [← hdu]
  have hsub : n - (n + 1 - k) + 2 = k + 1 := by omega
  have hlb := minMonoLeafSize_thFn_lb_restrict hk'2 hk'n
  rwa [hsub] at hlb

private lemma nat_mul_logb_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (a : ℝ) * Real.logb 2 a ≤ (b : ℝ) * Real.logb 2 b := by
  have ha_r : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hb_r : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  have ha_pos : (0 : ℝ) < (a : ℝ) := by linarith
  have hlog_nonneg : 0 ≤ Real.logb 2 (a : ℝ) := Real.logb_nonneg one_lt_two ha_r
  have hlog_le : Real.logb 2 (a : ℝ) ≤ Real.logb 2 (b : ℝ) :=
    Real.logb_le_logb_of_le one_lt_two ha_pos hb_r
  exact mul_le_mul hb_r hlog_le hlog_nonneg (by linarith)

/-- **Uniform `Ω(n log n)` Monotone Threshold Lower Bound (`Th^n_k`, all `2 ≤ k ≤ n - 1`):**
Every non-trivial threshold function `thFn n k` (`2 ≤ k`, `k + 1 ≤ n`) requires monotone formula
leaf size at least `(n / 2 + 1) * log₂(n / 2 + 1)`. -/
theorem minMonoLeafSize_thFn_uniform_lb {n k : ℕ} (hk : 2 ≤ k) (hkn : k + 1 ≤ n) :
    ((n / 2 + 1 : ℕ) : ℝ) * Real.logb 2 (n / 2 + 1 : ℕ) ≤
      (minMonoLeafSize (thFn n k) : ℝ) := by
  by_cases hmid : n / 2 + 1 ≤ n - k + 2
  · exact (nat_mul_logb_mono (by omega) hmid).trans
      (minMonoLeafSize_thFn_lb_restrict hk (by omega))
  · have hother : n / 2 + 1 ≤ k + 1 := by omega
    exact (nat_mul_logb_mono (by omega) hother).trans
      (minMonoLeafSize_thFn_lb_dual (by omega) hkn)

/-- **Unconditional Khrapchenko Lower Bound for `Th^n_k` (`minDeMorganLeafSize`):**
For all `1 ≤ k ≤ n`, `k * (n - k + 1) ≤ minDeMorganLeafSize (thFn n k)`. -/
theorem minDeMorganLeafSize_thFn_khrapchenko {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    k * (n - k + 1) ≤ minDeMorganLeafSize (thFn n k) := by
  obtain ⟨φ, hleaf, hφ⟩ := minDeMorganLeafSize_achievable (thFn n k)
  exact (khrapchenko_thFn_leafSize_lb hk1 hkn φ hφ).trans hleaf

/-- **Unconditional Khrapchenko Lower Bound for `Exact_k` (`minDeMorganLeafSize`):**
For all `1 ≤ k ≤ n`, `k * (n - k + 1) ≤ minDeMorganLeafSize (exactFn n k)`. -/
theorem minDeMorganLeafSize_exactFn_khrapchenko {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    k * (n - k + 1) ≤ minDeMorganLeafSize (exactFn n k) := by
  obtain ⟨φ, hleaf, hφ⟩ := minDeMorganLeafSize_achievable (exactFn n k)
  exact (khrapchenko_exactFn_leafSize_lb hk1 hkn φ hφ).trans hleaf

/-- Quadratic `Ω(n²)` De Morgan formula lower bound for Majority `Th^n_{⌊n/2⌋}` (`2 ≤ n`). -/
theorem minDeMorganLeafSize_majority_quadratic {n : ℕ} (hn : 2 ≤ n) :
    (n / 2) * ((n + 1) / 2) ≤ minDeMorganLeafSize (thFn n (n / 2)) := by
  have hk1 : 1 ≤ n / 2 := by omega
  have hkn : n / 2 ≤ n := by omega
  have hlb := minDeMorganLeafSize_thFn_khrapchenko hk1 hkn
  have hmul : (n / 2) * ((n + 1) / 2) ≤ (n / 2) * (n - n / 2 + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  exact hmul.trans hlb

/-- **Unconditional `Ω(n log n)` De Morgan Threshold Regime:** Whenever
`Nat.clog 2 n ≤ k` and `k + Nat.clog 2 n ≤ n + 1`, Khrapchenko alone gives
`Nat.clog 2 n * (n + 1 - Nat.clog 2 n) ≤ minDeMorganLeafSize (thFn n k)`. -/
theorem minDeMorganLeafSize_thFn_log_regime {n k : ℕ} (hn : 2 ≤ n)
    (hk_lo : Nat.clog 2 n ≤ k) (hk_hi : k + Nat.clog 2 n ≤ n + 1) :
    Nat.clog 2 n * (n + 1 - Nat.clog 2 n) ≤ minDeMorganLeafSize (thFn n k) := by
  have hc_pos : 1 ≤ Nat.clog 2 n := Nat.clog_pos Nat.one_lt_two hn
  have hk1 : 1 ≤ k := hc_pos.trans hk_lo
  have hkn : k ≤ n := by omega
  have hc_le : Nat.clog 2 n ≤ n + 1 := by omega
  have hkh := minDeMorganLeafSize_thFn_khrapchenko hk1 hkn
  have hgap : Nat.clog 2 n * (n + 1 - Nat.clog 2 n) ≤ k * (n - k + 1) := by
    zify [hkn, hc_le]
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ (k : ℤ) - (Nat.clog 2 n : ℤ) by omega)
      (show (0 : ℤ) ≤ (n : ℤ) + 1 - (Nat.clog 2 n : ℤ) - (k : ℤ) by omega)]
  exact hgap.trans hkh

/-- Monotone Karchmer-Wigderson protocol leaf-count lower bound for `Th^n_2`:
any protocol solving `KW_m(thFn n 2)` has at least `n * log₂ n` leaves. -/
theorem kw_mono_th2_leafCount_lb {n : ℕ} (hn : 0 < n)
    (π : CommProtocol (Assignment n) (Assignment n) (Fin n))
    (hsol : π.SolvesRel (fun x y => thFn n 2 x = true ∧ thFn n 2 y = false) kwMonoRel) :
    (n : ℝ) * Real.logb 2 n ≤ (π.leafCount : ℝ) := by
  have hkw := (kw_min_leafCount_eq_monoLeafSize hn (thFn n 2) (thFn_isMonotone n 2)).2 π hsol
  exact (minMonoLeafSize_th2_lb n).trans (by exact_mod_cast hkw)

/-- Non-monotone Karchmer-Wigderson protocol leaf-count and depth lower bounds for `Th^n_k`:
`k * (n - k + 1) ≤ π.leafCount` and `Nat.clog 2 (k * (n - k + 1)) ≤ minDeMorganDepth (thFn n k)`. -/
theorem kw_deMorgan_thFn_khrapchenko_lb {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (∀ π : CommProtocol (Assignment n) (Assignment n) (Fin n),
      SolvesKW π (thFn n k) → k * (n - k + 1) ≤ π.leafCount) ∧
    Nat.clog 2 (k * (n - k + 1)) ≤ minDeMorganDepth (thFn n k) := by
  have hn : 0 < n := lt_of_lt_of_le hk1 hkn
  constructor
  · intro π hsol
    exact (minDeMorganLeafSize_thFn_khrapchenko hk1 hkn).trans
      ((kw_min_leafCount_eq_deMorganLeafSize hn (thFn n k)).2 π hsol)
  · obtain ⟨π, hdp, hsol⟩ :=
      (PNP.KRWBlockCompositionCore.kw_min_depth_eq_deMorganDepth hn (thFn n k)).1
    have hleaf := (minDeMorganLeafSize_thFn_khrapchenko hk1 hkn).trans
      ((kw_min_leafCount_eq_deMorganLeafSize hn (thFn n k)).2 π hsol)
    have hpow := hleaf.trans (CommProtocol.leafCount_le_two_pow_depth π)
    exact (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr
      (hpow.trans (Nat.pow_le_pow_right (by omega) hdp))

end ThresholdFormulaBounds

section RazborovSubmodularBarrier

/-- **Razborov Submodular Measure (`IsSubmodularMeasure`):**
Abstract submodular complexity measure `μ : (Assignment n → Bool) → ℝ` satisfying nonnegativity,
lattice submodularity `μ(f ∨ g) + μ(f ∧ g) ≤ μ(f) + μ(g)`, unit literal bounds, and vanishing
at the two constant Boolean functions `0` and `1`. -/
structure IsSubmodularMeasure {n : ℕ} (μ : (Assignment n → Bool) → ℝ) : Prop where
  -- Nonnegativity on every Boolean function.
  nonneg : ∀ f, 0 ≤ μ f
  -- Submodularity under pointwise `||` and `&&`.
  submod : ∀ f g, μ (fun x => f x || g x) + μ (fun x => f x && g x) ≤ μ f + μ g
  -- Positive and negative coordinate projections have complexity at most `1`.
  lit_le_one : ∀ i : Fin n, μ (fun x => x i) ≤ 1 ∧ μ (fun x => !(x i)) ≤ 1
  -- Normalization `μ(0) = 0` and `μ(1) = 0`.
  const_zero : μ (fun _ => false) = 0 ∧ μ (fun _ => true) = 0

private def liftPrefix {n d : ℕ} (hd : d ≤ n) (g : (Fin d → Bool) → Bool) : Assignment n → Bool :=
  fun x => g (fun j : Fin d => x ⟨j.1, lt_of_lt_of_le j.2 hd⟩)

private def prefixSum {n : ℕ} (d : ℕ) (hd : d ≤ n) (μ : (Assignment n → Bool) → ℝ) : ℝ :=
  ∑ g : (Fin d → Bool) → Bool, μ (liftPrefix hd g)

private def extendBitPrefix {d : ℕ} (b : Bool) (u : Fin d → Bool) : Fin (d + 1) → Bool :=
  fun i => if h : i.1 < d then u ⟨i.1, h⟩ else b

private def splitPrefixEquiv (d : ℕ) :
    ((Fin (d + 1) → Bool) → Bool) ≃ ((Fin d → Bool) → Bool) × ((Fin d → Bool) → Bool) where
  toFun h := (fun u => h (extendBitPrefix false u), fun u => h (extendBitPrefix true u))
  invFun p w :=
    if w ⟨d, Nat.lt_succ_self d⟩ then p.2 (fun j => w ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
    else p.1 (fun j => w ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
  left_inv h := by
    funext w
    by_cases hwd : w ⟨d, Nat.lt_succ_self d⟩ = true
    · simp only [hwd, ↓reduceIte]
      congr 1
      funext i
      by_cases hi : i.1 < d
      · simp [extendBitPrefix, hi]
      · have hi_val : i.1 = d := by omega
        have hi_eq : i = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext hi_val
        rw [hi_eq]
        simp [extendBitPrefix, hwd]
    · have hwdf : w ⟨d, Nat.lt_succ_self d⟩ = false := Bool.eq_false_iff.mpr hwd
      simp only [hwdf, Bool.false_eq_true, ↓reduceIte]
      congr 1
      funext i
      by_cases hi : i.1 < d
      · simp [extendBitPrefix, hi]
      · have hi_val : i.1 = d := by omega
        have hi_eq : i = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext hi_val
        rw [hi_eq]
        simp [extendBitPrefix, hwdf]
  right_inv p := by
    rcases p with ⟨g₀, g₁⟩
    ext1
    · funext u
      have hfalse : extendBitPrefix false u ⟨d, Nat.lt_succ_self d⟩ = false := by
        simp [extendBitPrefix]
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      congr 1
      funext j
      simp [extendBitPrefix, j.2]
    · funext u
      have htrue : extendBitPrefix true u ⟨d, Nat.lt_succ_self d⟩ = true := by
        simp [extendBitPrefix]
      simp only [htrue, ↓reduceIte]
      congr 1
      funext j
      simp [extendBitPrefix, j.2]

private def zeroPrefixEquiv : ((Fin 0 → Bool) → Bool) ≃ Bool where
  toFun g := g Fin.elim0
  invFun b _ := b
  left_inv g := funext fun _ => congrArg g (funext fun i => Fin.elim0 i)
  right_inv _ := rfl

private theorem prefixSum_zero_eq {n : ℕ} (μ : (Assignment n → Bool) → ℝ) :
    prefixSum 0 (Nat.zero_le n) μ = μ (fun _ => false) + μ (fun _ => true) := by
  unfold prefixSum
  have heq : (∑ g : (Fin 0 → Bool) → Bool, μ (liftPrefix (Nat.zero_le n) g)) =
      ∑ b : Bool, μ (fun _ => b) := by
    refine (Equiv.sum_comp zeroPrefixEquiv.symm
      (fun g => μ (liftPrefix (Nat.zero_le n) g))).symm.trans ?_
    rfl
  rw [heq]
  simp [add_comm]

private theorem prefixSum_succ_step {n d : ℕ} (hd1 : d + 1 ≤ n)
    {μ : (Assignment n → Bool) → ℝ}
    (hnonneg : ∀ f, 0 ≤ μ f)
    (hsub : ∀ f g, μ (fun x => f x || g x) + μ (fun x => f x && g x) ≤ μ f + μ g)
    (hlit : ∀ i : Fin n, μ (fun x => x i) ≤ 1 ∧ μ (fun x => !(x i)) ≤ 1) :
    prefixSum (d + 1) hd1 μ ≤
      (Fintype.card ((Fin d → Bool) → Bool) : ℝ) * prefixSum d (Nat.le_of_succ_le hd1) μ +
        (Fintype.card ((Fin d → Bool) → Bool) : ℝ) ^ 2 := by
  have hd : d ≤ n := Nat.le_of_succ_le hd1
  let xd : Assignment n → Bool := fun x => x ⟨d, hd1⟩
  have hsingle : ∀ (g₀ g₁ : (Fin d → Bool) → Bool),
      let g' := (splitPrefixEquiv d).symm (g₀, g₁)
      let u := liftPrefix hd g₀
      let v := liftPrefix hd g₁
      2 * μ (liftPrefix hd1 g') ≤
        μ (fun x => u x && !(xd x)) + μ (fun x => v x && xd x) +
          μ (fun x => u x || xd x) + μ (fun x => v x || !(xd x)) := by
    intro g₀ g₁ g' u v
    have hdisj_or : liftPrefix hd1 g' = (fun x => (u x && !(xd x)) || (v x && xd x)) := by
      funext x
      change (if x ⟨d, hd1⟩ then v x else u x) = ((u x && !(x ⟨d, hd1⟩)) || (v x && x ⟨d, hd1⟩))
      cases x ⟨d, hd1⟩ <;> simp
    have hdisj_and : (fun x => (u x && !(xd x)) && (v x && xd x)) = (fun _ => false) := by
      funext x; cases xd x <;> simp
    have hconj_and : liftPrefix hd1 g' = (fun x => (u x || xd x) && (v x || !(xd x))) := by
      funext x
      change (if x ⟨d, hd1⟩ then v x else u x) = ((u x || x ⟨d, hd1⟩) && (v x || !(x ⟨d, hd1⟩)))
      cases x ⟨d, hd1⟩ <;> simp
    have hconj_or : (fun x => (u x || xd x) || (v x || !(xd x))) = (fun _ => true) := by
      funext x; cases u x <;> cases v x <;> cases xd x <;> rfl
    have s1 := hsub (fun x => u x && !(xd x)) (fun x => v x && xd x)
    rw [← hdisj_or, hdisj_and] at s1
    have s2 := hsub (fun x => u x || xd x) (fun x => v x || !(xd x))
    rw [hconj_or, ← hconj_and] at s2
    have h0 := hnonneg (fun _ => false)
    have h1 := hnonneg (fun _ => true)
    linarith
  have hpair : ∀ (g₀ g₁ : (Fin d → Bool) → Bool),
      μ (liftPrefix hd1 ((splitPrefixEquiv d).symm (g₀, g₁))) +
        μ (liftPrefix hd1 ((splitPrefixEquiv d).symm (g₁, g₀))) ≤
        μ (liftPrefix hd g₀) + μ (liftPrefix hd g₁) + 2 := by
    intro g₀ g₁
    let u := liftPrefix hd g₀
    let v := liftPrefix hd g₁
    have ha := hsingle g₀ g₁
    have hb := hsingle g₁ g₀
    have s_u_not := hsub u (fun x => !(xd x))
    have s_u_pos := hsub u xd
    have s_v_not := hsub v (fun x => !(xd x))
    have s_v_pos := hsub v xd
    have hl := hlit ⟨d, hd1⟩
    linarith
  let D := (Fin d → Bool) → Bool
  have hlhs1 : prefixSum (d + 1) hd1 μ =
      ∑ p : D × D, μ (liftPrefix hd1 ((splitPrefixEquiv d).symm p)) := by
    unfold prefixSum
    exact (Equiv.sum_comp (splitPrefixEquiv d).symm
      (fun g => μ (liftPrefix hd1 g))).symm
  have hlhs2 : prefixSum (d + 1) hd1 μ =
      ∑ p : D × D, μ (liftPrefix hd1 ((splitPrefixEquiv d).symm (p.2, p.1))) := by
    rw [hlhs1]
    exact (Equiv.sum_comp (Equiv.prodComm D D)
      (fun p => μ (liftPrefix hd1 ((splitPrefixEquiv d).symm p)))).symm
  have hsum_le :
      ∑ p : D × D,
        (μ (liftPrefix hd1 ((splitPrefixEquiv d).symm (p.1, p.2))) +
          μ (liftPrefix hd1 ((splitPrefixEquiv d).symm (p.2, p.1)))) ≤
        ∑ p : D × D, (μ (liftPrefix hd p.1) + μ (liftPrefix hd p.2) + 2) :=
    Finset.sum_le_sum fun p _ => hpair p.1 p.2
  have hlhs_sum :
      (∑ p : D × D,
        (μ (liftPrefix hd1 ((splitPrefixEquiv d).symm (p.1, p.2))) +
          μ (liftPrefix hd1 ((splitPrefixEquiv d).symm (p.2, p.1))))) =
        2 * prefixSum (d + 1) hd1 μ := by
    rw [Finset.sum_add_distrib, ← hlhs1, ← hlhs2]
    ring
  have hrhs_eq :
      (∑ p : D × D, (μ (liftPrefix hd p.1) + μ (liftPrefix hd p.2) + 2)) =
        2 * ((Fintype.card D : ℝ) * prefixSum d hd μ + (Fintype.card D : ℝ) ^ 2) := by
    rw [Fintype.sum_prod_type]
    have hsplit : ∀ g₀ : D,
        (∑ g₁ : D, (μ (liftPrefix hd g₀) + μ (liftPrefix hd g₁) + 2)) =
          (Fintype.card D : ℝ) * μ (liftPrefix hd g₀) + prefixSum d hd μ +
            2 * (Fintype.card D : ℝ) := by
      intro g₀
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]
      change (Fintype.card D : ℝ) * μ (liftPrefix hd g₀) + prefixSum d hd μ +
          (Fintype.card D : ℝ) * 2 = _
      ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (Fintype.card D : ℝ) * prefixSum d hd μ + (Fintype.card D : ℝ) * prefixSum d hd μ +
        (Fintype.card D : ℝ) * (2 * (Fintype.card D : ℝ)) = _
    ring
  rw [hlhs_sum, hrhs_eq] at hsum_le
  linarith

private theorem card_prefix_succ (d : ℕ) :
    (Fintype.card ((Fin (d + 1) → Bool) → Bool) : ℝ) =
      (Fintype.card ((Fin d → Bool) → Bool) : ℝ) ^ 2 := by
  have hc : Fintype.card ((Fin (d + 1) → Bool) → Bool) =
      Fintype.card (((Fin d → Bool) → Bool) × ((Fin d → Bool) → Bool)) :=
    Fintype.card_congr (splitPrefixEquiv d)
  rw [hc, Fintype.card_prod]
  push_cast
  ring

private theorem sum_all_le_of_prefixSum {n : ℕ} (μ : (Assignment n → Bool) → ℝ) :
    (∑ g : Assignment n → Bool, μ g) = prefixSum n le_rfl μ := by
  unfold prefixSum
  refine Finset.sum_congr rfl fun g _ => ?_
  rfl

private theorem pointwise_le_four_avg {n : ℕ} (μ : (Assignment n → Bool) → ℝ)
    (hnonneg : ∀ f, 0 ≤ μ f)
    (hsub : ∀ f g, μ (fun x => f x || g x) + μ (fun x => f x && g x) ≤ μ f + μ g)
    (f : Assignment n → Bool) :
    (Fintype.card (Assignment n → Bool) : ℝ) * μ f ≤ 4 * ∑ g : Assignment n → Bool, μ g := by
  have hstep : ∀ g : Assignment n → Bool,
      μ f ≤ μ g + μ (fun x => Bool.xor (f x) (g x)) + μ (fun x => !(g x)) +
        μ (fun x => Bool.xor (f x) (!(g x))) := by
    intro g
    have hor1 : (fun x => (f x || g x) || (f x || !(g x))) = (fun _ => true) := by
      funext x; cases f x <;> cases g x <;> rfl
    have hand1 : (fun x => (f x || g x) && (f x || !(g x))) = f := by
      funext x; cases f x <;> cases g x <;> rfl
    have s1 := hsub (fun x => f x || g x) (fun x => f x || !(g x))
    rw [hor1, hand1] at s1
    have hor2 : (fun x => g x || Bool.xor (f x) (g x)) = (fun x => f x || g x) := by
      funext x; cases f x <;> cases g x <;> rfl
    have s2 := hsub g (fun x => Bool.xor (f x) (g x))
    rw [hor2] at s2
    have hor3 : (fun x => !(g x) || Bool.xor (f x) (!(g x))) = (fun x => f x || !(g x)) := by
      funext x; cases f x <;> cases g x <;> rfl
    have s3 := hsub (fun x => !(g x)) (fun x => Bool.xor (f x) (!(g x)))
    rw [hor3] at s3
    have h0 := hnonneg (fun _ => true)
    have ha2 := hnonneg (fun x => g x && Bool.xor (f x) (g x))
    have ha3 := hnonneg (fun x => !(g x) && Bool.xor (f x) (!(g x)))
    linarith
  have hsum : (∑ _g : Assignment n → Bool, μ f) ≤
      ∑ g : Assignment n → Bool,
        (μ g + μ (fun x => Bool.xor (f x) (g x)) + μ (fun x => !(g x)) +
          μ (fun x => Bool.xor (f x) (!(g x)))) :=
    Finset.sum_le_sum fun g _ => hstep g
  have hconst : (∑ _g : Assignment n → Bool, μ f) =
      (Fintype.card (Assignment n → Bool) : ℝ) * μ f := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  let eXor : (Assignment n → Bool) ≃ (Assignment n → Bool) :=
    { toFun := fun g x => Bool.xor (f x) (g x)
      invFun := fun g x => Bool.xor (f x) (g x)
      left_inv := fun g => by funext x; dsimp only; cases f x <;> cases g x <;> rfl
      right_inv := fun g => by funext x; dsimp only; cases f x <;> cases g x <;> rfl }
  let eNot : (Assignment n → Bool) ≃ (Assignment n → Bool) :=
    { toFun := fun g x => !(g x)
      invFun := fun g x => !(g x)
      left_inv := fun g => by funext x; simp
      right_inv := fun g => by funext x; simp }
  let eXorNot : (Assignment n → Bool) ≃ (Assignment n → Bool) :=
    { toFun := fun g x => Bool.xor (f x) (!(g x))
      invFun := fun g x => !(Bool.xor (f x) (g x))
      left_inv := fun g => by funext x; dsimp only; cases f x <;> cases g x <;> rfl
      right_inv := fun g => by funext x; dsimp only; cases f x <;> cases g x <;> rfl }
  have sx : (∑ g : Assignment n → Bool, μ (fun x => Bool.xor (f x) (g x))) =
      ∑ g : Assignment n → Bool, μ g := Equiv.sum_comp eXor μ
  have sn : (∑ g : Assignment n → Bool, μ (fun x => !(g x))) =
      ∑ g : Assignment n → Bool, μ g := Equiv.sum_comp eNot μ
  have sxn : (∑ g : Assignment n → Bool, μ (fun x => Bool.xor (f x) (!(g x)))) =
      ∑ g : Assignment n → Bool, μ g := Equiv.sum_comp eXorNot μ
  rw [hconst] at hsum
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, sx, sn, sxn] at hsum
  linarith

/-- **Razborov's `4n` Submodular Barrier (`razborov_submodular_barrier_4n`):**
Every submodular complexity measure `μ` satisfying nonnegativity, submodularity under `(∨, ∧)`,
unit literal costs `≤ 1`, and `μ(0) = μ(1) = 0` obeys `μ f ≤ 4 * n` for ALL `n`-variable
Boolean functions `f : Assignment n → Bool`. -/
theorem razborov_submodular_barrier_4n {n : ℕ} {μ : (Assignment n → Bool) → ℝ}
    (hμ : IsSubmodularMeasure μ) (f : Assignment n → Bool) :
    μ f ≤ 4 * (n : ℝ) := by
  have hprefix : ∀ d (hd : d ≤ n),
      prefixSum d hd μ ≤ (Fintype.card ((Fin d → Bool) → Bool) : ℝ) * (d : ℝ) := by
    intro d
    induction d with
    | zero =>
        intro _
        rw [prefixSum_zero_eq, hμ.const_zero.1, hμ.const_zero.2]
        simp
    | succ d ih =>
        intro hd1
        have hd : d ≤ n := Nat.le_of_succ_le hd1
        have ihd := ih hd
        have hstep := prefixSum_succ_step hd1 hμ.nonneg hμ.submod hμ.lit_le_one
        have hD0 : (0 : ℝ) ≤ (Fintype.card ((Fin d → Bool) → Bool) : ℝ) := Nat.cast_nonneg _
        have hmul := mul_le_mul_of_nonneg_left ihd hD0
        have hcalc : (Fintype.card ((Fin d → Bool) → Bool) : ℝ) *
            ((Fintype.card ((Fin d → Bool) → Bool) : ℝ) * (d : ℝ)) +
            (Fintype.card ((Fin d → Bool) → Bool) : ℝ) ^ 2 =
            (Fintype.card ((Fin (d + 1) → Bool) → Bool) : ℝ) * ((d + 1 : ℕ) : ℝ) := by
          rw [card_prefix_succ d]
          push_cast
          ring
        linarith
  have hsum_n : (∑ g : Assignment n → Bool, μ g) ≤
      (Fintype.card (Assignment n → Bool) : ℝ) * (n : ℝ) := by
    rw [sum_all_le_of_prefixSum]
    exact hprefix n le_rfl
  have hpt := pointwise_le_four_avg μ hμ.nonneg hμ.submod f
  have hpos : (0 : ℝ) < (Fintype.card (Assignment n → Bool) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hmul : (Fintype.card (Assignment n → Bool) : ℝ) * μ f ≤
      (Fintype.card (Assignment n → Bool) : ℝ) * (4 * (n : ℝ)) := by
    linarith
  exact le_of_mul_le_mul_left hmul hpos

/-- Unnormalized variant (`1 ≤ n`, dropping `const_zero`): `μ f ≤ 4 * n + 4`. -/
theorem razborov_submodular_barrier_unnormalized {n : ℕ} (hn : 1 ≤ n)
    {μ : (Assignment n → Bool) → ℝ}
    (hnonneg : ∀ f, 0 ≤ μ f)
    (hsub : ∀ f g, μ (fun x => f x || g x) + μ (fun x => f x && g x) ≤ μ f + μ g)
    (hlit : ∀ i : Fin n, μ (fun x => x i) ≤ 1 ∧ μ (fun x => !(x i)) ≤ 1)
    (f : Assignment n → Bool) :
    μ f ≤ 4 * (n : ℝ) + 4 := by
  have hprefix : ∀ d (hd : d ≤ n),
      prefixSum d hd μ ≤ (Fintype.card ((Fin d → Bool) → Bool) : ℝ) * ((d : ℝ) + 1) := by
    intro d
    induction d with
    | zero =>
        intro _
        rw [prefixSum_zero_eq]
        let i0 : Fin n := ⟨0, hn⟩
        have h0or : (fun x : Assignment n => x i0 || !(x i0)) = (fun _ => true) := by
          funext x; cases x i0 <;> rfl
        have h0and : (fun x : Assignment n => x i0 && !(x i0)) = (fun _ => false) := by
          funext x; cases x i0 <;> rfl
        have s0 := hsub (fun x => x i0) (fun x => !(x i0))
        rw [h0or, h0and] at s0
        have hl := hlit i0
        have hc0 : Fintype.card ((Fin 0 → Bool) → Bool) = 2 := by
          rw [Fintype.card_congr zeroPrefixEquiv]; simp
        rw [hc0]
        norm_num
        linarith
    | succ d ih =>
        intro hd1
        have hd : d ≤ n := Nat.le_of_succ_le hd1
        have ihd := ih hd
        have hstep := prefixSum_succ_step hd1 hnonneg hsub hlit
        have hD0 : (0 : ℝ) ≤ (Fintype.card ((Fin d → Bool) → Bool) : ℝ) := Nat.cast_nonneg _
        have hmul := mul_le_mul_of_nonneg_left ihd hD0
        have hcalc : (Fintype.card ((Fin d → Bool) → Bool) : ℝ) *
            ((Fintype.card ((Fin d → Bool) → Bool) : ℝ) * ((d : ℝ) + 1)) +
            (Fintype.card ((Fin d → Bool) → Bool) : ℝ) ^ 2 =
            (Fintype.card ((Fin (d + 1) → Bool) → Bool) : ℝ) * (((d + 1 : ℕ) : ℝ) + 1) := by
          rw [card_prefix_succ d]
          push_cast
          ring
        linarith
  have hsum_n : (∑ g : Assignment n → Bool, μ g) ≤
      (Fintype.card (Assignment n → Bool) : ℝ) * ((n : ℝ) + 1) := by
    rw [sum_all_le_of_prefixSum]
    exact hprefix n le_rfl
  have hpt := pointwise_le_four_avg μ hnonneg hsub f
  have hpos : (0 : ℝ) < (Fintype.card (Assignment n → Bool) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hmul : (Fintype.card (Assignment n → Bool) : ℝ) * μ f ≤
      (Fintype.card (Assignment n → Bool) : ℝ) * (4 * (n : ℝ) + 4) := by
    linarith
  exact le_of_mul_le_mul_left hmul hpos

/-- Khrapchenko edge-density ratio `|E(A, B)|^2 / (|A| · |B|)` (or `0` if empty). -/
noncomputable def khrapchenkoRatio {n : ℕ} (A B : Finset (Assignment n)) : ℝ :=
  if A.card = 0 ∨ B.card = 0 then 0
  else ((khrapchenkoEdges A B).card : ℝ) ^ 2 / ((A.card : ℝ) * (B.card : ℝ))

/-- **Khrapchenko Complexity Measure (`khrapchenkoMeasure`):**
Supremum of `khrapchenkoRatio A B` over all pairs `(A, B)` separating `f⁻¹(true)` and `f⁻¹(false)`. -/
noncomputable def khrapchenkoMeasure {n : ℕ} (f : Assignment n → Bool) : ℝ :=
  sSup { r : ℝ | ∃ A B : Finset (Assignment n),
    (∀ x ∈ A, f x = true) ∧ (∀ y ∈ B, f y = false) ∧ r = khrapchenkoRatio A B }

private lemma khrapchenkoMeasure_set_bddAbove {n : ℕ} (f : Assignment n → Bool) :
    BddAbove { r : ℝ | ∃ A B : Finset (Assignment n),
      (∀ x ∈ A, f x = true) ∧ (∀ y ∈ B, f y = false) ∧ r = khrapchenkoRatio A B } := by
  obtain ⟨φ, _, hφ⟩ := minDeMorganLeafSize_achievable f
  refine ⟨(φ.leafSize : ℝ), ?_⟩
  rintro r ⟨A, B, hA, hB, rfl⟩
  unfold khrapchenkoRatio
  split_ifs with hempty
  · exact Nat.cast_nonneg _
  · push Not at hempty
    have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hempty.1)
    have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hempty.2)
    have hABpos : (0 : ℝ) < (A.card : ℝ) * (B.card : ℝ) := mul_pos hApos hBpos
    have hkh := khrapchenko_leafSize_lb φ A B
      (fun x hx => (hφ x).trans (hA x hx)) (fun y hy => (hφ y).trans (hB y hy))
    have hkh_r : ((khrapchenkoEdges A B).card : ℝ) ^ 2 ≤
        (φ.leafSize : ℝ) * ((A.card : ℝ) * (B.card : ℝ)) := by
      exact_mod_cast (by simpa [Nat.mul_assoc] using hkh)
    exact (div_le_iff₀ hABpos).mpr hkh_r

private lemma khrapchenkoMeasure_set_nonempty {n : ℕ} (f : Assignment n → Bool) :
    { r : ℝ | ∃ A B : Finset (Assignment n),
      (∀ x ∈ A, f x = true) ∧ (∀ y ∈ B, f y = false) ∧ r = khrapchenkoRatio A B }.Nonempty :=
  ⟨0, ∅, ∅, fun _ h => (Finset.notMem_empty _ h).elim,
    fun _ h => (Finset.notMem_empty _ h).elim, by simp [khrapchenkoRatio]⟩

/-- Nonnegativity of `khrapchenkoMeasure`. -/
theorem khrapchenkoMeasure_nonneg {n : ℕ} (f : Assignment n → Bool) :
    0 ≤ khrapchenkoMeasure f := by
  refine le_csSup (khrapchenkoMeasure_set_bddAbove f) ?_
  exact ⟨∅, ∅, fun _ h => (Finset.notMem_empty _ h).elim,
    fun _ h => (Finset.notMem_empty _ h).elim, by simp [khrapchenkoRatio]⟩

/-- `khrapchenkoMeasure f ≤ minDeMorganLeafSize f` for every `f`. -/
theorem khrapchenkoMeasure_le_minDeMorganLeafSize {n : ℕ} (f : Assignment n → Bool) :
    khrapchenkoMeasure f ≤ (minDeMorganLeafSize f : ℝ) := by
  obtain ⟨φ, hleaf, hφ⟩ := minDeMorganLeafSize_achievable f
  refine csSup_le (khrapchenkoMeasure_set_nonempty f) ?_
  rintro r ⟨A, B, hA, hB, rfl⟩
  unfold khrapchenkoRatio
  split_ifs with hempty
  · exact Nat.cast_nonneg _
  · push Not at hempty
    have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hempty.1)
    have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hempty.2)
    have hABpos : (0 : ℝ) < (A.card : ℝ) * (B.card : ℝ) := mul_pos hApos hBpos
    have hkh := khrapchenko_leafSize_lb φ A B
      (fun x hx => (hφ x).trans (hA x hx)) (fun y hy => (hφ y).trans (hB y hy))
    have hkh' := hkh.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hleaf))
    have hkh_r : ((khrapchenkoEdges A B).card : ℝ) ^ 2 ≤
        (minDeMorganLeafSize f : ℝ) * ((A.card : ℝ) * (B.card : ℝ)) := by
      exact_mod_cast (by simpa [Nat.mul_assoc] using hkh')
    exact (div_le_iff₀ hABpos).mpr hkh_r

/-- Every literal projection satisfies `khrapchenkoMeasure ≤ 1`, and constant functions have
`khrapchenkoMeasure = 0`. -/
theorem khrapchenkoMeasure_lit_and_const {n : ℕ} :
    (∀ i : Fin n,
      khrapchenkoMeasure (fun x => x i) ≤ 1 ∧ khrapchenkoMeasure (fun x => !(x i)) ≤ 1) ∧
    khrapchenkoMeasure (fun _ : Assignment n => false) = 0 ∧
      khrapchenkoMeasure (fun _ : Assignment n => true) = 0 := by
  refine ⟨fun i => ⟨?_, ?_⟩, ?_, ?_⟩
  · have h1 := minDeMorganLeafSize_le_leafSize (fun x : Assignment n => x i)
      (φ := .atom i true) (fun x => by dsimp only [DeMorganFormula.eval]; cases x i <;> rfl)
    exact (khrapchenkoMeasure_le_minDeMorganLeafSize _).trans (by exact_mod_cast h1)
  · have h1 := minDeMorganLeafSize_le_leafSize (fun x : Assignment n => !(x i))
      (φ := .atom i false) (fun x => by dsimp only [DeMorganFormula.eval]; cases x i <;> rfl)
    exact (khrapchenkoMeasure_le_minDeMorganLeafSize _).trans (by exact_mod_cast h1)
  · apply le_antisymm _ (khrapchenkoMeasure_nonneg _)
    refine csSup_le (khrapchenkoMeasure_set_nonempty _) ?_
    rintro r ⟨A, B, hA, _, rfl⟩
    have hAe : A = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by
      have := hA x hx; cases this
    simp [khrapchenkoRatio, hAe]
  · apply le_antisymm _ (khrapchenkoMeasure_nonneg _)
    refine csSup_le (khrapchenkoMeasure_set_nonempty _) ?_
    rintro r ⟨A, B, _, hB, rfl⟩
    have hBe : B = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun y hy => by
      have := hB y hy; cases this
    simp [khrapchenkoRatio, hBe]

/-- Weight-slice lower bound on `khrapchenkoMeasure`: `k * (n - k + 1) ≤ khrapchenkoMeasure (thFn n k)`. -/
theorem khrapchenkoMeasure_thFn_ge {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ((k * (n - k + 1) : ℕ) : ℝ) ≤ khrapchenkoMeasure (thFn n k) := by
  let A := weightSet n k
  let B := weightSet n (k - 1)
  have hL := khrapchenkoEdges_weightSet_left (n := n) hk1
  have hR := khrapchenkoEdges_weightSet_right hk1 hkn
  have hApos : 0 < A.card := (weightSet_nonempty hkn).card_pos
  have hBpos : 0 < B.card := (weightSet_nonempty (by omega : k - 1 ≤ n)).card_pos
  have hEsq : (khrapchenkoEdges A B).card ^ 2 = (k * (n - k + 1)) * A.card * B.card := by
    calc
      (khrapchenkoEdges A B).card ^ 2
          = (khrapchenkoEdges A B).card * (khrapchenkoEdges A B).card := sq _
      _ = (k * A.card) * ((n - k + 1) * B.card) := congrArg₂ (· * ·) hL hR
      _ = (k * (n - k + 1)) * A.card * B.card := by ring
  have hratio : khrapchenkoRatio A B = ((k * (n - k + 1) : ℕ) : ℝ) := by
    unfold khrapchenkoRatio
    have hne : ¬(A.card = 0 ∨ B.card = 0) := by omega
    simp only [hne, ↓reduceIte]
    have hApos_r : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hApos
    have hBpos_r : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hBpos
    have hEsq_r : ((khrapchenkoEdges A B).card : ℝ) ^ 2 =
        ((k * (n - k + 1) : ℕ) : ℝ) * ((A.card : ℝ) * (B.card : ℝ)) := by
      exact_mod_cast (by simpa [Nat.mul_assoc] using hEsq)
    rw [hEsq_r]
    exact mul_div_cancel_right₀ _ (mul_pos hApos_r hBpos_r).ne'
  rw [← hratio]
  refine le_csSup (khrapchenkoMeasure_set_bddAbove _) ⟨A, B, ?_, ?_, rfl⟩
  · intro x hx
    rw [thFn, (Finset.mem_filter.mp hx).2]
    exact decide_eq_true le_rfl
  · intro y hy
    have hyw := (Finset.mem_filter.mp hy).2
    have hnot : ¬(k ≤ hammingWeight y) := by omega
    simp [thFn, hnot]

private lemma two_var_hammingWeight (x : Assignment 2) :
    hammingWeight x = (if x 0 = true then 1 else 0) + (if x 1 = true then 1 else 0) := by
  unfold hammingWeight
  rw [Finset.card_filter, Fin.sum_univ_two]

private lemma two_var_and_eq_th2 (x : Assignment 2) :
    (x 0 && x 1) = thFn 2 2 x := by
  rw [thFn, two_var_hammingWeight x]
  cases x 0 <;> cases x 1 <;> decide

private lemma two_var_or_eq_th1 (x : Assignment 2) :
    (x 0 || x 1) = thFn 2 1 x := by
  rw [thFn, two_var_hammingWeight x]
  cases x 0 <;> cases x 1 <;> decide

/-- **Explicit Non-Submodularity Witness (`minDeMorganLeafSize` & `minMonoLeafSize`):**
At `n = 2`, both De Morgan formula size and monotone formula size strictly violate submodularity on
`f = x_0`, `g = x_1`: `μ(x_0 ∨ x_1) + μ(x_0 ∧ x_1) = 4 > 2 ≥ μ(x_0) + μ(x_1)`. -/
theorem formulaSize_not_submodular :
    let f : Assignment 2 → Bool := fun x => x 0
    let g : Assignment 2 → Bool := fun x => x 1
    (minDeMorganLeafSize f + minDeMorganLeafSize g <
      minDeMorganLeafSize (fun x => f x || g x) + minDeMorganLeafSize (fun x => f x && g x)) ∧
    (minMonoLeafSize f + minMonoLeafSize g <
      minMonoLeafSize (fun x => f x || g x) + minMonoLeafSize (fun x => f x && g x)) := by
  intro f g
  have hfor : (fun x => f x || g x) = thFn 2 1 := funext two_var_or_eq_th1
  have hfand : (fun x => f x && g x) = thFn 2 2 := funext two_var_and_eq_th2
  have hdm_f : minDeMorganLeafSize f ≤ 1 :=
    minDeMorganLeafSize_le_leafSize f (φ := .atom 0 true)
      (fun x => by dsimp only [f, DeMorganFormula.eval]; cases x 0 <;> rfl)
  have hdm_g : minDeMorganLeafSize g ≤ 1 :=
    minDeMorganLeafSize_le_leafSize g (φ := .atom 1 true)
      (fun x => by dsimp only [g, DeMorganFormula.eval]; cases x 1 <;> rfl)
  have hm_f : minMonoLeafSize f ≤ 1 :=
    minMonoLeafSize_le_leafSize (.var 0) (fun _ => rfl)
  have hm_g : minMonoLeafSize g ≤ 1 :=
    minMonoLeafSize_le_leafSize (.var 1) (fun _ => rfl)
  have hdm_or : 2 ≤ minDeMorganLeafSize (fun x => f x || g x) := by
    rw [hfor]; exact minDeMorganLeafSize_thFn_khrapchenko (n := 2) (k := 1) le_rfl (by decide)
  have hdm_and : 2 ≤ minDeMorganLeafSize (fun x => f x && g x) := by
    rw [hfand]; exact minDeMorganLeafSize_thFn_khrapchenko (n := 2) (k := 2) (by decide) le_rfl
  have hm_or : 2 ≤ minMonoLeafSize (fun x => f x || g x) :=
    hdm_or.trans (minDeMorganLeafSize_le_minMonoLeafSize (by
      rw [hfor]; exact thFn_isMonotone 2 1))
  have hm_and : 2 ≤ minMonoLeafSize (fun x => f x && g x) :=
    hdm_and.trans (minDeMorganLeafSize_le_minMonoLeafSize (by
      rw [hfand]; exact thFn_isMonotone 2 2))
  exact ⟨by omega, by omega⟩

/-- **Explicit Non-Submodularity Witness (`khrapchenkoMeasure`):**
Even though `khrapchenkoMeasure` satisfies `nonneg`, `lit_le_one`, and `const_zero`, it violates
submodularity at `n = 2` on `f = x_0`, `g = x_1`:
`khrapchenkoMeasure (x_0 ∨ x_1) + khrapchenkoMeasure (x_0 ∧ x_1) ≥ 4 > 2`. -/
theorem khrapchenkoMeasure_not_submodular :
    ∃ f g : Assignment 2 → Bool,
      khrapchenkoMeasure f + khrapchenkoMeasure g <
        khrapchenkoMeasure (fun x => f x || g x) + khrapchenkoMeasure (fun x => f x && g x) := by
  let f : Assignment 2 → Bool := fun x => x 0
  let g : Assignment 2 → Bool := fun x => x 1
  refine ⟨f, g, ?_⟩
  have hfor : (fun x => f x || g x) = thFn 2 1 := funext two_var_or_eq_th1
  have hfand : (fun x => f x && g x) = thFn 2 2 := funext two_var_and_eq_th2
  have hlit := (khrapchenkoMeasure_lit_and_const (n := 2)).1
  have hf1 : khrapchenkoMeasure f ≤ 1 := (hlit 0).1
  have hg1 : khrapchenkoMeasure g ≤ 1 := (hlit 1).1
  have hor2 : (2 : ℝ) ≤ khrapchenkoMeasure (fun x => f x || g x) := by
    rw [hfor]
    exact_mod_cast khrapchenkoMeasure_thFn_ge (n := 2) (k := 1) le_rfl (by decide)
  have hand2 : (2 : ℝ) ≤ khrapchenkoMeasure (fun x => f x && g x) := by
    rw [hfand]
    exact_mod_cast khrapchenkoMeasure_thFn_ge (n := 2) (k := 2) (by decide) le_rfl
  linarith

/-- **Breaking Razborov's `4n` Barrier (`Th^{32}_2` Monotone, `Th^{17}_9` & `PARITY_5` De Morgan):**
Demonstrates unconditionally that `minMonoLeafSize`, `minDeMorganLeafSize`, and `khrapchenkoMeasure`
exceed `4n` and hence cannot be `IsSubmodularMeasure`s. -/
theorem complexity_measures_break_4n_barrier :
    (4 * (32 : ℝ) < (minMonoLeafSize (thFn 32 2) : ℝ) ∧
      ¬ IsSubmodularMeasure (fun f : Assignment 32 → Bool => (minMonoLeafSize f : ℝ))) ∧
    (4 * (17 : ℝ) < (minDeMorganLeafSize (thFn 17 9) : ℝ) ∧
      4 * (5 : ℝ) < (minDeMorganLeafSize (parityFn 5) : ℝ) ∧
      ¬ IsSubmodularMeasure (fun f : Assignment 17 → Bool => (minDeMorganLeafSize f : ℝ))) ∧
    (4 * (17 : ℝ) < khrapchenkoMeasure (thFn 17 9) ∧
      ¬ IsSubmodularMeasure (@khrapchenkoMeasure 17)) := by
  have hth32_eq : minMonoLeafSize (thFn 32 2) = 160 := by
    rw [show (32 : ℕ) = 2 ^ 5 by norm_num, minMonoLeafSize_th2_pow_two_eq (by omega)]
    norm_num
  have hth32 : 4 * (32 : ℝ) < (minMonoLeafSize (thFn 32 2) : ℝ) := by
    rw [hth32_eq]
    norm_num
  have hdm17_nat : 81 ≤ minDeMorganLeafSize (thFn 17 9) :=
    minDeMorganLeafSize_thFn_khrapchenko (n := 17) (k := 9) (by omega) (by omega)
  have hdm17 : 4 * (17 : ℝ) < (minDeMorganLeafSize (thFn 17 9) : ℝ) := by
    have hreal : (81 : ℝ) ≤ (minDeMorganLeafSize (thFn 17 9) : ℝ) := by exact_mod_cast hdm17_nat
    linarith
  have hpar5 : 4 * (5 : ℝ) < (minDeMorganLeafSize (parityFn 5) : ℝ) := by
    have hnat : 25 ≤ minDeMorganLeafSize (parityFn 5) := parity_leafSize_lb 5
    have hreal : (25 : ℝ) ≤ (minDeMorganLeafSize (parityFn 5) : ℝ) := by exact_mod_cast hnat
    linarith
  have hkh17 : 4 * (17 : ℝ) < khrapchenkoMeasure (thFn 17 9) := by
    have hge := khrapchenkoMeasure_thFn_ge (n := 17) (k := 9) (by omega) (by omega)
    norm_num at hge
    linarith
  refine ⟨⟨hth32, fun hsub => by
      have h4 : (minMonoLeafSize (thFn 32 2) : ℝ) ≤ 4 * ((32 : ℕ) : ℝ) :=
        razborov_submodular_barrier_4n hsub (thFn 32 2)
      rw [hth32_eq] at h4
      norm_num at h4⟩,
    ⟨hdm17, hpar5, fun hsub => by
      have h4 : (minDeMorganLeafSize (thFn 17 9) : ℝ) ≤ 4 * ((17 : ℕ) : ℝ) :=
        razborov_submodular_barrier_4n hsub (thFn 17 9)
      have h4nat : minDeMorganLeafSize (thFn 17 9) ≤ 4 * 17 := by exact_mod_cast h4
      omega⟩,
    ⟨hkh17, fun hsub => by
      have h4 : khrapchenkoMeasure (thFn 17 9) ≤ 4 * ((17 : ℕ) : ℝ) :=
        razborov_submodular_barrier_4n hsub (thFn 17 9)
      have h68 : (4 : ℝ) * ((17 : ℕ) : ℝ) = 68 := by norm_num
      linarith⟩⟩

end RazborovSubmodularBarrier

end NewmanWigdersonFormulaSizeLB

end PNP
