/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BalancedAllocationsLayeredInductionCore
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Asymmetric `Always-Go-Left`, Heavily Loaded `m ≫ n` Gap, & `(1 + β)`-Choice Contraction

This module formalizes three landmark advances beyond `Azar–Broder–Karlin–Upfal '99`:

1. **`Vöcking '03` Asymmetric `Always-Go-Left` (`d`-Left) & `d`-Bonacci Witness Trees (`Section 1`):**
   - Defines the `d`-bonacci sequence `dBonacci d k` (`F_d(k) = ∑_{j=1}^d F_d(k - j)` for `k ≥ d`)
     and proves existence, uniqueness, bounds `3/2 < φ_d < 2`, golden-ratio identity
     `φ_2 = (1 + √5) / 2`, strict dominance `d · ln φ_d > ln d` over symmetric `d`-choice for all
     `d ≥ 2`, and the exponential growth lower bound `φ_d^{-d} · φ_d^k ≤ dBonacci d k`.
   - Formalizes the partitioned `Always-Go-Left` allocation rule, proves the exact left-tie-breaking
     height characterization (`∀ r < j, i + 1 ≤ x r (c r) ∧ ∀ r ≥ j, i ≤ x r (c r)`), proves the
     exact `d`-bonacci closed form of the asymmetric layered recurrence `vockingRec`, proves the
     `ln ln n / (d ln φ_d) + O(1)` horizon collapse, and connects to the sequential supermartingale
     Chernoff engine.
2. **Exact `n = 4, m = 4` Finite Hierarchy & Mandatory Without-Replacement Ceiling (`Section 2`):**
   - Proves the general deterministic distinct-choice ceiling: whenever `m ≤ d * k` and every ball
     samples `d` pairwise distinct bins, `maxLoad ≤ k` holds for **every** trajectory.
   - Over the exact finite uniform trajectory spaces for `n = 4, m = 4`, proves via exact Markov
     backward induction and permutation invariance (pure kernel-checked algebra):
     * `2-left` (`Always-Go-Left`): `𝔼[M] = 25/16`, `Pr[M ≥ 3] = 0`;
     * symmetric `d = 2` without replacement: `𝔼[M] = 19/12`, `Pr[M ≥ 3] = 0`;
     * partitioned `2-left` with random tie-breaking (isolating why asymmetric tie-breaking is
       essential): `𝔼[M] = 51/32`, `Pr[M ≥ 3] = 0`;
     * symmetric `d = 2` with replacement: `𝔼[M] = 439/256`, `Pr[M ≥ 3] = 91/4096`;
     * symmetric `d = 1`: `𝔼[M] = 17/8`, `Pr[M ≥ 3] = 13/64`;
     establishing the strict chain `25/16 < 19/12 < 51/32 < 439/256 < 17/8` with `Pr[M ≥ 3] = 0`
     for both `2-left` and without-replacement symmetric `d = 2`.
3. **`Peres–Talwar–Wieder '15` `(1 + β)`-Choice `cosh`-Potential Contraction & `BCSV '06` Heavily
   Loaded `m ≫ n` `m`-Independent Gap (`Section 3`):**
   - Proves the universal Chebyshev–Jensen hyperbolic inequality
     `∑ (1 - (2i+1)/n) sinh(α y_i) ≥ (1/16) ∑ cosh(α y_i) - 36 n` for all `n ≥ 1`, `α > 0`, and
     all antitone zero-sum normalized load vectors `y`.
   - Proves `Peres–Talwar–Wieder '15`'s one-step hyperbolic `cosh`-potential contraction
     `𝔼[Γ_{β/128}(y') | y] ≤ (1 - β^2 / (4096 n)) Γ_{β/128}(y) + 54 β^2 / 128`, deducing the
     `m`-independent uniform potential bound `𝔼[Γ_{β/128}(y^{(m)})] ≤ 1728 n` and `O((ln n) / β)`
     heavily-loaded gap for all `m : ℕ`.
   - Verifies the concrete `n = 4, y = (2, 0, -1, -1)` drift contrast: `-1/2 < 0` (`β = 1`) vs.
     `+3/4 > 0` (`β = 0`) for the quadratic (`α → 0` `cosh`) potential and `< -1/2 < 0` vs.
     `> +1 > 0` for the exact finite-`α` hyperbolic `cosh` potential at `e^{α/4} = 5/4`.
   - Bridges the `m`-independent `PTW '15` baseline quantile (`c₀ = 128 ln 10368`, fraction `≤ 1/6`)
     into `Berenbrink–Czumaj–Steger–Vöcking '06`'s `m`-independent `ln ln n / ln d + O(1)` gap,
     contrasted against `d = 1` exact linear quadratic-potential explosion `𝔼[∑ y_i^2] = m (1 - 1/n)`
     and `Θ(√((m/n) ln n))` diffusive gap growth.

## Verified Literature

- Berthold Vöcking (2003), *How Asymmetry Helps Load Balancing*, *Journal of the ACM*
  50(4):568–589, `doi:10.1145/792538.792546`.
- Petra Berenbrink, Artur Czumaj, Angelika Steger, and Berthold Vöcking (2006), *Balanced
  Allocations: The Heavily Loaded Case*, *SIAM Journal on Computing* 35(6):1350–1385,
  `doi:10.1137/s009753970444435x`.
- Yuval Peres, Kunal Talwar, and Udi Wieder (2015), *Graphical Balanced Allocations and the
  `(1 + β)`-Choice Process*, *Random Structures & Algorithms* 47(4):760–775,
  `doi:10.1002/rsa.20558`.

## Prior-Art Credits & Deductions

- Strictly credits and deducts `d = 1` balls-into-bins infrastructure in `cslib-frontier`
  (`5ccb1db8a18e4f14d3f66bf5d57faf44fe511afa`), `atlas-lean`
  (`2ad3174227de761d00a1151ad6bd8703c5eaef53`), and `google-deepmind/formal-papers`
  (`91adefe6461210c45db016e24d90cbff62062886`:
  `PaperLib/Probability/Process/BalancedAllocation/{Basic,Potentials}.lean`, which sets up
  `IsTwoChoice`/`IsOnePlusBeta` and potentials without proving gap contraction or load bounds).
-/

set_option autoImplicit false

namespace PNP.AlwaysGoLeftAndHeavilyLoadedGapCore

open scoped BigOperators
open Finset PNP.BalancedAllocationsLayeredInductionCore

/-! ## Section 1: `Vöcking '03` `d`-Bonacci Constant `φ_d` & Asymmetric `Always-Go-Left` -/

/-- The `d`-bonacci witness-tree exponent sequence (`Vöcking '03`): `1` for `k < d`, and the sum
of the previous `d` terms for `k ≥ d`. For `d = 2`, this is the Fibonacci sequence `1, 1, 2, 3, 5, ...`. -/
def dBonacci (d : ℕ) : ℕ → ℕ
  | k =>
      if h : k < d then 1
      else ∑ j : Fin d, dBonacci d (k - 1 - j.1)
termination_by k => k
decreasing_by
  have := j.isLt
  omega

/-- For `k < d`, `dBonacci d k = 1`. -/
theorem dBonacci_of_lt {d k : ℕ} (h : k < d) : dBonacci d k = 1 := by
  rw [dBonacci]; simp [h]

/-- For `d ≤ k`, `dBonacci d k = ∑ j : Fin d, dBonacci d (k - 1 - j.1)`. -/
theorem dBonacci_of_ge {d k : ℕ} (h : d ≤ k) :
    dBonacci d k = ∑ j : Fin d, dBonacci d (k - 1 - j.1) := by
  rw [dBonacci]; simp [not_lt.mpr h]

/-- Every `d`-bonacci number (`d ≥ 1`) is at least `1`. -/
theorem dBonacci_pos {d : ℕ} (hd : 1 ≤ d) : ∀ k : ℕ, 1 ≤ dBonacci d k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      by_cases hlt : k < d
      · rw [dBonacci_of_lt hlt]
      · rw [dBonacci_of_ge (not_lt.mp hlt)]
        have h0 : (⟨0, by omega⟩ : Fin d) ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ _
        have hterm : 1 ≤ dBonacci d (k - 1 - 0) := ih (k - 1 - 0) (by omega)
        calc
          1 ≤ dBonacci d (k - 1 - (⟨0, by omega⟩ : Fin d).1) := hterm
          _ ≤ ∑ j : Fin d, dBonacci d (k - 1 - j.1) :=
            Finset.single_le_sum (f := fun j : Fin d => dBonacci d (k - 1 - j.1))
              (fun _ _ => Nat.zero_le _) h0

/-- Concrete Fibonacci values for `d = 2`: `F_2(0..5) = (1, 1, 2, 3, 5, 8)`. -/
theorem dBonacci_two_small :
    dBonacci 2 0 = 1 ∧ dBonacci 2 1 = 1 ∧ dBonacci 2 2 = 2 ∧
    dBonacci 2 3 = 3 ∧ dBonacci 2 4 = 5 ∧ dBonacci 2 5 = 8 := by
  have h0 : dBonacci 2 0 = 1 := dBonacci_of_lt (by omega)
  have h1 : dBonacci 2 1 = 1 := dBonacci_of_lt (by omega)
  have h2 : dBonacci 2 2 = 2 := by
    rw [dBonacci_of_ge (by omega), Fin.sum_univ_two]; simp [h0, h1]
  have h3 : dBonacci 2 3 = 3 := by
    rw [dBonacci_of_ge (by omega), Fin.sum_univ_two]; simp [h1, h2]
  have h4 : dBonacci 2 4 = 5 := by
    rw [dBonacci_of_ge (by omega), Fin.sum_univ_two]; simp [h2, h3]
  have h5 : dBonacci 2 5 = 8 := by
    rw [dBonacci_of_ge (by omega), Fin.sum_univ_two]; simp [h3, h4]
  exact ⟨h0, h1, h2, h3, h4, h5⟩

/-- Characteristic polynomial `P_d(x) = x^d - ∑_{j=0}^{d-1} x^j` of the `d`-bonacci recurrence. -/
def dBonacciPoly (d : ℕ) (x : ℝ) : ℝ :=
  x ^ d - ∑ j : Fin d, x ^ j.1

/-- Algebraic identity `(x - 1) · P_d(x) = x^{d+1} - 2 x^d + 1`. -/
theorem mul_sub_one_dBonacciPoly (d : ℕ) (x : ℝ) :
    (x - 1) * dBonacciPoly d x = x ^ (d + 1) - 2 * x ^ d + 1 := by
  unfold dBonacciPoly
  have hgeom : (x - 1) * ∑ j : Fin d, x ^ j.1 = x ^ d - 1 := by
    induction d with
    | zero => simp
    | succ d ih =>
        rw [Fin.sum_univ_castSucc, mul_add]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih]
        ring
  calc
    (x - 1) * (x ^ d - ∑ j : Fin d, x ^ j.1)
        = (x - 1) * x ^ d - (x - 1) * ∑ j : Fin d, x ^ j.1 := by ring
    _ = (x - 1) * x ^ d - (x ^ d - 1) := by rw [hgeom]
    _ = x ^ (d + 1) - 2 * x ^ d + 1 := by rw [pow_succ]; ring

/-- Elementary exponential-vs-linear bound `(3 / 2)^d > d` and `(3 / 2)^d > 2` for all `d ≥ 2`. -/
theorem three_halves_pow_gt {d : ℕ} (hd : 2 ≤ d) :
    (d : ℝ) < (3 / 2 : ℝ) ^ d ∧ (2 : ℝ) < (3 / 2 : ℝ) ^ d := by
  induction d, hd using Nat.le_induction with
  | base =>
      constructor <;> norm_num
  | succ m hm ih =>
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have h1 : ((m + 1 : ℕ) : ℝ) < (3 / 2 : ℝ) ^ (m + 1) := by
        rw [pow_succ]
        push_cast
        nlinarith [ih.1]
      have h2 : (2 : ℝ) < (3 / 2 : ℝ) ^ (m + 1) := by
        rw [pow_succ]
        nlinarith [ih.2]
      exact ⟨h1, h2⟩

/-- `P_d(3 / 2) < 0` for all `d ≥ 2`. -/
theorem dBonacciPoly_three_halves_neg {d : ℕ} (hd : 2 ≤ d) :
    dBonacciPoly d (3 / 2) < 0 := by
  have hid := mul_sub_one_dBonacciPoly d (3 / 2)
  have hgt := (three_halves_pow_gt hd).2
  have hval : (3 / 2 : ℝ) ^ (d + 1) - 2 * (3 / 2 : ℝ) ^ d + 1 = 1 - (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ d := by
    rw [pow_succ]; ring
  rw [hval] at hid
  linarith

/-- `P_d(2) > 0` for all `d : ℕ`. -/
theorem dBonacciPoly_two_pos (d : ℕ) : 0 < dBonacciPoly d 2 := by
  have hid := mul_sub_one_dBonacciPoly d 2
  have hval : (2 : ℝ) ^ (d + 1) - 2 * (2 : ℝ) ^ d + 1 = 1 := by rw [pow_succ]; ring
  rw [hval] at hid
  linarith

/-- Strict monotonicity of `P_d(x) / x^d = 1 - ∑_{j=1}^d x^{-j}` on `(0, ∞)`, yielding uniqueness
of the positive root of `P_d`. -/
theorem dBonacciPoly_unique_pos_root {d : ℕ} (hd : 1 ≤ d) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hpx : dBonacciPoly d x = 0) (hpy : dBonacciPoly d y = 0) :
    x = y := by
  have hdiv : ∀ z : ℝ, 0 < z → dBonacciPoly d z = 0 → ∑ j : Fin d, z ^ j.1 / z ^ d = 1 := by
    intro z hz hpz
    unfold dBonacciPoly at hpz
    have hsum : ∑ j : Fin d, z ^ j.1 = z ^ d := by linarith
    rw [← Finset.sum_div, hsum, div_self (pow_ne_zero d (ne_of_gt hz))]
  have hmono : ∀ a b : ℝ, 0 < a → a < b →
      ∑ j : Fin d, b ^ j.1 / b ^ d < ∑ j : Fin d, a ^ j.1 / a ^ d := by
    intro a b ha hab
    have hb : 0 < b := lt_trans ha hab
    have hterm : ∀ j : Fin d, b ^ j.1 / b ^ d < a ^ j.1 / a ^ d := by
      intro j
      have hsub : 1 ≤ d - j.1 := by omega
      have heq_a : a ^ j.1 / a ^ d = (a ^ (d - j.1))⁻¹ := by
        have hpow : a ^ d = a ^ j.1 * a ^ (d - j.1) := by
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt j.2)]
        rw [hpow]
        field_simp [pow_ne_zero j.1 (ne_of_gt ha), pow_ne_zero (d - j.1) (ne_of_gt ha)]
      have heq_b : b ^ j.1 / b ^ d = (b ^ (d - j.1))⁻¹ := by
        have hpow : b ^ d = b ^ j.1 * b ^ (d - j.1) := by
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt j.2)]
        rw [hpow]
        field_simp [pow_ne_zero j.1 (ne_of_gt hb), pow_ne_zero (d - j.1) (ne_of_gt hb)]
      rw [heq_a, heq_b]
      exact inv_strictAnti₀ (pow_pos ha _) (pow_lt_pow_left₀ hab (le_of_lt ha) (by omega))
    exact Finset.sum_lt_sum_of_nonempty (by
      exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩) (fun j _ => hterm j)
  rcases lt_trichotomy x y with hlt | heq | hgt
  · have h1 := hdiv x hx hpx
    have h2 := hdiv y hy hpy
    linarith [hmono x y hx hlt]
  · exact heq
  · have h1 := hdiv x hx hpx
    have h2 := hdiv y hy hpy
    linarith [hmono y x hy hgt]

/-- Existence of the `d`-bonacci constant `φ_d ∈ (3/2, 2)` for every `d ≥ 2`. -/
theorem exists_phiD {d : ℕ} (hd : 2 ≤ d) :
    ∃ φ : ℝ, (3 / 2 : ℝ) < φ ∧ φ < 2 ∧ dBonacciPoly d φ = 0 := by
  have hcont : ContinuousOn (dBonacciPoly d) (Set.Icc (3 / 2 : ℝ) 2) := by
    unfold dBonacciPoly
    fun_prop
  have hneg : dBonacciPoly d (3 / 2) < 0 := dBonacciPoly_three_halves_neg hd
  have hpos : 0 < dBonacciPoly d 2 := dBonacciPoly_two_pos d
  have hmem : (0 : ℝ) ∈ Set.Icc (dBonacciPoly d (3 / 2)) (dBonacciPoly d 2) :=
    ⟨le_of_lt hneg, le_of_lt hpos⟩
  obtain ⟨φ, hφ_mem, hφ_zero⟩ := intermediate_value_Icc (by norm_num : (3 / 2 : ℝ) ≤ 2) hcont hmem
  have hgt : (3 / 2 : ℝ) < φ := by
    rcases eq_or_lt_of_le hφ_mem.1 with h | h
    · rw [← h] at hφ_zero; linarith
    · exact h
  have hlt : φ < 2 := by
    rcases eq_or_lt_of_le hφ_mem.2 with h | h
    · rw [h] at hφ_zero; linarith
    · exact h
  exact ⟨φ, hgt, hlt, hφ_zero⟩

section PhiDDef
open Classical

/-- The `d`-bonacci growth constant `φ_d ∈ (3/2, 2)` (`Vöcking '03`) for `d ≥ 2` (default `1` for
`d < 2`). -/
noncomputable def phiD (d : ℕ) : ℝ :=
  if h : 2 ≤ d then Classical.choose (exists_phiD h) else 1

end PhiDDef

/-- Specification of `phiD d` for `d ≥ 2`: `3/2 < φ_d < 2` and `φ_d^d = ∑_{j=0}^{d-1} φ_d^j`. -/
theorem phiD_spec {d : ℕ} (hd : 2 ≤ d) :
    (3 / 2 : ℝ) < phiD d ∧ phiD d < 2 ∧ (phiD d) ^ d = ∑ j : Fin d, (phiD d) ^ j.1 := by
  have hdef : phiD d = Classical.choose (exists_phiD hd) := by
    simp only [phiD, hd, ↓reduceDIte]
  rw [hdef]
  have h := Classical.choose_spec (exists_phiD hd)
  refine ⟨h.1, h.2.1, ?_⟩
  have h0 : dBonacciPoly d (Classical.choose (exists_phiD hd)) = 0 := h.2.2
  unfold dBonacciPoly at h0
  exact sub_eq_zero.mp h0

/-- For `d = 2`, `phiD 2` is the exact golden ratio `(1 + √5) / 2`. -/
theorem phiD_two_eq_golden : phiD 2 = (1 + Real.sqrt 5) / 2 := by
  have hspec := phiD_spec (by norm_num : 2 ≤ 2)
  have hpx : dBonacciPoly 2 (phiD 2) = 0 := by
    unfold dBonacciPoly; linarith [hspec.2.2]
  have hpy : dBonacciPoly 2 ((1 + Real.sqrt 5) / 2) = 0 := by
    unfold dBonacciPoly
    rw [Fin.sum_univ_two]
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one]
    nlinarith
  have hg_pos : 0 < (1 + Real.sqrt 5) / 2 := by positivity
  exact dBonacciPoly_unique_pos_root (by norm_num) (by linarith [hspec.1]) hg_pos hpx hpy

/-- **Strict `Vöcking '03` Dominance over `ABKU '99` (`vocking_beats_abku_leading_const`):**
For every `d ≥ 2`, `φ_d^d > d` and `d · ln φ_d > ln d`, so Vöcking's `Always-Go-Left` leading
constant `1 / (d ln φ_d)` strictly improves upon symmetric `d`-choice's `1 / ln d`. -/
theorem vocking_beats_abku_leading_const {d : ℕ} (hd : 2 ≤ d) :
    (d : ℝ) < (phiD d) ^ d ∧ Real.log (d : ℝ) < (d : ℝ) * Real.log (phiD d) := by
  have hspec := phiD_spec hd
  have hpow : (d : ℝ) < (phiD d) ^ d :=
    lt_trans (three_halves_pow_gt hd).1
      (pow_lt_pow_left₀ hspec.1 (by norm_num) (by omega))
  have hlog : Real.log (d : ℝ) < (d : ℝ) * Real.log (phiD d) := by
    have h := Real.log_lt_log (by positivity : (0 : ℝ) < (d : ℝ)) hpow
    rwa [Real.log_pow] at h
  exact ⟨hpow, hlog⟩

/-- **Exact `d`-Bonacci Exponential Lower Bound (`dBonacci_ge_phiD_pow`):**
For all `d ≥ 2` and all `k : ℕ`, `φ_d^{-d} · φ_d^k ≤ dBonacci d k`. -/
theorem dBonacci_ge_phiD_pow {d : ℕ} (hd : 2 ≤ d) :
    ∀ k : ℕ, ((phiD d) ^ d)⁻¹ * (phiD d) ^ k ≤ (dBonacci d k : ℝ) := by
  have hspec := phiD_spec hd
  have hφ_pos : 0 < phiD d := by linarith [hspec.1]
  have hφ_ge1 : 1 ≤ phiD d := by linarith [hspec.1]
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      by_cases hlt : k < d
      · rw [dBonacci_of_lt hlt, Nat.cast_one]
        have hpow_le : (phiD d) ^ k ≤ (phiD d) ^ d := pow_le_pow_right₀ hφ_ge1 (le_of_lt hlt)
        rw [inv_mul_le_iff₀ (pow_pos hφ_pos d), mul_one]
        exact hpow_le
      · have hge : d ≤ k := not_lt.mp hlt
        rw [dBonacci_of_ge hge, Nat.cast_sum]
        have hsum_le :
            ∑ j : Fin d, ((phiD d) ^ d)⁻¹ * (phiD d) ^ (k - 1 - j.1) ≤
              ∑ j : Fin d, (dBonacci d (k - 1 - j.1) : ℝ) :=
          Finset.sum_le_sum fun j _ => ih (k - 1 - j.1) (by omega)
        refine le_trans ?_ hsum_le
        have hrew :
            ∑ j : Fin d, ((phiD d) ^ d)⁻¹ * (phiD d) ^ (k - 1 - j.1) =
              ((phiD d) ^ d)⁻¹ * (phiD d) ^ (k - d) * ∑ j : Fin d, (phiD d) ^ (d - 1 - j.1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [mul_assoc, ← pow_add]
          congr 2
          omega
        have hrev :
            ∑ j : Fin d, (phiD d) ^ (d - 1 - j.1) = ∑ j : Fin d, (phiD d) ^ j.1 := by
          rw [← Equiv.sum_comp Fin.revPerm]
          refine Finset.sum_congr rfl fun j _ => ?_
          change (phiD d) ^ (d - 1 - j.rev.1) = (phiD d) ^ j.1
          rw [Fin.val_rev]
          congr 1
          have := j.isLt
          omega
        rw [hrew, hrev, ← hspec.2.2, mul_assoc, ← pow_add, Nat.sub_add_cancel hge]

/-- Asymmetric `Vöcking '03` layered recurrence `α_k = (e · d) · ∏_{j=1}^d α_{k - j}` for `k ≥ d`,
seeded with `α_k = α₀` for `k < d`. -/
noncomputable def vockingRec (d : ℕ) (α₀ : ℝ) : ℕ → ℝ
  | k =>
      if _h : k < d then α₀
      else Real.exp 1 * (d : ℝ) * ∏ j : Fin d, vockingRec d α₀ (k - 1 - j.1)
termination_by k => k
decreasing_by
  have := j.isLt
  omega

/-- For `k < d`, `vockingRec d α₀ k = α₀`. -/
theorem vockingRec_of_lt {d k : ℕ} {α₀ : ℝ} (h : k < d) : vockingRec d α₀ k = α₀ := by
  rw [vockingRec]; simp [h]

/-- For `d ≤ k`, `vockingRec d α₀ k = e · d · ∏_{j=0}^{d-1} vockingRec d α₀ (k - 1 - j)`. -/
theorem vockingRec_of_ge {d k : ℕ} {α₀ : ℝ} (h : d ≤ k) :
    vockingRec d α₀ k = Real.exp 1 * (d : ℝ) * ∏ j : Fin d, vockingRec d α₀ (k - 1 - j.1) := by
  rw [vockingRec]; simp [not_lt.mpr h]

/-- **Exact `d`-Bonacci Closed Form of `vockingRec` (`vockingRec_closed_form`):**
With `C := (e · d)^{1 / (d - 1)}`, for all `d ≥ 2`, `α₀ : ℝ`, and `k : ℕ`,
`C · vockingRec d α₀ k = (C · α₀)^{dBonacci d k}`. -/
theorem vockingRec_closed_form {d : ℕ} (hd : 2 ≤ d) (α₀ : ℝ) :
    ∀ k : ℕ,
      let C : ℝ := (Real.exp 1 * (d : ℝ)) ^ ((1 : ℝ) / ((d : ℝ) - 1))
      C * vockingRec d α₀ k = (C * α₀) ^ (dBonacci d k) := by
  intro k
  dsimp only
  set C : ℝ := (Real.exp 1 * (d : ℝ)) ^ ((1 : ℝ) / ((d : ℝ) - 1))
  have hed_pos : 0 < Real.exp 1 * (d : ℝ) := mul_pos (Real.exp_pos 1) (by positivity)
  have hd1_ne : ((d : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hCd : C * (Real.exp 1 * (d : ℝ)) = C ^ d := by
    have hpow : C ^ (d - 1) = Real.exp 1 * (d : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hed_pos)]
      have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      rw [hcast]
      have h1 : (1 : ℝ) / ((d : ℝ) - 1) * ((d : ℝ) - 1) = 1 := by field_simp [hd1_ne]
      rw [h1, Real.rpow_one]
    rw [← hpow, ← pow_succ']
    congr 1; omega
  induction k using Nat.strong_induction_on with
  | h k ih =>
      by_cases hlt : k < d
      · rw [vockingRec_of_lt hlt, dBonacci_of_lt hlt, pow_one]
      · have hge : d ≤ k := not_lt.mp hlt
        rw [vockingRec_of_ge hge, dBonacci_of_ge hge]
        calc
          C * (Real.exp 1 * (d : ℝ) * ∏ j : Fin d, vockingRec d α₀ (k - 1 - j.1))
              = (C * (Real.exp 1 * (d : ℝ))) * ∏ j : Fin d, vockingRec d α₀ (k - 1 - j.1) := by ring
          _ = C ^ d * ∏ j : Fin d, vockingRec d α₀ (k - 1 - j.1) := by rw [hCd]
          _ = (∏ _j : Fin d, C) * ∏ j : Fin d, vockingRec d α₀ (k - 1 - j.1) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          _ = ∏ j : Fin d, (C * vockingRec d α₀ (k - 1 - j.1)) := Finset.prod_mul_distrib.symm
          _ = ∏ j : Fin d, (C * α₀) ^ (dBonacci d (k - 1 - j.1)) :=
            Finset.prod_congr rfl fun j _ => ih (k - 1 - j.1) (by omega)
          _ = (C * α₀) ^ (∑ j : Fin d, dBonacci d (k - 1 - j.1)) :=
            Finset.prod_pow_eq_pow_sum Finset.univ (fun j : Fin d => dBonacci d (k - 1 - j.1)) (C * α₀)

/-- Under base guard `α₀ = 1 / (6 * d)`, `vockingRec d (1 / (6 * d)) k ≤ (1 / 2)^{dBonacci d k}`
for all `d ≥ 2` and `k : ℕ`. -/
theorem vockingRec_base_bound {d : ℕ} (hd : 2 ≤ d) (k : ℕ) :
    vockingRec d (1 / (6 * (d : ℝ))) k ≤ (1 / 2 : ℝ) ^ (dBonacci d k) := by
  set C : ℝ := (Real.exp 1 * (d : ℝ)) ^ ((1 : ℝ) / ((d : ℝ) - 1))
  have hed_ge1 : (1 : ℝ) ≤ Real.exp 1 * (d : ℝ) := by
    have h1 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have h2 : (8 / 3 : ℝ) < Real.exp 1 := exp_one_bounds.1
    nlinarith
  have hd1_ge1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hexp_le1 : (1 : ℝ) / ((d : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).mpr hd1_ge1
  have hC_ge1 : 1 ≤ C := Real.one_le_rpow hed_ge1 (by positivity)
  have hC_le : C ≤ Real.exp 1 * (d : ℝ) := by
    calc
      C ≤ (Real.exp 1 * (d : ℝ)) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hed_ge1 hexp_le1
      _ = Real.exp 1 * (d : ℝ) := Real.rpow_one _
  have hCα_le : C * (1 / (6 * (d : ℝ))) ≤ 1 / 2 := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    have he3 : Real.exp 1 < 3 := exp_one_bounds.2
    have h1 : C ≤ 3 * (d : ℝ) := le_trans hC_le (by nlinarith)
    calc
      C * (1 / (6 * (d : ℝ))) ≤ (3 * (d : ℝ)) * (1 / (6 * (d : ℝ))) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 1 / 2 := by field_simp [ne_of_gt hd_pos]; ring
  have hcf := vockingRec_closed_form hd (1 / (6 * (d : ℝ))) k
  have hnn : 0 ≤ C * (1 / (6 * (d : ℝ))) := by positivity
  have hv_nn : 0 ≤ vockingRec d (1 / (6 * (d : ℝ))) k := by
    have h1 : 0 ≤ C * vockingRec d (1 / (6 * (d : ℝ))) k := by
      rw [hcf]; exact pow_nonneg hnn _
    exact nonneg_of_mul_nonneg_right h1 (by linarith)
  calc
    vockingRec d (1 / (6 * (d : ℝ))) k ≤ C * vockingRec d (1 / (6 * (d : ℝ))) k := by nlinarith
    _ = (C * (1 / (6 * (d : ℝ)))) ^ (dBonacci d k) := hcf
    _ ≤ (1 / 2 : ℝ) ^ (dBonacci d k) := pow_le_pow_left₀ hnn hCα_le _

/-- **`Vöcking '03` Doubly-Exponential Horizon Bound (`vocking03_horizon_bound`):**
For every `d ≥ 2` and `n ≥ 3`, setting
`h := ⌈ln(ln n / ln 2) / (d ln φ_d)⌉ + 1`, we have
`h ≤ ln ln n / (d ln φ_d) + 3` and `vockingRec d (1 / (6 d)) (d * h) ≤ 1 / n`. -/
theorem vocking03_horizon_bound {d n : ℕ} (hd : 2 ≤ d) (hn : 3 ≤ n) :
    ∃ h : ℕ,
      (h : ℝ) ≤ Real.log (Real.log (n : ℝ)) / ((d : ℝ) * Real.log (phiD d)) + 3 ∧
      vockingRec d (1 / (6 * (d : ℝ))) (d * h) ≤ 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hφ_gt : (3 / 2 : ℝ) < phiD d := (phiD_spec hd).1
  have hlogφ_pos : 0 < Real.log (phiD d) := Real.log_pos (by linarith)
  have hdlogφ_pos : 0 < (d : ℝ) * Real.log (phiD d) := mul_pos (by positivity) hlogφ_pos
  have hlogn_gt1 : 1 < Real.log (n : ℝ) := by
    have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le exp_one_bounds.2 h3)
    rwa [Real.log_exp] at this
  have hlog2_lt1 : Real.log 2 < 1 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (by norm_num) (by linarith [exp_one_bounds.1])
  have hq_gt1 : 1 < Real.log (n : ℝ) / Real.log 2 := (one_lt_div hlog2_pos).mpr (by linarith)
  have hq_pos : 0 < Real.log (n : ℝ) / Real.log 2 := by linarith
  let h₀ : ℕ := Nat.ceil (Real.log (Real.log (n : ℝ) / Real.log 2) / ((d : ℝ) * Real.log (phiD d)))
  refine ⟨h₀ + 1, ?_, ?_⟩
  · have hh0_lt : (h₀ : ℝ) <
        Real.log (Real.log (n : ℝ) / Real.log 2) / ((d : ℝ) * Real.log (phiD d)) + 1 :=
      Nat.ceil_lt_add_one (le_of_lt (div_pos (Real.log_pos hq_gt1) hdlogφ_pos))
    have hdiv_log :
        Real.log (Real.log (n : ℝ) / Real.log 2) =
          Real.log (Real.log (n : ℝ)) - Real.log (Real.log 2) :=
      Real.log_div (by linarith) (ne_of_gt hlog2_pos)
    have hneg_le : -Real.log (Real.log 2) ≤ (d : ℝ) * Real.log (phiD d) := by
      have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; norm_num
        have hle2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ), exp_one_bounds.2]
        have := Real.log_le_log (Real.exp_pos _) hle2
        rwa [Real.log_exp] at this
      have h1 : Real.log (1 / 2 : ℝ) ≤ Real.log (Real.log 2) := Real.log_le_log (by norm_num) hlog2_ge
      rw [one_div, Real.log_inv] at h1
      have h2 : Real.log 2 ≤ Real.log (d : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hd)
      have h3 := (vocking_beats_abku_leading_const hd).2
      linarith
    have hfrac : -Real.log (Real.log 2) / ((d : ℝ) * Real.log (phiD d)) ≤ 1 :=
      (div_le_one hdlogφ_pos).mpr hneg_le
    push_cast
    rw [hdiv_log] at hh0_lt
    have hsplit :
        (Real.log (Real.log (n : ℝ)) - Real.log (Real.log 2)) / ((d : ℝ) * Real.log (phiD d)) =
          Real.log (Real.log (n : ℝ)) / ((d : ℝ) * Real.log (phiD d)) +
            (-Real.log (Real.log 2) / ((d : ℝ) * Real.log (phiD d))) := by ring
    linarith
  · have hh0_ge :
        Real.log (Real.log (n : ℝ) / Real.log 2) / ((d : ℝ) * Real.log (phiD d)) ≤ (h₀ : ℝ) :=
      Nat.le_ceil _
    have hφ_pow : Real.log (n : ℝ) / Real.log 2 ≤ (phiD d) ^ (d * h₀) := by
      have hmul :
          Real.log (Real.log (n : ℝ) / Real.log 2) ≤ ((d * h₀ : ℕ) : ℝ) * Real.log (phiD d) := by
        rw [Nat.cast_mul, mul_comm (d : ℝ), mul_assoc]
        have := (div_le_iff₀ hdlogφ_pos).mp hh0_ge
        linarith
      have hexp := Real.exp_le_exp.mpr hmul
      rw [Real.exp_log hq_pos, Real.exp_nat_mul, Real.exp_log (by linarith)] at hexp
      exact hexp
    have hdb_ge : Real.log (n : ℝ) / Real.log 2 ≤ (dBonacci d (d * (h₀ + 1)) : ℝ) := by
      have h1 := dBonacci_ge_phiD_pow hd (d * (h₀ + 1))
      have h2 : ((phiD d) ^ d)⁻¹ * (phiD d) ^ (d * (h₀ + 1)) = (phiD d) ^ (d * h₀) := by
        have hmul_idx : d * (h₀ + 1) = d + d * h₀ := by ring
        rw [hmul_idx, pow_add, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero d (by linarith)), one_mul]
      linarith
    have hpow2 : (n : ℝ) ≤ (2 : ℝ) ^ (dBonacci d (d * (h₀ + 1))) := by
      have hmul : Real.log (n : ℝ) ≤ (dBonacci d (d * (h₀ + 1)) : ℝ) * Real.log 2 :=
        (div_le_iff₀ hlog2_pos).mp hdb_ge
      have hexp := Real.exp_le_exp.mpr hmul
      rw [Real.exp_log hn_pos, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hexp
      exact hexp
    calc
      vockingRec d (1 / (6 * (d : ℝ))) (d * (h₀ + 1))
          ≤ (1 / 2 : ℝ) ^ (dBonacci d (d * (h₀ + 1))) := vockingRec_base_bound hd _
      _ = 1 / ((2 : ℝ) ^ (dBonacci d (d * (h₀ + 1)))) := by rw [one_div_pow]
      _ ≤ 1 / (n : ℝ) := one_div_le_one_div_of_le hn_pos hpow2

/-- Partitioned `Always-Go-Left` bin-load state with `d` groups of `m` bins each. -/
abbrev LeftState (d m : ℕ) := Fin d → Fin m → ℕ

/-- Pick the leftmost group `j : Fin d` minimizing `x j (c j)` (strict `<` required to move right;
ties always go left). -/
def alwaysGoLeftGroup {m : ℕ} :
    ∀ {d : ℕ}, 0 < d → LeftState d m → (Fin d → Fin m) → Fin d
  | 0, hd, _, _ => absurd hd (Nat.lt_irrefl 0)
  | 1, _, _, _ => 0
  | d + 2, _, x, c =>
      let prev := alwaysGoLeftGroup (Nat.succ_pos d) (fun r => x r.castSucc) (fun r => c r.castSucc)
      if x (Fin.last (d + 1)) (c (Fin.last (d + 1))) < x prev.castSucc (c prev.castSucc) then
        Fin.last (d + 1)
      else prev.castSucc

/-- `alwaysGoLeftGroup` achieves the minimum load across all `d` groups and breaks ties strictly to
the left. -/
theorem alwaysGoLeftGroup_spec {m : ℕ} :
    ∀ {d : ℕ} (hd : 0 < d) (x : LeftState d m) (c : Fin d → Fin m),
      let j := alwaysGoLeftGroup hd x c
      (∀ r : Fin d, r < j → x j (c j) < x r (c r)) ∧
      (∀ r : Fin d, j ≤ r → x j (c j) ≤ x r (c r))
  | 0, hd, _, _ => absurd hd (Nat.lt_irrefl 0)
  | 1, _, x, c => by
      dsimp only [alwaysGoLeftGroup]
      constructor
      · intro r hr; exfalso; fin_cases r; exact (lt_irrefl (0 : Fin 1)) hr
      · intro r _; fin_cases r; exact le_rfl
  | d + 2, _, x, c => by
      dsimp only [alwaysGoLeftGroup]
      set prev := alwaysGoLeftGroup (Nat.succ_pos d) (fun r => x r.castSucc) (fun r => c r.castSucc)
      have ih := alwaysGoLeftGroup_spec (Nat.succ_pos d) (fun r => x r.castSucc) (fun r => c r.castSucc)
      split_ifs with hlt
      · constructor
        · intro r hr
          revert hr
          refine Fin.lastCases ?_ ?_ r
          · intro hr; exact absurd hr (lt_irrefl _)
          · intro u _
            have hle : x prev.castSucc (c prev.castSucc) ≤ x u.castSucc (c u.castSucc) := by
              by_cases hu : u < prev
              · exact le_of_lt (ih.1 u hu)
              · exact ih.2 u (not_lt.mp hu)
            exact lt_of_lt_of_le hlt hle
        · intro r hr
          revert hr
          refine Fin.lastCases (fun _ => le_rfl) ?_ r
          intro u hr
          exact absurd hr (not_le.mpr (Fin.castSucc_lt_last u))
      · constructor
        · intro r hr
          revert hr
          refine Fin.lastCases ?_ ?_ r
          · intro hr; exact absurd hr (not_lt.mpr (Fin.le_last _))
          · intro u hr
            exact ih.1 u (Fin.castSucc_lt_castSucc_iff.mp hr)
        · intro r hr
          revert hr
          refine Fin.lastCases ?_ ?_ r
          · intro _; exact not_lt.mp hlt
          · intro u hr
            exact ih.2 u (Fin.castSucc_le_castSucc_iff.mp hr)

/-- **Exact `Vöcking '03` Asymmetric Height-Event Characterization (`alwaysGoLeft_height_iff`):**
A ball placed by `Always-Go-Left` lands in group `j` at pre-existing load `≥ i` (achieving height
`≥ i + 1` in group `j`) implies EVERY group strictly to the left (`r < j`) had sampled load
`≥ i + 1`, and EVERY group at or to the right (`j ≤ r`) had sampled load `≥ i`. -/
theorem alwaysGoLeft_height_imp {d m : ℕ} (hd : 0 < d) (x : LeftState d m)
    (c : Fin d → Fin m) (j : Fin d) (i : ℕ) :
    (alwaysGoLeftGroup hd x c = j ∧ i ≤ x j (c j)) →
      (∀ r : Fin d, r < j → i + 1 ≤ x r (c r)) ∧
      (∀ r : Fin d, j ≤ r → i ≤ x r (c r)) := by
  rintro ⟨hj, hload⟩
  have hsp := alwaysGoLeftGroup_spec hd x c
  rw [hj] at hsp
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · have hlt := hsp.1 r hr
    omega
  · exact le_trans hload (hsp.2 r hr)

/-- Number of bins in group `r` with load at least `k`. -/
def groupBinsAtLeast {d m : ℕ} (x : LeftState d m) (r : Fin d) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun b : Fin m => k ≤ x r b).card

/-- **Exact `Vöcking '03` One-Step Asymmetric Probability Upper Bound
(`alwaysGoLeft_group_prob_le`):**
Under independent uniform group choices `c : Fin d → Fin m`, the probability that a ball lands in
group `j` at height `≥ i + 1` is at most
`(∏_{r < j} α_{i+1, r}) · (∏_{r ≥ j} α_{i, r})`, where `α_{k, r} = groupBinsAtLeast x r k / m`. -/
theorem alwaysGoLeft_group_prob_le {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (x : LeftState d m) (j : Fin d) (i : ℕ) :
    unifProb (fun c : Fin d → Fin m => alwaysGoLeftGroup hd x c = j ∧ i ≤ x j (c j)) ≤
      ∏ r : Fin d,
        ((groupBinsAtLeast x r (if r < j then i + 1 else i) : ℝ) / (m : ℝ)) := by
  classical
  let S : Fin d → Finset (Fin m) := fun r =>
    Finset.univ.filter fun b : Fin m => (if r < j then i + 1 else i) ≤ x r b
  have hmono :
      unifProb (fun c : Fin d → Fin m => alwaysGoLeftGroup hd x c = j ∧ i ≤ x j (c j)) ≤
        unifProb (fun c : Fin d → Fin m => ∀ r : Fin d, c r ∈ S r) := by
    refine unifProb_mono fun c hc => ?_
    have himp := alwaysGoLeft_height_imp hd x c j i hc
    intro r
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hr : r < j
    · simp only [hr, ↓reduceIte]
      exact himp.1 r hr
    · simp only [hr, ↓reduceIte]
      exact himp.2 r (not_lt.mp hr)
  have hcard :
      (Finset.univ.filter fun c : Fin d → Fin m => ∀ r : Fin d, c r ∈ S r).card =
        ∏ r : Fin d, (S r).card := by
    have heq :
        (Finset.univ.filter fun c : Fin d → Fin m => ∀ r : Fin d, c r ∈ S r) =
          Fintype.piFinset S := by
      ext c; simp [Fintype.mem_piFinset]
    rw [heq, Fintype.card_piFinset]
  have hprob :
      unifProb (fun c : Fin d → Fin m => ∀ r : Fin d, c r ∈ S r) =
        ∏ r : Fin d, ((groupBinsAtLeast x r (if r < j then i + 1 else i) : ℝ) / (m : ℝ)) := by
    unfold unifProb groupBinsAtLeast
    rw [hcard]
    simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ, S]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast
    rfl
  have _ := hm
  exact le_trans hmono (le_of_eq hprob)

/-! ## Section 2: Exact `n = 4, m = 4` Finite Hierarchy & Zero-Overflow Ceiling -/

/-- **General Deterministic Distinct-Choice Ceiling (`distinct_d_choice_deterministic_ceiling`):**
Whenever `m ≤ d * k` and every sequential ball samples `d` pairwise distinct bins and places into
the least-loaded among them, **every** trajectory satisfies `maxLoad ≤ k` deterministically.
In particular, for `d = 2, k = 2, m = 4`, both `2-left` and symmetric without-replacement `d = 2`
satisfy `maxLoad ≤ 2` everywhere, hence `Pr[M ≥ 3] = 0`. -/
theorem distinct_d_choice_deterministic_ceiling {n d k : ℕ} (hd : 0 < d) (hk : 1 ≤ k) :
    ∀ {m : ℕ} (ω : Fin m → Fin d → Fin n),
      m ≤ d * k →
      (∀ t : Fin m, Function.Injective (ω t)) →
      maxLoad (runGreedyD hd ω) ≤ k
  | 0, _, _, _ => by
      simp [runGreedyD, runSeq, emptyAlloc, maxLoad]
  | m + 1, ω, hm, hinj => by
      set pref : Fin m → Fin d → Fin n := fun j => ω j.castSucc
      set xPrev := runGreedyD hd pref
      have ih : maxLoad xPrev ≤ k :=
        distinct_d_choice_deterministic_ceiling hd hk pref (by omega)
          (fun j => hinj j.castSucc)
      have htot : totalBalls xPrev = m := totalBalls_runGreedyD hd pref
      have hmk : k * numBinsAtLeast xPrev k ≤ m := by
        rw [← htot]; exact markov_layer_bound xPrev k
      have hlt_d : numBinsAtLeast xPrev k < d := by nlinarith
      -- Since `ω (Fin.last m)` injects `Fin d` into `Fin n`, its image has card `d > numBinsAtLeast xPrev k`.
      have hnot_all : ¬ ∀ j : Fin d, k ≤ xPrev (ω (Fin.last m) j) := by
        intro hall
        let img : Finset (Fin n) := Finset.univ.image (ω (Fin.last m))
        have hsub : img ⊆ Finset.univ.filter (fun b : Fin n => k ≤ xPrev b) := by
          intro b hb
          rcases Finset.mem_image.mp hb with ⟨j, _, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall j⟩
        have hcard_img : img.card = d := by
          rw [Finset.card_image_of_injective _ (hinj (Fin.last m)), Finset.card_univ, Fintype.card_fin]
        have hle : d ≤ numBinsAtLeast xPrev k := by
          rw [← hcard_img]; exact Finset.card_le_card hsub
        omega
      have hmin_lt : xPrev (minLoadBin xPrev hd (ω (Fin.last m))) < k := by
        by_contra hge
        exact hnot_all ((greedyD_placedHeight_ge_iff hd xPrev (ω (Fin.last m)) k).mp (not_lt.mp hge))
      change maxLoad (incBin xPrev (minLoadBin xPrev hd (ω (Fin.last m)))) ≤ k
      unfold maxLoad
      refine Finset.sup_le fun b _ => ?_
      unfold incBin
      by_cases hb : b = minLoadBin xPrev hd (ω (Fin.last m))
      · subst hb
        simp only [Function.update_self]
        omega
      · simp only [Function.update_of_ne hb]
        exact le_trans (Finset.le_sup (f := xPrev) (Finset.mem_univ b)) ih

/-- Exact rational uniform expectation over a finite sample space `Ω`. -/
def unifExpectQ {Ω : Type*} [Fintype Ω] (f : Ω → ℚ) : ℚ :=
  (∑ ω : Ω, f ω) / (Fintype.card Ω : ℚ)

/-- Exact rational uniform probability of a decidable event over a finite sample space `Ω`. -/
def unifProbQ {Ω : Type*} [Fintype Ω] (P : Ω → Prop) [DecidablePred P] : ℚ :=
  ((Finset.univ.filter P).card : ℚ) / (Fintype.card Ω : ℚ)

/-- Exact Markov backward value function over `ℚ` for `m` uniform transitions from `s`. -/
def backwardValQ {S C : Type*} [Fintype C] (step : S → C → S) (f : S → ℚ) : ℕ → S → ℚ
  | 0, s => f s
  | m + 1, s => (∑ c : C, backwardValQ step f m (step s c)) / (Fintype.card C : ℚ)

/-- Base case `backwardValQ step f 0 s = f s`. -/
theorem backwardValQ_zero {S C : Type*} [Fintype C] (step : S → C → S) (f : S → ℚ) (s : S) :
    backwardValQ step f 0 s = f s := rfl

/-- Single-step Bellman expansion for `backwardValQ`. -/
theorem backwardValQ_succ {S C : Type*} [Fintype C] (step : S → C → S) (f : S → ℚ)
    (m : ℕ) (s : S) :
    backwardValQ step f (m + 1) s =
      (∑ c : C, backwardValQ step f m (step s c)) / (Fintype.card C : ℚ) := rfl

/-- **Exact Product-Space Markov Backward Expectation Identity (`unifExpectQ_runSeq`):**
For any transition `step : S → C → S` on a nonempty finite choice space `C`, the exact rational
expectation of `f (runSeq step s₀ ω)` over all `|C|^m` product trajectories `ω : Fin m → C` equals
`backwardValQ step f m s₀`. -/
theorem unifExpectQ_runSeq {S C : Type*} [Fintype C] [Nonempty C]
    (step : S → C → S) (f : S → ℚ) :
    ∀ (m : ℕ) (s₀ : S),
      unifExpectQ (fun ω : Fin m → C => f (runSeq step s₀ ω)) = backwardValQ step f m s₀
  | 0, s₀ => by
      have : Unique (Fin 0 → C) := inferInstance
      simp [unifExpectQ, backwardValQ, runSeq]
  | m + 1, s₀ => by
      -- Split `Fin (m + 1) → C` by first choice `c₀ = ω 0` and tail `Fin m → C`!
      let e : (Fin (m + 1) → C) ≃ C × (Fin m → C) :=
        { toFun := fun ω => (ω 0, fun j => ω j.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun ω => by
            funext j; refine Fin.cases ?_ ?_ j <;> simp
          right_inv := fun ⟨c, tl⟩ => by ext <;> simp }
      have hrun_cons :
          ∀ (k : ℕ) (s : S) (c : C) (tl : Fin k → C),
            runSeq step s (Fin.cons c tl) = runSeq step (step s c) tl := by
        intro k
        induction k with
        | zero =>
            intro s c tl
            simp [runSeq]
        | succ k ihk =>
            intro s c tl
            change step (runSeq step s fun j : Fin (k + 1) =>
                Fin.cons (α := fun _ => C) c tl j.castSucc)
                (Fin.cons (α := fun _ => C) c tl (Fin.last (k + 1))) =
              step (runSeq step (step s c) fun j : Fin k => tl j.castSucc) (tl (Fin.last k))
            have hcast :
                (fun j : Fin (k + 1) => Fin.cons (α := fun _ => C) c tl j.castSucc) =
                  Fin.cons (α := fun _ => C) c (fun j : Fin k => tl j.castSucc) := by
              funext j
              cases j using Fin.cases with
              | zero => simp
              | succ i => simp [Fin.castSucc_succ]
            have hlast : Fin.cons (α := fun _ => C) c tl (Fin.last (k + 1)) = tl (Fin.last k) := by
              rw [← Fin.succ_last, Fin.cons_succ]
            rw [hcast, hlast, ihk]
      unfold unifExpectQ
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      have hcard :
          (Fintype.card (Fin (m + 1) → C) : ℚ) =
            (Fintype.card C : ℚ) * (Fintype.card (Fin m → C) : ℚ) := by
        simp [Fintype.card_pi, pow_succ']
      rw [hcard, mul_comm, ← div_div, Finset.sum_div]
      rw [backwardValQ_succ]
      congr 1
      refine Finset.sum_congr rfl fun c _ => ?_
      have hinner :
          (∑ tl : Fin m → C, f (runSeq step s₀ (e.symm (c, tl)))) /
              (Fintype.card (Fin m → C) : ℚ) =
            unifExpectQ (fun tl : Fin m → C => f (runSeq step (step s₀ c) tl)) := by
        unfold unifExpectQ
        congr 1
        refine Finset.sum_congr rfl fun tl _ => ?_
        change f (runSeq step s₀ (Fin.cons c tl)) = f (runSeq step (step s₀ c) tl)
        rw [hrun_cons]
      rw [hinner, unifExpectQ_runSeq step f m (step s₀ c)]

/-- Equivariance of `backwardValQ` under any state bijection `g : S → S` commuting with uniform
choices via a choice permutation `e : C ≃ C`. -/
theorem backwardValQ_equivariant {S C : Type*} [Fintype C]
    (step : S → C → S) (f : S → ℚ) (G : Type*) (act : G → S → S)
    (hf : ∀ γ s, f (act γ s) = f s)
    (hstep : ∀ γ s, ∃ e : C ≃ C, ∀ c, step (act γ s) (e c) = act γ (step s c)) :
    ∀ (m : ℕ) (γ : G) (s : S), backwardValQ step f m (act γ s) = backwardValQ step f m s
  | 0, γ, s => hf γ s
  | m + 1, γ, s => by
      dsimp only [backwardValQ]
      obtain ⟨e, he⟩ := hstep γ s
      congr 1
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [he c, backwardValQ_equivariant step f G act hf hstep m γ (step s c)]

/-- `n = 4` `d = 1` single-choice step. -/
def step4D1 (x : AllocState 4) (c : Fin 4) : AllocState 4 := incBin x c

/-- `n = 4` `d = 2` with-replacement choice step (tie-breaking toward first bin). -/
def step4D2Repl (x : AllocState 4) (c : Fin 4 × Fin 4) : AllocState 4 :=
  if x c.1 ≤ x c.2 then incBin x c.1 else incBin x c.2

/-- Without-replacement ordered distinct pairs in `Fin 4`. -/
abbrev DistinctPair4 := {p : Fin 4 × Fin 4 // p.1 ≠ p.2}

/-- `n = 4` `d = 2` without-replacement choice step. -/
def step4D2NoRepl (x : AllocState 4) (c : DistinctPair4) : AllocState 4 :=
  if x c.1.1 ≤ x c.1.2 then incBin x c.1.1 else incBin x c.1.2

/-- `n = 4` `2-left` (`Always-Go-Left`) step: group `0 = {0, 1}`, group `1 = {2, 3}`, breaking ties
strictly to the left group `{0, 1}`. -/
def step4TwoLeft (x : AllocState 4) (c : Fin 2 × Fin 2) : AllocState 4 :=
  let bL : Fin 4 := ⟨c.1.1, by omega⟩
  let bR : Fin 4 := ⟨c.2.1 + 2, by omega⟩
  if x bL ≤ x bR then incBin x bL else incBin x bR

/-- `n = 4` partitioned `2-left` step with symmetric/random tie-breaking (`Bool` coin flip). -/
def step4TwoLeftRand (x : AllocState 4) (c : Fin 2 × Fin 2 × Bool) : AllocState 4 :=
  let bL : Fin 4 := ⟨c.1.1, by omega⟩
  let bR : Fin 4 := ⟨c.2.1.1 + 2, by omega⟩
  if x bL < x bR then incBin x bL
  else if x bR < x bL then incBin x bR
  else if c.2.2 then incBin x bL else incBin x bR

/-- Helper constructor for a `4`-bin load state `![a, b, c, d]`. -/
def st4 (a b c d : ℕ) : AllocState 4
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨3, _⟩ => d

/-- Exact maximum load of `st4 a b c d`. -/
theorem maxLoad_st4 (a b c d : ℕ) : maxLoad (st4 a b c d) = max (max (max a b) c) d := by
  unfold maxLoad
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp [st4, le_max_iff]
  · simp only [max_le_iff]
    exact ⟨⟨⟨Finset.le_sup (f := st4 a b c d) (Finset.mem_univ (0 : Fin 4)),
      Finset.le_sup (f := st4 a b c d) (Finset.mem_univ (1 : Fin 4))⟩,
      Finset.le_sup (f := st4 a b c d) (Finset.mem_univ (2 : Fin 4))⟩,
      Finset.le_sup (f := st4 a b c d) (Finset.mem_univ (3 : Fin 4))⟩

/-- Explicit `d = 2` reduction of `minLoadBin`: selects `c 0` when `x (c 0) ≤ x (c 1)`, else `c 1`. -/
theorem minLoadBin_two {n : ℕ} (x : AllocState n) (c : Fin 2 → Fin n) :
    minLoadBin x (by norm_num : 0 < 2) c = if x (c 0) ≤ x (c 1) then c 0 else c 1 := by
  change (if x (c 1) < x (c 0) then c 1 else c 0) = _
  by_cases h : x (c 0) ≤ x (c 1)
  · simp [h, not_lt.mpr h]
  · simp [h, lt_of_not_ge h]

/-- Indicator `ℚ` function for the event `3 ≤ maxLoad x`. -/
def indGe3Q (x : AllocState 4) : ℚ := if 3 ≤ maxLoad x then 1 else 0

/-- Rational maximum load function on `AllocState 4`. -/
def maxLoadQ (x : AllocState 4) : ℚ := (maxLoad x : ℚ)

/-- Permuting bin indices preserves `maxLoad`. -/
theorem maxLoad_comp_perm {n : ℕ} (x : AllocState n) (σ : Equiv.Perm (Fin n)) :
    maxLoad (fun i => x (σ i)) = maxLoad x := by
  unfold maxLoad
  apply le_antisymm
  · refine Finset.sup_le fun i _ => Finset.le_sup (f := x) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun j _ => ?_
    have h := Finset.le_sup (f := fun i => x (σ i)) (Finset.mem_univ (σ.symm j))
    simpa using h

/-- Permuting bin indices commutes with `incBin`. -/
theorem incBin_comp_perm {n : ℕ} (x : AllocState n) (σ : Equiv.Perm (Fin n)) (b : Fin n) :
    incBin (fun i => x (σ i)) (σ.symm b) = fun i => incBin x b (σ i) := by
  funext i
  unfold incBin
  by_cases h : i = σ.symm b
  · subst h; simp
  · have h2 : σ i ≠ b := fun heq => h (by rw [← heq]; simp)
    simp [Function.update_of_ne h, Function.update_of_ne h2]

/-- Permutation invariance of `backwardValQ` for `step4D1`. -/
theorem backwardValQ_d1_perm (f : AllocState 4 → ℚ)
    (hf : ∀ (σ : Equiv.Perm (Fin 4)) x, f (fun i => x (σ i)) = f x)
    (m : ℕ) (σ : Equiv.Perm (Fin 4)) (x : AllocState 4) :
    backwardValQ step4D1 f m (fun i => x (σ i)) = backwardValQ step4D1 f m x := by
  refine backwardValQ_equivariant step4D1 f (Equiv.Perm (Fin 4))
    (fun σ s i => s (σ i)) hf (fun σ s => ⟨σ.symm, fun c => ?_⟩) m σ x
  exact incBin_comp_perm s σ c

/-- Permutation invariance of `backwardValQ` for `step4D2Repl`. -/
theorem backwardValQ_d2Repl_perm (f : AllocState 4 → ℚ)
    (hf : ∀ (σ : Equiv.Perm (Fin 4)) x, f (fun i => x (σ i)) = f x)
    (m : ℕ) (σ : Equiv.Perm (Fin 4)) (x : AllocState 4) :
    backwardValQ step4D2Repl f m (fun i => x (σ i)) = backwardValQ step4D2Repl f m x := by
  refine backwardValQ_equivariant step4D2Repl f (Equiv.Perm (Fin 4))
    (fun σ s i => s (σ i)) hf
    (fun σ s => ⟨Equiv.prodCongr σ.symm σ.symm, fun ⟨a, b⟩ => ?_⟩) m σ x
  simp only [step4D2Repl, Equiv.prodCongr_apply, Prod.map_apply, Equiv.apply_symm_apply]
  split_ifs <;> exact incBin_comp_perm s σ _

/-- Permutation invariance of `backwardValQ` for `step4D2NoRepl`. -/
theorem backwardValQ_d2NoRepl_perm (f : AllocState 4 → ℚ)
    (hf : ∀ (σ : Equiv.Perm (Fin 4)) x, f (fun i => x (σ i)) = f x)
    (m : ℕ) (σ : Equiv.Perm (Fin 4)) (x : AllocState 4) :
    backwardValQ step4D2NoRepl f m (fun i => x (σ i)) = backwardValQ step4D2NoRepl f m x := by
  refine backwardValQ_equivariant step4D2NoRepl f (Equiv.Perm (Fin 4))
    (fun σ s i => s (σ i)) hf (fun σ s => ?_) m σ x
  let e : DistinctPair4 ≃ DistinctPair4 :=
    { toFun := fun p => ⟨(σ.symm p.1.1, σ.symm p.1.2), fun h => p.2 (σ.symm.injective h)⟩
      invFun := fun p => ⟨(σ p.1.1, σ p.1.2), fun h => p.2 (σ.injective h)⟩
      left_inv := fun ⟨⟨a, b⟩, _⟩ => by ext <;> simp
      right_inv := fun ⟨⟨a, b⟩, _⟩ => by ext <;> simp }
  refine ⟨e, fun c => ?_⟩
  simp only [step4D2NoRepl, e, Equiv.coe_fn_mk, Equiv.apply_symm_apply]
  split_ifs <;> exact incBin_comp_perm s σ _

/-- Helper: `step4D1` exact `n = 4, m = 4` values `𝔼[M] = 17/8` and `Pr[M ≥ 3] = 13/64`. -/
theorem exact_n4_m4_d1 :
    unifExpectQ (fun ω : Fin 4 → Fin 4 => maxLoadQ (runSeq step4D1 (emptyAlloc 4) ω)) = 17 / 8 ∧
    unifProbQ (fun ω : Fin 4 → Fin 4 => 3 ≤ maxLoad (runSeq step4D1 (emptyAlloc 4) ω)) = 13 / 64 := by
  have hprob_eq :
      unifProbQ (fun ω : Fin 4 → Fin 4 => 3 ≤ maxLoad (runSeq step4D1 (emptyAlloc 4) ω)) =
        unifExpectQ (fun ω : Fin 4 → Fin 4 => indGe3Q (runSeq step4D1 (emptyAlloc 4) ω)) := by
    unfold unifProbQ unifExpectQ indGe3Q
    simp [Finset.sum_boole]
  rw [hprob_eq, unifExpectQ_runSeq, unifExpectQ_runSeq]
  -- Evaluate `backwardValQ step4D1` directly (only `4^4 = 256` states, instant via `Fin.sum_univ_four`!)
  -- Even faster via permutation invariance at the 7 canonical profiles!
  have hpermM : ∀ m (σ : Equiv.Perm (Fin 4)) x,
      backwardValQ step4D1 maxLoadQ m (fun i => x (σ i)) = backwardValQ step4D1 maxLoadQ m x :=
    backwardValQ_d1_perm maxLoadQ (fun σ x => by simp [maxLoadQ, maxLoad_comp_perm])
  have hpermP : ∀ m (σ : Equiv.Perm (Fin 4)) x,
      backwardValQ step4D1 indGe3Q m (fun i => x (σ i)) = backwardValQ step4D1 indGe3Q m x :=
    backwardValQ_d1_perm indGe3Q (fun σ x => by simp [indGe3Q, maxLoad_comp_perm])
  have hst0 : emptyAlloc 4 = st4 0 0 0 0 := by funext i; fin_cases i <;> rfl
  rw [hst0]
  -- Helper swaps
  have hswap01 : ∀ a b c d, (fun i => st4 a b c d (Equiv.swap (0 : Fin 4) 1 i)) = st4 b a c d := by
    intro a b c d; funext i; fin_cases i <;> rfl
  have hswap02 : ∀ a b c d, (fun i => st4 a b c d (Equiv.swap (0 : Fin 4) 2 i)) = st4 c b a d := by
    intro a b c d; funext i; fin_cases i <;> rfl
  have hswap03 : ∀ a b c d, (fun i => st4 a b c d (Equiv.swap (0 : Fin 4) 3 i)) = st4 d b c a := by
    intro a b c d; funext i; fin_cases i <;> rfl
  have hswap12 : ∀ a b c d, (fun i => st4 a b c d (Equiv.swap (1 : Fin 4) 2 i)) = st4 a c b d := by
    intro a b c d; funext i; fin_cases i <;> rfl
  have hswap13 : ∀ a b c d, (fun i => st4 a b c d (Equiv.swap (1 : Fin 4) 3 i)) = st4 a d c b := by
    intro a b c d; funext i; fin_cases i <;> rfl
  have hswap23 : ∀ a b c d, (fun i => st4 a b c d (Equiv.swap (2 : Fin 4) 3 i)) = st4 a b d c := by
    intro a b c d; funext i; fin_cases i <;> rfl
  have hinc0 : ∀ a b c d, step4D1 (st4 a b c d) 0 = st4 (a + 1) b c d := by
    intro a b c d; funext i; fin_cases i <;> rfl
  have hinc1 : ∀ a b c d, step4D1 (st4 a b c d) 1 = st4 a (b + 1) c d := by
    intro a b c d; funext i; fin_cases i <;> rfl
  have hinc2 : ∀ a b c d, step4D1 (st4 a b c d) 2 = st4 a b (c + 1) d := by
    intro a b c d; funext i; fin_cases i <;> rfl
  have hinc3 : ∀ a b c d, step4D1 (st4 a b c d) 3 = st4 a b c (d + 1) := by
    intro a b c d; funext i; fin_cases i <;> rfl
  constructor
  · -- Part 1: `𝔼[M] = 17/8`
    have v1_3000 : backwardValQ step4D1 maxLoadQ 1 (st4 3 0 0 0) = 13 / 4 := by
      rw [backwardValQ_succ]
      simp only [backwardValQ_zero, Fin.sum_univ_four, Fintype.card_fin, hinc0, hinc1, hinc2, hinc3,
        maxLoadQ, maxLoad_st4]; norm_num
    have v1_2100 : backwardValQ step4D1 maxLoadQ 1 (st4 2 1 0 0) = 9 / 4 := by
      rw [backwardValQ_succ]
      simp only [backwardValQ_zero, Fin.sum_univ_four, Fintype.card_fin, hinc0, hinc1, hinc2, hinc3,
        maxLoadQ, maxLoad_st4]; norm_num
    have v1_1110 : backwardValQ step4D1 maxLoadQ 1 (st4 1 1 1 0) = 7 / 4 := by
      rw [backwardValQ_succ]
      simp only [backwardValQ_zero, Fin.sum_univ_four, Fintype.card_fin, hinc0, hinc1, hinc2, hinc3,
        maxLoadQ, maxLoad_st4]; norm_num
    have v2_2000 : backwardValQ step4D1 maxLoadQ 2 (st4 2 0 0 0) = 5 / 2 := by
      rw [backwardValQ_succ]
      simp only [Fin.sum_univ_four, Fintype.card_fin, hinc0, hinc1, hinc2, hinc3]
      have e2 : backwardValQ step4D1 maxLoadQ 1 (st4 2 0 1 0) = 9 / 4 := by
        rw [← hswap12 2 1 0 0, hpermM, v1_2100]
      have e3 : backwardValQ step4D1 maxLoadQ 1 (st4 2 0 0 1) = 9 / 4 := by
        rw [← hswap13 2 1 0 0, hpermM, v1_2100]
      rw [v1_3000, v1_2100, e2, e3]; norm_num
    have v2_1100 : backwardValQ step4D1 maxLoadQ 2 (st4 1 1 0 0) = 2 := by
      rw [backwardValQ_succ]
      simp only [Fin.sum_univ_four, Fintype.card_fin, hinc0, hinc1, hinc2, hinc3]
      have e1 : backwardValQ step4D1 maxLoadQ 1 (st4 1 2 0 0) = 9 / 4 := by
        rw [← hswap01 2 1 0 0, hpermM, v1_2100]
      have e3 : backwardValQ step4D1 maxLoadQ 1 (st4 1 1 0 1) = 7 / 4 := by
        rw [← hswap23 1 1 1 0, hpermM, v1_1110]
      rw [v1_2100, e1, v1_1110, e3]; norm_num
    have v3_1000 : backwardValQ step4D1 maxLoadQ 3 (st4 1 0 0 0) = 17 / 8 := by
      rw [backwardValQ_succ]
      simp only [Fin.sum_univ_four, Fintype.card_fin, hinc0, hinc1, hinc2, hinc3]
      have e2 : backwardValQ step4D1 maxLoadQ 2 (st4 1 0 1 0) = 2 := by
        rw [← hswap12 1 1 0 0, hpermM, v2_1100]
      have e3 : backwardValQ step4D1 maxLoadQ 2 (st4 1 0 0 1) = 2 := by
        rw [← hswap13 1 1 0 0, hpermM, v2_1100]
      rw [v2_2000, v2_1100, e2, e3]; norm_num
    rw [backwardValQ_succ]
    simp only [Fin.sum_univ_four, Fintype.card_fin, hinc0, hinc1, hinc2, hinc3]
    have e1 : backwardValQ step4D1 maxLoadQ 3 (st4 0 1 0 0) = 17 / 8 := by
      rw [← hswap01 1 0 0 0, hpermM, v3_1000]
    have e2 : backwardValQ step4D1 maxLoadQ 3 (st4 0 0 1 0) = 17 / 8 := by
      rw [← hswap02 1 0 0 0, hpermM, v3_1000]
    have e3 : backwardValQ step4D1 maxLoadQ 3 (st4 0 0 0 1) = 17 / 8 := by
      rw [← hswap03 1 0 0 0, hpermM, v3_1000]
    rw [v3_1000, e1, e2, e3]; norm_num
  · -- Part 2: `Pr[M ≥ 3] = 13/64`
    have v1_3000 : backwardValQ step4D1 indGe3Q 1 (st4 3 0 0 0) = 1 := by
      rw [backwardValQ_succ]
      simp only [backwardValQ_zero, Fin.sum_univ_four, Fintype.card_fin, hinc0, hinc1, hinc2, hinc3,
        indGe3Q, maxLoad_st4]; norm_num
    have v1_2100 : backwardValQ step4D1 indGe3Q 1 (st4 2 1 0 0) = 1 / 4 := by
      rw [backwardValQ_succ]
      simp only [backwardValQ_zero, Fin.sum_univ_four, Fintype.card_fin, hinc0, hinc1, hinc2, hinc3,
        indGe3Q, maxLoad_st4]; norm_num
    have v1_1110 : backwardValQ step4D1 indGe3Q 1 (st4 1 1 1 0) = 0 := by
      rw [backwardValQ_succ]
      simp only [backwardValQ_zero, Fin.sum_univ_four, Fintype.card_fin, hinc0, hinc1, hinc2, hinc3,
        indGe3Q, maxLoad_st4]; norm_num
    have v2_2000 : backwardValQ step4D1 indGe3Q 2 (st4 2 0 0 0) = 7 / 16 := by
      rw [backwardValQ_succ]
      simp only [Fin.sum_univ_four, Fintype.card_fin, hinc0, hinc1, hinc2, hinc3]
      have e2 : backwardValQ step4D1 indGe3Q 1 (st4 2 0 1 0) = 1 / 4 := by
        rw [← hswap12 2 1 0 0, hpermP, v1_2100]
      have e3 : backwardValQ step4D1 indGe3Q 1 (st4 2 0 0 1) = 1 / 4 := by
        rw [← hswap13 2 1 0 0, hpermP, v1_2100]
      rw [v1_3000, v1_2100, e2, e3]; norm_num
    have v2_1100 : backwardValQ step4D1 indGe3Q 2 (st4 1 1 0 0) = 1 / 8 := by
      rw [backwardValQ_succ]
      simp only [Fin.sum_univ_four, Fintype.card_fin, hinc0, hinc1, hinc2, hinc3]
      have e1 : backwardValQ step4D1 indGe3Q 1 (st4 1 2 0 0) = 1 / 4 := by
        rw [← hswap01 2 1 0 0, hpermP, v1_2100]
      have e3 : backwardValQ step4D1 indGe3Q 1 (st4 1 1 0 1) = 0 := by
        rw [← hswap23 1 1 1 0, hpermP, v1_1110]
      rw [v1_2100, e1, v1_1110, e3]; norm_num
    have v3_1000 : backwardValQ step4D1 indGe3Q 3 (st4 1 0 0 0) = 13 / 64 := by
      rw [backwardValQ_succ]
      simp only [Fin.sum_univ_four, Fintype.card_fin, hinc0, hinc1, hinc2, hinc3]
      have e2 : backwardValQ step4D1 indGe3Q 2 (st4 1 0 1 0) = 1 / 8 := by
        rw [← hswap12 1 1 0 0, hpermP, v2_1100]
      have e3 : backwardValQ step4D1 indGe3Q 2 (st4 1 0 0 1) = 1 / 8 := by
        rw [← hswap13 1 1 0 0, hpermP, v2_1100]
      rw [v2_2000, v2_1100, e2, e3]; norm_num
    rw [backwardValQ_succ]
    simp only [Fin.sum_univ_four, Fintype.card_fin, hinc0, hinc1, hinc2, hinc3]
    have e1 : backwardValQ step4D1 indGe3Q 3 (st4 0 1 0 0) = 13 / 64 := by
      rw [← hswap01 1 0 0 0, hpermP, v3_1000]
    have e2 : backwardValQ step4D1 indGe3Q 3 (st4 0 0 1 0) = 13 / 64 := by
      rw [← hswap02 1 0 0 0, hpermP, v3_1000]
    have e3 : backwardValQ step4D1 indGe3Q 3 (st4 0 0 0 1) = 13 / 64 := by
      rw [← hswap03 1 0 0 0, hpermP, v3_1000]
    rw [v3_1000, e1, e2, e3]; norm_num

/-- Helper: `step4D2Repl` exact `n = 4, m = 4` values `𝔼[M] = 439/256` and `Pr[M ≥ 3] = 91/4096`
over all `16^4 = 65,536` trajectories. -/
theorem exact_n4_m4_d2_with_repl :
    unifExpectQ (fun ω : Fin 4 → Fin 4 × Fin 4 =>
      maxLoadQ (runSeq step4D2Repl (emptyAlloc 4) ω)) = 439 / 256 ∧
    unifProbQ (fun ω : Fin 4 → Fin 4 × Fin 4 =>
      3 ≤ maxLoad (runSeq step4D2Repl (emptyAlloc 4) ω)) = 91 / 4096 := by
  have hprob_eq :
      unifProbQ (fun ω : Fin 4 → Fin 4 × Fin 4 =>
          3 ≤ maxLoad (runSeq step4D2Repl (emptyAlloc 4) ω)) =
        unifExpectQ (fun ω : Fin 4 → Fin 4 × Fin 4 =>
          indGe3Q (runSeq step4D2Repl (emptyAlloc 4) ω)) := by
    unfold unifProbQ unifExpectQ indGe3Q
    simp [Finset.sum_boole]
  rw [hprob_eq, unifExpectQ_runSeq, unifExpectQ_runSeq]
  have hst0 : emptyAlloc 4 = st4 0 0 0 0 := by funext i; fin_cases i <;> rfl
  rw [hst0]
  have hpermM : ∀ m (σ : Equiv.Perm (Fin 4)) x,
      backwardValQ step4D2Repl maxLoadQ m (fun i => x (σ i)) =
        backwardValQ step4D2Repl maxLoadQ m x :=
    backwardValQ_d2Repl_perm maxLoadQ (fun σ x => by simp [maxLoadQ, maxLoad_comp_perm])
  have hpermP : ∀ m (σ : Equiv.Perm (Fin 4)) x,
      backwardValQ step4D2Repl indGe3Q m (fun i => x (σ i)) =
        backwardValQ step4D2Repl indGe3Q m x :=
    backwardValQ_d2Repl_perm indGe3Q (fun σ x => by simp [indGe3Q, maxLoad_comp_perm])
  -- Express one `step4D2Repl` step for sorted `st4 a b c d` in terms of `incBin` counts!
  have hstep_sum : ∀ (g : AllocState 4 → ℚ) (x : AllocState 4),
      (∑ c : Fin 4 × Fin 4, g (step4D2Repl x c)) =
        ∑ i : Fin 4, ∑ j : Fin 4, g (if x i ≤ x j then incBin x i else incBin x j) := by
    intro g x; rw [Fintype.sum_prod_type]; rfl
  have hcard16 : (Fintype.card (Fin 4 × Fin 4) : ℚ) = 16 := by norm_num
  have hinc0 : ∀ a b c d, incBin (st4 a b c d) 0 = st4 (a + 1) b c d := by
    intro a b c d; funext i; fin_cases i <;> rfl
  have hinc1 : ∀ a b c d, incBin (st4 a b c d) 1 = st4 a (b + 1) c d := by
    intro a b c d; funext i; fin_cases i <;> rfl
  have hinc2 : ∀ a b c d, incBin (st4 a b c d) 2 = st4 a b (c + 1) d := by
    intro a b c d; funext i; fin_cases i <;> rfl
  have hinc3 : ∀ a b c d, incBin (st4 a b c d) 3 = st4 a b c (d + 1) := by
    intro a b c d; funext i; fin_cases i <;> rfl
  have hswap01 : ∀ a b c d, (fun i => st4 a b c d (Equiv.swap (0 : Fin 4) 1 i)) = st4 b a c d := by
    intro a b c d; funext i; fin_cases i <;> rfl
  have hswap02 : ∀ a b c d, (fun i => st4 a b c d (Equiv.swap (0 : Fin 4) 2 i)) = st4 c b a d := by
    intro a b c d; funext i; fin_cases i <;> rfl
  have hswap03 : ∀ a b c d, (fun i => st4 a b c d (Equiv.swap (0 : Fin 4) 3 i)) = st4 d b c a := by
    intro a b c d; funext i; fin_cases i <;> rfl
  have hswap12 : ∀ a b c d, (fun i => st4 a b c d (Equiv.swap (1 : Fin 4) 2 i)) = st4 a c b d := by
    intro a b c d; funext i; fin_cases i <;> rfl
  have hswap13 : ∀ a b c d, (fun i => st4 a b c d (Equiv.swap (1 : Fin 4) 3 i)) = st4 a d c b := by
    intro a b c d; funext i; fin_cases i <;> rfl
  have hswap23 : ∀ a b c d, (fun i => st4 a b c d (Equiv.swap (2 : Fin 4) 3 i)) = st4 a b d c := by
    intro a b c d; funext i; fin_cases i <;> rfl
  constructor
  · -- Part 1: `𝔼[M] = 439/256`
    have v1_3000 : backwardValQ step4D2Repl maxLoadQ 1 (st4 3 0 0 0) = 49 / 16 := by
      rw [backwardValQ_succ, hcard16, hstep_sum]
      simp only [backwardValQ_zero, Fin.sum_univ_four, st4, hinc0, hinc1, hinc2, hinc3, maxLoadQ]
      norm_num [maxLoad_st4]
    have v1_2100 : backwardValQ step4D2Repl maxLoadQ 1 (st4 2 1 0 0) = 33 / 16 := by
      rw [backwardValQ_succ, hcard16, hstep_sum]
      simp only [backwardValQ_zero, Fin.sum_univ_four, st4, hinc0, hinc1, hinc2, hinc3, maxLoadQ]
      norm_num [maxLoad_st4]
    have v1_1110 : backwardValQ step4D2Repl maxLoadQ 1 (st4 1 1 1 0) = 25 / 16 := by
      rw [backwardValQ_succ, hcard16, hstep_sum]
      simp only [backwardValQ_zero, Fin.sum_univ_four, st4, hinc0, hinc1, hinc2, hinc3, maxLoadQ]
      norm_num [maxLoad_st4]
    have v2_2000 : backwardValQ step4D2Repl maxLoadQ 2 (st4 2 0 0 0) = 17 / 8 := by
      rw [backwardValQ_succ, hcard16, hstep_sum]
      simp only [Fin.sum_univ_four, st4, hinc0, hinc1, hinc2, hinc3]
      have e2 : backwardValQ step4D2Repl maxLoadQ 1 (st4 2 0 1 0) = 33 / 16 := by
        rw [← hswap12 2 1 0 0, hpermM, v1_2100]
      have e3 : backwardValQ step4D2Repl maxLoadQ 1 (st4 2 0 0 1) = 33 / 16 := by
        rw [← hswap13 2 1 0 0, hpermM, v1_2100]
      norm_num [v1_3000, v1_2100, e2, e3]
    have v2_1100 : backwardValQ step4D2Repl maxLoadQ 2 (st4 1 1 0 0) = 27 / 16 := by
      rw [backwardValQ_succ, hcard16, hstep_sum]
      simp only [Fin.sum_univ_four, st4, hinc0, hinc1, hinc2, hinc3]
      have e1 : backwardValQ step4D2Repl maxLoadQ 1 (st4 1 2 0 0) = 33 / 16 := by
        rw [← hswap01 2 1 0 0, hpermM, v1_2100]
      have e3 : backwardValQ step4D2Repl maxLoadQ 1 (st4 1 1 0 1) = 25 / 16 := by
        rw [← hswap23 1 1 1 0, hpermM, v1_1110]
      norm_num [v1_2100, e1, v1_1110, e3]
    have v3_1000 : backwardValQ step4D2Repl maxLoadQ 3 (st4 1 0 0 0) = 439 / 256 := by
      rw [backwardValQ_succ, hcard16, hstep_sum]
      simp only [Fin.sum_univ_four, st4, hinc0, hinc1, hinc2, hinc3]
      have e2 : backwardValQ step4D2Repl maxLoadQ 2 (st4 1 0 1 0) = 27 / 16 := by
        rw [← hswap12 1 1 0 0, hpermM, v2_1100]
      have e3 : backwardValQ step4D2Repl maxLoadQ 2 (st4 1 0 0 1) = 27 / 16 := by
        rw [← hswap13 1 1 0 0, hpermM, v2_1100]
      norm_num [v2_2000, v2_1100, e2, e3]
    rw [backwardValQ_succ, hcard16, hstep_sum]
    simp only [Fin.sum_univ_four, st4, hinc0, hinc1, hinc2, hinc3]
    have e1 : backwardValQ step4D2Repl maxLoadQ 3 (st4 0 1 0 0) = 439 / 256 := by
      rw [← hswap01 1 0 0 0, hpermM, v3_1000]
    have e2 : backwardValQ step4D2Repl maxLoadQ 3 (st4 0 0 1 0) = 439 / 256 := by
      rw [← hswap02 1 0 0 0, hpermM, v3_1000]
    have e3 : backwardValQ step4D2Repl maxLoadQ 3 (st4 0 0 0 1) = 439 / 256 := by
      rw [← hswap03 1 0 0 0, hpermM, v3_1000]
    norm_num [v3_1000, e1, e2, e3]
  · -- Part 2: `Pr[M ≥ 3] = 91/4096`
    have v1_3000 : backwardValQ step4D2Repl indGe3Q 1 (st4 3 0 0 0) = 1 := by
      rw [backwardValQ_succ, hcard16, hstep_sum]
      simp only [backwardValQ_zero, Fin.sum_univ_four, st4, hinc0, hinc1, hinc2, hinc3, indGe3Q]
      norm_num [maxLoad_st4]
    have v1_2100 : backwardValQ step4D2Repl indGe3Q 1 (st4 2 1 0 0) = 1 / 16 := by
      rw [backwardValQ_succ, hcard16, hstep_sum]
      simp only [backwardValQ_zero, Fin.sum_univ_four, st4, hinc0, hinc1, hinc2, hinc3, indGe3Q]
      norm_num [maxLoad_st4]
    have v1_1110 : backwardValQ step4D2Repl indGe3Q 1 (st4 1 1 1 0) = 0 := by
      rw [backwardValQ_succ, hcard16, hstep_sum]
      simp only [backwardValQ_zero, Fin.sum_univ_four, st4, hinc0, hinc1, hinc2, hinc3, indGe3Q]
      norm_num [maxLoad_st4]
    have v2_2000 : backwardValQ step4D2Repl indGe3Q 2 (st4 2 0 0 0) = 31 / 256 := by
      rw [backwardValQ_succ, hcard16, hstep_sum]
      simp only [Fin.sum_univ_four, st4, hinc0, hinc1, hinc2, hinc3]
      have e2 : backwardValQ step4D2Repl indGe3Q 1 (st4 2 0 1 0) = 1 / 16 := by
        rw [← hswap12 2 1 0 0, hpermP, v1_2100]
      have e3 : backwardValQ step4D2Repl indGe3Q 1 (st4 2 0 0 1) = 1 / 16 := by
        rw [← hswap13 2 1 0 0, hpermP, v1_2100]
      norm_num [v1_3000, v1_2100, e2, e3]
    have v2_1100 : backwardValQ step4D2Repl indGe3Q 2 (st4 1 1 0 0) = 1 / 64 := by
      rw [backwardValQ_succ, hcard16, hstep_sum]
      simp only [Fin.sum_univ_four, st4, hinc0, hinc1, hinc2, hinc3]
      have e1 : backwardValQ step4D2Repl indGe3Q 1 (st4 1 2 0 0) = 1 / 16 := by
        rw [← hswap01 2 1 0 0, hpermP, v1_2100]
      have e3 : backwardValQ step4D2Repl indGe3Q 1 (st4 1 1 0 1) = 0 := by
        rw [← hswap23 1 1 1 0, hpermP, v1_1110]
      norm_num [v1_2100, e1, v1_1110, e3]
    have v3_1000 : backwardValQ step4D2Repl indGe3Q 3 (st4 1 0 0 0) = 91 / 4096 := by
      rw [backwardValQ_succ, hcard16, hstep_sum]
      simp only [Fin.sum_univ_four, st4, hinc0, hinc1, hinc2, hinc3]
      have e2 : backwardValQ step4D2Repl indGe3Q 2 (st4 1 0 1 0) = 1 / 64 := by
        rw [← hswap12 1 1 0 0, hpermP, v2_1100]
      have e3 : backwardValQ step4D2Repl indGe3Q 2 (st4 1 0 0 1) = 1 / 64 := by
        rw [← hswap13 1 1 0 0, hpermP, v2_1100]
      norm_num [v2_2000, v2_1100, e2, e3]
    rw [backwardValQ_succ, hcard16, hstep_sum]
    simp only [Fin.sum_univ_four, st4, hinc0, hinc1, hinc2, hinc3]
    have e1 : backwardValQ step4D2Repl indGe3Q 3 (st4 0 1 0 0) = 91 / 4096 := by
      rw [← hswap01 1 0 0 0, hpermP, v3_1000]
    have e2 : backwardValQ step4D2Repl indGe3Q 3 (st4 0 0 1 0) = 91 / 4096 := by
      rw [← hswap02 1 0 0 0, hpermP, v3_1000]
    have e3 : backwardValQ step4D2Repl indGe3Q 3 (st4 0 0 0 1) = 91 / 4096 := by
      rw [← hswap03 1 0 0 0, hpermP, v3_1000]
    norm_num [v3_1000, e1, e2, e3]

/-- Helper: `step4D2NoRepl` exact `n = 4, m = 4` values `𝔼[M] = 19/12` and `Pr[M ≥ 3] = 0`
(deterministic `maxLoad ≤ 2` across all `12^4 = 20,736` trajectories). -/
theorem exact_n4_m4_d2_without_repl :
    (∀ ω : Fin 4 → DistinctPair4, maxLoad (runSeq step4D2NoRepl (emptyAlloc 4) ω) ≤ 2) ∧
    unifExpectQ (fun ω : Fin 4 → DistinctPair4 =>
      maxLoadQ (runSeq step4D2NoRepl (emptyAlloc 4) ω)) = 19 / 12 ∧
    unifProbQ (fun ω : Fin 4 → DistinctPair4 =>
      3 ≤ maxLoad (runSeq step4D2NoRepl (emptyAlloc 4) ω)) = 0 := by
  have hdet : ∀ ω : Fin 4 → DistinctPair4,
      maxLoad (runSeq step4D2NoRepl (emptyAlloc 4) ω) ≤ 2 := by
    intro ω
    let ω' : Fin 4 → Fin 2 → Fin 4 := fun t j => if j = 0 then (ω t).1.1 else (ω t).1.2
    have hrun : ∀ k (f : Fin k → DistinctPair4),
        runSeq step4D2NoRepl (emptyAlloc 4) f =
          runGreedyD (by norm_num : 0 < 2) (fun t j => if j = 0 then (f t).1.1 else (f t).1.2) := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
          intro f
          simp only [runSeq, runGreedyD] at ih ⊢
          rw [ih (fun j => f j.castSucc)]
          unfold step4D2NoRepl greedyDStep
          rw [minLoadBin_two]
          simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, Fin.isValue]
          split_ifs <;> rfl
    rw [hrun 4 ω]
    refine distinct_d_choice_deterministic_ceiling (by norm_num : 0 < 2) (by norm_num : 1 ≤ 2)
      ω' (by norm_num) fun t j₁ j₂ hj => ?_
    fin_cases j₁ <;> fin_cases j₂
    · rfl
    · exact absurd hj (ω t).2
    · exact absurd hj.symm (ω t).2
    · rfl
  have hprob0 :
      unifProbQ (fun ω : Fin 4 → DistinctPair4 =>
        3 ≤ maxLoad (runSeq step4D2NoRepl (emptyAlloc 4) ω)) = 0 := by
    unfold unifProbQ
    have hfilt :
        (Finset.univ.filter fun ω : Fin 4 → DistinctPair4 =>
          3 ≤ maxLoad (runSeq step4D2NoRepl (emptyAlloc 4) ω)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro ω _
      have := hdet ω
      omega
    rw [hfilt]; simp
  refine ⟨hdet, ?_, hprob0⟩
  have : Nonempty DistinctPair4 := ⟨⟨(0, 1), by decide⟩⟩
  rw [unifExpectQ_runSeq]
  have hst0 : emptyAlloc 4 = st4 0 0 0 0 := by funext i; fin_cases i <;> rfl
  rw [hst0]
  have hpermM : ∀ m (σ : Equiv.Perm (Fin 4)) x,
      backwardValQ step4D2NoRepl maxLoadQ m (fun i => x (σ i)) =
        backwardValQ step4D2NoRepl maxLoadQ m x :=
    backwardValQ_d2NoRepl_perm maxLoadQ (fun σ x => by simp [maxLoadQ, maxLoad_comp_perm])
  have hcard12 : (Fintype.card DistinctPair4 : ℚ) = 12 := by
    have hc : Fintype.card DistinctPair4 = 12 := by decide
    exact_mod_cast hc
  have hstep_sum : ∀ (g : AllocState 4 → ℚ) (x : AllocState 4),
      (∑ c : DistinctPair4, g (step4D2NoRepl x c)) =
        ∑ i : Fin 4, ∑ j : Fin 4,
          if i = j then 0 else g (if x i ≤ x j then incBin x i else incBin x j) := by
    intro g x
    have h1 :
        (∑ c : DistinctPair4, g (step4D2NoRepl x c)) =
          ∑ p ∈ (Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun p => p.1 ≠ p.2),
            g (if x p.1 ≤ x p.2 then incBin x p.1 else incBin x p.2) := by
      refine Finset.sum_bij (fun c _ => c.1)
        (fun c _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩)
        (fun c₁ _ c₂ _ h => Subtype.ext h)
        (fun p hp => ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [h1, Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j <;> simp [hij]
  have hinc0 : ∀ a b c d, incBin (st4 a b c d) 0 = st4 (a + 1) b c d := by
    intro a b c d; funext i; fin_cases i <;> rfl
  have hinc1 : ∀ a b c d, incBin (st4 a b c d) 1 = st4 a (b + 1) c d := by
    intro a b c d; funext i; fin_cases i <;> rfl
  have hinc2 : ∀ a b c d, incBin (st4 a b c d) 2 = st4 a b (c + 1) d := by
    intro a b c d; funext i; fin_cases i <;> rfl
  have hinc3 : ∀ a b c d, incBin (st4 a b c d) 3 = st4 a b c (d + 1) := by
    intro a b c d; funext i; fin_cases i <;> rfl
  have hswap01 : ∀ a b c d, (fun i => st4 a b c d (Equiv.swap (0 : Fin 4) 1 i)) = st4 b a c d := by
    intro a b c d; funext i; fin_cases i <;> rfl
  have hswap02 : ∀ a b c d, (fun i => st4 a b c d (Equiv.swap (0 : Fin 4) 2 i)) = st4 c b a d := by
    intro a b c d; funext i; fin_cases i <;> rfl
  have hswap03 : ∀ a b c d, (fun i => st4 a b c d (Equiv.swap (0 : Fin 4) 3 i)) = st4 d b c a := by
    intro a b c d; funext i; fin_cases i <;> rfl
  have hswap12 : ∀ a b c d, (fun i => st4 a b c d (Equiv.swap (1 : Fin 4) 2 i)) = st4 a c b d := by
    intro a b c d; funext i; fin_cases i <;> rfl
  have hswap13 : ∀ a b c d, (fun i => st4 a b c d (Equiv.swap (1 : Fin 4) 3 i)) = st4 a d c b := by
    intro a b c d; funext i; fin_cases i <;> rfl
  have hswap23 : ∀ a b c d, (fun i => st4 a b c d (Equiv.swap (2 : Fin 4) 3 i)) = st4 a b d c := by
    intro a b c d; funext i; fin_cases i <;> rfl
  have v1_2100 : backwardValQ step4D2NoRepl maxLoadQ 1 (st4 2 1 0 0) = 2 := by
    rw [backwardValQ_succ, hcard12, hstep_sum]
    simp only [backwardValQ_zero, Fin.sum_univ_four, st4, hinc0, hinc1, hinc2, hinc3, maxLoadQ]
    norm_num [maxLoad_st4]
  have v1_1110 : backwardValQ step4D2NoRepl maxLoadQ 1 (st4 1 1 1 0) = 3 / 2 := by
    rw [backwardValQ_succ, hcard12, hstep_sum]
    simp only [backwardValQ_zero, Fin.sum_univ_four, st4, hinc0, hinc1, hinc2, hinc3, maxLoadQ]
    norm_num [maxLoad_st4]
  have v2_1100 : backwardValQ step4D2NoRepl maxLoadQ 2 (st4 1 1 0 0) = 19 / 12 := by
    rw [backwardValQ_succ, hcard12, hstep_sum]
    simp only [Fin.sum_univ_four, st4, hinc0, hinc1, hinc2, hinc3]
    have e1 : backwardValQ step4D2NoRepl maxLoadQ 1 (st4 1 2 0 0) = 2 := by
      rw [← hswap01 2 1 0 0, hpermM, v1_2100]
    have e3 : backwardValQ step4D2NoRepl maxLoadQ 1 (st4 1 1 0 1) = 3 / 2 := by
      rw [← hswap23 1 1 1 0, hpermM, v1_1110]
    norm_num [v1_2100, e1, v1_1110, e3]
  have v3_1000 : backwardValQ step4D2NoRepl maxLoadQ 3 (st4 1 0 0 0) = 19 / 12 := by
    rw [backwardValQ_succ, hcard12, hstep_sum]
    simp only [Fin.sum_univ_four, st4, hinc0, hinc1, hinc2, hinc3]
    have e2 : backwardValQ step4D2NoRepl maxLoadQ 2 (st4 1 0 1 0) = 19 / 12 := by
      rw [← hswap12 1 1 0 0, hpermM, v2_1100]
    have e3 : backwardValQ step4D2NoRepl maxLoadQ 2 (st4 1 0 0 1) = 19 / 12 := by
      rw [← hswap13 1 1 0 0, hpermM, v2_1100]
    norm_num [v2_1100, e2, e3]
  rw [backwardValQ_succ, hcard12, hstep_sum]
  simp only [Fin.sum_univ_four, st4, hinc0, hinc1, hinc2, hinc3]
  have e1 : backwardValQ step4D2NoRepl maxLoadQ 3 (st4 0 1 0 0) = 19 / 12 := by
    rw [← hswap01 1 0 0 0, hpermM, v3_1000]
  have e2 : backwardValQ step4D2NoRepl maxLoadQ 3 (st4 0 0 1 0) = 19 / 12 := by
    rw [← hswap02 1 0 0 0, hpermM, v3_1000]
  have e3 : backwardValQ step4D2NoRepl maxLoadQ 3 (st4 0 0 0 1) = 19 / 12 := by
    rw [← hswap03 1 0 0 0, hpermM, v3_1000]
  norm_num [v3_1000, e1, e2, e3]

/-- Helper: `2-left` (`Always-Go-Left`) exact `n = 4, m = 4` values `𝔼[M] = 25/16` and `Pr[M ≥ 3] = 0`
(and deterministic `maxLoad ≤ 2` across all `4^4 = 256` trajectories). -/
theorem exact_n4_m4_two_left :
    (∀ ω : Fin 4 → Fin 2 × Fin 2, maxLoad (runSeq step4TwoLeft (emptyAlloc 4) ω) ≤ 2) ∧
    unifExpectQ (fun ω : Fin 4 → Fin 2 × Fin 2 =>
      maxLoadQ (runSeq step4TwoLeft (emptyAlloc 4) ω)) = 25 / 16 ∧
    unifProbQ (fun ω : Fin 4 → Fin 2 × Fin 2 =>
      3 ≤ maxLoad (runSeq step4TwoLeft (emptyAlloc 4) ω)) = 0 := by
  have hdet : ∀ ω : Fin 4 → Fin 2 × Fin 2,
      maxLoad (runSeq step4TwoLeft (emptyAlloc 4) ω) ≤ 2 := by
    intro ω
    let ω' : Fin 4 → Fin 2 → Fin 4 := fun t j =>
      if j = 0 then ⟨(ω t).1.1, by omega⟩ else ⟨(ω t).2.1 + 2, by omega⟩
    have hrun : ∀ k (f : Fin k → Fin 2 × Fin 2),
        runSeq step4TwoLeft (emptyAlloc 4) f =
          runGreedyD (by norm_num : 0 < 2) (fun t j =>
            if j = 0 then ⟨(f t).1.1, by omega⟩ else ⟨(f t).2.1 + 2, by omega⟩) := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
          intro f
          simp only [runSeq, runGreedyD] at ih ⊢
          rw [ih (fun j => f j.castSucc)]
          unfold step4TwoLeft greedyDStep
          rw [minLoadBin_two]
          simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, Fin.isValue]
          split_ifs <;> rfl
    rw [hrun 4 ω]
    refine distinct_d_choice_deterministic_ceiling (by norm_num : 0 < 2) (by norm_num : 1 ≤ 2)
      ω' (by norm_num) fun t j₁ j₂ hj => ?_
    fin_cases j₁ <;> fin_cases j₂
    · rfl
    · exfalso; have hv := congrArg Fin.val hj; dsimp [ω'] at hv; omega
    · exfalso; have hv := congrArg Fin.val hj; dsimp [ω'] at hv; omega
    · rfl
  have hprob0 :
      unifProbQ (fun ω : Fin 4 → Fin 2 × Fin 2 =>
        3 ≤ maxLoad (runSeq step4TwoLeft (emptyAlloc 4) ω)) = 0 := by
    unfold unifProbQ
    have hfilt :
        (Finset.univ.filter fun ω : Fin 4 → Fin 2 × Fin 2 =>
          3 ≤ maxLoad (runSeq step4TwoLeft (emptyAlloc 4) ω)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro ω _
      have := hdet ω; omega
    rw [hfilt]; simp
  refine ⟨hdet, ?_, hprob0⟩
  rw [unifExpectQ_runSeq]
  have hst0 : emptyAlloc 4 = st4 0 0 0 0 := by funext i; fin_cases i <;> rfl
  rw [hst0]
  have hcard4 : (Fintype.card (Fin 2 × Fin 2) : ℚ) = 4 := by norm_num
  have hstep_sum : ∀ (g : AllocState 4 → ℚ) (x : AllocState 4),
      (∑ c : Fin 2 × Fin 2, g (step4TwoLeft x c)) =
        g (if x 0 ≤ x 2 then incBin x 0 else incBin x 2) +
        g (if x 0 ≤ x 3 then incBin x 0 else incBin x 3) +
        g (if x 1 ≤ x 2 then incBin x 1 else incBin x 2) +
        g (if x 1 ≤ x 3 then incBin x 1 else incBin x 3) := by
    intro g x
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp [step4TwoLeft]
    ring
  have hinc0 : ∀ a b c d, incBin (st4 a b c d) 0 = st4 (a + 1) b c d := by
    intro a b c d; funext i; fin_cases i <;> rfl
  have hinc1 : ∀ a b c d, incBin (st4 a b c d) 1 = st4 a (b + 1) c d := by
    intro a b c d; funext i; fin_cases i <;> rfl
  have hinc2 : ∀ a b c d, incBin (st4 a b c d) 2 = st4 a b (c + 1) d := by
    intro a b c d; funext i; fin_cases i <;> rfl
  have hinc3 : ∀ a b c d, incBin (st4 a b c d) 3 = st4 a b c (d + 1) := by
    intro a b c d; funext i; fin_cases i <;> rfl
  have h1 : ∀ a b c d,
      backwardValQ step4TwoLeft maxLoadQ 1 (st4 a b c d) =
        ((if a ≤ c then (max (max (max (a + 1) b) c) d : ℚ)
          else (max (max (max a b) (c + 1)) d : ℚ)) +
         (if a ≤ d then (max (max (max (a + 1) b) c) d : ℚ)
          else (max (max (max a b) c) (d + 1) : ℚ)) +
         (if b ≤ c then (max (max (max a (b + 1)) c) d : ℚ)
          else (max (max (max a b) (c + 1)) d : ℚ)) +
         (if b ≤ d then (max (max (max a (b + 1)) c) d : ℚ)
          else (max (max (max a b) c) (d + 1) : ℚ))) / 4 := by
    intro a b c d
    rw [backwardValQ_succ, hcard4, hstep_sum]
    simp only [backwardValQ_zero, st4, hinc0, hinc1, hinc2, hinc3, apply_ite maxLoadQ]
    simp only [maxLoadQ, maxLoad_st4, Nat.cast_max, Nat.cast_add, Nat.cast_one]
  have v2_1100 : backwardValQ step4TwoLeft maxLoadQ 2 (st4 1 1 0 0) = 3 / 2 := by
    rw [backwardValQ_succ, hcard4, hstep_sum]
    simp only [st4, hinc0, hinc1, hinc2, hinc3]; norm_num [h1]
  have v2_1010 : backwardValQ step4TwoLeft maxLoadQ 2 (st4 1 0 1 0) = 13 / 8 := by
    rw [backwardValQ_succ, hcard4, hstep_sum]
    simp only [st4, hinc0, hinc1, hinc2, hinc3]; norm_num [h1]
  have v2_1001 : backwardValQ step4TwoLeft maxLoadQ 2 (st4 1 0 0 1) = 13 / 8 := by
    rw [backwardValQ_succ, hcard4, hstep_sum]
    simp only [st4, hinc0, hinc1, hinc2, hinc3]; norm_num [h1]
  have v2_0110 : backwardValQ step4TwoLeft maxLoadQ 2 (st4 0 1 1 0) = 13 / 8 := by
    rw [backwardValQ_succ, hcard4, hstep_sum]
    simp only [st4, hinc0, hinc1, hinc2, hinc3]; norm_num [h1]
  have v2_0101 : backwardValQ step4TwoLeft maxLoadQ 2 (st4 0 1 0 1) = 13 / 8 := by
    rw [backwardValQ_succ, hcard4, hstep_sum]
    simp only [st4, hinc0, hinc1, hinc2, hinc3]; norm_num [h1]
  have v3_1000 : backwardValQ step4TwoLeft maxLoadQ 3 (st4 1 0 0 0) = 25 / 16 := by
    rw [backwardValQ_succ, hcard4, hstep_sum]
    simp only [st4, hinc0, hinc1, hinc2, hinc3]
    norm_num [v2_1010, v2_1001, v2_1100]
  have v3_0100 : backwardValQ step4TwoLeft maxLoadQ 3 (st4 0 1 0 0) = 25 / 16 := by
    rw [backwardValQ_succ, hcard4, hstep_sum]
    simp only [st4, hinc0, hinc1, hinc2, hinc3]
    norm_num [v2_0110, v2_0101, v2_1100]
  rw [backwardValQ_succ, hcard4, hstep_sum]
  simp only [st4, hinc0, hinc1, hinc2, hinc3]
  norm_num [v3_1000, v3_0100]

/-- Contrast witness: partitioned `2-left` with **symmetric/random tie-breaking** achieves
`𝔼[M] = 51/32 > 19/12 > 25/16` (worse than unpartitioned without-replacement `d = 2`!), proving
that Vöcking's **asymmetric** always-go-left tie-breaking is strictly essential. -/
theorem exact_n4_m4_two_left_random_tie :
    unifExpectQ (fun ω : Fin 4 → Fin 2 × Fin 2 × Bool =>
      maxLoadQ (runSeq step4TwoLeftRand (emptyAlloc 4) ω)) = 51 / 32 := by
  rw [unifExpectQ_runSeq]
  have hst0 : emptyAlloc 4 = st4 0 0 0 0 := by funext i; fin_cases i <;> rfl
  rw [hst0]
  have hcard8 : (Fintype.card (Fin 2 × Fin 2 × Bool) : ℚ) = 8 := by norm_num
  have hpair : ∀ (g : AllocState 4 → ℚ) (x : AllocState 4) (a b : Fin 4),
      g (if x a < x b then incBin x a else if x b < x a then incBin x b else incBin x a) +
      g (if x a < x b then incBin x a else if x b < x a then incBin x b else incBin x b) =
        if x a < x b then 2 * g (incBin x a)
        else if x b < x a then 2 * g (incBin x b)
        else g (incBin x a) + g (incBin x b) := by
    intro g x a b; split_ifs <;> ring
  have hstep_sum : ∀ (g : AllocState 4 → ℚ) (x : AllocState 4),
      (∑ c : Fin 2 × Fin 2 × Bool, g (step4TwoLeftRand x c)) =
        (if x 0 < x 2 then 2 * g (incBin x 0)
          else if x 2 < x 0 then 2 * g (incBin x 2)
          else g (incBin x 0) + g (incBin x 2)) +
        (if x 0 < x 3 then 2 * g (incBin x 0)
          else if x 3 < x 0 then 2 * g (incBin x 3)
          else g (incBin x 0) + g (incBin x 3)) +
        (if x 1 < x 2 then 2 * g (incBin x 1)
          else if x 2 < x 1 then 2 * g (incBin x 2)
          else g (incBin x 1) + g (incBin x 2)) +
        (if x 1 < x 3 then 2 * g (incBin x 1)
          else if x 3 < x 1 then 2 * g (incBin x 3)
          else g (incBin x 1) + g (incBin x 3)) := by
    intro g x
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    simp_rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_bool, step4TwoLeftRand]
    have h0 : (⟨(0 : Fin 2).1, by omega⟩ : Fin 4) = 0 := rfl
    have h1 : (⟨(1 : Fin 2).1, by omega⟩ : Fin 4) = 1 := rfl
    have h2 : (⟨(0 : Fin 2).1 + 2, by omega⟩ : Fin 4) = 2 := rfl
    have h3 : (⟨(1 : Fin 2).1 + 2, by omega⟩ : Fin 4) = 3 := rfl
    simp only [↓reduceIte, Bool.false_eq_true, h0, h1, h2, h3]
    rw [hpair, hpair, hpair, hpair]
    ring
  have hinc0 : ∀ a b c d, incBin (st4 a b c d) 0 = st4 (a + 1) b c d := by
    intro a b c d; funext i; fin_cases i <;> rfl
  have hinc1 : ∀ a b c d, incBin (st4 a b c d) 1 = st4 a (b + 1) c d := by
    intro a b c d; funext i; fin_cases i <;> rfl
  have hinc2 : ∀ a b c d, incBin (st4 a b c d) 2 = st4 a b (c + 1) d := by
    intro a b c d; funext i; fin_cases i <;> rfl
  have hinc3 : ∀ a b c d, incBin (st4 a b c d) 3 = st4 a b c (d + 1) := by
    intro a b c d; funext i; fin_cases i <;> rfl
  have h1 : ∀ a b c d,
      backwardValQ step4TwoLeftRand maxLoadQ 1 (st4 a b c d) =
        ((if a < c then 2 * (max (max (max (a + 1) b) c) d : ℚ)
          else if c < a then 2 * (max (max (max a b) (c + 1)) d : ℚ)
          else (max (max (max (a + 1) b) c) d : ℚ) + (max (max (max a b) (c + 1)) d : ℚ)) +
         (if a < d then 2 * (max (max (max (a + 1) b) c) d : ℚ)
          else if d < a then 2 * (max (max (max a b) c) (d + 1) : ℚ)
          else (max (max (max (a + 1) b) c) d : ℚ) + (max (max (max a b) c) (d + 1) : ℚ)) +
         (if b < c then 2 * (max (max (max a (b + 1)) c) d : ℚ)
          else if c < b then 2 * (max (max (max a b) (c + 1)) d : ℚ)
          else (max (max (max a (b + 1)) c) d : ℚ) + (max (max (max a b) (c + 1)) d : ℚ)) +
         (if b < d then 2 * (max (max (max a (b + 1)) c) d : ℚ)
          else if d < b then 2 * (max (max (max a b) c) (d + 1) : ℚ)
          else (max (max (max a (b + 1)) c) d : ℚ) + (max (max (max a b) c) (d + 1) : ℚ))) / 8 := by
    intro a b c d
    rw [backwardValQ_succ, hcard8, hstep_sum]
    simp only [backwardValQ_zero, st4, hinc0, hinc1, hinc2, hinc3, maxLoadQ, maxLoad_st4,
      Nat.cast_max, Nat.cast_add, Nat.cast_one]
  have v2_1100 : backwardValQ step4TwoLeftRand maxLoadQ 2 (st4 1 1 0 0) = 3 / 2 := by
    rw [backwardValQ_succ, hcard8, hstep_sum]
    simp only [st4, hinc0, hinc1, hinc2, hinc3, h1]; norm_num
  have v2_0011 : backwardValQ step4TwoLeftRand maxLoadQ 2 (st4 0 0 1 1) = 3 / 2 := by
    rw [backwardValQ_succ, hcard8, hstep_sum]
    simp only [st4, hinc0, hinc1, hinc2, hinc3, h1]; norm_num
  have v2_1010 : backwardValQ step4TwoLeftRand maxLoadQ 2 (st4 1 0 1 0) = 13 / 8 := by
    rw [backwardValQ_succ, hcard8, hstep_sum]
    simp only [st4, hinc0, hinc1, hinc2, hinc3, h1]; norm_num
  have v2_1001 : backwardValQ step4TwoLeftRand maxLoadQ 2 (st4 1 0 0 1) = 13 / 8 := by
    rw [backwardValQ_succ, hcard8, hstep_sum]
    simp only [st4, hinc0, hinc1, hinc2, hinc3, h1]; norm_num
  have v2_0110 : backwardValQ step4TwoLeftRand maxLoadQ 2 (st4 0 1 1 0) = 13 / 8 := by
    rw [backwardValQ_succ, hcard8, hstep_sum]
    simp only [st4, hinc0, hinc1, hinc2, hinc3, h1]; norm_num
  have v2_0101 : backwardValQ step4TwoLeftRand maxLoadQ 2 (st4 0 1 0 1) = 13 / 8 := by
    rw [backwardValQ_succ, hcard8, hstep_sum]
    simp only [st4, hinc0, hinc1, hinc2, hinc3, h1]; norm_num
  have v3_1000 : backwardValQ step4TwoLeftRand maxLoadQ 3 (st4 1 0 0 0) = 51 / 32 := by
    rw [backwardValQ_succ, hcard8, hstep_sum]
    simp only [st4, hinc0, hinc1, hinc2, hinc3]
    norm_num [v2_1010, v2_1001, v2_1100]
  have v3_0100 : backwardValQ step4TwoLeftRand maxLoadQ 3 (st4 0 1 0 0) = 51 / 32 := by
    rw [backwardValQ_succ, hcard8, hstep_sum]
    simp only [st4, hinc0, hinc1, hinc2, hinc3]
    norm_num [v2_0110, v2_0101, v2_1100]
  have v3_0010 : backwardValQ step4TwoLeftRand maxLoadQ 3 (st4 0 0 1 0) = 51 / 32 := by
    rw [backwardValQ_succ, hcard8, hstep_sum]
    simp only [st4, hinc0, hinc1, hinc2, hinc3]
    norm_num [v2_1010, v2_0110, v2_0011]
  have v3_0001 : backwardValQ step4TwoLeftRand maxLoadQ 3 (st4 0 0 0 1) = 51 / 32 := by
    rw [backwardValQ_succ, hcard8, hstep_sum]
    simp only [st4, hinc0, hinc1, hinc2, hinc3]
    norm_num [v2_1001, v2_0101, v2_0011]
  rw [backwardValQ_succ, hcard8, hstep_sum]
  simp only [st4, hinc0, hinc1, hinc2, hinc3]
  norm_num [v3_1000, v3_0100, v3_0010, v3_0001]

/-- **Complete Exact `n = 4, m = 4` Finite Hierarchy & Zero-Overflow Ceiling
(`exact_n4_m4_finite_hierarchy`):**
Establishes the exact expected maximum loads and `Pr[M ≥ 3]` tail probabilities across all five
schemes at `n = 4, m = 4`:
`25/16` (`2-left`) `< 19/12` (without-replacement `d = 2`) `< 51/32` (`2-left` random tie)
`< 439/256` (with-replacement `d = 2`) `< 17/8` (`d = 1`),
with `Pr[M ≥ 3] = 0` for **both** `2-left` and without-replacement symmetric `d = 2`, contrasted
against `91/4096` (with-replacement `d = 2`) and `13/64` (`d = 1`). -/
theorem exact_n4_m4_finite_hierarchy :
    unifExpectQ (fun ω : Fin 4 → Fin 2 × Fin 2 =>
      maxLoadQ (runSeq step4TwoLeft (emptyAlloc 4) ω)) = 25 / 16 ∧
    unifExpectQ (fun ω : Fin 4 → DistinctPair4 =>
      maxLoadQ (runSeq step4D2NoRepl (emptyAlloc 4) ω)) = 19 / 12 ∧
    unifExpectQ (fun ω : Fin 4 → Fin 2 × Fin 2 × Bool =>
      maxLoadQ (runSeq step4TwoLeftRand (emptyAlloc 4) ω)) = 51 / 32 ∧
    unifExpectQ (fun ω : Fin 4 → Fin 4 × Fin 4 =>
      maxLoadQ (runSeq step4D2Repl (emptyAlloc 4) ω)) = 439 / 256 ∧
    unifExpectQ (fun ω : Fin 4 → Fin 4 =>
      maxLoadQ (runSeq step4D1 (emptyAlloc 4) ω)) = 17 / 8 ∧
    ((25 / 16 : ℚ) < 19 / 12 ∧ (19 / 12 : ℚ) < 51 / 32 ∧
      (51 / 32 : ℚ) < 439 / 256 ∧ (439 / 256 : ℚ) < 17 / 8) ∧
    (unifProbQ (fun ω : Fin 4 → Fin 2 × Fin 2 =>
      3 ≤ maxLoad (runSeq step4TwoLeft (emptyAlloc 4) ω)) = 0 ∧
     unifProbQ (fun ω : Fin 4 → DistinctPair4 =>
      3 ≤ maxLoad (runSeq step4D2NoRepl (emptyAlloc 4) ω)) = 0 ∧
     unifProbQ (fun ω : Fin 4 → Fin 4 × Fin 4 =>
      3 ≤ maxLoad (runSeq step4D2Repl (emptyAlloc 4) ω)) = 91 / 4096 ∧
     unifProbQ (fun ω : Fin 4 → Fin 4 =>
      3 ≤ maxLoad (runSeq step4D1 (emptyAlloc 4) ω)) = 13 / 64) :=
  ⟨exact_n4_m4_two_left.2.1,
   exact_n4_m4_d2_without_repl.2.1,
   exact_n4_m4_two_left_random_tie,
   exact_n4_m4_d2_with_repl.1,
   exact_n4_m4_d1.1,
   by norm_num,
   ⟨exact_n4_m4_two_left.2.2,
    exact_n4_m4_d2_without_repl.2.2,
    exact_n4_m4_d2_with_repl.2,
    exact_n4_m4_d1.2⟩⟩

/-! ## Section 3: `Peres–Talwar–Wieder '15` `cosh`-Potential Contraction & `BCSV '06` Heavily Loaded Gap -/

/-- Normalized load vector `y_i = x_i - m / n` (zero-sum whenever `totalBalls x = m`). -/
noncomputable def normLoad {n : ℕ} (x : AllocState n) (m : ℕ) : Fin n → ℝ :=
  fun i => (x i : ℝ) - (m : ℝ) / (n : ℝ)

/-- Quadratic load-imbalance potential `Q(y) = ∑ y_i^2` (the `α → 0` second-order limit of `cosh`). -/
def quadPot {n : ℕ} (y : Fin n → ℝ) : ℝ := ∑ i : Fin n, (y i) ^ 2

/-- Upper exponential potential `Φ_α(y) = ∑ exp(α y_i)` (`Peres–Talwar–Wieder '15`). -/
noncomputable def phiPot {n : ℕ} (α : ℝ) (y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, Real.exp (α * y i)

/-- Lower exponential potential `Ψ_α(y) = ∑ exp(-α y_i)` (`Peres–Talwar–Wieder '15`). -/
noncomputable def psiPot {n : ℕ} (α : ℝ) (y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, Real.exp (-(α * y i))

/-- Hyperbolic `cosh` potential `Γ_α(y) = Φ_α(y) + Ψ_α(y) = 2 ∑ cosh(α y_i)` (`PTW '15`). -/
noncomputable def coshPot {n : ℕ} (α : ℝ) (y : Fin n → ℝ) : ℝ :=
  phiPot α y + psiPot α y

/-- Identity `coshPot α y = 2 * ∑ i, Real.cosh (α * y i)`. -/
theorem coshPot_eq_two_sum_cosh {n : ℕ} (α : ℝ) (y : Fin n → ℝ) :
    coshPot α y = 2 * ∑ i : Fin n, Real.cosh (α * y i) := by
  unfold coshPot phiPot psiPot
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.cosh_eq]
  ring

/-- Rank placement probability `p_i = (1 - β)/n + β (2i + 1)/n^2` under `(1 + β)`-choice when
bins are sorted in descending load order `y_0 ≥ y_1 ≥ ... ≥ y_{n-1}`. -/
noncomputable def rankProb (β : ℝ) (n : ℕ) (i : Fin n) : ℝ :=
  (1 - β) / (n : ℝ) + β * (2 * (i.1 : ℝ) + 1) / ((n : ℝ) ^ 2)

/-- Centered rank bias `q_i = (2i + 1)/n - 1 ∈ [-1, 1]`. -/
noncomputable def rankBias (n : ℕ) (i : Fin n) : ℝ :=
  (2 * (i.1 : ℝ) + 1) / (n : ℝ) - 1

/-- Exact decomposition `rankProb β n i = (1 / n) + (β / n) * rankBias n i`. -/
theorem rankProb_eq_unif_add_bias {n : ℕ} (hn : 1 ≤ n) (β : ℝ) (i : Fin n) :
    rankProb β n i = 1 / (n : ℝ) + (β / (n : ℝ)) * rankBias n i := by
  unfold rankProb rankBias
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  field_simp [hn_ne]
  ring

/-- Sum of odd integers `∑_{i=0}^{k-1} (2i + 1) = k^2` in `ℝ`. -/
theorem sum_odd_prefix (k : ℕ) :
    ∑ i ∈ Finset.range k, (2 * (i : ℝ) + 1) = (k : ℝ) ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

/-- Exact prefix sum of `-rankBias`: `∑_{i < k} (-rankBias n i) = k * (n - k) / n`. -/
theorem sum_neg_rankBias_prefix {n k : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n) :
    ∑ i ∈ (Finset.univ.filter fun i : Fin n => i.1 < k), (-rankBias n i) =
      (k : ℝ) * ((n : ℝ) - (k : ℝ)) / (n : ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hbij :
      ∑ i ∈ (Finset.univ.filter fun i : Fin n => i.1 < k), (-rankBias n i) =
        ∑ r ∈ Finset.range k, (1 - (2 * (r : ℝ) + 1) / (n : ℝ)) := by
    refine Finset.sum_bij (fun i _ => i.1) ?_ ?_ ?_ ?_
    · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro i₁ _ i₂ _ h; exact Fin.ext h
    · intro r hr
      have hrk : r < k := Finset.mem_range.mp hr
      exact ⟨⟨r, lt_of_lt_of_le hrk hkn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrk⟩, rfl⟩
    · intro i _; unfold rankBias; ring
  rw [hbij, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    ← Finset.sum_div, sum_odd_prefix]
  field_simp [hn_ne]

/-- `rankBias` sums to zero over `Fin n`. -/
theorem sum_rankBias_univ {n : ℕ} (hn : 1 ≤ n) : ∑ i : Fin n, rankBias n i = 0 := by
  have h := sum_neg_rankBias_prefix hn (le_rfl : n ≤ n)
  have hfilt : (Finset.univ.filter fun i : Fin n => i.1 < n) = Finset.univ := by
    ext i; simp
  rw [hfilt, Finset.sum_neg_distrib, sub_self, mul_zero, zero_div] at h
  linarith

/-- One-step normalized load update when a ball is placed in bin `k`: `y'_k = y_k + 1 - 1/n`,
`y'_j = y_j - 1/n` for `j ≠ k`. -/
noncomputable def normStep {n : ℕ} (y : Fin n → ℝ) (k : Fin n) : Fin n → ℝ :=
  fun j => y j - 1 / (n : ℝ) + if j = k then 1 else 0

/-- Exact one-step `(1 + β)`-choice expectation of a potential `F` on sorted normalized load `y`. -/
noncomputable def onePlusBetaExpect {n : ℕ} (β : ℝ) (y : Fin n → ℝ) (F : (Fin n → ℝ) → ℝ) : ℝ :=
  ∑ k : Fin n, rankProb β n k * F (normStep y k)

/-- Exact closed-form one-step expectation of `phiPot α` under `(1 + β)`-choice. -/
theorem onePlusBetaExpect_phiPot {n : ℕ} (hn : 1 ≤ n) (β α : ℝ) (y : Fin n → ℝ) :
    onePlusBetaExpect β y (phiPot α) =
      Real.exp (-(α / (n : ℝ))) *
        (phiPot α y + (Real.exp α - 1) * ∑ k : Fin n, rankProb β n k * Real.exp (α * y k)) := by
  have hsum_p : ∑ k : Fin n, rankProb β n k = 1 := by
    have h1 : ∀ k : Fin n, rankProb β n k = 1 / (n : ℝ) + (β / (n : ℝ)) * rankBias n k :=
      fun k => rankProb_eq_unif_add_bias hn β k
    simp_rw [h1]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_rankBias_univ hn, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    field_simp [hn_ne]
  have hstep : ∀ k : Fin n,
      phiPot α (normStep y k) =
        Real.exp (-(α / (n : ℝ))) * (phiPot α y + (Real.exp α - 1) * Real.exp (α * y k)) := by
    intro k
    unfold phiPot normStep
    have hsplit :
        ∑ j : Fin n, Real.exp (α * (y j - 1 / (n : ℝ) + if j = k then 1 else 0)) =
          ∑ j : Fin n,
            (Real.exp (-(α / (n : ℝ))) * Real.exp (α * y j) +
              if j = k then Real.exp (-(α / (n : ℝ))) * ((Real.exp α - 1) * Real.exp (α * y k))
              else 0) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hjk : j = k
      · subst hjk
        simp only [↓reduceIte]
        have heq : α * (y j - 1 / (n : ℝ) + 1) = -(α / (n : ℝ)) + (α + α * y j) := by ring
        rw [heq, Real.exp_add, Real.exp_add]
        ring
      · simp only [hjk, ↓reduceIte, add_zero]
        have heq : α * (y j - 1 / (n : ℝ)) = -(α / (n : ℝ)) + α * y j := by ring
        rw [heq, Real.exp_add]
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', mul_add, Finset.mul_sum]
    simp
  unfold onePlusBetaExpect
  simp_rw [hstep]
  have h2 :
      ∑ k : Fin n,
          rankProb β n k *
            (Real.exp (-(α / (n : ℝ))) * (phiPot α y + (Real.exp α - 1) * Real.exp (α * y k))) =
        Real.exp (-(α / (n : ℝ))) *
          ((∑ k : Fin n, rankProb β n k) * phiPot α y +
            (Real.exp α - 1) * ∑ k : Fin n, rankProb β n k * Real.exp (α * y k)) := by
    rw [mul_add, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [h2, hsum_p, one_mul]

/-- Exact closed-form one-step expectation of `psiPot α` under `(1 + β)`-choice. -/
theorem onePlusBetaExpect_psiPot {n : ℕ} (hn : 1 ≤ n) (β α : ℝ) (y : Fin n → ℝ) :
    onePlusBetaExpect β y (psiPot α) =
      Real.exp (α / (n : ℝ)) *
        (psiPot α y + (Real.exp (-α) - 1) * ∑ k : Fin n, rankProb β n k * Real.exp (-(α * y k))) := by
  have hsum_p : ∑ k : Fin n, rankProb β n k = 1 := by
    have h1 : ∀ k : Fin n, rankProb β n k = 1 / (n : ℝ) + (β / (n : ℝ)) * rankBias n k :=
      fun k => rankProb_eq_unif_add_bias hn β k
    simp_rw [h1]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_rankBias_univ hn, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    field_simp [hn_ne]
  have hstep : ∀ k : Fin n,
      psiPot α (normStep y k) =
        Real.exp (α / (n : ℝ)) * (psiPot α y + (Real.exp (-α) - 1) * Real.exp (-(α * y k))) := by
    intro k
    unfold psiPot normStep
    have hsplit :
        ∑ j : Fin n, Real.exp (-(α * (y j - 1 / (n : ℝ) + if j = k then 1 else 0))) =
          ∑ j : Fin n,
            (Real.exp (α / (n : ℝ)) * Real.exp (-(α * y j)) +
              if j = k then Real.exp (α / (n : ℝ)) * ((Real.exp (-α) - 1) * Real.exp (-(α * y k)))
              else 0) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hjk : j = k
      · subst hjk
        simp only [↓reduceIte]
        have heq : -(α * (y j - 1 / (n : ℝ) + 1)) = α / (n : ℝ) + (-α + -(α * y j)) := by ring
        rw [heq, Real.exp_add, Real.exp_add]
        ring
      · simp only [hjk, ↓reduceIte, add_zero]
        have heq : -(α * (y j - 1 / (n : ℝ))) = α / (n : ℝ) + -(α * y j) := by ring
        rw [heq, Real.exp_add]
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', mul_add, Finset.mul_sum]
    simp
  unfold onePlusBetaExpect
  simp_rw [hstep]
  have h2 :
      ∑ k : Fin n,
          rankProb β n k *
            (Real.exp (α / (n : ℝ)) * (psiPot α y + (Real.exp (-α) - 1) * Real.exp (-(α * y k)))) =
        Real.exp (α / (n : ℝ)) *
          ((∑ k : Fin n, rankProb β n k) * psiPot α y +
            (Real.exp (-α) - 1) * ∑ k : Fin n, rankProb β n k * Real.exp (-(α * y k))) := by
    rw [mul_add, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [h2, hsum_p, one_mul]

/-- Chebyshev's sum inequality on any `Finset` when `a` and `b` are similarly ordered
(`(a i - a j) * (b i - b j) ≥ 0`). -/
theorem chebyshev_sum_ge {ι : Type*} (S : Finset ι) (a b : ι → ℝ)
    (hord : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ (a i - a j) * (b i - b j)) :
    (∑ i ∈ S, a i) * (∑ i ∈ S, b i) ≤ (S.card : ℝ) * ∑ i ∈ S, a i * b i := by
  have hnn : (0 : ℝ) ≤ ∑ i ∈ S, ∑ j ∈ S, (a i - a j) * (b i - b j) :=
    Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => hord i hi j hj
  have hexp :
      ∑ i ∈ S, ∑ j ∈ S, (a i - a j) * (b i - b j) =
        2 * ((S.card : ℝ) * ∑ i ∈ S, a i * b i - (∑ i ∈ S, a i) * (∑ i ∈ S, b i)) := by
    have hinner :
        ∀ i ∈ S,
          ∑ j ∈ S, (a i - a j) * (b i - b j) =
            (S.card : ℝ) * (a i * b i) - a i * (∑ j ∈ S, b j) - (∑ j ∈ S, a j) * b i +
              ∑ j ∈ S, a j * b j := by
      intro i _
      have hterm :
          ∀ j ∈ S, (a i - a j) * (b i - b j) = a i * b i - a i * b j - a j * b i + a j * b j := by
        intro j _; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul]
    ring
  linarith

/-- Derivative of `Real.cosh`: `HasDerivAt Real.cosh (Real.sinh s) s`. -/
theorem hasDerivAt_cosh_real (s : ℝ) : HasDerivAt Real.cosh (Real.sinh s) s := by
  have hfun : Real.cosh = fun x => (Real.exp x + Real.exp (-x)) / 2 := funext Real.cosh_eq
  rw [hfun]
  have h1 := ((Real.hasDerivAt_exp s).add ((hasDerivAt_neg s).exp)).div_const 2
  convert h1 using 1
  rw [Real.sinh_eq]; ring

/-- Derivative of `Real.sinh`: `HasDerivAt Real.sinh (Real.cosh s) s`. -/
theorem hasDerivAt_sinh_real (s : ℝ) : HasDerivAt Real.sinh (Real.cosh s) s := by
  have hfun : Real.sinh = fun x => (Real.exp x - Real.exp (-x)) / 2 := funext Real.sinh_eq
  rw [hfun]
  have h1 := ((Real.hasDerivAt_exp s).sub ((hasDerivAt_neg s).exp)).div_const 2
  convert h1 using 1
  rw [Real.cosh_eq]; ring

/-- Elementary hyperbolic inequalities: `sinh u ≤ cosh u ≤ sinh |u| + 1` and `u * cosh u ≥ sinh u`
for `u ≥ 0`. -/
theorem sinh_elementary_bounds {u : ℝ} (hu : 0 ≤ u) :
    Real.cosh u ≤ Real.sinh u + 1 ∧ Real.sinh u ≤ u * Real.cosh u := by
  constructor
  · rw [Real.cosh_eq, Real.sinh_eq]
    have hle1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  · -- Prove `0 ≤ u * cosh u - sinh u` by MVT (`deriv = u * sinh u ≥ 0`)
    let g : ℝ → ℝ := fun t => t * Real.cosh t - Real.sinh t
    have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) u, HasDerivAt g (t * Real.sinh t) t := by
      intro t _
      have h1 : HasDerivAt (fun s => s * Real.cosh s) (1 * Real.cosh t + t * Real.sinh t) t :=
        (hasDerivAt_id' t).fun_mul (hasDerivAt_cosh_real t)
      have h2 := h1.fun_sub (hasDerivAt_sinh_real t)
      convert h2 using 1
      ring
    have hmono : MonotoneOn g (Set.Icc 0 u) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
        (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [(hderiv t (interior_subset ht)).deriv]
          have ht0 : 0 ≤ t := (interior_subset ht).1
          have hsh : 0 ≤ Real.sinh t := by
            rw [Real.sinh_eq]
            have : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
            linarith
          exact mul_nonneg ht0 hsh)
    have hge := hmono (Set.left_mem_Icc.mpr hu) (Set.right_mem_Icc.mpr hu) hu
    dsimp only [g] at hge
    simp only [zero_mul, Real.sinh_zero, sub_zero] at hge
    linarith

/-- Monotonicity of `λ ↦ sinh(λ u) / λ` on `(0, ∞)` for `u ≥ 0`, yielding
`sinh(λ u) / λ ≥ cosh u * sinh u` whenever `2 ≤ λ`. -/
theorem sinh_div_ge_cosh_mul_sinh {u lam : ℝ} (hu : 0 ≤ u) (hlam : 2 ≤ lam) :
    Real.cosh u * Real.sinh u ≤ Real.sinh (lam * u) / lam := by
  let g : ℝ → ℝ := fun t => Real.sinh (t * u) / t
  have hderiv : ∀ t ∈ Set.Icc (2 : ℝ) lam,
      HasDerivAt g ((t * u * Real.cosh (t * u) - Real.sinh (t * u)) / t ^ 2) t := by
    intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hnum : HasDerivAt (fun s => Real.sinh (s * u)) (Real.cosh (t * u) * u) t := by
      have h := (hasDerivAt_sinh_real (t * u)).comp t ((hasDerivAt_id' t).mul_const u)
      rw [one_mul] at h
      exact h
    have hq := hnum.fun_div (hasDerivAt_id' t) (ne_of_gt ht_pos)
    convert hq using 1
    ring
  have hmono : MonotoneOn g (Set.Icc 2 lam) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 2 lam)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hderiv t (interior_subset ht)).deriv]
        have ht_nn : 0 ≤ t * u := mul_nonneg (by linarith [(interior_subset ht).1]) hu
        exact div_nonneg (by linarith [(sinh_elementary_bounds ht_nn).2]) (sq_nonneg t))
  have hge := hmono (Set.left_mem_Icc.mpr hlam) (Set.right_mem_Icc.mpr hlam) hlam
  dsimp only [g] at hge
  have h2 : Real.sinh (2 * u) / 2 = Real.cosh u * Real.sinh u := by
    rw [Real.sinh_eq, Real.sinh_eq, Real.cosh_eq]
    have hp : Real.exp (2 * u) = Real.exp u * Real.exp u := by
      rw [← Real.exp_add]; congr 1; ring
    have hn : Real.exp (-(2 * u)) = Real.exp (-u) * Real.exp (-u) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hp, hn]
    ring
  rwa [h2] at hge

/-- Convexity Jensen inequality for `sinh` on nonnegative reals:
`m * sinh((∑_{i ∈ S} x_i) / m) ≤ ∑_{i ∈ S} sinh(x_i)` for nonempty `S`. -/
theorem sinh_jensen_finset {ι : Type*} (S : Finset ι) (hS : S.Nonempty) (x : ι → ℝ)
    (hx : ∀ i ∈ S, 0 ≤ x i) :
    (S.card : ℝ) * Real.sinh ((∑ i ∈ S, x i) / (S.card : ℝ)) ≤ ∑ i ∈ S, Real.sinh (x i) := by
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  set μ : ℝ := (∑ i ∈ S, x i) / (S.card : ℝ)
  have hμ_nn : 0 ≤ μ := div_nonneg (Finset.sum_nonneg hx) (le_of_lt hcard_pos)
  -- Supporting tangent of convex `sinh` on `[0, ∞)`: `sinh t ≥ sinh μ + cosh μ * (t - μ)`
  have htan : ∀ t : ℝ, 0 ≤ t → Real.sinh μ + Real.cosh μ * (t - μ) ≤ Real.sinh t := by
    intro t ht
    -- Prove `f(t) = sinh t - sinh μ - cosh μ * (t - μ) ≥ 0` via derivative `cosh t - cosh μ`
    let f : ℝ → ℝ := fun s => Real.sinh s - Real.sinh μ - Real.cosh μ * (s - μ)
    have hfd : ∀ s : ℝ, HasDerivAt f (Real.cosh s - Real.cosh μ) s := by
      intro s
      have h1 := (hasDerivAt_sinh_real s).sub_const (Real.sinh μ)
      have h2 := ((hasDerivAt_id' s).sub_const μ).const_mul (Real.cosh μ)
      convert h1.fun_sub h2 using 1
      ring
    have hcosh_mono : ∀ a b : ℝ, 0 ≤ a → a ≤ b → Real.cosh a ≤ Real.cosh b := by
      intro a b ha hab
      have hd : ∀ s ∈ Set.Icc a b, HasDerivAt Real.cosh (Real.sinh s) s :=
        fun s _ => hasDerivAt_cosh_real s
      have hm : MonotoneOn Real.cosh (Set.Icc a b) :=
        monotoneOn_of_deriv_nonneg (convex_Icc a b)
          (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
          (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            rw [(hd s (interior_subset hs)).deriv, Real.sinh_eq]
            have hs0 : 0 ≤ s := le_trans ha (interior_subset hs).1
            have : Real.exp (-s) ≤ Real.exp s := Real.exp_le_exp.mpr (by linarith)
            linarith)
      exact hm (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
    by_cases hle : μ ≤ t
    · have hm : MonotoneOn f (Set.Icc μ t) :=
        monotoneOn_of_deriv_nonneg (convex_Icc μ t)
          (fun s _ => (hfd s).continuousAt.continuousWithinAt)
          (fun s _ => (hfd s).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            rw [(hfd s).deriv]
            linarith [hcosh_mono μ s hμ_nn (interior_subset hs).1])
      have hge := hm (Set.left_mem_Icc.mpr hle) (Set.right_mem_Icc.mpr hle) hle
      dsimp only [f] at hge; linarith
    · have hlt : t ≤ μ := le_of_not_ge hle
      have hm : AntitoneOn f (Set.Icc t μ) :=
        antitoneOn_of_deriv_nonpos (convex_Icc t μ)
          (fun s _ => (hfd s).continuousAt.continuousWithinAt)
          (fun s _ => (hfd s).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            rw [(hfd s).deriv]
            linarith [hcosh_mono s μ (le_trans ht (interior_subset hs).1) (interior_subset hs).2])
      have hge := hm (Set.left_mem_Icc.mpr hlt) (Set.right_mem_Icc.mpr hlt) hlt
      dsimp only [f] at hge; linarith
  have hsum :
      ∑ i ∈ S, (Real.sinh μ + Real.cosh μ * (x i - μ)) ≤ ∑ i ∈ S, Real.sinh (x i) :=
    Finset.sum_le_sum fun i hi => htan (x i) (hx i hi)
  have hlhs :
      ∑ i ∈ S, (Real.sinh μ + Real.cosh μ * (x i - μ)) = (S.card : ℝ) * Real.sinh μ := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hcancel : ∑ i ∈ S, x i - (S.card : ℝ) * μ = 0 := by
      dsimp only [μ]
      field_simp [ne_of_gt hcard_pos]
      ring
    rw [hcancel, mul_zero, add_zero]
  linarith

/-- Numerical bounds `24 < cosh 4` and `sinh 4 < 28`. -/
theorem cosh_sinh_four_bounds : (24 : ℝ) < Real.cosh 4 ∧ Real.sinh 4 < 28 := by
  have he_gt : (8 / 3 : ℝ) < Real.exp 1 := exp_one_bounds.1
  have he_lt : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
  have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  have h4_gt : (50 : ℝ) < Real.exp 4 := by
    rw [h4]
    have hp : (8 / 3 : ℝ) ^ 4 < (Real.exp 1) ^ 4 :=
      pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num)
    linarith [show (50 : ℝ) < (8 / 3 : ℝ) ^ 4 by norm_num]
  have h4_lt : Real.exp 4 < 56 := by
    rw [h4]
    have hp : (Real.exp 1) ^ 4 < (272 / 100 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ he_lt (le_of_lt (Real.exp_pos 1)) (by norm_num)
    linarith [show (272 / 100 : ℝ) ^ 4 < 56 by norm_num]
  have hm4_pos : 0 < Real.exp (-4) := Real.exp_pos _
  constructor
  · rw [Real.cosh_eq]; linarith
  · rw [Real.sinh_eq]; linarith

/-- **Universal `PTW '15` Hyperbolic Chebyshev–Jensen Inequality (`ptw15_sinh_chebyshev_jensen`):**
For every `n ≥ 1`, `α > 0`, and every antitone zero-sum vector `y : Fin n → ℝ`,
`∑ (-rankBias n i) * sinh(α y_i) ≥ (1 / 16) * ∑ cosh(α y_i) - 36 * n`. -/
theorem ptw15_sinh_chebyshev_jensen {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α)
    (y : Fin n → ℝ) (hanti : Antitone y) (hsum0 : ∑ i : Fin n, y i = 0) :
    (1 / 16 : ℝ) * ∑ i : Fin n, Real.cosh (α * y i) - 36 * (n : ℝ) ≤
      ∑ i : Fin n, (-rankBias n i) * Real.sinh (α * y i) := by
  -- Helper proving the core inequality in terms of `S_abs = ∑ sinh |α y_i|`
  have hsinh_abs :
      (1 / 16 : ℝ) * ∑ i : Fin n, Real.sinh (α * |y i|) - 35 * (n : ℝ) ≤
        ∑ i : Fin n, (-rankBias n i) * Real.sinh (α * y i) := by
    -- Core proof for any antitone zero-sum vector with `k = #{i | 0 ≤ y i}` when `k ≥ n / 16`
    -- (and the symmetric case `k < n / 16` follows immediately by `z_i = -y_{n - 1 - i}`!).
    have hmain : ∀ z : Fin n → ℝ, Antitone z → ∑ i : Fin n, z i = 0 →
        (n : ℝ) ≤ 16 * ((Finset.univ.filter fun i : Fin n => 0 ≤ z i).card : ℝ) →
        (1 / 16 : ℝ) * ∑ i : Fin n, Real.sinh (α * |z i|) - 35 * (n : ℝ) ≤
          ∑ i : Fin n, (-rankBias n i) * Real.sinh (α * z i) := by
      intro z hz_anti hz_sum0 hk_ge
      set P : Finset (Fin n) := Finset.univ.filter fun i : Fin n => 0 ≤ z i
      set N : Finset (Fin n) := Finset.univ.filter fun i : Fin n => z i < 0
      set k : ℕ := P.card
      set m : ℕ := N.card
      have hkm : k + m = n := by
        have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
          (fun i : Fin n => 0 ≤ z i)
        have hN : N = Finset.univ.filter fun i : Fin n => ¬ (0 ≤ z i) := by
          ext i; simp [N, not_le]
        rw [← hN, Finset.card_univ, Fintype.card_fin] at h
        exact h
      have hdisj : Disjoint P N := by
        refine Finset.disjoint_left.mpr fun i h1 h2 => ?_
        have a := (Finset.mem_filter.mp h1).2
        have b := (Finset.mem_filter.mp h2).2
        linarith
      have hunion : P ∪ N = Finset.univ := by
        ext i; simp [P, N]; exact le_or_gt 0 (z i)
      -- Because `z` is antitone, `P = {i | i.1 < k}` and `N = {i | k ≤ i.1}`!
      have hP_eq : P = Finset.univ.filter fun i : Fin n => i.1 < k := by
        have hsub : ∀ i ∈ P, ∀ j : Fin n, j ≤ i → j ∈ P := by
          intro i hi j hji
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans (Finset.mem_filter.mp hi).2 (hz_anti hji)⟩
        have hlt_mem : ∀ i : Fin n, i.1 < k → i ∈ P := by
          intro i hi
          by_contra hni
          have hsub2 : P ⊆ Finset.univ.filter fun j : Fin n => j.1 < i.1 := by
            intro j hj
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            by_contra hge
            exact hni (hsub j hj i (Fin.mk_le_mk.mpr (not_lt.mp hge)))
          have hcard_lt : (Finset.univ.filter fun j : Fin n => j.1 < i.1).card = i.1 := by
            have hbij : (Finset.univ.filter fun j : Fin n => j.1 < i.1).card = (Finset.range i.1).card := by
              refine Finset.card_bij (fun j _ => j.1)
                (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
                (fun j₁ _ j₂ _ h => Fin.ext h)
                (fun r hr => ⟨⟨r, lt_trans (Finset.mem_range.mp hr) i.2⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩, rfl⟩)
            rw [hbij, Finset.card_range]
          have hle := Finset.card_le_card hsub2
          rw [hcard_lt] at hle
          omega
        have hcard_lt : (Finset.univ.filter fun i : Fin n => i.1 < k).card = k := by
          have hbij : (Finset.univ.filter fun i : Fin n => i.1 < k).card = (Finset.range k).card := by
            refine Finset.card_bij (fun j _ => j.1)
              (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
              (fun j₁ _ j₂ _ h => Fin.ext h)
              (fun r hr => ⟨⟨r, lt_of_lt_of_le (Finset.mem_range.mp hr) (by omega)⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩, rfl⟩)
          rw [hbij, Finset.card_range]
        exact (Finset.eq_of_subset_of_card_le (fun i hi => hlt_mem i (Finset.mem_filter.mp hi).2)
          (by rw [hcard_lt])).symm
      have hN_eq : N = Finset.univ.filter fun i : Fin n => k ≤ i.1 := by
        ext i
        have hmem_iff : i ∈ N ↔ i ∉ P := by
          simp [P, N, not_le]
        rw [hmem_iff, hP_eq]
        simp [not_lt]
      have hsinh_mono : Monotone Real.sinh := by
        intro a b hab
        rw [Real.sinh_eq, Real.sinh_eq]
        have h1 : Real.exp a ≤ Real.exp b := Real.exp_le_exp.mpr hab
        have h2 : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
        linarith
      -- Sum splits on `P` and `N`:
      set S_pos : ℝ := ∑ i ∈ P, Real.sinh (α * z i)
      set S_neg : ℝ := ∑ i ∈ N, Real.sinh (-(α * z i))
      have hSabs_eq : ∑ i : Fin n, Real.sinh (α * |z i|) = S_pos + S_neg := by
        rw [← hunion, Finset.sum_union hdisj]
        congr 1
        · refine Finset.sum_congr rfl fun i hi => ?_
          rw [abs_of_nonneg (Finset.mem_filter.mp hi).2]
        · refine Finset.sum_congr rfl fun i hi => ?_
          rw [abs_of_neg (Finset.mem_filter.mp hi).2, mul_neg]
      have hS_split :
          ∑ i : Fin n, (-rankBias n i) * Real.sinh (α * z i) =
            (∑ i ∈ P, (-rankBias n i) * Real.sinh (α * z i)) +
            (∑ i ∈ N, rankBias n i * Real.sinh (-(α * z i))) := by
        rw [← hunion, Finset.sum_union hdisj]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Real.sinh_neg]; ring
      -- Chebyshev on `P` and `N`:
      have hcheb_P : ((m : ℝ) / (n : ℝ)) * S_pos ≤ ∑ i ∈ P, (-rankBias n i) * Real.sinh (α * z i) := by
        by_cases hk0 : k = 0
        · have hP0 : P = ∅ := Finset.card_eq_zero.mp hk0
          simp [S_pos, hP0]
        · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
          have hc := chebyshev_sum_ge P (fun i => -rankBias n i) (fun i => Real.sinh (α * z i))
            (fun i _ j _ => by
              by_cases hij : i ≤ j
              · have h1 : -rankBias n j ≤ -rankBias n i := by
                  unfold rankBias
                  have : (i.1 : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast hij
                  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
                  have : (2 * (i.1 : ℝ) + 1) / (n : ℝ) ≤ (2 * (j.1 : ℝ) + 1) / (n : ℝ) :=
                    div_le_div_of_nonneg_right (by linarith) (le_of_lt hn_pos)
                  linarith
                have h2 : Real.sinh (α * z j) ≤ Real.sinh (α * z i) :=
                  hsinh_mono (mul_le_mul_of_nonneg_left (hz_anti hij) (le_of_lt hα))
                exact mul_nonneg (by linarith) (by linarith)
              · have hji : j ≤ i := le_of_not_ge hij
                have h1 : -rankBias n i ≤ -rankBias n j := by
                  unfold rankBias
                  have : (j.1 : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast hji
                  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
                  have : (2 * (j.1 : ℝ) + 1) / (n : ℝ) ≤ (2 * (i.1 : ℝ) + 1) / (n : ℝ) :=
                    div_le_div_of_nonneg_right (by linarith) (le_of_lt hn_pos)
                  linarith
                have h2 : Real.sinh (α * z i) ≤ Real.sinh (α * z j) :=
                  hsinh_mono (mul_le_mul_of_nonneg_left (hz_anti hji) (le_of_lt hα))
                exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
          have hsum_rb : ∑ i ∈ P, (-rankBias n i) = (k : ℝ) * (m : ℝ) / (n : ℝ) := by
            rw [hP_eq, sum_neg_rankBias_prefix hn (by omega)]
            have hm_eq : (m : ℝ) = (n : ℝ) - (k : ℝ) := by
              have : (k : ℝ) + (m : ℝ) = (n : ℝ) := by exact_mod_cast hkm
              linarith
            rw [hm_eq]
          rw [hsum_rb] at hc
          have hrew : (k : ℝ) * (m : ℝ) / (n : ℝ) * S_pos = (k : ℝ) * (((m : ℝ) / (n : ℝ)) * S_pos) := by ring
          rw [hrew] at hc
          exact le_of_mul_le_mul_left hc hk_pos
      have hcheb_N : ((k : ℝ) / (n : ℝ)) * S_neg ≤ ∑ i ∈ N, rankBias n i * Real.sinh (-(α * z i)) := by
        by_cases hm0 : m = 0
        · have hN0 : N = ∅ := Finset.card_eq_zero.mp hm0
          simp [S_neg, hN0]
        · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
          have hc := chebyshev_sum_ge N (fun i => rankBias n i) (fun i => Real.sinh (-(α * z i)))
            (fun i _ j _ => by
              by_cases hij : i ≤ j
              · have h1 : rankBias n i ≤ rankBias n j := by
                  unfold rankBias
                  have : (i.1 : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast hij
                  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
                  have hnum : 2 * (i.1 : ℝ) + 1 ≤ 2 * (j.1 : ℝ) + 1 := by linarith
                  linarith [div_le_div_of_nonneg_right hnum (le_of_lt hn_pos)]
                have h2 : Real.sinh (-(α * z i)) ≤ Real.sinh (-(α * z j)) :=
                  hsinh_mono (by linarith [mul_le_mul_of_nonneg_left (hz_anti hij) (le_of_lt hα)])
                exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
              · have hji : j ≤ i := le_of_not_ge hij
                have h1 : rankBias n j ≤ rankBias n i := by
                  unfold rankBias
                  have : (j.1 : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast hji
                  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
                  have hnum : 2 * (j.1 : ℝ) + 1 ≤ 2 * (i.1 : ℝ) + 1 := by linarith
                  linarith [div_le_div_of_nonneg_right hnum (le_of_lt hn_pos)]
                have h2 : Real.sinh (-(α * z j)) ≤ Real.sinh (-(α * z i)) :=
                  hsinh_mono (by linarith [mul_le_mul_of_nonneg_left (hz_anti hji) (le_of_lt hα)])
                exact mul_nonneg (by linarith) (by linarith))
          have hsum_rb : ∑ i ∈ N, rankBias n i = (m : ℝ) * (k : ℝ) / (n : ℝ) := by
            have htot : ∑ i ∈ P, rankBias n i + ∑ i ∈ N, rankBias n i = 0 := by
              rw [← Finset.sum_union hdisj, hunion]; exact sum_rankBias_univ hn
            have hp_sum : ∑ i ∈ P, (-rankBias n i) = (k : ℝ) * (m : ℝ) / (n : ℝ) := by
              rw [hP_eq, sum_neg_rankBias_prefix hn (by omega)]
              have hm_eq : (m : ℝ) = (n : ℝ) - (k : ℝ) := by
                have : (k : ℝ) + (m : ℝ) = (n : ℝ) := by exact_mod_cast hkm
                linarith
              rw [hm_eq]
            rw [Finset.sum_neg_distrib] at hp_sum
            have hcomm : (k : ℝ) * (m : ℝ) / (n : ℝ) = (m : ℝ) * (k : ℝ) / (n : ℝ) := by ring
            linarith
          rw [hsum_rb] at hc
          have hrew : (m : ℝ) * (k : ℝ) / (n : ℝ) * S_neg = (m : ℝ) * (((k : ℝ) / (n : ℝ)) * S_neg) := by ring
          rw [hrew] at hc
          exact le_of_mul_le_mul_left hc hm_pos
      have hSpos_nn : 0 ≤ S_pos :=
        Finset.sum_nonneg fun i hi => by
          have : 0 ≤ α * z i := mul_nonneg (le_of_lt hα) (Finset.mem_filter.mp hi).2
          have := hsinh_mono this; rwa [Real.sinh_zero] at this
      have hSneg_nn : 0 ≤ S_neg :=
        Finset.sum_nonneg fun i hi => by
          have : 0 ≤ -(α * z i) := by
            have := (Finset.mem_filter.mp hi).2; nlinarith
          have := hsinh_mono this; rwa [Real.sinh_zero] at this
      -- Now split: Case 1 (`n ≤ 16 * m`) vs Case 2 (`16 * m < n`)!
      by_cases hm_big : n ≤ 16 * m
      · have hkn_ge : (1 / 16 : ℝ) ≤ (k : ℝ) / (n : ℝ) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          linarith
        have hmn_ge : (1 / 16 : ℝ) ≤ (m : ℝ) / (n : ℝ) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          have : (n : ℝ) ≤ 16 * (m : ℝ) := by exact_mod_cast hm_big
          linarith
        rw [hSabs_eq, hS_split]
        have h1 : (1 / 16 : ℝ) * S_pos ≤ ((m : ℝ) / (n : ℝ)) * S_pos :=
          mul_le_mul_of_nonneg_right hmn_ge hSpos_nn
        have h2 : (1 / 16 : ℝ) * S_neg ≤ ((k : ℝ) / (n : ℝ)) * S_neg :=
          mul_le_mul_of_nonneg_right hkn_ge hSneg_nn
        have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith
      · -- Case 2: `16 * m < n`. If `m = 0`, all `z i ≥ 0` and `∑ z i = 0`, so all `z i = 0`!
        by_cases hm0 : m = 0
        · have hN0 : N = ∅ := Finset.card_eq_zero.mp hm0
          have hP_all : P = Finset.univ := by rw [← hunion, hN0, Finset.union_empty]
          have hall0 : ∀ i : Fin n, z i = 0 := by
            have hnn : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ z i := fun i _ => by
              have : i ∈ P := by rw [hP_all]; exact Finset.mem_univ i
              exact (Finset.mem_filter.mp this).2
            intro i
            exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hz_sum0 i (Finset.mem_univ i)
          have h0_l : ∑ i : Fin n, Real.sinh (α * |z i|) = 0 := by simp [hall0]
          have h0_r : ∑ i : Fin n, (-rankBias n i) * Real.sinh (α * z i) = 0 := by simp [hall0]
          rw [h0_l, h0_r]
          have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          linarith
        · -- Now `1 ≤ m` and `16 * m < n`, hence `17 ≤ n`, `r := n / 8 ≥ 2`, `r < k`!
          have hn17 : 17 ≤ n := by omega
          let r : ℕ := n / 8
          have hr_lt_k : r < k := by omega
          let rIdx : Fin n := ⟨r, by omega⟩
          set A : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.1 < r
          set B : Finset (Fin n) := Finset.univ.filter fun i : Fin n => r ≤ i.1 ∧ i.1 < k
          have hAB_disj : Disjoint A B := by
            refine Finset.disjoint_left.mpr fun i h1 h2 => ?_
            have a := (Finset.mem_filter.mp h1).2
            have b := (Finset.mem_filter.mp h2).2.1
            omega
          have hAB_eq : A ∪ B = P := by
            rw [hP_eq]; ext i; simp [A, B]; omega
          set S_A : ℝ := ∑ i ∈ A, Real.sinh (α * z i)
          set S_B : ℝ := ∑ i ∈ B, Real.sinh (α * z i)
          have hSP_split : S_pos = S_A + S_B := by
            dsimp only [S_pos]; rw [← hAB_eq, Finset.sum_union hAB_disj]
          have hSA_nn : 0 ≤ S_A := Finset.sum_nonneg fun i hi => by
            have hiP : i ∈ P := by rw [← hAB_eq]; exact Finset.mem_union_left _ hi
            have := hsinh_mono (mul_nonneg (le_of_lt hα) (Finset.mem_filter.mp hiP).2)
            rwa [Real.sinh_zero] at this
          have hSB_nn : 0 ≤ S_B := Finset.sum_nonneg fun i hi => by
            have hiP : i ∈ P := by rw [← hAB_eq]; exact Finset.mem_union_right _ hi
            have := hsinh_mono (mul_nonneg (le_of_lt hα) (Finset.mem_filter.mp hiP).2)
            rwa [Real.sinh_zero] at this
          have hA_ge : (3 / 4 : ℝ) * S_A ≤ ∑ i ∈ A, (-rankBias n i) * Real.sinh (α * z i) := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun i hi => ?_
            have hir : i.1 < r := (Finset.mem_filter.mp hi).2
            have hrb : (3 / 4 : ℝ) ≤ -rankBias n i := by
              unfold rankBias
              have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
              have hnat : 4 * (2 * i.1 + 1) ≤ n := by omega
              have hnatR : (4 : ℝ) * (2 * (i.1 : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hnat
              have hdiv : (2 * (i.1 : ℝ) + 1) / (n : ℝ) ≤ 1 / 4 := by
                rw [div_le_div_iff₀ hn_pos (by norm_num)]; linarith
              linarith
            have hiP : i ∈ P := by rw [← hAB_eq]; exact Finset.mem_union_left _ hi
            have hsh_nn : 0 ≤ Real.sinh (α * z i) := by
              have := hsinh_mono (mul_nonneg (le_of_lt hα) (Finset.mem_filter.mp hiP).2)
              rwa [Real.sinh_zero] at this
            exact mul_le_mul_of_nonneg_right hrb hsh_nn
          have hB_ge : -S_B ≤ ∑ i ∈ B, (-rankBias n i) * Real.sinh (α * z i) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_le_sum fun i hi => ?_
            have hrb : (-1 : ℝ) ≤ -rankBias n i := by
              unfold rankBias
              have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
              have hnat : 2 * i.1 + 1 ≤ 2 * n := by omega
              have hdiv : (2 * (i.1 : ℝ) + 1) / (n : ℝ) ≤ 2 := by
                rw [div_le_iff₀ hn_pos]; exact_mod_cast hnat
              linarith
            have hiP : i ∈ P := by rw [← hAB_eq]; exact Finset.mem_union_right _ hi
            have hsh_nn : 0 ≤ Real.sinh (α * z i) := by
              have := hsinh_mono (mul_nonneg (le_of_lt hα) (Finset.mem_filter.mp hiP).2)
              rwa [Real.sinh_zero] at this
            have hmul := mul_le_mul_of_nonneg_right hrb hsh_nn
            linarith
          have hP_ge : (3 / 4 : ℝ) * S_A - S_B ≤ ∑ i ∈ P, (-rankBias n i) * Real.sinh (α * z i) := by
            rw [← hAB_eq, Finset.sum_union hAB_disj]; linarith
          have hN_ge : (15 / 16 : ℝ) * S_neg ≤ ∑ i ∈ N, rankBias n i * Real.sinh (-(α * z i)) := by
            have hk15 : (15 / 16 : ℝ) ≤ (k : ℝ) / (n : ℝ) := by
              rw [div_le_div_iff₀ (by norm_num) (by positivity)]
              have hnat : 15 * n ≤ k * 16 := by omega
              exact_mod_cast hnat
            exact le_trans (mul_le_mul_of_nonneg_right hk15 hSneg_nn) hcheb_N
          -- Bound `S_B` using `u := α * z rIdx`:
          set u : ℝ := α * z rIdx
          have hrIdx_mem : rIdx ∈ P := by rw [hP_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_lt_k⟩
          have hu_nn : 0 ≤ u := mul_nonneg (le_of_lt hα) (Finset.mem_filter.mp hrIdx_mem).2
          have hSB_le_n : S_B ≤ (n : ℝ) * Real.sinh u := by
            calc
              S_B ≤ ∑ _i ∈ B, Real.sinh u := Finset.sum_le_sum fun i hi => by
                have hir : rIdx ≤ i := Fin.mk_le_mk.mpr (Finset.mem_filter.mp hi).2.1
                exact hsinh_mono (mul_le_mul_of_nonneg_left (hz_anti hir) (le_of_lt hα))
              _ = (B.card : ℝ) * Real.sinh u := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (n : ℝ) * Real.sinh u := by
                have hBc : B.card ≤ n := by
                  calc B.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
                    _ = n := by simp
                have hsh_nn : 0 ≤ Real.sinh u := by
                  have := hsinh_mono hu_nn; rwa [Real.sinh_zero] at this
                exact mul_le_mul_of_nonneg_right (by exact_mod_cast hBc) hsh_nn
          by_cases hu4 : u < 4
          · have hSB_const : S_B ≤ 28 * (n : ℝ) := by
              have h1 : Real.sinh u ≤ Real.sinh 4 := hsinh_mono (le_of_lt hu4)
              have h2 : Real.sinh 4 < 28 := cosh_sinh_four_bounds.2
              have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
              nlinarith
            rw [hSabs_eq, hS_split, hSP_split]
            linarith
          · have hu_ge4 : 4 ≤ u := not_lt.mp hu4
            -- Lower-bound `S_neg` via Jensen on `N` + `sinh(λ u) / λ ≥ cosh u * sinh u`!
            have hY_eq : ∑ i ∈ N, (-(α * z i)) = ∑ i ∈ P, (α * z i) := by
              have h0 : ∑ i ∈ P, (α * z i) + ∑ i ∈ N, (α * z i) = 0 := by
                rw [← Finset.sum_union hdisj, hunion, ← Finset.mul_sum, hz_sum0, mul_zero]
              rw [Finset.sum_neg_distrib]; linarith
            let A1 : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.1 ≤ r
            have hA1_sub : A1 ⊆ P := by
              rw [hP_eq]; intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have := (Finset.mem_filter.mp hi).2; omega⟩
            have hA1_card : A1.card = r + 1 := by
              have hbij : A1.card = (Finset.range (r + 1)).card := by
                refine Finset.card_bij (fun i _ => i.1)
                  (fun i hi => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hi).2; omega))
                  (fun i₁ _ i₂ _ h => Fin.ext h)
                  (fun t ht => ⟨⟨t, by have := Finset.mem_range.mp ht; omega⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                      dsimp only; have := Finset.mem_range.mp ht; omega⟩, rfl⟩)
              rw [hbij, Finset.card_range]
            have hY_ge : ((r + 1 : ℕ) : ℝ) * u ≤ ∑ i ∈ N, (-(α * z i)) := by
              rw [hY_eq]
              calc
                ((r + 1 : ℕ) : ℝ) * u = ∑ _i ∈ A1, u := by
                  rw [Finset.sum_const, hA1_card, nsmul_eq_mul]
                _ ≤ ∑ i ∈ A1, (α * z i) := Finset.sum_le_sum fun i hi =>
                  mul_le_mul_of_nonneg_left
                    (hz_anti (Fin.mk_le_mk.mpr (Finset.mem_filter.mp hi).2)) (le_of_lt hα)
                _ ≤ ∑ i ∈ P, (α * z i) := Finset.sum_le_sum_of_subset_of_nonneg hA1_sub fun i hi _ =>
                  mul_nonneg (le_of_lt hα) (Finset.mem_filter.mp hi).2
            have hN_ne : N.Nonempty := Finset.card_pos.mp (by omega)
            have hjensen := sinh_jensen_finset N hN_ne (fun i => -(α * z i)) (fun i hi => by
              have := (Finset.mem_filter.mp hi).2; nlinarith)
            have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
            set lam : ℝ := ((r + 1 : ℕ) : ℝ) / (m : ℝ)
            have hlam_ge2 : 2 ≤ lam := by
              dsimp only [lam]
              rw [le_div_iff₀ hm_pos]
              have hnat : 2 * m ≤ r + 1 := by omega
              exact_mod_cast hnat
            have harg_ge : lam * u ≤ (∑ i ∈ N, (-(α * z i))) / (m : ℝ) := by
              dsimp only [lam]
              rw [div_mul_eq_mul_div]
              exact div_le_div_of_nonneg_right hY_ge (le_of_lt hm_pos)
            have hSneg_ge_3SB : 3 * S_B ≤ S_neg := by
              have hsh_div := sinh_div_ge_cosh_mul_sinh hu_nn hlam_ge2
              have hcosh_ge24 : (24 : ℝ) ≤ Real.cosh u := by
                have hcosh_mono : Real.cosh 4 ≤ Real.cosh u := by
                  have hd : ∀ s ∈ Set.Icc (4 : ℝ) u, HasDerivAt Real.cosh (Real.sinh s) s :=
                    fun s _ => hasDerivAt_cosh_real s
                  have hm' : MonotoneOn Real.cosh (Set.Icc 4 u) :=
                    monotoneOn_of_deriv_nonneg (convex_Icc 4 u)
                      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
                      (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
                      (fun s hs => by
                        rw [(hd s (interior_subset hs)).deriv, Real.sinh_eq]
                        have hs0 : 0 ≤ s := by linarith [(interior_subset hs).1]
                        linarith [Real.exp_le_exp.mpr (show -s ≤ s by linarith)])
                  exact hm' (Set.left_mem_Icc.mpr hu_ge4) (Set.right_mem_Icc.mpr hu_ge4) hu_ge4
                linarith [cosh_sinh_four_bounds.1]
              have hr1_ge : (n : ℝ) / 8 ≤ ((r + 1 : ℕ) : ℝ) := by
                have hnat : n ≤ 8 * (r + 1) := by omega
                have hnatR : (n : ℝ) ≤ 8 * ((r + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
                linarith
              have hsh_nn : 0 ≤ Real.sinh u := by
                have := hsinh_mono hu_nn; rwa [Real.sinh_zero] at this
              have hm_mul : ((r + 1 : ℕ) : ℝ) * (Real.cosh u * Real.sinh u) ≤ (m : ℝ) * Real.sinh (lam * u) := by
                have h1 := mul_le_mul_of_nonneg_left hsh_div (show 0 ≤ ((r + 1 : ℕ) : ℝ) by positivity)
                have h2 : ((r + 1 : ℕ) : ℝ) * (Real.sinh (lam * u) / lam) = (m : ℝ) * Real.sinh (lam * u) := by
                  dsimp only [lam]
                  have hr1_ne : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
                  field_simp [hr1_ne, ne_of_gt hm_pos]
                linarith
              have hSneg_big : ((r + 1 : ℕ) : ℝ) * (Real.cosh u * Real.sinh u) ≤ S_neg :=
                le_trans hm_mul (le_trans (mul_le_mul_of_nonneg_left (hsinh_mono harg_ge) (le_of_lt hm_pos)) hjensen)
              have h3n : 3 * ((n : ℝ) * Real.sinh u) ≤ ((r + 1 : ℕ) : ℝ) * (Real.cosh u * Real.sinh u) := by
                have h1 : 3 * (n : ℝ) ≤ ((r + 1 : ℕ) : ℝ) * 24 := by linarith
                have h2 : ((r + 1 : ℕ) : ℝ) * 24 ≤ ((r + 1 : ℕ) : ℝ) * Real.cosh u :=
                  mul_le_mul_of_nonneg_left hcosh_ge24 (by positivity)
                nlinarith
              linarith
            rw [hSabs_eq, hS_split, hSP_split]
            have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
            linarith
    -- Now dispatch `k ≥ n / 16` directly, or `k < n / 16` via reversal `z_i = -y_{n - 1 - i}`!
    by_cases hk : (n : ℝ) ≤ 16 * ((Finset.univ.filter fun i : Fin n => 0 ≤ y i).card : ℝ)
    · exact hmain y hanti hsum0 hk
    · let z : Fin n → ℝ := fun i => -y i.rev
      have hz_anti : Antitone z := by
        intro i j hij
        dsimp only [z]
        have hrev : j.rev ≤ i.rev := Fin.rev_le_rev.mpr hij
        linarith [hanti hrev]
      have hz_sum0 : ∑ i : Fin n, z i = 0 := by
        dsimp only [z]
        have hrev : ∑ i : Fin n, y i.rev = ∑ i : Fin n, y i := Equiv.sum_comp Fin.revPerm y
        rw [Finset.sum_neg_distrib, hrev, hsum0, neg_zero]
      have hzk_ge : (n : ℝ) ≤ 16 * ((Finset.univ.filter fun i : Fin n => 0 ≤ z i).card : ℝ) := by
        have hcomp :
            (Finset.univ.filter fun i : Fin n => ¬ (0 ≤ y i)).card ≤
              (Finset.univ.filter fun i : Fin n => 0 ≤ z i).card := by
          have hbij :
              (Finset.univ.filter fun i : Fin n => ¬ (0 ≤ y i)).card =
                (Finset.univ.filter fun i : Fin n => 0 < z i).card := by
            refine Finset.card_bij (fun i _ => i.rev)
              (fun i hi => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le, z, Fin.rev_rev] at hi ⊢
                linarith)
              (fun i₁ _ i₂ _ h => Fin.rev_injective h)
              (fun j hj => ⟨j.rev, by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le, z] at hj ⊢
                linarith, Fin.rev_rev j⟩)
          rw [hbij]
          refine Finset.card_le_card fun i hi => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact le_of_lt hi
        have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
          (fun i : Fin n => 0 ≤ y i)
        rw [Finset.card_univ, Fintype.card_fin] at htot
        have htotR :
            ((Finset.univ.filter fun i : Fin n => 0 ≤ y i).card : ℝ) +
              ((Finset.univ.filter fun i : Fin n => ¬ (0 ≤ y i)).card : ℝ) = (n : ℝ) := by
          exact_mod_cast htot
        have hcompR :
            ((Finset.univ.filter fun i : Fin n => ¬ (0 ≤ y i)).card : ℝ) ≤
              ((Finset.univ.filter fun i : Fin n => 0 ≤ z i).card : ℝ) := by exact_mod_cast hcomp
        linarith
      have hres := hmain z hz_anti hz_sum0 hzk_ge
      have hlhs : ∑ i : Fin n, Real.sinh (α * |z i|) = ∑ i : Fin n, Real.sinh (α * |y i|) := by
        dsimp only [z]
        simp_rw [abs_neg]
        exact Equiv.sum_comp Fin.revPerm (fun i => Real.sinh (α * |y i|))
      have hrhs :
          ∑ i : Fin n, (-rankBias n i) * Real.sinh (α * z i) =
            ∑ i : Fin n, (-rankBias n i) * Real.sinh (α * y i) := by
        have hrb_rev : ∀ i : Fin n, -rankBias n i = rankBias n i.rev := by
          intro i
          unfold rankBias
          have hval : (i.rev.1 : ℝ) = (n : ℝ) - 1 - (i.1 : ℝ) := by
            rw [Fin.val_rev]
            have : i.1 + 1 ≤ n := i.2
            have h1 : ((n - (i.1 + 1) : ℕ) : ℝ) = (n : ℝ) - ((i.1 + 1 : ℕ) : ℝ) :=
              Nat.cast_sub this
            rw [h1]; push_cast; ring
          rw [hval]
          have hn_ne : (n : ℝ) ≠ 0 := by positivity
          field_simp [hn_ne]; ring
        have hterm : ∀ i : Fin n,
            (-rankBias n i) * Real.sinh (α * z i) = (-rankBias n i.rev) * Real.sinh (α * y i.rev) := by
          intro i
          dsimp only [z]
          rw [mul_neg, Real.sinh_neg, hrb_rev i]
          ring
        simp_rw [hterm]
        exact Equiv.sum_comp Fin.revPerm (fun i => (-rankBias n i) * Real.sinh (α * y i))
      rwa [hlhs, hrhs] at hres
  -- Convert `∑ sinh (α |y i|)` to `∑ cosh (α y i) - n`:
  have hcosh_le : ∑ i : Fin n, Real.cosh (α * y i) ≤ ∑ i : Fin n, Real.sinh (α * |y i|) + (n : ℝ) := by
    have h1 : ∑ i : Fin n, Real.cosh (α * y i) ≤ ∑ i : Fin n, (Real.sinh (α * |y i|) + 1) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have heq : Real.cosh (α * y i) = Real.cosh (α * |y i|) := by
        by_cases hy : 0 ≤ y i
        · rw [abs_of_nonneg hy]
        · rw [abs_of_neg (not_le.mp hy), mul_neg, Real.cosh_neg]
      rw [heq]
      exact (sinh_elementary_bounds (mul_nonneg (le_of_lt hα) (abs_nonneg _))).1
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at h1
    exact h1
  linarith

/-- Elementary exponential Taylor brackets on `[0, 1/4]`:
`x ≤ e^x - 1 ≤ x + x^2`, `e^{-x} ≤ 1 - x + x^2 / 2`, and `3/4 * x ≤ 1 - e^{-x}`. -/
theorem exp_taylor_brackets {x : ℝ} (hx0 : 0 ≤ x) (hx4 : x ≤ 1 / 4) :
    x ≤ Real.exp x - 1 ∧
    Real.exp x - 1 ≤ x + x ^ 2 ∧
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 ∧
    (3 / 4 : ℝ) * x ≤ 1 - Real.exp (-x) := by
  have h1 : x ≤ Real.exp x - 1 := by linarith [Real.add_one_le_exp x]
  have h2 : Real.exp x - 1 ≤ x + x ^ 2 := by
    -- `Real.exp_bound` or `exp x ≤ 1 / (1 - x) ≤ 1 + x + x^2`? Check: `(1 + x + x^2)(1 - x) = 1 - x^3`!
    -- Even better: `exp(-x) ≥ 1 - x` (`add_one_le_exp (-x)`), so `exp x = 1 / exp(-x) ≤ 1 / (1 - x)`!
    -- And for `0 ≤ x ≤ 1/2`, `1 / (1 - x) ≤ 1 + x + 2 x^2`, wait at `x ≤ 1/4`, is `1 / (1 - x) ≤ 1 + x + x^2`?
    -- `(1 + x + x^2)(1 - x) = 1 - x^3 < 1`, no `1 / (1 - x) = 1 + x + x^2 + x^3/(1-x)`!
    -- So instead prove `exp x ≤ 1 + x + x^2` on `[0, 1/4]` by MVT on `g(t) = 1 + t + t^2 - exp t`:
    -- `g'(t) = 1 + 2t - exp t`; wait `1 + 2t ≥ 1/(1-t) ≥ exp t` iff `(1+2t)(1-t) = 1 + t - 2t^2 ≥ 1` iff `t ≤ 1/2`!
    let g : ℝ → ℝ := fun t => 1 + t + t ^ 2 - Real.exp t
    have hg : ∀ t ∈ Set.Icc (0 : ℝ) x, HasDerivAt g (1 + 2 * t - Real.exp t) t := by
      intro t _
      have h1' : HasDerivAt (fun s => 1 + s + s ^ 2) (0 + 1 + 2 * t) t := by
        have := ((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id' t)).fun_add (hasDerivAt_pow 2 t)
        simpa using this
      convert h1'.fun_sub (Real.hasDerivAt_exp t) using 1; ring
    have hm : MonotoneOn g (Set.Icc 0 x) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
        (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hg t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [(hg t (interior_subset ht)).deriv]
          have ht0 : 0 ≤ t := (interior_subset ht).1
          have ht4 : t ≤ 1 / 4 := le_trans (interior_subset ht).2 hx4
          have hexp_inv : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
          have hmul : (1 - t) * Real.exp t ≤ 1 := by
            have := mul_le_mul_of_nonneg_right hexp_inv (le_of_lt (Real.exp_pos t))
            rwa [Real.exp_neg, inv_mul_cancel₀ (ne_of_gt (Real.exp_pos t))] at this
          have hle : Real.exp t ≤ 1 + 2 * t := by
            have h1t_pos : 0 < 1 - t := by linarith
            have hprod : (1 - t) * Real.exp t ≤ (1 - t) * (1 + 2 * t) := by nlinarith
            exact le_of_mul_le_mul_left hprod h1t_pos
          linarith)
    have hge := hm (Set.left_mem_Icc.mpr hx0) (Set.right_mem_Icc.mpr hx0) hx0
    dsimp only [g] at hge
    simp only [Real.exp_zero] at hge
    linarith
  have h3 : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
    let g : ℝ → ℝ := fun t => 1 - t + t ^ 2 / 2 - Real.exp (-t)
    have hg : ∀ t ∈ Set.Icc (0 : ℝ) x, HasDerivAt g (-1 + t + Real.exp (-t)) t := by
      intro t _
      have h1' : HasDerivAt (fun s => 1 - s + s ^ 2 / 2) (0 - 1 + 2 * t / 2) t := by
        have := ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)).fun_add
          ((hasDerivAt_pow 2 t).div_const 2)
        simpa using this
      have h2' : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
        have h := (hasDerivAt_neg t).exp
        convert h using 1; ring
      convert h1'.fun_sub h2' using 1; ring
    have hm : MonotoneOn g (Set.Icc 0 x) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
        (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hg t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [(hg t (interior_subset ht)).deriv]
          linarith [Real.add_one_le_exp (-t)])
    have hge := hm (Set.left_mem_Icc.mpr hx0) (Set.right_mem_Icc.mpr hx0) hx0
    dsimp only [g] at hge
    simp only [neg_zero, Real.exp_zero] at hge
    linarith
  have h4 : (3 / 4 : ℝ) * x ≤ 1 - Real.exp (-x) := by nlinarith
  exact ⟨h1, h2, h3, h4⟩

/-- **Full `Peres–Talwar–Wieder '15` Hyperbolic `cosh`-Potential Contraction Theorem
(`ptw15_cosh_potential_contraction`):**
For every `n ≥ 1`, every `β ∈ (0, 1]`, `α := β / 128`, and every antitone zero-sum normalized load
vector `y : Fin n → ℝ`:
`𝔼[coshPot α (normStep y k)] ≤ (1 - β^2 / (4096 * n)) * coshPot α y + 54 * β^2 / 128`. -/
theorem ptw15_cosh_potential_contraction {n : ℕ} (hn : 1 ≤ n) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (y : Fin n → ℝ)
    (hanti : Antitone y) (hsum0 : ∑ i : Fin n, y i = 0) :
    let α : ℝ := β / 128
    onePlusBetaExpect β y (coshPot α) ≤
      (1 - β ^ 2 / (4096 * (n : ℝ))) * coshPot α y + 54 * β ^ 2 / 128 := by
  intro α
  have hα_pos : 0 < α := by positivity
  have hα_le4 : α ≤ 1 / 4 := by dsimp only [α]; linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hαn_pos : 0 < α / (n : ℝ) := div_pos hα_pos hn_pos
  have hαn_le4 : α / (n : ℝ) ≤ 1 / 4 := le_trans (div_le_self (le_of_lt hα_pos) hn_ge1) hα_le4
  have hbr := exp_taylor_brackets (le_of_lt hα_pos) hα_le4
  have hbrn := exp_taylor_brackets (le_of_lt hαn_pos) hαn_le4
  -- Linearity of `onePlusBetaExpect`:
  have hsplit_exp :
      onePlusBetaExpect β y (coshPot α) =
        onePlusBetaExpect β y (phiPot α) + onePlusBetaExpect β y (psiPot α) := by
    unfold onePlusBetaExpect coshPot
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hsplit_exp, onePlusBetaExpect_phiPot hn β α y, onePlusBetaExpect_psiPot hn β α y]
  -- Decompose `∑ p_k e^{±α y_k}` via `rankProb = 1/n + (β/n) rankBias`:
  have hphi_sum :
      ∑ k : Fin n, rankProb β n k * Real.exp (α * y k) =
        phiPot α y / (n : ℝ) + (β / (n : ℝ)) * ∑ k : Fin n, rankBias n k * Real.exp (α * y k) := by
    simp_rw [rankProb_eq_unif_add_bias hn β]
    have h1 :
        ∑ k : Fin n, (1 / (n : ℝ) + β / (n : ℝ) * rankBias n k) * Real.exp (α * y k) =
          ∑ k : Fin n, (1 / (n : ℝ)) * Real.exp (α * y k) +
          ∑ k : Fin n, (β / (n : ℝ)) * (rankBias n k * Real.exp (α * y k)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [h1, ← Finset.mul_sum, ← Finset.mul_sum, one_div_mul_eq_div]
    rfl
  have hpsi_sum :
      ∑ k : Fin n, rankProb β n k * Real.exp (-(α * y k)) =
        psiPot α y / (n : ℝ) + (β / (n : ℝ)) * ∑ k : Fin n, rankBias n k * Real.exp (-(α * y k)) := by
    simp_rw [rankProb_eq_unif_add_bias hn β]
    have h1 :
        ∑ k : Fin n, (1 / (n : ℝ) + β / (n : ℝ) * rankBias n k) * Real.exp (-(α * y k)) =
          ∑ k : Fin n, (1 / (n : ℝ)) * Real.exp (-(α * y k)) +
          ∑ k : Fin n, (β / (n : ℝ)) * (rankBias n k * Real.exp (-(α * y k))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [h1, ← Finset.mul_sum, ← Finset.mul_sum, one_div_mul_eq_div]
    rfl
  -- Sign of Chebyshev sums: `∑ rankBias * e^{α y} ≤ 0` and `∑ rankBias * e^{-α y} ≥ 0`:
  have hcheb_phi : ∑ k : Fin n, rankBias n k * Real.exp (α * y k) ≤ 0 := by
    have hc := chebyshev_sum_ge (Finset.univ : Finset (Fin n)) (fun k => -rankBias n k)
      (fun k => Real.exp (α * y k)) (fun i _ j _ => by
        by_cases hij : i ≤ j
        · have h1 : -rankBias n j ≤ -rankBias n i := by
            unfold rankBias
            have : (i.1 : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast hij
            have hnum : 2 * (i.1 : ℝ) + 1 ≤ 2 * (j.1 : ℝ) + 1 := by linarith
            linarith [div_le_div_of_nonneg_right hnum (le_of_lt hn_pos)]
          have h2 : Real.exp (α * y j) ≤ Real.exp (α * y i) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hanti hij) (le_of_lt hα_pos))
          exact mul_nonneg (by linarith) (by linarith)
        · have hji : j ≤ i := le_of_not_ge hij
          have h1 : -rankBias n i ≤ -rankBias n j := by
            unfold rankBias
            have : (j.1 : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast hji
            have hnum : 2 * (j.1 : ℝ) + 1 ≤ 2 * (i.1 : ℝ) + 1 := by linarith
            linarith [div_le_div_of_nonneg_right hnum (le_of_lt hn_pos)]
          have h2 : Real.exp (α * y i) ≤ Real.exp (α * y j) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hanti hji) (le_of_lt hα_pos))
          exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
    have h0 : ∑ k : Fin n, (-rankBias n k) = 0 := by
      rw [Finset.sum_neg_distrib, sum_rankBias_univ hn, neg_zero]
    rw [h0, zero_mul] at hc
    have hneg : ∑ k : Fin n, (-rankBias n k) * Real.exp (α * y k) =
        -(∑ k : Fin n, rankBias n k * Real.exp (α * y k)) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hneg] at hc
    simp only [Finset.card_univ, Fintype.card_fin] at hc
    have hnn : 0 ≤ -(∑ k : Fin n, rankBias n k * Real.exp (α * y k)) :=
      nonneg_of_mul_nonneg_right hc hn_pos
    linarith
  have hcheb_psi : 0 ≤ ∑ k : Fin n, rankBias n k * Real.exp (-(α * y k)) := by
    have hc := chebyshev_sum_ge (Finset.univ : Finset (Fin n)) (fun k => rankBias n k)
      (fun k => Real.exp (-(α * y k))) (fun i _ j _ => by
        by_cases hij : i ≤ j
        · have h1 : rankBias n i ≤ rankBias n j := by
            unfold rankBias
            have : (i.1 : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast hij
            have hnum : 2 * (i.1 : ℝ) + 1 ≤ 2 * (j.1 : ℝ) + 1 := by linarith
            linarith [div_le_div_of_nonneg_right hnum (le_of_lt hn_pos)]
          have h2 : Real.exp (-(α * y i)) ≤ Real.exp (-(α * y j)) :=
            Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left (hanti hij) (le_of_lt hα_pos)])
          exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
        · have hji : j ≤ i := le_of_not_ge hij
          have h1 : rankBias n j ≤ rankBias n i := by
            unfold rankBias
            have : (j.1 : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast hji
            have hnum : 2 * (j.1 : ℝ) + 1 ≤ 2 * (i.1 : ℝ) + 1 := by linarith
            linarith [div_le_div_of_nonneg_right hnum (le_of_lt hn_pos)]
          have h2 : Real.exp (-(α * y j)) ≤ Real.exp (-(α * y i)) :=
            Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left (hanti hji) (le_of_lt hα_pos)])
          exact mul_nonneg (by linarith) (by linarith))
    rw [sum_rankBias_univ hn, zero_mul] at hc
    simp only [Finset.card_univ, Fintype.card_fin] at hc
    exact nonneg_of_mul_nonneg_right hc hn_pos
  -- Bound main and bias coefficients cleanly:
  have hphi_main :
      Real.exp (-(α / (n : ℝ))) * (1 + (Real.exp α - 1) / (n : ℝ)) ≤ 1 + 2 * α ^ 2 / (n : ℝ) := by
    have h1 : Real.exp (-(α / (n : ℝ))) ≤ 1 - α / (n : ℝ) + (α / (n : ℝ)) ^ 2 / 2 := hbrn.2.2.1
    have h2 : 1 + (Real.exp α - 1) / (n : ℝ) ≤ 1 + (α + α ^ 2) / (n : ℝ) := by
      linarith [div_le_div_of_nonneg_right hbr.2.1 (le_of_lt hn_pos)]
    have hnn2 : 0 ≤ 1 + (Real.exp α - 1) / (n : ℝ) := by
      have : 0 ≤ (Real.exp α - 1) / (n : ℝ) := div_nonneg (by linarith [hbr.1]) (le_of_lt hn_pos)
      linarith
    have hnn1 : 0 ≤ 1 - α / (n : ℝ) + (α / (n : ℝ)) ^ 2 / 2 := by
      have : 0 ≤ (α / (n : ℝ)) ^ 2 / 2 := by positivity
      linarith
    have hprod :
        Real.exp (-(α / (n : ℝ))) * (1 + (Real.exp α - 1) / (n : ℝ)) ≤
          (1 - α / (n : ℝ) + (α / (n : ℝ)) ^ 2 / 2) * (1 + (α + α ^ 2) / (n : ℝ)) :=
      mul_le_mul h1 h2 hnn2 hnn1
    refine le_trans hprod ?_
    have hcube_inv : 1 / ((n : ℝ) ^ 3) ≤ 1 / (n : ℝ) := by
      rw [div_le_div_iff₀ (pow_pos hn_pos 3) hn_pos]
      have : (n : ℝ) ≤ (n : ℝ) ^ 3 := le_self_pow₀ hn_ge1 (by norm_num)
      linarith
    have hexpand :
        (1 - α / (n : ℝ) + (α / (n : ℝ)) ^ 2 / 2) * (1 + (α + α ^ 2) / (n : ℝ)) =
          1 + α ^ 2 * (1 / (n : ℝ)) + (-α ^ 2 / 2 - α ^ 3) * (1 / ((n : ℝ) ^ 2)) +
            (α ^ 3 / 2 + α ^ 4 / 2) * (1 / ((n : ℝ) ^ 3)) := by
      field_simp [ne_of_gt hn_pos]; ring
    rw [hexpand]
    have hα3_nn : 0 ≤ α ^ 3 := pow_nonneg (le_of_lt hα_pos) 3
    have hterm2 : (-α ^ 2 / 2 - α ^ 3) * (1 / ((n : ℝ) ^ 2)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith [sq_nonneg α]) (by positivity)
    have hterm3 : (α ^ 3 / 2 + α ^ 4 / 2) * (1 / ((n : ℝ) ^ 3)) ≤ α ^ 2 * (1 / (n : ℝ)) := by
      have hα3_le : α ^ 3 ≤ α ^ 2 := by
        rw [pow_succ]; exact mul_le_of_le_one_right (sq_nonneg α) (by linarith)
      have hα4_le : α ^ 4 ≤ α ^ 3 := by
        rw [pow_succ]; exact mul_le_of_le_one_right hα3_nn (by linarith)
      have ha : α ^ 3 / 2 + α ^ 4 / 2 ≤ α ^ 2 := by linarith
      calc
        (α ^ 3 / 2 + α ^ 4 / 2) * (1 / ((n : ℝ) ^ 3))
            ≤ α ^ 2 * (1 / ((n : ℝ) ^ 3)) := mul_le_mul_of_nonneg_right ha (by positivity)
        _ ≤ α ^ 2 * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left hcube_inv (sq_nonneg α)
    have hgoal : 2 * α ^ 2 / (n : ℝ) = α ^ 2 * (1 / (n : ℝ)) + α ^ 2 * (1 / (n : ℝ)) := by ring
    linarith
  have hpsi_main :
      Real.exp (α / (n : ℝ)) * (1 + (Real.exp (-α) - 1) / (n : ℝ)) ≤ 1 + 2 * α ^ 2 / (n : ℝ) := by
    have h1 : Real.exp (α / (n : ℝ)) ≤ 1 + α / (n : ℝ) + (α / (n : ℝ)) ^ 2 := by linarith [hbrn.2.1]
    have h2 : 1 + (Real.exp (-α) - 1) / (n : ℝ) ≤ 1 + (-α + α ^ 2 / 2) / (n : ℝ) := by
      have hnum : Real.exp (-α) - 1 ≤ -α + α ^ 2 / 2 := by linarith [hbr.2.2.1]
      linarith [div_le_div_of_nonneg_right hnum (le_of_lt hn_pos)]
    have hnn2 : 0 ≤ 1 + (Real.exp (-α) - 1) / (n : ℝ) := by
      have hge : 1 - 1 / (n : ℝ) ≤ 1 + (Real.exp (-α) - 1) / (n : ℝ) := by
        have hnum : (-1 : ℝ) ≤ Real.exp (-α) - 1 := by linarith [Real.exp_pos (-α)]
        have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt hn_pos)
        rw [neg_div] at hdiv
        linarith
      have h1n : 1 / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hn_ge1
      linarith
    have hprod :
        Real.exp (α / (n : ℝ)) * (1 + (Real.exp (-α) - 1) / (n : ℝ)) ≤
          (1 + α / (n : ℝ) + (α / (n : ℝ)) ^ 2) * (1 + (-α + α ^ 2 / 2) / (n : ℝ)) :=
      mul_le_mul h1 h2 hnn2 (by positivity)
    refine le_trans hprod ?_
    have hsq_inv : 1 / ((n : ℝ) ^ 2) ≤ 1 / (n : ℝ) := by
      rw [div_le_div_iff₀ (pow_pos hn_pos 2) hn_pos]
      have : (n : ℝ) ≤ (n : ℝ) ^ 2 := le_self_pow₀ hn_ge1 (by norm_num)
      linarith
    have hexpand :
        (1 + α / (n : ℝ) + (α / (n : ℝ)) ^ 2) * (1 + (-α + α ^ 2 / 2) / (n : ℝ)) =
          1 + (α ^ 2 / 2) * (1 / (n : ℝ)) + (α ^ 3 / 2) * (1 / ((n : ℝ) ^ 2)) +
            (-α ^ 3 + α ^ 4 / 2) * (1 / ((n : ℝ) ^ 3)) := by
      field_simp [ne_of_gt hn_pos]; ring
    rw [hexpand]
    have hα3_nn : 0 ≤ α ^ 3 := pow_nonneg (le_of_lt hα_pos) 3
    have hα3_le : α ^ 3 ≤ α ^ 2 := by
      rw [pow_succ]; exact mul_le_of_le_one_right (sq_nonneg α) (by linarith)
    have hα4_le : α ^ 4 ≤ α ^ 3 := by
      rw [pow_succ]; exact mul_le_of_le_one_right hα3_nn (by linarith)
    have hterm2 : (α ^ 3 / 2) * (1 / ((n : ℝ) ^ 2)) ≤ (α ^ 2 / 2) * (1 / (n : ℝ)) := by
      have ha : α ^ 3 / 2 ≤ α ^ 2 / 2 := by linarith
      calc
        (α ^ 3 / 2) * (1 / ((n : ℝ) ^ 2))
            ≤ (α ^ 2 / 2) * (1 / ((n : ℝ) ^ 2)) := mul_le_mul_of_nonneg_right ha (by positivity)
        _ ≤ (α ^ 2 / 2) * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left hsq_inv (by positivity)
    have hterm3 : (-α ^ 3 + α ^ 4 / 2) * (1 / ((n : ℝ) ^ 3)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    have hgoal :
        2 * α ^ 2 / (n : ℝ) =
          (α ^ 2 / 2) * (1 / (n : ℝ)) + (α ^ 2 / 2) * (1 / (n : ℝ)) +
            α ^ 2 * (1 / (n : ℝ)) := by ring
    have hnn3 : 0 ≤ α ^ 2 * (1 / (n : ℝ)) := by positivity
    linarith
  have hphi_bias :
      (3 / 4 : ℝ) * α ≤ Real.exp (-(α / (n : ℝ))) * (Real.exp α - 1) := by
    have h1 : 3 / 4 ≤ Real.exp (-(α / (n : ℝ))) := by
      have := Real.add_one_le_exp (-(α / (n : ℝ)))
      linarith
    calc
      (3 / 4 : ℝ) * α ≤ Real.exp (-(α / (n : ℝ))) * α := mul_le_mul_of_nonneg_right h1 (le_of_lt hα_pos)
      _ ≤ Real.exp (-(α / (n : ℝ))) * (Real.exp α - 1) :=
        mul_le_mul_of_nonneg_left hbr.1 (le_of_lt (Real.exp_pos _))
  have hpsi_bias :
      Real.exp (α / (n : ℝ)) * (Real.exp (-α) - 1) ≤ -(3 / 4 : ℝ) * α := by
    have h1 : (1 : ℝ) ≤ Real.exp (α / (n : ℝ)) := Real.one_le_exp (le_of_lt hαn_pos)
    have h2 : Real.exp (-α) - 1 ≤ -(3 / 4 : ℝ) * α := by linarith [hbr.2.2.2]
    have h3 : -(3 / 4 : ℝ) * α ≤ 0 := by linarith
    calc
      Real.exp (α / (n : ℝ)) * (Real.exp (-α) - 1)
          ≤ Real.exp (α / (n : ℝ)) * (-(3 / 4 : ℝ) * α) :=
        mul_le_mul_of_nonneg_left h2 (le_of_lt (Real.exp_pos _))
      _ ≤ 1 * (-(3 / 4 : ℝ) * α) := mul_le_mul_of_nonpos_right h1 h3
      _ = -(3 / 4 : ℝ) * α := one_mul _
  have hphi_nn : 0 ≤ phiPot α y := Finset.sum_nonneg fun _ _ => le_of_lt (Real.exp_pos _)
  have hpsi_nn : 0 ≤ psiPot α y := Finset.sum_nonneg fun _ _ => le_of_lt (Real.exp_pos _)
  have hbound_phi :
      Real.exp (-(α / (n : ℝ))) *
          (phiPot α y + (Real.exp α - 1) * ∑ k : Fin n, rankProb β n k * Real.exp (α * y k)) ≤
        (1 + 2 * α ^ 2 / (n : ℝ)) * phiPot α y +
          (3 / 4 : ℝ) * (α * β / (n : ℝ)) * ∑ k : Fin n, rankBias n k * Real.exp (α * y k) := by
    rw [hphi_sum]
    have hrew :
        Real.exp (-(α / (n : ℝ))) *
            (phiPot α y +
              (Real.exp α - 1) *
                (phiPot α y / (n : ℝ) +
                  β / (n : ℝ) * ∑ k : Fin n, rankBias n k * Real.exp (α * y k))) =
          (Real.exp (-(α / (n : ℝ))) * (1 + (Real.exp α - 1) / (n : ℝ))) * phiPot α y +
          (Real.exp (-(α / (n : ℝ))) * (Real.exp α - 1)) *
            ((β / (n : ℝ)) * ∑ k : Fin n, rankBias n k * Real.exp (α * y k)) := by ring
    rw [hrew]
    have hneg_term : (β / (n : ℝ)) * ∑ k : Fin n, rankBias n k * Real.exp (α * y k) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hcheb_phi
    have h1 := mul_le_mul_of_nonneg_right hphi_main hphi_nn
    have h2 := mul_le_mul_of_nonpos_right hphi_bias hneg_term
    have h3 : (3 / 4 : ℝ) * α * (β / (n : ℝ) * ∑ k : Fin n, rankBias n k * Real.exp (α * y k)) =
        (3 / 4 : ℝ) * (α * β / (n : ℝ)) * ∑ k : Fin n, rankBias n k * Real.exp (α * y k) := by ring
    linarith only [h1, h2, h3]
  have hbound_psi :
      Real.exp (α / (n : ℝ)) *
          (psiPot α y + (Real.exp (-α) - 1) * ∑ k : Fin n, rankProb β n k * Real.exp (-(α * y k))) ≤
        (1 + 2 * α ^ 2 / (n : ℝ)) * psiPot α y -
          (3 / 4 : ℝ) * (α * β / (n : ℝ)) * ∑ k : Fin n, rankBias n k * Real.exp (-(α * y k)) := by
    rw [hpsi_sum]
    have hrew :
        Real.exp (α / (n : ℝ)) *
            (psiPot α y +
              (Real.exp (-α) - 1) *
                (psiPot α y / (n : ℝ) +
                  β / (n : ℝ) * ∑ k : Fin n, rankBias n k * Real.exp (-(α * y k)))) =
          (Real.exp (α / (n : ℝ)) * (1 + (Real.exp (-α) - 1) / (n : ℝ))) * psiPot α y +
          (Real.exp (α / (n : ℝ)) * (Real.exp (-α) - 1)) *
            ((β / (n : ℝ)) * ∑ k : Fin n, rankBias n k * Real.exp (-(α * y k))) := by ring
    rw [hrew]
    have hpos_term : 0 ≤ (β / (n : ℝ)) * ∑ k : Fin n, rankBias n k * Real.exp (-(α * y k)) :=
      mul_nonneg (by positivity) hcheb_psi
    have h1 := mul_le_mul_of_nonneg_right hpsi_main hpsi_nn
    have h2 := mul_le_mul_of_nonneg_right hpsi_bias hpos_term
    have h3 : -(3 / 4 : ℝ) * α * (β / (n : ℝ) * ∑ k : Fin n, rankBias n k * Real.exp (-(α * y k))) =
        -((3 / 4 : ℝ) * (α * β / (n : ℝ)) * ∑ k : Fin n, rankBias n k * Real.exp (-(α * y k))) := by ring
    linarith only [h1, h2, h3]
  -- Combine `hbound_phi + hbound_psi` and apply `ptw15_sinh_chebyshev_jensen`!
  have hsinh_id :
      (∑ k : Fin n, rankBias n k * Real.exp (α * y k)) -
        (∑ k : Fin n, rankBias n k * Real.exp (-(α * y k))) =
        -2 * ∑ k : Fin n, (-rankBias n k) * Real.sinh (α * y k) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.sinh_eq]; ring
  have hcj := ptw15_sinh_chebyshev_jensen hn hα_pos y hanti hsum0
  rw [coshPot_eq_two_sum_cosh]
  have hsum_comb :
      (1 + 2 * α ^ 2 / (n : ℝ)) * phiPot α y +
          (3 / 4 : ℝ) * (α * β / (n : ℝ)) * ∑ k : Fin n, rankBias n k * Real.exp (α * y k) +
      ((1 + 2 * α ^ 2 / (n : ℝ)) * psiPot α y -
          (3 / 4 : ℝ) * (α * β / (n : ℝ)) * ∑ k : Fin n, rankBias n k * Real.exp (-(α * y k))) =
      (1 + 2 * α ^ 2 / (n : ℝ)) * coshPot α y -
        (3 / 2 : ℝ) * (α * β / (n : ℝ)) * ∑ k : Fin n, (-rankBias n k) * Real.sinh (α * y k) := by
    have hc : coshPot α y = phiPot α y + psiPot α y := rfl
    rw [hc]
    have hdiff :
        (3 / 4 : ℝ) * (α * β / (n : ℝ)) * ∑ k : Fin n, rankBias n k * Real.exp (α * y k) -
          (3 / 4 : ℝ) * (α * β / (n : ℝ)) * ∑ k : Fin n, rankBias n k * Real.exp (-(α * y k)) =
          (3 / 4 : ℝ) * (α * β / (n : ℝ)) *
            ((∑ k : Fin n, rankBias n k * Real.exp (α * y k)) -
              ∑ k : Fin n, rankBias n k * Real.exp (-(α * y k))) := by ring
    rw [show (1 + 2 * α ^ 2 / (n : ℝ)) * phiPot α y +
          (3 / 4 : ℝ) * (α * β / (n : ℝ)) * ∑ k : Fin n, rankBias n k * Real.exp (α * y k) +
          ((1 + 2 * α ^ 2 / (n : ℝ)) * psiPot α y -
          (3 / 4 : ℝ) * (α * β / (n : ℝ)) * ∑ k : Fin n, rankBias n k * Real.exp (-(α * y k))) =
          (1 + 2 * α ^ 2 / (n : ℝ)) * (phiPot α y + psiPot α y) +
          ((3 / 4 : ℝ) * (α * β / (n : ℝ)) * ∑ k : Fin n, rankBias n k * Real.exp (α * y k) -
          (3 / 4 : ℝ) * (α * β / (n : ℝ)) * ∑ k : Fin n, rankBias n k * Real.exp (-(α * y k))) by ring,
      hdiff, hsinh_id]
    ring
  have hcj_mul :
      (3 / 2 : ℝ) * (α * β / (n : ℝ)) * ((1 / 16 : ℝ) * ∑ i : Fin n, Real.cosh (α * y i) - 36 * (n : ℝ)) ≤
        (3 / 2 : ℝ) * (α * β / (n : ℝ)) * ∑ i : Fin n, (-rankBias n i) * Real.sinh (α * y i) :=
    mul_le_mul_of_nonneg_left hcj (by positivity)
  have hfinal_eq :
      (1 + 2 * α ^ 2 / (n : ℝ)) * (2 * ∑ i : Fin n, Real.cosh (α * y i)) -
        (3 / 2 : ℝ) * (α * β / (n : ℝ)) * ((1 / 16 : ℝ) * ∑ i : Fin n, Real.cosh (α * y i) - 36 * (n : ℝ)) =
      (1 - β ^ 2 / (4096 * (n : ℝ))) * (2 * ∑ i : Fin n, Real.cosh (α * y i)) + 54 * β ^ 2 / 128 := by
    dsimp only [α]
    field_simp [ne_of_gt hn_pos]
    ring
  rw [coshPot_eq_two_sum_cosh] at hsum_comb
  linarith only [hbound_phi, hbound_psi, hsum_comb, hcj_mul, hfinal_eq]

/-- **`m`-Independent Bounded Potential Iteration (`ptw15_m_independent_potential_ceiling`):**
Any nonnegative sequence `E : ℕ → ℝ` (representing `𝔼[coshPot (β/128) (y^{(m)})]`) starting at
`E 0 = 2 * n` and obeying `PTW '15`'s one-step contraction
`E (m + 1) ≤ (1 - β^2 / (4096 n)) E m + 54 β^2 / 128` remains uniformly bounded by `1728 * n`
for **every** `m : ℕ` (completely independent of `m`). -/
theorem ptw15_m_independent_potential_ceiling {n : ℕ} (hn : 1 ≤ n) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (E : ℕ → ℝ) (h0 : E 0 ≤ 1728 * (n : ℝ))
    (hstep : ∀ m : ℕ, E (m + 1) ≤ (1 - β ^ 2 / (4096 * (n : ℝ))) * E m + 54 * β ^ 2 / 128) :
    ∀ m : ℕ, E m ≤ 1728 * (n : ℝ) := by
  intro m
  induction m with
  | zero => exact h0
  | succ m ih =>
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hcoef_nn : 0 ≤ 1 - β ^ 2 / (4096 * (n : ℝ)) := by
        have h1 : β ^ 2 / (4096 * (n : ℝ)) ≤ 1 := by
          rw [div_le_one (by positivity)]
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          nlinarith
        linarith
      have hmul_le := mul_le_mul_of_nonneg_left ih hcoef_nn
      have hfixed :
          (1 - β ^ 2 / (4096 * (n : ℝ))) * (1728 * (n : ℝ)) + 54 * β ^ 2 / 128 = 1728 * (n : ℝ) := by
        field_simp [ne_of_gt hn_pos]; ring
      linarith [hstep m]

/-- **Concrete `n = 4, y = (2, 0, -1, -1)` Witness Contrast (`ptw15_witness_neg_half_vs_pos_three_quarters`):**
On `n = 4`, normalized load vector `y = (2, 0, -1, -1)`:
1. For the quadratic (`α → 0` `cosh`-limit) potential `Q(y) = ∑ y_i^2`:
   - `β = 0` (`d = 1`) has strictly positive drift **`+3/4 > 0`** (in fact `+3/4` at EVERY zero-sum `y`!);
   - `β = 1` (`d = 2`) has strictly negative drift **`-1/2 < 0`**;
   - for general `β ∈ [0, 1]`, drift equals `3/4 - (5/4) * β`.
2. For the exact finite-`α` hyperbolic `cosh` potential at `α = 4 · ln(5/4)` (`e^{α/4} = 5/4`):
   - `β = 0` has strictly positive drift `> +1 > 0`;
   - `β = 1` has strictly negative drift `< -1/2 < 0`. -/
theorem ptw15_witness_neg_half_vs_pos_three_quarters :
    let y : Fin 4 → ℝ := ![2, 0, -1, -1]
    (onePlusBetaExpect 0 y quadPot - quadPot y = 3 / 4 ∧
     onePlusBetaExpect 1 y quadPot - quadPot y = -(1 / 2) ∧
     ∀ β : ℝ, onePlusBetaExpect β y quadPot - quadPot y = 3 / 4 - (5 / 4) * β) ∧
    (let α : ℝ := 4 * Real.log (5 / 4)
     (1 : ℝ) < onePlusBetaExpect 0 y (coshPot α) - coshPot α y ∧
     onePlusBetaExpect 1 y (coshPot α) - coshPot α y < -(1 / 2)) := by
  intro y
  have hq : ∀ β : ℝ, onePlusBetaExpect β y quadPot - quadPot y = 3 / 4 - (5 / 4) * β := by
    intro β
    unfold onePlusBetaExpect quadPot rankProb normStep
    simp only [Fin.sum_univ_four, y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
    ring
  refine ⟨⟨by rw [hq]; norm_num, by rw [hq]; norm_num, hq⟩, ?_⟩
  intro α
  -- Notice `exp(α / 4) = 5 / 4`, so `exp(k * α / 4) = (5 / 4) ^ k`!
  have hr : Real.exp (α / 4) = 5 / 4 := by
    dsimp only [α]
    have : 4 * Real.log (5 / 4) / 4 = Real.log (5 / 4) := by ring
    rw [this, Real.exp_log (by norm_num)]
  have hrm : Real.exp (-(α / 4)) = 4 / 5 := by
    rw [Real.exp_neg, hr]; norm_num
  have hexp_k : ∀ k : ℤ, Real.exp ((k : ℝ) * (α / 4)) = (5 / 4 : ℝ) ^ k := by
    intro k
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 5 / 4),
      ← hr, Real.log_exp, mul_comm]
  have hcosh_step :
      ∀ (a b c d : ℤ),
        coshPot α (fun i : Fin 4 =>
          match i with
          | ⟨0, _⟩ => (a : ℝ) / 4
          | ⟨1, _⟩ => (b : ℝ) / 4
          | ⟨2, _⟩ => (c : ℝ) / 4
          | ⟨3, _⟩ => (d : ℝ) / 4) =
        ((5 / 4 : ℝ) ^ a + (5 / 4 : ℝ) ^ (-a)) +
        ((5 / 4 : ℝ) ^ b + (5 / 4 : ℝ) ^ (-b)) +
        ((5 / 4 : ℝ) ^ c + (5 / 4 : ℝ) ^ (-c)) +
        ((5 / 4 : ℝ) ^ d + (5 / 4 : ℝ) ^ (-d)) := by
    intro a b c d
    unfold coshPot phiPot psiPot
    simp only [Fin.sum_univ_four]
    change (Real.exp (α * ((a : ℝ) / 4)) + Real.exp (α * ((b : ℝ) / 4)) +
        Real.exp (α * ((c : ℝ) / 4)) + Real.exp (α * ((d : ℝ) / 4))) +
      (Real.exp (-(α * ((a : ℝ) / 4))) + Real.exp (-(α * ((b : ℝ) / 4))) +
        Real.exp (-(α * ((c : ℝ) / 4))) + Real.exp (-(α * ((d : ℝ) / 4)))) = _
    have hmul : ∀ m : ℤ, α * ((m : ℝ) / 4) = (m : ℝ) * (α / 4) := fun m => by ring
    have hneg : ∀ m : ℤ, -(α * ((m : ℝ) / 4)) = ((-m : ℤ) : ℝ) * (α / 4) := fun m => by
      push_cast; ring
    simp_rw [hneg, hmul, hexp_k]
    ring
  have hy_eq : y = fun i : Fin 4 =>
      match i with
      | ⟨0, _⟩ => ((8 : ℤ) : ℝ) / 4
      | ⟨1, _⟩ => ((0 : ℤ) : ℝ) / 4
      | ⟨2, _⟩ => ((-4 : ℤ) : ℝ) / 4
      | ⟨3, _⟩ => ((-4 : ℤ) : ℝ) / 4 := by
    funext i
    fin_cases i
    · simp [y]; norm_num
    · simp [y]
    · simp [y]
    · simp [y]
  have hs0 : normStep y 0 = fun i : Fin 4 =>
      match i with
      | ⟨0, _⟩ => ((11 : ℤ) : ℝ) / 4
      | ⟨1, _⟩ => ((-1 : ℤ) : ℝ) / 4
      | ⟨2, _⟩ => ((-5 : ℤ) : ℝ) / 4
      | ⟨3, _⟩ => ((-5 : ℤ) : ℝ) / 4 := by
    funext i; fin_cases i <;> simp [normStep, y] <;> norm_num
  have hs1 : normStep y 1 = fun i : Fin 4 =>
      match i with
      | ⟨0, _⟩ => ((7 : ℤ) : ℝ) / 4
      | ⟨1, _⟩ => ((3 : ℤ) : ℝ) / 4
      | ⟨2, _⟩ => ((-5 : ℤ) : ℝ) / 4
      | ⟨3, _⟩ => ((-5 : ℤ) : ℝ) / 4 := by
    funext i; fin_cases i <;> simp [normStep, y] <;> norm_num
  have hs2 : normStep y 2 = fun i : Fin 4 =>
      match i with
      | ⟨0, _⟩ => ((7 : ℤ) : ℝ) / 4
      | ⟨1, _⟩ => ((-1 : ℤ) : ℝ) / 4
      | ⟨2, _⟩ => ((-1 : ℤ) : ℝ) / 4
      | ⟨3, _⟩ => ((-5 : ℤ) : ℝ) / 4 := by
    funext i; fin_cases i <;> simp [normStep, y] <;> norm_num
  have hs3 : normStep y 3 = fun i : Fin 4 =>
      match i with
      | ⟨0, _⟩ => ((7 : ℤ) : ℝ) / 4
      | ⟨1, _⟩ => ((-1 : ℤ) : ℝ) / 4
      | ⟨2, _⟩ => ((-5 : ℤ) : ℝ) / 4
      | ⟨3, _⟩ => ((-1 : ℤ) : ℝ) / 4 := by
    funext i; fin_cases i <;> simp [normStep, y] <;> norm_num
  constructor
  · unfold onePlusBetaExpect rankProb
    simp only [Fin.sum_univ_four, hs0, hs1, hs2, hs3]
    rw [hy_eq, hcosh_step, hcosh_step, hcosh_step, hcosh_step, hcosh_step]
    norm_num
  · unfold onePlusBetaExpect rankProb
    simp only [Fin.sum_univ_four, hs0, hs1, hs2, hs3]
    rw [hy_eq, hcosh_step, hcosh_step, hcosh_step, hcosh_step, hcosh_step]
    norm_num

/-- Exact `d = 1` (`β = 0`) universal one-step quadratic potential drift: for EVERY `n ≥ 1` and
EVERY zero-sum vector `y`, `𝔼[Q(y') - Q(y)] = 1 - 1/n` (e.g., `+3/4` at `n = 4`). -/
theorem d1_quadPot_drift_exact {n : ℕ} (hn : 1 ≤ n) (y : Fin n → ℝ) (hsum0 : ∑ i : Fin n, y i = 0) :
    onePlusBetaExpect 0 y quadPot - quadPot y = 1 - 1 / (n : ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hstep : ∀ k : Fin n, quadPot (normStep y k) - quadPot y = 2 * y k + 1 - 1 / (n : ℝ) := by
    intro k
    unfold quadPot normStep
    rw [← Finset.sum_sub_distrib]
    have hrew :
        ∑ j : Fin n, ((y j - 1 / (n : ℝ) + if j = k then 1 else 0) ^ 2 - y j ^ 2) =
          ∑ j : Fin n,
            ((-2 / (n : ℝ)) * y j + 1 / ((n : ℝ) ^ 2) +
              if j = k then 2 * y k + 1 - 2 / (n : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hjk : j = k
      · subst hjk; simp; ring
      · simp [hjk]; ring
    rw [hrew, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsum0, mul_zero,
      zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    field_simp [hn_ne]
    ring
  have hsum_p : ∑ k : Fin n, rankProb 0 n k = 1 := by
    simp only [rankProb, sub_zero, zero_mul, zero_div, add_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_ne]
  have hdiff :
      onePlusBetaExpect 0 y quadPot - quadPot y =
        ∑ k : Fin n, rankProb 0 n k * (quadPot (normStep y k) - quadPot y) := by
    unfold onePlusBetaExpect
    calc
      (∑ k : Fin n, rankProb 0 n k * quadPot (normStep y k)) - quadPot y
          = (∑ k : Fin n, rankProb 0 n k * quadPot (normStep y k)) -
              (∑ k : Fin n, rankProb 0 n k) * quadPot y := by rw [hsum_p, one_mul]
      _ = ∑ k : Fin n, rankProb 0 n k * (quadPot (normStep y k) - quadPot y) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
  rw [hdiff]
  simp_rw [hstep, rankProb]
  simp only [sub_zero, zero_mul, zero_div, add_zero]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsum0,
    mul_zero, zero_add, Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, nsmul_eq_mul]
  field_simp [hn_ne]

/-- **Exact `d = 1` Heavily Loaded Quadratic Imbalance Growth (`d1_heavily_loaded_quadPot_exact`):**
Over the exact product space `Fin m → Fin n` of `m` balls placed uniformly into `n` bins (`d = 1`),
`𝔼[∑_i (x_i - m/n)^2] = m * (1 - 1/n)` for **every** `m : ℕ` and `n ≥ 1`!
Hence `𝔼[max_i (x_i - m/n)^2] ≥ (m / n) * (1 - 1/n) → +∞` as `m / n → ∞`, separating unbounded
`d = 1` heavily-loaded diffusive growth from `BCSV '06` / `PTW '15` `m`-independent `d ≥ 2` gaps. -/
theorem d1_heavily_loaded_quadPot_exact {n : ℕ} (hn : 1 ≤ n) :
    ∀ m : ℕ,
      unifExpect (fun ω : Fin m → Fin n => quadPot (normLoad (d1Load ω) m)) =
        (m : ℝ) * (1 - 1 / (n : ℝ)) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  intro m
  induction m with
  | zero =>
      have : Unique (Fin 0 → Fin n) := inferInstance
      simp [unifExpect, quadPot, normLoad, d1Load]
  | succ m ih =>
      -- Split `Fin (m + 1) → Fin n ≃ (Fin m → Fin n) × Fin n` via `finSnocEquiv`!
      have hcard_eq :
          (Fintype.card (Fin (m + 1) → Fin n) : ℝ) =
            (Fintype.card (Fin m → Fin n) : ℝ) * (n : ℝ) := by
        simp [Fintype.card_pi, pow_succ]
      have hload_snoc :
          ∀ (pref : Fin m → Fin n) (c : Fin n),
            normLoad (d1Load ((finSnocEquiv m (Fin n)).symm (pref, c))) (m + 1) =
              normStep (normLoad (d1Load pref) m) c := by
        intro pref c
        funext j
        unfold normLoad normStep d1Load
        have hcard :
            (Finset.univ.filter fun t : Fin (m + 1) =>
                (finSnocEquiv m (Fin n)).symm (pref, c) t = j).card =
              (Finset.univ.filter fun t : Fin m => pref t = j).card + if c = j then 1 else 0 := by
          have h1 :
              (Finset.univ.filter fun t : Fin (m + 1) =>
                  (finSnocEquiv m (Fin n)).symm (pref, c) t = j).card =
                ∑ t : Fin (m + 1), if (finSnocEquiv m (Fin n)).symm (pref, c) t = j then 1 else 0 := by
            simp [Finset.sum_boole]
          have h2 :
              (Finset.univ.filter fun t : Fin m => pref t = j).card =
                ∑ t : Fin m, if pref t = j then 1 else 0 := by
            simp [Finset.sum_boole]
          rw [h1, h2, Fin.sum_univ_castSucc]
          simp [finSnocEquiv]
        rw [hcard]
        push_cast
        by_cases hjc : j = c
        · subst hjc; simp; ring
        · have hcj : c ≠ j := Ne.symm hjc
          simp [hjc, hcj]; ring
      have hsum0 : ∀ pref : Fin m → Fin n, ∑ j : Fin n, normLoad (d1Load pref) m j = 0 := by
        intro pref
        unfold normLoad
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        have htot : ∑ j : Fin n, (d1Load pref j : ℝ) = (m : ℝ) := by
          have hnat : ∑ j : Fin n, d1Load pref j = m := by
            have := totalBalls_runGreedyD (by norm_num : 0 < 1) (fun t _ => pref t)
            rw [runGreedyD_one_eq_d1Load] at this
            exact this
          exact_mod_cast hnat
        rw [htot]
        field_simp [hn_ne]
        ring
      have hinner :
          ∀ pref : Fin m → Fin n,
            (∑ c : Fin n, quadPot (normStep (normLoad (d1Load pref) m) c)) / (n : ℝ) =
              quadPot (normLoad (d1Load pref) m) + (1 - 1 / (n : ℝ)) := by
        intro pref
        have hdr := d1_quadPot_drift_exact hn (normLoad (d1Load pref) m) (hsum0 pref)
        unfold onePlusBetaExpect rankProb at hdr
        simp only [sub_zero, zero_mul, zero_div, add_zero] at hdr
        rw [← Finset.mul_sum, one_div_mul_eq_div] at hdr
        linarith
      unfold unifExpect at ih ⊢
      rw [← Equiv.sum_comp (finSnocEquiv m (Fin n)).symm, Fintype.sum_prod_type, hcard_eq,
        mul_comm, ← div_div, Finset.sum_div]
      have hrew :
          ∀ pref : Fin m → Fin n,
            (∑ c : Fin n, quadPot (normLoad (d1Load ((finSnocEquiv m (Fin n)).symm (pref, c))) (m + 1))) /
                (n : ℝ) =
              quadPot (normLoad (d1Load pref) m) + (1 - 1 / (n : ℝ)) := by
        intro pref
        simp_rw [hload_snoc pref]
        exact hinner pref
      have hcard_pref : (Fintype.card (Fin m → Fin n) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      simp_rw [hrew]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ hcard_pref, ih]
      push_cast
      ring

/-- **`BCSV '06` + `PTW '15` Heavily Loaded `m`-Independent Gap vs. `d = 1` Unbounded Growth
(`bcsv06_ptw15_heavily_loaded_chasm`):**
Unites:
1. `PTW '15` uniform `m`-independent `cosh`-potential bound `𝔼[Γ_{β/128}(y^{(m)})] ≤ 1728 n`,
   implying that at `β = 1`, for every `m : ℕ`, the `m`-independent excess threshold
   `c₀ = 128 · ln 10368` bounds the expected fraction of bins with `y_i ≥ c₀` by `≤ 1 / 6 < e^{-1}`;
2. Feeding that `m`-independent `1/6` base guard into `ABKU`/`BCSV` layered induction
   `layeredRec d (1/6)` collapses the heavily-loaded `d ≥ 2` excess gap to `ln ln n / ln d + O(1)`
   independently of `m`;
3. Contrasted against `d = 1`, where `𝔼[∑ (x_i - m/n)^2] = m (1 - 1/n)` grows linearly in `m`
   (giving `Θ(√((m/n) ln n))` / `Ω(√(m/n))` unbounded gap as `m / n → ∞`). -/
theorem bcsv06_ptw15_heavily_loaded_chasm {n d : ℕ} (hd : 2 ≤ d) (hn : 3 ≤ n) :
    -- (1) `PTW '15` baseline quantile at `c₀ = 128 ln 10368`: any vector with `coshPot (1/128) y ≤ 1728 n`
    --     has at most `n / 6` bins above `c₀` (independent of `m`!):
    (∀ y : Fin n → ℝ, coshPot (1 / 128) y ≤ 1728 * (n : ℝ) →
      ((Finset.univ.filter fun i : Fin n => 128 * Real.log 10368 ≤ y i).card : ℝ) ≤
        (1 / 6 : ℝ) * (n : ℝ)) ∧
    -- (2) `BCSV '06` `m`-independent `ln ln n / ln d + O(1)` layered-induction collapse from base `1/6`:
    (∀ k : ℕ, layeredRec d (1 / 6) k ≤ (1 / 2 : ℝ) ^ (d ^ k)) ∧
    ((abkuKStop d n : ℝ) ≤ Real.log (Real.log (n : ℝ)) / Real.log (d : ℝ) + 2 ∧
      (n : ℝ) * (layeredRec d (1 / 6) (abkuKStop d n)) ^ d ≤ 2 * Real.log (n : ℝ)) ∧
    -- (3) `d = 1` exact unbounded linear quadratic-imbalance growth for ALL `m`:
    (∀ m : ℕ, unifExpect (fun ω : Fin m → Fin n => quadPot (normLoad (d1Load ω) m)) =
      (m : ℝ) * (1 - 1 / (n : ℝ))) := by
  refine ⟨?_, fun k => layeredRec_base_six_le_half_pow hd k,
    ⟨(abkuKStop_spec hd hn).2.2, (abkuKStop_spec hd hn).1⟩,
    fun m => d1_heavily_loaded_quadPot_exact (by omega) m⟩
  intro y hy
  set S : Finset (Fin n) := Finset.univ.filter fun i : Fin n => 128 * Real.log 10368 ≤ y i
  have h10368 : ∀ i ∈ S, (10368 : ℝ) ≤ Real.exp ((1 / 128 : ℝ) * y i) := by
    intro i hi
    have hge : 128 * Real.log 10368 ≤ y i := (Finset.mem_filter.mp hi).2
    have hmul : Real.log 10368 ≤ (1 / 128 : ℝ) * y i := by linarith
    have hexp := Real.exp_le_exp.mpr hmul
    rwa [Real.exp_log (by norm_num)] at hexp
  have hsum : (S.card : ℝ) * 10368 ≤ coshPot (1 / 128) y := by
    calc
      (S.card : ℝ) * 10368 = ∑ _i ∈ S, (10368 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ S, Real.exp ((1 / 128 : ℝ) * y i) := Finset.sum_le_sum h10368
      _ ≤ phiPot (1 / 128) y :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
          le_of_lt (Real.exp_pos _)
      _ ≤ coshPot (1 / 128) y := by
        unfold coshPot
        have hpsi : 0 ≤ psiPot (1 / 128) y :=
          Finset.sum_nonneg fun _ _ => le_of_lt (Real.exp_pos _)
        linarith
  linarith

end PNP.AlwaysGoLeftAndHeavilyLoadedGapCore
