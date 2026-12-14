/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.RS59FiniteAutomataCore
import PNP.Rabin63ProbAutomataCore
import PNP.GY15PromiseAutomataModelCore
import PNP.GY15EvenOddAndAlternationCore

/-!
# Probabilistic Finite Automata Promise Separations (Geffert–Yakaryılmaz 2015)

Complete zero-black-box formalization of Sections 5 and 6 of Viliam Geffert and Abuzer Yakaryılmaz,
*"Classical Automata on Promise Problems"* (*DMTCS* 17(2):157–180, 2015,
`https://doi.org/10.46298/dmtcs.2138`; `https://doi.org/10.48550/arXiv.1405.6671`;
*DCFS 2014*, LNCS 8614, pp. 126–137, `https://doi.org/10.1007/978-3-319-09704-6_12`):

1. **Linear-algebra helpers for `PFA` evolution (`Section 1`):** additivity, homogeneity, and
   basis-vector action of `vecMatMul` and `PFA.distFrom`, plus elementary pure-`ℚ`/`ℝ` Bernoulli
   inequalities using purely algebraic rational arithmetic.
2. **Las Vegas `1PFA` vs `1DFA` on `TRIOS(n, r)` (`Section 2` — Theorems 5.1, 5.2, Corollary 5.3):**
   - `triosPromise n r` (`1 ≤ r`), explicit `(4 * n + 3)`-state pure-`ℚ` stochastic `LasVegas1PFA`
     `triosLV n hn` solving `TRIOS(n, r)` with success probability `1 - ((n - 1) / n) ^ r`
     (`Theorem 5.1`, working cleanly down to `n = 1`).
   - Matching exponential `1DFA` lower bound `≥ 2 ^ n` (`Theorem 5.2`) and tight exponential gap
     combining with `LasVegas1PFA.to_1dfa_solves` (`Corollary 5.3`).
3. **2-state bounded-error `1PFA` vs `2NFA` / `1DFA` / `2AFA` on `UP(p)` (`Section 3` — Theorem 6.1,
   Corollary 6.2):**
   - 2-state pure-`ℚ` `1PFA` `upPFA p` solving `UP(p)` with non-strict error bound `≤ 1 / 4`, with
     pure-`ℚ` critical thresholds `upA p = max {j : 3/4 ≤ p^j}` and `upR p = min {j : p^j ≤ 1/4}`.
   - Exact optimal state complexity `upA p + 1` for `PartialDFA` and `TwoWayNFA` (via
     `unary_2nfa_pump` with explicit `r = 0` U-turn handling) and `upA p + 2` for total `RS59DFA`
     (`Theorem 6.1`).
   - Unbounded separation against `TwoWayAFA` using `TwoWayAFA.unary_to_1dfa_solves` and the
     pure-`ℚ` Bernoulli sequence `p_N = (4N + 3) / (4N + 4)` (`Corollary 6.2`).
4. **Constant-state (10-state) bounded-error `1PFA` vs all regular-language automata on `ExpEQ(c)`
   (`Section 4` — Theorem 6.3):**
   - Explicit 10-state `ε`-free pure-`ℚ` stochastic `1PFA` `expEQPFA c` (`c ≥ 3`) achieving exact
     single-round probabilities `A = 1 / (3 (2c^2)^{m+n})`, `R = A / c` (`m = n`), `R > c · A`
     (`m ≠ n`), and multi-round error `< 2 / (c + 1)` over `expEQRounds c m n = 3 (2c^2)^{m+n} ⌈log₂ c⌉`
     rounds using pure-`ℚ` Bernoulli `(1 - 1/x)^x < 1/2`.
   - Direct `1DFA` unary block-pumping impossibility for `ExpEQ(c)`, lifted to `2AFA`, `1AFA`,
     `2NFA`, `LasVegas1PFA`, and `LasVegas2PFA` (`Theorem 6.3`).
-/

set_option autoImplicit false

namespace PNP.GY15ProbabilisticPromiseSepThm

open scoped BigOperators
open PNP.RS59FiniteAutomataCore
open PNP.Rabin63ProbAutomataCore
open PNP.GY15PromiseAutomataModelCore
open PNP.GY15EvenOddAndAlternationCore

/-! ## Section 1: Linearity of `PFA.distFrom` and Elementary Bernoulli Inequalities -/

/-- Row-vector matrix multiplication distributes over pointwise vector addition. -/
theorem vecMatMul_add {n : ℕ} (u v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    vecMatMul (fun i => u i + v i) M = fun j => vecMatMul u M j + vecMatMul v M j := by
  funext j
  simp only [vecMatMul, add_mul, Finset.sum_add_distrib]

/-- Row-vector matrix multiplication commutes with scalar multiplication. -/
theorem vecMatMul_smul {n : ℕ} (c : ℝ) (v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    vecMatMul (fun i => c * v i) M = fun j => c * vecMatMul v M j := by
  funext j
  simp only [vecMatMul, mul_assoc, Finset.mul_sum]

/-- Row-vector matrix multiplication maps the zero vector to the zero vector. -/
theorem vecMatMul_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    vecMatMul (fun _ => 0) M = fun _ => 0 := by
  funext j
  simp [vecMatMul]

/-- Row-vector matrix multiplication of a standard basis vector `e_i` extracts the `i`-th row. -/
theorem vecMatMul_basisVec {n : ℕ} (i : Fin n) (M : Matrix (Fin n) (Fin n) ℝ) :
    vecMatMul (basisVec i) M = M i := by
  funext j
  simp [vecMatMul, basisVec]

/-- `PFA.distFrom` is additive in its initial vector. -/
theorem distFrom_add {n : ℕ} {α : Type} (A : PFA n α) (u v : Fin n → ℝ) (w : List α) :
    A.distFrom (fun i => u i + v i) w = fun j => A.distFrom u w j + A.distFrom v w j := by
  induction w generalizing u v with
  | nil => rfl
  | cons a w ih =>
      simp only [PFA.distFrom_cons, vecMatMul_add]
      exact ih (vecMatMul u (A.trans a)) (vecMatMul v (A.trans a))

/-- `PFA.distFrom` is homogeneous in its initial vector. -/
theorem distFrom_smul {n : ℕ} {α : Type} (A : PFA n α) (c : ℝ) (v : Fin n → ℝ) (w : List α) :
    A.distFrom (fun i => c * v i) w = fun j => c * A.distFrom v w j := by
  induction w generalizing v with
  | nil => rfl
  | cons a w ih =>
      simp only [PFA.distFrom_cons, vecMatMul_smul]
      exact ih (vecMatMul v (A.trans a))

/-- `PFA.distFrom` maps the zero vector to the zero vector. -/
theorem distFrom_zero {n : ℕ} {α : Type} (A : PFA n α) (w : List α) :
    A.distFrom (fun _ => 0) w = fun _ => 0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      simp only [PFA.distFrom_cons, vecMatMul_zero]
      exact ih

/-- `PFA.distFrom` distributes over finite sums of vectors. -/
theorem distFrom_sum {n : ℕ} {α ι : Type} (A : PFA n α) (s : Finset ι)
    (f : ι → Fin n → ℝ) (w : List α) :
    A.distFrom (fun i => ∑ x ∈ s, f x i) w = fun j => ∑ x ∈ s, A.distFrom (f x) w j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact distFrom_zero A w
  | @insert x s hx ih =>
      have h1 : (fun i => ∑ y ∈ insert x s, f y i) =
          (fun i => f x i + ∑ y ∈ s, f y i) := by
        funext i; exact Finset.sum_insert hx
      rw [h1, distFrom_add, ih]
      funext j
      exact (Finset.sum_insert (f := fun y => A.distFrom (f y) w j) hx).symm

/-- Elementary Bernoulli inequality over `ℚ`: `(1 + d) ^ m ≥ 1 + m * d` for `0 ≤ d`. -/
theorem rat_bernoulli_add {d : ℚ} (hd : 0 ≤ d) :
    ∀ m : ℕ, 1 + (m : ℚ) * d ≤ (1 + d) ^ m
  | 0 => by simp
  | m + 1 => by
      have ih := rat_bernoulli_add hd m
      have hnonneg : 0 ≤ (m : ℚ) * d * d := by positivity
      calc 1 + ((m + 1 : ℕ) : ℚ) * d
          = 1 + (m : ℚ) * d + d := by push_cast; ring
        _ ≤ (1 + (m : ℚ) * d) * (1 + d) := by nlinarith
        _ ≤ (1 + d) ^ m * (1 + d) := mul_le_mul_of_nonneg_right ih (by linarith)
        _ = (1 + d) ^ (m + 1) := by rw [pow_succ]

/-- Elementary Bernoulli inequality over `ℚ`: `(1 - d) ^ m ≥ 1 - m * d` for `0 ≤ d ≤ 1`. -/
theorem rat_bernoulli_sub {d : ℚ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    ∀ m : ℕ, 1 - (m : ℚ) * d ≤ (1 - d) ^ m
  | 0 => by simp
  | m + 1 => by
      have ih := rat_bernoulli_sub hd0 hd1 m
      have hnonneg : 0 ≤ (m : ℚ) * d * d := by positivity
      calc 1 - ((m + 1 : ℕ) : ℚ) * d
          = 1 - (m : ℚ) * d - d := by push_cast; ring
        _ ≤ (1 - (m : ℚ) * d) * (1 - d) := by nlinarith
        _ ≤ (1 - d) ^ m * (1 - d) := mul_le_mul_of_nonneg_right ih (by linarith)
        _ = (1 - d) ^ (m + 1) := by rw [pow_succ]

/-- Elementary Bernoulli inequality over `ℝ`: `(1 + d) ^ m ≥ 1 + m * d` for `0 ≤ d`. -/
theorem real_bernoulli_add {d : ℝ} (hd : 0 ≤ d) :
    ∀ m : ℕ, 1 + (m : ℝ) * d ≤ (1 + d) ^ m
  | 0 => by simp
  | m + 1 => by
      have ih := real_bernoulli_add hd m
      have hnonneg : 0 ≤ (m : ℝ) * d * d := by positivity
      calc 1 + ((m + 1 : ℕ) : ℝ) * d
          = 1 + (m : ℝ) * d + d := by push_cast; ring
        _ ≤ (1 + (m : ℝ) * d) * (1 + d) := by nlinarith
        _ ≤ (1 + d) ^ m * (1 + d) := mul_le_mul_of_nonneg_right ih (by linarith)
        _ = (1 + d) ^ (m + 1) := by rw [pow_succ]

/-- Pure-algebraic bound `(1 - 1 / x) ^ x < 1 / 2` for every integer `x ≥ 2` (replaces
`(1 - 1 / x) ^ x < 1 / e` via pure rational algebra). -/
theorem one_sub_inv_pow_lt_half {x : ℕ} (hx : 2 ≤ x) :
    (1 - 1 / (x : ℝ)) ^ x < 1 / 2 := by
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hxm1_pos : (0 : ℝ) < (x : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    linarith
  have hd_pos : (0 : ℝ) ≤ 1 / ((x : ℝ) - 1) := by positivity
  have hbern := real_bernoulli_add hd_pos x
  have hgt2 : (2 : ℝ) < (1 + 1 / ((x : ℝ) - 1)) ^ x := by
    have hfrac : (1 : ℝ) < (x : ℝ) * (1 / ((x : ℝ) - 1)) := by
      rw [mul_one_div, one_lt_div hxm1_pos]
      linarith
    linarith
  have hprod : (1 - 1 / (x : ℝ)) * (1 + 1 / ((x : ℝ) - 1)) = 1 := by
    field_simp [ne_of_gt hx_pos, ne_of_gt hxm1_pos]
    ring
  have hpow_prod : (1 - 1 / (x : ℝ)) ^ x * (1 + 1 / ((x : ℝ) - 1)) ^ x = 1 := by
    rw [← mul_pow, hprod, one_pow]
  have hpos_pow : (0 : ℝ) < (1 + 1 / ((x : ℝ) - 1)) ^ x := by positivity
  have hlt : (1 - 1 / (x : ℝ)) ^ x * (1 + 1 / ((x : ℝ) - 1)) ^ x <
      (1 / 2 : ℝ) * (1 + 1 / ((x : ℝ) - 1)) ^ x := by
    rw [hpow_prod]
    linarith
  exact lt_of_mul_lt_mul_right hlt (le_of_lt hpos_pow)

/-! ## Section 2: `TRIOS(n, r)` — Theorems 5.1, 5.2, and Corollary 5.3 -/

/-- Ternary input alphabet `{0, 1, #}` for the promise problem `TRIOS(n, r)`. -/
inductive TriosSym where
  -- Binary digit `0`.
  | zero
  -- Binary digit `1`.
  | one
  -- Segment separator `#`.
  | sep
  deriving DecidableEq

/-- Encodes a bit vector `x : Fin n → Bool` as a length-`n` word over `{.zero, .one}`. -/
def bitWord {n : ℕ} (x : Fin n → Bool) : List TriosSym :=
  List.ofFn fun i => if x i then .one else .zero

/-- Length of `bitWord x` is `n`. -/
@[simp] theorem bitWord_length {n : ℕ} (x : Fin n → Bool) : (bitWord x).length = n := by
  simp [bitWord]

/-- `bitWord x` contains no separator `.sep`. -/
theorem bitWord_no_sep {n : ℕ} (x : Fin n → Bool) :
    ∀ s ∈ bitWord x, s ≠ .sep := by
  intro s hs
  simp only [bitWord, List.mem_ofFn] at hs
  obtain ⟨i, rfl⟩ := hs
  cases x i <;> decide

/-- `bitWord` is injective on `Fin n → Bool`. -/
theorem bitWord_injective {n : ℕ} {x y : Fin n → Bool} (h : bitWord x = bitWord y) : x = y := by
  funext i
  have hi : (bitWord x)[i.val]'(by simp) = (bitWord y)[i.val]'(by simp) := by
    simp only [h]
  simp only [bitWord, List.getElem_ofFn] at hi
  cases hx : x i <;> cases hy : y i <;> simp [hx, hy] at hi ⊢

/-- A single `TRIOS` segment `# x u v` of length `3n + 1`. -/
def triosSeg {n : ℕ} (x u v : Fin n → Bool) : List TriosSym :=
  .sep :: (bitWord x ++ bitWord u ++ bitWord v)

/-- Concatenation of `r` `TRIOS` segments defined by `f : Fin r → List TriosSym`. -/
def triosConcat : ∀ {r : ℕ}, (Fin r → List TriosSym) → List TriosSym
  | 0, _ => []
  | r + 1, f => f 0 ++ triosConcat (fun i : Fin r => f i.succ)

/-- The promise problem `TRIOS(n, r)` (`GY15 Section 5`, `r ≥ 1`):
- `yes`: `r` segments `# x_i x_i y_i` where each `i` has some bit `j` with `x_{i,j} = 0 < 1 = y_{i,j}`.
- `no`: `r` segments `# x_i y_i x_i` where each `i` has some bit `j` with `x_{i,j} = 1 > 0 = y_{i,j}`. -/
def triosPromise (n r : ℕ) (hr : 1 ≤ r) : PromiseProblem TriosSym where
  yes := { w | ∃ xs ys : Fin r → (Fin n → Bool),
    (∀ i, ∃ j, xs i j = false ∧ ys i j = true) ∧
    w = triosConcat fun i => triosSeg (xs i) (xs i) (ys i) }
  no := { w | ∃ xs ys : Fin r → (Fin n → Bool),
    (∀ i, ∃ j, xs i j = true ∧ ys i j = false) ∧
    w = triosConcat fun i => triosSeg (xs i) (ys i) (xs i) }
  disjoint := by
    rintro w ⟨xs₁, ys₁, h1, hw1⟩ ⟨xs₂, ys₂, _, hw2⟩
    have hEq := hw1.symm.trans hw2
    cases r with
    | zero => omega
    | succ r' =>
        simp only [triosConcat, triosSeg, List.cons_append, List.cons.injEq] at hEq
        have hlen1 : (bitWord (xs₁ 0) ++ bitWord (xs₁ 0) ++ bitWord (ys₁ 0)).length =
            (bitWord (xs₂ 0) ++ bitWord (ys₂ 0) ++ bitWord (xs₂ 0)).length := by simp
        have hpref := (List.append_inj hEq.2 hlen1).1
        have hlen2 : (bitWord (xs₁ 0) ++ bitWord (xs₁ 0)).length =
            (bitWord (xs₂ 0) ++ bitWord (ys₂ 0)).length := by simp
        have hpair := List.append_inj hpref hlen2
        have hxy := List.append_inj hpair.1 (by simp)
        have hx12 : xs₁ 0 = xs₂ 0 := bitWord_injective hxy.1
        have hy12 : ys₁ 0 = xs₂ 0 := bitWord_injective hpair.2
        obtain ⟨j, hxf, hyt⟩ := h1 0
        rw [hx12] at hxf
        rw [hy12] at hyt
        rw [hxf] at hyt
        cases hyt

/-- State `q_I` (initial and neutral/"don't know" state) in the `(4n + 3)`-state `TRIOS` machine. -/
def triosQI (n : ℕ) : Fin (4 * n + 3) := ⟨0, by omega⟩

/-- State `q_A` (absorbing accepting state) in the `(4n + 3)`-state `TRIOS` machine. -/
def triosQA (n : ℕ) : Fin (4 * n + 3) := ⟨1, by omega⟩

/-- State `q_R` (absorbing rejecting state) in the `(4n + 3)`-state `TRIOS` machine. -/
def triosQR (n : ℕ) : Fin (4 * n + 3) := ⟨2, by omega⟩

/-- Sampling state `s_{j+1}` (`0 ≤ j < n`) in the `(4n + 3)`-state `TRIOS` machine. -/
def triosS (n : ℕ) (j : Fin n) : Fin (4 * n + 3) := ⟨3 + j.val, by omega⟩

/-- Zero-check delay state `t_{j+1, 0}` (`0 ≤ j < 2n`) in the `(4n + 3)`-state `TRIOS` machine. -/
def triosT0 (n : ℕ) (j : Fin (2 * n)) : Fin (4 * n + 3) := ⟨3 + n + j.val, by omega⟩

/-- One-check delay state `t_{j+1, 1}` (`0 ≤ j < n`) in the `(4n + 3)`-state `TRIOS` machine. -/
def triosT1 (n : ℕ) (j : Fin n) : Fin (4 * n + 3) := ⟨3 + 3 * n + j.val, by omega⟩

/-- Exact rational transition matrix entry of the `(4n + 3)`-state Las Vegas `1PFA` for
`TRIOS(n, r)` (`n ≥ 1`). -/
def triosTransQ (n : ℕ) (a : TriosSym) (i j : Fin (4 * n + 3)) : ℚ :=
  if i.val = 0 then
    match a with
    | .sep => if j.val = 3 then 1 else 0
    | _ => if j.val = 0 then 1 else 0
  else if i.val = 1 then
    if j.val = 1 then 1 else 0
  else if i.val = 2 then
    if j.val = 2 then 1 else 0
  else if i.val < 3 + n then
    let k := i.val - 3
    match a with
    | .sep => if j.val = 0 then 1 else 0
    | .zero =>
        if k + 1 < n then
          let p : ℚ := 1 / ((n - k : ℕ) : ℚ)
          if j.val = 3 + n then p else if j.val = i.val + 1 then 1 - p else 0
        else
          if j.val = 3 + n then 1 else 0
    | .one =>
        if k + 1 < n then
          let p : ℚ := 1 / ((n - k : ℕ) : ℚ)
          if j.val = 3 + 3 * n then p else if j.val = i.val + 1 then 1 - p else 0
        else
          if j.val = 3 + 3 * n then 1 else 0
  else if i.val < 3 + 3 * n then
    let d := i.val - (3 + n)
    match a with
    | .sep => if j.val = 0 then 1 else 0
    | .zero =>
        if d + 1 < 2 * n then if j.val = i.val + 1 then 1 else 0
        else if j.val = 0 then 1 else 0
    | .one =>
        if d + 1 < 2 * n then if j.val = i.val + 1 then 1 else 0
        else if j.val = 1 then 1 else 0
  else
    let d := i.val - (3 + 3 * n)
    match a with
    | .sep => if j.val = 0 then 1 else 0
    | .zero =>
        if d + 1 < n then if j.val = i.val + 1 then 1 else 0
        else if j.val = 2 then 1 else 0
    | .one =>
        if d + 1 < n then if j.val = i.val + 1 then 1 else 0
        else if j.val = 0 then 1 else 0

/-- Helper: rational indicator sum over `Fin m` for a target index `< m` equals `1`. -/
private theorem sum_ite_val_eq_q {m : ℕ} {t : ℕ} (ht : t < m) :
    (∑ j : Fin m, (if j.val = t then (1 : ℚ) else 0)) = 1 := by
  have h1 : (∑ j : Fin m, (if j.val = t then (1 : ℚ) else 0)) =
      ∑ j : Fin m, (if j = ⟨t, ht⟩ then (1 : ℚ) else 0) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = ⟨t, ht⟩
    · subst hj; simp
    · have hv : j.val ≠ t := fun h => hj (Fin.ext h)
      simp [hj, hv]
  rw [h1]
  simp

/-- Helper: two-point rational probability sum over `Fin m` for `t₁ ≠ t₂ < m` equals `1`. -/
private theorem sum_ite_two_vals_q {m : ℕ} {t₁ t₂ : ℕ} (ht₁ : t₁ < m) (ht₂ : t₂ < m)
    (hne : t₁ ≠ t₂) (p : ℚ) :
    (∑ j : Fin m, (if j.val = t₁ then p else if j.val = t₂ then 1 - p else 0)) = 1 := by
  have hsplit : ∀ j : Fin m,
      (if j.val = t₁ then p else if j.val = t₂ then 1 - p else 0) =
        (if j.val = t₁ then p else 0) + (if j.val = t₂ then 1 - p else 0) := by
    intro j
    split_ifs <;> first | omega | ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hs1 : (∑ j : Fin m, (if j.val = t₁ then p else 0)) = p := by
    have : (∑ j : Fin m, (if j.val = t₁ then p else 0)) =
        p * ∑ j : Fin m, (if j.val = t₁ then (1 : ℚ) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [this, sum_ite_val_eq_q ht₁, mul_one]
  have hs2 : (∑ j : Fin m, (if j.val = t₂ then 1 - p else 0)) = 1 - p := by
    have : (∑ j : Fin m, (if j.val = t₂ then 1 - p else 0)) =
        (1 - p) * ∑ j : Fin m, (if j.val = t₂ then (1 : ℚ) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [this, sum_ite_val_eq_q ht₂, mul_one]
  rw [hs1, hs2]
  ring

/-- Helper: cast of a rational `{0, 1}` indicator on `j.val = target.val` equals the real
`Fin` indicator on `j = target`. -/
private theorem rat_ite_eq_basis {m : ℕ} {target j : Fin m} :
    ((if j.val = target.val then (1 : ℚ) else 0 : ℚ) : ℝ) = if j = target then 1 else 0 := by
  by_cases h : j = target
  · subst h; simp
  · have hv : j.val ≠ target.val := fun he => h (Fin.ext he)
    simp [h, hv]

/-- The cast transition matrix of `triosTransQ` is row-stochastic for every symbol `a`. -/
theorem triosTrans_stoch (n : ℕ) (hn : 1 ≤ n) (a : TriosSym) :
    IsRowStochastic (Matrix.of fun i j => (triosTransQ n a i j : ℝ)) := by
  constructor
  · intro i j
    dsimp only [Matrix.of_apply]
    have hq : 0 ≤ triosTransQ n a i j := by
      by_cases h0 : i.val = 0
      · cases a <;> simp only [triosTransQ, h0, ↓reduceIte] <;> split_ifs <;> norm_num
      · by_cases h1 : i.val = 1
        · simp [triosTransQ, h1]; split_ifs <;> norm_num
        · by_cases h2 : i.val = 2
          · simp [triosTransQ, h2]; split_ifs <;> norm_num
          · by_cases hs : i.val < 3 + n
            · cases a with
              | sep => simp only [triosTransQ, h0, h1, h2, hs, ↓reduceIte]; split_ifs <;> norm_num
              | zero =>
                  by_cases hlt : i.val - 3 + 1 < n
                  · simp only [triosTransQ, h0, h1, h2, hs, hlt, ↓reduceIte]
                    have hge : (1 : ℚ) ≤ ((n - (i.val - 3) : ℕ) : ℚ) := by
                      exact_mod_cast (show 1 ≤ n - (i.val - 3) by omega)
                    have hp_pos : (0 : ℚ) ≤ 1 / ((n - (i.val - 3) : ℕ) : ℚ) := by positivity
                    have hp_le : (1 : ℚ) / ((n - (i.val - 3) : ℕ) : ℚ) ≤ 1 := by
                      rw [div_le_one (by linarith)]; exact hge
                    split_ifs <;> linarith
                  · simp only [triosTransQ, h0, h1, h2, hs, hlt, ↓reduceIte]; split_ifs <;> norm_num
              | one =>
                  by_cases hlt : i.val - 3 + 1 < n
                  · simp only [triosTransQ, h0, h1, h2, hs, hlt, ↓reduceIte]
                    have hge : (1 : ℚ) ≤ ((n - (i.val - 3) : ℕ) : ℚ) := by
                      exact_mod_cast (show 1 ≤ n - (i.val - 3) by omega)
                    have hp_pos : (0 : ℚ) ≤ 1 / ((n - (i.val - 3) : ℕ) : ℚ) := by positivity
                    have hp_le : (1 : ℚ) / ((n - (i.val - 3) : ℕ) : ℚ) ≤ 1 := by
                      rw [div_le_one (by linarith)]; exact hge
                    split_ifs <;> linarith
                  · simp only [triosTransQ, h0, h1, h2, hs, hlt, ↓reduceIte]; split_ifs <;> norm_num
            · by_cases ht0 : i.val < 3 + 3 * n
              · cases a <;> simp only [triosTransQ, h0, h1, h2, hs, ht0, ↓reduceIte] <;>
                  split_ifs <;> norm_num
              · cases a <;> simp only [triosTransQ, h0, h1, h2, hs, ht0, ↓reduceIte] <;>
                  split_ifs <;> norm_num
    exact_mod_cast hq
  · intro i
    dsimp only [Matrix.of_apply]
    have hsum_q : (∑ j : Fin (4 * n + 3), triosTransQ n a i j) = 1 := by
      by_cases h0 : i.val = 0
      · cases a <;> simp only [triosTransQ, h0, ↓reduceIte]
        · exact sum_ite_val_eq_q (by omega)
        · exact sum_ite_val_eq_q (by omega)
        · exact sum_ite_val_eq_q (by omega)
      · by_cases h1 : i.val = 1
        · simp only [triosTransQ, h1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
          exact sum_ite_val_eq_q (by omega)
        · by_cases h2 : i.val = 2
          · simp only [triosTransQ, h2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
              ↓reduceIte]
            exact sum_ite_val_eq_q (by omega)
          · by_cases hs : i.val < 3 + n
            · cases a with
              | sep =>
                  simp only [triosTransQ, h0, h1, h2, hs, ↓reduceIte]
                  exact sum_ite_val_eq_q (by omega)
              | zero =>
                  by_cases hlt : i.val - 3 + 1 < n
                  · simp only [triosTransQ, h0, h1, h2, hs, hlt, ↓reduceIte]
                    exact sum_ite_two_vals_q (by omega) (by omega) (by omega) _
                  · simp only [triosTransQ, h0, h1, h2, hs, hlt, ↓reduceIte]
                    exact sum_ite_val_eq_q (by omega)
              | one =>
                  by_cases hlt : i.val - 3 + 1 < n
                  · simp only [triosTransQ, h0, h1, h2, hs, hlt, ↓reduceIte]
                    exact sum_ite_two_vals_q (by omega) (by omega) (by omega) _
                  · simp only [triosTransQ, h0, h1, h2, hs, hlt, ↓reduceIte]
                    exact sum_ite_val_eq_q (by omega)
            · by_cases ht0 : i.val < 3 + 3 * n
              · cases a with
                | sep =>
                    simp only [triosTransQ, h0, h1, h2, hs, ht0, ↓reduceIte]
                    exact sum_ite_val_eq_q (by omega)
                | zero =>
                    by_cases hlt : i.val - (3 + n) + 1 < 2 * n
                    · simp only [triosTransQ, h0, h1, h2, hs, ht0, hlt, ↓reduceIte]
                      exact sum_ite_val_eq_q (by omega)
                    · simp only [triosTransQ, h0, h1, h2, hs, ht0, hlt, ↓reduceIte]
                      exact sum_ite_val_eq_q (by omega)
                | one =>
                    by_cases hlt : i.val - (3 + n) + 1 < 2 * n
                    · simp only [triosTransQ, h0, h1, h2, hs, ht0, hlt, ↓reduceIte]
                      exact sum_ite_val_eq_q (by omega)
                    · simp only [triosTransQ, h0, h1, h2, hs, ht0, hlt, ↓reduceIte]
                      exact sum_ite_val_eq_q (by omega)
              · cases a with
                | sep =>
                    simp only [triosTransQ, h0, h1, h2, hs, ht0, ↓reduceIte]
                    exact sum_ite_val_eq_q (by omega)
                | zero =>
                    by_cases hlt : i.val - (3 + 3 * n) + 1 < n
                    · simp only [triosTransQ, h0, h1, h2, hs, ht0, hlt, ↓reduceIte]
                      exact sum_ite_val_eq_q (by omega)
                    · simp only [triosTransQ, h0, h1, h2, hs, ht0, hlt, ↓reduceIte]
                      exact sum_ite_val_eq_q (by omega)
                | one =>
                    by_cases hlt : i.val - (3 + 3 * n) + 1 < n
                    · simp only [triosTransQ, h0, h1, h2, hs, ht0, hlt, ↓reduceIte]
                      exact sum_ite_val_eq_q (by omega)
                    · simp only [triosTransQ, h0, h1, h2, hs, ht0, hlt, ↓reduceIte]
                      exact sum_ite_val_eq_q (by omega)
    have hcast : (∑ j : Fin (4 * n + 3), (triosTransQ n a i j : ℝ)) =
        ((∑ j : Fin (4 * n + 3), triosTransQ n a i j : ℚ) : ℝ) :=
      (map_sum (Rat.castHom ℝ) (fun j => triosTransQ n a i j) Finset.univ).symm
    rw [hcast, hsum_q, Rat.cast_one]

/-- Explicit `(4 * n + 3)`-state pure-`ℚ` stochastic Las Vegas `1PFA` for `TRIOS(n, r)`
(`Theorem 5.1`, works for all `n ≥ 1`). -/
def triosLV (n : ℕ) (hn : 1 ≤ n) : LasVegas1PFA (4 * n + 3) TriosSym where
  pfa := {
    init := basisVec (triosQI n)
    init_stoch := basisVec_stoch (triosQI n)
    trans := fun a => Matrix.of fun i j => (triosTransQ n a i j : ℝ)
    trans_stoch := triosTrans_stoch n hn
    accept := {triosQA n}
  }
  reject := {triosQR n}
  disjoint := by
    rw [Finset.disjoint_singleton]
    intro h
    have := congrArg Fin.val h
    simp [triosQA, triosQR] at this

/-- Deterministic single-step helper for `triosLV`: if row `i` puts mass `1` on `target`, then
`vecMatMul (basisVec i) M = basisVec target`. -/
private theorem trios_basis_step {n : ℕ} {hn : 1 ≤ n} {a : TriosSym} {i target : Fin (4 * n + 3)}
    (hrow : ∀ j, (triosTransQ n a i j : ℝ) = if j = target then 1 else 0) :
    vecMatMul (basisVec i) ((triosLV n hn).pfa.trans a) = basisVec target := by
  rw [vecMatMul_basisVec]
  funext j
  simpa [triosLV, basisVec] using hrow j

/-- Accepting state `q_A` is absorbing on every word. -/
theorem triosLV_distFrom_qA (n : ℕ) (hn : 1 ≤ n) (w : List TriosSym) :
    (triosLV n hn).pfa.distFrom (basisVec (triosQA n)) w = basisVec (triosQA n) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      rw [PFA.distFrom_cons]
      have hst : vecMatMul (basisVec (triosQA n)) ((triosLV n hn).pfa.trans a) =
          basisVec (triosQA n) := by
        refine trios_basis_step fun j => ?_
        have h1 : (triosQA n).val = 1 := rfl
        simp only [triosTransQ, h1, ↓reduceIte]
        exact rat_ite_eq_basis (target := triosQA n)
      rw [hst, ih]

/-- Rejecting state `q_R` is absorbing on every word. -/
theorem triosLV_distFrom_qR (n : ℕ) (hn : 1 ≤ n) (w : List TriosSym) :
    (triosLV n hn).pfa.distFrom (basisVec (triosQR n)) w = basisVec (triosQR n) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      rw [PFA.distFrom_cons]
      have hst : vecMatMul (basisVec (triosQR n)) ((triosLV n hn).pfa.trans a) =
          basisVec (triosQR n) := by
        refine trios_basis_step fun j => ?_
        have h2 : (triosQR n).val = 2 := rfl
        simp only [triosTransQ, h2, ↓reduceIte]
        exact rat_ite_eq_basis (target := triosQR n)
      rw [hst, ih]

/-- Initial/neutral state `q_I` self-loops on any separator-free word. -/
theorem triosLV_distFrom_qI_bits (n : ℕ) (hn : 1 ≤ n) (w : List TriosSym)
    (hw : ∀ s ∈ w, s ≠ .sep) :
    (triosLV n hn).pfa.distFrom (basisVec (triosQI n)) w = basisVec (triosQI n) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      have ha : a ≠ .sep := hw a (List.mem_cons_self ..)
      have hw' : ∀ s ∈ w, s ≠ .sep := fun s hs => hw s (List.mem_cons_of_mem a hs)
      rw [PFA.distFrom_cons]
      have hst : vecMatMul (basisVec (triosQI n)) ((triosLV n hn).pfa.trans a) =
          basisVec (triosQI n) := by
        refine trios_basis_step fun j => ?_
        have h0 : (triosQI n).val = 0 := rfl
        cases a with
        | sep => exact (ha rfl).elim
        | zero =>
            simp only [triosTransQ, h0, ↓reduceIte]
            exact rat_ite_eq_basis (target := triosQI n)
        | one =>
            simp only [triosTransQ, h0, ↓reduceIte]
            exact rat_ite_eq_basis (target := triosQI n)
      rw [hst, ih hw']

/-- Delay chain `t_{d+1, 0}` on a separator-free word of length `≥ 2n - d` inspects the symbol at
0-based offset `2n - 1 - d`, transitioning to `q_A` on `.one` and `q_I` on `.zero`. -/
theorem triosLV_distFrom_t0 (n : ℕ) (hn : 1 ≤ n) :
    ∀ (rem : ℕ) (d : Fin (2 * n)), 2 * n - 1 - d.val = rem →
      ∀ (w : List TriosSym), (∀ s ∈ w, s ≠ .sep) → ∀ (hlen : rem < w.length),
      (triosLV n hn).pfa.distFrom (basisVec (triosT0 n d)) w =
        basisVec (if w[rem]'hlen = .one then triosQA n else triosQI n)
  | 0, d, hrem, w, hw, hlen => by
      cases w with
      | nil => simp at hlen
      | cons a w' =>
          have ha : a ≠ .sep := hw a (List.mem_cons_self ..)
          have hw' : ∀ s ∈ w', s ≠ .sep := fun s hs => hw s (List.mem_cons_of_mem a hs)
          rw [PFA.distFrom_cons]
          have hd_eq : d.val = 2 * n - 1 := by omega
          cases a with
          | sep => exact (ha rfl).elim
          | zero =>
              have hst : vecMatMul (basisVec (triosT0 n d)) ((triosLV n hn).pfa.trans .zero) =
                  basisVec (triosQI n) := by
                refine trios_basis_step fun j => ?_
                have hnot0 : (triosT0 n d).val ≠ 0 := by simp [triosT0]
                have hnot1 : (triosT0 n d).val ≠ 1 := by simp [triosT0]; omega
                have hnot2 : (triosT0 n d).val ≠ 2 := by simp [triosT0]; omega
                have hge_s : ¬ (triosT0 n d).val < 3 + n := by simp [triosT0]
                have hlt_t0 : (triosT0 n d).val < 3 + 3 * n := by simp [triosT0]; omega
                have hlast : ¬ (triosT0 n d).val - (3 + n) + 1 < 2 * n := by simp [triosT0]; omega
                simp only [triosTransQ, hnot0, hnot1, hnot2, hge_s, hlt_t0, hlast, ↓reduceIte]
                exact rat_ite_eq_basis (target := triosQI n)
              rw [hst, triosLV_distFrom_qI_bits n hn w' hw']
              simp
          | one =>
              have hst : vecMatMul (basisVec (triosT0 n d)) ((triosLV n hn).pfa.trans .one) =
                  basisVec (triosQA n) := by
                refine trios_basis_step fun j => ?_
                have hnot0 : (triosT0 n d).val ≠ 0 := by simp [triosT0]
                have hnot1 : (triosT0 n d).val ≠ 1 := by simp [triosT0]; omega
                have hnot2 : (triosT0 n d).val ≠ 2 := by simp [triosT0]; omega
                have hge_s : ¬ (triosT0 n d).val < 3 + n := by simp [triosT0]
                have hlt_t0 : (triosT0 n d).val < 3 + 3 * n := by simp [triosT0]; omega
                have hlast : ¬ (triosT0 n d).val - (3 + n) + 1 < 2 * n := by simp [triosT0]; omega
                simp only [triosTransQ, hnot0, hnot1, hnot2, hge_s, hlt_t0, hlast, ↓reduceIte]
                exact rat_ite_eq_basis (target := triosQA n)
              rw [hst, triosLV_distFrom_qA n hn w']
              simp
  | rem + 1, d, hrem, w, hw, hlen => by
      cases w with
      | nil => simp at hlen
      | cons a w' =>
          have ha : a ≠ .sep := hw a (List.mem_cons_self ..)
          have hw' : ∀ s ∈ w', s ≠ .sep := fun s hs => hw s (List.mem_cons_of_mem a hs)
          rw [PFA.distFrom_cons]
          have hd_next : d.val + 1 < 2 * n := by omega
          let d' : Fin (2 * n) := ⟨d.val + 1, hd_next⟩
          have hst : vecMatMul (basisVec (triosT0 n d)) ((triosLV n hn).pfa.trans a) =
              basisVec (triosT0 n d') := by
            refine trios_basis_step fun j => ?_
            have hnot0 : (triosT0 n d).val ≠ 0 := by simp [triosT0]
            have hnot1 : (triosT0 n d).val ≠ 1 := by simp [triosT0]; omega
            have hnot2 : (triosT0 n d).val ≠ 2 := by simp [triosT0]; omega
            have hge_s : ¬ (triosT0 n d).val < 3 + n := by simp [triosT0]
            have hlt_t0 : (triosT0 n d).val < 3 + 3 * n := by simp [triosT0]; omega
            have hstep_lt : (triosT0 n d).val - (3 + n) + 1 < 2 * n := by simp [triosT0]; omega
            have hval : (triosT0 n d).val + 1 = (triosT0 n d').val := by simp [triosT0, d']; omega
            cases a with
            | sep => exact (ha rfl).elim
            | zero =>
                simp only [triosTransQ, hnot0, hnot1, hnot2, hge_s, hlt_t0, hstep_lt, ↓reduceIte,
                  hval]
                exact rat_ite_eq_basis (target := triosT0 n d')
            | one =>
                simp only [triosTransQ, hnot0, hnot1, hnot2, hge_s, hlt_t0, hstep_lt, ↓reduceIte,
                  hval]
                exact rat_ite_eq_basis (target := triosT0 n d')
          rw [hst]
          have hlen' : rem < w'.length := by simp at hlen; omega
          simpa using triosLV_distFrom_t0 n hn rem d' (by simp [d']; omega) w' hw' hlen'

/-- Delay chain `t_{d+1, 1}` on a separator-free word of length `≥ n - d` inspects the symbol at
0-based offset `n - 1 - d`, transitioning to `q_R` on `.zero` and `q_I` on `.one`. -/
theorem triosLV_distFrom_t1 (n : ℕ) (hn : 1 ≤ n) :
    ∀ (rem : ℕ) (d : Fin n), n - 1 - d.val = rem →
      ∀ (w : List TriosSym), (∀ s ∈ w, s ≠ .sep) → ∀ (hlen : rem < w.length),
      (triosLV n hn).pfa.distFrom (basisVec (triosT1 n d)) w =
        basisVec (if w[rem]'hlen = .zero then triosQR n else triosQI n)
  | 0, d, hrem, w, hw, hlen => by
      cases w with
      | nil => simp at hlen
      | cons a w' =>
          have ha : a ≠ .sep := hw a (List.mem_cons_self ..)
          have hw' : ∀ s ∈ w', s ≠ .sep := fun s hs => hw s (List.mem_cons_of_mem a hs)
          rw [PFA.distFrom_cons]
          have hd_eq : d.val = n - 1 := by omega
          cases a with
          | sep => exact (ha rfl).elim
          | zero =>
              have hst : vecMatMul (basisVec (triosT1 n d)) ((triosLV n hn).pfa.trans .zero) =
                  basisVec (triosQR n) := by
                refine trios_basis_step fun j => ?_
                have hnot0 : (triosT1 n d).val ≠ 0 := by simp [triosT1]
                have hnot1 : (triosT1 n d).val ≠ 1 := by simp [triosT1]; omega
                have hnot2 : (triosT1 n d).val ≠ 2 := by simp [triosT1]; omega
                have hge_s : ¬ (triosT1 n d).val < 3 + n := by simp [triosT1]; omega
                have hge_t0 : ¬ (triosT1 n d).val < 3 + 3 * n := by simp [triosT1]
                have hlast : ¬ (triosT1 n d).val - (3 + 3 * n) + 1 < n := by simp [triosT1]; omega
                simp only [triosTransQ, hnot0, hnot1, hnot2, hge_s, hge_t0, hlast, ↓reduceIte]
                exact rat_ite_eq_basis (target := triosQR n)
              rw [hst, triosLV_distFrom_qR n hn w']
              simp
          | one =>
              have hst : vecMatMul (basisVec (triosT1 n d)) ((triosLV n hn).pfa.trans .one) =
                  basisVec (triosQI n) := by
                refine trios_basis_step fun j => ?_
                have hnot0 : (triosT1 n d).val ≠ 0 := by simp [triosT1]
                have hnot1 : (triosT1 n d).val ≠ 1 := by simp [triosT1]; omega
                have hnot2 : (triosT1 n d).val ≠ 2 := by simp [triosT1]; omega
                have hge_s : ¬ (triosT1 n d).val < 3 + n := by simp [triosT1]; omega
                have hge_t0 : ¬ (triosT1 n d).val < 3 + 3 * n := by simp [triosT1]
                have hlast : ¬ (triosT1 n d).val - (3 + 3 * n) + 1 < n := by simp [triosT1]; omega
                simp only [triosTransQ, hnot0, hnot1, hnot2, hge_s, hge_t0, hlast, ↓reduceIte]
                exact rat_ite_eq_basis (target := triosQI n)
              rw [hst, triosLV_distFrom_qI_bits n hn w' hw']
              simp
  | rem + 1, d, hrem, w, hw, hlen => by
      cases w with
      | nil => simp at hlen
      | cons a w' =>
          have ha : a ≠ .sep := hw a (List.mem_cons_self ..)
          have hw' : ∀ s ∈ w', s ≠ .sep := fun s hs => hw s (List.mem_cons_of_mem a hs)
          rw [PFA.distFrom_cons]
          have hd_next : d.val + 1 < n := by omega
          let d' : Fin n := ⟨d.val + 1, hd_next⟩
          have hst : vecMatMul (basisVec (triosT1 n d)) ((triosLV n hn).pfa.trans a) =
              basisVec (triosT1 n d') := by
            refine trios_basis_step fun j => ?_
            have hnot0 : (triosT1 n d).val ≠ 0 := by simp [triosT1]
            have hnot1 : (triosT1 n d).val ≠ 1 := by simp [triosT1]; omega
            have hnot2 : (triosT1 n d).val ≠ 2 := by simp [triosT1]; omega
            have hge_s : ¬ (triosT1 n d).val < 3 + n := by simp [triosT1]; omega
            have hge_t0 : ¬ (triosT1 n d).val < 3 + 3 * n := by simp [triosT1]
            have hstep_lt : (triosT1 n d).val - (3 + 3 * n) + 1 < n := by simp [triosT1]; omega
            have hval : (triosT1 n d).val + 1 = (triosT1 n d').val := by simp [triosT1, d']; omega
            cases a with
            | sep => exact (ha rfl).elim
            | zero =>
                simp only [triosTransQ, hnot0, hnot1, hnot2, hge_s, hge_t0, hstep_lt, ↓reduceIte,
                  hval]
                exact rat_ite_eq_basis (target := triosT1 n d')
            | one =>
                simp only [triosTransQ, hnot0, hnot1, hnot2, hge_s, hge_t0, hstep_lt, ↓reduceIte,
                  hval]
                exact rat_ite_eq_basis (target := triosT1 n d')
          rw [hst]
          have hlen' : rem < w'.length := by simp at hlen; omega
          simpa using triosLV_distFrom_t1 n hn rem d' (by simp [d']; omega) w' hw' hlen'

/-- Target outcome state when bit position `j` of segment `# x u v` is sampled by `triosLV`. -/
def triosBitOutcome {n : ℕ} (x u v : Fin n → Bool) (j : Fin n) : Fin (4 * n + 3) :=
  if x j = false then
    if v j = true then triosQA n else triosQI n
  else
    if u j = false then triosQR n else triosQI n

/-- Exact distribution of `triosLV n hn` starting at sampling state `s_{k+1}` on the suffix
`drop k (bitWord x) ++ bitWord u ++ bitWord v`: uniform over all remaining bit indices `j ≥ k`. -/
theorem triosLV_distFrom_s (n : ℕ) (hn : 1 ≤ n) (x u v : Fin n → Bool) :
    ∀ (rem : ℕ) (k : Fin n), n - 1 - k.val = rem →
      (triosLV n hn).pfa.distFrom (basisVec (triosS n k))
          ((bitWord x).drop k.val ++ bitWord u ++ bitWord v) =
        fun q => (1 / ((rem + 1 : ℕ) : ℝ)) *
          ∑ j : Fin n, if k.val ≤ j.val then basisVec (triosBitOutcome x u v j) q else 0 := by
  intro rem
  induction rem with
  | zero =>
      intro k hrem
      have hk_last : k.val = n - 1 := by omega
      have hdrop : (bitWord x).drop k.val = [if x k then .one else .zero] := by
        have hlen : ((bitWord x).drop k.val).length = 1 := by simp; omega
        cases h : (bitWord x).drop k.val with
        | nil => rw [h] at hlen; simp at hlen
        | cons a rest =>
            rw [h] at hlen
            have hrest : rest = [] := by
              simp only [List.length_cons] at hlen
              exact List.eq_nil_of_length_eq_zero (by omega)
            subst hrest
            have ha : a = (bitWord x)[k.val]'(by simp) := by
              have h0 : ((bitWord x).drop k.val)[0]'(by rw [h]; simp) = a := by simp [h]
              simpa [List.getElem_drop] using h0.symm
            simp only [bitWord, List.getElem_ofFn, Fin.eta] at ha
            rw [ha]
      have hno_sep : ∀ s ∈ bitWord u ++ bitWord v, s ≠ .sep := by
        intro s hs
        rw [List.mem_append] at hs
        rcases hs with h | h
        · exact bitWord_no_sep u s h
        · exact bitWord_no_sep v s h
      have hsum_single : ∀ q,
          (∑ j : Fin n, if k.val ≤ j.val then basisVec (triosBitOutcome x u v j) q else 0) =
            basisVec (triosBitOutcome x u v k) q := by
        intro q
        have h1 : ∀ j : Fin n,
            (if k.val ≤ j.val then basisVec (triosBitOutcome x u v j) q else 0) =
              if j = k then basisVec (triosBitOutcome x u v k) q else 0 := by
          intro j
          by_cases hj : j = k
          · subst hj; simp
          · have hlt : ¬ k.val ≤ j.val := by
              have hne : j.val ≠ k.val := fun h => hj (Fin.ext h)
              omega
            simp [hj, hlt]
        simp_rw [h1]
        simp
      rw [hdrop]
      simp only [List.cons_append, List.nil_append, PFA.distFrom_cons]
      have hnot0 : (triosS n k).val ≠ 0 := by simp [triosS]
      have hnot1 : (triosS n k).val ≠ 1 := by simp [triosS]; omega
      have hnot2 : (triosS n k).val ≠ 2 := by simp [triosS]; omega
      have hlt_s : (triosS n k).val < 3 + n := by simp [triosS]
      have hlast_s : ¬ (triosS n k).val - 3 + 1 < n := by simp [triosS]; omega
      cases hxk : x k with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hst : vecMatMul (basisVec (triosS n k)) ((triosLV n hn).pfa.trans .zero) =
              basisVec (triosT0 n ⟨0, by omega⟩) := by
            refine trios_basis_step fun j => ?_
            simp only [triosTransQ, hnot0, hnot1, hnot2, hlt_s, hlast_s, ↓reduceIte]
            exact rat_ite_eq_basis (target := triosT0 n ⟨0, by omega⟩)
          rw [hst, triosLV_distFrom_t0 n hn (2 * n - 1) ⟨0, by omega⟩ (by simp)
            (bitWord u ++ bitWord v) hno_sep (by simp; omega)]
          have hget : (bitWord u ++ bitWord v)[2 * n - 1]'(by simp; omega) =
              if v k then .one else .zero := by
            rw [List.getElem_append_right (by simp; omega)]
            simp only [bitWord, List.getElem_ofFn]
            have hidx : 2 * n - 1 - (List.ofFn fun i : Fin n =>
                if u i = true then TriosSym.one else TriosSym.zero).length = k.val := by
              simp; omega
            simp only [hidx, Fin.eta]
          rw [hget]
          funext q
          rw [hsum_single q]
          cases hvk : v k <;> simp [triosBitOutcome, hxk, hvk]
      | true =>
          simp only [↓reduceIte]
          have hst : vecMatMul (basisVec (triosS n k)) ((triosLV n hn).pfa.trans .one) =
              basisVec (triosT1 n ⟨0, by omega⟩) := by
            refine trios_basis_step fun j => ?_
            simp only [triosTransQ, hnot0, hnot1, hnot2, hlt_s, hlast_s, ↓reduceIte]
            exact rat_ite_eq_basis (target := triosT1 n ⟨0, by omega⟩)
          rw [hst, triosLV_distFrom_t1 n hn (n - 1) ⟨0, by omega⟩ (by simp)
            (bitWord u ++ bitWord v) hno_sep (by simp; omega)]
          have hget : (bitWord u ++ bitWord v)[n - 1]'(by simp; omega) =
              if u k then .one else .zero := by
            rw [List.getElem_append_left (by simp; omega)]
            simp only [bitWord, List.getElem_ofFn]
            have hidx : n - 1 = k.val := by omega
            simp only [hidx, Fin.eta]
          rw [hget]
          funext q
          rw [hsum_single q]
          cases huk : u k <;> simp [triosBitOutcome, hxk, huk]
  | succ rem ih =>
      intro k hrem
      have hk_lt : k.val + 1 < n := by omega
      let k' : Fin n := ⟨k.val + 1, hk_lt⟩
      have hdrop : (bitWord x).drop k.val =
          (if x k then .one else .zero) :: (bitWord x).drop (k.val + 1) := by
        have hlt : k.val < (bitWord x).length := by simp
        rw [List.drop_eq_getElem_cons hlt]
        simp [bitWord]
      let tail := (bitWord x).drop (k.val + 1) ++ bitWord u ++ bitWord v
      have htail_len : tail.length = 3 * n - 1 - k.val := by
        simp only [tail, List.length_append, List.length_drop, bitWord_length]
        omega
      have htail_no_sep : ∀ s ∈ tail, s ≠ .sep := by
        intro s hs
        simp only [tail, List.mem_append] at hs
        rcases hs with (h | h) | h
        · exact bitWord_no_sep x s (List.mem_of_mem_drop h)
        · exact bitWord_no_sep u s h
        · exact bitWord_no_sep v s h
      have hnot0 : (triosS n k).val ≠ 0 := by simp [triosS]
      have hnot1 : (triosS n k).val ≠ 1 := by simp [triosS]; omega
      have hnot2 : (triosS n k).val ≠ 2 := by simp [triosS]; omega
      have hlt_s : (triosS n k).val < 3 + n := by simp [triosS]
      have hstep_s : (triosS n k).val - 3 + 1 < n := by simp [triosS]; omega
      have hden_eq : n - ((triosS n k).val - 3) = rem + 2 := by simp [triosS]; omega
      have hp_pos : (0 : ℝ) < ((rem + 2 : ℕ) : ℝ) := by positivity
      let p : ℝ := 1 / ((rem + 2 : ℕ) : ℝ)
      have h1mp : 1 - p = ((rem + 1 : ℕ) : ℝ) / ((rem + 2 : ℕ) : ℝ) := by
        dsimp only [p]; field_simp [ne_of_gt hp_pos]; push_cast; ring
      have hih := ih k' (by simp [k']; omega)
      have hsplit_sum : ∀ q,
          (∑ j : Fin n, if k.val ≤ j.val then basisVec (triosBitOutcome x u v j) q else 0) =
            basisVec (triosBitOutcome x u v k) q +
              ∑ j : Fin n, if k'.val ≤ j.val then basisVec (triosBitOutcome x u v j) q else 0 := by
        intro q
        have h1 : ∀ j : Fin n,
            (if k.val ≤ j.val then basisVec (triosBitOutcome x u v j) q else 0) =
              (if j = k then basisVec (triosBitOutcome x u v k) q else 0) +
              (if k'.val ≤ j.val then basisVec (triosBitOutcome x u v j) q else 0) := by
          intro j
          by_cases hj : j = k
          · subst hj; have hnot : ¬ k'.val ≤ j.val := by simp [k']
            simp [hnot]
          · have hne : j.val ≠ k.val := fun h => hj (Fin.ext h)
            by_cases hle : k.val ≤ j.val
            · have hle' : k'.val ≤ j.val := by simp [k']; omega
              simp [hj, hle, hle']
            · have hle' : ¬ k'.val ≤ j.val := by simp [k']; omega
              simp [hj, hle, hle']
        simp_rw [h1, Finset.sum_add_distrib]
        simp
      rw [hdrop]
      simp only [List.cons_append, PFA.distFrom_cons]
      change (triosLV n hn).pfa.distFrom
          (vecMatMul (basisVec (triosS n k)) ((triosLV n hn).pfa.trans (if x k then .one else .zero)))
          tail = _
      cases hxk : x k with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hstep_vec : vecMatMul (basisVec (triosS n k)) ((triosLV n hn).pfa.trans .zero) =
              fun q => p * basisVec (triosT0 n ⟨0, by omega⟩) q +
                (1 - p) * basisVec (triosS n k') q := by
            rw [vecMatMul_basisVec]
            funext q
            dsimp only [triosLV, Matrix.of_apply]
            simp only [triosTransQ, hnot0, hnot1, hnot2, hlt_s, hstep_s, ↓reduceIte, hden_eq]
            have hval_k' : (triosS n k).val + 1 = (triosS n k').val := by simp [triosS, k']; omega
            rw [hval_k']
            by_cases hq1 : q.val = 3 + n
            · have hq1' : q = triosT0 n ⟨0, by omega⟩ := Fin.ext hq1
              have hq2 : q ≠ triosS n k' := fun h => by
                have := congrArg Fin.val h; simp [triosS, k'] at this; omega
              dsimp only [basisVec, p]
              simp only [hq1, hq2, ↓reduceIte]
              simp only [hq1', ↓reduceIte]
              push_cast; ring
            · have hq1' : q ≠ triosT0 n ⟨0, by omega⟩ := fun h => hq1 (congrArg Fin.val h)
              by_cases hq2 : q.val = (triosS n k').val
              · have hq2' : q = triosS n k' := Fin.ext hq2
                dsimp only [basisVec, p]
                simp only [hq1, hq1', ↓reduceIte]
                simp only [hq2', ↓reduceIte]
                push_cast; ring
              · have hq2' : q ≠ triosS n k' := fun h => hq2 (congrArg Fin.val h)
                dsimp only [basisVec]
                simp only [hq1, hq2, hq1', hq2', ↓reduceIte]
                push_cast; ring
          rw [hstep_vec, distFrom_add, distFrom_smul, distFrom_smul,
            triosLV_distFrom_t0 n hn (2 * n - 1) ⟨0, by omega⟩ (by simp) tail htail_no_sep (by omega)]
          have hget : tail[2 * n - 1]'(by omega) = if v k then .one else .zero := by
            have hlen12 : ((bitWord x).drop (k.val + 1) ++ bitWord u).length = 2 * n - 1 - k.val := by
              simp only [List.length_append, List.length_drop, bitWord_length]; omega
            dsimp only [tail]
            rw [List.getElem_append_right (by omega)]
            simp only [bitWord, List.getElem_ofFn]
            have hidx : 2 * n - 1 - ((List.ofFn fun i : Fin n =>
                if x i = true then TriosSym.one else TriosSym.zero).drop (k.val + 1) ++
                List.ofFn fun i : Fin n =>
                  if u i = true then TriosSym.one else TriosSym.zero).length = k.val := by
              simp; omega
            simp only [hidx, Fin.eta]
          rw [hget]
          change (fun q => p * basisVec (if (if v k then TriosSym.one else TriosSym.zero) = .one
              then triosQA n else triosQI n) q +
            (1 - p) * (triosLV n hn).pfa.distFrom (basisVec (triosS n k')) tail q) = _
          have htail_eq : tail = (bitWord x).drop k'.val ++ bitWord u ++ bitWord v := rfl
          rw [htail_eq, hih]
          funext q
          rw [hsplit_sum q, h1mp]
          have hterm : basisVec (if (if v k then TriosSym.one else TriosSym.zero) = .one
              then triosQA n else triosQI n) q = basisVec (triosBitOutcome x u v k) q := by
            cases hvk : v k <;> simp [triosBitOutcome, hxk, hvk]
          rw [hterm]
          dsimp only [p]
          have hpos1 : ((rem + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [ne_of_gt hp_pos, hpos1]
      | true =>
          simp only [↓reduceIte]
          have hstep_vec : vecMatMul (basisVec (triosS n k)) ((triosLV n hn).pfa.trans .one) =
              fun q => p * basisVec (triosT1 n ⟨0, by omega⟩) q +
                (1 - p) * basisVec (triosS n k') q := by
            rw [vecMatMul_basisVec]
            funext q
            dsimp only [triosLV, Matrix.of_apply]
            simp only [triosTransQ, hnot0, hnot1, hnot2, hlt_s, hstep_s, ↓reduceIte, hden_eq]
            have hval_k' : (triosS n k).val + 1 = (triosS n k').val := by simp [triosS, k']; omega
            rw [hval_k']
            by_cases hq1 : q.val = 3 + 3 * n
            · have hq1' : q = triosT1 n ⟨0, by omega⟩ := Fin.ext hq1
              have hq2 : q ≠ triosS n k' := fun h => by
                have := congrArg Fin.val h; simp [triosS, k'] at this; omega
              dsimp only [basisVec, p]
              simp only [hq1, hq2, ↓reduceIte]
              simp only [hq1', ↓reduceIte]
              push_cast; ring
            · have hq1' : q ≠ triosT1 n ⟨0, by omega⟩ := fun h => hq1 (congrArg Fin.val h)
              by_cases hq2 : q.val = (triosS n k').val
              · have hq2' : q = triosS n k' := Fin.ext hq2
                dsimp only [basisVec, p]
                simp only [hq1, hq1', ↓reduceIte]
                simp only [hq2', ↓reduceIte]
                push_cast; ring
              · have hq2' : q ≠ triosS n k' := fun h => hq2 (congrArg Fin.val h)
                dsimp only [basisVec]
                simp only [hq1, hq2, hq1', hq2', ↓reduceIte]
                push_cast; ring
          rw [hstep_vec, distFrom_add, distFrom_smul, distFrom_smul,
            triosLV_distFrom_t1 n hn (n - 1) ⟨0, by omega⟩ (by simp) tail htail_no_sep (by omega)]
          have hget : tail[n - 1]'(by omega) = if u k then .one else .zero := by
            have hlen1 : ((bitWord x).drop (k.val + 1)).length = n - 1 - k.val := by
              simp only [List.length_drop, bitWord_length]; omega
            have hlen12 : ((bitWord x).drop (k.val + 1) ++ bitWord u).length = 2 * n - 1 - k.val := by
              simp only [List.length_append, List.length_drop, bitWord_length]; omega
            dsimp only [tail]
            rw [List.getElem_append_left (by omega)]
            rw [List.getElem_append_right (by omega)]
            simp only [bitWord, List.getElem_ofFn]
            have hidx : n - 1 - ((List.ofFn fun i : Fin n =>
                if x i = true then TriosSym.one else TriosSym.zero).drop (k.val + 1)).length =
                k.val := by
              simp; omega
            simp only [hidx, Fin.eta]
          rw [hget]
          change (fun q => p * basisVec (if (if u k then TriosSym.one else TriosSym.zero) = .zero
              then triosQR n else triosQI n) q +
            (1 - p) * (triosLV n hn).pfa.distFrom (basisVec (triosS n k')) tail q) = _
          have htail_eq : tail = (bitWord x).drop k'.val ++ bitWord u ++ bitWord v := rfl
          rw [htail_eq, hih]
          funext q
          rw [hsplit_sum q, h1mp]
          have hterm : basisVec (if (if u k then TriosSym.one else TriosSym.zero) = .zero
              then triosQR n else triosQI n) q = basisVec (triosBitOutcome x u v k) q := by
            cases huk : u k <;> simp [triosBitOutcome, hxk, huk]
          rw [hterm]
          dsimp only [p]
          have hpos1 : ((rem + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [ne_of_gt hp_pos, hpos1]

/-- Exact single-segment evolution of `triosLV` from `q_I` on `# x u v`. -/
theorem triosLV_distFrom_seg (n : ℕ) (hn : 1 ≤ n) (x u v : Fin n → Bool) :
    (triosLV n hn).pfa.distFrom (basisVec (triosQI n)) (triosSeg x u v) =
      fun q => (1 / (n : ℝ)) * ∑ j : Fin n, basisVec (triosBitOutcome x u v j) q := by
  unfold triosSeg
  rw [PFA.distFrom_cons]
  have hst : vecMatMul (basisVec (triosQI n)) ((triosLV n hn).pfa.trans .sep) =
      basisVec (triosS n ⟨0, hn⟩) := by
    refine trios_basis_step fun j => ?_
    have h0 : (triosQI n).val = 0 := rfl
    simp only [triosTransQ, h0, ↓reduceIte]
    exact rat_ite_eq_basis (target := triosS n ⟨0, hn⟩)
  rw [hst]
  have h1 := triosLV_distFrom_s n hn x u v (n - 1) ⟨0, hn⟩ (by simp)
  have hdrop0 : (bitWord x).drop 0 = bitWord x := List.drop_zero
  rw [hdrop0] at h1
  rw [h1]
  have hn_eq : n - 1 + 1 = n := by omega
  simp [hn_eq]

/-- Yes-segment evolution of `triosLV` on `# x x y` when `∃ j, x j = false ∧ y j = true`:
mass moves solely between `q_A` (probability `p ≥ 1 / n`) and `q_I` (probability `1 - p ≤ (n-1)/n`),
with zero mass on `q_R`. -/
theorem triosLV_yes_seg (n : ℕ) (hn : 1 ≤ n) (x y : Fin n → Bool)
    (hw : ∃ j, x j = false ∧ y j = true) :
    ∃ p : ℝ, 1 / (n : ℝ) ≤ p ∧ p ≤ 1 ∧
      (triosLV n hn).pfa.distFrom (basisVec (triosQI n)) (triosSeg x x y) =
        fun q => p * basisVec (triosQA n) q + (1 - p) * basisVec (triosQI n) q := by
  classical
  let hits : Finset (Fin n) := Finset.univ.filter fun j => x j = false ∧ y j = true
  have hne : hits.Nonempty := by
    obtain ⟨j, hj⟩ := hw
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  have hcard_ge : 1 ≤ hits.card := Finset.card_pos.mpr hne
  have hcard_le : hits.card ≤ n := by
    calc hits.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
      _ = n := Fintype.card_fin n
  let p : ℝ := (hits.card : ℝ) / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  refine ⟨p, ?_, ?_, ?_⟩
  · dsimp only [p]
    rw [div_le_div_iff_of_pos_right hn_pos]
    exact_mod_cast hcard_ge
  · dsimp only [p]
    rw [div_le_one hn_pos]
    exact_mod_cast hcard_le
  · rw [triosLV_distFrom_seg]
    funext q
    have hsplit : ∀ j : Fin n,
        basisVec (triosBitOutcome x x y j) q =
          if j ∈ hits then basisVec (triosQA n) q else basisVec (triosQI n) q := by
      intro j
      by_cases hj : j ∈ hits
      · obtain ⟨_, hxf, hyt⟩ := Finset.mem_filter.mp hj
        simp [hj, triosBitOutcome, hxf, hyt]
      · simp only [hj, ↓reduceIte]
        have hnot : ¬ (x j = false ∧ y j = true) := fun h =>
          hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
        cases hxj : x j <;> cases hyj : y j <;> simp [triosBitOutcome, hxj, hyj] at hnot ⊢
    simp_rw [hsplit]
    rw [Finset.sum_ite]
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hcompl : (Finset.univ.filter fun j : Fin n => j ∉ hits).card = n - hits.card := by
      have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := fun j => j ∈ hits)
      have h2 : (Finset.univ.filter fun j : Fin n => j ∈ hits) = hits := by
        ext j; simp
      rw [h2, Finset.card_univ, Fintype.card_fin] at h1
      omega
    have hmem : (Finset.univ.filter fun j : Fin n => j ∈ hits) = hits := by ext j; simp
    rw [hmem, hcompl]
    have hcast : ((n - hits.card : ℕ) : ℝ) = (n : ℝ) - (hits.card : ℝ) := by
      exact Nat.cast_sub hcard_le
    rw [hcast]
    dsimp only [p]
    field_simp [ne_of_gt hn_pos]

/-- No-segment evolution of `triosLV` on `# x y x` when `∃ j, x j = true ∧ y j = false`:
mass moves solely between `q_R` (probability `p ≥ 1 / n`) and `q_I` (probability `1 - p ≤ (n-1)/n`),
with zero mass on `q_A`. -/
theorem triosLV_no_seg (n : ℕ) (hn : 1 ≤ n) (x y : Fin n → Bool)
    (hw : ∃ j, x j = true ∧ y j = false) :
    ∃ p : ℝ, 1 / (n : ℝ) ≤ p ∧ p ≤ 1 ∧
      (triosLV n hn).pfa.distFrom (basisVec (triosQI n)) (triosSeg x y x) =
        fun q => p * basisVec (triosQR n) q + (1 - p) * basisVec (triosQI n) q := by
  classical
  let hits : Finset (Fin n) := Finset.univ.filter fun j => x j = true ∧ y j = false
  have hne : hits.Nonempty := by
    obtain ⟨j, hj⟩ := hw
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  have hcard_ge : 1 ≤ hits.card := Finset.card_pos.mpr hne
  have hcard_le : hits.card ≤ n := by
    calc hits.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
      _ = n := Fintype.card_fin n
  let p : ℝ := (hits.card : ℝ) / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  refine ⟨p, ?_, ?_, ?_⟩
  · dsimp only [p]
    rw [div_le_div_iff_of_pos_right hn_pos]
    exact_mod_cast hcard_ge
  · dsimp only [p]
    rw [div_le_one hn_pos]
    exact_mod_cast hcard_le
  · rw [triosLV_distFrom_seg]
    funext q
    have hsplit : ∀ j : Fin n,
        basisVec (triosBitOutcome x y x j) q =
          if j ∈ hits then basisVec (triosQR n) q else basisVec (triosQI n) q := by
      intro j
      by_cases hj : j ∈ hits
      · obtain ⟨_, hxt, hyf⟩ := Finset.mem_filter.mp hj
        simp [hj, triosBitOutcome, hxt, hyf]
      · simp only [hj, ↓reduceIte]
        have hnot : ¬ (x j = true ∧ y j = false) := fun h =>
          hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
        cases hxj : x j <;> cases hyj : y j <;> simp [triosBitOutcome, hxj, hyj] at hnot ⊢
    simp_rw [hsplit]
    rw [Finset.sum_ite]
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hcompl : (Finset.univ.filter fun j : Fin n => j ∉ hits).card = n - hits.card := by
      have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := fun j => j ∈ hits)
      have h2 : (Finset.univ.filter fun j : Fin n => j ∈ hits) = hits := by ext j; simp
      rw [h2, Finset.card_univ, Fintype.card_fin] at h1
      omega
    have hmem : (Finset.univ.filter fun j : Fin n => j ∈ hits) = hits := by ext j; simp
    rw [hmem, hcompl]
    have hcast : ((n - hits.card : ℕ) : ℝ) = (n : ℝ) - (hits.card : ℝ) := by
      exact Nat.cast_sub hcard_le
    rw [hcast]
    dsimp only [p]
    field_simp [ne_of_gt hn_pos]

/-- Multi-segment accumulation on yes-instances: neutral mass shrinks by at least `(n - 1) / n`
per segment and all non-neutral mass accumulates exclusively in `q_A`. -/
theorem triosLV_yes_concat (n : ℕ) (hn : 1 ≤ n) :
    ∀ (r : ℕ) (xs ys : Fin r → (Fin n → Bool)),
      (∀ i, ∃ j, xs i j = false ∧ ys i j = true) →
      ∃ ν : ℝ, 0 ≤ ν ∧ ν ≤ (((n : ℝ) - 1) / (n : ℝ)) ^ r ∧
        (triosLV n hn).pfa.dist (triosConcat fun i => triosSeg (xs i) (xs i) (ys i)) =
          fun q => (1 - ν) * basisVec (triosQA n) q + ν * basisVec (triosQI n) q
  | 0, _, _, _ =>
      ⟨1, by norm_num, by simp, by funext q; simp [triosConcat, triosLV]⟩
  | r + 1, xs, ys, h => by
      obtain ⟨p, hp_ge, hp_le, hseg⟩ := triosLV_yes_seg n hn (xs 0) (ys 0) (h 0)
      obtain ⟨ν', hν0, hν_le, htail⟩ :=
        triosLV_yes_concat n hn r (fun i => xs i.succ) (fun i => ys i.succ) (fun i => h i.succ)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have h1mp_le : 1 - p ≤ ((n : ℝ) - 1) / (n : ℝ) := by
        have : 1 - 1 / (n : ℝ) = ((n : ℝ) - 1) / (n : ℝ) := by
          field_simp [ne_of_gt hn_pos]
        linarith
      have h1mp_nn : 0 ≤ 1 - p := by linarith
      refine ⟨(1 - p) * ν', mul_nonneg h1mp_nn hν0, ?_, ?_⟩
      · rw [pow_succ']
        exact mul_le_mul h1mp_le hν_le hν0 (by
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          exact div_nonneg (by linarith) (le_of_lt hn_pos))
      · dsimp only [triosConcat]
        rw [PFA.dist_append]
        change (triosLV n hn).pfa.distFrom
            ((triosLV n hn).pfa.distFrom (basisVec (triosQI n)) (triosSeg (xs 0) (xs 0) (ys 0))) _ = _
        rw [hseg, distFrom_add, distFrom_smul, distFrom_smul, triosLV_distFrom_qA]
        change (fun q => p * basisVec (triosQA n) q +
            (1 - p) * (triosLV n hn).pfa.dist (triosConcat fun i : Fin r =>
              triosSeg (xs i.succ) (xs i.succ) (ys i.succ)) q) = _
        rw [htail]
        funext q
        ring

/-- Multi-segment accumulation on no-instances: neutral mass shrinks by at least `(n - 1) / n`
per segment and all non-neutral mass accumulates exclusively in `q_R`. -/
theorem triosLV_no_concat (n : ℕ) (hn : 1 ≤ n) :
    ∀ (r : ℕ) (xs ys : Fin r → (Fin n → Bool)),
      (∀ i, ∃ j, xs i j = true ∧ ys i j = false) →
      ∃ ν : ℝ, 0 ≤ ν ∧ ν ≤ (((n : ℝ) - 1) / (n : ℝ)) ^ r ∧
        (triosLV n hn).pfa.dist (triosConcat fun i => triosSeg (xs i) (ys i) (xs i)) =
          fun q => (1 - ν) * basisVec (triosQR n) q + ν * basisVec (triosQI n) q
  | 0, _, _, _ =>
      ⟨1, by norm_num, by simp, by funext q; simp [triosConcat, triosLV]⟩
  | r + 1, xs, ys, h => by
      obtain ⟨p, hp_ge, hp_le, hseg⟩ := triosLV_no_seg n hn (xs 0) (ys 0) (h 0)
      obtain ⟨ν', hν0, hν_le, htail⟩ :=
        triosLV_no_concat n hn r (fun i => xs i.succ) (fun i => ys i.succ) (fun i => h i.succ)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have h1mp_le : 1 - p ≤ ((n : ℝ) - 1) / (n : ℝ) := by
        have : 1 - 1 / (n : ℝ) = ((n : ℝ) - 1) / (n : ℝ) := by
          field_simp [ne_of_gt hn_pos]
        linarith
      have h1mp_nn : 0 ≤ 1 - p := by linarith
      refine ⟨(1 - p) * ν', mul_nonneg h1mp_nn hν0, ?_, ?_⟩
      · rw [pow_succ']
        exact mul_le_mul h1mp_le hν_le hν0 (by
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          exact div_nonneg (by linarith) (le_of_lt hn_pos))
      · dsimp only [triosConcat]
        rw [PFA.dist_append]
        change (triosLV n hn).pfa.distFrom
            ((triosLV n hn).pfa.distFrom (basisVec (triosQI n)) (triosSeg (xs 0) (ys 0) (xs 0))) _ = _
        rw [hseg, distFrom_add, distFrom_smul, distFrom_smul, triosLV_distFrom_qR]
        change (fun q => p * basisVec (triosQR n) q +
            (1 - p) * (triosLV n hn).pfa.dist (triosConcat fun i : Fin r =>
              triosSeg (xs i.succ) (ys i.succ) (xs i.succ)) q) = _
        rw [htail]
        funext q
        ring

/-- **Theorem 5.1 (Las Vegas `1PFA` Upper Bound for `TRIOS(n, r)`):**
For all `n ≥ 1` and `r ≥ 1`, `triosLV n hn` is a `(4 * n + 3)`-state pure-`ℚ` stochastic
Las Vegas `1PFA` solving `TRIOS(n, r)` with success probability `1 - ((n - 1) / n) ^ r`. -/
theorem thm51_trios_lasVegas_solves {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    (triosLV n hn).Solves (triosPromise n r hr) (1 - (((n : ℝ) - 1) / (n : ℝ)) ^ r) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hratio_nn : 0 ≤ ((n : ℝ) - 1) / (n : ℝ) := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact div_nonneg (by linarith) (le_of_lt hn_pos)
  have hratio_lt : ((n : ℝ) - 1) / (n : ℝ) < 1 := by
    rw [div_lt_one hn_pos]; linarith
  have hpow_lt : (((n : ℝ) - 1) / (n : ℝ)) ^ r < 1 :=
    pow_lt_one₀ hratio_nn hratio_lt (by omega)
  have hpow_nn : 0 ≤ (((n : ℝ) - 1) / (n : ℝ)) ^ r := pow_nonneg hratio_nn r
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · rintro w ⟨xs, ys, hxy, rfl⟩
    obtain ⟨ν, _, hν_le, hdist⟩ := triosLV_yes_concat n hn r xs ys hxy
    have hQA_ne_QI : triosQA n ≠ triosQI n := fun h => by
      have := congrArg Fin.val h; simp [triosQA, triosQI] at this
    have hQR_ne_QA : triosQR n ≠ triosQA n := fun h => by
      have := congrArg Fin.val h; simp [triosQR, triosQA] at this
    have hQR_ne_QI : triosQR n ≠ triosQI n := fun h => by
      have := congrArg Fin.val h; simp [triosQR, triosQI] at this
    constructor
    · unfold LasVegas1PFA.acceptProb PFA.acceptProb
      rw [hdist]
      simp only [triosLV, Finset.sum_singleton, basisVec, ↓reduceIte, hQA_ne_QI, mul_one,
        mul_zero, add_zero]
      linarith
    · unfold LasVegas1PFA.rejectProb
      rw [hdist]
      simp only [triosLV, Finset.sum_singleton, basisVec, hQR_ne_QA, hQR_ne_QI, ↓reduceIte,
        mul_zero, add_zero]
  · rintro w ⟨xs, ys, hxy, rfl⟩
    obtain ⟨ν, _, hν_le, hdist⟩ := triosLV_no_concat n hn r xs ys hxy
    have hQR_ne_QI : triosQR n ≠ triosQI n := fun h => by
      have := congrArg Fin.val h; simp [triosQR, triosQI] at this
    have hQA_ne_QR : triosQA n ≠ triosQR n := fun h => by
      have := congrArg Fin.val h; simp [triosQA, triosQR] at this
    have hQA_ne_QI : triosQA n ≠ triosQI n := fun h => by
      have := congrArg Fin.val h; simp [triosQA, triosQI] at this
    constructor
    · unfold LasVegas1PFA.rejectProb
      rw [hdist]
      simp only [triosLV, Finset.sum_singleton, basisVec, ↓reduceIte, hQR_ne_QI, mul_one,
        mul_zero, add_zero]
      linarith
    · unfold LasVegas1PFA.acceptProb PFA.acceptProb
      rw [hdist]
      simp only [triosLV, Finset.sum_singleton, basisVec, hQA_ne_QR, hQA_ne_QI, ↓reduceIte,
        mul_zero, add_zero]

/-- **Theorem 5.2 (Exponential `1DFA` Lower Bound for `TRIOS(n, r)`):**
For all `n ≥ 1` and `r ≥ 1`, every `1DFA` solving `TRIOS(n, r)` requires at least `2 ^ n` states. -/
theorem thm52_trios_1dfa_lower_bound {Q : Type} [Fintype Q] (D : RS59DFA Q TriosSym)
    {n r : ℕ} (_hn : 1 ≤ n) (hr : 1 ≤ r)
    (hsol : SolvesPromise D.accepts (triosPromise n r hr)) :
    2 ^ n ≤ Fintype.card Q := by
  by_contra hlt
  have hcard : Fintype.card Q < Fintype.card (Fin n → Bool) := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    omega
  have hpair : ∀ q : Q, ∃ u v : Fin n → Bool,
      (∃ j, u j = false ∧ v j = true) ∧
      D.evalFrom q (.sep :: bitWord u) = D.evalFrom q (.sep :: bitWord v) := by
    intro q
    obtain ⟨x, y, hne, hEq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun u : Fin n → Bool => D.evalFrom q (.sep :: bitWord u)) hcard
    have hdiff : ∃ j : Fin n, x j ≠ y j := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨j, hj⟩ := hdiff
    cases hxj : x j with
    | false =>
        have hyj : y j = true := by cases hy : y j <;> simp [hxj, hy] at hj ⊢
        exact ⟨x, y, ⟨j, hxj, hyj⟩, hEq⟩
    | true =>
        have hyj : y j = false := by cases hy : y j <;> simp [hxj, hy] at hj ⊢
        exact ⟨y, x, ⟨j, hyj, hxj⟩, hEq.symm⟩
  classical
  let uq : Q → (Fin n → Bool) := fun q => Classical.choose (hpair q)
  let vq : Q → (Fin n → Bool) := fun q => Classical.choose (Classical.choose_spec (hpair q))
  have hpair_spec : ∀ q : Q, (∃ j, uq q j = false ∧ vq q j = true) ∧
      D.evalFrom q (.sep :: bitWord (uq q)) = D.evalFrom q (.sep :: bitWord (vq q)) :=
    fun q => Classical.choose_spec (Classical.choose_spec (hpair q))
  -- Build the sequence of boundary states q_0, q_1, ..., q_r along w_A and w_R.
  let stateSeq : ℕ → Q := fun m =>
    Nat.rec D.start (fun _ q => D.evalFrom q (triosSeg (uq q) (uq q) (vq q))) m
  let xsA : Fin r → (Fin n → Bool) := fun i => uq (stateSeq i.val)
  let ysA : Fin r → (Fin n → Bool) := fun i => vq (stateSeq i.val)
  let wA := triosConcat fun i => triosSeg (xsA i) (xsA i) (ysA i)
  let wR := triosConcat fun i => triosSeg (ysA i) (xsA i) (ysA i)
  have hseg_eq : ∀ q : Q,
      D.evalFrom q (triosSeg (uq q) (uq q) (vq q)) =
        D.evalFrom q (triosSeg (vq q) (uq q) (vq q)) := by
    intro q
    unfold triosSeg
    have h1 : TriosSym.sep :: (bitWord (uq q) ++ bitWord (uq q) ++ bitWord (vq q)) =
        (.sep :: bitWord (uq q)) ++ (bitWord (uq q) ++ bitWord (vq q)) := by
      simp [List.cons_append, List.append_assoc]
    have h2 : TriosSym.sep :: (bitWord (vq q) ++ bitWord (uq q) ++ bitWord (vq q)) =
        (.sep :: bitWord (vq q)) ++ (bitWord (uq q) ++ bitWord (vq q)) := by
      simp [List.cons_append, List.append_assoc]
    rw [h1, h2]
    simp only [RS59DFA.evalFrom_append, (hpair_spec q).2]
  have heval_eq : ∀ (m : ℕ) (f : ℕ → Q)
      (hf : ∀ k, f (k + 1) = D.evalFrom (f k) (triosSeg (uq (f k)) (uq (f k)) (vq (f k)))),
      D.evalFrom (f 0) (triosConcat fun i : Fin m =>
          triosSeg (uq (f i.val)) (uq (f i.val)) (vq (f i.val))) = f m ∧
      D.evalFrom (f 0) (triosConcat fun i : Fin m =>
          triosSeg (vq (f i.val)) (uq (f i.val)) (vq (f i.val))) = f m := by
    intro m
    induction m with
    | zero => intro f _; simp [triosConcat]
    | succ m ih =>
        intro f hf
        have hstep := ih (fun k => f (k + 1)) (fun k => hf (k + 1))
        dsimp only [triosConcat]
        simp only [Fin.val_zero, Fin.val_succ]
        rw [RS59DFA.evalFrom_append, RS59DFA.evalFrom_append]
        have hA0 : D.evalFrom (f 0) (triosSeg (uq (f 0)) (uq (f 0)) (vq (f 0))) = f 1 := (hf 0).symm
        have hR0 : D.evalFrom (f 0) (triosSeg (vq (f 0)) (uq (f 0)) (vq (f 0))) = f 1 := by
          rw [← hseg_eq (f 0)]; exact hA0
        rw [hA0, hR0]
        exact hstep
  have hsame := heval_eq r stateSeq (fun _ => rfl)
  have heval_wA_wR : D.eval wA = D.eval wR := by
    unfold RS59DFA.eval
    exact hsame.1.trans hsame.2.symm
  have hwA_yes : wA ∈ (triosPromise n r hr).yes :=
    ⟨xsA, ysA, fun i => (hpair_spec (stateSeq i.val)).1, rfl⟩
  have hwR_no : wR ∈ (triosPromise n r hr).no := by
    refine ⟨ysA, xsA, fun i => ?_, rfl⟩
    obtain ⟨j, huf, hvt⟩ := (hpair_spec (stateSeq i.val)).1
    exact ⟨j, hvt, huf⟩
  have haccA : D.accepts wA := hsol.1 wA hwA_yes
  have haccR : D.accepts wR := by
    unfold RS59DFA.accepts at haccA ⊢
    rwa [← heval_wA_wR]
  exact hsol.2 wR hwR_no haccR

/-- **Corollary 5.3 (Tight Exponential Gap Between `1DFA` and Las Vegas `1PFA` on Promise
Problems):**
For all `n ≥ 1` and `r ≥ 1`, `TRIOS(n, r)` is solved by a `(4n + 3)`-state Las Vegas `1PFA` with
success probability `1 - ((n - 1) / n) ^ r`, yet every `1DFA` needs `≥ 2 ^ n` states — matching the
general `2 ^ m` determinization upper bound (`Corollary 3.4`). -/
theorem cor53_tight_lasVegas_1pfa_vs_1dfa_gap {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    (triosLV n hn).Solves (triosPromise n r hr) (1 - (((n : ℝ) - 1) / (n : ℝ)) ^ r) ∧
    (∀ (Q : Type) [Fintype Q] (D : RS59DFA Q TriosSym),
      SolvesPromise D.accepts (triosPromise n r hr) → 2 ^ n ≤ Fintype.card Q) ∧
    (∀ (m : ℕ) (M : LasVegas1PFA m TriosSym) (p : ℝ),
      M.Solves (triosPromise n r hr) p →
      ∃ (Q : Type) (_ : Fintype Q) (D : RS59DFA Q TriosSym),
        SolvesPromise D.accepts (triosPromise n r hr) ∧ Fintype.card Q = 2 ^ m) := by
  refine ⟨thm51_trios_lasVegas_solves hn hr,
    fun Q _ D hD => thm52_trios_1dfa_lower_bound D hn hr hD, ?_⟩
  intro m M p hM
  obtain ⟨hD, hcard⟩ := M.to_1dfa_solves hM
  exact ⟨Finset (Fin m), inferInstance, RS59NFA.subsetDFA M.supportNFA, hD, hcard⟩

/-! ## Section 3: `UP(p)` — Theorem 6.1 and Corollary 6.2 -/

/-- Explicit 2-state unary bounded-error `1PFA` `U_p` (`GY15 Section 6`) for rational
`p ∈ (0, 1)`: stays in initial accepting state `0` with probability `p` and moves to rejecting
sink `1` with probability `1 - p`. -/
def upPFA (p : ℚ) (hp0 : 0 < p) (hp1 : p < 1) : PFA 2 Unit where
  init := basisVec 0
  init_stoch := basisVec_stoch 0
  trans _ := Matrix.of fun i j =>
    if i = 0 then (if j = 0 then (p : ℝ) else 1 - (p : ℝ))
    else (if j = 0 then 0 else 1)
  trans_stoch _ := by
    have hp0' : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp0
    have hp1' : (p : ℝ) < 1 := by exact_mod_cast hp1
    constructor
    · intro i j
      fin_cases i <;> fin_cases j <;> simp <;> linarith
    · intro i
      fin_cases i <;> simp [Fin.sum_univ_two]
  accept := {0}

/-- Exact state distribution of `upPFA p` on `w`: mass `p ^ w.length` at state `0` and
`1 - p ^ w.length` at state `1`. -/
theorem upPFA_dist (p : ℚ) (hp0 : 0 < p) (hp1 : p < 1) (w : List Unit) :
    (upPFA p hp0 hp1).dist w =
      fun i => if i = 0 then (p : ℝ) ^ w.length else 1 - (p : ℝ) ^ w.length := by
  have hgen : ∀ (w : List Unit) (a : ℝ),
      (upPFA p hp0 hp1).distFrom (fun i => if i = 0 then a else 1 - a) w =
        fun i => if i = 0 then a * (p : ℝ) ^ w.length else 1 - a * (p : ℝ) ^ w.length := by
    intro w
    induction w with
    | nil => intro a; funext i; fin_cases i <;> simp
    | cons _ w ih =>
        intro a
        rw [PFA.distFrom_cons]
        have hstep : vecMatMul (fun i => if i = 0 then a else 1 - a)
            ((upPFA p hp0 hp1).trans ()) =
            fun i => if i = 0 then a * (p : ℝ) else 1 - a * (p : ℝ) := by
          funext j
          fin_cases j
          · simp [vecMatMul, upPFA]
          · simp [vecMatMul, upPFA, Fin.sum_univ_two]; ring
        rw [hstep, ih (a * (p : ℝ))]
        funext i
        simp only [List.length_cons, pow_succ']
        ring_nf
  have h0 : (upPFA p hp0 hp1).init = fun i => if i = 0 then 1 else 1 - 1 := by
    funext i; fin_cases i <;> simp [upPFA, basisVec]
  unfold PFA.dist
  rw [h0, hgen w 1]
  funext i; simp

/-- Acceptance probability of `upPFA p` on `w` equals `p ^ w.length`. -/
theorem upPFA_acceptProb (p : ℚ) (hp0 : 0 < p) (hp1 : p < 1) (w : List Unit) :
    (upPFA p hp0 hp1).acceptProb w = (p : ℝ) ^ w.length := by
  unfold PFA.acceptProb
  rw [upPFA_dist]
  simp [upPFA]

/-- Pure-`ℚ` existence of a length `j` where `p ^ j ≤ 1 / 4` for `p ∈ (0, 1) ∩ ℚ`. -/
theorem exists_pow_le_quarter (p : ℚ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ j : ℕ, p ^ j ≤ 1 / 4 := by
  let d : ℚ := 1 / p - 1
  have hd_pos : 0 < d := by
    dsimp only [d]
    have : 1 < 1 / p := by rw [lt_div_iff₀ hp0]; linarith
    linarith
  obtain ⟨j, hj⟩ := exists_nat_gt (3 / d)
  refine ⟨j, ?_⟩
  have h1pd : 1 + d = 1 / p := by dsimp only [d]; ring
  have hbern := rat_bernoulli_add (le_of_lt hd_pos) j
  rw [h1pd] at hbern
  have hjd : (3 : ℚ) < (j : ℚ) * d := by
    rwa [div_lt_iff₀ hd_pos] at hj
  have hge4 : (4 : ℚ) ≤ (1 / p) ^ j := by linarith
  have hpj_pos : 0 < p ^ j := pow_pos hp0 j
  rw [one_div, inv_pow] at hge4
  have hmul : 4 * p ^ j ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hge4 (le_of_lt hpj_pos)
    rwa [inv_mul_cancel₀ (ne_of_gt hpj_pos)] at this
  linarith

/-- Pure-`ℚ` existence of a length `j` where `p ^ j < 3 / 4` for `p ∈ (0, 1) ∩ ℚ`. -/
theorem exists_pow_lt_three_quarters (p : ℚ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ j : ℕ, p ^ j < 3 / 4 := by
  obtain ⟨j, hj⟩ := exists_pow_le_quarter p hp0 hp1
  exact ⟨j, by linarith⟩

/-- Pure-`ℚ` upper threshold `R_p = min {j ∈ ℕ : p ^ j ≤ 1 / 4}` (`⌈log_p (1/4)⌉`). -/
noncomputable def upR (p : ℚ) (hp0 : 0 < p) (hp1 : p < 1) : ℕ := by
  classical exact Nat.find (exists_pow_le_quarter p hp0 hp1)

/-- Pure-`ℚ` lower threshold `A_p = max {j ∈ ℕ : 3 / 4 ≤ p ^ j}` (`⌊log_p (3/4)⌋`). -/
noncomputable def upA (p : ℚ) (hp0 : 0 < p) (hp1 : p < 1) : ℕ := by
  classical exact Nat.find (exists_pow_lt_three_quarters p hp0 hp1) - 1

/-- `upR` is at least `1` and satisfies `p ^ upR ≤ 1 / 4`. -/
theorem upR_spec (p : ℚ) (hp0 : 0 < p) (hp1 : p < 1) :
    1 ≤ upR p hp0 hp1 ∧ p ^ upR p hp0 hp1 ≤ 1 / 4 := by
  classical
  unfold upR
  have hspec := Nat.find_spec (exists_pow_le_quarter p hp0 hp1)
  refine ⟨?_, hspec⟩
  by_contra hlt
  have h0 : Nat.find (exists_pow_le_quarter p hp0 hp1) = 0 := by omega
  rw [h0, pow_zero] at hspec
  norm_num at hspec

/-- `upA` satisfies `3 / 4 ≤ p ^ upA` and `p ^ (upA + 1) < 3 / 4`. -/
theorem upA_spec (p : ℚ) (hp0 : 0 < p) (hp1 : p < 1) :
    3 / 4 ≤ p ^ upA p hp0 hp1 ∧ p ^ (upA p hp0 hp1 + 1) < 3 / 4 := by
  classical
  unfold upA
  set j₀ := Nat.find (exists_pow_lt_three_quarters p hp0 hp1)
  have hlt : p ^ j₀ < 3 / 4 := Nat.find_spec (exists_pow_lt_three_quarters p hp0 hp1)
  have hj0_pos : 1 ≤ j₀ := by
    by_contra h
    have h0 : j₀ = 0 := by omega
    rw [h0, pow_zero] at hlt
    norm_num at hlt
  have hmin := Nat.find_min (exists_pow_lt_three_quarters p hp0 hp1) (show j₀ - 1 < j₀ by omega)
  have hsub : j₀ - 1 + 1 = j₀ := by omega
  rw [hsub]
  exact ⟨not_lt.mp hmin, hlt⟩

/-- Characterization of `3 / 4 ≤ p ^ j`: equivalent to `j ≤ upA p hp0 hp1`. -/
theorem three_quarters_le_pow_iff (p : ℚ) (hp0 : 0 < p) (hp1 : p < 1) (j : ℕ) :
    (3 / 4 : ℚ) ≤ p ^ j ↔ j ≤ upA p hp0 hp1 := by
  obtain ⟨hge, hlt⟩ := upA_spec p hp0 hp1
  constructor
  · intro hj
    by_contra hgt
    have hle : upA p hp0 hp1 + 1 ≤ j := by omega
    have hpow : p ^ j ≤ p ^ (upA p hp0 hp1 + 1) :=
      pow_le_pow_of_le_one (le_of_lt hp0) (le_of_lt hp1) hle
    linarith
  · intro hle
    have hpow : p ^ upA p hp0 hp1 ≤ p ^ j :=
      pow_le_pow_of_le_one (le_of_lt hp0) (le_of_lt hp1) hle
    linarith

/-- Characterization of `p ^ j ≤ 1 / 4`: equivalent to `upR p hp0 hp1 ≤ j`. -/
theorem pow_le_quarter_iff (p : ℚ) (hp0 : 0 < p) (hp1 : p < 1) (j : ℕ) :
    p ^ j ≤ (1 / 4 : ℚ) ↔ upR p hp0 hp1 ≤ j := by
  classical
  obtain ⟨_, hle⟩ := upR_spec p hp0 hp1
  constructor
  · intro hj
    exact Nat.find_min' (exists_pow_le_quarter p hp0 hp1) hj
  · intro hge
    have hpow : p ^ j ≤ p ^ upR p hp0 hp1 :=
      pow_le_pow_of_le_one (le_of_lt hp0) (le_of_lt hp1) hge
    linarith

/-- Strictly separated thresholds: `upA p < upR p`. -/
theorem upA_lt_upR (p : ℚ) (hp0 : 0 < p) (hp1 : p < 1) :
    upA p hp0 hp1 < upR p hp0 hp1 := by
  by_contra hge
  have h1 := (three_quarters_le_pow_iff p hp0 hp1 (upR p hp0 hp1)).mpr (by omega)
  have h2 := (upR_spec p hp0 hp1).2
  linarith

/-- Pure-`ℚ` rational probability `p_N = (4N + 3) / (4N + 4) ∈ (0, 1)` achieving `N ≤ upA p_N`. -/
def upWitnessProb (N : ℕ) : ℚ := ((4 * N + 3 : ℕ) : ℚ) / ((4 * N + 4 : ℕ) : ℚ)

/-- `upWitnessProb N` lies strictly in `(0, 1)` and satisfies `N ≤ upA (upWitnessProb N)`. -/
theorem upWitnessProb_spec (N : ℕ) :
    ∃ (hp0 : 0 < upWitnessProb N) (hp1 : upWitnessProb N < 1),
      N ≤ upA (upWitnessProb N) hp0 hp1 := by
  have hden_pos : (0 : ℚ) < ((4 * N + 4 : ℕ) : ℚ) := by positivity
  have hp0 : 0 < upWitnessProb N := by unfold upWitnessProb; positivity
  have hp1 : upWitnessProb N < 1 := by
    unfold upWitnessProb
    rw [div_lt_one hden_pos]
    push_cast; linarith
  refine ⟨hp0, hp1, ?_⟩
  rw [← three_quarters_le_pow_iff (upWitnessProb N) hp0 hp1 N]
  let d : ℚ := 1 / ((4 * N + 4 : ℕ) : ℚ)
  have hd0 : 0 ≤ d := by dsimp only [d]; positivity
  have hd1 : d ≤ 1 := by
    dsimp only [d]
    rw [div_le_one hden_pos]
    push_cast; linarith
  have h1md : 1 - d = upWitnessProb N := by
    dsimp only [d, upWitnessProb]
    field_simp [ne_of_gt hden_pos]
    push_cast; ring
  have hbern := rat_bernoulli_sub hd0 hd1 N
  rw [h1md] at hbern
  have hnd : (N : ℚ) * d ≤ 1 / 4 := by
    dsimp only [d]
    rw [mul_one_div, div_le_div_iff₀ hden_pos (by norm_num : (0 : ℚ) < 4)]
    push_cast; linarith
  linarith

/-- The unary promise problem `UP(p)` (`GY15 Section 6`) for rational `p ∈ (0, 1)`:
yes-instances satisfy `p ^ |w| ≥ 3 / 4` (`|w| ≤ A_p`) and no-instances satisfy `p ^ |w| ≤ 1 / 4`
(`|w| ≥ R_p`). -/
def upPromise (p : ℚ) (hp0 : 0 < p) (hp1 : p < 1) : PromiseProblem Unit where
  yes := { w | (3 / 4 : ℚ) ≤ p ^ w.length }
  no := { w | p ^ w.length ≤ (1 / 4 : ℚ) }
  disjoint := by
    intro w h1 h2
    simp only [Set.mem_ofPred_eq] at h1 h2
    linarith

/-- The 2-state `1PFA` `upPFA p` solves `UP(p)` with non-strict two-sided error bound `≤ 1 / 4`. -/
theorem upPFA_solves (p : ℚ) (hp0 : 0 < p) (hp1 : p < 1) :
    SolvesBoundedError (upPFA p hp0 hp1) (upPromise p hp0 hp1) (1 / 4) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · intro w hw
    rw [upPFA_acceptProb]
    have hq : (3 / 4 : ℚ) ≤ p ^ w.length := hw
    have hr : ((3 / 4 : ℚ) : ℝ) ≤ ((p ^ w.length : ℚ) : ℝ) := by exact_mod_cast hq
    push_cast at hr
    linarith
  · intro w hw
    rw [upPFA_acceptProb]
    have hq : p ^ w.length ≤ (1 / 4 : ℚ) := hw
    have hr : ((p ^ w.length : ℚ) : ℝ) ≤ ((1 / 4 : ℚ) : ℝ) := by exact_mod_cast hq
    push_cast at hr
    linarith

/-- Exact `(A_p + 1)`-state `PartialDFA` recognizing `{a^j : j ≤ A_p}` (and hence solving `UP(p)`). -/
noncomputable def upPartialDFA (p : ℚ) (hp0 : 0 < p) (hp1 : p < 1) :
    PartialDFA (Fin (upA p hp0 hp1 + 1)) Unit where
  start := ⟨0, Nat.succ_pos _⟩
  step q _ := if h : q.val + 1 < upA p hp0 hp1 + 1 then some ⟨q.val + 1, h⟩ else none
  accept _ := true

/-- State-evolution invariant of `upPartialDFA`. -/
theorem upPartialDFA_evalFrom (p : ℚ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ (w : List Unit) (q : Fin (upA p hp0 hp1 + 1)),
      (upPartialDFA p hp0 hp1).evalFrom (some q) w =
        if h : q.val + w.length < upA p hp0 hp1 + 1 then some ⟨q.val + w.length, h⟩ else none
  | [], q => by simp [q.isLt]
  | _ :: w, q => by
      rw [PartialDFA.evalFrom_cons_some]
      change (upPartialDFA p hp0 hp1).evalFrom
        (if h : q.val + 1 < upA p hp0 hp1 + 1 then some ⟨q.val + 1, h⟩ else none) w = _
      by_cases h1 : q.val + 1 < upA p hp0 hp1 + 1
      · simp only [h1, ↓reduceDIte]
        rw [upPartialDFA_evalFrom p hp0 hp1 w ⟨q.val + 1, h1⟩]
        by_cases h2 : q.val + (w.length + 1) < upA p hp0 hp1 + 1
        · have hlt : q.val + 1 + w.length < upA p hp0 hp1 + 1 := by omega
          simp only [List.length_cons, h2, hlt, ↓reduceDIte]
          congr 1; exact Fin.ext (show q.val + 1 + w.length = q.val + (w.length + 1) by omega)
        · have hnot : ¬ q.val + 1 + w.length < upA p hp0 hp1 + 1 := by omega
          simp only [List.length_cons, h2, hnot, ↓reduceDIte]
      · have h2 : ¬ q.val + (w.length + 1) < upA p hp0 hp1 + 1 := by omega
        simp only [List.length_cons, h1, h2, ↓reduceDIte, PartialDFA.evalFrom_none]

/-- `upPartialDFA` accepts `w` iff `w.length ≤ upA p`, hence solves `upPromise p` in exact state
count `upA p + 1` (and its total completion `toRS59DFA` solves `upPromise p` in `upA p + 2`
states). -/
theorem upPartialDFA_solves (p : ℚ) (hp0 : 0 < p) (hp1 : p < 1) :
    (∀ w, (upPartialDFA p hp0 hp1).accepts w ↔ w.length ≤ upA p hp0 hp1) ∧
    SolvesPromise (upPartialDFA p hp0 hp1).accepts (upPromise p hp0 hp1) ∧
    Fintype.card (Fin (upA p hp0 hp1 + 1)) = upA p hp0 hp1 + 1 ∧
    SolvesPromise (upPartialDFA p hp0 hp1).toRS59DFA.accepts (upPromise p hp0 hp1) ∧
    Fintype.card (Option (Fin (upA p hp0 hp1 + 1))) = upA p hp0 hp1 + 2 := by
  have hiff : ∀ w, (upPartialDFA p hp0 hp1).accepts w ↔ w.length ≤ upA p hp0 hp1 := by
    intro w
    unfold PartialDFA.accepts PartialDFA.eval
    rw [upPartialDFA_evalFrom]
    by_cases h : 0 + w.length < upA p hp0 hp1 + 1
    · simp only [upPartialDFA, h, ↓reduceDIte]
      constructor
      · intro _; omega
      · intro _; exact ⟨⟨0 + w.length, h⟩, rfl, trivial⟩
    · simp only [upPartialDFA, h, ↓reduceDIte]
      constructor
      · rintro ⟨_, hEq, _⟩; cases hEq
      · intro hle; omega
  have hsol : SolvesPromise (upPartialDFA p hp0 hp1).accepts (upPromise p hp0 hp1) := by
    constructor
    · intro w hw
      exact (hiff w).mpr ((three_quarters_le_pow_iff p hp0 hp1 w.length).mp hw)
    · intro w hw hacc
      have h1 := (hiff w).mp hacc
      have h2 := (pow_le_quarter_iff p hp0 hp1 w.length).mp hw
      have h3 := upA_lt_upR p hp0 hp1
      omega
  refine ⟨hiff, hsol, Fintype.card_fin _,
    solvesPromise_of_iff hsol (PartialDFA.toRS59DFA_accepts _), ?_⟩
  rw [PartialDFA.toRS59DFA_card, Fintype.card_fin]

/-- **Theorem 6.1 (Lower Bound for `2NFA` on `UP(p)`):**
For every rational `p ∈ (0, 1)`, any `2NFA` solving `UP(p)` requires at least `upA p + 1` states.
Handles both `upA p = 0` and the `r = 0` U-turn-only branch (`L = []`) via `unary_2nfa_pump`. -/
theorem thm61_up_2nfa_lower_bound {Q : Type} [Fintype Q] (M : TwoWayNFA Q Unit)
    {p : ℚ} (hp0 : 0 < p) (hp1 : p < 1)
    (hsol : SolvesPromise M.accepts (upPromise p hp0 hp1)) :
    upA p hp0 hp1 + 1 ≤ Fintype.card Q := by
  by_contra hlt
  have hcard : Fintype.card Q < upA p hp0 hp1 + 1 := by omega
  have hyes : List.replicate (upA p hp0 hp1) () ∈ (upPromise p hp0 hp1).yes := by
    simp only [upPromise, Set.mem_ofPred_eq, List.length_replicate]
    exact (upA_spec p hp0 hp1).1
  have hacc := hsol.1 _ hyes
  obtain ⟨L, hL, hpump⟩ :=
    unary_2nfa_pump M (m := upA p hp0 hp1) (bound := upA p hp0 hp1 + 1) hcard (le_refl _) hacc
  let Δ := upR p hp0 hp1 * Nat.factorial (upA p hp0 hp1)
  have hΔ_dvd : ∀ ℓ ∈ L, ℓ ∣ Δ := fun ℓ hℓ => by
    have hbd := hL ℓ hℓ
    exact dvd_mul_of_dvd_right (Nat.dvd_factorial hbd.1 (by omega)) _
  have haccΔ := hpump Δ hΔ_dvd
  have hnoΔ : List.replicate (upA p hp0 hp1 + Δ) () ∈ (upPromise p hp0 hp1).no := by
    simp only [upPromise, Set.mem_ofPred_eq, List.length_replicate]
    rw [pow_le_quarter_iff p hp0 hp1]
    have hfac : 1 ≤ Nat.factorial (upA p hp0 hp1) := Nat.factorial_pos _
    have hle : upR p hp0 hp1 ≤ Δ := Nat.le_mul_of_pos_right _ hfac
    omega
  exact hsol.2 _ hnoΔ haccΔ

/-- **Theorem 6.1 (Total `RS59DFA` Lower Bound on `UP(p)`):**
Any total `1DFA` (`RS59DFA`) solving `UP(p)` requires at least `upA p + 2` states (`upA p + 1`
distinct accepting states along `a^0, …, a^{A_p}` plus at least one rejecting state on `a^{R_p}`). -/
theorem thm61_up_total_1dfa_lower_bound {Q : Type} [Fintype Q] (D : RS59DFA Q Unit)
    {p : ℚ} (hp0 : 0 < p) (hp1 : p < 1)
    (hsol : SolvesPromise D.accepts (upPromise p hp0 hp1)) :
    upA p hp0 hp1 + 2 ≤ Fintype.card Q := by
  let A := upA p hp0 hp1
  let R := upR p hp0 hp1
  let f : Fin (A + 2) → Q := fun i =>
    if i.val < A + 1 then D.eval (List.replicate i.val ())
    else D.eval (List.replicate R ())
  have hacc_i : ∀ i : Fin (A + 2), i.val < A + 1 → D.accept (f i) = true := by
    intro i hi
    simp only [f, hi, ↓reduceIte]
    have hyes : List.replicate i.val () ∈ (upPromise p hp0 hp1).yes := by
      simp only [upPromise, Set.mem_ofPred_eq, List.length_replicate]
      exact (three_quarters_le_pow_iff p hp0 hp1 i.val).mpr (by omega)
    exact hsol.1 _ hyes
  have hrej_last : D.accept (f ⟨A + 1, by omega⟩) = false := by
    have hnot_lt : ¬ (A + 1 < A + 1) := Nat.lt_irrefl _
    simp only [f, hnot_lt, ↓reduceIte]
    have hno : List.replicate R () ∈ (upPromise p hp0 hp1).no := by
      simp only [upPromise, Set.mem_ofPred_eq, List.length_replicate]
      exact (upR_spec p hp0 hp1).2
    have hnot := hsol.2 _ hno
    unfold RS59DFA.accepts at hnot
    cases h : D.accept (D.eval (List.replicate R ())) with
    | false => rfl
    | true => exact (hnot h).elim
  have hinj : Function.Injective f := by
    intro i j hEq
    by_cases hi : i.val < A + 1 <;> by_cases hj : j.val < A + 1
    · by_contra hne
      have hne_v : i.val ≠ j.val := fun h => hne (Fin.ext h)
      have hord : ∀ a b : ℕ, a < b → b ≤ A →
          D.eval (List.replicate a ()) = D.eval (List.replicate b ()) → False := by
        intro a b hab hbA hloop
        let d := b - a
        have hstep : ∀ t : ℕ, D.eval (List.replicate (a + t * d) ()) =
            D.eval (List.replicate a ()) := by
          intro t
          induction t with
          | zero => simp
          | succ t ih =>
              have hsplit : List.replicate (a + (t + 1) * d) () =
                  List.replicate (a + t * d) () ++ List.replicate d () := by
                rw [← List.replicate_add]
                congr 1; ring
              have hba : List.replicate b () = List.replicate a () ++ List.replicate d () := by
                rw [← List.replicate_add]
                congr 1; omega
              unfold RS59DFA.eval at ih hloop ⊢
              rw [hsplit, RS59DFA.evalFrom_append, ih, ← RS59DFA.evalFrom_append, ← hba, ← hloop]
        have hacc_R : D.accepts (List.replicate (a + R * d) ()) := by
          unfold RS59DFA.accepts
          rw [hstep R]
          exact hsol.1 _ (by
            simp only [upPromise, Set.mem_ofPred_eq, List.length_replicate]
            exact (three_quarters_le_pow_iff p hp0 hp1 a).mpr (by omega))
        have hno_R : List.replicate (a + R * d) () ∈ (upPromise p hp0 hp1).no := by
          simp only [upPromise, Set.mem_ofPred_eq, List.length_replicate]
          rw [pow_le_quarter_iff p hp0 hp1]
          have hd_pos : 1 ≤ d := by omega
          have : R ≤ R * d := Nat.le_mul_of_pos_right R hd_pos
          omega
        exact hsol.2 _ hno_R hacc_R
      simp only [f, hi, hj, ↓reduceIte] at hEq
      by_cases hlt : i.val < j.val
      · exact hord i.val j.val hlt (by omega) hEq
      · exact hord j.val i.val (by omega) (by omega) hEq.symm
    · have hj_eq : j = ⟨A + 1, by omega⟩ := Fin.ext (show j.val = A + 1 by omega)
      have h1 := hacc_i i hi
      rw [hEq, hj_eq, hrej_last] at h1
      cases h1
    · have hi_eq : i = ⟨A + 1, by omega⟩ := Fin.ext (show i.val = A + 1 by omega)
      have h1 := hacc_i j hj
      rw [← hEq, hi_eq, hrej_last] at h1
      cases h1
    · exact Fin.ext (by omega)
  have hle := Fintype.card_le_of_injective f hinj
  simpa [A] using hle

/-- **Theorem 6.1 (Complete Exact State Complexity of `UP(p)`):**
Combines the 2-state bounded-error `1PFA` (`error ≤ 1/4`), exact `upA p + 1` partial-DFA / `2NFA`
tight bound, and exact `upA p + 2` total `RS59DFA` tight bound. -/
theorem thm61_up_exact_state_complexity {p : ℚ} (hp0 : 0 < p) (hp1 : p < 1) :
    SolvesBoundedError (upPFA p hp0 hp1) (upPromise p hp0 hp1) (1 / 4) ∧
    (∃ (Q : Type) (_ : Fintype Q) (D : PartialDFA Q Unit),
      SolvesPromise D.accepts (upPromise p hp0 hp1) ∧ Fintype.card Q = upA p hp0 hp1 + 1) ∧
    (∃ (Q : Type) (_ : Fintype Q) (N : TwoWayNFA Q Unit),
      SolvesPromise N.accepts (upPromise p hp0 hp1) ∧ Fintype.card Q = upA p hp0 hp1 + 1) ∧
    (∀ (Q : Type) [Fintype Q] (N : TwoWayNFA Q Unit),
      SolvesPromise N.accepts (upPromise p hp0 hp1) → upA p hp0 hp1 + 1 ≤ Fintype.card Q) ∧
    (∃ (Q : Type) (_ : Fintype Q) (D : RS59DFA Q Unit),
      SolvesPromise D.accepts (upPromise p hp0 hp1) ∧ Fintype.card Q = upA p hp0 hp1 + 2) ∧
    (∀ (Q : Type) [Fintype Q] (D : RS59DFA Q Unit),
      SolvesPromise D.accepts (upPromise p hp0 hp1) → upA p hp0 hp1 + 2 ≤ Fintype.card Q) := by
  have hup := upPartialDFA_solves p hp0 hp1
  refine ⟨upPFA_solves p hp0 hp1,
    ⟨Fin (upA p hp0 hp1 + 1), inferInstance, upPartialDFA p hp0 hp1, hup.2.1, hup.2.2.1⟩,
    ⟨Fin (upA p hp0 hp1 + 1), inferInstance, TwoWayNFA.ofPartialDFA (upPartialDFA p hp0 hp1),
      solvesPromise_of_iff hup.2.1 (TwoWayNFA.ofPartialDFA_accepts _), hup.2.2.1⟩,
    fun Q _ N hN => thm61_up_2nfa_lower_bound N hp0 hp1 hN,
    ⟨Option (Fin (upA p hp0 hp1 + 1)), inferInstance, (upPartialDFA p hp0 hp1).toRS59DFA,
      hup.2.2.2.1, hup.2.2.2.2⟩,
    fun Q _ D hD => thm61_up_total_1dfa_lower_bound D hp0 hp1 hD⟩

/-- **Corollary 6.2 (2-State Bounded-Error `1PFA` vs Unbounded `2AFA` on Unary Promise Problems):**
For every constant state bound `B : ℕ`, there exists a rational `p ∈ (0, 1)` such that `upPFA p`
solves `UP(p)` in `2` states with error `≤ 1 / 4`, yet every `TwoWayAFA` solving `UP(p)` requires
strictly more than `B` states (proved directly via `TwoWayAFA.unary_to_1dfa_solves`, with zero
external `2AFA -> 1NFA` black boxes). -/
theorem cor62_up_2state_1pfa_vs_unbounded_2afa (B : ℕ) :
    ∃ (p : ℚ) (hp0 : 0 < p) (hp1 : p < 1),
      SolvesBoundedError (upPFA p hp0 hp1) (upPromise p hp0 hp1) (1 / 4) ∧
      ∀ (Q : Type) [Fintype Q] [DecidableEq Q] (M : TwoWayAFA Q Unit),
        SolvesPromise M.accepts (upPromise p hp0 hp1) → B < Fintype.card Q := by
  let N := 2 ^ (B * 2 ^ B)
  obtain ⟨hp0, hp1, hN_le⟩ := upWitnessProb_spec N
  refine ⟨upWitnessProb N, hp0, hp1, upPFA_solves _ hp0 hp1, ?_⟩
  intro Q _ _ M hM
  obtain ⟨hdfa, hcard⟩ := TwoWayAFA.unary_to_1dfa_solves M hM
  have hlb := thm61_up_total_1dfa_lower_bound M.revRespDFA2AFA hp0 hp1 hdfa
  rw [hcard] at hlb
  by_contra hle
  have hqB : Fintype.card Q ≤ B := by omega
  have hexp_le : Fintype.card Q * 2 ^ Fintype.card Q ≤ B * 2 ^ B :=
    Nat.mul_le_mul hqB (Nat.pow_le_pow_right (by omega) hqB)
  have hpow_le : 2 ^ (Fintype.card Q * 2 ^ Fintype.card Q) ≤ N :=
    Nat.pow_le_pow_right (by omega) hexp_le
  omega

/-! ## Section 4: `ExpEQ(c)` — 10-State `1PFA` and Regular Impossibility (Theorem 6.3) -/

/-- Binary input alphabet `{a, b}` for `ExpEQ(c)`. -/
inductive EqSym where
  -- Symbol `a`.
  | a
  -- Symbol `b`.
  | b
  deriving DecidableEq

/-- Number of repeated rounds `t = 3 · (2 c^2)^(m + n) · ⌈log₂ c⌉` in `ExpEQ(c)` (pure-`ℕ`
replacement of `⌈ln c⌉` using `Nat.clog 2 c`). -/
def expEQRounds (c m n : ℕ) : ℕ :=
  3 * (2 * c ^ 2) ^ (m + n) * Nat.clog 2 c

/-- Single block `a^m b^n`. -/
def eqBlock (m n : ℕ) : List EqSym :=
  List.replicate m .a ++ List.replicate n .b

/-- `t`-fold concatenation `u^t` of a word `u`. -/
def repeatWord {α : Type} (u : List α) : ℕ → List α
  | 0 => []
  | t + 1 => u ++ repeatWord u t

/-- Canonical `ExpEQ(c)` instance word `(a^m b^n)^t` with `t = expEQRounds c m n` (no `#`
separator, `m, n ≥ 1`). -/
def expEQWord (c m n : ℕ) : List EqSym :=
  repeatWord (eqBlock m n) (expEQRounds c m n)

/-- Length of the leading contiguous prefix equal to symbol `s`. -/
def countLeading (s : EqSym) : List EqSym → ℕ
  | [] => 0
  | x :: xs => if x = s then countLeading s xs + 1 else 0

/-- Leading `.a` count of `(a^m b^n)^(t+1)` with `n ≥ 1` is exactly `m`. -/
theorem countLeading_a_eqBlock {m n t : ℕ} (hn : 1 ≤ n) :
    countLeading .a (repeatWord (eqBlock m n) (t + 1)) = m := by
  have haux : ∀ k (rest : List EqSym),
      (∀ h : rest ≠ [], rest.head h = .b) →
      countLeading .a (List.replicate k .a ++ rest) = k := by
    intro k rest hrest
    induction k with
    | zero =>
        cases rest with
        | nil => rfl
        | cons x xs =>
            have hx : x = .b := hrest (List.cons_ne_nil _ _)
            simp [countLeading, hx]
    | succ k ih =>
        simp [List.replicate_succ, countLeading, ih]
  dsimp only [repeatWord, eqBlock]
  rw [List.append_assoc]
  refine haux m _ fun _ => ?_
  cases n with
  | zero => omega
  | succ n' => simp [List.replicate_succ]

/-- After dropping `m` leading `.a`s from `(a^m b^n)^(t+2)` with `m ≥ 1`, the leading `.b` count
is exactly `n`. -/
theorem countLeading_b_drop_eqBlock {m n t : ℕ} (hm : 1 ≤ m) :
    countLeading .b ((repeatWord (eqBlock m n) (t + 2)).drop m) = n := by
  have haux : ∀ k (rest : List EqSym),
      (∀ h : rest ≠ [], rest.head h = .a) →
      countLeading .b (List.replicate k .b ++ rest) = k := by
    intro k rest hrest
    induction k with
    | zero =>
        cases rest with
        | nil => rfl
        | cons x xs =>
            have hx : x = .a := hrest (List.cons_ne_nil _ _)
            simp [countLeading, hx]
    | succ k ih =>
        simp [List.replicate_succ, countLeading, ih]
  dsimp only [repeatWord, eqBlock]
  rw [List.append_assoc, List.drop_append_of_le_length (by simp)]
  simp only [List.drop_replicate, Nat.sub_self]
  refine haux n _ fun _ => ?_
  cases m with
  | zero => omega
  | succ m' => simp [List.replicate_succ]

/-- For `c ≥ 3` and `m, n ≥ 1`, `expEQRounds c m n ≥ 2`. -/
theorem two_le_expEQRounds {c m n : ℕ} (hc : 3 ≤ c) :
    2 ≤ expEQRounds c m n := by
  unfold expEQRounds
  have hclog : 1 ≤ Nat.clog 2 c := by
    by_contra h
    have h0 : Nat.clog 2 c = 0 := by omega
    have hle := Nat.le_pow_clog (by omega : 1 < 2) c
    rw [h0, pow_zero] at hle
    omega
  have hbase : 1 ≤ (2 * c ^ 2) ^ (m + n) := Nat.one_le_pow _ _ (by nlinarith)
  have hmul1 : 3 ≤ 3 * (2 * c ^ 2) ^ (m + n) := by nlinarith
  nlinarith

/-- The binary promise problem `ExpEQ(c)` (`GY15 Section 6`, `c ≥ 3`):
- `yes`: `(a^m b^n)^t` with `m, n ≥ 1` and `m = n`;
- `no`: `(a^m b^n)^t` with `m, n ≥ 1` and `m ≠ n`. -/
def expEQPromise (c : ℕ) (hc : 3 ≤ c) : PromiseProblem EqSym where
  yes := { w | ∃ m n : ℕ, 1 ≤ m ∧ 1 ≤ n ∧ m = n ∧ w = expEQWord c m n }
  no := { w | ∃ m n : ℕ, 1 ≤ m ∧ 1 ≤ n ∧ m ≠ n ∧ w = expEQWord c m n }
  disjoint := by
    rintro w ⟨m₁, n₁, hm₁, hn₁, heq1, rfl⟩ ⟨m₂, n₂, hm₂, hn₂, hne2, hEq⟩
    have ht1 : 2 ≤ expEQRounds c m₁ n₁ := two_le_expEQRounds hc
    have ht2 : 2 ≤ expEQRounds c m₂ n₂ := two_le_expEQRounds hc
    have hm_eq : m₁ = m₂ := by
      have h1 : countLeading .a (expEQWord c m₁ n₁) = m₁ := by
        unfold expEQWord
        have : expEQRounds c m₁ n₁ = (expEQRounds c m₁ n₁ - 1) + 1 := by omega
        rw [this]; exact countLeading_a_eqBlock hn₁
      have h2 : countLeading .a (expEQWord c m₂ n₂) = m₂ := by
        unfold expEQWord
        have : expEQRounds c m₂ n₂ = (expEQRounds c m₂ n₂ - 1) + 1 := by omega
        rw [this]; exact countLeading_a_eqBlock hn₂
      rw [← h1, hEq, h2]
    subst hm_eq
    have hn_eq : n₁ = n₂ := by
      have h1 : countLeading .b ((expEQWord c m₁ n₁).drop m₁) = n₁ := by
        unfold expEQWord
        have : expEQRounds c m₁ n₁ = (expEQRounds c m₁ n₁ - 2) + 2 := by omega
        rw [this]; exact countLeading_b_drop_eqBlock hm₁
      have h2 : countLeading .b ((expEQWord c m₁ n₂).drop m₁) = n₂ := by
        unfold expEQWord
        have : expEQRounds c m₁ n₂ = (expEQRounds c m₁ n₂ - 2) + 2 := by omega
        rw [this]; exact countLeading_b_drop_eqBlock hm₂
      rw [← h1, hEq, h2]
    omega

/-- Rational parameter `q_c = 1 / (2 c^2)` of the 10-state `1PFA` `expEQPFA c`. -/
def expEQq (c : ℕ) : ℚ := 1 / (2 * (c : ℚ) ^ 2)

/-- Exact rational transition matrix on symbol `a` for the 10-state `ε`-free `1PFA` `P'_c`.
States `Fin 10`: `0=sNb (init)`, `1=s1a`, `2=s1b (acc)`, `3=s2a`, `4=s2b`, `5=s3a`, `6=s3b`,
`7=sNa`, `8=sA (acc)`, `9=sR`. -/
def expEQTransAQ (c : ℕ) (i j : Fin 10) : ℚ :=
  let q := expEQq c
  let pb := q ^ 2
  let p1 := q / 3
  let p2 := 1 / (6 * (c : ℚ))
  let p3 := pb / (6 * (c : ℚ))
  let pN := 1 - p1 - p2 - p3
  match i.val with
  | 0 => if j.val = 1 then p1 else if j.val = 3 then p2 else if j.val = 5 then p3
         else if j.val = 7 then pN else 0
  | 1 => if j.val = 1 then q else if j.val = 7 then 1 - q else 0
  | 2 => if j.val = 8 then 1 else 0
  | 3 => if j.val = 3 then 1 else 0
  | 4 => if j.val = 9 then 1 else 0
  | 5 => if j.val = 5 then pb else if j.val = 7 then 1 - pb else 0
  | 6 => if j.val = 9 then 1 else 0
  | 7 => if j.val = 7 then 1 else 0
  | 8 => if j.val = 8 then 1 else 0
  | _ => if j.val = 9 then 1 else 0

/-- Exact rational transition matrix on symbol `b` for the 10-state `ε`-free `1PFA` `P'_c`. -/
def expEQTransBQ (c : ℕ) (i j : Fin 10) : ℚ :=
  let q := expEQq c
  let pb := q ^ 2
  match i.val with
  | 0 => if j.val = 0 then 1 else 0
  | 1 => if j.val = 2 then q else if j.val = 0 then 1 - q else 0
  | 2 => if j.val = 2 then q else if j.val = 0 then 1 - q else 0
  | 3 => if j.val = 4 then pb else if j.val = 0 then 1 - pb else 0
  | 4 => if j.val = 4 then pb else if j.val = 0 then 1 - pb else 0
  | 5 => if j.val = 6 then 1 else 0
  | 6 => if j.val = 6 then 1 else 0
  | 7 => if j.val = 0 then 1 else 0
  | 8 => if j.val = 8 then 1 else 0
  | _ => if j.val = 9 then 1 else 0

/-- Positivity and upper bounds on the rational parameters of `expEQPFA c` (`c ≥ 3`). -/
theorem expEQ_param_bounds {c : ℕ} (hc : 3 ≤ c) :
    let q : ℝ := (expEQq c : ℝ)
    0 < q ∧ q < 1 / 10 ∧ 0 < 1 - q / 3 - 1 / (6 * (c : ℝ)) - q ^ 2 / (6 * (c : ℝ)) := by
  intro q
  have hc3 : (3 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hc_pos : (0 : ℝ) < (c : ℝ) := by linarith
  have h2c2_ge : (18 : ℝ) ≤ 2 * (c : ℝ) ^ 2 := by nlinarith
  have hq_eq : q = 1 / (2 * (c : ℝ) ^ 2) := by simp [q, expEQq]
  have hq_pos : 0 < q := by rw [hq_eq]; positivity
  have hq_lt : q < 1 / 10 := by
    rw [hq_eq, div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have h1 : q / 3 < 1 / 30 := by linarith
  have h2 : 1 / (6 * (c : ℝ)) ≤ 1 / 18 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have h3 : q ^ 2 / (6 * (c : ℝ)) < 1 / 1800 := by
    have hq2 : q ^ 2 < 1 / 100 := by nlinarith
    have hden : (18 : ℝ) ≤ 6 * (c : ℝ) := by linarith
    have : q ^ 2 / (6 * (c : ℝ)) ≤ q ^ 2 / 18 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
    linarith
  exact ⟨hq_pos, hq_lt, by linarith⟩

/-- Both transition matrices of `expEQPFA c` are row-stochastic for every `c ≥ 3`. -/
theorem expEQTrans_stoch (c : ℕ) (hc : 3 ≤ c) (s : EqSym) :
    IsRowStochastic (Matrix.of fun i j : Fin 10 =>
      match s with
      | .a => (expEQTransAQ c i j : ℝ)
      | .b => (expEQTransBQ c i j : ℝ)) := by
  have ⟨hq_pos, hq_lt, hpN_pos⟩ := expEQ_param_bounds hc
  have hc3 : (3 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hpb_pos : (0 : ℝ) < (expEQq c : ℝ) ^ 2 := by positivity
  have hpb_lt : (expEQq c : ℝ) ^ 2 < 1 := by nlinarith
  cases s with
  | a =>
      constructor
      · intro i j
        fin_cases i <;> fin_cases j <;>
          (dsimp only [Matrix.of_apply, expEQTransAQ]; push_cast; first | positivity | linarith)
      · intro i
        have hsum_q : (∑ j : Fin 10, expEQTransAQ c i j) = 1 := by
          fin_cases i <;>
            (simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, expEQTransAQ,
              Fin.val_zero, Fin.val_succ, Nat.zero_add]; norm_num; try ring)
        have hcast : (∑ j : Fin 10, (expEQTransAQ c i j : ℝ)) =
            ((∑ j : Fin 10, expEQTransAQ c i j : ℚ) : ℝ) :=
          (map_sum (Rat.castHom ℝ) (fun j => expEQTransAQ c i j) Finset.univ).symm
        rw [show (∑ j : Fin 10, (Matrix.of fun i j : Fin 10 => (expEQTransAQ c i j : ℝ)) i j) =
            ∑ j : Fin 10, (expEQTransAQ c i j : ℝ) from rfl, hcast, hsum_q, Rat.cast_one]
  | b =>
      constructor
      · intro i j
        fin_cases i <;> fin_cases j <;>
          (dsimp only [Matrix.of_apply, expEQTransBQ]; push_cast; first | positivity | linarith)
      · intro i
        have hsum_q : (∑ j : Fin 10, expEQTransBQ c i j) = 1 := by
          fin_cases i <;>
            (simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, expEQTransBQ,
              Fin.val_zero, Fin.val_succ, Nat.zero_add]; norm_num; try ring)
        have hcast : (∑ j : Fin 10, (expEQTransBQ c i j : ℝ)) =
            ((∑ j : Fin 10, expEQTransBQ c i j : ℚ) : ℝ) :=
          (map_sum (Rat.castHom ℝ) (fun j => expEQTransBQ c i j) Finset.univ).symm
        rw [show (∑ j : Fin 10, (Matrix.of fun i j : Fin 10 => (expEQTransBQ c i j : ℝ)) i j) =
            ∑ j : Fin 10, (expEQTransBQ c i j : ℝ) from rfl, hcast, hsum_q, Rat.cast_one]

/-- Explicit 10-state `ε`-free pure-`ℚ` stochastic `1PFA` `P'_c` solving `ExpEQ(c)` with error
`< 2 / (c + 1)` (`Theorem 6.3`, constant state count `10` independent of `c` and `ε`). -/
def expEQPFA (c : ℕ) (hc : 3 ≤ c) : PFA 10 EqSym where
  init := basisVec 0
  init_stoch := basisVec_stoch 0
  trans s := Matrix.of fun i j =>
    match s with
    | .a => (expEQTransAQ c i j : ℝ)
    | .b => (expEQTransBQ c i j : ℝ)
  trans_stoch := expEQTrans_stoch c hc
  accept := {2, 8}

/-- Helper: computes one `a`-step of `expEQPFA` from a basis vector. -/
private theorem expEQ_stepA_basis (c : ℕ) (hc : 3 ≤ c) (i : Fin 10) :
    vecMatMul (basisVec i) ((expEQPFA c hc).trans .a) = fun j => (expEQTransAQ c i j : ℝ) := by
  rw [vecMatMul_basisVec]; rfl

/-- Helper: computes one `b`-step of `expEQPFA` from a basis vector. -/
private theorem expEQ_stepB_basis (c : ℕ) (hc : 3 ≤ c) (i : Fin 10) :
    vecMatMul (basisVec i) ((expEQPFA c hc).trans .b) = fun j => (expEQTransBQ c i j : ℝ) := by
  rw [vecMatMul_basisVec]; rfl

/-- Absorbing state `8` (`s_A`) stays at `8` on every word. -/
theorem expEQPFA_distFrom_8 (c : ℕ) (hc : 3 ≤ c) (w : List EqSym) :
    (expEQPFA c hc).distFrom (basisVec 8) w = basisVec 8 := by
  induction w with
  | nil => rfl
  | cons s w ih =>
      rw [PFA.distFrom_cons]
      have hst : vecMatMul (basisVec 8) ((expEQPFA c hc).trans s) = basisVec 8 := by
        cases s
        · rw [expEQ_stepA_basis]; funext j; fin_cases j <;> simp [expEQTransAQ, basisVec]
        · rw [expEQ_stepB_basis]; funext j; fin_cases j <;> simp [expEQTransBQ, basisVec]
      rw [hst, ih]

/-- Absorbing state `9` (`s_R`) stays at `9` on every word. -/
theorem expEQPFA_distFrom_9 (c : ℕ) (hc : 3 ≤ c) (w : List EqSym) :
    (expEQPFA c hc).distFrom (basisVec 9) w = basisVec 9 := by
  induction w with
  | nil => rfl
  | cons s w ih =>
      rw [PFA.distFrom_cons]
      have hst : vecMatMul (basisVec 9) ((expEQPFA c hc).trans s) = basisVec 9 := by
        cases s
        · rw [expEQ_stepA_basis]; funext j; fin_cases j <;> simp [expEQTransAQ, basisVec]
        · rw [expEQ_stepB_basis]; funext j; fin_cases j <;> simp [expEQTransBQ, basisVec]
      rw [hst, ih]

/-- On `a^m b^n` (`m ≥ 1`), state `2` (`s1b`) locks into absorbing accepting state `8` (`s_A`). -/
theorem expEQPFA_distFrom_2_block (c : ℕ) (hc : 3 ≤ c) {m n : ℕ} (hm : 1 ≤ m) :
    (expEQPFA c hc).distFrom (basisVec 2) (eqBlock m n) = basisVec 8 := by
  cases m with
  | zero => omega
  | succ m' =>
      unfold eqBlock
      rw [List.replicate_succ, List.cons_append, PFA.distFrom_cons]
      have hst : vecMatMul (basisVec 2) ((expEQPFA c hc).trans .a) = basisVec 8 := by
        rw [expEQ_stepA_basis]; funext j; fin_cases j <;> simp [expEQTransAQ, basisVec]
      rw [hst, expEQPFA_distFrom_8]

/-- On `a^m b^n` (`m ≥ 1`), state `4` (`s2b`) locks into absorbing rejecting state `9` (`s_R`). -/
theorem expEQPFA_distFrom_4_block (c : ℕ) (hc : 3 ≤ c) {m n : ℕ} (hm : 1 ≤ m) :
    (expEQPFA c hc).distFrom (basisVec 4) (eqBlock m n) = basisVec 9 := by
  cases m with
  | zero => omega
  | succ m' =>
      unfold eqBlock
      rw [List.replicate_succ, List.cons_append, PFA.distFrom_cons]
      have hst : vecMatMul (basisVec 4) ((expEQPFA c hc).trans .a) = basisVec 9 := by
        rw [expEQ_stepA_basis]; funext j; fin_cases j <;> simp [expEQTransAQ, basisVec]
      rw [hst, expEQPFA_distFrom_9]

/-- On `a^m b^n` (`m ≥ 1`), state `6` (`s3b`) locks into absorbing rejecting state `9` (`s_R`). -/
theorem expEQPFA_distFrom_6_block (c : ℕ) (hc : 3 ≤ c) {m n : ℕ} (hm : 1 ≤ m) :
    (expEQPFA c hc).distFrom (basisVec 6) (eqBlock m n) = basisVec 9 := by
  cases m with
  | zero => omega
  | succ m' =>
      unfold eqBlock
      rw [List.replicate_succ, List.cons_append, PFA.distFrom_cons]
      have hst : vecMatMul (basisVec 6) ((expEQPFA c hc).trans .a) = basisVec 9 := by
        rw [expEQ_stepA_basis]; funext j; fin_cases j <;> simp [expEQTransAQ, basisVec]
      rw [hst, expEQPFA_distFrom_9]

/-- Evolution of `expEQPFA` from state `7` (`sNa`) on `a^k`: stays at `7`. -/
private theorem expEQ_a_pow_7 (c : ℕ) (hc : 3 ≤ c) :
    ∀ k : ℕ, (expEQPFA c hc).distFrom (basisVec 7) (List.replicate k .a) = basisVec 7
  | 0 => rfl
  | k + 1 => by
      rw [List.replicate_succ, PFA.distFrom_cons]
      have hst : vecMatMul (basisVec 7) ((expEQPFA c hc).trans .a) = basisVec 7 := by
        rw [expEQ_stepA_basis]; funext j; fin_cases j <;> simp [expEQTransAQ, basisVec]
      rw [hst, expEQ_a_pow_7 c hc k]

/-- Evolution of `expEQPFA` from state `3` (`s2a`) on `a^k`: stays at `3`. -/
private theorem expEQ_a_pow_3 (c : ℕ) (hc : 3 ≤ c) :
    ∀ k : ℕ, (expEQPFA c hc).distFrom (basisVec 3) (List.replicate k .a) = basisVec 3
  | 0 => rfl
  | k + 1 => by
      rw [List.replicate_succ, PFA.distFrom_cons]
      have hst : vecMatMul (basisVec 3) ((expEQPFA c hc).trans .a) = basisVec 3 := by
        rw [expEQ_stepA_basis]; funext j; fin_cases j <;> simp [expEQTransAQ, basisVec]
      rw [hst, expEQ_a_pow_3 c hc k]

/-- Evolution of `expEQPFA` from state `1` (`s1a`) on `a^k`: `q^k • e_1 + (1 - q^k) • e_7`. -/
private theorem expEQ_a_pow_1 (c : ℕ) (hc : 3 ≤ c) :
    ∀ k : ℕ, (expEQPFA c hc).distFrom (basisVec 1) (List.replicate k .a) =
      fun j => (expEQq c : ℝ) ^ k * basisVec 1 j + (1 - (expEQq c : ℝ) ^ k) * basisVec 7 j
  | 0 => by funext j; simp
  | k + 1 => by
      rw [List.replicate_succ, PFA.distFrom_cons]
      have hst : vecMatMul (basisVec 1) ((expEQPFA c hc).trans .a) =
          fun j => (expEQq c : ℝ) * basisVec 1 j + (1 - (expEQq c : ℝ)) * basisVec 7 j := by
        rw [expEQ_stepA_basis]; funext j; fin_cases j <;> simp [expEQTransAQ, basisVec]
      rw [hst, distFrom_add, distFrom_smul, distFrom_smul, expEQ_a_pow_1 c hc k, expEQ_a_pow_7]
      funext j; rw [pow_succ']; ring

/-- Evolution of `expEQPFA` from state `5` (`s3a`) on `a^k`: `q^{2k} • e_5 + (1 - q^{2k}) • e_7`. -/
private theorem expEQ_a_pow_5 (c : ℕ) (hc : 3 ≤ c) :
    ∀ k : ℕ, (expEQPFA c hc).distFrom (basisVec 5) (List.replicate k .a) =
      fun j => ((expEQq c : ℝ) ^ 2) ^ k * basisVec 5 j +
        (1 - ((expEQq c : ℝ) ^ 2) ^ k) * basisVec 7 j
  | 0 => by funext j; simp
  | k + 1 => by
      rw [List.replicate_succ, PFA.distFrom_cons]
      have hst : vecMatMul (basisVec 5) ((expEQPFA c hc).trans .a) =
          fun j => (expEQq c : ℝ) ^ 2 * basisVec 5 j +
            (1 - (expEQq c : ℝ) ^ 2) * basisVec 7 j := by
        rw [expEQ_stepA_basis]; funext j; fin_cases j <;> simp [expEQTransAQ, basisVec]
      rw [hst, distFrom_add, distFrom_smul, distFrom_smul, expEQ_a_pow_5 c hc k, expEQ_a_pow_7]
      funext j; rw [pow_succ']; ring

/-- Evolution of `expEQPFA` from state `0` (`sNb`) on `b^k`: stays at `0`. -/
private theorem expEQ_b_pow_0 (c : ℕ) (hc : 3 ≤ c) :
    ∀ k : ℕ, (expEQPFA c hc).distFrom (basisVec 0) (List.replicate k .b) = basisVec 0
  | 0 => rfl
  | k + 1 => by
      rw [List.replicate_succ, PFA.distFrom_cons]
      have hst : vecMatMul (basisVec 0) ((expEQPFA c hc).trans .b) = basisVec 0 := by
        rw [expEQ_stepB_basis]; funext j; fin_cases j <;> simp [expEQTransBQ, basisVec]
      rw [hst, expEQ_b_pow_0 c hc k]

/-- Evolution of `expEQPFA` from state `6` (`s3b`) on `b^k`: stays at `6`. -/
private theorem expEQ_b_pow_6 (c : ℕ) (hc : 3 ≤ c) :
    ∀ k : ℕ, (expEQPFA c hc).distFrom (basisVec 6) (List.replicate k .b) = basisVec 6
  | 0 => rfl
  | k + 1 => by
      rw [List.replicate_succ, PFA.distFrom_cons]
      have hst : vecMatMul (basisVec 6) ((expEQPFA c hc).trans .b) = basisVec 6 := by
        rw [expEQ_stepB_basis]; funext j; fin_cases j <;> simp [expEQTransBQ, basisVec]
      rw [hst, expEQ_b_pow_6 c hc k]

/-- Evolution of `expEQPFA` from state `2` (`s1b`) on `b^k`: `q^k • e_2 + (1 - q^k) • e_0`. -/
private theorem expEQ_b_pow_2 (c : ℕ) (hc : 3 ≤ c) :
    ∀ k : ℕ, (expEQPFA c hc).distFrom (basisVec 2) (List.replicate k .b) =
      fun j => (expEQq c : ℝ) ^ k * basisVec 2 j + (1 - (expEQq c : ℝ) ^ k) * basisVec 0 j
  | 0 => by funext j; simp
  | k + 1 => by
      rw [List.replicate_succ, PFA.distFrom_cons]
      have hst : vecMatMul (basisVec 2) ((expEQPFA c hc).trans .b) =
          fun j => (expEQq c : ℝ) * basisVec 2 j + (1 - (expEQq c : ℝ)) * basisVec 0 j := by
        rw [expEQ_stepB_basis]; funext j; fin_cases j <;> simp [expEQTransBQ, basisVec]
      rw [hst, distFrom_add, distFrom_smul, distFrom_smul, expEQ_b_pow_2 c hc k, expEQ_b_pow_0]
      funext j; rw [pow_succ']; ring

/-- Evolution of `expEQPFA` from state `4` (`s2b`) on `b^k`: `q^{2k} • e_4 + (1 - q^{2k}) • e_0`. -/
private theorem expEQ_b_pow_4 (c : ℕ) (hc : 3 ≤ c) :
    ∀ k : ℕ, (expEQPFA c hc).distFrom (basisVec 4) (List.replicate k .b) =
      fun j => ((expEQq c : ℝ) ^ 2) ^ k * basisVec 4 j +
        (1 - ((expEQq c : ℝ) ^ 2) ^ k) * basisVec 0 j
  | 0 => by funext j; simp
  | k + 1 => by
      rw [List.replicate_succ, PFA.distFrom_cons]
      have hst : vecMatMul (basisVec 4) ((expEQPFA c hc).trans .b) =
          fun j => (expEQq c : ℝ) ^ 2 * basisVec 4 j +
            (1 - (expEQq c : ℝ) ^ 2) * basisVec 0 j := by
        rw [expEQ_stepB_basis]; funext j; fin_cases j <;> simp [expEQTransBQ, basisVec]
      rw [hst, distFrom_add, distFrom_smul, distFrom_smul, expEQ_b_pow_4 c hc k, expEQ_b_pow_0]
      funext j; rw [pow_succ']; ring

/-- Single-round acceptance probability `A = (1/3) · q^{m+n}` for `expEQPFA c` on `a^m b^n`. -/
noncomputable def expEQ_A (c m n : ℕ) : ℝ :=
  (1 / 3 : ℝ) * (expEQq c : ℝ) ^ (m + n)

/-- Single-round rejection probability `R = (1/(6c)) · (q^{2m} + q^{2n})` for `expEQPFA c` on
`a^m b^n`. -/
noncomputable def expEQ_R (c m n : ℕ) : ℝ :=
  (1 / (6 * (c : ℝ))) * ((expEQq c : ℝ) ^ (2 * m) + (expEQq c : ℝ) ^ (2 * n))

/-- Single-round neutral ("restart") probability `N = 1 - A - R` for `expEQPFA c` on `a^m b^n`. -/
noncomputable def expEQ_N (c m n : ℕ) : ℝ :=
  1 - expEQ_A c m n - expEQ_R c m n

/-- **Exact 1-Round Distribution of `expEQPFA c` (`P'_c`) on `a^m b^n` (`m, n ≥ 1`):**
Starting in `sNb = 0`, after one block `a^m b^n`, the distribution lands strictly on
`{0 (sNb), 2 (s1b), 4 (s2b), 6 (s3b)}` with exact masses:
- `2 (s1b)`: `A = (1/3) q^{m+n}`,
- `4 (s2b)`: `(1/(6c)) q^{2n}`,
- `6 (s3b)`: `(1/(6c)) q^{2m}`,
- `0 (sNb)`: `N = 1 - A - R`. -/
theorem expEQPFA_one_round (c : ℕ) (hc : 3 ≤ c) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (expEQPFA c hc).distFrom (basisVec 0) (eqBlock m n) =
      fun j =>
        expEQ_N c m n * basisVec 0 j +
        expEQ_A c m n * basisVec 2 j +
        ((1 / (6 * (c : ℝ))) * (expEQq c : ℝ) ^ (2 * n)) * basisVec 4 j +
        ((1 / (6 * (c : ℝ))) * (expEQq c : ℝ) ^ (2 * m)) * basisVec 6 j := by
  cases m with
  | zero => omega
  | succ m' =>
      cases n with
      | zero => omega
      | succ n' =>
          unfold eqBlock
          rw [PFA.distFrom_append]
          let q : ℝ := (expEQq c : ℝ)
          let p1 : ℝ := q / 3
          let p2 : ℝ := 1 / (6 * (c : ℝ))
          let p3 : ℝ := q ^ 2 / (6 * (c : ℝ))
          let pN : ℝ := 1 - p1 - p2 - p3
          have ha_stage : (expEQPFA c hc).distFrom (basisVec 0) (List.replicate (m' + 1) .a) =
              fun j => (p1 * q ^ m') * basisVec 1 j +
                (p2 * basisVec 3 j +
                  ((p3 * (q ^ 2) ^ m') * basisVec 5 j +
                    (1 - p1 * q ^ m' - p2 - p3 * (q ^ 2) ^ m') * basisVec 7 j)) := by
            rw [List.replicate_succ, PFA.distFrom_cons]
            have hstep0 : vecMatMul (basisVec 0) ((expEQPFA c hc).trans .a) =
                fun j => p1 * basisVec 1 j + (p2 * basisVec 3 j +
                  (p3 * basisVec 5 j + pN * basisVec 7 j)) := by
              rw [expEQ_stepA_basis]
              funext j
              fin_cases j <;> simp [expEQTransAQ, basisVec, q, p1, p2, p3, pN]
            rw [hstep0, distFrom_add, distFrom_add, distFrom_add,
              distFrom_smul, distFrom_smul, distFrom_smul, distFrom_smul,
              expEQ_a_pow_1, expEQ_a_pow_3, expEQ_a_pow_5, expEQ_a_pow_7]
            funext j; dsimp only [pN]; ring
          rw [ha_stage, distFrom_add, distFrom_add, distFrom_add,
            distFrom_smul, distFrom_smul, distFrom_smul, distFrom_smul]
          -- Now evaluate each of 1, 3, 5, 7 along b^(n' + 1)
          have hb1 : (expEQPFA c hc).distFrom (basisVec 1) (List.replicate (n' + 1) .b) =
              fun j => q ^ (n' + 1) * basisVec 2 j + (1 - q ^ (n' + 1)) * basisVec 0 j := by
            rw [List.replicate_succ, PFA.distFrom_cons]
            have hs : vecMatMul (basisVec 1) ((expEQPFA c hc).trans .b) =
                fun j => q * basisVec 2 j + (1 - q) * basisVec 0 j := by
              rw [expEQ_stepB_basis]; funext j; fin_cases j <;> simp [expEQTransBQ, basisVec, q]
            rw [hs, distFrom_add, distFrom_smul, distFrom_smul, expEQ_b_pow_2, expEQ_b_pow_0]
            funext j; rw [pow_succ']; ring
          have hb3 : (expEQPFA c hc).distFrom (basisVec 3) (List.replicate (n' + 1) .b) =
              fun j => (q ^ 2) ^ (n' + 1) * basisVec 4 j +
                (1 - (q ^ 2) ^ (n' + 1)) * basisVec 0 j := by
            rw [List.replicate_succ, PFA.distFrom_cons]
            have hs : vecMatMul (basisVec 3) ((expEQPFA c hc).trans .b) =
                fun j => q ^ 2 * basisVec 4 j + (1 - q ^ 2) * basisVec 0 j := by
              rw [expEQ_stepB_basis]; funext j; fin_cases j <;> simp [expEQTransBQ, basisVec, q]
            rw [hs, distFrom_add, distFrom_smul, distFrom_smul, expEQ_b_pow_4, expEQ_b_pow_0]
            funext j; rw [pow_succ']; ring
          have hb5 : (expEQPFA c hc).distFrom (basisVec 5) (List.replicate (n' + 1) .b) =
              basisVec 6 := by
            rw [List.replicate_succ, PFA.distFrom_cons]
            have hs : vecMatMul (basisVec 5) ((expEQPFA c hc).trans .b) = basisVec 6 := by
              rw [expEQ_stepB_basis]; funext j; fin_cases j <;> simp [expEQTransBQ, basisVec]
            rw [hs, expEQ_b_pow_6]
          have hb7 : (expEQPFA c hc).distFrom (basisVec 7) (List.replicate (n' + 1) .b) =
              basisVec 0 := by
            rw [List.replicate_succ, PFA.distFrom_cons]
            have hs : vecMatMul (basisVec 7) ((expEQPFA c hc).trans .b) = basisVec 0 := by
              rw [expEQ_stepB_basis]; funext j; fin_cases j <;> simp [expEQTransBQ, basisVec]
            rw [hs, expEQ_b_pow_0]
          rw [hb1, hb3, hb5, hb7]
          funext j
          have hpowA : p1 * q ^ m' * q ^ (n' + 1) = expEQ_A c (m' + 1) (n' + 1) := by
            dsimp only [p1, expEQ_A, q]
            have hexp : m' + 1 + (n' + 1) = m' + (n' + 1) + 1 := by omega
            rw [hexp, pow_succ, pow_add]; ring
          have hpow4 : p2 * (q ^ 2) ^ (n' + 1) = (1 / (6 * (c : ℝ))) * q ^ (2 * (n' + 1)) := by
            dsimp only [p2]; rw [← pow_mul]
          have hpow6 : p3 * (q ^ 2) ^ m' = (1 / (6 * (c : ℝ))) * q ^ (2 * (m' + 1)) := by
            dsimp only [p3]
            have hexp : 2 * (m' + 1) = 2 * m' + 2 := by omega
            rw [← pow_mul, hexp, pow_add]; ring
          have hN : expEQ_N c (m' + 1) (n' + 1) =
              1 - expEQ_A c (m' + 1) (n' + 1) -
                ((1 / (6 * (c : ℝ))) * q ^ (2 * (m' + 1)) +
                 (1 / (6 * (c : ℝ))) * q ^ (2 * (n' + 1))) := by
            unfold expEQ_N expEQ_R; dsimp only [q]; ring
          rw [hN, ← hpowA, ← hpow4, ← hpow6]
          ring

/-- **Exact Multi-Round Distribution Invariant of `expEQPFA c` on `(a^m b^n)^t` (`m, n ≥ 1`):**
After `t` rounds, the state distribution is supported exclusively on `{0, 2, 4, 6, 8, 9}` with
neutral mass `N ^ t` at `0`, total accepting mass `v(2) + v(8)` satisfying
`(v(2) + v(8)) · (A + R) = A · (1 - N ^ t)`, and total rejecting mass `v(4) + v(6) + v(9)`
satisfying `(v(4) + v(6) + v(9)) · (A + R) = R · (1 - N ^ t)`. -/
theorem expEQPFA_t_rounds (c : ℕ) (hc : 3 ≤ c) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∀ t : ℕ,
      let v := (expEQPFA c hc).dist (repeatWord (eqBlock m n) t)
      v 0 = expEQ_N c m n ^ t ∧
      (v 2 + v 8) * (expEQ_A c m n + expEQ_R c m n) =
        expEQ_A c m n * (1 - expEQ_N c m n ^ t) ∧
      (v 4 + v 6 + v 9) * (expEQ_A c m n + expEQ_R c m n) =
        expEQ_R c m n * (1 - expEQ_N c m n ^ t) ∧
      v 1 = 0 ∧ v 3 = 0 ∧ v 5 = 0 ∧ v 7 = 0 := by
  intro t
  induction t with
  | zero =>
      simp [repeatWord, expEQPFA, basisVec]
  | succ t ih =>
      have hcomm : repeatWord (eqBlock m n) (t + 1) =
          repeatWord (eqBlock m n) t ++ eqBlock m n := by
        clear ih
        induction t with
        | zero => simp [repeatWord]
        | succ t ih' =>
            change eqBlock m n ++ repeatWord (eqBlock m n) (t + 1) =
              (eqBlock m n ++ repeatWord (eqBlock m n) t) ++ eqBlock m n
            rw [ih', List.append_assoc]
      dsimp only at ih
      set v := (expEQPFA c hc).dist (repeatWord (eqBlock m n) t)
      obtain ⟨hv0, hvA, hvR, hv1, hv3, hv5, hv7⟩ := ih
      have hv_decomp : v = fun j =>
          v 0 * basisVec 0 j + (v 2 * basisVec 2 j + (v 4 * basisVec 4 j +
            (v 6 * basisVec 6 j + (v 8 * basisVec 8 j + v 9 * basisVec 9 j)))) := by
        funext j
        fin_cases j <;> simp [basisVec, hv1, hv3, hv5, hv7]
      have hnext : (expEQPFA c hc).dist (repeatWord (eqBlock m n) (t + 1)) =
          fun j =>
            (v 0 * expEQ_N c m n) * basisVec 0 j +
            (v 0 * expEQ_A c m n) * basisVec 2 j +
            (v 0 * ((1 / (6 * (c : ℝ))) * (expEQq c : ℝ) ^ (2 * n))) * basisVec 4 j +
            (v 0 * ((1 / (6 * (c : ℝ))) * (expEQq c : ℝ) ^ (2 * m))) * basisVec 6 j +
            (v 2 + v 8) * basisVec 8 j +
            (v 4 + v 6 + v 9) * basisVec 9 j := by
        rw [hcomm, PFA.dist_append]
        change (expEQPFA c hc).distFrom v (eqBlock m n) = _
        conv_lhs => rw [hv_decomp]
        rw [distFrom_add, distFrom_add, distFrom_add, distFrom_add, distFrom_add,
          distFrom_smul, distFrom_smul, distFrom_smul, distFrom_smul, distFrom_smul,
          distFrom_smul, expEQPFA_one_round c hc hm hn, expEQPFA_distFrom_2_block c hc hm,
          expEQPFA_distFrom_4_block c hc hm, expEQPFA_distFrom_6_block c hc hm,
          expEQPFA_distFrom_8, expEQPFA_distFrom_9]
        funext j
        ring
      have hN_def : 1 - expEQ_N c m n = expEQ_A c m n + expEQ_R c m n := by
        unfold expEQ_N; ring
      have hR_def : (1 / (6 * (c : ℝ))) * (expEQq c : ℝ) ^ (2 * n) +
          (1 / (6 * (c : ℝ))) * (expEQq c : ℝ) ^ (2 * m) = expEQ_R c m n := by
        unfold expEQ_R; ring
      dsimp only
      rw [hnext]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [basisVec, ↓reduceIte,
          show (0 : Fin 10) ≠ 2 by decide, show (0 : Fin 10) ≠ 4 by decide,
          show (0 : Fin 10) ≠ 6 by decide, show (0 : Fin 10) ≠ 8 by decide,
          show (0 : Fin 10) ≠ 9 by decide, mul_one, mul_zero, add_zero]
        rw [hv0, pow_succ]
      · simp only [basisVec, ↓reduceIte,
          show (2 : Fin 10) ≠ 0 by decide, show (2 : Fin 10) ≠ 4 by decide,
          show (2 : Fin 10) ≠ 6 by decide, show (2 : Fin 10) ≠ 8 by decide,
          show (2 : Fin 10) ≠ 9 by decide, show (8 : Fin 10) ≠ 0 by decide,
          show (8 : Fin 10) ≠ 2 by decide, show (8 : Fin 10) ≠ 4 by decide,
          show (8 : Fin 10) ≠ 6 by decide, show (8 : Fin 10) ≠ 9 by decide,
          mul_one, mul_zero, add_zero, zero_add]
        calc (v 0 * expEQ_A c m n + (v 2 + v 8)) * (expEQ_A c m n + expEQ_R c m n)
            = expEQ_A c m n * (v 0 * (expEQ_A c m n + expEQ_R c m n)) +
                (v 2 + v 8) * (expEQ_A c m n + expEQ_R c m n) := by ring
          _ = expEQ_A c m n * (expEQ_N c m n ^ t * (1 - expEQ_N c m n)) +
                expEQ_A c m n * (1 - expEQ_N c m n ^ t) := by rw [hv0, hvA, ← hN_def]
          _ = expEQ_A c m n * (1 - expEQ_N c m n ^ (t + 1)) := by rw [pow_succ]; ring
      · simp only [basisVec, ↓reduceIte,
          show (4 : Fin 10) ≠ 0 by decide, show (4 : Fin 10) ≠ 2 by decide,
          show (4 : Fin 10) ≠ 6 by decide, show (4 : Fin 10) ≠ 8 by decide,
          show (4 : Fin 10) ≠ 9 by decide, show (6 : Fin 10) ≠ 0 by decide,
          show (6 : Fin 10) ≠ 2 by decide, show (6 : Fin 10) ≠ 4 by decide,
          show (6 : Fin 10) ≠ 8 by decide, show (6 : Fin 10) ≠ 9 by decide,
          show (9 : Fin 10) ≠ 0 by decide, show (9 : Fin 10) ≠ 2 by decide,
          show (9 : Fin 10) ≠ 4 by decide, show (9 : Fin 10) ≠ 6 by decide,
          show (9 : Fin 10) ≠ 8 by decide, mul_one, mul_zero, add_zero, zero_add]
        have hsum : v 0 * ((1 / (6 * (c : ℝ))) * (expEQq c : ℝ) ^ (2 * n)) +
            v 0 * ((1 / (6 * (c : ℝ))) * (expEQq c : ℝ) ^ (2 * m)) =
            v 0 * expEQ_R c m n := by
          rw [← mul_add, hR_def]
        rw [hsum]
        calc (v 0 * expEQ_R c m n + (v 4 + v 6 + v 9)) * (expEQ_A c m n + expEQ_R c m n)
            = expEQ_R c m n * (v 0 * (expEQ_A c m n + expEQ_R c m n)) +
                (v 4 + v 6 + v 9) * (expEQ_A c m n + expEQ_R c m n) := by ring
          _ = expEQ_R c m n * (expEQ_N c m n ^ t * (1 - expEQ_N c m n)) +
                expEQ_R c m n * (1 - expEQ_N c m n ^ t) := by rw [hv0, hvR, ← hN_def]
          _ = expEQ_R c m n * (1 - expEQ_N c m n ^ (t + 1)) := by rw [pow_succ]; ring
      · simp [basisVec]
      · simp [basisVec]
      · simp [basisVec]
      · simp [basisVec]

/-- Key single-round ratio bounds for `expEQPFA c` (`c ≥ 3`, `m, n ≥ 1`):
- `A > 0`, `R > 0`, `0 ≤ N < 1`;
- If `m = n`, then `R = A / c`;
- If `m ≠ n`, then `c * A < R`. -/
theorem expEQ_round_ratios {c m n : ℕ} (hc : 3 ≤ c) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    0 < expEQ_A c m n ∧ 0 < expEQ_R c m n ∧ 0 ≤ expEQ_N c m n ∧
    (m = n → expEQ_R c m n = expEQ_A c m n / (c : ℝ)) ∧
    (m ≠ n → (c : ℝ) * expEQ_A c m n < expEQ_R c m n) := by
  have ⟨hq_pos, hq_lt, _⟩ := expEQ_param_bounds hc
  have hc3 : (3 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hc_pos : (0 : ℝ) < (c : ℝ) := by linarith
  have hA_pos : 0 < expEQ_A c m n := by unfold expEQ_A; positivity
  have hR_pos : 0 < expEQ_R c m n := by unfold expEQ_R; positivity
  have hN_nn : 0 ≤ expEQ_N c m n := by
    have h1 := ((expEQPFA c hc).dist_stoch (eqBlock m n)).1 0
    have h2 := (expEQPFA_t_rounds c hc hm hn 1).1
    have hr1 : repeatWord (eqBlock m n) 1 = eqBlock m n := by simp [repeatWord]
    rw [hr1, pow_one] at h2
    linarith
  refine ⟨hA_pos, hR_pos, hN_nn, ?_, ?_⟩
  · intro hmn
    subst hmn
    unfold expEQ_R expEQ_A
    have hexp : m + m = 2 * m := by omega
    rw [hexp]
    field_simp [ne_of_gt hc_pos]
    ring
  · intro hne
    unfold expEQ_R expEQ_A
    have hq_inv : (expEQq c : ℝ) * (2 * (c : ℝ) ^ 2) = 1 := by
      simp only [expEQq, Rat.cast_div, Rat.cast_one, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_pow,
        Rat.cast_natCast]
      field_simp [ne_of_gt hc_pos]
    have hq_le1 : (expEQq c : ℝ) ≤ 1 := by linarith
    have hdom : (2 * (c : ℝ) ^ 2) * (expEQq c : ℝ) ^ (m + n) <
        (expEQq c : ℝ) ^ (2 * m) + (expEQq c : ℝ) ^ (2 * n) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : 2 * m ≤ m + n - 1 := by omega
        have hpow_le : (expEQq c : ℝ) ^ (m + n - 1) ≤ (expEQq c : ℝ) ^ (2 * m) :=
          pow_le_pow_of_le_one (le_of_lt hq_pos) hq_le1 hle
        have hmul_eq : (2 * (c : ℝ) ^ 2) * (expEQq c : ℝ) ^ (m + n) =
            (expEQq c : ℝ) ^ (m + n - 1) := by
          have hexp : m + n = (m + n - 1) + 1 := by omega
          rw [hexp, pow_succ]
          calc (2 * (c : ℝ) ^ 2) * ((expEQq c : ℝ) ^ (m + n - 1) * (expEQq c : ℝ))
              = (expEQq c : ℝ) ^ (m + n - 1) * ((expEQq c : ℝ) * (2 * (c : ℝ) ^ 2)) := by ring
            _ = (expEQq c : ℝ) ^ (m + n - 1) := by rw [hq_inv, mul_one]
        have hpos2 : 0 < (expEQq c : ℝ) ^ (2 * n) := pow_pos hq_pos _
        linarith
      · have hle : 2 * n ≤ m + n - 1 := by omega
        have hpow_le : (expEQq c : ℝ) ^ (m + n - 1) ≤ (expEQq c : ℝ) ^ (2 * n) :=
          pow_le_pow_of_le_one (le_of_lt hq_pos) hq_le1 hle
        have hmul_eq : (2 * (c : ℝ) ^ 2) * (expEQq c : ℝ) ^ (m + n) =
            (expEQq c : ℝ) ^ (m + n - 1) := by
          have hexp : m + n = (m + n - 1) + 1 := by omega
          rw [hexp, pow_succ]
          calc (2 * (c : ℝ) ^ 2) * ((expEQq c : ℝ) ^ (m + n - 1) * (expEQq c : ℝ))
              = (expEQq c : ℝ) ^ (m + n - 1) * ((expEQq c : ℝ) * (2 * (c : ℝ) ^ 2)) := by ring
            _ = (expEQq c : ℝ) ^ (m + n - 1) := by rw [hq_inv, mul_one]
        have hpos1 : 0 < (expEQq c : ℝ) ^ (2 * m) := pow_pos hq_pos _
        linarith
    have hmul := mul_lt_mul_of_pos_left hdom (show (0 : ℝ) < 1 / (6 * (c : ℝ)) by positivity)
    have hlhs : 1 / (6 * (c : ℝ)) * (2 * (c : ℝ) ^ 2 * (expEQq c : ℝ) ^ (m + n)) =
        (c : ℝ) * ((1 / 3 : ℝ) * (expEQq c : ℝ) ^ (m + n)) := by
      field_simp [ne_of_gt hc_pos]; ring
    linarith

/-- Neutral-mass decay bound: after `t = expEQRounds c m n` rounds, `N ^ t < 1 / c` (`c ≥ 3`),
proved purely algebraically via `one_sub_inv_pow_lt_half` and `Nat.clog 2 c`. -/
theorem expEQ_neutral_lt_inv_c {c m n : ℕ} (hc : 3 ≤ c) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    expEQ_N c m n ^ expEQRounds c m n < 1 / (c : ℝ) := by
  have ⟨hA_pos, hR_pos, hN_nn, _, _⟩ := expEQ_round_ratios hc hm hn
  let x : ℕ := 3 * (2 * c ^ 2) ^ (m + n)
  let kc : ℕ := Nat.clog 2 c
  have hx_ge2 : 2 ≤ x := by
    have : 1 ≤ (2 * c ^ 2) ^ (m + n) := Nat.one_le_pow _ _ (by nlinarith)
    dsimp only [x]; omega
  have hkc_pos : 1 ≤ kc := by
    by_contra h
    have h0 : kc = 0 := by omega
    have hle := Nat.le_pow_clog (by omega : 1 < 2) c
    rw [show Nat.clog 2 c = 0 from h0, pow_zero] at hle
    omega
  have hA_eq : expEQ_A c m n = 1 / (x : ℝ) := by
    unfold expEQ_A expEQq
    dsimp only [x]
    push_cast
    field_simp
    rw [one_div, inv_pow, inv_mul_cancel₀ (by positivity)]
  have hN_le : expEQ_N c m n ≤ 1 - 1 / (x : ℝ) := by
    unfold expEQ_N; rw [← hA_eq]; linarith
  have hpow1 : expEQ_N c m n ^ expEQRounds c m n ≤ ((1 - 1 / (x : ℝ)) ^ x) ^ kc := by
    calc expEQ_N c m n ^ expEQRounds c m n
        ≤ (1 - 1 / (x : ℝ)) ^ expEQRounds c m n := pow_le_pow_left₀ hN_nn hN_le _
      _ = ((1 - 1 / (x : ℝ)) ^ x) ^ kc := by
          unfold expEQRounds; dsimp only [x, kc]; rw [pow_mul]
  have hlt_half := one_sub_inv_pow_lt_half hx_ge2
  have hpow2 : ((1 - 1 / (x : ℝ)) ^ x) ^ kc < (1 / 2 : ℝ) ^ kc :=
    pow_lt_pow_left₀ hlt_half (by
      have : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx_ge2
      have hx_pos : (0 : ℝ) < (x : ℝ) := by linarith
      have : 1 / (x : ℝ) ≤ 1 := by rw [div_le_one hx_pos]; linarith
      exact pow_nonneg (by linarith) x) (by omega)
  have hpow3 : (1 / 2 : ℝ) ^ kc ≤ 1 / (c : ℝ) := by
    have hclog : c ≤ 2 ^ kc := Nat.le_pow_clog (by omega : 1 < 2) c
    have hclog_r : (c : ℝ) ≤ (2 : ℝ) ^ kc := by exact_mod_cast hclog
    have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (show 0 < c by omega)
    rw [one_div, inv_pow, ← one_div]
    exact one_div_le_one_div_of_le hc_pos hclog_r
  linarith

/-- **Theorem 6.3 (Strict Acceptance Bounds for the 10-State `1PFA` on `ExpEQ(c)`):**
For every `c ≥ 3`, the explicit 10-state `ε`-free pure-`ℚ` `1PFA` `expEQPFA c hc` strictly accepts
every yes-instance with probability `> 1 - 2 / (c + 1)` and accepts every no-instance with
probability `< 1 / (c + 1)`. -/
theorem thm63_expEQ_10state_pfa_strict_bounds {c : ℕ} (hc : 3 ≤ c) :
    (∀ w, w ∈ (expEQPromise c hc).yes →
      1 - 2 / ((c : ℝ) + 1) < (expEQPFA c hc).acceptProb w) ∧
    (∀ w, w ∈ (expEQPromise c hc).no →
      (expEQPFA c hc).acceptProb w < 1 / ((c : ℝ) + 1)) := by
  have hc3 : (3 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hc_pos : (0 : ℝ) < (c : ℝ) := by linarith
  have hc1_pos : (0 : ℝ) < (c : ℝ) + 1 := by linarith
  constructor
  · rintro w ⟨m, n, hm, hn, hmn, rfl⟩
    have ⟨hA_pos, hR_pos, _, hReq, _⟩ := expEQ_round_ratios hc hm hn
    have hAR_pos : 0 < expEQ_A c m n + expEQ_R c m n := by linarith
    have htr := expEQPFA_t_rounds c hc hm hn (expEQRounds c m n)
    have hNt_lt := expEQ_neutral_lt_inv_c hc hm hn
    have hacc_eq : (expEQPFA c hc).acceptProb (expEQWord c m n) =
        (expEQPFA c hc).dist (repeatWord (eqBlock m n) (expEQRounds c m n)) 2 +
        (expEQPFA c hc).dist (repeatWord (eqBlock m n) (expEQRounds c m n)) 8 := by
      unfold PFA.acceptProb expEQWord
      change ∑ i ∈ ({2, 8} : Finset (Fin 10)), _ = _
      rw [Finset.sum_pair (by decide)]
    have hA_mul : (expEQPFA c hc).acceptProb (expEQWord c m n) *
        (expEQ_A c m n + expEQ_R c m n) =
        expEQ_A c m n * (1 - expEQ_N c m n ^ expEQRounds c m n) := by
      rw [hacc_eq]; exact htr.2.1
    have hAR_eq : expEQ_A c m n + expEQ_R c m n =
        expEQ_A c m n * ((c : ℝ) + 1) / (c : ℝ) := by
      rw [hReq hmn]; field_simp [ne_of_gt hc_pos]
    have hprob : (expEQPFA c hc).acceptProb (expEQWord c m n) =
        ((c : ℝ) / ((c : ℝ) + 1)) * (1 - expEQ_N c m n ^ expEQRounds c m n) := by
      have h1 : (expEQPFA c hc).acceptProb (expEQWord c m n) *
          (expEQ_A c m n * ((c : ℝ) + 1) / (c : ℝ)) =
          expEQ_A c m n * (1 - expEQ_N c m n ^ expEQRounds c m n) := by
        rw [← hAR_eq]; exact hA_mul
      field_simp [ne_of_gt hc_pos, ne_of_gt hc1_pos] at h1 ⊢
      nlinarith
    rw [hprob]
    have hstep : ((c : ℝ) / ((c : ℝ) + 1)) * (1 - 1 / (c : ℝ)) = 1 - 2 / ((c : ℝ) + 1) := by
      field_simp [ne_of_gt hc_pos, ne_of_gt hc1_pos]; ring
    rw [← hstep]
    exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
  · rintro w ⟨m, n, hm, hn, hne, rfl⟩
    have ⟨hA_pos, hR_pos, hN_nn, _, hRgt⟩ := expEQ_round_ratios hc hm hn
    have hAR_pos : 0 < expEQ_A c m n + expEQ_R c m n := by linarith
    have htr := expEQPFA_t_rounds c hc hm hn (expEQRounds c m n)
    have hacc_eq : (expEQPFA c hc).acceptProb (expEQWord c m n) =
        (expEQPFA c hc).dist (repeatWord (eqBlock m n) (expEQRounds c m n)) 2 +
        (expEQPFA c hc).dist (repeatWord (eqBlock m n) (expEQRounds c m n)) 8 := by
      unfold PFA.acceptProb expEQWord
      change ∑ i ∈ ({2, 8} : Finset (Fin 10)), _ = _
      rw [Finset.sum_pair (by decide)]
    have hA_mul : (expEQPFA c hc).acceptProb (expEQWord c m n) *
        (expEQ_A c m n + expEQ_R c m n) =
        expEQ_A c m n * (1 - expEQ_N c m n ^ expEQRounds c m n) := by
      rw [hacc_eq]; exact htr.2.1
    have hNt_nn : 0 ≤ expEQ_N c m n ^ expEQRounds c m n := pow_nonneg hN_nn _
    have hAR_gt : ((c : ℝ) + 1) * expEQ_A c m n < expEQ_A c m n + expEQ_R c m n := by
      have := hRgt hne; linarith
    have hle1 : (expEQPFA c hc).acceptProb (expEQWord c m n) *
        (expEQ_A c m n + expEQ_R c m n) ≤ expEQ_A c m n := by
      rw [hA_mul]; nlinarith
    rw [lt_div_iff₀ hc1_pos]
    by_cases hzero : (expEQPFA c hc).acceptProb (expEQWord c m n) = 0
    · rw [hzero, zero_mul]; norm_num
    · have hpos_p : 0 < (expEQPFA c hc).acceptProb (expEQWord c m n) :=
        lt_of_le_of_ne ((expEQPFA c hc).acceptProb_nonneg _) (Ne.symm hzero)
      have hmul : (expEQPFA c hc).acceptProb (expEQWord c m n) *
          (((c : ℝ) + 1) * expEQ_A c m n) <
          (expEQPFA c hc).acceptProb (expEQWord c m n) * (expEQ_A c m n + expEQ_R c m n) :=
        mul_lt_mul_of_pos_left hAR_gt hpos_p
      nlinarith

/-- **Theorem 6.3 (10-State Bounded-Error `1PFA` Upper Bound for `ExpEQ(c)`, `c ≥ 4`):**
For every `c ≥ 4`, `2 / (c + 1) < 1 / 2`, so `expEQPFA c` solves `ExpEQ(c)` with bounded two-sided
error `2 / (c + 1)`. -/
theorem thm63_expEQ_10state_pfa_solves {c : ℕ} (hc4 : 4 ≤ c) :
    let hc : 3 ≤ c := by omega
    SolvesBoundedError (expEQPFA c hc) (expEQPromise c hc) (2 / ((c : ℝ) + 1)) := by
  intro hc
  have hc4' : (4 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc4
  have hc1_pos : (0 : ℝ) < (c : ℝ) + 1 := by linarith
  obtain ⟨hyes, hno⟩ := thm63_expEQ_10state_pfa_strict_bounds hc
  refine ⟨by positivity, ?_, fun w hw => le_of_lt (hyes w hw), fun w hw => ?_⟩
  · rw [div_lt_div_iff₀ hc1_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  · have hlt := hno w hw
    have h12 : 1 / ((c : ℝ) + 1) ≤ 2 / ((c : ℝ) + 1) :=
      div_le_div_of_nonneg_right (by norm_num) (le_of_lt hc1_pos)
    linarith

/-- Unary pumping lemma for `RS59DFA`: for any `n`-state `1DFA`, `q : Q`, `sym : α`, and `h : ℕ`,
reading `n + h · n!` copies of `sym` reaches the same state as reading `n` copies of `sym`. -/
theorem dfa_pump_replicate {Q α : Type} [Fintype Q] (D : RS59DFA Q α) (q : Q) (sym : α) (h : ℕ) :
    let n := Fintype.card Q
    D.evalFrom q (List.replicate (n + h * Nat.factorial n) sym) =
      D.evalFrom q (List.replicate n sym) := by
  intro n
  have hcard : Fintype.card Q < Fintype.card (Fin (n + 1)) := by simp [n]
  obtain ⟨i₁, i₂, hne, hEq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (n + 1) => D.evalFrom q (List.replicate i.val sym)) hcard
  have hord : ∃ a b : ℕ, a < b ∧ b ≤ n ∧
      D.evalFrom q (List.replicate a sym) = D.evalFrom q (List.replicate b sym) := by
    by_cases hlt : i₁.val < i₂.val
    · exact ⟨i₁.val, i₂.val, hlt, by omega, hEq⟩
    · have hne' : i₁.val ≠ i₂.val := fun h' => hne (Fin.ext h')
      exact ⟨i₂.val, i₁.val, by omega, by omega, hEq.symm⟩
  obtain ⟨a, b, hab, hbn, hloop⟩ := hord
  let d := b - a
  have hd_dvd : d ∣ h * Nat.factorial n :=
    dvd_mul_of_dvd_right (Nat.dvd_factorial (by omega) (by omega)) h
  obtain ⟨K, hK⟩ := hd_dvd
  have hiter : ∀ k : ℕ,
      D.evalFrom q (List.replicate (a + k * d) sym) = D.evalFrom q (List.replicate a sym) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        have h1 : List.replicate (a + (k + 1) * d) sym =
            List.replicate (a + k * d) sym ++ List.replicate d sym := by
          rw [← List.replicate_add]; congr 1; ring
        have hba : List.replicate b sym = List.replicate a sym ++ List.replicate d sym := by
          rw [← List.replicate_add]; congr 1; omega
        rw [h1, RS59DFA.evalFrom_append, ih, ← RS59DFA.evalFrom_append, ← hba, ← hloop]
  have hshift : List.replicate (n + h * Nat.factorial n) sym =
      List.replicate (a + K * d) sym ++ List.replicate (n - a) sym := by
    rw [← List.replicate_add]
    congr 1
    have hmul : K * d = h * Nat.factorial n := by rw [hK, Nat.mul_comm]
    omega
  have hbase : List.replicate n sym = List.replicate a sym ++ List.replicate (n - a) sym := by
    rw [← List.replicate_add]; congr 1; omega
  rw [hshift, RS59DFA.evalFrom_append, hiter K, ← RS59DFA.evalFrom_append, ← hbase]

/-- **Theorem 6.3 (`1DFA` Impossibility for `ExpEQ(c)`):**
For every `c ≥ 3`, NO finite `RS59DFA` solves `ExpEQ(c)`. -/
theorem thm63_expEQ_no_1dfa {Q : Type} [Fintype Q] (D : RS59DFA Q EqSym) {c : ℕ} (hc : 3 ≤ c) :
    ¬ SolvesPromise D.accepts (expEQPromise c hc) := by
  intro hsol
  let n := Fintype.card Q
  have hn_pos : 1 ≤ n := Fintype.card_pos_iff.mpr ⟨D.start⟩
  have hfac_pos : 1 ≤ Nat.factorial n := Nat.factorial_pos n
  let t := expEQRounds c (n + Nat.factorial n) (n + Nat.factorial n)
  have ht_eq : expEQRounds c n (n + 2 * Nat.factorial n) = t := by
    unfold t expEQRounds
    congr 3; omega
  have hblock_yes : ∀ q : Q,
      D.evalFrom q (eqBlock (n + Nat.factorial n) (n + Nat.factorial n)) =
        D.evalFrom q (eqBlock n n) := by
    intro q
    unfold eqBlock
    rw [RS59DFA.evalFrom_append, RS59DFA.evalFrom_append]
    have ha := dfa_pump_replicate D q .a 1
    simp only [one_mul] at ha
    rw [ha]
    have hb := dfa_pump_replicate D (D.evalFrom q (List.replicate n .a)) .b 1
    simp only [one_mul] at hb
    exact hb
  have hblock_no : ∀ q : Q,
      D.evalFrom q (eqBlock n (n + 2 * Nat.factorial n)) = D.evalFrom q (eqBlock n n) := by
    intro q
    unfold eqBlock
    rw [RS59DFA.evalFrom_append, RS59DFA.evalFrom_append]
    exact dfa_pump_replicate D (D.evalFrom q (List.replicate n .a)) .b 2
  have hrep_eq : ∀ (u v : List EqSym) (k : ℕ),
      (∀ q : Q, D.evalFrom q u = D.evalFrom q v) →
      ∀ q : Q, D.evalFrom q (repeatWord u k) = D.evalFrom q (repeatWord v k) := by
    intro u v k huv
    induction k with
    | zero => intro q; rfl
    | succ k ih =>
        intro q
        dsimp only [repeatWord]
        rw [RS59DFA.evalFrom_append, RS59DFA.evalFrom_append, huv q, ih]
  have h1 := hrep_eq _ _ t hblock_yes D.start
  have h2 := hrep_eq _ _ t hblock_no D.start
  have heval : D.eval (expEQWord c (n + Nat.factorial n) (n + Nat.factorial n)) =
      D.eval (expEQWord c n (n + 2 * Nat.factorial n)) := by
    unfold RS59DFA.eval expEQWord
    rw [ht_eq]
    exact h1.trans h2.symm
  have hyes : expEQWord c (n + Nat.factorial n) (n + Nat.factorial n) ∈ (expEQPromise c hc).yes :=
    ⟨n + Nat.factorial n, n + Nat.factorial n, by omega, by omega, rfl, rfl⟩
  have hno : expEQWord c n (n + 2 * Nat.factorial n) ∈ (expEQPromise c hc).no :=
    ⟨n, n + 2 * Nat.factorial n, hn_pos, by omega, by omega, rfl⟩
  have hacc := hsol.1 _ hyes
  have hacc_no : D.accepts (expEQWord c n (n + 2 * Nat.factorial n)) := by
    unfold RS59DFA.accepts at hacc ⊢
    rwa [← heval]
  exact hsol.2 _ hno hacc_no

/-- **Theorem 6.3 (Complete Bounded-Error `1PFA` vs Classical Automata Separation):**
For every fixed error tolerance `ε > 0`, there exists an explicit promise problem `ExpEQ(c)`
(`c ≥ 3`) solved by the constant-size **10-state** `ε`-free pure-`ℚ` `1PFA` `expEQPFA c hc` with
error `≤ ε`, yet NO `RS59DFA`, `PartialDFA`, `TwoWayNFA`, `OneWayAFA`, `TwoWayAFA`,
`LasVegas1PFA`, or `LasVegas2PFA` of ANY finite state count can solve `ExpEQ(c)`. -/
theorem thm63_constant_1pfa_separates_from_all_regular_models {ε : ℝ} (hε : 0 < ε) :
    ∃ (c : ℕ) (hc : 3 ≤ c),
      SolvesBoundedError (expEQPFA c hc) (expEQPromise c hc) (min (2 / ((c : ℝ) + 1)) ε) ∧
      2 / ((c : ℝ) + 1) ≤ ε ∧
      (∀ (Q : Type) [Fintype Q] (D : RS59DFA Q EqSym),
        ¬ SolvesPromise D.accepts (expEQPromise c hc)) ∧
      (∀ (Q : Type) [Fintype Q] (D : PartialDFA Q EqSym),
        ¬ SolvesPromise D.accepts (expEQPromise c hc)) ∧
      (∀ (Q : Type) [Fintype Q] [DecidableEq Q] (N : TwoWayNFA Q EqSym),
        ¬ SolvesPromise N.accepts (expEQPromise c hc)) ∧
      (∀ (Q : Type) [Fintype Q] [DecidableEq Q] (A : OneWayAFA Q EqSym),
        ¬ SolvesPromise A.accepts (expEQPromise c hc)) ∧
      (∀ (Q : Type) [Fintype Q] [DecidableEq Q] (A : TwoWayAFA Q EqSym),
        ¬ SolvesPromise A.accepts (expEQPromise c hc)) ∧
      (∀ (m : ℕ) (L : LasVegas1PFA m EqSym) (p : ℝ),
        ¬ L.Solves (expEQPromise c hc) p) ∧
      (∀ (m : ℕ) (L : LasVegas2PFA m EqSym) (p : ℝ),
        ¬ L.Solves (expEQPromise c hc) p) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / ε)
  let c := max 4 k
  have hc4 : 4 ≤ c := le_max_left 4 k
  have hc : 3 ≤ c := by omega
  have hle_eps : 2 / ((c : ℝ) + 1) ≤ ε := by
    have hc_gt : 2 / ε < (c : ℝ) + 1 := by
      have : (k : ℝ) ≤ (c : ℝ) := by exact_mod_cast le_max_right 4 k
      linarith
    have hc1_pos : (0 : ℝ) < (c : ℝ) + 1 := by
      have : (3 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
      linarith
    rw [div_le_iff₀ hc1_pos]
    have hmul := (div_lt_iff₀ hε).mp hc_gt
    linarith
  have hmin : min (2 / ((c : ℝ) + 1)) ε = 2 / ((c : ℝ) + 1) := min_eq_left hle_eps
  refine ⟨c, hc, hmin.symm ▸ thm63_expEQ_10state_pfa_solves hc4, hle_eps,
    fun Q _ D => thm63_expEQ_no_1dfa D hc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Q _ D hD
    exact thm63_expEQ_no_1dfa D.toRS59DFA hc
      (solvesPromise_of_iff hD (PartialDFA.toRS59DFA_accepts D))
  · intro Q _ _ N hN
    exact thm63_expEQ_no_1dfa N.crossDFA2NFA hc
      (solvesPromise_of_iff hN (TwoWayNFA.crossDFA2NFA_accepts N))
  · intro Q _ _ A hA
    exact thm63_expEQ_no_1dfa (TwoWayAFA.ofOneWayAFA A).respDFA2AFA hc
      (solvesPromise_of_iff
        (solvesPromise_of_iff hA (TwoWayAFA.ofOneWayAFA_accepts A))
        (TwoWayAFA.respDFA2AFA_accepts _))
  · intro Q _ _ A hA
    exact thm63_expEQ_no_1dfa A.respDFA2AFA hc
      (solvesPromise_of_iff hA (TwoWayAFA.respDFA2AFA_accepts A))
  · intro m L p hL
    exact thm63_expEQ_no_1dfa (RS59NFA.subsetDFA L.supportNFA) hc (L.to_1dfa_solves hL).1
  · intro m L p hL
    exact thm63_expEQ_no_1dfa L.support2NFA.crossDFA2NFA hc (L.to_1dfa_solves hL).1

end PNP.GY15ProbabilisticPromiseSepThm
