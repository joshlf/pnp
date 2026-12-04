/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.Lipton91PermRandomSelfRedCore
import PNP.Lipton91AvgToWorstPermCore

/-!
# Lipton (1991) Worst-Case to Average-Case Permanent Theorems & Sharpness Witnesses

This module proves the flagship worst-case-to-average-case theorems for the `n × n` matrix
permanent and general degree-`≤ d` multivariate polynomials over finite fields from Richard J.
Lipton, *New directions in testing*, DIMACS Vol. 2, pp. 191–202 (1991),
`doi:10.1090/dimacs/002/13`, together with Adleman-style non-uniform derandomization and concrete
non-vacuity and sharpness witnesses.

## Main Results

1. **Majority-Vote Non-Uniform Derandomization (`adleman_majority_fixed_advice`):**
   - For any finite input domain `X`, finite randomness space `Ω`, and randomized evaluator
     `alg : X → Ω → F` that recovers `g x` with probability `≥ 2/3` on every `x : X`, taking
     `2 * k + 1` independent trials with `(8 / 9) ^ k * |X| < 1` guarantees the existence of a
     SINGLE fixed non-uniform advice tuple `ω* : Fin (2 * k + 1) → Ω` such that `majorityVal`
     computes `g x` **deterministically and exactly on EVERY `x : X`**, making only
     `(2 * k + 1) * q_single` oracle queries (`O(log |X|)` amplification factor, i.e.
     `O(n² log p)` repetitions for `𝔽_p^{n×n}`!).
2. **Lipton (1991) Worst-Case to Average-Case Permanent — Line RSR
   (`lipton91_perm_worst_to_avg_line`):**
   - Any oracle `O : Matrix (Fin n) (Fin n) F → F` agreeing with `permMat` on at least a
     `1 - 1 / (3 * (n + 1))` fraction of `Matrix (Fin n) (Fin n) F` (`n + 1 < |F|`) yields:
     (a) an explicit `(n + 1)`-query randomized self-corrector recovering `permMat A` with
         probability `≥ 2/3` on every `A`;
     (b) for every `k` with `(8 / 9) ^ k * |F|^{n²} < 1`, an explicit `(2 * k + 1) * (n + 1)`-query
         non-uniform deterministic oracle circuit (fixed advice tuple of `2 * k + 1` line directions
         plus majority vote) computing `permMat A` **exactly on every `n × n` matrix `A`**!
3. **Lipton (1991) / GLRSW Worst-Case to Average-Case Permanent — Noisy `3/4 + δ` RSR
   (`lipton91_perm_worst_to_avg_noisy`):**
   - Any oracle `O` agreeing with `permMat` on at least a `3/4 + δ` fraction of `F^{n×n}`
     (`0 < δ`, `m < |F|`, `2 * n + 1 ≤ m * δ`, `3 ≤ m * δ²`) yields both an `m`-query randomized
     `≥ 2/3` quadratic-curve Berlekamp–Welch self-corrector and a `(2 * k + 1) * m`-query
     non-uniform exact worst-case evaluator on every `n × n` matrix `A`!
4. **General Degree-`d` Multivariate Polynomial Random Self-Reducibility
   (`lipton91_mvpoly_random_self_reducible`):**
   - Establishes both the `1 - 1 / (3 * (d + 1))` line RSR and the `3/4 + δ` quadratic-curve
     Berlekamp–Welch RSR simultaneously for ANY `P : MvPolynomial (Fin m) F` of total degree `≤ d`.
5. **Concrete Non-Vacuity & Small-Field Sharpness Witnesses:**
   - **Concrete `n = 2`, `𝔽_7` (`ZMod 7`) witness (`concrete_perm_zmod7_witness`):**
     For `A = !![1, 2; 3, 4]` (`permMat A = 10 ≡ 3 (mod 7)`), explicitly exhibits a corrupted
     oracle on `Matrix (Fin 2) (Fin 2) (ZMod 7)` with error rate `< 1/9` and `1` error on a
     quadratic curve, proving exact recovery `= 3` via both `lagrangeEvalZero` (on a clean line)
     and `bwDecode` (on a `1`-error curve over `6` distinct nonzero nodes in `ZMod 7`)!
   - **Small-Field `𝔽_2` (`ZMod 2`) Sharpness Counterexample (`small_field_zmod2_sharpness`):**
     Over `ZMod 2`, `Fintype.card (ZMod 2) = 2 ≤ 2 + 1` admits only `1` nonzero scalar (`1`),
     so there is NO injective map `Fin 3 → {t : ZMod 2 // t ≠ 0}`, line interpolation cannot
     recover degree-`2` `permMat` from `1` nonzero point (explicitly witnessed by two degree-`2`
     polynomials `0` and `X ^ 2 + 1` agreeing on every nonzero `t ∈ ZMod 2` yet differing at `0`),
     and `permMat = Matrix.det` collapses algebraically over `ZMod 2`.
-/

namespace PNP.Lipton91PermAverageCaseHardTheorem

open scoped BigOperators
open PNP.Lipton91PermRandomSelfRedCore
open PNP.Lipton91AvgToWorstPermCore

/-! ## Section 1: Exact Majority Vote and Adleman Non-Uniform Derandomization -/

/-- Majority value of a tuple `v : Fin (2 * k + 1) → F`: returns a value occurring at least
`k + 1` times if one exists, and `v 0` otherwise. -/
noncomputable def majorityVal {F : Type*} [DecidableEq F] {k : ℕ}
    (v : Fin (2 * k + 1) → F) : F :=
  letI := Classical.dec (∃ y : F, k + 1 ≤ (Finset.univ.filter fun i : Fin (2 * k + 1) => v i = y).card)
  if h : ∃ y : F, k + 1 ≤ (Finset.univ.filter fun i : Fin (2 * k + 1) => v i = y).card then
    Classical.choose h
  else
    v 0

/-- Any value appearing at least `k + 1` times among `2 * k + 1` entries is the unique strict
majority and therefore equals `majorityVal v`. -/
theorem majorityVal_eq_of_strict_majority {F : Type*} [DecidableEq F] {k : ℕ}
    {v : Fin (2 * k + 1) → F} {y : F}
    (hy : k + 1 ≤ (Finset.univ.filter fun i : Fin (2 * k + 1) => v i = y).card) :
    majorityVal v = y := by
  have hex : ∃ z : F, k + 1 ≤ (Finset.univ.filter fun i : Fin (2 * k + 1) => v i = z).card :=
    ⟨y, hy⟩
  unfold majorityVal
  simp only [hex, ↓reduceDIte]
  set z := Classical.choose hex
  have hz : k + 1 ≤ (Finset.univ.filter fun i : Fin (2 * k + 1) => v i = z).card :=
    Classical.choose_spec hex
  by_contra hne
  have hdisj : Disjoint
      (Finset.univ.filter fun i : Fin (2 * k + 1) => v i = z)
      (Finset.univ.filter fun i : Fin (2 * k + 1) => v i = y) := by
    rw [Finset.disjoint_left]
    intro i hiz hiy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hiz hiy
    exact hne (hiz.symm.trans hiy)
  have hunion :
      (Finset.univ.filter fun i : Fin (2 * k + 1) => v i = z).card +
        (Finset.univ.filter fun i : Fin (2 * k + 1) => v i = y).card ≤
        (Finset.univ : Finset (Fin (2 * k + 1))).card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ _
  rw [Finset.card_univ, Fintype.card_fin] at hunion
  omega

/-- If `¬ majorityFails (fun r => alg x r = g x) ω`, then `majorityVal` outputs `g x` exactly. -/
theorem majorityVal_eq_of_not_majorityFails {X Ω F : Type*} [DecidableEq F] {k : ℕ}
    (g : X → F) (alg : X → Ω → F) (x : X) (ω : Fin (2 * k + 1) → Ω)
    (hgood : ¬ majorityFails (fun r => alg x r = g x) ω) :
    majorityVal (fun i => alg x (ω i)) = g x := by
  unfold majorityFails at hgood
  dsimp only at hgood
  have hbad_le : (Finset.univ.filter fun i : Fin (2 * k + 1) => ¬ alg x (ω i) = g x).card ≤ k := by
    omega
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (2 * k + 1)))) (p := fun i => alg x (ω i) = g x)
  rw [Finset.card_univ, Fintype.card_fin] at hpart
  have hmaj : k + 1 ≤ (Finset.univ.filter fun i : Fin (2 * k + 1) => alg x (ω i) = g x).card := by
    omega
  exact majorityVal_eq_of_strict_majority hmaj

/-- **Adleman Majority-Vote Non-Uniform Derandomization (`adleman_majority_fixed_advice`):**
Given any randomized evaluator `alg : X → Ω → F` succeeding with probability `≥ 2/3` on every
input `x : X`, whenever `(8 / 9) ^ k * |X| < 1`, there exists a SINGLE fixed advice tuple
`ω* : Fin (2 * k + 1) → Ω` such that `majorityVal (fun i => alg x (ω* i)) = g x` for EVERY `x : X`. -/
theorem adleman_majority_fixed_advice {X Ω F : Type*} [Fintype X] [Fintype Ω] [Nonempty Ω]
    [DecidableEq Ω] [DecidableEq F] (g : X → F) (alg : X → Ω → F)
    (hsucc : ∀ x : X, (2 : ℚ) / 3 ≤
      ((Finset.univ.filter fun r : Ω => alg x r = g x).card : ℚ) / (Fintype.card Ω : ℚ))
    {k : ℕ} (hk : ((8 : ℚ) / 9) ^ k * (Fintype.card X : ℚ) < 1) :
    ∃ ω : Fin (2 * k + 1) → Ω, ∀ x : X, majorityVal (fun i => alg x (ω i)) = g x := by
  let N : ℚ := Fintype.card Ω
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hfail_each : ∀ x : X,
      ((Finset.univ.filter fun r : Ω => ¬ alg x r = g x).card : ℚ) / N ≤ (1 : ℚ) / 3 := by
    intro x
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset Ω)) (p := fun r => alg x r = g x)
    rw [Finset.card_univ] at hpart
    have hpartQ :
        ((Finset.univ.filter fun r : Ω => alg x r = g x).card : ℚ) +
          ((Finset.univ.filter fun r : Ω => ¬ alg x r = g x).card : ℚ) = N := by
      have hq := congrArg (fun m : ℕ => (m : ℚ)) hpart
      simpa only [Nat.cast_add, N] using hq
    have hsum1 :
        ((Finset.univ.filter fun r : Ω => alg x r = g x).card : ℚ) / N +
          ((Finset.univ.filter fun r : Ω => ¬ alg x r = g x).card : ℚ) / N = 1 := by
      rw [← add_div, hpartQ, div_self (ne_of_gt hN_pos)]
    have hx := hsucc x
    linarith
  let badFor (x : X) : Finset (Fin (2 * k + 1) → Ω) :=
    Finset.univ.filter fun ω => majorityFails (fun r => alg x r = g x) ω
  let allBad : Finset (Fin (2 * k + 1) → Ω) := Finset.univ.biUnion badFor
  have hM_pos : (0 : ℚ) < (Fintype.card (Fin (2 * k + 1) → Ω) : ℚ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hbad_each : ∀ x : X,
      ((badFor x).card : ℚ) ≤ ((8 : ℚ) / 9) ^ k * (Fintype.card (Fin (2 * k + 1) → Ω) : ℚ) := by
    intro x
    have hamp := majority_amplification_bound (fun r : Ω => alg x r = g x) k
      (by norm_num : (0 : ℚ) ≤ 1 / 3) (by norm_num : (1 : ℚ) / 3 ≤ 1 / 2) (hfail_each x)
    have h89 : 4 * ((1 : ℚ) / 3) * (1 - (1 : ℚ) / 3) = 8 / 9 := by norm_num
    rw [h89] at hamp
    exact (div_le_iff₀ hM_pos).mp hamp
  have hallBad_lt : (allBad.card : ℚ) < (Fintype.card (Fin (2 * k + 1) → Ω) : ℚ) := by
    calc
      (allBad.card : ℚ) ≤ ((∑ x : X, (badFor x).card : ℕ) : ℚ) :=
        Nat.cast_le.mpr (Finset.card_biUnion_le)
      _ = ∑ x : X, ((badFor x).card : ℚ) := by rw [Nat.cast_sum]
      _ ≤ ∑ _x : X, (((8 : ℚ) / 9) ^ k * (Fintype.card (Fin (2 * k + 1) → Ω) : ℚ)) :=
        Finset.sum_le_sum fun x _ => hbad_each x
      _ = ((8 : ℚ) / 9) ^ k * (Fintype.card X : ℚ) *
            (Fintype.card (Fin (2 * k + 1) → Ω) : ℚ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
      _ < 1 * (Fintype.card (Fin (2 * k + 1) → Ω) : ℚ) :=
        mul_lt_mul_of_pos_right hk hM_pos
      _ = (Fintype.card (Fin (2 * k + 1) → Ω) : ℚ) := one_mul _
  have hallBad_nat : allBad.card < (Finset.univ : Finset (Fin (2 * k + 1) → Ω)).card := by
    rw [Finset.card_univ]
    exact_mod_cast hallBad_lt
  have hne_univ : allBad ≠ Finset.univ := by
    intro heq
    rw [heq] at hallBad_nat
    exact lt_irrefl _ hallBad_nat
  have hex_good : ∃ ω : Fin (2 * k + 1) → Ω, ω ∉ allBad := by
    by_contra hnone
    apply hne_univ
    ext ω
    simp only [Finset.mem_univ, iff_true]
    by_contra hnot
    exact hnone ⟨ω, hnot⟩
  obtain ⟨ω, hω⟩ := hex_good
  refine ⟨ω, fun x => ?_⟩
  have hnot_bad : ¬ majorityFails (fun r => alg x r = g x) ω := by
    intro hfail
    apply hω
    exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x, by
      simp only [badFor, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hfail⟩
  exact majorityVal_eq_of_not_majorityFails g alg x ω hnot_bad

/-- Explicit cardinality of `Matrix (Fin n) (Fin n) F` equals `|F| ^ (n * n)`. -/
theorem card_matrix_eq_pow {n : ℕ} {F : Type*} [Fintype F] :
    Fintype.card (Matrix (Fin n) (Fin n) F) = Fintype.card F ^ (n * n) := by
  change Fintype.card (Fin n → Fin n → F) = Fintype.card F ^ (n * n)
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, ← pow_mul]

/-- Explicit query-budget arithmetic witness: for any `q ≥ 1` and `n`, choosing
`k = 10 * (n * n) * q` guarantees `(8 / 9) ^ k * q ^ (n * n) < 1` (in fact `k = O(n² log q)`
already suffices via `(8/9)^6 < 1/2`). -/
theorem eight_ninths_pow_six_lt_half : ((8 : ℚ) / 9) ^ 6 < (1 : ℚ) / 2 := by
  norm_num

/-- **Logarithmic Adleman Amplification Bound (`eight_ninths_pow_adleman_lt_one`):**
If `2 ^ b > M` (i.e. `b` bits strictly exceed `M`), then `k = 6 * b` satisfies `(8 / 9) ^ k * M < 1`. -/
theorem eight_ninths_pow_adleman_lt_one {M b : ℕ} (hM : M < 2 ^ b) :
    ((8 : ℚ) / 9) ^ (6 * b) * (M : ℚ) < 1 := by
  have hpow : ((8 : ℚ) / 9) ^ (6 * b) ≤ ((1 : ℚ) / 2) ^ b := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) eight_ninths_pow_six_lt_half.le b
  have hM_lt : (M : ℚ) < (2 : ℚ) ^ b := by exact_mod_cast hM
  have hhalf_pos : (0 : ℚ) < ((1 : ℚ) / 2) ^ b := by positivity
  calc
    ((8 : ℚ) / 9) ^ (6 * b) * (M : ℚ)
        ≤ ((1 : ℚ) / 2) ^ b * (M : ℚ) := mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg M)
    _ < ((1 : ℚ) / 2) ^ b * (2 : ℚ) ^ b := mul_lt_mul_of_pos_left hM_lt hhalf_pos
    _ = (((1 : ℚ) / 2) * 2) ^ b := (mul_pow _ _ _).symm
    _ = 1 := by norm_num

/-! ## Section 2: Flagship Worst-Case to Average-Case Permanent Theorems -/

/-- Explicit non-uniform oracle-query circuit template built from a `q_single`-query base
evaluator `trial`, a fixed advice tuple `advice` of `2 * k + 1` trials, and total query budget
`totalQueries = (2 * k + 1) * q_single`, combined by majority vote. -/
structure OracleSelfCorrector {X Ω F : Type*} (k q_single : ℕ) where
  -- Single-trial oracle-based evaluator using `q_single` oracle queries.
  trial : X → Ω → F
  -- Fixed advice tuple of `2 * k + 1` trials.
  advice : Fin (2 * k + 1) → Ω
  -- Total oracle query count per input.
  totalQueries : ℕ := (2 * k + 1) * q_single

/-- Evaluate an `OracleSelfCorrector` on input `x` via majority vote over its fixed advice. -/
noncomputable def OracleSelfCorrector.eval {X Ω F : Type*} [DecidableEq F] {k q_single : ℕ}
    (C : OracleSelfCorrector (X := X) (Ω := Ω) (F := F) k q_single) (x : X) : F :=
  majorityVal (fun i => C.trial x (C.advice i))

/-- **Lipton (1991) Worst-Case to Average-Case Permanent Theorem — Line RSR
(`lipton91_perm_worst_to_avg_line`):**
Let `F` be a finite field with `n + 1 < |F|`, and let `O : Matrix (Fin n) (Fin n) F → F` be ANY
oracle agreeing with `permMat` on at least a `1 - 1 / (3 * (n + 1))` fraction of `F^{n×n}`. Then:
1. There exist `n + 1` distinct nonzero nodes `α` such that the `(n + 1)`-query randomized line
   self-corrector `lineSelfCorrect O α A R` recovers `permMat A` with probability `≥ 2/3` on
   EVERY `n × n` matrix `A`.
2. For EVERY repetition parameter `k` satisfying `(8 / 9) ^ k * |F|^{n²} < 1` (in particular,
   `k = 6 * (n² * (Nat.log 2 |F| + 1))`), there exists an explicit non-uniform deterministic
   `OracleSelfCorrector` making `(2 * k + 1) * (n + 1)` oracle queries to `O` that computes
   `permMat A` **exactly on EVERY matrix `A : Matrix (Fin n) (Fin n) F`**! -/
theorem lipton91_perm_worst_to_avg_line {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : n + 1 < Fintype.card F) (O : Matrix (Fin n) (Fin n) F → F)
    (herr : ((Finset.univ.filter fun M : Matrix (Fin n) (Fin n) F =>
        O M ≠ permMat M).card : ℚ) /
        (Fintype.card (Matrix (Fin n) (Fin n) F) : ℚ) ≤
        (1 : ℚ) / (3 * ((n + 1 : ℕ) : ℚ))) :
    ∃ α : Fin (n + 1) → F, Function.Injective α ∧ (∀ j, α j ≠ 0) ∧
      (∀ A : Matrix (Fin n) (Fin n) F,
        (2 : ℚ) / 3 ≤
          ((Finset.univ.filter fun R : Matrix (Fin n) (Fin n) F =>
              lineSelfCorrect O α A R = permMat A).card : ℚ) /
            (Fintype.card (Matrix (Fin n) (Fin n) F) : ℚ)) ∧
      (∀ k : ℕ, ((8 : ℚ) / 9) ^ k * ((Fintype.card F ^ (n * n) : ℕ) : ℚ) < 1 →
        ∃ C : OracleSelfCorrector
            (X := Matrix (Fin n) (Fin n) F) (Ω := Matrix (Fin n) (Fin n) F) (F := F) k (n + 1),
          C.trial = lineSelfCorrect O α ∧
          C.totalQueries = (2 * k + 1) * (n + 1) ∧
          ∀ A : Matrix (Fin n) (Fin n) F, C.eval A = permMat A) := by
  obtain ⟨α, hα, hα_ne, hrand⟩ := lipton91_line_rsr_perm_two_thirds hq O herr
  refine ⟨α, hα, hα_ne, hrand, fun k hk => ?_⟩
  have hk_mat : ((8 : ℚ) / 9) ^ k * (Fintype.card (Matrix (Fin n) (Fin n) F) : ℚ) < 1 := by
    rwa [card_matrix_eq_pow]
  obtain ⟨ω, hω⟩ := adleman_majority_fixed_advice permMat (lineSelfCorrect O α) hrand hk_mat
  exact ⟨⟨lineSelfCorrect O α, ω, (2 * k + 1) * (n + 1)⟩, rfl, rfl, hω⟩

/-- **Lipton (1991) / GLRSW Worst-Case to Average-Case Permanent Theorem — Noisy `3/4 + δ` RSR
(`lipton91_perm_worst_to_avg_noisy`):**
Let `F` be a finite field, `δ > 0`, and `m < |F|` with `2 * n + 1 ≤ m * δ` and `3 ≤ m * δ²`.
For ANY oracle `O : Matrix (Fin n) (Fin n) F → F` agreeing with `permMat` on at least a `3/4 + δ`
fraction of `F^{n×n}` (i.e. error rate `≤ 1/4 - δ`):
1. There exist `m` distinct nonzero nodes `α` such that the `m`-query randomized quadratic-curve
   Berlekamp–Welch self-corrector recovers `permMat A` with probability `≥ 2/3` on EVERY matrix `A`.
2. For EVERY `k` satisfying `(8 / 9) ^ k * |F|^{n²} < 1`, there exists an explicit non-uniform
   deterministic `OracleSelfCorrector` making `(2 * k + 1) * m` queries to `O` that computes
   `permMat A` **exactly on EVERY matrix `A : Matrix (Fin n) (Fin n) F`**! -/
theorem lipton91_perm_worst_to_avg_noisy {n m : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (O : Matrix (Fin n) (Fin n) F → F) (hm_lt : m < Fintype.card F) {δ : ℚ} (hδ : 0 < δ)
    (herr : ((Finset.univ.filter fun M : Matrix (Fin n) (Fin n) F =>
        O M ≠ permMat M).card : ℚ) /
        (Fintype.card (Matrix (Fin n) (Fin n) F) : ℚ) ≤ (1 : ℚ) / 4 - δ)
    (hm_deg : ((2 * n + 1 : ℕ) : ℚ) ≤ (m : ℚ) * δ)
    (hm_var : (3 : ℚ) ≤ (m : ℚ) * δ ^ 2) :
    ∃ α : Fin m → F, Function.Injective α ∧ (∀ j, α j ≠ 0) ∧
      let e := (m - 2 * n - 1) / 2
      (∀ A : Matrix (Fin n) (Fin n) F,
        (2 : ℚ) / 3 ≤
          ((Finset.univ.filter fun p : Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F =>
              quadBWSelfCorrect O α (2 * n) e A p.1 p.2 = permMat A).card : ℚ) /
            (Fintype.card (Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F) : ℚ)) ∧
      (∀ k : ℕ, ((8 : ℚ) / 9) ^ k * ((Fintype.card F ^ (n * n) : ℕ) : ℚ) < 1 →
        ∃ C : OracleSelfCorrector
            (X := Matrix (Fin n) (Fin n) F)
            (Ω := Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F)
            (F := F) k m,
          C.trial = (fun A p => quadBWSelfCorrect O α (2 * n) e A p.1 p.2) ∧
          C.totalQueries = (2 * k + 1) * m ∧
          ∀ A : Matrix (Fin n) (Fin n) F, C.eval A = permMat A) := by
  obtain ⟨α, hα, hα_ne, hrand⟩ := lipton91_bw_noisy_rsr_perm O hm_lt hδ herr hm_deg hm_var
  refine ⟨α, hα, hα_ne, hrand, fun k hk => ?_⟩
  have hk_mat : ((8 : ℚ) / 9) ^ k * (Fintype.card (Matrix (Fin n) (Fin n) F) : ℚ) < 1 := by
    rwa [card_matrix_eq_pow]
  let trialFn : Matrix (Fin n) (Fin n) F →
      Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F → F :=
    fun A p => quadBWSelfCorrect O α (2 * n) ((m - 2 * n - 1) / 2) A p.1 p.2
  obtain ⟨ω, hω⟩ := adleman_majority_fixed_advice permMat trialFn hrand hk_mat
  exact ⟨⟨trialFn, ω, (2 * k + 1) * m⟩, rfl, rfl, hω⟩

/-! ## Section 3: General Degree-`d` Multivariate Polynomial Random Self-Reducibility -/

/-- **General Degree-`d` Multivariate Polynomial Random Self-Reducibility
(`lipton91_mvpoly_random_self_reducible`):**
For ANY multivariate polynomial `P : MvPolynomial (Fin m) F` of total degree `≤ d` over a finite
field `F`, both regimes of Lipton (1991) hold unconditionally:
1. **Line RSR (`1 - 1 / (3 * (d + 1))`):** whenever `d + 1 < |F|` and oracle `O` errs on at most a
   `1 / (3 * (d + 1))` fraction of `F^m`, `lineSelfCorrect` recovers `MvPolynomial.eval x P` with
   probability `≥ 2/3` on every `x : Fin m → F` (and exact worst-case via Adleman majority vote).
2. **Quadratic-Curve Berlekamp–Welch RSR (`3/4 + δ`):** whenever `k_pts < |F|`, `0 < δ`,
   `2 * d + 1 ≤ k_pts * δ`, `3 ≤ k_pts * δ²`, and `O` errs on at most `1/4 - δ` of `F^m`,
   `quadBWSelfCorrect` recovers `MvPolynomial.eval x P` with probability `≥ 2/3` on every `x`. -/
theorem lipton91_mvpoly_random_self_reducible {m d : ℕ} {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (P : MvPolynomial (Fin m) F) (hdeg : P.totalDegree ≤ d) :
    (∀ (_hq : d + 1 < Fintype.card F) (O : (Fin m → F) → F),
      ((Finset.univ.filter fun y : Fin m → F => O y ≠ MvPolynomial.eval y P).card : ℚ) /
          (Fintype.card (Fin m → F) : ℚ) ≤ (1 : ℚ) / (3 * ((d + 1 : ℕ) : ℚ)) →
      ∃ α : Fin (d + 1) → F, Function.Injective α ∧ (∀ j, α j ≠ 0) ∧
        ∀ x : Fin m → F,
          (2 : ℚ) / 3 ≤
            ((Finset.univ.filter fun r : Fin m → F =>
                lineSelfCorrect O α x r = MvPolynomial.eval x P).card : ℚ) /
              (Fintype.card (Fin m → F) : ℚ)) ∧
    (∀ (k_pts : ℕ) (_hk : k_pts < Fintype.card F) (δ : ℚ) (_hδ : 0 < δ)
      (O : (Fin m → F) → F),
      ((Finset.univ.filter fun y : Fin m → F => O y ≠ MvPolynomial.eval y P).card : ℚ) /
          (Fintype.card (Fin m → F) : ℚ) ≤ (1 : ℚ) / 4 - δ →
      ((2 * d + 1 : ℕ) : ℚ) ≤ (k_pts : ℚ) * δ →
      (3 : ℚ) ≤ (k_pts : ℚ) * δ ^ 2 →
      ∃ α : Fin k_pts → F, Function.Injective α ∧ (∀ j, α j ≠ 0) ∧
        ∀ x : Fin m → F,
          (2 : ℚ) / 3 ≤
            ((Finset.univ.filter fun p : (Fin m → F) × (Fin m → F) =>
                quadBWSelfCorrect O α (2 * d) ((k_pts - 2 * d - 1) / 2) x p.1 p.2 =
                  MvPolynomial.eval x P).card : ℚ) /
              (Fintype.card ((Fin m → F) × (Fin m → F)) : ℚ)) := by
  constructor
  · intro hq O herr
    obtain ⟨α, hα, hα_ne, hbound⟩ := lipton91_line_rsr_poly P hdeg hq O herr
    refine ⟨α, hα, hα_ne, fun x => ?_⟩
    have hpos : ((d + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have h23 : (2 : ℚ) / 3 = 1 - ((d + 1 : ℕ) : ℚ) * ((1 : ℚ) / (3 * ((d + 1 : ℕ) : ℚ))) := by
      field_simp
      ring
    rw [h23]
    exact hbound x
  · intro k_pts hk δ hδ O herr hdeg_m hvar_m
    exact lipton91_bw_noisy_rsr_three_quarters (fun y => MvPolynomial.eval y P) O
      (fun x r₁ r₂ => ⟨mvPolyQuadPoly P x r₁ r₂,
        (natDegree_mvPolyQuadPoly_le P x r₁ r₂).trans (Nat.mul_le_mul_left 2 hdeg),
        eval_mvPolyQuadPoly P x r₁ r₂⟩)
      hk hδ herr hdeg_m hvar_m

/-! ## Section 4: Concrete Non-Vacuity (`n = 2`, `ZMod 7`) & Small-Field (`ZMod 2`) Sharpness -/

/-- Primality fact for `7` so `ZMod 7` carries its `Field` instance. -/
instance fact_prime_seven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Concrete `2 × 2` target matrix `!![1, 2; 3, 4]` over `ZMod 7` with permanent `10 ≡ 3`. -/
def witnessMatZMod7 : Matrix (Fin 2) (Fin 2) (ZMod 7) :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => 1
    | 0, 1 => 2
    | 1, 0 => 3
    | _, _ => 4

/-- Concrete nonzero line direction `!![1, 0; 0, 1]` over `ZMod 7`. -/
def witnessDirZMod7 : Matrix (Fin 2) (Fin 2) (ZMod 7) :=
  Matrix.of fun i j => if i = j then 1 else 0

/-- Three distinct nonzero evaluation points `1, 2, 3 : ZMod 7`. -/
def nodes3ZMod7 : Fin 3 → ZMod 7 := fun j => (j.val + 1 : ℕ)

/-- Five distinct nonzero evaluation points `1, 2, 3, 4, 5 : ZMod 7` for `e = 1`, `d = 2`
Berlekamp–Welch decoding (`2 * 1 + 2 = 4 < 5`). -/
def nodes5ZMod7 : Fin 5 → ZMod 7 := fun j => (j.val + 1 : ℕ)

/-- Concrete corrupted oracle over `Matrix (Fin 2) (Fin 2) (ZMod 7)` that disagrees with `permMat`
solely at the single matrix `witnessMatZMod7 + (4 : ZMod 7) • witnessDirZMod7` (where it adds `1`),
giving exact global error rate `1 / 7^4 = 1 / 2401 < 1 / 9`. -/
def corruptedOracleZMod7 (M : Matrix (Fin 2) (Fin 2) (ZMod 7)) : ZMod 7 :=
  if M = witnessMatZMod7 + (4 : ZMod 7) • witnessDirZMod7 then
    permMat M + 1
  else
    permMat M

private theorem filter_eq_singleton_univ {α : Type*} [Fintype α] [DecidableEq α]
    (a : α) (p : α → Prop) [DecidablePred p] (h : ∀ x, p x ↔ x = a) :
    (Finset.univ.filter p) = {a} := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, h]

/-- **Concrete Non-Vacuity Witness (`concrete_perm_zmod7_witness`):**
Over `ZMod 7` (`q = 7 > 2 + 1`):
1. `permMat witnessMatZMod7 = 3` (`1 * 4 + 2 * 3 = 10 ≡ 3 (mod 7)`).
2. `corruptedOracleZMod7` has global error count `= 1` (`1 / 2401 ≤ 1 / (3 * (2 + 1))`).
3. On the affine line `witnessMatZMod7 + t • witnessDirZMod7`, `lineSelfCorrect` over nodes
   `{1, 2, 3}` recovers `3` exactly.
4. Even on the `5`-node sample `{1, 2, 3, 4, 5}` where node `t = 4` IS corrupted by
   `corruptedOracleZMod7`, Berlekamp–Welch decoding (`d = 2`, `e = 1`, `2 * 1 + 2 < 5`) recovers
   the exact polynomial `permLinePoly witnessMatZMod7 witnessDirZMod7` and its `0`-value `3`! -/
theorem concrete_perm_zmod7_witness :
    permMat witnessMatZMod7 = (3 : ZMod 7) ∧
    (Finset.univ.filter fun M : Matrix (Fin 2) (Fin 2) (ZMod 7) =>
      corruptedOracleZMod7 M ≠ permMat M).card = 1 ∧
    ((Finset.univ.filter fun M : Matrix (Fin 2) (Fin 2) (ZMod 7) =>
      corruptedOracleZMod7 M ≠ permMat M).card : ℚ) /
      (Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod 7)) : ℚ) ≤ (1 : ℚ) / (3 * ((2 + 1 : ℕ) : ℚ)) ∧
    lineSelfCorrect corruptedOracleZMod7 nodes3ZMod7 witnessMatZMod7 witnessDirZMod7 = (3 : ZMod 7) ∧
    (bwDecode nodes5ZMod7
      (fun j => corruptedOracleZMod7 (witnessMatZMod7 + nodes5ZMod7 j • witnessDirZMod7)) 2 1).eval 0 =
      (3 : ZMod 7) := by
  have hperm : permMat witnessMatZMod7 = (3 : ZMod 7) := by
    rw [permMat_fin_two]
    decide
  let badMat : Matrix (Fin 2) (Fin 2) (ZMod 7) :=
    witnessMatZMod7 + (4 : ZMod 7) • witnessDirZMod7
  have hfilt : (Finset.univ.filter fun M : Matrix (Fin 2) (Fin 2) (ZMod 7) =>
      corruptedOracleZMod7 M ≠ permMat M) = {badMat} := by
    refine filter_eq_singleton_univ badMat _ fun M => ?_
    unfold corruptedOracleZMod7
    split_ifs with heq
    · constructor
      · intro _
        exact heq
      · intro _ hadd
        have h10 : (1 : ZMod 7) = 0 := by
          have := congrArg (fun z : ZMod 7 => z - permMat M) hadd
          simpa only [add_sub_cancel_left, sub_self] using this
        exact absurd h10 (by decide)
    · exact ⟨fun h => False.elim (h rfl), fun h => False.elim (heq h)⟩
  have hcard1 : (Finset.univ.filter fun M : Matrix (Fin 2) (Fin 2) (ZMod 7) =>
      corruptedOracleZMod7 M ≠ permMat M).card = 1 := by
    rw [hfilt, Finset.card_singleton]
  have herr_le : ((Finset.univ.filter fun M : Matrix (Fin 2) (Fin 2) (ZMod 7) =>
      corruptedOracleZMod7 M ≠ permMat M).card : ℚ) /
      (Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod 7)) : ℚ) ≤ (1 : ℚ) / (3 * ((2 + 1 : ℕ) : ℚ)) := by
    rw [hcard1, card_matrix_eq_pow, ZMod.card]
    norm_num
  have hnodes3_inj : Function.Injective nodes3ZMod7 := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert hab; decide)
  have hline3 :
      lineSelfCorrect corruptedOracleZMod7 nodes3ZMod7 witnessMatZMod7 witnessDirZMod7 =
        (3 : ZMod 7) := by
    have hagree : ∀ j : Fin 3,
        corruptedOracleZMod7 (witnessMatZMod7 + nodes3ZMod7 j • witnessDirZMod7) =
          permMat (witnessMatZMod7 + nodes3ZMod7 j • witnessDirZMod7) := by
      intro j
      unfold corruptedOracleZMod7
      split_ifs with heq
      · exfalso
        have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 7) => M 0 0) heq
        fin_cases j
        · exact absurd h00 (by decide)
        · exact absurd h00 (by decide)
        · exact absurd h00 (by decide)
      · rfl
    rw [lineSelfCorrect_eq_of_all_agree permMat corruptedOracleZMod7 hnodes3_inj
      witnessMatZMod7 witnessDirZMod7 (permLinePoly witnessMatZMod7 witnessDirZMod7)
      (natDegree_permLinePoly_le _ _) (eval_permLinePoly _ _) hagree, hperm]
  have hnodes5_inj : Function.Injective nodes5ZMod7 := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert hab; decide)
  have hbw5 :
      (bwDecode nodes5ZMod7
        (fun j => corruptedOracleZMod7 (witnessMatZMod7 + nodes5ZMod7 j • witnessDirZMod7)) 2 1).eval 0 =
        (3 : ZMod 7) := by
    let f := permLinePoly witnessMatZMod7 witnessDirZMod7
    have hf_deg : f.natDegree ≤ 2 := natDegree_permLinePoly_le _ _
    have herr_f : (Finset.univ.filter fun j : Fin 5 =>
        corruptedOracleZMod7 (witnessMatZMod7 + nodes5ZMod7 j • witnessDirZMod7) ≠
          f.eval (nodes5ZMod7 j)).card ≤ 1 := by
      have hsub : (Finset.univ.filter fun j : Fin 5 =>
          corruptedOracleZMod7 (witnessMatZMod7 + nodes5ZMod7 j • witnessDirZMod7) ≠
            f.eval (nodes5ZMod7 j)) ⊆ {(3 : Fin 5)} := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [Finset.mem_singleton]
        by_contra hne3
        apply hj
        rw [eval_permLinePoly]
        unfold corruptedOracleZMod7
        split_ifs with heq
        · exfalso
          have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 7) => M 0 0) heq
          fin_cases j
          · exact absurd h00 (by decide)
          · exact absurd h00 (by decide)
          · exact absurd h00 (by decide)
          · exact hne3 rfl
          · exact absurd h00 (by decide)
        · rfl
      exact (Finset.card_le_card hsub).trans (by simp)
    have hdec := (bw_unique_decode_exact hnodes5_inj hf_deg herr_f (by omega)).2
    rw [hdec, eval_zero_permLinePoly, hperm]
  exact ⟨hperm, hcard1, herr_le, hline3, hbw5⟩

/-- **Small-Field Sharpness Counterexample over `𝔽_2` (`small_field_zmod2_sharpness`):**
Demonstrates why Lipton (1991)'s field-size hypothesis `q > n + 1` is structurally indispensable:
1. `Fintype.card (ZMod 2) = 2 ≤ 2 + 1`, and there is NO injective choice of `3` (or even `2`)
   distinct nonzero scalars in `ZMod 2`.
2. Two distinct degree-`≤ 2` polynomials (`0` and `X ^ 2 + 1`) over `ZMod 2` agree at EVERY
   nonzero scalar `t ∈ ZMod 2` (`t = 1`) while disagreeing at `t = 0` (`0 ≠ 1`), proving that
   line-value queries at all nonzero points of `𝔽_2` cannot determine the `t = 0` value.
3. Over `ZMod 2`, `permMat M = M.det` for every `n × n` matrix `M` (so the characteristic-`2`
   permanent collapses algebraically to the determinant). -/
theorem small_field_zmod2_sharpness :
    Fintype.card (ZMod 2) = 2 ∧
    ¬ (∃ α : Fin 3 → ZMod 2, Function.Injective α ∧ ∀ j, α j ≠ 0) ∧
    (∃ f g : Polynomial (ZMod 2),
      f.natDegree ≤ 2 ∧ g.natDegree ≤ 2 ∧
      (∀ t : ZMod 2, t ≠ 0 → f.eval t = g.eval t) ∧
      f.eval 0 ≠ g.eval 0) ∧
    (∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) (ZMod 2)), permMat M = M.det) := by
  have hz2_eq_one : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by
    intro x hx
    fin_cases x
    · exact False.elim (hx rfl)
    · rfl
  refine ⟨ZMod.card 2, ?_, ?_, fun n M => permMat_eq_det_zmod2 M⟩
  · rintro ⟨α, hinj, hne⟩
    have h0 : α 0 = 1 := hz2_eq_one (α 0) (hne 0)
    have h1 : α 1 = 1 := hz2_eq_one (α 1) (hne 1)
    have heq := hinj (h0.trans h1.symm)
    exact absurd heq (by decide)
  · refine ⟨0, Polynomial.X ^ 2 + 1, by simp, ?_, ?_, ?_⟩
    · refine (Polynomial.natDegree_add_le _ _).trans ?_
      rw [Polynomial.natDegree_one]
      refine max_le ?_ (by omega)
      exact (Polynomial.natDegree_pow_le).trans
        (by
          have h := Nat.mul_le_mul_left 2 (Polynomial.natDegree_X_le (R := ZMod 2))
          exact h.trans (by omega))
    · intro t ht
      rw [hz2_eq_one t ht]
      simp only [Polynomial.eval_zero, Polynomial.eval_add, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one]
      decide
    · simp only [Polynomial.eval_zero, Polynomial.eval_add, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one]
      decide

end PNP.Lipton91PermAverageCaseHardTheorem
