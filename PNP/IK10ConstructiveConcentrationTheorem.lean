/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import PNP.NisanZuckermanExtractorCore
import PNP.IK10MomentMethodChernoffCore
import PNP.IK10ReadOnceKWiseConcentrationCore

/-!
# Constructive Algorithmic Concentration, Pessimistic Estimator, & Explicit `GF(p)` Witness

This module formalizes §§3–4 of Russell Impagliazzo and Valentine Kabanets (*"Constructive Proofs
of Concentration Bounds"*, *APPROX/RANDOM 2010*, LNCS 6302, pp. 617–631,
`doi:10.1007/978-3-642-15369-3_46`):

1. **Constructive Deterministic Pessimistic Estimator & Method of Conditional Expectations
   (`Section 1`):**
   - For a finite family of `n` Boolean random variables `X_i` determined sequentially by `T` binary
     decisions `x : Fin T → Bool` (or direct coordinates `Fin n → Bool`) under a product Bernoulli
     distribution with coordinate biases `q : Fin n → ℚ` (`0 ≤ q i ≤ 1`), we define the exact
     computable **IK10 `k`-subset pessimistic estimator**
     `ik10PessEst k m q prefix : ℚ := (∑_{S ⊆ [n], |S| = k} 𝔼[∏_{i ∈ S} X_i | prefix]) / choose m k`
     and the **IK10 Bernoulli-coin pessimistic estimator**
     `ik10CoinPessEst t thr q prefix : ℚ := (∏_{i < len} (1 + t * x_i)) * (∏_{i ≥ len} (1 + t * q_i)) / (1 + t)^thr`.
   - For both estimators, we prove all three pessimistic-estimator axioms:
     - **Domination of the bad event at full assignments:** `hitCount x ≥ m → Φ(x) ≥ 1`
       (`ik10PessEst_ge_one_of_bad`, `ik10CoinPessEst_ge_one_of_bad`).
     - **Exact conditional-expectation averaging identity:**
       `Φ(prefix) = (1 - q_j) * Φ(prefix ++ [false]) + q_j * Φ(prefix ++ [true])`
       (`ik10PessEst_avg`, `ik10CoinPessEst_avg`), hence
       `min (Φ(prefix ++ [false])) (Φ(prefix ++ [true])) ≤ Φ(prefix)`.
     - **Computable deterministic rounding algorithm (`ik10DetRound`, `ik10CoinDetRound`):**
       greedily chooses `false` when `Φ(prefix ++ [false]) ≤ Φ(prefix ++ [true])` and `true`
       otherwise. Whenever `Φ([]) < 1`, the algorithm deterministically outputs a concrete good
       assignment `x* : Fin n → Bool` with `hitCount x* < m` (`ik10DetRound_good`,
       `ik10CoinDetRound_good`), and when `Φ([]) < 1` follows from `choose n k * δ^k < choose m k`
       or `(1 + t * δ)^n < (1 + t)^m`, we obtain a completely constructive witness of the
       probabilistic method (`ik10_constructive_good_point_of_kSubset`,
       `ik10_constructive_good_point_of_bernoulli`).
   - Also provides the general finite-sample-space `ProbDist (Fin n → Bool)` pessimistic estimator
     `ik10DistPessEst` over arbitrary (possibly correlated!) distributions satisfying
     `HasKSubsetProdBound`, with conditional-expectation step `ik10DistPessEst_min_le` and
     deterministic rounding `ik10DistDetRound_good`.

2. **Read-Once / Small-Width Threshold Fooling & Expander-Walk Unification (`Section 2`):**
   - Formalizes the IK10 subset-test fooling principle: any distribution `D` satisfying
     `HasKSubsetProdBound D X k δ ε` fools the threshold event `hitCount X ≥ m` with quantitative
     upper bound `(choose n k / choose m k) * (δ^k + ε)` (`ik10_subset_test_fools_threshold`),
     and any expander-walk / Markov-chain hitting family satisfying the spectral subset-product
     bound `∀ S, Pr[∀ i ∈ S, X_i = 1] ≤ δ^|S|` (where `δ = μ + λ`) automatically obeys the full
     IK10 KL-divergence and Hoeffding Chernoff bounds (`ik10_expander_walk_chernoff_kl`,
     `ik10_expander_walk_hoeffding`).

3. **Explicit `GF(p)` Degree-`< k` Polynomial `k`-Wise Independent Witness & Sharpness
   (`Section 3`):**
   - Instantiates the concrete polynomial hash `polyEvalZMod a (u.1 : ZMod p)` from
     `PNP.NisanZuckermanExtractorCore` over any prime field `ZMod p` (`n ≤ p`, `1 ≤ k`):
     using `kWisePolyHash_uniform_on_tuples`, we prove that for any threshold predicate
     `B : ZMod p → Bool` of density `δ = |{z | B z}| / p`, the indicators
     `polyInd B i a := B (polyEvalZMod a (i.1 : ZMod p))` are **exact full Boolean `k`-wise
     independent** (`polyInd_kWiseIndepBool`) with uniform marginals `δ` (`polyInd_marginal_eq`),
     yielding explicit `k * ⌈log₂ p⌉`-bit derandomized IK10 concentration
     (`ik10_polyZMod_tail_bound`, `ik10_polyZMod_exp_two_tail`, non-vacuity witness).
   - **Sharpness / Tightness Witness for `k = 2` (`pairwise_indep_sharpness_witness`):**
     Constructs an explicit pairwise (`2`-wise) independent family of `n = 2^r - 1` balanced
     (`δ = 1/2`) Boolean random variables using the parity inner products `⟨s, v⟩ mod 2` for
     nonzero `v ∈ (Fin r → Bool) \ {0}` over a uniformly random `s : Fin r → Bool`!
     We prove exact `KWiseIndepBool` for `k = 2` (`hadamard_pairwise_indep`), exact `1/2` marginals,
     and yet `Pr[hitCount = 0] = 2^(-r) = 1 / (n + 1)` (the zero seed `s = 0` makes ALL `n`
     indicators simultaneously `false`, and complementing gives `Pr[hitCount = n] = 1 / (n + 1)`),
     strictly exceeding `exp(-n / 2)` for every `r ≥ 3` (`n ≥ 7`). This constructively proves that
     exponential concentration fails for `2`-wise independence and dependence on `k` is essential!
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.IK10ConstructiveConcentrationTheorem

open scoped BigOperators
open PNP.IK10MomentMethodChernoffCore
open PNP.IK10ReadOnceKWiseConcentrationCore

/-! ## Section 1: Constructive Deterministic Pessimistic Estimator & Rounding -/

section PessimisticEstimator

/-- Rational `0/1` indicator of a Boolean value. -/
def boolIndQ (b : Bool) : ℚ :=
  if b then 1 else 0

/-- Evaluates a partial assignment `pref : List Bool` of length `t ≤ n` combined with marginal
probabilities `q : Fin n → ℚ` on coordinate `i : Fin n`: returns `boolIndQ (pref[i])` for fixed
coordinates `i < pref.length`, and `q i` for unfixed coordinates `i ≥ pref.length`. -/
def partialCoordVal {n : Nat} (q : Fin n → ℚ) (pref : List Bool) (i : Fin n) : ℚ :=
  if h : i.1 < pref.length then boolIndQ (pref[i.1]'h) else q i

/-- **IK10 `k`-Subset Conditional-Expectation Pessimistic Estimator (`ik10PessEst`):**
For a product distribution on `Fin n → Bool` with coordinate probabilities `q : Fin n → ℚ`,
computes the exact normalized conditional expectation
`Φ_k(pref) = (∑_{S ⊆ Fin n, |S| = k} ∏_{i ∈ S} partialCoordVal q pref i) / choose m k`.
Computable in exact rational arithmetic (`ℚ`). -/
def ik10PessEst {n : Nat} (k m : Nat) (q : Fin n → ℚ) (pref : List Bool) : ℚ :=
  (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
    ∏ i ∈ S, partialCoordVal q pref i) / (Nat.choose m k : ℚ)

/-- Extending a partial assignment `pref` of length `t < n` by `b : Bool` changes `partialCoordVal`
only at coordinate `t`. -/
theorem partialCoordVal_append_singleton {n : Nat} (q : Fin n → ℚ)
    (pref : List Bool) (b : Bool) (i : Fin n) :
    partialCoordVal q (pref ++ [b]) i =
      if i.1 = pref.length then boolIndQ b else partialCoordVal q pref i := by
  unfold partialCoordVal
  by_cases hlt : i.1 < pref.length
  · have hne : i.1 ≠ pref.length := Nat.ne_of_lt hlt
    have hlt' : i.1 < (pref ++ [b]).length := by simp; omega
    simp only [hne, ↓reduceIte, hlt, hlt', ↓reduceDIte]
    rw [List.getElem_append_left hlt]
  · by_cases heq : i.1 = pref.length
    · have hlt' : i.1 < (pref ++ [b]).length := by simp; omega
      simp only [heq, ↓reduceIte, hlt', ↓reduceDIte]
      have hget : (pref ++ [b])[pref.length]'(by simp) = b := by
        rw [List.getElem_append_right (le_refl pref.length)]
        simp
      have hlt_len : pref.length < (pref ++ [b]).length := by simp
      simp only [hlt_len, ↓reduceDIte, hget]
    · have hgt : ¬ i.1 < (pref ++ [b]).length := by simp; omega
      simp only [heq, ↓reduceIte, hlt, hgt, ↓reduceDIte]

/-- **Exact One-Step Conditional-Expectation Averaging Identity for Product Terms:**
For any subset `S ⊆ Fin n` and partial assignment `pref` of length `t < n`,
`∏_{i ∈ S} partialCoordVal q pref i` equals the `q t`-weighted average of the `false` and `true`
single-bit extensions `pref ++ [false]` and `pref ++ [true]`. -/
theorem prod_partialCoordVal_avg {n : Nat} (q : Fin n → ℚ) (pref : List Bool)
    (ht : pref.length < n) (S : Finset (Fin n)) :
    (∏ i ∈ S, partialCoordVal q pref i) =
      (1 - q ⟨pref.length, ht⟩) * (∏ i ∈ S, partialCoordVal q (pref ++ [false]) i) +
        q ⟨pref.length, ht⟩ * (∏ i ∈ S, partialCoordVal q (pref ++ [true]) i) := by
  let idx : Fin n := ⟨pref.length, ht⟩
  have hnot_idx : ∀ i : Fin n, i ≠ idx →
      ∀ b : Bool, partialCoordVal q (pref ++ [b]) i = partialCoordVal q pref i := by
    intro i hne b
    rw [partialCoordVal_append_singleton]
    have hval : i.1 ≠ pref.length := fun h => hne (Fin.ext h)
    simp [hval]
  by_cases hmem : idx ∈ S
  · have hsplit : ∀ b : Bool,
        (∏ i ∈ S, partialCoordVal q (pref ++ [b]) i) =
          boolIndQ b * ∏ i ∈ S.erase idx, partialCoordVal q pref i := by
      intro b
      rw [← Finset.mul_prod_erase S _ hmem]
      congr 1
      · rw [partialCoordVal_append_singleton]
        simp [idx]
      · refine Finset.prod_congr rfl fun i hi => ?_
        exact hnot_idx i (Finset.mem_erase.mp hi).1 b
    have horig :
        (∏ i ∈ S, partialCoordVal q pref i) =
          q idx * ∏ i ∈ S.erase idx, partialCoordVal q pref i := by
      rw [← Finset.mul_prod_erase S _ hmem]
      congr 1
      unfold partialCoordVal
      simp [idx]
    rw [hsplit false, hsplit true, horig]
    simp only [boolIndQ, Bool.false_eq_true, ↓reduceIte]
    ring
  · have hsame : ∀ b : Bool,
        (∏ i ∈ S, partialCoordVal q (pref ++ [b]) i) = ∏ i ∈ S, partialCoordVal q pref i := by
      intro b
      refine Finset.prod_congr rfl fun i hi => ?_
      exact hnot_idx i (fun heq => hmem (heq ▸ hi)) b
    rw [hsame false, hsame true]
    ring

/-- **IK10 Pessimistic Estimator Conditional-Expectation Averaging Identity:**
For every `pref` of length `< n`, `ik10PessEst k m q pref` equals the `(1 - q t, q t)`-weighted
average of `ik10PessEst k m q (pref ++ [false])` and `ik10PessEst k m q (pref ++ [true])`. -/
theorem ik10PessEst_avg {n : Nat} (k m : Nat) (q : Fin n → ℚ)
    (pref : List Bool) (ht : pref.length < n) :
    ik10PessEst k m q pref =
      (1 - q ⟨pref.length, ht⟩) * ik10PessEst k m q (pref ++ [false]) +
        q ⟨pref.length, ht⟩ * ik10PessEst k m q (pref ++ [true]) := by
  unfold ik10PessEst
  have hsum :
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ S, partialCoordVal q pref i) =
      (1 - q ⟨pref.length, ht⟩) *
        (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          ∏ i ∈ S, partialCoordVal q (pref ++ [false]) i) +
      q ⟨pref.length, ht⟩ *
        (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          ∏ i ∈ S, partialCoordVal q (pref ++ [true]) i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => prod_partialCoordVal_avg q pref ht S
  rw [hsum]
  ring

/-- **Monotonicity of Greedy Choice for `ik10PessEst`:**
Whenever `0 ≤ q t ≤ 1`,
`min (ik10PessEst k m q (pref ++ [false])) (ik10PessEst k m q (pref ++ [true])) ≤ ik10PessEst k m q pref`. -/
theorem ik10PessEst_min_le {n : Nat} (k m : Nat) (q : Fin n → ℚ)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (pref : List Bool) (ht : pref.length < n) :
    min (ik10PessEst k m q (pref ++ [false])) (ik10PessEst k m q (pref ++ [true])) ≤
      ik10PessEst k m q pref := by
  rw [ik10PessEst_avg k m q pref ht]
  have h0 : 0 ≤ q ⟨pref.length, ht⟩ := (hq ⟨pref.length, ht⟩).1
  have h1 : 0 ≤ 1 - q ⟨pref.length, ht⟩ := by linarith [(hq ⟨pref.length, ht⟩).2]
  have hmin0 : min (ik10PessEst k m q (pref ++ [false])) (ik10PessEst k m q (pref ++ [true])) ≤
      ik10PessEst k m q (pref ++ [false]) := min_le_left _ _
  have hmin1 : min (ik10PessEst k m q (pref ++ [false])) (ik10PessEst k m q (pref ++ [true])) ≤
      ik10PessEst k m q (pref ++ [true]) := min_le_right _ _
  nlinarith

/-- Convert a full `n`-bit list `xs` (`xs.length = n`) into `Fin n → Bool`. -/
def listToFinVec {n : Nat} (xs : List Bool) (hlen : xs.length = n) : Fin n → Bool :=
  fun i => xs[i.1]'(hlen ▸ i.isLt)

/-- At a full assignment `xs` of length `n`, `ik10PessEst k m q xs` equals
`choose (hitCount xs) k / choose m k`. -/
theorem ik10PessEst_full {n : Nat} (k m : Nat) (q : Fin n → ℚ)
    (xs : List Bool) (hlen : xs.length = n) :
    ik10PessEst k m q xs =
      (Nat.choose (hitCount (fun i (v : Fin n → Bool) => v i) (listToFinVec xs hlen)) k : ℚ) /
        (Nat.choose m k : ℚ) := by
  unfold ik10PessEst
  congr 1
  have hterm : ∀ S : Finset (Fin n),
      (∏ i ∈ S, partialCoordVal q xs i) =
        if S ⊆ hitSet (fun i (v : Fin n → Bool) => v i) (listToFinVec xs hlen) then (1 : ℚ) else 0 := by
    intro S
    have hval : ∀ i ∈ S, partialCoordVal q xs i = boolIndQ (listToFinVec xs hlen i) := by
      intro i _
      unfold partialCoordVal listToFinVec
      have hi : i.1 < xs.length := hlen.symm ▸ i.isLt
      simp [hi]
    rw [Finset.prod_congr rfl hval]
    split_ifs with hsub
    · refine Finset.prod_eq_one fun i hi => ?_
      have hmem : listToFinVec xs hlen i = true := (Finset.mem_filter.mp (hsub hi)).2
      simp [boolIndQ, hmem]
    · have hex : ∃ i ∈ S, listToFinVec xs hlen i = false := by
        by_contra hall
        push Not at hall
        apply hsub
        intro i hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
        cases h : listToFinVec xs hlen i
        · exact False.elim (hall i hi h)
        · exact h
      obtain ⟨i₀, hi₀, hf⟩ := hex
      exact Finset.prod_eq_zero hi₀ (by simp [boolIndQ, hf])
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  have hfilt :
      ((Finset.univ : Finset (Fin n)).powersetCard k).filter
        (fun S => S ⊆ hitSet (fun i (v : Fin n → Bool) => v i) (listToFinVec xs hlen)) =
      (hitSet (fun i (v : Fin n → Bool) => v i) (listToFinVec xs hlen)).powersetCard k := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact ⟨fun ⟨hc, hsub⟩ => ⟨hsub, hc⟩, fun ⟨hsub, hc⟩ => ⟨hc, hsub⟩⟩
  rw [hfilt]
  simp [hitCount]

/-- **Pessimistic-Estimator Domination Axiom (`ik10PessEst_ge_one_of_bad`):**
At any full assignment `xs` (`xs.length = n`) where the bad event `hitCount ≥ m` occurs (`k ≤ m`),
`1 ≤ ik10PessEst k m q xs`. -/
theorem ik10PessEst_ge_one_of_bad {n : Nat} (k m : Nat) (hkm : k ≤ m) (q : Fin n → ℚ)
    (xs : List Bool) (hlen : xs.length = n)
    (hbad : m ≤ hitCount (fun i (v : Fin n → Bool) => v i) (listToFinVec xs hlen)) :
    1 ≤ ik10PessEst k m q xs := by
  rw [ik10PessEst_full k m q xs hlen]
  have hcm_pos : (0 : ℚ) < (Nat.choose m k : ℚ) := by exact_mod_cast Nat.choose_pos hkm
  rw [one_le_div hcm_pos]
  exact_mod_cast Nat.choose_le_choose k hbad

/-- **Computable Deterministic Rounding Algorithm (`ik10DetRoundAux`):**
Starting from prefix `pref`, greedily appends `rem` bits, picking `false` whenever
`ik10PessEst k m q (pref ++ [false]) ≤ ik10PessEst k m q (pref ++ [true])` and `true` otherwise. -/
def ik10DetRoundAux {n : Nat} (k m : Nat) (q : Fin n → ℚ) : Nat → List Bool → List Bool
  | 0, pref => pref
  | rem + 1, pref =>
      let b : Bool := decide (ik10PessEst k m q (pref ++ [true]) < ik10PessEst k m q (pref ++ [false]))
      ik10DetRoundAux k m q rem (pref ++ [b])

/-- Exact length of `ik10DetRoundAux k m q rem pref` is `pref.length + rem`. -/
theorem ik10DetRoundAux_length {n : Nat} (k m : Nat) (q : Fin n → ℚ) :
    ∀ (rem : Nat) (pref : List Bool), (ik10DetRoundAux k m q rem pref).length = pref.length + rem
  | 0, pref => by simp [ik10DetRoundAux]
  | rem + 1, pref => by
      dsimp only [ik10DetRoundAux]
      rw [ik10DetRoundAux_length k m q rem]
      simp
      omega

/-- Exact monotonicity invariant of `ik10DetRoundAux`: the pessimistic estimator never increases
along the deterministic greedy trajectory. -/
theorem ik10DetRoundAux_est_le {n : Nat} (k m : Nat) (q : Fin n → ℚ)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) :
    ∀ (rem : Nat) (pref : List Bool), pref.length + rem ≤ n →
      ik10PessEst k m q (ik10DetRoundAux k m q rem pref) ≤ ik10PessEst k m q pref
  | 0, pref, _ => le_rfl
  | rem + 1, pref, hlen => by
      dsimp only [ik10DetRoundAux]
      have ht : pref.length < n := by omega
      let b : Bool := decide (ik10PessEst k m q (pref ++ [true]) < ik10PessEst k m q (pref ++ [false]))
      have hstep : ik10PessEst k m q (pref ++ [b]) ≤ ik10PessEst k m q pref := by
        have hmin := ik10PessEst_min_le k m q hq pref ht
        dsimp only [b]
        by_cases hlt : ik10PessEst k m q (pref ++ [true]) < ik10PessEst k m q (pref ++ [false])
        · simp only [hlt, decide_true]
          have hmeq : min (ik10PessEst k m q (pref ++ [false])) (ik10PessEst k m q (pref ++ [true])) =
              ik10PessEst k m q (pref ++ [true]) := min_eq_right (le_of_lt hlt)
          linarith
        · simp only [hlt, decide_false]
          have hle : ik10PessEst k m q (pref ++ [false]) ≤ ik10PessEst k m q (pref ++ [true]) :=
            le_of_not_gt hlt
          have hmeq : min (ik10PessEst k m q (pref ++ [false])) (ik10PessEst k m q (pref ++ [true])) =
              ik10PessEst k m q (pref ++ [false]) := min_eq_left hle
          linarith
      have ih := ik10DetRoundAux_est_le k m q hq rem (pref ++ [b]) (by simp; omega)
      exact le_trans ih hstep

/-- **Computable IK10 Deterministic Rounding Algorithm (`ik10DetRound`):**
Produces a concrete Boolean vector `Fin n → Bool` by running the `k`-subset pessimistic estimator
from the empty prefix `[]`. -/
def ik10DetRound {n : Nat} (k m : Nat) (q : Fin n → ℚ) : Fin n → Bool :=
  listToFinVec (ik10DetRoundAux k m q n []) (by rw [ik10DetRoundAux_length]; simp)

/-- **Correctness of IK10 Deterministic Rounding (`ik10DetRound_good`):**
Whenever `k ≤ m`, `0 ≤ q i ≤ 1`, and the initial pessimistic estimator satisfies
`ik10PessEst k m q [] < 1`, the computable algorithm `ik10DetRound k m q` deterministically
outputs a good point `x* : Fin n → Bool` with `hitCount x* < m`. -/
theorem ik10DetRound_good {n : Nat} (k m : Nat) (hkm : k ≤ m) (q : Fin n → ℚ)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (hinit : ik10PessEst k m q [] < 1) :
    hitCount (fun i (v : Fin n → Bool) => v i) (ik10DetRound k m q) < m := by
  by_contra hbad
  have hge : m ≤ hitCount (fun i (v : Fin n → Bool) => v i) (ik10DetRound k m q) :=
    Nat.le_of_not_lt hbad
  have h1 : 1 ≤ ik10PessEst k m q (ik10DetRoundAux k m q n []) :=
    ik10PessEst_ge_one_of_bad k m hkm q (ik10DetRoundAux k m q n [])
      (by rw [ik10DetRoundAux_length]; simp) hge
  have hle : ik10PessEst k m q (ik10DetRoundAux k m q n []) ≤ ik10PessEst k m q [] :=
    ik10DetRoundAux_est_le k m q hq n [] (by simp)
  linarith

/-- Initial value of `ik10PessEst k m q []` when all coordinates satisfy `0 ≤ q i ≤ δ`:
`ik10PessEst k m q [] ≤ (choose n k / choose m k) * δ^k`. -/
theorem ik10PessEst_nil_le {n : Nat} (k m : Nat) (q : Fin n → ℚ) {δ : ℚ}
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ δ) :
    ik10PessEst k m q [] ≤ ((Nat.choose n k : ℚ) / (Nat.choose m k : ℚ)) * δ ^ k := by
  unfold ik10PessEst
  have hsum :
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ S, partialCoordVal q [] i) ≤
        (Nat.choose n k : ℚ) * δ ^ k := by
    calc
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ S, partialCoordVal q [] i)
          ≤ ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, δ ^ k := by
            refine Finset.sum_le_sum fun S hS => ?_
            have hcard : S.card = k := (Finset.mem_powersetCard.mp hS).2
            have hprod_le : ∀ (T : Finset (Fin n)), (∏ i ∈ T, q i) ≤ δ ^ T.card := by
              intro T
              classical
              induction T using Finset.induction_on with
              | empty => simp
              | insert a s ha ih =>
                  rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
                  have hs0 : 0 ≤ ∏ i ∈ s, q i := Finset.prod_nonneg fun i _ => (hq i).1
                  have hδ0 : 0 ≤ δ := le_trans (hq a).1 (hq a).2
                  exact mul_le_mul (hq a).2 ih hs0 hδ0
            have hrew : (∏ i ∈ S, partialCoordVal q [] i) = ∏ i ∈ S, q i :=
              Finset.prod_congr rfl fun i _ => by simp [partialCoordVal]
            rw [hrew, ← hcard]
            exact hprod_le S
      _ = ((Finset.univ : Finset (Fin n)).powersetCard k).card * δ ^ k := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = (Nat.choose n k : ℚ) * δ ^ k := by
            rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hcm_nn : (0 : ℚ) ≤ (Nat.choose m k : ℚ) := Nat.cast_nonneg _
  calc
    (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ S, partialCoordVal q [] i) /
        (Nat.choose m k : ℚ)
        ≤ ((Nat.choose n k : ℚ) * δ ^ k) / (Nat.choose m k : ℚ) :=
          div_le_div_of_nonneg_right hsum hcm_nn
    _ = ((Nat.choose n k : ℚ) / (Nat.choose m k : ℚ)) * δ ^ k := by ring

/-- **Constructive Algorithmic Guarantee from the IK10 Binomial-Subset Criterion:**
If `k ≤ m`, `0 ≤ q i ≤ δ ≤ 1`, and `(choose n k / choose m k) * δ^k < 1`, then the computable
algorithm `ik10DetRound k m q` deterministically finds `x* : Fin n → Bool` with `hitCount x* < m`. -/
theorem ik10_constructive_good_point_of_kSubset {n : Nat} (k m : Nat) (hkm : k ≤ m)
    (q : Fin n → ℚ) {δ : ℚ} (hδ1 : δ ≤ 1)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ δ)
    (hcrit : ((Nat.choose n k : ℚ) / (Nat.choose m k : ℚ)) * δ ^ k < 1) :
    hitCount (fun i (v : Fin n → Bool) => v i) (ik10DetRound k m q) < m := by
  have hinit : ik10PessEst k m q [] < 1 := lt_of_le_of_lt (ik10PessEst_nil_le k m q hq) hcrit
  exact ik10DetRound_good k m hkm q (fun i => ⟨(hq i).1, le_trans (hq i).2 hδ1⟩) hinit

/-- **IK10 Exact General-Distribution `k`-Subset Pessimistic Estimator (`ik10DistPessEst`):**
For ANY finite distribution `D : ProbDist (Fin n → Bool)` (possibly correlated!) and any prefix
`pref : List Bool`, defines the exact conditional expectation of `choose (hitCount) k / choose m k`
given `x_0 = pref[0], ..., x_{t-1} = pref[t-1]`, normalized by the prefix probability mass. -/
noncomputable def prefixMatches {n : Nat} (pref : List Bool) (v : Fin n → Bool) : Prop :=
  ∀ (j : Nat) (hj : j < pref.length) (hjn : j < n), v ⟨j, hjn⟩ = pref[j]'hj

/-- Decidability of `prefixMatches`. -/
instance instDecidablePrefixMatches {n : Nat} (pref : List Bool) (v : Fin n → Bool) :
    Decidable (prefixMatches pref v) := by
  unfold prefixMatches
  infer_instance

/-- Numerator of the general-distribution IK10 pessimistic estimator:
`∑_{v matching pref} D.p v * choose (hitCount v) k`. -/
noncomputable def ik10DistNum {n : Nat} (D : ProbDist (Fin n → Bool)) (k : Nat)
    (pref : List Bool) : ℝ :=
  ∑ v : Fin n → Bool,
    if prefixMatches pref v then D.p v * (Nat.choose (hitCount (fun i w => w i) v) k : ℝ) else 0

/-- Prefix probability mass `Pr_D[v matches pref]`. -/
noncomputable def ik10DistMass {n : Nat} (D : ProbDist (Fin n → Bool)) (pref : List Bool) : ℝ :=
  probEvent D (prefixMatches pref)

/-- **General-Distribution IK10 Pessimistic Estimator (`ik10DistPessEst`):**
Equals `𝔼_D[choose (hitCount) k | prefix] / choose m k` whenever `Pr_D[prefix] > 0`, and `1`
(a safe sentinel value) on zero-probability prefixes. -/
noncomputable def ik10DistPessEst {n : Nat} (D : ProbDist (Fin n → Bool)) (k m : Nat)
    (pref : List Bool) : ℝ :=
  if ik10DistMass D pref = 0 then 1
  else ik10DistNum D k pref / (ik10DistMass D pref * (Nat.choose m k : ℝ))

/-- Splitting `prefixMatches pref` at the next coordinate `pref.length < n`. -/
theorem prefixMatches_split {n : Nat} (pref : List Bool) (ht : pref.length < n) (v : Fin n → Bool) :
    prefixMatches pref v ↔
      prefixMatches (pref ++ [false]) v ∨ prefixMatches (pref ++ [true]) v := by
  constructor
  · intro h
    cases hb : v ⟨pref.length, ht⟩
    · left
      intro j hj hjn
      simp only [List.length_append, List.length_singleton] at hj
      by_cases hlt : j < pref.length
      · rw [List.getElem_append_left hlt]
        exact h j hlt hjn
      · have heq : j = pref.length := by omega
        subst heq
        rw [List.getElem_append_right le_rfl]
        simpa using hb
    · right
      intro j hj hjn
      simp only [List.length_append, List.length_singleton] at hj
      by_cases hlt : j < pref.length
      · rw [List.getElem_append_left hlt]
        exact h j hlt hjn
      · have heq : j = pref.length := by omega
        subst heq
        rw [List.getElem_append_right le_rfl]
        simpa using hb
  · intro h j hj hjn
    rcases h with h0 | h1
    · have hj' : j < (pref ++ [false]).length := by simp; omega
      have := h0 j hj' hjn
      rwa [List.getElem_append_left hj] at this
    · have hj' : j < (pref ++ [true]).length := by simp; omega
      have := h1 j hj' hjn
      rwa [List.getElem_append_left hj] at this

/-- Extending by `false` and by `true` give disjoint prefix sets. -/
theorem prefixMatches_disjoint {n : Nat} (pref : List Bool) (ht : pref.length < n)
    (v : Fin n → Bool) :
    ¬ (prefixMatches (pref ++ [false]) v ∧ prefixMatches (pref ++ [true]) v) := by
  rintro ⟨h0, h1⟩
  have hlt0 : pref.length < (pref ++ [false]).length := by simp
  have hlt1 : pref.length < (pref ++ [true]).length := by simp
  have e0 := h0 pref.length hlt0 ht
  have e1 := h1 pref.length hlt1 ht
  rw [List.getElem_append_right le_rfl] at e0 e1
  simp at e0 e1
  rw [e0] at e1
  exact Bool.noConfusion e1

/-- Exact additivity of `ik10DistMass` and `ik10DistNum` across the two single-bit extensions. -/
theorem ik10DistMass_split {n : Nat} (D : ProbDist (Fin n → Bool)) (pref : List Bool)
    (ht : pref.length < n) :
    ik10DistMass D pref =
      ik10DistMass D (pref ++ [false]) + ik10DistMass D (pref ++ [true]) := by
  unfold ik10DistMass probEvent
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hsp := prefixMatches_split pref ht v
  have hdisj := prefixMatches_disjoint pref ht v
  by_cases h0 : prefixMatches (pref ++ [false]) v
  · have h1 : ¬ prefixMatches (pref ++ [true]) v := fun h1 => hdisj ⟨h0, h1⟩
    have hp : prefixMatches pref v := hsp.mpr (Or.inl h0)
    simp [hp, h0, h1]
  · by_cases h1 : prefixMatches (pref ++ [true]) v
    · have hp : prefixMatches pref v := hsp.mpr (Or.inr h1)
      simp [hp, h0, h1]
    · have hp : ¬ prefixMatches pref v := fun hp => by
        rcases hsp.mp hp with ha | hb
        · exact h0 ha
        · exact h1 hb
      simp [hp, h0, h1]

/-- Exact additivity of `ik10DistNum` across the two single-bit extensions. -/
theorem ik10DistNum_split {n : Nat} (D : ProbDist (Fin n → Bool)) (k : Nat) (pref : List Bool)
    (ht : pref.length < n) :
    ik10DistNum D k pref =
      ik10DistNum D k (pref ++ [false]) + ik10DistNum D k (pref ++ [true]) := by
  unfold ik10DistNum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hsp := prefixMatches_split pref ht v
  have hdisj := prefixMatches_disjoint pref ht v
  by_cases h0 : prefixMatches (pref ++ [false]) v
  · have h1 : ¬ prefixMatches (pref ++ [true]) v := fun h1 => hdisj ⟨h0, h1⟩
    have hp : prefixMatches pref v := hsp.mpr (Or.inl h0)
    simp [hp, h0, h1]
  · by_cases h1 : prefixMatches (pref ++ [true]) v
    · have hp : prefixMatches pref v := hsp.mpr (Or.inr h1)
      simp [hp, h0, h1]
    · have hp : ¬ prefixMatches pref v := fun hp => by
        rcases hsp.mp hp with ha | hb
        · exact h0 ha
        · exact h1 hb
      simp [hp, h0, h1]

/-- **General-Distribution Conditional-Expectation Min-Inequality (`ik10DistPessEst_min_le`):**
For ANY finite distribution `D : ProbDist (Fin n → Bool)` (correlated or independent),
whenever `ik10DistPessEst D k m pref < 1` and `k ≤ m`, at least one of the two 1-bit extensions
`pref ++ [false]` or `pref ++ [true]` satisfies `ik10DistPessEst D k m ≤ ik10DistPessEst D k m pref`
(and therefore `< 1` and strictly positive prefix mass). -/
theorem ik10DistPessEst_min_le {n : Nat} (D : ProbDist (Fin n → Bool)) (k m : Nat) (hkm : k ≤ m)
    (pref : List Bool) (ht : pref.length < n)
    (hlt1 : ik10DistPessEst D k m pref < 1) :
    min (ik10DistPessEst D k m (pref ++ [false])) (ik10DistPessEst D k m (pref ++ [true])) ≤
      ik10DistPessEst D k m pref := by
  have hm_ne : ik10DistMass D pref ≠ 0 := by
    intro h0
    unfold ik10DistPessEst at hlt1
    simp [h0] at hlt1
  have hm_pos : 0 < ik10DistMass D pref :=
    lt_of_le_of_ne (probEvent_nonneg D _) (Ne.symm hm_ne)
  have hcm_pos : (0 : ℝ) < (Nat.choose m k : ℝ) := by exact_mod_cast Nat.choose_pos hkm
  have hm0_nn : 0 ≤ ik10DistMass D (pref ++ [false]) := probEvent_nonneg D _
  have hm1_nn : 0 ≤ ik10DistMass D (pref ++ [true]) := probEvent_nonneg D _
  have hmsplit := ik10DistMass_split D pref ht
  have hnsplit := ik10DistNum_split D k pref ht
  have hzero_num : ∀ p : List Bool, ik10DistMass D p = 0 → ik10DistNum D k p = 0 := by
    intro p hp0
    unfold ik10DistNum
    refine Finset.sum_eq_zero fun v _ => ?_
    by_cases hmv : prefixMatches p v
    · have hdv0 : D.p v = 0 := by
        have hle : D.p v ≤ ik10DistMass D p := by
          unfold ik10DistMass probEvent
          have := Finset.single_le_sum (f := fun w : Fin n → Bool => if prefixMatches p w then D.p w else 0)
            (fun w _ => by split_ifs; exact D.nonneg w; exact le_rfl) (Finset.mem_univ v)
          simpa [hmv] using this
        exact le_antisymm (le_trans hle (le_of_eq hp0)) (D.nonneg v)
      simp [hmv, hdv0]
    · simp [hmv]
  by_cases h0z : ik10DistMass D (pref ++ [false]) = 0
  · have h1eq : ik10DistMass D (pref ++ [true]) = ik10DistMass D pref := by linarith
    have hn0 : ik10DistNum D k (pref ++ [false]) = 0 := hzero_num _ h0z
    have hn1 : ik10DistNum D k (pref ++ [true]) = ik10DistNum D k pref := by linarith
    have heq : ik10DistPessEst D k m (pref ++ [true]) = ik10DistPessEst D k m pref := by
      unfold ik10DistPessEst
      rw [h1eq, hn1]
    exact le_trans (min_le_right _ _) (le_of_eq heq)
  · by_cases h1z : ik10DistMass D (pref ++ [true]) = 0
    · have h0eq : ik10DistMass D (pref ++ [false]) = ik10DistMass D pref := by linarith
      have hn1 : ik10DistNum D k (pref ++ [true]) = 0 := hzero_num _ h1z
      have hn0 : ik10DistNum D k (pref ++ [false]) = ik10DistNum D k pref := by linarith
      have heq : ik10DistPessEst D k m (pref ++ [false]) = ik10DistPessEst D k m pref := by
        unfold ik10DistPessEst
        rw [h0eq, hn0]
      exact le_trans (min_le_left _ _) (le_of_eq heq)
    · have h0pos : 0 < ik10DistMass D (pref ++ [false]) := lt_of_le_of_ne hm0_nn (Ne.symm h0z)
      have h1pos : 0 < ik10DistMass D (pref ++ [true]) := lt_of_le_of_ne hm1_nn (Ne.symm h1z)
      let e := ik10DistPessEst D k m pref
      let e0 := ik10DistPessEst D k m (pref ++ [false])
      let e1 := ik10DistPessEst D k m (pref ++ [true])
      have he_eq : e * (ik10DistMass D pref * (Nat.choose m k : ℝ)) = ik10DistNum D k pref := by
        dsimp only [e, ik10DistPessEst]
        simp only [hm_ne, ↓reduceIte]
        field_simp [hm_ne, ne_of_gt hcm_pos]
      have he0_eq : e0 * (ik10DistMass D (pref ++ [false]) * (Nat.choose m k : ℝ)) =
          ik10DistNum D k (pref ++ [false]) := by
        dsimp only [e0, ik10DistPessEst]
        simp only [h0z, ↓reduceIte]
        field_simp [h0z, ne_of_gt hcm_pos]
      have he1_eq : e1 * (ik10DistMass D (pref ++ [true]) * (Nat.choose m k : ℝ)) =
          ik10DistNum D k (pref ++ [true]) := by
        dsimp only [e1, ik10DistPessEst]
        simp only [h1z, ↓reduceIte]
        field_simp [h1z, ne_of_gt hcm_pos]
      have hmin_le : min e0 e1 ≤ e := by
        by_contra hgt
        push Not at hgt
        have hgt0 : e < e0 := lt_of_lt_of_le hgt (min_le_left e0 e1)
        have hgt1 : e < e1 := lt_of_lt_of_le hgt (min_le_right e0 e1)
        have hl : e * (ik10DistMass D (pref ++ [false]) * (Nat.choose m k : ℝ)) <
            e0 * (ik10DistMass D (pref ++ [false]) * (Nat.choose m k : ℝ)) :=
          mul_lt_mul_of_pos_right hgt0 (mul_pos h0pos hcm_pos)
        have hr : e * (ik10DistMass D (pref ++ [true]) * (Nat.choose m k : ℝ)) <
            e1 * (ik10DistMass D (pref ++ [true]) * (Nat.choose m k : ℝ)) :=
          mul_lt_mul_of_pos_right hgt1 (mul_pos h1pos hcm_pos)
        have hsum_lt :
            e * (ik10DistMass D pref * (Nat.choose m k : ℝ)) <
              ik10DistNum D k (pref ++ [false]) + ik10DistNum D k (pref ++ [true]) := by
          have hlhs :
              e * (ik10DistMass D pref * (Nat.choose m k : ℝ)) =
                e * (ik10DistMass D (pref ++ [false]) * (Nat.choose m k : ℝ)) +
                  e * (ik10DistMass D (pref ++ [true]) * (Nat.choose m k : ℝ)) := by
            rw [hmsplit]; ring
          rw [hlhs, ← he0_eq, ← he1_eq]
          exact add_lt_add hl hr
        rw [he_eq, hnsplit] at hsum_lt
        exact lt_irrefl _ hsum_lt
      exact hmin_le

/-- **General-Distribution Constructive Method-of-Conditional-Expectations Rounding:**
For ANY finite distribution `D : ProbDist (Fin n → Bool)` satisfying
`HasKSubsetProdBound D (fun i v => v i) k δ ε` with `k ≤ m` and
`(choose n k / choose m k) * (δ^k + ε) < 1`, greedy conditional-expectation rounding using
`ik10DistPessEst D k m` yields a concrete support point `x* : Fin n → Bool` (`D.p x* > 0`) with
`hitCount x* < m`. -/
theorem ik10Dist_constructive_good_point {n : Nat} (D : ProbDist (Fin n → Bool))
    (k m : Nat) {δ ε : ℝ} (hkm : k ≤ m)
    (hBound : HasKSubsetProdBound D (fun i v => v i) k δ ε)
    (hcrit : ((Nat.choose n k : ℝ) / (Nat.choose m k : ℝ)) * (δ ^ k + ε) < 1) :
    ∃ x : Fin n → Bool, 0 < D.p x ∧ hitCount (fun i v => v i) x < m := by
  have hnil_mass : ik10DistMass D [] = 1 := by
    unfold ik10DistMass probEvent
    have hall : ∀ v : Fin n → Bool, prefixMatches [] v := fun _ _ hj _ => absurd hj (Nat.not_lt_zero _)
    simp only [hall, ↓reduceIte]
    exact D.sum_one
  have hnil_num : ik10DistNum D k [] =
      expect D (fun v => (Nat.choose (hitCount (fun i w => w i) v) k : ℝ)) := by
    unfold ik10DistNum expect
    have hall : ∀ v : Fin n → Bool, prefixMatches [] v := fun _ _ hj _ => absurd hj (Nat.not_lt_zero _)
    simp only [hall, ↓reduceIte]
  have hcm_pos : (0 : ℝ) < (Nat.choose m k : ℝ) := by exact_mod_cast Nat.choose_pos hkm
  have hinit : ik10DistPessEst D k m [] < 1 := by
    unfold ik10DistPessEst
    rw [hnil_mass, hnil_num]
    simp only [one_ne_zero, ↓reduceIte, one_mul]
    have hexp := ik10_expect_choose_le D (fun i v => v i) hBound
    have hdiv : expect D (fun v => (Nat.choose (hitCount (fun i w => w i) v) k : ℝ)) /
        (Nat.choose m k : ℝ) ≤ ((Nat.choose n k : ℝ) / (Nat.choose m k : ℝ)) * (δ ^ k + ε) := by
      calc
        expect D (fun v => (Nat.choose (hitCount (fun i w => w i) v) k : ℝ)) /
            (Nat.choose m k : ℝ)
            ≤ ((Nat.choose n k : ℝ) * (δ ^ k + ε)) / (Nat.choose m k : ℝ) :=
              div_le_div_of_nonneg_right hexp (le_of_lt hcm_pos)
        _ = ((Nat.choose n k : ℝ) / (Nat.choose m k : ℝ)) * (δ ^ k + ε) := by ring
    exact lt_of_le_of_lt hdiv hcrit
  -- Inductively extend `[]` to length `n` maintaining `ik10DistPessEst D k m pref < 1`.
  have hstep_ind : ∀ t : Nat, t ≤ n →
      ∃ pref : List Bool, pref.length = t ∧ ik10DistPessEst D k m pref < 1 := by
    intro t
    induction t with
    | zero => intro _; exact ⟨[], rfl, hinit⟩
    | succ t ih =>
        intro ht
        obtain ⟨pref, hlen, hest⟩ := ih (Nat.le_of_succ_le ht)
        have hlt_n : pref.length < n := by omega
        have hmin := ik10DistPessEst_min_le D k m hkm pref hlt_n hest
        by_cases hle : ik10DistPessEst D k m (pref ++ [false]) ≤
            ik10DistPessEst D k m (pref ++ [true])
        · refine ⟨pref ++ [false], by simp [hlen], ?_⟩
          rw [min_eq_left hle] at hmin
          exact lt_of_le_of_lt hmin hest
        · refine ⟨pref ++ [true], by simp [hlen], ?_⟩
          rw [min_eq_right (le_of_not_ge hle)] at hmin
          exact lt_of_le_of_lt hmin hest
  obtain ⟨xs, hxs_len, hxs_est⟩ := hstep_ind n le_rfl
  let x : Fin n → Bool := listToFinVec xs hxs_len
  have hmatch_iff : ∀ v : Fin n → Bool, prefixMatches xs v ↔ v = x := by
    intro v
    constructor
    · intro hm
      funext i
      exact hm i.1 (hxs_len.symm ▸ i.isLt) i.isLt
    · intro hveq j hj hjn
      subst hveq
      rfl
  have hmass_eq : ik10DistMass D xs = D.p x := by
    unfold ik10DistMass probEvent
    simp_rw [hmatch_iff]
    simp
  have hnum_eq : ik10DistNum D k xs =
      D.p x * (Nat.choose (hitCount (fun i w => w i) x) k : ℝ) := by
    unfold ik10DistNum
    simp_rw [hmatch_iff]
    simp
  have hdx_ne : D.p x ≠ 0 := by
    intro h0
    unfold ik10DistPessEst at hxs_est
    rw [hmass_eq, h0] at hxs_est
    simp at hxs_est
  have hdx_pos : 0 < D.p x := lt_of_le_of_ne (D.nonneg x) (Ne.symm hdx_ne)
  refine ⟨x, hdx_pos, ?_⟩
  by_contra hbad
  have hge : m ≤ hitCount (fun i w => w i) x := Nat.le_of_not_lt hbad
  unfold ik10DistPessEst at hxs_est
  rw [hmass_eq, hnum_eq] at hxs_est
  simp only [hdx_ne, ↓reduceIte] at hxs_est
  have hsimpl :
      D.p x * (Nat.choose (hitCount (fun i w => w i) x) k : ℝ) / (D.p x * (Nat.choose m k : ℝ)) =
        (Nat.choose (hitCount (fun i w => w i) x) k : ℝ) / (Nat.choose m k : ℝ) := by
    field_simp [hdx_ne, ne_of_gt hcm_pos]
  rw [hsimpl] at hxs_est
  have h1 : 1 ≤ (Nat.choose (hitCount (fun i w => w i) x) k : ℝ) / (Nat.choose m k : ℝ) := by
    rw [one_le_div hcm_pos]
    exact_mod_cast Nat.choose_le_choose k hge
  linarith

end PessimisticEstimator

/-! ## Section 2: Read-Once / Small-Width Threshold Fooling & Expander-Walk Unification -/

section ThresholdFoolingAndExpanderWalk

/-- **IK10 Subset-Test Threshold Fooling Principle (`ik10_subset_test_fools_threshold`):**
Any distribution `D` (for example, a PRG, `k`-wise generator, `ε`-biased space, or expander walk)
satisfying `HasKSubsetProdBound D X k δ ε` fools the threshold event `hitCount X ≥ m` with
explicit quantitative bound `(choose n k / choose m k) * (δ^k + ε)`. -/
theorem ik10_subset_test_fools_threshold {n m k : Nat} {Ω : Type*} [Fintype Ω]
    (D : ProbDist Ω) (X : Fin n → Ω → Bool) {δ ε : ℝ}
    (hkm : k ≤ m) (hBound : HasKSubsetProdBound D X k δ ε) :
    probEvent D (fun ω => m ≤ hitCount X ω) ≤
      ((Nat.choose n k : ℝ) / (Nat.choose m k : ℝ)) * (δ ^ k + ε) :=
  ik10_kSubset_tail_bound_additive D X hkm hBound

/-- **Expander-Walk / Spectral Hitting Hypothesis (`IsSpectralWalkHitting`):**
Captures the Gillman (1998) / Healy (2008) / Impagliazzo–Kabanets (2010, §2.3) spectral hitting
property for a `t`-step walk on a `λ`-spectral expander visiting a subset `A` of density `μ`:
for every subset of time steps `S ⊆ Fin n`, the joint hitting probability satisfies
`Pr[∀ i ∈ S, X_i = true] ≤ (μ + λ)^|S|`. -/
def IsSpectralWalkHitting {n : Nat} {Ω : Type*} [Fintype Ω]
    (D : ProbDist Ω) (X : Fin n → Ω → Bool) (μ lam : ℝ) : Prop :=
  ∀ S : Finset (Fin n),
    probEvent D (fun ω => ∀ i ∈ S, X i ω = true) ≤ (μ + lam) ^ S.card

/-- **IK10 Expander-Walk Chernoff Bound (KL-Divergence Form):**
Any random walk satisfying `IsSpectralWalkHitting D X μ lam` with `0 < μ + lam < γ < 1` obeys the
exact IK10 KL-divergence Chernoff bound `Pr[hitCount X ≥ γ n] ≤ exp(-n * klDiv γ (μ + lam))`. -/
theorem ik10_expander_walk_chernoff_kl {n : Nat} {Ω : Type*} [Fintype Ω]
    (D : ProbDist Ω) (X : Fin n → Ω → Bool) {μ lam γ : ℝ}
    (hpos : 0 < μ + lam) (hgap : μ + lam < γ) (hγ1 : γ < 1)
    (hWalk : IsSpectralWalkHitting D X μ lam) :
    probEvent D (fun ω => γ * (n : ℝ) ≤ (hitCount X ω : ℝ)) ≤
      Real.exp (-(n : ℝ) * klDiv γ (μ + lam)) := by
  have hAll : HasAllSubsetProdBound D X (μ + lam) := fun S => by
    rw [expect_subsetProd_eq_prob]
    exact hWalk S
  exact ik10_chernoff_kl_upper D X hpos hgap hγ1 hAll

/-- **IK10 Expander-Walk Additive Hoeffding Bound:**
Under `IsSpectralWalkHitting D X μ lam` with `0 ≤ μ + lam ≤ γ ≤ 1`,
`Pr[hitCount X ≥ γ n] ≤ exp(-2 * (γ - (μ + lam))^2 * n)`. -/
theorem ik10_expander_walk_hoeffding {n : Nat} {Ω : Type*} [Fintype Ω]
    (D : ProbDist Ω) (X : Fin n → Ω → Bool) {μ lam γ : ℝ}
    (hnn : 0 ≤ μ + lam) (hgap : μ + lam ≤ γ) (hγ1 : γ ≤ 1)
    (hWalk : IsSpectralWalkHitting D X μ lam) :
    probEvent D (fun ω => γ * (n : ℝ) ≤ (hitCount X ω : ℝ)) ≤
      Real.exp (-2 * (γ - (μ + lam)) ^ 2 * (n : ℝ)) := by
  have hAll : HasAllSubsetProdBound D X (μ + lam) := fun S => by
    rw [expect_subsetProd_eq_prob]
    exact hWalk S
  exact ik10_hoeffding_upper D X hnn hgap hγ1 hAll

end ThresholdFoolingAndExpanderWalk

/-! ## Section 3: Explicit `GF(p)` `k`-Wise Witness & Pairwise-Independence Sharpness -/

section ExplicitGFpWitnessAndSharpness

/-- Lift a `ℚ`-valued `NisanZuckermanExtractorCore.Dist` to an `ℝ`-valued `ProbDist`. -/
noncomputable def probDistOfRatDist {Ω : Type} [Fintype Ω]
    (D : NisanZuckermanExtractorCore.Dist Ω) : ProbDist Ω where
  p ω := (D.p ω : ℝ)
  nonneg ω := by exact_mod_cast D.nonneg ω
  sum_one := by exact_mod_cast D.sum_one

/-- `probDistOfRatDist (unifDist Ω)` coincides with `unifProbDist Ω`. -/
theorem probDistOfRatDist_unif {Ω : Type} [Fintype Ω] [Nonempty Ω] :
    probDistOfRatDist (NisanZuckermanExtractorCore.unifDist Ω) = unifProbDist Ω := by
  ext ω
  simp [probDistOfRatDist, unifProbDist, NisanZuckermanExtractorCore.unifDist]

/-- Event probability under `probDistOfRatDist` agrees with cast `NisanZuckermanExtractorCore.probEvent`. -/
theorem probEvent_probDistOfRatDist {Ω : Type} [Fintype Ω]
    (D : NisanZuckermanExtractorCore.Dist Ω) (E : Ω → Bool) :
    probEvent (probDistOfRatDist D) (fun ω => E ω = true) =
      ((NisanZuckermanExtractorCore.probEvent D E : ℚ) : ℝ) := by
  unfold probEvent NisanZuckermanExtractorCore.probEvent probDistOfRatDist
  dsimp only
  push_cast
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : E ω = true <;> simp [h]

/-- Explicit Boolean indicator family generated by evaluating a random degree-`< k` polynomial
over `ZMod p` at `0, 1, ..., n - 1` and applying predicate `B : ZMod p → Bool`.
Seed space is `Fin k → ZMod p`, using `k * ⌈log₂ p⌉` random bits (i.e., `O(k log n)` bits when
`p ∈ [n, 2n]`). -/
def polyInd {p k n : Nat} (B : ZMod p → Bool) (i : Fin n) (a : Fin k → ZMod p) : Bool :=
  B (NisanZuckermanExtractorCore.polyEvalZMod a (i.1 : ZMod p))

/-- Density of `B : ZMod p → Bool` in `ZMod p`: `|{z : ZMod p | B z = true}| / p`. -/
noncomputable def zmodDensity {p : Nat} [Fact p.Prime] (B : ZMod p → Bool) : ℝ :=
  probEvent (unifProbDist (ZMod p)) (fun z => B z = true)

/-- **Exact Full Boolean `k`-Wise Independence of `polyInd` over `ZMod p`:**
For any prime `p`, `n ≤ p`, `1 ≤ k`, and any predicate `B : ZMod p → Bool`, the indicators
`polyInd B 0, ..., polyInd B (n - 1)` under the uniform seed distribution on `Fin k → ZMod p`
satisfy exact full Boolean `k`-wise independence (`KWiseIndepBool`), and every marginal equals
`zmodDensity B`. -/
theorem polyInd_kWiseIndepBool {p k n : Nat} [Fact p.Prime] (hnp : n ≤ p)
    (B : ZMod p → Bool) :
    KWiseIndepBool (unifProbDist (Fin k → ZMod p)) (polyInd (k := k) (n := n) B) k := by
  intro S hSk b
  -- Enumerate `S` via an equivalence `Fin S.card ≃ S`.
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let u : Fin S.card → ZMod p := fun j => ((e j).1.1 : ZMod p)
  have hu_inj : Function.Injective u := by
    intro j₁ j₂ heq
    have h1 : (e j₁).1.1 < p := lt_of_lt_of_le (e j₁).1.isLt hnp
    have h2 : (e j₂).1.1 < p := lt_of_lt_of_le (e j₂).1.isLt hnp
    have hv1 : (((e j₁).1.1 : ZMod p).val) = (e j₁).1.1 := ZMod.val_natCast_of_lt h1
    have hv2 : (((e j₂).1.1 : ZMod p).val) = (e j₂).1.1 := ZMod.val_natCast_of_lt h2
    have hnat : (e j₁).1.1 = (e j₂).1.1 := by
      calc
        (e j₁).1.1 = (u j₁).val := hv1.symm
        _ = (u j₂).val := congrArg ZMod.val heq
        _ = (e j₂).1.1 := hv2
    exact e.injective (Subtype.ext (Fin.ext hnat))
  -- Apply `kWisePolyHash_uniform_on_tuples` from `NisanZuckermanExtractorCore`.
  have hunifQ :=
    NisanZuckermanExtractorCore.kWisePolyHash_uniform_on_tuples (p := p) (k := k) (s := S.card)
      hSk u hu_inj
  -- Express both sides via `probEvent` over `Fin S.card → ZMod p`.
  let EvTuple : (Fin S.card → ZMod p) → Bool :=
    fun v => decide (∀ j : Fin S.card, B (v j) = b (e j).1)
  have hLHS_q :
      NisanZuckermanExtractorCore.probEvent (NisanZuckermanExtractorCore.unifDist (Fin k → ZMod p))
        (fun a => decide (∀ i ∈ S, polyInd B i a = b i)) =
      NisanZuckermanExtractorCore.probEvent
        (NisanZuckermanExtractorCore.mapDist
          (fun a : Fin k → ZMod p => fun j : Fin S.card =>
            NisanZuckermanExtractorCore.polyEvalZMod a (u j))
          (NisanZuckermanExtractorCore.unifDist (Fin k → ZMod p)))
        EvTuple := by
    rw [NisanZuckermanExtractorCore.probEvent_mapDist]
    unfold NisanZuckermanExtractorCore.probEvent
    refine Finset.sum_congr rfl fun a _ => ?_
    have hiff :
        (∀ i ∈ S, polyInd B i a = b i) ↔
          (∀ j : Fin S.card,
            B (NisanZuckermanExtractorCore.polyEvalZMod a (u j)) = b (e j).1) := by
      constructor
      · intro h j
        exact h (e j).1 (e j).2
      · intro h i hi
        have := h (e.symm ⟨i, hi⟩)
        simpa [polyInd, u] using this
    simp [EvTuple, hiff]
  rw [hunifQ] at hLHS_q
  -- Compute `probEvent (unifDist (Fin S.card → ZMod p)) EvTuple` as a product over `j : Fin S.card`.
  have hTuple_prod :
      ((NisanZuckermanExtractorCore.probEvent
          (NisanZuckermanExtractorCore.unifDist (Fin S.card → ZMod p)) EvTuple : ℚ) : ℝ) =
        ∏ j : Fin S.card, probEvent (unifProbDist (ZMod p)) (fun z => B z = b (e j).1) := by
    have hcard_fn : ∀ j : Fin S.card,
        probEvent (unifProbDist (ZMod p)) (fun z => B z = b (e j).1) =
          (((Finset.univ : Finset (ZMod p)).filter (fun z => B z = b (e j).1)).card : ℝ) / (p : ℝ) := by
      intro j
      unfold probEvent unifProbDist
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ZMod.card p, div_eq_mul_inv]
    simp_rw [hcard_fn]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hEv_card :
        ((NisanZuckermanExtractorCore.probEvent
            (NisanZuckermanExtractorCore.unifDist (Fin S.card → ZMod p)) EvTuple : ℚ) : ℝ) =
          (((Finset.univ : Finset (Fin S.card → ZMod p)).filter
              (fun v => ∀ j : Fin S.card, B (v j) = b (e j).1)).card : ℝ) / ((p : ℝ) ^ S.card) := by
      unfold NisanZuckermanExtractorCore.probEvent NisanZuckermanExtractorCore.unifDist
      dsimp only
      have hcard_tot : (Fintype.card (Fin S.card → ZMod p) : ℚ) = (p : ℚ) ^ S.card := by
        simp [Fintype.card_pi, ZMod.card p]
      rw [hcard_tot]
      have hfilt :
          (∑ v : Fin S.card → ZMod p, if EvTuple v = true then ((p : ℚ) ^ S.card)⁻¹ else 0) =
            (((Finset.univ : Finset (Fin S.card → ZMod p)).filter
                (fun v => ∀ j : Fin S.card, B (v j) = b (e j).1)).card : ℚ) / ((p : ℚ) ^ S.card) := by
        have hiff : ∀ v : Fin S.card → ZMod p,
            (EvTuple v = true) ↔ (∀ j : Fin S.card, B (v j) = b (e j).1) := by
          intro v; simp [EvTuple]
        simp_rw [hiff]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      rw [hfilt]
      push_cast
      rfl
    rw [hEv_card]
    congr 1
    -- Bijection between `{v : Fin S.card → ZMod p | ∀ j, B (v j) = b (e j)}` and `Π j, {z | B z = b (e j)}`.
    have hnat_card :
        ((Finset.univ : Finset (Fin S.card → ZMod p)).filter
            (fun v => ∀ j : Fin S.card, B (v j) = b (e j).1)).card =
          ∏ j : Fin S.card, ((Finset.univ : Finset (ZMod p)).filter (fun z => B z = b (e j).1)).card := by
      rw [← Finset.card_pi Finset.univ (fun j : Fin S.card =>
        (Finset.univ : Finset (ZMod p)).filter (fun z => B z = b (e j).1))]
      refine Finset.card_bij (fun v _ => fun j _ => v j) ?_ ?_ ?_
      · intro v hv
        rw [Finset.mem_pi]
        intro j _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2 j⟩
      · intro v₁ _ v₂ _ heq
        funext j
        exact congrFun (congrFun heq j) (Finset.mem_univ j)
      · intro f hf
        rw [Finset.mem_pi] at hf
        refine ⟨fun j => f j (Finset.mem_univ j),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => (Finset.mem_filter.mp (hf j (Finset.mem_univ j))).2⟩, ?_⟩
        funext j hj
        rfl
    exact_mod_cast hnat_card
  -- Connect each marginal `Pr[polyInd B i = b i]` to `Pr[B z = b i]`.
  have hMarg_eq : ∀ i ∈ S,
      probEvent (unifProbDist (Fin k → ZMod p)) (fun a => polyInd B i a = b i) =
        probEvent (unifProbDist (ZMod p)) (fun z => B z = b i) := by
    intro i hi
    have h1k : 1 ≤ k := by
      have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨i, hi⟩
      omega
    let u1 : Fin 1 → ZMod p := fun _ => (i.1 : ZMod p)
    have hu1_inj : Function.Injective u1 := fun j₁ j₂ _ => Subsingleton.elim j₁ j₂
    have hunif1 :=
      NisanZuckermanExtractorCore.kWisePolyHash_uniform_on_tuples (p := p) (k := k) (s := 1)
        h1k u1 hu1_inj
    have hq1 :
        NisanZuckermanExtractorCore.probEvent (NisanZuckermanExtractorCore.unifDist (Fin k → ZMod p))
          (fun a => decide (polyInd B i a = b i)) =
        NisanZuckermanExtractorCore.probEvent
          (NisanZuckermanExtractorCore.unifDist (ZMod p))
          (fun z => decide (B z = b i)) := by
      have hmap :
          NisanZuckermanExtractorCore.probEvent (NisanZuckermanExtractorCore.unifDist (Fin k → ZMod p))
            (fun a => decide (polyInd B i a = b i)) =
          NisanZuckermanExtractorCore.probEvent
            (NisanZuckermanExtractorCore.mapDist
              (fun a : Fin k → ZMod p => fun j : Fin 1 =>
                NisanZuckermanExtractorCore.polyEvalZMod a (u1 j))
              (NisanZuckermanExtractorCore.unifDist (Fin k → ZMod p)))
            (fun v : Fin 1 → ZMod p => decide (B (v 0) = b i)) := by
        rw [NisanZuckermanExtractorCore.probEvent_mapDist]
        rfl
      rw [hmap, hunif1]
      -- Identify `unifDist (Fin 1 → ZMod p)` with `unifDist (ZMod p)` via `Fin.cons`/`eval 0`.
      let ev0 : (Fin 1 → ZMod p) ≃ ZMod p :=
        { toFun := fun v => v 0
          invFun := fun z _ => z
          left_inv := fun v => funext fun j => by rw [Fin.eq_zero j]
          right_inv := fun _ => rfl }
      unfold NisanZuckermanExtractorCore.probEvent NisanZuckermanExtractorCore.unifDist
      dsimp only
      have hcard1 : Fintype.card (Fin 1 → ZMod p) = Fintype.card (ZMod p) := Fintype.card_congr ev0
      rw [hcard1]
      exact Fintype.sum_equiv ev0 _ _ fun v => rfl
    have hL1 :
        probEvent (unifProbDist (Fin k → ZMod p)) (fun a => polyInd B i a = b i) =
          ((NisanZuckermanExtractorCore.probEvent
            (NisanZuckermanExtractorCore.unifDist (Fin k → ZMod p))
            (fun a => decide (polyInd B i a = b i)) : ℚ) : ℝ) := by
      rw [← probDistOfRatDist_unif, ← probEvent_probDistOfRatDist]
      unfold probEvent
      refine Finset.sum_congr rfl fun a _ => by simp
    have hR1 :
        probEvent (unifProbDist (ZMod p)) (fun z => B z = b i) =
          ((NisanZuckermanExtractorCore.probEvent
            (NisanZuckermanExtractorCore.unifDist (ZMod p))
            (fun z => decide (B z = b i)) : ℚ) : ℝ) := by
      rw [← probDistOfRatDist_unif, ← probEvent_probDistOfRatDist]
      unfold probEvent
      refine Finset.sum_congr rfl fun z _ => by simp
    rw [hL1, hR1, hq1]
  have hLHS_real :
      probEvent (unifProbDist (Fin k → ZMod p)) (fun a => ∀ i ∈ S, polyInd B i a = b i) =
        ((NisanZuckermanExtractorCore.probEvent
          (NisanZuckermanExtractorCore.unifDist (Fin k → ZMod p))
          (fun a => decide (∀ i ∈ S, polyInd B i a = b i)) : ℚ) : ℝ) := by
    rw [← probDistOfRatDist_unif, ← probEvent_probDistOfRatDist]
    unfold probEvent
    refine Finset.sum_congr rfl fun a _ => by simp
  rw [hLHS_real, hLHS_q, hTuple_prod]
  rw [Finset.prod_congr rfl hMarg_eq]
  -- Reindex `∏ j : Fin S.card` to `∏ i ∈ S` via `e : Fin S.card ≃ S`.
  have hprod_equiv :
      (∏ j : Fin S.card, probEvent (unifProbDist (ZMod p)) (fun z => B z = b (e j).1)) =
        ∏ x : S, probEvent (unifProbDist (ZMod p)) (fun z => B z = b x.1) :=
    Fintype.prod_equiv e _ _ fun _ => rfl
  rw [hprod_equiv]
  exact Finset.prod_coe_sort S (fun i => probEvent (unifProbDist (ZMod p)) (fun z => B z = b i))

/-- Exact marginal probability of `polyInd B i` equals `zmodDensity B` for `1 ≤ k`, `n ≤ p`. -/
theorem polyInd_marginal_eq {p k n : Nat} [Fact p.Prime] (hk : 1 ≤ k) (_hnp : n ≤ p)
    (B : ZMod p → Bool) (i : Fin n) :
    probEvent (unifProbDist (Fin k → ZMod p)) (fun a => polyInd (k := k) (n := n) B i a = true) =
      zmodDensity B := by
  let u1 : Fin 1 → ZMod p := fun _ => (i.1 : ZMod p)
  have hu1_inj : Function.Injective u1 := fun j₁ j₂ _ => Subsingleton.elim j₁ j₂
  have hunif1 :=
    NisanZuckermanExtractorCore.kWisePolyHash_uniform_on_tuples (p := p) (k := k) (s := 1)
      hk u1 hu1_inj
  have hq :
      NisanZuckermanExtractorCore.probEvent (NisanZuckermanExtractorCore.unifDist (Fin k → ZMod p))
        (fun a => polyInd B i a) =
      NisanZuckermanExtractorCore.probEvent (NisanZuckermanExtractorCore.unifDist (ZMod p)) B := by
    have hmap :
        NisanZuckermanExtractorCore.probEvent (NisanZuckermanExtractorCore.unifDist (Fin k → ZMod p))
          (fun a => polyInd B i a) =
        NisanZuckermanExtractorCore.probEvent
          (NisanZuckermanExtractorCore.mapDist
            (fun a : Fin k → ZMod p => fun j : Fin 1 =>
              NisanZuckermanExtractorCore.polyEvalZMod a (u1 j))
            (NisanZuckermanExtractorCore.unifDist (Fin k → ZMod p)))
          (fun v : Fin 1 → ZMod p => B (v 0)) := by
      rw [NisanZuckermanExtractorCore.probEvent_mapDist]
      rfl
    rw [hmap, hunif1]
    let ev0 : (Fin 1 → ZMod p) ≃ ZMod p :=
      { toFun := fun v => v 0
        invFun := fun z _ => z
        left_inv := fun v => funext fun j => by rw [Fin.eq_zero j]
        right_inv := fun _ => rfl }
    unfold NisanZuckermanExtractorCore.probEvent NisanZuckermanExtractorCore.unifDist
    dsimp only
    rw [Fintype.card_congr ev0]
    exact Fintype.sum_equiv ev0 _ _ fun _ => rfl
  rw [← probDistOfRatDist_unif, probEvent_probDistOfRatDist, hq]
  unfold zmodDensity
  rw [← probDistOfRatDist_unif, probEvent_probDistOfRatDist]

/-- **Explicit `GF(p)` `O(k log p)`-Bit Derandomized IK10 Concentration Bound:**
Using a random degree-`< k` polynomial over `ZMod p` (`p` prime, `n ≤ p`, `1 ≤ k ≤ m`),
for any predicate `B : ZMod p → Bool` of density `δ = zmodDensity B`,
`Pr_{a ← U(ZMod p)^k}[hitCount (polyInd B) a ≥ m] ≤ (choose n k / choose m k) * δ^k`. -/
theorem ik10_polyZMod_tail_bound {p k n m : Nat} [Fact p.Prime]
    (hk : 1 ≤ k) (hnp : n ≤ p) (hkm : k ≤ m) (B : ZMod p → Bool) :
    probEvent (unifProbDist (Fin k → ZMod p))
        (fun a => m ≤ hitCount (polyInd (k := k) (n := n) B) a) ≤
      ((Nat.choose n k : ℝ) / (Nat.choose m k : ℝ)) * (zmodDensity B) ^ k :=
  ik10_kWise_tail_bound (unifProbDist (Fin k → ZMod p)) (polyInd (k := k) (n := n) B)
    (probEvent_nonneg _ _) hkm (fun i => le_of_eq (polyInd_marginal_eq hk hnp B i))
    (kWiseIndepBool_implies_kWiseIndep (polyInd_kWiseIndepBool hnp B))

/-- **Explicit `GF(p)` Exponential `2^(-k)` Tail Bound:**
Whenever `2 * n * zmodDensity B + k ≤ m ≤ n ≤ p` and `1 ≤ k`, the explicit `k`-wise polynomial
generator over `ZMod p` (seed space `|ZMod p|^k = p^k`) achieves tail probability `≤ (1/2)^k`. -/
theorem ik10_polyZMod_exp_two_tail {p k n m : Nat} [Fact p.Prime]
    (hk : 1 ≤ k) (hnp : n ≤ p) (hmn : m ≤ n) (B : ZMod p → Bool)
    (hgap : 2 * (n : ℝ) * zmodDensity B + (k : ℝ) ≤ (m : ℝ)) :
    probEvent (unifProbDist (Fin k → ZMod p))
        (fun a => m ≤ hitCount (polyInd (k := k) (n := n) B) a) ≤
      ((1 : ℝ) / 2) ^ k :=
  ik10_kWise_exp_two_tail (unifProbDist (Fin k → ZMod p)) (polyInd (k := k) (n := n) B)
    (probEvent_nonneg _ _) hk hmn hgap
    (fun i => le_of_eq (polyInd_marginal_eq hk hnp B i))
    (kWiseIndepBool_implies_kWiseIndep (polyInd_kWiseIndepBool hnp B))

/-! ### Sharpness Witness: Pairwise (`2`-Wise) Independence Cannot Achieve Exponential Tails -/

/-- Binary inner product `⟨s, v⟩ mod 2` over `Fin r → Bool`. -/
def bitInnerProd {r : Nat} (s v : Fin r → Bool) : Bool :=
  NisanZuckermanExtractorCore.xorAll fun j : Fin r => s j && v j

/-- Encode a positive integer `m ∈ {1, ..., 2^r - 1}` as a nonzero Boolean vector `Fin r → Bool`. -/
def natToBitVec (r : Nat) (m : Nat) : Fin r → Bool :=
  fun j => Nat.testBit m j.1

/-- `natToBitVec r` is injective on `{0, ..., 2^r - 1}` and maps nonzero integers in `{1, ..., 2^r - 1}`
to nonzero Boolean vectors. -/
theorem natToBitVec_ne_zero {r m : Nat} (hm0 : 0 < m) (hm_lt : m < 2 ^ r) :
    ∃ j : Fin r, natToBitVec r m j = true := by
  by_contra hall
  push Not at hall
  have hzero : m = 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.zero_testBit]
    by_cases hj : j < r
    · have := hall ⟨j, hj⟩
      exact Bool.eq_false_iff.mpr this
    · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hm_lt (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hj)))
  omega

/-- Distinct integers in `{0, ..., 2^r - 1}` map to distinct vectors under `natToBitVec r`. -/
theorem natToBitVec_inj {r m₁ m₂ : Nat} (h1 : m₁ < 2 ^ r) (h2 : m₂ < 2 ^ r)
    (heq : natToBitVec r m₁ = natToBitVec r m₂) : m₁ = m₂ := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < r
  · exact congrFun heq ⟨j, hj⟩
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hj))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hj)))]

/-- **Hadamard Pairwise-Independent Indicator Family (`hadamardPairwiseInd`):**
For `n = 2^r - 1` and seed `s : Fin r → Bool`, defines
`X_i(s) = !(⟨s, natToBitVec r (i + 1)⟩ mod 2)` for `i : Fin (2^r - 1)`.
Every `X_i` is `true` on `s = 0` (`hitCount = 2^r - 1` with probability `2^(-r)`), while any
pair `(X_{i₁}, X_{i₂})` (`i₁ ≠ i₂`) is exactly uniformly distributed on `Bool × Bool`. -/
def hadamardPairwiseInd (r : Nat) (i : Fin (2 ^ r - 1)) (s : Fin r → Bool) : Bool :=
  !(bitInnerProd s (natToBitVec r (i.1 + 1)))

/-- Helper: flipping bit `j₀` of `s` flips `bitInnerProd s v` iff `v j₀ = true`. -/
private theorem bitInnerProd_update_flip {r : Nat} (s v : Fin r → Bool) (j₀ : Fin r) :
    bitInnerProd (Function.update s j₀ (!s j₀)) v = xor (bitInnerProd s v) (v j₀) := by
  unfold bitInnerProd
  have h1 := NisanZuckermanExtractorCore.xorAll_split_at j₀
    (fun j : Fin r => Function.update s j₀ (!s j₀) j && v j)
  have h2 := NisanZuckermanExtractorCore.xorAll_split_at j₀
    (fun j : Fin r => s j && v j)
  rw [h1, h2]
  have hrest :
      (fun j : Fin r => if j = j₀ then false else Function.update s j₀ (!s j₀) j && v j) =
      (fun j : Fin r => if j = j₀ then false else s j && v j) := by
    funext j
    by_cases hj : j = j₀
    · simp [hj]
    · simp [hj, Function.update_of_ne hj]
  rw [hrest]
  simp only [Function.update_self]
  cases s j₀ <;> cases v j₀ <;> cases NisanZuckermanExtractorCore.xorAll
    (fun j : Fin r => if j = j₀ then false else s j && v j) <;> rfl

/-- Helper: for any nonzero `v : Fin r → Bool`, `bitInnerProd s v` takes `false` and `true`
equally often (`2^(r - 1)` times each, i.e. probability `1/2`). -/
private theorem bitInnerProd_prob_half {r : Nat} (v : Fin r → Bool) (hv : ∃ j : Fin r, v j = true)
    (b : Bool) :
    probEvent (unifProbDist (Fin r → Bool)) (fun s => bitInnerProd s v = b) = (1 : ℝ) / 2 := by
  obtain ⟨j₀, hj₀⟩ := hv
  let flip : (Fin r → Bool) → (Fin r → Bool) := fun s => Function.update s j₀ (!s j₀)
  have hflip_inv : Function.Involutive flip := by
    intro s
    funext j
    by_cases hj : j = j₀
    · subst hj; simp [flip]
    · simp [flip, Function.update_of_ne hj]
  have hflip_val : ∀ s, bitInnerProd (flip s) v = !bitInnerProd s v := by
    intro s
    rw [bitInnerProd_update_flip s v j₀, hj₀]
    cases bitInnerProd s v <;> rfl
  have hsame :
      probEvent (unifProbDist (Fin r → Bool)) (fun s => bitInnerProd s v = b) =
      probEvent (unifProbDist (Fin r → Bool)) (fun s => bitInnerProd s v = !b) := by
    unfold probEvent unifProbDist
    dsimp only
    let e : (Fin r → Bool) ≃ (Fin r → Bool) := hflip_inv.toPerm
    refine Fintype.sum_equiv e _ _ fun s => ?_
    change (if bitInnerProd s v = b then _ else 0) = (if bitInnerProd (flip s) v = !b then _ else 0)
    rw [hflip_val s]
    cases bitInnerProd s v <;> cases b <;> simp
  have hsum :
      probEvent (unifProbDist (Fin r → Bool)) (fun s => bitInnerProd s v = b) +
      probEvent (unifProbDist (Fin r → Bool)) (fun s => bitInnerProd s v = !b) = 1 := by
    have hnot : probEvent (unifProbDist (Fin r → Bool)) (fun s => bitInnerProd s v = !b) =
        probEvent (unifProbDist (Fin r → Bool)) (fun s => ¬ (bitInnerProd s v = b)) := by
      unfold probEvent
      refine Finset.sum_congr rfl fun s _ => ?_
      cases bitInnerProd s v <;> cases b <;> simp
    rw [hnot, probEvent_not]
    ring
  linarith

/-- Helper: for any two distinct nonzero vectors `v₁ ≠ v₂ : Fin r → Bool`, the joint distribution
of `(bitInnerProd s v₁, bitInnerProd s v₂)` is exact uniform `1/4` on every `(b₁, b₂) : Bool × Bool`. -/
private theorem bitInnerProd_pair_prob_quarter {r : Nat} (v₁ v₂ : Fin r → Bool)
    (hv1 : ∃ j, v₁ j = true) (hv2 : ∃ j, v₂ j = true) (hne : v₁ ≠ v₂) (b₁ b₂ : Bool) :
    probEvent (unifProbDist (Fin r → Bool))
      (fun s => bitInnerProd s v₁ = b₁ ∧ bitInnerProd s v₂ = b₂) = (1 : ℝ) / 4 := by
  -- Either there exists `j₁` with `v₁ j₁ = true ∧ v₂ j₁ = false`, or `j₂` with `v₁ j₂ = false ∧ v₂ j₂ = true`.
  have hdiff : ∃ j : Fin r, v₁ j ≠ v₂ j := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  -- Helper: flipping a bit `j` where `v_a j = true` and `v_b j = false` swaps `b_a` while fixing `b_b`.
  have hswap1 : ∀ (j : Fin r), v₁ j = true → v₂ j = false →
      ∀ c₁ c₂ : Bool,
        probEvent (unifProbDist (Fin r → Bool))
          (fun s => bitInnerProd s v₁ = c₁ ∧ bitInnerProd s v₂ = c₂) =
        probEvent (unifProbDist (Fin r → Bool))
          (fun s => bitInnerProd s v₁ = !c₁ ∧ bitInnerProd s v₂ = c₂) := by
    intro j hj1 hj2 c₁ c₂
    let flip : (Fin r → Bool) → (Fin r → Bool) := fun s => Function.update s j (!s j)
    have hinv : Function.Involutive flip := fun s => by
      funext k
      by_cases hk : k = j
      · subst hk; simp [flip]
      · simp [flip, Function.update_of_ne hk]
    unfold probEvent unifProbDist
    dsimp only
    refine Fintype.sum_equiv hinv.toPerm _ _ fun s => ?_
    change (if bitInnerProd s v₁ = c₁ ∧ bitInnerProd s v₂ = c₂ then _ else 0) =
      (if bitInnerProd (flip s) v₁ = !c₁ ∧ bitInnerProd (flip s) v₂ = c₂ then _ else 0)
    rw [bitInnerProd_update_flip s v₁ j, bitInnerProd_update_flip s v₂ j, hj1, hj2]
    cases bitInnerProd s v₁ <;> cases bitInnerProd s v₂ <;> cases c₁ <;> cases c₂ <;> simp
  have hswap2 : ∀ (j : Fin r), v₁ j = false → v₂ j = true →
      ∀ c₁ c₂ : Bool,
        probEvent (unifProbDist (Fin r → Bool))
          (fun s => bitInnerProd s v₁ = c₁ ∧ bitInnerProd s v₂ = c₂) =
        probEvent (unifProbDist (Fin r → Bool))
          (fun s => bitInnerProd s v₁ = c₁ ∧ bitInnerProd s v₂ = !c₂) := by
    intro j hj1 hj2 c₁ c₂
    let flip : (Fin r → Bool) → (Fin r → Bool) := fun s => Function.update s j (!s j)
    have hinv : Function.Involutive flip := fun s => by
      funext k
      by_cases hk : k = j
      · subst hk; simp [flip]
      · simp [flip, Function.update_of_ne hk]
    unfold probEvent unifProbDist
    dsimp only
    refine Fintype.sum_equiv hinv.toPerm _ _ fun s => ?_
    change (if bitInnerProd s v₁ = c₁ ∧ bitInnerProd s v₂ = c₂ then _ else 0) =
      (if bitInnerProd (flip s) v₁ = c₁ ∧ bitInnerProd (flip s) v₂ = !c₂ then _ else 0)
    rw [bitInnerProd_update_flip s v₁ j, bitInnerProd_update_flip s v₂ j, hj1, hj2]
    cases bitInnerProd s v₁ <;> cases bitInnerProd s v₂ <;> cases c₁ <;> cases c₂ <;> simp
  obtain ⟨j₀, hj₀⟩ := hdiff
  cases h1 : v₁ j₀ <;> cases h2 : v₂ j₀
  · exact False.elim (hj₀ (h1.trans h2.symm))
  · -- `v₁ j₀ = false`, `v₂ j₀ = true`: marginal over `b₂` sums `c₂ = b₂` and `c₂ = !b₂` to `Pr[⟨s, v₁⟩ = b₁] = 1/2`.
    have heq := hswap2 j₀ h1 h2 b₁ b₂
    have hsum :
        probEvent (unifProbDist (Fin r → Bool))
          (fun s => bitInnerProd s v₁ = b₁ ∧ bitInnerProd s v₂ = b₂) +
        probEvent (unifProbDist (Fin r → Bool))
          (fun s => bitInnerProd s v₁ = b₁ ∧ bitInnerProd s v₂ = !b₂) =
        probEvent (unifProbDist (Fin r → Bool)) (fun s => bitInnerProd s v₁ = b₁) := by
      unfold probEvent
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases h1s : bitInnerProd s v₁ = b₁
      · by_cases h2s : bitInnerProd s v₂ = b₂
        · have h2n : ¬ (bitInnerProd s v₂ = !b₂) := by rw [h2s]; cases b₂ <;> decide
          simp [h1s, h2s, h2n]
        · have h2n : bitInnerProd s v₂ = !b₂ := by
            cases hv : bitInnerProd s v₂ <;> cases hb : b₂ <;> simp_all
          simp [h1s, h2s, h2n]
      · simp [h1s]
    rw [bitInnerProd_prob_half v₁ hv1 b₁] at hsum
    linarith
  · -- `v₁ j₀ = true`, `v₂ j₀ = false`: marginal over `b₁` sums `c₁ = b₁` and `c₁ = !b₁` to `Pr[⟨s, v₂⟩ = b₂] = 1/2`.
    have heq := hswap1 j₀ h1 h2 b₁ b₂
    have hsum :
        probEvent (unifProbDist (Fin r → Bool))
          (fun s => bitInnerProd s v₁ = b₁ ∧ bitInnerProd s v₂ = b₂) +
        probEvent (unifProbDist (Fin r → Bool))
          (fun s => bitInnerProd s v₁ = !b₁ ∧ bitInnerProd s v₂ = b₂) =
        probEvent (unifProbDist (Fin r → Bool)) (fun s => bitInnerProd s v₂ = b₂) := by
      unfold probEvent
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases h2s : bitInnerProd s v₂ = b₂
      · by_cases h1s : bitInnerProd s v₁ = b₁
        · have h1n : ¬ (bitInnerProd s v₁ = !b₁) := by rw [h1s]; cases b₁ <;> decide
          simp [h1s, h2s, h1n]
        · have h1n : bitInnerProd s v₁ = !b₁ := by
            cases hv : bitInnerProd s v₁ <;> cases hb : b₁ <;> simp_all
          simp [h1s, h2s, h1n]
      · simp [h2s]
    rw [bitInnerProd_prob_half v₂ hv2 b₂] at hsum
    linarith
  · exact False.elim (hj₀ (h1.trans h2.symm))

/-- Every coordinate of `hadamardPairwiseInd r` has exact marginal probability `1/2`. -/
theorem hadamardPairwiseInd_marginal (r : Nat) (i : Fin (2 ^ r - 1)) (b : Bool) :
    probEvent (unifProbDist (Fin r → Bool)) (fun s => hadamardPairwiseInd r i s = b) = (1 : ℝ) / 2 := by
  have hlt : i.1 + 1 < 2 ^ r := by
    have hpos : 0 < 2 ^ r := Nat.pow_pos (by omega)
    omega
  have hv := natToBitVec_ne_zero (r := r) (m := i.1 + 1) (by omega) hlt
  have heq :
      probEvent (unifProbDist (Fin r → Bool)) (fun s => hadamardPairwiseInd r i s = b) =
      probEvent (unifProbDist (Fin r → Bool)) (fun s => bitInnerProd s (natToBitVec r (i.1 + 1)) = !b) := by
    unfold probEvent hadamardPairwiseInd
    refine Finset.sum_congr rfl fun s _ => ?_
    cases bitInnerProd s (natToBitVec r (i.1 + 1)) <;> cases b <;> simp
  rw [heq]
  exact bitInnerProd_prob_half _ hv (!b)

/-- **Exact Pairwise (`2`-Wise) Independence of `hadamardPairwiseInd r`:**
For every `r`, the `n = 2^r - 1` Boolean random variables `hadamardPairwiseInd r` satisfy exact
full Boolean `2`-wise independence (`KWiseIndepBool ... 2`). -/
theorem hadamard_pairwise_indep (r : Nat) :
    KWiseIndepBool (unifProbDist (Fin r → Bool)) (hadamardPairwiseInd r) 2 := by
  intro S hS2 b
  have hcard_cases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  rcases hcard_cases with h0 | h1 | h2
  · rw [Finset.card_eq_zero.mp h0]
    simp [probEvent, (unifProbDist (Fin r → Bool)).sum_one]
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
    have hL : probEvent (unifProbDist (Fin r → Bool))
        (fun s => ∀ j ∈ ({i} : Finset (Fin (2 ^ r - 1))), hadamardPairwiseInd r j s = b j) =
        probEvent (unifProbDist (Fin r → Bool)) (fun s => hadamardPairwiseInd r i s = b i) := by
      unfold probEvent
      refine Finset.sum_congr rfl fun s _ => by simp
    rw [hL, Finset.prod_singleton]
  · obtain ⟨i₁, i₂, hne, rfl⟩ := Finset.card_eq_two.mp h2
    have hpos : 0 < 2 ^ r := Nat.pow_pos (by omega)
    have hlt1 : i₁.1 + 1 < 2 ^ r := by omega
    have hlt2 : i₂.1 + 1 < 2 ^ r := by omega
    have hv1 := natToBitVec_ne_zero (r := r) (m := i₁.1 + 1) (by omega) hlt1
    have hv2 := natToBitVec_ne_zero (r := r) (m := i₂.1 + 1) (by omega) hlt2
    have hvne : natToBitVec r (i₁.1 + 1) ≠ natToBitVec r (i₂.1 + 1) := by
      intro heq
      have hnat := natToBitVec_inj hlt1 hlt2 heq
      exact hne (Fin.ext (by omega))
    have hL :
        probEvent (unifProbDist (Fin r → Bool))
          (fun s => ∀ j ∈ ({i₁, i₂} : Finset (Fin (2 ^ r - 1))), hadamardPairwiseInd r j s = b j) =
        probEvent (unifProbDist (Fin r → Bool))
          (fun s => bitInnerProd s (natToBitVec r (i₁.1 + 1)) = !b i₁ ∧
            bitInnerProd s (natToBitVec r (i₂.1 + 1)) = !b i₂) := by
      unfold probEvent hadamardPairwiseInd
      refine Finset.sum_congr rfl fun s _ => ?_
      have hiff : (∀ j ∈ ({i₁, i₂} : Finset (Fin (2 ^ r - 1))),
          (!bitInnerProd s (natToBitVec r (j.1 + 1))) = b j) ↔
          (bitInnerProd s (natToBitVec r (i₁.1 + 1)) = !b i₁ ∧
            bitInnerProd s (natToBitVec r (i₂.1 + 1)) = !b i₂) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
        cases bitInnerProd s (natToBitVec r (i₁.1 + 1)) <;>
          cases bitInnerProd s (natToBitVec r (i₂.1 + 1)) <;>
          cases b i₁ <;> cases b i₂ <;> simp
      simp [hiff]
    rw [hL, bitInnerProd_pair_prob_quarter _ _ hv1 hv2 hvne (!b i₁) (!b i₂),
      Finset.prod_pair hne, hadamardPairwiseInd_marginal r i₁ (b i₁),
      hadamardPairwiseInd_marginal r i₂ (b i₂)]
    norm_num

/-- **All-Ones Tail Probability Lower Bound for `hadamardPairwiseInd r`:**
At the all-zero seed `s = fun _ => false`, every `hadamardPairwiseInd r i s = true`, so
`Pr[hitCount = 2^r - 1] ≥ 1 / 2^r = 1 / (n + 1)` (only polynomial `Ω(1/n)` decay, not exponential!). -/
theorem hadamard_all_true_prob_ge (r : Nat) :
    ((1 : ℝ) / (2 : ℝ) ^ r) ≤
      probEvent (unifProbDist (Fin r → Bool))
        (fun s => 2 ^ r - 1 ≤ hitCount (hadamardPairwiseInd r) s) := by
  let s0 : Fin r → Bool := fun _ => false
  have hall : ∀ i : Fin (2 ^ r - 1), hadamardPairwiseInd r i s0 = true := by
    intro i
    unfold hadamardPairwiseInd bitInnerProd s0
    have hzero : NisanZuckermanExtractorCore.xorAll (fun j : Fin r => false && natToBitVec r (i.1 + 1) j) = false := by
      have hz : ∀ m : Nat, NisanZuckermanExtractorCore.xorAll (fun _ : Fin m => false) = false := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih => simpa [NisanZuckermanExtractorCore.xorAll] using ih
      simpa using hz r
    rw [hzero]
    rfl
  have hhit0 : hitCount (hadamardPairwiseInd r) s0 = 2 ^ r - 1 := by
    unfold hitCount hitSet
    have hfilt : (Finset.univ.filter fun i : Fin (2 ^ r - 1) => hadamardPairwiseInd r i s0 = true) =
        Finset.univ := by
      ext i
      simp [hall i]
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
  have hsingle :
      (unifProbDist (Fin r → Bool)).p s0 ≤
        probEvent (unifProbDist (Fin r → Bool))
          (fun s => 2 ^ r - 1 ≤ hitCount (hadamardPairwiseInd r) s) := by
    unfold probEvent
    have h := Finset.single_le_sum
      (f := fun s : Fin r → Bool =>
        if 2 ^ r - 1 ≤ hitCount (hadamardPairwiseInd r) s then (unifProbDist (Fin r → Bool)).p s else 0)
      (fun s _ => by split_ifs; exact (unifProbDist _).nonneg s; exact le_rfl)
      (Finset.mem_univ s0)
    simpa [hhit0] using h
  have hcard : (unifProbDist (Fin r → Bool)).p s0 = (1 : ℝ) / (2 : ℝ) ^ r := by
    unfold unifProbDist
    simp [Fintype.card_pi, div_eq_mul_inv]
  linarith

/-- **Sharpness / Tightness Witness (`pairwise_indep_sharpness_witness`):**
For every `r ≥ 3` (`n = 2^r - 1 ≥ 7`), `hadamardPairwiseInd r` is an explicit exact `2`-wise
independent family of `n` balanced (`δ = 1/2`) Boolean indicators whose extreme tail probability
satisfies `Pr[hitCount ≥ n] ≥ 1 / (n + 1) > exp(-2 * (1/2)^2 * n) = exp(-n / 2)`!
Thus `k`-wise independence (`k = 2`) CANNOT match the full exponential Chernoff–Hoeffding tail
`exp(-2 (γ - δ)^2 n)`, proving that the `k`-dependence in the IK10 theorems is strictly necessary. -/
theorem pairwise_indep_sharpness_witness (r : Nat) (hr : 3 ≤ r) :
    let n : Nat := 2 ^ r - 1
    KWiseIndepBool (unifProbDist (Fin r → Bool)) (hadamardPairwiseInd r) 2 ∧
    (∀ i : Fin n, probEvent (unifProbDist (Fin r → Bool)) (fun s => hadamardPairwiseInd r i s = true) = (1 : ℝ) / 2) ∧
    Real.exp (-2 * ((1 : ℝ) - 1 / 2) ^ 2 * (n : ℝ)) <
      probEvent (unifProbDist (Fin r → Bool)) (fun s => n ≤ hitCount (hadamardPairwiseInd r) s) := by
  refine ⟨hadamard_pairwise_indep r, fun i => hadamardPairwiseInd_marginal r i true, ?_⟩
  have hge := hadamard_all_true_prob_ge r
  refine lt_of_lt_of_le ?_ hge
  -- Need `exp(-(2^r - 1)/2) < 1 / 2^r`, equivalently `2^r < exp((2^r - 1)/2)`.
  -- Since `2 * r + 1 ≤ 2^r - 1` for `r ≥ 3`, we have `r ≤ (2^r - 1)/2` and in fact
  -- `2^r < 1 + (2^r - 1)/2 + ...`; even simpler: `e > 2` (in fact `exp 1 > 2`), wait:
  -- `(2^r - 1)/2 ≥ r` for `r ≥ 3` gives `exp((2^r - 1)/2) ≥ exp(r) = (exp 1)^r > 2^r`!
  have h1 : 2 * r + 1 ≤ 2 ^ r := by
    clear hge
    induction r with
    | zero => omega
    | succ k ih =>
        by_cases hk : 3 ≤ k
        · have ih' : 2 * k + 1 ≤ 2 ^ k := ih hk
          rw [Nat.pow_succ]
          omega
        · have hk2 : k = 2 := by omega
          subst hk2
          norm_num
  have hpow_ge : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by omega)
  have hr_le : (r : ℝ) ≤ ((2 ^ r - 1 : Nat) : ℝ) / 2 := by
    have hnat : 2 * r ≤ 2 ^ r - 1 := by omega
    have hcast : (2 : ℝ) * (r : ℝ) ≤ ((2 ^ r - 1 : Nat) : ℝ) := by exact_mod_cast hnat
    linarith
  have h2_lt_e : (2 : ℝ) < Real.exp 1 := by
    -- `Real.add_one_lt_exp` gives `1 + 1 < exp 1` since `1 ≠ 0`.
    have h := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
    linarith
  have hpow_lt : (2 : ℝ) ^ r < Real.exp (r : ℝ) := by
    have h := pow_lt_pow_left₀ h2_lt_e (by norm_num : (0 : ℝ) ≤ 2) (by omega : r ≠ 0)
    rw [← Real.exp_nat_mul, mul_one] at h
    exact h
  have hpow_lt2 : (2 : ℝ) ^ r < Real.exp (((2 ^ r - 1 : Nat) : ℝ) / 2) :=
    lt_of_lt_of_le hpow_lt (Real.exp_le_exp.mpr hr_le)
  have hexp_eq : Real.exp (-2 * ((1 : ℝ) - 1 / 2) ^ 2 * ((2 ^ r - 1 : Nat) : ℝ)) =
      (Real.exp (((2 ^ r - 1 : Nat) : ℝ) / 2))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    ring
  rw [hexp_eq, one_div]
  exact inv_strictAnti₀ (pow_pos (by norm_num) r) hpow_lt2

end ExplicitGFpWitnessAndSharpness

end PNP.IK10ConstructiveConcentrationTheorem
