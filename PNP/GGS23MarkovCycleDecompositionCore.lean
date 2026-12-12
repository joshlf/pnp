/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.BCP83MarkovLogSpaceCore

/-!
# GGS23 Core I: Clocked Streaming Markov Chains, Tensor Amplification, & Return Excursions

This module is the first of four modules formalizing Ofer Grossman, Meghal Gupta, and Mark Sellke,
*"Tight Space Lower Bound for Pseudo-Deterministic Approximate Counting"* (*FOCS 2023*,
`doi:10.1109/FOCS57990.2023.00091`; `arXiv:2304.01438v3`, `doi:10.48550/arXiv.2304.01438`),
using zero external black boxes and zero `MeasureTheory` dependencies.

## Contents

1. **Clocked `StreamingThresholdChain (n : ℕ)` & `BCP83` Unary Restriction Bridges (`Section 1`):**
   - Defines finite-state time-homogeneous Markov chains on `Fin n` with exact `t`-step transition
     laws `stepDist`, Chapman–Kolmogorov composition, and pseudo-deterministic approximate
     thresholding (`SolvesApproxThresholdUpTo`, `SolvesApproxThreshold`).
   - Bridges `BCP83MarkovLogSpaceCore.ProbLogSpaceMachine` directly into `StreamingThresholdChain`
     and compiles any fair-coin `FairCoinStreamingChain n` to a read-only
     `BCP83MarkovLogSpaceCore.InputProbLogSpaceMachine` on unary streams `unaryInput L T` (`T ≤ L`)
     with exact acceptance-probability agreement.
2. **`K = 162` Tensor-Product Amplification (`Section 2`):**
   - Constructs the `K`-fold product chain `tensorChain M K` on `Fin (n ^ K)` with majority accept
     set `majAcceptSet U K`, proving via a pure rational `w = 2` tilt that `(8 / 9) ^ 81 < 10⁻⁴`,
     amplifying `[0, 1/3] ∪ [2/3, 1]` to `[0, 10⁻⁴] ∪ [1 - 10⁻⁴, 1]` while forcing `n ^ 162 ≥ 10¹⁰`
     for every `n ≥ 2`.
3. **First-Return Dynamics, Last-Visit Identity, & Repaired `Lemma 3.1` (`Section 3`):**
   - Defines `firstHit`, `retProb`, `noHit`, `hitWithin`, and `avoidHit` purely via finite sums.
   - Proves the exact last-visit identity `∑_{k ≤ R} stepDist M u k v * noHit M v (R - k) v =
     hitWithin M v R u ≤ 1` by induction, establishing the `n / W` average non-return bound without
     path-space measures.
   - Proves repaired `Lemma 3.1` (`ggs23_lemma_3_1`) via two nested Markov steps (`0.8` / `0.9`
     and `0.6` / `0.9` with `n ≥ 1000`), together with an explicit counterexample refuting the
     paper's printed `0.85` Markov threshold (`ggs23_lemma_3_1_paper_threshold_refuted`).
4. **Special/Typical Return Split, Excursion Renewal Inequality, & Repaired `Lemma 3.2` (`Section 4`):**
   - Splits `retProb M v` on `[1, n¹⁸]` into special cycles of mode length `m_v ∈ [1, 10n]` with
     mass `q_eff = p_small / n²` and typical cycles `typStep`.
   - Proves the exact finite-horizon excursion renewal inequality `stepDist M v s w ≥
     ∑_d excursionMass M n v r d * stepDist M v (s - d) w` and its exact stars-and-bars
     disintegration over typical-step tuples `ℓ : Fin R → Fin (n¹⁸)` and special counts `k`.
   - Proves both the exact `pEv ≥ 99/100` bound (via Bernoulli) and the repaired `n¹⁸` + Chebyshev
     `Bin(n¹⁵, 1/2)` form of `Lemma 3.2` (`ggs23_lemma_3_2_chebyshev`).
-/

set_option autoImplicit false

namespace PNP.GGS23MarkovCycleDecompositionCore

open Finset BigOperators
open PNP.BCP83MarkovLogSpaceCore

/-! ## Section 1: Clocked Streaming Markov Chains & BCP83 Unary Bridges -/

/-- A clocked time-homogeneous finite-state Markov chain on `Fin n`, modeling a streaming
algorithm on unary streams of arbitrary length `t : ℕ`. -/
structure StreamingThresholdChain (n : ℕ) where
  -- Initial state `x_0`.
  start : Fin n
  -- One-step transition probability `trans u v = P[x_{t+1} = v | x_t = u]`.
  trans : Fin n → Fin n → ℝ
  -- Every transition probability is nonnegative.
  trans_nonneg : ∀ u v : Fin n, 0 ≤ trans u v
  -- Transition probabilities out of every state `u` sum to `1`.
  trans_sum_one : ∀ u : Fin n, ∑ v : Fin n, trans u v = 1

/-- Exact `t`-step state distribution `P[x_t = v | x_0 = v₀]` of a `StreamingThresholdChain`. -/
def stepDist {n : ℕ} (M : StreamingThresholdChain n) (v₀ : Fin n) : ℕ → Fin n → ℝ
  | 0, v => if v = v₀ then 1 else 0
  | t + 1, v => ∑ u : Fin n, stepDist M v₀ t u * M.trans u v

/-- Exact `t`-step state distribution starting from `M.start`. -/
def stateDist {n : ℕ} (M : StreamingThresholdChain n) (t : ℕ) (v : Fin n) : ℝ :=
  stepDist M M.start t v

/-- Acceptance probability `P[x_t ∈ U]` of `(M, U)` at stream length `t`. -/
def acceptProb {n : ℕ} (M : StreamingThresholdChain n) (U : Finset (Fin n)) (t : ℕ) : ℝ :=
  ∑ v ∈ U, stateDist M t v

/-- `stepDist M v₀ t v` is nonnegative for all `v₀, t, v`. -/
theorem stepDist_nonneg {n : ℕ} (M : StreamingThresholdChain n) (v₀ : Fin n) :
    ∀ (t : ℕ) (v : Fin n), 0 ≤ stepDist M v₀ t v
  | 0, v => by
      dsimp only [stepDist]
      split_ifs <;> norm_num
  | t + 1, v => by
      dsimp only [stepDist]
      exact Finset.sum_nonneg fun u _ =>
        mul_nonneg (stepDist_nonneg M v₀ t u) (M.trans_nonneg u v)

/-- `stepDist M v₀ t` sums to `1` over all states `v : Fin n`. -/
theorem stepDist_sum_one {n : ℕ} (M : StreamingThresholdChain n) (v₀ : Fin n) :
    ∀ t : ℕ, ∑ v : Fin n, stepDist M v₀ t v = 1
  | 0 => by simp [stepDist]
  | t + 1 => by
      simp only [stepDist]
      rw [Finset.sum_comm]
      calc ∑ u : Fin n, ∑ v : Fin n, stepDist M v₀ t u * M.trans u v
          = ∑ u : Fin n, stepDist M v₀ t u * ∑ v : Fin n, M.trans u v := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.mul_sum]
        _ = ∑ u : Fin n, stepDist M v₀ t u := by
              simp [M.trans_sum_one]
        _ = 1 := stepDist_sum_one M v₀ t

/-- Chapman–Kolmogorov composition: `P^{a + b}(v₀, w) = ∑_u P^a(v₀, u) P^b(u, w)`. -/
theorem stepDist_add {n : ℕ} (M : StreamingThresholdChain n) (v₀ : Fin n) (a : ℕ) :
    ∀ (b : ℕ) (w : Fin n),
      stepDist M v₀ (a + b) w = ∑ u : Fin n, stepDist M v₀ a u * stepDist M u b w
  | 0, w => by
      simp [stepDist]
  | b + 1, w => by
      rw [show a + (b + 1) = (a + b) + 1 by omega]
      simp only [stepDist]
      calc ∑ z : Fin n, stepDist M v₀ (a + b) z * M.trans z w
          = ∑ z : Fin n, (∑ u : Fin n, stepDist M v₀ a u * stepDist M u b z) * M.trans z w := by
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [stepDist_add M v₀ a b z]
        _ = ∑ z : Fin n, ∑ u : Fin n, stepDist M v₀ a u * (stepDist M u b z * M.trans z w) := by
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun u _ => by ring
        _ = ∑ u : Fin n, ∑ z : Fin n, stepDist M v₀ a u * (stepDist M u b z * M.trans z w) := by
              rw [Finset.sum_comm]
        _ = ∑ u : Fin n, stepDist M v₀ a u * ∑ z : Fin n, stepDist M u b z * M.trans z w := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.mul_sum]

/-- Backward one-step unfolding `P^{t + 1}(v₀, w) = ∑_u P(v₀, u) P^t(u, w)`. -/
theorem stepDist_succ_left {n : ℕ} (M : StreamingThresholdChain n) (v₀ : Fin n)
    (t : ℕ) (w : Fin n) :
    stepDist M v₀ (t + 1) w = ∑ u : Fin n, M.trans v₀ u * stepDist M u t w := by
  have h := stepDist_add M v₀ 1 t w
  rw [Nat.add_comm 1 t] at h
  rw [h]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp [stepDist]

/-- `stateDist M t v` is nonnegative. -/
theorem stateDist_nonneg {n : ℕ} (M : StreamingThresholdChain n) (t : ℕ) (v : Fin n) :
    0 ≤ stateDist M t v :=
  stepDist_nonneg M M.start t v

/-- `stateDist M t` sums to `1`. -/
theorem stateDist_sum_one {n : ℕ} (M : StreamingThresholdChain n) (t : ℕ) :
    ∑ v : Fin n, stateDist M t v = 1 :=
  stepDist_sum_one M M.start t

/-- `acceptProb M U t` is nonnegative. -/
theorem acceptProb_nonneg {n : ℕ} (M : StreamingThresholdChain n) (U : Finset (Fin n)) (t : ℕ) :
    0 ≤ acceptProb M U t :=
  Finset.sum_nonneg fun v _ => stateDist_nonneg M t v

/-- Complement law: `acceptProb M U t + acceptProb M Uᶜ t = 1`. -/
theorem acceptProb_add_compl {n : ℕ} (M : StreamingThresholdChain n) (U : Finset (Fin n)) (t : ℕ) :
    acceptProb M U t + acceptProb M Uᶜ t = 1 := by
  unfold acceptProb
  rw [Finset.sum_add_sum_compl, stateDist_sum_one]

/-- `acceptProb M U t ≤ 1`. -/
theorem acceptProb_le_one {n : ℕ} (M : StreamingThresholdChain n) (U : Finset (Fin n)) (t : ℕ) :
    acceptProb M U t ≤ 1 := by
  have h1 := acceptProb_add_compl M U t
  have h2 := acceptProb_nonneg M Uᶜ t
  linarith

/-- Finite-horizon `ε`-pseudo-determinism: for every `t ≤ Tmax`, `P[x_t ∈ U] ∈ [0, ε] ∪ [1-ε, 1]`. -/
def IsPseudoDetChainUpTo {n : ℕ} (M : StreamingThresholdChain n) (U : Finset (Fin n))
    (Tmax : ℕ) (ε : ℝ) : Prop :=
  ∀ t ≤ Tmax, acceptProb M U t ≤ ε ∨ 1 - ε ≤ acceptProb M U t

/-- Unbounded `ε`-pseudo-determinism: `P[x_t ∈ U] ∈ [0, ε] ∪ [1 - ε, 1]` for all `t : ℕ`. -/
def IsPseudoDetChain {n : ℕ} (M : StreamingThresholdChain n) (U : Finset (Fin n))
    (ε : ℝ) : Prop :=
  ∀ t : ℕ, acceptProb M U t ≤ ε ∨ 1 - ε ≤ acceptProb M U t

/-- Finite-horizon `(N, M_thr)`-thresholding up to horizon `Tmax` with error `ε`. -/
def SolvesApproxThresholdUpTo {n : ℕ} (M : StreamingThresholdChain n) (U : Finset (Fin n))
    (N M_thr Tmax : ℕ) (ε : ℝ) : Prop :=
  (∀ t ≤ N, 1 - ε ≤ acceptProb M U t) ∧
  (∀ t, M_thr ≤ t → t ≤ Tmax → acceptProb M U t ≤ ε) ∧
  IsPseudoDetChainUpTo M U Tmax ε

/-- Unbounded `(N, f N)`-solution to the `ε`-pseudo-deterministic approximate threshold problem
(`Definition 3` of GGS23). -/
def SolvesApproxThreshold {n : ℕ} (M : StreamingThresholdChain n) (U : Finset (Fin n))
    (N : ℕ) (f : ℕ → ℕ) (ε : ℝ) : Prop :=
  (∀ t ≤ N, 1 - ε ≤ acceptProb M U t) ∧
  (∀ t, f N ≤ t → acceptProb M U t ≤ ε) ∧
  IsPseudoDetChain M U ε

/-- Every unbounded `(N, f N)`-solution restricts to a finite-horizon solution for any `Tmax`. -/
theorem solvesApproxThreshold_to_upTo {n : ℕ} {M : StreamingThresholdChain n} {U : Finset (Fin n)}
    {N : ℕ} {f : ℕ → ℕ} {ε : ℝ} (h : SolvesApproxThreshold M U N f ε) (Tmax : ℕ) :
    SolvesApproxThresholdUpTo M U N (f N) Tmax ε :=
  ⟨h.1, fun t ht _ => h.2.1 t ht, fun t _ => h.2.2 t⟩

/-- Any chain solving `(N, M_thr)` thresholding with `M_thr ≤ Tmax` and `ε < 1/2` has `2 ≤ n`. -/
theorem solvesApproxThresholdUpTo_two_le_states {n : ℕ} {M : StreamingThresholdChain n}
    {U : Finset (Fin n)} {N M_thr Tmax : ℕ} {ε : ℝ}
    (h : SolvesApproxThresholdUpTo M U N M_thr Tmax ε) (hMT : M_thr ≤ Tmax) (hε : ε < 1 / 2) :
    2 ≤ n := by
  by_contra hlt
  push Not at hlt
  have hpos : 0 < n := Fin.pos M.start
  have hn1 : n = 1 := by omega
  subst hn1
  have hall : ∀ t : ℕ, stateDist M t M.start = 1 := fun t => by
    have hsum := stateDist_sum_one M t
    have huniv : (Finset.univ : Finset (Fin 1)) = {M.start} := by
      ext v
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim v M.start
    rw [huniv, Finset.sum_singleton] at hsum
    exact hsum
  have hconst : ∀ t₁ t₂ : ℕ, acceptProb M U t₁ = acceptProb M U t₂ := fun t₁ t₂ => by
    unfold acceptProb
    refine Finset.sum_congr rfl fun v _ => ?_
    have hv : v = M.start := Subsingleton.elim v M.start
    rw [hv, hall t₁, hall t₂]
  have h0 : 1 - ε ≤ acceptProb M U 0 := h.1 0 (Nat.zero_le N)
  have h1 : acceptProb M U M_thr ≤ ε := h.2.1 M_thr le_rfl hMT
  rw [hconst 0 M_thr] at h0
  linarith

/-- Embed any `BCP83MarkovLogSpaceCore.ProbLogSpaceMachine m` into a `StreamingThresholdChain m`
whose one-step transitions are fair-coin (`1/2`) splits. -/
noncomputable def probLogSpaceMachineToChain {m : ℕ} (M : ProbLogSpaceMachine m) :
    StreamingThresholdChain m where
  start := M.start
  trans u v :=
    (if M.next0 u = v then (1 / 2 : ℝ) else 0) +
    (if M.next1 u = v then (1 / 2 : ℝ) else 0)
  trans_nonneg u v := by
    have h0 : (0 : ℝ) ≤ if M.next0 u = v then 1 / 2 else 0 := by split_ifs <;> norm_num
    have h1 : (0 : ℝ) ≤ if M.next1 u = v then 1 / 2 else 0 := by split_ifs <;> norm_num
    linarith
  trans_sum_one u := by
    rw [Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq, Finset.mem_univ]
    norm_num

/-- Exact step-distribution agreement between `probLogSpaceMachineToChain M` and `reachCount M`. -/
theorem stepDist_probLogSpaceMachineToChain {m : ℕ} (M : ProbLogSpaceMachine m) :
    ∀ (t : ℕ) (s v : Fin m),
      stepDist (probLogSpaceMachineToChain M) s t v = (reachCount M t s v : ℝ) / (2 : ℝ) ^ t
  | 0, s, v => by
      simp only [stepDist, reachCount, pow_zero, div_one]
      by_cases h : v = s
      · subst h; simp
      · have h' : s ≠ v := Ne.symm h
        simp [h, h']
  | t + 1, s, v => by
      rw [stepDist_succ_left]
      have htr : ∀ u : Fin m, (probLogSpaceMachineToChain M).trans s u =
          (if M.next0 s = u then (1 / 2 : ℝ) else 0) +
          (if M.next1 s = u then (1 / 2 : ℝ) else 0) := fun _ => rfl
      simp_rw [htr, add_mul]
      rw [Finset.sum_add_distrib]
      have hsum0 : ∑ u : Fin m, (if M.next0 s = u then (1 / 2 : ℝ) else 0) *
          stepDist (probLogSpaceMachineToChain M) u t v =
          (1 / 2 : ℝ) * stepDist (probLogSpaceMachineToChain M) (M.next0 s) t v := by
        rw [Finset.sum_eq_single (M.next0 s)]
        · simp
        · intro u _ hu; simp [hu.symm]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hsum1 : ∑ u : Fin m, (if M.next1 s = u then (1 / 2 : ℝ) else 0) *
          stepDist (probLogSpaceMachineToChain M) u t v =
          (1 / 2 : ℝ) * stepDist (probLogSpaceMachineToChain M) (M.next1 s) t v := by
        rw [Finset.sum_eq_single (M.next1 s)]
        · simp
        · intro u _ hu; simp [hu.symm]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hsum0, hsum1, stepDist_probLogSpaceMachineToChain M t (M.next0 s) v,
        stepDist_probLogSpaceMachineToChain M t (M.next1 s) v]
      simp only [reachCount, Nat.cast_add, pow_succ]
      ring

-- Cast `(2 : ℚ) ^ t` to `(2 : ℝ) ^ t`.
private theorem rat_cast_two_pow : ∀ t : ℕ, (((2 : ℚ) ^ t : ℚ) : ℝ) = (2 : ℝ) ^ t
  | 0 => by simp
  | t + 1 => by
      rw [pow_succ, pow_succ, Rat.cast_mul, rat_cast_two_pow t]
      norm_num

/-- Exact acceptance-probability agreement between `probLogSpaceMachineToChain M` and
`BCP83MarkovLogSpaceCore.acceptProb M t`. -/
theorem acceptProb_probLogSpaceMachineToChain {m : ℕ} (M : ProbLogSpaceMachine m) (t : ℕ) :
    acceptProb (probLogSpaceMachineToChain M) {M.accept} t =
      (BCP83MarkovLogSpaceCore.acceptProb M t : ℝ) := by
  unfold acceptProb stateDist BCP83MarkovLogSpaceCore.acceptProb
    BCP83MarkovLogSpaceCore.acceptProbFrom BCP83MarkovLogSpaceCore.acceptCount
  rw [Finset.sum_singleton, stepDist_probLogSpaceMachineToChain]
  simp only [probLogSpaceMachineToChain, Rat.cast_div, Rat.cast_natCast, rat_cast_two_pow]

/-- Concrete fair-coin streaming chain on `Fin n` (transitioning by `next0` or `next1` with
probability `1/2` each on every stream element). -/
structure FairCoinStreamingChain (n : ℕ) where
  -- Initial state.
  start : Fin n
  -- Transition on fair coin `false`.
  next0 : Fin n → Fin n
  -- Transition on fair coin `true`.
  next1 : Fin n → Fin n

/-- View a `FairCoinStreamingChain n` as a `StreamingThresholdChain n`. -/
noncomputable def FairCoinStreamingChain.toStreamingChain {n : ℕ} (C : FairCoinStreamingChain n) :
    StreamingThresholdChain n where
  start := C.start
  trans u v :=
    (if C.next0 u = v then (1 / 2 : ℝ) else 0) +
    (if C.next1 u = v then (1 / 2 : ℝ) else 0)
  trans_nonneg u v := by
    have h0 : (0 : ℝ) ≤ if C.next0 u = v then 1 / 2 else 0 := by split_ifs <;> norm_num
    have h1 : (0 : ℝ) ≤ if C.next1 u = v then 1 / 2 else 0 := by split_ifs <;> norm_num
    linarith
  trans_sum_one u := by
    rw [Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq, Finset.mem_univ]
    norm_num

/-- Length-`T` unary input `1^T 0^{L - T}` on a read-only input tape of length `L`. -/
def unaryInput (L T : ℕ) : Fin L → Bool :=
  fun i => decide (i.val < T)

-- Encode work configuration `(pos, s)` into `Fin ((L + 1) * n + 2)`.
private def encodeUnaryState (L n : ℕ) (pos : Fin (L + 1)) (s : Fin n) :
    Fin ((L + 1) * n + 2) :=
  ⟨pos.val * n + s.val, by
    have h1 : pos.val + 1 ≤ L + 1 := pos.isLt
    have h2 : pos.val * n + s.val < (pos.val + 1) * n := by
      rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left s.isLt _
    have h3 : (pos.val + 1) * n ≤ (L + 1) * n := Nat.mul_le_mul_right n h1
    omega⟩

-- Accepting absorbing configuration index in `Fin ((L + 1) * n + 2)`.
private def unaryAccept (L n : ℕ) : Fin ((L + 1) * n + 2) :=
  ⟨(L + 1) * n, by omega⟩

-- Rejecting absorbing configuration index in `Fin ((L + 1) * n + 2)`.
private def unaryReject (L n : ℕ) : Fin ((L + 1) * n + 2) :=
  ⟨(L + 1) * n + 1, by omega⟩

/-- Compile any fair-coin `FairCoinStreamingChain n` with acceptance subset `U` into a concrete
`BCP83MarkovLogSpaceCore.InputProbLogSpaceMachine L ((L + 1) * n + 2)` that scans `unaryInput L T`
left-to-right for `T ≤ L` and accepts iff the state after `T` steps lies in `U`. -/
def compileToInputProbLogSpaceMachine {n : ℕ} (C : FairCoinStreamingChain n)
    (U : Finset (Fin n)) (L : ℕ) :
    InputProbLogSpaceMachine L ((L + 1) * n + 2) where
  start := encodeUnaryState L n ⟨0, Nat.zero_lt_succ L⟩ C.start
  accept := unaryAccept L n
  reject := unaryReject L n
  accept_ne_reject := by
    intro h
    have hval := congrArg Fin.val h
    simp [unaryAccept, unaryReject] at hval
  headPos idx :=
    if hlt : idx.val < (L + 1) * n then
      have hn : 0 < n := by
        by_contra h0
        have hn0 : n = 0 := by omega
        subst hn0
        simp at hlt
      if hp : idx.val / n < L then some ⟨idx.val / n, hp⟩ else none
    else none
  step0 idx b :=
    if hlt : idx.val < (L + 1) * n then
      have hn : 0 < n := by
        by_contra h0
        have hn0 : n = 0 := by omega
        subst hn0
        simp at hlt
      let s : Fin n := ⟨idx.val % n, Nat.mod_lt _ hn⟩
      if hp : idx.val / n < L then
        if b then encodeUnaryState L n ⟨idx.val / n + 1, by omega⟩ (C.next0 s)
        else if s ∈ U then unaryAccept L n else unaryReject L n
      else if s ∈ U then unaryAccept L n else unaryReject L n
    else idx
  step1 idx b :=
    if hlt : idx.val < (L + 1) * n then
      have hn : 0 < n := by
        by_contra h0
        have hn0 : n = 0 := by omega
        subst hn0
        simp at hlt
      let s : Fin n := ⟨idx.val % n, Nat.mod_lt _ hn⟩
      if hp : idx.val / n < L then
        if b then encodeUnaryState L n ⟨idx.val / n + 1, by omega⟩ (C.next1 s)
        else if s ∈ U then unaryAccept L n else unaryReject L n
      else if s ∈ U then unaryAccept L n else unaryReject L n
    else idx
  step0_none idx hnone := by
    dsimp only at hnone ⊢
    by_cases hlt : idx.val < (L + 1) * n
    · simp only [dite_eq_left hlt] at hnone ⊢
      by_cases hp : idx.val / n < L
      · simp [dite_eq_left hp] at hnone
      · simp [dite_eq_right hp]
    · simp [dite_eq_right hlt]
  step1_none idx hnone := by
    dsimp only at hnone ⊢
    by_cases hlt : idx.val < (L + 1) * n
    · simp only [dite_eq_left hlt] at hnone ⊢
      by_cases hp : idx.val / n < L
      · simp [dite_eq_left hp] at hnone
      · simp [dite_eq_right hp]
    · simp [dite_eq_right hlt]
  accept_absorbing0 b := by
    have hnot : ¬ (unaryAccept L n).val < (L + 1) * n := by simp [unaryAccept]
    simp [dite_eq_right hnot]
  accept_absorbing1 b := by
    have hnot : ¬ (unaryAccept L n).val < (L + 1) * n := by simp [unaryAccept]
    simp [dite_eq_right hnot]
  reject_absorbing0 b := by
    have hnot : ¬ (unaryReject L n).val < (L + 1) * n := by simp [unaryReject]
    simp [dite_eq_right hnot]
  reject_absorbing1 b := by
    have hnot : ¬ (unaryReject L n).val < (L + 1) * n := by simp [unaryReject]
    simp [dite_eq_right hnot]

-- Helper: `encodeUnaryState` decodes back via `/` and `%`.
private theorem encodeUnaryState_div_mod {n : ℕ} (L : ℕ) (pos : Fin (L + 1)) (s : Fin n) :
    (encodeUnaryState L n pos s).val / n = pos.val ∧
    (encodeUnaryState L n pos s).val % n = s.val ∧
    (encodeUnaryState L n pos s).val < (L + 1) * n := by
  have hn : 0 < n := Fin.pos s
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [encodeUnaryState]
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt s.isLt, Nat.add_zero]
  · dsimp only [encodeUnaryState]
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt s.isLt]
  · dsimp only [encodeUnaryState]
    have h1 : pos.val + 1 ≤ L + 1 := pos.isLt
    have h2 : pos.val * n + s.val < (pos.val + 1) * n := by
      rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left s.isLt _
    exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right n h1)

-- Backward induction linking `acceptProbFrom` on `unaryInput L T` to `stepDist` of `C`.
private theorem compile_unary_acceptProbFrom {n : ℕ} (C : FairCoinStreamingChain n)
    (U : Finset (Fin n)) (L T : ℕ) (hTL : T ≤ L) :
    ∀ (rem : ℕ) (pos : Fin (L + 1)), pos.val + rem = T → ∀ (s : Fin n),
      (acceptProbFrom ((compileToInputProbLogSpaceMachine C U L).instantiate (unaryInput L T))
          (rem + 1) (encodeUnaryState L n pos s) : ℝ) =
        ∑ v ∈ U, stepDist C.toStreamingChain s rem v
  | 0, pos, hpos, s => by
      have hdm := encodeUnaryState_div_mod L pos s
      have hposT : pos.val = T := by omega
      have hstep0 :
          ((compileToInputProbLogSpaceMachine C U L).instantiate (unaryInput L T)).next0
            (encodeUnaryState L n pos s) =
          if s ∈ U then unaryAccept L n else unaryReject L n := by
        simp only [InputProbLogSpaceMachine.instantiate, InputProbLogSpaceMachine.readBit,
          compileToInputProbLogSpaceMachine, dite_eq_left hdm.2.2, hdm.1, hdm.2.1]
        by_cases hp : pos.val < L
        · simp only [dite_eq_left hp, unaryInput]
          have hfalse : decide (pos.val < T) = false := by simp [hposT]
          simp [hfalse]
        · simp [dite_eq_right hp]
      have hstep1 :
          ((compileToInputProbLogSpaceMachine C U L).instantiate (unaryInput L T)).next1
            (encodeUnaryState L n pos s) =
          if s ∈ U then unaryAccept L n else unaryReject L n := by
        simp only [InputProbLogSpaceMachine.instantiate, InputProbLogSpaceMachine.readBit,
          compileToInputProbLogSpaceMachine, dite_eq_left hdm.2.2, hdm.1, hdm.2.1]
        by_cases hp : pos.val < L
        · simp only [dite_eq_left hp, unaryInput]
          have hfalse : decide (pos.val < T) = false := by simp [hposT]
          simp [hfalse]
        · simp [dite_eq_right hp]
      unfold acceptProbFrom acceptCount
      simp only [reachCount, hstep0, hstep1]
      have hne : unaryReject L n ≠ unaryAccept L n := by
        intro h; have hv := congrArg Fin.val h; simp [unaryAccept, unaryReject] at hv
      have hacc : ((compileToInputProbLogSpaceMachine C U L).instantiate (unaryInput L T)).accept =
          unaryAccept L n := rfl
      rw [hacc]
      by_cases hs : s ∈ U
      · simp only [ite_eq_left hs, ite_true, stepDist]
        have hsum : ∑ v ∈ U, (if v = s then (1 : ℝ) else 0) = 1 := by
          simp [Finset.sum_ite_eq', hs]
        rw [hsum]
        norm_num
      · simp only [ite_eq_right hs, ite_eq_right hne, stepDist]
        have hsum : ∑ v ∈ U, (if v = s then (1 : ℝ) else 0) = 0 := by
          simp [Finset.sum_ite_eq', hs]
        rw [hsum]
        norm_num
  | rem + 1, pos, hpos, s => by
      have hdm := encodeUnaryState_div_mod L pos s
      have hpL : pos.val < L := by omega
      have hpT : pos.val < T := by omega
      have htrue : decide (pos.val < T) = true := decide_eq_true hpT
      let pos' : Fin (L + 1) := ⟨pos.val + 1, by omega⟩
      have hstep0 :
          ((compileToInputProbLogSpaceMachine C U L).instantiate (unaryInput L T)).next0
            (encodeUnaryState L n pos s) = encodeUnaryState L n pos' (C.next0 s) := by
        simp only [InputProbLogSpaceMachine.instantiate, InputProbLogSpaceMachine.readBit,
          compileToInputProbLogSpaceMachine, dite_eq_left hdm.2.2, hdm.1, hdm.2.1, dite_eq_left hpL,
          unaryInput, htrue, ite_true, pos']
      have hstep1 :
          ((compileToInputProbLogSpaceMachine C U L).instantiate (unaryInput L T)).next1
            (encodeUnaryState L n pos s) = encodeUnaryState L n pos' (C.next1 s) := by
        simp only [InputProbLogSpaceMachine.instantiate, InputProbLogSpaceMachine.readBit,
          compileToInputProbLogSpaceMachine, dite_eq_left hdm.2.2, hdm.1, hdm.2.1, dite_eq_left hpL,
          unaryInput, htrue, ite_true, pos']
      have hM :
          (acceptProbFrom ((compileToInputProbLogSpaceMachine C U L).instantiate (unaryInput L T))
              (rem + 1 + 1) (encodeUnaryState L n pos s) : ℝ) =
            (1 / 2 : ℝ) *
              (acceptProbFrom
                  ((compileToInputProbLogSpaceMachine C U L).instantiate (unaryInput L T))
                  (rem + 1) (encodeUnaryState L n pos' (C.next0 s)) : ℝ) +
            (1 / 2 : ℝ) *
              (acceptProbFrom
                  ((compileToInputProbLogSpaceMachine C U L).instantiate (unaryInput L T))
                  (rem + 1) (encodeUnaryState L n pos' (C.next1 s)) : ℝ) := by
        have hq :
            acceptProbFrom ((compileToInputProbLogSpaceMachine C U L).instantiate (unaryInput L T))
                (rem + 1 + 1) (encodeUnaryState L n pos s) =
              (1 / 2 : ℚ) *
                acceptProbFrom
                    ((compileToInputProbLogSpaceMachine C U L).instantiate (unaryInput L T))
                    (rem + 1) (encodeUnaryState L n pos' (C.next0 s)) +
              (1 / 2 : ℚ) *
                acceptProbFrom
                    ((compileToInputProbLogSpaceMachine C U L).instantiate (unaryInput L T))
                    (rem + 1) (encodeUnaryState L n pos' (C.next1 s)) := by
          unfold acceptProbFrom acceptCount
          rw [reachCount, hstep0, hstep1]
          push_cast
          rw [pow_succ]
          ring
        have hq_cast := congrArg (fun x : ℚ => (x : ℝ)) hq
        simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at hq_cast
        exact hq_cast
      rw [hM, compile_unary_acceptProbFrom C U L T hTL rem pos' (by dsimp [pos']; omega) (C.next0 s),
        compile_unary_acceptProbFrom C U L T hTL rem pos' (by dsimp [pos']; omega) (C.next1 s)]
      have hstep : ∀ v : Fin n,
          stepDist C.toStreamingChain s (rem + 1) v =
            (1 / 2 : ℝ) * stepDist C.toStreamingChain (C.next0 s) rem v +
            (1 / 2 : ℝ) * stepDist C.toStreamingChain (C.next1 s) rem v := fun v => by
        rw [stepDist_succ_left]
        have htr : ∀ u : Fin n, C.toStreamingChain.trans s u =
            (if C.next0 s = u then (1 / 2 : ℝ) else 0) +
            (if C.next1 s = u then (1 / 2 : ℝ) else 0) := fun _ => rfl
        simp_rw [htr, add_mul]
        rw [Finset.sum_add_distrib]
        have h0 : ∑ u : Fin n, (if C.next0 s = u then (1 / 2 : ℝ) else 0) *
            stepDist C.toStreamingChain u rem v =
            (1 / 2 : ℝ) * stepDist C.toStreamingChain (C.next0 s) rem v := by
          rw [Finset.sum_eq_single (C.next0 s)]
          · simp
          · intro u _ hu; simp [hu.symm]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        have h1 : ∑ u : Fin n, (if C.next1 s = u then (1 / 2 : ℝ) else 0) *
            stepDist C.toStreamingChain u rem v =
            (1 / 2 : ℝ) * stepDist C.toStreamingChain (C.next1 s) rem v := by
          rw [Finset.sum_eq_single (C.next1 s)]
          · simp
          · intro u _ hu; simp [hu.symm]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [h0, h1]
      simp_rw [hstep]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- **Unary Restriction Bridge to `BCP83MarkovLogSpaceCore.InputProbLogSpaceMachine`:**
For every `T ≤ L`, the read-only input machine `compileToInputProbLogSpaceMachine C U L`
instantiated on the unary input `unaryInput L T` accepts at step `T + 1` with probability
identically equal to `acceptProb C.toStreamingChain U T`. -/
theorem compileToInputProbLogSpaceMachine_unary_exact {n : ℕ} (C : FairCoinStreamingChain n)
    (U : Finset (Fin n)) (L T : ℕ) (hTL : T ≤ L) :
    (BCP83MarkovLogSpaceCore.acceptProb
        ((compileToInputProbLogSpaceMachine C U L).instantiate (unaryInput L T)) (T + 1) : ℝ) =
      acceptProb C.toStreamingChain U T := by
  unfold BCP83MarkovLogSpaceCore.acceptProb acceptProb stateDist
  exact compile_unary_acceptProbFrom C U L T hTL T ⟨0, Nat.zero_lt_succ L⟩ (by dsimp; omega) C.start

/-! ## Section 2: `K = 162` Tensor-Product Amplification -/

/-- Canonical equivalence `Fin (n ^ K) ≃ (Fin K → Fin n)` for tensor-product state spaces. -/
noncomputable def finPowEquiv (n K : ℕ) : Fin (n ^ K) ≃ (Fin K → Fin n) :=
  (Fintype.equivFinOfCardEq (by simp [Fintype.card_pi])).symm

/-- `K`-fold independent tensor-product Markov chain `M^{\otimes K}` on `Fin (n ^ K)`. -/
noncomputable def tensorChain {n : ℕ} (M : StreamingThresholdChain n) (K : ℕ) :
    StreamingThresholdChain (n ^ K) where
  start := (finPowEquiv n K).symm (fun _ => M.start)
  trans u v := ∏ i : Fin K, M.trans (finPowEquiv n K u i) (finPowEquiv n K v i)
  trans_nonneg u v := Finset.prod_nonneg fun i _ => M.trans_nonneg _ _
  trans_sum_one u := by
    rw [← Equiv.sum_comp (finPowEquiv n K).symm]
    simp only [Equiv.apply_symm_apply]
    rw [← Fintype.prod_sum (fun i w => M.trans (finPowEquiv n K u i) w)]
    simp [M.trans_sum_one]

/-- Exact product factorization of `stepDist` on `tensorChain M K`. -/
theorem stepDist_tensorChain {n : ℕ} (M : StreamingThresholdChain n) (K : ℕ)
    (u₀ : Fin (n ^ K)) :
    ∀ (t : ℕ) (v : Fin (n ^ K)),
      stepDist (tensorChain M K) u₀ t v =
        ∏ i : Fin K, stepDist M (finPowEquiv n K u₀ i) t (finPowEquiv n K v i)
  | 0, v => by
      dsimp only [stepDist]
      by_cases h : v = u₀
      · subst h
        simp
      · rw [ite_eq_right h]
        have hne : finPowEquiv n K v ≠ finPowEquiv n K u₀ := fun heq =>
          h ((finPowEquiv n K).injective heq)
        have hex : ∃ i : Fin K, finPowEquiv n K v i ≠ finPowEquiv n K u₀ i := by
          by_contra hall
          push Not at hall
          exact hne (funext hall)
        rcases hex with ⟨i, hi⟩
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  | t + 1, v => by
      have htr : ∀ u : Fin (n ^ K), (tensorChain M K).trans u v =
          ∏ i : Fin K, M.trans (finPowEquiv n K u i) (finPowEquiv n K v i) := fun _ => rfl
      dsimp only [stepDist]
      simp_rw [htr]
      calc ∑ u : Fin (n ^ K),
              stepDist (tensorChain M K) u₀ t u *
                ∏ i : Fin K, M.trans (finPowEquiv n K u i) (finPowEquiv n K v i)
          = ∑ u : Fin (n ^ K),
              (∏ i : Fin K, stepDist M (finPowEquiv n K u₀ i) t (finPowEquiv n K u i)) *
                (∏ i : Fin K, M.trans (finPowEquiv n K u i) (finPowEquiv n K v i)) := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [stepDist_tensorChain M K u₀ t u]
        _ = ∑ u : Fin (n ^ K),
              ∏ i : Fin K,
                stepDist M (finPowEquiv n K u₀ i) t (finPowEquiv n K u i) *
                  M.trans (finPowEquiv n K u i) (finPowEquiv n K v i) := by
              refine Finset.sum_congr rfl fun u _ => by rw [Finset.prod_mul_distrib]
        _ = ∑ f : Fin K → Fin n,
              ∏ i : Fin K,
                stepDist M (finPowEquiv n K u₀ i) t (f i) *
                  M.trans (f i) (finPowEquiv n K v i) := by
              rw [← Equiv.sum_comp (finPowEquiv n K).symm]
              simp only [Equiv.apply_symm_apply]
        _ = ∏ i : Fin K,
              ∑ w : Fin n,
                stepDist M (finPowEquiv n K u₀ i) t w * M.trans w (finPowEquiv n K v i) := by
              rw [Fintype.prod_sum
                (fun (i : Fin K) (w : Fin n) =>
                  stepDist M (finPowEquiv n K u₀ i) t w * M.trans w (finPowEquiv n K v i))]

/-- Majority acceptance set on `Fin (n ^ K)`: tuples where at least `K / 2` coordinates lie in `U`
(precisely `2 * count ≥ K`; for `K = 162`, `count ≥ 81`). -/
noncomputable def majAcceptSet {n : ℕ} (U : Finset (Fin n)) (K : ℕ) : Finset (Fin (n ^ K)) :=
  Finset.univ.filter fun v =>
    K ≤ 2 * (Finset.univ.filter fun i : Fin K => finPowEquiv n K v i ∈ U).card

-- Exponential tilt moment identity on product distributions.
private theorem sum_prod_tilt {n : ℕ} (p : Fin n → ℝ) (U : Finset (Fin n))
    (hp_sum : ∑ v : Fin n, p v = 1) (K : ℕ) (w : ℝ) :
    ∑ f : Fin K → Fin n,
        w ^ (Finset.univ.filter fun i : Fin K => f i ∈ U).card * ∏ i : Fin K, p (f i) =
      (1 + (w - 1) * ∑ v ∈ U, p v) ^ K := by
  have hterm : ∀ f : Fin K → Fin n,
      w ^ (Finset.univ.filter fun i : Fin K => f i ∈ U).card * ∏ i : Fin K, p (f i) =
        ∏ i : Fin K, (if f i ∈ U then w * p (f i) else p (f i)) := fun f => by
    have hpow : w ^ (Finset.univ.filter fun i : Fin K => f i ∈ U).card =
        ∏ i : Fin K, (if f i ∈ U then w else 1) := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> ring
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (_ : Fin K) (v : Fin n) => if v ∈ U then w * p v else p v)]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  have hsplit : ∑ v : Fin n, (if v ∈ U then w * p v else p v) =
      w * ∑ v ∈ U, p v + ∑ v ∈ Uᶜ, p v := by
    have hU : Finset.univ.filter (fun v : Fin n => v ∈ U) = U := by ext v; simp
    have hUc : Finset.univ.filter (fun v : Fin n => v ∉ U) = Uᶜ := by ext v; simp
    rw [Finset.sum_ite, hU, hUc, ← Finset.mul_sum]
  have hcompl : ∑ v ∈ U, p v + ∑ v ∈ Uᶜ, p v = 1 := by
    rw [Finset.sum_add_sum_compl, hp_sum]
  linarith

/-- Pure rational `w = 2` tilt upper bound for `2 * H`-fold tensor amplification: if
`acceptProb M U t ≤ 1/3`, then `acceptProb (tensorChain M (2 * H)) (majAcceptSet U (2 * H)) t
≤ (8 / 9) ^ H`. -/
theorem tensorChain_maj_upper {n : ℕ} (M : StreamingThresholdChain n) (U : Finset (Fin n))
    (H t : ℕ) (hle : acceptProb M U t ≤ 1 / 3) :
    acceptProb (tensorChain M (2 * H)) (majAcceptSet U (2 * H)) t ≤ ((8 : ℝ) / 9) ^ H := by
  let K := 2 * H
  let p : Fin n → ℝ := stateDist M t
  have hp_nn : ∀ v, 0 ≤ p v := stateDist_nonneg M t
  have hp_sum : ∑ v : Fin n, p v = 1 := stateDist_sum_one M t
  have hacc_eq : acceptProb (tensorChain M K) (majAcceptSet U K) t =
      ∑ f ∈ Finset.univ.filter
          (fun f : Fin K → Fin n => H ≤ (Finset.univ.filter fun i : Fin K => f i ∈ U).card),
        ∏ i : Fin K, p (f i) := by
    unfold acceptProb stateDist majAcceptSet
    rw [Finset.sum_filter, Finset.sum_filter]
    rw [← Equiv.sum_comp (finPowEquiv n K).symm]
    refine Finset.sum_congr rfl fun f _ => ?_
    have hiff : K ≤ 2 * (Finset.univ.filter fun i : Fin K =>
          finPowEquiv n K ((finPowEquiv n K).symm f) i ∈ U).card ↔
        H ≤ (Finset.univ.filter fun i : Fin K => f i ∈ U).card := by
      simp only [Equiv.apply_symm_apply, K]
      omega
    by_cases hf : H ≤ (Finset.univ.filter fun i : Fin K => f i ∈ U).card
    · rw [ite_eq_left (hiff.mpr hf), ite_eq_left hf, stepDist_tensorChain]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [tensorChain, p, stateDist]
    · rw [ite_eq_right (mt hiff.mp hf), ite_eq_right hf]
  rw [hacc_eq]
  have h2H_pos : (0 : ℝ) < (2 : ℝ) ^ H := by positivity
  have hmarkov : (2 : ℝ) ^ H *
      ∑ f ∈ Finset.univ.filter
          (fun f : Fin K → Fin n => H ≤ (Finset.univ.filter fun i : Fin K => f i ∈ U).card),
        ∏ i : Fin K, p (f i) ≤
      ∑ f : Fin K → Fin n,
        (2 : ℝ) ^ (Finset.univ.filter fun i : Fin K => f i ∈ U).card * ∏ i : Fin K, p (f i) := by
    rw [Finset.mul_sum]
    calc ∑ f ∈ Finset.univ.filter
            (fun f : Fin K → Fin n => H ≤ (Finset.univ.filter fun i : Fin K => f i ∈ U).card),
            (2 : ℝ) ^ H * ∏ i : Fin K, p (f i)
        ≤ ∑ f ∈ Finset.univ.filter
            (fun f : Fin K → Fin n => H ≤ (Finset.univ.filter fun i : Fin K => f i ∈ U).card),
            (2 : ℝ) ^ (Finset.univ.filter fun i : Fin K => f i ∈ U).card *
              ∏ i : Fin K, p (f i) := by
            refine Finset.sum_le_sum fun f hf => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
            have hpow : (2 : ℝ) ^ H ≤
                (2 : ℝ) ^ (Finset.univ.filter fun i : Fin K => f i ∈ U).card :=
              pow_le_pow_right₀ (by norm_num) hf
            exact mul_le_mul_of_nonneg_right hpow (Finset.prod_nonneg fun i _ => hp_nn (f i))
      _ ≤ ∑ f : Fin K → Fin n,
            (2 : ℝ) ^ (Finset.univ.filter fun i : Fin K => f i ∈ U).card *
              ∏ i : Fin K, p (f i) := by
            refine Finset.sum_le_univ_sum_of_nonneg fun f =>
              mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => hp_nn (f i))
  rw [sum_prod_tilt p U hp_sum K 2] at hmarkov
  have hbase : 1 + (2 - 1) * ∑ v ∈ U, p v ≤ 4 / 3 := by
    have : ∑ v ∈ U, p v = acceptProb M U t := rfl
    linarith
  have hbase_nn : (0 : ℝ) ≤ 1 + (2 - 1) * ∑ v ∈ U, p v := by
    have : 0 ≤ ∑ v ∈ U, p v := acceptProb_nonneg M U t
    linarith
  have hpow_le : (1 + (2 - 1) * ∑ v ∈ U, p v) ^ K ≤ ((4 : ℝ) / 3) ^ (2 * H) :=
    pow_le_pow_left₀ hbase_nn hbase (2 * H)
  have hrhs : ((4 : ℝ) / 3) ^ (2 * H) = (2 : ℝ) ^ H * ((8 : ℝ) / 9) ^ H := by
    rw [pow_mul, ← mul_pow]
    norm_num
  have hle' : (2 : ℝ) ^ H *
      ∑ f ∈ Finset.univ.filter
          (fun f : Fin K → Fin n => H ≤ (Finset.univ.filter fun i : Fin K => f i ∈ U).card),
        ∏ i : Fin K, p (f i) ≤
      (2 : ℝ) ^ H * ((8 : ℝ) / 9) ^ H := le_trans hmarkov (hrhs ▸ hpow_le)
  exact le_of_mul_le_mul_left hle' h2H_pos

/-- Symmetric lower bound for `2 * H`-fold tensor amplification: if `2/3 ≤ acceptProb M U t`,
then `1 - (8 / 9) ^ H ≤ acceptProb (tensorChain M (2 * H)) (majAcceptSet U (2 * H)) t`. -/
theorem tensorChain_maj_lower {n : ℕ} (M : StreamingThresholdChain n) (U : Finset (Fin n))
    (H t : ℕ) (hge : 2 / 3 ≤ acceptProb M U t) :
    1 - ((8 : ℝ) / 9) ^ H ≤
      acceptProb (tensorChain M (2 * H)) (majAcceptSet U (2 * H)) t := by
  have hcompl_le : acceptProb M Uᶜ t ≤ 1 / 3 := by
    have hsum := acceptProb_add_compl M U t
    linarith
  have hub := tensorChain_maj_upper M Uᶜ H t hcompl_le
  have hsub : (majAcceptSet U (2 * H))ᶜ ⊆ majAcceptSet Uᶜ (2 * H) := by
    intro v hv
    simp only [Finset.mem_compl, majAcceptSet, Finset.mem_filter, Finset.mem_univ, true_and]
      at hv ⊢
    have hcard :
        (Finset.univ.filter fun i : Fin (2 * H) => finPowEquiv n (2 * H) v i ∈ U).card +
        (Finset.univ.filter fun i : Fin (2 * H) => finPowEquiv n (2 * H) v i ∈ Uᶜ).card =
          2 * H := by
      have hdisj : Disjoint
          (Finset.univ.filter fun i : Fin (2 * H) => finPowEquiv n (2 * H) v i ∈ U)
          (Finset.univ.filter fun i : Fin (2 * H) => finPowEquiv n (2 * H) v i ∈ Uᶜ) := by
        rw [Finset.disjoint_filter]
        intro i _ h1 h2
        exact (Finset.mem_compl.mp h2) h1
      rw [← Finset.card_union_of_disjoint hdisj]
      have hunion :
          (Finset.univ.filter fun i : Fin (2 * H) => finPowEquiv n (2 * H) v i ∈ U) ∪
          (Finset.univ.filter fun i : Fin (2 * H) => finPowEquiv n (2 * H) v i ∈ Uᶜ) =
            Finset.univ := by
        ext i; simp [em]
      rw [hunion, Finset.card_univ, Fintype.card_fin]
    have hfeq : (Finset.univ.filter fun i : Fin (2 * H) => finPowEquiv n (2 * H) v i ∈ Uᶜ) =
        (Finset.univ.filter fun i : Fin (2 * H) => finPowEquiv n (2 * H) v i ∉ U) := by
      ext i; simp
    rw [hfeq] at hcard
    omega
  have hle_compl : acceptProb (tensorChain M (2 * H)) (majAcceptSet U (2 * H))ᶜ t ≤
      acceptProb (tensorChain M (2 * H)) (majAcceptSet Uᶜ (2 * H)) t :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => stateDist_nonneg _ t v
  have hsum := acceptProb_add_compl (tensorChain M (2 * H)) (majAcceptSet U (2 * H)) t
  linarith

/-- Exact rational inequality `(8 / 9) ^ 81 < 1 / 10000` justifying `K = 162` amplification. -/
theorem eight_ninths_pow_81_lt : ((8 : ℝ) / 9) ^ 81 < 1 / 10000 := by
  norm_num

/-- `K = 162` tensor amplification lifts any finite-horizon `(1/3)`-solution on `n ≥ 2` states to
a `(1/10000)`-solution on `n ^ 162 ≥ 10 ^ 10` states. -/
theorem tensorChain_162_amplifies_upTo {n : ℕ} {M : StreamingThresholdChain n}
    {U : Finset (Fin n)} {N M_thr Tmax : ℕ}
    (h : SolvesApproxThresholdUpTo M U N M_thr Tmax (1 / 3)) (hn : 2 ≤ n) :
    10 ^ 10 ≤ n ^ 162 ∧
      SolvesApproxThresholdUpTo (tensorChain M 162) (majAcceptSet U 162) N M_thr Tmax
        (1 / 10000) := by
  have h10 : 10 ^ 10 ≤ n ^ 162 := by
    have h2 : 10 ^ 10 ≤ 2 ^ 162 := by norm_num
    exact le_trans h2 (Nat.pow_le_pow_left hn 162)
  have h81 := eight_ninths_pow_81_lt
  refine ⟨h10, ?_, ?_, ?_⟩
  · intro t ht
    have hge : 2 / 3 ≤ acceptProb M U t := by linarith [h.1 t ht]
    have hlow := tensorChain_maj_lower M U 81 t hge
    linarith
  · intro t h1 h2
    have hle : acceptProb M U t ≤ 1 / 3 := h.2.1 t h1 h2
    have hup := tensorChain_maj_upper M U 81 t hle
    linarith
  · intro t ht
    rcases h.2.2 t ht with hle | hge
    · left
      have hup := tensorChain_maj_upper M U 81 t hle
      linarith
    · right
      have hlow := tensorChain_maj_lower M U 81 t (by linarith)
      linarith

/-! ## Section 3: First-Return Dynamics, Last-Visit Identity, & Repaired `Lemma 3.1` -/

/-- Probability starting from `u` of hitting `target` for the *first* time at exact step `r ≥ 1`
(with `firstHit M target 0 u = 0`). -/
def firstHit {n : ℕ} (M : StreamingThresholdChain n) (target : Fin n) : ℕ → Fin n → ℝ
  | 0, _ => 0
  | 1, u => M.trans u target
  | r + 2, u => ∑ w ∈ Finset.univ.erase target, M.trans u w * firstHit M target (r + 1) w

/-- First-return probability `μ_v(r) = P[min{k ≥ 1 : x_k = v} = r | x_0 = v]`. -/
def retProb {n : ℕ} (M : StreamingThresholdChain n) (v : Fin n) (r : ℕ) : ℝ :=
  firstHit M v r v

/-- Survival probability starting from `u` of NOT hitting `target` at any step `1, ..., R`. -/
def noHit {n : ℕ} (M : StreamingThresholdChain n) (target : Fin n) : ℕ → Fin n → ℝ
  | 0, _ => 1
  | R + 1, u => ∑ w ∈ Finset.univ.erase target, M.trans u w * noHit M target R w

/-- Probability starting from `u` of hitting `target` at some step `0 ≤ k ≤ R`. -/
def hitWithin {n : ℕ} (M : StreamingThresholdChain n) (target : Fin n) : ℕ → Fin n → ℝ
  | 0, u => if u = target then 1 else 0
  | R + 1, u => if u = target then 1 else ∑ w : Fin n, M.trans u w * hitWithin M target R w

/-- Probability of walking from `u` to `w` in `s` steps while avoiding `target` at all steps
`1, ..., s`. -/
def avoidHit {n : ℕ} (M : StreamingThresholdChain n) (target : Fin n) :
    ℕ → Fin n → Fin n → ℝ
  | 0, u, w => if u = w then 1 else 0
  | s + 1, u, w => ∑ z ∈ Finset.univ.erase target, M.trans u z * avoidHit M target s z w

/-- `firstHit` is always nonnegative. -/
theorem firstHit_nonneg {n : ℕ} (M : StreamingThresholdChain n) (target : Fin n) :
    ∀ (r : ℕ) (u : Fin n), 0 ≤ firstHit M target r u
  | 0, _ => le_rfl
  | 1, u => M.trans_nonneg u target
  | r + 2, u => Finset.sum_nonneg fun w _ =>
      mul_nonneg (M.trans_nonneg u w) (firstHit_nonneg M target (r + 1) w)

/-- `retProb` is always nonnegative. -/
theorem retProb_nonneg {n : ℕ} (M : StreamingThresholdChain n) (v : Fin n) (r : ℕ) :
    0 ≤ retProb M v r :=
  firstHit_nonneg M v r v

/-- `noHit` is always nonnegative. -/
theorem noHit_nonneg {n : ℕ} (M : StreamingThresholdChain n) (target : Fin n) :
    ∀ (R : ℕ) (u : Fin n), 0 ≤ noHit M target R u
  | 0, _ => by norm_num [noHit]
  | R + 1, u => Finset.sum_nonneg fun w _ =>
      mul_nonneg (M.trans_nonneg u w) (noHit_nonneg M target R w)

/-- `avoidHit` is always nonnegative. -/
theorem avoidHit_nonneg {n : ℕ} (M : StreamingThresholdChain n) (target : Fin n) :
    ∀ (s : ℕ) (u w : Fin n), 0 ≤ avoidHit M target s u w
  | 0, u, w => by dsimp only [avoidHit]; split_ifs <;> norm_num
  | s + 1, u, w => Finset.sum_nonneg fun z _ =>
      mul_nonneg (M.trans_nonneg u z) (avoidHit_nonneg M target s z w)

/-- Conservation law: first-hit mass on `[1, R]` plus non-hit survival mass `noHit R` equals `1`. -/
theorem firstHit_sum_add_noHit {n : ℕ} (M : StreamingThresholdChain n) (target : Fin n) :
    ∀ (R : ℕ) (u : Fin n),
      (∑ r ∈ Finset.Icc 1 R, firstHit M target r u) + noHit M target R u = 1
  | 0, u => by simp [noHit]
  | R + 1, u => by
      have hsplit : ∑ r ∈ Finset.Icc 1 (R + 1), firstHit M target r u =
          firstHit M target 1 u +
            ∑ r ∈ Finset.Icc 1 R, firstHit M target (r + 1) u := by
        rw [show Finset.Icc 1 (R + 1) = insert 1 ((Finset.Icc 1 R).map ⟨Nat.succ, Nat.succ_injective⟩)
          by ext k
             simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_map,
               Function.Embedding.coeFn_mk]
             constructor
             · rintro ⟨h1, h2⟩
               rcases eq_or_lt_of_le h1 with rfl | hgt
               · exact Or.inl rfl
               · exact Or.inr ⟨k - 1, ⟨by omega, by omega⟩, by omega⟩
             · rintro (rfl | ⟨a, ⟨h1, h2⟩, rfl⟩) <;> omega]
        rw [Finset.sum_insert]
        · rw [Finset.sum_map]
          rfl
        · simp only [Finset.mem_map, Finset.mem_Icc, Function.Embedding.coeFn_mk]
          rintro ⟨a, ⟨ha1, _⟩, ha2⟩
          omega
      rw [hsplit]
      have hshift : ∑ r ∈ Finset.Icc 1 R, firstHit M target (r + 1) u =
          ∑ w ∈ Finset.univ.erase target,
            M.trans u w * ∑ r ∈ Finset.Icc 1 R, firstHit M target r w := by
        have hstep : ∀ r ∈ Finset.Icc 1 R,
            firstHit M target (r + 1) u =
              ∑ w ∈ Finset.univ.erase target, M.trans u w * firstHit M target r w := by
          intro r hr
          have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr1
          rfl
        rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.mul_sum]
      rw [hshift, show noHit M target (R + 1) u =
          ∑ w ∈ Finset.univ.erase target, M.trans u w * noHit M target R w from rfl]
      rw [add_assoc, ← Finset.sum_add_distrib]
      have hinner : ∑ w ∈ Finset.univ.erase target,
          (M.trans u w * ∑ r ∈ Finset.Icc 1 R, firstHit M target r w +
            M.trans u w * noHit M target R w) =
          ∑ w ∈ Finset.univ.erase target, M.trans u w := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [← mul_add, firstHit_sum_add_noHit M target R w, mul_one]
      rw [hinner]
      dsimp only [firstHit]
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ target), M.trans_sum_one]

/-- `noHit M target R u` is antitone (non-increasing) in the horizon `R`. -/
theorem noHit_antitone {n : ℕ} (M : StreamingThresholdChain n) (target : Fin n)
    {R₁ R₂ : ℕ} (hR : R₁ ≤ R₂) (u : Fin n) :
    noHit M target R₂ u ≤ noHit M target R₁ u := by
  have h1 := firstHit_sum_add_noHit M target R₁ u
  have h2 := firstHit_sum_add_noHit M target R₂ u
  have hsub : ∑ r ∈ Finset.Icc 1 R₁, firstHit M target r u ≤
      ∑ r ∈ Finset.Icc 1 R₂, firstHit M target r u :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hR)
      fun r _ _ => firstHit_nonneg M target r u
  linarith

/-- `hitWithin M target R u ≤ 1` for all `R` and `u`. -/
theorem hitWithin_le_one {n : ℕ} (M : StreamingThresholdChain n) (target : Fin n) :
    ∀ (R : ℕ) (u : Fin n), hitWithin M target R u ≤ 1
  | 0, u => by dsimp only [hitWithin]; split_ifs <;> norm_num
  | R + 1, u => by
      dsimp only [hitWithin]
      split_ifs
      · exact le_rfl
      · calc ∑ w : Fin n, M.trans u w * hitWithin M target R w
            ≤ ∑ w : Fin n, M.trans u w * 1 :=
              Finset.sum_le_sum fun w _ =>
                mul_le_mul_of_nonneg_left (hitWithin_le_one M target R w) (M.trans_nonneg u w)
          _ = 1 := by simp [M.trans_sum_one]

/-- For `u ≠ target`, `noHit M target R u + hitWithin M target R u = 1`. -/
theorem noHit_add_hitWithin_eq_one_of_ne {n : ℕ} (M : StreamingThresholdChain n) (target : Fin n) :
    ∀ (R : ℕ) (u : Fin n), u ≠ target → noHit M target R u + hitWithin M target R u = 1
  | 0, u, hne => by simp [noHit, hitWithin, hne]
  | R + 1, u, hne => by
      simp only [noHit, hitWithin, ite_eq_right hne]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ target)]
      have ht1 : hitWithin M target R target = 1 := by
        cases R <;> simp [hitWithin]
      rw [ht1, mul_one]
      have hcomm :
          (∑ w ∈ Finset.univ.erase target, M.trans u w * noHit M target R w) +
            (M.trans u target +
              ∑ w ∈ Finset.univ.erase target, M.trans u w * hitWithin M target R w) =
          M.trans u target +
            ∑ w ∈ Finset.univ.erase target,
              M.trans u w * (noHit M target R w + hitWithin M target R w) := by
        rw [add_left_comm, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun w _ => by ring
      rw [hcomm]
      have h1 : ∀ w ∈ Finset.univ.erase target,
          M.trans u w * (noHit M target R w + hitWithin M target R w) = M.trans u w := by
        intro w hw
        rw [noHit_add_hitWithin_eq_one_of_ne M target R w (Finset.ne_of_mem_erase hw), mul_one]
      rw [Finset.sum_congr rfl h1, Finset.add_sum_erase _ _ (Finset.mem_univ target),
        M.trans_sum_one]

/-- **Last-Visit Decomposition Identity:**
For every `R : ℕ` and states `u, v : Fin n`,
`∑_{k = 0}^R stepDist M u k v * noHit M v (R - k) v = hitWithin M v R u`. -/
theorem sum_stepDist_mul_noHit_eq_hitWithin {n : ℕ} (M : StreamingThresholdChain n) (v : Fin n) :
    ∀ (R : ℕ) (u : Fin n),
      ∑ k ∈ Finset.range (R + 1), stepDist M u k v * noHit M v (R - k) v =
        hitWithin M v R u
  | 0, u => by simp [stepDist, noHit, hitWithin, eq_comm]
  | R + 1, u => by
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
      have hrest :
          ∑ k ∈ Finset.range (R + 1), stepDist M u (k + 1) v * noHit M v (R - k) v =
            ∑ w : Fin n, M.trans u w * hitWithin M v R w := by
        calc ∑ k ∈ Finset.range (R + 1), stepDist M u (k + 1) v * noHit M v (R - k) v
            = ∑ k ∈ Finset.range (R + 1),
                (∑ w : Fin n, M.trans u w * stepDist M w k v) * noHit M v (R - k) v := by
                refine Finset.sum_congr rfl fun k _ => by rw [stepDist_succ_left]
          _ = ∑ k ∈ Finset.range (R + 1),
                ∑ w : Fin n, M.trans u w * (stepDist M w k v * noHit M v (R - k) v) := by
                refine Finset.sum_congr rfl fun k _ => by
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun w _ => by ring
          _ = ∑ w : Fin n, M.trans u w *
                ∑ k ∈ Finset.range (R + 1), stepDist M w k v * noHit M v (R - k) v := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun w _ => by rw [Finset.mul_sum]
          _ = ∑ w : Fin n, M.trans u w * hitWithin M v R w := by
                refine Finset.sum_congr rfl fun w _ => by
                  rw [sum_stepDist_mul_noHit_eq_hitWithin M v R w]
      rw [hrest]
      by_cases huv : u = v
      · subst huv
        simp only [stepDist, ite_true, one_mul, hitWithin]
        rw [show noHit M u (R + 1) u =
            ∑ w ∈ Finset.univ.erase u, M.trans u w * noHit M u R w from rfl]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
        have hu1 : hitWithin M u R u = 1 := by cases R <;> simp [hitWithin]
        rw [hu1, mul_one]
        have hre :
            (M.trans u u + ∑ w ∈ Finset.univ.erase u, M.trans u w * hitWithin M u R w) +
              ∑ w ∈ Finset.univ.erase u, M.trans u w * noHit M u R w =
            M.trans u u +
              ∑ w ∈ Finset.univ.erase u, M.trans u w * (noHit M u R w + hitWithin M u R w) := by
          rw [add_assoc, ← Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun w _ => by ring
        rw [hre]
        have h1 : ∀ w ∈ Finset.univ.erase u,
            M.trans u w * (noHit M u R w + hitWithin M u R w) = M.trans u w := by
          intro w hw
          rw [noHit_add_hitWithin_eq_one_of_ne M u R w (Finset.ne_of_mem_erase hw), mul_one]
        rw [Finset.sum_congr rfl h1, Finset.add_sum_erase _ _ (Finset.mem_univ u),
          M.trans_sum_one]
      · have hvu : v ≠ u := Ne.symm huv
        simp [stepDist, hitWithin, huv, hvu]

/-- Single-block pigeonhole return bound: across any length-`W` window `[t₀, t₀ + W - 1]`, the
sum of non-return probabilities within `W` steps is at most `n`. -/
theorem block_sum_noHit_le {n : ℕ} (M : StreamingThresholdChain n) (t₀ W : ℕ) (hW : 1 ≤ W) :
    ∑ k ∈ Finset.range W, ∑ v : Fin n, stateDist M (t₀ + k) v * noHit M v W v ≤ (n : ℝ) := by
  have h1 : ∑ k ∈ Finset.range W, ∑ v : Fin n, stateDist M (t₀ + k) v * noHit M v W v =
      ∑ u : Fin n, stateDist M t₀ u *
        ∑ v : Fin n, ∑ k ∈ Finset.range W, stepDist M u k v * noHit M v W v := by
    calc ∑ k ∈ Finset.range W, ∑ v : Fin n, stateDist M (t₀ + k) v * noHit M v W v
        = ∑ k ∈ Finset.range W, ∑ v : Fin n,
            (∑ u : Fin n, stateDist M t₀ u * stepDist M u k v) * noHit M v W v := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun v _ => ?_
            unfold stateDist; rw [stepDist_add]
      _ = ∑ k ∈ Finset.range W, ∑ v : Fin n, ∑ u : Fin n,
            stateDist M t₀ u * (stepDist M u k v * noHit M v W v) := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ => by ring
      _ = ∑ k ∈ Finset.range W, ∑ u : Fin n, ∑ v : Fin n,
            stateDist M t₀ u * (stepDist M u k v * noHit M v W v) := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = ∑ u : Fin n, ∑ k ∈ Finset.range W, ∑ v : Fin n,
            stateDist M t₀ u * (stepDist M u k v * noHit M v W v) := by
            rw [Finset.sum_comm]
      _ = ∑ u : Fin n, stateDist M t₀ u *
            ∑ v : Fin n, ∑ k ∈ Finset.range W, stepDist M u k v * noHit M v W v := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => by rw [Finset.mul_sum]
  rw [h1]
  have hinner : ∀ u : Fin n,
      ∑ v : Fin n, ∑ k ∈ Finset.range W, stepDist M u k v * noHit M v W v ≤ (n : ℝ) := by
    intro u
    calc ∑ v : Fin n, ∑ k ∈ Finset.range W, stepDist M u k v * noHit M v W v
        ≤ ∑ v : Fin n, ∑ k ∈ Finset.range ((W - 1) + 1),
            stepDist M u k v * noHit M v ((W - 1) - k) v := by
            rw [Nat.sub_add_cancel hW]
            refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun k _ => ?_
            exact mul_le_mul_of_nonneg_left
              (noHit_antitone M v (by omega) v) (stepDist_nonneg M u k v)
      _ = ∑ v : Fin n, hitWithin M v (W - 1) u := by
            refine Finset.sum_congr rfl fun v _ => sum_stepDist_mul_noHit_eq_hitWithin M v (W - 1) u
      _ ≤ ∑ _v : Fin n, (1 : ℝ) :=
            Finset.sum_le_sum fun v _ => hitWithin_le_one M v (W - 1) u
      _ = (n : ℝ) := by simp
  calc ∑ u : Fin n, stateDist M t₀ u *
          ∑ v : Fin n, ∑ k ∈ Finset.range W, stepDist M u k v * noHit M v W v
      ≤ ∑ u : Fin n, stateDist M t₀ u * (n : ℝ) :=
          Finset.sum_le_sum fun u _ =>
            mul_le_mul_of_nonneg_left (hinner u) (stateDist_nonneg M t₀ u)
    _ = (n : ℝ) := by rw [← Finset.sum_mul, stateDist_sum_one, one_mul]

/-- Multi-block average non-return bound: over `q * W` consecutive steps starting at `t = 1`, the
sum of `E_{v ~ x_t}[noHit M v W v]` is at most `q * n`. -/
theorem multiBlock_sum_noHit_le {n : ℕ} (M : StreamingThresholdChain n) (W : ℕ) (hW : 1 ≤ W) :
    ∀ q : ℕ,
      ∑ k ∈ Finset.range (q * W), ∑ v : Fin n, stateDist M (1 + k) v * noHit M v W v ≤
        (q : ℝ) * (n : ℝ)
  | 0 => by simp
  | q + 1 => by
      rw [Nat.add_mul, one_mul, Finset.sum_range_add]
      have htail :
          ∑ x ∈ Finset.range W, ∑ v : Fin n, stateDist M (1 + (q * W + x)) v * noHit M v W v ≤
            (n : ℝ) := by
        have hrew : ∀ x ∈ Finset.range W,
            (∑ v : Fin n, stateDist M (1 + (q * W + x)) v * noHit M v W v) =
              ∑ v : Fin n, stateDist M ((1 + q * W) + x) v * noHit M v W v := fun x _ => by
          rw [Nat.add_assoc]
        rw [Finset.sum_congr rfl hrew]
        exact block_sum_noHit_le M (1 + q * W) W hW
      have hih := multiBlock_sum_noHit_le M W hW q
      push_cast
      linarith

/-- Finite counting Markov inequality: if `f ≥ 0` on `s` has `∑_{x ∈ s} f x ≤ B`, then for any
`θ > 0`, `θ * #{x ∈ s : θ < f x} ≤ B` (strict `<` when `#{...} > 0`, and `≤` always). -/
theorem finset_markov_strict {α : Type*} (s : Finset α) (f : α → ℝ) (θ B : ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x) (hsum : ∑ x ∈ s, f x ≤ B) :
    θ * ((s.filter fun x => θ < f x).card : ℝ) ≤ B ∧
      ((s.filter fun x => θ < f x).Nonempty →
        θ * ((s.filter fun x => θ < f x).card : ℝ) < B) := by
  have hsub : ∑ x ∈ s.filter (fun x => θ < f x), f x ≤ ∑ x ∈ s, f x :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ s) fun x hx _ => hf x hx
  have hle : θ * ((s.filter fun x => θ < f x).card : ℝ) ≤
      ∑ x ∈ s.filter (fun x => θ < f x), f x := by
    rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun x hx => le_of_lt (Finset.mem_filter.mp hx).2
  refine ⟨le_trans hle (le_trans hsub hsum), fun hne => ?_⟩
  have hlt : θ * ((s.filter fun x => θ < f x).card : ℝ) <
      ∑ x ∈ s.filter (fun x => θ < f x), f x := by
    rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_lt_sum_of_nonempty hne fun x hx => (Finset.mem_filter.mp hx).2
  exact lt_of_lt_of_le hlt (le_trans hsub hsum)

/-- **Repaired `Lemma 3.1` of GGS23 (2-Stage Nested Markov, `n ≥ 1000`):**
For any `StreamingThresholdChain n` with `n ≥ 1000` and `N > n ^ 34`, there exist `1 ≤ t ≤ N / 100`
and `S ⊆ Fin n` such that:
1. `P[x_t ∈ S] ≥ 1 / 2`, and
2. for every `v ∈ S`, `P_{r ~ μ_v}[r ∈ [1, 10n]] ≥ 1 / 2` and
   `P_{r ~ μ_v}[r ∈ [1, n¹⁸]] ≥ 1 - n⁻¹⁶`. -/
theorem ggs23_lemma_3_1 {n N : ℕ} (M : StreamingThresholdChain n)
    (hn : 1000 ≤ n) (hN : n ^ 34 < N) :
    ∃ (t : ℕ) (S : Finset (Fin n)),
      1 ≤ t ∧ t ≤ N / 100 ∧
      (1 / 2 : ℝ) ≤ ∑ v ∈ S, stateDist M t v ∧
      ∀ v ∈ S,
        (1 / 2 : ℝ) ≤ ∑ r ∈ Finset.Icc 1 (10 * n), retProb M v r ∧
        1 - (1 : ℝ) / (n : ℝ) ^ 16 ≤ ∑ r ∈ Finset.Icc 1 (n ^ 18), retProb M v r := by
  let blockBase : ℕ := 10 * n ^ 18
  have hbase_pos : 0 < blockBase := by dsimp [blockBase]; positivity
  have hN100_ge : blockBase ≤ N / 100 := by
    have hpow : 100 * blockBase < n ^ 34 := by
      dsimp only [blockBase]
      have h1000 : 1000 ≤ n ^ 1 := by simpa using hn
      have h16 : 1000 < n ^ 16 := by
        calc 1000 ≤ n := hn
          _ < n ^ 16 := by
              have h2 : n * 1 < n * n ^ 15 := Nat.mul_lt_mul_of_pos_left
                (one_lt_pow₀ (by omega : 1 < n) (by norm_num : 15 ≠ 0))
                (by omega)
              simpa [pow_succ'] using h2
      calc 100 * (10 * n ^ 18) = 1000 * n ^ 18 := by ring
        _ < n ^ 16 * n ^ 18 := Nat.mul_lt_mul_of_pos_right h16 (by positivity)
        _ = n ^ 34 := by rw [← pow_add]
    omega
  let qBase : ℕ := (N / 100) / blockBase
  have hqBase_pos : 1 ≤ qBase := Nat.div_pos hN100_ge hbase_pos
  let Mlen : ℕ := qBase * blockBase
  have hMlen_pos : 0 < Mlen := Nat.mul_pos hqBase_pos hbase_pos
  have hMlen_le : Mlen ≤ N / 100 := Nat.div_mul_le_self (N / 100) blockBase
  have hMlen_10n : Mlen = (qBase * n ^ 17) * (10 * n) := by
    dsimp only [Mlen, blockBase]
    ring
  have hMlen_n18 : Mlen = (qBase * 10) * (n ^ 18) := by
    dsimp only [Mlen, blockBase]
    ring
  let bad1 : ℕ → ℝ := fun k => ∑ v : Fin n, stateDist M (1 + k) v * noHit M v (10 * n) v
  let bad2 : ℕ → ℝ := fun k => ∑ v : Fin n, stateDist M (1 + k) v * noHit M v (n ^ 18) v
  have hbad1_nn : ∀ k ∈ Finset.range Mlen, 0 ≤ bad1 k := fun k _ =>
    Finset.sum_nonneg fun v _ => mul_nonneg (stateDist_nonneg M _ v) (noHit_nonneg M v _ v)
  have hbad2_nn : ∀ k ∈ Finset.range Mlen, 0 ≤ bad2 k := fun k _ =>
    Finset.sum_nonneg fun v _ => mul_nonneg (stateDist_nonneg M _ v) (noHit_nonneg M v _ v)
  have hsum1 : ∑ k ∈ Finset.range Mlen, bad1 k ≤ (Mlen : ℝ) / 10 := by
    have hmb := multiBlock_sum_noHit_le M (10 * n) (by omega) (qBase * n ^ 17)
    rw [← hMlen_10n] at hmb
    have hrew : ((qBase * n ^ 17 : ℕ) : ℝ) * (n : ℝ) = (Mlen : ℝ) / 10 := by
      rw [hMlen_10n]; push_cast; ring
    linarith
  have hsum2 : ∑ k ∈ Finset.range Mlen, bad2 k ≤ (Mlen : ℝ) / (n : ℝ) ^ 17 := by
    have hmb := multiBlock_sum_noHit_le M (n ^ 18) (Nat.one_le_pow 18 n (by omega)) (qBase * 10)
    rw [← hMlen_n18] at hmb
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hrew : ((qBase * 10 : ℕ) : ℝ) * (n : ℝ) = (Mlen : ℝ) / (n : ℝ) ^ 17 := by
      rw [hMlen_n18]; push_cast; field_simp
    linarith
  -- Stage 1 Markov over `k ∈ range Mlen`:
  let badSet1 := (Finset.range Mlen).filter fun k => (1 / 5 : ℝ) < bad1 k
  let badSet2 := (Finset.range Mlen).filter fun k => (10 : ℝ) / (n : ℝ) ^ 17 < bad2 k
  have hcard1 : (badSet1.card : ℝ) ≤ (Mlen : ℝ) / 2 := by
    have hm := (finset_markov_strict (Finset.range Mlen) bad1 (1 / 5) ((Mlen : ℝ) / 10)
      hbad1_nn hsum1).1
    linarith
  have hcard2 : (badSet2.card : ℝ) ≤ (Mlen : ℝ) / 10 := by
    have hm := (finset_markov_strict (Finset.range Mlen) bad2 (10 / (n : ℝ) ^ 17)
      ((Mlen : ℝ) / (n : ℝ) ^ 17) hbad2_nn hsum2).1
    have hpos17 : (0 : ℝ) < (n : ℝ) ^ 17 := by positivity
    have hmul : 10 * (badSet2.card : ℝ) ≤ (Mlen : ℝ) := by
      have h1 : (10 * (badSet2.card : ℝ)) / (n : ℝ) ^ 17 ≤ (Mlen : ℝ) / (n : ℝ) ^ 17 := by
        simpa [div_mul_eq_mul_div] using hm
      exact (div_le_div_iff_of_pos_right hpos17).mp h1
    linarith
  -- Since `card(badSet1 ∪ badSet2) ≤ 0.6 * Mlen < Mlen`, there exists a good `k < Mlen`.
  have hunion_lt : (badSet1 ∪ badSet2).card < (Finset.range Mlen).card := by
    have hle_u : ((badSet1 ∪ badSet2).card : ℝ) ≤ (badSet1.card : ℝ) + (badSet2.card : ℝ) := by
      exact_mod_cast Finset.card_union_le badSet1 badSet2
    have hMpos : (0 : ℝ) < (Mlen : ℝ) := by positivity
    have hlt_r : ((badSet1 ∪ badSet2).card : ℝ) < ((Finset.range Mlen).card : ℝ) := by
      rw [Finset.card_range]
      linarith
    exact_mod_cast hlt_r
  have hsub_u : badSet1 ∪ badSet2 ⊆ Finset.range Mlen :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hex : ∃ k ∈ Finset.range Mlen, k ∉ badSet1 ∪ badSet2 := by
    by_contra hnone
    push Not at hnone
    have hsup : Finset.range Mlen ⊆ badSet1 ∪ badSet2 := fun k hk => hnone k hk
    have hge := Finset.card_le_card hsup
    omega
  rcases hex with ⟨k, hk_mem, hk_good⟩
  have hk_lt : k < Mlen := Finset.mem_range.mp hk_mem
  have hk_not1 : k ∉ badSet1 := fun h => hk_good (Finset.mem_union_left _ h)
  have hk_not2 : k ∉ badSet2 := fun h => hk_good (Finset.mem_union_right _ h)
  have hgood1 : bad1 k ≤ 1 / 5 := by
    by_contra hgt; push Not at hgt
    exact hk_not1 (Finset.mem_filter.mpr ⟨hk_mem, hgt⟩)
  have hgood2 : bad2 k ≤ 10 / (n : ℝ) ^ 17 := by
    by_contra hgt; push Not at hgt
    exact hk_not2 (Finset.mem_filter.mpr ⟨hk_mem, hgt⟩)
  -- Stage 2 Markov over `v ~ stateDist M (1 + k)`:
  let t := 1 + k
  let S₁ : Finset (Fin n) := Finset.univ.filter fun v => noHit M v (10 * n) v ≤ 1 / 2
  let S₂ : Finset (Fin n) := Finset.univ.filter fun v => noHit M v (n ^ 18) v ≤ 1 / (n : ℝ) ^ 16
  let S : Finset (Fin n) := S₁ ∩ S₂
  have hS1_compl : ∑ v ∈ S₁ᶜ, stateDist M t v ≤ 2 / 5 := by
    have hmul : (1 / 2 : ℝ) * ∑ v ∈ S₁ᶜ, stateDist M t v ≤ bad1 k := by
      rw [Finset.mul_sum]
      calc ∑ v ∈ S₁ᶜ, (1 / 2 : ℝ) * stateDist M t v
          ≤ ∑ v ∈ S₁ᶜ, stateDist M t v * noHit M v (10 * n) v := by
              refine Finset.sum_le_sum fun v hv => ?_
              have hgt : (1 / 2 : ℝ) < noHit M v (10 * n) v := by
                simp only [S₁, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
                  not_le] at hv
                exact hv
              rw [mul_comm]
              exact mul_le_mul_of_nonneg_left (le_of_lt hgt) (stateDist_nonneg M t v)
        _ ≤ ∑ v : Fin n, stateDist M t v * noHit M v (10 * n) v :=
              Finset.sum_le_univ_sum_of_nonneg fun v =>
                mul_nonneg (stateDist_nonneg M t v) (noHit_nonneg M v _ v)
    linarith
  have hS2_compl : ∑ v ∈ S₂ᶜ, stateDist M t v ≤ 1 / 10 := by
    have hpos16 : (0 : ℝ) < (n : ℝ) ^ 16 := by positivity
    have hmul : (1 / (n : ℝ) ^ 16) * ∑ v ∈ S₂ᶜ, stateDist M t v ≤ bad2 k := by
      rw [Finset.mul_sum]
      calc ∑ v ∈ S₂ᶜ, (1 / (n : ℝ) ^ 16) * stateDist M t v
          ≤ ∑ v ∈ S₂ᶜ, stateDist M t v * noHit M v (n ^ 18) v := by
              refine Finset.sum_le_sum fun v hv => ?_
              have hgt : (1 / (n : ℝ) ^ 16) < noHit M v (n ^ 18) v := by
                simp only [S₂, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
                  not_le] at hv
                exact hv
              rw [mul_comm]
              exact mul_le_mul_of_nonneg_left (le_of_lt hgt) (stateDist_nonneg M t v)
        _ ≤ ∑ v : Fin n, stateDist M t v * noHit M v (n ^ 18) v :=
              Finset.sum_le_univ_sum_of_nonneg fun v =>
                mul_nonneg (stateDist_nonneg M t v) (noHit_nonneg M v _ v)
    have h10n : ∑ v ∈ S₂ᶜ, stateDist M t v ≤ 10 / (n : ℝ) := by
      have hcomb : (∑ v ∈ S₂ᶜ, stateDist M t v) / (n : ℝ) ^ 16 ≤
          (10 / (n : ℝ)) / (n : ℝ) ^ 16 := by
        have h1 : (1 / (n : ℝ) ^ 16) * ∑ v ∈ S₂ᶜ, stateDist M t v ≤ 10 / (n : ℝ) ^ 17 :=
          le_trans hmul hgood2
        have h2 : (10 / (n : ℝ)) / (n : ℝ) ^ 16 = 10 / (n : ℝ) ^ 17 := by
          rw [div_div, mul_comm, ← pow_succ]
        rw [h2]
        simpa [one_div, inv_mul_eq_div] using h1
      exact (div_le_div_iff_of_pos_right hpos16).mp hcomb
    have hn100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 100 ≤ n)
    have h10_le : (10 : ℝ) / (n : ℝ) ≤ 1 / 10 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hS_mass : (1 / 2 : ℝ) ≤ ∑ v ∈ S, stateDist M t v := by
    have hcompl_sub : Sᶜ ⊆ S₁ᶜ ∪ S₂ᶜ := by
      intro v hv
      simp only [S, Finset.mem_compl, Finset.mem_inter, not_and_or, Finset.mem_union] at hv ⊢
      exact hv
    have hS_compl_le : ∑ v ∈ Sᶜ, stateDist M t v ≤
        ∑ v ∈ S₁ᶜ, stateDist M t v + ∑ v ∈ S₂ᶜ, stateDist M t v := by
      have hui := Finset.sum_union_inter (s₁ := S₁ᶜ) (s₂ := S₂ᶜ) (f := stateDist M t)
      have hinter_nn : 0 ≤ ∑ v ∈ S₁ᶜ ∩ S₂ᶜ, stateDist M t v :=
        Finset.sum_nonneg fun v _ => stateDist_nonneg M t v
      have hle_u : ∑ v ∈ Sᶜ, stateDist M t v ≤ ∑ v ∈ S₁ᶜ ∪ S₂ᶜ, stateDist M t v :=
        Finset.sum_le_sum_of_subset_of_nonneg hcompl_sub fun v _ _ => stateDist_nonneg M t v
      linarith
    have htot : ∑ v ∈ S, stateDist M t v + ∑ v ∈ Sᶜ, stateDist M t v = 1 := by
      rw [Finset.sum_add_sum_compl, stateDist_sum_one]
    linarith
  refine ⟨t, S, by dsimp [t]; omega, by dsimp [t]; omega, hS_mass, ?_⟩
  intro v hv
  have hv1 : noHit M v (10 * n) v ≤ 1 / 2 :=
    (Finset.mem_filter.mp (Finset.mem_inter.mp hv).1).2
  have hv2 : noHit M v (n ^ 18) v ≤ 1 / (n : ℝ) ^ 16 :=
    (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2
  have hc1 := firstHit_sum_add_noHit M v (10 * n) v
  have hc2 := firstHit_sum_add_noHit M v (n ^ 18) v
  constructor
  · change (1 / 2 : ℝ) ≤ ∑ r ∈ Finset.Icc 1 (10 * n), firstHit M v r v
    linarith
  · change 1 - 1 / (n : ℝ) ^ 16 ≤ ∑ r ∈ Finset.Icc 1 (n ^ 18), firstHit M v r v
    linarith

/-- **Formal Refutation of Paper's `Lemma 3.1` `0.85` Markov Threshold:**
The two-point distribution `Y = 1` w.p. `7/20` and `Y = 212/250` w.p. `13/20` satisfies
`Y ∈ [0, 1]` and `E[Y] = 11265/12500 ≥ 9/10`, yet `P[Y ≥ 85/100] = 7/20 < 85/100`. -/
theorem ggs23_lemma_3_1_paper_threshold_refuted :
    ∃ (w y : Fin 2 → ℝ),
      (∀ i, 0 ≤ w i) ∧ (∑ i : Fin 2, w i = 1) ∧
      (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧
      (9 / 10 : ℝ) ≤ ∑ i : Fin 2, w i * y i ∧
      (∑ i ∈ Finset.univ.filter (fun i : Fin 2 => (85 / 100 : ℝ) ≤ y i), w i) < 85 / 100 := by
  refine ⟨![7 / 20, 13 / 20], ![1, 212 / 250], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num
  · rw [Fin.sum_univ_two]; norm_num
  · intro i; fin_cases i <;> norm_num
  · rw [Fin.sum_univ_two]; norm_num
  · have hfilt : Finset.univ.filter (fun i : Fin 2 => (85 / 100 : ℝ) ≤ ![1, 212 / 250] i) = {0} := by
      ext i; fin_cases i <;> norm_num
    rw [hfilt, Finset.sum_singleton]
    norm_num

/-! ## Section 4: Special/Typical Return Split, Excursion Renewal, & Repaired `Lemma 3.2` -/

/-- Exact probability of returning to `v` within `n ^ 18` steps (`p_small`). -/
def pSmall {n : ℕ} (M : StreamingThresholdChain n) (v : Fin n) : ℝ :=
  ∑ r ∈ Finset.Icc 1 (n ^ 18), retProb M v r

/-- Effective geometric special-cycle parameter `q_eff = p_small / n ^ 2`. -/
noncomputable def qEff {n : ℕ} (M : StreamingThresholdChain n) (v : Fin n) : ℝ :=
  pSmall M v / (n : ℝ) ^ 2

/-- Mode return period `m_v ∈ [1, 10 n]` maximizing `retProb M v m` over `1 ≤ m ≤ 10 n`. -/
noncomputable def modeReturnPeriod {n : ℕ} (M : StreamingThresholdChain n) (hn : 1 ≤ n)
    (v : Fin n) : ℕ :=
  Classical.choose
    (Finset.exists_max_image (Finset.Icc 1 (10 * n)) (fun m => retProb M v m)
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩)

/-- `modeReturnPeriod M hn v` lies in `[1, 10 * n]` and attains the maximum of `retProb M v`
over `[1, 10 * n]`. -/
theorem modeReturnPeriod_spec {n : ℕ} (M : StreamingThresholdChain n) (hn : 1 ≤ n) (v : Fin n) :
    1 ≤ modeReturnPeriod M hn v ∧ modeReturnPeriod M hn v ≤ 10 * n ∧
      ∀ m ∈ Finset.Icc 1 (10 * n), retProb M v m ≤ retProb M v (modeReturnPeriod M hn v) := by
  have hspec := Classical.choose_spec
    (Finset.exists_max_image (Finset.Icc 1 (10 * n)) (fun m => retProb M v m)
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩)
  have hmem := Finset.mem_Icc.mp hspec.1
  exact ⟨hmem.1, hmem.2, hspec.2⟩

/-- For any `v` with `∑_{r=1}^{10n} retProb M v r ≥ 1/2`, the mode period has mass at least
`1 / (20 * n)`, which dominates `qEff M v = pSmall M v / n ^ 2` whenever `n ≥ 20`. -/
theorem qEff_le_retProb_mode {n : ℕ} (M : StreamingThresholdChain n) (hn : 20 ≤ n) (v : Fin n)
    (h10 : (1 / 2 : ℝ) ≤ ∑ r ∈ Finset.Icc 1 (10 * n), retProb M v r) :
    qEff M v ≤ retProb M v (modeReturnPeriod M (by omega) v) := by
  have hspec := modeReturnPeriod_spec M (by omega) v
  have hsum_le : ∑ r ∈ Finset.Icc 1 (10 * n), retProb M v r ≤
      (10 * n : ℝ) * retProb M v (modeReturnPeriod M (by omega) v) := by
    calc ∑ r ∈ Finset.Icc 1 (10 * n), retProb M v r
        ≤ ∑ _r ∈ Finset.Icc 1 (10 * n), retProb M v (modeReturnPeriod M (by omega) v) :=
            Finset.sum_le_sum fun r hr => hspec.2.2 r hr
      _ = ((Finset.Icc 1 (10 * n)).card : ℝ) * retProb M v (modeReturnPeriod M (by omega) v) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = (10 * n : ℝ) * retProb M v (modeReturnPeriod M (by omega) v) := by
            rw [Nat.card_Icc]; push_cast; ring
  have hmode_ge : (1 : ℝ) / (20 * (n : ℝ)) ≤ retProb M v (modeReturnPeriod M (by omega) v) := by
    have hpos : (0 : ℝ) < 20 * (n : ℝ) := by positivity
    rw [div_le_iff₀ hpos]
    linarith
  have hp_le : pSmall M v ≤ 1 := by
    have hc := firstHit_sum_add_noHit M v (n ^ 18) v
    have hnn := noHit_nonneg M v (n ^ 18) v
    unfold pSmall retProb
    linarith
  have hq_le : qEff M v ≤ 1 / (20 * (n : ℝ)) := by
    unfold qEff
    have h20 : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpos1 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    have hpos2 : (0 : ℝ) < 20 * (n : ℝ) := by positivity
    rw [div_le_div_iff₀ hpos1 hpos2]
    nlinarith
  exact le_trans hq_le hmode_ge

/-- Typical-cycle sub-distribution `τ_step(r)` on `1 ≤ r ≤ n ^ 18`, obtained by removing mass
`qEff M v` from the mode length `modeReturnPeriod M hn v`. -/
noncomputable def typStep {n : ℕ} (M : StreamingThresholdChain n) (hn : 1 ≤ n) (v : Fin n)
    (r : ℕ) : ℝ :=
  if 1 ≤ r ∧ r ≤ n ^ 18 then
    if r = modeReturnPeriod M hn v then retProb M v r - qEff M v else retProb M v r
  else 0

/-- `typStep` is nonnegative for every `r` whenever `qEff M v ≤ retProb M v (modeReturnPeriod ...)`. -/
theorem typStep_nonneg {n : ℕ} (M : StreamingThresholdChain n) (hn : 1 ≤ n) (v : Fin n)
    (hq : qEff M v ≤ retProb M v (modeReturnPeriod M hn v)) (r : ℕ) :
    0 ≤ typStep M hn v r := by
  unfold typStep
  split_ifs with h1 h2
  · subst h2; linarith
  · exact retProb_nonneg M v r
  · exact le_rfl

/-- Exact total mass of typical cycles: `∑_{r=1}^{n^18} typStep(r) = (1 - 1/n²) * pSmall M v`. -/
theorem typStep_sum {n : ℕ} (M : StreamingThresholdChain n) (hn : 10 ≤ n) (v : Fin n) :
    ∑ r ∈ Finset.Icc 1 (n ^ 18), typStep M (by omega) v r =
      (1 - 1 / (n : ℝ) ^ 2) * pSmall M v := by
  have hspec := modeReturnPeriod_spec M (by omega) v
  have hm_le : modeReturnPeriod M (by omega) v ≤ n ^ 18 := by
    have h10n : 10 * n ≤ n ^ 18 := by
      have h10 : 10 ≤ n ^ 17 := by
        calc 10 ≤ n := hn
          _ ≤ n ^ 17 := Nat.le_self_pow (by norm_num) n
      calc 10 * n ≤ n ^ 17 * n := Nat.mul_le_mul_right n h10
        _ = n ^ 18 := by rw [← pow_succ]
    exact le_trans hspec.2.1 h10n
  have hm_mem : modeReturnPeriod M (by omega) v ∈ Finset.Icc 1 (n ^ 18) :=
    Finset.mem_Icc.mpr ⟨hspec.1, hm_le⟩
  have hrew : ∑ r ∈ Finset.Icc 1 (n ^ 18), typStep M (by omega) v r =
      ∑ r ∈ Finset.Icc 1 (n ^ 18),
        (retProb M v r - if r = modeReturnPeriod M (by omega) v then qEff M v else 0) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' := Finset.mem_Icc.mp hr
    unfold typStep
    rw [ite_eq_left hr']
    split_ifs <;> ring
  rw [hrew, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq', hm_mem, ite_true]
  unfold qEff
  unfold pSmall
  ring

/-- Pointwise decomposition of `retProb M v r` on `[1, n ^ 18]` into typical + special parts. -/
theorem typStep_add_special_eq_retProb {n : ℕ} (M : StreamingThresholdChain n) (hn : 1 ≤ n)
    (v : Fin n) {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ n ^ 18) :
    typStep M hn v r + (if r = modeReturnPeriod M hn v then qEff M v else 0) = retProb M v r := by
  unfold typStep
  rw [ite_eq_left ⟨hr1, hr2⟩]
  split_ifs <;> ring

/-- **1-Step First-Return Renewal Equation:**
Every `s`-step walk from `u` to `w` either hits `v` for the first time at some step `r ∈ [1, s]`
and continues for `s - r` steps, or avoids `v` at all steps `1, ..., s`. -/
theorem stepDist_eq_sum_firstHit_add_avoidHit {n : ℕ} (M : StreamingThresholdChain n)
    (v : Fin n) :
    ∀ (s : ℕ) (u w : Fin n),
      stepDist M u s w =
        (∑ r ∈ Finset.Icc 1 s, firstHit M v r u * stepDist M v (s - r) w) +
          avoidHit M v s u w
  | 0, u, w => by simp [stepDist, avoidHit, eq_comm]
  | s + 1, u, w => by
      rw [stepDist_succ_left]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
      have hrest :
          ∑ z ∈ Finset.univ.erase v, M.trans u z * stepDist M z s w =
            (∑ r ∈ Finset.Icc 1 s, firstHit M v (r + 1) u * stepDist M v (s - r) w) +
              avoidHit M v (s + 1) u w := by
        calc ∑ z ∈ Finset.univ.erase v, M.trans u z * stepDist M z s w
            = ∑ z ∈ Finset.univ.erase v, M.trans u z *
                ((∑ r ∈ Finset.Icc 1 s, firstHit M v r z * stepDist M v (s - r) w) +
                  avoidHit M v s z w) := by
                refine Finset.sum_congr rfl fun z _ => by
                  rw [stepDist_eq_sum_firstHit_add_avoidHit M v s z w]
          _ = (∑ z ∈ Finset.univ.erase v,
                  ∑ r ∈ Finset.Icc 1 s, M.trans u z * (firstHit M v r z * stepDist M v (s - r) w)) +
                ∑ z ∈ Finset.univ.erase v, M.trans u z * avoidHit M v s z w := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun z _ => by
                  rw [mul_add, Finset.mul_sum]
          _ = (∑ r ∈ Finset.Icc 1 s,
                  (∑ z ∈ Finset.univ.erase v, M.trans u z * firstHit M v r z) *
                    stepDist M v (s - r) w) +
                avoidHit M v (s + 1) u w := by
                congr 1
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun r _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun z _ => by ring
          _ = (∑ r ∈ Finset.Icc 1 s, firstHit M v (r + 1) u * stepDist M v (s - r) w) +
                avoidHit M v (s + 1) u w := by
                congr 1
                refine Finset.sum_congr rfl fun r hr => ?_
                have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
                obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr1
                rfl
      rw [hrest]
      have hsplit : ∑ r ∈ Finset.Icc 1 (s + 1), firstHit M v r u * stepDist M v (s + 1 - r) w =
          firstHit M v 1 u * stepDist M v s w +
            ∑ r ∈ Finset.Icc 1 s, firstHit M v (r + 1) u * stepDist M v (s - r) w := by
        rw [show Finset.Icc 1 (s + 1) =
            insert 1 ((Finset.Icc 1 s).map ⟨Nat.succ, Nat.succ_injective⟩) by
          ext k
          simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_map,
            Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨h1, h2⟩
            rcases eq_or_lt_of_le h1 with rfl | hgt
            · exact Or.inl rfl
            · exact Or.inr ⟨k - 1, ⟨by omega, by omega⟩, by omega⟩
          · rintro (rfl | ⟨a, ⟨h1, h2⟩, rfl⟩) <;> omega]
        rw [Finset.sum_insert]
        · rw [Finset.sum_map]
          simp only [Function.Embedding.coeFn_mk, Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
        · simp only [Finset.mem_map, Finset.mem_Icc, Function.Embedding.coeFn_mk]
          rintro ⟨a, ⟨ha1, _⟩, ha2⟩
          omega
      rw [hsplit]
      dsimp only [firstHit]
      ring

/-- Special+typical single-return lower bound on `stepDist M v s w`. -/
theorem stepDist_ge_special_add_typ {n : ℕ} (M : StreamingThresholdChain n) (hn : 10 ≤ n)
    (v w : Fin n) (s : ℕ) :
    (if modeReturnPeriod M (by omega) v ≤ s then
        qEff M v * stepDist M v (s - modeReturnPeriod M (by omega) v) w else 0) +
      ∑ a : Fin (n ^ 18),
        (if a.val + 1 ≤ s then
          typStep M (by omega) v (a.val + 1) * stepDist M v (s - (a.val + 1)) w else 0) ≤
      stepDist M v s w := by
  let m := modeReturnPeriod M (by omega) v
  have hm_spec := modeReturnPeriod_spec M (by omega) v
  have hm_le18 : m ≤ n ^ 18 := by
    have h10 : 10 ≤ n ^ 17 := le_trans hn (Nat.le_self_pow (by norm_num) n)
    have h10n : 10 * n ≤ n ^ 18 := by
      calc 10 * n ≤ n ^ 17 * n := Nat.mul_le_mul_right n h10
        _ = n ^ 18 := by rw [← pow_succ]
    exact le_trans hm_spec.2.1 h10n
  have hren := stepDist_eq_sum_firstHit_add_avoidHit M v s v w
  have havoid := avoidHit_nonneg M v s v w
  have hge_icc :
      ∑ r ∈ Finset.Icc 1 (min s (n ^ 18)), retProb M v r * stepDist M v (s - r) w ≤
        stepDist M v s w := by
    have hsub : Finset.Icc 1 (min s (n ^ 18)) ⊆ Finset.Icc 1 s :=
      Finset.Icc_subset_Icc_right (Nat.min_le_left s (n ^ 18))
    have hle : ∑ r ∈ Finset.Icc 1 (min s (n ^ 18)), retProb M v r * stepDist M v (s - r) w ≤
        ∑ r ∈ Finset.Icc 1 s, firstHit M v r v * stepDist M v (s - r) w := by
      unfold retProb
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ =>
        mul_nonneg (firstHit_nonneg M v r v) (stepDist_nonneg M v (s - r) w)
    linarith
  have hrew_typ :
      ∑ a : Fin (n ^ 18),
          (if a.val + 1 ≤ s then
            typStep M (by omega) v (a.val + 1) * stepDist M v (s - (a.val + 1)) w else 0) =
        ∑ r ∈ Finset.Icc 1 (min s (n ^ 18)),
          typStep M (by omega) v r * stepDist M v (s - r) w := by
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij (fun a : Fin (n ^ 18) => a.val + 1) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      exact Finset.mem_Icc.mpr ⟨by omega, le_min ha a.isLt⟩
    · intro a₁ _ a₂ _ heq
      dsimp only at heq
      exact Fin.ext (by omega)
    · intro r hr
      have hr' := Finset.mem_Icc.mp hr
      have hr_le_s : r ≤ s := le_trans hr'.2 (Nat.min_le_left _ _)
      have hr_le_18 : r ≤ n ^ 18 := le_trans hr'.2 (Nat.min_le_right _ _)
      refine ⟨⟨r - 1, by omega⟩, ?_, by dsimp; omega⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · intro a _; rfl
  have hrew_spec :
      (if m ≤ s then qEff M v * stepDist M v (s - m) w else 0) =
        ∑ r ∈ Finset.Icc 1 (min s (n ^ 18)),
          (if r = m then qEff M v else 0) * stepDist M v (s - r) w := by
    have hite : ∀ r ∈ Finset.Icc 1 (min s (n ^ 18)),
        (if r = m then qEff M v else 0) * stepDist M v (s - r) w =
          if r = m then qEff M v * stepDist M v (s - m) w else 0 := fun r _ => by
      split_ifs with h
      · subst h; rfl
      · simp
    rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq']
    by_cases hms : m ≤ s
    · have hm_mem : m ∈ Finset.Icc 1 (min s (n ^ 18)) :=
        Finset.mem_Icc.mpr ⟨hm_spec.1, le_min hms hm_le18⟩
      simp [hms, hm_mem]
    · have hm_not : m ∉ Finset.Icc 1 (min s (n ^ 18)) := by
        intro hmem; exact hms (le_trans (Finset.mem_Icc.mp hmem).2 (Nat.min_le_left _ _))
      simp [hms, hm_not]
  rw [hrew_typ, hrew_spec, ← Finset.sum_add_distrib]
  have hsum_eq :
      ∑ r ∈ Finset.Icc 1 (min s (n ^ 18)),
          ((if r = m then qEff M v else 0) * stepDist M v (s - r) w +
            typStep M (by omega) v r * stepDist M v (s - r) w) =
        ∑ r ∈ Finset.Icc 1 (min s (n ^ 18)), retProb M v r * stepDist M v (s - r) w := by
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' := Finset.mem_Icc.mp hr
    rw [← add_mul, add_comm,
      typStep_add_special_eq_retProb M (by omega) v hr'.1
        (le_trans hr'.2 (Nat.min_le_right _ _))]
  rw [hsum_eq]
  exact hge_icc

-- Unrolling a geometric special-step inequality `g s + q * f (s - m) ≤ f s` for `m ≥ 1`.
private theorem unroll_special_steps (f g : ℕ → ℝ) (q : ℝ) (m : ℕ)
    (hm : 1 ≤ m) (hq : 0 ≤ q)
    (hstep : ∀ s, (if m ≤ s then q * f (s - m) else 0) + g s ≤ f s) :
    ∀ s : ℕ, ∑ k ∈ Finset.range (s + 1), (if k * m ≤ s then q ^ k * g (s - k * m) else 0) ≤ f s := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
      by_cases hms : m ≤ s
      · have hlt : s - m < s := by omega
        have hih := ih (s - m) hlt
        have hs := hstep s
        rw [ite_eq_left hms] at hs
        have hsplit :
            ∑ k ∈ Finset.range (s + 1), (if k * m ≤ s then q ^ k * g (s - k * m) else 0) =
              g s + q * ∑ k ∈ Finset.range (s - m + 1),
                (if k * m ≤ s - m then q ^ k * g (s - m - k * m) else 0) := by
          rw [Finset.sum_range_succ']
          simp only [Nat.zero_mul, Nat.zero_le, ite_true, pow_zero, one_mul, Nat.sub_zero]
          rw [add_comm]
          congr 1
          rw [Finset.mul_sum]
          have hzero :
              ∑ k ∈ Finset.range s,
                (if (k + 1) * m ≤ s then q ^ (k + 1) * g (s - (k + 1) * m) else 0) =
              ∑ k ∈ Finset.range (s - m + 1),
                (if (k + 1) * m ≤ s then q ^ (k + 1) * g (s - (k + 1) * m) else 0) := by
            symm
            refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hnot => ?_
            have hk_ge : s - m + 1 ≤ k := by
              simp only [Finset.mem_range] at hnot; omega
            have hbig : ¬ (k + 1) * m ≤ s := by
              have h1 : (s - m + 1) * m ≤ k * m := Nat.mul_le_mul_right m hk_ge
              have h2 : s - m + 1 ≤ (s - m + 1) * m := Nat.le_mul_of_pos_right _ hm
              have h3 : m ≤ 1 * m := by omega
              rw [Nat.add_mul, one_mul]
              omega
            rw [ite_eq_right hbig]
          rw [hzero]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hiff : (k + 1) * m ≤ s ↔ k * m ≤ s - m := by
            rw [Nat.add_mul, one_mul]; omega
          by_cases hk : k * m ≤ s - m
          · rw [ite_eq_left (hiff.mpr hk), ite_eq_left hk]
            have hsub : s - (k + 1) * m = s - m - k * m := by
              rw [Nat.add_mul, one_mul]; omega
            rw [hsub, pow_succ']
            ring
          · rw [ite_eq_right (mt hiff.mp hk), ite_eq_right hk, mul_zero]
        rw [hsplit]
        have hqmul := mul_le_mul_of_nonneg_left hih hq
        linarith
      · have honly0 :
            ∑ k ∈ Finset.range (s + 1), (if k * m ≤ s then q ^ k * g (s - k * m) else 0) = g s := by
          rw [Finset.sum_range_succ']
          simp only [Nat.zero_mul, Nat.zero_le, ite_true, pow_zero, one_mul, Nat.sub_zero]
          have hrest0 :
              ∑ k ∈ Finset.range s,
                (if (k + 1) * m ≤ s then q ^ (k + 1) * g (s - (k + 1) * m) else 0) = 0 := by
            refine Finset.sum_eq_zero fun k _ => ?_
            have hnot : ¬ (k + 1) * m ≤ s := by
              have : m ≤ (k + 1) * m := Nat.le_mul_of_pos_left m (Nat.succ_pos k)
              omega
            rw [ite_eq_right hnot]
          rw [hrest0, zero_add]
        rw [honly0]
        have hs := hstep s
        rw [ite_eq_right hms, zero_add] at hs
        exact hs

/-- Total duration `∑_{i : Fin r} (ℓ_i + 1)` of a tuple of `r` typical cycle lengths in `[1, B]`. -/
def typTupleSum {r B : ℕ} (ℓ : Fin r → Fin B) : ℕ :=
  ∑ i : Fin r, ((ℓ i).val + 1)

/-- Product weight `∏_{i : Fin r} τ(ℓ_i + 1)` of a tuple of `r` typical cycle lengths. -/
def typTupleWeight (τ : ℕ → ℝ) {r B : ℕ} (ℓ : Fin r → Fin B) : ℝ :=
  ∏ i : Fin r, τ ((ℓ i).val + 1)

/-- Exact mass `excursionMass B m q τ r d` of all interleaved sequences of `r` typical cycles
(lengths in `[1, B]`, weights `τ`) and any number `k ≥ 0` of special cycles (length `m`, weight `q`)
ending in the `r`-th typical cycle and having total duration `d`. -/
def excursionMass (B m : ℕ) (q : ℝ) (τ : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, d => if d = 0 then 1 else 0
  | r + 1, d =>
      ∑ k₀ ∈ Finset.range (d + 1),
        if k₀ * m ≤ d then
          q ^ k₀ * ∑ a : Fin B,
            if k₀ * m + (a.val + 1) ≤ d then
              τ (a.val + 1) * excursionMass B m q τ r (d - k₀ * m - (a.val + 1))
            else 0
        else 0

/-- `excursionMass` is nonnegative whenever `q ≥ 0` and `τ ≥ 0`. -/
theorem excursionMass_nonneg (B m : ℕ) (q : ℝ) (τ : ℕ → ℝ)
    (hq : 0 ≤ q) (hτ : ∀ a, 0 ≤ τ a) :
    ∀ r d : ℕ, 0 ≤ excursionMass B m q τ r d
  | 0, d => by dsimp only [excursionMass]; split_ifs <;> norm_num
  | r + 1, d => Finset.sum_nonneg fun k₀ _ => by
      split_ifs
      · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ => ?_)
        split_ifs
        · exact mul_nonneg (hτ _) (excursionMass_nonneg B m q τ hq hτ r _)
        · exact le_rfl
      · exact le_rfl

/-- **Multi-Excursion Renewal Inequality:**
For any `r : ℕ`, `s : ℕ`, and `v ∈ S` (satisfying `qEff M v ≤ retProb M v m_v`),
`∑_{d = 0}^s excursionMass (n^18) m_v (qEff M v) (typStep ...) r d * stepDist M v (s - d) w
≤ stepDist M v s w`. -/
theorem stepDist_ge_sum_excursionMass {n : ℕ} (M : StreamingThresholdChain n) (hn : 10 ≤ n)
    (v w : Fin n) (hq : qEff M v ≤ retProb M v (modeReturnPeriod M (by omega) v)) :
    ∀ (r s : ℕ),
      ∑ d ∈ Finset.range (s + 1),
          excursionMass (n ^ 18) (modeReturnPeriod M (by omega) v) (qEff M v)
            (typStep M (by omega) v) r d * stepDist M v (s - d) w ≤
        stepDist M v s w
  | 0, s => by
      rw [Finset.sum_eq_single 0]
      · simp [excursionMass]
      · intro d _ hd; simp [excursionMass, hd]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos s)) h0
  | r + 1, s => by
      let B := n ^ 18
      let m := modeReturnPeriod M (by omega) v
      let q := qEff M v
      let τ := typStep M (by omega) v
      have hm : 1 ≤ m := (modeReturnPeriod_spec M (by omega) v).1
      have hq_nn : 0 ≤ q := by
        unfold q qEff pSmall
        exact div_nonneg (Finset.sum_nonneg fun _ _ => retProb_nonneg M v _) (by positivity)
      have hτ_nn : ∀ a, 0 ≤ τ a := typStep_nonneg M (by omega) v hq
      -- First prove the exact convolution identity rewriting the `r+1` sum.
      have hconv :
          ∑ d ∈ Finset.range (s + 1), excursionMass B m q τ (r + 1) d * stepDist M v (s - d) w =
            ∑ k₀ ∈ Finset.range (s + 1),
              if k₀ * m ≤ s then
                q ^ k₀ * ∑ a : Fin B,
                  if a.val + 1 ≤ s - k₀ * m then
                    τ (a.val + 1) *
                      ∑ d' ∈ Finset.range (s - k₀ * m - (a.val + 1) + 1),
                        excursionMass B m q τ r d' *
                          stepDist M v (s - k₀ * m - (a.val + 1) - d') w
                  else 0
              else 0 := by
        -- Expand `excursionMass (r + 1) d`, swap `d` inside `(k₀, a)`, and reindex `d' = d - k₀*m - (a+1)`.
        have hexp : ∀ d ∈ Finset.range (s + 1),
            excursionMass B m q τ (r + 1) d * stepDist M v (s - d) w =
              ∑ k₀ ∈ Finset.range (s + 1), ∑ a : Fin B,
                if k₀ * m + (a.val + 1) ≤ d then
                  q ^ k₀ * τ (a.val + 1) *
                    excursionMass B m q τ r (d - k₀ * m - (a.val + 1)) * stepDist M v (s - d) w
                else 0 := by
          intro d hd
          have hds : d ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
          dsimp only [excursionMass]
          rw [Finset.sum_mul]
          have hsub :
              ∑ k₀ ∈ Finset.range (d + 1),
                (if k₀ * m ≤ d then
                  q ^ k₀ * ∑ a : Fin B,
                    if k₀ * m + (a.val + 1) ≤ d then
                      τ (a.val + 1) * excursionMass B m q τ r (d - k₀ * m - (a.val + 1))
                    else 0
                else 0) * stepDist M v (s - d) w =
              ∑ k₀ ∈ Finset.range (s + 1),
                (if k₀ * m ≤ d then
                  q ^ k₀ * ∑ a : Fin B,
                    if k₀ * m + (a.val + 1) ≤ d then
                      τ (a.val + 1) * excursionMass B m q τ r (d - k₀ * m - (a.val + 1))
                    else 0
                else 0) * stepDist M v (s - d) w := by
            refine Finset.sum_subset (Finset.range_mono (by omega)) fun k₀ _ hnot => ?_
            have hk_gt : d < k₀ := by simp only [Finset.mem_range] at hnot; omega
            have hbig : ¬ k₀ * m ≤ d := by
              have : k₀ ≤ k₀ * m := Nat.le_mul_of_pos_right k₀ hm
              omega
            simp [ite_eq_right hbig]
          rw [hsub]
          refine Finset.sum_congr rfl fun k₀ _ => ?_
          by_cases hk : k₀ * m ≤ d
          · rw [ite_eq_left hk, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            split_ifs <;> ring
          · rw [ite_eq_right hk, zero_mul]
            symm
            refine Finset.sum_eq_zero fun a _ => ?_
            have hnot : ¬ k₀ * m + (a.val + 1) ≤ d := by omega
            rw [ite_eq_right hnot]
        rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
        refine Finset.sum_congr rfl fun k₀ _ => ?_
        rw [Finset.sum_comm]
        by_cases hks : k₀ * m ≤ s
        · rw [ite_eq_left hks, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          by_cases has : a.val + 1 ≤ s - k₀ * m
          · rw [ite_eq_left has, ← mul_assoc, Finset.mul_sum]
            rw [← Finset.sum_filter]
            refine Finset.sum_nbij (fun d => d - k₀ * m - (a.val + 1)) ?_ ?_ ?_ ?_
            · intro d hd
              simp only [Finset.mem_filter, Finset.mem_range] at hd
              exact Finset.mem_range.mpr (by omega)
            · intro d₁ hd₁ d₂ hd₂ heq
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hd₁ hd₂
              dsimp only at heq
              omega
            · intro d' hd'
              simp only [Finset.mem_coe, Finset.mem_range] at hd'
              refine ⟨k₀ * m + (a.val + 1) + d', ?_, by dsimp; omega⟩
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
              omega
            · intro d hd
              simp only [Finset.mem_filter, Finset.mem_range] at hd
              have hsub : s - k₀ * m - (a.val + 1) - (d - k₀ * m - (a.val + 1)) = s - d := by
                omega
              rw [hsub]
              ring
          · rw [ite_eq_right has, mul_zero]
            refine Finset.sum_eq_zero fun d hd => ?_
            have hds : d ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
            have hnot : ¬ k₀ * m + (a.val + 1) ≤ d := by omega
            rw [ite_eq_right hnot]
        · rw [ite_eq_right hks]
          refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun d hd => ?_
          have hds : d ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
          have hnot : ¬ k₀ * m + (a.val + 1) ≤ d := by omega
          rw [ite_eq_right hnot]
      rw [hconv]
      -- Apply the induction hypothesis inside `(k₀, a)` and then `unroll_special_steps`.
      let g : ℕ → ℝ := fun u =>
        ∑ a : Fin B, if a.val + 1 ≤ u then τ (a.val + 1) * stepDist M v (u - (a.val + 1)) w else 0
      calc ∑ k₀ ∈ Finset.range (s + 1),
              (if k₀ * m ≤ s then
                q ^ k₀ * ∑ a : Fin B,
                  (if a.val + 1 ≤ s - k₀ * m then
                    τ (a.val + 1) *
                      ∑ d' ∈ Finset.range (s - k₀ * m - (a.val + 1) + 1),
                        excursionMass B m q τ r d' *
                          stepDist M v (s - k₀ * m - (a.val + 1) - d') w
                  else 0)
              else 0)
          ≤ ∑ k₀ ∈ Finset.range (s + 1),
              (if k₀ * m ≤ s then q ^ k₀ * g (s - k₀ * m) else 0) := by
              refine Finset.sum_le_sum fun k₀ _ => ?_
              split_ifs with hks
              · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (by positivity)
                split_ifs with has
                · exact mul_le_mul_of_nonneg_left
                    (stepDist_ge_sum_excursionMass M hn v w hq r (s - k₀ * m - (a.val + 1)))
                    (hτ_nn _)
                · exact le_rfl
              · exact le_rfl
        _ ≤ stepDist M v s w :=
              unroll_special_steps (fun u => stepDist M v u w) g q m hm hq_nn
                (fun u => stepDist_ge_special_add_typ M hn v w u) s

-- Hockey-stick binomial sum identity: `∑_{j=0}^k C(j + r, r) = C(k + r + 1, r + 1)`.
private theorem sum_range_choose_add (r : ℕ) :
    ∀ k : ℕ, ∑ j ∈ Finset.range (k + 1), (Nat.choose (j + r) r : ℝ) =
      (Nat.choose (k + r + 1) (r + 1) : ℝ)
  | 0 => by simp
  | k + 1 => by
      rw [Finset.sum_range_succ, sum_range_choose_add r k]
      have hch : Nat.choose (k + 1 + r + 1) (r + 1) =
          Nat.choose (k + r + 1) (r + 1) + Nat.choose (k + 1 + r) r := by
        rw [show k + 1 + r + 1 = (k + r + 1) + 1 by omega,
          show k + 1 + r = k + r + 1 by omega, Nat.choose_succ_succ, add_comm]
      exact_mod_cast hch.symm

/-- **Exact Stars-and-Bars Disintegration of `excursionMass`:**
For any `r ≥ 1` (`r = r' + 1`), `m ≥ 1`, and total duration `d`, `excursionMass B m q τ (r' + 1) d`
equals the exact sum over typical-step tuples `ℓ : Fin (r' + 1) → Fin B` and special counts `k ≤ d`
with `typTupleSum ℓ + k * m = d` of `C(k + r', r') * q ^ k * typTupleWeight τ ℓ`. -/
theorem excursionMass_eq_disintegrated (B m : ℕ) (hm : 1 ≤ m) (q : ℝ) (τ : ℕ → ℝ) :
    ∀ (r' d : ℕ),
      excursionMass B m q τ (r' + 1) d =
        ∑ ℓ : Fin (r' + 1) → Fin B,
          ∑ k ∈ Finset.range (d + 1),
            if typTupleSum ℓ + k * m = d then
              (Nat.choose (k + r') r' : ℝ) * q ^ k * typTupleWeight τ ℓ
            else 0
  | 0, d => by
      dsimp only [excursionMass]
      have heq :
          (∑ ℓ : Fin 1 → Fin B, ∑ k ∈ Finset.range (d + 1),
              if typTupleSum ℓ + k * m = d then
                (Nat.choose (k + 0) 0 : ℝ) * q ^ k * typTupleWeight τ ℓ
              else 0) =
            ∑ k ∈ Finset.range (d + 1), ∑ a : Fin B,
              if a.val + 1 + k * m = d then q ^ k * τ (a.val + 1) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin B)).symm]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hsum1 : typTupleSum ((Equiv.funUnique (Fin 1) (Fin B)).symm a) = a.val + 1 := by
          simp [typTupleSum]
        have hwt1 : typTupleWeight τ ((Equiv.funUnique (Fin 1) (Fin B)).symm a) = τ (a.val + 1) := by
          simp [typTupleWeight]
        rw [hsum1, hwt1]
        simp only [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
      rw [heq]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hkm : k * m ≤ d
      · rw [ite_eq_left hkm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases hka : k * m + (a.val + 1) ≤ d
        · rw [ite_eq_left hka]
          by_cases heq' : d - k * m - (a.val + 1) = 0
          · have hda : a.val + 1 + k * m = d := by omega
            rw [ite_eq_left heq', ite_eq_left hda, mul_one]
          · have hda : a.val + 1 + k * m ≠ d := by omega
            rw [ite_eq_right heq', ite_eq_right hda, mul_zero, mul_zero]
        · have hda : a.val + 1 + k * m ≠ d := by omega
          rw [ite_eq_right hka, ite_eq_right hda, mul_zero]
      · rw [ite_eq_right hkm]
        symm
        refine Finset.sum_eq_zero fun a _ => ?_
        have hda : a.val + 1 + k * m ≠ d := by omega
        rw [ite_eq_right hda]
  | r' + 1, d => by
      -- Unfold LHS one step via `excursionMass`.
      change (∑ k₀ ∈ Finset.range (d + 1),
            if k₀ * m ≤ d then
              q ^ k₀ * ∑ a : Fin B,
                if k₀ * m + (a.val + 1) ≤ d then
                  τ (a.val + 1) * excursionMass B m q τ (r' + 1) (d - k₀ * m - (a.val + 1))
                else 0
            else 0) = _
      have hlhs :
          (∑ k₀ ∈ Finset.range (d + 1),
            if k₀ * m ≤ d then
              q ^ k₀ * ∑ a : Fin B,
                if k₀ * m + (a.val + 1) ≤ d then
                  τ (a.val + 1) * excursionMass B m q τ (r' + 1) (d - k₀ * m - (a.val + 1))
                else 0
            else 0) =
          ∑ a : Fin B, ∑ ℓ' : Fin (r' + 1) → Fin B,
            ∑ k₀ ∈ Finset.range (d + 1), ∑ k' ∈ Finset.range (d + 1),
              if (a.val + 1) + typTupleSum ℓ' + (k₀ + k') * m = d then
                (Nat.choose (k' + r') r' : ℝ) * q ^ (k₀ + k') *
                  (τ (a.val + 1) * typTupleWeight τ ℓ')
              else 0 := by
        -- First rewrite the inner `excursionMass (r' + 1)` with `range (d + 1)` via IH.
        have hstep1 : ∀ k₀ ∈ Finset.range (d + 1),
            (if k₀ * m ≤ d then
              q ^ k₀ * ∑ a : Fin B,
                if k₀ * m + (a.val + 1) ≤ d then
                  τ (a.val + 1) * excursionMass B m q τ (r' + 1) (d - k₀ * m - (a.val + 1))
                else 0
            else 0) =
            ∑ a : Fin B, ∑ ℓ' : Fin (r' + 1) → Fin B, ∑ k' ∈ Finset.range (d + 1),
              if (a.val + 1) + typTupleSum ℓ' + (k₀ + k') * m = d then
                (Nat.choose (k' + r') r' : ℝ) * q ^ (k₀ + k') *
                  (τ (a.val + 1) * typTupleWeight τ ℓ')
              else 0 := by
          intro k₀ _
          by_cases hk₀ : k₀ * m ≤ d
          · rw [ite_eq_left hk₀, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            by_cases hka : k₀ * m + (a.val + 1) ≤ d
            · rw [ite_eq_left hka, excursionMass_eq_disintegrated B m hm q τ r' (d - k₀ * m - (a.val + 1))]
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun ℓ' _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              have hsub :
                  ∑ k' ∈ Finset.range (d - k₀ * m - (a.val + 1) + 1),
                    q ^ k₀ * (τ (a.val + 1) *
                      if typTupleSum ℓ' + k' * m = d - k₀ * m - (a.val + 1) then
                        (Nat.choose (k' + r') r' : ℝ) * q ^ k' * typTupleWeight τ ℓ'
                      else 0) =
                  ∑ k' ∈ Finset.range (d + 1),
                    if (a.val + 1) + typTupleSum ℓ' + (k₀ + k') * m = d then
                      (Nat.choose (k' + r') r' : ℝ) * q ^ (k₀ + k') *
                        (τ (a.val + 1) * typTupleWeight τ ℓ')
                    else 0 := by
                have hzero_ext :
                    ∑ k' ∈ Finset.range (d - k₀ * m - (a.val + 1) + 1),
                      (if (a.val + 1) + typTupleSum ℓ' + (k₀ + k') * m = d then
                        (Nat.choose (k' + r') r' : ℝ) * q ^ (k₀ + k') *
                          (τ (a.val + 1) * typTupleWeight τ ℓ')
                      else 0) =
                    ∑ k' ∈ Finset.range (d + 1),
                      (if (a.val + 1) + typTupleSum ℓ' + (k₀ + k') * m = d then
                        (Nat.choose (k' + r') r' : ℝ) * q ^ (k₀ + k') *
                          (τ (a.val + 1) * typTupleWeight τ ℓ')
                      else 0) := by
                  refine Finset.sum_subset (Finset.range_mono (by omega)) fun k' _ hnot => ?_
                  have hk'_gt : d - k₀ * m - (a.val + 1) < k' := by
                    simp only [Finset.mem_range] at hnot; omega
                  have hkm' : k' ≤ k' * m := Nat.le_mul_of_pos_right k' hm
                  have hne : (a.val + 1) + typTupleSum ℓ' + (k₀ + k') * m ≠ d := by
                    rw [Nat.add_mul]; omega
                  rw [ite_eq_right hne]
                rw [← hzero_ext]
                refine Finset.sum_congr rfl fun k' _ => ?_
                have hiff : typTupleSum ℓ' + k' * m = d - k₀ * m - (a.val + 1) ↔
                    (a.val + 1) + typTupleSum ℓ' + (k₀ + k') * m = d := by
                  rw [Nat.add_mul]; omega
                by_cases hc : typTupleSum ℓ' + k' * m = d - k₀ * m - (a.val + 1)
                · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc), pow_add]
                  ring
                · rw [ite_eq_right hc, ite_eq_right (mt hiff.mpr hc), mul_zero, mul_zero]
              exact hsub
            · rw [ite_eq_right hka, mul_zero]
              symm
              refine Finset.sum_eq_zero fun ℓ' _ => Finset.sum_eq_zero fun k' _ => ?_
              have hne : (a.val + 1) + typTupleSum ℓ' + (k₀ + k') * m ≠ d := by
                rw [Nat.add_mul]; omega
              rw [ite_eq_right hne]
          · rw [ite_eq_right hk₀]
            symm
            refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun ℓ' _ =>
              Finset.sum_eq_zero fun k' _ => ?_
            have hne : (a.val + 1) + typTupleSum ℓ' + (k₀ + k') * m ≠ d := by
              rw [Nat.add_mul]; omega
            rw [ite_eq_right hne]
        rw [Finset.sum_congr rfl hstep1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      rw [hlhs]
      -- On the RHS, split `ℓ : Fin (r' + 2) → Fin B` via `Fin.consEquiv`.
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (r' + 2) => Fin B))]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun ℓ' _ => ?_
      have hsum_cons : typTupleSum (Fin.cons a ℓ') = (a.val + 1) + typTupleSum ℓ' := by
        simp [typTupleSum, Fin.sum_univ_succ]
      have hwt_cons : typTupleWeight τ (Fin.cons a ℓ') = τ (a.val + 1) * typTupleWeight τ ℓ' := by
        simp [typTupleWeight, Fin.prod_univ_succ]
      have hcons_eq : Fin.consEquiv (fun _ : Fin (r' + 2) => Fin B) (a, ℓ') = Fin.cons a ℓ' := rfl
      rw [hcons_eq, hsum_cons, hwt_cons]
      -- Collapse `(k₀, k')` into `k = k₀ + k'` via hockey-stick `sum_range_choose_add`.
      let S_const := (a.val + 1) + typTupleSum ℓ'
      let W_const := τ (a.val + 1) * typTupleWeight τ ℓ'
      have hcollapse :
          ∑ k₀ ∈ Finset.range (d + 1), ∑ k' ∈ Finset.range (d + 1),
              (if S_const + (k₀ + k') * m = d then
                (Nat.choose (k' + r') r' : ℝ) * q ^ (k₀ + k') * W_const
              else 0) =
            ∑ k ∈ Finset.range (d + 1),
              if S_const + k * m = d then
                (Nat.choose (k + (r' + 1)) (r' + 1) : ℝ) * q ^ k * W_const
              else 0 := by
        have hstep_k : ∀ k ∈ Finset.range (d + 1),
            (if S_const + k * m = d then
              (Nat.choose (k + (r' + 1)) (r' + 1) : ℝ) * q ^ k * W_const
            else 0) =
            ∑ k' ∈ Finset.range (k + 1),
              if S_const + k * m = d then
                (Nat.choose (k' + r') r' : ℝ) * q ^ k * W_const
              else 0 := fun k _ => by
          by_cases hc : S_const + k * m = d
          · rw [ite_eq_left hc]
            simp only [ite_eq_left hc, ← Finset.sum_mul]
            congr 2
            rw [sum_range_choose_add r' k]
            rw [show k + (r' + 1) = k + r' + 1 by omega]
          · simp [ite_eq_right hc]
        rw [Finset.sum_congr rfl hstep_k]
        -- Reindex `(k₀, k')` with `k₀ + k' ≤ d` into `(k = k₀ + k', k')`.
        rw [← Finset.sum_product']
        have hfilt_eq :
            ∑ p ∈ (Finset.range (d + 1) ×ˢ Finset.range (d + 1)).filter
                (fun p : ℕ × ℕ => p.1 + p.2 ≤ d),
              (if S_const + (p.1 + p.2) * m = d then
                (Nat.choose (p.2 + r') r' : ℝ) * q ^ (p.1 + p.2) * W_const
              else 0) =
            ∑ p ∈ Finset.range (d + 1) ×ˢ Finset.range (d + 1),
              (if S_const + (p.1 + p.2) * m = d then
                (Nat.choose (p.2 + r') r' : ℝ) * q ^ (p.1 + p.2) * W_const
              else 0) := by
          refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot => ?_
          have hgt : d < p.1 + p.2 := by
            simp only [Finset.mem_filter] at hnot
            exact Nat.lt_of_not_ge fun hle => hnot ⟨hp, hle⟩
          have hmul_ge : p.1 + p.2 ≤ (p.1 + p.2) * m := Nat.le_mul_of_pos_right _ hm
          have hne : S_const + (p.1 + p.2) * m ≠ d := by omega
          rw [ite_eq_right hne]
        rw [← hfilt_eq]
        symm
        have hsig :
            (∑ x ∈ Finset.range (d + 1), ∑ k' ∈ Finset.range (x + 1),
                if S_const + x * m = d then
                  (Nat.choose (k' + r') r' : ℝ) * q ^ x * W_const
                else 0) =
            ∑ x ∈ (Finset.range (d + 1)).sigma (fun k => Finset.range (k + 1)),
              if S_const + x.1 * m = d then
                (Nat.choose (x.2 + r') r' : ℝ) * q ^ x.1 * W_const
              else 0 :=
          (Finset.sum_sigma (Finset.range (d + 1)) (fun k => Finset.range (k + 1))
            (fun x : Σ _ : ℕ, ℕ =>
              if S_const + x.1 * m = d then
                (Nat.choose (x.2 + r') r' : ℝ) * q ^ x.1 * W_const
              else 0)).symm
        rw [hsig]
        refine Finset.sum_nbij (fun x : Σ _ : ℕ, ℕ => (x.1 - x.2, x.2)) ?_ ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_sigma, Finset.mem_range] at hx
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          omega
        · intro x₁ hx₁ x₂ hx₂ heq
          simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hx₁ hx₂
          dsimp only at heq
          have h1 : x₁.1 - x₁.2 = x₂.1 - x₂.2 := congrArg Prod.fst heq
          have h2 : x₁.2 = x₂.2 := congrArg Prod.snd heq
          cases x₁; cases x₂
          dsimp only at h1 h2 hx₁ hx₂
          subst h2
          congr
          omega
        · intro p hp
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
          refine ⟨⟨p.1 + p.2, p.2⟩, ?_, ?_⟩
          · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]; omega
          · ext
            · dsimp only; omega
            · rfl
        · intro x hx
          simp only [Finset.mem_sigma, Finset.mem_range] at hx
          have hadd : x.1 - x.2 + x.2 = x.1 := by omega
          simp only [hadd]
      exact hcollapse

/-- Exact survival probability of event `E_v` (all cycles before the `n^14`-th typical step have
length `≤ n^18`): `pEv M v = ((1 - n⁻²) p_small / (1 - q_eff)) ^ (n ^ 14)`. -/
noncomputable def pEv {n : ℕ} (M : StreamingThresholdChain n) (v : Fin n) : ℝ :=
  (((1 - 1 / (n : ℝ) ^ 2) * pSmall M v) / (1 - qEff M v)) ^ (n ^ 14)

/-- Conditional distribution of the `n ^ 14`-tuple of typical cycle lengths given `(x_t = v, E_v)`. -/
noncomputable def pTyp {n : ℕ} (M : StreamingThresholdChain n) (hn : 1 ≤ n) (v : Fin n)
    (ℓ : Fin (n ^ 14) → Fin (n ^ 18)) : ℝ :=
  typTupleWeight (typStep M hn v) ℓ / ((1 - 1 / (n : ℝ) ^ 2) * pSmall M v) ^ (n ^ 14)

-- Elementary Bernoulli inequality `(1 - x)^k ≥ 1 - k * x` for `0 ≤ x ≤ 1`.
private theorem bernoulli_one_sub_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ k : ℕ, 1 - (k : ℝ) * x ≤ (1 - x) ^ k
  | 0 => by simp
  | k + 1 => by
      have ih := bernoulli_one_sub_pow hx0 hx1 k
      rw [pow_succ]
      have h1mx : 0 ≤ 1 - x := by linarith
      have hmul : (1 - (k : ℝ) * x) * (1 - x) ≤ (1 - x) ^ k * (1 - x) :=
        mul_le_mul_of_nonneg_right ih h1mx
      have hkx : (0 : ℝ) ≤ (k : ℝ) * x * x := by positivity
      push_cast
      nlinarith

/-- Exact `pEv ≥ 99/100` bound for every `v` with `pSmall M v ≥ 1 - n⁻¹⁶` and `n ≥ 1000`. -/
theorem pEv_ge_99_div_100 {n : ℕ} (M : StreamingThresholdChain n) (hn : 1000 ≤ n) (v : Fin n)
    (hp : 1 - 1 / (n : ℝ) ^ 16 ≤ pSmall M v) :
    (99 / 100 : ℝ) ≤ pEv M v := by
  have hp_le : pSmall M v ≤ 1 := by
    have hc := firstHit_sum_add_noHit M v (n ^ 18) v
    have hnn := noHit_nonneg M v (n ^ 18) v
    unfold pSmall retProb; linarith
  have hq_le : qEff M v ≤ 1 / (n : ℝ) ^ 2 := by
    unfold qEff
    exact div_le_div_of_nonneg_right hp_le (by positivity)
  have h1mq : (1 / 2 : ℝ) ≤ 1 - qEff M v := by
    have h1n2 : (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    linarith
  have hbase_ge : 1 - 2 / (n : ℝ) ^ 16 ≤
      ((1 - 1 / (n : ℝ) ^ 2) * pSmall M v) / (1 - qEff M v) := by
    have hden_pos : (0 : ℝ) < 1 - qEff M v := by linarith
    have hsub : 1 - ((1 - 1 / (n : ℝ) ^ 2) * pSmall M v) / (1 - qEff M v) =
        (1 - pSmall M v) / (1 - qEff M v) := by
      have hne_d : 1 - qEff M v ≠ 0 := ne_of_gt hden_pos
      rw [one_sub_div hne_d]
      congr 1
      unfold qEff
      ring
    have hle : (1 - pSmall M v) / (1 - qEff M v) ≤ 2 / (n : ℝ) ^ 16 := by
      rw [div_le_div_iff₀ hden_pos (by positivity)]
      have h1mp : 1 - pSmall M v ≤ 1 / (n : ℝ) ^ 16 := by linarith
      have hmul : (1 - pSmall M v) * (n : ℝ) ^ 16 ≤ 1 := by
        have := mul_le_mul_of_nonneg_right h1mp (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 16)
        have hne : (n : ℝ) ^ 16 ≠ 0 := by positivity
        field_simp [hne] at this
        linarith
      linarith
    linarith
  have hx1 : (2 : ℝ) / (n : ℝ) ^ 16 ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
    calc (2 : ℝ) ≤ (n : ℝ) := this
      _ ≤ (n : ℝ) ^ 16 := le_self_pow₀ (by linarith) (by norm_num)
  have hbern : 1 - (n ^ 14 : ℝ) * (2 / (n : ℝ) ^ 16) ≤ (1 - 2 / (n : ℝ) ^ 16) ^ (n ^ 14) := by
    have hb := bernoulli_one_sub_pow (by positivity : (0 : ℝ) ≤ 2 / (n : ℝ) ^ 16) hx1 (n ^ 14)
    push_cast at hb ⊢
    exact hb
  have hpow_mono : (1 - 2 / (n : ℝ) ^ 16) ^ (n ^ 14) ≤ pEv M v := by
    unfold pEv
    exact pow_le_pow_left₀ (by linarith) hbase_ge (n ^ 14)
  have hfinal : (99 / 100 : ℝ) ≤ 1 - (n ^ 14 : ℝ) * (2 / (n : ℝ) ^ 16) := by
    have hne : (n : ℝ) ≠ 0 := by positivity
    have hsimp : (n ^ 14 : ℝ) * (2 / (n : ℝ) ^ 16) = 2 / (n : ℝ) ^ 2 := by
      field_simp [hne]
    rw [hsimp]
    have h2 : 2 / (n : ℝ) ^ 2 ≤ 1 / 100 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    linarith
  exact le_trans hfinal (le_trans hbern hpow_mono)

/-- `pTyp M hn v` is a valid probability distribution over `Fin (n ^ 14) → Fin (n ^ 18)` for every
`v ∈ S` (`n ≥ 1000`). -/
theorem pTyp_prob {n : ℕ} (M : StreamingThresholdChain n) (hn : 1000 ≤ n) (v : Fin n)
    (h10 : (1 / 2 : ℝ) ≤ ∑ r ∈ Finset.Icc 1 (10 * n), retProb M v r)
    (hp : 1 - 1 / (n : ℝ) ^ 16 ≤ pSmall M v) :
    (∀ ℓ, 0 ≤ pTyp M (by omega) v ℓ) ∧ ∑ ℓ, pTyp M (by omega) v ℓ = 1 := by
  have hq : qEff M v ≤ retProb M v (modeReturnPeriod M (by omega) v) :=
    qEff_le_retProb_mode M (by omega) v h10
  have hp_pos : (0 : ℝ) < pSmall M v := by
    have h1 : (1 : ℝ) / (n : ℝ) ^ 16 < 1 := by
      rw [div_lt_one (by positivity)]
      exact one_lt_pow₀ (by exact_mod_cast (by omega : 1 < n)) (by norm_num)
    linarith
  have hfac_pos : (0 : ℝ) < (1 - 1 / (n : ℝ) ^ 2) * pSmall M v := by
    refine mul_pos ?_ hp_pos
    have h1 : (1 : ℝ) / (n : ℝ) ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]
      exact one_lt_pow₀ (by exact_mod_cast (by omega : 1 < n)) (by norm_num)
    linarith
  refine ⟨fun ℓ => div_nonneg (Finset.prod_nonneg fun i _ => typStep_nonneg M (by omega) v hq _)
      (by positivity), ?_⟩
  unfold pTyp
  rw [← Finset.sum_div]
  have hsum_prod :
      ∑ ℓ : Fin (n ^ 14) → Fin (n ^ 18), typTupleWeight (typStep M (by omega) v) ℓ =
        ((1 - 1 / (n : ℝ) ^ 2) * pSmall M v) ^ (n ^ 14) := by
    unfold typTupleWeight
    rw [← Fintype.prod_sum (fun (_ : Fin (n ^ 14)) (a : Fin (n ^ 18)) =>
      typStep M (by omega) v (a.val + 1))]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    have hbij : ∑ a : Fin (n ^ 18), typStep M (by omega) v (a.val + 1) =
        ∑ r ∈ Finset.Icc 1 (n ^ 18), typStep M (by omega) v r := by
      refine Finset.sum_nbij (fun a : Fin (n ^ 18) => a.val + 1) ?_ ?_ ?_ ?_
      · intro a _; exact Finset.mem_Icc.mpr ⟨by omega, a.isLt⟩
      · intro a₁ _ a₂ _ h; dsimp only at h; exact Fin.ext (by omega)
      · intro r hr
        have hr' := Finset.mem_Icc.mp hr
        exact ⟨⟨r - 1, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), by dsimp; omega⟩
      · intro a _; rfl
    rw [hbij, typStep_sum M (by omega) v]
  rw [hsum_prod, div_self (by positivity)]

/-- **Repaired `Lemma 3.2` (Explicit `n¹⁸` Bound + Chebyshev on `Bin(n¹⁵, 1/2)`):**
For `n ≥ 200`, in `M = n ^ 15` independent return cycles each having `P[C_i ≤ n^18] ≥ 1 - n⁻¹⁶`
and conditional typical probability `p_typ ≥ 1/2`:
1. The union bound gives `P[∀ i ≤ n¹⁵, C_i ≤ n¹⁸] ≥ 1 - 1/n` (repairing the paper's `n¹⁷` typo).
2. By Chebyshev's inequality on `Bin(n¹⁵, 1/2)`, `P[Bin(n¹⁵, 1/2) ≥ n¹⁴] ≥ 1 - 1/n`, and
   `(1 - 1/n) ^ 2 ≥ 99 / 100`. -/
theorem ggs23_lemma_3_2_chebyshev (n : ℕ) (hn : 200 ≤ n) (p_small : ℝ)
    (hp_ge : 1 - 1 / (n : ℝ) ^ 16 ≤ p_small) :
    1 - 1 / (n : ℝ) ≤ p_small ^ (n ^ 15) ∧
    (∑ k ∈ (Finset.range (n ^ 15 + 1)).filter (fun k => k < n ^ 14),
        (Nat.choose (n ^ 15) k : ℝ) * (1 / 2 : ℝ) ^ (n ^ 15)) ≤ 1 / (n : ℝ) ∧
    (99 / 100 : ℝ) ≤ (1 - 1 / (n : ℝ)) * (1 - 1 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge200 : (200 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  -- Part 1: Bernoulli `(1 - n⁻¹⁶)^(n^15) ≥ 1 - 1/n`.
  have hpart1 : 1 - 1 / (n : ℝ) ≤ p_small ^ (n ^ 15) := by
    have hx1 : (1 : ℝ) / (n : ℝ) ^ 16 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact one_le_pow₀ (by linarith)
    have hb := bernoulli_one_sub_pow (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 16) hx1 (n ^ 15)
    have hsimp : (n ^ 15 : ℝ) * (1 / (n : ℝ) ^ 16) = 1 / (n : ℝ) := by
      have hne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      field_simp [hne]
    have hmono : (1 - 1 / (n : ℝ) ^ 16) ^ (n ^ 15) ≤ p_small ^ (n ^ 15) :=
      pow_le_pow_left₀ (by linarith) hp_ge (n ^ 15)
    push_cast at hb
    linarith
  -- Part 2: Exact variance of `Bin(M, 1/2)` is `M / 4`, then Chebyshev.
  have hvar : ∀ M : ℕ,
      ∑ k ∈ Finset.range (M + 1),
          ((k : ℝ) - (M : ℝ) / 2) ^ 2 * ((Nat.choose M k : ℝ) * (1 / 2 : ℝ) ^ M) =
        (M : ℝ) / 4 := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
        -- Split `C(M+1, k) = C(M, k) + C(M, k-1)` via `Finset.sum_range_succ`.
        have hstep :
            ∑ k ∈ Finset.range (M + 2),
              ((k : ℝ) - ((M + 1 : ℕ) : ℝ) / 2) ^ 2 *
                ((Nat.choose (M + 1) k : ℝ) * (1 / 2 : ℝ) ^ (M + 1)) =
            (1 / 2 : ℝ) * ∑ k ∈ Finset.range (M + 1),
              (((k : ℝ) - (M : ℝ) / 2) - 1 / 2) ^ 2 *
                ((Nat.choose M k : ℝ) * (1 / 2 : ℝ) ^ M) +
            (1 / 2 : ℝ) * ∑ k ∈ Finset.range (M + 1),
              (((k : ℝ) - (M : ℝ) / 2) + 1 / 2) ^ 2 *
                ((Nat.choose M k : ℝ) * (1 / 2 : ℝ) ^ M) := by
          rw [Finset.sum_range_succ']
          simp only [Nat.cast_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
          have hchoose : ∀ k ∈ Finset.range (M + 1),
              ((k + 1 : ℕ) - ((M + 1 : ℕ) : ℝ) / 2) ^ 2 *
                ((Nat.choose (M + 1) (k + 1) : ℝ) * (1 / 2 : ℝ) ^ (M + 1)) =
              (1 / 2 : ℝ) * (((k + 1 : ℕ) - (M : ℝ) / 2 - 1 / 2) ^ 2 *
                ((Nat.choose M (k + 1) : ℝ) * (1 / 2 : ℝ) ^ M)) +
              (1 / 2 : ℝ) * (((k : ℝ) - (M : ℝ) / 2 + 1 / 2) ^ 2 *
                ((Nat.choose M k : ℝ) * (1 / 2 : ℝ) ^ M)) := fun k _ => by
            rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]
            push_cast
            ring
          rw [Finset.sum_congr rfl hchoose, Finset.sum_add_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum]
          have hshift :
              (1 / 2 : ℝ) * ∑ k ∈ Finset.range (M + 1),
                (((k : ℝ) - (M : ℝ) / 2) - 1 / 2) ^ 2 *
                  ((Nat.choose M k : ℝ) * (1 / 2 : ℝ) ^ M) =
              (1 / 2 : ℝ) * ∑ k ∈ Finset.range (M + 1),
                (((k + 1 : ℕ) - (M : ℝ) / 2 - 1 / 2) ^ 2 *
                  ((Nat.choose M (k + 1) : ℝ) * (1 / 2 : ℝ) ^ M)) +
              (0 - ((M + 1 : ℕ) : ℝ) / 2) ^ 2 * (1 / 2 : ℝ) ^ (M + 1) := by
            rw [Finset.sum_range_succ' (f := fun k =>
              (((k : ℝ) - (M : ℝ) / 2) - 1 / 2) ^ 2 *
                ((Nat.choose M k : ℝ) * (1 / 2 : ℝ) ^ M))]
            rw [Finset.sum_range_succ (f := fun k =>
              (((k + 1 : ℕ) - (M : ℝ) / 2 - 1 / 2) ^ 2 *
                ((Nat.choose M (k + 1) : ℝ) * (1 / 2 : ℝ) ^ M)))]
            simp only [Nat.choose_succ_self, Nat.cast_zero, zero_mul, mul_zero, add_zero,
              Nat.choose_zero_right, Nat.cast_one, one_mul, pow_succ]
            push_cast
            ring
          linarith
        rw [hstep]
        have hcomb :
            (1 / 2 : ℝ) * ∑ k ∈ Finset.range (M + 1),
              (((k : ℝ) - (M : ℝ) / 2) - 1 / 2) ^ 2 *
                ((Nat.choose M k : ℝ) * (1 / 2 : ℝ) ^ M) +
            (1 / 2 : ℝ) * ∑ k ∈ Finset.range (M + 1),
              (((k : ℝ) - (M : ℝ) / 2) + 1 / 2) ^ 2 *
                ((Nat.choose M k : ℝ) * (1 / 2 : ℝ) ^ M) =
            (∑ k ∈ Finset.range (M + 1),
              ((k : ℝ) - (M : ℝ) / 2) ^ 2 * ((Nat.choose M k : ℝ) * (1 / 2 : ℝ) ^ M)) +
            (1 / 4 : ℝ) * ∑ k ∈ Finset.range (M + 1),
              (Nat.choose M k : ℝ) * (1 / 2 : ℝ) ^ M := by
          rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hcomb, ih]
        have hbin : ∑ k ∈ Finset.range (M + 1), (Nat.choose M k : ℝ) * (1 / 2 : ℝ) ^ M = 1 := by
          rw [← Finset.sum_mul]
          have hsum := Nat.sum_range_choose M
          have hsumR : ∑ k ∈ Finset.range (M + 1), (Nat.choose M k : ℝ) = (2 : ℝ) ^ M := by
            exact_mod_cast hsum
          rw [hsumR, ← mul_pow]
          norm_num
        rw [hbin]
        push_cast
        ring
  have hpart2 :
      (∑ k ∈ (Finset.range (n ^ 15 + 1)).filter (fun k => k < n ^ 14),
        (Nat.choose (n ^ 15) k : ℝ) * (1 / 2 : ℝ) ^ (n ^ 15)) ≤ 1 / (n : ℝ) := by
    let M := n ^ 15
    have hdev : ∀ k ∈ (Finset.range (M + 1)).filter (fun k => k < n ^ 14),
        ((M : ℝ) / 4) ^ 2 ≤ ((k : ℝ) - (M : ℝ) / 2) ^ 2 := by
      intro k hk
      have hklt : k < n ^ 14 := (Finset.mem_filter.mp hk).2
      have hM : (M : ℝ) = (n : ℝ) * (n ^ 14 : ℝ) := by
        dsimp only [M]; push_cast; ring
      have hkle : (k : ℝ) ≤ (M : ℝ) / 4 := by
        have hkR : (k : ℝ) ≤ (n ^ 14 : ℝ) := by exact_mod_cast le_of_lt hklt
        have hn4 : (4 : ℝ) ≤ (n : ℝ) := by linarith
        nlinarith [show (0 : ℝ) ≤ (n ^ 14 : ℝ) by positivity]
      nlinarith
    have hmul : ((M : ℝ) / 4) ^ 2 *
        (∑ k ∈ (Finset.range (M + 1)).filter (fun k => k < n ^ 14),
          (Nat.choose M k : ℝ) * (1 / 2 : ℝ) ^ M) ≤ (M : ℝ) / 4 := by
      rw [Finset.mul_sum]
      calc ∑ k ∈ (Finset.range (M + 1)).filter (fun k => k < n ^ 14),
              ((M : ℝ) / 4) ^ 2 * ((Nat.choose M k : ℝ) * (1 / 2 : ℝ) ^ M)
          ≤ ∑ k ∈ (Finset.range (M + 1)).filter (fun k => k < n ^ 14),
              ((k : ℝ) - (M : ℝ) / 2) ^ 2 * ((Nat.choose M k : ℝ) * (1 / 2 : ℝ) ^ M) :=
              Finset.sum_le_sum fun k hk =>
                mul_le_mul_of_nonneg_right (hdev k hk) (by positivity)
        _ ≤ ∑ k ∈ Finset.range (M + 1),
              ((k : ℝ) - (M : ℝ) / 2) ^ 2 * ((Nat.choose M k : ℝ) * (1 / 2 : ℝ) ^ M) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
                by positivity
        _ = (M : ℝ) / 4 := hvar M
    have hMpos : (0 : ℝ) < (M : ℝ) := by dsimp [M]; positivity
    have hle4 : (∑ k ∈ (Finset.range (M + 1)).filter (fun k => k < n ^ 14),
          (Nat.choose M k : ℝ) * (1 / 2 : ℝ) ^ M) ≤ 4 / (M : ℝ) := by
      have hsq_pos : (0 : ℝ) < ((M : ℝ) / 4) ^ 2 := by positivity
      have h' : ((M : ℝ) / 4) ^ 2 *
          (∑ k ∈ (Finset.range (M + 1)).filter (fun k => k < n ^ 14),
            (Nat.choose M k : ℝ) * (1 / 2 : ℝ) ^ M) ≤ ((M : ℝ) / 4) ^ 2 * (4 / (M : ℝ)) := by
        have heq : ((M : ℝ) / 4) ^ 2 * (4 / (M : ℝ)) = (M : ℝ) / 4 := by
          field_simp [ne_of_gt hMpos]
        linarith
      exact le_of_mul_le_mul_left h' hsq_pos
    have h4M : 4 / (M : ℝ) ≤ 1 / (n : ℝ) := by
      rw [div_le_div_iff₀ hMpos hn_pos]
      have h4n : 4 * (n : ℝ) ≤ (n : ℝ) ^ 15 := by
        have h14 : (4 : ℝ) ≤ (n : ℝ) ^ 14 := by
          calc (4 : ℝ) ≤ (n : ℝ) := by linarith
            _ ≤ (n : ℝ) ^ 14 := le_self_pow₀ (by linarith) (by norm_num)
        calc 4 * (n : ℝ) ≤ (n : ℝ) ^ 14 * (n : ℝ) :=
              mul_le_mul_of_nonneg_right h14 (le_of_lt hn_pos)
          _ = (n : ℝ) ^ 15 := by ring
      dsimp only [M]; push_cast; linarith
    exact le_trans hle4 h4M
  -- Part 3: `(1 - 1/n)^2 ≥ 99/100` for `n ≥ 200`.
  have hpart3 : (99 / 100 : ℝ) ≤ (1 - 1 / (n : ℝ)) * (1 - 1 / (n : ℝ)) := by
    have h1n : 1 / (n : ℝ) ≤ 1 / 200 :=
      one_div_le_one_div_of_le (by norm_num) hn_ge200
    nlinarith
  exact ⟨hpart1, hpart2, hpart3⟩

end PNP.GGS23MarkovCycleDecompositionCore
