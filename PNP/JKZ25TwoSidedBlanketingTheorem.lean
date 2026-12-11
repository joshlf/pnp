/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.JKZ25LinearHashPotentialCore
import PNP.JKZ25DoublingMartingaleTailCore
import PNP.BalancedAllocationsLayeredInductionCore
import PNP.BCP83MarkovLogSpaceCore
import PNP.HeytingFPBinaryBridge
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Sided Blanketing Theorem, Compensated Stride Martingale, & System Bridges (`JKZ '25` §6)

This module formalizes Section 6 (two-sided linear-hash blanketing bounds `m = Ω(n log n)`) of
Michael Jaber, Vinayak M. Kumar, and David Zuckerman, *"Linear Hashing Is Optimal"* (*STOC 2025*,
`doi:10.1145/3717823.3718208`; ECCC TR25-064; `doi:10.48550/arXiv.2505.14061`), repairs both
critical defects `[JKZ25-E4]` and `[JKZ25-E5]` in Section 6, and constructs concrete bridges to
balanced allocations, `ProbLogSpaceMachine`, and clocked `BinaryMachine` transducers:

1. **`[JKZ25-E5]` Doob Counterexample & Compensated Stride Martingale (`Section 1`):**
   - Exhibits the exact 3-state Markov chain (`jkz25_e5_doob_martingale_counterexample`) with
     `X₀ = 3/5`, `k* = 6` satisfying `0 ≤ X_i < 1` and `E[X_{i+1} | X_{≤i}] ≤ X_i^2`, yet its
     Doob martingale `Y_i := E[f | X_{≤i}]` satisfies `|Y₁(9/10) - Y₀| = 1330 / 729 > 1`, refuting
     the published bounded-differences claim `|Y_{i+1} - Y_i| ≤ 1` in `Lemma 7`.
   - Replaces the Doob martingale cleanly with the **compensated stride martingale**
     `M_t := ∑_{j=1}^t (1_{stride(j)} - p_j)` (`compStrideDelta`), where `p_j ≥ 1/3` and
     `|1_{stride(j)} - p_j| ≤ 1` holds deterministically, plugging into
     `SupermarketMeanFieldDoublyExpTheorem.{azuma_hoeffding_mgf, azuma_hoeffding_martingale}`.
2. **`[JKZ25-E4]` Counterexamples & Repaired `Lemma 7` (`Section 2`):**
   - Formalizes `jkz25_e4_lem7_l1122_counterexample`, exhibiting both the deterministic failure at
     `s = 1, X₀ = 99/100, ε = 1/4` (`s ≤ k*`) and the published arithmetic reversal at
     `X₀ = 9999/10000, ε = 1/4, s = 470` (`1/128 < 2^{-C_ε 2^470}`).
   - Proves the repaired **Lemma 7** (`jkz25_lemma7_subhalf_potential_tail`) for `s ≥ k* + 1`.
3. **Uniform Matrix Composition & Repaired `Theorem 12 / Theorem 4` (`Section 3`):**
   - Proves exact distribution preservation under `compF2Map h₂ h₁` (`h₁ ∼ F2LinearMap u t`,
     `h₂ ∼ SurjF2LinearMap t ℓ`), pairwise collision Markov (`t := Nat.clog 2 (Nat.ceil (4m/ε))`),
     `[JKZ25-E4]` `<` vs. `≤` bin-density transfer and `C₂ = 7 √(2 / ε) + 2` constant repair, and
     the complete **Theorem 12** two-sided blanketing bound (`jkz25_theorem12_two_sided_blanketing`).
4. **Live Bridges (`Section 4`):**
   - Bridges to `PNP.BalancedAllocationsLayeredInductionCore` (`d = 1` vs `d ≥ 2` exponential chasm),
     `PNP.BCP83MarkovLogSpaceCore.ProbLogSpaceMachine` (exact `O(u * 2^ℓ)`-state log-space streaming
     linear-hash tester with `acceptProb = 1 / 2^ℓ`), and `PNP.HeytingFPBinaryBridge.BMPolyTimeFn`
     (uniform clocked `BinaryMachine` transducer computing `evalF2 M x` for all `u, ℓ, M, x`).
-/

set_option autoImplicit false

namespace PNP.JKZ25TwoSidedBlanketingTheorem

open scoped BigOperators
open Finset
open PNP.GZ97ErrorReductionAndUniversalHashCore hiding Word
open PNP.IK10MomentMethodChernoffCore
open PNP.SupermarketMeanFieldDoublyExpTheorem
open PNP.JKZ25LinearHashPotentialCore
open PNP.JKZ25DoublingMartingaleTailCore

/-! ## Section 1: `[JKZ25-E5]` Doob Counterexample & Compensated Stride Martingale -/

section CompensatedStrideMartingale

/-- Stride predicate for two consecutive real values `x, y ∈ [0, 1)`:
when `x > 1/2`, `1 - y ≥ (5/4) * (1 - x)`; when `x ≤ 1/2`, `y ≤ (3/4) * x`. -/
def isStrideReal (x y : ℝ) : Prop :=
  (1 / 2 < x ∧ (5 / 4 : ℝ) * (1 - x) ≤ 1 - y) ∨ (x ≤ 1 / 2 ∧ y ≤ (3 / 4 : ℝ) * x)

-- Decidability instance for `isStrideReal`.
noncomputable instance instDecidableIsStrideReal (x y : ℝ) : Decidable (isStrideReal x y) :=
  Classical.propDecidable _

-- 3-state transition function witnessing `[JKZ25-E5]` under uniform `Fin 3` branching.
private def e5ChainStep (s b : Fin 3) : Fin 3 :=
  match s with
  | 0 => if b = 2 then 1 else 2
  | 1 => if b = 0 then 2 else 1
  | 2 => 2

-- Uniform 1/3 branching weight on `Fin 3`.
private noncomputable def e5ChainWeight (_ _ : Fin 3) : ℝ := 1 / 3

-- State potential values `{3/5, 9/10, 0}` for `[JKZ25-E5]`.
private noncomputable def e5ChainVal (s : Fin 3) : ℝ :=
  match s with
  | 0 => 3 / 5
  | 1 => 9 / 10
  | 2 => 0

-- Exact Boolean stride test on `e5ChainStep`.
private def e5StrideBool (s b : Fin 3) : Bool :=
  match s with
  | 0 => decide (b ≠ 2)
  | 1 => decide (b = 0)
  | 2 => true

-- Exact match between `e5StrideBool` and `isStrideReal` on `e5ChainStep`.
private theorem e5StrideBool_eq_true_iff (s b : Fin 3) :
    e5StrideBool s b = true ↔ isStrideReal (e5ChainVal s) (e5ChainVal (e5ChainStep s b)) := by
  fin_cases s <;> fin_cases b <;>
    simp only [e5StrideBool, isStrideReal, e5ChainVal, e5ChainStep] <;> norm_num

/-- Number of stride transitions occurring along trajectory `ω : Fin N → C` starting at `s₀`. -/
def strideCountFrom {S C : Type*} (step : S → C → S) (isS : S → C → Bool) :
    ∀ {N : ℕ}, S → (Fin N → C) → ℕ
  | 0, _, _ => 0
  | N + 1, s₀, ω =>
      let pref : Fin N → C := fun j => ω j.castSucc
      strideCountFrom step isS s₀ pref +
        if isS (runSeqStep step s₀ pref) (ω (Fin.last N)) then 1 else 0

-- Head-cons helper for `strideCountFrom`.
private theorem strideCountFrom_cons {S C : Type*} (step : S → C → S) (isS : S → C → Bool)
    (s₀ : S) (b₀ : C) :
    ∀ {k : ℕ} (ω : Fin k → C),
      strideCountFrom step isS s₀ (Fin.cons b₀ ω) =
        (if isS s₀ b₀ then 1 else 0) + strideCountFrom step isS (step s₀ b₀) ω
  | 0, ω => by
      have h0 : Fin.cons b₀ ω = fun _ => b₀ := funext fun j => Fin.eq_zero j ▸ rfl
      rw [h0]
      unfold strideCountFrom runSeqStep
      simp only [strideCountFrom, Nat.zero_add, Nat.add_zero]
  | k + 1, ω => by
      let cω : Fin (k + 2) → C := Fin.cons b₀ ω
      have hpref : (fun j : Fin (k + 1) => cω j.castSucc) =
          Fin.cons b₀ (fun j : Fin k => ω j.castSucc) := by
        funext j
        refine Fin.cases rfl (fun _ => rfl) j
      have hlast : cω (Fin.last (k + 1)) = ω (Fin.last k) := rfl
      show strideCountFrom step isS s₀ (fun j => cω j.castSucc) +
          (if isS (runSeqStep step s₀ (fun j => cω j.castSucc)) (cω (Fin.last (k + 1))) then 1 else 0) =
        (if isS s₀ b₀ then 1 else 0) + strideCountFrom step isS (step s₀ b₀) ω
      rw [hpref, runSeqStep_cons, hlast, strideCountFrom_cons step isS s₀ b₀]
      have hrhs : strideCountFrom step isS (step s₀ b₀) ω =
          strideCountFrom step isS (step s₀ b₀) (fun j => ω j.castSucc) +
            (if isS (runSeqStep step (step s₀ b₀) (fun j => ω j.castSucc)) (ω (Fin.last k))
             then 1 else 0) := rfl
      rw [hrhs]
      omega

-- Head-tail product equivalence `(C × (Fin k → C)) ≃ (Fin (k + 1) → C)`.
private def consEquiv (k : ℕ) (C : Type*) : C × (Fin k → C) ≃ (Fin (k + 1) → C) where
  toFun p := Fin.cons p.1 p.2
  invFun ω := (ω 0, Fin.tail ω)
  left_inv p := Prod.ext rfl (by funext j; simp)
  right_inv ω := by funext j; refine Fin.cases rfl (fun _ => rfl) j

-- Exact rational conditional expected number of strides over `k` remaining steps from state `s`.
private def e5CondExpectStride : ℕ → Fin 3 → ℚ
  | 0, _ => 0
  | k + 1, s =>
      (1 / 3 : ℚ) * ∑ b : Fin 3,
        ((if e5StrideBool s b then (1 : ℚ) else 0) + e5CondExpectStride k (e5ChainStep s b))

-- Helper: total trajectory weight under `e5ChainWeight` equals 1.
private theorem e5_trajWeight_sum_one :
    ∀ (k : ℕ) (s : Fin 3),
      (∑ ω : Fin k → Fin 3, trajWeight e5ChainStep e5ChainWeight s ω) = 1 := by
  intro k
  induction k with
  | zero => intro s; simp [trajWeight]
  | succ k ih =>
      intro s
      rw [← Equiv.sum_comp (consEquiv k (Fin 3)), Fintype.sum_prod_type]
      simp only [consEquiv, Equiv.coe_fn_mk]
      have hterm : ∀ b : Fin 3,
          (∑ ω : Fin k → Fin 3, trajWeight e5ChainStep e5ChainWeight s (Fin.cons b ω)) =
            (1 / 3 : ℝ) := by
        intro b
        have hcons : ∀ ω : Fin k → Fin 3,
            trajWeight e5ChainStep e5ChainWeight s (Fin.cons b ω) =
              (1 / 3 : ℝ) * trajWeight e5ChainStep e5ChainWeight (e5ChainStep s b) ω := by
          intro ω; rw [trajWeight_cons]; rfl
        simp_rw [hcons, ← Finset.mul_sum, ih (e5ChainStep s b), mul_one]
      simp_rw [hterm]
      rw [Fin.sum_univ_three]
      norm_num

-- One-step recurrence lemma for `e5CondExpectStride` avoiding nested recursive unfolding.
private theorem e5CondExpectStride_succ (k : ℕ) (s : Fin 3) :
    e5CondExpectStride (k + 1) s =
      (1 / 3 : ℚ) * ∑ b : Fin 3,
        ((if e5StrideBool s b then (1 : ℚ) else 0) + e5CondExpectStride k (e5ChainStep s b)) := rfl

-- Exact rational conditional expected number of strides over `k` remaining steps from state `s`.
private theorem e5_expect_stride_eq_cond :
    ∀ (k : ℕ) (s : Fin 3),
      (∑ ω : Fin k → Fin 3,
        trajWeight e5ChainStep e5ChainWeight s ω *
          (strideCountFrom e5ChainStep e5StrideBool s ω : ℝ)) =
        (e5CondExpectStride k s : ℝ) := by
  intro k
  induction k with
  | zero =>
      intro s
      simp [strideCountFrom, e5CondExpectStride]
  | succ k ih =>
      intro s
      rw [← Equiv.sum_comp (consEquiv k (Fin 3)), Fintype.sum_prod_type]
      simp only [consEquiv, Equiv.coe_fn_mk]
      have hstep : ∀ b : Fin 3,
          (∑ ω : Fin k → Fin 3,
            trajWeight e5ChainStep e5ChainWeight s (Fin.cons b ω) *
              (strideCountFrom e5ChainStep e5StrideBool s (Fin.cons b ω) : ℝ)) =
            (1 / 3 : ℝ) *
              ((if e5StrideBool s b then (1 : ℝ) else 0) +
                (e5CondExpectStride k (e5ChainStep s b) : ℝ)) := by
        intro b
        have hterm : ∀ ω : Fin k → Fin 3,
            trajWeight e5ChainStep e5ChainWeight s (Fin.cons b ω) *
              (strideCountFrom e5ChainStep e5StrideBool s (Fin.cons b ω) : ℝ) =
            (1 / 3 : ℝ) *
              ((if e5StrideBool s b then (1 : ℝ) else 0) *
                  trajWeight e5ChainStep e5ChainWeight (e5ChainStep s b) ω +
                trajWeight e5ChainStep e5ChainWeight (e5ChainStep s b) ω *
                  (strideCountFrom e5ChainStep e5StrideBool (e5ChainStep s b) ω : ℝ)) := by
          intro ω
          rw [trajWeight_cons, strideCountFrom_cons]
          dsimp only [e5ChainWeight]
          rw [Nat.cast_add]
          cases e5StrideBool s b
          · simp; ring
          · simp; ring
        simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
          e5_trajWeight_sum_one k (e5ChainStep s b), mul_one, ih (e5ChainStep s b)]
      simp_rw [hstep]
      rw [← Finset.mul_sum, e5CondExpectStride_succ]
      push_cast
      refine congrArg ((1 / 3 : ℝ) * ·) (Finset.sum_congr rfl fun b _ => ?_)
      cases e5StrideBool s b <;> simp

-- Integer numerator table `3^k * e5CondExpectStride k s` for fast `decide` evaluation in `ℕ`.
private def e5CondNum : ℕ → Fin 3 → ℕ
  | 0, _ => 0
  | k + 1, s =>
      ∑ b : Fin 3, ((if e5StrideBool s b then 3 ^ k else 0) + e5CondNum k (e5ChainStep s b))

-- One-step recurrence lemma for `e5CondNum`.
private theorem e5CondNum_succ (k : ℕ) (s : Fin 3) :
    e5CondNum (k + 1) s =
      ∑ b : Fin 3, ((if e5StrideBool s b then 3 ^ k else 0) + e5CondNum k (e5ChainStep s b)) := rfl

-- Exact identity `e5CondExpectStride k s = (e5CondNum k s : ℚ) / (3 ^ k : ℚ)`.
private theorem e5CondExpectStride_eq_div :
    ∀ (k : ℕ) (s : Fin 3), e5CondExpectStride k s = (e5CondNum k s : ℚ) / (3 : ℚ) ^ k
  | 0, _ => by simp [e5CondExpectStride, e5CondNum]
  | k + 1, s => by
      have ih := fun b => e5CondExpectStride_eq_div k (e5ChainStep s b)
      rw [e5CondExpectStride_succ, e5CondNum_succ]
      simp_rw [ih]
      push_cast
      have hpow : (3 : ℚ) ^ (k + 1) = 3 * (3 : ℚ) ^ k := by rw [pow_succ]; ring
      have h3 : (3 : ℚ) ≠ 0 := by norm_num
      have h3k : (3 : ℚ) ^ k ≠ 0 := by positivity
      rw [hpow, Finset.sum_div, one_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      cases e5StrideBool s b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        field_simp [h3, h3k]; ring
      · simp only [↓reduceIte]
        field_simp [h3, h3k]

-- Exact rational `Y₀` value checked via `e5CondNum` in `ℕ`.
private theorem e5CondExpectStride_6_0 : e5CondExpectStride 6 0 = 3709 / 729 := by
  have hn : e5CondNum 6 0 = 3709 := by decide
  rw [e5CondExpectStride_eq_div, hn]
  norm_num

-- Exact rational `Y₁` value checked via `e5CondNum` in `ℕ`.
private theorem e5CondExpectStride_5_1 : e5CondExpectStride 5 1 = 793 / 243 := by
  have hn : e5CondNum 5 1 = 793 := by decide
  rw [e5CondExpectStride_eq_div, hn]
  norm_num

/-- **`[JKZ25-E5]` Concrete Counterexample to `Lemma 7` Doob Bounded Differences
(`jkz25_e5_doob_martingale_counterexample`):**
On the 3-state Markov chain (`0 ↦ 3/5`, `1 ↦ 9/10`, `2 ↦ 0`) with `k* = 6`, every state satisfies
`0 ≤ X_i < 1`, the quadratic drift `E[X_{i+1} | X_i] ≤ X_i^2` holds everywhere (`3/10 ≤ 9/25`,
`3/5 ≤ 81/100`, `0 ≤ 0`), and `e5StrideBool` coincides everywhere with `isStrideReal`; yet the
initial expected stride count is `Y₀ = 3709 / 729` and the conditioned expectation on `X₁ = 9/10`
is `Y₁(9/10) = 793 / 243`, yielding `|Y₁(9/10) - Y₀| = 1330 / 729 > 1`. -/
theorem jkz25_e5_doob_martingale_counterexample :
    (∀ s : Fin 3, 0 ≤ e5ChainVal s ∧ e5ChainVal s < 1 ∧
      (∑ b : Fin 3, e5ChainWeight s b * e5ChainVal (e5ChainStep s b)) ≤ e5ChainVal s ^ 2) ∧
    (∀ s b : Fin 3,
      e5StrideBool s b = true ↔ isStrideReal (e5ChainVal s) (e5ChainVal (e5ChainStep s b))) ∧
    (let Y₀ := ∑ ω : Fin 6 → Fin 3,
        trajWeight e5ChainStep e5ChainWeight 0 ω *
          (strideCountFrom e5ChainStep e5StrideBool 0 ω : ℝ)
     let Y₁ := ∑ ω : Fin 5 → Fin 3,
        trajWeight e5ChainStep e5ChainWeight 0 (Fin.cons 2 ω) / (1 / 3 : ℝ) *
          (strideCountFrom e5ChainStep e5StrideBool 0 (Fin.cons 2 ω) : ℝ)
     Y₀ = 3709 / 729 ∧ Y₁ = 793 / 243 ∧ |Y₁ - Y₀| = 1330 / 729 ∧ 1 < |Y₁ - Y₀|) := by
  refine ⟨?_, e5StrideBool_eq_true_iff, ?_⟩
  · intro s
    fin_cases s <;>
      simp only [Fin.sum_univ_three, e5ChainVal, e5ChainWeight, e5ChainStep] <;>
      norm_num
  · dsimp only
    have hY0 : (∑ ω : Fin 6 → Fin 3,
        trajWeight e5ChainStep e5ChainWeight 0 ω *
          (strideCountFrom e5ChainStep e5StrideBool 0 ω : ℝ)) = 3709 / 729 := by
      rw [e5_expect_stride_eq_cond 6 0, e5CondExpectStride_6_0]
      norm_num
    have hY1 : (∑ ω : Fin 5 → Fin 3,
        trajWeight e5ChainStep e5ChainWeight 0 (Fin.cons 2 ω) / (1 / 3 : ℝ) *
          (strideCountFrom e5ChainStep e5StrideBool 0 (Fin.cons 2 ω) : ℝ)) = 793 / 243 := by
      have hrew : ∀ ω : Fin 5 → Fin 3,
          trajWeight e5ChainStep e5ChainWeight 0 (Fin.cons 2 ω) / (1 / 3 : ℝ) *
            (strideCountFrom e5ChainStep e5StrideBool 0 (Fin.cons 2 ω) : ℝ) =
          trajWeight e5ChainStep e5ChainWeight 1 ω *
            (strideCountFrom e5ChainStep e5StrideBool 1 ω : ℝ) := by
        intro ω
        rw [trajWeight_cons, strideCountFrom_cons]
        have hs : e5ChainStep 0 2 = 1 := rfl
        have hb : e5StrideBool 0 2 = false := rfl
        have hw : e5ChainWeight 0 2 = (1 / 3 : ℝ) := rfl
        rw [hs, hb, hw]
        simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
        ring
      simp_rw [hrew, e5_expect_stride_eq_cond 5 1, e5CondExpectStride_5_1]
      norm_num
    refine ⟨hY0, hY1, ?_, ?_⟩
    · rw [hY0, hY1]; norm_num
    · rw [hY0, hY1]; norm_num

/-- Conditional stride probability `p(s) := ∑_{c : stride(s, c)} w(s, c)` at state `s`. -/
noncomputable def strideProb {S C : Type*} [Fintype C] (step : S → C → S) (w : S → C → ℝ)
    (val : S → ℝ) (s : S) : ℝ :=
  ∑ c : C, if isStrideReal (val s) (val (step s c)) then w s c else 0

/-- Compensated stride martingale increment `Δ(s, c) := 1_{stride(s, c)} - p(s)`.
Satisfies `|Δ(s, c)| ≤ 1` deterministically without Doob conditioning. -/
noncomputable def compStrideDelta {S C : Type*} [Fintype C] (step : S → C → S) (w : S → C → ℝ)
    (val : S → ℝ) (s : S) (c : C) : ℝ :=
  (if isStrideReal (val s) (val (step s c)) then (1 : ℝ) else 0) - strideProb step w val s

/-- Exact deterministic unit bound `|compStrideDelta step w val s c| ≤ 1` whenever `0 ≤ w` and
`∑ w = 1`. -/
theorem compStrideDelta_abs_le_one {S C : Type*} [Fintype C] (step : S → C → S)
    (w : S → C → ℝ) (val : S → ℝ) (hw0 : ∀ s c, 0 ≤ w s c)
    (hw1 : ∀ s, ∑ c : C, w s c = 1) (s : S) (c : C) :
    |compStrideDelta step w val s c| ≤ 1 := by
  have hp0 : 0 ≤ strideProb step w val s := by
    unfold strideProb
    refine Finset.sum_nonneg fun c' _ => ?_
    split_ifs
    · exact hw0 s c'
    · exact le_rfl
  have hp1 : strideProb step w val s ≤ 1 := by
    unfold strideProb
    calc (∑ c' : C, if isStrideReal (val s) (val (step s c')) then w s c' else 0)
        ≤ ∑ c' : C, w s c' := Finset.sum_le_sum fun c' _ => by
          split_ifs
          · exact le_rfl
          · exact hw0 s c'
      _ = 1 := hw1 s
  have hind0 : 0 ≤ (if isStrideReal (val s) (val (step s c)) then (1 : ℝ) else 0) := by
    split_ifs <;> norm_num
  have hind1 : (if isStrideReal (val s) (val (step s c)) then (1 : ℝ) else 0) ≤ 1 := by
    split_ifs <;> norm_num
  unfold compStrideDelta
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Exact martingale difference property `∑ c, w s c * compStrideDelta step w val s c = 0`. -/
theorem compStrideDelta_mean_zero {S C : Type*} [Fintype C] (step : S → C → S)
    (w : S → C → ℝ) (val : S → ℝ) (hw1 : ∀ s, ∑ c : C, w s c = 1) (s : S) :
    ∑ c : C, w s c * compStrideDelta step w val s c = 0 := by
  unfold compStrideDelta strideProb
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1 s, one_mul]
  have hind : (∑ c : C, w s c * if isStrideReal (val s) (val (step s c)) then (1 : ℝ) else 0) =
      ∑ c : C, if isStrideReal (val s) (val (step s c)) then w s c else 0 := by
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs <;> ring
  rw [hind, sub_self]

/-- **One-Sided Azuma–Hoeffding Concentration (`oneSided_azuma_hoeffding_of_mgf`):**
Derived directly from `SupermarketMeanFieldDoublyExpTheorem.azuma_hoeffding_mgf`, establishing
`Pr[martSum step Δ s₀ ω ≥ ε] ≤ exp(-ε^2 / (2 N B^2))` for `N ≥ 1, B > 0, ε ≥ 0`. -/
theorem oneSided_azuma_hoeffding_of_mgf {S C : Type*} [Fintype C]
    (step : S → C → S) (w : S → C → ℝ) (Δ : S → C → ℝ) {B ε : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hB : 0 < B) (hε : 0 ≤ ε)
    (hw0 : ∀ s c, 0 ≤ w s c) (hw1 : ∀ s, ∑ c : C, w s c = 1)
    (hmean : ∀ s, ∑ c : C, w s c * Δ s c = 0)
    (hbnd : ∀ s c, |Δ s c| ≤ B) (s₀ : S) :
    (∑ ω ∈ (Finset.univ.filter fun ω : Fin N → C => ε ≤ martSum step Δ s₀ ω),
        trajWeight step w s₀ ω) ≤
      Real.exp (-(ε ^ 2) / (2 * (N : ℝ) * B ^ 2)) := by
  classical
  have hw_nn : ∀ ω : Fin N → C, 0 ≤ trajWeight step w s₀ ω :=
    fun ω => trajWeight_nonneg step w hw0 s₀ ω
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  set t : ℝ := ε / ((N : ℝ) * B ^ 2)
  have ht_nn : 0 ≤ t := by positivity
  have hmgf := azuma_hoeffding_mgf step w Δ hw0 hw1 hmean hB.le hbnd t N s₀
  have hmarkov :
      Real.exp (t * ε) *
          (∑ ω ∈ (Finset.univ.filter fun ω : Fin N → C => ε ≤ martSum step Δ s₀ ω),
            trajWeight step w s₀ ω) ≤
        ∑ ω : Fin N → C, trajWeight step w s₀ ω * Real.exp (t * martSum step Δ s₀ ω) := by
    rw [Finset.mul_sum]
    calc
      ∑ ω ∈ (Finset.univ.filter fun ω : Fin N → C => ε ≤ martSum step Δ s₀ ω),
          Real.exp (t * ε) * trajWeight step w s₀ ω
          ≤ ∑ ω ∈ (Finset.univ.filter fun ω : Fin N → C => ε ≤ martSum step Δ s₀ ω),
              trajWeight step w s₀ ω * Real.exp (t * martSum step Δ s₀ ω) := by
        refine Finset.sum_le_sum fun ω hω => ?_
        have hge : ε ≤ martSum step Δ s₀ ω := (Finset.mem_filter.mp hω).2
        rw [mul_comm (Real.exp (t * ε))]
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hge ht_nn)) (hw_nn ω)
      _ ≤ ∑ ω : Fin N → C, trajWeight step w s₀ ω * Real.exp (t * martSum step Δ s₀ ω) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun ω _ _ =>
          mul_nonneg (hw_nn ω) (Real.exp_pos _).le
  have hcomb := le_trans hmarkov hmgf
  have hdiv := (le_div_iff₀' (Real.exp_pos (t * ε))).mpr hcomb
  refine le_trans hdiv (le_of_eq ?_)
  rw [← Real.exp_sub]
  congr 1
  dsimp only [t]
  field_simp [hN_pos.ne', hB.ne']
  ring

/-- **Two-Sided Compensated Stride Concentration (`compStride_twoSided_azuma`):**
Directly packages `SupermarketMeanFieldDoublyExpTheorem.azuma_hoeffding_martingale` for the
compensated stride increments `compStrideDelta`, certifying that for `N ≥ 1` and `δ > 0`,
`Pr[|martSum compStrideDelta| ≥ δ] ≤ 2 * exp(-δ^2 / (2 * N))`. -/
theorem compStride_twoSided_azuma {S C : Type*} [Fintype C]
    (step : S → C → S) (w : S → C → ℝ) (val : S → ℝ) {δ : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hδ : 0 < δ)
    (hw0 : ∀ s c, 0 ≤ w s c) (hw1 : ∀ s, ∑ c : C, w s c = 1) (s₀ : S) :
    (∑ ω ∈ (Finset.univ.filter fun ω : Fin N → C =>
        δ ≤ |martSum step (compStrideDelta step w val) s₀ ω|),
        trajWeight step w s₀ ω) ≤
      2 * Real.exp (-(δ ^ 2) / (2 * (N : ℝ))) := by
  have hraw := azuma_hoeffding_martingale step w (compStrideDelta step w val)
    (B := 1) hN one_pos hδ hw0 hw1 (compStrideDelta_mean_zero step w val hw1)
    (compStrideDelta_abs_le_one step w val hw0 hw1) s₀
  simpa only [one_pow, mul_one] using hraw

-- Helper: `martSum (compStrideDelta)` equals `(realized strides) - ∑ (strideProb)`.
private theorem martSum_compStride_eq {S C : Type*} [Fintype C]
    (step : S → C → S) (w : S → C → ℝ) (val : S → ℝ) (s₀ : S) :
    ∀ {N : ℕ} (ω : Fin N → C),
      martSum step (compStrideDelta step w val) s₀ ω =
        (∑ j : Fin N,
          if isStrideReal (val (runSeqStep step s₀ (fun i : Fin j.1 => ω ⟨i.1, by omega⟩)))
              (val (step (runSeqStep step s₀ (fun i : Fin j.1 => ω ⟨i.1, by omega⟩)) (ω j)))
          then (1 : ℝ) else 0) -
        ∑ j : Fin N,
          strideProb step w val
            (runSeqStep step s₀ (fun i : Fin j.1 => ω ⟨i.1, by omega⟩))
  | 0, _ => by simp [martSum]
  | N + 1, ω => by
      let pref : Fin N → C := fun j => ω j.castSucc
      have ih := martSum_compStride_eq step w val s₀ pref
      change martSum step (compStrideDelta step w val) s₀ pref +
          compStrideDelta step w val (runSeqStep step s₀ pref) (ω (Fin.last N)) = _
      rw [ih]
      have hcast1 :
          (∑ j : Fin (N + 1),
            if isStrideReal (val (runSeqStep step s₀ (fun i : Fin j.1 => ω ⟨i.1, by omega⟩)))
                (val (step (runSeqStep step s₀ (fun i : Fin j.1 => ω ⟨i.1, by omega⟩)) (ω j)))
            then (1 : ℝ) else 0) =
          (∑ j : Fin N,
            if isStrideReal (val (runSeqStep step s₀ (fun i : Fin j.1 => pref ⟨i.1, by omega⟩)))
                (val (step (runSeqStep step s₀ (fun i : Fin j.1 => pref ⟨i.1, by omega⟩))
                  (pref j)))
            then (1 : ℝ) else 0) +
          (if isStrideReal (val (runSeqStep step s₀ pref)) (val (step (runSeqStep step s₀ pref)
            (ω (Fin.last N)))) then (1 : ℝ) else 0) := by
        rw [Fin.sum_univ_castSucc]
        congr 1
      have hcast2 :
          (∑ j : Fin (N + 1),
            strideProb step w val (runSeqStep step s₀ (fun i : Fin j.1 => ω ⟨i.1, by omega⟩))) =
          (∑ j : Fin N,
            strideProb step w val
              (runSeqStep step s₀ (fun i : Fin j.1 => pref ⟨i.1, by omega⟩))) +
          strideProb step w val (runSeqStep step s₀ pref) := by
        rw [Fin.sum_univ_castSucc]
        congr 1
      rw [hcast1, hcast2]
      unfold compStrideDelta
      ring

-- Helper: per-step conditional stride probability lower bound `1 / 3 ≤ strideProb`.
private theorem strideProb_ge_third {S C : Type*} [Fintype C]
    (step : S → C → S) (w : S → C → ℝ) (val : S → ℝ) (s : S)
    (hw0 : ∀ c, 0 ≤ w s c) (hw1 : ∑ c : C, w s c = 1)
    (hs0 : 0 ≤ val s) (hs1 : val s < 1)
    (hnext : ∀ c, 0 < w s c → 0 ≤ val (step s c) ∧ val (step s c) ≤ val s ∧
      2 * val s - 1 ≤ val (step s c))
    (hsq : ∑ c : C, w s c * val (step s c) ≤ val s ^ 2) :
    (1 / 3 : ℝ) ≤ strideProb step w val s := by
  classical
  have hp0 : 0 ≤ strideProb step w val s := by
    unfold strideProb; refine Finset.sum_nonneg fun c _ => ?_
    split_ifs
    · exact hw0 c
    · exact le_rfl
  have hcomp_eq : 1 - strideProb step w val s =
      ∑ c : C, if ¬ isStrideReal (val s) (val (step s c)) then w s c else 0 := by
    unfold strideProb
    rw [← hw1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs <;> ring
  by_cases h1 : 1 ≤ strideProb step w val s
  · linarith
  · have hrem_pos : 0 < 1 - strideProb step w val s := by linarith
    have hex_bad : ∃ c₀ : C, 0 < w s c₀ ∧ ¬ isStrideReal (val s) (val (step s c₀)) := by
      by_contra hnone
      push Not at hnone
      have hz : (∑ c : C, if ¬ isStrideReal (val s) (val (step s c)) then w s c else 0) = 0 := by
        refine Finset.sum_eq_zero fun c _ => ?_
        by_cases hc : isStrideReal (val s) (val (step s c))
        · simp [hc]
        · simp only [hc, not_false_eq_true, ↓reduceIte]
          by_cases hwc : 0 < w s c
          · exact absurd (hnone c hwc) hc
          · exact le_antisymm (not_lt.mp hwc) (hw0 c)
      linarith
    by_cases hhalf : val s ≤ 1 / 2
    · by_cases hzero : val s = 0
      · exfalso
        obtain ⟨c₀, hwc0, hnot⟩ := hex_bad
        apply hnot
        refine Or.inr ⟨hhalf, ?_⟩
        have hn := (hnext c₀ hwc0).2.1
        linarith
      · have hs_pos : 0 < val s := lt_of_le_of_ne hs0 (Ne.symm hzero)
        have hlt_sum : (3 / 4 : ℝ) * val s * (1 - strideProb step w val s) <
            ∑ c : C, w s c * val (step s c) := by
          rw [hcomp_eq, Finset.mul_sum]
          refine Finset.sum_lt_sum (fun c _ => ?_) ⟨hex_bad.choose, Finset.mem_univ _, ?_⟩
          · by_cases hst : isStrideReal (val s) (val (step s c))
            · simp only [hst, not_true_eq_false, ↓reduceIte, mul_zero]
              by_cases hwc : 0 < w s c
              · exact mul_nonneg (hw0 c) (hnext c hwc).1
              · have hw_z : w s c = 0 := le_antisymm (not_lt.mp hwc) (hw0 c)
                simp [hw_z]
            · simp only [hst, not_false_eq_true, ↓reduceIte]
              by_cases hwc : 0 < w s c
              · have hle : (3 / 4 : ℝ) * val s < val (step s c) := by
                  by_contra hle'
                  exact hst (Or.inr ⟨hhalf, not_lt.mp hle'⟩)
                rw [mul_comm _ (w s c)]
                exact mul_le_mul_of_nonneg_left hle.le (hw0 c)
              · have hw_z : w s c = 0 := le_antisymm (not_lt.mp hwc) (hw0 c)
                simp [hw_z]
          · obtain ⟨hwc0, hnot⟩ := hex_bad.choose_spec
            simp only [hnot, not_false_eq_true, ↓reduceIte]
            have hlt : (3 / 4 : ℝ) * val s < val (step s hex_bad.choose) := by
              by_contra hle'
              exact hnot (Or.inr ⟨hhalf, not_lt.mp hle'⟩)
            rw [mul_comm _ (w s hex_bad.choose)]
            exact mul_lt_mul_of_pos_left hlt hwc0
        have hsq_le : (∑ c : C, w s c * val (step s c)) ≤ (1 / 2 : ℝ) * val s := by
          calc (∑ c : C, w s c * val (step s c)) ≤ val s ^ 2 := hsq
            _ = val s * val s := sq _
            _ ≤ (1 / 2 : ℝ) * val s := mul_le_mul_of_nonneg_right hhalf hs0
        have hlt2 : (3 / 4 : ℝ) * val s * (1 - strideProb step w val s) < (1 / 2 : ℝ) * val s :=
          lt_of_lt_of_le hlt_sum hsq_le
        have hlt3 : (3 / 4 : ℝ) * (1 - strideProb step w val s) < 1 / 2 := by nlinarith
        linarith
    · have hs_gt_half : 1 / 2 < val s := lt_of_not_ge hhalf
      have hs1_pos : 0 < 1 - val s := by linarith
      have hexp_shift : ∑ c : C, w s c * (1 - 2 * val s + val (step s c)) ≤ (1 - val s) ^ 2 := by
        have hterm : ∀ c : C, w s c * (1 - 2 * val s + val (step s c)) =
            (1 - 2 * val s) * w s c + w s c * val (step s c) := fun c => by ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hw1]
        linarith
      have hlt_sum : (3 / 4 : ℝ) * (1 - val s) * (1 - strideProb step w val s) <
          ∑ c : C, w s c * (1 - 2 * val s + val (step s c)) := by
        rw [hcomp_eq, Finset.mul_sum]
        refine Finset.sum_lt_sum (fun c _ => ?_) ⟨hex_bad.choose, Finset.mem_univ _, ?_⟩
        · by_cases hst : isStrideReal (val s) (val (step s c))
          · simp only [hst, not_true_eq_false, ↓reduceIte, mul_zero]
            by_cases hwc : 0 < w s c
            · exact mul_nonneg (hw0 c) (by linarith [(hnext c hwc).2.2])
            · have hw_z : w s c = 0 := le_antisymm (not_lt.mp hwc) (hw0 c)
              simp [hw_z]
          · simp only [hst, not_false_eq_true, ↓reduceIte]
            by_cases hwc : 0 < w s c
            · have hlt : (3 / 4 : ℝ) * (1 - val s) < 1 - 2 * val s + val (step s c) := by
                by_contra hle'
                apply hst
                refine Or.inl ⟨hs_gt_half, ?_⟩
                linarith [not_lt.mp hle']
              rw [mul_comm _ (w s c)]
              exact mul_le_mul_of_nonneg_left hlt.le (hw0 c)
            · have hw_z : w s c = 0 := le_antisymm (not_lt.mp hwc) (hw0 c)
              simp [hw_z]
        · obtain ⟨hwc0, hnot⟩ := hex_bad.choose_spec
          simp only [hnot, not_false_eq_true, ↓reduceIte]
          have hlt : (3 / 4 : ℝ) * (1 - val s) <
              1 - 2 * val s + val (step s hex_bad.choose) := by
            by_contra hle'
            apply hnot
            refine Or.inl ⟨hs_gt_half, ?_⟩
            linarith [not_lt.mp hle']
          rw [mul_comm _ (w s hex_bad.choose)]
          exact mul_lt_mul_of_pos_left hlt hwc0
      have hlt2 : (3 / 4 : ℝ) * (1 - val s) * (1 - strideProb step w val s) <
          (1 - val s) ^ 2 := lt_of_lt_of_le hlt_sum hexp_shift
      have hlt3 : (3 / 4 : ℝ) * (1 - strideProb step w val s) < 1 - val s := by nlinarith
      linarith

-- Deterministic upper bound on total strides along a nonincreasing `[0, 1)` sequence `x` with
-- `ε^2 / 8 ≤ x N`.
private theorem det_stride_count_le (x : ℕ → ℝ) (N : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hx0 : 0 ≤ x 0) (hx1 : x 0 < 1)
    (hmono : ∀ j < N, 0 ≤ x (j + 1) ∧ x (j + 1) ≤ x j)
    (hfin : ε ^ 2 / 8 ≤ x N) :
    ((∑ j : Fin N, if isStrideReal (x j.1) (x (j.1 + 1)) then (1 : ℕ) else 0 : ℕ) : ℝ) ≤
      Real.log (4 / ((1 - x 0) * ε ^ 2)) / Real.log (5 / 4) := by
  classical
  let s1 (t : ℕ) : ℕ :=
    (Finset.range t |>.filter fun j => 1 / 2 < x j ∧ isStrideReal (x j) (x (j + 1))).card
  let s2 (t : ℕ) : ℕ :=
    (Finset.range t |>.filter fun j => x j ≤ 1 / 2 ∧ isStrideReal (x j) (x (j + 1))).card
  have hx_range : ∀ t ≤ N, 0 ≤ x t ∧ x t ≤ x 0 := by
    intro t ht
    induction t with
    | zero => exact ⟨hx0, le_rfl⟩
    | succ t ih =>
        obtain ⟨_, hxt0⟩ := ih (by omega)
        obtain ⟨h0, hle⟩ := hmono t (by omega)
        exact ⟨h0, le_trans hle hxt0⟩
  have hs1_bnd : ∀ t ≤ N,
      (1 / 2 < x t → (5 / 4 : ℝ) ^ s1 t * (1 - x 0) ≤ 1 - x t) ∧
      (x t ≤ 1 / 2 → (5 / 4 : ℝ) ^ s1 t ≤ 1 / (1 - x 0)) := by
    intro t ht
    induction t with
    | zero =>
        have hs0 : s1 0 = 0 := by simp [s1]
        rw [hs0, pow_zero, one_mul]
        constructor
        · intro _; exact le_rfl
        · intro _
          have hden : 0 < 1 - x 0 := by linarith
          exact (one_le_div hden).mpr (by linarith)
    | succ t ih =>
        obtain ⟨ih_gt, ih_le⟩ := ih (by omega)
        obtain ⟨_, hstep_le⟩ := hmono t (by omega)
        have hstep1 : s1 (t + 1) = s1 t +
            (if 1 / 2 < x t ∧ isStrideReal (x t) (x (t + 1)) then 1 else 0) := by
          dsimp only [s1]
          rw [Finset.range_add_one, Finset.filter_insert]
          split_ifs with hcond
          · rw [Finset.card_insert_of_notMem (by simp)]
          · simp
        constructor
        · intro hgt_next
          have hgt_t : 1 / 2 < x t := by linarith
          have ih1 := ih_gt hgt_t
          rw [hstep1]
          by_cases hst : isStrideReal (x t) (x (t + 1))
          · have hstep_eq : (if 1 / 2 < x t ∧ isStrideReal (x t) (x (t + 1)) then 1 else 0) = 1 := by
              simp only [hgt_t, hst, and_self, ↓reduceIte]
            rw [hstep_eq, pow_add, pow_one]
            rcases hst with ⟨_, h54⟩ | ⟨hle, _⟩
            · calc (5 / 4 : ℝ) ^ s1 t * (5 / 4 : ℝ) * (1 - x 0)
                  = (5 / 4 : ℝ) * ((5 / 4 : ℝ) ^ s1 t * (1 - x 0)) := by ring
                _ ≤ (5 / 4 : ℝ) * (1 - x t) :=
                    mul_le_mul_of_nonneg_left ih1 (by norm_num)
                _ ≤ 1 - x (t + 1) := h54
            · linarith
          · have hstep_eq : (if 1 / 2 < x t ∧ isStrideReal (x t) (x (t + 1)) then 1 else 0) = 0 := by
              simp only [hst, and_false, ↓reduceIte]
            rw [hstep_eq, add_zero]
            linarith
        · intro hle_next
          by_cases hgt_t : 1 / 2 < x t
          · have ih1 := ih_gt hgt_t
            have hle_inc : s1 (t + 1) ≤ s1 t + 1 := by rw [hstep1]; split_ifs <;> omega
            have h54_pow : (5 / 4 : ℝ) ^ s1 (t + 1) ≤ (5 / 4 : ℝ) ^ (s1 t + 1) :=
              pow_le_pow_right₀ (by norm_num) hle_inc
            have hprod : (5 / 4 : ℝ) ^ s1 (t + 1) * (1 - x 0) ≤ 1 := by
              calc (5 / 4 : ℝ) ^ s1 (t + 1) * (1 - x 0)
                  ≤ (5 / 4 : ℝ) ^ (s1 t + 1) * (1 - x 0) :=
                      mul_le_mul_of_nonneg_right h54_pow (by linarith)
                _ = (5 / 4 : ℝ) * ((5 / 4 : ℝ) ^ s1 t * (1 - x 0)) := by
                      rw [pow_succ]; ring
                _ ≤ (5 / 4 : ℝ) * (1 - x t) :=
                      mul_le_mul_of_nonneg_left ih1 (by norm_num)
                _ ≤ (5 / 4 : ℝ) * (1 / 2) := by linarith
                _ ≤ 1 := by norm_num
            exact (le_div_iff₀ (by linarith : 0 < 1 - x 0)).mpr hprod
          · have hle_t : x t ≤ 1 / 2 := le_of_not_gt hgt_t
            have hcond : ¬ (1 / 2 < x t ∧ isStrideReal (x t) (x (t + 1))) := fun h => hgt_t h.1
            rw [hstep1]
            simp only [hcond, ↓reduceIte, add_zero]
            exact ih_le hle_t
  have hs2_bnd : ∀ t ≤ N, s2 t = 0 ∨ (4 / 3 : ℝ) ^ s2 t * x t ≤ 1 / 2 := by
    intro t ht
    induction t with
    | zero => left; simp [s2]
    | succ t ih =>
        obtain ⟨hx_next_nn, hstep_le⟩ := hmono t (by omega)
        have hstep2 : s2 (t + 1) = s2 t +
            (if x t ≤ 1 / 2 ∧ isStrideReal (x t) (x (t + 1)) then 1 else 0) := by
          dsimp only [s2]
          rw [Finset.range_add_one, Finset.filter_insert]
          split_ifs with hcond
          · rw [Finset.card_insert_of_notMem (by simp)]
          · simp
        rw [hstep2]
        by_cases hcond : x t ≤ 1 / 2 ∧ isStrideReal (x t) (x (t + 1))
        · have hstep_eq : (if x t ≤ 1 / 2 ∧ isStrideReal (x t) (x (t + 1)) then 1 else 0) = 1 := by
            split_ifs; rfl
          rw [hstep_eq]
          right
          have h34 : x (t + 1) ≤ (3 / 4 : ℝ) * x t := by
            rcases hcond.2 with ⟨hgt, _⟩ | ⟨_, hle34⟩
            · linarith
            · exact hle34
          rcases ih (by omega) with hs0 | ih_le
          · rw [hs0, zero_add, pow_one]
            linarith [hcond.1]
          · calc (4 / 3 : ℝ) ^ (s2 t + 1) * x (t + 1)
                = (4 / 3 : ℝ) ^ s2 t * ((4 / 3 : ℝ) * x (t + 1)) := by rw [pow_succ]; ring
              _ ≤ (4 / 3 : ℝ) ^ s2 t * ((4 / 3 : ℝ) * ((3 / 4 : ℝ) * x t)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left h34 (by norm_num)) (by positivity)
              _ = (4 / 3 : ℝ) ^ s2 t * x t := by ring
              _ ≤ 1 / 2 := ih_le
        · simp only [hcond, ↓reduceIte, add_zero]
          rcases ih (by omega) with hs0 | ih_le
          · exact Or.inl hs0
          · right
            exact le_trans (mul_le_mul_of_nonneg_left hstep_le (by positivity)) ih_le
  have h54_s1 : (5 / 4 : ℝ) ^ s1 N ≤ 1 / (1 - x 0) := by
    obtain ⟨hgt, hle⟩ := hs1_bnd N le_rfl
    by_cases hxN : 1 / 2 < x N
    · have h1 := hgt hxN
      have hxN_le : 1 - x N ≤ 1 := by linarith [(hx_range N le_rfl).1]
      exact (le_div_iff₀ (by linarith : 0 < 1 - x 0)).mpr (le_trans h1 hxN_le)
    · exact hle (le_of_not_gt hxN)
  have h54_s2 : (5 / 4 : ℝ) ^ s2 N ≤ 4 / ε ^ 2 := by
    have hpow_le : (5 / 4 : ℝ) ^ s2 N ≤ (4 / 3 : ℝ) ^ s2 N :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) (s2 N)
    refine le_trans hpow_le ?_
    rcases hs2_bnd N le_rfl with hs0 | hs_le
    · rw [hs0, pow_zero]
      have hsq1 : ε ^ 2 ≤ 1 := pow_le_one₀ hε0.le hε1.le
      exact (one_le_div (sq_pos_of_pos hε0)).mpr (by linarith)
    · have h8 : (4 / 3 : ℝ) ^ s2 N * (ε ^ 2 / 8) ≤ 1 / 2 := by
        calc (4 / 3 : ℝ) ^ s2 N * (ε ^ 2 / 8)
            ≤ (4 / 3 : ℝ) ^ s2 N * x N := mul_le_mul_of_nonneg_left hfin (by positivity)
          _ ≤ 1 / 2 := hs_le
      have heps : 0 < ε ^ 2 / 8 := by positivity
      have hdiv := (le_div_iff₀ heps).mpr h8
      linarith [show (1 / 2 : ℝ) / (ε ^ 2 / 8) = 4 / ε ^ 2 by field_simp [hε0.ne']; ring]
  have hpart :
      (∑ j : Fin N, if isStrideReal (x j.1) (x (j.1 + 1)) then (1 : ℕ) else 0) =
        s1 N + s2 N := by
    have hsum_range :
        (∑ j : Fin N, if isStrideReal (x j.1) (x (j.1 + 1)) then (1 : ℕ) else 0) =
          (Finset.range N |>.filter fun j => isStrideReal (x j) (x (j + 1))).card := by
      rw [Fin.sum_univ_eq_sum_range (fun j =>
        if isStrideReal (x j) (x (j + 1)) then (1 : ℕ) else 0)]
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hsum_range]
    dsimp only [s1, s2]
    have hunion :
        (Finset.range N |>.filter fun j => isStrideReal (x j) (x (j + 1))) =
          (Finset.range N |>.filter fun j => 1 / 2 < x j ∧ isStrideReal (x j) (x (j + 1))) ∪
          (Finset.range N |>.filter fun j => x j ≤ 1 / 2 ∧ isStrideReal (x j) (x (j + 1))) := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      constructor
      · intro ⟨hj, hst⟩
        by_cases hgt : 1 / 2 < x j
        · exact Or.inl ⟨hj, hgt, hst⟩
        · exact Or.inr ⟨hj, le_of_not_gt hgt, hst⟩
      · rintro (⟨hj, _, hst⟩ | ⟨hj, _, hst⟩) <;> exact ⟨hj, hst⟩
    have hdisj : Disjoint
        (Finset.range N |>.filter fun j => 1 / 2 < x j ∧ isStrideReal (x j) (x (j + 1)))
        (Finset.range N |>.filter fun j => x j ≤ 1 / 2 ∧ isStrideReal (x j) (x (j + 1))) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_filter] at hj1 hj2
      linarith
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  rw [hpart]
  have hprod_le : (5 / 4 : ℝ) ^ (s1 N + s2 N) ≤ 4 / ((1 - x 0) * ε ^ 2) := by
    rw [pow_add]
    calc (5 / 4 : ℝ) ^ s1 N * (5 / 4 : ℝ) ^ s2 N
        ≤ (1 / (1 - x 0)) * (4 / ε ^ 2) :=
            mul_le_mul h54_s1 h54_s2 (by positivity) (by positivity)
      _ = 4 / ((1 - x 0) * ε ^ 2) := by
            field_simp [show 1 - x 0 ≠ 0 by linarith, hε0.ne']
  have hlog_pos : 0 < Real.log (5 / 4 : ℝ) := Real.log_pos (by norm_num)
  have hlog_le := Real.log_le_log (by positivity) hprod_le
  rw [Real.log_pow] at hlog_le
  exact (le_div_iff₀ hlog_pos).mpr (by simpa [Nat.cast_add] using hlog_le)

end CompensatedStrideMartingale

/-! ## Section 2: `[JKZ25-E4]` Counterexamples & Repaired `Lemma 7` -/

section RepairedLemma7

/-- Published Section 6 rate constant in `TR25-064` `Lemma 7`:
`(1 - X₀)^25 * (ε / 2)^50 * log₂(1 / ε)`. -/
noncomputable def lem7PublishedC (X₀ ε : ℝ) : ℝ :=
  (1 - X₀) ^ 25 * (ε / 2) ^ 50 * Real.logb 2 (1 / ε)

/-- Repaired Section 6 rate constant for `Lemma 7`:
`(1 / 2) * (1 - X₀)^25 * (ε / 2)^50 * log₂(1 / ε)`, absorbing the integer `⌈8 log_{5/4}(·)⌉` slack. -/
noncomputable def lem7C (X₀ ε : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1 - X₀) ^ 25 * (ε / 2) ^ 50 * Real.logb 2 (1 / ε)

/-- Integer hitting-time cutoff `k* := ⌈8 * ln(4 / ((1 - X₀) ε^2)) / ln(5 / 4)⌉` in `Lemma 7`. -/
noncomputable def lem7KStar (X₀ ε : ℝ) : ℕ :=
  Nat.ceil (8 * Real.log (4 / ((1 - X₀) * ε ^ 2)) / Real.log (5 / 4))

-- Deterministic `Unit`-branching Markov chain witnessing `[JKZ25-E4]` at `s = 1`.
private noncomputable def detE4Step (_X₀ : ℝ) : ℕ → Unit → ℕ :=
  fun n _ => n + 1

private noncomputable def detE4Val (X₀ : ℝ) : ℕ → ℝ
  | 0 => X₀
  | n + 1 => max 0 (2 * detE4Val X₀ n - 1)

private noncomputable def detE4Weight (_ : ℕ) (_ : Unit) : ℝ := 1

/-- **`[JKZ25-E4]` Counterexamples to `TR25-064` Line `1122` (`jkz25_e4_lem7_l1122_counterexample`):**
1. At `X₀ = 99 / 100`, `ε = 1 / 4`, `s = 1`, the deterministic Markov chain `X_{i+1} = max(0, 2 X_i - 1)`
   satisfies all hypotheses of `Lemma 7` (`0 ≤ X_i < 1`, `X_{i+1} ≤ X_i`, `2 X_i - 1 ≤ X_{i+1}`, and
   `E[X_{i+1} | X_{≤i}] ≤ X_i^2`), yet `X₁ = 49 / 50 ≥ ε^2 / 8 = 1 / 128` holds with probability `1 > ε`.
2. At `X₀ = 9999 / 10000`, `ε = 1 / 4`, `s = 470`, the published rate `lem7PublishedC X₀ ε` gives
   `lem7PublishedC X₀ ε * 2 ^ 470 < 7` and therefore `ε^2 / 8 = 1 / 128 < 2 ^ (-lem7PublishedC X₀ ε * 2 ^ 470)`,
   directly refuting line `1122` of `TR25-064` and motivating `s ≥ lem7KStar X₀ ε + 1`. -/
theorem jkz25_e4_lem7_l1122_counterexample :
    (let X₀ : ℝ := 99 / 100
     let ε : ℝ := 1 / 4
     (∀ i : ℕ, 0 ≤ detE4Val X₀ i ∧ detE4Val X₀ i < 1 ∧
       detE4Val X₀ (i + 1) ≤ detE4Val X₀ i ∧
       2 * detE4Val X₀ i - 1 ≤ detE4Val X₀ (i + 1) ∧
       (∑ c : Unit, detE4Weight i c * detE4Val X₀ (detE4Step X₀ i c)) ≤ detE4Val X₀ i ^ 2) ∧
     ε ^ 2 / 8 ≤ detE4Val X₀ 1 ∧
     trajProb (detE4Step X₀) detE4Weight 1 0
       (fun ω => ε ^ 2 / 8 ≤ detE4Val X₀ (runSeqStep (detE4Step X₀) 0 ω)) = 1 ∧
     ε < (1 : ℝ)) ∧
    (let X₀ : ℝ := 9999 / 10000
     let ε : ℝ := 1 / 4
     let s : ℕ := 470
     lem7PublishedC X₀ ε * (2 : ℝ) ^ s < 7 ∧
     ε ^ 2 / 8 < (2 : ℝ) ^ (-lem7PublishedC X₀ ε * (2 : ℝ) ^ s)) := by
  constructor
  · dsimp only
    have hinv : ∀ i : ℕ, 0 ≤ detE4Val (99 / 100 : ℝ) i ∧ detE4Val (99 / 100 : ℝ) i < 1 := by
      intro i
      induction i with
      | zero => simp [detE4Val]; norm_num
      | succ i ih =>
          obtain ⟨ih0, ih1⟩ := ih
          simp only [detE4Val]
          exact ⟨le_max_left _ _, max_lt (by norm_num) (by linarith)⟩
    refine ⟨?_, ?_, ?_, by norm_num⟩
    · intro i
      obtain ⟨h0, h1⟩ := hinv i
      obtain ⟨h0n, h1n⟩ := hinv (i + 1)
      refine ⟨h0, h1, ?_, le_max_right _ _, ?_⟩
      · change max 0 (2 * detE4Val (99 / 100 : ℝ) i - 1) ≤ detE4Val (99 / 100 : ℝ) i
        exact max_le h0 (by linarith)
      · simp only [Fintype.sum_unique, detE4Weight, one_mul, detE4Step]
        change max 0 (2 * detE4Val (99 / 100 : ℝ) i - 1) ≤ detE4Val (99 / 100 : ℝ) i ^ 2
        exact max_le (sq_nonneg _) (by nlinarith)
    · simp only [detE4Val]; norm_num
    · unfold trajProb
      have hrun : ∀ ω : Fin 1 → Unit, runSeqStep (detE4Step (99 / 100 : ℝ)) 0 ω = 1 :=
        fun _ => rfl
      have hle : (1 / 4 : ℝ) ^ 2 / 8 ≤ detE4Val (99 / 100 : ℝ) 1 := by
        simp only [detE4Val]; norm_num
      have hprob : (∑ ω ∈ (Finset.univ.filter fun ω : Fin 1 → Unit =>
            (1 / 4 : ℝ) ^ 2 / 8 ≤ detE4Val (99 / 100 : ℝ)
              (runSeqStep (detE4Step (99 / 100 : ℝ)) 0 ω)),
            trajWeight (detE4Step (99 / 100 : ℝ)) detE4Weight 0 ω) =
          ∑ ω : Fin 1 → Unit, trajWeight (detE4Step (99 / 100 : ℝ)) detE4Weight 0 ω := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun ω _ => ?_
        have h1 : (1 / 4 : ℝ) ^ 2 / 8 ≤ detE4Val (99 / 100 : ℝ)
            (runSeqStep (detE4Step (99 / 100 : ℝ)) 0 ω) := by
          rw [hrun ω]; exact hle
        simp only [h1, ↓reduceIte]
      rw [hprob, Fintype.sum_unique]
      norm_num [trajWeight, detE4Weight]
  · dsimp only
    have hlog2 : Real.logb 2 (1 / (1 / 4 : ℝ)) = 2 := by
      rw [show (1 / (1 / 4 : ℝ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      norm_num
    have h100_pow : (2 : ℝ) ^ 325 < (10000 : ℝ) ^ 25 := by
      have h13 : (2 : ℕ) ^ 13 < 10000 := by decide
      have hnat : 2 ^ 325 < 10000 ^ 25 := by
        rw [show (325 : ℕ) = 13 * 25 by decide, pow_mul]
        exact Nat.pow_lt_pow_left h13 (by decide)
      exact_mod_cast hnat
    have hC_eq : lem7PublishedC (9999 / 10000 : ℝ) (1 / 4 : ℝ) * (2 : ℝ) ^ (470 : ℕ) =
        (2 : ℝ) ^ 321 / (10000 : ℝ) ^ 25 := by
      unfold lem7PublishedC
      rw [hlog2]
      have h1 : (1 - (9999 / 10000 : ℝ)) ^ 25 = ((10000 : ℝ) ^ 25)⁻¹ := by
        rw [show (1 - (9999 / 10000 : ℝ) : ℝ) = (10000 : ℝ)⁻¹ by norm_num, inv_pow]
      have h2 : ((1 / 4 : ℝ) / 2) ^ 50 = ((2 : ℝ) ^ 150)⁻¹ := by
        rw [show ((1 / 4 : ℝ) / 2 : ℝ) = ((2 : ℝ) ^ 3)⁻¹ by norm_num, inv_pow, ← pow_mul]
      rw [h1, h2]
      have h2_150 : (2 : ℝ) ^ (150 : ℕ) ≠ 0 := by positivity
      have h2_470 : (2 : ℝ) ^ (470 : ℕ) = (2 : ℝ) ^ 150 * (2 : ℝ) ^ 320 := by
        rw [← pow_add]
      rw [h2_470]
      field_simp [h2_150]
    have hlt_7 : lem7PublishedC (9999 / 10000 : ℝ) (1 / 4 : ℝ) * (2 : ℝ) ^ (470 : ℕ) < 7 := by
      rw [hC_eq, div_lt_iff₀ (by positivity)]
      have h321_lt : (2 : ℝ) ^ 321 < 7 * (2 : ℝ) ^ 325 := by
        have h325 : (2 : ℝ) ^ 325 = 16 * (2 : ℝ) ^ 321 := by
          rw [show (325 : ℕ) = 4 + 321 by decide, pow_add]; norm_num
        have h716 : (112 : ℝ) = 7 * 16 := by norm_num
        calc (2 : ℝ) ^ 321 = 1 * (2 : ℝ) ^ 321 := (one_mul _).symm
          _ < 112 * (2 : ℝ) ^ 321 := mul_lt_mul_of_pos_right (by norm_num) (pow_pos (by norm_num) 321)
          _ = 7 * (2 : ℝ) ^ 325 := by rw [h325, ← mul_assoc, ← h716]
      exact lt_trans h321_lt (mul_lt_mul_of_pos_left h100_pow (by norm_num : (0 : ℝ) < 7))
    refine ⟨hlt_7, ?_⟩
    have h7_eq : (1 / 4 : ℝ) ^ 2 / 8 = (2 : ℝ) ^ (-7 : ℝ) := by norm_num
    rw [h7_eq]
    have hneg_lt : (-7 : ℝ) < -lem7PublishedC (9999 / 10000 : ℝ) (1 / 4 : ℝ) * (2 : ℝ) ^ (470 : ℕ) := by
      rw [neg_mul]
      exact neg_lt_neg hlt_7
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hneg_lt

-- Exact power comparison `2 ^ 58 < 5 ^ 25`, establishing `8 / log₂(5/4) ≤ 25`.
private theorem five_pow_25_gt_two_pow_58 : 2 ^ 58 < 5 ^ 25 := by decide

-- Bound `8 * Real.log y / Real.log (5 / 4) ≤ 25 * Real.logb 2 y` for `1 ≤ y`.
private theorem eight_log54_le_twentyfive_logb2 {y : ℝ} (hy : 1 ≤ y) :
    8 * Real.log y / Real.log (5 / 4) ≤ 25 * Real.logb 2 y := by
  have hpow : (2 : ℝ) ^ 58 ≤ (5 : ℝ) ^ 25 := by exact_mod_cast five_pow_25_gt_two_pow_58.le
  have hlog_pow : 58 * Real.log 2 ≤ 25 * Real.log 5 := by
    have := Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow, Real.log_pow] at this
  have h54_eq : Real.log (5 / 4 : ℝ) = Real.log 5 - 2 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
      Real.log_pow]
    norm_num
  have hcmp : 8 * Real.log 2 ≤ 25 * Real.log (5 / 4 : ℝ) := by rw [h54_eq]; linarith
  have h54_pos : 0 < Real.log (5 / 4 : ℝ) := Real.log_pos (by norm_num)
  have h2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hy_nn : 0 ≤ Real.log y := Real.log_nonneg hy
  rw [Real.logb]
  have hdiv : 8 / Real.log (5 / 4 : ℝ) ≤ 25 / Real.log 2 :=
    (div_le_div_iff₀ h54_pos h2_pos).mpr hcmp
  calc 8 * Real.log y / Real.log (5 / 4 : ℝ)
      = (8 / Real.log (5 / 4 : ℝ)) * Real.log y := by ring
    _ ≤ (25 / Real.log 2) * Real.log y := mul_le_mul_of_nonneg_right hdiv hy_nn
    _ = 25 * (Real.log y / Real.log 2) := by ring

-- Total Markov trajectory probability is preserved when projecting onto a prefix `N ≤ s`.
private theorem trajWeight_sum_one_gen {S C : Type*} [Fintype C]
    (step : S → C → S) (w : S → C → ℝ) (hw1 : ∀ s, ∑ c : C, w s c = 1) :
    ∀ (N : ℕ) (s₀ : S), ∑ ω : Fin N → C, trajWeight step w s₀ ω = 1 := by
  intro N
  induction N with
  | zero => intro s₀; simp [trajWeight]
  | succ N ih =>
      intro s₀
      rw [← Equiv.sum_comp (snocEquiv N C).symm, Fintype.sum_prod_type]
      have hfac : ∀ pref : Fin N → C,
          (∑ c : C, trajWeight step w s₀ ((snocEquiv N C).symm (pref, c))) =
            trajWeight step w s₀ pref := by
        intro pref
        have hf : ∀ c : C, trajWeight step w s₀ ((snocEquiv N C).symm (pref, c)) =
            trajWeight step w s₀ pref * w (runSeqStep step s₀ pref) c := by
          intro c
          have hp : (fun j : Fin N => (snocEquiv N C).symm (pref, c) j.castSucc) = pref := by
            funext j; simp [snocEquiv]
          have hl : (snocEquiv N C).symm (pref, c) (Fin.last N) = c := by simp [snocEquiv]
          simp [trajWeight, hp, hl]
        simp_rw [hf, ← Finset.mul_sum, hw1, mul_one]
      simp_rw [hfac]
      exact ih s₀

-- Trajectory probability of a prefix event of length `N ≤ s` depends only on the `N`-prefix.
private theorem trajProb_prefix_take {S C : Type*} [Fintype C]
    (step : S → C → S) (w : S → C → ℝ) (hw1 : ∀ s, ∑ c : C, w s c = 1) :
    ∀ (N m : ℕ) (s₀ : S) (P : (Fin N → C) → Prop) [DecidablePred P],
      trajProb step w (N + m) s₀ (fun ω => P (fun j : Fin N => ω ⟨j.1, by omega⟩)) =
        trajProb step w N s₀ P
  | N, 0, s₀, P, _ => by
      unfold trajProb
      refine Finset.sum_congr rfl fun ω _ => rfl
  | N, m + 1, s₀, P, _ => by
      let f : (Fin (N + m + 1) → C) → ℝ := fun ω =>
        if P (fun j : Fin N => ω ⟨j.1, by omega⟩) then trajWeight step w s₀ ω else 0
      have hlhs : trajProb step w (N + (m + 1)) s₀
          (fun ω => P (fun j : Fin N => ω ⟨j.1, by omega⟩)) =
          ∑ ω : Fin (N + m + 1) → C, f ω := by
        unfold trajProb; rw [Finset.sum_filter]; rfl
      rw [hlhs, ← Equiv.sum_comp (snocEquiv (N + m) C).symm, Fintype.sum_prod_type]
      have hfac : ∀ pref : Fin (N + m) → C,
          (∑ c : C, f ((snocEquiv (N + m) C).symm (pref, c))) =
            if P (fun j : Fin N => pref ⟨j.1, by omega⟩)
            then trajWeight step w s₀ pref else 0 := by
        intro pref
        have hf : ∀ c : C, f ((snocEquiv (N + m) C).symm (pref, c)) =
            (if P (fun j : Fin N => pref ⟨j.1, by omega⟩)
             then trajWeight step w s₀ pref else 0) * w (runSeqStep step s₀ pref) c := by
          intro c
          dsimp only [f]
          have hp : (fun j : Fin (N + m) =>
              (snocEquiv (N + m) C).symm (pref, c) j.castSucc) = pref := by
            funext j; simp [snocEquiv]
          have hsub : (fun j : Fin N =>
              (snocEquiv (N + m) C).symm (pref, c) ⟨j.1, by omega⟩) =
              fun j : Fin N => pref ⟨j.1, by omega⟩ := by
            funext j
            have hj : (⟨j.1, by omega⟩ : Fin (N + m + 1)) =
                (⟨j.1, by omega⟩ : Fin (N + m)).castSucc := rfl
            rw [hj, congrFun hp ⟨j.1, by omega⟩]
          have hl : (snocEquiv (N + m) C).symm (pref, c) (Fin.last (N + m)) = c := by
            simp [snocEquiv]
          rw [hsub]
          split_ifs
          · simp [trajWeight, hp, hl]
          · simp
        simp_rw [hf, ← Finset.mul_sum, hw1, mul_one]
      simp_rw [hfac]
      have ih := trajProb_prefix_take step w hw1 N m s₀ P
      unfold trajProb at ih ⊢
      rw [Finset.sum_filter] at ih
      exact ih

-- One-step Markov probability bound conditioned on a good prefix event `G`.
private theorem trajProb_step_cond_markov {S C : Type*} [Fintype C]
    (step : S → C → S) (w : S → C → ℝ)
    (hw0 : ∀ s c, 0 ≤ w s c) (hw1 : ∀ s, ∑ c : C, w s c = 1)
    {N : ℕ} (s₀ : S) (G : (Fin N → C) → Prop) [DecidablePred G]
    (Bad : S → C → Prop) [∀ st, DecidablePred (Bad st)] {q : ℝ} (hq : 0 ≤ q)
    (hstep : ∀ pref : Fin N → C, 0 < trajWeight step w s₀ pref → G pref →
      (∑ c ∈ (Finset.univ.filter fun c : C => Bad (runSeqStep step s₀ pref) c),
        w (runSeqStep step s₀ pref) c) ≤ q) :
    trajProb step w (N + 1) s₀ (fun ω =>
      G (fun j => ω j.castSucc) ∧ Bad (runSeqStep step s₀ (fun j => ω j.castSucc))
        (ω (Fin.last N))) ≤ q := by
  classical
  unfold trajProb
  rw [Finset.sum_filter, ← Equiv.sum_comp (snocEquiv N C).symm, Fintype.sum_prod_type]
  have hrow : ∀ pref : Fin N → C,
      (∑ c : C,
        if G (fun j => (snocEquiv N C).symm (pref, c) j.castSucc) ∧
          Bad (runSeqStep step s₀ (fun j => (snocEquiv N C).symm (pref, c) j.castSucc))
            ((snocEquiv N C).symm (pref, c) (Fin.last N))
        then trajWeight step w s₀ ((snocEquiv N C).symm (pref, c)) else 0) ≤
      trajWeight step w s₀ pref * q := by
    intro pref
    have hterm : ∀ c : C,
        (if G (fun j => (snocEquiv N C).symm (pref, c) j.castSucc) ∧
          Bad (runSeqStep step s₀ (fun j => (snocEquiv N C).symm (pref, c) j.castSucc))
            ((snocEquiv N C).symm (pref, c) (Fin.last N))
         then trajWeight step w s₀ ((snocEquiv N C).symm (pref, c)) else 0) =
        trajWeight step w s₀ pref *
          (if G pref ∧ Bad (runSeqStep step s₀ pref) c
           then w (runSeqStep step s₀ pref) c else 0) := by
      intro c
      have hpc : (fun j : Fin N => (snocEquiv N C).symm (pref, c) j.castSucc) = pref := by
        funext j; simp [snocEquiv]
      have hlc : (snocEquiv N C).symm (pref, c) (Fin.last N) = c := by simp [snocEquiv]
      rw [hpc, hlc]
      split_ifs
      · simp [trajWeight, hpc, hlc]
      · simp
    simp_rw [hterm, ← Finset.mul_sum]
    by_cases hw_pos : 0 < trajWeight step w s₀ pref
    · refine mul_le_mul_of_nonneg_left ?_ hw_pos.le
      by_cases hG : G pref
      · have hfilt : (∑ c : C, if G pref ∧ Bad (runSeqStep step s₀ pref) c
            then w (runSeqStep step s₀ pref) c else 0) =
            ∑ c ∈ (Finset.univ.filter fun c : C => Bad (runSeqStep step s₀ pref) c),
              w (runSeqStep step s₀ pref) c := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun c _ => ?_
          simp [hG]
        rw [hfilt]
        exact hstep pref hw_pos hG
      · simp [hG, hq]
    · have hw_z : trajWeight step w s₀ pref = 0 :=
        le_antisymm (not_lt.mp hw_pos) (trajWeight_nonneg step w hw0 s₀ pref)
      simp [hw_z]
  calc (∑ pref : Fin N → C, _) ≤ ∑ pref : Fin N → C, trajWeight step w s₀ pref * q :=
        Finset.sum_le_sum fun pref _ => hrow pref
    _ = (∑ pref : Fin N → C, trajWeight step w s₀ pref) * q := (Finset.sum_mul _ _ _).symm
    _ = 1 * q := by rw [trajWeight_sum_one_gen step w hw1 N s₀]
    _ = q := one_mul q

-- Helper: `((Fin.range i).map ...)`: prefix of length `N ≤ M`.
private theorem runSeqStep_prefix {S C : Type*} (step : S → C → S) (s₀ : S) :
    ∀ (N M : ℕ) (hNM : N ≤ M) (ω : Fin M → C),
      runSeqStep step s₀ (fun j : Fin N => ω ⟨j.1, by omega⟩) =
        runSeqStep step s₀ (fun j : Fin N => ω ⟨j.1, Nat.lt_of_lt_of_le j.isLt hNM⟩) :=
  fun _ _ _ _ => rfl

/-- **Repaired Lemma 7 (`jkz25_lemma7_subhalf_potential_tail`, `[JKZ25-E4, E5]`):**
Let `0 < ε < 1` and `s₀ : S` satisfy `0 ≤ X₀ < 1` for `X₀ := val s₀`, and let `k* := lem7KStar X₀ ε`.
For any `s ≥ k* + 1` and any finite Markov chain `(step, w, val)` satisfying along all positive-weight
prefixes up to step `s - 1` the range `0 ≤ val (step st c) ≤ val st`, lower step `2 * val st - 1 ≤
val (step st c)`, and quadratic drift `E[val(step st c) | st] ≤ val(st)^2`:
`Pr[X_s ≥ 2 ^ (-lem7C X₀ ε * 2 ^ s)] ≤ ε`.
Proved via the compensated stride martingale (`compStrideDelta`) and `azuma_hoeffding_mgf`, with no
Doob bounded-differences assumption. -/
theorem jkz25_lemma7_subhalf_potential_tail {S C : Type*} [Fintype C]
    (step : S → C → S) (w : S → C → ℝ) (val : S → ℝ) (s₀ : S)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hX₀ : 0 ≤ val s₀ ∧ val s₀ < 1)
    (hw0 : ∀ st c, 0 ≤ w st c) (hw1 : ∀ st, ∑ c : C, w st c = 1)
    {s : ℕ} (hs : lem7KStar (val s₀) ε + 1 ≤ s)
    (hlaws : ∀ (j : ℕ), j < s → ∀ (pref : Fin j → C), 0 < trajWeight step w s₀ pref →
      let st := runSeqStep step s₀ pref
      (∀ c, 0 < w st c → 0 ≤ val (step st c) ∧ val (step st c) ≤ val st ∧
        2 * val st - 1 ≤ val (step st c)) ∧
      ∑ c : C, w st c * val (step st c) ≤ val st ^ 2) :
    trajProb step w s s₀
      (fun ω => (2 : ℝ) ^ (-lem7C (val s₀) ε * (2 : ℝ) ^ s) ≤ val (runSeqStep step s₀ ω)) ≤
      ε := by
  classical
  let X₀ : ℝ := val s₀
  let kStar : ℕ := lem7KStar X₀ ε
  change kStar + 1 ≤ s at hs
  have hk_pos : 1 ≤ kStar := by
    have h4_gt : (4 : ℝ) < 4 / ((1 - X₀) * ε ^ 2) := by
      have hden : 0 < (1 - X₀) * ε ^ 2 := mul_pos (by linarith [hX₀.2]) (sq_pos_of_pos hε0)
      have hden_lt : (1 - X₀) * ε ^ 2 < 1 := by
        have h1 : 1 - X₀ ≤ 1 := by linarith [hX₀.1]
        have h2 : ε ^ 2 < 1 := by nlinarith
        nlinarith
      exact (lt_div_iff₀ hden).mpr (by linarith)
    have hpos : 0 < 8 * Real.log (4 / ((1 - X₀) * ε ^ 2)) / Real.log (5 / 4) :=
      div_pos (mul_pos (by norm_num) (Real.log_pos (by linarith))) (Real.log_pos (by norm_num))
    exact Nat.ceil_pos.mpr hpos
  have hk_le_s : kStar ≤ s := by omega
  have hprefix_prop : ∀ (j : ℕ), j ≤ s → ∀ (pref : Fin j → C),
      0 < trajWeight step w s₀ pref →
      0 ≤ val (runSeqStep step s₀ pref) ∧ val (runSeqStep step s₀ pref) ≤ X₀ := by
    intro j hj
    induction j with
    | zero =>
        intro pref _; exact ⟨hX₀.1, le_rfl⟩
    | succ j ih =>
        intro pref htw
        let p : Fin j → C := fun i => pref i.castSucc
        have htw_eq : trajWeight step w s₀ pref =
            trajWeight step w s₀ p * w (runSeqStep step s₀ p) (pref (Fin.last j)) := rfl
        have hp_nn := trajWeight_nonneg step w hw0 s₀ p
        have hst_nn := hw0 (runSeqStep step s₀ p) (pref (Fin.last j))
        have hp_pos : 0 < trajWeight step w s₀ p := by
          by_contra hnp
          have h0 : trajWeight step w s₀ p = 0 := le_antisymm (not_lt.mp hnp) hp_nn
          rw [htw_eq, h0, zero_mul] at htw
          exact lt_irrefl 0 htw
        have hw_pos : 0 < w (runSeqStep step s₀ p) (pref (Fin.last j)) := by
          by_contra hnw
          have h0 : w (runSeqStep step s₀ p) (pref (Fin.last j)) = 0 :=
            le_antisymm (not_lt.mp hnw) hst_nn
          rw [htw_eq, h0, mul_zero] at htw
          exact lt_irrefl 0 htw
        obtain ⟨ih0, ihX⟩ := ih (by omega) p hp_pos
        obtain ⟨hnext, _⟩ := hlaws j (by omega) p hp_pos
        obtain ⟨h0, hle, _⟩ := hnext (pref (Fin.last j)) hw_pos
        have hrun_eq : runSeqStep step s₀ pref =
            step (runSeqStep step s₀ p) (pref (Fin.last j)) := rfl
        rw [hrun_eq]
        exact ⟨h0, le_trans hle ihX⟩
  have hstep_kstar_prob :
      trajProb step w kStar s₀ (fun ω => ε ^ 2 / 8 ≤ val (runSeqStep step s₀ ω)) ≤ ε / 2 := by
    let Δneg : S → C → ℝ := fun st c => -compStrideDelta step w val st c
    have hmean : ∀ st, ∑ c : C, w st c * Δneg st c = 0 := by
      intro st
      have h1 : ∑ c : C, w st c * Δneg st c =
          -(∑ c : C, w st c * compStrideDelta step w val st c) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun c _ => by dsimp only [Δneg]; ring
      rw [h1, compStrideDelta_mean_zero step w val hw1 st, neg_zero]
    have hbnd : ∀ st c, |Δneg st c| ≤ 1 := by
      intro st c; dsimp only [Δneg]; rw [abs_neg]
      exact compStrideDelta_abs_le_one step w val hw0 hw1 st c
    have haz := oneSided_azuma_hoeffding_of_mgf step w Δneg hk_pos one_pos
      (show 0 ≤ (5 / 24 : ℝ) * (kStar : ℝ) by positivity) hw0 hw1 hmean hbnd s₀
    have hneg_sum : ∀ ω : Fin kStar → C,
        martSum step Δneg s₀ ω = -martSum step (compStrideDelta step w val) s₀ ω := by
      clear * -
      intro ω
      suffices h : ∀ (M : ℕ) (η : Fin M → C),
          martSum step Δneg s₀ η = -martSum step (compStrideDelta step w val) s₀ η from
        h kStar ω
      intro M
      induction M with
      | zero => intro _; simp [martSum]
      | succ M ih =>
          intro η
          simp only [martSum]
          rw [ih (fun j => η j.castSucc)]
          dsimp only [Δneg]
          ring
    have hsub :
        (Finset.univ.filter fun ω : Fin kStar → C =>
            0 < trajWeight step w s₀ ω ∧ ε ^ 2 / 8 ≤ val (runSeqStep step s₀ ω)) ⊆
          Finset.univ.filter fun ω : Fin kStar → C =>
            (5 / 24 : ℝ) * (kStar : ℝ) ≤ martSum step Δneg s₀ ω := by
      intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
      obtain ⟨htw_pos, hge⟩ := hω
      let x : ℕ → ℝ := fun t =>
        if ht : t ≤ kStar then val (runSeqStep step s₀ (fun i : Fin t => ω ⟨i.1, by omega⟩))
        else 0
      have hpref_pos : ∀ (t : ℕ) (ht : t ≤ kStar),
          0 < trajWeight step w s₀ (fun i : Fin t => ω ⟨i.1, by omega⟩) := by
        intro t ht
        induction t with
        | zero => simp [trajWeight]
        | succ t iht =>
            have hrem_pos : ∀ (m : ℕ) (hm : m ≤ kStar),
                (0 < trajWeight step w s₀ (fun i : Fin m => ω ⟨i.1, Nat.lt_of_lt_of_le i.isLt hm⟩)) →
                ∀ (r : ℕ) (hr : r ≤ m),
                  0 < trajWeight step w s₀
                    (fun i : Fin r => ω ⟨i.1, Nat.lt_of_lt_of_le i.isLt (le_trans hr hm)⟩) := by
              clear * - hw0
              intro m hm hpos r hr
              induction m with
              | zero =>
                  have hr0 : r = 0 := by omega
                  subst hr0; exact hpos
              | succ m ihm =>
                  by_cases hrm : r = m + 1
                  · subst hrm; exact hpos
                  · have hrm_le : r ≤ m := by omega
                    let pm : Fin m → C := fun i =>
                      (fun j : Fin (m + 1) => ω ⟨j.1, Nat.lt_of_lt_of_le j.isLt hm⟩) i.castSucc
                    have htw_eq : trajWeight step w s₀
                        (fun j : Fin (m + 1) => ω ⟨j.1, Nat.lt_of_lt_of_le j.isLt hm⟩) =
                        trajWeight step w s₀ pm *
                          w (runSeqStep step s₀ pm) (ω ⟨m, by omega⟩) := rfl
                    have hpm_pos : 0 < trajWeight step w s₀ pm := by
                      by_contra hnp
                      have h0 : trajWeight step w s₀ pm = 0 :=
                        le_antisymm (not_lt.mp hnp) (trajWeight_nonneg step w hw0 s₀ pm)
                      rw [htw_eq, h0, zero_mul] at hpos
                      exact lt_irrefl 0 hpos
                    exact ihm (by omega) hpm_pos hrm_le
            exact hrem_pos kStar le_rfl htw_pos (t + 1) ht
      have hmono_x : ∀ j < kStar, 0 ≤ x (j + 1) ∧ x (j + 1) ≤ x j := by
        intro j hj
        have hj1 : j + 1 ≤ kStar := by omega
        have hpj := hpref_pos j (by omega)
        have hpj1 := hpref_pos (j + 1) hj1
        let pj : Fin j → C := fun i => ω ⟨i.1, by omega⟩
        let pj1 : Fin (j + 1) → C := fun i => ω ⟨i.1, by omega⟩
        have hrun_j1 : runSeqStep step s₀ pj1 = step (runSeqStep step s₀ pj) (ω ⟨j, hj⟩) := rfl
        have htw_j1 : trajWeight step w s₀ pj1 =
            trajWeight step w s₀ pj * w (runSeqStep step s₀ pj) (ω ⟨j, hj⟩) := rfl
        have hw_j_pos : 0 < w (runSeqStep step s₀ pj) (ω ⟨j, hj⟩) := by
          by_contra hnw
          have h0 : w (runSeqStep step s₀ pj) (ω ⟨j, hj⟩) = 0 :=
            le_antisymm (not_lt.mp hnw) (hw0 _ _)
          rw [htw_j1, h0, mul_zero] at hpj1
          exact lt_irrefl 0 hpj1
        obtain ⟨hnext, _⟩ := hlaws j (by omega) pj hpj
        obtain ⟨h0, hle, _⟩ := hnext (ω ⟨j, hj⟩) hw_j_pos
        dsimp only [x]
        simp only [hj1, ↓reduceDIte, show j ≤ kStar by omega, ↓reduceDIte]
        rw [show (fun i : Fin (j + 1) => ω ⟨i.1, by omega⟩) = pj1 from rfl, hrun_j1]
        exact ⟨h0, hle⟩
      have hx0_eq : x 0 = X₀ := by simp [x, runSeqStep, X₀]
      have hxK_eq : x kStar = val (runSeqStep step s₀ ω) := by
        simp only [x, le_rfl, ↓reduceDIte]
      have hdet := det_stride_count_le x kStar hε0 hε1 (hx0_eq ▸ hX₀.1) (hx0_eq ▸ hX₀.2)
        hmono_x (hxK_eq ▸ hge)
      rw [hx0_eq] at hdet
      have hk_ceil : 8 * (Real.log (4 / ((1 - X₀) * ε ^ 2)) / Real.log (5 / 4)) ≤ (kStar : ℝ) := by
        rw [← mul_div_assoc]
        exact Nat.le_ceil _
      have hstride_le :
          (∑ j : Fin kStar, if isStrideReal (x j.1) (x (j.1 + 1)) then (1 : ℝ) else 0) ≤
            (kStar : ℝ) / 8 := by
        have hcast :
            (∑ j : Fin kStar, if isStrideReal (x j.1) (x (j.1 + 1)) then (1 : ℝ) else 0) =
              ((∑ j : Fin kStar,
                if isStrideReal (x j.1) (x (j.1 + 1)) then (1 : ℕ) else 0 : ℕ) : ℝ) := by
          push_cast; rfl
        rw [hcast]
        linarith
      have hx_match :
          (∑ j : Fin kStar,
            if isStrideReal (val (runSeqStep step s₀ (fun i : Fin j.1 => ω ⟨i.1, by omega⟩)))
                (val (step (runSeqStep step s₀ (fun i : Fin j.1 => ω ⟨i.1, by omega⟩)) (ω j)))
            then (1 : ℝ) else 0) =
          ∑ j : Fin kStar, if isStrideReal (x j.1) (x (j.1 + 1)) then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hj1 : j.1 ≤ kStar := by omega
        have hj2 : j.1 + 1 ≤ kStar := by omega
        have hxj : x j.1 = val (runSeqStep step s₀ (fun i : Fin j.1 => ω ⟨i.1, by omega⟩)) := by
          simp [x, hj1]
        have hxj1 : x (j.1 + 1) =
            val (step (runSeqStep step s₀ (fun i : Fin j.1 => ω ⟨i.1, by omega⟩)) (ω j)) := by
          simp only [x, hj2, ↓reduceDIte]
          rfl
        rw [hxj, hxj1]
      have hprob_sum_ge : (kStar : ℝ) / 3 ≤ ∑ j : Fin kStar,
          strideProb step w val
            (runSeqStep step s₀ (fun i : Fin j.1 => ω ⟨i.1, by omega⟩)) := by
        calc (kStar : ℝ) / 3
            = ∑ _j : Fin kStar, (1 / 3 : ℝ) := by
                rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
          _ ≤ ∑ j : Fin kStar, strideProb step w val
                (runSeqStep step s₀ (fun i : Fin j.1 => ω ⟨i.1, by omega⟩)) := by
              refine Finset.sum_le_sum fun j _ => ?_
              have hpj := hpref_pos j.1 (by omega)
              obtain ⟨hs0_j, hsX_j⟩ := hprefix_prop j.1 (by omega) _ hpj
              obtain ⟨hnext_j, hsq_j⟩ := hlaws j.1 (by omega) _ hpj
              exact strideProb_ge_third step w val _ (hw0 _) (hw1 _) hs0_j (by linarith [hX₀.2])
                hnext_j hsq_j
      rw [hneg_sum, martSum_compStride_eq, hx_match]
      linarith
    have hprob_sub :
        trajProb step w kStar s₀ (fun ω => ε ^ 2 / 8 ≤ val (runSeqStep step s₀ ω)) ≤
          ∑ ω ∈ (Finset.univ.filter fun ω : Fin kStar → C =>
              (5 / 24 : ℝ) * (kStar : ℝ) ≤ martSum step Δneg s₀ ω),
            trajWeight step w s₀ ω := by
      unfold trajProb
      rw [Finset.sum_filter]
      have hzero_out :
          (∑ ω : Fin kStar → C,
              if ε ^ 2 / 8 ≤ val (runSeqStep step s₀ ω)
              then trajWeight step w s₀ ω else 0) =
            ∑ ω ∈ (Finset.univ.filter fun ω : Fin kStar → C =>
                0 < trajWeight step w s₀ ω ∧ ε ^ 2 / 8 ≤ val (runSeqStep step s₀ ω)),
              trajWeight step w s₀ ω := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases htw : 0 < trajWeight step w s₀ ω
        · simp [htw]
        · have hwz : trajWeight step w s₀ ω = 0 :=
            le_antisymm (not_lt.mp htw) (trajWeight_nonneg step w hw0 s₀ ω)
          simp [hwz]
      rw [hzero_out]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ =>
        trajWeight_nonneg step w hw0 s₀ ω
    have hexp_bnd :
        Real.exp (-((5 / 24 : ℝ) * (kStar : ℝ)) ^ 2 / (2 * (kStar : ℝ) * (1 : ℝ) ^ 2)) ≤
          ε / 2 := by
      have hk_ge_two_eps : 8 * Real.log (4 / ε ^ 2) / Real.log (5 / 4) ≤ (kStar : ℝ) := by
        have h4le : 4 / ε ^ 2 ≤ 4 / ((1 - X₀) * ε ^ 2) := by
          have hden : 0 < (1 - X₀) * ε ^ 2 := mul_pos (by linarith [hX₀.2]) (sq_pos_of_pos hε0)
          exact div_le_div_of_nonneg_left (by norm_num) hden
            (mul_le_of_le_one_left (sq_nonneg ε) (by linarith [hX₀.1]))
        have hlog_le : Real.log (4 / ε ^ 2) ≤ Real.log (4 / ((1 - X₀) * ε ^ 2)) :=
          Real.log_le_log (by positivity) h4le
        have h54_pos : 0 < Real.log (5 / 4 : ℝ) := Real.log_pos (by norm_num)
        exact le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le (by norm_num))
          h54_pos.le) (Nat.le_ceil _)
      have hlog4_eq : Real.log (4 / ε ^ 2) = 2 * Real.log (2 / ε) := by
        rw [show (4 / ε ^ 2 : ℝ) = (2 / ε) ^ (2 : ℕ) by ring, Real.log_pow]
        norm_num
      have h54_lt : Real.log (5 / 4 : ℝ) < 1 / 4 := by
        have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 4)
          (by norm_num : (5 / 4 : ℝ) ≠ 1)
        linarith
      have h54_pos : 0 < Real.log (5 / 4 : ℝ) := Real.log_pos (by norm_num)
      have hk_gt : 64 * Real.log (2 / ε) < (kStar : ℝ) := by
        have hlt_inv : 4 < (Real.log (5 / 4 : ℝ))⁻¹ := by
          have h := one_div_lt_one_div_of_lt h54_pos h54_lt
          linarith [show (1 / (1 / 4 : ℝ) : ℝ) = 4 by norm_num, one_div (Real.log (5 / 4 : ℝ))]
        have h2e_pos : 0 < Real.log (2 / ε) := Real.log_pos (by
          rw [lt_div_iff₀ hε0]; linarith)
        have h64 : 64 * Real.log (2 / ε) < 16 * Real.log (2 / ε) / Real.log (5 / 4) := by
          rw [div_eq_mul_inv (16 * Real.log (2 / ε)) (Real.log (5 / 4))]
          nlinarith
        rw [hlog4_eq] at hk_ge_two_eps
        have hmul_eq : 8 * (2 * Real.log (2 / ε)) / Real.log (5 / 4) =
            16 * Real.log (2 / ε) / Real.log (5 / 4) := by ring
        linarith
      have hk_ne : (kStar : ℝ) ≠ 0 := by positivity
      have hexp_eq : -((5 / 24 : ℝ) * (kStar : ℝ)) ^ 2 / (2 * (kStar : ℝ) * (1 : ℝ) ^ 2) =
          -(25 / 1152 : ℝ) * (kStar : ℝ) := by
        field_simp [hk_ne]; ring
      rw [hexp_eq]
      have harg_le : -(25 / 1152 : ℝ) * (kStar : ℝ) ≤ -Real.log (2 / ε) := by linarith
      calc Real.exp (-(25 / 1152 : ℝ) * (kStar : ℝ))
          ≤ Real.exp (-Real.log (2 / ε)) := Real.exp_le_exp.mpr harg_le
        _ = ε / 2 := by
            rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    exact le_trans hprob_sub (le_trans haz hexp_bnd)
  let t : ℕ := s - kStar
  have hs_eq : s = kStar + t := by omega
  let thresh : ℕ → ℝ := fun i => ε ^ (2 ^ i + 1) / ((2 : ℝ) ^ (i + 3))
  have hthresh_0 : thresh 0 = ε ^ 2 / 8 := by simp [thresh]; ring
  have hthresh_pos : ∀ i, 0 < thresh i := fun i => by positivity
  let goodUpTo : ∀ (i : ℕ), (Fin (kStar + i) → C) → Prop := fun i ω =>
    ∀ (r : ℕ) (hr : r ≤ i),
      val (runSeqStep step s₀
        (fun j : Fin (kStar + r) => ω ⟨j.1, Nat.lt_of_lt_of_le j.isLt (Nat.add_le_add_left hr kStar)⟩)) <
        thresh r
  have hbad_chain : ∀ i : ℕ, kStar + i ≤ s →
      trajProb step w (kStar + i) s₀ (fun ω => ¬ goodUpTo i ω) ≤
        ε / 2 + ∑ r ∈ Finset.range i, ε / (2 : ℝ) ^ (r + 2) := by
    intro i
    induction i with
    | zero =>
        intro _
        simp only [Finset.range_zero, Finset.sum_empty, add_zero]
        have hiff : ∀ ω : Fin (kStar + 0) → C,
            (¬ goodUpTo 0 ω) ↔ ε ^ 2 / 8 ≤ val (runSeqStep step s₀ ω) := by
          intro ω
          dsimp only [goodUpTo]
          constructor
          · intro hnot
            push Not at hnot
            obtain ⟨r, hr, hge⟩ := hnot
            have hr0 : r = 0 := by omega
            subst hr0
            rw [hthresh_0] at hge
            convert hge using 2
          · intro hge hall
            have h0 := hall 0 le_rfl
            rw [hthresh_0] at h0
            have heq : runSeqStep step s₀ (fun j : Fin (kStar + 0) => ω ⟨j.1, by omega⟩) =
                runSeqStep step s₀ ω := rfl
            rw [heq] at h0
            linarith
        have heq_p : trajProb step w (kStar + 0) s₀ (fun ω => ¬ goodUpTo 0 ω) =
            trajProb step w kStar s₀ (fun ω => ε ^ 2 / 8 ≤ val (runSeqStep step s₀ ω)) := by
          unfold trajProb
          refine Finset.sum_congr (by ext ω; simp [hiff ω]) fun _ _ => rfl
        rw [heq_p]
        exact hstep_kstar_prob
    | succ i ih =>
        intro hi_le
        have hsplit_ev : ∀ ω : Fin (kStar + (i + 1)) → C,
            (¬ goodUpTo (i + 1) ω) →
            (¬ goodUpTo i (fun j : Fin (kStar + i) => ω ⟨j.1, by omega⟩)) ∨
            (goodUpTo i (fun j : Fin (kStar + i) => ω ⟨j.1, by omega⟩) ∧
              thresh (i + 1) ≤ val (runSeqStep step s₀ ω)) := by
          intro ω hnot
          by_cases hg : goodUpTo i (fun j : Fin (kStar + i) => ω ⟨j.1, by omega⟩)
          · refine Or.inr ⟨hg, ?_⟩
            by_contra hlt
            apply hnot
            intro r hr
            by_cases hri : r ≤ i
            · exact hg r hri
            · have hr_eq : r = i + 1 := by omega
              subst hr_eq
              convert not_le.mp hlt
          · exact Or.inl hg
        have hle_or :
            trajProb step w (kStar + (i + 1)) s₀ (fun ω => ¬ goodUpTo (i + 1) ω) ≤
              trajProb step w (kStar + (i + 1)) s₀ (fun ω =>
                ¬ goodUpTo i (fun j : Fin (kStar + i) => ω ⟨j.1, by omega⟩)) +
              trajProb step w (kStar + (i + 1)) s₀ (fun ω =>
                goodUpTo i (fun j : Fin (kStar + i) => ω ⟨j.1, by omega⟩) ∧
                  thresh (i + 1) ≤ val (runSeqStep step s₀ ω)) := by
          unfold trajProb
          rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun ω _ => ?_
          have hw_nn := trajWeight_nonneg step w hw0 s₀ ω
          by_cases h1 : ¬ goodUpTo (i + 1) ω
          · rcases hsplit_ev ω h1 with ha | hb
            · simp [h1, ha]
            · simp [h1, hb]
          · simp only [h1, ↓reduceIte]
            split_ifs <;> linarith
        have hpref_ev :
            trajProb step w (kStar + (i + 1)) s₀ (fun ω =>
                ¬ goodUpTo i (fun j : Fin (kStar + i) => ω ⟨j.1, by omega⟩)) =
              trajProb step w (kStar + i) s₀ (fun ω => ¬ goodUpTo i ω) := by
          have hadd : ∀ (a b : ℕ) (ha : kStar + i ≤ a) (hb : kStar + i ≤ b) (h : a = b)
              (Q : (Fin (kStar + i) → C) → Prop) [DecidablePred Q],
              trajProb step w a s₀ (fun ω => Q (fun j => ω ⟨j.1, Nat.lt_of_lt_of_le j.2 ha⟩)) =
                trajProb step w b s₀ (fun ω => Q (fun j => ω ⟨j.1, Nat.lt_of_lt_of_le j.2 hb⟩)) := by
            intro a b ha hb h Q _; cases h; rfl
          have ht := trajProb_prefix_take step w hw1 (kStar + i) 1 s₀ (fun ω => ¬ goodUpTo i ω)
          rw [← ht]
          exact hadd (kStar + (i + 1)) ((kStar + i) + 1) (by omega) (by omega)
            (Nat.add_assoc kStar i 1).symm (fun ω => ¬ goodUpTo i ω)
        have hstep_ev :
            trajProb step w (kStar + (i + 1)) s₀ (fun ω =>
                goodUpTo i (fun j : Fin (kStar + i) => ω ⟨j.1, by omega⟩) ∧
                  thresh (i + 1) ≤ val (runSeqStep step s₀ ω)) ≤
              ε / (2 : ℝ) ^ (i + 2) := by
          have hrew_bad :
              trajProb step w (kStar + (i + 1)) s₀ (fun ω =>
                  goodUpTo i (fun j : Fin (kStar + i) => ω ⟨j.1, by omega⟩) ∧
                    thresh (i + 1) ≤ val (runSeqStep step s₀ ω)) =
                trajProb step w ((kStar + i) + 1) s₀ (fun ω =>
                  goodUpTo i (fun j => ω j.castSucc) ∧
                    thresh (i + 1) ≤
                      val (step (runSeqStep step s₀ (fun j => ω j.castSucc))
                        (ω (Fin.last (kStar + i))))) := rfl
          rw [hrew_bad]
          refine trajProb_step_cond_markov step w hw0 hw1 s₀ (goodUpTo i)
            (fun st c => thresh (i + 1) ≤ val (step st c)) (by positivity) (fun pref htw hg => ?_)
          have hgood_i : val (runSeqStep step s₀ pref) < thresh i := hg i le_rfl
          have hnn_pref : 0 ≤ val (runSeqStep step s₀ pref) :=
            (hprefix_prop (kStar + i) (by omega) pref htw).1
          obtain ⟨hnext_p, hsq_p⟩ := hlaws (kStar + i) (by omega) pref htw
          have hsq_strict : (val (runSeqStep step s₀ pref)) ^ 2 ≤ thresh i ^ 2 :=
            pow_le_pow_left₀ hnn_pref hgood_i.le 2
          have hmark :
              thresh (i + 1) *
                  (∑ c ∈ (Finset.univ.filter fun c : C =>
                      thresh (i + 1) ≤ val (step (runSeqStep step s₀ pref) c)),
                    w (runSeqStep step s₀ pref) c) ≤
                ∑ c : C, w (runSeqStep step s₀ pref) c * val (step (runSeqStep step s₀ pref) c) := by
            rw [Finset.mul_sum, Finset.sum_filter]
            refine Finset.sum_le_sum fun c _ => ?_
            by_cases hc : thresh (i + 1) ≤ val (step (runSeqStep step s₀ pref) c)
            · simp only [hc, ↓reduceIte]
              rw [mul_comm]
              exact mul_le_mul_of_nonneg_left hc (hw0 _ _)
            · simp only [hc, ↓reduceIte]
              by_cases hwc : 0 < w (runSeqStep step s₀ pref) c
              · exact mul_nonneg hwc.le (hnext_p c hwc).1
              · have hwz : w (runSeqStep step s₀ pref) c = 0 :=
                  le_antisymm (not_lt.mp hwc) (hw0 _ _)
                simp [hwz]
          have hdiv := (le_div_iff₀' (hthresh_pos (i + 1))).mpr
            (le_trans hmark (le_trans hsq_p hsq_strict))
          have halg : thresh i ^ 2 / thresh (i + 1) = ε / (2 : ℝ) ^ (i + 2) := by
            dsimp only [thresh]
            have hpe : 2 ^ (i + 1) + 1 + 1 = (2 ^ i + 1) * 2 := by rw [pow_succ]; ring
            have hε_eq : ε ^ ((2 ^ i + 1) * 2) = ε * ε ^ (2 ^ (i + 1) + 1) := by
              rw [← hpe, pow_succ, mul_comm]
            have h2_eq : ((2 : ℝ) ^ (i + 3)) ^ 2 = (2 : ℝ) ^ (i + 2) * (2 : ℝ) ^ (i + 1 + 3) := by
              rw [← pow_mul, ← pow_add]; congr 1; ring
            rw [div_pow, div_div_div_eq, ← pow_mul, hε_eq, h2_eq]
            field_simp [hε0.ne', (by positivity : (2 : ℝ) ^ (i + 2) ≠ 0),
              (by positivity : (2 : ℝ) ^ (i + 1 + 3) ≠ 0),
              (by positivity : ε ^ (2 ^ (i + 1) + 1) ≠ 0)]
          exact hdiv.trans_eq halg
        rw [hpref_ev] at hle_or
        rw [Finset.range_add_one, Finset.sum_insert Finset.notMem_range_self]
        linarith [ih (by omega)]
  have hgeom : ∀ n : ℕ, ∑ r ∈ Finset.range n, ε / (2 : ℝ) ^ (r + 2) ≤ ε / 2 := by
    intro n
    have hid : ∑ r ∈ Finset.range n, (1 / (2 : ℝ) ^ (r + 2)) =
        (1 / 2 : ℝ) - (1 / (2 : ℝ) ^ (n + 1)) := by
      induction n with
      | zero => norm_num
      | succ n ihn =>
          rw [Finset.sum_range_succ, ihn, pow_succ]
          ring
    have hmul : ∑ r ∈ Finset.range n, ε / (2 : ℝ) ^ (r + 2) =
        ε * ∑ r ∈ Finset.range n, (1 / (2 : ℝ) ^ (r + 2)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hmul, hid]
    have hnn : 0 ≤ (1 / (2 : ℝ) ^ (n + 1)) := by positivity
    nlinarith
  have hrate_bnd : (2 : ℝ) ^ (-lem7C X₀ ε * (2 : ℝ) ^ s) ≥ thresh t := by
    let M : ℝ := 4 / ((1 - X₀) * ε ^ 2)
    have hM_ge4 : 4 ≤ M := by
      have hden : 0 < (1 - X₀) * ε ^ 2 := mul_pos (by linarith [hX₀.2]) (sq_pos_of_pos hε0)
      have hle1 : (1 - X₀) * ε ^ 2 ≤ 1 := by
        have h1 : 1 - X₀ ≤ 1 := by linarith [hX₀.1]
        have h2 : ε ^ 2 ≤ 1 := by nlinarith
        nlinarith
      exact (le_div_iff₀ hden).mpr (by linarith)
    have hlogM_le : 8 * Real.log M / Real.log (5 / 4) ≤ 25 * Real.logb 2 M :=
      eight_log54_le_twentyfive_logb2 (by linarith)
    have hk_lt : (kStar : ℝ) < 25 * Real.logb 2 M + 1 := by
      have hc : (kStar : ℝ) < 8 * Real.log M / Real.log (5 / 4) + 1 :=
        Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith)))
          (Real.log_pos (by norm_num)).le)
      linarith
    have h2k_le : (2 : ℝ) ^ kStar ≤ 2 * M ^ 25 := by
      have hpow_le : (2 : ℝ) ^ (kStar : ℝ) ≤ (2 : ℝ) ^ (25 * Real.logb 2 M + 1) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_lt.le
      rw [Real.rpow_natCast] at hpow_le
      have hrhs : (2 : ℝ) ^ (25 * Real.logb 2 M + 1) = 2 * M ^ 25 := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm (25 : ℝ) (Real.logb 2 M),
          Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
          show (25 : ℝ) = ((25 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        ring
      exact hpow_le.trans_eq hrhs
    have hM25_eq : ((1 - X₀) ^ 25 * (ε / 2) ^ 50) * M ^ 25 = 1 := by
      dsimp only [M]
      have h1X : 1 - X₀ ≠ 0 := by linarith [hX₀.2]
      have he : ε ≠ 0 := hε0.ne'
      field_simp [h1X, he]
      ring
    have hC_mul : lem7C X₀ ε * (2 : ℝ) ^ kStar ≤ Real.logb 2 (1 / ε) := by
      unfold lem7C
      calc (1 / 2 : ℝ) * (1 - X₀) ^ 25 * (ε / 2) ^ 50 * Real.logb 2 (1 / ε) * (2 : ℝ) ^ kStar
          ≤ (1 / 2 : ℝ) * (1 - X₀) ^ 25 * (ε / 2) ^ 50 * Real.logb 2 (1 / ε) *
              (2 * M ^ 25) := by
            refine mul_le_mul_of_nonneg_left h2k_le ?_
            have hl : 0 ≤ Real.logb 2 (1 / ε) :=
              Real.logb_nonneg (by norm_num) ((one_le_div hε0).mpr hε1.le)
            have h1X : 0 ≤ (1 - X₀) ^ 25 := by linarith [hX₀.2] |> le_of_lt |> (pow_nonneg · 25)
            positivity
        _ = ((1 - X₀) ^ 25 * (ε / 2) ^ 50 * M ^ 25) * Real.logb 2 (1 / ε) := by ring
        _ = Real.logb 2 (1 / ε) := by rw [hM25_eq, one_mul]
    have h2s_eq : (2 : ℝ) ^ s = (2 : ℝ) ^ kStar * (2 : ℝ) ^ t := by
      rw [hs_eq, pow_add]
    have hexp_le : lem7C X₀ ε * (2 : ℝ) ^ s ≤ (2 : ℝ) ^ t * Real.logb 2 (1 / ε) := by
      rw [h2s_eq, show lem7C X₀ ε * ((2 : ℝ) ^ kStar * (2 : ℝ) ^ t) =
          (lem7C X₀ ε * (2 : ℝ) ^ kStar) * (2 : ℝ) ^ t by ring]
      calc (lem7C X₀ ε * (2 : ℝ) ^ kStar) * (2 : ℝ) ^ t
          ≤ Real.logb 2 (1 / ε) * (2 : ℝ) ^ t := mul_le_mul_of_nonneg_right hC_mul (by positivity)
        _ = (2 : ℝ) ^ t * Real.logb 2 (1 / ε) := by ring
    have hpow_ge : (2 : ℝ) ^ (-(2 : ℝ) ^ t * Real.logb 2 (1 / ε)) ≤
        (2 : ℝ) ^ (-lem7C X₀ ε * (2 : ℝ) ^ s) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hbase_eq : (2 : ℝ) ^ (-(2 : ℝ) ^ t * Real.logb 2 (1 / ε)) = ε ^ (2 ^ t) := by
      have hlog_neg : -(Real.logb 2 (1 / ε)) = Real.logb 2 ε := by
        rw [one_div, Real.logb_inv]; ring
      rw [show -(2 : ℝ) ^ t * Real.logb 2 (1 / ε) = Real.logb 2 ε * (2 : ℝ) ^ t by
        rw [← hlog_neg]; ring]
      have h2t_eq : (2 : ℝ) ^ t = ((2 ^ t : ℕ) : ℝ) := by push_cast; rfl
      rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hε0,
        h2t_eq, Real.rpow_natCast]
    have hthresh_le : thresh t ≤ ε ^ (2 ^ t) := by
      dsimp only [thresh]
      have h1 : ε ^ (2 ^ t + 1) ≤ ε ^ (2 ^ t) := by
        rw [pow_succ]
        exact mul_le_of_le_one_right (by positivity) hε1.le
      have h2 : ε ^ (2 ^ t + 1) / ((2 : ℝ) ^ (t + 3)) ≤ ε ^ (2 ^ t + 1) :=
        div_le_self (by positivity) (by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ (t + 3)))
      exact le_trans h2 h1
    exact le_trans hthresh_le (hbase_eq ▸ hpow_ge)
  have hmono_ev_aux : ∀ (a : ℕ) (_ha : a = kStar + t) (lb : ℝ) (_hlb : thresh t ≤ lb),
      trajProb step w a s₀ (fun ω => lb ≤ val (runSeqStep step s₀ ω)) ≤
        trajProb step w (kStar + t) s₀ (fun ω => ¬ goodUpTo t ω) := by
    rintro a rfl lb hlb
    unfold trajProb
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_le_sum fun ω _ => ?_
    have hw_nn := trajWeight_nonneg step w hw0 s₀ ω
    by_cases h1 : lb ≤ val (runSeqStep step s₀ ω)
    · have hnot : ¬ goodUpTo t ω := fun hg => by
        have hlt := hg t le_rfl
        have hrun_eq : runSeqStep step s₀
            (fun j : Fin (kStar + t) => ω ⟨j.1, Nat.lt_of_lt_of_le j.isLt (Nat.add_le_add_left le_rfl kStar)⟩) =
            runSeqStep step s₀ ω := rfl
        rw [hrun_eq] at hlt
        linarith
      (split_ifs; linarith)
    · split_ifs <;> linarith
  have hmono_ev := hmono_ev_aux s hs_eq ((2 : ℝ) ^ (-lem7C X₀ ε * (2 : ℝ) ^ s)) hrate_bnd
  have hmain := le_trans hmono_ev (hbad_chain t (by omega))
  linarith [hgeom t]

end RepairedLemma7

/-! ## Section 3: Uniform Matrix Composition & Repaired `Theorem 12 / Theorem 4` -/

section TwoSidedTheorem12

/-- Composition `h₂ ∘ h₁ : 𝔽₂^u → 𝔽₂^ℓ` of two `𝔽₂`-linear maps `h₁ : 𝔽₂^u → 𝔽₂^t` and
`h₂ : 𝔽₂^t → 𝔽₂^ℓ` via matrix multiplication over `ZMod 2`. -/
def compF2Map {u t ℓ : ℕ} (h2 : F2LinearMap t ℓ) (h1 : F2LinearMap u t) : F2LinearMap u ℓ :=
  fun k i => ∑ r : Fin t, h2 k r * h1 r i

/-- Evaluation of `compF2Map h2 h1` coincides pointwise with `evalF2 h2 (evalF2 h1 x)`. -/
theorem evalF2_compF2Map {u t ℓ : ℕ} (h2 : F2LinearMap t ℓ) (h1 : F2LinearMap u t) (x : Cube u) :
    evalF2 (compF2Map h2 h1) x = evalF2 h2 (evalF2 h1 x) := by
  funext k
  simp only [evalF2, evalLinearHash, cubeDot, compF2Map]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  refine Finset.sum_congr rfl fun i _ => by ring

-- `compF2Map` is additive in the right factor `h₁`.
private theorem compF2Map_add_right {u t ℓ : ℕ} (h2 : F2LinearMap t ℓ)
    (h1a h1b : F2LinearMap u t) :
    compF2Map h2 (h1a + h1b) = compF2Map h2 h1a + compF2Map h2 h1b := by
  funext k i
  simp only [compF2Map, Pi.add_apply, mul_add, Finset.sum_add_distrib]

-- Characteristic-2 self-cancellation `h + h = 0` on `F2LinearMap u t`.
private theorem f2Map_add_self {u t : ℕ} (M : F2LinearMap u t) : M + M = 0 := by
  funext k i
  exact congrFun (cube_add_self (M k)) i

-- Right-inverse composition `compF2Map h₂ R = I_ℓ` implies `compF2Map h₂ (compF2Map R M) = M`.
private theorem compF2Map_assoc {u a b c : ℕ} (A : F2LinearMap b c) (B : F2LinearMap a b)
    (C : F2LinearMap u a) :
    compF2Map (compF2Map A B) C = compF2Map A (compF2Map B C) := by
  funext k i
  simp only [compF2Map, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => by ring

-- Every surjective `h2 : SurjF2LinearMap t ℓ` admits a right inverse `R : F2LinearMap ℓ t`.
private theorem exists_right_inv_surjF2 {t ℓ : ℕ} (h2 : SurjF2LinearMap t ℓ) :
    ∃ R : F2LinearMap ℓ t, ∀ (u : ℕ) (M : F2LinearMap u ℓ),
      compF2Map h2.1 (compF2Map R M) = M := by
  classical
  let col : Fin ℓ → Cube t := fun j => Classical.choose (h2.2 (stdBasisVec ℓ j))
  have hcol : ∀ j : Fin ℓ, evalF2 h2.1 (col j) = stdBasisVec ℓ j :=
    fun j => Classical.choose_spec (h2.2 (stdBasisVec ℓ j))
  let R : F2LinearMap ℓ t := fun r j => col j r
  refine ⟨R, fun u M => ?_⟩
  have hid : ∀ k j : Fin ℓ, compF2Map h2.1 R k j = if k = j then 1 else 0 := by
    intro k j
    have hk := congrFun (hcol j) k
    simpa [compF2Map, R, evalF2, evalLinearHash, cubeDot, stdBasisVec] using hk
  funext k i
  calc compF2Map h2.1 (compF2Map R M) k i
      = compF2Map (compF2Map h2.1 R) M k i := (compF2Map_assoc h2.1 R M ▸ rfl)
    _ = ∑ j : Fin ℓ, (if k = j then 1 else 0) * M j i := by
        change (∑ j : Fin ℓ, compF2Map h2.1 R k j * M j i) = _
        refine Finset.sum_congr rfl fun j _ => by rw [hid k j]
    _ = M k i := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hjk; simp [Ne.symm hjk]
        · intro hk_mem; exact absurd (Finset.mem_univ k) hk_mem

/-- **Exact Uniform Factorization Identity (`unif_comp_surj_prob`):**
For all integers `ℓ ≤ t` and `u : ℕ` (`ℓ ≥ 1`), sampling `h₁ ∼ F2LinearMap u t` uniformly and
`h₂ ∼ SurjF2LinearMap t ℓ` uniformly induces the exact uniform distribution on
`F2LinearMap u ℓ` via `compF2Map h₂.1 h₁`. -/
theorem unif_comp_surj_prob {u t ℓ : ℕ} (hℓt : ℓ ≤ t) (P : F2LinearMap u ℓ → Prop)
    [DecidablePred P] :
    let _instS : Nonempty (SurjF2LinearMap t ℓ) := surjF2LinearMap_nonempty hℓt
    probEvent (unifProbDist (F2LinearMap u ℓ)) P =
      expect (unifProbDist (F2LinearMap u t)) (fun h1 =>
        probEvent (unifProbDist (SurjF2LinearMap t ℓ)) (fun h2 => P (compF2Map h2.1 h1))) := by
  classical
  let _instS : Nonempty (SurjF2LinearMap t ℓ) := surjF2LinearMap_nonempty hℓt
  dsimp only
  have hfixed : ∀ h2 : SurjF2LinearMap t ℓ,
      probEvent (unifProbDist (F2LinearMap u t)) (fun h1 => P (compF2Map h2.1 h1)) =
        probEvent (unifProbDist (F2LinearMap u ℓ)) P := by
    intro h2
    obtain ⟨R, hR⟩ := exists_right_inv_surjF2 h2
    let fibCard (M : F2LinearMap u ℓ) : ℕ :=
      (Finset.univ.filter fun h1 : F2LinearMap u t => compF2Map h2.1 h1 = M).card
    have hfib_eq : ∀ M : F2LinearMap u ℓ, fibCard M = fibCard 0 := by
      intro M
      let M₀ : F2LinearMap u t := compF2Map R M
      refine Finset.card_bij (fun h1 _ => h1 + M₀) ?_ ?_ ?_
      · intro h1 hh1
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh1 ⊢
        rw [compF2Map_add_right, hh1, hR u M]
        funext k i
        exact (congrFun (cube_add_self (M k)) i)
      · intro a _ b _ heq
        calc a = (a + M₀) + M₀ := by
              rw [add_assoc, f2Map_add_self, add_zero]
          _ = (b + M₀) + M₀ := by rw [heq]
          _ = b := by rw [add_assoc, f2Map_add_self, add_zero]
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        refine ⟨z + M₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [compF2Map_add_right, hz, zero_add, hR u M]
        · rw [add_assoc, f2Map_add_self, add_zero]
    have hcard_tot : (Fintype.card (F2LinearMap u t) : ℝ) =
        (Fintype.card (F2LinearMap u ℓ) : ℝ) * (fibCard 0 : ℝ) := by
      have hnat := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (F2LinearMap u t)))
        (t := (Finset.univ : Finset (F2LinearMap u ℓ))) (f := compF2Map h2.1)
        (fun _ _ => Finset.mem_univ _)
      have heq : ∑ M : F2LinearMap u ℓ, fibCard M =
          (Fintype.card (F2LinearMap u ℓ)) * fibCard 0 := by
        calc ∑ M : F2LinearMap u ℓ, fibCard M
            = ∑ _M : F2LinearMap u ℓ, fibCard 0 :=
                Finset.sum_congr rfl fun M _ => hfib_eq M
          _ = (Fintype.card (F2LinearMap u ℓ)) * fibCard 0 := by
                rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      rw [Finset.card_univ] at hnat
      dsimp only [fibCard] at heq
      rw [← hnat] at heq
      exact_mod_cast heq
    have hfib_pos : (0 : ℝ) < (fibCard 0 : ℝ) := by
      have h0 : (0 : F2LinearMap u t) ∈
          (Finset.univ.filter fun h1 : F2LinearMap u t => compF2Map h2.1 h1 = 0) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        funext k i; simp [compF2Map]
      exact_mod_cast Finset.card_pos.mpr ⟨0, h0⟩
    have hsum :
        (Finset.univ.filter fun h1 : F2LinearMap u t => P (compF2Map h2.1 h1)).card =
          (Finset.univ.filter P).card * fibCard 0 := by
      have hfib_filt := Finset.card_eq_sum_card_fiberwise
        (s := Finset.univ.filter fun h1 : F2LinearMap u t => P (compF2Map h2.1 h1))
        (t := Finset.univ.filter P) (f := compF2Map h2.1) (fun h1 hh1 =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hh1).2⟩)
      rw [hfib_filt]
      have hcongr : ∀ M ∈ Finset.univ.filter P,
          ((Finset.univ.filter fun h1 : F2LinearMap u t => P (compF2Map h2.1 h1)).filter
            fun h1 => compF2Map h2.1 h1 = M).card = fibCard 0 := by
        intro M hM
        rw [← hfib_eq M]
        congr 1; ext h1
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM ⊢
        constructor
        · rintro ⟨_, rfl⟩; rfl
        · intro heq; rw [heq]; exact ⟨hM, rfl⟩
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul]
    unfold probEvent unifProbDist
    dsimp only
    rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul, hsum, hcard_tot]
    have hcardL_ne : (Fintype.card (F2LinearMap u ℓ) : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_pos (α := F2LinearMap u ℓ)).ne'
    push_cast
    field_simp [hcardL_ne, hfib_pos.ne']
  calc probEvent (unifProbDist (F2LinearMap u ℓ)) P
      = expect (unifProbDist (SurjF2LinearMap t ℓ)) (fun h2 =>
          probEvent (unifProbDist (F2LinearMap u t)) (fun h1 => P (compF2Map h2.1 h1))) := by
          have h1 : ∀ h2 : SurjF2LinearMap t ℓ,
              probEvent (unifProbDist (F2LinearMap u t)) (fun h1 => P (compF2Map h2.1 h1)) =
                probEvent (unifProbDist (F2LinearMap u ℓ)) P := hfixed
          simp_rw [h1]
          exact (IK10MomentMethodChernoffCore.expect_const _ _).symm
    _ = expect (unifProbDist (F2LinearMap u t)) (fun h1 =>
          probEvent (unifProbDist (SurjF2LinearMap t ℓ)) (fun h2 => P (compF2Map h2.1 h1))) := by
          unfold IK10MomentMethodChernoffCore.expect probEvent unifProbDist
          dsimp only
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun h1 _ => Finset.sum_congr rfl fun h2 _ => ?_
          split_ifs <;> ring

/-- Number of ordered distinct colliding pairs `(x, z) ∈ S × S` (`x ≠ z`) under `h₁`. -/
def offDiagCollCount {u t : ℕ} (S : Finset (Cube u)) (h1 : F2LinearMap u t) : ℕ :=
  (S.offDiag.filter fun p => evalF2 h1 p.1 = evalF2 h1 p.2).card

/-- **Pairwise Collision Markov Bound (`h1_collision_prob_le`):**
For any nonempty `S ⊆ 𝔽₂^u` (`m := S.card`) and uniform `h₁ : 𝔽₂^u → 𝔽₂^t`,
`Pr[offDiagCollCount S h₁ ≥ m] ≤ m / 2^t`. -/
theorem h1_collision_prob_le {u t : ℕ} (S : Finset (Cube u)) (hm : 1 ≤ S.card) :
    probEvent (unifProbDist (F2LinearMap u t)) (fun h1 => S.card ≤ offDiagCollCount S h1) ≤
      (S.card : ℝ) / ((2 ^ t : ℕ) : ℝ) := by
  classical
  let D := unifProbDist (F2LinearMap u t)
  have hmark := markov_ineq D (fun h1 => (offDiagCollCount S h1 : ℝ))
    (fun h1 => Nat.cast_nonneg _) (by exact_mod_cast hm : (0 : ℝ) < (S.card : ℝ))
  have hexp : expect D (fun h1 => (offDiagCollCount S h1 : ℝ)) ≤
      (S.card : ℝ) ^ 2 / ((2 ^ t : ℕ) : ℝ) := by
    have hind : ∀ h1 : F2LinearMap u t, (offDiagCollCount S h1 : ℝ) =
        ∑ p ∈ S.offDiag, if evalF2 h1 p.1 = evalF2 h1 p.2 then (1 : ℝ) else 0 := by
      intro h1
      unfold offDiagCollCount
      rw [← Finset.sum_filter]
      simp
    simp_rw [hind, expect_sum]
    have hpair : ∀ p ∈ S.offDiag,
        expect D (fun h1 => if evalF2 h1 p.1 = evalF2 h1 p.2 then (1 : ℝ) else 0) =
          1 / ((2 ^ t : ℕ) : ℝ) := by
      intro p hp
      have hne : p.1 + p.2 ≠ 0 := by
        intro h0
        apply (Finset.mem_offDiag.mp hp).2.2
        calc p.1 = p.1 + 0 := (add_zero _).symm
          _ = p.1 + (p.1 + p.2) := by rw [h0]
          _ = p.2 := cube_add_cancel_left p.1 p.2
      have hfib := linearHash_fiber_card (m := u) (k := t) hne (0 : Cube t)
      have hcard_eq : (Finset.univ.filter fun h1 : F2LinearMap u t =>
          evalF2 h1 p.1 = evalF2 h1 p.2).card =
          (Finset.univ.filter fun A : LinearHash u t => evalLinearHash A (p.1 + p.2) = 0).card := by
        congr 1; ext h1
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact evalF2_eq_iff_add_ker h1 p.1 p.2
      unfold IK10MomentMethodChernoffCore.expect D unifProbDist
      dsimp only
      simp_rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
        hcard_eq]
      have hfibR : ((Finset.univ.filter fun A : LinearHash u t =>
            evalLinearHash A (p.1 + p.2) = 0).card : ℝ) * ((2 ^ t : ℕ) : ℝ) =
          (Fintype.card (LinearHash u t) : ℝ) := by exact_mod_cast hfib
      have hcard_ne : (Fintype.card (LinearHash u t) : ℝ) ≠ 0 := by
        exact_mod_cast (Fintype.card_pos (α := LinearHash u t)).ne'
      have h2t_ne : ((2 ^ t : ℕ) : ℝ) ≠ 0 := by positivity
      calc (Fintype.card (F2LinearMap u t) : ℝ)⁻¹ *
            ((Finset.univ.filter fun A : LinearHash u t =>
              evalLinearHash A (p.1 + p.2) = 0).card : ℝ)
          = (Fintype.card (LinearHash u t) : ℝ)⁻¹ *
              ((Fintype.card (LinearHash u t) : ℝ) / ((2 ^ t : ℕ) : ℝ)) := by
              rw [(eq_div_iff h2t_ne).mpr hfibR]
        _ = 1 / ((2 ^ t : ℕ) : ℝ) := by field_simp [hcard_ne]
    calc ∑ p ∈ S.offDiag,
          expect D (fun h1 => if evalF2 h1 p.1 = evalF2 h1 p.2 then (1 : ℝ) else 0)
        = ∑ _p ∈ S.offDiag, (1 / ((2 ^ t : ℕ) : ℝ)) := Finset.sum_congr rfl hpair
      _ = (S.offDiag.card : ℝ) * (1 / ((2 ^ t : ℕ) : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((S.card * S.card - S.card : ℕ) : ℝ) / ((2 ^ t : ℕ) : ℝ) := by
            rw [Finset.offDiag_card, mul_one_div]
      _ ≤ (S.card : ℝ) ^ 2 / ((2 ^ t : ℕ) : ℝ) := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            have hle : S.card * S.card - S.card ≤ S.card * S.card := Nat.sub_le _ _
            exact_mod_cast hle.trans_eq (by ring : S.card * S.card = S.card ^ 2)
  have hcast_ev :
      probEvent D (fun h1 => S.card ≤ offDiagCollCount S h1) =
        probEvent D (fun h1 => (S.card : ℝ) ≤ (offDiagCollCount S h1 : ℝ)) := by
    unfold probEvent
    refine Finset.sum_congr rfl fun h1 _ => ?_
    have hiff : S.card ≤ offDiagCollCount S h1 ↔ (S.card : ℝ) ≤ (offDiagCollCount S h1 : ℝ) := by
      exact_mod_cast Iff.rfl
    by_cases hc : S.card ≤ offDiagCollCount S h1
    · simp [hc, hiff.mp hc]
    · simp [hc, show ¬ (S.card : ℝ) ≤ (offDiagCollCount S h1 : ℝ) from fun h => hc (hiff.mpr h)]
  rw [hcast_ev]
  refine le_trans hmark ?_
  calc expect D (fun h1 => (offDiagCollCount S h1 : ℝ)) / (S.card : ℝ)
      ≤ ((S.card : ℝ) ^ 2 / ((2 ^ t : ℕ) : ℝ)) / (S.card : ℝ) :=
          div_le_div_of_nonneg_right hexp (by positivity)
    _ = (S.card : ℝ) / ((2 ^ t : ℕ) : ℝ) := by
          have hmR : (S.card : ℝ) ≠ 0 := by exact_mod_cast (by omega : S.card ≠ 0)
          field_simp [hmR]

/-- **Sub-Linear Collision Implies Half Image Survival (`image_card_ge_half_of_coll_lt`):**
If `offDiagCollCount S h₁ < S.card`, then `|(evalF2 h₁).image S| ≥ S.card / 2`. -/
theorem image_card_ge_half_of_coll_lt {u t : ℕ} (S : Finset (Cube u)) (h1 : F2LinearMap u t)
    (hlt : offDiagCollCount S h1 < S.card) :
    (S.card : ℝ) / 2 ≤ ((S.image (evalF2 h1)).card : ℝ) := by
  let T := S.image (evalF2 h1)
  let c : Cube t → ℕ := fun y => (S.filter fun x => evalF2 h1 x = y).card
  have hc_ge1 : ∀ y ∈ T, 1 ≤ c y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
  have hsum_c : ∑ y ∈ T, c y = S.card := by
    have hf := Finset.card_eq_sum_card_fiberwise (s := S) (t := T) (f := evalF2 h1)
      (fun x hx => Finset.mem_image_of_mem (evalF2 h1) hx)
    exact hf.symm
  have hsum_off : ∑ y ∈ T, c y * (c y - 1) = offDiagCollCount S h1 := by
    unfold offDiagCollCount
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := S.offDiag.filter fun p => evalF2 h1 p.1 = evalF2 h1 p.2)
      (t := T) (f := fun p => evalF2 h1 p.1) (fun p hp =>
        Finset.mem_image_of_mem _ (Finset.mem_offDiag.mp (Finset.mem_filter.mp hp).1).1)
    rw [hfib]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hbi : ((S.offDiag.filter fun p => evalF2 h1 p.1 = evalF2 h1 p.2).filter
        fun p => evalF2 h1 p.1 = y).card =
        (S.filter fun x => evalF2 h1 x = y).offDiag.card := by
      congr 1; ext p
      simp only [Finset.mem_filter, Finset.mem_offDiag]
      constructor
      · rintro ⟨⟨⟨hp1, hp2, hne⟩, heq⟩, hy⟩
        exact ⟨⟨hp1, hy⟩, ⟨hp2, heq.symm.trans hy⟩, hne⟩
      · rintro ⟨⟨hp1, hy1⟩, ⟨hp2, hy2⟩, hne⟩
        exact ⟨⟨⟨hp1, hp2, hne⟩, hy1.trans hy2.symm⟩, hy1⟩
    rw [hbi, Finset.offDiag_card]
    dsimp only [c]
    have hm1 : c y * c y - c y = c y * (c y - 1) := by
      cases hc : c y with
      | zero => simp
      | succ n => rw [Nat.mul_succ]; simp
    exact hm1.symm
  have hineq : 2 * (S.card - T.card) ≤ offDiagCollCount S h1 := by
    have hsub_sum : ∑ y ∈ T, 2 * (c y - 1) ≤ ∑ y ∈ T, c y * (c y - 1) := by
      refine Finset.sum_le_sum fun y hy => ?_
      have h1y := hc_ge1 y hy
      cases hc : c y with
      | zero => omega
      | succ n =>
          cases n with
          | zero => simp
          | succ n' =>
              exact Nat.mul_le_mul_right _ (by omega)
    have h2_eq : 2 * (S.card - T.card) = ∑ y ∈ T, 2 * (c y - 1) := by
      rw [← Finset.mul_sum]
      congr 1
      have hsum_sub : ∑ y ∈ T, c y = (∑ y ∈ T, (c y - 1)) + T.card := by
        calc ∑ y ∈ T, c y = ∑ y ∈ T, ((c y - 1) + 1) :=
              Finset.sum_congr rfl fun y hy => (Nat.sub_add_cancel (hc_ge1 y hy)).symm
          _ = (∑ y ∈ T, (c y - 1)) + ∑ _y ∈ T, 1 := Finset.sum_add_distrib
          _ = (∑ y ∈ T, (c y - 1)) + T.card := by simp
      omega
    omega
  have hlt2 : 2 * (S.card - T.card) < S.card := lt_of_le_of_lt hineq hlt
  have hT_le : T.card ≤ S.card := Finset.card_image_le
  have h2T : S.card ≤ 2 * T.card := by omega
  have h2TR : (S.card : ℝ) ≤ 2 * (T.card : ℝ) := by exact_mod_cast h2T
  linarith

/-- Concrete `Theorem 12` lower-tail constant `C₁(ε) := ε ^ 74 / 2 ^ 275 = Ω(ε ^ 74)`. -/
noncomputable def thm12C1 (ε : ℝ) : ℝ := ε ^ 74 / (2 : ℝ) ^ 275

/-- Concrete `Theorem 12` upper-tail constant `C₂(ε) := 7 * √(2 / ε) + 2 = O(ε ^ (-1/2))`,
repairing the factor-of-`√2` slip `7 ε^(-1/2) + 2` in `TR25-064` line `1074`. -/
noncomputable def thm12C2 (ε : ℝ) : ℝ := 7 * Real.sqrt (2 / ε) + 2

/-- **`[JKZ25-E4]` Theorem 12 `C₂` Factor-of-`√2` Verification (`thm12_c2_factor_sqrt2_check`):**
At published `r_pub := 7 / √ε + 2`, `Theorem 10` yields `49 / (r_pub - 2)^2 = ε > ε / 2`,
whereas `thm12C2 ε = 7 * √(2 / ε) + 2` achieves `49 / (thm12C2 ε - 2)^2 = ε / 2` exactly. -/
theorem thm12_c2_factor_sqrt2_check {ε : ℝ} (hε : 0 < ε) :
    49 / ((7 / Real.sqrt ε + 2) - 2) ^ 2 = ε ∧
    ε / 2 < 49 / ((7 / Real.sqrt ε + 2) - 2) ^ 2 ∧
    49 / (thm12C2 ε - 2) ^ 2 = ε / 2 := by
  have hsq : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  have hpub : 49 / ((7 / Real.sqrt ε + 2) - 2) ^ 2 = ε := by
    rw [show (7 / Real.sqrt ε + 2 : ℝ) - 2 = 7 / Real.sqrt ε by ring, div_pow,
      Real.sq_sqrt hε.le]
    field_simp
    norm_num
  have hrep : 49 / (thm12C2 ε - 2) ^ 2 = ε / 2 := by
    unfold thm12C2
    rw [show (7 * Real.sqrt (2 / ε) + 2 : ℝ) - 2 = 7 * Real.sqrt (2 / ε) by ring, mul_pow,
      Real.sq_sqrt (by positivity)]
    field_simp [hε.ne']
    norm_num
  exact ⟨hpub, by linarith [hpub], hrep⟩

-- Isolated real-arithmetic bound for `Theorem 12`, keeping large exponents out of the main `whnf` context.
private theorem thm12_kstar_and_C_bounds {k : ℕ} {Φ₀ ε mR nR ℓR : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hΦ0_nn : 0 ≤ Φ₀) (h1_minus_Φ0 : ε / 32 ≤ 1 - Φ₀) (hΦ0_lt1 : Φ₀ < 1)
    (hℓR : 1 ≤ ℓR) (hn_pos : 0 < nR)
    (hm_lb : (thm12C1 ε)⁻¹ * nR * ℓR ≤ mR)
    (h2t_lb : 4 * mR / ε ≤ nR * ((2 ^ k : ℕ) : ℝ)) :
    lem7KStar Φ₀ (ε / 4) + 1 ≤ k ∧
      thm12C1 ε * (mR / nR) + ℓR ≤ lem7C Φ₀ (ε / 4) * (2 : ℝ) ^ k := by
  have hC1_pos : 0 < thm12C1 ε := by unfold thm12C1; positivity
  let M : ℝ := 4 / ((1 - Φ₀) * (ε / 4) ^ 2)
  have hM_le : M ≤ (2 : ℝ) ^ 11 / ε ^ 3 := by
    dsimp only [M]
    have hden_ge : ε ^ 3 / 512 ≤ (1 - Φ₀) * (ε / 4) ^ 2 := by
      have hsq : (ε / 4) ^ 2 = ε ^ 2 / 16 := by ring
      rw [hsq]; nlinarith
    have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4)
      (by positivity : 0 < ε ^ 3 / 512) hden_ge
    linarith [show 4 / (ε ^ 3 / 512) = (2 : ℝ) ^ 11 / ε ^ 3 by ring]
  have hM_ge1 : 1 ≤ M := by
    have hden_pos : 0 < (1 - Φ₀) * (ε / 4) ^ 2 := by positivity
    have hden_le1 : (1 - Φ₀) * (ε / 4) ^ 2 ≤ 1 := by
      have h1 : 1 - Φ₀ ≤ 1 := by linarith
      have h2 : (ε / 4) ^ 2 ≤ 1 := by nlinarith
      nlinarith
    exact (one_le_div hden_pos).mpr (by linarith)
  have hlogM := eight_log54_le_twentyfive_logb2 hM_ge1
  have hkstar_lt : (lem7KStar Φ₀ (ε / 4) : ℝ) < 25 * Real.logb 2 M + 1 := by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ 8 * Real.log M / Real.log (5 / 4) by
      exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hM_ge1))
        (Real.log_pos (by norm_num)).le)
    exact lt_of_lt_of_le hc (by linarith)
  have h2k_star : ((2 ^ lem7KStar Φ₀ (ε / 4) : ℕ) : ℝ) ≤ 2 * M ^ 25 := by
    have hp := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hkstar_lt.le
    rw [Real.rpow_natCast] at hp
    have hrhs : (2 : ℝ) ^ (25 * Real.logb 2 M + 1) = 2 * M ^ 25 := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm (25 : ℝ) (Real.logb 2 M),
        Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
        show (25 : ℝ) = ((25 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    have hcast : ((2 ^ lem7KStar Φ₀ (ε / 4) : ℕ) : ℝ) =
        (2 : ℝ) ^ lem7KStar Φ₀ (ε / 4) := by push_cast; rfl
    rw [hcast]
    exact hp.trans_eq hrhs
  have h2k_star_bnd : ((2 ^ lem7KStar Φ₀ (ε / 4) : ℕ) : ℝ) ≤ (2 : ℝ) ^ 276 / ε ^ 75 := by
    have hp276 : 2 * ((2 : ℝ) ^ 11 / ε ^ 3) ^ 25 = (2 : ℝ) ^ 276 / ε ^ 75 := by
      rw [div_pow, ← pow_mul, ← pow_mul, mul_div_assoc', ← pow_succ']
    calc ((2 ^ lem7KStar Φ₀ (ε / 4) : ℕ) : ℝ) ≤ 2 * M ^ 25 := h2k_star
      _ ≤ 2 * ((2 : ℝ) ^ 11 / ε ^ 3) ^ 25 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hM_le 25) (by norm_num)
      _ = (2 : ℝ) ^ 276 / ε ^ 75 := hp276
  have hm_ge : (2 : ℝ) ^ 275 / ε ^ 74 * nR ≤ mR := by
    have h1 : (thm12C1 ε)⁻¹ = (2 : ℝ) ^ 275 / ε ^ 74 := by unfold thm12C1; rw [inv_div]
    have h2 : (thm12C1 ε)⁻¹ * nR ≤ (thm12C1 ε)⁻¹ * nR * ℓR :=
      le_mul_of_one_le_right (by positivity) hℓR
    rw [← h1]
    exact le_trans h2 hm_lb
  have h4m : (2 : ℝ) ^ 277 / ε ^ 75 * nR ≤ 4 * mR / ε := by
    have h277 : (2 : ℝ) ^ 277 = 4 * (2 : ℝ) ^ 275 := by
      rw [show (277 : ℕ) = 2 + 275 by decide, pow_add]; norm_num
    have hdiv_hm := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hm_ge (by norm_num : (0 : ℝ) ≤ 4)) hε0.le
    have heq : 4 * ((2 : ℝ) ^ 275 / ε ^ 74 * nR) / ε = (2 : ℝ) ^ 277 / ε ^ 75 * nR := by
      have hf : ∀ p q : ℝ, q ≠ 0 → 4 * (p / q * nR) / ε = (4 * p) / (q * ε) * nR :=
        fun p q hq => by field_simp [hq, hε0.ne']
      calc 4 * ((2 : ℝ) ^ 275 / ε ^ 74 * nR) / ε
          = (4 * (2 : ℝ) ^ 275) / (ε ^ 74 * ε) * nR := hf _ _ (by positivity)
        _ = (2 : ℝ) ^ 277 / ε ^ 75 * nR := by rw [← h277, ← pow_succ]
    exact heq.symm.trans_le hdiv_hm
  have h2k_lb : (2 : ℝ) ^ 277 / ε ^ 75 ≤ ((2 ^ k : ℕ) : ℝ) :=
    le_of_mul_le_mul_right ((h4m.trans h2t_lb).trans_eq (mul_comm nR _)) hn_pos
  have hk_gt_kstar : lem7KStar Φ₀ (ε / 4) + 1 ≤ k := by
    have h276_lt : (2 : ℝ) ^ 276 / ε ^ 75 < (2 : ℝ) ^ 277 / ε ^ 75 :=
      div_lt_div_of_pos_right (pow_lt_pow_right₀ (by norm_num) (by decide)) (by positivity)
    have hstrict : 2 ^ lem7KStar Φ₀ (ε / 4) < 2 ^ k :=
      Nat.cast_lt.mp (lt_of_le_of_lt h2k_star_bnd (lt_of_lt_of_le h276_lt h2k_lb))
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hstrict
  have hlog_ge3 : 3 ≤ Real.logb 2 (1 / (ε / 4)) := by
    have h8_le : (2 : ℝ) ^ (3 : ℕ) ≤ 1 / (ε / 4) := by
      have : (2 : ℝ) ^ (3 : ℕ) * (ε / 4) ≤ 1 := by norm_num; linarith
      exact (le_div_iff₀ (by positivity : (0 : ℝ) < ε / 4)).mpr this
    have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h8_le
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hl
    linarith
  have hC_eps_lb : 3 * ε ^ 75 / (2 : ℝ) ^ 276 ≤ lem7C Φ₀ (ε / 4) := by
    unfold lem7C
    have h1 : (ε / 32) ^ 25 ≤ (1 - Φ₀) ^ 25 := pow_le_pow_left₀ (by positivity) h1_minus_Φ0 25
    have h32 : (32 : ℝ) ^ 25 = (2 : ℝ) ^ 125 := by
      rw [show (32 : ℝ) = (2 : ℝ) ^ 5 by norm_num, ← pow_mul]
    have h8p : (8 : ℝ) ^ 50 = (2 : ℝ) ^ 150 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul]
    have h2_276 : (2 : ℝ) * (2 : ℝ) ^ 125 * (2 : ℝ) ^ 150 = (2 : ℝ) ^ 276 := by
      calc (2 : ℝ) * (2 : ℝ) ^ 125 * (2 : ℝ) ^ 150
          = (2 : ℝ) ^ (1 + 125) * (2 : ℝ) ^ 150 := by rw [pow_add, pow_one]
        _ = (2 : ℝ) ^ 276 := by rw [← pow_add]
    have halg_gen : ∀ a b : ℝ,
        (1 / 2 : ℝ) * (ε ^ 25 / a) * (ε ^ 50 / b) * 3 = 3 * (ε ^ 25 * ε ^ 50) / (2 * a * b) :=
      fun a b => by ring
    have halg : (1 / 2 : ℝ) * (ε / 32) ^ 25 * ((ε / 4) / 2) ^ 50 * 3 =
        3 * ε ^ 75 / (2 : ℝ) ^ 276 := by
      rw [show (ε / 4) / 2 = ε / 8 by ring, div_pow, div_pow, h32, h8p, halg_gen, ← pow_add, h2_276]
    calc 3 * ε ^ 75 / (2 : ℝ) ^ 276
        = (1 / 2 : ℝ) * (ε / 32) ^ 25 * ((ε / 4) / 2) ^ 50 * 3 := halg.symm
      _ ≤ (1 / 2 : ℝ) * (1 - Φ₀) ^ 25 * ((ε / 4) / 2) ^ 50 * Real.logb 2 (1 / (ε / 4)) := by gcongr
  have h2k_ge_mn : 4 * (mR / nR) / ε ≤ (2 : ℝ) ^ k := by
    have h2 : 4 * (mR / nR) / ε * nR ≤ ((2 ^ k : ℕ) : ℝ) * nR := by
      calc 4 * (mR / nR) / ε * nR = 4 * mR / ε := by field_simp [hn_pos.ne']
        _ ≤ nR * ((2 ^ k : ℕ) : ℝ) := h2t_lb
        _ = ((2 ^ k : ℕ) : ℝ) * nR := by ring
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using le_of_mul_le_mul_right h2 hn_pos
  have hℓ_le_term : ℓR ≤ thm12C1 ε * (mR / nR) := by
    have h1 : thm12C1 ε * ((thm12C1 ε)⁻¹ * nR * ℓR) ≤ thm12C1 ε * mR :=
      mul_le_mul_of_nonneg_left hm_lb hC1_pos.le
    have h2 : nR * ℓR ≤ thm12C1 ε * mR := by
      calc nR * ℓR = thm12C1 ε * ((thm12C1 ε)⁻¹ * nR * ℓR) := by field_simp [hC1_pos.ne']
        _ ≤ thm12C1 ε * mR := h1
    have h3 : ℓR * nR ≤ thm12C1 ε * (mR / nR) * nR := by
      calc ℓR * nR = nR * ℓR := by ring
        _ ≤ thm12C1 ε * mR := h2
        _ = thm12C1 ε * (mR / nR) * nR := by field_simp [hn_pos.ne']
    exact le_of_mul_le_mul_right h3 hn_pos
  have hmR_pos : 0 < mR :=
    lt_of_lt_of_le (mul_pos (mul_pos (inv_pos.mpr hC1_pos) hn_pos) (by linarith : 0 < ℓR)) hm_lb
  have h2_274_pos : (0 : ℝ) < (2 : ℝ) ^ 274 := pow_pos (by norm_num) 274
  have h2_276_pos : (0 : ℝ) < (2 : ℝ) ^ 276 := pow_pos (by norm_num) 276
  have h2C1_le : 2 * thm12C1 ε * (mR / nR) ≤ (3 * ε ^ 75 / (2 : ℝ) ^ 276) * (4 * (mR / nR) / ε) := by
    have h275 : (2 : ℝ) ^ 275 = 2 * (2 : ℝ) ^ 274 := by
      rw [show (275 : ℕ) = 1 + 274 by decide, pow_add, pow_one]
    have h276 : (2 : ℝ) ^ 276 = 4 * (2 : ℝ) ^ 274 := by
      rw [show (276 : ℕ) = 2 + 274 by decide, pow_add]; norm_num
    have halg1 : 2 * thm12C1 ε * (mR / nR) = ε ^ 74 / (2 : ℝ) ^ 274 * (mR / nR) := by
      unfold thm12C1; rw [h275]
      have hf : ∀ p q : ℝ, p ≠ 0 → 2 * (q / (2 * p)) * (mR / nR) = q / p * (mR / nR) :=
        fun p q hp => by field_simp [hp]
      exact hf _ _ h2_274_pos.ne'
    have halg2 : (3 * ε ^ 75 / (2 : ℝ) ^ 276) * (4 * (mR / nR) / ε) =
        3 * (ε ^ 74 / (2 : ℝ) ^ 274 * (mR / nR)) := by
      rw [h276, show (75 : ℕ) = 1 + 74 by decide, pow_add, pow_one]
      have hf : ∀ p q : ℝ, p ≠ 0 → ε ≠ 0 →
          (3 * (ε * q) / (4 * p)) * (4 * (mR / nR) / ε) = 3 * (q / p * (mR / nR)) :=
        fun p q hp he => by field_simp [hp, he]
      exact hf _ _ h2_274_pos.ne' hε0.ne'
    rw [halg1, halg2]
    have hnn : 0 ≤ ε ^ 74 / (2 : ℝ) ^ 274 * (mR / nR) :=
      mul_nonneg (div_nonneg (pow_nonneg hε0.le 74) h2_274_pos.le)
        (div_nonneg hmR_pos.le hn_pos.le)
    have hle3 : ε ^ 74 / (2 : ℝ) ^ 274 * (mR / nR) ≤ 3 * (ε ^ 74 / (2 : ℝ) ^ 274 * (mR / nR)) :=
      le_mul_of_one_le_left hnn (by norm_num)
    exact hle3
  have hprod_le : (3 * ε ^ 75 / (2 : ℝ) ^ 276) * (4 * (mR / nR) / ε) ≤ lem7C Φ₀ (ε / 4) * (2 : ℝ) ^ k :=
    mul_le_mul hC_eps_lb h2k_ge_mn
      (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (div_nonneg hmR_pos.le hn_pos.le))
        hε0.le)
      (by
        unfold lem7C
        have h3 := hlog_ge3
        have h1 : 0 ≤ 1 - Φ₀ := by linarith
        positivity)
  refine ⟨hk_gt_kstar, ?_⟩
  calc thm12C1 ε * (mR / nR) + ℓR
      ≤ thm12C1 ε * (mR / nR) + thm12C1 ε * (mR / nR) := add_le_add le_rfl hℓ_le_term
    _ = 2 * thm12C1 ε * (mR / nR) := by ring
    _ ≤ (3 * ε ^ 75 / (2 : ℝ) ^ 276) * (4 * (mR / nR) / ε) := h2C1_le
    _ ≤ lem7C Φ₀ (ε / 4) * (2 : ℝ) ^ k := hprod_le

/-- **Repaired Theorem 12 / Theorem 4 (`jkz25_theorem12_two_sided_blanketing`, `[JKZ25-E4, E5]`):**
Let `0 < ε < 1/2`, `1 ≤ ℓ ≤ u`, `n := 2 ^ ℓ`, and `S ⊆ 𝔽₂^u` satisfy `|S| ≥ (thm12C1 ε)⁻¹ n ℓ`.
Then `thm12C1 ε < 1 < thm12C2 ε`, and a uniformly random linear map `h : 𝔽₂^u → 𝔽₂^ℓ` satisfies
`∀ y ∈ 𝔽₂^ℓ, thm12C1 ε * (m / n) ≤ |h⁻¹(y) ∩ S| ≤ thm12C2 ε * (m / n)` with probability `≥ 1 - ε`. -/
theorem jkz25_theorem12_two_sided_blanketing {u ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓu : ℓ ≤ u)
    (S : Finset (Cube u)) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hm_lb : (thm12C1 ε)⁻¹ * ((2 ^ ℓ : ℕ) : ℝ) * (ℓ : ℝ) ≤ (S.card : ℝ)) :
    thm12C1 ε < 1 ∧ 1 < thm12C2 ε ∧
    1 - ε ≤ probEvent (unifProbDist (F2LinearMap u ℓ))
      (fun h => ∀ y : Cube ℓ,
        thm12C1 ε * ((S.card : ℝ) / ((2 ^ ℓ : ℕ) : ℝ)) ≤
          ((S.filter fun x => evalF2 h x = y).card : ℝ) ∧
        ((S.filter fun x => evalF2 h x = y).card : ℝ) ≤
          thm12C2 ε * ((S.card : ℝ) / ((2 ^ ℓ : ℕ) : ℝ))) := by
  classical
  let m : ℕ := S.card
  let nR : ℝ := ((2 ^ ℓ : ℕ) : ℝ)
  have hC1_pos : 0 < thm12C1 ε := by unfold thm12C1; positivity
  have hC1_lt1 : thm12C1 ε < 1 := by
    unfold thm12C1
    have hpow : ε ^ 74 < (2 : ℝ) ^ 275 :=
      lt_trans (pow_lt_one₀ hε0.le (by linarith) (by decide))
        (one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (by decide : 275 ≠ 0))
    exact (div_lt_one (by positivity)).mpr hpow
  have hC1_le_half : thm12C1 ε ≤ 1 / 2 := by
    unfold thm12C1
    have h1 : ε ^ 74 ≤ 1 := pow_le_one₀ hε0.le (by linarith)
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ 275 := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ 275 := pow_le_pow_right₀ (by norm_num) (by decide)
    exact div_le_div₀ (by positivity) h1 (by positivity) h2
  have hC1_le_inv : (2 : ℝ) ≤ (thm12C1 ε)⁻¹ := by
    linarith [inv_anti₀ hC1_pos hC1_le_half, show ((1 / 2 : ℝ)⁻¹ : ℝ) = 2 by norm_num]
  have hC2_gt1 : 1 < thm12C2 ε := by
    unfold thm12C2
    have hnn : 0 ≤ 7 * Real.sqrt (2 / ε) := by positivity
    linarith
  have hℓR : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hn_pos : 0 < nR := by positivity
  have hm_posR : (0 : ℝ) < (m : ℝ) := by
    have : 0 < (thm12C1 ε)⁻¹ * nR * (ℓ : ℝ) := by positivity
    exact lt_of_lt_of_le this hm_lb
  have hm1 : 1 ≤ m := by
    by_contra hm0
    have hz : m = 0 := by omega
    rw [show (m : ℝ) = 0 from by exact_mod_cast hz] at hm_posR
    exact lt_irrefl 0 hm_posR
  have hmul : 2 * nR * (ℓ : ℝ) ≤ (m : ℝ) := by
    have : 2 * nR * (ℓ : ℝ) ≤ (thm12C1 ε)⁻¹ * nR * (ℓ : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC1_le_inv hn_pos.le)
        (by positivity)
    linarith
  have hreg_m : (2 ^ ℓ : ℕ) * ℓ < 2 * m := by
    have hlt_R : (((2 ^ ℓ : ℕ) * ℓ : ℕ) : ℝ) < ((2 * m : ℕ) : ℝ) := by
      dsimp only [nR] at hmul
      push_cast at hmul ⊢
      linarith
    exact Nat.cast_lt.mp hlt_R
  have hopt_eq : optLoad m ℓ = (m : ℝ) / nR := by
    unfold optLoad
    have hm0 : m ≠ 0 := by omega
    have hnot : ¬ 2 * m ≤ (2 ^ ℓ : ℕ) * ℓ := not_le.mpr hreg_m
    simp only [hm0, hnot, ↓reduceIte]
    rfl
  have hupper_tail :
      probEvent (unifProbDist (F2LinearMap u ℓ))
        (fun h => thm12C2 ε * ((m : ℝ) / nR) < (maxLoad S h : ℝ)) ≤ ε / 2 := by
    have hC2_ge6 : 6 ≤ thm12C2 ε := by
      unfold thm12C2
      have hgt4 : (4 : ℝ) < 2 / ε := (lt_div_iff₀ hε0).mpr (by linarith)
      have hsqrt_gt2 : 2 < Real.sqrt (2 / ε) :=
        Real.lt_sqrt_of_sq_lt (by norm_num; exact hgt4)
      linarith
    have hthm10 := jkz25_theorem10_strict_quad_tail hℓ hℓu S hC2_ge6
    rw [hopt_eq] at hthm10
    have heq49 := (thm12_c2_factor_sqrt2_check hε0).2.2
    exact hthm10.trans_eq heq49
  let argM : ℝ := 4 * (m : ℝ) / ε
  have hargM_gt8 : 8 < argM := by
    dsimp only [argM]
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    exact (lt_div_iff₀ hε0).mpr (by linarith)
  let N : ℕ := Nat.ceil argM
  let tVal : ℕ := Nat.clog 2 N
  have hN_ge9 : 9 ≤ N := by
    have h8_lt : (8 : ℝ) < (N : ℝ) := lt_of_lt_of_le hargM_gt8 (Nat.le_ceil argM)
    exact_mod_cast (by linarith : (8 : ℝ) < (N : ℝ))
  have ht_pos : 1 ≤ tVal := Nat.clog_pos (by decide) (by omega)
  have h2t_lb_orig : argM ≤ ((2 ^ tVal : ℕ) : ℝ) := by
    have h1 : argM ≤ (N : ℝ) := Nat.le_ceil argM
    have h2 : N ≤ 2 ^ tVal := Nat.le_pow_clog (by decide) N
    exact h1.trans (by exact_mod_cast h2)
  have h2t_ub_orig : ((2 ^ tVal : ℕ) : ℝ) < 2 * argM := by
    have hlt_nat : 2 ^ (tVal - 1) < N := (Nat.lt_clog_iff_pow_lt (by decide)).mp (by omega)
    have hlt_real : ((2 ^ (tVal - 1) : ℕ) : ℝ) < argM := Nat.lt_ceil.mp hlt_nat
    have h2t_eq : ((2 ^ tVal : ℕ) : ℝ) = 2 * ((2 ^ (tVal - 1) : ℕ) : ℝ) := by
      have ht1 : tVal = (tVal - 1) + 1 := by omega
      conv_lhs => rw [ht1, pow_succ]
      push_cast; ring
    linarith
  have ht_gt_ℓ : ℓ < tVal := by
    have h2ℓ_lt : ((2 ^ ℓ : ℕ) : ℝ) < ((2 ^ tVal : ℕ) : ℝ) := by
      have hbig : nR < 4 * (m : ℝ) / ε := by
        have hm_ge2n : 2 * nR ≤ (m : ℝ) := by nlinarith [hmul, hℓR]
        have : nR * ε < 4 * (m : ℝ) := by nlinarith
        exact (lt_div_iff₀ hε0).mpr this
      linarith
    have h2nat : 2 ^ ℓ < 2 ^ tVal := by exact_mod_cast h2ℓ_lt
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2nat
  let BadLow : F2LinearMap u ℓ → Prop := fun h =>
    ∃ y : Cube ℓ, ((S.filter fun x => evalF2 h x = y).card : ℝ) < thm12C1 ε * ((m : ℝ) / nR)
  have hlow_tail_aux : ∀ (t : ℕ) (_hℓt : ℓ ≤ t)
      (_h2t_lb : 4 * (m : ℝ) / ε ≤ ((2 ^ t : ℕ) : ℝ))
      (_h2t_ub : ((2 ^ t : ℕ) : ℝ) < 8 * (m : ℝ) / ε),
      probEvent (unifProbDist (F2LinearMap u ℓ)) BadLow ≤ ε / 2 := by
    intro t hℓt h2t_lb h2t_ub
    let _instS : Nonempty (SurjF2LinearMap t ℓ) := surjF2LinearMap_nonempty hℓt
    rw [unif_comp_surj_prob hℓt BadLow]
    let Ecoll : F2LinearMap u t → Prop := fun h1 => m ≤ offDiagCollCount S h1
    have hcoll_p : probEvent (unifProbDist (F2LinearMap u t)) Ecoll ≤ ε / 4 := by
      have hcol := h1_collision_prob_le (u := u) (t := t) S hm1
      have hdiv : (m : ℝ) / ((2 ^ t : ℕ) : ℝ) ≤ ε / 4 := by
        have h1 : (m : ℝ) ≤ (ε / 4) * ((2 ^ t : ℕ) : ℝ) := by
          have : 4 * (m : ℝ) ≤ ((2 ^ t : ℕ) : ℝ) * ε := (div_le_iff₀ hε0).mp h2t_lb
          linarith
        exact (div_le_iff₀ (by positivity : (0 : ℝ) < ((2 ^ t : ℕ) : ℝ))).mpr h1
      exact hcol.trans hdiv
    have hgood_h1 : ∀ h1 : F2LinearMap u t, ¬ Ecoll h1 →
        probEvent (unifProbDist (SurjF2LinearMap t ℓ))
          (fun h2 => BadLow (compF2Map h2.1 h1)) ≤ ε / 4 := by
      intro h1 hnot
      have hlt_coll : offDiagCollCount S h1 < m := not_le.mp hnot
      let T : Finset (Cube t) := S.image (evalF2 h1)
      have hT_card : (m : ℝ) / 2 ≤ (T.card : ℝ) := image_card_ge_half_of_coll_lt S h1 hlt_coll
      have hT_ne : T.Nonempty := Finset.image_nonempty.mpr (Finset.card_pos.mp hm1)
      have hphi0_le : potential T (1 / 2 : ℝ) (subspaceInit t).vecs ≤ 1 - ε / 32 := by
        change potential T (1 / 2 : ℝ) (Fin.elim0 : Fin 0 → Cube t) ≤ 1 - ε / 32
        rw [potential_zero_eq]
        have hdens : ε / 16 ≤ (T.card : ℝ) / ((2 ^ t : ℕ) : ℝ) := by
          have h2t_pos : (0 : ℝ) < ((2 ^ t : ℕ) : ℝ) := by positivity
          rw [le_div_iff₀ h2t_pos]
          have h1 : ε * ((2 ^ t : ℕ) : ℝ) ≤ 8 * (m : ℝ) := by
            have hmul2 := mul_lt_mul_of_pos_left h2t_ub hε0
            have hsimp : ε * (8 * (m : ℝ) / ε) = 8 * (m : ℝ) := by field_simp [hε0.ne']
            linarith [hsimp ▸ hmul2]
          linarith
        have halg : 1 - (T.card : ℝ) / (2 ^ t : ℝ) + (T.card : ℝ) * (1 / 2 : ℝ) / (2 ^ t : ℝ) =
            1 - (1 / 2 : ℝ) * ((T.card : ℝ) / ((2 ^ t : ℕ) : ℝ)) := by
          push_cast; ring
        rw [halg]
        linarith
      have hphi0_nn : 0 ≤ potential T (1 / 2 : ℝ) (subspaceInit t).vecs :=
        potential_nonneg T (by norm_num) _
      have hphi0_lt1 : potential T (1 / 2 : ℝ) (subspaceInit t).vecs < 1 := by linarith
      have hcomp_ev :
          probEvent (unifProbDist (SurjF2LinearMap t ℓ))
              (fun h2 => BadLow (compF2Map h2.1 h1)) ≤
            probEvent (unifProbDist (SurjF2LinearMap t ℓ)) (fun h2 =>
              ∃ x : Cube t, ((T.filter fun z => x + z ∈ kerFinset h2.1).card : ℝ) <
                thm12C1 ε * ((m : ℝ) / nR)) := by
        refine probEvent_mono _ fun h2 ⟨y, hy⟩ => ?_
        obtain ⟨x, hx⟩ := h2.2 y
        refine ⟨x, ?_⟩
        have hsub : (T.filter fun z => x + z ∈ kerFinset h2.1) ⊆
            (S.filter fun w => evalF2 (compF2Map h2.1 h1) w = y).image (evalF2 h1) := by
          intro z hz
          simp only [Finset.mem_filter, kerFinset, Finset.mem_univ, true_and] at hz
          obtain ⟨hzT, hxz⟩ := hz
          obtain ⟨w, hwS, rfl⟩ := Finset.mem_image.mp hzT
          refine Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hwS, ?_⟩, rfl⟩
          rw [evalF2_compF2Map, ← hx]
          exact (evalF2_eq_iff_add_ker h2.1 (evalF2 h1 w) x).mpr (by rw [add_comm _ x]; exact hxz)
        have hcard_le : (T.filter fun z => x + z ∈ kerFinset h2.1).card ≤
            (S.filter fun w => evalF2 (compF2Map h2.1 h1) w = y).card :=
          le_trans (Finset.card_le_card hsub) Finset.card_image_le
        have hcard_leR : ((T.filter fun z => x + z ∈ kerFinset h2.1).card : ℝ) ≤
            ((S.filter fun w => evalF2 (compF2Map h2.1 h1) w = y).card : ℝ) := by
          exact_mod_cast hcard_le
        linarith
      let k : ℕ := t - ℓ
      have hsurj_to_traj :
          probEvent (unifProbDist (SurjF2LinearMap t ℓ)) (fun h2 =>
              ∃ x : Cube t, ((T.filter fun z => x + z ∈ kerFinset h2.1).card : ℝ) <
                thm12C1 ε * ((m : ℝ) / nR)) ≤
            trajProb (subspaceStep t) (subspaceWeight t) k (subspaceInit t) (fun ω =>
              (2 : ℝ) ^ (-thm12C1 ε * ((m : ℝ) / nR) - (ℓ : ℝ)) ≤
                potential T (1 / 2 : ℝ) (runSeqStep (subspaceStep t) (subspaceInit t) ω).vecs) := by
        have hP_eq := subspaceTraj_prob_eq_surjF2_prob (u := t) (ℓ := ℓ) hℓt
          (fun V => ∃ x : Cube t, ((T.filter fun z => x + z ∈ V).card : ℝ) <
            thm12C1 ε * ((m : ℝ) / nR))
        have hrew : probEvent (unifProbDist (SurjF2LinearMap t ℓ)) (fun h2 =>
              ∃ x : Cube t, ((T.filter fun z => x + z ∈ kerFinset h2.1).card : ℝ) <
                thm12C1 ε * ((m : ℝ) / nR)) =
            trajProb (subspaceStep t) (subspaceWeight t) k (subspaceInit t) (fun ω =>
              ∃ x : Cube t, ((cosetLoad T (runSeqStep (subspaceStep t) (subspaceInit t) ω).vecs
                  x : ℝ)) < thm12C1 ε * ((m : ℝ) / nR)) := by
          unfold trajProb
          exact hP_eq.symm
        rw [hrew]
        unfold trajProb
        rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_le_sum fun ω _ => ?_
        by_cases htw : 0 < trajWeight (subspaceStep t) (subspaceWeight t) (subspaceInit t) ω
        · have hli := (subspace_runSeqStep_pos_weight k (Nat.sub_le t ℓ) ω).1.mp htw
          obtain ⟨hdim, _, _⟩ := (subspace_runSeqStep_pos_weight k (Nat.sub_le t ℓ) ω).2 hli
          split_ifs with hex hpot
          · exact le_rfl
          · exfalso
            apply hpot
            obtain ⟨x, hx⟩ := hex
            let B : ℕ := Nat.floor (thm12C1 ε * ((m : ℝ) / nR))
            have hBR_le : (B : ℝ) ≤ thm12C1 ε * ((m : ℝ) / nR) := Nat.floor_le (by positivity)
            have hcos_le : cosetLoad T (runSeqStep (subspaceStep t) (subspaceInit t) ω).vecs x ≤
                B := by
              by_cases hc0 : cosetLoad T (runSeqStep (subspaceStep t) (subspaceInit t) ω).vecs x = 0
              · rw [hc0]; exact Nat.zero_le _
              · exact Nat.le_floor hx.le
            have hlem2 := lemma2_light_bin_potential_lb (b := (1 / 2 : ℝ))
              (runSeqStep (subspaceStep t) (subspaceInit t) ω).dim_le T
              (runSeqStep (subspaceStep t) (subspaceInit t) ω).indep (by norm_num) (by norm_num)
              ⟨x, hcos_le⟩
            have htk : t - (runSeqStep (subspaceStep t) (subspaceInit t) ω).dim = ℓ := by
              rw [hdim]; omega
            rw [htk] at hlem2
            have hlem2' : (1 / 2 : ℝ) ^ B / ((2 ^ ℓ : ℕ) : ℝ) ≤
                potential T (1 / 2 : ℝ) (runSeqStep (subspaceStep t) (subspaceInit t) ω).vecs := by
              simpa only [Nat.cast_pow, Nat.cast_ofNat] using hlem2
            have hpow_ge : (2 : ℝ) ^ (-thm12C1 ε * ((m : ℝ) / nR) - (ℓ : ℝ)) ≤
                (1 / 2 : ℝ) ^ B / ((2 ^ ℓ : ℕ) : ℝ) := by
              have hinv_b : (1 / 2 : ℝ) ^ B / ((2 ^ ℓ : ℕ) : ℝ) =
                  (2 : ℝ) ^ (-(B : ℝ) - (ℓ : ℝ)) := by
                rw [Real.rpow_sub (by norm_num), Real.rpow_neg (by norm_num),
                  Real.rpow_natCast, Real.rpow_natCast, one_div_pow, one_div, div_eq_mul_inv]
                push_cast; ring
              rw [hinv_b]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            exact le_trans hpow_ge hlem2'
          · exact htw.le
          · exact le_rfl
        · have hwz : trajWeight (subspaceStep t) (subspaceWeight t) (subspaceInit t) ω = 0 :=
            le_antisymm (not_lt.mp htw)
              (trajWeight_nonneg (subspaceStep t) (subspaceWeight t) (subspaceWeight_nonneg t)
                (subspaceInit t) ω)
          simp [hwz]
      let Φ₀ : ℝ := potential T (1 / 2 : ℝ) (subspaceInit t).vecs
      have h1_minus_Φ0 : ε / 32 ≤ 1 - Φ₀ := by dsimp only [Φ₀]; linarith
      have h2t_k : ((2 ^ t : ℕ) : ℝ) = nR * ((2 ^ k : ℕ) : ℝ) := by
        dsimp only [nR]; push_cast; rw [← pow_add, Nat.add_sub_cancel' hℓt]
      obtain ⟨hk_gt_kstar, hC_comp⟩ := thm12_kstar_and_C_bounds hε0 hε1 hphi0_nn h1_minus_Φ0
        hphi0_lt1 hℓR hn_pos hm_lb (h2t_lb.trans_eq h2t_k)
      have hlem7_app := jkz25_lemma7_subhalf_potential_tail (subspaceStep t) (subspaceWeight t)
        (fun st => potential T (1 / 2 : ℝ) st.vecs) (subspaceInit t)
        (show 0 < ε / 4 by linarith) (show ε / 4 < 1 by linarith) ⟨hphi0_nn, hphi0_lt1⟩
        (subspaceWeight_nonneg t) (subspaceWeight_sum_one t) hk_gt_kstar (fun j hj pref htw => by
          have hjt : j < t := by omega
          have hlaw := subspace_potential_step_laws T (by norm_num : (0 : ℝ) ≤ 1 / 2) j hjt pref htw
          refine ⟨fun c hc => ?_, hlaw.2⟩
          have h2 := hlaw.1 c hc
          exact ⟨potential_nonneg T (by norm_num) _, h2.2 (by norm_num), by linarith [h2.1]⟩)
      have hmono_thr :
          trajProb (subspaceStep t) (subspaceWeight t) k (subspaceInit t) (fun ω =>
              (2 : ℝ) ^ (-thm12C1 ε * ((m : ℝ) / nR) - (ℓ : ℝ)) ≤
                potential T (1 / 2 : ℝ) (runSeqStep (subspaceStep t) (subspaceInit t) ω).vecs) ≤
            trajProb (subspaceStep t) (subspaceWeight t) k (subspaceInit t) (fun ω =>
              (2 : ℝ) ^ (-lem7C Φ₀ (ε / 4) * (2 : ℝ) ^ k) ≤
                potential T (1 / 2 : ℝ) (runSeqStep (subspaceStep t) (subspaceInit t) ω).vecs) := by
        unfold trajProb
        rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_le_sum fun ω _ => ?_
        have hw_nn := trajWeight_nonneg (subspaceStep t) (subspaceWeight t)
          (subspaceWeight_nonneg t) (subspaceInit t) ω
        have hpow_le : (2 : ℝ) ^ (-lem7C Φ₀ (ε / 4) * (2 : ℝ) ^ k) ≤
            (2 : ℝ) ^ (-thm12C1 ε * ((m : ℝ) / nR) - (ℓ : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (le_trans hpow_le h1) h2
        · exact hw_nn
        · exact le_rfl
      exact le_trans hcomp_ev (le_trans hsurj_to_traj (le_trans hmono_thr hlem7_app))
    have hsum_split :
        IK10MomentMethodChernoffCore.expect (unifProbDist (F2LinearMap u t)) (fun h1 =>
            probEvent (unifProbDist (SurjF2LinearMap t ℓ)) (fun h2 => BadLow (compF2Map h2.1 h1))) =
          (∑ h1 ∈ Finset.univ.filter Ecoll,
              (Fintype.card (F2LinearMap u t) : ℝ)⁻¹ *
                probEvent (unifProbDist (SurjF2LinearMap t ℓ))
                  (fun h2 => BadLow (compF2Map h2.1 h1))) +
          ∑ h1 ∈ Finset.univ.filter (fun h1 => ¬ Ecoll h1),
              (Fintype.card (F2LinearMap u t) : ℝ)⁻¹ *
                probEvent (unifProbDist (SurjF2LinearMap t ℓ))
                  (fun h2 => BadLow (compF2Map h2.1 h1)) := by
      unfold IK10MomentMethodChernoffCore.expect
      dsimp only [unifProbDist]
      exact (Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := Ecoll) _).symm
    have hcard_pos : (Fintype.card (F2LinearMap u t) : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_pos (α := F2LinearMap u t)).ne'
    have hpart1 :
        ∑ h1 ∈ Finset.univ.filter Ecoll,
            (Fintype.card (F2LinearMap u t) : ℝ)⁻¹ *
              probEvent (unifProbDist (SurjF2LinearMap t ℓ))
                (fun h2 => BadLow (compF2Map h2.1 h1)) ≤ ε / 4 := by
      calc ∑ h1 ∈ Finset.univ.filter Ecoll,
            (Fintype.card (F2LinearMap u t) : ℝ)⁻¹ *
              probEvent (unifProbDist (SurjF2LinearMap t ℓ))
                (fun h2 => BadLow (compF2Map h2.1 h1))
          ≤ ∑ h1 ∈ Finset.univ.filter Ecoll, (Fintype.card (F2LinearMap u t) : ℝ)⁻¹ * 1 := by
              refine Finset.sum_le_sum fun h1 _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact (probEvent_mono _ fun _ _ => trivial).trans_eq
                (by unfold probEvent; simp [(unifProbDist (SurjF2LinearMap t ℓ)).sum_one])
        _ = probEvent (unifProbDist (F2LinearMap u t)) Ecoll := by
              unfold probEvent; dsimp only [unifProbDist]
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun h1 _ => ?_
              split_ifs <;> ring
        _ ≤ ε / 4 := hcoll_p
    have hpart2 :
        ∑ h1 ∈ Finset.univ.filter (fun h1 => ¬ Ecoll h1),
            (Fintype.card (F2LinearMap u t) : ℝ)⁻¹ *
              probEvent (unifProbDist (SurjF2LinearMap t ℓ))
                (fun h2 => BadLow (compF2Map h2.1 h1)) ≤ ε / 4 := by
      calc ∑ h1 ∈ Finset.univ.filter (fun h1 => ¬ Ecoll h1),
            (Fintype.card (F2LinearMap u t) : ℝ)⁻¹ *
              probEvent (unifProbDist (SurjF2LinearMap t ℓ))
                (fun h2 => BadLow (compF2Map h2.1 h1))
          ≤ ∑ h1 ∈ Finset.univ.filter (fun h1 => ¬ Ecoll h1),
              (Fintype.card (F2LinearMap u t) : ℝ)⁻¹ * (ε / 4) := by
              refine Finset.sum_le_sum fun h1 hh1 => mul_le_mul_of_nonneg_left
                (hgood_h1 h1 (Finset.mem_filter.mp hh1).2) (by positivity)
        _ ≤ ∑ _h1 : F2LinearMap u t, (Fintype.card (F2LinearMap u t) : ℝ)⁻¹ * (ε / 4) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
                by positivity
        _ = ε / 4 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
                mul_inv_cancel₀ hcard_pos, one_mul]
    rw [hsum_split]
    exact (add_le_add hpart1 hpart2).trans_eq (by ring)
  have hlow_tail : probEvent (unifProbDist (F2LinearMap u ℓ)) BadLow ≤ ε / 2 :=
    hlow_tail_aux tVal ht_gt_ℓ.le h2t_lb_orig (h2t_ub_orig.trans_eq (by dsimp only [argM]; ring))
  have hbad_total :
      probEvent (unifProbDist (F2LinearMap u ℓ)) (fun h =>
          ¬ ∀ y : Cube ℓ,
            thm12C1 ε * ((m : ℝ) / nR) ≤ ((S.filter fun x => evalF2 h x = y).card : ℝ) ∧
            ((S.filter fun x => evalF2 h x = y).card : ℝ) ≤ thm12C2 ε * ((m : ℝ) / nR)) ≤ ε := by
    have hsub : probEvent (unifProbDist (F2LinearMap u ℓ)) (fun h =>
          ¬ ∀ y : Cube ℓ,
            thm12C1 ε * ((m : ℝ) / nR) ≤ ((S.filter fun x => evalF2 h x = y).card : ℝ) ∧
            ((S.filter fun x => evalF2 h x = y).card : ℝ) ≤ thm12C2 ε * ((m : ℝ) / nR)) ≤
        probEvent (unifProbDist (F2LinearMap u ℓ)) (fun h =>
          BadLow h ∨ thm12C2 ε * ((m : ℝ) / nR) < (maxLoad S h : ℝ)) := by
      refine probEvent_mono _ fun h hnot => ?_
      push Not at hnot
      obtain ⟨y, hy⟩ := hnot
      by_cases hlow : ((S.filter fun x => evalF2 h x = y).card : ℝ) < thm12C1 ε * ((m : ℝ) / nR)
      · exact Or.inl ⟨y, hlow⟩
      · right
        have hy_gt := hy (not_lt.mp hlow)
        have hle_max : ((S.filter fun x => evalF2 h x = y).card : ℝ) ≤ (maxLoad S h : ℝ) := by
          exact_mod_cast fiber_card_le_maxLoad S h y
        linarith
    have hor := probEvent_or_le (unifProbDist (F2LinearMap u ℓ)) BadLow
      (fun h => thm12C2 ε * ((m : ℝ) / nR) < (maxLoad S h : ℝ))
    linarith
  have hnot_eq := probEvent_not (unifProbDist (F2LinearMap u ℓ)) (fun h =>
    ∀ y : Cube ℓ,
      thm12C1 ε * ((m : ℝ) / nR) ≤ ((S.filter fun x => evalF2 h x = y).card : ℝ) ∧
      ((S.filter fun x => evalF2 h x = y).card : ℝ) ≤ thm12C2 ε * ((m : ℝ) / nR))
  exact ⟨hC1_lt1, hC2_gt1, by linarith⟩

end TwoSidedTheorem12

/-! ## Section 4: Bridges to Balanced Allocations, `ProbLogSpaceMachine`, & `BinaryMachine` -/

section RepositoryBridges

/-- **Bridge 1 (`jkz25_vs_abku99_balanced_allocations_bridge`):**
Places `ABKU '99` (`d = 1` vs `d ≥ 2` greedy allocations over `Fin n` bins) alongside `JKZ '25`
random `𝔽₂`-linear hashing (`E[M] ≤ 16 log₂ n / log₂ log₂ n`, unconditional `49 / (r - 2)^2`
tail, and `C₁ m/n .. C₂ m/n` two-sided blanketing for `m ≥ C₁⁻¹ n log₂ n`). -/
theorem jkz25_vs_abku99_balanced_allocations_bridge :
    -- (1) ABKU '99 d = 1 vs d >= 2 exponential chasm (n >= 10^7, d >= 2):
    (∀ {n d : ℕ} (hd : 2 ≤ d), 10000000 ≤ n →
      let k1 := Nat.floor (Real.log (n : ℝ) / (2 * Real.log (Real.log (n : ℝ))))
      let t2 := BalancedAllocationsLayeredInductionCore.abkuKStop d n
      (((8 + t2 : ℕ) : ℝ) ≤ Real.log (Real.log (n : ℝ)) / Real.log (d : ℝ) + 10 ∧
        BalancedAllocationsLayeredInductionCore.unifProb (fun ω : Fin n → Fin d → Fin n =>
          9 + t2 ≤ BalancedAllocationsLayeredInductionCore.maxLoad
            (BalancedAllocationsLayeredInductionCore.runGreedyD (by omega : 0 < d) ω)) ≤
          ((t2 : ℝ) + 1) / ((n : ℝ) ^ 2) + (6 * Real.log (n : ℝ)) ^ 6 / ((n : ℝ) ^ 3) +
            4 / (n : ℝ)) ∧
      (Real.log (n : ℝ) / (2 * Real.log (Real.log (n : ℝ))) - 1 < (k1 : ℝ) ∧
        1 - 8 / (Real.sqrt (n : ℝ) + 8) ≤
          BalancedAllocationsLayeredInductionCore.unifProb (fun ω : Fin n → Fin n =>
            k1 ≤ BalancedAllocationsLayeredInductionCore.maxLoad
              (BalancedAllocationsLayeredInductionCore.d1Load ω)))) ∧
    -- (2) JKZ '25 optimal O(log n / log log n) linear-hash expectation and quadratic tail:
    (∀ {u ℓ : ℕ}, 2 ≤ ℓ → ℓ ≤ u → ∀ (S : Finset (Cube u)), S.card = 2 ^ ℓ →
      expect (unifProbDist (F2LinearMap u ℓ)) (fun h => (maxLoad S h : ℝ)) ≤
        16 * Real.logb 2 ((2 ^ ℓ : ℕ) : ℝ) / Real.logb 2 (Real.logb 2 ((2 ^ ℓ : ℕ) : ℝ))) ∧
    (∀ {u ℓ : ℕ}, 1 ≤ ℓ → ℓ ≤ u → ∀ (S : Finset (Cube u)), 1 ≤ S.card → ∀ {r : ℝ}, 6 ≤ r →
      probEvent (unifProbDist (F2LinearMap u ℓ))
        (fun h => r * optLoad S.card ℓ ≤ (maxLoad S h : ℝ)) ≤ 49 / (r - 2) ^ 2) ∧
    -- (3) JKZ '25 two-sided blanketing for m = Ω_ε(n log n):
    (∀ {u ℓ : ℕ}, 1 ≤ ℓ → ℓ ≤ u → ∀ (S : Finset (Cube u)) {ε : ℝ},
      0 < ε → ε < 1 / 2 →
      (thm12C1 ε)⁻¹ * ((2 ^ ℓ : ℕ) : ℝ) * (ℓ : ℝ) ≤ (S.card : ℝ) →
      1 - ε ≤ probEvent (unifProbDist (F2LinearMap u ℓ))
        (fun h => ∀ y : Cube ℓ,
          thm12C1 ε * ((S.card : ℝ) / ((2 ^ ℓ : ℕ) : ℝ)) ≤
            ((S.filter fun x => evalF2 h x = y).card : ℝ) ∧
          ((S.filter fun x => evalF2 h x = y).card : ℝ) ≤
            thm12C2 ε * ((S.card : ℝ) / ((2 ^ ℓ : ℕ) : ℝ)))) :=
  ⟨fun {_ _} hd hn =>
    let ab := BalancedAllocationsLayeredInductionCore.abku99_d1_vs_d2_exponential_chasm hd hn
    ⟨ab.2.2.1, ab.2.2.2⟩,
   fun {_ _} hℓ hℓu S hS => jkz25_theorem1_main_log_div_loglog hℓ hℓu S hS,
   fun {_ _} hℓ hℓu S hm {_} hr => jkz25_theorem10_unconditional_quad_tail hℓ hℓu S hm hr,
   fun {_ _} hℓ hℓu S {_} hε0 hε1 hm => (jkz25_theorem12_two_sided_blanketing hℓ hℓu S hε0 hε1 hm).2.2⟩

/-- Explicit streaming `ProbLogSpaceMachine` configuration space for hashing `u` fair-coin input
bits into bin `y : Cube ℓ` via `h : SurjF2LinearMap u ℓ`: `(u + 1) * 2^ℓ + 2` states (`O(u * n)`),
log-space in `n = 2^ℓ`. -/
abbrev HashBinState (u ℓ : ℕ) : Type := (Fin (u + 1) × Cube ℓ) ⊕ Bool

-- Equivalence between `HashBinState u ℓ` and `Fin ((u + 1) * 2^ℓ + 2)`.
private theorem hashBinStateCard (u ℓ : ℕ) :
    Fintype.card (HashBinState u ℓ) = (u + 1) * 2 ^ ℓ + 2 := by
  simp [HashBinState, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]

-- Canonical state bijection kept opaque across `hashBinTesterMachine` and proof steps.
private noncomputable def hashBinEquiv (u ℓ : ℕ) :
    HashBinState u ℓ ≃ Fin (Fintype.card (HashBinState u ℓ)) :=
  Fintype.equivFin (HashBinState u ℓ)

/-- Constructive `BCP83MarkovLogSpaceCore.ProbLogSpaceMachine` evaluating `evalF2 h.1 x == y`
over `u` uniform coin bits using `O(u * 2^ℓ)` states. -/
noncomputable def hashBinTesterMachine {u ℓ : ℕ} (h : SurjF2LinearMap u ℓ) (y : Cube ℓ) :
    BCP83MarkovLogSpaceCore.ProbLogSpaceMachine (Fintype.card (HashBinState u ℓ)) :=
  let e := hashBinEquiv u ℓ
  let stepState (coin : Bool) (st : HashBinState u ℓ) : HashBinState u ℓ :=
    match st with
    | Sum.inr b => Sum.inr b
    | Sum.inl (i, acc) =>
        if hi : i.1 < u then
          let acc' := if coin then acc + evalF2 h.1 (stdBasisVec u ⟨i.1, hi⟩) else acc
          Sum.inl (⟨i.1 + 1, by omega⟩, acc')
        else Sum.inr (decide (acc = y))
  { start := e (Sum.inl (⟨0, Nat.zero_lt_succ u⟩, 0))
    accept := e (Sum.inr true)
    reject := e (Sum.inr false)
    accept_ne_reject := fun heq => by
      have := e.injective heq
      cases this
    next0 := fun q => e (stepState false (e.symm q))
    next1 := fun q => e (stepState true (e.symm q))
    accept_absorbing0 := by simp [stepState]
    accept_absorbing1 := by simp [stepState]
    reject_absorbing0 := by simp [stepState]
    reject_absorbing1 := by simp [stepState] }

-- Partial sum of `ZMod 2` basis evaluations over indices `< i`.
private def prefixEvalF2 {u ℓ : ℕ} (h : F2LinearMap u ℓ) (x : Cube u) (i : ℕ) (_hi : i ≤ u) :
    Cube ℓ :=
  ∑ j ∈ Finset.range i,
    if hj : j < u then (if x ⟨j, hj⟩ = 1 then evalF2 h (stdBasisVec u ⟨j, hj⟩) else 0) else 0

private theorem prefixEvalF2_succ {u ℓ : ℕ} (h : F2LinearMap u ℓ) (x : Cube u)
    {i : ℕ} (hi : i < u) :
    prefixEvalF2 h x (i + 1) (by omega) =
      prefixEvalF2 h x i hi.le +
        (if x ⟨i, hi⟩ = 1 then evalF2 h (stdBasisVec u ⟨i, hi⟩) else 0) := by
  unfold prefixEvalF2
  rw [Finset.sum_range_succ]
  simp only [hi, ↓reduceDIte]

private theorem prefixEvalF2_full {u ℓ : ℕ} (h : F2LinearMap u ℓ) (x : Cube u) :
    prefixEvalF2 h x u le_rfl = evalF2 h x := by
  have hx : x = ∑ j : Fin u, (if x j = 1 then stdBasisVec u j else 0) := by
    funext coord
    rw [cube_eq_sum_stdBasis x coord, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases zmod2_eq_zero_or_one (x j) with hj | hj <;> simp [hj]
  have heval_sum : ∀ (S : Finset (Fin u)) (g : Fin u → Cube u),
      evalF2 h (∑ j ∈ S, g j) = ∑ j ∈ S, evalF2 h (g j) := by
    intro S g
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [Finset.sum_insert ha, evalF2_add, ih, Finset.sum_insert ha]
  unfold prefixEvalF2
  rw [← Fin.sum_univ_eq_sum_range (fun j =>
    if hj : j < u then (if x ⟨j, hj⟩ = 1 then evalF2 h (stdBasisVec u ⟨j, hj⟩) else 0) else 0)]
  conv_rhs => rw [hx, heval_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [j.isLt, ↓reduceDIte]
  rcases zmod2_eq_zero_or_one (x j) with hj | hj <;> simp [hj]

/-- **Bridge 2 (`jkz25_bcp83_probLogSpace_hash_tester`):**
For every `ℓ ≤ u`, surjective `h : SurjF2LinearMap u ℓ`, and target bin `y : Cube ℓ`, the exact
rational acceptance probability of `hashBinTesterMachine h y` after `u + 1` fair-coin transitions
equals `1 / 2^ℓ` in `ℚ`, using only `(u + 1) * 2^ℓ + 2` configurations. -/
theorem jkz25_bcp83_probLogSpace_hash_tester {u ℓ : ℕ} (hℓu : ℓ ≤ u)
    (h : SurjF2LinearMap u ℓ) (y : Cube ℓ) :
    Fintype.card (HashBinState u ℓ) = (u + 1) * 2 ^ ℓ + 2 ∧
    BCP83MarkovLogSpaceCore.acceptProb (hashBinTesterMachine h y) (u + 1) = 1 / (2 : ℚ) ^ ℓ := by
  refine ⟨hashBinStateCard u ℓ, ?_⟩
  let M := hashBinTesterMachine h y
  have hrun_acc : ∀ (k : ℕ) (hk : k ≤ u) (acc : Cube ℓ) (r : Fin (k + 1) → Bool),
      BCP83MarkovLogSpaceCore.runCoins M
        ((hashBinEquiv u ℓ) (Sum.inl (⟨u - k, by omega⟩, acc))) (List.ofFn r) = M.accept ↔
      acc + (∑ j : Fin k,
        if r j.castSucc then evalF2 h.1 (stdBasisVec u ⟨u - k + j.1, by omega⟩) else 0) = y := by
    intro k
    induction k with
    | zero =>
        intro hk acc r
        have hnot : ¬ u - 0 < u := by omega
        have hstep0 : M.next0 ((hashBinEquiv u ℓ) (Sum.inl (⟨u - 0, by omega⟩, acc))) =
            (hashBinEquiv u ℓ) (Sum.inr (decide (acc = y))) := by
          dsimp only [M, hashBinTesterMachine]
          rw [(hashBinEquiv u ℓ).symm_apply_apply]
          simp only [hnot, ↓reduceDIte]
        have hstep1 : M.next1 ((hashBinEquiv u ℓ) (Sum.inl (⟨u - 0, by omega⟩, acc))) =
            (hashBinEquiv u ℓ) (Sum.inr (decide (acc = y))) := by
          dsimp only [M, hashBinTesterMachine]
          rw [(hashBinEquiv u ℓ).symm_apply_apply]
          simp only [hnot, ↓reduceDIte]
        have hof : List.ofFn r = [r 0] := by
          rw [List.ofFn_succ, List.ofFn_zero]
        rw [hof]
        have hres : BCP83MarkovLogSpaceCore.runCoins M
            ((hashBinEquiv u ℓ) (Sum.inl (⟨u - 0, by omega⟩, acc))) [r 0] =
            (hashBinEquiv u ℓ) (Sum.inr (decide (acc = y))) := by
          cases r 0
          · simp only [BCP83MarkovLogSpaceCore.runCoins, hstep0]
          · simp only [BCP83MarkovLogSpaceCore.runCoins, hstep1]
        rw [hres]
        simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
        constructor
        · intro heq
          have hdec : decide (acc = y) = true := Sum.inr.inj ((hashBinEquiv u ℓ).injective heq)
          exact decide_eq_true_iff.mp hdec
        · intro heq
          dsimp only [M, hashBinTesterMachine]
          simp [heq]
    | succ k ih =>
        intro hk acc r
        have hlt : u - (k + 1) < u := by omega
        have hidx : u - (k + 1) + 1 = u - k := by omega
        have hstep0 : M.next0 ((hashBinEquiv u ℓ) (Sum.inl (⟨u - (k + 1), by omega⟩, acc))) =
            (hashBinEquiv u ℓ) (Sum.inl (⟨u - k, by omega⟩, acc)) := by
          dsimp only [M, hashBinTesterMachine]
          rw [(hashBinEquiv u ℓ).symm_apply_apply]
          simp [hlt, hidx]
        have hstep1 : M.next1 ((hashBinEquiv u ℓ) (Sum.inl (⟨u - (k + 1), by omega⟩, acc))) =
            (hashBinEquiv u ℓ) (Sum.inl (⟨u - k, by omega⟩,
              acc + evalF2 h.1 (stdBasisVec u ⟨u - (k + 1), hlt⟩))) := by
          dsimp only [M, hashBinTesterMachine]
          rw [(hashBinEquiv u ℓ).symm_apply_apply]
          simp [hlt, hidx]
        rw [List.ofFn_succ]
        let r' : Fin (k + 1) → Bool := fun j => r j.succ
        have hrun_split :
            BCP83MarkovLogSpaceCore.runCoins M
              ((hashBinEquiv u ℓ) (Sum.inl (⟨u - (k + 1), by omega⟩, acc))) (r 0 :: List.ofFn r') =
              BCP83MarkovLogSpaceCore.runCoins M
                ((hashBinEquiv u ℓ) (Sum.inl (⟨u - k, by omega⟩,
                  if r 0 then acc + evalF2 h.1 (stdBasisVec u ⟨u - (k + 1), hlt⟩) else acc)))
                (List.ofFn r') := by
          cases h0 : r 0
          · simp [BCP83MarkovLogSpaceCore.runCoins, hstep0]
          · simp [BCP83MarkovLogSpaceCore.runCoins, hstep1]
        rw [hrun_split, ih (by omega) _ r']
        have hsum_split :
            (∑ j : Fin (k + 1),
              if r j.castSucc then evalF2 h.1 (stdBasisVec u ⟨u - (k + 1) + j.1, by omega⟩)
              else 0) =
            (if r 0 then evalF2 h.1 (stdBasisVec u ⟨u - (k + 1), hlt⟩) else 0) +
            ∑ j : Fin k,
              if r' j.castSucc then evalF2 h.1 (stdBasisVec u ⟨u - k + j.1, by omega⟩) else 0 := by
          rw [Fin.sum_univ_succ]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          have h1 : (Fin.succ j).castSucc = j.castSucc.succ := rfl
          have h2 : u - (k + 1) + (Fin.succ j).1 = u - k + j.1 := by
            simp only [Fin.val_succ]; omega
          have hst : (⟨u - (k + 1) + (Fin.succ j).1, by omega⟩ : Fin u) = ⟨u - k + j.1, by omega⟩ :=
            Fin.ext h2
          rw [h1, hst]
        rw [hsum_split]
        cases r 0 <;> simp [add_assoc]
  have hrc := BCP83MarkovLogSpaceCore.reachCount_eq_card_coins M (u + 1) M.start M.accept
  let toCube : (Fin (u + 1) → Bool) → Cube u := fun r i => if r i.castSucc then 1 else 0
  have hrun_cube : ∀ r : Fin (u + 1) → Bool,
      BCP83MarkovLogSpaceCore.runCoins M M.start (List.ofFn r) = M.accept ↔
        evalF2 h.1 (toCube r) = y := by
    intro r
    have h0 := hrun_acc u le_rfl 0 r
    have hstart : M.start = (hashBinEquiv u ℓ) (Sum.inl (⟨u - u, by omega⟩, 0)) := by
      dsimp only [M, hashBinTesterMachine]
      exact congrArg (fun idx => (hashBinEquiv u ℓ) (Sum.inl (idx, 0)))
        (Fin.ext (Nat.sub_self u).symm)
    rw [← hstart] at h0
    rw [h0, zero_add]
    have hev_eq : (∑ j : Fin u,
        if r j.castSucc then evalF2 h.1 (stdBasisVec u ⟨u - u + j.1, by omega⟩) else 0) =
        evalF2 h.1 (toCube r) := by
      have hsub_eq := (prefixEvalF2_full h.1 (toCube r)).symm
      rw [hsub_eq]
      unfold prefixEvalF2
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [j.isLt, ↓reduceDIte]
      have hj_eq : (⟨u - u + j.1, by omega⟩ : Fin u) = j := Fin.ext (by simp)
      have hj_eq2 : (⟨j.1, j.isLt⟩ : Fin u) = j := rfl
      rw [hj_eq, hj_eq2]
      cases hb : r j.castSucc <;> simp [toCube, hb]
    rw [hev_eq]
  have hfilt_card :
      (Finset.univ.filter fun r : Fin (u + 1) → Bool =>
        BCP83MarkovLogSpaceCore.runCoins M M.start (List.ofFn r) = M.accept).card =
      2 * (Finset.univ.filter fun x : Cube u => evalF2 h.1 x = y).card := by
    have h1 : (Finset.univ.filter fun r : Fin (u + 1) → Bool =>
        BCP83MarkovLogSpaceCore.runCoins M M.start (List.ofFn r) = M.accept).card =
        ((Finset.univ.filter fun x : Cube u => evalF2 h.1 x = y) ×ˢ
          (Finset.univ : Finset Bool)).card := by
      refine Finset.card_bij
        (fun r _ => (toCube r, r (Fin.last u))) ?_ ?_ ?_
      · intro r hr
        rw [Finset.mem_product]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hrun_cube r).mp
          (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _⟩
      · intro r₁ _ r₂ _ heq
        obtain ⟨hc1, hb1⟩ := Prod.mk.inj heq
        funext j
        refine Fin.lastCases hb1 (fun i => ?_) j
        have hi := congrFun hc1 i
        dsimp only [toCube] at hi
        cases h₁ : r₁ i.castSucc <;> cases h₂ : r₂ i.castSucc <;> simp [h₁, h₂] at hi ⊢
      · rintro ⟨x, b⟩ hx
        rw [Finset.mem_product, Finset.mem_filter] at hx
        let r : Fin (u + 1) → Bool := Fin.snoc (fun i : Fin u => decide (x i = 1)) b
        refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hrun_cube r).mpr ?_⟩, ?_⟩
        · have hx_eq : toCube r = x := by
            funext i
            dsimp only [toCube, r]
            rw [Fin.snoc_castSucc]
            rcases zmod2_eq_zero_or_one (x i) with hx0 | hx0 <;> simp [hx0]
          rw [hx_eq]; exact hx.1.2
        · refine Prod.ext ?_ (by simp only [r, Fin.snoc_last])
          funext i
          dsimp only [toCube, r]
          rw [Fin.snoc_castSucc]
          rcases zmod2_eq_zero_or_one (x i) with hx0 | hx0 <;> simp [hx0]
    rw [h1, Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]
  have hfib_card : (Finset.univ.filter fun x : Cube u => evalF2 h.1 x = y).card = 2 ^ (u - ℓ) := by
    obtain ⟨x₀, hx₀⟩ := h.2 y
    have hbij : (Finset.univ.filter fun x : Cube u => evalF2 h.1 x = y).card =
        (kerFinset h.1).card := by
      refine Finset.card_bij (fun x _ => x + x₀) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, kerFinset] at hx ⊢
        rw [evalF2_add, hx, hx₀, cube_add_self]
      · intro a _ b _ heq
        calc a = (a + x₀) + x₀ := (cube_add_cancel_right a x₀).symm
          _ = (b + x₀) + x₀ := by rw [heq]
          _ = b := cube_add_cancel_right b x₀
      · intro z hz
        simp only [kerFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        refine ⟨z + x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, cube_add_cancel_right z x₀⟩
        rw [evalF2_add, hz, zero_add, hx₀]
    rw [hbij, (isSurjF2_iff_card_ker hℓu h.1).mp h.2]
  unfold BCP83MarkovLogSpaceCore.acceptProb BCP83MarkovLogSpaceCore.acceptProbFrom
    BCP83MarkovLogSpaceCore.acceptCount
  rw [hrc, hfilt_card, hfib_card]
  push_cast
  have hpow_u : (2 : ℚ) ^ (u + 1) = 2 * (2 : ℚ) ^ (u - ℓ) * (2 : ℚ) ^ ℓ := by
    calc (2 : ℚ) ^ (u + 1) = 2 * (2 : ℚ) ^ u := by rw [pow_succ]; ring
      _ = 2 * ((2 : ℚ) ^ (u - ℓ) * (2 : ℚ) ^ ℓ) := by
            rw [← pow_add, Nat.sub_add_cancel hℓu]
      _ = 2 * (2 : ℚ) ^ (u - ℓ) * (2 : ℚ) ^ ℓ := by ring
  rw [hpow_u]
  have h1 : (2 : ℚ) ^ (u - ℓ) ≠ 0 := by positivity
  have h2 : (2 : ℚ) ^ ℓ ≠ 0 := by positivity
  field_simp [h1, h2]

section BinaryMachineBridge

open PNP.HeytingFPBinaryBridge
open PNP.HeytingRefutationLattice

/-- Encode a `ZMod 2` cube vector `x : Cube u` as a `List Bool` word of length `u`. -/
def encCube {u : ℕ} (x : Cube u) : Word :=
  List.ofFn fun j : Fin u => decide (x j = 1)

/-- Self-delimiting binary list encoding using nested `pairWord`. -/
def encWordList : List Word → Word
  | [] => []
  | r :: rs => pairWord r (encWordList rs)

/-- Encode an `𝔽₂`-linear matrix `M : F2LinearMap u ℓ` as a self-delimiting list of `ℓ` encoded
row words. -/
def encF2Matrix {u ℓ : ℕ} (M : F2LinearMap u ℓ) : Word :=
  encWordList (List.ofFn fun k : Fin ℓ => encCube (M k))

/-- Word-level `𝔽₂` dot-product step preserving `xRem` and parity accumulator. -/
private def dotProdStep (_b : Bool) (acc _ : Word) : Word :=
  let rowRem := fstWord acc
  let xRem := fstWord (sndWord acc)
  let par := sndWord (sndWord acc)
  if rowRem.isEmpty then acc
  else
    let rb := rowRem.headD false
    let xb := xRem.headD false
    let flip := rb && xb
    let par' := if flip then (if par.headD false then [false] else [true]) else par
    pairWord rowRem.tail (pairWord xRem.tail par')

/-- Polynomial-time clocked word-level `𝔽₂` inner product `(row, x) ↦ [⟨row, x⟩ mod 2]`. -/
def dotProdWord (row x : Word) : Word :=
  sndWord (sndWord (row.foldl (fun a b => dotProdStep b a (pairWord row x))
    (pairWord row (pairWord x [false]))))

-- Helper converting `core_ite (core_comp core_headBit g)` into a `headD false` conditional.
private theorem headD_ite_of_core {g t e : Word → Word}
    (h : CorePolyTimeFn (fun x =>
      if (List.head? (match g x with | [] => [] | b :: _ => [b]) == some true) = true
      then t x else e x)) :
    CorePolyTimeFn (fun x => if (g x).headD false = true then t x else e x) :=
  h.of_eq fun x => by cases g x with | nil => rfl | cons b _ => cases b <;> rfl

-- Helper converting `core_ite (core_isNil_of g)` into an `isEmpty` conditional.
private theorem isNil_ite_of_core {g t e : Word → Word}
    (h : CorePolyTimeFn (fun x =>
      if (List.head? [(g x).isEmpty] == some true) = true then t x else e x)) :
    CorePolyTimeFn (fun x => if (g x).isEmpty = true then t x else e x) :=
  h.of_eq fun x => by cases g x <;> rfl

-- Helper factoring initial accumulator `c` out of `List.foldl (· != ·)`.
private theorem foldl_bne_eq (l : List Bool) (c : Bool) :
    l.foldl (· != ·) c = (c != l.foldl (· != ·) false) := by
  induction l generalizing c with
  | nil => cases c <;> rfl
  | cons d ds ih =>
      simp only [List.foldl_cons, Bool.false_bne]
      rw [ih (c != d), ih d]
      cases c <;> cases d <;> cases ds.foldl (· != ·) false <;> rfl

-- Irrelevance of the invariant 3rd parameter in `dotProdStep`.
private theorem foldl_dotProdStep_irrel (ys acc u1 u2 : Word) :
    ys.foldl (fun a b => dotProdStep b a u1) acc =
      ys.foldl (fun a b => dotProdStep b a u2) acc := by
  induction ys generalizing acc with
  | nil => rfl
  | cons _ ys' ih => exact ih _

private theorem core_dotProdWord :
    CorePolyTimeFn (fun z => dotProdWord (fstWord z) (sndWord z)) := by
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hrow := core_fst_of hacc
  have hx := core_fst_of (core_snd_of hacc)
  have hpar := core_snd_of (core_snd_of hacc)
  have hflip : CorePolyTimeFn (fun p =>
      [(((fstWord (fstWord (sndWord p))).headD false) &&
        ((fstWord (sndWord (fstWord (sndWord p)))).headD false))]) :=
    (headD_ite_of_core (core_ite (core_comp core_headBit hrow)
      (headD_ite_of_core (core_ite (core_comp core_headBit hx)
        (core_const [true]) (core_const [false])))
      (core_const [false]))).of_eq fun p => by
      cases (fstWord (fstWord (sndWord p))).headD false <;>
        cases (fstWord (sndWord (fstWord (sndWord p)))).headD false <;> rfl
  have hpar' : CorePolyTimeFn (fun p =>
      if (((fstWord (fstWord (sndWord p))).headD false) &&
          ((fstWord (sndWord (fstWord (sndWord p)))).headD false))
      then (if (sndWord (sndWord (fstWord (sndWord p)))).headD false then [false] else [true])
      else sndWord (sndWord (fstWord (sndWord p)))) :=
    core_iteBool hflip
      (headD_ite_of_core (core_ite (core_comp core_headBit hpar)
        (core_const [false]) (core_const [true]))) hpar
  have hstep : CorePolyTimeFn (fun p =>
      dotProdStep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (isNil_ite_of_core (core_ite (core_isNil_of hrow) hacc
      (core_pair (core_tailW_of hrow) (core_pair (core_tailW_of hx) hpar')))).of_eq fun p => rfl
  let P (u acc : Word) : Prop :=
    ∃ rr xr pb, acc = pairWord rr (pairWord xr [pb]) ∧
      rr.length ≤ (fstWord u).length ∧ xr.length ≤ (sndWord u).length
  have hloop := core_loopBits_bounded core_fst
    (core_pair core_fst (core_pair core_snd (core_const [false]))) hstep P 6 1
    (fun u => ⟨fstWord u, sndWord u, false, rfl, le_rfl, le_rfl⟩)
    (fun u _ acc ⟨rr, xr, pb, hacc_eq, hrr, hxr⟩ => by
      subst hacc_eq
      have hf1 := fstWord_length_le u
      have hf2 := sndWord_length_le u
      have hlen : (pairWord rr (pairWord xr [pb])).length ≤ 6 * (u.length + 1) ^ 1 := by
        rw [pairWord_length, pairWord_length, List.length_singleton, Nat.pow_one]
        omega
      refine ⟨hlen, ?_⟩
      cases rr with
      | nil =>
          exact ⟨[], xr, pb, by simp only [dotProdStep, fstWord_pairWord, List.isEmpty_nil,
            ↓reduceIte], by omega, hxr⟩
      | cons b rs =>
          refine ⟨rs, xr.tail, xor pb (b && xr.headD false), ?_,
            by simp only [List.length_cons] at hrr; omega,
            le_trans (by cases xr <;> simp) hxr⟩
          simp only [dotProdStep, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons]
          cases pb <;> cases b <;> cases xr.headD false <;> rfl)
  exact (core_snd_of (core_snd_of hloop)).of_eq fun _ => rfl

-- Exact dot-product correctness of `dotProdWord` on encoded vectors.
private theorem dotProdWord_encCube {u : ℕ} (r x : Cube u) :
    dotProdWord (encCube r) (encCube x) = [decide (cubeDot r x = 1)] := by
  have hfold : ∀ (n : ℕ) (xs rr xr : Word) (pb : Bool),
      xs.length = rr.length → rr.length = n →
      xs.foldl (fun a b => dotProdStep b a (pairWord rr xr))
        (pairWord rr (pairWord xr [pb])) =
        pairWord [] (pairWord (xr.drop n)
          [Bool.xor pb (List.zipWith (· && ·) rr xr |>.foldl (· != ·) false)]) := by
    intro n
    induction n with
    | zero =>
        intro xs rr xr pb hxs hrr
        cases xs with
        | nil =>
            cases rr with
            | nil => simp
            | cons _ _ => simp only [List.length_cons] at hrr; cases hrr
        | cons _ _ => simp only [List.length_cons] at hxs hrr; omega
    | succ n ih =>
        intro xs rr xr pb hxs hrr
        cases xs with
        | nil => simp only [List.length_nil] at hxs hrr; omega
        | cons b0 xs' =>
            cases rr with
            | nil => simp only [List.length_nil] at hrr; cases hrr
            | cons r0 rr' =>
                have htail : xs'.length = rr'.length := by simp only [List.length_cons] at hxs; omega
                have hrr' : rr'.length = n := by simp only [List.length_cons] at hrr; omega
                have hstep1 : dotProdStep b0 (pairWord (r0 :: rr') (pairWord xr [pb]))
                    (pairWord (r0 :: rr') xr) =
                    pairWord rr' (pairWord xr.tail [Bool.xor pb (r0 && xr.headD false)]) := by
                  simp only [dotProdStep, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
                    Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons]
                  cases r0 <;> cases xr.headD false <;> cases pb <;> rfl
                have hih := ih xs' rr' xr.tail (Bool.xor pb (r0 && xr.headD false)) htail hrr'
                have hdrop : xr.tail.drop n = xr.drop (n + 1) := by cases xr <;> simp
                rw [List.foldl_cons, hstep1,
                  foldl_dotProdStep_irrel _ _ _ (pairWord rr' xr.tail), hih, hdrop]
                refine congrArg
                  (fun bit => pairWord [] (pairWord (xr.drop (n + 1)) [bit])) ?_
                have hbx : ∀ a b : Bool, Bool.xor a b = (a != b) := by decide
                cases xr with
                | nil =>
                    simp only [List.headD_nil, Bool.and_false, List.tail_nil, List.zipWith_nil_right,
                      List.foldl_nil]
                    cases pb <;> rfl
                | cons x0 xr' =>
                    simp only [List.headD_cons, List.tail_cons, List.zipWith_cons_cons,
                      List.foldl_cons]
                    simp only [hbx]
                    rw [Bool.false_bne]
                    conv_rhs => rw [foldl_bne_eq]
                    cases pb <;> cases (r0 && x0) <;>
                      cases (List.zipWith (· && ·) rr' xr').foldl (· != ·) false <;> rfl
  have hmain := hfold u (encCube r) (encCube r) (encCube x) false rfl (by simp [encCube])
  unfold dotProdWord
  rw [hmain]
  simp only [sndWord_pairWord, Bool.false_xor]
  congr 1
  have hzip : (List.zipWith (· && ·) (encCube r) (encCube x)).foldl (· != ·) false =
      decide (cubeDot r x = 1) := by
    have haux : ∀ (k : ℕ) (a b : Fin k → ZMod 2),
        (List.zipWith (· && ·) (encCube a) (encCube b)).foldl (· != ·) false =
          decide (cubeDot a b = 1) := by
      intro k
      induction k with
      | zero => intro a b; simp [encCube, cubeDot]
      | succ k ih =>
          intro a b
          simp only [encCube, List.ofFn_succ, List.zipWith_cons_cons, List.foldl_cons]
          rw [foldl_bne_eq, show (false != (decide (a 0 = 1) && decide (b 0 = 1))) =
            (decide (a 0 = 1) && decide (b 0 = 1)) by simp]
          change ((decide (a 0 = 1) && decide (b 0 = 1)) !=
            (List.zipWith (· && ·) (encCube fun i => a i.succ)
              (encCube fun i => b i.succ)).foldl (· != ·) false) = _
          rw [ih (fun i => a i.succ) (fun i => b i.succ)]
          have hsum : cubeDot a b = a 0 * b 0 + cubeDot (fun i => a i.succ) (fun i => b i.succ) :=
            Fin.sum_univ_succ (fun i => a i * b i)
          rw [hsum]
          rcases zmod2_eq_zero_or_one (a 0) with ha | ha <;>
            rcases zmod2_eq_zero_or_one (b 0) with hb | hb <;>
            rcases zmod2_eq_zero_or_one (cubeDot (fun i => a i.succ) (fun i => b i.succ)) with hs | hs <;>
            (rw [ha, hb, hs]; decide)
    exact haux u r x
  rw [hzip]

-- Row-iteration step for uniform `evalF2Uniform` over `(rowsW, x)`.
private def evalF2RowsStep (_b : Bool) (acc u : Word) : Word :=
  let rem := fstWord acc
  let outRev := sndWord acc
  if rem.isEmpty then acc
  else
    let bit := (dotProdWord (fstWord rem) (sndWord u)).headD false
    pairWord (sndWord rem) (bit :: outRev)

-- Reverse-output step for finalizing `evalF2Uniform`.
private def revOutStep (_b : Bool) (acc _ : Word) : Word :=
  let rem := fstWord acc
  if rem.isEmpty then acc else pairWord rem.tail (rem.headD false :: sndWord acc)

-- Helper: non-emptiness of `pairWord`.
private theorem pairWord_isEmpty_false (x y : Word) : (pairWord x y).isEmpty = false := by
  have hpos : 0 < (pairWord x y).length := by rw [pairWord_length]; omega
  cases hp : pairWord x y with
  | nil => rw [hp] at hpos; cases hpos
  | cons _ _ => rfl

-- Helper: `sndWord` strictly shrinks non-empty lists.
private theorem sndWord_length_lt_of_cons (b : Bool) (rs : Word) :
    (sndWord (b :: rs)).length < (b :: rs).length := by
  unfold sndWord unpairWord
  rcases hp : SATCertificate.parseUnary (b :: rs) with _ | ⟨n, rest⟩
  · simp [Option.getD_none]
  · have hz := SATCertificate.parseUnary_sound hp
    dsimp only
    split_ifs with hle
    · simp only [Option.getD_some, List.length_drop]
      have hrl : rest.length + (n + 1) = (b :: rs).length := by
        have hlen := congrArg List.length hz
        rw [List.length_append, SATCertificate.unary_length] at hlen
        omega
      omega
    · simp [Option.getD_none]

-- Helper: folding `revOutStep` across `w` reverses `w`.
private theorem foldl_revOutStep (w : Word) :
    sndWord (w.foldl (fun a b => revOutStep b a w) (pairWord w [])) = w.reverse := by
  have hfold : ∀ (xs rem out : Word), rem.length = xs.length →
      xs.foldl (fun a b => revOutStep b a w) (pairWord rem out) =
        pairWord [] (rem.reverse ++ out) := by
    intro xs; induction xs with
    | nil => intro rem out h; cases rem with | nil => rfl | cons _ _ => simp at h
    | cons b0 xs ih =>
        intro rem out h
        cases rem with
        | nil => simp at h
        | cons b rs =>
            have hstep1 : revOutStep b0 (pairWord (b :: rs) out) w = pairWord rs (b :: out) := by
              simp only [revOutStep, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
                Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons]
            rw [List.foldl_cons, hstep1, ih rs (b :: out) (Nat.succ.inj h)]
            simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
  simpa only [sndWord_pairWord, List.append_nil] using congrArg sndWord (hfold w w [] rfl)

/-- Uniform clocked word evaluator `evalF2Uniform`: given `(pairWord (encF2Matrix M) (encCube x))`,
computes `encCube (evalF2 M x)` in polynomial time on a single physical `BinaryMachine`. -/
def evalF2Uniform (u : Word) : Word :=
  let revOut := sndWord ((fstWord u).foldl (fun a b => evalF2RowsStep b a u)
    (pairWord (fstWord u) []))
  sndWord (revOut.foldl (fun a b => revOutStep b a revOut) (pairWord revOut []))

/-- **Bridge 3 (`jkz25_heyting_bm_linear_hash_polytime`):**
Proves `BMPolyTimeFn evalF2Uniform` (a single universal physical clocked `BinaryMachine`
transducer witness via `HeytingFPBinaryBridge.coreWordExpr_to_bm_polyTimeFn`) and exact agreement
`evalF2Uniform (pairWord (encF2Matrix M) (encCube x)) = encCube (evalF2 M x)` for ALL
dimensions `u, ℓ : ℕ`, ALL `M : F2LinearMap u ℓ`, and ALL inputs `x : Cube u`. -/
theorem jkz25_heyting_bm_linear_hash_polytime :
    BMPolyTimeFn evalF2Uniform ∧
    ∀ {u ℓ : ℕ} (M : F2LinearMap u ℓ) (x : Cube u),
      evalF2Uniform (pairWord (encF2Matrix M) (encCube x)) = encCube (evalF2 M x) := by
  have hrev_core : CorePolyTimeFn (fun w : Word => w.reverse) := by
    have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
    have hrem := core_fst_of hacc; have hout := core_snd_of hacc
    have hstep : CorePolyTimeFn (fun p =>
        revOutStep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
      (core_ite (core_isNil_of hrem) hacc (core_pair (core_tailW_of hrem)
        (core_ite (core_comp core_headBit hrem)
          (core_consBit_of hout true) (core_consBit_of hout false)))).of_eq fun p => by
        dsimp only [revOutStep]
        cases fstWord (fstWord (sndWord p)) with | nil => rfl | cons b _ => cases b <;> rfl
    have hloop := core_loopBits_bounded core_id (core_pair core_id (core_const [])) hstep
      (fun u acc => ∃ rem out, acc = pairWord rem out ∧ rem.length + out.length = u.length) 3 1
      (fun u => ⟨u, [], rfl, Nat.add_zero _⟩) (fun u _ acc ⟨rem, out, hacc, hl⟩ => by
        subst hacc
        refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
        cases rem with
        | nil => exact ⟨[], out, by simp [revOutStep], hl⟩
        | cons b rs =>
            exact ⟨rs, b :: out, by simp [revOutStep],
              by simp only [List.length_cons] at hl ⊢; omega⟩)
    exact (core_snd_of hloop).of_eq fun x => foldl_revOutStep x
  have hbm : BMPolyTimeFn evalF2Uniform := by
    apply coreWordExpr_to_bm_polyTimeFn
    have hacc := core_fst_of core_snd
    have hrem := core_fst_of hacc
    have hout := core_snd_of hacc
    have hu := core_snd_of core_snd
    have hdot : CorePolyTimeFn (fun p =>
        dotProdWord (fstWord (fstWord (fstWord (sndWord p)))) (sndWord (sndWord (sndWord p)))) :=
      (core_comp core_dotProdWord (core_pair (core_fst_of hrem) (core_snd_of hu))).of_eq fun p => by
        simp only [fstWord_pairWord, sndWord_pairWord]
    have hbit := headD_ite_of_core (core_ite (core_comp core_headBit hdot)
      (core_consBit_of hout true) (core_consBit_of hout false))
    have hstep : CorePolyTimeFn (fun p =>
        evalF2RowsStep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
      (isNil_ite_of_core (core_ite (core_isNil_of hrem) hacc
        (core_pair (core_snd_of hrem) hbit))).of_eq fun p => by
        dsimp only [evalF2RowsStep]
        cases (dotProdWord (fstWord (fstWord (fstWord (sndWord p))))
          (sndWord (sndWord (sndWord p)))).headD false <;> rfl
    have hloop := core_loopBits_bounded core_fst (core_pair core_fst (core_const [])) hstep
      (fun u acc => ∃ rem out, acc = pairWord rem out ∧
        rem.length + out.length ≤ (fstWord u).length) 4 1
      (fun u => ⟨fstWord u, [], rfl, Nat.add_zero _ ▸ le_rfl⟩)
      (fun u _ acc ⟨rem, out, hacc, hl⟩ => by
        subst hacc
        have hf1 := fstWord_length_le u
        refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
        cases rem with
        | nil => exact ⟨[], out, by simp [evalF2RowsStep], hl⟩
        | cons b rs =>
            refine ⟨sndWord (b :: rs),
              (dotProdWord (fstWord (b :: rs)) (sndWord u)).headD false :: out, ?_, ?_⟩
            · simp [evalF2RowsStep]
            · have hlt := sndWord_length_lt_of_cons b rs
              simp only [List.length_cons] at hlt hl ⊢
              omega)
    have hrev_app := core_comp hrev_core (core_snd_of hloop)
    refine hrev_app.of_eq fun u => ?_
    unfold evalF2Uniform
    rw [foldl_revOutStep]
  refine ⟨hbm, fun {u ℓ} M x => ?_⟩
  have hfold_rows : ∀ (xs : Word) (rows : List Word) (outRev : Word),
      (encWordList rows).length ≤ xs.length →
      xs.foldl (fun a b => evalF2RowsStep b a (pairWord (encF2Matrix M) (encCube x)))
        (pairWord (encWordList rows) outRev) =
      pairWord []
        ((rows.map fun r => (dotProdWord r (encCube x)).headD false).reverse ++ outRev) := by
    intro xs
    induction xs with
    | nil =>
        intro rows outRev hle
        cases rows with
        | nil => simp [encWordList]
        | cons r rs =>
            simp only [encWordList, pairWord_length, List.length_nil] at hle
            omega
    | cons b xs ih =>
        intro rows outRev hle
        cases rows with
        | nil =>
            simp only [encWordList]
            have hidle : ∀ (ys : Word) (acc : Word), fstWord acc = [] →
                ys.foldl (fun a b => evalF2RowsStep b a (pairWord (encF2Matrix M) (encCube x))) acc =
                  acc := by
              intro ys; induction ys with
              | nil => intro _ _; rfl
              | cons _ ys' ihy =>
                  intro acc ha
                  simp only [List.foldl_cons, evalF2RowsStep, ha, List.isEmpty_nil, ↓reduceIte]
                  exact ihy acc ha
            rw [List.foldl_cons]
            have hstep0 : evalF2RowsStep b (pairWord [] outRev)
                (pairWord (encF2Matrix M) (encCube x)) = pairWord [] outRev := by
              simp [evalF2RowsStep]
            rw [hstep0, hidle xs _ (fstWord_pairWord _ _)]
            simp
        | cons r rs =>
            simp only [encWordList, pairWord_length, List.length_cons] at hle
            have hle_rs : (encWordList rs).length ≤ xs.length := by omega
            have hstep_cons :
                evalF2RowsStep b (pairWord (encWordList (r :: rs)) outRev)
                  (pairWord (encF2Matrix M) (encCube x)) =
                  pairWord (encWordList rs)
                    ((dotProdWord r (encCube x)).headD false :: outRev) := by
              simp [evalF2RowsStep, encWordList, pairWord_isEmpty_false]
            rw [List.foldl_cons, hstep_cons, ih rs _ hle_rs]
            simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
  have hrows := hfold_rows (encF2Matrix M) (List.ofFn fun k : Fin ℓ => encCube (M k)) []
    (by unfold encF2Matrix; exact le_rfl)
  change (encF2Matrix M).foldl (fun a b => evalF2RowsStep b a (pairWord (encF2Matrix M) (encCube x)))
      (pairWord (encF2Matrix M) []) = _ at hrows
  unfold evalF2Uniform
  simp only [fstWord_pairWord]
  rw [hrows, sndWord_pairWord, List.append_nil, foldl_revOutStep, List.reverse_reverse, List.map_ofFn]
  unfold encCube evalF2 evalLinearHash
  congr 1; funext k
  change (dotProdWord (encCube (M k)) (encCube x)).headD false = decide (cubeDot (M k) x = 1)
  rw [dotProdWord_encCube]
  rfl

end BinaryMachineBridge

end RepositoryBridges

end PNP.JKZ25TwoSidedBlanketingTheorem
