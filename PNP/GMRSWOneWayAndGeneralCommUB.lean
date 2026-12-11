/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.GMRSWDistributedEstimationCore
import PNP.COSS24RandDecodeAndVerifierCore
import PNP.BassilySmithShuffleSeparationCore

/-!
# Amortized One-Way Debiasing Protocol (`Algorithm 2`, `Theorem 2.2`) & Hypercube `O(n/ε)` UB

This module formalizes the amortized Efron–Stein debiasing upper bound (`Algorithm 2`,
`Theorem 2.2`, and `Corollary 2.7`) from Section 2.1 of Parikshit Gopalan, Raghu Meka, Prasad
Raghavendra, Mihir Singhal, and Avi Wigderson, *The communication complexity of distributed
estimation* (`https://arxiv.org/abs/2511.21015`, `doi:10.48550/arXiv.2511.21015`):

1. **Vector Bit-Packing & Finite Hoeffding Wrappers (`Section 1`):**
   - Sequential bit-packing `encodeFinBitsVec` / `encodeFinBitsVecBob` and exact binary packing
     `boolVecToNat` / `natToBoolVec` for `(Fin n → Bool)`.
   - Wraps both `COSS24RandDecodeAndVerifierCore.finite_hoeffding_upper` (for threshold-Bernoulli
     indicator queries) and `BassilySmithShuffleSeparationCore.hoeffding_prodSeq_le` (for arbitrary
     `[-1, 1]`-bounded real observables `iid_quant_hoeffding_le`), keeping `k_inner = O(log(1/ε)/ε^2)`
     logarithmically sized relative to outer sample size `k = O(1/ε)`.
2. **Amortized `Algorithm 2` (`thm2_2_debiasing_ub`):**
   - Alice and Bob share quantized inner empirical samples `(a_r), (b_r)` of size `k_inner` and outer
     samples `(x_i), (y_j)` of size `k = ⌈80 / ε⌉ + 1`.
   - Each player sends only `k` amplified one-way messages (`12 * s_alg2 * (c_A + c_B)` bits per
     outer sample pair, union-bounded over `k^2 + 2 k k_inner` queries, reusing `majority_amp_two_pow`)
     together with explicit `⌈log₂(80 / ε)⌉` scalar rounding bits so the bound remains strictly
     well-formed even when `R^{ow}(f) = 0`.
   - Proves failure probability `≤ 1/100 + 1/80 + 1/80 + 1/40 = 3/50 ≤ 1/10 ≤ 1/8`.
3. **Deterministic One-Way & Hypercube `Corollary 2.7` (`cor2_7_bool_hypercube_ub`):**
   - Proves the `0`-amplification deterministic one-way variant (`thm2_2_det_one_way_ub`) and
     `Corollary 2.7`: every `f : (Fin n → Bool) → (Fin n → Bool) → [-1, 1]` admits a
     `BobOutDetProto` distribution of cost `≤ 2 k n + ⌈log₂(80 / ε)⌉` and full `HasRandEEBound`
     of cost `≤ 2 k n + 2 ⌈log₂(80 / ε)⌉` (`O(n / ε)`).
   - Also provides general-domain `12s`-median amplification (`amplifyRandComm12s`) boosting any
     `1 / 3`-error `RandCommProtocol` to failure probability `≤ 2 * exp(-s / 6)`.
-/

set_option autoImplicit false

namespace PNP.GMRSWOneWayAndGeneralCommUB

open scoped BigOperators
open PNP.DeterministicQueryLiftingCore
open PNP.RandomizedQueryAndCommCore
open PNP.CommunicationComplexityClassesCore
open PNP.GMRSWDistributedEstimationCore

/-! ## Section 1: Sequential Bit-Packing & Finite Hoeffding Bounds -/

section BitPackingAndHoeffding

/-- Alice sequentially sends `k` values `getX i x < 2 ^ b` in `k * b` Alice bits. -/
def encodeFinBitsVec {X Y α : Type} :
    (k : Nat) → (Fin k → X → Nat) → Nat →
      ((Fin k → Nat) → DetCommProtocol X Y α) → DetCommProtocol X Y α
  | 0, _, _, cont => cont Fin.elim0
  | k + 1, getX, b, cont =>
      encodeFinBits (getX 0) b fun m0 =>
        encodeFinBitsVec k (fun i => getX i.succ) b fun ms =>
          cont (Fin.cases m0 ms)

/-- Cost of `encodeFinBitsVec k getX b cont` is at most `k * b + c₂`. -/
theorem encodeFinBitsVec_ccCost_le {X Y α : Type} :
    ∀ (k : Nat) (getX : Fin k → X → Nat) (b : Nat)
      (cont : (Fin k → Nat) → DetCommProtocol X Y α) (c₂ : Nat),
      (∀ ms, (cont ms).ccCost ≤ c₂) →
      (encodeFinBitsVec k getX b cont).ccCost ≤ k * b + c₂
  | 0, _, _, cont, c₂, hc => by simpa [encodeFinBitsVec] using hc Fin.elim0
  | k + 1, getX, b, cont, c₂, hc => by
      dsimp only [encodeFinBitsVec]
      have hsub : ∀ m0, (encodeFinBitsVec k (fun i => getX i.succ) b fun ms =>
          cont (Fin.cases m0 ms)).ccCost ≤ k * b + c₂ := fun m0 =>
        encodeFinBitsVec_ccCost_le k (fun i => getX i.succ) b _ c₂ fun ms =>
          hc (Fin.cases m0 ms)
      have h1 := encodeFinBits_ccCost_le (getX 0) b _ (k * b + c₂) hsub
      exact le_trans h1 (by rw [Nat.succ_mul]; omega)

/-- Exact decoding correctness of `encodeFinBitsVec` when `∀ i, getX i x < 2 ^ b`. -/
theorem encodeFinBitsVec_eval {X Y α : Type} :
    ∀ (k : Nat) (getX : Fin k → X → Nat) (b : Nat)
      (cont : (Fin k → Nat) → DetCommProtocol X Y α) (x : X) (y : Y),
      (∀ i : Fin k, getX i x < 2 ^ b) →
      (encodeFinBitsVec k getX b cont).eval x y = (cont fun i => getX i x).eval x y
  | 0, getX, _, cont, x, y, _ => by
      dsimp only [encodeFinBitsVec]
      exact congrArg (fun ms => (cont ms).eval x y) (funext fun i => i.elim0)
  | k + 1, getX, b, cont, x, y, hx => by
      dsimp only [encodeFinBitsVec]
      rw [encodeFinBits_eval (getX 0) b _ x y (hx 0)]
      rw [encodeFinBitsVec_eval k (fun i => getX i.succ) b _ x y fun i => hx i.succ]
      exact congrArg (fun ms => (cont ms).eval x y)
        (funext fun i => by cases i using Fin.cases <;> rfl)

/-- Bob sequentially sends `k` values `getY i y < 2 ^ b` in `k * b` Bob bits. -/
def encodeFinBitsVecBob {X Y α : Type} (k : Nat) (getY : Fin k → Y → Nat) (b : Nat)
    (cont : (Fin k → Nat) → DetCommProtocol X Y α) : DetCommProtocol X Y α :=
  detSwap (encodeFinBitsVec k getY b fun ms => detSwap (cont ms))

/-- Cost of `encodeFinBitsVecBob k getY b cont` is at most `k * b + c₂`. -/
theorem encodeFinBitsVecBob_ccCost_le {X Y α : Type} (k : Nat) (getY : Fin k → Y → Nat) (b : Nat)
    (cont : (Fin k → Nat) → DetCommProtocol X Y α) (c₂ : Nat)
    (hc : ∀ ms, (cont ms).ccCost ≤ c₂) :
    (encodeFinBitsVecBob k getY b cont).ccCost ≤ k * b + c₂ := by
  unfold encodeFinBitsVecBob
  rw [detSwap_ccCost]
  exact encodeFinBitsVec_ccCost_le k getY b _ c₂ fun ms => by rw [detSwap_ccCost]; exact hc ms

/-- Exact decoding correctness of `encodeFinBitsVecBob` when `∀ i, getY i y < 2 ^ b`. -/
theorem encodeFinBitsVecBob_eval {X Y α : Type} (k : Nat) (getY : Fin k → Y → Nat) (b : Nat)
    (cont : (Fin k → Nat) → DetCommProtocol X Y α) (x : X) (y : Y)
    (hy : ∀ i : Fin k, getY i y < 2 ^ b) :
    (encodeFinBitsVecBob k getY b cont).eval x y = (cont fun i => getY i y).eval x y := by
  unfold encodeFinBitsVecBob
  rw [detSwap_eval, encodeFinBitsVec_eval k getY b _ y x hy, detSwap_eval]

/-- Encode a Boolean vector `Fin n → Bool` as an unsigned integer `< 2 ^ n`. -/
def boolVecToNat : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, x => (if x 0 then 1 else 0) + 2 * boolVecToNat n (fun i => x i.succ)

/-- Decode an integer back into `Fin n → Bool` (left-inverse to `boolVecToNat`). -/
def natToBoolVec : (n : Nat) → Nat → (Fin n → Bool)
  | 0, _ => Fin.elim0
  | n + 1, c => Fin.cases (decide (c % 2 = 1)) (natToBoolVec n (c / 2))

/-- Every `boolVecToNat n x` lies strictly below `2 ^ n`. -/
theorem boolVecToNat_lt : ∀ (n : Nat) (x : Fin n → Bool), boolVecToNat n x < 2 ^ n
  | 0, _ => by simp [boolVecToNat]
  | n + 1, x => by
      have ih := boolVecToNat_lt n (fun i => x i.succ)
      have hb : (if x 0 then 1 else 0) ≤ 1 := by split_ifs <;> decide
      dsimp only [boolVecToNat]
      rw [Nat.pow_succ]
      omega

/-- Exact decoding identity `natToBoolVec n (boolVecToNat n x) = x`. -/
theorem natToBoolVec_boolVecToNat :
    ∀ (n : Nat) (x : Fin n → Bool), natToBoolVec n (boolVecToNat n x) = x
  | 0, x => funext fun i => i.elim0
  | n + 1, x => by
      funext i
      cases i using Fin.cases with
      | zero =>
          dsimp only [natToBoolVec, boolVecToNat, Fin.cases_zero]
          cases x 0 <;> simp
      | succ j =>
          dsimp only [natToBoolVec, boolVecToNat, Fin.cases_succ]
          have hdiv : ((if x 0 then 1 else 0) + 2 * boolVecToNat n fun i => x i.succ) / 2 =
              boolVecToNat n fun i => x i.succ := by
            have hlt : (if x 0 then 1 else 0) < 2 := by cases x 0 <;> decide
            rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hlt, zero_add]
          rw [hdiv]
          exact congrFun (natToBoolVec_boolVecToNat n (fun k => x k.succ)) j

/-- Bridge to `COSS24RandDecodeAndVerifierCore.finite_hoeffding_upper`: uniform threshold-Bernoulli
estimation on `Fin n → Fin K` concentrates within `+Δ` with probability at most
`exp (-2 * Δ ^ 2 / n)`. -/
theorem coss24_uniform_threshold_hoeffding {n K : Nat} (hn : 0 < n) (hK : 0 < K)
    (tau : Nat) (htau : tau ≤ K) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    (((Finset.univ : Finset (Fin n → Fin K)).filter (fun ω =>
        (n : ℝ) * ((tau : ℝ) / (K : ℝ)) + Δ ≤
          ∑ v : Fin n, (if (ω v).val < tau then (1 : ℝ) else 0))).card : ℝ) / ((K : ℝ) ^ n) ≤
      Real.exp (-2 * Δ ^ 2 / (n : ℝ)) := by
  have hS : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have h := COSS24RandDecodeAndVerifierCore.finite_hoeffding_upper hK (fun _ => tau)
    (fun _ => htau) hS hΔ
  simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h

-- Uniform `ProbDist` on `Fin M` (`0 < M`) for `BassilySmithShuffleSeparationCore.hoeffding_prodSeq_le`.
private noncomputable def unifFinProbDist (M : Nat) (hM : 0 < M) :
    IK10MomentMethodChernoffCore.ProbDist (Fin M) where
  p _ := (M : ℝ)⁻¹
  nonneg _ := inv_nonneg.mpr (Nat.cast_nonneg M)
  sum_one := by
    have hM0 : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hM0]

private theorem prodSeqProbDist_unif_p (M : Nat) (hM : 0 < M) :
    ∀ (n : Nat) (f : Fin n → Fin M),
      (BassilySmithShuffleSeparationCore.prodSeqProbDist (Fin M) n
        (fun _ => unifFinProbDist M hM)).p f = ((M : ℝ) ^ n)⁻¹
  | 0, f => by
      have hsum := (BassilySmithShuffleSeparationCore.prodSeqProbDist (Fin M) 0
        (fun _ => unifFinProbDist M hM)).sum_one
      have huniv : (Finset.univ : Finset (Fin 0 → Fin M)) = {f} := by
        ext g
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Subsingleton.elim g f
      rw [huniv, Finset.sum_singleton] at hsum
      simpa using hsum
  | n + 1, f => by
      dsimp only [BassilySmithShuffleSeparationCore.prodSeqProbDist]
      rw [prodSeqProbDist_unif_p M hM n (fun i => f i.succ)]
      simp only [unifFinProbDist]
      rw [pow_succ', mul_inv]

private theorem unifTypeDist_prob_eq_prodSeq_probEvent {M n : Nat} (hM : 0 < M) [Nonempty (Fin M)]
    (E : (Fin n → Fin M) → Prop) [DecidablePred E] :
    (unifTypeDist (Fin n → Fin M)).prob (fun f => decide (E f)) =
      IK10MomentMethodChernoffCore.probEvent
        (BassilySmithShuffleSeparationCore.prodSeqProbDist (Fin M) n
          (fun _ => unifFinProbDist M hM)) E := by
  unfold FinDist.prob
  rw [unifTypeDist_expect, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, div_eq_inv_mul,
    Finset.mul_sum]
  unfold IK10MomentMethodChernoffCore.probEvent
  simp_rw [prodSeqProbDist_unif_p M hM n]
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases hE : E f <;> simp [hE]

/-- **Hoeffding Concentration for Quantized I.I.D. Bounded Sums (`iid_quant_hoeffding_le`):**
For `k_inner ≥ 2048 * log (160 * k) / ε^2` (`1 ≤ k_inner, 1 ≤ k`), the empirical mean of `k_inner`
quantized draws of `|g| ≤ 1` deviates from `μM.expect g` by at least `ε / 16` with probability
at most `1 / (80 * k)`. -/
theorem iid_quant_hoeffding_le {Z : Type} [Fintype Z] [Nonempty Z]
    (μ : FinDist Z) (g : Z → ℝ) (hg : ∀ z, |g z| ≤ 1)
    {ε : ℝ} (hε0 : 0 < ε) {k_inner k M : Nat} (hk_pos : 1 ≤ k_inner) (hk_out : 1 ≤ k)
    (hM_pos : 0 < M) [Nonempty (Fin M)]
    (hk_ge : 2048 * Real.log (160 * (k : ℝ)) / ε ^ 2 ≤ (k_inner : ℝ)) :
    let μM := (unifFinDist M hM_pos).map (quantizeFinDist μ M hM_pos)
    (unifTypeDist (Fin k_inner → Fin M)).prob (fun u =>
      decide (ε / 16 ≤ |(∑ r : Fin k_inner, g (quantizeFinDist μ M hM_pos (u r))) / (k_inner : ℝ) -
        μM.expect g|)) ≤ 1 / (80 * (k : ℝ)) := by
  classical
  intro μM
  let Ds : Fin k_inner → IK10MomentMethodChernoffCore.ProbDist (Fin M) :=
    fun _ => unifFinProbDist M hM_pos
  let Xv : Fin k_inner → Fin M → ℝ := fun _ m => g (quantizeFinDist μ M hM_pos m)
  have hexp_eq : ∀ r : Fin k_inner,
      IK10MomentMethodChernoffCore.expect (Ds r) (Xv r) = μM.expect g := fun r => by
    unfold IK10MomentMethodChernoffCore.expect Ds Xv unifFinProbDist μM
    rw [FinDist.expect_map, unifFinDist_expect hM_pos, div_eq_inv_mul, ← Finset.mul_sum]
  have hbd : ∀ r : Fin k_inner, ∀ m : Fin M,
      |Xv r m - IK10MomentMethodChernoffCore.expect (Ds r) (Xv r)| ≤ 2 := fun r m => by
    rw [hexp_eq r]
    have h1 := hg (quantizeFinDist μ M hM_pos m)
    have h2 : |μM.expect g| ≤ 1 := abs_finDist_expect_le μM g hg
    exact le_trans (abs_sub _ _) (by linarith)
  have hk_r : (0 : ℝ) < (k_inner : ℝ) := Nat.cast_pos.mpr hk_pos
  have hhoeff := BassilySmithShuffleSeparationCore.hoeffding_prodSeq_le hk_pos Ds Xv
    (B := 2) (η := (k_inner : ℝ) * (ε / 16)) (by norm_num) (by positivity) hbd
  have hev_eq : (fun u : Fin k_inner → Fin M =>
      decide (ε / 16 ≤ |(∑ r : Fin k_inner, g (quantizeFinDist μ M hM_pos (u r))) / (k_inner : ℝ) -
        μM.expect g|)) =
      fun u => decide ((k_inner : ℝ) * (ε / 16) ≤
        |∑ r : Fin k_inner, (Xv r (u r) - IK10MomentMethodChernoffCore.expect (Ds r) (Xv r))|) := by
    funext u
    have hsum_eq : ∑ r : Fin k_inner,
        (Xv r (u r) - IK10MomentMethodChernoffCore.expect (Ds r) (Xv r)) =
        (k_inner : ℝ) * ((∑ r : Fin k_inner, g (quantizeFinDist μ M hM_pos (u r))) / (k_inner : ℝ) -
          μM.expect g) := by
      simp_rw [hexp_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp [ne_of_gt hk_r]
      ring
    rw [hsum_eq, abs_mul, abs_of_pos hk_r]
    exact decide_eq_decide.mpr (mul_le_mul_iff_of_pos_left hk_r).symm
  rw [hev_eq, unifTypeDist_prob_eq_prodSeq_probEvent hM_pos]
  refine le_trans hhoeff ?_
  have hk_out_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_out
  have h160k_pos : (0 : ℝ) < 160 * (k : ℝ) := by positivity
  have hexp_le : Real.exp (-((k_inner : ℝ) * (ε / 16)) ^ 2 / (2 * (k_inner : ℝ) * (2 : ℝ) ^ 2)) ≤
      Real.exp (-Real.log (160 * (k : ℝ))) := by
    refine Real.exp_le_exp.mpr ?_
    have hmul : 2048 * Real.log (160 * (k : ℝ)) ≤ (k_inner : ℝ) * ε ^ 2 :=
      (div_le_iff₀ (by positivity : 0 < ε ^ 2)).mp hk_ge
    have hid : -((k_inner : ℝ) * (ε / 16)) ^ 2 / (2 * (k_inner : ℝ) * (2 : ℝ) ^ 2) =
        -((k_inner : ℝ) * ε ^ 2) / 2048 := by
      field_simp [ne_of_gt hk_r]
      ring
    rw [hid]
    linarith
  calc 2 * Real.exp (-((k_inner : ℝ) * (ε / 16)) ^ 2 / (2 * (k_inner : ℝ) * (2 : ℝ) ^ 2))
      ≤ 2 * Real.exp (-Real.log (160 * (k : ℝ))) := mul_le_mul_of_nonneg_left hexp_le (by norm_num)
    _ = 2 * (160 * (k : ℝ))⁻¹ := by rw [Real.exp_neg, Real.exp_log h160k_pos]
    _ = 1 / (80 * (k : ℝ)) := by field_simp [ne_of_gt hk_out_pos]; ring

private theorem expect_amp_count_le {R s : Nat} (hR : 0 < R) [Nonempty (Fin R)]
    {bad : Fin R → Bool} {den : ℝ}
    (hden_pos : 0 < den) (hamp : 2 ^ s * countFin bad ≤ R) (hs_pow : den ≤ (2 : ℝ) ^ s) :
    (unifTypeDist (Fin R)).expect (fun r => if bad r = true then (1 : ℝ) else 0) ≤ 1 / den := by
  rw [unifTypeDist_expect, Fintype.card_fin]
  have hcnt : (∑ r : Fin R, if bad r = true then (1 : ℝ) else 0) = (countFin bad : ℝ) := by
    unfold countFin
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hcnt]
  have hamp_r : (2 : ℝ) ^ s * (countFin bad : ℝ) ≤ (R : ℝ) := by exact_mod_cast hamp
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  rw [div_le_div_iff₀ hR_pos hden_pos]
  calc (countFin bad : ℝ) * den ≤ (countFin bad : ℝ) * (2 : ℝ) ^ s :=
        mul_le_mul_of_nonneg_left hs_pow (Nat.cast_nonneg _)
    _ = (2 : ℝ) ^ s * (countFin bad : ℝ) := mul_comm _ _
    _ ≤ (R : ℝ) := hamp_r
    _ = 1 * (R : ℝ) := (one_mul _).symm

end BitPackingAndHoeffding

/-! ## Section 2: Amortized Debiasing Protocol (`Algorithm 2` & `Theorem 2.2`) -/

section Alg2Debiasing

private noncomputable def alg2DecB {X Y : Type} (PBa : PubOneWayBobProto X Y ℝ)
    (rB : Fin PBa.R) (mB : Nat) (a : X) : ℝ :=
  PBa.dec rB ⟨mB % 2 ^ PBa.cost, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ a

private noncomputable def alg2DecA {X Y : Type} (PAa : PubOneWayAliceProto X Y ℝ)
    (rA : Fin PAa.R) (mA : Nat) (b : Y) : ℝ :=
  PAa.dec rA ⟨mA % 2 ^ PAa.cost, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ b

-- Standalone Algorithm 2 Bob-output protocol parameterized over opaque `PAa`, `PBa`, `k`, `k_inner`.
private noncomputable def alg2BobProto {X Y : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y]
    (PAa : PubOneWayAliceProto X Y ℝ) (PBa : PubOneWayBobProto X Y ℝ)
    (_p : FinDist X) (_q : FinDist Y) (k k_inner M : Nat) (hM_pos : 0 < M) (b_scalar : Nat)
    (u v : Fin k → Fin M) (u_in v_in : Fin k_inner → Fin M)
    (rA : Fin PAa.R) (rB : Fin PBa.R) :
    BobOutDetProto (FinDist X) (FinDist Y) (Nat × (Fin k → Nat)) ℝ where
  tree := encodeFinBitsVecBob k (fun j q' => (PBa.msg rB (quantizeFinDist q' M hM_pos (v j))).val)
      PBa.cost fun mBs =>
    encodeFinBits (fun p' =>
        let aBar := (∑ j : Fin k, (∑ r : Fin k_inner,
          alg2DecB PBa rB (mBs j) (quantizeFinDist p' M hM_pos (u_in r))) /
          (k_inner : ℝ)) / (k : ℝ)
        roundUnitIdx b_scalar aBar)
      b_scalar fun sA =>
        encodeFinBitsVec k (fun i p' => (PAa.msg rA (quantizeFinDist p' M hM_pos (u i))).val)
          PAa.cost fun mAs =>
          .leaf (sA, mAs)
  out := fun lf q' =>
    let sA := decodeUnitIdx b_scalar (lf.1 % 2 ^ b_scalar)
    let bBar := (∑ i : Fin k, (∑ r : Fin k_inner,
      alg2DecA PAa rA (lf.2 i) (quantizeFinDist q' M hM_pos (v_in r))) /
      (k_inner : ℝ)) / (k : ℝ)
    let fBar := (∑ i : Fin k, ∑ j : Fin k,
      alg2DecA PAa rA (lf.2 i) (quantizeFinDist q' M hM_pos (v j))) / ((k : ℝ) ^ 2)
    sA + bBar - fBar

private theorem alg2BobProto_ccCost_le {X Y : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y]
    (PAa : PubOneWayAliceProto X Y ℝ) (PBa : PubOneWayBobProto X Y ℝ)
    (_p : FinDist X) (_q : FinDist Y) (k k_inner M : Nat) (hM_pos : 0 < M) (b_scalar : Nat)
    (u v : Fin k → Fin M) (u_in v_in : Fin k_inner → Fin M)
    (rA : Fin PAa.R) (rB : Fin PBa.R) :
    (alg2BobProto PAa PBa _p _q k k_inner M hM_pos b_scalar u v u_in v_in rA rB).ccCost ≤
      k * PBa.cost + b_scalar + k * PAa.cost := by
  unfold BobOutDetProto.ccCost alg2BobProto
  dsimp only
  rw [Nat.add_assoc]
  refine encodeFinBitsVecBob_ccCost_le k _ PBa.cost _ (b_scalar + k * PAa.cost) fun _ => ?_
  refine encodeFinBits_ccCost_le _ b_scalar _ (k * PAa.cost) fun _ => ?_
  exact encodeFinBitsVec_ccCost_le k _ PAa.cost _ 0 fun _ => Nat.le_refl 0

private theorem alg2BobProto_eval {X Y : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y]
    (PAa : PubOneWayAliceProto X Y ℝ) (PBa : PubOneWayBobProto X Y ℝ)
    (p0 p : FinDist X) (q0 q : FinDist Y) (k k_inner M : Nat) (hM_pos : 0 < M) (b_scalar : Nat)
    (u v : Fin k → Fin M) (u_in v_in : Fin k_inner → Fin M)
    (rA : Fin PAa.R) (rB : Fin PBa.R) :
    (alg2BobProto PAa PBa p0 q0 k k_inner M hM_pos b_scalar u v u_in v_in rA rB).eval p q =
      decodeUnitIdx b_scalar (roundUnitIdx b_scalar
        ((∑ j : Fin k, (∑ r : Fin k_inner,
          PBa.eval rB (quantizeFinDist p M hM_pos (u_in r)) (quantizeFinDist q M hM_pos (v j))) /
          (k_inner : ℝ)) / (k : ℝ))) +
      (∑ i : Fin k, (∑ r : Fin k_inner,
        PAa.eval rA (quantizeFinDist p M hM_pos (u i)) (quantizeFinDist q M hM_pos (v_in r))) /
        (k_inner : ℝ)) / (k : ℝ) -
      (∑ i : Fin k, ∑ j : Fin k,
        PAa.eval rA (quantizeFinDist p M hM_pos (u i)) (quantizeFinDist q M hM_pos (v j))) /
        ((k : ℝ) ^ 2) := by
  unfold BobOutDetProto.eval alg2BobProto
  dsimp only
  have hmBs : ∀ j : Fin k,
      (PBa.msg rB (quantizeFinDist q M hM_pos (v j))).val < 2 ^ PBa.cost :=
    fun j => (PBa.msg rB _).isLt
  rw [encodeFinBitsVecBob_eval k _ PBa.cost _ p q hmBs]
  have hmS : roundUnitIdx b_scalar ((∑ j : Fin k, (∑ r : Fin k_inner,
      alg2DecB PBa rB (PBa.msg rB (quantizeFinDist q M hM_pos (v j))).val
        (quantizeFinDist p M hM_pos (u_in r))) / (k_inner : ℝ)) / (k : ℝ)) < 2 ^ b_scalar :=
    roundUnitIdx_lt b_scalar _
  rw [encodeFinBits_eval _ b_scalar _ p q hmS]
  have hmAs : ∀ i : Fin k,
      (PAa.msg rA (quantizeFinDist p M hM_pos (u i))).val < 2 ^ PAa.cost :=
    fun i => (PAa.msg rA _).isLt
  rw [encodeFinBitsVec_eval k _ PAa.cost _ p q hmAs, DetCommProtocol.eval]
  dsimp only
  have hdecB : ∀ (j : Fin k) (a : X),
      alg2DecB PBa rB (PBa.msg rB (quantizeFinDist q M hM_pos (v j))).val a =
      PBa.eval rB a (quantizeFinDist q M hM_pos (v j)) := fun j a => by
    unfold alg2DecB PubOneWayBobProto.eval
    simp [Nat.mod_eq_of_lt (hmBs j)]
  have hdecA : ∀ (i : Fin k) (b : Y),
      alg2DecA PAa rA (PAa.msg rA (quantizeFinDist p M hM_pos (u i))).val b =
      PAa.eval rA (quantizeFinDist p M hM_pos (u i)) b := fun i b => by
    unfold alg2DecA PubOneWayAliceProto.eval
    simp [Nat.mod_eq_of_lt (hmAs i)]
  simp_rw [Nat.mod_eq_of_lt hmS, hdecB, hdecA]

private theorem alg2_grid_eq_split {X Y : Type} (pM : FinDist X) (qM : FinDist Y)
    (f : X → Y → ℝ) {k : Nat} (hk_pos : 1 ≤ k) (xs : Fin k → X) (ys : Fin k → Y) :
    gridDebiasEst pM qM f k xs ys =
      (∑ j : Fin k, pM.expect (fun a => f a (ys j))) / (k : ℝ) +
      (∑ i : Fin k, qM.expect (fun b => f (xs i) b)) / (k : ℝ) -
      (∑ i : Fin k, ∑ j : Fin k, f (xs i) (ys j)) / ((k : ℝ) ^ 2) := by
  have hk_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hk_ne : (k : ℝ) ≠ 0 := hk_r.ne'
  have h1 : (∑ _i : Fin k, ∑ j : Fin k, pM.expect (fun a => f a (ys j))) =
      (k : ℝ) * ∑ j : Fin k, pM.expect (fun a => f a (ys j)) := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 : (∑ i : Fin k, ∑ _j : Fin k, qM.expect (fun b => f (xs i) b)) =
      (k : ℝ) * ∑ i : Fin k, qM.expect (fun b => f (xs i) b) := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  unfold gridDebiasEst efronSteinDebias
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [h1, h2]
  field_simp [hk_ne]

private noncomputable def alg2SeedDist {R_A R_B : Type} (k k_inner M : Nat)
    [Nonempty (Fin M)] [Nonempty R_A] [Nonempty R_B] [Fintype R_A] [Fintype R_B] :=
  unifTypeDist ((Fin k → Fin M) × (Fin k → Fin M) × (Fin k_inner → Fin M) ×
    (Fin k_inner → Fin M) × R_A × R_B)

private theorem single_le_double_sum {ι κ : Type} [Fintype ι] [Fintype κ]
    (g : ι → κ → ℝ) (hg : ∀ i j, 0 ≤ g i j) (i₀ : ι) (j₀ : κ) :
    g i₀ j₀ ≤ ∑ i : ι, ∑ j : κ, g i j :=
  le_trans
    (Finset.single_le_sum (f := g i₀) (fun j _ => hg i₀ j) (Finset.mem_univ j₀))
    (Finset.single_le_sum (f := fun i => ∑ j : κ, g i j)
      (fun i _ => Finset.sum_nonneg fun j _ => hg i j) (Finset.mem_univ i₀))

private theorem alg2_good_err_bound {X Y : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y]
    (f : X → Y → ℝ) (hf : ∀ x y, |f x y| ≤ 1) {ε : ℝ} (hε0 : 0 < ε)
    (PAa : PubOneWayAliceProto X Y ℝ) (PBa : PubOneWayBobProto X Y ℝ)
    (p0 p : FinDist X) (q0 q : FinDist Y)
    {k k_inner M b_scalar : Nat} (hk_pos : 1 ≤ k) (hkin_pos : 1 ≤ k_inner) (hM_pos : 0 < M)
    (hround_b : ∀ u : ℝ, |decodeUnitIdx b_scalar (roundUnitIdx b_scalar u) - clampUnit u| ≤ ε / 80)
    (u v : Fin k → Fin M) (u_in v_in : Fin k_inner → Fin M)
    (rA : Fin PAa.R) (rB : Fin PBa.R)
    (hquant : |distEstTarget f ((unifFinDist M hM_pos).map (quantizeFinDist p M hM_pos))
        ((unifFinDist M hM_pos).map (quantizeFinDist q M hM_pos)) -
      distEstTarget f p q| ≤ ε / 80)
    (houter : |gridDebiasEst ((unifFinDist M hM_pos).map (quantizeFinDist p M hM_pos))
        ((unifFinDist M hM_pos).map (quantizeFinDist q M hM_pos)) f k
        (fun i => quantizeFinDist p M hM_pos (u i))
        (fun j => quantizeFinDist q M hM_pos (v j)) -
      distEstTarget f ((unifFinDist M hM_pos).map (quantizeFinDist p M hM_pos))
        ((unifFinDist M hM_pos).map (quantizeFinDist q M hM_pos))| < ε / 2)
    (hA_in : ∀ j : Fin k, |(∑ r : Fin k_inner, f (quantizeFinDist p M hM_pos (u_in r))
        (quantizeFinDist q M hM_pos (v j))) / (k_inner : ℝ) -
      ((unifFinDist M hM_pos).map (quantizeFinDist p M hM_pos)).expect
        (fun a => f a (quantizeFinDist q M hM_pos (v j)))| < ε / 16)
    (hB_in : ∀ i : Fin k, |(∑ r : Fin k_inner, f (quantizeFinDist p M hM_pos (u i))
        (quantizeFinDist q M hM_pos (v_in r))) / (k_inner : ℝ) -
      ((unifFinDist M hM_pos).map (quantizeFinDist q M hM_pos)).expect
        (fun b => f (quantizeFinDist p M hM_pos (u i)) b)| < ε / 16)
    (hq1 : ∀ i j, |PAa.eval rA (quantizeFinDist p M hM_pos (u i))
      (quantizeFinDist q M hM_pos (v j)) -
      f (quantizeFinDist p M hM_pos (u i)) (quantizeFinDist q M hM_pos (v j))| ≤ ε / 16)
    (hq2 : ∀ i r, |PAa.eval rA (quantizeFinDist p M hM_pos (u i))
      (quantizeFinDist q M hM_pos (v_in r)) -
      f (quantizeFinDist p M hM_pos (u i)) (quantizeFinDist q M hM_pos (v_in r))| ≤ ε / 16)
    (hq3 : ∀ j r, |PBa.eval rB (quantizeFinDist p M hM_pos (u_in r))
      (quantizeFinDist q M hM_pos (v j)) -
      f (quantizeFinDist p M hM_pos (u_in r)) (quantizeFinDist q M hM_pos (v j))| ≤ ε / 16) :
    |(alg2BobProto PAa PBa p0 q0 k k_inner M hM_pos b_scalar u v u_in v_in rA rB).eval p q -
      distEstTarget f p q| ≤ 77 / 80 * ε := by
  let pM := (unifFinDist M hM_pos).map (quantizeFinDist p M hM_pos)
  let qM := (unifFinDist M hM_pos).map (quantizeFinDist q M hM_pos)
  let xs := fun i => quantizeFinDist p M hM_pos (u i)
  let ys := fun j => quantizeFinDist q M hM_pos (v j)
  let as := fun r => quantizeFinDist p M hM_pos (u_in r)
  let bs := fun r => quantizeFinDist q M hM_pos (v_in r)
  have hk_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hkin_r : (0 : ℝ) < (k_inner : ℝ) := Nat.cast_pos.mpr hkin_pos
  have hk_abs : |(k : ℝ)| = (k : ℝ) := abs_of_pos hk_r
  have hkin_abs : |(k_inner : ℝ)| = (k_inner : ℝ) := abs_of_pos hkin_r
  have hk2_abs : |(k : ℝ) ^ 2| = (k : ℝ) ^ 2 := abs_of_pos (sq_pos_of_pos hk_r)
  set aBar := (∑ j : Fin k, (∑ r : Fin k_inner, PBa.eval rB (as r) (ys j)) / (k_inner : ℝ)) / (k : ℝ)
  set aMean := (∑ j : Fin k, pM.expect (fun a => f a (ys j))) / (k : ℝ)
  have haBar : |aBar - aMean| ≤ ε / 16 + ε / 16 := by
    have hpt : ∀ j : Fin k, |(∑ r : Fin k_inner, PBa.eval rB (as r) (ys j)) / (k_inner : ℝ) -
        pM.expect (fun a => f a (ys j))| ≤ ε / 16 + ε / 16 := by
      intro j
      have havg : |(∑ r : Fin k_inner, PBa.eval rB (as r) (ys j)) / (k_inner : ℝ) -
          (∑ r : Fin k_inner, f (as r) (ys j)) / (k_inner : ℝ)| ≤ ε / 16 := by
        rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, hkin_abs, div_le_iff₀ hkin_r]
        calc _ ≤ ∑ r : Fin k_inner, |PBa.eval rB (as r) (ys j) - f (as r) (ys j)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _r : Fin k_inner, (ε / 16) := Finset.sum_le_sum fun r _ => hq3 j r
          _ = (ε / 16) * (k_inner : ℝ) := by simp [mul_comm]
      have htri := abs_sub_le ((∑ r : Fin k_inner, PBa.eval rB (as r) (ys j)) / (k_inner : ℝ))
        ((∑ r : Fin k_inner, f (as r) (ys j)) / (k_inner : ℝ)) (pM.expect fun a => f a (ys j))
      linarith [hA_in j]
    dsimp only [aBar, aMean]
    rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, hk_abs, div_le_iff₀ hk_r]
    calc _ ≤ ∑ j : Fin k, |(∑ r : Fin k_inner, PBa.eval rB (as r) (ys j)) / (k_inner : ℝ) -
          pM.expect (fun a => f a (ys j))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin k, (ε / 16 + ε / 16) := Finset.sum_le_sum fun j _ => hpt j
      _ = (ε / 16 + ε / 16) * (k : ℝ) := by simp; ring
  have haMean_bd : |aMean| ≤ 1 := by
    dsimp only [aMean]
    rw [abs_div, hk_abs, div_le_iff₀ hk_r]
    calc |∑ j : Fin k, pM.expect (fun a => f a (ys j))|
        ≤ ∑ j : Fin k, |pM.expect (fun a => f a (ys j))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin k, (1 : ℝ) := Finset.sum_le_sum fun j _ =>
          abs_finDist_expect_le pM (fun a => f a (ys j)) fun a => hf a (ys j)
      _ = 1 * (k : ℝ) := by simp
  have ha_clamp : |clampUnit aBar - aMean| ≤ |aBar - aMean| := abs_clampUnit_sub_le haMean_bd aBar
  have ha_round := hround_b aBar
  set bBar := (∑ i : Fin k, (∑ r : Fin k_inner, PAa.eval rA (xs i) (bs r)) / (k_inner : ℝ)) / (k : ℝ)
  set bMean := (∑ i : Fin k, qM.expect (fun b => f (xs i) b)) / (k : ℝ)
  have hbBar : |bBar - bMean| ≤ ε / 16 + ε / 16 := by
    have hpt : ∀ i : Fin k, |(∑ r : Fin k_inner, PAa.eval rA (xs i) (bs r)) / (k_inner : ℝ) -
        qM.expect (fun b => f (xs i) b)| ≤ ε / 16 + ε / 16 := by
      intro i
      have havg : |(∑ r : Fin k_inner, PAa.eval rA (xs i) (bs r)) / (k_inner : ℝ) -
          (∑ r : Fin k_inner, f (xs i) (bs r)) / (k_inner : ℝ)| ≤ ε / 16 := by
        rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, hkin_abs, div_le_iff₀ hkin_r]
        calc _ ≤ ∑ r : Fin k_inner, |PAa.eval rA (xs i) (bs r) - f (xs i) (bs r)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _r : Fin k_inner, (ε / 16) := Finset.sum_le_sum fun r _ => hq2 i r
          _ = (ε / 16) * (k_inner : ℝ) := by simp [mul_comm]
      have htri := abs_sub_le ((∑ r : Fin k_inner, PAa.eval rA (xs i) (bs r)) / (k_inner : ℝ))
        ((∑ r : Fin k_inner, f (xs i) (bs r)) / (k_inner : ℝ)) (qM.expect fun b => f (xs i) b)
      linarith [hB_in i]
    dsimp only [bBar, bMean]
    rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, hk_abs, div_le_iff₀ hk_r]
    calc _ ≤ ∑ i : Fin k, |(∑ r : Fin k_inner, PAa.eval rA (xs i) (bs r)) / (k_inner : ℝ) -
          qM.expect (fun b => f (xs i) b)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin k, (ε / 16 + ε / 16) := Finset.sum_le_sum fun i _ => hpt i
      _ = (ε / 16 + ε / 16) * (k : ℝ) := by simp; ring
  set fBar := (∑ i : Fin k, ∑ j : Fin k, PAa.eval rA (xs i) (ys j)) / ((k : ℝ) ^ 2)
  set fMean := (∑ i : Fin k, ∑ j : Fin k, f (xs i) (ys j)) / ((k : ℝ) ^ 2)
  have hfBar : |fBar - fMean| ≤ ε / 16 := by
    dsimp only [fBar, fMean]
    rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, hk2_abs, div_le_iff₀ (sq_pos_of_pos hk_r)]
    calc |∑ i : Fin k, (∑ j : Fin k, PAa.eval rA (xs i) (ys j) - ∑ j : Fin k, f (xs i) (ys j))|
        ≤ ∑ i : Fin k, |∑ j : Fin k, PAa.eval rA (xs i) (ys j) - ∑ j : Fin k, f (xs i) (ys j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin k, ∑ j : Fin k, |PAa.eval rA (xs i) (ys j) - f (xs i) (ys j)| := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← Finset.sum_sub_distrib]
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin k, ∑ _j : Fin k, (ε / 16) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hq1 i j
      _ = (ε / 16) * (k : ℝ) ^ 2 := by simp [sq]; ring
  have hgrid := alg2_grid_eq_split pM qM f hk_pos xs ys
  have heval_eq : (alg2BobProto PAa PBa p0 q0 k k_inner M hM_pos b_scalar u v u_in v_in rA rB).eval p q =
      decodeUnitIdx b_scalar (roundUnitIdx b_scalar aBar) + bBar - fBar :=
    alg2BobProto_eval PAa PBa p0 p q0 q k k_inner M hM_pos b_scalar u v u_in v_in rA rB
  have herr_proto : |(alg2BobProto PAa PBa p0 q0 k k_inner M hM_pos b_scalar
      u v u_in v_in rA rB).eval p q - gridDebiasEst pM qM f k xs ys| ≤
      (ε / 80 + ε / 16 + ε / 16) + (ε / 16 + ε / 16) + ε / 16 := by
    rw [heval_eq, hgrid]
    set dA := decodeUnitIdx b_scalar (roundUnitIdx b_scalar aBar) - aMean
    set dB := bBar - bMean
    set dF := fBar - fMean
    have hdiff : (decodeUnitIdx b_scalar (roundUnitIdx b_scalar aBar) + bBar - fBar) -
        (aMean + bMean - fMean) = (dA + dB) - dF := by dsimp only [dA, dB, dF]; ring
    rw [hdiff]
    have t1 : |(dA + dB) - dF| ≤ |dA + dB| + |dF| := abs_sub _ _
    have t2 : |dA + dB| ≤ |dA| + |dB| := abs_add_le _ _
    have tA := abs_sub_le (decodeUnitIdx b_scalar (roundUnitIdx b_scalar aBar)) (clampUnit aBar) aMean
    linarith
  have htri1 := abs_sub_le ((alg2BobProto PAa PBa p0 q0 k k_inner M hM_pos b_scalar
      u v u_in v_in rA rB).eval p q) (gridDebiasEst pM qM f k xs ys) (distEstTarget f pM qM)
  have htri2 := abs_sub_le ((alg2BobProto PAa PBa p0 q0 k k_inner M hM_pos b_scalar
      u v u_in v_in rA rB).eval p q) (distEstTarget f pM qM) (distEstTarget f p q)
  linarith

private noncomputable def alg2EOut {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (f : X → Y → ℝ) (pq : FinDist X × FinDist Y) (k M : Nat) (hM_pos : 0 < M) (ε : ℝ)
    (u v : Fin k → Fin M) : ℝ :=
  let pM := (unifFinDist M hM_pos).map (quantizeFinDist pq.1 M hM_pos)
  let qM := (unifFinDist M hM_pos).map (quantizeFinDist pq.2 M hM_pos)
  if ε / 2 ≤ |gridDebiasEst pM qM f k (fun i => quantizeFinDist pq.1 M hM_pos (u i))
      (fun j => quantizeFinDist pq.2 M hM_pos (v j)) - distEstTarget f pM qM|
  then (1 : ℝ) else 0

private noncomputable def alg2EUin {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (f : X → Y → ℝ) (p : FinDist X) (q : FinDist Y) (k k_inner M : Nat) (hM_pos : 0 < M)
    (ε : ℝ) (v : Fin k → Fin M) (u_in : Fin k_inner → Fin M) : ℝ :=
  let pM := (unifFinDist M hM_pos).map (quantizeFinDist p M hM_pos)
  if (List.finRange k).any (fun j => decide (ε / 16 ≤
      |(∑ r : Fin k_inner, f (quantizeFinDist p M hM_pos (u_in r))
          (quantizeFinDist q M hM_pos (v j))) / (k_inner : ℝ) -
        pM.expect (fun a => f a (quantizeFinDist q M hM_pos (v j)))|)) = true
  then (1 : ℝ) else 0

private noncomputable def alg2EVin {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (f : X → Y → ℝ) (p : FinDist X) (q : FinDist Y) (k k_inner M : Nat) (hM_pos : 0 < M)
    (ε : ℝ) (u : Fin k → Fin M) (v_in : Fin k_inner → Fin M) : ℝ :=
  let qM := (unifFinDist M hM_pos).map (quantizeFinDist q M hM_pos)
  if (List.finRange k).any (fun i => decide (ε / 16 ≤
      |(∑ r : Fin k_inner, f (quantizeFinDist p M hM_pos (u i))
          (quantizeFinDist q M hM_pos (v_in r))) / (k_inner : ℝ) -
        qM.expect (fun b => f (quantizeFinDist p M hM_pos (u i)) b)|)) = true
  then (1 : ℝ) else 0

private theorem alg2_fixed_uv_prob_le {X Y : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y]
    (f : X → Y → ℝ) (hf : ∀ x y, |f x y| ≤ 1) {ε : ℝ} (hε0 : 0 < ε)
    (PAa : PubOneWayAliceProto X Y ℝ) (PBa : PubOneWayBobProto X Y ℝ)
    (p0 p : FinDist X) (q0 q : FinDist Y)
    {k k_inner M b_scalar : Nat} (hk_pos : 1 ≤ k) (hkin_pos : 1 ≤ k_inner) (hM_pos : 0 < M)
    [Nonempty (Fin PAa.R)] [Nonempty (Fin PBa.R)]
    (hround_b : ∀ u : ℝ, |decodeUnitIdx b_scalar (roundUnitIdx b_scalar u) - clampUnit u| ≤ ε / 80)
    (hquant : |distEstTarget f ((unifFinDist M hM_pos).map (quantizeFinDist p M hM_pos))
        ((unifFinDist M hM_pos).map (quantizeFinDist q M hM_pos)) -
      distEstTarget f p q| ≤ ε / 80)
    (hPAa : ∀ x y, (unifTypeDist (Fin PAa.R)).expect
        (fun r => if decide (ε / 16 < |PAa.eval r x y - f x y|) = true then (1 : ℝ) else 0) ≤
      1 / (40 * ((k : ℝ) ^ 2 + 2 * (k : ℝ) * (k_inner : ℝ))))
    (hPBa : ∀ x y, (unifTypeDist (Fin PBa.R)).expect
        (fun r => if decide (ε / 16 < |PBa.eval r x y - f x y|) = true then (1 : ℝ) else 0) ≤
      1 / (40 * ((k : ℝ) ^ 2 + 2 * (k : ℝ) * (k_inner : ℝ))))
    (τ : ℝ) (hτ : 77 / 80 * ε ≤ τ)
    (u v : Fin k → Fin M) (u_in v_in : Fin k_inner → Fin M) :
    (unifTypeDist (Fin PAa.R)).expect (fun rA =>
      (unifTypeDist (Fin PBa.R)).expect fun rB =>
        if decide (τ < |(alg2BobProto PAa PBa p0 q0 k k_inner M hM_pos b_scalar
            u v u_in v_in rA rB).eval p q - distEstTarget f p q|) = true
        then (1 : ℝ) else 0) ≤
      alg2EOut f (p, q) k M hM_pos ε u v + alg2EUin f p q k k_inner M hM_pos ε v u_in +
      alg2EVin f p q k k_inner M hM_pos ε u v_in + 1 / 40 := by
  have hr_le1 : (unifTypeDist (Fin PAa.R)).expect (fun rA =>
      (unifTypeDist (Fin PBa.R)).expect fun rB =>
        if decide (τ < |(alg2BobProto PAa PBa p0 q0 k k_inner M hM_pos b_scalar
            u v u_in v_in rA rB).eval p q - distEstTarget f p q|) = true
        then (1 : ℝ) else 0) ≤ 1 := by
    calc _ ≤ (unifTypeDist (Fin PAa.R)).expect (fun _ => 1) :=
          (unifTypeDist (Fin PAa.R)).expect_le_expect fun rA _ => by
            calc _ ≤ (unifTypeDist (Fin PBa.R)).expect (fun _ => 1) :=
                  (unifTypeDist (Fin PBa.R)).expect_le_expect fun _ _ => by split_ifs <;> norm_num
              _ = 1 := (unifTypeDist (Fin PBa.R)).expect_const 1
      _ = 1 := (unifTypeDist (Fin PAa.R)).expect_const 1
  have hnn_out : (0 : ℝ) ≤ alg2EOut f (p, q) k M hM_pos ε u v := by
    unfold alg2EOut; dsimp only; split_ifs <;> positivity
  have hnn_uin : (0 : ℝ) ≤ alg2EUin f p q k k_inner M hM_pos ε v u_in := by
    unfold alg2EUin; dsimp only; split_ifs <;> positivity
  have hnn_vin : (0 : ℝ) ≤ alg2EVin f p q k k_inner M hM_pos ε u v_in := by
    unfold alg2EVin; dsimp only; split_ifs <;> positivity
  by_cases houter : ε / 2 ≤ |gridDebiasEst ((unifFinDist M hM_pos).map (quantizeFinDist p M hM_pos))
      ((unifFinDist M hM_pos).map (quantizeFinDist q M hM_pos)) f k
      (fun i => quantizeFinDist p M hM_pos (u i))
      (fun j => quantizeFinDist q M hM_pos (v j)) -
    distEstTarget f ((unifFinDist M hM_pos).map (quantizeFinDist p M hM_pos))
      ((unifFinDist M hM_pos).map (quantizeFinDist q M hM_pos))|
  · have he1 : alg2EOut f (p, q) k M hM_pos ε u v = 1 := by
      unfold alg2EOut
      simp only [houter, ↓reduceIte]
    linarith
  · by_cases hu_in : (List.finRange k).any (fun j => decide (ε / 16 ≤
        |(∑ r : Fin k_inner, f (quantizeFinDist p M hM_pos (u_in r))
            (quantizeFinDist q M hM_pos (v j))) / (k_inner : ℝ) -
          ((unifFinDist M hM_pos).map (quantizeFinDist p M hM_pos)).expect
            (fun a => f a (quantizeFinDist q M hM_pos (v j)))|)) = true
    · have he2 : alg2EUin f p q k k_inner M hM_pos ε v u_in = 1 := by
        unfold alg2EUin
        simp only [hu_in, ↓reduceIte]
      linarith
    · by_cases hv_in : (List.finRange k).any (fun i => decide (ε / 16 ≤
          |(∑ r : Fin k_inner, f (quantizeFinDist p M hM_pos (u i))
              (quantizeFinDist q M hM_pos (v_in r))) / (k_inner : ℝ) -
            ((unifFinDist M hM_pos).map (quantizeFinDist q M hM_pos)).expect
              (fun b => f (quantizeFinDist p M hM_pos (u i)) b)|)) = true
      · have he3 : alg2EVin f p q k k_inner M hM_pos ε u v_in = 1 := by
          unfold alg2EVin
          simp only [hv_in, ↓reduceIte]
        linarith
      · push Not at houter
        let xs := fun i => quantizeFinDist p M hM_pos (u i)
        let ys := fun j => quantizeFinDist q M hM_pos (v j)
        let as := fun r => quantizeFinDist p M hM_pos (u_in r)
        let bs := fun r => quantizeFinDist q M hM_pos (v_in r)
        have hA_in : ∀ j : Fin k, |(∑ r : Fin k_inner, f (as r) (ys j)) / (k_inner : ℝ) -
            ((unifFinDist M hM_pos).map (quantizeFinDist p M hM_pos)).expect
              (fun a => f a (ys j))| < ε / 16 := fun j => by
          by_contra hge; push Not at hge
          exact hu_in (List.any_eq_true.mpr ⟨j, List.mem_finRange j, decide_eq_true hge⟩)
        have hB_in : ∀ i : Fin k, |(∑ r : Fin k_inner, f (xs i) (bs r)) / (k_inner : ℝ) -
            ((unifFinDist M hM_pos).map (quantizeFinDist q M hM_pos)).expect
              (fun b => f (xs i) b)| < ε / 16 := fun i => by
          by_contra hge; push Not at hge
          exact hv_in (List.any_eq_true.mpr ⟨i, List.mem_finRange i, decide_eq_true hge⟩)
        have himp : ∀ (rA : Fin PAa.R) (rB : Fin PBa.R),
            decide (τ < |(alg2BobProto PAa PBa p0 q0 k k_inner M hM_pos b_scalar
                u v u_in v_in rA rB).eval p q - distEstTarget f p q|) = true →
            (∑ i : Fin k, ∑ j : Fin k,
              if decide (ε / 16 < |PAa.eval rA (xs i) (ys j) - f (xs i) (ys j)|) = true
              then (1 : ℝ) else 0) +
            (∑ i : Fin k, ∑ r : Fin k_inner,
              if decide (ε / 16 < |PAa.eval rA (xs i) (bs r) - f (xs i) (bs r)|) = true
              then (1 : ℝ) else 0) +
            (∑ j : Fin k, ∑ r : Fin k_inner,
              if decide (ε / 16 < |PBa.eval rB (as r) (ys j) - f (as r) (ys j)|) = true
              then (1 : ℝ) else 0) ≥ 1 := by
          intro rA rB hgt
          by_contra hlt; push Not at hlt
          have h01 : (0 : ℝ) ≤ ∑ i : Fin k, ∑ j : Fin k,
              if decide (ε / 16 < |PAa.eval rA (xs i) (ys j) - f (xs i) (ys j)|) = true
              then 1 else 0 :=
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
          have h02 : (0 : ℝ) ≤ ∑ i : Fin k, ∑ r : Fin k_inner,
              if decide (ε / 16 < |PAa.eval rA (xs i) (bs r) - f (xs i) (bs r)|) = true
              then 1 else 0 :=
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
          have h03 : (0 : ℝ) ≤ ∑ j : Fin k, ∑ r : Fin k_inner,
              if decide (ε / 16 < |PBa.eval rB (as r) (ys j) - f (as r) (ys j)|) = true
              then 1 else 0 :=
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
          have hq1 : ∀ i j, |PAa.eval rA (xs i) (ys j) - f (xs i) (ys j)| ≤ ε / 16 := by
            intro i j; by_contra h1; push Not at h1
            have hs := single_le_double_sum
              (fun i' j' => if decide (ε / 16 < |PAa.eval rA (xs i') (ys j') -
                f (xs i') (ys j')|) = true then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) i j
            simp only [h1, decide_true, ↓reduceIte] at hs
            linarith
          have hq2 : ∀ i r, |PAa.eval rA (xs i) (bs r) - f (xs i) (bs r)| ≤ ε / 16 := by
            intro i r; by_contra h1; push Not at h1
            have hs := single_le_double_sum
              (fun i' r' => if decide (ε / 16 < |PAa.eval rA (xs i') (bs r') -
                f (xs i') (bs r')|) = true then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) i r
            simp only [h1, decide_true, ↓reduceIte] at hs
            linarith
          have hq3 : ∀ j r, |PBa.eval rB (as r) (ys j) - f (as r) (ys j)| ≤ ε / 16 := by
            intro j r; by_contra h1; push Not at h1
            have hs := single_le_double_sum
              (fun j' r' => if decide (ε / 16 < |PBa.eval rB (as r') (ys j') -
                f (as r') (ys j')|) = true then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) j r
            simp only [h1, decide_true, ↓reduceIte] at hs
            linarith
          have herr_le := alg2_good_err_bound f hf hε0 PAa PBa p0 p q0 q hk_pos hkin_pos hM_pos
            hround_b u v u_in v_in rA rB hquant houter hA_in hB_in hq1 hq2 hq3
          have := of_decide_eq_true hgt
          linarith
        have hprob_sum : (unifTypeDist (Fin PAa.R)).expect (fun rA =>
            (unifTypeDist (Fin PBa.R)).expect fun rB =>
              if decide (τ < |(alg2BobProto PAa PBa p0 q0 k k_inner M hM_pos b_scalar
                  u v u_in v_in rA rB).eval p q - distEstTarget f p q|) = true
              then (1 : ℝ) else 0) ≤
            (unifTypeDist (Fin PAa.R)).expect (fun rA =>
              (∑ i : Fin k, ∑ j : Fin k,
                if decide (ε / 16 < |PAa.eval rA (xs i) (ys j) - f (xs i) (ys j)|) = true
                then (1 : ℝ) else 0) +
              (∑ i : Fin k, ∑ r : Fin k_inner,
                if decide (ε / 16 < |PAa.eval rA (xs i) (bs r) - f (xs i) (bs r)|) = true
                then (1 : ℝ) else 0)) +
            (unifTypeDist (Fin PBa.R)).expect (fun rB =>
              ∑ j : Fin k, ∑ r : Fin k_inner,
                if decide (ε / 16 < |PBa.eval rB (as r) (ys j) - f (as r) (ys j)|) = true
                then (1 : ℝ) else 0) := by
          have h1 : (unifTypeDist (Fin PAa.R)).expect (fun rA =>
              (∑ i : Fin k, ∑ j : Fin k,
                if decide (ε / 16 < |PAa.eval rA (xs i) (ys j) - f (xs i) (ys j)|) = true
                then (1 : ℝ) else 0) +
              (∑ i : Fin k, ∑ r : Fin k_inner,
                if decide (ε / 16 < |PAa.eval rA (xs i) (bs r) - f (xs i) (bs r)|) = true
                then (1 : ℝ) else 0)) =
              (unifTypeDist (Fin PAa.R)).expect (fun rA =>
                (unifTypeDist (Fin PBa.R)).expect fun _ =>
                  (∑ i : Fin k, ∑ j : Fin k,
                    if decide (ε / 16 < |PAa.eval rA (xs i) (ys j) - f (xs i) (ys j)|) = true
                    then (1 : ℝ) else 0) +
                  (∑ i : Fin k, ∑ r : Fin k_inner,
                    if decide (ε / 16 < |PAa.eval rA (xs i) (bs r) - f (xs i) (bs r)|) = true
                    then (1 : ℝ) else 0)) :=
            (unifTypeDist (Fin PAa.R)).expect_congr fun _ _ =>
              ((unifTypeDist (Fin PBa.R)).expect_const _).symm
          have h2 : (unifTypeDist (Fin PBa.R)).expect (fun rB =>
              ∑ j : Fin k, ∑ r : Fin k_inner,
                if decide (ε / 16 < |PBa.eval rB (as r) (ys j) - f (as r) (ys j)|) = true
                then (1 : ℝ) else 0) =
              (unifTypeDist (Fin PAa.R)).expect (fun _ =>
                (unifTypeDist (Fin PBa.R)).expect fun rB =>
                  ∑ j : Fin k, ∑ r : Fin k_inner,
                    if decide (ε / 16 < |PBa.eval rB (as r) (ys j) - f (as r) (ys j)|) = true
                    then (1 : ℝ) else 0) :=
            ((unifTypeDist (Fin PAa.R)).expect_const _).symm
          rw [h1, h2, ← finDist_expect_add]
          refine (unifTypeDist (Fin PAa.R)).expect_le_expect fun rA _ => ?_
          rw [← finDist_expect_add]
          refine (unifTypeDist (Fin PBa.R)).expect_le_expect fun rB _ => ?_
          by_cases hd : decide (τ < |(alg2BobProto PAa PBa p0 q0 k k_inner M hM_pos b_scalar
              u v u_in v_in rA.2 rB.2).eval p q - distEstTarget f p q|) = true
          · simp only [hd, ↓reduceIte]
            exact himp rA.2 rB.2 hd
          · simp only [hd, Bool.false_eq_true, ↓reduceIte]
            have s1 : (0 : ℝ) ≤ ∑ i : Fin k, ∑ j : Fin k,
                if decide (ε / 16 < |PAa.eval rA.2 (xs i) (ys j) - f (xs i) (ys j)|) = true
                then 1 else 0 :=
              Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
            have s2 : (0 : ℝ) ≤ ∑ i : Fin k, ∑ r : Fin k_inner,
                if decide (ε / 16 < |PAa.eval rA.2 (xs i) (bs r) - f (xs i) (bs r)|) = true
                then 1 else 0 :=
              Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
            have s3 : (0 : ℝ) ≤ ∑ j : Fin k, ∑ r : Fin k_inner,
                if decide (ε / 16 < |PBa.eval rB.2 (as r) (ys j) - f (as r) (ys j)|) = true
                then 1 else 0 :=
              Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
            linarith
        let den : ℝ := 40 * ((k : ℝ) ^ 2 + 2 * (k : ℝ) * (k_inner : ℝ))
        rw [finDist_expect_add, FinDist.expect_finset_sum, FinDist.expect_finset_sum] at hprob_sum
        simp_rw [FinDist.expect_finset_sum] at hprob_sum
        have hb1 : ∑ i : Fin k, ∑ j : Fin k, (unifTypeDist (Fin PAa.R)).expect (fun rA =>
            if decide (ε / 16 < |PAa.eval rA (xs i) (ys j) - f (xs i) (ys j)|) = true
            then (1 : ℝ) else 0) ≤ (k : ℝ) ^ 2 * (1 / den) := by
          calc _ ≤ ∑ _i : Fin k, ∑ _j : Fin k, (1 / den) :=
                Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hPAa (xs i) (ys j)
            _ = (k : ℝ) ^ 2 * (1 / den) := by simp [sq]; ring
        have hb2 : ∑ i : Fin k, ∑ r : Fin k_inner, (unifTypeDist (Fin PAa.R)).expect (fun rA =>
            if decide (ε / 16 < |PAa.eval rA (xs i) (bs r) - f (xs i) (bs r)|) = true
            then (1 : ℝ) else 0) ≤ (k : ℝ) * (k_inner : ℝ) * (1 / den) := by
          calc _ ≤ ∑ _i : Fin k, ∑ _r : Fin k_inner, (1 / den) :=
                Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun r _ => hPAa (xs i) (bs r)
            _ = (k : ℝ) * (k_inner : ℝ) * (1 / den) := by simp; ring
        have hb3 : ∑ j : Fin k, ∑ r : Fin k_inner, (unifTypeDist (Fin PBa.R)).expect (fun rB =>
            if decide (ε / 16 < |PBa.eval rB (as r) (ys j) - f (as r) (ys j)|) = true
            then (1 : ℝ) else 0) ≤ (k : ℝ) * (k_inner : ℝ) * (1 / den) := by
          calc _ ≤ ∑ _j : Fin k, ∑ _r : Fin k_inner, (1 / den) :=
                Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun r _ => hPBa (as r) (ys j)
            _ = (k : ℝ) * (k_inner : ℝ) * (1 / den) := by simp; ring
        have hsum_eq : (k : ℝ) ^ 2 * (1 / den) + (k : ℝ) * (k_inner : ℝ) * (1 / den) +
            (k : ℝ) * (k_inner : ℝ) * (1 / den) = 1 / 40 := by
          dsimp only [den]
          have hk_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
          have hne : ((k : ℝ) ^ 2 + 2 * (k : ℝ) * (k_inner : ℝ)) ≠ 0 := by positivity
          field_simp [hne]; ring
        linarith

private theorem alg2_outer_cheb_le {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (f : X → Y → ℝ) (hf : ∀ x y, |f x y| ≤ 1) {ε : ℝ} (hε0 : 0 < ε)
    (p : FinDist X) (q : FinDist Y) {k M : Nat} (hk_pos : 1 ≤ k) (hM_pos : 0 < M)
    [Nonempty (Fin M)] (hk_ge : 80 / ε ≤ (k : ℝ)) :
    (unifTypeDist (Fin k → Fin M)).expect (fun u =>
      (unifTypeDist (Fin k → Fin M)).expect fun v =>
        alg2EOut f (p, q) k M hM_pos ε u v) ≤ 1 / 100 := by
  let pM := (unifFinDist M hM_pos).map (quantizeFinDist p M hM_pos)
  let qM := (unifFinDist M hM_pos).map (quantizeFinDist q M hM_pos)
  have hprod_eq : (unifTypeDist (Fin k → Fin M)).expect (fun u =>
      (unifTypeDist (Fin k → Fin M)).expect fun v =>
        alg2EOut f (p, q) k M hM_pos ε u v) =
      ((finDistIid k pM).prod (finDistIid k qM)).prob (fun xy =>
        decide (ε / 2 ≤ |gridDebiasEst pM qM f k xy.1 xy.2 - distEstTarget f pM qM|)) := by
    rw [unifTypeDist_fun_expect, finDistIid_congr_expect (unifTypeDist_fin_expect hM_pos) k]
    simp_rw [unifTypeDist_fun_expect, finDistIid_congr_expect (unifTypeDist_fin_expect hM_pos) k]
    let F_outer : (Fin k → X) → ℝ := fun xs =>
      (finDistIid k (unifFinDist M hM_pos)).expect fun v =>
        if ε / 2 ≤ |gridDebiasEst pM qM f k xs (fun j => quantizeFinDist q M hM_pos (v j)) -
            distEstTarget f pM qM| then (1 : ℝ) else 0
    have hstep1 : (finDistIid k (unifFinDist M hM_pos)).expect (fun u =>
        (finDistIid k (unifFinDist M hM_pos)).expect fun v =>
          alg2EOut f (p, q) k M hM_pos ε u v) =
        (finDistIid k (unifFinDist M hM_pos)).expect fun u =>
          F_outer (fun i => quantizeFinDist p M hM_pos (u i)) := by
      refine (finDistIid k (unifFinDist M hM_pos)).expect_congr fun u _ => ?_
      rfl
    rw [hstep1, ← finDistIid_map_expect (quantizeFinDist p M hM_pos) k (unifFinDist M hM_pos) F_outer]
    unfold FinDist.prob
    rw [FinDist.expect_prod]
    refine (finDistIid k pM).expect_congr fun xs _ => ?_
    let G_inner : (Fin k → Y) → ℝ := fun ys =>
      if ε / 2 ≤ |gridDebiasEst pM qM f k xs.2 ys - distEstTarget f pM qM| then (1 : ℝ) else 0
    have hstep2 : F_outer xs.2 = (finDistIid k qM).expect G_inner :=
      (finDistIid_map_expect (quantizeFinDist q M hM_pos) k (unifFinDist M hM_pos) G_inner).symm
    rw [hstep2]
    refine (finDistIid k qM).expect_congr fun ys _ => ?_
    dsimp only [G_inner]
    by_cases h : ε / 2 ≤ |gridDebiasEst pM qM f k xs.2 ys.2 - distEstTarget f pM qM| <;> simp [h]
  rw [hprod_eq]
  have h26 := lemma2_6_grid_estimator_variance pM qM f hf hk_pos
  have hch := finDist_chebyshev ((finDistIid k pM).prod (finDistIid k qM))
    (fun xy => gridDebiasEst pM qM f k xy.1 xy.2) (by positivity : 0 < ε / 2)
  rw [h26.1] at hch
  have hle100 : finVariance ((finDistIid k pM).prod (finDistIid k qM))
      (fun xy => gridDebiasEst pM qM f k xy.1 xy.2) / (ε / 2) ^ 2 ≤ 1 / 100 := by
    have hk_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    have hε2 : 0 < (ε / 2) ^ 2 := by positivity
    have hmul : 6400 ≤ (k : ℝ) ^ 2 * ε ^ 2 := by
      have h1 : 80 ≤ (k : ℝ) * ε := (div_le_iff₀ hε0).mp hk_ge
      nlinarith
    calc _ ≤ (16 / (k : ℝ) ^ 2) / (ε / 2) ^ 2 := div_le_div_of_nonneg_right h26.2 hε2.le
      _ = 64 / ((k : ℝ) ^ 2 * ε ^ 2) := by field_simp [hk_r.ne', hε0.ne']; ring
      _ ≤ 64 / 6400 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hmul
      _ = 1 / 100 := by norm_num
  exact le_trans hch hle100

private theorem alg2_bob_prob_le {X Y : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y]
    (f : X → Y → ℝ) (hf : ∀ x y, |f x y| ≤ 1) {ε : ℝ} (hε0 : 0 < ε)
    (PAa : PubOneWayAliceProto X Y ℝ) (PBa : PubOneWayBobProto X Y ℝ)
    (p0 p : FinDist X) (q0 q : FinDist Y)
    {k k_inner M b_scalar : Nat} (hk_pos : 1 ≤ k) (hkin_pos : 1 ≤ k_inner) (hM_pos : 0 < M)
    [Nonempty (Fin M)] [Nonempty (Fin PAa.R)] [Nonempty (Fin PBa.R)]
    (hround_b : ∀ u : ℝ, |decodeUnitIdx b_scalar (roundUnitIdx b_scalar u) - clampUnit u| ≤ ε / 80)
    (hk_ge : 80 / ε ≤ (k : ℝ))
    (hkin_ge : 2048 * Real.log (160 * (k : ℝ)) / ε ^ 2 ≤ (k_inner : ℝ))
    (hM_ge : 160 * ((Fintype.card X : ℝ) + Fintype.card Y) / ε ≤ (M : ℝ))
    (hPAa : ∀ x y, (unifTypeDist (Fin PAa.R)).expect
        (fun r => if decide (ε / 16 < |PAa.eval r x y - f x y|) = true then (1 : ℝ) else 0) ≤
      1 / (40 * ((k : ℝ) ^ 2 + 2 * (k : ℝ) * (k_inner : ℝ))))
    (hPBa : ∀ x y, (unifTypeDist (Fin PBa.R)).expect
        (fun r => if decide (ε / 16 < |PBa.eval r x y - f x y|) = true then (1 : ℝ) else 0) ≤
      1 / (40 * ((k : ℝ) ^ 2 + 2 * (k : ℝ) * (k_inner : ℝ))))
    (τ : ℝ) (hτ : 77 / 80 * ε ≤ τ) :
    ((unifTypeDist ((Fin k → Fin M) × (Fin k → Fin M) × (Fin k_inner → Fin M) ×
        (Fin k_inner → Fin M) × Fin PAa.R × Fin PBa.R)).map
      fun ⟨u, v, u_in, v_in, rA, rB⟩ =>
        alg2BobProto PAa PBa p0 q0 k k_inner M hM_pos b_scalar u v u_in v_in rA rB).prob
      (fun π => decide (τ < |π.eval p q - distEstTarget f p q|)) ≤ 1 / 10 := by
  let pM := (unifFinDist M hM_pos).map (quantizeFinDist p M hM_pos)
  let qM := (unifFinDist M hM_pos).map (quantizeFinDist q M hM_pos)
  have hquant : |distEstTarget f pM qM - distEstTarget f p q| ≤ ε / 80 := by
    have hq := quantizeFinDist_prod_err p q hM_pos f hf
    have hM_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    have hmul : 2 * ((Fintype.card X : ℝ) + Fintype.card Y) ≤ (ε / 80) * (M : ℝ) := by
      have h1 : 160 * ((Fintype.card X : ℝ) + Fintype.card Y) ≤ (M : ℝ) * ε :=
        (div_le_iff₀ hε0).mp hM_ge
      linarith
    exact le_trans hq ((div_le_iff₀ hM_r).mpr hmul)
  unfold FinDist.prob
  rw [FinDist.expect_map, ← unifTypeDist_prod_expect, FinDist.expect_prod]
  simp_rw [← unifTypeDist_prod_expect, FinDist.expect_prod]
  simp_rw [← unifTypeDist_prod_expect, FinDist.expect_prod]
  simp_rw [← unifTypeDist_prod_expect, FinDist.expect_prod]
  simp_rw [← unifTypeDist_prod_expect, FinDist.expect_prod]
  have hr_bd : ∀ (u v : Fin k → Fin M) (u_in v_in : Fin k_inner → Fin M),
      (unifTypeDist (Fin PAa.R)).expect (fun rA =>
        (unifTypeDist (Fin PBa.R)).expect fun rB =>
          if decide (τ < |(alg2BobProto PAa PBa p0 q0 k k_inner M hM_pos b_scalar
              u v u_in v_in rA rB).eval p q - distEstTarget f p q|) = true
          then (1 : ℝ) else 0) ≤
        alg2EOut f (p, q) k M hM_pos ε u v + alg2EUin f p q k k_inner M hM_pos ε v u_in +
        alg2EVin f p q k k_inner M hM_pos ε u v_in + 1 / 40 :=
    alg2_fixed_uv_prob_le f hf hε0 PAa PBa p0 p q0 q hk_pos hkin_pos hM_pos hround_b hquant hPAa hPBa
      τ hτ
  have h1 : ((unifTypeDist (Fin k → Fin M)).expect fun u =>
      (unifTypeDist (Fin k → Fin M)).expect fun v =>
        (unifTypeDist (Fin k_inner → Fin M)).expect fun u_in =>
          (unifTypeDist (Fin k_inner → Fin M)).expect fun v_in =>
            (unifTypeDist (Fin PAa.R)).expect fun rA =>
              (unifTypeDist (Fin PBa.R)).expect fun rB =>
                if decide (τ < |(alg2BobProto PAa PBa p0 q0 k k_inner M hM_pos b_scalar
                    u v u_in v_in rA rB).eval p q - distEstTarget f p q|) = true
                then (1 : ℝ) else 0) ≤
      ((unifTypeDist (Fin k → Fin M)).expect fun u =>
        (unifTypeDist (Fin k → Fin M)).expect fun v =>
          (unifTypeDist (Fin k_inner → Fin M)).expect fun u_in =>
            (unifTypeDist (Fin k_inner → Fin M)).expect fun v_in =>
              alg2EOut f (p, q) k M hM_pos ε u v + alg2EUin f p q k k_inner M hM_pos ε v u_in +
              alg2EVin f p q k k_inner M hM_pos ε u v_in + (1 / 40 : ℝ)) := by
    refine (unifTypeDist (Fin k → Fin M)).expect_le_expect fun u _ => ?_
    refine (unifTypeDist (Fin k → Fin M)).expect_le_expect fun v _ => ?_
    refine (unifTypeDist (Fin k_inner → Fin M)).expect_le_expect fun u_in _ => ?_
    refine (unifTypeDist (Fin k_inner → Fin M)).expect_le_expect fun v_in _ => ?_
    exact hr_bd u.2 v.2 u_in.2 v_in.2
  have heq_in : ∀ (u v : Fin k → Fin M),
      ((unifTypeDist (Fin k_inner → Fin M)).expect fun u_in =>
        (unifTypeDist (Fin k_inner → Fin M)).expect fun v_in =>
          alg2EOut f (p, q) k M hM_pos ε u v + alg2EUin f p q k k_inner M hM_pos ε v u_in +
          alg2EVin f p q k k_inner M hM_pos ε u v_in + (1 / 40 : ℝ)) =
      alg2EOut f (p, q) k M hM_pos ε u v +
        (unifTypeDist (Fin k_inner → Fin M)).expect (alg2EUin f p q k k_inner M hM_pos ε v) +
        (unifTypeDist (Fin k_inner → Fin M)).expect (alg2EVin f p q k k_inner M hM_pos ε u) +
        1 / 40 := fun u v => by
    have hi_v : ∀ u_in : Fin k_inner → Fin M,
        ((unifTypeDist (Fin k_inner → Fin M)).expect fun v_in =>
          alg2EOut f (p, q) k M hM_pos ε u v + alg2EUin f p q k k_inner M hM_pos ε v u_in +
          alg2EVin f p q k k_inner M hM_pos ε u v_in + (1 / 40 : ℝ)) =
        alg2EOut f (p, q) k M hM_pos ε u v + alg2EUin f p q k k_inner M hM_pos ε v u_in +
          ((unifTypeDist (Fin k_inner → Fin M)).expect (alg2EVin f p q k k_inner M hM_pos ε u) +
            1 / 40) := fun u_in => by
      rw [finDist_expect_add, finDist_expect_add,
        (unifTypeDist (Fin k_inner → Fin M)).expect_const,
        (unifTypeDist (Fin k_inner → Fin M)).expect_const, add_assoc]
    have hcon_u : ((unifTypeDist (Fin k_inner → Fin M)).expect fun u_in =>
        (unifTypeDist (Fin k_inner → Fin M)).expect fun v_in =>
          alg2EOut f (p, q) k M hM_pos ε u v + alg2EUin f p q k k_inner M hM_pos ε v u_in +
          alg2EVin f p q k k_inner M hM_pos ε u v_in + (1 / 40 : ℝ)) =
        ((unifTypeDist (Fin k_inner → Fin M)).expect fun u_in =>
          (alg2EOut f (p, q) k M hM_pos ε u v + alg2EUin f p q k k_inner M hM_pos ε v u_in) +
            ((unifTypeDist (Fin k_inner → Fin M)).expect (alg2EVin f p q k k_inner M hM_pos ε u) +
              1 / 40)) :=
      (unifTypeDist (Fin k_inner → Fin M)).expect_congr fun u_in _ => hi_v u_in.2
    rw [hcon_u, finDist_expect_add, (unifTypeDist (Fin k_inner → Fin M)).expect_const,
      finDist_expect_add, (unifTypeDist (Fin k_inner → Fin M)).expect_const]
    ring
  have heq_v : ∀ u : Fin k → Fin M,
      ((unifTypeDist (Fin k → Fin M)).expect fun v =>
        alg2EOut f (p, q) k M hM_pos ε u v +
          (unifTypeDist (Fin k_inner → Fin M)).expect (alg2EUin f p q k k_inner M hM_pos ε v) +
          (unifTypeDist (Fin k_inner → Fin M)).expect (alg2EVin f p q k k_inner M hM_pos ε u) +
          1 / 40) =
      ((unifTypeDist (Fin k → Fin M)).expect fun v => alg2EOut f (p, q) k M hM_pos ε u v) +
        ((unifTypeDist (Fin k → Fin M)).expect fun v =>
          (unifTypeDist (Fin k_inner → Fin M)).expect (alg2EUin f p q k k_inner M hM_pos ε v)) +
        ((unifTypeDist (Fin k_inner → Fin M)).expect (alg2EVin f p q k k_inner M hM_pos ε u) +
          1 / 40) := fun u => by
    rw [finDist_expect_add, finDist_expect_add, (unifTypeDist (Fin k → Fin M)).expect_const,
      finDist_expect_add, (unifTypeDist (Fin k → Fin M)).expect_const]
    ring
  have heq_all : ((unifTypeDist (Fin k → Fin M)).expect fun u =>
      (unifTypeDist (Fin k → Fin M)).expect fun v =>
        (unifTypeDist (Fin k_inner → Fin M)).expect fun u_in =>
          (unifTypeDist (Fin k_inner → Fin M)).expect fun v_in =>
            alg2EOut f (p, q) k M hM_pos ε u v + alg2EUin f p q k k_inner M hM_pos ε v u_in +
            alg2EVin f p q k k_inner M hM_pos ε u v_in + (1 / 40 : ℝ)) =
      (unifTypeDist (Fin k → Fin M)).expect (fun u =>
        (unifTypeDist (Fin k → Fin M)).expect fun v => alg2EOut f (p, q) k M hM_pos ε u v) +
      (unifTypeDist (Fin k → Fin M)).expect (fun v =>
        (unifTypeDist (Fin k_inner → Fin M)).expect (alg2EUin f p q k k_inner M hM_pos ε v)) +
      (unifTypeDist (Fin k → Fin M)).expect (fun u =>
        (unifTypeDist (Fin k_inner → Fin M)).expect (alg2EVin f p q k k_inner M hM_pos ε u)) +
      1 / 40 := by
    have hcon1 : ((unifTypeDist (Fin k → Fin M)).expect fun u =>
        (unifTypeDist (Fin k → Fin M)).expect fun v =>
          (unifTypeDist (Fin k_inner → Fin M)).expect fun u_in =>
            (unifTypeDist (Fin k_inner → Fin M)).expect fun v_in =>
              alg2EOut f (p, q) k M hM_pos ε u v + alg2EUin f p q k k_inner M hM_pos ε v u_in +
              alg2EVin f p q k k_inner M hM_pos ε u v_in + (1 / 40 : ℝ)) =
        (unifTypeDist (Fin k → Fin M)).expect fun u =>
          ((unifTypeDist (Fin k → Fin M)).expect fun v => alg2EOut f (p, q) k M hM_pos ε u v) +
          ((unifTypeDist (Fin k → Fin M)).expect fun v =>
            (unifTypeDist (Fin k_inner → Fin M)).expect (alg2EUin f p q k k_inner M hM_pos ε v)) +
          ((unifTypeDist (Fin k_inner → Fin M)).expect (alg2EVin f p q k k_inner M hM_pos ε u) +
            1 / 40) :=
      (unifTypeDist (Fin k → Fin M)).expect_congr fun u _ =>
        ((unifTypeDist (Fin k → Fin M)).expect_congr fun v _ => heq_in u.2 v.2).trans (heq_v u.2)
    rw [hcon1, finDist_expect_add, finDist_expect_add, finDist_expect_add,
      (unifTypeDist (Fin k → Fin M)).expect_const,
      (unifTypeDist (Fin k → Fin M)).expect_const]
    ring
  have hout_cheb := alg2_outer_cheb_le f hf hε0 p q hk_pos hM_pos hk_ge
  have huin_bd : (unifTypeDist (Fin k → Fin M)).expect (fun v =>
      (unifTypeDist (Fin k_inner → Fin M)).expect (alg2EUin f p q k k_inner M hM_pos ε v)) ≤
      1 / 80 := by
    have hpt : ∀ v : Fin k → Fin M,
        (unifTypeDist (Fin k_inner → Fin M)).expect (alg2EUin f p q k k_inner M hM_pos ε v) ≤
        1 / 80 := fun v => by
      have hprob_eq : (unifTypeDist (Fin k_inner → Fin M)).expect
          (alg2EUin f p q k k_inner M hM_pos ε v) =
          (unifTypeDist (Fin k_inner → Fin M)).prob (fun u_in =>
            (List.finRange k).any fun j => decide (ε / 16 ≤
              |(∑ r : Fin k_inner, f (quantizeFinDist p M hM_pos (u_in r))
                  (quantizeFinDist q M hM_pos (v j))) / (k_inner : ℝ) -
                pM.expect (fun a => f a (quantizeFinDist q M hM_pos (v j)))|)) := by
        unfold alg2EUin FinDist.prob
        dsimp only [pM]
      rw [hprob_eq]
      have hun := finDist_prob_exists_le (unifTypeDist (Fin k_inner → Fin M)) k fun j u_in =>
        decide (ε / 16 ≤ |(∑ r : Fin k_inner, f (quantizeFinDist p M hM_pos (u_in r))
            (quantizeFinDist q M hM_pos (v j))) / (k_inner : ℝ) -
          pM.expect (fun a => f a (quantizeFinDist q M hM_pos (v j)))|)
      have hj_bd : ∀ j : Fin k, (unifTypeDist (Fin k_inner → Fin M)).prob (fun u_in =>
          decide (ε / 16 ≤ |(∑ r : Fin k_inner, f (quantizeFinDist p M hM_pos (u_in r))
              (quantizeFinDist q M hM_pos (v j))) / (k_inner : ℝ) -
            pM.expect (fun a => f a (quantizeFinDist q M hM_pos (v j)))|)) ≤ 1 / (80 * (k : ℝ)) :=
        fun j => iid_quant_hoeffding_le p (fun a => f a (quantizeFinDist q M hM_pos (v j)))
          (fun a => hf a _) hε0 hkin_pos hk_pos hM_pos hkin_ge
      calc _ ≤ ∑ _j : Fin k, (1 / (80 * (k : ℝ))) := le_trans hun (Finset.sum_le_sum fun j _ => hj_bd j)
        _ = 1 / 80 := by
            have hk_r : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk_pos).ne'
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hk_r]
    calc _ ≤ (unifTypeDist (Fin k → Fin M)).expect (fun _ => 1 / 80) :=
          (unifTypeDist (Fin k → Fin M)).expect_le_expect fun v _ => hpt v.2
      _ = 1 / 80 := (unifTypeDist (Fin k → Fin M)).expect_const _
  have hvin_bd : (unifTypeDist (Fin k → Fin M)).expect (fun u =>
      (unifTypeDist (Fin k_inner → Fin M)).expect (alg2EVin f p q k k_inner M hM_pos ε u)) ≤
      1 / 80 := by
    have hpt : ∀ u : Fin k → Fin M,
        (unifTypeDist (Fin k_inner → Fin M)).expect (alg2EVin f p q k k_inner M hM_pos ε u) ≤
        1 / 80 := fun u => by
      have hprob_eq : (unifTypeDist (Fin k_inner → Fin M)).expect
          (alg2EVin f p q k k_inner M hM_pos ε u) =
          (unifTypeDist (Fin k_inner → Fin M)).prob (fun v_in =>
            (List.finRange k).any fun i => decide (ε / 16 ≤
              |(∑ r : Fin k_inner, f (quantizeFinDist p M hM_pos (u i))
                  (quantizeFinDist q M hM_pos (v_in r))) / (k_inner : ℝ) -
                qM.expect (fun b => f (quantizeFinDist p M hM_pos (u i)) b)|)) := by
        unfold alg2EVin FinDist.prob
        dsimp only [qM]
      rw [hprob_eq]
      have hun := finDist_prob_exists_le (unifTypeDist (Fin k_inner → Fin M)) k fun i v_in =>
        decide (ε / 16 ≤ |(∑ r : Fin k_inner, f (quantizeFinDist p M hM_pos (u i))
            (quantizeFinDist q M hM_pos (v_in r))) / (k_inner : ℝ) -
          qM.expect (fun b => f (quantizeFinDist p M hM_pos (u i)) b)|)
      have hi_bd : ∀ i : Fin k, (unifTypeDist (Fin k_inner → Fin M)).prob (fun v_in =>
          decide (ε / 16 ≤ |(∑ r : Fin k_inner, f (quantizeFinDist p M hM_pos (u i))
              (quantizeFinDist q M hM_pos (v_in r))) / (k_inner : ℝ) -
            qM.expect (fun b => f (quantizeFinDist p M hM_pos (u i)) b)|)) ≤ 1 / (80 * (k : ℝ)) :=
        fun i => iid_quant_hoeffding_le q (fun b => f (quantizeFinDist p M hM_pos (u i)) b)
          (fun b => hf _ b) hε0 hkin_pos hk_pos hM_pos hkin_ge
      calc _ ≤ ∑ _i : Fin k, (1 / (80 * (k : ℝ))) := le_trans hun (Finset.sum_le_sum fun i _ => hi_bd i)
        _ = 1 / 80 := by
            have hk_r : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk_pos).ne'
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hk_r]
    calc _ ≤ (unifTypeDist (Fin k → Fin M)).expect (fun _ => 1 / 80) :=
          (unifTypeDist (Fin k → Fin M)).expect_le_expect fun u _ => hpt u.2
      _ = 1 / 80 := (unifTypeDist (Fin k → Fin M)).expect_const _
  linarith [h1.trans_eq heq_all, hout_cheb, huin_bd, hvin_bd]

private theorem thm2_2_core {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (f : X → Y → ℝ) (hf : ∀ x y, |f x y| ≤ 1) {ε : ℝ} (hε0 : 0 < ε)
    {cA cB k k_inner s_alg2 b_scalar : Nat}
    (PA : PubOneWayAliceProto X Y ℝ) (PB : PubOneWayBobProto X Y ℝ)
    (hcA : PA.cost ≤ cA) (hcB : PB.cost ≤ cB)
    (hPA : ∀ x y, 3 * countFin (fun r => decide (ε / 16 < |PA.eval r x y - f x y|)) ≤ PA.R)
    (hPB : ∀ x y, 3 * countFin (fun r => decide (ε / 16 < |PB.eval r x y - f x y|)) ≤ PB.R)
    (hk_pos : 1 ≤ k) (hkin_pos : 1 ≤ k_inner) (hs_pos : 1 ≤ s_alg2)
    (hk_ge : 80 / ε ≤ (k : ℝ))
    (hkin_ge : 2048 * Real.log (160 * (k : ℝ)) / ε ^ 2 ≤ (k_inner : ℝ))
    (hs_pow : 40 * (k ^ 2 + 2 * k * k_inner) ≤ 2 ^ s_alg2)
    (hb_round : ∀ u : ℝ, |decodeUnitIdx b_scalar (roundUnitIdx b_scalar u) - clampUnit u| ≤ ε / 80)
    (hb_rd : ∀ (P : BobOutDetProto (FinDist X) (FinDist Y) (Nat × (Fin k → Nat)) ℝ)
      (p : FinDist X) (q : FinDist Y),
      |(P.toDetCommRounded b_scalar).eval p q - clampUnit (P.eval p q)| ≤ ε / 80) :
    (∀ (_p0 : FinDist X) (_q0 : FinDist Y),
      ∃ P : FinDist (BobOutDetProto (FinDist X) (FinDist Y) (Nat × (Fin k → Nat)) ℝ),
        (∀ e ∈ P.entries, e.2.ccCost ≤ k * (12 * s_alg2 * (cA + cB)) + b_scalar) ∧
        ∀ p q, P.prob (fun π => decide (ε < |π.eval p q - distEstTarget f p q|)) ≤ 1 / 10) ∧
    HasRandEEBound f ε (1 / 8) (k * (12 * s_alg2 * (cA + cB)) + 2 * b_scalar) := by
  let PAa := amplifyOneWayAlice PA s_alg2 hs_pos
  let PBa := amplifyOneWayBob PB s_alg2 hs_pos
  let M := Nat.ceil (160 * ((Fintype.card X : ℝ) + Fintype.card Y) / ε) + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have hM_ge : 160 * ((Fintype.card X : ℝ) + Fintype.card Y) / ε ≤ (M : ℝ) := by
    have hc : 160 * ((Fintype.card X : ℝ) + Fintype.card Y) / ε ≤
        (Nat.ceil (160 * ((Fintype.card X : ℝ) + Fintype.card Y) / ε) : ℝ) := Nat.le_ceil _
    rw [show (M : ℝ) = (Nat.ceil (160 * ((Fintype.card X : ℝ) + Fintype.card Y) / ε) : ℝ) + 1 by
      simp [M]]
    linarith
  have : Nonempty (Fin M) := ⟨⟨0, hM_pos⟩⟩
  have : Nonempty (Fin PAa.R) := ⟨⟨0, PAa.hR⟩⟩
  have : Nonempty (Fin PBa.R) := ⟨⟨0, PBa.hR⟩⟩
  have hk_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hkin_r : (0 : ℝ) < (k_inner : ℝ) := Nat.cast_pos.mpr hkin_pos
  have hden_pos : (0 : ℝ) < 40 * ((k : ℝ) ^ 2 + 2 * (k : ℝ) * (k_inner : ℝ)) := by positivity
  have hs_pow_r : 40 * ((k : ℝ) ^ 2 + 2 * (k : ℝ) * (k_inner : ℝ)) ≤ (2 : ℝ) ^ s_alg2 := by
    exact_mod_cast hs_pow
  have hPAa : ∀ x y, (unifTypeDist (Fin PAa.R)).expect
      (fun r => if decide (ε / 16 < |PAa.eval r x y - f x y|) = true then (1 : ℝ) else 0) ≤
      1 / (40 * ((k : ℝ) ^ 2 + 2 * (k : ℝ) * (k_inner : ℝ))) := fun x y =>
    expect_amp_count_le PAa.hR hden_pos
      (amplifyOneWayAlice_err PA f hPA s_alg2 hs_pos x y) hs_pow_r
  have hPBa : ∀ x y, (unifTypeDist (Fin PBa.R)).expect
      (fun r => if decide (ε / 16 < |PBa.eval r x y - f x y|) = true then (1 : ℝ) else 0) ≤
      1 / (40 * ((k : ℝ) ^ 2 + 2 * (k : ℝ) * (k_inner : ℝ))) := fun x y =>
    expect_amp_count_le PBa.hR hden_pos
      (amplifyOneWayBob_err PB f hPB s_alg2 hs_pos x y) hs_pow_r
  let Seed := (Fin k → Fin M) × (Fin k → Fin M) × (Fin k_inner → Fin M) ×
    (Fin k_inner → Fin M) × Fin PAa.R × Fin PBa.R
  have hbob : ∀ (p0 : FinDist X) (q0 : FinDist Y),
      ∃ P : FinDist (BobOutDetProto (FinDist X) (FinDist Y) (Nat × (Fin k → Nat)) ℝ),
        (∀ e ∈ P.entries, e.2.ccCost ≤ k * (12 * s_alg2 * (cA + cB)) + b_scalar) ∧
        ∀ τ : ℝ, 77 / 80 * ε ≤ τ →
          ∀ p q, P.prob (fun π => decide (τ < |π.eval p q - distEstTarget f p q|)) ≤ 1 / 10 := by
    intro p0 q0
    let protoOf : Seed → BobOutDetProto (FinDist X) (FinDist Y) (Nat × (Fin k → Nat)) ℝ :=
      fun ⟨u, v, u_in, v_in, rA, rB⟩ =>
        alg2BobProto PAa PBa p0 q0 k k_inner M hM_pos b_scalar u v u_in v_in rA rB
    refine ⟨(unifTypeDist Seed).map protoOf, fun e he => ?_, fun τ hτ p q => ?_⟩
    · obtain ⟨e₀, _, rfl⟩ := List.mem_map.mp he
      rcases e₀.2 with ⟨u, v, u_in, v_in, rA, rB⟩
      have hc := alg2BobProto_ccCost_le PAa PBa p0 q0 k k_inner M hM_pos b_scalar
        u v u_in v_in rA rB
      have hPA_c : PAa.cost ≤ 12 * s_alg2 * cA := Nat.mul_le_mul_left _ hcA
      have hPB_c : PBa.cost ≤ 12 * s_alg2 * cB := Nat.mul_le_mul_left _ hcB
      rw [show k * (12 * s_alg2 * (cA + cB)) + b_scalar =
          k * (12 * s_alg2 * cB) + b_scalar + k * (12 * s_alg2 * cA) by ring]
      exact le_trans hc (Nat.add_le_add
        (Nat.add_le_add (Nat.mul_le_mul_left k hPB_c) (le_refl _))
        (Nat.mul_le_mul_left k hPA_c))
    · exact alg2_bob_prob_le f hf hε0 PAa PBa p0 p q0 q hk_pos hkin_pos hM_pos
        hb_round hk_ge hkin_ge hM_ge hPAa hPBa τ hτ
  refine ⟨fun p0 q0 => let ⟨P, hc, hp⟩ := hbob p0 q0; ⟨P, hc, hp ε (by linarith [hε0])⟩, ?_⟩
  obtain ⟨P, hcP, hpP⟩ := hbob (FinDist.pure (Classical.arbitrary X))
    (FinDist.pure (Classical.arbitrary Y))
  refine ⟨P.map fun π => detMapOut (fun z => 3 * z)
      (BobOutDetProto.toDetCommRounded
        { tree := π.tree, out := fun lf q => π.out lf q / 3 } b_scalar),
    ?_, fun p q => ?_⟩
  · refine RandCommProtocol.cost_le_of_all _ _ fun e he => ?_
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    rw [detMapOut_ccCost]
    have hc1 := BobOutDetProto.toDetCommRounded_ccCost_le
      { tree := e₀.2.tree, out := fun lf q => e₀.2.out lf q / 3 } b_scalar
    have hc2 := hcP e₀ he₀
    dsimp only [BobOutDetProto.ccCost] at hc1 hc2
    exact le_trans hc1 (le_trans (Nat.add_le_add_right hc2 b_scalar) (by rw [Nat.add_assoc, ← Nat.two_mul]))
  · unfold FinDist.prob; rw [FinDist.expect_map]
    refine le_trans (le_trans ?_ (hpP (77 / 80 * ε) (le_refl _) p q)) (by norm_num)
    unfold FinDist.prob
    refine P.expect_le_expect fun e _ => ?_
    by_cases hgt : decide (ε < |(detMapOut (fun z => 3 * z) (BobOutDetProto.toDetCommRounded
        { tree := e.2.tree, out := fun lf q => e.2.out lf q / 3 } b_scalar)).eval p q -
        distEstTarget f p q|) = true
    · simp only [hgt, ↓reduceIte]
      have hgt' : ε < |3 * (BobOutDetProto.toDetCommRounded
          { tree := e.2.tree, out := fun lf q => e.2.out lf q / 3 } b_scalar).eval p q -
          distEstTarget f p q| := by
        simpa [detMapOut_eval] using of_decide_eq_true hgt
      let P3 : BobOutDetProto (FinDist X) (FinDist Y) (Nat × (Fin k → Nat)) ℝ :=
        { tree := e.2.tree, out := fun lf q => e.2.out lf q / 3 }
      have herr_rd := hb_rd P3 p q
      have hmu_bd : |distEstTarget f p q / 3| ≤ 1 := by
        have := abs_distEstTarget_le_one f hf p q
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        linarith
      have hclamp := abs_clampUnit_sub_le hmu_bd (P3.eval p q)
      have h3 : |3 * (P3.toDetCommRounded b_scalar).eval p q - distEstTarget f p q| ≤
          3 * (ε / 80) + |e.2.eval p q - distEstTarget f p q| := by
        have heq1 : 3 * (P3.toDetCommRounded b_scalar).eval p q - distEstTarget f p q =
            3 * ((P3.toDetCommRounded b_scalar).eval p q - clampUnit (P3.eval p q)) +
            3 * (clampUnit (P3.eval p q) - distEstTarget f p q / 3) := by ring
        have heq2 : 3 * (P3.eval p q - distEstTarget f p q / 3) =
            e.2.eval p q - distEstTarget f p q := by dsimp only [P3, BobOutDetProto.eval]; ring
        have htri := abs_add_le
          (3 * ((P3.toDetCommRounded b_scalar).eval p q - clampUnit (P3.eval p q)))
          (3 * (clampUnit (P3.eval p q) - distEstTarget f p q / 3))
        have hmul1 : |3 * ((P3.toDetCommRounded b_scalar).eval p q - clampUnit (P3.eval p q))| ≤
            3 * (ε / 80) := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
          exact mul_le_mul_of_nonneg_left herr_rd (by norm_num)
        have hmul2 : |3 * (clampUnit (P3.eval p q) - distEstTarget f p q / 3)| ≤
            |e.2.eval p q - distEstTarget f p q| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
          calc 3 * |clampUnit (P3.eval p q) - distEstTarget f p q / 3|
              ≤ 3 * |P3.eval p q - distEstTarget f p q / 3| :=
                mul_le_mul_of_nonneg_left hclamp (by norm_num)
            _ = |3 * (P3.eval p q - distEstTarget f p q / 3)| := by
                rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
            _ = |e.2.eval p q - distEstTarget f p q| := by rw [heq2]
        rw [heq1]
        linarith [htri, hmul1, hmul2]
      have hgt77 : 77 / 80 * ε < |e.2.eval p q - distEstTarget f p q| := by linarith
      simp [hgt77]
    · simp only [hgt, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> norm_num

/-- **Algorithm 2 / Theorem 2.2 (`thm2_2_debiasing_ub`, `GMRSW25` §2.1, `[GMRSW25-E6/E7]`):**
Given `f : X → Y → [-1, 1]` and `ε/16`-accurate `1/3`-error one-way protocols `P_A` (cost `≤ c_A`)
and `P_B` (cost `≤ c_B`), Algorithm 2 solves `EE_{f,ε}` with error probability `≤ 1 / 10` (`≤ 1 / 8`)
using `k * (12 * s_alg2 * (c_A + c_B)) + 2 * ⌈log₂(80 / ε)⌉` bits (`k * (12 * s_alg2 * (c_A + c_B))
+ ⌈log₂(80 / ε)⌉` in `BobOutDetProto`), where `k = ⌈80 / ε⌉ + 1`, `k_inner = ⌈2048 ln(160k)/ε^2⌉ + 1`,
and `s_alg2 = ⌈log₂(40 (k^2 + 2 k k_inner))⌉ + 1` (`O~(R^{ow}(f) / ε + log(1/ε))`, strictly positive
even when `R^{ow}(f) = 0`). -/
theorem thm2_2_debiasing_ub {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (f : X → Y → ℝ) (hf : ∀ x y, |f x y| ≤ 1) {ε : ℝ} (hε0 : 0 < ε) (_hε1 : ε ≤ 1)
    {cA cB : Nat} (PA : PubOneWayAliceProto X Y ℝ) (PB : PubOneWayBobProto X Y ℝ)
    (hcA : PA.cost ≤ cA) (hcB : PB.cost ≤ cB)
    (hPA : ∀ x y, 3 * countFin (fun r => decide (ε / 16 < |PA.eval r x y - f x y|)) ≤ PA.R)
    (hPB : ∀ x y, 3 * countFin (fun r => decide (ε / 16 < |PB.eval r x y - f x y|)) ≤ PB.R) :
    let k := Nat.ceil (80 / ε) + 1
    let k_inner := Nat.ceil (2048 * Real.log (160 * (k : ℝ)) / ε ^ 2) + 1
    let s_alg2 := Nat.clog 2 (40 * (k ^ 2 + 2 * k * k_inner)) + 1
    let b_scalar := Nat.clog 2 (Nat.ceil (80 / ε))
    (∀ (_p0 : FinDist X) (_q0 : FinDist Y),
      ∃ P : FinDist (BobOutDetProto (FinDist X) (FinDist Y) (Nat × (Fin k → Nat)) ℝ),
        (∀ e ∈ P.entries, e.2.ccCost ≤ k * (12 * s_alg2 * (cA + cB)) + b_scalar) ∧
        ∀ p q, P.prob (fun π => decide (ε < |π.eval p q - distEstTarget f p q|)) ≤ 1 / 10) ∧
    HasRandEEBound f ε (1 / 8) (k * (12 * s_alg2 * (cA + cB)) + 2 * b_scalar) := by
  intro k k_inner s_alg2 b_scalar
  have hk_pos : 1 ≤ k := Nat.le_add_left 1 _
  have hkin_pos : 1 ≤ k_inner := Nat.le_add_left 1 _
  have hk_ge : 80 / ε ≤ (k : ℝ) := by
    have hc : 80 / ε ≤ (Nat.ceil (80 / ε) : ℝ) := Nat.le_ceil _
    rw [show (k : ℝ) = (Nat.ceil (80 / ε) : ℝ) + 1 by simp [k]]
    linarith
  have hkin_ge : 2048 * Real.log (160 * (k : ℝ)) / ε ^ 2 ≤ (k_inner : ℝ) := by
    have hc : 2048 * Real.log (160 * (k : ℝ)) / ε ^ 2 ≤
        (Nat.ceil (2048 * Real.log (160 * (k : ℝ)) / ε ^ 2) : ℝ) := Nat.le_ceil _
    rw [show (k_inner : ℝ) =
        (Nat.ceil (2048 * Real.log (160 * (k : ℝ)) / ε ^ 2) : ℝ) + 1 by simp [k_inner]]
    linarith
  have hs_pos : 1 ≤ s_alg2 := Nat.le_add_left 1 _
  have hs_pow : 40 * (k ^ 2 + 2 * k * k_inner) ≤ 2 ^ s_alg2 :=
    le_trans (Nat.le_pow_clog (by decide) _) (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  exact thm2_2_core f hf hε0 PA PB hcA hcB hPA hPB hk_pos hkin_pos hs_pos hk_ge hkin_ge hs_pow
    (fun u => roundUnit_err hε0 u) (fun P p q => BobOutDetProto.toDetCommRounded_eval_err P hε0 p q)

end Alg2Debiasing

/-! ## Section 3: Deterministic One-Way Debiasing & Hypercube `Corollary 2.7` -/

section DetOneWayAndCor27

-- Standalone deterministic-one-way Algorithm 2 protocol (`0` amplification, `0` inner sampling error).
private noncomputable def detOneWayBobProto {X Y : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y]
    (msgA : X → Nat) (cA : Nat) (decA : Nat → Y → ℝ)
    (msgB : Y → Nat) (cB : Nat) (decB : Nat → X → ℝ)
    (k M : Nat) (hM_pos : 0 < M) (b_scalar : Nat)
    (u v : Fin k → Fin M) :
    BobOutDetProto (FinDist X) (FinDist Y) (Nat × (Fin k → Nat)) ℝ where
  tree := encodeFinBitsVecBob k (fun j q' => msgB (quantizeFinDist q' M hM_pos (v j)) % 2 ^ cB)
      cB fun mBs =>
    encodeFinBits (fun p' =>
        let aBar := (∑ j : Fin k, p'.expect fun a => decB (mBs j % 2 ^ cB) a) / (k : ℝ)
        roundUnitIdx b_scalar aBar)
      b_scalar fun sA =>
        encodeFinBitsVec k (fun i p' => msgA (quantizeFinDist p' M hM_pos (u i)) % 2 ^ cA)
          cA fun mAs =>
          .leaf (sA, mAs)
  out := fun lf q' =>
    let sA := decodeUnitIdx b_scalar (lf.1 % 2 ^ b_scalar)
    let bBar := (∑ i : Fin k, q'.expect fun b => decA (lf.2 i % 2 ^ cA) b) / (k : ℝ)
    let fBar := (∑ i : Fin k, ∑ j : Fin k,
      decA (lf.2 i % 2 ^ cA) (quantizeFinDist q' M hM_pos (v j))) / ((k : ℝ) ^ 2)
    sA + bBar - fBar

private theorem detOneWayBobProto_ccCost_le {X Y : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y]
    (msgA : X → Nat) (cA : Nat) (decA : Nat → Y → ℝ)
    (msgB : Y → Nat) (cB : Nat) (decB : Nat → X → ℝ)
    (k M : Nat) (hM_pos : 0 < M) (b_scalar : Nat) (u v : Fin k → Fin M) :
    (detOneWayBobProto msgA cA decA msgB cB decB k M hM_pos b_scalar u v).ccCost ≤
      k * (cA + cB) + b_scalar := by
  unfold BobOutDetProto.ccCost detOneWayBobProto
  dsimp only
  rw [show k * (cA + cB) + b_scalar = k * cB + (b_scalar + k * cA) by ring]
  refine encodeFinBitsVecBob_ccCost_le k _ cB _ (b_scalar + k * cA) fun _ => ?_
  refine encodeFinBits_ccCost_le _ b_scalar _ (k * cA) fun _ => ?_
  exact encodeFinBitsVec_ccCost_le k _ cA _ 0 fun _ => Nat.le_refl 0

private theorem detOneWayBobProto_eval {X Y : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y]
    (f : X → Y → ℝ)
    (msgA : X → Nat) (cA : Nat) (decA : Nat → Y → ℝ)
    (hdecA : ∀ x y, decA (msgA x % 2 ^ cA) y = f x y)
    (msgB : Y → Nat) (cB : Nat) (decB : Nat → X → ℝ)
    (hdecB : ∀ x y, decB (msgB y % 2 ^ cB) x = f x y)
    (k M : Nat) (hM_pos : 0 < M) (b_scalar : Nat)
    (u v : Fin k → Fin M) (p : FinDist X) (q : FinDist Y) :
    (detOneWayBobProto msgA cA decA msgB cB decB k M hM_pos b_scalar u v).eval p q =
      decodeUnitIdx b_scalar (roundUnitIdx b_scalar
        ((∑ j : Fin k, p.expect fun a => f a (quantizeFinDist q M hM_pos (v j))) / (k : ℝ))) +
      (∑ i : Fin k, q.expect fun b => f (quantizeFinDist p M hM_pos (u i)) b) / (k : ℝ) -
      (∑ i : Fin k, ∑ j : Fin k, f (quantizeFinDist p M hM_pos (u i))
        (quantizeFinDist q M hM_pos (v j))) / ((k : ℝ) ^ 2) := by
  unfold BobOutDetProto.eval detOneWayBobProto
  dsimp only
  have hmB : ∀ j : Fin k, msgB (quantizeFinDist q M hM_pos (v j)) % 2 ^ cB < 2 ^ cB :=
    fun _ => Nat.mod_lt _ (Nat.pow_pos (by decide))
  rw [encodeFinBitsVecBob_eval k _ cB _ p q hmB]
  have hmS := roundUnitIdx_lt b_scalar ((∑ j : Fin k, p.expect fun a =>
    decB (msgB (quantizeFinDist q M hM_pos (v j)) % 2 ^ cB % 2 ^ cB) a) / (k : ℝ))
  rw [encodeFinBits_eval _ b_scalar _ p q hmS]
  have hmA : ∀ i : Fin k, msgA (quantizeFinDist p M hM_pos (u i)) % 2 ^ cA < 2 ^ cA :=
    fun _ => Nat.mod_lt _ (Nat.pow_pos (by decide))
  rw [encodeFinBitsVec_eval k _ cA _ p q hmA, DetCommProtocol.eval]
  dsimp only
  have hmB_eq : ∀ j : Fin k, ∀ a : X,
      decB (msgB (quantizeFinDist q M hM_pos (v j)) % 2 ^ cB % 2 ^ cB) a =
      f a (quantizeFinDist q M hM_pos (v j)) := fun j a => by
    rw [Nat.mod_eq_of_lt (hmB j)]
    exact hdecB a _
  have hmA_eq : ∀ i : Fin k, ∀ b : Y,
      decA (msgA (quantizeFinDist p M hM_pos (u i)) % 2 ^ cA % 2 ^ cA) b =
      f (quantizeFinDist p M hM_pos (u i)) b := fun i b => by
    rw [Nat.mod_eq_of_lt (hmA i)]
    exact hdecA _ b
  simp_rw [Nat.mod_eq_of_lt hmS, hmB_eq, hmA_eq]

private theorem det_one_way_prob_le {X Y : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y]
    (f : X → Y → ℝ) (hf : ∀ x y, |f x y| ≤ 1) {ε : ℝ} (hε0 : 0 < ε)
    (msgA : X → Nat) (cA : Nat) (decA : Nat → Y → ℝ)
    (hdecA : ∀ x y, decA (msgA x % 2 ^ cA) y = f x y)
    (msgB : Y → Nat) (cB : Nat) (decB : Nat → X → ℝ)
    (hdecB : ∀ x y, decB (msgB y % 2 ^ cB) x = f x y)
    (p : FinDist X) (q : FinDist Y)
    {k M b_scalar : Nat} (hk_pos : 1 ≤ k) (hM_pos : 0 < M) [Nonempty (Fin M)]
    (hround_b : ∀ u : ℝ, |decodeUnitIdx b_scalar (roundUnitIdx b_scalar u) - clampUnit u| ≤ ε / 80)
    (hk_ge : 80 / ε ≤ (k : ℝ))
    (hM_ge : 160 * ((Fintype.card X : ℝ) + Fintype.card Y) / ε ≤ (M : ℝ))
    (τ : ℝ) (hτ : 44 / 80 * ε ≤ τ) :
    ((unifTypeDist ((Fin k → Fin M) × (Fin k → Fin M))).map fun ⟨u, v⟩ =>
        detOneWayBobProto msgA cA decA msgB cB decB k M hM_pos b_scalar u v).prob
      (fun π => decide (τ < |π.eval p q - distEstTarget f p q|)) ≤ 1 / 100 := by
  let pM := (unifFinDist M hM_pos).map (quantizeFinDist p M hM_pos)
  let qM := (unifFinDist M hM_pos).map (quantizeFinDist q M hM_pos)
  have hqA : ∀ y, |pM.expect (fun a => f a y) - p.expect (fun a => f a y)| ≤ ε / 80 := fun y => by
    have hq := quantizeFinDist_expect_err p hM_pos (fun a => f a y) (fun a => hf a y)
    have hM_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    have hmul : 2 * (Fintype.card X : ℝ) ≤ (ε / 80) * (M : ℝ) := by
      have h1 : 160 * ((Fintype.card X : ℝ) + Fintype.card Y) ≤ (M : ℝ) * ε :=
        (div_le_iff₀ hε0).mp hM_ge
      have hY_nn : (0 : ℝ) ≤ Fintype.card Y := Nat.cast_nonneg _
      linarith
    exact le_trans hq ((div_le_iff₀ hM_r).mpr hmul)
  have hqB : ∀ x, |qM.expect (fun b => f x b) - q.expect (fun b => f x b)| ≤ ε / 80 := fun x => by
    have hq := quantizeFinDist_expect_err q hM_pos (fun b => f x b) (fun b => hf x b)
    have hM_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    have hmul : 2 * (Fintype.card Y : ℝ) ≤ (ε / 80) * (M : ℝ) := by
      have h1 : 160 * ((Fintype.card X : ℝ) + Fintype.card Y) ≤ (M : ℝ) * ε :=
        (div_le_iff₀ hε0).mp hM_ge
      have hX_nn : (0 : ℝ) ≤ Fintype.card X := Nat.cast_nonneg _
      linarith
    exact le_trans hq ((div_le_iff₀ hM_r).mpr hmul)
  have hquant : |distEstTarget f pM qM - distEstTarget f p q| ≤ ε / 80 := by
    have hq := quantizeFinDist_prod_err p q hM_pos f hf
    have hM_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    have hmul : 2 * ((Fintype.card X : ℝ) + Fintype.card Y) ≤ (ε / 80) * (M : ℝ) := by
      have h1 : 160 * ((Fintype.card X : ℝ) + Fintype.card Y) ≤ (M : ℝ) * ε :=
        (div_le_iff₀ hε0).mp hM_ge
      linarith
    exact le_trans hq ((div_le_iff₀ hM_r).mpr hmul)
  unfold FinDist.prob
  rw [FinDist.expect_map, ← unifTypeDist_prod_expect, FinDist.expect_prod]
  have himp : ∀ u v : Fin k → Fin M,
      decide (τ < |(detOneWayBobProto msgA cA decA msgB cB decB k M hM_pos b_scalar u v).eval p q -
        distEstTarget f p q|) = true →
      ε / 2 ≤ |gridDebiasEst pM qM f k (fun i => quantizeFinDist p M hM_pos (u i))
        (fun j => quantizeFinDist q M hM_pos (v j)) - distEstTarget f pM qM| := by
    intro u v hgt
    by_contra hlt
    push Not at hlt
    let xs := fun i => quantizeFinDist p M hM_pos (u i)
    let ys := fun j => quantizeFinDist q M hM_pos (v j)
    have hk_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    have hk_abs : |(k : ℝ)| = (k : ℝ) := abs_of_pos hk_r
    set aBar := (∑ j : Fin k, p.expect fun a => f a (ys j)) / (k : ℝ)
    set aMean := (∑ j : Fin k, pM.expect fun a => f a (ys j)) / (k : ℝ)
    have haBar : |aBar - aMean| ≤ ε / 80 := by
      dsimp only [aBar, aMean]
      rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, hk_abs, div_le_iff₀ hk_r]
      calc _ ≤ ∑ j : Fin k, |p.expect (fun a => f a (ys j)) - pM.expect (fun a => f a (ys j))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin k, (ε / 80) := Finset.sum_le_sum fun j _ => by
            rw [abs_sub_comm]; exact hqA (ys j)
        _ = (ε / 80) * (k : ℝ) := by simp [mul_comm]
    have haMean_bd : |aMean| ≤ 1 := by
      dsimp only [aMean]
      rw [abs_div, hk_abs, div_le_iff₀ hk_r]
      calc _ ≤ ∑ j : Fin k, |pM.expect (fun a => f a (ys j))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin k, (1 : ℝ) := Finset.sum_le_sum fun j _ =>
            abs_finDist_expect_le pM (fun a => f a (ys j)) fun a => hf a (ys j)
        _ = 1 * (k : ℝ) := by simp
    have ha_clamp : |clampUnit aBar - aMean| ≤ |aBar - aMean| := abs_clampUnit_sub_le haMean_bd aBar
    have ha_round := hround_b aBar
    set bBar := (∑ i : Fin k, q.expect fun b => f (xs i) b) / (k : ℝ)
    set bMean := (∑ i : Fin k, qM.expect fun b => f (xs i) b) / (k : ℝ)
    have hbBar : |bBar - bMean| ≤ ε / 80 := by
      dsimp only [bBar, bMean]
      rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, hk_abs, div_le_iff₀ hk_r]
      calc _ ≤ ∑ i : Fin k, |q.expect (fun b => f (xs i) b) - qM.expect (fun b => f (xs i) b)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin k, (ε / 80) := Finset.sum_le_sum fun i _ => by
            rw [abs_sub_comm]; exact hqB (xs i)
        _ = (ε / 80) * (k : ℝ) := by simp [mul_comm]
    set fMean := (∑ i : Fin k, ∑ j : Fin k, f (xs i) (ys j)) / ((k : ℝ) ^ 2)
    have hgrid := alg2_grid_eq_split pM qM f hk_pos xs ys
    have heval := detOneWayBobProto_eval f msgA cA decA hdecA msgB cB decB hdecB k M hM_pos
      b_scalar u v p q
    have herr_proto : |(detOneWayBobProto msgA cA decA msgB cB decB k M hM_pos b_scalar u v).eval p q -
        gridDebiasEst pM qM f k xs ys| ≤ ε / 80 + ε / 80 + ε / 80 := by
      rw [heval, hgrid]
      set dA := decodeUnitIdx b_scalar (roundUnitIdx b_scalar aBar) - aMean
      set dB := bBar - bMean
      have hdiff : (decodeUnitIdx b_scalar (roundUnitIdx b_scalar aBar) + bBar - fMean) -
          (aMean + bMean - fMean) = dA + dB := by dsimp only [dA, dB]; ring
      rw [hdiff]
      have t1 : |dA + dB| ≤ |dA| + |dB| := abs_add_le _ _
      have tA := abs_sub_le (decodeUnitIdx b_scalar (roundUnitIdx b_scalar aBar))
        (clampUnit aBar) aMean
      linarith
    have htri1 := abs_sub_le ((detOneWayBobProto msgA cA decA msgB cB decB k M hM_pos b_scalar u v).eval p q)
      (gridDebiasEst pM qM f k xs ys) (distEstTarget f pM qM)
    have htri2 := abs_sub_le ((detOneWayBobProto msgA cA decA msgB cB decB k M hM_pos b_scalar u v).eval p q)
      (distEstTarget f pM qM) (distEstTarget f p q)
    have := of_decide_eq_true hgt
    linarith
  have hle_out : ((unifTypeDist (Fin k → Fin M)).expect fun u =>
      (unifTypeDist (Fin k → Fin M)).expect fun v =>
        if decide (τ < |(detOneWayBobProto msgA cA decA msgB cB decB k M hM_pos
            b_scalar u v).eval p q - distEstTarget f p q|) = true
        then (1 : ℝ) else 0) ≤
      ((finDistIid k pM).prod (finDistIid k qM)).prob (fun xy =>
        decide (ε / 2 ≤ |gridDebiasEst pM qM f k xy.1 xy.2 - distEstTarget f pM qM|)) := by
    have hmono : ((unifTypeDist (Fin k → Fin M)).expect fun u =>
        (unifTypeDist (Fin k → Fin M)).expect fun v =>
          if decide (τ < |(detOneWayBobProto msgA cA decA msgB cB decB k M hM_pos
              b_scalar u v).eval p q - distEstTarget f p q|) = true
          then (1 : ℝ) else 0) ≤
        (unifTypeDist (Fin k → Fin M)).expect fun u =>
          (unifTypeDist (Fin k → Fin M)).expect fun v =>
            if decide (ε / 2 ≤ |gridDebiasEst pM qM f k (fun i => quantizeFinDist p M hM_pos (u i))
                (fun j => quantizeFinDist q M hM_pos (v j)) - distEstTarget f pM qM|) = true
            then (1 : ℝ) else 0 := by
      refine (unifTypeDist (Fin k → Fin M)).expect_le_expect fun u _ =>
        (unifTypeDist (Fin k → Fin M)).expect_le_expect fun v _ => ?_
      by_cases hd : decide (τ < |(detOneWayBobProto msgA cA decA msgB cB decB k M hM_pos
          b_scalar u.2 v.2).eval p q - distEstTarget f p q|) = true
      · have h2 := himp u.2 v.2 hd
        simp [hd, h2]
      · simp [hd]; split_ifs <;> norm_num
    refine le_trans hmono ?_
    rw [unifTypeDist_fun_expect, finDistIid_congr_expect (unifTypeDist_fin_expect hM_pos) k]
    simp_rw [unifTypeDist_fun_expect, finDistIid_congr_expect (unifTypeDist_fin_expect hM_pos) k]
    let F_outer : (Fin k → X) → ℝ := fun xs =>
      (finDistIid k (unifFinDist M hM_pos)).expect fun v =>
        if ε / 2 ≤ |gridDebiasEst pM qM f k xs (fun j => quantizeFinDist q M hM_pos (v j)) -
            distEstTarget f pM qM| then (1 : ℝ) else 0
    have hstep1 : (finDistIid k (unifFinDist M hM_pos)).expect (fun u =>
        (finDistIid k (unifFinDist M hM_pos)).expect fun v =>
          if decide (ε / 2 ≤ |gridDebiasEst pM qM f k (fun i => quantizeFinDist p M hM_pos (u i))
              (fun j => quantizeFinDist q M hM_pos (v j)) - distEstTarget f pM qM|) = true
          then (1 : ℝ) else 0) =
        (finDistIid k (unifFinDist M hM_pos)).expect fun u =>
          F_outer (fun i => quantizeFinDist p M hM_pos (u i)) := by
      refine (finDistIid k (unifFinDist M hM_pos)).expect_congr fun u _ => ?_
      refine (finDistIid k (unifFinDist M hM_pos)).expect_congr fun v _ => ?_
      by_cases h : ε / 2 ≤ |gridDebiasEst pM qM f k
          (fun i => quantizeFinDist p M hM_pos (u.2 i))
          (fun j => quantizeFinDist q M hM_pos (v.2 j)) - distEstTarget f pM qM| <;> simp [h]
    rw [hstep1, ← finDistIid_map_expect (quantizeFinDist p M hM_pos) k (unifFinDist M hM_pos) F_outer]
    unfold FinDist.prob
    rw [FinDist.expect_prod]
    exact le_of_eq ((finDistIid k pM).expect_congr fun xs _ => by
      let G_inner : (Fin k → Y) → ℝ := fun ys =>
        if decide (ε / 2 ≤ |gridDebiasEst pM qM f k xs.2 ys - distEstTarget f pM qM|) = true
        then (1 : ℝ) else 0
      have hG : (finDistIid k (unifFinDist M hM_pos)).expect (fun v =>
          G_inner (fun j => quantizeFinDist q M hM_pos (v j))) =
          (finDistIid k qM).expect G_inner :=
        (finDistIid_map_expect (quantizeFinDist q M hM_pos) k (unifFinDist M hM_pos) G_inner).symm
      rw [← hG]
      refine (finDistIid k (unifFinDist M hM_pos)).expect_congr fun v _ => ?_
      dsimp only [G_inner]
      by_cases h : ε / 2 ≤ |gridDebiasEst pM qM f k xs.2
          (fun j => quantizeFinDist q M hM_pos (v.2 j)) - distEstTarget f pM qM| <;> simp [h])
  have h26 := lemma2_6_grid_estimator_variance pM qM f hf hk_pos
  have hch := finDist_chebyshev ((finDistIid k pM).prod (finDistIid k qM))
    (fun xy => gridDebiasEst pM qM f k xy.1 xy.2) (by positivity : 0 < ε / 2)
  rw [h26.1] at hch
  have hle100 : finVariance ((finDistIid k pM).prod (finDistIid k qM))
      (fun xy => gridDebiasEst pM qM f k xy.1 xy.2) / (ε / 2) ^ 2 ≤ 1 / 100 := by
    have hk_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    have hε2 : 0 < (ε / 2) ^ 2 := by positivity
    have hmul : 6400 ≤ (k : ℝ) ^ 2 * ε ^ 2 := by
      have h1 : 80 ≤ (k : ℝ) * ε := (div_le_iff₀ hε0).mp hk_ge
      nlinarith
    calc _ ≤ (16 / (k : ℝ) ^ 2) / (ε / 2) ^ 2 := div_le_div_of_nonneg_right h26.2 hε2.le
      _ = 64 / ((k : ℝ) ^ 2 * ε ^ 2) := by field_simp [hk_r.ne', hε0.ne']; ring
      _ ≤ 64 / 6400 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hmul
      _ = 1 / 100 := by norm_num
  exact le_trans hle_out (le_trans hch hle100)

/-- **Deterministic One-Way Debiasing (`thm2_2_det_one_way_ub`, `GMRSW25` §2.1):**
If `f : X → Y → [-1, 1]` admits exact deterministic one-way protocols of costs `c_A` (Alice->Bob)
and `c_B` (Bob->Alice), `0` amplification is needed: `Alg 2` costs `k * (c_A + c_B) + b_scalar`
bits (`BobOutDetProto`) and `k * (c_A + c_B) + 2 * b_scalar` bits (`HasRandEEBound`), with failure
probability `≤ 1 / 100 ≤ 1 / 8` and `k = ⌈80 / ε⌉ + 1`. -/
theorem thm2_2_det_one_way_ub {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (f : X → Y → ℝ) (hf : ∀ x y, |f x y| ≤ 1) {ε : ℝ} (hε0 : 0 < ε) (_hε1 : ε ≤ 1)
    {cA cB : Nat} (msgA : X → Nat) (decA : Nat → Y → ℝ) (hdecA : ∀ x y, decA (msgA x % 2 ^ cA) y = f x y)
    (msgB : Y → Nat) (decB : Nat → X → ℝ) (hdecB : ∀ x y, decB (msgB y % 2 ^ cB) x = f x y) :
    let k := Nat.ceil (80 / ε) + 1
    let b_scalar := Nat.clog 2 (Nat.ceil (80 / ε))
    (∃ P : FinDist (BobOutDetProto (FinDist X) (FinDist Y) (Nat × (Fin k → Nat)) ℝ),
      (∀ e ∈ P.entries, e.2.ccCost ≤ k * (cA + cB) + b_scalar) ∧
      ∀ p q, P.prob (fun π => decide (ε < |π.eval p q - distEstTarget f p q|)) ≤ 1 / 100) ∧
    HasRandEEBound f ε (1 / 8) (k * (cA + cB) + 2 * b_scalar) := by
  intro k b_scalar
  have hk_pos : 1 ≤ k := Nat.le_add_left 1 _
  have hk_ge : 80 / ε ≤ (k : ℝ) := by
    have hc : 80 / ε ≤ (Nat.ceil (80 / ε) : ℝ) := Nat.le_ceil _
    rw [show (k : ℝ) = (Nat.ceil (80 / ε) : ℝ) + 1 by simp [k]]
    linarith
  let M := Nat.ceil (160 * ((Fintype.card X : ℝ) + Fintype.card Y) / ε) + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have hM_ge : 160 * ((Fintype.card X : ℝ) + Fintype.card Y) / ε ≤ (M : ℝ) := by
    have hc : 160 * ((Fintype.card X : ℝ) + Fintype.card Y) / ε ≤
        (Nat.ceil (160 * ((Fintype.card X : ℝ) + Fintype.card Y) / ε) : ℝ) := Nat.le_ceil _
    rw [show (M : ℝ) = (Nat.ceil (160 * ((Fintype.card X : ℝ) + Fintype.card Y) / ε) : ℝ) + 1 by
      simp [M]]
    linarith
  have : Nonempty (Fin M) := ⟨⟨0, hM_pos⟩⟩
  let protoOf : ((Fin k → Fin M) × (Fin k → Fin M)) →
      BobOutDetProto (FinDist X) (FinDist Y) (Nat × (Fin k → Nat)) ℝ :=
    fun ⟨u, v⟩ => detOneWayBobProto msgA cA decA msgB cB decB k M hM_pos b_scalar u v
  let P : FinDist (BobOutDetProto (FinDist X) (FinDist Y) (Nat × (Fin k → Nat)) ℝ) :=
    (unifTypeDist ((Fin k → Fin M) × (Fin k → Fin M))).map protoOf
  have hcostP : ∀ e ∈ P.entries, e.2.ccCost ≤ k * (cA + cB) + b_scalar := by
    intro e he
    obtain ⟨e₀, _, rfl⟩ := List.mem_map.mp he
    exact detOneWayBobProto_ccCost_le msgA cA decA msgB cB decB k M hM_pos b_scalar e₀.2.1 e₀.2.2
  have hprobP : ∀ τ : ℝ, 44 / 80 * ε ≤ τ →
      ∀ p q, P.prob (fun π => decide (τ < |π.eval p q - distEstTarget f p q|)) ≤ 1 / 100 :=
    fun τ hτ p q => det_one_way_prob_le f hf hε0 msgA cA decA hdecA msgB cB decB hdecB p q
      hk_pos hM_pos (fun u => roundUnit_err hε0 u) hk_ge hM_ge τ hτ
  refine ⟨⟨P, hcostP, hprobP ε (by linarith)⟩, ?_⟩
  refine ⟨P.map fun π => detMapOut (fun z => 3 * z)
      (BobOutDetProto.toDetCommRounded
        { tree := π.tree, out := fun lf q => π.out lf q / 3 } b_scalar),
    ?_, fun p q => ?_⟩
  · refine RandCommProtocol.cost_le_of_all _ _ fun e he => ?_
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    rw [detMapOut_ccCost]
    have hc1 := BobOutDetProto.toDetCommRounded_ccCost_le
      { tree := e₀.2.tree, out := fun lf q => e₀.2.out lf q / 3 } b_scalar
    have hc2 := hcostP e₀ he₀
    dsimp only [BobOutDetProto.ccCost] at hc1 hc2
    exact le_trans hc1 (le_trans (Nat.add_le_add_right hc2 b_scalar) (by rw [Nat.add_assoc, ← Nat.two_mul]))
  · unfold FinDist.prob; rw [FinDist.expect_map]
    refine le_trans (le_trans ?_ (hprobP (77 / 80 * ε) (by linarith) p q)) (by norm_num)
    unfold FinDist.prob
    refine P.expect_le_expect fun e _ => ?_
    by_cases hgt : decide (ε < |(detMapOut (fun z => 3 * z) (BobOutDetProto.toDetCommRounded
        { tree := e.2.tree, out := fun lf q => e.2.out lf q / 3 } b_scalar)).eval p q -
        distEstTarget f p q|) = true
    · simp only [hgt, ↓reduceIte]
      have hgt' : ε < |3 * (BobOutDetProto.toDetCommRounded
          { tree := e.2.tree, out := fun lf q => e.2.out lf q / 3 } b_scalar).eval p q -
          distEstTarget f p q| := by
        simpa [detMapOut_eval] using of_decide_eq_true hgt
      let P3 : BobOutDetProto (FinDist X) (FinDist Y) (Nat × (Fin k → Nat)) ℝ :=
        { tree := e.2.tree, out := fun lf q => e.2.out lf q / 3 }
      have herr_rd := BobOutDetProto.toDetCommRounded_eval_err P3 hε0 p q
      have hmu_bd : |distEstTarget f p q / 3| ≤ 1 := by
        have := abs_distEstTarget_le_one f hf p q
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        linarith
      have hclamp := abs_clampUnit_sub_le hmu_bd (P3.eval p q)
      have h3 : |3 * (P3.toDetCommRounded b_scalar).eval p q - distEstTarget f p q| ≤
          3 * (ε / 80) + |e.2.eval p q - distEstTarget f p q| := by
        have heq1 : 3 * (P3.toDetCommRounded b_scalar).eval p q - distEstTarget f p q =
            3 * ((P3.toDetCommRounded b_scalar).eval p q - clampUnit (P3.eval p q)) +
            3 * (clampUnit (P3.eval p q) - distEstTarget f p q / 3) := by ring
        have heq2 : 3 * (P3.eval p q - distEstTarget f p q / 3) =
            e.2.eval p q - distEstTarget f p q := by dsimp only [P3, BobOutDetProto.eval]; ring
        have htri := abs_add_le
          (3 * ((P3.toDetCommRounded b_scalar).eval p q - clampUnit (P3.eval p q)))
          (3 * (clampUnit (P3.eval p q) - distEstTarget f p q / 3))
        have hmul1 : |3 * ((P3.toDetCommRounded b_scalar).eval p q - clampUnit (P3.eval p q))| ≤
            3 * (ε / 80) := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
          exact mul_le_mul_of_nonneg_left herr_rd (by norm_num)
        have hmul2 : |3 * (clampUnit (P3.eval p q) - distEstTarget f p q / 3)| ≤
            |e.2.eval p q - distEstTarget f p q| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
          calc 3 * |clampUnit (P3.eval p q) - distEstTarget f p q / 3|
              ≤ 3 * |P3.eval p q - distEstTarget f p q / 3| :=
                mul_le_mul_of_nonneg_left hclamp (by norm_num)
            _ = |3 * (P3.eval p q - distEstTarget f p q / 3)| := by
                rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
            _ = |e.2.eval p q - distEstTarget f p q| := by rw [heq2]
        rw [heq1]
        linarith [htri, hmul1, hmul2]
      have hgt77 : 77 / 80 * ε < |e.2.eval p q - distEstTarget f p q| := by linarith
      simp [hgt77]
    · simp only [hgt, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> norm_num

/-- **Corollary 2.7 (`cor2_7_bool_hypercube_ub`, `GMRSW25` §2.1):**
For every bounded `f : (Fin n → Bool) → (Fin n → Bool) → [-1, 1]` and `0 < ε ≤ 1`,
distributed estimation `EE_{f,ε}` is solved (`≤ 1/100 ≤ 1/8` error) with `0` amplification in
`2 * k * n + ⌈log₂(80 / ε)⌉` bits (`BobOutDetProto`) and `2 * k * n + 2 * ⌈log₂(80 / ε)⌉` bits
(`HasRandEEBound`), where `k = ⌈80 / ε⌉ + 1`, i.e. `O(n / ε + log(1/ε))`. -/
theorem cor2_7_bool_hypercube_ub (n : Nat)
    (f : (Fin n → Bool) → (Fin n → Bool) → ℝ) (hf : ∀ x y, |f x y| ≤ 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let k := Nat.ceil (80 / ε) + 1
    let b_scalar := Nat.clog 2 (Nat.ceil (80 / ε))
    (∃ P : FinDist (BobOutDetProto (FinDist (Fin n → Bool)) (FinDist (Fin n → Bool))
        (Nat × (Fin k → Nat)) ℝ),
      (∀ e ∈ P.entries, e.2.ccCost ≤ 2 * k * n + b_scalar) ∧
      ∀ p q, P.prob (fun π => decide (ε < |π.eval p q - distEstTarget f p q|)) ≤ 1 / 100) ∧
    HasRandEEBound f ε (1 / 8) (2 * k * n + 2 * b_scalar) := by
  intro k b_scalar
  have h := thm2_2_det_one_way_ub f hf hε0 hε1
    (cA := n) (boolVecToNat n) (fun m y => f (natToBoolVec n m) y)
    (fun x y => by rw [Nat.mod_eq_of_lt (boolVecToNat_lt n x), natToBoolVec_boolVecToNat])
    (cB := n) (boolVecToNat n) (fun m x => f x (natToBoolVec n m))
    (fun x y => by rw [Nat.mod_eq_of_lt (boolVecToNat_lt n y), natToBoolVec_boolVecToNat])
  simpa [k, b_scalar,
    show (Nat.ceil (80 / ε) + 1) * (n + n) = 2 * (Nat.ceil (80 / ε) + 1) * n by ring] using h

end DetOneWayAndCor27

/-! ## Section 4: Finite `12s`-Median Amplification for General `RandCommProtocol` -/

section RandCommAmplification

-- Convert a finite `ProbDist Ω` into a `FinDist Ω` via `inputDistToFinDist`.
private noncomputable def finDistOfProbDist {Ω : Type} [Fintype Ω]
    (D : IK10MomentMethodChernoffCore.ProbDist Ω) : FinDist Ω :=
  inputDistToFinDist ⟨D.p, D.nonneg, D.sum_one⟩

private theorem finDistOfProbDist_expect {Ω : Type} [Fintype Ω]
    (D : IK10MomentMethodChernoffCore.ProbDist Ω) (g : Ω → ℝ) :
    (finDistOfProbDist D).expect g = IK10MomentMethodChernoffCore.expect D g :=
  inputDistToFinDist_expect ⟨D.p, D.nonneg, D.sum_one⟩ g

-- Convert a `RandCommProtocol` into a `ProbDist` over its finite `entries` index type.
private noncomputable def randCommToProbDist {α β O : Type} (P : RandCommProtocol α β O) :
    IK10MomentMethodChernoffCore.ProbDist (Fin P.entries.length) where
  p i := (P.entries[i.val]'i.isLt).1
  nonneg i := P.nonneg _ (List.getElem_mem _)
  sum_one := by
    rw [← list_map_finRange_sum]
    have hmap : ((List.finRange P.entries.length).map fun i => (P.entries[i.val]'i.isLt).1) =
        P.entries.map Prod.fst := by
      apply List.ext_getElem <;> simp
    rw [hmap]
    exact P.sum_one

/-- Boost a `1/3`-error `RandCommProtocol` via `12 * s` independent repetitions (`1 ≤ s`) and
`median12s`, achieving failure probability `≤ 2 * exp(-(s : ℝ) / 6)` at cost `12 * s * P.cost`. -/
theorem amplifyRandComm12s {α β : Type} (P : RandCommProtocol α β ℝ)
    {target : α → β → ℝ} {ε : ℝ}
    (herr : ∀ x y, P.prob (fun π => decide (ε < |π.eval x y - target x y|)) ≤ 1 / 3)
    (s : Nat) (hs : 1 ≤ s) :
    ∃ Q : RandCommProtocol α β ℝ,
      Q.cost ≤ (12 * s) * P.cost ∧
      ∀ x y, Q.prob (fun π => decide (ε < |π.eval x y - target x y|)) ≤
        2 * Real.exp (-(s : ℝ) / 6) := by
  classical
  let DP := randCommToProbDist P
  let n : Nat := 12 * s
  have hn : 1 ≤ n := by omega
  let Dprod := BassilySmithShuffleSeparationCore.prodSeqProbDist (Fin P.entries.length) n (fun _ => DP)
  let mkProto : (Fin n → Fin P.entries.length) → DetCommProtocol α β ℝ := fun idxs =>
    detMapOut (median12s s hs) (detSeqList n fun j => (P.entries[(idxs j).val]'(idxs j).isLt).2)
  refine ⟨(finDistOfProbDist Dprod).map mkProto, ?_, fun x y => ?_⟩
  · refine RandCommProtocol.cost_le_of_all _ _ fun e he => ?_
    obtain ⟨e₀, _, rfl⟩ := List.mem_map.mp he
    rw [detMapOut_ccCost]
    exact detSeqList_ccCost_le n _ P.cost fun j => P.ccCost_le_cost _ (List.getElem_mem _)
  · let X : Fin n → Fin P.entries.length → ℝ := fun _ i =>
      if ε < |(P.entries[i.val]'i.isLt).2.eval x y - target x y| then 1 else 0
    have hX_mean : ∀ j, IK10MomentMethodChernoffCore.expect DP (X j) ≤ 1 / 3 := by
      intro j
      have hex_eq : IK10MomentMethodChernoffCore.expect DP (X j) =
          P.prob (fun π => decide (ε < |π.eval x y - target x y|)) := by
        unfold IK10MomentMethodChernoffCore.expect FinDist.prob FinDist.expect
        rw [← list_map_finRange_sum]
        have hmap : ((List.finRange P.entries.length).map fun i => DP.p i * X j i) =
            P.entries.map fun e =>
              e.1 * if decide (ε < |e.2.eval x y - target x y|) = true then (1 : ℝ) else 0 := by
          apply List.ext_getElem <;> simp [DP, randCommToProbDist, X, decide_eq_true_eq]
        rw [hmap]
      rw [hex_eq]
      exact herr x y
    have hX_bd : ∀ j i, |X j i - IK10MomentMethodChernoffCore.expect DP (X j)| ≤ 1 := by
      intro j i
      have h0 : 0 ≤ IK10MomentMethodChernoffCore.expect DP (X j) := by
        unfold IK10MomentMethodChernoffCore.expect
        exact Finset.sum_nonneg fun i' _ => mul_nonneg (DP.nonneg i') (by dsimp [X]; split_ifs <;> norm_num)
      have h1 := hX_mean j
      dsimp only [X]
      split_ifs <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hprob_mono : ((finDistOfProbDist Dprod).map mkProto).prob
        (fun π => decide (ε < |π.eval x y - target x y|)) ≤
        IK10MomentMethodChernoffCore.probEvent Dprod
          (fun idxs => ((n : ℝ) / 6) ≤
            |∑ j : Fin n, (X j (idxs j) - IK10MomentMethodChernoffCore.expect DP (X j))|) := by
      unfold FinDist.prob
      rw [FinDist.expect_map, finDistOfProbDist_expect]
      unfold IK10MomentMethodChernoffCore.expect IK10MomentMethodChernoffCore.probEvent
      refine Finset.sum_le_sum fun idxs _ => ?_
      by_cases hbad : decide (ε < |(mkProto idxs).eval x y - target x y|) = true
      · simp only [hbad, ↓reduceIte, mul_one]
        let v : Fin n → ℝ := fun j => (P.entries[(idxs j).val]'(idxs j).isLt).2.eval x y
        have heval : (mkProto idxs).eval x y = median12s s hs v := by
          dsimp only [mkProto, v]
          rw [detMapOut_eval]
          congr 1; funext j; exact detSeqList_eval n _ x y j
        have hgt : ε < |median12s s hs v - target x y| := by
          simpa [heval] using of_decide_eq_true hbad
        have hcnt_ge : 6 * s ≤ (Finset.univ.filter fun j : Fin n =>
            decide (v j < target x y - ε ∨ target x y + ε < v j)).card := by
          by_contra hlt
          have hmem := median12s_mem_Icc_of_lt_half_bad hs v (not_le.mp hlt)
          have habs : |median12s s hs v - target x y| ≤ ε := abs_le.mpr ⟨by linarith, by linarith⟩
          linarith
        have hsum_ge : (6 * (s : ℝ)) ≤ ∑ j : Fin n, X j (idxs j) := by
          have heq_card : (Finset.univ.filter fun j : Fin n =>
              decide (v j < target x y - ε ∨ target x y + ε < v j)) =
              Finset.univ.filter fun j : Fin n => ε < |v j - target x y| := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, lt_abs]
            constructor <;> rintro (h | h) <;> [right; left; right; left] <;> linarith
          have hsum_card : ∑ j : Fin n, X j (idxs j) =
              ((Finset.univ.filter fun j : Fin n => ε < |v j - target x y|).card : ℝ) := by
            have hpt : ∀ j : Fin n, X j (idxs j) = if ε < |v j - target x y| then (1 : ℝ) else 0 :=
              fun _ => rfl
            simp_rw [hpt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [hsum_card, ← heq_card]
          exact_mod_cast hcnt_ge
        have hmean_le : ∑ j : Fin n, IK10MomentMethodChernoffCore.expect DP (X j) ≤ (n : ℝ) / 3 := by
          calc _ ≤ ∑ _j : Fin n, (1 / 3 : ℝ) := Finset.sum_le_sum fun j _ => hX_mean j
            _ = (n : ℝ) / 3 := by simp [n]; ring
        have hdiff : (n : ℝ) / 6 ≤
            ∑ j : Fin n, (X j (idxs j) - IK10MomentMethodChernoffCore.expect DP (X j)) := by
          rw [Finset.sum_sub_distrib]
          have hn_eq : (n : ℝ) = 12 * (s : ℝ) := by dsimp [n]; push_cast; ring
          linarith
        have habs_diff : (n : ℝ) / 6 ≤
            |∑ j : Fin n, (X j (idxs j) - IK10MomentMethodChernoffCore.expect DP (X j))| :=
          le_trans hdiff (le_abs_self _)
        dsimp only [IK10MomentMethodChernoffCore.expect] at habs_diff
        rw [ite_eq_left_iff.mpr fun h => absurd habs_diff h]
      · simp only [hbad, Bool.false_eq_true, ↓reduceIte, mul_zero]
        split_ifs <;> [exact Dprod.nonneg idxs; exact le_rfl]
    have hhoef := BassilySmithShuffleSeparationCore.hoeffding_prodSeq_le hn
      (fun _ => DP) X (B := 1) (η := (n : ℝ) / 6) (by norm_num) (by positivity) hX_bd
    have hexp_eq : -((n : ℝ) / 6) ^ 2 / (2 * (n : ℝ) * (1 : ℝ) ^ 2) = -(s : ℝ) / 6 := by
      have hn_eq : (n : ℝ) = 12 * (s : ℝ) := by dsimp [n]; push_cast; ring
      rw [hn_eq]
      have hs0 : (s : ℝ) ≠ 0 := by positivity
      field_simp [hs0]; ring
    rw [hexp_eq] at hhoef
    exact le_trans hprob_mono hhoef

end RandCommAmplification

end PNP.GMRSWOneWayAndGeneralCommUB
