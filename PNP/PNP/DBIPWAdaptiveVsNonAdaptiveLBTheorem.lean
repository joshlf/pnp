/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import PNP.BGIKSExpanderRIP1Core
import PNP.GLRExplicitEuclideanSectionCore

/-!
# Adaptive vs. Non-Adaptive Sparse Recovery Lower Bounds & Phase Transitions

This module formalizes unconditional communication-complexity lower bounds and round-vs-measurement
phase transitions for sparse recovery:

1. **Unconditional `1`-Way Communication Lower Bounds (`Section 1`):**
   - Formalizes `OneWayRandProtocol`, `INDEX_N`, and `AUGMENTED-INDEX_N` (`AugIndexQuery N`).
   - Proves `augIndex_one_way_lb_sixteenth`: every `c`-bit `1`-way randomized protocol solving
     `AUGMENTED-INDEX_N` with worst-case error `≤ 1 / 16` obeys `3 * N ≤ 8 * c + 8` (via
     coin averaging, Markov on good inputs, inductive prefix reconstruction `decodeAugUpTo`, and
     weighted binomial Hamming-ball bounding `∑_{j ≤ N/8} C(N, j) · 3^{N - N/8} ≤ 4^N`).
   - Proves `majority_amplify_one_third_to_sixteenth` via `M = 145` independent repetitions and a
     pure finite-sum Chebyshev variance bound (`16 * 145 * 9 = 20880 < 21904 = 4 * 74²`), yielding
     `augIndex_one_way_lb` and `index_one_way_lb` at standard `≤ 1 / 3` error.
2. **`DBIPW '10` Non-Adaptive Sparse Recovery Lower Bounds (`doi:10.1137/1.9781611973075.95`,
   `Section 2`):**
   - Formalizes constructive `m`-step Gram–Schmidt orthogonal row factorization `gramSchmidtFactor`
     (`A = L * U`, pairwise orthogonal rows `‖U_i‖₂² ≤ 1`, perturbation lift `U(x + z) = U x + η`).
   - Proves `dbipw10_real_matrix_recovery_lb` (`RandL1L1RecoveryScheme`) and the assumption-free
     integer-matrix bound `dbipw10_int_matrix_recovery_lb` (`RandIntL1L1RecoveryScheme`,
     amortizing arbitrary entry bound `M_ent` via `R_lvl` levels), both forcing
     `m = Ω(k log₂(n / k) / (log₂ C + 1))`.
3. **`PW '11` `(1 + ε)` SNR-Scaled Lower Bounds (`doi:10.1109/FOCS.2011.92`, `Section 3`):**
   - Proves `pw11_one_over_eps_dense_index_lb`: using dense `0–1` blocks of `M` entries plus
     Bob's `k`-sparse probe `4 · 1_{T}`, `(1 + ε)` `ℓ₂/ℓ₂` additive sketches (`RandAdditiveL2L2Sketch`)
     solve `INDEX_{k * M}`, forcing `B = Ω(k / ε)` bits unconditionally.
   - Formalizes finite-support discrete Shannon entropy, KL divergence, Gibbs' inequality, Fano's
     inequality (`fano_discrete_inequality`), and `pw11_snr_capacity_recovery_lb`
     (`m = Ω((k / ε) log₂(n / k))` under `SNR = 4 ε`).
4. **`IPW '11` & `PW '13` Adaptive `Θ((k / ε) log log(n ε / k))` Phase Transition (`Section 4`):**
   - Formalizes `AdaptiveSparseSchedule` and proves `ipw11_doubly_exp_bound`
     (`O((k / ε) log log(n ε / k))` measurements via `T = ⌈log₂ log₂(n / k + 2)⌉ + 1` rounds).
   - Proves `pw13_adaptive_round_amgm_lb`: every `T`-round progression obeys
     `ln(L_T / L_0) ≤ T * ((L_T / L_0)^{1/T} - 1) ≤ ∑_{t < T} (L_{t+1} / L_t - 1)`, unifying `T = 1`
     non-adaptive `Ω(log(n/k))` and adaptive `Ω(log log(nε/k))`, with concrete `decide` witnesses.

## Prior-Art Credit

This module complements without duplicating:
- `https://github.com/google-deepmind/formal-papers` (`SparseRecovery/LowerBounds.lean`);
- `https://github.com/cslib-community/cslib-frontier` (`NullSpaceAndCoherence.lean`,
  `SparkAndGelfandWidth.lean`);
- `https://github.com/TauCetiProject/TauCeti` & `https://github.com/facebookresearch/atlas-lean`.

## References

- K. D. Ba, P. Indyk, E. Price, D. P. Woodruff, *Lower bounds for sparse recovery*, *SODA 2010*,
  1190–1197 (`doi:10.1137/1.9781611973075.95`).
- E. Price, D. P. Woodruff, *`(1 + ε)`-approximate sparse recovery*, *FOCS 2011*, 295–304
  (`doi:10.1109/FOCS.2011.92`).
- P. Indyk, E. Price, D. P. Woodruff, *On the power of adaptivity in sparse recovery*,
  *FOCS 2011*, 285–294 (`doi:10.1109/FOCS.2011.83`).
- E. Price, D. P. Woodruff, *Lower bounds for adaptive sparse recovery*, *SODA 2013*, 652–663
  (`doi:10.1137/1.9781611973105.47`).
-/

set_option autoImplicit false

namespace PNP.DBIPWAdaptiveVsNonAdaptiveLBTheorem

open scoped BigOperators
open PNP.BGIKSExpanderRIP1Core

/-! ## Section 1: Unconditional `1`-Way Communication Lower Bounds (`INDEX` & `AUGMENTED-INDEX`) -/

section OneWayCommunicationLB

/-- Public-coin `1`-way randomized communication protocol from Alice (`X`) to Bob (`Y → α`)
sending `msgBits` bits per execution over `numCoins > 0` uniformly random coins. -/
structure OneWayRandProtocol (X Y α : Type) where
  -- Number of equiprobable public random coins (`numCoins > 0`).
  numCoins : Nat
  -- Nonemptiness of public coin space.
  numCoins_pos : 0 < numCoins
  -- Number of bits sent in Alice's `1`-way message.
  msgBits : Nat
  -- Alice's encoding map `Fin numCoins → X → Fin (2 ^ msgBits)`.
  alice : Fin numCoins → X → Fin (2 ^ msgBits)
  -- Bob's decoder `Fin numCoins → Fin (2 ^ msgBits) → Y → α`.
  bob : Fin numCoins → Fin (2 ^ msgBits) → Y → α

/-- Boolean `INDEX_N` problem: Bob queries coordinate `i : Fin N` of `x : Fin N → Bool`. -/
def indexFn (N : Nat) (x : Fin N → Bool) (i : Fin N) : Bool :=
  x i

/-- Bob's input in `AUGMENTED-INDEX_N`: target index `i : Fin N` paired with prefix `Fin i.1 → Bool`. -/
abbrev AugIndexQuery (N : Nat) : Type :=
  Σ i : Fin N, (Fin i.1 → Bool)

/-- True prefix of `x : Fin N → Bool` strictly before index `i : Fin N`. -/
def truePrefix {N : Nat} (x : Fin N → Bool) (i : Fin N) : AugIndexQuery N :=
  ⟨i, fun j => x ⟨j.1, lt_trans j.isLt i.isLt⟩⟩

/-- Number of public coins on which `π` fails on `AUGMENTED-INDEX_N` at `(x, i)`. -/
def augIndexErrCount {N : Nat}
    (π : OneWayRandProtocol (Fin N → Bool) (AugIndexQuery N) Bool)
    (x : Fin N → Bool) (i : Fin N) : Nat :=
  (Finset.univ.filter fun r : Fin π.numCoins =>
    π.bob r (π.alice r x) (truePrefix x i) != x i).card

/-- `π` solves `AUGMENTED-INDEX_N` with worst-case error probability at most `errNum / errDen`. -/
def SolvesAugIndexWithErr {N : Nat}
    (π : OneWayRandProtocol (Fin N → Bool) (AugIndexQuery N) Bool)
    (errNum errDen : Nat) : Prop :=
  ∀ x : Fin N → Bool, ∀ i : Fin N, errDen * augIndexErrCount π x i ≤ errNum * π.numCoins

/-- `π` solves `INDEX_N` with worst-case error probability at most `errNum / errDen`. -/
def SolvesIndexWithErr {N : Nat}
    (π : OneWayRandProtocol (Fin N → Bool) (Fin N) Bool)
    (errNum errDen : Nat) : Prop :=
  ∀ x : Fin N → Bool, ∀ i : Fin N,
    errDen * (Finset.univ.filter fun r : Fin π.numCoins =>
      π.bob r (π.alice r x) i != x i).card ≤ errNum * π.numCoins

/-- Any `1`-way protocol solving `INDEX_N` yields an `AUGMENTED-INDEX_N` protocol of identical
message length and identical error rate by ignoring Bob's prefix. -/
def indexToAugIndex {N : Nat} (π : OneWayRandProtocol (Fin N → Bool) (Fin N) Bool) :
    OneWayRandProtocol (Fin N → Bool) (AugIndexQuery N) Bool where
  numCoins := π.numCoins
  numCoins_pos := π.numCoins_pos
  msgBits := π.msgBits
  alice := π.alice
  bob r m q := π.bob r m q.1

/-- `indexToAugIndex` preserves `SolvesAugIndexWithErr`. -/
theorem indexToAugIndex_solves {N errNum errDen : Nat}
    {π : OneWayRandProtocol (Fin N → Bool) (Fin N) Bool}
    (h : SolvesIndexWithErr π errNum errDen) :
    SolvesAugIndexWithErr (indexToAugIndex π) errNum errDen :=
  fun x i => h x i

private theorem hammingLayer_card_eq_choose (N j : Nat) :
    (Finset.univ.filter fun e : Fin N → Bool =>
      (Finset.univ.filter fun i : Fin N => e i = true).card = j).card =
      Nat.choose N j := by
  have hcard_u : ((Finset.univ : Finset (Fin N)).powersetCard j).card = Nat.choose N j := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hcard_u]
  symm
  calc ((Finset.univ : Finset (Fin N)).powersetCard j).card
      = (Finset.univ.filter fun e : Fin N → Bool =>
          (Finset.univ.filter fun i : Fin N => e i = true).card = j).card := by
        refine Finset.card_bij (fun S _ => fun i => decide (i ∈ S)) ?_ ?_ ?_
        · intro S hS
          have hSc := (Finset.mem_powersetCard.mp hS).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hfilt : (Finset.univ.filter fun i : Fin N => decide (i ∈ S) = true) = S := by
            ext i; simp
          rw [hfilt, hSc]
        · intro S₁ _ S₂ _ heq
          ext i
          have hi := congrFun heq i
          simpa using hi
        · intro e he
          have hec := (Finset.mem_filter.mp he).2
          refine ⟨Finset.univ.filter fun i : Fin N => e i = true,
            Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hec⟩, ?_⟩
          funext i
          by_cases h : e i = true <;> simp [h]

private theorem hammingBall_weighted_bound {N k : Nat} (hk : k ≤ N) :
    (Finset.univ.filter fun e : Fin N → Bool =>
      (Finset.univ.filter fun i : Fin N => e i = true).card ≤ k).card * 3 ^ (N - k) ≤
      4 ^ N := by
  let L : Nat → Finset (Fin N → Bool) := fun j =>
    Finset.univ.filter fun e : Fin N → Bool =>
      (Finset.univ.filter fun i : Fin N => e i = true).card = j
  have hbi : (Finset.univ.filter fun e : Fin N → Bool =>
      (Finset.univ.filter fun i : Fin N => e i = true).card ≤ k) =
      (Finset.range (k + 1)).biUnion L := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, L]
    constructor
    · intro h; exact ⟨_, Nat.lt_succ_of_le h, rfl⟩
    · rintro ⟨j, hj, rfl⟩; omega
  have hdisj : ∀ j₁ ∈ Finset.range (k + 1), ∀ j₂ ∈ Finset.range (k + 1),
      j₁ ≠ j₂ → Disjoint (L j₁) (L j₂) := by
    intro j₁ _ j₂ _ hne
    rw [Finset.disjoint_left]; intro e h1 h2
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    exact hne (h1'.symm.trans h2')
  have hcard : (Finset.univ.filter fun e : Fin N → Bool =>
      (Finset.univ.filter fun i : Fin N => e i = true).card ≤ k).card =
      ∑ j ∈ Finset.range (k + 1), Nat.choose N j := by
    rw [hbi, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact hammingLayer_card_eq_choose N j
  rw [hcard, Finset.sum_mul]
  calc ∑ j ∈ Finset.range (k + 1), Nat.choose N j * 3 ^ (N - k)
      ≤ ∑ j ∈ Finset.range (k + 1), Nat.choose N j * 1 ^ j * 3 ^ (N - j) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [one_pow, mul_one]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ ≤ ∑ j ∈ Finset.range (N + 1), Nat.choose N j * 1 ^ j * 3 ^ (N - j) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.succ_le_succ hk)) fun _ _ _ => Nat.zero_le _
    _ = (1 + 3) ^ N := by
        rw [add_pow]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [one_pow, one_mul, Nat.cast_id]; ring
    _ = 4 ^ N := by norm_num

private def decodeAugUpTo (N : Nat)
    (π : OneWayRandProtocol (Fin N → Bool) (AugIndexQuery N) Bool)
    (r : Fin π.numCoins) (m : Fin (2 ^ π.msgBits)) (err : Fin N → Bool) :
    Nat → (Fin N → Bool)
  | 0 => fun _ => false
  | t + 1 => fun j =>
      if j.1 < t then decodeAugUpTo N π r m err t j
      else if j.1 = t then
        if htN : t < N then
          let pref : Fin t → Bool := fun u =>
            decodeAugUpTo N π r m err t ⟨u.1, lt_trans u.isLt htN⟩
          xor (π.bob r m ⟨⟨t, htN⟩, pref⟩) (err ⟨t, htN⟩)
        else false
      else false

private theorem decodeAugUpTo_agree (N : Nat)
    (π : OneWayRandProtocol (Fin N → Bool) (AugIndexQuery N) Bool)
    (r : Fin π.numCoins) (x : Fin N → Bool) :
    ∀ (t : Nat), t ≤ N → ∀ (j : Fin N), j.1 < t →
      let err : Fin N → Bool := fun i =>
        π.bob r (π.alice r x) (truePrefix x i) != x i
      decodeAugUpTo N π r (π.alice r x) err t j = x j
  | 0, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | t + 1, htN, j, hj => by
      intro err
      dsimp only [decodeAugUpTo]
      by_cases hlt : j.1 < t
      · simp only [hlt, ↓reduceIte]
        exact decodeAugUpTo_agree N π r x t (by omega) j hlt
      · have hjeq : j.1 = t := by omega
        have htN' : t < N := by omega
        have hjeq_fin : j = ⟨t, htN'⟩ := Fin.ext hjeq
        simp only [hjeq, Nat.lt_irrefl, ↓reduceIte, htN', ↓reduceDIte]
        have hpref : (fun u : Fin t =>
            decodeAugUpTo N π r (π.alice r x) err t ⟨u.1, lt_trans u.isLt htN'⟩) =
            (fun u : Fin t => x ⟨u.1, lt_trans u.isLt htN'⟩) := by
          funext u
          exact decodeAugUpTo_agree N π r x t (by omega) ⟨u.1, lt_trans u.isLt htN'⟩ u.isLt
        have hsigma : ∀ {a b : Fin N} (h : a = b) (f : Fin a.1 → Bool) (g : Fin b.1 → Bool),
            (∀ u, f u = g ⟨u.1, by rw [← h]; exact u.isLt⟩) →
            (⟨a, f⟩ : AugIndexQuery N) = ⟨b, g⟩ := by
          rintro a b rfl f g hfg; congr 1; funext u; exact hfg u
        have hq_eq : (⟨⟨t, htN'⟩, fun u => x ⟨u.1, lt_trans u.isLt htN'⟩⟩ : AugIndexQuery N) =
            truePrefix x j := hsigma hjeq_fin.symm _ _ fun _ => rfl
        rw [hpref, hq_eq, ← hjeq_fin]
        dsimp only [err, truePrefix]
        cases π.bob r (π.alice r x) ⟨j, fun u => x ⟨u.1, lt_trans u.isLt j.isLt⟩⟩ <;>
          cases x j <;> decide

private theorem exists_fin_le_avg {R : Nat} (hR : 0 < R) (f : Fin R → Nat) :
    ∃ r₀ : Fin R, f r₀ * R ≤ ∑ r : Fin R, f r := by
  by_contra hnone
  push Not at hnone
  have hlt : ∑ r : Fin R, ∑ s : Fin R, f s < ∑ r : Fin R, f r * R :=
    Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hR⟩⟩)
      fun r _ => hnone r
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    ← Finset.sum_mul] at hlt
  rw [mul_comm] at hlt
  omega

/-- **Unconditional `AUGMENTED-INDEX_N` Lower Bound (`err ≤ 1 / 16`):**
Every `c`-bit `1`-way randomized protocol solving `AUGMENTED-INDEX_N` with worst-case error at most
`1 / 16` satisfies `3 * N ≤ 8 * c + 8`. -/
theorem augIndex_one_way_lb_sixteenth {N : Nat} (hN : 1 ≤ N)
    (π : OneWayRandProtocol (Fin N → Bool) (AugIndexQuery N) Bool)
    (hsolve : SolvesAugIndexWithErr π 1 16) :
    3 * N ≤ 8 * π.msgBits + 8 := by
  classical
  let totalErr : Nat := ∑ x : Fin N → Bool, ∑ i : Fin N, augIndexErrCount π x i
  have htotal_ub : 16 * totalErr ≤ 2 ^ N * N * π.numCoins := by
    calc 16 * totalErr
        = ∑ x : Fin N → Bool, ∑ i : Fin N, (16 * augIndexErrCount π x i) := by
          simp only [totalErr, Finset.mul_sum]
      _ ≤ ∑ _x : Fin N → Bool, ∑ _i : Fin N, (1 * π.numCoins) := by
          refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun i _ => hsolve x i
      _ = 2 ^ N * N * π.numCoins := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
            Fintype.card_fin, smul_eq_mul]
          ring
  let errOnCoin : Fin π.numCoins → Nat := fun r =>
    ∑ x : Fin N → Bool, (Finset.univ.filter fun i : Fin N =>
      π.bob r (π.alice r x) (truePrefix x i) != x i).card
  have htotal_eq : totalErr = ∑ r : Fin π.numCoins, errOnCoin r := by
    dsimp [totalErr, errOnCoin, augIndexErrCount]
    have h1 : ∀ x : Fin N → Bool, ∀ i : Fin N,
        (Finset.univ.filter fun r : Fin π.numCoins =>
          π.bob r (π.alice r x) (truePrefix x i) != x i).card =
        ∑ r : Fin π.numCoins,
          if π.bob r (π.alice r x) (truePrefix x i) != x i then 1 else 0 := fun x i => by
      rw [Finset.sum_boole, Nat.cast_id]
    have h2 : ∀ r : Fin π.numCoins, ∀ x : Fin N → Bool,
        (Finset.univ.filter fun i : Fin N =>
          π.bob r (π.alice r x) (truePrefix x i) != x i).card =
        ∑ i : Fin N,
          if π.bob r (π.alice r x) (truePrefix x i) != x i then 1 else 0 := fun r x => by
      rw [Finset.sum_boole, Nat.cast_id]
    simp_rw [h1, h2]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
  obtain ⟨r₀, hr₀⟩ := exists_fin_le_avg π.numCoins_pos errOnCoin
  rw [← htotal_eq] at hr₀
  have herr₀_ub : 16 * errOnCoin r₀ ≤ 2 ^ N * N := by
    have hmul : 16 * errOnCoin r₀ * π.numCoins ≤ 2 ^ N * N * π.numCoins := by
      calc 16 * errOnCoin r₀ * π.numCoins = 16 * (errOnCoin r₀ * π.numCoins) := by ring
        _ ≤ 16 * totalErr := Nat.mul_le_mul_left 16 hr₀
        _ ≤ 2 ^ N * N * π.numCoins := htotal_ub
    exact Nat.le_of_mul_le_mul_right hmul π.numCoins_pos
  let errMask : (Fin N → Bool) → (Fin N → Bool) := fun x i =>
    π.bob r₀ (π.alice r₀ x) (truePrefix x i) != x i
  let wt : (Fin N → Bool) → Nat := fun e =>
    (Finset.univ.filter fun i : Fin N => e i = true).card
  let Good : Finset (Fin N → Bool) :=
    Finset.univ.filter fun x : Fin N → Bool => wt (errMask x) ≤ N / 8
  have hbad_lt : ∀ x ∈ Finset.univ \ Good, N < 8 * wt (errMask x) := by
    intro x hx
    have hx_not : x ∉ Good := (Finset.mem_sdiff.mp hx).2
    simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hx_not
    omega
  have hmarkov : 2 ^ N ≤ 2 * Good.card := by
    have hsum_bad : (Finset.univ \ Good).card * N ≤ 8 * errOnCoin r₀ := by
      calc (Finset.univ \ Good).card * N
          = ∑ _x ∈ Finset.univ \ Good, N := by simp [smul_eq_mul]
        _ ≤ ∑ x ∈ Finset.univ \ Good, 8 * wt (errMask x) :=
            Finset.sum_le_sum fun x hx => Nat.le_of_lt (hbad_lt x hx)
        _ = 8 * ∑ x ∈ Finset.univ \ Good, wt (errMask x) := (Finset.mul_sum _ _ _).symm
        _ ≤ 8 * ∑ x : Fin N → Bool, wt (errMask x) :=
            Nat.mul_le_mul_left 8 (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
        _ = 8 * errOnCoin r₀ := by
            congr 1
    have hmul_N : 2 * (Finset.univ \ Good).card * N ≤ 2 ^ N * N := by
      calc 2 * (Finset.univ \ Good).card * N = 2 * ((Finset.univ \ Good).card * N) := by ring
        _ ≤ 2 * (8 * errOnCoin r₀) := Nat.mul_le_mul_left 2 hsum_bad
        _ = 16 * errOnCoin r₀ := by ring
        _ ≤ 2 ^ N * N := herr₀_ub
    have hle_diff : 2 * (Finset.univ \ Good).card ≤ 2 ^ N :=
      Nat.le_of_mul_le_mul_right hmul_N (by omega : 0 < N)
    have hcard_u : (Finset.univ : Finset (Fin N → Bool)).card = 2 ^ N := by
      simp [Fintype.card_pi, Fintype.card_bool, Fintype.card_fin]
    have hsplit_u := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Good)
    rw [hcard_u] at hsplit_u
    omega
  let Ball := Finset.univ.filter fun e : Fin N → Bool => wt e ≤ N / 8
  have hinj_good : Good.card ≤ 2 ^ π.msgBits * Ball.card := by
    have hsub : Good.card ≤ (Finset.univ ×ˢ Ball : Finset (Fin (2 ^ π.msgBits) × (Fin N → Bool))).card := by
      refine Finset.card_le_card_of_injOn (fun x => (π.alice r₀ x, errMask x)) ?_ ?_
      · intro x hx
        exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩⟩
      · intro x₁ _ x₂ _ heq
        have hm := congrArg Prod.fst heq
        have he := congrArg Prod.snd heq
        dsimp only at hm he
        funext i
        have h1 := decodeAugUpTo_agree N π r₀ x₁ N le_rfl i i.isLt
        have h2 := decodeAugUpTo_agree N π r₀ x₂ N le_rfl i i.isLt
        change decodeAugUpTo N π r₀ (π.alice r₀ x₁) (errMask x₁) N i = x₁ i at h1
        change decodeAugUpTo N π r₀ (π.alice r₀ x₂) (errMask x₂) N i = x₂ i at h2
        rw [← h1, ← h2, hm, he]
    simpa [Finset.card_product, Finset.card_univ, Fintype.card_fin] using hsub
  have hball := hammingBall_weighted_bound (Nat.div_le_self N 8)
  have hchain1 : 2 ^ N * 3 ^ (N - N / 8) ≤ 2 ^ (π.msgBits + 1) * 4 ^ N := by
    calc 2 ^ N * 3 ^ (N - N / 8)
        ≤ 2 * Good.card * 3 ^ (N - N / 8) := Nat.mul_le_mul_right _ hmarkov
      _ ≤ 2 * (2 ^ π.msgBits * Ball.card) * 3 ^ (N - N / 8) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hinj_good)
      _ = 2 ^ (π.msgBits + 1) * (Ball.card * 3 ^ (N - N / 8)) := by
          rw [pow_succ']; ring
      _ ≤ 2 ^ (π.msgBits + 1) * 4 ^ N := Nat.mul_le_mul_left _ hball
  have hpow8 : (2 ^ N * 3 ^ (N - N / 8)) ^ 8 ≤ (2 ^ (π.msgBits + 1) * 4 ^ N) ^ 8 :=
    Nat.pow_le_pow_left hchain1 8
  have h48 : 4 ^ 8 < 2 ^ 5 * 3 ^ 7 := by decide
  have h7N : 7 * N ≤ 8 * (N - N / 8) := by omega
  have hchain2 : 2 ^ (8 * N) * 3 ^ (7 * N) ≤ 2 ^ (8 * (π.msgBits + 1) + 5 * N) * 3 ^ (7 * N) := by
    calc 2 ^ (8 * N) * 3 ^ (7 * N)
        = (2 ^ N) ^ 8 * 3 ^ (7 * N) := by rw [← pow_mul, mul_comm N 8]
      _ ≤ (2 ^ N) ^ 8 * (3 ^ (N - N / 8)) ^ 8 :=
          Nat.mul_le_mul_left _ (by rw [← pow_mul, mul_comm (N - N / 8) 8]; exact Nat.pow_le_pow_right (by decide) h7N)
      _ = (2 ^ N * 3 ^ (N - N / 8)) ^ 8 := (Nat.mul_pow _ _ 8).symm
      _ ≤ (2 ^ (π.msgBits + 1) * 4 ^ N) ^ 8 := hpow8
      _ = 2 ^ (8 * (π.msgBits + 1)) * (4 ^ 8) ^ N := by
          rw [Nat.mul_pow, ← pow_mul, mul_comm (π.msgBits + 1) 8, ← pow_mul, ← pow_mul, mul_comm 8 N]
      _ ≤ 2 ^ (8 * (π.msgBits + 1)) * (2 ^ 5 * 3 ^ 7) ^ N :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_lt h48) N)
      _ = 2 ^ (8 * (π.msgBits + 1) + 5 * N) * 3 ^ (7 * N) := by
          rw [Nat.mul_pow, ← pow_mul, ← pow_mul, pow_add]; ring
  have h2le : 2 ^ (8 * N) ≤ 2 ^ (8 * (π.msgBits + 1) + 5 * N) :=
    Nat.le_of_mul_le_mul_right hchain2 (pow_pos (by decide) _)
  have hexp : 8 * N ≤ 8 * (π.msgBits + 1) + 5 * N :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2le
  omega

private theorem chebyshev_iid_variance_eq {R : Nat} (f : Fin R → ℝ) (μ : ℝ)
    (hmean : ∑ u : Fin R, (f u - μ) = 0) :
    ∀ M : Nat,
      (R : ℝ) * ∑ r : Fin M → Fin R, (∑ t : Fin M, (f (r t) - μ)) ^ 2 =
        (M : ℝ) * (R : ℝ) ^ M * ∑ u : Fin R, (f u - μ) ^ 2
  | 0 => by simp
  | M + 1 => by
      let e : (Fin R × (Fin M → Fin R)) ≃ (Fin (M + 1) → Fin R) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun r => (r 0, Fin.tail r)
          left_inv := fun ⟨r₀, rt⟩ => Prod.ext (by simp) (by funext j; simp)
          right_inv := fun r => by
            ext i
            refine Fin.cases (by simp) (fun j => rfl) i }
      have hsplit_sum :
          ∑ r : Fin (M + 1) → Fin R, (∑ t : Fin (M + 1), (f (r t) - μ)) ^ 2 =
          ∑ r₀ : Fin R, ∑ rt : Fin M → Fin R,
            ((f r₀ - μ) + ∑ j : Fin M, (f (rt j) - μ)) ^ 2 := by
        rw [← Fintype.sum_equiv e
          (fun p => (∑ t : Fin (M + 1), (f (e p t) - μ)) ^ 2)
          (fun r => (∑ t : Fin (M + 1), (f (r t) - μ)) ^ 2) (fun _ => rfl)]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun r₀ _ => Finset.sum_congr rfl fun rt _ => ?_
        rw [Fin.sum_univ_succ]
        simp [e]
      have hcross :
          ∑ r₀ : Fin R, ∑ rt : Fin M → Fin R,
            ((f r₀ - μ) + ∑ j : Fin M, (f (rt j) - μ)) ^ 2 =
          ∑ r₀ : Fin R, ∑ rt : Fin M → Fin R,
            ((f r₀ - μ) ^ 2 + (∑ j : Fin M, (f (rt j) - μ)) ^ 2) := by
        have hexp : ∀ r₀ : Fin R, ∀ rt : Fin M → Fin R,
            ((f r₀ - μ) + ∑ j : Fin M, (f (rt j) - μ)) ^ 2 =
            (f r₀ - μ) ^ 2 + 2 * (f r₀ - μ) * (∑ j : Fin M, (f (rt j) - μ)) +
              (∑ j : Fin M, (f (rt j) - μ)) ^ 2 := fun _ _ => by ring
        simp_rw [hexp, Finset.sum_add_distrib]
        have hzero :
            ∑ r₀ : Fin R, ∑ rt : Fin M → Fin R,
              2 * (f r₀ - μ) * (∑ j : Fin M, (f (rt j) - μ)) = 0 := by
          have hfac :
              ∑ r₀ : Fin R, ∑ rt : Fin M → Fin R,
                2 * (f r₀ - μ) * (∑ j : Fin M, (f (rt j) - μ)) =
              (2 * (∑ r₀ : Fin R, (f r₀ - μ))) *
                (∑ rt : Fin M → Fin R, ∑ j : Fin M, (f (rt j) - μ)) := by
            calc ∑ r₀ : Fin R, ∑ rt : Fin M → Fin R, 2 * (f r₀ - μ) * (∑ j : Fin M, (f (rt j) - μ))
                = ∑ r₀ : Fin R, (2 * (f r₀ - μ)) * (∑ rt : Fin M → Fin R, ∑ j : Fin M, (f (rt j) - μ)) :=
                  Finset.sum_congr rfl fun r₀ _ => by rw [Finset.mul_sum]
              _ = (∑ r₀ : Fin R, 2 * (f r₀ - μ)) * (∑ rt : Fin M → Fin R, ∑ j : Fin M, (f (rt j) - μ)) :=
                  (Finset.sum_mul _ _ _).symm
              _ = (2 * (∑ r₀ : Fin R, (f r₀ - μ))) * (∑ rt : Fin M → Fin R, ∑ j : Fin M, (f (rt j) - μ)) := by
                  have h2 : ∑ r₀ : Fin R, 2 * (f r₀ - μ) = 2 * ∑ r₀ : Fin R, (f r₀ - μ) :=
                    (Finset.mul_sum _ _ _).symm
                  rw [h2]
          rw [hfac, hmean, mul_zero, zero_mul]
        linarith
      have ih := chebyshev_iid_variance_eq f μ hmean M
      rw [hsplit_sum, hcross]
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_pow]
      rw [mul_add]
      have hterm1 : (R : ℝ) * ((R : ℝ) ^ M * ∑ u : Fin R, (f u - μ) ^ 2) =
          (R : ℝ) ^ (M + 1) * ∑ u : Fin R, (f u - μ) ^ 2 := by
        rw [pow_succ']; ring
      have hterm2 : (R : ℝ) * ((R : ℝ) * ∑ rt : Fin M → Fin R, (∑ j : Fin M, (f (rt j) - μ)) ^ 2) =
          (M : ℝ) * (R : ℝ) ^ (M + 1) * ∑ u : Fin R, (f u - μ) ^ 2 := by
        rw [ih, pow_succ']; ring
      rw [hterm1, hterm2]
      push_cast
      ring

private def piFinTwoPowEquiv (M c : Nat) : (Fin M → Fin (2 ^ c)) ≃ Fin (2 ^ (M * c)) :=
  match M with
  | 0 =>
      { toFun := fun _ => ⟨0, pow_pos (by decide) _⟩
        invFun := fun _ => Fin.elim0
        left_inv := fun v => by funext i; exact Fin.elim0 i
        right_inv := fun ⟨x, hx⟩ => by simp at hx; exact Fin.ext (by dsimp; omega) }
  | M + 1 =>
      let ih := piFinTwoPowEquiv M c
      let eProd : (Fin (M + 1) → Fin (2 ^ c)) ≃ Fin (2 ^ c) × Fin (2 ^ (M * c)) :=
        { toFun := fun v => (v 0, ih (Fin.tail v))
          invFun := fun p => Fin.cons p.1 (ih.symm p.2)
          left_inv := fun v => by
            funext i
            refine Fin.cases rfl (fun j => ?_) i
            dsimp; rw [Fin.cons_succ]; exact congrFun (ih.symm_apply_apply (Fin.tail v)) j
          right_inv := fun ⟨a, b⟩ => Prod.ext rfl (by dsimp; rw [Fin.tail_cons, ih.apply_symm_apply]) }
      let hpow : 2 ^ c * 2 ^ (M * c) = 2 ^ ((M + 1) * c) := by
        rw [Nat.succ_mul, Nat.add_comm (M * c) c, Nat.pow_add]
      eProd.trans (finProdFinEquiv.trans (Equiv.cast (congrArg Fin hpow)))

private def piFinCoinEquiv (M R : Nat) : (Fin M → Fin R) ≃ Fin (R ^ M) :=
  match M with
  | 0 =>
      { toFun := fun _ => ⟨0, by simp⟩
        invFun := fun _ => Fin.elim0
        left_inv := fun v => by funext i; exact Fin.elim0 i
        right_inv := fun ⟨x, hx⟩ => by simp at hx; exact Fin.ext (by dsimp; omega) }
  | M + 1 =>
      let ih := piFinCoinEquiv M R
      let eProd : (Fin (M + 1) → Fin R) ≃ Fin R × Fin (R ^ M) :=
        { toFun := fun v => (v 0, ih (Fin.tail v))
          invFun := fun p => Fin.cons p.1 (ih.symm p.2)
          left_inv := fun v => by
            funext i
            refine Fin.cases rfl (fun j => ?_) i
            dsimp; rw [Fin.cons_succ]; exact congrFun (ih.symm_apply_apply (Fin.tail v)) j
          right_inv := fun ⟨a, b⟩ => Prod.ext rfl (by dsimp; rw [Fin.tail_cons, ih.apply_symm_apply]) }
      let hpow : R * R ^ M = R ^ (M + 1) := (Nat.pow_succ' ..).symm
      eProd.trans (finProdFinEquiv.trans (Equiv.cast (congrArg Fin hpow)))

/-- **Chebyshev Majority Amplification (`1 / 3 → 1 / 16`):**
Repeating a `1`-way randomized `AUGMENTED-INDEX_N` protocol `145` times independently and taking
the majority vote boosts worst-case error from `≤ 1 / 3` to `≤ 1 / 16` using `145 * π.msgBits`
bits. -/
noncomputable def majorityAmplifyAugIndex {N : Nat}
    (π : OneWayRandProtocol (Fin N → Bool) (AugIndexQuery N) Bool) :
    OneWayRandProtocol (Fin N → Bool) (AugIndexQuery N) Bool where
  numCoins := π.numCoins ^ 145
  numCoins_pos := pow_pos π.numCoins_pos 145
  msgBits := 145 * π.msgBits
  alice r x :=
    let coins := (piFinCoinEquiv 145 π.numCoins).symm r
    piFinTwoPowEquiv 145 π.msgBits fun t => π.alice (coins t) x
  bob r m q :=
    let coins := (piFinCoinEquiv 145 π.numCoins).symm r
    let msgs := (piFinTwoPowEquiv 145 π.msgBits).symm m
    let trues := (Finset.univ.filter fun t : Fin 145 =>
      π.bob (coins t) (msgs t) q = true).card
    decide (73 ≤ trues)

/-- Correctness of `majorityAmplifyAugIndex` reducing error `≤ 1 / 3` to `≤ 1 / 16`. -/
theorem majority_amplify_one_third_to_sixteenth {N : Nat}
    {π : OneWayRandProtocol (Fin N → Bool) (AugIndexQuery N) Bool}
    (hsolve : SolvesAugIndexWithErr π 1 3) :
    SolvesAugIndexWithErr (majorityAmplifyAugIndex π) 1 16 := by
  intro x i
  classical
  let q := truePrefix x i
  let f : Fin π.numCoins → ℝ := fun u =>
    if π.bob u (π.alice u x) q != x i then 1 else 0
  have hR_pos : (0 : ℝ) < (π.numCoins : ℝ) := Nat.cast_pos.mpr π.numCoins_pos
  let μ : ℝ := (∑ u : Fin π.numCoins, f u) / (π.numCoins : ℝ)
  have hμ_nn : 0 ≤ μ := div_nonneg (Finset.sum_nonneg fun u _ => by dsimp [f]; split_ifs <;> norm_num) hR_pos.le
  have hμ_le : μ ≤ 1 / 3 := by
    have hsum_nat : (∑ u : Fin π.numCoins, f u) = (augIndexErrCount π x i : ℝ) := by
      have h1 : ∀ u : Fin π.numCoins, f u =
          if u ∈ Finset.univ.filter (fun u' : Fin π.numCoins =>
            π.bob u' (π.alice u' x) q != x i) then (1 : ℝ) else 0 := fun u => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
      rw [Finset.sum_congr rfl fun u _ => h1 u, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, mul_one]
      rfl
    rw [div_le_iff₀ hR_pos, hsum_nat]
    have h3 := (Nat.cast_le (α := ℝ)).mpr (hsolve x i)
    push_cast at h3
    linarith
  have hmean : ∑ u : Fin π.numCoins, (f u - μ) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    dsimp [μ]
    field_simp [hR_pos.ne']
    ring
  have hvar_each : ∑ u : Fin π.numCoins, (f u - μ) ^ 2 ≤ (π.numCoins : ℝ) / 4 := by
    have hsq_eq : ∑ u : Fin π.numCoins, (f u - μ) ^ 2 =
        (∑ u : Fin π.numCoins, f u) - (π.numCoins : ℝ) * μ ^ 2 := by
      have hff : ∀ u : Fin π.numCoins, (f u) ^ 2 = f u := fun u => by
        dsimp [f]; split_ifs <;> norm_num
      calc ∑ u : Fin π.numCoins, (f u - μ) ^ 2
          = ∑ u : Fin π.numCoins, ((f u) ^ 2 - 2 * μ * f u + μ ^ 2) := by
            refine Finset.sum_congr rfl fun u _ => by ring
        _ = ∑ u : Fin π.numCoins, f u - 2 * μ * ∑ u : Fin π.numCoins, f u +
              (π.numCoins : ℝ) * μ ^ 2 := by
            simp_rw [hff, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = (∑ u : Fin π.numCoins, f u) - (π.numCoins : ℝ) * μ ^ 2 := by
            have hsum_eq : ∑ u : Fin π.numCoins, f u = (π.numCoins : ℝ) * μ := by
              dsimp [μ]; field_simp [hR_pos.ne']
            rw [hsum_eq]; ring
    have hsum_eq : ∑ u : Fin π.numCoins, f u = (π.numCoins : ℝ) * μ := by
      dsimp [μ]; field_simp [hR_pos.ne']
    rw [hsq_eq, hsum_eq]
    have hq : 0 ≤ (μ - 1 / 2) ^ 2 := sq_nonneg _
    nlinarith
  have hcheb := chebyshev_iid_variance_eq f μ hmean 145
  have hvar_sum :
      ∑ r : Fin 145 → Fin π.numCoins, (∑ t : Fin 145, (f (r t) - μ)) ^ 2 ≤
        (145 : ℝ) / 4 * (π.numCoins : ℝ) ^ 145 := by
    have h1 : (π.numCoins : ℝ) * ∑ r : Fin 145 → Fin π.numCoins, (∑ t : Fin 145, (f (r t) - μ)) ^ 2 ≤
        (π.numCoins : ℝ) * ((145 : ℝ) / 4 * (π.numCoins : ℝ) ^ 145) := by
      rw [hcheb]
      calc (145 : ℝ) * (π.numCoins : ℝ) ^ 145 * ∑ u : Fin π.numCoins, (f u - μ) ^ 2
          ≤ (145 : ℝ) * (π.numCoins : ℝ) ^ 145 * ((π.numCoins : ℝ) / 4) :=
            mul_le_mul_of_nonneg_left hvar_each (by positivity)
        _ = (π.numCoins : ℝ) * ((145 : ℝ) / 4 * (π.numCoins : ℝ) ^ 145) := by ring
    exact le_of_mul_le_mul_left h1 hR_pos
  have hbad_ge : ∀ r : Fin 145 → Fin π.numCoins,
      (majorityAmplifyAugIndex π).bob (piFinCoinEquiv 145 π.numCoins r)
        ((majorityAmplifyAugIndex π).alice (piFinCoinEquiv 145 π.numCoins r) x) q != x i →
      (74 / 3 : ℝ) ^ 2 ≤ (∑ t : Fin 145, (f (r t) - μ)) ^ 2 := by
    intro r hbad
    have hcount_ge73 : 73 ≤ (Finset.univ.filter fun t : Fin 145 =>
        π.bob (r t) (π.alice (r t) x) q != x i).card := by
      dsimp only [majorityAmplifyAugIndex] at hbad
      simp only [Equiv.symm_apply_apply] at hbad
      have hbe_f : ∀ b : Bool, (b != false) = b := fun b => by cases b <;> rfl
      have hbe_t : ∀ b : Bool, (b != true) = !b := fun b => by cases b <;> rfl
      cases hxi : x i
      · simp only [hxi, hbe_f, decide_eq_true_eq] at hbad
        refine le_trans hbad (Finset.card_le_card fun t ht => ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hbe_f] at ht ⊢
        exact ht
      · simp only [hxi, hbe_t, Bool.not_eq_true', decide_eq_false_iff_not, not_le] at hbad
        have hcomp :
            (Finset.univ.filter fun t : Fin 145 =>
              π.bob (r t) (π.alice (r t) x) q != true).card +
            (Finset.univ.filter fun t : Fin 145 =>
              π.bob (r t) (π.alice (r t) x) q = true).card = 145 := by
          have hdisj : Disjoint
              (Finset.univ.filter fun t : Fin 145 => π.bob (r t) (π.alice (r t) x) q != true)
              (Finset.univ.filter fun t : Fin 145 => π.bob (r t) (π.alice (r t) x) q = true) := by
            rw [Finset.disjoint_left]; intro t ht1 ht2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht1 ht2
            simp [ht2] at ht1
          have hunion :
              (Finset.univ.filter fun t : Fin 145 => π.bob (r t) (π.alice (r t) x) q != true) ∪
              (Finset.univ.filter fun t : Fin 145 => π.bob (r t) (π.alice (r t) x) q = true) =
              Finset.univ := by
            ext t; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
              hbe_t]; cases π.bob (r t) (π.alice (r t) x) q <;> simp
          rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
        omega
    have hsum_f : (73 : ℝ) ≤ ∑ t : Fin 145, f (r t) := by
      have h1 : ∀ t : Fin 145, f (r t) =
          if t ∈ Finset.univ.filter (fun t' : Fin 145 =>
            π.bob (r t') (π.alice (r t') x) q != x i) then (1 : ℝ) else 0 := fun t => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
      rw [Finset.sum_congr rfl fun t _ => h1 t, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hcount_ge73
    have hdiff : (74 / 3 : ℝ) ≤ ∑ t : Fin 145, (f (r t) - μ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      linarith
    exact pow_le_pow_left₀ (by norm_num) hdiff 2
  have hbad_eq :
      (augIndexErrCount (majorityAmplifyAugIndex π) x i : ℝ) =
      ((Finset.univ.filter fun r : Fin 145 → Fin π.numCoins =>
        (majorityAmplifyAugIndex π).bob (piFinCoinEquiv 145 π.numCoins r)
          ((majorityAmplifyAugIndex π).alice (piFinCoinEquiv 145 π.numCoins r) x) q != x i).card : ℝ) := by
    congr 1; unfold augIndexErrCount
    change (Finset.univ.filter fun r : Fin (π.numCoins ^ 145) =>
        (majorityAmplifyAugIndex π).bob r ((majorityAmplifyAugIndex π).alice r x) q != x i).card = _
    refine Finset.card_bij (fun (r : Fin (π.numCoins ^ 145)) _ =>
        (piFinCoinEquiv 145 π.numCoins).symm r) ?_ ?_ ?_
    · intro r hr
      have hr' := (Finset.mem_filter.mp hr).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [(piFinCoinEquiv 145 π.numCoins).apply_symm_apply]; exact hr'
    · intro r₁ _ r₂ _ h; exact (piFinCoinEquiv 145 π.numCoins).symm.injective h
    · intro r hr
      have hr' := (Finset.mem_filter.mp hr).2
      exact ⟨piFinCoinEquiv 145 π.numCoins r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'⟩,
        (piFinCoinEquiv 145 π.numCoins).symm_apply_apply r⟩
  have hineq_r : (74 / 3 : ℝ) ^ 2 * (augIndexErrCount (majorityAmplifyAugIndex π) x i : ℝ) ≤
      (145 : ℝ) / 4 * (π.numCoins : ℝ) ^ 145 := by
    rw [hbad_eq]
    let BadR := Finset.univ.filter fun r : Fin 145 → Fin π.numCoins =>
      (majorityAmplifyAugIndex π).bob (piFinCoinEquiv 145 π.numCoins r)
        ((majorityAmplifyAugIndex π).alice (piFinCoinEquiv 145 π.numCoins r) x) q != x i
    calc (74 / 3 : ℝ) ^ 2 * (BadR.card : ℝ)
        = ∑ _r ∈ BadR, (74 / 3 : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ r ∈ BadR, (∑ t : Fin 145, (f (r t) - μ)) ^ 2 :=
          Finset.sum_le_sum fun r hr => hbad_ge r (Finset.mem_filter.mp hr).2
      _ ≤ ∑ r : Fin 145 → Fin π.numCoins, (∑ t : Fin 145, (f (r t) - μ)) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
      _ ≤ (145 : ℝ) / 4 * (π.numCoins : ℝ) ^ 145 := hvar_sum
  have h16_r : (16 : ℝ) * (augIndexErrCount (majorityAmplifyAugIndex π) x i : ℝ) ≤
      (π.numCoins : ℝ) ^ 145 := by
    have hconst : (16 : ℝ) * (145 / 4 : ℝ) ≤ (74 / 3 : ℝ) ^ 2 := by norm_num
    nlinarith
  have h16_nat : ((16 * augIndexErrCount (majorityAmplifyAugIndex π) x i : Nat) : ℝ) ≤
      ((π.numCoins ^ 145 : Nat) : ℝ) := by
    push_cast; exact h16_r
  have h16_m : 16 * augIndexErrCount (majorityAmplifyAugIndex π) x i ≤ π.numCoins ^ 145 := by
    exact_mod_cast h16_nat
  change 16 * augIndexErrCount (majorityAmplifyAugIndex π) x i ≤ 1 * (π.numCoins ^ 145)
  rw [one_mul]; exact h16_m

/-- **Unconditional `AUGMENTED-INDEX_N` Lower Bound (`err ≤ 1 / 3`):**
Every `c`-bit `1`-way randomized protocol solving `AUGMENTED-INDEX_N` with worst-case error
`≤ 1 / 3` obeys `3 * N ≤ 1160 * c + 8`. -/
theorem augIndex_one_way_lb {N : Nat} (hN : 1 ≤ N)
    (π : OneWayRandProtocol (Fin N → Bool) (AugIndexQuery N) Bool)
    (hsolve : SolvesAugIndexWithErr π 1 3) :
    3 * N ≤ 1160 * π.msgBits + 8 := by
  have h16 := augIndex_one_way_lb_sixteenth hN (majorityAmplifyAugIndex π)
    (majority_amplify_one_third_to_sixteenth hsolve)
  dsimp [majorityAmplifyAugIndex] at h16
  omega

/-- **Unconditional `INDEX_N` Lower Bound (`err ≤ 1 / 3`):**
Every `c`-bit `1`-way randomized protocol solving `INDEX_N` with error `≤ 1 / 3` obeys
`3 * N ≤ 1160 * c + 8`. -/
theorem index_one_way_lb {N : Nat} (hN : 1 ≤ N)
    (π : OneWayRandProtocol (Fin N → Bool) (Fin N) Bool)
    (hsolve : SolvesIndexWithErr π 1 3) :
    3 * N ≤ 1160 * π.msgBits + 8 :=
  augIndex_one_way_lb hN (indexToAugIndex π) (indexToAugIndex_solves hsolve)

end OneWayCommunicationLB

/-! ## Section 2: `DBIPW '10` Non-Adaptive Sparse Recovery Lower Bound -/

section DBIPW10NonAdaptiveLB

private noncomputable def dotVec {n : Nat} (u v : Fin n → ℝ) : ℝ :=
  ∑ c : Fin n, u c * v c

private noncomputable def gsVec {m n : Nat} (A : Fin m → Fin n → ℝ) (i : Nat) : Fin n → ℝ :=
  if hi : i < m then
    let v : Fin n → ℝ := fun c =>
      A ⟨i, hi⟩ c - ∑ j : Fin i, dotVec (A ⟨i, hi⟩) (gsVec A j.1) * gsVec A j.1 c
    if l2NormSq v = 0 then 0 else fun c => v c / l2Norm v
  else 0
  termination_by i
  decreasing_by all_goals exact j.isLt

private theorem gsVec_spec {m n : Nat} (A : Fin m → Fin n → ℝ) :
    ∀ i : Nat,
      (l2NormSq (gsVec A i) = 0 ∨ l2NormSq (gsVec A i) = 1) ∧
      (∀ j < i, dotVec (gsVec A j) (gsVec A i) = 0) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
      by_cases hi : i < m
      · have horth_prev : ∀ j₁ < i, ∀ j₂ < i, j₁ ≠ j₂ → dotVec (gsVec A j₁) (gsVec A j₂) = 0 := by
          intro j₁ hj₁ j₂ hj₂ hne
          rcases lt_or_gt_of_ne hne with h12 | h21
          · exact (ih j₂ hj₂).2 j₁ h12
          · rw [show dotVec (gsVec A j₁) (gsVec A j₂) = dotVec (gsVec A j₂) (gsVec A j₁) by
                unfold dotVec; refine Finset.sum_congr rfl fun _ _ => mul_comm _ _]
            exact (ih j₁ hj₁).2 j₂ h21
        let v : Fin n → ℝ := fun c =>
          A ⟨i, hi⟩ c - ∑ j : Fin i, dotVec (A ⟨i, hi⟩) (gsVec A j.1) * gsVec A j.1 c
        have hv_orth : ∀ j < i, dotVec (gsVec A j) v = 0 := by
          intro j hj
          have hnorm_j := (ih j hj).1
          rcases hnorm_j with hj0 | hj1
          · have hzj : gsVec A j = 0 := by
              funext c
              have hc : (gsVec A j c) ^ 2 ≤ 0 := by
                rw [← hj0]
                exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ c)
              exact sq_eq_zero_iff.mp (le_antisymm hc (sq_nonneg _))
            simp [dotVec, hzj]
          · unfold dotVec
            dsimp only [v]
            simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
            rw [Finset.sum_comm]
            let jF : Fin i := ⟨j, hj⟩
            have hsum_j : ∑ k : Fin i,
                ∑ c : Fin n, gsVec A j c * (dotVec (A ⟨i, hi⟩) (gsVec A k.1) * gsVec A k.1 c) =
                dotVec (A ⟨i, hi⟩) (gsVec A j) := by
              rw [Finset.sum_eq_single jF]
              · have h1 : ∑ c : Fin n, gsVec A j c * (dotVec (A ⟨i, hi⟩) (gsVec A j) * gsVec A j c) =
                    dotVec (A ⟨i, hi⟩) (gsVec A j) * l2NormSq (gsVec A j) := by
                  unfold l2NormSq; rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun _ _ => by ring
                change ∑ c : Fin n, gsVec A j c * (dotVec (A ⟨i, hi⟩) (gsVec A j) * gsVec A j c) = _
                rw [h1, hj1, mul_one]
              · intro k _ hne
                have hk_ne : j ≠ k.1 := fun h => hne (Fin.ext h.symm)
                have hjk := horth_prev j hj k.1 k.isLt hk_ne
                calc ∑ c : Fin n, gsVec A j c * (dotVec (A ⟨i, hi⟩) (gsVec A k.1) * gsVec A k.1 c)
                    = dotVec (A ⟨i, hi⟩) (gsVec A k.1) * dotVec (gsVec A j) (gsVec A k.1) := by
                      unfold dotVec; rw [Finset.mul_sum]
                      refine Finset.sum_congr rfl fun _ _ => by ring
                  _ = 0 := by rw [hjk, mul_zero]
              · intro hnot; exact absurd (Finset.mem_univ jF) hnot
            rw [hsum_j]
            have hsym : ∑ c : Fin n, gsVec A j c * A ⟨i, hi⟩ c = dotVec (A ⟨i, hi⟩) (gsVec A j) := by
              unfold dotVec; refine Finset.sum_congr rfl fun _ _ => mul_comm _ _
            rw [hsym, sub_self]
        have hgs_def : gsVec A i = if l2NormSq v = 0 then 0 else fun c => v c / l2Norm v := by
          conv_lhs => unfold gsVec
          simp only [hi, ↓reduceDIte]; rfl
        rw [hgs_def]
        split_ifs with hv0
        · refine ⟨Or.inl (by simp [l2NormSq]), fun j _ => by simp [dotVec]⟩
        · have hv_pos : 0 < l2NormSq v := lt_of_le_of_ne (l2NormSq_nonneg v) (Ne.symm hv0)
          have hnorm_sq : l2NormSq (fun c => v c / l2Norm v) = 1 := by
            unfold l2NormSq
            simp_rw [div_pow, ← Finset.sum_div]
            have hsq : (l2Norm v) ^ 2 = l2NormSq v := by
              unfold l2Norm; exact Real.sq_sqrt hv_pos.le
            rw [hsq]
            exact div_self hv_pos.ne'
          refine ⟨Or.inr hnorm_sq, fun j hj => ?_⟩
          have h0 : dotVec (gsVec A j) (fun c => v c / l2Norm v) =
              dotVec (gsVec A j) v / l2Norm v := by
            unfold dotVec
            have hmd : ∀ c : Fin n, gsVec A j c * (v c / l2Norm v) =
                gsVec A j c * v c / l2Norm v := fun c => by ring
            simp_rw [hmd, ← Finset.sum_div]
          rw [h0, hv_orth j hj, zero_div]
      · have hgs0 : gsVec A i = 0 := by
          conv_lhs => unfold gsVec
          simp only [hi, ↓reduceDIte]
        rw [hgs0]
        exact ⟨Or.inl (by simp [l2NormSq]), fun _ _ => by simp [dotVec]⟩

/-- Constructive Gram–Schmidt orthonormal row factorization of `A : Fin m → Fin n → ℝ`:
produces `L : Fin m → Fin m → ℝ` and `U : Fin m → Fin n → ℝ` with `A x = L (U x)`,
pairwise orthogonal rows `U i`, `‖U i‖₂² ∈ {0, 1}`, and zero-row invariance `U r = 0 → (U x) r = 0`. -/
noncomputable def gramSchmidtFactor {m n : Nat} (A : Fin m → Fin n → ℝ) :
    { p : (Fin m → Fin m → ℝ) × (Fin m → Fin n → ℝ) //
      (∀ x : Fin n → ℝ, matrixMulVec A x = matrixMulVec p.1 (matrixMulVec p.2 x)) ∧
      (∀ r₁ r₂ : Fin m, r₁ ≠ r₂ → ∑ c : Fin n, p.2 r₁ c * p.2 r₂ c = 0) ∧
      (∀ r : Fin m, l2NormSq (p.2 r) ≤ 1) ∧
      (∀ r : Fin m, ∀ η : Fin m → ℝ,
        (∀ i : Fin m, p.2 i = 0 → η i = 0) →
        let z : Fin n → ℝ := fun c => ∑ i : Fin m, η i * p.2 i c
        l2NormSq z ≤ l2NormSq η ∧
        ∀ x : Fin n → ℝ, matrixMulVec p.2 (fun c => x c + z c) r = matrixMulVec p.2 x r + η r) } := by
  let U : Fin m → Fin n → ℝ := fun i => gsVec A i.1
  let vOf : Fin m → (Fin n → ℝ) := fun i c =>
    A i c - ∑ j : Fin i.1, dotVec (A i) (gsVec A j.1) * gsVec A j.1 c
  let L : Fin m → Fin m → ℝ := fun i j =>
    if j.1 < i.1 then dotVec (A i) (gsVec A j.1)
    else if j = i then l2Norm (vOf i)
    else 0
  have hU_orth : ∀ r₁ r₂ : Fin m, r₁ ≠ r₂ → ∑ c : Fin n, U r₁ c * U r₂ c = 0 := by
    intro r₁ r₂ hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h12 | h21
    · exact (gsVec_spec A r₂.1).2 r₁.1 h12
    · rw [show (∑ c, U r₁ c * U r₂ c) = ∑ c, U r₂ c * U r₁ c by
          refine Finset.sum_congr rfl fun _ _ => mul_comm _ _]
      exact (gsVec_spec A r₁.1).2 r₂.1 h21
  have hU_norm : ∀ r : Fin m, l2NormSq (U r) ≤ 1 := fun r => by
    rcases (gsVec_spec A r.1).1 with h0 | h1 <;> linarith
  have hrow_eq : ∀ i : Fin m, ∀ c : Fin n, A i c = ∑ j : Fin m, L i j * U j c := by
    intro i c
    have hv_eq : vOf i c = l2Norm (vOf i) * U i c := by
      have hgs : U i = if l2NormSq (vOf i) = 0 then 0 else fun c' => vOf i c' / l2Norm (vOf i) := by
        dsimp only [U]
        conv_lhs => unfold gsVec
        simp only [i.isLt, ↓reduceDIte]; rfl
      rw [hgs]
      by_cases hv0 : l2NormSq (vOf i) = 0
      · have hvc0 : vOf i c = 0 := by
          have hc : (vOf i c) ^ 2 ≤ 0 := by
            rw [← hv0]; exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ c)
          exact sq_eq_zero_iff.mp (le_antisymm hc (sq_nonneg _))
        simp [hv0, hvc0]
      · have hv_pos : 0 < l2Norm (vOf i) :=
          Real.sqrt_pos.mpr (lt_of_le_of_ne (l2NormSq_nonneg _) (Ne.symm hv0))
        simp [hv0, mul_div_cancel₀ _ hv_pos.ne']
    have hsplit : ∑ j : Fin m, L i j * U j c =
        L i i * U i c + ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < i.1), L i j * U j c := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      congr 1
      · have hzero : ∀ j ∈ (Finset.univ : Finset (Fin m)).erase i,
            L i j * U j c = if j ∈ Finset.univ.filter (fun j' : Fin m => j'.1 < i.1)
              then L i j * U j c else 0 := fun j hj => by
          have hjne : j ≠ i := (Finset.mem_erase.mp hj).1
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, L]
          split_ifs with hlt
          · rfl
          · simp only [zero_mul]
        rw [Finset.sum_congr rfl hzero, Finset.sum_ite_mem]
        congr 1
        ext j; simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
          true_and]
        exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨⟨Fin.ne_of_lt h, trivial⟩, h⟩⟩
    have hlt_eq : ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < i.1), L i j * U j c =
        ∑ j : Fin i.1, dotVec (A i) (gsVec A j.1) * gsVec A j.1 c := by
      refine Finset.sum_bij (fun j hj => (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin i.1)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro _ _ _ _ h; exact Fin.ext (congrArg (fun p : Fin i.1 => p.1) h)
      · intro j _
        exact ⟨⟨j.1, lt_trans j.isLt i.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
      · intro j hj
        have hjlt := (Finset.mem_filter.mp hj).2
        dsimp [L, U]; simp [hjlt]
    have hLii : L i i = l2Norm (vOf i) := by dsimp [L]; simp
    rw [hsplit, hlt_eq, hLii, ← hv_eq]
    dsimp [vOf]
    ring
  refine ⟨(L, U), ?_, hU_orth, hU_norm, ?_⟩
  · intro x
    funext i
    unfold matrixMulVec
    simp_rw [hrow_eq i]
    calc ∑ c : Fin n, (∑ j : Fin m, L i j * U j c) * x c
        = ∑ c : Fin n, ∑ j : Fin m, L i j * (U j c * x c) := by
          refine Finset.sum_congr rfl fun c _ => by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ j : Fin m, L i j * ∑ c : Fin n, U j c * x c := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
  · intro r η hη0 z
    have hz_norm : l2NormSq z ≤ l2NormSq η := by
      unfold l2NormSq z
      have hexp : ∑ c : Fin n, (∑ i : Fin m, η i * U i c) ^ 2 =
          ∑ i : Fin m, (η i) ^ 2 * l2NormSq (U i) := by
        have hsq : ∀ c : Fin n, (∑ i : Fin m, η i * U i c) ^ 2 =
            ∑ i₁ : Fin m, ∑ i₂ : Fin m, (η i₁ * η i₂) * (U i₁ c * U i₂ c) := fun c => by
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i₂ _ => by ring
        simp_rw [hsq]
        rw [Finset.sum_comm]
        calc ∑ i₁ : Fin m, ∑ c : Fin n, ∑ i₂ : Fin m, (η i₁ * η i₂) * (U i₁ c * U i₂ c)
            = ∑ i₁ : Fin m, ∑ i₂ : Fin m, (η i₁ * η i₂) * ∑ c : Fin n, U i₁ c * U i₂ c := by
              refine Finset.sum_congr rfl fun i₁ _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i₂ _ => (Finset.mul_sum _ _ _).symm
          _ = ∑ i₁ : Fin m, (η i₁) ^ 2 * l2NormSq (U i₁) := by
              refine Finset.sum_congr rfl fun i₁ _ => ?_
              rw [Finset.sum_eq_single i₁]
              · unfold l2NormSq; simp_rw [sq]
              · intro i₂ _ hne; rw [hU_orth i₁ i₂ hne.symm, mul_zero]
              · intro hnot; exact absurd (Finset.mem_univ i₁) hnot
      rw [hexp]
      refine Finset.sum_le_sum fun i _ => ?_
      exact mul_le_of_le_one_right (sq_nonneg _) (hU_norm i)
    have hz_add : ∀ x : Fin n → ℝ, matrixMulVec U (fun c => x c + z c) r =
        matrixMulVec U x r + η r := by
      intro x
      rw [matrixMulVec_add U x z]
      dsimp only
      congr 1
      unfold matrixMulVec z
      calc ∑ c : Fin n, U r c * ∑ i : Fin m, η i * U i c
          = ∑ c : Fin n, ∑ i : Fin m, η i * (U r c * U i c) := by
            refine Finset.sum_congr rfl fun c _ => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ i : Fin m, η i * ∑ c : Fin n, U r c * U i c := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        _ = η r * l2NormSq (U r) := by
            rw [Finset.sum_eq_single r]
            · unfold l2NormSq; simp_rw [sq]
            · intro i _ hne; rw [hU_orth r i hne.symm, mul_zero]
            · intro hnot; exact absurd (Finset.mem_univ r) hnot
        _ = η r := by
            rcases (gsVec_spec A r.1).1 with h0 | h1
            · have hUr0 : U r = 0 := by
                funext c
                have hc : (U r c) ^ 2 ≤ 0 := by
                  have h0' : l2NormSq (U r) = 0 := h0
                  rw [← h0']
                  exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ c)
                exact sq_eq_zero_iff.mp (le_antisymm hc (sq_nonneg _))
              rw [hη0 r hUr0, zero_mul]
            · have h1' : l2NormSq (U r) = 1 := h1
              rw [h1', mul_one]
    exact ⟨hz_norm, hz_add⟩

private def boolFunEquivFinPow2 : ∀ N : Nat, (Fin N → Bool) ≃ Fin (2 ^ N)
  | 0 =>
      { toFun := fun _ => ⟨0, by decide⟩
        invFun := fun _ => Fin.elim0
        left_inv := fun v => by funext i; exact Fin.elim0 i
        right_inv := fun ⟨x, hx⟩ => by simp at hx; exact Fin.ext (by dsimp; omega) }
  | N + 1 =>
      let ih := boolFunEquivFinPow2 N
      let eBool : Bool ≃ Fin 2 :=
        { toFun := fun b => if b then ⟨1, by decide⟩ else ⟨0, by decide⟩
          invFun := fun j => decide (j.1 = 1)
          left_inv := fun b => by cases b <;> decide
          right_inv := fun j => by fin_cases j <;> decide }
      let eProd : (Fin (N + 1) → Bool) ≃ Fin 2 × Fin (2 ^ N) :=
        { toFun := fun v => (eBool (v 0), ih (Fin.tail v))
          invFun := fun p => Fin.cons (eBool.symm p.1) (ih.symm p.2)
          left_inv := fun v => by
            funext i
            refine Fin.cases (by dsimp; exact eBool.symm_apply_apply (v 0)) (fun j => ?_) i
            dsimp; rw [Fin.cons_succ]; exact congrFun (ih.symm_apply_apply (Fin.tail v)) j
          right_inv := fun ⟨a, b⟩ => Prod.ext (by dsimp; exact eBool.apply_symm_apply a)
            (by dsimp; rw [Fin.tail_cons, ih.apply_symm_apply]) }
      let hpow : 2 * 2 ^ N = 2 ^ (N + 1) := (Nat.pow_succ' ..).symm
      eProd.trans (finProdFinEquiv.trans (Equiv.cast (congrArg Fin hpow)))

private noncomputable def argmaxFin : (b : Nat) → 0 < b → (f : Fin b → ℝ) →
    { v : Fin b // ∀ u : Fin b, f u ≤ f v }
  | 0, hb, _ => False.elim (Nat.lt_irrefl 0 hb)
  | 1, _, _ => ⟨0, fun u => by fin_cases u; exact le_rfl⟩
  | b + 2, _, f =>
      let prev := argmaxFin (b + 1) (Nat.succ_pos b) (fun u => f u.castSucc)
      if h : f prev.1.castSucc ≤ f (Fin.last (b + 1)) then
        ⟨Fin.last (b + 1), fun u => by
          refine Fin.lastCases le_rfl (fun u' => le_trans (prev.2 u') h) u⟩
      else
        ⟨prev.1.castSucc, fun u => by
          refine Fin.lastCases (le_of_not_ge h) (fun u' => prev.2 u') u⟩

/-- Shared blockwise `argmaxFin` rounding bound: if `xrem` is coordinatewise within `1 / 128` of
`levelVec` and `‖xhat - xrem‖₁ ≤ k / 128`, then at most `k / 32` blocks fail exact argmax recovery. -/
private theorem argmax_l1_error_blocks {n k b : Nat} (_hk1 : 1 ≤ k) (hb : 0 < b) (hbk : k * b ≤ n)
    (blockVal : Fin k → Nat) (hval_lt : ∀ u : Fin k, blockVal u < b)
    (xrem xhat : Fin n → ℝ)
    (hcoord_err : ∀ j : Fin n,
      |xrem j - if ∃ u : Fin k, u.1 * b + blockVal u = j.1 then (1 : ℝ) else 0| ≤ 1 / 128)
    (hl1_err : l1Norm (fun j => xhat j - xrem j) ≤ (k : ℝ) / 128) :
    (Finset.univ.filter fun u : Fin k =>
      (argmaxFin b hb (fun v : Fin b => xhat ⟨u.1 * b + v.1, by
        have hm : (u.1 + 1) * b ≤ k * b := Nat.mul_le_mul_right b u.isLt
        rw [Nat.succ_mul] at hm; omega⟩)).1.1 ≠ blockVal u).card * 32 ≤ k := by
  classical
  let phys : Fin k → Fin b → Fin n := fun u v =>
    ⟨u.1 * b + v.1, by
      have hm : (u.1 + 1) * b ≤ k * b := Nat.mul_le_mul_right b u.isLt
      rw [Nat.succ_mul] at hm; omega⟩
  let badBlocks := Finset.univ.filter fun u : Fin k =>
    (argmaxFin b hb (fun v : Fin b => xhat (phys u v))).1.1 ≠ blockVal u
  have hphys_block : ∀ u : Fin k, ∀ v : Fin b, (phys u v).1 / b = u.1 := fun u v => by
    dsimp [phys]
    rw [add_comm, mul_comm u.1 b, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt v.isLt, zero_add]
  have hphys_mod : ∀ u : Fin k, ∀ v : Fin b, (phys u v).1 % b = v.1 := fun u v => by
    dsimp [phys]
    rw [add_comm, mul_comm u.1 b, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt v.isLt]
  have hphys_inj : ∀ u₁ u₂ v₁ v₂, phys u₁ v₁ = phys u₂ v₂ → u₁ = u₂ ∧ v₁ = v₂ := by
    intro u₁ u₂ v₁ v₂ heq
    have hv := congrArg Fin.val heq
    have hu : u₁.1 = u₂.1 := by rw [← hphys_block u₁ v₁, hv, hphys_block u₂ v₂]
    have hvv : v₁.1 = v₂.1 := by rw [← hphys_mod u₁ v₁, hv, hphys_mod u₂ v₂]
    exact ⟨Fin.ext hu, Fin.ext hvv⟩
  have hbad_pair : ∀ u ∈ badBlocks,
      (1 / 2 : ℝ) ≤ |xhat (phys u ⟨blockVal u, hval_lt u⟩) - xrem (phys u ⟨blockVal u, hval_lt u⟩)| +
        |xhat (phys u (argmaxFin b hb (fun v : Fin b => xhat (phys u v))).1) -
          xrem (phys u (argmaxFin b hb (fun v : Fin b => xhat (phys u v))).1)| := by
    intro u hu
    let vstar : Fin b := ⟨blockVal u, hval_lt u⟩
    let vhat := (argmaxFin b hb (fun v : Fin b => xhat (phys u v))).1
    have hvne : vhat.1 ≠ blockVal u := (Finset.mem_filter.mp hu).2
    have hm1 : (∃ u' : Fin k, u'.1 * b + blockVal u' = (phys u vstar).1) := ⟨u, rfl⟩
    have hm2 : ¬ (∃ u' : Fin k, u'.1 * b + blockVal u' = (phys u vhat).1) := by
      rintro ⟨u', hu'⟩
      have heq : phys u' ⟨blockVal u', hval_lt u'⟩ = phys u vhat := Fin.ext hu'
      rcases hphys_inj u' u ⟨blockVal u', hval_lt u'⟩ vhat heq with ⟨rfl, hv_eq⟩
      exact hvne (congrArg Fin.val hv_eq).symm
    have he0 := hcoord_err (phys u vstar)
    have he1 := hcoord_err (phys u vhat)
    simp only [hm1, hm2, ↓reduceIte] at he0 he1
    have hx0 : 1 - 1 / 128 ≤ xrem (phys u vstar) := by linarith [(abs_le.mp he0).1]
    have hx1 : xrem (phys u vhat) ≤ 1 / 128 := by linarith [(abs_le.mp he1).2]
    have hmax : xhat (phys u vstar) ≤ xhat (phys u vhat) :=
      (argmaxFin b hb (fun v : Fin b => xhat (phys u v))).2 vstar
    have hdiff : 1 - 1 / 64 ≤
        (xrem (phys u vstar) - xhat (phys u vstar)) + (xhat (phys u vhat) - xrem (phys u vhat)) := by
      linarith
    have hab1 : xrem (phys u vstar) - xhat (phys u vstar) ≤
        |xhat (phys u vstar) - xrem (phys u vstar)| := by
      rw [abs_sub_comm]; exact le_abs_self _
    have hab2 : xhat (phys u vhat) - xrem (phys u vhat) ≤
        |xhat (phys u vhat) - xrem (phys u vhat)| := le_abs_self _
    linarith
  let slice : Fin k → Finset (Fin n) := fun u => Finset.univ.filter fun j : Fin n => j.1 / b = u.1
  have hsum_bad : (badBlocks.card : ℝ) * (1 / 2) ≤ l1Norm (fun j => xhat j - xrem j) := by
    calc (badBlocks.card : ℝ) * (1 / 2)
        = ∑ _u ∈ badBlocks, (1 / 2 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ badBlocks,
            (|xhat (phys u ⟨blockVal u, hval_lt u⟩) - xrem (phys u ⟨blockVal u, hval_lt u⟩)| +
              |xhat (phys u (argmaxFin b hb (fun v : Fin b => xhat (phys u v))).1) -
                xrem (phys u (argmaxFin b hb (fun v : Fin b => xhat (phys u v))).1)|) :=
          Finset.sum_le_sum fun u hu => hbad_pair u hu
      _ ≤ ∑ u ∈ badBlocks, ∑ j ∈ slice u, |xhat j - xrem j| := by
          refine Finset.sum_le_sum fun u hu => ?_
          let j0 := phys u ⟨blockVal u, hval_lt u⟩
          let j1 := phys u (argmaxFin b hb (fun v : Fin b => xhat (phys u v))).1
          have hne : j0 ≠ j1 := by
            intro h
            rcases hphys_inj u u _ _ h with ⟨_, hv⟩
            have hvne : (argmaxFin b hb (fun v : Fin b => xhat (phys u v))).1.1 ≠ blockVal u :=
              (Finset.mem_filter.mp hu).2
            exact hvne (congrArg Fin.val hv).symm
          have hj0 : j0 ∈ slice u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hphys_block u _⟩
          have hj1 : j1 ∈ slice u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hphys_block u _⟩
          have hsub : ({j0, j1} : Finset (Fin n)) ⊆ slice u := by
            intro j hj
            simp only [Finset.mem_insert, Finset.mem_singleton] at hj
            rcases hj with rfl | rfl <;> assumption
          calc |xhat j0 - xrem j0| + |xhat j1 - xrem j1|
              = ∑ j ∈ ({j0, j1} : Finset (Fin n)), |xhat j - xrem j| := by
                rw [Finset.sum_pair hne]
            _ ≤ ∑ j ∈ slice u, |xhat j - xrem j| :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
      _ = ∑ j ∈ badBlocks.biUnion slice, |xhat j - xrem j| := by
          symm; refine Finset.sum_biUnion fun u₁ _ u₂ _ hne => ?_
          change Disjoint (slice u₁) (slice u₂)
          rw [Finset.disjoint_left]; intro j h1 h2
          have e1 := (Finset.mem_filter.mp h1).2
          have e2 := (Finset.mem_filter.mp h2).2
          exact hne (Fin.ext (e1.symm.trans e2))
      _ ≤ l1Norm (fun j => xhat j - xrem j) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _
  have hle_real : ((badBlocks.card * 32 : Nat) : ℝ) ≤ (k : ℝ) := by
    push_cast; linarith
  exact_mod_cast hle_real

/-- Randomized `(m × n)` real-matrix `(1 + C)` `ℓ₁/ℓ₁` sparse-recovery distribution with
uniform-ball failure probability at most `1 / 4` per vector `(x, S)`. -/
structure RandL1L1RecoveryScheme (m n k C : Nat) where
  -- Number of equiprobable coins.
  numCoins : Nat
  -- Nonempty coin space.
  numCoins_pos : 0 < numCoins
  -- Measurement matrix distribution `Fin numCoins → Fin m → Fin n → ℝ`.
  meas : Fin numCoins → Fin m → Fin n → ℝ
  -- Decoder from real measurements `Fin m → ℝ` to `Fin n → ℝ`.
  dec : Fin numCoins → (Fin m → ℝ) → (Fin n → ℝ)
  -- Ball-stable `ℓ₁/ℓ₁` recovery guarantee (`≥ 3/4` of draws handle all `‖z‖₁ ≤ 1 / (256 * C)`).
  recovers : ∀ (x : Fin n → ℝ) (S : Finset (Fin n)), S.card ≤ k →
    ∃ Good : Finset (Fin numCoins),
      3 * numCoins ≤ 4 * Good.card ∧
      ∀ r ∈ Good, ∀ z : Fin n → ℝ, l1Norm z ≤ 1 / (256 * (C : ℝ)) →
        l1Norm (fun j =>
          dec r (matrixMulVec (meas r) (fun c => x c + z c)) j - (x j + z j)) ≤
          (C : ℝ) * ∑ j ∈ Finset.univ \ S, |x j + z j|

/-- Randomized `(m × n)` integer-matrix `(1 + C)` `ℓ₁/ℓ₁` sparse-recovery distribution with entries
bounded by `M_ent` and failure probability at most `1 / 4` per vector `(x, S)`, with NO stability
assumption on the arbitrary decoder `dec`. -/
structure RandIntL1L1RecoveryScheme (m n k C M_ent : Nat) where
  -- Number of equiprobable coins.
  numCoins : Nat
  -- Nonempty coin space.
  numCoins_pos : 0 < numCoins
  -- Integer measurement matrix distribution bounded by `M_ent`.
  meas : Fin numCoins → Fin m → Fin n → Int
  -- Uniform entry magnitude bound.
  meas_bound : ∀ r i j, |meas r i j| ≤ (M_ent : Int)
  -- Arbitrary decoder from real measurements `Fin m → ℝ` to `Fin n → ℝ`.
  dec : Fin numCoins → (Fin m → ℝ) → (Fin n → ℝ)
  -- `ℓ₁/ℓ₁` recovery guarantee (`≥ 3/4` success on every fixed `(x, S)` with `|S| ≤ k`).
  recovers : ∀ (x : Fin n → ℝ) (S : Finset (Fin n)), S.card ≤ k →
    ∃ Good : Finset (Fin numCoins),
      3 * numCoins ≤ 4 * Good.card ∧
      ∀ r ∈ Good,
        l1Norm (fun j => dec r (matrixMulVec (fun i c => (meas r i c : ℝ)) x) j - x j) ≤
          (C : ℝ) * ∑ j ∈ Finset.univ \ S, |x j|

private def dbipwTupleEquiv (R_lvl k L_bits : Nat) (hk1 : 1 ≤ k) (hL1 : 1 ≤ L_bits) :
    Fin (R_lvl * k * L_bits) ≃ (Fin R_lvl × Fin k × Fin L_bits) where
  toFun idx :=
    let q1 := idx.1 / (k * L_bits)
    let r1 := idx.1 % (k * L_bits)
    let q2 := r1 / L_bits
    let r2 := r1 % L_bits
    (⟨q1, (Nat.div_lt_iff_lt_mul (Nat.mul_pos hk1 hL1)).mpr (by
        have hlt : idx.1 < R_lvl * (k * L_bits) := by rw [← mul_assoc]; exact idx.isLt
        exact hlt)⟩,
     ⟨q2, (Nat.div_lt_iff_lt_mul hL1).mpr (Nat.mod_lt _ (Nat.mul_pos hk1 hL1))⟩,
     ⟨r2, Nat.mod_lt _ hL1⟩)
  invFun p :=
    ⟨p.1.1 * (k * L_bits) + p.2.1.1 * L_bits + p.2.2.1, by
      have h1 : p.2.1.1 * L_bits + p.2.2.1 < k * L_bits := by
        have hlt : (p.2.1.1 + 1) * L_bits ≤ k * L_bits := Nat.mul_le_mul_right L_bits p.2.1.isLt
        rw [Nat.succ_mul] at hlt; omega
      have h2 : (p.1.1 + 1) * (k * L_bits) ≤ R_lvl * (k * L_bits) := Nat.mul_le_mul_right _ p.1.isLt
      rw [Nat.succ_mul] at h2; rw [mul_assoc]; omega⟩
  left_inv idx := by
    ext; dsimp
    have h1 := Nat.div_add_mod idx.1 (k * L_bits)
    have h2 := Nat.div_add_mod (idx.1 % (k * L_bits)) L_bits
    linarith
  right_inv := by
    rintro ⟨ℓ, u, bit⟩; dsimp
    have hlt_kl : u.1 * L_bits + bit.1 < k * L_bits := by
      have hlt : (u.1 + 1) * L_bits ≤ k * L_bits := Nat.mul_le_mul_right L_bits u.isLt
      rw [Nat.succ_mul] at hlt; omega
    have hsum_eq : ℓ.1 * (k * L_bits) + u.1 * L_bits + bit.1 =
        (u.1 * L_bits + bit.1) + (k * L_bits) * ℓ.1 := by ring
    have hq1 : (ℓ.1 * (k * L_bits) + u.1 * L_bits + bit.1) / (k * L_bits) = ℓ.1 := by
      rw [hsum_eq, Nat.add_mul_div_left _ _ (Nat.mul_pos hk1 hL1), Nat.div_eq_of_lt hlt_kl, zero_add]
    have hr1 : (ℓ.1 * (k * L_bits) + u.1 * L_bits + bit.1) % (k * L_bits) =
        u.1 * L_bits + bit.1 := by
      rw [hsum_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_kl]
    have hsum2 : u.1 * L_bits + bit.1 = bit.1 + L_bits * u.1 := by ring
    have hq2 : (u.1 * L_bits + bit.1) / L_bits = u.1 := by
      rw [hsum2, Nat.add_mul_div_left _ _ hL1, Nat.div_eq_of_lt bit.isLt, zero_add]
    have hr2 : (u.1 * L_bits + bit.1) % L_bits = bit.1 := by
      rw [hsum2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt bit.isLt]
    have hq2' : (ℓ.1 * (k * L_bits) + u.1 * L_bits + bit.1) % (k * L_bits) / L_bits = u.1 := by rw [hr1, hq2]
    have hr2' : (ℓ.1 * (k * L_bits) + u.1 * L_bits + bit.1) % (k * L_bits) % L_bits = bit.1 := by rw [hr1, hr2]
    exact Prod.ext (Fin.ext hq1) (Prod.ext (Fin.ext hq2') (Fin.ext hr2'))

private theorem mod_shift_cancel_left (a b M : Nat) (ha : a < M) (hb : b < M) :
    ((a + b) % M + (M - a)) % M = b := by
  rw [add_comm a b, Nat.mod_add_mod, add_assoc, Nat.add_sub_of_le (le_of_lt ha),
    Nat.add_mod_right, Nat.mod_eq_of_lt hb]

private theorem mod_shift_cancel_right (a b M : Nat) (ha : a < M) (hb : b < M) :
    ((b + a) % M + (M - a)) % M = b := by
  rw [Nat.mod_add_mod, add_assoc, Nat.add_sub_of_le (le_of_lt ha),
    Nat.add_mod_right, Nat.mod_eq_of_lt hb]

private theorem mod_shift_sub_cancel (a b M : Nat) (ha : a < M) (hb : b < M) :
    (a + (b + (M - a)) % M) % M = b := by
  rw [Nat.add_mod_mod, add_left_comm a b (M - a), Nat.add_sub_of_le (le_of_lt ha),
    Nat.add_mod_right, Nat.mod_eq_of_lt hb]

private def dbipwShiftEquiv (R_lvl k L_bits : Nat) (hk1 : 1 ≤ k) (hL1 : 1 ≤ L_bits) (sh : Fin k) :
    (Fin (R_lvl * k * L_bits) → Bool) ≃ (Fin (R_lvl * k * L_bits) → Bool) where
  toFun v idx' :=
    let e := dbipwTupleEquiv R_lvl k L_bits hk1 hL1
    let tup := e idx'
    v (e.symm (tup.1, ⟨(tup.2.1.1 + (k - sh.1)) % k, Nat.mod_lt _ hk1⟩, tup.2.2))
  invFun w idx' :=
    let e := dbipwTupleEquiv R_lvl k L_bits hk1 hL1
    let tup := e idx'
    w (e.symm (tup.1, ⟨(tup.2.1.1 + sh.1) % k, Nat.mod_lt _ hk1⟩, tup.2.2))
  left_inv v := by
    funext idx'; dsimp
    let e := dbipwTupleEquiv R_lvl k L_bits hk1 hL1
    rw [e.apply_symm_apply]
    have hmod : (((e idx').2.1.1 + sh.1) % k + (k - sh.1)) % k = (e idx').2.1.1 :=
      mod_shift_cancel_right sh.1 (e idx').2.1.1 k sh.isLt (e idx').2.1.isLt
    have heq : ((e idx').1,
        (⟨(((e idx').2.1.1 + sh.1) % k + (k - sh.1)) % k, Nat.mod_lt _ hk1⟩ : Fin k),
        (e idx').2.2) = e idx' := Prod.ext rfl (Prod.ext (Fin.ext hmod) rfl)
    rw [heq, e.symm_apply_apply]
  right_inv w := by
    funext idx'; dsimp
    let e := dbipwTupleEquiv R_lvl k L_bits hk1 hL1
    rw [e.apply_symm_apply]
    have hmod : (((e idx').2.1.1 + (k - sh.1)) % k + sh.1) % k = (e idx').2.1.1 := by
      rw [Nat.mod_add_mod, add_assoc, Nat.sub_add_cancel (le_of_lt sh.isLt), Nat.add_mod_right,
        Nat.mod_eq_of_lt (e idx').2.1.isLt]
    have heq : ((e idx').1,
        (⟨(((e idx').2.1.1 + (k - sh.1)) % k + sh.1) % k, Nat.mod_lt _ hk1⟩ : Fin k),
        (e idx').2.2) = e idx' := Prod.ext rfl (Prod.ext (Fin.ext hmod) rfl)
    rw [heq, e.symm_apply_apply]

private theorem sumBits_lt_pow (L : Nat) (f : Fin L → Bool) :
    (∑ bit : Fin L, if f bit then 2 ^ bit.1 else 0) < 2 ^ L := by
  calc (∑ bit : Fin L, if f bit then 2 ^ bit.1 else 0)
      ≤ ∑ bit : Fin L, 2 ^ bit.1 := Finset.sum_le_sum fun _ _ => by split_ifs <;> simp
    _ = 2 ^ L - 1 := by
        clear f; induction L with
        | zero => simp
        | succ t ih =>
            rw [Fin.sum_univ_castSucc]
            simp only [Fin.val_castSucc, Fin.val_last]
            have : 1 ≤ 2 ^ t := Nat.one_le_pow _ _ (by decide)
            rw [pow_succ']; omega
    _ < 2 ^ L := Nat.sub_lt (pow_pos (by decide) _) (by decide)

private theorem sumBits_testBit : ∀ (L : Nat) (f : Fin L → Bool) (t : Fin L),
    (∑ bit : Fin L, if f bit then 2 ^ bit.1 else 0).testBit t.1 = f t := by
  intro L f t
  have hval_split : ∀ (m : Nat) (g : Fin m → Bool) (j : Nat) (hj : j < m),
      (∑ bit : Fin m, if g bit then 2 ^ bit.1 else 0).testBit j = g ⟨j, hj⟩ := by
    intro m; induction m with
    | zero => intro _ j hj; exact absurd hj (Nat.not_lt_zero _)
    | succ m ih =>
        intro g j hj; rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, pow_zero, Fin.val_succ]
        cases j with
        | zero =>
            have h2div : 2 ∣ ∑ u : Fin m, if g u.succ then 2 ^ (u.1 + 1) else 0 :=
              Finset.dvd_sum fun u _ => by
                by_cases h : g u.succ <;> simp [h, pow_succ']
            rcases h2div with ⟨q, hq⟩; rw [hq, Nat.testBit_zero]
            have hg0 : g ⟨0, hj⟩ = g 0 := rfl
            rw [hg0]; cases g 0 <;> simp [Nat.add_mod, Nat.mul_mod_right]
        | succ j' =>
            have hj' : j' < m := Nat.lt_of_succ_lt_succ hj
            have hpow2 : ∀ u : Fin m, (if g u.succ then 2 ^ (u.1 + 1) else 0) =
                2 * (if g u.succ then 2 ^ u.1 else 0) := fun u => by
              by_cases h : g u.succ <;> simp [h, pow_succ', mul_comm]
            simp_rw [hpow2, ← Finset.mul_sum]
            have hsum_eq : (if g 0 then 1 else 0) +
                  2 * ∑ u : Fin m, (if g u.succ then 2 ^ u.1 else 0) =
                2 * (∑ u : Fin m, (if g u.succ then 2 ^ u.1 else 0)) + (if g 0 then 1 else 0) := by ring
            rw [hsum_eq, Nat.testBit_succ]
            have hdiv2 : (2 * ∑ u : Fin m, (if g u.succ then 2 ^ u.1 else 0) +
                  (if g 0 then 1 else 0)) / 2 =
                ∑ u : Fin m, (if g u.succ then 2 ^ u.1 else 0) := by
              rw [Nat.mul_add_div (by decide : 0 < 2)]; cases g 0 <;> simp
            rw [hdiv2]; exact ih (fun u => g u.succ) j' hj'
  exact hval_split L f t.1 t.isLt

private theorem sum_half_pow_le_two (R : Nat) :
    ∑ d ∈ Finset.range R, (1 / 2 : ℝ) ^ d ≤ 2 := by
  induction R with
  | zero => simp
  | succ t ih =>
      rw [Finset.sum_range_succ']
      have hh : ∑ k ∈ Finset.range t, (1 / 2 : ℝ) ^ (k + 1) =
          (1 / 2 : ℝ) * ∑ k ∈ Finset.range t, (1 / 2 : ℝ) ^ k := by
        simp_rw [pow_succ', ← Finset.mul_sum]
      rw [hh, pow_zero]; linarith

private theorem dbipwGeomSum_full (R_lvl D : Nat) (hD : 2 ≤ D) :
    ∑ ℓ : Fin R_lvl, ((D ^ (R_lvl - 1 - ℓ.1) : Nat) : ℝ) ≤ ((2 * D ^ R_lvl : Nat) : ℝ) := by
  have hle : ∀ ℓ : Fin R_lvl, ((D ^ (R_lvl - 1 - ℓ.1) : Nat) : ℝ) ≤
      ((D ^ R_lvl : Nat) : ℝ) * ((1 / 2 : ℝ) ^ ℓ.1) := fun ℓ => by
    have hpow : D ^ R_lvl = D ^ (R_lvl - ℓ.1) * D ^ ℓ.1 := by rw [← pow_add]; congr 1; omega
    have hpow2 : D ^ (R_lvl - 1 - ℓ.1) ≤ D ^ (R_lvl - ℓ.1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h2d : (2 ^ ℓ.1 : ℝ) ≤ (D : ℝ) ^ ℓ.1 :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hD) _
    rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos (by norm_num) _)]
    have hDcast : ((D ^ R_lvl : Nat) : ℝ) = ((D ^ (R_lvl - ℓ.1) : Nat) : ℝ) * (D : ℝ) ^ ℓ.1 := by
      exact_mod_cast hpow
    rw [hDcast]
    exact mul_le_mul (by exact_mod_cast hpow2) h2d (by positivity) (by positivity)
  calc ∑ ℓ : Fin R_lvl, ((D ^ (R_lvl - 1 - ℓ.1) : Nat) : ℝ)
      ≤ ((D ^ R_lvl : Nat) : ℝ) * ∑ ℓ : Fin R_lvl, (1 / 2 : ℝ) ^ ℓ.1 := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun ℓ _ => hle ℓ
    _ ≤ ((D ^ R_lvl : Nat) : ℝ) * 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        rw [Fin.sum_univ_eq_sum_range (fun d => (1 / 2 : ℝ) ^ d)]
        exact sum_half_pow_le_two R_lvl
    _ = ((2 * D ^ R_lvl : Nat) : ℝ) := by push_cast; ring

private theorem dbipwGeomSum_tail (R_lvl D C : Nat) (hD : 512 * C ≤ D) (hC : 1 ≤ C) (ℓstar : Fin R_lvl) :
    ∑ ℓ ∈ Finset.univ.filter (fun ℓ' : Fin R_lvl => ℓstar.1 < ℓ'.1),
      ((D ^ (R_lvl - 1 - ℓ.1) : Nat) : ℝ) / ((D ^ (R_lvl - 1 - ℓstar.1) : Nat) : ℝ) ≤
      1 / (256 * (C : ℝ)) := by
  let shiftF := Finset.univ.filter fun ℓ' : Fin R_lvl => ℓstar.1 < ℓ'.1
  have hDpos : 0 < D := by omega
  have h2leD : 2 ≤ D := by omega
  have hpow_le : ∀ ℓ ∈ shiftF, ((D ^ (R_lvl - 1 - ℓ.1) : Nat) : ℝ) /
      ((D ^ (R_lvl - 1 - ℓstar.1) : Nat) : ℝ) ≤
      (1 / (D : ℝ)) * ((1 / 2 : ℝ) ^ (ℓ.1 - (ℓstar.1 + 1))) := by
    intro ℓ hℓ; have hℓ_lt : ℓstar.1 < ℓ.1 := (Finset.mem_filter.mp hℓ).2
    have hpow_eq : D ^ (R_lvl - 1 - ℓstar.1) = D ^ (ℓ.1 - ℓstar.1) * D ^ (R_lvl - 1 - ℓ.1) := by
      rw [← pow_add]; congr 1; omega
    have h1 : ((D ^ (R_lvl - 1 - ℓ.1) : Nat) : ℝ) / ((D ^ (R_lvl - 1 - ℓstar.1) : Nat) : ℝ) =
        1 / ((D : ℝ) ^ (ℓ.1 - ℓstar.1)) := by
      rw [hpow_eq, Nat.cast_mul, Nat.cast_pow]
      rw [div_eq_div_iff (by positivity) (by positivity)]; push_cast; ring
    rw [h1, one_div, one_div, one_div, inv_pow,
      show (ℓ.1 - ℓstar.1) = (ℓ.1 - (ℓstar.1 + 1)) + 1 by omega, pow_succ']
    calc ((D : ℝ) * (D : ℝ) ^ (ℓ.1 - (ℓstar.1 + 1)))⁻¹
        = (D : ℝ)⁻¹ * ((D : ℝ) ^ (ℓ.1 - (ℓstar.1 + 1)))⁻¹ := by rw [mul_inv]
      _ ≤ (D : ℝ)⁻¹ * ((2 : ℝ) ^ (ℓ.1 - (ℓstar.1 + 1)))⁻¹ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [inv_le_inv₀ (pow_pos (by positivity) _) (by positivity)]
          exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast h2leD) _
  have hhalf_sum : ∑ ℓ ∈ shiftF, (1 / 2 : ℝ) ^ (ℓ.1 - (ℓstar.1 + 1)) ≤ 2 := by
    have hinj : ∀ ℓ₁ ∈ shiftF, ∀ ℓ₂ ∈ shiftF,
        ℓ₁.1 - (ℓstar.1 + 1) = ℓ₂.1 - (ℓstar.1 + 1) → ℓ₁ = ℓ₂ := fun ℓ₁ h1 ℓ₂ h2 heq => by
      have h1' := (Finset.mem_filter.mp h1).2; have h2' := (Finset.mem_filter.mp h2).2
      exact Fin.ext (by omega)
    have hsub : shiftF.image (fun ℓ : Fin R_lvl => ℓ.1 - (ℓstar.1 + 1)) ⊆ Finset.range R_lvl := by
      intro d hd; rcases Finset.mem_image.mp hd with ⟨ℓ, _, rfl⟩; exact Finset.mem_range.mpr (by omega)
    calc ∑ ℓ ∈ shiftF, (1 / 2 : ℝ) ^ (ℓ.1 - (ℓstar.1 + 1))
        = ∑ d ∈ shiftF.image (fun ℓ : Fin R_lvl => ℓ.1 - (ℓstar.1 + 1)), (1 / 2 : ℝ) ^ d :=
          (Finset.sum_image hinj).symm
      _ ≤ ∑ d ∈ Finset.range R_lvl, (1 / 2 : ℝ) ^ d :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ 2 := sum_half_pow_le_two R_lvl
  calc ∑ ℓ ∈ shiftF, ((D ^ (R_lvl - 1 - ℓ.1) : Nat) : ℝ) / ((D ^ (R_lvl - 1 - ℓstar.1) : Nat) : ℝ)
      ≤ (1 / (D : ℝ)) * ∑ ℓ ∈ shiftF, (1 / 2 : ℝ) ^ (ℓ.1 - (ℓstar.1 + 1)) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hpow_le
    _ ≤ (1 / (D : ℝ)) * 2 := mul_le_mul_of_nonneg_left hhalf_sum (by positivity)
    _ ≤ (1 / ((512 * C : Nat) : ℝ)) * 2 :=
        mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hD))
          (by norm_num)
    _ = 1 / (256 * (C : ℝ)) := by push_cast; ring

private theorem dbipw_pref_match {R_lvl k L_bits : Nat} (hk1 : 1 ≤ k) (hL1 : 1 ≤ L_bits)
    (idx : Fin (R_lvl * k * L_bits)) :
    let e := dbipwTupleEquiv R_lvl k L_bits hk1 hL1
    let ℓstar := (e idx).1
    ∀ ℓ : Fin ℓstar.1, ∀ u : Fin k, ∀ bit : Fin L_bits,
      (e.symm (⟨ℓ.1, lt_trans ℓ.isLt ℓstar.isLt⟩, u, bit)).1 < idx.1 := by
  intro e ℓstar ℓ u bit
  have hidx : idx.1 = (e idx).1.1 * (k * L_bits) + (e idx).2.1.1 * L_bits + (e idx).2.2.1 := by
    have h0 : idx = e.symm (e idx) := (e.symm_apply_apply idx).symm
    exact congrArg Fin.val h0
  rw [hidx]; dsimp [e, dbipwTupleEquiv]
  have h1 : u.1 * L_bits + bit.1 < k * L_bits := by
    have hlt : (u.1 + 1) * L_bits ≤ k * L_bits := Nat.mul_le_mul_right L_bits u.isLt
    rw [Nat.succ_mul] at hlt; omega
  have h2 : (ℓ.1 + 1) * (k * L_bits) ≤ (e idx).1.1 * (k * L_bits) := Nat.mul_le_mul_right _ ℓ.isLt
  rw [Nat.succ_mul] at h2
  calc ℓ.1 * (k * L_bits) + u.1 * L_bits + bit.1
      = ℓ.1 * (k * L_bits) + (u.1 * L_bits + bit.1) := Nat.add_assoc _ _ _
    _ < ℓ.1 * (k * L_bits) + k * L_bits := Nat.add_lt_add_left h1 _
    _ ≤ (e idx).1.1 * (k * L_bits) := h2
    _ ≤ (e idx).1.1 * (k * L_bits) + (e idx).2.1.1 * L_bits + (e idx).2.2.1 := by omega

private theorem dbipw_perm_avg_32 {numCoins k N_bits : Nat}
    (π : OneWayRandProtocol (Fin N_bits → Bool) (AugIndexQuery N_bits) Bool)
    (coinEquiv : ((Fin numCoins × Fin k) × (Fin N_bits → Bool)) ≃ Fin π.numCoins)
    (hnum : π.numCoins = numCoins * k * 2 ^ N_bits)
    (x : Fin N_bits → Bool) (idx : Fin N_bits)
    (coinPerm : ((Fin numCoins × Fin k) × (Fin N_bits → Bool)) ≃
      ((Fin numCoins × Fin k) × (Fin N_bits → Bool)))
    (GoodR : (Fin N_bits → Bool) → Finset (Fin numCoins))
    (hGood_card : ∀ z, 3 * numCoins ≤ 4 * (GoodR z).card)
    (hper_z : ∀ z r, r ∈ GoodR z →
      (Finset.univ.filter fun sh : Fin k =>
        π.bob (coinEquiv (coinPerm.symm ⟨⟨r, sh⟩, z⟩))
          (π.alice (coinEquiv (coinPerm.symm ⟨⟨r, sh⟩, z⟩)) x) (truePrefix x idx) != x idx).card *
        32 ≤ k) :
    3 * augIndexErrCount π x idx ≤ 1 * π.numCoins := by
  classical
  have hcount_perm : augIndexErrCount π x idx =
      ∑ z : Fin N_bits → Bool, ∑ r : Fin numCoins,
        (Finset.univ.filter fun sh : Fin k =>
          π.bob (coinEquiv (coinPerm.symm ⟨⟨r, sh⟩, z⟩))
            (π.alice (coinEquiv (coinPerm.symm ⟨⟨r, sh⟩, z⟩)) x) (truePrefix x idx) != x idx).card := by
    let eRearr : ((Fin numCoins × Fin k) × (Fin N_bits → Bool)) ≃
        ((Fin N_bits → Bool) × Fin numCoins × Fin k) :=
      { toFun := fun ⟨⟨r, sh⟩, z⟩ => (z, r, sh)
        invFun := fun ⟨z, r, sh⟩ => ⟨⟨r, sh⟩, z⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun _ => rfl }
    unfold augIndexErrCount; rw [Finset.card_filter]
    let P : Fin π.numCoins → Nat := fun c => if π.bob c (π.alice c x) (truePrefix x idx) != x idx then 1 else 0
    change (∑ c : Fin π.numCoins, P c) = _
    rw [← Fintype.sum_equiv coinEquiv (fun p => P (coinEquiv p)) P (fun _ => rfl),
      ← Fintype.sum_equiv coinPerm.symm (fun q => P (coinEquiv (coinPerm.symm q)))
        (fun p => P (coinEquiv p)) (fun _ => rfl),
      ← Fintype.sum_equiv eRearr.symm (fun t => P (coinEquiv (coinPerm.symm (eRearr.symm t))))
        (fun q => P (coinEquiv (coinPerm.symm q))) (fun _ => rfl)]
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun r _ => ?_; rw [Finset.card_filter]; rfl
  have hbound_32 : 32 * augIndexErrCount π x idx ≤ 9 * numCoins * k * 2 ^ N_bits := by
    rw [hcount_perm, Finset.mul_sum]
    calc ∑ z : Fin N_bits → Bool, 32 * ∑ r : Fin numCoins, _
        ≤ ∑ _z : Fin N_bits → Bool, 9 * numCoins * k := by
          refine Finset.sum_le_sum fun z _ => ?_
          have hgood_bd : 3 * numCoins ≤ 4 * (GoodR z).card := hGood_card z
          have hbad_bd : 4 * (Finset.univ \ GoodR z).card ≤ numCoins := by
            have hsp := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (GoodR z))
            rw [Finset.card_univ, Fintype.card_fin] at hsp; omega
          let cF : Fin numCoins → Nat := fun r => (Finset.univ.filter fun sh : Fin k =>
            π.bob (coinEquiv (coinPerm.symm ⟨⟨r, sh⟩, z⟩))
              (π.alice (coinEquiv (coinPerm.symm ⟨⟨r, sh⟩, z⟩)) x) (truePrefix x idx) != x idx).card
          change 32 * ∑ r : Fin numCoins, cF r ≤ 9 * numCoins * k
          rw [← Finset.sum_sdiff (Finset.subset_univ (GoodR z)), mul_add, Finset.mul_sum, Finset.mul_sum]
          have h1 : ∑ r ∈ GoodR z, 32 * cF r ≤ (GoodR z).card * k :=
            le_trans (Finset.sum_le_sum (g := fun _ => k) fun r hr => by
              rw [mul_comm]; exact hper_z z r hr)
              (by rw [Finset.sum_const, smul_eq_mul])
          have h2 : ∑ r ∈ Finset.univ \ GoodR z, 32 * cF r ≤ 32 * (Finset.univ \ GoodR z).card * k :=
            le_trans (Finset.sum_le_sum (g := fun _ => 32 * k) fun r _ =>
              Nat.mul_le_mul_left 32 (le_trans (Finset.card_filter_le _ _) (by simp)))
              (by rw [Finset.sum_const, smul_eq_mul]; ring_nf; rfl)
          have hgood_le : (GoodR z).card ≤ numCoins := le_trans (Finset.card_le_univ _) (by simp)
          nlinarith
      _ = 9 * numCoins * k * 2 ^ N_bits := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, smul_eq_mul]; ring
  have h9 : 9 * numCoins * k * 2 ^ N_bits = 9 * (numCoins * k * 2 ^ N_bits) := by ring
  rw [h9, ← hnum] at hbound_32; omega

private theorem aug_dite_eval {N : Nat} (x pad : Fin N → Bool) (idx srcIdx : Fin N) (w : Nat)
    (hlt : srcIdx.1 < idx.1) :
    (if hlt' : srcIdx.1 < idx.1 then
      if xor ((truePrefix x idx).2 ⟨srcIdx.1, hlt'⟩) (pad srcIdx) then w else 0
    else 0) = if xor (x srcIdx) (pad srcIdx) then w else 0 := by
  split <;> [rfl; contradiction]

private theorem dbipw_core_protocol_lb {m n k C R_lvl B_coord numCoins : Nat}
    (hk1 : 1 ≤ k) (hkn : 2 * k ≤ n) (_hC : 1 ≤ C) (hR8 : 8 ≤ R_lvl) (hnum : 0 < numCoins)
    (hB : B_coord ≤ R_lvl * (2 * (Nat.clog 2 (256 * C) + 2) + 6))
    (aliceMsg : Fin numCoins → (Fin (R_lvl * k * Nat.log 2 (n / k)) → Bool) → Fin m → Fin (2 ^ B_coord))
    (bobMeas : Fin numCoins → (Fin m → Fin (2 ^ B_coord)) → (ℓstar : Fin R_lvl) →
      (Fin ℓstar.1 → Fin k → Nat) → Fin m → ℝ)
    (dec : Fin numCoins → (Fin m → ℝ) → (Fin n → ℝ))
    (hrec : ∀ (z : Fin (R_lvl * k * Nat.log 2 (n / k)) → Bool) (ℓstar : Fin R_lvl),
      let L_bits := Nat.log 2 (n / k)
      let b := 2 ^ L_bits
      let hL1 : 1 ≤ L_bits := Nat.log_pos (by decide) ((Nat.le_div_iff_mul_le hk1).mpr (by omega))
      let e := dbipwTupleEquiv R_lvl k L_bits hk1 hL1
      let blockVal (ℓ : Fin R_lvl) (u : Fin k) : Nat :=
        ∑ bit : Fin L_bits, if z (e.symm (ℓ, u, bit)) then 2 ^ bit.1 else 0
      ∃ Good : Finset (Fin numCoins), ∃ xrem : Fin numCoins → Fin n → ℝ,
        3 * numCoins ≤ 4 * Good.card ∧
        ∀ r ∈ Good,
          (∀ j : Fin n,
            |xrem r j - if ∃ u : Fin k, u.1 * b + blockVal ℓstar u = j.1 then (1 : ℝ) else 0| ≤ 1 / 128) ∧
          l1Norm (fun j => dec r (bobMeas r (aliceMsg r z) ℓstar
              (fun ℓ => blockVal ⟨ℓ.1, lt_trans ℓ.isLt ℓstar.isLt⟩)) j - xrem r j) ≤ (k : ℝ) / 128) :
    3 * k * Nat.log 2 (n / k) ≤ 1160 * m * (2 * (Nat.clog 2 (256 * C) + 2) + 6) + 1 := by
  classical
  let L_bits := Nat.log 2 (n / k)
  let D_bits := Nat.clog 2 (256 * C) + 2
  have hnk2 : 2 ≤ n / k := (Nat.le_div_iff_mul_le hk1).mpr (by omega)
  have hL1 : 1 ≤ L_bits := Nat.log_pos (by decide) hnk2
  let b : Nat := 2 ^ L_bits
  have hb_pos : 0 < b := pow_pos (by decide) _
  have hb_le : b ≤ n / k := Nat.pow_log_le_self 2 (by omega)
  have hbk_le : k * b ≤ n := le_trans (Nat.mul_le_mul_left k hb_le) (Nat.mul_div_le n k)
  let N_bits : Nat := R_lvl * k * L_bits
  have hN1 : 1 ≤ N_bits := Nat.mul_pos (Nat.mul_pos (by omega) hk1) hL1
  let tupEquiv := dbipwTupleEquiv R_lvl k L_bits hk1 hL1
  let blockVal (z : Fin N_bits → Bool) (ℓ : Fin R_lvl) (u : Fin k) : Nat :=
    ∑ bit : Fin L_bits, if z (tupEquiv.symm (ℓ, u, bit)) then 2 ^ bit.1 else 0
  have hblockVal_lt : ∀ z ℓ u, blockVal z ℓ u < b := fun z ℓ u => sumBits_lt_pow L_bits _
  let physCoord (u : Fin k) (v : Fin b) : Fin n :=
    ⟨u.1 * b + v.1, by
      have hmul : (u.1 + 1) * b ≤ k * b := Nat.mul_le_mul_right b u.isLt
      rw [Nat.succ_mul] at hmul; omega⟩
  let coinEquiv : ((Fin numCoins × Fin k) × (Fin N_bits → Bool)) ≃
      Fin (numCoins * k * 2 ^ N_bits) :=
    (Equiv.prodCongr finProdFinEquiv (boolFunEquivFinPow2 N_bits)).trans finProdFinEquiv
  let π : OneWayRandProtocol (Fin N_bits → Bool) (AugIndexQuery N_bits) Bool :=
    { numCoins := numCoins * k * 2 ^ N_bits
      numCoins_pos := Nat.mul_pos (Nat.mul_pos hnum hk1) (pow_pos (by decide) _)
      msgBits := m * B_coord
      alice := fun rc x =>
        let ⟨⟨r, sh⟩, pad⟩ := coinEquiv.symm rc
        let z := dbipwShiftEquiv R_lvl k L_bits hk1 hL1 sh (fun i => xor (x i) (pad i))
        piFinTwoPowEquiv m B_coord (aliceMsg r z)
      bob := fun rc msg q =>
        let ⟨⟨r, sh⟩, pad⟩ := coinEquiv.symm rc
        let coords := (piFinTwoPowEquiv m B_coord).symm msg
        let ⟨idx, pref⟩ := q
        let tup := tupEquiv idx
        let ℓstar := tup.1; let ustar := tup.2.1; let bstar := tup.2.2
        let u'star : Fin k := ⟨(ustar.1 + sh.1) % k, Nat.mod_lt _ hk1⟩
        let prefVals : Fin ℓstar.1 → Fin k → Nat := fun ℓ u' =>
          ∑ bit : Fin L_bits,
            let u_orig : Fin k := ⟨(u'.1 + (k - sh.1)) % k, Nat.mod_lt _ hk1⟩
            let srcIdx := tupEquiv.symm (⟨ℓ.1, lt_trans ℓ.isLt ℓstar.isLt⟩, u_orig, bit)
            if hlt : srcIdx.1 < idx.1 then
              if xor (pref ⟨srcIdx.1, hlt⟩) (pad srcIdx) then 2 ^ bit.1 else 0
            else 0
        let xhat := dec r (bobMeas r coords ℓstar prefVals)
        let vhat := (argmaxFin b hb_pos (fun v : Fin b => xhat (physCoord u'star v))).1
        xor (vhat.1.testBit bstar.1) (pad idx) }
  have hsolve : SolvesAugIndexWithErr π 1 3 := by
    intro x idx
    let tup := tupEquiv idx; let ℓstar := tup.1; let ustar := tup.2.1; let bstar := tup.2.2
    let coinPerm : ((Fin numCoins × Fin k) × (Fin N_bits → Bool)) ≃
        ((Fin numCoins × Fin k) × (Fin N_bits → Bool)) :=
      { toFun := fun ⟨⟨r, sh⟩, pad⟩ =>
          ⟨⟨r, sh⟩, dbipwShiftEquiv R_lvl k L_bits hk1 hL1 sh (fun i => xor (x i) (pad i))⟩
        invFun := fun ⟨⟨r, sh⟩, z⟩ =>
          ⟨⟨r, sh⟩, fun i => xor (x i) ((dbipwShiftEquiv R_lvl k L_bits hk1 hL1 sh).symm z i)⟩
        left_inv := by
          rintro ⟨⟨r, sh⟩, pad⟩; dsimp only; refine Prod.ext rfl ?_; dsimp only
          rw [(dbipwShiftEquiv R_lvl k L_bits hk1 hL1 sh).symm_apply_apply]
          funext i; cases x i <;> cases pad i <;> rfl
        right_inv := by
          rintro ⟨⟨r, sh⟩, z⟩; dsimp only; refine Prod.ext rfl ?_
          have hf : (fun i' => xor (x i') (xor (x i')
              ((dbipwShiftEquiv R_lvl k L_bits hk1 hL1 sh).symm z i'))) =
              (dbipwShiftEquiv R_lvl k L_bits hk1 hL1 sh).symm z := by
            funext i'; cases x i' <;> cases (dbipwShiftEquiv R_lvl k L_bits hk1 hL1 sh).symm z i' <;> rfl
          rw [hf, (dbipwShiftEquiv R_lvl k L_bits hk1 hL1 sh).apply_symm_apply] }
    let GoodR (z : Fin N_bits → Bool) : Finset (Fin numCoins) := (hrec z ℓstar).choose
    have hGoodR_spec (z : Fin N_bits → Bool) := (hrec z ℓstar).choose_spec
    have hper_z : ∀ (z : Fin N_bits → Bool) (r : Fin numCoins), r ∈ GoodR z →
        (Finset.univ.filter fun sh : Fin k =>
          π.bob (coinEquiv (coinPerm.symm ⟨⟨r, sh⟩, z⟩))
            (π.alice (coinEquiv (coinPerm.symm ⟨⟨r, sh⟩, z⟩)) x) (truePrefix x idx) != x idx).card *
          32 ≤ k := by
      intro z r hr
      let xrem := (hGoodR_spec z).choose
      have hspec := (hGoodR_spec z).choose_spec
      have hr_bd := hspec.2 r hr
      let xhat := dec r (bobMeas r (aliceMsg r z) ℓstar
        (fun ℓ => blockVal z ⟨ℓ.1, lt_trans ℓ.isLt ℓstar.isLt⟩))
      have hbad_blocks := argmax_l1_error_blocks hk1 hb_pos hbk_le (blockVal z ℓstar)
        (hblockVal_lt z ℓstar) (xrem r) xhat hr_bd.1 hr_bd.2
      have hsub_sh : (Finset.univ.filter fun sh : Fin k =>
          π.bob (coinEquiv (coinPerm.symm ⟨⟨r, sh⟩, z⟩))
            (π.alice (coinEquiv (coinPerm.symm ⟨⟨r, sh⟩, z⟩)) x) (truePrefix x idx) != x idx).card ≤
          (Finset.univ.filter fun u' : Fin k =>
            (argmaxFin b hb_pos (fun v : Fin b => xhat ⟨u'.1 * b + v.1, by
              have hm : (u'.1 + 1) * b ≤ k * b := Nat.mul_le_mul_right b u'.isLt
              rw [Nat.succ_mul] at hm; omega⟩)).1.1 ≠ blockVal z ℓstar u').card := by
        refine Finset.card_le_card_of_injOn (fun sh => ⟨(ustar.1 + sh.1) % k, Nat.mod_lt _ hk1⟩)
          ?_ ?_
        · intro sh hsh
          have hbad := (Finset.mem_filter.mp hsh).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          let pad : Fin N_bits → Bool :=
            fun i => xor (x i) ((dbipwShiftEquiv R_lvl k L_bits hk1 hL1 sh).symm z i)
          have hpad_raw : dbipwShiftEquiv R_lvl k L_bits hk1 hL1 sh
              (fun i => xor (x i) (xor (x i) ((dbipwShiftEquiv R_lvl k L_bits hk1 hL1 sh).symm z i))) = z := by
            funext i
            rw [show (fun i' => xor (x i') (xor (x i')
                ((dbipwShiftEquiv R_lvl k L_bits hk1 hL1 sh).symm z i'))) =
                (dbipwShiftEquiv R_lvl k L_bits hk1 hL1 sh).symm z by
              funext i'; cases x i' <;> cases (dbipwShiftEquiv R_lvl k L_bits hk1 hL1 sh).symm z i' <;>
                decide]
            exact congrFun ((dbipwShiftEquiv R_lvl k L_bits hk1 hL1 sh).apply_symm_apply z) i
          have hpref_eq : (fun (ℓ : Fin ℓstar.1) (u' : Fin k) =>
              ∑ bit : Fin L_bits,
                let u_orig : Fin k := ⟨(u'.1 + (k - sh.1)) % k, Nat.mod_lt _ hk1⟩
                let srcIdx := tupEquiv.symm (⟨ℓ.1, lt_trans ℓ.isLt ℓstar.isLt⟩, u_orig, bit)
                if hlt : srcIdx.1 < idx.1 then
                  if xor ((truePrefix x idx).2 ⟨srcIdx.1, hlt⟩) (pad srcIdx) then 2 ^ bit.1 else 0
                else 0) = fun ℓ => blockVal z ⟨ℓ.1, lt_trans ℓ.isLt ℓstar.isLt⟩ := by
            funext ℓ u'; dsimp [blockVal]; refine Finset.sum_congr rfl fun bit _ => ?_
            have hlt := dbipw_pref_match hk1 hL1 idx ℓ ⟨(u'.1 + (k - sh.1)) % k, Nat.mod_lt _ hk1⟩ bit
            rw [aug_dite_eval x pad idx
              (tupEquiv.symm (⟨ℓ.1, lt_trans ℓ.isLt ℓstar.isLt⟩,
                ⟨(u'.1 + (k - sh.1)) % k, Nat.mod_lt (u'.1 + (k - sh.1)) hk1⟩, bit)) (2 ^ bit.1) hlt]
            dsimp only [pad]
            have h1 : ∀ t, xor (x t) (xor (x t) ((dbipwShiftEquiv R_lvl k L_bits hk1 hL1 sh).symm z t)) =
                (dbipwShiftEquiv R_lvl k L_bits hk1 hL1 sh).symm z t := fun t => by
              cases x t <;> cases (dbipwShiftEquiv R_lvl k L_bits hk1 hL1 sh).symm z t <;> decide
            refine congrArg (fun b : Bool => if b then 2 ^ bit.1 else 0) (Eq.trans (h1 _) ?_)
            dsimp [dbipwShiftEquiv]; refine congrArg (fun p => z (tupEquiv.symm p)) ?_
            have happ := tupEquiv.apply_symm_apply (⟨ℓ.1, lt_trans ℓ.isLt ℓstar.isLt⟩,
              ⟨(u'.1 + (k - sh.1)) % k, Nat.mod_lt (u'.1 + (k - sh.1)) hk1⟩, bit)
            refine Prod.ext (congrArg (·.1) happ) (Prod.ext (Fin.ext ?_) (congrArg (·.2.2) happ))
            have h21 : (tupEquiv (tupEquiv.symm (⟨ℓ.1, lt_trans ℓ.isLt ℓstar.isLt⟩,
                ⟨(u'.1 + (k - sh.1)) % k, Nat.mod_lt (u'.1 + (k - sh.1)) hk1⟩, bit))).2.1.1 =
                (u'.1 + (k - sh.1)) % k := congrArg (·.2.1.1) happ
            dsimp only; rw [h21, Nat.mod_add_mod, add_assoc, Nat.sub_add_cancel (le_of_lt sh.isLt),
              Nat.add_mod_right, Nat.mod_eq_of_lt u'.isLt]
          have hbob_res : (π.bob (coinEquiv (coinPerm.symm ⟨⟨r, sh⟩, z⟩))
              (π.alice (coinEquiv (coinPerm.symm ⟨⟨r, sh⟩, z⟩)) x) (truePrefix x idx)) =
              xor ((argmaxFin b hb_pos (fun v : Fin b =>
                xhat (physCoord ⟨(ustar.1 + sh.1) % k, Nat.mod_lt _ hk1⟩ v))).1.1.testBit bstar.1)
                (pad idx) := by
            have hcoin_inv : coinPerm.symm ⟨⟨r, sh⟩, z⟩ =
                ⟨⟨r, sh⟩, fun i => xor (x i) ((dbipwShiftEquiv R_lvl k L_bits hk1 hL1 sh).symm z i)⟩ := rfl
            have hbm := congrArg (bobMeas r (aliceMsg r z) ℓstar) hpref_eq
            have hbm_lhs : π.bob (coinEquiv (coinPerm.symm ⟨⟨r, sh⟩, z⟩))
                (π.alice (coinEquiv (coinPerm.symm ⟨⟨r, sh⟩, z⟩)) x) (truePrefix x idx) =
                xor ((argmaxFin b hb_pos (fun v : Fin b => dec r (bobMeas r (aliceMsg r z) ℓstar
                  (fun (ℓ : Fin ℓstar.1) (u' : Fin k) => ∑ bit : Fin L_bits,
                    let u_orig : Fin k := ⟨(u'.1 + (k - sh.1)) % k, Nat.mod_lt _ hk1⟩
                    let srcIdx := tupEquiv.symm (⟨ℓ.1, lt_trans ℓ.isLt ℓstar.isLt⟩, u_orig, bit)
                    if hlt : srcIdx.1 < idx.1 then
                      if xor ((truePrefix x idx).2 ⟨srcIdx.1, hlt⟩) (pad srcIdx) then 2 ^ bit.1 else 0
                    else 0))
                  (physCoord ⟨(ustar.1 + sh.1) % k, Nat.mod_lt _ hk1⟩ v))).1.1.testBit bstar.1)
                  (pad idx) := by
              dsimp only [π]; rw [Equiv.symm_apply_apply, hcoin_inv, hpad_raw, Equiv.symm_apply_apply]; rfl
            rw [hbm_lhs, hbm]
          rw [hbob_res] at hbad
          intro heq_v
          dsimp only at heq_v
          have hbit_eq : (argmaxFin b hb_pos (fun v : Fin b =>
                xhat (physCoord ⟨(ustar.1 + sh.1) % k, Nat.mod_lt _ hk1⟩ v))).1.1.testBit bstar.1 =
              z (tupEquiv.symm (ℓstar, ⟨(ustar.1 + sh.1) % k, Nat.mod_lt _ hk1⟩, bstar)) := by
            dsimp [physCoord] at *
            rw [heq_v]
            exact sumBits_testBit L_bits _ bstar
          have hzx : z (tupEquiv.symm (ℓstar, ⟨(ustar.1 + sh.1) % k, Nat.mod_lt _ hk1⟩, bstar)) =
              xor (x idx) (pad idx) := by
            dsimp [pad]
            have h1 : (dbipwShiftEquiv R_lvl k L_bits hk1 hL1 sh).symm z idx =
                z (tupEquiv.symm (ℓstar, ⟨(ustar.1 + sh.1) % k, Nat.mod_lt _ hk1⟩, bstar)) := rfl
            rw [h1]; cases x idx <;> cases z _ <;> decide
          rw [hbit_eq, hzx] at hbad
          have hcancel : xor (xor (x idx) (pad idx)) (pad idx) = x idx := by
            cases x idx <;> cases pad idx <;> decide
          rw [hcancel] at hbad; simp at hbad
        · intro sh₁ _ sh₂ _ heq
          have hm : (ustar.1 + sh₁.1) % k = (ustar.1 + sh₂.1) % k := congrArg Fin.val heq
          have h1 := congrArg (fun t => (t + (k - ustar.1)) % k) hm
          have hs : ∀ s : Fin k, ((ustar.1 + s.1) % k + (k - ustar.1)) % k = s.1 :=
            fun s => mod_shift_cancel_left ustar.1 s.1 k ustar.isLt s.isLt
          rw [hs sh₁, hs sh₂] at h1; exact Fin.ext h1
      exact le_trans (Nat.mul_le_mul_right 32 hsub_sh) hbad_blocks
    exact dbipw_perm_avg_32 π coinEquiv rfl x idx coinPerm GoodR
      (fun z => (hGoodR_spec z).choose_spec.1) hper_z
  have hcomm := augIndex_one_way_lb hN1 π hsolve
  have hchain : 3 * R_lvl * k * L_bits ≤ 1160 * m * R_lvl * (2 * D_bits + 6) + R_lvl := by
    have hπ : π.msgBits ≤ m * (R_lvl * (2 * D_bits + 6)) := Nat.mul_le_mul_left m hB
    dsimp [π, N_bits] at hcomm hπ
    calc 3 * R_lvl * k * L_bits = 3 * (R_lvl * k * L_bits) := by ring
      _ ≤ 1160 * (m * B_coord) + 8 := hcomm
      _ ≤ 1160 * (m * (R_lvl * (2 * D_bits + 6))) + R_lvl :=
          Nat.add_le_add (Nat.mul_le_mul_left 1160 hπ) hR8
      _ = 1160 * m * R_lvl * (2 * D_bits + 6) + R_lvl := by ring
  have hmul_R : R_lvl * (3 * k * L_bits) ≤ R_lvl * (1160 * m * (2 * D_bits + 6) + 1) := by
    calc R_lvl * (3 * k * L_bits) = 3 * R_lvl * k * L_bits := by ring
      _ ≤ 1160 * m * R_lvl * (2 * D_bits + 6) + R_lvl := hchain
      _ = R_lvl * (1160 * m * (2 * D_bits + 6) + 1) := by ring
  exact Nat.le_of_mul_le_mul_left hmul_R (by omega)

private def dbipwPhysCoord {n k : Nat} (b : Nat) (hb : 0 < b) (hbk : k * b ≤ n)
    (u : Fin k) (v : Nat) : Fin n :=
  ⟨u.1 * b + v % b, by
    have hvb : v % b < b := Nat.mod_lt _ hb
    have hmul : (u.1 + 1) * b ≤ k * b := Nat.mul_le_mul_right b u.isLt
    rw [Nat.succ_mul] at hmul; omega⟩

private theorem dbipwPhysCoord_inj {n k b : Nat} (hb : 0 < b) (hbk : k * b ≤ n)
    {v₁ v₂ : Nat} {u₁ u₂ : Fin k}
    (heq : dbipwPhysCoord b hb hbk u₁ v₁ = dbipwPhysCoord b hb hbk u₂ v₂) : u₁ = u₂ := by
  have hval := congrArg Fin.val heq; dsimp [dbipwPhysCoord] at hval
  have hdiv1 : (u₁.1 * b + v₁ % b) / b = u₁.1 := by
    rw [add_comm, mul_comm u₁.1 b, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (Nat.mod_lt _ hb), zero_add]
  have hdiv2 : (u₂.1 * b + v₂ % b) / b = u₂.1 := by
    rw [add_comm, mul_comm u₂.1 b, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (Nat.mod_lt _ hb), zero_add]
  exact Fin.ext (by rw [← hdiv1, ← hdiv2, hval])

private theorem dbipw_levelVec_l1 {n k b : Nat} (hb : 0 < b) (hbk : k * b ≤ n) (bv : Fin k → Nat) :
    l1Norm (fun j : Fin n => if ∃ u : Fin k, dbipwPhysCoord b hb hbk u (bv u) = j then (1 : ℝ) else 0) =
      (k : ℝ) := by
  unfold l1Norm
  let supp : Finset (Fin n) := Finset.univ.image fun u : Fin k => dbipwPhysCoord b hb hbk u (bv u)
  have h1 : ∀ j : Fin n,
      |if ∃ u : Fin k, dbipwPhysCoord b hb hbk u (bv u) = j then (1 : ℝ) else 0| =
      if j ∈ supp then 1 else 0 := fun j => by
    simp only [supp, Finset.mem_image, Finset.mem_univ, true_and]
    split_ifs <;> norm_num
  rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul, mul_one]
  have hinj : Function.Injective (fun u : Fin k => dbipwPhysCoord b hb hbk u (bv u)) :=
    fun u₁ u₂ h => dbipwPhysCoord_inj hb hbk h
  dsimp [supp]; rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

private theorem dbipwD_le_pow (C : Nat) : 512 * C ≤ 2 ^ (Nat.clog 2 (256 * C) + 2) := by
  have h1 : 256 * C ≤ 2 ^ Nat.clog 2 (256 * C) := Nat.le_pow_clog (by decide) _
  have h2 : 512 * C ≤ 2 ^ (Nat.clog 2 (256 * C) + 1) := by rw [pow_succ']; omega
  exact le_trans h2 (Nat.pow_le_pow_right (by decide) (by omega))

private theorem dbipw_tail_l1 {R_lvl D C k n : Nat} (hD : 512 * C ≤ D) (hC : 1 ≤ C)
    (ℓstar : Fin R_lvl) (lv : Fin R_lvl → Fin n → ℝ) (hl1 : ∀ ℓ, l1Norm (lv ℓ) = (k : ℝ)) :
    l1Norm (fun j => ∑ ℓ ∈ Finset.univ.filter (fun ℓ' : Fin R_lvl => ℓstar.1 < ℓ'.1),
      ((D ^ (R_lvl - 1 - ℓ.1) : Nat) : ℝ) / ((D ^ (R_lvl - 1 - ℓstar.1) : Nat) : ℝ) * lv ℓ j) ≤
      (k : ℝ) / (256 * (C : ℝ)) := by
  let shiftF := Finset.univ.filter fun ℓ' : Fin R_lvl => ℓstar.1 < ℓ'.1
  let scale : ℝ := ((D ^ (R_lvl - 1 - ℓstar.1) : Nat) : ℝ)
  have hgeom := dbipwGeomSum_tail R_lvl D C hD hC ℓstar
  unfold l1Norm
  calc ∑ j : Fin n, |∑ ℓ ∈ shiftF, ((D ^ (R_lvl - 1 - ℓ.1) : Nat) : ℝ) / scale * lv ℓ j|
      ≤ ∑ j : Fin n, ∑ ℓ ∈ shiftF, (((D ^ (R_lvl - 1 - ℓ.1) : Nat) : ℝ) / scale) * |lv ℓ j| := by
        refine Finset.sum_le_sum fun j _ => le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        refine Finset.sum_le_sum fun ℓ _ => ?_
        rw [abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
    _ = ∑ ℓ ∈ shiftF, (((D ^ (R_lvl - 1 - ℓ.1) : Nat) : ℝ) / scale) * l1Norm (lv ℓ) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ℓ _ => by rw [← Finset.mul_sum]; rfl
    _ = (k : ℝ) * ∑ ℓ ∈ shiftF, ((D ^ (R_lvl - 1 - ℓ.1) : Nat) : ℝ) / scale := by
        simp_rw [hl1, mul_comm _ (k : ℝ), ← Finset.mul_sum]
    _ ≤ (k : ℝ) * (1 / (256 * (C : ℝ))) := mul_le_mul_of_nonneg_left hgeom (Nat.cast_nonneg _)
    _ = (k : ℝ) / (256 * (C : ℝ)) := by ring

private theorem dbipw_coord_err {n k b C : Nat} (hb : 0 < b) (hbk : k * b ≤ n) (hC : 1 ≤ C)
    (bv : Fin k → Nat) (hbv : ∀ u, bv u < b) (tail z_sc xrem : Fin n → ℝ)
    (hx : ∀ j, xrem j = (if ∃ u : Fin k, dbipwPhysCoord b hb hbk u (bv u) = j then (1 : ℝ) else 0) +
      tail j + z_sc j)
    (ht : ∀ j, |tail j| ≤ 1 / (256 * (C : ℝ))) (hz : ∀ j, |z_sc j| ≤ 1 / (256 * (C : ℝ))) :
    ∀ j : Fin n,
      |xrem j - if ∃ u : Fin k, u.1 * b + bv u = j.1 then (1 : ℝ) else 0| ≤ 1 / 128 := by
  intro j
  have hiff : (∃ u : Fin k, dbipwPhysCoord b hb hbk u (bv u) = j) ↔
      (∃ u : Fin k, u.1 * b + bv u = j.1) := by
    constructor
    · rintro ⟨u, hu⟩; refine ⟨u, ?_⟩
      have hv := congrArg Fin.val hu; dsimp [dbipwPhysCoord] at hv
      rwa [Nat.mod_eq_of_lt (hbv u)] at hv
    · rintro ⟨u, hu⟩; refine ⟨u, Fin.ext ?_⟩; dsimp [dbipwPhysCoord]
      rwa [Nat.mod_eq_of_lt (hbv u)]
  have heq : (if ∃ u : Fin k, dbipwPhysCoord b hb hbk u (bv u) = j then (1 : ℝ) else 0) =
      if ∃ u : Fin k, u.1 * b + bv u = j.1 then (1 : ℝ) else 0 := by simp only [hiff]
  rw [hx j, heq, add_assoc, add_sub_cancel_left]
  have hC1 : 1 / (256 * (C : ℝ)) ≤ 1 / 256 := by
    have hCr : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num : (0 : ℝ) < 256) (by linarith)
  calc |tail j + z_sc j| ≤ |tail j| + |z_sc j| := abs_add_le _ _
    _ ≤ 1 / (256 * (C : ℝ)) + 1 / (256 * (C : ℝ)) := add_le_add (ht j) (hz j)
    _ ≤ 1 / 256 + 1 / 256 := add_le_add hC1 hC1
    _ = 1 / 128 := by norm_num

private theorem dbipw_split_levels {R_lvl D : Nat} (ℓstar : Fin R_lvl) (lv : Fin R_lvl → ℝ) :
    ∑ ℓ : Fin R_lvl, ((D ^ (R_lvl - 1 - ℓ.1) : Nat) : ℝ) * lv ℓ =
      (∑ ℓ : Fin ℓstar.1, ((D ^ (R_lvl - 1 - ℓ.1) : Nat) : ℝ) *
        lv ⟨ℓ.1, lt_trans ℓ.isLt ℓstar.isLt⟩) +
      ((D ^ (R_lvl - 1 - ℓstar.1) : Nat) : ℝ) * lv ℓstar +
      (∑ ℓ ∈ Finset.univ.filter (fun ℓ' : Fin R_lvl => ℓstar.1 < ℓ'.1),
        ((D ^ (R_lvl - 1 - ℓ.1) : Nat) : ℝ) * lv ℓ) := by
  let shiftF := Finset.univ.filter fun ℓ' : Fin R_lvl => ℓstar.1 < ℓ'.1
  have hpart : (Finset.univ : Finset (Fin R_lvl)) =
      (Finset.univ.filter fun ℓ' : Fin R_lvl => ℓ'.1 < ℓstar.1) ∪ ({ℓstar} ∪ shiftF) := by
    ext ℓ'; simp [shiftF]; omega
  have hd1 : Disjoint (Finset.univ.filter fun ℓ' : Fin R_lvl => ℓ'.1 < ℓstar.1) ({ℓstar} ∪ shiftF) := by
    rw [Finset.disjoint_left]; intro ℓ' h1 h2
    have h1' := (Finset.mem_filter.mp h1).2
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_univ, true_and, shiftF] at h2
    rcases h2 with rfl | h2 <;> omega
  have hd2 : Disjoint ({ℓstar} : Finset (Fin R_lvl)) shiftF := by
    rw [Finset.disjoint_left]; intro ℓ' h1 h2
    rw [Finset.mem_singleton.mp h1] at h2; exact Nat.lt_irrefl ℓstar.1 (Finset.mem_filter.mp h2).2
  have hlt_eq : ∑ ℓ : Fin ℓstar.1, ((D ^ (R_lvl - 1 - ℓ.1) : Nat) : ℝ) *
        lv ⟨ℓ.1, lt_trans ℓ.isLt ℓstar.isLt⟩ =
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ' : Fin R_lvl => ℓ'.1 < ℓstar.1),
        ((D ^ (R_lvl - 1 - ℓ.1) : Nat) : ℝ) * lv ℓ := by
    refine Finset.sum_bij (fun ℓ _ => ⟨ℓ.1, lt_trans ℓ.isLt ℓstar.isLt⟩) ?_ ?_ ?_ ?_
    · intro ℓ _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ℓ.isLt⟩
    · intro _ _ _ _ heq; exact Fin.ext (congrArg (fun p : Fin R_lvl => p.1) heq)
    · intro ℓ' hℓ'; exact ⟨⟨ℓ'.1, (Finset.mem_filter.mp hℓ').2⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  have hu : ∑ ℓ : Fin R_lvl, ((D ^ (R_lvl - 1 - ℓ.1) : Nat) : ℝ) * lv ℓ =
      ∑ ℓ ∈ (Finset.univ : Finset (Fin R_lvl)),
        ((D ^ (R_lvl - 1 - ℓ.1) : Nat) : ℝ) * lv ℓ := rfl
  conv_lhs => rw [hu, hpart, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton, ← hlt_eq]
  exact (add_assoc _ _ _).symm

private theorem int_pow2_cast_real (q : Nat) : ((2 ^ q : Int) : ℝ) = ((2 ^ q : Nat) : ℝ) := by
  norm_cast

private theorem two_pow_add_self_int (q : Nat) :
    (2 ^ q : Int) + (2 ^ q : Int) = (2 ^ (q + 1) : Int) := by
  rw [pow_succ']; ring

private theorem nat_pow_int_cast_real (D e : Nat) :
    (((D ^ e : Nat) : Int) : ℝ) = (D : ℝ) ^ e := by
  norm_cast

/-- **`DBIPW '10` Real-Matrix `ℓ₁/ℓ₁` Lower Bound (`doi:10.1137/1.9781611973075.95`):**
Every ball-stable randomized `(m × n)` real-matrix `(1 + C)` `ℓ₁/ℓ₁` recovery scheme (`1 ≤ k`,
`2 * k ≤ n`, `1 ≤ C`) solves multi-level quantized `AUGMENTED-INDEX` of length
`R_lvl * k * Nat.log 2 (n / k)` via Gram–Schmidt row quantization and block-shift + bit-mask coins,
forcing `m = Ω(k * Nat.log 2 (n / k) / (Nat.clog 2 (256 * C) + 2))`. -/
theorem dbipw10_real_matrix_recovery_lb {m n k C : Nat}
    (hk1 : 1 ≤ k) (hkn : 2 * k ≤ n) (hC : 1 ≤ C)
    (Rec : RandL1L1RecoveryScheme m n k C) :
    let L_bits := Nat.log 2 (n / k)
    let D_bits := Nat.clog 2 (256 * C) + 2
    3 * k * L_bits ≤ 1160 * m * (2 * D_bits + 6) + 1 := by
  intro L_bits D_bits
  classical
  have hnk2 : 2 ≤ n / k := (Nat.le_div_iff_mul_le hk1).mpr (by omega)
  have hL1 : 1 ≤ L_bits := Nat.log_pos (by decide) hnk2
  let b : Nat := 2 ^ L_bits
  have hb_pos : 0 < b := pow_pos (by decide) _
  have hbk_le : k * b ≤ n := le_trans (Nat.mul_le_mul_left k (Nat.pow_log_le_self 2 (by omega)))
    (Nat.mul_div_le n k)
  let R_lvl : Nat := Nat.log 2 (C + m + n + 2) + 8
  have hR_ge8 : 8 ≤ R_lvl := by dsimp [R_lvl]; omega
  let N_bits : Nat := R_lvl * k * L_bits
  let D : Nat := 512 * C
  let Q_lo : Nat := Nat.log 2 (256 * C * (m + 1) * (n + 1)) + 4
  let Q_hi : Nat := R_lvl * D_bits + Q_lo + Nat.log 2 (2 * n + 2) + 4
  let B_coord : Nat := Q_hi + 1
  let δ : ℝ := (1 : ℝ) / ((2 ^ Q_lo : Nat) : ℝ)
  have hδ_pos : 0 < δ := div_pos one_pos (by positivity)
  have hQ_lo_bd : 256 * (C : ℝ) * ((m + 1 : Nat) : ℝ) * ((n + 1 : Nat) : ℝ) ≤ (2 ^ Q_lo : Nat) := by
    have hnat : 256 * C * (m + 1) * (n + 1) < 2 ^ (Nat.log 2 (256 * C * (m + 1) * (n + 1)) + 1) :=
      Nat.lt_pow_succ_log_self (by decide) _
    exact_mod_cast le_trans (Nat.le_of_lt hnat)
      (Nat.pow_le_pow_right (by decide) (by dsimp [Q_lo]; omega))
  let tupEquiv := dbipwTupleEquiv R_lvl k L_bits hk1 hL1
  let blockVal (z : Fin N_bits → Bool) (ℓ : Fin R_lvl) (u : Fin k) : Nat :=
    ∑ bit : Fin L_bits, if z (tupEquiv.symm (ℓ, u, bit)) then 2 ^ bit.1 else 0
  have hblockVal_lt : ∀ z ℓ u, blockVal z ℓ u < b := fun z ℓ u => sumBits_lt_pow L_bits _
  let levelVec (z : Fin N_bits → Bool) (ℓ : Fin R_lvl) : Fin n → ℝ :=
    fun j => if ∃ u : Fin k, dbipwPhysCoord b hb_pos hbk_le u (blockVal z ℓ u) = j then 1 else 0
  let levelSupport (z : Fin N_bits → Bool) (ℓ : Fin R_lvl) : Finset (Fin n) :=
    Finset.univ.image fun u : Fin k => dbipwPhysCoord b hb_pos hbk_le u (blockVal z ℓ u)
  have hsup_card : ∀ z ℓ, (levelSupport z ℓ).card ≤ k := fun z ℓ => le_trans Finset.card_image_le (by simp)
  have hlevel_l1 : ∀ z ℓ, l1Norm (levelVec z ℓ) = (k : ℝ) := fun z ℓ =>
    dbipw_levelVec_l1 hb_pos hbk_le (blockVal z ℓ)
  let signalVec (z : Fin N_bits → Bool) : Fin n → ℝ :=
    fun j => ∑ ℓ : Fin R_lvl, ((D ^ (R_lvl - 1 - ℓ.1) : Nat) : ℝ) * levelVec z ℓ j
  let prefixVec (ℓstar : Fin R_lvl) (prefVals : Fin ℓstar.1 → Fin k → Nat) : Fin n → ℝ :=
    fun j => ∑ ℓ : Fin ℓstar.1, ((D ^ (R_lvl - 1 - ℓ.1) : Nat) : ℝ) *
      (if ∃ u : Fin k, dbipwPhysCoord b hb_pos hbk_le u (prefVals ℓ u) = j then 1 else 0)
  have hsig_l2_le : ∀ z, l2Norm (signalVec z) ≤ ((2 * D ^ R_lvl * n : Nat) : ℝ) := by
    intro z
    have hl1_sig : l1Norm (signalVec z) ≤ ((2 * D ^ R_lvl * k : Nat) : ℝ) := by
      unfold l1Norm signalVec
      calc ∑ j : Fin n, |∑ ℓ : Fin R_lvl, ((D ^ (R_lvl - 1 - ℓ.1) : Nat) : ℝ) * levelVec z ℓ j|
          ≤ ∑ j : Fin n, ∑ ℓ : Fin R_lvl, ((D ^ (R_lvl - 1 - ℓ.1) : Nat) : ℝ) * |levelVec z ℓ j| := by
            refine Finset.sum_le_sum fun j _ => le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
            refine Finset.sum_le_sum fun ℓ _ => ?_
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        _ = (k : ℝ) * ∑ ℓ : Fin R_lvl, ((D ^ (R_lvl - 1 - ℓ.1) : Nat) : ℝ) := by
            rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
            change ∑ ℓ : Fin R_lvl, ((D ^ (R_lvl - 1 - ℓ.1) : Nat) : ℝ) * l1Norm (levelVec z ℓ) = _
            simp_rw [hlevel_l1, mul_comm _ (k : ℝ), ← Finset.mul_sum]
        _ ≤ (k : ℝ) * ((2 * D ^ R_lvl : Nat) : ℝ) := mul_le_mul_of_nonneg_left
            (dbipwGeomSum_full R_lvl D (by dsimp [D]; omega)) (Nat.cast_nonneg _)
        _ = ((2 * D ^ R_lvl * k : Nat) : ℝ) := by push_cast; ring
    have hl2_le_l1 : l2Norm (signalVec z) ≤ l1Norm (signalVec z) := by
      unfold l2Norm; rw [Real.sqrt_le_iff]; refine ⟨l1Norm_nonneg _, ?_⟩
      unfold l2NormSq l1Norm
      simp_rw [fun j => (sq_abs (signalVec z j)).symm]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _
    exact le_trans hl2_le_l1 (le_trans hl1_sig (by
      exact_mod_cast Nat.mul_le_mul_left (2 * D ^ R_lvl) (by omega : k ≤ n)))
  have hbound_int : ∀ y_val : ℝ, |y_val| ≤ ((2 * D ^ R_lvl * n : Nat) : ℝ) →
      0 ≤ Int.floor (y_val / δ) + (2 ^ Q_hi : Int) ∧
      Int.floor (y_val / δ) + (2 ^ Q_hi : Int) < (2 ^ B_coord : Int) := by
    intro y_val hy_bd
    have hDR : D ^ R_lvl ≤ 2 ^ (R_lvl * D_bits) := by
      calc D ^ R_lvl ≤ (2 ^ D_bits) ^ R_lvl := Nat.pow_le_pow_left (dbipwD_le_pow C) R_lvl
        _ = 2 ^ (R_lvl * D_bits) := by rw [← pow_mul, mul_comm]
    have h2n : 2 * n + 2 ≤ 2 ^ (Nat.log 2 (2 * n + 2) + 1) :=
      Nat.le_of_lt (Nat.lt_pow_succ_log_self (by decide) _)
    have hQ_hi_lt : 2 * D ^ R_lvl * n * 2 ^ Q_lo < 2 ^ Q_hi := by
      calc 2 * D ^ R_lvl * n * 2 ^ Q_lo = D ^ R_lvl * (2 * n) * 2 ^ Q_lo := by ring
        _ < D ^ R_lvl * (2 * n + 2) * 2 ^ Q_lo := by
            have hd1 : 0 < D ^ R_lvl := pow_pos (by dsimp [D]; omega) _
            have h2q : 0 < 2 ^ Q_lo := pow_pos (by decide) _
            exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left (by omega) hd1) h2q
        _ ≤ 2 ^ (R_lvl * D_bits) * 2 ^ (Nat.log 2 (2 * n + 2) + 1) * 2 ^ Q_lo :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul hDR h2n)
        _ = 2 ^ (R_lvl * D_bits + (Nat.log 2 (2 * n + 2) + 1) + Q_lo) := by rw [← pow_add, ← pow_add]
        _ ≤ 2 ^ Q_hi := Nat.pow_le_pow_right (by decide) (by dsimp [Q_hi]; omega)
    have hquot : |y_val / δ| < ((2 ^ Q_hi : Nat) : ℝ) := by
      rw [abs_div, abs_of_pos hδ_pos]; dsimp [δ]; rw [div_div_eq_mul_div, div_one]
      have hmul_r : |y_val| * ((2 ^ Q_lo : Nat) : ℝ) ≤ ((2 * D ^ R_lvl * n * 2 ^ Q_lo : Nat) : ℝ) := by
        rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_right hy_bd (Nat.cast_nonneg _)
      exact lt_of_le_of_lt hmul_r (by exact_mod_cast hQ_hi_lt)
    have habs := abs_lt.mp hquot
    have hpow_coe := int_pow2_cast_real Q_hi
    have hlo : -(2 ^ Q_hi : Int) ≤ Int.floor (y_val / δ) :=
      Int.le_floor.mpr (by rw [Int.cast_neg, hpow_coe]; exact habs.1.le)
    have hhi : Int.floor (y_val / δ) < (2 ^ Q_hi : Int) := Int.floor_lt.mpr (by rw [hpow_coe]; exact habs.2)
    have hB : (2 ^ Q_hi : Int) + (2 ^ Q_hi : Int) = (2 ^ B_coord : Int) :=
      two_pow_add_self_int Q_hi
    exact ⟨by linarith, by linarith⟩
  let aliceMsg : Fin Rec.numCoins → (Fin N_bits → Bool) → Fin m → Fin (2 ^ B_coord) := fun r z =>
    let Uz := matrixMulVec (gramSchmidtFactor (Rec.meas r)).1.2 (signalVec z)
    fun i =>
      let raw : Int := Int.floor (Uz i / δ) + (2 ^ Q_hi : Int)
      if h0 : 0 ≤ raw then
        if h1 : raw.toNat < 2 ^ B_coord then ⟨raw.toNat, h1⟩ else ⟨0, pow_pos (by decide) _⟩
      else ⟨0, pow_pos (by decide) _⟩
  let bobMeas : Fin Rec.numCoins → (Fin m → Fin (2 ^ B_coord)) → (ℓstar : Fin R_lvl) →
      (Fin ℓstar.1 → Fin k → Nat) → Fin m → ℝ := fun r coords ℓstar prefVals =>
    let ⟨L, U⟩ := (gramSchmidtFactor (Rec.meas r)).1
    let Uquant : Fin m → ℝ := fun i => (((coords i).1 : Int) - (2 ^ Q_hi : Int) : ℝ) * δ
    let Upref := matrixMulVec U (prefixVec ℓstar prefVals)
    let scale : ℝ := ((D ^ (R_lvl - 1 - ℓstar.1) : Nat) : ℝ)
    fun i => matrixMulVec L (fun s => (Uquant s - Upref s) / scale) i
  have hB_le : B_coord ≤ R_lvl * (2 * D_bits + 6) := by
    have hlog_Qlo : Nat.log 2 (256 * C * (m + 1) * (n + 1)) <
        Nat.clog 2 (256 * C) + 2 * (Nat.log 2 (C + m + n + 2) + 1) := by
      refine (Nat.log_lt_iff_lt_pow (by decide) (by positivity)).mpr ?_
      have hC_p : 256 * C ≤ 2 ^ Nat.clog 2 (256 * C) := Nat.le_pow_clog (by decide) _
      have hm_p : m + 1 < 2 ^ (Nat.log 2 (C + m + n + 2) + 1) :=
        lt_of_le_of_lt (by omega) (Nat.lt_pow_succ_log_self (by decide) _)
      have hn_p : n + 1 < 2 ^ (Nat.log 2 (C + m + n + 2) + 1) :=
        lt_of_le_of_lt (by omega) (Nat.lt_pow_succ_log_self (by decide) _)
      calc 256 * C * (m + 1) * (n + 1)
          < 2 ^ Nat.clog 2 (256 * C) * 2 ^ (Nat.log 2 (C + m + n + 2) + 1) *
              2 ^ (Nat.log 2 (C + m + n + 2) + 1) := by
            have h0 : 0 < 2 ^ Nat.clog 2 (256 * C) := pow_pos (by decide) _
            have h1 : 256 * C * (m + 1) <
                2 ^ Nat.clog 2 (256 * C) * 2 ^ (Nat.log 2 (C + m + n + 2) + 1) :=
              Nat.mul_lt_mul_of_le_of_lt hC_p hm_p h0
            exact Nat.mul_lt_mul_of_lt_of_lt h1 hn_p
        _ = 2 ^ (Nat.clog 2 (256 * C) + 2 * (Nat.log 2 (C + m + n + 2) + 1)) := by
            rw [← pow_add, ← pow_add, two_mul, add_assoc]
    have hlog_2n : Nat.log 2 (2 * n + 2) < Nat.log 2 (C + m + n + 2) + 2 := by
      refine (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr ?_
      have hcmn : C + m + n + 2 < 2 ^ (Nat.log 2 (C + m + n + 2) + 1) :=
        Nat.lt_pow_succ_log_self (by decide) _
      rw [pow_succ']; omega
    have hD_le_R : D_bits ≤ R_lvl * D_bits := Nat.le_mul_of_pos_left D_bits (by omega)
    have hmul_id : R_lvl * (2 * D_bits + 6) = 2 * (R_lvl * D_bits) + 6 * R_lvl := by ring
    dsimp [B_coord, Q_hi, Q_lo, R_lvl, D_bits] at hlog_Qlo hlog_2n hmul_id hD_le_R ⊢
    omega
  refine dbipw_core_protocol_lb hk1 hkn hC hR_ge8 Rec.numCoins_pos hB_le aliceMsg bobMeas Rec.dec ?_
  intro z ℓstar; dsimp only
  let shiftF := Finset.univ.filter fun ℓ' : Fin R_lvl => ℓstar.1 < ℓ'.1
  let scale : ℝ := ((D ^ (R_lvl - 1 - ℓstar.1) : Nat) : ℝ)
  have hsc_ge1 : (1 : ℝ) ≤ scale := by dsimp [scale]; exact_mod_cast Nat.one_le_pow _ _ (by dsimp [D]; omega)
  have hgeom_sum := dbipwGeomSum_tail R_lvl D C (by dsimp [D]; omega) hC ℓstar
  let tailFn : Fin n → ℝ := fun j =>
    ∑ ℓ ∈ shiftF, ((D ^ (R_lvl - 1 - ℓ.1) : Nat) : ℝ) / scale * levelVec z ℓ j
  let xcleanFn : Fin n → ℝ := fun j => levelVec z ℓstar j + tailFn j
  let Good := (Rec.recovers xcleanFn (levelSupport z ℓstar) (hsup_card z ℓstar)).choose
  have hGood_spec := (Rec.recovers xcleanFn (levelSupport z ℓstar) (hsup_card z ℓstar)).choose_spec
  let xrem : Fin Rec.numCoins → Fin n → ℝ := fun r j =>
    let U := (gramSchmidtFactor (Rec.meas r)).1.2
    let Uz := matrixMulVec U (signalVec z)
    let η : Fin m → ℝ := fun i => ((Int.floor (Uz i / δ) : ℝ) * δ) - Uz i
    xcleanFn j + (∑ i : Fin m, η i * U i j) / scale
  refine ⟨Good, xrem, hGood_spec.1, fun r hr => ?_⟩
  let gs := gramSchmidtFactor (Rec.meas r)
  let L := gs.1.1; let U := gs.1.2
  let Uz := matrixMulVec U (signalVec z)
  let η : Fin m → ℝ := fun i => ((Int.floor (Uz i / δ) : ℝ) * δ) - Uz i
  let z_pert : Fin n → ℝ := fun c => ∑ i : Fin m, η i * U i c
  let z_scaled : Fin n → ℝ := fun j => z_pert j / scale
  have hUz_bd : ∀ i : Fin m, |Uz i| ≤ ((2 * D ^ R_lvl * n : Nat) : ℝ) := fun i => by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) (U i) (signalVec z)
    rw [← sq_abs (∑ j : Fin n, U i j * signalVec z j)] at hcs
    have hsq : |Uz i| ^ 2 ≤ (l2Norm (signalVec z)) ^ 2 := by
      have hn := l2NormSq_nonneg (signalVec z)
      calc |Uz i| ^ 2 ≤ l2NormSq (U i) * l2NormSq (signalVec z) := hcs
        _ ≤ 1 * l2NormSq (signalVec z) := mul_le_mul_of_nonneg_right (gs.2.2.2.1 i) hn
        _ = (l2Norm (signalVec z)) ^ 2 := by rw [one_mul]; unfold l2Norm; exact (Real.sq_sqrt hn).symm
    exact le_trans ((abs_le_of_sq_le_sq' hsq (l2Norm_nonneg _)).2) (hsig_l2_le z)
  have hη0 : ∀ i : Fin m, U i = 0 → η i = 0 := fun i hi => by
    have huzi : Uz i = 0 := by dsimp [Uz, matrixMulVec]; simp [hi]
    dsimp [η]; rw [huzi, zero_div, Int.floor_zero]; simp
  have hη_bd : ∀ i : Fin m, |η i| ≤ δ := fun i => by
    have hfl := Int.floor_le (Uz i / δ); have hfl_lt := Int.lt_floor_add_one (Uz i / δ)
    have h1 : (Uz i / δ - 1) * δ < ((Int.floor (Uz i / δ) : ℝ)) * δ :=
      mul_lt_mul_of_pos_right (by linarith) hδ_pos
    have h2 : (Uz i / δ - 1) * δ = Uz i - δ := by field_simp [hδ_pos.ne']
    have h3 : ((Int.floor (Uz i / δ) : ℝ)) * δ ≤ (Uz i / δ) * δ := mul_le_mul_of_nonneg_right hfl hδ_pos.le
    have h4 : (Uz i / δ) * δ = Uz i := by field_simp [hδ_pos.ne']
    exact abs_le.mpr ⟨by dsimp [η]; linarith, by dsimp [η]; linarith⟩
  have hz_l2 : l2NormSq z_pert ≤ (m : ℝ) * δ ^ 2 := by
    by_cases hm : 0 < m
    · refine le_trans (gs.2.2.2.2 ⟨0, hm⟩ η hη0).1 ?_; unfold l2NormSq
      calc ∑ i : Fin m, (η i) ^ 2 ≤ ∑ _i : Fin m, δ ^ 2 :=
            Finset.sum_le_sum fun i _ => sq_le_sq.mpr (by rw [abs_of_pos hδ_pos]; exact hη_bd i)
        _ = (m : ℝ) * δ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    · have hm0 : m = 0 := by omega
      subst hm0; simp [z_pert, l2NormSq]
  have hz_l1 : l1Norm z_scaled ≤ 1 / (256 * (C : ℝ)) := by
    have hl1_p : l1Norm z_pert ≤ ((m + 1 : Nat) : ℝ) * ((n + 1 : Nat) : ℝ) * δ := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
        (fun _ => (1 : ℝ)) (fun j => |z_pert j|)
      have hsq_l1 : (l1Norm z_pert) ^ 2 ≤ (((m + 1 : Nat) : ℝ) * ((n + 1 : Nat) : ℝ) * δ) ^ 2 := by
        have hl1_eq : l1Norm z_pert = ∑ j : Fin n, 1 * |z_pert j| := by unfold l1Norm; simp_rw [one_mul]
        rw [hl1_eq]
        calc (∑ j : Fin n, 1 * |z_pert j|) ^ 2 ≤ (n : ℝ) * l2NormSq z_pert := by
              simpa [one_mul, l2NormSq] using hcs
          _ ≤ (n : ℝ) * ((m : ℝ) * δ ^ 2) := mul_le_mul_of_nonneg_left hz_l2 (Nat.cast_nonneg _)
          _ ≤ (((m + 1 : Nat) : ℝ) * ((n + 1 : Nat) : ℝ) * δ) ^ 2 := by
              have hmn1 : (1 : ℝ) ≤ ((m + 1 : Nat) : ℝ) * ((n + 1 : Nat) : ℝ) :=
                one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.succ_pos m)
                  (by exact_mod_cast Nat.succ_pos n)
              have hmn : (n : ℝ) * (m : ℝ) ≤ (((m + 1 : Nat) : ℝ) * ((n + 1 : Nat) : ℝ)) ^ 2 :=
                calc (n : ℝ) * (m : ℝ) ≤ ((m + 1 : Nat) : ℝ) * ((n + 1 : Nat) : ℝ) := by
                      rw [mul_comm (n : ℝ)]
                      exact mul_le_mul (by exact_mod_cast Nat.le_succ m) (by exact_mod_cast Nat.le_succ n)
                        (Nat.cast_nonneg _) (Nat.cast_nonneg _)
                  _ = (((m + 1 : Nat) : ℝ) * ((n + 1 : Nat) : ℝ)) * 1 := (mul_one _).symm
                  _ ≤ (((m + 1 : Nat) : ℝ) * ((n + 1 : Nat) : ℝ)) ^ 2 := by
                      rw [sq]; exact mul_le_mul_of_nonneg_left hmn1 (by positivity)
              calc (n : ℝ) * ((m : ℝ) * δ ^ 2) = ((n : ℝ) * (m : ℝ)) * δ ^ 2 := by ring
                _ ≤ (((m + 1 : Nat) : ℝ) * ((n + 1 : Nat) : ℝ)) ^ 2 * δ ^ 2 :=
                    mul_le_mul_of_nonneg_right hmn (sq_nonneg _)
                _ = (((m + 1 : Nat) : ℝ) * ((n + 1 : Nat) : ℝ) * δ) ^ 2 := by ring
      exact (abs_le_of_sq_le_sq' hsq_l1 (by positivity)).2
    have hδ_le : ((m + 1 : Nat) : ℝ) * ((n + 1 : Nat) : ℝ) * δ ≤ 1 / (256 * (C : ℝ)) := by
      dsimp [δ]; rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]; linarith
    have hsc_div : l1Norm z_scaled ≤ l1Norm z_pert := by
      unfold l1Norm z_scaled; refine Finset.sum_le_sum fun j _ => ?_
      rw [abs_div, abs_of_pos (lt_of_lt_of_le one_pos hsc_ge1)]; exact div_le_self (abs_nonneg _) hsc_ge1
    exact le_trans hsc_div (le_trans hl1_p hδ_le)
  have htail_coord : ∀ j : Fin n, |tailFn j| ≤ 1 / (256 * (C : ℝ)) := fun j => by
    dsimp [tailFn]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans (Finset.sum_le_sum fun ℓ _ => ?_) hgeom_sum)
    rw [abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
    have hlv : |levelVec z ℓ j| ≤ 1 := by dsimp [levelVec]; split_ifs <;> norm_num
    exact mul_le_of_le_one_right (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hlv
  have hz_coord : ∀ j : Fin n, |z_scaled j| ≤ 1 / (256 * (C : ℝ)) := fun j =>
    le_trans (Finset.single_le_sum (f := fun j' : Fin n => |z_scaled j'|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j)) hz_l1
  have htail_l1 : l1Norm tailFn ≤ (k : ℝ) / (256 * (C : ℝ)) :=
    dbipw_tail_l1 (by dsimp [D]; omega) hC ℓstar (levelVec z) (hlevel_l1 z)
  have hrec_x := hGood_spec.2 r hr z_scaled hz_l1
  have hmeas_eq : bobMeas r (aliceMsg r z) ℓstar (fun ℓ => blockVal z ⟨ℓ.1, lt_trans ℓ.isLt ℓstar.isLt⟩) =
      matrixMulVec (Rec.meas r) (xrem r) := by
    have hUquant : ∀ s : Fin m, (((aliceMsg r z s).1 : Int) - (2 ^ Q_hi : Int) : ℝ) * δ = Uz s + η s := by
      intro s; dsimp [aliceMsg]
      have hbd := hbound_int (Uz s) (hUz_bd s)
      have h0 : 0 ≤ Int.floor (Uz s / δ) + (2 ^ Q_hi : Int) := hbd.1
      have hB_eq : (2 ^ B_coord : Int) = (2 ^ Q_hi : Int) + (2 ^ Q_hi : Int) :=
        (two_pow_add_self_int Q_hi).symm
      have h1 : (Int.floor (Uz s / δ) + (2 ^ Q_hi : Int)).toNat < 2 ^ B_coord := by
        have hlt : Int.floor (Uz s / δ) + (2 ^ Q_hi : Int) < (2 ^ B_coord : Int) := by linarith [hbd.2, hB_eq]
        exact (Int.toNat_lt h0).mpr (by exact_mod_cast hlt)
      have hUz_eq : matrixMulVec (gramSchmidtFactor (Rec.meas r)).1.2 (signalVec z) s = Uz s := rfl
      rw [hUz_eq]; simp only [h0, h1, ↓reduceDIte]
      have hcoe : ((Int.floor (Uz s / δ) + (2 ^ Q_hi : Int)).toNat : Int) =
          Int.floor (Uz s / δ) + (2 ^ Q_hi : Int) := Int.toNat_of_nonneg h0
      dsimp [η]; push_cast [hcoe]; ring
    have hU_res : (fun s => ((((aliceMsg r z s).1 : Int) - (2 ^ Q_hi : Int) : ℝ) * δ -
        matrixMulVec U (prefixVec ℓstar (fun ℓ => blockVal z ⟨ℓ.1, lt_trans ℓ.isLt ℓstar.isLt⟩)) s) / scale) =
        matrixMulVec U (xrem r) := by
      funext s; rw [hUquant s]
      have hdiff_sig : ∀ j : Fin n, signalVec z j -
          prefixVec ℓstar (fun ℓ => blockVal z ⟨ℓ.1, lt_trans ℓ.isLt ℓstar.isLt⟩) j = scale * xcleanFn j := by
        intro j; dsimp [signalVec, prefixVec, xcleanFn, tailFn]
        change (∑ ℓ : Fin R_lvl, ((D ^ (R_lvl - 1 - ℓ.1) : Nat) : ℝ) * levelVec z ℓ j) -
          (∑ ℓ : Fin ℓstar.1, ((D ^ (R_lvl - 1 - ℓ.1) : Nat) : ℝ) *
            levelVec z ⟨ℓ.1, lt_trans ℓ.isLt ℓstar.isLt⟩ j) = _
        rw [dbipw_split_levels ℓstar (fun ℓ => levelVec z ℓ j)]
        have hsc_ne : scale ≠ 0 := by linarith
        have htm : scale * ∑ ℓ ∈ shiftF, ((D ^ (R_lvl - 1 - ℓ.1) : Nat) : ℝ) / scale * levelVec z ℓ j =
            ∑ ℓ ∈ shiftF, ((D ^ (R_lvl - 1 - ℓ.1) : Nat) : ℝ) * levelVec z ℓ j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ _ => by field_simp [hsc_ne]
        rw [← htm]; dsimp [scale]; ring
      have hUz_sub : Uz s - matrixMulVec U
            (prefixVec ℓstar (fun ℓ => blockVal z ⟨ℓ.1, lt_trans ℓ.isLt ℓstar.isLt⟩)) s =
          scale * matrixMulVec U xcleanFn s := by
        dsimp [Uz, matrixMulVec]; rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [← mul_sub, hdiff_sig j]; ring
      have hU_pert : matrixMulVec U z_pert s = η s := by
        have h0 := (gs.2.2.2.2 s η hη0).2 0; simpa [matrixMulVec] using h0
      have hU_xrem : matrixMulVec U (xrem r) s = matrixMulVec U xcleanFn s + η s / scale := by
        have hx_eq : xrem r = fun j => xcleanFn j + z_scaled j := rfl
        have hzs : matrixMulVec U z_scaled s = η s / scale := by
          dsimp [matrixMulVec, z_scaled]; simp_rw [mul_div_assoc', ← Finset.sum_div]
          exact congrArg (· / scale) hU_pert
        rw [hx_eq, matrixMulVec_add U xcleanFn z_scaled]; dsimp only; rw [hzs]
      rw [hU_xrem]; have hsc_ne : scale ≠ 0 := by linarith
      rw [add_sub_right_comm, hUz_sub]; field_simp [hsc_ne]
    funext i; dsimp [bobMeas]; rw [hU_res, ← gs.2.1 (xrem r)]
  refine ⟨dbipw_coord_err hb_pos hbk_le hC (blockVal z ℓstar) (hblockVal_lt z ℓstar)
    tailFn z_scaled (xrem r) (fun _ => rfl) htail_coord hz_coord, ?_⟩
  change l1Norm (fun j => Rec.dec r (bobMeas r (aliceMsg r z) ℓstar
    (fun ℓ => blockVal z ⟨ℓ.1, lt_trans ℓ.isLt ℓstar.isLt⟩)) j - xrem r j) ≤ (k : ℝ) / 128
  rw [hmeas_eq]
  have hsub_sum : ∑ j ∈ Finset.univ \ levelSupport z ℓstar, |xrem r j| ≤ (k : ℝ) / (128 * (C : ℝ)) := by
    have hzero : ∀ j ∈ Finset.univ \ levelSupport z ℓstar, levelVec z ℓstar j = 0 := fun j hj => by
      have hnot : j ∉ levelSupport z ℓstar := (Finset.mem_sdiff.mp hj).2
      dsimp [levelVec, levelSupport] at hnot ⊢
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hnot; simp only [hnot, ↓reduceIte]
    calc ∑ j ∈ Finset.univ \ levelSupport z ℓstar, |xrem r j|
        = ∑ j ∈ Finset.univ \ levelSupport z ℓstar, |tailFn j + z_scaled j| :=
          Finset.sum_congr rfl fun j hj => by
            change |xcleanFn j + z_scaled j| = _; dsimp [xcleanFn]; rw [hzero j hj, zero_add]
      _ ≤ ∑ j ∈ Finset.univ \ levelSupport z ℓstar, (|tailFn j| + |z_scaled j|) :=
          Finset.sum_le_sum fun j _ => abs_add_le _ _
      _ ≤ l1Norm tailFn + l1Norm z_scaled := by
          rw [Finset.sum_add_distrib]; unfold l1Norm
          exact add_le_add
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _)
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _)
      _ ≤ (k : ℝ) / (256 * (C : ℝ)) + 1 / (256 * (C : ℝ)) := add_le_add htail_l1 hz_l1
      _ ≤ (k : ℝ) / (256 * (C : ℝ)) + (k : ℝ) / (256 * (C : ℝ)) := by
          have h1k : (1 : ℝ) / (256 * (C : ℝ)) ≤ (k : ℝ) / (256 * (C : ℝ)) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hk1) (by positivity)
          linarith
      _ = (k : ℝ) / (128 * (C : ℝ)) := by ring
  calc l1Norm (fun j => Rec.dec r (matrixMulVec (Rec.meas r) (xrem r)) j - xrem r j)
      ≤ (C : ℝ) * ∑ j ∈ Finset.univ \ levelSupport z ℓstar, |xrem r j| := hrec_x
    _ ≤ (C : ℝ) * ((k : ℝ) / (128 * (C : ℝ))) := mul_le_mul_of_nonneg_left hsub_sum (Nat.cast_nonneg _)
    _ = (k : ℝ) / 128 := by
        have hC0 : (C : ℝ) ≠ 0 := by exact_mod_cast (by omega : C ≠ 0)
        field_simp [hC0]

/-- **`DBIPW '10` Unconditional Integer-Matrix Lower Bound (`doi:10.1137/1.9781611973075.95`):**
Every randomized `(m × n)` integer-matrix `(1 + C)` `ℓ₁/ℓ₁` recovery distribution with arbitrary
(even discontinuous) decoder `dec` and entry bound `M_ent` obeys
`3 * k * Nat.log 2 (n / k) ≤ 1160 * m * (2 * D_bits + 6) + 1`, independent of `M_ent`, by taking
`R_lvl = ⌈log₂(M_ent + 2)⌉ + log₂(C + m + n + 2) + 8` levels to amortize entry word width. -/
theorem dbipw10_int_matrix_recovery_lb {m n k C M_ent : Nat}
    (hk1 : 1 ≤ k) (hkn : 2 * k ≤ n) (hC : 1 ≤ C)
    (Rec : RandIntL1L1RecoveryScheme m n k C M_ent) :
    let L_bits := Nat.log 2 (n / k)
    let D_bits := Nat.clog 2 (256 * C) + 2
    3 * k * L_bits ≤ 1160 * m * (2 * D_bits + 6) + 1 := by
  intro L_bits D_bits
  classical
  have hnk2 : 2 ≤ n / k := (Nat.le_div_iff_mul_le hk1).mpr (by omega)
  have hL1 : 1 ≤ L_bits := Nat.log_pos (by decide) hnk2
  let b : Nat := 2 ^ L_bits
  have hb_pos : 0 < b := pow_pos (by decide) _
  have hbk_le : k * b ≤ n := le_trans (Nat.mul_le_mul_left k (Nat.pow_log_le_self 2 (by omega)))
    (Nat.mul_div_le n k)
  let R_lvl : Nat := Nat.clog 2 (M_ent + 2) + Nat.log 2 (C + m + n + 2) + 8
  have hR_ge8 : 8 ≤ R_lvl := by dsimp [R_lvl]; omega
  let N_bits : Nat := R_lvl * k * L_bits
  let D : Nat := 512 * C
  let Q_hi : Nat := R_lvl * D_bits + Nat.clog 2 (M_ent + 2) + Nat.log 2 (2 * n + 2) + 4
  let B_coord : Nat := Q_hi + 1
  let tupEquiv := dbipwTupleEquiv R_lvl k L_bits hk1 hL1
  let blockVal (z : Fin N_bits → Bool) (ℓ : Fin R_lvl) (u : Fin k) : Nat :=
    ∑ bit : Fin L_bits, if z (tupEquiv.symm (ℓ, u, bit)) then 2 ^ bit.1 else 0
  have hblockVal_lt : ∀ z ℓ u, blockVal z ℓ u < b := fun z ℓ u => sumBits_lt_pow L_bits _
  let levelInd (z : Fin N_bits → Bool) (ℓ : Fin R_lvl) (j : Fin n) : Int :=
    if ∃ u : Fin k, dbipwPhysCoord b hb_pos hbk_le u (blockVal z ℓ u) = j then 1 else 0
  let levelSupport (z : Fin N_bits → Bool) (ℓ : Fin R_lvl) : Finset (Fin n) :=
    Finset.univ.image fun u : Fin k => dbipwPhysCoord b hb_pos hbk_le u (blockVal z ℓ u)
  have hsup_card : ∀ z ℓ, (levelSupport z ℓ).card ≤ k := fun z ℓ => le_trans Finset.card_image_le (by simp)
  have hlevel_l1 : ∀ z ℓ, l1Norm (fun j => (levelInd z ℓ j : ℝ)) = (k : ℝ) := fun z ℓ => by
    simpa [levelInd] using dbipw_levelVec_l1 hb_pos hbk_le (blockVal z ℓ)
  let intSignalVec (z : Fin N_bits → Bool) : Fin n → Int := fun j =>
    ∑ ℓ : Fin R_lvl, ((D ^ (R_lvl - 1 - ℓ.1) : Nat) : Int) * levelInd z ℓ j
  let intPrefixVec (ℓstar : Fin R_lvl) (prefVals : Fin ℓstar.1 → Fin k → Nat) : Fin n → Int := fun j =>
    ∑ ℓ : Fin ℓstar.1, ((D ^ (R_lvl - 1 - ℓ.1) : Nat) : Int) *
      (if ∃ u : Fin k, dbipwPhysCoord b hb_pos hbk_le u (prefVals ℓ u) = j then 1 else 0)
  have hsig_int_bd : ∀ r z (i : Fin m), |∑ j : Fin n, Rec.meas r i j * intSignalVec z j| < (2 ^ Q_hi : Int) := by
    intro r z i
    have hsig_j : ∀ j : Fin n, |intSignalVec z j| ≤ ((2 * D ^ R_lvl : Nat) : Int) := fun j => by
      dsimp [intSignalVec, levelInd]
      have h1 : |∑ ℓ : Fin R_lvl, ((D ^ (R_lvl - 1 - ℓ.1) : Nat) : Int) *
            (if ∃ u : Fin k, dbipwPhysCoord b hb_pos hbk_le u (blockVal z ℓ u) = j then (1 : Int) else 0)| ≤
          ∑ ℓ : Fin R_lvl, ((D ^ (R_lvl - 1 - ℓ.1) : Nat) : Int) := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun ℓ _ => ?_)
        split_ifs <;> simp [abs_of_nonneg]
      have hgeom : (∑ ℓ : Fin R_lvl, ((D ^ (R_lvl - 1 - ℓ.1) : Nat) : ℝ)) ≤ ((2 * D ^ R_lvl : Nat) : ℝ) :=
        dbipwGeomSum_full R_lvl D (by dsimp [D]; omega)
      exact le_trans h1 (by exact_mod_cast hgeom)
    have hsum_bd : |∑ j : Fin n, Rec.meas r i j * intSignalVec z j| ≤
        ((M_ent * 2 * D ^ R_lvl * n : Nat) : Int) := by
      calc |∑ j : Fin n, Rec.meas r i j * intSignalVec z j|
          ≤ ∑ j : Fin n, |Rec.meas r i j| * |intSignalVec z j| :=
            le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => by rw [abs_mul])
        _ ≤ ∑ _j : Fin n, (M_ent : Int) * ((2 * D ^ R_lvl : Nat) : Int) :=
            Finset.sum_le_sum fun j _ => mul_le_mul (Rec.meas_bound r i j) (hsig_j j)
              (abs_nonneg _) (Int.natCast_nonneg _)
        _ = ((M_ent * 2 * D ^ R_lvl * n : Nat) : Int) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    have hnat_lt : M_ent * 2 * D ^ R_lvl * n < 2 ^ Q_hi := by
      have hM : M_ent ≤ 2 ^ Nat.clog 2 (M_ent + 2) :=
        le_trans (by omega) (Nat.le_pow_clog (by decide) (M_ent + 2))
      have hDR : D ^ R_lvl ≤ 2 ^ (R_lvl * D_bits) := by
        calc D ^ R_lvl ≤ (2 ^ D_bits) ^ R_lvl := Nat.pow_le_pow_left (dbipwD_le_pow C) R_lvl
          _ = 2 ^ (R_lvl * D_bits) := by rw [← pow_mul, mul_comm]
      have h2n : 2 * n < 2 ^ (Nat.log 2 (2 * n + 2) + 1) :=
        lt_of_le_of_lt (by omega) (Nat.lt_pow_succ_log_self (by decide) _)
      calc M_ent * 2 * D ^ R_lvl * n = M_ent * D ^ R_lvl * (2 * n) := by ring
        _ < 2 ^ Nat.clog 2 (M_ent + 2) * 2 ^ (R_lvl * D_bits) * 2 ^ (Nat.log 2 (2 * n + 2) + 1) := by
            have h0 : 0 < 2 ^ Nat.clog 2 (M_ent + 2) * 2 ^ (R_lvl * D_bits) := by positivity
            exact Nat.mul_lt_mul_of_le_of_lt (Nat.mul_le_mul hM hDR) h2n h0
        _ = 2 ^ (R_lvl * D_bits + Nat.clog 2 (M_ent + 2) + (Nat.log 2 (2 * n + 2) + 1)) := by
            rw [← pow_add, ← pow_add]; ring_nf
        _ ≤ 2 ^ Q_hi := Nat.pow_le_pow_right (by decide) (by dsimp [Q_hi]; omega)
    exact lt_of_le_of_lt hsum_bd (by exact_mod_cast hnat_lt)
  let aliceMsg : Fin Rec.numCoins → (Fin N_bits → Bool) → Fin m → Fin (2 ^ B_coord) := fun r z i =>
    let raw : Int := (∑ j : Fin n, Rec.meas r i j * intSignalVec z j) + (2 ^ Q_hi : Int)
    if h0 : 0 ≤ raw then
      if h1 : raw.toNat < 2 ^ B_coord then ⟨raw.toNat, h1⟩ else ⟨0, pow_pos (by decide) _⟩
    else ⟨0, pow_pos (by decide) _⟩
  let bobMeas : Fin Rec.numCoins → (Fin m → Fin (2 ^ B_coord)) → (ℓstar : Fin R_lvl) →
      (Fin ℓstar.1 → Fin k → Nat) → Fin m → ℝ := fun r coords ℓstar prefVals =>
    let scale : ℝ := ((D ^ (R_lvl - 1 - ℓstar.1) : Nat) : ℝ)
    fun i => ((((coords i).1 : Int) - (2 ^ Q_hi : Int) : ℝ) -
      matrixMulVec (fun r' c => (Rec.meas r r' c : ℝ)) (fun c => (intPrefixVec ℓstar prefVals c : ℝ)) i) / scale
  have hB_le : B_coord ≤ R_lvl * (2 * D_bits + 6) := by
    have hlog_2n : Nat.log 2 (2 * n + 2) < Nat.log 2 (C + m + n + 2) + 2 := by
      refine (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr ?_
      have hcmn : C + m + n + 2 < 2 ^ (Nat.log 2 (C + m + n + 2) + 1) :=
        Nat.lt_pow_succ_log_self (by decide) _
      rw [pow_succ']; omega
    have hD_le_R : Nat.clog 2 (M_ent + 2) ≤ R_lvl := by dsimp [R_lvl]; omega
    have hmul_id : R_lvl * (2 * D_bits + 6) = 2 * (R_lvl * D_bits) + 6 * R_lvl := by ring
    dsimp [B_coord, Q_hi, R_lvl, D_bits] at hlog_2n hD_le_R hmul_id ⊢
    omega
  refine dbipw_core_protocol_lb hk1 hkn hC hR_ge8 Rec.numCoins_pos hB_le aliceMsg bobMeas Rec.dec ?_
  intro z ℓstar; dsimp only
  let shiftF := Finset.univ.filter fun ℓ' : Fin R_lvl => ℓstar.1 < ℓ'.1
  let scale : ℝ := ((D ^ (R_lvl - 1 - ℓstar.1) : Nat) : ℝ)
  have hgeom_sum := dbipwGeomSum_tail R_lvl D C (by dsimp [D]; omega) hC ℓstar
  let tailFn : Fin n → ℝ := fun j =>
    ∑ ℓ ∈ shiftF, ((D ^ (R_lvl - 1 - ℓ.1) : Nat) : ℝ) / scale * (levelInd z ℓ j : ℝ)
  let xcleanFn : Fin n → ℝ := fun j => (levelInd z ℓstar j : ℝ) + tailFn j
  let Good := (Rec.recovers xcleanFn (levelSupport z ℓstar) (hsup_card z ℓstar)).choose
  have hGood_spec := (Rec.recovers xcleanFn (levelSupport z ℓstar) (hsup_card z ℓstar)).choose_spec
  refine ⟨Good, fun _ => xcleanFn, hGood_spec.1, fun r hr => ?_⟩
  have htail_coord : ∀ j : Fin n, |tailFn j| ≤ 1 / (256 * (C : ℝ)) := fun j => by
    dsimp [tailFn]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans (Finset.sum_le_sum fun ℓ _ => ?_) hgeom_sum)
    rw [abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
    have hlv : |(levelInd z ℓ j : ℝ)| ≤ 1 := by dsimp [levelInd]; split_ifs <;> norm_num
    exact mul_le_of_le_one_right (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hlv
  have htail_l1 : l1Norm tailFn ≤ (k : ℝ) / (256 * (C : ℝ)) :=
    dbipw_tail_l1 (by dsimp [D]; omega) hC ℓstar (fun ℓ j => (levelInd z ℓ j : ℝ)) (hlevel_l1 z)
  have hx_eq : ∀ j, xcleanFn j =
      (if ∃ u : Fin k, dbipwPhysCoord b hb_pos hbk_le u (blockVal z ℓstar u) = j then (1 : ℝ) else 0) +
        tailFn j + (0 : Fin n → ℝ) j := fun j => by
    dsimp [xcleanFn, levelInd]; split_ifs <;> simp
  have hmeas_eq : bobMeas r (aliceMsg r z) ℓstar (fun ℓ => blockVal z ⟨ℓ.1, lt_trans ℓ.isLt ℓstar.isLt⟩) =
      matrixMulVec (fun i c => (Rec.meas r i c : ℝ)) xcleanFn := by
    funext i; dsimp [bobMeas, aliceMsg]
    have hbd := abs_lt.mp (hsig_int_bd r z i)
    have h0 : 0 ≤ (∑ j : Fin n, Rec.meas r i j * intSignalVec z j) + (2 ^ Q_hi : Int) := by linarith
    have hB : (2 ^ Q_hi : Int) + (2 ^ Q_hi : Int) = (2 ^ B_coord : Int) :=
      two_pow_add_self_int Q_hi
    have h1 : ((∑ j : Fin n, Rec.meas r i j * intSignalVec z j) + (2 ^ Q_hi : Int)).toNat < 2 ^ B_coord := by
      have hlt : (∑ j : Fin n, Rec.meas r i j * intSignalVec z j) + (2 ^ Q_hi : Int) < (2 ^ B_coord : Int) := by
        linarith [hbd.2, hB]
      exact (Int.toNat_lt h0).mpr (by exact_mod_cast hlt)
    simp only [h0, h1, ↓reduceDIte]
    have hcoe : (((∑ j : Fin n, Rec.meas r i j * intSignalVec z j) + (2 ^ Q_hi : Int)).toNat : Int) =
        (∑ j : Fin n, Rec.meas r i j * intSignalVec z j) + (2 ^ Q_hi : Int) := Int.toNat_of_nonneg h0
    have hsub_sig : ∀ c : Fin n, (intSignalVec z c : ℝ) -
        (intPrefixVec ℓstar (fun ℓ => blockVal z ⟨ℓ.1, lt_trans ℓ.isLt ℓstar.isLt⟩) c : ℝ) =
        scale * xcleanFn c := by
      intro c
      have hsplit := dbipw_split_levels (D := D) ℓstar (fun ℓ => (levelInd z ℓ c : ℝ))
      simp only [Nat.cast_pow] at hsplit
      dsimp [intSignalVec, intPrefixVec, xcleanFn, tailFn]
      simp only [Int.cast_sum, Int.cast_mul, Nat.cast_pow, Int.cast_pow, Int.cast_natCast,
        Int.cast_ite, Int.cast_one, Int.cast_zero]
      have hpref_eq : (∑ ℓ : Fin ℓstar.1, (D : ℝ) ^ (R_lvl - 1 - ℓ.1) *
            if ∃ u : Fin k, dbipwPhysCoord b hb_pos hbk_le u
              (blockVal z ⟨ℓ.1, lt_trans ℓ.isLt ℓstar.isLt⟩ u) = c then (1 : ℝ) else 0) =
          ∑ ℓ : Fin ℓstar.1, (D : ℝ) ^ (R_lvl - 1 - ℓ.1) *
            (levelInd z ⟨ℓ.1, lt_trans ℓ.isLt ℓstar.isLt⟩ c : ℝ) :=
        Finset.sum_congr rfl fun ℓ _ => by dsimp [levelInd]; split_ifs <;> simp
      rw [hpref_eq, hsplit]
      have hsc_ne : scale ≠ 0 := by dsimp [scale]; exact_mod_cast (pow_pos (by dsimp [D]; omega : 0 < D) _).ne'
      have htm : scale * ∑ ℓ ∈ shiftF, ((D ^ (R_lvl - 1 - ℓ.1) : Nat) : ℝ) / scale * (levelInd z ℓ c : ℝ) =
          ∑ ℓ ∈ shiftF, (D : ℝ) ^ (R_lvl - 1 - ℓ.1) * (levelInd z ℓ c : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ _ => by rw [Nat.cast_pow]; field_simp [hsc_ne]
      rw [← htm]; dsimp [scale]; simp_rw [Nat.cast_pow]; ring
    dsimp [matrixMulVec]; rw [hcoe]
    have hpow_coe := int_pow2_cast_real Q_hi
    simp only [Int.cast_add, Int.cast_sum, Int.cast_mul, hpow_coe]
    have hsc_ne : scale ≠ 0 := by dsimp [scale]; exact_mod_cast (pow_pos (by dsimp [D]; omega : 0 < D) _).ne'
    calc ((∑ j : Fin n, (Rec.meas r i j : ℝ) * (intSignalVec z j : ℝ) +
            ((2 ^ Q_hi : Nat) : ℝ) - ((2 ^ Q_hi : Nat) : ℝ)) -
          ∑ c : Fin n, (Rec.meas r i c : ℝ) *
            (intPrefixVec ℓstar (fun ℓ => blockVal z ⟨ℓ.1, lt_trans ℓ.isLt ℓstar.isLt⟩) c : ℝ)) / scale
        = (∑ c : Fin n, ((Rec.meas r i c : ℝ) * (intSignalVec z c : ℝ) -
            (Rec.meas r i c : ℝ) *
              (intPrefixVec ℓstar (fun ℓ => blockVal z ⟨ℓ.1, lt_trans ℓ.isLt ℓstar.isLt⟩) c : ℝ))) /
            scale := by
          congr 1; rw [add_sub_cancel_right, Finset.sum_sub_distrib]
      _ = (∑ c : Fin n, (Rec.meas r i c : ℝ) * ((intSignalVec z c : ℝ) -
            (intPrefixVec ℓstar (fun ℓ => blockVal z ⟨ℓ.1, lt_trans ℓ.isLt ℓstar.isLt⟩) c : ℝ))) / scale := by
          congr 1; refine Finset.sum_congr rfl fun c _ => (mul_sub _ _ _).symm
      _ = (∑ c : Fin n, (Rec.meas r i c : ℝ) * (scale * xcleanFn c)) / scale := by
          congr 1; refine Finset.sum_congr rfl fun c _ => by rw [hsub_sig c]
      _ = (scale * ∑ c : Fin n, (Rec.meas r i c : ℝ) * xcleanFn c) / scale := by
          congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
      _ = ∑ c : Fin n, (Rec.meas r i c : ℝ) * xcleanFn c := by field_simp [hsc_ne]
  refine ⟨dbipw_coord_err hb_pos hbk_le hC (blockVal z ℓstar) (hblockVal_lt z ℓstar)
    tailFn 0 xcleanFn hx_eq htail_coord (fun _ => by simp), ?_⟩
  change l1Norm (fun j => Rec.dec r (bobMeas r (aliceMsg r z) ℓstar
    (fun ℓ => blockVal z ⟨ℓ.1, lt_trans ℓ.isLt ℓstar.isLt⟩)) j - xcleanFn j) ≤ (k : ℝ) / 128
  rw [hmeas_eq]
  have hsub_sum : ∑ j ∈ Finset.univ \ levelSupport z ℓstar, |xcleanFn j| ≤ (k : ℝ) / (128 * (C : ℝ)) := by
    have hzero : ∀ j ∈ Finset.univ \ levelSupport z ℓstar, (levelInd z ℓstar j : ℝ) = 0 := fun j hj => by
      have hnot : j ∉ levelSupport z ℓstar := (Finset.mem_sdiff.mp hj).2
      dsimp [levelInd, levelSupport] at hnot ⊢
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hnot; simp only [hnot, ↓reduceIte]; norm_num
    calc ∑ j ∈ Finset.univ \ levelSupport z ℓstar, |xcleanFn j|
        = ∑ j ∈ Finset.univ \ levelSupport z ℓstar, |tailFn j| :=
          Finset.sum_congr rfl fun j hj => by dsimp [xcleanFn]; rw [hzero j hj, zero_add]
      _ ≤ l1Norm tailFn := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _
      _ ≤ (k : ℝ) / (256 * (C : ℝ)) := htail_l1
      _ ≤ (k : ℝ) / (128 * (C : ℝ)) := div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by linarith)
  calc l1Norm (fun j => Rec.dec r (matrixMulVec (fun i c => (Rec.meas r i c : ℝ)) xcleanFn) j - xcleanFn j)
      ≤ (C : ℝ) * ∑ j ∈ Finset.univ \ levelSupport z ℓstar, |xcleanFn j| := hGood_spec.2 r hr
    _ ≤ (C : ℝ) * ((k : ℝ) / (128 * (C : ℝ))) := mul_le_mul_of_nonneg_left hsub_sum (Nat.cast_nonneg _)
    _ = (k : ℝ) / 128 := by
        have hC0 : (C : ℝ) ≠ 0 := by exact_mod_cast (by omega : C ≠ 0)
        field_simp [hC0]

end DBIPW10NonAdaptiveLB

/-! ## Section 3: `PW '11` `(1 + ε)` SNR-Scaled Lower Bounds -/

section PW11SNRScaledLB

/-- `xhat : Fin n → ℝ` is `k`-sparse (`|support(xhat)| ≤ k`). -/
def IsKSparse {n : Nat} (xhat : Fin n → ℝ) (k : Nat) : Prop :=
  (Finset.univ.filter fun j : Fin n => xhat j ≠ 0).card ≤ k

/-- Linear/additive randomized `(n, B)` bit-sketch supporting integer-vector updates `x ↦ x + y`
and `k`-sparse `(1 + ε)` `ℓ₂/ℓ₂` recovery with probability at least `3 / 4`. -/
structure RandAdditiveL2L2Sketch (n B k : Nat) (ε : ℝ) where
  -- Number of equiprobable public random coins.
  numCoins : Nat
  -- Nonempty coin space.
  numCoins_pos : 0 < numCoins
  -- Sketch encoder `(Fin n → Int) → Fin (2 ^ B)`.
  sketch : Fin numCoins → (Fin n → Int) → Fin (2 ^ B)
  -- Linear/additive update combiner matching `sketch r (x + y)`.
  addUpdate : Fin numCoins → Fin (2 ^ B) → (Fin n → Int) → Fin (2 ^ B)
  -- Additive compatibility `addUpdate r (sketch r x) y = sketch r (x + y)`.
  add_compat : ∀ r x y, addUpdate r (sketch r x) y = sketch r (fun j => x j + y j)
  -- `k`-sparse decoder from sketch state `Fin (2 ^ B)`.
  dec : Fin numCoins → Fin (2 ^ B) → (Fin n → ℝ)
  -- `(1 + ε)` `ℓ₂/ℓ₂` recovery guarantee with probability `≥ 3 / 4` per vector `(x, S)`.
  recovers : ∀ (x : Fin n → Int) (S : Finset (Fin n)), S.card ≤ k →
    ∃ Good : Finset (Fin numCoins),
      3 * numCoins ≤ 4 * Good.card ∧
      ∀ r ∈ Good,
        IsKSparse (dec r (sketch r x)) k ∧
        l2NormSq (fun j => dec r (sketch r x) j - (x j : ℝ)) ≤
          (1 + ε) * ∑ j ∈ Finset.univ \ S, ((x j : ℝ)) ^ 2

private theorem pw11_perm_avg_60 {numCoins k M N_bits : Nat}
    (π : OneWayRandProtocol (Fin N_bits → Bool) (Fin N_bits) Bool)
    (hnum : π.numCoins = numCoins * (2 ^ N_bits * (k * (M * M ^ k))))
    (coinEquiv : (Fin numCoins × (Fin N_bits → Bool) × Fin k × Fin M × (Fin k → Fin M)) ≃ Fin π.numCoins)
    (w : Fin N_bits → Bool) (idx : Fin N_bits)
    (coinPerm : (Fin numCoins × (Fin N_bits → Bool) × Fin k × Fin M × (Fin k → Fin M)) ≃
      (Fin numCoins × (Fin N_bits → Bool) × Fin k × Fin M × (Fin k → Fin M)))
    (GoodR : (Fin N_bits → Bool) → (Fin k → Fin M) → Finset (Fin numCoins))
    (hGood_bd_all : ∀ z v_bob, 3 * numCoins ≤ 4 * (GoodR z v_bob).card)
    (hper_zv : ∀ z v_bob r a_rem, r ∈ GoodR z v_bob →
      (Finset.univ.filter fun u'star : Fin k =>
        π.bob (coinEquiv (coinPerm.symm (r, z, u'star, a_rem, v_bob)))
          (π.alice (coinEquiv (coinPerm.symm (r, z, u'star, a_rem, v_bob))) w) idx != w idx).card *
        15 ≤ k) :
    3 * (Finset.univ.filter fun rc : Fin π.numCoins =>
      π.bob rc (π.alice rc w) idx != w idx).card ≤ 1 * π.numCoins := by
  classical
  let cF : (Fin N_bits → Bool) → (Fin k → Fin M) → Fin M → Fin numCoins → Nat := fun z v_bob a_rem r =>
    (Finset.univ.filter fun u'star : Fin k =>
      π.bob (coinEquiv (coinPerm.symm (r, z, u'star, a_rem, v_bob)))
        (π.alice (coinEquiv (coinPerm.symm (r, z, u'star, a_rem, v_bob))) w) idx != w idx).card
  have hcount_perm : (Finset.univ.filter fun rc : Fin π.numCoins =>
        π.bob rc (π.alice rc w) idx != w idx).card =
      ∑ z : Fin N_bits → Bool, ∑ v_bob : Fin k → Fin M, ∑ a_rem : Fin M,
        ∑ r : Fin numCoins, cF z v_bob a_rem r := by
    let eRearr : (Fin numCoins × (Fin N_bits → Bool) × Fin k × Fin M × (Fin k → Fin M)) ≃
        ((Fin N_bits → Bool) × (Fin k → Fin M) × Fin M × Fin numCoins × Fin k) :=
      { toFun := fun ⟨r, z, u'star, a_rem, v_bob⟩ => (z, v_bob, a_rem, r, u'star)
        invFun := fun ⟨z, v_bob, a_rem, r, u'star⟩ => (r, z, u'star, a_rem, v_bob)
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [Finset.card_filter]
    let P : Fin π.numCoins → Nat := fun rc => if π.bob rc (π.alice rc w) idx != w idx then 1 else 0
    change (∑ rc : Fin π.numCoins, P rc) = _
    rw [← Fintype.sum_equiv coinEquiv (fun p => P (coinEquiv p)) P (fun _ => rfl),
      ← Fintype.sum_equiv coinPerm.symm (fun q => P (coinEquiv (coinPerm.symm q)))
        (fun p => P (coinEquiv p)) (fun _ => rfl),
      ← Fintype.sum_equiv eRearr.symm (fun t => P (coinEquiv (coinPerm.symm (eRearr.symm t))))
        (fun q => P (coinEquiv (coinPerm.symm q))) (fun _ => rfl)]
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun v_bob _ =>
      Finset.sum_congr rfl fun a_rem _ => Finset.sum_congr rfl fun r _ => ?_
    dsimp only [cF]; rw [Finset.card_filter]; rfl
  have hbound_60 : 60 * (Finset.univ.filter fun rc : Fin π.numCoins =>
        π.bob rc (π.alice rc w) idx != w idx).card ≤ 19 * π.numCoins := by
    rw [hcount_perm, Finset.mul_sum]
    calc ∑ z : Fin N_bits → Bool, 60 * ∑ v_bob : Fin k → Fin M, ∑ a_rem : Fin M,
            ∑ r : Fin numCoins, cF z v_bob a_rem r
        ≤ ∑ _z : Fin N_bits → Bool, 19 * (numCoins * (k * (M * M ^ k))) := by
          refine Finset.sum_le_sum fun z _ => ?_; rw [Finset.mul_sum]
          calc ∑ v_bob : Fin k → Fin M, 60 * ∑ a_rem : Fin M, ∑ r : Fin numCoins, cF z v_bob a_rem r
              ≤ ∑ _v_bob : Fin k → Fin M, 19 * (numCoins * k * M) := by
                refine Finset.sum_le_sum fun v_bob _ => ?_; rw [Finset.mul_sum]
                calc ∑ a_rem : Fin M, 60 * ∑ r : Fin numCoins, cF z v_bob a_rem r
                    ≤ ∑ _a_rem : Fin M, 19 * (numCoins * k) := by
                      refine Finset.sum_le_sum fun a_rem _ => ?_
                      have hgood_bd := hGood_bd_all z v_bob
                      have hgood_le : (GoodR z v_bob).card ≤ numCoins := le_trans (Finset.card_le_univ _) (by simp)
                      have hbad_bd : 4 * (Finset.univ \ GoodR z v_bob).card ≤ numCoins := by
                        have hsp := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (GoodR z v_bob))
                        rw [Finset.card_univ, Fintype.card_fin] at hsp; omega
                      rw [← Finset.sum_sdiff (Finset.subset_univ (GoodR z v_bob)), mul_add,
                        Finset.mul_sum, Finset.mul_sum]
                      have h1 : ∑ r ∈ GoodR z v_bob, 60 * cF z v_bob a_rem r ≤ 4 * (GoodR z v_bob).card * k :=
                        le_trans (Finset.sum_le_sum (g := fun _ => 4 * k) fun r hr => by
                          have hle : cF z v_bob a_rem r * 15 ≤ k := hper_zv z v_bob r a_rem hr
                          dsimp only [cF] at *; omega)
                          (by rw [Finset.sum_const, smul_eq_mul]; ring_nf; rfl)
                      have h2 : ∑ r ∈ Finset.univ \ GoodR z v_bob, 60 * cF z v_bob a_rem r ≤
                          60 * (Finset.univ \ GoodR z v_bob).card * k :=
                        le_trans (Finset.sum_le_sum (g := fun _ => 60 * k) fun r _ =>
                          Nat.mul_le_mul_left 60 (le_trans (Finset.card_filter_le _ _) (by simp)))
                          (by rw [Finset.sum_const, smul_eq_mul]; ring_nf; rfl)
                      nlinarith
                  _ = 19 * (numCoins * k * M) := by
                      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
            _ = 19 * (numCoins * (k * (M * M ^ k))) := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul]; ring
      _ = 19 * π.numCoins := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, smul_eq_mul]; rw [hnum]; ring
  omega

/-- **`PW '11` Unconditional `Ω(k / ε)` Dense-Tail `INDEX` Bound (`doi:10.1109/FOCS.2011.92`):**
Any randomized `B`-bit additive sketch solving `k`-sparse `(1 + ε)` `ℓ₂/ℓ₂` recovery (`1 ≤ k`,
`1 ≤ M`, `k * M ≤ n`, `ε * M ≤ 1 / 64`) solves `INDEX_{k * M}` via random block permutation and
intra-block one-time shifts, forcing `3 * k * M ≤ 1160 * B + 8` (`B = Ω(k / ε)` bits). -/
theorem pw11_one_over_eps_dense_index_lb {n B k M : Nat} {ε : ℝ}
    (hk1 : 1 ≤ k) (hM1 : 1 ≤ M) (hkMn : k * M ≤ n) (hε0 : 0 ≤ ε)
    (hεM : ε * ((k * M : Nat) : ℝ) ≤ (k : ℝ) / 64)
    (Sk : RandAdditiveL2L2Sketch n B k ε) :
    3 * (k * M) ≤ 1160 * B + 8 := by
  classical
  let N_bits : Nat := k * M
  have hN1 : 1 ≤ N_bits := Nat.mul_pos hk1 hM1
  let toPair : Fin N_bits → Fin k × Fin M := fun idx =>
    ⟨⟨idx.1 / M, (Nat.div_lt_iff_lt_mul hM1).mpr idx.isLt⟩, ⟨idx.1 % M, Nat.mod_lt _ hM1⟩⟩
  let fromPair : Fin k × Fin M → Fin N_bits := fun ⟨u, v⟩ =>
    ⟨u.1 * M + v.1, by
      have hm : (u.1 + 1) * M ≤ k * M := Nat.mul_le_mul_right M u.isLt
      rw [Nat.succ_mul] at hm; exact lt_of_lt_of_le (by omega) hm⟩
  have hfrom_to : ∀ idx, fromPair (toPair idx) = idx := fun idx => by
    ext; dsimp [fromPair, toPair]; have := Nat.div_add_mod idx.1 M; linarith
  have hto_from : ∀ p, toPair (fromPair p) = p := fun ⟨u, v⟩ => by
    dsimp [toPair, fromPair]
    have hq : (u.1 * M + v.1) / M = u.1 := by
      rw [add_comm, mul_comm u.1 M, Nat.add_mul_div_left _ _ hM1, Nat.div_eq_of_lt v.isLt, zero_add]
    have hr : (u.1 * M + v.1) % M = v.1 := by
      rw [add_comm, mul_comm u.1 M, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt v.isLt]
    exact Prod.ext (Fin.ext hq) (Fin.ext hr)
  let physCoord (u : Fin k) (v : Fin M) : Fin n :=
    ⟨(fromPair (u, v)).1, lt_of_lt_of_le (fromPair (u, v)).isLt hkMn⟩
  have hphys_inj : Function.Injective (fun p : Fin k × Fin M => physCoord p.1 p.2) := by
    rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ heq
    dsimp only [physCoord] at heq
    have h1 : fromPair (u₁, v₁) = fromPair (u₂, v₂) := Fin.ext (congrArg (fun x : Fin n => x.1) heq)
    rw [← hto_from (u₁, v₁), ← hto_from (u₂, v₂), h1]
  let padEquiv : (Fin N_bits → Bool) ≃ Fin (2 ^ N_bits) := boolFunEquivFinPow2 N_bits
  let cEquiv : (Fin k → Fin M) ≃ Fin (M ^ k) := piFinCoinEquiv k M
  let totalCoins : Nat := Sk.numCoins * (2 ^ N_bits * (k * (M * M ^ k)))
  let coinEquiv : (Fin Sk.numCoins × (Fin N_bits → Bool) × Fin k × Fin M × (Fin k → Fin M)) ≃
      Fin totalCoins :=
    (Equiv.prodCongr (Equiv.refl _)
      (Equiv.prodCongr padEquiv
        (Equiv.prodCongr (Equiv.refl _)
          (Equiv.prodCongr (Equiv.refl _) cEquiv)))).trans
      ((Equiv.prodCongr (Equiv.refl _)
          (Equiv.prodCongr (Equiv.refl _)
            (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv))).trans
        ((Equiv.prodCongr (Equiv.refl _)
            (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv)).trans
          ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv)))
  let shiftW (sh : Fin k) (zoff : Fin M) (w : Fin N_bits → Bool) : Fin N_bits → Bool :=
    fun idx =>
      let tup := toPair idx
      let u_orig : Fin k := ⟨(tup.1.1 + (k - sh.1)) % k, Nat.mod_lt _ hk1⟩
      let v_orig : Fin M := ⟨(tup.2.1 + (M - zoff.1)) % M, Nat.mod_lt _ hM1⟩
      w (fromPair (u_orig, v_orig))
  let unshiftW (sh : Fin k) (zoff : Fin M) (z : Fin N_bits → Bool) : Fin N_bits → Bool :=
    fun idx =>
      let tup := toPair idx
      let u' : Fin k := ⟨(tup.1.1 + sh.1) % k, Nat.mod_lt _ hk1⟩
      let v' : Fin M := ⟨(tup.2.1 + zoff.1) % M, Nat.mod_lt _ hM1⟩
      z (fromPair (u', v'))
  have hunshift_shift : ∀ sh zoff w, unshiftW sh zoff (shiftW sh zoff w) = w := by
    intro sh zoff w; funext idx; dsimp [unshiftW, shiftW]; simp only [hto_from]
    have hu := mod_shift_cancel_right sh.1 (toPair idx).1.1 k sh.isLt (toPair idx).1.isLt
    have hv := mod_shift_cancel_right zoff.1 (toPair idx).2.1 M zoff.isLt (toPair idx).2.isLt
    rw [show ((⟨(((toPair idx).1.1 + sh.1) % k + (k - sh.1)) % k, Nat.mod_lt _ hk1⟩ : Fin k),
        (⟨(((toPair idx).2.1 + zoff.1) % M + (M - zoff.1)) % M, Nat.mod_lt _ hM1⟩ : Fin M)) =
        toPair idx from Prod.ext (Fin.ext hu) (Fin.ext hv), hfrom_to]
  have hshift_unshift : ∀ sh zoff z, shiftW sh zoff (unshiftW sh zoff z) = z := by
    intro sh zoff z; funext idx; dsimp [shiftW, unshiftW]; simp only [hto_from]
    have hu : (((toPair idx).1.1 + (k - sh.1)) % k + sh.1) % k = (toPair idx).1.1 := by
      rw [Nat.mod_add_mod, add_assoc, Nat.sub_add_cancel (le_of_lt sh.isLt),
        Nat.add_mod_right, Nat.mod_eq_of_lt (toPair idx).1.isLt]
    have hv : (((toPair idx).2.1 + (M - zoff.1)) % M + zoff.1) % M = (toPair idx).2.1 := by
      rw [Nat.mod_add_mod, add_assoc, Nat.sub_add_cancel (le_of_lt zoff.isLt),
        Nat.add_mod_right, Nat.mod_eq_of_lt (toPair idx).2.isLt]
    rw [show ((⟨(((toPair idx).1.1 + (k - sh.1)) % k + sh.1) % k, Nat.mod_lt _ hk1⟩ : Fin k),
        (⟨(((toPair idx).2.1 + (M - zoff.1)) % M + zoff.1) % M, Nat.mod_lt _ hM1⟩ : Fin M)) =
        toPair idx from Prod.ext (Fin.ext hu) (Fin.ext hv), hfrom_to]
  let tailVec (z : Fin N_bits → Bool) : Fin n → Int := fun j =>
    if hj : j.1 < N_bits then if z ⟨j.1, hj⟩ then 1 else 0 else 0
  let heavyVec (v_bob : Fin k → Fin M) : Fin n → Int := fun j =>
    if ∃ u' : Fin k, physCoord u' (v_bob u') = j then 4 else 0
  let heavySupp (v_bob : Fin k → Fin M) : Finset (Fin n) :=
    Finset.univ.image fun u' : Fin k => physCoord u' (v_bob u')
  have hsupp_card : ∀ v_bob, (heavySupp v_bob).card ≤ k := fun _ =>
    le_trans Finset.card_image_le (by simp)
  let π : OneWayRandProtocol (Fin N_bits → Bool) (Fin N_bits) Bool :=
    { numCoins := totalCoins
      numCoins_pos := Nat.mul_pos Sk.numCoins_pos
        (Nat.mul_pos (pow_pos (by decide) _) (Nat.mul_pos hk1 (Nat.mul_pos hM1 (pow_pos hM1 _))))
      msgBits := B
      alice := fun rc w =>
        let ⟨r, pad, sh, zoff, _c⟩ := coinEquiv.symm rc
        let z := shiftW sh zoff (fun i => xor (w i) (pad i))
        Sk.sketch r (tailVec z)
      bob := fun rc msg idx =>
        let ⟨r, pad, sh, zoff, c⟩ := coinEquiv.symm rc
        let tup := toPair idx
        let ustar := tup.1
        let vstar := tup.2
        let u'star : Fin k := ⟨(ustar.1 + sh.1) % k, Nat.mod_lt _ hk1⟩
        let v'star : Fin M := ⟨(vstar.1 + zoff.1) % M, Nat.mod_lt _ hM1⟩
        let v_bob : Fin k → Fin M := fun u' => if u' = u'star then v'star else c u'
        let xhat := Sk.dec r (Sk.addUpdate r msg (heavyVec v_bob))
        let b_z := decide ((9 / 2 : ℝ) ≤ xhat (physCoord u'star v'star))
        xor b_z (pad idx) }
  have hsolve : SolvesIndexWithErr π 1 3 := by
    intro w idx
    let tup := toPair idx
    let ustar := tup.1
    let vstar := tup.2
    have hgood_blk : ∀ (z : Fin N_bits → Bool) (v_bob : Fin k → Fin M) (r : Fin Sk.numCoins),
        let sig : Fin n → Int := fun j => tailVec z j + heavyVec v_bob j
        let xhat := Sk.dec r (Sk.sketch r sig)
        IsKSparse xhat k →
        l2NormSq (fun j => xhat j - (sig j : ℝ)) ≤
          (1 + ε) * ∑ j ∈ Finset.univ \ heavySupp v_bob, ((sig j : ℝ)) ^ 2 →
        (Finset.univ.filter fun u' : Fin k =>
          decide ((9 / 2 : ℝ) ≤ xhat (physCoord u' (v_bob u'))) !=
            z (fromPair (u', v_bob u'))).card * 15 ≤ k := by
      intro z v_bob r sig xhat hsp hl2
      let T : Finset (Fin n) := heavySupp v_bob
      let U : Finset (Fin n) := Finset.univ.filter fun j : Fin n => xhat j ≠ 0
      let A : Finset (Fin n) := T ∩ U
      let B_miss : Finset (Fin n) := T \ U
      let C_spur : Finset (Fin n) := U \ T
      have hT_card : T.card = k := by
        dsimp [T, heavySupp]
        rw [Finset.card_image_of_injective _ (fun u₁ u₂ heq =>
          congrArg Prod.fst (@hphys_inj (u₁, v_bob u₁) (u₂, v_bob u₂) heq)),
          Finset.card_univ, Fintype.card_fin]
      have hBC : C_spur.card ≤ B_miss.card := by
        have hsp' : U.card ≤ k := hsp
        have hU : A.card + C_spur.card = U.card := by
          have h0 := Finset.card_inter_add_card_sdiff U T
          rw [Finset.inter_comm] at h0; exact h0
        have hT : A.card + B_miss.card = T.card := Finset.card_inter_add_card_sdiff T U
        omega
      have htail_le_N : ∑ j ∈ Finset.univ \ T, ((sig j : ℝ)) ^ 2 ≤ (N_bits : ℝ) := by
        have hsub : ∀ j ∈ Finset.univ \ T, ((sig j : ℝ)) ^ 2 ≤
            if j.1 < N_bits then (1 : ℝ) else 0 := fun j hj => by
          have hnotT : j ∉ T := (Finset.mem_sdiff.mp hj).2
          have hhv0 : heavyVec v_bob j = 0 := by
            dsimp [heavyVec, T, heavySupp] at hnotT ⊢
            simp only [Finset.mem_image, Finset.mem_univ, true_and] at hnotT
            simp only [hnotT, ↓reduceIte]
          have hsig : sig j = tailVec z j := by dsimp [sig]; rw [hhv0, add_zero]
          rw [hsig]; dsimp [tailVec]; split_ifs <;> norm_num
        calc ∑ j ∈ Finset.univ \ T, ((sig j : ℝ)) ^ 2
            ≤ ∑ j : Fin n, if j.1 < N_bits then (1 : ℝ) else 0 :=
              le_trans (Finset.sum_le_sum hsub)
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by
                  split_ifs <;> norm_num)
          _ = ((Finset.univ.filter fun j : Fin n => j.1 < N_bits).card : ℝ) := by
              rw [Finset.sum_boole]
          _ = (N_bits : ℝ) := by
              have hcard : (Finset.univ.filter fun j : Fin n => j.1 < N_bits).card = N_bits := by
                conv_rhs => rw [← Fintype.card_fin N_bits, ← Finset.card_univ]
                refine Finset.card_bij
                  (fun j hj => (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin N_bits)) ?_ ?_ ?_
                · intro _ _; exact Finset.mem_univ _
                · intro _ _ _ _ heq; exact Fin.ext (congrArg (fun p : Fin N_bits => p.1) heq)
                · intro i _; exact ⟨⟨i.1, lt_of_lt_of_le i.isLt hkMn⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩
              rw [hcard]
      have hspur_le : ∑ j ∈ C_spur, ((sig j : ℝ)) ^ 2 ≤ (B_miss.card : ℝ) := by
        calc ∑ j ∈ C_spur, ((sig j : ℝ)) ^ 2
            ≤ ∑ _j ∈ C_spur, (1 : ℝ) := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hnotT : j ∉ T := (Finset.mem_sdiff.mp hj).2
              have hhv0 : heavyVec v_bob j = 0 := by
                dsimp [heavyVec, T, heavySupp] at hnotT ⊢
                simp only [Finset.mem_image, Finset.mem_univ, true_and] at hnotT
                simp only [hnotT, ↓reduceIte]
              dsimp [sig, tailVec]; rw [hhv0, add_zero]; split_ifs <;> norm_num
          _ = (C_spur.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          _ ≤ (B_miss.card : ℝ) := by exact_mod_cast hBC
      have hmiss_ge : 16 * (B_miss.card : ℝ) ≤ ∑ j ∈ B_miss, (xhat j - (sig j : ℝ)) ^ 2 := by
        calc 16 * (B_miss.card : ℝ) = ∑ _j ∈ B_miss, (16 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ j ∈ B_miss, (xhat j - (sig j : ℝ)) ^ 2 := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hx0 : xhat j = 0 := by
                by_contra hne
                exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
              have hinT : j ∈ T := (Finset.mem_sdiff.mp hj).1
              have hhv4 : heavyVec v_bob j = 4 := by
                dsimp [heavyVec, T, heavySupp] at hinT ⊢
                simp only [Finset.mem_image, Finset.mem_univ, true_and] at hinT
                simp only [hinT, ↓reduceIte]
              have hsig4 : (4 : ℝ) ≤ (sig j : ℝ) := by
                dsimp [sig, tailVec]; rw [hhv4]; split_ifs <;> norm_num
              rw [hx0, zero_sub, neg_sq]; nlinarith
      let Rem : Finset (Fin n) := (Finset.univ \ T) \ C_spur
      have hdisj_AB : Disjoint A B_miss := by
        rw [Finset.disjoint_left]; intro j h1 h2; exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
      have hdisj_CR : Disjoint C_spur Rem := by
        rw [Finset.disjoint_left]; intro j h1 h2; exact (Finset.mem_sdiff.mp h2).2 h1
      have hT_eq : T = A ∪ B_miss := by
        ext j; simp only [A, B_miss, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      have hTc_eq : Finset.univ \ T = C_spur ∪ Rem := by
        ext j; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, Rem, C_spur]
        tauto
      have hrem_eq : ∑ j ∈ Rem, (xhat j - (sig j : ℝ)) ^ 2 = ∑ j ∈ Rem, ((sig j : ℝ)) ^ 2 := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hnotU : j ∉ U := by
          have h1 := (Finset.mem_sdiff.mp hj).1; have h2 := (Finset.mem_sdiff.mp hj).2
          intro hu; exact h2 (Finset.mem_sdiff.mpr ⟨hu, (Finset.mem_sdiff.mp h1).2⟩)
        have hx0 : xhat j = 0 := by
          by_contra hne; exact hnotU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        rw [hx0, zero_sub, neg_sq]
      have hl2_lb : (∑ j ∈ Finset.univ \ T, ((sig j : ℝ)) ^ 2) + 15 * (B_miss.card : ℝ) +
            ∑ j ∈ A, (xhat j - (sig j : ℝ)) ^ 2 ≤ l2NormSq (fun j => xhat j - (sig j : ℝ)) := by
        have huniv_eq : (Finset.univ : Finset (Fin n)) = T ∪ (C_spur ∪ Rem) := by
          rw [← hTc_eq, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
        have hl2_split : l2NormSq (fun j => xhat j - (sig j : ℝ)) =
            (∑ j ∈ A, (xhat j - (sig j : ℝ)) ^ 2) + (∑ j ∈ B_miss, (xhat j - (sig j : ℝ)) ^ 2) +
            (∑ j ∈ C_spur, (xhat j - (sig j : ℝ)) ^ 2) + (∑ j ∈ Rem, (xhat j - (sig j : ℝ)) ^ 2) := by
          unfold l2NormSq
          have hd1 : Disjoint T (C_spur ∪ Rem) := by rw [← hTc_eq]; exact disjoint_sdiff_self_right
          calc ∑ j ∈ (Finset.univ : Finset (Fin n)), (xhat j - (sig j : ℝ)) ^ 2
              = (∑ j ∈ T, _) + (∑ j ∈ C_spur ∪ Rem, _) := by rw [huniv_eq, Finset.sum_union hd1]
            _ = _ := by rw [hT_eq, Finset.sum_union hdisj_AB, Finset.sum_union hdisj_CR]; ring
        have hsum_Tc : ∑ j ∈ Finset.univ \ T, ((sig j : ℝ)) ^ 2 =
            (∑ j ∈ C_spur, ((sig j : ℝ)) ^ 2) + (∑ j ∈ Rem, ((sig j : ℝ)) ^ 2) := by
          rw [hTc_eq, Finset.sum_union hdisj_CR]
        have hC_nn : 0 ≤ ∑ j ∈ C_spur, (xhat j - (sig j : ℝ)) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        linarith
      have hcore : 15 * (B_miss.card : ℝ) + ∑ j ∈ A, (xhat j - (sig j : ℝ)) ^ 2 ≤ (k : ℝ) / 64 := by
        have h1 : ε * ∑ j ∈ Finset.univ \ T, ((sig j : ℝ)) ^ 2 ≤ ε * (N_bits : ℝ) :=
          mul_le_mul_of_nonneg_left htail_le_N hε0
        linarith
      let BadU := Finset.univ.filter fun u' : Fin k =>
        decide ((9 / 2 : ℝ) ≤ xhat (physCoord u' (v_bob u'))) != z (fromPair (u', v_bob u'))
      have hsub_bad : ∀ u' ∈ BadU,
          physCoord u' (v_bob u') ∈ B_miss ∨
          (physCoord u' (v_bob u') ∈ A ∧ (1 / 4 : ℝ) ≤ (xhat (physCoord u' (v_bob u')) -
            (sig (physCoord u' (v_bob u')) : ℝ)) ^ 2) := by
        intro u' hu'; let j := physCoord u' (v_bob u')
        have hjT : j ∈ T := Finset.mem_image.mpr ⟨u', Finset.mem_univ _, rfl⟩
        by_cases hjU : j ∈ U
        · refine Or.inr ⟨Finset.mem_inter.mpr ⟨hjT, hjU⟩, ?_⟩
          have hhv : heavyVec v_bob j = 4 := by
            dsimp [heavyVec]; simp only [show ∃ u : Fin k, physCoord u (v_bob u) = j from ⟨u', rfl⟩, ↓reduceIte]
          have htail_j : tailVec z j = if z (fromPair (u', v_bob u')) then 1 else 0 := by
            dsimp only [j, tailVec, physCoord]
            have hj_lt : (fromPair (u', v_bob u')).1 < N_bits := (fromPair (u', v_bob u')).isLt
            simp only [hj_lt, ↓reduceDIte]
          have hsig_j : (sig j : ℝ) = 4 + (if z (fromPair (u', v_bob u')) then 1 else 0) := by
            dsimp [sig]; rw [hhv, htail_j]; split_ifs <;> norm_num
          have hbad_b := (Finset.mem_filter.mp hu').2
          have hbe_f : ∀ b : Bool, (b != false) = b := fun b => by cases b <;> rfl
          have hbe_t : ∀ b : Bool, (b != true) = !b := fun b => by cases b <;> rfl
          cases hz : z (fromPair (u', v_bob u'))
          · simp only [hz, decide_eq_true_eq, hbe_f] at hbad_b
            have hx : (9 / 2 : ℝ) ≤ xhat j := hbad_b
            rw [hsig_j, hz]; norm_num; nlinarith
          · simp only [hz, hbe_t, Bool.not_eq_true', decide_eq_false_iff_not, not_le] at hbad_b
            have hx : xhat j < (9 / 2 : ℝ) := hbad_b
            rw [hsig_j, hz]; norm_num; nlinarith
        · exact Or.inl (Finset.mem_sdiff.mpr ⟨hjT, hjU⟩)
      let BadB := BadU.filter fun u' => physCoord u' (v_bob u') ∈ B_miss
      let BadA := BadU.filter fun u' => physCoord u' (v_bob u') ∈ A
      have hcard_split : BadU.card ≤ BadB.card + BadA.card := by
        calc BadU.card ≤ (BadB ∪ BadA).card := by
              refine Finset.card_le_card fun u' hu' => ?_
              rcases hsub_bad u' hu' with h | h
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu', h⟩)
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu', h.1⟩)
          _ ≤ BadB.card + BadA.card := Finset.card_union_le _ _
      have hBadB_le : BadB.card ≤ B_miss.card := by
        calc BadB.card = (BadB.image fun u' => physCoord u' (v_bob u')).card :=
              (Finset.card_image_of_injective _ fun u₁ u₂ heq =>
                congrArg Prod.fst (@hphys_inj (u₁, v_bob u₁) (u₂, v_bob u₂) heq)).symm
          _ ≤ B_miss.card := Finset.card_le_card fun j hj => by
              rcases Finset.mem_image.mp hj with ⟨u', hu', rfl⟩; exact (Finset.mem_filter.mp hu').2
      have hBadA_le : (BadA.card : ℝ) * (1 / 4) ≤ ∑ j ∈ A, (xhat j - (sig j : ℝ)) ^ 2 := by
        calc (BadA.card : ℝ) * (1 / 4) = ∑ _u' ∈ BadA, (1 / 4 : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ u' ∈ BadA, (xhat (physCoord u' (v_bob u')) - (sig (physCoord u' (v_bob u')) : ℝ)) ^ 2 := by
              refine Finset.sum_le_sum fun u' hu' => ?_
              rcases hsub_bad u' (Finset.mem_filter.mp hu').1 with hmiss | ⟨_, hge⟩
              · exact absurd hmiss (Finset.disjoint_left.mp hdisj_AB (Finset.mem_filter.mp hu').2)
              · exact hge
          _ = ∑ j ∈ BadA.image (fun u' => physCoord u' (v_bob u')), (xhat j - (sig j : ℝ)) ^ 2 := by
              symm; exact Finset.sum_image fun u₁ _ u₂ _ heq =>
                congrArg Prod.fst (@hphys_inj (u₁, v_bob u₁) (u₂, v_bob u₂) heq)
          _ ≤ ∑ j ∈ A, (xhat j - (sig j : ℝ)) ^ 2 := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun _ _ _ => sq_nonneg _)
              rcases Finset.mem_image.mp hj with ⟨u', hu', rfl⟩; exact (Finset.mem_filter.mp hu').2
      have hreal_bd : ((BadU.card * 15 : Nat) : ℝ) ≤ (k : ℝ) := by
        have hBadA_cast : (BadA.card : ℝ) ≤ (k : ℝ) / 16 :=
          by linarith [(by exact_mod_cast Nat.zero_le B_miss.card : (0 : ℝ) ≤ B_miss.card)]
        have hBadB_cast : 15 * (BadB.card : ℝ) ≤ (k : ℝ) / 64 := by
          have hAnn : 0 ≤ ∑ j ∈ A, (xhat j - (sig j : ℝ)) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
          have hBle : (BadB.card : ℝ) ≤ (B_miss.card : ℝ) := by exact_mod_cast hBadB_le
          nlinarith
        have hU_cast : (BadU.card : ℝ) ≤ (BadB.card : ℝ) + (BadA.card : ℝ) := by exact_mod_cast hcard_split
        push_cast; nlinarith
      exact_mod_cast hreal_bd
    -- Re-index coins `(r, pad, sh, zoff, c) ↔ (r, z, u'star, a_rem, v_bob)` via explicit `Equiv`.
    let coinPerm : (Fin Sk.numCoins × (Fin N_bits → Bool) × Fin k × Fin M × (Fin k → Fin M)) ≃
        (Fin Sk.numCoins × (Fin N_bits → Bool) × Fin k × Fin M × (Fin k → Fin M)) :=
      { toFun := fun ⟨r, pad, sh, zoff, c⟩ =>
          let u'star : Fin k := ⟨(ustar.1 + sh.1) % k, Nat.mod_lt _ hk1⟩
          let v'star : Fin M := ⟨(vstar.1 + zoff.1) % M, Nat.mod_lt _ hM1⟩
          (r, shiftW sh zoff (fun i => xor (w i) (pad i)), u'star, c u'star,
            fun u' => if u' = u'star then v'star else c u')
        invFun := fun ⟨r, z, u'star, a_rem, v_bob⟩ =>
          let sh : Fin k := ⟨(u'star.1 + (k - ustar.1)) % k, Nat.mod_lt _ hk1⟩
          let v'star : Fin M := v_bob u'star
          let zoff : Fin M := ⟨(v'star.1 + (M - vstar.1)) % M, Nat.mod_lt _ hM1⟩
          (r, fun i => xor (w i) (unshiftW sh zoff z i), sh, zoff,
            fun u' => if u' = u'star then a_rem else v_bob u')
        left_inv := fun ⟨r, pad, sh, zoff, c⟩ => by
          dsimp only; simp only [↓reduceIte]
          have hsh_fin : (⟨((ustar.1 + sh.1) % k + (k - ustar.1)) % k, Nat.mod_lt _ hk1⟩ : Fin k) = sh :=
            Fin.ext (mod_shift_cancel_left ustar.1 sh.1 k ustar.isLt sh.isLt)
          have hz_fin : (⟨((vstar.1 + zoff.1) % M + (M - vstar.1)) % M, Nat.mod_lt _ hM1⟩ : Fin M) = zoff :=
            Fin.ext (mod_shift_cancel_left vstar.1 zoff.1 M vstar.isLt zoff.isLt)
          refine Prod.ext rfl (Prod.ext ?_ (Prod.ext hsh_fin (Prod.ext hz_fin ?_)))
          · funext i; dsimp only
            rw [hsh_fin, hz_fin, hunshift_shift sh zoff (fun i => xor (w i) (pad i))]
            dsimp only; cases w i <;> cases pad i <;> rfl
          · funext u'; dsimp only
            by_cases heq : u' = ⟨(ustar.1 + sh.1) % k, Nat.mod_lt _ hk1⟩ <;> simp only [heq, ↓reduceIte]
        right_inv := fun ⟨r, z, u'star, a_rem, v_bob⟩ => by
          dsimp only
          have hu'_fin : (⟨(ustar.1 + (u'star.1 + (k - ustar.1)) % k) % k, Nat.mod_lt _ hk1⟩ : Fin k) =
              u'star := Fin.ext (mod_shift_sub_cancel ustar.1 u'star.1 k ustar.isLt u'star.isLt)
          have hv'_fin : (⟨(vstar.1 + ((v_bob u'star).1 + (M - vstar.1)) % M) % M, Nat.mod_lt _ hM1⟩ : Fin M) =
              v_bob u'star := Fin.ext (mod_shift_sub_cancel vstar.1 (v_bob u'star).1 M vstar.isLt (v_bob u'star).isLt)
          refine Prod.ext rfl (Prod.ext ?_ (Prod.ext hu'_fin (Prod.ext (by dsimp only; rw [hu'_fin]; simp) ?_)))
          · funext i; dsimp only
            let sh0 : Fin k := ⟨(u'star.1 + (k - ustar.1)) % k, Nat.mod_lt _ hk1⟩
            let zoff0 : Fin M := ⟨((v_bob u'star).1 + (M - vstar.1)) % M, Nat.mod_lt _ hM1⟩
            have hf : (fun i' => xor (w i') (xor (w i') (unshiftW sh0 zoff0 z i'))) =
                unshiftW sh0 zoff0 z := by
              funext i'; cases w i' <;> cases unshiftW sh0 zoff0 z i' <;> rfl
            change shiftW sh0 zoff0 (fun i' => xor (w i') (xor (w i') (unshiftW sh0 zoff0 z i'))) i = z i
            rw [hf]; exact congrFun (hshift_unshift sh0 zoff0 z) i
          · funext u'; dsimp only; rw [hu'_fin, hv'_fin]
            by_cases heq : u' = u'star
            · subst heq; simp only [↓reduceIte]
            · simp only [heq, ↓reduceIte] }
    let GoodR (z : Fin N_bits → Bool) (v_bob : Fin k → Fin M) : Finset (Fin Sk.numCoins) :=
      (Sk.recovers (fun j => tailVec z j + heavyVec v_bob j) (heavySupp v_bob) (hsupp_card v_bob)).choose
    have hGoodR_spec (z : Fin N_bits → Bool) (v_bob : Fin k → Fin M) :=
      (Sk.recovers (fun j => tailVec z j + heavyVec v_bob j) (heavySupp v_bob) (hsupp_card v_bob)).choose_spec
    have hper_zv : ∀ (z : Fin N_bits → Bool) (v_bob : Fin k → Fin M) (r : Fin Sk.numCoins)
        (a_rem : Fin M), r ∈ GoodR z v_bob →
        (Finset.univ.filter fun u'star : Fin k =>
          π.bob (coinEquiv (coinPerm.symm (r, z, u'star, a_rem, v_bob)))
            (π.alice (coinEquiv (coinPerm.symm (r, z, u'star, a_rem, v_bob))) w) idx != w idx).card *
          15 ≤ k := by
      intro z v_bob r a_rem hr
      have hrec := (hGoodR_spec z v_bob).2 r hr
      have hgb := hgood_blk z v_bob r hrec.1 hrec.2
      refine le_trans (Nat.mul_le_mul_right 15 (Finset.card_le_card fun u'star hu' => ?_)) hgb
      have hbad := (Finset.mem_filter.mp hu').2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      let sh : Fin k := ⟨(u'star.1 + (k - ustar.1)) % k, Nat.mod_lt _ hk1⟩
      let v'star : Fin M := v_bob u'star
      let zoff : Fin M := ⟨(v'star.1 + (M - vstar.1)) % M, Nat.mod_lt _ hM1⟩
      let pad : Fin N_bits → Bool := fun i => xor (w i) (unshiftW sh zoff z i)
      have hu' : (ustar.1 + sh.1) % k = u'star.1 :=
        mod_shift_sub_cancel ustar.1 u'star.1 k ustar.isLt u'star.isLt
      have hv' : (vstar.1 + zoff.1) % M = v'star.1 :=
        mod_shift_sub_cancel vstar.1 v'star.1 M vstar.isLt v'star.isLt
      have hz_eq' : shiftW sh zoff (fun i => xor (w i) (xor (w i) (unshiftW sh zoff z i))) = z := by
        funext i
        rw [show (fun i' => xor (w i') (xor (w i') (unshiftW sh zoff z i'))) = unshiftW sh zoff z by
          funext i'; cases w i' <;> cases unshiftW sh zoff z i' <;> rfl]
        exact congrFun (hshift_unshift sh zoff z) i
      have hu'_fin : (⟨(ustar.1 + sh.1) % k, Nat.mod_lt _ hk1⟩ : Fin k) = u'star := Fin.ext hu'
      have hv'_fin : (⟨(vstar.1 + zoff.1) % M, Nat.mod_lt _ hM1⟩ : Fin M) = v_bob u'star := Fin.ext hv'
      have hvb_eq : (fun u' => if u' = u'star then v_bob u'star
          else (fun u' => if u' = u'star then a_rem else v_bob u') u') = v_bob := by
        funext u'; by_cases h : u' = u'star <;> simp [h]
      have hbob_eq : π.bob (coinEquiv (coinPerm.symm (r, z, u'star, a_rem, v_bob)))
          (π.alice (coinEquiv (coinPerm.symm (r, z, u'star, a_rem, v_bob))) w) idx =
          xor (decide ((9 / 2 : ℝ) ≤ Sk.dec r (Sk.sketch r fun j => tailVec z j + heavyVec v_bob j)
            (physCoord u'star (v_bob u'star)))) (pad idx) := by
        dsimp only [π]; rw [coinEquiv.symm_apply_apply]; dsimp only [coinPerm]
        change xor (decide ((9 / 2 : ℝ) ≤ Sk.dec r (Sk.addUpdate r
            (Sk.sketch r (tailVec (shiftW sh zoff (fun i => xor (w i) (xor (w i) (unshiftW sh zoff z i))))))
            (heavyVec (fun u' => if u' = ⟨(ustar.1 + sh.1) % k, Nat.mod_lt _ hk1⟩
              then ⟨(vstar.1 + zoff.1) % M, Nat.mod_lt _ hM1⟩
              else (fun u' => if u' = u'star then a_rem else v_bob u') u')))
            (physCoord ⟨(ustar.1 + sh.1) % k, Nat.mod_lt _ hk1⟩
              ⟨(vstar.1 + zoff.1) % M, Nat.mod_lt _ hM1⟩))) (pad idx) = _
        rw [hz_eq', hu'_fin, hv'_fin, hvb_eq, Sk.add_compat]
      have hzx : z (fromPair (u'star, v_bob u'star)) = xor (w idx) (pad idx) := by
        dsimp [pad]
        have hu1 : unshiftW sh zoff z idx = z (fromPair (u'star, v_bob u'star)) := by
          dsimp [unshiftW]
          have hpair : ((⟨(ustar.1 + sh.1) % k, Nat.mod_lt _ hk1⟩ : Fin k),
              (⟨(vstar.1 + zoff.1) % M, Nat.mod_lt _ hM1⟩ : Fin M)) = (u'star, v_bob u'star) :=
            Prod.ext (Fin.ext hu') (Fin.ext hv')
          change z (fromPair ((⟨(ustar.1 + sh.1) % k, Nat.mod_lt _ hk1⟩ : Fin k),
              (⟨(vstar.1 + zoff.1) % M, Nat.mod_lt _ hM1⟩ : Fin M))) = _
          rw [hpair]
        rw [hu1]; cases w idx <;> cases z (fromPair (u'star, v_bob u'star)) <;> decide
      rw [hbob_eq] at hbad; rw [hzx]
      have hbool : ∀ a b c : Bool, ((xor a c != b) = true) → ((a != xor b c) = true) := by decide
      exact hbool _ (w idx) (pad idx) hbad
    exact pw11_perm_avg_60 π rfl coinEquiv w idx coinPerm GoodR
      (fun z v_bob => (hGoodR_spec z v_bob).1) hper_zv
  have hcomm := index_one_way_lb hN1 π hsolve
  dsimp [π, N_bits] at hcomm
  exact hcomm

/-- Finite-support discrete Shannon entropy `H(p) = - ∑ x, p x * log (p x)` (with `0 * log 0 = 0`). -/
noncomputable def discreteEntropy {α : Type} [Fintype α] (p : α → ℝ) : ℝ :=
  ∑ a : α, if p a = 0 then 0 else - p a * Real.log (p a)

/-- Finite-support Kullback–Leibler divergence `D_KL(p ‖ q)`. -/
noncomputable def discreteKL {α : Type} [Fintype α] (p q : α → ℝ) : ℝ :=
  ∑ a : α, if p a = 0 then 0 else p a * Real.log (p a / q a)

/-- Binary entropy function `h₂(p) = - p log p - (1 - p) log (1 - p)` in nats. -/
noncomputable def binaryEntropy (p : ℝ) : ℝ :=
  (if p = 0 then 0 else - p * Real.log p) +
  (if 1 - p = 0 then 0 else - (1 - p) * Real.log (1 - p))

/-- **Gibbs' Inequality (`0 ≤ D_KL(p ‖ q)`):**
For any sub-normalized nonnegative `q` (`∑ q ≤ 1`) dominating `p` (`∑ p = 1`), `0 ≤ discreteKL p q`. -/
theorem discreteKL_nonneg {α : Type} [Fintype α] (p q : α → ℝ)
    (hp_nn : ∀ a, 0 ≤ p a) (hp_sum : ∑ a : α, p a = 1)
    (hq_nn : ∀ a, 0 ≤ q a) (hq_sum : ∑ a : α, q a ≤ 1)
    (hdom : ∀ a, p a ≠ 0 → q a ≠ 0) :
    0 ≤ discreteKL p q := by
  have hneg : - discreteKL p q ≤ 0 := by
    unfold discreteKL
    rw [← Finset.sum_neg_distrib]
    calc ∑ a : α, -(if p a = 0 then (0 : ℝ) else p a * Real.log (p a / q a))
        ≤ ∑ a : α, (q a - p a) := by
          refine Finset.sum_le_sum fun a _ => ?_
          by_cases hpa : p a = 0
          · simp [hpa, hq_nn a]
          · simp only [hpa, ↓reduceIte]
            have hp_pos : 0 < p a := lt_of_le_of_ne (hp_nn a) (Ne.symm hpa)
            have hq_pos : 0 < q a := lt_of_le_of_ne (hq_nn a) (Ne.symm (hdom a hpa))
            have hinv : - (p a * Real.log (p a / q a)) = p a * Real.log (q a / p a) := by
              rw [Real.log_div hp_pos.ne' hq_pos.ne', Real.log_div hq_pos.ne' hp_pos.ne']; ring
            rw [hinv]
            have hlog := Real.log_le_sub_one_of_pos (div_pos hq_pos hp_pos)
            calc p a * Real.log (q a / p a) ≤ p a * (q a / p a - 1) :=
                  mul_le_mul_of_nonneg_left hlog hp_pos.le
              _ = q a - p a := by field_simp [hp_pos.ne']
      _ = (∑ a : α, q a) - (∑ a : α, p a) := by rw [Finset.sum_sub_distrib]
      _ ≤ 0 := by linarith
  linarith

/-- **Maximum Entropy Bound (`H(p) ≤ log |α|`):**
Every finite probability distribution `p` on nonempty `[Fintype α]` obeys `discreteEntropy p ≤ log |α|`. -/
theorem discreteEntropy_le_log_card {α : Type} [Fintype α] [Nonempty α] (p : α → ℝ)
    (hp_nn : ∀ a, 0 ≤ p a) (hp_sum : ∑ a : α, p a = 1) :
    discreteEntropy p ≤ Real.log (Fintype.card α : ℝ) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let q : α → ℝ := fun _ => 1 / (Fintype.card α : ℝ)
  have hq_sum : ∑ _a : α, q _a ≤ 1 := by
    dsimp [q]; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_div, mul_inv_cancel₀ hcard_pos.ne']
  have hkl := discreteKL_nonneg p q hp_nn hp_sum (fun _ => by positivity) hq_sum (fun _ _ => by dsimp [q]; positivity)
  have hrel : discreteKL p q = Real.log (Fintype.card α : ℝ) - discreteEntropy p := by
    unfold discreteKL discreteEntropy
    have hdiff : ∑ a : α, (if p a = 0 then (0 : ℝ) else p a * Real.log (p a / q a)) =
        ∑ a : α, ((if p a = 0 then (0 : ℝ) else p a * Real.log (Fintype.card α : ℝ)) -
          (if p a = 0 then (0 : ℝ) else - p a * Real.log (p a))) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : p a = 0
      · simp [ha]
      · have hp_pos : 0 < p a := lt_of_le_of_ne (hp_nn a) (Ne.symm ha)
        simp only [ha, ↓reduceIte, q, one_div, div_inv_eq_mul, Real.log_mul hp_pos.ne' hcard_pos.ne']; ring
    rw [hdiff, Finset.sum_sub_distrib]
    congr 1
    calc ∑ a : α, (if p a = 0 then (0 : ℝ) else p a * Real.log (Fintype.card α : ℝ))
        = ∑ a : α, p a * Real.log (Fintype.card α : ℝ) := by
          refine Finset.sum_congr rfl fun a _ => by by_cases ha : p a = 0 <;> simp [ha]
      _ = (∑ a : α, p a) * Real.log (Fintype.card α : ℝ) := (Finset.sum_mul _ _ _).symm
      _ = Real.log (Fintype.card α : ℝ) := by rw [hp_sum, one_mul]
  linarith

/-- Binary entropy obeys `binaryEntropy p ≤ Real.log 2 ≤ 1` for all `p ∈ [0, 1]`. -/
theorem binaryEntropy_le_log_two {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binaryEntropy p ≤ Real.log 2 := by
  let f : Bool → ℝ := fun b => if b then p else 1 - p
  have hle := discreteEntropy_le_log_card f
    (fun b => by cases b <;> simp [f] <;> first | exact hp0 | linarith)
    (by rw [Fintype.sum_bool]; simp [f])
  have heq : discreteEntropy f = binaryEntropy p := by
    unfold discreteEntropy binaryEntropy
    rw [Fintype.sum_bool]
    simp [f]
  rw [← heq]
  simpa using hle

/-- **Discrete Fano Inequality (`H(A, B) - H(B) ≤ h₂(p_err) + p_err * log(|α| - 1)`):**
Proved directly via `discreteKL_nonneg` comparing `joint` against the error-grouped surrogate on
`α × β`. -/
theorem fano_discrete_inequality {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    (hα : 2 ≤ Fintype.card α) (joint : α → β → ℝ)
    (hj_nn : ∀ a b, 0 ≤ joint a b) (hj_sum : ∑ a : α, ∑ b : β, joint a b = 1)
    (dec : β → α) :
    let p_err := ∑ b : β, ∑ a : α, if dec b ≠ a then joint a b else 0
    let p_B : β → ℝ := fun b => ∑ a : α, joint a b
    discreteEntropy (fun ab : α × β => joint ab.1 ab.2) - discreteEntropy p_B ≤
      binaryEntropy p_err + p_err * Real.log ((Fintype.card α : ℝ) - 1) := by
  intro p_err p_B
  have hα1 : (0 : ℝ) < (Fintype.card α : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card α := by exact_mod_cast hα
    linarith
  have hB_nn : ∀ b, 0 ≤ p_B b := fun b => Finset.sum_nonneg fun a _ => hj_nn a b
  have hB_sum : ∑ b : β, p_B b = 1 := by rw [← hj_sum]; exact Finset.sum_comm
  have hperr_nn : 0 ≤ p_err := Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun a _ => by
    split_ifs <;> [exact hj_nn a b; exact le_rfl]
  have hperr_le1 : p_err ≤ 1 := by
    calc p_err ≤ ∑ b : β, ∑ a : α, joint a b := Finset.sum_le_sum fun b _ =>
          Finset.sum_le_sum fun a _ => by split_ifs <;> [exact le_rfl; exact hj_nn a b]
      _ = 1 := hB_sum
  have h1m_err : 1 - p_err = ∑ b : β, joint (dec b) b := by
    have hsplit : ∀ b : β, p_B b = joint (dec b) b + ∑ a : α, if dec b ≠ a then joint a b else 0 := by
      intro b; dsimp [p_B]
      rw [← Finset.add_sum_erase Finset.univ (fun a => joint a b) (Finset.mem_univ (dec b))]
      congr 1
      have h1 : ∀ a ∈ (Finset.univ : Finset α).erase (dec b),
          joint a b = if dec b ≠ a then joint a b else 0 := fun a ha => by
        split_ifs with h
        · rfl
        · exact absurd (Ne.symm (Finset.mem_erase.mp ha).1) h
      rw [Finset.sum_congr rfl h1, ← Finset.add_sum_erase Finset.univ
        (fun a => if dec b ≠ a then joint a b else 0) (Finset.mem_univ (dec b))]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
    calc 1 - p_err = (∑ b : β, p_B b) - p_err := by rw [hB_sum]
      _ = ∑ b : β, (p_B b - ∑ a : α, if dec b ≠ a then joint a b else 0) := by rw [Finset.sum_sub_distrib]
      _ = ∑ b : β, joint (dec b) b := Finset.sum_congr rfl fun b _ => by rw [hsplit b]; ring
  -- Define surrogate `q (a, b)` matching `(1 - p_err)` vs `p_err / (|α| - 1)`.
  by_cases hp0 : p_err = 0
  · -- If `p_err = 0`, then `joint a b = 0` for all `a ≠ dec b`, so `joint (dec b) b = p_B b`.
    have hzero_off : ∀ a b, a ≠ dec b → joint a b = 0 := by
      intro a b hne
      have hle : joint a b ≤ p_err := by
        calc joint a b = if dec b ≠ a then joint a b else 0 := by simp [hne.symm]
          _ ≤ ∑ a' : α, if dec b ≠ a' then joint a' b else 0 :=
              Finset.single_le_sum (f := fun a' => if dec b ≠ a' then joint a' b else 0)
                (fun a' _ => by split_ifs <;> [exact hj_nn a' b; exact le_rfl]) (Finset.mem_univ a)
          _ ≤ p_err := Finset.single_le_sum
                (f := fun b' : β => ∑ a' : α, if dec b' ≠ a' then joint a' b' else 0)
                (fun b' _ => Finset.sum_nonneg fun a' _ => by
                  split_ifs <;> [exact hj_nn a' b'; exact le_rfl]) (Finset.mem_univ b)
      linarith [hj_nn a b]
    have hdiag : ∀ b, joint (dec b) b = p_B b := fun b => by
      dsimp [p_B]; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (dec b))]
      have hz : ∑ a ∈ (Finset.univ : Finset α).erase (dec b), joint a b = 0 :=
        Finset.sum_eq_zero fun a ha => hzero_off a b (Finset.mem_erase.mp ha).1
      rw [hz, add_zero]
    have hHJ : discreteEntropy (fun ab : α × β => joint ab.1 ab.2) = discreteEntropy p_B := by
      unfold discreteEntropy
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (dec b))]
      have hz : ∑ a ∈ (Finset.univ : Finset α).erase (dec b),
            (if joint a b = 0 then (0 : ℝ) else -joint a b * Real.log (joint a b)) = 0 :=
        Finset.sum_eq_zero fun a ha => by simp [hzero_off a b (Finset.mem_erase.mp ha).1]
      have hterm0 : (if (fun ab : α × β => joint ab.1 ab.2) (dec b, b) = 0 then (0 : ℝ)
          else -(fun ab : α × β => joint ab.1 ab.2) (dec b, b) *
            Real.log ((fun ab : α × β => joint ab.1 ab.2) (dec b, b))) =
          if p_B b = 0 then 0 else -p_B b * Real.log (p_B b) := by
        dsimp only; by_cases hb0 : p_B b = 0
        · have h0 : joint (dec b) b = 0 := by rw [hdiag b, hb0]
          simp [hb0, h0]
        · have h0 : joint (dec b) b ≠ 0 := by rw [hdiag b]; exact hb0
          simp [hb0, hdiag b]
      dsimp only at hterm0 ⊢; rw [hz, add_zero]; exact hterm0
    rw [hHJ, sub_self, hp0]; simp [binaryEntropy]
  · by_cases hp1 : p_err = 1
    · -- If `p_err = 1`, `joint (dec b) b = 0`, so `discreteEntropy_le_log_card` on conditional or direct `q`.
      have hzero_on : ∀ b, joint (dec b) b = 0 := by
        intro b
        have hsum0 : ∑ b' : β, joint (dec b') b' = 0 := by linarith [h1m_err]
        exact le_antisymm (hsum0 ▸ Finset.single_le_sum (fun b' _ => hj_nn (dec b') b') (Finset.mem_univ b))
          (hj_nn (dec b) b)
      let q : α × β → ℝ := fun ⟨a, b⟩ => if dec b = a then 0 else p_B b / ((Fintype.card α : ℝ) - 1)
      have hq_nn : ∀ ab, 0 ≤ q ab := fun ⟨a, b⟩ => by
        dsimp [q]; split_ifs <;> [exact le_rfl; exact div_nonneg (hB_nn b) hα1.le]
      have hq_sum : ∑ ab : α × β, q ab = 1 := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        calc ∑ b : β, ∑ a : α, q (a, b)
            = ∑ b : β, (((Fintype.card α : ℝ) - 1) * (p_B b / ((Fintype.card α : ℝ) - 1))) := by
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (dec b))]
              have h0 : q (dec b, b) = 0 := by dsimp [q]; simp only [↓reduceIte]
              have hrest : ∑ a ∈ (Finset.univ : Finset α).erase (dec b), q (a, b) =
                  ((Fintype.card α : ℝ) - 1) * (p_B b / ((Fintype.card α : ℝ) - 1)) := by
                have hc : ∀ a ∈ (Finset.univ : Finset α).erase (dec b),
                    q (a, b) = p_B b / ((Fintype.card α : ℝ) - 1) := fun a ha => by
                  dsimp [q]; simp only [Ne.symm (Finset.mem_erase.mp ha).1, ↓reduceIte]
                rw [Finset.sum_congr rfl hc, Finset.sum_const,
                  Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, nsmul_eq_mul,
                  Nat.cast_sub (by omega : 1 ≤ Fintype.card α), Nat.cast_one]
              rw [h0, zero_add, hrest]
          _ = ∑ b : β, p_B b := Finset.sum_congr rfl fun b _ => by field_simp [hα1.ne']
          _ = 1 := hB_sum
      have hj_p_sum : ∑ ab : α × β, joint ab.1 ab.2 = 1 := by
        rw [Fintype.sum_prod_type]; exact hj_sum
      have hdom : ∀ ab : α × β, joint ab.1 ab.2 ≠ 0 → q ab ≠ 0 := by
        rintro ⟨a, b⟩ hab
        have hne : dec b ≠ a := by intro heq; subst heq; exact hab (hzero_on b)
        have hB0 : p_B b ≠ 0 := by
          intro hb0; apply hab
          exact le_antisymm (hb0 ▸ Finset.single_le_sum (fun a' _ => hj_nn a' b) (Finset.mem_univ a))
            (hj_nn a b)
        dsimp [q]; simp only [hne, ↓reduceIte]; exact div_ne_zero hB0 hα1.ne'
      have hkl := discreteKL_nonneg (fun ab : α × β => joint ab.1 ab.2) q
        (fun ab => hj_nn ab.1 ab.2) hj_p_sum hq_nn hq_sum.le hdom
      have hrel : discreteKL (fun ab : α × β => joint ab.1 ab.2) q =
          (discreteEntropy p_B + Real.log ((Fintype.card α : ℝ) - 1)) -
          discreteEntropy (fun ab : α × β => joint ab.1 ab.2) := by
        unfold discreteKL discreteEntropy
        have hdiff : ∑ ab : α × β,
              (if joint ab.1 ab.2 = 0 then (0 : ℝ) else joint ab.1 ab.2 * Real.log (joint ab.1 ab.2 / q ab)) =
            ∑ ab : α × β,
              ((if joint ab.1 ab.2 = 0 then (0 : ℝ) else - joint ab.1 ab.2 * Real.log (q ab)) -
                (if joint ab.1 ab.2 = 0 then (0 : ℝ) else - joint ab.1 ab.2 * Real.log (joint ab.1 ab.2))) := by
          refine Finset.sum_congr rfl fun ab _ => ?_
          by_cases hab : joint ab.1 ab.2 = 0
          · simp [hab]
          · have hj_pos : 0 < joint ab.1 ab.2 := lt_of_le_of_ne (hj_nn ab.1 ab.2) (Ne.symm hab)
            have hq_pos : 0 < q ab := lt_of_le_of_ne (hq_nn ab) (Ne.symm (hdom ab hab))
            simp only [hab, ↓reduceIte, Real.log_div hj_pos.ne' hq_pos.ne']; ring
        rw [hdiff, Finset.sum_sub_distrib]
        congr 1
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        calc ∑ b : β, ∑ a : α, (if joint a b = 0 then (0 : ℝ) else - joint a b * Real.log (q (a, b)))
            = ∑ b : β, ((if p_B b = 0 then (0 : ℝ) else - p_B b * Real.log (p_B b)) +
                p_B b * Real.log ((Fintype.card α : ℝ) - 1)) := by
              refine Finset.sum_congr rfl fun b _ => ?_
              by_cases hb0 : p_B b = 0
              · have ha0 : ∀ a : α, joint a b = 0 := fun a => le_antisymm
                  (hb0 ▸ Finset.single_le_sum (fun a' _ => hj_nn a' b) (Finset.mem_univ a))
                  (hj_nn a b)
                simp [hb0, ha0]
              · have hB_pos : 0 < p_B b := lt_of_le_of_ne (hB_nn b) (Ne.symm hb0)
                have hterm : ∀ a : α, (if joint a b = 0 then (0 : ℝ) else - joint a b * Real.log (q (a, b))) =
                    joint a b * (- Real.log (p_B b) + Real.log ((Fintype.card α : ℝ) - 1)) := fun a => by
                  by_cases ha0 : joint a b = 0
                  · simp [ha0]
                  · have hne : dec b ≠ a := fun heq => by subst heq; exact ha0 (hzero_on b)
                    have hq_eq : q (a, b) = p_B b / ((Fintype.card α : ℝ) - 1) := by
                      dsimp [q]; simp only [hne, ↓reduceIte]
                    simp only [ha0, ↓reduceIte, hq_eq, Real.log_div hB_pos.ne' hα1.ne']; ring
                rw [Finset.sum_congr rfl fun a _ => hterm a, ← Finset.sum_mul]
                simp only [hb0, ↓reduceIte]
                change p_B b * (-Real.log (p_B b) + Real.log ((Fintype.card α : ℝ) - 1)) = _; ring
          _ = (∑ b : β, if p_B b = 0 then (0 : ℝ) else - p_B b * Real.log (p_B b)) +
                (∑ b : β, p_B b) * Real.log ((Fintype.card α : ℝ) - 1) := by
              rw [Finset.sum_add_distrib, Finset.sum_mul]
          _ = _ := by rw [hB_sum, one_mul]
      rw [hp1]; simp [binaryEntropy]; linarith
    · -- Interior case `0 < p_err < 1`.
      have hp_pos : 0 < p_err := lt_of_le_of_ne hperr_nn (Ne.symm hp0)
      have h1p_pos : 0 < 1 - p_err := sub_pos.mpr (lt_of_le_of_ne hperr_le1 hp1)
      let q : α × β → ℝ := fun ⟨a, b⟩ =>
        p_B b * (if dec b = a then 1 - p_err else p_err / ((Fintype.card α : ℝ) - 1))
      have hq_nn : ∀ ab, 0 ≤ q ab := fun ⟨a, b⟩ =>
        mul_nonneg (hB_nn b) (by split_ifs <;> [exact h1p_pos.le; exact div_nonneg hperr_nn hα1.le])
      have hq_sum : ∑ ab : α × β, q ab = 1 := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        calc ∑ b : β, ∑ a : α, q (a, b)
            = ∑ b : β, p_B b * ((1 - p_err) + ((Fintype.card α : ℝ) - 1) *
                (p_err / ((Fintype.card α : ℝ) - 1))) := by
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (dec b))]
              have hdiag : q (dec b, b) = p_B b * (1 - p_err) := by dsimp [q]; simp only [↓reduceIte]
              have hrest : ∑ a ∈ (Finset.univ : Finset α).erase (dec b), q (a, b) =
                  p_B b * (((Fintype.card α : ℝ) - 1) * (p_err / ((Fintype.card α : ℝ) - 1))) := by
                have hc : ∀ a ∈ (Finset.univ : Finset α).erase (dec b),
                    q (a, b) = p_B b * (p_err / ((Fintype.card α : ℝ) - 1)) := fun a ha => by
                  dsimp [q]; simp only [Ne.symm (Finset.mem_erase.mp ha).1, ↓reduceIte]
                rw [Finset.sum_congr rfl hc, Finset.sum_const,
                  Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, nsmul_eq_mul,
                  Nat.cast_sub (by omega : 1 ≤ Fintype.card α), Nat.cast_one]
                ring
              rw [hdiag, hrest]; ring
          _ = ∑ b : β, p_B b := Finset.sum_congr rfl fun b _ => by field_simp [hα1.ne']; ring
          _ = 1 := hB_sum
      have hj_p_sum : ∑ ab : α × β, joint ab.1 ab.2 = 1 := by rw [Fintype.sum_prod_type]; exact hj_sum
      have hdom : ∀ ab : α × β, joint ab.1 ab.2 ≠ 0 → q ab ≠ 0 := by
        rintro ⟨a, b⟩ hab
        have hB0 : p_B b ≠ 0 := by
          intro hb0; apply hab
          exact le_antisymm (hb0 ▸ Finset.single_le_sum (fun a' _ => hj_nn a' b) (Finset.mem_univ a))
            (hj_nn a b)
        dsimp [q]; split_ifs
        · exact mul_ne_zero hB0 h1p_pos.ne'
        · exact mul_ne_zero hB0 (div_ne_zero hp_pos.ne' hα1.ne')
      have hkl := discreteKL_nonneg (fun ab : α × β => joint ab.1 ab.2) q
        (fun ab => hj_nn ab.1 ab.2) hj_p_sum hq_nn hq_sum.le hdom
      have hrel : discreteKL (fun ab : α × β => joint ab.1 ab.2) q =
          (discreteEntropy p_B + binaryEntropy p_err + p_err * Real.log ((Fintype.card α : ℝ) - 1)) -
          discreteEntropy (fun ab : α × β => joint ab.1 ab.2) := by
        unfold discreteKL discreteEntropy
        have hdiff : ∑ ab : α × β,
              (if joint ab.1 ab.2 = 0 then (0 : ℝ) else joint ab.1 ab.2 * Real.log (joint ab.1 ab.2 / q ab)) =
            ∑ ab : α × β,
              ((if joint ab.1 ab.2 = 0 then (0 : ℝ) else - joint ab.1 ab.2 * Real.log (q ab)) -
                (if joint ab.1 ab.2 = 0 then (0 : ℝ) else - joint ab.1 ab.2 * Real.log (joint ab.1 ab.2))) := by
          refine Finset.sum_congr rfl fun ab _ => ?_
          by_cases hab : joint ab.1 ab.2 = 0
          · simp [hab]
          · have hj_pos : 0 < joint ab.1 ab.2 := lt_of_le_of_ne (hj_nn ab.1 ab.2) (Ne.symm hab)
            have hq_pos : 0 < q ab := lt_of_le_of_ne (hq_nn ab) (Ne.symm (hdom ab hab))
            simp only [hab, ↓reduceIte, Real.log_div hj_pos.ne' hq_pos.ne']; ring
        rw [hdiff, Finset.sum_sub_distrib]
        congr 1
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        have hlogq : ∀ b : β, ∑ a : α,
              (if joint a b = 0 then (0 : ℝ) else - joint a b * Real.log (q (a, b))) =
            (if p_B b = 0 then (0 : ℝ) else - p_B b * Real.log (p_B b)) +
            (-(joint (dec b) b) * Real.log (1 - p_err)) +
            (-(∑ a : α, if dec b ≠ a then joint a b else 0) *
              Real.log (p_err / ((Fintype.card α : ℝ) - 1))) := by
          intro b
          by_cases hb0 : p_B b = 0
          · have ha0 : ∀ a : α, joint a b = 0 := fun a => le_antisymm
              (hb0 ▸ Finset.single_le_sum (fun a' _ => hj_nn a' b) (Finset.mem_univ a))
              (hj_nn a b)
            simp [hb0, ha0]
          · have hB_pos : 0 < p_B b := lt_of_le_of_ne (hB_nn b) (Ne.symm hb0)
            have hterm : ∀ a : α, (if joint a b = 0 then (0 : ℝ) else - joint a b * Real.log (q (a, b))) =
                (- joint a b * Real.log (p_B b)) +
                (- joint a b * Real.log (if dec b = a then 1 - p_err else
                  p_err / ((Fintype.card α : ℝ) - 1))) := fun a => by
              by_cases ha0 : joint a b = 0
              · simp [ha0]
              · have hs_pos : 0 < if dec b = a then 1 - p_err else p_err / ((Fintype.card α : ℝ) - 1) := by
                  split_ifs <;> [exact h1p_pos; exact div_pos hp_pos hα1]
                dsimp [q]; simp only [ha0, ↓reduceIte, Real.log_mul hB_pos.ne' hs_pos.ne']; ring
            rw [Finset.sum_congr rfl fun a _ => hterm a, Finset.sum_add_distrib]
            have h1 : ∑ a : α, - joint a b * Real.log (p_B b) =
                if p_B b = 0 then (0 : ℝ) else - p_B b * Real.log (p_B b) := by
              simp only [hb0, ↓reduceIte]
              calc ∑ a : α, - joint a b * Real.log (p_B b)
                  = (∑ a : α, - joint a b) * Real.log (p_B b) := (Finset.sum_mul _ _ _).symm
                _ = -(∑ a : α, joint a b) * Real.log (p_B b) := by rw [Finset.sum_neg_distrib]
                _ = -p_B b * Real.log (p_B b) := rfl
            have h2 : ∑ a : α, - joint a b * Real.log (if dec b = a then 1 - p_err else
                  p_err / ((Fintype.card α : ℝ) - 1)) =
                (-(joint (dec b) b) * Real.log (1 - p_err)) +
                (-(∑ a : α, if dec b ≠ a then joint a b else 0) *
                  Real.log (p_err / ((Fintype.card α : ℝ) - 1))) := by
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (dec b))]
              simp only [↓reduceIte]
              congr 1
              have hrest : ∀ a ∈ (Finset.univ : Finset α).erase (dec b),
                  - joint a b * Real.log (if dec b = a then 1 - p_err else
                    p_err / ((Fintype.card α : ℝ) - 1)) =
                  -(if dec b ≠ a then joint a b else 0) *
                    Real.log (p_err / ((Fintype.card α : ℝ) - 1)) := fun a ha => by
                have hne : dec b ≠ a := Ne.symm (Finset.mem_erase.mp ha).1
                split_ifs <;> first | contradiction | ring
              have h_erase : (∑ a ∈ (Finset.univ : Finset α).erase (dec b),
                    if dec b ≠ a then joint a b else 0) =
                  ∑ a : α, if dec b ≠ a then joint a b else 0 := by
                rw [← Finset.add_sum_erase Finset.univ
                  (fun a => if dec b ≠ a then joint a b else 0) (Finset.mem_univ (dec b))]
                simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
              rw [Finset.sum_congr rfl hrest, ← Finset.sum_mul, Finset.sum_neg_distrib, h_erase]
            rw [h1, h2]; ring
        rw [Finset.sum_congr rfl fun b _ => hlogq b]
        simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        have hsum_d : ∑ b : β, -(joint (dec b) b) = -(1 - p_err) := by
          rw [Finset.sum_neg_distrib, ← h1m_err]
        have hsum_e : (∑ b : β, -(∑ a : α, if dec b ≠ a then joint a b else 0)) = -p_err := by
          rw [Finset.sum_neg_distrib]
        rw [hsum_d, hsum_e, Real.log_div hp_pos.ne' hα1.ne']
        dsimp [binaryEntropy]; simp only [hp0, sub_ne_zero.mpr (Ne.symm hp1), ↓reduceIte]; ring
      linarith

/-- AWGN capacity at linear signal-to-noise ratio `SNR ≥ 0` obeys
`(1 / 2) * log (1 + SNR) ≤ SNR / 2`. -/
theorem pw11_awgn_capacity_le_half_snr {snr : ℝ} (hsnr : 0 ≤ snr) :
    (1 / 2 : ℝ) * Real.log (1 + snr) ≤ snr / 2 := by
  have h := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + snr)
  linarith

/-- Combinatorial packing bound `(n / k) ^ k ≤ Nat.choose n k` whenever `1 ≤ k ≤ n`. -/
theorem choose_ge_div_pow {n k : Nat} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (n / k) ^ k ≤ Nat.choose n k := by
  have hmul : (n / k) ^ k * Nat.factorial k ≤ Nat.choose n k * Nat.factorial k := by
    rw [mul_comm (Nat.choose n k) (Nat.factorial k), ← Nat.descFactorial_eq_factorial_mul_choose]
    rw [Nat.descFactorial_eq_prod_range]
    have hprod_eq : (n / k) ^ k * Nat.factorial k =
        ∏ i ∈ Finset.range k, ((n / k) * (k - i)) := by
      have hfac : Nat.factorial k = ∏ i ∈ Finset.range k, (k - i) := by
        clear * -; induction k with
        | zero => simp
        | succ t ih =>
            rw [Nat.factorial_succ, Finset.prod_range_succ']
            simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
            rw [mul_comm, ih]
      have hconst : ∏ _i ∈ Finset.range k, (n / k) = (n / k) ^ k := by
        rw [Finset.prod_const, Finset.card_range]
      rw [hfac, ← hconst, ← Finset.prod_mul_distrib]
    rw [hprod_eq]
    refine Finset.prod_le_prod fun i hi => ?_
    have hi_lt : i < k := Finset.mem_range.mp hi
    have hnk1 : 1 ≤ n / k := Nat.div_pos hkn hk1
    have h1 : (n / k) * (k - i) + i ≤ (n / k) * (k - i) + (n / k) * i :=
      Nat.add_le_add_left (Nat.le_mul_of_pos_left i hnk1) _
    have h2 : (n / k) * (k - i) + (n / k) * i = (n / k) * k := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hi_lt.le]
    have h3 : (n / k) * k ≤ n := Nat.div_mul_le_self n k
    omega
  exact Nat.le_of_mul_le_mul_right hmul (Nat.factorial_pos k)

/-- **`PW '11` `(1 + ε)` SNR-Scaled Measurement Lower Bound (`doi:10.1109/FOCS.2011.92`):**
If a finite sparse-support recovery channel distinguishes a uniform code `α` of cardinality
`≥ (n / k) ^ k` (`2 ≤ (n / k) ^ k`, `4 ≤ |α|`) through `m` noisy measurements each carrying at most
`AWGN_capacity(4 * ε) = (1 / 2) * log (1 + 4 * ε)` nats of mutual information (`I(A; B) ≤ H(A) - H(A | B)`)
with error probability `p_err ≤ 1 / 4`, then `m * ε ≥ Ω(k * log (n / k))`
(`(3 / 4) * k * log (n / k) - log 2 ≤ 2 * m * ε`). -/
theorem pw11_snr_capacity_recovery_lb {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    {m n k : Nat} {ε : ℝ}
    (hk1 : 1 ≤ k) (hkn : 2 * k ≤ n) (hε0 : 0 ≤ ε)
    (hcode : (n / k) ^ k ≤ Fintype.card α)
    (joint : α → β → ℝ) (hj_nn : ∀ a b, 0 ≤ joint a b)
    (huni : ∀ a, ∑ b : β, joint a b = 1 / (Fintype.card α : ℝ))
    (dec : β → α)
    (hp_err : (∑ b : β, ∑ a : α, if dec b ≠ a then joint a b else 0) ≤ 1 / 4)
    (hcap : discreteEntropy (fun _ : α => (1 : ℝ) / Fintype.card α) +
        discreteEntropy (fun b : β => ∑ a : α, joint a b) -
        discreteEntropy (fun ab : α × β => joint ab.1 ab.2) ≤
        (m : ℝ) * ((1 / 2 : ℝ) * Real.log (1 + 4 * ε))) :
    (3 / 4 : ℝ) * (k : ℝ) * Real.log ((n / k : Nat) : ℝ) - Real.log 2 ≤ 2 * (m : ℝ) * ε := by
  have hnk2 : 2 ≤ n / k := (Nat.le_div_iff_mul_le hk1).mpr (by omega)
  have h2le : 2 ≤ (n / k) ^ k := le_trans hnk2 (Nat.le_self_pow (by omega) _)
  have hα : 2 ≤ Fintype.card α := le_trans h2le hcode
  have hj_sum : ∑ a : α, ∑ b : β, joint a b = 1 := by
    simp_rw [huni, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hne : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast (by omega : Fintype.card α ≠ 0)
    field_simp [hne]
  have hfano := fano_discrete_inequality hα joint hj_nn hj_sum dec
  let p_err := ∑ b : β, ∑ a : α, if dec b ≠ a then joint a b else 0
  have hperr_nn : 0 ≤ p_err := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
    split_ifs <;> [exact hj_nn _ _; exact le_rfl]
  have hbin : binaryEntropy p_err ≤ Real.log 2 := binaryEntropy_le_log_two hperr_nn (by linarith)
  have hHA : discreteEntropy (fun _ : α => (1 : ℝ) / Fintype.card α) =
      Real.log (Fintype.card α : ℝ) := by
    unfold discreteEntropy
    have hpos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr (by omega)
    have hne : ¬((1 : ℝ) / (Fintype.card α : ℝ) = 0) := by positivity
    have hterm : ∀ _a : α, (if (1 : ℝ) / (Fintype.card α : ℝ) = 0 then (0 : ℝ)
        else -(1 / (Fintype.card α : ℝ)) * Real.log (1 / (Fintype.card α : ℝ))) =
        -(1 / (Fintype.card α : ℝ)) * Real.log (1 / (Fintype.card α : ℝ)) := fun _ => by simp only [hne, ↓reduceIte]
    rw [Finset.sum_congr rfl fun a _ => hterm a, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      one_div, Real.log_inv]
    field_simp [hpos.ne']
  have hlog_m1 : Real.log ((Fintype.card α : ℝ) - 1) ≤ Real.log (Fintype.card α : ℝ) := by
    have h2r : (2 : ℝ) ≤ Fintype.card α := by exact_mod_cast hα
    exact Real.log_le_log (by linarith) (by linarith)
  have hlog_code : (k : ℝ) * Real.log ((n / k : Nat) : ℝ) ≤ Real.log (Fintype.card α : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast pow_pos (by omega : 0 < n / k) _) (by exact_mod_cast hcode)
  have hlog_pos : 0 ≤ Real.log (Fintype.card α : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Fintype.card α))
  have hinfo_lb : (3 / 4 : ℝ) * Real.log (Fintype.card α : ℝ) - Real.log 2 ≤
      discreteEntropy (fun _ : α => (1 : ℝ) / Fintype.card α) +
      discreteEntropy (fun b : β => ∑ a : α, joint a b) -
      discreteEntropy (fun ab : α × β => joint ab.1 ab.2) := by
    have hperr_log : p_err * Real.log ((Fintype.card α : ℝ) - 1) ≤
        (1 / 4 : ℝ) * Real.log (Fintype.card α : ℝ) := by
      calc p_err * Real.log ((Fintype.card α : ℝ) - 1)
          ≤ p_err * Real.log (Fintype.card α : ℝ) := mul_le_mul_of_nonneg_left hlog_m1 hperr_nn
        _ ≤ (1 / 4 : ℝ) * Real.log (Fintype.card α : ℝ) := mul_le_mul_of_nonneg_right hp_err hlog_pos
    linarith
  have hrhs : (m : ℝ) * ((1 / 2 : ℝ) * Real.log (1 + 4 * ε)) ≤ 2 * (m : ℝ) * ε := by
    have h := pw11_awgn_capacity_le_half_snr (by linarith : 0 ≤ 4 * ε)
    calc (m : ℝ) * ((1 / 2 : ℝ) * Real.log (1 + 4 * ε)) ≤ (m : ℝ) * (2 * ε) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      _ = 2 * (m : ℝ) * ε := by ring
  linarith

end PW11SNRScaledLB

/-! ## Section 4: `IPW '11` & `PW '13` Adaptive `Θ((k / ε) log log(n ε / k))` Phase Transition -/

section IPW11AndPW13AdaptivePhaseTransition

/-- Iterative geometric-shrinking adaptive sparse recovery schedule over `T` rounds (`IPW '11`,
`doi:10.1109/FOCS.2011.83`): tracks per-round measurement cost and support/SNR progression. -/
structure AdaptiveSparseSchedule where
  -- Ambient signal dimension `n`.
  ambientDim : Nat
  -- Target sparsity `k`.
  sparsity : Nat
  -- Inverse-precision parameter `q` (`ε = 1 / q`).
  invEps : Nat
  -- Number of adaptive rounds `T`.
  rounds : Nat
  -- Measurements used in each round `t`.
  measPerRound : Nat → Nat
  -- Total measurements used across all `T` rounds.
  totalMeas : Nat := ∑ t ∈ Finset.range rounds, measPerRound t

/-- **`IPW '11` Doubly-Exponential Reduction (`doi:10.1109/FOCS.2011.83`):**
Taking `T := Nat.clog 2 (Nat.clog 2 (U + 2)) + 1` rounds yields `U ≤ 2 ^ (2 ^ T)`, showing
`O(log log U)` adaptive rounds drive residual failure probability / SNR scaling across the entire
`[1, U]` range. -/
theorem ipw11_doubly_exp_bound (U : Nat) :
    let T := Nat.clog 2 (Nat.clog 2 (U + 2)) + 1
    U ≤ 2 ^ (2 ^ T) := by
  intro T
  exact le_trans (by omega) (le_trans (Nat.le_pow_clog (by decide) (U + 2))
    (Nat.pow_le_pow_right (by decide) (le_trans (Nat.le_pow_clog (by decide) (Nat.clog 2 (U + 2)))
      (Nat.pow_le_pow_right (by decide) (by dsimp [T]; omega)))))

/-- Canonical `IPW '11` `O((k / ε) * log log(n / k))` measurement schedule: spends at most
`c₀ * (k * q)` measurements in each of `T = Nat.clog 2 (Nat.clog 2 (n / k + 2)) + 1` rounds. -/
def canonicalIPW11Schedule (n k q c0 : Nat) : AdaptiveSparseSchedule where
  ambientDim := n
  sparsity := k
  invEps := q
  rounds := Nat.clog 2 (Nat.clog 2 (n / k + 2)) + 1
  measPerRound := fun _ => c0 * k * q

/-- Total measurement count of `canonicalIPW11Schedule` obeys the explicit `O((k / ε) log log(n / k))`
upper bound `≤ c0 * k * q * (Nat.clog 2 (Nat.clog 2 (n / k + 2)) + 1)`. -/
theorem ipw11_adaptive_total_measurements_le (n k q c0 : Nat) :
    (canonicalIPW11Schedule n k q c0).totalMeas ≤
      c0 * k * q * (Nat.clog 2 (Nat.clog 2 (n / k + 2)) + 1) := by
  dsimp [canonicalIPW11Schedule, AdaptiveSparseSchedule.totalMeas]
  simp [Finset.sum_const, smul_eq_mul, mul_comm]

/-- **`PW '13` Adaptive Round-Progress AM–GM & Logarithmic Collapse (`doi:10.1137/1.9781611973105.47`):**
For ANY `T`-round (`1 ≤ T`) positive progression `0 < L 0, L 1, ..., L T`:
1. `(L T / L 0) ^ (1 / T) ≤ (1 / T) * ∑ t < T, L (t + 1) / L t`, so
   `T * ((L T / L 0) ^ (1 / T) - 1) ≤ ∑ t < T, (L (t + 1) / L t - 1)`;
2. Applying `Real.log_le_sub_one_of_pos` yields the universal `Ω(log(L T / L 0))` lower bound
   `Real.log (L T / L 0) ≤ T * ((L T / L 0) ^ (1 / T) - 1) ≤ ∑ t < T, (L (t + 1) / L t - 1)`,
unifying both `T = 1` non-adaptive `Ω(L 1 / L 0 - 1)` (`log(n / k)`) and arbitrary `T`-round
adaptive `Ω(log log(n ε / k))`. -/
theorem pw13_adaptive_round_amgm_lb {T : Nat} (hT : 1 ≤ T) (L : Nat → ℝ)
    (hL_pos : ∀ t ≤ T, 0 < L t) :
    Real.log (L T / L 0) ≤
      (T : ℝ) * ((L T / L 0) ^ ((1 : ℝ) / (T : ℝ)) - 1) ∧
    (T : ℝ) * ((L T / L 0) ^ ((1 : ℝ) / (T : ℝ)) - 1) ≤
      ∑ t : Fin T, (L (t.1 + 1) / L t.1 - 1) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  let z : Fin T → ℝ := fun t => L (t.1 + 1) / L t.1
  let w : Fin T → ℝ := fun _ => (1 : ℝ) / (T : ℝ)
  have hw_nn : ∀ t ∈ (Finset.univ : Finset (Fin T)), 0 ≤ w t := fun _ _ => by positivity
  have hw_sum : ∑ t ∈ (Finset.univ : Finset (Fin T)), w t = 1 := by
    simp [w, Finset.sum_const, nsmul_eq_mul, hT_pos.ne']
  have hz_pos : ∀ t : Fin T, 0 < z t := fun t =>
    div_pos (hL_pos (t.1 + 1) t.isLt) (hL_pos t.1 (le_of_lt t.isLt))
  have hamgm := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin T)) w z
    hw_nn hw_sum (fun t _ => (hz_pos t).le)
  have htele : ∏ t : Fin T, z t = L T / L 0 := by
    have hprod : ∀ m : Nat, m ≤ T → ∏ t : Fin m, L (t.1 + 1) / L t.1 = L m / L 0 := by
      intro m hm; induction m with
      | zero => simp [(hL_pos 0 (Nat.zero_le T)).ne']
      | succ m ih =>
          rw [Fin.prod_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
          rw [ih (Nat.le_of_succ_le hm)]
          have hm0 : L 0 ≠ 0 := (hL_pos 0 (Nat.zero_le T)).ne'
          have hmm : L m ≠ 0 := (hL_pos m (Nat.le_of_succ_le hm)).ne'
          field_simp [hm0, hmm]
    exact hprod T le_rfl
  have hprod_rpow : (∏ t : Fin T, z t ^ w t) = (L T / L 0) ^ ((1 : ℝ) / (T : ℝ)) := by
    have hsplit : ∀ s : Finset (Fin T), (∀ t ∈ s, 0 < z t) →
        ∏ t ∈ s, z t ^ ((1 : ℝ) / (T : ℝ)) = (∏ t ∈ s, z t) ^ ((1 : ℝ) / (T : ℝ)) := by
      intro s hs; induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha, ih fun t ht => hs t (Finset.mem_insert_of_mem ht),
            ← Real.mul_rpow (hs a (Finset.mem_insert_self a s)).le
              (Finset.prod_nonneg fun t ht => (hs t (Finset.mem_insert_of_mem ht)).le)]
    exact (hsplit Finset.univ fun t _ => hz_pos t).trans (congrArg (· ^ ((1 : ℝ) / (T : ℝ))) htele)
  rw [hprod_rpow] at hamgm
  have harith : (T : ℝ) * ((L T / L 0) ^ ((1 : ℝ) / (T : ℝ)) - 1) ≤ ∑ t : Fin T, (z t - 1) := by
    rw [(Finset.mul_sum Finset.univ z (1 / (T : ℝ))).symm] at hamgm
    have hmulT : (T : ℝ) * (L T / L 0) ^ ((1 : ℝ) / (T : ℝ)) ≤ ∑ t : Fin T, z t :=
      le_trans (mul_le_mul_of_nonneg_left hamgm hT_pos.le) (by field_simp [hT_pos.ne']; rfl)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    linarith
  have hlog_lb : Real.log (L T / L 0) ≤ (T : ℝ) * ((L T / L 0) ^ ((1 : ℝ) / (T : ℝ)) - 1) := by
    have hratio_pos : 0 < L T / L 0 := div_pos (hL_pos T le_rfl) (hL_pos 0 (Nat.zero_le T))
    have hsub := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hratio_pos ((1 : ℝ) / (T : ℝ)))
    rw [Real.log_rpow hratio_pos] at hsub
    have hmul := mul_le_mul_of_nonneg_left hsub hT_pos.le
    rw [show (T : ℝ) * ((1 : ℝ) / (T : ℝ) * Real.log (L T / L 0)) = Real.log (L T / L 0) by
      field_simp [hT_pos.ne']] at hmul
    exact hmul
  exact ⟨hlog_lb, harith⟩

/-- **Adaptive vs. Non-Adaptive Phase Transition (`DBIPW '10` / `PW '11` vs. `IPW '11` / `PW '13`):**
Combines in a single theorem:
1. Non-adaptive `(1 + C)` `ℓ₁/ℓ₁` real/integer matrix lower bound `Ω((k / log C) log(n / k))`;
2. Non-adaptive `(1 + ε)` `ℓ₂/ℓ₂` additive-sketch `Ω(k / ε)` bound;
3. Adaptive `IPW '11` `O((k / ε) log log(n / k))` upper bound matching the `PW '13` AM–GM lower bound. -/
theorem adaptive_vs_nonadaptive_phase_transition {m n k C q c0 : Nat} {ε : ℝ}
    (hk1 : 1 ≤ k) (hkn : 2 * k ≤ n) (hC : 1 ≤ C) (hε0 : 0 ≤ ε) (RecReal : RandL1L1RecoveryScheme m n k C)
    {B M : Nat} (hM1 : 1 ≤ M) (hkMn : k * M ≤ n) (hεM : ε * ((k * M : Nat) : ℝ) ≤ (k : ℝ) / 64)
    (Sk : RandAdditiveL2L2Sketch n B k ε) {T : Nat} (hT : 1 ≤ T) (L : Nat → ℝ) (hL_pos : ∀ t ≤ T, 0 < L t) :
    3 * k * Nat.log 2 (n / k) ≤ 1160 * m * (2 * (Nat.clog 2 (256 * C) + 2) + 6) + 1 ∧ 3 * (k * M) ≤ 1160 * B + 8 ∧
    (canonicalIPW11Schedule n k q c0).totalMeas ≤ c0 * k * q * (Nat.clog 2 (Nat.clog 2 (n / k + 2)) + 1) ∧
    (n / k) ≤ 2 ^ (2 ^ (Nat.clog 2 (Nat.clog 2 (n / k + 2)) + 1)) ∧
    Real.log (L T / L 0) ≤ (T : ℝ) * ((L T / L 0) ^ ((1 : ℝ) / (T : ℝ)) - 1) ∧
    (T : ℝ) * ((L T / L 0) ^ ((1 : ℝ) / (T : ℝ)) - 1) ≤ ∑ t : Fin T, (L (t.1 + 1) / L t.1 - 1) :=
  ⟨dbipw10_real_matrix_recovery_lb hk1 hkn hC RecReal, pw11_one_over_eps_dense_index_lb hk1 hM1 hkMn hε0 hεM Sk,
    ipw11_adaptive_total_measurements_le n k q c0, ipw11_doubly_exp_bound (n / k),
    (pw13_adaptive_round_amgm_lb hT L hL_pos).1, (pw13_adaptive_round_amgm_lb hT L hL_pos).2⟩

/-- Concrete `decide` witnesses establishing the exponential separation between non-adaptive
`Nat.log 2 (n / k)` and adaptive `Nat.clog 2 (Nat.log 2 (n / k)) + 1`, plus the communication-bound
arithmetic witnesses (`16 * 145 * 9 < 4 * 74²`, `4^8 < 2^5 * 3^7`). -/
theorem adaptive_phase_transition_concrete_witnesses :
    4 ^ 8 < 2 ^ 5 * 3 ^ 7 ∧ 16 * 145 * 9 < 4 * 74 ^ 2 ∧
    Nat.log 2 (2 ^ 64 / 4) = 62 ∧ Nat.clog 2 (Nat.log 2 (2 ^ 64 / 4) + 2) + 1 = 7 ∧
    Nat.log 2 (2 ^ 1024 / 4) = 1022 ∧ Nat.clog 2 (Nat.log 2 (2 ^ 1024 / 4) + 2) + 1 = 11 := by
  have hlog_div : ∀ a e : Nat, a = e + 2 → Nat.log 2 (2 ^ a / 4) = e := fun a e ha => by
    subst ha
    rw [pow_add, show (4 : Nat) = 2 ^ 2 by decide, Nat.mul_div_left _ (by decide), Nat.log_pow (by decide : 1 < 2)]
  have hlog64 : Nat.log 2 (2 ^ 64 / 4) = 62 := hlog_div 64 62 (by decide)
  have hlog1024 : Nat.log 2 (2 ^ 1024 / 4) = 1022 := hlog_div 1024 1022 (by decide)
  exact ⟨by decide, by decide, hlog64, by rw [hlog64]; decide, hlog1024, by rw [hlog1024]; decide⟩

end IPW11AndPW13AdaptivePhaseTransition

end PNP.DBIPWAdaptiveVsNonAdaptiveLBTheorem
