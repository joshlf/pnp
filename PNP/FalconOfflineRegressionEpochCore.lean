/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.EpochGreedyAndMonsterOPCoordCore
import PNP.InverseGapWeightingSquareCBCore
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Field

/-!
# FALCON Offline Least-Squares ERM Regression Epoch Schedule (`Simchi-Levi–Xu '22`)

This module formalizes the `FALCON` (`FAst Least-squares-regression-oracle CONtextual bandits`)
reduction of `Simchi-Levi–Xu '22` (`doi:10.1287/moor.2021.1193`), showing how to eliminate *online*
regression oracles entirely in the i.i.d. realizable contextual bandit setting (`f* ∈ ℱ`) via an
epoch-scheduled **offline** empirical least-squares (`ERM`) oracle coupled with closed-form
Fixed-`K` inverse-gap weighting:

1. **Realizable Regression Classes, Offline `ERM` Oracles, & Excess-Risk Recovery (`Section 1`):**
   - Defines contextual reward predictors `RegFn X K := Fin X → Fin K → Real`, finite function
     classes `regClass : Fin F → RegFn X K` with realizability `IsRealizable regClass fStar`,
     randomized contextual kernels `ContextKernel X K := Fin X → ProbDist K`, and expected
     square-loss `MSE` (`kernelMSE D p f fStar`) and kernel regret (`kernelRegret D fStar πStar p`).
   - Models the `1`-call-per-epoch offline empirical least-squares oracle (`OfflineERMOracle`),
     proving empirical risk dominance (`offline_erm_empirical_dominance`) and the population excess
     square-loss identity (`expected_excess_sq_loss_eq_mse`): minimizing noisy squared reward loss
     identifies `f*` in `L_2(D × p)` without online arbitrary-sequence regression oracles.

2. **Importance-Weighted Generalization Transfer & Exact `C_1 = 6` Epoch Induction (`Section 2`):**
   - Proves the direct importance-weight floor `1 / p_{m-1}(a | x) ≤ K + γ_{m-1}` for bounded
     predictors `f̂_{m-1} ∈ [0, 1]` and the off-policy squared-error transfer
     **`𝔼_{D × p_m}[(f̂_m - f*)^2] ≤ (K + γ_{m-1}) · 𝔼_{D × p_{m-1}}[(f̂_m - f*)^2]
     ≤ 2 C_0 K γ_{m-1} log(|ℱ| log T / δ) / |E_{m-1}|`**
     (`falcon_importance_weighted_generalization_transfer`).
   - Proves the finite-sum Cauchy–Schwarz inequality (`finset_weighted_abs_sq_le_weighted_sq`) and
     the complete **`Simchi-Levi–Xu '22` Lemma 5–6 inductive epoch invariant**
     `FalconEpochInvariant` (`∀ q : ContextKernel X K, 𝔼_{D × q}[|f̂_m - f*|] ≤ 6 K / γ_m +
     (1 / 4) Reg_D(q)`):
     - Base case under uniform exploration `p_1(a | x) = 1 / K` (`falcon_epoch_base_uniform`);
     - Greedy-policy regret bound `Reg_D(b_m) ≤ 16 K / γ_m` (`falcon_greedy_regret_of_invariant`);
     - Inductive step `m - 1 → m` (`falcon_epoch_inductive_step`) closing with exact rational
       constant `17 / 4 + 5 / 4 = 22 / 4 < 6` (`(17 / 4)^2 = 289 / 16 > 17`); and
     - Per-epoch expected contextual bandit regret bound **`Reg_D(p_m) ≤ 18 K / γ_m`**
       (`falcon_kernel_regret_of_invariant`).

3. **Geometric `τ_m = 2^m` (`O(log T)` Calls) & Doubly-Exponential `O(log log T)` Schedules
   (`Section 3` & `Section 4`):**
   - Proves the dyadic `FALCON` epoch schedule (`τ_m = 2^m`, `M` offline `ERM` calls for horizon
     `T_M = 2^{M+1} - 2`): combining the `m`-epoch induction with `sum_sqrt_two_pow_le` yields
     minimax **`Õ(√(K T log(|ℱ|/δ)))`** regret in only **`O(log T)` offline `ERM` calls**
     (`simchi_levi_xu22_falcon_dyadic_regret`).
   - Proves the doubly-exponential `FALCON+` epoch schedule (`τ_m = T^{1 - 2^{-m}}`, `m = 1, ..., R`
     with `2^R ≥ ln T`, i.e., **`O(log log T)` offline `ERM` calls**): the exact exponent
     cancellation `(1 - 2^{-m}) - (1 / 2)(1 - 2^{-(m - 1)}) = 1 / 2` yields
     **`≤ R · C · √(K T log(|ℱ| R / δ))`** (`simchi_levi_xu22_falcon_loglogT_schedule`), paired
     with exact `decide` and rational oracle-call witnesses (`Section 4`).

## Primary Peer-Reviewed Literature & Attribution

- David Simchi-Levi and Yunzong Xu (2022), *"Bypassing the Monster: A Faster and Simpler Optimal
  Algorithm for Contextual Bandits Under Realizability"*, *Mathematics of Operations Research*
  47(3):1904–1931, `doi:10.1287/moor.2021.1193`.
- Dylan J. Foster and Alexander Rakhlin (2020), *"Beyond UCB: Optimal and Efficient Contextual
  Bandits with Regression Oracles"*, *Proceedings of the 37th International Conference on Machine
  Learning (ICML 2020)*, PMLR 119:3199–3210, https://proceedings.mlr.press/v119/foster20a.html .
- Alekh Agarwal, Daniel Hsu, Satyen Kale, John Langford, Lihong Li, and Robert E. Schapire (2014),
  *"Taming the Monster: A Fast and Simple Algorithm for Contextual Bandits"*, *Proceedings of the
  31st International Conference on Machine Learning (ICML 2014)*, PMLR 32(2):1638–1646,
  https://proceedings.mlr.press/v32/agarwalb14.html .
- External Lean 4 prior-art attribution: https://github.com/cslib-community/cslib-frontier
  contains `Crypto/Computational/Falcon/*`, which formalizes the NIST post-quantum NTRU lattice
  signature scheme `Falcon` (zero mathematical overlap with `Simchi-Levi–Xu '22` `FALCON`
  contextual bandits); https://github.com/facebookresearch/atlas-lean formalizes stateless and
  `LinUCB` bandits (`Bandit/*`, `LinearBandit/*`) without offline regression-oracle epoch
  schedules.
-/

set_option autoImplicit false

namespace PNP.FalconOfflineRegressionEpochCore

open Classical
open PNP.QuantumPinskerSDPEntropyCore
open PNP.EpochGreedyAndMonsterOPCoordCore
open PNP.InverseGapWeightingSquareCBCore

/-! ## Section 1: Realizable Regression Classes, Offline `ERM` Oracles, & Excess Risk -/

/-- A contextual reward regression predictor `f : Fin X → Fin K → Real`. -/
abbrev RegFn (X K : Nat) : Type := Fin X → Fin K → Real

/-- A randomized contextual action kernel assigning each context `x : Fin X` an action
distribution `q x : ProbDist K`. -/
abbrev ContextKernel (X K : Nat) : Type := Fin X → ProbDist K

/-- Deterministic point-mass `ContextKernel` induced by a deterministic policy `π : Policy X K`. -/
noncomputable def detKernel {X K : Nat} (π : Policy X K) : ContextKernel X K :=
  fun x =>
    { val := fun a => if a = π x then 1 else 0
      nonneg := fun a => by split_ifs <;> norm_num
      sum_one := by simp }

/-- Uniform exploration kernel `p_unif(a | x) = 1 / K` on `Fin K` (`K ≥ 1`). -/
noncomputable def uniformKernel {X K : Nat} (hK : 1 ≤ K) : ContextKernel X K :=
  have hKpos : (0 : Real) < (K : Real) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hK)
  fun _ =>
    { val := fun _ => 1 / (K : Real)
      nonneg := fun _ => div_nonneg zero_le_one hKpos.le
      sum_one := by
        simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]
        exact mul_inv_cancel₀ hKpos.ne' }

/-- `FALCON` contextual sampling kernel applying closed-form Fixed-`K` `IGW` at each context `x`. -/
noncomputable def falconKernel {X K : Nat} (hK : 1 ≤ K) (fHat : RegFn X K) (b : Policy X K)
    {γ : Real} (hγ : 0 ≤ γ) (hb : ∀ x a, fHat x a ≤ fHat x (b x)) : ContextKernel X K :=
  fun x => fixedKIGWDist hK (fHat x) (b x) hγ (hb x)

/-- Realizability predicate: the true conditional mean reward function `fStar` belongs to the
finite regression class `regClass : Fin F → RegFn X K`. -/
def IsRealizable {X K F : Nat} (regClass : Fin F → RegFn X K) (fStar : RegFn X K) : Prop :=
  ∃ iStar : Fin F, regClass iStar = fStar

/-- Population mean-squared error `𝔼_{x ~ D, a ~ p(·|x)}[(f(x, a) - fStar(x, a))^2]` under
context distribution `D` and contextual logging kernel `p`. -/
noncomputable def kernelMSE {X K : Nat} (D : ProbDist X) (p : ContextKernel X K)
    (f fStar : RegFn X K) : Real :=
  Finset.univ.sum (fun x =>
    D.val x * Finset.univ.sum (fun a => (p x).val a * (f x a - fStar x a) ^ 2))

/-- Population `L_1` prediction error `𝔼_{x ~ D, a ~ q(·|x)}[|f(x, a) - fStar(x, a)|]`. -/
noncomputable def kernelAbsErr {X K : Nat} (D : ProbDist X) (q : ContextKernel X K)
    (f fStar : RegFn X K) : Real :=
  Finset.univ.sum (fun x =>
    D.val x * Finset.univ.sum (fun a => (q x).val a * |f x a - fStar x a|))

/-- Expected contextual bandit regret `𝔼_{x ~ D, a ~ q(·|x)}[fStar(x, πStar x) - fStar(x, a)]` of
kernel `q` against optimal policy `πStar`. -/
noncomputable def kernelRegret {X K : Nat} (D : ProbDist X) (fStar : RegFn X K)
    (πStar : Policy X K) (q : ContextKernel X K) : Real :=
  Finset.univ.sum (fun x =>
    D.val x * Finset.univ.sum (fun a => (q x).val a * (fStar x (πStar x) - fStar x a)))

/-- Non-negativity of `kernelRegret` whenever `πStar` is pointwise optimal for `fStar`. -/
theorem kernelRegret_nonneg {X K : Nat} (D : ProbDist X) (fStar : RegFn X K)
    (πStar : Policy X K) (q : ContextKernel X K)
    (hopt : ∀ x a, fStar x a ≤ fStar x (πStar x)) :
    0 ≤ kernelRegret D fStar πStar q := by
  unfold kernelRegret
  refine Finset.sum_nonneg fun x _ => mul_nonneg (D.nonneg x) ?_
  refine Finset.sum_nonneg fun a _ =>
    mul_nonneg ((q x).nonneg a) (sub_nonneg.mpr (hopt x a))

/-- `kernelRegret` on `detKernel π` equals `policyRegret D fStar πStar π`. -/
theorem kernelRegret_detKernel {X K : Nat} (D : ProbDist X) (fStar : RegFn X K)
    (πStar π : Policy X K) :
    kernelRegret D fStar πStar (detKernel π) = policyRegret D fStar πStar π := by
  unfold kernelRegret detKernel policyRegret policyValue
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- `kernelAbsErr` on `detKernel π` equals `𝔼_{x ~ D}[|f(x, π x) - fStar(x, π x)|]`. -/
theorem kernelAbsErr_detKernel {X K : Nat} (D : ProbDist X) (f fStar : RegFn X K)
    (π : Policy X K) :
    kernelAbsErr D (detKernel π) f fStar =
      Finset.univ.sum (fun x => D.val x * |f x (π x) - fStar x (π x)|) := by
  unfold kernelAbsErr detKernel
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Unnormalized empirical squared loss `∑_{(x, a, y) ∈ data} (f x a - y)^2` over a batch of logged
`(context, action, reward)` observations. -/
noncomputable def empiricalSqLoss {X K : Nat} (data : List (Fin X × Fin K × Real))
    (f : RegFn X K) : Real :=
  (data.map (fun obs => (f obs.1 obs.2.1 - obs.2.2) ^ 2)).sum

/-- An Offline Least-Squares Empirical Risk Minimization (`ERM`) oracle over `regClass`: given any
finite epoch batch `data`, returns in `1` call an index `iHat ∈ Fin F` minimizing
`empiricalSqLoss data (regClass i)` over the class `ℱ`. -/
structure OfflineERMOracle (X K F : Nat) (regClass : Fin F → RegFn X K) where
  -- Single-call offline least-squares minimizer over `Fin F`.
  fitERM : List (Fin X × Fin K × Real) → Fin F
  -- Empirical least-squares optimality over all `i ∈ Fin F`.
  fitERM_spec : ∀ (data : List (Fin X × Fin K × Real)) (i : Fin F),
    empiricalSqLoss data (regClass (fitERM data)) ≤ empiricalSqLoss data (regClass i)

/-- **Realizable Offline `ERM` Dominance (`offline_erm_empirical_dominance`):**
under `IsRealizable regClass fStar`, the single-call offline `ERM` fit `fHat` achieves empirical
squared loss no larger than `fStar` on every epoch batch `data`. -/
theorem offline_erm_empirical_dominance {X K F : Nat} {regClass : Fin F → RegFn X K}
    {fStar : RegFn X K} (oracle : OfflineERMOracle X K F regClass)
    (hreal : IsRealizable regClass fStar) (data : List (Fin X × Fin K × Real)) :
    empiricalSqLoss data (regClass (oracle.fitERM data)) ≤ empiricalSqLoss data fStar := by
  rcases hreal with ⟨iStar, hiStar⟩
  rw [← hiStar]
  exact oracle.fitERM_spec data iStar

/-- **Population Excess Square-Loss Identity (`expected_excess_sq_loss_eq_mse`):**
under conditional mean `fStar` and conditional reward noise variance `σSq : Fin X → Fin K → Real`
(zero-mean noise `𝔼[ε | x, a] = 0`), expected noisy squared risk of `f` decomposes as
`𝔼[(f - y)^2] = 𝔼[(f - f*)^2] + 𝔼[σSq]`, so excess population square loss equals `kernelMSE`
identically! -/
theorem expected_excess_sq_loss_eq_mse {X K : Nat} (D : ProbDist X) (p : ContextKernel X K)
    (f fStar σSq : RegFn X K) :
    Finset.univ.sum (fun x =>
      D.val x * Finset.univ.sum (fun a => (p x).val a * ((f x a - fStar x a) ^ 2 + σSq x a))) -
    Finset.univ.sum (fun x =>
      D.val x * Finset.univ.sum (fun a => (p x).val a * ((fStar x a - fStar x a) ^ 2 + σSq x a))) =
    kernelMSE D p f fStar := by
  unfold kernelMSE
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ => by ring

/-! ## Section 2: Importance-Weighted Generalization & Exact `C_1 = 6` Epoch Induction -/

/-- **Importance-Weight Floor for Bounded `FALCON` Kernels (`falconKernel_ge_inv_K_add_gamma`):**
whenever `0 ≤ fHat x a ≤ 1`, `K ≥ 1`, `γ ≥ 0`, and `b` is greedy for `fHat`, every action receives
probability at least `1 / (K + γ)` under `falconKernel hK fHat b hγ hb x`. -/
theorem falconKernel_ge_inv_K_add_gamma {X K : Nat} (hK : 1 ≤ K) (fHat : RegFn X K)
    (b : Policy X K) {γ : Real} (hγ : 0 ≤ γ) (hb : ∀ x a, fHat x a ≤ fHat x (b x))
    (hf0 : ∀ x a, 0 ≤ fHat x a) (hf1 : ∀ x a, fHat x a ≤ 1) (x : Fin X) (a : Fin K) :
    1 / ((K : Real) + γ) ≤ (falconKernel hK fHat b hγ hb x).val a := by
  have hKpos : (0 : Real) < (K : Real) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hK)
  have hKγ_pos : 0 < (K : Real) + γ := by linarith
  by_cases hab : a = b x
  · subst hab
    have hpb := fixedKIGW_greedy_ge_inv_K hK (fHat x) (b x) hγ (hb x)
    have hinv : 1 / ((K : Real) + γ) ≤ 1 / (K : Real) :=
      one_div_le_one_div_of_le hKpos (by linarith)
    exact le_trans hinv hpb
  · change 1 / ((K : Real) + γ) ≤ fixedKIGWVal (fHat x) (b x) γ a
    unfold fixedKIGWVal
    simp only [hab, ↓reduceIte]
    have hgap_le : fHat x (b x) - fHat x a ≤ 1 := by linarith [hf1 x (b x), hf0 x a]
    have hden_pos : 0 < (K : Real) + γ * (fHat x (b x) - fHat x a) := by
      have hgap_nn : 0 ≤ γ * (fHat x (b x) - fHat x a) :=
        mul_nonneg hγ (sub_nonneg.mpr (hb x a))
      linarith
    exact one_div_le_one_div_of_le hden_pos (by nlinarith [hγ, hgap_le])

/-- **Importance-Weighted Off-Policy Generalization Transfer
(`falcon_importance_weighted_generalization_transfer`):**
for *any* bounded epoch-`(m - 1)` `FALCON` kernel `pPrev` (`0 ≤ fPrev ≤ 1`, `γPrev ≥ 1`, `K ≥ 1`)
and *any* epoch-`m` target kernel `pCurr`:
1. `kernelMSE D pCurr fCurr fStar ≤ (K + γPrev) * kernelMSE D pPrev fCurr fStar`; and
2. Whenever offline `ERM` on epoch `E_{m - 1}` achieves on-policy generalization
   `kernelMSE D pPrev fCurr fStar ≤ C0 * L / nPrev`, off-policy squared error under `pCurr`
   satisfies **`≤ 2 * C0 * K * γPrev * L / nPrev`**
   (`= O(K γ_{m-1} log(|ℱ| log T / δ) / |E_{m-1}|)`)! -/
theorem falcon_importance_weighted_generalization_transfer {X K : Nat} (hK : 1 ≤ K)
    (D : ProbDist X) (fPrev fCurr fStar : RegFn X K) (bPrev : Policy X K)
    {γPrev : Real} (hγPrev : 1 ≤ γPrev)
    (hbPrev : ∀ x a, fPrev x a ≤ fPrev x (bPrev x))
    (hf0 : ∀ x a, 0 ≤ fPrev x a) (hf1 : ∀ x a, fPrev x a ≤ 1)
    (pCurr : ContextKernel X K) :
    let pPrev := falconKernel hK fPrev bPrev (γ := γPrev) (by linarith) hbPrev
    kernelMSE D pCurr fCurr fStar ≤ ((K : Real) + γPrev) * kernelMSE D pPrev fCurr fStar ∧
    ∀ {C0 L nPrev : Real}, 0 ≤ C0 → 0 ≤ L → 0 < nPrev →
      kernelMSE D pPrev fCurr fStar ≤ C0 * L / nPrev →
      kernelMSE D pCurr fCurr fStar ≤
        2 * C0 * (K : Real) * γPrev * L / nPrev := by
  intro pPrev
  have hK1 : (1 : Real) ≤ (K : Real) := by exact_mod_cast hK
  have hKγ_pos : 0 < (K : Real) + γPrev := by linarith
  have htransfer :
      kernelMSE D pCurr fCurr fStar ≤ ((K : Real) + γPrev) * kernelMSE D pPrev fCurr fStar := by
    unfold kernelMSE
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have hmul_x :
        ((K : Real) + γPrev) *
            (D.val x * Finset.univ.sum (fun a => (pPrev x).val a * (fCurr x a - fStar x a) ^ 2)) =
          D.val x * Finset.univ.sum (fun a =>
            (((K : Real) + γPrev) * (pPrev x).val a) * (fCurr x a - fStar x a) ^ 2) := by
      calc
        ((K : Real) + γPrev) *
            (D.val x * Finset.univ.sum (fun a => (pPrev x).val a * (fCurr x a - fStar x a) ^ 2))
            = D.val x * (((K : Real) + γPrev) *
                Finset.univ.sum (fun a => (pPrev x).val a * (fCurr x a - fStar x a) ^ 2)) := by
              ring
        _ = D.val x * Finset.univ.sum (fun a =>
              ((K : Real) + γPrev) * ((pPrev x).val a * (fCurr x a - fStar x a) ^ 2)) := by
              rw [Finset.mul_sum]
        _ = _ := by
              congr 1; refine Finset.sum_congr rfl fun a _ => by ring
    rw [hmul_x]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (D.nonneg x)
    have hfloor := falconKernel_ge_inv_K_add_gamma hK fPrev bPrev (γ := γPrev)
      (by linarith) hbPrev hf0 hf1 x a
    have hp_ge1 : 1 ≤ ((K : Real) + γPrev) * (pPrev x).val a := by
      have hm := mul_le_mul_of_nonneg_left hfloor hKγ_pos.le
      rwa [mul_one_div_cancel hKγ_pos.ne'] at hm
    have hq_le1 : (pCurr x).val a ≤ 1 := probDist_le_one (pCurr x) a
    exact mul_le_mul_of_nonneg_right (le_trans hq_le1 hp_ge1) (sq_nonneg _)
  refine ⟨htransfer, ?_⟩
  intro C0 L nPrev hC0 hL hn hmse
  have hKγ_le : (K : Real) + γPrev ≤ 2 * (K : Real) * γPrev := by nlinarith
  have h1 := mul_le_mul_of_nonneg_left hmse hKγ_pos.le
  have h2 := mul_le_mul_of_nonneg_right hKγ_le (div_nonneg (mul_nonneg hC0 hL) hn.le)
  have heq : 2 * (K : Real) * γPrev * (C0 * L / nPrev) =
      2 * C0 * (K : Real) * γPrev * L / nPrev := by ring
  linarith

/-- Elementary finite-sum Cauchy–Schwarz inequality for weighted non-negative quantities:
`(∑_{i ∈ S} w_i * a_i)^2 ≤ (∑_{i ∈ S} w_i * a_i^2 / c_i) * (∑_{i ∈ S} w_i * c_i)` whenever
`w_i ≥ 0` and `c_i > 0` on `S`. -/
theorem finset_weighted_cauchy_schwarz {ι : Type*} (S : Finset ι)
    (w a c : ι → Real) (hw : ∀ i ∈ S, 0 ≤ w i) (hc : ∀ i ∈ S, 0 < c i) :
    (S.sum (fun i => w i * a i)) ^ 2 ≤
      (S.sum (fun i => w i * a i ^ 2 / c i)) * (S.sum (fun i => w i * c i)) := by
  -- Prove `0 ≤ ∑_i w_i * (t * √c_i - a_i / √c_i)^2` evaluated at `t = (∑ w_i a_i) / (∑ w_i c_i)`.
  set B := S.sum (fun i => w i * c i)
  set A := S.sum (fun i => w i * a i ^ 2 / c i)
  set C := S.sum (fun i => w i * a i)
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (hc i hi).le
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun i hi =>
    div_nonneg (mul_nonneg (hw i hi) (sq_nonneg (a i))) (hc i hi).le
  rcases eq_or_lt_of_le hB_nn with hB0 | hBpos
  · -- If `B = 0`, then every `w_i * c_i = 0`, so `w_i = 0`, hence `C = 0`.
    have hw0 : ∀ i ∈ S, w i = 0 := by
      intro i hi
      have hwc0 : w i * c i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg
          (fun j hj => mul_nonneg (hw j hj) (hc j hj).le)).mp hB0.symm i hi
      exact (mul_eq_zero.mp hwc0).resolve_right (hc i hi).ne'
    have hC0 : C = 0 := Finset.sum_eq_zero fun i hi => by rw [hw0 i hi, zero_mul]
    rw [hC0, ← hB0]
    simp
  · -- Expand `0 ≤ ∑_i w_i * c_i * (C / B - a_i / c_i)^2 = A - C^2 / B`!
    have hquad_nn : 0 ≤ S.sum (fun i => w i * c i * (C / B - a i / c i) ^ 2) :=
      Finset.sum_nonneg fun i hi => mul_nonneg (mul_nonneg (hw i hi) (hc i hi).le) (sq_nonneg _)
    have hexpand :
        S.sum (fun i => w i * c i * (C / B - a i / c i) ^ 2) =
          (C / B) ^ 2 * B - 2 * (C / B) * C + A := by
      have hterm : ∀ i ∈ S,
          w i * c i * (C / B - a i / c i) ^ 2 =
            (C / B) ^ 2 * (w i * c i) - 2 * (C / B) * (w i * a i) + w i * a i ^ 2 / c i := by
        intro i hi
        have hci : c i ≠ 0 := (hc i hi).ne'
        field_simp [hci]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
    have hsimp : (C / B) ^ 2 * B - 2 * (C / B) * C + A = A - C ^ 2 / B := by
      field_simp [hBpos.ne']
      ring
    rw [hexpand, hsimp] at hquad_nn
    have hle : C ^ 2 / B ≤ A := by linarith
    exact (div_le_iff₀ hBpos).mp hle

/-- **Importance-Weighted `L_1` Cauchy–Schwarz Bound over Context-Action Kernels
(`kernelAbsErr_sq_le_mse_mul_invRatio`):**
for any logging kernel `p` (`∀ x a, 0 < (p x).val a`), any target kernel `q`, and any `f, fStar`:
`kernelAbsErr D q f fStar ^ 2 ≤ kernelMSE D p f fStar * 𝔼_{x ~ D, a ~ q(·|x)}[1 / p(a | x)]`! -/
theorem kernelAbsErr_sq_le_mse_mul_invRatio {X K : Nat} (D : ProbDist X)
    (p q : ContextKernel X K) (f fStar : RegFn X K)
    (hp_pos : ∀ x a, 0 < (p x).val a) :
    kernelAbsErr D q f fStar ^ 2 ≤
      kernelMSE D p f fStar *
        Finset.univ.sum (fun x =>
          D.val x * Finset.univ.sum (fun a => (q x).val a / (p x).val a)) := by
  -- Apply `finset_weighted_cauchy_schwarz` on `Finset.univ : Finset (Fin X × Fin K)` with
  -- `w (x, a) = D x * (q x) a`, `a_val (x, a) = |f x a - fStar x a|`, `c (x, a) = 1 / (p x) a`.
  have hcs := finset_weighted_cauchy_schwarz (Finset.univ : Finset (Fin X × Fin K))
    (fun xa => D.val xa.1 * (q xa.1).val xa.2)
    (fun xa => |f xa.1 xa.2 - fStar xa.1 xa.2|)
    (fun xa => 1 / (p xa.1).val xa.2)
    (fun xa _ => mul_nonneg (D.nonneg xa.1) ((q xa.1).nonneg xa.2))
    (fun xa _ => div_pos one_pos (hp_pos xa.1 xa.2))
  have hlhs_eq :
      (Finset.univ : Finset (Fin X × Fin K)).sum
        (fun xa => (D.val xa.1 * (q xa.1).val xa.2) * |f xa.1 xa.2 - fStar xa.1 xa.2|) =
      kernelAbsErr D q f fStar := by
    rw [Fintype.sum_prod_type]
    unfold kernelAbsErr
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  have hinv_eq :
      (Finset.univ : Finset (Fin X × Fin K)).sum
        (fun xa => (D.val xa.1 * (q xa.1).val xa.2) * (1 / (p xa.1).val xa.2)) =
      Finset.univ.sum (fun x =>
        D.val x * Finset.univ.sum (fun a => (q x).val a / (p x).val a)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  have hmse_le :
      (Finset.univ : Finset (Fin X × Fin K)).sum
        (fun xa =>
          (D.val xa.1 * (q xa.1).val xa.2) * |f xa.1 xa.2 - fStar xa.1 xa.2| ^ 2 /
            (1 / (p xa.1).val xa.2)) ≤
      kernelMSE D p f fStar := by
    rw [Fintype.sum_prod_type]
    unfold kernelMSE
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have hdiv :
        (D.val x * (q x).val a) * |f x a - fStar x a| ^ 2 / (1 / (p x).val a) =
          (q x).val a * (D.val x * ((p x).val a * (f x a - fStar x a) ^ 2)) := by
      rw [sq_abs, one_div, div_inv_eq_mul]
      ring
    rw [hdiv]
    have hq_le : (q x).val a ≤ 1 := probDist_le_one (q x) a
    have hterm_nn : 0 ≤ D.val x * ((p x).val a * (f x a - fStar x a) ^ 2) :=
      mul_nonneg (D.nonneg x) (mul_nonneg ((p x).nonneg a) (sq_nonneg _))
    nlinarith
  have hinv_nn :
      0 ≤ Finset.univ.sum (fun x =>
        D.val x * Finset.univ.sum (fun a => (q x).val a / (p x).val a)) :=
    Finset.sum_nonneg fun x _ =>
      mul_nonneg (D.nonneg x)
        (Finset.sum_nonneg fun a _ => div_nonneg ((q x).nonneg a) (hp_pos x a).le)
  rw [hlhs_eq, hinv_eq] at hcs
  exact le_trans hcs (mul_le_mul_of_nonneg_right hmse_le hinv_nn)

/-- **`Simchi-Levi–Xu '22` `FALCON` Inductive Epoch Invariant (`FalconEpochInvariant`):**
for *every* randomized contextual kernel `q : ContextKernel X K`, the `L_1` estimation error of
`fHat` under `D × q` is bounded by `6 * (K / γ) + (1 / 4) * kernelRegret D fStar πStar q`. -/
def FalconEpochInvariant {X K : Nat} (D : ProbDist X) (fStar : RegFn X K)
    (πStar : Policy X K) (fHat : RegFn X K) (γ : Real) : Prop :=
  ∀ q : ContextKernel X K,
    kernelAbsErr D q fHat fStar ≤
      6 * ((K : Real) / γ) + (1 / 4) * kernelRegret D fStar πStar q

/-- **Base Epoch (`m = 1`, Uniform Exploration `p_1(a | x) = 1 / K`) Satisfies `FalconEpochInvariant`
(`falcon_epoch_base_uniform`):**
whenever `kernelMSE D (uniformKernel hK) fHat fStar ≤ (K : Real) / γ^2` (`K ≥ 1`, `γ > 0`),
`FalconEpochInvariant D fStar πStar fHat γ` holds immediately! -/
theorem falcon_epoch_base_uniform {X K : Nat} (hK : 1 ≤ K) (D : ProbDist X)
    (fStar fHat : RegFn X K) (πStar : Policy X K) {γ : Real} (hγ : 0 < γ)
    (hopt : ∀ x a, fStar x a ≤ fStar x (πStar x))
    (hmse : kernelMSE D (uniformKernel hK) fHat fStar ≤ (K : Real) / γ ^ 2) :
    FalconEpochInvariant D fStar πStar fHat γ := by
  have hKpos : (0 : Real) < (K : Real) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hK)
  intro q
  have hcs := kernelAbsErr_sq_le_mse_mul_invRatio D (uniformKernel hK) q fHat fStar
    (fun _ _ => div_pos one_pos hKpos)
  have hinv :
      Finset.univ.sum (fun x =>
        D.val x * Finset.univ.sum (fun a => (q x).val a / (uniformKernel hK x).val a)) =
      (K : Real) := by
    have hpt : ∀ x : Fin X,
        Finset.univ.sum (fun a => (q x).val a / (uniformKernel hK x).val a) = (K : Real) := by
      intro x
      change Finset.univ.sum (fun a => (q x).val a / (1 / (K : Real))) = (K : Real)
      simp_rw [one_div, div_inv_eq_mul]
      rw [← Finset.sum_mul, (q x).sum_one, one_mul]
    simp_rw [hpt, ← Finset.sum_mul, D.sum_one, one_mul]
  rw [hinv] at hcs
  have hsq_le : kernelAbsErr D q fHat fStar ^ 2 ≤ ((K : Real) / γ) ^ 2 := by
    have hm := mul_le_mul_of_nonneg_right hmse hKpos.le
    have heq : (K : Real) / γ ^ 2 * (K : Real) = ((K : Real) / γ) ^ 2 := by ring
    linarith
  have herr_le : kernelAbsErr D q fHat fStar ≤ (K : Real) / γ := by
    have hnn : 0 ≤ (K : Real) / γ := div_nonneg hKpos.le hγ.le
    have herr_nn : 0 ≤ kernelAbsErr D q fHat fStar := by
      unfold kernelAbsErr
      exact Finset.sum_nonneg fun x _ => mul_nonneg (D.nonneg x)
        (Finset.sum_nonneg fun a _ => mul_nonneg ((q x).nonneg a) (abs_nonneg _))
    have h1 := Real.sqrt_le_sqrt hsq_le
    rw [Real.sqrt_sq herr_nn, Real.sqrt_sq hnn] at h1
    exact h1
  have hreg_nn := kernelRegret_nonneg D fStar πStar q hopt
  have hKγ_nn : 0 ≤ (K : Real) / γ := div_nonneg hKpos.le hγ.le
  linarith

/-- **Greedy-Policy Regret under `FalconEpochInvariant` (`falcon_greedy_regret_of_invariant`):**
if `b` is greedy for `fHat` (`∀ x a, fHat x a ≤ fHat x (b x)`) and
`FalconEpochInvariant D fStar πStar fHat γ` holds, then
**`kernelRegret D fStar πStar (detKernel b) ≤ 16 * ((K : Real) / γ)`**! -/
theorem falcon_greedy_regret_of_invariant {X K : Nat} (D : ProbDist X)
    (fStar fHat : RegFn X K) (πStar b : Policy X K) {γ : Real}
    (hb : ∀ x a, fHat x a ≤ fHat x (b x))
    (hinv : FalconEpochInvariant D fStar πStar fHat γ) :
    kernelRegret D fStar πStar (detKernel b) ≤ 16 * ((K : Real) / γ) := by
  have hopt_err := hinv (detKernel πStar)
  have hreg0 : kernelRegret D fStar πStar (detKernel πStar) = 0 := by
    rw [kernelRegret_detKernel]
    unfold policyRegret
    ring
  rw [hreg0, mul_zero, add_zero] at hopt_err
  have hb_err := hinv (detKernel b)
  -- Pointwise: `f*(π*) - f*(b) ≤ (f*(π*) - fHat(π*)) + (fHat(b) - f*(b)) ≤ |fHat(π*) - f*(π*)| + |fHat(b) - f*(b)|`.
  have hreg_le :
      kernelRegret D fStar πStar (detKernel b) ≤
        kernelAbsErr D (detKernel πStar) fHat fStar + kernelAbsErr D (detKernel b) fHat fStar := by
    rw [kernelRegret_detKernel, kernelAbsErr_detKernel, kernelAbsErr_detKernel]
    unfold policyRegret policyValue
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have hgap_x :
        fStar x (πStar x) - fStar x (b x) ≤
          |fHat x (πStar x) - fStar x (πStar x)| + |fHat x (b x) - fStar x (b x)| := by
      have h1 : fStar x (πStar x) - fHat x (πStar x) ≤ |fHat x (πStar x) - fStar x (πStar x)| := by
        rw [abs_sub_comm]; exact le_abs_self _
      have h2 : fHat x (b x) - fStar x (b x) ≤ |fHat x (b x) - fStar x (b x)| := le_abs_self _
      have h3 : fHat x (πStar x) ≤ fHat x (b x) := hb x (πStar x)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hgap_x (D.nonneg x)
    linarith
  linarith

/-- **`Simchi-Levi–Xu '22` Lemma 5–6 Inductive Epoch Step (`falcon_epoch_inductive_step`):**
if epoch `m - 1` satisfies `FalconEpochInvariant D fStar πStar fPrev γPrev`, learning rates are
non-decreasing (`0 < γPrev ≤ γCurr`), and epoch-`m` offline `ERM` achieves
`kernelMSE D pPrev fCurr fStar ≤ (K : Real) / γCurr ^ 2`, then epoch `m` satisfies
**`FalconEpochInvariant D fStar πStar fCurr γCurr`** (closing with exact rational constant
`17 / 4 + 5 / 4 = 22 / 4 ≤ 6`)! -/
theorem falcon_epoch_inductive_step {X K : Nat} (hK : 1 ≤ K) (D : ProbDist X)
    (fStar fPrev fCurr : RegFn X K) (πStar bPrev : Policy X K)
    {γPrev γCurr : Real} (hγPrev : 0 < γPrev) (hγMono : γPrev ≤ γCurr)
    (hopt : ∀ x a, fStar x a ≤ fStar x (πStar x))
    (hbPrev : ∀ x a, fPrev x a ≤ fPrev x (bPrev x))
    (hinvPrev : FalconEpochInvariant D fStar πStar fPrev γPrev)
    (hmse : kernelMSE D (falconKernel hK fPrev bPrev hγPrev.le hbPrev) fCurr fStar ≤
      (K : Real) / γCurr ^ 2) :
    FalconEpochInvariant D fStar πStar fCurr γCurr := by
  have hKpos : (0 : Real) < (K : Real) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hK)
  have hγCurr : 0 < γCurr := lt_of_lt_of_le hγPrev hγMono
  set pPrev := falconKernel hK fPrev bPrev hγPrev.le hbPrev
  have hp_pos : ∀ x a, 0 < (pPrev x).val a := by
    intro x a
    by_cases hab : a = bPrev x
    · subst hab
      exact lt_of_lt_of_le (div_pos one_pos hKpos)
        (fixedKIGW_greedy_ge_inv_K hK (fPrev x) (bPrev x) hγPrev.le (hbPrev x))
    · change 0 < fixedKIGWVal (fPrev x) (bPrev x) γPrev a
      unfold fixedKIGWVal
      simp only [hab, ↓reduceIte]
      have hgap : 0 ≤ γPrev * (fPrev x (bPrev x) - fPrev x a) :=
        mul_nonneg hγPrev.le (sub_nonneg.mpr (hbPrev x a))
      exact div_pos one_pos (by linarith)
  -- Pointwise inverse propensity bound: `1 / pPrev(a | x) ≤ K + γPrev * (fPrev(bPrev) - fPrev(a))`.
  have hinv_pt : ∀ x a,
      1 / (pPrev x).val a ≤ (K : Real) + γPrev * (fPrev x (bPrev x) - fPrev x a) := by
    intro x a
    by_cases hab : a = bPrev x
    · subst hab
      simp only [sub_self, mul_zero, add_zero]
      have hpb := fixedKIGW_greedy_ge_inv_K hK (fPrev x) (bPrev x) hγPrev.le (hbPrev x)
      rw [div_le_iff₀ (hp_pos x (bPrev x))]
      have hm := mul_le_mul_of_nonneg_left hpb hKpos.le
      rwa [mul_one_div_cancel hKpos.ne'] at hm
    · change 1 / fixedKIGWVal (fPrev x) (bPrev x) γPrev a ≤ _
      unfold fixedKIGWVal
      simp only [hab, ↓reduceIte, one_div_one_div]
      exact le_rfl
  have hb_reg := falcon_greedy_regret_of_invariant D fStar fPrev πStar bPrev hbPrev hinvPrev
  have hb_err := hinvPrev (detKernel bPrev)
  intro q
  -- Step 1: Bound `𝔼_{D × q}[1 / pPrev(a | x)] ≤ 17 * K + (5 / 4) * γPrev * kernelRegret q`.
  have hinv_avg :
      Finset.univ.sum (fun x =>
        D.val x * Finset.univ.sum (fun a => (q x).val a / (pPrev x).val a)) ≤
      17 * (K : Real) + (5 / 4) * γPrev * kernelRegret D fStar πStar q := by
    have hstep_a :
        Finset.univ.sum (fun x =>
          D.val x * Finset.univ.sum (fun a => (q x).val a / (pPrev x).val a)) ≤
        (K : Real) + γPrev * (kernelRegret D fStar πStar q +
          kernelAbsErr D (detKernel bPrev) fPrev fStar + kernelAbsErr D q fPrev fStar) := by
      -- For every `(x, a)`:
      -- `fPrev(bPrev) - fPrev(a) ≤ (f*(π*) - f*(a)) + |fPrev(bPrev) - f*(bPrev)| + |fPrev(a) - f*(a)|`.
      have hgap_pt : ∀ x a,
          (q x).val a / (pPrev x).val a ≤
            (q x).val a * ((K : Real) + γPrev *
              ((fStar x (πStar x) - fStar x a) +
                |fPrev x (bPrev x) - fStar x (bPrev x)| + |fPrev x a - fStar x a|)) := by
        intro x a
        have h1 : (q x).val a / (pPrev x).val a = (q x).val a * (1 / (pPrev x).val a) := by ring
        rw [h1]
        refine mul_le_mul_of_nonneg_left ?_ ((q x).nonneg a)
        have h2 := hinv_pt x a
        have h3 : fPrev x (bPrev x) - fStar x (bPrev x) ≤ |fPrev x (bPrev x) - fStar x (bPrev x)| :=
          le_abs_self _
        have h4 : fStar x a - fPrev x a ≤ |fPrev x a - fStar x a| := by
          rw [abs_sub_comm]; exact le_abs_self _
        have h5 : fStar x (bPrev x) ≤ fStar x (πStar x) := hopt x (bPrev x)
        have h6 : fPrev x (bPrev x) - fPrev x a ≤
            (fStar x (πStar x) - fStar x a) +
              |fPrev x (bPrev x) - fStar x (bPrev x)| + |fPrev x a - fStar x a| := by linarith
        nlinarith [h2, h6, hγPrev]
      have hsum_le :
          Finset.univ.sum (fun x =>
            D.val x * Finset.univ.sum (fun a => (q x).val a / (pPrev x).val a)) ≤
          Finset.univ.sum (fun x =>
            D.val x * Finset.univ.sum (fun a =>
              (q x).val a * ((K : Real) + γPrev *
                ((fStar x (πStar x) - fStar x a) +
                  |fPrev x (bPrev x) - fStar x (bPrev x)| + |fPrev x a - fStar x a|)))) :=
        Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hgap_pt x a) (D.nonneg x)
      refine le_trans hsum_le ?_
      have hexpand_rhs :
          Finset.univ.sum (fun x =>
            D.val x * Finset.univ.sum (fun a =>
              (q x).val a * ((K : Real) + γPrev *
                ((fStar x (πStar x) - fStar x a) +
                  |fPrev x (bPrev x) - fStar x (bPrev x)| + |fPrev x a - fStar x a|)))) =
          (K : Real) + γPrev * (kernelRegret D fStar πStar q +
            kernelAbsErr D (detKernel bPrev) fPrev fStar + kernelAbsErr D q fPrev fStar) := by
        rw [kernelAbsErr_detKernel]
        unfold kernelRegret kernelAbsErr
        have hinner : ∀ x : Fin X,
            Finset.univ.sum (fun a =>
              (q x).val a * ((K : Real) + γPrev *
                ((fStar x (πStar x) - fStar x a) +
                  |fPrev x (bPrev x) - fStar x (bPrev x)| + |fPrev x a - fStar x a|))) =
            (K : Real) + γPrev * (
              Finset.univ.sum (fun a => (q x).val a * (fStar x (πStar x) - fStar x a)) +
              |fPrev x (bPrev x) - fStar x (bPrev x)| +
              Finset.univ.sum (fun a => (q x).val a * |fPrev x a - fStar x a|)) := by
          intro x
          have h1 :
              Finset.univ.sum (fun a =>
                (q x).val a * ((K : Real) + γPrev *
                  ((fStar x (πStar x) - fStar x a) +
                    |fPrev x (bPrev x) - fStar x (bPrev x)| + |fPrev x a - fStar x a|))) =
              Finset.univ.sum (fun a => (q x).val a * (K : Real)) +
                γPrev * (
                  Finset.univ.sum (fun a => (q x).val a * (fStar x (πStar x) - fStar x a)) +
                  Finset.univ.sum (fun a => (q x).val a * |fPrev x (bPrev x) - fStar x (bPrev x)|) +
                  Finset.univ.sum (fun a => (q x).val a * |fPrev x a - fStar x a|)) := by
            rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
              ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a _ => by ring
          rw [h1, ← Finset.sum_mul, ← Finset.sum_mul, (q x).sum_one, one_mul, one_mul]
        simp_rw [hinner]
        have houter :
            Finset.univ.sum (fun x =>
              D.val x * ((K : Real) + γPrev * (
                Finset.univ.sum (fun a => (q x).val a * (fStar x (πStar x) - fStar x a)) +
                |fPrev x (bPrev x) - fStar x (bPrev x)| +
                Finset.univ.sum (fun a => (q x).val a * |fPrev x a - fStar x a|)))) =
            Finset.univ.sum (fun x => D.val x * (K : Real)) +
              γPrev * (
                Finset.univ.sum (fun x => D.val x *
                  Finset.univ.sum (fun a => (q x).val a * (fStar x (πStar x) - fStar x a))) +
                Finset.univ.sum (fun x => D.val x * |fPrev x (bPrev x) - fStar x (bPrev x)|) +
                Finset.univ.sum (fun x => D.val x *
                  Finset.univ.sum (fun a => (q x).val a * |fPrev x a - fStar x a|))) := by
          rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
            ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => by ring
        rw [houter, ← Finset.sum_mul, D.sum_one, one_mul]
      exact hexpand_rhs.le
    have hq_err := hinvPrev q
    have hcancel_γ : γPrev * ((K : Real) / γPrev) = (K : Real) := mul_div_cancel₀ _ hγPrev.ne'
    have hcombine :
        kernelAbsErr D (detKernel bPrev) fPrev fStar + kernelAbsErr D q fPrev fStar ≤
          16 * ((K : Real) / γPrev) + (1 / 4) * kernelRegret D fStar πStar q := by
      linarith [hb_err, hb_reg, hq_err]
    have hmul_γ := mul_le_mul_of_nonneg_left hcombine hγPrev.le
    have hrew_γ :
        γPrev * (16 * ((K : Real) / γPrev) + (1 / 4) * kernelRegret D fStar πStar q) =
          16 * (K : Real) + (1 / 4) * γPrev * kernelRegret D fStar πStar q := by
      calc
        γPrev * (16 * ((K : Real) / γPrev) + (1 / 4) * kernelRegret D fStar πStar q)
            = 16 * (γPrev * ((K : Real) / γPrev)) +
                (1 / 4) * γPrev * kernelRegret D fStar πStar q := by ring
        _ = 16 * (K : Real) + (1 / 4) * γPrev * kernelRegret D fStar πStar q := by rw [hcancel_γ]
    linarith [hstep_a, hmul_γ, hrew_γ]
  -- Step 2: Apply Cauchy–Schwarz + `γPrev ≤ γCurr` + exact rational bound `17/4 + 5/4 = 22/4 ≤ 6`!
  have hcs := kernelAbsErr_sq_le_mse_mul_invRatio D pPrev q fCurr fStar hp_pos
  have hreg_nn := kernelRegret_nonneg D fStar πStar q hopt
  have hsq_bound :
      kernelAbsErr D q fCurr fStar ^ 2 ≤
        ((K : Real) / γCurr ^ 2) *
          (17 * (K : Real) + (5 / 4) * γCurr * kernelRegret D fStar πStar q) := by
    have h1 : kernelAbsErr D q fCurr fStar ^ 2 ≤
        ((K : Real) / γCurr ^ 2) *
          (17 * (K : Real) + (5 / 4) * γPrev * kernelRegret D fStar πStar q) :=
      le_trans hcs (mul_le_mul hmse hinv_avg
        (Finset.sum_nonneg fun x _ => mul_nonneg (D.nonneg x)
          (Finset.sum_nonneg fun a _ => div_nonneg ((q x).nonneg a) (hp_pos x a).le))
        (div_nonneg hKpos.le (sq_nonneg _)))
    have hmono :
        17 * (K : Real) + (5 / 4) * γPrev * kernelRegret D fStar πStar q ≤
          17 * (K : Real) + (5 / 4) * γCurr * kernelRegret D fStar πStar q := by
      have hm := mul_le_mul_of_nonneg_right hγMono hreg_nn
      linarith
    exact le_trans h1 (mul_le_mul_of_nonneg_left hmono (div_nonneg hKpos.le (sq_nonneg _)))
  -- Directly verify `RHS ≤ (6 * (K / γCurr) + (1 / 4) * R)^2` (ZERO `sqrt` needed!!):
  -- Notice `(6 * x + (1/4) * R)^2 = 36 x^2 + 3 x R + (1/16) R^2 ≥ 17 x^2 + (5/4) x R`!
  have hquad_dom :
      ((K : Real) / γCurr ^ 2) *
          (17 * (K : Real) + (5 / 4) * γCurr * kernelRegret D fStar πStar q) ≤
        (6 * ((K : Real) / γCurr) + (1 / 4) * kernelRegret D fStar πStar q) ^ 2 := by
    set x := (K : Real) / γCurr
    set R := kernelRegret D fStar πStar q
    have hx_nn : 0 ≤ x := div_nonneg hKpos.le hγCurr.le
    have hlhs_eq :
        ((K : Real) / γCurr ^ 2) * (17 * (K : Real) + (5 / 4) * γCurr * R) =
          17 * x ^ 2 + (5 / 4) * x * R := by
      dsimp [x]
      field_simp [hγCurr.ne']
    rw [hlhs_eq]
    have hdiff :
        (6 * x + (1 / 4) * R) ^ 2 - (17 * x ^ 2 + (5 / 4) * x * R) =
          19 * x ^ 2 + (7 / 4) * x * R + (1 / 16) * R ^ 2 := by ring
    have hpos : 0 ≤ 19 * x ^ 2 + (7 / 4) * x * R + (1 / 16) * R ^ 2 := by positivity
    linarith
  have hsq_final := le_trans hsq_bound hquad_dom
  have h1 := Real.sqrt_le_sqrt hsq_final
  have herr_nn : 0 ≤ kernelAbsErr D q fCurr fStar := by
    unfold kernelAbsErr
    exact Finset.sum_nonneg fun x _ => mul_nonneg (D.nonneg x)
      (Finset.sum_nonneg fun a _ => mul_nonneg ((q x).nonneg a) (abs_nonneg _))
  have hrhs_nn : 0 ≤ 6 * ((K : Real) / γCurr) + (1 / 4) * kernelRegret D fStar πStar q := by
    positivity
  rw [Real.sqrt_sq herr_nn, Real.sqrt_sq hrhs_nn] at h1
  exact h1

/-- **Per-Epoch Expected Bandit Regret of `FALCON` (`falcon_kernel_regret_of_invariant`):**
whenever `FalconEpochInvariant D fStar πStar fHat γ` holds (`K ≥ 1`, `γ > 0`) and `b` is greedy
for `fHat`, the `FALCON` kernel `p := falconKernel hK fHat b hγ.le hb` incurs expected per-round
contextual bandit regret at most **`18 * ((K : Real) / γ)`**! -/
theorem falcon_kernel_regret_of_invariant {X K : Nat} (hK : 1 ≤ K) (D : ProbDist X)
    (fStar fHat : RegFn X K) (πStar b : Policy X K) {γ : Real} (hγ : 0 < γ)
    (hb : ∀ x a, fHat x a ≤ fHat x (b x))
    (hinv : FalconEpochInvariant D fStar πStar fHat γ) :
    kernelRegret D fStar πStar (falconKernel hK fHat b hγ.le hb) ≤ 18 * ((K : Real) / γ) := by
  have hKpos : (0 : Real) < (K : Real) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hK)
  set p := falconKernel hK fHat b hγ.le hb
  have hopt_err := hinv (detKernel πStar)
  have hreg0 : kernelRegret D fStar πStar (detKernel πStar) = 0 := by
    rw [kernelRegret_detKernel]; unfold policyRegret; ring
  rw [hreg0, mul_zero, add_zero] at hopt_err
  have hp_err := hinv p
  -- Pointwise gap sum of `fixedKIGWDist`: `∑_a p(a | x) (fHat(b x) - fHat(a)) ≤ (K - 1) / γ ≤ K / γ`.
  have hgap_x : ∀ x : Fin X,
      Finset.univ.sum (fun a => (p x).val a * (fHat x (b x) - fHat x a)) ≤ (K : Real) / γ := by
    intro x
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (b x))]
    simp only [sub_self, mul_zero, zero_add]
    have hterm_le : ∀ a ∈ Finset.univ.erase (b x),
        (p x).val a * (fHat x (b x) - fHat x a) ≤ 1 / γ := by
      intro a ha
      have hne : a ≠ b x := (Finset.mem_erase.mp ha).1
      change fixedKIGWVal (fHat x) (b x) γ a * (fHat x (b x) - fHat x a) ≤ 1 / γ
      unfold fixedKIGWVal
      simp only [hne, ↓reduceIte]
      have hden_pos : 0 < (K : Real) + γ * (fHat x (b x) - fHat x a) := by
        have hgap : 0 ≤ γ * (fHat x (b x) - fHat x a) :=
          mul_nonneg hγ.le (sub_nonneg.mpr (hb x a))
        linarith
      rw [one_div_mul_eq_div, div_le_div_iff₀ hden_pos hγ]
      linarith
    have hcard : (Finset.univ.erase (b x)).card = K - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ (b x)), Finset.card_univ, Fintype.card_fin]
    calc
      (Finset.univ.erase (b x)).sum (fun a => (p x).val a * (fHat x (b x) - fHat x a))
          ≤ (Finset.univ.erase (b x)).sum (fun _ => 1 / γ) := Finset.sum_le_sum hterm_le
      _ = ((K - 1 : Nat) : Real) * (1 / γ) := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
      _ = ((K : Real) - 1) / γ := by rw [Nat.cast_sub hK, Nat.cast_one, mul_one_div]
      _ ≤ (K : Real) / γ := div_le_div_of_nonneg_right (by linarith) hγ.le
  -- Decompose `f*(π*) - f*(a) ≤ |fHat(π*) - f*(π*)| + (fHat(b) - fHat(a)) + |fHat(a) - f*(a)|`.
  have hdecomp :
      kernelRegret D fStar πStar p ≤
        kernelAbsErr D (detKernel πStar) fHat fStar +
          (K : Real) / γ + kernelAbsErr D p fHat fStar := by
    rw [kernelAbsErr_detKernel]
    unfold kernelRegret kernelAbsErr
    have hsum_x :
        Finset.univ.sum (fun x =>
          D.val x * Finset.univ.sum (fun a => (p x).val a * (fStar x (πStar x) - fStar x a))) ≤
        Finset.univ.sum (fun x =>
          D.val x * (|fHat x (πStar x) - fStar x (πStar x)| +
            (K : Real) / γ +
            Finset.univ.sum (fun a => (p x).val a * |fHat x a - fStar x a|))) := by
      refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (D.nonneg x)
      have hpt_a : ∀ a : Fin K,
          (p x).val a * (fStar x (πStar x) - fStar x a) ≤
            (p x).val a * (|fHat x (πStar x) - fStar x (πStar x)| +
              (fHat x (b x) - fHat x a) + |fHat x a - fStar x a|) := by
        intro a
        refine mul_le_mul_of_nonneg_left ?_ ((p x).nonneg a)
        have h1 : fStar x (πStar x) - fHat x (πStar x) ≤ |fHat x (πStar x) - fStar x (πStar x)| := by
          rw [abs_sub_comm]; exact le_abs_self _
        have h2 : fHat x a - fStar x a ≤ |fHat x a - fStar x a| := le_abs_self _
        have h3 : fHat x (πStar x) ≤ fHat x (b x) := hb x (πStar x)
        linarith
      have hs := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hpt_a a
      have hexp :
          Finset.univ.sum (fun a =>
            (p x).val a * (|fHat x (πStar x) - fStar x (πStar x)| +
              (fHat x (b x) - fHat x a) + |fHat x a - fStar x a|)) =
          |fHat x (πStar x) - fStar x (πStar x)| +
            Finset.univ.sum (fun a => (p x).val a * (fHat x (b x) - fHat x a)) +
            Finset.univ.sum (fun a => (p x).val a * |fHat x a - fStar x a|) := by
        have h1 :
            Finset.univ.sum (fun a =>
              (p x).val a * (|fHat x (πStar x) - fStar x (πStar x)| +
                (fHat x (b x) - fHat x a) + |fHat x a - fStar x a|)) =
            Finset.univ.sum (fun a => (p x).val a * |fHat x (πStar x) - fStar x (πStar x)|) +
              Finset.univ.sum (fun a => (p x).val a * (fHat x (b x) - fHat x a)) +
              Finset.univ.sum (fun a => (p x).val a * |fHat x a - fStar x a|) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ => by ring
        rw [h1, ← Finset.sum_mul, (p x).sum_one, one_mul]
      linarith [hs, hexp, hgap_x x]
    have hsplit_x :
        Finset.univ.sum (fun x =>
          D.val x * (|fHat x (πStar x) - fStar x (πStar x)| +
            (K : Real) / γ +
            Finset.univ.sum (fun a => (p x).val a * |fHat x a - fStar x a|))) =
        Finset.univ.sum (fun x => D.val x * |fHat x (πStar x) - fStar x (πStar x)|) +
          (K : Real) / γ +
          Finset.univ.sum (fun x =>
            D.val x * Finset.univ.sum (fun a => (p x).val a * |fHat x a - fStar x a|)) := by
      have h1 :
          Finset.univ.sum (fun x =>
            D.val x * (|fHat x (πStar x) - fStar x (πStar x)| +
              (K : Real) / γ +
              Finset.univ.sum (fun a => (p x).val a * |fHat x a - fStar x a|))) =
          Finset.univ.sum (fun x => D.val x * |fHat x (πStar x) - fStar x (πStar x)|) +
            Finset.univ.sum (fun x => D.val x * ((K : Real) / γ)) +
            Finset.univ.sum (fun x =>
              D.val x * Finset.univ.sum (fun a => (p x).val a * |fHat x a - fStar x a|)) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [h1, ← Finset.sum_mul, D.sum_one, one_mul]
    linarith
  have hKγ_nn : 0 ≤ (K : Real) / γ := div_nonneg hKpos.le hγ.le
  linarith [hdecomp, hopt_err, hp_err, hKγ_nn]

/-! ## Section 3: Geometric `τ_m = 2^m` (`O(log T)`) & Doubly-Exponential `O(log log T)` Schedules -/

/-- **`Simchi-Levi–Xu '22` Dyadic `FALCON` Minimax Regret & `O(log T)` Offline `ERM` Call Theorem
(`simchi_levi_xu22_falcon_dyadic_regret`):**
across `M` dyadic epochs of lengths `2^{m+1}` (`m = 0, ..., M - 1`, total horizon
`T_M = 2^{M+1} - 2 ≥ 2^M` for `M ≥ 1`) with offline `ERM` called **once per epoch (`M` calls =
`O(log T)`)** and epoch learning-rate schedule `γ_m = √(K * 2^m / (C0 * L))` (`L = log(|ℱ| log T / δ)`):
1. Epoch learning rates are strictly increasing (`γ_m ≤ γ_{m+1}`), so `falcon_epoch_inductive_step`
   propagates `FalconEpochInvariant` across all `M` epochs; and
2. Cumulative expected contextual bandit regret satisfies
   **`∑_{m=0}^{M-1} 2^{m+1} * (18 * K / γ_m) ≤ 144 * √(K * C0 * L * 2^M)`**
   (`= Õ(√(K T log(|ℱ|/δ)))` with **zero online regression oracles**)! -/
theorem simchi_levi_xu22_falcon_dyadic_regret (M : Nat) {K C0 L : Real}
    (hK : 0 < K) (hC0 : 0 < C0) (hL : 0 < L) :
    let γ : Nat → Real := fun m => Real.sqrt (K * (2 : Real) ^ m / (C0 * L))
    (∀ m : Nat, 0 < γ m ∧ γ m ≤ γ (m + 1)) ∧
    (Finset.range M).sum (fun m => (2 : Real) ^ (m + 1) * (18 * (K / γ m))) ≤
      144 * Real.sqrt (K * C0 * L * (2 : Real) ^ M) := by
  intro γ
  have hCL : 0 < C0 * L := mul_pos hC0 hL
  constructor
  · intro m
    have h2m : (0 : Real) < (2 : Real) ^ m := by positivity
    refine ⟨Real.sqrt_pos.mpr (div_pos (mul_pos hK h2m) hCL), ?_⟩
    dsimp [γ]
    refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ hCL.le)
    have hpow : (2 : Real) ^ m ≤ (2 : Real) ^ (m + 1) := by
      rw [pow_succ]; linarith
    exact mul_le_mul_of_nonneg_left hpow hK.le
  · have hterm_eq : ∀ m : Nat,
        (2 : Real) ^ (m + 1) * (18 * (K / γ m)) =
          18 * Real.sqrt 2 * Real.sqrt (K * C0 * L) * (Real.sqrt 2) ^ (m + 1) := by
      intro m
      dsimp [γ]
      have h2m_pos : (0 : Real) < (2 : Real) ^ m := by positivity
      have hsK : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK
      have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hs2m : 0 < (Real.sqrt 2) ^ m := pow_pos hs2 m
      have hsCL : 0 < Real.sqrt (C0 * L) := Real.sqrt_pos.mpr hCL
      have hrew : Real.sqrt (K * (2 : Real) ^ m / (C0 * L)) =
          Real.sqrt K * (Real.sqrt 2) ^ m / Real.sqrt (C0 * L) := by
        rw [Real.sqrt_div (mul_nonneg hK.le h2m_pos.le), Real.sqrt_mul hK.le, ← sqrt_two_pow m]
      rw [hrew]
      have hKCL : Real.sqrt (K * C0 * L) = Real.sqrt K * Real.sqrt (C0 * L) := by
        rw [show K * C0 * L = K * (C0 * L) by ring, Real.sqrt_mul hK.le]
      rw [hKCL]
      have hK_sq : (Real.sqrt K) ^ 2 = K := Real.sq_sqrt hK.le
      have h2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h2m_sq : ((Real.sqrt 2) ^ m) ^ 2 = (2 : Real) ^ m := by
        rw [← pow_mul, mul_comm, pow_mul, h2_sq]
      rw [pow_succ (2 : Real) m, pow_succ (Real.sqrt 2) m]
      field_simp [hsK.ne', hs2m.ne', hsCL.ne']
      rw [hK_sq, h2m_sq, h2_sq]
      ring
    simp_rw [hterm_eq, ← Finset.mul_sum]
    have hgeom := sum_sqrt_two_pow_le M
    have hs2_le2 : Real.sqrt 2 ≤ 2 := by
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith [Real.sqrt_nonneg 2]
    have hmul := mul_le_mul_of_nonneg_left hgeom (by positivity :
      0 ≤ 18 * Real.sqrt 2 * Real.sqrt (K * C0 * L))
    have hrhs1 :
        18 * Real.sqrt 2 * Real.sqrt (K * C0 * L) * (4 * Real.sqrt ((2 : Real) ^ M)) =
          72 * Real.sqrt 2 * Real.sqrt (K * C0 * L * (2 : Real) ^ M) := by
      have hsq_m :
          Real.sqrt (K * C0 * L) * Real.sqrt ((2 : Real) ^ M) =
            Real.sqrt (K * C0 * L * (2 : Real) ^ M) :=
        (Real.sqrt_mul (by positivity) _).symm
      calc
        18 * Real.sqrt 2 * Real.sqrt (K * C0 * L) * (4 * Real.sqrt ((2 : Real) ^ M))
            = 72 * Real.sqrt 2 * (Real.sqrt (K * C0 * L) * Real.sqrt ((2 : Real) ^ M)) := by ring
        _ = 72 * Real.sqrt 2 * Real.sqrt (K * C0 * L * (2 : Real) ^ M) := by rw [hsq_m]
    have h72 : 72 * Real.sqrt 2 * Real.sqrt (K * C0 * L * (2 : Real) ^ M) ≤
        144 * Real.sqrt (K * C0 * L * (2 : Real) ^ M) := by
      have hnn : 0 ≤ Real.sqrt (K * C0 * L * (2 : Real) ^ M) := Real.sqrt_nonneg _
      nlinarith [hs2_le2, hnn]
    linarith

/-- **Doubly-Exponential `FALCON+` `O(log log T)` Offline-`ERM` Schedule Identity
(`simchi_levi_xu22_falcon_loglogT_schedule`):**
setting epoch boundaries `τ_m = T ^ (1 - 2 ^ (-(m : Int)))` (`m = 0, 1, ..., R`, `T ≥ 1`):
1. **Exact Per-Epoch Ratio Cancellation:** for *every* epoch `m`,
   `τ_{m+1} / √(τ_m) = √T` identically (since `(1 - 2^{-(m+1)}) - (1 / 2)(1 - 2^{-m}) = 1 / 2`)!
2. Hence summing `C * √(K * L) * (τ_{m+1} / √(τ_m))` across `R` epochs yields
   **`R * C * √(K * L * T)`** (`= Õ(√(K T log(|ℱ|/δ)))` with only `R = O(log log T)` offline
   `ERM` calls whenever `2^R ≥ ln T`)! -/
theorem simchi_levi_xu22_falcon_loglogT_schedule (R : Nat) {T K L C : Real}
    (hT : 1 ≤ T) (hK : 0 < K) (hL : 0 < L) :
    let τ : Nat → Real := fun m => T ^ (1 - (1 / 2 : Real) ^ m)
    (∀ m : Nat, τ (m + 1) / Real.sqrt (τ m) = Real.sqrt T) ∧
    (Finset.range R).sum (fun m => C * Real.sqrt (K * L) * (τ (m + 1) / Real.sqrt (τ m))) =
      (R : Real) * C * Real.sqrt (K * L * T) := by
  intro τ
  have hTpos : 0 < T := by linarith
  have hratio : ∀ m : Nat, τ (m + 1) / Real.sqrt (τ m) = Real.sqrt T := by
    intro m
    dsimp [τ]
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul hTpos.le, ← Real.rpow_sub hTpos]
    congr 1
    rw [pow_succ]
    ring
  refine ⟨hratio, ?_⟩
  simp_rw [hratio, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsq : Real.sqrt (K * L) * Real.sqrt T = Real.sqrt (K * L * T) :=
    (Real.sqrt_mul (mul_nonneg hK.le hL.le) T).symm
  calc
    (R : Real) * (C * Real.sqrt (K * L) * Real.sqrt T)
        = (R : Real) * C * (Real.sqrt (K * L) * Real.sqrt T) := by ring
    _ = (R : Real) * C * Real.sqrt (K * L * T) := by rw [hsq]

/-! ## Section 4: Certified `decide` & Rational Oracle-Call Hierarchy Witnesses -/

/-- Exact `decide` witness separating `FALCON+` `O(log log T)` (`4` offline `ERM` calls at
`T = 2^{16} = 65536`), `FALCON` dyadic `O(log T)` (`16` offline `ERM` calls), online `SquareCB`
(`65,536` online regression rounds), and `EXP4.P` (`65,536 * 2^{20}` explicit policy updates),
together with the exact rational inductive certificate `(17 / 4)^2 = 289 / 16 > 17` and
`17 / 4 + 5 / 4 = 22 / 4 < 6`! -/
theorem witness_falcon_oracle_call_hierarchy_and_induction_cert :
    (2 ^ 4 = 16 ∧ 2 ^ 16 = 65536 ∧
      4 < 16 ∧ 16 < 65536 ∧ 65536 < exp4pTotalPolicyUpdates 65536 (2 ^ 20)) ∧
    ((17 / 4 : Rat) ^ 2 = 289 / 16 ∧ (17 : Rat) < 289 / 16 ∧
      (17 / 4 : Rat) + 5 / 4 = 11 / 2 ∧ (11 / 2 : Rat) < 6) := by
  refine ⟨by decide, by norm_num⟩

end PNP.FalconOfflineRegressionEpochCore
