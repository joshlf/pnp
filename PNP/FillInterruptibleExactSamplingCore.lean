/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ProppWilsonMonotoneCFTPCore
import Mathlib.Tactic.FinCases

/-!
# Time-Reversed Interruptible Rejection Sampling (`Fill '98`, `FMMR '00`, & `Wilson '00`)

This module formalizes Fill's time-reversed interruptible exact sampling algorithm (`Fill '98`),
its generalized rejection-sampling equivalence (`Fill–Machida–Murdoch–Rosenthal '00`), and the
block-level connection to read-once Coupling From The Past (`Wilson '00`), proving complete
elimination of Propp–Wilson patience/abort bias:

1. **Time-Reversal Kernel `revKernel` & Telescoping Path Law (`Section 1`):**
   - For any finite Markov kernel `K` with strictly positive stationary distribution `π`, defines
     the time-reversed kernel `revKernel K π` (`P̃(y, x) = π(x) K(x, y) / π(y)`), proves
     `revKernel_stationary` and `revKernel_eq_self_of_reversible`, and establishes the exact
     telescoping path-likelihood identity `pathProd_revKernel_eq`:
     `P̃(z_0, ..., z_T) = (π(z_T) / π(z_0)) · ∏_t K(z_{t+1}, z_t)`.
2. **Fill's Conditional Imputation & Exact Zero-Bias Theorem (`Section 2`):**
   - Defines conditional innovation imputation `condInnov C x y` given `(X_t = x, X_{t+1} = y)`,
     the deterministic backward orbit `orbitPath`, and the full Fill joint law `fillJointDist`.
   - Proves Fill's fundamental theorem (`fill98_joint_accept_eq`, `fill98_bayes_factor_invariance`,
     `fill98_zero_bias`, and `fill98_interruptible_abort_unbiased`): for EVERY finite horizon
     `T ≥ 1` and EVERY root `z_0`, `Pr[Z_T = z ∧ Accept] = π(z) · Pr[Accept]`, so the accepted
     distribution equals `π` identically (`tvDist = 0`), eliminating user-impatience bias.
   - Verifies exact `0` bias on `patienceChain` at `T = 2` across ALL roots `z_0 ∈ {0, 1, 2}`
     (with acceptance probabilities `2/3`, `2/9`, and `2/3`), directly contrasting Propp–Wilson's
     `TV_bias = 5/24` on the exact same chain (`patienceChain_fill98_zero_bias_all_roots`).
3. **Generalized Fill–User Rejection Equivalence & `Wilson '00` Read-Once Coupling (`Section 3`):**
   - Formalizes randomized roots `ν` and user acceptance rules `w(z_0, u)` (`FMMR '00`), proving
     exact unbiasedness (`fmmr00_generalized_fill_user_unbiased`), recovery of `Pr[coalesced]` at
     `ν = π` (`fmmr00_uniform_root_matches_cftp`), and literal Von Neumann rejection equivalence
     (`fmmr00_rejection_envelope_equiv`).
   - Decomposes multi-step transitions into coalescing and non-coalescing blocks (`Wilson '00`),
     proving the read-once stationary fixed-point equation `π = p · q_L + (1 - p) · (π N_L)`
     (`wilson00_stationary_fixed_point`), geometric convergence of the truncated read-once
     distribution (`wilson00_readOnce_tv_le`), and explicit exact verification on `patienceChain`
     at `L = 2` (`patienceChain_wilson00_L2_identity`).

## Verified Literature

- James Allen Fill (1998), *An interruptible algorithm for perfect sampling via Markov chains*,
  *The Annals of Applied Probability* 8(1):131–162, `doi:10.1214/aoap/1027961037`.
- James Allen Fill, Motoya Machida, Duncan J. Murdoch, and Jeffrey S. Rosenthal (2000), *Extension
  of Fill's perfect rejection sampling algorithm to general chains*, *Random Structures &
  Algorithms* 17(3-4):290–316,
  `doi:10.1002/1098-2418(200010/12)17:3/4<290::AID-RSA6>3.0.CO;2-Q`.
- David Bruce Wilson (2000), *How to couple from the past using a read-once source of randomness*,
  *Random Structures & Algorithms* 16(1):85–113,
  `doi:10.1002/(SICI)1098-2418(200001)16:1<85::AID-RSA6>3.0.CO;2-H`.

## Prior-Art Credits & Deductions

- Strictly credits and distinguishes:
  * `https://github.com/google-deepmind/formal-papers`
    (commit `d081ab71d92aad862e8210b75907fd7dde874dd7`,
    `PaperLib/Probability/MarkovProcess/StrongStationaryTime.lean`):
    Diaconis–Fill strong stationary times and separation discrepancy, distinct from Fill's
    time-reversed backward-imputation exact rejection algorithm.
  * `https://github.com/cslib-community/cslib-frontier`
    (commit `c61e3ea199cbfc9b9c0d4aaaaabf1f500c510029`,
    `CslibFrontier/Computability/Complexity/Classes/FPAUS/ExactSampler.lean`):
    exact `#P` witness-tree prefix sampling (`JVV86`).
  * `https://github.com/mt0-svg/stochastic-bco`
    (commit `335d433e3803b4c2ec13723bfc883fa99d482209`, `BcoDim/Stage/Item5/Cftp.lean`):
    Letac contraction invariant laws without rejection or interruptible exact sampling.
-/

set_option autoImplicit false

namespace PNP.FillInterruptibleExactSamplingCore

open scoped BigOperators
open PNP.JVV86SelfReducibleTreeCore
open PNP.SpectralIndependenceCore
open PNP.ProppWilsonMonotoneCFTPCore

/-! ## Section 1: Time-Reversal Kernel & Telescoping Path Likelihood (`Fill '98`) -/

section TimeReversalKernel

/-- Time-reversal Markov kernel `P̃(y, x) = π(x) * K(x, y) / π(y)` for stationary `π > 0`. -/
def revKernel {S : Type} [Fintype S] (K : S → RatDist S) (π : RatDist S)
    (hπ_pos : ∀ x : S, 0 < π.p x) (hstat : IsStationary K π) (y : S) : RatDist S where
  p x := π.p x * (K x).p y / π.p y
  nonneg x := div_nonneg (mul_nonneg (π.nonneg x) ((K x).nonneg y)) (le_of_lt (hπ_pos y))
  sum_one := by
    rw [← Finset.sum_div]
    have h := congrArg (fun D : RatDist S => D.p y) hstat
    simp only [markovStep_apply] at h
    rw [h]
    exact div_self (ne_of_gt (hπ_pos y))

/-- Explicit point mass of `revKernel`. -/
@[simp] theorem revKernel_apply {S : Type} [Fintype S] (K : S → RatDist S) (π : RatDist S)
    (hπ_pos : ∀ x : S, 0 < π.p x) (hstat : IsStationary K π) (y x : S) :
    (revKernel K π hπ_pos hstat y).p x = π.p x * (K x).p y / π.p y := rfl

/-- `π` is also stationary for the time-reversed kernel `revKernel K π`. -/
theorem revKernel_stationary {S : Type} [Fintype S] (K : S → RatDist S) (π : RatDist S)
    (hπ_pos : ∀ x : S, 0 < π.p x) (hstat : IsStationary K π) :
    IsStationary (revKernel K π hπ_pos hstat) π := by
  ext x
  simp only [markovStep_apply, revKernel_apply]
  have hterm : ∀ y : S, π.p y * (π.p x * (K x).p y / π.p y) = π.p x * (K x).p y := fun y => by
    field_simp [ne_of_gt (hπ_pos y)]
  simp_rw [hterm, ← Finset.mul_sum, (K x).sum_one, mul_one]

/-- When `K` is reversible with respect to `π`, `revKernel K π` equals `K` identically. -/
theorem revKernel_eq_self_of_reversible {S : Type} [Fintype S] {K : S → RatDist S}
    {π : RatDist S} (hπ_pos : ∀ x : S, 0 < π.p x) (hrev : IsReversible K π) :
    revKernel K π hπ_pos (reversible_implies_stationary hrev) = K := by
  funext y
  ext x
  simp only [revKernel_apply]
  rw [hrev x y]
  field_simp [ne_of_gt (hπ_pos y)]

/-- Forward trajectory probability product `∏_{t < T} M(z_t, z_{t+1})`. -/
def pathProd {S : Type} [Fintype S] (M : S → RatDist S) (T : Nat)
    (z : Fin (T + 1) → S) : ℚ :=
  ∏ t : Fin T, (M (z t.castSucc)).p (z t.succ)

/-- Backward-indexed trajectory probability product `∏_{t < T} M(z_{t+1}, z_t)`. -/
def bwdPathProd {S : Type} [Fintype S] (M : S → RatDist S) (T : Nat)
    (z : Fin (T + 1) → S) : ℚ :=
  ∏ t : Fin T, (M (z t.succ)).p (z t.castSucc)

/-- Every `pathProd M T z` is nonnegative. -/
theorem pathProd_nonneg {S : Type} [Fintype S] (M : S → RatDist S) (T : Nat)
    (z : Fin (T + 1) → S) : 0 ≤ pathProd M T z :=
  Finset.prod_nonneg fun _t _ => (M _).nonneg _

/-- Equivalence splitting `Fin (T + 2) → S` into prefix `Fin (T + 1) → S` and final state `S`. -/
private def pathSuccEquiv (S : Type) (T : Nat) :
    (Fin (T + 2) → S) ≃ (Fin (T + 1) → S) × S where
  toFun z := (fun i => z i.castSucc, z (Fin.last (T + 1)))
  invFun p i := if h : i.val < T + 1 then p.1 ⟨i.val, h⟩ else p.2
  left_inv z := by
    funext i
    dsimp only
    by_cases h : i.val < T + 1
    · simp [h]
    · have hlt := i.isLt
      have hi : i = Fin.last (T + 1) := Fin.ext (by simp [Fin.val_last]; omega)
      subst hi
      simp
  right_inv p := by
    rcases p with ⟨a, b⟩
    ext i
    · dsimp only
      have hi : (i.castSucc : Fin (T + 2)).val < T + 1 := i.isLt
      rw [dite_eq_left_of_eq_true (eq_true hi)]
      rfl
    · dsimp only
      have hl : ¬ (Fin.last (T + 1) : Fin (T + 2)).val < T + 1 := by simp
      rw [dite_eq_right_of_eq_false (eq_false hl)]

/-- Factorization of `pathProd M (T + 1) z` along the final step `T → T + 1`. -/
private theorem pathProd_succ {S : Type} [Fintype S] (M : S → RatDist S) (T : Nat)
    (z : Fin (T + 2) → S) :
    pathProd M (T + 1) z =
      pathProd M T (fun i => z i.castSucc) *
        (M (z (Fin.last T).castSucc)).p (z (Fin.last (T + 1))) := by
  unfold pathProd
  rw [Fin.prod_univ_castSucc]
  rfl

/-- Factorization of `bwdPathProd M (T + 1) z` along the final step `T + 1 → T`. -/
private theorem bwdPathProd_succ {S : Type} [Fintype S] (M : S → RatDist S) (T : Nat)
    (z : Fin (T + 2) → S) :
    bwdPathProd M (T + 1) z =
      bwdPathProd M T (fun i => z i.castSucc) *
        (M (z (Fin.last (T + 1)))).p (z (Fin.last T).castSucc) := by
  unfold bwdPathProd
  rw [Fin.prod_univ_castSucc]
  rfl

/-- **Telescoping Path-Reversal Identity (`pathProd_revKernel_eq`):**
`∏_{t < T} P̃(z_t, z_{t+1}) = (π(z_T) / π(z_0)) * ∏_{t < T} K(z_{t+1}, z_t)`. -/
theorem pathProd_revKernel_eq {S : Type} [Fintype S] (K : S → RatDist S) (π : RatDist S)
    (hπ_pos : ∀ x : S, 0 < π.p x) (hstat : IsStationary K π) :
    ∀ (T : Nat) (z : Fin (T + 1) → S),
      pathProd (revKernel K π hπ_pos hstat) T z =
        (π.p (z (Fin.last T)) / π.p (z 0)) * bwdPathProd K T z
  | 0, z => by
      simp [pathProd, bwdPathProd, div_self (ne_of_gt (hπ_pos (z 0)))]
  | T + 1, z => by
      rw [pathProd_succ, bwdPathProd_succ]
      have ih := pathProd_revKernel_eq K π hπ_pos hstat T (fun i => z i.castSucc)
      have h0 : ((0 : Fin (T + 1)).castSucc : Fin (T + 2)) = 0 := rfl
      rw [ih, h0]
      simp only [revKernel_apply]
      have hne : π.p (z (Fin.last T).castSucc) ≠ 0 := ne_of_gt (hπ_pos _)
      field_simp [hne, ne_of_gt (hπ_pos (z 0))]

/-- Exact endpoint marginal of `pathProd M T z` conditioned on `z 0 = z₀` equals
`(markovRun M T (diracDist z₀)).p z_end`. -/
theorem sum_pathProd_end_eq_markovRun {S : Type} [Fintype S] [DecidableEq S]
    (M : S → RatDist S) :
    ∀ (T : Nat) (z₀ z_end : S),
      ∑ z : Fin (T + 1) → S,
        (if z 0 = z₀ ∧ z (Fin.last T) = z_end then pathProd M T z else 0) =
          (markovRun M T (diracDist z₀)).p z_end
  | 0, z₀, z_end => by
      have hcard : ∀ g : (Fin 1 → S) → ℚ,
          ∑ z : Fin 1 → S, g z = ∑ s : S, g (fun _ => s) := fun g => by
        let e : S ≃ (Fin 1 → S) :=
          { toFun := fun s _ => s
            invFun := fun f => f 0
            left_inv := fun _ => rfl
            right_inv := fun f => by funext i; fin_cases i; rfl }
        exact (Equiv.sum_comp e g).symm
      rw [hcard]
      simp only [pathProd, Fin.prod_univ_zero, markovRun, diracDist]
      by_cases h : z₀ = z_end
      · subst h; simp [Finset.sum_ite_eq']
      · have hne : ∀ x : S, ¬ (x = z₀ ∧ x = z_end) := fun x hx => h (hx.1.symm.trans hx.2)
        simp [hne, Ne.symm h]
  | T + 1, z₀, z_end => by
      rw [← Equiv.sum_comp (pathSuccEquiv S T).symm, Fintype.sum_prod_type]
      have hterm : ∀ (z_pre : Fin (T + 1) → S) (s : S),
          (if (pathSuccEquiv S T).symm (z_pre, s) 0 = z₀ ∧
              (pathSuccEquiv S T).symm (z_pre, s) (Fin.last (T + 1)) = z_end
           then pathProd M (T + 1) ((pathSuccEquiv S T).symm (z_pre, s))
           else 0) =
            (if s = z_end then
              (if z_pre 0 = z₀ then pathProd M T z_pre * (M (z_pre (Fin.last T))).p z_end
               else 0)
             else 0) := fun z_pre s => by
        have hp := (pathSuccEquiv S T).apply_symm_apply (z_pre, s)
        have h1 : (fun i => (pathSuccEquiv S T).symm (z_pre, s) i.castSucc) = z_pre :=
          congrArg Prod.fst hp
        have h2 : (pathSuccEquiv S T).symm (z_pre, s) (Fin.last (T + 1)) = s :=
          congrArg Prod.snd hp
        have h0 : (pathSuccEquiv S T).symm (z_pre, s) 0 = z_pre 0 := by
          have hz : (0 : Fin (T + 2)) = (0 : Fin (T + 1)).castSucc := rfl
          rw [hz, congrFun h1 0]
        have hl : (pathSuccEquiv S T).symm (z_pre, s) (Fin.last T).castSucc = z_pre (Fin.last T) :=
          congrFun h1 (Fin.last T)
        rw [pathProd_succ, h1, h2, h0, hl]
        by_cases hsz : s = z_end
        · subst hsz; by_cases hz0 : z_pre 0 = z₀ <;> simp [hz0]
        · simp [hsz]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      have hs : ∑ s : S, ∑ z_pre : Fin (T + 1) → S,
          (if s = z_end then
            (if z_pre 0 = z₀ then pathProd M T z_pre * (M (z_pre (Fin.last T))).p z_end else 0)
           else 0) =
          ∑ z_pre : Fin (T + 1) → S,
            if z_pre 0 = z₀ then pathProd M T z_pre * (M (z_pre (Fin.last T))).p z_end else 0 := by
        have hsin : ∀ z_pre : Fin (T + 1) → S,
            (∑ s : S, if s = z_end then
              (if z_pre 0 = z₀ then pathProd M T z_pre * (M (z_pre (Fin.last T))).p z_end else 0)
             else 0) =
            (if z_pre 0 = z₀ then pathProd M T z_pre * (M (z_pre (Fin.last T))).p z_end else 0) :=
          fun z_pre => by simp [Finset.sum_ite_eq']
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun z_pre _ => hsin z_pre
      rw [hs]
      have hgroup :
          (∑ z_pre : Fin (T + 1) → S,
            if z_pre 0 = z₀ then pathProd M T z_pre * (M (z_pre (Fin.last T))).p z_end else 0) =
            ∑ w : S,
              (∑ z_pre : Fin (T + 1) → S,
                if z_pre 0 = z₀ ∧ z_pre (Fin.last T) = w then pathProd M T z_pre else 0) *
                (M w).p z_end := by
        have hsplit : ∀ z_pre : Fin (T + 1) → S,
            (if z_pre 0 = z₀ then pathProd M T z_pre * (M (z_pre (Fin.last T))).p z_end else 0) =
              ∑ w : S,
                (if z_pre 0 = z₀ ∧ z_pre (Fin.last T) = w then
                  pathProd M T z_pre * (M w).p z_end
                 else 0) := fun z_pre => by
          by_cases hz0 : z_pre 0 = z₀
          · simp only [hz0, true_and, ↓reduceIte]
            have hite : ∀ w : S,
                (if z_pre (Fin.last T) = w then pathProd M T z_pre * (M w).p z_end else 0) =
                  if w = z_pre (Fin.last T) then pathProd M T z_pre * (M w).p z_end else 0 :=
              fun w => by
                by_cases hw : w = z_pre (Fin.last T)
                · simp [hw]
                · simp [hw, Ne.symm hw]
            simp_rw [hite]
            simp
          · simp [hz0]
        simp_rw [hsplit]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun z_pre _ => by split_ifs <;> ring
      rw [hgroup]
      change _ = (markovStep M (markovRun M T (diracDist z₀))).p z_end
      rw [markovStep_apply]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [sum_pathProd_end_eq_markovRun M T z₀ w]

/-- Total path mass starting at `z₀` equals `1`. -/
theorem sum_pathProd_eq_one {S : Type} [Fintype S] [DecidableEq S]
    (M : S → RatDist S) (T : Nat) (z₀ : S) :
    ∑ z : Fin (T + 1) → S, (if z 0 = z₀ then pathProd M T z else 0) = 1 := by
  have h1 : ∀ z : Fin (T + 1) → S,
      (if z 0 = z₀ then pathProd M T z else 0) =
        ∑ w : S, if z 0 = z₀ ∧ z (Fin.last T) = w then pathProd M T z else 0 := fun z => by
    by_cases hz0 : z 0 = z₀
    · simp only [hz0, true_and, ↓reduceIte]
      have hite : ∀ w : S,
          (if z (Fin.last T) = w then pathProd M T z else 0) =
            if w = z (Fin.last T) then pathProd M T z else 0 :=
        fun w => by
          by_cases hw : w = z (Fin.last T)
          · simp [hw]
          · simp [hw, Ne.symm hw]
      simp_rw [hite]
      simp
    · simp [hz0]
  simp_rw [h1]
  rw [Finset.sum_comm]
  simp_rw [sum_pathProd_end_eq_markovRun]
  exact (markovRun M T (diracDist z₀)).sum_one

/-- `T`-step transition law of `revKernel K π`:
`P̃^T(z₀, z) = (π(z) / π(z₀)) · K^T(z, z₀)`. -/
theorem markovRun_revKernel_apply {S : Type} [Fintype S] [DecidableEq S]
    (K : S → RatDist S) (π : RatDist S) (hπ_pos : ∀ x : S, 0 < π.p x)
    (hstat : IsStationary K π) :
    ∀ (T : Nat) (z₀ z : S),
      (markovRun (revKernel K π hπ_pos hstat) T (diracDist z₀)).p z =
        (π.p z / π.p z₀) * (markovRun K T (diracDist z)).p z₀
  | 0, z₀, z => by
      simp only [markovRun, diracDist]
      by_cases h : z = z₀
      · subst h; simp [div_self (ne_of_gt (hπ_pos z))]
      · simp [h, Ne.symm h]
  | T + 1, z₀, z => by
      rw [markovRun_succ_left, markovStep_diracDist]
      have hmix : revKernel K π hπ_pos hstat z₀ =
          mixDist (revKernel K π hπ_pos hstat z₀) diracDist := by
        ext w
        simp only [mixDist_apply, diracDist]
        have h : ∀ a : S,
            (revKernel K π hπ_pos hstat z₀).p a * (if w = a then (1 : ℚ) else 0) =
              if w = a then (revKernel K π hπ_pos hstat z₀).p a else 0 :=
          fun a => by by_cases ha : w = a <;> simp [ha]
        simp_rw [h]
        exact (Fintype.sum_ite_eq w (fun a => (revKernel K π hπ_pos hstat z₀).p a)).symm
      rw [hmix, markovRun_mixDist, mixDist_apply]
      have ih : ∀ a : S,
          (revKernel K π hπ_pos hstat z₀).p a *
              (markovRun (revKernel K π hπ_pos hstat) T (diracDist a)).p z =
            (π.p z / π.p z₀) * ((markovRun K T (diracDist z)).p a * (K a).p z₀) := fun a => by
        rw [markovRun_revKernel_apply K π hπ_pos hstat T a z, revKernel_apply]
        field_simp [ne_of_gt (hπ_pos z₀), ne_of_gt (hπ_pos a)]
      simp_rw [ih, ← Finset.mul_sum]
      simp only [markovRun, markovStep_apply]

end TimeReversalKernel

/-! ## Section 2: Fill '98 Conditional Imputation & Exact Zero-Bias Theorem -/

section FillInterruptibleSampling

/-- Conditional distribution over step innovations `u : U` given state transition `x ↦ y`
under random-map coupling `C`: `Pr[U = u | f(x, u) = y] = μ(u) / K(x, y)`. -/
def condInnov {S U : Type} [Fintype S] [DecidableEq S] [Fintype U] [DecidableEq U]
    (C : RandomMapChain S U) (x y : S) : RatDist U where
  p u :=
    if (C.inducedKernel x).p y = 0 then C.μ.p u
    else if C.f x u = y then C.μ.p u / (C.inducedKernel x).p y
    else 0
  nonneg u := by
    split_ifs
    · exact C.μ.nonneg u
    · exact div_nonneg (C.μ.nonneg u) ((C.inducedKernel x).nonneg y)
    · exact le_rfl
  sum_one := by
    by_cases h : (C.inducedKernel x).p y = 0
    · simp only [h, ↓reduceIte, C.μ.sum_one]
    · simp only [h, ↓reduceIte]
      have hite : ∀ u : U,
          (if C.f x u = y then C.μ.p u / (C.inducedKernel x).p y else 0) =
            (if C.f x u = y then C.μ.p u else 0) / (C.inducedKernel x).p y :=
        fun u => by split_ifs <;> simp
      simp_rw [hite, ← Finset.sum_div]
      change (C.inducedKernel x).p y / (C.inducedKernel x).p y = 1
      exact div_self h

/-- Exact Bayes imputation cancellation identity:
`K(x, y) · Pr[U = u | x ↦ y] = μ(u) · 1_{f(x, u) = y}`. -/
theorem inducedKernel_mul_condInnov {S U : Type} [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U] (C : RandomMapChain S U) (x y : S) (u : U) :
    (C.inducedKernel x).p y * (condInnov C x y).p u =
      if C.f x u = y then C.μ.p u else 0 := by
  unfold condInnov
  dsimp only
  by_cases h0 : (C.inducedKernel x).p y = 0
  · simp only [h0, ↓reduceIte, zero_mul]
    by_cases hfx : C.f x u = y
    · simp only [hfx, ↓reduceIte]
      have hsum0 : (∑ v : U, if C.f x v = y then C.μ.p v else 0) = 0 := h0
      have hle : (if C.f x u = y then C.μ.p u else 0) ≤
          ∑ v : U, if C.f x v = y then C.μ.p v else 0 :=
        Finset.single_le_sum (f := fun v : U => if C.f x v = y then C.μ.p v else 0)
          (fun v _ => by by_cases hv : C.f x v = y <;> simp [hv, C.μ.nonneg v])
          (Finset.mem_univ u)
      have hge := C.μ.nonneg u
      simp only [hfx, ↓reduceIte] at hle
      linarith
    · simp [hfx]
  · simp only [h0, ↓reduceIte]
    by_cases hfx : C.f x u = y
    · simp only [hfx, ↓reduceIte, mul_div_cancel₀ _ h0]
    · simp [hfx]

/-- Deterministic backward orbit `z : Fin (T + 1) → S` starting at `z (Fin.last T) = z_end`
and following innovations `u : Fin T → U` down to `z 0 = bwdEval f T u z_end`. -/
def orbitPath {S U : Type} (f : S → U → S) :
    ∀ T : Nat, (Fin T → U) → S → Fin (T + 1) → S
  | 0, _, z_end, _ => z_end
  | T + 1, u, z_end, i =>
      if h : i.val ≤ T then
        orbitPath f T (fun j => u j.castSucc) (f z_end (u (Fin.last T))) ⟨i.val, Nat.lt_succ_of_le h⟩
      else
        z_end

/-- `orbitPath` terminates at `z_end` at index `Fin.last T`. -/
theorem orbitPath_last {S U : Type} (f : S → U → S) :
    ∀ (T : Nat) (u : Fin T → U) (z_end : S), orbitPath f T u z_end (Fin.last T) = z_end
  | 0, _, _ => rfl
  | T + 1, u, z_end => by
      simp [orbitPath]

/-- `orbitPath` evaluates to `bwdEval f T u z_end` at index `0`. -/
theorem orbitPath_zero {S U : Type} (f : S → U → S) :
    ∀ (T : Nat) (u : Fin T → U) (z_end : S),
      orbitPath f T u z_end 0 = bwdEval f T u z_end
  | 0, _, _ => rfl
  | T + 1, u, z_end => by
      have h : (0 : Fin (T + 2)).val ≤ T := Nat.zero_le T
      simp only [orbitPath, h, ↓reduceDIte, bwdEval]
      exact orbitPath_zero f T (fun j => u j.castSucc) (f z_end (u (Fin.last T)))

/-- `orbitPath` satisfies every single-step transition `f (z t.succ) (u t) = z t.castSucc`. -/
theorem orbitPath_step {S U : Type} (f : S → U → S) :
    ∀ (T : Nat) (u : Fin T → U) (z_end : S) (t : Fin T),
      f (orbitPath f T u z_end t.succ) (u t) = orbitPath f T u z_end t.castSucc
  | 0, _, _, t => Fin.elim0 t
  | T + 1, u, z_end, t => by
      have hcast : (t.castSucc : Fin (T + 2)).val ≤ T := Nat.le_of_lt_succ t.isLt
      by_cases hlt : t.val < T
      · have hsucc : t.succ.val ≤ T := hlt
        simp only [orbitPath, hcast, hsucc, ↓reduceDIte]
        have hs := orbitPath_step f T (fun j => u j.castSucc) (f z_end (u (Fin.last T))) ⟨t.val, hlt⟩
        have h1 : (⟨t.val, hlt⟩ : Fin T).succ = ⟨t.succ.val, Nat.lt_succ_of_le hsucc⟩ := by
          apply Fin.ext; simp
        have h2 : (⟨t.val, hlt⟩ : Fin T).castSucc = ⟨t.castSucc.val, Nat.lt_succ_of_le hcast⟩ := by
          apply Fin.ext; simp
        have hu : (⟨t.val, hlt⟩ : Fin T).castSucc = t := Fin.ext rfl
        rw [h1] at hs
        conv at hs => lhs; arg 2; rw [hu]
        rw [h2] at hs
        exact hs
      · have htis := t.isLt
        have ht_eq : t = Fin.last T := Fin.ext (by simp [Fin.val_last]; omega)
        subst ht_eq
        have hsucc : ¬ (Fin.last T).succ.val ≤ T := by simp
        simp only [orbitPath, hcast, hsucc, ↓reduceDIte]
        have hl : (⟨(Fin.last T).castSucc.val, Nat.lt_succ_of_le hcast⟩ : Fin (T + 1)) =
            Fin.last T := by apply Fin.ext; simp
        rw [hl, orbitPath_last]

/-- Any trajectory `z` terminating at `z_end` and consistent with innovations `u` equals
`orbitPath f T u z_end` uniquely. -/
theorem orbitPath_unique {S U : Type} (f : S → U → S) :
    ∀ (T : Nat) (u : Fin T → U) (z_end : S) (z : Fin (T + 1) → S),
      z (Fin.last T) = z_end →
      (∀ t : Fin T, f (z t.succ) (u t) = z t.castSucc) →
      z = orbitPath f T u z_end
  | 0, _, z_end, z, hlast, _ => by
      funext i; fin_cases i; exact hlast
  | T + 1, u, z_end, z, hlast, hstep => by
      have hlast_pre : z (Fin.last T).castSucc = f z_end (u (Fin.last T)) := by
        have hs := hstep (Fin.last T)
        have hls : (Fin.last T).succ = Fin.last (T + 1) := by apply Fin.ext; simp
        rw [hls, hlast] at hs
        exact hs.symm
      have ih := orbitPath_unique f T (fun j => u j.castSucc) (f z_end (u (Fin.last T)))
        (fun i => z i.castSucc) hlast_pre (fun t => by
          have hs := hstep t.castSucc
          have h1 : (t.succ : Fin (T + 1)).castSucc = (t.castSucc : Fin (T + 1)).succ := by
            apply Fin.ext; simp
          rw [← h1] at hs
          exact hs)
      funext i
      by_cases hi : i.val ≤ T
      · simp only [orbitPath, hi, ↓reduceDIte]
        have heq := congrFun ih ⟨i.val, Nat.lt_succ_of_le hi⟩
        simpa using heq
      · have his := i.isLt
        have hlasti : i = Fin.last (T + 1) := Fin.ext (by simp [Fin.val_last]; omega)
        subst hlasti
        simp [orbitPath, hlast]

/-- Full joint probability distribution of Fill's time-reversed interruptible sampler at horizon
`T` started from root `z₀` on `(Fin (T + 1) → S) × (Fin T → U)`. -/
def fillJointDist {S U : Type} [Fintype S] [DecidableEq S] [Fintype U] [DecidableEq U]
    (C : RandomMapChain S U) (π : RatDist S) (hπ_pos : ∀ x : S, 0 < π.p x)
    (hstat : IsStationary C.inducedKernel π) (T : Nat) (z₀ : S) :
    RatDist ((Fin (T + 1) → S) × (Fin T → U)) where
  p zu :=
    (if zu.1 0 = z₀ then pathProd (revKernel C.inducedKernel π hπ_pos hstat) T zu.1 else 0) *
      ∏ t : Fin T, (condInnov C (zu.1 t.succ) (zu.1 t.castSucc)).p (zu.2 t)
  nonneg zu := by
    refine mul_nonneg ?_ (Finset.prod_nonneg fun t _ => (condInnov _ _ _).nonneg _)
    split_ifs
    · exact pathProd_nonneg _ _ _
    · exact le_rfl
  sum_one := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ z : Fin (T + 1) → S,
        (∑ u : Fin T → U,
          (if z 0 = z₀ then pathProd (revKernel C.inducedKernel π hπ_pos hstat) T z else 0) *
            ∏ t : Fin T, (condInnov C (z t.succ) (z t.castSucc)).p (u t)) =
          if z 0 = z₀ then pathProd (revKernel C.inducedKernel π hπ_pos hstat) T z else 0 := by
      intro z
      rw [← Finset.mul_sum]
      have hprod : ∑ u : Fin T → U,
          ∏ t : Fin T, (condInnov C (z t.succ) (z t.castSucc)).p (u t) = 1 := by
        rw [← Fintype.prod_sum (fun (t : Fin T) (u : U) =>
          (condInnov C (z t.succ) (z t.castSucc)).p u)]
        exact Finset.prod_eq_one fun t _ => (condInnov _ _ _).sum_one
      rw [hprod, mul_one]
    simp_rw [hinner]
    exact sum_pathProd_eq_one (revKernel C.inducedKernel π hπ_pos hstat) T z₀

/-- Fill's exact coalescence acceptance test anchored at root `z₀`: every state maps to `z₀`
under `bwdEval C.f T u`, and `z 0 = z₀`. -/
def fillAccept {S U : Type} [Fintype S] [DecidableEq S] [Fintype U] [DecidableEq U]
    (C : RandomMapChain S U) (T : Nat) (z₀ : S)
    (zu : (Fin (T + 1) → S) × (Fin T → U)) : Bool :=
  decide (zu.1 0 = z₀ ∧ ∀ x : S, bwdEval C.f T zu.2 x = z₀)

/-- Simplification of `(fillJointDist ...).p (z, u)` via the telescoping reversal identity. -/
private theorem fillJointDist_apply_eq {S U : Type} [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U] (C : RandomMapChain S U) (π : RatDist S)
    (hπ_pos : ∀ x : S, 0 < π.p x) (hstat : IsStationary C.inducedKernel π)
    (T : Nat) (z₀ : S) (z : Fin (T + 1) → S) (u : Fin T → U) :
    (fillJointDist C π hπ_pos hstat T z₀).p (z, u) =
      if z 0 = z₀ ∧ ∀ t : Fin T, C.f (z t.succ) (u t) = z t.castSucc then
        (π.p (z (Fin.last T)) / π.p z₀) * (iidDist C.μ T).p u
      else 0 := by
  simp only [fillJointDist]
  by_cases hz0 : z 0 = z₀
  · simp only [hz0, ↓reduceIte, true_and]
    rw [pathProd_revKernel_eq C.inducedKernel π hπ_pos hstat T z, hz0]
    have hmul :
        ((π.p (z (Fin.last T)) / π.p z₀) * bwdPathProd C.inducedKernel T z) *
          (∏ t : Fin T, (condInnov C (z t.succ) (z t.castSucc)).p (u t)) =
          (π.p (z (Fin.last T)) / π.p z₀) *
            ∏ t : Fin T,
              ((C.inducedKernel (z t.succ)).p (z t.castSucc) *
                (condInnov C (z t.succ) (z t.castSucc)).p (u t)) := by
      unfold bwdPathProd
      rw [mul_assoc, ← Finset.prod_mul_distrib]
    rw [hmul]
    simp_rw [inducedKernel_mul_condInnov]
    by_cases hst : ∀ t : Fin T, C.f (z t.succ) (u t) = z t.castSucc
    · simp [hst, iidDist]
    · simp only [hst, ↓reduceIte]
      push Not at hst
      obtain ⟨t₀, ht₀⟩ := hst
      have hp0 : (∏ t : Fin T, if C.f (z t.succ) (u t) = z t.castSucc then C.μ.p (u t) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ t₀) (by simp [ht₀])
      rw [hp0, mul_zero]
  · simp [hz0]

/-- **Fill's Joint Acceptance Formula (`fill98_joint_accept_eq`):**
`Pr_Fill[Z_T = z ∧ Accept] = (π(z) / π(z₀)) · Pr_{u ~ μ^T}[∀ x, bwdEval C.f T u x = z₀]`. -/
theorem fill98_joint_accept_eq {S U : Type} [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U] (C : RandomMapChain S U) (π : RatDist S)
    (hπ_pos : ∀ x : S, 0 < π.p x) (hstat : IsStationary C.inducedKernel π)
    (T : Nat) (z₀ z_end : S) :
    probEvent (fillJointDist C π hπ_pos hstat T z₀)
        (fun zu => decide (zu.1 (Fin.last T) = z_end) && fillAccept C T z₀ zu) =
      (π.p z_end / π.p z₀) *
        probEvent (iidDist C.μ T) (fun u => decide (∀ x : S, bwdEval C.f T u x = z₀)) := by
  unfold probEvent fillAccept
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hinner : ∀ u : Fin T → U,
      (∑ z : Fin (T + 1) → S,
        if (decide (z (Fin.last T) = z_end) &&
            decide (z 0 = z₀ ∧ ∀ x : S, bwdEval C.f T u x = z₀)) = true
        then (fillJointDist C π hπ_pos hstat T z₀).p (z, u) else 0) =
        if decide (∀ x : S, bwdEval C.f T u x = z₀) = true then
          (π.p z_end / π.p z₀) * (iidDist C.μ T).p u
        else 0 := fun u => by
    by_cases hu : ∀ x : S, bwdEval C.f T u x = z₀
    · have hdec : decide (∀ x : S, bwdEval C.f T u x = z₀) = true := decide_eq_true hu
      simp only [hdec, ↓reduceIte]
      have hterm : ∀ z : Fin (T + 1) → S,
          (if (decide (z (Fin.last T) = z_end) && decide (z 0 = z₀ ∧ ∀ x, bwdEval C.f T u x = z₀)) =
              true
           then (fillJointDist C π hπ_pos hstat T z₀).p (z, u) else 0) =
            if z = orbitPath C.f T u z_end then (π.p z_end / π.p z₀) * (iidDist C.μ T).p u else 0 :=
        fun z => by
          rw [fillJointDist_apply_eq]
          by_cases hzeq : z = orbitPath C.f T u z_end
          · subst hzeq
            have h0 : orbitPath C.f T u z_end 0 = z₀ := by
              rw [orbitPath_zero]; exact hu z_end
            have hl : orbitPath C.f T u z_end (Fin.last T) = z_end :=
              orbitPath_last C.f T u z_end
            have hs : ∀ t : Fin T, C.f (orbitPath C.f T u z_end t.succ) (u t) =
                orbitPath C.f T u z_end t.castSucc := orbitPath_step _ _ _ _
            simp [h0, hl, hs, hu]
          · simp only [hzeq, ↓reduceIte]
            split_ifs with hc1 hc2
            · have hlast : z (Fin.last T) = z_end := by
                have := (Bool.and_eq_true_iff.mp hc1).1
                exact of_decide_eq_true this
              exfalso
              exact hzeq (orbitPath_unique C.f T u z_end z hlast hc2.2)
            · rfl
            · rfl
      simp_rw [hterm]
      simp
    · have hdec : decide (∀ x : S, bwdEval C.f T u x = z₀) = false := decide_eq_false hu
      simp only [hdec, Bool.false_eq_true, ↓reduceIte]
      refine Finset.sum_eq_zero fun z _ => ?_
      have hcond : decide (z 0 = z₀ ∧ ∀ x : S, bwdEval C.f T u x = z₀) = false :=
        decide_eq_false fun h => hu h.2
      simp [hcond]
  simp_rw [hinner]
  have hpull :
      ∑ u : Fin T → U,
        (if decide (∀ x : S, bwdEval C.f T u x = z₀) = true then
          (π.p z_end / π.p z₀) * (iidDist C.μ T).p u
         else 0) =
        (π.p z_end / π.p z₀) *
          ∑ u : Fin T → U,
            if decide (∀ x : S, bwdEval C.f T u x = z₀) = true then (iidDist C.μ T).p u else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => by
      by_cases h : decide (∀ x : S, bwdEval C.f T u x = z₀) = true <;> simp [h]
  exact hpull

/-- **Exact Acceptance Probability (`fill98_accept_prob_eq`):**
`Pr_Fill[Accept] = Pr_{u ~ μ^T}[∀ x, bwdEval C.f T u x = z₀] / π(z₀)`. -/
theorem fill98_accept_prob_eq {S U : Type} [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U] (C : RandomMapChain S U) (π : RatDist S)
    (hπ_pos : ∀ x : S, 0 < π.p x) (hstat : IsStationary C.inducedKernel π)
    (T : Nat) (z₀ : S) :
    probEvent (fillJointDist C π hπ_pos hstat T z₀) (fillAccept C T z₀) =
      probEvent (iidDist C.μ T) (fun u => decide (∀ x : S, bwdEval C.f T u x = z₀)) / π.p z₀ := by
  have hsum :
      probEvent (fillJointDist C π hπ_pos hstat T z₀) (fillAccept C T z₀) =
        ∑ z_end : S,
          probEvent (fillJointDist C π hπ_pos hstat T z₀)
            (fun zu => decide (zu.1 (Fin.last T) = z_end) && fillAccept C T z₀ zu) := by
    unfold probEvent
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun zu _ => ?_
    by_cases hacc : fillAccept C T z₀ zu = true
    · simp only [hacc, Bool.and_true, ↓reduceIte]
      have hite : ∀ z_end : S,
          (if decide (zu.1 (Fin.last T) = z_end) = true then
            (fillJointDist C π hπ_pos hstat T z₀).p zu else 0) =
            if z_end = zu.1 (Fin.last T) then (fillJointDist C π hπ_pos hstat T z₀).p zu else 0 :=
        fun z_end => by
          by_cases hz : z_end = zu.1 (Fin.last T)
          · simp [hz]
          · simp [hz, Ne.symm hz]
      simp_rw [hite]
      simp
    · have hf : fillAccept C T z₀ zu = false := Bool.eq_false_iff.mpr hacc
      simp [hf]
  rw [hsum]
  simp_rw [fill98_joint_accept_eq, ← Finset.sum_mul]
  have hs : (∑ z_end : S, π.p z_end / π.p z₀) = 1 / π.p z₀ := by
    rw [← Finset.sum_div, π.sum_one]
  rw [hs, one_div, inv_mul_eq_div]

/-- **Bayes-Factor Invariance (`fill98_bayes_factor_invariance`):**
`Pr_Fill[Z_T = z ∧ Accept] = π(z) · Pr_Fill[Accept]` unconditionally at every finite horizon
`T` and every root `z₀`. -/
theorem fill98_bayes_factor_invariance {S U : Type} [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U] (C : RandomMapChain S U) (π : RatDist S)
    (hπ_pos : ∀ x : S, 0 < π.p x) (hstat : IsStationary C.inducedKernel π)
    (T : Nat) (z₀ z : S) :
    probEvent (fillJointDist C π hπ_pos hstat T z₀)
        (fun zu => decide (zu.1 (Fin.last T) = z) && fillAccept C T z₀ zu) =
      π.p z * probEvent (fillJointDist C π hπ_pos hstat T z₀) (fillAccept C T z₀) := by
  rw [fill98_joint_accept_eq, fill98_accept_prob_eq]
  field_simp [ne_of_gt (hπ_pos z₀)]

/-- Conditional output distribution `Z_T | Accept` of Fill's algorithm at horizon `T` and root
`z₀`, defined whenever acceptance has positive probability. -/
def fillCondDist {S U : Type} [Fintype S] [DecidableEq S] [Fintype U] [DecidableEq U]
    (C : RandomMapChain S U) (π : RatDist S) (hπ_pos : ∀ x : S, 0 < π.p x)
    (hstat : IsStationary C.inducedKernel π) (T : Nat) (z₀ : S)
    (hacc : 0 < probEvent (fillJointDist C π hπ_pos hstat T z₀) (fillAccept C T z₀)) :
    RatDist S where
  p z :=
    probEvent (fillJointDist C π hπ_pos hstat T z₀)
        (fun zu => decide (zu.1 (Fin.last T) = z) && fillAccept C T z₀ zu) /
      probEvent (fillJointDist C π hπ_pos hstat T z₀) (fillAccept C T z₀)
  nonneg z := div_nonneg (probEvent_nonneg _ _) (le_of_lt hacc)
  sum_one := by
    rw [← Finset.sum_div]
    have hsum :
        ∑ z : S,
          probEvent (fillJointDist C π hπ_pos hstat T z₀)
            (fun zu => decide (zu.1 (Fin.last T) = z) && fillAccept C T z₀ zu) =
          probEvent (fillJointDist C π hπ_pos hstat T z₀) (fillAccept C T z₀) := by
      simp_rw [fill98_bayes_factor_invariance]
      rw [← Finset.sum_mul, π.sum_one, one_mul]
    rw [hsum]
    exact div_self (ne_of_gt hacc)

/-- **Fill '98 Exact Zero-Bias Theorem (`fill98_zero_bias`):**
For EVERY horizon `T` and EVERY root `z₀` with positive acceptance probability, Fill's accepted
output distribution equals `π` identically (`tvDist = 0`), eliminating Propp–Wilson patience bias. -/
theorem fill98_zero_bias {S U : Type} [Fintype S] [DecidableEq S] [Fintype U] [DecidableEq U]
    (C : RandomMapChain S U) (π : RatDist S) (hπ_pos : ∀ x : S, 0 < π.p x)
    (hstat : IsStationary C.inducedKernel π) (T : Nat) (z₀ : S)
    (hacc : 0 < probEvent (fillJointDist C π hπ_pos hstat T z₀) (fillAccept C T z₀)) :
    fillCondDist C π hπ_pos hstat T z₀ hacc = π ∧
    tvDist (fillCondDist C π hπ_pos hstat T z₀ hacc) π = 0 := by
  have heq : fillCondDist C π hπ_pos hstat T z₀ hacc = π := by
    ext z
    simp only [fillCondDist]
    rw [fill98_bayes_factor_invariance, mul_div_cancel_right₀ _ (ne_of_gt hacc)]
  exact ⟨heq, by rw [heq, tvDist_self]⟩

/-- **Interruptible Abort Unbiasedness (`fill98_interruptible_abort_unbiased`):**
Even under a finite patience/abort horizon `T` (aborting whenever `fillAccept = false`),
the Bayes likelihood factor `Pr[Z_T = z ∧ Accept] / π(z)` is strictly constant across all `z : S`
and the conditional output has zero TV bias for every valid root `z₀`. -/
theorem fill98_interruptible_abort_unbiased {S U : Type} [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U] (C : RandomMapChain S U) (π : RatDist S)
    (hπ_pos : ∀ x : S, 0 < π.p x) (hstat : IsStationary C.inducedKernel π)
    (T : Nat) (z₀ : S)
    (hacc : 0 < probEvent (fillJointDist C π hπ_pos hstat T z₀) (fillAccept C T z₀)) :
    (∀ z₁ z₂ : S,
      probEvent (fillJointDist C π hπ_pos hstat T z₀)
          (fun zu => decide (zu.1 (Fin.last T) = z₁) && fillAccept C T z₀ zu) / π.p z₁ =
        probEvent (fillJointDist C π hπ_pos hstat T z₀)
          (fun zu => decide (zu.1 (Fin.last T) = z₂) && fillAccept C T z₀ zu) / π.p z₂) ∧
    tvDist (fillCondDist C π hπ_pos hstat T z₀ hacc) π = 0 := by
  refine ⟨fun z₁ z₂ => ?_, (fill98_zero_bias C π hπ_pos hstat T z₀ hacc).2⟩
  rw [fill98_bayes_factor_invariance, fill98_bayes_factor_invariance]
  rw [mul_div_cancel_left₀ _ (ne_of_gt (hπ_pos z₁)), mul_div_cancel_left₀ _ (ne_of_gt (hπ_pos z₂))]

/-- **Exact `z₀ ∈ {0, 1, 2}` Zero-Bias Witness on `patienceChain` (`T = 2`):**
On the exact chain where Propp–Wilson `T = 2` abort incurs `tvDist = 5/24`, Fill's algorithm at
`T = 2` accepts with probabilities `2/3` (`z₀ = 0`), `2/9` (`z₀ = 1`), and `2/3` (`z₀ = 2`),
achieving exact `tvDist = 0` across ALL three roots `z₀ ∈ {0, 1, 2}`. -/
theorem patienceChain_fill98_zero_bias_all_roots :
    (probEvent (fillJointDist patienceChain patiencePi patiencePi_pos patienceChain_stationary 2 0)
        (fillAccept patienceChain 2 0) = 2 / 3) ∧
    (probEvent (fillJointDist patienceChain patiencePi patiencePi_pos patienceChain_stationary 2 1)
        (fillAccept patienceChain 2 1) = 2 / 9) ∧
    (probEvent (fillJointDist patienceChain patiencePi patiencePi_pos patienceChain_stationary 2 2)
        (fillAccept patienceChain 2 2) = 2 / 3) ∧
    (∀ z₀ : Fin 3,
      ∃ hacc : 0 < probEvent
          (fillJointDist patienceChain patiencePi patiencePi_pos patienceChain_stationary 2 z₀)
          (fillAccept patienceChain 2 z₀),
        tvDist (fillCondDist patienceChain patiencePi patiencePi_pos patienceChain_stationary 2 z₀
          hacc) patiencePi = 0) := by
  have hsum : ∀ g : (Fin 2 → Fin 3) → ℚ,
      ∑ us : Fin 2 → Fin 3, g us =
        ∑ a : Fin 3, ∑ b : Fin 3, g (fun i => if i = 0 then a else b) := fun g => by
    let e : (Fin 3 × Fin 3) ≃ (Fin 2 → Fin 3) :=
      { toFun := fun p i => if i = 0 then p.1 else p.2
        invFun := fun f => (f 0, f 1)
        left_inv := fun ⟨a, b⟩ => rfl
        right_inv := fun f => by funext i; fin_cases i <;> rfl }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    rfl
  have h0 :
      probEvent (fillJointDist patienceChain patiencePi patiencePi_pos patienceChain_stationary 2 0)
        (fillAccept patienceChain 2 0) = 2 / 3 := by
    rw [fill98_accept_prob_eq]
    unfold probEvent
    rw [hsum]
    simp only [Fin.sum_univ_three, iidDist_apply, Fin.prod_univ_two, patienceChain, patienceMu,
      patiencePi]
    have c00 : (∀ x : Fin 3, bwdEval patienceStep 2 (fun i => if i = 0 then (0 : Fin 3) else 0) x = 0) := by decide
    have c01 : ¬ (∀ x : Fin 3, bwdEval patienceStep 2 (fun i => if i = 0 then (0 : Fin 3) else 1) x = 0) := by decide
    have c02 : ¬ (∀ x : Fin 3, bwdEval patienceStep 2 (fun i => if i = 0 then (0 : Fin 3) else 2) x = 0) := by decide
    have c10 : ¬ (∀ x : Fin 3, bwdEval patienceStep 2 (fun i => if i = 0 then (1 : Fin 3) else 0) x = 0) := by decide
    have c11 : ¬ (∀ x : Fin 3, bwdEval patienceStep 2 (fun i => if i = 0 then (1 : Fin 3) else 1) x = 0) := by decide
    have c12 : ¬ (∀ x : Fin 3, bwdEval patienceStep 2 (fun i => if i = 0 then (1 : Fin 3) else 2) x = 0) := by decide
    have c20 : ¬ (∀ x : Fin 3, bwdEval patienceStep 2 (fun i => if i = 0 then (2 : Fin 3) else 0) x = 0) := by decide
    have c21 : ¬ (∀ x : Fin 3, bwdEval patienceStep 2 (fun i => if i = 0 then (2 : Fin 3) else 1) x = 0) := by decide
    have c22 : ¬ (∀ x : Fin 3, bwdEval patienceStep 2 (fun i => if i = 0 then (2 : Fin 3) else 2) x = 0) := by decide
    simp only [c00, c01, c02, c10, c11, c12, c20, c21, c22, decide_false,
      Bool.false_eq_true, ↓reduceIte]
    norm_num
  have h1 :
      probEvent (fillJointDist patienceChain patiencePi patiencePi_pos patienceChain_stationary 2 1)
        (fillAccept patienceChain 2 1) = 2 / 9 := by
    rw [fill98_accept_prob_eq]
    unfold probEvent
    rw [hsum]
    simp only [Fin.sum_univ_three, iidDist_apply, Fin.prod_univ_two, patienceChain, patienceMu,
      patiencePi]
    have c00 : ¬ (∀ x : Fin 3, bwdEval patienceStep 2 (fun i => if i = 0 then (0 : Fin 3) else 0) x = 1) := by decide
    have c01 : ¬ (∀ x : Fin 3, bwdEval patienceStep 2 (fun i => if i = 0 then (0 : Fin 3) else 1) x = 1) := by decide
    have c02 : ¬ (∀ x : Fin 3, bwdEval patienceStep 2 (fun i => if i = 0 then (0 : Fin 3) else 2) x = 1) := by decide
    have c10 : ¬ (∀ x : Fin 3, bwdEval patienceStep 2 (fun i => if i = 0 then (1 : Fin 3) else 0) x = 1) := by decide
    have c11 : ¬ (∀ x : Fin 3, bwdEval patienceStep 2 (fun i => if i = 0 then (1 : Fin 3) else 1) x = 1) := by decide
    have c12 : ¬ (∀ x : Fin 3, bwdEval patienceStep 2 (fun i => if i = 0 then (1 : Fin 3) else 2) x = 1) := by decide
    have c20 : (∀ x : Fin 3, bwdEval patienceStep 2 (fun i => if i = 0 then (2 : Fin 3) else 0) x = 1) := by decide
    have c21 : ¬ (∀ x : Fin 3, bwdEval patienceStep 2 (fun i => if i = 0 then (2 : Fin 3) else 1) x = 1) := by decide
    have c22 : ¬ (∀ x : Fin 3, bwdEval patienceStep 2 (fun i => if i = 0 then (2 : Fin 3) else 2) x = 1) := by decide
    simp only [c00, c01, c02, c10, c11, c12, c20, c21, c22, decide_false,
      Bool.false_eq_true, ↓reduceIte]
    norm_num
  have h2 :
      probEvent (fillJointDist patienceChain patiencePi patiencePi_pos patienceChain_stationary 2 2)
        (fillAccept patienceChain 2 2) = 2 / 3 := by
    rw [fill98_accept_prob_eq]
    unfold probEvent
    rw [hsum]
    simp only [Fin.sum_univ_three, iidDist_apply, Fin.prod_univ_two, patienceChain, patienceMu,
      patiencePi]
    have c00 : ¬ (∀ x : Fin 3, bwdEval patienceStep 2 (fun i => if i = 0 then (0 : Fin 3) else 0) x = 2) := by decide
    have c01 : ¬ (∀ x : Fin 3, bwdEval patienceStep 2 (fun i => if i = 0 then (0 : Fin 3) else 1) x = 2) := by decide
    have c02 : ¬ (∀ x : Fin 3, bwdEval patienceStep 2 (fun i => if i = 0 then (0 : Fin 3) else 2) x = 2) := by decide
    have c10 : ¬ (∀ x : Fin 3, bwdEval patienceStep 2 (fun i => if i = 0 then (1 : Fin 3) else 0) x = 2) := by decide
    have c11 : (∀ x : Fin 3, bwdEval patienceStep 2 (fun i => if i = 0 then (1 : Fin 3) else 1) x = 2) := by decide
    have c12 : (∀ x : Fin 3, bwdEval patienceStep 2 (fun i => if i = 0 then (1 : Fin 3) else 2) x = 2) := by decide
    have c20 : ¬ (∀ x : Fin 3, bwdEval patienceStep 2 (fun i => if i = 0 then (2 : Fin 3) else 0) x = 2) := by decide
    have c21 : ¬ (∀ x : Fin 3, bwdEval patienceStep 2 (fun i => if i = 0 then (2 : Fin 3) else 1) x = 2) := by decide
    have c22 : ¬ (∀ x : Fin 3, bwdEval patienceStep 2 (fun i => if i = 0 then (2 : Fin 3) else 2) x = 2) := by decide
    simp only [c00, c01, c02, c10, c11, c12, c20, c21, c22, decide_false,
      Bool.false_eq_true, ↓reduceIte]
    norm_num
  refine ⟨h0, h1, h2, fun z₀ => ?_⟩
  have hpos : 0 < probEvent
      (fillJointDist patienceChain patiencePi patiencePi_pos patienceChain_stationary 2 z₀)
      (fillAccept patienceChain 2 z₀) := by
    fin_cases z₀
    · change 0 < probEvent (fillJointDist patienceChain patiencePi patiencePi_pos
          patienceChain_stationary 2 0) (fillAccept patienceChain 2 0)
      rw [h0]; norm_num
    · change 0 < probEvent (fillJointDist patienceChain patiencePi patiencePi_pos
          patienceChain_stationary 2 1) (fillAccept patienceChain 2 1)
      rw [h1]; norm_num
    · change 0 < probEvent (fillJointDist patienceChain patiencePi patiencePi_pos
          patienceChain_stationary 2 2) (fillAccept patienceChain 2 2)
      rw [h2]; norm_num
  exact ⟨hpos, (fill98_zero_bias patienceChain patiencePi patiencePi_pos
    patienceChain_stationary 2 z₀ hpos).2⟩

end FillInterruptibleSampling

/-! ## Section 3: `FMMR '00` Generalized Fill–User / Rejection Equivalence & `Wilson '00` Read-Once Coupling -/

section FMMRAndWilsonReadOnce

/-- **Generalized `FMMR '00` Fill–User Expected Acceptance Identity
(`fmmr00_generalized_fill_user_unbiased`):**
Given ANY root distribution `ν : RatDist S` and ANY randomized user coalescence weight
`w : S → (Fin T → U) → ℚ` (`0 ≤ w z₀ u ≤ 1`) satisfying `w z₀ u > 0 → ∀ x, bwdEval C.f T u x = z₀`
(meaning `w` only accepts coalesced realizations independent of the endpoint `Z_T`), mixing
Fill's sampler over `z₀ ~ ν` yields exact joint acceptance mass proportional to `π(z)`:
`∑ z₀, ν(z₀) · E_Fill(z₀)[1_{Z_T = z} · w z₀ u] = π(z) · ∑ z₀, (ν(z₀) / π(z₀)) · E_{μ^T}[w z₀ u]`. -/
theorem fmmr00_generalized_fill_user_unbiased {S U : Type} [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U] (C : RandomMapChain S U) (π : RatDist S)
    (hπ_pos : ∀ x : S, 0 < π.p x) (hstat : IsStationary C.inducedKernel π)
    (T : Nat) (ν : RatDist S) (w : S → (Fin T → U) → ℚ)
    (hw_supp : ∀ z₀ u, w z₀ u ≠ 0 → ∀ x : S, bwdEval C.f T u x = z₀) (z_end : S) :
    (∑ z₀ : S, ν.p z₀ *
      expect (fillJointDist C π hπ_pos hstat T z₀)
        (fun zu => if zu.1 (Fin.last T) = z_end then w z₀ zu.2 else 0)) =
      π.p z_end * ∑ z₀ : S, (ν.p z₀ / π.p z₀) * expect (iidDist C.μ T) (w z₀) := by
  have hsingle : ∀ z₀ : S,
      expect (fillJointDist C π hπ_pos hstat T z₀)
        (fun zu => if zu.1 (Fin.last T) = z_end then w z₀ zu.2 else 0) =
        (π.p z_end / π.p z₀) * expect (iidDist C.μ T) (w z₀) := by
    intro z₀
    unfold expect
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hinner : ∀ u : Fin T → U,
        (∑ z : Fin (T + 1) → S,
          (fillJointDist C π hπ_pos hstat T z₀).p (z, u) *
            (if z (Fin.last T) = z_end then w z₀ u else 0)) =
          (π.p z_end / π.p z₀) * ((iidDist C.μ T).p u * w z₀ u) := by
      intro u
      by_cases hw0 : w z₀ u = 0
      · simp [hw0]
      · have hu := hw_supp z₀ u hw0
        have hterm : ∀ z : Fin (T + 1) → S,
            (fillJointDist C π hπ_pos hstat T z₀).p (z, u) *
              (if z (Fin.last T) = z_end then w z₀ u else 0) =
              if z = orbitPath C.f T u z_end then
                (π.p z_end / π.p z₀) * ((iidDist C.μ T).p u * w z₀ u)
              else 0 := fun z => by
          rw [fillJointDist_apply_eq]
          by_cases hzeq : z = orbitPath C.f T u z_end
          · subst hzeq
            have h0 : orbitPath C.f T u z_end 0 = z₀ := by rw [orbitPath_zero]; exact hu z_end
            have hl : orbitPath C.f T u z_end (Fin.last T) = z_end :=
              orbitPath_last C.f T u z_end
            have hs : ∀ t : Fin T, C.f (orbitPath C.f T u z_end t.succ) (u t) =
                orbitPath C.f T u z_end t.castSucc := orbitPath_step _ _ _ _
            simp [h0, hl, hs]
            ring
          · simp only [hzeq, ↓reduceIte]
            by_cases h1 : z 0 = z₀ ∧ ∀ t : Fin T, C.f (z t.succ) (u t) = z t.castSucc
            · by_cases h2 : z (Fin.last T) = z_end
              · exfalso; exact hzeq (orbitPath_unique C.f T u z_end z h2 h1.2)
              · simp [h1, h2]
            · simp [h1]
        simp_rw [hterm]
        exact Fintype.sum_ite_eq' (orbitPath C.f T u z_end)
          (fun _ => (π.p z_end / π.p z₀) * ((iidDist C.μ T).p u * w z₀ u))
    simp_rw [hinner, ← Finset.mul_sum]
  simp_rw [hsingle]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z₀ _ => by ring

/-- When the root distribution is `ν = π` and `w z₀ u` indicates `coalesced ∧ cftpOut = z₀`,
the `FMMR '00` acceptance rate equals the exact Propp–Wilson coalescence probability
`Pr_{u ~ μ^T}[coalesced C.f T u]`. -/
theorem fmmr00_uniform_root_matches_cftp {S U : Type} [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U] (C : RandomMapChain S U) (π : RatDist S)
    (hπ_pos : ∀ x : S, 0 < π.p x) (T : Nat) (x₀ : S) :
    (∑ z₀ : S, (π.p z₀ / π.p z₀) *
      expect (iidDist C.μ T)
        (fun u => if coalesced C.f T u = true ∧ cftpOut C.f T u x₀ = z₀ then 1 else 0)) =
      probEvent (iidDist C.μ T) (coalesced C.f T) := by
  have hdiv : ∀ z₀ : S, π.p z₀ / π.p z₀ = 1 := fun z₀ => div_self (ne_of_gt (hπ_pos z₀))
  simp_rw [hdiv, one_mul]
  have heq : ∀ z₀ : S,
      expect (iidDist C.μ T)
        (fun u => if coalesced C.f T u = true ∧ cftpOut C.f T u x₀ = z₀ then (1 : ℚ) else 0) =
        cftpSubdist C T x₀ z₀ := fun z₀ => by
    unfold expect cftpSubdist
    refine Finset.sum_congr rfl fun u _ => by
      by_cases h : coalesced C.f T u = true ∧ cftpOut C.f T u x₀ = z₀ <;> simp [h]
  simp_rw [heq]
  exact sum_cftpSubdist_eq_probEvent_coalesced C T x₀

/-- **Rejection-Sampling Envelope Equivalence (`fmmr00_rejection_envelope_equiv`):**
Fill's sampler at fixed root `z₀` is literally Von Neumann rejection sampling with proposal
`Q(z) = (markovRun (revKernel K π) T (diracDist z₀)).p z` and conditional acceptance probability
`α(z) = Pr[∀ x, bwdEval C.f T u x = z₀] / K^T(z, z₀)`, satisfying `0 ≤ α(z) ≤ 1` and
`Q(z) · α(z) = Pr_Fill[Accept] · π(z)` whenever `0 < K^T(z, z₀)`. -/
theorem fmmr00_rejection_envelope_equiv {S U : Type} [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U] (C : RandomMapChain S U) (π : RatDist S)
    (hπ_pos : ∀ x : S, 0 < π.p x) (hstat : IsStationary C.inducedKernel π)
    (T : Nat) (z₀ z : S) (hKpos : 0 < (markovRun C.inducedKernel T (diracDist z)).p z₀) :
    let p_hit := probEvent (iidDist C.μ T) (fun u => decide (∀ x : S, bwdEval C.f T u x = z₀))
    let α := p_hit / (markovRun C.inducedKernel T (diracDist z)).p z₀
    (0 ≤ α ∧ α ≤ 1) ∧
    (markovRun (revKernel C.inducedKernel π hπ_pos hstat) T (diracDist z₀)).p z * α =
      probEvent (fillJointDist C π hπ_pos hstat T z₀) (fillAccept C T z₀) * π.p z := by
  intro p_hit α
  have hle : p_hit ≤ (markovRun C.inducedKernel T (diracDist z)).p z₀ := by
    rw [← mapDist_bwdEval_eq_markovRun C T z]
    unfold p_hit probEvent mapDist
    dsimp only
    refine Finset.sum_le_sum fun u _ => ?_
    by_cases hu : ∀ x : S, bwdEval C.f T u x = z₀
    · simp [hu]
    · simp only [decide_eq_false hu, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> [exact (iidDist C.μ T).nonneg _; exact le_rfl]
  refine ⟨⟨div_nonneg (probEvent_nonneg _ _) (le_of_lt hKpos), (div_le_one hKpos).mpr hle⟩, ?_⟩
  rw [markovRun_revKernel_apply C.inducedKernel π hπ_pos hstat T z₀ z, fill98_accept_prob_eq]
  change (π.p z / π.p z₀) * (markovRun C.inducedKernel T (diracDist z)).p z₀ *
      (p_hit / (markovRun C.inducedKernel T (diracDist z)).p z₀) =
    p_hit / π.p z₀ * π.p z
  field_simp [ne_of_gt hKpos, ne_of_gt (hπ_pos z₀)]

/-- Conditional block transition kernel given non-coalescence over `L` steps (`Wilson '00`),
defined whenever `Pr[¬ coalesced C.f L] > 0`. -/
def wilson00NonCoalKernel {S U : Type} [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U] (C : RandomMapChain S U) (L : Nat)
    (hnon : 0 < probEvent (iidDist C.μ L) (fun u => !coalesced C.f L u))
    (x : S) : RatDist S where
  p y :=
    (∑ u : Fin L → U,
      if coalesced C.f L u = false ∧ bwdEval C.f L u x = y then (iidDist C.μ L).p u else 0) /
      probEvent (iidDist C.μ L) (fun u => !coalesced C.f L u)
  nonneg y := div_nonneg
    (Finset.sum_nonneg fun u _ => by split_ifs <;> [exact (iidDist C.μ L).nonneg _; exact le_rfl])
    (le_of_lt hnon)
  sum_one := by
    rw [← Finset.sum_div, Finset.sum_comm]
    have h1 :
        (∑ u : Fin L → U, ∑ y : S,
          if coalesced C.f L u = false ∧ bwdEval C.f L u x = y then (iidDist C.μ L).p u else 0) =
          probEvent (iidDist C.μ L) (fun u => !coalesced C.f L u) := by
      unfold probEvent
      refine Finset.sum_congr rfl fun u _ => ?_
      cases hc : coalesced C.f L u
      · simp only [hc, true_and, Bool.not_false]
        exact Fintype.sum_ite_eq (bwdEval C.f L u x) (fun _ => (iidDist C.μ L).p u)
      · simp [hc]
    rw [h1]
    exact div_self (ne_of_gt hnon)

/-- **Wilson '00 Read-Once Stationary Fixed-Point Identity (`wilson00_stationary_fixed_point`):**
For any block length `L` with `0 < p_L < 1` (`p_L = Pr[C_L]`), every stationary distribution `π`
satisfies `π = p_L · q_L + (1 - p_L) · (π N_L)`, where `q_L` is the biased coalescing-block
distribution `cftpCondDist C L` and `N_L = wilson00NonCoalKernel` is the conditional non-coalescing
block transition kernel. -/
theorem wilson00_stationary_fixed_point {S U : Type} [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U] (C : RandomMapChain S U) {π : RatDist S}
    (hstat : IsStationary C.inducedKernel π) (L : Nat) (x₀ : S)
    (hpos : 0 < probEvent (iidDist C.μ L) (coalesced C.f L))
    (hnon : 0 < probEvent (iidDist C.μ L) (fun u => !coalesced C.f L u)) :
    let pL := probEvent (iidDist C.μ L) (coalesced C.f L)
    ∀ y : S,
      π.p y =
        pL * (cftpCondDist C L x₀ hpos).p y +
          (1 - pL) * (markovStep (wilson00NonCoalKernel C L hnon) π).p y := by
  intro pL y
  have hcompl : probEvent (iidDist C.μ L) (fun u => !coalesced C.f L u) = 1 - pL :=
    probEvent_compl _ _
  have h1 : pL * (cftpCondDist C L x₀ hpos).p y = cftpSubdist C L x₀ y := by
    simp only [cftpCondDist]
    exact mul_div_cancel₀ _ (ne_of_gt hpos)
  have h2 :
      (1 - pL) * (markovStep (wilson00NonCoalKernel C L hnon) π).p y =
        ∑ x : S, π.p x *
          (∑ u : Fin L → U,
            if coalesced C.f L u = false ∧ bwdEval C.f L u x = y then
              (iidDist C.μ L).p u
            else 0) := by
    simp only [markovStep_apply, wilson00NonCoalKernel]
    rw [hcompl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hmul :
        (1 - pL) * (π.p x * ((∑ u : Fin L → U,
          if coalesced C.f L u = false ∧ bwdEval C.f L u x = y then (iidDist C.μ L).p u else 0) /
          (1 - pL))) =
          π.p x * (∑ u : Fin L → U,
            if coalesced C.f L u = false ∧ bwdEval C.f L u x = y then (iidDist C.μ L).p u else 0) := by
      have hne : (1 - pL : ℚ) ≠ 0 := by rw [← hcompl]; exact ne_of_gt hnon
      field_simp [hne]
    exact hmul
  rw [h1, h2]
  exact stationary_eq_cftpSubdist_add_nonCoal C hstat L x₀ y

/-- **Wilson '00 Geometric Block Expansion (`wilson00_geometric_expansion`):**
Iterating the read-once fixed-point equation `M` times expresses `π` as the geometric sum
of `k < M` post-coalescent non-coalescing blocks plus residual `(1 - p_L)^M · (π N_L^M)`. -/
theorem wilson00_geometric_expansion {S U : Type} [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U] (C : RandomMapChain S U) {π : RatDist S}
    (hstat : IsStationary C.inducedKernel π) (L : Nat) (x₀ : S)
    (hpos : 0 < probEvent (iidDist C.μ L) (coalesced C.f L))
    (hnon : 0 < probEvent (iidDist C.μ L) (fun u => !coalesced C.f L u)) :
    let pL := probEvent (iidDist C.μ L) (coalesced C.f L)
    let N := wilson00NonCoalKernel C L hnon
    let q := cftpCondDist C L x₀ hpos
    ∀ M : Nat, ∀ y : S,
      π.p y =
        (∑ k ∈ Finset.range M, pL * (1 - pL) ^ k * (markovRun N k q).p y) +
          (1 - pL) ^ M * (markovRun N M π).p y
  | 0, y => by simp [markovRun]
  | M + 1, y => by
      set pL := probEvent (iidDist C.μ L) (coalesced C.f L)
      set N := wilson00NonCoalKernel C L hnon
      set q := cftpCondDist C L x₀ hpos
      have ih := wilson00_geometric_expansion C hstat L x₀ hpos hnon M
      have hstep : (markovRun N M π).p y =
          pL * (markovRun N M q).p y + (1 - pL) * (markovRun N (M + 1) π).p y := by
        have hfp : ∀ z : S, π.p z = pL * q.p z + (1 - pL) * (markovStep N π).p z :=
          wilson00_stationary_fixed_point C hstat L x₀ hpos hnon
        -- `N^M π = N^M (pL q + (1 - pL) N π)` by linearity of `markovRun`.
        have hlin : ∀ (t : Nat) (D₁ D₂ D₃ : RatDist S),
            (∀ z, D₁.p z = pL * D₂.p z + (1 - pL) * D₃.p z) →
            ∀ z, (markovRun N t D₁).p z =
              pL * (markovRun N t D₂).p z + (1 - pL) * (markovRun N t D₃).p z := by
          intro t
          induction t with
          | zero => intro D₁ D₂ D₃ hD z; exact hD z
          | succ t iht =>
              intro D₁ D₂ D₃ hD z
              change (markovStep N (markovRun N t D₁)).p z =
                pL * (markovStep N (markovRun N t D₂)).p z +
                  (1 - pL) * (markovStep N (markovRun N t D₃)).p z
              simp only [markovStep_apply]
              have hrw : ∀ x : S, (markovRun N t D₁).p x * (N x).p z =
                  pL * ((markovRun N t D₂).p x * (N x).p z) +
                    (1 - pL) * ((markovRun N t D₃).p x * (N x).p z) := fun x => by
                rw [iht D₁ D₂ D₃ hD x]; ring
              simp_rw [hrw, Finset.sum_add_distrib, ← Finset.mul_sum]
        have heq := hlin M π q (markovStep N π) hfp y
        rw [← markovRun_succ_left N M π] at heq
        exact heq
      rw [ih y, hstep, Finset.sum_range_succ]
      rw [pow_succ]
      ring

/-- Geometric weight distribution on `Fin (M + 1)` with weights `p (1 - p)^k` (`k < M`)
and remainder weight `(1 - p)^M` at index `Fin.last M`. -/
private def truncGeomWeights (p : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (M : Nat) :
    RatDist (Fin (M + 1)) where
  p k := if k.val < M then p * (1 - p) ^ k.val else (1 - p) ^ M
  nonneg k := by
    split_ifs
    · exact mul_nonneg hp0 (pow_nonneg (sub_nonneg.mpr hp1) _)
    · exact pow_nonneg (sub_nonneg.mpr hp1) _
  sum_one := by
    induction M with
    | zero => simp
    | succ M ih =>
        rw [Fin.sum_univ_castSucc]
        have hpre :
            (∑ k : Fin (M + 1),
              if (k.castSucc).val < M + 1 then p * (1 - p) ^ (k.castSucc).val
              else (1 - p) ^ (M + 1)) =
              (∑ k : Fin (M + 1),
                if k.val < M then p * (1 - p) ^ k.val else (1 - p) ^ M) -
                (1 - p) ^ M + p * (1 - p) ^ M := by
          rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
          have h1 : ∀ k : Fin M,
              (if ((k.castSucc : Fin (M + 1)).castSucc).val < M + 1 then
                p * (1 - p) ^ ((k.castSucc : Fin (M + 1)).castSucc).val else (1 - p) ^ (M + 1)) =
              (if (k.castSucc : Fin (M + 1)).val < M then
                p * (1 - p) ^ (k.castSucc : Fin (M + 1)).val else (1 - p) ^ M) := fun k => by
            have hk : k.val < M := k.isLt
            have hk1 : k.val < M + 1 := Nat.lt_succ_of_lt hk
            simp [hk, hk1]
          have h2 :
              (if ((Fin.last M : Fin (M + 1)).castSucc).val < M + 1 then
                p * (1 - p) ^ ((Fin.last M : Fin (M + 1)).castSucc).val else (1 - p) ^ (M + 1)) =
              p * (1 - p) ^ M := by
            simp
          have h3 :
              (if (Fin.last M : Fin (M + 1)).val < M then
                p * (1 - p) ^ (Fin.last M : Fin (M + 1)).val else (1 - p) ^ M) =
              (1 - p) ^ M := by simp
          simp_rw [Finset.sum_congr rfl fun k _ => h1 k, h2, h3]
          ring
        have hlast :
            (if (Fin.last (M + 1) : Fin (M + 2)).val < M + 1 then
              p * (1 - p) ^ (Fin.last (M + 1) : Fin (M + 2)).val else (1 - p) ^ (M + 1)) =
            (1 - p) ^ (M + 1) := by simp
        rw [hpre, ih, hlast, pow_succ]
        ring

/-- `M`-horizon truncated Read-Once CFTP distribution (`Wilson '00`): draws `k < M`
post-coalescent non-coalescing blocks with geometric probability `p_L (1 - p_L)^k` (and falls back
at `k = M` with residual probability `(1 - p_L)^M`). -/
def wilson00ReadOnceTruncDist {S U : Type} [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U] (C : RandomMapChain S U) (L : Nat) (x₀ : S)
    (hpos : 0 < probEvent (iidDist C.μ L) (coalesced C.f L))
    (hnon : 0 < probEvent (iidDist C.μ L) (fun u => !coalesced C.f L u))
    (M : Nat) : RatDist S :=
  mixDist
    (truncGeomWeights (probEvent (iidDist C.μ L) (coalesced C.f L))
      (probEvent_nonneg _ _) (probEvent_le_one _ _) M)
    (fun k => markovRun (wilson00NonCoalKernel C L hnon) k.val (cftpCondDist C L x₀ hpos))

/-- **Read-Once CFTP Convergence Bound (`wilson00_readOnce_tv_le`):**
Truncating Wilson's forward read-once CFTP at `M` blocks achieves total-variation distance at most
`(1 - p_L)^M` from `π`, canceling the first-block `q_L` bias as `M → ∞`. -/
theorem wilson00_readOnce_tv_le {S U : Type} [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U] (C : RandomMapChain S U) {π : RatDist S}
    (hstat : IsStationary C.inducedKernel π) (L : Nat) (x₀ : S)
    (hpos : 0 < probEvent (iidDist C.μ L) (coalesced C.f L))
    (hnon : 0 < probEvent (iidDist C.μ L) (fun u => !coalesced C.f L u)) (M : Nat) :
    tvDist (wilson00ReadOnceTruncDist C L x₀ hpos hnon M) π ≤
      (1 - probEvent (iidDist C.μ L) (coalesced C.f L)) ^ M := by
  set pL := probEvent (iidDist C.μ L) (coalesced C.f L)
  set N := wilson00NonCoalKernel C L hnon
  set q := cftpCondDist C L x₀ hpos
  have hexp := wilson00_geometric_expansion C hstat L x₀ hpos hnon M
  have hro_eq : ∀ y : S,
      (wilson00ReadOnceTruncDist C L x₀ hpos hnon M).p y =
        (∑ k ∈ Finset.range M, pL * (1 - pL) ^ k * (markovRun N k q).p y) +
          (1 - pL) ^ M * (markovRun N M q).p y := fun y => by
    unfold wilson00ReadOnceTruncDist mixDist truncGeomWeights
    dsimp only
    rw [Fin.sum_univ_castSucc]
    have hpre :
        (∑ k : Fin M,
          (if (k.castSucc).val < M then pL * (1 - pL) ^ (k.castSucc).val else (1 - pL) ^ M) *
            (markovRun N (k.castSucc).val q).p y) =
          ∑ k ∈ Finset.range M, pL * (1 - pL) ^ k * (markovRun N k q).p y := by
      have hk : ∀ k : Fin M,
          (if (k.castSucc).val < M then pL * (1 - pL) ^ (k.castSucc).val else (1 - pL) ^ M) *
            (markovRun N (k.castSucc).val q).p y =
          pL * (1 - pL) ^ k.val * (markovRun N k.val q).p y := fun k => by
        simp [k.isLt]
      simp_rw [hk]
      exact (Fin.sum_univ_eq_sum_range (fun k => pL * (1 - pL) ^ k * (markovRun N k q).p y) M)
    have hlast :
        (if (Fin.last M).val < M then pL * (1 - pL) ^ (Fin.last M).val else (1 - pL) ^ M) *
          (markovRun N (Fin.last M).val q).p y =
        (1 - pL) ^ M * (markovRun N M q).p y := by simp
    rw [hpre, hlast]
  have hl1 : l1Dist (wilson00ReadOnceTruncDist C L x₀ hpos hnon M) π ≤ 2 * (1 - pL) ^ M := by
    unfold l1Dist
    have hpt : ∀ y : S,
        |(wilson00ReadOnceTruncDist C L x₀ hpos hnon M).p y - π.p y| ≤
          (1 - pL) ^ M * ((markovRun N M q).p y + (markovRun N M π).p y) := fun y => by
      rw [hro_eq y, hexp y]
      have hdiff :
          ((∑ k ∈ Finset.range M, pL * (1 - pL) ^ k * (markovRun N k q).p y) +
            (1 - pL) ^ M * (markovRun N M q).p y) -
          ((∑ k ∈ Finset.range M, pL * (1 - pL) ^ k * (markovRun N k q).p y) +
            (1 - pL) ^ M * (markovRun N M π).p y) =
            (1 - pL) ^ M * (markovRun N M q).p y - (1 - pL) ^ M * (markovRun N M π).p y := by
        ring
      rw [hdiff]
      have hp1 : pL ≤ 1 := probEvent_le_one _ _
      have ha : 0 ≤ (1 - pL) ^ M * (markovRun N M q).p y :=
        mul_nonneg (pow_nonneg (sub_nonneg.mpr hp1) M) ((markovRun N M q).nonneg y)
      have hb : 0 ≤ (1 - pL) ^ M * (markovRun N M π).p y :=
        mul_nonneg (pow_nonneg (sub_nonneg.mpr hp1) M) ((markovRun N M π).nonneg y)
      have h1 := abs_sub ((1 - pL) ^ M * (markovRun N M q).p y) ((1 - pL) ^ M * (markovRun N M π).p y)
      rw [abs_of_nonneg ha, abs_of_nonneg hb] at h1
      linarith
    calc
      ∑ y : S, |(wilson00ReadOnceTruncDist C L x₀ hpos hnon M).p y - π.p y|
          ≤ ∑ y : S, (1 - pL) ^ M * ((markovRun N M q).p y + (markovRun N M π).p y) :=
            Finset.sum_le_sum fun y _ => hpt y
      _ = (1 - pL) ^ M * ((∑ y : S, (markovRun N M q).p y) + ∑ y : S, (markovRun N M π).p y) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ = 2 * (1 - pL) ^ M := by
          rw [(markovRun N M q).sum_one, (markovRun N M π).sum_one]; ring
  unfold tvDist
  linarith

/-- **Explicit `Wilson '00` Fixed-Point Witness on `patienceChain` (`L = 2`):**
At `L = 2` (`p_2 = 1/2`), `patienceAbortDist` alone has bias `5/24`, yet applying the read-once
non-coalescing block transition `N_2` restores `patiencePi` via
`(1 / 2) · patienceAbortDist + (1 / 2) · (patiencePi N_2) = patiencePi` and converges at rate
`tvDist (wilson00ReadOnceTruncDist ... M) patiencePi ≤ (1 / 2)^M`. -/
theorem patienceChain_wilson00_L2_identity :
    ∃ (hpos : 0 < probEvent (iidDist patienceChain.μ 2) (coalesced patienceChain.f 2))
      (hnon : 0 < probEvent (iidDist patienceChain.μ 2) (fun u => !coalesced patienceChain.f 2 u)),
      (∀ y : Fin 3,
        patiencePi.p y =
          (1 / 2 : ℚ) * patienceAbortDist.p y +
            (1 / 2 : ℚ) * (markovStep (wilson00NonCoalKernel patienceChain 2 hnon) patiencePi).p y) ∧
      (∀ M : Nat,
        tvDist (wilson00ReadOnceTruncDist patienceChain 2 0 hpos hnon M) patiencePi ≤
          (1 / 2 : ℚ) ^ M) := by
  have hpos : 0 < probEvent (iidDist patienceChain.μ 2) (coalesced patienceChain.f 2) := by
    rw [patienceChain_T2_coal_prob]; norm_num
  have hnon : 0 < probEvent (iidDist patienceChain.μ 2) (fun u => !coalesced patienceChain.f 2 u) := by
    rw [probEvent_compl, patienceChain_T2_coal_prob]; norm_num
  refine ⟨hpos, hnon, fun y => ?_, fun M => ?_⟩
  · have hfp := wilson00_stationary_fixed_point patienceChain patienceChain_stationary 2 0 hpos hnon y
    rw [patienceChain_T2_coal_prob] at hfp
    have hnorm : (1 - (1 / 2 : ℚ)) = 1 / 2 := by norm_num
    rw [hnorm] at hfp
    have hq : cftpCondDist patienceChain 2 0 hpos = patienceAbortDist := rfl
    rw [hq] at hfp
    exact hfp
  · have htv := wilson00_readOnce_tv_le patienceChain patienceChain_stationary 2 0 hpos hnon M
    rw [patienceChain_T2_coal_prob] at htv
    have hnorm : (1 - (1 / 2 : ℚ)) = 1 / 2 := by norm_num
    rwa [hnorm] at htv

end FMMRAndWilsonReadOnce

end PNP.FillInterruptibleExactSamplingCore
