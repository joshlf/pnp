/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.COS15AdditionDepthLowerBoundCore
import PNP.SupermarketMeanFieldDoublyExpTheorem
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp

/-!
# Depth-`d` Monotone Majority Lower Bound Theorem for `N`-Bit Addition (`COS15` §2.3–2.4)

This module completes the inductive depth-hierarchy proof of Chen, Oliveira, and Servedio,
*"Addition is Harder than Counting for Shallow Monotone Circuits"* (*STOC 2017*,
`https://doi.org/10.1145/3055399.3055425`; `https://arxiv.org/abs/1508.03061`), Sections 2.3–2.4,
building directly on `PNP.COS15AdditionDepthLowerBoundCore`:

1. **Stopped Azuma–Hoeffding Martingale Adapter (`stopped_azuma_hoeffding_mgf`):**
   - Proves a stopping-time MGF upper bound (`stopped_azuma_hoeffding_mgf`, recovering
     `azuma_hoeffding_mgf` semantics on everywhere-active kernels) and Chernoff tail bound
     (`stopped_azuma_hoeffding_tail`) for trajectories with post-stopping-zeroed increments.
2. **Numerical Estimates, `Claim 2.9`, `Lemma 2.7`, & `Theorem 1`:**
   - Proves elementary transcendental-clean bounds Eq. (14) (`eq14_drop_bound`), Eq. (16)
     (`eq16_tail_bound`), and the margin `(29 / 5)^2 / 64 = 841 / 1600 > 1 / 2`.
   - Proves `claim2_9_good_rounds_tail`, `lemma2_7_induction_step`, and the main depth-`d`
     monotone majority lower bound `cos15_theorem1_depth_lb` (`C.size > 2 ^ (n / 2 ^ (60 * d))`)
     via LSB zero-padding (`restrictCircuitLSB`, `[COS15-E2]`).
-/

set_option autoImplicit false

namespace PNP.COS15AdditionDepthTheoremCore

open PNP.COS15MonotoneMajorityCore
open PNP.COS15AdditionDepthLowerBoundCore
open PNP.SupermarketMeanFieldDoublyExpTheorem
open scoped BigOperators

/-! ## Section 5: Stopped Azuma–Hoeffding Adapter, `Claim 2.9`, `Lemma 2.7`, & `Theorem 1` -/

/-- Prefix-first equivalence `(Fin (N + 1) → C) ≃ C × (Fin N → C)`. -/
def consEquiv (N : Nat) (C : Type*) : (Fin (N + 1) → C) ≃ C × (Fin N → C) where
  toFun ω := (ω 0, fun j => ω j.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv ω := by funext j; refine Fin.cases ?_ ?_ j <;> simp
  right_inv p := by
    rcases p with ⟨c, t⟩
    ext i
    · simp
    · simp

private theorem castSucc_cons {N : Nat} {C : Type*} (c : C) (tail : Fin (N + 1) → C) :
    (fun j : Fin (N + 1) => @Fin.cons (N + 1) (fun _ => C) c tail j.castSucc) =
      @Fin.cons N (fun _ => C) c (fun j => tail j.castSucc) := by
  funext j
  refine Fin.cases ?_ ?_ j <;> simp

private theorem runSeqStep_cons {S C : Type*} (step : S → C → S) :
    ∀ {N : Nat} (s₀ : S) (c : C) (tail : Fin N → C),
      runSeqStep step s₀ (Fin.cons c tail) = runSeqStep step (step s₀ c) tail
  | 0, s₀, c, tail => by
      change step (runSeqStep step s₀ _) _ = _
      simp [runSeqStep]
  | N + 1, s₀, c, tail => by
      change step (runSeqStep step s₀
          (fun j => @Fin.cons (N + 1) (fun _ => C) c tail j.castSucc))
        (@Fin.cons (N + 1) (fun _ => C) c tail (Fin.last (N + 1))) = _
      rw [castSucc_cons, runSeqStep_cons step s₀ c (fun j => tail j.castSucc)]
      have hlast : @Fin.cons (N + 1) (fun _ => C) c tail (Fin.last (N + 1)) =
          tail (Fin.last N) := by
        rw [← Fin.succ_last N, Fin.cons_succ]
      rw [hlast]
      rfl

private theorem trajWeight_cons {S C : Type*} (step : S → C → S) (w : S → C → ℝ) :
    ∀ {N : Nat} (s₀ : S) (c : C) (tail : Fin N → C),
      trajWeight step w s₀ (Fin.cons c tail) = w s₀ c * trajWeight step w (step s₀ c) tail
  | 0, s₀, c, tail => by
      change trajWeight step w s₀ _ * w (runSeqStep step s₀ _) _ = _
      simp [trajWeight, runSeqStep]
  | N + 1, s₀, c, tail => by
      change trajWeight step w s₀
          (fun j => @Fin.cons (N + 1) (fun _ => C) c tail j.castSucc) *
          w (runSeqStep step s₀
              (fun j => @Fin.cons (N + 1) (fun _ => C) c tail j.castSucc))
            (@Fin.cons (N + 1) (fun _ => C) c tail (Fin.last (N + 1))) =
        w s₀ c * (trajWeight step w (step s₀ c) (fun j => tail j.castSucc) *
          w (runSeqStep step (step s₀ c) (fun j => tail j.castSucc)) (tail (Fin.last N)))
      rw [castSucc_cons, trajWeight_cons step w s₀ c (fun j => tail j.castSucc),
        runSeqStep_cons step s₀ c (fun j => tail j.castSucc)]
      have hlast : @Fin.cons (N + 1) (fun _ => C) c tail (Fin.last (N + 1)) =
          tail (Fin.last N) := by
        rw [← Fin.succ_last N, Fin.cons_succ]
      rw [hlast]
      ring

private theorem martSum_cons {S C : Type*} (step : S → C → S) (Δ : S → C → ℝ) :
    ∀ {N : Nat} (s₀ : S) (c : C) (tail : Fin N → C),
      martSum step Δ s₀ (Fin.cons c tail) = Δ s₀ c + martSum step Δ (step s₀ c) tail
  | 0, s₀, c, tail => by
      change martSum step Δ s₀ _ + Δ (runSeqStep step s₀ _) _ = _
      simp [martSum, runSeqStep]
  | N + 1, s₀, c, tail => by
      change martSum step Δ s₀
          (fun j => @Fin.cons (N + 1) (fun _ => C) c tail j.castSucc) +
          Δ (runSeqStep step s₀
              (fun j => @Fin.cons (N + 1) (fun _ => C) c tail j.castSucc))
            (@Fin.cons (N + 1) (fun _ => C) c tail (Fin.last (N + 1))) =
        Δ s₀ c + (martSum step Δ (step s₀ c) (fun j => tail j.castSucc) +
          Δ (runSeqStep step (step s₀ c) (fun j => tail j.castSucc)) (tail (Fin.last N)))
      rw [castSucc_cons, martSum_cons step Δ s₀ c (fun j => tail j.castSucc),
        runSeqStep_cons step s₀ c (fun j => tail j.castSucc)]
      have hlast : @Fin.cons (N + 1) (fun _ => C) c tail (Fin.last (N + 1)) =
          tail (Fin.last N) := by
        rw [← Fin.succ_last N, Fin.cons_succ]
      rw [hlast]
      ring

/-- **Stopped Azuma–Hoeffding Martingale MGF Bound (`stopped_azuma_hoeffding_mgf`):**
Extends `hoeffding_mgf_bound` / `azuma_hoeffding_mgf` to stopping-time kernels with remaining
active-step budget `rem : S → Nat` (`Δ = 0` after stopping, no budget decrement after stopping). -/
theorem stopped_azuma_hoeffding_mgf {S C : Type*} [Fintype C]
    (step : S → C → S) (w : S → C → ℝ) (Δ : S → C → ℝ) (rem : S → Nat) {B : ℝ}
    (hw0 : ∀ s c, 0 ≤ w s c) (hw1 : ∀ s, ∑ c : C, w s c = 1)
    (hmean : ∀ s, ∑ c : C, w s c * Δ s c = 0)
    (hB : 0 ≤ B) (hbnd : ∀ s c, |Δ s c| ≤ B)
    (hrem : ∀ s, (∀ c, Δ s c = 0) ∨ (∀ c, rem (step s c) + 1 ≤ rem s))
    (hrem_stop : ∀ s c, (∀ c', Δ s c' = 0) → rem (step s c) ≤ rem s)
    (lam : ℝ) :
    ∀ (N : Nat) (s₀ : S),
      ∑ ω : Fin N → C, trajWeight step w s₀ ω * Real.exp (lam * martSum step Δ s₀ ω) ≤
        Real.exp ((rem s₀ : ℝ) * lam ^ 2 * B ^ 2 / 2)
  | 0, s₀ => by
      have : Unique (Fin 0 → C) := inferInstance
      simp only [Fintype.sum_unique, trajWeight, martSum, mul_zero, Real.exp_zero, mul_one]
      exact Real.one_le_exp (by positivity)
  | N + 1, s₀ => by
      rw [← Equiv.sum_comp (consEquiv N C).symm, Fintype.sum_prod_type]
      have hfactor : ∑ c : C, ∑ tail : Fin N → C,
          trajWeight step w s₀ ((consEquiv N C).symm (c, tail)) *
            Real.exp (lam * martSum step Δ s₀ ((consEquiv N C).symm (c, tail))) =
          ∑ c : C, (w s₀ c * Real.exp (lam * Δ s₀ c)) *
            ∑ tail : Fin N → C, trajWeight step w (step s₀ c) tail *
              Real.exp (lam * martSum step Δ (step s₀ c) tail) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun tail _ => ?_
        change trajWeight step w s₀ (Fin.cons c tail) *
            Real.exp (lam * martSum step Δ s₀ (Fin.cons c tail)) = _
        rw [trajWeight_cons, martSum_cons, mul_add, Real.exp_add]
        ring
      rw [hfactor]
      have hIH := fun c => stopped_azuma_hoeffding_mgf step w Δ rem hw0 hw1 hmean hB hbnd
        hrem hrem_stop lam N (step s₀ c)
      have hterm_nn : ∀ c : C, 0 ≤ w s₀ c * Real.exp (lam * Δ s₀ c) :=
        fun c => mul_nonneg (hw0 s₀ c) (Real.exp_pos _).le
      rcases hrem s₀ with hstop | hact
      · have hmgf_le : ∀ c : C,
            ∑ tail : Fin N → C, trajWeight step w (step s₀ c) tail *
              Real.exp (lam * martSum step Δ (step s₀ c) tail) ≤
              Real.exp ((rem s₀ : ℝ) * lam ^ 2 * B ^ 2 / 2) := by
          intro c
          refine le_trans (hIH c) (Real.exp_le_exp.mpr ?_)
          have hle : (rem (step s₀ c) : ℝ) ≤ (rem s₀ : ℝ) := by
            exact_mod_cast hrem_stop s₀ c hstop
          have hsq : 0 ≤ lam ^ 2 * B ^ 2 / 2 := by positivity
          have : (rem (step s₀ c) : ℝ) * lam ^ 2 * B ^ 2 / 2 ≤ (rem s₀ : ℝ) * lam ^ 2 * B ^ 2 / 2 := by
            nlinarith
          exact this
        calc ∑ c : C, (w s₀ c * Real.exp (lam * Δ s₀ c)) *
                ∑ tail : Fin N → C, trajWeight step w (step s₀ c) tail *
                  Real.exp (lam * martSum step Δ (step s₀ c) tail)
            ≤ ∑ c : C, (w s₀ c * Real.exp (lam * Δ s₀ c)) *
                Real.exp ((rem s₀ : ℝ) * lam ^ 2 * B ^ 2 / 2) :=
              Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hmgf_le c) (hterm_nn c)
          _ = (∑ c : C, w s₀ c * 1) * Real.exp ((rem s₀ : ℝ) * lam ^ 2 * B ^ 2 / 2) := by
              rw [← Finset.sum_mul]
              congr 1
              refine Finset.sum_congr rfl fun c _ => ?_
              simp [hstop c]
          _ = Real.exp ((rem s₀ : ℝ) * lam ^ 2 * B ^ 2 / 2) := by
              simp [hw1 s₀]
      · have hne : Nonempty C := by
          by_contra h
          have hemp : (Finset.univ : Finset C) = ∅ :=
            Finset.not_nonempty_iff_eq_empty.mp fun ⟨c, _⟩ => h ⟨c⟩
          have hz := hw1 s₀
          rw [hemp, Finset.sum_empty] at hz
          norm_num at hz
        have hpos_rem : 1 ≤ rem s₀ := by
          have := hact (Classical.choice hne)
          omega
        have hmgf_le : ∀ c : C,
            ∑ tail : Fin N → C, trajWeight step w (step s₀ c) tail *
              Real.exp (lam * martSum step Δ (step s₀ c) tail) ≤
              Real.exp (((rem s₀ - 1 : Nat) : ℝ) * lam ^ 2 * B ^ 2 / 2) := by
          intro c
          refine le_trans (hIH c) (Real.exp_le_exp.mpr ?_)
          have hle : (rem (step s₀ c) : ℝ) ≤ ((rem s₀ - 1 : Nat) : ℝ) := by
            have := hact c
            exact_mod_cast (by omega : rem (step s₀ c) ≤ rem s₀ - 1)
          have hsq : 0 ≤ lam ^ 2 * B ^ 2 / 2 := by positivity
          nlinarith
        have hstep_mgf := hoeffding_mgf_bound (w s₀) (Δ s₀) (hw0 s₀) (hw1 s₀) (hmean s₀) hB (hbnd s₀) lam
        calc ∑ c : C, (w s₀ c * Real.exp (lam * Δ s₀ c)) *
                ∑ tail : Fin N → C, trajWeight step w (step s₀ c) tail *
                  Real.exp (lam * martSum step Δ (step s₀ c) tail)
            ≤ ∑ c : C, (w s₀ c * Real.exp (lam * Δ s₀ c)) *
                Real.exp (((rem s₀ - 1 : Nat) : ℝ) * lam ^ 2 * B ^ 2 / 2) :=
              Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hmgf_le c) (hterm_nn c)
          _ = (∑ c : C, w s₀ c * Real.exp (lam * Δ s₀ c)) *
                Real.exp (((rem s₀ - 1 : Nat) : ℝ) * lam ^ 2 * B ^ 2 / 2) := (Finset.sum_mul _ _ _).symm
          _ ≤ Real.exp (lam ^ 2 * B ^ 2 / 2) *
                Real.exp (((rem s₀ - 1 : Nat) : ℝ) * lam ^ 2 * B ^ 2 / 2) :=
              mul_le_mul_of_nonneg_right hstep_mgf (Real.exp_pos _).le
          _ = Real.exp ((rem s₀ : ℝ) * lam ^ 2 * B ^ 2 / 2) := by
              rw [← Real.exp_add]
              congr 1
              have hcast : ((rem s₀ - 1 : Nat) : ℝ) = (rem s₀ : ℝ) - 1 := by
                rw [Nat.cast_sub hpos_rem]; simp
              rw [hcast]
              ring

/-- Stopped-budget Azuma–Hoeffding Chernoff tail bound (`B = 1`). -/
theorem stopped_azuma_hoeffding_tail {S C : Type*} [Fintype C]
    (step : S → C → S) (w : S → C → ℝ) (Δ : S → C → ℝ) (rem : S → Nat)
    {T_cap : Nat} (hT : 1 ≤ T_cap) {ε : ℝ} (hε : 0 < ε)
    (hw0 : ∀ s c, 0 ≤ w s c) (hw1 : ∀ s, ∑ c : C, w s c = 1)
    (hmean : ∀ s, ∑ c : C, w s c * Δ s c = 0)
    (hbnd : ∀ s c, |Δ s c| ≤ 1)
    (hrem : ∀ s, (∀ c, Δ s c = 0) ∨ (∀ c, rem (step s c) + 1 ≤ rem s))
    (hrem_stop : ∀ s c, (∀ c', Δ s c' = 0) → rem (step s c) ≤ rem s)
    (s₀ : S) (hs₀ : rem s₀ ≤ T_cap) (N : Nat) :
    (∑ ω ∈ (Finset.univ.filter fun ω : Fin N → C => ε ≤ martSum step Δ s₀ ω),
      trajWeight step w s₀ ω) ≤ Real.exp (-(ε ^ 2) / (2 * (T_cap : ℝ))) := by
  classical
  have hT_pos : (0 : ℝ) < (T_cap : ℝ) := Nat.cast_pos.mpr hT
  let lam : ℝ := ε / (T_cap : ℝ)
  have hlam_pos : 0 < lam := div_pos hε hT_pos
  have hmgf := stopped_azuma_hoeffding_mgf step w Δ rem hw0 hw1 hmean zero_le_one hbnd
    hrem hrem_stop lam N s₀
  have hmgf' : ∑ ω : Fin N → C, trajWeight step w s₀ ω * Real.exp (lam * martSum step Δ s₀ ω) ≤
      Real.exp ((T_cap : ℝ) * lam ^ 2 / 2) := by
    refine le_trans hmgf (Real.exp_le_exp.mpr ?_)
    have hrem_r : (rem s₀ : ℝ) ≤ (T_cap : ℝ) := by exact_mod_cast hs₀
    simp only [one_pow, mul_one]
    have hsq : 0 ≤ lam ^ 2 / 2 := by positivity
    nlinarith
  have hw_nn : ∀ ω : Fin N → C, 0 ≤ trajWeight step w s₀ ω :=
    fun ω => trajWeight_nonneg step w hw0 s₀ ω
  have hmarkov :
      Real.exp (lam * ε) *
          (∑ ω ∈ (Finset.univ.filter fun ω : Fin N → C => ε ≤ martSum step Δ s₀ ω),
            trajWeight step w s₀ ω) ≤
        ∑ ω : Fin N → C, trajWeight step w s₀ ω * Real.exp (lam * martSum step Δ s₀ ω) := by
    rw [Finset.mul_sum]
    calc ∑ ω ∈ (Finset.univ.filter fun ω : Fin N → C => ε ≤ martSum step Δ s₀ ω),
            Real.exp (lam * ε) * trajWeight step w s₀ ω
        ≤ ∑ ω ∈ (Finset.univ.filter fun ω : Fin N → C => ε ≤ martSum step Δ s₀ ω),
            trajWeight step w s₀ ω * Real.exp (lam * martSum step Δ s₀ ω) := by
          refine Finset.sum_le_sum fun ω hω => ?_
          have hge : ε ≤ martSum step Δ s₀ ω := (Finset.mem_filter.mp hω).2
          rw [mul_comm (Real.exp (lam * ε))]
          exact mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hge hlam_pos.le)) (hw_nn ω)
      _ ≤ ∑ ω : Fin N → C, trajWeight step w s₀ ω * Real.exp (lam * martSum step Δ s₀ ω) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun ω _ _ =>
            mul_nonneg (hw_nn ω) (Real.exp_pos _).le
  have hcomb := le_trans hmarkov hmgf'
  have hdiv := (le_div_iff₀' (Real.exp_pos (lam * ε))).mpr hcomb
  refine le_trans hdiv (le_of_eq ?_)
  rw [← Real.exp_sub]
  congr 1
  dsimp only [lam]
  field_simp [ne_of_gt hT_pos]
  ring

private theorem iidVec_expect_eq_trajWeight {S C : Type*} [Fintype C] [DecidableEq C]
    (d : FinDist C) (step : S → C → S) :
    ∀ (n : Nat) (s₀ : S) (f : (Fin n → C) → ℚ),
      ((d.iidVec n).expect f : ℝ) =
        ∑ ω : Fin n → C, trajWeight step (fun _ c => (d.probAtom c : ℝ)) s₀ ω * (f ω : ℝ)
  | 0, s₀, f => by
      have : Unique (Fin 0 → C) := inferInstance
      simp only [FinDist.iidVec, FinDist.pure, Fintype.sum_unique, trajWeight, one_mul]
      have h0 : Fin.elim0 = (default : Fin 0 → C) := Unique.eq_default _
      rw [h0]
  | n + 1, s₀, f => by
      change (((d.iidVec n).bind fun pref => d.map fun last => Fin.snoc pref last).expect f : ℝ) = _
      dsimp only [FinDist.bind, FinDist.expect_map]
      have hexp_rat : (d.iidVec n).expect (fun pref => d.expect fun last => f (Fin.snoc pref last)) =
          (d.iidVec n).expect (fun pref => ∑ c : C, d.probAtom c * f (Fin.snoc pref c)) :=
        (d.iidVec n).expect_congr fun pref _ => d.expect_eq_sum_probAtom _
      rw [hexp_rat]
      have hih := iidVec_expect_eq_trajWeight d step n s₀
        (fun pref => ∑ c : C, d.probAtom c * f (Fin.snoc pref c))
      rw [hih, ← Equiv.sum_comp (snocEquiv n C).symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun pref _ => ?_
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hp : (fun j : Fin n => (snocEquiv n C).symm (pref, c) j.castSucc) = pref := by
        funext j; simp [snocEquiv]
      have hl : (snocEquiv n C).symm (pref, c) (Fin.last n) = c := by simp [snocEquiv]
      change trajWeight step (fun _ c => (d.probAtom c : ℝ)) s₀ pref *
          ((d.probAtom c : ℝ) * (f (Fin.snoc pref c) : ℝ)) =
        (trajWeight step (fun _ c => (d.probAtom c : ℝ)) s₀
            (fun j => (snocEquiv n C).symm (pref, c) j.castSucc) *
          (d.probAtom ((snocEquiv n C).symm (pref, c) (Fin.last n)) : ℝ)) *
          (f ((snocEquiv n C).symm (pref, c)) : ℝ)
      rw [hp, hl]
      change trajWeight step (fun _ c => (d.probAtom c : ℝ)) s₀ pref *
          ((d.probAtom c : ℝ) * (f (Fin.snoc pref c) : ℝ)) =
        (trajWeight step (fun _ c => (d.probAtom c : ℝ)) s₀ pref * (d.probAtom c : ℝ)) *
          (f (Fin.snoc pref c) : ℝ)
      ring

private theorem iidVec_prob_eq_trajWeight {S C : Type*} [Fintype C] [DecidableEq C]
    (d : FinDist C) (step : S → C → S) (s₀ : S) (n : Nat) (P : (Fin n → C) → Bool) :
    ((d.iidVec n).prob P : ℝ) =
      ∑ ω ∈ (Finset.univ.filter fun ω : Fin n → C => P ω = true),
        trajWeight step (fun _ c => (d.probAtom c : ℝ)) s₀ ω := by
  unfold FinDist.prob
  rw [iidVec_expect_eq_trajWeight d step n s₀ (fun ω => if P ω then 1 else 0)]
  have hpt : (fun ω : Fin n → C =>
      trajWeight step (fun _ c => (d.probAtom c : ℝ)) s₀ ω *
        ((if P ω then (1 : ℚ) else 0 : ℚ) : ℝ)) =
      (fun ω => if P ω = true then trajWeight step (fun _ c => (d.probAtom c : ℝ)) s₀ ω else 0) := by
    funext ω; cases P ω <;> simp
  simp_rw [hpt]
  rw [← Finset.sum_filter]

/-! ### Numerical Constants: `δ ≤ 2^{-8}`, Eq. (14), Eq. (16), & Margin -/

private theorem cos15Delta_le_inv256 {d k : Nat} (hd : 2 ≤ d) (hk : k + 2 ≤ d) :
    cos15Delta d (k + 2) ≤ 1 / 256 := by
  dsimp only [cos15Delta, cos15Eps]
  have h1 : 256 * 7 ^ k ≤ 2 ^ (12 * d) := by
    have h78 : 7 ^ k ≤ 8 ^ k := Nat.pow_le_pow_left (by decide) k
    have h8 : 8 ^ k = 2 ^ (3 * k) := by rw [show (8 : Nat) = 2 ^ 3 by decide, ← Nat.pow_mul]
    have h256 : 256 = 2 ^ 8 := by decide
    have hexp : 8 + 3 * k ≤ 12 * d := by omega
    calc 256 * 7 ^ k ≤ 2 ^ 8 * 2 ^ (3 * k) := by rw [h256, ← h8]; exact Nat.mul_le_mul_left _ h78
      _ = 2 ^ (8 + 3 * k) := (Nat.pow_add 2 8 (3 * k)).symm
      _ ≤ 2 ^ (12 * d) := Nat.pow_le_pow_right (by decide) hexp
  have hpos : (0 : ℚ) < ((2 ^ (12 * d) : Nat) : ℚ) := by positivity
  have hq : (256 : ℚ) * ((7 ^ k : Nat) : ℚ) ≤ ((2 ^ (12 * d) : Nat) : ℚ) := by exact_mod_cast h1
  simp only [Nat.add_sub_cancel]
  rw [mul_one_div, div_le_iff₀ hpos]
  linarith

private theorem cos15Eps_le_cos15Delta (d ℓ : Nat) :
    cos15Eps d ≤ cos15Delta d ℓ := by
  dsimp only [cos15Delta]
  have h1 : (1 : ℚ) ≤ ((7 ^ (ℓ - 2) : Nat) : ℚ) := by
    exact_mod_cast Nat.pow_pos (by decide : 0 < 7) (n := ℓ - 2)
  have hpos : 0 ≤ cos15Eps d := by dsimp only [cos15Eps]; positivity
  nlinarith

private theorem nat_exp12_bound (d : Nat) (hd : 2 ≤ d) :
    12 * d + 2 ≤ 2 ^ (12 * d - 1) := by
  induction d with
  | zero => omega
  | succ d ih =>
      cases d with
      | zero => omega
      | succ d' =>
          cases d' with
          | zero => decide
          | succ d'' =>
              have ih' := ih (by omega)
              have hexp : 12 * (d'' + 1 + 1 + 1) - 1 = (12 * (d'' + 1 + 1) - 1) + 12 := by omega
              rw [hexp, Nat.pow_add]
              have h12 : (2 : Nat) ^ 12 = 4096 := by decide
              rw [h12]
              omega

private theorem eq14_drop_bound {d n k M K : Nat} (hd : 2 ≤ d) (hk : k + 2 ≤ d)
    (hn : 2 ^ (60 * d) ≤ n)
    (hM : M ≤ 2 ^ (n / 2 ^ (60 * d)))
    (hK : K = (2 * 7 ^ (3 * k) * n + 2 ^ (36 * d) - 1) / 2 ^ (36 * d)) :
    (M : ℝ) * (1 - (cos15Delta d (k + 2) : ℝ) ^ 2 / 2) ^ K < 1 := by
  have hδ4 : (cos15Delta d (k + 2) : ℝ) ≤ 1 / 256 := by
    have hq := cos15Delta_le_inv256 hd hk
    have hr : ((cos15Delta d (k + 2) : ℚ) : ℝ) ≤ ((1 / 256 : ℚ) : ℝ) := by exact_mod_cast hq
    simpa using hr
  have hδ0 : 0 < (cos15Delta d (k + 2) : ℝ) := by
    dsimp only [cos15Delta, cos15Eps]; positivity
  have hbase_nn : 0 ≤ 1 - (cos15Delta d (k + 2) : ℝ) ^ 2 / 2 := by nlinarith
  have hadd := Real.add_one_le_exp (-((cos15Delta d (k + 2) : ℝ) ^ 2 / 2))
  have hexp_base : 1 - (cos15Delta d (k + 2) : ℝ) ^ 2 / 2 ≤
      Real.exp (-((cos15Delta d (k + 2) : ℝ) ^ 2 / 2)) := by linarith
  have hpow_le : (1 - (cos15Delta d (k + 2) : ℝ) ^ 2 / 2) ^ K ≤
      Real.exp (-(K : ℝ) * (cos15Delta d (k + 2) : ℝ) ^ 2 / 2) := by
    calc (1 - (cos15Delta d (k + 2) : ℝ) ^ 2 / 2) ^ K
        ≤ (Real.exp (-((cos15Delta d (k + 2) : ℝ) ^ 2 / 2))) ^ K :=
          pow_le_pow_left₀ hbase_nn hexp_base K
      _ = Real.exp ((K : ℝ) * (-((cos15Delta d (k + 2) : ℝ) ^ 2 / 2))) :=
          (Real.exp_nat_mul _ K).symm
      _ = Real.exp (-(K : ℝ) * (cos15Delta d (k + 2) : ℝ) ^ 2 / 2) := by
          congr 1; ring
  let A : Nat := n / 2 ^ (60 * d)
  have hA_pos : 1 ≤ A := by
    rw [Nat.le_div_iff_mul_le (Nat.one_le_two_pow)]
    simpa using hn
  have he2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hM_lt : (M : ℝ) < Real.exp (A : ℝ) := by
    have hM_r : (M : ℝ) ≤ (2 : ℝ) ^ A := by exact_mod_cast hM
    have hpow : (2 : ℝ) ^ A < (Real.exp 1) ^ A :=
      pow_lt_pow_left₀ he2 (by norm_num) (Nat.ne_of_gt hA_pos)
    rw [← Real.exp_nat_mul, mul_one] at hpow
    exact lt_of_le_of_lt hM_r hpow
  have hK_ge : 2 * (cos15Delta d (k + 2) : ℝ) ^ 3 * (n : ℝ) ≤ (K : ℝ) := by
    have hden : (0 : ℝ) < (2 ^ (36 * d) : ℝ) := by positivity
    have hmul : 2 * 7 ^ (3 * k) * n ≤ K * 2 ^ (36 * d) := by
      rw [hK]
      have hd_pos : 0 < 2 ^ (36 * d) := Nat.one_le_two_pow
      have hdiv := Nat.div_add_mod (2 * 7 ^ (3 * k) * n + 2 ^ (36 * d) - 1) (2 ^ (36 * d))
      have hmod := Nat.mod_lt (2 * 7 ^ (3 * k) * n + 2 ^ (36 * d) - 1) hd_pos
      rw [Nat.mul_comm (2 ^ (36 * d))] at hdiv
      omega
    have hmul_r : (2 : ℝ) * ((7 ^ k : Nat) : ℝ) ^ 3 * (n : ℝ) ≤
        (K : ℝ) * ((2 ^ (12 * d) : Nat) : ℝ) ^ 3 := by
      have h3k : (7 ^ (3 * k) : Nat) = (7 ^ k) ^ 3 := by rw [← Nat.pow_mul, Nat.mul_comm 3 k]
      have h3d : (2 ^ (36 * d) : Nat) = (2 ^ (12 * d)) ^ 3 := by
        rw [← Nat.pow_mul]; congr 1; ring
      have := hmul
      rw [h3k, h3d] at this
      exact_mod_cast this
    dsimp only [cos15Delta, cos15Eps]
    simp only [Nat.add_sub_cancel, Rat.cast_mul, Rat.cast_natCast, Rat.cast_div, Rat.cast_one]
    have hpos12 : (0 : ℝ) < ((2 ^ (12 * d) : Nat) : ℝ) := by positivity
    have hpos3 : (0 : ℝ) < (((2 ^ (12 * d) : Nat) : ℝ)) ^ 3 := pow_pos hpos12 3
    calc 2 * ((((7 ^ k : Nat) : ℝ) * (1 / ((2 ^ (12 * d) : Nat) : ℝ))) ^ 3) * (n : ℝ)
        = (2 * (((7 ^ k : Nat) : ℝ)) ^ 3 * (n : ℝ)) / (((2 ^ (12 * d) : Nat) : ℝ)) ^ 3 := by ring
      _ ≤ ((K : ℝ) * (((2 ^ (12 * d) : Nat) : ℝ)) ^ 3) / (((2 ^ (12 * d) : Nat) : ℝ)) ^ 3 :=
          div_le_div_of_nonneg_right hmul_r hpos3.le
      _ = (K : ℝ) := mul_div_cancel_right₀ (K : ℝ) hpos3.ne'
  have hA_le_K : (A : ℝ) ≤ (K : ℝ) * (cos15Delta d (k + 2) : ℝ) ^ 2 / 2 := by
    have hA_le_n : (A : ℝ) * ((2 ^ (60 * d) : Nat) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self n (2 ^ (60 * d))
    have heps : ((2 ^ (12 * d) : Nat) : ℝ)⁻¹ ≤ (cos15Delta d (k + 2) : ℝ) := by
      have := cos15Eps_le_cos15Delta d (k + 2)
      dsimp only [cos15Eps] at this
      have : ((1 / ((2 ^ (12 * d) : Nat) : ℚ) : ℚ) : ℝ) ≤ (cos15Delta d (k + 2) : ℝ) := by
        exact_mod_cast this
      simpa using this
    have heps5 : ((2 ^ (60 * d) : Nat) : ℝ)⁻¹ ≤ (cos15Delta d (k + 2) : ℝ) ^ 5 := by
      have h5 : ((2 ^ (60 * d) : Nat) : ℝ) = ((2 ^ (12 * d) : Nat) : ℝ) ^ 5 := by
        push_cast; rw [← pow_mul]; congr 1; ring
      rw [h5, ← inv_pow]
      exact pow_le_pow_left₀ (by positivity) heps 5
    have hn_le_5 : (A : ℝ) ≤ (n : ℝ) * (cos15Delta d (k + 2) : ℝ) ^ 5 := by
      have hpos60 : (0 : ℝ) < ((2 ^ (60 * d) : Nat) : ℝ) := by positivity
      calc (A : ℝ) ≤ (n : ℝ) * ((2 ^ (60 * d) : Nat) : ℝ)⁻¹ := by
            rw [← div_eq_mul_inv, le_div_iff₀ hpos60]
            exact hA_le_n
        _ ≤ (n : ℝ) * (cos15Delta d (k + 2) : ℝ) ^ 5 :=
            mul_le_mul_of_nonneg_left heps5 (Nat.cast_nonneg n)
    have hK_mul : (n : ℝ) * (cos15Delta d (k + 2) : ℝ) ^ 5 ≤
        (K : ℝ) * (cos15Delta d (k + 2) : ℝ) ^ 2 / 2 := by
      have hsq : 0 ≤ (cos15Delta d (k + 2) : ℝ) ^ 2 / 2 := by positivity
      calc (n : ℝ) * (cos15Delta d (k + 2) : ℝ) ^ 5
          = (2 * (cos15Delta d (k + 2) : ℝ) ^ 3 * (n : ℝ)) * ((cos15Delta d (k + 2) : ℝ) ^ 2 / 2) := by
            ring
        _ ≤ (K : ℝ) * ((cos15Delta d (k + 2) : ℝ) ^ 2 / 2) := mul_le_mul_of_nonneg_right hK_ge hsq
        _ = (K : ℝ) * (cos15Delta d (k + 2) : ℝ) ^ 2 / 2 := by ring
    exact le_trans hn_le_5 hK_mul
  have hexp_le_negA : (1 - (cos15Delta d (k + 2) : ℝ) ^ 2 / 2) ^ K ≤ Real.exp (-(A : ℝ)) := by
    refine le_trans hpow_le (Real.exp_le_exp.mpr ?_)
    linarith
  calc (M : ℝ) * (1 - (cos15Delta d (k + 2) : ℝ) ^ 2 / 2) ^ K
      ≤ (M : ℝ) * Real.exp (-(A : ℝ)) := mul_le_mul_of_nonneg_left hexp_le_negA (Nat.cast_nonneg M)
    _ < Real.exp (A : ℝ) * Real.exp (-(A : ℝ)) := mul_lt_mul_of_pos_right hM_lt (Real.exp_pos _)
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

private theorem eq16_tail_bound {d n k : Nat} (hd : 2 ≤ d) (hn : 2 ^ (60 * d) ≤ n) :
    Real.exp (-(n : ℝ) * (cos15Delta d (k + 2) : ℝ) ^ 4 / 2) ≤ (cos15Delta d (k + 2) : ℝ) / 4 := by
  have hE := nat_exp12_bound d hd
  have hE_r : ((12 * d + 2 : Nat) : ℝ) ≤ (n : ℝ) * (cos15Delta d (k + 2) : ℝ) ^ 4 / 2 := by
    have heps : ((2 ^ (12 * d) : Nat) : ℝ)⁻¹ ≤ (cos15Delta d (k + 2) : ℝ) := by
      have := cos15Eps_le_cos15Delta d (k + 2)
      dsimp only [cos15Eps] at this
      have : ((1 / ((2 ^ (12 * d) : Nat) : ℚ) : ℚ) : ℝ) ≤ (cos15Delta d (k + 2) : ℝ) := by
        exact_mod_cast this
      simpa using this
    have h4 : ((2 ^ (48 * d) : Nat) : ℝ)⁻¹ ≤ (cos15Delta d (k + 2) : ℝ) ^ 4 := by
      have h48 : ((2 ^ (48 * d) : Nat) : ℝ) = ((2 ^ (12 * d) : Nat) : ℝ) ^ 4 := by
        push_cast; rw [← pow_mul]; congr 1; ring
      rw [h48, ← inv_pow]
      exact pow_le_pow_left₀ (by positivity) heps 4
    have hn_r : ((2 ^ (60 * d) : Nat) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpow_nat : 2 ^ (12 * d - 1) * (2 ^ (48 * d) * 2) = 2 ^ (60 * d) := by
      rw [Nat.mul_comm (2 ^ (48 * d)) 2, ← Nat.pow_succ', ← Nat.pow_add]
      congr 1; omega
    have hpow : ((2 ^ (12 * d - 1) : Nat) : ℝ) ≤
        ((2 ^ (60 * d) : Nat) : ℝ) / (((2 ^ (48 * d) : Nat) : ℝ) * 2) := by
      have hpos : (0 : ℝ) < ((2 ^ (48 * d) : Nat) : ℝ) * 2 := by positivity
      rw [le_div_iff₀ hpos]
      exact_mod_cast hpow_nat.le
    have h12_r : ((12 * d + 2 : Nat) : ℝ) ≤ ((2 ^ (12 * d - 1) : Nat) : ℝ) := by exact_mod_cast hE
    have hpos48 : (0 : ℝ) < ((2 ^ (48 * d) : Nat) : ℝ) := by positivity
    calc ((12 * d + 2 : Nat) : ℝ)
        ≤ ((2 ^ (12 * d - 1) : Nat) : ℝ) := h12_r
      _ ≤ ((2 ^ (60 * d) : Nat) : ℝ) / (((2 ^ (48 * d) : Nat) : ℝ) * 2) := hpow
      _ ≤ (n : ℝ) / (((2 ^ (48 * d) : Nat) : ℝ) * 2) := div_le_div_of_nonneg_right hn_r (by positivity)
      _ = (n : ℝ) * ((2 ^ (48 * d) : Nat) : ℝ)⁻¹ / 2 := by ring
      _ ≤ (n : ℝ) * (cos15Delta d (k + 2) : ℝ) ^ 4 / 2 := by
          refine div_le_div_of_nonneg_right ?_ (by norm_num)
          exact mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg n)
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h2E : (2 : ℝ) ^ (12 * d + 2) ≤ Real.exp ((n : ℝ) * (cos15Delta d (k + 2) : ℝ) ^ 4 / 2) := by
    calc (2 : ℝ) ^ (12 * d + 2)
        ≤ (Real.exp 1) ^ (12 * d + 2) := pow_le_pow_left₀ (by norm_num) he2 _
      _ = Real.exp ((12 * d + 2 : Nat) : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ Real.exp ((n : ℝ) * (cos15Delta d (k + 2) : ℝ) ^ 4 / 2) := Real.exp_le_exp.mpr hE_r
  have hinv : Real.exp (-(n : ℝ) * (cos15Delta d (k + 2) : ℝ) ^ 4 / 2) ≤
      ((2 : ℝ) ^ (12 * d + 2))⁻¹ := by
    rw [show -(n : ℝ) * (cos15Delta d (k + 2) : ℝ) ^ 4 / 2 =
        -((n : ℝ) * (cos15Delta d (k + 2) : ℝ) ^ 4 / 2) by ring, Real.exp_neg]
    exact (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr h2E
  have heps4 : ((2 : ℝ) ^ (12 * d + 2))⁻¹ = (cos15Eps d : ℝ) / 4 := by
    dsimp only [cos15Eps]
    push_cast
    rw [pow_add, show (2 : ℝ) ^ 2 = 4 by norm_num]
    ring
  have hδ : (cos15Eps d : ℝ) / 4 ≤ (cos15Delta d (k + 2) : ℝ) / 4 := by
    have := cos15Eps_le_cos15Delta d (k + 2)
    have : (cos15Eps d : ℝ) ≤ (cos15Delta d (k + 2) : ℝ) := by exact_mod_cast this
    linarith
  exact le_trans hinv (heps4 ▸ hδ)

/-- Stopping-time martingale state for `Claim 2.9` tracking `(t, z, goodCount, hitCount, rem)`. -/
structure Claim29State (n r w : Nat) where
  t : Nat
  z : Fin n → Mat r w
  goodCount : Nat
  hitCount : Nat
  rem : Nat

/-- **COS15 Claim 2.9:** For normalized depth-`≤ (k + 2)` `Fstar` of size `≤ M`, with
probability at most `exp(-n * δ^4 / 2)` over `pref ∼ D_{k+1}^n` there are at least
`T = ⌊32 * δ^2 * n⌋` good rounds. -/
theorem claim2_9_good_rounds_tail {d n k M : Nat} {Fstar : MonMajCircuit} (hd : 2 ≤ d) (hk : k + 2 ≤ d)
    (hn : 2 ^ (60 * d) ≤ n) (hM : M ≤ 2 ^ (n / 2 ^ (60 * d)))
    (hF_wf : Fstar.WellFormed) (hF_vc : Fstar.varCount = (k + 2) * (n * cos15N d n (k + 1)))
    (hF_dep : Fstar.depth ≤ k + 2) (hF_sz : Fstar.size ≤ M)
    (hF_ninput : ∀ idx, Fstar.gates[Fstar.output]? ≠ some (.input idx))
    (hIH : (∀ H : MonMajCircuit, H.WellFormed → H.varCount = (k + 2) * cos15N d n (k + 1) →
      H.depth ≤ k + 1 → H.size ≤ M →
      (cos15LevelDists (d := d) (n := n) (le_trans Nat.one_le_two_pow hn) (k + 1) (by omega)).yes.prob
          (fun x => H.eval (encodeMat x)) +
        (cos15LevelDists (d := d) (n := n) (le_trans Nat.one_le_two_pow hn) (k + 1) (by omega)).no.prob
          (fun y => !(H.eval (encodeMat y))) ≤ 1 + cos15Delta d (k + 2)) ∧
      (∀ H : MonMajCircuit, H.WellFormed → H.varCount = (k + 2) * cos15N d n (k + 1) →
      H.depth ≤ k + 1 → H.size ≤ M →
      (cos15LevelDists (d := d) (n := n) (le_trans Nat.one_le_two_pow hn) (k + 1)
          (by omega)).yesPrime.prob (fun x => H.eval (encodeMat x)) +
        (cos15LevelDists (d := d) (n := n) (le_trans Nat.one_le_two_pow hn) (k + 1)
          (by omega)).noPrime.prob (fun y => !(H.eval (encodeMat y))) ≤ 1 + cos15Delta d (k + 2))) :
    let hn1 : 1 ≤ n := le_trans Nat.one_le_two_pow hn
    let prev := cos15LevelDists (d := d) (n := n) hn1 (k + 1) (by omega)
    let δ : ℚ := cos15Delta d (k + 2)
    let T_cap : Nat := (32 * 7 ^ (2 * k) * n) / 2 ^ (24 * d)
    (((cos15SectionDist prev).iidVec n).prob (fun pref =>
      decide (T_cap ≤ (Finset.univ.filter fun t : Fin n =>
        isGoodPrefix prev Fstar t.val pref = true).card)) : ℝ) ≤
      Real.exp (-(n : ℝ) * (δ : ℝ) ^ 4 / 2) := by
  intro hn1 prev δ T_cap
  let r := k + 2
  let w := cos15N d n (k + 1)
  let C := Mat r w
  let sec := cos15SectionDist prev
  let pSec : C → ℝ := fun c => (sec.probAtom c : ℝ)
  let K_cap : Nat := (2 * 7 ^ (3 * k) * n + 2 ^ (36 * d) - 1) / 2 ^ (36 * d)
  have hT_pos : 1 ≤ T_cap := by
    rw [Nat.le_div_iff_mul_le Nat.one_le_two_pow]
    have hpow : 2 ^ (24 * d) ≤ n := le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hn
    have h7 : 1 ≤ 7 ^ (2 * k) := Nat.pow_pos (by decide)
    calc 1 * 2 ^ (24 * d) = 2 ^ (24 * d) := Nat.one_mul _
      _ ≤ n := hpow
      _ ≤ 32 * 7 ^ (2 * k) * n := by
          have : 1 ≤ 32 * 7 ^ (2 * k) := by omega
          exact Nat.le_mul_of_pos_left n this
  have hT_ub : (T_cap : ℝ) ≤ 32 * (δ : ℝ) ^ 2 * (n : ℝ) := by
    have hmul : T_cap * 2 ^ (24 * d) ≤ 32 * 7 ^ (2 * k) * n :=
      Nat.div_mul_le_self _ (2 ^ (24 * d))
    have hmul_r : (T_cap : ℝ) * ((2 ^ (12 * d) : Nat) : ℝ) ^ 2 ≤
        32 * ((7 ^ k : Nat) : ℝ) ^ 2 * (n : ℝ) := by
      have h2k : (7 ^ (2 * k) : Nat) = (7 ^ k) ^ 2 := by rw [← Nat.pow_mul, Nat.mul_comm 2 k]
      have h2d : (2 ^ (24 * d) : Nat) = (2 ^ (12 * d)) ^ 2 := by rw [← Nat.pow_mul]; congr 1; ring
      have := hmul; rw [h2k, h2d] at this; exact_mod_cast this
    dsimp only [δ, cos15Delta, cos15Eps]
    simp only [Nat.add_sub_cancel, Rat.cast_mul, Rat.cast_natCast, Rat.cast_div, Rat.cast_one]
    have hpos : (0 : ℝ) < (((2 ^ (12 * d) : Nat) : ℝ)) ^ 2 := by positivity
    calc (T_cap : ℝ)
        ≤ (32 * (((7 ^ k : Nat) : ℝ)) ^ 2 * (n : ℝ)) / (((2 ^ (12 * d) : Nat) : ℝ)) ^ 2 := by
          rw [le_div_iff₀ hpos]; exact hmul_r
      _ = 32 * ((((7 ^ k : Nat) : ℝ) * (1 / ((2 ^ (12 * d) : Nat) : ℝ))) ^ 2) * (n : ℝ) := by ring
  have hT_lb : 32 * (δ : ℝ) ^ 2 * (n : ℝ) - 1 < (T_cap : ℝ) := by
    have hdiv := Nat.div_add_mod (32 * 7 ^ (2 * k) * n) (2 ^ (24 * d))
    have hmod := Nat.mod_lt (32 * 7 ^ (2 * k) * n) (Nat.one_le_two_pow (n := 24 * d))
    have hlt : 32 * 7 ^ (2 * k) * n < (T_cap + 1) * 2 ^ (24 * d) := by
      dsimp only [T_cap]
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm _ (2 ^ (24 * d))]
      omega
    have h2k : (7 ^ (2 * k) : Nat) = (7 ^ k) ^ 2 := by rw [← Nat.pow_mul, Nat.mul_comm 2 k]
    have h2d : (2 ^ (24 * d) : Nat) = (2 ^ (12 * d)) ^ 2 := by rw [← Nat.pow_mul]; congr 1; ring
    rw [h2k, h2d] at hlt
    have hlt_r : 32 * ((7 ^ k : Nat) : ℝ) ^ 2 * (n : ℝ) <
        ((T_cap : ℝ) + 1) * ((2 ^ (12 * d) : Nat) : ℝ) ^ 2 := by
      exact_mod_cast hlt
    have hpos : (0 : ℝ) < ((2 ^ (12 * d) : Nat) : ℝ) ^ 2 := by positivity
    dsimp only [δ, cos15Delta, cos15Eps]
    simp only [Nat.add_sub_cancel, Rat.cast_mul, Rat.cast_natCast, Rat.cast_div, Rat.cast_one]
    have hdiv_lt : 32 * ((7 ^ k : Nat) : ℝ) ^ 2 * (n : ℝ) / ((2 ^ (12 * d) : Nat) : ℝ) ^ 2 <
        (T_cap : ℝ) + 1 :=
      (div_lt_iff₀ hpos).mpr hlt_r
    calc 32 * ((((7 ^ k : Nat) : ℝ) * (1 / ((2 ^ (12 * d) : Nat) : ℝ))) ^ 2) * (n : ℝ) - 1
        = 32 * ((7 ^ k : Nat) : ℝ) ^ 2 * (n : ℝ) / ((2 ^ (12 * d) : Nat) : ℝ) ^ 2 - 1 := by ring
      _ < (T_cap : ℝ) := by linarith
  have hK_ub : (K_cap : ℝ) < 2 * (δ : ℝ) ^ 3 * (n : ℝ) + 1 := by
    have hlt : K_cap * 2 ^ (36 * d) < 2 * 7 ^ (3 * k) * n + 2 ^ (36 * d) := by
      have hm := Nat.div_mul_le_self (2 * 7 ^ (3 * k) * n + 2 ^ (36 * d) - 1) (2 ^ (36 * d))
      have hp : 1 ≤ 2 ^ (36 * d) := Nat.one_le_two_pow
      dsimp only [K_cap]
      omega
    have h3k : (7 ^ (3 * k) : Nat) = (7 ^ k) ^ 3 := by rw [← Nat.pow_mul, Nat.mul_comm 3 k]
    have h3d : (2 ^ (36 * d) : Nat) = (2 ^ (12 * d)) ^ 3 := by rw [← Nat.pow_mul]; congr 1; ring
    rw [h3k, h3d] at hlt
    have hlt_r : (K_cap : ℝ) * ((2 ^ (12 * d) : Nat) : ℝ) ^ 3 <
        2 * ((7 ^ k : Nat) : ℝ) ^ 3 * (n : ℝ) + ((2 ^ (12 * d) : Nat) : ℝ) ^ 3 := by
      exact_mod_cast hlt
    have hpos : (0 : ℝ) < ((2 ^ (12 * d) : Nat) : ℝ) ^ 3 := by positivity
    dsimp only [δ, cos15Delta, cos15Eps]
    simp only [Nat.add_sub_cancel, Rat.cast_mul, Rat.cast_natCast, Rat.cast_div, Rat.cast_one]
    have hdiv_lt : (K_cap : ℝ) <
        (2 * ((7 ^ k : Nat) : ℝ) ^ 3 * (n : ℝ) + ((2 ^ (12 * d) : Nat) : ℝ) ^ 3) /
          ((2 ^ (12 * d) : Nat) : ℝ) ^ 3 :=
      (lt_div_iff₀ hpos).mpr hlt_r
    have hr_eq : (2 * ((7 ^ k : Nat) : ℝ) ^ 3 * (n : ℝ) + ((2 ^ (12 * d) : Nat) : ℝ) ^ 3) /
          ((2 ^ (12 * d) : Nat) : ℝ) ^ 3 =
        2 * (((7 ^ k : Nat) : ℝ) * (1 / ((2 ^ (12 * d) : Nat) : ℝ))) ^ 3 * (n : ℝ) + 1 := by
      rw [add_div, div_self hpos.ne']
      congr 1; ring
    exact hr_eq ▸ hdiv_lt
  have hδ4 : δ ≤ 1 / 4 := le_trans (cos15Delta_le_inv256 hd hk) (by norm_num)
  have hδ_le_256 : (δ : ℝ) ≤ 1 / 256 := by
    have hq : δ ≤ 1 / 256 := cos15Delta_le_inv256 hd hk
    have hr : ((δ : ℚ) : ℝ) ≤ ((1 / 256 : ℚ) : ℝ) := by exact_mod_cast hq
    simpa using hr
  have hδ_pos : 0 < (δ : ℝ) := by dsimp only [δ, cos15Delta, cos15Eps]; positivity
  let isActive : Claim29State n r w → Bool := fun s =>
    decide (s.t < n ∧ 0 < s.rem) && isGoodPrefix prev Fstar s.t s.z
  let isHit : Claim29State n r w → C → Bool := fun s c =>
    decide ((liveChildCount Fstar k (s.t + 1) (setSection s.z s.t c) : ℚ) ≤
      (1 - δ ^ 2 / 2) * (liveChildCount Fstar k s.t s.z : ℚ))
  let step : Claim29State n r w → C → Claim29State n r w := fun s c =>
    let nextZ := setSection s.z s.t c
    if isActive s then
      { t := s.t + 1
        z := nextZ
        goodCount := s.goodCount + 1
        hitCount := s.hitCount + if isHit s c then 1 else 0
        rem := s.rem - 1 }
    else
      { t := s.t + 1
        z := nextZ
        goodCount := s.goodCount
        hitCount := s.hitCount
        rem := s.rem }
  let hitProb : Claim29State n r w → ℝ := fun s =>
    ∑ c : C, pSec c * (if isHit s c then 1 else 0)
  let Δ : Claim29State n r w → C → ℝ := fun s c =>
    if isActive s then hitProb s - (if isHit s c then 1 else 0) else 0
  have hw0 : ∀ (_s : Claim29State n r w) (c : C), 0 ≤ pSec c := fun _ c => by
    dsimp only [pSec]; exact_mod_cast sec.probAtom_nonneg c
  have hw1 : ∀ (_s : Claim29State n r w), ∑ c : C, pSec c = 1 := fun _ => by
    dsimp only [pSec]; exact_mod_cast sec.sum_probAtom
  have hmean : ∀ s, ∑ c : C, pSec c * Δ s c = 0 := by
    intro s
    by_cases ha : isActive s = true
    · simp only [Δ, ha, ↓reduceIte, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        hw1 s, one_mul]
      dsimp only [hitProb]
      ring
    · simp [Δ, ha]
  have hbnd : ∀ s c, |Δ s c| ≤ 1 := by
    intro s c
    by_cases ha : isActive s = true
    · simp only [Δ, ha, ↓reduceIte]
      have hp0 : 0 ≤ hitProb s :=
        Finset.sum_nonneg fun c' _ => mul_nonneg (hw0 s c') (by split_ifs <;> norm_num)
      have hp1 : hitProb s ≤ 1 := by
        calc hitProb s ≤ ∑ c' : C, pSec c' * 1 :=
              Finset.sum_le_sum fun c' _ =>
                mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) (hw0 s c')
          _ = 1 := by simp [hw1 s]
      have hind0 : 0 ≤ (if isHit s c then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      have hind1 : (if isHit s c then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
      rw [abs_le]
      constructor <;> linarith
    · simp [Δ, ha]
  have hrem : ∀ s, (∀ c, Δ s c = 0) ∨ (∀ c, (step s c).rem + 1 ≤ s.rem) := by
    intro s
    by_cases ha : isActive s = true
    · right
      intro c
      simp only [step, ha, ↓reduceIte]
      simp only [isActive, Bool.and_eq_true, decide_eq_true_eq] at ha
      omega
    · left
      intro c
      simp [Δ, ha]
  have hrem_stop : ∀ s c, (∀ c', Δ s c' = 0) → (step s c).rem ≤ s.rem := by
    intro s c _
    dsimp only [step]
    split_ifs <;> dsimp only <;> omega
  have hhit_ge : ∀ s, isActive s = true → (δ : ℝ) / 4 ≤ hitProb s := by
    intro s ha
    have hgood : isGoodPrefix prev Fstar s.t s.z = true := by
      simp only [isActive, Bool.and_eq_true] at ha; exact ha.2
    have hc28 := claim2_8_symmetric hn1 prev Fstar hF_wf hF_vc hF_dep hF_sz hF_ninput hδ4 hIH s.t s.z hgood
    have hc28_r : (δ : ℝ) / 4 ≤ (sec.prob (fun c => isHit s c) : ℝ) := by exact_mod_cast hc28
    have hp_eq : (sec.prob (fun c => isHit s c) : ℝ) = hitProb s := by
      unfold FinDist.prob
      rw [sec.expect_eq_sum_probAtom]
      dsimp only [hitProb, pSec]
      simp only [Rat.cast_sum, Rat.cast_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      split_ifs <;> simp
    rwa [← hp_eq]
  let s₀ : Claim29State n r w :=
    { t := 0, z := fun _ => zeroMat r w, goodCount := 0, hitCount := 0, rem := T_cap }
  have heq14 := eq14_drop_bound hd hk hn hM rfl
  let η : ℝ := (29 / 5 : ℝ) * (δ : ℝ) ^ 3 * (n : ℝ)
  have hη_pos : 0 < η := by positivity
  have hmargin : η ≤ (T_cap : ℝ) * ((δ : ℝ) / 4) - (K_cap : ℝ) := by
    have hn_min : (2 : ℝ) ^ 48 ≤ (δ : ℝ) ^ 3 * (n : ℝ) := by
      have heps : ((2 ^ (12 * d) : Nat) : ℝ)⁻¹ ≤ (δ : ℝ) := by
        have := cos15Eps_le_cos15Delta d (k + 2)
        dsimp only [cos15Eps] at this
        have : ((1 / ((2 ^ (12 * d) : Nat) : ℚ) : ℚ) : ℝ) ≤ (δ : ℝ) := by exact_mod_cast this
        simpa using this
      have h3 : ((2 ^ (36 * d) : Nat) : ℝ)⁻¹ ≤ (δ : ℝ) ^ 3 := by
        have h36n : (2 ^ (36 * d) : Nat) = (2 ^ (12 * d)) ^ 3 := by
          rw [← Nat.pow_mul]; congr 1; ring
        have h36 : ((2 ^ (36 * d) : Nat) : ℝ) = ((2 ^ (12 * d) : Nat) : ℝ) ^ 3 := by
          exact_mod_cast h36n
        rw [h36, ← inv_pow]
        exact pow_le_pow_left₀ (by positivity) heps 3
      have hn_r : (2 : ℝ) ^ (60 * d) ≤ (n : ℝ) := by exact_mod_cast hn
      have h24 : (2 : ℝ) ^ 48 ≤ (2 : ℝ) ^ (24 * d) := by
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      have hdiv24 : (2 : ℝ) ^ (24 * d) = (2 : ℝ) ^ (60 * d) * ((2 ^ (36 * d) : Nat) : ℝ)⁻¹ := by
        push_cast
        have h60 : 60 * d = 24 * d + 36 * d := by omega
        rw [h60, pow_add]
        have hpos36 : (0 : ℝ) < (2 : ℝ) ^ (36 * d) := by positivity
        rw [mul_assoc, mul_inv_cancel₀ hpos36.ne', mul_one]
      calc (2 : ℝ) ^ 48 ≤ (2 : ℝ) ^ (24 * d) := h24
        _ = (2 : ℝ) ^ (60 * d) * ((2 ^ (36 * d) : Nat) : ℝ)⁻¹ := hdiv24
        _ ≤ (n : ℝ) * (δ : ℝ) ^ 3 := by
            refine mul_le_mul hn_r h3 (by positivity) (by positivity)
        _ = (δ : ℝ) ^ 3 * (n : ℝ) := by ring
    have hT_mul : 8 * (δ : ℝ) ^ 3 * (n : ℝ) - (δ : ℝ) / 4 ≤ (T_cap : ℝ) * ((δ : ℝ) / 4) := by
      have hm := mul_le_mul_of_nonneg_right hT_lb.le (by positivity : 0 ≤ (δ : ℝ) / 4)
      nlinarith
    have hpow48 : (10 : ℝ) ≤ (δ : ℝ) ^ 3 * (n : ℝ) := le_trans (by norm_num) hn_min
    dsimp only [η]
    linarith [hK_ub, hδ_le_256]
  -- Track trajectory invariants across prefixes `0 .. n`
  have hinv_all : ∀ (ω : Fin n → C) (m : Nat) (hm : m ≤ n),
      let prefm : Fin m → C := fun j => ω ⟨j.val, lt_of_lt_of_le j.isLt hm⟩
      let sm := runSeqStep step s₀ prefm
      sm.t = m ∧
      (∀ j : Fin n, j.val < m → sm.z j = ω j) ∧
      sm.goodCount + sm.rem = T_cap ∧
      (sm.goodCount : ℝ) * ((δ : ℝ) / 4) - (sm.hitCount : ℝ) ≤ martSum step Δ s₀ prefm ∧
      sm.hitCount ≤ K_cap ∧
      (liveChildCount Fstar k sm.t sm.z : ℝ) ≤ (M : ℝ) * (1 - (δ : ℝ) ^ 2 / 2) ^ sm.hitCount ∧
      sm.goodCount = min T_cap (Finset.univ.filter fun j : Fin m =>
        isGoodPrefix prev Fstar j.val (fun i =>
          if hi : i.val < j.val then ω ⟨i.val, lt_trans hi (lt_of_lt_of_le j.isLt hm)⟩
          else zeroMat r w) = true).card := by
    intro ω m
    induction m with
    | zero =>
        intro _
        simp only [runSeqStep, martSum, s₀, Nat.zero_add]
        refine ⟨trivial, fun j hj => absurd hj (Nat.not_lt_zero _), trivial, by norm_num,
          Nat.zero_le K_cap, ?_, ?_⟩
        · simp only [pow_zero, mul_one]
          have hle_M : liveChildCount Fstar k 0 (fun (_ : Fin n) => zeroMat r w) ≤ M := by
            dsimp only [liveChildCount]
            cases hgt : Fstar.gates[Fstar.output]? with
            | none => exact Nat.zero_le M
            | some g =>
                cases g with
                | const _ | input _ => exact Nat.zero_le M
                | thr thr srcs =>
                    have hgo : Fstar.gates[Fstar.output]'hF_wf.1 = .thr thr srcs := by
                      rw [List.getElem?_eq_getElem hF_wf.1] at hgt
                      exact Option.some.inj hgt
                    have hmem : Fstar.gates[Fstar.output]'hF_wf.1 ∈ Fstar.gates :=
                      List.getElem_mem hF_wf.1
                    have hgate_sz : (Fstar.gates[Fstar.output]'hF_wf.1).size = srcs.length := by
                      rw [hgo]; rfl
                    have hsrcs_le : srcs.length ≤ Fstar.size := by
                      suffices hfold : ∀ (gs : List MonMajGateOp) (init : Nat) (g0 : MonMajGateOp),
                          g0 ∈ gs → init + g0.size ≤ gs.foldl (fun acc g => acc + g.size) init by
                        have := hfold Fstar.gates 0 (Fstar.gates[Fstar.output]'hF_wf.1) hmem
                        simpa [MonMajCircuit.size, hgate_sz] using this
                      intro gs
                      induction gs with
                      | nil => intro _ _ h; cases h
                      | cons a l ihl =>
                          intro init g0 hg0
                          rw [List.foldl_cons]
                          rcases List.mem_cons.mp hg0 with rfl | hmem'
                          · suffices hge : ∀ (ll : List MonMajGateOp) (acc0 : Nat),
                                acc0 ≤ ll.foldl (fun acc g => acc + g.size) acc0 from
                              hge l (init + g0.size)
                            intro ll
                            induction ll with
                            | nil => intro acc0; exact le_rfl
                            | cons b bs ihb =>
                                intro acc0; rw [List.foldl_cons]
                                exact le_trans (Nat.le_add_right _ _) (ihb _)
                          · exact le_trans (by omega) (ihl (init + a.size) g0 hmem')
                    exact le_trans (List.length_filter_le _ _) (le_trans hsrcs_le hF_sz)
          exact_mod_cast hle_M
        · simp
    | succ m ih =>
        intro hm
        have hm' : m ≤ n := by omega
        obtain ⟨ht_m, hz_m, hrem_m, hmart_m, hhit_m, hlive_m, hgc_m⟩ := ih hm'
        let prefm : Fin m → C := fun j => ω ⟨j.val, lt_of_lt_of_le j.isLt hm'⟩
        let prefm1 : Fin (m + 1) → C := fun j => ω ⟨j.val, lt_of_lt_of_le j.isLt hm⟩
        have hcast_eq : (fun j : Fin m => prefm1 j.castSucc) = prefm := rfl
        have hlast_eq : prefm1 (Fin.last m) = ω ⟨m, hm⟩ := rfl
        let sm := runSeqStep step s₀ prefm
        let sm1 := runSeqStep step s₀ prefm1
        have hsm1_eq : sm1 = step sm (ω ⟨m, hm⟩) := by
          change step (runSeqStep step s₀ (fun j : Fin m => prefm1 j.castSucc)) (prefm1 (Fin.last m)) = _
          rw [hcast_eq, hlast_eq]
        have hmart1_eq : martSum step Δ s₀ prefm1 = martSum step Δ s₀ prefm + Δ sm (ω ⟨m, hm⟩) := by
          change martSum step Δ s₀ (fun j : Fin m => prefm1 j.castSucc) +
              Δ (runSeqStep step s₀ (fun j : Fin m => prefm1 j.castSucc)) (prefm1 (Fin.last m)) = _
          rw [hcast_eq, hlast_eq]
        have hz1 : ∀ j : Fin n, j.val < m + 1 → sm1.z j = ω j := by
          intro j hj
          rw [hsm1_eq]
          have hzt : (step sm (ω ⟨m, hm⟩)).z = setSection sm.z sm.t (ω ⟨m, hm⟩) := by
            dsimp only [step]; split_ifs <;> rfl
          rw [hzt, ht_m]
          dsimp only [setSection]
          by_cases hjm : j.val = m
          · simp [show j = ⟨m, hm⟩ from Fin.ext hjm]
          · simp [hjm]; exact hz_m j (by omega)
        have hgood_agree : isGoodPrefix prev Fstar m sm.z =
            isGoodPrefix prev Fstar m (fun i => if hi : i.val < m then ω ⟨i.val, lt_trans hi hm⟩ else zeroMat r w) := by
          dsimp only [isGoodPrefix]
          congr 1
          refine propext (and_congr_right fun _ => ?_)
          have hsec_eq : ∀ (x : Mat r w) (fill : Bool),
              sectionsMat (holeSections m sm.z x fill) =
              sectionsMat (holeSections m (fun i => if hi : i.val < m then
                ω ⟨i.val, lt_trans hi hm⟩ else zeroMat r w) x fill) := by
            intro x fill
            funext r' j'
            dsimp only [sectionsMat, holeSections]
            by_cases hwn : 0 < w
            · simp only [hwn, ↓reduceDIte]
              by_cases hlt : j'.val / w < m
              · simp only [hlt, ↓reduceIte, ↓reduceDIte]
                exact congrFun (congrFun (hz_m ⟨j'.val / w, (Nat.div_lt_iff_lt_mul hwn).mpr j'.isLt⟩ hlt)
                  r') ⟨j'.val % w, Nat.mod_lt _ hwn⟩
              · simp only [hlt, ↓reduceIte]
            · simp only [hwn, ↓reduceDIte]
          simp_rw [hsec_eq]
        have hgc_step :
            (Finset.univ.filter fun j : Fin (m + 1) =>
              isGoodPrefix prev Fstar j.val (fun i =>
                if hi : i.val < j.val then ω ⟨i.val, lt_trans hi (lt_of_lt_of_le j.isLt hm)⟩
                else zeroMat r w) = true).card =
            (Finset.univ.filter fun j : Fin m =>
              isGoodPrefix prev Fstar j.val (fun i =>
                if hi : i.val < j.val then ω ⟨i.val, lt_trans hi (lt_of_lt_of_le j.isLt hm')⟩
                else zeroMat r w) = true).card +
            if isGoodPrefix prev Fstar m (fun i =>
              if hi : i.val < m then ω ⟨i.val, lt_trans hi hm⟩ else zeroMat r w) = true then 1 else 0 := by
          rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
          congr 1
        by_cases ha : isActive sm = true
        · have ht_step : sm1.t = m + 1 := by
            rw [hsm1_eq]; dsimp only [step]; simp only [ha, ↓reduceIte]; exact congrArg (· + 1) ht_m
          have hrem_pos : 0 < sm.rem := by
            simp only [isActive, Bool.and_eq_true, decide_eq_true_eq] at ha; exact ha.1.2
          change sm.goodCount + sm.rem = T_cap at hrem_m
          change sm.hitCount ≤ K_cap at hhit_m
          change sm.goodCount = min T_cap _ at hgc_m
          have hrem_step : sm1.goodCount + sm1.rem = T_cap := by
            rw [hsm1_eq]; dsimp only [step]; simp only [ha, ↓reduceIte]; omega
          have hgc_lt : sm.goodCount < T_cap := by omega
          have hgood_sm : isGoodPrefix prev Fstar m sm.z = true := by
            simp only [isActive, Bool.and_eq_true] at ha
            change sm.t = m at ht_m
            rw [← ht_m]; exact ha.2
          have hnotK : sm.hitCount < K_cap := by
            by_contra hc
            have hKeq : sm.hitCount = K_cap := by omega
            rw [hKeq] at hlive_m
            have hlt1 : (liveChildCount Fstar k sm.t sm.z : ℝ) < 1 := lt_of_le_of_lt hlive_m heq14
            have hl0 : liveChildCount Fstar k sm.t sm.z = 0 := by
              by_contra h0
              have : (1 : ℝ) ≤ (liveChildCount Fstar k sm.t sm.z : ℝ) := by
                exact_mod_cast Nat.pos_of_ne_zero h0
              linarith
            have hf := eval_const_of_no_live prev Fstar hF_wf hF_dep hF_ninput sm.t sm.z hl0
            dsimp only [isActive] at ha
            rw [hf] at ha
            simp at ha
          have hmart_step : (sm1.goodCount : ℝ) * ((δ : ℝ) / 4) - (sm1.hitCount : ℝ) ≤
              martSum step Δ s₀ prefm1 := by
            rw [hsm1_eq, hmart1_eq]
            dsimp only [step, Δ]
            simp only [ha, ↓reduceIte]
            have hhg := hhit_ge sm ha
            push_cast
            nlinarith
          have hhit_step : sm1.hitCount ≤ K_cap := by
            rw [hsm1_eq]; dsimp only [step]; simp only [ha, ↓reduceIte]
            split_ifs <;> omega
          have hlive_step : (liveChildCount Fstar k sm1.t sm1.z : ℝ) ≤
              (M : ℝ) * (1 - (δ : ℝ) ^ 2 / 2) ^ sm1.hitCount := by
            rw [hsm1_eq]; dsimp only [step]; simp only [ha, ↓reduceIte]
            by_cases hhit : isHit sm (ω ⟨m, hm⟩) = true
            · simp only [hhit, ↓reduceIte]
              dsimp only [isHit] at hhit
              rw [decide_eq_true_eq] at hhit
              have hhit_r : (liveChildCount Fstar k (sm.t + 1) (setSection sm.z sm.t (ω ⟨m, hm⟩)) : ℝ) ≤
                  (1 - (δ : ℝ) ^ 2 / 2) * (liveChildCount Fstar k sm.t sm.z : ℝ) := by
                exact_mod_cast hhit
              have hbase_nn : 0 ≤ 1 - (δ : ℝ) ^ 2 / 2 := by nlinarith
              calc (liveChildCount Fstar k (sm.t + 1) (setSection sm.z sm.t (ω ⟨m, hm⟩)) : ℝ)
                  ≤ (1 - (δ : ℝ) ^ 2 / 2) * (liveChildCount Fstar k sm.t sm.z : ℝ) := hhit_r
                _ ≤ (1 - (δ : ℝ) ^ 2 / 2) * ((M : ℝ) * (1 - (δ : ℝ) ^ 2 / 2) ^ sm.hitCount) :=
                    mul_le_mul_of_nonneg_left hlive_m hbase_nn
                _ = (M : ℝ) * (1 - (δ : ℝ) ^ 2 / 2) ^ (sm.hitCount + 1) := by
                    rw [pow_succ]; ring
            · have hhf : isHit sm (ω ⟨m, hm⟩) = false := Bool.eq_false_iff.mpr hhit
              simp only [hhf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
              have hanti : (liveChildCount Fstar k (sm.t + 1) (setSection sm.z sm.t (ω ⟨m, hm⟩)) : ℝ) ≤
                  (liveChildCount Fstar k sm.t sm.z : ℝ) := by
                exact_mod_cast liveChildCount_antitone Fstar k sm.t sm.z (ω ⟨m, hm⟩)
              exact le_trans hanti hlive_m
          have hgc_step' : sm1.goodCount = min T_cap (Finset.univ.filter fun j : Fin (m + 1) =>
              isGoodPrefix prev Fstar j.val (fun i =>
                if hi : i.val < j.val then ω ⟨i.val, lt_trans hi (lt_of_lt_of_le j.isLt hm)⟩
                else zeroMat r w) = true).card := by
            rw [hsm1_eq]; dsimp only [step]; simp only [ha, ↓reduceIte]
            rw [hgc_step, ← hgood_agree, hgood_sm]
            simp only [↓reduceIte]
            omega
          exact ⟨ht_step, hz1, hrem_step, hmart_step, hhit_step, hlive_step, hgc_step'⟩
        · have haf : isActive sm = false := Bool.eq_false_iff.mpr ha
          have ht_step : sm1.t = m + 1 := by
            rw [hsm1_eq]; dsimp only [step]; simp only [haf, Bool.false_eq_true, ↓reduceIte]
            exact congrArg (· + 1) ht_m
          have hrem_step : sm1.goodCount + sm1.rem = T_cap := by
            rw [hsm1_eq]; dsimp only [step]; simp only [haf, Bool.false_eq_true, ↓reduceIte]; exact hrem_m
          have hmart_step : (sm1.goodCount : ℝ) * ((δ : ℝ) / 4) - (sm1.hitCount : ℝ) ≤
              martSum step Δ s₀ prefm1 := by
            rw [hsm1_eq, hmart1_eq]; dsimp only [step, Δ]
            simp only [haf, Bool.false_eq_true, ↓reduceIte, add_zero]; exact hmart_m
          have hhit_step : sm1.hitCount ≤ K_cap := by
            rw [hsm1_eq]; dsimp only [step]; simp only [haf, Bool.false_eq_true, ↓reduceIte]; exact hhit_m
          have hlive_step : (liveChildCount Fstar k sm1.t sm1.z : ℝ) ≤
              (M : ℝ) * (1 - (δ : ℝ) ^ 2 / 2) ^ sm1.hitCount := by
            rw [hsm1_eq]; dsimp only [step]; simp only [haf, Bool.false_eq_true, ↓reduceIte]
            have hanti : (liveChildCount Fstar k (sm.t + 1) (setSection sm.z sm.t (ω ⟨m, hm⟩)) : ℝ) ≤
                (liveChildCount Fstar k sm.t sm.z : ℝ) := by
              exact_mod_cast liveChildCount_antitone Fstar k sm.t sm.z (ω ⟨m, hm⟩)
            exact le_trans hanti hlive_m
          have hgc_step' : sm1.goodCount = min T_cap (Finset.univ.filter fun j : Fin (m + 1) =>
              isGoodPrefix prev Fstar j.val (fun i =>
                if hi : i.val < j.val then ω ⟨i.val, lt_trans hi (lt_of_lt_of_le j.isLt hm)⟩
                else zeroMat r w) = true).card := by
            rw [hsm1_eq]; dsimp only [step]; simp only [haf, Bool.false_eq_true, ↓reduceIte]
            rw [hgc_step, ← hgood_agree]
            have hm_lt : m < n := hm
            change sm.t = m at ht_m
            change sm.goodCount + sm.rem = T_cap at hrem_m
            change sm.goodCount = min T_cap _ at hgc_m
            have hrem_or : sm.rem = 0 ∨ isGoodPrefix prev Fstar m sm.z = false := by
              simp only [isActive, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_and, not_lt] at haf
              rw [ht_m] at haf
              by_cases hrem0 : sm.rem = 0
              · exact Or.inl hrem0
              · exact Or.inr (haf.resolve_left fun h => absurd (h hm_lt) (by omega))
            rcases hrem_or with hrem0 | hgf
            · have hfull : sm.goodCount = T_cap := by omega
              omega
            · simp only [hgf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
              exact hgc_m
          exact ⟨ht_step, hz1, hrem_step, hmart_step, hhit_step, hlive_step, hgc_step'⟩
  have hsub :
      (Finset.univ.filter fun ω : Fin n → C =>
        T_cap ≤ (Finset.univ.filter fun t : Fin n =>
          isGoodPrefix prev Fstar t.val ω = true).card) ⊆
      (Finset.univ.filter fun ω : Fin n → C => η ≤ martSum step Δ s₀ ω) := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    obtain ⟨_, hz_n, _, hmart_n, hhit_n, _, hgc_n⟩ := hinv_all ω n (le_refl n)
    have hcount_eq : (Finset.univ.filter fun j : Fin n =>
        isGoodPrefix prev Fstar j.val (fun i =>
          if hi : i.val < j.val then ω ⟨i.val, lt_trans hi j.isLt⟩
          else zeroMat r w) = true).card =
        (Finset.univ.filter fun t : Fin n => isGoodPrefix prev Fstar t.val ω = true).card := by
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hg : isGoodPrefix prev Fstar j.val (fun i =>
          if hi : i.val < j.val then ω ⟨i.val, lt_trans hi j.isLt⟩ else zeroMat r w) =
          isGoodPrefix prev Fstar j.val ω := by
        dsimp only [isGoodPrefix]
        congr 1
        refine propext (and_congr_right fun _ => ?_)
        have hsec_eq : ∀ (x : Mat r w) (fill : Bool),
            sectionsMat (holeSections j.val (fun i =>
              if hi : i.val < j.val then ω ⟨i.val, lt_trans hi j.isLt⟩ else zeroMat r w) x fill) =
            sectionsMat (holeSections j.val ω x fill) := by
          intro x fill; funext r' j'; dsimp only [sectionsMat, holeSections]
          by_cases hwn : 0 < w
          · simp only [hwn, ↓reduceDIte]
            by_cases hlt : j'.val / w < j.val
            · simp only [hlt, ↓reduceIte, ↓reduceDIte]
            · simp only [hlt, ↓reduceIte]
          · simp only [hwn, ↓reduceDIte]
        simp_rw [hsec_eq]
      rw [hg]
    have hsn_gc : (runSeqStep step s₀ ω).goodCount = T_cap := by
      have h1 : (runSeqStep step s₀ ω).goodCount = min T_cap (Finset.univ.filter fun j : Fin n =>
          isGoodPrefix prev Fstar j.val (fun i =>
            if hi : i.val < j.val then ω ⟨i.val, lt_trans hi j.isLt⟩
            else zeroMat r w) = true).card := hgc_n
      rw [h1, hcount_eq]
      exact min_eq_left hω
    have hsn_hit : ((runSeqStep step s₀ ω).hitCount : ℝ) ≤ (K_cap : ℝ) := by exact_mod_cast hhit_n
    have hmart_r : (T_cap : ℝ) * ((δ : ℝ) / 4) - (K_cap : ℝ) ≤ martSum step Δ s₀ ω := by
      have hm_r : ((runSeqStep step s₀ ω).goodCount : ℝ) * ((δ : ℝ) / 4) -
          ((runSeqStep step s₀ ω).hitCount : ℝ) ≤ martSum step Δ s₀ ω := hmart_n
      rw [hsn_gc] at hm_r
      linarith
    exact le_trans hmargin hmart_r
  have hprob_sub :
      (sec.iidVec n).prob (fun pref => decide (T_cap ≤ (Finset.univ.filter fun t : Fin n =>
        isGoodPrefix prev Fstar t.val pref = true).card)) ≤
      ∑ ω ∈ (Finset.univ.filter fun ω : Fin n → C => η ≤ martSum step Δ s₀ ω),
        trajWeight step (fun _ c => pSec c) s₀ ω := by
    rw [iidVec_prob_eq_trajWeight sec step s₀ n]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun ω hω => hsub ?_) fun ω _ _ =>
      trajWeight_nonneg step (fun _ c => pSec c) hw0 s₀ ω
    simpa [decide_eq_true_eq] using hω
  have htail := stopped_azuma_hoeffding_tail step (fun _ c => pSec c) Δ Claim29State.rem
    hT_pos hη_pos hw0 hw1 hmean hbnd hrem hrem_stop s₀ (le_refl T_cap) n
  have hexp_le : -(η ^ 2) / (2 * (T_cap : ℝ)) ≤ -(n : ℝ) * (δ : ℝ) ^ 4 / 2 := by
    have hden_pos : 0 < 2 * (T_cap : ℝ) := by positivity
    have hnum : (n : ℝ) * (δ : ℝ) ^ 4 * (T_cap : ℝ) ≤ η ^ 2 := by
      have hT32 : (T_cap : ℝ) ≤ 32 * (δ : ℝ) ^ 2 * (n : ℝ) := hT_ub
      have hn_pos : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hsq : (n : ℝ) * (δ : ℝ) ^ 4 * (32 * (δ : ℝ) ^ 2 * (n : ℝ)) ≤ η ^ 2 := by
        dsimp only [η]
        have hcoef : (32 : ℝ) ≤ (29 / 5 : ℝ) ^ 2 := by norm_num
        have hnonneg : 0 ≤ (δ : ℝ) ^ 6 * (n : ℝ) ^ 2 := by positivity
        nlinarith
      exact le_trans (mul_le_mul_of_nonneg_left hT32 (by positivity)) hsq
    rw [div_le_div_iff₀ hden_pos (by norm_num)]
    linarith
  exact le_trans hprob_sub (le_trans htail (Real.exp_le_exp.mpr hexp_le))

/-- **COS15 Lemma 2.7 (Key Induction Lemma):** If every depth-`≤ (k + 1)` `MonMajCircuit` of size
`≤ M` has advantage at most `δ = 7^k ε` on `(YES_{k+1}, NO_{k+1})` and `(YES'_{k+1}, NO'_{k+1})`,
then every depth-`≤ (k + 2)` `MonMajCircuit` `Fstar` of size `≤ M` over `(k + 2) × N*_{k+2}` has
advantage at most `7 * δ = 7^{k+1} ε` on `(YES*_{k+2}, NO*_{k+2})`. -/
theorem lemma2_7_induction_step {d n k M : Nat} (hd : 2 ≤ d) (hk : k + 2 ≤ d)
    (hn : 2 ^ (60 * d) ≤ n) (hM1 : 1 ≤ M) (hM : M ≤ 2 ^ (n / 2 ^ (60 * d)))
    (hIH : (∀ H : MonMajCircuit, H.WellFormed → H.varCount = (k + 2) * cos15N d n (k + 1) →
      H.depth ≤ k + 1 → H.size ≤ M →
      (cos15LevelDists (d := d) (n := n) (le_trans Nat.one_le_two_pow hn) (k + 1) (by omega)).yes.prob
          (fun x => H.eval (encodeMat x)) +
        (cos15LevelDists (d := d) (n := n) (le_trans Nat.one_le_two_pow hn) (k + 1) (by omega)).no.prob
          (fun y => !(H.eval (encodeMat y))) ≤ 1 + cos15Delta d (k + 2)) ∧
      (∀ H : MonMajCircuit, H.WellFormed → H.varCount = (k + 2) * cos15N d n (k + 1) →
      H.depth ≤ k + 1 → H.size ≤ M →
      (cos15LevelDists (d := d) (n := n) (le_trans Nat.one_le_two_pow hn) (k + 1)
          (by omega)).yesPrime.prob (fun x => H.eval (encodeMat x)) +
        (cos15LevelDists (d := d) (n := n) (le_trans Nat.one_le_two_pow hn) (k + 1)
          (by omega)).noPrime.prob (fun y => !(H.eval (encodeMat y))) ≤ 1 + cos15Delta d (k + 2)))
    (Fstar : MonMajCircuit) (hF_wf : Fstar.WellFormed)
    (hF_vc : Fstar.varCount = (k + 2) * (n * cos15N d n (k + 1)))
    (hF_dep : Fstar.depth ≤ k + 2) (hF_sz : Fstar.size ≤ M) :
    let hn1 : 1 ≤ n := le_trans Nat.one_le_two_pow hn
    let prev := cos15LevelDists (d := d) (n := n) hn1 (k + 1) (by omega)
    (cos15YesStarDist hn1 prev).prob (fun x => Fstar.eval (encodeMat x)) +
      (cos15NoStarDist hn1 prev).prob (fun y => !(Fstar.eval (encodeMat y))) ≤
      1 + 7 * cos15Delta d (k + 2) := by
  intro hn1 prev
  let Fn := normalizeRootThr Fstar
  have hFn_spec := normalizeRootThr_spec Fstar hF_wf
  have hFn_sz : Fn.size ≤ M := le_trans hFn_spec.2.2.1 (max_le hF_sz hM1)
  have hFn_dep : Fn.depth ≤ k + 2 := le_trans hFn_spec.2.2.2.1 (max_le hF_dep (by omega))
  have heq_prob :
      (cos15YesStarDist hn1 prev).prob (fun x => Fstar.eval (encodeMat x)) +
        (cos15NoStarDist hn1 prev).prob (fun y => !(Fstar.eval (encodeMat y))) =
      (cos15YesStarDist hn1 prev).prob (fun x => Fn.eval (encodeMat x)) +
        (cos15NoStarDist hn1 prev).prob (fun y => !(Fn.eval (encodeMat y))) := by
    congr 1
    · exact (cos15YesStarDist hn1 prev).prob_congr fun x _ => (hFn_spec.2.2.2.2.1 _).symm
    · exact (cos15NoStarDist hn1 prev).prob_congr fun y _ => by rw [hFn_spec.2.2.2.2.1]
  rw [heq_prob]
  let sec := cos15SectionDist prev
  let δ : ℚ := cos15Delta d (k + 2)
  let Γ : (Fin n → Mat (k + 2) (cos15N d n (k + 1))) → ℚ := fun pref =>
    ∑ T : Fin n,
      (prev.yes.prob (fun x => Fn.eval (encodeMat (sectionsMat (holeSections T.val pref x false)))) +
       prev.noPrime.prob (fun y => !(Fn.eval (encodeMat (sectionsMat (holeSections T.val pref y true))))))
  have hFubini :
      (cos15YesStarDist hn1 prev).prob (fun x => Fn.eval (encodeMat x)) +
        (cos15NoStarDist hn1 prev).prob (fun y => !(Fn.eval (encodeMat y))) =
      ((sec.iidVec n).expect Γ) / (n : ℚ) := by
    unfold FinDist.prob cos15YesStarDist cos15NoStarDist FinDist.bind
    simp only [FinDist.expect_map]
    dsimp only [FinDist.unifFin]
    have h1 : (∑ T : Fin n, (sec.iidVec n).expect fun pref =>
        prev.yes.expect fun mid => if Fn.eval (encodeMat (yesStarMat T pref mid)) then 1 else 0) / (n : ℚ) =
        ((sec.iidVec n).expect fun pref => ∑ T : Fin n,
          prev.yes.prob fun x => Fn.eval (encodeMat (sectionsMat (holeSections T.val pref x false)))) / (n : ℚ) := by
      congr 1
      rw [(sec.iidVec n).expect_finset_sum]
      refine Finset.sum_congr rfl fun T _ => (sec.iidVec n).expect_congr fun pref _ => ?_
      unfold FinDist.prob
      exact prev.yes.expect_congr fun mid _ => by simp only [sectionsMat_holeSections_false]
    have h2 : (∑ T : Fin n, (sec.iidVec n).expect fun pref =>
        prev.noPrime.expect fun mid => if !(Fn.eval (encodeMat (noStarMat T pref mid))) then 1 else 0) / (n : ℚ) =
        ((sec.iidVec n).expect fun pref => ∑ T : Fin n,
          prev.noPrime.prob
            fun y => !(Fn.eval (encodeMat (sectionsMat (holeSections T.val pref y true))))) / (n : ℚ) := by
      congr 1
      rw [(sec.iidVec n).expect_finset_sum]
      refine Finset.sum_congr rfl fun T _ => (sec.iidVec n).expect_congr fun pref _ => ?_
      unfold FinDist.prob
      exact prev.noPrime.expect_congr fun mid _ => by simp only [sectionsMat_holeSections_true]
    rw [h1, h2, ← add_div, ← (sec.iidVec n).expect_add]
    congr 1
    refine (sec.iidVec n).expect_congr fun pref _ => ?_
    rw [← Finset.sum_add_distrib]
  rw [hFubini]
  let T_cap : Nat := (32 * 7 ^ (2 * k) * n) / 2 ^ (24 * d)
  let goodRounds : (Fin n → Mat (k + 2) (cos15N d n (k + 1))) → Nat := fun pref =>
    (Finset.univ.filter fun t : Fin n => isGoodPrefix prev Fn t.val pref = true).card
  have hpt : ∀ pref,
      (Γ pref : ℝ) ≤
      (if T_cap ≤ goodRounds pref then (2 * (n : ℝ)) else
        (1 + 6 * (δ : ℝ)) * (n : ℝ) + (T_cap : ℝ)) := by
    intro pref
    have hround_bnd : ∀ T : Fin n,
        prev.yes.prob (fun x => Fn.eval (encodeMat (sectionsMat (holeSections T.val pref x false)))) +
        prev.noPrime.prob (fun y => !(Fn.eval (encodeMat (sectionsMat (holeSections T.val pref y true))))) ≤
        if isGoodPrefix prev Fn T.val pref = true then (2 : ℚ) else 1 + 6 * δ := by
      intro T
      by_cases hg : isGoodPrefix prev Fn T.val pref = true
      · simp only [hg, ↓reduceIte]
        linarith [prev.yes.prob_le_one (fun x => Fn.eval (encodeMat (sectionsMat (holeSections T.val pref x false)))),
          prev.noPrime.prob_le_one (fun y => !(Fn.eval (encodeMat (sectionsMat (holeSections T.val pref y true)))))]
      · have hgf : isGoodPrefix prev Fn T.val pref = false := Bool.eq_false_iff.mpr hg
        simp only [hgf, Bool.false_eq_true, ↓reduceIte]
        by_contra hgt
        have htrue : isGoodPrefix prev Fn T.val pref = true := by
          simp only [isGoodPrefix]
          exact @decide_eq_true _ (Classical.propDecidable _) ⟨T.isLt, le_of_not_ge hgt⟩
        rw [htrue] at hg
        exact hg rfl
    by_cases hbig : T_cap ≤ goodRounds pref
    · simp only [hbig, ↓reduceIte]
      have h2n : Γ pref ≤ 2 * (n : ℚ) := by
        calc Γ pref ≤ ∑ _T : Fin n, (2 : ℚ) := Finset.sum_le_sum fun T _ => by
              have hb := hround_bnd T
              have hδ0 : 0 ≤ δ := by dsimp only [δ, cos15Delta, cos15Eps]; positivity
              have hδ256 : δ ≤ 1 / 256 := cos15Delta_le_inv256 hd hk
              split_ifs at hb <;> linarith
          _ = 2 * (n : ℚ) := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
      exact_mod_cast h2n
    · simp only [hbig, ↓reduceIte]
      have hsmall : goodRounds pref ≤ T_cap := by omega
      have hG_le : Γ pref ≤ ∑ T : Fin n, if isGoodPrefix prev Fn T.val pref = true then (2 : ℚ) else 1 + 6 * δ :=
        Finset.sum_le_sum fun T _ => hround_bnd T
      have hG_sum : (∑ T : Fin n, if isGoodPrefix prev Fn T.val pref = true then (2 : ℚ) else 1 + 6 * δ) =
          (1 + 6 * δ) * (n : ℚ) + (1 - 6 * δ) * (goodRounds pref : ℚ) := by
        have hpt2 : ∀ T : Fin n,
            (if isGoodPrefix prev Fn T.val pref = true then (2 : ℚ) else 1 + 6 * δ) =
            (1 + 6 * δ) + (1 - 6 * δ) *
              (if isGoodPrefix prev Fn T.val pref = true then (1 : ℚ) else 0) := by
          intro T; split_ifs <;> ring
        simp_rw [hpt2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum]
        dsimp only [goodRounds]
        rw [Finset.card_filter, Nat.cast_sum]
        simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        ring
      have hδ256 : δ ≤ 1 / 256 := cos15Delta_le_inv256 hd hk
      have h6δ : 0 ≤ 1 - 6 * δ := by linarith
      have hgc_le : (1 - 6 * δ) * (goodRounds pref : ℚ) ≤ (T_cap : ℚ) := by
        have hg_le_T : (goodRounds pref : ℚ) ≤ (T_cap : ℚ) := by exact_mod_cast hsmall
        have hδ_nn : 0 ≤ δ := by dsimp only [δ, cos15Delta, cos15Eps]; positivity
        nlinarith
      have hq : Γ pref ≤ (1 + 6 * δ) * (n : ℚ) + (T_cap : ℚ) := by linarith
      exact_mod_cast hq
  have hexp_r : ((sec.iidVec n).expect Γ : ℝ) ≤
      ((sec.iidVec n).prob (fun pref => decide (T_cap ≤ goodRounds pref)) : ℝ) * (2 * (n : ℝ)) +
      (1 + 6 * (δ : ℝ)) * (n : ℝ) + (T_cap : ℝ) := by
    have hmono_q : (sec.iidVec n).expect Γ ≤
        (sec.iidVec n).expect (fun pref =>
          (if decide (T_cap ≤ goodRounds pref) = true then (2 * (n : ℚ)) else 0) +
          ((1 + 6 * δ) * (n : ℚ) + (T_cap : ℚ))) := by
      refine (sec.iidVec n).expect_mono fun pref _ => ?_
      have hr : (Γ pref : ℝ) ≤ (if T_cap ≤ goodRounds pref then (2 * (n : ℝ)) else
          (1 + 6 * (δ : ℝ)) * (n : ℝ) + (T_cap : ℝ)) := hpt pref
      have hn_nn : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
      have hδ_nn : 0 ≤ δ := by dsimp only [δ, cos15Delta, cos15Eps]; positivity
      have hT_nn : (0 : ℚ) ≤ (T_cap : ℚ) := Nat.cast_nonneg T_cap
      by_cases hb : T_cap ≤ goodRounds pref
      · simp only [hb, decide_true, ↓reduceIte] at hr ⊢
        have hq : Γ pref ≤ 2 * (n : ℚ) := by exact_mod_cast hr
        nlinarith
      · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add] at hr ⊢
        exact_mod_cast hr
    rw [(sec.iidVec n).expect_add, (sec.iidVec n).expect_const] at hmono_q
    have hsmul : (sec.iidVec n).expect
        (fun pref => if decide (T_cap ≤ goodRounds pref) = true then (2 * (n : ℚ)) else 0) =
        (sec.iidVec n).prob (fun pref => decide (T_cap ≤ goodRounds pref)) * (2 * (n : ℚ)) := by
      unfold FinDist.prob
      rw [mul_comm _ (2 * (n : ℚ)), ← (sec.iidVec n).expect_smul]
      refine (sec.iidVec n).expect_congr fun pref _ => ?_
      by_cases hdec : T_cap ≤ goodRounds pref <;> simp [hdec, mul_comm]
    rw [hsmul] at hmono_q
    have : ((sec.iidVec n).expect Γ : ℝ) ≤
        (((sec.iidVec n).prob (fun pref => decide (T_cap ≤ goodRounds pref)) * (2 * (n : ℚ)) +
          ((1 + 6 * δ) * (n : ℚ) + (T_cap : ℚ)) : ℚ) : ℝ) := by exact_mod_cast hmono_q
    push_cast at this
    linarith
  have hclaim29 := claim2_9_good_rounds_tail hd hk hn hM hFn_spec.1 (hFn_spec.2.1.trans hF_vc)
    hFn_dep hFn_sz hFn_spec.2.2.2.2.2 hIH
  have heq16 := eq16_tail_bound hd (k := k) hn
  have htail_le : ((sec.iidVec n).prob (fun pref => decide (T_cap ≤ goodRounds pref)) : ℝ) ≤ (δ : ℝ) / 4 :=
    le_trans hclaim29 heq16
  have hT_ub : (T_cap : ℝ) ≤ 32 * (δ : ℝ) ^ 2 * (n : ℝ) := by
    have hmul : T_cap * 2 ^ (24 * d) ≤ 32 * 7 ^ (2 * k) * n := Nat.div_mul_le_self _ _
    have hmul_r : (T_cap : ℝ) * ((2 ^ (12 * d) : Nat) : ℝ) ^ 2 ≤
        32 * ((7 ^ k : Nat) : ℝ) ^ 2 * (n : ℝ) := by
      have h2k : (7 ^ (2 * k) : Nat) = (7 ^ k) ^ 2 := by rw [← Nat.pow_mul, Nat.mul_comm 2 k]
      have h2d : (2 ^ (24 * d) : Nat) = (2 ^ (12 * d)) ^ 2 := by rw [← Nat.pow_mul]; congr 1; ring
      have := hmul; rw [h2k, h2d] at this; exact_mod_cast this
    dsimp only [δ, cos15Delta, cos15Eps]
    simp only [Nat.add_sub_cancel, Rat.cast_mul, Rat.cast_natCast, Rat.cast_div, Rat.cast_one]
    have hpos : (0 : ℝ) < ((2 ^ (12 * d) : Nat) : ℝ) ^ 2 := by positivity
    calc (T_cap : ℝ)
        ≤ (32 * ((7 ^ k : Nat) : ℝ) ^ 2 * (n : ℝ)) / ((2 ^ (12 * d) : Nat) : ℝ) ^ 2 := by
          rw [le_div_iff₀ hpos]; exact hmul_r
      _ = 32 * (((7 ^ k : Nat) : ℝ) * (1 / ((2 ^ (12 * d) : Nat) : ℝ))) ^ 2 * (n : ℝ) := by ring
  have hδ256 : (δ : ℝ) ≤ 1 / 256 := by
    have hq : δ ≤ 1 / 256 := cos15Delta_le_inv256 hd hk
    have hr : ((δ : ℚ) : ℝ) ≤ ((1 / 256 : ℚ) : ℝ) := by exact_mod_cast hq
    simpa using hr
  have hδ_pos : 0 < (δ : ℝ) := by dsimp only [δ, cos15Delta, cos15Eps]; positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hfin_r : ((sec.iidVec n).expect Γ : ℝ) ≤ (1 + 7 * (δ : ℝ)) * (n : ℝ) := by
    have h1 : ((sec.iidVec n).prob (fun pref => decide (T_cap ≤ goodRounds pref)) : ℝ) * (2 * (n : ℝ)) ≤
        ((δ : ℝ) / 4) * (2 * (n : ℝ)) :=
      mul_le_mul_of_nonneg_right htail_le (by positivity)
    have h2 : 32 * (δ : ℝ) ^ 2 * (n : ℝ) ≤ (1 / 2) * (δ : ℝ) * (n : ℝ) := by
      have : 32 * (δ : ℝ) ≤ 1 / 2 := by linarith
      nlinarith
    linarith
  have hdiv_r : ((sec.iidVec n).expect Γ : ℝ) / (n : ℝ) ≤ 1 + 7 * (δ : ℝ) := by
    rw [div_le_iff₀ hn_pos]
    exact hfin_r
  exact_mod_cast hdiv_r

/-- **COS15 Theorem 1 (Depth-`d` Monotone Majority Lower Bound for Addition):**
For any `d ≥ 2`, `n ≥ 2 ^ (60 * d)`, `N ≥ (2 ^ 13 * n) ^ d`, and any well-formed `MonMajCircuit` `C`
computing `U_{d, N}` (`additionThresh d N`) of depth `≤ d`, we have `C.size > 2 ^ (n / 2 ^ (60 * d))`.
Uses LSB zero-padding (`restrictCircuitLSB`, `[COS15-E2]`) down from `N` to `N*_d = cos15NStar d n d < N`. -/
theorem cos15_theorem1_depth_lb (d n N : Nat) (hd : 2 ≤ d)
    (hn : 2 ^ (60 * d) ≤ n) (hN : (2 ^ 13 * n) ^ d ≤ N)
    (C : MonMajCircuit) (hC_comp : ComputesAddition C d N) (hC_dep : C.depth ≤ d) :
    2 ^ (n / 2 ^ (60 * d)) < C.size := by
  have hn1 : 1 ≤ n := le_trans Nat.one_le_two_pow hn
  let M : Nat := 2 ^ (n / 2 ^ (60 * d))
  by_contra hle
  have hsz : C.size ≤ M := Nat.le_of_not_lt hle
  have hind : ∀ ℓ (hℓ1 : 1 ≤ ℓ) (hℓd : ℓ ≤ d),
      (∀ F : MonMajCircuit, F.WellFormed → F.varCount = (ℓ + 1) * cos15N d n ℓ →
        F.depth ≤ ℓ → F.size ≤ M →
        (cos15LevelDists (d := d) hn1 ℓ hℓ1).yes.prob (fun x => F.eval (encodeMat x)) +
          (cos15LevelDists (d := d) hn1 ℓ hℓ1).no.prob (fun y => !(F.eval (encodeMat y))) ≤
          1 + ((7 ^ (ℓ - 1) : Nat) : ℚ) * cos15Eps d) ∧
      (∀ F : MonMajCircuit, F.WellFormed → F.varCount = (ℓ + 1) * cos15N d n ℓ →
        F.depth ≤ ℓ → F.size ≤ M →
        (cos15LevelDists (d := d) hn1 ℓ hℓ1).yesPrime.prob (fun x => F.eval (encodeMat x)) +
          (cos15LevelDists (d := d) hn1 ℓ hℓ1).noPrime.prob (fun y => !(F.eval (encodeMat y))) ≤
          1 + ((7 ^ (ℓ - 1) : Nat) : ℚ) * cos15Eps d) := by
    intro ℓ
    induction ℓ with
    | zero => intro h; omega
    | succ ℓ ih =>
        intro _ hℓd
        cases ℓ with
        | zero =>
            have hN1 : 0 < cos15N d n 1 := cos15N_pos hn1 (le_refl 1)
            have hε : (n : ℚ) ≤ (cos15N d n 1 : ℚ) * cos15Eps d := by
              dsimp only [cos15N, cos15N1, cos15Eps]
              have hpos : ((2 ^ (12 * d) : Nat) : ℚ) ≠ 0 := by positivity
              rw [mul_one_div, Nat.cast_mul, mul_div_cancel_right₀ _ hpos]
            constructor
            · intro F hF_wf hF_vc hF_dep hF_sz
              have hdiv_lt : n / 2 ^ (60 * d) ≤ n - 1 := by
                have hlt := Nat.div_lt_self (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1)
                  (Nat.one_lt_two_pow (by omega : 60 * d ≠ 0))
                omega
              have h1 := lemma2_1_pair1 hn1 hN1 hε F hF_wf (by simpa using hF_vc) hF_dep
                (le_trans hF_sz (Nat.pow_le_pow_right (by decide) hdiv_lt))
              simpa [cos15LevelDists] using h1
            · intro F hF_wf hF_vc hF_dep hF_sz
              have hdiv_lt : n / 2 ^ (60 * d) ≤ n - 1 := by
                have hlt := Nat.div_lt_self (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1)
                  (Nat.one_lt_two_pow (by omega : 60 * d ≠ 0))
                omega
              have h2 := lemma2_1_pair2 hn1 hN1 hε F hF_wf (by simpa using hF_vc) hF_dep
                (le_trans hF_sz (Nat.pow_le_pow_right (by decide) hdiv_lt))
              simpa [cos15LevelDists] using h2
        | succ k =>
            have hk_ih := ih (by omega) (by omega)
            constructor
            · intro F hF_wf hF_vc hF_dep hF_sz
              obtain ⟨Fstar, hFs_wf, hFs_vc, hFs_sz, hFs_dep, hle_prob⟩ :=
                lemma2_6_unprimed_to_star hn1 F hF_wf hF_vc
              have h27 := lemma2_7_induction_step hd hℓd hn Nat.one_le_two_pow (le_refl M) hk_ih
                Fstar hFs_wf hFs_vc (le_trans (le_of_eq hFs_dep) hF_dep)
                (le_trans (le_of_eq hFs_sz) hF_sz)
              have h7 : 7 * cos15Delta d (k + 2) = ((7 ^ (k + 1) : Nat) : ℚ) * cos15Eps d := by
                dsimp only [cos15Delta]
                simp only [Nat.add_sub_cancel, Nat.pow_succ]
                push_cast
                ring
              exact le_trans hle_prob (h7 ▸ h27)
            · intro F hF_wf hF_vc hF_dep hF_sz
              obtain ⟨Fstar, hFs_wf, hFs_vc, hFs_sz, hFs_dep, heq_prob⟩ :=
                lemma2_5_prime_to_star hn1 F hF_wf hF_vc
              have h27 := lemma2_7_induction_step hd hℓd hn Nat.one_le_two_pow (le_refl M) hk_ih
                Fstar hFs_wf hFs_vc (le_trans (le_of_eq hFs_dep) hF_dep)
                (le_trans (le_of_eq hFs_sz) hF_sz)
              have h7 : 7 * cos15Delta d (k + 2) = ((7 ^ (k + 1) : Nat) : ℚ) * cos15Eps d := by
                dsimp only [cos15Delta]
                simp only [Nat.add_sub_cancel, Nat.pow_succ]
                push_cast
                ring
              exact le_trans (le_of_eq heq_prob) (h7 ▸ h27)
  -- Apply Lemma 2.7 at top level d (`k := d - 2`, `d = k + 2`) on `N*_d < N` via `restrictCircuitLSB`
  obtain ⟨k, hk_eq⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  subst hk_eq
  have hwidth := (fact2_3_width_bound hn1 (by omega : 1 ≤ k + 2) (le_refl _)).2
  have hstar_lt : cos15NStar (k + 2) n (k + 2) < N := by
    rw [cos15N_eq_succ_star (by omega : 2 ≤ k + 2)] at hwidth
    omega
  obtain ⟨C', hC'_comp, hC'_sz, hC'_dep⟩ := restrictCircuitLSB (Nat.le_of_lt hstar_lt) hC_comp
  have hk_ih := hind (k + 1) (by omega) (by omega)
  have h27 := lemma2_7_induction_step hd (le_refl (k + 2)) hn Nat.one_le_two_pow (le_refl M) hk_ih
    C' hC'_comp.1 (by simpa [cos15NStar] using hC'_comp.2.1)
    (le_trans hC'_dep hC_dep) (le_trans hC'_sz hsz)
  have hstar_sums := fact2_4_star_sums (d := k + 2) hn1 (by omega : 1 ≤ k + 1)
    (cos15LevelDists (d := k + 2) hn1 (k + 1) (by omega))
  have hyes1 : (cos15YesStarDist hn1 (cos15LevelDists (d := k + 2) hn1 (k + 1) (by omega))).prob
      (fun x => C'.eval (encodeMat x)) = 1 := by
    have hagree : ∀ x,
        (cos15YesStarDist hn1 (cos15LevelDists (d := k + 2) hn1 (k + 1) (by omega))).supp x →
        C'.eval (encodeMat x) = true := by
      intro x hx
      have hev : C'.eval (encodeMat x) = additionThresh _ _ x := hC'_comp.2.2 x
      rw [hev, additionThresh, decide_eq_true_eq]
      exact le_of_eq (hstar_sums.1 x hx).symm
    rw [(cos15YesStarDist hn1 _).prob_congr hagree]
    unfold FinDist.prob
    exact (cos15YesStarDist hn1 _).expect_const 1
  have hno1 : (cos15NoStarDist hn1 (cos15LevelDists (d := k + 2) hn1 (k + 1) (by omega))).prob
      (fun y => !(C'.eval (encodeMat y))) = 1 := by
    have hagree : ∀ y,
        (cos15NoStarDist hn1 (cos15LevelDists (d := k + 2) hn1 (k + 1) (by omega))).supp y →
        Bool.not (C'.eval (encodeMat y)) = true := by
      intro y hy
      have hev : C'.eval (encodeMat y) = additionThresh _ _ y := hC'_comp.2.2 y
      rw [hev, additionThresh]
      have hy_s := hstar_sums.2 y hy
      have hlt : additionSum y < 2 ^ (n * cos15N (k + 2) n (k + 1)) := by
        rw [hy_s]
        exact Nat.sub_lt (Nat.pow_pos (by decide)) (by omega)
      rw [decide_eq_false (not_le_of_gt hlt)]; rfl
    rw [(cos15NoStarDist hn1 _).prob_congr hagree]
    unfold FinDist.prob
    exact (cos15NoStarDist hn1 _).expect_const 1
  have h7d : 7 * cos15Delta (k + 2) (k + 2) < 1 := by
    have h4 := cos15Delta_le_inv256 (d := k + 2) (k := k) hd (le_refl _)
    linarith
  linarith

end PNP.COS15AdditionDepthTheoremCore
