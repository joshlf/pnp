/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BunThalerAndOrDualConstruction
import Mathlib.Analysis.Real.Sqrt

/-!
# Unconditional `deg_{1/3}(AND_m ∘ OR_n) = Ω(√(m n))`, `PTF` Separation, & Multi-Level Bounds

This module combines the dual block composition framework (`PNP.BunThalerDualCompositionCore`)
and the explicit Lagrange dual witnesses (`PNP.BunThalerAndOrDualConstruction`) to establish:

1. **Unconditional `AND_m ∘ OR_n` and `OR_m ∘ AND_n` Approximate-Degree Lower Bounds:**
   - Constructs `andOrDual m n := dualBlockCompose (explicitANDDual m) (explicitORDual n)`
     with `PureHighDeg ℚ (andOrDual m n) (orDualDeg m * orDualDeg n)` and unit `L₁` norm.
   - Via `dualBlockCompose_one_sided_and_corr` and the zero-false-positive property of
     `explicitORDual n`, derives `dotPM (andOrDual m n) (andOrBool m n) ≥ 206 / 281 > 2 / 3`
     independently of `m` and `n`.
   - Proves `bun_thaler_and_or_approxDeg_lb`: for all `m, n ≥ 1` and `0 ≤ ε < 206 / 281`
     (in particular `ε = 1 / 3` and `ε = 2 / 3`),
     `m * n ≤ 1024 * (approxDeg ℝ (andOrBool m n) ε) ^ 2` and
     `Real.sqrt ((m : ℝ) * n) / 32 ≤ (approxDeg ℝ (andOrBool m n) ε : ℝ)`.
   - Transfers the bound to `orAndBool m n` (`bun_thaler_or_and_approxDeg_lb`) via De Morgan
     input/output negation symmetry, and derives the linear `Ω(n) = Ω(√N)` lower bound for
     balanced `AND_n ∘ OR_n` (`bun_thaler_balanced_and_or_linear_lb`).
2. **Threshold Degree (`PTFDegLe`) vs. Approximate-Degree Separation:**
   - Defines polynomial threshold representation `PTFDegLe` (`0 < boolPM ℝ (f x) * p x`),
     proves `approxDegLe_implies_ptfDegLe` (`PTFDegLe ≤ approxDeg` whenever `ε < 1`),
     `orBool_ptfDegLe_one`, and `andOrBool_ptfDegLe_inner` (`PTFDegLe (andOrBool m n) n`).
   - Proves `andOrBool_threshold_vs_approxDeg_separation`: on `AND_{k^2} ∘ OR_k` (`k ≥ 1025`),
     threshold degree is at most `k` while `(1 / 3)`-approximate degree satisfies
     `k < approxDeg` and `k ^ 3 ≤ 1024 * approxDeg ^ 2`.
3. **Exact `PARITY` Dual & Multi-Level Iterated Block Compositions:**
   - Proves the closed-form identity `boolPM F (parityBool n x) = (-1) ^ (n + 1) * χ_univ(x)`
     and constructs `parityDual n`, certifying `approxDeg ℝ (parityBool n) ε = n` for all
     `0 ≤ ε < 1`.
   - Composes `AND_m`, `AND_m ∘ OR_n`, and general dual chains with `PARITY_k` and arbitrary
     outer witnesses, yielding `bun_thaler_and_parity_lb` (`Ω(n √m)`),
     `bun_thaler_and_or_parity_lb` (`Ω(k √(m n))`), and the inductive multi-level dual chain
     composition theorem (`dualChain_pureHighDeg`, `dualChain_l1Norm`, `dualChain_corr`).

## References

- Mark Bun and Justin Thaler (2015), *Dual lower bounds for approximate degree and
  Markov–Bernstein inequalities*, *Information and Computation* 243:2–25.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BunThalerAC0ApproxDegreeLB

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.BunThalerDualCompositionCore
open PNP.BunThalerAndOrDualConstruction

/-! ## Section 1: `AND_m ∘ OR_n` & `OR_m ∘ AND_n` Dual Block Lower Bounds -/

/-- Composed Boolean function `AND_m ∘ OR_n` on `m * n` variables. -/
def andOrBool (m n : Nat) : Assignment (m * n) → Bool :=
  compBlock (andBool m) (orBool n)

/-- Composed Boolean function `OR_m ∘ AND_n` on `m * n` variables. -/
def orAndBool (m n : Nat) : Assignment (m * n) → Bool :=
  compBlock (orBool m) (andBool n)

/-- Explicit composed dual witness `explicitANDDual m ★ explicitORDual n` for `AND_m ∘ OR_n`. -/
def andOrDual (m n : Nat) : Assignment (m * n) → ℚ :=
  dualBlockCompose (explicitANDDual m) (explicitORDual n)

/-- `explicitORDual n` sums to `0` over `{0, 1}^n` for all `n ≥ 1`. -/
theorem explicitORDual_sum_eq_zero {n : Nat} (hn : 1 ≤ n) :
    (∑ x : Assignment n, explicitORDual n x) = 0 := by
  have hD : 1 ≤ orDualDeg n := by
    dsimp only [orDualDeg]
    omega
  exact pureHighDeg_sum_eq_zero hD (explicitORDual_pureHighDeg hn)

/-- `andOrDual m n` has pure high degree at least `orDualDeg m * orDualDeg n`. -/
theorem andOrDual_pureHighDeg {m n : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    PureHighDeg ℚ (andOrDual m n) (orDualDeg m * orDualDeg n) :=
  dualBlockCompose_pureHighDeg (explicitANDDual_pureHighDeg hm) (explicitORDual_pureHighDeg hn)

/-- `andOrDual m n` has exact unit `L₁` norm (`l1Norm (andOrDual m n) = 1`). -/
theorem andOrDual_l1Norm {m n : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    l1Norm (andOrDual m n) = 1 :=
  (dualBlockCompose_l1Norm_eq (explicitORDual_sum_eq_zero hn)
    (explicitORDual_l1Norm hn)).trans (explicitANDDual_l1Norm hm)

/-- `andOrDual m n` correlates with `AND_m ∘ OR_n` by at least `206 / 281` for all `m, n ≥ 1`,
independently of `m` and `n`. -/
theorem andOrDual_corr {m n : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (206 / 281 : ℚ) ≤ dotPM (andOrDual m n) (andOrBool m n) := by
  have h1 := dualBlockCompose_one_sided_and_corr (explicitANDDual m)
    (explicitORDual_sum_eq_zero hn) (explicitORDual_l1Norm hn) (explicitORDual_zero_fp (n := n))
  have hcorr := explicitANDDual_corr hm
  have hl1 := explicitANDDual_l1Norm hm
  have herr := explicitORDual_l1Err_le hn
  rw [hl1, mul_one] at h1
  dsimp only [andOrDual, andOrBool]
  linarith

/-- `andOrDual m n` is a rational `IsDualWitness` certifying
`approxDeg ℚ (andOrBool m n) ε ≥ orDualDeg m * orDualDeg n` for all `ε < 206 / 281`. -/
theorem andOrDual_isDualWitness {m n : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n) {ε : ℚ}
    (hε : ε < 206 / 281) :
    IsDualWitness ℚ (andOrDual m n) (andOrBool m n) (orDualDeg m * orDualDeg n) ε :=
  ⟨andOrDual_pureHighDeg hm hn, andOrDual_l1Norm hm hn, lt_of_lt_of_le hε (andOrDual_corr hm hn)⟩

private theorem isDualWitness_rat_cast_ge_real {n D : Nat} {ψ : Assignment n → ℚ}
    {f : Assignment n → Bool} {c : ℚ} {ε : ℝ}
    (hD : PureHighDeg ℚ ψ D) (hl1 : l1Norm ψ = 1) (hc : c ≤ dotPM ψ f) (hε : ε < (c : ℝ)) :
    IsDualWitness ℝ (fun x => (ψ x : ℝ)) f D ε := by
  have hr := isDualWitness_rat_cast_real (ψ := ψ) (f := f) (D := D) (ε := c - 1)
    ⟨hD, hl1, by linarith⟩
  refine ⟨hr.1, hr.2.1, ?_⟩
  have hcast : dotPM (fun x => (ψ x : ℝ)) f = ((dotPM ψ f : ℚ) : ℝ) := by
    dsimp only [dotPM, dotFun]
    rw [Rat.cast_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hpm : boolPM ℝ (f x) = ((boolPM ℚ (f x) : ℚ) : ℝ) := by
      cases hfx : f x <;> simp [hfx]
    rw [Rat.cast_mul, hpm]
  rw [hcast]
  exact lt_of_lt_of_le hε (by exact_mod_cast hc)

/-- **Bun–Thaler Unconditional `deg_ε(AND_m ∘ OR_n) = Ω(√(m n))` Lower Bound
(`bun_thaler_and_or_approxDeg_lb`):**
for all `m, n ≥ 1` and every real error threshold `0 ≤ ε < 206 / 281` (covering both `1 / 3` and
`2 / 3`), we have `orDualDeg m * orDualDeg n ≤ approxDeg ℝ (andOrBool m n) ε`,
`m * n ≤ 1024 * (approxDeg ℝ (andOrBool m n) ε) ^ 2`, and
`Real.sqrt ((m : ℝ) * n) / 32 ≤ (approxDeg ℝ (andOrBool m n) ε : ℝ)`. -/
theorem bun_thaler_and_or_approxDeg_lb {m n : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 206 / 281) :
    orDualDeg m * orDualDeg n ≤ approxDeg ℝ (andOrBool m n) ε ∧
      m * n ≤ 1024 * (approxDeg ℝ (andOrBool m n) ε) ^ 2 ∧
      Real.sqrt ((m : ℝ) * n) / 32 ≤ (approxDeg ℝ (andOrBool m n) ε : ℝ) := by
  have hεq : ε < ((206 / 281 : ℚ) : ℝ) := by norm_num; exact hε
  have hw := isDualWitness_rat_cast_ge_real (andOrDual_pureHighDeg hm hn)
    (andOrDual_l1Norm hm hn) (andOrDual_corr hm hn) hεq
  have hdeg : orDualDeg m * orDualDeg n ≤ approxDeg ℝ (andOrBool m n) ε :=
    le_approxDeg_of_dual hε0 hw
  have hm32 : m ≤ 32 * (orDualDeg m) ^ 2 := le_32_mul_orDualDeg_sq hm
  have hn32 : n ≤ 32 * (orDualDeg n) ^ 2 := le_32_mul_orDualDeg_sq hn
  have hsq_deg : (orDualDeg m * orDualDeg n) ^ 2 ≤ (approxDeg ℝ (andOrBool m n) ε) ^ 2 :=
    Nat.pow_le_pow_left hdeg 2
  have hmn : m * n ≤ 1024 * (approxDeg ℝ (andOrBool m n) ε) ^ 2 := by
    calc m * n
        ≤ (32 * (orDualDeg m) ^ 2) * (32 * (orDualDeg n) ^ 2) := Nat.mul_le_mul hm32 hn32
      _ = 1024 * (orDualDeg m * orDualDeg n) ^ 2 := by ring
      _ ≤ 1024 * (approxDeg ℝ (andOrBool m n) ε) ^ 2 := Nat.mul_le_mul_left 1024 hsq_deg
  have hsqrt : Real.sqrt ((m : ℝ) * n) / 32 ≤ (approxDeg ℝ (andOrBool m n) ε : ℝ) := by
    have hreal : (m : ℝ) * (n : ℝ) ≤ (32 * (approxDeg ℝ (andOrBool m n) ε : ℝ)) ^ 2 := by
      have hcast : ((m * n : Nat) : ℝ) ≤
          ((1024 * (approxDeg ℝ (andOrBool m n) ε) ^ 2 : Nat) : ℝ) := by
        exact_mod_cast hmn
      push_cast at hcast
      linarith
    have hle := Real.sqrt_le_iff.mpr ⟨by positivity, hreal⟩
    linarith
  exact ⟨hdeg, hmn, hsqrt⟩

/-- Specialization of `bun_thaler_and_or_approxDeg_lb` to standard error `ε = 1 / 3`. -/
theorem bun_thaler_and_or_approxDeg_one_third {m n : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    orDualDeg m * orDualDeg n ≤ approxDeg ℝ (andOrBool m n) (1 / 3 : ℝ) ∧
      m * n ≤ 1024 * (approxDeg ℝ (andOrBool m n) (1 / 3 : ℝ)) ^ 2 ∧
      Real.sqrt ((m : ℝ) * n) / 32 ≤ (approxDeg ℝ (andOrBool m n) (1 / 3 : ℝ) : ℝ) :=
  bun_thaler_and_or_approxDeg_lb hm hn (by norm_num) (by norm_num)

/-- Specialization of `bun_thaler_and_or_approxDeg_lb` to high error `ε = 2 / 3 < 206 / 281`. -/
theorem bun_thaler_and_or_approxDeg_two_thirds {m n : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    orDualDeg m * orDualDeg n ≤ approxDeg ℝ (andOrBool m n) (2 / 3 : ℝ) ∧
      m * n ≤ 1024 * (approxDeg ℝ (andOrBool m n) (2 / 3 : ℝ)) ^ 2 ∧
      Real.sqrt ((m : ℝ) * n) / 32 ≤ (approxDeg ℝ (andOrBool m n) (2 / 3 : ℝ) : ℝ) :=
  bun_thaler_and_or_approxDeg_lb hm hn (by norm_num) (by norm_num)

private theorem orBool_flip_eq_not_andBool (n : Nat) (x : Assignment n) :
    orBool n (fun i => !x i) = !(andBool n x) := by
  apply Bool.eq_iff_iff.mpr
  by_cases ha : andBool n x = true
  · have hfalse : orBool n (fun i => !x i) = false := by
      by_contra hnt
      obtain ⟨i, hi⟩ := (orBool_eq_true_iff n _).mp (Bool.eq_true_of_not_eq_false hnt)
      have hxi := (andBool_eq_true_iff n x).mp ha i
      rw [hxi] at hi
      cases hi
    simp [ha, hfalse]
  · have haf : andBool n x = false := Bool.eq_false_iff.mpr ha
    have hnot : ¬ ∀ i : Fin n, x i = true := fun h =>
      absurd ((andBool_eq_true_iff n x).mpr h) ha
    push Not at hnot
    obtain ⟨i₀, hi₀⟩ := hnot
    have hi0f : x i₀ = false := Bool.eq_false_iff.mpr hi₀
    have ht : orBool n (fun i => !x i) = true :=
      (orBool_eq_true_iff n _).mpr ⟨i₀, by simp [hi0f]⟩
    simp [haf, ht]

private theorem andBool_flip_eq_not_orBool (m : Nat) (z : Assignment m) :
    andBool m (fun i => !z i) = !(orBool m z) := by
  apply Bool.eq_iff_iff.mpr
  rw [andBool_eq_true_iff]
  constructor
  · intro hz
    have hzf : orBool m z = false := by
      by_contra hnt
      obtain ⟨i, hi⟩ := (orBool_eq_true_iff m z).mp (Bool.eq_true_of_not_eq_false hnt)
      have hzi := hz i
      rw [hi] at hzi
      cases hzi
    simp [hzf]
  · intro hnot i
    have hzf : orBool m z = false := by
      cases h : orBool m z with
      | false => rfl
      | true => rw [h] at hnot; cases hnot
    have hzi := congrFun ((orBool_eq_false_iff m z).mp hzf) i
    simp [hzi]

private theorem andOrBool_flip_eq_not_orAndBool (m n : Nat) (x : Assignment (m * n)) :
    andOrBool m n (fun k => !x k) = !(orAndBool m n x) := by
  dsimp only [andOrBool, orAndBool, compBlock]
  have hinner : (fun i => orBool n ((blockEquiv m n).symm (fun k => !x k) i)) =
      fun i => !(andBool n ((blockEquiv m n).symm x i)) := by
    ext i
    dsimp only [blockEquiv]
    exact orBool_flip_eq_not_andBool n (fun j => x (finProdFinEquiv (i, j)))
  rw [hinner]
  exact andBool_flip_eq_not_orBool m _

private theorem approxDegLe_flip_not_iff {N d : Nat} (f g : Assignment N → Bool) {ε : ℝ}
    (hfg : ∀ x : Assignment N, f (fun k => !x k) = !(g x)) :
    ApproxDegLe ℝ f ε d ↔ ApproxDegLe ℝ g ε d := by
  have haux : ∀ (u v : Assignment N → Bool),
      (∀ x, u (fun k => !x k) = !(v x)) → ApproxDegLe ℝ u ε d → ApproxDegLe ℝ v ε d := by
    intro u v huv ⟨p, ⟨c, hc⟩, hbound⟩
    refine ⟨fun x => -(p (fun k => !x k)), ⟨fun S => -((-1 : ℝ) ^ S.card * c S), fun x => ?_⟩,
      fun x => ?_⟩
    · dsimp only
      rw [hc (fun k => !x k), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun S _ => ?_
      have hchar : fourierChar ℝ S (fun k => !x k) = (-1 : ℝ) ^ S.card * fourierChar ℝ S x := by
        dsimp only [fourierChar]
        rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ => ?_
        cases hxk : x k <;> simp [hxk]
      rw [hchar]
      ring
    · have hnot : u (fun k => !x k) = !(v x) := huv x
      have hev : -p (fun k => !x k) - boolPM ℝ (v x) =
          -(p (fun k => !x k) - boolPM ℝ (u (fun k => !x k))) := by
        rw [hnot, boolPM_not]
        ring
      rw [hev, abs_neg]
      exact hbound (fun k => !x k)
  constructor
  · exact haux f g hfg
  · refine haux g f fun x => ?_
    have h1 := hfg (fun k => !x k)
    have h2 : (fun k => !(!x k)) = x := by ext k; simp
    rw [h2] at h1
    rw [h1, Bool.not_not]

/-- Exact equality `approxDeg ℝ (orAndBool m n) ε = approxDeg ℝ (andOrBool m n) ε` by
De Morgan symmetry. -/
theorem orAndBool_approxDeg_eq (m n : Nat) (ε : ℝ) :
    approxDeg ℝ (orAndBool m n) ε = approxDeg ℝ (andOrBool m n) ε := by
  dsimp only [approxDeg]
  congr 1
  ext d
  exact (approxDegLe_flip_not_iff (andOrBool m n) (orAndBool m n)
    (andOrBool_flip_eq_not_orAndBool m n)).symm

/-- **De Morgan Companion Lower Bound `deg_ε(OR_m ∘ AND_n) = Ω(√(m n))`
(`bun_thaler_or_and_approxDeg_lb`):** identical lower bounds hold for `OR_m ∘ AND_n`. -/
theorem bun_thaler_or_and_approxDeg_lb {m n : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 206 / 281) :
    orDualDeg m * orDualDeg n ≤ approxDeg ℝ (orAndBool m n) ε ∧
      m * n ≤ 1024 * (approxDeg ℝ (orAndBool m n) ε) ^ 2 ∧
      Real.sqrt ((m : ℝ) * n) / 32 ≤ (approxDeg ℝ (orAndBool m n) ε : ℝ) := by
  rw [orAndBool_approxDeg_eq]
  exact bun_thaler_and_or_approxDeg_lb hm hn hε0 hε

/-- **Balanced `AND_n ∘ OR_n` Linear Lower Bound (`bun_thaler_balanced_and_or_linear_lb`):**
for `m = n ≥ 1` (on `N = n^2` variables), `deg_{1/3}(AND_n ∘ OR_n) ≥ n / 32 = Ω(√N)`. -/
theorem bun_thaler_balanced_and_or_linear_lb {n : Nat} (hn : 1 ≤ n) :
    n ≤ 32 * approxDeg ℝ (andOrBool n n) (1 / 3 : ℝ) := by
  have hmn := (bun_thaler_and_or_approxDeg_one_third hn hn).2.1
  have hsq : n ^ 2 ≤ (32 * approxDeg ℝ (andOrBool n n) (1 / 3 : ℝ)) ^ 2 := by
    calc n ^ 2 = n * n := by ring
      _ ≤ 1024 * (approxDeg ℝ (andOrBool n n) (1 / 3 : ℝ)) ^ 2 := hmn
      _ = (32 * approxDeg ℝ (andOrBool n n) (1 / 3 : ℝ)) ^ 2 := by ring
  nlinarith

/-! ## Section 2: Threshold Degree (`PTFDegLe`) vs. Approximate-Degree Separation -/

/-- Polynomial threshold representation of degree at most `d`: there exists a real degree-`≤ d`
polynomial `p` whose sign strictly agrees with `boolPM ℝ (f x)` on every input `x`. -/
def PTFDegLe {n : Nat} (f : Assignment n → Bool) (d : Nat) : Prop :=
  ∃ p : Assignment n → ℝ, HasDegreeLe ℝ d p ∧ ∀ x : Assignment n, 0 < boolPM ℝ (f x) * p x

/-- Characterization of `PTFDegLe` in terms of non-vanishing sign separation `0 ≤ p x ↔ f x = true`. -/
theorem ptfDegLe_iff_sign {n d : Nat} (f : Assignment n → Bool) :
    PTFDegLe f d ↔ ∃ p : Assignment n → ℝ,
      HasDegreeLe ℝ d p ∧ ∀ x : Assignment n, p x ≠ 0 ∧ (0 ≤ p x ↔ f x = true) := by
  constructor
  · rintro ⟨p, hp, hpos⟩
    refine ⟨p, hp, fun x => ?_⟩
    have hx := hpos x
    cases hfx : f x
    · rw [hfx, boolPM_false] at hx
      refine ⟨by linarith, ⟨fun h0 => by linarith, fun hc => by cases hc⟩⟩
    · rw [hfx, boolPM_true, one_mul] at hx
      exact ⟨ne_of_gt hx, ⟨fun _ => rfl, fun _ => le_of_lt hx⟩⟩
  · rintro ⟨p, hp, hsign⟩
    refine ⟨p, hp, fun x => ?_⟩
    obtain ⟨hne, hiff⟩ := hsign x
    cases hfx : f x
    · have hn0 : ¬ (0 ≤ p x) := fun h => by
        have h' := hiff.mp h
        rw [hfx] at h'
        cases h'
      have hlt : p x < 0 := lt_of_not_ge hn0
      rw [boolPM_false]
      linarith
    · have h0 : 0 ≤ p x := hiff.mpr hfx
      have hgt : 0 < p x := lt_of_le_of_ne h0 (Ne.symm hne)
      rw [boolPM_true, one_mul]
      exact hgt

/-- Any `ε`-approximation of degree `≤ d` with `ε < 1` induces a degree-`≤ d` threshold
representation (`PTFDegLe f d`). -/
theorem approxDegLe_implies_ptfDegLe {n d : Nat} {f : Assignment n → Bool} {ε : ℝ}
    (hε : ε < 1) (h : ApproxDegLe ℝ f ε d) : PTFDegLe f d := by
  obtain ⟨p, hp, hbound⟩ := h
  refine ⟨p, hp, fun x => ?_⟩
  have hx := abs_le.mp (hbound x)
  cases hfx : f x
  · rw [hfx] at hx
    rw [boolPM_false] at hx ⊢
    linarith
  · rw [hfx] at hx
    rw [boolPM_true] at hx ⊢
    linarith

/-- Consequently, `PTFDegLe f (approxDeg ℝ f ε)` holds whenever `0 ≤ ε < 1`. -/
theorem ptfDegLe_approxDeg {n : Nat} (f : Assignment n → Bool) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) : PTFDegLe f (approxDeg ℝ f ε) := by
  have hmem : approxDeg ℝ f ε ∈ { d : Nat | ApproxDegLe ℝ f ε d } :=
    Nat.sInf_mem ⟨n, approxDegLe_n f hε0⟩
  exact approxDegLe_implies_ptfDegLe hε1 hmem

private theorem hasDegreeLe_const_real {n : Nat} (a : ℝ) :
    HasDegreeLe ℝ 0 (fun _ : Assignment n => a) := by
  refine ⟨fun S => if S = ∅ then a else 0, fun x => ?_⟩
  have hfilt : Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ 0) = {∅} := by
    ext S; simp
  rw [hfilt, Finset.sum_singleton]
  simp

private theorem fourierChar_mul_boolPM_real {n : Nat}
    (S : Finset (Fin n)) (i : Fin n) (x : Assignment n) :
    fourierChar ℝ S x * boolPM ℝ (x i) =
      if i ∈ S then fourierChar ℝ (S.erase i) x else fourierChar ℝ (insert i S) x := by
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte]
    dsimp only [fourierChar]
    rw [← Finset.prod_erase_mul S (fun j => boolPM ℝ (x j)) hi, mul_assoc, boolPM_sq, mul_one]
  · simp only [hi, ↓reduceIte]
    dsimp only [fourierChar]
    rw [Finset.prod_insert hi, mul_comm]

private theorem hasDegreeLe_mul_boolPM_real {n d : Nat} (i : Fin n)
    {p : Assignment n → ℝ} (hp : HasDegreeLe ℝ d p) :
    HasDegreeLe ℝ (d + 1) (fun x => p x * boolPM ℝ (x i)) := by
  obtain ⟨c, hc⟩ := hp
  let filt := Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ d)
  let c' : Finset (Fin n) → ℝ := fun T =>
    ∑ S ∈ filt,
      (if (if i ∈ S then S.erase i else insert i S) = T then c S else 0)
  refine ⟨c', fun x => ?_⟩
  dsimp only
  rw [hc x, Finset.sum_mul]
  let filt1 := Finset.univ.filter (fun T : Finset (Fin n) => T.card ≤ d + 1)
  have hmap_in : ∀ S ∈ filt, (if i ∈ S then S.erase i else insert i S) ∈ filt1 := by
    intro S hS
    have hSd : S.card ≤ d := (Finset.mem_filter.mp hS).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte]
      exact le_trans Finset.card_erase_le (Nat.le_succ_of_le hSd)
    · simp only [hi, ↓reduceIte, Finset.card_insert_of_notMem hi]
      omega
  have hRHS : (∑ T ∈ filt1, c' T * fourierChar ℝ T x) =
      ∑ S ∈ filt, c S * fourierChar ℝ (if i ∈ S then S.erase i else insert i S) x := by
    dsimp only [c']
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S hS => ?_
    let T₀ := if i ∈ S then S.erase i else insert i S
    have hT₀ : T₀ ∈ filt1 := hmap_in S hS
    have hcon : ∀ T ∈ filt1,
        (if T₀ = T then c S else 0) * fourierChar ℝ T x =
          if T = T₀ then c S * fourierChar ℝ T₀ x else 0 := fun T _ => by
      by_cases h : T = T₀
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [Finset.sum_congr rfl hcon, Finset.sum_ite_eq']
    simp [hT₀, T₀]
  rw [hRHS]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [mul_assoc, fourierChar_mul_boolPM_real]
  by_cases hi : i ∈ S <;> simp [hi]

private theorem hasDegreeLe_prod_zero_indicator {N : Nat} (s : Finset (Fin N)) :
    HasDegreeLe ℝ s.card
      (fun x : Assignment N => ∏ k ∈ s, ((1 : ℝ) / 2) * (1 - boolPM ℝ (x k))) := by
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty, Finset.card_empty]
      exact hasDegreeLe_const_real 1
  | @insert k s hk ih =>
      rw [Finset.card_insert_of_notMem hk]
      have heq : (fun x : Assignment N =>
            ∏ j ∈ insert k s, ((1 : ℝ) / 2) * (1 - boolPM ℝ (x j))) =
          ((1 : ℝ) / 2) • ((fun x : Assignment N =>
              ∏ j ∈ s, ((1 : ℝ) / 2) * (1 - boolPM ℝ (x j))) -
            fun x : Assignment N =>
              (∏ j ∈ s, ((1 : ℝ) / 2) * (1 - boolPM ℝ (x j))) * boolPM ℝ (x k)) := by
        ext x
        rw [Finset.prod_insert hk]
        simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
        ring
      rw [heq]
      exact hasDegreeLe_smul _ (hasDegreeLe_sub
        (hasDegreeLe_mono (Nat.le_succ s.card) ih)
        (hasDegreeLe_mul_boolPM_real k ih))

private theorem hasDegreeLe_sum_fin {N d M : Nat} (f : Fin M → Assignment N → ℝ)
    (hf : ∀ i : Fin M, HasDegreeLe ℝ d (f i)) :
    HasDegreeLe ℝ d (fun x => ∑ i : Fin M, f i x) := by
  have hgen : ∀ s : Finset (Fin M), HasDegreeLe ℝ d (fun x => ∑ i ∈ s, f i x) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        exact hasDegreeLe_zero ℝ d
    | @insert i s hi ih =>
        have heq : (fun x : Assignment N => ∑ j ∈ insert i s, f j x) =
            f i + fun x : Assignment N => ∑ j ∈ s, f j x := by
          ext x
          simp [Finset.sum_insert hi]
        rw [heq]
        exact hasDegreeLe_add (hf i) ih
  exact hgen Finset.univ

/-- `OR_n` has threshold degree at most `1` for every `n`. -/
theorem orBool_ptfDegLe_one (n : Nat) : PTFDegLe (orBool n) 1 := by
  refine ⟨fun x => 2 * (hammingWeight x : ℝ) - 1, ?_, fun x => ?_⟩
  · have hlin : (fun x : Assignment n => 2 * (hammingWeight x : ℝ) - 1) =
        ((2 : ℝ) • fun x => (hammingWeight x : ℝ)) - fun _ => (1 : ℝ) := by
      ext x; simp
    rw [hlin]
    have hhw_deg : HasDegreeLe ℝ 1 (fun x : Assignment n => (hammingWeight x : ℝ)) := by
      have hev : (fun x : Assignment n => (hammingWeight x : ℝ)) =
          fun x => Polynomial.eval (hammingWeight x : ℝ) Polynomial.X := by
        ext x; simp
      rw [hev]
      exact hasDegreeLe_mono (d₁ := (Polynomial.X : Polynomial ℝ).natDegree) (d₂ := 1)
        (by simp) (hasDegreeLe_eval_hammingWeight n Polynomial.X)
    exact hasDegreeLe_sub (hasDegreeLe_smul 2 hhw_deg)
      (hasDegreeLe_mono (Nat.zero_le 1) (hasDegreeLe_const_real 1))
  · by_cases hx : orBool n x = true
    · obtain ⟨i, hi⟩ := (orBool_eq_true_iff n x).mp hx
      have hhw : 1 ≤ hammingWeight x :=
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      have hhwR : (1 : ℝ) ≤ (hammingWeight x : ℝ) := by exact_mod_cast hhw
      rw [hx, boolPM_true, one_mul]
      linarith
    · have hxf : orBool n x = false := Bool.eq_false_iff.mpr hx
      have hx0 : x = fun _ => false := (orBool_eq_false_iff n x).mp hxf
      have hw0 : hammingWeight x = 0 := (hammingWeight_eq_zero_iff x).mpr hx0
      rw [hxf, boolPM_false]
      dsimp only
      rw [hw0, Nat.cast_zero]
      norm_num

/-- `AND_m ∘ OR_n` has threshold degree at most `n` (independent of `m`!) for all `m, n`. -/
theorem andOrBool_ptfDegLe_inner (m n : Nat) : PTFDegLe (andOrBool m n) n := by
  let blockInd : Fin m → Assignment (m * n) → ℝ := fun i x =>
    ∏ j : Fin n, ((1 : ℝ) / 2) * (1 - boolPM ℝ ((blockEquiv m n).symm x i j))
  let P : Assignment (m * n) → ℝ := fun x => (1 : ℝ) / 2 - ∑ i : Fin m, blockInd i x
  have hind_deg : ∀ i : Fin m, HasDegreeLe ℝ n (blockInd i) := fun i => by
    let s : Finset (Fin (m * n)) := Finset.univ.image fun j : Fin n => finProdFinEquiv (i, j)
    have hinj : Function.Injective (fun j : Fin n => finProdFinEquiv (i, j)) := by
      intro a b h
      have := finProdFinEquiv.injective h
      exact (Prod.ext_iff.mp this).2
    have hcard : s.card = n := by
      dsimp only [s]
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have heq : blockInd i = fun x => ∏ k ∈ s, ((1 : ℝ) / 2) * (1 - boolPM ℝ (x k)) := by
      ext x
      dsimp only [blockInd, s]
      rw [Finset.prod_image (fun a _ b _ h => hinj h)]
      rfl
    have hdeg := hasDegreeLe_prod_zero_indicator s
    rw [hcard] at hdeg
    rwa [heq]
  have hP_deg : HasDegreeLe ℝ n P := by
    have heq : P = (fun _ => (1 : ℝ) / 2) - fun x => ∑ i : Fin m, blockInd i x := rfl
    rw [heq]
    exact hasDegreeLe_sub (hasDegreeLe_mono (Nat.zero_le n) (hasDegreeLe_const_real _))
      (hasDegreeLe_sum_fin blockInd hind_deg)
  have hfac_val : ∀ (b : Bool), ((1 : ℝ) / 2) * (1 - boolPM ℝ b) = if b then 0 else 1 := fun b => by
    cases b <;> norm_num
  have hind_nn : ∀ (i : Fin m) (x : Assignment (m * n)), 0 ≤ blockInd i x := fun i x => by
    dsimp only [blockInd]
    refine Finset.prod_nonneg fun j _ => ?_
    rw [hfac_val]
    split_ifs <;> norm_num
  refine ⟨P, hP_deg, fun x => ?_⟩
  by_cases hx : andOrBool m n x = true
  · have hzero : ∀ i : Fin m, blockInd i x = 0 := fun i => by
      have hor : orBool n ((blockEquiv m n).symm x i) = true :=
        (andBool_eq_true_iff m _).mp hx i
      obtain ⟨j₀, hj₀⟩ := (orBool_eq_true_iff n _).mp hor
      dsimp only [blockInd]
      refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      rw [hj₀, boolPM_true]
      ring
    have hPx : P x = (1 : ℝ) / 2 := by
      dsimp only [P]
      rw [Finset.sum_eq_zero fun i _ => hzero i, sub_zero]
    rw [hx, boolPM_true, one_mul, hPx]
    norm_num
  · have hxf : andOrBool m n x = false := Bool.eq_false_iff.mpr hx
    have hnot : ¬ ∀ i : Fin m, orBool n ((blockEquiv m n).symm x i) = true := fun h =>
      absurd ((andBool_eq_true_iff m _).mpr h) hx
    push Not at hnot
    obtain ⟨i₀, hi₀⟩ := hnot
    have hi0f : orBool n ((blockEquiv m n).symm x i₀) = false := Bool.eq_false_iff.mpr hi₀
    have hallf := (orBool_eq_false_iff n _).mp hi0f
    have hone : blockInd i₀ x = 1 := by
      dsimp only [blockInd]
      refine Finset.prod_eq_one fun j _ => ?_
      have hjf := congrFun hallf j
      rw [hjf, boolPM_false]
      norm_num
    have hsum_ge : 1 ≤ ∑ i : Fin m, blockInd i x := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hone]
      have hrest_nn : 0 ≤ ∑ i ∈ Finset.univ.erase i₀, blockInd i x :=
        Finset.sum_nonneg fun i _ => hind_nn i x
      linarith
    have hPx : P x ≤ -((1 : ℝ) / 2) := by
      dsimp only [P]
      linarith
    rw [hxf, boolPM_false]
    linarith

/-- **Threshold-Degree vs. Approximate-Degree Polynomial Gap
(`andOrBool_threshold_vs_approxDeg_separation`):**
for every `k ≥ 1025`, `AND_{k^2} ∘ OR_k` (on `k^3` inputs) has threshold degree at most `k`,
whereas `k < approxDeg ℝ (andOrBool (k ^ 2) k) (1 / 3)` and
`k ^ 3 ≤ 1024 * (approxDeg ℝ (andOrBool (k ^ 2) k) (1 / 3)) ^ 2`. -/
theorem andOrBool_threshold_vs_approxDeg_separation {k : Nat} (hk : 1025 ≤ k) :
    PTFDegLe (andOrBool (k ^ 2) k) k ∧
      k < approxDeg ℝ (andOrBool (k ^ 2) k) (1 / 3 : ℝ) ∧
      k ^ 3 ≤ 1024 * (approxDeg ℝ (andOrBool (k ^ 2) k) (1 / 3 : ℝ)) ^ 2 := by
  have hk1 : 1 ≤ k := by omega
  have hk2 : 1 ≤ k ^ 2 := Nat.pow_pos hk1
  have hlb := (bun_thaler_and_or_approxDeg_one_third hk2 hk1).2.1
  have hcube : k ^ 3 = k ^ 2 * k := by ring
  have hk3_le : k ^ 3 ≤ 1024 * (approxDeg ℝ (andOrBool (k ^ 2) k) (1 / 3 : ℝ)) ^ 2 := by
    rwa [hcube]
  have hk_lt_sq : k ^ 2 < (approxDeg ℝ (andOrBool (k ^ 2) k) (1 / 3 : ℝ)) ^ 2 := by
    have h1025 : 1024 * k ^ 2 < k ^ 3 := by
      have hpos : 0 < k ^ 2 := Nat.pow_pos hk1
      calc 1024 * k ^ 2 < 1025 * k ^ 2 := by nlinarith
        _ ≤ k * k ^ 2 := Nat.mul_le_mul_right (k ^ 2) hk
        _ = k ^ 3 := by ring
    omega
  have hk_lt : k < approxDeg ℝ (andOrBool (k ^ 2) k) (1 / 3 : ℝ) := by
    nlinarith
  exact ⟨andOrBool_ptfDegLe_inner (k ^ 2) k, hk_lt, hk3_le⟩

/-! ## Section 3: Exact `PARITY` Dual & Multi-Level Iterated Block Compositions -/

/-- Canonical parity Boolean function on `Assignment n`: `true` iff Hamming weight is odd. -/
def parityBool (n : Nat) : Assignment n → Bool :=
  fun x => decide (hammingWeight x % 2 = 1)

private theorem hammingWeight_succ {n : Nat} (x : Assignment (n + 1)) :
    hammingWeight x =
      hammingWeight (fun i : Fin n => x i.castSucc) + (if x (Fin.last n) = true then 1 else 0) := by
  dsimp only [hammingWeight]
  let equiv : Fin (n + 1) ≃ Option (Fin n) :=
    { toFun := fun k => if h : k.val < n then some ⟨k.val, h⟩ else none
      invFun := fun o => match o with | some i => i.castSucc | none => Fin.last n
      left_inv := fun k => by
        by_cases h : k.val < n
        · simp only [h, ↓reduceDIte]
          ext; rfl
        · simp only [h, ↓reduceDIte]
          ext
          simp only [Fin.val_last]
          omega
      right_inv := fun o => by
        cases o with
        | some i =>
            have hi : (i.castSucc : Fin (n + 1)).val < n := i.isLt
            simp only [hi, ↓reduceDIte]
            rfl
        | none =>
            have hnot : ¬ (Fin.last n : Fin (n + 1)).val < n := by simp
            simp only [hnot, ↓reduceDIte] }
  have hbij : (Finset.univ.filter fun k : Fin (n + 1) => x k = true).card =
      (Finset.univ.filter fun o : Option (Fin n) =>
        x (equiv.symm o) = true).card := by
    refine Finset.card_bij (fun k _ => equiv k) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      rwa [equiv.symm_apply_apply]
    · intro a _ b _ hab
      exact equiv.injective hab
    · intro o ho
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho
      exact ⟨equiv.symm o, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho⟩, equiv.apply_symm_apply o⟩
  rw [hbij]
  have hsplit : (Finset.univ.filter fun o : Option (Fin n) => x (equiv.symm o) = true) =
      ((Finset.univ.filter fun i : Fin n => x i.castSucc = true).image some) ∪
      (if x (Fin.last n) = true then {none} else ∅) := by
    ext o
    cases o with
    | some i =>
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_image, Option.some.injEq, exists_eq_right]
        split_ifs <;> simp [equiv]
    | none =>
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_image, reduceCtorEq, and_false, exists_false, false_or]
        split_ifs with hlast <;> simp [equiv, hlast]
  have hdisj : Disjoint
      ((Finset.univ.filter fun i : Fin n => x i.castSucc = true).image some)
      (if x (Fin.last n) = true then {none} else ∅) := by
    refine Finset.disjoint_left.mpr fun o ho1 ho2 => ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ho1
    split_ifs at ho2 with hlast
    · simp at ho2
    · exact Finset.notMem_empty _ ho2
  rw [hsplit, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h => Option.some.inj h)]
  congr 1
  split_ifs <;> simp only [Finset.card_singleton, Finset.card_empty]

/-- Exact Fourier sign formula for `parityBool`:
`boolPM F (parityBool n x) = (-1 : F) ^ (n + 1) * fourierChar F Finset.univ x`. -/
theorem boolPM_parityBool {F : Type} [CommRing F] (n : Nat) (x : Assignment n) :
    boolPM F (parityBool n x) = (-1 : F) ^ (n + 1) * fourierChar F Finset.univ x := by
  induction n with
  | zero =>
      have hw : hammingWeight x = 0 := by
        dsimp only [hammingWeight]
        simp [Finset.univ_eq_empty]
      simp [parityBool, hw, fourierChar]
  | succ n ih =>
      let x' : Assignment n := fun i => x i.castSucc
      have ih' := ih x'
      have hchar : fourierChar F Finset.univ x =
          fourierChar F Finset.univ x' * boolPM F (x (Fin.last n)) := by
        dsimp only [fourierChar, x']
        exact Fin.prod_univ_castSucc (fun i => boolPM F (x i))
      have hw := hammingWeight_succ x
      dsimp only [parityBool]
      rw [hw, hchar]
      dsimp only [parityBool] at ih'
      cases hlast : x (Fin.last n)
      · simp only [hlast, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, boolPM_false]
        rw [ih']
        rw [show (n + 1 + 1 : Nat) = (n + 1) + 1 from rfl, pow_succ]
        ring
      · simp only [hlast, ↓reduceIte, boolPM_true]
        have hflip : decide ((hammingWeight (fun i : Fin n => x i.castSucc) + 1) % 2 = 1) =
            !(decide (hammingWeight (fun i : Fin n => x i.castSucc) % 2 = 1)) := by
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
          omega
        rw [hflip, boolPM_not, ih', show (n + 1 + 1 : Nat) = (n + 1) + 1 from rfl, pow_succ]
        ring

/-- Exact normalized dual witness for `parityBool n`: `(-1)^(n+1) / 2^n * χ_univ`. -/
def parityDual (n : Nat) : Assignment n → ℚ :=
  fun x => ((-1 : ℚ) ^ (n + 1) / (2 : ℚ) ^ n) * fourierChar ℚ Finset.univ x

/-- `parityDual n` has pure high degree `n`. -/
theorem parityDual_pureHighDeg (n : Nat) : PureHighDeg ℚ (parityDual n) n := by
  intro S hS
  have hex : ∃ i₀ : Fin n, i₀ ∉ S := by
    by_contra hall
    push Not at hall
    have huniv : S = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    rw [huniv, Finset.card_univ, Fintype.card_fin] at hS
    omega
  obtain ⟨i₀, hi₀⟩ := hex
  let flipAt : Assignment n ≃ Assignment n :=
    { toFun := fun x i => if i = i₀ then !x i else x i
      invFun := fun x i => if i = i₀ then !x i else x i
      left_inv := fun x => by
        ext i
        dsimp only
        split_ifs <;> simp
      right_inv := fun x => by
        ext i
        dsimp only
        split_ifs <;> simp }
  have hS_eq : ∀ x : Assignment n, fourierChar ℚ S (flipAt x) = fourierChar ℚ S x := fun x => by
    dsimp only [fourierChar, flipAt]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hne : i ≠ i₀ := fun h => hi₀ (h ▸ hi)
    simp [hne]
  have hU_neg : ∀ x : Assignment n,
      fourierChar ℚ Finset.univ (flipAt x) = -fourierChar ℚ Finset.univ x := fun x => by
    dsimp only [fourierChar, flipAt]
    have hrest : (∏ j ∈ Finset.univ.erase i₀,
          boolPM ℚ (if j = i₀ then !x j else x j)) =
        ∏ j ∈ Finset.univ.erase i₀, boolPM ℚ (x j) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      simp [(Finset.mem_erase.mp hj).1]
    calc (∏ j : Fin n, boolPM ℚ (if j = i₀ then !x j else x j))
        = (∏ j ∈ Finset.univ.erase i₀, boolPM ℚ (if j = i₀ then !x j else x j)) *
            boolPM ℚ (if i₀ = i₀ then !x i₀ else x i₀) :=
          (Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i₀)).symm
      _ = (∏ j ∈ Finset.univ.erase i₀, boolPM ℚ (x j)) * (-boolPM ℚ (x i₀)) := by
          rw [hrest]; simp only [↓reduceIte, boolPM_not]
      _ = -((∏ j ∈ Finset.univ.erase i₀, boolPM ℚ (x j)) * boolPM ℚ (x i₀)) := by ring
      _ = -(∏ j : Fin n, boolPM ℚ (x j)) := by
          rw [Finset.prod_erase_mul Finset.univ (fun j => boolPM ℚ (x j)) (Finset.mem_univ i₀)]
  have hsum0 : (∑ x : Assignment n, fourierChar ℚ S x * fourierChar ℚ Finset.univ x) = 0 := by
    have hneg : (∑ x : Assignment n, fourierChar ℚ S (flipAt x) * fourierChar ℚ Finset.univ (flipAt x)) =
        -(∑ x : Assignment n, fourierChar ℚ S x * fourierChar ℚ Finset.univ x) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hS_eq, hU_neg]
      ring
    rw [Fintype.sum_equiv flipAt _ (fun y => fourierChar ℚ S y * fourierChar ℚ Finset.univ y)
      (fun _ => rfl)] at hneg
    linarith
  dsimp only [dotFun, parityDual]
  have hrew : (∑ x : Assignment n,
        ((-1 : ℚ) ^ (n + 1) / (2 : ℚ) ^ n) * fourierChar ℚ Finset.univ x *
          fourierChar ℚ S x) =
      ((-1 : ℚ) ^ (n + 1) / (2 : ℚ) ^ n) *
        ∑ x : Assignment n, fourierChar ℚ S x * fourierChar ℚ Finset.univ x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hrew, hsum0, mul_zero]

/-- `parityDual n` has unit `L₁` norm (`l1Norm (parityDual n) = 1`). -/
theorem parityDual_l1Norm (n : Nat) : l1Norm (parityDual n) = 1 := by
  dsimp only [l1Norm, parityDual]
  have h2n_pos : (0 : ℚ) < (2 : ℚ) ^ n := by positivity
  have h2n_ne : (2 : ℚ) ^ n ≠ 0 := ne_of_gt h2n_pos
  have hterm : ∀ x : Assignment n,
      |((-1 : ℚ) ^ (n + 1) / (2 : ℚ) ^ n) * fourierChar ℚ Finset.univ x| =
        ((2 : ℚ) ^ n)⁻¹ := fun x => by
    have hch : |fourierChar ℚ Finset.univ x| = 1 := by
      dsimp only [fourierChar]
      rw [Finset.abs_prod]
      refine Finset.prod_eq_one fun i _ => by rw [abs_boolPM]
    rw [abs_mul, hch, mul_one, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos h2n_pos, one_div]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul]
  push_cast
  field_simp [h2n_ne]

/-- `parityDual n` achieves exact correlation `1` with `parityBool n`. -/
theorem parityDual_dotPM (n : Nat) : dotPM (parityDual n) (parityBool n) = 1 := by
  dsimp only [dotPM, dotFun, parityDual]
  have h2n_ne : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hterm : ∀ x : Assignment n,
      ((-1 : ℚ) ^ (n + 1) / (2 : ℚ) ^ n) * fourierChar ℚ Finset.univ x *
          boolPM ℚ (parityBool n x) =
        ((2 : ℚ) ^ n)⁻¹ := fun x => by
    rw [boolPM_parityBool]
    have hsq1 : (-1 : ℚ) ^ (n + 1) * (-1 : ℚ) ^ (n + 1) = 1 := by
      rw [← mul_pow]; simp
    have hsq2 : fourierChar ℚ Finset.univ x * fourierChar ℚ Finset.univ x = 1 :=
      fourierChar_sq ℚ Finset.univ x
    calc ((-1 : ℚ) ^ (n + 1) / (2 : ℚ) ^ n) * fourierChar ℚ Finset.univ x *
          ((-1 : ℚ) ^ (n + 1) * fourierChar ℚ Finset.univ x)
        = (((-1 : ℚ) ^ (n + 1) * (-1 : ℚ) ^ (n + 1)) *
            (fourierChar ℚ Finset.univ x * fourierChar ℚ Finset.univ x)) / (2 : ℚ) ^ n := by ring
      _ = ((2 : ℚ) ^ n)⁻¹ := by rw [hsq1, hsq2, one_mul, one_div]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul]
  push_cast
  field_simp [h2n_ne]

/-- `parityDual n` has zero `L₁` sign error (`l1Err (parityDual n) (parityBool n) = 0`). -/
theorem parityDual_l1Err (n : Nat) : l1Err (parityDual n) (parityBool n) = 0 := by
  have heq := dotPM_eq_l1Norm_sub_two_l1Err (parityDual n) (parityBool n)
  rw [parityDual_dotPM, parityDual_l1Norm] at heq
  linarith

/-- `parityDual n` sums to `0` for all `n ≥ 1`. -/
theorem parityDual_sum_eq_zero {n : Nat} (hn : 1 ≤ n) :
    (∑ x : Assignment n, parityDual n x) = 0 :=
  pureHighDeg_sum_eq_zero hn (parityDual_pureHighDeg n)

/-- Exact approximate degree of `parityBool n`: `approxDeg ℝ (parityBool n) ε = n`
for every `0 ≤ ε < 1`. -/
theorem parityBool_approxDeg_eq (n : Nat) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    approxDeg ℝ (parityBool n) ε = n := by
  have hw := isDualWitness_rat_cast_ge_real (parityDual_pureHighDeg n)
    (parityDual_l1Norm n) (le_of_eq (parityDual_dotPM n).symm)
    (by simpa using hε1 : ε < ((1 : ℚ) : ℝ))
  have hge : n ≤ approxDeg ℝ (parityBool n) ε := le_approxDeg_of_dual hε0 hw
  have hdeg_le : HasDegreeLe ℝ n (fun x => boolPM ℝ (parityBool n x)) := by
    have heq : (fun x : Assignment n => boolPM ℝ (parityBool n x)) =
        (-1 : ℝ) ^ (n + 1) • fourierChar ℝ (Finset.univ : Finset (Fin n)) := by
      ext x
      simp [boolPM_parityBool]
    rw [heq]
    exact hasDegreeLe_smul _ (hasDegreeLe_fourierChar (by
      rw [Finset.card_univ, Fintype.card_fin]))
  have hle : approxDeg ℝ (parityBool n) ε ≤ n :=
    approxDeg_le ⟨fun x => boolPM ℝ (parityBool n x), hdeg_le, fun x => by
      simpa [sub_self, abs_zero] using hε0⟩
  exact Nat.le_antisymm hle hge

/-- **Composition `AND_m ∘ PARITY_n` Lower Bound (`bun_thaler_and_parity_lb`):**
for all `m, n ≥ 1` and `0 ≤ ε < 256 / 281`,
`orDualDeg m * n ≤ approxDeg ℝ (compBlock (andBool m) (parityBool n)) ε` and
`m * n ^ 2 ≤ 32 * (approxDeg ℝ (compBlock (andBool m) (parityBool n)) ε) ^ 2` (`Ω(n √m)`). -/
theorem bun_thaler_and_parity_lb {m n : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 256 / 281) :
    orDualDeg m * n ≤ approxDeg ℝ (compBlock (andBool m) (parityBool n)) ε ∧
      m * n ^ 2 ≤ 32 * (approxDeg ℝ (compBlock (andBool m) (parityBool n)) ε) ^ 2 := by
  let ψ := dualBlockCompose (explicitANDDual m) (parityDual n)
  have hdeg : PureHighDeg ℚ ψ (orDualDeg m * n) :=
    dualBlockCompose_pureHighDeg (explicitANDDual_pureHighDeg hm) (parityDual_pureHighDeg n)
  have hl1 : l1Norm ψ = 1 :=
    (dualBlockCompose_l1Norm_eq (parityDual_sum_eq_zero hn)
      (parityDual_l1Norm n)).trans (explicitANDDual_l1Norm hm)
  have hcorr : (256 / 281 : ℚ) ≤ dotPM ψ (compBlock (andBool m) (parityBool n)) := by
    have hg := dualBlockCompose_corr_general (explicitANDDual m) (parityDual_sum_eq_zero hn)
      (parityDual_l1Norm n) (andBool m) (parityBool n)
    rw [parityDual_l1Err, mul_zero, zero_mul, sub_zero] at hg
    exact le_trans (explicitANDDual_corr hm) hg
  have hεq : ε < ((256 / 281 : ℚ) : ℝ) := by norm_num; exact hε
  have hw := isDualWitness_rat_cast_ge_real hdeg hl1 hcorr hεq
  have hlb := le_approxDeg_of_dual hε0 hw
  have hm32 := le_32_mul_orDualDeg_sq hm
  have hsq : (orDualDeg m * n) ^ 2 ≤
      (approxDeg ℝ (compBlock (andBool m) (parityBool n)) ε) ^ 2 := Nat.pow_le_pow_left hlb 2
  have hmn : m * n ^ 2 ≤ 32 * (approxDeg ℝ (compBlock (andBool m) (parityBool n)) ε) ^ 2 := by
    calc m * n ^ 2
        ≤ (32 * (orDualDeg m) ^ 2) * n ^ 2 := Nat.mul_le_mul_right (n ^ 2) hm32
      _ = 32 * (orDualDeg m * n) ^ 2 := by ring
      _ ≤ 32 * (approxDeg ℝ (compBlock (andBool m) (parityBool n)) ε) ^ 2 :=
          Nat.mul_le_mul_left 32 hsq
  exact ⟨hlb, hmn⟩

/-- **Three-Level Composition `(AND_m ∘ OR_n) ∘ PARITY_k` Lower Bound
(`bun_thaler_and_or_parity_lb`):**
for all `m, n, k ≥ 1` and `0 ≤ ε < 206 / 281`,
`orDualDeg m * orDualDeg n * k ≤ approxDeg ℝ (compBlock (andOrBool m n) (parityBool k)) ε` and
`m * n * k ^ 2 ≤ 1024 * (approxDeg ℝ (compBlock (andOrBool m n) (parityBool k)) ε) ^ 2`. -/
theorem bun_thaler_and_or_parity_lb {m n k : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n) (hk : 1 ≤ k)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 206 / 281) :
    orDualDeg m * orDualDeg n * k ≤
        approxDeg ℝ (compBlock (andOrBool m n) (parityBool k)) ε ∧
      m * n * k ^ 2 ≤
        1024 * (approxDeg ℝ (compBlock (andOrBool m n) (parityBool k)) ε) ^ 2 := by
  let ψ := dualBlockCompose (andOrDual m n) (parityDual k)
  have hdeg : PureHighDeg ℚ ψ ((orDualDeg m * orDualDeg n) * k) :=
    dualBlockCompose_pureHighDeg (andOrDual_pureHighDeg hm hn) (parityDual_pureHighDeg k)
  have hl1 : l1Norm ψ = 1 :=
    (dualBlockCompose_l1Norm_eq (parityDual_sum_eq_zero hk)
      (parityDual_l1Norm k)).trans (andOrDual_l1Norm hm hn)
  have hcorr : (206 / 281 : ℚ) ≤ dotPM ψ (compBlock (andOrBool m n) (parityBool k)) := by
    have hg := dualBlockCompose_corr_general (andOrDual m n) (parityDual_sum_eq_zero hk)
      (parityDual_l1Norm k) (andOrBool m n) (parityBool k)
    rw [parityDual_l1Err, mul_zero, zero_mul, sub_zero] at hg
    exact le_trans (andOrDual_corr hm hn) hg
  have hεq : ε < ((206 / 281 : ℚ) : ℝ) := by norm_num; exact hε
  have hw := isDualWitness_rat_cast_ge_real hdeg hl1 hcorr hεq
  have hlb := le_approxDeg_of_dual hε0 hw
  have hm32 : m ≤ 32 * (orDualDeg m) ^ 2 := le_32_mul_orDualDeg_sq hm
  have hn32 : n ≤ 32 * (orDualDeg n) ^ 2 := le_32_mul_orDualDeg_sq hn
  have hsq : ((orDualDeg m * orDualDeg n) * k) ^ 2 ≤
      (approxDeg ℝ (compBlock (andOrBool m n) (parityBool k)) ε) ^ 2 :=
    Nat.pow_le_pow_left hlb 2
  have hmnk : m * n * k ^ 2 ≤
      1024 * (approxDeg ℝ (compBlock (andOrBool m n) (parityBool k)) ε) ^ 2 := by
    calc m * n * k ^ 2
        ≤ (32 * (orDualDeg m) ^ 2) * (32 * (orDualDeg n) ^ 2) * k ^ 2 :=
            Nat.mul_le_mul_right (k ^ 2) (Nat.mul_le_mul hm32 hn32)
      _ = 1024 * ((orDualDeg m * orDualDeg n) * k) ^ 2 := by ring
      _ ≤ 1024 * (approxDeg ℝ (compBlock (andOrBool m n) (parityBool k)) ε) ^ 2 :=
          Nat.mul_le_mul_left 1024 hsq
  exact ⟨hlb, hmnk⟩

/-- Inductive `k`-level block-composition dual chain carrying pure high degree `deg`, unit `L₁`
norm, and tracked correlation lower bound `corrLB`. -/
inductive DualChain : Nat → Type where
  /- Base layer: an `n`-variable Boolean function with dual witness `ψ` of pure high degree `D`,
  unit `L₁` norm, and correlation at least `c`. -/
  | base {n : Nat} (f : Assignment n → Bool) (ψ : Assignment n → ℚ)
      (D : Nat) (hD : PureHighDeg ℚ ψ D) (hl1 : l1Norm ψ = 1)
      (c : ℚ) (hc : c ≤ dotPM ψ f) : DualChain n
  /- Inductive step: composes `outer` (`m` blocks) with inner `(g, ψ_g)` (`n` bits each) of
  pure high degree `D₂ ≥ 1`, unit `L₁` norm, and sign error `l1Err ψ_g g ≤ e₂`. -/
  | step {m n : Nat} (outer : DualChain m) (g : Assignment n → Bool) (ψ_g : Assignment n → ℚ)
      (D₂ : Nat) (hD₂ : 1 ≤ D₂) (hPure : PureHighDeg ℚ ψ_g D₂) (hl1 : l1Norm ψ_g = 1)
      (e₂ : ℚ) (he₂ : l1Err ψ_g g ≤ e₂) : DualChain (m * n)

/-- Boolean function computed by a `DualChain`. -/
def DualChain.fn : {n : Nat} → DualChain n → (Assignment n → Bool)
  | _, .base f _ _ _ _ _ _ => f
  | _, .step outer g _ _ _ _ _ _ _ => compBlock outer.fn g

/-- Iterated dual witness constructed by a `DualChain` via repeated `dualBlockCompose`. -/
def DualChain.dual : {n : Nat} → DualChain n → (Assignment n → ℚ)
  | _, .base _ ψ _ _ _ _ _ => ψ
  | _, .step outer _ ψ_g _ _ _ _ _ _ => dualBlockCompose outer.dual ψ_g

/-- Multiplicative pure-high-degree guarantee across all layers of a `DualChain`. -/
def DualChain.deg : {n : Nat} → DualChain n → Nat
  | _, .base _ _ D _ _ _ _ => D
  | _, .step outer _ _ D₂ _ _ _ _ _ => outer.deg * D₂

/-- Cumulative rational correlation lower bound tracked by a `DualChain`. -/
def DualChain.corrLB : {n : Nat} → DualChain n → ℚ
  | _, .base _ _ _ _ _ c _ => c
  | _, .step (m := m) outer _ _ _ _ _ _ e₂ _ => outer.corrLB - 4 * (m : ℚ) * e₂

/-- **Multi-Level Pure High Degree (`dualChain_pureHighDeg`):**
every `DualChain` achieves multiplicative pure high degree `C.deg`. -/
theorem dualChain_pureHighDeg : {n : Nat} → (C : DualChain n) → PureHighDeg ℚ C.dual C.deg
  | _, .base _ _ _ hD _ _ _ => hD
  | _, .step outer _ _ _ _ hPure _ _ _ =>
      dualBlockCompose_pureHighDeg (dualChain_pureHighDeg outer) hPure

/-- **Multi-Level Unit `L₁` Norm (`dualChain_l1Norm`):**
every `DualChain` dual witness has `l1Norm C.dual = 1`. -/
theorem dualChain_l1Norm : {n : Nat} → (C : DualChain n) → l1Norm C.dual = 1
  | _, .base _ _ _ _ hl1 _ _ => hl1
  | _, .step outer _ _ _ hD₂ hPure hl1 _ _ =>
      (dualBlockCompose_l1Norm_eq (pureHighDeg_sum_eq_zero hD₂ hPure) hl1).trans
        (dualChain_l1Norm outer)

/-- **Multi-Level Correlation Lower Bound (`dualChain_corr`):**
`C.corrLB ≤ dotPM C.dual C.fn` for every `DualChain`. -/
theorem dualChain_corr : {n : Nat} → (C : DualChain n) → C.corrLB ≤ dotPM C.dual C.fn
  | _, .base _ _ _ _ _ _ hc => hc
  | _, .step (m := m) outer g ψ_g _ hD₂ hPure hl1 e₂ he₂ => by
      have hg := dualBlockCompose_corr_general outer.dual
        (pureHighDeg_sum_eq_zero hD₂ hPure) hl1 outer.fn g
      have hl1_outer := dualChain_l1Norm outer
      rw [hl1_outer, mul_one] at hg
      have hsub : outer.corrLB - 4 * (m : ℚ) * e₂ ≤
          dotPM outer.dual outer.fn - 4 * (m : ℚ) * l1Err ψ_g g := by
        have hm0 : (0 : ℚ) ≤ 4 * (m : ℚ) := by positivity
        nlinarith [dualChain_corr outer, he₂]
      exact le_trans hsub hg

/-- **Multi-Level Approximate-Degree Lower Bound (`dualChain_approxDeg_lb`):**
for any `DualChain C` and `0 ≤ ε < C.corrLB`, `C.deg ≤ approxDeg ℝ C.fn ε`. -/
theorem dualChain_approxDeg_lb {n : Nat} (C : DualChain n) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε < (C.corrLB : ℝ)) :
    C.deg ≤ approxDeg ℝ C.fn ε :=
  le_approxDeg_of_dual hε0
    (isDualWitness_rat_cast_ge_real (dualChain_pureHighDeg C) (dualChain_l1Norm C)
      (dualChain_corr C) hε)

end PNP.BunThalerAC0ApproxDegreeLB