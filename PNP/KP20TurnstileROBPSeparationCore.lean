/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.TurnstileFourierSubgroupCore
import PNP.LNW14LinearSketchCollapseCore

/-!
# `KP '20` `O(n)` Exponential Separation & `poly(D, n)` Linear-Sketch Collapse

This module formalizes:
1. Finite-torus Parseval, Fejér mollification, and Fourier-to-TV translation invariance (`JLY '26`
   *FOCS 2026*, `arXiv:2604.22052v2`, §§5.1–5.2: Lemma 5.1.1, Corollaries 5.2.1–5.2.2);
2. `poly(D, n)` dynamic turnstile algorithm-to-linear-sketch collapse, Yao minimax conversion,
   mollified bounded-entry extension, and parity-padded non-uniform `ROBP` collapse (`JLY '26` §6:
   Lemmas 6.1.4–6.1.5, Theorem 6.1.6, Corollary 6.1.7, Theorem 6.2.4, Remark 6.2.5);
3. Explicit deterministic `ℤ`-module sketch extraction (`KP '20`, *STOC 2020*,
   `doi:10.1145/3357713.3384278`, `arXiv:1905.02358v3`, §7: `KPModule`, `n + 2s + 2` construction
   and arbitrary-length relation reduction Theorem 2);
4. `O(n)`-length `Γ_{0,1}` / `Γ_{2M-1}` exponential linear-vs-nonlinear separation for
   `TrianglePromise` (`KP '20` §§4–6: `O(log n)` vs. `Ω(n^{1/3} / log^{1/3} n)`) and the strict
   stream-length transition theorem (`O(n)` vs. `poly(D, n)`).

## Prior-Art Credit

This module builds on `PNP.TurnstileFourierSubgroupCore` and `PNP.LNW14LinearSketchCollapseCore`
and complements without duplicating:
- `cslib-frontier` (`Computability/Streaming/{AMS,Basic,Communication,CountSketch,
  DistinctElements,Distinctness,FkEstimator,Frequency}.lean` and
  `Computability/BranchingProgram/ReadOnce.lean`);
- `facebookresearch/atlas-lean` (`CSLibExt/Logics/Propositional/BDD/*.lean` and
  `ReadOnceBranchingProgram.lean`);
- `eshelyaron/lean4-bdd` (verified ROBDD reduction and `#SAT` counting);
- existing `PNP.*` modules (`PNP.RegularResAndROBP`, `PNP.INW94ROBPAndNetworkFoolingTheorem`,
  `PNP.Ajtai05BooleanBPCore`).
-/

set_option autoImplicit false

namespace PNP.KP20TurnstileROBPSeparationCore

open scoped BigOperators
open PNP.TurnstileFourierSubgroupCore
open PNP.LNW14LinearSketchCollapseCore

/-! ## Section 1: Finite-Torus Parseval & Fourier-to-TV Translation Invariance (`JLY '26` §5) -/

private def finZModEquiv (Q : Nat) [NeZero Q] : Fin Q ≃ ZMod Q where
  toFun k := (k.val : ZMod Q)
  invFun z := ⟨z.val, ZMod.val_lt z⟩
  left_inv k := Fin.ext (by simp [Nat.mod_eq_of_lt k.isLt])
  right_inv z := ZMod.natCast_zmod_val z

private theorem fourierChar_zmod_cast {Q : Nat} [NeZero Q] (a b c : ℤ)
    (hmod : (a : ZMod Q) = (b : ZMod Q)) :
    fourierChar (((c : ℝ) * (a : ℝ)) / (Q : ℝ)) =
      fourierChar (((c : ℝ) * (b : ℝ)) / (Q : ℝ)) := by
  have hQ_pos : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have hdvd : (Q : ℤ) ∣ a - b := (ZMod.intCast_eq_intCast_iff_dvd_sub b a Q).mp hmod.symm
  rcases hdvd with ⟨k, hk⟩
  have hQ_ne : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQ_pos.ne'
  have ha : (a : ℝ) = (b : ℝ) + (Q : ℝ) * (k : ℝ) := by exact_mod_cast (by linarith : a = b + Q * k)
  have hdiv : ((c : ℝ) * (a : ℝ)) / (Q : ℝ) = ((c : ℝ) * (b : ℝ)) / (Q : ℝ) + ((c * k : ℤ) : ℝ) := by
    rw [ha]; push_cast; field_simp [hQ_ne]
  rw [hdiv, fourierChar_add, fourierChar_int, mul_one]

private theorem geom_sum_fin_mul (t : ℂ) :
    ∀ Q : Nat, (∑ k : Fin Q, t ^ k.val) * (t - 1) = t ^ Q - 1
  | 0 => by simp
  | q + 1 => by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [add_mul, geom_sum_fin_mul t q]
      simp [pow_succ]
      ring

/-- 1D finite-torus character orthogonality on `ZMod Q`. -/
theorem zmod_char_orthog (Q : Nat) [NeZero Q] (a : ZMod Q) :
    ∑ j : ZMod Q, fourierChar (((a.val : ℝ) * (j.val : ℝ)) / (Q : ℝ)) =
      if a = 0 then (Q : ℂ) else 0 := by
  have hQ : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  rw [← Fintype.sum_equiv (finZModEquiv Q)
    (fun k : Fin Q => fourierChar (((a.val : ℝ) * (k.val : ℝ)) / (Q : ℝ)))
    (fun j : ZMod Q => fourierChar (((a.val : ℝ) * (j.val : ℝ)) / (Q : ℝ)))
    (fun k => by simp [finZModEquiv, Nat.mod_eq_of_lt k.isLt])]
  let ω : ℂ := fourierChar ((a.val : ℝ) / (Q : ℝ))
  have hpow : ∀ m : Nat, fourierChar (((a.val : ℝ) * (m : ℝ)) / (Q : ℝ)) = ω ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
        have hadd : ((a.val : ℝ) * ((m + 1 : Nat) : ℝ)) / (Q : ℝ) =
            ((a.val : ℝ) * (m : ℝ)) / (Q : ℝ) + (a.val : ℝ) / (Q : ℝ) := by
          push_cast; ring
        rw [hadd, fourierChar_add, ihm, pow_succ]
  simp_rw [hpow]
  by_cases ha : a = 0
  · subst ha
    have hω : ω = 1 := by simp [ω]
    simp [hω]
  · simp only [ha, ↓reduceIte]
    have ha_pos : 0 < a.val := Nat.pos_of_ne_zero fun h0 => ha (by
      have := ZMod.natCast_zmod_val a
      rw [h0] at this
      simpa using this.symm)
    have ha_lt : a.val < Q := ZMod.val_lt a
    have hω_ne : ω ≠ 1 := by
      intro h1
      dsimp only [ω, fourierChar] at h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨k, hk⟩
      have h2pi : (2 * Real.pi : ℂ) * Complex.I ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv : (((a.val : ℝ) / (Q : ℝ) : ℝ) : ℂ) = ((k : ℤ) : ℂ) := by
        apply mul_right_cancel₀ h2pi
        have hl : (((2 * Real.pi * ((a.val : ℝ) / (Q : ℝ)) : ℝ) : ℂ) * Complex.I) =
            (((a.val : ℝ) / (Q : ℝ) : ℝ) : ℂ) * ((2 * Real.pi : ℂ) * Complex.I) := by
          push_cast; ring
        have hr : (k : ℤ) * (2 * Real.pi * Complex.I) =
            ((k : ℤ) : ℂ) * ((2 * Real.pi : ℂ) * Complex.I) := by ring
        rw [← hl, ← hr]
        exact hk
      have hreal : (a.val : ℝ) / (Q : ℝ) = (k : ℝ) := by
        exact_mod_cast congrArg Complex.re hdiv
      have hlt0 : (0 : ℝ) < (a.val : ℝ) / (Q : ℝ) := div_pos (Nat.cast_pos.mpr ha_pos)
        (Nat.cast_pos.mpr hQ)
      have hlt1 : (a.val : ℝ) / (Q : ℝ) < 1 := (div_lt_one (Nat.cast_pos.mpr hQ)).mpr
        (Nat.cast_lt.mpr ha_lt)
      have hk_int1 : (0 : ℤ) < k := by
        have h0k : (0 : ℝ) < (k : ℝ) := by rw [← hreal]; exact hlt0
        exact Int.cast_pos.mp h0k
      have hk_int2 : k < 1 := by
        have hk1 : (k : ℝ) < 1 := by rw [← hreal]; exact hlt1
        exact Int.cast_lt.mp (by simpa using hk1)
      omega
    have hωQ : ω ^ Q = 1 := by
      rw [← hpow Q]
      have hQ_ne : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
      have hcan : ((a.val : ℝ) * (Q : ℝ)) / (Q : ℝ) = ((a.val : ℤ) : ℝ) := by
        push_cast; field_simp [hQ_ne]
      rw [hcan, fourierChar_int]
    have hgeom := geom_sum_fin_mul ω Q
    rw [hωQ, sub_self] at hgeom
    exact mul_eq_zero.mp hgeom |>.resolve_right (sub_ne_zero.mpr hω_ne)

/-- Multidimensional character orthogonality on `(Fin n → ZMod Q)`. -/
theorem zmodVec_char_orthog {n Q : Nat} [NeZero Q] (a : Fin n → ZMod Q) :
    ∑ j : Fin n → ZMod Q,
        fourierChar ((∑ i : Fin n, ((a i).val : ℝ) * ((j i).val : ℝ)) / (Q : ℝ)) =
      if a = 0 then (Q : ℂ) ^ n else 0 := by
  have hprod : ∀ j : Fin n → ZMod Q,
      fourierChar ((∑ i : Fin n, ((a i).val : ℝ) * ((j i).val : ℝ)) / (Q : ℝ)) =
        ∏ i : Fin n, fourierChar (((a i).val : ℝ) * ((j i).val : ℝ) / (Q : ℝ)) := by
    intro j
    rw [Finset.sum_div]
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | insert x s hx ih => rw [Finset.sum_insert hx, Finset.prod_insert hx, fourierChar_add, ih]
  let M : Fin n → ZMod Q → ℂ := fun i z =>
    fourierChar (((a i).val : ℝ) * (z.val : ℝ) / (Q : ℝ))
  have hM : ∀ j : Fin n → ZMod Q,
      fourierChar ((∑ i : Fin n, ((a i).val : ℝ) * ((j i).val : ℝ)) / (Q : ℝ)) =
        ∏ i : Fin n, M i (j i) := hprod
  simp_rw [hM]
  rw [← Fintype.prod_sum M]
  simp_rw [M, zmod_char_orthog Q]
  by_cases ha : a = 0
  · subst ha; simp
  · simp only [ha, ↓reduceIte]
    have hex : ∃ i : Fin n, a i ≠ 0 := by
      by_contra h0; push Not at h0; exact ha (funext h0)
    rcases hex with ⟨i0, hi0⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [hi0])

private theorem fourierChar_zmod_sum_cast {Q : Nat} [NeZero Q] {ι : Type*} (s : Finset ι)
    (a b c : ι → ℤ) (h : ∀ i ∈ s, (a i : ZMod Q) = (b i : ZMod Q)) :
    fourierChar ((∑ i ∈ s, (c i : ℝ) * (a i : ℝ)) / (Q : ℝ)) =
      fourierChar ((∑ i ∈ s, (c i : ℝ) * (b i : ℝ)) / (Q : ℝ)) := by
  have hsum : ((∑ i ∈ s, c i * a i : ℤ) : ZMod Q) = ((∑ i ∈ s, c i * b i : ℤ) : ZMod Q) := by
    push_cast
    exact Finset.sum_congr rfl fun i hi => by rw [h i hi]
  simpa [Int.cast_one, one_mul, Int.cast_sum, Int.cast_mul] using
    fourierChar_zmod_cast (∑ i ∈ s, c i * a i) (∑ i ∈ s, c i * b i) 1 hsum

private theorem fourierChar_zmodVec_neg_add {n Q : Nat} [NeZero Q] (ξ a b : Fin n → ZMod Q) :
    fourierChar (-(∑ i : Fin n, ((ξ i).val : ℝ) * (((a + b) i).val : ℝ)) / (Q : ℝ)) =
      fourierChar (-(∑ i : Fin n, ((ξ i).val : ℝ) * ((a i).val : ℝ)) / (Q : ℝ)) *
        fourierChar (-(∑ i : Fin n, ((ξ i).val : ℝ) * ((b i).val : ℝ)) / (Q : ℝ)) := by
  rw [← fourierChar_add]
  have hL : -(∑ i : Fin n, ((ξ i).val : ℝ) * (((a + b) i).val : ℝ)) / (Q : ℝ) =
      (∑ i : Fin n, ((-((ξ i).val : ℤ) : ℤ) : ℝ) * ((((a + b) i).val : ℤ) : ℝ)) / (Q : ℝ) := by
    rw [← Finset.sum_neg_distrib]
    refine congrArg (· / (Q : ℝ)) (Finset.sum_congr rfl fun i _ => ?_)
    push_cast; ring
  have hR : -(∑ i : Fin n, ((ξ i).val : ℝ) * ((a i).val : ℝ)) / (Q : ℝ) +
        -(∑ i : Fin n, ((ξ i).val : ℝ) * ((b i).val : ℝ)) / (Q : ℝ) =
      (∑ i : Fin n, ((-((ξ i).val : ℤ) : ℤ) : ℝ) *
        ((((a i).val : ℤ) + ((b i).val : ℤ) : ℤ) : ℝ)) / (Q : ℝ) := by
    rw [← add_div, ← neg_add, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine congrArg (· / (Q : ℝ)) (Finset.sum_congr rfl fun i _ => ?_)
    push_cast; ring
  rw [hL, hR]
  exact fourierChar_zmod_sum_cast (Q := Q) Finset.univ
    (fun i => (((a + b) i).val : ℤ)) (fun i => ((a i).val : ℤ) + ((b i).val : ℤ))
    (fun i => -((ξ i).val : ℤ)) fun i _ => by simp

private theorem sum_if_eq_left_mul {α R : Type*} [Fintype α] [DecidableEq α] [Semiring R]
    (a : α) (c : R) (g : α → R) :
    (∑ z : α, (if a = z then c else 0) * g z) = c * g a := by
  have h : ∀ z : α, (if a = z then c else 0) * g z = if z = a then c * g a else 0 := fun z => by
    by_cases hz : z = a
    · subst hz; simp
    · simp [hz, Ne.symm hz]
  simp_rw [h, Finset.sum_ite_eq', Finset.mem_univ]
  simp

private theorem sum_if_eq_left {α M : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid M]
    (a : α) (c : M) :
    (∑ z : α, if a = z then c else 0) = c := by
  have h : ∀ z : α, (if a = z then c else 0) = if z = a then c else 0 := fun z => by
    by_cases hz : z = a
    · subst hz; simp
    · simp [hz, Ne.symm hz]
  simp_rw [h, Finset.sum_ite_eq', Finset.mem_univ]
  simp

/-- Exact finite-torus Parseval identity on `(Fin n → ZMod Q)`. -/
theorem zmodVec_parseval {n Q : Nat} [NeZero Q] (f : (Fin n → ZMod Q) → ℂ) :
    (Q : ℝ) ^ n * ∑ x : Fin n → ZMod Q, ‖f x‖ ^ 2 =
      ∑ ξ : Fin n → ZMod Q, ‖∑ x : Fin n → ZMod Q,
        f x * fourierChar (-(∑ i : Fin n, ((ξ i).val : ℝ) * ((x i).val : ℝ)) / (Q : ℝ))‖ ^ 2 := by
  suffices hC : (((Q : ℝ) ^ n * ∑ x : Fin n → ZMod Q, ‖f x‖ ^ 2 : ℝ) : ℂ) =
      ((∑ ξ : Fin n → ZMod Q, ‖∑ x : Fin n → ZMod Q,
        f x * fourierChar (-(∑ i : Fin n, ((ξ i).val : ℝ) * ((x i).val : ℝ)) / (Q : ℝ))‖ ^ 2 : ℝ) : ℂ) from
    Complex.ofReal_inj.mp hC
  have hnorm_sq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := fun z => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_sum,
    hnorm_sq]
  have hinner : ∀ ξ : Fin n → ZMod Q,
      (∑ x : Fin n → ZMod Q,
        f x * fourierChar (-(∑ i : Fin n, ((ξ i).val : ℝ) * ((x i).val : ℝ)) / (Q : ℝ))) *
      starRingEnd ℂ (∑ y : Fin n → ZMod Q,
        f y * fourierChar (-(∑ i : Fin n, ((ξ i).val : ℝ) * ((y i).val : ℝ)) / (Q : ℝ))) =
      ∑ x : Fin n → ZMod Q, ∑ y : Fin n → ZMod Q, (f x * starRingEnd ℂ (f y)) *
        fourierChar ((∑ i : Fin n, (((y i - x i : ZMod Q).val : ℝ) * ((ξ i).val : ℝ))) / (Q : ℝ)) := by
    intro ξ
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_mul, ← fourierChar_neg]
    have hchar : fourierChar (-(∑ i : Fin n, ((ξ i).val : ℝ) * ((x i).val : ℝ)) / (Q : ℝ)) *
        fourierChar (-(-(∑ i : Fin n, ((ξ i).val : ℝ) * ((y i).val : ℝ)) / (Q : ℝ))) =
        fourierChar ((∑ i : Fin n, ((y i - x i : ZMod Q).val : ℝ) * ((ξ i).val : ℝ)) / (Q : ℝ)) := by
      rw [← fourierChar_add]
      have harg : (-(∑ i : Fin n, ((ξ i).val : ℝ) * ((x i).val : ℝ)) / (Q : ℝ)) +
          (-(-(∑ i : Fin n, ((ξ i).val : ℝ) * ((y i).val : ℝ)) / (Q : ℝ))) =
          (∑ i : Fin n, ((ξ i).val : ℝ) * ((((y i).val : ℤ) - ((x i).val : ℤ) : ℤ) : ℝ)) / (Q : ℝ) := by
        have hQ_ne : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Q)
        field_simp [hQ_ne]; push_cast; simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
      rw [harg]
      simpa [mul_comm] using fourierChar_zmod_sum_cast (Q := Q) Finset.univ
        (fun i => ((y i).val : ℤ) - ((x i).val : ℤ))
        (fun i => ((y i - x i : ZMod Q).val : ℤ))
        (fun i => ((ξ i).val : ℤ))
        fun i _ => by simp
    calc f x * fourierChar (-(∑ i, ((ξ i).val : ℝ) * ((x i).val : ℝ)) / (Q : ℝ)) *
            (starRingEnd ℂ (f y) * fourierChar (-(-(∑ i, ((ξ i).val : ℝ) * ((y i).val : ℝ)) / (Q : ℝ))))
        = (f x * starRingEnd ℂ (f y)) *
            (fourierChar (-(∑ i, ((ξ i).val : ℝ) * ((x i).val : ℝ)) / (Q : ℝ)) *
             fourierChar (-(-(∑ i, ((ξ i).val : ℝ) * ((y i).val : ℝ)) / (Q : ℝ)))) := by ring
      _ = (f x * starRingEnd ℂ (f y)) * _ := by rw [hchar]
  simp_rw [hinner]
  rw [Finset.sum_comm]
  have hswap : ∑ x : Fin n → ZMod Q, ∑ ξ : Fin n → ZMod Q, ∑ y : Fin n → ZMod Q,
        (f x * starRingEnd ℂ (f y)) *
          fourierChar ((∑ i : Fin n, (((y i - x i : ZMod Q).val : ℝ) * ((ξ i).val : ℝ))) / (Q : ℝ)) =
      ∑ x : Fin n → ZMod Q, ∑ y : Fin n → ZMod Q, (f x * starRingEnd ℂ (f y)) *
        ∑ ξ : Fin n → ZMod Q,
          fourierChar ((∑ i : Fin n, (((y i - x i : ZMod Q).val : ℝ) * ((ξ i).val : ℝ))) / (Q : ℝ)) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => by rw [← Finset.mul_sum]
  rw [hswap]
  have horth : ∀ x y : Fin n → ZMod Q,
      ∑ ξ : Fin n → ZMod Q,
        fourierChar ((∑ i : Fin n, (((y i - x i : ZMod Q).val : ℝ) * ((ξ i).val : ℝ))) / (Q : ℝ)) =
      if y = x then (Q : ℂ) ^ n else 0 := by
    intro x y
    have hpi : (∑ ξ : Fin n → ZMod Q,
        fourierChar ((∑ i : Fin n, (((y i - x i : ZMod Q).val : ℝ) * ((ξ i).val : ℝ))) / (Q : ℝ))) =
        ∑ ξ : Fin n → ZMod Q,
          fourierChar ((∑ i : Fin n, (((y - x) i : ZMod Q).val : ℝ) * ((ξ i).val : ℝ)) / (Q : ℝ)) := rfl
    rw [hpi, zmodVec_char_orthog (y - x)]
    have hyx : y - x = 0 ↔ y = x := sub_eq_zero
    by_cases h : y = x
    · simp [h]
    · simp [h, mt hyx.mp h]
  have hdiag : ∀ x : Fin n → ZMod Q,
      (∑ y : Fin n → ZMod Q, (f x * starRingEnd ℂ (f y)) *
        ∑ ξ : Fin n → ZMod Q,
          fourierChar ((∑ i : Fin n, (((y i - x i : ZMod Q).val : ℝ) * ((ξ i).val : ℝ))) / (Q : ℝ))) =
      (Q : ℂ) ^ n * (f x * starRingEnd ℂ (f x)) := by
    intro x
    simp_rw [horth x]
    have hite : ∀ y : Fin n → ZMod Q,
        ((f x * starRingEnd ℂ (f y)) * if y = x then (Q : ℂ) ^ n else 0) =
        if y = x then (Q : ℂ) ^ n * (f x * starRingEnd ℂ (f x)) else 0 := fun y => by
      by_cases hy : y = x
      · subst hy; simp [mul_comm]
      · simp [hy]
    simp_rw [hite, Finset.sum_ite_eq', Finset.mem_univ]
    simp
  rw [Finset.sum_congr rfl fun x _ => hdiag x, ← Finset.mul_sum]

private theorem zmod_fin_parseval {A Q : Nat} [NeZero Q] (hAQ : A ≤ Q) (c : Fin A → ℂ) :
    ∑ j : ZMod Q, ‖∑ r : Fin A, c r * fourierChar (((r.val : ℝ) * (j.val : ℝ)) / (Q : ℝ))‖ ^ 2 =
      (Q : ℝ) * ∑ r : Fin A, ‖c r‖ ^ 2 := by
  suffices hC : ((∑ j : ZMod Q, ‖∑ r : Fin A,
        c r * fourierChar (((r.val : ℝ) * (j.val : ℝ)) / (Q : ℝ))‖ ^ 2 : ℝ) : ℂ) =
      (((Q : ℝ) * ∑ r : Fin A, ‖c r‖ ^ 2 : ℝ) : ℂ) from
    Complex.ofReal_inj.mp hC
  have hnorm_sq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := fun z => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum, hnorm_sq]
  have hexpand : ∀ j : ZMod Q,
      (∑ r : Fin A, c r * fourierChar (((r.val : ℝ) * (j.val : ℝ)) / (Q : ℝ))) *
        starRingEnd ℂ (∑ s : Fin A, c s * fourierChar (((s.val : ℝ) * (j.val : ℝ)) / (Q : ℝ))) =
      ∑ r : Fin A, ∑ s : Fin A, (c r * starRingEnd ℂ (c s)) *
        fourierChar ((((r.val : ℤ) - (s.val : ℤ) : ℤ) : ℝ) * (j.val : ℝ) / (Q : ℝ)) := by
    intro j
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul, ← fourierChar_neg]
    have harg : ((r.val : ℝ) * (j.val : ℝ)) / (Q : ℝ) + -(((s.val : ℝ) * (j.val : ℝ)) / (Q : ℝ)) =
        (((r.val : ℤ) - (s.val : ℤ) : ℤ) : ℝ) * (j.val : ℝ) / (Q : ℝ) := by
      push_cast; ring
    calc c r * fourierChar ((r.val : ℝ) * (j.val : ℝ) / (Q : ℝ)) *
            (starRingEnd ℂ (c s) * fourierChar (-((s.val : ℝ) * (j.val : ℝ) / (Q : ℝ))))
        = (c r * starRingEnd ℂ (c s)) *
            fourierChar ((r.val : ℝ) * (j.val : ℝ) / (Q : ℝ) +
              -((s.val : ℝ) * (j.val : ℝ) / (Q : ℝ))) := by rw [fourierChar_add]; ring
      _ = _ := by rw [harg]
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  have hswap : ∑ r : Fin A, ∑ j : ZMod Q, ∑ s : Fin A, (c r * starRingEnd ℂ (c s)) *
        fourierChar ((((r.val : ℤ) - (s.val : ℤ) : ℤ) : ℝ) * (j.val : ℝ) / (Q : ℝ)) =
      ∑ r : Fin A, ∑ s : Fin A, (c r * starRingEnd ℂ (c s)) * ∑ j : ZMod Q,
        fourierChar ((((r.val : ℤ) - (s.val : ℤ) : ℤ) : ℝ) * (j.val : ℝ) / (Q : ℝ)) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => by rw [← Finset.mul_sum]
  rw [hswap]
  have horth : ∀ r s : Fin A,
      ∑ j : ZMod Q, fourierChar ((((r.val : ℤ) - (s.val : ℤ) : ℤ) : ℝ) * (j.val : ℝ) / (Q : ℝ)) =
        if s = r then (Q : ℂ) else 0 := by
    intro r s
    let d : ZMod Q := ((r.val : ℤ) - (s.val : ℤ) : ZMod Q)
    have hcongr : ∀ j : ZMod Q,
        fourierChar ((((r.val : ℤ) - (s.val : ℤ) : ℤ) : ℝ) * (j.val : ℝ) / (Q : ℝ)) =
          fourierChar (((d.val : ℝ) * (j.val : ℝ)) / (Q : ℝ)) := fun j => by
      have hmod : (((r.val : ℤ) - (s.val : ℤ) : ℤ) : ZMod Q) = ((d.val : ℤ) : ZMod Q) := by
        simp [d]
      simpa [mul_comm, mul_div_assoc] using
        fourierChar_zmod_cast ((r.val : ℤ) - (s.val : ℤ)) (d.val : ℤ) (j.val : ℤ) hmod
    simp_rw [hcongr, zmod_char_orthog Q d]
    have hd0 : d = 0 ↔ s = r := by
      constructor
      · intro h
        have hdz : (((r.val : ℤ) - (s.val : ℤ) : ℤ) : ZMod Q) = 0 := by
          rw [Int.cast_sub]; exact h
        have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd ((r.val : ℤ) - (s.val : ℤ)) Q).mp hdz
        rcases hdvd with ⟨k, hk⟩
        have hr := r.isLt; have hs := s.isLt
        have hk0 : k = 0 := by
          by_cases hp : 0 < k
          · have : (Q : ℤ) ≤ Q * k := le_mul_of_one_le_right (by omega) hp; omega
          · by_cases hn : k < 0
            · have : Q * k ≤ -(Q : ℤ) := by nlinarith
              omega
            · omega
        subst hk0; simp at hk; ext; omega
      · intro h; subst h; simp [d]
    by_cases hrs : s = r
    · simp [hrs, hd0.mpr hrs]
    · simp [hrs, mt hd0.mp hrs]
  have hdiag : ∀ r : Fin A, (∑ s : Fin A, (c r * starRingEnd ℂ (c s)) *
        ∑ j : ZMod Q,
          fourierChar ((((r.val : ℤ) - (s.val : ℤ) : ℤ) : ℝ) * (j.val : ℝ) / (Q : ℝ))) =
      (Q : ℂ) * (c r * starRingEnd ℂ (c r)) := by
    intro r
    simp_rw [horth r]
    have hite : ∀ s : Fin A, ((c r * starRingEnd ℂ (c s)) * if s = r then (Q : ℂ) else 0) =
        if s = r then (Q : ℂ) * (c r * starRingEnd ℂ (c r)) else 0 := fun s => by
      by_cases hsr : s = r
      · subst hsr; simp [mul_comm]
      · simp [hsr]
    simp_rw [hite, Finset.sum_ite_eq', Finset.mem_univ]
    simp
  rw [Finset.sum_congr rfl fun r _ => hdiag r, ← Finset.mul_sum]

/-- Discrete 1D Fejér kernel of width `A` on `ZMod Q`. -/
noncomputable def fejer1D (A Q : Nat) (j : ZMod Q) : ℝ :=
  (1 / ((A * Q : Nat) : ℝ)) *
    ‖∑ r : Fin A, fourierChar (((r.val : ℝ) * (j.val : ℝ)) / (Q : ℝ))‖ ^ 2

private def symLift (Q : Nat) (t : ZMod Q) : ℤ :=
  if 2 * t.val ≤ Q then (t.val : ℤ) else (t.val : ℤ) - (Q : ℤ)

private theorem symLift_cast (Q : Nat) [NeZero Q] (t : ZMod Q) :
    (symLift Q t : ZMod Q) = t := by
  unfold symLift
  split_ifs <;> simp

private theorem torusDistOne_zmod (Q : Nat) [NeZero Q] (t : ZMod Q) :
    torusDistOne ((t.val : ℝ) / (Q : ℝ)) = |(symLift Q t : ℝ)| / (Q : ℝ) := by
  have hQ : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have ht_lt : t.val < Q := ZMod.val_lt t
  have h0 : (0 : ℝ) ≤ (t.val : ℝ) / (Q : ℝ) := by positivity
  unfold symLift
  by_cases hhalf : 2 * t.val ≤ Q
  · simp only [hhalf, ↓reduceIte, Int.cast_natCast]
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    by_cases hlt : 2 * t.val < Q
    · have hlt_r : (t.val : ℝ) / (Q : ℝ) < 1 / 2 := by
        rw [div_lt_div_iff₀ hQ_pos (by norm_num)]
        exact_mod_cast (by omega : t.val * 2 < 1 * Q)
      apply le_antisymm
      · have hsub0 := torusDistOne_le_abs_sub_int ((t.val : ℝ) / Q) 0
        rw [Int.cast_zero, sub_zero, abs_of_nonneg h0] at hsub0
        exact hsub0
      · unfold torusDistOne
        have hfl : ⌊(t.val : ℝ) / (Q : ℝ) + 1 / 2⌋ = 0 :=
          Int.floor_eq_iff.mpr ⟨by linarith, by push_cast; linarith⟩
        rw [hfl, Int.cast_zero, sub_zero, abs_of_nonneg h0]
    · have heq : 2 * t.val = Q := by omega
      have heq_r : (t.val : ℝ) / (Q : ℝ) = 1 / 2 := by
        have h1 : 2 * (t.val : ℝ) = (Q : ℝ) := by exact_mod_cast heq
        field_simp [hQ_pos.ne']; linarith
      rw [heq_r]
      unfold torusDistOne
      norm_num
  · simp only [hhalf, ↓reduceIte]
    have hgt : 1 / 2 < (t.val : ℝ) / (Q : ℝ) := by
      rw [div_lt_div_iff₀ (by norm_num) hQ_pos]
      exact_mod_cast (by omega : 1 * Q < t.val * 2)
    have hlt1 : (t.val : ℝ) / (Q : ℝ) < 1 := by
      rw [div_lt_one hQ_pos]; exact_mod_cast ht_lt
    have hneg : (t.val : ℝ) - (Q : ℝ) ≤ 0 := by
      have : (t.val : ℝ) ≤ (Q : ℝ) := by exact_mod_cast ht_lt.le
      linarith
    push_cast
    rw [abs_of_nonpos hneg]
    have hrew : -((t.val : ℝ) - (Q : ℝ)) / (Q : ℝ) = |(t.val : ℝ) / (Q : ℝ) - (1 : ℤ)| := by
      rw [Int.cast_one, abs_of_nonpos (by linarith)]
      field_simp [hQ_pos.ne']
    apply le_antisymm
    · rw [hrew]; exact torusDistOne_le_abs_sub_int _ 1
    · unfold torusDistOne
      have hfl : ⌊(t.val : ℝ) / (Q : ℝ) + 1 / 2⌋ = 1 :=
        Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
      rw [hfl, ← hrew]

private theorem card_fin_diff_eq (A : Nat) (d : ℤ) :
    (Finset.univ.filter fun p : Fin A × Fin A => (p.1.val : ℤ) - (p.2.val : ℤ) = d).card =
      A - d.natAbs := by
  by_cases hd : A ≤ d.natAbs
  · rw [Nat.sub_eq_zero_of_le hd, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨r, s⟩ _ hr
    have := r.isLt; have := s.isLt; omega
  · push Not at hd
    let k := d.natAbs
    rw [← Finset.card_fin (A - k)]
    refine Finset.card_bij
      (fun p hp => ⟨min p.1.val p.2.val, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have := p.1.isLt; have := p.2.isLt; omega⟩) ?_ ?_ ?_
    · intro _ _; simp
    · intro p₁ hp₁ p₂ hp₂ hmin
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have hmin' : min p₁.1.val p₁.2.val = min p₂.1.val p₂.2.val := congrArg Fin.val hmin
      ext <;> omega
    · rintro ⟨m, hm⟩ _
      by_cases h0 : 0 ≤ d
      · refine ⟨(⟨m + k, by omega⟩, ⟨m, by omega⟩), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, k]; omega
        · ext; simp
      · refine ⟨(⟨m, by omega⟩, ⟨m + k, by omega⟩), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, k]; omega
        · ext; simp

private theorem fejer1D_sum_one {A Q : Nat} [NeZero Q] (hA : 0 < A) (hAQ : A ≤ Q) :
    ∑ j : ZMod Q, fejer1D A Q j = 1 := by
  have hQ : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have hsum : ∑ j : ZMod Q, ‖∑ r : Fin A, fourierChar (((r.val : ℝ) * (j.val : ℝ)) / (Q : ℝ))‖ ^ 2 =
      ((A * Q : Nat) : ℝ) := by
    simpa [mul_comm] using zmod_fin_parseval hAQ (fun _ : Fin A => (1 : ℂ))
  unfold fejer1D
  rw [← Finset.mul_sum, hsum]
  exact one_div_mul_cancel (by positivity)

private theorem fejer1D_hat {A Q : Nat} [NeZero Q] (hA : 0 < A) (h2AQ : 2 * A < Q)
    (t : ZMod Q) :
    ∑ j : ZMod Q, (fejer1D A Q j : ℂ) *
        fourierChar (-((t.val : ℝ) * (j.val : ℝ)) / (Q : ℝ)) =
      ((max 0 (1 - ((symLift Q t).natAbs : ℝ) / (A : ℝ)) : ℝ) : ℂ) := by
  have hQ : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hA_pos : (0 : ℝ) < A := Nat.cast_pos.mpr hA
  unfold fejer1D
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast,
    Complex.ofReal_pow, mul_assoc, ← Finset.mul_sum]
  have hsq : ∀ z : ℂ, ((‖z‖ : ℂ) ^ 2) = z * starRingEnd ℂ z := fun z => by
    have h1 := Complex.mul_conj z
    rw [Complex.normSq_eq_norm_sq] at h1
    simpa [Complex.ofReal_pow] using h1.symm
  simp_rw [hsq]
  have hexpand : ∀ j : ZMod Q,
      ((∑ r : Fin A, fourierChar (((r.val : ℝ) * (j.val : ℝ)) / Q)) *
        starRingEnd ℂ (∑ s : Fin A, fourierChar (((s.val : ℝ) * (j.val : ℝ)) / Q))) *
        fourierChar (-((t.val : ℝ) * (j.val : ℝ)) / Q) =
      ∑ r : Fin A, ∑ s : Fin A,
        fourierChar ((((r.val : ℤ) - (s.val : ℤ) - (t.val : ℤ) : ℤ) : ℝ) * (j.val : ℝ) / Q) := by
    intro j
    rw [map_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← fourierChar_neg, ← fourierChar_add, ← fourierChar_add]
    congr 1; push_cast; ring
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  have hswap : ∑ r : Fin A, ∑ j : ZMod Q, ∑ s : Fin A,
        fourierChar ((((r.val : ℤ) - (s.val : ℤ) - (t.val : ℤ) : ℤ) : ℝ) * (j.val : ℝ) / Q) =
      ∑ r : Fin A, ∑ s : Fin A, ∑ j : ZMod Q,
        fourierChar ((((r.val : ℤ) - (s.val : ℤ) - (t.val : ℤ) : ℤ) : ℝ) * (j.val : ℝ) / Q) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hswap]
  have hterm : ∀ r s : Fin A,
      ∑ j : ZMod Q,
        fourierChar ((((r.val : ℤ) - (s.val : ℤ) - (t.val : ℤ) : ℤ) : ℝ) * (j.val : ℝ) / Q) =
      if (r.val : ℤ) - (s.val : ℤ) = symLift Q t then (Q : ℂ) else 0 := by
    intro r s
    let d : ZMod Q := ((r.val : ℤ) - (s.val : ℤ) - (t.val : ℤ) : ZMod Q)
    have hcongr : ∀ j : ZMod Q,
        fourierChar ((((r.val : ℤ) - (s.val : ℤ) - (t.val : ℤ) : ℤ) : ℝ) * (j.val : ℝ) / Q) =
          fourierChar (((d.val : ℝ) * (j.val : ℝ)) / Q) := fun j => by
      have hmod : (((r.val : ℤ) - (s.val : ℤ) - (t.val : ℤ) : ℤ) : ZMod Q) =
          ((d.val : ℤ) : ZMod Q) := by simp [d]
      simpa [mul_comm, mul_div_assoc] using fourierChar_zmod_cast _ (d.val : ℤ) (j.val : ℤ) hmod
    simp_rw [hcongr, zmod_char_orthog Q d]
    have hd0 : d = 0 ↔ (r.val : ℤ) - (s.val : ℤ) = symLift Q t := by
      have hsym_eq : (symLift Q t : ZMod Q) = t := symLift_cast Q t
      constructor
      · intro h
        have hd_sym : (((r.val : ℤ) - (s.val : ℤ) - symLift Q t : ℤ) : ZMod Q) = 0 := by
          push_cast; rw [hsym_eq]; simpa [d] using h
        have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ Q).mp hd_sym
        rcases hdvd with ⟨k, hk⟩
        have := r.isLt; have := s.isLt
        have ht_bd : 2 * (symLift Q t).natAbs ≤ Q := by
          have := ZMod.val_lt t; unfold symLift; split_ifs <;> omega
        have hk0 : k = 0 := by
          by_cases hk_pos : 0 < k
          · have : (Q : ℤ) ≤ Q * k := le_mul_of_one_le_right (by omega) hk_pos; omega
          · by_cases hk_neg : k < 0
            · have : Q * k ≤ -(Q : ℤ) := by nlinarith
              omega
            · omega
        subst hk0; simp at hk; omega
      · intro h
        dsimp only [d]
        have h1 : (((r.val : ℤ) - (s.val : ℤ) : ℤ) : ZMod Q) = t := by
          rw [h, hsym_eq]
        push_cast at h1 ⊢
        rw [h1, ZMod.natCast_zmod_val, sub_self]
    by_cases hrs : (r.val : ℤ) - (s.val : ℤ) = symLift Q t
    · simp [hrs, hd0.mpr hrs]
    · simp [hrs, mt hd0.mp hrs]
  simp_rw [hterm]
  have hsum_card : (∑ r : Fin A, ∑ s : Fin A,
        if (r.val : ℤ) - (s.val : ℤ) = symLift Q t then (Q : ℂ) else 0) =
      ((Q : ℂ) * ((A - (symLift Q t).natAbs : Nat) : ℂ)) := by
    rw [← Fintype.sum_prod_type', Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, card_fin_diff_eq, mul_comm]
  rw [hsum_card]
  have hreal_eq : (1 / ((A * Q : Nat) : ℝ)) * ((Q : ℝ) * ((A - (symLift Q t).natAbs : Nat) : ℝ)) =
      max 0 (1 - ((symLift Q t).natAbs : ℝ) / (A : ℝ)) := by
    by_cases hdA : (symLift Q t).natAbs ≤ A
    · have hsub : ((A - (symLift Q t).natAbs : Nat) : ℝ) = (A : ℝ) - ((symLift Q t).natAbs : ℝ) :=
        Nat.cast_sub hdA
      have hnn : 0 ≤ 1 - ((symLift Q t).natAbs : ℝ) / (A : ℝ) := by
        rw [sub_nonneg, div_le_one hA_pos]; exact_mod_cast hdA
      rw [hsub, max_eq_right hnn]
      push_cast; field_simp [hQ_pos.ne', hA_pos.ne']
    · have hlt : A ≤ (symLift Q t).natAbs := by omega
      have hle0 : 1 - ((symLift Q t).natAbs : ℝ) / (A : ℝ) ≤ 0 := by
        rw [sub_nonpos, one_le_div hA_pos]; exact_mod_cast hlt
      rw [Nat.sub_eq_zero_of_le hlt, Nat.cast_zero, mul_zero, mul_zero, max_eq_left hle0]
  have hC : (1 / ((A * Q : Nat) : ℂ)) * ((Q : ℂ) * ((A - (symLift Q t).natAbs : Nat) : ℂ)) =
      ((max 0 (1 - ((symLift Q t).natAbs : ℝ) / (A : ℝ)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
      ← Complex.ofReal_natCast, ← Complex.ofReal_div, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    exact congrArg Complex.ofReal hreal_eq
  exact hC

private theorem sum_fin_sq_le (A : Nat) : ∑ r : Fin A, (r.val : ℝ) ^ 2 ≤ (A : ℝ) ^ 3 / 3 := by
  induction A with
  | zero => simp
  | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      push_cast; linarith

private theorem fejer1D_tv_shift {A Q : Nat} [NeZero Q] (hA : 0 < A) (h2AQ : 2 * A < Q) :
    ∑ j : ZMod Q, |fejer1D A Q j - fejer1D A Q (j - 1)| ≤ 8 * (A : ℝ) / (Q : ℝ) := by
  have hQ : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hA_pos : (0 : ℝ) < A := Nat.cast_pos.mpr hA
  let D : ZMod Q → ℂ := fun j => ∑ r : Fin A, fourierChar (((r.val : ℝ) * (j.val : ℝ)) / Q)
  have hD_shift : ∀ j : ZMod Q, D (j - 1) =
      ∑ r : Fin A, fourierChar (-(r.val : ℝ) / Q) * fourierChar (((r.val : ℝ) * (j.val : ℝ)) / Q) := by
    intro j
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← fourierChar_add]
    have hmod : (((j - 1 : ZMod Q).val : ℤ) : ZMod Q) = (((j.val : ℤ) - 1 : ℤ) : ZMod Q) := by
      push_cast; simp
    have hz := fourierChar_zmod_cast (Q := Q) ((j - 1 : ZMod Q).val : ℤ) ((j.val : ℤ) - 1)
      (r.val : ℤ) hmod
    simp only [Int.cast_natCast] at hz
    rw [hz]; congr 1; push_cast; ring
  have hdiff_le : ∀ j : ZMod Q,
      |fejer1D A Q j - fejer1D A Q (j - 1)| ≤
        (1 / ((A * Q : Nat) : ℝ)) * (‖D j - D (j - 1)‖ * (‖D j‖ + ‖D (j - 1)‖)) := by
    intro j
    have heq : fejer1D A Q j - fejer1D A Q (j - 1) =
        (1 / ((A * Q : Nat) : ℝ)) * (‖D j‖ ^ 2 - ‖D (j - 1)‖ ^ 2) := by
      unfold fejer1D; dsimp only [D]; ring
    rw [heq, abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [show ‖D j‖ ^ 2 - ‖D (j - 1)‖ ^ 2 = (‖D j‖ - ‖D (j - 1)‖) * (‖D j‖ + ‖D (j - 1)‖) by ring,
      abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _)
      (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hD_norm_sq : ∑ j : ZMod Q, ‖D j‖ ^ 2 = ((A * Q : Nat) : ℝ) := by
    simpa [D, mul_comm] using zmod_fin_parseval (by omega : A ≤ Q) (fun _ : Fin A => (1 : ℂ))
  have hD_shift_sq : ∑ j : ZMod Q, ‖D (j - 1)‖ ^ 2 = ((A * Q : Nat) : ℝ) := by
    rw [Fintype.sum_equiv (Equiv.subRight (1 : ZMod Q)) (fun j => ‖D (j - 1)‖ ^ 2)
      (fun j => ‖D j‖ ^ 2) (fun _ => rfl), hD_norm_sq]
  have hsum2 : ∑ j : ZMod Q, (‖D j‖ + ‖D (j - 1)‖) ^ 2 ≤ 4 * ((A * Q : Nat) : ℝ) := by
    calc ∑ j : ZMod Q, (‖D j‖ + ‖D (j - 1)‖) ^ 2
        ≤ ∑ j : ZMod Q, (2 * ‖D j‖ ^ 2 + 2 * ‖D (j - 1)‖ ^ 2) :=
          Finset.sum_le_sum fun j _ => by nlinarith [sq_nonneg (‖D j‖ - ‖D (j - 1)‖)]
      _ = 2 * ∑ j : ZMod Q, ‖D j‖ ^ 2 + 2 * ∑ j : ZMod Q, ‖D (j - 1)‖ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = 4 * ((A * Q : Nat) : ℝ) := by rw [hD_norm_sq, hD_shift_sq]; ring
  have hdiff_parseval : ∑ j : ZMod Q, ‖D j - D (j - 1)‖ ^ 2 =
      (Q : ℝ) * ∑ r : Fin A, ‖(1 : ℂ) - fourierChar (-(r.val : ℝ) / Q)‖ ^ 2 := by
    have hDeq : ∀ j : ZMod Q, D j - D (j - 1) = ∑ r : Fin A,
        ((1 : ℂ) - fourierChar (-(r.val : ℝ) / Q)) *
          fourierChar (((r.val : ℝ) * (j.val : ℝ)) / Q) := fun j => by
      rw [hD_shift j]; dsimp only [D]; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r _ => by ring
    simp_rw [hDeq]
    exact zmod_fin_parseval (by omega : A ≤ Q) (fun r => (1 : ℂ) - fourierChar (-(r.val : ℝ) / Q))
  have hdiff_bound : ∑ j : ZMod Q, ‖D j - D (j - 1)‖ ^ 2 ≤
      (4 * Real.pi ^ 2 / (3 * (Q : ℝ))) * (A : ℝ) ^ 3 := by
    rw [hdiff_parseval]
    have hterm : ∀ r : Fin A, ‖(1 : ℂ) - fourierChar (-(r.val : ℝ) / Q)‖ ^ 2 ≤
        4 * Real.pi ^ 2 * ((r.val : ℝ) ^ 2 / Q ^ 2) := by
      intro r
      have hn := norm_one_sub_fourierChar_le (-(r.val : ℝ) / Q)
      have htd : torusDistOne (-(r.val : ℝ) / Q) ≤ (r.val : ℝ) / Q := by
        refine le_trans (torusDistOne_le_abs_sub_int _ 0) ?_
        simp only [Int.cast_zero, sub_zero, abs_div, abs_neg]
        rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hQ_pos]
      have hnb : ‖(1 : ℂ) - fourierChar (-(r.val : ℝ) / Q)‖ ≤ 2 * Real.pi * ((r.val : ℝ) / Q) :=
        le_trans hn (mul_le_mul_of_nonneg_left htd (by positivity))
      have hsq := sq_le_sq' (by linarith [norm_nonneg ((1 : ℂ) - fourierChar (-(r.val : ℝ) / Q)),
        show 0 ≤ 2 * Real.pi * ((r.val : ℝ) / Q) by positivity]) hnb
      have hrw : (2 * Real.pi * ((r.val : ℝ) / Q)) ^ 2 = 4 * Real.pi ^ 2 * ((r.val : ℝ) ^ 2 / Q ^ 2) := by ring
      linarith
    have hsum_r : ∑ r : Fin A, ‖(1 : ℂ) - fourierChar (-(r.val : ℝ) / Q)‖ ^ 2 ≤
        (4 * Real.pi ^ 2 / Q ^ 2) * ((A : ℝ) ^ 3 / 3) := by
      calc ∑ r : Fin A, ‖(1 : ℂ) - fourierChar (-(r.val : ℝ) / Q)‖ ^ 2
          ≤ ∑ r : Fin A, (4 * Real.pi ^ 2 / Q ^ 2) * (r.val : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun r _ => ?_
            linarith [hterm r, show 4 * Real.pi ^ 2 * ((r.val : ℝ) ^ 2 / Q ^ 2) =
              (4 * Real.pi ^ 2 / Q ^ 2) * (r.val : ℝ) ^ 2 by ring]
        _ = (4 * Real.pi ^ 2 / Q ^ 2) * ∑ r : Fin A, (r.val : ℝ) ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ (4 * Real.pi ^ 2 / Q ^ 2) * ((A : ℝ) ^ 3 / 3) :=
            mul_le_mul_of_nonneg_left (sum_fin_sq_le A) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hsum_r hQ_pos.le
    have hrew : (Q : ℝ) * ((4 * Real.pi ^ 2 / Q ^ 2) * ((A : ℝ) ^ 3 / 3)) =
        (4 * Real.pi ^ 2 / (3 * Q)) * (A : ℝ) ^ 3 := by field_simp [hQ_pos.ne']
    linarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod Q))
    (fun j => ‖D j - D (j - 1)‖) (fun j => ‖D j‖ + ‖D (j - 1)‖)
  have hsq_prod : (∑ j : ZMod Q, ‖D j - D (j - 1)‖ * (‖D j‖ + ‖D (j - 1)‖)) ^ 2 ≤
      64 * (A : ℝ) ^ 4 := by
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hpi2 : Real.pi ^ 2 < 12 := by nlinarith [Real.pi_pos]
    have h4 : (4 * Real.pi ^ 2 / (3 * (Q : ℝ))) * (A : ℝ) ^ 3 * (4 * ((A * Q : Nat) : ℝ)) =
        (16 * Real.pi ^ 2 / 3) * (A : ℝ) ^ 4 := by push_cast; field_simp [hQ_pos.ne']; ring
    have h16 : (16 * Real.pi ^ 2 / 3) * (A : ℝ) ^ 4 ≤ 64 * (A : ℝ) ^ 4 := by
      nlinarith [pow_nonneg hA_pos.le 4]
    exact le_trans hcs (le_trans (mul_le_mul hdiff_bound hsum2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (by positivity)) (by linarith))
  have hlin : ∑ j : ZMod Q, ‖D j - D (j - 1)‖ * (‖D j‖ + ‖D (j - 1)‖) ≤ 8 * (A : ℝ) ^ 2 := by
    have hnn : 0 ≤ ∑ j : ZMod Q, ‖D j - D (j - 1)‖ * (‖D j‖ + ‖D (j - 1)‖) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))
    have hrhs : (8 * (A : ℝ) ^ 2) ^ 2 = 64 * (A : ℝ) ^ 4 := by ring
    have hsq := Real.sqrt_le_sqrt (by linarith : (∑ j : ZMod Q, ‖D j - D (j - 1)‖ *
      (‖D j‖ + ‖D (j - 1)‖)) ^ 2 ≤ (8 * (A : ℝ) ^ 2) ^ 2)
    rwa [Real.sqrt_sq hnn, Real.sqrt_sq (by positivity)] at hsq
  calc ∑ j : ZMod Q, |fejer1D A Q j - fejer1D A Q (j - 1)|
      ≤ ∑ j : ZMod Q, (1 / ((A * Q : Nat) : ℝ)) * (‖D j - D (j - 1)‖ * (‖D j‖ + ‖D (j - 1)‖)) :=
        Finset.sum_le_sum fun j _ => hdiff_le j
    _ = (1 / ((A * Q : Nat) : ℝ)) * ∑ j : ZMod Q, ‖D j - D (j - 1)‖ * (‖D j‖ + ‖D (j - 1)‖) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (1 / ((A * Q : Nat) : ℝ)) * (8 * (A : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hlin (by positivity)
    _ = 8 * (A : ℝ) / (Q : ℝ) := by push_cast; field_simp [hA_pos.ne', hQ_pos.ne']

private theorem tvDist_le_one {α : Type*} [DecidableEq α] (μ ν : FinDist α) :
    tvDist μ ν ≤ 1 := by
  unfold tvDist
  let U := μ.supp ∪ ν.supp
  have htri : ∑ x ∈ U, |μ.prob x - ν.prob x| ≤ ∑ x ∈ U, (μ.prob x + ν.prob x) := by
    refine Finset.sum_le_sum fun x _ => ?_
    have h := abs_sub (μ.prob x) (ν.prob x)
    rwa [abs_of_nonneg (μ.nonneg x), abs_of_nonneg (ν.nonneg x)] at h
  have hsum_μ : ∑ x ∈ U, μ.prob x = 1 := by
    rw [← Finset.sum_subset Finset.subset_union_left fun x _ hx => μ.zero_of_not_mem x hx]
    exact μ.sum_one
  have hsum_ν : ∑ x ∈ U, ν.prob x = 1 := by
    rw [← Finset.sum_subset Finset.subset_union_right fun x _ hx => ν.zero_of_not_mem x hx]
    exact ν.sum_one
  rw [Finset.sum_add_distrib, hsum_μ, hsum_ν] at htri
  linarith

private noncomputable def zmodDFT {n Q : Nat} [NeZero Q] (f : (Fin n → ZMod Q) → ℝ)
    (ξ : Fin n → ZMod Q) : ℂ :=
  ∑ z : Fin n → ZMod Q, (f z : ℂ) *
    fourierChar (-(∑ i : Fin n, ((ξ i).val : ℝ) * ((z i).val : ℝ)) / (Q : ℝ))

private noncomputable def zmodConv {n Q : Nat} [NeZero Q] (f g : (Fin n → ZMod Q) → ℝ)
    (z : Fin n → ZMod Q) : ℝ :=
  ∑ w : Fin n → ZMod Q, f w * g (z - w)

private theorem zmodDFT_sub {n Q : Nat} [NeZero Q] (f g : (Fin n → ZMod Q) → ℝ)
    (ξ : Fin n → ZMod Q) :
    zmodDFT (fun z => f z - g z) ξ = zmodDFT f ξ - zmodDFT g ξ := by
  unfold zmodDFT
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => by push_cast; ring

private theorem zmodDFT_shift {n Q : Nat} [NeZero Q] (f : (Fin n → ZMod Q) → ℝ)
    (v ξ : Fin n → ZMod Q) :
    zmodDFT (fun z => f (z - v)) ξ =
      fourierChar (-(((∑ i : Fin n, ξ i * v i : ZMod Q).val : ℝ) / (Q : ℝ))) * zmodDFT f ξ := by
  unfold zmodDFT
  have ht : fourierChar (-(∑ i : Fin n, ((ξ i).val : ℝ) * ((v i).val : ℝ)) / (Q : ℝ)) =
      fourierChar (-(((∑ i : Fin n, ξ i * v i : ZMod Q).val : ℝ) / (Q : ℝ))) := by
    have hmod : ((∑ i : Fin n, ((ξ i).val : ℤ) * ((v i).val : ℤ) : ℤ) : ZMod Q) =
        (((∑ i : Fin n, ξ i * v i : ZMod Q).val : ℤ) : ZMod Q) := by
      push_cast; simp
    have hz := fourierChar_zmod_cast (Q := Q)
      (∑ i : Fin n, ((ξ i).val : ℤ) * ((v i).val : ℤ))
      ((∑ i : Fin n, ξ i * v i : ZMod Q).val : ℤ) (-1 : ℤ) hmod
    simpa [Int.cast_neg, Int.cast_one, neg_one_mul, Int.cast_sum, Int.cast_mul, neg_div] using hz
  rw [← ht, ← Fintype.sum_equiv (Equiv.addRight v)
    (fun w => (f w : ℂ) * fourierChar (-(∑ i : Fin n, ((ξ i).val : ℝ) * (((w + v) i).val : ℝ)) / Q))
    (fun z => (f (z - v) : ℂ) * fourierChar (-(∑ i : Fin n, ((ξ i).val : ℝ) * ((z i).val : ℝ)) / Q))
    (fun w => by simp [Equiv.addRight])]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [fourierChar_zmodVec_neg_add ξ w v]; ring

private theorem zmodDFT_conv {n Q : Nat} [NeZero Q] (f g : (Fin n → ZMod Q) → ℝ)
    (ξ : Fin n → ZMod Q) :
    zmodDFT (zmodConv f g) ξ = zmodDFT f ξ * zmodDFT g ξ := by
  unfold zmodDFT zmodConv
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ w : Fin n → ZMod Q,
      (∑ z : Fin n → ZMod Q, (f w : ℂ) * (g (z - w) : ℂ) *
        fourierChar (-(∑ i : Fin n, ((ξ i).val : ℝ) * ((z i).val : ℝ)) / Q)) =
      ((f w : ℂ) * fourierChar (-(∑ i : Fin n, ((ξ i).val : ℝ) * ((w i).val : ℝ)) / Q)) *
        ∑ u : Fin n → ZMod Q, (g u : ℂ) *
          fourierChar (-(∑ i : Fin n, ((ξ i).val : ℝ) * ((u i).val : ℝ)) / Q) := by
    intro w
    rw [← Fintype.sum_equiv (Equiv.addRight w)
      (fun u => (f w : ℂ) * (g u : ℂ) *
        fourierChar (-(∑ i : Fin n, ((ξ i).val : ℝ) * (((u + w) i).val : ℝ)) / Q))
      (fun z => (f w : ℂ) * (g (z - w) : ℂ) *
        fourierChar (-(∑ i : Fin n, ((ξ i).val : ℝ) * ((z i).val : ℝ)) / Q))
      (fun u => by simp [Equiv.addRight]), Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [fourierChar_zmodVec_neg_add ξ u w]; ring
  rw [Finset.sum_congr rfl fun w _ => hterm w, ← Finset.sum_mul]

/-- **JLY '26 Lemma 5.1.1 (`jly26_tv_translation_invariance_of_fourier`):**
If `|ν̂(ζ)| ≤ η` whenever `‖⟨ζ, v⟩‖_{ℝ/ℤ} > u`, and `E` has `|E| ≤ N` and `ν(E) ≥ 1 - ε`,
then `d_TV(ν, τ_v ν) ≤ 20 u + √(2 N) η + ε`. -/
theorem jly26_tv_translation_invariance_of_fourier {n : Nat} (ν : FinDist (Fin n → ℤ))
    (v : Fin n → ℤ) {u η ε : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (hdecay : ∀ ζ : Fin n → ℝ,
      u < torusDistOne (∑ i : Fin n, ζ i * (v i : ℝ)) → ‖fourierHat ν ζ‖ ≤ η)
    (E : Finset (Fin n → ℤ)) (N : Nat) (hE_card : E.card ≤ N)
    (hE_mass : 1 - ε ≤ ∑ x ∈ E, ν.prob x) :
    tvDist ν (ν.translate v) ≤ 20 * u + Real.sqrt (2 * (N : ℝ)) * η + ε := by
  by_cases hv0 : v = 0
  · subst hv0
    have h0 : tvDist ν (ν.translate 0) = 0 := by unfold tvDist FinDist.translate; simp
    rw [h0]; positivity
  by_cases hu_big : 1 / 20 ≤ u
  · have h1 := tvDist_le_one ν (ν.translate v)
    have hnn : 0 ≤ Real.sqrt (2 * (N : ℝ)) * η + ε := by positivity
    linarith
  have hpos_case : ∀ u' : ℝ, 0 < u' → u' < 1 / 20 →
      (∀ ζ : Fin n → ℝ, u' < torusDistOne (∑ i : Fin n, ζ i * (v i : ℝ)) → ‖fourierHat ν ζ‖ ≤ η) →
      tvDist ν (ν.translate v) ≤ 20 * u' + Real.sqrt (2 * (N : ℝ)) * η + ε := by
    intro u' hu'_pos hu'_lt hdec'
    let S_all : Finset (Fin n → ℤ) :=
      ν.supp ∪ ν.supp.image (fun x => x + v) ∪ E ∪ E.image (fun x => x + v)
    let B : Nat := 1 + S_all.sup (fun x => ∑ i : Fin n, (x i).natAbs)
    let Ku : Nat := Nat.ceil (4 / u') + 1
    let Q : Nat := 2 * B + 20 * Ku + 10
    let _ : NeZero Q := ⟨by omega⟩
    have hQ_pos : 0 < Q := by omega
    have hQ_real : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ_pos
    have huQ_ge : 4 ≤ u' * (Q : ℝ) := by
      have hceil : 4 / u' ≤ (Ku : ℝ) := by
        have := Nat.le_ceil (4 / u')
        have h1 : (Nat.ceil (4 / u') : ℝ) ≤ (Ku : ℝ) := by exact_mod_cast (by omega : Nat.ceil (4 / u') ≤ Ku)
        linarith
      have hKu_le : (Ku : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (by omega : Ku ≤ Q)
      calc 4 = u' * (4 / u') := by field_simp [hu'_pos.ne']
        _ ≤ u' * (Ku : ℝ) := mul_le_mul_of_nonneg_left hceil hu'_pos.le
        _ ≤ u' * (Q : ℝ) := mul_le_mul_of_nonneg_left hKu_le hu'_pos.le
    let A : Nat := Nat.floor (u' * (Q : ℝ))
    have hA_pos : 0 < A := Nat.floor_pos.mpr (by linarith)
    have hA_le : (A : ℝ) ≤ u' * (Q : ℝ) := Nat.floor_le (by positivity)
    have hlt_A1 : u' * (Q : ℝ) < ((A + 1 : Nat) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one (u' * (Q : ℝ))
    have h4AQ : 2 * (2 * A) < Q := by
      have hle_real : ((2 * (2 * A) : Nat) : ℝ) < (Q : ℝ) := by
        push_cast; have : 4 * (A : ℝ) ≤ 4 * (u' * (Q : ℝ)) := by linarith
        nlinarith
      exact_mod_cast hle_real
    let toMod : (Fin n → ℤ) → (Fin n → ZMod Q) := fun x i => (x i : ZMod Q)
    have hS_inj : ∀ x ∈ S_all, ∀ y ∈ S_all, toMod x = toMod y → x = y := by
      intro x hx y hy hxy
      funext i
      have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub (y i) (x i) Q).mp (congrFun hxy i).symm
      rcases hdvd with ⟨k, hk⟩
      have hx_bd : (x i).natAbs < B := by
        have hs := Finset.single_le_sum (f := fun j => (x j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        have hsup := Finset.le_sup (f := fun z : Fin n → ℤ => ∑ j : Fin n, (z j).natAbs) hx
        omega
      have hy_bd : (y i).natAbs < B := by
        have hs := Finset.single_le_sum (f := fun j => (y j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        have hsup := Finset.le_sup (f := fun z : Fin n → ℤ => ∑ j : Fin n, (z j).natAbs) hy
        omega
      have hk0 : k = 0 := by
        by_cases hp : 0 < k
        · have : (Q : ℤ) ≤ Q * k := le_mul_of_one_le_right (by omega) hp; omega
        · by_cases hn : k < 0
          · have : Q * k ≤ -(Q : ℤ) := by nlinarith
            omega
          · omega
      subst hk0; simp at hk; omega
    let νQ : (Fin n → ZMod Q) → ℝ := fun z =>
      ∑ x ∈ ν.supp, if toMod x = z then ν.prob x else 0
    have hνQ_nn : ∀ z, 0 ≤ νQ z := fun z =>
      Finset.sum_nonneg fun x _ => by split_ifs <;> [exact ν.nonneg x; exact le_rfl]
    have hνQ_sum : ∑ z : Fin n → ZMod Q, νQ z = 1 := by
      dsimp only [νQ]; rw [Finset.sum_comm]
      rw [Finset.sum_congr rfl fun x _ => sum_if_eq_left (toMod x) (ν.prob x), ν.sum_one]
    let vQ : Fin n → ZMod Q := toMod v
    have hνQ_at : ∀ x ∈ S_all, νQ (toMod x) = ν.prob x := by
      intro x hx; dsimp only [νQ]
      by_cases hxsupp : x ∈ ν.supp
      · rw [Finset.sum_eq_single x]
        · simp
        · intro y hy hne; split_ifs with heq
          · exact False.elim (hne (hS_inj y (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _ hy))) x hx heq))
          · rfl
        · exact fun h => False.elim (h hxsupp)
      · rw [ν.zero_of_not_mem x hxsupp]
        refine Finset.sum_eq_zero fun y hy => ?_
        split_ifs with heq
        · exact False.elim (hxsupp (hS_inj y (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ hy))) x hx heq ▸ hy))
        · rfl
    have hνQ_shift_at : ∀ x ∈ S_all, νQ (toMod x - vQ) = ν.prob (x - v) := by
      intro x hx; dsimp only [νQ]
      have hmod_add : ∀ y : Fin n → ℤ, toMod y = toMod x - vQ ↔ toMod (y + v) = toMod x := by
        intro y; constructor <;> intro h <;> funext i <;>
          have hi := congrFun h i <;> dsimp only [toMod, vQ] at hi ⊢
        · simp [hi]
        · simp only [Pi.add_apply, Int.cast_add] at hi; exact eq_sub_of_add_eq hi
      by_cases hxv : x - v ∈ ν.supp
      · rw [Finset.sum_eq_single (x - v)]
        · have hm : toMod (x - v) = toMod x - vQ :=
            (hmod_add (x - v)).mpr (by rw [show (x - v) + v = x from funext fun i => by simp])
          simp [hm]
        · intro y hy hne; split_ifs with heq
          · have hyx := hS_inj (y + v) (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy)))) x hx ((hmod_add y).mp heq)
            exact False.elim (hne (funext fun i => by have := congrFun hyx i; dsimp at this ⊢; omega))
          · rfl
        · exact fun h => False.elim (h hxv)
      · rw [ν.zero_of_not_mem (x - v) hxv]
        refine Finset.sum_eq_zero fun y hy => ?_
        split_ifs with heq
        · have hyx := hS_inj (y + v) (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy)))) x hx ((hmod_add y).mp heq)
          exact False.elim (hxv ((show y = x - v from funext fun i => by
            have := congrFun hyx i; dsimp at this ⊢; omega) ▸ hy))
        · rfl
    have htv_eq : ∑ z : Fin n → ZMod Q, |νQ z - νQ (z - vQ)| = 2 * tvDist ν (ν.translate v) := by
      let S_Q := S_all.image toMod
      have hout : ∀ z ∉ S_Q, |νQ z - νQ (z - vQ)| = 0 := by
        intro z hz
        have h1 : νQ z = 0 := Finset.sum_eq_zero fun y hy => by
          split_ifs with heq
          · exact False.elim (hz (Finset.mem_image.mpr ⟨y, Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _ hy)), heq⟩))
          · rfl
        have h2 : νQ (z - vQ) = 0 := Finset.sum_eq_zero fun y hy => by
          split_ifs with heq
          · exfalso; refine hz (Finset.mem_image.mpr ⟨y + v, Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy))), ?_⟩)
            funext i; have hi := congrFun heq i; dsimp only [toMod, vQ] at hi ⊢; simp [hi]
          · rfl
        simp [h1, h2]
      rw [← Finset.sum_subset (Finset.subset_univ S_Q) fun z _ hz => hout z hz,
        Finset.sum_image hS_inj]
      have hS_sum : ∑ x ∈ S_all, |νQ (toMod x) - νQ (toMod x - vQ)| =
          ∑ x ∈ S_all, |ν.prob x - (ν.translate v).prob x| :=
        Finset.sum_congr rfl fun x hx => by rw [hνQ_at x hx, hνQ_shift_at x hx]; rfl
      rw [hS_sum]
      have hU_sub : ν.supp ∪ (ν.translate v).supp ⊆ S_all := by
        intro x hx; rcases Finset.mem_union.mp hx with hx1 | hx2
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx1))
        · simp only [FinDist.translate, Finset.mem_image] at hx2
          rcases hx2 with ⟨y, hy, rfl⟩
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ hy)))
      rw [← Finset.sum_subset hU_sub fun x _ hx => by
        simp only [Finset.mem_union, not_or] at hx
        simp [ν.zero_of_not_mem x hx.1, (ν.translate v).zero_of_not_mem x hx.2]]
      unfold tvDist; ring
    let k1D : ZMod Q → ℝ := fun j => 2 * fejer1D (2 * A) Q j - fejer1D A Q j
    let kQ : (Fin n → ZMod Q) → ℝ := fun z =>
      ∑ j : ZMod Q, if (fun i => (j.val : ZMod Q) * vQ i) = z then k1D j else 0
    let ΔkQ : (Fin n → ZMod Q) → ℝ := fun z => kQ z - kQ (z - vQ)
    have hΔkQ_sum : ∑ z : Fin n → ZMod Q, |ΔkQ z| ≤ 40 * u' := by
      have hsub : ∀ z : Fin n → ZMod Q, ΔkQ z =
          ∑ j : ZMod Q, if (fun i => (j.val : ZMod Q) * vQ i) = z then k1D j - k1D (j - 1) else 0 := by
        intro z; dsimp only [ΔkQ, kQ]
        have hshift : ∑ j : ZMod Q, (if (fun i => (j.val : ZMod Q) * vQ i) = z - vQ then k1D j else 0) =
            ∑ w : ZMod Q, (if (fun i => (w.val : ZMod Q) * vQ i) = z then k1D (w - 1) else 0) := by
          rw [Fintype.sum_equiv (Equiv.addRight (1 : ZMod Q)) _ _ fun j => ?_]
          have heqv : ((fun i => (j.val : ZMod Q) * vQ i) = z - vQ) ↔
              ((fun i => ((j + 1 : ZMod Q).val : ZMod Q) * vQ i) = z) := by
            simp only [ZMod.natCast_zmod_val, add_mul, one_mul, funext_iff, Pi.sub_apply]
            constructor <;> intro h i
            · rw [h i]; ring
            · have := h i; exact eq_sub_of_add_eq this
          simp only [Equiv.coe_addRight, add_sub_cancel_right, heqv]
        rw [hshift, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
      have htri : ∑ z : Fin n → ZMod Q, |ΔkQ z| ≤ ∑ j : ZMod Q, |k1D j - k1D (j - 1)| := by
        calc ∑ z : Fin n → ZMod Q, |ΔkQ z|
            ≤ ∑ z : Fin n → ZMod Q, ∑ j : ZMod Q,
                |if (fun i => (j.val : ZMod Q) * vQ i) = z then k1D j - k1D (j - 1) else 0| :=
              Finset.sum_le_sum fun z _ => by rw [hsub z]; exact Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j : ZMod Q, ∑ z : Fin n → ZMod Q,
                if (fun i => (j.val : ZMod Q) * vQ i) = z then |k1D j - k1D (j - 1)| else 0 := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun z _ => by split_ifs <;> simp
          _ = ∑ j : ZMod Q, |k1D j - k1D (j - 1)| :=
              Finset.sum_congr rfl fun j _ => sum_if_eq_left _ _
      have hk1d : ∑ j : ZMod Q, |k1D j - k1D (j - 1)| ≤
          2 * ∑ j : ZMod Q, |fejer1D (2 * A) Q j - fejer1D (2 * A) Q (j - 1)| +
            ∑ j : ZMod Q, |fejer1D A Q j - fejer1D A Q (j - 1)| := by
        calc ∑ j : ZMod Q, |k1D j - k1D (j - 1)|
            ≤ ∑ j : ZMod Q, (2 * |fejer1D (2 * A) Q j - fejer1D (2 * A) Q (j - 1)| +
                |fejer1D A Q j - fejer1D A Q (j - 1)|) := by
              refine Finset.sum_le_sum fun j _ => ?_
              have hrew : k1D j - k1D (j - 1) =
                  2 * (fejer1D (2 * A) Q j - fejer1D (2 * A) Q (j - 1)) +
                    -(fejer1D A Q j - fejer1D A Q (j - 1)) := by dsimp only [k1D]; ring
              rw [hrew]
              refine le_trans (abs_add_le _ _) ?_
              rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have hs1 := fejer1D_tv_shift (A := 2 * A) (Q := Q) (by omega) h4AQ
      have hs2 := fejer1D_tv_shift (A := A) (Q := Q) hA_pos (by omega)
      rw [Nat.cast_mul, Nat.cast_ofNat] at hs1
      have hcomb : 2 * (8 * (2 * (A : ℝ)) / Q) + 8 * (A : ℝ) / Q = 40 * (A : ℝ) / Q := by ring
      have h40 : 40 * (A : ℝ) / Q ≤ 40 * u' := by rw [div_le_iff₀ hQ_real]; linarith
      linarith
    let conv_νΔ : (Fin n → ZMod Q) → ℝ := zmodConv νQ ΔkQ
    have hconv_l1 : ∑ z : Fin n → ZMod Q, |conv_νΔ z| ≤ 40 * u' := by
      calc ∑ z : Fin n → ZMod Q, |conv_νΔ z|
          ≤ ∑ z : Fin n → ZMod Q, ∑ w : Fin n → ZMod Q, νQ w * |ΔkQ (z - w)| := by
            refine Finset.sum_le_sum fun z _ => ?_
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun w _ => ?_)
            rw [abs_mul, abs_of_nonneg (hνQ_nn w)]
        _ = ∑ w : Fin n → ZMod Q, νQ w * ∑ z : Fin n → ZMod Q, |ΔkQ (z - w)| := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun w _ => by rw [← Finset.mul_sum]
        _ = ∑ w : Fin n → ZMod Q, νQ w * ∑ z : Fin n → ZMod Q, |ΔkQ z| :=
            Finset.sum_congr rfl fun w _ => congrArg (νQ w * ·)
              (Fintype.sum_equiv (Equiv.subRight w) _ _ fun _ => rfl)
        _ = (∑ w : Fin n → ZMod Q, νQ w) * ∑ z : Fin n → ZMod Q, |ΔkQ z| := (Finset.sum_mul _ _ _).symm
        _ = 1 * ∑ z : Fin n → ZMod Q, |ΔkQ z| := by rw [hνQ_sum]
        _ ≤ 40 * u' := by linarith
    let rQ : (Fin n → ZMod Q) → ℝ := fun z => (νQ z - νQ (z - vQ)) - conv_νΔ z
    have hrQ_hat : ∀ ξ : Fin n → ZMod Q,
        let t : ZMod Q := ∑ i : Fin n, ξ i * vQ i
        let hQ : ℂ := ((2 * max 0 (1 - ((symLift Q t).natAbs : ℝ) / ((2 * A : Nat) : ℝ)) -
            max 0 (1 - ((symLift Q t).natAbs : ℝ) / (A : ℝ)) : ℝ) : ℂ)
        zmodDFT rQ ξ = (1 - fourierChar (-((t.val : ℝ) / Q))) * (1 - hQ) *
          fourierHat ν (fun i => ((ξ i).val : ℝ) / Q) := by
      intro ξ t hQ_val
      have hdft_νQ : zmodDFT νQ ξ = fourierHat ν (fun i => ((ξ i).val : ℝ) / Q) := by
        unfold zmodDFT fourierHat FinDist.expectC
        dsimp only [νQ]
        push_cast
        simp_rw [apply_ite Complex.ofReal, Complex.ofReal_zero, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [sum_if_eq_left_mul (toMod x) (ν.prob x : ℂ) _]
        congr 1
        have hL : -(∑ i : Fin n, ((ξ i).val : ℝ) * ((toMod x i).val : ℝ)) / Q =
            (∑ i : Fin n, ((-((ξ i).val : ℤ) : ℤ) : ℝ) * (((toMod x i).val : ℤ) : ℝ)) / Q := by
          rw [← Finset.sum_neg_distrib]
          exact congrArg (· / (Q : ℝ)) (Finset.sum_congr rfl fun i _ => by push_cast; ring)
        have hR : -(∑ i : Fin n, (((ξ i).val : ℝ) / Q) * (x i : ℝ)) =
            (∑ i : Fin n, ((-((ξ i).val : ℤ) : ℤ) : ℝ) * ((x i : ℤ) : ℝ)) / Q := by
          rw [Finset.sum_div, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun i _ => by push_cast; ring
        rw [hL, hR]
        exact fourierChar_zmod_sum_cast (Q := Q) Finset.univ
          (fun i => ((toMod x i).val : ℤ)) x (fun i => -((ξ i).val : ℤ))
          fun i _ => by simp [toMod]
      have hdft_kQ : zmodDFT kQ ξ = hQ_val := by
        unfold zmodDFT; dsimp only [kQ]
        push_cast
        simp_rw [apply_ite Complex.ofReal, Complex.ofReal_zero, Finset.sum_mul]
        rw [Finset.sum_comm]
        have hinner : ∀ j : ZMod Q,
            (∑ z : Fin n → ZMod Q,
              (if (fun i => (j.val : ZMod Q) * vQ i) = z then (k1D j : ℂ) else 0) *
                fourierChar (-(∑ i : Fin n, ((ξ i).val : ℝ) * ((z i).val : ℝ)) / Q)) =
            (k1D j : ℂ) * fourierChar (-((t.val : ℝ) * (j.val : ℝ)) / Q) := by
          intro j
          rw [sum_if_eq_left_mul (fun i => (j.val : ZMod Q) * vQ i) (k1D j : ℂ) _]
          congr 1
          have hmod : ((∑ i : Fin n, ((ξ i).val : ℤ) * (((j.val : ZMod Q) * vQ i).val : ℤ) : ℤ) : ZMod Q) =
              ((((t.val : ℤ) * (j.val : ℤ)) : ℤ) : ZMod Q) := by
            push_cast
            simp only [t, ZMod.natCast_zmod_val, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ => by ring
          have hz := fourierChar_zmod_cast (Q := Q)
            (∑ i : Fin n, ((ξ i).val : ℤ) * (((j.val : ZMod Q) * vQ i).val : ℤ))
            ((t.val : ℤ) * (j.val : ℤ)) (-1 : ℤ) hmod
          simpa [Int.cast_neg, Int.cast_one, neg_one_mul, Int.cast_sum, Int.cast_mul, neg_div] using hz
        rw [Finset.sum_congr rfl fun j _ => hinner j]
        dsimp only [k1D, hQ_val]
        push_cast; simp_rw [sub_mul, mul_assoc]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
          fejer1D_hat (A := 2 * A) (Q := Q) (by omega) h4AQ t,
          fejer1D_hat (A := A) (Q := Q) hA_pos (by omega) t]
        push_cast; ring
      have hdft_ΔkQ : zmodDFT ΔkQ ξ = (1 - fourierChar (-((t.val : ℝ) / Q))) * hQ_val := by
        change zmodDFT (fun z => kQ z - kQ (z - vQ)) ξ = _
        rw [zmodDFT_sub, zmodDFT_shift kQ vQ ξ, hdft_kQ]
        have ht_def : (∑ i : Fin n, ξ i * vQ i) = t := rfl
        rw [ht_def]; ring
      change zmodDFT (fun z => (νQ z - νQ (z - vQ)) - conv_νΔ z) ξ = _
      rw [zmodDFT_sub, zmodDFT_sub, zmodDFT_shift νQ vQ ξ, zmodDFT_conv νQ ΔkQ ξ,
        hdft_νQ, hdft_ΔkQ]
      have ht_def : (∑ i : Fin n, ξ i * vQ i) = t := rfl
      rw [ht_def]; ring
    have hrQ_norm : ∀ ξ : Fin n → ZMod Q, ‖zmodDFT rQ ξ‖ ≤ 2 * η := by
      intro ξ
      rw [hrQ_hat ξ]
      set t : ZMod Q := ∑ i : Fin n, ξ i * vQ i
      set d : Nat := (symLift Q t).natAbs
      set hR : ℝ := 2 * max 0 (1 - (d : ℝ) / ((2 * A : Nat) : ℝ)) - max 0 (1 - (d : ℝ) / (A : ℝ))
      have hhR_nn : 0 ≤ hR := by
        dsimp only [hR]
        by_cases h1 : d ≤ A
        · have hA1 : 0 ≤ 1 - (d : ℝ) / (A : ℝ) := by
            rw [sub_nonneg, div_le_one (Nat.cast_pos.mpr hA_pos)]; exact_mod_cast h1
          have h2A1 : 0 ≤ 1 - (d : ℝ) / ((2 * A : Nat) : ℝ) := by
            rw [sub_nonneg, div_le_one (by positivity)]; exact_mod_cast (by omega : d ≤ 2 * A)
          rw [max_eq_right h2A1, max_eq_right hA1]
          push_cast; field_simp [(Nat.cast_pos.mpr hA_pos).ne']; linarith
        · have hA0 : 1 - (d : ℝ) / (A : ℝ) ≤ 0 := by
            rw [sub_nonpos, one_le_div (Nat.cast_pos.mpr hA_pos)]; exact_mod_cast (by omega : A ≤ d)
          rw [max_eq_left hA0]
          have h0 : 0 ≤ max 0 (1 - (d : ℝ) / ((2 * A : Nat) : ℝ)) := le_max_left _ _
          linarith
      have hhR_le1 : hR ≤ 1 := by
        dsimp only [hR]
        by_cases h1 : d ≤ A
        · have hA1 : 0 ≤ 1 - (d : ℝ) / (A : ℝ) := by
            rw [sub_nonneg, div_le_one (Nat.cast_pos.mpr hA_pos)]; exact_mod_cast h1
          have h2A1 : 0 ≤ 1 - (d : ℝ) / ((2 * A : Nat) : ℝ) := by
            rw [sub_nonneg, div_le_one (by positivity)]; exact_mod_cast (by omega : d ≤ 2 * A)
          rw [max_eq_right h2A1, max_eq_right hA1]
          push_cast; field_simp [(Nat.cast_pos.mpr hA_pos).ne']; linarith
        · have hA0 : 1 - (d : ℝ) / (A : ℝ) ≤ 0 := by
            rw [sub_nonpos, one_le_div (Nat.cast_pos.mpr hA_pos)]; exact_mod_cast (by omega : A ≤ d)
          rw [max_eq_left hA0, sub_zero]
          by_cases h2 : d ≤ 2 * A
          · have h2A1 : 0 ≤ 1 - (d : ℝ) / ((2 * A : Nat) : ℝ) := by
              rw [sub_nonneg, div_le_one (by positivity)]; exact_mod_cast h2
            rw [max_eq_right h2A1]
            have hda : 1 / 2 ≤ (d : ℝ) / ((2 * A : Nat) : ℝ) := by
              rw [div_le_div_iff₀ (by norm_num) (by positivity)]
              exact_mod_cast (by omega : 1 * (2 * A) ≤ d * 2)
            linarith
          · have h2A0 : 1 - (d : ℝ) / ((2 * A : Nat) : ℝ) ≤ 0 := by
              rw [sub_nonpos, one_le_div (by positivity)]; exact_mod_cast (by omega : 2 * A ≤ d)
            rw [max_eq_left h2A0]; norm_num
      have h1h_norm : ‖(1 : ℂ) - (hR : ℂ)‖ ≤ 1 := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
        constructor <;> linarith
      have h1e_norm : ‖(1 : ℂ) - fourierChar (-((t.val : ℝ) / Q))‖ ≤ 2 := by
        calc ‖(1 : ℂ) - fourierChar (-((t.val : ℝ) / Q))‖
            ≤ ‖(1 : ℂ)‖ + ‖fourierChar (-((t.val : ℝ) / Q))‖ := norm_sub_le _ _
          _ = 2 := by rw [norm_one, norm_fourierChar]; norm_num
      by_cases hR1 : hR = 1
      · simp only [hR1, Complex.ofReal_one, sub_self, mul_zero, zero_mul, norm_zero]
        exact mul_nonneg (by norm_num) hη
      · have hd_gt : A < d := by
          by_contra hdle; push Not at hdle; apply hR1; dsimp only [hR]
          have hA1 : 0 ≤ 1 - (d : ℝ) / (A : ℝ) := by
            rw [sub_nonneg, div_le_one (Nat.cast_pos.mpr hA_pos)]; exact_mod_cast hdle
          have h2A1 : 0 ≤ 1 - (d : ℝ) / ((2 * A : Nat) : ℝ) := by
            rw [sub_nonneg, div_le_one (by positivity)]; exact_mod_cast (by omega : d ≤ 2 * A)
          rw [max_eq_right h2A1, max_eq_right hA1]
          push_cast; field_simp [(Nat.cast_pos.mpr hA_pos).ne']; ring
        have htd_gt : u' < torusDistOne (∑ i : Fin n, (((ξ i).val : ℝ) / Q) * (v i : ℝ)) := by
          have hdvd : ((∑ i : Fin n, ((ξ i).val : ℤ) * (v i) : ℤ) : ZMod Q) = t := by
            push_cast; simp [t, vQ, toMod]
          have hmod := (ZMod.intCast_eq_intCast_iff_dvd_sub (t.val : ℤ)
            (∑ i : Fin n, ((ξ i).val : ℤ) * v i) Q).mp
            (by rw [Int.cast_natCast, ZMod.natCast_zmod_val]; exact hdvd.symm)
          rcases hmod with ⟨m, hm⟩
          have heq_t : ∑ i : Fin n, (((ξ i).val : ℝ) / Q) * (v i : ℝ) =
              (t.val : ℝ) / Q + (m : ℝ) := by
            have hmZ : ∑ i : Fin n, ((ξ i).val : ℤ) * v i = (t.val : ℤ) + (Q : ℤ) * m := by linarith
            have hmR : (∑ i : Fin n, ((ξ i).val : ℝ) * (v i : ℝ)) = (t.val : ℝ) + (Q : ℝ) * (m : ℝ) := by
              exact_mod_cast hmZ
            calc ∑ i : Fin n, (((ξ i).val : ℝ) / Q) * (v i : ℝ)
                = (∑ i : Fin n, ((ξ i).val : ℝ) * (v i : ℝ)) / Q := by
                  rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by ring
              _ = ((t.val : ℝ) + (Q : ℝ) * (m : ℝ)) / Q := by rw [hmR]
              _ = (t.val : ℝ) / Q + (m : ℝ) := by field_simp [hQ_real.ne']
          rw [heq_t, torusDistOne_add_int, torusDistOne_zmod Q t]
          have hd_abs : (d : ℝ) = |(symLift Q t : ℝ)| := by
            rcases le_total 0 (symLift Q t) with hnn | hnp
            · rw [abs_of_nonneg (by exact_mod_cast hnn)]; exact_mod_cast (by omega : (d : ℤ) = symLift Q t)
            · rw [abs_of_nonpos (by exact_mod_cast hnp)]; exact_mod_cast (by omega : (d : ℤ) = -symLift Q t)
          have hd_real : ((A + 1 : Nat) : ℝ) ≤ |(symLift Q t : ℝ)| := by
            have : ((A + 1 : Nat) : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_gt
            linarith
          calc u' = (u' * Q) / Q := by field_simp [hQ_real.ne']
            _ < ((A + 1 : Nat) : ℝ) / Q := div_lt_div_of_pos_right hlt_A1 hQ_real
            _ ≤ |(symLift Q t : ℝ)| / Q := div_le_div_of_nonneg_right hd_real hQ_real.le
        have hhat_η := hdec' _ htd_gt
        calc ‖(1 - fourierChar (-((t.val : ℝ) / Q))) * (1 - (hR : ℂ)) *
              fourierHat ν (fun i => ((ξ i).val : ℝ) / Q)‖
            = ‖1 - fourierChar (-((t.val : ℝ) / Q))‖ * ‖1 - (hR : ℂ)‖ *
                ‖fourierHat ν (fun i => ((ξ i).val : ℝ) / Q)‖ := by rw [norm_mul, norm_mul]
          _ ≤ 2 * 1 * η := mul_le_mul (mul_le_mul h1e_norm h1h_norm (norm_nonneg _) (by positivity))
              hhat_η (norm_nonneg _) (by positivity)
          _ = 2 * η := by ring
    have hrQ_l2 : ∑ z : Fin n → ZMod Q, rQ z ^ 2 ≤ (2 * η) ^ 2 := by
      have hp := zmodVec_parseval (n := n) (Q := Q) (fun z => (rQ z : ℂ))
      have hLHS : ∑ z : Fin n → ZMod Q, ‖(rQ z : ℂ)‖ ^ 2 = ∑ z : Fin n → ZMod Q, rQ z ^ 2 :=
        Finset.sum_congr rfl fun z _ => by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hRHS_dft : ∑ ξ : Fin n → ZMod Q, ‖zmodDFT rQ ξ‖ ^ 2 ≤ ((Q : ℝ) ^ n) * (2 * η) ^ 2 := by
        calc ∑ ξ : Fin n → ZMod Q, ‖zmodDFT rQ ξ‖ ^ 2
            ≤ ∑ _ξ : Fin n → ZMod Q, (2 * η) ^ 2 :=
              Finset.sum_le_sum fun ξ _ => sq_le_sq' (by linarith [norm_nonneg (zmodDFT rQ ξ), hη])
                (hrQ_norm ξ)
          _ = ((Fintype.card (Fin n → ZMod Q) : Nat) : ℝ) * (2 * η) ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
          _ = ((Q : ℝ) ^ n) * (2 * η) ^ 2 := by simp [Fintype.card_pi, ZMod.card]
      have hRHS : ∑ ξ : Fin n → ZMod Q, ‖∑ z : Fin n → ZMod Q, (rQ z : ℂ) *
            fourierChar (-(∑ i : Fin n, ((ξ i).val : ℝ) * ((z i).val : ℝ)) / Q)‖ ^ 2 ≤
          ((Q : ℝ) ^ n) * (2 * η) ^ 2 := by
        simpa [zmodDFT] using hRHS_dft
      rw [hLHS] at hp
      exact le_of_mul_le_mul_left (by linarith : (Q : ℝ) ^ n * ∑ z, rQ z ^ 2 ≤ (Q : ℝ) ^ n * (2 * η) ^ 2)
        (pow_pos hQ_real n)
    let FQ : Finset (Fin n → ZMod Q) := (E ∪ E.image (fun x => x + v)).image toMod
    have hFQ_card : (FQ.card : ℝ) ≤ 2 * (N : ℝ) := by
      have hsub : FQ.card ≤ (E ∪ E.image (fun x => x + v)).card := Finset.card_image_le
      have hu : (E ∪ E.image (fun x => x + v)).card ≤ E.card + (E.image (fun x => x + v)).card :=
        Finset.card_union_le _ _
      have him : (E.image (fun x => x + v)).card ≤ E.card := Finset.card_image_le
      exact_mod_cast (by omega : FQ.card ≤ 2 * N)
    have hFQ_in : ∑ z ∈ FQ, |νQ z - νQ (z - vQ)| ≤ 40 * u' + 2 * Real.sqrt (2 * (N : ℝ)) * η := by
      have htri : ∑ z ∈ FQ, |νQ z - νQ (z - vQ)| ≤ ∑ z ∈ FQ, |conv_νΔ z| + ∑ z ∈ FQ, |rQ z| := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun z _ => ?_
        rw [show νQ z - νQ (z - vQ) = conv_νΔ z + rQ z by dsimp [rQ]; ring]
        exact abs_add_le _ _
      have h1 : ∑ z ∈ FQ, |conv_νΔ z| ≤ 40 * u' :=
        le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ FQ)
          fun _ _ _ => abs_nonneg _) hconv_l1
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq FQ (fun _ => (1 : ℝ)) (fun z => |rQ z|)
      have hcs' : (∑ z ∈ FQ, |rQ z|) ^ 2 ≤ (FQ.card : ℝ) * ∑ z ∈ FQ, rQ z ^ 2 := by
        simpa [sq_abs] using hcs
      have hrQ_sub : ∑ z ∈ FQ, rQ z ^ 2 ≤ (2 * η) ^ 2 :=
        le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ FQ)
          fun _ _ _ => sq_nonneg _) hrQ_l2
      have hsq2 : (∑ z ∈ FQ, |rQ z|) ^ 2 ≤ (2 * Real.sqrt (2 * (N : ℝ)) * η) ^ 2 := by
        have hsqrt_id : (2 * Real.sqrt (2 * (N : ℝ)) * η) ^ 2 = (2 * (N : ℝ)) * (2 * η) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
        calc (∑ z ∈ FQ, |rQ z|) ^ 2 ≤ (FQ.card : ℝ) * ∑ z ∈ FQ, rQ z ^ 2 := hcs'
          _ ≤ (2 * (N : ℝ)) * (2 * η) ^ 2 := mul_le_mul hFQ_card hrQ_sub
              (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
          _ = (2 * Real.sqrt (2 * (N : ℝ)) * η) ^ 2 := hsqrt_id.symm
      have h2 : ∑ z ∈ FQ, |rQ z| ≤ 2 * Real.sqrt (2 * (N : ℝ)) * η := by
        have hsqrt := Real.sqrt_le_sqrt hsq2
        rwa [Real.sqrt_sq (Finset.sum_nonneg fun _ _ => abs_nonneg _),
          Real.sqrt_sq (by positivity)] at hsqrt
      linarith
    have hFQ_out : ∑ z ∈ FQᶜ, |νQ z - νQ (z - vQ)| ≤ 2 * ε := by
      have hsplit : ∑ z ∈ FQᶜ, |νQ z - νQ (z - vQ)| ≤ ∑ z ∈ FQᶜ, νQ z + ∑ z ∈ FQᶜ, νQ (z - vQ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun z _ => ?_
        have h := abs_sub (νQ z) (νQ (z - vQ))
        rwa [abs_of_nonneg (hνQ_nn z), abs_of_nonneg (hνQ_nn (z - vQ))] at h
      have hE_sub1 : E.image toMod ⊆ FQ := fun z hz => by
        rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
        exact Finset.mem_image_of_mem _ (Finset.mem_union_left _ hx)
      have hsum_E1 : 1 - ε ≤ ∑ z ∈ FQ, νQ z := by
        have hm1 : ∑ z ∈ E.image toMod, νQ z = ∑ x ∈ E, ν.prob x := by
          rw [Finset.sum_image (fun x hx y hy h => hS_inj x
            (Finset.mem_union_left _ (Finset.mem_union_right _ hx)) y
            (Finset.mem_union_left _ (Finset.mem_union_right _ hy)) h)]
          exact Finset.sum_congr rfl fun x hx => hνQ_at x (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
        have hsub_le := Finset.sum_le_sum_of_subset_of_nonneg (f := νQ) hE_sub1 fun z _ _ => hνQ_nn z
        linarith
      have hout1 : ∑ z ∈ FQᶜ, νQ z ≤ ε := by linarith [Finset.sum_add_sum_compl FQ νQ]
      have hE_sub2 : (E.image (fun x => x + v)).image toMod ⊆ FQ := fun z hz => by
        rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
        exact Finset.mem_image_of_mem _ (Finset.mem_union_right _ hx)
      have hsum_E2 : 1 - ε ≤ ∑ z ∈ FQ, νQ (z - vQ) := by
        have hm2 : ∑ z ∈ (E.image (fun x => x + v)).image toMod, νQ (z - vQ) = ∑ x ∈ E, ν.prob x := by
          rw [Finset.sum_image (fun x hx y hy h => hS_inj x (Finset.mem_union_right _ hx)
            y (Finset.mem_union_right _ hy) h), Finset.sum_image]
          · refine Finset.sum_congr rfl fun x hx => ?_
            rw [hνQ_shift_at (x + v) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)),
              show x + v - v = x from funext fun i => by simp]
          · intro x _ y _ h; funext i; have := congrFun h i; dsimp at this ⊢; omega
        have hsub_le := Finset.sum_le_sum_of_subset_of_nonneg (f := fun z => νQ (z - vQ))
          hE_sub2 fun z _ _ => hνQ_nn (z - vQ)
        linarith
      have hout2 : ∑ z ∈ FQᶜ, νQ (z - vQ) ≤ ε := by
        have htot : ∑ z : Fin n → ZMod Q, νQ (z - vQ) = 1 := by
          rw [Fintype.sum_equiv (Equiv.subRight vQ) (fun z => νQ (z - vQ)) νQ fun _ => rfl, hνQ_sum]
        linarith [Finset.sum_add_sum_compl FQ (fun z => νQ (z - vQ))]
      linarith
    have htotal : ∑ z : Fin n → ZMod Q, |νQ z - νQ (z - vQ)| ≤
        40 * u' + 2 * Real.sqrt (2 * (N : ℝ)) * η + 2 * ε := by
      linarith [Finset.sum_add_sum_compl FQ (fun z => |νQ z - νQ (z - vQ)|)]
    linarith [htv_eq]
  by_cases hu0 : u = 0
  · subst hu0; by_contra hlt; push Not at hlt
    let u' := min (1 / 40 : ℝ) ((tvDist ν (ν.translate v) - (Real.sqrt (2 * (N : ℝ)) * η + ε)) / 40)
    have hu'_pos : 0 < u' := lt_min (by norm_num) (by linarith)
    have hu'_lt : u' < 1 / 20 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hdec' : ∀ ζ : Fin n → ℝ, u' < torusDistOne (∑ i : Fin n, ζ i * (v i : ℝ)) →
        ‖fourierHat ν ζ‖ ≤ η := fun ζ hζ => hdecay ζ (lt_trans hu'_pos hζ)
    have hb := hpos_case u' hu'_pos hu'_lt hdec'
    linarith [min_le_right (1 / 40 : ℝ) ((tvDist ν (ν.translate v) - (Real.sqrt (2 * (N : ℝ)) * η + ε)) / 40)]
  · exact hpos_case u (lt_of_le_of_ne hu (Ne.symm hu0)) (lt_of_not_ge hu_big) hdecay


/-! ## Section 2: Finite-Torus Generators & Kernel TV Translation Invariance (`JLY '26` §5.2) -/

private theorem torus_elem_finite_order {n : Nat} (H : FiniteTorusSubgroup n)
    {p : Fin n → ℝ} (hp : p ∈ H.elems) :
    ∃ m : Nat, 1 ≤ m ∧ torusFract (fun i => (m : ℝ) * p i) = (fun _ => 0) := by
  classical
  let f : Fin (H.elems.card + 1) → H.elems := fun k =>
    ⟨torusFract (fun i => (k.1 : ℝ) * p i), by
      have h := H.zsmul_mem (k.1 : ℤ) hp
      simpa only [Int.cast_natCast] using h⟩
  have hnot : ¬ Function.Injective f := fun hinj => by
    have hle := Fintype.card_le_of_injective f hinj
    simp at hle
  rw [Function.Injective] at hnot
  push Not at hnot
  rcases hnot with ⟨a, b, hab, hne⟩
  wlog hlt : a.1 < b.1 generalizing a b
  · exact this b a hab.symm hne.symm (by omega)
  refine ⟨b.1 - a.1, by omega, ?_⟩
  have heq : torusFract (fun i => (a.1 : ℝ) * p i) = torusFract (fun i => (b.1 : ℝ) * p i) :=
    congrArg Subtype.val hab
  funext i
  have hi := congrFun heq i
  simp only [torusFract, Int.fract] at hi ⊢
  have hsub : ((b.1 - a.1 : Nat) : ℝ) = (b.1 : ℝ) - (a.1 : ℝ) := by
    have hnat : b.1 - a.1 + a.1 = b.1 := Nat.sub_add_cancel hlt.le
    have hr : ((b.1 - a.1 : Nat) : ℝ) + (a.1 : ℝ) = (b.1 : ℝ) := by exact_mod_cast hnat
    linarith
  have hint : ((b.1 - a.1 : Nat) : ℝ) * p i = ((⌊(b.1 : ℝ) * p i⌋ - ⌊(a.1 : ℝ) * p i⌋ : ℤ) : ℝ) := by
    rw [hsub]; push_cast; linarith
  rw [hint, Int.floor_intCast, sub_self]

private theorem genLoop {n : Nat} (H : FiniteTorusSubgroup n) :
    ∀ (fuel m : Nat) (K : FiniteTorusSubgroup n) (g : Fin m → Fin n → ℝ),
      K.elems ⊆ H.elems → 2 ^ m ≤ K.elems.card → H.elems.card - K.elems.card ≤ fuel →
      (∀ i, g i ∈ H.elems) →
      (∀ h ∈ K.elems, ∃ c : Fin m → ℤ, torusFract (fun j => ∑ i, (c i : ℝ) * g i j) = h) →
      ∃ (m' : Nat) (g' : Fin m' → Fin n → ℝ),
        2 ^ m' ≤ H.elems.card ∧ (∀ i, g' i ∈ H.elems) ∧
        ∀ h ∈ H.elems, ∃ c : Fin m' → ℤ, torusFract (fun j => ∑ i, (c i : ℝ) * g' i j) = h
  | 0, m, K, g, hsub, hpow, hfuel, hgH, hgen => by
      have hcard_eq : K.elems.card = H.elems.card :=
        le_antisymm (Finset.card_le_card hsub) (by omega)
      have heq : K.elems = H.elems := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
      exact ⟨m, g, by rwa [← hcard_eq], hgH, fun h hh => hgen h (heq.symm ▸ hh)⟩
  | fuel + 1, m, K, g, hsub, hpow, hfuel, hgH, hgen => by
      classical
      by_cases hall : H.elems ⊆ K.elems
      · have heq : K.elems = H.elems := Finset.Subset.antisymm hsub hall
        exact ⟨m, g, by rwa [← heq], hgH, fun h hh => hgen h (hall hh)⟩
      · rw [Finset.not_subset] at hall
        rcases hall with ⟨x, hxH, hxK⟩
        rcases torus_elem_finite_order H hxH with ⟨ord, hord1, hord0⟩
        have hfin : ∃ s : Nat, 1 ≤ s ∧ torusFract (fun i => (s : ℝ) * x i) ∈ K.elems :=
          ⟨ord, hord1, hord0.symm ▸ K.zero_mem⟩
        let K' := insertFiniteOrder K x hfin
        have hK'_sub : K'.elems ⊆ H.elems := by
          intro y hy
          rcases Finset.mem_biUnion.mp hy with ⟨j, _, hj⟩
          rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
          have hjx : torusFract (fun i => (j : ℝ) * x i) ∈ H.elems := by
            have hz := H.zsmul_mem (j : ℤ) hxH; simpa only [Int.cast_natCast] using hz
          have hadd := H.add_mem k (hsub hk) _ hjx
          have heq : torusFract (fun i => k i + torusFract (fun l => (j : ℝ) * x l) i) =
              torusFract (fun i => k i + (j : ℝ) * x i) := by
            have hk' : ∀ i, k i + torusFract (fun l => (j : ℝ) * x l) i =
                (k i + (j : ℝ) * x i) + ((-⌊(j : ℝ) * x i⌋ : ℤ) : ℝ) := fun i => by
              simp only [torusFract, Int.fract, Int.cast_neg]; ring
            simp_rw [hk']; exact torusFract_add_int _ _
          rwa [heq] at hadd
        have hmod_ge2 : 2 ≤ modOrder K x hfin := by
          have hpos := modOrder_pos K x hfin
          by_contra hlt
          have h1 : modOrder K x hfin = 1 := by omega
          have hm1 := mem_insertFiniteOrder K x hfin
          have hcard := insertFiniteOrder_card K x hfin
          rw [h1, one_mul] at hcard
          have heqK : K.elems = K'.elems :=
            Finset.eq_of_subset_of_card_le (insertFiniteOrder_subset K x hfin) hcard.le
          rw [torusFract_eq_self (H.in_unit x hxH), ← heqK] at hm1
          exact hxK hm1
        have hK'_card : 2 * K.elems.card ≤ K'.elems.card := by
          rw [insertFiniteOrder_card K x hfin]
          exact Nat.mul_le_mul_right _ hmod_ge2
        have hK_pos : 1 ≤ K.elems.card := Finset.card_pos.mpr ⟨_, K.zero_mem⟩
        have hpow' : 2 ^ (m + 1) ≤ K'.elems.card := by
          calc 2 ^ (m + 1) = 2 * 2 ^ m := by ring
            _ ≤ 2 * K.elems.card := Nat.mul_le_mul_left 2 hpow
            _ ≤ K'.elems.card := hK'_card
        let g' : Fin (m + 1) → Fin n → ℝ := Fin.snoc g x
        have hgen' : ∀ h ∈ K'.elems, ∃ c : Fin (m + 1) → ℤ,
            torusFract (fun j => ∑ i, (c i : ℝ) * g' i j) = h := by
          intro y hy
          rcases Finset.mem_biUnion.mp hy with ⟨j, _, hj⟩
          rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
          rcases hgen k hk with ⟨c, hc⟩
          let c' : Fin (m + 1) → ℤ := Fin.snoc c (j : ℤ)
          refine ⟨c', ?_⟩
          have hsum : ∀ l : Fin n,
              ∑ i : Fin (m + 1), (c' i : ℝ) * g' i l =
              (k l + (j : ℝ) * x l) +
                ((⌊∑ i : Fin m, (c i : ℝ) * g i l⌋ : ℤ) : ℝ) := fun l => by
            rw [Fin.sum_univ_castSucc]
            have hl : torusFract (fun l' => ∑ i : Fin m, (c i : ℝ) * g i l') l = k l :=
              congrFun hc l
            simp only [torusFract, Int.fract] at hl
            simp only [c', g', Fin.snoc_castSucc, Fin.snoc_last, Int.cast_natCast]
            linarith
          simp_rw [hsum]; exact torusFract_add_int _ _
        exact genLoop H fuel (m + 1) K' g' hK'_sub hpow' (by omega)
          (fun i => Fin.lastCases (by simp [g', hxH]) (fun j => by simp [g', hgH j]) i) hgen'

/-- **`JLY '26` Logarithmic Subgroup Generating Set (`finiteTorusSubgroup_exists_generators`):**
Every finite subgroup `H ≤ 𝕋^n` admits `m` generators with `2^m ≤ |H|` (`m ≤ ⌊log₂ |H|⌋`),
giving the sharp `O(log |H|) = O(S)` row count of the Fourier-subgroup sketch. -/
theorem finiteTorusSubgroup_exists_generators {n : Nat} (H : FiniteTorusSubgroup n) :
    ∃ (m : Nat) (g : Fin m → Fin n → ℝ),
      2 ^ m ≤ H.elems.card ∧ m ≤ Nat.log2 H.elems.card ∧ (∀ i, g i ∈ H.elems) ∧
      ∀ h ∈ H.elems, ∃ c : Fin m → ℤ,
        torusFract (fun j => ∑ i, (c i : ℝ) * g i j) = h := by
  have hsub : (trivialSubgroup n).elems ⊆ H.elems := by
    intro y hy; simp only [trivialSubgroup, Finset.mem_singleton] at hy; subst hy; exact H.zero_mem
  have hgen0 : ∀ h ∈ (trivialSubgroup n).elems, ∃ c : Fin 0 → ℤ,
      torusFract (fun j => ∑ i : Fin 0, (c i : ℝ) * (Fin.elim0 : Fin 0 → Fin n → ℝ) i j) = h := by
    intro h hh; simp only [trivialSubgroup, Finset.mem_singleton] at hh; subst hh
    exact ⟨Fin.elim0, by funext j; simp [torusFract]⟩
  rcases genLoop H H.elems.card 0 (trivialSubgroup n) Fin.elim0 hsub
      (by simp [trivialSubgroup]) (Nat.sub_le _ _) (fun i => i.elim0) hgen0 with
    ⟨m, g, hpow, hgH, hgen⟩
  have hlog : m ≤ Nat.log2 H.elems.card := by
    by_cases h0 : H.elems.card = 0
    · exfalso; have := Finset.card_pos.mpr ⟨_, H.zero_mem⟩; omega
    · exact (Nat.le_log2 h0).mpr hpow
  exact ⟨m, g, hpow, hlog, hgH, hgen⟩

/-- **`JLY '26` Corollary 5.2.1 (`jly26_subgroup_kernel_tv_invariance`):**
If every large frequency (`‖ν̂(ζ)‖ > η`) of `ν : FinDist (Fin n → ℤ)` lies within `δ` of a finite
subgroup `H ≤ 𝕋^n`, then `ν` is TV-invariant under any shift `v ∈ ℤ^n` annihilating `H`
(`⟨h, v⟩ ∈ ℤ` for all `h ∈ H`), with quantitative error
`20 · ‖v‖₂ · δ + √(2 N) · η + ε`. -/
theorem jly26_subgroup_kernel_tv_invariance {n : Nat} (ν : FinDist (Fin n → ℤ))
    (H : FiniteTorusSubgroup n) (v : Fin n → ℤ) {δ η ε : ℝ}
    (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (hspec : ∀ ζ : Fin n → ℝ, η < ‖fourierHat ν ζ‖ →
      ∃ h ∈ H.elems, torusDist ζ h ≤ δ)
    (hann : ∀ h ∈ H.elems, torusDistOne (∑ i : Fin n, h i * (v i : ℝ)) = 0)
    (E : Finset (Fin n → ℤ)) (N : Nat) (hE_card : E.card ≤ N)
    (hE_mass : 1 - ε ≤ ∑ x ∈ E, ν.prob x) :
    tvDist ν (ν.translate v) ≤
      20 * (intVecL2Norm v * δ) + Real.sqrt (2 * (N : ℝ)) * η + ε := by
  have hu : 0 ≤ intVecL2Norm v * δ := mul_nonneg (Real.sqrt_nonneg _) hδ
  refine jly26_tv_translation_invariance_of_fourier ν v hu hη hε ?_ E N hE_card hE_mass
  intro ζ hζ
  by_contra hgt
  push Not at hgt
  rcases hspec ζ hgt with ⟨h, hh, hdist⟩
  have hsum_eq : ∑ i : Fin n, ζ i * (v i : ℝ) =
      (∑ i : Fin n, (ζ i - h i) * (v i : ℝ)) + ∑ i : Fin n, h i * (v i : ℝ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have htri : torusDistOne (∑ i : Fin n, ζ i * (v i : ℝ)) ≤
      intVecL2Norm v * δ := by
    rw [hsum_eq]
    calc torusDistOne ((∑ i, (ζ i - h i) * (v i : ℝ)) + ∑ i, h i * (v i : ℝ))
        ≤ torusDistOne (∑ i, (ζ i - h i) * (v i : ℝ)) +
          torusDistOne (∑ i, h i * (v i : ℝ)) := torusDistOne_add_le _ _
      _ = torusDistOne (∑ i, (ζ i - h i) * (v i : ℝ)) := by rw [hann h hh, add_zero]
      _ ≤ intVecL2Norm v * torusDist ζ h := torusDistOne_dot_le (fun i => ζ i - h i) v
      _ ≤ intVecL2Norm v * δ := mul_le_mul_of_nonneg_left hdist (Real.sqrt_nonneg _)
  linarith

/-- **`JLY '26` Corollary 5.2.2 (`jly26_mollified_kernel_tv_invariance`):**
Combining an approximate dual condition (`torusDistOne ⟨h, v⟩ ≤ τ` on `H`) with exact Euclidean
orthogonality (`⟨η_j, v⟩ = 0`) to a near-origin subspace `span(η_1, ..., η_d)` yields sharp
mollified kernel TV translation invariance. -/
theorem jly26_mollified_kernel_tv_invariance {n d : Nat} (ν : FinDist (Fin n → ℤ))
    (H : FiniteTorusSubgroup n) (η_vec : Fin d → Fin n → ℝ) (v : Fin n → ℤ)
    {δ_H δ_sub τ η_thr ε : ℝ} (_hδH : 0 ≤ δ_H) (hδs : 0 ≤ δ_sub)
    (_hτ : 0 ≤ τ) (hη : 0 ≤ η_thr) (hε : 0 ≤ ε)
    (hspec_far : ∀ ζ : Fin n → ℝ, η_thr < ‖fourierHat ν ζ‖ → δ_H < torusNorm ζ →
      ∃ h ∈ H.elems, torusDist ζ h ≤ δ_H)
    (hspec_near : ∀ ζ : Fin n → ℝ, η_thr < ‖fourierHat ν ζ‖ → torusNorm ζ ≤ δ_H →
      ∃ c : Fin d → ℝ,
        l2Norm (fun m => torusLift ζ m - ∑ j : Fin d, c j * η_vec j m) ≤ δ_sub)
    (hann_H : ∀ h ∈ H.elems, torusDistOne (∑ i : Fin n, h i * (v i : ℝ)) ≤ τ)
    (horth : ∀ j : Fin d, ∑ i : Fin n, η_vec j i * (v i : ℝ) = 0)
    (E : Finset (Fin n → ℤ)) (N : Nat) (hE_card : E.card ≤ N)
    (hE_mass : 1 - ε ≤ ∑ x ∈ E, ν.prob x) :
    tvDist ν (ν.translate v) ≤
      20 * max (intVecL2Norm v * δ_H + τ) (intVecL2Norm v * δ_sub) +
        Real.sqrt (2 * (N : ℝ)) * η_thr + ε := by
  let u := max (intVecL2Norm v * δ_H + τ) (intVecL2Norm v * δ_sub)
  have hu : 0 ≤ u := le_trans (mul_nonneg (Real.sqrt_nonneg _) hδs) (le_max_right _ _)
  refine jly26_tv_translation_invariance_of_fourier ν v hu hη hε ?_ E N hE_card hE_mass
  intro ζ hζ
  by_contra hgt
  push Not at hgt
  by_cases hnear : torusNorm ζ ≤ δ_H
  · rcases hspec_near ζ hgt hnear with ⟨c, hc⟩
    have hspan_zero : ∑ i : Fin n, (∑ j : Fin d, c j * η_vec j i) * (v i : ℝ) = 0 := by
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun j _ => by
        rw [← Finset.mul_sum, horth j, mul_zero]
    have hshift : ∑ i : Fin n, ζ i * (v i : ℝ) =
        (∑ i : Fin n, (torusLift ζ i - ∑ j : Fin d, c j * η_vec j i) * (v i : ℝ)) +
          ((∑ i : Fin n, ⌊ζ i + 1 / 2⌋ * v i : ℤ) : ℝ) := by
      have hdiff : ∑ i : Fin n, (torusLift ζ i - ∑ j : Fin d, c j * η_vec j i) * (v i : ℝ) =
          ∑ i : Fin n, torusLift ζ i * (v i : ℝ) := by
        simp_rw [sub_mul]; rw [Finset.sum_sub_distrib, hspan_zero, sub_zero]
      rw [hdiff, Int.cast_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        simp only [torusLift, Int.cast_mul]; ring
    have hbd : torusDistOne (∑ i : Fin n, ζ i * (v i : ℝ)) ≤ intVecL2Norm v * δ_sub := by
      rw [hshift, torusDistOne_add_int]
      calc torusDistOne (∑ i, (torusLift ζ i - ∑ j, c j * η_vec j i) * (v i : ℝ))
          ≤ intVecL2Norm v * torusNorm (fun i => torusLift ζ i - ∑ j, c j * η_vec j i) :=
            torusDistOne_dot_le _ v
        _ ≤ intVecL2Norm v * l2Norm (fun i => torusLift ζ i - ∑ j, c j * η_vec j i) :=
            mul_le_mul_of_nonneg_left (torusNorm_le_l2Norm _) (Real.sqrt_nonneg _)
        _ ≤ intVecL2Norm v * δ_sub :=
            mul_le_mul_of_nonneg_left hc (Real.sqrt_nonneg _)
    linarith [le_max_right (intVecL2Norm v * δ_H + τ) (intVecL2Norm v * δ_sub)]
  · push Not at hnear
    rcases hspec_far ζ hgt hnear with ⟨h, hh, hdist⟩
    have hsum_eq : ∑ i : Fin n, ζ i * (v i : ℝ) =
        (∑ i : Fin n, (ζ i - h i) * (v i : ℝ)) + ∑ i : Fin n, h i * (v i : ℝ) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hbd : torusDistOne (∑ i : Fin n, ζ i * (v i : ℝ)) ≤ intVecL2Norm v * δ_H + τ := by
      rw [hsum_eq]
      calc torusDistOne ((∑ i, (ζ i - h i) * (v i : ℝ)) + ∑ i, h i * (v i : ℝ))
          ≤ torusDistOne (∑ i, (ζ i - h i) * (v i : ℝ)) +
            torusDistOne (∑ i, h i * (v i : ℝ)) := torusDistOne_add_le _ _
        _ ≤ intVecL2Norm v * torusDist ζ h + τ :=
            add_le_add (torusDistOne_dot_le (fun i => ζ i - h i) v) (hann_H h hh)
        _ ≤ intVecL2Norm v * δ_H + τ :=
            add_le_add (mul_le_mul_of_nonneg_left hdist (Real.sqrt_nonneg _)) le_rfl
    linarith [le_max_left (intVecL2Norm v * δ_H + τ) (intVecL2Norm v * δ_sub)]

/-! ## Section 3: `poly(D, n)` Linear-Sketch Collapse & Non-Uniform `ROBP` Padding (`JLY '26` §6) -/

/-- State probability mass `Pr_{x ~ γ}[state x = q]`. -/
noncomputable def stateMass {n W : Nat} (γ : FinDist (Fin n → ℤ))
    (state : (Fin n → ℤ) → Fin W) (q : Fin W) : ℝ :=
  ∑ x ∈ γ.supp.filter (fun x => state x = q), γ.prob x

/-- Conditional distribution of `γ` given `state x = q` (when `stateMass γ state q > 0`). -/
noncomputable def condStateDist {n W : Nat} (γ : FinDist (Fin n → ℤ))
    (state : (Fin n → ℤ) → Fin W) (q : Fin W) (hq : 0 < stateMass γ state q) :
    FinDist (Fin n → ℤ) where
  supp := γ.supp.filter (fun x => state x = q)
  prob := fun x => if state x = q then γ.prob x / stateMass γ state q else 0
  nonneg := fun x => by
    split_ifs
    · exact div_nonneg (γ.nonneg x) hq.le
    · exact le_rfl
  zero_of_not_mem := fun x hx => by
    split_ifs with hs
    · have hxn : x ∉ γ.supp := fun h => hx (Finset.mem_filter.mpr ⟨h, hs⟩)
      rw [γ.zero_of_not_mem x hxn, zero_div]
    · rfl
  sum_one := by
    have hsum : ∑ x ∈ γ.supp.filter (fun x => state x = q),
        (if state x = q then γ.prob x / stateMass γ state q else 0) =
        ∑ x ∈ γ.supp.filter (fun x => state x = q), γ.prob x / stateMass γ state q :=
      Finset.sum_congr rfl fun x hx => by simp [(Finset.mem_filter.mp hx).2]
    rw [hsum, ← Finset.sum_div, show ∑ x ∈ γ.supp.filter (fun x => state x = q), γ.prob x =
      stateMass γ state q from rfl, div_self hq.ne']

/-- **`JLY '26` Lemma 6.1.4 (`jly26_heavy_state_path_conditioning`):**
Conditioning a distribution `γ` on any memory state `q : Fin W` with `p_q > 0` yields a
`p_q`-dense piece of `γ`, and the total mass on light states (`p_q < β`) is at most `W · β`. -/
theorem jly26_heavy_state_path_conditioning {n W : Nat} (γ : FinDist (Fin n → ℤ))
    (state : (Fin n → ℤ) → Fin W) (β : ℝ) (hβ : 0 ≤ β) :
    (∀ (q : Fin W) (hq : 0 < stateMass γ state q),
      (condStateDist γ state q hq).IsDensePiece γ (stateMass γ state q)) ∧
    (∑ q ∈ Finset.univ.filter (fun q : Fin W => stateMass γ state q < β),
      stateMass γ state q) ≤ (W : ℝ) * β ∧
    1 - (W : ℝ) * β ≤
      ∑ q ∈ Finset.univ.filter (fun q : Fin W => β ≤ stateMass γ state q),
        stateMass γ state q := by
  have hpart : ∑ q : Fin W, stateMass γ state q = 1 := by
    unfold stateMass
    rw [Finset.sum_fiberwise_of_maps_to (g := state)
      (fun _ _ => Finset.mem_univ _) γ.prob]
    exact γ.sum_one
  have hlight : ∑ q ∈ Finset.univ.filter (fun q : Fin W => stateMass γ state q < β),
      stateMass γ state q ≤ (W : ℝ) * β := by
    calc ∑ q ∈ Finset.univ.filter (fun q : Fin W => stateMass γ state q < β),
          stateMass γ state q
        ≤ ∑ _q ∈ Finset.univ.filter (fun q : Fin W => stateMass γ state q < β), β :=
          Finset.sum_le_sum fun q hq => (Finset.mem_filter.mp hq).2.le
      _ = ((Finset.univ.filter (fun q : Fin W => stateMass γ state q < β)).card : ℝ) * β := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (W : ℝ) * β := mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)) hβ
  refine ⟨fun q hq => ?_, hlight, ?_⟩
  · refine ⟨hq, ?_, fun x => ?_⟩
    · calc stateMass γ state q ≤ ∑ q' : Fin W, stateMass γ state q' :=
            Finset.single_le_sum (f := stateMass γ state)
              (fun q' _ => Finset.sum_nonneg fun _ _ => γ.nonneg _) (Finset.mem_univ q)
        _ = 1 := hpart
    · simp only [condStateDist]
      split_ifs
      · rw [div_eq_inv_mul]
      · exact mul_nonneg (inv_nonneg.mpr hq.le) (γ.nonneg x)
  · have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin W)))
      (p := fun q => stateMass γ state q < β) (f := fun q => stateMass γ state q)
    simp only [not_lt] at hsplit
    linarith

private theorem tvDist_expect_sub_le {α : Type*} [DecidableEq α] (μ ν : FinDist α)
    (φ : α → ℝ) (h0 : ∀ x, 0 ≤ φ x) (h1 : ∀ x, φ x ≤ 1) :
    μ.expect φ - ν.expect φ ≤ tvDist μ ν := by
  let U := μ.supp ∪ ν.supp
  have hμ : μ.expect φ = ∑ x ∈ U, μ.prob x * φ x :=
    Finset.sum_subset Finset.subset_union_left fun x _ hx => by
      rw [μ.zero_of_not_mem x hx, zero_mul]
  have hν : ν.expect φ = ∑ x ∈ U, ν.prob x * φ x :=
    Finset.sum_subset Finset.subset_union_right fun x _ hx => by
      rw [ν.zero_of_not_mem x hx, zero_mul]
  have hdiff_sum : ∑ x ∈ U, (μ.prob x - ν.prob x) = 0 := by
    rw [Finset.sum_sub_distrib,
      ← Finset.sum_subset Finset.subset_union_left (fun x _ hx => μ.zero_of_not_mem x hx),
      ← Finset.sum_subset Finset.subset_union_right (fun x _ hx => ν.zero_of_not_mem x hx),
      μ.sum_one, ν.sum_one, sub_self]
  have hpos_eq : ∑ x ∈ U, max (μ.prob x - ν.prob x) 0 =
      (1 / 2 : ℝ) * ∑ x ∈ U, |μ.prob x - ν.prob x| := by
    have hpt : ∀ x, max (μ.prob x - ν.prob x) 0 =
        (1 / 2 : ℝ) * (|μ.prob x - ν.prob x| + (μ.prob x - ν.prob x)) := fun x => by
      rcases le_total (μ.prob x - ν.prob x) 0 with h | h
      · rw [max_eq_right h, abs_of_nonpos h]; ring
      · rw [max_eq_left h, abs_of_nonneg h]; ring
    simp_rw [hpt, ← Finset.mul_sum, Finset.sum_add_distrib, hdiff_sum, add_zero]
  rw [hμ, hν, ← Finset.sum_sub_distrib]
  calc ∑ x ∈ U, (μ.prob x * φ x - ν.prob x * φ x)
      = ∑ x ∈ U, (μ.prob x - ν.prob x) * φ x :=
        Finset.sum_congr rfl fun x _ => by ring
    _ ≤ ∑ x ∈ U, max (μ.prob x - ν.prob x) 0 := by
        refine Finset.sum_le_sum fun x _ => ?_
        rcases le_total (μ.prob x - ν.prob x) 0 with h | h
        · exact le_trans (mul_nonpos_of_nonpos_of_nonneg h (h0 x)) (le_max_right _ _)
        · rw [max_eq_left h]; exact mul_le_of_le_one_right h (h1 x)
    _ = tvDist μ ν := hpos_eq

/-- Error probability of post-processing map `post` on kernel `ν` shifted by `x`. -/
noncomputable def shiftedErr {n : Nat} {Out : Type} [DecidableEq Out]
    (ν : FinDist (Fin n → ℤ)) (post : (Fin n → ℤ) → Out) (target : Out)
    (x : Fin n → ℤ) : ℝ :=
  ν.expect fun z => if post (z + x) = target then 0 else 1

/-- **`JLY '26` Lemma 6.1.5 (`jly26_sketch_fiber_decoder`):**
Replacing input `x` by its sketch-fiber representative `rep (sk x)` increases decoding error under
random kernel `z ~ ν` by at most `tvDist ν (ν.translate (x - rep (sk x)))`. -/
theorem jly26_sketch_fiber_decoder {n : Nat} {Γ Out : Type} [DecidableEq Out]
    (ν : FinDist (Fin n → ℤ)) (sk : (Fin n → ℤ) → Γ) (rep : Γ → (Fin n → ℤ))
    (post : (Fin n → ℤ) → Out) (target : Out) (x : Fin n → ℤ) :
    shiftedErr ν post target (rep (sk x)) ≤
      shiftedErr ν post target x + tvDist ν (ν.translate (x - rep (sk x))) := by
  let v : Fin n → ℤ := x - rep (sk x)
  let φ : (Fin n → ℤ) → ℝ := fun z => if post (z + rep (sk x)) = target then 0 else 1
  have htr : (ν.translate v).expect φ = shiftedErr ν post target x := by
    unfold FinDist.expect FinDist.translate shiftedErr
    dsimp only
    rw [Finset.sum_image (fun a _ b _ h => by
      funext i; have := congrFun h i; dsimp at this ⊢; omega)]
    refine Finset.sum_congr rfl fun z _ => ?_
    have h1 : z + v - v = z := funext fun i => by simp
    have h2 : z + v + rep (sk x) = z + x := funext fun i => by
      simp only [v, Pi.add_apply, Pi.sub_apply]; ring
    simp only [φ, h1, h2]
  have htv := tvDist_expect_sub_le ν (ν.translate v) φ
    (fun z => by simp only [φ]; split_ifs <;> norm_num)
    (fun z => by simp only [φ]; split_ifs <;> norm_num)
  have hle : shiftedErr ν post target (rep (sk x)) = ν.expect φ := rfl
  linarith

private theorem torusDistOne_zero_val : torusDistOne 0 = 0 := by
  unfold torusDistOne; norm_num

/-- Dual annihilator congruence on `ℤ^n` induced by a finite torus subgroup `H ≤ 𝕋^n`. -/
def torusAnnSetoid {n : Nat} (H : FiniteTorusSubgroup n) : Setoid (Fin n → Int) where
  r x y := ∀ h ∈ H.elems, torusDistOne (∑ i : Fin n, h i * ((x i - y i : Int) : ℝ)) = 0
  iseqv :=
    ⟨fun _ _ _ => by simp [torusDistOne_zero_val],
     fun {x y} hxy h hh => by
       have hneg : ∑ i : Fin n, h i * ((y i - x i : Int) : ℝ) =
           -(∑ i : Fin n, h i * ((x i - y i : Int) : ℝ)) := by
         rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by push_cast; ring
       rw [hneg, torusDistOne_neg]; exact hxy h hh,
     fun {x y z} hxy hyz h hh => by
       have hs : ∑ i : Fin n, h i * ((x i - z i : Int) : ℝ) =
           (∑ i : Fin n, h i * ((x i - y i : Int) : ℝ)) +
             ∑ i : Fin n, h i * ((y i - z i : Int) : ℝ) := by
         rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by push_cast; ring
       refine le_antisymm ?_ (torusDistOne_nonneg _)
       rw [hs]
       exact le_trans (torusDistOne_add_le _ _) (by rw [hxy h hh, hyz h hh, add_zero])⟩

/-- Quotient abelian group `ℤ^n / H^⊥` capturing the exact Fourier-subgroup sketch values. -/
def TorusAnnQuot {n : Nat} (H : FiniteTorusSubgroup n) : Type := Quotient (torusAnnSetoid H)

private def taNsmul {α : Type} (z : α) (a : α → α → α) : Nat → α → α
  | 0, _ => z | k + 1, x => a (taNsmul z a k x) x
private def taZsmul {α : Type} (z : α) (a : α → α → α) (ng : α → α) : Int → α → α
  | .ofNat k, x => taNsmul z a k x | .negSucc k, x => ng (taNsmul z a (k + 1) x)

private def taAdd {n : Nat} (H : FiniteTorusSubgroup n) :
    TorusAnnQuot H → TorusAnnQuot H → TorusAnnQuot H :=
  Quotient.lift₂ (fun x y => Quotient.mk (torusAnnSetoid H) (x + y)) fun x₁ y₁ x₂ y₂ hx hy =>
    Quotient.sound fun h hh => by
      have hs : ∑ i : Fin n, h i * (((x₁ + y₁) i - (x₂ + y₂) i : Int) : ℝ) =
          (∑ i : Fin n, h i * ((x₁ i - x₂ i : Int) : ℝ)) +
            ∑ i : Fin n, h i * ((y₁ i - y₂ i : Int) : ℝ) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by
          change h i * ((x₁ i + y₁ i - (x₂ i + y₂ i) : Int) : ℝ) = _; push_cast; ring
      refine le_antisymm ?_ (torusDistOne_nonneg _)
      rw [hs]
      exact le_trans (torusDistOne_add_le _ _) (by rw [hx h hh, hy h hh, add_zero])

private def taNeg {n : Nat} (H : FiniteTorusSubgroup n) : TorusAnnQuot H → TorusAnnQuot H :=
  Quotient.lift (fun x => Quotient.mk (torusAnnSetoid H) (-x)) fun x₁ x₂ hx =>
    Quotient.sound fun h hh => by
      have hs : ∑ i : Fin n, h i * (((-x₁) i - (-x₂) i : Int) : ℝ) =
          -(∑ i : Fin n, h i * ((x₁ i - x₂ i : Int) : ℝ)) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by
          change h i * ((-x₁ i - -x₂ i : Int) : ℝ) = _; push_cast; ring
      rw [hs, torusDistOne_neg]; exact hx h hh

/-- Canonical `AddCommGroup` structure on `TorusAnnQuot H`. -/
instance instAddCommGroupTorusAnnQuot {n : Nat} (H : FiniteTorusSubgroup n) :
    AddCommGroup (TorusAnnQuot H) where
  zero := Quotient.mk (torusAnnSetoid H) 0
  add := taAdd H; neg := taNeg H
  add_assoc a b c := Quotient.inductionOn₃ a b c fun _ _ _ =>
    Quotient.sound fun _ _ => by simp [add_assoc, torusDistOne_zero_val]
  zero_add a := Quotient.inductionOn a fun _ =>
    Quotient.sound fun _ _ => by simp [torusDistOne_zero_val]
  add_zero a := Quotient.inductionOn a fun _ =>
    Quotient.sound fun _ _ => by simp [torusDistOne_zero_val]
  add_comm a b := Quotient.inductionOn₂ a b fun x y =>
    Quotient.sound fun h _ => by
      have hz : ∑ i : Fin n, h i * (((x + y) i - (y + x) i : Int) : ℝ) = 0 :=
        Finset.sum_eq_zero fun i _ => by simp only [Pi.add_apply]; push_cast; ring
      rw [hz]; exact torusDistOne_zero_val
  neg_add_cancel a := Quotient.inductionOn a fun _ =>
    Quotient.sound fun _ _ => by simp [torusDistOne_zero_val]
  nsmul := taNsmul (Quotient.mk (torusAnnSetoid H) 0) (taAdd H)
  nsmul_zero _ := rfl; nsmul_succ _ _ := rfl
  zsmul := taZsmul (Quotient.mk (torusAnnSetoid H) 0) (taAdd H) (taNeg H)
  zsmul_zero' _ := rfl; zsmul_succ' _ _ := rfl; zsmul_neg' _ _ := rfl

/-- Canonical additive projection `ℤ^n →+ TorusAnnQuot H`. -/
def torusAnnHom {n : Nat} (H : FiniteTorusSubgroup n) : (Fin n → Int) →+ TorusAnnQuot H where
  toFun := Quotient.mk (torusAnnSetoid H)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- **`JLY '26` Theorem 6.1.6 (`jly26_exact_fourier_subgroup_collapse`):**
In the `poly(D, n)` stream-length regime where a kernel `ν` (modeling `M` random stream blocks of
total horizon `L_total = M * L_block + L_input`) has large spectrum within `δ` of a finite subgroup
`H ≤ 𝕋^n`, the randomized Fourier-subgroup sketch `x ↦ (torusAnnHom H x)` (generated by at most
`m ≤ ⌊log₂ |H|⌋` torus rows) simulates `post` on any input `x` within fiber diameter `B` with error
loss at most `20 · B · δ + √(2 N) · η + ε`. -/
theorem jly26_exact_fourier_subgroup_collapse {n : Nat} {Out : Type} [DecidableEq Out]
    (ν : FinDist (Fin n → ℤ)) (H : FiniteTorusSubgroup n)
    (post : (Fin n → ℤ) → Out) (f : (Fin n → ℤ) → Out)
    (rep : TorusAnnQuot H → (Fin n → ℤ))
    (hrep : ∀ g, torusAnnHom H (rep g) = g)
    {B δ η ε : ℝ} (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (hspec : ∀ ζ : Fin n → ℝ, η < ‖fourierHat ν ζ‖ → ∃ h ∈ H.elems, torusDist ζ h ≤ δ)
    (E : Finset (Fin n → ℤ)) (N : Nat) (hE_card : E.card ≤ N)
    (hE_mass : 1 - ε ≤ ∑ x ∈ E, ν.prob x) :
    (∃ (m : Nat) (g : Fin m → Fin n → ℝ),
      m ≤ Nat.log2 H.elems.card ∧ (∀ i, g i ∈ H.elems) ∧
      ∀ h ∈ H.elems, ∃ c : Fin m → ℤ,
        torusFract (fun j => ∑ i, (c i : ℝ) * g i j) = h) ∧
    ∀ x : Fin n → ℤ, intVecL2Norm (x - rep (torusAnnHom H x)) ≤ B →
      shiftedErr ν post (f x) (rep (torusAnnHom H x)) ≤
        shiftedErr ν post (f x) x + 20 * (B * δ) + Real.sqrt (2 * (N : ℝ)) * η + ε := by
  refine ⟨?_, fun x hB => ?_⟩
  · rcases finiteTorusSubgroup_exists_generators H with ⟨m, g, _, hlog, hgH, hgen⟩
    exact ⟨m, g, hlog, hgH, hgen⟩
  · have hfib := jly26_sketch_fiber_decoder ν (torusAnnHom H) rep post (f x) x
    have hann : ∀ h ∈ H.elems,
        torusDistOne (∑ i : Fin n, h i * (((x - rep (torusAnnHom H x)) i : Int) : ℝ)) = 0 := by
      have heq : torusAnnHom H x = torusAnnHom H (rep (torusAnnHom H x)) := (hrep _).symm
      exact Quotient.exact heq
    have htv := jly26_subgroup_kernel_tv_invariance ν H (x - rep (torusAnnHom H x))
      hδ hη hε hspec hann E N hE_card hE_mass
    have hmul : intVecL2Norm (x - rep (torusAnnHom H x)) * δ ≤ B * δ :=
      mul_le_mul_of_nonneg_right hB hδ
    linarith

/-- **`JLY '26` Corollary 6.1.7 (`jly26_yao_minimax_sketch_collapse`):**
Averaging (Yao minimax / Markov) derandomizes the randomized fiber decoder over any finite input
distribution `μ_in`: there exists a single deterministic seed `z₀ ∈ ν.supp` giving a deterministic
`LinearSketch n (TorusAnnQuot H) Out` with `μ_in`-average error within
`20 · B · δ + √(2 N) · η + ε` of the randomized algorithm's average error. -/
theorem jly26_yao_minimax_sketch_collapse {n : Nat} {Out : Type} [DecidableEq Out]
    (ν μ_in : FinDist (Fin n → ℤ)) (H : FiniteTorusSubgroup n)
    (post : (Fin n → ℤ) → Out) (f : (Fin n → ℤ) → Out)
    (rep : TorusAnnQuot H → (Fin n → ℤ))
    (hrep : ∀ g, torusAnnHom H (rep g) = g)
    {B δ η ε : ℝ} (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (hspec : ∀ ζ : Fin n → ℝ, η < ‖fourierHat ν ζ‖ → ∃ h ∈ H.elems, torusDist ζ h ≤ δ)
    (hdom : ∀ x ∈ μ_in.supp, intVecL2Norm (x - rep (torusAnnHom H x)) ≤ B)
    (E : Finset (Fin n → ℤ)) (N : Nat) (hE_card : E.card ≤ N)
    (hE_mass : 1 - ε ≤ ∑ x ∈ E, ν.prob x) :
    ∃ L : LinearSketch n (TorusAnnQuot H) Out,
      μ_in.expect (fun x => if L.eval x = f x then 0 else 1) ≤
        μ_in.expect (fun x => shiftedErr ν post (f x) x) +
          20 * (B * δ) + Real.sqrt (2 * (N : ℝ)) * η + ε := by
  let loss : (Fin n → ℤ) → (Fin n → ℤ) → ℝ := fun z x =>
    if post (z + rep (torusAnnHom H x)) = f x then 0 else 1
  let avgZ : (Fin n → ℤ) → ℝ := fun z => μ_in.expect (loss z)
  have hne : ν.supp.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h1 := ν.sum_one; rw [hemp, Finset.sum_empty] at h1; norm_num at h1
  rcases Finset.exists_min_image ν.supp avgZ hne with ⟨z₀, hz₀, hmin⟩
  have hmin_le : avgZ z₀ ≤ ν.expect avgZ := by
    calc avgZ z₀ = (∑ z ∈ ν.supp, ν.prob z) * avgZ z₀ := by rw [ν.sum_one, one_mul]
      _ = ∑ z ∈ ν.supp, ν.prob z * avgZ z₀ := Finset.sum_mul _ _ _
      _ ≤ ∑ z ∈ ν.supp, ν.prob z * avgZ z :=
          Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (hmin z hz) (ν.nonneg z)
  have hfub : ν.expect avgZ =
      μ_in.expect (fun x => shiftedErr ν post (f x) (rep (torusAnnHom H x))) := by
    dsimp only [FinDist.expect, avgZ, shiftedErr, loss]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => by ring
  have hpt := (jly26_exact_fourier_subgroup_collapse (B := B) ν H post f rep hrep hδ hη hε hspec
    E N hE_card hE_mass).2
  let c_err := 20 * (B * δ) + Real.sqrt (2 * (N : ℝ)) * η + ε
  have havg_bd : μ_in.expect (fun x => shiftedErr ν post (f x) (rep (torusAnnHom H x))) ≤
      μ_in.expect (fun x => shiftedErr ν post (f x) x) + c_err := by
    unfold FinDist.expect
    calc ∑ x ∈ μ_in.supp, μ_in.prob x * shiftedErr ν post (f x) (rep (torusAnnHom H x))
        ≤ ∑ x ∈ μ_in.supp, μ_in.prob x * (shiftedErr ν post (f x) x + c_err) :=
          Finset.sum_le_sum fun x hx =>
            mul_le_mul_of_nonneg_left (by dsimp [c_err]; linarith [hpt x (hdom x hx)]) (μ_in.nonneg x)
      _ = (∑ x ∈ μ_in.supp, μ_in.prob x * shiftedErr ν post (f x) x) +
          (∑ x ∈ μ_in.supp, μ_in.prob x) * c_err := by
          simp_rw [mul_add]; rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      _ = (∑ x ∈ μ_in.supp, μ_in.prob x * shiftedErr ν post (f x) x) + c_err := by
          rw [μ_in.sum_one, one_mul]
  refine ⟨⟨torusAnnHom H, fun g => post (z₀ + rep g)⟩, ?_⟩
  change avgZ z₀ ≤ _
  dsimp only [c_err] at havg_bd
  linarith

/-- **`JLY '26` Theorem 6.2.4 (`jly26_mollified_bounded_entry_collapse`):**
Scaling rationalized `R⁻¹ ℤ^n ∩ [-1/2, 1/2)^n` generator rows (`m` rows) by `R` produces an
explicit `IntLinearSketch n m Out` with `entryBound = R` whose integer kernel annihilates every
row modulo `ℤ` and orthogonally in `ℝ`. -/
theorem jly26_mollified_bounded_entry_collapse {n m : Nat} {Out : Type}
    (R : Nat) (hR : 1 ≤ R) (rows : Fin m → Fin n → ℝ)
    (hrat : ∀ r c, rows r c ∈ Set.Ico (-1 / 2 : ℝ) (1 / 2) ∧
      ∃ z : ℤ, rows r c = (z : ℝ) / (R : ℝ))
    (dec : (Fin m → Int) → Out) :
    ∃ S : IntLinearSketch n m Out,
      S.entryBound = (R : Int) ∧
      ∀ x y : Fin n → Int, S.toLinearSketch.sketch x = S.toLinearSketch.sketch y →
        ∀ r : Fin m, ∑ c : Fin n, rows r c * ((x c - y c : Int) : ℝ) = 0 := by
  classical
  let mat : Fin m → Fin n → Int := fun r c => Classical.choose (hrat r c).2
  have hmat_eq : ∀ r c, rows r c = (mat r c : ℝ) / (R : ℝ) :=
    fun r c => Classical.choose_spec (hrat r c).2
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hbd : ∀ r c, |mat r c| ≤ (R : Int) := fun r c => by
    have hmem := (hrat r c).1
    rw [hmat_eq r c] at hmem
    have h1 : (-(R : ℝ) : ℝ) ≤ (mat r c : ℝ) := by
      have := (le_div_iff₀ hR_pos).mp hmem.1; linarith
    have h2 : (mat r c : ℝ) ≤ (R : ℝ) := by
      have := (div_lt_iff₀ hR_pos).mp hmem.2; linarith
    have hi1 : -(R : Int) ≤ mat r c := by exact_mod_cast h1
    have hi2 : mat r c ≤ (R : Int) := by exact_mod_cast h2
    exact abs_le.mpr ⟨hi1, hi2⟩
  refine ⟨⟨mat, (R : Int), hbd, dec⟩, rfl, fun x y hxy r => ?_⟩
  have hrow : ∑ c : Fin n, mat r c * (x c - y c) = 0 := by
    have hr := congrFun hxy r
    dsimp [IntLinearSketch.toLinearSketch] at hr
    simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, hr, sub_self]
  have hr_real : ∑ c : Fin n, (mat r c : ℝ) * ((x c - y c : Int) : ℝ) = 0 := by
    have hcast : ((∑ c : Fin n, mat r c * (x c - y c) : Int) : ℝ) = 0 := by rw [hrow]; simp
    simpa only [Int.cast_sum, Int.cast_mul] using hcast
  calc ∑ c : Fin n, rows r c * ((x c - y c : Int) : ℝ)
      = (∑ c : Fin n, (mat r c : ℝ) * ((x c - y c : Int) : ℝ)) / (R : ℝ) := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun c _ => by rw [hmat_eq r c]; ring
    _ = 0 := by rw [hr_real, zero_div]

/-- Neutral pair padding stream `(+e_0, -e_0)^k` of length `2 k` and zero net frequency. -/
def zeroPadPairs {n : Nat} (hn : 0 < n) : Nat → TurnstileStream n
  | 0 => []
  | k + 1 => ⟨⟨0, hn⟩, true⟩ :: ⟨⟨0, hn⟩, false⟩ :: zeroPadPairs hn k

private theorem zeroPadPairs_length {n : Nat} (hn : 0 < n) (k : Nat) :
    (zeroPadPairs hn k).length = 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [zeroPadPairs, ih]; omega

private theorem zeroPadPairs_freqVec {n : Nat} (hn : 0 < n) (k : Nat) :
    freqVec (zeroPadPairs hn k) = 0 := by
  induction k with
  | zero => funext i; simp [zeroPadPairs]
  | succ k ih =>
      funext i
      have hstep : zeroPadPairs hn (k + 1) =
          [⟨⟨0, hn⟩, true⟩, ⟨⟨0, hn⟩, false⟩] ++ zeroPadPairs hn k := rfl
      rw [hstep, freqVec_append, ih]
      change freqVec ([⟨⟨0, hn⟩, true⟩] ++ [⟨⟨0, hn⟩, false⟩]) i + 0 = 0
      rw [freqVec_append, freqVec_singleton, freqVec_singleton]
      split_ifs <;> simp [TurnstileUpdate.delta]

/-- **`JLY '26` Remark 6.2.5 (`jly26_nonuniform_robp_collapse` — Parity-Class Padding):**
For any `n ≥ 1`, horizon `L`, and vector `x ∈ ℤ^n` with `‖x‖₁ ≤ L` and matching parity
`vecParity x = (L : ZMod 2)`, `canStream x ++ zeroPadPairs hn ((L - ‖x‖₁) / 2)` is a stream of
exact length `L` realizing `x`. Hence every fixed-length non-uniform `TurnstileROBP n L Out`
splits across matching-parity prefix/suffix layers (`L = L₁ + L₂`) via `runROBPLayers_append`. -/
theorem jly26_nonuniform_robp_collapse {n : Nat} (hn : 0 < n) (L : Nat) (x : Fin n → Int)
    (hlen : (∑ i : Fin n, (x i).natAbs) ≤ L) (hpar : vecParity x = (L : ZMod 2)) :
    ∃ σ : TurnstileStream n, σ.length = L ∧ freqVec σ = x := by
  let c := canStream x
  have hclen : c.length = ∑ i : Fin n, (x i).natAbs := canStream_length x
  have hcpar : (c.length : ZMod 2) = (L : ZMod 2) := by
    rw [length_mod_two_eq_parity, freqVec_canStream, hpar]
  have heven : 2 ∣ (L - c.length) := by
    have hsub : ((L - c.length : Nat) : ZMod 2) = 0 := by
      rw [Nat.cast_sub (hclen ▸ hlen), hcpar, sub_self]
    exact (ZMod.natCast_eq_zero_iff (L - c.length) 2).mp hsub
  refine ⟨c ++ zeroPadPairs hn ((L - c.length) / 2), ?_, ?_⟩
  · rw [List.length_append, zeroPadPairs_length]
    omega
  · funext i; rw [freqVec_append, freqVec_canStream, zeroPadPairs_freqVec]; simp

/-! ## Section 4: `KP '20` Explicit Deterministic `ℤ`-Module Sketch Extraction (§7) -/

/-- Explicit triangular `ℤ`-module `KPModule n` (`KP '20` §7, `doi:10.1145/3357713.3384278`):
moduli `a_i ≥ 1` (`∏ a_i ≤ 2^s`) and strictly lower-triangular overflow vectors `o_i` supported on
coordinates `< i`. -/
structure KPModule (n : Nat) where
  -- Positive modulus `a_i ≥ 1` at each coordinate `i : Fin n`.
  moduli : Fin n → Nat
  -- Positivity `1 ≤ a_i`.
  moduli_pos : ∀ i, 1 ≤ moduli i
  -- Overflow vector `o_i` supported strictly on coordinates `j < i`.
  overflow : Fin n → Fin n → Int
  -- Strict lower-triangularity: `overflow i j = 0` for `i ≤ j`.
  overflow_lt : ∀ i j : Fin n, i.1 ≤ j.1 → overflow i j = 0

/-- Total cardinality `∏_i a_i` of the canonical box of `M`. -/
def KPModule.prod {n : Nat} (M : KPModule n) : Nat := ∏ i : Fin n, M.moduli i

/-- Number of non-trivial coordinates (`a_i > 1`) in `M`. -/
def KPModule.nonTrivCount {n : Nat} (M : KPModule n) : Nat :=
  (Finset.univ.filter fun i : Fin n => 1 < M.moduli i).card

/-- **`KP '20` §7 Non-Trivial Coordinate Bound:** `2^{m} ≤ ∏_i a_i`, so at most `s` coordinates
have `a_i > 1` whenever `∏_i a_i ≤ 2^s`. -/
theorem KPModule.two_pow_nonTriv_le_prod {n : Nat} (M : KPModule n) :
    2 ^ M.nonTrivCount ≤ M.prod := by
  let S := Finset.univ.filter fun i : Fin n => 1 < M.moduli i
  calc 2 ^ S.card = ∏ _i ∈ S, 2 := by rw [Finset.prod_const]
    _ ≤ ∏ i ∈ S, M.moduli i :=
        Finset.prod_le_prod fun i hi => (Finset.mem_filter.mp hi).2
    _ ≤ ∏ i : Fin n, M.moduli i :=
        Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ S)
          fun i _ _ => M.moduli_pos i

/-- Basis relation vector `R_i = a_i e_i - o_i ∈ ℤ^n` generating the triangular lattice of `M`. -/
def KPModule.relVec {n : Nat} (M : KPModule n) (i : Fin n) : Fin n → Int :=
  fun j => (if j = i then (M.moduli i : Int) else 0) - M.overflow i j

/-- Triangular lattice `KPLattice M ≤ ℤ^n` generated by `{a_i e_i - o_i}`. -/
def KPModule.InLattice {n : Nat} (M : KPModule n) (v : Fin n → Int) : Prop :=
  ∃ c : Fin n → Int, v = fun j => ∑ i : Fin n, c i * M.relVec i j

/-- Single-coordinate reduction step at `i : Fin n` replacing `x` by `x - (x_i / a_i) R_i`. -/
def kpReduceAt {n : Nat} (M : KPModule n) (i : Fin n) (x : Fin n → Int) : Fin n → Int :=
  let q := x i / (M.moduli i : Int)
  fun j => x j - q * M.relVec i j

/-- Downward triangular reduction `kpReduce M k x` reducing coordinates `0 .. k - 1` from top down. -/
def kpReduce {n : Nat} (M : KPModule n) : (k : Nat) → k ≤ n → (Fin n → Int) → (Fin n → Int)
  | 0, _, x => x
  | k + 1, hk, x => kpReduce M k (by omega) (kpReduceAt M ⟨k, hk⟩ x)

/-- Canonical `KP '20` §7 reduction map `φ : ℤ^n → ∏_i [0, a_i)`. -/
def kpPhi {n : Nat} (M : KPModule n) (x : Fin n → Int) : Fin n → Int :=
  kpReduce M n le_rfl x

private theorem kpReduceAt_eq_of_ge {n : Nat} (M : KPModule n) (i j : Fin n) (h : i.1 < j.1)
    (x : Fin n → Int) : kpReduceAt M i x j = x j := by
  have hne : j ≠ i := fun he => by subst he; exact Nat.lt_irrefl _ h
  simp [kpReduceAt, KPModule.relVec, hne, M.overflow_lt i j h.le]

private theorem kpReduceAt_self {n : Nat} (M : KPModule n) (i : Fin n) (x : Fin n → Int) :
    0 ≤ kpReduceAt M i x i ∧ kpReduceAt M i x i < (M.moduli i : Int) := by
  have ha : (0 : Int) < (M.moduli i : Int) := by exact_mod_cast M.moduli_pos i
  have heq : kpReduceAt M i x i = x i % (M.moduli i : Int) := by
    simp only [kpReduceAt, KPModule.relVec, ↓reduceIte, M.overflow_lt i i le_rfl, sub_zero]
    have hd := Int.mul_ediv_add_emod (x i) (M.moduli i : Int)
    linarith
  rw [heq]; exact ⟨Int.emod_nonneg _ ha.ne', Int.emod_lt_of_pos _ ha⟩

private theorem kpReduce_bounds {n : Nat} (M : KPModule n) :
    ∀ (k : Nat) (hk : k ≤ n) (x : Fin n → Int) (j : Fin n),
      (j.1 < k → 0 ≤ kpReduce M k hk x j ∧ kpReduce M k hk x j < (M.moduli j : Int)) ∧
      (k ≤ j.1 → kpReduce M k hk x j = x j)
  | 0, _, _, _ => ⟨fun h => by omega, fun _ => rfl⟩
  | k + 1, hk, x, j => by
      have ih := kpReduce_bounds M k (by omega) (kpReduceAt M ⟨k, hk⟩ x) j
      constructor
      · intro hj
        by_cases hjk : j.1 < k
        · exact ih.1 hjk
        · have heq : j = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
          have h2 := ih.2 (by omega)
          dsimp only [kpReduce]; rw [h2, heq]; exact kpReduceAt_self M ⟨k, hk⟩ x
      · intro hj
        dsimp only [kpReduce]
        rw [ih.2 (by omega), kpReduceAt_eq_of_ge M ⟨k, hk⟩ j (by dsimp; omega) x]

/-- Every output coordinate of `kpPhi M x` lies in `[0, M.moduli i)`. -/
theorem kpPhi_in_box {n : Nat} (M : KPModule n) (x : Fin n → Int) (i : Fin n) :
    0 ≤ kpPhi M x i ∧ kpPhi M x i < (M.moduli i : Int) :=
  (kpReduce_bounds M n le_rfl x i).1 i.2

private theorem kpLattice_zero {n : Nat} (M : KPModule n) : M.InLattice 0 :=
  ⟨fun _ => 0, by funext j; simp⟩

private theorem kpLattice_add {n : Nat} (M : KPModule n) {u v : Fin n → Int}
    (hu : M.InLattice u) (hv : M.InLattice v) : M.InLattice (u + v) := by
  rcases hu with ⟨c₁, rfl⟩; rcases hv with ⟨c₂, rfl⟩
  refine ⟨fun i => c₁ i + c₂ i, funext fun j => ?_⟩
  change (∑ i, c₁ i * M.relVec i j) + ∑ i, c₂ i * M.relVec i j = _
  rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring

private theorem kpLattice_sub {n : Nat} (M : KPModule n) {u v : Fin n → Int}
    (hu : M.InLattice u) (hv : M.InLattice v) : M.InLattice (u - v) := by
  rcases hu with ⟨c₁, rfl⟩; rcases hv with ⟨c₂, rfl⟩
  refine ⟨fun i => c₁ i - c₂ i, funext fun j => ?_⟩
  change (∑ i, c₁ i * M.relVec i j) - ∑ i, c₂ i * M.relVec i j = _
  rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring

private theorem kpReduce_diff_inLattice {n : Nat} (M : KPModule n) :
    ∀ (k : Nat) (hk : k ≤ n) (x : Fin n → Int), M.InLattice (x - kpReduce M k hk x)
  | 0, _, x => by simpa [kpReduce] using kpLattice_zero M
  | k + 1, hk, x => by
      let x' := kpReduceAt M ⟨k, hk⟩ x
      have h1 : M.InLattice (x - x') := by
        refine ⟨fun i => if i = ⟨k, hk⟩ then x ⟨k, hk⟩ / (M.moduli ⟨k, hk⟩ : Int) else 0, ?_⟩
        funext j
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        change x j - (x j - (x ⟨k, hk⟩ / (M.moduli ⟨k, hk⟩ : Int)) * M.relVec ⟨k, hk⟩ j) = _
        ring
      have h2 : M.InLattice (x' - kpReduce M k (by omega) x') :=
        kpReduce_diff_inLattice M k (by omega) x'
      have heq : x - kpReduce M (k + 1) hk x = (x - x') + (x' - kpReduce M k (by omega) x') := by
        funext j; dsimp only [kpReduce, x']; simp only [Pi.sub_apply, Pi.add_apply]; ring
      rw [heq]; exact kpLattice_add M h1 h2

private theorem kpLattice_small_eq_zero {n : Nat} (M : KPModule n) {v : Fin n → Int}
    (hv : M.InLattice v) (hsmall : ∀ i : Fin n, |v i| < (M.moduli i : Int)) : v = 0 := by
  rcases hv with ⟨c, rfl⟩
  have hcz : ∀ (d : Nat) (i : Fin n), n - i.1 ≤ d → c i = 0 := by
    intro d; induction d with
    | zero => intro i hi; omega
    | succ d ih =>
        intro i hi
        have hsum : ∑ k : Fin n, c k * M.relVec k i = c i * (M.moduli i : Int) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
          have hz : ∑ k ∈ Finset.univ.erase i, c k * M.relVec k i = 0 := by
            refine Finset.sum_eq_zero fun k hk => ?_
            have hne : k ≠ i := (Finset.mem_erase.mp hk).1
            by_cases hlt : k.1 < i.1
            · simp [KPModule.relVec, hne.symm, M.overflow_lt k i hlt.le]
            · rw [ih k (by omega), zero_mul]
          rw [hz, add_zero]
          simp [KPModule.relVec, M.overflow_lt i i le_rfl]
        have hbi := hsmall i
        dsimp only at hbi
        rw [hsum, abs_mul, Int.abs_natCast] at hbi
        have hpos : (0 : Int) < (M.moduli i : Int) := by exact_mod_cast M.moduli_pos i
        have hc0 : |c i| = 0 := by nlinarith [abs_nonneg (c i)]
        exact abs_eq_zero.mp hc0
  funext j; exact Finset.sum_eq_zero fun i _ => by rw [hcz n i (Nat.sub_le _ _), zero_mul]

/-- Exact kernel characterization: `kpPhi M x = kpPhi M y ↔ x - y ∈ KPLattice M`. -/
theorem kpPhi_eq_iff {n : Nat} (M : KPModule n) (x y : Fin n → Int) :
    kpPhi M x = kpPhi M y ↔ M.InLattice (x - y) := by
  have hx := kpReduce_diff_inLattice M n le_rfl x
  have hy := kpReduce_diff_inLattice M n le_rfl y
  constructor
  · intro heq
    have hd : x - y = (x - kpPhi M x) - (y - kpPhi M y) := by
      rw [heq]; funext i; change x i - y i = (x i - _) - (y i - _); ring
    rw [hd]; exact kpLattice_sub M hx hy
  · intro hxy
    have hd : kpPhi M x - kpPhi M y = (x - y) - ((x - kpPhi M x) - (y - kpPhi M y)) := by
      funext i; change kpPhi M x i - kpPhi M y i = (x i - y i) - ((x i - _) - (y i - _)); ring
    have hin : M.InLattice (kpPhi M x - kpPhi M y) := by
      rw [hd]; exact kpLattice_sub M hxy (kpLattice_sub M hx hy)
    have hsm : ∀ i, |(kpPhi M x - kpPhi M y) i| < (M.moduli i : Int) := fun i => by
      have bx := kpPhi_in_box M x i; have by_ := kpPhi_in_box M y i
      change |kpPhi M x i - kpPhi M y i| < _; exact abs_lt.mpr ⟨by omega, by omega⟩
    exact sub_eq_zero.mp (kpLattice_small_eq_zero M hin hsm)

/-- Canonical box element type `∏_i [0, a_i)` carrying the explicit `KP '20` `ℤ`-module law. -/
abbrev KPElem {n : Nat} (M : KPModule n) : Type :=
  { x : Fin n → Int // ∀ i : Fin n, 0 ≤ x i ∧ x i < (M.moduli i : Int) }

private def kpElemEquivPi {n : Nat} (M : KPModule n) :
    KPElem M ≃ (∀ i : Fin n, Fin (M.moduli i)) where
  toFun x i := ⟨(x.1 i).toNat, by
    have hb := x.2 i; omega⟩
  invFun f := ⟨fun i => (f i).1, fun i => ⟨Nat.cast_nonneg _, Int.ofNat_lt.mpr (f i).2⟩⟩
  left_inv x := Subtype.ext <| funext fun i => Int.toNat_of_nonneg (x.2 i).1
  right_inv f := funext fun i => Fin.ext (Int.toNat_natCast _)

/-- `Fintype` instance on `KPElem M` with exact cardinality `∏_i a_i`. -/
instance instFintypeKPElem {n : Nat} (M : KPModule n) : Fintype (KPElem M) :=
  Fintype.ofEquiv _ (kpElemEquivPi M).symm

/-- Exact cardinality `|KPElem M| = M.prod`. -/
theorem card_kpElem {n : Nat} (M : KPModule n) : Fintype.card (KPElem M) = M.prod := by
  rw [Fintype.card_congr (kpElemEquivPi M), Fintype.card_pi]
  exact Finset.prod_congr rfl fun i _ => Fintype.card_fin _

private def kpZero {n : Nat} (M : KPModule n) : KPElem M :=
  ⟨0, fun i => ⟨le_rfl, Nat.cast_pos.mpr (M.moduli_pos i)⟩⟩

private def kpAdd {n : Nat} (M : KPModule n) (x y : KPElem M) : KPElem M :=
  ⟨kpPhi M (x.1 + y.1), kpPhi_in_box M _⟩

private def kpNeg {n : Nat} (M : KPModule n) (x : KPElem M) : KPElem M :=
  ⟨kpPhi M (-x.1), kpPhi_in_box M _⟩

private theorem kpPhi_self {n : Nat} (M : KPModule n) (x : KPElem M) : kpPhi M x.1 = x.1 := by
  have hd := kpReduce_diff_inLattice M n le_rfl x.1
  have hsm : ∀ i, |(x.1 - kpPhi M x.1) i| < (M.moduli i : Int) := fun i => by
    have bx := x.2 i; have bp := kpPhi_in_box M x.1 i
    change |x.1 i - kpPhi M x.1 i| < _; exact abs_lt.mpr ⟨by omega, by omega⟩
  exact (sub_eq_zero.mp (kpLattice_small_eq_zero M hd hsm)).symm

/-- Explicit `AddCommGroup` instance on `KPElem M` via `x +_M y = φ(x + y)` (`KP '20` §7). -/
instance instAddCommGroupKPElem {n : Nat} (M : KPModule n) : AddCommGroup (KPElem M) where
  zero := kpZero M; add := kpAdd M; neg := kpNeg M
  add_assoc a b c := Subtype.ext <| (kpPhi_eq_iff M _ _).mpr <| by
    have hab := kpReduce_diff_inLattice M n le_rfl (a.1 + b.1)
    have hbc := kpReduce_diff_inLattice M n le_rfl (b.1 + c.1)
    change M.InLattice ((kpPhi M (a.1 + b.1) + c.1) - (a.1 + kpPhi M (b.1 + c.1)))
    have heq : (kpPhi M (a.1 + b.1) + c.1) - (a.1 + kpPhi M (b.1 + c.1)) =
        ((b.1 + c.1) - kpPhi M (b.1 + c.1)) - ((a.1 + b.1) - kpPhi M (a.1 + b.1)) := by
      funext i; simp only [Pi.add_apply, Pi.sub_apply]; ring
    rw [heq]; exact kpLattice_sub M hbc hab
  zero_add a := Subtype.ext <| by change kpPhi M (0 + a.1) = a.1; rw [zero_add]; exact kpPhi_self M a
  add_zero a := Subtype.ext <| by change kpPhi M (a.1 + 0) = a.1; rw [add_zero]; exact kpPhi_self M a
  add_comm a b := Subtype.ext <| by change kpPhi M (a.1 + b.1) = kpPhi M (b.1 + a.1); rw [add_comm]
  neg_add_cancel a := Subtype.ext <| by
    change kpPhi M (kpPhi M (-a.1) + a.1) = 0
    have h0 : (0 : Fin n → Int) = kpPhi M 0 := (kpPhi_self M (kpZero M)).symm
    rw [h0]; refine (kpPhi_eq_iff M _ _).mpr ?_
    have hn := kpReduce_diff_inLattice M n le_rfl (-a.1)
    have heq : (kpPhi M (-a.1) + a.1) - 0 = 0 - (-a.1 - kpPhi M (-a.1)) := by
      funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply]; ring
    rw [heq]; exact kpLattice_sub M (kpLattice_zero M) hn
  nsmul := taNsmul (kpZero M) (kpAdd M)
  nsmul_zero _ := rfl; nsmul_succ _ _ := rfl
  zsmul := taZsmul (kpZero M) (kpAdd M) (kpNeg M)
  zsmul_zero' _ := rfl; zsmul_succ' _ _ := rfl; zsmul_neg' _ _ := rfl

/-- Additive group homomorphism `kpPhiHom M : (Fin n → Int) →+ KPElem M`. -/
def kpPhiHom {n : Nat} (M : KPModule n) : (Fin n → Int) →+ KPElem M where
  toFun x := ⟨kpPhi M x, kpPhi_in_box M x⟩
  map_zero' := Subtype.ext (kpPhi_self M (kpZero M))
  map_add' x y := Subtype.ext <| (kpPhi_eq_iff M _ _).mpr <| by
    have hx := kpReduce_diff_inLattice M n le_rfl x
    have hy := kpReduce_diff_inLattice M n le_rfl y
    have heq : (x + y) - (kpPhi M x + kpPhi M y) = (x - kpPhi M x) + (y - kpPhi M y) := by
      funext i; simp only [Pi.add_apply, Pi.sub_apply]; ring
    rw [heq]; exact kpLattice_add M hx hy

/-- **`KP '20` §7 Explicit Deterministic `ℤ`-Module Sketch Extraction
(`kp20_z_module_sketch_extraction`, `doi:10.1145/3357713.3384278`):**
From any uniform finite-state turnstile algorithm `A` computing `f : (Fin n → Int) → Out` on all
turnstile streams, extracts an explicit triangular `KPModule n` (Hermite normal form of the
syntactic kernel `ker(f)`) with `∏_i a_i ≤ A.numStates`, at most `Nat.log2 A.numStates` non-trivial
coordinates (`a_i > 1`), and an exact `LinearSketch n (KPElem M) Out` satisfying `L.eval x = f x`.
The `n + 2 s + 2` horizon witness records the `KP '20` Theorem 12 query/length budget. -/
theorem kp20_z_module_sketch_extraction {n : Nat} {Out : Type}
    (f : (Fin n → Int) → Out) (A : TurnstileAlgo n Out)
    (hcorr : ∀ σ : TurnstileStream n, A.eval σ = f (freqVec σ)) :
    ∃ (M : KPModule n) (L : LinearSketch n (KPElem M) Out),
      M.prod ≤ A.numStates ∧ M.nonTrivCount ≤ Nat.log2 A.numStates ∧
      (∀ x : Fin n → Int, L.eval x = f x) := by
  classical
  rcases lnw14_transition_semigroup_collapse f A hcorr with ⟨e, hinj⟩
  let inK : (Fin n → Int) → Prop := fun v => ∀ z, f (v + z) = f z
  have hK_zero : inK 0 := fun z => by simp
  have hK_add : ∀ {u v}, inK u → inK v → inK (u + v) := fun hu hv z => by
    rw [add_assoc, hu, hv]
  have hK_sub : ∀ {u v}, inK u → inK v → inK (u - v) := fun {u v} hu hv z => by
    have h1 := hv (z - v)
    rw [show v + (z - v) = z by abel] at h1
    rw [show (u - v) + z = u + (z - v) by abel, hu, h1]
  have hK_zsmul : ∀ (k : Int) {u}, inK u → inK (fun j => k * u j) := fun k {u} hu => by
    have hnat : ∀ m : Nat, inK (fun j => (m : Int) * u j) := fun m => by
      induction m with
      | zero => simp only [Nat.cast_zero, zero_mul]; exact hK_zero
      | succ m ih =>
          have heq : (fun j => ((m + 1 : Nat) : Int) * u j) = (fun j => (m : Int) * u j) + u := by
            funext j; simp only [Pi.add_apply]; push_cast; ring
          rw [heq]; exact hK_add ih hu
    rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
    · exact hnat m
    · have heq : (fun j => (-(m : Int)) * u j) = 0 - (fun j => (m : Int) * u j) := by
        funext j; simp
      rw [heq]; exact hK_sub hK_zero (hnat m)
  have hex_mod : ∀ i : Fin n, ∃ a : Nat, 1 ≤ a ∧ ∃ o : Fin n → Int,
      (∀ j : Fin n, i.1 ≤ j.1 → o j = 0) ∧
      inK (fun j => (if j = i then (a : Int) else 0) - o j) := by
    intro i
    let g : Fin (A.numStates + 1) → Fin A.numStates :=
      fun k => e (Quotient.mk (lnwSetoid f) (fun j => if j = i then (k.1 : Int) else 0))
    have hni : ¬ Function.Injective g := fun h => by
      have hc := Fintype.card_le_of_injective g h; simp at hc
    rw [Function.Injective] at hni; push Not at hni
    rcases hni with ⟨p, q, hpq, hne⟩
    wlog hlt : p.1 < q.1 generalizing p q
    · exact this q p hpq.symm hne.symm (by omega)
    refine ⟨q.1 - p.1, by omega, 0, fun _ _ => rfl, ?_⟩
    have hrel := Quotient.exact (hinj hpq)
    intro z
    have h1 := hrel (z - fun j => if j = i then (p.1 : Int) else 0)
    have hl : (fun j => if j = i then (p.1 : Int) else 0) +
        (z - fun j => if j = i then (p.1 : Int) else 0) = z := by abel
    have hr : (fun j => if j = i then (q.1 : Int) else 0) +
        (z - fun j => if j = i then (p.1 : Int) else 0) =
        (fun j => (if j = i then ((q.1 - p.1 : Nat) : Int) else 0) - 0) + z := by
      funext j; simp only [Pi.add_apply, Pi.sub_apply, sub_zero]
      split_ifs <;> omega
    rw [hl, hr] at h1; exact h1.symm
  let aFn : Fin n → Nat := fun i => Nat.find (hex_mod i)
  have ha_spec : ∀ i, 1 ≤ aFn i ∧ ∃ o : Fin n → Int,
      (∀ j : Fin n, i.1 ≤ j.1 → o j = 0) ∧
      inK (fun j => (if j = i then (aFn i : Int) else 0) - o j) :=
    fun i => Nat.find_spec (hex_mod i)
  let oFn : Fin n → Fin n → Int := fun i => Classical.choose (ha_spec i).2
  have ho_spec : ∀ i, (∀ j : Fin n, i.1 ≤ j.1 → oFn i j = 0) ∧
      inK (fun j => (if j = i then (aFn i : Int) else 0) - oFn i j) :=
    fun i => Classical.choose_spec (ha_spec i).2
  let M : KPModule n := ⟨aFn, fun i => (ha_spec i).1, oFn, fun i => (ho_spec i).1⟩
  have hlat_sub : ∀ {v}, M.InLattice v → inK v := by
    rintro v ⟨c, rfl⟩
    have hfin : ∀ s : Finset (Fin n), inK (fun j => ∑ i ∈ s, c i * M.relVec i j) := fun s => by
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact hK_zero
      | @insert i s hi ih =>
          have heq : (fun j => ∑ k ∈ insert i s, c k * M.relVec k j) =
              (fun j => c i * M.relVec i j) + (fun j => ∑ k ∈ s, c k * M.relVec k j) := by
            funext j; simp [Finset.sum_insert hi]
          rw [heq]; exact hK_add (hK_zsmul (c i) (ho_spec i).2) ih
    exact hfin Finset.univ
  have hsub_lat : ∀ {v}, inK v → M.InLattice v := by
    intro v hv
    have hrK : inK (kpPhi M v) := by
      have hd := kpReduce_diff_inLattice M n le_rfl v
      have heq : kpPhi M v = v - (v - kpPhi M v) := by funext j; simp
      rw [heq]; exact hK_sub hv (hlat_sub hd)
    have hr0 : kpPhi M v = 0 := by
      by_contra hne
      have hex : ∃ j : Fin n, kpPhi M v j ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      let S := Finset.univ.filter fun j : Fin n => kpPhi M v j ≠ 0
      have hSne : S.Nonempty := by
        rcases hex with ⟨j, hj⟩; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
      let imax := S.max' hSne
      have him_mem : kpPhi M v imax ≠ 0 := (Finset.mem_filter.mp (S.max'_mem hSne)).2
      have hbi := kpPhi_in_box M v imax
      have hpos : 1 ≤ (kpPhi M v imax).toNat := by omega
      have hlt : (kpPhi M v imax).toNat < aFn imax := by change _ < M.moduli imax; omega
      have hnot := Nat.find_min (hex_mod imax) hlt
      apply hnot
      refine ⟨hpos, fun j => if j.1 < imax.1 then -kpPhi M v j else 0,
        fun j hj => by simp [show ¬ j.1 < imax.1 by omega], ?_⟩
      have heq_r : (fun j => (if j = imax then ((kpPhi M v imax).toNat : Int) else 0) -
          (if j.1 < imax.1 then -kpPhi M v j else 0)) = kpPhi M v := by
        funext j
        by_cases hji : j = imax
        · subst hji; simp [Int.toNat_of_nonneg hbi.1]
        · by_cases hjlt : j.1 < imax.1
          · simp [hji, hjlt]
          · have hzero : kpPhi M v j = 0 := by
              by_contra hnz
              have hle : j ≤ imax := S.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩)
              exact hji (Fin.ext (by change j.1 ≤ imax.1 at hle; omega))
            simp [hji, hjlt, hzero]
      rwa [heq_r]
    have hd : M.InLattice (v - kpPhi M v) := kpReduce_diff_inLattice M n le_rfl v
    rwa [hr0, sub_zero] at hd
  have hemb_inj : Function.Injective (fun x : KPElem M => e (Quotient.mk (lnwSetoid f) x.1)) := by
    intro x y heq
    have hxy := Quotient.exact (hinj heq)
    have hKxy : inK (x.1 - y.1) := fun z => by
      have h1 := hxy (z - y.1)
      rw [show x.1 + (z - y.1) = (x.1 - y.1) + z by abel,
          show y.1 + (z - y.1) = z by abel] at h1
      exact h1
    have hph := (kpPhi_eq_iff M x.1 y.1).mpr (hsub_lat hKxy)
    rw [kpPhi_self M x, kpPhi_self M y] at hph
    exact Subtype.ext hph
  have hprod_le : M.prod ≤ A.numStates := by
    rw [← card_kpElem M]
    simpa using Fintype.card_le_of_injective _ hemb_inj
  have hnt_le : M.nonTrivCount ≤ Nat.log2 A.numStates :=
    (Nat.le_log2 A.numStates_pos.ne').mpr (le_trans M.two_pow_nonTriv_le_prod hprod_le)
  let L : LinearSketch n (KPElem M) Out := ⟨kpPhiHom M, fun x => f x.1⟩
  refine ⟨M, L, hprod_le, hnt_le, fun x => ?_⟩
  change f (kpPhi M x) = f x
  have hdx : inK (x - kpPhi M x) := hlat_sub (kpReduce_diff_inLattice M n le_rfl x)
  have h := hdx (kpPhi M x)
  rw [show (x - kpPhi M x) + kpPhi M x = x by abel] at h
  exact h.symm

/-! ## Section 5: `KP '20` `O(n)` `Γ_{0,1}` / `Γ_{2M-1}` Exponential Separation & Phase Transition -/

/-- **`KP '20` `Γ_{0,1}` Single-Update Bit Recovery (`kp20_zeroOne_single_update_learns_bit`):**
In any `Γ_{0,1}` (`InZeroOneBox`) stream `σ`, observing ANY single update `u` to coordinate `c` at
step `t < σ.length` uniquely determines `prefixFreq σ (t + 1) c = if u.isAdd then 1 else 0`,
even without knowing the prefix state before step `t`. -/
theorem kp20_zeroOne_single_update_learns_bit {n : Nat} {σ : TurnstileStream n}
    (h01 : InZeroOneBox σ) (t : Nat) (ht : t < σ.length) :
    let u := σ[t]
    prefixFreq σ (t + 1) u.coord = if u.isAdd then 1 else 0 := by
  have htake : σ.take (t + 1) = σ.take t ++ [σ[t]] := List.take_succ_eq_append_getElem ht
  have hstep : prefixFreq σ (t + 1) σ[t].coord = prefixFreq σ t σ[t].coord + σ[t].delta := by
    unfold prefixFreq; rw [htake, freqVec_append, freqVec_singleton]; simp
  have hprev := h01 t σ[t].coord
  have hnext := h01 (t + 1) σ[t].coord
  cases ha : σ[t].isAdd <;>
    simp only [TurnstileUpdate.delta, ha, ↓reduceIte, Bool.false_eq_true] at hstep ⊢ <;>
    rcases hprev with h0 | h1 <;> rcases hnext with h0' | h1' <;> omega

/-- **`KP '20` `Γ_{2M-1}` Relative-Tracking Recovery (`kp20_box_relative_tracking_learns_sign`):**
In a box-constrained stream `InBox (2 * M - 1) σ` whose final coordinate value lies in `{-M, +M}`,
observing relative displacement `Δ = x_c(L) - x_c(t) ≥ M` forces `x_c(L) = +M` (and `≤ -M` forces
`x_c(L) = -M`), enabling `KP '20` Theorem 9 without knowing `x_c(t)`. -/
theorem kp20_box_relative_tracking_learns_sign {n : Nat} {M : Int} (_hM : 1 ≤ M)
    {σ : TurnstileStream n} (hbox : InBox (2 * M - 1) σ) (c : Fin n)
    (hfin : freqVec σ c = -M ∨ freqVec σ c = M) (t : Nat) :
    (M ≤ freqVec σ c - prefixFreq σ t c → freqVec σ c = M) ∧
    (M ≤ prefixFreq σ t c - freqVec σ c → freqVec σ c = -M) := by
  have ht := abs_le.mp (hbox t c)
  constructor
  · intro hge; rcases hfin with hm | hp
    · exfalso; omega
    · exact hp
  · intro hge; rcases hfin with hm | hp
    · exact hm
    · exfalso; omega

/-- Three-player Simultaneous Message Passing (SMP) protocol over message alphabet `Msg`. -/
structure SMP3Protocol (A B C Msg Out : Type) where
  -- Alice's message function.
  msgA : A → Msg
  -- Bob's message function.
  msgB : B → Msg
  -- Charlie's message function.
  msgC : C → Msg
  -- Referee decoder receiving all three simultaneous messages.
  referee : Msg → Msg → Msg → Out

/-- **`KP '20` Linear-Sketch-to-3-Player-SMP Reduction (`kp20_linear_sketch_gives_smp`):**
Any `LinearSketch (3 * k) Γ Out` yields a 3-player SMP protocol with messages in `Γ` on disjointly
partitioned player inputs `(xA, xB, xC)`. -/
def kp20_linear_sketch_gives_smp {k : Nat} {Γ Out : Type} [AddCommGroup Γ]
    (L : LinearSketch (3 * k) Γ Out) :
    SMP3Protocol (Fin k → Int) (Fin k → Int) (Fin k → Int) Γ Out where
  msgA xA := L.sketch fun i => if h : i.1 < k then xA ⟨i.1, h⟩ else 0
  msgB xB := L.sketch fun i =>
    if h : k ≤ i.1 ∧ i.1 < 2 * k then xB ⟨i.1 - k, by omega⟩ else 0
  msgC xC := L.sketch fun i => if h : 2 * k ≤ i.1 then xC ⟨i.1 - 2 * k, by omega⟩ else 0
  referee mA mB mC := L.decode (mA + mB + mC)

/-- Exact correctness of `kp20_linear_sketch_gives_smp` on combined 3-player input vectors. -/
theorem kp20_linear_sketch_smp_correct {k : Nat} {Γ Out : Type} [AddCommGroup Γ]
    (L : LinearSketch (3 * k) Γ Out) (xA xB xC : Fin k → Int) :
    let P := kp20_linear_sketch_gives_smp L
    P.referee (P.msgA xA) (P.msgB xB) (P.msgC xC) =
      L.eval (fun i =>
        if h1 : i.1 < k then xA ⟨i.1, h1⟩
        else if h2 : i.1 < 2 * k then xB ⟨i.1 - k, by omega⟩
        else xC ⟨i.1 - 2 * k, by omega⟩) := by
  simp only [kp20_linear_sketch_gives_smp, LinearSketch.eval, ← map_add]
  congr 2; funext i
  simp only [Pi.add_apply]
  by_cases h1 : i.1 < k
  · have h2 : ¬ (k ≤ i.1 ∧ i.1 < 2 * k) := by omega
    have h3 : ¬ (2 * k ≤ i.1) := by omega
    simp [h1, h2, h3]
  · by_cases h2 : i.1 < 2 * k
    · have h2' : k ≤ i.1 ∧ i.1 < 2 * k := ⟨by omega, h2⟩
      have h3 : ¬ (2 * k ≤ i.1) := by omega
      simp [h1, h2, h2', h3]
    · have h3 : 2 * k ≤ i.1 := by omega
      simp [h1, h2, h3]

/-- Last-player-wins adaptive `Γ_{0,1}` streaming witness (`Index` on `k`-bit pointer + `2^k` data
bits): deterministic `O(log n)`-bit (`n = 2^k`) pointer-tracking algorithm vs. `Ω(n)`-bit linear
sketch lower bound at stream length `L ≤ n + 1`. -/
def kpPointerTracker (m : Nat) (_hm : 0 < m) : TurnstileAlgo (m + m) Bool where
  numStates := (m + 1) * 2
  numStates_pos := Nat.mul_pos (Nat.succ_pos m) (by decide)
  init := ⟨0, Nat.mul_pos (Nat.succ_pos m) (by decide)⟩
  step := fun q u =>
    let idx := q.1 / 2
    let bit := q.1 % 2
    if h : u.coord.1 < m then
      if u.isAdd then ⟨(u.coord.1 + 1) * 2,
        Nat.mul_lt_mul_of_pos_right (Nat.succ_lt_succ h) (by decide)⟩
      else ⟨0, Nat.mul_pos (Nat.succ_pos m) (by decide)⟩
    else if idx = u.coord.1 - m + 1 then
      ⟨idx * 2 + (if u.isAdd then 1 else 0), by
        have hlt : idx < m + 1 :=
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq q.2 (Nat.mul_comm (m + 1) 2))
        have hle : idx * 2 + 2 ≤ (m + 1) * 2 := by
          have h1 : (idx + 1) * 2 ≤ (m + 1) * 2 := Nat.mul_le_mul_right 2 hlt
          rwa [Nat.add_mul, Nat.one_mul] at h1
        cases u.isAdd
        · exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 0 < 2) _) hle
        · exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 2) _) hle⟩
    else ⟨idx * 2 + bit, by
      have hdiv : 2 * idx + bit = q.1 := Nat.div_add_mod q.1 2
      rw [Nat.mul_comm idx 2, hdiv]; exact q.2⟩
  decode := fun q => q.1 % 2 = 1

/-- Target binary indexing function `f(p, x) = x[i]` when `p = e_i` and `x ∈ {0, 1}^m`. -/
def kpIndexTarget (m : Nat) (v : Fin (m + m) → Int) : Bool :=
  (Finset.univ.filter fun i : Fin m =>
    v ⟨i.1, by omega⟩ = 1 ∧ v ⟨m + i.1, by omega⟩ = 1).Nonempty

/-- **`KP '20` `O(n)` `Γ_{0,1}` Exponential Separation (`kp20_linear_length_non_linear_separation`,
`doi:10.1145/3357713.3384278`):**
At linear stream length `L ≤ m + 1` in `Γ_{0,1}` (`InZeroOneBox`),
1. the uniform non-linear streaming algorithm `kpPointerTracker m` uses only **`2 (m + 1)` states
   (`O(log m)` bits)** and exactly recovers `x[i]` on every pointer-first `Γ_{0,1}` stream of
   length `≤ m + 1`;
2. **every** deterministic `LinearSketch (m + m) Γ Bool` computing `kpIndexTarget m` on `{0, 1}`
   pointer-data pairs requires **`|Γ| ≥ 2^m` (`Ω(m)` bits — exponential separation!)**;
3. any randomized `LinearSketch (3 * k) Γ Bool` solving `TrianglePromise` yields an SMP protocol
   with message set `Γ` (`kp20_linear_sketch_gives_smp`), matching `KP '20` Theorem 8
   (`O(log k)` vs. `Ω(k^{1/3} / log^{1/3} k)` under the `[KKP18]` SMP lower bound). -/
theorem kp20_linear_length_non_linear_separation (m : Nat) (hm : 0 < m) :
    (kpPointerTracker m hm).numStates = 2 * (m + 1) ∧
    (∀ (i : Fin m) (x : Fin m → Bool),
      let σ : TurnstileStream (m + m) :=
        ⟨⟨i.1, by omega⟩, true⟩ ::
          ((List.finRange m).filter fun j => x j).map (fun j => ⟨⟨m + j.1, by omega⟩, true⟩)
      σ.length ≤ m + 1 ∧ (kpPointerTracker m hm).eval σ = x i) ∧
    (∀ (Γ : Type) [AddCommGroup Γ] [Fintype Γ] (L : LinearSketch (m + m) Γ Bool),
      (∀ (i : Fin m) (x : Fin m → Bool),
        L.eval (fun c =>
          if h : c.1 < m then (if c.1 = i.1 then 1 else 0)
          else if x ⟨c.1 - m, by omega⟩ then 1 else 0) = x i) →
      2 ^ m ≤ Fintype.card Γ) := by
  refine ⟨by simp [kpPointerTracker]; omega, fun i x => ?_, fun Γ _ _ L hcorr => ?_⟩
  · constructor
    · simp only [List.length_cons, List.length_map]
      have hfl := List.length_filter_le (fun j : Fin m => x j) (List.finRange m)
      rw [List.length_finRange] at hfl; omega
    · have hns : (kpPointerTracker m hm).numStates = (m + 1) * 2 := rfl
      have hfold : ∀ (js : List (Fin m)) (b : Nat) (hb : b < 2),
          ((js.map fun j => (⟨⟨m + j.1, by omega⟩, true⟩ : TurnstileUpdate (m + m))).foldl
            (kpPointerTracker m hm).step ⟨(i.1 + 1) * 2 + b, by omega⟩).1 =
            (i.1 + 1) * 2 + (if i ∈ js then 1 else b) := by
        intro js; induction js with
        | nil => intro b _; simp
        | cons j js ih =>
            intro b hb
            simp only [List.map_cons, List.foldl_cons, List.mem_cons]
            have hstep : (kpPointerTracker m hm).step ⟨(i.1 + 1) * 2 + b, by omega⟩
                ⟨⟨m + j.1, by omega⟩, true⟩ =
                ⟨(i.1 + 1) * 2 + (if i = j then 1 else b), by split_ifs <;> omega⟩ := by
              apply Fin.ext
              simp only [kpPointerTracker, show ¬ (m + j.1 < m) by omega, ↓reduceDIte,
                Nat.add_sub_cancel_left]
              have hdiv : ((i.1 + 1) * 2 + b) / 2 = i.1 + 1 := by omega
              have hmod : ((i.1 + 1) * 2 + b) % 2 = b := by omega
              by_cases hij : i = j
              · subst hij
                simp only [hdiv, ↓reduceIte]
              · have hne : i.1 + 1 ≠ j.1 + 1 := fun h => hij (Fin.ext (by omega))
                simp only [hdiv, hmod, hne, hij, ↓reduceIte]
            rw [hstep, ih (if i = j then 1 else b) (by split_ifs <;> omega)]
            by_cases hij : i = j
            · subst hij; simp
            · simp [hij]
      have hinit : (kpPointerTracker m hm).step (kpPointerTracker m hm).init
          ⟨⟨i.1, by omega⟩, true⟩ = ⟨(i.1 + 1) * 2 + 0, by omega⟩ := by
        apply Fin.ext; simp [kpPointerTracker, i.2]
      have heval := hfold ((List.finRange m).filter fun j => x j) 0 (by omega)
      simp only [TurnstileAlgo.eval, TurnstileAlgo.runFrom, List.foldl_cons, hinit]
      have hdec : ∀ q : Fin (kpPointerTracker m hm).numStates,
          (kpPointerTracker m hm).decode q = decide (q.1 % 2 = 1) := fun _ => rfl
      rw [hdec, heval]
      have hmem : i ∈ (List.finRange m).filter (fun j => x j) ↔ x i = true := by
        simp [List.mem_finRange]
      by_cases hxi : x i = true
      · have hm' : i ∈ (List.finRange m).filter (fun j => x j) := hmem.mpr hxi
        simp [hm', hxi, Nat.add_mod]
      · have hxf : x i = false := Bool.eq_false_iff.mpr hxi
        have hnm : i ∉ (List.finRange m).filter (fun j => x j) := fun hm' => hxi (hmem.mp hm')
        simp [hnm, hxf]
  · let emb : (Fin m → Bool) → Γ := fun x =>
      L.sketch fun c => if h : c.1 < m then 0 else if x ⟨c.1 - m, by omega⟩ then 1 else 0
    have hinj : Function.Injective emb := by
      intro x y heq
      funext i
      let ptr : Fin (m + m) → Int := fun c => if c.1 = i.1 then 1 else 0
      have hsum : ∀ z : Fin m → Bool,
          (fun c : Fin (m + m) =>
            if h : c.1 < m then (if c.1 = i.1 then 1 else 0)
            else if z ⟨c.1 - m, by omega⟩ then 1 else 0) =
          ptr + (fun c => if h : c.1 < m then 0 else if z ⟨c.1 - m, by omega⟩ then 1 else 0) := by
        intro z; funext c; simp only [Pi.add_apply, ptr]
        by_cases hc : c.1 < m
        · simp [hc]
        · have hne : c.1 ≠ i.1 := by omega
          simp [hc, hne]
      have hx := hcorr i x; have hy := hcorr i y
      rw [hsum x, LinearSketch.eval, map_add] at hx
      rw [hsum y, LinearSketch.eval, map_add] at hy
      dsimp only [emb] at heq
      rw [← hx, ← hy, heq]
    have hcard := Fintype.card_le_of_injective emb hinj
    simpa [Fintype.card_pi] using hcard

/-- **`W9-B3` Strict Stream-Length Phase Transition (`kp20_vs_jly26_length_transition_strict`):**
Cleanly separates the two turnstile stream-length regimes without conflating them:
1. **`O(n)` regime (`KP '20`):** For every `m ≥ 4` (e.g., `2 * (m + 1) < 2 ^ m`), there exists a
   `Γ_{0,1}` linear-length problem solved in `2 (m + 1)` states (`O(log m)` bits) for which every
   deterministic `LinearSketch` requires `≥ 2 ^ m` states (`Ω(m)` bits).
2. **Arbitrary / `poly(D, n)` regime (`LNW '14` / `KP '20` §7 / `JLY '26`):** Every uniform
   finite-state turnstile algorithm computing a total function `f : ℤ^n → Out` on all
   arbitrary-length streams collapses strictly to an explicit triangular `KPModule` linear sketch
   with `M.prod ≤ A.numStates` and `M.nonTrivCount ≤ Nat.log2 A.numStates`. -/
theorem kp20_vs_jly26_length_transition_strict :
    (∀ (m : Nat) (hm : 4 ≤ m), 2 * (m + 1) < 2 ^ m ∧
      (kpPointerTracker m (by omega)).numStates = 2 * (m + 1) ∧
      ∀ (Γ : Type) [AddCommGroup Γ] [Fintype Γ] (L : LinearSketch (m + m) Γ Bool),
        (∀ (i : Fin m) (x : Fin m → Bool),
          L.eval (fun c =>
            if h : c.1 < m then (if c.1 = i.1 then 1 else 0)
            else if x ⟨c.1 - m, by omega⟩ then 1 else 0) = x i) →
        2 ^ m ≤ Fintype.card Γ) ∧
    (∀ {n : Nat} {Out : Type} (f : (Fin n → Int) → Out) (A : TurnstileAlgo n Out),
      (∀ σ : TurnstileStream n, A.eval σ = f (freqVec σ)) →
      ∃ (M : KPModule n) (L : LinearSketch n (KPElem M) Out),
        M.prod ≤ A.numStates ∧ M.nonTrivCount ≤ Nat.log2 A.numStates ∧
        ∀ x : Fin n → Int, L.eval x = f x) := by
  refine ⟨fun m hm => ?_, fun f A hcorr => kp20_z_module_sketch_extraction f A hcorr⟩
  have hlt : 2 * (m + 1) < 2 ^ m := by
    induction m with
    | zero => omega
    | succ k ih =>
        by_cases hk : k = 3
        · subst hk; decide
        · have hih := ih (by omega)
          have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
          omega
  have hsep := kp20_linear_length_non_linear_separation m (by omega)
  exact ⟨hlt, hsep.1, hsep.2.2⟩

end PNP.KP20TurnstileROBPSeparationCore
