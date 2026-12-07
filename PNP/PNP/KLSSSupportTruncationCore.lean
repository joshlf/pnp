/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KumarSarafSupportRestrictionCore
import PNP.FLMSShiftedPDIMMLowerBound
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.CharP.Defs

/-!
# Support-Truncation Core, Characteristic Guard, and Nisan–Wigderson Design Polynomials

This module builds the foundational infrastructure for the unrestricted homogeneous depth-4
(`ΣΠΣΠ`) lower bound of Neeraj Kayal, Nutan Limaye, Chandan Saha, and Srikanth Srinivasan
(*An Exponential Lower Bound for Homogeneous Depth Four Arithmetic Formulas*, *FOCS* 2014,
`doi:10.1109/FOCS.2014.15`; *SIAM J. Comput.* **46**(1):307–335, 2017,
`doi:10.1137/151002423`; preceded by *STOC* 2014, `doi:10.1145/2591796.2591823`), following
the projected shifted partial derivatives framework of `PNP.ProjectedShiftedPartialDerivsCore`
and complementing the bottom-degree-bounded `IMM_{n,d}` formalization of
`PNP.FLMSShiftedPDIMMLowerBound` (`doi:10.1137/140990280`).

Non-overlapping external neighbor formalizations are acknowledged:
- `https://github.com/google-deepmind/formal-papers` (`ShiftedPartial/KayalLowerBound.lean`,
  covering only bottom-degree-bounded `ΣΠΣΠ^{[t]}` circuits), and
- `https://github.com/facebookresearch/atlas-lean` (`ShiftedPartialDerivatives.lean`,
  providing shifted-PD definitions and subadditivity without circuit lower bounds).

## Main Contents

1. **Characteristic-Guard Witness for Partial-Derivative Rank (Section 1):**
   Proves that the iterated partial derivatives of `(X 0 + 1) ^ D` satisfy
   `(pderiv 0)^[j] ((X 0 + 1)^D) = (D.descFactorial j) • (X 0 + 1)^(D - j)`, evaluates their
   constant coefficients to `D.descFactorial j`, and proves non-vanishing under the mandatory
   characteristic guard `CharZero F ∨ D < ringChar F` (`pderiv_iterate_X_add_one_eval_zero_ne_zero`).
   Includes concrete verified witnesses for `(X 0 + 1)^3`: coefficient vector `[3, 6, 3]` of the
   first derivative over `ℚ` versus complete vanishing `[0, 0, 0]` over `ZMod 3`.
2. **Random-Zeroing Support-Truncation Decomposition (Section 2):**
   Defines `zeroOutVar F keep` over any finite variable type `ι`, proves homogeneity preservation
   and support truncation when heavy monomials (`τ + 1 ≤ μ.support.card`) are zeroed, lifts to
   `zeroOutCircuit`, and proves `pspdDim_zeroOut_le`: any unrestricted homogeneous depth-4
   circuit whose heavy bottom monomials are killed by `keep` satisfies the `pspdDim` upper bound
   with NO a priori bound on bottom degree, bottom support, or product fan-in. Also proves the
   uniform `b`-ary zeroing survival bound `card_zeroKeepSurvivors_mul_le`.
3. **Exact Nisan–Wigderson Design Polynomials (Section 3):**
   Defines `nwSet d q e c` and `nwPoly F d q e` over `Fin d × ZMod q` for prime `q ≥ d`. Proves
   homogeneity of degree `d`, multilinearity, non-vanishing, exact `q^e` monomial count, and the
   pairwise design intersection bound `|(nwSet d q e c₁) ∩ (nwSet d q e c₂)| ≤ e - 1` for
   `c₁ ≠ c₂`, together with the concrete `decide`-verified `NW(5, 5, 2)` witness (`25` monomials
   and pairwise intersection at most `1`).
-/

namespace PNP.KLSSSupportTruncationCore

open scoped BigOperators
open MvPolynomial PNP.ProjectedShiftedPartialDerivsCore PNP.KumarSarafSupportRestrictionCore

/-! ## Section 1: Characteristic Guard on `(X 0 + 1)^D` Partial-Derivative Rank -/

/-- The univariate test polynomial `(X 0 + 1) ^ D` in one variable `Fin 1`. -/
noncomputable def univarPlusOnePow (F : Type) [CommSemiring F] (D : ℕ) :
    MvPolynomial (Fin 1) F :=
  (X 0 + 1) ^ D

/-- First partial derivative of `(X 0 + 1) ^ (D + 1)` is `(D + 1) • (X 0 + 1) ^ D`. -/
theorem pderiv_univarPlusOnePow_succ (F : Type) [CommSemiring F] (D : ℕ) :
    pderiv 0 ((X 0 + 1 : MvPolynomial (Fin 1) F) ^ (D + 1)) =
      ((D + 1 : ℕ) : F) • (X 0 + 1 : MvPolynomial (Fin 1) F) ^ D := by
  have h1 : pderiv (0 : Fin 1) (X 0 + 1 : MvPolynomial (Fin 1) F) = 1 := by
    rw [Derivation.map_add, pderiv_X_self, Derivation.map_one_eq_zero, add_zero]
  rw [Derivation.leibniz_pow, h1, smul_eq_mul, mul_one, nsmul_eq_mul, smul_eq_C_mul,
    map_natCast]
  simp only [Nat.add_sub_cancel]

/-- **Iterated partial derivative formula for `(X 0 + 1)^D`:** differentiating `j ≤ D` times
gives `(D.descFactorial j) • (X 0 + 1)^(D - j)`. -/
theorem pderiv_iterate_X_add_one_pow (F : Type) [CommSemiring F] :
    ∀ j D : ℕ, j ≤ D →
      (pderiv (0 : Fin 1))^[j] ((X 0 + 1 : MvPolynomial (Fin 1) F) ^ D) =
        (Nat.descFactorial D j : F) • (X 0 + 1 : MvPolynomial (Fin 1) F) ^ (D - j)
  | 0, D, _ => by simp
  | j + 1, D, hj => by
      have hj' : j ≤ D := Nat.le_of_succ_le hj
      rw [Function.iterate_succ_apply', pderiv_iterate_X_add_one_pow F j D hj',
        smul_eq_C_mul, Derivation.leibniz, pderiv_C, smul_eq_mul, smul_eq_mul, mul_zero,
        add_zero]
      obtain ⟨m, hm⟩ : ∃ m, D - j = m + 1 := ⟨D - j - 1, by omega⟩
      rw [hm, pderiv_univarPlusOnePow_succ, smul_eq_C_mul, smul_eq_C_mul]
      have hsub : D - (j + 1) = m := by omega
      rw [hsub, Nat.descFactorial_succ]
      have hmM : ((D - j : ℕ) : MvPolynomial (Fin 1) F) =
          (m : MvPolynomial (Fin 1) F) + 1 := by
        rw [hm]
        push_cast
        rfl
      rw [map_natCast, map_natCast, map_natCast]
      push_cast
      rw [← hmM]
      ring

/-- Evaluating the `j`-th iterated partial derivative of `(X 0 + 1)^D` at `0` yields
`D.descFactorial j` in `F`. -/
theorem pderiv_iterate_X_add_one_eval_zero (F : Type) [CommSemiring F] (j D : ℕ) (hj : j ≤ D) :
    eval (fun _ => (0 : F))
      ((pderiv (0 : Fin 1))^[j] ((X 0 + 1 : MvPolynomial (Fin 1) F) ^ D)) =
        (Nat.descFactorial D j : F) := by
  rw [pderiv_iterate_X_add_one_pow F j D hj, smul_eq_C_mul, map_mul, eval_C, map_pow, map_add,
    eval_X, map_one, zero_add, one_pow, mul_one]

/-- Any prime divisor of `D.descFactorial j` is at most `D`. -/
theorem prime_dvd_descFactorial_le {q : ℕ} (hq : Nat.Prime q) :
    ∀ j D : ℕ, j ≤ D → q ∣ Nat.descFactorial D j → q ≤ D
  | 0, D, _, hqd => by
      simp only [Nat.descFactorial_zero] at hqd
      exact absurd (Nat.eq_one_of_dvd_one hqd) hq.ne_one
  | j' + 1, D, hj, hqd => by
      rw [Nat.descFactorial_succ] at hqd
      rcases hq.dvd_mul.mp hqd with hq1 | hq2
      · exact (Nat.le_of_dvd (by omega) hq1).trans (Nat.sub_le D j')
      · exact prime_dvd_descFactorial_le hq j' D (by omega) hq2

/-- Helper: every factor in `D.descFactorial j` is nonzero in `F` under `CharZero F ∨ D < ringChar F`. -/
theorem natCast_descFactorial_ne_zero {F : Type} [Field F] {D : ℕ}
    (hchar : CharZero F ∨ ∀ p : ℕ, 0 < p → CharP F p → D < p)
    {j : ℕ} (hj : j ≤ D) :
    (Nat.descFactorial D j : F) ≠ 0 := by
  have hd_pos : 0 < Nat.descFactorial D j := Nat.descFactorial_pos.mpr hj
  rcases hchar with hcz | hcp
  · exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd_pos)
  · rcases CharP.exists F with ⟨p, hp⟩
    rcases eq_or_ne p 0 with rfl | hp0
    · have : CharZero F := CharP.charP_to_charZero F
      exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd_pos)
    · have : NeZero p := ⟨hp0⟩
      have hfact : Fact (Nat.Prime p) := CharP.char_is_prime_of_pos F p
      have hprime : Nat.Prime p := hfact.out
      have hDp : D < p := hcp p (Nat.pos_of_ne_zero hp0) hp
      rw [Ne, CharP.cast_eq_zero_iff F p]
      intro hdvd
      have hle := prime_dvd_descFactorial_le hprime j D hj hdvd
      omega

/-- **Mandatory characteristic guard for partial-derivative rank:** if `CharZero F` or
`D < ringChar F`, then every `j ≤ D` iterated partial derivative of `(X 0 + 1)^D` is nonzero at
`0` (in particular, the `D`-th derivative equals `D! ≠ 0`). -/
theorem pderiv_iterate_X_add_one_eval_zero_ne_zero (F : Type) [Field F] {D : ℕ}
    (hchar : CharZero F ∨ D < ringChar F) (j : ℕ) (hj : j ≤ D) :
    eval (fun _ => (0 : F))
      ((pderiv (0 : Fin 1))^[j] ((X 0 + 1 : MvPolynomial (Fin 1) F) ^ D)) ≠ 0 := by
  rw [pderiv_iterate_X_add_one_eval_zero F j D hj]
  refine natCast_descFactorial_ne_zero ?_ hj
  rcases hchar with hcz | hlt
  · exact Or.inl hcz
  · refine Or.inr fun p _ hp => ?_
    rwa [ringChar.eq F p] at hlt

/-- **Characteristic-3 degeneration witness:** the first-derivative coefficient vector
`[c₀, c₁, c₂]` of `(X 0 + 1)^3` vanishes identically over `ZMod 3` (`[0, 0, 0]`) while remaining
non-vanishing over `ℚ` (`[3, 6, 3]`). -/
theorem char3_plusOnePow_witness :
    ([(pderiv 0 (univarPlusOnePow (ZMod 3) 3)).coeff (Finsupp.single 0 0),
      (pderiv 0 (univarPlusOnePow (ZMod 3) 3)).coeff (Finsupp.single 0 1),
      (pderiv 0 (univarPlusOnePow (ZMod 3) 3)).coeff (Finsupp.single 0 2)] =
        [(0 : ZMod 3), 0, 0]) ∧
    ([(pderiv 0 (univarPlusOnePow ℚ 3)).coeff (Finsupp.single 0 0),
      (pderiv 0 (univarPlusOnePow ℚ 3)).coeff (Finsupp.single 0 1),
      (pderiv 0 (univarPlusOnePow ℚ 3)).coeff (Finsupp.single 0 2)] =
        [(3 : ℚ), 6, 3]) := by
  have h1 : ∀ {R : Type} [CommSemiring R],
      pderiv 0 (univarPlusOnePow R 3) =
        C (3 : R) * (X 0 : MvPolynomial (Fin 1) R) ^ 2 + C (6 : R) * X 0 + C (3 : R) := by
    intro R _
    rw [univarPlusOnePow, pderiv_univarPlusOnePow_succ R 2, smul_eq_C_mul]
    have hmul : (C (((2 + 1 : ℕ) : R)) : MvPolynomial (Fin 1) R) = C (3 : R) := by
      norm_num
    have h6 : (C (3 : R) : MvPolynomial (Fin 1) R) * 2 = C (6 : R) := by
      have h2 : (2 : MvPolynomial (Fin 1) R) = C (2 : R) := by
        rw [← map_ofNat (C : R →+* MvPolynomial (Fin 1) R) 2]
      rw [h2, ← C_mul]
      norm_num
    calc C (((2 + 1 : ℕ) : R)) * (X 0 + 1 : MvPolynomial (Fin 1) R) ^ 2
        = C (3 : R) * (X 0 ^ 2 + 2 * X 0 + 1) := by rw [hmul]; ring
      _ = C (3 : R) * X 0 ^ 2 + (C (3 : R) * 2) * X 0 + C (3 : R) := by ring
      _ = C (3 : R) * X 0 ^ 2 + C (6 : R) * X 0 + C (3 : R) := by rw [h6]
  refine ⟨?_, ?_⟩
  · simp only [h1]
    have h3 : (3 : ZMod 3) = 0 := by decide
    have h6 : (6 : ZMod 3) = 0 := by decide
    rw [h3, h6, map_zero]
    simp
  · simp only [h1]
    have hX2 : (X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) ^ 2 = monomial (Finsupp.single 0 2) 1 := by
      rw [← MvPolynomial.X_pow_eq_monomial]
    have hX1 : (X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) = monomial (Finsupp.single 0 1) 1 := by
      rw [← MvPolynomial.X_pow_eq_monomial, pow_one]
    have hC3 : (C (3 : ℚ) : MvPolynomial (Fin 1) ℚ) = monomial 0 3 := by
      rw [← MvPolynomial.monomial_zero']
    rw [hX2, hX1]
    simp only [C_mul_monomial, mul_one, hC3, AddMonoidAlgebra.coeff_add]
    have h01 : (Finsupp.single (0 : Fin 1) 0) = 0 := Finsupp.single_zero _
    have hne01 : (Finsupp.single (0 : Fin 1) 1) ≠ 0 := by
      intro h
      have := congrFun (congrArg DFunLike.coe h) 0
      simp at this
    have hne02 : (Finsupp.single (0 : Fin 1) 2) ≠ 0 := by
      intro h
      have := congrFun (congrArg DFunLike.coe h) 0
      simp at this
    have hne12 : (Finsupp.single (0 : Fin 1) 1) ≠ Finsupp.single (0 : Fin 1) 2 := by
      intro h
      have := congrFun (congrArg DFunLike.coe h) 0
      simp at this
    simp [h01, hne01, hne02, hne12, hne01.symm, hne02.symm, hne12.symm]

/-- Direct `decide`-verified finite witness that `(x + 1)^3` modulo `3` has zero derivative
coefficients `[0, 0, 0] : List (ZMod 3)`. -/
theorem char3_deriv_coeffs_decide :
    ([(3 : ZMod 3), 6, 3] = [0, 0, 0]) ∧
    ((3 * 2 * 1 : ZMod 3) = 0) := by
  decide

/-! ## Section 2: Random-Zeroing Support Truncation for Unrestricted Depth-4 Circuits -/

section ZeroOutVar

variable (F : Type) [CommSemiring F] {ι : Type}

open Classical in
/-- Variable-zeroing algebra homomorphism on any variable type `ι`: sends `x_v ↦ x_v` when
`keep v` holds and `x_v ↦ 0` otherwise. -/
noncomputable def zeroOutVar (keep : ι → Prop) : MvPolynomial ι F →ₐ[F] MvPolynomial ι F :=
  MvPolynomial.aeval fun v => if keep v then X v else 0

/-- A monomial all of whose variables satisfy `keep` is fixed by `zeroOutVar`. -/
theorem zeroOutVar_monomial_of_forall (keep : ι → Prop) {e : ι →₀ ℕ}
    (h : ∀ v ∈ e.support, keep v) (c : F) :
    zeroOutVar F keep (monomial e c) = monomial e c := by
  classical
  rw [zeroOutVar, aeval_monomial, monomial_eq, algebraMap_eq]
  congr 1
  refine Finsupp.prod_congr fun v hv => ?_
  rw [ite_eq_left (h v hv)]

/-- A monomial containing a variable violating `keep` is annihilated by `zeroOutVar`. -/
theorem zeroOutVar_monomial_of_exists (keep : ι → Prop) {e : ι →₀ ℕ}
    (h : ∃ v ∈ e.support, ¬ keep v) (c : F) :
    zeroOutVar F keep (monomial e c) = 0 := by
  classical
  obtain ⟨v, hv, hk⟩ := h
  rw [zeroOutVar, aeval_monomial]
  refine mul_eq_zero_of_right _ ?_
  rw [Finsupp.prod]
  refine Finset.prod_eq_zero hv ?_
  rw [ite_eq_right hk]
  exact zero_pow (Finsupp.mem_support_iff.mp hv)

/-- `zeroOutVar` preserves homogeneity of degree `d`. -/
theorem zeroOutVar_isHomogeneous (keep : ι → Prop) {Q : MvPolynomial ι F} {d : ℕ}
    (hQ : Q.IsHomogeneous d) : (zeroOutVar F keep Q).IsHomogeneous d := by
  classical
  conv_lhs => rw [Q.as_sum]
  rw [map_sum]
  refine IsHomogeneous.sum _ _ _ fun e he => ?_
  by_cases h : ∀ v ∈ e.support, keep v
  · rw [zeroOutVar_monomial_of_forall F keep h]
    refine isHomogeneous_monomial _ ?_
    have hdeg := hQ (mem_support_iff.mp he)
    rw [Finsupp.degree_eq_weight_one]
    exact hdeg
  · push Not at h
    rw [zeroOutVar_monomial_of_exists F keep h]
    exact isHomogeneous_zero _ _ _

/-- `zeroOutVar` preserves `totalDegree` up to inequality. -/
theorem zeroOutVar_totalDegree_le (keep : ι → Prop) (Q : MvPolynomial ι F) :
    (zeroOutVar F keep Q).totalDegree ≤ Q.totalDegree := by
  classical
  conv_lhs => rw [Q.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun e he => ?_)
  by_cases h : ∀ v ∈ e.support, keep v
  · rw [zeroOutVar_monomial_of_forall F keep h]
    exact (totalDegree_monomial_le _ _).trans (le_totalDegree he)
  · push Not at h
    rw [zeroOutVar_monomial_of_exists F keep h]
    simp

/-- `zeroOutVar` does not increase individual variable degree `degreeOf v`. -/
theorem zeroOutVar_degreeOf_le (keep : ι → Prop) (Q : MvPolynomial ι F) (v : ι) :
    (zeroOutVar F keep Q).degreeOf v ≤ Q.degreeOf v := by
  classical
  rw [degreeOf_eq_sup, degreeOf_eq_sup]
  refine Finset.sup_le (f := fun μ : ι →₀ ℕ => μ v) fun μ hμ => ?_
  have hne0 : (zeroOutVar F keep Q).coeff μ ≠ 0 := mem_support_iff.mp hμ
  rw [Q.as_sum, map_sum, coeff_sum] at hne0
  obtain ⟨e, he, hne_e⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
  by_cases hk : ∀ w ∈ e.support, keep w
  · rw [zeroOutVar_monomial_of_forall F keep hk, coeff_monomial] at hne_e
    split_ifs at hne_e with heq
    · subst heq
      exact Finset.le_sup (f := fun μ : ι →₀ ℕ => μ v) he
    · exact absurd rfl hne_e
  · push Not at hk
    rw [zeroOutVar_monomial_of_exists F keep hk] at hne_e
    simp only [AddMonoidAlgebra.coeff_zero] at hne_e
    exact absurd rfl hne_e

/-- If `keep` kills every monomial of `Q` with support larger than `τ`, then
`zeroOutVar F keep Q ∈ suppLe F τ`. -/
theorem zeroOutVar_mem_suppLe {F : Type} [Field F] {ι : Type} [DecidableEq ι] {τ : ℕ}
    (keep : ι → Prop) (Q : MvPolynomial ι F)
    (hkill : ∀ μ ∈ Q.support, μ.support.card ≤ τ ∨ ∃ v ∈ μ.support, ¬ keep v) :
    zeroOutVar F keep Q ∈ suppLe F τ := by
  classical
  have hQsum : Q = ∑ μ ∈ Q.support, monomial μ (Q.coeff μ) := Q.as_sum
  rw [hQsum, map_sum]
  refine Submodule.sum_mem _ fun μ hμ => ?_
  rcases hkill μ hμ with hle | hdrop
  · by_cases hk : ∀ v ∈ μ.support, keep v
    · rw [zeroOutVar_monomial_of_forall F keep hk]
      exact monomial_mem_suppLe F hle _
    · push Not at hk
      rw [zeroOutVar_monomial_of_exists F keep hk]
      exact Submodule.zero_mem _
  · rw [zeroOutVar_monomial_of_exists F keep hdrop]
    exact Submodule.zero_mem _

end ZeroOutVar

section ZeroOutCircuit

variable {F : Type} [Field F] {ι : Type}

/-- Apply `zeroOutVar F keep` to every bottom polynomial of a `D4Circuit`. -/
noncomputable def zeroOutCircuit (keep : ι → Prop) (Φ : D4Circuit F ι) : D4Circuit F ι :=
  Φ.mapAlg (zeroOutVar F keep)

/-- `zeroOutCircuit` computes `zeroOutVar F keep Φ.eval`. -/
theorem zeroOutCircuit_eval (keep : ι → Prop) (Φ : D4Circuit F ι) :
    (zeroOutCircuit keep Φ).eval = zeroOutVar F keep Φ.eval :=
  Φ.mapAlg_eval (zeroOutVar F keep)

variable [Fintype ι] [DecidableEq ι]

/-- **Unrestricted-gate `PSPD` truncation theorem:** if `Φ : D4Circuit F ι` is homogeneous of
degree `d` (with NO bound on bottom degree, bottom support, or product fan-in) and `keep` zeroes
at least one variable in every bottom monomial of `Φ` of support `≥ τ + 1`, then
`PSPD_{k, ℓ}(zeroOutVar F keep Φ.eval) ≤ Φ.numGates · nSmall d k · nShift #ι ℓ (k τ)`. -/
theorem pspdDim_zeroOut_le {d τ : ℕ} (Φ : D4Circuit F ι) (hΦ : Φ.IsHomog d)
    (keep : ι → Prop)
    (hkill : ∀ μ ∈ Φ.bottomMonos, τ + 1 ≤ μ.support.card → ∃ v ∈ μ.support, ¬ keep v)
    (k ℓ : ℕ) :
    pspdDim F k ℓ (zeroOutVar F keep Φ.eval) ≤
      Φ.numGates * (nSmall d k * nShift (Fintype.card ι) ℓ (k * τ)) := by
  classical
  set Ψ := Φ.normalize
  set R := zeroOutCircuit keep Ψ
  have hReval : R.eval = zeroOutVar F keep Φ.eval := by
    rw [zeroOutCircuit_eval, Φ.normalize_eval]
  have hlen : ∀ G ∈ R.gates, G.factors.length ≤ d := by
    intro G hG
    obtain ⟨G₀, hG₀, rfl⟩ := D4Circuit.mem_mapAlg_gates hG
    rw [List.length_map]
    exact D4Circuit.normalize_length_le hΦ G₀ hG₀
  have hsupp : ∀ G ∈ R.gates, ∀ Q ∈ G.factors, Q ∈ suppLe F τ := by
    intro G hG Q hQ
    obtain ⟨G₀, hG₀, rfl⟩ := D4Circuit.mem_mapAlg_gates hG
    obtain ⟨Q₀, hQ₀, rfl⟩ := List.mem_map.mp hQ
    refine zeroOutVar_mem_suppLe keep Q₀ fun μ hμ => ?_
    by_cases hμτ : μ.support.card ≤ τ
    · exact Or.inl hμτ
    · refine Or.inr (hkill μ ?_ (by omega))
      exact Φ.normalize_bottomMonos_subset ((Ψ.mem_bottomMonos μ).mpr ⟨G₀, hG₀, Q₀, hQ₀, hμ⟩)
  calc pspdDim F k ℓ (zeroOutVar F keep Φ.eval)
      = pspdDim F k ℓ R.eval := by rw [hReval]
    _ ≤ R.numGates * (nSmall d k * nShift (Fintype.card ι) ℓ (k * τ)) :=
        R.pspdDim_le hlen hsupp k ℓ
    _ ≤ Φ.numGates * (nSmall d k * nShift (Fintype.card ι) ℓ (k * τ)) := by
        simp only [R, zeroOutCircuit, D4Circuit.mapAlg_numGates]
        exact Nat.mul_le_mul_right _ Φ.normalize_numGates_le

/-- Uniform `b`-ary zeroing keep predicate: keeps variable `v` iff `ω v = 0`. -/
def zeroKeep {b : ℕ} (hb : 1 ≤ b) (ω : ι → Fin b) (v : ι) : Prop :=
  ω v = ⟨0, hb⟩

/-- The choices `ω : ι → Fin b` under which every variable in `S` takes the kept value `0`. -/
def zeroKeepSurvivors (b : ℕ) (hb : 1 ≤ b) (S : Finset ι) : Finset (ι → Fin b) :=
  Finset.univ.filter fun ω => ∀ v ∈ S, ω v = ⟨0, hb⟩

/-- Exact count of `ω : ι → Fin b` keeping all variables in `S` alive (for `1 ≤ b`):
`#survivors(S) = b ^ (#ι - #S)`. -/
theorem card_zeroKeepSurvivors {b : ℕ} (hb : 1 ≤ b) (S : Finset ι) :
    (zeroKeepSurvivors b hb S).card = b ^ (Fintype.card ι - S.card) := by
  classical
  have hbij : (zeroKeepSurvivors b hb S).card = Fintype.card ({v : ι // v ∉ S} → Fin b) := by
    rw [← Fintype.card_coe (zeroKeepSurvivors b hb S)]
    refine Fintype.card_congr ?_
    refine
      { toFun := fun ω v => ω.1 v.1
        invFun := fun f => ⟨fun v => if hv : v ∈ S then ⟨0, hb⟩ else f ⟨v, hv⟩, by
          simp only [zeroKeepSurvivors, Finset.mem_filter, Finset.mem_univ, true_and]
          intro v hv
          simp [hv]⟩
        left_inv := fun ω => by
          ext v
          dsimp
          split_ifs with hv
          · exact Fin.ext_iff.mp ((Finset.mem_filter.mp ω.2).2 v hv).symm
          · rfl
        right_inv := fun f => by
          ext v
          dsimp
          simp [v.2] }
  rw [hbij, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_coe]

/-- **Random-zeroing survival probability `≤ b^{-τ}`:** a monomial with support at least `τ`
survives `zeroKeep hb ω` for at most `b^{#ι - τ}` of the `b^{#ι}` assignments `ω`. -/
theorem card_zeroKeepSurvivors_mul_le {b τ : ℕ} (hb : 1 ≤ b) (μ : ι →₀ ℕ)
    (hμ : τ ≤ μ.support.card) :
    (zeroKeepSurvivors b hb μ.support).card * b ^ τ ≤ b ^ Fintype.card ι := by
  rw [card_zeroKeepSurvivors hb μ.support]
  have hle : μ.support.card ≤ Fintype.card ι := Finset.card_le_univ _
  calc b ^ (Fintype.card ι - μ.support.card) * b ^ τ
      ≤ b ^ (Fintype.card ι - μ.support.card) * b ^ μ.support.card :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb hμ)
    _ = b ^ Fintype.card ι := by rw [← pow_add, Nat.sub_add_cancel hle]

end ZeroOutCircuit

/-! ## Section 3: Exact Nisan–Wigderson Design Polynomial `NW_{d, q, e}` -/

section NisanWigderson

/-- Variable type of `NW_{d, q, e}`: pairs `(i, y) ∈ Fin d × ZMod q` (`N = d · q` variables). -/
abbrev NWVar (d q : ℕ) : Type := Fin d × ZMod q

/-- Cardinality of `NWVar d q` when `1 ≤ q`. -/
theorem card_NWVar (d q : ℕ) [NeZero q] : Fintype.card (NWVar d q) = d * q := by
  simp [NWVar, Fintype.card_prod, ZMod.card]

/-- Univariate polynomial over `ZMod q` encoded by coefficients `c : Fin e → ZMod q`. -/
noncomputable def nwPolynomial {q e : ℕ} (c : Fin e → ZMod q) : Polynomial (ZMod q) :=
  ∑ j : Fin e, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)

/-- Evaluates the univariate polynomial of `c` at `x : ZMod q`. -/
def nwEval {q e : ℕ} (c : Fin e → ZMod q) (x : ZMod q) : ZMod q :=
  ∑ j : Fin e, c j * x ^ (j : ℕ)

/-- `nwEval c x` matches `(nwPolynomial c).eval x`. -/
theorem nwPolynomial_eval {q e : ℕ} (c : Fin e → ZMod q) (x : ZMod q) :
    (nwPolynomial c).eval x = nwEval c x := by
  simp [nwPolynomial, nwEval, Polynomial.eval_finsetSum]

/-- `nwPolynomial` coefficients agree with `c`. -/
theorem coeff_nwPolynomial {q e : ℕ} (c : Fin e → ZMod q) (k : ℕ) :
    (nwPolynomial c).coeff k = if hk : k < e then c ⟨k, hk⟩ else 0 := by
  rw [nwPolynomial, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro j _ hj
      have hne : k ≠ (j : ℕ) := fun h => hj (Fin.ext h.symm)
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun j _ => ?_
    have hne : k ≠ (j : ℕ) := fun h => hk (h ▸ j.2)
    simp [hne]

/-- `nwPolynomial` is injective in the coefficient vector `c`. -/
theorem nwPolynomial_injective (q e : ℕ) :
    Function.Injective (nwPolynomial (q := q) (e := e)) := by
  intro c₁ c₂ h
  funext j
  have hc := congrArg (fun P => Polynomial.coeff P j.1) h
  simpa [coeff_nwPolynomial, j.2] using hc

/-- The degree of `nwPolynomial c` is at most `e - 1`. -/
theorem nwPolynomial_natDegree_le {q e : ℕ} (c : Fin e → ZMod q) :
    (nwPolynomial c).natDegree ≤ e - 1 := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp [nwPolynomial]
  · refine Polynomial.natDegree_le_of_degree_le ?_
    rw [Polynomial.degree_le_iff_coeff_zero]
    intro k hk
    have hklt : e - 1 < k := WithBot.coe_lt_coe.mp hk
    have hk' : ¬ k < e := by omega
    rw [coeff_nwPolynomial]
    simp [hk']

/-- Evaluation-graph monomial support of `c : Fin e → ZMod q` over `Fin d`:
`{(i, nwEval c (i : ZMod q)) | i : Fin d}`. -/
def nwSet (d q e : ℕ) (c : Fin e → ZMod q) : Finset (NWVar d q) :=
  Finset.univ.image fun i : Fin d => (i, nwEval c (i : ZMod q))

/-- Every `nwSet d q e c` has exact cardinality `d`. -/
theorem card_nwSet (d q e : ℕ) (c : Fin e → ZMod q) :
    (nwSet d q e c).card = d := by
  rw [nwSet, Finset.card_image_of_injective _ fun i j h => (Prod.mk.inj h).1,
    Finset.card_univ, Fintype.card_fin]

/-- When `d ≤ q`, casting `Fin d → ZMod q` is injective. -/
theorem natCast_fin_injective {d q : ℕ} (hdq : d ≤ q) :
    Function.Injective (fun i : Fin d => (i : ZMod q)) := by
  intro i j hij
  have h1 : ((i : ℕ) : ZMod q).val = ((j : ℕ) : ZMod q).val := congrArg ZMod.val hij
  rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le i.2 hdq),
    ZMod.val_natCast_of_lt (lt_of_lt_of_le j.2 hdq)] at h1
  exact Fin.ext h1

/-- **Nisan–Wigderson design property:** for prime `q ≥ d` and distinct coefficient vectors
`c₁ ≠ c₂`, the variable supports `nwSet d q e c₁` and `nwSet d q e c₂` intersect in at most
`e - 1` variables. -/
theorem nwSet_inter_card_le {d q e : ℕ} (hq : Nat.Prime q) (hdq : d ≤ q)
    {c₁ c₂ : Fin e → ZMod q} (hne : c₁ ≠ c₂) :
    (nwSet d q e c₁ ∩ nwSet d q e c₂).card ≤ e - 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  set P : Polynomial (ZMod q) := nwPolynomial c₁ - nwPolynomial c₂
  have hPne : P ≠ 0 := sub_ne_zero.mpr (fun h => hne (nwPolynomial_injective q e h))
  have hPdeg : P.natDegree ≤ e - 1 := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact nwPolynomial_natDegree_le c₁
    · exact nwPolynomial_natDegree_le c₂
  set I : Finset (Fin d) :=
    Finset.univ.filter fun i => nwEval c₁ (i : ZMod q) = nwEval c₂ (i : ZMod q)
  have hsub : nwSet d q e c₁ ∩ nwSet d q e c₂ ⊆
      I.image (fun i : Fin d => (i, nwEval c₁ (i : ZMod q))) := by
    intro v hv
    obtain ⟨hv1, hv2⟩ := Finset.mem_inter.mp hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv1
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hv2
    obtain ⟨hji, hval⟩ := Prod.mk.inj hj
    rw [hji] at hval
    refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval.symm⟩, rfl⟩
  have hcard_le_I : (nwSet d q e c₁ ∩ nwSet d q e c₂).card ≤ I.card :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  set rootsSet : Finset (ZMod q) := I.image fun i : Fin d => (i : ZMod q)
  have hroots_card : I.card = rootsSet.card :=
    (Finset.card_image_of_injective I (natCast_fin_injective hdq)).symm
  have hmem_roots : ∀ x ∈ rootsSet, x ∈ P.roots := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    rw [Polynomial.mem_roots hPne]
    simp only [P, Polynomial.IsRoot, Polynomial.eval_sub, nwPolynomial_eval]
    exact sub_eq_zero.mpr (Finset.mem_filter.mp hi).2
  have hcard_roots : rootsSet.card ≤ P.natDegree := by
    calc rootsSet.card ≤ P.roots.toFinset.card :=
          Finset.card_le_card (fun x hx => Multiset.mem_toFinset.mpr (hmem_roots x hx))
      _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
      _ ≤ P.natDegree := Polynomial.card_roots' P
  omega

/-- Distinct `c₁ ≠ c₂` give distinct supports `nwSet d q e c₁ ≠ nwSet d q e c₂` when `e ≤ d`. -/
theorem nwSet_injective {d q e : ℕ} (hq : Nat.Prime q) (hdq : d ≤ q) (hed : e ≤ d) :
    Function.Injective (nwSet d q e) := by
  intro c₁ c₂ heq
  rcases Nat.eq_zero_or_pos e with rfl | he
  · exact Subsingleton.elim c₁ c₂
  · by_contra hne
    have hinter := nwSet_inter_card_le hq hdq hne
    rw [heq, Finset.inter_self, card_nwSet] at hinter
    omega

/-- The **Nisan–Wigderson design polynomial** `NW_{d, q, e}`: sum of `mlMono F (nwSet d q e c)`
over all `c : Fin e → ZMod q`. -/
noncomputable def nwPoly (F : Type) [Field F] (d q e : ℕ) [NeZero q] :
    MvPolynomial (NWVar d q) F :=
  ∑ c : Fin e → ZMod q, mlMono F (nwSet d q e c)

/-- `nwPoly F d q e` is homogeneous of degree `d`. -/
theorem nwPoly_isHomogeneous (F : Type) [Field F] (d q e : ℕ) [NeZero q] :
    (nwPoly F d q e).IsHomogeneous d := by
  rw [nwPoly]
  refine IsHomogeneous.sum _ _ _ fun c _ => ?_
  rw [mlMono]
  refine isHomogeneous_monomial _ ?_
  rw [degree_setExp, card_nwSet]

/-- Coefficient of `setExp (nwSet d q e c)` in `nwPoly F d q e` is `1`. -/
theorem nwPoly_coeff_setExp (F : Type) [Field F] {d q e : ℕ} (hq : Nat.Prime q) [NeZero q]
    (hdq : d ≤ q) (hed : e ≤ d) (c : Fin e → ZMod q) :
    (nwPoly F d q e).coeff (setExp (nwSet d q e c)) = 1 := by
  rw [nwPoly, coeff_sum]
  rw [Finset.sum_eq_single c]
  · simp [mlMono]
  · intro c' _ hne
    have hset : nwSet d q e c' ≠ nwSet d q e c := fun heq =>
      hne (nwSet_injective hq hdq hed heq)
    have hexp : setExp (nwSet d q e c') ≠ setExp (nwSet d q e c) :=
      fun h => hset (setExp_injective h)
    simp [mlMono, coeff_monomial, hexp]
  · intro hc
    exact absurd (Finset.mem_univ _) hc

/-- **Non-vanishing of `NW_{d, q, e}`** over every field `[Field F]` for prime `q ≥ d ≥ e`. -/
theorem nwPoly_ne_zero (F : Type) [Field F] {d q e : ℕ} (hq : Nat.Prime q) [NeZero q]
    (hdq : d ≤ q) (hed : e ≤ d) :
    nwPoly F d q e ≠ 0 := by
  intro h0
  have h := nwPoly_coeff_setExp F hq hdq hed (fun _ => 0)
  rw [h0, AddMonoidAlgebra.coeff_zero] at h
  exact zero_ne_one h

/-- Exact monomial count of `NW_{d, q, e}`: `q ^ e`. -/
theorem nwPoly_support_card (F : Type) [Field F] {d q e : ℕ} (hq : Nat.Prime q) [NeZero q]
    (hdq : d ≤ q) (hed : e ≤ d) :
    (nwPoly F d q e).support.card = q ^ e := by
  have hsupp : (nwPoly F d q e).support =
      (Finset.univ : Finset (Fin e → ZMod q)).image fun c => setExp (nwSet d q e c) := by
    ext μ
    rw [mem_support_iff, Finset.mem_image]
    constructor
    · intro hμ
      rw [nwPoly, coeff_sum] at hμ
      obtain ⟨c, _, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
      simp only [mlMono, coeff_monomial] at hc
      split_ifs at hc with heq
      · exact ⟨c, Finset.mem_univ _, heq⟩
      · exact absurd rfl hc
    · rintro ⟨c, _, rfl⟩
      rw [nwPoly_coeff_setExp F hq hdq hed c]
      exact one_ne_zero
  rw [hsupp, Finset.card_image_of_injective]
  · rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  · intro c₁ c₂ heq
    exact nwSet_injective hq hdq hed (setExp_injective heq)

/-- **Concrete `NW(5, 5, 2)` finite witness:** verifies by `decide` that for `d = 5, q = 5, e = 2`
(`d ≤ q`), there are `25` distinct design polynomials over `ZMod 5` and every pair of distinct
supports intersects in at most `1` variable. -/
theorem nw552_witness :
    (Nat.Prime 5 ∧ 5 ≤ 5 ∧ 2 ≤ 5) ∧
    ((Finset.univ : Finset (Fin 2 → ZMod 5)).card = 25) ∧
    (∀ c₁ c₂ : Fin 2 → ZMod 5, c₁ ≠ c₂ →
      (nwSet 5 5 2 c₁ ∩ nwSet 5 5 2 c₂).card ≤ 1) := by
  decide

end NisanWigderson


/-! ## Section 4: Prefix-Markov Walk Second-Moment Survival Core -/

section MarkovWalkCore

/-- **Abstract prefix-Markov walk system** of length `T` over alphabet `B`: captures both left
cluster walks (layers `0..h`) and reversed right cluster walks (layers `2h+2` down to `h+2`)
uniformly in a single second-moment recurrence. -/
structure MarkovWalk (N T B : ℕ) where
  -- Initial step edge (step `0`) depending on vertex `x : Fin B`.
  e0 : Fin B → Fin N
  -- Transition edge at step `t + 1` from vertex `x` to `y`.
  step : Fin (T - 1) → Fin B → Fin B → Fin N
  -- Initial edge is injective in the first vertex.
  e0_inj : Function.Injective e0
  -- Transition edges are jointly injective in `(x, y)` at each step.
  step_inj : ∀ t : Fin (T - 1), Function.Injective (fun p : Fin B × Fin B => step t p.1 p.2)
  -- Step `0` edges are disjoint from all later steps `t + 1`.
  disj_zero : ∀ (t : Fin (T - 1)) (x y z : Fin B), e0 x ≠ step t y z
  -- Distinct steps `t₁ ≠ t₂` use disjoint variables.
  disj_step : ∀ {t₁ t₂ : Fin (T - 1)}, t₁ ≠ t₂ → ∀ x₁ y₁ x₂ y₂ : Fin B,
    step t₁ x₁ y₁ ≠ step t₂ x₂ y₂

/-- Prefix variable set of length `t ≤ T` for walk `a : Fin t → Fin B`. -/
def MarkovWalk.prefixVars {N T B : ℕ} (W : MarkovWalk N T B) :
    (t : ℕ) → t ≤ T → (Fin t → Fin B) → Finset (Fin N)
  | 0, _, _ => ∅
  | 1, ht, a => {W.e0 (a 0)}
  | t + 2, ht, a =>
      insert (W.step ⟨t, by omega⟩ (a ⟨t, by omega⟩) (a ⟨t + 1, by omega⟩))
        (W.prefixVars (t + 1) (by omega) fun i => a i.castSucc)

/-- Every variable in `W.prefixVars (t + 1) ht a` is either `e0` or `step t' ...` with `t' < t`. -/
private theorem mem_prefixVars_bound {N T B : ℕ} (W : MarkovWalk N T B) :
    ∀ (t : ℕ) (ht : t ≤ T) (a : Fin t → Fin B) (v : Fin N),
      v ∈ W.prefixVars t ht a →
        (∃ x, v = W.e0 x) ∨ (∃ (t' : Fin (T - 1)) (x y : Fin B), t'.1 + 1 < t ∧ v = W.step t' x y)
  | 0, _, _, v, hv => by simp [MarkovWalk.prefixVars] at hv
  | 1, _, a, v, hv => by
      simp only [MarkovWalk.prefixVars, Finset.mem_singleton] at hv
      exact Or.inl ⟨a 0, hv⟩
  | t + 2, ht, a, v, hv => by
      simp only [MarkovWalk.prefixVars, Finset.mem_insert] at hv
      rcases hv with rfl | hprev
      · refine Or.inr ⟨⟨t, by omega⟩, _, _, ?_, rfl⟩
        dsimp only; omega
      · rcases mem_prefixVars_bound W (t + 1) (by omega) _ v hprev with ⟨x, hx⟩ | ⟨t', x, y, hlt, heq⟩
        · exact Or.inl ⟨x, hx⟩
        · exact Or.inr ⟨t', x, y, by omega, heq⟩

/-- The newest edge at step `t + 1` is fresh (not in `prefixVars (t + 1)`). -/
private theorem step_notMem_prefixVars {N T B : ℕ} (W : MarkovWalk N T B) (t : ℕ)
    (ht : t + 2 ≤ T) (a : Fin (t + 1) → Fin B) (z : Fin B) :
    W.step ⟨t, by omega⟩ (a ⟨t, by omega⟩) z ∉ W.prefixVars (t + 1) (by omega) a := by
  intro hmem
  rcases mem_prefixVars_bound W (t + 1) (by omega) a _ hmem with ⟨x, hx⟩ | ⟨t', x, y, hlt, heq⟩
  · exact (W.disj_zero ⟨t, by omega⟩ x _ _).symm hx
  · have ht' := t'.isLt
    have hne : (⟨t, by omega⟩ : Fin (T - 1)) ≠ t' := fun h => by
      have hv := congrArg Fin.val h; dsimp only at hv; omega
    exact W.disj_step hne _ _ _ _ heq

/-- Cardinality of `W.prefixVars t ht a` is exactly `t`. -/
theorem MarkovWalk.card_prefixVars {N T B : ℕ} (W : MarkovWalk N T B) :
    ∀ (t : ℕ) (ht : t ≤ T) (a : Fin t → Fin B), (W.prefixVars t ht a).card = t
  | 0, _, _ => by simp [MarkovWalk.prefixVars]
  | 1, _, _ => by simp [MarkovWalk.prefixVars]
  | t + 2, ht, a => by
      have hst : W.step ⟨t, by omega⟩ (a ⟨t, by omega⟩) (a ⟨t + 1, by omega⟩) ∉
          W.prefixVars (t + 1) (by omega) fun i => a i.castSucc := by
        simpa using step_notMem_prefixVars W t ht (fun i => a i.castSucc) (a ⟨t + 1, by omega⟩)
      rw [MarkovWalk.prefixVars, Finset.card_insert_of_notMem hst,
        W.card_prefixVars (t + 1) (by omega)]

open Classical in
/-- Number of surviving walks of length `t ≤ T` under `ω : Fin N → Fin b`. -/
noncomputable def MarkovWalk.survCount {N T B b : ℕ} (W : MarkovWalk N T B) (hb : 1 ≤ b)
    (t : ℕ) (ht : t ≤ T) (ω : Fin N → Fin b) : ℕ :=
  ((Finset.univ : Finset (Fin t → Fin B)).filter fun a =>
    ∀ v ∈ W.prefixVars t ht a, zeroKeep hb ω v).card

/-- Exact first moment of `W.survCount`: `∑ ω, survCount = B^t · b^{N - t}`. -/
theorem MarkovWalk.sum_survCount {N T B b : ℕ} (W : MarkovWalk N T B) (hb : 1 ≤ b)
    (t : ℕ) (ht : t ≤ T) :
    ∑ ω : Fin N → Fin b, W.survCount hb t ht ω = B ^ t * b ^ (N - t) := by
  classical
  have hswap : ∑ ω : Fin N → Fin b, W.survCount hb t ht ω =
      ∑ a : Fin t → Fin B, (zeroKeepSurvivors b hb (W.prefixVars t ht a)).card := by
    simp_rw [MarkovWalk.survCount, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [zeroKeepSurvivors, Finset.card_filter]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h : ∀ v ∈ W.prefixVars t ht a, zeroKeep hb ω v
    · rw [ite_eq_left h]; exact (ite_eq_left h).symm
    · rw [ite_eq_right h]; exact (ite_eq_right h).symm
  rw [hswap]
  have hterm : ∀ a : Fin t → Fin B,
      (zeroKeepSurvivors b hb (W.prefixVars t ht a)).card = b ^ (N - t) := by
    intro a
    rw [card_zeroKeepSurvivors hb, Fintype.card_fin, W.card_prefixVars t ht a]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    smul_eq_mul]

/-- Pair-survival sum over `ω`: `∑ ω, survCount^2 = b^{N - 2t} · ∑_{a, a'} b^{#(prefixVars a ∩ prefixVars a')}`
(provided `2 t ≤ N`). -/
theorem MarkovWalk.sum_survCount_sq {N T B b : ℕ} (W : MarkovWalk N T B) (hb : 1 ≤ b)
    (t : ℕ) (ht : t ≤ T) (h2t : 2 * t ≤ N) :
    ∑ ω : Fin N → Fin b, (W.survCount hb t ht ω) ^ 2 =
      b ^ (N - 2 * t) * ∑ a₁ : Fin t → Fin B, ∑ a₂ : Fin t → Fin B,
        b ^ (W.prefixVars t ht a₁ ∩ W.prefixVars t ht a₂).card := by
  classical
  have h1 : ∀ ω : Fin N → Fin b, (W.survCount hb t ht ω) ^ 2 =
      ∑ a₁ : Fin t → Fin B, ∑ a₂ : Fin t → Fin B,
        if (∀ v ∈ W.prefixVars t ht a₁, zeroKeep hb ω v) ∧
           (∀ v ∈ W.prefixVars t ht a₂, zeroKeep hb ω v) then 1 else 0 := by
    intro ω
    rw [sq, MarkovWalk.survCount, Finset.card_filter, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
    by_cases h1 : ∀ v ∈ W.prefixVars t ht a₁, zeroKeep hb ω v <;>
      by_cases h2 : ∀ v ∈ W.prefixVars t ht a₂, zeroKeep hb ω v
    · rw [ite_eq_left h1, ite_eq_left h2, mul_one]; exact (ite_eq_left ⟨h1, h2⟩).symm
    · rw [ite_eq_left h1, ite_eq_right h2, mul_zero]; exact (ite_eq_right (fun h => h2 h.2)).symm
    · rw [ite_eq_right h1, zero_mul]; exact (ite_eq_right (fun h => h1 h.1)).symm
    · rw [ite_eq_right h1, zero_mul]; exact (ite_eq_right (fun h => h1 h.1)).symm
  simp_rw [h1]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin N → Fin b)))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a₂ _ => ?_
  have hunion : (W.prefixVars t ht a₁ ∪ W.prefixVars t ht a₂).card +
      (W.prefixVars t ht a₁ ∩ W.prefixVars t ht a₂).card = 2 * t := by
    rw [Finset.card_union_add_card_inter, W.card_prefixVars t ht a₁, W.card_prefixVars t ht a₂]
    ring
  have hcount : ∑ ω : Fin N → Fin b,
      (if (∀ v ∈ W.prefixVars t ht a₁, zeroKeep hb ω v) ∧
          (∀ v ∈ W.prefixVars t ht a₂, zeroKeep hb ω v) then 1 else 0) =
      (zeroKeepSurvivors b hb (W.prefixVars t ht a₁ ∪ W.prefixVars t ht a₂)).card := by
    rw [zeroKeepSurvivors, Finset.card_filter]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h1 : ∀ v ∈ W.prefixVars t ht a₁, zeroKeep hb ω v <;>
      by_cases h2 : ∀ v ∈ W.prefixVars t ht a₂, zeroKeep hb ω v
    · rw [ite_eq_left ⟨h1, h2⟩]
      exact (ite_eq_left fun v hv =>
        (Finset.mem_union.mp hv).elim (fun hv1 => h1 v hv1) (fun hv2 => h2 v hv2)).symm
    · rw [ite_eq_right (fun h => h2 h.2)]
      exact (ite_eq_right (fun hall => h2 fun v hv => hall v (Finset.mem_union_right _ hv))).symm
    · rw [ite_eq_right (fun h => h1 h.1)]
      exact (ite_eq_right (fun hall => h1 fun v hv => hall v (Finset.mem_union_left _ hv))).symm
    · rw [ite_eq_right (fun h => h1 h.1)]
      exact (ite_eq_right (fun hall => h1 fun v hv => hall v (Finset.mem_union_left _ hv))).symm
  rw [hcount, card_zeroKeepSurvivors hb, Fintype.card_fin]
  have hexp : N - (W.prefixVars t ht a₁ ∪ W.prefixVars t ht a₂).card =
      (N - 2 * t) + (W.prefixVars t ht a₁ ∩ W.prefixVars t ht a₂).card := by omega
  rw [hexp, pow_add]

/-- Weighted sum of `b^{#inter}` split by whether the two length-`t` prefixes end at the same
vertex (`same = true`) or distinct vertices (`same = false`), in `ℕ`. -/
private def walkPairSum {N T B : ℕ} (W : MarkovWalk N T B) (b t : ℕ) (ht : t ≤ T)
    (same : Bool) : ℕ :=
  ∑ a₁ : Fin t → Fin B, ∑ a₂ : Fin t → Fin B,
    if ht0 : t = 0 then (if same then 1 else 0)
    else if (if same then a₁ ⟨t - 1, by omega⟩ = a₂ ⟨t - 1, by omega⟩
        else a₁ ⟨t - 1, by omega⟩ ≠ a₂ ⟨t - 1, by omega⟩) then
      b ^ (W.prefixVars t ht a₁ ∩ W.prefixVars t ht a₂).card
    else 0

/-- Exact recurrence for `walkPairSum` at step `t = 1`. -/
private theorem walkPairSum_one {N T B : ℕ} (W : MarkovWalk N T B) (b : ℕ) (h1 : 1 ≤ T) :
    walkPairSum W b 1 h1 true = B * b ∧ walkPairSum W b 1 h1 false = B * (B - 1) := by
  have heq : ∀ a₁ a₂ : Fin 1 → Fin B,
      (W.prefixVars 1 h1 a₁ ∩ W.prefixVars 1 h1 a₂).card =
        if a₁ 0 = a₂ 0 then 1 else 0 := by
    intro a₁ a₂
    simp only [MarkovWalk.prefixVars]
    by_cases h : a₁ 0 = a₂ 0
    · simp [h]
    · have hne : W.e0 (a₁ 0) ≠ W.e0 (a₂ 0) := fun he => h (W.e0_inj he)
      simp [h, hne]
  have hsum1 : ∀ f : (Fin 1 → Fin B) → ℕ,
      (∑ a : Fin 1 → Fin B, f a) = ∑ x : Fin B, f (fun _ => x) := fun f =>
    Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin B)) f (fun x => f (fun _ => x)) fun a =>
      congrArg f (funext fun i => by rw [Fin.eq_zero i]; rfl)
  constructor
  · unfold walkPairSum
    simp only [Nat.one_ne_zero, ↓reduceDIte, ↓reduceIte]
    rw [hsum1]
    simp_rw [hsum1 (fun a₂ : Fin 1 → Fin B => _)]
    have hrow : ∀ x : Fin B,
        (∑ y : Fin B, if x = y then b ^ (W.prefixVars 1 h1 (fun _ => x) ∩
          W.prefixVars 1 h1 (fun _ => y)).card else 0) = b := fun x => by
      rw [Finset.sum_eq_single x]
      · simp [W.card_prefixVars 1 h1]
      · intro y _ hy
        simp [Ne.symm hy]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  · unfold walkPairSum
    simp only [Nat.one_ne_zero, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
    rw [hsum1]
    simp_rw [hsum1 (fun a₂ : Fin 1 → Fin B => _)]
    have hrow : ∀ x : Fin B,
        (∑ y : Fin B, if x ≠ y then b ^ (W.prefixVars 1 h1 (fun _ => x) ∩
          W.prefixVars 1 h1 (fun _ => y)).card else 0) = B - 1 := fun x => by
      have hterm : (∑ y : Fin B, if x ≠ y then b ^ (W.prefixVars 1 h1 (fun _ => x) ∩
          W.prefixVars 1 h1 (fun _ => y)).card else 0) =
          ∑ y : Fin B, if x = y then 0 else 1 := by
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases h : x = y
        · simp [h]
        · simp [h, heq]
      rw [hterm]
      have hadd : (∑ y : Fin B, if x = y then 0 else 1) +
          (∑ y : Fin B, if x = y then 1 else 0) = ∑ _y : Fin B, (1 : ℕ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => by split_ifs <;> omega
      have h1sum : (∑ y : Fin B, if x = y then 1 else 0) = 1 := by simp
      have hBsum : (∑ _y : Fin B, (1 : ℕ)) = B := by simp
      omega
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private def snocWalk {t B : ℕ} (p : Fin t → Fin B) (y : Fin B) : Fin (t + 1) → Fin B :=
  fun i => if h : i.1 < t then p ⟨i.1, h⟩ else y

private theorem snocWalk_castSucc {t B : ℕ} (p : Fin t → Fin B) (y : Fin B) (i : Fin t) :
    snocWalk p y i.castSucc = p i := by
  simp only [snocWalk, Fin.val_castSucc, i.isLt, ↓reduceDIte, Fin.eta]

private theorem snocWalk_last {t B : ℕ} (p : Fin t → Fin B) (y : Fin B) :
    snocWalk p y (Fin.last t) = y := by
  simp only [snocWalk, Fin.val_last, lt_self_iff_false, ↓reduceDIte]

private def walkSnocEquiv (t B : ℕ) : (Fin (t + 1) → Fin B) ≃ (Fin t → Fin B) × Fin B where
  toFun a := (fun i => a i.castSucc, a (Fin.last t))
  invFun p := snocWalk p.1 p.2
  left_inv a := by
    funext i
    have hi := i.isLt
    by_cases h : i.1 < t
    · simp only [snocWalk, h, ↓reduceDIte]; rfl
    · have hi' : i = Fin.last t := Fin.ext (by simp [Fin.val_last]; omega)
      subst hi'
      simp only [snocWalk, Fin.val_last, lt_self_iff_false, ↓reduceDIte]
  right_inv p := by
    refine Prod.ext ?_ ?_
    · funext i; exact snocWalk_castSucc p.1 p.2 i
    · exact snocWalk_last p.1 p.2

private theorem step_notMem_prefixVars_any {N T B : ℕ} (W : MarkovWalk N T B) (t₀ : ℕ)
    (ht : t₀ + 2 ≤ T) (x z : Fin B) (a' : Fin (t₀ + 1) → Fin B) :
    W.step ⟨t₀, by omega⟩ x z ∉ W.prefixVars (t₀ + 1) (by omega) a' := by
  intro hmem
  rcases mem_prefixVars_bound W (t₀ + 1) (by omega) a' _ hmem with ⟨u, hu⟩ | ⟨t', u, v, hlt, heq⟩
  · exact (W.disj_zero ⟨t₀, by omega⟩ u _ _).symm hu
  · have ht' := t'.isLt
    have hne : (⟨t₀, by omega⟩ : Fin (T - 1)) ≠ t' := fun h => by
      have hv := congrArg Fin.val h; dsimp only at hv; omega
    exact W.disj_step hne _ _ _ _ heq

private theorem prefixVars_snocWalk {N T B : ℕ} (W : MarkovWalk N T B) (t₀ : ℕ)
    (ht : t₀ + 2 ≤ T) (p : Fin (t₀ + 1) → Fin B) (y : Fin B) :
    W.prefixVars (t₀ + 2) ht (snocWalk p y) =
      insert (W.step ⟨t₀, by omega⟩ (p ⟨t₀, by omega⟩) y)
        (W.prefixVars (t₀ + 1) (by omega) p) := by
  rw [MarkovWalk.prefixVars]
  have hp1 : (snocWalk p y) ⟨t₀, by omega⟩ = p ⟨t₀, by omega⟩ :=
    snocWalk_castSucc p y ⟨t₀, by omega⟩
  have hp2 : (snocWalk p y) ⟨t₀ + 1, by omega⟩ = y := by
    simpa [Fin.last] using snocWalk_last p y
  have hp3 : (fun i : Fin (t₀ + 1) => snocWalk p y i.castSucc) = p := by
    funext i; exact snocWalk_castSucc p y i
  rw [hp1, hp2, hp3]

private theorem card_inter_insert_fresh {α : Type*} [DecidableEq α] (v₁ v₂ : α)
    (S₁ S₂ : Finset α) (hv11 : v₁ ∉ S₁) (hv12 : v₁ ∉ S₂) (hv21 : v₂ ∉ S₁) (hv22 : v₂ ∉ S₂) :
    (insert v₁ S₁ ∩ insert v₂ S₂).card =
      (S₁ ∩ S₂).card + (if v₁ = v₂ then 1 else 0) := by
  by_cases heq : v₁ = v₂
  · subst heq
    have hmem : v₁ ∉ S₁ ∩ S₂ := fun h => hv11 (Finset.mem_inter.mp h).1
    rw [← Finset.insert_inter_distrib, Finset.card_insert_of_notMem hmem, ite_eq_left rfl]
  · have hdisj : insert v₁ S₁ ∩ insert v₂ S₂ = S₁ ∩ S₂ := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hx1, rfl | hx2⟩
        · exact absurd rfl heq
        · exact absurd hx2 hv12
        · exact absurd hx1 hv21
        · exact ⟨hx1, hx2⟩
      · rintro ⟨hx1, hx2⟩
        exact ⟨Or.inr hx1, Or.inr hx2⟩
    rw [hdisj, ite_eq_right heq, add_zero]

/-- Exact recurrence for `walkPairSum` at step `t + 1` (`1 ≤ t`, `t + 1 ≤ T`). -/
private theorem walkPairSum_succ {N T B : ℕ} (W : MarkovWalk N T B) (b t : ℕ)
    (ht : 1 ≤ t) (ht1 : t + 1 ≤ T) :
    walkPairSum W b (t + 1) ht1 true =
        B * b * walkPairSum W b t (by omega) true +
          B * walkPairSum W b t (by omega) false ∧
      walkPairSum W b (t + 1) ht1 false =
        B * (B - 1) * (walkPairSum W b t (by omega) true +
          walkPairSum W b t (by omega) false) := by
  obtain ⟨t₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have htT : t₀ + 1 ≤ T := by omega
  let hbij := walkSnocEquiv (t₀ + 1) B
  have hstep : ∀ p₁ p₂ : Fin (t₀ + 1) → Fin B, ∀ y₁ y₂ : Fin B,
      (W.prefixVars (t₀ + 2) ht1 (snocWalk p₁ y₁) ∩
        W.prefixVars (t₀ + 2) ht1 (snocWalk p₂ y₂)).card =
      (W.prefixVars (t₀ + 1) htT p₁ ∩ W.prefixVars (t₀ + 1) htT p₂).card +
        (if p₁ ⟨t₀, by omega⟩ = p₂ ⟨t₀, by omega⟩ ∧ y₁ = y₂ then 1 else 0) := by
    intro p₁ p₂ y₁ y₂
    rw [prefixVars_snocWalk W t₀ ht1 p₁ y₁, prefixVars_snocWalk W t₀ ht1 p₂ y₂]
    rw [card_inter_insert_fresh _ _ _ _
      (step_notMem_prefixVars_any W t₀ ht1 _ _ p₁)
      (step_notMem_prefixVars_any W t₀ ht1 _ _ p₂)
      (step_notMem_prefixVars_any W t₀ ht1 _ _ p₁)
      (step_notMem_prefixVars_any W t₀ ht1 _ _ p₂)]
    congr 1
    by_cases hpe : p₁ ⟨t₀, by omega⟩ = p₂ ⟨t₀, by omega⟩ ∧ y₁ = y₂
    · have hveq : W.step ⟨t₀, by omega⟩ (p₁ ⟨t₀, by omega⟩) y₁ =
          W.step ⟨t₀, by omega⟩ (p₂ ⟨t₀, by omega⟩) y₂ := by rw [hpe.1, hpe.2]
      rw [ite_eq_left hveq, ite_eq_left hpe]
    · have hvne : W.step ⟨t₀, by omega⟩ (p₁ ⟨t₀, by omega⟩) y₁ ≠
          W.step ⟨t₀, by omega⟩ (p₂ ⟨t₀, by omega⟩) y₂ := by
        intro heq
        let q1 : Fin B × Fin B := (p₁ ⟨t₀, by omega⟩, y₁)
        let q2 : Fin B × Fin B := (p₂ ⟨t₀, by omega⟩, y₂)
        have hinj := W.step_inj ⟨t₀, by omega⟩ (a₁ := q1) (a₂ := q2) heq
        exact hpe ⟨(Prod.mk.inj hinj).1, (Prod.mk.inj hinj).2⟩
      rw [ite_eq_right hvne, ite_eq_right hpe]
  have hy_same : ∀ c : ℕ, (∑ y₁ : Fin B, ∑ y₂ : Fin B, if y₁ = y₂ then c else 0) = B * c := by
    intro c
    have hr : ∀ y₁ : Fin B, (∑ y₂ : Fin B, if y₁ = y₂ then c else 0) = c := fun y₁ => by
      rw [Finset.sum_eq_single y₁]
      · simp
      · intro y₂ _ hy; simp [Ne.symm hy]
      · intro h; exact absurd (Finset.mem_univ y₁) h
    simp_rw [hr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hy_diff : ∀ c : ℕ,
      (∑ y₁ : Fin B, ∑ y₂ : Fin B, if ¬ y₁ = y₂ then c else 0) = B * (B - 1) * c := by
    intro c
    have hr : ∀ y₁ : Fin B, (∑ y₂ : Fin B, if ¬ y₁ = y₂ then c else 0) = (B - 1) * c := fun y₁ => by
      have hadd : (∑ y₂ : Fin B, if ¬ y₁ = y₂ then c else 0) +
          (∑ y₂ : Fin B, if y₁ = y₂ then c else 0) = ∑ _y₂ : Fin B, c := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y₂ _ => by split_ifs <;> omega
      have h1 : (∑ y₂ : Fin B, if y₁ = y₂ then c else 0) = c := by
        rw [Finset.sum_eq_single y₁] <;> simp (config := { contextual := true }) [Ne.symm]
      have hB : (∑ _y₂ : Fin B, c) = B * c := by simp [Finset.sum_const, smul_eq_mul]
      have : (B - 1) * c + c = B * c := by
        cases B with
        | zero => exact absurd y₁.isLt (by omega)
        | succ B' => simp [Nat.add_mul]
      omega
    simp_rw [hr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]
  constructor
  · unfold walkPairSum
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceDIte, ↓reduceIte,
      Nat.add_sub_cancel]
    rw [← hbij.symm.sum_comp]
    simp_rw [← hbij.symm.sum_comp (g := fun a₂ : Fin (t₀ + 2) → Fin B => _)]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type (f := fun _ : (Fin (t₀ + 1) → Fin B) × Fin B => _)]
    simp only [hbij, walkSnocEquiv, Equiv.coe_fn_symm_mk]
    have hlast_eq : ∀ p₁ p₂ : Fin (t₀ + 1) → Fin B, ∀ y₁ y₂ : Fin B,
        (snocWalk p₁ y₁ ⟨t₀ + 1, by omega⟩ = snocWalk p₂ y₂ ⟨t₀ + 1, by omega⟩) ↔ y₁ = y₂ := by
      intro p₁ p₂ y₁ y₂
      have hl1 : snocWalk p₁ y₁ ⟨t₀ + 1, by omega⟩ = y₁ := by
        simpa [Fin.last] using snocWalk_last p₁ y₁
      have hl2 : snocWalk p₂ y₂ ⟨t₀ + 1, by omega⟩ = y₂ := by
        simpa [Fin.last] using snocWalk_last p₂ y₂
      rw [hl1, hl2]
    calc ∑ p₁ : Fin (t₀ + 1) → Fin B, ∑ y₁ : Fin B, ∑ p₂ : Fin (t₀ + 1) → Fin B, ∑ y₂ : Fin B,
          (if snocWalk p₁ y₁ ⟨t₀ + 1, by omega⟩ = snocWalk p₂ y₂ ⟨t₀ + 1, by omega⟩ then
            b ^ (W.prefixVars (t₀ + 2) ht1 (snocWalk p₁ y₁) ∩
              W.prefixVars (t₀ + 2) ht1 (snocWalk p₂ y₂)).card else 0)
        = ∑ p₁ : Fin (t₀ + 1) → Fin B, ∑ p₂ : Fin (t₀ + 1) → Fin B,
            ∑ y₁ : Fin B, ∑ y₂ : Fin B,
              (if y₁ = y₂ then
                b ^ ((W.prefixVars (t₀ + 1) htT p₁ ∩ W.prefixVars (t₀ + 1) htT p₂).card +
                  (if p₁ ⟨t₀, by omega⟩ = p₂ ⟨t₀, by omega⟩ ∧ y₁ = y₂ then 1 else 0)) else 0) := by
          refine Finset.sum_congr rfl fun p₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p₂ _ =>
            Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
          simp only [hlast_eq, hstep]
      _ = ∑ p₁ : Fin (t₀ + 1) → Fin B, ∑ p₂ : Fin (t₀ + 1) → Fin B,
            (if p₁ ⟨t₀, by omega⟩ = p₂ ⟨t₀, by omega⟩ then
              B * b * b ^ (W.prefixVars (t₀ + 1) htT p₁ ∩ W.prefixVars (t₀ + 1) htT p₂).card
            else
              B * b ^ (W.prefixVars (t₀ + 1) htT p₁ ∩ W.prefixVars (t₀ + 1) htT p₂).card) := by
          refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
          by_cases hp : p₁ ⟨t₀, by omega⟩ = p₂ ⟨t₀, by omega⟩
          · rw [ite_eq_left hp]
            have hterm : (∑ y₁ : Fin B, ∑ y₂ : Fin B,
                if y₁ = y₂ then
                  b ^ ((W.prefixVars (t₀ + 1) htT p₁ ∩ W.prefixVars (t₀ + 1) htT p₂).card +
                    (if p₁ ⟨t₀, by omega⟩ = p₂ ⟨t₀, by omega⟩ ∧ y₁ = y₂ then 1 else 0)) else 0) =
                ∑ y₁ : Fin B, ∑ y₂ : Fin B, if y₁ = y₂ then
                  b * b ^ (W.prefixVars (t₀ + 1) htT p₁ ∩ W.prefixVars (t₀ + 1) htT p₂).card else 0 := by
              refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
              by_cases hy : y₁ = y₂
              · simp [hp, hy, pow_succ']
              · simp [hy]
            rw [hterm, hy_same, mul_assoc]
          · rw [ite_eq_right hp]
            have hterm : (∑ y₁ : Fin B, ∑ y₂ : Fin B,
                if y₁ = y₂ then
                  b ^ ((W.prefixVars (t₀ + 1) htT p₁ ∩ W.prefixVars (t₀ + 1) htT p₂).card +
                    (if p₁ ⟨t₀, by omega⟩ = p₂ ⟨t₀, by omega⟩ ∧ y₁ = y₂ then 1 else 0)) else 0) =
                ∑ y₁ : Fin B, ∑ y₂ : Fin B, if y₁ = y₂ then
                  b ^ (W.prefixVars (t₀ + 1) htT p₁ ∩ W.prefixVars (t₀ + 1) htT p₂).card else 0 := by
              refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
              simp [hp]
            rw [hterm, hy_same]
      _ = B * b * (∑ p₁ : Fin (t₀ + 1) → Fin B, ∑ p₂ : Fin (t₀ + 1) → Fin B,
            if p₁ ⟨t₀, by omega⟩ = p₂ ⟨t₀, by omega⟩ then
              b ^ (W.prefixVars (t₀ + 1) htT p₁ ∩ W.prefixVars (t₀ + 1) htT p₂).card else 0) +
          B * (∑ p₁ : Fin (t₀ + 1) → Fin B, ∑ p₂ : Fin (t₀ + 1) → Fin B,
            if ¬ p₁ ⟨t₀, by omega⟩ = p₂ ⟨t₀, by omega⟩ then
              b ^ (W.prefixVars (t₀ + 1) htT p₁ ∩ W.prefixVars (t₀ + 1) htT p₂).card else 0) := by
          simp_rw [Finset.mul_sum]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p₁ _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p₂ _ => ?_
          by_cases hp : p₁ ⟨t₀, by omega⟩ = p₂ ⟨t₀, by omega⟩ <;> simp [hp]
  · unfold walkPairSum
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceDIte, Bool.false_eq_true,
      ↓reduceIte, Nat.add_sub_cancel]
    rw [← hbij.symm.sum_comp]
    simp_rw [← hbij.symm.sum_comp (g := fun a₂ : Fin (t₀ + 2) → Fin B => _)]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type (f := fun _ : (Fin (t₀ + 1) → Fin B) × Fin B => _)]
    simp only [hbij, walkSnocEquiv, Equiv.coe_fn_symm_mk]
    have hlast_eq : ∀ p₁ p₂ : Fin (t₀ + 1) → Fin B, ∀ y₁ y₂ : Fin B,
        (snocWalk p₁ y₁ ⟨t₀ + 1, by omega⟩ = snocWalk p₂ y₂ ⟨t₀ + 1, by omega⟩) ↔ y₁ = y₂ := by
      intro p₁ p₂ y₁ y₂
      have hl1 : snocWalk p₁ y₁ ⟨t₀ + 1, by omega⟩ = y₁ := by
        simpa [Fin.last] using snocWalk_last p₁ y₁
      have hl2 : snocWalk p₂ y₂ ⟨t₀ + 1, by omega⟩ = y₂ := by
        simpa [Fin.last] using snocWalk_last p₂ y₂
      rw [hl1, hl2]
    calc ∑ p₁ : Fin (t₀ + 1) → Fin B, ∑ y₁ : Fin B, ∑ p₂ : Fin (t₀ + 1) → Fin B, ∑ y₂ : Fin B,
          (if snocWalk p₁ y₁ ⟨t₀ + 1, by omega⟩ ≠ snocWalk p₂ y₂ ⟨t₀ + 1, by omega⟩ then
            b ^ (W.prefixVars (t₀ + 2) ht1 (snocWalk p₁ y₁) ∩
              W.prefixVars (t₀ + 2) ht1 (snocWalk p₂ y₂)).card else 0)
        = ∑ p₁ : Fin (t₀ + 1) → Fin B, ∑ p₂ : Fin (t₀ + 1) → Fin B,
            ∑ y₁ : Fin B, ∑ y₂ : Fin B,
              (if ¬ y₁ = y₂ then
                b ^ (W.prefixVars (t₀ + 1) htT p₁ ∩ W.prefixVars (t₀ + 1) htT p₂).card else 0) := by
          refine Finset.sum_congr rfl fun p₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p₂ _ =>
            Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
          simp only [ne_eq, hlast_eq, hstep]
          by_cases hy : y₁ = y₂ <;> simp [hy]
      _ = ∑ p₁ : Fin (t₀ + 1) → Fin B, ∑ p₂ : Fin (t₀ + 1) → Fin B,
            B * (B - 1) * b ^ (W.prefixVars (t₀ + 1) htT p₁ ∩ W.prefixVars (t₀ + 1) htT p₂).card := by
          refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => hy_diff _
      _ = B * (B - 1) * ((∑ p₁ : Fin (t₀ + 1) → Fin B, ∑ p₂ : Fin (t₀ + 1) → Fin B,
            if p₁ ⟨t₀, by omega⟩ = p₂ ⟨t₀, by omega⟩ then
              b ^ (W.prefixVars (t₀ + 1) htT p₁ ∩ W.prefixVars (t₀ + 1) htT p₂).card else 0) +
          (∑ p₁ : Fin (t₀ + 1) → Fin B, ∑ p₂ : Fin (t₀ + 1) → Fin B,
            if ¬ p₁ ⟨t₀, by omega⟩ = p₂ ⟨t₀, by omega⟩ then
              b ^ (W.prefixVars (t₀ + 1) htT p₁ ∩ W.prefixVars (t₀ + 1) htT p₂).card else 0)) := by
          rw [mul_add]
          simp_rw [Finset.mul_sum]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p₁ _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p₂ _ => ?_
          by_cases hp : p₁ ⟨t₀, by omega⟩ = p₂ ⟨t₀, by omega⟩ <;> simp [hp]

/-- Normalized rational second-moment recurrence `(ws_t, wd_t)` for prefix Markov walks. -/
private def walkRec (b B : ℕ) : ℕ → ℚ × ℚ
  | 0 => (1, 0)
  | t + 1 =>
      let prev := walkRec b B t
      (((b : ℚ) / B) * prev.1 + (1 / (B : ℚ)) * prev.2,
       (((B : ℚ) - 1) / B) * (prev.1 + prev.2))

private theorem walkPairSum_eq_walkRec {N T B : ℕ} (W : MarkovWalk N T B) (b : ℕ) (hB : 1 ≤ B) :
    ∀ (t : ℕ) (ht : t ≤ T), 1 ≤ t →
      (walkPairSum W b t ht true : ℚ) / (B : ℚ) ^ (2 * t) = (walkRec b B t).1 ∧
      (walkPairSum W b t ht false : ℚ) / (B : ℚ) ^ (2 * t) = (walkRec b B t).2
  | 0, _, h0 => by omega
  | 1, ht, _ => by
      have hBpos : (0 : ℚ) < B := by exact_mod_cast hB
      obtain ⟨htrue, hfalse⟩ := walkPairSum_one W b ht
      have hB1 : ((B - 1 : ℕ) : ℚ) = (B : ℚ) - 1 := Nat.cast_sub hB
      simp only [walkRec, htrue, hfalse]
      push_cast
      rw [hB1]
      constructor <;> · field_simp; ring
  | t + 2, ht, _ => by
      have hBpos : (0 : ℚ) < B := by exact_mod_cast hB
      have ht1 : 1 ≤ t + 1 := by omega
      obtain ⟨ih1, ih2⟩ := walkPairSum_eq_walkRec W b hB (t + 1) (by omega) ht1
      obtain ⟨hs1, hs2⟩ := walkPairSum_succ W b (t + 1) ht1 ht
      have hB1 : ((B - 1 : ℕ) : ℚ) = (B : ℚ) - 1 := Nat.cast_sub hB
      have hpow : (B : ℚ) ^ (2 * (t + 2)) = (B : ℚ) ^ 2 * (B : ℚ) ^ (2 * (t + 1)) := by
        rw [show 2 * (t + 2) = 2 + 2 * (t + 1) by ring, pow_add]
      have h1eq : ((walkPairSum W b (t + 1) (by omega) true : ℕ) : ℚ) =
          (walkRec b B (t + 1)).1 * (B : ℚ) ^ (2 * (t + 1)) :=
        (div_eq_iff (by positivity)).mp ih1
      have h2eq : ((walkPairSum W b (t + 1) (by omega) false : ℕ) : ℚ) =
          (walkRec b B (t + 1)).2 * (B : ℚ) ^ (2 * (t + 1)) :=
        (div_eq_iff (by positivity)).mp ih2
      constructor
      · rw [hs1]; push_cast; rw [hpow, h1eq, h2eq]; simp only [walkRec]; field_simp
      · rw [hs2]; push_cast; rw [hB1, hpow, h1eq, h2eq]; simp only [walkRec]; field_simp

private theorem walkRec_nonneg {b B : ℕ} (hB : 1 ≤ B) :
    ∀ t, 0 ≤ (walkRec b B t).1 ∧ 0 ≤ (walkRec b B t).2
  | 0 => by simp [walkRec]
  | t + 1 => by
      obtain ⟨h1, h2⟩ := walkRec_nonneg hB t
      have hB0 : (0 : ℚ) ≤ B := by exact_mod_cast (by omega : 0 ≤ B)
      have hB1 : (0 : ℚ) ≤ (B : ℚ) - 1 := by
        have : (1 : ℚ) ≤ B := by exact_mod_cast hB
        linarith
      simp only [walkRec]
      exact ⟨by positivity, mul_nonneg (div_nonneg hB1 hB0) (add_nonneg h1 h2)⟩

private theorem walkRec_bound {b B t : ℕ} (hb : 1 ≤ b) (h8b : 8 * b ≤ B) (h4t : 4 * t ≤ B)
    (ht : 1 ≤ t) :
    (walkRec b B t).1 ≤ (1 / 2 : ℚ) ^ (t - 1) * ((b : ℚ) / B) + 4 / (B : ℚ) ∧
      (walkRec b B t).1 + (walkRec b B t).2 ≤
        1 + (b : ℚ) / B + (2 - 2 * (1 / 2 : ℚ) ^ (t - 1)) * ((b : ℚ) / B) ^ 2 +
          (t : ℚ) * (4 * (b : ℚ) / (B : ℚ) ^ 2) := by
  induction t with
  | zero => omega
  | succ t' ih =>
      have hBpos : (0 : ℚ) < B := by
        have : 1 ≤ B := by omega
        exact_mod_cast this
      have hb0 : (0 : ℚ) ≤ b := by exact_mod_cast (by omega : 0 ≤ b)
      have hqb : (b : ℚ) / B ≤ 1 / 8 := by
        rw [div_le_div_iff₀ hBpos (by norm_num)]
        exact_mod_cast (by omega : b * 8 ≤ 1 * B)
      rcases Nat.eq_zero_or_pos t' with rfl | ht'
      · simp only [walkRec, zero_add, Nat.sub_self, pow_zero, one_mul, mul_one, mul_zero,
          add_zero, Nat.cast_one]
        have heq : (b : ℚ) / B + ((B : ℚ) - 1) / B = 1 + (b : ℚ) / B - 1 / B := by
          field_simp; ring
        have hpos1 : (0 : ℚ) ≤ 4 / (B : ℚ) := by positivity
        have hpos2 : (0 : ℚ) ≤ 4 * (b : ℚ) / (B : ℚ) ^ 2 := by positivity
        have h1 : (0 : ℚ) ≤ 1 / (B : ℚ) := by positivity
        constructor <;> linarith
      · have h4t' : 4 * t' ≤ B := by omega
        obtain ⟨ih1, ih2⟩ := ih h4t' ht'
        have hB1 : 1 ≤ B := by omega
        obtain ⟨hnn1, hnn2⟩ := walkRec_nonneg (b := b) hB1 t'
        have hstep_s : (walkRec b B (t' + 1)).1 =
            (((b : ℚ) - 1) / B) * (walkRec b B t').1 +
              (1 / (B : ℚ)) * ((walkRec b B t').1 + (walkRec b B t').2) := by
          simp only [walkRec]; field_simp; ring
        have hstep_tot : (walkRec b B (t' + 1)).1 + (walkRec b B (t' + 1)).2 =
            ((walkRec b B t').1 + (walkRec b B t').2) + (((b : ℚ) - 1) / B) * (walkRec b B t').1 := by
          simp only [walkRec]; field_simp; ring
        have htot_le_2 : (walkRec b B t').1 + (walkRec b B t').2 ≤ 2 := by
          have hp : (1 / 2 : ℚ) ^ (t' - 1) ≥ 0 := by positivity
          have hbb : ((b : ℚ) / B) ^ 2 ≤ 1 / 64 := by
            have := mul_le_mul hqb hqb (by positivity) (by positivity)
            nlinarith [sq ((b : ℚ) / B)]
          have htB : (t' : ℚ) / B ≤ 1 / 4 := by
            rw [div_le_div_iff₀ hBpos (by norm_num)]
            exact_mod_cast (by omega : t' * 4 ≤ 1 * B)
          have h4tB : (t' : ℚ) * (4 * (b : ℚ) / (B : ℚ) ^ 2) = 4 * ((t' : ℚ) / B) * ((b : ℚ) / B) := by
            field_simp
          have hb1 : 4 * ((t' : ℚ) / B) * ((b : ℚ) / B) ≤ 4 * (1 / 4) * (1 / 8) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left htB (by norm_num)) hqb (by positivity) (by positivity)
          have hb2 : (2 - 2 * (1 / 2 : ℚ) ^ (t' - 1)) * ((b : ℚ) / B) ^ 2 ≤ 2 * (1 / 64) := by
            have : 2 - 2 * (1 / 2 : ℚ) ^ (t' - 1) ≤ 2 := by linarith
            exact mul_le_mul this hbb (by positivity) (by norm_num)
          linarith
        have hbm1_le : ((b : ℚ) - 1) / B ≤ (b : ℚ) / B := by
          rw [div_le_div_iff₀ hBpos hBpos]; linarith
        have hbm1_nonneg : (0 : ℚ) ≤ ((b : ℚ) - 1) / B := by
          have : (1 : ℚ) ≤ b := by exact_mod_cast hb
          exact div_nonneg (by linarith) hBpos.le
        have hbm1_q : ((b : ℚ) - 1) / B ≤ 1 / 4 := by linarith
        have ht_sub : t' = (t' - 1) + 1 := (Nat.sub_add_cancel ht').symm
        constructor
        · rw [hstep_s, Nat.add_sub_cancel]
          have h1 : (((b : ℚ) - 1) / B) * (walkRec b B t').1 ≤
              (1 / 4 : ℚ) * ((1 / 2 : ℚ) ^ (t' - 1) * ((b : ℚ) / B) + 4 / (B : ℚ)) := by
            calc (((b : ℚ) - 1) / B) * (walkRec b B t').1
                ≤ (1 / 4 : ℚ) * (walkRec b B t').1 :=
                  mul_le_mul_of_nonneg_right hbm1_q hnn1
              _ ≤ (1 / 4 : ℚ) * ((1 / 2 : ℚ) ^ (t' - 1) * ((b : ℚ) / B) + 4 / (B : ℚ)) :=
                  mul_le_mul_of_nonneg_left ih1 (by norm_num)
          have h2 : (1 / (B : ℚ)) * ((walkRec b B t').1 + (walkRec b B t').2) ≤ 2 / (B : ℚ) := by
            calc (1 / (B : ℚ)) * ((walkRec b B t').1 + (walkRec b B t').2)
                ≤ (1 / (B : ℚ)) * 2 := mul_le_mul_of_nonneg_left htot_le_2 (by positivity)
              _ = 2 / (B : ℚ) := by ring
          have hpow : (1 / 4 : ℚ) * ((1 / 2 : ℚ) ^ (t' - 1) * ((b : ℚ) / B)) ≤
              (1 / 2 : ℚ) ^ t' * ((b : ℚ) / B) := by
            conv_rhs => rw [ht_sub, pow_add, pow_one]
            have : (1 / 4 : ℚ) ≤ (1 / 2 : ℚ) * (1 / 2 : ℚ) := by norm_num
            have : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ (t' - 1) * ((b : ℚ) / B) := by positivity
            nlinarith
          have hBrem : (1 / 4 : ℚ) * (4 / (B : ℚ)) + 2 / (B : ℚ) ≤ 4 / (B : ℚ) := by
            rw [show (1 / 4 : ℚ) * (4 / (B : ℚ)) + 2 / (B : ℚ) = 3 / (B : ℚ) by ring]
            exact div_le_div_of_nonneg_right (by norm_num) hBpos.le
          calc (((b : ℚ) - 1) / B) * (walkRec b B t').1 +
                (1 / (B : ℚ)) * ((walkRec b B t').1 + (walkRec b B t').2)
              ≤ (1 / 4 : ℚ) * ((1 / 2 : ℚ) ^ (t' - 1) * ((b : ℚ) / B) + 4 / (B : ℚ)) +
                  2 / (B : ℚ) := add_le_add h1 h2
            _ = (1 / 4 : ℚ) * ((1 / 2 : ℚ) ^ (t' - 1) * ((b : ℚ) / B)) +
                  ((1 / 4 : ℚ) * (4 / (B : ℚ)) + 2 / (B : ℚ)) := by ring
            _ ≤ (1 / 2 : ℚ) ^ t' * ((b : ℚ) / B) + 4 / (B : ℚ) := add_le_add hpow hBrem
        · rw [hstep_tot, Nat.add_sub_cancel]
          have h1 : (((b : ℚ) - 1) / B) * (walkRec b B t').1 ≤
              ((b : ℚ) / B) * ((1 / 2 : ℚ) ^ (t' - 1) * ((b : ℚ) / B) + 4 / (B : ℚ)) :=
            mul_le_mul hbm1_le ih1 hnn1 (by positivity)
          have h2 : ((b : ℚ) / B) * ((1 / 2 : ℚ) ^ (t' - 1) * ((b : ℚ) / B) + 4 / (B : ℚ)) =
              (1 / 2 : ℚ) ^ (t' - 1) * ((b : ℚ) / B) ^ 2 + 4 * (b : ℚ) / (B : ℚ) ^ 2 := by
            ring
          have hpow : (1 / 2 : ℚ) ^ (t' - 1) = 2 * (1 / 2 : ℚ) ^ t' := by
            conv_rhs => rw [ht_sub, pow_add, pow_one]
            ring
          rw [Nat.cast_add, Nat.cast_one]
          calc ((walkRec b B t').1 + (walkRec b B t').2) + (((b : ℚ) - 1) / B) * (walkRec b B t').1
              ≤ (1 + (b : ℚ) / B + (2 - 2 * (1 / 2 : ℚ) ^ (t' - 1)) * ((b : ℚ) / B) ^ 2 +
                    (t' : ℚ) * (4 * (b : ℚ) / (B : ℚ) ^ 2)) +
                  ((1 / 2 : ℚ) ^ (t' - 1) * ((b : ℚ) / B) ^ 2 + 4 * (b : ℚ) / (B : ℚ) ^ 2) := by
                rw [← h2]; exact add_le_add ih2 h1
            _ = 1 + (b : ℚ) / B + (2 - 2 * (1 / 2 : ℚ) ^ t') * ((b : ℚ) / B) ^ 2 +
                  ((t' : ℚ) + 1) * (4 * (b : ℚ) / (B : ℚ) ^ 2) := by
                rw [hpow]; ring

/-- **Second-moment cluster death bound:** if `B = 64 k b`, `16 h1 ≤ b`, `1 ≤ k`, `1 ≤ b`,
`1 ≤ h1 ≤ T`, and `2 h1 ≤ N`, then `16 k · #{ω | W.survCount hb h1 hh1 ω = 0} ≤ b^N`. -/
theorem MarkovWalk.card_dead_mul_le {N T B b k h1 : ℕ} (W : MarkovWalk N T B)
    (hb : 1 ≤ b) (hk : 1 ≤ k) (hh1_pos : 1 ≤ h1) (hh1 : h1 ≤ T) (h2h1 : 2 * h1 ≤ N)
    (hB : B = 64 * k * b) (hh1b : 16 * h1 ≤ b) :
    16 * k * (Finset.univ.filter fun ω : Fin N → Fin b => W.survCount hb h1 hh1 ω = 0).card ≤
      b ^ N := by
  have h8b : 8 * b ≤ B := by rw [hB]; nlinarith
  have h4h1 : 4 * h1 ≤ B := by rw [hB]; nlinarith
  have hB_pos : 1 ≤ B := by rw [hB]; nlinarith
  have hwrec := (walkRec_bound hb h8b h4h1 hh1_pos).2
  have htot_q : (walkRec b B h1).1 + (walkRec b B h1).2 ≤ 1 + 1 / (16 * (k : ℚ)) := by
    have hk_pos : (0 : ℚ) < k := by exact_mod_cast hk
    have hb_pos : (0 : ℚ) < b := by exact_mod_cast hb
    have hB_eq : (B : ℚ) = 64 * (k : ℚ) * (b : ℚ) := by exact_mod_cast hB
    have hh1b_q : (h1 : ℚ) ≤ (b : ℚ) / 16 := by
      have : 16 * (h1 : ℚ) ≤ b := by exact_mod_cast hh1b
      linarith
    have hqb : (b : ℚ) / B = 1 / (64 * (k : ℚ)) := by rw [hB_eq]; field_simp
    have hterm1 : (2 - 2 * (1 / 2 : ℚ) ^ (h1 - 1)) * ((b : ℚ) / B) ^ 2 ≤ 1 / (64 * (k : ℚ)) := by
      have hk1q : (1 : ℚ) ≤ k := by exact_mod_cast hk
      have h2m : 2 - 2 * (1 / 2 : ℚ) ^ (h1 - 1) ≤ 2 := by
        have : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ (h1 - 1) := by positivity
        linarith
      have hsq : ((b : ℚ) / B) ^ 2 = 1 / (4096 * (k : ℚ) ^ 2) := by
        rw [hqb]; ring
      have hmul : 2 * (1 / (4096 * (k : ℚ) ^ 2)) ≤ 1 / (64 * (k : ℚ)) := by
        rw [show (2 : ℚ) * (1 / (4096 * (k : ℚ) ^ 2)) = 1 / (2048 * (k : ℚ) ^ 2) by ring]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      rw [hsq]
      exact (mul_le_mul_of_nonneg_right h2m (by positivity)).trans hmul
    have hterm2 : (h1 : ℚ) * (4 * (b : ℚ) / (B : ℚ) ^ 2) ≤ 1 / (64 * (k : ℚ)) := by
      have hk1q : (1 : ℚ) ≤ k := by exact_mod_cast hk
      have heq : (b : ℚ) * (4 * (b : ℚ) / (B : ℚ) ^ 2) = 1 / (1024 * (k : ℚ) ^ 2) := by
        rw [hB_eq]; field_simp; ring
      calc (h1 : ℚ) * (4 * (b : ℚ) / (B : ℚ) ^ 2)
          ≤ ((b : ℚ) / 16) * (4 * (b : ℚ) / (B : ℚ) ^ 2) :=
            mul_le_mul_of_nonneg_right hh1b_q (by positivity)
        _ = (1 / 16 : ℚ) * ((b : ℚ) * (4 * (b : ℚ) / (B : ℚ) ^ 2)) := by ring
        _ = 1 / (16384 * (k : ℚ) ^ 2) := by rw [heq]; ring
        _ ≤ 1 / (64 * (k : ℚ)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
    have hsum3 : 1 / (16 * (k : ℚ)) = 4 * (1 / (64 * (k : ℚ))) := by ring
    have h064 : (0 : ℚ) ≤ 1 / (64 * (k : ℚ)) := by positivity
    rw [hsum3]
    linarith [h064]
  have hpair := walkPairSum_eq_walkRec W b hB_pos h1 hh1 hh1_pos
  have hpair_tot : ((walkPairSum W b h1 hh1 true + walkPairSum W b h1 hh1 false : ℕ) : ℚ) ≤
      (B : ℚ) ^ (2 * h1) * (1 + 1 / (16 * (k : ℚ))) := by
    have hB2 : (0 : ℚ) < (B : ℚ) ^ (2 * h1) := by exact_mod_cast Nat.pow_pos hB_pos
    rw [← hpair.1, ← hpair.2, ← add_div, div_le_iff₀ hB2] at htot_q
    push_cast at htot_q ⊢
    linarith
  have hpair_nat : 16 * k * (walkPairSum W b h1 hh1 true + walkPairSum W b h1 hh1 false) ≤
      (16 * k + 1) * B ^ (2 * h1) := by
    have hkq : (0 : ℚ) < 16 * (k : ℚ) := by exact_mod_cast (by omega : 0 < 16 * k)
    have hmul1 := mul_le_mul_of_nonneg_left hpair_tot hkq.le
    have heq : 16 * (k : ℚ) * ((B : ℚ) ^ (2 * h1) * (1 + 1 / (16 * (k : ℚ)))) =
        (16 * (k : ℚ) + 1) * (B : ℚ) ^ (2 * h1) := by field_simp
    rw [heq] at hmul1
    exact_mod_cast hmul1
  have hsum_all : (∑ a₁ : Fin h1 → Fin B, ∑ a₂ : Fin h1 → Fin B,
        b ^ (W.prefixVars h1 hh1 a₁ ∩ W.prefixVars h1 hh1 a₂).card) =
      walkPairSum W b h1 hh1 true + walkPairSum W b h1 hh1 false := by
    unfold walkPairSum
    have hne : h1 ≠ 0 := by omega
    simp only [hne, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    by_cases he : a₁ ⟨h1 - 1, by omega⟩ = a₂ ⟨h1 - 1, by omega⟩ <;> simp [he]
  have hsum_sq := W.sum_survCount_sq hb h1 hh1 h2h1
  rw [hsum_all] at hsum_sq
  have hsum_sq_nat : 16 * k * b ^ (2 * h1) * (∑ ω : Fin N → Fin b, (W.survCount hb h1 hh1 ω) ^ 2) ≤
      (16 * k + 1) * b ^ N * B ^ (2 * h1) := by
    calc 16 * k * b ^ (2 * h1) * (∑ ω : Fin N → Fin b, (W.survCount hb h1 hh1 ω) ^ 2)
        = (b ^ (2 * h1) * b ^ (N - 2 * h1)) *
            (16 * k * (walkPairSum W b h1 hh1 true + walkPairSum W b h1 hh1 false)) := by
          rw [hsum_sq]; ring
      _ ≤ b ^ N * ((16 * k + 1) * B ^ (2 * h1)) := by
          rw [← pow_add, Nat.add_sub_cancel' h2h1]
          exact Nat.mul_le_mul_left _ hpair_nat
      _ = (16 * k + 1) * b ^ N * B ^ (2 * h1) := by ring
  have hsum1 : ∑ ω : Fin N → Fin b, W.survCount hb h1 hh1 ω = B ^ h1 * b ^ (N - h1) :=
    W.sum_survCount hb h1 hh1
  have h1st : b ^ h1 * ∑ ω : Fin N → Fin b, W.survCount hb h1 hh1 ω = B ^ h1 * b ^ N := by
    rw [hsum1, show b ^ h1 * (B ^ h1 * b ^ (N - h1)) = B ^ h1 * (b ^ h1 * b ^ (N - h1)) by ring,
      ← pow_add, Nat.add_sub_cancel' (by omega : h1 ≤ N)]
  have hvarZ : 16 * (k : ℤ) * ∑ ω : Fin N → Fin b,
        ((b ^ h1 : ℤ) * (W.survCount hb h1 hh1 ω : ℤ) - B ^ h1) ^ 2 ≤
      (b : ℤ) ^ N * (B : ℤ) ^ (2 * h1) := by
    have hsumZ : ∑ ω : Fin N → Fin b,
        ((b ^ h1 : ℤ) * (W.survCount hb h1 hh1 ω : ℤ) - B ^ h1) ^ 2 =
        (b : ℤ) ^ (2 * h1) * ∑ ω : Fin N → Fin b, ((W.survCount hb h1 hh1 ω : ℤ) ^ 2) -
          2 * (B : ℤ) ^ h1 * ((b : ℤ) ^ h1 * ∑ ω : Fin N → Fin b, (W.survCount hb h1 hh1 ω : ℤ)) +
          (b : ℤ) ^ N * (B : ℤ) ^ (2 * h1) := by
      have hexp : ∀ ω : Fin N → Fin b,
          ((b ^ h1 : ℤ) * (W.survCount hb h1 hh1 ω : ℤ) - B ^ h1) ^ 2 =
          (b : ℤ) ^ (2 * h1) * ((W.survCount hb h1 hh1 ω : ℤ) ^ 2) -
            (2 * (B : ℤ) ^ h1 * (b : ℤ) ^ h1) * (W.survCount hb h1 hh1 ω : ℤ) +
            (B : ℤ) ^ (2 * h1) := fun _ => by
        rw [show (2 * h1) = h1 * 2 by ring, pow_mul]; ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcard : (Fintype.card (Fin N → Fin b) : ℤ) = (b : ℤ) ^ N := by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; push_cast; rfl
      rw [hcard]; ring
    have h1Z : (b : ℤ) ^ h1 * ∑ ω : Fin N → Fin b, (W.survCount hb h1 hh1 ω : ℤ) =
        (B : ℤ) ^ h1 * (b : ℤ) ^ N := by exact_mod_cast h1st
    have hsqZ : 16 * (k : ℤ) * (b : ℤ) ^ (2 * h1) *
          ∑ ω : Fin N → Fin b, ((W.survCount hb h1 hh1 ω : ℤ) ^ 2) ≤
        (16 * (k : ℤ) + 1) * (b : ℤ) ^ N * (B : ℤ) ^ (2 * h1) := by exact_mod_cast hsum_sq_nat
    calc 16 * (k : ℤ) * ∑ ω : Fin N → Fin b,
          ((b ^ h1 : ℤ) * (W.survCount hb h1 hh1 ω : ℤ) - B ^ h1) ^ 2
        = (16 * (k : ℤ) * (b : ℤ) ^ (2 * h1) *
            ∑ ω : Fin N → Fin b, ((W.survCount hb h1 hh1 ω : ℤ) ^ 2)) -
          32 * (k : ℤ) * (B : ℤ) ^ h1 *
            ((b : ℤ) ^ h1 * ∑ ω : Fin N → Fin b, (W.survCount hb h1 hh1 ω : ℤ)) +
          16 * (k : ℤ) * (b : ℤ) ^ N * (B : ℤ) ^ (2 * h1) := by rw [hsumZ]; ring
      _ ≤ (16 * (k : ℤ) + 1) * (b : ℤ) ^ N * (B : ℤ) ^ (2 * h1) -
          32 * (k : ℤ) * (B : ℤ) ^ h1 * ((B : ℤ) ^ h1 * (b : ℤ) ^ N) +
          16 * (k : ℤ) * (b : ℤ) ^ N * (B : ℤ) ^ (2 * h1) := by rw [h1Z]; linarith
      _ = (b : ℤ) ^ N * (B : ℤ) ^ (2 * h1) := by
          rw [show 32 * (k : ℤ) * (B : ℤ) ^ h1 * ((B : ℤ) ^ h1 * (b : ℤ) ^ N) =
            32 * (k : ℤ) * (b : ℤ) ^ N * ((B : ℤ) ^ h1 * (B : ℤ) ^ h1) by ring, ← pow_add,
            show h1 + h1 = 2 * h1 by ring]
          ring
  set Bad := Finset.univ.filter fun ω : Fin N → Fin b => W.survCount hb h1 hh1 ω = 0
  have hsum_bad : (∑ _ω ∈ Bad, (B : ℤ) ^ (2 * h1)) =
      ∑ ω ∈ Bad, ((b ^ h1 : ℤ) * (W.survCount hb h1 hh1 ω : ℤ) - B ^ h1) ^ 2 := by
    refine Finset.sum_congr rfl fun ω hω => ?_
    rw [(Finset.mem_filter.mp hω).2]
    simp [← pow_mul, show h1 * 2 = 2 * h1 by ring]
  have hbadZ : (16 * k * Bad.card : ℤ) * (B : ℤ) ^ (2 * h1) ≤ (b : ℤ) ^ N * (B : ℤ) ^ (2 * h1) := by
    calc (16 * k * Bad.card : ℤ) * (B : ℤ) ^ (2 * h1)
        = 16 * (k : ℤ) * ∑ _ω ∈ Bad, (B : ℤ) ^ (2 * h1) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ = 16 * (k : ℤ) * ∑ ω ∈ Bad,
            ((b ^ h1 : ℤ) * (W.survCount hb h1 hh1 ω : ℤ) - B ^ h1) ^ 2 := by
          rw [hsum_bad]
      _ ≤ 16 * (k : ℤ) * ∑ ω : Fin N → Fin b,
            ((b ^ h1 : ℤ) * (W.survCount hb h1 hh1 ω : ℤ) - B ^ h1) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity)
            (by positivity)
      _ ≤ (b : ℤ) ^ N * (B : ℤ) ^ (2 * h1) := hvarZ
  have hB2_pos : (0 : ℤ) < (B : ℤ) ^ (2 * h1) := by exact_mod_cast Nat.pow_pos hB_pos
  exact_mod_cast Int.le_of_mul_le_mul_right hbadZ hB2_pos


/-- Initial edge `W.e0 (a 0)` lies in `W.prefixVars T ht a` for `T ≥ 1`. -/
theorem markovWalk_e0_mem_prefixVars {N T B : ℕ} (W : MarkovWalk N T B) (hT : 1 ≤ T)
    (a : Fin T → Fin B) : W.e0 (a ⟨0, hT⟩) ∈ W.prefixVars T (le_refl _) a := by
  have hmem : ∀ s (hs : 1 ≤ s) (hsT : s ≤ T),
      W.e0 (a ⟨0, hT⟩) ∈ W.prefixVars s hsT fun i => a ⟨i.1, by omega⟩ := by
    intro s hs hsT
    induction s with
    | zero => omega
    | succ s' ih =>
        rcases Nat.eq_zero_or_pos s' with rfl | hs'
        · simp [MarkovWalk.prefixVars]
        · obtain ⟨s0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s' ≠ 0)
          simp only [MarkovWalk.prefixVars, Finset.mem_insert]
          exact Or.inr (ih (by omega) (by omega))
  simpa using hmem T hT (le_refl _)

/-- Every step variable `W.step t0 (a t0) (a (t0 + 1))` lies in `W.prefixVars T`. -/
theorem markovWalk_step_mem_prefixVars {N T B : ℕ} (W : MarkovWalk N T B) (t0 : ℕ)
    (ht0 : t0 + 2 ≤ T) (a : Fin T → Fin B) :
    W.step ⟨t0, by omega⟩ (a ⟨t0, by omega⟩) (a ⟨t0 + 1, by omega⟩) ∈
      W.prefixVars T (le_refl _) a := by
  have hmem : ∀ s (ht1 : t0 + 2 ≤ s) (hs : s ≤ T),
      W.step ⟨t0, by omega⟩ (a ⟨t0, by omega⟩) (a ⟨t0 + 1, by omega⟩) ∈
        W.prefixVars s hs fun i => a ⟨i.1, by omega⟩ := by
    intro s ht1 hs
    induction s with
    | zero => omega
    | succ s' ih =>
        obtain ⟨s0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s' ≠ 0)
        by_cases hts : s0 = t0
        · subst hts; simp [MarkovWalk.prefixVars]
        · simp only [MarkovWalk.prefixVars, Finset.mem_insert]
          exact Or.inr (ih (by omega) (by omega))
  simpa using hmem T ht0 (le_refl _)


end MarkovWalkCore


/-! ## Section 5: General `0`/`1` and Keep-Rename Support-Preserving Substitutions -/

section SubstCore

/-- **General `0`/`1` variable substitution:** sets `v` to `1` if `setOne v`, to `x_v` if
`¬ setOne v ∧ keep v`, and to `0` otherwise. -/
noncomputable def substZeroOne (F : Type) [CommSemiring F] {ι : Type}
    (setOne keep : ι → Prop) [DecidablePred setOne] [DecidablePred keep] :
    MvPolynomial ι F →ₐ[F] MvPolynomial ι F :=
  MvPolynomial.aeval fun v => if setOne v then 1 else if keep v then MvPolynomial.X v else 0

/-- `substZeroOne` on a monomial with at least one killed variable evaluates to `0`. -/
theorem substZeroOne_monomial_of_killed (F : Type) [CommSemiring F] {ι : Type}
    (setOne keep : ι → Prop) [DecidablePred setOne] [DecidablePred keep]
    {μ : ι →₀ ℕ} (hkill : ∃ v ∈ μ.support, ¬ setOne v ∧ ¬ keep v) (c : F) :
    substZeroOne F setOne keep (MvPolynomial.monomial μ c) = 0 := by
  obtain ⟨v, hv, hns, hnk⟩ := hkill
  rw [substZeroOne, MvPolynomial.aeval_monomial]
  refine mul_eq_zero_of_right _ ?_
  rw [Finsupp.prod]
  refine Finset.prod_eq_zero hv ?_
  simp only [hns, ↓reduceIte, hnk]
  exact zero_pow (Finsupp.mem_support_iff.mp hv)

/-- `substZeroOne` on a monomial with no killed variables collapses `setOne` variables to `1`
and keeps `keep` variables. -/
theorem substZeroOne_monomial_eq (F : Type) [CommSemiring F] {ι : Type} [DecidableEq ι]
    (setOne keep : ι → Prop) [DecidablePred setOne] [DecidablePred keep]
    {μ : ι →₀ ℕ} (hno : ∀ v ∈ μ.support, setOne v ∨ keep v) (c : F) :
    substZeroOne F setOne keep (MvPolynomial.monomial μ c) =
      MvPolynomial.monomial (μ.filter fun v => ¬ setOne v) c := by
  rw [substZeroOne, MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq,
    MvPolynomial.algebraMap_eq]
  congr 1
  rw [Finsupp.prod, Finsupp.prod]
  have hsub : (μ.filter fun v => ¬ setOne v).support ⊆ μ.support := by
    intro v hv
    rw [Finsupp.mem_support_iff, Finsupp.filter_apply] at hv
    rw [Finsupp.mem_support_iff]
    intro hz
    simp [hz] at hv
  symm
  calc ∏ v ∈ (μ.filter fun v => ¬ setOne v).support,
        MvPolynomial.X v ^ ((μ.filter fun v => ¬ setOne v) v)
      = ∏ v ∈ μ.support, MvPolynomial.X v ^ ((μ.filter fun v => ¬ setOne v) v) := by
        refine Finset.prod_subset hsub fun v _ hvn => ?_
        rw [Finsupp.notMem_support_iff.mp hvn, pow_zero]
    _ = ∏ v ∈ μ.support,
          (if setOne v then 1 else if keep v then MvPolynomial.X v else 0) ^ μ v := by
        refine Finset.prod_congr rfl fun v hv => ?_
        by_cases hs : setOne v
        · simp [hs]
        · have hk : keep v := (hno v hv).resolve_left hs
          simp [hs, hk]

/-- `substZeroOne` reduces every individual `degreeOf v` (and sets `setOne`/`¬ keep` vars to `0`). -/
theorem substZeroOne_degreeOf_le (F : Type) [CommSemiring F] {ι : Type} [DecidableEq ι]
    (setOne keep : ι → Prop) [DecidablePred setOne] [DecidablePred keep]
    (Q : MvPolynomial ι F) (v : ι) :
    (substZeroOne F setOne keep Q).degreeOf v ≤ Q.degreeOf v := by
  classical
  rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup]
  refine Finset.sup_le fun ν hν => ?_
  rw [MvPolynomial.as_sum Q, map_sum] at hν
  obtain ⟨μ, hμ, hμν⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hν)
  by_cases hno : ∀ w ∈ μ.support, setOne w ∨ keep w
  · have hm : substZeroOne F setOne keep (MvPolynomial.monomial μ (Q.coeff μ)) =
        MvPolynomial.monomial (μ.filter fun w => ¬ setOne w) (Q.coeff μ) :=
      substZeroOne_monomial_eq F setOne keep hno (Q.coeff μ)
    rw [hm] at hμν
    have heq : ν = μ.filter fun w => ¬ setOne w :=
      Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hμν)
    subst heq
    have hle : (μ.filter fun w => ¬ setOne w) v ≤ μ v := by
      rw [Finsupp.filter_apply]
      split_ifs <;> omega
    exact hle.trans (Finset.le_sup (f := fun m : ι →₀ ℕ => m v) hμ)
  · push Not at hno
    rw [substZeroOne_monomial_of_killed F setOne keep hno] at hμν
    simp at hμν

/-- `substZeroOne` preserves `suppLe F τ` for every `τ`. -/
theorem substZeroOne_mem_suppLe (F : Type) [Field F] {ι : Type} [DecidableEq ι]
    (setOne keep : ι → Prop) [DecidablePred setOne] [DecidablePred keep]
    {τ : ℕ} {Q : MvPolynomial ι F}
    (hQ : ∀ μ ∈ Q.support, μ.support.card ≤ τ ∨ ∃ v ∈ μ.support, ¬ setOne v ∧ ¬ keep v) :
    substZeroOne F setOne keep Q ∈ suppLe F τ := by
  classical
  rw [mem_suppLe]
  intro ν hν
  rw [MvPolynomial.as_sum Q, map_sum] at hν
  obtain ⟨μ, hμ, hμν⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hν)
  rcases hQ μ hμ with hτ | hkill
  · by_cases hno : ∀ w ∈ μ.support, setOne w ∨ keep w
    · rw [substZeroOne_monomial_eq F setOne keep hno] at hμν
      have heq : ν = μ.filter fun w => ¬ setOne w :=
        Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hμν)
      subst heq
      have hsub : (μ.filter fun w => ¬ setOne w).support ⊆ μ.support := by
        intro w hw
        rw [Finsupp.mem_support_iff, Finsupp.filter_apply] at hw
        rw [Finsupp.mem_support_iff]
        intro hz; simp [hz] at hw
      exact (Finset.card_le_card hsub).trans hτ
    · push Not at hno
      rw [substZeroOne_monomial_of_killed F setOne keep hno] at hμν
      simp at hμν
  · rw [substZeroOne_monomial_of_killed F setOne keep hkill] at hμν
    simp at hμν


/-- Generic keep-and-rename `AlgHom` sending `v` with `keep v` to `X (g v)` and others to `0`,
preserving `suppLe F τ` and `HasIndegBound r` whenever `g` is injective on `keep`. -/
noncomputable def keepRename (F : Type) [CommSemiring F] {ι₁ ι₂ : Type}
    (keep : ι₁ → Prop) [DecidablePred keep] (g : ι₁ → ι₂) :
    MvPolynomial ι₁ F →ₐ[F] MvPolynomial ι₂ F :=
  MvPolynomial.aeval fun v => if keep v then MvPolynomial.X (g v) else 0

/-- Evaluation of `keepRename` on a surviving monomial supported inside `keep`. -/
theorem keepRename_monomial_eq (F : Type) [CommSemiring F] {ι₁ ι₂ : Type} [DecidableEq ι₂]
    (keep : ι₁ → Prop) [DecidablePred keep] (g : ι₁ → ι₂) {μ : ι₁ →₀ ℕ}
    (hno : ∀ v ∈ μ.support, keep v) (c : F) :
    keepRename F keep g (MvPolynomial.monomial μ c) =
      MvPolynomial.monomial (μ.mapDomain g) c := by
  rw [keepRename, MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq, MvPolynomial.algebraMap_eq,
    Finsupp.prod, Finsupp.prod_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp [pow_add])]
  congr 1
  rw [Finsupp.prod]
  refine Finset.prod_congr rfl fun v hv => ?_
  rw [ite_eq_left (hno v hv)]

/-- `keepRename` annihilates every monomial touching a variable outside `keep`. -/
theorem keepRename_monomial_of_killed (F : Type) [CommSemiring F] {ι₁ ι₂ : Type}
    (keep : ι₁ → Prop) [DecidablePred keep] (g : ι₁ → ι₂) {μ : ι₁ →₀ ℕ}
    (hk : ∃ v ∈ μ.support, ¬ keep v) (c : F) :
    keepRename F keep g (MvPolynomial.monomial μ c) = 0 := by
  obtain ⟨v, hv, hnv⟩ := hk
  rw [keepRename, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  have hz : (∏ u ∈ μ.support, (if keep u then MvPolynomial.X (g u) else (0 : MvPolynomial ι₂ F)) ^ μ u) = 0 := by
    refine Finset.prod_eq_zero hv ?_
    rw [ite_eq_right hnv]
    exact zero_pow (Finsupp.mem_support_iff.mp hv)
  rw [Finsupp.prod, hz, mul_zero]

/-- `keepRename` preserves bounded monomial support `suppLe F τ`. -/
theorem keepRename_mem_suppLe (F : Type) [Field F] {ι₁ ι₂ : Type} [DecidableEq ι₁] [DecidableEq ι₂]
    (keep : ι₁ → Prop) [DecidablePred keep] (g : ι₁ → ι₂) {τ : ℕ} {Q : MvPolynomial ι₁ F}
    (hQ : Q ∈ suppLe F τ) : keepRename F keep g Q ∈ suppLe F τ := by
  classical
  rw [mem_suppLe]
  intro ν hν
  rw [MvPolynomial.as_sum Q, map_sum] at hν
  obtain ⟨μ, hμ, hμν⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hν)
  by_cases hno : ∀ v ∈ μ.support, keep v
  · rw [keepRename_monomial_eq F keep g hno] at hμν
    obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hμν)
    exact (Finset.card_le_card Finsupp.mapDomain_support).trans
      (Finset.card_image_le.trans (hQ μ hμ))
  · push Not at hno
    rw [keepRename_monomial_of_killed F keep g hno] at hμν
    simp at hμν

/-- Individual degree at `g v` after `keepRename` is at most the original degree at `v`. -/
theorem keepRename_degreeOf_le_of_eq (F : Type) [CommSemiring F] {ι₁ ι₂ : Type}
    [DecidableEq ι₁] [DecidableEq ι₂] (keep : ι₁ → Prop) [DecidablePred keep] (g : ι₁ → ι₂)
    (hginj : ∀ v₁ v₂, keep v₁ → keep v₂ → g v₁ = g v₂ → v₁ = v₂)
    (Q : MvPolynomial ι₁ F) (v : ι₁) (hv : keep v) :
    (keepRename F keep g Q).degreeOf (g v) ≤ Q.degreeOf v := by
  classical
  rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup]
  refine Finset.sup_le fun ν hν => ?_
  rw [MvPolynomial.as_sum Q, map_sum] at hν
  obtain ⟨μ, hμ, hμν⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hν)
  by_cases hno : ∀ u ∈ μ.support, keep u
  · rw [keepRename_monomial_eq F keep g hno] at hμν
    obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hμν)
    rw [Finsupp.mapDomain_apply]
    change (∑ a ∈ μ.support, (Finsupp.single (g a) (μ a)) (g v)) ≤ _
    have heq : (∑ a ∈ μ.support, (Finsupp.single (g a) (μ a)) (g v)) = μ v := by
      simp only [Finsupp.single_apply]
      have hiff : ∀ a ∈ μ.support, (g a = g v ↔ a = v) := fun a ha =>
        ⟨fun h => hginj a v (hno a ha) hv h, fun h => h ▸ rfl⟩
      calc (∑ a ∈ μ.support, if g a = g v then μ a else 0)
          = ∑ a ∈ μ.support, if a = v then μ a else 0 :=
            Finset.sum_congr rfl fun a ha => by by_cases h : a = v <;> simp [(hiff a ha), h]
        _ = μ v := by
            rw [Finset.sum_ite_eq']
            split_ifs with hm
            · rfl
            · exact (Finsupp.notMem_support_iff.mp hm).symm
    rw [heq]
    exact Finset.le_sup (f := fun m : ι₁ →₀ ℕ => m v) hμ
  · push Not at hno
    rw [keepRename_monomial_of_killed F keep g hno] at hμν
    simp at hμν

/-- Variables with no surviving preimage under `g` have degree `0` after `keepRename`. -/
theorem keepRename_degreeOf_eq_zero (F : Type) [CommSemiring F] {ι₁ ι₂ : Type}
    [DecidableEq ι₁] [DecidableEq ι₂] (keep : ι₁ → Prop) [DecidablePred keep] (g : ι₁ → ι₂)
    (Q : MvPolynomial ι₁ F) (w : ι₂) (hno_pre : ∀ v, keep v → g v ≠ w) :
    (keepRename F keep g Q).degreeOf w = 0 := by
  classical
  rw [MvPolynomial.degreeOf_eq_sup]
  refine Nat.le_zero.mp (Finset.sup_le fun ν hν => ?_)
  rw [MvPolynomial.as_sum Q, map_sum] at hν
  obtain ⟨μ, _, hμν⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hν)
  by_cases hno : ∀ u ∈ μ.support, keep u
  · rw [keepRename_monomial_eq F keep g hno] at hμν
    obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hμν)
    rw [Finsupp.mapDomain_apply]
    change (∑ a ∈ μ.support, (Finsupp.single (g a) (μ a)) w) ≤ 0
    exact (Finset.sum_eq_zero fun a ha => by
      simp [hno_pre a (hno a ha)]).le
  · push Not at hno
    rw [keepRename_monomial_of_killed F keep g hno] at hμν
    simp at hμν


end SubstCore

end PNP.KLSSSupportTruncationCore
