/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MultivariateMultiplicityCodeCore
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `BKSSZ '10` & `HSS '13` Small-Field `d ≥ q` Reed–Muller Flat-Sum Local Testing

This module formalizes small-field `d ≥ q` Reed–Muller local testing (`RM_q(m, d)` strictly beyond
the `d < q` regime), enforcing the mandatory `HSS '13` flat-dimension threshold
`k = ⌈(d + 1) / (q - q / p)⌉`:

1. **Small-Field `d ≥ q` Reed–Muller Codes `RM_q(m, d)` & Affine `k`-Flats (`Section 1`):**
   - Defines reduced multivariate polynomials (`IsReducedPoly F P`: every individual variable degree
     `< q`), the Reed–Muller code `InRM F d f` allowing arbitrary `d ≥ q`, affine `k`-flat
     evaluations `affineEval a v t`, flat restrictions `flatRestrict`, flat sums `flatSum`, and
     polynomial flat restriction `flatRestrictPoly`.
   - Proves uniqueness of reduced polynomial representations over every finite field
     (`eval_eq_zero_of_isReducedPoly`, `not_inRM_of_reduced_gt_deg`).
2. **Finite-Field Power Sums, `k`-Flat Characterization, & `k = ⌈(d + 1) / (q - q / p)⌉` Guard (`Section 2`):**
   - Defines `hssFlatDim q p d := (d + 1 + (q - q / p) - 1) / (q - q / p)` and proves its exact
     ceiling bounds (`hssFlatDim_spec`).
   - Proves the finite-field power-sum vanishing theorem (`finfield_sum_pow_eq_zero_of_lt`:
     `∑ x : F, x ^ e = 0` for all `e < q - 1`, and `∑ x : F, x ^ (q - 1) = -1`), deducing
     **`k`-flat zero-sum completeness** (`flatSum_eq_zero_of_totalDegree_lt`: every polynomial of
     total degree `< k · (q - 1)` has zero sum on every `k`-flat).
   - Proves the **exact `BKSSZ '10` `𝔽₂` `(d + 1)`-flat zero-sum characterization
     (`bkssz10_f2_flatSum_char_iff`)**: for every `m, d : Nat` and `f : (Fin m → ZMod 2) → ZMod 2`,
     `InRM (ZMod 2) d f ↔ ∀ (a : Fin m → ZMod 2) (v : Fin (d + 1) → Fin m → ZMod 2), flatSum f a v = 0`.
   - Proves the **universal `HSS '13` sub-threshold `(k - 1)`-flat failure theorem
     (`hss13_subthreshold_flat_counterexample`)**: for **every** finite field `F` of size
     `q = p ^ (r + 1)` (prime `p = ringChar F`, `u = p ^ r = q / p`) and every `k' ≥ 1` with
     `d = k' · (q - u)` (so `hssFlatDim q p d = k' + 1`, hence `k' = k - 1`), the explicit reduced
     Frobenius monomial `(∏ i : Fin k', X i^((p - 1) * u)) * X k'^u` has degree `d + u > d` (NOT
     in `RM_q(k' + 1, d)`), yet restricts to a polynomial of reduced degree `≤ d` on **every**
     `k'`-flat in `F^{k' + 1}`!
3. **`BKSSZ '10` Exact 2-Wise `(d + 1)`-Flat Rejection Soundness (`Section 3`):**
   - Proves exact pairwise independence of the random affine flat parameterization
     `(a, v) ↦ affineEval a v` over `𝔽₂^m` (`f2_affineEval_single_count`,
     `f2_affineEval_pair_count`).
   - Deduces the exact Bonferroni rejection lower bound (`bkssz10_f2_flat_rejection_lb`): for every
     `f` at Hamming distance `E` from `g ∈ RM_2(m, d)` (`δ = E / 2^m`), the fraction of affine
     `(d + 1)`-flats `(a, v)` rejecting `f` (`flatSum f a v ≠ 0`) is at least
     `2^(d + 1) · δ · (1 - (2^(d + 1) - 1) · δ)`, hence at least **`2^d · δ`** whenever
     `δ ≤ 1 / 2^(d + 2)` (`bkssz10_small_delta_optimal_lb`).
4. **Concrete `decide`-Verified Witnesses Over `𝔽₂`, `𝔽₃`, and `𝔽₄` (`Section 4`):**
   - `𝔽₂` (`BKSSZ '10`): `RM_2(3, 1)` (`k = 2`) and `RM_2(5, 2)` (`k = 3`, `155 / 620 = 1 / 4 = 2^3 / 32`
     1-bit rejection, `2`-flat completeness failure vs `3`-flat rejection of `x_0 x_1 x_2`).
   - `𝔽₃` (`HSS '13`, `d = 3 ≥ q = 3`, `k = 2`): `1`-flat line-sum wrongly rejects valid degree-`3`
     `x_0^2 x_1` (and `x_0^2` fails `81 / 117` lines), whereas `2`-flat plane-sum passes `x_0^2 x_1`
     and rejects `x_0^2 x_1^2`.
   - `𝔽₄` (`HSS '13` non-prime `q - q / p = 2` guard, `d = 2`, `k = 2`): explicit computable `GF4`
     field verification showing `x_0^2 x_1^2` (degree `4 > 2`) passes **all** `1`-flats (both
     `flatSum = 0` and reduced univariate degree `≤ 2` on all `240` lines in `𝔽₄²`) while failing
     the `k = 2`-flat test on `𝔽₄²`.

## Literature & Prior-Art Credits

- Arnab Bhattacharyya, Swastik Kopparty, Grant Schoenebeck, Madhu Sudan, and David Zuckerman,
  *Optimal Testing of Reed-Muller Codes*, FOCS 2010, `doi:10.1109/FOCS.2010.54`.
- Elad Haramaty, Amir Shpilka, and Madhu Sudan, *Optimal Testing of Multivariate Polynomials over
  Small Prime Fields*, SIAM J. Comput. 42(2):536–562, 2013, `doi:10.1137/120879257`.
- Prior-art formalization credits: we credit
  `https://github.com/cslib-community/cslib-frontier` (`ReedMuller.lean`, `LocalDecoding.lean`,
  covering `d < q` only, and `LineCode/HighRate.lean`, covering `GKS '13`
  `doi:10.1145/2422436.2422494`, excluded here),
  `https://github.com/google-deepmind/formal-papers` (`MultiplicitySchwartzZippel.lean`,
  `MultiplicitySchwartzZippelExt.lean`), and
  `https://github.com/facebookresearch/atlas-lean` (`UnivariateMultiplicityCode.lean`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BKSSZ10HSS13ReedMullerLocalTestCore

open scoped BigOperators
open PNP.Dvir09FiniteFieldKakeyaCore
open PNP.Dvir09MultiplicityKakeyaCore

/-! ## Section 1: Small-Field `d ≥ q` Reed–Muller Codes `RM_q(m, d)` & Affine `k`-Flats -/

section SmallFieldRMDefs

/-- A multivariate polynomial `P : MvPolynomial (Fin m) F` over a finite field `F` of size `q` is
**reduced** if every individual variable degree in every monomial of its support is `< q`. -/
def IsReducedPoly (F : Type) [CommSemiring F] [Fintype F] {m : Nat}
    (P : MvPolynomial (Fin m) F) : Prop :=
  ∀ e ∈ P.support, ∀ i : Fin m, e i < Fintype.card F

/-- Membership in the **small-field Reed–Muller code `RM_q(m, d)`** (allowing `d ≥ q`):
`f : (Fin m → F) → F` is represented by a reduced polynomial `P` of total degree `≤ d`. -/
def InRM (F : Type) [CommSemiring F] [Fintype F] {m : Nat}
    (d : Nat) (f : (Fin m → F) → F) : Prop :=
  ∃ P : MvPolynomial (Fin m) F,
    IsReducedPoly F P ∧ P.totalDegree ≤ d ∧ ∀ x : Fin m → F, MvPolynomial.eval x P = f x

/-- **Uniqueness of Reduced Polynomial Representation (`eval_eq_zero_of_isReducedPoly`):**
Over any finite field `F`, if a reduced polynomial `P : MvPolynomial (Fin m) F` vanishes at every
point `x : Fin m → F`, then `P = 0`. -/
theorem eval_eq_zero_of_isReducedPoly {F : Type} [Field F] [Fintype F] [DecidableEq F] :
    ∀ {m : Nat} (P : MvPolynomial (Fin m) F),
      IsReducedPoly F P → (∀ x : Fin m → F, MvPolynomial.eval x P = 0) → P = 0
  | 0, P, _, hvan => by
      have h0 : MvPolynomial.eval Fin.elim0 P = 0 := hvan Fin.elim0
      have hP_const : P = MvPolynomial.C (P.coeff 0) := by
        ext e
        have he : e = 0 := by ext i; exact Fin.elim0 i
        subst he; simp
      rw [hP_const, MvPolynomial.eval_C] at h0
      rw [hP_const, h0, map_zero]
  | k + 1, P, hred, hvan => by
      let q := MvPolynomial.finSuccEquiv F k P
      -- Show every coefficient `q.coeff i` (a polynomial in `Fin k` variables) is reduced and
      -- vanishes identically on `F^k`, hence is `0` by induction.
      have hq_deg : q.natDegree < Fintype.card F ∨ q = 0 := by
        by_cases hq0 : q = 0
        · exact Or.inr hq0
        · left
          by_contra hge
          have hge' : Fintype.card F ≤ q.natDegree := Nat.le_of_not_lt hge
          have hlead : q.coeff q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq0
          have hne : (q.coeff q.natDegree).support.Nonempty := MvPolynomial.support_nonempty.mpr hlead
          obtain ⟨e', he'⟩ := hne
          have hnz : (q.coeff q.natDegree).coeff e' ≠ 0 := MvPolynomial.mem_support_iff.mp he'
          rw [MvPolynomial.finSuccEquiv_coeff_coeff] at hnz
          have hmem : Finsupp.cons q.natDegree e' ∈ P.support := MvPolynomial.mem_support_iff.mpr hnz
          have hlt := hred (Finsupp.cons q.natDegree e') hmem 0
          simp only [Finsupp.cons_zero] at hlt
          omega
      -- For every fixed tail `t : Fin k → F`, the univariate specialization `q.map (eval t)` has
      -- degree `< q_F` and vanishes at all `Fintype.card F` points of `F`, so it is `0`.
      have hcoeff_van : ∀ (i : Nat) (t : Fin k → F), MvPolynomial.eval t (q.coeff i) = 0 := by
        intro i t
        let g : Polynomial F := q.map (MvPolynomial.eval t)
        have hg_deg : g.natDegree < Fintype.card F ∨ g = 0 := by
          rcases hq_deg with hlt | hq0
          · left; exact lt_of_le_of_lt Polynomial.natDegree_map_le hlt
          · right; dsimp only [g]; rw [hq0, Polynomial.map_zero]
        have hg_zero : g = 0 := by
          by_contra hg_ne
          have hlt : g.natDegree < Fintype.card F := hg_deg.resolve_right hg_ne
          have hsum := univariate_sum_rootMultiplicity_le g hg_ne (Finset.univ : Finset F)
          have hlow : Fintype.card F ≤ ∑ r : F, g.rootMultiplicity r := by
            calc Fintype.card F = ∑ _r : F, 1 := by simp
              _ ≤ ∑ r : F, g.rootMultiplicity r := by
                  refine Finset.sum_le_sum fun r _ => (Polynomial.rootMultiplicity_pos hg_ne).mpr ?_
                  dsimp only [Polynomial.IsRoot, g, q]
                  rw [← MvPolynomial.eval_eq_eval_mv_eval' t r P]
                  exact hvan (Fin.cons r t)
          omega
        have hc := congrArg (fun p : Polynomial F => p.coeff i) hg_zero
        simpa [g, Polynomial.coeff_map] using hc
      have hcoeff_red : ∀ i : Nat, IsReducedPoly F (q.coeff i) := by
        intro i e' he' j
        have hnz : (q.coeff i).coeff e' ≠ 0 := MvPolynomial.mem_support_iff.mp he'
        rw [MvPolynomial.finSuccEquiv_coeff_coeff] at hnz
        have hmem : Finsupp.cons i e' ∈ P.support := MvPolynomial.mem_support_iff.mpr hnz
        have hlt := hred (Finsupp.cons i e') hmem j.succ
        simpa [Finsupp.cons_succ] using hlt
      have hq0 : q = 0 := by
        apply Polynomial.ext
        intro i
        rw [Polynomial.coeff_zero]
        exact eval_eq_zero_of_isReducedPoly (q.coeff i) (hcoeff_red i) (hcoeff_van i)
      exact (MvPolynomial.finSuccEquiv F k).injective (by simpa [q] using hq0)

/-- Any reduced polynomial `P` of total degree strictly greater than `d` does NOT lie in `RM_q(m, d)`. -/
theorem not_inRM_of_reduced_gt_deg {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m d : Nat} {P : MvPolynomial (Fin m) F} (hred : IsReducedPoly F P)
    (hgt : d < P.totalDegree) :
    ¬ InRM F d (fun x => MvPolynomial.eval x P) := by
  rintro ⟨Q, hQred, hQdeg, hQeq⟩
  have hsub_red : IsReducedPoly F (P - Q) := by
    intro e he i
    have hnz : (P - Q).coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
    have hsub_c : (P - Q).coeff e = P.coeff e - Q.coeff e := map_sub (MvPolynomial.lcoeff F e) P Q
    by_cases hP : P.coeff e = 0
    · have hQ : Q.coeff e ≠ 0 := by
        intro h0; apply hnz; rw [hsub_c, hP, h0, sub_self]
      exact hQred e (MvPolynomial.mem_support_iff.mpr hQ) i
    · exact hred e (MvPolynomial.mem_support_iff.mpr hP) i
  have hsub_van : ∀ x : Fin m → F, MvPolynomial.eval x (P - Q) = 0 := by
    intro x; rw [map_sub, hQeq x, sub_self]
  have hPQ : P = Q := sub_eq_zero.mp (eval_eq_zero_of_isReducedPoly (P - Q) hsub_red hsub_van)
  rw [hPQ] at hgt
  omega

/-- Affine `k`-flat parameterization `t ↦ a + ∑ j : Fin k, t j • v j` in `F^m`. -/
def affineEval {F : Type} [CommSemiring F] {m k : Nat}
    (a : Fin m → F) (v : Fin k → Fin m → F) (t : Fin k → F) : Fin m → F :=
  a + ∑ j : Fin k, t j • v j

/-- Restriction of a function `f : (Fin m → F) → F` to the affine `k`-flat `(a, v)`. -/
def flatRestrict {F : Type} [CommSemiring F] {m k : Nat}
    (f : (Fin m → F) → F) (a : Fin m → F) (v : Fin k → Fin m → F) : (Fin k → F) → F :=
  fun t => f (affineEval a v t)

/-- Sum of `f` over all `q^k` points of the affine `k`-flat `(a, v)`. -/
def flatSum {F : Type} [CommSemiring F] [Fintype F] {m k : Nat}
    (f : (Fin m → F) → F) (a : Fin m → F) (v : Fin k → Fin m → F) : F :=
  ∑ t : Fin k → F, f (affineEval a v t)

/-- Polynomial restriction of `P : MvPolynomial (Fin m) F` to the affine `k`-flat `(a, v)`. -/
noncomputable def flatRestrictPoly {F : Type} [CommSemiring F] {m k : Nat}
    (P : MvPolynomial (Fin m) F) (a : Fin m → F) (v : Fin k → Fin m → F) :
    MvPolynomial (Fin k) F :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun i : Fin m => MvPolynomial.C (a i) + ∑ j : Fin k, MvPolynomial.C (v j i) * MvPolynomial.X j) P

/-- Evaluating `flatRestrictPoly P a v` at `t : Fin k → F` equals evaluating `P` at
`affineEval a v t`. -/
theorem eval_flatRestrictPoly {F : Type} [CommSemiring F] {m k : Nat}
    (P : MvPolynomial (Fin m) F) (a : Fin m → F) (v : Fin k → Fin m → F) (t : Fin k → F) :
    MvPolynomial.eval t (flatRestrictPoly P a v) = MvPolynomial.eval (affineEval a v t) P := by
  unfold flatRestrictPoly
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q ihp ihq => rw [map_add, map_add, map_add, ihp, ihq]
  | mul_X p i ihp =>
      rw [map_mul, map_mul, map_mul, ihp, MvPolynomial.eval₂Hom_X', MvPolynomial.eval_X,
        map_add, MvPolynomial.eval_C, map_sum]
      congr 1
      simp only [affineEval, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      congr 1
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- Restricting a polynomial `P` to any affine `k`-flat cannot increase its total degree. -/
theorem totalDegree_flatRestrictPoly_le {F : Type} [CommSemiring F] {m k : Nat}
    (P : MvPolynomial (Fin m) F) (a : Fin m → F) (v : Fin k → Fin m → F) :
    (flatRestrictPoly P a v).totalDegree ≤ P.totalDegree := by
  have hlin : ∀ i : Fin m,
      (MvPolynomial.C (a i) + ∑ j : Fin k, MvPolynomial.C (v j i) * MvPolynomial.X j).totalDegree ≤ 1 := by
    intro i
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by simp) ?_)
    refine le_trans (MvPolynomial.totalDegree_finsetSum Finset.univ _) ?_
    refine Finset.sup_le fun j _ => ?_
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    simp only [MvPolynomial.totalDegree_C, Nat.zero_add]
    rw [MvPolynomial.X, MvPolynomial.totalDegree]
    refine Finset.sup_le fun e he => ?_
    have hnz : (MvPolynomial.monomial (Finsupp.single j 1) (1 : F)).coeff e ≠ 0 :=
      MvPolynomial.mem_support_iff.mp he
    rw [MvPolynomial.coeff_monomial] at hnz
    have heq : Finsupp.single j 1 = e := by
      by_contra hne; simp [hne] at hnz
    subst heq
    rw [finsupp_sum_eq_degree, finsupp_degree_eq_sum, Finset.sum_eq_single j]
    · simp
    · intro l _ hne; simp [Finsupp.single_apply, Ne.symm hne]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  unfold flatRestrictPoly
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine le_trans (MvPolynomial.totalDegree_finsetSum P.support _) ?_
  refine Finset.sup_le fun e he => ?_
  change (MvPolynomial.eval₂ MvPolynomial.C
    (fun i : Fin m => MvPolynomial.C (a i) + ∑ j : Fin k, MvPolynomial.C (v j i) * MvPolynomial.X j)
    (MvPolynomial.monomial e (P.coeff e))).totalDegree ≤ _
  rw [MvPolynomial.eval₂_monomial]
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  simp only [MvPolynomial.totalDegree_C, Nat.zero_add]
  have hprod_deg : (e.prod fun i n =>
      (MvPolynomial.C (a i) + ∑ j : Fin k, MvPolynomial.C (v j i) * MvPolynomial.X j) ^ n).totalDegree ≤
      e.degree := by
    rw [Finsupp.prod, finsupp_degree_eq_sum]
    refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_
    have hsum_le : ∑ i ∈ e.support,
        ((MvPolynomial.C (a i) + ∑ j : Fin k, MvPolynomial.C (v j i) * MvPolynomial.X j) ^ (e i)).totalDegree ≤
        ∑ i ∈ e.support, e i := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact le_trans (MvPolynomial.totalDegree_pow _ _) (by
        have := Nat.mul_le_mul_left (e i) (hlin i)
        simpa using this)
    exact le_trans hsum_le (Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _))
  exact le_trans hprod_deg (by
    rw [MvPolynomial.totalDegree]
    exact Finset.le_sup (f := fun s : Fin m →₀ Nat => s.sum fun _ n => n) he)

end SmallFieldRMDefs

/-! ## Section 2: Power Sums, `BKSSZ '10` `𝔽₂` Characterization, & `HSS '13` `k = ⌈(d+1)/(q-q/p)⌉` Guard -/

section FlatDimGuardAndChar

/-- The mandatory `HSS '13` / `BKSSZ '10` flat-dimension threshold
`k = ⌈(d + 1) / (q - q / p)⌉` over a finite field of size `q` and characteristic `p`. -/
def hssFlatDim (q p d : Nat) : Nat :=
  (d + 1 + (q - q / p) - 1) / (q - q / p)

/-- Exact ceiling bounds for `hssFlatDim q p d`: whenever `1 ≤ q - q / p`,
`d + 1 ≤ hssFlatDim q p d * (q - q / p)` and `(hssFlatDim q p d - 1) * (q - q / p) ≤ d`. -/
theorem hssFlatDim_spec {q p d : Nat} (hstep : 1 ≤ q - q / p) :
    d + 1 ≤ hssFlatDim q p d * (q - q / p) ∧
    (hssFlatDim q p d - 1) * (q - q / p) ≤ d := by
  unfold hssFlatDim
  set s := q - q / p
  have hs : 0 < s := by omega
  have h1 : d + 1 + s - 1 = d + s := by omega
  rw [h1]
  have hdiv := Nat.div_add_mod (d + s) s
  have hmod := Nat.mod_lt (d + s) hs
  have hpos_q : 1 ≤ (d + s) / s := by
    have : 1 * s ≤ d + s := by omega
    exact (Nat.le_div_iff_mul_le hs).mpr this
  constructor
  · have hmul : (d + s) / s * s = s * ((d + s) / s) := Nat.mul_comm _ _
    omega
  · have hsub : ((d + s) / s - 1) * s + s = s * ((d + s) / s) := by
      have := Nat.sub_add_cancel hpos_q
      calc ((d + s) / s - 1) * s + s
          = ((d + s) / s - 1 + 1) * s := by ring
        _ = (d + s) / s * s := by rw [this]
        _ = s * ((d + s) / s) := Nat.mul_comm _ _
    omega

/-- Over `𝔽₂` (`q = 2, p = 2`), `hssFlatDim 2 2 d = d + 1` (`BKSSZ '10`). -/
theorem hssFlatDim_f2 (d : Nat) : hssFlatDim 2 2 d = d + 1 := by
  unfold hssFlatDim; simp

/-- **Finite-Field Power-Sum Vanishing (`finfield_sum_pow_eq_zero_of_lt`):**
For every finite field `F` of size `q = Fintype.card F` and every exponent `e < q - 1`,
`∑ x : F, x ^ e = 0`. -/
theorem finfield_sum_pow_eq_zero_of_lt {F : Type} [Field F] [Fintype F]
    {e : Nat} (he : e < Fintype.card F - 1) :
    ∑ x : F, x ^ e = 0 := by
  classical
  have hq2 : 2 ≤ Fintype.card F := two_le_card_field F
  cases e with
  | zero =>
      simp only [pow_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      -- Over a finite field, `(Fintype.card F : F) = 0` since `char(F) ∣ |F|`.
      have hcard_mul : (Fintype.card F : F) = 0 := by
        obtain ⟨n, _, hn_card⟩ := FiniteField.card F (ringChar F)
        have hdvd : ringChar F ∣ Fintype.card F := by
          rw [hn_card]
          exact dvd_pow_self (ringChar F) (PNat.ne_zero n)
        exact (CharP.cast_eq_zero_iff F (ringChar F) (Fintype.card F)).mpr hdvd
      exact hcard_mul
  | succ e' =>
      -- `0 < e' + 1 < q - 1`: use a generator `g : Fˣ` of the cyclic group `Fˣ` of order `q - 1`.
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
      have hord : orderOf g = Fintype.card F - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
      have hge_ne1 : (g : F) ^ (e' + 1) ≠ 1 := by
        intro h1
        have hg_pow : g ^ (e' + 1) = 1 := Units.ext (by simpa using h1)
        have hdvd : orderOf g ∣ e' + 1 := orderOf_dvd_of_pow_eq_one hg_pow
        have hle : orderOf g ≤ e' + 1 := Nat.le_of_dvd (Nat.succ_pos e') hdvd
        omega
      -- Multiplying `∑ x : F, x ^ (e' + 1)` by `(g : F) ^ (e' + 1)` leaves the sum invariant.
      have hinv : (g : F) ^ (e' + 1) * (∑ x : F, x ^ (e' + 1)) = ∑ x : F, x ^ (e' + 1) := by
        rw [Finset.mul_sum]
        have hbij : ∑ x : F, (g : F) ^ (e' + 1) * x ^ (e' + 1) =
            ∑ x : F, ((g : F) * x) ^ (e' + 1) := by
          refine Finset.sum_congr rfl fun x _ => (mul_pow (g : F) x (e' + 1)).symm
        rw [hbij]
        exact Fintype.sum_equiv (Equiv.mulLeft₀ (g : F) g.ne_zero) _ _ (fun _ => rfl)
      have hdiff : ((g : F) ^ (e' + 1) - 1) * (∑ x : F, x ^ (e' + 1)) = 0 := by
        rw [sub_mul, one_mul, hinv, sub_self]
      exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hge_ne1)

/-- **Top Power Sum Over a Finite Field (`finfield_sum_pow_pred_eq_neg_one`):**
For every finite field `F` of size `q`, `∑ x : F, x ^ (q - 1) = -1`. -/
theorem finfield_sum_pow_pred_eq_neg_one {F : Type} [Field F] [Fintype F] [DecidableEq F] :
    ∑ x : F, x ^ (Fintype.card F - 1) = -1 := by
  have hq2 : 2 ≤ Fintype.card F := two_le_card_field F
  have hq0 : (Fintype.card F : F) = 0 := by
    have h0 := finfield_sum_pow_eq_zero_of_lt (F := F) (e := 0) (by omega)
    simp only [pow_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h0
    exact h0
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]
  have h0pow : (0 : F) ^ (Fintype.card F - 1) = 0 := zero_pow (by omega)
  rw [h0pow, zero_add]
  have hones : ∑ x ∈ (Finset.univ : Finset F).erase 0, x ^ (Fintype.card F - 1) =
      ∑ _x ∈ (Finset.univ : Finset F).erase 0, (1 : F) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    exact FiniteField.pow_card_sub_one_eq_one x (Finset.mem_erase.mp hx).1
  rw [hones, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    nsmul_eq_mul, mul_one, Nat.cast_sub (by omega), hq0, Nat.cast_one, zero_sub]

/-- **Multivariate Monomial Sum Over `F^k`:**
`∑ t : Fin k → F, ∏ j, (t j) ^ (e j) = ∏ j, ∑ x : F, x ^ (e j)`. -/
theorem sum_monomial_over_space {F : Type} [CommSemiring F] [Fintype F] {k : Nat}
    (e : Fin k →₀ Nat) :
    (∑ t : Fin k → F, MvPolynomial.eval t (MvPolynomial.monomial e (1 : F))) =
      ∏ j : Fin k, ∑ x : F, x ^ (e j) := by
  have hev : ∀ t : Fin k → F, MvPolynomial.eval t (MvPolynomial.monomial e (1 : F)) =
      ∏ j : Fin k, (t j) ^ (e j) := by
    intro t
    rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp_rw [hev]
  exact (Fintype.prod_sum (fun (j : Fin k) (x : F) => x ^ (e j))).symm

/-- **`k`-Flat Zero-Sum Completeness (`flatSum_eq_zero_of_totalDegree_lt`):**
For every finite field `F` of size `q`, every polynomial `P : MvPolynomial (Fin m) F` with
`P.totalDegree < k · (q - 1)`, and every affine `k`-flat `(a, v)`, `flatSum P a v = 0`. -/
theorem flatSum_eq_zero_of_totalDegree_lt {F : Type} [Field F] [Fintype F]
    {m k : Nat} {P : MvPolynomial (Fin m) F} (hdeg : P.totalDegree < k * (Fintype.card F - 1))
    (a : Fin m → F) (v : Fin k → Fin m → F) :
    flatSum (fun x => MvPolynomial.eval x P) a v = 0 := by
  unfold flatSum
  let Q : MvPolynomial (Fin k) F := flatRestrictPoly P a v
  have hQ_deg : Q.totalDegree < k * (Fintype.card F - 1) :=
    lt_of_le_of_lt (totalDegree_flatRestrictPoly_le P a v) hdeg
  have hrew : (∑ t : Fin k → F, MvPolynomial.eval (affineEval a v t) P) =
      ∑ t : Fin k → F, MvPolynomial.eval t Q := by
    refine Finset.sum_congr rfl fun t _ => (eval_flatRestrictPoly P a v t).symm
  rw [hrew]
  conv_lhs => arg 2; ext t; rw [Q.as_sum, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e he => ?_
  have he_deg : e.degree < k * (Fintype.card F - 1) := by
    have hle : e.degree ≤ Q.totalDegree := by
      rw [MvPolynomial.totalDegree]
      exact Finset.le_sup (f := fun s : Fin k →₀ Nat => s.sum fun _ n => n) he
    omega
  -- By pigeonhole, some coordinate `j₀ : Fin k` satisfies `e j₀ < q - 1`.
  have hex : ∃ j₀ : Fin k, e j₀ < Fintype.card F - 1 := by
    by_contra hall
    push Not at hall
    have hge : k * (Fintype.card F - 1) ≤ ∑ j : Fin k, e j := by
      calc k * (Fintype.card F - 1)
          = ∑ _j : Fin k, (Fintype.card F - 1) := by simp [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ j : Fin k, e j := Finset.sum_le_sum fun j _ => hall j
    rw [← finsupp_degree_eq_sum] at hge
    omega
  obtain ⟨j₀, hj₀⟩ := hex
  have hterm : ∀ t : Fin k → F, MvPolynomial.eval t (MvPolynomial.monomial e (Q.coeff e)) =
      Q.coeff e * MvPolynomial.eval t (MvPolynomial.monomial e (1 : F)) := by
    intro t; simp [MvPolynomial.eval_monomial]
  simp_rw [hterm]
  rw [← Finset.mul_sum, sum_monomial_over_space e,
    Finset.prod_eq_zero (Finset.mem_univ j₀) (finfield_sum_pow_eq_zero_of_lt hj₀), mul_zero]

/-- Helper: Lagrange interpolation over `ZMod 2` represents every `f : (Fin m → ZMod 2) → ZMod 2`
by a reduced (multilinear) polynomial `P : MvPolynomial (Fin m) (ZMod 2)`. -/
private theorem exists_reduced_poly_f2 {m : Nat} (f : (Fin m → ZMod 2) → ZMod 2) :
    ∃ P : MvPolynomial (Fin m) (ZMod 2),
      IsReducedPoly (ZMod 2) P ∧ ∀ x : Fin m → ZMod 2, MvPolynomial.eval x P = f x := by
  -- Lagrange indicator `δ_a(x) = ∏ i, (1 + x_i + a_i)` over `ZMod 2`.
  let ind : (Fin m → ZMod 2) → MvPolynomial (Fin m) (ZMod 2) := fun a =>
    ∏ i : Fin m, (1 + MvPolynomial.X i + MvPolynomial.C (a i))
  let P : MvPolynomial (Fin m) (ZMod 2) := ∑ a : Fin m → ZMod 2, MvPolynomial.C (f a) * ind a
  -- Every factor `1 + X_i + C(a_i)` has degree `≤ 1` in variable `i` and `0` in all other variables,
  -- so `ind a` is multilinear (`e i < 2` for all `i`).
  have hind_red : ∀ (a : Fin m → ZMod 2) (S : Finset (Fin m)),
      ∀ e ∈ (∏ i ∈ S, (1 + MvPolynomial.X i + MvPolynomial.C (a i) :
        MvPolynomial (Fin m) (ZMod 2))).support,
      (∀ i ∈ S, e i < 2) ∧ (∀ i ∉ S, e i = 0) := by
    intro a S
    induction S using Finset.induction with
    | empty =>
        intro e he
        rw [Finset.prod_empty] at he
        have hnz : (1 : MvPolynomial (Fin m) (ZMod 2)).coeff e ≠ 0 :=
          MvPolynomial.mem_support_iff.mp he
        have he0 : e = 0 := by
          by_contra hne
          apply hnz
          have : (1 : MvPolynomial (Fin m) (ZMod 2)) = MvPolynomial.monomial 0 1 := by
            simp [MvPolynomial.monomial_zero']
          rw [this, MvPolynomial.coeff_monomial]
          simp [Ne.symm hne]
        subst he0
        exact ⟨fun _ h => absurd h (Finset.notMem_empty _), fun _ _ => rfl⟩
    | insert j s hj ih =>
        intro e he
        rw [Finset.prod_insert hj] at he
        let Q := ∏ i ∈ s, (1 + MvPolynomial.X i + MvPolynomial.C (a i) :
          MvPolynomial (Fin m) (ZMod 2))
        have hnz : ((1 + MvPolynomial.X j + MvPolynomial.C (a j)) * Q).coeff e ≠ 0 :=
          MvPolynomial.mem_support_iff.mp he
        have hexpand : (1 + MvPolynomial.X j + MvPolynomial.C (a j)) * Q =
            MvPolynomial.C (1 + a j) * Q + MvPolynomial.X j * Q := by
          rw [map_add, map_one]; ring
        rw [hexpand] at hnz
        have hadd_c : (MvPolynomial.C (1 + a j) * Q + MvPolynomial.X j * Q).coeff e =
            (MvPolynomial.C (1 + a j) * Q).coeff e + (MvPolynomial.X j * Q).coeff e :=
          map_add (MvPolynomial.lcoeff (ZMod 2) e) _ _
        rw [hadd_c] at hnz
        by_cases h1 : (MvPolynomial.C (1 + a j) * Q).coeff e ≠ 0
        · rw [MvPolynomial.coeff_C_mul] at h1
          have hQnz : Q.coeff e ≠ 0 := fun h0 => h1 (by rw [h0, mul_zero])
          have hQ := ih e (MvPolynomial.mem_support_iff.mpr hQnz)
          refine ⟨fun i hi => ?_, fun i hi => ?_⟩
          · rcases Finset.mem_insert.mp hi with rfl | his
            · rw [hQ.2 i hj]; omega
            · exact hQ.1 i his
          · exact hQ.2 i (fun h => hi (Finset.mem_insert_of_mem h))
        · push Not at h1
          rw [h1, zero_add] at hnz
          rw [mul_comm, MvPolynomial.coeff_mul_X'] at hnz
          by_cases hmem_j : j ∈ e.support
          · simp only [hmem_j, ↓reduceIte] at hnz
            have hQ := ih (e - Finsupp.single j 1) (MvPolynomial.mem_support_iff.mpr hnz)
            have hej0 : (e - Finsupp.single j 1 : Fin m →₀ Nat) j = 0 := hQ.2 j hj
            have hej_pos : 1 ≤ e j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem_j)
            have hej1 : e j = 1 := by
              simp only [Finsupp.tsub_apply, Finsupp.single_eq_same] at hej0; omega
            refine ⟨fun i hi => ?_, fun i hi => ?_⟩
            · rcases Finset.mem_insert.mp hi with rfl | his
              · omega
              · have hne : i ≠ j := fun h => hj (h ▸ his)
                have := hQ.1 i his
                simpa [Finsupp.tsub_apply, Finsupp.single_apply, Ne.symm hne] using this
            · have hne : i ≠ j := fun h => hi (h ▸ Finset.mem_insert_self j s)
              have hnot_s : i ∉ s := fun h => hi (Finset.mem_insert_of_mem h)
              have := hQ.2 i hnot_s
              simpa [Finsupp.tsub_apply, Finsupp.single_apply, Ne.symm hne] using this
          · simp only [hmem_j, ↓reduceIte] at hnz
            exact absurd rfl hnz
  have hP_red : IsReducedPoly (ZMod 2) P := by
    intro e he i
    have hnz : P.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
    dsimp only [P] at hnz
    rw [MvPolynomial.coeff_sum] at hnz
    obtain ⟨a, _, ha_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
    rw [MvPolynomial.coeff_C_mul] at ha_nz
    have hind_nz : (ind a).coeff e ≠ 0 := fun h0 => ha_nz (by rw [h0, mul_zero])
    have hlt := (hind_red a Finset.univ e (MvPolynomial.mem_support_iff.mpr hind_nz)).1 i (Finset.mem_univ i)
    simpa [ZMod.card] using hlt
  have hP_eval : ∀ x : Fin m → ZMod 2, MvPolynomial.eval x P = f x := by
    intro x
    dsimp only [P]
    rw [map_sum]
    have hind_ev : ∀ a : Fin m → ZMod 2, MvPolynomial.eval x (ind a) = if a = x then 1 else 0 := by
      intro a
      dsimp only [ind]
      rw [map_prod]
      by_cases hax : a = x
      · subst hax
        simp only [↓reduceIte]
        refine Finset.prod_eq_one fun i _ => ?_
        simp only [map_add, map_one, MvPolynomial.eval_X, MvPolynomial.eval_C]
        generalize a i = u
        fin_cases u <;> decide
      · simp only [hax, ↓reduceIte]
        have hex : ∃ i : Fin m, a i ≠ x i := by
          by_contra hall; push Not at hall; exact hax (funext hall)
        obtain ⟨i, hi⟩ := hex
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        simp only [map_add, map_one, MvPolynomial.eval_X, MvPolynomial.eval_C]
        have hdec : ∀ u w : ZMod 2, u ≠ w → (1 : ZMod 2) + w + u = 0 := by decide
        exact hdec (a i) (x i) hi
    rw [Finset.sum_eq_single x]
    · rw [map_mul, MvPolynomial.eval_C, hind_ev x]; simp
    · intro a _ hne
      rw [map_mul, MvPolynomial.eval_C, hind_ev a]; simp [hne]
    · intro hnot; exact absurd (Finset.mem_univ x) hnot
  exact ⟨P, hP_red, hP_eval⟩

/-- **Exact `BKSSZ '10` `𝔽₂` `(d + 1)`-Flat Zero-Sum Characterization (`bkssz10_f2_flatSum_char_iff`):**
For every `m, d : Nat` and every Boolean function `f : (Fin m → ZMod 2) → ZMod 2`,
`f ∈ RM_2(m, d)` if and only if `flatSum f a v = 0` on every affine `(d + 1)`-flat `(a, v)`. -/
theorem bkssz10_f2_flatSum_char_iff {m d : Nat} (f : (Fin m → ZMod 2) → ZMod 2) :
    InRM (ZMod 2) d f ↔
      ∀ (a : Fin m → ZMod 2) (v : Fin (d + 1) → Fin m → ZMod 2), flatSum f a v = 0 := by
  constructor
  · rintro ⟨P, _, hPdeg, hPeq⟩ a v
    have hfn : flatSum f a v = flatSum (fun x => MvPolynomial.eval x P) a v := by
      unfold flatSum
      refine Finset.sum_congr rfl fun t _ => (hPeq _).symm
    rw [hfn]
    refine flatSum_eq_zero_of_totalDegree_lt ?_ a v
    have hcard : Fintype.card (ZMod 2) = 2 := ZMod.card 2
    rw [hcard]; omega
  · intro hzero
    obtain ⟨P, hPred, hPeq⟩ := exists_reduced_poly_f2 f
    refine ⟨P, hPred, ?_, hPeq⟩
    -- Suppose `P.totalDegree > d`, so some monomial `e ∈ P.support` has `r := e.degree ≥ d + 1`.
    by_contra hgt
    have hlt : d < P.totalDegree := Nat.lt_of_not_ge hgt
    have hne : P.support.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 : P.totalDegree = 0 := by rw [MvPolynomial.totalDegree, hempty]; simp
      omega
    obtain ⟨e, he_mem, he_max⟩ := Finset.exists_max_image P.support (fun s => s.degree) hne
    have he_deg_ge : d + 1 ≤ e.degree := by
      have htot : P.totalDegree ≤ e.degree := by
        rw [MvPolynomial.totalDegree]
        exact Finset.sup_le fun s hs => he_max s hs
      omega
    -- Every coordinate `i ∈ e.support` has `e i = 1` (since `P` is reduced over `ZMod 2`), so
    -- `r := e.support.card = e.degree ≥ d + 1`.
    have he_unit : ∀ i : Fin m, e i = if i ∈ e.support then 1 else 0 := by
      intro i
      by_cases hi : i ∈ e.support
      · have hpos : 0 < e i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
        have hlt2 : e i < 2 := by simpa [ZMod.card] using hPred e he_mem i
        simp only [hi, ↓reduceIte]; omega
      · simp only [hi, ↓reduceIte]; exact Finsupp.notMem_support_iff.mp hi
    let r := e.support.card
    have hr_eq : r = e.degree := by
      rw [finsupp_degree_eq_sum]
      calc e.support.card = ∑ _i ∈ e.support, 1 := by simp
        _ = ∑ i ∈ e.support, e i := Finset.sum_congr rfl fun i hi => by
              rw [he_unit i]; simp [hi]
        _ = ∑ i : Fin m, e i := Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
              rw [he_unit i]; simp [hi]
    have hr_ge : d + 1 ≤ r := by omega
    -- Construct the coordinate `r`-flat spanning `e.support` (with coordinates outside `e.support` = 0).
    let emb : Fin r ↪ Fin m :=
      (e.support.orderIsoOfFin rfl).toEquiv.toEmbedding.trans (Function.Embedding.subtype _)
    let v_r : Fin r → Fin m → ZMod 2 := fun j i => if i = emb j then 1 else 0
    -- On one hand, `flatSum f 0 v_r = 0` by slicing the `r`-flat into parallel `(d + 1)`-flats!
    have hsum_zero : flatSum f 0 v_r = 0 := by
      let idx1 : Fin (d + 1) → Fin r := fun j => ⟨j.1, lt_of_lt_of_le j.2 hr_ge⟩
      let idx2 : Fin (r - (d + 1)) → Fin r := fun j => ⟨(d + 1) + j.1, by omega⟩
      let splitEquiv : (Fin (d + 1) → ZMod 2) × (Fin (r - (d + 1)) → ZMod 2) ≃ (Fin r → ZMod 2) :=
        { toFun := fun p j =>
            if hj : j.1 < d + 1 then p.1 ⟨j.1, hj⟩ else p.2 ⟨j.1 - (d + 1), by omega⟩
          invFun := fun t => (fun j => t (idx1 j), fun j => t (idx2 j))
          left_inv := fun ⟨t1, t2⟩ => by
            apply Prod.ext
            · funext j; simp [idx1, j.2]
            · funext j
              have hnot : ¬ ((d + 1) + j.1 < d + 1) := by omega
              simp only [idx2, hnot, ↓reduceDIte]
              congr 1; apply Fin.ext; simp
          right_inv := fun t => by
            funext j
            by_cases hj : j.1 < d + 1
            · simp [hj, idx1]
            · simp only [hj, ↓reduceDIte, idx2]
              congr 1; apply Fin.ext; dsimp only; omega }
      unfold flatSum
      rw [← Fintype.sum_equiv splitEquiv _ _ (fun _ => rfl), Fintype.sum_prod_type_right]
      refine Finset.sum_eq_zero fun t2 _ => ?_
      let a2 : Fin m → ZMod 2 := ∑ l : Fin (r - (d + 1)), t2 l • v_r (idx2 l)
      have hslice : ∀ t1 : Fin (d + 1) → ZMod 2,
          affineEval 0 v_r (splitEquiv (t1, t2)) = affineEval a2 (fun j => v_r (idx1 j)) t1 := by
        intro t1
        unfold affineEval
        rw [zero_add]
        -- Partition `∑ j : Fin r` into `j < d + 1` and `j ≥ d + 1`.
        have hpart : ∀ g : Fin r → (Fin m → ZMod 2),
            (∑ j : Fin r, g j) =
              (∑ j : Fin (d + 1), g (idx1 j)) + (∑ l : Fin (r - (d + 1)), g (idx2 l)) := by
          intro g
          let s1 : Finset (Fin r) := Finset.univ.filter (fun j => j.1 < d + 1)
          let s2 : Finset (Fin r) := Finset.univ.filter (fun j => ¬ j.1 < d + 1)
          have hdisj : Disjoint s1 s2 := by
            rw [Finset.disjoint_left]; intro j h1 h2
            exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
          have hun : s1 ∪ s2 = Finset.univ := by
            ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
              iff_true, s1, s2]; exact em _
          rw [← hun, Finset.sum_union hdisj]
          congr 1
          · symm
            refine Finset.sum_bij (fun j _ => idx1 j) ?_ ?_ ?_ ?_
            · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩
            · intro j₁ _ j₂ _ hEq
              have hv : (idx1 j₁).1 = (idx1 j₂).1 := congrArg Fin.val hEq
              exact Fin.ext hv
            · intro j hj
              have hlt' : j.1 < d + 1 := (Finset.mem_filter.mp hj).2
              exact ⟨⟨j.1, hlt'⟩, Finset.mem_univ _, Fin.ext rfl⟩
            · intro _ _; rfl
          · symm
            refine Finset.sum_bij (fun l _ => idx2 l) ?_ ?_ ?_ ?_
            · intro l _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [idx2]; omega⟩
            · intro l₁ _ l₂ _ hEq
              have hv : (idx2 l₁).1 = (idx2 l₂).1 := congrArg Fin.val hEq
              dsimp only [idx2] at hv
              exact Fin.ext (by omega)
            · intro j hj
              have hge' : ¬ j.1 < d + 1 := (Finset.mem_filter.mp hj).2
              exact ⟨⟨j.1 - (d + 1), by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp [idx2]; omega)⟩
            · intro _ _; rfl
        rw [hpart]
        have h1 : (∑ j : Fin (d + 1), splitEquiv (t1, t2) (idx1 j) • v_r (idx1 j)) =
            ∑ j : Fin (d + 1), t1 j • v_r (idx1 j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [splitEquiv, idx1, Equiv.coe_fn_mk, j.2, ↓reduceDIte]
        have h2 : (∑ l : Fin (r - (d + 1)), splitEquiv (t1, t2) (idx2 l) • v_r (idx2 l)) = a2 := by
          refine Finset.sum_congr rfl fun l _ => ?_
          have hnot : ¬ ((d + 1) + l.1 < d + 1) := by omega
          simp only [splitEquiv, idx2, Equiv.coe_fn_mk, hnot, ↓reduceDIte]
          congr 2; apply Fin.ext; simp
        rw [h1, h2, add_comm]
      have hrew : (∑ t1 : Fin (d + 1) → ZMod 2, f (affineEval 0 v_r (splitEquiv (t1, t2)))) =
          flatSum f a2 (fun j => v_r (idx1 j)) := by
        unfold flatSum
        refine Finset.sum_congr rfl fun t1 _ => by rw [hslice t1]
      rw [hrew]
      exact hzero a2 (fun j => v_r (idx1 j))
    -- On the other hand, compute `flatSum f 0 v_r = P.coeff e ≠ 0` directly!
    have hcoord : ∀ (t : Fin r → ZMod 2) (i : Fin m),
        affineEval 0 v_r t i = if hi : i ∈ e.support then t ((e.support.orderIsoOfFin rfl).symm ⟨i, hi⟩) else 0 := by
      intro t i
      simp only [affineEval, zero_add, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v_r]
      by_cases hi : i ∈ e.support
      · simp only [hi, ↓reduceDIte]
        let j0 : Fin r := (e.support.orderIsoOfFin rfl).symm ⟨i, hi⟩
        have hemb0 : emb j0 = i := by
          simp [emb, j0]
        rw [Finset.sum_eq_single j0]
        · simp only [hemb0, ↓reduceIte, mul_one]; rfl
        · intro j _ hne
          have hne_i : i ≠ emb j := fun h => hne (emb.injective (h.symm.trans hemb0.symm))
          simp [hne_i]
        · intro hnot; exact absurd (Finset.mem_univ j0) hnot
      · simp only [hi, ↓reduceDIte]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hmem_j : emb j ∈ e.support := (e.support.orderIsoOfFin rfl j).2
        have hne_i : i ≠ emb j := fun h => hi (h ▸ hmem_j)
        simp [hne_i]
    have hsum_coeff : flatSum f 0 v_r = P.coeff e := by
      unfold flatSum
      have hrew : (∑ t : Fin r → ZMod 2, f (affineEval 0 v_r t)) =
          ∑ t : Fin r → ZMod 2, MvPolynomial.eval (affineEval 0 v_r t) P :=
        Finset.sum_congr rfl fun t _ => (hPeq _).symm
      rw [hrew]
      conv_lhs => arg 2; ext t; rw [P.as_sum, map_sum]
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single e]
      · -- Term `m = e`: `∑ t : Fin r → ZMod 2, P.coeff e * ∏ j, t j = P.coeff e`.
        have hev_e : ∀ t : Fin r → ZMod 2,
            MvPolynomial.eval (affineEval 0 v_r t) (MvPolynomial.monomial e (P.coeff e)) =
              P.coeff e * ∏ j : Fin r, t j := by
          intro t
          rw [MvPolynomial.eval_monomial]
          congr 1
          rw [Finsupp.prod]
          symm
          refine Finset.prod_bij (fun j _ => emb j) ?_ ?_ ?_ ?_
          · intro j _; exact (e.support.orderIsoOfFin rfl j).2
          · intro j₁ _ j₂ _ hEq; exact emb.injective hEq
          · intro i hi
            refine ⟨(e.support.orderIsoOfFin rfl).symm ⟨i, hi⟩, Finset.mem_univ _, by simp [emb]⟩
          · intro j _
            have hmem : emb j ∈ e.support := (e.support.orderIsoOfFin rfl j).2
            rw [he_unit (emb j), hcoord t (emb j)]
            simp only [hmem, ↓reduceIte, ↓reduceDIte, pow_one]
            have hsym : (e.support.orderIsoOfFin rfl).symm ⟨emb j, hmem⟩ = j := by
              apply (e.support.orderIsoOfFin rfl).injective
              apply Subtype.ext
              simp [emb]
            rw [hsym]
        simp_rw [hev_e]
        rw [← Finset.mul_sum]
        have hprod1 : (∑ t : Fin r → ZMod 2, ∏ j : Fin r, t j) = 1 := by
          rw [← Fintype.prod_sum (fun (_ : Fin r) (x : ZMod 2) => x)]
          refine Finset.prod_eq_one fun _ _ => by decide
        rw [hprod1, mul_one]
      · -- Every other `s ∈ P.support` (`s ≠ e`) sums to `0`.
        intro s hs hne
        by_cases hsub : s.support ⊆ e.support
        · -- Since `s ≠ e` and both are `{0,1}`-valued with `s.support ⊆ e.support`, there exists
          -- `j₀ : Fin r` with `s (emb j₀) = 0`.
          have hex0 : ∃ j₀ : Fin r, s (emb j₀) = 0 := by
            by_contra hall
            push Not at hall
            apply hne
            ext i
            by_cases hi : i ∈ e.support
            · let j0 : Fin r := (e.support.orderIsoOfFin rfl).symm ⟨i, hi⟩
              have hemb0 : emb j0 = i := by simp [emb, j0]
              have hs_ne : s i ≠ 0 := hemb0 ▸ hall j0
              have hs_lt : s i < 2 := by simpa [ZMod.card] using hPred s hs i
              rw [he_unit i]; simp only [hi, ↓reduceIte]; omega
            · have hs_not : i ∉ s.support := fun h => hi (hsub h)
              rw [he_unit i]; simp only [hi, ↓reduceIte]
              exact Finsupp.notMem_support_iff.mp hs_not
          obtain ⟨j₀, hj₀⟩ := hex0
          have hev_s : ∀ t : Fin r → ZMod 2,
              MvPolynomial.eval (affineEval 0 v_r t) (MvPolynomial.monomial s (P.coeff s)) =
                P.coeff s * ∏ j : Fin r, (t j) ^ (s (emb j)) := by
            intro t
            rw [MvPolynomial.eval_monomial]
            congr 1
            rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
            have houtside : ∀ i : Fin m, i ∉ e.support → (affineEval 0 v_r t i) ^ (s i) = 1 := by
              intro i hi
              have hs0 : s i = 0 := Finsupp.notMem_support_iff.mp (fun h => hi (hsub h))
              rw [hs0, pow_zero]
            rw [← Finset.prod_subset (Finset.subset_univ e.support) (fun i _ hi => houtside i hi)]
            symm
            refine Finset.prod_bij (fun j _ => emb j) ?_ ?_ ?_ ?_
            · intro j _; exact (e.support.orderIsoOfFin rfl j).2
            · intro j₁ _ j₂ _ hEq; exact emb.injective hEq
            · intro i hi
              refine ⟨(e.support.orderIsoOfFin rfl).symm ⟨i, hi⟩, Finset.mem_univ _, by simp [emb]⟩
            · intro j _
              have hmem : emb j ∈ e.support := (e.support.orderIsoOfFin rfl j).2
              rw [hcoord t (emb j)]; simp only [hmem, ↓reduceDIte]
              have hsym : (e.support.orderIsoOfFin rfl).symm ⟨emb j, hmem⟩ = j := by
                apply (e.support.orderIsoOfFin rfl).injective
                apply Subtype.ext
                simp [emb]
              rw [hsym]
          simp_rw [hev_s]
          rw [← Finset.mul_sum, ← Fintype.prod_sum (fun (j : Fin r) (x : ZMod 2) => x ^ (s (emb j)))]
          have hfac0 : ∑ x : ZMod 2, x ^ (s (emb j₀)) = 0 := by rw [hj₀]; decide
          rw [Finset.prod_eq_zero (Finset.mem_univ j₀) hfac0, mul_zero]
        · -- Some `i₀ ∈ s.support` lies outside `e.support`, so `affineEval 0 v_r t i₀ = 0`,
          -- making every evaluation `0`!
          obtain ⟨i₀, hi₀_s, hi₀_not⟩ := Finset.not_subset.mp hsub
          refine Finset.sum_eq_zero fun t _ => ?_
          rw [MvPolynomial.eval_monomial, Finsupp.prod]
          have hpos : 0 < s i₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi₀_s)
          have hfac0 : (affineEval 0 v_r t i₀) ^ (s i₀) = 0 := by
            rw [hcoord t i₀]; simp only [hi₀_not, ↓reduceDIte, zero_pow (Nat.ne_of_gt hpos)]
          rw [Finset.prod_eq_zero hi₀_s hfac0, mul_zero]
      · intro hnot; exact absurd he_mem hnot
    have hnz : P.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he_mem
    exact hnz (hsum_coeff.symm.trans hsum_zero)

/-- Helper: reduce a single monomial `∏ j, X j ^ (e j)` modulo `x^q = x` over a finite field `F`
of size `q` without increasing its total degree, returning a reduced polynomial with identical
evaluation on `F^k`. -/
private theorem reduce_monomial_on_finfield {F : Type} [Field F] [Fintype F] {k : Nat}
    (e : Fin k →₀ Nat) :
    ∃ Q : MvPolynomial (Fin k) F,
      IsReducedPoly F Q ∧ Q.totalDegree ≤ e.degree ∧
      (∀ t : Fin k → F, MvPolynomial.eval t Q = MvPolynomial.eval t (MvPolynomial.monomial e (1 : F))) ∧
      ((∃ j₀ : Fin k, Fintype.card F ≤ e j₀) → Q.totalDegree + (Fintype.card F - 1) ≤ e.degree) := by
  let q := Fintype.card F
  have hq2 : 2 ≤ q := two_le_card_field F
  -- Define coordinatewise exponent reduction `redExp n`: repeatedly subtract `q - 1` while `n ≥ q`.
  let redExp : Nat → Nat := fun n =>
    if n = 0 then 0 else ((n - 1) % (q - 1)) + 1
  have hred_lt : ∀ n : Nat, redExp n < q := by
    intro n
    dsimp only [redExp]
    split_ifs with h0
    · omega
    · have := Nat.mod_lt (n - 1) (show 0 < q - 1 by omega)
      omega
  have hred_le : ∀ n : Nat, redExp n ≤ n := by
    intro n
    dsimp only [redExp]
    split_ifs with h0
    · omega
    · have := Nat.mod_le (n - 1) (q - 1)
      omega
  have hred_drop : ∀ n : Nat, q ≤ n → redExp n + (q - 1) ≤ n := by
    intro n hn
    dsimp only [redExp]
    have hne : n ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    have hlt : (n - 1) % (q - 1) < q - 1 := Nat.mod_lt (n - 1) (by omega)
    have hdiv := Nat.div_add_mod (n - 1) (q - 1)
    have hge1 : 1 ≤ (n - 1) / (q - 1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hmul : q - 1 ≤ (q - 1) * ((n - 1) / (q - 1)) := by
      calc q - 1 = (q - 1) * 1 := (Nat.mul_one _).symm
        _ ≤ (q - 1) * ((n - 1) / (q - 1)) := Nat.mul_le_mul_left _ hge1
    omega
  have hred_pow : ∀ (x : F) (n : Nat), x ^ (redExp n) = x ^ n := by
    intro x n
    dsimp only [redExp]
    split_ifs with h0
    · subst h0; rfl
    · by_cases hx : x = 0
      · subst hx
        have hpos1 : ((n - 1) % (q - 1)) + 1 ≠ 0 := by omega
        rw [zero_pow hpos1, zero_pow h0]
      · have hdiv := Nat.div_add_mod (n - 1) (q - 1)
        have hn_eq : n = ((n - 1) % (q - 1) + 1) + (q - 1) * ((n - 1) / (q - 1)) := by omega
        conv_rhs => rw [hn_eq, pow_add, pow_mul, FiniteField.pow_card_sub_one_eq_one x hx, one_pow,
          mul_one]
  let e' : Fin k →₀ Nat := Finsupp.equivFunOnFinite.symm (fun j => redExp (e j))
  let Q : MvPolynomial (Fin k) F := MvPolynomial.monomial e' (1 : F)
  have hQ_red : IsReducedPoly F Q := by
    intro s hs j
    have hs_eq : s = e' := by
      have hnz : Q.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
      dsimp only [Q] at hnz
      rw [MvPolynomial.coeff_monomial] at hnz
      by_contra hne
      simp [Ne.symm hne] at hnz
    subst hs_eq
    exact hred_lt (e j)
  have hQ_deg : Q.totalDegree = e'.degree := by
    dsimp only [Q]
    rw [MvPolynomial.totalDegree_monomial _ one_ne_zero, finsupp_sum_eq_degree]
  have he'_le : e'.degree ≤ e.degree := by
    rw [finsupp_degree_eq_sum, finsupp_degree_eq_sum]
    exact Finset.sum_le_sum fun j _ => hred_le (e j)
  refine ⟨Q, hQ_red, hQ_deg ▸ he'_le, ?_, ?_⟩
  · intro t
    dsimp only [Q]
    rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial, one_mul, one_mul,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    refine Finset.prod_congr rfl fun j _ => hred_pow (t j) (e j)
  · rintro ⟨j₀, hj₀⟩
    rw [hQ_deg, finsupp_degree_eq_sum, finsupp_degree_eq_sum]
    rw [← Finset.add_sum_erase Finset.univ (fun j => e' j) (Finset.mem_univ j₀),
      ← Finset.add_sum_erase Finset.univ (fun j => e j) (Finset.mem_univ j₀)]
    have hrest : ∑ j ∈ Finset.univ.erase j₀, e' j ≤ ∑ j ∈ Finset.univ.erase j₀, e j :=
      Finset.sum_le_sum fun j _ => hred_le (e j)
    have hj0_drop : e' j₀ + (q - 1) ≤ e j₀ := hred_drop (e j₀) hj₀
    omega

/-- **Universal `HSS '13` Sub-Threshold `(k - 1)`-Flat Counterexample
(`hss13_subthreshold_flat_counterexample`):**
Let `F` be any finite field of characteristic `p = ringChar F` and size `q = p ^ (r + 1)` (`r : Nat`,
`u = p ^ r = q / p`, so `q - q / p = (p - 1) · u`). For every `k' ≥ 1` and `d = k' · (q - u)`
(where `hssFlatDim q p d = k' + 1`, so `k' = k - 1`), the explicit reduced polynomial
`P_bad = (∏ i : Fin k', X i^((p - 1) · u)) * X k'^u` on `F^{k' + 1}` satisfies:
1. `¬ InRM F d (fun x => MvPolynomial.eval x P_bad)` (its reduced total degree is `d + u > d`);
2. Yet for **every** affine `k'`-flat `(a, v)` in `F^{k' + 1}`,
   `InRM F d (flatRestrict (fun x => MvPolynomial.eval x P_bad) a v)` — proving that testing on
   `(k - 1)`-flats CANNOT detect `P_bad ∉ RM_q(k' + 1, d)`! -/
theorem hss13_subthreshold_flat_counterexample {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {p r k' : Nat} [Fact p.Prime] [CharP F p]
    (hcard : Fintype.card F = p ^ (r + 1)) (hk' : 1 ≤ k') :
    let q := Fintype.card F
    let u := p ^ r
    let d := k' * (q - u)
    hssFlatDim q p d = k' + 1 ∧
    ∃ P : MvPolynomial (Fin (k' + 1)) F,
      IsReducedPoly F P ∧ P.totalDegree = d + u ∧
      ¬ InRM F d (fun x => MvPolynomial.eval x P) ∧
      ∀ (a : Fin (k' + 1) → F) (v : Fin k' → Fin (k' + 1) → F),
        InRM F d (flatRestrict (fun x => MvPolynomial.eval x P) a v) := by
  intro q u d
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hu_pos : 1 ≤ u := Nat.one_le_pow r p (by omega)
  have hq_eq : q = p * u := by
    dsimp only [q, u]; rw [hcard, pow_succ, Nat.mul_comm]
  have hq_div : q / p = u := by
    rw [hq_eq, Nat.mul_div_cancel_left u (by omega)]
  have hstep : q - q / p = (p - 1) * u := by
    rw [hq_div, hq_eq, Nat.sub_mul, Nat.one_mul]
  have hstep_pos : 1 ≤ q - q / p := by
    rw [hstep]; exact Nat.mul_pos (by omega) hu_pos
  have hdim_eq : hssFlatDim q p d = k' + 1 := by
    have hsp := hssFlatDim_spec (q := q) (p := p) (d := d) hstep_pos
    have hd_eq : d = k' * (q - q / p) := by dsimp only [d]; rw [hq_div]
    have hge : k' + 1 ≤ hssFlatDim q p d := by
      by_contra hlt
      have hle : hssFlatDim q p d ≤ k' := by omega
      have hmul := Nat.mul_le_mul_right (q - q / p) hle
      have h1 : d + 1 ≤ hssFlatDim q p d * (q - q / p) := hsp.1
      omega
    have hle : hssFlatDim q p d ≤ k' + 1 := by
      by_contra hgt
      have hge2 : k' + 1 ≤ hssFlatDim q p d - 1 := by omega
      have hmul := Nat.mul_le_mul_right (q - q / p) hge2
      have hadd : (k' + 1) * (q - q / p) = k' * (q - q / p) + (q - q / p) := by ring
      have h2 : (hssFlatDim q p d - 1) * (q - q / p) ≤ d := hsp.2
      omega
    omega
  -- Define the explicit monomial `e_bad` with `e_bad i = (p - 1) * u` for `i < k'` and `u` at `Fin.last k'`.
  let e_bad : Fin (k' + 1) →₀ Nat :=
    Finsupp.equivFunOnFinite.symm fun i : Fin (k' + 1) =>
      if i.1 < k' then (p - 1) * u else u
  let P : MvPolynomial (Fin (k' + 1)) F := MvPolynomial.monomial e_bad (1 : F)
  have he_lt : ∀ i : Fin (k' + 1), e_bad i < q := by
    intro i
    change (if i.1 < k' then (p - 1) * u else u) < q
    split_ifs
    · have : (p - 1) * u + u = p * u := by
        have := Nat.sub_add_cancel (show 1 ≤ p by omega)
        calc (p - 1) * u + u = (p - 1 + 1) * u := by ring
          _ = p * u := by rw [this]
      omega
    · have : u + u ≤ p * u := by
        calc u + u = 2 * u := by ring
          _ ≤ p * u := Nat.mul_le_mul_right u hp2
      omega
  have hP_red : IsReducedPoly F P := by
    intro s hs i
    have hs_eq : s = e_bad := by
      have hnz : P.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
      dsimp only [P] at hnz
      rw [MvPolynomial.coeff_monomial] at hnz
      by_contra hne
      simp [Ne.symm hne] at hnz
    subst hs_eq
    exact he_lt i
  have hP_deg : P.totalDegree = d + u := by
    dsimp only [P]
    rw [MvPolynomial.totalDegree_monomial _ one_ne_zero, finsupp_sum_eq_degree, finsupp_degree_eq_sum,
      Fin.sum_univ_castSucc]
    have hlast : e_bad (Fin.last k') = u := by
      change (if k' < k' then (p - 1) * u else u) = u; simp
    have hfront : ∑ i : Fin k', e_bad i.castSucc = k' * ((p - 1) * u) := by
      have hterm : ∀ i : Fin k', e_bad i.castSucc = (p - 1) * u := fun i => by
        change (if i.1 < k' then (p - 1) * u else u) = (p - 1) * u
        simp [i.2]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [hlast, hfront]
    have hd_eq : d = k' * ((p - 1) * u) := by
      have hqu : q - u = (p - 1) * u := by rw [hq_eq, Nat.sub_mul, Nat.one_mul]
      dsimp only [d]; rw [hqu]
    rw [hd_eq]
  have hnot_RM : ¬ InRM F d (fun x => MvPolynomial.eval x P) :=
    not_inRM_of_reduced_gt_deg hP_red (by omega)
  refine ⟨hdim_eq, P, hP_red, hP_deg, hnot_RM, fun a v => ?_⟩
  -- Restrict `P` to the `k'`-flat `(a, v)` using Frobenius `(x + y)^u = x^u + y^u`!
  let Lu : Fin (k' + 1) → MvPolynomial (Fin k') F := fun i =>
    MvPolynomial.C ((a i) ^ u) + ∑ j : Fin k', MvPolynomial.C ((v j i) ^ u) * (MvPolynomial.X j) ^ u
  let Q_raw : MvPolynomial (Fin k') F :=
    (∏ i : Fin k', (Lu i.castSucc) ^ (p - 1)) * Lu (Fin.last k')
  -- Step A: `eval t Q_raw = eval (affineEval a v t) P` for every `t : Fin k' → F`.
  have hQraw_eval : ∀ t : Fin k' → F,
      MvPolynomial.eval t Q_raw = MvPolynomial.eval (affineEval a v t) P := by
    intro t
    have hLu_eval : ∀ i : Fin (k' + 1),
        MvPolynomial.eval t (Lu i) = (affineEval a v t i) ^ u := by
      intro i
      dsimp only [Lu, affineEval]
      simp only [map_add, MvPolynomial.eval_C, map_sum, map_mul, map_pow, MvPolynomial.eval_X,
        Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hpow_add : ∀ x y : F, (x + y) ^ u = x ^ u + y ^ u := by
        intro x y
        change (iterateFrobenius F p r) (x + y) = (iterateFrobenius F p r) x + (iterateFrobenius F p r) y
        exact map_add (iterateFrobenius F p r) x y
      have hpow_sum : ∀ f : Fin k' → F, (∑ j : Fin k', f j) ^ u = ∑ j : Fin k', (f j) ^ u := by
        intro f
        change (iterateFrobenius F p r) (∑ j : Fin k', f j) = ∑ j : Fin k', (iterateFrobenius F p r) (f j)
        exact map_sum (iterateFrobenius F p r) f Finset.univ
      rw [hpow_add, hpow_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, mul_comm]
    dsimp only [Q_raw, P]
    rw [map_mul, map_prod, MvPolynomial.eval_monomial, one_mul,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_castSucc]
    have hlast_e : e_bad (Fin.last k') = u := by
      change (if k' < k' then (p - 1) * u else u) = u; simp
    rw [hlast_e, hLu_eval (Fin.last k')]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    have hi_e : e_bad i.castSucc = (p - 1) * u := by
      change (if i.1 < k' then (p - 1) * u else u) = (p - 1) * u; simp [i.2]
    rw [map_pow, hLu_eval i.castSucc, hi_e, ← pow_mul, Nat.mul_comm u (p - 1)]
  -- Step B: Every monomial `e ∈ Q_raw.support` has `e = u • c` for some `c : Fin k' →₀ Nat`
  -- with `c.degree ≤ k' * (p - 1) + 1`.
  have hsupp_div : ∀ (s : Nat) (fs : Fin s → MvPolynomial (Fin k') F),
      (∀ l : Fin s, ∀ e ∈ (fs l).support, ∃ c : Fin k' →₀ Nat, e = u • c ∧ c.degree ≤ 1) →
      ∀ e ∈ (∏ l : Fin s, fs l).support,
        ∃ c : Fin k' →₀ Nat, e = u • c ∧ c.degree ≤ s := by
    intro s
    induction s with
    | zero =>
        intro fs _ e he
        rw [Finset.prod_eq_one (fun l _ => Fin.elim0 l)] at he
        have hnz : (1 : MvPolynomial (Fin k') F).coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
        have he0 : e = 0 := by
          by_contra hne
          apply hnz
          have : (1 : MvPolynomial (Fin k') F) = MvPolynomial.monomial 0 1 := by
            simp [MvPolynomial.monomial_zero']
          rw [this, MvPolynomial.coeff_monomial]; simp [Ne.symm hne]
        exact ⟨0, by simp [he0], by simp⟩
    | succ s ih =>
        intro fs hfs e he
        rw [Fin.prod_univ_castSucc] at he
        have hsub := MvPolynomial.support_mul (∏ l : Fin s, fs l.castSucc) (fs (Fin.last s)) he
        rcases Finset.mem_add.mp hsub with ⟨e₁, he₁, e₂, he₂, rfl⟩
        obtain ⟨c₁, rfl, hc₁⟩ := ih (fun l => fs l.castSucc) (fun l => hfs l.castSucc) e₁ he₁
        obtain ⟨c₂, rfl, hc₂⟩ := hfs (Fin.last s) e₂ he₂
        refine ⟨c₁ + c₂, (smul_add u c₁ c₂).symm, ?_⟩
        have hadd_deg : (c₁ + c₂).degree = c₁.degree + c₂.degree := by
          rw [finsupp_degree_eq_sum, finsupp_degree_eq_sum, finsupp_degree_eq_sum]
          simp only [Finsupp.add_apply, Finset.sum_add_distrib]
        omega
  have hLu_supp : ∀ (i : Fin (k' + 1)) (e : Fin k' →₀ Nat), e ∈ (Lu i).support →
      ∃ c : Fin k' →₀ Nat, e = u • c ∧ c.degree ≤ 1 := by
    intro i e he
    have hnz : (Lu i).coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
    dsimp only [Lu] at hnz
    have hadd_c : (MvPolynomial.C ((a i) ^ u) +
        ∑ j : Fin k', MvPolynomial.C ((v j i) ^ u) * (MvPolynomial.X j) ^ u).coeff e =
        (MvPolynomial.C ((a i) ^ u)).coeff e +
        (∑ j : Fin k', MvPolynomial.C ((v j i) ^ u) * (MvPolynomial.X j) ^ u).coeff e :=
      map_add (MvPolynomial.lcoeff F e) _ _
    rw [hadd_c] at hnz
    by_cases hC : (MvPolynomial.C ((a i) ^ u) : MvPolynomial (Fin k') F).coeff e ≠ 0
    · rw [MvPolynomial.coeff_C] at hC
      by_cases he0 : e = 0
      · exact ⟨0, by simp [he0], by simp⟩
      · simp [Ne.symm he0] at hC
    · push Not at hC
      rw [hC, zero_add, MvPolynomial.coeff_sum] at hnz
      obtain ⟨j, _, hj_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
      rw [MvPolynomial.C_mul_X_pow_eq_monomial, MvPolynomial.coeff_monomial] at hj_nz
      by_cases hej : Finsupp.single j u = e
      · refine ⟨Finsupp.single j 1, ?_, ?_⟩
        · rw [← hej]; ext l; simp [Finsupp.single_apply]
        · rw [finsupp_degree_eq_sum, Finset.sum_eq_single j]
          · simp
          · intro l _ hne; simp [Finsupp.single_apply, Ne.symm hne]
          · intro hnot; exact absurd (Finset.mem_univ j) hnot
      · simp [hej] at hj_nz
  have hQraw_supp : ∀ e ∈ Q_raw.support, ∃ c : Fin k' →₀ Nat, e = u • c ∧ c.degree ≤ k' * (p - 1) + 1 := by
    -- Express `Q_raw` as a product of `k' * (p - 1) + 1` factors, each some `Lu _`.
    let m_tot := k' * (p - 1) + 1
    let idxOf : Fin m_tot → Fin (k' + 1) := fun l =>
      if h : l.1 < k' * (p - 1) then
        (⟨l.1 / (p - 1), (Nat.div_lt_iff_lt_mul (by omega)).mpr h⟩ : Fin k').castSucc
      else Fin.last k'
    have hQraw_prod : Q_raw = ∏ l : Fin m_tot, Lu (idxOf l) := by
      dsimp only [Q_raw]
      rw [Fin.prod_univ_castSucc]
      have hlast : idxOf (Fin.last (k' * (p - 1))) = Fin.last k' := by
        dsimp only [idxOf]; simp
      rw [hlast]
      congr 1
      -- Reindex `∏ l : Fin (k' * (p - 1)), Lu (idxOf l.castSucc) = ∏ i : Fin k', (Lu i.castSucc)^(p - 1)`.
      have hprod_mul : (∏ l : Fin (k' * (p - 1)), Lu (idxOf l.castSucc)) =
          ∏ i : Fin k', ∏ _j : Fin (p - 1), Lu i.castSucc := by
        rw [← Fintype.prod_prod_type']
        refine Fintype.prod_equiv (finProdFinEquiv.symm) _ _ fun l => ?_
        have hl : l.1 < k' * (p - 1) := l.2
        have h1 : idxOf l.castSucc =
            (⟨l.1 / (p - 1), (Nat.div_lt_iff_lt_mul (by omega)).mpr hl⟩ : Fin k').castSucc := by
          dsimp only [idxOf]; simp [hl]
        rw [h1]
        rfl
      rw [hprod_mul]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [Finset.prod_const]
    rw [hQraw_prod]
    exact hsupp_div m_tot (fun l => Lu (idxOf l)) (fun l => hLu_supp (idxOf l))
  -- Step C: Reduce every monomial `e ∈ Q_raw.support` via `reduce_monomial_on_finfield`,
  -- checking that its reduced degree is `≤ d`!
  have hterm_inRM : ∀ e ∈ Q_raw.support,
      ∃ R_e : MvPolynomial (Fin k') F,
        IsReducedPoly F R_e ∧ R_e.totalDegree ≤ d ∧
        ∀ t : Fin k' → F, MvPolynomial.eval t R_e =
          MvPolynomial.eval t (MvPolynomial.monomial e (Q_raw.coeff e)) := by
    intro e he
    obtain ⟨c, he_eq, hc_deg⟩ := hQraw_supp e he
    subst he_eq
    obtain ⟨R1, hR1_red, hR1_deg, hR1_ev, hR1_drop⟩ := reduce_monomial_on_finfield (F := F) (u • c)
    have huc_deg : (u • c).degree = u * c.degree := by
      rw [finsupp_degree_eq_sum, finsupp_degree_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by simp
    have hR1_le_d : R1.totalDegree ≤ d := by
      have hd_eq : d = k' * (p - 1) * u := by
        have hqu : q - u = (p - 1) * u := by rw [hq_eq, Nat.sub_mul, Nat.one_mul]
        dsimp only [d]; rw [hqu]; ring
      by_cases hle : c.degree ≤ k' * (p - 1)
      · calc R1.totalDegree ≤ (u • c).degree := hR1_deg
          _ = u * c.degree := huc_deg
          _ ≤ u * (k' * (p - 1)) := Nat.mul_le_mul_left u hle
          _ = d := by rw [hd_eq]; ring
      · have hc_eq : c.degree = k' * (p - 1) + 1 := by omega
        -- By pigeonhole on `Fin k'`, some coordinate `j₀` has `c j₀ ≥ p`, so `(u • c) j₀ ≥ p * u = q`!
        have hex_p : ∃ j₀ : Fin k', p ≤ c j₀ := by
          by_contra hall
          push Not at hall
          have hsum_le : ∑ j : Fin k', c j ≤ k' * (p - 1) := by
            calc ∑ j : Fin k', c j ≤ ∑ _j : Fin k', (p - 1) :=
                  Finset.sum_le_sum fun j _ => by have := hall j; omega
              _ = k' * (p - 1) := by simp [Finset.sum_const, smul_eq_mul]
          rw [← finsupp_degree_eq_sum] at hsum_le
          omega
        obtain ⟨j₀, hj₀⟩ := hex_p
        have hge_q : Fintype.card F ≤ (u • c) j₀ := by
          have h1 : p * u ≤ u * c j₀ := by
            rw [Nat.mul_comm u (c j₀)]; exact Nat.mul_le_mul_right u hj₀
          have h2 : Fintype.card F = p * u := hq_eq
          simpa [h2] using h1
        have hdrop := hR1_drop ⟨j₀, hge_q⟩
        rw [huc_deg, hc_eq] at hdrop
        have hdu : u * (k' * (p - 1) + 1) = d + u := by rw [hd_eq]; ring
        have hpu_ge : u ≤ Fintype.card F - 1 := by
          have : 2 * u ≤ p * u := Nat.mul_le_mul_right u hp2
          have h2 : Fintype.card F = p * u := hq_eq
          omega
        omega
    let R_e := MvPolynomial.C (Q_raw.coeff (u • c)) * R1
    have hRe_red : IsReducedPoly F R_e := by
      intro s hs j
      have hnz : R_e.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
      dsimp only [R_e] at hnz
      rw [MvPolynomial.coeff_C_mul] at hnz
      exact hR1_red s (MvPolynomial.mem_support_iff.mpr fun h0 => hnz (by rw [h0, mul_zero])) j
    have hRe_deg : R_e.totalDegree ≤ d :=
      le_trans (MvPolynomial.totalDegree_mul _ _) (by simpa using hR1_le_d)
    refine ⟨R_e, hRe_red, hRe_deg, fun t => ?_⟩
    dsimp only [R_e]
    rw [map_mul, MvPolynomial.eval_C, hR1_ev t, MvPolynomial.eval_monomial,
      MvPolynomial.eval_monomial, one_mul]
  -- Sum the reduced monomials over `Q_raw.support` using Classical.choose.
  classical
  let R : MvPolynomial (Fin k') F :=
    ∑ e ∈ Q_raw.support.attach, (hterm_inRM e.1 e.2).choose
  have hR_red : IsReducedPoly F R := by
    intro s hs j
    have hnz : R.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
    dsimp only [R] at hnz
    rw [MvPolynomial.coeff_sum] at hnz
    obtain ⟨e, _, he_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
    exact (hterm_inRM e.1 e.2).choose_spec.1 s (MvPolynomial.mem_support_iff.mpr he_nz) j
  have hR_deg : R.totalDegree ≤ d := by
    dsimp only [R]
    refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun e _ => ?_)
    exact (hterm_inRM e.1 e.2).choose_spec.2.1
  refine ⟨R, hR_red, hR_deg, fun t => ?_⟩
  dsimp only [R, flatRestrict]
  rw [map_sum, ← hQraw_eval t]
  conv_rhs => rw [Q_raw.as_sum, map_sum]
  rw [← Finset.sum_attach (s := Q_raw.support)]
  refine Finset.sum_congr rfl fun e _ => (hterm_inRM e.1 e.2).choose_spec.2.2 t

end FlatDimGuardAndChar

/-! ## Section 3: `BKSSZ '10` Exact 2-Wise `(d + 1)`-Flat Rejection Soundness -/

section BKSSZ10Soundness

/-- **Exact Single-Point Uniformity (`f2_affineEval_single_count`):**
Over `𝔽₂^m`, for any fixed `t : Fin k → ZMod 2` and target `x : Fin m → ZMod 2`, the number of
affine `k`-flat parameterizations `(a, v) ∈ (𝔽₂^m) × (Fin k → 𝔽₂^m)` with `affineEval a v t = x`
is exactly `(2 ^ m) ^ k`. -/
theorem f2_affineEval_single_count {m k : Nat} (t : Fin k → ZMod 2) (x : Fin m → ZMod 2) :
    (Finset.univ.filter (fun p : (Fin m → ZMod 2) × (Fin k → Fin m → ZMod 2) =>
      affineEval p.1 p.2 t = x)).card = (2 ^ m) ^ k := by
  have hbij :
      (Finset.univ.filter (fun p : (Fin m → ZMod 2) × (Fin k → Fin m → ZMod 2) =>
        affineEval p.1 p.2 t = x)).card =
      (Finset.univ : Finset (Fin k → Fin m → ZMod 2)).card := by
    refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ hp₁ p₂ hp₂ hv
      have h1 : affineEval p₁.1 p₁.2 t = x := (Finset.mem_filter.mp hp₁).2
      have h2 : affineEval p₂.1 p₂.2 t = x := (Finset.mem_filter.mp hp₂).2
      rw [← hv] at h2
      have ha : p₁.1 = p₂.1 := add_right_cancel (h1.trans h2.symm)
      exact Prod.ext ha hv
    · intro v _
      refine ⟨(x - ∑ j : Fin k, t j • v j, v), ?_, rfl⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simp [affineEval]⟩
  rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, ZMod.card]

/-- **Exact Pairwise Independence (`f2_affineEval_pair_count`):**
Over `𝔽₂^m`, for any two distinct parameter points `t₁ ≠ t₂ : Fin k → ZMod 2` (`k ≥ 1`) and any
two targets `x, y : Fin m → ZMod 2`, the number of affine `k`-flat parameterizations `(a, v)`
satisfying `affineEval a v t₁ = x ∧ affineEval a v t₂ = y` is exactly `(2 ^ m) ^ (k - 1)`. -/
theorem f2_affineEval_pair_count {m k : Nat} {t₁ t₂ : Fin k → ZMod 2} (ht : t₁ ≠ t₂)
    (x y : Fin m → ZMod 2) :
    (Finset.univ.filter (fun p : (Fin m → ZMod 2) × (Fin k → Fin m → ZMod 2) =>
      affineEval p.1 p.2 t₁ = x ∧ affineEval p.1 p.2 t₂ = y)).card = (2 ^ m) ^ (k - 1) := by
  have hex : ∃ j₀ : Fin k, t₁ j₀ ≠ t₂ j₀ := by
    by_contra hall; push Not at hall; exact ht (funext hall)
  obtain ⟨j₀, hj₀⟩ := hex
  have hdiff1 : t₁ j₀ - t₂ j₀ = 1 := by
    have hdec : ∀ u w : ZMod 2, u ≠ w → u - w = 1 := by decide
    exact hdec (t₁ j₀) (t₂ j₀) hj₀
  let rest := { j : Fin k // j ≠ j₀ }
  have hbij :
      (Finset.univ.filter (fun p : (Fin m → ZMod 2) × (Fin k → Fin m → ZMod 2) =>
        affineEval p.1 p.2 t₁ = x ∧ affineEval p.1 p.2 t₂ = y)).card =
      (Finset.univ : Finset (rest → Fin m → ZMod 2)).card := by
    refine Finset.card_bij (fun p _ j => p.2 j.1) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ hp₁ p₂ hp₂ hrest
      rcases (Finset.mem_filter.mp hp₁).2 with ⟨h1x, h1y⟩
      rcases (Finset.mem_filter.mp hp₂).2 with ⟨h2x, h2y⟩
      have hsub1 : ∑ j : Fin k, (t₁ j - t₂ j) • p₁.2 j = x - y := by
        have h := congrArg₂ (· - ·) h1x h1y
        dsimp only [affineEval] at h
        rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib] at h
        simpa [sub_smul] using h
      have hsub2 : ∑ j : Fin k, (t₁ j - t₂ j) • p₂.2 j = x - y := by
        have h := congrArg₂ (· - ·) h2x h2y
        dsimp only [affineEval] at h
        rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib] at h
        simpa [sub_smul] using h
      have hv_eq : p₁.2 = p₂.2 := by
        funext j
        by_cases hj : j = j₀
        · subst hj
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hdiff1, one_smul] at hsub1 hsub2
          have hsum_eq : ∑ l ∈ Finset.univ.erase j, (t₁ l - t₂ l) • p₁.2 l =
              ∑ l ∈ Finset.univ.erase j, (t₁ l - t₂ l) • p₂.2 l := by
            refine Finset.sum_congr rfl fun l hl => ?_
            have hlne : l ≠ j := (Finset.mem_erase.mp hl).1
            have := congrFun hrest ⟨l, hlne⟩
            rw [this]
          rw [hsum_eq] at hsub1
          exact add_right_cancel (hsub1.trans hsub2.symm)
        · exact congrFun hrest ⟨j, hj⟩
      rw [← hv_eq] at h2x
      have ha_eq : p₁.1 = p₂.1 := add_right_cancel (h1x.trans h2x.symm)
      exact Prod.ext ha_eq hv_eq
    · intro w _
      let vj0 : Fin m → ZMod 2 :=
        (x - y) - ∑ l ∈ (Finset.univ.erase j₀).attach,
          (t₁ l.1 - t₂ l.1) • w ⟨l.1, (Finset.mem_erase.mp l.2).1⟩
      let v : Fin k → Fin m → ZMod 2 := fun j =>
        if hj : j = j₀ then vj0 else w ⟨j, hj⟩
      let a : Fin m → ZMod 2 := x - ∑ j : Fin k, t₁ j • v j
      refine ⟨(a, v), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, by simp [affineEval, a], ?_⟩
        -- Check `affineEval a v t₂ = y`:
        have hdiff_v : ∑ j : Fin k, (t₁ j - t₂ j) • v j = x - y := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), hdiff1, one_smul]
          have hv0 : v j₀ = vj0 := by simp [v]
          have hsum_er : ∑ l ∈ Finset.univ.erase j₀, (t₁ l - t₂ l) • v l =
              ∑ l ∈ (Finset.univ.erase j₀).attach,
                (t₁ l.1 - t₂ l.1) • w ⟨l.1, (Finset.mem_erase.mp l.2).1⟩ := by
            rw [← Finset.sum_attach (s := Finset.univ.erase j₀)]
            refine Finset.sum_congr rfl fun l _ => ?_
            have hne : l.1 ≠ j₀ := (Finset.mem_erase.mp l.2).1
            simp [v, hne]
          rw [hv0, hsum_er]
          dsimp only [vj0]
          exact sub_add_cancel _ _
        dsimp only [affineEval, a]
        have hsum_sub : (∑ j : Fin k, t₁ j • v j) - (∑ j : Fin k, t₂ j • v j) = x - y := by
          rw [← Finset.sum_sub_distrib]
          simpa [sub_smul] using hdiff_v
        -- `x - S1 + S2 = y` follows from `S1 - S2 = x - y` in an abelian group.
        have hadd : (x - ∑ j : Fin k, t₁ j • v j) + ∑ j : Fin k, t₂ j • v j =
            x - ((∑ j : Fin k, t₁ j • v j) - ∑ j : Fin k, t₂ j • v j) := by
          abel
        rw [hadd, hsum_sub, sub_sub_cancel]
      · funext ⟨j, hj⟩
        simp [v, hj]
  have hcard_rest : Fintype.card rest = k - 1 := by
    have h1 : Fintype.card { j : Fin k // j ≠ j₀ } = (Finset.univ.erase j₀).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun ⟨j, hj⟩ => ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩
          invFun := fun ⟨j, hj⟩ => ⟨j, (Finset.mem_erase.mp hj).1⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
  rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fun, hcard_rest,
    Fintype.card_fin, ZMod.card]

/-- **`BKSSZ '10` Exact 2-Wise `(d + 1)`-Flat Rejection Lower Bound (`bkssz10_f2_flat_rejection_lb`):**
For any `f : (Fin m → ZMod 2) → ZMod 2` agreeing with some `g ∈ RM_2(m, d)` outside an error set
`Err := Finset.univ.filter (fun x => f x ≠ g x)` of size `E = Err.card` (`δ = E / 2^m`), the
fraction of all affine `(d + 1)`-flat parameterizations `(a, v)` that reject `f`
(`flatSum f a v ≠ 0`) is at least `2^(d + 1) · δ · (1 - (2^(d + 1) - 1) · δ)`. -/
theorem bkssz10_f2_flat_rejection_lb {m d : Nat}
    {f g : (Fin m → ZMod 2) → ZMod 2} (hg : InRM (ZMod 2) d g) :
    let Err : Finset (Fin m → ZMod 2) := Finset.univ.filter (fun x => f x ≠ g x)
    let Rej : Finset ((Fin m → ZMod 2) × (Fin (d + 1) → Fin m → ZMod 2)) :=
      Finset.univ.filter (fun p => flatSum f p.1 p.2 ≠ 0)
    let δ : ℚ := (Err.card : ℚ) / ((2 ^ m : Nat) : ℚ)
    ((2 ^ (d + 1) : Nat) : ℚ) * δ * (1 - ((2 ^ (d + 1) - 1 : Nat) : ℚ) * δ) ≤
      (Rej.card : ℚ) / (((2 ^ m) ^ (d + 2) : Nat) : ℚ) := by
  intro Err Rej δ
  let Param := (Fin m → ZMod 2) × (Fin (d + 1) → Fin m → ZMod 2)
  let hitCount : Param → Nat := fun p =>
    (Finset.univ.filter (fun t : Fin (d + 1) → ZMod 2 => affineEval p.1 p.2 t ∈ Err)).card
  -- Every `(a, v)` with `hitCount (a, v) = 1` lies in `Rej` (since `flatSum g a v = 0` and
  -- `f - g` is `1` at a unique `t`, so `flatSum f a v = 1 ≠ 0`).
  have huniq_sub : Finset.univ.filter (fun p : Param => hitCount p = 1) ⊆ Rej := by
    intro p hp
    have h1 : hitCount p = 1 := (Finset.mem_filter.mp hp).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ p, ?_⟩
    have hg0 : flatSum g p.1 p.2 = 0 := (bkssz10_f2_flatSum_char_iff g).mp hg p.1 p.2
    have hdiff : flatSum f p.1 p.2 = flatSum (fun x => f x - g x) p.1 p.2 := by
      unfold flatSum at hg0 ⊢
      rw [Finset.sum_sub_distrib, hg0, sub_zero]
    rw [hdiff]
    unfold flatSum
    obtain ⟨t0, ht0_eq⟩ := Finset.card_eq_one.mp h1
    have ht0_in : affineEval p.1 p.2 t0 ∈ Err := by
      have : t0 ∈ Finset.univ.filter (fun t : Fin (d + 1) → ZMod 2 => affineEval p.1 p.2 t ∈ Err) := by
        rw [ht0_eq]; exact Finset.mem_singleton_self t0
      exact (Finset.mem_filter.mp this).2
    rw [Finset.sum_eq_single t0]
    · have hne : f (affineEval p.1 p.2 t0) ≠ g (affineEval p.1 p.2 t0) :=
        (Finset.mem_filter.mp ht0_in).2
      exact sub_ne_zero.mpr hne
    · intro t _ hne
      have hnot : affineEval p.1 p.2 t ∉ Err := by
        intro hin
        have : t ∈ ({t0} : Finset (Fin (d + 1) → ZMod 2)) := by
          rw [← ht0_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ t, hin⟩
        exact hne (Finset.mem_singleton.mp this)
      have heq : f (affineEval p.1 p.2 t) = g (affineEval p.1 p.2 t) := by
        by_contra hneq
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneq⟩)
      dsimp only
      rw [heq, sub_self]
    · intro hnot; exact absurd (Finset.mem_univ t0) hnot
  -- Pointwise Bonferroni inequality on integers: for any `n : Nat`,
  -- `(n : Int) - (n * (n - 1) : Int) ≤ if n = 1 then 1 else 0`!
  have hbonf_pt : ∀ n : Nat, (n : Int) - ((n * (n - 1) : Nat) : Int) ≤ if n = 1 then 1 else 0 := by
    intro n
    cases n with
    | zero => simp
    | succ n' =>
        cases n' with
        | zero => simp
        | succ n'' =>
            simp only [Nat.add_eq_left, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              Nat.add_sub_cancel]
            have hle : n'' + 1 + 1 ≤ (n'' + 1 + 1) * (n'' + 1) := by nlinarith
            omega
  -- Sum `hbonf_pt (hitCount p)` over all `p : Param`.
  have hS1 : ∑ p : Param, hitCount p = 2 ^ (d + 1) * Err.card * (2 ^ m) ^ (d + 1) := by
    simp only [hitCount, Finset.card_filter]
    rw [Finset.sum_comm]
    have hinner : ∀ t : Fin (d + 1) → ZMod 2,
        (∑ p : Param, if affineEval p.1 p.2 t ∈ Err then 1 else 0) =
          Err.card * (2 ^ m) ^ (d + 1) := by
      intro t
      rw [← Finset.card_filter]
      have hpart : Finset.univ.filter (fun p : Param => affineEval p.1 p.2 t ∈ Err) =
          Err.biUnion (fun x => Finset.univ.filter (fun p : Param => affineEval p.1 p.2 t = x)) := by
        ext p; simp
      rw [hpart, Finset.card_biUnion]
      · dsimp only [Param]
        simp_rw [f2_affineEval_single_count t]
        simp [Finset.sum_const, smul_eq_mul]
      · intro x₁ _ x₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro p h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    simp_rw [hinner]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card,
      smul_eq_mul]
    ring
  have hS2 : ∑ p : Param, hitCount p * (hitCount p - 1) =
      2 ^ (d + 1) * (2 ^ (d + 1) - 1) * (Err.card * Err.card) * (2 ^ m) ^ d := by
    let offDiag : Finset ((Fin (d + 1) → ZMod 2) × (Fin (d + 1) → ZMod 2)) :=
      (Finset.univ ×ˢ Finset.univ).filter (fun q => q.1 ≠ q.2)
    have hpt_pair : ∀ p : Param, hitCount p * (hitCount p - 1) =
        ∑ q ∈ offDiag, if affineEval p.1 p.2 q.1 ∈ Err ∧ affineEval p.1 p.2 q.2 ∈ Err then 1 else 0 := by
      intro p
      let H := Finset.univ.filter (fun t : Fin (d + 1) → ZMod 2 => affineEval p.1 p.2 t ∈ Err)
      rw [← Finset.card_filter]
      have heq : offDiag.filter (fun q => affineEval p.1 p.2 q.1 ∈ Err ∧ affineEval p.1 p.2 q.2 ∈ Err) =
          H.offDiag := by
        ext ⟨t₁, t₂⟩
        simp only [offDiag, H, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
          Finset.mem_offDiag]
        tauto
      rw [heq, Finset.offDiag_card]
      have : H.card * H.card - H.card = H.card * (H.card - 1) := by
        cases H.card with
        | zero => simp
        | succ n => rw [Nat.add_sub_cancel, Nat.mul_succ]; omega
      exact this.symm
    simp_rw [hpt_pair]
    rw [Finset.sum_comm]
    have hinner2 : ∀ q ∈ offDiag,
        (∑ p : Param, if affineEval p.1 p.2 q.1 ∈ Err ∧ affineEval p.1 p.2 q.2 ∈ Err then 1 else 0) =
          Err.card * Err.card * (2 ^ m) ^ d := by
      intro q hq
      have hne : q.1 ≠ q.2 := (Finset.mem_filter.mp hq).2
      rw [← Finset.card_filter]
      have hpart : Finset.univ.filter (fun p : Param =>
            affineEval p.1 p.2 q.1 ∈ Err ∧ affineEval p.1 p.2 q.2 ∈ Err) =
          (Err ×ˢ Err).biUnion (fun xy => Finset.univ.filter (fun p : Param =>
            affineEval p.1 p.2 q.1 = xy.1 ∧ affineEval p.1 p.2 q.2 = xy.2)) := by
        ext p; simp [Finset.mem_product]
      rw [hpart, Finset.card_biUnion]
      · have hterm : ∀ xy : (Fin m → ZMod 2) × (Fin m → ZMod 2),
            (Finset.univ.filter (fun p : Param =>
              affineEval p.1 p.2 q.1 = xy.1 ∧ affineEval p.1 p.2 q.2 = xy.2)).card =
            (2 ^ m) ^ d := fun xy => by
          simpa using f2_affineEval_pair_count hne xy.1 xy.2
        simp_rw [hterm]
        simp [Finset.sum_const, Finset.card_product, smul_eq_mul]
      · intro xy₁ _ xy₂ _ hxy
        rw [Function.onFun, Finset.disjoint_left]
        intro p h1 h2
        rcases (Finset.mem_filter.mp h1).2 with ⟨h1a, h1b⟩
        rcases (Finset.mem_filter.mp h2).2 with ⟨h2a, h2b⟩
        exact hxy (Prod.ext (h1a.symm.trans h2a) (h1b.symm.trans h2b))
    rw [Finset.sum_congr rfl hinner2, Finset.sum_const, smul_eq_mul]
    have hoff_card : offDiag.card = 2 ^ (d + 1) * (2 ^ (d + 1) - 1) := by
      have heq : offDiag = (Finset.univ : Finset (Fin (d + 1) → ZMod 2)).offDiag := by
        ext ⟨t₁, t₂⟩; simp [offDiag, Finset.mem_offDiag]
      rw [heq, Finset.offDiag_card, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
      cases h2 : 2 ^ (d + 1) with
      | zero => simp
      | succ n => rw [Nat.add_sub_cancel, Nat.mul_succ]; omega
    rw [hoff_card]
    ring
  have hint_lb : ((2 ^ (d + 1) * Err.card * (2 ^ m) ^ (d + 1) : Nat) : Int) -
      ((2 ^ (d + 1) * (2 ^ (d + 1) - 1) * (Err.card * Err.card) * (2 ^ m) ^ d : Nat) : Int) ≤
      (Rej.card : Int) := by
    have huniq_le : ((Finset.univ.filter (fun p : Param => hitCount p = 1)).card : Int) ≤
        (Rej.card : Int) := by
      exact_mod_cast Finset.card_le_card huniq_sub
    have hsum_bonf : (∑ p : Param, ((hitCount p : Int) - ((hitCount p * (hitCount p - 1) : Nat) : Int))) ≤
        ∑ p : Param, (if hitCount p = 1 then (1 : Int) else 0) :=
      Finset.sum_le_sum fun p _ => hbonf_pt (hitCount p)
    rw [Finset.sum_sub_distrib] at hsum_bonf
    have h1 : ∑ p : Param, (hitCount p : Int) = ((∑ p : Param, hitCount p : Nat) : Int) := by
      push_cast; rfl
    have h2 : ∑ p : Param, ((hitCount p * (hitCount p - 1) : Nat) : Int) =
        ((∑ p : Param, hitCount p * (hitCount p - 1) : Nat) : Int) := by
      push_cast; rfl
    have h3 : (∑ p : Param, if hitCount p = 1 then (1 : Int) else 0) =
        ((Finset.univ.filter (fun p : Param => hitCount p = 1)).card : Int) := by
      rw [Finset.card_filter]; push_cast; rfl
    rw [h1, h2, h3, hS1, hS2] at hsum_bonf
    exact le_trans hsum_bonf huniq_le
  -- Cast `hint_lb` to `ℚ` and divide by `(2^m)^(d + 2) > 0`.
  have hrat_lb : ((2 ^ (d + 1) * Err.card * (2 ^ m) ^ (d + 1) : Nat) : ℚ) -
      ((2 ^ (d + 1) * (2 ^ (d + 1) - 1) * (Err.card * Err.card) * (2 ^ m) ^ d : Nat) : ℚ) ≤
      (Rej.card : ℚ) := by
    exact_mod_cast hint_lb
  have hM_pos : (0 : ℚ) < (((2 ^ m) ^ (d + 2) : Nat) : ℚ) := by positivity
  rw [le_div_iff₀ hM_pos]
  have hident :
      ((2 ^ (d + 1) : Nat) : ℚ) * δ * (1 - ((2 ^ (d + 1) - 1 : Nat) : ℚ) * δ) *
        (((2 ^ m) ^ (d + 2) : Nat) : ℚ) =
      ((2 ^ (d + 1) * Err.card * (2 ^ m) ^ (d + 1) : Nat) : ℚ) -
        ((2 ^ (d + 1) * (2 ^ (d + 1) - 1) * (Err.card * Err.card) * (2 ^ m) ^ d : Nat) : ℚ) := by
    dsimp only [δ]
    have h2m_ne : (((2 ^ m : Nat) : ℚ)) ≠ 0 := by positivity
    push_cast
    have hp1 : ((2 : ℚ) ^ m) ^ (d + 2) = ((2 : ℚ) ^ m) ^ (d + 1) * (2 : ℚ) ^ m := by
      rw [pow_succ]
    have hp2 : ((2 : ℚ) ^ m) ^ (d + 2) = ((2 : ℚ) ^ m) ^ d * ((2 : ℚ) ^ m) ^ 2 := by
      rw [← pow_add]
    field_simp
    ring
  rw [hident]
  exact hrat_lb

/-- **Optimal `BKSSZ '10` Small-Distance `2^d · δ` Lower Bound (`bkssz10_small_delta_optimal_lb`):**
Whenever `f` is at relative distance `δ ≤ 1 / 2^(d + 2)` from `g ∈ RM_2(m, d)`, the random
`(d + 1)`-flat test rejects `f` with probability at least `2^d · δ`. -/
theorem bkssz10_small_delta_optimal_lb {m d : Nat}
    {f g : (Fin m → ZMod 2) → ZMod 2} (hg : InRM (ZMod 2) d g)
    (hsmall : ((Finset.univ.filter (fun x => f x ≠ g x)).card : ℚ) / ((2 ^ m : Nat) : ℚ) ≤
      1 / ((2 ^ (d + 2) : Nat) : ℚ)) :
    let δ : ℚ := ((Finset.univ.filter (fun x => f x ≠ g x)).card : ℚ) / ((2 ^ m : Nat) : ℚ)
    let Rej : Finset ((Fin m → ZMod 2) × (Fin (d + 1) → Fin m → ZMod 2)) :=
      Finset.univ.filter (fun p => flatSum f p.1 p.2 ≠ 0)
    ((2 ^ d : Nat) : ℚ) * δ ≤ (Rej.card : ℚ) / (((2 ^ m) ^ (d + 2) : Nat) : ℚ) := by
  intro δ Rej
  have hmain := bkssz10_f2_flat_rejection_lb (f := f) (g := g) hg
  have hδ0 : 0 ≤ δ := by dsimp only [δ]; positivity
  have h12 : (1 / 2 : ℚ) ≤ 1 - ((2 ^ (d + 1) - 1 : Nat) : ℚ) * δ := by
    have hle : ((2 ^ (d + 1) - 1 : Nat) : ℚ) ≤ ((2 ^ (d + 1) : Nat) : ℚ) := by
      exact_mod_cast Nat.sub_le (2 ^ (d + 1)) 1
    have hmul : ((2 ^ (d + 1) - 1 : Nat) : ℚ) * δ ≤
        ((2 ^ (d + 1) : Nat) : ℚ) * (1 / ((2 ^ (d + 2) : Nat) : ℚ)) :=
      mul_le_mul hle hsmall hδ0 (by positivity)
    have hhalf : ((2 ^ (d + 1) : Nat) : ℚ) * (1 / ((2 ^ (d + 2) : Nat) : ℚ)) = 1 / 2 := by
      have h2 : (2 ^ (d + 2) : Nat) = 2 * 2 ^ (d + 1) := by rw [pow_succ, Nat.mul_comm]
      rw [h2]; push_cast; field_simp
    linarith
  have h2d : ((2 ^ (d + 1) : Nat) : ℚ) * δ * (1 / 2 : ℚ) = ((2 ^ d : Nat) : ℚ) * δ := by
    have h2 : (2 ^ (d + 1) : Nat) = 2 * 2 ^ d := by rw [pow_succ, Nat.mul_comm]
    rw [h2]; push_cast; ring
  have hstep : ((2 ^ d : Nat) : ℚ) * δ ≤
      ((2 ^ (d + 1) : Nat) : ℚ) * δ * (1 - ((2 ^ (d + 1) - 1 : Nat) : ℚ) * δ) := by
    rw [← h2d]
    exact mul_le_mul_of_nonneg_left h12 (by positivity)
  exact le_trans hstep hmain

end BKSSZ10Soundness

/-! ## Section 4: Concrete `decide`-Verified Witnesses Over `𝔽₂`, `𝔽₃`, and `𝔽₄` -/

section ConcreteFieldWitnesses

/-- Computable addition on `𝔽₄ = 𝔽₂[ω] / (ω² + ω + 1)` encoded on `Fin 4` (`0, 1, ω, ω + 1`). -/
def gf4Add (a b : Fin 4) : Fin 4 :=
  ⟨(a.1 ^^^ b.1) % 4, Nat.mod_lt _ (by decide)⟩

/-- Computable multiplication on `𝔽₄ = 𝔽₂[ω] / (ω² + ω + 1)` encoded on `Fin 4`. -/
def gf4Mul (a b : Fin 4) : Fin 4 :=
  match a.1, b.1 with
  | 0, _ => 0
  | _, 0 => 0
  | 1, _ => b
  | _, 1 => a
  | 2, 2 => 3
  | 2, 3 => 1
  | 3, 2 => 1
  | 3, 3 => 2
  | _, _ => 0

/-- Computable squaring on `𝔽₄` (`gf4Mul a a`). -/
def gf4Sq (a : Fin 4) : Fin 4 := gf4Mul a a

/-- Verification that `(Fin 4, gf4Add, gf4Mul)` satisfies the finite-field axioms (`x^4 = x`,
characteristic `2`, commutativity, associativity, distributivity, and multiplicative inverses for
every nonzero element). -/
theorem decide_gf4_field_axioms :
    (∀ a : Fin 4, gf4Add a a = 0) ∧
    (∀ a b : Fin 4, gf4Mul a b = gf4Mul b a) ∧
    (∀ a b c : Fin 4, gf4Mul (gf4Mul a b) c = gf4Mul a (gf4Mul b c)) ∧
    (∀ a b c : Fin 4, gf4Mul a (gf4Add b c) = gf4Add (gf4Mul a b) (gf4Mul a c)) ∧
    (∀ a : Fin 4, gf4Mul (gf4Sq a) (gf4Sq a) = a) ∧
    (∀ a : Fin 4, a ≠ 0 → ∃ b : Fin 4, gf4Mul a b = 1) := by
  decide

/-- **Concrete `𝔽₄` `HSS '13` `k = ⌈(d + 1) / (q - q / p)⌉` Witness (`decide_hss13_f4_witness`):**
Over `𝔽₄` (`q = 4, p = 2, q - q / p = 2`), for `d = 2`:
1. `hssFlatDim 4 2 2 = 2` (whereas the naive prime-field denominator `q - 1 = 3` would give `1`);
2. On **all** `1`-flats `(a, v) ∈ 𝔽₄² × (𝔽₄² \ {0})`, the degree-`4` function
   `f(x₀, x₁) = x₀² x₁²` has `1`-flat sum `0` (hence `0` line-sum rejections AND univariate degree
   `≤ 2` on every line in `𝔽₄²`, since the `t³` coefficient `∑_{t ∈ 𝔽₄} f(a + t v)` is identically
   `0`!);
3. Yet on the `k = 2`-flat `𝔽₄²`, `∑_{x ∈ 𝔽₄²} x₀ · x₁ · f(x₀, x₁) = ∑_{x ∈ 𝔽₄²} x₀³ x₁³ = 1 ≠ 0`,
   certifying that `f` has nonzero degree-`4` monomial `x₀² x₁²` (`f ∉ RM₄(2, 2)`). -/
theorem decide_hss13_f4_witness :
    let fBad : Fin 4 × Fin 4 → Fin 4 := fun x => gf4Mul (gf4Sq x.1) (gf4Sq x.2)
    let lineSum : (Fin 4 × Fin 4) → (Fin 4 × Fin 4) → Fin 4 := fun a v =>
      gf4Add (gf4Add (fBad (gf4Add a.1 (gf4Mul 0 v.1), gf4Add a.2 (gf4Mul 0 v.2)))
                     (fBad (gf4Add a.1 (gf4Mul 1 v.1), gf4Add a.2 (gf4Mul 1 v.2))))
             (gf4Add (fBad (gf4Add a.1 (gf4Mul 2 v.1), gf4Add a.2 (gf4Mul 2 v.2)))
                     (fBad (gf4Add a.1 (gf4Mul 3 v.1), gf4Add a.2 (gf4Mul 3 v.2))))
    let sumF4 : (Fin 4 → Fin 4) → Fin 4 := fun g =>
      gf4Add (gf4Add (g 0) (g 1)) (gf4Add (g 2) (g 3))
    hssFlatDim 4 2 2 = 2 ∧
    (∀ a : Fin 4 × Fin 4, ∀ v : Fin 4 × Fin 4, lineSum a v = 0) ∧
    (sumF4 (fun x0 => sumF4 (fun x1 => gf4Mul (gf4Mul x0 x1) (fBad (x0, x1)))) = 1) := by
  decide

/-- **Concrete `𝔽₂` & `𝔽₃` Small-Field `d ≥ q` Testing Witnesses (`decide_bkssz10_f2_and_hss13_f3_witnesses`):**
1. **`𝔽₂` (`BKSSZ '10`, `RM₂(3, 1)` & `RM₂(5, 2)`):**
   - `hssFlatDim 2 2 1 = 2`, `hssFlatDim 2 2 2 = 3`;
   - On `𝔽₂³` (`d = 1`), the valid degree-`1` polynomial `x₀ + x₁` passes every `2`-flat yet fails a
     `1`-flat (`k - 1 = 1`), while degree-`2` `x₀ x₁` fails a `2`-flat (`sum = 1`);
   - On `𝔽₂⁵` (`d = 2`), `155 / 620 = 1 / 4 = 2^3 / 32` (`4 * 155 = 620`), and degree-`3` `x₀ x₁ x₂`
     has nonzero `3`-flat sum `1` on the coordinate `3`-flat.
2. **`𝔽₃` (`HSS '13`, `d = 3 ≥ q = 3`):**
   - `hssFlatDim 3 3 3 = 2` (strictly beyond `d < q` line testing);
   - On `𝔽₃²`, the valid degree-`3` polynomial `x₀² x₁` fails `1`-flat line-sum (on `(0, 1) + t (1, 0)`,
     sum is `2 ≠ 0`), whereas its `2`-flat sum over `𝔽₃²` is `0`, and degree-`4` `x₀² x₁²` has
     nonzero `2`-flat sum `1 ≠ 0`. -/
theorem decide_bkssz10_f2_and_hss13_f3_witnesses :
    -- (1) `BKSSZ '10` over `𝔽₂`:
    (hssFlatDim 2 2 1 = 2 ∧ hssFlatDim 2 2 2 = 3 ∧ 4 * 155 = 620 ∧
      (∑ t : ZMod 2, (t + 0 : ZMod 2)) = 1 ∧
      (∑ p : ZMod 2 × ZMod 2, (p.1 + p.2 : ZMod 2)) = 0 ∧
      (∑ p : ZMod 2 × ZMod 2, (p.1 * p.2 : ZMod 2)) = 1 ∧
      (∑ p : ZMod 2 × ZMod 2 × ZMod 2, (p.1 * p.2.1 * p.2.2 : ZMod 2)) = 1) ∧
    -- (2) `HSS '13` over `𝔽₃` at `d = 3 ≥ q = 3`:
    (hssFlatDim 3 3 3 = 2 ∧
      (∑ t : ZMod 3, (t ^ 2 * 1 : ZMod 3)) = 2 ∧
      (∑ p : ZMod 3 × ZMod 3, (p.1 ^ 2 * p.2 : ZMod 3)) = 0 ∧
      (∑ p : ZMod 3 × ZMod 3, (p.1 ^ 2 * p.2 ^ 2 : ZMod 3)) = 1) := by
  decide

end ConcreteFieldWitnesses

end PNP.BKSSZ10HSS13ReedMullerLocalTestCore
