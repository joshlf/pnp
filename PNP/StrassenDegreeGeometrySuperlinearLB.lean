/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BaurStrassenReverseGradientCore
import Mathlib.RingTheory.LaurentSeries
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Ring

/-!
# Strassen Unconditional `Ω(n log n)` Non-Linear Arithmetic Circuit Lower Bounds

This module mechanizes Volker Strassen's unconditional algebraic degree-geometry lower-bound
method (*Numer. Math.* 20(3):238–251, 1973, *"Die Berechnungskomplexität von elementarsymmetrischen
Funktionen und von Interpolationskoeffizienten"*) and combines it with the Baur–Strassen (1983)
reverse-mode gradient theorem (`PNP.BaurStrassenReverseGradientCore`) to obtain unconditional
`Ω(n log n)` lower bounds for single-output non-linear arithmetic circuits:

1. **Elementary Simple-Zeros Bézout Bound (`simpleZeros_card_le_two_pow`):**
   - Over *any* field `K`, any `M` polynomials `q_0, ..., q_{M-1} ∈ MvPolynomial (Fin M) K` of
     `totalDegree ≤ 2` have at most `2 ^ M` isolated simple common zeros (`q_r(p) = 0` and
     `det (Jacobian q p) ≠ 0`).
   - The proof works purely inside `LaurentSeries K` and `K[X]` with zero quotient rings:
     square-free monomial reduction uses a single nonsingular matrix inversion in `LaurentSeries K`,
     and each simple zero `p` lifts recursively along `t^n` in `PowerSeries K` (formal Newton
     iteration), separating all simple zeros by Lagrange interpolation.
2. **Circuit-to-Quadratic Fiber Bound (`circuit_simple_fibers_le_two_pow_multCost`):**
   - Eliminating all linear wires of a `MultiOutLinArithDAG F n n` modulo its `M = C.multCost`
     non-scalar `.mul` gates yields an `n × (n + M)` full-row-rank linear system whenever
     `{1, f_0, ..., f_{n-1}}` are `F`-linearly independent, parameterizing the fiber
     `{x | C(x) = b}` by an `M`-dimensional affine slice whose `M` quadratic gate equations inherit
     nonzero Jacobian determinant from `det (Jacobian f x) ≠ 0`. Thus any finite set of simple
     `b`-fibers has cardinality `≤ 2 ^ C.multCost`.
3. **Unconditional Multi-Output & Single-Output `Ω(n log n)` Lower Bounds:**
   - **Monomial powers `(X_0^d, ..., X_{n-1}^d)` (`d ≥ 1`):** over *any* field `F` (all
     characteristics), `d ^ n ≤ 2 ^ C.multCost` and `n * Real.logb 2 d ≤ C.multCost ≤ C.size`.
   - **Single power sum `∑ i, X_i^{d+1}` (`(d + 1 : F) ≠ 0`):** combining Baur–Strassen gradient
     reduction (`L_* (∇f) ≤ 3 · L_* (f)`) gives `d ^ n ≤ 2 ^ (3 * C.multCost)` and
     `n * Real.logb 2 d ≤ 3 * C.multCost ≤ 3 * C.size` (yielding `Ω(n log n)` when `d = n`).
   - **Simultaneous power sums `(p_2, ..., p_{n+1})` (`CharZero F`):** `n! ≤ 2 ^ C.multCost`.
   - **Single elementary symmetric polynomial `esymm (Fin (q * m)) F (m + 1)` (`CharZero F`):**
     evaluating Baur–Strassen gradients at multiset permutations of `q` copies of the `m`-th roots
     of unity in `AlgebraicClosure F` gives `(q * m)! / (q!)^m ≤ 2 ^ (3 * C.multCost)` (hence
     `(2 * m)! / 2 ^ m ≤ 2 ^ (3 * C.multCost)`, an unconditional `Ω(n log n)` lower bound).
-/

namespace PNP.StrassenDegreeGeometrySuperlinearLB

open scoped BigOperators Matrix LaurentSeries Polynomial PowerSeries
open PNP.BaurStrassenReverseGradientCore

/-! ## Section 1: Elementary `LaurentSeries K` Simple-Zeros Bézout Bound (`|S| ≤ 2^M`) -/

section BezoutBound

private noncomputable def evalInvT (K : Type*) [Field K] : K[X] →+* LaurentSeries K :=
  Polynomial.eval₂RingHom (HahnSeries.C : K →+* LaurentSeries K) (HahnSeries.single (-1 : ℤ) 1)

private theorem HahnSeries_single_neg_one_pow {K : Type*} [CommRing K] (d : ℕ) :
    (HahnSeries.single (-1 : ℤ) (1 : K)) ^ d = HahnSeries.single (-(d : ℤ)) 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [pow_succ, ih, HahnSeries.single_mul_single, one_mul,
        show -(d : ℤ) + -1 = -((d + 1 : ℕ) : ℤ) by push_cast; ring]

private theorem hahnSeries_C_mul_single {K : Type*} [CommRing K] (c : K) (k : ℤ) :
    (HahnSeries.C c : HahnSeries ℤ K) * HahnSeries.single k 1 = HahnSeries.single k c := by
  change HahnSeries.single (0 : ℤ) c * HahnSeries.single k 1 = HahnSeries.single k c
  rw [HahnSeries.single_mul_single, zero_add, mul_one]

private theorem evalInvT_single_coeff {K : Type*} [Field K] (P : K[X]) :
    (evalInvT K P).coeff (-(P.natDegree : ℤ)) = P.leadingCoeff := by
  change (Polynomial.eval₂ (HahnSeries.C : K →+* LaurentSeries K)
      (HahnSeries.single (-1 : ℤ) 1) P).coeff (-(P.natDegree : ℤ)) = P.leadingCoeff
  nth_rw 1 [Polynomial.as_sum_range_C_mul_X_pow P]
  simp only [Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_X_pow, HahnSeries_single_neg_one_pow, hahnSeries_C_mul_single,
    HahnSeries.coeff_sum]
  rw [Finset.sum_eq_single P.natDegree]
  · simp only [HahnSeries.coeff_single, ↓reduceIte, Polynomial.leadingCoeff]
  · intro d hd hne
    have hneZ : (-(P.natDegree : ℤ)) ≠ -(d : ℤ) := by omega
    simp only [HahnSeries.coeff_single, hneZ, ↓reduceIte]
  · intro hnot
    exfalso
    exact hnot (Finset.mem_range.mpr (Nat.lt_succ_self P.natDegree))

private theorem evalInvT_injective {K : Type*} [Field K] : Function.Injective (evalInvT K) := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  by_contra hne
  have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
  have hcoeff := congrArg (fun f : LaurentSeries K => f.coeff (-(P.natDegree : ℤ))) hP
  rw [evalInvT_single_coeff, HahnSeries.coeff_zero] at hcoeff
  exact hlc hcoeff

@[simp]
private theorem evalInvT_X {K : Type*} [Field K] :
    evalInvT K (Polynomial.X : K[X]) = HahnSeries.single (-1 : ℤ) 1 := by
  change Polynomial.eval₂ HahnSeries.C (HahnSeries.single (-1 : ℤ) 1) Polynomial.X = _
  exact Polynomial.eval₂_X _ _

@[simp]
private theorem evalInvT_C {K : Type*} [Field K] (c : K) :
    evalInvT K (Polynomial.C c) = HahnSeries.C c := by
  change Polynomial.eval₂ HahnSeries.C (HahnSeries.single (-1 : ℤ) 1) (Polynomial.C c) = _
  exact Polynomial.eval₂_C _ _

/-- Canonical finite type of exponent vectors `Fin M →₀ ℕ` with total degree equal to `D`. -/
abbrev MonDeg (M D : ℕ) : Type :=
  { e : Fin M →₀ ℕ // (e.sum fun _ k => k) = D }

/-- Canonical finite type of square-free exponent vectors `Fin M →₀ ℕ` (`e r < 2` for all `r`). -/
abbrev SqFreeMon (M : ℕ) : Type :=
  { e : Fin M →₀ ℕ // ∀ r : Fin M, e r < 2 }

private theorem finite_monDeg (M D : ℕ) : Finite (MonDeg M D) := by
  let ι := { g : Fin M → Fin (D + 1) // (∑ r : Fin M, (g r).val) = D }
  have hfin : Finite ι := Subtype.finite
  refine Finite.of_injective (fun e : MonDeg M D =>
    (⟨fun r => ⟨e.1 r, by
      have : e.1 r ≤ e.1.sum fun _ k => k := by
        by_cases h0 : e.1 r = 0
        · simp [h0]
        · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
            (Finsupp.mem_support_iff.mpr h0)
      omega⟩, by
      simpa [Finsupp.sum_fintype] using e.2⟩ : ι)) ?_
  intro a b hab
  ext r
  exact congrArg (fun x : ι => (x.1 r).val) hab

private noncomputable instance instFintypeMonDeg (M D : ℕ) : Fintype (MonDeg M D) :=
  @Fintype.ofFinite _ (finite_monDeg M D)

private noncomputable instance instFintypeSqFreeMon (M : ℕ) : Fintype (SqFreeMon M) := by
  let e : SqFreeMon M ≃ (Fin M → Fin 2) :=
    { toFun := fun s r => ⟨s.1 r, s.2 r⟩
      invFun := fun f => ⟨Finsupp.equivFunOnFinite.symm (fun r => (f r).val),
        fun r => by simpa using (f r).isLt⟩
      left_inv := fun s => by ext r; simp
      right_inv := fun f => by ext r; simp }
  exact Fintype.ofEquiv (Fin M → Fin 2) e.symm

private theorem card_sqFreeMon (M : ℕ) : Fintype.card (SqFreeMon M) = 2 ^ M := by
  let e : SqFreeMon M ≃ (Fin M → Fin 2) :=
    { toFun := fun s r => ⟨s.1 r, s.2 r⟩
      invFun := fun f => ⟨Finsupp.equivFunOnFinite.symm (fun r => (f r).val),
        fun r => by simpa using (f r).isLt⟩
      left_inv := fun s => by ext r; simp
      right_inv := fun f => by ext r; simp }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

private noncomputable def degPart {R : Type*} [CommRing R] {M : ℕ} (d : ℕ)
    (f : MvPolynomial (Fin M) R) : MvPolynomial (Fin M) R :=
  ∑ e : MonDeg M d, MvPolynomial.monomial e.1 (f.coeff e.1)

private theorem degPart_coeff {R : Type*} [CommRing R] {M : ℕ} (d : ℕ)
    (f : MvPolynomial (Fin M) R) (m : Fin M →₀ ℕ) :
    (degPart d f).coeff m = if (m.sum fun _ k => k) = d then f.coeff m else 0 := by
  classical
  unfold degPart
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hm : (m.sum fun _ k => k) = d
  · simp only [hm, ↓reduceIte]
    rw [Finset.sum_eq_single ⟨m, hm⟩]
    · simp
    · intro e _ hne
      have he : e.1 ≠ m := fun h => hne (Subtype.ext h)
      simp [he]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  · simp only [hm, ↓reduceIte]
    refine Finset.sum_eq_zero fun e _ => ?_
    have he : e.1 ≠ m := fun h => hm (h ▸ e.2)
    simp [he]

private theorem degPart_totalDegree_le {R : Type*} [CommRing R] {M : ℕ} (d : ℕ)
    (f : MvPolynomial (Fin M) R) : (degPart d f).totalDegree ≤ d := by
  unfold degPart
  refine MvPolynomial.totalDegree_finsetSum_le fun e _ => ?_
  exact (MvPolynomial.totalDegree_monomial_le e.1 (f.coeff e.1)).trans_eq e.2

private theorem sub_deg2Part_totalDegree_lt_two {R : Type*} [CommRing R] {M : ℕ}
    {f : MvPolynomial (Fin M) R} (hf : f.totalDegree ≤ 2) :
    (f - degPart 2 f).totalDegree ≤ 1 := by
  refine Finset.sup_le fun m hm => ?_
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, degPart_coeff] at hm
  by_cases h2 : (m.sum fun _ k => k) = 2
  · simp [h2] at hm
  · simp only [h2, ↓reduceIte, sub_zero, ← MvPolynomial.mem_support_iff] at hm
    have hle : (m.sum fun _ k => k) ≤ 2 := (MvPolynomial.le_totalDegree hm).trans hf
    omega

private theorem degPart_monomial_of_eq {R : Type*} [CommRing R] {M : ℕ} {d : ℕ}
    {e : Fin M →₀ ℕ} (he : (e.sum fun _ k => k) = d) (c : R) :
    degPart d (MvPolynomial.monomial e c) = MvPolynomial.monomial e c := by
  ext m
  rw [degPart_coeff]
  by_cases hm : (m.sum fun _ k => k) = d
  · simp [hm]
  · have hne : e ≠ m := by rintro rfl; exact hm he
    simp [hm, MvPolynomial.coeff_monomial, hne]

private theorem degPart_monomial_of_ne {R : Type*} [CommRing R] {M : ℕ} {d : ℕ}
    {e : Fin M →₀ ℕ} (he : (e.sum fun _ k => k) ≠ d) (c : R) :
    degPart d (MvPolynomial.monomial e c) = 0 := by
  ext m
  simp only [degPart_coeff, AddMonoidAlgebra.coeff_zero]
  by_cases hm : (m.sum fun _ k => k) = d
  · have hne : e ≠ m := by rintro rfl; exact he hm
    simp [hm, MvPolynomial.coeff_monomial, hne]
  · simp [hm]

private theorem finsupp_card_zero_eq_zero {M : ℕ} {e : Fin M →₀ ℕ}
    (he : (e.sum fun _ k => k) = 0) : e = 0 := by
  ext i
  by_cases hi : e i = 0
  · simp [hi]
  · have hle : e i ≤ e.sum fun _ k => k :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hi)
    omega

private theorem finsupp_card_one_eq_single {M : ℕ} {e : Fin M →₀ ℕ}
    (he : (e.sum fun _ k => k) = 1) : ∃ i : Fin M, e = Finsupp.single i 1 := by
  have hcard : e.toMultiset.card = 1 := by
    rwa [Finsupp.card_toMultiset]
  obtain ⟨i, hi⟩ := Multiset.card_eq_one.mp hcard
  refine ⟨i, ?_⟩
  ext j
  have hcnt := congrArg (Multiset.count j) hi
  simp only [Finsupp.count_toMultiset, Multiset.count_singleton] at hcnt
  rw [hcnt, Finsupp.single_apply]
  by_cases hij : i = j <;> simp [hij, eq_comm]

private theorem finsupp_card_two_eq_add {M : ℕ} {e : Fin M →₀ ℕ}
    (he : (e.sum fun _ k => k) = 2) :
    ∃ i j : Fin M, e = Finsupp.single i 1 + Finsupp.single j 1 := by
  have hcard : e.toMultiset.card = 2 := by
    rwa [Finsupp.card_toMultiset]
  obtain ⟨i, j, hij⟩ := Multiset.card_eq_two.mp hcard
  refine ⟨i, j, ?_⟩
  ext k
  have hcnt := congrArg (Multiset.count k) hij
  rw [Finsupp.count_toMultiset, Multiset.insert_eq_cons, Multiset.count_cons,
    Multiset.count_singleton] at hcnt
  rw [hcnt, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Finsupp.single_apply]
  by_cases hki : k = i <;> by_cases hkj : k = j <;> by_cases hij' : i = j <;>
    simp_all [eq_comm]

private theorem aeval_deg2_taylor {K A : Type*} [Field K] [CommRing A] [Algebra K A] {M : ℕ}
    {f : MvPolynomial (Fin M) K} (hf : f.totalDegree ≤ 2)
    (p : Fin M → K) (y : Fin M → A) :
    MvPolynomial.aeval (fun i => algebraMap K A (p i) + y i) f =
      algebraMap K A (MvPolynomial.eval p f) +
        (∑ j : Fin M, algebraMap K A (MvPolynomial.eval p (MvPolynomial.pderiv j f)) * y j) +
        MvPolynomial.aeval y (degPart 2 f) := by
  have hsum : f = ∑ e ∈ f.support, MvPolynomial.C (f.coeff e) * MvPolynomial.monomial e 1 := by
    conv_lhs => rw [f.as_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [MvPolynomial.C_mul_monomial, mul_one]
  have hdegPart_sum :
      degPart 2 f = ∑ e ∈ f.support,
        MvPolynomial.C (f.coeff e) * degPart 2 (MvPolynomial.monomial e 1) := by
    ext m
    rw [degPart_coeff, MvPolynomial.coeff_sum]
    by_cases hsum_m : (m.sum fun _ k => k) = 2
    · simp only [hsum_m, ↓reduceIte, MvPolynomial.coeff_C_mul, degPart_coeff,
        MvPolynomial.coeff_monomial, mul_ite, mul_one, mul_zero]
      by_cases hm : m ∈ f.support
      · rw [Finset.sum_eq_single m]
        · simp
        · intro e _ hne
          simp [hne]
        · intro hnot; exact False.elim (hnot hm)
      · rw [MvPolynomial.notMem_support_iff.mp hm]
        symm
        refine Finset.sum_eq_zero fun e he => ?_
        have hne : e ≠ m := fun h => hm (h ▸ he)
        simp [hne]
    · simp only [hsum_m, ↓reduceIte, MvPolynomial.coeff_C_mul, degPart_coeff, mul_zero]
      symm
      exact Finset.sum_eq_zero fun _ _ => rfl
  have hmon : ∀ (e : Fin M →₀ ℕ), (e.sum fun _ k => k) ≤ 2 →
      MvPolynomial.aeval (fun i => algebraMap K A (p i) + y i) (MvPolynomial.monomial e (1 : K)) =
        algebraMap K A (MvPolynomial.eval p (MvPolynomial.monomial e (1 : K))) +
          (∑ j : Fin M,
            algebraMap K A
              (MvPolynomial.eval p (MvPolynomial.pderiv j (MvPolynomial.monomial e (1 : K)))) *
              y j) +
          MvPolynomial.aeval y (degPart 2 (MvPolynomial.monomial e (1 : K))) := by
    intro e hdeg_e
    rcases Nat.lt_trichotomy (e.sum fun _ k => k) 1 with hlt1 | heq1 | hgt1
    · have h0 : (e.sum fun _ k => k) = 0 := by omega
      obtain rfl := finsupp_card_zero_eq_zero h0
      rw [degPart_monomial_of_ne (by simp), MvPolynomial.monomial_zero', MvPolynomial.C_1]
      simp
    · obtain ⟨i, rfl⟩ := finsupp_card_one_eq_single heq1
      rw [degPart_monomial_of_ne (by simp [Finsupp.sum_single_index]),
        ← MvPolynomial.X_pow_eq_monomial, pow_one]
      simp [MvPolynomial.pderiv_X, Pi.single_apply]
    · have h2 : (e.sum fun _ k => k) = 2 := by omega
      obtain ⟨i, j, rfl⟩ := finsupp_card_two_eq_add h2
      rw [degPart_monomial_of_eq h2]
      have hmul : (MvPolynomial.monomial (Finsupp.single i 1 + Finsupp.single j 1) (1 : K)) =
          MvPolynomial.X i * MvPolynomial.X j := by
        rw [← one_mul (1 : K), ← MvPolynomial.monomial_mul_monomial,
          ← MvPolynomial.X_pow_eq_monomial, pow_one, ← MvPolynomial.X_pow_eq_monomial, pow_one]
      rw [hmul]
      simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X,
        MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply,
        add_mul, mul_add, map_add, Finset.sum_add_distrib]
      have hs1 : (∑ k : Fin M,
          algebraMap K A (MvPolynomial.eval p (if i = k then (1 : MvPolynomial (Fin M) K) else 0)) *
            algebraMap K A (p j) * y k) =
          algebraMap K A (p j) * y i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki
          simp [Ne.symm hki]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      have hs2 : (∑ k : Fin M,
          algebraMap K A (p i) *
            algebraMap K A (MvPolynomial.eval p (if j = k then (1 : MvPolynomial (Fin M) K) else 0)) *
            y k) =
          algebraMap K A (p i) * y j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj
          simp [Ne.symm hkj]
        · intro hj; exact False.elim (hj (Finset.mem_univ j))
      rw [hs1, hs2]
      ring
  have hind : ∀ (s : Finset (Fin M →₀ ℕ)), (∀ e ∈ s, (e.sum fun _ k => k) ≤ 2) →
      MvPolynomial.aeval (fun i => algebraMap K A (p i) + y i)
          (∑ e ∈ s, MvPolynomial.C (f.coeff e) * MvPolynomial.monomial e (1 : K)) =
        algebraMap K A
            (MvPolynomial.eval p
              (∑ e ∈ s, MvPolynomial.C (f.coeff e) * MvPolynomial.monomial e (1 : K))) +
          (∑ j : Fin M,
            algebraMap K A (MvPolynomial.eval p (MvPolynomial.pderiv j
              (∑ e ∈ s, MvPolynomial.C (f.coeff e) * MvPolynomial.monomial e (1 : K)))) * y j) +
          MvPolynomial.aeval y
            (∑ e ∈ s, MvPolynomial.C (f.coeff e) *
              degPart 2 (MvPolynomial.monomial e (1 : K))) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty =>
        intro _
        simp
    | @insert e s he ih =>
        intro hs
        have he2 : (e.sum fun _ k => k) ≤ 2 := hs e (Finset.mem_insert_self e s)
        have ihs := ih fun d hd => hs d (Finset.mem_insert_of_mem hd)
        simp only [Finset.sum_insert he, map_add, map_mul, MvPolynomial.aeval_C,
          MvPolynomial.eval_C, MvPolynomial.pderiv_C_mul, add_mul, Finset.sum_add_distrib]
        rw [ihs, hmon e he2]
        simp only [mul_add, Finset.mul_sum, ← mul_assoc]
        ring
  simpa only [← hsum, ← hdegPart_sum] using
    hind f.support fun e he => (MvPolynomial.le_totalDegree he).trans hf

private noncomputable def redStepMatrix {K : Type*} [Field K] {M : ℕ}
    (q : Fin M → MvPolynomial (Fin M) K) (D : ℕ) :
    Matrix (MonDeg M D) (MonDeg M D) K[X] :=
  Matrix.of fun e₁ e₂ =>
    if hsq : ∀ r : Fin M, e₁.1 r < 2 then
      if e₁ = e₂ then 1 else 0
    else
      let r := Classical.choose (not_forall.mp hsq)
      let e' := e₁.1 - Finsupp.single r 2
      (if e₁ = e₂ then (1 : K[X]) else 0) +
        Polynomial.X * Polynomial.C (if e' ≤ e₂.1 then (degPart 2 (q r)).coeff (e₂.1 - e') else 0)

private noncomputable def redStepRowPoly {K : Type*} [Field K] {M : ℕ}
    (q : Fin M → MvPolynomial (Fin M) K) (D : ℕ) (e₁ : MonDeg M D) :
    MvPolynomial (Fin M) K[X] :=
  if hsq : ∀ r : Fin M, e₁.1 r < 2 then
    MvPolynomial.monomial e₁.1 1
  else
    let r := Classical.choose (not_forall.mp hsq)
    let e' := e₁.1 - Finsupp.single r 2
    MvPolynomial.monomial e' 1 *
      (MvPolynomial.C Polynomial.X * MvPolynomial.map Polynomial.C (degPart 2 (q r)) +
        MvPolynomial.X r ^ 2)

private noncomputable def redStepLowErr {K : Type*} [Field K] {M : ℕ}
    (q : Fin M → MvPolynomial (Fin M) K) (D : ℕ) (e₁ : MonDeg M D) :
    MvPolynomial (Fin M) K[X] :=
  if hsq : ∀ r : Fin M, e₁.1 r < 2 then
    0
  else
    let r := Classical.choose (not_forall.mp hsq)
    let e' := e₁.1 - Finsupp.single r 2
    MvPolynomial.monomial e' 1 *
      (MvPolynomial.C Polynomial.X * MvPolynomial.map Polynomial.C (q r - degPart 2 (q r)))

private theorem redStepRowPoly_eval_at_zero {K : Type*} [Field K] {M : ℕ}
    (q : Fin M → MvPolynomial (Fin M) K) (D : ℕ) :
    (redStepMatrix q D).map (Polynomial.eval 0) = 1 := by
  ext e₁ e₂
  simp only [redStepMatrix, Matrix.map_apply, Matrix.of_apply, Matrix.one_apply]
  split_ifs <;> simp_all

private theorem redStepMatrix_det_ne_zero {K : Type*} [Field K] {M : ℕ}
    (q : Fin M → MvPolynomial (Fin M) K) (D : ℕ) :
    (redStepMatrix q D).det ≠ 0 := by
  intro hdet
  have hev := congrArg (Polynomial.eval (0 : K)) hdet
  have hmap : Polynomial.eval (0 : K) (redStepMatrix q D).det =
      ((Polynomial.evalRingHom (0 : K)).mapMatrix (redStepMatrix q D)).det :=
    RingHom.map_det (Polynomial.evalRingHom (0 : K)) (redStepMatrix q D)
  have hmap2 : (Polynomial.evalRingHom (0 : K)).mapMatrix (redStepMatrix q D) =
      (redStepMatrix q D).map (Polynomial.eval 0) := by
    ext; rfl
  rw [hmap, hmap2, redStepRowPoly_eval_at_zero, Matrix.det_one, Polynomial.eval_zero] at hev
  exact one_ne_zero hev

private theorem monomial_mul_coeff_eq {R : Type*} [CommRing R] {M : ℕ}
    (e' e₂ : Fin M →₀ ℕ) (f : MvPolynomial (Fin M) R) :
    (MvPolynomial.monomial e' 1 * f).coeff e₂ =
      if e' ≤ e₂ then f.coeff (e₂ - e') else 0 := by
  classical
  conv_lhs => rw [f.as_sum]
  rw [Finset.mul_sum]
  simp only [MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial]
  by_cases hle : e' ≤ e₂
  · simp only [hle, ↓reduceIte]
    rw [Finset.sum_eq_single (e₂ - e')]
    · simp [add_tsub_cancel_of_le hle]
    · intro d _ hne
      have hneq : e' + d ≠ e₂ := fun heq => hne (by rw [← heq, add_tsub_cancel_left])
      simp [hneq]
    · intro hm
      rw [MvPolynomial.notMem_support_iff.mp hm]
      simp
  · simp only [hle, ↓reduceIte]
    refine Finset.sum_eq_zero fun d _ => ?_
    have hneq : e' + d ≠ e₂ := by
      intro heq
      apply hle
      intro i
      rw [← heq]
      simp
    simp [hneq]

private theorem deg2_monomial_mul_totalDegree_eq {R : Type*} [CommRing R] {M : ℕ}
    (e' : Fin M →₀ ℕ) (f : MvPolynomial (Fin M) R) (m : Fin M →₀ ℕ)
    (hm : m ∈ (MvPolynomial.monomial e' 1 * f).support)
    (hf : ∀ d ∈ f.support, (d.sum fun _ k => k) = 2) :
    (m.sum fun _ k => k) = (e'.sum fun _ k => k) + 2 := by
  rw [MvPolynomial.mem_support_iff, monomial_mul_coeff_eq] at hm
  split_ifs at hm with hle
  · rw [← MvPolynomial.mem_support_iff] at hm
    have hd2 := hf (m - e') hm
    have hadd : e' + (m - e') = m := add_tsub_cancel_of_le hle
    have hs := congrArg (fun u : Fin M →₀ ℕ => u.sum fun _ k => k) hadd
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), hd2] at hs
    exact hs.symm
  · contradiction

private theorem redStepRowPoly_coeff {K : Type*} [Field K] {M : ℕ}
    (q : Fin M → MvPolynomial (Fin M) K) (D : ℕ) (e₁ : MonDeg M D) :
    (∀ m : Fin M →₀ ℕ, (m.sum fun _ k => k) ≠ D → (redStepRowPoly q D e₁).coeff m = 0) ∧
    (∀ e₂ : MonDeg M D, (redStepRowPoly q D e₁).coeff e₂.1 = redStepMatrix q D e₁ e₂) := by
  classical
  by_cases hsq : ∀ r : Fin M, e₁.1 r < 2
  · constructor
    · intro m hm
      unfold redStepRowPoly
      have hne : e₁.1 ≠ m := by rintro rfl; exact hm e₁.2
      split_ifs
      simp [MvPolynomial.coeff_monomial, hne]
    · intro e₂
      unfold redStepRowPoly redStepMatrix
      simp only [Matrix.of_apply]
      split_ifs with h1
      · simp [MvPolynomial.coeff_monomial, h1]
      · have hne : e₁.1 ≠ e₂.1 := fun h => h1 (Subtype.ext h)
        simp [MvPolynomial.coeff_monomial, hne]
  · set r := Classical.choose (not_forall.mp hsq)
    set e' := e₁.1 - Finsupp.single r 2
    have hr2 : ¬ e₁.1 r < 2 := Classical.choose_spec (not_forall.mp hsq)
    have hsingle_le : Finsupp.single r 2 ≤ e₁.1 := fun j => by
      by_cases hj : j = r
      · subst hj; simp only [Finsupp.single_eq_same]; omega
      · simp [Finsupp.single_eq_of_ne hj]
    have he'_add : e' + Finsupp.single r 2 = e₁.1 := tsub_add_cancel_of_le hsingle_le
    have he'_deg : (e'.sum fun _ k => k) + 2 = D := by
      have h := congrArg (fun u : Fin M →₀ ℕ => u.sum fun _ k => k) he'_add
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl, e₁.2] at h
      exact h
    have heq_row : redStepRowPoly q D e₁ =
        MvPolynomial.monomial e₁.1 1 +
          MvPolynomial.C Polynomial.X *
            (MvPolynomial.monomial e' 1 * MvPolynomial.map Polynomial.C (degPart 2 (q r))) := by
      unfold redStepRowPoly
      split_ifs
      have hx2 : MvPolynomial.monomial e' 1 * (MvPolynomial.X r : MvPolynomial (Fin M) K[X]) ^ 2 =
          MvPolynomial.monomial e₁.1 1 := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul, he'_add]
      dsimp only
      rw [mul_add, hx2, add_comm, mul_left_comm]
    have hdeg2_supp : ∀ d ∈ (MvPolynomial.map Polynomial.C (degPart 2 (q r))).support,
        (d.sum fun _ k => k) = 2 := by
      intro d hd
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map, degPart_coeff] at hd
      by_cases h2 : (d.sum fun _ k => k) = 2
      · exact h2
      · simp [h2] at hd
    constructor
    · intro m hm
      rw [heq_row]
      change (MvPolynomial.monomial e₁.1 1).coeff m +
          (MvPolynomial.C Polynomial.X *
            (MvPolynomial.monomial e' 1 * MvPolynomial.map Polynomial.C (degPart 2 (q r)))).coeff m = 0
      rw [MvPolynomial.coeff_C_mul]
      have hne : e₁.1 ≠ m := by rintro rfl; exact hm e₁.2
      have h1 : (MvPolynomial.monomial e₁.1 (1 : K[X])).coeff m = 0 := by
        simp [MvPolynomial.coeff_monomial, hne]
      have h2 : (MvPolynomial.monomial e' 1 *
          MvPolynomial.map Polynomial.C (degPart 2 (q r))).coeff m = 0 := by
        by_contra hnz
        have hmem : m ∈ (MvPolynomial.monomial e' 1 *
            MvPolynomial.map Polynomial.C (degPart 2 (q r))).support :=
          MvPolynomial.mem_support_iff.mpr hnz
        have hmD := deg2_monomial_mul_totalDegree_eq e' _ m hmem hdeg2_supp
        rw [he'_deg] at hmD
        exact hm hmD
      simp [h1, h2]
    · intro e₂
      rw [heq_row]
      change (MvPolynomial.monomial e₁.1 1).coeff e₂.1 +
          (MvPolynomial.C Polynomial.X *
            (MvPolynomial.monomial e' 1 *
              MvPolynomial.map Polynomial.C (degPart 2 (q r)))).coeff e₂.1 =
          redStepMatrix q D e₁ e₂
      have hmat : redStepMatrix q D e₁ e₂ =
          (if e₁ = e₂ then (1 : K[X]) else 0) +
            Polynomial.X *
              Polynomial.C (if e' ≤ e₂.1 then (degPart 2 (q r)).coeff (e₂.1 - e') else 0) := by
        unfold redStepMatrix
        simp only [Matrix.of_apply]
        split_ifs <;> first | contradiction | rfl
      have h1 : (MvPolynomial.monomial e₁.1 (1 : K[X])).coeff e₂.1 =
          if e₁ = e₂ then 1 else 0 := by
        rw [MvPolynomial.coeff_monomial]
        by_cases h1 : e₁ = e₂
        · simp [h1]
        · have hne : e₁.1 ≠ e₂.1 := fun h => h1 (Subtype.ext h)
          simp [h1, hne]
      have h2 :
          (if e' ≤ e₂.1 then (MvPolynomial.map Polynomial.C (degPart 2 (q r))).coeff (e₂.1 - e')
            else 0) =
            Polynomial.C (if e' ≤ e₂.1 then (degPart 2 (q r)).coeff (e₂.1 - e') else 0) := by
        split_ifs <;> simp [MvPolynomial.coeff_map]
      rw [MvPolynomial.coeff_C_mul, monomial_mul_coeff_eq, hmat, h1, h2]

private theorem redStepRowPoly_eq_sum {K : Type*} [Field K] {M : ℕ}
    (q : Fin M → MvPolynomial (Fin M) K) (D : ℕ) (e₁ : MonDeg M D) :
    MvPolynomial.map (evalInvT K) (redStepRowPoly q D e₁) =
      ∑ e₂ : MonDeg M D,
        MvPolynomial.C (evalInvT K (redStepMatrix q D e₁ e₂)) * MvPolynomial.monomial e₂.1 1 := by
  classical
  apply MvPolynomial.ext
  intro m
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
  by_cases hmD : (m.sum fun _ k => k) = D
  · rw [Finset.sum_eq_single ⟨m, hmD⟩]
    · simp [(redStepRowPoly_coeff q D e₁).2 ⟨m, hmD⟩]
    · intro e₂ _ hne
      have he : e₂.1 ≠ m := fun h => hne (Subtype.ext h)
      simp [he]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  · rw [(redStepRowPoly_coeff q D e₁).1 m hmD, map_zero]
    symm
    apply Finset.sum_eq_zero
    intro e₂ _
    have he : e₂.1 ≠ m := fun h => hmD (h ▸ e₂.2)
    simp [he]

private noncomputable def liftedQ {K : Type*} [Field K] {M : ℕ}
    (q : Fin M → MvPolynomial (Fin M) K) (r : Fin M) :
    MvPolynomial (Fin M) (LaurentSeries K) :=
  MvPolynomial.map HahnSeries.C (q r) +
    MvPolynomial.C (HahnSeries.single (1 : ℤ) 1) * MvPolynomial.X r ^ 2

private noncomputable def liftedQIdeal {K : Type*} [Field K] {M : ℕ}
    (q : Fin M → MvPolynomial (Fin M) K) :
    Ideal (MvPolynomial (Fin M) (LaurentSeries K)) :=
  Ideal.span (Set.range (liftedQ q))

private theorem redStepRowPoly_add_lowErr_mem {K : Type*} [Field K] {M : ℕ}
    (q : Fin M → MvPolynomial (Fin M) K) (D : ℕ) (e₁ : MonDeg M D) :
    ((∀ r : Fin M, e₁.1 r < 2) ∧
      MvPolynomial.map (evalInvT K) (redStepRowPoly q D e₁) = MvPolynomial.monomial e₁.1 1 ∧
      redStepLowErr q D e₁ = 0) ∨
    (¬ (∀ r : Fin M, e₁.1 r < 2) ∧
      MvPolynomial.map (evalInvT K) (redStepRowPoly q D e₁ + redStepLowErr q D e₁) ∈
        liftedQIdeal q) := by
  by_cases hsq : ∀ r : Fin M, e₁.1 r < 2
  · left
    refine ⟨hsq, ?_, ?_⟩
    · unfold redStepRowPoly
      split_ifs
      rw [MvPolynomial.map_monomial, map_one]
    · unfold redStepLowErr
      split_ifs
      rfl
  · right
    refine ⟨hsq, ?_⟩
    set r := Classical.choose (not_forall.mp hsq)
    set e' := e₁.1 - Finsupp.single r 2
    have hsum_poly : redStepRowPoly q D e₁ + redStepLowErr q D e₁ =
        MvPolynomial.monomial e' 1 *
          (MvPolynomial.C Polynomial.X * MvPolynomial.map Polynomial.C (q r) +
            MvPolynomial.X r ^ 2) := by
      unfold redStepRowPoly redStepLowErr
      split_ifs
      dsimp only
      rw [← mul_add]
      congr 1
      have hsplit : degPart 2 (q r) + (q r - degPart 2 (q r)) = q r := add_sub_cancel _ _
      rw [add_right_comm, ← mul_add, ← map_add, hsplit]
    rw [hsum_poly, map_mul, map_add, map_mul, MvPolynomial.map_C, evalInvT_X,
      MvPolynomial.map_map, map_pow, MvPolynomial.map_X]
    have hcomp : (evalInvT K).comp Polynomial.C = (HahnSeries.C : K →+* LaurentSeries K) := by
      ext c; simp
    rw [hcomp]
    have hfactor :
        MvPolynomial.C (HahnSeries.single (-1 : ℤ) (1 : K)) * MvPolynomial.map HahnSeries.C (q r) +
            MvPolynomial.X r ^ 2 =
          MvPolynomial.C (HahnSeries.single (-1 : ℤ) (1 : K)) * liftedQ q r := by
      unfold liftedQ
      rw [mul_add, ← mul_assoc, ← MvPolynomial.C_mul, HahnSeries.single_mul_single, one_mul]
      simp [HahnSeries.single_zero_one]
    rw [hfactor]
    have hmem : liftedQ q r ∈ liftedQIdeal q := Ideal.subset_span ⟨r, rfl⟩
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hmem)

private theorem totalDegree_map_le_aux {R S : Type*} [CommRing R] [CommRing S] {σ : Type*}
    (φ : R →+* S) (f : MvPolynomial σ R) :
    (MvPolynomial.map φ f).totalDegree ≤ f.totalDegree := by
  refine Finset.sup_le fun s hs => MvPolynomial.le_totalDegree ?_
  rw [MvPolynomial.mem_support_iff] at hs ⊢
  intro h0
  exact hs (by rw [MvPolynomial.coeff_map, h0, map_zero])

private theorem redStepLowErr_totalDegree_lt {K : Type*} [Field K] {M : ℕ}
    {q : Fin M → MvPolynomial (Fin M) K} (hq : ∀ r : Fin M, (q r).totalDegree ≤ 2)
    {D : ℕ} (e₁ : MonDeg M D) :
    (MvPolynomial.map (evalInvT K) (redStepLowErr q D e₁)).totalDegree < max 1 D := by
  by_cases hsq : ∀ r : Fin M, e₁.1 r < 2
  · have hzero : redStepLowErr q D e₁ = 0 := by
      unfold redStepLowErr
      split_ifs
      rfl
    rw [hzero, map_zero, MvPolynomial.totalDegree_zero]
    omega
  · set r := Classical.choose (not_forall.mp hsq)
    set e' := e₁.1 - Finsupp.single r 2
    have hr2 : ¬ e₁.1 r < 2 := Classical.choose_spec (not_forall.mp hsq)
    have hsingle_le : Finsupp.single r 2 ≤ e₁.1 := fun j => by
      by_cases hj : j = r
      · subst hj; simp only [Finsupp.single_eq_same]; omega
      · simp [Finsupp.single_eq_of_ne hj]
    have he'_add : e' + Finsupp.single r 2 = e₁.1 := tsub_add_cancel_of_le hsingle_le
    have he'_deg : (e'.sum fun _ k => k) + 2 = D := by
      have h := congrArg (fun u : Fin M →₀ ℕ => u.sum fun _ k => k) he'_add
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl, e₁.2] at h
      exact h
    have h2D : 2 ≤ D := by omega
    have hmax : max 1 D = D := max_eq_right (by omega)
    have hred : redStepLowErr q D e₁ = MvPolynomial.monomial e' 1 *
        (MvPolynomial.C Polynomial.X * MvPolynomial.map Polynomial.C (q r - degPart 2 (q r))) := by
      unfold redStepLowErr
      split_ifs
      rfl
    rw [hmax, hred, map_mul, map_mul, MvPolynomial.map_monomial, map_one,
      MvPolynomial.map_C, MvPolynomial.map_map]
    have h1 : (MvPolynomial.monomial e' (1 : LaurentSeries K)).totalDegree ≤ D - 2 := by
      refine (MvPolynomial.totalDegree_monomial_le e' 1).trans ?_
      change (e'.sum fun _ k => k) ≤ D - 2
      omega
    have h2 : (MvPolynomial.C (evalInvT K Polynomial.X) *
        MvPolynomial.map ((evalInvT K).comp Polynomial.C)
          (q r - degPart 2 (q r))).totalDegree ≤ 1 := by
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (totalDegree_map_le_aux _ _).trans (sub_deg2Part_totalDegree_lt_two (hq r))
    exact (MvPolynomial.totalDegree_mul _ _).trans_lt (by omega)

private noncomputable def sqFreeSubmodule (K : Type*) [Field K] (M : ℕ) :
    Submodule (LaurentSeries K) (MvPolynomial (Fin M) (LaurentSeries K)) :=
  Submodule.span (LaurentSeries K)
    (Set.range fun s : SqFreeMon M => MvPolynomial.monomial s.1 (1 : LaurentSeries K))

private theorem monomial_reduce_deg {K : Type*} [Field K] {M : ℕ}
    {q : Fin M → MvPolynomial (Fin M) K} (hq : ∀ r : Fin M, (q r).totalDegree ≤ 2) :
    ∀ (D : ℕ) (e₀ : MonDeg M D),
      ∃ g ∈ sqFreeSubmodule K M, ∃ r : MvPolynomial (Fin M) (LaurentSeries K),
        r.totalDegree < max 1 D ∧
        MvPolynomial.monomial e₀.1 (1 : LaurentSeries K) - (g + r) ∈ liftedQIdeal q := by
  intro D e₀
  by_cases hD0 : D = 0
  · subst hD0
    have hsq : ∀ r : Fin M, e₀.1 r < 2 := fun r => by
      have hle : e₀.1 r ≤ e₀.1.sum fun _ k => k := by
        by_cases hr : e₀.1 r = 0
        · simp [hr]
        · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hr)
      omega
    refine ⟨MvPolynomial.monomial e₀.1 1, Submodule.subset_span ⟨⟨e₀.1, hsq⟩, rfl⟩, 0, ?_, ?_⟩
    · simp
    · simp
  · have hD1 : max 1 D = D := max_eq_right (Nat.pos_of_ne_zero hD0)
    let AL : Matrix (MonDeg M D) (MonDeg M D) (LaurentSeries K) :=
      (redStepMatrix q D).map (evalInvT K)
    have hdetAL : AL.det ≠ 0 := by
      have hmap : ((evalInvT K).mapMatrix (redStepMatrix q D)).det =
          evalInvT K (redStepMatrix q D).det :=
        (RingHom.map_det (evalInvT K) (redStepMatrix q D)).symm
      change ((evalInvT K).mapMatrix (redStepMatrix q D)).det ≠ 0
      rw [hmap]
      exact fun h => redStepMatrix_det_ne_zero q D
        (evalInvT_injective (by simpa using h))
    have hunitAL : IsUnit AL.det := IsUnit.mk0 AL.det hdetAL
    have hinvAL : AL⁻¹ * AL = 1 := Matrix.nonsing_inv_mul AL hunitAL
    have hbasis : MvPolynomial.monomial e₀.1 (1 : LaurentSeries K) =
        ∑ e₁ : MonDeg M D, MvPolynomial.C (AL⁻¹ e₀ e₁) *
          MvPolynomial.map (evalInvT K) (redStepRowPoly q D e₁) := by
      calc MvPolynomial.monomial e₀.1 (1 : LaurentSeries K)
          = ∑ e₂ : MonDeg M D,
              MvPolynomial.C ((1 : Matrix (MonDeg M D) (MonDeg M D) (LaurentSeries K)) e₀ e₂) *
                MvPolynomial.monomial e₂.1 (1 : LaurentSeries K) := by
              simp only [Matrix.one_apply]
              rw [Finset.sum_eq_single e₀]
              · simp
              · intro e₂ _ hne
                simp [hne.symm]
              · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
        _ = ∑ e₂ : MonDeg M D,
              MvPolynomial.C ((AL⁻¹ * AL) e₀ e₂) *
                MvPolynomial.monomial e₂.1 (1 : LaurentSeries K) := by
              rw [hinvAL]
        _ = ∑ e₁ : MonDeg M D, MvPolynomial.C (AL⁻¹ e₀ e₁) *
              MvPolynomial.map (evalInvT K) (redStepRowPoly q D e₁) := by
              conv_lhs =>
                arg 2; ext e₂
                rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
                arg 2; ext e₁
                rw [map_mul, mul_assoc]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun e₁ _ => ?_
              rw [redStepRowPoly_eq_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun e₂ _ => ?_
              rfl
    let g := ∑ e₁ ∈ (Finset.univ : Finset (MonDeg M D)).filter
        (fun e => ∀ r : Fin M, e.1 r < 2),
      MvPolynomial.C (AL⁻¹ e₀ e₁) * MvPolynomial.monomial e₁.1 (1 : LaurentSeries K)
    let rPoly := -(∑ e₁ ∈ (Finset.univ : Finset (MonDeg M D)).filter
        (fun e => ¬ (∀ r : Fin M, e.1 r < 2)),
      MvPolynomial.C (AL⁻¹ e₀ e₁) * MvPolynomial.map (evalInvT K) (redStepLowErr q D e₁))
    have hg_mem : g ∈ sqFreeSubmodule K M := by
      refine Submodule.sum_mem _ fun e₁ he₁ => ?_
      rw [Finset.mem_filter] at he₁
      rw [← MvPolynomial.smul_eq_C_mul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨e₁.1, he₁.2⟩, rfl⟩)
    have hr_deg : rPoly.totalDegree < max 1 D := by
      rw [hD1, MvPolynomial.totalDegree_neg]
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans_lt ?_
      rw [Finset.sup_lt_iff (Nat.pos_of_ne_zero hD0)]
      intro e₁ _
      refine (MvPolynomial.totalDegree_mul _ _).trans_lt ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      simpa [hD1] using redStepLowErr_totalDegree_lt hq e₁
    have hdiff_mem : MvPolynomial.monomial e₀.1 (1 : LaurentSeries K) - (g + rPoly) ∈
        liftedQIdeal q := by
      have hdecomp : MvPolynomial.monomial e₀.1 (1 : LaurentSeries K) - (g + rPoly) =
          ∑ e₁ ∈ (Finset.univ : Finset (MonDeg M D)).filter
              (fun e => ¬ (∀ r : Fin M, e.1 r < 2)),
            MvPolynomial.C (AL⁻¹ e₀ e₁) *
              MvPolynomial.map (evalInvT K) (redStepRowPoly q D e₁ + redStepLowErr q D e₁) := by
        rw [hbasis]
        unfold g rPoly
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (MonDeg M D))
          (fun e => ∀ r : Fin M, e.1 r < 2)]
        have hsq_eq :
            (∑ e₁ ∈ (Finset.univ : Finset (MonDeg M D)).filter
                (fun e => ∀ r : Fin M, e.1 r < 2),
              MvPolynomial.C (AL⁻¹ e₀ e₁) * MvPolynomial.map (evalInvT K) (redStepRowPoly q D e₁)) =
              ∑ e₁ ∈ (Finset.univ : Finset (MonDeg M D)).filter
                  (fun e => ∀ r : Fin M, e.1 r < 2),
                MvPolynomial.C (AL⁻¹ e₀ e₁) * MvPolynomial.monomial e₁.1 1 := by
          refine Finset.sum_congr rfl fun e₁ he₁ => ?_
          rw [Finset.mem_filter] at he₁
          congr 1
          unfold redStepRowPoly
          split_ifs with hsq
          · rw [MvPolynomial.map_monomial, map_one]
          · exact False.elim (hsq he₁.2)
        rw [hsq_eq]
        simp_rw [map_add, mul_add, Finset.sum_add_distrib]
        abel
      rw [hdecomp]
      refine Ideal.sum_mem _ fun e₁ he₁ => ?_
      rw [Finset.mem_filter] at he₁
      rcases redStepRowPoly_add_lowErr_mem q D e₁ with h1 | h2
      · exact False.elim (he₁.2 h1.1)
      · exact Ideal.mul_mem_left _ _ h2.2
    exact ⟨g, hg_mem, rPoly, hr_deg, hdiff_mem⟩

private theorem poly_reduce_sqFree {K : Type*} [Field K] {M : ℕ}
    {q : Fin M → MvPolynomial (Fin M) K} (hq : ∀ r : Fin M, (q r).totalDegree ≤ 2) :
    ∀ D : ℕ, ∀ f : MvPolynomial (Fin M) (LaurentSeries K), f.totalDegree ≤ D →
      ∃ g ∈ sqFreeSubmodule K M, f - g ∈ liftedQIdeal q := by
  intro D
  induction D using Nat.strong_induction_on with
  | h D ih =>
      intro f hfD
      have hpoly : f = ∑ e ∈ f.support,
          MvPolynomial.C (f.coeff e) * MvPolynomial.monomial e (1 : LaurentSeries K) := by
        conv_lhs => rw [f.as_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [MvPolynomial.C_mul_monomial, mul_one]
      rcases Nat.eq_zero_or_pos D with rfl | hDpos
      · refine ⟨∑ e ∈ f.support,
            MvPolynomial.C (f.coeff e) * MvPolynomial.monomial e 1, ?_, ?_⟩
        · refine Submodule.sum_mem _ fun e he => ?_
          have he0 : (e.sum fun _ k => k) = 0 := by
            have := (MvPolynomial.le_totalDegree he).trans hfD
            omega
          have hsq : ∀ r : Fin M, e r < 2 := fun r => by
            have hle : e r ≤ e.sum fun _ k => k := by
              by_cases hr : e r = 0
              · simp [hr]
              · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
                  (Finsupp.mem_support_iff.mpr hr)
            omega
          rw [← MvPolynomial.smul_eq_C_mul]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨e, hsq⟩, rfl⟩)
        · rw [← hpoly, sub_self]
          exact Ideal.zero_mem _
      · have hmax : max 1 D = D := max_eq_right hDpos
        have he_red : ∀ e ∈ f.support,
            ∃ g_e ∈ sqFreeSubmodule K M, ∃ r_e : MvPolynomial (Fin M) (LaurentSeries K),
              r_e.totalDegree < D ∧
              MvPolynomial.monomial e (1 : LaurentSeries K) - (g_e + r_e) ∈ liftedQIdeal q := by
          intro e he
          set deg_e := e.sum fun _ k => k
          have hdeg_le : deg_e ≤ D := (MvPolynomial.le_totalDegree he).trans hfD
          obtain ⟨g_e, hg_e, r_e, hr_e, hid⟩ := monomial_reduce_deg hq deg_e ⟨e, rfl⟩
          refine ⟨g_e, hg_e, r_e, ?_, hid⟩
          have : max 1 deg_e ≤ D := max_le hDpos hdeg_le
          omega
        choose gMap hgMap rMap hrMap hidMap using he_red
        let g1 := ∑ e ∈ f.support.attach, MvPolynomial.C (f.coeff e.1) * gMap e.1 e.2
        let r1 := ∑ e ∈ f.support.attach, MvPolynomial.C (f.coeff e.1) * rMap e.1 e.2
        have hg1 : g1 ∈ sqFreeSubmodule K M := by
          refine Submodule.sum_mem _ fun e _ => ?_
          rw [← MvPolynomial.smul_eq_C_mul]
          exact Submodule.smul_mem _ _ (hgMap e.1 e.2)
        have hdiff1 : f - (g1 + r1) ∈ liftedQIdeal q := by
          have hs : f - (g1 + r1) = ∑ e ∈ f.support.attach,
              MvPolynomial.C (f.coeff e.1) *
                (MvPolynomial.monomial e.1 (1 : LaurentSeries K) -
                  (gMap e.1 e.2 + rMap e.1 e.2)) := by
            conv_lhs =>
              rw [hpoly, ← Finset.sum_attach f.support
                (fun e => MvPolynomial.C (f.coeff e) * MvPolynomial.monomial e (1 : LaurentSeries K))]
            unfold g1 r1
            simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, mul_sub, mul_add]
          rw [hs]
          exact Ideal.sum_mem _ fun e _ => Ideal.mul_mem_left _ _ (hidMap e.1 e.2)
        have hr1_deg : r1.totalDegree ≤ D - 1 := by
          refine MvPolynomial.totalDegree_finsetSum_le fun e _ => ?_
          refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_C, zero_add]
          exact Nat.le_pred_of_lt (hrMap e.1 e.2)
        obtain ⟨g2, hg2, hdiff2⟩ := ih (D - 1) (Nat.sub_lt hDpos Nat.one_pos) r1 hr1_deg
        refine ⟨g1 + g2, Submodule.add_mem _ hg1 hg2, ?_⟩
        have hcomb : f - (g1 + g2) = (f - (g1 + r1)) + (r1 - g2) := by ring
        rw [hcomb]
        exact Ideal.add_mem _ hdiff1 hdiff2

private noncomputable def henselSeq {K : Type*} [Field K] {M : ℕ}
    (q : Fin M → MvPolynomial (Fin M) K) (p : Fin M → K)
    (Jinv : Matrix (Fin M) (Fin M) K) : ℕ → Fin M → K
  | 0 => p
  | N + 1 =>
      let yN : Fin M → PowerSeries K := fun j =>
        PowerSeries.mk fun k =>
          if k = 0 then 0 else if _hk : k < N + 1 then henselSeq q p Jinv k j else 0
      let rhs : Fin M → K := fun r =>
        -(PowerSeries.coeff (N + 1)
          (MvPolynomial.aeval yN (degPart 2 (q r)) +
            PowerSeries.X * (PowerSeries.C (p r) + yN r) ^ 2))
      Jinv *ᵥ rhs
  termination_by N => N

private theorem henselSeq_zero {K : Type*} [Field K] {M : ℕ}
    (q : Fin M → MvPolynomial (Fin M) K) (p : Fin M → K)
    (Jinv : Matrix (Fin M) (Fin M) K) :
    henselSeq q p Jinv 0 = p := by
  simp [henselSeq]

private theorem henselSeq_succ {K : Type*} [Field K] {M : ℕ}
    (q : Fin M → MvPolynomial (Fin M) K) (p : Fin M → K)
    (Jinv : Matrix (Fin M) (Fin M) K) (N : ℕ) :
    henselSeq q p Jinv (N + 1) =
      let yN : Fin M → PowerSeries K := fun j =>
        PowerSeries.mk fun k =>
          if k = 0 then 0 else if k < N + 1 then henselSeq q p Jinv k j else 0
      Jinv *ᵥ fun r => -(PowerSeries.coeff (N + 1)
        (MvPolynomial.aeval yN (degPart 2 (q r)) +
          PowerSeries.X * (PowerSeries.C (p r) + yN r) ^ 2)) := by
  conv_lhs => unfold henselSeq
  rfl

private noncomputable def henselY {K : Type*} [Field K] {M : ℕ}
    (q : Fin M → MvPolynomial (Fin M) K) (p : Fin M → K)
    (Jinv : Matrix (Fin M) (Fin M) K) (j : Fin M) : PowerSeries K :=
  PowerSeries.mk fun k => if k = 0 then 0 else henselSeq q p Jinv k j

private theorem powerSeries_coeff_congr_of_le {K : Type*} [CommRing K]
    {f g : PowerSeries K} {N : ℕ}
    (h : ∀ k ≤ N, PowerSeries.coeff k f = PowerSeries.coeff k g) :
    PowerSeries.coeff N (f ^ 2) = PowerSeries.coeff N (g ^ 2) := by
  simp only [sq, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl ?_
  rintro ⟨a, b⟩ hab
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
  rw [h a (by omega), h b (by omega)]

private theorem powerSeries_deg2_aeval_congr_of_le {K : Type*} [Field K] {M : ℕ}
    (Q : MvPolynomial (Fin M) K) (y₁ y₂ : Fin M → PowerSeries K) {N : ℕ}
    (h0₁ : ∀ j, PowerSeries.coeff 0 (y₁ j) = 0)
    (h0₂ : ∀ j, PowerSeries.coeff 0 (y₂ j) = 0)
    (hle : ∀ j, ∀ k ≤ N, PowerSeries.coeff k (y₁ j) = PowerSeries.coeff k (y₂ j)) :
    PowerSeries.coeff (N + 1) (MvPolynomial.aeval y₁ (degPart 2 Q)) =
      PowerSeries.coeff (N + 1) (MvPolynomial.aeval y₂ (degPart 2 Q)) := by
  unfold degPart
  rw [map_sum (MvPolynomial.aeval y₁), map_sum (MvPolynomial.aeval y₂),
    map_sum (PowerSeries.coeff (N + 1)), map_sum (PowerSeries.coeff (N + 1))]
  refine Finset.sum_congr rfl fun e _ => ?_
  obtain ⟨i, j, hij⟩ := finsupp_card_two_eq_add e.2
  have hm : (MvPolynomial.monomial e.1 (1 : K)) = MvPolynomial.X i * MvPolynomial.X j := by
    rw [hij, ← one_mul (1 : K), ← MvPolynomial.monomial_mul_monomial,
      ← MvPolynomial.X_pow_eq_monomial, pow_one, ← MvPolynomial.X_pow_eq_monomial, pow_one]
  have hpow₁ : ∀ f : Fin M → PowerSeries K,
      (MvPolynomial.aeval f (MvPolynomial.monomial e.1 (Q.coeff e.1))) =
        algebraMap K (PowerSeries K) (Q.coeff e.1) * (f i * f j) := fun f => by
    have hme : MvPolynomial.monomial e.1 (Q.coeff e.1) =
        MvPolynomial.C (Q.coeff e.1) * (MvPolynomial.X i * MvPolynomial.X j) := by
      rw [← hm, MvPolynomial.C_mul_monomial, mul_one]
    rw [hme, map_mul, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  rw [hpow₁ y₁, hpow₁ y₂]
  change PowerSeries.coeff (N + 1) (PowerSeries.C (Q.coeff e.1) * (y₁ i * y₁ j)) =
    PowerSeries.coeff (N + 1) (PowerSeries.C (Q.coeff e.1) * (y₂ i * y₂ j))
  simp only [PowerSeries.coeff_C_mul]
  congr 1
  simp only [PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl ?_
  rintro ⟨a, b⟩ hab
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
  rcases Nat.eq_zero_or_pos a with ha0 | hapos
  · rw [ha0, h0₁ i, h0₂ i, zero_mul, zero_mul]
  · rcases Nat.eq_zero_or_pos b with hb0 | hbpos
    · rw [hb0, h0₁ j, h0₂ j, mul_zero, mul_zero]
    · rw [hle i a (by omega), hle j b (by omega)]

private noncomputable def henselLift {K : Type*} [Field K] {M : ℕ}
    (q : Fin M → MvPolynomial (Fin M) K) (p : Fin M → K)
    (Jinv : Matrix (Fin M) (Fin M) K) (r : Fin M) : LaurentSeries K :=
  HahnSeries.ofPowerSeries ℤ K (PowerSeries.C (p r) + henselY q p Jinv r)

private theorem henselLift_coeff_zero {K : Type*} [Field K] {M : ℕ}
    (q : Fin M → MvPolynomial (Fin M) K) (p : Fin M → K)
    (Jinv : Matrix (Fin M) (Fin M) K) (r : Fin M) :
    (henselLift q p Jinv r).coeff 0 = p r := by
  change (HahnSeries.ofPowerSeries ℤ K
    (PowerSeries.C (p r) + henselY q p Jinv r)).coeff ((0 : ℕ) : ℤ) = p r
  rw [HahnSeries.ofPowerSeries_apply_coeff]
  simp [henselY]

private theorem henselLift_eval_liftedQ {K : Type*} [Field K] {M : ℕ}
    {q : Fin M → MvPolynomial (Fin M) K} (hq : ∀ r : Fin M, (q r).totalDegree ≤ 2)
    (p : Fin M → K) (hp : ∀ r : Fin M, MvPolynomial.eval p (q r) = 0)
    (hJ : (Matrix.of (fun r j : Fin M => MvPolynomial.eval p (MvPolynomial.pderiv j (q r)))).det ≠ 0) :
    let J := Matrix.of (fun r j : Fin M => MvPolynomial.eval p (MvPolynomial.pderiv j (q r)))
    ∀ r : Fin M, MvPolynomial.eval (henselLift q p J⁻¹) (liftedQ q r) = 0 := by
  intro J r
  let z : Fin M → PowerSeries K := fun j => PowerSeries.C (p j) + henselY q p J⁻¹ j
  have hps_zero :
      MvPolynomial.aeval z (q r) + PowerSeries.X * z r ^ 2 = 0 := by
    rw [show z = fun j => algebraMap K (PowerSeries K) (p j) + henselY q p J⁻¹ j from rfl]
    rw [aeval_deg2_taylor (hq r) p (henselY q p J⁻¹), hp r, map_zero, zero_add]
    ext n
    rw [map_zero]
    cases n with
    | zero =>
        simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_add, map_sum, map_mul,
          PowerSeries.constantCoeff_X, zero_mul, add_zero]
        have hy0 : ∀ j : Fin M, PowerSeries.constantCoeff (henselY q p J⁻¹ j) = 0 := fun j => by
          rw [← PowerSeries.coeff_zero_eq_constantCoeff]
          simp [henselY]
        have hs1 : (∑ j : Fin M, PowerSeries.constantCoeff
            (algebraMap K (PowerSeries K)
              (MvPolynomial.eval p (MvPolynomial.pderiv j (q r)))) *
            PowerSeries.constantCoeff (henselY q p J⁻¹ j)) = 0 :=
          Finset.sum_eq_zero fun j _ => by simp [hy0 j]
        have hs2 : PowerSeries.constantCoeff
            (MvPolynomial.aeval (henselY q p J⁻¹) (degPart 2 (q r))) = 0 := by
          unfold degPart
          rw [map_sum, map_sum]
          refine Finset.sum_eq_zero fun e _ => ?_
          obtain ⟨i, j, hij⟩ := finsupp_card_two_eq_add e.2
          have hm : (MvPolynomial.monomial e.1 (1 : K)) = MvPolynomial.X i * MvPolynomial.X j := by
            rw [hij, ← one_mul (1 : K), ← MvPolynomial.monomial_mul_monomial,
              ← MvPolynomial.X_pow_eq_monomial, pow_one, ← MvPolynomial.X_pow_eq_monomial, pow_one]
          have hme : MvPolynomial.monomial e.1 ((q r).coeff e.1) =
              MvPolynomial.C ((q r).coeff e.1) * (MvPolynomial.X i * MvPolynomial.X j) := by
            rw [← hm, MvPolynomial.C_mul_monomial, mul_one]
          rw [hme, map_mul, map_mul, map_mul,
            MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
          simp [hy0 i, hy0 j]
        rw [hs1, hs2, zero_add]
    | succ N =>
        let yN : Fin M → PowerSeries K := fun j =>
          PowerSeries.mk fun k =>
            if k = 0 then 0 else if k < N + 1 then henselSeq q p J⁻¹ k j else 0
        have hyN_eq : ∀ j : Fin M, ∀ k ≤ N,
            PowerSeries.coeff k (henselY q p J⁻¹ j) = PowerSeries.coeff k (yN j) := fun j k hk => by
          simp only [henselY, yN, PowerSeries.coeff_mk]
          split_ifs with h0 hlt
          · rfl
          · rfl
          · omega
        have hy0_full : ∀ j, PowerSeries.coeff 0 (henselY q p J⁻¹ j) = 0 := fun j => by
          simp [henselY]
        have hy0_N : ∀ j, PowerSeries.coeff 0 (yN j) = 0 := fun j => by
          simp [yN]
        have hlin : PowerSeries.coeff (N + 1)
            (∑ j : Fin M, algebraMap K (PowerSeries K)
              (MvPolynomial.eval p (MvPolynomial.pderiv j (q r))) * henselY q p J⁻¹ j) =
            (J *ᵥ henselSeq q p J⁻¹ (N + 1)) r := by
          rw [map_sum]
          change ∑ j : Fin M, PowerSeries.coeff (N + 1)
              (PowerSeries.C (J r j) * henselY q p J⁻¹ j) = _
          simp only [PowerSeries.coeff_C_mul, henselY, PowerSeries.coeff_mk,
            Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          rfl
        have hJunit : IsUnit J.det := IsUnit.mk0 J.det hJ
        have hmul_inv : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv J hJunit
        have hsolve : (J *ᵥ henselSeq q p J⁻¹ (N + 1)) r =
            -(PowerSeries.coeff (N + 1)
              (MvPolynomial.aeval yN (degPart 2 (q r)) +
                PowerSeries.X * (PowerSeries.C (p r) + yN r) ^ 2)) := by
          rw [henselSeq_succ]
          have hmv : J *ᵥ (J⁻¹ *ᵥ fun r' => -(PowerSeries.coeff (N + 1)
              (MvPolynomial.aeval yN (degPart 2 (q r')) +
                PowerSeries.X * (PowerSeries.C (p r') + yN r') ^ 2))) =
              (J * J⁻¹) *ᵥ fun r' => -(PowerSeries.coeff (N + 1)
                (MvPolynomial.aeval yN (degPart 2 (q r')) +
                  PowerSeries.X * (PowerSeries.C (p r') + yN r') ^ 2)) := by
            rw [Matrix.mulVec_mulVec]
          rw [hmv, hmul_inv, Matrix.one_mulVec]
        have hq2_eq :
            PowerSeries.coeff (N + 1) (MvPolynomial.aeval (henselY q p J⁻¹) (degPart 2 (q r))) =
              PowerSeries.coeff (N + 1) (MvPolynomial.aeval yN (degPart 2 (q r))) :=
          powerSeries_deg2_aeval_congr_of_le (q r) _ yN hy0_full hy0_N hyN_eq
        have hx_eq :
            PowerSeries.coeff (N + 1)
                (PowerSeries.X * (algebraMap K (PowerSeries K) (p r) + henselY q p J⁻¹ r) ^ 2) =
              PowerSeries.coeff (N + 1)
                (PowerSeries.X * (PowerSeries.C (p r) + yN r) ^ 2) := by
          rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
          refine powerSeries_coeff_congr_of_le fun k hk => ?_
          change PowerSeries.coeff k (PowerSeries.C (p r) + henselY q p J⁻¹ r) =
            PowerSeries.coeff k (PowerSeries.C (p r) + yN r)
          simp only [map_add, PowerSeries.coeff_C, hyN_eq r k hk]
        simp only [map_add, add_assoc]
        rw [hlin, hsolve, hq2_eq, hx_eq, map_add]
        ring
  have hofPS : MvPolynomial.eval (henselLift q p J⁻¹) (liftedQ q r) =
      HahnSeries.ofPowerSeries ℤ K (MvPolynomial.aeval z (q r) + PowerSeries.X * z r ^ 2) := by
    unfold liftedQ
    have heval_map : MvPolynomial.eval (henselLift q p J⁻¹) (MvPolynomial.map HahnSeries.C (q r)) =
        HahnSeries.ofPowerSeries ℤ K (MvPolynomial.aeval z (q r)) := by
      have hhc : (HahnSeries.C : K →+* LaurentSeries K) =
          (HahnSeries.ofPowerSeries ℤ K).comp (algebraMap K (PowerSeries K)) := by
        ext c
        simp [HahnSeries.ofPowerSeries_C]
      rw [hhc, MvPolynomial.eval_map, MvPolynomial.aeval_def]
      exact (MvPolynomial.hom_eval₂ (q r) (algebraMap K (PowerSeries K))
        (HahnSeries.ofPowerSeries ℤ K) z).symm
    rw [MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_pow, MvPolynomial.eval_X, heval_map, map_add, map_mul, map_pow,
      HahnSeries.ofPowerSeries_X]
    rfl
  rw [hofPS, hps_zero, map_zero]

/-- **Strassen–Bézout Simple-Zeros Bound (`simpleZeros_card_le_two_pow`):**
Over any field `K`, any system of `M` polynomials `q : Fin M → MvPolynomial (Fin M) K` of
total degree `≤ 2` has at most `2 ^ M` isolated simple common zeros in `Fin M → K`. -/
theorem simpleZeros_card_le_two_pow {K : Type*} [Field K] {M : ℕ}
    (q : Fin M → MvPolynomial (Fin M) K)
    (hq_deg : ∀ r : Fin M, (q r).totalDegree ≤ 2)
    (S : Finset (Fin M → K))
    (hS_zero : ∀ p ∈ S, ∀ r : Fin M, MvPolynomial.eval p (q r) = 0)
    (hS_jac : ∀ p ∈ S,
      (Matrix.of (fun r j : Fin M => MvPolynomial.eval p (MvPolynomial.pderiv j (q r)))).det ≠ 0) :
    S.card ≤ 2 ^ M := by
  rcases Nat.eq_zero_or_pos M with rfl | hMpos
  · have hsub : S.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun p _ p' _ => ?_
      ext i
      exact i.elim0
    simpa using hsub
  classical
  let jacMat : (Fin M → K) → Matrix (Fin M) (Fin M) K := fun p =>
    Matrix.of fun r j : Fin M => MvPolynomial.eval p (MvPolynomial.pderiv j (q r))
  let lift : S → (Fin M → LaurentSeries K) := fun p =>
    henselLift q p.1 (jacMat p.1)⁻¹
  let Φ : MvPolynomial (Fin M) (LaurentSeries K) →ₗ[LaurentSeries K] (S → LaurentSeries K) :=
    { toFun := fun f p => MvPolynomial.eval (lift p) f
      map_add' := fun f g => funext fun p => MvPolynomial.eval_add
      map_smul' := fun c f => funext fun p => by
        simp [Algebra.smul_def] }
  have hker : ∀ h ∈ liftedQIdeal q, Φ h = 0 := by
    intro h hh
    induction hh using Submodule.span_induction with
    | mem x hx =>
        rcases hx with ⟨r, rfl⟩
        funext p
        exact henselLift_eval_liftedQ hq_deg p.1 (hS_zero p.1 p.2) (hS_jac p.1 p.2) r
    | zero => simp
    | add _ _ _ _ ih1 ih2 => simp [map_add, ih1, ih2]
    | smul a _ _ ih =>
        rw [smul_eq_mul]
        funext p
        have hp := congrFun ih p
        simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hp ⊢
        rw [MvPolynomial.eval_mul, hp, mul_zero]
  let sep : S → S → Fin M := fun p p' =>
    if h : p = p' then ⟨0, hMpos⟩
    else Classical.choose (Function.ne_iff.mp (Subtype.coe_ne_coe.mpr h))
  have hsep : ∀ p p' : S, p ≠ p' → p.1 (sep p p') ≠ p'.1 (sep p p') := by
    intro p p' hne
    have hs : sep p p' = Classical.choose (Function.ne_iff.mp (Subtype.coe_ne_coe.mpr hne)) := by
      simp [sep, hne]
    rw [hs]
    exact Classical.choose_spec (Function.ne_iff.mp (Subtype.coe_ne_coe.mpr hne))
  let lagrange : S → MvPolynomial (Fin M) (LaurentSeries K) := fun p =>
    ∏ p' ∈ Finset.univ.erase p,
      MvPolynomial.C ((lift p (sep p p') - lift p' (sep p p'))⁻¹) *
        (MvPolynomial.X (sep p p') - MvPolynomial.C (lift p' (sep p p')))
  have hΦ_lag : ∀ p : S, Φ (lagrange p) = Pi.single p (1 : LaurentSeries K) := by
    intro p
    funext p0
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, lagrange, MvPolynomial.eval_prod,
      MvPolynomial.eval_mul, MvPolynomial.eval_sub, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Pi.single_apply]
    by_cases hp0 : p0 = p
    · subst hp0
      simp only [↓reduceIte]
      refine Finset.prod_eq_one fun p' hp' => ?_
      have hne : p0 ≠ p' := (Finset.ne_of_mem_erase hp').symm
      have hdiff0 : (lift p0 (sep p0 p') - lift p' (sep p0 p')).coeff 0 ≠ 0 := by
        rw [HahnSeries.coeff_sub]
        dsimp only [lift]
        rw [henselLift_coeff_zero, henselLift_coeff_zero, sub_ne_zero]
        exact hsep p0 p' hne
      have hneL : lift p0 (sep p0 p') - lift p' (sep p0 p') ≠ 0 := fun h => by
        apply hdiff0
        rw [h, HahnSeries.coeff_zero]
      exact inv_mul_cancel₀ hneL
    · simp only [hp0, ↓reduceIte]
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hp0, Finset.mem_univ p0⟩) ?_
      simp [sub_self]
  let sqSet : Finset (S → LaurentSeries K) :=
    (Finset.univ : Finset (SqFreeMon M)).image fun s => Φ (MvPolynomial.monomial s.1 1)
  have hspan_all : ∀ f : MvPolynomial (Fin M) (LaurentSeries K),
      Φ f ∈ Submodule.span (LaurentSeries K) (sqSet : Set (S → LaurentSeries K)) := by
    intro f
    obtain ⟨g, hg, hdiff⟩ := poly_reduce_sqFree hq_deg f.totalDegree f le_rfl
    have hΦdiff : Φ f - Φ g = 0 := by
      rw [← map_sub]
      exact hker (f - g) hdiff
    have hΦeq : Φ f = Φ g := sub_eq_zero.mp hΦdiff
    rw [hΦeq]
    have hsub : Submodule.map Φ (sqFreeSubmodule K M) ≤
        Submodule.span (LaurentSeries K) (sqSet : Set (S → LaurentSeries K)) := by
      unfold sqFreeSubmodule
      rw [Submodule.map_span]
      refine Submodule.span_mono ?_
      rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩)
    exact hsub (Submodule.mem_map_of_mem hg)
  have hli : LinearIndependent (LaurentSeries K) (fun p : S => Pi.single p (1 : LaurentSeries K)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc p
    have hp := congrFun hc p
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Pi.zero_apply] using hp
  have hrange : Set.range (fun p : S => Pi.single p (1 : LaurentSeries K)) ≤
      Submodule.span (LaurentSeries K) (sqSet : Set (S → LaurentSeries K)) := by
    rintro _ ⟨p, rfl⟩
    dsimp only
    rw [← hΦ_lag p]
    exact hspan_all (lagrange p)
  have hcard_le := linearIndependent_le_span_aux'
    (fun p : S => Pi.single p (1 : LaurentSeries K)) hli (sqSet : Set (S → LaurentSeries K)) hrange
  have hcard_sq : Fintype.card (sqSet : Set (S → LaurentSeries K)) = sqSet.card :=
    Fintype.card_coe sqSet
  have hcard_S : Fintype.card S = S.card := Fintype.card_coe S
  rw [hcard_S, hcard_sq] at hcard_le
  refine hcard_le.trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_univ, card_sqFreeMon]

end BezoutBound

/-! ## Section 2: Circuit-to-Quadratic Fiber Elimination & Block Chain Rule -/

section CircuitElimination

private theorem pderiv_aeval {K : Type*} [CommRing K] {σ τ : Type*} [Fintype σ] [DecidableEq σ]
    (g : σ → MvPolynomial τ K) (P : MvPolynomial σ K) (i : τ) :
    MvPolynomial.pderiv i (MvPolynomial.aeval g P) =
      ∑ t : σ, MvPolynomial.aeval g (MvPolynomial.pderiv t P) * MvPolynomial.pderiv i (g t) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
      simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p s hp =>
      rw [map_mul, MvPolynomial.aeval_X, MvPolynomial.pderiv_mul, hp]
      simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply,
        apply_ite (MvPolynomial.aeval g), map_one, map_zero, map_add, map_mul,
        MvPolynomial.aeval_X, add_mul, Finset.sum_add_distrib]
      have hs : (∑ t : σ,
          MvPolynomial.aeval g p * (if s = t then (1 : MvPolynomial τ K) else 0) *
            MvPolynomial.pderiv i (g t)) =
          MvPolynomial.aeval g p * MvPolynomial.pderiv i (g s) := by
        rw [Finset.sum_eq_single s]
        · simp
        · intro t _ hne
          simp [hne.symm]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ s))
      have hcomm : (∑ t : σ,
          MvPolynomial.aeval g (MvPolynomial.pderiv t p) * g s * MvPolynomial.pderiv i (g t)) =
          (∑ t : σ,
            MvPolynomial.aeval g (MvPolynomial.pderiv t p) * MvPolynomial.pderiv i (g t)) * g s := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        ring
      rw [hs, hcomm]

private noncomputable def affStep {K : Type} [CommRing K] {n M : ℕ}
    (mulIdx : ℕ) (acc : List (K × (Fin n ⊕ Fin M → K))) (g : LinArithGate K n) :
    K × (Fin n ⊕ Fin M → K) :=
  match g with
  | .const c  => (c, 0)
  | .var i    => (0, Pi.single (Sum.inl i) 1)
  | .add u v  =>
      let a := acc.getD u (0, 0); let b := acc.getD v (0, 0)
      (a.1 + b.1, a.2 + b.2)
  | .sub u v  =>
      let a := acc.getD u (0, 0); let b := acc.getD v (0, 0)
      (a.1 - b.1, a.2 - b.2)
  | .smul c u =>
      let a := acc.getD u (0, 0)
      (c * a.1, c • a.2)
  | .mul _ _  =>
      let v : Fin n ⊕ Fin M → K :=
        if h : mulIdx < M then Pi.single (Sum.inr ⟨mulIdx, h⟩) 1 else 0
      (0, v)

private noncomputable def eval_affWiresAux {K : Type} [CommRing K] {n M : ℕ} :
    List (LinArithGate K n) → ℕ → List (K × (Fin n ⊕ Fin M → K)) →
      List (K × (Fin n ⊕ Fin M → K))
  | [], _, acc => acc
  | g :: gs, mulIdx, acc =>
      let nextMul := match g with | .mul _ _ => mulIdx + 1 | _ => mulIdx
      eval_affWiresAux gs nextMul (acc ++ [affStep mulIdx acc g])

private theorem eval_affWiresAux_length {K : Type} [CommRing K] {n M : ℕ}
    (gs : List (LinArithGate K n)) (mulIdx : ℕ) (acc : List (K × (Fin n ⊕ Fin M → K))) :
    (eval_affWiresAux gs mulIdx acc).length = acc.length + gs.length := by
  induction gs generalizing mulIdx acc with
  | nil => simp [eval_affWiresAux]
  | cons g gs ih =>
      unfold eval_affWiresAux
      dsimp only
      rw [ih, List.length_append, List.length_singleton, List.length_cons]
      omega

private theorem list_getD_append_left_aux {α : Type*} (xs ys : List α) (d : α) {u : ℕ}
    (hu : u < xs.length) : (xs ++ ys).getD u d = xs.getD u d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hu]

private theorem list_getD_snoc_self_aux {α : Type*} (xs : List α) (v d : α) :
    (xs ++ [v]).getD xs.length d = v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _)]
  simp

private theorem eval_affWiresAux_prefix {K : Type} [CommRing K] {n M : ℕ}
    (gs : List (LinArithGate K n)) (mulIdx : ℕ) (acc : List (K × (Fin n ⊕ Fin M → K)))
    {u : ℕ} (hu : u < acc.length) :
    (eval_affWiresAux gs mulIdx acc).getD u (0, 0) = acc.getD u (0, 0) := by
  induction gs generalizing mulIdx acc with
  | nil => rfl
  | cons g gs ih =>
      unfold eval_affWiresAux
      dsimp only
      have hlen : u < (acc ++ [affStep mulIdx acc g]).length := by
        simp only [List.length_append, List.length_singleton]
        omega
      rw [ih _ _ hlen, list_getD_append_left_aux _ _ _ hu]

private noncomputable def mulGateSpecsAux {K : Type} {n : ℕ} (idx : ℕ) :
    List (LinArithGate K n) → List (ℕ × ℕ × ℕ)
  | [] => []
  | .mul u v :: gs => (idx, u, v) :: mulGateSpecsAux (idx + 1) gs
  | _ :: gs => mulGateSpecsAux (idx + 1) gs

private theorem mulGateSpecsAux_length {K : Type} {n : ℕ} (idx : ℕ)
    (gs : List (LinArithGate K n)) :
    (mulGateSpecsAux idx gs).length = countMulGates gs := by
  induction gs generalizing idx with
  | nil => rfl
  | cons g gs ih =>
      cases g <;> simp [mulGateSpecsAux, countMulGates, LinArithGate.mulWeight, ih, Nat.add_comm]

private theorem mulGateSpecsAux_valid {K : Type} {n : ℕ} :
    ∀ (_idx0 idx : ℕ) (gs : List (LinArithGate K n)),
      linGatesValidFrom idx gs = true →
      ∀ spec ∈ mulGateSpecsAux idx gs,
        idx ≤ spec.1 ∧ spec.2.1 < spec.1 ∧ spec.2.2 < spec.1 := by
  intro _ idx gs hval spec hmem
  induction gs generalizing idx with
  | nil => simp [mulGateSpecsAux] at hmem
  | cons g gs ih =>
      simp only [linGatesValidFrom, Bool.and_eq_true] at hval
      cases g with
      | mul u v =>
          simp only [mulGateSpecsAux, List.mem_cons] at hmem
          rcases hmem with rfl | hmem'
          · have hv := hval.1
            simp only [LinArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
            exact ⟨le_rfl, hv.1, hv.2⟩
          · have hrec := ih (idx + 1) hval.2 hmem'
            omega
      | const _ | var _ | add _ _ | sub _ _ | smul _ _ =>
          simp only [mulGateSpecsAux] at hmem
          have hrec := ih (idx + 1) hval.2 hmem
          omega

private theorem mulGateSpecsAux_upper {K : Type} {n : ℕ} (idx : ℕ)
    (gs : List (LinArithGate K n)) :
    ∀ spec ∈ mulGateSpecsAux idx gs, spec.1 < idx + gs.length := by
  intro spec hmem
  induction gs generalizing idx with
  | nil => simp [mulGateSpecsAux] at hmem
  | cons g gs ih =>
      cases g with
      | mul u v =>
          simp only [mulGateSpecsAux, List.mem_cons] at hmem
          rcases hmem with rfl | hmem'
          · simp
          · have hrec := ih (idx + 1) hmem'
            simp only [List.length_cons]
            omega
      | const _ | var _ | add _ _ | sub _ _ | smul _ _ =>
          simp only [mulGateSpecsAux] at hmem
          have hrec := ih (idx + 1) hmem
          simp only [List.length_cons]
          omega

private noncomputable def evalAffineForm {K R : Type*} [CommRing K] [CommRing R] {n M : ℕ}
    (φ : K →+* R) (z : Fin n ⊕ Fin M → R) (w : K × (Fin n ⊕ Fin M → K)) : R :=
  φ w.1 + ∑ t : Fin n ⊕ Fin M, φ (w.2 t) * z t

private theorem evalAffineForm_add {K R : Type*} [CommRing K] [CommRing R] {n M : ℕ}
    (φ : K →+* R) (z : Fin n ⊕ Fin M → R) (a b : K × (Fin n ⊕ Fin M → K)) :
    evalAffineForm φ z (a.1 + b.1, a.2 + b.2) =
      evalAffineForm φ z a + evalAffineForm φ z b := by
  simp only [evalAffineForm, map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

private theorem evalAffineForm_sub {K R : Type*} [CommRing K] [CommRing R] {n M : ℕ}
    (φ : K →+* R) (z : Fin n ⊕ Fin M → R) (a b : K × (Fin n ⊕ Fin M → K)) :
    evalAffineForm φ z (a.1 - b.1, a.2 - b.2) =
      evalAffineForm φ z a - evalAffineForm φ z b := by
  simp only [evalAffineForm, map_sub, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  ring

private theorem evalAffineForm_smul {K R : Type*} [CommRing K] [CommRing R] {n M : ℕ}
    (φ : K →+* R) (z : Fin n ⊕ Fin M → R) (c : K) (a : K × (Fin n ⊕ Fin M → K)) :
    evalAffineForm φ z (c * a.1, c • a.2) = φ c * evalAffineForm φ z a := by
  simp only [evalAffineForm, map_mul, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

private theorem mulGateSpecsAux_cons_of_ne_mul {K : Type} {n : ℕ} (idx : ℕ)
    (g : LinArithGate K n) (hg : ∀ u v, g ≠ .mul u v) (gs : List (LinArithGate K n)) :
    mulGateSpecsAux idx (g :: gs) = mulGateSpecsAux (idx + 1) gs := by
  cases g with
  | mul u v => exact False.elim (hg u v rfl)
  | const _ | var _ | add _ _ | sub _ _ | smul _ _ => rfl

private theorem list_getElem_eq_of_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂)
    {j : ℕ} (h₁ : j < l₁.length) (h₂ : j < l₂.length) : l₁[j]'h₁ = l₂[j]'h₂ := by
  subst h
  rfl

private theorem evalLinWires_foldl_prefix_ext {K R : Type} [CommRing K] [CommRing R] {n : ℕ}
    (φ : K →+* R) (x : Fin n → R) (gs : List (LinArithGate K n)) (acc : List R) :
    ∃ ext : List R,
      gs.foldl (fun vals h => vals ++ [h.evalStep φ x vals]) acc = acc ++ ext := by
  induction gs generalizing acc with
  | nil => exact ⟨[], by simp⟩
  | cons h hs ihs =>
      obtain ⟨ext, hext⟩ := ihs (acc ++ [h.evalStep φ x acc])
      exact ⟨h.evalStep φ x acc :: ext, by simpa [List.append_assoc] using hext⟩

private theorem eval_affWiresAux_support_and_eval {K R : Type} [CommRing K] [CommRing R]
    {n M : ℕ} (φ : K →+* R) (x : Fin n → R) (W : Fin M → R) :
    ∀ (gs : List (LinArithGate K n)) (mulIdx : ℕ)
      (accAff : List (K × (Fin n ⊕ Fin M → K))) (accVal : List R),
      accAff.length = accVal.length →
      linGatesValidFrom accVal.length gs = true →
      (hmle : mulIdx + countMulGates gs ≤ M) →
      (∀ k < accVal.length,
        evalAffineForm φ (Sum.elim x W) (accAff.getD k (0, 0)) = accVal.getD k 0) →
      (∀ k < accVal.length, ∀ s : Fin M, mulIdx ≤ s.val →
        (accAff.getD k (0, 0)).2 (Sum.inr s) = 0) →
      (∀ (j : ℕ) (hj : j < (mulGateSpecsAux accVal.length gs).length),
        let spList := mulGateSpecsAux accVal.length gs
        let spec := spList[j]'hj
        (gs.foldl (fun vals g => vals ++ [g.evalStep φ x vals]) accVal).getD spec.1 0 =
          W ⟨mulIdx + j, by
            have := mulGateSpecsAux_length accVal.length gs
            omega⟩) →
      (∀ k < accVal.length + gs.length,
        evalAffineForm φ (Sum.elim x W)
          ((eval_affWiresAux gs mulIdx accAff).getD k (0, 0)) =
          (gs.foldl (fun vals g => vals ++ [g.evalStep φ x vals]) accVal).getD k 0) ∧
      (∀ k < accVal.length + gs.length, ∀ s : Fin M,
        mulIdx + countMulGates gs ≤ s.val →
        ((eval_affWiresAux gs mulIdx accAff).getD k (0, 0)).2 (Sum.inr s) = 0) ∧
      (∀ (j : ℕ) (hj : j < (mulGateSpecsAux accVal.length gs).length),
        let spList := mulGateSpecsAux accVal.length gs
        let spec := spList[j]'hj
        ∀ s : Fin M, mulIdx + j ≤ s.val →
          ((eval_affWiresAux gs mulIdx accAff).getD spec.2.1 (0, 0)).2 (Sum.inr s) = 0 ∧
          ((eval_affWiresAux gs mulIdx accAff).getD spec.2.2 (0, 0)).2 (Sum.inr s) = 0) := by
  intro gs
  induction gs with
  | nil =>
      intro mulIdx accAff accVal _ _ _ heval hsupp _
      refine ⟨heval, ?_, fun j hj => by simp [mulGateSpecsAux] at hj⟩
      intro k hk s hs
      dsimp only [eval_affWiresAux]
      dsimp only [countMulGates, Nat.add_zero] at hs
      exact hsupp k hk s hs
  | cons g gs ih =>
      intro mulIdx accAff accVal hlen hval hmle heval hsupp hmul
      simp only [linGatesValidFrom, Bool.and_eq_true] at hval
      let w : K × (Fin n ⊕ Fin M → K) := affStep mulIdx accAff g
      let nextMul := match g with | .mul _ _ => mulIdx + 1 | _ => mulIdx
      let stepVal : R := g.evalStep φ x accVal
      have hlen1 : (accAff ++ [w]).length = (accVal ++ [stepVal]).length := by
        simp [hlen]
      have hval1 : linGatesValidFrom (accVal ++ [stepVal]).length gs = true := by
        simpa [List.length_append, List.length_singleton] using hval.2
      have hmle1 : nextMul + countMulGates gs ≤ M := by
        cases g <;> dsimp only [nextMul] <;>
          simp only [countMulGates, LinArithGate.mulWeight] at hmle ⊢ <;> omega
      have heval_w : evalAffineForm φ (Sum.elim x W) w = stepVal := by
        cases g with
        | const c =>
            simp [w, affStep, stepVal, LinArithGate.evalStep, evalAffineForm]
        | var i =>
            simp only [w, affStep, stepVal, LinArithGate.evalStep, evalAffineForm,
              map_zero, zero_add]
            rw [Finset.sum_eq_single (Sum.inl i)]
            · simp
            · intro t _ hne; simp [Pi.single_eq_of_ne hne]
            · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
        | add u v =>
            have hv := hval.1
            simp only [LinArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
            simp only [w, affStep, stepVal, LinArithGate.evalStep, evalAffineForm_add]
            rw [heval u hv.1, heval v hv.2]
        | sub u v =>
            have hv := hval.1
            simp only [LinArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
            simp only [w, affStep, stepVal, LinArithGate.evalStep, evalAffineForm_sub]
            rw [heval u hv.1, heval v hv.2]
        | smul c u =>
            have hv := hval.1
            simp only [LinArithGate.valid, decide_eq_true_eq] at hv
            simp only [w, affStep, stepVal, LinArithGate.evalStep, evalAffineForm_smul]
            rw [heval u hv]
        | mul u v =>
            have hlt : mulIdx < M := by
              simp only [countMulGates, LinArithGate.mulWeight] at hmle
              omega
            have hmul0 := hmul 0 (by simp [mulGateSpecsAux])
            simp only [mulGateSpecsAux, List.getElem_cons_zero, Nat.add_zero] at hmul0
            have hprefix :
                ((LinArithGate.mul u v :: gs).foldl (fun vals h => vals ++ [h.evalStep φ x vals])
                    accVal).getD accVal.length 0 = stepVal := by
              rw [List.foldl_cons]
              obtain ⟨ext, hext⟩ := evalLinWires_foldl_prefix_ext φ x gs (accVal ++ [stepVal])
              rw [hext, list_getD_append_left_aux _ _ _ (by simp)]
              exact list_getD_snoc_self_aux accVal stepVal 0
            have hw_eq : evalAffineForm φ (Sum.elim x W) w = W ⟨mulIdx, hlt⟩ := by
              simp only [w, affStep, hlt, ↓reduceDIte, evalAffineForm, map_zero, zero_add]
              rw [Finset.sum_eq_single (Sum.inr ⟨mulIdx, hlt⟩)]
              · simp
              · intro t _ hne; simp [Pi.single_eq_of_ne hne]
              · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
            rw [hw_eq, ← hmul0]
            exact hprefix
      have heval1 : ∀ k < (accVal ++ [stepVal]).length,
          evalAffineForm φ (Sum.elim x W) ((accAff ++ [w]).getD k (0, 0)) =
            (accVal ++ [stepVal]).getD k 0 := by
        intro k hk
        simp only [List.length_append, List.length_singleton] at hk
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
        · rw [list_getD_append_left_aux _ _ _ (by omega),
            list_getD_append_left_aux _ _ _ hlt, heval k hlt]
        · rw [← hlen, list_getD_snoc_self_aux, hlen, list_getD_snoc_self_aux, heval_w]
      have hsupp_w : ∀ s : Fin M, nextMul ≤ s.val → w.2 (Sum.inr s) = 0 := by
        intro s hs
        cases g with
        | const _ => simp [w, affStep]
        | var _ => simp [w, affStep]
        | add u v =>
            have hv := hval.1
            simp only [LinArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
            simp only [w, affStep, Pi.add_apply, hsupp u hv.1 s hs, hsupp v hv.2 s hs, add_zero]
        | sub u v =>
            have hv := hval.1
            simp only [LinArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
            simp only [w, affStep, Pi.sub_apply, hsupp u hv.1 s hs, hsupp v hv.2 s hs, sub_zero]
        | smul c u =>
            have hv := hval.1
            simp only [LinArithGate.valid, decide_eq_true_eq] at hv
            simp only [w, affStep, Pi.smul_apply, smul_eq_mul, hsupp u hv s hs, mul_zero]
        | mul _ _ =>
            have hs_ne : mulIdx ≠ s.val := by
              dsimp only [nextMul] at hs
              omega
            dsimp only [w, affStep]
            split_ifs with hlt
            · rw [Pi.single_eq_of_ne]
              intro heq
              apply hs_ne
              exact congrArg Fin.val (Sum.inr.inj heq).symm
            · rfl
      have hsupp1 : ∀ k < (accVal ++ [stepVal]).length, ∀ s : Fin M, nextMul ≤ s.val →
          ((accAff ++ [w]).getD k (0, 0)).2 (Sum.inr s) = 0 := by
        intro k hk s hs
        have hmul_le : mulIdx ≤ nextMul := by
          cases g <;> dsimp only [nextMul] <;> omega
        simp only [List.length_append, List.length_singleton] at hk
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
        · rw [list_getD_append_left_aux _ _ _ (by omega)]
          exact hsupp k hlt s (le_trans hmul_le hs)
        · rw [← hlen, list_getD_snoc_self_aux]
          exact hsupp_w s hs
      have hmul1 : ∀ (j : ℕ) (hj : j < (mulGateSpecsAux (accVal ++ [stepVal]).length gs).length),
          let spList := mulGateSpecsAux (accVal ++ [stepVal]).length gs
          let spec := spList[j]'hj
          (gs.foldl (fun vals h => vals ++ [h.evalStep φ x vals]) (accVal ++ [stepVal])).getD
              spec.1 0 =
            W ⟨nextMul + j, by
              have := mulGateSpecsAux_length (accVal ++ [stepVal]).length gs
              omega⟩ := by
        intro j hj
        have hlen_next : (accVal ++ [stepVal]).length = accVal.length + 1 := by simp
        by_cases hmul_g : ∃ u v, g = LinArithGate.mul u v
        · rcases hmul_g with ⟨u, v, rfl⟩
          have hj' : j + 1 < (mulGateSpecsAux accVal.length (LinArithGate.mul u v :: gs)).length := by
            simp only [mulGateSpecsAux, List.length_cons, hlen_next] at hj ⊢
            omega
          have hrec := hmul (j + 1) hj'
          simp only [mulGateSpecsAux, List.getElem_cons_succ, hlen_next] at hrec ⊢
          rw [List.foldl_cons] at hrec
          have hfin : (⟨nextMul + j, by
              have := mulGateSpecsAux_length (accVal ++ [stepVal]).length gs
              omega⟩ : Fin M) = ⟨mulIdx + (j + 1), by
              have := mulGateSpecsAux_length accVal.length (LinArithGate.mul u v :: gs)
              omega⟩ := Fin.ext (by simp only [nextMul]; omega)
          rw [hfin]
          exact hrec
        · have hne : ∀ u v, g ≠ LinArithGate.mul u v := fun u v h => hmul_g ⟨u, v, h⟩
          have hnm : nextMul = mulIdx := by
            cases g with
            | mul u v => exact False.elim (hne u v rfl)
            | const _ | var _ | add _ _ | sub _ _ | smul _ _ => rfl
          have hsp_eq : mulGateSpecsAux accVal.length (g :: gs) =
              mulGateSpecsAux (accVal ++ [stepVal]).length gs := by
            rw [hlen_next]
            exact mulGateSpecsAux_cons_of_ne_mul accVal.length g hne gs
          have hj' : j < (mulGateSpecsAux accVal.length (g :: gs)).length := by
            rw [hsp_eq]
            exact hj
          have hrec := hmul j hj'
          dsimp only at hrec ⊢
          rw [list_getElem_eq_of_eq hsp_eq hj' hj] at hrec
          rw [List.foldl_cons] at hrec
          have hfin : (⟨nextMul + j, by
              have := mulGateSpecsAux_length (accVal ++ [stepVal]).length gs
              omega⟩ : Fin M) = ⟨mulIdx + j, by
              have := mulGateSpecsAux_length accVal.length (g :: gs)
              omega⟩ := Fin.ext (by simp [hnm])
          rw [hfin]
          exact hrec
      obtain ⟨ih1, ih2, ih3⟩ :=
        ih nextMul (accAff ++ [w]) (accVal ++ [stepVal]) hlen1 hval1 hmle1 heval1 hsupp1 hmul1
      refine ⟨?_, ?_, ?_⟩
      · intro k hk
        dsimp only [eval_affWiresAux]
        rw [List.foldl_cons]
        exact ih1 k (by simp only [List.length_append, List.length_cons] at hk ⊢; omega)
      · intro k hk s hs
        have hcm : countMulGates (g :: gs) =
            (match g with | .mul _ _ => 1 | _ => 0) + countMulGates gs := by
          cases g <;> rfl
        have hnm : mulIdx + countMulGates (g :: gs) = nextMul + countMulGates gs := by
          cases g <;> dsimp only [nextMul] <;> simp only [hcm] <;> omega
        rw [hnm] at hs
        dsimp only [eval_affWiresAux]
        exact ih2 k (by simp only [List.length_append, List.length_cons] at hk ⊢; omega) s hs
      · intro j hj
        have hlen_next : (accVal ++ [stepVal]).length = accVal.length + 1 := by simp
        by_cases hmul_g : ∃ u v, g = LinArithGate.mul u v
        · rcases hmul_g with ⟨u, v, rfl⟩
          cases j with
          | zero =>
              simp only [mulGateSpecsAux, List.getElem_cons_zero, Nat.add_zero]
              intro s hs
              have hv := hval.1
              simp only [LinArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
              have hu_len : u < (accAff ++ [w]).length := by omega
              have hv_len : v < (accAff ++ [w]).length := by omega
              dsimp only [eval_affWiresAux]
              rw [eval_affWiresAux_prefix gs nextMul (accAff ++ [w]) hu_len,
                eval_affWiresAux_prefix gs nextMul (accAff ++ [w]) hv_len,
                list_getD_append_left_aux _ _ _ (by omega),
                list_getD_append_left_aux _ _ _ (by omega)]
              exact ⟨hsupp u hv.1 s hs, hsupp v hv.2 s hs⟩
          | succ j =>
              have hj' : j < (mulGateSpecsAux (accVal ++ [stepVal]).length gs).length := by
                simp only [mulGateSpecsAux, List.length_cons, hlen_next] at hj ⊢
                omega
              have hrec := ih3 j hj'
              simp only [mulGateSpecsAux, List.getElem_cons_succ, hlen_next] at hrec ⊢
              intro s hs
              dsimp only [eval_affWiresAux]
              exact hrec s (by dsimp only [nextMul]; omega)
        · have hne : ∀ u v, g ≠ LinArithGate.mul u v := fun u v h => hmul_g ⟨u, v, h⟩
          have hnm : nextMul = mulIdx := by
            cases g with
            | mul u v => exact False.elim (hne u v rfl)
            | const _ | var _ | add _ _ | sub _ _ | smul _ _ => rfl
          have hsp_eq : mulGateSpecsAux accVal.length (g :: gs) =
              mulGateSpecsAux (accVal ++ [stepVal]).length gs := by
            rw [hlen_next]
            exact mulGateSpecsAux_cons_of_ne_mul accVal.length g hne gs
          have hj' : j < (mulGateSpecsAux (accVal ++ [stepVal]).length gs).length := by
            rwa [← hsp_eq]
          have hrec := ih3 j hj'
          dsimp only at hrec ⊢
          rw [list_getElem_eq_of_eq hsp_eq hj hj']
          intro s hs
          dsimp only [eval_affWiresAux]
          exact hrec s (by rw [hnm]; exact hs)

private theorem surj_and_ker_dim_of_row_indep {K : Type*} [Field K] {n M : ℕ}
    (H : Matrix (Fin n) (Fin n ⊕ Fin M) K) (hli : LinearIndependent K H.row) :
    LinearMap.range H.mulVecLin = ⊤ ∧
      Module.finrank K (LinearMap.ker H.mulVecLin) = M := by
  have hrank : H.rank = n := by
    simpa [Fintype.card_fin] using hli.rank_matrix
  have hrange : LinearMap.range H.mulVecLin = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [← Matrix.rank, hrank, Module.finrank_pi, Fintype.card_fin]
  have hker : Module.finrank K (LinearMap.ker H.mulVecLin) = M := by
    have hdim := LinearMap.finrank_range_add_finrank_ker H.mulVecLin
    rw [hrange, finrank_top, Module.finrank_pi, Fintype.card_fin,
      Module.finrank_pi, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hdim
    omega
  exact ⟨hrange, hker⟩

private theorem list_getElem_cons_succ_eq {α : Type*} (x : α) (xs : List α) {i k : ℕ}
    (hi : i < (x :: xs).length) (hk : k < xs.length) (h : i = k + 1) :
    GetElem.getElem (x :: xs) i hi = xs[k]'hk := by
  subst h
  rfl

private theorem mulGateSpecsAux_getElem {K : Type} {n : ℕ} :
    ∀ (idx : ℕ) (gs : List (LinArithGate K n)) (spec : ℕ × ℕ × ℕ),
      spec ∈ mulGateSpecsAux idx gs →
      idx ≤ spec.1 ∧ ∃ hsp : spec.1 - idx < gs.length,
        gs[spec.1 - idx]'hsp = LinArithGate.mul spec.2.1 spec.2.2 := by
  intro idx gs
  induction gs generalizing idx with
  | nil => intro spec hmem; simp [mulGateSpecsAux] at hmem
  | cons g gs ih =>
      intro spec hmem
      cases g with
      | mul u v =>
          simp only [mulGateSpecsAux, List.mem_cons] at hmem
          rcases hmem with rfl | hmem'
          · refine ⟨le_rfl, ?_, by simp⟩
            dsimp only
            rw [Nat.sub_self, List.length_cons]
            exact Nat.zero_lt_succ _
          · obtain ⟨hle, hsp, hgs⟩ := ih (idx + 1) spec hmem'
            have hsp_eq : spec.1 - idx = (spec.1 - (idx + 1)) + 1 := by omega
            refine ⟨by omega, ?_, ?_⟩
            · rw [List.length_cons, hsp_eq]; omega
            · exact (list_getElem_cons_succ_eq _ gs _ hsp hsp_eq).trans hgs
      | const _ | var _ | add _ _ | sub _ _ | smul _ _ =>
          simp only [mulGateSpecsAux] at hmem
          obtain ⟨hle, hsp, hgs⟩ := ih (idx + 1) spec hmem
          have hsp_eq : spec.1 - idx = (spec.1 - (idx + 1)) + 1 := by omega
          refine ⟨by omega, ?_, ?_⟩
          · rw [List.length_cons, hsp_eq]; omega
          · exact (list_getElem_cons_succ_eq _ gs _ hsp hsp_eq).trans hgs

private theorem totalDegree_aeval_le_of_deg1 {K : Type*} [CommRing K] {σ τ : Type*}
    (param : σ → MvPolynomial τ K) (hdeg : ∀ t : σ, (param t).totalDegree ≤ 1)
    (P : MvPolynomial σ K) :
    (MvPolynomial.aeval param P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun e he => ?_
  have hsmul : MvPolynomial.monomial e (P.coeff e) =
      P.coeff e • MvPolynomial.monomial e (1 : K) := by
    simp [MvPolynomial.smul_monomial]
  rw [hsmul, map_smul, MvPolynomial.smul_eq_C_mul]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  have hmon : MvPolynomial.monomial e (1 : K) = ∏ t ∈ e.support, MvPolynomial.X t ^ e t := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul]
    rfl
  rw [hmon, map_prod]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ t ∈ e.support, (MvPolynomial.aeval param (MvPolynomial.X t ^ e t)).totalDegree
      ≤ ∑ t ∈ e.support, e t * (param t).totalDegree := by
        refine Finset.sum_le_sum fun t _ => ?_
        rw [map_pow, MvPolynomial.aeval_X]
        exact MvPolynomial.totalDegree_pow _ _
    _ ≤ ∑ t ∈ e.support, e t := by
        refine Finset.sum_le_sum fun t _ => ?_
        exact (Nat.mul_le_mul_left (e t) (hdeg t)).trans_eq (Nat.mul_one (e t))
    _ ≤ P.totalDegree := MvPolynomial.le_totalDegree he

/-- **Circuit-to-Quadratic Fiber Bound (`circuit_simple_fibers_le_two_pow_multCost`):**
Let `C : MultiOutLinArithDAG K n n` be a well-formed circuit over a field `K` with `M = C.multCost`
non-scalar `.mul` gates whose output polynomials `f = C.toMvPolyVec` satisfy `{1, f_0, ..., f_{n-1}}`
`K`-linearly independent. Then for any output target `b : Fin n → K`, any finite set `S` of
solutions `x` to `C.evalVec x = b` with invertible Jacobian `det (∂f_j/∂x_i)(x) ≠ 0` has
cardinality at most `2 ^ C.multCost`. -/
theorem circuit_simple_fibers_le_two_pow_multCost {K : Type} [Field K] {n : ℕ}
    (C : MultiOutLinArithDAG K n n) (hWF : C.WellFormed = true)
    (hIndep : ∀ (a₀ : K) (a : Fin n → K),
      MvPolynomial.C a₀ + ∑ j : Fin n, MvPolynomial.C (a j) * C.toMvPolyVec j = 0 →
      a₀ = 0 ∧ a = 0)
    (b : Fin n → K) (S : Finset (Fin n → K))
    (hS_eq : ∀ x ∈ S, C.evalVec x = b)
    (hS_jac : ∀ x ∈ S,
      (Matrix.of (fun j i : Fin n =>
        MvPolynomial.eval x (MvPolynomial.pderiv i (C.toMvPolyVec j)))).det ≠ 0) :
    S.card ≤ 2 ^ C.multCost := by
  classical
  have hWF' := hWF
  simp only [MultiOutLinArithDAG.WellFormed, Bool.and_eq_true, List.all_eq_true,
    List.mem_finRange, decide_eq_true_eq, true_implies] at hWF'
  let M : ℕ := C.multCost
  let affWires := eval_affWiresAux C.gates 0 ([] : List (K × (Fin n ⊕ Fin M → K)))
  let specs := mulGateSpecsAux 0 C.gates
  have hspecs_len : specs.length = M := mulGateSpecsAux_length 0 C.gates
  have hspecs_lt : ∀ r : Fin M, (specs[r.val]'(hspecs_len.symm ▸ r.isLt)).1 < C.gates.length := by
    intro r
    have hr : r.val < specs.length := hspecs_len.symm ▸ r.isLt
    have := mulGateSpecsAux_upper 0 C.gates _ (List.getElem_mem hr)
    simpa [specs] using this
  let W_poly : Fin M → MvPolynomial (Fin n) K := fun r =>
    let sp := specs[r.val]'(hspecs_len.symm ▸ r.isLt)
    (evalLinWires MvPolynomial.C MvPolynomial.X C.gates).getD sp.1 0
  have hmul_poly : ∀ (j : ℕ) (hj : j < specs.length),
      let spec := specs[j]'hj
      (evalLinWires MvPolynomial.C MvPolynomial.X C.gates).getD spec.1 0 =
        W_poly ⟨j, hspecs_len ▸ hj⟩ :=
    fun _ _ => rfl
  have hspec_all := eval_affWiresAux_support_and_eval MvPolynomial.C MvPolynomial.X W_poly
    C.gates 0 [] [] rfl hWF'.1 (by simp [M]; exact le_rfl)
    (fun _ hk => by simp at hk) (fun _ hk => by simp at hk) (fun j hj => by
      simpa [specs, evalLinWires] using hmul_poly j hj)
  have heval_poly : ∀ k < C.gates.length,
      evalAffineForm MvPolynomial.C (Sum.elim MvPolynomial.X W_poly) (affWires.getD k (0, 0)) =
        (evalLinWires MvPolynomial.C MvPolynomial.X C.gates).getD k 0 := by
    intro k hk
    simpa [affWires, evalLinWires] using hspec_all.1 k (by simpa using hk)
  have hspec_upper : ∀ (r : Fin M) (s : Fin M), r.val ≤ s.val →
      let sp := specs[r.val]'(hspecs_len.symm ▸ r.isLt)
      (affWires.getD sp.2.1 (0, 0)).2 (Sum.inr s) = 0 ∧
      (affWires.getD sp.2.2 (0, 0)).2 (Sum.inr s) = 0 := by
    intro r s hrs
    have hr : r.val < specs.length := hspecs_len.symm ▸ r.isLt
    simpa [affWires, specs] using hspec_all.2.2 r.val hr s (by simpa using hrs)
  let affToMvPoly : (K × (Fin n ⊕ Fin M → K)) → MvPolynomial (Fin n ⊕ Fin M) K := fun w =>
    MvPolynomial.C w.1 + ∑ t : Fin n ⊕ Fin M, MvPolynomial.C (w.2 t) * MvPolynomial.X t
  have haeval_aff : ∀ (w : K × (Fin n ⊕ Fin M → K))
      (z : Fin n ⊕ Fin M → MvPolynomial (Fin n) K),
      MvPolynomial.aeval z (affToMvPoly w) = evalAffineForm MvPolynomial.C z w := by
    intro w z
    simp [affToMvPoly, evalAffineForm, map_add, map_sum, map_mul, MvPolynomial.algebraMap_eq]
  let substW : MvPolynomial (Fin n ⊕ Fin M) K →ₐ[K] MvPolynomial (Fin n) K :=
    MvPolynomial.aeval (Sum.elim MvPolynomial.X W_poly)
  have hsubstW_aff : ∀ k < C.gates.length,
      substW (affToMvPoly (affWires.getD k (0, 0))) =
        (evalLinWires MvPolynomial.C MvPolynomial.X C.gates).getD k 0 := by
    intro k hk
    rw [← heval_poly k hk]
    exact haeval_aff _ _
  let Ltilde : Fin n → MvPolynomial (Fin n ⊕ Fin M) K := fun j =>
    affToMvPoly (affWires.getD (C.outputs j) (0, 0))
  have hsubstW_out : ∀ j : Fin n, substW (Ltilde j) = C.toMvPolyVec j := fun j => by
    simpa [Ltilde, MultiOutLinArithDAG.toMvPolyVec, MultiOutLinArithDAG.evalRingVec] using
      hsubstW_aff (C.outputs j) (hWF'.2 j)
  let Qtilde : Fin M → MvPolynomial (Fin n ⊕ Fin M) K := fun r =>
    let sp := specs[r.val]'(hspecs_len.symm ▸ r.isLt)
    MvPolynomial.X (Sum.inr r) -
      affToMvPoly (affWires.getD sp.2.1 (0, 0)) * affToMvPoly (affWires.getD sp.2.2 (0, 0))
  have hQtilde_deg : ∀ r : Fin M, (Qtilde r).totalDegree ≤ 2 := by
    intro r
    have hdeg1 : ∀ w : K × (Fin n ⊕ Fin M → K), (affToMvPoly w).totalDegree ≤ 1 := fun w => by
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
      refine MvPolynomial.totalDegree_finsetSum_le fun t _ => ?_
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (MvPolynomial.totalDegree_X t).le
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_X _).le.trans (by omega)
    · exact (MvPolynomial.totalDegree_mul _ _).trans (add_le_add (hdeg1 _) (hdeg1 _))
  have hsubstW_Q : ∀ r : Fin M, substW (Qtilde r) = 0 := by
    intro r
    have hr : r.val < specs.length := hspecs_len.symm ▸ r.isLt
    set spec := specs[r.val]'hr
    have hspec_valid := mulGateSpecsAux_valid 0 0 C.gates hWF'.1 spec (List.getElem_mem hr)
    have hspec_lt' : spec.1 < C.gates.length := hspecs_lt r
    have hu_lt : spec.2.1 < C.gates.length := hspec_valid.2.1.trans hspec_lt'
    have hv_lt : spec.2.2 < C.gates.length := hspec_valid.2.2.trans hspec_lt'
    have hgate : C.gates[spec.1]'hspec_lt' = LinArithGate.mul spec.2.1 spec.2.2 := by
      have hge := (mulGateSpecsAux_getElem 0 C.gates spec (List.getElem_mem hr)).2
      simpa using hge.2
    have hmul_eq : W_poly r =
        (evalLinWires MvPolynomial.C MvPolynomial.X C.gates).getD spec.2.1 0 *
          (evalLinWires MvPolynomial.C MvPolynomial.X C.gates).getD spec.2.2 0 := by
      dsimp only [W_poly]
      rw [evalLinWires_getD_eq_evalStep MvPolynomial.C MvPolynomial.X C.gates hspec_lt', hgate]
      simp only [LinArithGate.evalStep]
      have htake1 : (C.gates.take spec.1).length = spec.1 :=
        List.length_take_of_le (Nat.le_of_lt hspec_lt')
      have hsp1 : spec.2.1 < (C.gates.take spec.1).length := by omega
      have hsp2 : spec.2.2 < (C.gates.take spec.1).length := by omega
      have hsplit : C.gates = C.gates.take spec.1 ++ C.gates.drop spec.1 :=
        (List.take_append_drop spec.1 C.gates).symm
      conv_rhs =>
        rw [hsplit, evalLinWires_getD_append_left MvPolynomial.C MvPolynomial.X _ _ hsp1,
          evalLinWires_getD_append_left MvPolynomial.C MvPolynomial.X _ _ hsp2]
    simp only [Qtilde, map_sub, map_mul, substW, MvPolynomial.aeval_X, Sum.elim_inr]
    rw [hsubstW_aff spec.2.1 hu_lt, hsubstW_aff spec.2.2 hv_lt, ← hmul_eq, sub_self]
  let constOut : Fin n → K := fun j => (affWires.getD (C.outputs j) (0, 0)).1
  let H : Matrix (Fin n) (Fin n ⊕ Fin M) K := Matrix.of fun j t =>
    (affWires.getD (C.outputs j) (0, 0)).2 t
  have hli : LinearIndependent K H.row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hcomb : MvPolynomial.C (-(∑ j : Fin n, c j * constOut j)) +
        ∑ j : Fin n, MvPolynomial.C (c j) * C.toMvPolyVec j = 0 := by
      have h0 : ∑ j : Fin n, MvPolynomial.C (c j) * Ltilde j =
          MvPolynomial.C (∑ j : Fin n, c j * constOut j) := by
        simp only [Ltilde, affToMvPoly, mul_add, Finset.sum_add_distrib, ← MvPolynomial.C_mul,
          ← map_sum, Finset.mul_sum, ← mul_assoc]
        refine (congr_arg₂ (· + ·) rfl ?_).trans (add_zero _)
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun t _ => ?_
        rw [← Finset.sum_mul, ← map_sum]
        have hct : (∑ j : Fin n, c j * H j t) = 0 := by
          simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hc t
        have hzero : (∑ j : Fin n, c j * (affWires.getD (C.outputs j) (0, 0)).2 t) = 0 := hct
        rw [hzero, map_zero, zero_mul]
      have h1 := congrArg substW h0
      rw [map_sum] at h1
      simp_rw [map_mul, hsubstW_out] at h1
      simp only [substW, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq] at h1
      rw [h1, map_neg, neg_add_cancel]
    exact congrFun (hIndep _ _ hcomb).2
  obtain ⟨hrange, hker_dim⟩ := surj_and_ker_dim_of_row_indep H hli
  have hz0_ex : ∃ z0 : Fin n ⊕ Fin M → K, H *ᵥ z0 = b - constOut := by
    have hm : b - constOut ∈ LinearMap.range H.mulVecLin := hrange ▸ Submodule.mem_top
    exact LinearMap.mem_range.mp hm
  obtain ⟨z0, hz0⟩ := hz0_ex
  have hU_ex : ∀ j : Fin n, ∃ u : Fin n ⊕ Fin M → K, H *ᵥ u = Pi.single j 1 := fun j =>
    LinearMap.mem_range.mp (hrange ▸ Submodule.mem_top)
  choose Ucols hUcols using hU_ex
  let bK : Module.Basis (Fin M) K (LinearMap.ker H.mulVecLin) :=
    Module.finBasisOfFinrankEq K (LinearMap.ker H.mulVecLin) hker_dim
  let K_mat : Matrix (Fin n ⊕ Fin M) (Fin M) K := Matrix.of fun t r => (bK r : Fin n ⊕ Fin M → K) t
  let U_mat : Matrix (Fin n ⊕ Fin M) (Fin n) K := Matrix.of fun t j => Ucols j t
  let P_mat : Matrix (Fin n ⊕ Fin M) (Fin n ⊕ Fin M) K := Matrix.of fun t s =>
    match s with
    | Sum.inl j => U_mat t j
    | Sum.inr r => K_mat t r
  have hHK : H * K_mat = 0 := by
    ext j r
    have hmem : (bK r : Fin n ⊕ Fin M → K) ∈ LinearMap.ker H.mulVecLin := (bK r).2
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hmem
    have hj := congrFun hmem j
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, K_mat] using hj
  have hHU : H * U_mat = 1 := by
    ext j k
    have hj := congrFun (hUcols k) j
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, U_mat, Matrix.one_apply, Pi.single_apply,
      eq_comm] using hj
  have hP_inj : Function.Injective P_mat.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro st hst
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hst
    let s : Fin n → K := fun j => st (Sum.inl j)
    let t : Fin M → K := fun r => st (Sum.inr r)
    have hsplit : P_mat *ᵥ st = U_mat *ᵥ s + K_mat *ᵥ t := by
      ext a
      simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Fintype.sum_sum_type, P_mat,
        Matrix.of_apply, s, t]
    rw [hsplit] at hst
    have hHmul := congrArg (H *ᵥ ·) hst
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hHU, hHK,
      Matrix.one_mulVec, Matrix.zero_mulVec, add_zero, Matrix.mulVec_zero] at hHmul
    have hs0 : s = 0 := hHmul
    rw [hs0, Matrix.mulVec_zero, zero_add] at hst
    have ht0 : t = 0 := by
      have hlin : (∑ r : Fin M, t r • (bK r : Fin n ⊕ Fin M → K)) = 0 := by
        ext a
        have ha := congrFun hst a
        simpa [Matrix.mulVec, dotProduct, K_mat, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          mul_comm] using ha
      have hsub : (∑ r : Fin M, t r • bK r) = 0 := by
        apply Subtype.ext
        simpa [Submodule.coe_sum, Submodule.coe_smul_of_tower] using hlin
      exact funext (Fintype.linearIndependent_iff.mp bK.linearIndependent t hsub)
    ext x
    cases x with
    | inl j => exact congrFun hs0 j
    | inr r => exact congrFun ht0 r
  have hP_det : P_mat.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det P_mat).mp (Matrix.mulVec_injective_iff_isUnit.mp hP_inj)).ne_zero
  let param : (Fin n ⊕ Fin M) → MvPolynomial (Fin M) K := fun t =>
    MvPolynomial.C (z0 t) + ∑ r : Fin M, MvPolynomial.C (K_mat t r) * MvPolynomial.X r
  have hparam_deg : ∀ t : Fin n ⊕ Fin M, (param t).totalDegree ≤ 1 := fun t => by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    refine MvPolynomial.totalDegree_finsetSum_le fun r _ => ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_X r).le
  let q : Fin M → MvPolynomial (Fin M) K := fun r => MvPolynomial.aeval param (Qtilde r)
  have hq_deg : ∀ r : Fin M, (q r).totalDegree ≤ 2 := fun r =>
    (totalDegree_aeval_le_of_deg1 param hparam_deg (Qtilde r)).trans (hQtilde_deg r)
  let W_eval : (Fin n → K) → Fin M → K := fun x r => MvPolynomial.eval x (W_poly r)
  let z_x : (Fin n → K) → (Fin n ⊕ Fin M → K) := fun x => Sum.elim x (W_eval x)
  have heval_substW : ∀ (x : Fin n → K) (P : MvPolynomial (Fin n ⊕ Fin M) K),
      MvPolynomial.eval x (substW P) = MvPolynomial.eval (z_x x) P := fun x P => by
    have h := MvPolynomial.hom_eval₂ P (MvPolynomial.C : K →+* MvPolynomial (Fin n) K)
      (MvPolynomial.eval x) (Sum.elim MvPolynomial.X W_poly)
    have hcomp : (MvPolynomial.eval x).comp (MvPolynomial.C : K →+* MvPolynomial (Fin n) K) =
        RingHom.id K := by
      ext c; simp
    have hzx : (fun t => MvPolynomial.eval x (Sum.elim MvPolynomial.X W_poly t)) = z_x x := by
      ext t
      cases t <;> simp [z_x, W_eval]
    rw [hcomp, hzx] at h
    dsimp only [substW]
    rw [MvPolynomial.aeval_def, MvPolynomial.algebraMap_eq]
    exact h
  have hker_mem : ∀ x ∈ S, z_x x - z0 ∈ LinearMap.ker H.mulVecLin := by
    intro x hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, sub_eq_zero]
    ext j
    have hev_out : MvPolynomial.eval x (substW (Ltilde j)) = b j := by
      rw [hsubstW_out j, MultiOutLinArithDAG.eval_toMvPolyVec, hS_eq x hx]
    have hev_L : MvPolynomial.eval x (substW (Ltilde j)) =
        constOut j + (H *ᵥ z_x x) j := by
      rw [heval_substW]
      simp [Ltilde, affToMvPoly, constOut, H, Matrix.mulVec, dotProduct]
    rw [hev_L] at hev_out
    have hj0 := congrFun hz0 j
    simp only [Pi.sub_apply] at hj0
    rw [hj0]
    exact eq_sub_of_add_eq' hev_out
  let t_of : (Fin n → K) → (Fin M → K) := fun x =>
    if hx : x ∈ S then bK.repr ⟨z_x x - z0, hker_mem x hx⟩ else 0
  have ht_recover : ∀ x ∈ S, z0 + K_mat *ᵥ t_of x = z_x x := fun x hx => by
    have hlin : (∑ r : Fin M, t_of x r • (bK r : Fin n ⊕ Fin M → K)) = z_x x - z0 := by
      have hrep := bK.sum_repr ⟨z_x x - z0, hker_mem x hx⟩
      have hcoe := congrArg (LinearMap.ker H.mulVecLin).subtype hrep
      simp only [Submodule.coe_subtype, map_sum, map_smul] at hcoe
      simpa only [t_of, hx, ↓reduceDIte] using hcoe
    have hKmul : K_mat *ᵥ t_of x = z_x x - z0 := by
      ext a
      have ha := congrFun hlin a
      simpa [Matrix.mulVec, dotProduct, K_mat, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        mul_comm] using ha
    rw [hKmul]
    abel
  have ht_inj : Set.InjOn t_of (S : Set (Fin n → K)) := by
    intro x₁ hx₁ x₂ hx₂ heq
    have hz := congrArg (fun t => z0 + K_mat *ᵥ t) heq
    rw [ht_recover x₁ hx₁, ht_recover x₂ hx₂] at hz
    ext i
    exact congrFun hz (Sum.inl i)
  have heval_param : ∀ x ∈ S, ∀ P : MvPolynomial (Fin n ⊕ Fin M) K,
      MvPolynomial.eval (t_of x) (MvPolynomial.aeval param P) = MvPolynomial.eval (z_x x) P := by
    intro x hx P
    have h := MvPolynomial.hom_eval₂ P (MvPolynomial.C : K →+* MvPolynomial (Fin M) K)
      (MvPolynomial.eval (t_of x)) param
    have hcomp : (MvPolynomial.eval (t_of x)).comp (MvPolynomial.C : K →+* MvPolynomial (Fin M) K) =
        RingHom.id K := by
      ext c; simp
    have hrec : (fun a => MvPolynomial.eval (t_of x) (param a)) = z_x x := by
      ext a
      have ha := congrFun (ht_recover x hx) a
      simpa [param, Matrix.mulVec, dotProduct] using ha
    rw [hcomp, hrec] at h
    rw [MvPolynomial.aeval_def, MvPolynomial.algebraMap_eq]
    exact h
  have hq_zero : ∀ x ∈ S, ∀ r : Fin M, MvPolynomial.eval (t_of x) (q r) = 0 := by
    intro x hx r
    dsimp only [q]
    rw [heval_param x hx, ← heval_substW, hsubstW_Q r, map_zero]
  have hq_jac : ∀ x ∈ S,
      (Matrix.of (fun r s : Fin M =>
        MvPolynomial.eval (t_of x) (MvPolynomial.pderiv s (q r)))).det ≠ 0 := by
    intro x hx
    let z := z_x x
    let t := t_of x
    let A : Matrix (Fin n) (Fin n) K := Matrix.of fun j i =>
      MvPolynomial.eval z (MvPolynomial.pderiv (Sum.inl i) (Ltilde j))
    let B : Matrix (Fin n) (Fin M) K := Matrix.of fun j s =>
      MvPolynomial.eval z (MvPolynomial.pderiv (Sum.inr s) (Ltilde j))
    let C_Q : Matrix (Fin M) (Fin n) K := Matrix.of fun r i =>
      MvPolynomial.eval z (MvPolynomial.pderiv (Sum.inl i) (Qtilde r))
    let D_Q : Matrix (Fin M) (Fin M) K := Matrix.of fun r s =>
      MvPolynomial.eval z (MvPolynomial.pderiv (Sum.inr s) (Qtilde r))
    let J_tot : Matrix (Fin n ⊕ Fin M) (Fin n ⊕ Fin M) K := Matrix.fromBlocks A B C_Q D_Q
    let J_W : Matrix (Fin M) (Fin n) K := Matrix.of fun s i =>
      MvPolynomial.eval x (MvPolynomial.pderiv i (W_poly s))
    let R : Matrix (Fin n ⊕ Fin M) (Fin n ⊕ Fin M) K :=
      Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) K) 0 J_W (1 : Matrix (Fin M) (Fin M) K)
    let J_f : Matrix (Fin n) (Fin n) K := Matrix.of fun j i =>
      MvPolynomial.eval x (MvPolynomial.pderiv i (C.toMvPolyVec j))
    let J_q : Matrix (Fin M) (Fin M) K := Matrix.of fun r s =>
      MvPolynomial.eval t (MvPolynomial.pderiv s (q r))
    have hL_pderiv : ∀ j : Fin n, ∀ u : Fin n ⊕ Fin M,
        MvPolynomial.pderiv u (Ltilde j) = MvPolynomial.C (H j u) := fun j u => by
      simp only [Ltilde, affToMvPoly, H, Matrix.of_apply, map_add, MvPolynomial.pderiv_C,
        zero_add, map_sum, MvPolynomial.pderiv_C_mul]
      rw [Finset.sum_eq_single u]
      · simp
      · intro v _ hne; simp [Pi.single_eq_of_ne hne]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ u))
    have hpderiv_aff_zero : ∀ w : K × (Fin n ⊕ Fin M → K), ∀ s : Fin M,
        w.2 (Sum.inr s) = 0 → MvPolynomial.pderiv (Sum.inr s) (affToMvPoly w) = 0 := by
      intro w s hs
      simp only [affToMvPoly, map_add, MvPolynomial.pderiv_C, zero_add,
        map_sum, MvPolynomial.pderiv_C_mul]
      refine Finset.sum_eq_zero fun v _ => ?_
      by_cases hv : Sum.inr s = v
      · subst hv; simp [hs]
      · simp [Pi.single_eq_of_ne (Ne.symm hv)]
    have hDQ_unitri : ∀ r s : Fin M, r.val ≤ s.val → D_Q r s = if r = s then 1 else 0 := by
      intro r s hrs
      have hr : r.val < specs.length := hspecs_len.symm ▸ r.isLt
      have hu := (hspec_upper r s hrs).1
      have hv := (hspec_upper r s hrs).2
      have hpu := hpderiv_aff_zero _ s hu
      have hpv := hpderiv_aff_zero _ s hv
      simp only [D_Q, Matrix.of_apply, Qtilde, map_sub, MvPolynomial.pderiv_mul,
        hpu, hpv, zero_mul, mul_zero, add_zero, MvPolynomial.pderiv_X,
        Pi.single_apply]
      by_cases hrs_eq : r = s
      · subst hrs_eq; simp
      · simp [hrs_eq]
    have hDQ_det : D_Q.det = 1 := by
      have hlt : D_Q.IsLowerTriangular := fun r s hrs => by
        have h := hDQ_unitri r s (Nat.le_of_lt hrs)
        have hne : r ≠ s := Fin.ne_of_lt hrs
        simpa [hne] using h
      rw [Matrix.det_of_isLowerTriangular D_Q hlt]
      refine Finset.prod_eq_one fun r _ => ?_
      simpa using hDQ_unitri r r le_rfl
    have hR_det : R.det = 1 := by
      rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
    have htot_R : J_tot * R = Matrix.fromBlocks J_f B 0 D_Q := by
      dsimp only [J_tot, R]
      rw [Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_one, Matrix.mul_zero, zero_add]
      congr 1
      · ext j i
        have hc := congrArg (MvPolynomial.eval x)
          (pderiv_aeval (Sum.elim MvPolynomial.X W_poly) (Ltilde j) i)
        rw [hsubstW_out j] at hc
        simp only [map_sum, map_add, Fintype.sum_sum_type] at hc
        simp only [Matrix.add_apply, Matrix.mul_apply, J_f, Matrix.of_apply]
        rw [hc]
        congr 1
        · rw [Finset.sum_eq_single i]
          · rw [map_mul, show MvPolynomial.aeval (Sum.elim MvPolynomial.X W_poly) = substW from rfl,
              heval_substW]
            simp [A, z]
          · intro k _ hki
            simp [Pi.single_eq_of_ne hki]
          · intro hi; exact False.elim (hi (Finset.mem_univ i))
        · refine Finset.sum_congr rfl fun s _ => ?_
          rw [map_mul, show MvPolynomial.aeval (Sum.elim MvPolynomial.X W_poly) = substW from rfl,
            heval_substW]
          simp [B, J_W, z]
      · ext r i
        have hc := congrArg (MvPolynomial.eval x)
          (pderiv_aeval (Sum.elim MvPolynomial.X W_poly) (Qtilde r) i)
        rw [hsubstW_Q r, map_zero, map_zero] at hc
        simp only [map_sum, map_add, Fintype.sum_sum_type] at hc
        simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply]
        rw [hc]
        congr 1
        · rw [Finset.sum_eq_single i]
          · rw [map_mul, show MvPolynomial.aeval (Sum.elim MvPolynomial.X W_poly) = substW from rfl,
              heval_substW]
            simp [C_Q, z]
          · intro k _ hki
            simp [Pi.single_eq_of_ne hki]
          · intro hi; exact False.elim (hi (Finset.mem_univ i))
        · refine Finset.sum_congr rfl fun s _ => ?_
          rw [map_mul, show MvPolynomial.aeval (Sum.elim MvPolynomial.X W_poly) = substW from rfl,
            heval_substW]
          simp [D_Q, J_W, z]
    have hJtot_det : J_tot.det ≠ 0 := by
      have hmul := congrArg Matrix.det htot_R
      rw [Matrix.det_mul, hR_det, mul_one, Matrix.det_fromBlocks_zero₂₁, hDQ_det, mul_one] at hmul
      rw [hmul]
      exact hS_jac x hx
    have hP_pderiv : ∀ (u : Fin n ⊕ Fin M) (s : Fin M),
        MvPolynomial.pderiv s (param u) = MvPolynomial.C (K_mat u s) := fun u s => by
      simp only [param, map_add, MvPolynomial.pderiv_C, zero_add,
        map_sum, MvPolynomial.pderiv_C_mul]
      rw [Finset.sum_eq_single s]
      · simp
      · intro r _ hne; simp [Pi.single_eq_of_ne hne]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ s))
    have heval_param_z : ∀ P : MvPolynomial (Fin n ⊕ Fin M) K,
        MvPolynomial.eval t (MvPolynomial.aeval param P) = MvPolynomial.eval z P :=
      heval_param x hx
    have hN := J_tot * P_mat
    have hN11 : (J_tot * P_mat).toBlocks₁₁ = 1 := by
      ext j k
      simp only [Matrix.toBlocks₁₁, Matrix.mul_apply, Fintype.sum_sum_type, J_tot, P_mat,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.of_apply, Matrix.one_apply]
      have hA_eq : ∀ i : Fin n, A j i = H j (Sum.inl i) := fun i => by
        simp [A, hL_pderiv]
      have hB_eq : ∀ r : Fin M, B j r = H j (Sum.inr r) := fun r => by
        simp [B, hL_pderiv]
      simp_rw [hA_eq, hB_eq]
      have hHU' := congrArg (fun M => M j k) hHU
      simpa [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] using hHU'
    have hN12 : (J_tot * P_mat).toBlocks₁₂ = 0 := by
      ext j s
      simp only [Matrix.toBlocks₁₂, Matrix.mul_apply, Fintype.sum_sum_type, J_tot, P_mat,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.of_apply, Matrix.zero_apply]
      have hA_eq : ∀ i : Fin n, A j i = H j (Sum.inl i) := fun i => by
        simp [A, hL_pderiv]
      have hB_eq : ∀ r : Fin M, B j r = H j (Sum.inr r) := fun r => by
        simp [B, hL_pderiv]
      simp_rw [hA_eq, hB_eq]
      have hHK' := congrArg (fun M => M j s) hHK
      simpa [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.zero_apply] using hHK'
    have hN22 : (J_tot * P_mat).toBlocks₂₂ = J_q := by
      ext r s
      simp only [Matrix.toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type, J_tot, P_mat,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, J_q]
      have hc := congrArg (MvPolynomial.eval t) (pderiv_aeval param (Qtilde r) s)
      dsimp only [q]
      rw [hc, map_sum, Fintype.sum_sum_type]
      refine congr_arg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, heval_param_z, hP_pderiv]
        simp [C_Q]
      · refine Finset.sum_congr rfl fun u _ => ?_
        rw [map_mul, heval_param_z, hP_pderiv]
        simp [D_Q]
    have hNP_det : (J_tot * P_mat).det = J_q.det := by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks (J_tot * P_mat)]
      rw [hN11, hN12, hN22, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
    rw [Matrix.det_mul] at hNP_det
    rw [← hNP_det]
    exact mul_ne_zero hJtot_det hP_det
  let St : Finset (Fin M → K) := S.image t_of
  have hSt_zero : ∀ p ∈ St, ∀ r : Fin M, MvPolynomial.eval p (q r) = 0 := by
    intro p hp r
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    exact hq_zero x hx r
  have hSt_jac : ∀ p ∈ St,
      (Matrix.of (fun r s : Fin M => MvPolynomial.eval p (MvPolynomial.pderiv s (q r)))).det ≠ 0 := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    exact hq_jac x hx
  have hcard_eq : S.card = St.card := (Finset.card_image_of_injOn ht_inj).symm
  rw [hcard_eq]
  exact simpleZeros_card_le_two_pow q hq_deg St hSt_zero hSt_jac

private def mapGate {F K : Type} [CommRing F] [CommRing K] (ι : F →+* K) {n : ℕ} :
    LinArithGate F n → LinArithGate K n
  | .const c  => .const (ι c)
  | .var i    => .var i
  | .add u v  => .add u v
  | .sub u v  => .sub u v
  | .smul c u => .smul (ι c) u
  | .mul u v  => .mul u v

private def mapMultiOut {F K : Type} [CommRing F] [CommRing K] (ι : F →+* K) {n m : ℕ}
    (C : MultiOutLinArithDAG F n m) : MultiOutLinArithDAG K n m where
  gates   := C.gates.map (mapGate ι)
  outputs := C.outputs

private theorem mapMultiOut_wellFormed {F K : Type} [CommRing F] [CommRing K]
    (ι : F →+* K) {n m : ℕ} (C : MultiOutLinArithDAG F n m) :
    (mapMultiOut ι C).WellFormed = C.WellFormed := by
  have hval : ∀ (idx : ℕ) (gs : List (LinArithGate F n)),
      linGatesValidFrom idx (gs.map (mapGate ι)) = linGatesValidFrom idx gs := by
    intro idx gs
    induction gs generalizing idx with
    | nil => rfl
    | cons g gs ih =>
        have hg : (mapGate ι g).valid idx = g.valid idx := by cases g <;> rfl
        simp [linGatesValidFrom, hg, ih]
  simp [MultiOutLinArithDAG.WellFormed, mapMultiOut, hval]

private theorem mapMultiOut_multCost {F K : Type} [CommRing F] [CommRing K]
    (ι : F →+* K) {n m : ℕ} (C : MultiOutLinArithDAG F n m) :
    (mapMultiOut ι C).multCost = C.multCost := by
  have hcm : ∀ gs : List (LinArithGate F n),
      countMulGates (gs.map (mapGate ι)) = countMulGates gs := by
    intro gs
    induction gs with
    | nil => rfl
    | cons g gs ih =>
        have hw : (mapGate ι g).mulWeight = g.mulWeight := by
          cases g <;> rfl
        simp [countMulGates, hw, ih]
  exact hcm C.gates

private theorem mapMultiOut_evalRingVec {F K R : Type} [CommRing F] [CommRing K] [CommRing R]
    (ι : F →+* K) (φ : K →+* R) {n m : ℕ} (C : MultiOutLinArithDAG F n m) (x : Fin n → R) :
    (mapMultiOut ι C).evalRingVec φ x = C.evalRingVec (φ.comp ι) x := by
  have hew : ∀ (gs : List (LinArithGate F n)) (acc : List R),
      (gs.map (mapGate ι)).foldl (fun vals g => vals ++ [g.evalStep φ x vals]) acc =
        gs.foldl (fun vals g => vals ++ [g.evalStep (φ.comp ι) x vals]) acc := by
    intro gs
    induction gs with
    | nil => intro _; rfl
    | cons g gs ih =>
        intro acc
        have hg : (mapGate ι g).evalStep φ x acc = g.evalStep (φ.comp ι) x acc := by
          cases g <;> rfl
        simp only [List.map_cons, List.foldl_cons, hg, ih]
  ext j
  simp [MultiOutLinArithDAG.evalRingVec, mapMultiOut, evalLinWires, hew]

private theorem mapMultiOut_evalVec {F K : Type} [CommRing F] [CommRing K]
    (ι : F →+* K) {n m : ℕ} (C : MultiOutLinArithDAG F n m) (x : Fin n → K) :
    (mapMultiOut ι C).evalVec x = C.evalRingVec ι x :=
  mapMultiOut_evalRingVec ι (RingHom.id K) C x

private theorem mapMultiOut_toMvPolyVec {F K : Type} [CommRing F] [CommRing K]
    (ι : F →+* K) {n m : ℕ} (C : MultiOutLinArithDAG F n m) (j : Fin m) :
    (mapMultiOut ι C).toMvPolyVec j = MvPolynomial.map ι (C.toMvPolyVec j) := by
  have h1 : (mapMultiOut ι C).toMvPolyVec j =
      C.evalRingVec (MvPolynomial.C.comp ι) MvPolynomial.X j := by
    simpa [MultiOutLinArithDAG.toMvPolyVec] using
      congrFun (mapMultiOut_evalRingVec ι MvPolynomial.C C MvPolynomial.X) j
  have h2 := C.map_evalRingVec (MvPolynomial.map ι) MvPolynomial.C MvPolynomial.X j
  have hcomp : (MvPolynomial.map ι : MvPolynomial (Fin n) F →+* MvPolynomial (Fin n) K).comp
      MvPolynomial.C = MvPolynomial.C.comp ι := by
    ext c; simp
  have hx : ((MvPolynomial.map ι : MvPolynomial (Fin n) F →+* MvPolynomial (Fin n) K) ∘
      MvPolynomial.X) = MvPolynomial.X := by
    ext i; simp
  rw [hcomp, hx] at h2
  exact h1.trans h2.symm

private theorem linearIndependent_algebraMap_mvPolynomial {F K σ α : Type*} [Field F]
    [Field K] [Algebra F K] [Fintype α] [DecidableEq α]
    (g : α → MvPolynomial σ F) (hli : LinearIndependent F g) :
    LinearIndependent K (fun j => MvPolynomial.map (algebraMap F K) (g j)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let W : Submodule F K := Submodule.span F (Set.range c)
  have hfinW : Module.Finite F W := Module.Finite.span_of_finite F (Set.finite_range c)
  let b := Module.finBasis F W
  have hcoeff_mem : ∀ j : α, c j ∈ W := fun j => Submodule.subset_span ⟨j, rfl⟩
  let coords : Fin (Module.finrank F W) → α → F := fun t j => b.repr ⟨c j, hcoeff_mem j⟩ t
  have hc_repr : ∀ j : α, c j = ∑ t, (coords t j) • (b t : K) := fun j => by
    have h := congrArg W.subtype (b.sum_repr ⟨c j, hcoeff_mem j⟩).symm
    simp only [Submodule.coe_subtype, map_sum, map_smul] at h
    exact h
  have hrow0 : ∀ t : Fin (Module.finrank F W), ∑ j : α, coords t j • g j = 0 := by
    intro t
    have hcoeff0 : ∀ e : σ →₀ ℕ,
        (∑ t' : Fin (Module.finrank F W),
          ((∑ j : α, coords t' j • g j).coeff e) • b t') = 0 := by
      intro e
      apply Subtype.ext
      change ((W.subtype (∑ t' : Fin (Module.finrank F W),
        ((∑ j : α, coords t' j • g j).coeff e) • b t') : K)) = 0
      simp only [map_sum, map_smul]
      change ∑ t' : Fin (Module.finrank F W),
        ((∑ j : α, coords t' j • g j).coeff e) • (b t' : K) = 0
      have hce : (∑ j : α, c j • MvPolynomial.map (algebraMap F K) (g j)).coeff e = 0 := by
        rw [hc]
        rfl
      simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, MvPolynomial.coeff_map,
        smul_eq_mul] at hce
      have hre : (∑ j : α, c j * algebraMap F K ((g j).coeff e)) =
          ∑ t', ((∑ j : α, coords t' j • g j).coeff e) • (b t' : K) := by
        calc ∑ j : α, c j * algebraMap F K ((g j).coeff e)
            = ∑ j : α, (∑ t', (coords t' j) • (b t' : K)) *
                algebraMap F K ((g j).coeff e) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [hc_repr j]
          _ = ∑ j : α, ∑ t',
                (coords t' j * (g j).coeff e) • (b t' : K) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun t' _ => ?_
              rw [Algebra.smul_def, Algebra.smul_def, map_mul]
              ring
          _ = ∑ t', ∑ j : α, (coords t' j * (g j).coeff e) • (b t' : K) :=
              Finset.sum_comm
          _ = ∑ t', ((∑ j : α, coords t' j • g j).coeff e) • (b t' : K) := by
              refine Finset.sum_congr rfl fun t' _ => ?_
              rw [← Finset.sum_smul]
              simp [smul_eq_mul]
      rw [← hre, hce]
    have hb_li := Fintype.linearIndependent_iff.mp b.linearIndependent
    ext e
    change (∑ j : α, coords t j • g j).coeff e = 0
    exact hb_li (fun t' => (∑ j : α, coords t' j • g j).coeff e) (hcoeff0 e) t
  have hcoords0 : ∀ t j, coords t j = 0 := fun t =>
    Fintype.linearIndependent_iff.mp hli (coords t) (hrow0 t)
  intro j
  rw [hc_repr j]
  refine Finset.sum_eq_zero fun t _ => ?_
  simp [hcoords0 t j]

private theorem linearIndependent_map_mvPolynomial {F K σ α : Type*} [Field F] [Field K]
    [Fintype α] [DecidableEq α]
    (ι : F →+* K) (g : α → MvPolynomial σ F) (hli : LinearIndependent F g) :
    LinearIndependent K (fun j => MvPolynomial.map ι (g j)) :=
  @linearIndependent_algebraMap_mvPolynomial F K σ α _ _ ι.toAlgebra _ _ g hli

/-- **Extension-Field Circuit-to-Quadratic Fiber Bound (`circuit_simple_fibers_ext`):**
If `C : MultiOutLinArithDAG F n n` has `{1, f_0, ..., f_{n-1}}` `F`-linearly independent, then
for any field extension `ι : F →+* K` and target `b : Fin n → K`, any finite set `S` of
`K`-solutions to `C.evalRingVec ι x = b` with invertible Jacobian `det (∂(map ι f)/∂x)(x) ≠ 0`
has cardinality at most `2 ^ C.multCost`. -/
theorem circuit_simple_fibers_ext {F K : Type} [Field F] [Field K] (ι : F →+* K) {n : ℕ}
    (C : MultiOutLinArithDAG F n n) (hWF : C.WellFormed = true)
    (hIndep : ∀ (a₀ : F) (a : Fin n → F),
      MvPolynomial.C a₀ + ∑ j : Fin n, MvPolynomial.C (a j) * C.toMvPolyVec j = 0 →
      a₀ = 0 ∧ a = 0)
    (b : Fin n → K) (S : Finset (Fin n → K))
    (hS_eq : ∀ x ∈ S, C.evalRingVec ι x = b)
    (hS_jac : ∀ x ∈ S,
      (Matrix.of (fun j i : Fin n =>
        MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.map ι (C.toMvPolyVec j))))).det ≠ 0) :
    S.card ≤ 2 ^ C.multCost := by
  have hWF' : (mapMultiOut ι C).WellFormed = true := by rwa [mapMultiOut_wellFormed]
  have hmc : (mapMultiOut ι C).multCost = C.multCost := mapMultiOut_multCost ι C
  rw [← hmc]
  refine circuit_simple_fibers_le_two_pow_multCost (mapMultiOut ι C) hWF' ?_ b S ?_ ?_
  · intro a₀ a ha
    let g : Option (Fin n) → MvPolynomial (Fin n) F := fun x => Option.elim x 1 C.toMvPolyVec
    have hli : LinearIndependent F g := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hc' : MvPolynomial.C (c none) +
          ∑ j : Fin n, MvPolynomial.C (c (some j)) * C.toMvPolyVec j = 0 := by
        simpa [g, Fintype.sum_option, MvPolynomial.smul_eq_C_mul] using hc
      have ⟨h0, hs⟩ := hIndep (c none) (fun j => c (some j)) hc'
      intro x
      cases x with
      | none => exact h0
      | some j => exact congrFun hs j
    have hliK := linearIndependent_map_mvPolynomial ι g hli
    rw [Fintype.linearIndependent_iff] at hliK
    let cK : Option (Fin n) → K := fun x => Option.elim x a₀ a
    have hcK : ∑ x : Option (Fin n), cK x • MvPolynomial.map ι (g x) = 0 := by
      have hconv : ∀ j : Fin n, (mapMultiOut ι C).toMvPolyVec j = MvPolynomial.map ι (C.toMvPolyVec j) :=
        mapMultiOut_toMvPolyVec ι C
      simpa [cK, g, Fintype.sum_option, MvPolynomial.smul_eq_C_mul, hconv] using ha
    have hcK0 := hliK cK hcK
    exact ⟨hcK0 none, funext fun j => hcK0 (some j)⟩
  · intro x hx
    rw [mapMultiOut_evalVec]
    exact hS_eq x hx
  · intro x hx
    simpa [mapMultiOut_toMvPolyVec] using hS_jac x hx

end CircuitElimination

/-! ## Section 3: Unconditional Strassen `Ω(n log n)` Algebraic Circuit Lower Bounds -/

section StrassenLowerBounds

private theorem eval_map_toMvPolyVec {F K : Type} [CommRing F] [CommRing K]
    (ι : F →+* K) {n m : ℕ} (C : MultiOutLinArithDAG F n m) (x : Fin n → K) (j : Fin m) :
    MvPolynomial.eval x (MvPolynomial.map ι (C.toMvPolyVec j)) = C.evalRingVec ι x j := by
  rw [← mapMultiOut_toMvPolyVec ι C j, MultiOutLinArithDAG.eval_toMvPolyVec, mapMultiOut_evalVec]

private theorem exists_rootsOfUnity_finset (F : Type) [Field F] (m : ℕ) (hm : 1 ≤ m)
    (hmF : (m : F) ≠ 0) :
    let K := AlgebraicClosure F
    ∃ S1 : Finset K,
      S1.card = m ∧
      (∀ z ∈ S1, z ^ m = 1 ∧ z ≠ 0) ∧
      (Polynomial.X ^ m - 1 : K[X]) = ∏ z ∈ S1, (Polynomial.X - Polynomial.C z) := by
  classical
  let K := AlgebraicClosure F
  let ι : F →+* K := algebraMap F K
  have hmK : (m : K) ≠ 0 := by
    intro h
    exact hmF (ι.injective (by rw [map_natCast, h, map_zero]))
  have hsep : (Polynomial.X ^ m - 1 : K[X]).Separable :=
    Polynomial.X_pow_sub_one_separable_iff.mpr hmK
  have hnodup : (Polynomial.X ^ m - 1 : K[X]).roots.Nodup := Polynomial.nodup_roots hsep
  have hdeg : (Polynomial.X ^ m - 1 : K[X]).natDegree = m := Polynomial.natDegree_X_pow_sub_C
  have hcard : (Polynomial.X ^ m - 1 : K[X]).roots.card = m :=
    IsAlgClosed.card_roots_eq_natDegree.trans hdeg
  let S1 : Finset K := (Polynomial.X ^ m - 1 : K[X]).roots.toFinset
  have hS1_card : S1.card = m := (Multiset.toFinset_card_of_nodup hnodup).trans hcard
  have hm_ne : m ≠ 0 := by omega
  have hne_poly : (Polynomial.X ^ m - 1 : K[X]) ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg
    exact hm_ne hdeg.symm
  have hmem : ∀ z ∈ S1, z ^ m = 1 ∧ z ≠ 0 := by
    intro z hz
    change z ∈ (Polynomial.X ^ m - 1 : K[X]).roots.toFinset at hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne_poly, Polynomial.IsRoot.def] at hz
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      sub_eq_zero] at hz
    refine ⟨hz, ?_⟩
    intro hz0
    rw [hz0, zero_pow hm_ne] at hz
    exact zero_ne_one hz
  have hprod : (Polynomial.X ^ m - 1 : K[X]) = ∏ z ∈ S1, (Polynomial.X - Polynomial.C z) := by
    have hsp := (IsAlgClosed.splits (Polynomial.X ^ m - 1 : K[X])).eq_prod_roots_of_monic
      (Polynomial.monic_X_pow_sub_C (1 : K) hm_ne)
    rw [hsp]
    have hval : S1.val = (Polynomial.X ^ m - 1 : K[X]).roots :=
      (Multiset.toFinset_val _).trans hnodup.dedup
    rw [Finset.prod_eq_multiset_prod, hval]
  exact ⟨S1, hS1_card, hmem, hprod⟩

private theorem mvpoly_coeff_add {σ R : Type*} [CommSemiring R] (p q : MvPolynomial σ R)
    (e : σ →₀ ℕ) : (p + q).coeff e = p.coeff e + q.coeff e :=
  map_add (MvPolynomial.coeffAddMonoidHom e) p q

private theorem linearIndependent_one_X_pow {F : Type} [Field F] {n d : ℕ} (hd : 1 ≤ d)
    (a₀ : F) (a : Fin n → F)
    (h : MvPolynomial.C a₀ + ∑ j : Fin n, MvPolynomial.C (a j) * MvPolynomial.X j ^ d = 0) :
    a₀ = 0 ∧ a = 0 := by
  have hd_ne : d ≠ 0 := by omega
  have ha0 : a₀ = 0 := by
    have hc : (MvPolynomial.C a₀ +
        ∑ j : Fin n, MvPolynomial.C (a j) * MvPolynomial.X j ^ d).coeff 0 = 0 := by
      rw [h]; rfl
    have hzero : ∀ j : Fin n, ¬ (Finsupp.single j d = (0 : Fin n →₀ ℕ)) := fun j heq => by
      have h0 := congrArg (fun f : Fin n →₀ ℕ => f j) heq
      simp [hd_ne] at h0
    simp only [mvpoly_coeff_add, MvPolynomial.coeff_sum, MvPolynomial.coeff_C,
      MvPolynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial,
      hzero, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero] at hc
    exact hc
  refine ⟨ha0, funext fun k => ?_⟩
  have hc : (MvPolynomial.C a₀ +
      ∑ j : Fin n, MvPolynomial.C (a j) * MvPolynomial.X j ^ d).coeff
        (Finsupp.single k d) = 0 := by
    rw [h]; rfl
  have hsingle0 : (0 : Fin n →₀ ℕ) ≠ Finsupp.single k d := fun heq => by
    have h0 := congrArg (fun f : Fin n →₀ ℕ => f k) heq.symm
    simp [hd_ne] at h0
  have hsingle_eq : ∀ j : Fin n, Finsupp.single j d = Finsupp.single k d ↔ j = k := fun j => by
    constructor
    · intro heq; by_contra hne
      have h0 := congrArg (fun f : Fin n →₀ ℕ => f j) heq
      simp [hne, hd_ne] at h0
    · intro hjk; subst hjk; rfl
  simp only [mvpoly_coeff_add, MvPolynomial.coeff_sum, MvPolynomial.coeff_C,
    MvPolynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial,
    hsingle0, ↓reduceIte, zero_add, hsingle_eq, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ] at hc
  exact hc

private theorem nat_pow_le_two_pow_logb_real {a b k : ℕ} (ha : 1 ≤ a)
    (hle : a ^ b ≤ 2 ^ k) : (b : ℝ) * Real.logb 2 a ≤ (k : ℝ) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one ha
  have hpow_pos : (0 : ℝ) < (a : ℝ) ^ b := pow_pos ha_pos b
  have hr : (a : ℝ) ^ b ≤ (2 : ℝ) ^ (k : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hle
  have hlog := (Real.logb_le_iff_le_rpow one_lt_two hpow_pos).mpr hr
  rwa [Real.logb_pow] at hlog

private theorem strassen_monomial_powers_mult_lb_ext {F K : Type} [Field F] [Field K]
    (ι : F →+* K) {n d : ℕ} (hd : 1 ≤ d) (hdK : (d : K) ≠ 0)
    (S1 : Finset K) (hS1_card : S1.card = d) (hS1_mem : ∀ z ∈ S1, z ^ d = 1 ∧ z ≠ 0)
    (C : MultiOutLinArithDAG F n n) (hWF : C.WellFormed = true)
    (hpow : ∀ j : Fin n, C.toMvPolyVec j = MvPolynomial.X j ^ d) :
    d ^ n ≤ 2 ^ C.multCost := by
  classical
  let S : Finset (Fin n → K) := Fintype.piFinset fun _ => S1
  have hS_card : S.card = d ^ n := by
    simp [S, Fintype.card_piFinset, hS1_card]
  have hS_eq : ∀ x ∈ S, C.evalRingVec ι x = fun _ => (1 : K) := by
    intro x hx
    ext j
    have hxS1 : x j ∈ S1 := (Fintype.mem_piFinset.mp hx) j
    rw [← eval_map_toMvPolyVec ι C x j, hpow j, map_pow, MvPolynomial.map_X,
      map_pow, MvPolynomial.eval_X]
    exact (hS1_mem (x j) hxS1).1
  have hS_jac : ∀ x ∈ S,
      (Matrix.of (fun j i : Fin n =>
        MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.map ι (C.toMvPolyVec j))))).det ≠
        0 := by
    intro x hx
    have hdiag : (Matrix.of (fun j i : Fin n =>
        MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.map ι (C.toMvPolyVec j))))) =
        Matrix.diagonal (fun j : Fin n => (d : K) * (x j) ^ (d - 1)) := by
      ext j i
      simp only [Matrix.of_apply]
      rw [hpow j, map_pow, MvPolynomial.map_X, MvPolynomial.pderiv_pow, map_mul, map_mul,
        map_natCast, map_pow, MvPolynomial.eval_X]
      by_cases hij : j = i
      · subst hij
        simp [Matrix.diagonal_apply_eq]
      · simp [Matrix.diagonal_apply_ne _ hij, MvPolynomial.pderiv_X_of_ne hij]
    rw [hdiag, Matrix.det_diagonal]
    refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
    have hx_ne0 : x j ≠ 0 := (hS1_mem (x j) (Fintype.mem_piFinset.mp hx j)).2
    exact mul_ne_zero hdK (pow_ne_zero _ hx_ne0)
  rw [← hS_card]
  have hIndep : ∀ (a₀ : F) (a : Fin n → F),
      MvPolynomial.C a₀ + ∑ j : Fin n, MvPolynomial.C (a j) * C.toMvPolyVec j = 0 →
      a₀ = 0 ∧ a = 0 := fun a₀ a h => by
    simp_rw [hpow] at h
    exact linearIndependent_one_X_pow hd a₀ a h
  exact circuit_simple_fibers_ext ι C hWF hIndep (fun _ => 1) S hS_eq hS_jac

/-- **Strassen Monomial-Powers Lower Bound (`strassen_monomial_powers_mult_lb`):**
Over any field `F` and any exponent `d ≥ 1` with `(d : F) ≠ 0`, every well-formed
`n`-output arithmetic DAG computing `(X_0^d, ..., X_{n-1}^d)` satisfies `d ^ n ≤ 2 ^ C.multCost`
(no non-scalar multiplication lower bound drops below `n * logb 2 d`). -/
theorem strassen_monomial_powers_mult_lb {F : Type} [Field F] {n d : ℕ}
    (hd : 1 ≤ d) (hdF : (d : F) ≠ 0) (C : MultiOutLinArithDAG F n n)
    (hWF : C.WellFormed = true)
    (hpow : ∀ j : Fin n, C.toMvPolyVec j = MvPolynomial.X j ^ d) :
    d ^ n ≤ 2 ^ C.multCost := by
  obtain ⟨S1, hS1_card, hS1_mem, _⟩ := exists_rootsOfUnity_finset F d hd hdF
  have hdK : (d : AlgebraicClosure F) ≠ 0 := by
    intro h
    exact hdF ((algebraMap F (AlgebraicClosure F)).injective (by rw [map_natCast, h, map_zero]))
  exact strassen_monomial_powers_mult_lb_ext (algebraMap F (AlgebraicClosure F))
    hd hdK S1 hS1_card hS1_mem C hWF hpow

/-- **Real `n log_2 d` Form of `strassen_monomial_powers_mult_lb`:**
Under `1 ≤ d` and `(d : F) ≠ 0`, `n * Real.logb 2 d ≤ C.multCost ≤ C.size`. -/
theorem strassen_monomial_powers_real_lb {F : Type} [Field F] {n d : ℕ}
    (hd : 1 ≤ d) (hdF : (d : F) ≠ 0) (C : MultiOutLinArithDAG F n n)
    (hWF : C.WellFormed = true)
    (hpow : ∀ j : Fin n, C.toMvPolyVec j = MvPolynomial.X j ^ d) :
    (n : ℝ) * Real.logb 2 d ≤ (C.multCost : ℝ) ∧
    (C.multCost : ℝ) ≤ (C.size : ℝ) :=
  ⟨nat_pow_le_two_pow_logb_real hd (strassen_monomial_powers_mult_lb hd hdF C hWF hpow),
    by exact_mod_cast C.multCost_le_size⟩

/-- **Single-Output Power-Sum Lower Bound (`strassen_powerSum_single_mult_lb`):**
Combining the Baur–Strassen gradient theorem (`L_*(∇f) ≤ 3 · L_*(f)`) with
`strassen_monomial_powers_mult_lb`, any well-formed single-output arithmetic DAG `C` over a field `F`
computing `∑ i : Fin n, X_i ^ (d + 1)` (with `(d : F) ≠ 0` and `((d + 1 : ℕ) : F) ≠ 0`) satisfies
`d ^ n ≤ 2 ^ (3 * C.multCost)`. -/
theorem strassen_powerSum_single_mult_lb {F : Type} [Field F] {n d : ℕ}
    (hd : 1 ≤ d) (hdF : (d : F) ≠ 0) (hd1F : ((d + 1 : ℕ) : F) ≠ 0)
    (C : LinArithDAG F n) (hWF : C.WellFormed = true)
    (hpow : C.toMvPoly = ∑ i : Fin n, MvPolynomial.X i ^ (d + 1)) :
    d ^ n ≤ 2 ^ (3 * C.multCost) := by
  have hd1' : (d + 1 : F) ≠ 0 := by exact_mod_cast hd1F
  obtain ⟨G, hG_WF, _, hG_mc, hG_poly⟩ :=
    baur_strassen_powerSum_reduction C hWF hpow (d + 1 : F)⁻¹ (mul_inv_cancel₀ hd1')
  exact (strassen_monomial_powers_mult_lb hd hdF G hG_WF hG_poly).trans
    (Nat.pow_le_pow_right (by omega) hG_mc)

/-- **Unconditional `Ω(n log n)` Lower Bound for Single Power Sum `∑ i, X_i ^ (n + 1)`:**
Over any characteristic-zero field `F`, any single-output circuit `C : LinArithDAG F n` (`n ≥ 1`)
computing `∑ i : Fin n, X_i ^ (n + 1)` satisfies `n ^ n ≤ 2 ^ (3 * C.multCost)` and hence
`n * Real.logb 2 n ≤ 3 * C.multCost ≤ 3 * C.size`. -/
theorem strassen_powerSum_n_log_n_lb {F : Type} [Field F] [CharZero F] {n : ℕ}
    (hn : 1 ≤ n) (C : LinArithDAG F n) (hWF : C.WellFormed = true)
    (hpow : C.toMvPoly = ∑ i : Fin n, MvPolynomial.X i ^ (n + 1)) :
    n ^ n ≤ 2 ^ (3 * C.multCost) ∧
    (n : ℝ) * Real.logb 2 n ≤ 3 * (C.multCost : ℝ) ∧
    3 * (C.multCost : ℝ) ≤ 3 * (C.size : ℝ) := by
  have hnF : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1F : ((n + 1 : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow_nat := strassen_powerSum_single_mult_lb hn hnF hn1F C hWF hpow
  refine ⟨hpow_nat, ?_, ?_⟩
  · have hr := nat_pow_le_two_pow_logb_real hn hpow_nat
    rwa [Nat.cast_mul] at hr
  · exact mul_le_mul_of_nonneg_left (by exact_mod_cast C.multCost_le_size) (by norm_num)

/-- **Simultaneous Power-Sums Lower Bound (`strassen_simultaneous_powerSums_lb`):**
Over any characteristic-zero field `F`, any well-formed `n`-output arithmetic DAG `C` computing the
first `n` power sums `p_1, ..., p_n` (`C.toMvPolyVec j = ∑ i, X_i ^ (j.val + 1)`) satisfies
`n! ≤ 2 ^ C.multCost`, witnessing `Ω(n log n)` simultaneous complexity via Vandermonde fibers. -/
theorem strassen_simultaneous_powerSums_lb {F : Type} [Field F] [CharZero F] {n : ℕ}
    (C : MultiOutLinArithDAG F n n) (hWF : C.WellFormed = true)
    (hpow : ∀ j : Fin n, C.toMvPolyVec j = ∑ i : Fin n, MvPolynomial.X i ^ (j.val + 1)) :
    n.factorial ≤ 2 ^ C.multCost := by
  classical
  have hIndep : ∀ (a₀ : F) (a : Fin n → F),
      MvPolynomial.C a₀ + ∑ j : Fin n, MvPolynomial.C (a j) * C.toMvPolyVec j = 0 →
      a₀ = 0 ∧ a = 0 := by
    intro a₀ a hsum
    have hcoeff0 : a₀ = 0 := by
      have hc : (MvPolynomial.C a₀ + ∑ j : Fin n, MvPolynomial.C (a j) * C.toMvPolyVec j).coeff 0 = 0 := by
        rw [hsum]; rfl
      have h0' : ∀ j : Fin n, (C.toMvPolyVec j).coeff (0 : Fin n →₀ ℕ) = 0 := fun j => by
        rw [hpow j, MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, ite_eq_right]
        intro heq; have h0 := congrArg (fun f : Fin n →₀ ℕ => f i) heq; simp at h0
      simp only [mvpoly_coeff_add, MvPolynomial.coeff_sum, MvPolynomial.coeff_C,
        MvPolynomial.coeff_C_mul, ↓reduceIte, h0', mul_zero, Finset.sum_const_zero, add_zero] at hc
      exact hc
    refine ⟨hcoeff0, funext fun k => ?_⟩
    let i0 : Fin n := ⟨0, Fin.pos k⟩
    have hc : (MvPolynomial.C a₀ + ∑ j : Fin n, MvPolynomial.C (a j) * C.toMvPolyVec j).coeff
        (Finsupp.single i0 (k.val + 1)) = 0 := by rw [hsum]; rfl
    have hsingle0 : (0 : Fin n →₀ ℕ) ≠ Finsupp.single i0 (k.val + 1) := fun heq => by
      have h0 := congrArg (fun f : Fin n →₀ ℕ => f i0) heq.symm; simp at h0
    have hterm : ∀ j i : Fin n,
        (MvPolynomial.X i ^ (j.val + 1) : MvPolynomial (Fin n) F).coeff
          (Finsupp.single i0 (k.val + 1)) = if j = k ∧ i = i0 then 1 else 0 := fun j i => by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso
        have hvi0 := congrArg (fun f : Fin n →₀ ℕ => f i0) h1
        have hvi := congrArg (fun f : Fin n →₀ ℕ => f i) h1
        rcases eq_or_ne i i0 with rfl | hii0
        · simp only [Finsupp.single_eq_same] at hvi0; exact h2 ⟨Fin.ext (by omega), rfl⟩
        · simp [hii0] at hvi
      · exfalso; rcases h2 with ⟨rfl, rfl⟩; exact h1 rfl
      · rfl
    have hpow_c : ∀ j : Fin n,
        (C.toMvPolyVec j).coeff (Finsupp.single i0 (k.val + 1)) = if j = k then 1 else 0 := fun j => by
      rw [hpow j, MvPolynomial.coeff_sum]; simp_rw [hterm]
      by_cases hjk : j = k <;> simp [hjk]
    simp only [mvpoly_coeff_add, MvPolynomial.coeff_sum, MvPolynomial.coeff_C,
      MvPolynomial.coeff_C_mul, hsingle0, ↓reduceIte, zero_add, hpow_c, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ] at hc
    exact hc
  let pt0 : Fin n → F := fun i => ((i.val + 1 : ℕ) : F)
  have hpt0_inj : Function.Injective pt0 := fun i j hij =>
    Fin.ext (by have := Nat.cast_injective (R := F) hij; omega)
  let embedPerm : Equiv.Perm (Fin n) → (Fin n → F) := fun σ i => pt0 (σ i)
  have hembed_inj : Function.Injective embedPerm := fun σ τ hst =>
    Equiv.ext fun i => hpt0_inj (congrFun hst i)
  let S : Finset (Fin n → F) := Finset.univ.image embedPerm
  have hS_card : S.card = n.factorial := by
    rw [Finset.card_image_of_injective _ hembed_inj, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  let b : Fin n → F := fun j => ∑ i : Fin n, (pt0 i) ^ (j.val + 1)
  have hS_eq : ∀ x ∈ S, C.evalRingVec (RingHom.id F) x = b := by
    intro x hx; obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hx; ext j
    have hev : C.evalRingVec (RingHom.id F) (embedPerm σ) j =
        MvPolynomial.eval (embedPerm σ) (C.toMvPolyVec j) := by
      rw [MultiOutLinArithDAG.eval_toMvPolyVec]; rfl
    rw [hev, hpow j, map_sum]; simp only [map_pow, MvPolynomial.eval_X, embedPerm]
    exact Fintype.sum_equiv σ _ _ (fun _ => rfl)
  have hS_jac : ∀ x ∈ S,
      (Matrix.of (fun j i : Fin n =>
        MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.map (RingHom.id F)
          (C.toMvPolyVec j))))).det ≠ 0 := by
    intro x hx; obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hx
    have hmat : (Matrix.of (fun j i : Fin n =>
        MvPolynomial.eval (embedPerm σ)
          (MvPolynomial.pderiv i (MvPolynomial.map (RingHom.id F) (C.toMvPolyVec j))))) =
        (Matrix.of fun j i : Fin n => ((j.val + 1 : ℕ) : F) *
          (Matrix.vandermonde (embedPerm σ))ᵀ j i) := by
      ext j i
      simp only [Matrix.of_apply, MvPolynomial.map_id, hpow j, map_sum, MvPolynomial.pderiv_pow,
        Nat.add_sub_cancel, Matrix.transpose_apply, Matrix.vandermonde_apply, Nat.cast_add,
        Nat.cast_one]
      rw [Finset.sum_eq_single i]
      · simp
      · intro l _ hne; simp [MvPolynomial.pderiv_X_of_ne hne]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ i))
    rw [hmat, Matrix.det_mul_column, Matrix.det_transpose]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => Nat.cast_ne_zero.mpr (by omega)) ?_
    exact Matrix.det_vandermonde_ne_zero_iff.mpr (hpt0_inj.comp σ.injective)
  rw [← hS_card]
  exact circuit_simple_fibers_ext (RingHom.id F) C hWF hIndep b S hS_eq hS_jac

private theorem prod_one_add_C_mul_X_eq {R ι : Type*} [CommRing R] [DecidableEq ι]
    (s : Finset ι) (r : ι → R) :
    (∏ j ∈ s, (1 + Polynomial.C (r j) * Polynomial.X)) =
      ∑ t ∈ s.powerset, Polynomial.C (∏ j ∈ t, r j) * Polynomial.X ^ t.card := by
  rw [Finset.prod_one_add]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.prod_mul_distrib, map_prod, Finset.prod_const]

private theorem prod_one_add_C_mul_X_coeff {R ι : Type*} [CommRing R] [DecidableEq ι]
    (s : Finset ι) (r : ι → R) (k : ℕ) :
    (∏ j ∈ s, (1 + Polynomial.C (r j) * Polynomial.X)).coeff k =
      ∑ t ∈ s.powersetCard k, ∏ j ∈ t, r j := by
  rw [prod_one_add_C_mul_X_eq, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr (by ext t; simp [Finset.mem_powersetCard, eq_comm]) fun t _ => rfl

private theorem prod_one_add_roots_eq {K : Type*} [Field K] [DecidableEq K] {m : ℕ} (hm : 1 ≤ m)
    {S1 : Finset K} (hS1_card : S1.card = m)
    (hprod : (Polynomial.X ^ m - 1 : K[X]) = ∏ z ∈ S1, (Polynomial.X - Polynomial.C z)) :
    (∏ z ∈ S1, (1 + Polynomial.C z * Polynomial.X)) = 1 - (-Polynomial.X) ^ m := by
  let s : Multiset K := S1.val
  have hvieta : (Polynomial.X ^ m - 1 : K[X]) =
      ∑ j ∈ Finset.range (m + 1),
        (-1 : K[X]) ^ j * (Polynomial.C (s.esymm j) * Polynomial.X ^ (m - j)) := by
    have hsub := Multiset.prod_X_sub_X_eq_sum_esymm s
    rw [show s.card = m from hS1_card] at hsub
    rw [Finset.prod_eq_multiset_prod, hsub] at hprod; exact hprod
  have hesymm_mid : ∀ k : ℕ, 0 < k → k < m → s.esymm k = 0 := by
    intro k hk0 hkm
    have hc := congrArg (fun p : K[X] => p.coeff (m - k)) hvieta
    have hlhs : (Polynomial.X ^ m - 1 : K[X]).coeff (m - k) = 0 := by
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one,
        ite_eq_right (by omega), ite_eq_right (by omega), sub_zero]
    rw [hlhs, Polynomial.finsetSum_coeff] at hc
    have hrhs : (∑ j ∈ Finset.range (m + 1),
        ((-1 : K[X]) ^ j * (Polynomial.C (s.esymm j) * Polynomial.X ^ (m - j))).coeff (m - k)) =
        (-1 : K) ^ k * s.esymm k := by
      have hneg1 : (-1 : K[X]) = Polynomial.C (-1 : K) := by simp
      rw [Finset.sum_eq_single k]
      · rw [hneg1, ← map_pow, ← mul_assoc, ← map_mul,
          Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
      · intro j hj hjk
        have hjle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [hneg1, ← map_pow, ← mul_assoc, ← map_mul,
          Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
    rw [hrhs] at hc
    exact (mul_eq_zero.mp hc.symm).resolve_left (pow_ne_zero k (by norm_num))
  have hesymm_top : s.esymm m = -((-1 : K) ^ m) := by
    have hc := congrArg (fun p : K[X] => p.coeff 0) hvieta
    have hlhs : (Polynomial.X ^ m - 1 : K[X]).coeff 0 = -1 := by
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one,
        ite_eq_right (by omega), ite_eq_left rfl, zero_sub]
    rw [hlhs, Polynomial.finsetSum_coeff] at hc
    have hrhs : (∑ j ∈ Finset.range (m + 1),
        ((-1 : K[X]) ^ j * (Polynomial.C (s.esymm j) * Polynomial.X ^ (m - j))).coeff 0) =
        (-1 : K) ^ m * s.esymm m := by
      have hneg1 : (-1 : K[X]) = Polynomial.C (-1 : K) := by simp
      rw [Finset.sum_eq_single m]
      · rw [Nat.sub_self, hneg1, ← map_pow, ← mul_assoc,
          ← map_mul, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
      · intro j hj hjm
        have hjle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [hneg1, ← map_pow, ← mul_assoc, ← map_mul,
          Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_self m)))
    rw [hrhs] at hc
    have hinv : (-1 : K) ^ m * (-1 : K) ^ m = 1 := by rw [← mul_pow]; simp
    calc s.esymm m = ((-1 : K) ^ m * (-1 : K) ^ m) * s.esymm m := by rw [hinv, one_mul]
      _ = (-1 : K) ^ m * ((-1 : K) ^ m * s.esymm m) := by ring
      _ = -((-1 : K) ^ m) := by rw [← hc]; ring
  ext k; rw [prod_one_add_C_mul_X_coeff]
  have hnegX : (1 - (-Polynomial.X) ^ m : K[X]) = 1 - Polynomial.C ((-1 : K) ^ m) * Polynomial.X ^ m := by
    rw [show (-Polynomial.X : K[X]) = Polynomial.C (-1 : K) * Polynomial.X by simp, mul_pow, ← map_pow]
  rw [hnegX, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C_mul_X_pow]
  have hsum_esymm : (∑ t ∈ S1.powersetCard k, ∏ z ∈ t, z) = s.esymm k := by
    simpa [s] using (Finset.esymm_map_val id S1 k).symm
  rw [hsum_esymm]
  by_cases hk0 : k = 0
  · subst hk0; simp [s, Multiset.esymm_zero, (by omega : m ≠ 0).symm]
  · by_cases hkm : k = m
    · subst hkm; simp [hesymm_top, hk0]
    · by_cases hlt : k < m
      · simp [hesymm_mid k (Nat.pos_of_ne_zero hk0) hlt, hk0, hkm]
      · rw [← hsum_esymm, Finset.powersetCard_eq_empty.mpr (by omega), Finset.sum_empty]
        simp [hk0, hkm]

private theorem coeff_one_sub_neg_X_pow_pow {K : Type*} [Field K] {m q k : ℕ}
    (hm : 1 ≤ m) (hk : k ≤ m) :
    ((1 - (-Polynomial.X) ^ m : K[X]) ^ q).coeff k =
      if k = 0 then 1 else if k = m then -(q : K) * (-1 : K) ^ m else 0 := by
  have hdeg : ∀ (q' k' : ℕ), k' ≤ m →
      ((1 - (-Polynomial.X) ^ m : K[X]) ^ q').coeff k' =
        if k' = 0 then 1 else if k' = m then -(q' : K) * (-1 : K) ^ m else 0 := by
    intro q'; induction q' with
    | zero => intro k' _; simp [Polynomial.coeff_one]
    | succ q' ih =>
        intro k' hk'
        have hfac : (1 - (-Polynomial.X) ^ m : K[X]) =
            1 - Polynomial.C ((-1 : K) ^ m) * Polynomial.X ^ m := by
          rw [show (-Polynomial.X : K[X]) = Polynomial.C (-1 : K) * Polynomial.X by simp,
            mul_pow, ← map_pow]
        have hstep : (1 - (-Polynomial.X) ^ m : K[X]) ^ (q' + 1) =
            (1 - (-Polynomial.X) ^ m : K[X]) ^ q' *
              (1 - Polynomial.C ((-1 : K) ^ m) * Polynomial.X ^ m) := by
          rw [pow_succ]; exact congrArg (_ * ·) hfac
        rw [hstep, mul_sub, mul_one, Polynomial.coeff_sub, ih k' hk']
        have hmul_c : (((1 - (-Polynomial.X) ^ m : K[X]) ^ q') *
            (Polynomial.C ((-1 : K) ^ m) * Polynomial.X ^ m)).coeff k' =
            if k' = m then (-1 : K) ^ m else 0 := by
          rw [mul_left_comm, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow']
          by_cases hkm : k' = m
          · subst hkm
            rw [ite_eq_left le_rfl, Nat.sub_self, ih 0 (Nat.zero_le _), ite_eq_left rfl,
              mul_one, ite_eq_left rfl]
          · rw [ite_eq_right (by omega), mul_zero, ite_eq_right hkm]
        rw [hmul_c]
        by_cases hk0 : k' = 0
        · subst hk0
          have hm0 : (0 : ℕ) ≠ m := by omega
          simp only [hm0, ↓reduceIte, sub_zero]
        · by_cases hkm : k' = m
          · subst hkm; push_cast; simp only [hk0, ↓reduceIte]; ring
          · simp [hk0, hkm]
  exact hdeg q k hk

private theorem linearIndependent_one_pderiv_esymm {F : Type} [Field F] [CharZero F]
    {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) :
    let n := q * m
    ∀ (a₀ : F) (a : Fin n → F),
      MvPolynomial.C a₀ +
          ∑ i : Fin n, MvPolynomial.C (a i) * MvPolynomial.pderiv i (MvPolynomial.esymm (Fin n) F (m + 1)) =
        0 →
      a₀ = 0 ∧ a = 0 := by
  intro n a₀ a hsum
  let monom : Finset (Fin n) → (Fin n →₀ ℕ) := fun t => ∑ j ∈ t, Finsupp.single j 1
  have hmonom_apply : ∀ (t : Finset (Fin n)) (i : Fin n),
      monom t i = if i ∈ t then 1 else 0 := fun t i => by
    simp only [monom, Finsupp.finsetSum_apply, Finsupp.single_apply]
    by_cases hi : i ∈ t
    · rw [ite_eq_left hi, Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hnot; exact False.elim (hnot hi)
    · rw [ite_eq_right hi]
      exact Finset.sum_eq_zero fun j hj => ite_eq_right (ne_of_mem_of_not_mem hj hi)
  have hmonom_inj : Function.Injective monom := fun t₁ t₂ h => Finset.ext fun i => by
    have hi := congrArg (fun f : Fin n →₀ ℕ => f i) h
    simp only [hmonom_apply] at hi
    by_cases h1 : i ∈ t₁ <;> by_cases h2 : i ∈ t₂ <;> simp [h1, h2] at hi ⊢
  have hmon_eq : ∀ s : Finset (Fin n), (∑ i ∈ s, Finsupp.single i 1) = monom s := fun _ => rfl
  have hcoeff_esymm : ∀ (t : Finset (Fin n)),
      (MvPolynomial.esymm (Fin n) F (m + 1)).coeff (monom t) =
        if t.card = m + 1 then 1 else 0 := fun t => by
    rw [MvPolynomial.esymm_eq_sum_monomial, MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial, hmon_eq]
    by_cases hcard : t.card = m + 1
    · rw [ite_eq_left hcard, Finset.sum_eq_single t]
      · simp
      · intro s _ hst; exact ite_eq_right (fun heq => hst (hmonom_inj heq))
      · intro hnot; exact False.elim (hnot (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩))
    · rw [ite_eq_right hcard]
      exact Finset.sum_eq_zero fun s hs =>
        ite_eq_right (fun heq => by rw [hmonom_inj heq] at hs; exact hcard (Finset.mem_powersetCard.mp hs).2)
  have hcoeff_pderiv_esymm : ∀ (t : Finset (Fin n)) (_ : t.card = m) (i : Fin n),
      (MvPolynomial.pderiv i (MvPolynomial.esymm (Fin n) F (m + 1))).coeff (monom t) =
        if i ∉ t then 1 else 0 := by
    intro t ht i; rw [MvPolynomial.coeff_pderiv]
    by_cases hi : i ∈ t
    · rw [ite_eq_right (not_not_intro hi)]
      have hne_esymm : (MvPolynomial.esymm (Fin n) F (m + 1)).coeff (monom t + Finsupp.single i 1) = 0 := by
        rw [MvPolynomial.esymm_eq_sum_monomial, MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun s _ => ?_
        rw [MvPolynomial.coeff_monomial, hmon_eq]
        refine ite_eq_right fun heq => ?_
        have hcoord := congrArg (fun f : Fin n →₀ ℕ => f i) heq
        rw [Finsupp.add_apply, Finsupp.single_eq_same, hmonom_apply t i, ite_eq_left hi,
          hmonom_apply s i] at hcoord
        split_ifs at hcoord
        · omega
      rw [hne_esymm, zero_mul]
    · rw [ite_eq_left hi]
      have hadd : monom t + Finsupp.single i 1 = monom (insert i t) := by
        ext j; simp only [Finsupp.add_apply, hmonom_apply, Finsupp.single_apply, Finset.mem_insert]
        by_cases hji : j = i
        · subst hji; simp [hi]
        · simp [hji, Ne.symm hji]
      rw [hadd, hcoeff_esymm, ite_eq_left (by rw [Finset.card_insert_of_notMem hi, ht]),
        hmonom_apply, ite_eq_right hi]; norm_num
  have ha0 : a₀ = 0 := by
    have hc : (MvPolynomial.C a₀ + ∑ i : Fin n, MvPolynomial.C (a i) *
        MvPolynomial.pderiv i (MvPolynomial.esymm (Fin n) F (m + 1))).coeff 0 = 0 := by rw [hsum]; rfl
    have hp0 : ∀ i : Fin n, (MvPolynomial.pderiv i (MvPolynomial.esymm (Fin n) F (m + 1))).coeff 0 = 0 :=
      fun i => by rw [MvPolynomial.coeff_pderiv, show (0 : Fin n →₀ ℕ) + Finsupp.single i 1 = monom {i} by
        simp [monom], hcoeff_esymm, ite_eq_right (by rw [Finset.card_singleton]; omega), zero_mul]
    simp only [mvpoly_coeff_add, MvPolynomial.coeff_sum, MvPolynomial.coeff_C, ite_true,
      MvPolynomial.coeff_C_mul, hp0, mul_zero, Finset.sum_const_zero, add_zero] at hc
    exact hc
  refine ⟨ha0, funext fun k => ?_⟩
  have hsum_compl : ∀ t : Finset (Fin n), t.card = m → ∑ i ∈ Finset.univ \ t, a i = 0 := by
    intro t ht
    have hc : (MvPolynomial.C a₀ + ∑ i : Fin n, MvPolynomial.C (a i) *
        MvPolynomial.pderiv i (MvPolynomial.esymm (Fin n) F (m + 1))).coeff (monom t) = 0 := by
      rw [hsum]; rfl
    have h0_ne : (0 : Fin n →₀ ℕ) ≠ monom t := fun heq => by
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < t.card)
      have h0 := congrArg (fun f : Fin n →₀ ℕ => f j) heq
      simp [hmonom_apply, hj] at h0
    simp only [mvpoly_coeff_add, MvPolynomial.coeff_sum, MvPolynomial.coeff_C,
      MvPolynomial.coeff_C_mul, h0_ne, ↓reduceIte, zero_add] at hc
    have hconv : ∑ i : Fin n, a i *
        (MvPolynomial.pderiv i (MvPolynomial.esymm (Fin n) F (m + 1))).coeff (monom t) =
        ∑ i ∈ Finset.univ \ t, a i := by
      simp_rw [hcoeff_pderiv_esymm t ht, mul_ite, mul_one, mul_zero]; rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext i; simp [Finset.mem_sdiff]) fun _ _ => rfl
    rwa [hconv] at hc
  have hn_ge : m + 1 ≤ n := by have := Nat.mul_le_mul_right m hq; omega
  have ha_eq : ∀ j : Fin n, a j = a k := by
    intro j; by_cases hjk : j = k
    · subst hjk; rfl
    · have hcard_rem : m - 1 ≤ ((Finset.univ.erase k).erase j).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hcard_rem
      have hk_nm : k ∉ s := fun hk => (Finset.mem_erase.mp (Finset.mem_erase.mp (hs_sub hk)).2).1 rfl
      have hj_nm : j ∉ s := fun hj => (Finset.mem_erase.mp (hs_sub hj)).1 rfl
      have h1 := hsum_compl (insert k s) (by rw [Finset.card_insert_of_notMem hk_nm, hs_card]; omega)
      have h2 := hsum_compl (insert j s) (by rw [Finset.card_insert_of_notMem hj_nm, hs_card]; omega)
      have hd1 : Finset.univ \ insert k s = insert j (Finset.univ \ insert k (insert j s)) := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, true_and]
        rcases eq_or_ne x j with rfl | hxj
        · simp [hjk, hj_nm]
        · simp [hxj]
      have hd2 : Finset.univ \ insert j s = insert k (Finset.univ \ insert k (insert j s)) := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, true_and]
        rcases eq_or_ne x k with rfl | hxk
        · simp [Ne.symm hjk, hk_nm]
        · simp [hxk]
      rw [hd1, Finset.sum_insert (by simp)] at h1
      rw [hd2, Finset.sum_insert (by simp)] at h2
      exact sub_eq_zero.mp (by
        rw [show a j - a k = (a j + ∑ x ∈ Finset.univ \ insert k (insert j s), a x) -
          (a k + ∑ x ∈ Finset.univ \ insert k (insert j s), a x) by ring, h1, h2, sub_self])
  obtain ⟨t0, _, ht0_card⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin n))) (n := m) (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  have h0_sum := hsum_compl t0 ht0_card
  rw [Finset.sum_congr rfl fun i _ => ha_eq i, Finset.sum_const, nsmul_eq_mul,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin] at h0_sum
  exact (mul_eq_zero.mp h0_sum).resolve_left (Nat.cast_ne_zero.mpr (by omega))

private theorem esymm_first_and_second_pderiv_eval {K : Type} [Field K] [DecidableEq K] {q m : ℕ}
    (hq : 1 ≤ q) (hm : 1 ≤ m) {S1 : Finset K} (hS1_card : S1.card = m)
    (hS1_pow : ∀ z ∈ S1, z ^ m = 1)
    (hprod : (Polynomial.X ^ m - 1 : K[X]) = ∏ z ∈ S1, (Polynomial.X - Polynomial.C z))
    (x : Fin (q * m) → K)
    (hfib : ∀ z ∈ S1, (Finset.univ.filter fun i : Fin (q * m) => x i = z).card = q)
    (hx_mem : ∀ i : Fin (q * m), x i ∈ S1) :
    (∀ i : Fin (q * m),
      MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.esymm (Fin (q * m)) K (m + 1))) =
        -((q - 1 : ℕ) : K) * (-1 : K) ^ m) ∧
    (∀ i j : Fin (q * m),
      MvPolynomial.eval x
        (MvPolynomial.pderiv j (MvPolynomial.pderiv i (MvPolynomial.esymm (Fin (q * m)) K (m + 1)))) =
        if i = j then 0 else if x i = x j then (m : K) * (-x i) ^ (m - 1) else 0) := by
  classical
  let n := q * m
  let evx : MvPolynomial (Fin n) K →+* K := MvPolynomial.eval x
  let GPoly : Polynomial (MvPolynomial (Fin n) K) :=
    ∏ l : Fin n, (1 + Polynomial.C (MvPolynomial.X l) * Polynomial.X)
  have hG_coeff : ∀ k : ℕ, GPoly.coeff k = MvPolynomial.esymm (Fin n) K k := fun k => by
    dsimp only [GPoly]; rw [prod_one_add_C_mul_X_coeff]; rfl
  let G_erase : Fin n → Polynomial (MvPolynomial (Fin n) K) := fun i =>
    ∏ l ∈ Finset.univ.erase i, (1 + Polynomial.C (MvPolynomial.X l) * Polynomial.X)
  have hG_fac : ∀ i : Fin n,
      GPoly = (1 + Polynomial.C (MvPolynomial.X i) * Polynomial.X) * G_erase i := fun i =>
    (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm
  have hpderiv_erase_zero : ∀ (i : Fin n) (k : ℕ),
      MvPolynomial.pderiv i ((G_erase i).coeff k) = 0 := fun i k => by
    dsimp only [G_erase]; rw [prod_one_add_C_mul_X_coeff, map_sum]
    refine Finset.sum_eq_zero fun t ht => MvPolynomial.pderiv_eq_zero_of_notMem_vars fun hi_mem => ?_
    obtain ⟨l, hl_t, hl_v⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_prod (f := MvPolynomial.X) (s := t) hi_mem)
    have hli : l ≠ i := Finset.ne_of_mem_erase ((Finset.mem_powersetCard.mp ht).1 hl_t)
    rw [MvPolynomial.vars_X, Finset.mem_singleton] at hl_v; exact hli hl_v.symm
  have hderiv1 : ∀ (i : Fin n) (k : ℕ),
      MvPolynomial.pderiv i (MvPolynomial.esymm (Fin n) K (k + 1)) = (G_erase i).coeff k := fun i k => by
    rw [← hG_coeff (k + 1), hG_fac i]
    have hc : ((1 + Polynomial.C (MvPolynomial.X i) * Polynomial.X) * G_erase i).coeff (k + 1) =
        (G_erase i).coeff (k + 1) + MvPolynomial.X i * (G_erase i).coeff k := by
      rw [add_mul, one_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
    rw [hc, map_add, hpderiv_erase_zero i (k + 1), zero_add, MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_X_self, one_mul, hpderiv_erase_zero i k, mul_zero, add_zero]
  let G_erase2 : Fin n → Fin n → Polynomial (MvPolynomial (Fin n) K) := fun i j =>
    ∏ l ∈ (Finset.univ.erase i).erase j, (1 + Polynomial.C (MvPolynomial.X l) * Polynomial.X)
  have hG_fac2 : ∀ {i j : Fin n}, i ≠ j →
      G_erase i = (1 + Polynomial.C (MvPolynomial.X j) * Polynomial.X) * G_erase2 i j := fun hij =>
    (Finset.mul_prod_erase (Finset.univ.erase _) _
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩)).symm
  have hpderiv_erase2_zero : ∀ {i j : Fin n}, i ≠ j → ∀ k : ℕ,
      MvPolynomial.pderiv j ((G_erase2 i j).coeff k) = 0 := fun hij k => by
    dsimp only [G_erase2]; rw [prod_one_add_C_mul_X_coeff, map_sum]
    refine Finset.sum_eq_zero fun t ht => MvPolynomial.pderiv_eq_zero_of_notMem_vars fun hj_mem => ?_
    obtain ⟨l, hl_t, hl_v⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_prod (f := MvPolynomial.X) (s := t) hj_mem)
    have hlj : l ≠ _ := Finset.ne_of_mem_erase ((Finset.mem_powersetCard.mp ht).1 hl_t)
    rw [MvPolynomial.vars_X, Finset.mem_singleton] at hl_v; exact hlj hl_v.symm
  have hderiv2 : ∀ (i j : Fin n),
      MvPolynomial.pderiv j (MvPolynomial.pderiv i (MvPolynomial.esymm (Fin n) K (m + 1))) =
        if i = j then 0 else (G_erase2 i j).coeff (m - 1) := fun i j => by
    by_cases hij : i = j
    · subst hij; rw [ite_eq_left rfl, hderiv1 i m, hpderiv_erase_zero i m]
    · rw [ite_eq_right hij, hderiv1 i m, hG_fac2 hij]; conv_lhs => rw [(Nat.sub_add_cancel hm).symm]
      have hc : ((1 + Polynomial.C (MvPolynomial.X j) * Polynomial.X) *
          G_erase2 i j).coeff ((m - 1) + 1) =
          (G_erase2 i j).coeff ((m - 1) + 1) + MvPolynomial.X j * (G_erase2 i j).coeff (m - 1) := by
        rw [add_mul, one_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
      rw [hc, map_add, hpderiv_erase2_zero hij _, zero_add, MvPolynomial.pderiv_mul,
        MvPolynomial.pderiv_X_self, one_mul, hpderiv_erase2_zero hij _, mul_zero, add_zero]
  let evxP : Polynomial (MvPolynomial (Fin n) K) →+* K[X] := Polynomial.mapRingHom evx
  have hevx_GPoly : evxP GPoly = (1 - (-Polynomial.X) ^ m : K[X]) ^ q := by
    dsimp only [GPoly, evxP]; rw [map_prod]
    simp_rw [show ∀ l : Fin n, Polynomial.mapRingHom evx
        (1 + Polynomial.C (MvPolynomial.X l) * Polynomial.X) =
        (1 + Polynomial.C (x l) * Polynomial.X) from fun l => by simp [evx]]
    have hfib_prod : (∏ l : Fin n, (1 + Polynomial.C (x l) * Polynomial.X)) =
        ∏ z ∈ S1, (1 + Polynomial.C z * Polynomial.X) ^ q := by
      rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := S1) (g := x) (fun l _ => hx_mem l)]
      refine Finset.prod_congr rfl fun z hz => ?_
      rw [Finset.prod_congr rfl fun l hl => by rw [(Finset.mem_filter.mp hl).2], Finset.prod_const]
      simpa using congrArg (fun k => (1 + Polynomial.C z * Polynomial.X) ^ k) (hfib z hz)
    rw [hfib_prod, Finset.prod_pow, prod_one_add_roots_eq hm hS1_card hprod]
  have hevx_fac : ∀ i : Fin n,
      (1 + Polynomial.C (x i) * Polynomial.X) * evxP (G_erase i) =
        (1 - (-Polynomial.X) ^ m : K[X]) ^ q := fun i => by
    rw [← hevx_GPoly, hG_fac i, map_mul]; congr 1; simp [evxP, evx]
  have hevx_G1_lt : ∀ (i : Fin n) (k : ℕ), k < m → (evxP (G_erase i)).coeff k = (-x i) ^ k := by
    intro i k; induction k with
    | zero => intro _; have hc := congrArg (fun p : K[X] => p.coeff 0) (hevx_fac i)
              rw [add_mul, one_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul,
                Polynomial.coeff_X_mul_zero, mul_zero, add_zero,
                coeff_one_sub_neg_X_pow_pow hm (Nat.zero_le _), ite_eq_left rfl] at hc; simpa using hc
    | succ k ih =>
        intro hk; have hc := congrArg (fun p : K[X] => p.coeff (k + 1)) (hevx_fac i)
        rw [add_mul, one_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_mul, ih (by omega), coeff_one_sub_neg_X_pow_pow hm (by omega),
          ite_eq_right (Nat.succ_ne_zero k), ite_eq_right (by omega)] at hc
        rw [eq_neg_of_add_eq_zero_left hc, pow_succ']; ring
  have hpow_xm : ∀ i : Fin n, x i ^ m = 1 := fun i => hS1_pow (x i) (hx_mem i)
  have hm_eq : (m - 1) + 1 = m := Nat.sub_add_cancel hm
  have hpow_m : (-1 : K) ^ m = -((-1 : K) ^ (m - 1)) := by
    calc (-1 : K) ^ m = (-1 : K) ^ ((m - 1) + 1) := by rw [hm_eq]
      _ = (-1 : K) ^ (m - 1) * (-1) := pow_succ _ _
      _ = -((-1 : K) ^ (m - 1)) := by ring
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · rw [hderiv1 i m, show MvPolynomial.eval x ((G_erase i).coeff m) = (evxP (G_erase i)).coeff m by
      simp [evxP, evx]]
    have hc := congrArg (fun p : K[X] => p.coeff ((m - 1) + 1)) (hevx_fac i)
    rw [add_mul, one_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_mul, hevx_G1_lt i (m - 1) (by omega), hm_eq,
      coeff_one_sub_neg_X_pow_pow hm le_rfl, ite_eq_right (by omega), ite_eq_left rfl] at hc
    have hprod_x : x i * (-x i) ^ (m - 1) = (-1 : K) ^ (m - 1) := by
      have hx_neg : x i * (-x i) ^ (m - 1) = -((-x i) ^ m) := by
        calc x i * (-x i) ^ (m - 1) = -((-x i) * (-x i) ^ (m - 1)) := by ring
          _ = -((-x i) ^ m) := by rw [← pow_succ', hm_eq]
      rw [hx_neg, show (-x i) ^ m = (-1 : K) ^ m * x i ^ m by rw [← mul_pow, neg_one_mul],
        hpow_xm i, mul_one, hpow_m, neg_neg]
    have hsol : (evxP (G_erase i)).coeff m = -(q : K) * (-1 : K) ^ m - (-1 : K) ^ (m - 1) :=
      eq_sub_of_add_eq (by rw [← hprod_x]; exact hc)
    rw [hsol, Nat.cast_sub hq, hpow_m]; ring
  · rw [hderiv2 i j]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ↓reduceIte]
      have hevx_fac2 : (1 + Polynomial.C (x j) * Polynomial.X) * evxP (G_erase2 i j) =
          evxP (G_erase i) := by rw [hG_fac2 hij, map_mul]; congr 1; simp [evxP, evx]
      have hevx_G2 : ∀ k : ℕ, k < m → (evxP (G_erase2 i j)).coeff k =
          ∑ t ∈ Finset.range (k + 1), (-x i) ^ t * (-x j) ^ (k - t) := by
        intro k; induction k with
        | zero => intro _; have hc := congrArg (fun p : K[X] => p.coeff 0) hevx_fac2
                  rw [add_mul, one_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul,
                    Polynomial.coeff_X_mul_zero, mul_zero, add_zero, hevx_G1_lt i 0 hm] at hc
                  simpa using hc
        | succ k ih =>
            intro hk; have hc := congrArg (fun p : K[X] => p.coeff (k + 1)) hevx_fac2
            rw [add_mul, one_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul,
              Polynomial.coeff_X_mul, ih (by omega), hevx_G1_lt i (k + 1) hk] at hc
            have hsol : (evxP (G_erase2 i j)).coeff (k + 1) = (-x i) ^ (k + 1) +
                (-x j) * ∑ t ∈ Finset.range (k + 1), (-x i) ^ t * (-x j) ^ (k - t) :=
              (eq_sub_of_add_eq hc).trans (by ring)
            rw [hsol, Finset.mul_sum]
            conv_rhs =>
              rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, add_comm]
            congr 1; refine Finset.sum_congr rfl fun t ht => ?_
            have htk : t ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
            rw [show k + 1 - t = (k - t) + 1 by omega, pow_succ]; ring
      rw [show MvPolynomial.eval x ((G_erase2 i j).coeff (m - 1)) =
          (evxP (G_erase2 i j)).coeff (m - 1) by simp [evxP, evx], hevx_G2 (m - 1) (by omega), hm_eq]
      by_cases hxeq : x i = x j
      · rw [ite_eq_left hxeq]
        have hterm : ∀ t ∈ Finset.range m, (-x i) ^ t * (-x j) ^ (m - 1 - t) = (-x i) ^ (m - 1) :=
          fun t ht => by
            rw [← hxeq, ← pow_add, show t + (m - 1 - t) = m - 1 by have := Finset.mem_range.mp ht; omega]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      · rw [ite_eq_right hxeq]
        have hdiff : ((-x i) - (-x j)) *
            ∑ t ∈ Finset.range m, (-x i) ^ t * (-x j) ^ (m - 1 - t) = 0 := by
          have hmul : ((-x i) - (-x j)) *
              ∑ t ∈ Finset.range m, (-x i) ^ t * (-x j) ^ (m - 1 - t) =
              ∑ t ∈ Finset.range m,
                ((-x i) ^ (t + 1) * (-x j) ^ (m - (t + 1)) - (-x i) ^ t * (-x j) ^ (m - t)) := by
            rw [sub_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun t ht => ?_
            have htm := Finset.mem_range.mp ht
            rw [show m - t = (m - 1 - t) + 1 by omega,
              show m - (t + 1) = m - 1 - t by omega, pow_succ, pow_succ]; ring
          rw [hmul, Finset.sum_range_sub (fun t => (-x i) ^ t * (-x j) ^ (m - t)) m]
          simp only [Nat.sub_self, Nat.sub_zero, pow_zero, mul_one, one_mul]
          rw [show (-x i) ^ m = (-1 : K) ^ m * x i ^ m by rw [← mul_pow, neg_one_mul],
            show (-x j) ^ m = (-1 : K) ^ m * x j ^ m by rw [← mul_pow, neg_one_mul],
            hpow_xm i, hpow_xm j, sub_self]
        exact (mul_eq_zero.mp hdiff).resolve_left fun h => hxeq (neg_inj.mp (sub_eq_zero.mp h))

private theorem card_balanced_tuples (q m : ℕ) :
    (Finset.univ.filter fun f : Fin (q * m) → Fin m =>
      ∀ a : Fin m, (Finset.univ.filter fun i => f i = a).card = q).card =
      (q * m).factorial / (q.factorial ^ m) := by
  classical
  by_cases hm0 : m = 0
  · subst hm0; simp
  by_cases hq0 : q = 0
  · subst hq0; simp [Finset.filter_true_of_mem]
  let e : Fin q × Fin m ≃ Fin (q * m) := finProdFinEquiv
  let T := { f : Fin (q * m) → Fin m // ∀ a : Fin m, (Finset.univ.filter fun i => f i = a).card = q }
  let T' := Finset.univ.filter fun y : Fin q × Fin m → Fin m =>
    ∀ a : Fin m, (Finset.univ.filter fun p => y p = a).card = q
  let y_of : Equiv.Perm (Fin q × Fin m) → (Fin q × Fin m → Fin m) := fun σ p => (σ p).2
  let S' : Finset (Fin q × Fin m → Fin m) := Finset.univ.image y_of
  have hS'_eq_T' : S' = T' := by
    ext y; simp only [S', T', Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨σ, rfl⟩ a
      have himg : (Finset.univ.filter fun p : Fin q × Fin m => y_of σ p = a) =
          (Finset.univ.filter fun p : Fin q × Fin m => p.2 = a).image σ.symm := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, y_of, Finset.mem_image]
        exact ⟨fun h => ⟨σ p, h, by simp⟩,
          fun ⟨q', hq', h⟩ => by rw [← h, Equiv.apply_symm_apply]; exact hq'⟩
      rw [himg, Finset.card_image_of_injective _ σ.symm.injective]
      have him2 : (Finset.univ.filter fun p : Fin q × Fin m => p.2 = a) =
          Finset.univ.image (fun u : Fin q => (u, a)) := by ext ⟨u, b⟩; simp [eq_comm]
      rw [him2, Finset.card_image_of_injective _ (fun u₁ u₂ h => (Prod.mk.inj h).1)]; simp
    · intro hy
      have hidx : ∀ a : Fin m, Fin q ≃ { p : Fin q × Fin m // y p = a } := fun a =>
        Fintype.equivOfCardEq (by simpa [Fintype.card_subtype, Fintype.card_fin] using (hy a).symm)
      let π : Fin q × Fin m ≃ Fin q × Fin m :=
        (Equiv.prodComm (Fin q) (Fin m)).trans ((Equiv.sigmaEquivProd (Fin m) (Fin q)).symm.trans
          ((Equiv.sigmaCongrRight hidx).trans (Equiv.sigmaFiberEquiv y)))
      refine ⟨π.symm, funext fun p => ?_⟩
      have hp := congrArg π (π.apply_symm_apply p)
      have hpr : ∀ a u, y (π (u, a)) = a := fun a u => (hidx a u).2
      simpa [y_of] using (hpr (π.symm p).2 (π.symm p).1).symm.trans
        (congrArg y (π.apply_symm_apply p))
  have hfib_card : ∀ y ∈ S',
      (Finset.univ.filter fun σ : Equiv.Perm (Fin q × Fin m) => y_of σ = y).card =
        q.factorial ^ m := by
    intro y hy; obtain ⟨σ₀, _, rfl⟩ := Finset.mem_image.mp hy
    let bij : (Fin m → Equiv.Perm (Fin q)) ≃
        { σ : Equiv.Perm (Fin q × Fin m) // y_of σ = y_of σ₀ } :=
      { toFun := fun φ => ⟨(Equiv.prodCongrLeft φ) * σ₀, funext fun p => rfl⟩
        invFun := fun ⟨σ, hσ⟩ a =>
          { toFun := fun u => ((σ * σ₀.symm) (u, a)).1
            invFun := fun u => ((σ₀ * σ.symm) (u, a)).1
            left_inv := fun u => by
              have hs1 : ((σ * σ₀.symm) (u, a)).2 = a := by
                have h := congrFun hσ (σ₀.symm (u, a))
                simp only [y_of, Equiv.apply_symm_apply] at h
                simpa [Equiv.Perm.mul_apply] using h
              have hpt : (((σ * σ₀.symm) (u, a)).1, a) = (σ * σ₀.symm) (u, a) :=
                Prod.ext rfl hs1.symm
              have hid : (σ₀ * σ.symm) ((σ * σ₀.symm) (u, a)) = (u, a) := by
                simp [Equiv.Perm.mul_apply]
              rw [← hpt] at hid
              exact congrArg Prod.fst hid
            right_inv := fun u => by
              have hs2 : ((σ₀ * σ.symm) (u, a)).2 = a := by
                have h := (congrFun hσ (σ.symm (u, a))).symm
                simp only [y_of, Equiv.apply_symm_apply] at h
                simpa [Equiv.Perm.mul_apply] using h
              have hpt : (((σ₀ * σ.symm) (u, a)).1, a) = (σ₀ * σ.symm) (u, a) :=
                Prod.ext rfl hs2.symm
              have hid : (σ * σ₀.symm) ((σ₀ * σ.symm) (u, a)) = (u, a) := by
                simp [Equiv.Perm.mul_apply]
              rw [← hpt] at hid
              exact congrArg Prod.fst hid }
        left_inv := fun φ => funext fun a => Equiv.ext fun u => by
          simp [Equiv.Perm.mul_apply, Equiv.prodCongrLeft_apply]
        right_inv := fun ⟨σ, hσ⟩ => Subtype.ext (Equiv.ext fun p => by
          have hs : (σ p).2 = (σ₀ p).2 := congrFun hσ p
          refine Prod.ext ?_ hs.symm
          rw [Equiv.Perm.mul_apply, ← Prod.mk.eta (p := σ₀ p), Equiv.prodCongrLeft_apply]
          rw [Equiv.coe_fn_mk, Prod.mk.eta, Equiv.Perm.mul_apply, Equiv.symm_apply_apply]) }
    rw [← Fintype.card_subtype]
    simpa [Fintype.card_pi, Fintype.card_perm, Fintype.card_fin] using (Fintype.card_congr bij).symm
  have htotal : (q * m).factorial = S'.card * q.factorial ^ m := by
    have hpart := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := S') (f := y_of)
      (fun σ _ => Finset.mem_image_of_mem y_of (Finset.mem_univ σ))
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_congr e, Fintype.card_fin] at hpart
    rw [Finset.sum_congr rfl hfib_card, Finset.sum_const, nsmul_eq_mul] at hpart
    exact hpart
  have hT_eq_T' : (Finset.univ.filter fun f : Fin (q * m) → Fin m =>
      ∀ a : Fin m, (Finset.univ.filter fun i => f i = a).card = q).card = T'.card := by
    refine Finset.card_bij (fun f _ => f ∘ e) (fun f hf => ?_) (fun f₁ _ f₂ _ h => ?_)
      (fun y hy => ⟨y ∘ e.symm, ?_, by ext p; simp⟩)
    · rw [Finset.mem_filter] at hf ⊢; refine ⟨Finset.mem_univ _, fun a => ?_⟩
      have himg : (Finset.univ.filter fun p => (f ∘ e) p = a) =
          (Finset.univ.filter fun i => f i = a).image e.symm := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
          Finset.mem_image]
        exact ⟨fun h => ⟨e p, h, by simp⟩, fun ⟨i, hi, h⟩ => by subst h; simpa using hi⟩
      rw [himg, Finset.card_image_of_injective _ e.symm.injective]; exact hf.2 a
    · funext i; simpa using congrFun h (e.symm i)
    · rw [Finset.mem_filter] at hy ⊢; refine ⟨Finset.mem_univ _, fun a => ?_⟩
      have himg : (Finset.univ.filter fun i => (y ∘ e.symm) i = a) =
          (Finset.univ.filter fun p => y p = a).image e := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
          Finset.mem_image]
        exact ⟨fun h => ⟨e.symm i, h, by simp⟩, fun ⟨p, hp, h⟩ => by subst h; simpa using hp⟩
      rw [himg, Finset.card_image_of_injective _ e.injective]; exact hy.2 a
  rw [hT_eq_T', ← hS'_eq_T']
  exact (Nat.div_eq_of_eq_mul_left (pow_pos (Nat.factorial_pos q) m) htotal).symm

private theorem det_allOnes_sub_one_ne_zero {K : Type} [Field K] [CharZero K]
    {q : ℕ} (hq : 2 ≤ q) :
    (Matrix.of (fun u v : Fin q => if u = v then (0 : K) else 1)).det ≠ 0 := by
  let A : Matrix (Fin q) (Fin q) K := Matrix.of fun u v => if u = v then 0 else 1
  have hinj : Function.Injective A.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    let S : K := ∑ w : Fin q, v w
    have hvu : ∀ u : Fin q, v u = S := fun u => by
      have hu := congrFun hv u
      have hrow : (A *ᵥ v) u = S - v u := by
        simp only [A, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, zero_mul, one_mul]
        have hsplit : S = v u + ∑ w ∈ Finset.univ.erase u, v w :=
          (Finset.add_sum_erase Finset.univ v (Finset.mem_univ u)).symm
        have hsum : (∑ w : Fin q, if u = w then (0 : K) else v w) =
            ∑ w ∈ Finset.univ.erase u, v w := by
          rw [← Finset.add_sum_erase Finset.univ (fun w => if u = w then (0 : K) else v w)
            (Finset.mem_univ u), ite_eq_left rfl, zero_add]
          exact Finset.sum_congr rfl fun w hw => ite_eq_right (Finset.ne_of_mem_erase hw).symm
        rw [hsum, hsplit]; ring
      rw [hrow] at hu; exact (sub_eq_zero.mp hu).symm
    have hS : S = (q : K) * S := calc
      S = ∑ u : Fin q, v u := rfl
      _ = ∑ _ : Fin q, S := Finset.sum_congr rfl fun u _ => hvu u
      _ = (q : K) * S := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hq1_ne : (q : K) - 1 ≠ 0 := by
      have : ((q - 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
    have hS0 : S = 0 := (mul_eq_zero.mp (sub_eq_zero.mpr hS.symm |> fun h =>
      by calc ((q : K) - 1) * S = (q : K) * S - S := by ring
        _ = 0 := h)).resolve_left hq1_ne
    funext u; simp [hvu u, hS0]
  exact ((Matrix.isUnit_iff_isUnit_det A).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)).ne_zero

/-- **Strassen Single-Output Elementary Symmetric Polynomial Lower Bound (`strassen_esymm_single_lb`):**
Over any characteristic-zero field `F`, for any `q ≥ 2` and `m ≥ 1`, any well-formed single-output
arithmetic DAG `C : LinArithDAG F (q * m)` computing `esymm (Fin (q * m)) F (m + 1)` satisfies
`(q * m)! / (q!)^m ≤ 2 ^ (3 * C.multCost)` (Baur–Strassen gradient reduction + Hessian fiber count
at multiset permutations of `m`-th roots of unity). -/
theorem strassen_esymm_single_lb {F : Type} [Field F] [CharZero F] {q m : ℕ}
    (hq : 2 ≤ q) (hm : 1 ≤ m) (C : LinArithDAG F (q * m)) (hWF : C.WellFormed = true)
    (hEsymm : C.toMvPoly = MvPolynomial.esymm (Fin (q * m)) F (m + 1)) :
    (q * m).factorial / (q.factorial ^ m) ≤ 2 ^ (3 * C.multCost) := by
  classical
  have hbs := baur_strassen_reverse_gradient C hWF
  dsimp only at hbs
  have hd_spec := dropFirstOutput_spec (gradCircuit C) hbs.1
  set D := dropFirstOutput (gradCircuit C)
  have hmF : (m : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨S1, hS1_card, hS1_mem, hprod⟩ := exists_rootsOfUnity_finset F m hm hmF
  have hS1_pow : ∀ z ∈ S1, z ^ m = 1 := fun z hz => (hS1_mem z hz).1
  let e_S1 : Fin m ≃ S1 := (Fintype.equivOfCardEq (by simp [hS1_card])).symm
  let r : Fin m → AlgebraicClosure F := fun a => (e_S1 a).1
  have hr_inj : Function.Injective r := fun a₁ a₂ h => e_S1.injective (Subtype.ext h)
  have hr_mem : ∀ a : Fin m, r a ∈ S1 := fun a => (e_S1 a).2
  let Tfin := Finset.univ.filter fun f : Fin (q * m) → Fin m =>
    ∀ a : Fin m, (Finset.univ.filter fun i => f i = a).card = q
  let embed : (Fin (q * m) → Fin m) → (Fin (q * m) → AlgebraicClosure F) := fun f i => r (f i)
  have hembed_inj : Function.Injective embed := fun f₁ f₂ h => funext fun i => hr_inj (congrFun h i)
  let S : Finset (Fin (q * m) → AlgebraicClosure F) := Tfin.image embed
  have hS_card : S.card = (q * m).factorial / (q.factorial ^ m) := by
    rw [Finset.card_image_of_injective _ hembed_inj]
    exact card_balanced_tuples q m
  let ι : F →+* AlgebraicClosure F := algebraMap F (AlgebraicClosure F)
  have hIndep : ∀ (a₀ : F) (a : Fin (q * m) → F),
      MvPolynomial.C a₀ + ∑ i : Fin (q * m), MvPolynomial.C (a i) * D.toMvPolyVec i = 0 →
      a₀ = 0 ∧ a = 0 := by
    intro a₀ a ha
    refine linearIndependent_one_pderiv_esymm hq hm a₀ a ?_
    simpa [hd_spec.2.2.2, hbs.2.2.2.2.1, hEsymm] using ha
  let b : Fin (q * m) → AlgebraicClosure F := fun _ => -((q - 1 : ℕ) : AlgebraicClosure F) * (-1) ^ m
  have hD_out : ∀ i : Fin (q * m),
      MvPolynomial.map ι (D.toMvPolyVec i) =
        MvPolynomial.pderiv i (MvPolynomial.esymm (Fin (q * m)) (AlgebraicClosure F) (m + 1)) := by
    intro i
    rw [hd_spec.2.2.2 i, hbs.2.2.2.2.1 i, hEsymm, ← MvPolynomial.pderiv_map, MvPolynomial.map_esymm]
  let hfib_of : ∀ (f : Fin (q * m) → Fin m),
      (∀ a : Fin m, (Finset.univ.filter fun i => f i = a).card = q) →
      ∀ z ∈ S1, (Finset.univ.filter fun i : Fin (q * m) => embed f i = z).card = q := by
    intro f hf_bal z hz
    let a := e_S1.symm ⟨z, hz⟩
    have hfilt : (Finset.univ.filter fun i : Fin (q * m) => embed f i = z) =
        Finset.univ.filter fun i : Fin (q * m) => f i = a := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, embed, a]
      constructor
      · intro hi; exact e_S1.eq_symm_apply.mpr (Subtype.ext hi)
      · intro hi; rw [hi]; simp [r]
    rw [hfilt]
    exact hf_bal a
  have hS_eq : ∀ x ∈ S, D.evalRingVec ι x = b := by
    intro x hx
    obtain ⟨f, hfT, rfl⟩ := Finset.mem_image.mp hx
    have hev := (esymm_first_and_second_pderiv_eval (by omega) hm hS1_card hS1_pow hprod
      (embed f) (hfib_of f (Finset.mem_filter.mp hfT).2) (fun i => hr_mem (f i))).1
    ext i
    rw [← eval_map_toMvPolyVec ι D (embed f) i, hD_out i]
    exact hev i
  have hS_jac : ∀ x ∈ S,
      (Matrix.of (fun j i : Fin (q * m) =>
        MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.map ι (D.toMvPolyVec j))))).det ≠
        0 := by
    intro x hx
    obtain ⟨f, hfT, rfl⟩ := Finset.mem_image.mp hx
    have hf_bal := (Finset.mem_filter.mp hfT).2
    have hev2 := (esymm_first_and_second_pderiv_eval (by omega) hm hS1_card hS1_pow hprod
      (embed f) (hfib_of f hf_bal) (fun i => hr_mem (f i))).2
    have hidx_eqv : ∀ a : Fin m, Fin q ≃ { i : Fin (q * m) // f i = a } := fun a =>
      (Fintype.equivOfCardEq (by simpa [Fintype.card_subtype, Fintype.card_fin] using (hf_bal a).symm))
    let e_all : Fin m × Fin q ≃ Fin (q * m) :=
      (Equiv.sigmaEquivProd (Fin m) (Fin q)).symm.trans
        ((Equiv.sigmaCongrRight hidx_eqv).trans (Equiv.sigmaFiberEquiv f))
    let e_qm : Fin (q * m) ≃ Fin q × Fin m := e_all.symm.trans (Equiv.prodComm (Fin m) (Fin q))
    have he_f : ∀ a u, f (e_all (a, u)) = a := fun a u => (hidx_eqv a u).2
    let Bmat : Fin m → Matrix (Fin q) (Fin q) (AlgebraicClosure F) := fun a =>
      ((m : AlgebraicClosure F) * (-r a) ^ (m - 1)) •
        Matrix.of (fun u v : Fin q => if u = v then (0 : AlgebraicClosure F) else 1)
    let Mjac : Matrix (Fin (q * m)) (Fin (q * m)) (AlgebraicClosure F) := Matrix.of fun j i =>
      MvPolynomial.eval (embed f) (MvPolynomial.pderiv i (MvPolynomial.map ι (D.toMvPolyVec j)))
    have hreidx : Mjac.reindex e_qm e_qm = Matrix.blockDiagonal Bmat := by
      ext ⟨u₁, a₁⟩ ⟨u₂, a₂⟩
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, e_qm, Equiv.symm_trans_apply,
        Equiv.symm_symm, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk,
        Mjac, Matrix.of_apply, hD_out, hev2, Matrix.blockDiagonal_apply]
      by_cases ha : a₁ = a₂
      · subst ha
        simp only [↓reduceIte, Bmat, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
        have hx_r1 : embed f (e_all (a₁, u₁)) = r a₁ := by simp [embed, he_f]
        have hx_r2 : embed f (e_all (a₁, u₂)) = r a₁ := by simp [embed, he_f]
        have he_inj : (e_all (a₁, u₁) = e_all (a₁, u₂)) ↔ (u₁ = u₂) :=
          ⟨fun h => congrArg Prod.snd (e_all.injective h), fun h => by subst h; rfl⟩
        simp only [he_inj, hx_r1, hx_r2]
        split_ifs <;> ring
      · simp only [ha, ↓reduceIte]
        have hne_idx : e_all (a₁, u₁) ≠ e_all (a₂, u₂) :=
          fun h => ha (congrArg Prod.fst (e_all.injective h))
        have hne_x : embed f (e_all (a₁, u₁)) ≠ embed f (e_all (a₂, u₂)) := fun h => by
          have h' := hr_inj h
          rw [he_f, he_f] at h'
          exact ha h'
        rw [ite_eq_right hne_idx, ite_eq_right hne_x]
    have hdet_eq : Mjac.det = ∏ a : Fin m, (Bmat a).det := by
      rw [← Matrix.det_reindex_self e_qm Mjac, hreidx, Matrix.det_blockDiagonal]
    rw [show (Matrix.of fun j i => MvPolynomial.eval (embed f)
        (MvPolynomial.pderiv i (MvPolynomial.map ι (D.toMvPolyVec j)))) = Mjac from rfl, hdet_eq]
    refine Finset.prod_ne_zero_iff.mpr fun a _ => ?_
    dsimp only [Bmat]
    rw [Matrix.det_smul, Fintype.card_fin]
    have hmK : (m : AlgebraicClosure F) ≠ 0 := by
      intro h; exact hmF (ι.injective (by rw [map_natCast, h, map_zero]))
    have hr_ne0 : -r a ≠ 0 := neg_ne_zero.mpr (hS1_mem (r a) (hr_mem a)).2
    exact mul_ne_zero (pow_ne_zero q (mul_ne_zero hmK (pow_ne_zero _ hr_ne0)))
      (det_allOnes_sub_one_ne_zero hq)
  have hfib_le := circuit_simple_fibers_ext ι D hd_spec.1 hIndep b S hS_eq hS_jac
  rw [hS_card, hd_spec.2.2.1] at hfib_le
  exact hfib_le.trans (Nat.pow_le_pow_right (by omega) hbs.2.2.1)

private theorem two_pow_mul_factorial_le_double_factorial (m : ℕ) :
    2 ^ m * m.factorial ≤ (2 * m).factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
      calc 2 ^ (m + 1) * (m + 1).factorial
          = (2 * (m + 1) * 1) * (2 ^ m * m.factorial) := by
            rw [pow_succ, Nat.factorial_succ]; ring
        _ ≤ (2 * m + 2) * (2 * m + 1) * (2 * m).factorial :=
            Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) ih
        _ = (2 * (m + 1)).factorial := by
            rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
              Nat.factorial_succ, Nat.factorial_succ]; ring

private theorem half_pow_le_factorial (m : ℕ) :
    (m / 2) ^ (m - m / 2) ≤ m.factorial := by
  have hprod_id : ∀ k : ℕ, k.factorial = ∏ j ∈ Finset.range k, (j + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.factorial_succ, Finset.prod_range_succ, ih, mul_comm]
  have hsub : ∏ j ∈ Finset.Ico (m / 2) m, (j + 1) ≤ m.factorial := by
    rw [hprod_id m]
    exact Finset.prod_le_prod_of_subset_of_one_le
      (fun x hx => Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2) (fun _ _ _ => by omega)
  have hlow : (m / 2) ^ (m - m / 2) ≤ ∏ j ∈ Finset.Ico (m / 2) m, (j + 1) := by
    calc (m / 2) ^ (m - m / 2)
        = ∏ _ ∈ Finset.Ico (m / 2) m, (m / 2) := by rw [Finset.prod_const, Nat.card_Ico]
      _ ≤ ∏ j ∈ Finset.Ico (m / 2) m, (j + 1) :=
          Finset.prod_le_prod (fun j hj => by have := (Finset.mem_Ico.mp hj).1; omega)
  exact hlow.trans hsub

/-- **Unconditional `Ω(n log n)` Lower Bound for Elementary Symmetric Polynomial `esymm (m + 1)`
in `2 * m` Variables (`strassen_esymm_single_n_log_n`):**
Over any characteristic-zero field `F`, for any `m ≥ 2`, any well-formed single-output arithmetic
DAG `C : LinArithDAG F (2 * m)` computing `esymm (Fin (2 * m)) F (m + 1)` satisfies
`m! ≤ (2 * m)! / 2^m ≤ 2 ^ (3 * C.multCost)` and `(m - m / 2) * Real.logb 2 (m / 2 : ℕ) ≤ 3 * C.size`. -/
theorem strassen_esymm_single_n_log_n {F : Type} [Field F] [CharZero F] {m : ℕ}
    (hm : 2 ≤ m) (C : LinArithDAG F (2 * m)) (hWF : C.WellFormed = true)
    (hEsymm : C.toMvPoly = MvPolynomial.esymm (Fin (2 * m)) F (m + 1)) :
    m.factorial ≤ (2 * m).factorial / (2 ^ m) ∧
    (2 * m).factorial / (2 ^ m) ≤ 2 ^ (3 * C.multCost) ∧
    ((m - m / 2 : ℕ) : ℝ) * Real.logb 2 ((m / 2 : ℕ) : ℝ) ≤ 3 * (C.size : ℝ) := by
  have h1 : m.factorial ≤ (2 * m).factorial / (2 ^ m) :=
    (Nat.le_div_iff_mul_le (pow_pos (by omega) m)).mpr
      (by rw [mul_comm]; exact two_pow_mul_factorial_le_double_factorial m)
  have h2 := strassen_esymm_single_lb (by omega : 2 ≤ 2) (by omega : 1 ≤ m) C hWF hEsymm
  refine ⟨h1, h2, ?_⟩
  have hpow : (m / 2) ^ (m - m / 2) ≤ 2 ^ (3 * C.multCost) :=
    (half_pow_le_factorial m).trans (h1.trans h2)
  have hreal := nat_pow_le_two_pow_logb_real (by omega : 1 ≤ m / 2) hpow
  push_cast at hreal
  have hmc_sz : (3 : ℝ) * (C.multCost : ℝ) ≤ 3 * (C.size : ℝ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast C.multCost_le_size) (by norm_num)
  exact hreal.trans hmc_sz

end StrassenLowerBounds

end PNP.StrassenDegreeGeometrySuperlinearLB
