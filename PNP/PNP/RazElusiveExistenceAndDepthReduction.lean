/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ElusivePolynomialMapsCore
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.FieldTheory.Finite.Polynomial
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi

/-!
# Existence of Elusive Maps, Explicit Constructions, and Depth Consequences

This module proves that elusive polynomial maps (in the sense of Ran Raz, *Elusive Functions and
Lower Bounds for Arithmetic Circuits*, Theory of Computing 6(7):135–177, 2010) exist, gives
explicit constructions, and derives the resulting unconditional circuit lower bounds via the cut
lemmas of `PNP.ElusivePolynomialMapsCore`.

## Infinite fields: a dimension-counting annihilator argument

The core tool is `exists_annihilator`. Let `Γ : F^s → F^m` have degree `≤ r`, and consider a
finite family of exponent vectors `e d ∈ ℕ^m` of total degree `≤ k`. Each product
`∏ j, Γ_j ^ (e d j)` is a polynomial of degree `≤ k * r` in `s` variables. If the family has more
members than there are monomials of degree `≤ k * r` in `s` variables, linear algebra
(`LinearMap.ker_ne_bot_of_finrank_lt`) produces a nonzero coefficient vector `c` with
`∑ d, c d * ∏ j, Γ_j(y) ^ (e d j) = 0` for all `y`: a nonzero polynomial relation vanishing on the
image of `Γ`. If `f` is a curve `t ↦ f(t)` for which every such relation pulls back to a nonzero
univariate polynomial with *distinct exponents* (`coeffs_eq_zero_of_vanishing`), then the image of
`f` cannot lie in the image of `Γ` over an infinite field. This is
`isElusive_of_exponent_family`.

Instances:

1. **Kronecker curve (`kronecker_elusive`).** For all `s < m` and all `r`, the explicit curve
   `t ↦ (t ^ ((a + 1) ^ 0), …, t ^ ((a + 1) ^ (m - 1)))` with `a = (m * r + 1) ^ s` is
   `(s, r)`-elusive over every infinite field. Its degree is enormous; low-degree explicit
   elusive maps are exactly what Raz's lower-bound program needs and are **not** constructed here.
2. **Moment curve (`momentCurve_elusive`).** `t ↦ (t, t², …, t^m)` is `(s, 1)`-elusive for every
   `s < m`: its image lies in no affine subspace of dimension `< m`.
3. **Univariate degree barrier (`univariate_elusive_deg_gt_r`).** `t ↦ (t, t^{r+1})`
   (`powerPair_elusive`) and hence `t ↦ (t, t², …, t^{r+1})` are `(1, r)`-elusive.
4. **A correction.** The curve `t ↦ (1, t, …, t^{m-1})` with a constant first coordinate is
   **not** `(m - 1, 1)`-elusive (`momentCurve_with_constant_not_elusive`): it lies in the affine
   hyperplane `v_0 = 1`, which is the image of a degree-1 map in `m - 1` variables.

## Finite fields: cardinality

Over a finite field with `q` elements the image of any map `F^s → F^m` has at most `q^s` points.
Hence (`elusive_of_injective_finite`) any polynomial map with injective evaluation and `s < n` is
`(s, r)`-elusive for **every** `r`, e.g. the degree-1 coordinate embedding
(`exists_elusive_poly_map_finite`). Every function `F^n → F^m` is a polynomial map
(`exists_polyMap_of_fun`), and the number of functions arising from non-elusive maps is at most
`2^(q^m) * (q^s)^(q^n)` (`card_nonElusive_le`), out of `(q^m)^(q^n)` functions in total.

## Unconditional circuit consequences

`momentCurve_topSum_lb`: every `ΣΠ`/`ΣΠΣ`/`ΣΠΣΠ` (top-sum) circuit computing `(t, …, t^m)` has
top fan-in at least `m`. `kronecker_layered_lb`: every layered circuit with layers of degree
`≤ δ` and depth `≥ K` computing the Kronecker curve for `r = δ ^ (K - 1)` has size at least
`K * m`. `momentCurve_multCost_lb`: every straight-line circuit computing `t, t², …, t^m` uses at
least `m - 1` non-scalar multiplications, and `powCircuit_spec` shows this is attained.
-/

namespace PNP.RazElusiveExistenceAndDepthReduction

open MvPolynomial
open scoped BigOperators
open PNP.ElusivePolynomialMapsCore
open PNP.ElusivePolynomialMapsCore.PolyMap

variable {F : Type} [Field F]

/-! ## Section 1: Univariate polynomials with distinct exponents -/

/-- Over an infinite field, if `∑ d, c d * t ^ N d` vanishes for every `t` and the exponents
`N d` are pairwise distinct, then every coefficient `c d` is zero. -/
theorem coeffs_eq_zero_of_vanishing [Infinite F] {D : Type} [Fintype D] (N : D → ℕ)
    (hN : Function.Injective N) (c : D → F) (h : ∀ t : F, ∑ d, c d * t ^ N d = 0) : c = 0 := by
  classical
  set P : Polynomial F := ∑ d, Polynomial.C (c d) * Polynomial.X ^ N d with hP
  have hP0 : P = 0 := by
    apply Polynomial.funext
    intro t
    simp [hP, Polynomial.eval_finsetSum, h t]
  funext d0
  have hcoeff : P.coeff (N d0) = c d0 := by
    rw [hP, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single d0]
    · simp
    · intro d _ hd
      rw [ite_eq_right_iff]
      intro h'
      exact absurd (hN h'.symm) hd
    · intro h'
      exact absurd (Finset.mem_univ d0) h'
  rw [← hcoeff, hP0, Polynomial.coeff_zero]
  rfl

/-! ## Section 2: The annihilator lemma -/

/-- **Annihilator lemma.** Let `Γ : F^s → F^m` have degree `≤ r` and let `e : D → ℕ^m` be a finite
family of exponent vectors of total degree `≤ k`. If `E` contains every exponent vector of total
degree `≤ k * r` in `s` variables and `|E| < |D|`, then some nonzero coefficient vector
`c : D → F` satisfies `∑ d, c d * ∏ j, Γ_j(y) ^ (e d j) = 0` for every `y ∈ F^s`. -/
theorem exists_annihilator {s m r k : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    (e : D → Fin m → ℕ) (he : ∀ d, ∑ j, e d j ≤ k) (Γ : PolyMap F s m) (hΓ : Γ.DegLE r)
    (E : Finset (Fin s →₀ ℕ)) (hE : ∀ u : Fin s →₀ ℕ, (∑ i ∈ u.support, u i) ≤ k * r → u ∈ E)
    (hcard : E.card < Fintype.card D) :
    ∃ c : D → F, c ≠ 0 ∧ ∀ y : Fin s → F, ∑ d, c d * ∏ j, Γ.evalAt y j ^ e d j = 0 := by
  classical
  let G : D → MvPolynomial (Fin s) F := fun d => ∏ j, Γ j ^ e d j
  have hG : ∀ d, (G d).totalDegree ≤ k * r := by
    intro d
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ j, (Γ j ^ e d j).totalDegree ≤ ∑ j, e d j * r :=
          Finset.sum_le_sum fun j _ => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hΓ j))
      _ = (∑ j, e d j) * r := by rw [Finset.sum_mul]
      _ ≤ k * r := Nat.mul_le_mul_right _ (he d)
  let M : Matrix E D F := fun u d => (G d).coeff u.1
  have hker : LinearMap.ker (Matrix.mulVecLin M) ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    exact hcard
  obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).mp hker
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hc
  refine ⟨c, hc0, fun y => ?_⟩
  let Q : MvPolynomial (Fin s) F := ∑ d, C (c d) * G d
  have hQ : Q = 0 := by
    ext u
    refine (?_ : Q.coeff u = 0).trans (by simp)
    simp only [Q, coeff_sum, coeff_C_mul]
    by_cases hu : u ∈ E
    · have h1 := congrFun hc ⟨u, hu⟩
      simpa [Matrix.mulVec, dotProduct, M, mul_comm] using h1
    · have hdeg : k * r < ∑ i ∈ u.support, u i := by
        by_contra hle
        exact hu (hE u (Nat.le_of_not_lt hle))
      refine Finset.sum_eq_zero fun d _ => ?_
      rw [coeff_eq_zero_of_totalDegree_lt ((hG d).trans_lt hdeg), mul_zero]
  have h2 := congrArg (eval y) hQ
  simpa [Q, G, PolyMap.evalAt, map_sum, map_prod] using h2

/-- **Elusiveness from an exponent family.** Over an infinite field, a curve `f : F → F^m` is
`(s, r)`-elusive whenever there is a family of exponent vectors `e d` of total degree `≤ k`, with
more members than a set `E` covering all exponent vectors of degree `≤ k * r` in `s` variables,
such that each monomial `∏ j, f_j(t) ^ (e d j)` equals `t ^ N d` with pairwise distinct `N d`. -/
theorem isElusive_of_exponent_family [Infinite F] {s m r k : ℕ} {D : Type} [Fintype D]
    [DecidableEq D] (e : D → Fin m → ℕ) (he : ∀ d, ∑ j, e d j ≤ k)
    (E : Finset (Fin s →₀ ℕ)) (hE : ∀ u : Fin s →₀ ℕ, (∑ i ∈ u.support, u i) ≤ k * r → u ∈ E)
    (hcard : E.card < Fintype.card D) (f : PolyMap F 1 m) (N : D → ℕ)
    (hN : Function.Injective N)
    (hf : ∀ (t : F) (d : D), ∏ j, f.evalAt (fun _ => t) j ^ e d j = t ^ N d) :
    IsElusive f s r := by
  intro Γ hΓ hsub
  obtain ⟨c, hc0, hc⟩ := exists_annihilator e he Γ hΓ E hE hcard
  apply hc0
  apply coeffs_eq_zero_of_vanishing N hN c
  intro t
  obtain ⟨y, hy⟩ := hsub ⟨fun _ => t, rfl⟩
  have h1 := hc y
  rw [hy] at h1
  simpa [hf] using h1

/-! ## Section 3: Finite sets of exponent vectors -/

/-- All exponent vectors in `s` variables with every entry at most `B`. -/
noncomputable def boxFinset (s B : ℕ) : Finset (Fin s →₀ ℕ) :=
  (Finset.univ : Finset (Fin s → Fin (B + 1))).image
    fun e => Finsupp.equivFunOnFinite.symm fun i => (e i : ℕ)

/-- The box has at most `(B + 1) ^ s` elements. -/
theorem card_boxFinset_le (s B : ℕ) : (boxFinset s B).card ≤ (B + 1) ^ s := by
  refine Finset.card_image_le.trans ?_
  simp

/-- Every exponent vector of total degree `≤ B` lies in the box. -/
theorem mem_boxFinset {s B : ℕ} (u : Fin s →₀ ℕ) (hu : (∑ i ∈ u.support, u i) ≤ B) :
    u ∈ boxFinset s B := by
  classical
  have hle : ∀ i, u i ≤ B := by
    intro i
    by_cases hi : u i = 0
    · rw [hi]
      exact Nat.zero_le _
    · exact (Finset.single_le_sum (fun j _ => Nat.zero_le (u j))
        (Finsupp.mem_support_iff.mpr hi)).trans hu
  refine Finset.mem_image.mpr ⟨fun i => ⟨u i, Nat.lt_succ_of_le (hle i)⟩, Finset.mem_univ _, ?_⟩
  ext i
  simp

/-- The exponent vectors of total degree at most one: `0` and the unit vectors. -/
noncomputable def degOneFinset (s : ℕ) : Finset (Fin s →₀ ℕ) :=
  insert 0 ((Finset.univ : Finset (Fin s)).image fun i => Finsupp.single i 1)

/-- There are at most `s + 1` exponent vectors of total degree at most one. -/
theorem card_degOneFinset_le (s : ℕ) : (degOneFinset s).card ≤ s + 1 := by
  classical
  refine (Finset.card_insert_le _ _).trans ?_
  have h := Finset.card_image_le (s := (Finset.univ : Finset (Fin s)))
    (f := fun i => (Finsupp.single i 1 : Fin s →₀ ℕ))
  simp only [Finset.card_univ, Fintype.card_fin] at h
  omega

/-- Every exponent vector of total degree `≤ 1` is `0` or a unit vector. -/
theorem mem_degOneFinset {s : ℕ} (u : Fin s →₀ ℕ) (hu : (∑ i ∈ u.support, u i) ≤ 1) :
    u ∈ degOneFinset s := by
  classical
  by_cases h0 : u = 0
  · simp [degOneFinset, h0]
  · obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp h0
    have hi' : u i ≠ 0 := hi
    have hsupp : i ∈ u.support := Finsupp.mem_support_iff.mpr hi'
    have hpair : ∀ j, j ≠ i → u j ≠ 0 → u i + u j ≤ 1 := by
      intro j hji hj
      have hsub : ({i, j} : Finset (Fin s)) ⊆ u.support := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hsupp
        · rw [Finset.mem_singleton.mp hx]
          exact Finsupp.mem_support_iff.mpr hj
      have h1 := Finset.sum_le_sum_of_subset (f := fun x => u x) hsub
      rw [Finset.sum_pair (Ne.symm hji)] at h1
      exact h1.trans hu
    have hui : u i = 1 := by
      have h1 := (Finset.single_le_sum (fun j _ => Nat.zero_le (u j)) hsupp).trans hu
      omega
    have hu_eq : u = Finsupp.single i 1 := by
      ext j
      by_cases hji : j = i
      · subst hji
        simp [hui]
      · simp only [Finsupp.single_apply, Ne.symm hji, ↓reduceIte]
        by_contra hj
        have h1 := hpair j hji hj
        omega
    rw [hu_eq]
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)

/-! ## Section 4: Explicit elusive curves over infinite fields -/

/-- The Kronecker curve `t ↦ (t ^ ((a + 1) ^ j))_{j < m}`. -/
noncomputable def kroneckerMap (m a : ℕ) : PolyMap F 1 m :=
  fun j => X 0 ^ ((a + 1) ^ (j : ℕ))

/-- Counting inequality behind the Kronecker construction: with `a = (m * r + 1) ^ s` and
`s < m`, there are fewer monomials of degree `≤ m * a * r` in `s` variables (at most
`(m * a * r + 1) ^ s`) than exponent vectors in the box `{0, …, a}^m`. -/
theorem kronecker_count {m r s : ℕ} (hs : s < m) :
    (m * (m * r + 1) ^ s * r + 1) ^ s < ((m * r + 1) ^ s + 1) ^ m := by
  set a := (m * r + 1) ^ s with ha
  have h1 : m * a * r + 1 ≤ (m * r + 1) * (a + 1) := by
    have h2 : (m * r + 1) * (a + 1) = m * a * r + 1 + (m * r + a) := by ring
    omega
  calc (m * a * r + 1) ^ s ≤ ((m * r + 1) * (a + 1)) ^ s := Nat.pow_le_pow_left h1 s
    _ = a * (a + 1) ^ s := by rw [mul_pow, ha]
    _ < (a + 1) * (a + 1) ^ s :=
        Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self a) (by positivity)
    _ = (a + 1) ^ (s + 1) := by ring
    _ ≤ (a + 1) ^ m := Nat.pow_le_pow_right (Nat.succ_pos a) hs

/-- **Explicit `(s, r)`-elusive curves for every `s < m` and every `r` (`kronecker_elusive`).**
Over every infinite field, the Kronecker curve with base `a + 1 = (m * r + 1) ^ s + 1` is
`(s, r)`-elusive. -/
theorem kronecker_elusive [Infinite F] {m s : ℕ} (r : ℕ) (hs : s < m) :
    IsElusive (kroneckerMap (F := F) m ((m * r + 1) ^ s)) s r := by
  classical
  set a := (m * r + 1) ^ s with ha
  refine isElusive_of_exponent_family (D := Fin m → Fin (a + 1)) (k := m * a)
    (fun d j => (d j : ℕ)) ?_ (boxFinset s (m * a * r)) (fun u hu => mem_boxFinset u hu) ?_ _
    (fun d => (finFunctionFinEquiv d : ℕ)) ?_ ?_
  · intro d
    calc ∑ j, (d j : ℕ) ≤ ∑ _j : Fin m, a :=
          Finset.sum_le_sum fun j _ => Nat.lt_succ_iff.mp (d j).isLt
      _ = m * a := by simp
  · calc (boxFinset s (m * a * r)).card ≤ (m * a * r + 1) ^ s := card_boxFinset_le _ _
      _ < (a + 1) ^ m := kronecker_count hs
      _ = Fintype.card (Fin m → Fin (a + 1)) := by simp
  · intro d d' h
    exact finFunctionFinEquiv.injective (Fin.ext h)
  · intro t d
    simp only [PolyMap.evalAt, kroneckerMap, map_pow, eval_X]
    rw [finFunctionFinEquiv_apply, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← pow_mul, mul_comm]

/-- The moment curve `t ↦ (t, t², …, t^m)`. -/
noncomputable def momentCurve (m : ℕ) : PolyMap F 1 m :=
  fun j => X 0 ^ ((j : ℕ) + 1)

/-- **The moment curve is `(s, 1)`-elusive for every `s < m` (`momentCurve_elusive`).** Over an
infinite field its image lies in no image of a degree-1 map `F^s → F^m`, i.e. in no affine subspace
of dimension `s < m`. -/
theorem momentCurve_elusive [Infinite F] {m s : ℕ} (hs : s < m) :
    IsElusive (momentCurve (F := F) m) s 1 := by
  classical
  refine isElusive_of_exponent_family (D := Option (Fin m)) (k := 1)
    (fun d i => match d with
      | none => 0
      | some j => if i = j then 1 else 0) ?_ (degOneFinset s)
    (fun u hu => mem_degOneFinset u (by simpa using hu)) ?_ _
    (fun d => match d with
      | none => 0
      | some j => (j : ℕ) + 1) ?_ ?_
  · intro d
    cases d with
    | none => simp
    | some j => simp
  · calc (degOneFinset s).card ≤ s + 1 := card_degOneFinset_le s
      _ < m + 1 := Nat.succ_lt_succ hs
      _ = Fintype.card (Option (Fin m)) := by simp
  · intro d d' h
    cases d with
    | none =>
        cases d' with
        | none => rfl
        | some j' => simp at h
    | some j =>
        cases d' with
        | none => simp at h
        | some j' =>
            simp only [Nat.add_right_cancel_iff] at h
            exact congrArg some (Fin.ext h)
  · intro t d
    cases d with
    | none => simp
    | some j =>
        simp only [PolyMap.evalAt, momentCurve, map_pow, eval_X, pow_ite, pow_one, pow_zero]
        rw [Finset.prod_ite_eq' Finset.univ j]
        simp

/-- The pair `t ↦ (t, t^D)`. -/
noncomputable def powerPair (D : ℕ) : PolyMap F 1 2 :=
  fun j => X 0 ^ (if j = 0 then 1 else D)

private theorem powerPair_N_injective (r : ℕ) :
    Function.Injective fun p : Fin (r + 1) × Fin (r ^ 2 + 2) => (p.1 : ℕ) + (r + 1) * p.2 := by
  intro p q h
  simp only at h
  have hmod := congrArg (· % (r + 1)) h
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.1.isLt,
    Nat.mod_eq_of_lt q.1.isLt] at hmod
  have hdiv := congrArg (· / (r + 1)) h
  simp only [Nat.add_mul_div_left _ _ (Nat.succ_pos r), Nat.div_eq_of_lt p.1.isLt,
    Nat.div_eq_of_lt q.1.isLt, zero_add] at hdiv
  exact Prod.ext (Fin.ext hmod) (Fin.ext hdiv)

/-- **`(t, t^{r+1})` is `(1, r)`-elusive (`powerPair_elusive`).** Over an infinite field no pair of
univariate polynomials `(p(y), q(y))` of degree `≤ r` can cover all points `(t, t^{r+1})`. -/
theorem powerPair_elusive [Infinite F] (r : ℕ) : IsElusive (powerPair (F := F) (r + 1)) 1 r := by
  classical
  refine isElusive_of_exponent_family (D := Fin (r + 1) × Fin (r ^ 2 + 2)) (k := r + (r ^ 2 + 1))
    (fun p i => if i = 0 then (p.1 : ℕ) else (p.2 : ℕ)) ?_
    (boxFinset 1 ((r + (r ^ 2 + 1)) * r)) (fun u hu => mem_boxFinset u hu) ?_ _
    (fun p => (p.1 : ℕ) + (r + 1) * p.2) (powerPair_N_injective r) ?_
  · intro p
    have h1 := p.1.isLt
    have h2 := p.2.isLt
    simp [Fin.sum_univ_two]
    omega
  · calc (boxFinset 1 ((r + (r ^ 2 + 1)) * r)).card ≤ ((r + (r ^ 2 + 1)) * r + 1) ^ 1 :=
          card_boxFinset_le _ _
      _ < (r + 1) * (r ^ 2 + 2) := by ring_nf; omega
      _ = Fintype.card (Fin (r + 1) × Fin (r ^ 2 + 2)) := by simp
  · intro t p
    simp [Fin.prod_univ_two, PolyMap.evalAt, powerPair]
    ring

/-- **`(t, t², …, t^{r+1})` is `(1, r)`-elusive (`univariate_elusive_deg_gt_r`).** It contains
the coordinates `(t, t^{r+1})` of `powerPair_elusive`. -/
theorem univariate_elusive_deg_gt_r [Infinite F] (r : ℕ) :
    IsElusive (momentCurve (F := F) (r + 1)) 1 r := by
  refine elusive_coord_projection (fun j : Fin 2 => if j = 0 then 0 else Fin.last r) ?_
  have hEq : (momentCurve (F := F) (r + 1)).reindex
      (fun j : Fin 2 => if j = 0 then 0 else Fin.last r) = powerPair (r + 1) := by
    funext j
    fin_cases j <;> simp [PolyMap.reindex, momentCurve, powerPair]
  rw [hEq]
  exact powerPair_elusive r

/-- The curve `t ↦ (1, t, …, t^{m'})` with constant first coordinate. -/
noncomputable def momentCurveWithOne (m' : ℕ) : PolyMap F 1 (m' + 1) :=
  fun j => X 0 ^ (j : ℕ)

/-- **A constant coordinate kills elusiveness (`momentCurve_with_constant_not_elusive`).** The
curve `t ↦ (1, t, …, t^{m'})` lies in the affine hyperplane `v_0 = 1`, parametrized by the
degree-1 map `y ↦ (1, y_0, …, y_{m'-1})`; so it is **not** `(m', 1)`-elusive, although `m' < m' + 1`.
Compare `momentCurve_elusive`. -/
theorem momentCurve_with_constant_not_elusive (m' : ℕ) :
    ¬ IsElusive (momentCurveWithOne (F := F) m') m' 1 := by
  refine not_elusive_of_factor _ (Fin.cons (C 1) fun i => X i) ?_
    (fun t i => t 0 ^ ((i : ℕ) + 1)) ?_
  · intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp
    · simp [totalDegree_X]
  · intro t
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [PolyMap.evalAt, momentCurveWithOne]
    · simp [PolyMap.evalAt, momentCurveWithOne]

/-! ## Section 5: Finite fields -/

/-- **Finite-field cardinality criterion (`elusive_of_injective_finite`).** Over a finite field,
a polynomial map `F^n → F^m` with injective evaluation is `(s, r)`-elusive for every `s < n` and
every `r`: its image has `q^n` points, while every map from `F^s` has at most `q^s` values. -/
theorem elusive_of_injective_finite [Fintype F] {n m s : ℕ} (f : PolyMap F n m)
    (hinj : Function.Injective f.evalAt) (hs : s < n) (r : ℕ) : IsElusive f s r := by
  classical
  intro Γ _ hsub
  have hex : ∀ x, ∃ y, Γ.evalAt y = f.evalAt x := fun x => hsub ⟨x, rfl⟩
  choose g hg using hex
  have hginj : Function.Injective g := by
    intro x x' h
    apply hinj
    rw [← hg x, ← hg x', h]
  have hcard := Fintype.card_le_of_injective g hginj
  simp only [Fintype.card_fun, Fintype.card_fin] at hcard
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  exact absurd hcard (not_le.mpr (Nat.pow_lt_pow_right hq hs))

/-- The coordinate embedding `F^n → F^m` (`n ≤ m`), padding with zeros. -/
noncomputable def coordEmbed {n m : ℕ} (_hnm : n ≤ m) : PolyMap F n m :=
  fun j => if h : (j : ℕ) < n then X ⟨j, h⟩ else 0

/-- The coordinate embedding has degree at most one. -/
theorem coordEmbed_degLE {n m : ℕ} (hnm : n ≤ m) : (coordEmbed (F := F) hnm).DegLE 1 := by
  intro j
  unfold coordEmbed
  split_ifs <;> simp [totalDegree_X]

/-- The coordinate embedding is injective. -/
theorem coordEmbed_injective {n m : ℕ} (hnm : n ≤ m) :
    Function.Injective (coordEmbed (F := F) hnm).evalAt := by
  intro x x' h
  funext i
  have h1 := congrFun h (Fin.castLE hnm i)
  simpa [PolyMap.evalAt, coordEmbed] using h1

/-- **Explicit elusive maps over finite fields (`exists_elusive_poly_map_finite`).** Over every
finite field and for all `s < n ≤ m`, there is a degree-1 polynomial map `F^n → F^m` that is
`(s, r)`-elusive for every `r`. -/
theorem exists_elusive_poly_map_finite [Fintype F] {n m s : ℕ} (hs : s < n) (hnm : n ≤ m) :
    ∃ f : PolyMap F n m, f.DegLE 1 ∧ ∀ r, IsElusive f s r :=
  ⟨coordEmbed hnm, coordEmbed_degLE hnm,
    fun r => elusive_of_injective_finite _ (coordEmbed_injective hnm) hs r⟩

/-- A non-elusive map over a finite field with `q` elements has at most `q^s` image points. -/
theorem not_elusive_image_card_le [Fintype F] [DecidableEq F] {n m s r : ℕ} (f : PolyMap F n m)
    (h : ¬ IsElusive f s r) :
    (Finset.univ.image f.evalAt).card ≤ Fintype.card F ^ s := by
  classical
  unfold IsElusive at h
  push Not at h
  obtain ⟨Γ, _, hsub⟩ := h
  have hsub' : Finset.univ.image f.evalAt ⊆ Finset.univ.image Γ.evalAt := by
    intro v hv
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨y, hy⟩ := hsub ⟨x, rfl⟩
    exact Finset.mem_image.mpr ⟨y, Finset.mem_univ _, hy⟩
  calc (Finset.univ.image f.evalAt).card ≤ (Finset.univ.image Γ.evalAt).card :=
        Finset.card_le_card hsub'
    _ ≤ (Finset.univ : Finset (Fin s → F)).card := Finset.card_image_le
    _ = Fintype.card F ^ s := by simp

/-- Over a finite field every function `F^n → F^m` is computed by a polynomial map. -/
theorem exists_polyMap_of_fun [Fintype F] {n m : ℕ} (g : (Fin n → F) → (Fin m → F)) :
    ∃ f : PolyMap F n m, f.evalAt = g := by
  have h : ∀ j : Fin m, ∃ p : MvPolynomial (Fin n) F, ∀ x, eval x p = g x j := by
    intro j
    have hmem : (fun x => g x j) ∈ Submodule.map (evalₗ F (Fin n))
        (restrictDegree (Fin n) F (Fintype.card F - 1)) := by
      rw [map_restrict_dom_evalₗ]
      trivial
    obtain ⟨p, _, hp⟩ := hmem
    exact ⟨p, fun x => congrFun hp x⟩
  choose f hf using h
  exact ⟨f, funext fun x => funext fun j => hf j x⟩

/-- At most `2^|Y| * K^|X|` functions `X → Y` have an image with at most `K` points. -/
theorem card_small_image_le {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (K : ℕ) :
    (Finset.univ.filter fun g : X → Y => (Finset.univ.image g).card ≤ K).card ≤
      2 ^ Fintype.card Y * K ^ Fintype.card X := by
  classical
  let P : Finset (Finset Y) := (Finset.univ : Finset Y).powerset.filter fun S => S.card ≤ K
  have hsub : (Finset.univ.filter fun g : X → Y => (Finset.univ.image g).card ≤ K) ⊆
      P.biUnion fun S => Fintype.piFinset fun _ => S := by
    intro g hg
    have hg' := (Finset.mem_filter.mp hg).2
    refine Finset.mem_biUnion.mpr ⟨Finset.univ.image g, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hg'⟩
    · exact Fintype.mem_piFinset.mpr fun x => Finset.mem_image_of_mem g (Finset.mem_univ x)
  calc _ ≤ (P.biUnion fun S => Fintype.piFinset fun _ => S).card := Finset.card_le_card hsub
    _ ≤ ∑ S ∈ P, (Fintype.piFinset fun _ : X => S).card := Finset.card_biUnion_le
    _ ≤ ∑ _S ∈ P, K ^ Fintype.card X := by
        refine Finset.sum_le_sum fun S hS => ?_
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ]
        exact Nat.pow_le_pow_left (Finset.mem_filter.mp hS).2 _
    _ = P.card * K ^ Fintype.card X := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 2 ^ Fintype.card Y * K ^ Fintype.card X := by
        refine Nat.mul_le_mul_right _ ?_
        calc P.card ≤ (Finset.univ : Finset Y).powerset.card := Finset.card_filter_le _ _
          _ = 2 ^ Fintype.card Y := by rw [Finset.card_powerset, Finset.card_univ]

open scoped Classical in
/-- **Almost all maps over a finite field are elusive (`card_nonElusive_le`).** Over a field with
`q` elements, at most `2^(q^m) * (q^s)^(q^n)` of the `(q^m)^(q^n)` functions `F^n → F^m` arise from
polynomial maps that are not `(s, r)`-elusive. (Every function arises from some polynomial map, by
`exists_polyMap_of_fun`.) -/
theorem card_nonElusive_le [Fintype F] [DecidableEq F] {n m : ℕ} (s r : ℕ) :
    (Finset.univ.filter fun g : (Fin n → F) → (Fin m → F) =>
        ∃ f : PolyMap F n m, f.evalAt = g ∧ ¬ IsElusive f s r).card ≤
      2 ^ (Fintype.card F ^ m) * (Fintype.card F ^ s) ^ (Fintype.card F ^ n) ∧
    Fintype.card ((Fin n → F) → (Fin m → F)) = (Fintype.card F ^ m) ^ (Fintype.card F ^ n) := by
  classical
  refine ⟨?_, by simp⟩
  have hsub : (Finset.univ.filter fun g : (Fin n → F) → (Fin m → F) =>
        ∃ f : PolyMap F n m, f.evalAt = g ∧ ¬ IsElusive f s r) ⊆
      Finset.univ.filter fun g : (Fin n → F) → (Fin m → F) =>
        (Finset.univ.image g).card ≤ Fintype.card F ^ s := by
    intro g hg
    obtain ⟨f, hfg, hf⟩ := (Finset.mem_filter.mp hg).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [← hfg]
    exact not_elusive_image_card_le f hf
  refine (Finset.card_le_card hsub).trans ?_
  have h := card_small_image_le (X := Fin n → F) (Y := Fin m → F) (Fintype.card F ^ s)
  simpa using h

/-! ## Section 6: Unconditional circuit consequences -/

/-- **Top fan-in lower bound for the moment curve (`momentCurve_topSum_lb`).** Over an infinite
field, every top-sum circuit (`ΣΠ`, `ΣΠΣ`, `ΣΠΣΠ`, …) computing `t ↦ (t, …, t^m)` has top fan-in
at least `m`. -/
theorem momentCurve_topSum_lb [Infinite F] {m k : ℕ} (Φ : TopSumCircuit F 1 m k)
    (hf : ∀ x, Φ.evalAt x = (momentCurve (F := F) m).evalAt x) : m ≤ k := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · omega
  · have h := topSum_fanin_gt Φ hf (momentCurve_elusive (F := F) (Nat.sub_lt hm Nat.one_pos))
    omega

/-- **Depth-size tradeoff for the Kronecker curve (`kronecker_layered_lb`).** Over an infinite
field, let `δ ≥ 1`, `K ≥ 1`, and `r = δ ^ (K - 1)`. Every layered circuit with layers of degree
`≤ δ` and depth `≥ K` computing the `(m - 1, r)`-elusive Kronecker curve has each of its top `K`
layers of width at least `m`, hence size at least `K * m`. -/
theorem kronecker_layered_lb [Infinite F] {m δ K : ℕ} (hm : 0 < m) (hδ : 1 ≤ δ)
    (Cc : LayeredCircuit F 1 m) (hC : Cc.LayerDegLE δ) (hK : K ≤ Cc.depth)
    (hf : ∀ x, Cc.evalAt x =
      (kroneckerMap (F := F) m ((m * δ ^ (K - 1) + 1) ^ (m - 1))).evalAt x) :
    K * m ≤ Cc.size := by
  have he := kronecker_elusive (F := F) (δ ^ (K - 1)) (Nat.sub_lt hm Nat.one_pos)
  have h := layered_size_lb Cc hC hδ hf hK he
  rwa [Nat.sub_add_cancel hm] at h

/-! ## Section 7: Non-scalar multiplications for all powers of `t` -/

/-- **Multiplication lower bound for all powers (`momentCurve_multCost_lb`).** Over an infinite
field, every straight-line circuit computing `t, t², …, t^m` uses at least `m - 1` non-scalar
multiplications: by `circuit_mult_cut` its outputs lie in the image of a degree-1 map in
`1 + multCost` variables, while the moment curve is `(m - 1, 1)`-elusive. -/
theorem momentCurve_multCost_lb [Infinite F] {m : ℕ}
    (G : PNP.BaurStrassenReverseGradientCore.MultiOutLinArithDAG F 1 m)
    (hf : ∀ j, G.toMvPolyVec j = momentCurve (F := F) m j) : m - 1 ≤ G.multCost := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · omega
  · have h := (circuit_mult_cut G hf).2 (momentCurve_elusive (F := F) (Nat.sub_lt hm Nat.one_pos))
    omega

open PNP.BaurStrassenReverseGradientCore in
/-- Gates computing `t, t², …, t^{k+1}` by repeatedly multiplying by `t` (wire `0`). -/
def powGates : ℕ → List (LinArithGate F 1)
  | 0 => [.var 0]
  | k + 1 => powGates k ++ [.mul k 0]

omit [Field F] in
open PNP.BaurStrassenReverseGradientCore in
/-- `powGates k` has `k + 1` gates. -/
theorem powGates_length (k : ℕ) : (powGates (F := F) k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [powGates, ih]

omit [Field F] in
open PNP.BaurStrassenReverseGradientCore in
/-- `powGates k` uses exactly `k` non-scalar multiplications. -/
theorem countMulGates_powGates (k : ℕ) : countMulGates (powGates (F := F) k) = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [powGates, countMulGates_append, ih, countMulGates, LinArithGate.mulWeight]

open PNP.BaurStrassenReverseGradientCore in
/-- Wire `i ≤ k` of `powGates k` computes `t ^ (i + 1)`. -/
theorem powGates_wire (k : ℕ) :
    ∀ i ≤ k, (evalLinWires (C : F → MvPolynomial (Fin 1) F) X (powGates k)).getD i 0 =
      X 0 ^ (i + 1) := by
  induction k with
  | zero =>
      intro i hi
      obtain rfl : i = 0 := by omega
      simp [powGates, evalLinWires, LinArithGate.evalStep]
  | succ k ih =>
      intro i hi
      show (evalLinWires (C : F → MvPolynomial (Fin 1) F) X (powGates k ++ [.mul k 0])).getD i 0 = _
      rcases Nat.lt_or_ge i (k + 1) with h | h
      · rw [evalLinWires_getD_append_left _ _ _ _ (by rw [powGates_length]; exact h)]
        exact ih i (by omega)
      · obtain rfl : i = k + 1 := by omega
        have hl := powGates_length (F := F) k
        rw [← hl, evalLinWires_getD_snoc_self]
        simp only [LinArithGate.evalStep]
        rw [hl, ih k le_rfl, ih 0 (Nat.zero_le _)]
        ring

open PNP.BaurStrassenReverseGradientCore in
/-- The repeated-multiplication circuit for `t, t², …, t^{m+1}`. -/
def powCircuit (m : ℕ) : MultiOutLinArithDAG F 1 (m + 1) where
  gates := powGates m
  outputs := fun j => j

open PNP.BaurStrassenReverseGradientCore in
/-- **The bound `m - 1` is attained (`powCircuit_spec`).** `powCircuit m` computes
`t, t², …, t^{m+1}` with exactly `m` non-scalar multiplications, matching
`momentCurve_multCost_lb` for `m + 1` outputs. -/
theorem powCircuit_spec (m : ℕ) :
    (powCircuit (F := F) m).multCost = m ∧
    ∀ j, (powCircuit (F := F) m).toMvPolyVec j = momentCurve (F := F) (m + 1) j := by
  refine ⟨countMulGates_powGates m, fun j => ?_⟩
  exact powGates_wire m j (Nat.lt_succ_iff.mp j.isLt)

end PNP.RazElusiveExistenceAndDepthReduction
