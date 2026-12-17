/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.DashG09MixingBasisDenominatorCore

/-!
# Mixing Inequalities: The Mixed-Integer Mixing Closure Is a Polyhedron

This module proves Theorem 4.6 of Sanjeeb Dash and Oktay Günlük, *"On Mixing Inequalities: Rank,
Closure, and Cutting-Plane Proofs"*, *SIAM Journal on Optimization* **20**(2):1090–1109 (2009),
`doi:10.1137/080735473`: for every rational system `A x ≥ b` and every set `I` of integer
variables, the elementary mixing closure `mixingClosure I A b` is a rational polyhedron.

The proof has three steps.

* `theorem4_4_mix1_bounded_terms` and `corollary4_5_mix2_bounded_terms` bound the number of terms
  of a violated mixing inequality.
* `exists_bounded_mixSepSol`, a mixed-integer analogue of Lemma 4.1, subtracts integral
  generators of the recession cone of the separation problem. This keeps every `β_k` and does not
  decrease the violation, and it confines the integer data `(α, θ)` to a finite box. The paper
  instead appeals to the finiteness of the vertices of an integer hull (Meyer's theorem).
* For fixed `(t, α, θ)` the separation problem is a linear program over a pointed polyhedron, so
  its finitely many vertices give finitely many inequalities that are affine in the point `x`.

Positive scaling of `(A, b)` does not change the closure (`mixingClosure_smul_eq`), so rational
data reduces to integer data.
-/

set_option autoImplicit false

open scoped BigOperators Matrix Pointwise
open PNP.RationalPolyhedronBitSizeCore
open PNP.FaenzaK08ExtendedFormulationCore
open PNP.DashG09MixingRankAndMIRProofCore
open PNP.DashG09MixingViolationAndMIRProofsCore
open PNP.DashG09MixingBoundsAndProofLengthCore
open PNP.DashG09MixingSplitAndPureClosureCore
open PNP.DashG09MixingBasisDenominatorCore

namespace PNP.DashG09MixingClosurePolyhedralTheorem

/-! ## Section 1: Finitely Many Vertices -/

section Vertices

variable {ι : Type*} [Fintype ι]

/-- Vertices of the polyhedron `{X | ∀ g ∈ L, g.1 ⬝ᵥ X ≤ g.2}`. -/
def listVertices (L : List ((ι → ℚ) × ℚ)) : Set (ι → ℚ) :=
  {X | (∀ g ∈ L, g.1 ⬝ᵥ X ≤ g.2) ∧
    ∀ d : ι → ℚ, (∀ g ∈ L, g.1 ⬝ᵥ X = g.2 → g.1 ⬝ᵥ d = 0) → d = 0}

/-- A polyhedron given by finitely many inequalities has finitely many vertices: a vertex is
determined by the set of inequalities that are tight at it. -/
theorem listVertices_finite (L : List ((ι → ℚ) × ℚ)) : (listVertices L).Finite := by
  classical
  let f : (ι → ℚ) → Finset ((ι → ℚ) × ℚ) := fun X => L.toFinset.filter fun g => g.1 ⬝ᵥ X = g.2
  have himg : (f '' listVertices L).Finite :=
    (L.toFinset.powerset.finite_toSet).subset fun _ ⟨X, _, hX⟩ => by
      rw [← hX]; exact Finset.mem_coe.mpr (Finset.mem_powerset.mpr (Finset.filter_subset _ _))
  refine himg.of_finite_image fun X hX Y hY hXY => ?_
  have hsub : X - Y = 0 := hX.2 (X - Y) fun g hg htight => by
    have hgY : g ∈ f Y := by
      rw [← hXY]; exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hg, htight⟩
    have htY : g.1 ⬝ᵥ Y = g.2 := (Finset.mem_filter.mp hgY).2
    rw [dotProduct_sub, htight, htY, sub_self]
  exact sub_eq_zero.mp hsub

end Vertices

/-! ## Section 2: Vertex Inequalities -/

section VertexInequalities

/-- Mixing coefficient of row `k`: `β_k - β_{k-1}`, with `β_0` (Type I) or `β_0 + 1 - β_last`
(Type II) in row `0`. -/
def mixCoeff {t : ℕ} (ty : Bool) (ht : 0 < t) (β : Fin t → ℚ) (k : Fin t) : ℚ :=
  if k.val = 0 then (bif ty then β k else β k + 1 - β ⟨t - 1, Nat.sub_lt ht Nat.zero_lt_one⟩)
  else β k - β ⟨k.val - 1, by omega⟩

/-- The inequality `lpObj ty ht A b α θ x X ≤ 0`, written as an affine inequality in `x`. -/
def vertexIneq {m n t : ℕ} (ty : Bool) (ht : 0 < t) (A : Matrix (Fin m) (Fin n) ℤ)
    (b : Fin m → ℤ) (α : Fin t → Fin n → ℤ) (θ : Fin t → ℤ) (X : MixVar t m → ℚ) : LinIneq n :=
  ⟨-((intMatToRat A)ᵀ *ᵥ getDel X +
      ∑ k : Fin t, mixCoeff ty ht (lpBeta b θ X) k • fun i => (α k i : ℚ)),
    -(lpBeta b θ X ⟨t - 1, Nat.sub_lt ht Nat.zero_lt_one⟩ + getDel X ⬝ᵥ intVecToRat b +
      ∑ k : Fin t, mixCoeff ty ht (lpBeta b θ X) k * (θ k : ℚ))⟩

private theorem sum_step_split {t : ℕ} (ht : 0 < t) (c0 : ℚ) (β f : Fin t → ℚ) :
    (∑ k : Fin t, (if k.val = 0 then c0 else β k - β ⟨k.val - 1, by omega⟩) * f k) =
      c0 * f ⟨0, ht⟩ + ∑ k : Fin t,
        if k.val = 0 then 0 else (β k - β ⟨k.val - 1, by omega⟩) * f k := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, ht⟩ : Fin t)),
    ← Finset.add_sum_erase Finset.univ
      (fun k : Fin t => if k.val = 0 then 0 else (β k - β ⟨k.val - 1, by omega⟩) * f k)
      (Finset.mem_univ (⟨0, ht⟩ : Fin t))]
  simp only [↓reduceIte, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k.val ≠ 0 := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
  simp [hk']

/-- The vertex inequality evaluates to the separation objective. -/
theorem vertexIneq_eval {m n t : ℕ} (ty : Bool) (ht : 0 < t) (A : Matrix (Fin m) (Fin n) ℤ)
    (b : Fin m → ℤ) (α : Fin t → Fin n → ℤ) (θ : Fin t → ℤ) (X : MixVar t m → ℚ)
    (x : Fin n → ℚ) :
    (vertexIneq ty ht A b α θ X).coeff ⬝ᵥ x - (vertexIneq ty ht A b α θ X).rhs =
      lpObj ty ht A b α θ x X := by
  have hdel : getDel X ⬝ᵥ (intMatToRat A *ᵥ x - intVecToRat b) =
      ((intMatToRat A)ᵀ *ᵥ getDel X) ⬝ᵥ x - getDel X ⬝ᵥ intVecToRat b := by
    rw [transpose_mulVec_dot]
    simp only [dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  have hsum : (∑ k : Fin t, mixCoeff ty ht (lpBeta b θ X) k • fun i => (α k i : ℚ)) ⬝ᵥ x -
      ∑ k : Fin t, mixCoeff ty ht (lpBeta b θ X) k * (θ k : ℚ) =
      ∑ k : Fin t, mixCoeff ty ht (lpBeta b θ X) k * ((fun i => (α k i : ℚ)) ⬝ᵥ x - θ k) := by
    rw [sum_dotProduct, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_dotProduct, smul_eq_mul]
    ring
  have hmc : ∀ k, mixCoeff ty ht (lpBeta b θ X) k = (if k.val = 0 then
      (bif ty then lpBeta b θ X ⟨0, ht⟩ else
        lpBeta b θ X ⟨0, ht⟩ + 1 - lpBeta b θ X ⟨t - 1, Nat.sub_lt ht Nat.zero_lt_one⟩)
      else lpBeta b θ X k - lpBeta b θ X ⟨k.val - 1, by omega⟩) := fun k => by
    unfold mixCoeff
    split_ifs with hk
    · have : k = ⟨0, ht⟩ := Fin.ext hk
      subst this; rfl
    · rfl
  have hcoeff : (vertexIneq ty ht A b α θ X).coeff ⬝ᵥ x - (vertexIneq ty ht A b α θ X).rhs =
      lpBeta b θ X ⟨t - 1, Nat.sub_lt ht Nat.zero_lt_one⟩ -
        getDel X ⬝ᵥ (intMatToRat A *ᵥ x - intVecToRat b) -
        ∑ k : Fin t, mixCoeff ty ht (lpBeta b θ X) k * ((fun i => (α k i : ℚ)) ⬝ᵥ x - θ k) := by
    simp only [vertexIneq, neg_dotProduct, add_dotProduct]
    linarith
  rw [hcoeff]
  simp only [hmc]
  rw [sum_step_split ht]
  cases ty
  · simp only [lpObj, MixSepSol.mixObj, Bool.cond_false, MixSepSol.mix2Obj, solOf]
    rw [sub_add_eq_sub_sub]
  · simp only [lpObj, MixSepSol.mixObj, Bool.cond_true, MixSepSol.mix1Obj, solOf]
    rw [sub_add_eq_sub_sub]

end VertexInequalities

/-! ## Section 3: Positive Scaling of the System `A x ≥ b` -/

section Scaling

/-- Scaling `A` by `c` and then multiplying by `Aᵀ` equals multiplying by `Aᵀ` after scaling. -/
private theorem transpose_smul_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (c : ℚ)
    (v : Fin m → ℚ) : (c • A)ᵀ *ᵥ v = Aᵀ *ᵥ (c • v) := by
  rw [Matrix.transpose_smul, Matrix.smul_mulVec, Matrix.mulVec_smul]

/-- Moving a scalar from the right factor of a dot product to the left factor. -/
private theorem dotProduct_smul_right {m : ℕ} (v b : Fin m → ℚ) (c : ℚ) :
    v ⬝ᵥ (c • b) = (c • v) ⬝ᵥ b := by
  rw [dotProduct_smul, smul_dotProduct]

/-- Scaling `A x ≥ b` by a positive constant does not change its solution set. -/
theorem gePoly_smul_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) {c : ℚ}
    (hc : 0 < c) : gePoly (c • A) (c • b) = gePoly A b := by
  ext x
  simp only [gePoly, Set.mem_ofPred_eq, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    mul_le_mul_iff_right₀ hc]

/-- A multiplier is admissible for `c • A` exactly when its `c`-multiple is admissible for `A`. -/
private theorem isMirMultiplier_smul_iff {m n : ℕ} (I : Finset (Fin n))
    (A : Matrix (Fin m) (Fin n) ℚ) (c : ℚ) (lam : Fin m → ℚ) :
    IsMirMultiplier I (c • A) lam ↔ IsMirMultiplier I A (c • lam) := by
  simp only [IsMirMultiplier, transpose_smul_mulVec]

/-- `Λ` is a mixing matrix for the scaled system `(c • A, c • b)` exactly when `c • Λ` is a mixing
matrix for `(A, b)`. -/
theorem isMixingMatrix_smul_iff {m n t : ℕ} (I : Finset (Fin n))
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (c : ℚ) (Λ : Fin t → Fin m → ℚ) :
    IsMixingMatrix I (c • A) (c • b) Λ ↔ IsMixingMatrix I A b (c • Λ) := by
  simp only [IsMixingMatrix, isMirMultiplier_smul_iff, dotProduct_smul_right, Pi.smul_apply]

/-- Scaling all multipliers by a nonnegative constant scales the shared `δ` vector by it. -/
theorem mixingDelta_smul {m t : ℕ} (ht : 0 < t) (Λ : Fin t → Fin m → ℚ) {c : ℚ}
    (hc : 0 ≤ c) : mixingDelta ht (c • Λ) = c • mixingDelta ht Λ := by
  funext j
  simp only [mixingDelta, Pi.smul_apply, smul_eq_mul]
  rw [Finset.apply_sup'_eq_sup'_comp _ (fun x => c * x)
    (fun x y => mul_max_of_nonneg x y hc)]
  refine Finset.sup'_congr _ rfl fun k _ => ?_
  simp only [Function.comp_apply, DashG09MixingRankAndMIRProofCore.posPart, ← mul_neg,
    mul_max_of_nonneg _ _ hc, mul_zero]

/-- The Type I mixing inequality of `Λ` for `(c • A, c • b)` is the Type I mixing inequality of
`c • Λ` for `(A, b)`, for any `c ≥ 0`. -/
theorem mix1GenIneq_smul {m n t : ℕ} (ht : 0 < t) (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (Λ : Fin t → Fin m → ℚ) {c : ℚ} (hc : 0 ≤ c) :
    mix1GenIneq ht (c • A) (c • b) Λ = mix1GenIneq ht A b (c • Λ) := by
  simp only [mix1GenIneq, mixingDelta_smul ht Λ hc, transpose_smul_mulVec,
    dotProduct_smul_right, Pi.smul_apply]

/-- The Type II mixing inequality of `Λ` for `(c • A, c • b)` is the Type II mixing inequality of
`c • Λ` for `(A, b)`, for any `c ≥ 0`. -/
theorem mix2GenIneq_smul {m n t : ℕ} (ht : 0 < t) (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (Λ : Fin t → Fin m → ℚ) {c : ℚ} (hc : 0 ≤ c) :
    mix2GenIneq ht (c • A) (c • b) Λ = mix2GenIneq ht A b (c • Λ) := by
  simp only [mix2GenIneq, mixingDelta_smul ht Λ hc, transpose_smul_mulVec,
    dotProduct_smul_right, Pi.smul_apply]

/-- Scaling by `c` and then by `c⁻¹` returns the original multiplier matrix. -/
private theorem smul_inv_smul_mat {m t : ℕ} (Λ : Fin t → Fin m → ℚ) {c : ℚ} (hc : 0 < c) :
    c • (c⁻¹ • Λ) = Λ := by
  rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]

/-- The family of mixing inequalities (with their satisfaction predicate `P`) is invariant under
positive scaling of the system: quantifying over mixing matrices of `(c • A, c • b)` is the same
as quantifying over mixing matrices of `(A, b)`. -/
private theorem forall_mixing_smul_iff {m n : ℕ} (I : Finset (Fin n))
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) {c : ℚ} (hc : 0 < c)
    (P : ∀ {t : ℕ}, 0 < t → Matrix (Fin m) (Fin n) ℚ → (Fin m → ℚ) → (Fin t → Fin m → ℚ) → Prop)
    (hP : ∀ {t : ℕ} (ht : 0 < t) (Λ : Fin t → Fin m → ℚ),
      P ht (c • A) (c • b) Λ ↔ P ht A b (c • Λ)) :
    (∀ (t : ℕ) (ht : 0 < t) (Λ : Fin t → Fin m → ℚ),
        IsMixingMatrix I (c • A) (c • b) Λ → P ht (c • A) (c • b) Λ) ↔
      ∀ (t : ℕ) (ht : 0 < t) (Λ : Fin t → Fin m → ℚ),
        IsMixingMatrix I A b Λ → P ht A b Λ := by
  constructor
  · intro h t ht Λ hΛ
    have hΛ' : IsMixingMatrix I (c • A) (c • b) (c⁻¹ • Λ) := by
      rw [isMixingMatrix_smul_iff, smul_inv_smul_mat Λ hc]
      exact hΛ
    have := (hP ht (c⁻¹ • Λ)).mp (h t ht _ hΛ')
    rwa [smul_inv_smul_mat Λ hc] at this
  · intro h t ht Λ hΛ
    exact (hP ht Λ).mpr (h t ht _ ((isMixingMatrix_smul_iff I A b c Λ).mp hΛ))

/-- Scaling `A x ≥ b` by a positive constant does not change its Type I mixing closure. -/
theorem type1MixingClosure_smul_eq {m n : ℕ} (I : Finset (Fin n))
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) {c : ℚ} (hc : 0 < c) :
    type1MixingClosure I (c • A) (c • b) = type1MixingClosure I A b := by
  ext x
  simp only [type1MixingClosure, Set.mem_ofPred_eq, gePoly_smul_eq A b hc]
  rw [forall_mixing_smul_iff I A b hc (fun ht A' b' Λ => (mix1GenIneq ht A' b' Λ).Satisfies x)
    (fun ht Λ => by rw [mix1GenIneq_smul ht A b Λ hc.le])]

/-- Scaling `A x ≥ b` by a positive constant does not change its Type II mixing closure. -/
theorem type2MixingClosure_smul_eq {m n : ℕ} (I : Finset (Fin n))
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) {c : ℚ} (hc : 0 < c) :
    type2MixingClosure I (c • A) (c • b) = type2MixingClosure I A b := by
  ext x
  simp only [type2MixingClosure, Set.mem_ofPred_eq, gePoly_smul_eq A b hc]
  rw [forall_mixing_smul_iff I A b hc (fun ht A' b' Λ => (mix2GenIneq ht A' b' Λ).Satisfies x)
    (fun ht Λ => by rw [mix2GenIneq_smul ht A b Λ hc.le])]

/-- Scaling `A x ≥ b` by a positive constant does not change its full mixing closure. -/
theorem mixingClosure_smul_eq {m n : ℕ} (I : Finset (Fin n)) (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) {c : ℚ} (hc : 0 < c) :
    mixingClosure I (c • A) (c • b) = mixingClosure I A b := by
  rw [mixingClosure_eq_inter, mixingClosure_eq_inter, type1MixingClosure_smul_eq I A b hc,
    type2MixingClosure_smul_eq I A b hc]

/-- Multiplying a rational `q` by a natural number divisible by its denominator gives an
integer. -/
private theorem nat_mul_rat_eq_int (q : ℚ) {N : ℕ} (h : q.den ∣ N) :
    (N : ℚ) * q = (((N / q.den : ℕ) : ℤ) * q.num : ℤ) := by
  obtain ⟨k, rfl⟩ := h
  rw [Nat.mul_div_cancel_left k q.pos]
  push_cast
  rw [← Rat.mul_den_eq_num]
  ring

/-- Product of all denominators appearing in `A` and `b`. -/
private def denomProduct {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) : ℕ :=
  (∏ i, ∏ j, (A i j).den) * ∏ i, (b i).den

/-- The product of all denominators is positive. -/
private theorem denomProduct_pos {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    0 < denomProduct A b :=
  Nat.mul_pos (Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => (A i j).pos)
    (Finset.prod_pos fun i _ => (b i).pos)

/-- Each entry denominator of `A` divides the product of all denominators. -/
private theorem den_dvd_denomProduct_mat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (i : Fin m) (j : Fin n) : (A i j).den ∣ denomProduct A b :=
  Dvd.dvd.mul_right ((Finset.dvd_prod_of_mem _ (Finset.mem_univ j)).trans
    (Finset.dvd_prod_of_mem (fun i => ∏ j, (A i j).den) (Finset.mem_univ i))) _

/-- Each entry denominator of `b` divides the product of all denominators. -/
private theorem den_dvd_denomProduct_vec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (i : Fin m) : (b i).den ∣ denomProduct A b :=
  Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _

/-- Every rational system `A x ≥ b` has a positive multiple with integer coefficients. -/
theorem exists_int_scaling {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    ∃ (c : ℚ) (A' : Matrix (Fin m) (Fin n) ℤ) (b' : Fin m → ℤ),
      0 < c ∧ c • A = intMatToRat A' ∧ c • b = intVecToRat b' := by
  set N := denomProduct A b
  refine ⟨N, Matrix.of fun i j => ((N / (A i j).den : ℕ) : ℤ) * (A i j).num,
    fun i => ((N / (b i).den : ℕ) : ℤ) * (b i).num,
    Nat.cast_pos.mpr (denomProduct_pos A b), ?_, ?_⟩
  · ext i j
    rw [Matrix.smul_apply, smul_eq_mul, intMatToRat_apply, Matrix.of_apply]
    exact nat_mul_rat_eq_int _ (den_dvd_denomProduct_mat A b i j)
  · funext i
    rw [Pi.smul_apply, smul_eq_mul, intVecToRat]
    exact nat_mul_rat_eq_int _ (den_dvd_denomProduct_vec A b i)

end Scaling

/-! ## Section 3A: Bounding the Integer Data (Mixed-Integer `Lemma 4.1`) -/

section ConeReduction

/-- Rounding inside an integral polyhedral cone. -/
private theorem int_cone_round {R C : Type} [Fintype R] [Fintype C] (ρ : R → C → ℤ) :
    ∃ K : ℕ, ∀ z : C → ℚ, (∀ r, ∑ c, (ρ r c : ℚ) * z c ≤ 0) →
      ∃ w : C → ℤ, (∀ r, ∑ c, (ρ r c : ℚ) * (w c : ℚ) ≤ 0) ∧
        (∀ r, ∑ c, (ρ r c : ℚ) * (z c - w c) ≤ 0) ∧ ∀ c, |z c - w c| ≤ K := by
  classical
  let eR := Fintype.equivFin R
  let eC := Fintype.equivFin C
  let M : Matrix (Fin (Fintype.card R)) (Fin (Fintype.card C)) ℤ :=
    Matrix.of fun i j => ρ (eR.symm i) (eC.symm j)
  have hrow : ∀ i, ∑ j, (M i j).natAbs ≤ 1 + ∑ i', ∑ j, (M i' j).natAbs := fun i =>
    le_add_left (Finset.single_le_sum (f := fun i' => ∑ j, (M i' j).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  obtain ⟨l, y, hy, -⟩ := hcone_eq_pointedCone_hull_cramer M _ (by omega) hrow
  have hmv : ∀ (u : Fin (Fintype.card C) → ℚ) (i : Fin (Fintype.card R)),
      (intMatrixToRat M *ᵥ u) i = ∑ c, (ρ (eR.symm i) c : ℚ) * u (eC c) := by
    intro u i
    simp only [Matrix.mulVec, dotProduct, intMatrixToRat, Matrix.map_apply, M, Matrix.of_apply]
    rw [← Equiv.sum_comp eC]
    simp
  have hyc : ∀ j r, ∑ c, (ρ r c : ℚ) * (y j (eC c) : ℚ) ≤ 0 := by
    intro j r
    have hmem : intVecToRat (y j) ∈
        (PointedCone.hull ℚ (Set.range fun j => intVecToRat (y j)) : Set _) :=
      PointedCone.subset_hull ⟨j, rfl⟩
    rw [← hy] at hmem
    have := hmem (eR r)
    rw [Pi.zero_apply, hmv] at this
    simpa [intVecToRat] using this
  have hcomb : ∀ a : Fin l → ℚ, (∀ j, 0 ≤ a j) →
      ∀ r, ∑ c, (ρ r c : ℚ) * ∑ j, a j * (y j (eC c) : ℚ) ≤ 0 := by
    intro a ha r
    have h : ∑ c, (ρ r c : ℚ) * ∑ j, a j * (y j (eC c) : ℚ) =
        ∑ j, a j * ∑ c, (ρ r c : ℚ) * (y j (eC c) : ℚ) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [h]
    exact Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (ha j) (hyc j r)
  refine ⟨∑ j, ∑ c, (y j c).natAbs, fun z hz => ?_⟩
  let z' : Fin (Fintype.card C) → ℚ := fun j => z (eC.symm j)
  have hz' : z' ∈ (PointedCone.hull ℚ (Set.range fun j => intVecToRat (y j)) : Set _) := by
    rw [← hy]
    intro i
    rw [Pi.zero_apply, hmv]
    simpa [z'] using hz (eR.symm i)
  obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hz'
  have hzc : ∀ c, z c = ∑ j, (μ j : ℚ) * (y j (eC c) : ℚ) := by
    intro c
    have := congrFun hμ (eC c)
    simp only [Finset.sum_apply, Pi.smul_apply, z', Equiv.symm_apply_apply] at this
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    change ((μ j : ℚ)) • (y j (eC c) : ℚ) = _
    rw [smul_eq_mul]
  have hres : ∀ c, z c - ((∑ j, ⌊(μ j : ℚ)⌋ * y j (eC c) : ℤ) : ℚ) =
      ∑ j, Int.fract (μ j : ℚ) * (y j (eC c) : ℚ) := by
    intro c
    rw [hzc]
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Int.fract]
    ring
  refine ⟨fun c => ∑ j, ⌊(μ j : ℚ)⌋ * y j (eC c), ?_, ?_, ?_⟩
  · intro r
    have := hcomb (fun j => (⌊(μ j : ℚ)⌋ : ℚ))
      (fun j => by exact_mod_cast Int.floor_nonneg.mpr (μ j).2) r
    simpa using this
  · intro r
    simp only [hres]
    exact hcomb _ (fun j => Int.fract_nonneg _) r
  · intro c
    rw [hres]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    push_cast
    refine (Finset.sum_le_sum fun j _ => ?_).trans
      (Finset.sum_le_sum fun j _ => Finset.single_le_sum
        (f := fun c' => ((y j c').natAbs : ℚ)) (fun _ _ => Nat.cast_nonneg _)
        (Finset.mem_univ (eC c)))
    rw [abs_mul, abs_of_nonneg (Int.fract_nonneg _), Nat.cast_natAbs, Int.cast_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (Int.fract_lt_one _).le

/-- Rows of the integral cone of admissible shifts of `(λ, δ)`: coordinates `(some k, j)` hold
`λ k j` and coordinates `(none, j)` hold `δ j`. -/
private def coneRow {m n t : ℕ} (I : Finset (Fin n)) (A : Matrix (Fin m) (Fin n) ℤ) :
    (Fin t × Fin n × Bool) ⊕ (Fin t × Fin m) ⊕ Fin m → Option (Fin t) × Fin m → ℤ
  | .inl (k, i, s), c =>
      if i ∈ I then 0 else if c.1 = some k then (if s then A c.2 i else -A c.2 i) else 0
  | .inr (.inl (k, j)), c =>
      (if c = (some k, j) then -1 else 0) + (if c = (none, j) then -1 else 0)
  | .inr (.inr j), c => if c = (none, j) then -1 else 0

private theorem coneRow_sum_inl {m n t : ℕ} (I : Finset (Fin n)) (A : Matrix (Fin m) (Fin n) ℤ)
    (k : Fin t) (i : Fin n) (s : Bool) (u : Option (Fin t) × Fin m → ℚ) :
    ∑ c, (coneRow I A (.inl (k, i, s)) c : ℚ) * u c =
      if i ∈ I then 0 else (if s then 1 else -1) * ∑ j, (A j i : ℚ) * u (some k, j) := by
  by_cases hi : i ∈ I
  · simp [coneRow, hi]
  · simp only [coneRow, hi, ↓reduceIte]
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases s <;> simp [apply_ite]

private theorem coneRow_sum_mid {m n t : ℕ} (I : Finset (Fin n)) (A : Matrix (Fin m) (Fin n) ℤ)
    (k : Fin t) (j : Fin m) (u : Option (Fin t) × Fin m → ℚ) :
    ∑ c, (coneRow I A (.inr (.inl (k, j))) c : ℚ) * u c = -u (some k, j) - u (none, j) := by
  simp [coneRow, add_mul, Finset.sum_add_distrib]
  ring

private theorem coneRow_sum_last {m n t : ℕ} (I : Finset (Fin n)) (A : Matrix (Fin m) (Fin n) ℤ)
    (j : Fin m) (u : Option (Fin t) × Fin m → ℚ) :
    ∑ c, (coneRow I A (.inr (.inr j)) c : ℚ) * u c = -u (none, j) := by
  simp [coneRow]

/-- Shift a separation solution by an integral vector `(wl, wd)` of the cone of `coneRow`. -/
private def shiftSol {m n t : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (xhat : Fin n → ℚ) (sol : MixSepSol m n t) (wl : Fin t → Fin m → ℤ) (wd : Fin m → ℤ) :
    MixSepSol m n t where
  lam k := sol.lam k - fun j => (wl k j : ℚ)
  alpha k i := sol.alpha k i - ∑ j, A j i * wl k j
  theta k := sol.theta k - ∑ j, wl k j * b j
  z k := ((intMatToRat A)ᵀ *ᵥ (sol.lam k - fun j => (wl k j : ℚ))) ⬝ᵥ xhat -
    ((sol.theta k - ∑ j, wl k j * b j : ℤ) : ℚ)
  beta := sol.beta
  delta := sol.delta - fun j => (wd j : ℚ)

private theorem shiftSol_theta_cast {m n t : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (xhat : Fin n → ℚ) (sol : MixSepSol m n t) (wl : Fin t → Fin m → ℤ) (wd : Fin m → ℤ)
    (k : Fin t) :
    (((shiftSol A b xhat sol wl wd).theta k : ℤ) : ℚ) =
      (sol.theta k : ℚ) - (fun j => (wl k j : ℚ)) ⬝ᵥ intVecToRat b := by
  simp [shiftSol, dotProduct, intVecToRat]

private theorem shiftSol_feas {m n t : ℕ} {I : Finset (Fin n)} {A : Matrix (Fin m) (Fin n) ℤ}
    {b : Fin m → ℤ} {xhat : Fin n → ℚ} {sol : MixSepSol m n t}
    (hfeas : IsMixSepFeas I (intMatToRat A) (intVecToRat b) xhat sol)
    (wl : Fin t → Fin m → ℤ) (wd : Fin m → ℤ)
    (hI : ∀ k, ∀ i ∉ I, ∑ j, (A j i : ℚ) * (wl k j : ℚ) = 0)
    (hd : ∀ j, 0 ≤ sol.delta j - wd j)
    (hld : ∀ k j, -(sol.lam k j - wl k j) ≤ sol.delta j - wd j) :
    IsMixSepFeas I (intMatToRat A) (intVecToRat b) xhat (shiftSol A b xhat sol wl wd) := by
  obtain ⟨h1, h2, _, h4, h5, h6, _, _⟩ := hfeas
  refine ⟨fun k i => ?_, fun k i hi => ?_, fun k => rfl, fun k => ?_, h5, h6, hd, hld⟩
  · have := h1 k i
    simp only [shiftSol, Matrix.mulVec, dotProduct, Matrix.transpose_apply, intMatToRat_apply,
      Pi.sub_apply] at this ⊢
    push_cast
    rw [← this]
    simp [mul_sub, Finset.sum_sub_distrib]
  · simp only [shiftSol, h2 k i hi, zero_sub, neg_eq_zero]
    exact_mod_cast hI k i hi
  · rw [shiftSol_theta_cast]
    simp only [shiftSol]
    rw [h4 k, sub_dotProduct]
    ring

private theorem jump_sum {t : ℕ} (ht : 0 < t) (β : Fin t → ℚ) :
    (∑ k : Fin t, if k.val = 0 then 0 else β k - β ⟨k.val - 1, by omega⟩) =
      β ⟨t - 1, Nat.sub_lt ht Nat.zero_lt_one⟩ - β ⟨0, ht⟩ := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  let F : ℕ → ℚ := fun n => if h : n < s + 1 then β ⟨n, h⟩ else 0
  have hterm : ∀ k : Fin (s + 1),
      (if k.val = 0 then 0 else β k - β ⟨k.val - 1, by omega⟩) =
        (fun n => if n = 0 then 0 else F n - F (n - 1)) k.val := by
    intro k
    by_cases hk : k.val = 0
    · simp [hk]
    · have h1 : k.val - 1 < s + 1 := by omega
      have h2 := k.isLt
      simp only [hk, ↓reduceIte, F, h1, h2, dite_true]
  rw [Finset.sum_congr rfl fun k _ => hterm k,
    Fin.sum_univ_eq_sum_range (fun n => if n = 0 then 0 else F n - F (n - 1)),
    Finset.sum_range_succ']
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, add_zero]
  rw [Finset.sum_range_sub F]
  simp [F]

private theorem weighted_nonneg {t : ℕ} (gd a g0 : ℚ) (c g : Fin t → ℚ) (hgd : 0 ≤ gd)
    (ha : 0 ≤ a) (hc : ∀ k, 0 ≤ c k) (hg0 : 0 ≤ gd + g0) (hg : ∀ k, 0 ≤ gd + g k)
    (hsum : a + ∑ k, c k ≤ 1) : 0 ≤ gd + a * g0 + ∑ k, c k * g k := by
  have h2 : -((∑ k, c k) * gd) ≤ ∑ k, c k * g k := by
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun k _ => by nlinarith [hc k, hg k]
  nlinarith

private theorem shiftSol_obj {m n t : ℕ} {I : Finset (Fin n)} {A : Matrix (Fin m) (Fin n) ℤ}
    {b : Fin m → ℤ} {xhat : Fin n → ℚ} {sol : MixSepSol m n t}
    (hx : xhat ∈ gePoly (intMatToRat A) (intVecToRat b))
    (hfeas : IsMixSepFeas I (intMatToRat A) (intVecToRat b) xhat sol)
    (wl : Fin t → Fin m → ℤ) (wd : Fin m → ℤ) (hwd : ∀ j, (0 : ℚ) ≤ wd j)
    (hwld : ∀ k j, (0 : ℚ) ≤ wd j + wl k j) (ht : 0 < t) :
    sol.mix1Obj ht (intMatToRat A) (intVecToRat b) xhat ≤
        (shiftSol A b xhat sol wl wd).mix1Obj ht (intMatToRat A) (intVecToRat b) xhat ∧
      sol.mix2Obj ht (intMatToRat A) (intVecToRat b) xhat ≤
        (shiftSol A b xhat sol wl wd).mix2Obj ht (intMatToRat A) (intVecToRat b) xhat := by
  obtain ⟨_, _, h3, _, h5, h6, _, _⟩ := hfeas
  obtain ⟨vhat, hvhat⟩ : ∃ v : Fin m → ℚ, v = intMatToRat A *ᵥ xhat - intVecToRat b :=
    ⟨_, rfl⟩
  have hv : ∀ j, 0 ≤ vhat j := fun j => by
    simp only [hvhat, Pi.sub_apply]
    exact sub_nonneg.mpr (hx j)
  let g : Fin t → ℚ := fun k => (fun j => (wl k j : ℚ)) ⬝ᵥ vhat
  let gd : ℚ := (fun j => (wd j : ℚ)) ⬝ᵥ vhat
  have hz' : ∀ k, (shiftSol A b xhat sol wl wd).z k = sol.z k - g k := by
    intro k
    have hθ := shiftSol_theta_cast A b xhat sol wl wd k
    simp only [shiftSol, g] at hθ ⊢
    rw [hθ, h3 k, hvhat]
    simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, Matrix.mulVec_transpose,
      ← Matrix.dotProduct_mulVec]
    ring
  have hδ : (shiftSol A b xhat sol wl wd).delta ⬝ᵥ vhat = sol.delta ⬝ᵥ vhat - gd := by
    simp only [shiftSol, sub_dotProduct, gd]
  have hgd : 0 ≤ gd := Finset.sum_nonneg fun j _ => mul_nonneg (hwd j) (hv j)
  have hg : ∀ k, 0 ≤ gd + g k := by
    intro k
    simp only [gd, g, dotProduct]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_nonneg fun j _ => by rw [← add_mul]; exact mul_nonneg (hwld k j) (hv j)
  let jw : Fin t → ℚ := fun k =>
    if k.val = 0 then 0 else sol.beta k - sol.beta ⟨k.val - 1, by omega⟩
  have hjw : ∀ k, 0 ≤ jw k := by
    intro k
    simp only [jw]
    split_ifs with hk
    · exact le_rfl
    · exact sub_nonneg.mpr (h5 (by rw [Fin.le_iff_val_le_val]; exact Nat.sub_le _ _))
  have hjsum := jump_sum ht sol.beta
  have hsplit : ∀ z' : Fin t → ℚ,
      (∑ k : Fin t, if k.val = 0 then 0 else
          (sol.beta k - sol.beta ⟨k.val - 1, by omega⟩) * (z' k - g k)) =
        (∑ k : Fin t, if k.val = 0 then 0 else
          (sol.beta k - sol.beta ⟨k.val - 1, by omega⟩) * z' k) - ∑ k, jw k * g k := by
    intro z'
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [jw]
    split_ifs <;> ring
  have hbeta : (shiftSol A b xhat sol wl wd).beta = sol.beta := rfl
  have hb0 := h6 ⟨0, ht⟩
  have hbl := h6 ⟨t - 1, Nat.sub_lt ht Nat.zero_lt_one⟩
  constructor
  · have hw := weighted_nonneg gd (sol.beta ⟨0, ht⟩) (g ⟨0, ht⟩) jw g hgd hb0.1 hjw (hg _) hg
      (by simp only [jw]; rw [hjsum]; linarith)
    simp only [MixSepSol.mix1Obj, hbeta, hz']
    rw [← hvhat, hδ, hsplit sol.z]
    linarith
  · have hw := weighted_nonneg gd (sol.beta ⟨0, ht⟩ + 1 - sol.beta ⟨t - 1, Nat.sub_lt ht
      Nat.zero_lt_one⟩) (g ⟨0, ht⟩) jw g hgd (by linarith) hjw (hg _) hg
      (by simp only [jw]; rw [hjsum]; linarith)
    simp only [MixSepSol.mix2Obj, hbeta, hz']
    rw [← hvhat, hδ, hsplit sol.z]
    linarith

private theorem abs_sum_mul_le {m : ℕ} (a x : Fin m → ℚ) (K : ℚ) (hx : ∀ j, |x j| ≤ K) :
    |∑ j, a j * x j| ≤ (∑ j, |a j|) * K := by
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hx j) (abs_nonneg _)

/-- Bounded solutions of the quadratic separation programs for an integral system. For an integer
system `A x ≥ b`, a set `I` of integer variables, and a number `t` of mixing rows, there is a
single bound `B` with the following property. At any point `xhat` of the polyhedron, every
feasible solution of the separation programs can be replaced by a feasible solution with the
same `β`, whose integer coefficients `α` and right-hand sides `θ` are at most `B` in absolute
value, and whose objective values for both mixing types are at least as large. -/
theorem exists_bounded_mixSepSol {m n : ℕ} (t : ℕ) (I : Finset (Fin n))
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) :
    ∃ B : ℕ, ∀ xhat : Fin n → ℚ, xhat ∈ gePoly (intMatToRat A) (intVecToRat b) →
      ∀ sol : MixSepSol m n t, IsMixSepFeas I (intMatToRat A) (intVecToRat b) xhat sol →
      ∃ sol' : MixSepSol m n t, IsMixSepFeas I (intMatToRat A) (intVecToRat b) xhat sol' ∧
        sol'.beta = sol.beta ∧
        (∀ k i, (sol'.alpha k i).natAbs ≤ B) ∧ (∀ k, (sol'.theta k).natAbs ≤ B) ∧
        ∀ ht : 0 < t,
          sol.mix1Obj ht (intMatToRat A) (intVecToRat b) xhat ≤
            sol'.mix1Obj ht (intMatToRat A) (intVecToRat b) xhat ∧
          sol.mix2Obj ht (intMatToRat A) (intVecToRat b) xhat ≤
            sol'.mix2Obj ht (intMatToRat A) (intVecToRat b) xhat := by
  classical
  obtain ⟨K, hK⟩ := int_cone_round (coneRow (t := t) I A)
  have habs : ∀ z : ℤ, |(z : ℚ)| = ((z.natAbs : ℕ) : ℚ) := fun z => by
    rw [Nat.cast_natAbs, Int.cast_abs]
  obtain ⟨SA, hSA⟩ : ∃ S : ℕ, S = ∑ j, ∑ i, (A j i).natAbs := ⟨_, rfl⟩
  obtain ⟨Sb, hSb⟩ : ∃ S : ℕ, S = ∑ j, (b j).natAbs := ⟨_, rfl⟩
  have hK0 : (0 : ℚ) ≤ K := Nat.cast_nonneg K
  have hSb0 : (0 : ℚ) ≤ Sb := Nat.cast_nonneg Sb
  have hcol : ∀ i, ∑ j, |(A j i : ℚ)| ≤ (SA : ℚ) := by
    intro i
    rw [hSA, Nat.cast_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Nat.cast_sum, habs]
    exact Finset.single_le_sum (f := fun i' => ((A j i').natAbs : ℚ))
      (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ i)
  have hbcol : ∑ j, |intVecToRat b j| ≤ (Sb : ℚ) := by
    rw [hSb, Nat.cast_sum]
    exact Finset.sum_le_sum fun j _ => (habs (b j)).le
  refine ⟨(SA + Sb) * K + 1, ?_⟩
  intro xhat hx sol hfeas
  let u : Option (Fin t) × Fin m → ℚ := fun c =>
    Option.elim c.1 (sol.delta c.2) (fun k => sol.lam k c.2)
  have hu : ∀ r, ∑ c, (coneRow I A r c : ℚ) * u c ≤ 0 := by
    rintro (⟨k, i, s⟩ | ⟨k, j⟩ | j)
    · rw [coneRow_sum_inl]
      by_cases hi : i ∈ I
      · simp [hi]
      · have h0 : ∑ j, (A j i : ℚ) * u (some k, j) = 0 := by
          have := hfeas.1 k i
          rw [hfeas.2.1 k i hi, Int.cast_zero] at this
          simpa [Matrix.mulVec, dotProduct, u] using this
        simp [hi, h0]
    · rw [coneRow_sum_mid]
      have := hfeas.2.2.2.2.2.2.2 k j
      simp only [u, Option.elim]
      linarith
    · rw [coneRow_sum_last]
      have := hfeas.2.2.2.2.2.2.1 j
      simp only [u, Option.elim]
      linarith
  obtain ⟨w, hw, hzw, hbd⟩ := hK u hu
  have hI : ∀ k, ∀ i ∉ I, ∑ j, (A j i : ℚ) * (w (some k, j) : ℚ) = 0 := by
    intro k i hi
    have h1 := hw (.inl (k, i, true))
    have h2 := hw (.inl (k, i, false))
    rw [coneRow_sum_inl] at h1 h2
    simp [hi] at h1 h2
    linarith
  have hd : ∀ j, 0 ≤ sol.delta j - w (none, j) := by
    intro j
    have h := hzw (.inr (.inr j))
    rw [coneRow_sum_last] at h
    simp only [u, Option.elim] at h
    linarith
  have hld : ∀ k j, -(sol.lam k j - w (some k, j)) ≤ sol.delta j - w (none, j) := by
    intro k j
    have h := hzw (.inr (.inl (k, j)))
    rw [coneRow_sum_mid] at h
    simp only [u, Option.elim] at h
    linarith
  have hwd : ∀ j, (0 : ℚ) ≤ w (none, j) := by
    intro j
    have h := hw (.inr (.inr j))
    rw [coneRow_sum_last] at h
    linarith
  have hwld : ∀ k j, (0 : ℚ) ≤ w (none, j) + w (some k, j) := by
    intro k j
    have h := hw (.inr (.inl (k, j)))
    rw [coneRow_sum_mid] at h
    linarith
  have hfeas' := shiftSol_feas hfeas (fun k j => w (some k, j)) (fun j => w (none, j)) hI hd hld
  set sol' := shiftSol A b xhat sol (fun k j => w (some k, j)) (fun j => w (none, j)) with hsol'
  have hlam : ∀ k j, |sol'.lam k j| ≤ K := fun k j => hbd (some k, j)
  refine ⟨sol', hfeas', rfl, fun k i => ?_, fun k => ?_,
    fun ht => shiftSol_obj hx hfeas _ _ hwd hwld ht⟩
  · have hα := hfeas'.1 k i
    have hsum : ((intMatToRat A)ᵀ *ᵥ sol'.lam k) i = ∑ j, (A j i : ℚ) * sol'.lam k j := by
      simp [Matrix.mulVec, dotProduct]
    have hb : |((sol'.alpha k i : ℤ) : ℚ)| ≤ (∑ j, |(A j i : ℚ)|) * K := by
      rw [← hα, hsum]
      exact abs_sum_mul_le _ _ _ (hlam k)
    have hfin : (((sol'.alpha k i).natAbs : ℕ) : ℚ) ≤ (((SA + Sb) * K + 1 : ℕ) : ℚ) := by
      rw [← habs]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right (hcol i) hK0, mul_nonneg hSb0 hK0]
    exact_mod_cast hfin
  · have hβ := hfeas'.2.2.2.1 k
    have hβeq : sol'.beta k = sol.beta k := rfl
    have hθ : ((sol'.theta k : ℤ) : ℚ) = ∑ j, intVecToRat b j * sol'.lam k j - sol.beta k := by
      rw [dotProduct_comm] at hβ
      simp only [dotProduct] at hβ
      linarith
    have hb : |∑ j, intVecToRat b j * sol'.lam k j| ≤ (∑ j, |intVecToRat b j|) * K :=
      abs_sum_mul_le _ _ _ (hlam k)
    have hbeta : |sol.beta k| ≤ 1 := by
      rw [abs_of_nonneg (hfeas.2.2.2.2.2.1 k).1]
      exact (hfeas.2.2.2.2.2.1 k).2
    have hfin : (((sol'.theta k).natAbs : ℕ) : ℚ) ≤ (((SA + Sb) * K + 1 : ℕ) : ℚ) := by
      rw [← habs, hθ]
      push_cast
      have hsa : (0 : ℚ) ≤ SA * K := mul_nonneg (Nat.cast_nonneg SA) hK0
      nlinarith [abs_sub (∑ j, intVecToRat b j * sol'.lam k j) (sol.beta k),
        mul_le_mul_of_nonneg_right hbcol hK0]
    exact_mod_cast hfin

end ConeReduction


/-! ## Section 4: Finitely Many Inequalities per Parameter -/

section ParamInequalities

/-- Type I (`ty = true`) or Type II (`ty = false`) elementary mixing closure of `gePoly A b`. -/
def tyMixingClosure {m n : ℕ} (ty : Bool) (I : Finset (Fin n)) (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) : Set (Fin n → ℚ) :=
  {x ∈ gePoly A b | ∀ (t : ℕ) (ht : 0 < t) (Λ : Fin t → Fin m → ℚ),
    IsMixingMatrix I A b Λ → (mixGenIneq ty ht A b Λ).Satisfies x}

/-- The `ty = true` closure is the Type I closure. -/
theorem tyMixingClosure_true {m n : ℕ} (I : Finset (Fin n)) (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) : tyMixingClosure true I A b = type1MixingClosure I A b := rfl

/-- The `ty = false` closure is the Type II closure. -/
theorem tyMixingClosure_false {m n : ℕ} (I : Finset (Fin n)) (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) : tyMixingClosure false I A b = type2MixingClosure I A b := rfl

private theorem param_vertex_ineqs {m n t : ℕ} (ty : Bool) (ht : 0 < t) (I : Finset (Fin n))
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (α : Fin t → Fin n → ℤ) (θ : Fin t → ℤ) :
    ∃ L : List (LinIneq n),
      (∀ x ∈ tyMixingClosure ty I (intMatToRat A) (intVecToRat b), ∀ g ∈ L,
        g.coeff ⬝ᵥ x ≤ g.rhs) ∧
      ((∀ k, ∀ i ∉ I, α k i = 0) → ∀ x ∈ gePoly (intMatToRat A) (intVecToRat b),
        (∀ g ∈ L, g.coeff ⬝ᵥ x ≤ g.rhs) → ∀ X : MixVar t m → ℚ,
          (∀ g ∈ lpRows A b α θ, g.1 ⬝ᵥ X ≤ g.2) → lpObj ty ht A b α θ x X ≤ 0) := by
  classical
  by_cases hαI : ∀ k, ∀ i ∉ I, α k i = 0
  · let L := (listVertices_finite (lpRows A b α θ)).toFinset.toList.map
      (vertexIneq ty ht A b α θ)
    refine ⟨L, ?_, fun _ x hx hL X hX => ?_⟩
    · rintro x ⟨hxP, hxMix⟩ g hg
      obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hg
      have hVv : V ∈ listVertices (lpRows A b α θ) :=
        (Set.Finite.mem_toFinset _).mp (Finset.mem_toList.mp hV)
      have hf := (lpRows_feasible_iff_mixSepFeas ht A b θ hαI x V).mp hVv.1
      obtain ⟨t', Λ', hΛ', -, hle⟩ := mixSep_matrix_of_sol ty ht _ _ hxP _ hf
      have hnp : violGeIneq (mixGenIneq ty hΛ'.1 (intMatToRat A) (intVecToRat b) Λ') x ≤ 0 :=
        (satisfies_iff_violGeIneq_nonpos _ _).mp (hxMix t' hΛ'.1 Λ' hΛ')
      have hobj : lpObj ty ht A b α θ x V ≤ 0 := le_trans hle hnp
      have heval := vertexIneq_eval ty ht A b α θ V x
      linarith
    · obtain ⟨V, hVf, hVobj, hVv⟩ := exists_vertex_of_list (lpRows A b α θ)
        (lpObj ty ht A b α θ x) (lpObj_affine ty ht A b α θ x) X hX (lpRows_pointed ht A b α θ)
        ⟨1, lpObj_le_one ty ht A b θ hαI hx⟩
      have hmem : vertexIneq ty ht A b α θ V ∈ L := List.mem_map.mpr
        ⟨V, Finset.mem_toList.mpr ((Set.Finite.mem_toFinset _).mpr ⟨hVf, hVv⟩), rfl⟩
      have h1 := hL _ hmem
      have heval := vertexIneq_eval ty ht A b α θ V x
      linarith
  · exact ⟨[], fun _ _ _ hg => absurd hg List.not_mem_nil, fun h => absurd h hαI⟩

private theorem natAbs_le_mem_Icc {z : ℤ} {B : ℕ} (h : z.natAbs ≤ B) :
    z ∈ Finset.Icc (-(B : ℤ)) B := by
  rcases Int.natAbs_eq z with hz | hz <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

/-- For integer data, each elementary mixing closure is cut out by a finite list of
inequalities. -/
theorem exists_tyMixingClosure_list {m n : ℕ} (ty : Bool) (I : Finset (Fin n))
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) :
    ∃ L : List (LinIneq n), tyMixingClosure ty I (intMatToRat A) (intVecToRat b) =
      {x | ∀ g ∈ L, g.coeff ⬝ᵥ x ≤ g.rhs} := by
  classical
  let Aq := intMatToRat A
  let bq := intVecToRat b
  choose B hB using fun t : ℕ => exists_bounded_mixSepSol t I A b
  let Ibox : ℕ → Finset ℤ := fun t => Finset.Icc (-(B t : ℤ)) (B t)
  let ParamType : Type := Σ u : Fin (mixTermBound A b),
    (Fin (u.val + 1) → Fin n → Ibox (u.val + 1)) × (Fin (u.val + 1) → Ibox (u.val + 1))
  choose L_p hL_p using fun p : ParamType =>
    param_vertex_ineqs ty (Nat.succ_pos p.1.val) I A b (fun k i => (p.2.1 k i).1)
      (fun k => (p.2.2 k).1)
  let baseList : List (LinIneq n) := (List.finRange m).map fun j => ⟨-Aq j, -bq j⟩
  refine ⟨baseList ++ (Finset.univ : Finset ParamType).toList.flatMap L_p, ?_⟩
  ext x
  simp only [tyMixingClosure, Set.mem_ofPred_eq]
  constructor
  · intro hx g hg
    rcases List.mem_append.mp hg with hbase | hgen
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hbase
      rw [neg_dotProduct]
      exact neg_le_neg (hx.1 j)
    · obtain ⟨p, _, hgp⟩ := List.mem_flatMap.mp hgen
      exact (hL_p p).1 x hx g hgp
  · intro hxAll
    have hxP : x ∈ gePoly Aq bq := fun j => by
      have hj := hxAll ⟨-Aq j, -bq j⟩
        (List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))
      rw [neg_dotProduct] at hj
      change bq j ≤ Aq j ⬝ᵥ x
      linarith
    refine ⟨hxP, fun t ht Λ hΛ => ?_⟩
    by_contra hnot
    obtain ⟨t', Λ', hΛ', ht'le, hviol'⟩ := bounded_terms_of_violated ty I A b hxP Λ hΛ hnot
    obtain ⟨u, rfl⟩ : ∃ u, t' = u + 1 := ⟨t' - 1, by have := hΛ'.1; omega⟩
    obtain ⟨sol, hfeas, hobj⟩ :=
      mixSep_sol_of_matrix ty (Nat.succ_pos u) Aq bq hxP (u + 1) (Nat.succ_pos u) le_rfl Λ' hΛ'
    obtain ⟨sol', hfeas', -, hα', hθ', hobj'⟩ := hB (u + 1) x hxP sol hfeas
    have hpos : 0 < sol'.mixObj ty (Nat.succ_pos u) Aq bq x := by
      have h1 : 0 < sol.mixObj ty (Nat.succ_pos u) Aq bq x := by
        rw [hobj]; exact (violGeIneq_pos_iff _ _).mpr hviol'
      have h2 : sol.mixObj ty (Nat.succ_pos u) Aq bq x ≤ sol'.mixObj ty (Nat.succ_pos u) Aq bq x := by
        cases ty
        · exact (hobj' (Nat.succ_pos u)).2
        · exact (hobj' (Nat.succ_pos u)).1
      linarith
    let p : ParamType := ⟨⟨u, by omega⟩, (fun k i => ⟨sol'.alpha k i, natAbs_le_mem_Icc (hα' k i)⟩,
      fun k => ⟨sol'.theta k, natAbs_le_mem_Icc (hθ' k)⟩)⟩
    have hp : ∀ g ∈ L_p p, g.coeff ⬝ᵥ x ≤ g.rhs := fun g hg => hxAll g
      (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨p, Finset.mem_toList.mpr (Finset.mem_univ p), hg⟩))
    have hX₀ : ∀ g ∈ lpRows A b sol'.alpha sol'.theta,
        g.1 ⬝ᵥ packVar sol'.lam sol'.delta ≤ g.2 := by
      rw [lpRows_feasible_iff_mixSepFeas (Nat.succ_pos u) A b _ hfeas'.2.1 x,
        solOf_packVar_eq A b hfeas']
      exact hfeas'
    have hle := (hL_p p).2 hfeas'.2.1 x hxP hp _ hX₀
    have heq : lpObj ty (Nat.succ_pos u) A b sol'.alpha sol'.theta x
        (packVar sol'.lam sol'.delta) = sol'.mixObj ty (Nat.succ_pos u) Aq bq x := by
      unfold lpObj
      rw [solOf_packVar_eq A b hfeas']
    have hle' : lpObj ty (Nat.succ_pos u) A b sol'.alpha sol'.theta x
        (packVar sol'.lam sol'.delta) ≤ 0 := hle
    linarith

end ParamInequalities

/-! ## Section 5: `Theorem 4.6` -/

section Theorem46

/-- **`Theorem 4.6` (`DashG09`, §4.2, Type I, integer data).** -/
theorem theorem4_6_type1MixingClosure_isRationalPolyhedron_int {m n : ℕ} (I : Finset (Fin n))
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) :
    IsRationalPolyhedron (type1MixingClosure I (intMatToRat A) (intVecToRat b)) := by
  obtain ⟨L, hL⟩ := exists_tyMixingClosure_list true I A b
  rw [← tyMixingClosure_true, hL]
  exact isRationalPolyhedron_of_list L

/-- **`Theorem 4.6` (`DashG09`, §4.2, Type II, integer data).** -/
theorem theorem4_6_type2MixingClosure_isRationalPolyhedron_int {m n : ℕ} (I : Finset (Fin n))
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) :
    IsRationalPolyhedron (type2MixingClosure I (intMatToRat A) (intVecToRat b)) := by
  obtain ⟨L, hL⟩ := exists_tyMixingClosure_list false I A b
  rw [← tyMixingClosure_false, hL]
  exact isRationalPolyhedron_of_list L

/-- **`Theorem 4.6` (`DashG09`, §4.2, integer data).** The mixing closure of `A x ≥ b` with
respect to `I` is a rational polyhedron. -/
theorem theorem4_6_mixingClosure_isRationalPolyhedron_int {m n : ℕ} (I : Finset (Fin n))
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) :
    IsRationalPolyhedron (mixingClosure I (intMatToRat A) (intVecToRat b)) := by
  obtain ⟨L1, h1⟩ := exists_tyMixingClosure_list true I A b
  obtain ⟨L2, h2⟩ := exists_tyMixingClosure_list false I A b
  rw [mixingClosure_eq_inter, ← tyMixingClosure_true, ← tyMixingClosure_false, h1, h2]
  convert isRationalPolyhedron_of_list (L1 ++ L2) using 1
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, List.forall_mem_append]

/-- **`Theorem 4.6` (`DashG09`, §4.2).** For every rational system `A x ≥ b` and every set `I`
of integer variables, the elementary mixing closure `mixingClosure I A b` is a rational
polyhedron. -/
theorem theorem4_6_mixingClosure_isRationalPolyhedron {m n : ℕ} (I : Finset (Fin n))
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    IsRationalPolyhedron (mixingClosure I A b) := by
  obtain ⟨c, A', b', hc, hA, hb⟩ := exists_int_scaling A b
  rw [← mixingClosure_smul_eq I A b hc, hA, hb]
  exact theorem4_6_mixingClosure_isRationalPolyhedron_int I A' b'

/-- **`Theorem 4.6` (Type I, rational data).** -/
theorem theorem4_6_type1MixingClosure_isRationalPolyhedron {m n : ℕ} (I : Finset (Fin n))
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    IsRationalPolyhedron (type1MixingClosure I A b) := by
  obtain ⟨c, A', b', hc, hA, hb⟩ := exists_int_scaling A b
  rw [← type1MixingClosure_smul_eq I A b hc, hA, hb]
  exact theorem4_6_type1MixingClosure_isRationalPolyhedron_int I A' b'

/-- **`Theorem 4.6` (Type II, rational data).** -/
theorem theorem4_6_type2MixingClosure_isRationalPolyhedron {m n : ℕ} (I : Finset (Fin n))
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    IsRationalPolyhedron (type2MixingClosure I A b) := by
  obtain ⟨c, A', b', hc, hA, hb⟩ := exists_int_scaling A b
  rw [← type2MixingClosure_smul_eq I A b hc, hA, hb]
  exact theorem4_6_type2MixingClosure_isRationalPolyhedron_int I A' b'

end Theorem46

end PNP.DashG09MixingClosurePolyhedralTheorem
