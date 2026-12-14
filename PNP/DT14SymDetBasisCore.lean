/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.DT14PfaffSymDetCore

/-!
# Standard Symmetric Minors Basis, Plücker Straightening, and Narayana–Catalan Dimensions

This module completes the self-contained formalization of the dimension formula for the space of
partial derivatives of the generic symmetric determinant `sdet_n`:

- **Section 1 (Triangular Linear Independence):** defines standard pairs `I ≤ J` of `t`-subsets of
  `Fin n` (`isStandardPair`, `stdPairs n t`) and proves over every field `K` that the standard
  `t × t` minors `stdSdetMinor K p` are linearly independent (`linearIndependent_stdSdetMinors`)
  using the minimum-endpoint weight `edgeMinSum` and coordinate-marginal reconstruction.
- **Section 2 (Symmetric Plücker Straightening Involution):** proves over every characteristic-zero
  field `K` that every `t × t` minor of `symMat K n` lies in the span of the standard minors
  (`sdetMinorSpace_eq_span_stdSdetMinors`), via a sign-reversing crossing-edge involution on
  `(S, σ)` pairs and strong induction on the row-index sum `∑ x ∈ I, x.val`.
- **Section 3 (André Reflection Bijection and Exact Dimensions):** proves the ballot/prefix
  characterization `isStandardPair_iff_prefix_le`, constructs the André reflection bijection
  between non-standard `(t, t)` pairs and `(t - 1, t + 1)` pairs, establishes
  `(stdPairs n t).card = narayanaNat (n + 1) (t + 1)`, and concludes
  `finrank_diffDegSpace_sdetPoly` (`N(n + 1, t + 1)`) and
  `finrank_diffSpaceTotal_sdetPoly` (`C_{n + 1}`).
-/

namespace PNP.DT14SymDetBasisCore

open scoped BigOperators
open PNP.Shafiei12ApolarIdealCore
open PNP.DT14ApolarColonExactCore
open PNP.DT14InvariantWaringCactusTheorem
open PNP.DT14PfaffSymDetCore

private theorem ite_pos' {P : Prop} [Decidable P] {α : Sort*} {a b : α} (h : P) :
    (if P then a else b) = a := ite_eq_left_iff.mpr fun hn => absurd h hn

private theorem ite_neg' {P : Prop} [Decidable P] {α : Sort*} {a b : α} (h : ¬P) :
    (if P then a else b) = b := ite_eq_right_iff.mpr fun hp => absurd hp h

private theorem dite_pos' {P : Prop} [Decidable P] {α : Sort*} {a : P → α} {b : ¬P → α} (h : P) :
    (if hp : P then a hp else b hp) = a h := by split_ifs; rfl

private theorem dite_neg' {P : Prop} [Decidable P] {α : Sort*} {a : P → α} {b : ¬P → α} (h : ¬P) :
    (if hp : P then a hp else b hp) = b h := by split_ifs; rfl

/-! ## Section 1: Standard Pairs and Triangular Linear Independence -/

/-- Decidable predicate asserting that `(I, J)` is a standard pair of `t`-element subsets of
`Fin n`: `I.card = t`, `J.card = t`, and `I.orderEmbOfFin _ k ≤ J.orderEmbOfFin _ k` for all
`k : Fin t`. -/
def isStandardPair {n : ℕ} (t : ℕ) (I J : Finset (Fin n)) : Prop :=
  if h : I.card = t ∧ J.card = t then
    ∀ k : Fin t, I.orderEmbOfFin h.1 k ≤ J.orderEmbOfFin h.2 k
  else False

/-- Decidability instance for `isStandardPair`. -/
instance instDecidableIsStandardPair {n : ℕ} (t : ℕ) (I J : Finset (Fin n)) :
    Decidable (isStandardPair t I J) := by
  unfold isStandardPair
  exact inferInstance

/-- Characterization of `isStandardPair t I J` by explicit cardinality proofs and pointwise
inequality of order embeddings. -/
theorem isStandardPair_iff {n t : ℕ} {I J : Finset (Fin n)} :
    isStandardPair t I J ↔
      ∃ (hI : I.card = t) (hJ : J.card = t),
        ∀ k : Fin t, I.orderEmbOfFin hI k ≤ J.orderEmbOfFin hJ k := by
  unfold isStandardPair
  by_cases h : I.card = t ∧ J.card = t
  · rw [dite_pos' h]; exact ⟨fun H => ⟨h.1, h.2, H⟩, fun ⟨_, _, H⟩ => H⟩
  · rw [dite_neg' h]; exact ⟨False.elim, fun ⟨hI, hJ, _⟩ => h ⟨hI, hJ⟩⟩

/-- Finite set of all standard pairs `(I, J)` of `t`-element subsets of `Fin n`. -/
def stdPairs (n t : ℕ) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  Finset.univ.filter fun p => isStandardPair t p.1 p.2

/-- Membership characterization for `stdPairs n t`. -/
@[simp] theorem mem_stdPairs {n t : ℕ} {p : Finset (Fin n) × Finset (Fin n)} :
    p ∈ stdPairs n t ↔ isStandardPair t p.1 p.2 := by
  simp [stdPairs]

/-- The standard `t × t` minor indexed by `p ∈ stdPairs n t`. -/
noncomputable def stdSdetMinor (K : Type*) [Field K] {n t : ℕ} (p : stdPairs n t) :
    MvPolynomial (UpperLeIdx n) K :=
  have h := isStandardPair_iff.mp (mem_stdPairs.mp p.2)
  sdetMinor K p.1.1 p.1.2 h.choose h.choose_spec.choose

/-- Monomial exponent `∑ k, e_{symIdx (f k) (g (σ k))}` attached to a permutation term `σ` of
`sdetSubDet K f g`. -/
noncomputable def permMono {n t : ℕ} (f g : Fin t → Fin n) (σ : Equiv.Perm (Fin t)) :
    UpperLeIdx n →₀ ℕ :=
  ∑ k : Fin t, Finsupp.single (symIdx (f k) (g (σ k))) 1

/-- Diagonal monomial `permMono (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ) 1` of a `t × t` minor. -/
noncomputable def diagMono {n t : ℕ} (I J : Finset (Fin n)) (hI : I.card = t) (hJ : J.card = t) :
    UpperLeIdx n →₀ ℕ :=
  permMono (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ) 1

/-- Minimum-endpoint weight `∑_e μ(e) * e.1.1.val` on monomials in `UpperLeIdx n`. -/
def edgeMinSum {n : ℕ} (μ : UpperLeIdx n →₀ ℕ) : ℕ :=
  μ.sum fun e c => c * e.1.1.val

/-- Additivity of `edgeMinSum`. -/
theorem edgeMinSum_add {n : ℕ} (μ₁ μ₂ : UpperLeIdx n →₀ ℕ) :
    edgeMinSum (μ₁ + μ₂) = edgeMinSum μ₁ + edgeMinSum μ₂ := by
  unfold edgeMinSum
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

/-- `edgeMinSum` of a single variable equals its smaller endpoint. -/
@[simp] theorem edgeMinSum_single {n : ℕ} (e : UpperLeIdx n) :
    edgeMinSum (Finsupp.single e 1) = e.1.1.val := by
  unfold edgeMinSum
  rw [Finsupp.sum_single_index (zero_mul _), one_mul]

/-- `edgeMinSum` of a finite sum of single variables equals the sum of their smaller endpoints. -/
theorem edgeMinSum_sum_single {n : ℕ} {ι : Type*} (s : Finset ι) (φ : ι → UpperLeIdx n) :
    edgeMinSum (∑ k ∈ s, Finsupp.single (φ k) 1) = ∑ k ∈ s, (φ k).1.1.val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [edgeMinSum]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, edgeMinSum_add, edgeMinSum_single, ih]

/-- First coordinate of `symIdx u v` equals `min u.val v.val`. -/
theorem symIdx_fst_val {n : ℕ} (u v : Fin n) : (symIdx u v).1.1.val = min u.val v.val := by
  unfold symIdx
  by_cases h : u ≤ v
  · rw [dite_pos' h]; exact (min_eq_left (Fin.le_def.mp h)).symm
  · rw [dite_neg' h]; exact (min_eq_right (Fin.le_def.mp (le_of_not_ge h))).symm

/-- Product of `MvPolynomial.X (φ k)` equals `MvPolynomial.monomial (∑ k, single (φ k) 1) 1`. -/
theorem prod_X_eq_monomial_sum {σ R ι : Type*} [CommSemiring R] (s : Finset ι) (φ : ι → σ) :
    ∏ k ∈ s, (MvPolynomial.X (φ k) : MvPolynomial σ R) =
      MvPolynomial.monomial (∑ k ∈ s, Finsupp.single (φ k) 1) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, one_mul]

/-- Monomial expansion of `sdetSubDet K f g` over `σ : Equiv.Perm (Fin t)`. -/
theorem sdetSubDet_eq_sum_permMono (K : Type*) [Field K] {n t : ℕ} (f g : Fin t → Fin n) :
    sdetSubDet K f g =
      ∑ σ : Equiv.Perm (Fin t),
        ((Equiv.Perm.sign σ : ℤ) : K) • MvPolynomial.monomial (permMono f g σ) (1 : K) := by
  unfold sdetSubDet permMono
  rw [← Matrix.det_transpose, Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hprod : ∏ i : Fin t, ((symMat K n).submatrix f g).transpose (σ i) i =
      MvPolynomial.monomial (∑ i : Fin t, Finsupp.single (symIdx (f i) (g (σ i))) 1) (1 : K) := by
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply, symMat, Matrix.of_apply]
    exact prod_X_eq_monomial_sum Finset.univ fun i => symIdx (f i) (g (σ i))
  rw [hprod, MvPolynomial.smul_eq_C_mul, ← map_intCast (MvPolynomial.C : K →+* _)]

/-- Upper bound `edgeMinSum (permMono eI eJ σ) ≤ ∑ x ∈ I, x.val`, with equality iff
`∀ k, eI k ≤ eJ (σ k)`. -/
theorem edgeMinSum_permMono_le {n t : ℕ} {I J : Finset (Fin n)} (hI : I.card = t) (hJ : J.card = t)
    (σ : Equiv.Perm (Fin t)) :
    edgeMinSum (permMono (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ) σ) ≤ ∑ x ∈ I, x.val ∧
    (edgeMinSum (permMono (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ) σ) = ∑ x ∈ I, x.val ↔
      ∀ k : Fin t, I.orderEmbOfFin hI k ≤ J.orderEmbOfFin hJ (σ k)) := by
  have hsumI : ∑ k : Fin t, (I.orderEmbOfFin hI k).val = ∑ x ∈ I, x.val := by
    have hbij : Finset.univ.image (I.orderEmbOfFin hI) = I := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      have := Finset.range_orderEmbOfFin I hI
      exact Set.ext_iff.mp this x
    conv_rhs => rw [← hbij]
    rw [Finset.sum_image (fun a _ b _ h => (I.orderEmbOfFin hI).injective h)]
  have hval : edgeMinSum (permMono (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ) σ) =
      ∑ k : Fin t, min (I.orderEmbOfFin hI k).val (J.orderEmbOfFin hJ (σ k)).val := by
    unfold permMono
    rw [edgeMinSum_sum_single]
    refine Finset.sum_congr rfl fun k _ => symIdx_fst_val _ _
  rw [hval, ← hsumI]
  constructor
  · exact Finset.sum_le_sum fun k _ => min_le_left _ _
  · rw [Finset.sum_eq_sum_iff_of_le (fun k _ => min_le_left _ _)]
    constructor
    · intro h k
      exact Fin.le_def.mpr (min_eq_left_iff.mp (h k (Finset.mem_univ k)))
    · intro h k _
      exact min_eq_left (Fin.le_def.mp (h k))

/-- First-coordinate marginal count `∑_{e : e.1.1 = a} μ(e)` on monomials in `UpperLeIdx n`. -/
def fstMarginal {n : ℕ} (a : Fin n) (μ : UpperLeIdx n →₀ ℕ) : ℕ :=
  μ.sum fun e c => if e.1.1 = a then c else 0

/-- Second-coordinate marginal count `∑_{e : e.1.2 = b} μ(e)` on monomials in `UpperLeIdx n`. -/
def sndMarginal {n : ℕ} (b : Fin n) (μ : UpperLeIdx n →₀ ℕ) : ℕ :=
  μ.sum fun e c => if e.1.2 = b then c else 0

/-- `fstMarginal` on a sum of single variables counts matching first coordinates. -/
theorem fstMarginal_sum_single {n : ℕ} {ι : Type*} (a : Fin n) (s : Finset ι) (φ : ι → UpperLeIdx n) :
    fstMarginal a (∑ k ∈ s, Finsupp.single (φ k) 1) = ∑ k ∈ s, if (φ k).1.1 = a then 1 else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fstMarginal]
  | insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx]
      have hadd : ∀ μ₁ μ₂, fstMarginal a (μ₁ + μ₂) = fstMarginal a μ₁ + fstMarginal a μ₂ := by
        intro μ₁ μ₂; unfold fstMarginal
        exact Finsupp.sum_add_index' (fun e => by split_ifs <;> rfl)
          (fun e c₁ c₂ => by split_ifs <;> simp)
      rw [hadd, ih]
      congr 1; unfold fstMarginal
      rw [Finsupp.sum_single_index (by split_ifs <;> rfl)]

/-- `sndMarginal` on a sum of single variables counts matching second coordinates. -/
theorem sndMarginal_sum_single {n : ℕ} {ι : Type*} (b : Fin n) (s : Finset ι) (φ : ι → UpperLeIdx n) :
    sndMarginal b (∑ k ∈ s, Finsupp.single (φ k) 1) = ∑ k ∈ s, if (φ k).1.2 = b then 1 else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sndMarginal]
  | insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx]
      have hadd : ∀ μ₁ μ₂, sndMarginal b (μ₁ + μ₂) = sndMarginal b μ₁ + sndMarginal b μ₂ := by
        intro μ₁ μ₂; unfold sndMarginal
        exact Finsupp.sum_add_index' (fun e => by split_ifs <;> rfl)
          (fun e c₁ c₂ => by split_ifs <;> simp)
      rw [hadd, ih]
      congr 1; unfold sndMarginal
      rw [Finsupp.sum_single_index (by split_ifs <;> rfl)]

/-- **Triangular Monomial Uniqueness (`permMono_eq_diagMono_imp`):**
If `(I₀, J₀)` is standard, `∑ x ∈ I', x.val ≤ ∑ x ∈ I₀, x.val`, and
`permMono (I'.orderEmbOfFin hI') (J'.orderEmbOfFin hJ') σ = diagMono I₀ J₀ hI₀ hJ₀`, then
`I' = I₀`, `J' = J₀`, and `σ = 1`. -/
theorem permMono_eq_diagMono_imp {n t : ℕ} {I₀ J₀ I' J' : Finset (Fin n)}
    (hI₀ : I₀.card = t) (hJ₀ : J₀.card = t) (hI' : I'.card = t) (hJ' : J'.card = t)
    (hstd : ∀ k : Fin t, I₀.orderEmbOfFin hI₀ k ≤ J₀.orderEmbOfFin hJ₀ k)
    (hsum : ∑ x ∈ I', x.val ≤ ∑ x ∈ I₀, x.val)
    {σ : Equiv.Perm (Fin t)}
    (heq : permMono (I'.orderEmbOfFin hI') (J'.orderEmbOfFin hJ') σ = diagMono I₀ J₀ hI₀ hJ₀) :
    I' = I₀ ∧ J' = J₀ ∧ σ = 1 := by
  have hdiag_wt : edgeMinSum (diagMono I₀ J₀ hI₀ hJ₀) = ∑ x ∈ I₀, x.val :=
    (edgeMinSum_permMono_le hI₀ hJ₀ 1).2.mpr (fun k => hstd k)
  have hle_wt : edgeMinSum (permMono (I'.orderEmbOfFin hI') (J'.orderEmbOfFin hJ') σ) ≤
      ∑ x ∈ I', x.val := (edgeMinSum_permMono_le hI' hJ' σ).1
  have heq_wt : edgeMinSum (permMono (I'.orderEmbOfFin hI') (J'.orderEmbOfFin hJ') σ) =
      ∑ x ∈ I', x.val := by rw [heq, hdiag_wt] at hle_wt ⊢; omega
  have hord' : ∀ k : Fin t, I'.orderEmbOfFin hI' k ≤ J'.orderEmbOfFin hJ' (σ k) :=
    (edgeMinSum_permMono_le hI' hJ' σ).2.mp heq_wt
  -- Helper: marginal of an injective map is `1` on its range and `0` outside
  have hmarg_inj : ∀ {S : Finset (Fin n)} (hS : S.card = t) (π : Equiv.Perm (Fin t)) (a : Fin n),
      (∑ k : Fin t, if S.orderEmbOfFin hS (π k) = a then (1 : ℕ) else 0) = if a ∈ S then 1 else 0 := by
    intro S hS π a
    by_cases ha : a ∈ S
    · rw [ite_pos' ha]
      have hmem : a ∈ Set.range (S.orderEmbOfFin hS) := by rw [Finset.range_orderEmbOfFin]; exact ha
      rcases hmem with ⟨k₀, hk₀⟩
      rw [Finset.sum_eq_single (π.symm k₀)]
      · rw [Equiv.apply_symm_apply, hk₀, ite_pos' rfl]
      · intro k _ hk
        have hne : S.orderEmbOfFin hS (π k) ≠ a := fun h => by
          apply hk; apply π.injective
          rw [Equiv.apply_symm_apply]
          exact (S.orderEmbOfFin hS).injective (h.trans hk₀.symm)
        rw [ite_neg' hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_neg' ha]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hne : S.orderEmbOfFin hS (π k) ≠ a := fun h => ha (h ▸ Finset.orderEmbOfFin_mem S hS (π k))
      rw [ite_neg' hne]
  have hI_eq : I' = I₀ := by
    ext a
    have h1 := congrArg (fstMarginal a) heq
    unfold diagMono at h1; unfold permMono at h1
    simp only [Equiv.Perm.one_apply] at h1
    rw [fstMarginal_sum_single, fstMarginal_sum_single] at h1
    have hL : (∑ k : Fin t, if (symIdx (I'.orderEmbOfFin hI' k) (J'.orderEmbOfFin hJ' (σ k))).1.1 = a
        then 1 else 0) = if a ∈ I' then 1 else 0 := by
      have hc : ∀ k : Fin t, (symIdx (I'.orderEmbOfFin hI' k) (J'.orderEmbOfFin hJ' (σ k))).1.1 =
          I'.orderEmbOfFin hI' k := fun k => by rw [symIdx_of_le (hord' k)]
      simp_rw [hc]
      exact hmarg_inj hI' 1 a
    have hR : (∑ k : Fin t, if (symIdx (I₀.orderEmbOfFin hI₀ k) (J₀.orderEmbOfFin hJ₀ k)).1.1 = a
        then 1 else 0) = if a ∈ I₀ then 1 else 0 := by
      have hc : ∀ k : Fin t, (symIdx (I₀.orderEmbOfFin hI₀ k) (J₀.orderEmbOfFin hJ₀ k)).1.1 =
          I₀.orderEmbOfFin hI₀ k := fun k => by rw [symIdx_of_le (hstd k)]
      simp_rw [hc]
      exact hmarg_inj hI₀ 1 a
    rw [hL, hR] at h1
    by_cases ha' : a ∈ I' <;> by_cases ha0 : a ∈ I₀ <;> simp [ha', ha0] at h1 ⊢
  have hJ_eq : J' = J₀ := by
    ext b
    have h1 := congrArg (sndMarginal b) heq
    unfold diagMono at h1; unfold permMono at h1
    simp only [Equiv.Perm.one_apply] at h1
    rw [sndMarginal_sum_single, sndMarginal_sum_single] at h1
    have hL : (∑ k : Fin t, if (symIdx (I'.orderEmbOfFin hI' k) (J'.orderEmbOfFin hJ' (σ k))).1.2 = b
        then 1 else 0) = if b ∈ J' then 1 else 0 := by
      have hc : ∀ k : Fin t, (symIdx (I'.orderEmbOfFin hI' k) (J'.orderEmbOfFin hJ' (σ k))).1.2 =
          J'.orderEmbOfFin hJ' (σ k) := fun k => by rw [symIdx_of_le (hord' k)]
      simp_rw [hc]
      exact hmarg_inj hJ' σ b
    have hR : (∑ k : Fin t, if (symIdx (I₀.orderEmbOfFin hI₀ k) (J₀.orderEmbOfFin hJ₀ k)).1.2 = b
        then 1 else 0) = if b ∈ J₀ then 1 else 0 := by
      have hc : ∀ k : Fin t, (symIdx (I₀.orderEmbOfFin hI₀ k) (J₀.orderEmbOfFin hJ₀ k)).1.2 =
          J₀.orderEmbOfFin hJ₀ k := fun k => by rw [symIdx_of_le (hstd k)]
      simp_rw [hc]
      exact hmarg_inj hJ₀ 1 b
    rw [hL, hR] at h1
    by_cases hb' : b ∈ J' <;> by_cases hb0 : b ∈ J₀ <;> simp [hb', hb0] at h1 ⊢
  refine ⟨hI_eq, hJ_eq, ?_⟩
  subst hI_eq hJ_eq
  apply Equiv.ext; intro k
  let e : UpperLeIdx n := symIdx (I'.orderEmbOfFin hI' k) (J'.orderEmbOfFin hJ' (σ k))
  have hpos : 0 < (permMono (I'.orderEmbOfFin hI') (J'.orderEmbOfFin hJ') σ) e := by
    unfold permMono
    rw [Finsupp.finsetSum_apply]
    have hle := Finset.single_le_sum (f := fun i : Fin t =>
      (Finsupp.single (symIdx (I'.orderEmbOfFin hI' i) (J'.orderEmbOfFin hJ' (σ i))) 1) e)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    have h1 : (Finsupp.single (symIdx (I'.orderEmbOfFin hI' k) (J'.orderEmbOfFin hJ' (σ k))) 1) e = 1 :=
      Finsupp.single_eq_same
    rw [h1] at hle
    exact Nat.lt_of_lt_of_le Nat.zero_lt_one hle
  rw [heq] at hpos
  unfold diagMono at hpos; unfold permMono at hpos
  simp only [Equiv.Perm.one_apply] at hpos
  rw [Finsupp.finsetSum_apply] at hpos
  have hex : ∃ k' ∈ (Finset.univ : Finset (Fin t)),
      (Finsupp.single (symIdx (I'.orderEmbOfFin hI₀ k') (J'.orderEmbOfFin hJ₀ k')) 1) e ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : ∑ k' : Fin t, (Finsupp.single (symIdx (I'.orderEmbOfFin hI₀ k')
        (J'.orderEmbOfFin hJ₀ k')) 1) e = 0 := Finset.sum_eq_zero fun k' hk' => hall k' hk'
    rw [h0] at hpos; exact Nat.lt_irrefl 0 hpos
  rcases hex with ⟨k', _, hk'⟩
  have he_eq : symIdx (I'.orderEmbOfFin hI₀ k') (J'.orderEmbOfFin hJ₀ k') = e := by
    by_contra hne; exact hk' (Finsupp.single_eq_of_ne (Ne.symm hne))
  have hfst := congrArg (fun z : UpperLeIdx n => z.1.1) he_eq
  have hsnd := congrArg (fun z : UpperLeIdx n => z.1.2) he_eq
  dsimp only [e] at hfst hsnd
  rw [symIdx_of_le (hstd k'), symIdx_of_le (hord' k)] at hfst hsnd
  have hk_eq : k' = k := (I'.orderEmbOfFin hI').injective hfst
  subst hk_eq
  exact ((J'.orderEmbOfFin hJ').injective hsnd).symm

/-- Coefficient of `diagMono I₀ J₀` in `sdetMinor K I' J'` is `1` when `(I', J') = (I₀, J₀)` and
`0` whenever `(I', J') ≠ (I₀, J₀)` with `∑ x ∈ I', x.val ≤ ∑ x ∈ I₀, x.val`. -/
theorem coeff_sdetMinor_diagMono (K : Type*) [Field K] {n t : ℕ}
    {I₀ J₀ I' J' : Finset (Fin n)} (hI₀ : I₀.card = t) (hJ₀ : J₀.card = t)
    (hI' : I'.card = t) (hJ' : J'.card = t)
    (hstd : ∀ k : Fin t, I₀.orderEmbOfFin hI₀ k ≤ J₀.orderEmbOfFin hJ₀ k)
    (hsum : ∑ x ∈ I', x.val ≤ ∑ x ∈ I₀, x.val) :
    (sdetMinor K I' J' hI' hJ').coeff (diagMono I₀ J₀ hI₀ hJ₀) =
      if I' = I₀ ∧ J' = J₀ then 1 else 0 := by
  unfold sdetMinor
  rw [sdetSubDet_eq_sum_permMono, MvPolynomial.coeff_sum]
  by_cases hij : I' = I₀ ∧ J' = J₀
  · rw [ite_pos' hij]
    rcases hij with ⟨rfl, rfl⟩
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin t))]
    · simp [diagMono]
    · intro σ _ hσ
      rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul]
      have hne : permMono (I'.orderEmbOfFin hI') (J'.orderEmbOfFin hJ') σ ≠ diagMono I' J' hI₀ hJ₀ :=
        fun h => hσ (permMono_eq_diagMono_imp hI₀ hJ₀ hI' hJ' hstd hsum h).2.2
      rw [ite_neg' hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_neg' hij]
    refine Finset.sum_eq_zero fun σ _ => ?_
    rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul]
    have hne : permMono (I'.orderEmbOfFin hI') (J'.orderEmbOfFin hJ') σ ≠ diagMono I₀ J₀ hI₀ hJ₀ :=
      fun h => hij ⟨(permMono_eq_diagMono_imp hI₀ hJ₀ hI' hJ' hstd hsum h).1,
        (permMono_eq_diagMono_imp hI₀ hJ₀ hI' hJ' hstd hsum h).2.1⟩
    rw [ite_neg' hne, mul_zero]

/-- **Linear Independence of Standard Symmetric Minors (`linearIndependent_stdSdetMinors`):**
Over every field `K`, the family `{ stdSdetMinor K p | p ∈ stdPairs n t }` is linearly independent
over `K`. -/
theorem linearIndependent_stdSdetMinors (K : Type*) [Field K] (n t : ℕ) :
    LinearIndependent K (stdSdetMinor K (n := n) (t := t)) := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum
  by_contra hnot
  push Not at hnot
  let s' := s.filter fun p => g p ≠ 0
  have hs'_ne : s'.Nonempty := by
    rcases hnot with ⟨p, hp, hgp⟩
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, hgp⟩⟩
  obtain ⟨p₀, hp₀_mem, hp₀_max⟩ :=
    Finset.exists_max_image s' (fun p => ∑ x ∈ p.1.1, x.val) hs'_ne
  have hp₀_s : p₀ ∈ s := (Finset.mem_filter.mp hp₀_mem).1
  have hgp₀ : g p₀ ≠ 0 := (Finset.mem_filter.mp hp₀_mem).2
  have hstd₀ := isStandardPair_iff.mp (mem_stdPairs.mp p₀.2)
  let hI₀ := hstd₀.choose
  let hJ₀ := hstd₀.choose_spec.choose
  have hle₀ : ∀ k : Fin t, p₀.1.1.orderEmbOfFin hI₀ k ≤ p₀.1.2.orderEmbOfFin hJ₀ k :=
    hstd₀.choose_spec.choose_spec
  have hcoeff := congrArg (fun f : MvPolynomial (UpperLeIdx n) K =>
    f.coeff (diagMono p₀.1.1 p₀.1.2 hI₀ hJ₀)) hsum
  rw [MvPolynomial.coeff_sum] at hcoeff
  have hzero_coeff : (0 : MvPolynomial (UpperLeIdx n) K).coeff (diagMono p₀.1.1 p₀.1.2 hI₀ hJ₀) = 0 := by
    simp
  rw [hzero_coeff] at hcoeff
  have hval : ∑ p ∈ s, (g p • stdSdetMinor K p).coeff (diagMono p₀.1.1 p₀.1.2 hI₀ hJ₀) = g p₀ := by
    rw [Finset.sum_eq_single p₀]
    · rw [MvPolynomial.coeff_smul, smul_eq_mul]
      have hc := coeff_sdetMinor_diagMono K hI₀ hJ₀ hI₀ hJ₀ hle₀ le_rfl
      simp only [and_self, ↓reduceIte] at hc
      change g p₀ * (sdetMinor K p₀.1.1 p₀.1.2 hI₀ hJ₀).coeff _ = g p₀
      rw [hc, mul_one]
    · intro p hp hne
      rw [MvPolynomial.coeff_smul, smul_eq_mul]
      by_cases hgp : g p = 0
      · rw [hgp, zero_mul]
      · have hle_sum : ∑ x ∈ p.1.1, x.val ≤ ∑ x ∈ p₀.1.1, x.val :=
          hp₀_max p (Finset.mem_filter.mpr ⟨hp, hgp⟩)
        have hstdp := isStandardPair_iff.mp (mem_stdPairs.mp p.2)
        have hc := coeff_sdetMinor_diagMono K hI₀ hJ₀ hstdp.choose hstdp.choose_spec.choose hle₀ hle_sum
        have hne_pair : ¬ (p.1.1 = p₀.1.1 ∧ p.1.2 = p₀.1.2) := fun ⟨h1, h2⟩ =>
          hne (Subtype.ext (Prod.ext h1 h2))
        rw [ite_neg' hne_pair] at hc
        change g p * (sdetMinor K p.1.1 p.1.2 _ _).coeff _ = 0
        rw [hc, mul_zero]
    · intro h; exact absurd hp₀_s h
  rw [hval] at hcoeff
  exact hgp₀ hcoeff

/-! ## Section 2: Symmetric Plücker Straightening Involution -/

/-- Canonical strictly injective integer key on `UpperLeIdx n`. -/
def edgeKey {n : ℕ} (e : UpperLeIdx n) : ℕ :=
  e.1.1.val * n + e.1.2.val

/-- `edgeKey` is injective on `UpperLeIdx n`. -/
theorem edgeKey_injective (n : ℕ) : Function.Injective (edgeKey (n := n)) := by
  intro e₁ e₂ h
  unfold edgeKey at h
  have h1 : e₁.1.2.val < n := e₁.1.2.isLt
  have h2 : e₂.1.2.val < n := e₂.1.2.isLt
  have hq : e₁.1.1.val = e₂.1.1.val := by
    have hdiv := congrArg (· / n) h
    have hn : 0 < n := Nat.zero_lt_of_lt h1
    rw [mul_comm e₁.1.1.val n, mul_comm e₂.1.1.val n, Nat.mul_add_div hn, Nat.mul_add_div hn,
      Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2, add_zero, add_zero] at hdiv
    exact hdiv
  have hr : e₁.1.2.val = e₂.1.2.val := by rw [hq] at h; omega
  exact Subtype.ext (Prod.ext (Fin.ext hq) (Fin.ext hr))

/-- Given `A ⊆ Fin n` of size `m`, `a ∈ A`, and `b ∉ A`, the cardinality of `insert b (A.erase a)`
equals `m`. -/
theorem card_insert_erase {n m : ℕ} {A : Finset (Fin n)} (hA : A.card = m)
    {a b : Fin n} (ha : a ∈ A) (hb : b ∉ A) :
    (insert b (A.erase a)).card = m := by
  have hb' : b ∉ A.erase a := fun h => hb (Finset.mem_of_mem_erase h)
  rw [Finset.card_insert_of_notMem hb', Finset.card_erase_of_mem ha]
  have hpos : 1 ≤ A.card := Finset.one_le_card.mpr ⟨a, ha⟩
  omega

private theorem swapFinsetPerm_ex {n m : ℕ} {A : Finset (Fin n)} (hA : A.card = m)
    {a b : Fin n} (ha : a ∈ A) (hb : b ∉ A) (i : Fin m) :
    ∃ j : Fin m, (insert b (A.erase a)).orderEmbOfFin (card_insert_erase hA ha hb) j =
      if A.orderEmbOfFin hA i = a then b else A.orderEmbOfFin hA i := by
  have hmem : (if A.orderEmbOfFin hA i = a then b else A.orderEmbOfFin hA i) ∈
      insert b (A.erase a) := by
    by_cases hi : A.orderEmbOfFin hA i = a
    · rw [ite_pos' hi]; exact Finset.mem_insert_self b _
    · rw [ite_neg' hi]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
        ⟨hi, Finset.orderEmbOfFin_mem A hA i⟩)
  have hr : (if A.orderEmbOfFin hA i = a then b else A.orderEmbOfFin hA i) ∈
      Set.range ((insert b (A.erase a)).orderEmbOfFin (card_insert_erase hA ha hb)) := by
    rw [Finset.range_orderEmbOfFin]; exact hmem
  exact hr

/-- Unique permutation `p : Equiv.Perm (Fin m)` transporting `A.orderEmbOfFin` to
`(insert b (A.erase a)).orderEmbOfFin` after swapping `a ↦ b`. -/
noncomputable def swapFinsetPerm {n m : ℕ} {A : Finset (Fin n)} (hA : A.card = m)
    {a b : Fin n} (ha : a ∈ A) (hb : b ∉ A) : Equiv.Perm (Fin m) :=
  let pFun : Fin m → Fin m := fun i => Classical.choose (swapFinsetPerm_ex hA ha hb i)
  have hp_inj : Function.Injective pFun := by
    intro i₁ i₂ h
    have h1 := Classical.choose_spec (swapFinsetPerm_ex hA ha hb i₁)
    have h2 := Classical.choose_spec (swapFinsetPerm_ex hA ha hb i₂)
    have hfeq : (if A.orderEmbOfFin hA i₁ = a then b else A.orderEmbOfFin hA i₁) =
        (if A.orderEmbOfFin hA i₂ = a then b else A.orderEmbOfFin hA i₂) :=
      h1.symm.trans ((congrArg ((insert b (A.erase a)).orderEmbOfFin (card_insert_erase hA ha hb))
        h).trans h2)
    by_cases hi1 : A.orderEmbOfFin hA i₁ = a <;> by_cases hi2 : A.orderEmbOfFin hA i₂ = a
    · exact (A.orderEmbOfFin hA).injective (hi1.trans hi2.symm)
    · rw [ite_pos' hi1, ite_neg' hi2] at hfeq
      exact absurd (hfeq ▸ Finset.orderEmbOfFin_mem A hA i₂) hb
    · rw [ite_neg' hi1, ite_pos' hi2] at hfeq
      exact absurd (hfeq.symm ▸ Finset.orderEmbOfFin_mem A hA i₁) hb
    · rw [ite_neg' hi1, ite_neg' hi2] at hfeq
      exact (A.orderEmbOfFin hA).injective hfeq
  Equiv.ofBijective pFun ((Finite.injective_iff_bijective).mp hp_inj)

/-- Defining pointwise transport law of `swapFinsetPerm`. -/
theorem orderEmbOfFin_swapFinsetPerm {n m : ℕ} {A : Finset (Fin n)} (hA : A.card = m)
    {a b : Fin n} (ha : a ∈ A) (hb : b ∉ A) (i : Fin m) :
    (insert b (A.erase a)).orderEmbOfFin (card_insert_erase hA ha hb)
        (swapFinsetPerm hA ha hb i) =
      if A.orderEmbOfFin hA i = a then b else A.orderEmbOfFin hA i :=
  Classical.choose_spec (swapFinsetPerm_ex hA ha hb i)

/-- Given `r < t`, `V ⊆ Fin n` of size `t + 1`, and `S ⊆ V` of size `t - r`, the complement
`V \ S` has size `r + 1`. -/
theorem card_sdiff_of_subset {n t r : ℕ} (hr : r < t) {V S : Finset (Fin n)}
    (hV : V.card = t + 1) (hSV : S ⊆ V) (hS : S.card = t - r) :
    (V \ S).card = r + 1 := by
  rw [Finset.card_sdiff_of_subset hSV, hV, hS]; omega

private theorem mergePerm_ex {n t r : ℕ} (hr : r < t) {V S : Finset (Fin n)}
    (hV : V.card = t + 1) (hSV : S ⊆ V) (hS : S.card = t - r) (k : Fin (t + 1)) :
    ∃ idx : Fin (t + 1), V.orderEmbOfFin hV idx =
      if hk : k.1 < r + 1 then (V \ S).orderEmbOfFin (card_sdiff_of_subset hr hV hSV hS) ⟨k.1, hk⟩
      else S.orderEmbOfFin hS ⟨k.1 - (r + 1), by omega⟩ := by
  have hmem : (if hk : k.1 < r + 1 then
      (V \ S).orderEmbOfFin (card_sdiff_of_subset hr hV hSV hS) ⟨k.1, hk⟩
      else S.orderEmbOfFin hS ⟨k.1 - (r + 1), by omega⟩) ∈ V := by
    by_cases hk : k.1 < r + 1
    · rw [dite_pos' hk]; exact (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem (V \ S) _ _)).1
    · rw [dite_neg' hk]; exact hSV (Finset.orderEmbOfFin_mem S hS _)
  have hr' : (if hk : k.1 < r + 1 then
      (V \ S).orderEmbOfFin (card_sdiff_of_subset hr hV hSV hS) ⟨k.1, hk⟩
      else S.orderEmbOfFin hS ⟨k.1 - (r + 1), by omega⟩) ∈ Set.range (V.orderEmbOfFin hV) := by
    rw [Finset.range_orderEmbOfFin]; exact hmem
  exact hr'

/-- Merge permutation `mergePerm hr hV hSV hS : Equiv.Perm (Fin (t + 1))` placing sorted `V \ S`
in positions `0 .. r` and sorted `S` in positions `r + 1 .. t`, indexed inside `V.orderEmbOfFin`. -/
noncomputable def mergePerm {n t r : ℕ} (hr : r < t) {V S : Finset (Fin n)}
    (hV : V.card = t + 1) (hSV : S ⊆ V) (hS : S.card = t - r) :
    Equiv.Perm (Fin (t + 1)) :=
  let pFun : Fin (t + 1) → Fin (t + 1) := fun k => Classical.choose (mergePerm_ex hr hV hSV hS k)
  have hp_inj : Function.Injective pFun := by
    intro k₁ k₂ h
    have h1 := Classical.choose_spec (mergePerm_ex hr hV hSV hS k₁)
    have h2 := Classical.choose_spec (mergePerm_ex hr hV hSV hS k₂)
    have hfeq := h1.symm.trans ((congrArg (V.orderEmbOfFin hV) h).trans h2)
    by_cases h1lt : k₁.1 < r + 1 <;> by_cases h2lt : k₂.1 < r + 1
    · rw [dite_pos' h1lt, dite_pos' h2lt] at hfeq
      have hv := congrArg Fin.val (((V \ S).orderEmbOfFin _).injective hfeq)
      exact Fin.ext hv
    · rw [dite_pos' h1lt, dite_neg' h2lt] at hfeq
      exact absurd (hfeq ▸ Finset.orderEmbOfFin_mem S hS _)
        (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem (V \ S) _ _)).2
    · rw [dite_neg' h1lt, dite_pos' h2lt] at hfeq
      exact absurd (hfeq.symm ▸ Finset.orderEmbOfFin_mem S hS _)
        (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem (V \ S) _ _)).2
    · rw [dite_neg' h1lt, dite_neg' h2lt] at hfeq
      have hv := congrArg Fin.val ((S.orderEmbOfFin hS).injective hfeq)
      dsimp only at hv; exact Fin.ext (by omega)
  Equiv.ofBijective pFun ((Finite.injective_iff_bijective).mp hp_inj)

/-- Defining pointwise identity of `mergePerm`. -/
theorem orderEmbOfFin_mergePerm {n t r : ℕ} (hr : r < t) {V S : Finset (Fin n)}
    (hV : V.card = t + 1) (hSV : S ⊆ V) (hS : S.card = t - r) (k : Fin (t + 1)) :
    V.orderEmbOfFin hV (mergePerm hr hV hSV hS k) =
      if hk : k.1 < r + 1 then (V \ S).orderEmbOfFin (card_sdiff_of_subset hr hV hSV hS) ⟨k.1, hk⟩
      else S.orderEmbOfFin hS ⟨k.1 - (r + 1), by omega⟩ :=
  Classical.choose_spec (mergePerm_ex hr hV hSV hS k)

/-- Block-permutation embedding of `p₁ : Perm (Fin a)` and `p₂ : Perm (Fin b)` into
`Perm (Fin m)` whenever `a + b = m`. -/
def blockSumPerm {a b m : ℕ} (hab : a + b = m)
    (p₁ : Equiv.Perm (Fin a)) (p₂ : Equiv.Perm (Fin b)) : Equiv.Perm (Fin m) :=
  (finSumFinEquiv.trans (finCongr hab)).permCongr (Equiv.sumCongr p₁ p₂)

/-- Exact sign homomorphism of `blockSumPerm`. -/
theorem sign_blockSumPerm {a b m : ℕ} (hab : a + b = m)
    (p₁ : Equiv.Perm (Fin a)) (p₂ : Equiv.Perm (Fin b)) :
    Equiv.Perm.sign (blockSumPerm hab p₁ p₂) = Equiv.Perm.sign p₁ * Equiv.Perm.sign p₂ := by
  unfold blockSumPerm
  rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]

/-- Pointwise evaluation of `blockSumPerm hab p₁ p₂` on `k : Fin m`. -/
theorem blockSumPerm_apply {a b m : ℕ} (hab : a + b = m)
    (p₁ : Equiv.Perm (Fin a)) (p₂ : Equiv.Perm (Fin b)) (k : Fin m) :
    (blockSumPerm hab p₁ p₂ k).val =
      if hk : k.val < a then (p₁ ⟨k.val, hk⟩).val
      else a + (p₂ ⟨k.val - a, by omega⟩).val := by
  unfold blockSumPerm
  rw [Equiv.permCongr_apply]
  by_cases hk : k.val < a
  · rw [dite_pos' hk]
    have hpre : (finSumFinEquiv.trans (finCongr hab)).symm k = Sum.inl ⟨k.val, hk⟩ := by
      apply (finSumFinEquiv.trans (finCongr hab)).injective
      rw [Equiv.apply_symm_apply]
      apply Fin.ext; simp [finSumFinEquiv]
    rw [hpre]; simp [finSumFinEquiv]
  · rw [dite_neg' hk]
    have hpre : (finSumFinEquiv.trans (finCongr hab)).symm k = Sum.inr ⟨k.val - a, by omega⟩ := by
      apply (finSumFinEquiv.trans (finCongr hab)).injective
      rw [Equiv.apply_symm_apply]
      apply Fin.ext; simp [finSumFinEquiv]; omega
    rw [hpre]; simp [finSumFinEquiv]

/-- **Symmetric Plücker Alternating-Sum Identity (`plucker_alt_sum_eq_zero`):**
Given `r < t`, a `(t + 1)`-element subset `V ⊆ Fin n`, and fixed left-row / right-column tuples
`rowL : Fin r → Fin n` and `colR : Fin (t - 1 - r) → Fin n`, the alternating sum over all
`S ⊆ V` of size `t - r` weighted by `sign (mergePerm S)` vanishes identically over every
`[Field K] [CharZero K]`. -/
theorem plucker_alt_sum_eq_zero (K : Type*) [Field K] [CharZero K] {n t r : ℕ} (hr : r < t)
    {V : Finset (Fin n)} (hV : V.card = t + 1)
    (rowL : Fin r → Fin n) (colR : Fin (t - 1 - r) → Fin n) :
    (∑ S : { S : Finset (Fin n) // S ∈ V.powersetCard (t - r) },
      let hSV : S.1 ⊆ V := (Finset.mem_powersetCard.mp S.2).1
      let hS : S.1.card = t - r := (Finset.mem_powersetCard.mp S.2).2
      let hT : (V \ S.1).card = r + 1 := card_sdiff_of_subset hr hV hSV hS
      let rowF : Fin t → Fin n := fun i =>
        if hi : i.1 < r then rowL ⟨i.1, hi⟩ else S.1.orderEmbOfFin hS ⟨i.1 - r, by omega⟩
      let colF : Fin t → Fin n := fun j =>
        if hj : j.1 < r + 1 then (V \ S.1).orderEmbOfFin hT ⟨j.1, hj⟩
        else colR ⟨j.1 - (r + 1), by omega⟩
      ((Equiv.Perm.sign (mergePerm hr hV hSV hS) : ℤ) : K) • sdetSubDet K rowF colF) = 0 := by
  classical
  let SubT := { S : Finset (Fin n) // S ∈ V.powersetCard (t - r) }
  let rowF (S : SubT) : Fin t → Fin n := fun i =>
    if hi : i.1 < r then rowL ⟨i.1, hi⟩
    else S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 ⟨i.1 - r, by omega⟩
  let colF (S : SubT) : Fin t → Fin n := fun j =>
    if hj : j.1 < r + 1 then
      (V \ S.1).orderEmbOfFin (card_sdiff_of_subset hr hV
        (Finset.mem_powersetCard.mp S.2).1 (Finset.mem_powersetCard.mp S.2).2) ⟨j.1, hj⟩
    else colR ⟨j.1 - (r + 1), by omega⟩
  let ε (S : SubT) : ℤˣ :=
    Equiv.Perm.sign (mergePerm hr hV (Finset.mem_powersetCard.mp S.2).1
      (Finset.mem_powersetCard.mp S.2).2)
  -- Crossing set `Cross σ = { k : Fin t | r ≤ k.1 ∧ (σ k).1 < r + 1 }` is always nonempty!
  let Cross (σ : Equiv.Perm (Fin t)) : Finset (Fin t) :=
    Finset.univ.filter fun k : Fin t => r ≤ k.1 ∧ (σ k).1 < r + 1
  have hCross_ne : ∀ σ : Equiv.Perm (Fin t), (Cross σ).Nonempty := by
    intro σ
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    let A := Finset.univ.filter fun j : Fin t => j.1 < r + 1
    let B := Finset.univ.filter fun k : Fin t => k.1 < r
    have hsub : A.image σ.symm ⊆ B := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hge
      have hmem : σ.symm j ∈ Cross σ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by simpa using hj.2⟩
      rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ σ.symm.injective] at hle
    have hA : A.card = r + 1 := by
      have heq : A = (Finset.univ : Finset (Fin (r + 1))).image (Fin.castLE (by omega)) := by
        ext j; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hj => ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨x, hx⟩ => by rw [← hx]; exact x.2⟩
      rw [heq, Finset.card_image_of_injective _ (Fin.castLE_injective _), Finset.card_univ,
        Fintype.card_fin]
    have hB : B.card = r := by
      have heq : B = (Finset.univ : Finset (Fin r)).image (Fin.castLE (by omega)) := by
        ext k; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hk => ⟨⟨k.1, hk⟩, rfl⟩, fun ⟨x, hx⟩ => by rw [← hx]; exact x.2⟩
      rw [heq, Finset.card_image_of_injective _ (Fin.castLE_injective _), Finset.card_univ,
        Fintype.card_fin]
    omega
  -- Edge key is strictly injective on `Cross σ` for any `S`!
  have hkey_inj : ∀ (S : SubT) (σ : Equiv.Perm (Fin t)) {k₁ k₂ : Fin t},
      k₁ ∈ Cross σ → k₂ ∈ Cross σ →
      edgeKey (symIdx (rowF S k₁) (colF S (σ k₁))) =
        edgeKey (symIdx (rowF S k₂) (colF S (σ k₂))) → k₁ = k₂ := by
    intro S σ k₁ k₂ hk1 hk2 heq
    have hsym := edgeKey_injective n heq
    have h1 := (Finset.mem_filter.mp hk1).2
    have h2 := (Finset.mem_filter.mp hk2).2
    have hu1 : rowF S k₁ ∈ S.1 := by
      dsimp only [rowF]; rw [dite_neg' (by omega)]
      exact Finset.orderEmbOfFin_mem S.1 _ _
    have hu2 : rowF S k₂ ∈ S.1 := by
      dsimp only [rowF]; rw [dite_neg' (by omega)]
      exact Finset.orderEmbOfFin_mem S.1 _ _
    have hv1 : colF S (σ k₁) ∉ S.1 := by
      dsimp only [colF]; rw [dite_pos' h1.2]
      exact (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem (V \ S.1) _ _)).2
    rcases (symIdx_eq_iff _ _ _ _).mp hsym with ⟨hrow, _⟩ | ⟨_, hcross⟩
    · dsimp only [rowF] at hrow
      rw [dite_neg' (by omega), dite_neg' (by omega)] at hrow
      have hv := congrArg Fin.val ((S.1.orderEmbOfFin _).injective hrow)
      dsimp only at hv; exact Fin.ext (by omega)
    · exact absurd (hcross ▸ hu2) hv1
  -- Minimum crossing index `minK S σ`
  let minK (S : SubT) (σ : Equiv.Perm (Fin t)) : Fin t :=
    Classical.choose (Finset.exists_min_image (Cross σ)
      (fun k => edgeKey (symIdx (rowF S k) (colF S (σ k)))) (hCross_ne σ))
  have hminK_spec : ∀ (S : SubT) (σ : Equiv.Perm (Fin t)),
      minK S σ ∈ Cross σ ∧
      ∀ k ∈ Cross σ,
        edgeKey (symIdx (rowF S (minK S σ)) (colF S (σ (minK S σ)))) ≤
          edgeKey (symIdx (rowF S k) (colF S (σ k))) :=
    fun S σ => Classical.choose_spec (Finset.exists_min_image (Cross σ)
      (fun k => edgeKey (symIdx (rowF S k) (colF S (σ k)))) (hCross_ne σ))
  -- Build the involution `step (S, σ) = (S', σ')`
  have hu_mem : ∀ (S : SubT) (σ : Equiv.Perm (Fin t)), rowF S (minK S σ) ∈ S.1 := fun S σ => by
    have hk : r ≤ (minK S σ).1 ∧ (σ (minK S σ)).1 < r + 1 :=
      (Finset.mem_filter.mp (hminK_spec S σ).1).2
    dsimp only [rowF]; rw [dite_neg' (by omega)]
    exact Finset.orderEmbOfFin_mem S.1 _ _
  have hv_mem : ∀ (S : SubT) (σ : Equiv.Perm (Fin t)), colF S (σ (minK S σ)) ∈ V \ S.1 :=
    fun S σ => by
      have hk : r ≤ (minK S σ).1 ∧ (σ (minK S σ)).1 < r + 1 :=
        (Finset.mem_filter.mp (hminK_spec S σ).1).2
      dsimp only [colF]; rw [dite_pos' hk.2]
      exact Finset.orderEmbOfFin_mem (V \ S.1) _ _
  let nextS (S : SubT) (σ : Equiv.Perm (Fin t)) : SubT :=
    let u := rowF S (minK S σ)
    let v := colF S (σ (minK S σ))
    ⟨insert v (S.1.erase u), Finset.mem_powersetCard.mpr ⟨fun x hx => by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact (Finset.mem_sdiff.mp (hv_mem S σ)).1
      · exact (Finset.mem_powersetCard.mp S.2).1 (Finset.mem_of_mem_erase hx'),
      card_insert_erase (Finset.mem_powersetCard.mp S.2).2 (hu_mem S σ)
        (Finset.mem_sdiff.mp (hv_mem S σ)).2⟩⟩
  have hT'_eq : ∀ (S : SubT) (σ : Equiv.Perm (Fin t)),
      V \ (nextS S σ).1 = insert (rowF S (minK S σ)) ((V \ S.1).erase (colF S (σ (minK S σ)))) := by
    intro S σ
    let u := rowF S (minK S σ)
    let v := colF S (σ (minK S σ))
    have huS : u ∈ S.1 := hu_mem S σ
    have hvT : v ∈ V \ S.1 := hv_mem S σ
    have huV : u ∈ V := (Finset.mem_powersetCard.mp S.2).1 huS
    have hvS : v ∉ S.1 := (Finset.mem_sdiff.mp hvT).2
    have huv : u ≠ v := fun h => hvS (h ▸ huS)
    ext x
    simp only [nextS, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨hxV, hnot⟩
      by_cases hxu : x = u
      · exact Or.inl hxu
      · right; refine ⟨fun hxv => hnot (Or.inl hxv), hxV, fun hxS => hnot (Or.inr ⟨hxu, hxS⟩)⟩
    · rintro (rfl | ⟨hxv, hxV, hxS⟩)
      · exact ⟨huV, fun h => by rcases h with h1 | ⟨h2, _⟩; exact huv h1; exact h2 rfl⟩
      · exact ⟨hxV, fun h => by rcases h with rfl | ⟨_, h2⟩; exact hxv rfl; exact hxS h2⟩
  let pS (S : SubT) (σ : Equiv.Perm (Fin t)) : Equiv.Perm (Fin (t - r)) :=
    swapFinsetPerm (Finset.mem_powersetCard.mp S.2).2 (hu_mem S σ)
      (Finset.mem_sdiff.mp (hv_mem S σ)).2
  let pT (S : SubT) (σ : Equiv.Perm (Fin t)) : Equiv.Perm (Fin (r + 1)) :=
    swapFinsetPerm (card_sdiff_of_subset hr hV (Finset.mem_powersetCard.mp S.2).1
      (Finset.mem_powersetCard.mp S.2).2) (hv_mem S σ)
      (fun h => (Finset.mem_sdiff.mp h).2 (hu_mem S σ))
  let PS (S : SubT) (σ : Equiv.Perm (Fin t)) : Equiv.Perm (Fin t) :=
    blockSumPerm (by omega : r + (t - r) = t) (Equiv.refl (Fin r)) (pS S σ)
  let PT (S : SubT) (σ : Equiv.Perm (Fin t)) : Equiv.Perm (Fin t) :=
    blockSumPerm (by omega : (r + 1) + (t - 1 - r) = t) (pT S σ) (Equiv.refl (Fin (t - 1 - r)))
  let nextσ (S : SubT) (σ : Equiv.Perm (Fin t)) : Equiv.Perm (Fin t) :=
    PT S σ * σ * (PS S σ)⁻¹
  -- Transport laws for `rowF (nextS S σ) (PS S σ k)` and `colF (nextS S σ) (PT S σ j)`
  have hrow_trans : ∀ (S : SubT) (σ : Equiv.Perm (Fin t)) (k : Fin t),
      rowF (nextS S σ) (PS S σ k) =
        if k = minK S σ then colF S (σ (minK S σ)) else rowF S k := by
    intro S σ k
    have hval := blockSumPerm_apply (by omega : r + (t - r) = t) (Equiv.refl (Fin r)) (pS S σ) k
    by_cases hk : k.1 < r
    · rw [dite_pos' hk] at hval
      have hne : k ≠ minK S σ := fun h => by
        have := (Finset.mem_filter.mp (hminK_spec S σ).1).2.1; rw [← h] at this; omega
      rw [ite_neg' hne]
      dsimp only [rowF]
      have hlt : (PS S σ k).1 < r := by change (blockSumPerm _ _ _ k).1 < r; rw [hval]; exact hk
      rw [dite_pos' hlt, dite_pos' hk]
      congr 1; apply Fin.ext; exact hval
    · rw [dite_neg' hk] at hval
      dsimp only [rowF]
      have hge : ¬ (PS S σ k).1 < r := by
        change ¬ (blockSumPerm _ _ _ k).1 < r; rw [hval]; omega
      rw [dite_neg' hge, dite_neg' hk]
      have hfin : (⟨(PS S σ k).1 - r, by omega⟩ : Fin (t - r)) = pS S σ ⟨k.1 - r, by omega⟩ := by
        apply Fin.ext; change (blockSumPerm _ _ _ k).1 - r = _; rw [hval]; omega
      rw [hfin]
      have htr := orderEmbOfFin_swapFinsetPerm (Finset.mem_powersetCard.mp S.2).2 (hu_mem S σ)
        (Finset.mem_sdiff.mp (hv_mem S σ)).2 ⟨k.1 - r, by omega⟩
      change (insert _ (S.1.erase _)).orderEmbOfFin _ _ = _
      rw [htr]
      have hiff : S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 ⟨k.1 - r, by omega⟩ =
          rowF S (minK S σ) ↔ k = minK S σ := by
        have hmk := (Finset.mem_filter.mp (hminK_spec S σ).1).2.1
        dsimp only [rowF]; rw [dite_neg' (by omega)]
        constructor
        · intro h; have hv := congrArg Fin.val ((S.1.orderEmbOfFin _).injective h)
          dsimp only at hv; exact Fin.ext (by omega)
        · intro h; subst h; rfl
      by_cases hke : k = minK S σ
      · rw [ite_pos' hke, ite_pos' (hiff.mpr hke)]
      · rw [ite_neg' hke, ite_neg' (fun h => hke (hiff.mp h))]
  have hcol_trans : ∀ (S : SubT) (σ : Equiv.Perm (Fin t)) (j : Fin t),
      colF (nextS S σ) (PT S σ j) =
        if j = σ (minK S σ) then rowF S (minK S σ) else colF S j := by
    intro S σ j
    have hval := blockSumPerm_apply (by omega : (r + 1) + (t - 1 - r) = t) (pT S σ)
      (Equiv.refl (Fin (t - 1 - r))) j
    by_cases hj : j.1 < r + 1
    · rw [dite_pos' hj] at hval
      dsimp only [colF]
      have hlt : (PT S σ j).1 < r + 1 := by
        change (blockSumPerm _ _ _ j).1 < r + 1; rw [hval]; exact (pT S σ ⟨j.1, hj⟩).2
      rw [dite_pos' hlt, dite_pos' hj]
      have hfin : (⟨(PT S σ j).1, hlt⟩ : Fin (r + 1)) = pT S σ ⟨j.1, hj⟩ := Fin.ext hval
      rw [hfin]
      have htr := orderEmbOfFin_swapFinsetPerm
        (card_sdiff_of_subset hr hV (Finset.mem_powersetCard.mp S.2).1
          (Finset.mem_powersetCard.mp S.2).2) (hv_mem S σ)
        (fun h => (Finset.mem_sdiff.mp h).2 (hu_mem S σ)) ⟨j.1, hj⟩
      have hT_ord : ∀ (A B : Finset (Fin n)) (hAB : A = B) (hA : A.card = r + 1) (hB : B.card = r + 1)
          (x : Fin (r + 1)), A.orderEmbOfFin hA x = B.orderEmbOfFin hB x := by
        rintro A _ rfl _ _ x; rfl
      rw [hT_ord _ _ (hT'_eq S σ) _ (card_insert_erase (card_sdiff_of_subset hr hV
        (Finset.mem_powersetCard.mp S.2).1 (Finset.mem_powersetCard.mp S.2).2) (hv_mem S σ)
        (fun h => (Finset.mem_sdiff.mp h).2 (hu_mem S σ))), htr]
      have hiff : (V \ S.1).orderEmbOfFin (card_sdiff_of_subset hr hV
            (Finset.mem_powersetCard.mp S.2).1 (Finset.mem_powersetCard.mp S.2).2) ⟨j.1, hj⟩ =
          colF S (σ (minK S σ)) ↔ j = σ (minK S σ) := by
        have hmk := (Finset.mem_filter.mp (hminK_spec S σ).1).2.2
        dsimp only [colF]; rw [dite_pos' hmk]
        constructor
        · intro h; have hv := congrArg Fin.val (((V \ S.1).orderEmbOfFin _).injective h)
          dsimp only at hv; exact Fin.ext hv
        · intro h; subst h; rfl
      by_cases hje : j = σ (minK S σ)
      · rw [ite_pos' hje, ite_pos' (hiff.mpr hje)]
      · rw [ite_neg' hje, ite_neg' (fun h => hje (hiff.mp h))]
    · rw [dite_neg' hj] at hval
      have hne : j ≠ σ (minK S σ) := fun h => by
        have := (Finset.mem_filter.mp (hminK_spec S σ).1).2.2; rw [← h] at this; omega
      rw [ite_neg' hne]
      dsimp only [colF]
      have hge : ¬ (PT S σ j).1 < r + 1 := by
        change ¬ (blockSumPerm _ _ _ j).1 < r + 1; rw [hval]; omega
      rw [dite_neg' hge, dite_neg' hj]
      congr 1; apply Fin.ext; change (blockSumPerm _ _ _ j).1 - (r + 1) = j.1 - (r + 1)
      rw [hval]; simp
  -- Every edge `(k, σ k)` keeps its exact `symIdx` under `(nextS, nextσ)` at `PS S σ k`!
  have hedge_trans : ∀ (S : SubT) (σ : Equiv.Perm (Fin t)) (k : Fin t),
      symIdx (rowF (nextS S σ) (PS S σ k)) (colF (nextS S σ) (nextσ S σ (PS S σ k))) =
        symIdx (rowF S k) (colF S (σ k)) := by
    intro S σ k
    have hnext : nextσ S σ (PS S σ k) = PT S σ (σ k) := by
      dsimp only [nextσ]; simp
    rw [hnext, hrow_trans, hcol_trans]
    by_cases hk : k = minK S σ
    · subst hk; rw [ite_pos' rfl, ite_pos' rfl]; exact symIdx_comm _ _
    · rw [ite_neg' hk, ite_neg' (fun h => hk (σ.injective h))]
  -- Crossing set preservation: `PS S σ k ∈ Cross (nextσ S σ) ↔ k ∈ Cross σ`
  have hCross_iff : ∀ (S : SubT) (σ : Equiv.Perm (Fin t)) (k : Fin t),
      PS S σ k ∈ Cross (nextσ S σ) ↔ k ∈ Cross σ := by
    intro S σ k
    have hnext : nextσ S σ (PS S σ k) = PT S σ (σ k) := by dsimp only [nextσ]; simp
    have hvS := blockSumPerm_apply (by omega : r + (t - r) = t) (Equiv.refl (Fin r)) (pS S σ) k
    have hvT := blockSumPerm_apply (by omega : (r + 1) + (t - 1 - r) = t) (pT S σ)
      (Equiv.refl (Fin (t - 1 - r))) (σ k)
    simp only [Cross, Finset.mem_filter, Finset.mem_univ, true_and, hnext]
    constructor <;> rintro ⟨h1, h2⟩
    · refine ⟨?_, ?_⟩
      · by_contra hlt; push Not at hlt
        rw [dite_pos' hlt] at hvS; change r ≤ (blockSumPerm _ _ _ k).1 at h1; rw [hvS] at h1; omega
      · by_contra hge; push Not at hge
        rw [dite_neg' (by omega : ¬ (σ k).1 < r + 1)] at hvT
        change (blockSumPerm _ _ _ (σ k)).1 < r + 1 at h2; rw [hvT] at h2; omega
    · refine ⟨?_, ?_⟩
      · change r ≤ (blockSumPerm _ _ _ k).1; rw [hvS, dite_neg' (by omega)]; omega
      · change (blockSumPerm _ _ _ (σ k)).1 < r + 1; rw [hvT, dite_pos' h2]; exact (pT S σ _).2
  -- Unique minimum crossing index in `(nextS S σ, nextσ S σ)` is `PS S σ (minK S σ)`!
  have hminK_next : ∀ (S : SubT) (σ : Equiv.Perm (Fin t)),
      minK (nextS S σ) (nextσ S σ) = PS S σ (minK S σ) := by
    intro S σ
    let S' := nextS S σ
    let σ' := nextσ S σ
    have hmem_img : PS S σ (minK S σ) ∈ Cross σ' := (hCross_iff S σ _).mpr (hminK_spec S σ).1
    have hle1 := (hminK_spec S' σ').2 (PS S σ (minK S σ)) hmem_img
    have hpre_mem : (PS S σ)⁻¹ (minK S' σ') ∈ Cross σ := by
      rw [← hCross_iff S σ]; simpa using (hminK_spec S' σ').1
    have hle2 := (hminK_spec S σ).2 ((PS S σ)⁻¹ (minK S' σ')) hpre_mem
    have he1 : edgeKey (symIdx (rowF S' (PS S σ (minK S σ))) (colF S' (σ' (PS S σ (minK S σ))))) =
        edgeKey (symIdx (rowF S (minK S σ)) (colF S (σ (minK S σ)))) := by
      rw [hedge_trans]
    have he2 : edgeKey (symIdx (rowF S ((PS S σ)⁻¹ (minK S' σ')))
          (colF S (σ ((PS S σ)⁻¹ (minK S' σ'))))) =
        edgeKey (symIdx (rowF S' (minK S' σ')) (colF S' (σ' (minK S' σ')))) := by
      have := hedge_trans S σ ((PS S σ)⁻¹ (minK S' σ'))
      have hcancel : PS S σ ((PS S σ)⁻¹ (minK S' σ')) = minK S' σ' := Equiv.apply_symm_apply _ _
      rw [hcancel] at this
      exact congrArg edgeKey this.symm
    have heq_key : edgeKey (symIdx (rowF S' (minK S' σ')) (colF S' (σ' (minK S' σ')))) =
        edgeKey (symIdx (rowF S' (PS S σ (minK S σ))) (colF S' (σ' (PS S σ (minK S σ))))) := by
      omega
    exact hkey_inj S' σ' (hminK_spec S' σ').1 hmem_img heq_key
  -- Involution proof: `(nextS, nextσ)` is its own inverse!
  have hinvol : ∀ (S : SubT) (σ : Equiv.Perm (Fin t)),
      nextS (nextS S σ) (nextσ S σ) = S ∧ nextσ (nextS S σ) (nextσ S σ) = σ := by
    intro S σ
    let S' := nextS S σ
    let σ' := nextσ S σ
    have hmk' : minK S' σ' = PS S σ (minK S σ) := hminK_next S σ
    have hu' : rowF S' (minK S' σ') = colF S (σ (minK S σ)) := by
      rw [hmk', hrow_trans, ite_pos' rfl]
    have hv' : colF S' (σ' (minK S' σ')) = rowF S (minK S σ) := by
      have hσ' : σ' (PS S σ (minK S σ)) = PT S σ (σ (minK S σ)) := by dsimp only [σ', nextσ]; simp
      rw [hmk', hσ', hcol_trans, ite_pos' rfl]
    have hS'' : nextS S' σ' = S := by
      apply Subtype.ext
      change insert (colF S' (σ' (minK S' σ'))) (S'.1.erase (rowF S' (minK S' σ'))) = S.1
      rw [hu', hv']
      have huS := hu_mem S σ
      have hvS : colF S (σ (minK S σ)) ∉ S.1 := (Finset.mem_sdiff.mp (hv_mem S σ)).2
      have hne : colF S (σ (minK S σ)) ∉ S.1.erase (rowF S (minK S σ)) :=
        fun h => hvS (Finset.mem_of_mem_erase h)
      change insert (rowF S (minK S σ)) ((insert (colF S (σ (minK S σ)))
        (S.1.erase (rowF S (minK S σ)))).erase (colF S (σ (minK S σ)))) = S.1
      rw [Finset.erase_insert hne, Finset.insert_erase huS]
    -- Show `PS S' σ' = (PS S σ)⁻¹` and `PT S' σ' = (PT S σ)⁻¹` via `eq_inv_of_mul_eq_one_left`
    have hPS_inv : PS S' σ' = (PS S σ)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      apply Equiv.ext; intro k
      change PS S' σ' (PS S σ k) = k
      have hstep : rowF (nextS S' σ') (PS S' σ' (PS S σ k)) = rowF S k := by
        rw [hrow_trans S' σ' (PS S σ k), hv', hmk', hrow_trans S σ k]
        by_cases hx : k = minK S σ
        · subst hx; rw [ite_pos' rfl]
        · rw [ite_neg' (fun h => hx ((PS S σ).injective h)), ite_neg' hx]
      have hrow_eq : ∀ (A B : SubT) (hAB : A = B) (x : Fin t), rowF A x = rowF B x := by
        rintro A _ rfl x; rfl
      rw [hrow_eq _ _ hS''] at hstep
      have hv1 := blockSumPerm_apply (by omega : r + (t - r) = t) (Equiv.refl (Fin r)) (pS S σ) k
      have hv2 := blockSumPerm_apply (by omega : r + (t - r) = t) (Equiv.refl (Fin r)) (pS S' σ')
        (PS S σ k)
      by_cases hk : k.1 < r
      · rw [dite_pos' hk] at hv1
        have hlt1 : (PS S σ k).1 < r := by change (blockSumPerm _ _ _ k).1 < r; rw [hv1]; exact hk
        rw [dite_pos' hlt1] at hv2
        apply Fin.ext; change (blockSumPerm _ _ _ (PS S σ k)).1 = k.1
        rw [hv2]; exact hv1
      · rw [dite_neg' hk] at hv1
        have hge1 : ¬ (PS S σ k).1 < r := by
          change ¬ (blockSumPerm _ _ _ k).1 < r; rw [hv1]; omega
        rw [dite_neg' hge1] at hv2
        have hge2 : ¬ (PS S' σ' (PS S σ k)).1 < r := by
          change ¬ (blockSumPerm _ _ _ (PS S σ k)).1 < r; rw [hv2]; omega
        dsimp only [rowF] at hstep
        rw [dite_neg' hge2, dite_neg' hk] at hstep
        have hfin := congrArg Fin.val ((S.1.orderEmbOfFin _).injective hstep)
        dsimp only at hfin; exact Fin.ext (by omega)
    have hPT_inv : PT S' σ' = (PT S σ)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      apply Equiv.ext; intro j
      change PT S' σ' (PT S σ j) = j
      have hstep : colF (nextS S' σ') (PT S' σ' (PT S σ j)) = colF S j := by
        rw [hcol_trans S' σ' (PT S σ j), hu', hmk']
        have hσ' : σ' (PS S σ (minK S σ)) = PT S σ (σ (minK S σ)) := by dsimp only [σ', nextσ]; simp
        rw [hσ', hcol_trans S σ j]
        by_cases hj : j = σ (minK S σ)
        · subst hj; rw [ite_pos' rfl]
        · rw [ite_neg' (fun h => hj ((PT S σ).injective h)), ite_neg' hj]
      have hcol_eq : ∀ (A B : SubT) (hAB : A = B) (x : Fin t), colF A x = colF B x := by
        rintro A _ rfl x; rfl
      rw [hcol_eq _ _ hS''] at hstep
      have hv1 := blockSumPerm_apply (by omega : (r + 1) + (t - 1 - r) = t) (pT S σ)
        (Equiv.refl (Fin (t - 1 - r))) j
      have hv2 := blockSumPerm_apply (by omega : (r + 1) + (t - 1 - r) = t) (pT S' σ')
        (Equiv.refl (Fin (t - 1 - r))) (PT S σ j)
      by_cases hj : j.1 < r + 1
      · rw [dite_pos' hj] at hv1
        have hlt1 : (PT S σ j).1 < r + 1 := by
          change (blockSumPerm _ _ _ j).1 < r + 1; rw [hv1]; exact (pT S σ _).2
        rw [dite_pos' hlt1] at hv2
        have hlt2 : (PT S' σ' (PT S σ j)).1 < r + 1 := by
          change (blockSumPerm _ _ _ (PT S σ j)).1 < r + 1; rw [hv2]; exact (pT S' σ' _).2
        dsimp only [colF] at hstep
        rw [dite_pos' hlt2, dite_pos' hj] at hstep
        have hfin := congrArg Fin.val (((V \ S.1).orderEmbOfFin _).injective hstep)
        dsimp only at hfin; exact Fin.ext hfin
      · rw [dite_neg' hj] at hv1
        have hge1 : ¬ (PT S σ j).1 < r + 1 := by
          change ¬ (blockSumPerm _ _ _ j).1 < r + 1; rw [hv1]; omega
        rw [dite_neg' hge1] at hv2
        apply Fin.ext; change (blockSumPerm _ _ _ (PT S σ j)).1 = j.1
        rw [hv2]; simp only [Equiv.refl_apply]
        change r + 1 + ((blockSumPerm _ _ _ j).1 - (r + 1)) = j.1
        rw [hv1]; simp only [Equiv.refl_apply]; omega
    refine ⟨hS'', ?_⟩
    dsimp only [nextσ, σ']
    rw [hPT_inv, hPS_inv, inv_inv]
    group
  -- Monomial preservation: `permMono (rowF S') (colF S') σ' = permMono (rowF S) (colF S) σ`
  have hmono_eq : ∀ (S : SubT) (σ : Equiv.Perm (Fin t)),
      permMono (rowF (nextS S σ)) (colF (nextS S σ)) (nextσ S σ) =
        permMono (rowF S) (colF S) σ := by
    intro S σ
    unfold permMono
    rw [← Equiv.sum_comp (PS S σ)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hedge_trans S σ k]
  -- Sign reversal: `ε (nextS S σ) * sign (nextσ S σ) = - (ε S * sign σ)`!
  have hsign_rev : ∀ (S : SubT) (σ : Equiv.Perm (Fin t)),
      ε (nextS S σ) * Equiv.Perm.sign (nextσ S σ) = -(ε S * Equiv.Perm.sign σ) := by
    intro S σ
    let S' := nextS S σ
    let Q : Equiv.Perm (Fin (t + 1)) :=
      blockSumPerm (by omega : (r + 1) + (t - r) = t + 1) (pT S σ) (pS S σ)
    have hV_mem_u : rowF S (minK S σ) ∈ Set.range (V.orderEmbOfFin hV) := by
      rw [Finset.range_orderEmbOfFin]; exact (Finset.mem_powersetCard.mp S.2).1 (hu_mem S σ)
    have hV_mem_v : colF S (σ (minK S σ)) ∈ Set.range (V.orderEmbOfFin hV) := by
      rw [Finset.range_orderEmbOfFin]; exact (Finset.mem_sdiff.mp (hv_mem S σ)).1
    let pos_u : Fin (t + 1) := Classical.choose hV_mem_u
    let pos_v : Fin (t + 1) := Classical.choose hV_mem_v
    have hpos_u : V.orderEmbOfFin hV pos_u = rowF S (minK S σ) := Classical.choose_spec hV_mem_u
    have hpos_v : V.orderEmbOfFin hV pos_v = colF S (σ (minK S σ)) := Classical.choose_spec hV_mem_v
    have hpos_ne : pos_u ≠ pos_v := fun h =>
      (Finset.mem_sdiff.mp (hv_mem S σ)).2 ((hpos_v ▸ h ▸ hpos_u) ▸ hu_mem S σ)
    have hmerge_eq : mergePerm hr hV (Finset.mem_powersetCard.mp S'.2).1
          (Finset.mem_powersetCard.mp S'.2).2 * Q =
        Equiv.swap pos_u pos_v *
          mergePerm hr hV (Finset.mem_powersetCard.mp S.2).1 (Finset.mem_powersetCard.mp S.2).2 := by
      apply Equiv.ext; intro k
      apply (V.orderEmbOfFin hV).injective
      rw [Equiv.Perm.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply, Function.comp_apply]
      rw [orderEmbOfFin_mergePerm]
      have hQ := blockSumPerm_apply (by omega : (r + 1) + (t - r) = t + 1) (pT S σ) (pS S σ) k
      have hswap_val : ∀ idx : Fin (t + 1),
          V.orderEmbOfFin hV (Equiv.swap pos_u pos_v idx) =
            if V.orderEmbOfFin hV idx = rowF S (minK S σ) then colF S (σ (minK S σ))
            else if V.orderEmbOfFin hV idx = colF S (σ (minK S σ)) then rowF S (minK S σ)
            else V.orderEmbOfFin hV idx := by
        intro idx
        by_cases h1 : idx = pos_u
        · subst h1; rw [Equiv.swap_apply_left, hpos_u, ite_pos' rfl, hpos_v]
        · by_cases h2 : idx = pos_v
          · subst h2
            rw [Equiv.swap_apply_right, hpos_v,
              ite_neg' (fun h => h1 ((V.orderEmbOfFin hV).injective (hpos_v.trans (h.trans hpos_u.symm)))),
              ite_pos' rfl, hpos_u]
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2,
              ite_neg' (fun h => h1 ((V.orderEmbOfFin hV).injective (h.trans hpos_u.symm))),
              ite_neg' (fun h => h2 ((V.orderEmbOfFin hV).injective (h.trans hpos_v.symm)))]
      rw [hswap_val, orderEmbOfFin_mergePerm]
      by_cases hk : k.1 < r + 1
      · rw [dite_pos' hk] at hQ ⊢
        have hltQ : (Q k).1 < r + 1 := by change (blockSumPerm _ _ _ k).1 < r + 1; rw [hQ]; exact (pT S σ _).2
        rw [dite_pos' hltQ]
        have hfin : (⟨(Q k).1, hltQ⟩ : Fin (r + 1)) = pT S σ ⟨k.1, hk⟩ := Fin.ext hQ
        rw [hfin]
        have hT_ord : ∀ (A B : Finset (Fin n)) (hAB : A = B) (hA : A.card = r + 1) (hB : B.card = r + 1)
            (x : Fin (r + 1)), A.orderEmbOfFin hA x = B.orderEmbOfFin hB x := by
          rintro A _ rfl _ _ x; rfl
        rw [hT_ord _ _ (hT'_eq S σ) _ (card_insert_erase (card_sdiff_of_subset hr hV
          (Finset.mem_powersetCard.mp S.2).1 (Finset.mem_powersetCard.mp S.2).2) (hv_mem S σ)
          (fun h => (Finset.mem_sdiff.mp h).2 (hu_mem S σ))), orderEmbOfFin_swapFinsetPerm]
        have hT_c : (V \ S.1).card = r + 1 := card_sdiff_of_subset hr hV
          (Finset.mem_powersetCard.mp S.2).1 (Finset.mem_powersetCard.mp S.2).2
        have hne_u : (V \ S.1).orderEmbOfFin hT_c ⟨k.1, hk⟩ ≠ rowF S (minK S σ) := fun h =>
          (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem (V \ S.1) hT_c _)).2 (h ▸ hu_mem S σ)
        rw [ite_neg' hne_u]
      · rw [dite_neg' hk] at hQ ⊢
        have hgeQ : ¬ (Q k).1 < r + 1 := by change ¬ (blockSumPerm _ _ _ k).1 < r + 1; rw [hQ]; omega
        rw [dite_neg' hgeQ]
        have hfin : (⟨(Q k).1 - (r + 1), by omega⟩ : Fin (t - r)) = pS S σ ⟨k.1 - (r + 1), by omega⟩ := by
          apply Fin.ext; change (blockSumPerm _ _ _ k).1 - (r + 1) = _; rw [hQ]; omega
        rw [hfin]
        change (insert _ (S.1.erase _)).orderEmbOfFin _ _ = _
        rw [orderEmbOfFin_swapFinsetPerm]
        have hS_c : S.1.card = t - r := (Finset.mem_powersetCard.mp S.2).2
        have hne_v : S.1.orderEmbOfFin hS_c ⟨k.1 - (r + 1), by omega⟩ ≠ colF S (σ (minK S σ)) :=
          fun h => (Finset.mem_sdiff.mp (hv_mem S σ)).2 (h ▸ Finset.orderEmbOfFin_mem S.1 hS_c _)
        by_cases h1 : S.1.orderEmbOfFin hS_c ⟨k.1 - (r + 1), by omega⟩ = rowF S (minK S σ)
        · rw [ite_pos' h1, ite_pos' h1]
        · rw [ite_neg' h1, ite_neg' h1, ite_neg' hne_v]
    have hsign_m := congrArg Equiv.Perm.sign hmerge_eq
    rw [map_mul, map_mul, Equiv.Perm.sign_swap hpos_ne, sign_blockSumPerm] at hsign_m
    have hPS_sign : Equiv.Perm.sign (PS S σ) = Equiv.Perm.sign (pS S σ) := by
      dsimp only [PS]; rw [sign_blockSumPerm]
      change Equiv.Perm.sign (1 : Equiv.Perm (Fin r)) * _ = _; rw [map_one, one_mul]
    have hPT_sign : Equiv.Perm.sign (PT S σ) = Equiv.Perm.sign (pT S σ) := by
      dsimp only [PT]; rw [sign_blockSumPerm]
      change _ * Equiv.Perm.sign (1 : Equiv.Perm (Fin (t - 1 - r))) = _; rw [map_one, mul_one]
    have hinv_u : ∀ u : ℤˣ, u⁻¹ = u := fun u => by
      rcases Int.units_eq_one_or u with rfl | rfl <;> rfl
    dsimp only [nextσ]
    rw [map_mul, map_mul, map_inv, hinv_u, hPS_sign, hPT_sign]
    change ε S' * (Equiv.Perm.sign (pT S σ) * Equiv.Perm.sign σ * Equiv.Perm.sign (pS S σ)) = _
    have hsign_m' : ε S' * (Equiv.Perm.sign (pT S σ) * Equiv.Perm.sign (pS S σ)) = -ε S := by
      simpa [ε, neg_one_mul] using hsign_m
    calc
      ε S' * (Equiv.Perm.sign (pT S σ) * Equiv.Perm.sign σ * Equiv.Perm.sign (pS S σ))
          = (ε S' * (Equiv.Perm.sign (pT S σ) * Equiv.Perm.sign (pS S σ))) * Equiv.Perm.sign σ := by
            rw [mul_right_comm (Equiv.Perm.sign (pT S σ)) (Equiv.Perm.sign σ), ← mul_assoc]
      _ = (-ε S) * Equiv.Perm.sign σ := by rw [hsign_m']
      _ = -(ε S * Equiv.Perm.sign σ) := neg_mul _ _
  -- Combine into `Sum = -Sum` via the involution `invE : SubT × Perm (Fin t) ≃ SubT × Perm (Fin t)`!
  let invE : (SubT × Equiv.Perm (Fin t)) ≃ (SubT × Equiv.Perm (Fin t)) :=
    { toFun := fun p => (nextS p.1 p.2, nextσ p.1 p.2)
      invFun := fun p => (nextS p.1 p.2, nextσ p.1 p.2)
      left_inv := fun ⟨S, σ⟩ => Prod.ext (hinvol S σ).1 (hinvol S σ).2
      right_inv := fun ⟨S, σ⟩ => Prod.ext (hinvol S σ).1 (hinvol S σ).2 }
  have hexpand :
      (∑ S : SubT, ((ε S : ℤ) : K) • sdetSubDet K (rowF S) (colF S)) =
      ∑ p : SubT × Equiv.Perm (Fin t),
        (((ε p.1 * Equiv.Perm.sign p.2 : ℤˣ) : ℤ) : K) •
          MvPolynomial.monomial (permMono (rowF p.1) (colF p.1) p.2) (1 : K) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [sdetSubDet_eq_sum_permMono, Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [smul_smul, Units.val_mul, Int.cast_mul]
  change ∑ S : SubT, ((ε S : ℤ) : K) • sdetSubDet K (rowF S) (colF S) = 0
  rw [hexpand]
  let Tot := ∑ p : SubT × Equiv.Perm (Fin t),
    (((ε p.1 * Equiv.Perm.sign p.2 : ℤˣ) : ℤ) : K) •
      MvPolynomial.monomial (permMono (rowF p.1) (colF p.1) p.2) (1 : K)
  have hneg : Tot = -Tot := by
    dsimp only [Tot]
    conv_lhs => rw [← Equiv.sum_comp invE]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ⟨S, σ⟩ _ => ?_
    dsimp only [invE, Equiv.coe_fn_mk]
    rw [hmono_eq S σ, hsign_rev S σ, Units.val_neg, Int.cast_neg, neg_smul]
  have h2 : (2 : K) • Tot = 0 := by
    rw [two_smul]
    calc Tot + Tot = Tot + (-Tot) := by conv_rhs => rw [← hneg]
      _ = 0 := add_neg_cancel Tot
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- **Standard Symmetric Minors Span All Symmetric Minors (`sdetMinorSpace_eq_span_stdSdetMinors`):**
Over every `[Field K] [CharZero K]`, `sdetMinorSpace K n t = Submodule.span K (Set.range (stdSdetMinor K))`. -/
theorem sdetMinorSpace_eq_span_stdSdetMinors (K : Type*) [Field K] [CharZero K] (n t : ℕ) :
    sdetMinorSpace K n t = Submodule.span K (Set.range (stdSdetMinor K (n := n) (t := t))) := by
  classical
  refine le_antisymm ?_ ?_
  · -- Strong induction on `w = ∑ x ∈ I, x.val`
    have hmain : ∀ (w : ℕ) (I J : Finset (Fin n)) (hI : I.card = t) (hJ : J.card = t),
        ∑ x ∈ I, x.val = w →
        sdetMinor K I J hI hJ ∈
          Submodule.span K (Set.range (stdSdetMinor K (n := n) (t := t))) := by
      intro w
      induction w using Nat.strong_induction_on with
      | h w ih =>
          intro I J hI hJ hw
          by_cases hstd : isStandardPair t I J
          · refine Submodule.subset_span ⟨⟨(I, J), mem_stdPairs.mpr hstd⟩, ?_⟩
            rfl
          · -- Non-standard: pick minimum `r₀ : Fin t` with `J.orderEmbOfFin hJ r₀ < I.orderEmbOfFin hI r₀`
            have hfail : (Finset.univ.filter fun r : Fin t =>
                J.orderEmbOfFin hJ r < I.orderEmbOfFin hI r).Nonempty := by
              by_contra hemp
              rw [Finset.not_nonempty_iff_eq_empty] at hemp
              apply hstd
              rw [isStandardPair_iff]
              refine ⟨hI, hJ, fun k => ?_⟩
              by_contra hlt
              have hmem : k ∈ Finset.univ.filter (fun r : Fin t =>
                  J.orderEmbOfFin hJ r < I.orderEmbOfFin hI r) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ k, lt_of_not_ge hlt⟩
              rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
            let r₀ : Fin t := (Finset.univ.filter fun r : Fin t =>
              J.orderEmbOfFin hJ r < I.orderEmbOfFin hI r).min' hfail
            have hr₀_lt : J.orderEmbOfFin hJ r₀ < I.orderEmbOfFin hI r₀ :=
              (Finset.mem_filter.mp (Finset.min'_mem _ hfail)).2
            let I_left : Finset (Fin n) :=
              (Finset.univ.filter fun i : Fin t => i.1 < r₀.1).image (I.orderEmbOfFin hI)
            let I_right : Finset (Fin n) :=
              (Finset.univ.filter fun i : Fin t => r₀.1 ≤ i.1).image (I.orderEmbOfFin hI)
            let J_left : Finset (Fin n) :=
              (Finset.univ.filter fun j : Fin t => j.1 < r₀.1 + 1).image (J.orderEmbOfFin hJ)
            let V : Finset (Fin n) := J_left ∪ I_right
            have hdisj_JI : Disjoint J_left I_right := by
              rw [Finset.disjoint_left]
              intro x hxJ hxI
              rcases Finset.mem_image.mp hxJ with ⟨j, hj, rfl⟩
              rcases Finset.mem_image.mp hxI with ⟨i, hi, heq⟩
              have hjle : j ≤ r₀ := Fin.le_def.mpr (by have := (Finset.mem_filter.mp hj).2; omega)
              have hile : r₀ ≤ i := Fin.le_def.mpr (Finset.mem_filter.mp hi).2
              have h1 : J.orderEmbOfFin hJ j ≤ J.orderEmbOfFin hJ r₀ :=
                (J.orderEmbOfFin hJ).monotone hjle
              have h2 : I.orderEmbOfFin hI r₀ ≤ I.orderEmbOfFin hI i :=
                (I.orderEmbOfFin hI).monotone hile
              have hlt : J.orderEmbOfFin hJ j < I.orderEmbOfFin hI i :=
                lt_of_le_of_lt h1 (lt_of_lt_of_le hr₀_lt h2)
              exact ne_of_lt hlt heq.symm
            have hIr_card : I_right.card = t - r₀.1 := by
              rw [Finset.card_image_of_injective _ (I.orderEmbOfFin hI).injective]
              have heq : (Finset.univ.filter fun i : Fin t => r₀.1 ≤ i.1) =
                  (Finset.univ : Finset (Fin (t - r₀.1))).image
                    (fun a => ⟨r₀.1 + a.1, by omega⟩) := by
                ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
                exact ⟨fun hi => ⟨⟨i.1 - r₀.1, by omega⟩, Fin.ext (by dsimp only; omega)⟩,
                  fun ⟨a, ha⟩ => by rw [← ha]; dsimp; omega⟩
              rw [heq, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
                have := congrArg Fin.val h; dsimp at this; omega)), Finset.card_univ, Fintype.card_fin]
            have hJl_card : J_left.card = r₀.1 + 1 := by
              rw [Finset.card_image_of_injective _ (J.orderEmbOfFin hJ).injective]
              have heq : (Finset.univ.filter fun j : Fin t => j.1 < r₀.1 + 1) =
                  (Finset.univ : Finset (Fin (r₀.1 + 1))).image (Fin.castLE (by omega)) := by
                ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
                exact ⟨fun hj => ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨a, ha⟩ => by rw [← ha]; exact a.2⟩
              rw [heq, Finset.card_image_of_injective _ (Fin.castLE_injective _), Finset.card_univ,
                Fintype.card_fin]
            have hV : V.card = t + 1 := by
              rw [Finset.card_union_of_disjoint hdisj_JI, hJl_card, hIr_card]; omega
            let rowL : Fin r₀.1 → Fin n := fun i => I.orderEmbOfFin hI ⟨i.1, by omega⟩
            let colR : Fin (t - 1 - r₀.1) → Fin n := fun j =>
              J.orderEmbOfFin hJ ⟨r₀.1 + 1 + j.1, by omega⟩
            have hpl := plucker_alt_sum_eq_zero K r₀.2 hV rowL colR
            let S₀ : { S : Finset (Fin n) // S ∈ V.powersetCard (t - r₀.1) } :=
              ⟨I_right, Finset.mem_powersetCard.mpr ⟨Finset.subset_union_right, hIr_card⟩⟩
            -- At `S = S₀`, `rowF S₀ = I.orderEmbOfFin hI` and `colF S₀ = J.orderEmbOfFin hJ`!
            have hS₀_det : sdetSubDet K
                (fun i : Fin t => if hi : i.1 < r₀.1 then rowL ⟨i.1, hi⟩
                  else S₀.1.orderEmbOfFin (Finset.mem_powersetCard.mp S₀.2).2 ⟨i.1 - r₀.1, by omega⟩)
                (fun j : Fin t => if hj : j.1 < r₀.1 + 1 then
                  (V \ S₀.1).orderEmbOfFin (card_sdiff_of_subset r₀.2 hV
                    (Finset.mem_powersetCard.mp S₀.2).1 (Finset.mem_powersetCard.mp S₀.2).2) ⟨j.1, hj⟩
                  else colR ⟨j.1 - (r₀.1 + 1), by omega⟩) =
                sdetMinor K I J hI hJ := by
              unfold sdetMinor
              congr 1
              · funext i
                by_cases hi : i.1 < r₀.1
                · rw [dite_pos' hi]
                · rw [dite_neg' hi]
                  have hord : I_right.orderEmbOfFin hIr_card =
                      OrderEmbedding.ofStrictMono (fun a : Fin (t - r₀.1) =>
                        I.orderEmbOfFin hI ⟨r₀.1 + a.1, by omega⟩) (fun a b hab =>
                        (I.orderEmbOfFin hI).strictMono (by
                          simp only [Fin.lt_def] at hab ⊢; omega)) := by
                    symm
                    exact Finset.orderEmbOfFin_unique' hIr_card (fun a =>
                      Finset.mem_image.mpr ⟨⟨r₀.1 + a.1, by omega⟩,
                        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, rfl⟩)
                  have happ := congrArg (fun f => f ⟨i.1 - r₀.1, by omega⟩) hord
                  change I_right.orderEmbOfFin hIr_card ⟨i.1 - r₀.1, by omega⟩ = _
                  rw [happ]
                  change I.orderEmbOfFin hI ⟨r₀.1 + (i.1 - r₀.1), by omega⟩ = I.orderEmbOfFin hI i
                  congr 1; apply Fin.ext; dsimp only; omega
              · funext j
                by_cases hj : j.1 < r₀.1 + 1
                · rw [dite_pos' hj]
                  have hT0 : V \ I_right = J_left := Finset.union_sdiff_cancel_right hdisj_JI
                  have hord : (V \ I_right).orderEmbOfFin (card_sdiff_of_subset r₀.2 hV
                        Finset.subset_union_right hIr_card) =
                      OrderEmbedding.ofStrictMono (fun a : Fin (r₀.1 + 1) =>
                        J.orderEmbOfFin hJ ⟨a.1, by omega⟩) (fun a b hab =>
                        (J.orderEmbOfFin hJ).strictMono (by
                          simp only [Fin.lt_def] at hab ⊢; omega)) := by
                    symm
                    exact Finset.orderEmbOfFin_unique' _ (fun a => by
                      rw [hT0]
                      exact Finset.mem_image.mpr ⟨⟨a.1, by omega⟩,
                        Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩, rfl⟩)
                  have happ := congrArg (fun f => f ⟨j.1, hj⟩) hord
                  change (V \ I_right).orderEmbOfFin _ ⟨j.1, hj⟩ = _
                  rw [happ]; rfl
                · rw [dite_neg' hj]; dsimp only [colR]
                  congr 1; exact Fin.ext (by dsimp only; omega)
            -- Every `S ≠ S₀` produces either a duplicate row/col (`det = 0`) or a minor with strictly smaller `∑ I'`!
            have hother_mem : ∀ S : { S : Finset (Fin n) // S ∈ V.powersetCard (t - r₀.1) },
                S ≠ S₀ →
                sdetSubDet K
                  (fun i : Fin t => if hi : i.1 < r₀.1 then rowL ⟨i.1, hi⟩
                    else S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 ⟨i.1 - r₀.1, by omega⟩)
                  (fun j : Fin t => if hj : j.1 < r₀.1 + 1 then
                    (V \ S.1).orderEmbOfFin (card_sdiff_of_subset r₀.2 hV
                      (Finset.mem_powersetCard.mp S.2).1 (Finset.mem_powersetCard.mp S.2).2) ⟨j.1, hj⟩
                    else colR ⟨j.1 - (r₀.1 + 1), by omega⟩) ∈
                  Submodule.span K (Set.range (stdSdetMinor K (n := n) (t := t))) := by
              intro S hneS
              let fS : Fin t → Fin n := fun i =>
                if hi : i.1 < r₀.1 then rowL ⟨i.1, hi⟩
                else S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 ⟨i.1 - r₀.1, by omega⟩
              let gS : Fin t → Fin n := fun j =>
                if hj : j.1 < r₀.1 + 1 then
                  (V \ S.1).orderEmbOfFin (card_sdiff_of_subset r₀.2 hV
                    (Finset.mem_powersetCard.mp S.2).1 (Finset.mem_powersetCard.mp S.2).2) ⟨j.1, hj⟩
                else colR ⟨j.1 - (r₀.1 + 1), by omega⟩
              by_cases hf : Function.Injective fS
              · by_cases hg : Function.Injective gS
                · let I' := Finset.univ.image fS
                  let J' := Finset.univ.image gS
                  have hI' : I'.card = t := by
                    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
                  have hJ' : J'.card = t := by
                    rw [Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_fin]
                  -- `sdetSubDet K fS gS = ± sdetMinor K I' J' hI' hJ'`
                  have hsf : ∀ i : Fin t, ∃ k : Fin t, I'.orderEmbOfFin hI' k = fS i := fun i => by
                    have hmem : fS i ∈ Set.range (I'.orderEmbOfFin hI') := by
                      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem fS (Finset.mem_univ i)
                    exact hmem
                  have hsg : ∀ j : Fin t, ∃ k : Fin t, J'.orderEmbOfFin hJ' k = gS j := fun j => by
                    have hmem : gS j ∈ Set.range (J'.orderEmbOfFin hJ') := by
                      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem gS (Finset.mem_univ j)
                    exact hmem
                  choose pFun hpFun using hsf
                  choose qFun hqFun using hsg
                  let σf : Equiv.Perm (Fin t) := Equiv.ofBijective pFun
                    ((Finite.injective_iff_bijective).mp fun i₁ i₂ h =>
                      hf ((hpFun i₁).symm.trans ((congrArg _ h).trans (hpFun i₂))))
                  let σg : Equiv.Perm (Fin t) := Equiv.ofBijective qFun
                    ((Finite.injective_iff_bijective).mp fun j₁ j₂ h =>
                      hg ((hqFun j₁).symm.trans ((congrArg _ h).trans (hqFun j₂))))
                  have hdet_eq : sdetSubDet K fS gS =
                      (((Equiv.Perm.sign σf * Equiv.Perm.sign σg : ℤˣ) : ℤ) : K) •
                        sdetMinor K I' J' hI' hJ' := by
                    unfold sdetMinor; unfold sdetSubDet
                    have hmat : (symMat K n).submatrix fS gS =
                        (((symMat K n).submatrix (I'.orderEmbOfFin hI') (J'.orderEmbOfFin hJ')).submatrix
                          σf id).submatrix id σg := by
                      apply Matrix.ext; intro i j
                      simp only [Matrix.submatrix_apply, id_eq]
                      change symMat K n (fS i) (gS j) =
                        symMat K n (I'.orderEmbOfFin hI' (pFun i)) (J'.orderEmbOfFin hJ' (qFun j))
                      rw [hpFun i, hqFun j]
                    rw [hmat, Matrix.det_permute', Matrix.det_permute]
                    simp only [Units.val_mul, Int.cast_mul, MvPolynomial.smul_eq_C_mul,
                      ← map_intCast (MvPolynomial.C : K →+* _), map_mul]
                    ring
                  -- Strict decrease `∑ x ∈ I', x.val < w`!
                  have hI'_sum_lt : ∑ x ∈ I', x.val < w := by
                    rw [← hw]
                    have hsum_I' : ∑ x ∈ I', x.val = ∑ x ∈ I_left, x.val + ∑ x ∈ S.1, x.val := by
                      have hI'_eq : I' = I_left ∪ S.1 := by
                        ext x
                        simp only [I', Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union,
                          I_left, Finset.mem_filter]
                        constructor
                        · rintro ⟨i, rfl⟩
                          dsimp only [fS]
                          by_cases hi : i.1 < r₀.1
                          · rw [dite_pos' hi]; exact Or.inl ⟨i, hi, rfl⟩
                          · rw [dite_neg' hi]; exact Or.inr (Finset.orderEmbOfFin_mem S.1 _ _)
                        · rintro (⟨i, hi, rfl⟩ | hxS)
                          · refine ⟨i, ?_⟩; dsimp only [fS, rowL]; rw [dite_pos' hi]
                          · have hmem : x ∈ Set.range (S.1.orderEmbOfFin
                                (Finset.mem_powersetCard.mp S.2).2) := by
                              rw [Finset.range_orderEmbOfFin]; exact hxS
                            rcases hmem with ⟨a, rfl⟩
                            refine ⟨⟨r₀.1 + a.1, by omega⟩, ?_⟩
                            dsimp only [fS]; rw [dite_neg' (by simp)]
                            congr 1; exact Fin.ext (by simp)
                      have hdisj : Disjoint I_left S.1 := by
                        rw [Finset.disjoint_left]
                        intro x hxL hxS
                        rcases Finset.mem_image.mp hxL with ⟨i, hi, rfl⟩
                        have hmem : I.orderEmbOfFin hI i ∈ Set.range (S.1.orderEmbOfFin
                            (Finset.mem_powersetCard.mp S.2).2) := by
                          rw [Finset.range_orderEmbOfFin]; exact hxS
                        rcases hmem with ⟨a, ha⟩
                        have hi' : i.1 < r₀.1 := (Finset.mem_filter.mp hi).2
                        have hfeq : fS i = fS ⟨r₀.1 + a.1, by omega⟩ := by
                          dsimp only [fS]; rw [dite_pos' hi', dite_neg' (by simp)]
                          have : (⟨r₀.1 + a.1 - r₀.1, by omega⟩ : Fin (t - r₀.1)) = a :=
                            Fin.ext (by simp)
                          rw [this, ha]
                        have heqi := congrArg Fin.val (hf hfeq)
                        dsimp only at heqi; omega
                      rw [hI'_eq, Finset.sum_union hdisj]
                    have hsum_I : ∑ x ∈ I, x.val = ∑ x ∈ I_left, x.val + ∑ x ∈ I_right, x.val := by
                      have hI_eq : I = I_left ∪ I_right := by
                        ext x
                        simp only [I_left, I_right, Finset.mem_union, Finset.mem_image,
                          Finset.mem_filter, Finset.mem_univ, true_and]
                        constructor
                        · intro hx
                          have hmem : x ∈ Set.range (I.orderEmbOfFin hI) := by
                            rw [Finset.range_orderEmbOfFin]; exact hx
                          rcases hmem with ⟨i, rfl⟩
                          by_cases hi : i.1 < r₀.1
                          · exact Or.inl ⟨i, hi, rfl⟩
                          · exact Or.inr ⟨i, by omega, rfl⟩
                        · rintro (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) <;> exact Finset.orderEmbOfFin_mem I hI i
                      have hdisj : Disjoint I_left I_right := by
                        rw [Finset.disjoint_left]
                        intro x hxL hxR
                        rcases Finset.mem_image.mp hxL with ⟨i₁, hi1, rfl⟩
                        rcases Finset.mem_image.mp hxR with ⟨i₂, hi2, heq⟩
                        have := congrArg Fin.val ((I.orderEmbOfFin hI).injective heq)
                        have h1 := (Finset.mem_filter.mp hi1).2
                        have h2 := (Finset.mem_filter.mp hi2).2
                        omega
                      rw [hI_eq, Finset.sum_union hdisj]
                    -- Show `∑ x ∈ S.1, x.val < ∑ x ∈ I_right, x.val`
                    have hS_lt_Ir : ∑ x ∈ S.1, x.val < ∑ x ∈ I_right, x.val := by
                      have hS_split : ∑ x ∈ S.1, x.val =
                          ∑ x ∈ S.1 \ I_right, x.val + ∑ x ∈ S.1 ∩ I_right, x.val := by
                        rw [← Finset.sum_union (Finset.disjoint_sdiff_inter S.1 I_right),
                          Finset.sdiff_union_inter]
                      have hIr_split : ∑ x ∈ I_right, x.val =
                          ∑ x ∈ I_right \ S.1, x.val + ∑ x ∈ S.1 ∩ I_right, x.val := by
                        rw [Finset.inter_comm,
                          ← Finset.sum_union (Finset.disjoint_sdiff_inter I_right S.1),
                          Finset.sdiff_union_inter]
                      have hcard_eq : (S.1 \ I_right).card = (I_right \ S.1).card := by
                        have h1 := Finset.card_sdiff_add_card_inter S.1 I_right
                        have h2 := Finset.card_sdiff_add_card_inter I_right S.1
                        rw [Finset.inter_comm] at h2
                        have hSc : S.1.card = t - r₀.1 := (Finset.mem_powersetCard.mp S.2).2
                        omega
                      have hne_sd : (S.1 \ I_right).Nonempty := by
                        by_contra hemp
                        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
                        apply hneS; apply Subtype.ext
                        exact Finset.eq_of_subset_of_card_le hemp
                          (by rw [(Finset.mem_powersetCard.mp S.2).2, hIr_card])
                      have hlt_pivot : ∀ x ∈ S.1 \ I_right, x.val < (I.orderEmbOfFin hI r₀).val := by
                        intro x hx
                        have hxV : x ∈ V := (Finset.mem_powersetCard.mp S.2).1 (Finset.mem_sdiff.mp hx).1
                        have hxJ : x ∈ J_left := (Finset.mem_union.mp hxV).resolve_right
                          (Finset.mem_sdiff.mp hx).2
                        rcases Finset.mem_image.mp hxJ with ⟨j, hj, rfl⟩
                        have hjle : j ≤ r₀ :=
                          Fin.le_def.mpr (by have := (Finset.mem_filter.mp hj).2; omega)
                        exact lt_of_le_of_lt ((J.orderEmbOfFin hJ).monotone hjle) hr₀_lt
                      have hge_pivot : ∀ y ∈ I_right \ S.1, (I.orderEmbOfFin hI r₀).val ≤ y.val := by
                        intro y hy
                        rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hy).1 with ⟨i, hi, rfl⟩
                        exact (I.orderEmbOfFin hI).monotone (Fin.le_def.mpr (Finset.mem_filter.mp hi).2)
                      have h1 : ∑ x ∈ S.1 \ I_right, x.val <
                          (S.1 \ I_right).card * (I.orderEmbOfFin hI r₀).val := by
                        simpa [Finset.sum_const, smul_eq_mul] using
                          Finset.sum_lt_sum_of_nonempty hne_sd hlt_pivot
                      have h2 : (I_right \ S.1).card * (I.orderEmbOfFin hI r₀).val ≤
                          ∑ y ∈ I_right \ S.1, y.val := by
                        simpa [Finset.sum_const, smul_eq_mul] using
                          Finset.sum_le_sum hge_pivot
                      rw [← hcard_eq] at h2
                      omega
                    omega
                  rw [hdet_eq]
                  exact Submodule.smul_mem _ _ (ih _ hI'_sum_lt I' J' hI' hJ' rfl)
                · rw [Function.Injective] at hg; push Not at hg
                  rcases hg with ⟨j₁, j₂, hgj, hne⟩
                  have h0 : sdetSubDet K fS gS = 0 :=
                    Matrix.det_zero_of_column_eq hne (fun i => by simp [Matrix.submatrix_apply, hgj])
                  rw [h0]; exact Submodule.zero_mem _
              · rw [Function.Injective] at hf; push Not at hf
                rcases hf with ⟨i₁, i₂, hfi, hne⟩
                have h0 : sdetSubDet K fS gS = 0 :=
                  Matrix.det_zero_of_row_eq hne (funext fun j => by simp [Matrix.submatrix_apply, hfi])
                rw [h0]; exact Submodule.zero_mem _
            -- Isolate the `S = S₀` term from `hpl = 0`!
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ S₀)] at hpl
            have hS₀_eq :
                ((Equiv.Perm.sign (mergePerm r₀.2 hV (Finset.mem_powersetCard.mp S₀.2).1
                  (Finset.mem_powersetCard.mp S₀.2).2) : ℤ) : K) • sdetMinor K I J hI hJ =
                -(∑ S ∈ Finset.univ.erase S₀,
                  ((Equiv.Perm.sign (mergePerm r₀.2 hV (Finset.mem_powersetCard.mp S.2).1
                    (Finset.mem_powersetCard.mp S.2).2) : ℤ) : K) •
                    sdetSubDet K
                      (fun i : Fin t => if hi : i.1 < r₀.1 then rowL ⟨i.1, hi⟩
                        else S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 ⟨i.1 - r₀.1, by omega⟩)
                      (fun j : Fin t => if hj : j.1 < r₀.1 + 1 then
                        (V \ S.1).orderEmbOfFin (card_sdiff_of_subset r₀.2 hV
                          (Finset.mem_powersetCard.mp S.2).1 (Finset.mem_powersetCard.mp S.2).2) ⟨j.1, hj⟩
                        else colR ⟨j.1 - (r₀.1 + 1), by omega⟩)) := by
              rw [← hS₀_det]
              exact eq_neg_of_add_eq_zero_left hpl
            have hmem_neg :
                ((Equiv.Perm.sign (mergePerm r₀.2 hV (Finset.mem_powersetCard.mp S₀.2).1
                  (Finset.mem_powersetCard.mp S₀.2).2) : ℤ) : K) • sdetMinor K I J hI hJ ∈
                Submodule.span K (Set.range (stdSdetMinor K (n := n) (t := t))) := by
              rw [hS₀_eq]
              refine Submodule.neg_mem _ (Submodule.sum_mem _ fun S hS => ?_)
              exact Submodule.smul_mem _ _ (hother_mem S (Finset.ne_of_mem_erase hS))
            rcases Int.units_eq_one_or (Equiv.Perm.sign (mergePerm r₀.2 hV
              (Finset.mem_powersetCard.mp S₀.2).1 (Finset.mem_powersetCard.mp S₀.2).2)) with h1 | h1
            · rw [h1, Units.val_one, Int.cast_one, one_smul] at hmem_neg; exact hmem_neg
            · rw [h1, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_smul,
                one_smul] at hmem_neg
              simpa using Submodule.neg_mem _ hmem_neg
    rw [sdetMinorSpace, Submodule.span_le]
    rintro _ ⟨I, J, hI, hJ, rfl⟩
    exact hmain (∑ x ∈ I, x.val) I J hI hJ rfl
  · rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    have h := isStandardPair_iff.mp (mem_stdPairs.mp p.2)
    exact Submodule.subset_span ⟨p.1.1, p.1.2, h.choose, h.choose_spec.choose, rfl⟩

/-! ## Section 3: André Reflection Bijection and Exact Narayana–Catalan Dimensions -/

/-- Ballot/prefix characterization of standard pairs: `(I, J)` is standard iff `|I| = |J| = t`
and `|J ∩ [0, k)| ≤ |I ∩ [0, k)|` for every `k ≤ n`. -/
theorem isStandardPair_iff_prefix_le {n t : ℕ} {I J : Finset (Fin n)} :
    isStandardPair t I J ↔
      I.card = t ∧ J.card = t ∧
      ∀ k : ℕ, k ≤ n → (J.filter (·.val < k)).card ≤ (I.filter (·.val < k)).card := by
  rw [isStandardPair_iff]
  constructor
  · rintro ⟨hI, hJ, hle⟩
    refine ⟨hI, hJ, fun k _ => ?_⟩
    let A := Finset.univ.filter fun i : Fin t => (J.orderEmbOfFin hJ i).val < k
    let B := Finset.univ.filter fun i : Fin t => (I.orderEmbOfFin hI i).val < k
    have hsub : A ⊆ B := fun i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_of_le_of_lt (hle i) (Finset.mem_filter.mp hi).2⟩
    have hA_eq : A.image (J.orderEmbOfFin hJ) = J.filter (·.val < k) := by
      ext x
      simp only [A, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨Finset.orderEmbOfFin_mem J hJ i, hi⟩
      · rintro ⟨hxJ, hxk⟩
        have hmem : x ∈ Set.range (J.orderEmbOfFin hJ) := by rw [Finset.range_orderEmbOfFin]; exact hxJ
        rcases hmem with ⟨i, rfl⟩; exact ⟨i, hxk, rfl⟩
    have hB_eq : B.image (I.orderEmbOfFin hI) = I.filter (·.val < k) := by
      ext x
      simp only [B, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨Finset.orderEmbOfFin_mem I hI i, hi⟩
      · rintro ⟨hxI, hxk⟩
        have hmem : x ∈ Set.range (I.orderEmbOfFin hI) := by rw [Finset.range_orderEmbOfFin]; exact hxI
        rcases hmem with ⟨i, rfl⟩; exact ⟨i, hxk, rfl⟩
    rw [← hA_eq, ← hB_eq, Finset.card_image_of_injective _ (J.orderEmbOfFin hJ).injective,
      Finset.card_image_of_injective _ (I.orderEmbOfFin hI).injective]
    exact Finset.card_le_card hsub
  · rintro ⟨hI, hJ, hpref⟩
    refine ⟨hI, hJ, fun i => ?_⟩
    by_contra hlt
    have hji : J.orderEmbOfFin hJ i < I.orderEmbOfFin hI i := lt_of_not_ge hlt
    let k := (I.orderEmbOfFin hI i).val
    have hI_card : (I.filter (·.val < k)).card = i.val := by
      have heq : I.filter (·.val < k) =
          (Finset.univ.filter fun j : Fin t => j.val < i.val).image (I.orderEmbOfFin hI) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hxI, hxk⟩
          have hmem : x ∈ Set.range (I.orderEmbOfFin hI) := by
            rw [Finset.range_orderEmbOfFin]; exact hxI
          rcases hmem with ⟨j, rfl⟩
          exact ⟨j, (I.orderEmbOfFin hI).lt_iff_lt.mp hxk, rfl⟩
        · rintro ⟨j, hj, rfl⟩
          exact ⟨Finset.orderEmbOfFin_mem I hI j, (I.orderEmbOfFin hI).strictMono hj⟩
      rw [heq, Finset.card_image_of_injective _ (I.orderEmbOfFin hI).injective]
      have hfin : (Finset.univ.filter fun j : Fin t => j.val < i.val) =
          (Finset.univ : Finset (Fin i.val)).image (Fin.castLE (le_of_lt i.2)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hj => ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨a, ha⟩ => by rw [← ha]; exact a.2⟩
      rw [hfin, Finset.card_image_of_injective _ (Fin.castLE_injective _), Finset.card_univ,
        Fintype.card_fin]
    have hJ_card : i.val + 1 ≤ (J.filter (·.val < k)).card := by
      have hsub : (Finset.univ.filter fun j : Fin t => j.val < i.val + 1).image (J.orderEmbOfFin hJ) ⊆
          J.filter (·.val < k) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
        have hjle : j ≤ i := Fin.le_def.mpr (by have := (Finset.mem_filter.mp hj).2; omega)
        exact Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem J hJ j,
          lt_of_le_of_lt ((J.orderEmbOfFin hJ).monotone hjle) hji⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (J.orderEmbOfFin hJ).injective] at hle
      have hfin : (Finset.univ.filter fun j : Fin t => j.val < i.val + 1) =
          (Finset.univ : Finset (Fin (i.val + 1))).image (Fin.castLE (by omega)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hj => ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨a, ha⟩ => by rw [← ha]; exact a.2⟩
      rw [hfin, Finset.card_image_of_injective _ (Fin.castLE_injective _), Finset.card_univ,
        Fintype.card_fin] at hle
      exact hle
    have hle_k := hpref k (le_of_lt (I.orderEmbOfFin hI i).2)
    omega

/-- **André Reflection Bijection (`card_stdPairs_eq_narayanaNat`):**
For every `t ≤ n`, the number of standard pairs of `t`-element subsets of `Fin n` equals the
Narayana number `narayanaNat (n + 1) (t + 1)`. -/
theorem card_stdPairs_eq_narayanaNat {n t : ℕ} (ht : t ≤ n) :
    (stdPairs n t).card = narayanaNat (n + 1) (t + 1) := by
  classical
  cases t with
  | zero =>
      have heq : stdPairs n 0 = {(∅, ∅)} := by
        ext ⟨I, J⟩
        simp only [mem_stdPairs, Finset.mem_singleton, Prod.mk.injEq, isStandardPair_iff]
        constructor
        · rintro ⟨hI, hJ, _⟩; exact ⟨Finset.card_eq_zero.mp hI, Finset.card_eq_zero.mp hJ⟩
        · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl, fun k => Fin.elim0 k⟩
      rw [heq, Finset.card_singleton]; simp [narayanaNat]
  | succ u =>
      let All := ((Finset.univ : Finset (Fin n)).powersetCard (u + 1)) ×ˢ
        ((Finset.univ : Finset (Fin n)).powersetCard (u + 1))
      let NonStd := All.filter fun p : Finset (Fin n) × Finset (Fin n) =>
        ¬ isStandardPair (u + 1) p.1 p.2
      let Shift := ((Finset.univ : Finset (Fin n)).powersetCard u) ×ˢ
        ((Finset.univ : Finset (Fin n)).powersetCard (u + 2))
      have hstd_eq : stdPairs n (u + 1) = All.filter (fun p => isStandardPair (u + 1) p.1 p.2) := by
        ext ⟨I, J⟩
        simp only [mem_stdPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
          Finset.subset_univ, true_and, All]
        exact ⟨fun h => ⟨⟨(isStandardPair_iff.mp h).1, (isStandardPair_iff.mp h).2.1⟩, h⟩,
          fun h => h.2⟩
      have hcard_filter_part : ∀ {α : Type} [DecidableEq α] (s : Finset α)
          (P : α → Prop) [DecidablePred P],
          (s.filter P).card + (s.filter fun x => ¬ P x).card = s.card := by
        intro α _ s P _
        rw [← Finset.card_union_of_disjoint (by
          rw [Finset.disjoint_filter]; intro _ _ h1 h2; exact h2 h1)]
        congr 1; ext x; by_cases h : P x <;> simp [h]
      have hsplit : (stdPairs n (u + 1)).card + NonStd.card = n.choose (u + 1) ^ 2 := by
        rw [hstd_eq]
        have hpart := hcard_filter_part All (fun p => isStandardPair (u + 1) p.1 p.2)
        rw [hpart]
        simp only [All, Finset.card_product, Finset.card_powersetCard, Finset.card_univ,
          Fintype.card_fin, sq]
      -- Define André reflection on all pairs violating `|J ∩ [0, k)| ≤ |I ∩ [0, k)|` for some `k ≤ n`
      let Bad (p : Finset (Fin n) × Finset (Fin n)) : Prop :=
        ∃ k : ℕ, k ≤ n ∧ (p.1.filter (·.val < k)).card < (p.2.filter (·.val < k)).card
      have hstep_card : ∀ (S : Finset (Fin n)) (k : ℕ) (hk : k < n),
          (S.filter (·.val < k + 1)).card =
            (S.filter (·.val < k)).card + if (⟨k, hk⟩ : Fin n) ∈ S then 1 else 0 := by
        intro S k hk
        by_cases hmem : (⟨k, hk⟩ : Fin n) ∈ S
        · rw [ite_pos' hmem]
          have heq : S.filter (·.val < k + 1) = insert ⟨k, hk⟩ (S.filter (·.val < k)) := by
            ext x; simp only [Finset.mem_filter, Finset.mem_insert, Fin.ext_iff]
            constructor
            · rintro ⟨hxS, hxk⟩
              by_cases hxe : x.val = k
              · exact Or.inl hxe
              · exact Or.inr ⟨hxS, by omega⟩
            · rintro (hxe | ⟨hxS, hxk⟩)
              · have hx : x = ⟨k, hk⟩ := Fin.ext hxe
                exact ⟨hx ▸ hmem, by omega⟩
              · exact ⟨hxS, by omega⟩
          rw [heq, Finset.card_insert_of_notMem (by simp)]
        · rw [ite_neg' hmem, add_zero]
          congr 1; ext x; simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hxS, hxk⟩
            refine ⟨hxS, ?_⟩
            by_contra hge
            have hxe : x = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega)
            exact hmem (hxe ▸ hxS)
          · rintro ⟨hxS, hxk⟩; exact ⟨hxS, by omega⟩
      have hmin_excess : ∀ p, (h : Bad p) →
          let k₀ := Nat.find h
          1 ≤ k₀ ∧ k₀ ≤ n ∧
          (p.2.filter (·.val < k₀)).card = (p.1.filter (·.val < k₀)).card + 1 := by
        intro p h
        let k₀ := Nat.find h
        have hspec : k₀ ≤ n ∧ (p.1.filter (·.val < k₀)).card < (p.2.filter (·.val < k₀)).card :=
          Nat.find_spec h
        have hk0_pos : 1 ≤ k₀ := by
          by_contra h0
          have hk0 : k₀ = 0 := by omega
          have hlt := hspec.2; rw [hk0] at hlt; simp at hlt
        have hprev : ¬ ((k₀ - 1) ≤ n ∧
            (p.1.filter (·.val < k₀ - 1)).card < (p.2.filter (·.val < k₀ - 1)).card) :=
          Nat.find_min h (by omega : k₀ - 1 < k₀)
        have hprev_le : (p.2.filter (·.val < k₀ - 1)).card ≤ (p.1.filter (·.val < k₀ - 1)).card := by
          by_contra hlt; exact hprev ⟨by omega, lt_of_not_ge hlt⟩
        have h1 := hstep_card p.1 (k₀ - 1) (by omega)
        have h2 := hstep_card p.2 (k₀ - 1) (by omega)
        rw [show k₀ - 1 + 1 = k₀ by omega] at h1 h2
        have hlt := hspec.2
        refine ⟨hk0_pos, hspec.1, ?_⟩
        change (p.2.filter (·.val < k₀)).card = (p.1.filter (·.val < k₀)).card + 1
        split_ifs at h1 h2 <;> omega
      let reflectAt (k₀ : ℕ) (p : Finset (Fin n) × Finset (Fin n)) :
          Finset (Fin n) × Finset (Fin n) :=
        (p.1.filter (·.val < k₀) ∪ p.2.filter (k₀ ≤ ·.val),
         p.2.filter (·.val < k₀) ∪ p.1.filter (k₀ ≤ ·.val))
      have href_pref : ∀ (k₀ k : ℕ) (hk : k ≤ k₀) (p : Finset (Fin n) × Finset (Fin n)),
          (reflectAt k₀ p).1.filter (·.val < k) = p.1.filter (·.val < k) ∧
          (reflectAt k₀ p).2.filter (·.val < k) = p.2.filter (·.val < k) := by
        intro k₀ k hk p
        constructor
        · ext x; simp only [reflectAt, Finset.mem_filter, Finset.mem_union]
          exact ⟨by rintro ⟨⟨h1, _⟩ | ⟨_, h2⟩, h3⟩; exact ⟨h1, h3⟩; omega,
            fun ⟨h1, h3⟩ => ⟨Or.inl ⟨h1, by omega⟩, h3⟩⟩
        · ext x; simp only [reflectAt, Finset.mem_filter, Finset.mem_union]
          exact ⟨by rintro ⟨⟨h1, _⟩ | ⟨_, h2⟩, h3⟩; exact ⟨h1, h3⟩; omega,
            fun ⟨h1, h3⟩ => ⟨Or.inl ⟨h1, by omega⟩, h3⟩⟩
      have href_card : ∀ (k₀ : ℕ) (p : Finset (Fin n) × Finset (Fin n)),
          (reflectAt k₀ p).1.card + (p.2.filter (·.val < k₀)).card =
            (p.1.filter (·.val < k₀)).card + p.2.card ∧
          (reflectAt k₀ p).2.card + (p.1.filter (·.val < k₀)).card =
            (p.2.filter (·.val < k₀)).card + p.1.card := by
        intro k₀ p
        have hdisj1 : Disjoint (p.1.filter (·.val < k₀)) (p.2.filter (k₀ ≤ ·.val)) := by
          rw [Finset.disjoint_left]; intro x h1 h2
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
        have hdisj2 : Disjoint (p.2.filter (·.val < k₀)) (p.1.filter (k₀ ≤ ·.val)) := by
          rw [Finset.disjoint_left]; intro x h1 h2
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
        have hsp1 := hcard_filter_part p.1 (·.val < k₀)
        have hsp2 := hcard_filter_part p.2 (·.val < k₀)
        have hnot1 : p.1.filter (fun x => ¬ x.val < k₀) = p.1.filter (k₀ ≤ ·.val) := by
          ext x; simp [not_lt]
        have hnot2 : p.2.filter (fun x => ¬ x.val < k₀) = p.2.filter (k₀ ≤ ·.val) := by
          ext x; simp [not_lt]
        rw [hnot1] at hsp1; rw [hnot2] at hsp2
        dsimp only [reflectAt]
        rw [Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2]
        omega
      have href_invol : ∀ (k₀ : ℕ) (p : Finset (Fin n) × Finset (Fin n)),
          reflectAt k₀ (reflectAt k₀ p) = p := by
        intro k₀ p
        apply Prod.ext
        · ext x; simp only [reflectAt, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨⟨h1, _⟩ | ⟨_, h2⟩, h3⟩ | ⟨⟨_, h2⟩ | ⟨h1, _⟩, h3⟩)
            · exact h1
            · omega
            · omega
            · exact h1
          · intro hx
            by_cases hlt : x.val < k₀
            · exact Or.inl ⟨Or.inl ⟨hx, hlt⟩, hlt⟩
            · exact Or.inr ⟨Or.inr ⟨hx, by omega⟩, by omega⟩
        · ext x; simp only [reflectAt, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨⟨h1, _⟩ | ⟨_, h2⟩, h3⟩ | ⟨⟨_, h2⟩ | ⟨h1, _⟩, h3⟩)
            · exact h1
            · omega
            · omega
            · exact h1
          · intro hx
            by_cases hlt : x.val < k₀
            · exact Or.inl ⟨Or.inl ⟨hx, hlt⟩, hlt⟩
            · exact Or.inr ⟨Or.inr ⟨hx, by omega⟩, by omega⟩
      -- Bijection `NonStd ≃ Shift` via `p ↦ reflectAt (Nat.find hBad) p`
      have hNonStd_bad : ∀ p ∈ NonStd, Bad p := by
        intro p hp
        have hA := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
        have h1 : p.1.card = u + 1 := (Finset.mem_powersetCard.mp hA.1).2
        have h2 : p.2.card = u + 1 := (Finset.mem_powersetCard.mp hA.2).2
        have hnot := (Finset.mem_filter.mp hp).2
        rw [isStandardPair_iff_prefix_le] at hnot
        push Not at hnot
        exact hnot h1 h2
      have hShift_bad : ∀ p ∈ Shift, Bad p := by
        intro p hp
        have hA := Finset.mem_product.mp hp
        have h1 : p.1.card = u := (Finset.mem_powersetCard.mp hA.1).2
        have h2 : p.2.card = u + 2 := (Finset.mem_powersetCard.mp hA.2).2
        refine ⟨n, le_rfl, ?_⟩
        have hf1 : p.1.filter (·.val < n) = p.1 := Finset.filter_true_of_mem fun x _ => x.2
        have hf2 : p.2.filter (·.val < n) = p.2 := Finset.filter_true_of_mem fun x _ => x.2
        rw [hf1, hf2, h1, h2]; omega
      have href_bad_find : ∀ p (h : Bad p),
          ∃ h' : Bad (reflectAt (Nat.find h) p), Nat.find h' = Nat.find h := by
        intro p h
        let k₀ := Nat.find h
        have hspec := Nat.find_spec h
        have h' : Bad (reflectAt k₀ p) := ⟨k₀, hspec.1, by
          rw [(href_pref k₀ k₀ le_rfl p).1, (href_pref k₀ k₀ le_rfl p).2]; exact hspec.2⟩
        refine ⟨h', le_antisymm (Nat.find_min' h' ⟨hspec.1, by
          rw [(href_pref k₀ k₀ le_rfl p).1, (href_pref k₀ k₀ le_rfl p).2]; exact hspec.2⟩) ?_⟩
        by_contra hlt; push Not at hlt
        have hsp' := Nat.find_spec h'
        have hpref := href_pref k₀ (Nat.find h') (le_of_lt hlt) p
        rw [hpref.1, hpref.2] at hsp'
        exact Nat.find_min h hlt hsp'
      have hcard_bi : NonStd.card = Shift.card := by
        refine Finset.card_bij
          (fun p hp => reflectAt (Nat.find (hNonStd_bad p hp)) p)
          (fun p hp => ?_)
          (fun p₁ hp₁ p₂ hp₂ heq => ?_)
          (fun q hq => ?_)
        · have hA := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
          have h1 : p.1.card = u + 1 := (Finset.mem_powersetCard.mp hA.1).2
          have h2 : p.2.card = u + 1 := (Finset.mem_powersetCard.mp hA.2).2
          have hex := hmin_excess p (hNonStd_bad p hp)
          have hrc := href_card (Nat.find (hNonStd_bad p hp)) p
          exact Finset.mem_product.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by omega⟩,
             Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by omega⟩⟩
        · obtain ⟨h1', hk1⟩ := href_bad_find p₁ (hNonStd_bad p₁ hp₁)
          obtain ⟨h2', hk2⟩ := href_bad_find p₂ (hNonStd_bad p₂ hp₂)
          have hfind_eq : Nat.find (hNonStd_bad p₁ hp₁) = Nat.find (hNonStd_bad p₂ hp₂) := by
            rw [← hk1, ← hk2]
            have hpf : ∀ a b : Finset (Fin n) × Finset (Fin n), a = b →
                ∀ (ha : Bad a) (hb : Bad b), Nat.find ha = Nat.find hb := by
              rintro a _ rfl _ _; rfl
            exact hpf _ _ heq h1' h2'
          rw [hfind_eq] at heq
          have := congrArg (reflectAt (Nat.find (hNonStd_bad p₂ hp₂))) heq
          rwa [href_invol, href_invol] at this
        · have hqB := hShift_bad q hq
          let p := reflectAt (Nat.find hqB) q
          have hA := Finset.mem_product.mp hq
          have h1 : q.1.card = u := (Finset.mem_powersetCard.mp hA.1).2
          have h2 : q.2.card = u + 2 := (Finset.mem_powersetCard.mp hA.2).2
          have hex := hmin_excess q hqB
          have hrc := href_card (Nat.find hqB) q
          obtain ⟨hpB, hkp⟩ := href_bad_find q hqB
          have hp_mem : p ∈ NonStd := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by dsimp only [p]; omega⟩,
               Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by dsimp only [p]; omega⟩⟩, ?_⟩
            rw [isStandardPair_iff_prefix_le]
            rintro ⟨_, _, hpref⟩
            rcases hpB with ⟨k, hk, hlt⟩
            exact not_lt_of_ge (hpref k hk) hlt
          refine ⟨p, hp_mem, ?_⟩
          have hfind_eq : Nat.find (hNonStd_bad p hp_mem) = Nat.find hqB := hkp
          rw [hfind_eq]
          exact href_invol _ q
      have hShift_card : Shift.card = n.choose u * n.choose (u + 2) := by
        simp only [Shift, Finset.card_product, Finset.card_powersetCard, Finset.card_univ,
          Fintype.card_fin]
      rw [hcard_bi, hShift_card] at hsplit
      have hnar := (narayanaNat_eq_choose_sub ht).2
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hnar
      rw [show u + 1 + 1 = u + 2 by omega] at hnar ⊢
      rw [hnar]
      omega

/-- **Exact Dimension of `sdetMinorSpace K n t` (`finrank_sdetMinorSpace`):**
Over every `[Field K] [CharZero K]` and `t ≤ n`,
`Module.finrank K (sdetMinorSpace K n t) = narayanaNat (n + 1) (t + 1)`. -/
theorem finrank_sdetMinorSpace (K : Type*) [Field K] [CharZero K] {n t : ℕ} (ht : t ≤ n) :
    Module.finrank K (sdetMinorSpace K n t) = narayanaNat (n + 1) (t + 1) := by
  rw [sdetMinorSpace_eq_span_stdSdetMinors K n t,
    finrank_span_eq_card (linearIndependent_stdSdetMinors K n t), Fintype.card_coe]
  exact card_stdPairs_eq_narayanaNat ht

/-- **Exact Degree-`t` Differential Dimension of `sdet_n` (`finrank_diffDegSpace_sdetPoly`):**
Over every `[Field K] [CharZero K]` and `t ≤ n`,
`Module.finrank K (diffDegSpace K (K ∙ sdetPoly K n) t) = narayanaNat (n + 1) (t + 1)`. -/
theorem finrank_diffDegSpace_sdetPoly (K : Type*) [Field K] [CharZero K] {n t : ℕ} (ht : t ≤ n) :
    Module.finrank K (diffDegSpace K
      (Submodule.span K ({sdetPoly K n} : Set (MvPolynomial (UpperLeIdx n) K))) t) =
      narayanaNat (n + 1) (t + 1) := by
  rw [diffDegSpace_sdetPoly_eq_sdetMinorSpace K ht]
  exact finrank_sdetMinorSpace K ht

/-- **Exact Total Differential Dimension of `sdet_n` (`finrank_diffSpaceTotal_sdetPoly`):**
Over every `[Field K] [CharZero K]` and every `n : ℕ`,
`Module.finrank K (diffSpaceTotal K (K ∙ sdetPoly K n)) = catalanNat (n + 1)`. -/
theorem finrank_diffSpaceTotal_sdetPoly (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    Module.finrank K (diffSpaceTotal K
      (Submodule.span K ({sdetPoly K n} : Set (MvPolynomial (UpperLeIdx n) K)))) =
      catalanNat (n + 1) := by
  have hW : Submodule.span K ({sdetPoly K n} : Set (MvPolynomial (UpperLeIdx n) K)) ≤
      MvPolynomial.homogeneousSubmodule (UpperLeIdx n) K n := by
    rw [Submodule.span_singleton_le_iff_mem, MvPolynomial.mem_homogeneousSubmodule]
    exact sdetPoly_isHomogeneous K n
  rw [(finrank_diffSpaceTotal K hW).2]
  have hcongr : ∑ t ∈ Finset.range (n + 1),
      Module.finrank K (diffDegSpace K
        (Submodule.span K ({sdetPoly K n} : Set (MvPolynomial (UpperLeIdx n) K))) t) =
      ∑ t ∈ Finset.range (n + 1), narayanaNat (n + 1) (t + 1) := by
    refine Finset.sum_congr rfl fun t ht => ?_
    exact finrank_diffDegSpace_sdetPoly K (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))
  rw [hcongr]
  exact sum_narayanaNat_eq_catalanNat n

end PNP.DT14SymDetBasisCore
