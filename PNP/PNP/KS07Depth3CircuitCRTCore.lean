/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Depth-3 `ΣΠΣ(k)` Circuits and the Chinese Remainder Core (Kayal–Saxena 2007)

This module sets up the circuit model used by Neeraj Kayal and Nitin Saxena, *Polynomial
Identity Testing for Depth 3 Circuits*, Computational Complexity 16(2):115–138, 2007
(preliminary version in CCC 2006).

1. **Circuit model (`Section 1`):** affine linear forms `LinForm`, multiplication gates
   `MulGate` computing `c · ∏ⱼ ℓⱼ`, and `Depth3Circuit F n k`, a `k`-indexed family of gates
   whose sum `C = T₁ + ⋯ + Tₖ` is the polynomial `Depth3Circuit.evalPoly` in
   `MvPolynomial (Fin n) F`. A direct evaluator `Depth3Circuit.evalAt` agrees with
   polynomial evaluation (`Depth3Circuit.eval_evalPoly`).
2. **Structural notions (`Section 2`):** simple circuits (`IsSimple`: the gates have no common
   non-unit divisor), minimal zero identities (`IsMinimal`: `C = 0` and no proper nonempty
   sub-sum vanishes), the syntactic degree bound `DegreeLE`, and the linear rank `rank`
   (the dimension of the span of the linear parts of all forms). The rank never exceeds the
   number of forms (`rank_le_sum_length`, `rank_le_mul`).
3. **Coordinate changes (`Section 3`):** substituting by a (possibly rectangular) matrix `A`
   acts on circuits by `Depth3Circuit.subst` and on polynomials by the algebra map `substHom A`;
   for a matrix with a right inverse, zero-ness and minimality are invariant (`ks07_coord_change_zero_iff`,
   `ks07_coord_change_minimal_iff`).
4. **Chinese remaindering (`Section 4`):** divisibility by `ℓᵉ` is vanishing in the quotient
   ring `F[x]/(ℓᵉ)` (`ks07_crt_zero_iff_quotient`); a linear form with a nonzero linear part is
   irreducible, so non-associated forms are relatively prime (`LinForm.isRelPrime_toPoly`);
   and, when `T₁ = c · ∏ⱼ ℓⱼ^{eⱼ}` with pairwise relatively prime `ℓⱼ`, `C ≡ 0 (mod T₁)` holds
   iff `T₂ + ⋯ + Tₖ ≡ 0 (mod ℓⱼ^{eⱼ})` for every `j` (`ks07_crt_zero_iff`).

All statements hold over an arbitrary field (finite or infinite); no characteristic hypothesis
is used in this module.
-/

namespace PNP.KS07Depth3

open MvPolynomial

/-! ## Section 1: The Circuit Model -/

/-- An affine linear form `a₁ x₁ + ⋯ + aₙ xₙ + b` in `n` variables over `F`, with linear part
`coeffs = (a₁, …, aₙ)` and constant term `const = b`. -/
structure LinForm (F : Type) (n : Nat) where
  coeffs : Fin n → F
  const : F
deriving DecidableEq

namespace LinForm

variable {F : Type} {n : Nat}

/-- The polynomial `∑ᵢ aᵢ Xᵢ + b` denoted by an affine linear form. -/
noncomputable def toPoly [CommSemiring F] (ℓ : LinForm F n) : MvPolynomial (Fin n) F :=
  ∑ i, C (ℓ.coeffs i) * X i + C ℓ.const

/-- Direct evaluation `∑ᵢ aᵢ xᵢ + b` of an affine linear form at a point `x`. -/
def evalAt [CommSemiring F] (ℓ : LinForm F n) (x : Fin n → F) : F :=
  ∑ i, ℓ.coeffs i * x i + ℓ.const

/-- Polynomial evaluation of `toPoly` agrees with the direct evaluator `evalAt`. -/
theorem eval_toPoly [CommSemiring F] (ℓ : LinForm F n) (x : Fin n → F) :
    eval x ℓ.toPoly = ℓ.evalAt x := by
  simp [toPoly, evalAt]

/-- The coefficient of the monomial `Xᵢ` in `toPoly` is the `i`-th linear coefficient. -/
theorem coeff_single_toPoly [CommSemiring F] (ℓ : LinForm F n) (i : Fin n) :
    ℓ.toPoly.coeff (Finsupp.single i 1) = ℓ.coeffs i := by
  classical
  have h0 : (0 : Fin n →₀ ℕ) ≠ Finsupp.single i 1 := (Finsupp.single_ne_zero.mpr one_ne_zero).symm
  simp [toPoly, coeff_X, coeff_C, h0, Finsupp.single_left_inj one_ne_zero]

/-- An affine linear form has total degree at most one. -/
theorem totalDegree_toPoly_le [CommSemiring F] (ℓ : LinForm F n) :
    ℓ.toPoly.totalDegree ≤ 1 := by
  unfold toPoly
  refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  have hX : (X i : MvPolynomial (Fin n) F).totalDegree ≤ 1 := by
    rw [X]
    exact (totalDegree_monomial_le _ _).trans (by simp)
  simpa using hX

/-- A form with some nonzero linear coefficient denotes a nonzero polynomial. -/
theorem toPoly_ne_zero [CommSemiring F] (ℓ : LinForm F n) (i : Fin n) (hi : ℓ.coeffs i ≠ 0) :
    ℓ.toPoly ≠ 0 := by
  intro h
  apply hi
  rw [← coeff_single_toPoly ℓ i, h]
  simp

/-- A form with some nonzero linear coefficient has total degree exactly one. -/
theorem totalDegree_toPoly_eq_one [CommSemiring F] (ℓ : LinForm F n) (i : Fin n)
    (hi : ℓ.coeffs i ≠ 0) : ℓ.toPoly.totalDegree = 1 := by
  refine le_antisymm (totalDegree_toPoly_le ℓ) ?_
  have hmem : Finsupp.single i 1 ∈ ℓ.toPoly.support := by
    rw [mem_support_iff, coeff_single_toPoly]
    exact hi
  simpa using le_totalDegree hmem

/-- Substitution `x ↦ Aᵀ y` into a form in `m` variables, producing a form in `n` variables whose
`j`-th coefficient is `∑ᵢ aᵢ Aᵢⱼ`; the matrix `A` may be rectangular. -/
def subst {m : Nat} [CommSemiring F] (A : Matrix (Fin m) (Fin n) F) (ℓ : LinForm F m) :
    LinForm F n :=
  ⟨fun j => ∑ i, ℓ.coeffs i * A i j, ℓ.const⟩

end LinForm

/-- A multiplication gate `c · ℓ₁ ⋯ ℓ_d` of a depth-3 circuit, with scalar coefficient
`coeff = c` and the list `forms = [ℓ₁, …, ℓ_d]` of affine linear forms. -/
structure MulGate (F : Type) (n : Nat) where
  coeff : F
  forms : List (LinForm F n)
deriving DecidableEq

namespace MulGate

variable {F : Type} {n : Nat}

/-- The polynomial `C c * ∏ⱼ ℓⱼ` computed by a multiplication gate. -/
noncomputable def toPoly [CommSemiring F] (g : MulGate F n) : MvPolynomial (Fin n) F :=
  C g.coeff * (g.forms.map LinForm.toPoly).prod

/-- Direct evaluation of a multiplication gate at a point `x`. -/
def evalAt [CommSemiring F] (g : MulGate F n) (x : Fin n → F) : F :=
  g.coeff * (g.forms.map fun ℓ => ℓ.evalAt x).prod

/-- Evaluating a product of forms gives the product of the direct evaluations. -/
theorem eval_prod_forms [CommSemiring F] (l : List (LinForm F n)) (x : Fin n → F) :
    eval x (l.map LinForm.toPoly).prod = (l.map fun ℓ => ℓ.evalAt x).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, LinForm.eval_toPoly]

/-- Polynomial evaluation of a gate agrees with the direct evaluator. -/
theorem eval_toPoly [CommSemiring F] (g : MulGate F n) (x : Fin n → F) :
    eval x g.toPoly = g.evalAt x := by
  simp [toPoly, evalAt, eval_prod_forms]

/-- A gate with `d` forms has total degree at most `d`. -/
theorem totalDegree_toPoly_le [CommSemiring F] (g : MulGate F n) :
    g.toPoly.totalDegree ≤ g.forms.length := by
  unfold toPoly
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_list_prod _).trans ?_
  rw [List.map_map]
  calc ((g.forms.map (totalDegree ∘ LinForm.toPoly))).sum
      ≤ (g.forms.map fun _ => 1).sum := by
        apply List.sum_le_sum
        intro ℓ _
        exact LinForm.totalDegree_toPoly_le ℓ
    _ = g.forms.length := by simp

/-- Substitution by a (possibly rectangular) matrix `A` into every form of a gate. -/
def subst {m : Nat} [CommSemiring F] (A : Matrix (Fin m) (Fin n) F) (g : MulGate F m) :
    MulGate F n :=
  ⟨g.coeff, g.forms.map (LinForm.subst A)⟩

end MulGate

/-- A depth-3 `ΣΠΣ(k)` circuit in `n` variables: `k` multiplication gates whose outputs are summed. -/
abbrev Depth3Circuit (F : Type) (n k : Nat) := Fin k → MulGate F n

namespace Depth3Circuit

variable {F : Type} {n k : Nat}

/-- The polynomial `T₁ + ⋯ + Tₖ` computed by a depth-3 circuit. -/
noncomputable def evalPoly [CommSemiring F] (C : Depth3Circuit F n k) : MvPolynomial (Fin n) F :=
  ∑ i, (C i).toPoly

/-- The sub-sum `∑_{i ∈ S} Tᵢ` of a circuit over a set `S` of gate indices. -/
noncomputable def subSum [CommSemiring F] (C : Depth3Circuit F n k) (S : Finset (Fin k)) :
    MvPolynomial (Fin n) F :=
  ∑ i ∈ S, (C i).toPoly

/-- Direct evaluation of a circuit at a point `x`, using only field arithmetic. -/
def evalAt [CommSemiring F] (C : Depth3Circuit F n k) (x : Fin n → F) : F :=
  ∑ i, (C i).evalAt x

/-- Polynomial evaluation of `evalPoly` agrees with the direct evaluator `evalAt`. -/
theorem eval_evalPoly [CommSemiring F] (C : Depth3Circuit F n k) (x : Fin n → F) :
    eval x C.evalPoly = C.evalAt x := by
  simp [evalPoly, evalAt, MulGate.eval_toPoly]

/-- The full sub-sum is the circuit polynomial. -/
theorem subSum_univ [CommSemiring F] (C : Depth3Circuit F n k) :
    C.subSum Finset.univ = C.evalPoly := rfl

/-! ## Section 2: Simple and Minimal Circuits, Degree, and Rank -/

/-- A circuit is *simple* when its gates have no common non-unit divisor (`gcd(T₁,…,Tₖ) = 1`). -/
def IsSimple [CommSemiring F] (C : Depth3Circuit F n k) : Prop :=
  ∀ p : MvPolynomial (Fin n) F, (∀ i, p ∣ (C i).toPoly) → IsUnit p

/-- A circuit is a *minimal zero identity* when `C = 0` but no proper nonempty sub-sum vanishes. -/
def IsMinimal [CommSemiring F] (C : Depth3Circuit F n k) : Prop :=
  C.evalPoly = 0 ∧ ∀ S : Finset (Fin k), S.Nonempty → S ≠ Finset.univ → C.subSum S ≠ 0

/-- Every gate of the circuit multiplies at most `d` forms. -/
def DegreeLE (C : Depth3Circuit F n k) (d : Nat) : Prop :=
  ∀ i, (C i).forms.length ≤ d

/-- The finite set of linear parts of all forms occurring in the circuit. -/
noncomputable def linearParts (C : Depth3Circuit F n k) : Finset (Fin n → F) := by
  classical
  exact Finset.univ.biUnion fun i => ((C i).forms.map LinForm.coeffs).toFinset

/-- The *rank* of a circuit: the dimension of the span of the linear parts of all its forms. -/
noncomputable def rank [Field F] (C : Depth3Circuit F n k) : Nat :=
  (C.linearParts : Set (Fin n → F)).finrank F

/-- Membership in `linearParts`: the linear part of some form of some gate. -/
theorem mem_linearParts (C : Depth3Circuit F n k) (v : Fin n → F) :
    v ∈ C.linearParts ↔ ∃ i, ∃ ℓ ∈ (C i).forms, ℓ.coeffs = v := by
  classical
  simp [linearParts]

/-- The number of distinct linear parts is at most the total number of forms. -/
theorem card_linearParts_le (C : Depth3Circuit F n k) :
    C.linearParts.card ≤ ∑ i, (C i).forms.length := by
  classical
  unfold linearParts
  refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => ?_)
  refine (List.toFinset_card_le _).trans ?_
  simp

/-- The rank is at most the total number of forms (this bound does not depend on `n`). -/
theorem rank_le_sum_length [Field F] (C : Depth3Circuit F n k) :
    C.rank ≤ ∑ i, (C i).forms.length :=
  (finrank_span_finset_le_card _).trans (card_linearParts_le C)

/-- For a degree-`d` circuit with `k` gates, `rank(C) ≤ k · d`, independently of `n`. -/
theorem rank_le_mul [Field F] (C : Depth3Circuit F n k) (d : Nat) (hd : C.DegreeLE d) :
    C.rank ≤ k * d := by
  refine (rank_le_sum_length C).trans ?_
  calc ∑ i, (C i).forms.length ≤ ∑ _i : Fin k, d := Finset.sum_le_sum fun i _ => hd i
    _ = k * d := by simp

/-- If every linear part vanishes, the rank is zero. -/
theorem rank_eq_zero_of_coeffs_zero [Field F] (C : Depth3Circuit F n k)
    (h : ∀ i, ∀ ℓ ∈ (C i).forms, ℓ.coeffs = 0) : C.rank = 0 := by
  unfold rank Set.finrank
  have hsub : Submodule.span F (C.linearParts : Set (Fin n → F)) = ⊥ := by
    rw [Submodule.span_eq_bot]
    intro v hv
    obtain ⟨i, ℓ, hℓ, rfl⟩ := (mem_linearParts C v).1 hv
    exact h i ℓ hℓ
  rw [hsub]
  simp

/-- The circuit polynomial has total degree at most `d` when every gate has at most `d` forms. -/
theorem totalDegree_evalPoly_le [CommSemiring F] (C : Depth3Circuit F n k) (d : Nat)
    (hd : C.DegreeLE d) : C.evalPoly.totalDegree ≤ d := by
  unfold evalPoly
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  exact (MulGate.totalDegree_toPoly_le (C i)).trans (hd i)

/-- A simple circuit has at least one nonzero gate (the zero polynomial divides only `0`). -/
theorem IsSimple.exists_ne_zero [Field F] {C : Depth3Circuit F n k} (h : C.IsSimple) :
    ∃ i, (C i).toPoly ≠ 0 := by
  by_contra hcon
  push Not at hcon
  exact not_isUnit_zero (h 0 fun i => by rw [hcon i])

/-! ## Section 3: Linear Coordinate Changes -/

section CoordinateChange

variable {m p : Nat}

/-- The algebra map `MvPolynomial (Fin m) F → MvPolynomial (Fin n) F` substituting
`Xᵢ ↦ ∑ⱼ Aᵢⱼ Xⱼ` for a (possibly rectangular) `m × n` matrix `A`. -/
noncomputable def substHom [CommSemiring F] (A : Matrix (Fin m) (Fin n) F) :
    MvPolynomial (Fin m) F →ₐ[F] MvPolynomial (Fin n) F :=
  aeval fun i => ∑ j, C (A i j) * X j

/-- Substituting into a form corresponds to applying `substHom` to its polynomial. -/
theorem _root_.PNP.KS07Depth3.LinForm.toPoly_subst [CommSemiring F]
    (A : Matrix (Fin m) (Fin n) F) (ℓ : LinForm F m) :
    (ℓ.subst A).toPoly = substHom A ℓ.toPoly := by
  simp only [LinForm.toPoly, LinForm.subst, substHom, map_add, map_sum, map_mul, aeval_C,
    aeval_X, algebraMap_eq, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

/-- Substituting into a gate corresponds to applying `substHom` to its polynomial. -/
theorem _root_.PNP.KS07Depth3.MulGate.toPoly_subst [CommSemiring F]
    (A : Matrix (Fin m) (Fin n) F) (g : MulGate F m) :
    (g.subst A).toPoly = substHom A g.toPoly := by
  simp only [MulGate.toPoly, MulGate.subst, map_mul, substHom, aeval_C, algebraMap_eq,
    map_list_prod, List.map_map]
  congr 2
  apply List.map_congr_left
  intro ℓ _
  exact LinForm.toPoly_subst A ℓ

/-- Substitution by a (possibly rectangular) matrix `A` into every gate of a circuit. -/
def subst [CommSemiring F] (A : Matrix (Fin m) (Fin n) F) (C : Depth3Circuit F m k) :
    Depth3Circuit F n k :=
  fun i => (C i).subst A

/-- Substitution preserves the number of forms in every gate. -/
theorem forms_length_subst [CommSemiring F] (A : Matrix (Fin m) (Fin n) F)
    (C : Depth3Circuit F m k) (i : Fin k) : ((C.subst A) i).forms.length = (C i).forms.length := by
  simp [subst, MulGate.subst]

/-- Substitution preserves the syntactic degree bound. -/
theorem degreeLE_subst_iff [CommSemiring F] (A : Matrix (Fin m) (Fin n) F)
    (C : Depth3Circuit F m k) (d : Nat) : (C.subst A).DegreeLE d ↔ C.DegreeLE d := by
  simp only [DegreeLE, forms_length_subst]

/-- Sub-sums commute with substitution. -/
theorem subSum_subst [CommSemiring F] (A : Matrix (Fin m) (Fin n) F) (C : Depth3Circuit F m k)
    (S : Finset (Fin k)) : (C.subst A).subSum S = substHom A (C.subSum S) := by
  simp [subSum, subst, MulGate.toPoly_subst]

/-- The circuit polynomial commutes with substitution. -/
theorem evalPoly_subst [CommSemiring F] (A : Matrix (Fin m) (Fin n) F) (C : Depth3Circuit F m k) :
    (C.subst A).evalPoly = substHom A C.evalPoly :=
  subSum_subst A C Finset.univ

/-- Composition of substitutions: `substHom A ∘ substHom B = substHom (B * A)`. -/
theorem substHom_comp [CommSemiring F] (A : Matrix (Fin n) (Fin p) F)
    (B : Matrix (Fin m) (Fin n) F) (q : MvPolynomial (Fin m) F) :
    substHom A (substHom B q) = substHom (B * A) q := by
  have key : (substHom A).comp (substHom B) = substHom (B * A) := by
    apply MvPolynomial.algHom_ext
    intro i
    have h := LinForm.toPoly_subst A ⟨B i, 0⟩
    simp only [LinForm.toPoly, LinForm.subst, map_zero, add_zero] at h
    simp only [AlgHom.comp_apply, substHom, aeval_X] at h ⊢
    rw [← h]
    simp [Matrix.mul_apply]
  exact congrArg (fun φ => φ q) key

/-- The identity substitution is the identity map. -/
theorem substHom_one [CommSemiring F] (q : MvPolynomial (Fin n) F) :
    substHom (1 : Matrix (Fin n) (Fin n) F) q = q := by
  have key : substHom (1 : Matrix (Fin n) (Fin n) F) = AlgHom.id F _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [substHom, Matrix.one_apply]
  rw [key]
  rfl

/-- A substitution by an `m × n` matrix with an `n × m` right inverse is injective. -/
theorem substHom_injective [CommSemiring F] (A : Matrix (Fin m) (Fin n) F)
    (B : Matrix (Fin n) (Fin m) F) (hAB : A * B = 1) : Function.Injective (substHom A) := by
  intro q q' h
  have := congrArg (substHom B) h
  rwa [substHom_comp, substHom_comp, hAB, substHom_one, substHom_one] at this

/-- **Coordinate-change invariance:** for `A` with a right inverse, `C(A x) ≡ 0 ↔ C(x) ≡ 0`. -/
theorem ks07_coord_change_zero_iff [CommSemiring F] (A : Matrix (Fin m) (Fin n) F)
    (B : Matrix (Fin n) (Fin m) F) (hAB : A * B = 1) (C : Depth3Circuit F m k) :
    (C.subst A).evalPoly = 0 ↔ C.evalPoly = 0 := by
  rw [evalPoly_subst]
  exact (map_eq_zero_iff _ (substHom_injective A B hAB))

/-- **Coordinate-change invariance of minimality** for matrices with a right inverse. -/
theorem ks07_coord_change_minimal_iff [CommSemiring F] (A : Matrix (Fin m) (Fin n) F)
    (B : Matrix (Fin n) (Fin m) F) (hAB : A * B = 1) (C : Depth3Circuit F m k) :
    (C.subst A).IsMinimal ↔ C.IsMinimal := by
  unfold IsMinimal
  simp only [subSum_subst, ks07_coord_change_zero_iff A B hAB,
    map_ne_zero_iff _ (substHom_injective A B hAB)]

end CoordinateChange

/-! ## Section 4: Chinese Remaindering for Depth-3 Circuits -/

/-- Divisibility by `q` is vanishing in the quotient ring `F[x]/(q)`. -/
theorem dvd_iff_quotient_eq_zero [CommRing F] (q P : MvPolynomial (Fin n) F) :
    q ∣ P ↔ Ideal.Quotient.mk (Ideal.span {q}) P = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

/-- **Local-ring reduction:** `C ≡ 0 (mod ℓᵉ)` iff the images of the gates in `F[x]/(ℓᵉ)` sum to
zero. -/
theorem ks07_crt_zero_iff_quotient [CommRing F] (C : Depth3Circuit F n k) (ℓ : LinForm F n)
    (e : Nat) :
    ℓ.toPoly ^ e ∣ C.evalPoly ↔
      ∑ i, Ideal.Quotient.mk (Ideal.span {ℓ.toPoly ^ e}) (C i).toPoly = 0 := by
  rw [dvd_iff_quotient_eq_zero, evalPoly, map_sum]

/-- **Lifting along powers:** vanishing modulo `ℓᵉ` implies vanishing modulo `ℓ^{e'}` for
`e' ≤ e`. -/
theorem dvd_of_pow_le [CommRing F] (ℓ : LinForm F n) {e e' : Nat} (he : e' ≤ e)
    {P : MvPolynomial (Fin n) F} (h : ℓ.toPoly ^ e ∣ P) : ℓ.toPoly ^ e' ∣ P :=
  (pow_dvd_pow _ he).trans h

/-- A polynomial of total degree zero that is nonzero is a unit (over a field). -/
theorem isUnit_of_totalDegree_eq_zero [Field F] {a : MvPolynomial (Fin n) F} (ha : a ≠ 0)
    (h : a.totalDegree = 0) : IsUnit a := by
  rw [totalDegree_eq_zero_iff_eq_C] at h
  have hc : a.coeff 0 ≠ 0 := fun h0 => ha (by rw [h, h0, C_0])
  rw [h]
  exact (Ne.isUnit hc).map C

/-- A form with a nonzero linear part is irreducible in `F[x₁, …, xₙ]`. -/
theorem _root_.PNP.KS07Depth3.LinForm.irreducible_toPoly [Field F] (ℓ : LinForm F n) (i : Fin n)
    (hi : ℓ.coeffs i ≠ 0) : Irreducible ℓ.toPoly := by
  have hdeg := LinForm.totalDegree_toPoly_eq_one ℓ i hi
  have hne := LinForm.toPoly_ne_zero ℓ i hi
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · rw [isUnit_iff_totalDegree_of_isReduced] at hu
    omega
  · have ha : a ≠ 0 := by rintro rfl; exact hne (by rw [hab, zero_mul])
    have hb : b ≠ 0 := by rintro rfl; exact hne (by rw [hab, mul_zero])
    have hsum := totalDegree_mul_of_isDomain ha hb
    rw [← hab, hdeg] at hsum
    rcases Nat.eq_zero_or_pos a.totalDegree with h | h
    · exact Or.inl (isUnit_of_totalDegree_eq_zero ha h)
    · exact Or.inr (isUnit_of_totalDegree_eq_zero hb (by omega))

/-- Two forms with nonzero linear parts whose polynomials are not associated are relatively
prime. -/
theorem _root_.PNP.KS07Depth3.LinForm.isRelPrime_toPoly [Field F] (ℓ ℓ' : LinForm F n) (i i' : Fin n)
    (hi : ℓ.coeffs i ≠ 0) (hi' : ℓ'.coeffs i' ≠ 0) (hna : ¬ Associated ℓ.toPoly ℓ'.toPoly) :
    IsRelPrime ℓ.toPoly ℓ'.toPoly :=
  (ℓ.irreducible_toPoly i hi).isRelPrime_iff_not_dvd.mpr fun h =>
    hna ((ℓ.irreducible_toPoly i hi).associated_of_dvd (ℓ'.irreducible_toPoly i' hi') h)

/-- A product of pairwise relatively prime prime powers divides `P` iff each power does. -/
theorem prod_pow_dvd_iff [Field F] {m : Nat} (q : Fin m → MvPolynomial (Fin n) F) (e : Fin m → Nat)
    (hrel : Pairwise fun j j' => IsRelPrime (q j) (q j')) (P : MvPolynomial (Fin n) F) :
    (∏ j, q j ^ e j) ∣ P ↔ ∀ j, q j ^ e j ∣ P := by
  refine ⟨fun h j => (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)).trans h, fun h => ?_⟩
  exact Fintype.prod_dvd_of_isRelPrime (fun j j' hjj' => ((hrel hjj').pow_left).pow_right) h

/-- **Kayal–Saxena Chinese remaindering for `ΣΠΣ(k)`:** if the first gate factors as
`T₁ = c · ∏ⱼ ℓⱼ^{eⱼ}` with `c ≠ 0` and pairwise relatively prime `ℓⱼ`, then `C ≡ 0 (mod T₁)` iff
the remaining sum `T₂ + ⋯ + Tₖ` vanishes modulo every `ℓⱼ^{eⱼ}`. -/
theorem ks07_crt_zero_iff [Field F] (C : Depth3Circuit F n (k + 1)) {m : Nat}
    (q : Fin m → LinForm F n) (e : Fin m → Nat) (c : F) (hc : c ≠ 0)
    (hT : (C 0).toPoly = MvPolynomial.C c * ∏ j, (q j).toPoly ^ e j)
    (hrel : Pairwise fun j j' => IsRelPrime (q j).toPoly (q j').toPoly) :
    (C 0).toPoly ∣ C.evalPoly ↔ ∀ j, (q j).toPoly ^ e j ∣ ∑ i : Fin k, (C i.succ).toPoly := by
  rw [evalPoly, Fin.sum_univ_succ, dvd_add_right (dvd_refl _), hT,
    ((Ne.isUnit hc).map MvPolynomial.C).mul_left_dvd]
  exact prod_pow_dvd_iff (fun j => (q j).toPoly) e hrel _

/-- Specialization of `ks07_crt_zero_iff` to pairwise non-associated forms with nonzero linear
parts, phrased through the local quotient rings `F[x]/(ℓⱼ^{eⱼ})`. -/
theorem ks07_crt_zero_iff_local [Field F] (C : Depth3Circuit F n (k + 1)) {m : Nat}
    (q : Fin m → LinForm F n) (e : Fin m → Nat) (c : F) (hc : c ≠ 0)
    (hT : (C 0).toPoly = MvPolynomial.C c * ∏ j, (q j).toPoly ^ e j)
    (idx : Fin m → Fin n) (hidx : ∀ j, (q j).coeffs (idx j) ≠ 0)
    (hna : Pairwise fun j j' => ¬ Associated (q j).toPoly (q j').toPoly) :
    (C 0).toPoly ∣ C.evalPoly ↔ ∀ j,
      Ideal.Quotient.mk (Ideal.span {(q j).toPoly ^ e j}) (∑ i : Fin k, (C i.succ).toPoly) = 0 := by
  have hrel : Pairwise fun j j' => IsRelPrime (q j).toPoly (q j').toPoly := fun j j' hjj' =>
    LinForm.isRelPrime_toPoly (q j) (q j') (idx j) (idx j') (hidx j) (hidx j') (hna hjj')
  rw [ks07_crt_zero_iff C q e c hc hT hrel]
  simp only [dvd_iff_quotient_eq_zero]

end Depth3Circuit

end PNP.KS07Depth3
