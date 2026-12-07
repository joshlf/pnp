/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Helton's Matrix-Positivity SOHS Theorem ('02) & Helton–McCullough's NC Positivstellensatz ('04)

This module formalizes the core theory of non-commutative real `*`-algebras, matrix-positive
non-commutative polynomials, Sums of Hermitian Squares (SOHS), and pure quadratic modules:

1. **Free Real `*`-Algebras, Matrix Evaluations, & Sums of Hermitian Squares (`Sections 1–2`):**
   - Defines `FreeStarPoly R α σ` over `MonoidAlgebra R (FreeMonoid α)` parameterized by an
     involutive generator map `σ : α → α` (`σ (σ a) = a`), unifying symmetric-variable polynomials
     `SymNCPoly R g := FreeStarPoly R (Fin g) id` (`x_j^* = x_j`, evaluated on tuples of symmetric
     `d × d` matrices) and formal-adjoint polynomials `FreeAdjNCPoly R g` (`ℝ⟨x, x*⟩`, generators
     `(x_j, x_j^*)` with `(j, b)^* = (j, !b)`).
   - Defines word degree `wordDeg`, symmetric subspace `SymPoly α σ`, matrix evaluation `evalMat`,
     bounded Hilbert-space operator evaluation `evalOp`, and Sums of Hermitian Squares
     `IsSOHS` / `IsBoundedSOHS`.

2. **Helton's (*Ann. Math. '02*, `doi:10.2307/3597203`) Matrix-Positivity SOHS Theorem (`Section 3`):**
   - Proves highest-degree non-cancellation (`sum_star_mul_self_eq_zero_iff`) and PSD Gram-matrix
     trivial-kernel injectivity (`gramPoly_posSemidef_eq_zero_iff`) via spectral decomposition.
   - Proves `boundedSOHS_isClosed` via compactness of unit-trace PSD Gram matrices in finite
     dimensions.
   - Proves **Helton's Theorem (`helton02_matrixPos_iff_boundedSOHS`)**: every symmetric polynomial
     `p` of word degree `≤ 2 * d` that is matrix-positive semidefinite on `D`-dimensional
     representations (with `D = Fintype.card (BoundedWord α d)`) is a degree-`d` bounded SOHS
     (**zero Motzkin gap**), constructed via Hahn–Banach cone separation and finite-dimensional
     GNS matrix congruence `X_a = (R⁻¹)ᵀ K_a R⁻¹`.

3. **Explicit `2 × 2` Symmetric NC-Motzkin Lift vs. Commutative Motzkin (`Section 4`):**
   - Proves the commutative Motzkin polynomial `x⁴ y² + x² y⁴ - 3 x² y² + 1` is globally
     nonnegative on `ℝ²` (`commMotzkin_nonneg`) via an explicit SOS-multiplier identity, yet is
     NOT a commutative sum of squares (`commMotzkin_not_sos`).
   - Constructs the symmetric NC-Motzkin lift `ncMotzkinPoly = x² y² x² + y² x² y² - (3/2)(x y² x +
     y x² y) + 1`, proves its abelianization equals `commMotzkinPoly`, and certifies an explicit
     `2 × 2` rational symmetric matrix witness (`X = [[-2, 1], [1, 2]]`, `Y = [[2, 1/2], [1/2, 1/2]]`)
     having exact `tr = 2507 / 16` and `det = -1122269 / 256 < 0`, proving `ncMotzkinPoly` fails
     matrix positivity and hence is not SOHS (`ncMotzkin_not_matrixPos`, `ncMotzkin_not_sohs`).

4. **Helton–McCullough (*Trans. AMS '04*, `doi:10.1090/S0002-9947-04-03433-6`) Archimedean NC
   Positivstellensatz vs. Commutative Schmüdgen (`Section 5`):**
   - Defines the pure quadratic module `M_Q` (`InPureQuadMod Q p`, with **zero `q_i q_j`
     cross-products**), Archimedean property `IsArchimedean Q`, and bounded Hilbert-space operator
     domain `OpDomain Q`.
   - Proves **Helton–McCullough's Theorem (`helton_mccullough04_archimedean_positivstellensatz`)**
     via `riesz_extension` and bounded GNS Hilbert-space completion (`UniformSpace.Completion`),
     plus the infeasibility certificate `opDomain_empty_iff_neg_one_mem`.
   - Contrasts cleanly with commutative Schmüdgen (`prestel_compact_schmudgen_vs_quadMod`):
     on Prestel's compact semialgebraic set `S = {2x - 1 ≥ 0, 2y - 1 ≥ 0, 1 - xy ≥ 0} ⊆ [1/2, 2]²`,
     `3 - x ≥ 1 > 0` lies in the preordering `P_Q` (using `(2x - 1)(2y - 1)`), yet lies OUTSIDE
     the commutative pure quadratic module `M_Q`.

## Prior-Art Credit

We explicitly credit `https://github.com/google-deepmind/formal-papers` (`HermitianSquares.lean` for
word-degree non-cancellation and Gram LMI syntax on complex `SelfAdjointFreeAlgebra`, `FreeDuality.lean`
for `freeSpectrahedron_le_iff_exists_kraus` on already-linear pencils, `FreeSpectrahedra/Basic.lean`
and `FreeSpectrahedra/Inclusion.lean`, `MatrixPutinar.lean`, and `MatrixPutinarExt.lean` for
commutative matrix Putinar) and `https://github.com/Lucas-Slot/OptimalConvergenceRates` (for
commutative Putinar/Schmüdgen convergence and degree bounds), neither of which formalizes Helton '02,
Helton–McCullough '04, or the `2 × 2` NC-Motzkin separation proved here.
-/

namespace PNP.HeltonMcCulloughNCPositz

open scoped BigOperators Matrix RealInnerProductSpace
open Matrix

/-! ## Section 1: Free Real `*`-Algebras & Matrix / Operator Evaluations -/

/-- The free associative algebra `R⟨α⟩` represented as `MonoidAlgebra R (FreeMonoid α)`. -/
abbrev FreeStarPoly (R : Type*) [Semiring R] (α : Type*) : Type _ :=
  MonoidAlgebra R (FreeMonoid α)

/-- Symmetric-variable free algebra `R⟨x_0, …, x_{g-1}⟩` where `x_j^* = x_j`. -/
abbrev SymNCPoly (R : Type*) [Semiring R] (g : Nat) : Type _ :=
  FreeStarPoly R (Fin g)

/-- Formal-adjoint free `*`-algebra `R⟨x, x*⟩` with generator involution `(j, b) ↦ (j, !b)`. -/
abbrev FreeAdjNCPoly (R : Type*) [Semiring R] (g : Nat) : Type _ :=
  FreeStarPoly R (Fin g × Bool)

/-- Generator involution for `FreeAdjNCPoly`: swaps `x_j` (`false`) and `x_j^*` (`true`). -/
def adjGenInvol (g : Nat) : Fin g × Bool → Fin g × Bool :=
  fun p => (p.1, !p.2)

/-- `adjGenInvol g` is involutive. -/
lemma adjGenInvol_involutive (g : Nat) : Function.Involutive (adjGenInvol g) := by
  rintro ⟨j, b⟩
  cases b <;> rfl

section FreeAlgebraOps

variable {R : Type*} [CommRing R] {α : Type*}

/-- Embed a scalar `c : R` as a constant free polynomial. -/
noncomputable def freeC (c : R) : FreeStarPoly R α :=
  MonoidAlgebra.single (1 : FreeMonoid α) c

/-- The free indeterminate corresponding to `a : α`. -/
noncomputable def freeX (a : α) : FreeStarPoly R α :=
  MonoidAlgebra.single (FreeMonoid.of a) 1

/-- Embed a word `w : FreeMonoid α` as a unit monomial. -/
noncomputable def freeMon (w : FreeMonoid α) : FreeStarPoly R α :=
  MonoidAlgebra.single w 1

/-- Extract the scalar coefficient of word `w` in `p`. -/
def freeCoeff (w : FreeMonoid α) (p : FreeStarPoly R α) : R :=
  p.coeff w

/-- `freeC c` equals `algebraMap R (FreeStarPoly R α) c`. -/
lemma freeC_eq_algebraMap (c : R) : (freeC c : FreeStarPoly R α) = algebraMap R _ c := by
  simp [freeC, MonoidAlgebra.coe_algebraMap]

/-- `freeMon (u * v) = freeMon u * freeMon v`. -/
lemma freeMon_mul (u v : FreeMonoid α) :
    (freeMon (u * v) : FreeStarPoly R α) = freeMon u * freeMon v := by
  simp [freeMon, MonoidAlgebra.single_mul_single]

/-- `freeMon 1 = 1`. -/
lemma freeMon_one : (freeMon (1 : FreeMonoid α) : FreeStarPoly R α) = 1 :=
  rfl

/-- `freeMon (FreeMonoid.of a) = freeX a`. -/
lemma freeMon_of (a : α) : (freeMon (FreeMonoid.of a) : FreeStarPoly R α) = freeX a :=
  rfl

/-- Reversal + generator involution `σ` on words `FreeMonoid α`. -/
def wordStar (σ : α → α) (w : FreeMonoid α) : FreeMonoid α :=
  FreeMonoid.ofList (w.toList.reverse.map σ)

/-- `wordStar σ` is involutive whenever `σ` is involutive. -/
lemma wordStar_invol {σ : α → α} (hσ : Function.Involutive σ) (w : FreeMonoid α) :
    wordStar σ (wordStar σ w) = w := by
  apply FreeMonoid.toList.injective
  simp only [wordStar, FreeMonoid.toList_ofList, List.map_reverse, List.reverse_reverse,
    List.map_map]
  rw [hσ.comp_self, List.map_id]

/-- `wordStar σ 1 = 1`. -/
@[simp]
lemma wordStar_one (σ : α → α) : wordStar σ (1 : FreeMonoid α) = 1 :=
  rfl

/-- `wordStar σ (FreeMonoid.of a) = FreeMonoid.of (σ a)`. -/
@[simp]
lemma wordStar_of (σ : α → α) (a : α) :
    wordStar σ (FreeMonoid.of a) = FreeMonoid.of (σ a) :=
  rfl

/-- `wordStar σ` reverses multiplication. -/
lemma wordStar_mul (σ : α → α) (u v : FreeMonoid α) :
    wordStar σ (u * v) = wordStar σ v * wordStar σ u := by
  apply FreeMonoid.toList.injective
  simp [wordStar, FreeMonoid.toList_mul, List.reverse_append]

/-- `wordStar σ` preserves word length. -/
@[simp]
lemma wordStar_length (σ : α → α) (w : FreeMonoid α) :
    (wordStar σ w).toList.length = w.toList.length := by
  simp [wordStar]

/-- Involution `*` on `FreeStarPoly R α` induced by `σ : α → α`:
`(∑ c_w w)^* = ∑ c_w (wordStar σ w)`. -/
noncomputable def polyStar (σ : α → α) (p : FreeStarPoly R α) : FreeStarPoly R α :=
  p.coeff.sum fun w c => MonoidAlgebra.single (wordStar σ w) c

/-- `polyStar σ` is additive. -/
lemma polyStar_add (σ : α → α) (p q : FreeStarPoly R α) :
    polyStar σ (p + q) = polyStar σ p + polyStar σ q := by
  classical
  unfold polyStar
  change (p.coeff + q.coeff).sum (fun w c => MonoidAlgebra.single (wordStar σ w) c) = _
  exact Finsupp.sum_add_index (fun _ => by simp) (fun _ _ _ => by simp [MonoidAlgebra.single_add])

/-- `polyStar σ 0 = 0`. -/
@[simp]
lemma polyStar_zero (σ : α → α) : polyStar σ (0 : FreeStarPoly R α) = 0 := by
  simp [polyStar, MonoidAlgebra.coeff_zero]

/-- `polyStar σ (MonoidAlgebra.single w c) = MonoidAlgebra.single (wordStar σ w) c`. -/
@[simp]
lemma polyStar_single (σ : α → α) (w : FreeMonoid α) (c : R) :
    polyStar σ (MonoidAlgebra.single w c : FreeStarPoly R α) =
      MonoidAlgebra.single (wordStar σ w) c := by
  classical
  unfold polyStar
  change (Finsupp.single w c).sum (fun u r => MonoidAlgebra.single (wordStar σ u) r) = _
  exact Finsupp.sum_single_index (by simp)

/-- `polyStar σ 1 = 1`. -/
@[simp]
lemma polyStar_one (σ : α → α) : polyStar σ (1 : FreeStarPoly R α) = 1 := by
  change polyStar σ (MonoidAlgebra.single (1 : FreeMonoid α) (1 : R)) = _
  rw [polyStar_single, wordStar_one]
  rfl

/-- `polyStar σ (freeC c) = freeC c`. -/
@[simp]
lemma polyStar_freeC (σ : α → α) (c : R) :
    polyStar σ (freeC c : FreeStarPoly R α) = freeC c := by
  unfold freeC
  rw [polyStar_single, wordStar_one]

/-- `polyStar σ (freeX a) = freeX (σ a)`. -/
@[simp]
lemma polyStar_freeX (σ : α → α) (a : α) :
    polyStar σ (freeX a : FreeStarPoly R α) = freeX (σ a) := by
  unfold freeX
  rw [polyStar_single, wordStar_of]

/-- `polyStar σ` commutes with scalar multiplication. -/
lemma polyStar_smul (σ : α → α) (r : R) (p : FreeStarPoly R α) :
    polyStar σ (r • p) = r • polyStar σ p := by
  classical
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b iha ihb => simp [smul_add, polyStar_add, iha, ihb]
  | single w c =>
    rw [MonoidAlgebra.smul_single', polyStar_single, polyStar_single, MonoidAlgebra.smul_single']

/-- `polyStar σ` is an anti-homomorphism reversing multiplication. -/
lemma polyStar_mul (σ : α → α) (p q : FreeStarPoly R α) :
    polyStar σ (p * q) = polyStar σ q * polyStar σ p := by
  classical
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b iha ihb => simp [add_mul, mul_add, polyStar_add, iha, ihb]
  | single w₁ c₁ =>
    induction q using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b iha ihb => simp [mul_add, add_mul, polyStar_add, iha, ihb]
    | single w₂ c₂ =>
      simp only [MonoidAlgebra.single_mul_single, polyStar_single, wordStar_mul, mul_comm c₁ c₂]

/-- `polyStar σ` is involutive whenever `σ` is involutive. -/
lemma polyStar_invol {σ : α → α} (hσ : Function.Involutive σ) (p : FreeStarPoly R α) :
    polyStar σ (polyStar σ p) = p := by
  classical
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b iha ihb => simp [polyStar_add, iha, ihb]
  | single w c => simp [wordStar_invol hσ]

/-- `polyStar σ (-p) = - polyStar σ p`. -/
lemma polyStar_neg (σ : α → α) (p : FreeStarPoly R α) :
    polyStar σ (-p) = -polyStar σ p := by
  have h := polyStar_smul σ (-1 : R) p
  simpa using h

/-- `polyStar σ (p - q) = polyStar σ p - polyStar σ q`. -/
lemma polyStar_sub (σ : α → α) (p q : FreeStarPoly R α) :
    polyStar σ (p - q) = polyStar σ p - polyStar σ q := by
  rw [sub_eq_add_neg, polyStar_add, polyStar_neg, ← sub_eq_add_neg]

/-- `polyStar σ` distributes over `Finset.sum`. -/
lemma polyStar_finset_sum {ι : Type*} (σ : α → α) (s : Finset ι) (f : ι → FreeStarPoly R α) :
    polyStar σ (∑ i ∈ s, f i) = ∑ i ∈ s, polyStar σ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, polyStar_add, ih]

/-- `polyStar σ` distributes over `List.sum`. -/
lemma polyStar_list_sum (σ : α → α) (xs : List (FreeStarPoly R α)) :
    polyStar σ xs.sum = (xs.map (polyStar σ)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [polyStar_add, ih]

/-- Coefficient of `polyStar σ p` at `w` equals `p (wordStar σ w)` when `σ` is involutive. -/
lemma freeCoeff_polyStar {σ : α → α} (hσ : Function.Involutive σ) (w : FreeMonoid α)
    (p : FreeStarPoly R α) :
    freeCoeff w (polyStar σ p) = freeCoeff (wordStar σ w) p := by
  classical
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp [freeCoeff]
  | add a b iha ihb =>
    unfold freeCoeff at iha ihb ⊢
    rw [polyStar_add]
    change (polyStar σ a).coeff w + (polyStar σ b).coeff w =
      a.coeff (wordStar σ w) + b.coeff (wordStar σ w)
    rw [iha, ihb]
  | single u c =>
    unfold freeCoeff
    rw [polyStar_single]
    change (Finsupp.single (wordStar σ u) c) w = (Finsupp.single u c) (wordStar σ w)
    simp only [Finsupp.single_apply]
    by_cases h : wordStar σ u = w
    · have h' : u = wordStar σ w := by rw [← h, wordStar_invol hσ]
      simp [h', wordStar_invol hσ]
    · have h' : u ≠ wordStar σ w := fun heq => h (by rw [heq, wordStar_invol hσ])
      simp [h, h']

/-- A free polynomial `p` is symmetric (`*`-invariant) with respect to `σ` iff `polyStar σ p = p`. -/
def IsSymPoly (σ : α → α) (p : FreeStarPoly R α) : Prop :=
  polyStar σ p = p

/-- Symmetric polynomials form a real/scalar submodule `SymPoly α σ`. -/
def SymPoly (R : Type*) [CommRing R] (α : Type*) (σ : α → α) :
    Submodule R (FreeStarPoly R α) where
  carrier := { p | IsSymPoly σ p }
  zero_mem' := polyStar_zero σ
  add_mem' hp hq := by
    change polyStar σ (_ + _) = _
    rw [polyStar_add, hp, hq]
  smul_mem' r p hp := by
    change polyStar σ (r • p) = r • p
    rw [polyStar_smul, hp]

/-- Symmetrization operator `symmetrize σ p := p + polyStar σ p`. -/
noncomputable def symmetrize (σ : α → α) (p : FreeStarPoly R α) : FreeStarPoly R α :=
  p + polyStar σ p

/-- `symmetrize σ p` is always symmetric when `σ` is involutive. -/
lemma isSymPoly_symmetrize {σ : α → α} (hσ : Function.Involutive σ) (p : FreeStarPoly R α) :
    IsSymPoly σ (symmetrize σ p) := by
  unfold IsSymPoly symmetrize
  rw [polyStar_add, polyStar_invol hσ, add_comm]

/-- `polyStar σ (polyStar σ g * g) = polyStar σ g * g` for any `g` when `σ` is involutive. -/
lemma isSymPoly_star_mul_self {σ : α → α} (hσ : Function.Involutive σ) (g : FreeStarPoly R α) :
    IsSymPoly σ (polyStar σ g * g) := by
  unfold IsSymPoly
  rw [polyStar_mul, polyStar_invol hσ]

/-- `polyStar σ (polyStar σ f * q * f) = polyStar σ f * q * f` when `q` is symmetric. -/
lemma isSymPoly_sandwich {σ : α → α} (hσ : Function.Involutive σ)
    {q : FreeStarPoly R α} (hq : IsSymPoly σ q) (f : FreeStarPoly R α) :
    IsSymPoly σ (polyStar σ f * q * f) := by
  unfold IsSymPoly
  rw [polyStar_mul, polyStar_mul, polyStar_invol hσ, hq, mul_assoc]

/-- Lift a generator assignment `v : α → A` to an `R`-algebra homomorphism `FreeStarPoly R α →ₐ[R] A`. -/
noncomputable def evalAlg {A : Type*} [Ring A] [Algebra R A] (v : α → A) :
    FreeStarPoly R α →ₐ[R] A :=
  MonoidAlgebra.lift R A (FreeMonoid α) (FreeMonoid.lift v)

/-- Evaluation of `freeC c` under `evalAlg v`. -/
@[simp]
lemma evalAlg_freeC {A : Type*} [Ring A] [Algebra R A] (v : α → A) (c : R) :
    evalAlg v (freeC c) = algebraMap R A c := by
  rw [freeC_eq_algebraMap, AlgHom.commutes]

/-- Evaluation of `freeX a` under `evalAlg v`. -/
@[simp]
lemma evalAlg_freeX {A : Type*} [Ring A] [Algebra R A] (v : α → A) (a : α) :
    evalAlg (R := R) v (freeX a) = v a := by
  rw [evalAlg, freeX, MonoidAlgebra.lift_single, FreeMonoid.lift_eval_of, one_smul]

/-- Evaluation commutes with `polyStar σ` whenever `v (σ a) = star (v a)`. -/
lemma evalAlg_polyStar {A : Type*} [Ring A] [StarRing A] [Algebra R A]
    (trivStar : ∀ r : R, star (algebraMap R A r) = algebraMap R A r)
    {σ : α → α} {v : α → A} (hv : ∀ a, v (σ a) = star (v a)) (p : FreeStarPoly R α) :
    evalAlg v (polyStar σ p) = star (evalAlg v p) := by
  classical
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b iha ihb => simp [polyStar_add, map_add, star_add, iha, ihb]
  | single w c =>
    rw [polyStar_single, evalAlg, MonoidAlgebra.lift_single, MonoidAlgebra.lift_single]
    rw [Algebra.smul_def, Algebra.smul_def, star_mul, trivStar, ← Algebra.commutes]
    congr 1
    induction w using FreeMonoid.recOn with
    | one => simp [wordStar_one]
    | of_mul a ws ih =>
      rw [wordStar_mul, wordStar_of, map_mul, map_mul, star_mul, ih]
      simp [hv a]

/-- Evaluation on `n × n` matrices over `R` for a matrix tuple `X : α → Matrix n n R`. -/
noncomputable def evalMat {n : Type*} [Fintype n] [DecidableEq n]
    (X : α → Matrix n n R) (p : FreeStarPoly R α) : Matrix n n R :=
  evalAlg X p

/-- `evalMat X` preserves `polyStar σ` whenever `X (σ a) = (X a)ᵀ`. -/
lemma evalMat_polyStar {n : Type*} [Fintype n] [DecidableEq n]
    {σ : α → α} {X : α → Matrix n n R} (hX : ∀ a, X (σ a) = (X a)ᵀ)
    (p : FreeStarPoly R α) : evalMat X (polyStar σ p) = (evalMat X p)ᵀ := by
  let _ : StarRing (Matrix n n R) :=
    { star := Matrix.transpose
      star_involutive := Matrix.transpose_transpose
      star_mul := Matrix.transpose_mul
      star_add := Matrix.transpose_add }
  exact evalAlg_polyStar
    (fun r => by
      change (algebraMap R (Matrix n n R) r)ᵀ =
        algebraMap R (Matrix n n R) r
      rw [Matrix.algebraMap_eq_diagonal]
      ext i j
      by_cases hij : i = j <;> simp [Matrix.diagonal, hij, eq_comm]) hX p

/-- Compatibility predicate for `X : α → Matrix n n R` with involution `σ`:
`X (σ a) = (X a)ᵀ` for all `a`. For `σ = id`, this asserts every `X a` is symmetric;
for `σ = adjGenInvol g`, this pairs `x_j ↦ X_j` and `x_j^* ↦ X_jᵀ`. -/
def IsStarTuple {n : Type*} (σ : α → α) (X : α → Matrix n n R) : Prop :=
  ∀ a : α, X (σ a) = (X a)ᵀ

/-- For any symmetric `p` (`IsSymPoly σ p`) and `*-`compatible matrix tuple `X`, `evalMat X p` is symmetric. -/
lemma isHermitian_evalMat_of_isSymPoly {n : Type*} [Fintype n] [DecidableEq n]
    {σ : α → α} {X : α → Matrix n n ℝ} (hX : IsStarTuple σ X) {p : FreeStarPoly ℝ α}
    (hp : IsSymPoly σ p) : (evalMat X p).IsHermitian := by
  change (evalMat X p)ᵀ = evalMat X p
  rw [← evalMat_polyStar hX p, hp]

/-- Evaluation on `H →L[ℝ] H` (bounded linear operators on a real Hilbert space `H`). -/
noncomputable def evalOp {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (X : α → (H →L[ℝ] H)) (p : FreeStarPoly ℝ α) : H →L[ℝ] H :=
  evalAlg X p

/-- Operator-tuple `*-`compatibility: `X (σ a) = (X a).adjoint` in `H →L[ℝ] H`. -/
def IsOpStarTuple {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (σ : α → α) (X : α → (H →L[ℝ] H)) : Prop :=
  ∀ a : α, X (σ a) = ContinuousLinearMap.adjoint (X a)

/-- `evalOp X` commutes with `polyStar σ` via `ContinuousLinearMap.adjoint`. -/
lemma evalOp_polyStar {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {σ : α → α} {X : α → (H →L[ℝ] H)} (hX : IsOpStarTuple σ X) (p : FreeStarPoly ℝ α) :
    evalOp X (polyStar σ p) = ContinuousLinearMap.adjoint (evalOp X p) := by
  let _ : StarRing (H →L[ℝ] H) :=
    { star := ContinuousLinearMap.adjoint
      star_involutive := ContinuousLinearMap.adjoint_adjoint
      star_mul := ContinuousLinearMap.adjoint_comp
      star_add := fun f g => map_add ContinuousLinearMap.adjoint f g }
  exact evalAlg_polyStar
    (fun r => by
      change ContinuousLinearMap.adjoint (r • (1 : H →L[ℝ] H)) = r • (1 : H →L[ℝ] H)
      rw [map_smul, ContinuousLinearMap.adjoint_one])
    hX p

end FreeAlgebraOps

/-! ## Section 2: Sums of Hermitian Squares (SOHS) & Word-Degree Non-Cancellation -/

section BoundedSOHS

variable {α : Type*}

/-- Word degree of a free polynomial: maximum word length over nonzero coefficients (`0` for `0`). -/
noncomputable def wordDeg {R : Type*} [CommRing R] (p : FreeStarPoly R α) : Nat :=
  p.coeff.support.sup fun w => w.toList.length

/-- Zero polynomial has word degree `0`. -/
@[simp]
lemma wordDeg_zero {R : Type*} [CommRing R] : wordDeg (0 : FreeStarPoly R α) = 0 := by
  simp [wordDeg, MonoidAlgebra.coeff_zero]

/-- If `wordDeg p < w.toList.length`, then the coefficient of `w` in `p` is zero. -/
lemma coeff_eq_zero_of_wordDeg_lt {R : Type*} [CommRing R] {p : FreeStarPoly R α}
    {w : FreeMonoid α} (hw : wordDeg p < w.toList.length) : p.coeff w = 0 := by
  by_contra h
  have hmem : w ∈ p.coeff.support := Finsupp.mem_support_iff.mpr h
  have hle : w.toList.length ≤ wordDeg p := Finset.le_sup (f := fun u : FreeMonoid α => u.toList.length) hmem
  omega

/-- Characterization of `wordDeg p ≤ d`: all words of length `> d` have zero coefficient. -/
lemma wordDeg_le_iff {R : Type*} [CommRing R] {p : FreeStarPoly R α} {d : Nat} :
    wordDeg p ≤ d ↔ ∀ w : FreeMonoid α, d < w.toList.length → p.coeff w = 0 := by
  constructor
  · intro hp w hw
    exact coeff_eq_zero_of_wordDeg_lt (lt_of_le_of_lt hp hw)
  · intro h
    refine Finset.sup_le fun w hw => ?_
    by_contra! hgt
    exact (Finsupp.mem_support_iff.mp hw) (h w hgt)

/-- Word degree of a sum is at most the maximum of the word degrees. -/
lemma wordDeg_add_le {R : Type*} [CommRing R] (p q : FreeStarPoly R α) :
    wordDeg (p + q) ≤ max (wordDeg p) (wordDeg q) := by
  rw [wordDeg_le_iff]
  intro w hw
  change p.coeff w + q.coeff w = 0
  rw [coeff_eq_zero_of_wordDeg_lt (lt_of_le_of_lt (le_max_left _ _) hw),
    coeff_eq_zero_of_wordDeg_lt (lt_of_le_of_lt (le_max_right _ _) hw), add_zero]

/-- Negation preserves word degree. -/
@[simp]
lemma wordDeg_neg {R : Type*} [CommRing R] (p : FreeStarPoly R α) :
    wordDeg (-p) = wordDeg p := by
  unfold wordDeg
  have hsup : (-p).coeff.support = p.coeff.support := by
    ext w
    simp [MonoidAlgebra.coeff_neg]
  rw [hsup]

/-- Scalar multiplication does not increase word degree. -/
lemma wordDeg_smul_le {R : Type*} [CommRing R] (r : R) (p : FreeStarPoly R α) :
    wordDeg (r • p) ≤ wordDeg p := by
  rw [wordDeg_le_iff]
  intro w hw
  change r * p.coeff w = 0
  rw [coeff_eq_zero_of_wordDeg_lt hw, mul_zero]

/-- Word degree of a single monomial `MonoidAlgebra.single w c` is at most `w.toList.length`. -/
lemma wordDeg_single_le {R : Type*} [CommRing R] (w : FreeMonoid α) (c : R) :
    wordDeg (MonoidAlgebra.single w c : FreeStarPoly R α) ≤ w.toList.length := by
  classical
  rw [wordDeg_le_iff]
  intro u hu
  change (Finsupp.single w c : FreeMonoid α →₀ R) u = 0
  rw [Finsupp.single_apply, ite_eq_right_iff]
  intro heq
  subst heq
  omega

/-- Constant polynomials have word degree `0`. -/
@[simp]
lemma wordDeg_freeC {R : Type*} [CommRing R] (c : R) :
    wordDeg (freeC c : FreeStarPoly R α) = 0 :=
  Nat.eq_zero_of_le_zero (by simpa [freeC] using wordDeg_single_le (R := R) (1 : FreeMonoid α) c)

/-- Generators `freeX a` have word degree at most `1`. -/
lemma wordDeg_freeX_le {R : Type*} [CommRing R] (a : α) :
    wordDeg (freeX a : FreeStarPoly R α) ≤ 1 := by
  simpa [freeX] using wordDeg_single_le (R := R) (FreeMonoid.of a) 1

/-- Finite sum word-degree bound. -/
lemma wordDeg_sum_le {R ι : Type*} [CommRing R] (s : Finset ι) (f : ι → FreeStarPoly R α) (d : Nat)
    (hf : ∀ i ∈ s, wordDeg (f i) ≤ d) : wordDeg (∑ i ∈ s, f i) ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (wordDeg_add_le _ _).trans (max_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- Word degree is subadditive under multiplication. -/
lemma wordDeg_mul_le {R : Type*} [CommRing R] (p q : FreeStarPoly R α) :
    wordDeg (p * q) ≤ wordDeg p + wordDeg q := by
  classical
  rw [wordDeg_le_iff]
  intro w hw
  rw [MonoidAlgebra.coeff_mul]
  change ∑ u ∈ p.coeff.support, ∑ v ∈ q.coeff.support,
      (if u * v = w then p.coeff u * q.coeff v else 0) = 0
  refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => ?_
  rw [ite_eq_right_iff]
  intro huv
  exfalso
  have h1 : u.toList.length ≤ wordDeg p :=
    Finset.le_sup (f := fun t : FreeMonoid α => t.toList.length) hu
  have h2 : v.toList.length ≤ wordDeg q :=
    Finset.le_sup (f := fun t : FreeMonoid α => t.toList.length) hv
  have hlen : w.toList.length = u.toList.length + v.toList.length := by
    rw [← huv, FreeMonoid.toList_mul, List.length_append]
  omega

/-- `polyStar σ` preserves `wordDeg` whenever `σ` is involutive. -/
lemma wordDeg_polyStar {R : Type*} [CommRing R] {σ : α → α} (hσ : Function.Involutive σ)
    (p : FreeStarPoly R α) : wordDeg (polyStar σ p) = wordDeg p := by
  classical
  apply le_antisymm
  · rw [wordDeg_le_iff]
    intro w hw
    change freeCoeff w (polyStar σ p) = 0
    rw [freeCoeff_polyStar hσ]
    exact coeff_eq_zero_of_wordDeg_lt (by simpa [wordStar_length] using hw)
  · rw [wordDeg_le_iff]
    intro w hw
    have hw' : wordDeg (polyStar σ p) < (wordStar σ w).toList.length := by
      simpa [wordStar_length] using hw
    have h0 := coeff_eq_zero_of_wordDeg_lt hw'
    change freeCoeff (wordStar σ w) (polyStar σ p) = 0 at h0
    rw [freeCoeff_polyStar hσ, wordStar_invol hσ] at h0
    exact h0

/-- Coefficient of a finite sum equals the sum of coefficients. -/
lemma coeff_finset_sum {R ι : Type*} [CommRing R] (s : Finset ι) (f : ι → FreeStarPoly R α)
    (m : FreeMonoid α) : (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MonoidAlgebra.coeff_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hadd : (f a + ∑ i ∈ s, f i).coeff m = (f a).coeff m + (∑ i ∈ s, f i).coeff m := by
      simp [MonoidAlgebra.coeff_add]
    rw [hadd, ih]

/-- Rewrite a `List.map` sum into a `Fin xs.length` sum. -/
lemma list_map_sum_eq_fin_sum {R M : Type*} [AddCommMonoid M] (xs : List R) (f : R → M) :
    (xs.map f).sum = ∑ k : Fin xs.length, f xs[k] := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hsucc : (∑ k : Fin (x :: xs).length, f (x :: xs)[k]) =
        f x + ∑ k : Fin xs.length, f xs[k] := by
      simpa [List.length_cons] using Fin.sum_univ_succ (fun k : Fin (xs.length + 1) => f (x :: xs)[k])
    rw [hsucc, ih]

/-- A free polynomial is a Sum of Hermitian Squares (SOHS) with respect to `σ`. -/
def IsSOHS {R : Type*} [CommRing R] (σ : α → α) (p : FreeStarPoly R α) : Prop :=
  ∃ fs : List (FreeStarPoly R α), p = (fs.map fun f => polyStar σ f * f).sum

/-- A free polynomial is a degree-`d` bounded SOHS (`∑ f_k^* f_k` with `wordDeg f_k ≤ d`). -/
def IsBoundedSOHS {R : Type*} [CommRing R] (σ : α → α) (d : Nat) (p : FreeStarPoly R α) : Prop :=
  ∃ fs : List (FreeStarPoly R α), (∀ f ∈ fs, wordDeg f ≤ d) ∧
    p = (fs.map fun f => polyStar σ f * f).sum

/-- Every bounded SOHS is an SOHS. -/
lemma IsBoundedSOHS.isSOHS {R : Type*} [CommRing R] {σ : α → α} {d : Nat} {p : FreeStarPoly R α}
    (hp : IsBoundedSOHS σ d p) : IsSOHS σ p :=
  let ⟨fs, _, hfs⟩ := hp
  ⟨fs, hfs⟩

/-- Every SOHS polynomial is symmetric (`IsSymPoly σ p`). -/
lemma isSymPoly_of_isSOHS {R : Type*} [CommRing R] {σ : α → α} (hσ : Function.Involutive σ)
    {p : FreeStarPoly R α} (hp : IsSOHS σ p) : IsSymPoly σ p := by
  obtain ⟨fs, rfl⟩ := hp
  unfold IsSymPoly
  rw [polyStar_list_sum]
  congr 1
  induction fs with
  | nil => simp
  | cons f fs ih =>
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨by rw [polyStar_mul, polyStar_invol hσ], ih⟩

/-- Every SOHS polynomial evaluates positively (`PosSemidef`) on every `*-`compatible matrix tuple. -/
lemma posSemidef_evalMat_of_isSOHS {n : Type*} [Fintype n] [DecidableEq n]
    {σ : α → α} {X : α → Matrix n n ℝ} (hX : IsStarTuple σ X) {p : FreeStarPoly ℝ α}
    (hp : IsSOHS σ p) : (evalMat X p).PosSemidef := by
  obtain ⟨fs, rfl⟩ := hp
  induction fs with
  | nil => simp [evalMat, Matrix.PosSemidef.zero]
  | cons f fs ih =>
    simp only [List.map_cons, List.sum_cons]
    change (evalMat X (polyStar σ f * f + (fs.map fun g => polyStar σ g * g).sum)).PosSemidef
    rw [evalMat, map_add]
    refine Matrix.PosSemidef.add ?_ ih
    have hmul : evalAlg X (polyStar σ f * f) = (evalMat X f)ᴴ * evalMat X f := by
      rw [map_mul]
      change evalMat X (polyStar σ f) * evalMat X f = (evalMat X f)ᵀ * evalMat X f
      rw [evalMat_polyStar hX]
    rw [hmul]
    exact Matrix.posSemidef_conjTranspose_mul_self (evalMat X f)

/-- Every SOHS polynomial evaluates positively (`0 ≤ inner ℝ (evalOp X p h) h`) on any Hilbert-space
`*-`compatible operator tuple `X`. -/
lemma opInner_nonneg_of_isSOHS {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {σ : α → α} {X : α → (H →L[ℝ] H)} (hX : IsOpStarTuple σ X)
    {p : FreeStarPoly ℝ α} (hp : IsSOHS σ p) (h : H) :
    0 ≤ inner ℝ (evalOp X p h) h := by
  obtain ⟨fs, rfl⟩ := hp
  induction fs with
  | nil => simp [evalOp]
  | cons f fs ih =>
    change 0 ≤ inner ℝ (evalOp X (polyStar σ f * f + (fs.map fun g => polyStar σ g * g).sum) h) h
    rw [evalOp, map_add, _root_.add_apply, inner_add_left]
    refine add_nonneg ?_ ih
    have hterm : evalAlg X (polyStar σ f * f) =
        ContinuousLinearMap.adjoint (evalOp X f) * evalOp X f := by
      rw [map_mul]
      congr 1
      exact evalOp_polyStar hX f
    rw [hterm]
    change 0 ≤ inner ℝ ((ContinuousLinearMap.adjoint (evalOp X f)) (evalOp X f h)) h
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact real_inner_self_nonneg

/-- In `polyStar σ g * g`, if `u ∈ support (polyStar σ g)`, `v ∈ support g`, `wordDeg g ≤ |w|`, and
`u * v = wordStar σ w * w`, then `u = wordStar σ w` and `v = w`. -/
lemma eq_wordStar_mul_self_of_mem_support {R : Type*} [CommRing R] {σ : α → α}
    (hσ : Function.Involutive σ) {g : FreeStarPoly R α} {w u v : FreeMonoid α}
    (hw : wordDeg g ≤ w.toList.length)
    (hu : u ∈ (polyStar σ g).coeff.support) (hv : v ∈ g.coeff.support)
    (huv : u * v = wordStar σ w * w) : u = wordStar σ w ∧ v = w := by
  have hu_len : u.toList.length ≤ w.toList.length := by
    have h1 : (wordStar σ u).toList.length ≤ wordDeg (polyStar σ g) := by
      rw [wordStar_length]
      exact Finset.le_sup (f := fun t : FreeMonoid α => t.toList.length) hu
    rw [wordDeg_polyStar hσ, wordStar_length] at h1
    exact h1.trans hw
  have hv_len : v.toList.length ≤ w.toList.length :=
    (Finset.le_sup (f := fun t : FreeMonoid α => t.toList.length) hv).trans hw
  have hsum_len : u.toList.length + v.toList.length = w.toList.length + w.toList.length := by
    have h := congrArg (fun t : FreeMonoid α => t.toList.length) huv
    simpa [FreeMonoid.toList_mul, wordStar_length] using h
  have hu_eq_len : u.toList.length = (wordStar σ w).toList.length := by
    rw [wordStar_length]
    omega
  have hl := congrArg FreeMonoid.toList huv
  simp only [FreeMonoid.toList_mul] at hl
  have hpair := List.append_inj hl hu_eq_len
  have hu_eq : u = wordStar σ w := FreeMonoid.toList.injective hpair.1
  exact ⟨hu_eq, mul_left_cancel (hu_eq ▸ huv)⟩

/-- Highest-degree cancellation-free identity for a single Hermitian square `polyStar σ g * g`:
for any word `w` of length at least `wordDeg g`, the coefficient of `wordStar σ w * w` is `(g.coeff w)^2`. -/
lemma coeff_wordStar_mul_self_of_le {R : Type*} [CommRing R] {σ : α → α}
    (hσ : Function.Involutive σ) {g : FreeStarPoly R α} {w : FreeMonoid α}
    (hw : wordDeg g ≤ w.toList.length) :
    (polyStar σ g * g).coeff (wordStar σ w * w) = g.coeff w * g.coeff w := by
  classical
  rw [MonoidAlgebra.coeff_mul]
  change ∑ u ∈ (polyStar σ g).coeff.support, ∑ v ∈ g.coeff.support,
      (if u * v = wordStar σ w * w then (polyStar σ g).coeff u * g.coeff v else 0) =
    g.coeff w * g.coeff w
  have hcongr : ∀ u ∈ (polyStar σ g).coeff.support,
      (∑ v ∈ g.coeff.support,
        if u * v = wordStar σ w * w then (polyStar σ g).coeff u * g.coeff v else 0) =
      if u = wordStar σ w then (polyStar σ g).coeff u * g.coeff w else 0 := fun u hu => by
    have hite : ∀ v ∈ g.coeff.support,
        (if u * v = wordStar σ w * w then (polyStar σ g).coeff u * g.coeff v else 0) =
        if u = wordStar σ w ∧ v = w then (polyStar σ g).coeff u * g.coeff v else 0 := fun v hv => by
      by_cases huv : u * v = wordStar σ w * w
      · obtain ⟨rfl, rfl⟩ := eq_wordStar_mul_self_of_mem_support hσ hw hu hv huv; simp
      · have hne : ¬(u = wordStar σ w ∧ v = w) := fun h => huv (by rcases h with ⟨rfl, rfl⟩; rfl)
        simp only [huv, hne, ↓reduceIte]
    rw [Finset.sum_congr rfl hite]
    by_cases hu' : u = wordStar σ w
    · simp only [hu', true_and, ↓reduceIte, Finset.sum_ite_eq']
      by_cases hw_mem : w ∈ g.coeff.support <;> simp [hw_mem, Finsupp.notMem_support_iff.mp]
    · simp only [hu', false_and, ↓reduceIte, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq']
  by_cases hu_mem : wordStar σ w ∈ (polyStar σ g).coeff.support
  · simp only [hu_mem, ↓reduceIte]
    change freeCoeff (wordStar σ w) (polyStar σ g) * g.coeff w = _
    rw [freeCoeff_polyStar hσ, wordStar_invol hσ]; rfl
  · have h0 : g.coeff w = 0 := by
      have hc : freeCoeff (wordStar σ w) (polyStar σ g) = 0 := Finsupp.notMem_support_iff.mp hu_mem
      rwa [freeCoeff_polyStar hσ, wordStar_invol hσ] at hc
    simp [hu_mem, h0]

/-- Helper for highest-degree contradiction on finite families `g : ι → FreeStarPoly ℝ α`:
if `s` contains `k₀` with `wordDeg (g k₀) = s.sup (wordDeg ∘ g)` and `g k₀ ≠ 0`, there is a word `w`
at length `s.sup (wordDeg ∘ g)` where `(∑ k ∈ s, g_k^* g_k).coeff (w^* w) > 0`. -/
lemma exists_witness_sum_star_mul_self_pos {ι : Type*} {σ : α → α} (hσ : Function.Involutive σ)
    (s : Finset ι) (g : ι → FreeStarPoly ℝ α) {k : ι} (hk : k ∈ s) (hne : g k ≠ 0) :
    ∃ w : FreeMonoid α,
      (s.sup fun i => wordDeg (g i)) = w.toList.length ∧
      0 < (∑ i ∈ s, polyStar σ (g i) * g i).coeff (wordStar σ w * w) := by
  classical
  let L := s.sup fun i => wordDeg (g i)
  have hexL : ∃ k₁ ∈ s, g k₁ ≠ 0 ∧ wordDeg (g k₁) = L := by
    by_cases hL0 : L = 0
    · have hle : wordDeg (g k) ≤ L := Finset.le_sup (f := fun i => wordDeg (g i)) hk
      exact ⟨k, hk, hne, by omega⟩
    · have hsne : s.Nonempty := ⟨k, hk⟩
      obtain ⟨k₁, hk₁, hmax⟩ := Finset.exists_mem_eq_sup s hsne (fun i => wordDeg (g i))
      have hg₁ : g k₁ ≠ 0 := by
        intro hz
        have hzero : wordDeg (g k₁) = 0 := by rw [hz, wordDeg_zero]
        exact hL0 (hmax.trans hzero)
      exact ⟨k₁, hk₁, hg₁, hmax.symm⟩
  obtain ⟨k₁, hk₁, hg₁, hdeg₁⟩ := hexL
  have hsupp : (g k₁).coeff.support.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hempty
    exact hg₁ (by ext u; rw [hempty]; rfl)
  obtain ⟨w, hw_mem, hw_len⟩ :=
    Finset.exists_mem_eq_sup _ hsupp (fun t : FreeMonoid α => t.toList.length)
  have hwc : (g k₁).coeff w ≠ 0 := Finsupp.mem_support_iff.mp hw_mem
  have hlen_eq : L = w.toList.length := by
    rw [← hdeg₁]
    exact hw_len
  refine ⟨w, hlen_eq, ?_⟩
  rw [coeff_finset_sum]
  have hcongr : ∑ i ∈ s, (polyStar σ (g i) * g i).coeff (wordStar σ w * w) =
      ∑ i ∈ s, (g i).coeff w * (g i).coeff w := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : wordDeg (g i) ≤ w.toList.length := by
      have hsup : wordDeg (g i) ≤ L := Finset.le_sup (f := fun j => wordDeg (g j)) hi
      omega
    exact coeff_wordStar_mul_self_of_le hσ hi_le
  rw [hcongr]
  have hterm : 0 < (g k₁).coeff w * (g k₁).coeff w := mul_self_pos.mpr hwc
  have hnonneg : ∀ i ∈ s, 0 ≤ (g i).coeff w * (g i).coeff w := fun i _ => mul_self_nonneg _
  exact lt_of_lt_of_le hterm (Finset.single_le_sum hnonneg hk₁)

/-- Highest-degree non-cancellation for real SOHS: a sum `∑ k ∈ s, polyStar σ (g k) * g k` vanishes iff
every summand `g k` vanishes. -/
theorem sum_star_mul_self_eq_zero_iff {ι : Type*} {σ : α → α} (hσ : Function.Involutive σ)
    (s : Finset ι) (g : ι → FreeStarPoly ℝ α) :
    (∑ k ∈ s, polyStar σ (g k) * g k) = 0 ↔ ∀ k ∈ s, g k = 0 := by
  constructor
  · intro hsum k hk
    by_contra hne
    obtain ⟨w, _, hpos⟩ := exists_witness_sum_star_mul_self_pos hσ s g hk hne
    rw [hsum, MonoidAlgebra.coeff_zero] at hpos
    exact (lt_irrefl (0 : ℝ)) hpos
  · intro hz
    exact Finset.sum_eq_zero fun k hk => by simp [hz k hk]

/-- Highest-degree non-cancellation prevents degree drop in SOHS:
every summand `f ∈ fs` in any SOHS representation of `p` automatically has `wordDeg f ≤ d`
whenever `wordDeg p ≤ 2 * d`. -/
theorem wordDeg_le_of_isSOHS {σ : α → α} (hσ : Function.Involutive σ) {fs : List (FreeStarPoly ℝ α)}
    {p : FreeStarPoly ℝ α} (hp : p = (fs.map fun f => polyStar σ f * f).sum) {d : Nat}
    (hdeg : wordDeg p ≤ 2 * d) : ∀ f ∈ fs, wordDeg f ≤ d := by
  by_contra! hbad
  obtain ⟨f₀, hf₀, hdf₀⟩ := hbad
  obtain ⟨k₀, hk₀, hfk₀⟩ := List.mem_iff_getElem.mp hf₀
  let idx : Fin fs.length := ⟨k₀, hk₀⟩
  have hne : fs[idx] ≠ 0 := by
    intro hz
    have hfz : f₀ = 0 := hfk₀ ▸ hz
    rw [hfz, wordDeg_zero] at hdf₀
    omega
  obtain ⟨w, hL, hpos⟩ :=
    exists_witness_sum_star_mul_self_pos hσ Finset.univ (fun k : Fin fs.length => fs[k])
      (Finset.mem_univ idx) hne
  rw [← list_map_sum_eq_fin_sum fs (fun f => polyStar σ f * f), ← hp] at hpos
  have hle : d < w.toList.length := by
    have hk_le : wordDeg fs[idx] ≤ Finset.univ.sup (fun i : Fin fs.length => wordDeg fs[i]) :=
      Finset.le_sup (f := fun i : Fin fs.length => wordDeg fs[i]) (Finset.mem_univ idx)
    have hidx : wordDeg fs[idx] = wordDeg f₀ := congrArg wordDeg hfk₀
    omega
  have hword_gt : wordDeg p < (wordStar σ w * w).toList.length := by
    rw [FreeMonoid.toList_mul, List.length_append, wordStar_length]
    omega
  have hzero : p.coeff (wordStar σ w * w) = 0 := coeff_eq_zero_of_wordDeg_lt hword_gt
  rw [hzero] at hpos
  exact (lt_irrefl (0 : ℝ)) hpos

/-- Every SOHS polynomial `p` with `wordDeg p ≤ 2 * d` is a degree-`d` bounded SOHS. -/
theorem isBoundedSOHS_of_isSOHS {σ : α → α} (hσ : Function.Involutive σ)
    {p : FreeStarPoly ℝ α} {d : Nat} (hp : IsSOHS σ p) (hdeg : wordDeg p ≤ 2 * d) :
    IsBoundedSOHS σ d p :=
  let ⟨fs, hfs⟩ := hp
  ⟨fs, wordDeg_le_of_isSOHS hσ hfs hdeg, hfs⟩

/-- Words of length at most `d` in `FreeMonoid α`. -/
abbrev BoundedWord (α : Type*) (d : Nat) : Type _ :=
  { w : FreeMonoid α // w.toList.length ≤ d }

instance instDecidableEqBoundedWord [DecidableEq α] (d : Nat) :
    DecidableEq (BoundedWord α d) :=
  fun u v => decidable_of_iff (u.1.toList = v.1.toList) (by
    constructor
    · intro h; ext1; exact FreeMonoid.toList.injective h
    · intro h; subst h; rfl)

/-- Injective encoding of `BoundedWord α d` into finite vectors `Fin d → Option α`. -/
lemma boundedWord_toList_getElem_inj (d : Nat) :
    Function.Injective (fun w : BoundedWord α d => fun i : Fin d => w.1.toList[i.1]?) := by
  intro u v huv
  ext1
  apply FreeMonoid.toList.injective
  apply List.ext_getElem?
  intro i
  by_cases hi : i < d
  · exact congrFun huv ⟨i, hi⟩
  · have hu : u.1.toList.length ≤ i := u.2.trans (Nat.le_of_not_lt hi)
    have hv : v.1.toList.length ≤ i := v.2.trans (Nat.le_of_not_lt hi)
    simp [List.getElem?_eq_none hu, List.getElem?_eq_none hv]

noncomputable instance instFintypeBoundedWord [Fintype α] (d : Nat) :
    Fintype (BoundedWord α d) :=
  let _ : Finite (BoundedWord α d) := Finite.of_injective _ (boundedWord_toList_getElem_inj d)
  Fintype.ofFinite (BoundedWord α d)

/-- The identity word `1` viewed in `BoundedWord α d`. -/
def boundedWordOne (d : Nat) : BoundedWord α d :=
  ⟨1, Nat.zero_le d⟩

/-- Gram polynomial `∑ u v, G u v • (u^* * v)` associated to a matrix `G` indexed by `BoundedWord α d`. -/
noncomputable def gramPoly (σ : α → α) {d : Nat} [Fintype α]
    (G : Matrix (BoundedWord α d) (BoundedWord α d) ℝ) : FreeStarPoly ℝ α :=
  ∑ u : BoundedWord α d, ∑ v : BoundedWord α d,
    G u v • (polyStar σ (freeMon u.1) * freeMon v.1)

/-- `gramPoly σ G` has word degree at most `2 * d`. -/
lemma wordDeg_gramPoly_le (σ : α → α) {d : Nat} [Fintype α]
    (G : Matrix (BoundedWord α d) (BoundedWord α d) ℝ) :
    wordDeg (gramPoly σ G) ≤ 2 * d := by
  refine wordDeg_sum_le _ _ _ fun u _ => wordDeg_sum_le _ _ _ fun v _ => ?_
  refine (wordDeg_smul_le _ _).trans ?_
  refine (wordDeg_mul_le _ _).trans ?_
  have h1 : wordDeg (polyStar σ (freeMon u.1 : FreeStarPoly ℝ α)) ≤ d := by
    rw [freeMon, polyStar_single]
    refine (wordDeg_single_le (wordStar σ u.1) (1 : ℝ)).trans ?_
    simpa [wordStar_length] using u.2
  have h2 : wordDeg (freeMon v.1 : FreeStarPoly ℝ α) ≤ d :=
    (wordDeg_single_le v.1 1).trans v.2
  omega

/-- `gramPoly σ` is additive in `G`. -/
lemma gramPoly_add (σ : α → α) {d : Nat} [Fintype α]
    (G H : Matrix (BoundedWord α d) (BoundedWord α d) ℝ) :
    gramPoly σ (G + H) = gramPoly σ G + gramPoly σ H := by
  unfold gramPoly
  simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]

/-- `gramPoly σ` commutes with scalar multiplication. -/
lemma gramPoly_smul (σ : α → α) {d : Nat} [Fintype α] (r : ℝ)
    (G : Matrix (BoundedWord α d) (BoundedWord α d) ℝ) :
    gramPoly σ (r • G) = r • gramPoly σ G := by
  unfold gramPoly
  simp only [Matrix.smul_apply, smul_eq_mul, ← smul_assoc, Finset.smul_sum]

/-- `gramPoly σ 0 = 0`. -/
@[simp]
lemma gramPoly_zero (σ : α → α) {d : Nat} [Fintype α] :
    gramPoly σ (0 : Matrix (BoundedWord α d) (BoundedWord α d) ℝ) = 0 := by
  simp [gramPoly]

/-- Linear map packaging of `gramPoly σ`. -/
noncomputable def gramPolyLM (σ : α → α) (d : Nat) [Fintype α] :
    Matrix (BoundedWord α d) (BoundedWord α d) ℝ →ₗ[ℝ] FreeStarPoly ℝ α where
  toFun := gramPoly σ
  map_add' := gramPoly_add σ
  map_smul' := gramPoly_smul σ

/-- Identity `gramPoly σ (Aᵀ * A) = ∑ k, polyStar σ (g k) * g k`. -/
lemma gramPoly_transpose_mul_self {ι : Type*} [Fintype ι] [Fintype α] (σ : α → α) {d : Nat}
    (A : Matrix ι (BoundedWord α d) ℝ) :
    gramPoly σ (Aᵀ * A) =
      ∑ k : ι, polyStar σ (∑ v : BoundedWord α d, A k v • (freeMon v.1 : FreeStarPoly ℝ α)) *
        (∑ v : BoundedWord α d, A k v • (freeMon v.1 : FreeStarPoly ℝ α)) := by
  have hlhs : ∀ u v : BoundedWord α d,
      (Aᵀ * A) u v • (polyStar σ (freeMon u.1) * (freeMon v.1 : FreeStarPoly ℝ α)) =
        ∑ k : ι, (A k u • polyStar σ (freeMon u.1)) * (A k v • (freeMon v.1 : FreeStarPoly ℝ α)) := by
    intro u v
    rw [Matrix.mul_apply]
    change (∑ k : ι, A k u * A k v) • _ = _
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_mul_smul_comm]
  calc
    gramPoly σ (Aᵀ * A)
        = ∑ u : BoundedWord α d, ∑ v : BoundedWord α d,
            ∑ k : ι, (A k u • polyStar σ (freeMon u.1)) * (A k v • (freeMon v.1 : FreeStarPoly ℝ α)) := by
      unfold gramPoly
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hlhs u v
    _ = ∑ u : BoundedWord α d, ∑ k : ι, ∑ v : BoundedWord α d,
            (A k u • polyStar σ (freeMon u.1)) * (A k v • (freeMon v.1 : FreeStarPoly ℝ α)) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k : ι, ∑ u : BoundedWord α d, ∑ v : BoundedWord α d,
            (A k u • polyStar σ (freeMon u.1)) * (A k v • (freeMon v.1 : FreeStarPoly ℝ α)) :=
      Finset.sum_comm
    _ = ∑ k : ι, polyStar σ (∑ v : BoundedWord α d, A k v • (freeMon v.1 : FreeStarPoly ℝ α)) *
            (∑ v : BoundedWord α d, A k v • (freeMon v.1 : FreeStarPoly ℝ α)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [polyStar_finset_sum]
      simp_rw [polyStar_smul]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.mul_sum]

/-- Support expansion for any free polynomial. -/
private lemma freeStarPoly_eq_sum_support {R : Type*} [CommRing R] (p : FreeStarPoly R α) :
    p = ∑ m ∈ p.coeff.support, p.coeff m • (freeMon m : FreeStarPoly R α) := by
  classical
  ext w; rw [coeff_finset_sum]
  by_cases hw : w ∈ p.coeff.support
  · have hsingle : ∀ m ∈ p.coeff.support, (p.coeff m • (freeMon m : FreeStarPoly R α)).coeff w =
        if m = w then p.coeff w else 0 := fun m _ => by
      by_cases hmw : m = w <;> simp [freeMon, hmw]
    rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq']; simp [hw]
  · rw [Finsupp.notMem_support_iff.mp hw]
    exact (Finset.sum_eq_zero fun m hm => by
      have hne : m ≠ w := fun heq => hw (heq ▸ hm); simp [freeMon, hne]).symm

/-- Coefficient expansion over `BoundedWord α d` for `wordDeg f ≤ d`. -/
private lemma boundedWord_sum_eq_self [Fintype α] {d : Nat} (f : FreeStarPoly ℝ α)
    (hf : wordDeg f ≤ d) :
    (∑ v : BoundedWord α d, f.coeff v.1 • (freeMon v.1 : FreeStarPoly ℝ α)) = f := by
  classical
  ext w; rw [coeff_finset_sum]
  by_cases hw : w.toList.length ≤ d
  · let bw : BoundedWord α d := ⟨w, hw⟩
    have hsingle : ∀ v ∈ (Finset.univ : Finset (BoundedWord α d)),
        (f.coeff v.1 • (freeMon v.1 : FreeStarPoly ℝ α)).coeff w =
          if v = bw then f.coeff w else 0 := fun v _ => by
      by_cases hvb : v = bw
      · subst hvb; simp [bw, freeMon]
      · have hvne : v.1 ≠ w := fun heq => hvb (Subtype.ext heq); simp [freeMon, hvb, hvne]
    rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq']; simp
  · rw [coeff_eq_zero_of_wordDeg_lt (lt_of_le_of_lt hf (Nat.lt_of_not_le hw))]
    exact Finset.sum_eq_zero fun v _ => by
      have hvne : v.1 ≠ w := fun heq => hw (heq ▸ v.2); simp [freeMon, hvne]

/-- Any real PSD matrix `G` factors as `Aᵀ * A` via the spectral theorem. -/
lemma posSemidef_eq_transpose_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {G : Matrix n n ℝ} (hG : G.PosSemidef) : ∃ A : Matrix n n ℝ, G = Aᵀ * A := by
  let U : Matrix n n ℝ := hG.isHermitian.eigenvectorUnitary
  let ev : n → ℝ := hG.isHermitian.eigenvalues
  let S : Matrix n n ℝ := Matrix.diagonal (fun i => Real.sqrt (ev i))
  refine ⟨S * Uᵀ, ?_⟩
  have hspec := hG.isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  have hstarU : (star hG.isHermitian.eigenvectorUnitary : Matrix n n ℝ) = Uᵀ := rfl
  have hdiag : (Matrix.diagonal (RCLike.ofReal ∘ ev) : Matrix n n ℝ) = Matrix.diagonal ev := by
    ext i j; simp [Matrix.diagonal]
  rw [hstarU, hdiag] at hspec
  have hS : Sᵀ = S := by ext i j; by_cases hij : i = j <;> simp [S, Matrix.diagonal, hij, eq_comm]
  have hSS : S * S = Matrix.diagonal ev := by
    ext i j; rw [Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq]; exact Real.mul_self_sqrt (hG.eigenvalues_nonneg i)
    · simp [Matrix.diagonal, hij]
  calc
    G = U * Matrix.diagonal ev * Uᵀ := hspec
    _ = U * (S * S) * Uᵀ := by rw [hSS]
    _ = (U * Sᵀ) * (S * Uᵀ) := by simp only [hS, Matrix.mul_assoc]
    _ = (S * Uᵀ)ᵀ * (S * Uᵀ) := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Every PSD Gram matrix yields a bounded SOHS polynomial `gramPoly σ G`. -/
lemma gramPoly_posSemidef_isBoundedSOHS (σ : α → α) {d : Nat}
    [Fintype α] [DecidableEq α] {G : Matrix (BoundedWord α d) (BoundedWord α d) ℝ}
    (hG : G.PosSemidef) : IsBoundedSOHS σ d (gramPoly σ G) := by
  classical
  obtain ⟨A, hA⟩ := posSemidef_eq_transpose_mul_self hG
  let g : BoundedWord α d → FreeStarPoly ℝ α :=
    fun k => ∑ v : BoundedWord α d, A k v • (freeMon v.1 : FreeStarPoly ℝ α)
  let gs : List (FreeStarPoly ℝ α) := List.ofFn fun i : Fin (Fintype.card (BoundedWord α d)) =>
    g ((Fintype.equivFin (BoundedWord α d)).symm i)
  refine ⟨gs, fun f hf => ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf
    exact wordDeg_sum_le _ _ _ fun v _ => (wordDeg_smul_le _ _).trans ((wordDeg_single_le v.1 1).trans v.2)
  · rw [hA, gramPoly_transpose_mul_self]
    have hfin : (gs.map fun f => polyStar σ f * f).sum =
        ∑ i : Fin (Fintype.card (BoundedWord α d)),
          polyStar σ (g ((Fintype.equivFin (BoundedWord α d)).symm i)) *
            g ((Fintype.equivFin (BoundedWord α d)).symm i) := by
      simp [gs, List.map_ofFn, List.sum_ofFn]
    rw [hfin]
    exact (Equiv.sum_comp (Fintype.equivFin (BoundedWord α d)).symm (fun k => polyStar σ (g k) * g k)).symm

/-- PSD Gram injectivity kernel: if `G.PosSemidef` and `gramPoly σ G = 0`, then `G = 0`. -/
theorem gramPoly_posSemidef_eq_zero_iff {σ : α → α} (hσ : Function.Involutive σ) {d : Nat}
    [Fintype α] {G : Matrix (BoundedWord α d) (BoundedWord α d) ℝ} (hG : G.PosSemidef) :
    gramPoly σ G = 0 ↔ G = 0 := by
  classical
  constructor
  · intro hzero
    obtain ⟨A, hA⟩ := posSemidef_eq_transpose_mul_self hG
    rw [hA, gramPoly_transpose_mul_self] at hzero
    have hg0 : ∀ k : BoundedWord α d,
        (∑ v : BoundedWord α d, A k v • (freeMon v.1 : FreeStarPoly ℝ α)) = 0 :=
      fun k => (sum_star_mul_self_eq_zero_iff hσ Finset.univ _).mp hzero k (Finset.mem_univ k)
    have hA0 : A = 0 := by
      ext k v
      have hcoeff : (∑ u : BoundedWord α d, A k u • (freeMon u.1 : FreeStarPoly ℝ α)).coeff v.1 = 0 := by
        rw [hg0 k]; rfl
      rw [coeff_finset_sum] at hcoeff
      have hsingle : ∀ u ∈ (Finset.univ : Finset (BoundedWord α d)),
          (A k u • (freeMon u.1 : FreeStarPoly ℝ α)).coeff v.1 =
            if u = v then A k v else 0 := fun u _ => by
        by_cases huv : u = v
        · subst huv; simp [freeMon]
        · have huv' : u.1 ≠ v.1 := fun heq => huv (Subtype.ext heq); simp [freeMon, huv, huv']
      rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq'] at hcoeff
      simpa using hcoeff
    rw [hA, hA0, Matrix.mul_zero]
  · intro hG0; rw [hG0, gramPoly_zero]

/-- A polynomial `p` is a degree-`d` bounded SOHS iff it equals `gramPoly σ G` for some PSD matrix `G`. -/
theorem isBoundedSOHS_iff_exists_gramPoly (σ : α → α) {d : Nat}
    [Fintype α] {p : FreeStarPoly ℝ α} :
    IsBoundedSOHS σ d p ↔
      ∃ G : Matrix (BoundedWord α d) (BoundedWord α d) ℝ, G.PosSemidef ∧ gramPoly σ G = p := by
  classical
  constructor
  · rintro ⟨fs, hfs, rfl⟩
    let B : Matrix (Fin fs.length) (BoundedWord α d) ℝ := fun k u => (fs[k]).coeff u.1
    refine ⟨Bᵀ * B, Matrix.posSemidef_conjTranspose_mul_self B, ?_⟩
    rw [gramPoly_transpose_mul_self, list_map_sum_eq_fin_sum fs (fun f => polyStar σ f * f)]
    exact Finset.sum_congr rfl fun k _ => by rw [boundedWord_sum_eq_self fs[k] (hfs fs[k] (List.getElem_mem _))]
  · rintro ⟨G, hG, rfl⟩; exact gramPoly_posSemidef_isBoundedSOHS σ hG

end BoundedSOHS

/-! ## Section 3: Closedness of Bounded SOHS & Helton's ('02) Matrix-Positivity Theorem -/

section Helton2002

variable {α : Type}

/-- Project a free polynomial onto its coefficient vector over words of length `≤ d`. -/
noncomputable def toBoundedVec (d : Nat) : FreeStarPoly ℝ α →ₗ[ℝ] (BoundedWord α d → ℝ) where
  toFun p w := p.coeff w.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- If `wordDeg p ≤ d`, then `toBoundedVec d` uniquely determines `p`. -/
lemma eq_of_toBoundedVec_eq {d : Nat} {p q : FreeStarPoly ℝ α} (hp : wordDeg p ≤ d)
    (hq : wordDeg q ≤ d) (h : toBoundedVec d p = toBoundedVec d q) : p = q := by
  ext w
  by_cases hw : w.toList.length ≤ d
  · exact congrFun h ⟨w, hw⟩
  · rw [coeff_eq_zero_of_wordDeg_lt (lt_of_le_of_lt hp (Nat.lt_of_not_le hw)),
      coeff_eq_zero_of_wordDeg_lt (lt_of_le_of_lt hq (Nat.lt_of_not_le hw))]

/-- Set of unit-trace positive semidefinite matrices indexed by `BoundedWord α d`. -/
def PSDUnitTrace (α : Type) [Fintype α] (d : Nat) :
    Set (Matrix (BoundedWord α d) (BoundedWord α d) ℝ) :=
  { G | G.PosSemidef ∧ G.trace = 1 }

/-- `PSDUnitTrace α d` is convex. -/
lemma convex_PSDUnitTrace [Fintype α] (d : Nat) : Convex ℝ (PSDUnitTrace α d) := by
  rintro G₁ ⟨hG₁, ht₁⟩ G₂ ⟨hG₂, ht₂⟩ a b ha hb hab
  refine ⟨(hG₁.smul ha).add (hG₂.smul hb), ?_⟩
  simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, ht₁, ht₂, mul_one]
  exact hab

/-- Basis bilinear contraction `(e_u)ᵀ (G e_v) = G u v`. -/
lemma single_dotProduct_mulVec_single {n : Type*} [Fintype n] [DecidableEq n]
    (G : Matrix n n ℝ) (u v : n) :
    star (Pi.single u (1 : ℝ)) ⬝ᵥ (G *ᵥ Pi.single v (1 : ℝ)) = G u v := by
  simp [dotProduct, Matrix.mulVec, Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ]

/-- Diagonal and off-diagonal entries of a unit-trace real PSD matrix lie in `[-1, 1]`. -/
lemma psd_entry_bounds {n : Type*} [Fintype n] [DecidableEq n]
    {G : Matrix n n ℝ} (hG : G.PosSemidef) (hGt : G.trace = 1) (u v : n) :
    G u v ∈ Set.Icc (-1 : ℝ) 1 := by
  have hdiag : ∀ i : n, 0 ≤ G i i := fun i => by
    have h := hG.dotProduct_mulVec_nonneg (Pi.single i 1)
    rwa [single_dotProduct_mulVec_single] at h
  have hdiag_le : ∀ i : n, G i i ≤ 1 := fun i => by
    have hsum : G i i ≤ ∑ j : n, G j j := Finset.single_le_sum (fun j _ => hdiag j) (Finset.mem_univ i)
    have htr : ∑ j : n, G j j = 1 := hGt
    linarith
  have hsym : G v u = G u v := (hG.isHermitian.apply v u).symm
  have hplus := hG.dotProduct_mulVec_nonneg (Pi.single u 1 + Pi.single v 1)
  have hminus := hG.dotProduct_mulVec_nonneg (Pi.single u 1 - Pi.single v 1)
  have hexpand_plus : star (Pi.single u (1 : ℝ) + Pi.single v 1) ⬝ᵥ
      (G *ᵥ (Pi.single u 1 + Pi.single v 1)) = G u u + G v v + 2 * G u v := by
    simp only [star_add, dotProduct_add, add_dotProduct, Matrix.mulVec_add,
      single_dotProduct_mulVec_single, hsym]
    ring
  have hexpand_minus : star (Pi.single u (1 : ℝ) - Pi.single v 1) ⬝ᵥ
      (G *ᵥ (Pi.single u 1 - Pi.single v 1)) = G u u + G v v - 2 * G u v := by
    simp only [star_sub, dotProduct_sub, sub_dotProduct, Matrix.mulVec_sub,
      single_dotProduct_mulVec_single, hsym]
    ring
  rw [hexpand_plus] at hplus
  rw [hexpand_minus] at hminus
  have hu := hdiag_le u
  have hv := hdiag_le v
  exact ⟨by linarith, by linarith⟩

/-- `PSDUnitTrace α d` is compact in the matrix entrywise topology. -/
lemma isCompact_PSDUnitTrace [Fintype α] [DecidableEq α] (d : Nat) : IsCompact (PSDUnitTrace α d) := by
  let box : Set (Matrix (BoundedWord α d) (BoundedWord α d) ℝ) :=
    Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc (-1 : ℝ) 1
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : PSDUnitTrace α d ⊆ box := fun G ⟨hG, hGt⟩ u _ v _ => psd_entry_bounds hG hGt u v
  have hclosed_sym : IsClosed { G : Matrix (BoundedWord α d) (BoundedWord α d) ℝ |
      ∀ u v, G v u = G u v } := by
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun u => isClosed_iInter fun v =>
      isClosed_eq ((continuous_apply u).comp (continuous_apply v))
        ((continuous_apply v).comp (continuous_apply u))
  have hclosed_quad : IsClosed { G : Matrix (BoundedWord α d) (BoundedWord α d) ℝ |
      ∀ x : BoundedWord α d → ℝ, 0 ≤ star x ⬝ᵥ (G *ᵥ x) } := by
    simp_rw [Set.ofPred_forall]
    refine isClosed_iInter fun x => isClosed_le continuous_const ?_
    simp only [star_trivial, dotProduct, Matrix.mulVec]
    refine continuous_finsetSum _ fun u _ =>
      continuous_const.mul (continuous_finsetSum _ fun v _ =>
        Continuous.mul ((continuous_apply v).comp (continuous_apply u)) continuous_const)
  have hclosed_tr : IsClosed { G : Matrix (BoundedWord α d) (BoundedWord α d) ℝ | G.trace = 1 } :=
    isClosed_eq (continuous_finsetSum _ fun u _ => (continuous_apply u).comp (continuous_apply u))
      continuous_const
  have hpsd_eq : PSDUnitTrace α d =
      { G | ∀ u v, G v u = G u v } ∩
      { G | ∀ x : BoundedWord α d → ℝ, 0 ≤ star x ⬝ᵥ (G *ᵥ x) } ∩
      { G | G.trace = 1 } := by
    ext G
    simp only [PSDUnitTrace, Set.mem_inter_iff, Set.mem_ofPred_eq, Matrix.posSemidef_iff_dotProduct_mulVec]
    constructor
    · rintro ⟨⟨hh, hq⟩, htr⟩
      exact ⟨⟨fun u v => (hh.apply v u).symm, hq⟩, htr⟩
    · rintro ⟨⟨hsym, hq⟩, htr⟩
      exact ⟨⟨by ext u v; simpa using hsym u v, hq⟩, htr⟩
  rw [hpsd_eq] at hsub ⊢
  exact hbox.of_isClosed_subset ((hclosed_sym.inter hclosed_quad).inter hclosed_tr) hsub

/-- Continuous projection of `gramPoly σ G` into `BoundedWord α (2 * d) → ℝ`. -/
noncomputable def gramVec [Fintype α] (σ : α → α) (d : Nat) :
    Matrix (BoundedWord α d) (BoundedWord α d) ℝ → BoundedWord α (2 * d) → ℝ :=
  fun G => toBoundedVec (2 * d) (gramPoly σ G)

/-- `gramVec σ d` is continuous. -/
lemma continuous_gramVec [Fintype α] (σ : α → α) (d : Nat) : Continuous (gramVec σ d) := by
  refine continuous_pi fun w => ?_
  change Continuous fun G : Matrix (BoundedWord α d) (BoundedWord α d) ℝ =>
    (gramPoly σ G).coeff w.1
  have heq : (fun G : Matrix (BoundedWord α d) (BoundedWord α d) ℝ =>
      (gramPoly σ G).coeff w.1) =
      fun G => ∑ u : BoundedWord α d, ∑ v : BoundedWord α d,
        G u v * (polyStar σ (freeMon u.1) * (freeMon v.1 : FreeStarPoly ℝ α)).coeff w.1 := by
    ext G
    unfold gramPoly
    rw [coeff_finset_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [coeff_finset_sum]
    refine Finset.sum_congr rfl fun v _ => rfl
  rw [heq]
  exact continuous_finsetSum _ fun u _ => continuous_finsetSum _ fun v _ =>
    Continuous.mul ((continuous_apply v).comp (continuous_apply u)) continuous_const

/-- `vecUnitSOHS σ d` is the compact convex base `gramVec '' PSDUnitTrace α d` not containing `0`. -/
noncomputable def vecUnitSOHS [Fintype α] (σ : α → α) (d : Nat) : Set (BoundedWord α (2 * d) → ℝ) :=
  gramVec σ d '' PSDUnitTrace α d

/-- `vecUnitSOHS σ d` is compact. -/
lemma isCompact_vecUnitSOHS [Fintype α] [DecidableEq α] (σ : α → α) (d : Nat) :
    IsCompact (vecUnitSOHS σ d) :=
  (isCompact_PSDUnitTrace d).image (continuous_gramVec σ d)

/-- `vecUnitSOHS σ d` is convex. -/
lemma convex_vecUnitSOHS [Fintype α] (σ : α → α) (d : Nat) : Convex ℝ (vecUnitSOHS σ d) := by
  let L : Matrix (BoundedWord α d) (BoundedWord α d) ℝ →ₗ[ℝ] (BoundedWord α (2 * d) → ℝ) :=
    (toBoundedVec (2 * d)).comp (gramPolyLM σ d)
  exact (convex_PSDUnitTrace d).linear_image L

/-- `0 ∉ vecUnitSOHS σ d` by `gramPoly_posSemidef_eq_zero_iff`. -/
lemma zero_notMem_vecUnitSOHS [Fintype α] {σ : α → α} (hσ : Function.Involutive σ) (d : Nat) :
    (0 : BoundedWord α (2 * d) → ℝ) ∉ vecUnitSOHS σ d := by
  rintro ⟨G, ⟨hG, hGt⟩, hzero⟩
  have hpoly0 : gramPoly σ G = 0 :=
    eq_of_toBoundedVec_eq (wordDeg_gramPoly_le σ G) (by simp) hzero
  have hG0 : G = 0 := (gramPoly_posSemidef_eq_zero_iff hσ hG).mp hpoly0
  simp [hG0] at hGt

/-- Finite-dimensional cone of bounded SOHS coefficient vectors `toBoundedVec (2 * d) (gramPoly σ G)`. -/
noncomputable def vecBoundedSOHS [Fintype α] (σ : α → α) (d : Nat) :
    Set (BoundedWord α (2 * d) → ℝ) :=
  { v | ∃ G : Matrix (BoundedWord α d) (BoundedWord α d) ℝ, G.PosSemidef ∧ gramVec σ d G = v }

/-- `vecBoundedSOHS σ d` is convex. -/
lemma convex_vecBoundedSOHS [Fintype α] (σ : α → α) (d : Nat) : Convex ℝ (vecBoundedSOHS σ d) := by
  rintro v₁ ⟨G₁, hG₁, rfl⟩ v₂ ⟨G₂, hG₂, rfl⟩ a b ha hb _
  refine ⟨a • G₁ + b • G₂, (hG₁.smul ha).add (hG₂.smul hb), ?_⟩
  simp [gramVec, gramPoly_add, gramPoly_smul, map_add, map_smul]

/-- `vecBoundedSOHS σ d` is closed in the finite-dimensional normed space `BoundedWord α (2 * d) → ℝ`. -/
theorem isClosed_vecBoundedSOHS [Fintype α] [DecidableEq α] {σ : α → α} (hσ : Function.Involutive σ)
    (d : Nat) : IsClosed (vecBoundedSOHS σ d) := by
  classical
  refine IsSeqClosed.isClosed fun seq w hseq hlim => ?_
  by_cases hw0 : w = 0
  · subst hw0
    exact ⟨0, Matrix.PosSemidef.zero, by simp [gramVec]⟩
  · choose G hG_psd hG_eq using hseq
    have hevent_ne : ∀ᶠ n in Filter.atTop, seq n ≠ 0 := hlim.eventually_ne hw0
    have htr_pos : ∀ᶠ n in Filter.atTop, 0 < (G n).trace := by
      filter_upwards [hevent_ne] with n hn
      have hnonneg : 0 ≤ (G n).trace := Finset.sum_nonneg fun u _ => by
        have h := (hG_psd n).dotProduct_mulVec_nonneg (Pi.single u 1)
        rwa [single_dotProduct_mulVec_single] at h
      refine lt_of_le_of_ne hnonneg ?_
      intro htr0
      have hG0 : G n = 0 := ((hG_psd n).trace_eq_zero_iff).mp htr0.symm
      apply hn
      rw [← hG_eq n, hG0]
      simp [gramVec]
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp htr_pos
    let G' : ℕ → Matrix (BoundedWord α d) (BoundedWord α d) ℝ := fun m => G (N + m)
    let t : ℕ → ℝ := fun m => (G' m).trace
    have ht_pos : ∀ m, 0 < t m := fun m => hN (N + m) (Nat.le_add_right N m)
    let H : ℕ → Matrix (BoundedWord α d) (BoundedWord α d) ℝ := fun m => (t m)⁻¹ • G' m
    let u : ℕ → BoundedWord α (2 * d) → ℝ := fun m => gramVec σ d (H m)
    have hu_mem : ∀ m, u m ∈ vecUnitSOHS σ d := fun m => by
      refine ⟨H m, ⟨((hG_psd (N + m)).smul (inv_nonneg.mpr (ht_pos m).le)), ?_⟩, rfl⟩
      rw [Matrix.trace_smul, smul_eq_mul]
      exact inv_mul_cancel₀ (ht_pos m).ne'
    obtain ⟨z, hz_mem, φ, hφ_mono, hu_lim⟩ := (isCompact_vecUnitSOHS σ d).tendsto_subseq hu_mem
    have hz_ne : z ≠ 0 := fun hz0 => zero_notMem_vecUnitSOHS hσ d (hz0 ▸ hz_mem)
    obtain ⟨w₀, hzw₀_fn⟩ := Function.ne_iff.mp hz_ne
    have hzw₀ : z w₀ ≠ 0 := hzw₀_fn
    have hseq_sub : Filter.Tendsto (fun m => seq (N + φ m)) Filter.atTop (nhds w) :=
      hlim.comp ((Filter.tendsto_add_atTop_nat N).comp hφ_mono.tendsto_atTop
        |>.congr fun m => add_comm (φ m) N)
    have hseq_coord : Filter.Tendsto (fun m => seq (N + φ m) w₀) Filter.atTop (nhds (w w₀)) :=
      (continuous_apply w₀).continuousAt.tendsto.comp hseq_sub
    have hu_coord : Filter.Tendsto (fun m => u (φ m) w₀) Filter.atTop (nhds (z w₀)) :=
      (continuous_apply w₀).continuousAt.tendsto.comp hu_lim
    have ht_eq : ∀ m, seq (N + φ m) w₀ / u (φ m) w₀ =
        if u (φ m) w₀ = 0 then 0 else t (φ m) := fun m => by
      have hmul : seq (N + φ m) = t (φ m) • u (φ m) := by
        calc
          seq (N + φ m) = gramVec σ d (G' (φ m)) := (hG_eq (N + φ m)).symm
          _ = gramVec σ d (t (φ m) • H (φ m)) := by
            rw [smul_smul, mul_inv_cancel₀ (ht_pos (φ m)).ne', one_smul]
          _ = t (φ m) • u (φ m) := by simp [u, gramVec, gramPoly_smul, map_smul]
      by_cases hzu : u (φ m) w₀ = 0
      · simp [hmul, hzu]
      · simp only [hmul, Pi.smul_apply, smul_eq_mul, hzu, ↓reduceIte]
        exact mul_div_cancel_right₀ _ hzu
    have ht_tendsto : Filter.Tendsto (fun m => t (φ m)) Filter.atTop (nhds (w w₀ / z w₀)) := by
      have hdiv : Filter.Tendsto (fun m => seq (N + φ m) w₀ / u (φ m) w₀) Filter.atTop
          (nhds (w w₀ / z w₀)) := hseq_coord.div hu_coord hzw₀
      refine hdiv.congr' ?_
      filter_upwards [hu_coord.eventually_ne hzw₀] with m hm
      rw [ht_eq m]
      simp [hm]
    have ht_nonneg : 0 ≤ w w₀ / z w₀ :=
      ge_of_tendsto ht_tendsto (Filter.Eventually.of_forall fun m => (ht_pos (φ m)).le)
    have hprod_tendsto : Filter.Tendsto (fun m => t (φ m) • u (φ m)) Filter.atTop
        (nhds ((w w₀ / z w₀) • z)) := ht_tendsto.smul hu_lim
    have hprod_eq : ∀ m, t (φ m) • u (φ m) = seq (N + φ m) := fun m => by
      calc
        t (φ m) • u (φ m) = gramVec σ d (t (φ m) • H (φ m)) := by
          simp [u, gramVec, gramPoly_smul, map_smul]
        _ = gramVec σ d (G' (φ m)) := by
          rw [smul_smul, mul_inv_cancel₀ (ht_pos (φ m)).ne', one_smul]
        _ = seq (N + φ m) := hG_eq (N + φ m)
    have hw_eq : w = (w w₀ / z w₀) • z :=
      tendsto_nhds_unique hseq_sub (hprod_tendsto.congr fun m => hprod_eq m)
    obtain ⟨H₀, ⟨hH₀_psd, _⟩, hH₀_eq⟩ := hz_mem
    refine ⟨(w w₀ / z w₀) • H₀, hH₀_psd.smul ht_nonneg, ?_⟩
    rw [gramVec, gramPoly_smul, map_smul]
    change (w w₀ / z w₀) • gramVec σ d H₀ = w
    rw [hH₀_eq]
    exact hw_eq.symm

/-- Spectral square-root factorization of a positive-definite real matrix `M` as `Rᵀ * R` with
explicit two-sided inverse `Rinv`. Extracted as a standalone lemma so downstream GNS steps keep
`R` and `Rinv` abstract during unification. -/
lemma posDef_factor_transpose_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.PosDef) :
    ∃ R Rinv : Matrix n n ℝ, R * Rinv = 1 ∧ Rinv * R = 1 ∧ Rᵀ * R = M := by
  let U : Matrix n n ℝ := hM.isHermitian.eigenvectorUnitary
  let ev : n → ℝ := hM.isHermitian.eigenvalues
  let S : Matrix n n ℝ := Matrix.diagonal (fun i => Real.sqrt (ev i))
  let Sinv : Matrix n n ℝ := Matrix.diagonal (fun i => (Real.sqrt (ev i))⁻¹)
  have hev_pos : ∀ i : n, 0 < ev i := fun i => hM.eigenvalues_pos i
  have hS_sym : Sᵀ = S := by ext i j; by_cases hij : i = j <;> simp [S, Matrix.diagonal, hij, eq_comm]
  have hSSinv : S * Sinv = 1 := by
    ext i j; rw [Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij; simp [mul_inv_cancel₀ (Real.sqrt_pos.mpr (hev_pos i)).ne']
    · simp [hij]
  have hSinvS : Sinv * S = 1 := by
    ext i j; rw [Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij; simp [inv_mul_cancel₀ (Real.sqrt_pos.mpr (hev_pos i)).ne']
    · simp [hij]
  have hUU_t : U * Uᵀ = 1 := (Matrix.mem_unitaryGroup_iff).mp hM.isHermitian.eigenvectorUnitary.prop
  have hU_tU : Uᵀ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hM.isHermitian.eigenvectorUnitary.prop
  refine ⟨S * Uᵀ, U * Sinv, ?_, ?_, ?_⟩
  · calc
      (S * Uᵀ) * (U * Sinv) = S * (Uᵀ * U) * Sinv := by simp only [Matrix.mul_assoc]
      _ = S * Sinv := by rw [hU_tU, Matrix.mul_one]
      _ = 1 := hSSinv
  · calc
      (U * Sinv) * (S * Uᵀ) = U * (Sinv * S) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * Uᵀ := by rw [hSinvS, Matrix.mul_one]
      _ = 1 := hUU_t
  · have hspec := hM.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    have hstarU : (star hM.isHermitian.eigenvectorUnitary : Matrix n n ℝ) = Uᵀ := rfl
    have hdiag : (Matrix.diagonal (RCLike.ofReal ∘ ev) : Matrix n n ℝ) = Matrix.diagonal ev := by
      ext i j; simp [Matrix.diagonal]
    have hSS : S * S = Matrix.diagonal ev := by
      ext i j; rw [Matrix.diagonal_mul_diagonal]
      by_cases hij : i = j
      · subst hij; simp [Real.mul_self_sqrt (hev_pos i).le]
      · simp [Matrix.diagonal, hij]
    rw [hstarU, hdiag] at hspec
    calc
      (S * Uᵀ)ᵀ * (S * Uᵀ) = U * (S * S) * Uᵀ := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hS_sym, Matrix.mul_assoc]
      _ = U * Matrix.diagonal ev * Uᵀ := by rw [hSS]
      _ = M := hspec.symm

/-- Helper: propagating the GNS shift property to all words of length `≤ d` (kept separate with
abstract `X` and `R` parameters so `whnf` never unfolds `Rinv` or `K`). -/
private lemma helton02_gns_eval_le_d [Fintype α] [DecidableEq α] {d : Nat}
    (X : α → Matrix (BoundedWord α d) (BoundedWord α d) ℝ)
    (R : Matrix (BoundedWord α d) (BoundedWord α d) ℝ)
    (hshift : ∀ (a : α) (ws : FreeMonoid α)
        (hws : (FreeMonoid.of a * ws).toList.length ≤ d) (hws' : ws.toList.length ≤ d),
        X a *ᵥ (R *ᵥ Pi.single ⟨ws, hws'⟩ (1 : ℝ)) =
          R *ᵥ Pi.single ⟨FreeMonoid.of a * ws, hws⟩ (1 : ℝ))
    {w : FreeMonoid α} (hw : w.toList.length ≤ d) :
    evalMat X (freeMon w) *ᵥ (R *ᵥ Pi.single (boundedWordOne d) (1 : ℝ)) =
      R *ᵥ Pi.single ⟨w, hw⟩ (1 : ℝ) := by
  induction w using FreeMonoid.recOn with
  | one =>
    simp [evalMat, freeMon_one, boundedWordOne]
  | of_mul a ws ih =>
    have hws' : ws.toList.length ≤ d := by
      have hlen : (FreeMonoid.of a * ws).toList.length = ws.toList.length + 1 := by
        simp [FreeMonoid.toList_mul]
      omega
    rw [freeMon_mul, freeMon_of, evalMat, map_mul, ← Matrix.mulVec_mulVec]
    change evalAlg X (freeX a : FreeStarPoly ℝ α) *ᵥ
      (evalMat X (freeMon ws) *ᵥ (R *ᵥ Pi.single (boundedWordOne d) (1 : ℝ))) = _
    rw [evalAlg_freeX X a, ih hws']
    exact hshift a ws hw hws'

/-- Helper: GNS quadratic form on monomials of length `≤ 2 * d` reproduces `Φ` (kept separate with
abstract `X`, `R`, `M`, `Φ` parameters so `whnf` stays fast). -/
private lemma helton02_gns_eval_le_2d [Fintype α] [DecidableEq α] {σ : α → α}
    (hσ : Function.Involutive σ) {d : Nat} (Φ : FreeStarPoly ℝ α →ₗ[ℝ] ℝ)
    (M : Matrix (BoundedWord α d) (BoundedWord α d) ℝ)
    (X : α → Matrix (BoundedWord α d) (BoundedWord α d) ℝ)
    (R : Matrix (BoundedWord α d) (BoundedWord α d) ℝ)
    (hX_star : IsStarTuple σ X) (hRtR : Rᵀ * R = M)
    (hM_eq : ∀ u v : BoundedWord α d, M u v = Φ (polyStar σ (freeMon u.1) * freeMon v.1))
    (heval_d : ∀ {w : FreeMonoid α} (hw : w.toList.length ≤ d),
        evalMat X (freeMon w) *ᵥ (R *ᵥ Pi.single (boundedWordOne d) (1 : ℝ)) =
          R *ᵥ Pi.single ⟨w, hw⟩ (1 : ℝ))
    (m : FreeMonoid α) (hm : m.toList.length ≤ 2 * d) :
    star (R *ᵥ Pi.single (boundedWordOne d) (1 : ℝ)) ⬝ᵥ
        (evalMat X (freeMon m) *ᵥ (R *ᵥ Pi.single (boundedWordOne d) (1 : ℝ))) =
      Φ (freeMon m) := by
  let v0 := R *ᵥ Pi.single (boundedWordOne d) (1 : ℝ)
  let m₁ : FreeMonoid α := FreeMonoid.ofList (m.toList.take d)
  let m₂ : FreeMonoid α := FreeMonoid.ofList (m.toList.drop d)
  have hm1_len : m₁.toList.length ≤ d := by simp [m₁, List.length_take]
  have hm2_len : m₂.toList.length ≤ d := by
    simp only [m₂, FreeMonoid.toList_ofList, List.length_drop]
    omega
  have hm_eq : m = m₁ * m₂ := by
    apply FreeMonoid.toList.injective
    simp [m₁, m₂, FreeMonoid.toList_mul, List.take_append_drop]
  have hsm1_len : (wordStar σ m₁).toList.length ≤ d := by
    simpa [wordStar_length] using hm1_len
  rw [hm_eq, freeMon_mul]
  have hsplit : evalMat X (freeMon m₁ * freeMon m₂) *ᵥ v0 =
      evalMat X (freeMon m₁) *ᵥ (evalMat X (freeMon m₂) *ᵥ v0) := by
    simp only [evalMat, map_mul, Matrix.mulVec_mulVec]
  rw [hsplit, heval_d hm2_len, star_trivial, Matrix.dotProduct_mulVec]
  have hvecMul : v0 ᵥ* evalMat X (freeMon m₁) = (evalMat X (freeMon m₁))ᵀ *ᵥ v0 :=
    (Matrix.mulVec_transpose (evalMat X (freeMon m₁)) v0).symm
  rw [hvecMul, ← evalMat_polyStar hX_star]
  have hpoly_mon : polyStar σ (freeMon m₁ : FreeStarPoly ℝ α) = freeMon (wordStar σ m₁) := by
    simp [freeMon, polyStar_single]
  rw [hpoly_mon, heval_d hsm1_len]
  calc
    (R *ᵥ Pi.single ⟨wordStar σ m₁, hsm1_len⟩ (1 : ℝ)) ⬝ᵥ
        (R *ᵥ Pi.single ⟨m₂, hm2_len⟩ (1 : ℝ))
        = (Pi.single ⟨wordStar σ m₁, hsm1_len⟩ (1 : ℝ)) ᵥ* (Rᵀ * R) ⬝ᵥ
            Pi.single ⟨m₂, hm2_len⟩ (1 : ℝ) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec]
    _ = (Pi.single ⟨wordStar σ m₁, hsm1_len⟩ (1 : ℝ)) ⬝ᵥ
            ((Rᵀ * R) *ᵥ Pi.single ⟨m₂, hm2_len⟩ (1 : ℝ)) :=
      (Matrix.dotProduct_mulVec _ (Rᵀ * R) _).symm
    _ = M ⟨wordStar σ m₁, hsm1_len⟩ ⟨m₂, hm2_len⟩ := by
      rw [hRtR]
      simp
    _ = Φ (freeMon m₁ * freeMon m₂) := by
      rw [hM_eq, ← hpoly_mon, polyStar_invol hσ]

/-- Finite-dimensional GNS counterexample from any strictly positive symmetric functional `Φ`:
builds a `BoundedWord α d × BoundedWord α d` `*-`compatible matrix tuple `X` realizing
`vᵀ (evalMat X p) v = Φ p < 0`. -/
lemma helton02_gns_counterexample [Fintype α] [DecidableEq α] {σ : α → α}
    (hσ : Function.Involutive σ) {d : Nat} {p : FreeStarPoly ℝ α} (hdeg : wordDeg p ≤ 2 * d)
    (Φ : FreeStarPoly ℝ α →ₗ[ℝ] ℝ) (hΦ_sym : ∀ q, Φ (polyStar σ q) = Φ q) (hΦ_p : Φ p < 0)
    (hΦ_pos : ∀ g : FreeStarPoly ℝ α, wordDeg g ≤ d → g ≠ 0 → 0 < Φ (polyStar σ g * g)) :
    ∃ X : α → Matrix (BoundedWord α d) (BoundedWord α d) ℝ,
      IsStarTuple σ X ∧ ¬ (evalMat X p).PosSemidef := by
  let M : Matrix (BoundedWord α d) (BoundedWord α d) ℝ :=
    fun u v => Φ (polyStar σ (freeMon u.1) * freeMon v.1)
  have hM_herm : M.IsHermitian := by
    ext u v
    change star (M v u) = M u v
    dsimp only [M]
    rw [star_trivial, ← hΦ_sym, polyStar_mul, polyStar_invol hσ]
  have hM_posdef : M.PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hM_herm, fun c hc => ?_⟩
    let g : FreeStarPoly ℝ α := ∑ u : BoundedWord α d, c u • (freeMon u.1 : FreeStarPoly ℝ α)
    have hg_deg : wordDeg g ≤ d := wordDeg_sum_le _ _ _ fun u _ =>
      (wordDeg_smul_le _ _).trans ((wordDeg_single_le u.1 1).trans u.2)
    have hg_ne : g ≠ 0 := by
      intro hg0
      apply hc
      ext u
      have hcoeff : g.coeff u.1 = 0 := by rw [hg0]; rfl
      rw [coeff_finset_sum] at hcoeff
      have hsingle : ∀ v ∈ (Finset.univ : Finset (BoundedWord α d)),
          (c v • (freeMon v.1 : FreeStarPoly ℝ α)).coeff u.1 =
            if v = u then c u else 0 := fun v _ => by
        by_cases hvu : v = u
        · subst hvu; simp [freeMon]
        · have hvne : v.1 ≠ u.1 := fun heq => hvu (Subtype.ext heq)
          simp [freeMon, hvu, hvne]
      rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq'] at hcoeff
      simpa using hcoeff
    have hquad : star c ⬝ᵥ (M *ᵥ c) = Φ (polyStar σ g * g) := by
      simp only [star_trivial, dotProduct, Matrix.mulVec]
      dsimp [M, g]
      rw [polyStar_finset_sum]
      simp_rw [polyStar_smul, Finset.sum_mul, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      rw [smul_mul_smul_comm, map_smul, smul_eq_mul]
      ring
    rw [hquad]
    exact hΦ_pos g hg_deg hg_ne
  obtain ⟨R, Rinv, hRRinv, hRinvR, hRtR⟩ := posDef_factor_transpose_mul_self hM_posdef
  have hRt_mul_Rinvt : Rᵀ * Rinvᵀ = 1 := by
    calc
      Rᵀ * Rinvᵀ = (Rinv * R)ᵀ := (Matrix.transpose_mul Rinv R).symm
      _ = 1ᵀ := by rw [hRinvR]
      _ = 1 := Matrix.transpose_one
  have hRinvt_mul_Rt : Rinvᵀ * Rᵀ = 1 := by
    calc
      Rinvᵀ * Rᵀ = (R * Rinv)ᵀ := (Matrix.transpose_mul R Rinv).symm
      _ = 1ᵀ := by rw [hRRinv]
      _ = 1 := Matrix.transpose_one
  let K : α → Matrix (BoundedWord α d) (BoundedWord α d) ℝ :=
    fun a u v => Φ (polyStar σ (freeMon u.1) * freeX a * freeMon v.1)
  let X : α → Matrix (BoundedWord α d) (BoundedWord α d) ℝ := fun a => Rinvᵀ * K a * Rinv
  have hX_star : IsStarTuple σ X := by
    intro a
    have hK_sym : K (σ a) = (K a)ᵀ := by
      ext v u
      change K (σ a) v u = K a u v
      dsimp only [K]
      rw [← hΦ_sym, polyStar_mul, polyStar_mul, polyStar_invol hσ, polyStar_freeX, hσ a, mul_assoc]
    calc
      X (σ a) = Rinvᵀ * (K a)ᵀ * Rinv := by rw [← hK_sym]
      _ = (Rinvᵀ * K a * Rinv)ᵀ := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = (X a)ᵀ := rfl
  have hshift_single : ∀ (a : α) (ws : FreeMonoid α)
      (hws : (FreeMonoid.of a * ws).toList.length ≤ d) (hws' : ws.toList.length ≤ d),
      X a *ᵥ (R *ᵥ Pi.single ⟨ws, hws'⟩ (1 : ℝ)) =
        R *ᵥ Pi.single ⟨FreeMonoid.of a * ws, hws⟩ (1 : ℝ) := by
    intro a ws hws hws'
    have hinj : ∀ x y : BoundedWord α d → ℝ, Rᵀ *ᵥ x = Rᵀ *ᵥ y → x = y := fun x y hxy => by
      have h := congrArg (fun v => Rinvᵀ *ᵥ v) hxy
      simpa [Matrix.mulVec_mulVec, hRinvt_mul_Rt] using h
    apply hinj
    have hmat_X : Rᵀ * X a * R = K a := by
      dsimp only [X]
      calc
        Rᵀ * (Rinvᵀ * K a * Rinv) * R
            = (Rᵀ * Rinvᵀ) * K a * (Rinv * R) := by simp only [Matrix.mul_assoc]
        _ = K a := by rw [hRt_mul_Rinvt, Matrix.one_mul, hRinvR, Matrix.mul_one]
    have hlhs : Rᵀ *ᵥ (X a *ᵥ (R *ᵥ Pi.single ⟨ws, hws'⟩ (1 : ℝ))) =
        K a *ᵥ Pi.single ⟨ws, hws'⟩ (1 : ℝ) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hmat_X]
    have hrhs : Rᵀ *ᵥ (R *ᵥ Pi.single ⟨FreeMonoid.of a * ws, hws⟩ (1 : ℝ)) =
        M *ᵥ Pi.single ⟨FreeMonoid.of a * ws, hws⟩ (1 : ℝ) := by
      rw [Matrix.mulVec_mulVec, hRtR]
    rw [hlhs, hrhs]
    ext u
    have hmul_single : ∀ (A : Matrix (BoundedWord α d) (BoundedWord α d) ℝ) (k : BoundedWord α d),
        (A *ᵥ Pi.single k (1 : ℝ)) u = A u k := by
      intro A k
      simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq']
      simp
    rw [hmul_single (K a) ⟨ws, hws'⟩, hmul_single M ⟨FreeMonoid.of a * ws, hws⟩]
    dsimp only [K, M]
    rw [freeMon_mul, freeMon_of, mul_assoc]
  have heval_le_d : ∀ {w : FreeMonoid α} (hw : w.toList.length ≤ d),
      evalMat X (freeMon w) *ᵥ (R *ᵥ Pi.single (boundedWordOne d) (1 : ℝ)) =
        R *ᵥ Pi.single ⟨w, hw⟩ (1 : ℝ) :=
    fun {w} hw => helton02_gns_eval_le_d X R hshift_single hw
  have heval_le_2d : ∀ (m : FreeMonoid α), m.toList.length ≤ 2 * d →
      star (R *ᵥ Pi.single (boundedWordOne d) (1 : ℝ)) ⬝ᵥ
          (evalMat X (freeMon m) *ᵥ (R *ᵥ Pi.single (boundedWordOne d) (1 : ℝ))) =
        Φ (freeMon m) :=
    helton02_gns_eval_le_2d hσ Φ M X R hX_star hRtR (fun _ _ => rfl) heval_le_d
  have hp_quad :
      star (R *ᵥ Pi.single (boundedWordOne d) (1 : ℝ)) ⬝ᵥ
          (evalMat X p *ᵥ (R *ᵥ Pi.single (boundedWordOne d) (1 : ℝ))) = Φ p := by
    have hp_sum := freeStarPoly_eq_sum_support p
    conv_lhs => rw [hp_sum]
    conv_rhs => rw [hp_sum]
    simp only [evalMat, map_sum, map_smul, Matrix.sum_mulVec, dotProduct_sum, smul_eq_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]; congr 1
    exact heval_le_2d m ((Finset.le_sup (f := fun t : FreeMonoid α => t.toList.length) hm).trans hdeg)
  refine ⟨X, hX_star, fun hpsd => ?_⟩
  have hpsd_p := hpsd.dotProduct_mulVec_nonneg (R *ᵥ Pi.single (boundedWordOne d) (1 : ℝ))
  rw [hp_quad] at hpsd_p; linarith

/-- **Helton's ('02) Matrix-Positivity Theorem (Bounded-Dimension Half)**:
if a symmetric free polynomial `p` of word degree `≤ 2 * d` fails to be a degree-`d` bounded SOHS,
there exists an explicit `*-`compatible matrix tuple `X` of size `BoundedWord α d × BoundedWord α d`
on which `evalMat X p` is NOT positive semidefinite (**zero Motzkin gap**). -/
theorem helton02_of_boundedWord_pos [Fintype α] [DecidableEq α] {σ : α → α}
    (hσ : Function.Involutive σ) {d : Nat} {p : FreeStarPoly ℝ α} (hp_sym : IsSymPoly σ p)
    (hdeg : wordDeg p ≤ 2 * d)
    (hpos : ∀ X : α → Matrix (BoundedWord α d) (BoundedWord α d) ℝ,
      IsStarTuple σ X → (evalMat X p).PosSemidef) :
    IsBoundedSOHS σ d p := by
  classical
  by_contra hnot
  let vp : BoundedWord α (2 * d) → ℝ := toBoundedVec (2 * d) p
  have hvp_notMem : vp ∉ vecBoundedSOHS σ d := fun ⟨G, hG, hGq⟩ => hnot <| by
    rw [eq_of_toBoundedVec_eq hdeg (wordDeg_gramPoly_le σ G) hGq.symm]
    exact gramPoly_posSemidef_isBoundedSOHS σ hG
  obtain ⟨ℓ₁, u₁, hℓ₁_p, hℓ₁_cone⟩ := geometric_hahn_banach_point_closed
    (convex_vecBoundedSOHS σ d) (isClosed_vecBoundedSOHS hσ d) hvp_notMem
  have hℓ₁_p_neg : ℓ₁ vp < 0 := hℓ₁_p.trans (by
    simpa using hℓ₁_cone 0 ⟨0, Matrix.PosSemidef.zero, by simp [gramVec]⟩)
  have hℓ₁_nonneg : ∀ v ∈ vecBoundedSOHS σ d, 0 ≤ ℓ₁ v := by
    rintro _ ⟨G, hG, rfl⟩; by_contra! hneg
    let t : ℝ := (|u₁| + 1) / (-ℓ₁ (gramVec σ d G))
    have ht_pos : 0 < t := div_pos (by positivity) (neg_pos.mpr hneg)
    have htv : t • gramVec σ d G ∈ vecBoundedSOHS σ d :=
      ⟨t • G, hG.smul ht_pos.le, by dsimp [gramVec]; rw [gramPoly_smul, map_smul]⟩
    have hgt := hℓ₁_cone _ htv
    rw [map_smul, smul_eq_mul, show t * ℓ₁ (gramVec σ d G) = -(|u₁| + 1) by
      dsimp [t]; field_simp [hneg.ne]] at hgt
    linarith [neg_abs_le u₁]
  obtain ⟨ℓ₀, u₀, hℓ₀_zero, hℓ₀_unit⟩ := geometric_hahn_banach_point_closed
    (convex_vecUnitSOHS σ d) (isCompact_vecUnitSOHS σ d).isClosed (zero_notMem_vecUnitSOHS hσ d)
  have hu₀_pos : 0 < u₀ := by simpa using hℓ₀_zero
  let ε : ℝ := (-ℓ₁ vp) / (2 * (|ℓ₀ vp| + 1))
  have hε_pos : 0 < ε := div_pos (neg_pos.mpr hℓ₁_p_neg) (by positivity)
  let ℓ_raw : FreeStarPoly ℝ α →ₗ[ℝ] ℝ :=
    (ℓ₁.toLinearMap + ε • ℓ₀.toLinearMap).comp (toBoundedVec (2 * d))
  let polyStarLM : FreeStarPoly ℝ α →ₗ[ℝ] FreeStarPoly ℝ α :=
    { toFun := polyStar σ, map_add' := polyStar_add σ
      map_smul' := fun r q => by simpa using polyStar_smul σ r q }
  let Φ : FreeStarPoly ℝ α →ₗ[ℝ] ℝ :=
    ((1 / 2 : ℝ) • LinearMap.id (R := ℝ)).comp (ℓ_raw + ℓ_raw.comp polyStarLM)
  have hΦ_apply : ∀ q, Φ q = (ℓ_raw q + ℓ_raw (polyStar σ q)) / 2 := fun q => by
    simp [Φ, polyStarLM]; ring
  have hΦ_sym : ∀ q, Φ (polyStar σ q) = Φ q := fun q => by
    rw [hΦ_apply, hΦ_apply, polyStar_invol hσ, add_comm]
  have hΦ_p : Φ p < 0 := by
    rw [hΦ_apply, hp_sym, add_self_div_two]
    change ℓ₁ vp + ε * ℓ₀ vp < 0
    have hbd : ε * ℓ₀ vp ≤ (-ℓ₁ vp) / 2 := by
      have h1 : ε * ℓ₀ vp ≤ ε * |ℓ₀ vp| := mul_le_mul_of_nonneg_left (le_abs_self _) hε_pos.le
      have h2 : ε * |ℓ₀ vp| = ((-ℓ₁ vp) / 2) * (|ℓ₀ vp| / (|ℓ₀ vp| + 1)) := by
        dsimp [ε]; field_simp
      have h3 : |ℓ₀ vp| / (|ℓ₀ vp| + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      calc ε * ℓ₀ vp ≤ ε * |ℓ₀ vp| := h1
        _ = ((-ℓ₁ vp) / 2) * (|ℓ₀ vp| / (|ℓ₀ vp| + 1)) := h2
        _ ≤ ((-ℓ₁ vp) / 2) * 1 := mul_le_mul_of_nonneg_left h3 (by linarith)
        _ = (-ℓ₁ vp) / 2 := mul_one _
    linarith
  have hΦ_pos : ∀ g : FreeStarPoly ℝ α, wordDeg g ≤ d → g ≠ 0 → 0 < Φ (polyStar σ g * g) := by
    intro g hg_deg hg_ne
    have hsq_sym : polyStar σ (polyStar σ g * g) = polyStar σ g * g := by
      rw [polyStar_mul, polyStar_invol hσ]
    rw [hΦ_apply, hsq_sym, add_self_div_two]
    let B : Matrix (Fin 1) (BoundedWord α d) ℝ := fun _ u => g.coeff u.1
    let G : Matrix (BoundedWord α d) (BoundedWord α d) ℝ := Bᵀ * B
    have hG_psd : G.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self B
    have hG_poly : gramPoly σ G = polyStar σ g * g := by
      rw [gramPoly_transpose_mul_self, Fin.sum_univ_one, boundedWord_sum_eq_self g hg_deg]
    have hG_tr_pos : 0 < G.trace := by
      have hne0 : G ≠ 0 := fun hG0 => hg_ne <| by
        have hfin0 : (∑ _ : Fin 1, polyStar σ g * g) = 0 := by
          simpa using (by rw [← hG_poly, hG0, gramPoly_zero] : polyStar σ g * g = 0)
        exact (sum_star_mul_self_eq_zero_iff hσ (Finset.univ : Finset (Fin 1)) (fun _ => g)).mp
          hfin0 0 (Finset.mem_univ 0)
      have hnonneg : 0 ≤ G.trace := Finset.sum_nonneg fun u _ => by
        have h := hG_psd.dotProduct_mulVec_nonneg (Pi.single u 1)
        rwa [single_dotProduct_mulVec_single] at h
      exact lt_of_le_of_ne hnonneg fun htr0 => hne0 (hG_psd.trace_eq_zero_iff.mp htr0.symm)
    let H : Matrix (BoundedWord α d) (BoundedWord α d) ℝ := (G.trace)⁻¹ • G
    have hH_unit : gramVec σ d H ∈ vecUnitSOHS σ d :=
      ⟨H, ⟨hG_psd.smul (inv_nonneg.mpr hG_tr_pos.le), by
        simp [H, Matrix.trace_smul, inv_mul_cancel₀ hG_tr_pos.ne']⟩, rfl⟩
    have h1 : 0 ≤ ℓ₁ (gramVec σ d H) := hℓ₁_nonneg _ ⟨H, hG_psd.smul (inv_nonneg.mpr hG_tr_pos.le), rfl⟩
    have h0 : u₀ < ℓ₀ (gramVec σ d H) := hℓ₀_unit _ hH_unit
    have hraw_H : 0 < ℓ_raw (gramPoly σ H) := by
      change 0 < ℓ₁ (gramVec σ d H) + ε * ℓ₀ (gramVec σ d H)
      have hmul0 : 0 < ε * ℓ₀ (gramVec σ d H) := mul_pos hε_pos (hu₀_pos.trans h0); linarith
    have hG_eq : G = G.trace • H := by simp [H, smul_smul, mul_inv_cancel₀ hG_tr_pos.ne']
    rw [← hG_poly, hG_eq, gramPoly_smul, map_smul, smul_eq_mul]
    exact mul_pos hG_tr_pos hraw_H
  obtain ⟨X, hX_star, hnot_psd⟩ := helton02_gns_counterexample hσ hdeg Φ hΦ_sym hΦ_p hΦ_pos
  exact hnot_psd (hpos X hX_star)

/-- **Helton's ('02) Matrix-Positivity Theorem (`doi:10.2307/3597203`) — Bounded Degree Form**:
a symmetric free polynomial `p` of word degree `≤ 2 * d` is matrix-positive semidefinite on all
`k × k` `*-`compatible matrix tuples (and in fact on size `Fintype.card (BoundedWord α d)`) iff it
is a degree-`d` bounded SOHS (`IsBoundedSOHS σ d p`). -/
theorem helton02_matrixPos_iff_boundedSOHS [Fintype α] [DecidableEq α] {σ : α → α}
    (hσ : Function.Involutive σ) {d : Nat} {p : FreeStarPoly ℝ α} (hp_sym : IsSymPoly σ p)
    (hdeg : wordDeg p ≤ 2 * d) :
    (∀ (k : Nat) (X : α → Matrix (Fin k) (Fin k) ℝ),
      IsStarTuple σ X → (evalMat X p).PosSemidef) ↔ IsBoundedSOHS σ d p := by
  constructor
  · intro hpos
    refine helton02_of_boundedWord_pos hσ hp_sym hdeg fun X hX => ?_
    let e := Fintype.equivFin (BoundedWord α d)
    let Xfin : α → Matrix (Fin (Fintype.card (BoundedWord α d)))
        (Fin (Fintype.card (BoundedWord α d))) ℝ := fun a => Matrix.reindex e e (X a)
    have hXfin : IsStarTuple σ Xfin := fun a => by
      ext i j
      simp [Xfin, hX a]
    have hpsd := hpos _ Xfin hXfin
    let ϕ : Matrix (BoundedWord α d) (BoundedWord α d) ℝ →ₐ[ℝ]
        Matrix (Fin (Fintype.card (BoundedWord α d)))
          (Fin (Fintype.card (BoundedWord α d))) ℝ :=
      Matrix.reindexAlgEquiv ℝ ℝ e
    have hmon : ∀ w : FreeMonoid α,
        evalAlg Xfin (freeMon w : FreeStarPoly ℝ α) =
          ϕ (evalAlg X (freeMon w : FreeStarPoly ℝ α)) := by
      intro w
      induction w using FreeMonoid.recOn with
      | one => simp [freeMon_one]
      | of_mul a ws ih =>
        have ha : evalAlg Xfin (freeX a : FreeStarPoly ℝ α) =
            ϕ (evalAlg X (freeX a : FreeStarPoly ℝ α)) := by
          simp [evalAlg_freeX, ϕ, Xfin]
        rw [freeMon_mul, freeMon_of, map_mul, map_mul, map_mul, ih, ha]
    have hcomm : evalAlg Xfin = ϕ.comp (evalAlg X) := by
      apply AlgHom.ext
      intro q
      induction q using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b iha ihb => simp [map_add, iha, ihb]
      | single w c =>
        have hsc : (MonoidAlgebra.single w c : FreeStarPoly ℝ α) =
            c • (freeMon w : FreeStarPoly ℝ α) := by
          simp [freeMon, MonoidAlgebra.smul_single]
        rw [hsc, map_smul, AlgHom.comp_apply, map_smul, map_smul, hmon w]
    have heval : evalMat Xfin p = Matrix.reindex e e (evalMat X p) := by
      change evalAlg Xfin p = ϕ (evalAlg X p)
      exact AlgHom.congr_fun hcomm p
    have hpsd' : ((evalMat X p).submatrix e.symm e.symm).PosSemidef := by
      simpa [heval, Matrix.reindex_apply] using hpsd
    exact (Matrix.posSemidef_submatrix_equiv e.symm).mp hpsd'
  · intro hsohs k X hX
    exact posSemidef_evalMat_of_isSOHS hX hsohs.isSOHS

/-- **Helton's ('02) Matrix-Positivity Theorem (`doi:10.2307/3597203`) — Unbounded SOHS Form**:
every symmetric free polynomial `p` is matrix-positive semidefinite on all `*-`compatible real
matrix tuples iff `p` is a Sum of Hermitian Squares (`IsSOHS σ p`). -/
theorem helton02_matrixPos_iff_isSOHS [Fintype α] [DecidableEq α] {σ : α → α}
    (hσ : Function.Involutive σ) {p : FreeStarPoly ℝ α} (hp_sym : IsSymPoly σ p) :
    (∀ (k : Nat) (X : α → Matrix (Fin k) (Fin k) ℝ),
      IsStarTuple σ X → (evalMat X p).PosSemidef) ↔ IsSOHS σ p := by
  constructor
  · intro hpos
    have hbd := (helton02_matrixPos_iff_boundedSOHS hσ hp_sym (d := wordDeg p) (by omega)).mp hpos
    exact hbd.isSOHS
  · intro hsohs k X hX
    exact posSemidef_evalMat_of_isSOHS hX hsohs

/-- Bounded-dimension matrix positivity already forces positivity on arbitrary bounded Hilbert-space
`*-`compatible operators (`evalOp`), because it forces `p` to be a bounded SOHS. -/
theorem helton02_boundedMatrixPos_implies_opPos [Fintype α] [DecidableEq α] {σ : α → α}
    (hσ : Function.Involutive σ) {d : Nat} {p : FreeStarPoly ℝ α} (hp_sym : IsSymPoly σ p)
    (hdeg : wordDeg p ≤ 2 * d)
    (hpos : ∀ X : α → Matrix (BoundedWord α d) (BoundedWord α d) ℝ,
      IsStarTuple σ X → (evalMat X p).PosSemidef)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Xop : α → (H →L[ℝ] H)) (hXop : IsOpStarTuple σ Xop) (h : H) :
    0 ≤ inner ℝ (evalOp Xop p h) h :=
  opInner_nonneg_of_isSOHS hXop (helton02_of_boundedWord_pos hσ hp_sym hdeg hpos).isSOHS h

end Helton2002

/-! ## Section 4: Explicit `2 × 2` Symmetric NC-Motzkin Lift vs. Commutative Motzkin -/

section MotzkinSeparation

/-- Helper exponent monomial `x^a * y^b` in `Fin 2 →₀ ℕ`. -/
noncomputable def biExp (a b : Nat) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

/-- First coordinate exponent `biExp a b 0 = a`. -/
@[simp]
lemma biExp_zero_apply (a b : Nat) : biExp a b 0 = a := by
  simp [biExp]

/-- Second coordinate exponent `biExp a b 1 = b`. -/
@[simp]
lemma biExp_one_apply (a b : Nat) : biExp a b 1 = b := by
  simp [biExp]

/-- Every exponent vector `m : Fin 2 →₀ ℕ` equals `biExp (m 0) (m 1)`. -/
lemma eq_biExp (m : Fin 2 →₀ ℕ) : m = biExp (m 0) (m 1) := by
  ext i
  fin_cases i <;> simp

/-- Injectivity of `biExp`. -/
lemma biExp_inj {a₁ b₁ a₂ b₂ : Nat} (h : biExp a₁ b₁ = biExp a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨by simpa using congrArg (fun f => f 0) h, by simpa using congrArg (fun f => f 1) h⟩

/-- `biExp` equality characterization. -/
lemma biExp_inj_iff (a₁ b₁ a₂ b₂ : Nat) : biExp a₁ b₁ = biExp a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨biExp_inj, fun ⟨h1, h2⟩ => by subst h1 h2; rfl⟩

/-- Binary index dichotomy on `Fin 2`. -/
private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

/-- Coordinatewise weight-injectivity for monomials of total degree `< K` (`c = 0` or `c = 1`). -/
private lemma biWeight_inj (K : Nat) (c : Fin 2) {m₁ m₂ : Fin 2 →₀ ℕ}
    (h₁ : m₁ 0 + m₁ 1 < K) (h₂ : m₂ 0 + m₂ 1 < K)
    (heq : K * (m₁ 0 + m₁ 1) + m₁ c = K * (m₂ 0 + m₂ 1) + m₂ c) : m₁ = m₂ := by
  have hc1 : m₁ c < K := by rcases fin2_cases c with rfl | rfl <;> omega
  have hc2 : m₂ c < K := by rcases fin2_cases c with rfl | rfl <;> omega
  have hsum : m₁ 0 + m₁ 1 = m₂ 0 + m₂ 1 := by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hadd : m₁ 0 + m₁ 1 + 1 ≤ m₂ 0 + m₂ 1 := hlt
      have hmul := Nat.mul_le_mul_left K hadd; rw [Nat.mul_add, Nat.mul_one] at hmul; omega
    · have hadd : m₂ 0 + m₂ 1 + 1 ≤ m₁ 0 + m₁ 1 := hgt
      have hmul := Nat.mul_le_mul_left K hadd; rw [Nat.mul_add, Nat.mul_one] at hmul; omega
  have hce : m₁ c = m₂ c := by rw [hsum] at heq; omega
  ext i
  rcases fin2_cases c with rfl | rfl <;> rcases fin2_cases i with rfl | rfl <;> omega

/-- The commutative Motzkin polynomial `x⁴ y² + x² y⁴ - 3 x² y² + 1 : MvPolynomial (Fin 2) ℝ`. -/
noncomputable def commMotzkinPoly : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 2 + MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 4 -
    3 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 + 1

/-- Evaluation of `commMotzkinPoly` at `(x, y) : ℝ × ℝ`. -/
lemma commMotzkin_eval (x y : ℝ) :
    MvPolynomial.eval ![x, y] commMotzkinPoly = x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 - 3 * x ^ 2 * y ^ 2 + 1 := by
  simp [commMotzkinPoly]

/-- Global nonnegativity of the commutative Motzkin polynomial on `ℝ²` via the explicit SOS
multiplier identity `(x² + y²) * M(x, y) = x² y² (x² + y² - 2)² + x² (y² - 1)² + y² (x² - 1)²`. -/
theorem commMotzkin_nonneg (x y : ℝ) : 0 ≤ MvPolynomial.eval ![x, y] commMotzkinPoly := by
  rw [commMotzkin_eval]
  by_cases hxy : x ^ 2 + y ^ 2 = 0
  · have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    simp [hx, hy]
  · have hpos : 0 < x ^ 2 + y ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hxy)
    have hid : (x ^ 2 + y ^ 2) * (x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 - 3 * x ^ 2 * y ^ 2 + 1) =
        x ^ 2 * y ^ 2 * (x ^ 2 + y ^ 2 - 2) ^ 2 + x ^ 2 * (y ^ 2 - 1) ^ 2 +
          y ^ 2 * (x ^ 2 - 1) ^ 2 := by
      ring
    have hrhs : 0 ≤ x ^ 2 * y ^ 2 * (x ^ 2 + y ^ 2 - 2) ^ 2 + x ^ 2 * (y ^ 2 - 1) ^ 2 +
        y ^ 2 * (x ^ 2 - 1) ^ 2 := by
      positivity
    nlinarith

/-- Predicate asserting a multivariate polynomial is a commutative sum of squares. -/
def IsCommSOS {g : Nat} (p : MvPolynomial (Fin g) ℝ) : Prop :=
  ∃ fs : List (MvPolynomial (Fin g) ℝ), p = (fs.map fun f => f * f).sum

/-- Explicit sparse decomposition of `commMotzkinPoly` in terms of `MvPolynomial.monomial`. -/
lemma commMotzkin_monomial_form :
    commMotzkinPoly =
      MvPolynomial.monomial (biExp 4 2) 1 + MvPolynomial.monomial (biExp 2 4) 1 -
        MvPolynomial.monomial (biExp 2 2) 3 + MvPolynomial.monomial (biExp 0 0) 1 := by
  have hx4y2 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ 4 * MvPolynomial.X 1 ^ 2 =
      MvPolynomial.monomial (biExp 4 2) 1 := by
    simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one, biExp]
  have hx2y4 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ 2 * MvPolynomial.X 1 ^ 4 =
      MvPolynomial.monomial (biExp 2 4) 1 := by
    simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one, biExp]
  have hx2y2 : (3 : MvPolynomial (Fin 2) ℝ) * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 =
      MvPolynomial.monomial (biExp 2 2) 3 := by
    have h3 : (3 : MvPolynomial (Fin 2) ℝ) = MvPolynomial.C 3 := rfl
    rw [h3, mul_assoc, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, MvPolynomial.C_mul_monomial, mul_one, mul_one]
    rfl
  have h1 : (1 : MvPolynomial (Fin 2) ℝ) = MvPolynomial.monomial (biExp 0 0) 1 := by
    have h0 : biExp 0 0 = 0 := by simp [biExp]
    rw [h0]
    rfl
  unfold commMotzkinPoly
  rw [hx4y2, hx2y4, hx2y2, h1]

/-- Exact coefficients of `commMotzkinPoly`: `(2,2)` has coefficient `-3`, and support is
contained in `{(4,2), (2,4), (2,2), (0,0)}`. -/
lemma commMotzkin_coeff_biExp (a b : Nat) :
    commMotzkinPoly.coeff (biExp a b) =
      if a = 4 ∧ b = 2 then 1
      else if a = 2 ∧ b = 4 then 1
      else if a = 2 ∧ b = 2 then (-3 : ℝ)
      else if a = 0 ∧ b = 0 then 1
      else 0 := by
  rw [commMotzkin_monomial_form]
  change (MvPolynomial.monomial (biExp 4 2) (1 : ℝ)).coeff (biExp a b) +
      (MvPolynomial.monomial (biExp 2 4) (1 : ℝ)).coeff (biExp a b) -
      (MvPolynomial.monomial (biExp 2 2) (3 : ℝ)).coeff (biExp a b) +
      (MvPolynomial.monomial (biExp 0 0) (1 : ℝ)).coeff (biExp a b) = _
  simp only [MvPolynomial.coeff_monomial, biExp_inj_iff]
  by_cases h42 : a = 4 ∧ b = 2
  · rcases h42 with ⟨rfl, rfl⟩; norm_num
  · by_cases h24 : a = 2 ∧ b = 4
    · rcases h24 with ⟨rfl, rfl⟩; norm_num
    · by_cases h22 : a = 2 ∧ b = 2
      · rcases h22 with ⟨rfl, rfl⟩; norm_num
      · by_cases h00 : a = 0 ∧ b = 0
        · rcases h00 with ⟨rfl, rfl⟩; norm_num
        · have h42' : ¬ (4 = a ∧ 2 = b) := fun h => h42 ⟨h.1.symm, h.2.symm⟩
          have h24' : ¬ (2 = a ∧ 4 = b) := fun h => h24 ⟨h.1.symm, h.2.symm⟩
          have h22' : ¬ (2 = a ∧ 2 = b) := fun h => h22 ⟨h.1.symm, h.2.symm⟩
          have h00' : ¬ (0 = a ∧ 0 = b) := fun h => h00 ⟨h.1.symm, h.2.symm⟩
          simp [h42, h24, h22, h00, h42', h24', h22', h00']

/-- Coefficient of a finite sum of `MvPolynomial`s. -/
lemma mvCoeff_finset_sum {ι σ R : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → MvPolynomial σ R) (m : σ →₀ ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (f a).coeff m + (∑ x ∈ s, f x).coeff m = _
    rw [ih]

/-- **Motzkin's ('67) Non-SOS Theorem**: `commMotzkinPoly` is globally nonnegative on `ℝ²` yet
is NOT a commutative sum of squares. -/
theorem commMotzkin_not_sos : ¬ IsCommSOS commMotzkinPoly := by
  classical
  rintro ⟨fs, hfs⟩
  have hsum_eq : commMotzkinPoly = ∑ k : Fin fs.length, fs[k] * fs[k] := by
    rw [hfs, list_map_sum_eq_fin_sum]
  let w0 : (Fin 2 →₀ ℕ) → Nat := fun m => m 0 + m 1
  let D : Nat := Finset.univ.sup (fun k : Fin fs.length => fs[k].support.sup w0) + 3
  have hD_lt : ∀ (k : Fin fs.length) {m : Fin 2 →₀ ℕ}, m ∈ fs[k].support → w0 m < D := fun k m hm =>
    (Finset.le_sup_of_le (Finset.mem_univ k) (Finset.le_sup (f := w0) hm)).trans_lt (Nat.lt_add_of_pos_right (by omega))
  have hweight_bound : ∀ (w : (Fin 2 →₀ ℕ) →+ Nat)
      (hinj : ∀ (k₁ k₂ : Fin fs.length) (m₁ m₂ : Fin 2 →₀ ℕ),
        m₁ ∈ fs[k₁].support → m₂ ∈ fs[k₂].support → w m₁ = w m₂ → m₁ = m₂)
      (B : Nat)
      (hsupp : ∀ a b : Nat, commMotzkinPoly.coeff (biExp a b) ≠ 0 → w (biExp a b) ≤ 2 * B),
      ∀ (k : Fin fs.length) {m : Fin 2 →₀ ℕ}, m ∈ fs[k].support → w m ≤ B := by
    intro w hinj B hsupp k m hm
    let L := Finset.univ.sup fun j : Fin fs.length => fs[j].support.sup w
    have hleL : w m ≤ L := Finset.le_sup_of_le (Finset.mem_univ k) (Finset.le_sup (f := w) hm)
    by_contra! hgt
    have hLgt : B < L := lt_of_lt_of_le hgt hleL
    have hex : ∃ (k₁ : Fin fs.length) (m₁ : Fin 2 →₀ ℕ), m₁ ∈ fs[k₁].support ∧ w m₁ = L := by
      obtain ⟨k₁, _, hk₁_max⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin fs.length))
        ⟨⟨0, Nat.pos_of_ne_zero fun h0 => by have := k.isLt; omega⟩, Finset.mem_univ _⟩
        (fun j => fs[j].support.sup w)
      have hne_supp : fs[k₁].support.Nonempty := by
        by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hL0 : L = 0 := by rw [show L = fs[k₁].support.sup w from hk₁_max, hempty]; simp
        omega
      obtain ⟨m₁, hm₁_mem, hm₁_max⟩ := Finset.exists_mem_eq_sup fs[k₁].support hne_supp w
      exact ⟨k₁, m₁, hm₁_mem, hm₁_max.symm.trans hk₁_max.symm⟩
    obtain ⟨k₁, m₁, hm₁_mem, hm₁_L⟩ := hex
    have hcoeff_pos : 0 < commMotzkinPoly.coeff (m₁ + m₁) := by
      rw [hsum_eq, mvCoeff_finset_sum]
      have hterm : ∀ j : Fin fs.length, (fs[j] * fs[j]).coeff (m₁ + m₁) =
          (fs[j].coeff m₁) * (fs[j].coeff m₁) := fun j => by
        rw [MvPolynomial.coeff_mul]
        have hanti : ∑ p ∈ Finset.antidiagonal (m₁ + m₁), fs[j].coeff p.1 * fs[j].coeff p.2 =
            ∑ p ∈ Finset.antidiagonal (m₁ + m₁),
              if p = (m₁, m₁) then fs[j].coeff m₁ * fs[j].coeff m₁ else 0 := by
          refine Finset.sum_congr rfl fun p hp => ?_; rw [Finset.mem_antidiagonal] at hp
          by_cases hpeq : p = (m₁, m₁)
          · subst hpeq; simp
          · simp only [hpeq, ↓reduceIte]
            by_cases hp1 : p.1 ∈ fs[j].support
            · by_cases hp2 : p.2 ∈ fs[j].support
              · have hw1 : w p.1 ≤ L :=
                  Finset.le_sup_of_le (Finset.mem_univ j) (Finset.le_sup (f := fun m => w m) hp1)
                have hw2 : w p.2 ≤ L :=
                  Finset.le_sup_of_le (Finset.mem_univ j) (Finset.le_sup (f := fun m => w m) hp2)
                have hwsum : w p.1 + w p.2 = L + L := by rw [← map_add, hp, map_add, hm₁_L]
                exact False.elim (hpeq (Prod.ext
                  (hinj j k₁ p.1 m₁ hp1 hm₁_mem (by omega))
                  (hinj j k₁ p.2 m₁ hp2 hm₁_mem (by omega))))
              · rw [MvPolynomial.notMem_support_iff.mp hp2, mul_zero]
            · rw [MvPolynomial.notMem_support_iff.mp hp1, zero_mul]
        rw [hanti, Finset.sum_ite_eq']; simp [Finset.mem_antidiagonal]
      simp_rw [hterm]
      exact lt_of_lt_of_le (mul_self_pos.mpr (MvPolynomial.mem_support_iff.mp hm₁_mem))
        (Finset.single_le_sum (fun j _ => mul_self_nonneg (fs[j].coeff m₁)) (Finset.mem_univ k₁))
    have hm_eq : m₁ + m₁ = biExp (m₁ 0 + m₁ 0) (m₁ 1 + m₁ 1) := by rw [eq_biExp (m₁ + m₁)]; simp
    have hbd := hsupp (m₁ 0 + m₁ 0) (m₁ 1 + m₁ 1) (hm_eq ▸ hcoeff_pos.ne')
    rw [← hm_eq, map_add, hm₁_L] at hbd; omega
  have hw_bound : ∀ c : Fin 2, ∀ (k : Fin fs.length) {m : Fin 2 →₀ ℕ},
      m ∈ fs[k].support → D * (m 0 + m 1) + m c ≤ 3 * D + 2 := fun c => by
    let wc : (Fin 2 →₀ ℕ) →+ Nat :=
      { toFun := fun m => D * (m 0 + m 1) + m c, map_zero' := by simp, map_add' := fun a b => by simp; ring }
    exact hweight_bound wc (fun k₁ k₂ m₁ m₂ hm₁ hm₂ heq =>
      biWeight_inj D c (hD_lt k₁ hm₁) (hD_lt k₂ hm₂) heq) (3 * D + 2) fun a b hab => by
      rw [commMotzkin_coeff_biExp] at hab
      split_ifs at hab with h1 h2 h3 h4
      · obtain ⟨rfl, rfl⟩ := h1; dsimp [wc]; rcases fin2_cases c with rfl | rfl <;> simp <;> omega
      · obtain ⟨rfl, rfl⟩ := h2; dsimp [wc]; rcases fin2_cases c with rfl | rfl <;> simp <;> omega
      · obtain ⟨rfl, rfl⟩ := h3; dsimp [wc]; rcases fin2_cases c with rfl | rfl <;> simp <;> omega
      · obtain ⟨rfl, rfl⟩ := h4; dsimp [wc]; rcases fin2_cases c with rfl | rfl <;> simp
      · exact False.elim (hab rfl)
  have haxis_zero : ∀ (c : Fin 2) (hc_zero : ∀ n : Nat, 1 ≤ n →
      commMotzkinPoly.coeff (if c = 0 then biExp n 0 else biExp 0 n) = 0),
      ∀ (k : Fin fs.length) (n : Nat),
        (if c = 0 then biExp n 0 else biExp 0 n) ∈ fs[k].support → n = 0 := by
    intro c hc_zero; by_contra! hbad
    let oth : Fin 2 := if c = 0 then 1 else 0
    let mkM : Nat → Fin 2 →₀ ℕ := fun n => if c = 0 then biExp n 0 else biExp 0 n
    have hmkM_c : ∀ n, mkM n c = n := fun n => by
      rcases fin2_cases c with rfl | rfl <;> simp [mkM]
    have hmkM_oth : ∀ n, mkM n oth = 0 := fun n => by
      rcases fin2_cases c with rfl | rfl <;> simp [mkM, oth]
    have hmkM_eq : ∀ {m : Fin 2 →₀ ℕ}, m oth = 0 → m = mkM (m c) := fun {m} hm => by
      rcases fin2_cases c with rfl | rfl
      · simp [oth] at hm; rw [show mkM (m 0) = biExp (m 0) 0 by simp [mkM], ← hm]; exact eq_biExp m
      · simp [oth] at hm; rw [show mkM (m 1) = biExp 0 (m 1) by simp [mkM], ← hm]; exact eq_biExp m
    let S_c : Finset (Fin fs.length × Nat) :=
      (Finset.univ.product (Finset.range D)).filter fun p => mkM p.2 ∈ fs[p.1].support
    obtain ⟨k0, n0, hn0_mem, hn0_pos⟩ := hbad
    have hn0_lt : n0 < D := by
      have := hD_lt k0 hn0_mem; dsimp [w0] at this
      rcases fin2_cases c with rfl | rfl <;> simp at this <;> omega
    have hn0_in : (k0, n0) ∈ S_c := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ k0, Finset.mem_range.mpr hn0_lt⟩,
        show mkM n0 ∈ fs[k0].support from hn0_mem⟩
    obtain ⟨⟨k₁, n₁⟩, hmem₁, hmax₁⟩ := Finset.exists_mem_eq_sup S_c ⟨(k0, n0), hn0_in⟩ Prod.snd
    have hm₁_mem : mkM n₁ ∈ fs[k₁].support := (Finset.mem_filter.mp hmem₁).2
    have hn₁_ge : 1 ≤ n₁ := by
      have := (Finset.le_sup (s := S_c) (f := Prod.snd) hn0_in).trans hmax₁.le; omega
    have hcoeff_pos : 0 < commMotzkinPoly.coeff (mkM (2 * n₁)) := by
      rw [hsum_eq, mvCoeff_finset_sum]
      have hterm : ∀ j : Fin fs.length, (fs[j] * fs[j]).coeff (mkM (2 * n₁)) =
          (fs[j].coeff (mkM n₁)) ^ 2 := fun j => by
        rw [MvPolynomial.coeff_mul]
        have hanti : ∑ p ∈ Finset.antidiagonal (mkM (2 * n₁)), fs[j].coeff p.1 * fs[j].coeff p.2 =
            ∑ p ∈ Finset.antidiagonal (mkM (2 * n₁)),
              if p = (mkM n₁, mkM n₁) then (fs[j].coeff (mkM n₁)) ^ 2 else 0 := by
          refine Finset.sum_congr rfl fun p hp => ?_; rw [Finset.mem_antidiagonal] at hp
          by_cases hpeq : p = (mkM n₁, mkM n₁)
          · subst hpeq; simp [sq]
          · simp only [hpeq, ↓reduceIte]
            by_cases hp1 : p.1 ∈ fs[j].support
            · by_cases hp2 : p.2 ∈ fs[j].support
              · have hoth : p.1 oth = 0 ∧ p.2 oth = 0 := by
                  have h := congrArg (fun f : Fin 2 →₀ ℕ => f oth) hp
                  simp only [Finsupp.add_apply, hmkM_oth] at h; omega
                have hp1_eq := hmkM_eq hoth.1; have hp2_eq := hmkM_eq hoth.2
                have hlt1 : p.1 c < D := by
                  have := hD_lt j hp1; dsimp [w0] at this; rcases fin2_cases c with rfl | rfl <;> omega
                have hlt2 : p.2 c < D := by
                  have := hD_lt j hp2; dsimp [w0] at this; rcases fin2_cases c with rfl | rfl <;> omega
                have hle1 : p.1 c ≤ n₁ := by
                  have hin1 : (j, p.1 c) ∈ S_c := Finset.mem_filter.mpr
                    ⟨Finset.mem_product.mpr ⟨Finset.mem_univ j, Finset.mem_range.mpr hlt1⟩, hp1_eq ▸ hp1⟩
                  exact (Finset.le_sup (s := S_c) (f := Prod.snd) hin1).trans hmax₁.le
                have hle2 : p.2 c ≤ n₁ := by
                  have hin2 : (j, p.2 c) ∈ S_c := Finset.mem_filter.mpr
                    ⟨Finset.mem_product.mpr ⟨Finset.mem_univ j, Finset.mem_range.mpr hlt2⟩, hp2_eq ▸ hp2⟩
                  exact (Finset.le_sup (s := S_c) (f := Prod.snd) hin2).trans hmax₁.le
                have hsum : p.1 c + p.2 c = 2 * n₁ := by
                  have h := congrArg (fun f : Fin 2 →₀ ℕ => f c) hp; simpa [hmkM_c] using h
                exact False.elim (hpeq (Prod.ext
                  (by rw [hp1_eq, show p.1 c = n₁ by omega])
                  (by rw [hp2_eq, show p.2 c = n₁ by omega])))
              · rw [MvPolynomial.notMem_support_iff.mp hp2, mul_zero]
            · rw [MvPolynomial.notMem_support_iff.mp hp1, zero_mul]
        rw [hanti, Finset.sum_ite_eq']
        have hmem_a : (mkM n₁, mkM n₁) ∈ Finset.antidiagonal (mkM (2 * n₁)) := by
          rw [Finset.mem_antidiagonal]; rcases fin2_cases c with rfl | rfl <;>
            (ext i; rcases fin2_cases i with rfl | rfl <;> simp [mkM, two_mul])
        simp [hmem_a]
      simp_rw [hterm]
      exact lt_of_lt_of_le (sq_pos_of_ne_zero (MvPolynomial.mem_support_iff.mp hm₁_mem))
        (Finset.single_le_sum (fun j _ => sq_nonneg (fs[j].coeff (mkM n₁))) (Finset.mem_univ k₁))
    rw [hc_zero (2 * n₁) (by omega)] at hcoeff_pos; exact (lt_irrefl 0) hcoeff_pos
  have hy0_axis : ∀ (k : Fin fs.length) (a : Nat), biExp a 0 ∈ fs[k].support → a = 0 := fun k a ha =>
    haxis_zero 0 (fun n hn => by simp [commMotzkin_coeff_biExp, show n ≠ 0 by omega]) k a ha
  have hx0_axis : ∀ (k : Fin fs.length) (b : Nat), biExp 0 b ∈ fs[k].support → b = 0 := fun k b hb =>
    haxis_zero 1 (fun n hn => by simp [commMotzkin_coeff_biExp, show n ≠ 0 by omega]) k b hb
  have hsupp_four : ∀ (k : Fin fs.length) {m : Fin 2 →₀ ℕ}, m ∈ fs[k].support →
      m = biExp 0 0 ∨ m = biExp 1 1 ∨ m = biExp 2 1 ∨ m = biExp 1 2 := fun k m hm => by
    have hbw1 := hw_bound 0 k hm; have hbw2 := hw_bound 1 k hm; have hlt := hD_lt k hm
    dsimp [w0] at hlt
    have hdeg3 : m 0 + m 1 ≤ 3 := by
      by_contra! hgt; have h4 : 4 ≤ m 0 + m 1 := hgt; have h3 := Nat.mul_le_mul_left D h4; nlinarith
    by_cases hm0 : m 0 = 0
    · have hm_eq : m = biExp 0 (m 1) := by rw [← hm0]; exact eq_biExp m
      left; rw [hm_eq, hx0_axis k (m 1) (hm_eq ▸ hm)]
    · by_cases hm1 : m 1 = 0
      · have hm_eq : m = biExp (m 0) 0 := by rw [← hm1]; exact eq_biExp m
        rw [hm_eq] at hm; exact False.elim (hm0 (hy0_axis k (m 0) hm))
      · have hm01 : m 0 + m 1 = 2 ∨ m 0 + m 1 = 3 := by omega
        rcases hm01 with h2 | h3
        · right; left; rw [eq_biExp m]; congr 1 <;> omega
        · rw [h3, Nat.mul_comm D 3] at hbw1 hbw2
          rcases (by omega : m 0 = 2 ∨ m 0 = 1) with hx2 | hx1
          · right; right; left; rw [eq_biExp m, hx2]; congr 1; omega
          · right; right; right; rw [eq_biExp m, hx1]; congr 1; omega
  have hcoeff_22 : commMotzkinPoly.coeff (biExp 2 2) =
      ∑ k : Fin fs.length, (fs[k].coeff (biExp 1 1)) ^ 2 := by
    rw [hsum_eq, mvCoeff_finset_sum]
    refine Finset.sum_congr rfl fun k _ => ?_; rw [MvPolynomial.coeff_mul]
    have hanti : ∑ p ∈ Finset.antidiagonal (biExp 2 2), fs[k].coeff p.1 * fs[k].coeff p.2 =
        ∑ p ∈ Finset.antidiagonal (biExp 2 2),
          if p = (biExp 1 1, biExp 1 1) then (fs[k].coeff (biExp 1 1)) ^ 2 else 0 := by
      refine Finset.sum_congr rfl fun p hp => ?_; rw [Finset.mem_antidiagonal] at hp
      by_cases hpeq : p = (biExp 1 1, biExp 1 1)
      · subst hpeq; simp [sq]
      · simp only [hpeq, ↓reduceIte]
        by_cases hp1 : p.1 ∈ fs[k].support
        · by_cases hp2 : p.2 ∈ fs[k].support
          · exfalso
            have hsum0 : p.1 0 + p.2 0 = 2 := by simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 0) hp
            have hsum1 : p.1 1 + p.2 1 = 2 := by simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 1) hp
            rcases hsupp_four k hp1 with h1 | h1 | h1 | h1 <;>
              rcases hsupp_four k hp2 with h2 | h2 | h2 | h2
            all_goals rw [h1] at hsum0 hsum1; rw [h2] at hsum0 hsum1; simp at hsum0 hsum1
            · exact hpeq (Prod.ext h1 h2)
          · rw [MvPolynomial.notMem_support_iff.mp hp2, mul_zero]
        · rw [MvPolynomial.notMem_support_iff.mp hp1, zero_mul]
    rw [hanti, Finset.sum_ite_eq']
    have hmem22 : (biExp 1 1, biExp 1 1) ∈ Finset.antidiagonal (biExp 2 2) := by
      rw [Finset.mem_antidiagonal]; ext i; rcases fin2_cases i with rfl | rfl <;> simp
    simp [hmem22]
  have hneg : commMotzkinPoly.coeff (biExp 2 2) = -3 := by rw [commMotzkin_coeff_biExp]; norm_num
  have hnonneg : 0 ≤ commMotzkinPoly.coeff (biExp 2 2) := by
    rw [hcoeff_22]; exact Finset.sum_nonneg fun k _ => sq_nonneg _
  linarith

/-- Symmetric NC-Motzkin lift `x² y² x² + y² x² y² - (3/2)(x y² x + y x² y) + 1 : SymNCPoly ℝ 2`. -/
noncomputable def ncMotzkinPoly : SymNCPoly ℝ 2 :=
  let x : SymNCPoly ℝ 2 := freeX 0
  let y : SymNCPoly ℝ 2 := freeX 1
  x * x * y * y * x * x + y * y * x * x * y * y - (3 / 2 : ℝ) • (x * y * y * x + y * x * x * y) + 1

/-- `ncMotzkinPoly` is symmetric with respect to `id`. -/
lemma isSymPoly_ncMotzkin : IsSymPoly id ncMotzkinPoly := by
  unfold ncMotzkinPoly IsSymPoly
  simp [polyStar_add, polyStar_sub, polyStar_smul, polyStar_mul, mul_assoc]

/-- Abelianization algebra homomorphism `SymNCPoly ℝ g →ₐ[ℝ] MvPolynomial (Fin g) ℝ`. -/
noncomputable def abelianize {g : Nat} : SymNCPoly ℝ g →ₐ[ℝ] MvPolynomial (Fin g) ℝ :=
  evalAlg MvPolynomial.X

/-- Abelianizing `ncMotzkinPoly` recovers `commMotzkinPoly` identically. -/
theorem abelianize_ncMotzkin : abelianize ncMotzkinPoly = commMotzkinPoly := by
  unfold abelianize ncMotzkinPoly commMotzkinPoly
  simp only [map_add, map_sub, map_smul, map_mul, map_one, evalAlg_freeX]
  have hmid : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) * MvPolynomial.X 1 * MvPolynomial.X 1 *
      MvPolynomial.X 0 + MvPolynomial.X 1 * MvPolynomial.X 0 * MvPolynomial.X 0 *
      MvPolynomial.X 1 = (2 : ℝ) • (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2) := by
    rw [two_smul]
    ring
  rw [hmid, smul_smul, show (3 / 2 : ℝ) * 2 = ((3 : Nat) : ℝ) by norm_num,
    Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  norm_num
  ring

/-- Explicit `2 × 2` symmetric rational first matrix witness `X₀ = [[-2, 1], [1, 2]]`. -/
def ncMotzkinMatX : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(-2 : ℝ), 1; 1, 2]

/-- Explicit `2 × 2` symmetric rational second matrix witness `Y₀ = [[2, 1/2], [1/2, 1/2]]`. -/
noncomputable def ncMotzkinMatY : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(2 : ℝ), (1 / 2 : ℝ); (1 / 2 : ℝ), (1 / 2 : ℝ)]

/-- Witness eigenvector-contraction vector `v₀ = ![-8, 10]`. -/
def ncMotzkinVec : Fin 2 → ℝ := ![-8, 10]

/-- `![ncMotzkinMatX, ncMotzkinMatY]` is a valid symmetric matrix tuple (`IsStarTuple id`). -/
lemma ncMotzkin_tuple_isStar : IsStarTuple id ![ncMotzkinMatX, ncMotzkinMatY] := by
  intro i
  fin_cases i
  · ext a b; fin_cases a <;> fin_cases b <;> simp [ncMotzkinMatX]
  · ext a b; fin_cases a <;> fin_cases b <;> simp [ncMotzkinMatY]

/-- Exact entrywise evaluation of `evalMat ![ncMotzkinMatX, ncMotzkinMatY] ncMotzkinPoly`:
equals `!![619 / 4, 1095 / 16; 1095 / 16, 31 / 16]` with trace `2507 / 16` and determinant
`-1122269 / 256 < 0`, witnessed directly by `v₀ᵀ M_nc v₀ = -3409 / 4 < 0`. -/
theorem ncMotzkin_witness_exact :
    let M := evalMat ![ncMotzkinMatX, ncMotzkinMatY] ncMotzkinPoly
    M = !![(619 / 4 : ℝ), (1095 / 16 : ℝ); (1095 / 16 : ℝ), (31 / 16 : ℝ)] ∧
    M.trace = (2507 / 16 : ℝ) ∧
    M.det = (-1122269 / 256 : ℝ) ∧
    star ncMotzkinVec ⬝ᵥ (M *ᵥ ncMotzkinVec) = (-3409 / 4 : ℝ) := by
  have hM : evalMat ![ncMotzkinMatX, ncMotzkinMatY] ncMotzkinPoly =
      !![(619 / 4 : ℝ), (1095 / 16 : ℝ); (1095 / 16 : ℝ), (31 / 16 : ℝ)] := by
    unfold evalMat ncMotzkinPoly
    simp only [map_add, map_sub, map_smul, map_mul, map_one, evalAlg_freeX]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ncMotzkinMatX, ncMotzkinMatY] <;>
      norm_num
  refine ⟨hM, ?_, ?_, ?_⟩
  · rw [hM]
    simp [Matrix.trace, Fin.sum_univ_two]
    norm_num
  · rw [hM]
    simp [Matrix.det_fin_two]
    norm_num
  · rw [hM]
    simp [ncMotzkinVec, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    norm_num

/-- `ncMotzkinPoly` fails matrix positivity on `2 × 2` symmetric matrices. -/
theorem ncMotzkin_not_matrixPos :
    ¬ (∀ (k : Nat) (X : Fin 2 → Matrix (Fin k) (Fin k) ℝ),
      IsStarTuple id X → (evalMat X ncMotzkinPoly).PosSemidef) := by
  intro hpos
  have hpsd := hpos 2 ![ncMotzkinMatX, ncMotzkinMatY] ncMotzkin_tuple_isStar
  have hquad := hpsd.dotProduct_mulVec_nonneg ncMotzkinVec
  have hex := ncMotzkin_witness_exact
  rw [hex.2.2.2] at hquad
  norm_num at hquad

/-- Therefore `ncMotzkinPoly` is NOT a Sum of Hermitian Squares in `SymNCPoly ℝ 2`, demonstrating
that lifting a commutative positive non-SOS polynomial (`commMotzkinPoly`) introduces genuine
`2 × 2` matrix-negativity obstructions while preserving Helton '02's zero matrix-positivity gap. -/
theorem ncMotzkin_not_sohs : ¬ IsSOHS id ncMotzkinPoly := fun hsohs =>
  ncMotzkin_not_matrixPos fun _ _ hX => posSemidef_evalMat_of_isSOHS hX hsohs

end MotzkinSeparation

/-! ## Section 5: Helton–McCullough '04 Archimedean Positivstellensatz & Prestel Counterexample -/

section HeltonMcCullough2004

variable {α : Type*}

/-- Pure quadratic module `M_Q` generated by `Q : List (FreeStarPoly ℝ α)` with involution `σ`:
finite sums of Hermitian squares `g^* g` plus single-generator sandwiches `f^* q f` (`q ∈ Q`).
In stark contrast with commutative Schmüdgen preorderings `P_Q`, **no `q_i q_j` cross-products**
ever appear in `M_Q`. -/
def InPureQuadMod (σ : α → α) (Q : List (FreeStarPoly ℝ α)) (p : FreeStarPoly ℝ α) : Prop :=
  ∃ (s : List (FreeStarPoly ℝ α)) (w : List (FreeStarPoly ℝ α × FreeStarPoly ℝ α)),
    (∀ pair ∈ w, pair.1 ∈ Q) ∧
      p = (s.map fun g => polyStar σ g * g).sum +
          (w.map fun pair => polyStar σ pair.2 * pair.1 * pair.2).sum

/-- Archimedean hypothesis on the pure quadratic module `M_Q`: some nonnegative scalar `R` has
`R - ∑ a, x_a^* x_a ∈ M_Q`. -/
def IsArchimedean [Fintype α] (σ : α → α) (Q : List (FreeStarPoly ℝ α)) : Prop :=
  ∃ R : ℝ, 0 ≤ R ∧ InPureQuadMod σ Q (freeC R - ∑ a : α, polyStar σ (freeX a) * freeX a)

/-- Operator-theoretic non-commutative semialgebraic domain `D_Q` over a real Hilbert space `H`:
`*-`compatible bounded operator tuples `X : α → (H →L[ℝ] H)` satisfying `⟨q(X) h, h⟩ ≥ 0` for
every `q ∈ Q` and `h : H`. -/
def OpDomain {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (σ : α → α) (Q : List (FreeStarPoly ℝ α)) (X : α → (H →L[ℝ] H)) : Prop :=
  IsOpStarTuple σ X ∧ ∀ q ∈ Q, ∀ h : H, 0 ≤ inner ℝ (evalOp X q h) h

/-- Zero lies in `InPureQuadMod σ Q`. -/
lemma inPureQuadMod_zero (σ : α → α) (Q : List (FreeStarPoly ℝ α)) :
    InPureQuadMod σ Q 0 :=
  ⟨[], [], fun _ h => False.elim (List.not_mem_nil h), by simp⟩

/-- Every Hermitian square `g^* g` lies in `InPureQuadMod σ Q`. -/
lemma inPureQuadMod_star_mul_self (σ : α → α) (Q : List (FreeStarPoly ℝ α))
    (g : FreeStarPoly ℝ α) : InPureQuadMod σ Q (polyStar σ g * g) :=
  ⟨[g], [], fun _ h => False.elim (List.not_mem_nil h), by simp⟩

/-- Every single-generator sandwich `f^* q f` (`q ∈ Q`) lies in `InPureQuadMod σ Q`. -/
lemma inPureQuadMod_sandwich (σ : α → α) {Q : List (FreeStarPoly ℝ α)} {q : FreeStarPoly ℝ α}
    (hq : q ∈ Q) (f : FreeStarPoly ℝ α) :
    InPureQuadMod σ Q (polyStar σ f * q * f) :=
  ⟨[], [(q, f)], fun p hp => by simp only [List.mem_singleton] at hp; rw [hp]; exact hq, by simp⟩

/-- Every nonnegative scalar constant `freeC r` (`0 ≤ r`) lies in `InPureQuadMod σ Q`. -/
lemma inPureQuadMod_freeC (σ : α → α) (Q : List (FreeStarPoly ℝ α)) {r : ℝ} (hr : 0 ≤ r) :
    InPureQuadMod σ Q (freeC r) := by
  refine ⟨[Real.sqrt r • (1 : FreeStarPoly ℝ α)], [], fun _ h => False.elim (List.not_mem_nil h), ?_⟩
  simp [List.map_nil, Real.mul_self_sqrt hr, freeC_eq_algebraMap, Algebra.smul_def]

/-- `InPureQuadMod σ Q` is closed under addition. -/
lemma inPureQuadMod_add {σ : α → α} {Q : List (FreeStarPoly ℝ α)} {p₁ p₂ : FreeStarPoly ℝ α}
    (h₁ : InPureQuadMod σ Q p₁) (h₂ : InPureQuadMod σ Q p₂) :
    InPureQuadMod σ Q (p₁ + p₂) := by
  rcases h₁ with ⟨s₁, w₁, hw₁, rfl⟩; rcases h₂ with ⟨s₂, w₂, hw₂, rfl⟩
  refine ⟨s₁ ++ s₂, w₁ ++ w₂, fun pair hp => ?_, ?_⟩
  · rcases List.mem_append.mp hp with h | h <;> [exact hw₁ pair h; exact hw₂ pair h]
  · simp only [List.map_append, List.sum_append]; abel

/-- `InPureQuadMod σ Q` is closed under nonnegative scalar multiplication. -/
lemma inPureQuadMod_smul {σ : α → α} {Q : List (FreeStarPoly ℝ α)} {r : ℝ} (hr : 0 ≤ r)
    {p : FreeStarPoly ℝ α} (hp : InPureQuadMod σ Q p) :
    InPureQuadMod σ Q (r • p) := by
  rcases hp with ⟨s, w, hw, rfl⟩
  let c := Real.sqrt r
  have hcc : c * c = r := Real.mul_self_sqrt hr
  refine ⟨s.map (c • ·), w.map (fun pair => (pair.1, c • pair.2)), ?_, ?_⟩
  · intro pair hp; rcases List.mem_map.mp hp with ⟨o, ho, rfl⟩; exact hw o ho
  · clear hw
    have hs : ((s.map (c • ·)).map fun g => polyStar σ g * g).sum =
        r • (s.map fun g => polyStar σ g * g).sum := by
      induction s with
      | nil => simp
      | cons g gs ih =>
        simp only [List.map_cons, List.sum_cons, polyStar_smul, smul_mul_smul_comm, hcc,
          smul_add, ih]
    have hw_eq : ((w.map fun pair => (pair.1, c • pair.2)).map
        fun pair => polyStar σ pair.2 * pair.1 * pair.2).sum =
        r • (w.map fun pair => polyStar σ pair.2 * pair.1 * pair.2).sum := by
      induction w with
      | nil => simp
      | cons pair ws ih =>
        simp only [List.map_cons, List.sum_cons, polyStar_smul, smul_mul_assoc, mul_smul_comm,
          smul_smul, hcc, smul_add, ih]
    rw [hs, hw_eq, smul_add]

/-- Finite sum of elements in `InPureQuadMod σ Q` remains in `InPureQuadMod σ Q`. -/
lemma inPureQuadMod_finset_sum {ι : Type*} (σ : α → α) (Q : List (FreeStarPoly ℝ α))
    (t : Finset ι) (f : ι → FreeStarPoly ℝ α) (hf : ∀ i ∈ t, InPureQuadMod σ Q (f i)) :
    InPureQuadMod σ Q (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [inPureQuadMod_zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact inPureQuadMod_add (hf a (Finset.mem_insert_self a t))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- `InPureQuadMod σ Q` is closed under conjugation `p ↦ polyStar σ h * p * h`. -/
lemma inPureQuadMod_conj {σ : α → α} {Q : List (FreeStarPoly ℝ α)}
    {p : FreeStarPoly ℝ α} (hp : InPureQuadMod σ Q p) (h : FreeStarPoly ℝ α) :
    InPureQuadMod σ Q (polyStar σ h * p * h) := by
  rcases hp with ⟨s, w, hw, rfl⟩
  refine ⟨s.map (· * h), w.map (fun pair => (pair.1, pair.2 * h)), ?_, ?_⟩
  · intro pair hp; rcases List.mem_map.mp hp with ⟨o, ho, rfl⟩; exact hw o ho
  · clear hw
    have hs : ((s.map (· * h)).map fun g => polyStar σ g * g).sum =
        polyStar σ h * (s.map fun g => polyStar σ g * g).sum * h := by
      induction s with
      | nil => simp
      | cons g gs ih =>
        simp only [List.map_cons, List.sum_cons, polyStar_mul, mul_add, add_mul, ih, mul_assoc]
    have hw_eq : ((w.map fun pair => (pair.1, pair.2 * h)).map
        fun pair => polyStar σ pair.2 * pair.1 * pair.2).sum =
        polyStar σ h * (w.map fun pair => polyStar σ pair.2 * pair.1 * pair.2).sum * h := by
      induction w with
      | nil => simp
      | cons pair ws ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [ih, polyStar_mul, mul_add, add_mul]
        simp only [mul_assoc]
    rw [hs, hw_eq, mul_add, add_mul]

/-- Every member of `InPureQuadMod σ Q` is symmetric (`IsSymPoly σ`) when all `q ∈ Q` are. -/
lemma inPureQuadMod_isSymPoly {σ : α → α} (hσ : Function.Involutive σ)
    {Q : List (FreeStarPoly ℝ α)} (hQ_sym : ∀ q ∈ Q, IsSymPoly σ q)
    {p : FreeStarPoly ℝ α} (hp : InPureQuadMod σ Q p) : IsSymPoly σ p := by
  rcases hp with ⟨s, w, hw, rfl⟩
  unfold IsSymPoly; rw [polyStar_add]; congr 1
  · induction s with
    | nil => simp
    | cons g gs ih =>
      simp only [List.map_cons, List.sum_cons, polyStar_add, polyStar_mul, polyStar_invol hσ, ih]
  · induction w with
    | nil => simp
    | cons pair ws ih =>
      simp only [List.map_cons, List.sum_cons, polyStar_add, polyStar_mul, polyStar_invol hσ]
      rw [hQ_sym pair.1 (hw pair List.mem_cons_self), mul_assoc,
        ih fun x hx => hw x (List.mem_cons_of_mem _ hx)]

/-- Every member of `InPureQuadMod σ Q` evaluates nonnegatively on every `X ∈ OpDomain σ Q X`. -/
lemma opInner_nonneg_of_inPureQuadMod {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {σ : α → α} {Q : List (FreeStarPoly ℝ α)} {X : α → (H →L[ℝ] H)}
    (hX : OpDomain σ Q X) {p : FreeStarPoly ℝ α} (hp : InPureQuadMod σ Q p) (h : H) :
    0 ≤ inner ℝ (evalOp X p h) h := by
  rcases hp with ⟨s, w, hw, rfl⟩
  rw [evalOp, map_add, _root_.add_apply, inner_add_left]
  refine add_nonneg (opInner_nonneg_of_isSOHS hX.1 ⟨s, rfl⟩ h) ?_
  induction w with
  | nil => simp
  | cons pair ws ih =>
    simp only [List.map_cons, List.sum_cons, map_add, _root_.add_apply, inner_add_left]
    refine add_nonneg ?_ (ih fun x hx => hw x (List.mem_cons_of_mem _ hx))
    have hmul : evalAlg X (polyStar σ pair.2 * pair.1 * pair.2) h =
        evalOp X (polyStar σ pair.2) (evalOp X pair.1 (evalOp X pair.2 h)) := by
      simp only [evalOp, map_mul]; rfl
    rw [hmul, evalOp_polyStar hX.1, ContinuousLinearMap.adjoint_inner_left]
    exact hX.2 pair.1 (hw pair List.mem_cons_self) (evalOp X pair.2 h)

/-- Single-step Archimedean word bound: `R • (f^* f) - (x_a * f)^* (x_a * f) ∈ M_Q`. -/
lemma pureQuadMod_step_bound [Fintype α] [DecidableEq α] {σ : α → α}
    {Q : List (FreeStarPoly ℝ α)} {R : ℝ}
    (hArch : InPureQuadMod σ Q (freeC R - ∑ b : α, polyStar σ (freeX b) * freeX b))
    (a : α) (f : FreeStarPoly ℝ α) :
    InPureQuadMod σ Q
      (R • (polyStar σ f * f) - polyStar σ (freeX a * f) * (freeX a * f)) := by
  have h1 := inPureQuadMod_conj hArch f
  have h2 := inPureQuadMod_finset_sum σ Q (Finset.univ.erase a) _ fun b _ =>
    inPureQuadMod_star_mul_self σ Q (freeX b * f)
  have hadd := inPureQuadMod_add h1 h2
  have hid :
      polyStar σ f * (freeC R - ∑ b : α, polyStar σ (freeX b) * freeX b) * f +
          ∑ b ∈ Finset.univ.erase a, polyStar σ (freeX b * f) * (freeX b * f) =
        R • (polyStar σ f * f) - polyStar σ (freeX a * f) * (freeX a * f) := by
    have hsplit : ∑ b : α, polyStar σ (freeX b * f) * (freeX b * f) =
        polyStar σ (freeX a * f) * (freeX a * f) +
          ∑ b ∈ Finset.univ.erase a, polyStar σ (freeX b * f) * (freeX b * f) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
    have hsum_conj : polyStar σ f * (∑ b : α, polyStar σ (freeX b) * freeX b) * f =
        ∑ b : α, polyStar σ (freeX b * f) * (freeX b * f) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ => by simp only [polyStar_mul, mul_assoc]
    have hR : polyStar σ f * freeC R * f = R • (polyStar σ f * f) := by
      rw [freeC_eq_algebraMap, mul_assoc, Algebra.commutes, ← mul_assoc, Algebra.smul_def,
        Algebra.commutes]
    rw [mul_sub, sub_mul, hR, hsum_conj, hsplit]; abel
  rwa [hid] at hadd

/-- Archimedean word bound: for every word `w`, `R ^ |w| - w^* w ∈ M_Q`. -/
lemma pureQuadMod_word_bound [Fintype α] [DecidableEq α] {σ : α → α}
    {Q : List (FreeStarPoly ℝ α)} {R : ℝ} (hR : 0 ≤ R)
    (hArch : InPureQuadMod σ Q (freeC R - ∑ b : α, polyStar σ (freeX b) * freeX b))
    (w : FreeMonoid α) :
    InPureQuadMod σ Q
      (freeC (R ^ w.toList.length) -
        polyStar σ (freeMon w : FreeStarPoly ℝ α) * (freeMon w : FreeStarPoly ℝ α)) := by
  induction w using FreeMonoid.recOn with
  | one =>
    have h0 : freeC (R ^ (1 : FreeMonoid α).toList.length) -
        polyStar σ (freeMon (1 : FreeMonoid α) : FreeStarPoly ℝ α) *
          (freeMon (1 : FreeMonoid α) : FreeStarPoly ℝ α) = 0 := by
      simp [freeMon_one, ← MonoidAlgebra.one_def, freeC_eq_algebraMap]
    rw [h0]; exact inPureQuadMod_zero σ Q
  | of_mul a ws ih =>
    have hadd := inPureQuadMod_add (inPureQuadMod_smul hR ih)
      (pureQuadMod_step_bound hArch a (freeMon ws : FreeStarPoly ℝ α))
    have hlen : (FreeMonoid.of a * ws).toList.length = ws.toList.length + 1 := by
      simp [FreeMonoid.toList_mul]
    have hid :
        R • (freeC (R ^ ws.toList.length) -
            polyStar σ (freeMon ws : FreeStarPoly ℝ α) * (freeMon ws : FreeStarPoly ℝ α)) +
          (R • (polyStar σ (freeMon ws : FreeStarPoly ℝ α) * (freeMon ws : FreeStarPoly ℝ α)) -
            polyStar σ (freeX a * (freeMon ws : FreeStarPoly ℝ α)) *
              (freeX a * (freeMon ws : FreeStarPoly ℝ α))) =
          freeC (R ^ (FreeMonoid.of a * ws).toList.length) -
            polyStar σ (freeMon (FreeMonoid.of a * ws) : FreeStarPoly ℝ α) *
              (freeMon (FreeMonoid.of a * ws) : FreeStarPoly ℝ α) := by
      rw [smul_sub, hlen, pow_succ', freeMon_mul, freeMon_of,
        show R • (freeC (R ^ ws.toList.length) : FreeStarPoly ℝ α) =
          freeC (R * R ^ ws.toList.length) by simp only [freeC_eq_algebraMap, Algebra.smul_def, map_mul]]
      abel
    rwa [hid] at hadd

/-- Order-unit property for Archimedean `M_Q` on symmetric polynomials `SymPoly ℝ α σ`:
for every symmetric `y`, there exists `r ≥ 0` with `freeC r + y ∈ M_Q`. -/
lemma pureQuadMod_orderUnit [Fintype α] [DecidableEq α] {σ : α → α}
    (_hσ : Function.Involutive σ) {Q : List (FreeStarPoly ℝ α)} {R : ℝ} (hR : 0 ≤ R)
    (hArch : InPureQuadMod σ Q (freeC R - ∑ b : α, polyStar σ (freeX b) * freeX b))
    {y : FreeStarPoly ℝ α} (hy : IsSymPoly σ y) :
    ∃ r : ℝ, 0 ≤ r ∧ InPureQuadMod σ Q (freeC r + y) := by
  classical
  have hy_decomp : y = ∑ w ∈ y.coeff.support, (y.coeff w / 2) •
      ((freeMon w : FreeStarPoly ℝ α) + polyStar σ (freeMon w : FreeStarPoly ℝ α)) := by
    have hbase := freeStarPoly_eq_sum_support y
    have hstar : polyStar σ y = ∑ w ∈ y.coeff.support, y.coeff w • polyStar σ (freeMon w : FreeStarPoly ℝ α) := by
      conv_lhs => rw [hbase]
      rw [polyStar_finset_sum]
      exact Finset.sum_congr rfl fun w _ => polyStar_smul σ _ _
    have hy2 : y = (1 / 2 : ℝ) • (y + polyStar σ y) := by
      rw [hy, ← two_smul ℝ y, smul_smul]; norm_num
    have hadd_eq : y + polyStar σ y = ∑ w ∈ y.coeff.support,
        y.coeff w • ((freeMon w : FreeStarPoly ℝ α) + polyStar σ (freeMon w : FreeStarPoly ℝ α)) := by
      rw [congrArg₂ (· + ·) hbase hstar, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => (smul_add _ _ _).symm
    conv_lhs => rw [hy2, hadd_eq, Finset.smul_sum]
    exact Finset.sum_congr rfl fun w _ => by rw [smul_smul]; congr 1; ring
  have hterm : ∀ w : FreeMonoid α, ∀ c : ℝ, InPureQuadMod σ Q
      (freeC (|c| * (1 + R ^ w.toList.length)) +
        c • ((freeMon w : FreeStarPoly ℝ α) + polyStar σ (freeMon w : FreeStarPoly ℝ α))) := by
    intro w c
    let sgn : ℝ := if 0 ≤ c then 1 else -1
    have hsgn_sq : sgn * sgn = 1 := by by_cases hc : 0 ≤ c <;> simp [sgn, hc]
    have hsgn_abs : |c| * sgn = c := by
      by_cases hc : 0 ≤ c
      · simp [sgn, hc, abs_of_nonneg hc]
      · simp [sgn, hc, abs_of_neg (lt_of_not_ge hc)]
    have hadd := inPureQuadMod_add
      (inPureQuadMod_smul (abs_nonneg c)
        (inPureQuadMod_star_mul_self σ Q (1 + sgn • (freeMon w : FreeStarPoly ℝ α))))
      (inPureQuadMod_smul (abs_nonneg c) (pureQuadMod_word_bound hR hArch w))
    have hid :
        |c| • (polyStar σ (1 + sgn • (freeMon w : FreeStarPoly ℝ α)) *
            (1 + sgn • (freeMon w : FreeStarPoly ℝ α))) +
          |c| • (freeC (R ^ w.toList.length) -
            polyStar σ (freeMon w : FreeStarPoly ℝ α) * (freeMon w : FreeStarPoly ℝ α)) =
          freeC (|c| * (1 + R ^ w.toList.length)) +
            c • ((freeMon w : FreeStarPoly ℝ α) + polyStar σ (freeMon w : FreeStarPoly ℝ α)) := by
      have hsq : polyStar σ (1 + sgn • (freeMon w : FreeStarPoly ℝ α)) *
            (1 + sgn • (freeMon w : FreeStarPoly ℝ α)) =
          freeC 1 + sgn • ((freeMon w : FreeStarPoly ℝ α) + polyStar σ (freeMon w : FreeStarPoly ℝ α)) +
            polyStar σ (freeMon w : FreeStarPoly ℝ α) * (freeMon w : FreeStarPoly ℝ α) := by
        simp only [polyStar_add, polyStar_one, polyStar_smul, add_mul, mul_add, one_mul, mul_one,
          smul_mul_assoc, mul_smul_comm, smul_smul, hsgn_sq, one_smul, smul_add,
          freeC_eq_algebraMap, map_one]; abel
      rw [hsq, smul_add, smul_add, smul_sub, smul_smul, hsgn_abs]
      simp only [freeC_eq_algebraMap, Algebra.smul_def, map_mul, map_add, map_one, mul_add, mul_one]
      abel
    rwa [hid] at hadd
  let r0 := ∑ w ∈ y.coeff.support, |y.coeff w / 2| * (1 + R ^ w.toList.length)
  let S0 : FreeStarPoly ℝ α :=
    ∑ w ∈ y.coeff.support, freeC (|y.coeff w / 2| * (1 + R ^ w.toList.length))
  have hr0_nonneg : 0 ≤ r0 :=
    Finset.sum_nonneg fun w _ => mul_nonneg (abs_nonneg _) (add_nonneg zero_le_one (pow_nonneg hR _))
  have hC0 : freeC r0 = S0 := by simp only [r0, S0, freeC_eq_algebraMap, map_sum]
  have hid0 : freeC r0 + y = ∑ w ∈ y.coeff.support,
      (freeC (|y.coeff w / 2| * (1 + R ^ w.toList.length)) +
        (y.coeff w / 2) • ((freeMon w : FreeStarPoly ℝ α) + polyStar σ (freeMon w : FreeStarPoly ℝ α))) := by
    calc freeC r0 + y = S0 + y := by rw [hC0]
      _ = S0 + ∑ w ∈ y.coeff.support, (y.coeff w / 2) •
          ((freeMon w : FreeStarPoly ℝ α) + polyStar σ (freeMon w : FreeStarPoly ℝ α)) :=
        congrArg (S0 + ·) hy_decomp
      _ = _ := (Finset.sum_add_distrib).symm
  refine ⟨r0, hr0_nonneg, ?_⟩
  rw [hid0]; exact inPureQuadMod_finset_sum σ Q _ _ fun w _ => hterm w (y.coeff w / 2)

/-- Wrapper vector type for the pre-inner-product GNS quotient and completion. -/
private structure GNSVec (α : Type) where
  raw : FreeStarPoly ℝ α

private lemma GNSVec.ext {α : Type} {u v : GNSVec α} (h : u.raw = v.raw) : u = v := by
  cases u; cases v; congr

private noncomputable instance {α : Type} : Zero (GNSVec α) := ⟨⟨0⟩⟩
private noncomputable instance {α : Type} : Add (GNSVec α) := ⟨fun u v => ⟨u.raw + v.raw⟩⟩
private noncomputable instance {α : Type} : Neg (GNSVec α) := ⟨fun u => ⟨-u.raw⟩⟩
private noncomputable instance {α : Type} : Sub (GNSVec α) := ⟨fun u v => ⟨u.raw - v.raw⟩⟩
private noncomputable instance {α : Type} : SMul ℝ (GNSVec α) := ⟨fun r u => ⟨r • u.raw⟩⟩

private noncomputable instance {α : Type} : AddCommGroup (GNSVec α) where
  add_assoc a b c := GNSVec.ext (add_assoc _ _ _)
  zero_add a := GNSVec.ext (zero_add _)
  add_zero a := GNSVec.ext (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := GNSVec.ext (neg_add_cancel _)
  add_comm a b := GNSVec.ext (add_comm _ _)
  sub_eq_add_neg a b := GNSVec.ext (sub_eq_add_neg _ _)

private noncomputable instance {α : Type} : Module ℝ (GNSVec α) where
  one_smul _a := GNSVec.ext (one_smul ℝ _)
  mul_smul _r _s _a := GNSVec.ext (mul_smul _r _s _)
  smul_zero _r := GNSVec.ext (smul_zero _)
  smul_add _r _a _b := GNSVec.ext (smul_add _r _ _)
  add_smul _r _s _a := GNSVec.ext (add_smul _r _s _)
  zero_smul _a := GNSVec.ext (zero_smul ℝ _)

/- Pre-inner-product core on `GNSVec α` induced by a positive symmetric functional `Φ`. -/
@[instance_reducible]
private noncomputable def gnsPreCore {α : Type} (σ : α → α) (hσ : Function.Involutive σ)
    (Φ : FreeStarPoly ℝ α →ₗ[ℝ] ℝ) (hΦ_sym : ∀ q, Φ (polyStar σ q) = Φ q)
    (hΦ_sq : ∀ g : FreeStarPoly ℝ α, 0 ≤ Φ (polyStar σ g * g)) :
    PreInnerProductSpace.Core ℝ (GNSVec α) where
  inner u v := Φ (polyStar σ u.raw * v.raw)
  conj_inner_symm u v := by
    change starRingEnd ℝ (Φ (polyStar σ v.raw * u.raw)) = Φ (polyStar σ u.raw * v.raw)
    rw [starRingEnd_apply, star_trivial, ← hΦ_sym, polyStar_mul, polyStar_invol hσ]
  re_inner_nonneg u := hΦ_sq u.raw
  add_left u v w := by
    change Φ (polyStar σ (u.raw + v.raw) * w.raw) = _
    rw [polyStar_add, add_mul, map_add]
  smul_left u v r := by
    change Φ (polyStar σ (r • u.raw) * v.raw) = starRingEnd ℝ r * Φ (polyStar σ u.raw * v.raw)
    rw [polyStar_smul, smul_mul_assoc, map_smul, smul_eq_mul, starRingEnd_apply, star_trivial]

/-- Hilbert-space GNS counterexample from any normalized functional `Φ : FreeStarPoly ℝ α →ₗ[ℝ] ℝ`
that is symmetric, nonnegative on `M_Q`, and negative on `p` (kept separate so `whnf` stays fast). -/
private lemma helton_mccullough04_gns_counterexample {α : Type} [Fintype α] [DecidableEq α]
    {σ : α → α} (hσ : Function.Involutive σ) {Q : List (FreeStarPoly ℝ α)}
    (hQ_sym : ∀ q ∈ Q, IsSymPoly σ q) {R : ℝ} (hR : 0 ≤ R)
    (hArch : InPureQuadMod σ Q (freeC R - ∑ b : α, polyStar σ (freeX b) * freeX b))
    {p : FreeStarPoly ℝ α} (Φ : FreeStarPoly ℝ α →ₗ[ℝ] ℝ)
    (hΦ_sym : ∀ q, Φ (polyStar σ q) = Φ q) (hΦ_one : Φ 1 = 1) (hΦ_p : Φ p < 0)
    (hΦ_Q : ∀ m, InPureQuadMod σ Q m → 0 ≤ Φ m) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (X : α → (H →L[ℝ] H)),
      OpDomain σ Q X ∧ ∃ h : H, h ≠ 0 ∧ inner ℝ (evalOp X p h) h < 0 := by
  let core := gnsPreCore σ hσ Φ hΦ_sym fun g => hΦ_Q _ (inPureQuadMod_star_mul_self σ Q g)
  let _ : SeminormedAddCommGroup (GNSVec α) :=
    @InnerProductSpace.Core.toSeminormedAddCommGroup ℝ (GNSVec α) _ _ _ core
  let _ : InnerProductSpace ℝ (GNSVec α) := InnerProductSpace.ofCore core
  let H := UniformSpace.Completion (SeparationQuotient (GNSVec α))
  let mkH : FreeStarPoly ℝ α → H := fun u => ↑(SeparationQuotient.mk (GNSVec.mk u))
  let mulLeftLM (a : α) : GNSVec α →ₗ[ℝ] GNSVec α :=
    { toFun := fun u => ⟨freeX a * u.raw⟩
      map_add' := fun u v => GNSVec.ext (mul_add _ _ _)
      map_smul' := fun r u => GNSVec.ext (mul_smul_comm r _ _) }
  have hinner_eval : ∀ u v : GNSVec α, inner ℝ u v = Φ (polyStar σ u.raw * v.raw) := fun _ _ => rfl
  have hbound : ∀ (a : α) (u : GNSVec α), ‖mulLeftLM a u‖ ≤ Real.sqrt R * ‖u‖ := by
    intro a u
    have hstep := hΦ_Q _ (pureQuadMod_step_bound hArch a u.raw)
    rw [map_sub, map_smul, smul_eq_mul] at hstep
    have hlhs : ‖mulLeftLM a u‖ ^ 2 = Φ (polyStar σ (freeX a * u.raw) * (freeX a * u.raw)) := by
      rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real]; rfl
    have hu_sq : ‖u‖ ^ 2 = Φ (polyStar σ u.raw * u.raw) := by
      rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real]; rfl
    have hsq_le : ‖mulLeftLM a u‖ ^ 2 ≤ (Real.sqrt R * ‖u‖) ^ 2 := by
      rw [hlhs, mul_pow, Real.sq_sqrt hR, hu_sq]; linarith
    exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      (by simpa [sq] using hsq_le)
  let clmPre (a : α) : GNSVec α →L[ℝ] GNSVec α := (mulLeftLM a).mkContinuous (Real.sqrt R) (hbound a)
  let toH : GNSVec α →L[ℝ] H :=
    (UniformSpace.Completion.toComplL : SeparationQuotient (GNSVec α) →L[ℝ] H).comp
      (SeparationQuotient.mkCLM ℝ (GNSVec α))
  let liftQuot (a : α) : SeparationQuotient (GNSVec α) →L[ℝ] H :=
    SeparationQuotient.liftCLM (toH.comp (clmPre a)) fun _ _ huv =>
      (huv.map (toH.comp (clmPre a)).continuous).eq
  let X : α → (H →L[ℝ] H) := fun a => ContinuousLinearMap.fromCompletion (liftQuot a)
  have hX_mk : ∀ (a : α) (u : FreeStarPoly ℝ α), X a (mkH u) = mkH (freeX a * u) := fun a u => by
    dsimp only [mkH, X]
    rw [ContinuousLinearMap.fromCompletion_apply_coe]
    simp only [liftQuot, SeparationQuotient.liftCLM_mk, ContinuousLinearMap.comp_apply,
      clmPre, LinearMap.mkContinuous_apply]
    rfl
  have heval_mk : ∀ (r u : FreeStarPoly ℝ α), evalOp X r (mkH u) = mkH (r * u) := by
    intro r u; classical
    induction r using MonoidAlgebra.induction_linear with
    | zero => rw [evalOp, map_zero, _root_.zero_apply, zero_mul]; rfl
    | add r₁ r₂ ih₁ ih₂ =>
      change evalOp X (r₁ + r₂) (mkH u) = _
      rw [evalOp, map_add, _root_.add_apply]
      change evalOp X r₁ (mkH u) + evalOp X r₂ (mkH u) = _
      rw [ih₁, ih₂]
      dsimp only [mkH]
      rw [← UniformSpace.Completion.coe_add, ← SeparationQuotient.mk_add]
      congr 2; exact GNSVec.ext (add_mul r₁ r₂ u).symm
    | single w c =>
      have hsc : (MonoidAlgebra.single w c : FreeStarPoly ℝ α) =
          c • (freeMon w : FreeStarPoly ℝ α) := by simp [freeMon, MonoidAlgebra.smul_single]
      rw [hsc, evalOp, map_smul, _root_.smul_apply]
      have hmon : ∀ w' : FreeMonoid α,
          evalAlg X (freeMon w' : FreeStarPoly ℝ α) (mkH u) = mkH ((freeMon w' : FreeStarPoly ℝ α) * u) := by
        intro w'
        induction w' using FreeMonoid.recOn with
        | one => simp [freeMon_one]
        | of_mul a ws ih =>
          rw [freeMon_mul, freeMon_of, map_mul]
          change evalAlg X (freeX a) (evalAlg X (freeMon ws) (mkH u)) = _
          rw [evalAlg_freeX, ih, hX_mk, mul_assoc]
      rw [hmon w]
      change c • mkH ((freeMon w : FreeStarPoly ℝ α) * u) = mkH ((c • (freeMon w : FreeStarPoly ℝ α)) * u)
      dsimp only [mkH]; rw [← UniformSpace.Completion.coe_smul, ← SeparationQuotient.mk_smul]
      congr 2; exact GNSVec.ext (smul_mul_assoc c _ u).symm
  have hinner_mk : ∀ u v : FreeStarPoly ℝ α, inner ℝ (mkH u) (mkH v) = Φ (polyStar σ u * v) := by
    intro u v; dsimp only [mkH]; rw [UniformSpace.Completion.inner_coe, SeparationQuotient.inner_mk_mk]
    exact hinner_eval ⟨u⟩ ⟨v⟩
  have hX_star : IsOpStarTuple σ X := fun a =>
    (ContinuousLinearMap.eq_adjoint_iff (X (σ a)) (X a)).mpr fun x y =>
      UniformSpace.Completion.induction_on₂ x y
        (isClosed_eq
          (Continuous.inner ((X (σ a)).continuous.comp continuous_fst) continuous_snd)
          (Continuous.inner continuous_fst ((X a).continuous.comp continuous_snd)))
        fun q₁ q₂ => Quotient.ind₂ (fun ⟨u⟩ ⟨v⟩ => by
          change inner ℝ (X (σ a) (mkH u)) (mkH v) = inner ℝ (mkH u) (X a (mkH v))
          rw [hX_mk (σ a) u, hX_mk a v, hinner_mk, hinner_mk, polyStar_mul, polyStar_freeX, hσ a,
            mul_assoc]) q₁ q₂
  have hOpDom : OpDomain σ Q X :=
    ⟨hX_star, fun q hq h => UniformSpace.Completion.induction_on h
      (isClosed_le continuous_const (Continuous.inner (evalOp X q).continuous continuous_id))
      (SeparationQuotient.surjective_mk.forall.2 fun ⟨f⟩ => by
        change 0 ≤ inner ℝ (evalOp X q (mkH f)) (mkH f)
        rw [heval_mk, hinner_mk, polyStar_mul, hQ_sym q hq, mul_assoc, ← mul_assoc]
        exact hΦ_Q _ (inPureQuadMod_sandwich σ hq f))⟩
  let e₁ : H := mkH 1
  have he1_norm : inner ℝ e₁ e₁ = 1 := by rw [hinner_mk, polyStar_one, one_mul, hΦ_one]
  have he1_ne : e₁ ≠ 0 := fun h0 => by rw [h0, inner_zero_left] at he1_norm; linarith
  have hp_neg : inner ℝ (evalOp X p e₁) e₁ < 0 := by
    dsimp [e₁]; rw [heval_mk, hinner_mk, mul_one, mul_one, hΦ_sym]; exact hΦ_p
  exact ⟨H, inferInstance, inferInstance, inferInstance, X, hOpDom, e₁, he1_ne, hp_neg⟩

/-- Symmetrized extension functional on `FreeStarPoly ℝ α` from `SymPoly ℝ α σ →ₗ[ℝ] ℝ`. -/
private lemma exists_gns_functional_of_sym_ext {α : Type} {σ : α → α}
    (hσ : Function.Involutive σ) (g : SymPoly ℝ α σ →ₗ[ℝ] ℝ) :
    ∃ Φ : FreeStarPoly ℝ α →ₗ[ℝ] ℝ,
      (∀ q, Φ (polyStar σ q) = Φ q) ∧
      (∀ q (hq : IsSymPoly σ q), Φ q = g ⟨q, hq⟩) := by
  let symLM : FreeStarPoly ℝ α →ₗ[ℝ] SymPoly ℝ α σ :=
    { toFun := fun q => ⟨(1 / 2 : ℝ) • symmetrize σ q,
        Submodule.smul_mem _ _ (isSymPoly_symmetrize hσ q)⟩
      map_add' := fun a b => Subtype.ext (by
        change (1 / 2 : ℝ) • symmetrize σ (a + b) =
          (1 / 2 : ℝ) • symmetrize σ a + (1 / 2 : ℝ) • symmetrize σ b
        simp only [symmetrize, polyStar_add, smul_add]; abel)
      map_smul' := fun r q => Subtype.ext (by
        change (1 / 2 : ℝ) • symmetrize σ (r • q) = r • ((1 / 2 : ℝ) • symmetrize σ q)
        simp only [symmetrize, polyStar_smul, smul_add, smul_smul, mul_comm]) }
  refine ⟨g.comp symLM, fun q => ?_, fun q hq => ?_⟩
  · change g (symLM (polyStar σ q)) = g (symLM q)
    congr 1; exact Subtype.ext (by simp [symLM, symmetrize, polyStar_invol hσ, add_comm])
  · change g (symLM q) = g ⟨q, hq⟩
    congr 1; apply Subtype.ext
    change (1 / 2 : ℝ) • (q + polyStar σ q) = q
    rw [hq, ← two_smul ℝ q, smul_smul]; norm_num

/-- Helper: from any partial functional on `dom ⊆ SymPoly ℝ α σ` containing `1` (`f 1 = 1`),
nonnegative on `M_Q ∩ dom` and cofinal, produce a Hilbert-space representation `OpDomain σ Q X`
via `riesz_extension` + GNS construction with `(evalOp X q_neg) < 0` on a nonzero vector. -/
private lemma riesz_gns_counterexample_of_partial {α : Type} [Fintype α] [DecidableEq α]
    {σ : α → α} (hσ : Function.Involutive σ) {Q : List (FreeStarPoly ℝ α)}
    (hQ_sym : ∀ q ∈ Q, IsSymPoly σ q) {R : ℝ} (hR : 0 ≤ R)
    (hArch_R : InPureQuadMod σ Q (freeC R - ∑ b : α, polyStar σ (freeX b) * freeX b))
    {q_neg : FreeStarPoly ℝ α} (hq_sym : IsSymPoly σ q_neg)
    (dom : Submodule ℝ (SymPoly ℝ α σ)) (f : dom →ₗ[ℝ] ℝ)
    (h1_mem : (⟨1, polyStar_one σ⟩ : SymPoly ℝ α σ) ∈ dom) (hf_1 : f ⟨⟨1, polyStar_one σ⟩, h1_mem⟩ = 1)
    (hq_mem : (⟨q_neg, hq_sym⟩ : SymPoly ℝ α σ) ∈ dom)
    (hf_q : f ⟨⟨q_neg, hq_sym⟩, hq_mem⟩ < 0)
    (hnonneg : ∀ x : dom, InPureQuadMod σ Q x.1.1 → 0 ≤ f x)
    (hcofinal : ∀ y : SymPoly ℝ α σ, ∃ x : dom, InPureQuadMod σ Q (x.1.1 + y.1)) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (X : α → (H →L[ℝ] H)),
      OpDomain σ Q X ∧ ∃ h : H, h ≠ 0 ∧ inner ℝ (evalOp X q_neg h) h < 0 := by
  let s : PointedCone ℝ (SymPoly ℝ α σ) :=
    { carrier := { y | InPureQuadMod σ Q y.1 }
      zero_mem' := inPureQuadMod_zero σ Q
      smul_mem' := fun c _ hy => inPureQuadMod_smul c.2 hy
      add_mem' := fun hx hy => inPureQuadMod_add hx hy }
  let fp : SymPoly ℝ α σ →ₗ.[ℝ] ℝ := { domain := dom, toFun := f }
  obtain ⟨g, hg_ext, hg_cone⟩ := riesz_extension s fp (fun x hx => hnonneg x hx) hcofinal
  obtain ⟨Φ, hΦ_sym, hΦ_sub⟩ := exists_gns_functional_of_sym_ext hσ g
  have hΦ_one : Φ 1 = 1 := by
    rw [hΦ_sub 1 (polyStar_one σ), hg_ext ⟨⟨1, polyStar_one σ⟩, h1_mem⟩]
    exact hf_1
  have hΦ_q : Φ q_neg < 0 := by
    rw [hΦ_sub q_neg hq_sym, hg_ext ⟨⟨q_neg, hq_sym⟩, hq_mem⟩]
    exact hf_q
  have hΦ_Q : ∀ m, InPureQuadMod σ Q m → 0 ≤ Φ m := fun m hm => by
    have hm_sym := inPureQuadMod_isSymPoly hσ hQ_sym hm
    rw [hΦ_sub m hm_sym]; exact hg_cone ⟨m, hm_sym⟩ hm
  exact helton_mccullough04_gns_counterexample hσ hQ_sym hR hArch_R Φ hΦ_sym hΦ_one hΦ_q hΦ_Q

/-- Helper: whenever `-1 ∉ InPureQuadMod σ Q` under Archimedean `Q`, Riesz extension on
`span ℝ {1}` builds a nontrivial Hilbert space `H` and `X ∈ OpDomain σ Q X`. -/
private lemma exists_nontrivial_opDomain_of_neg_one_not_mem {α : Type} [Fintype α] [DecidableEq α]
    {σ : α → α} (hσ : Function.Involutive σ) {Q : List (FreeStarPoly ℝ α)}
    (hQ_sym : ∀ q ∈ Q, IsSymPoly σ q) {R : ℝ} (hR : 0 ≤ R)
    (hArch_R : InPureQuadMod σ Q (freeC R - ∑ b : α, polyStar σ (freeX b) * freeX b))
    (hneg1 : ¬ InPureQuadMod σ Q (-1)) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (X : α → (H →L[ℝ] H)), OpDomain σ Q X ∧ Nontrivial H := by
  classical
  let oneSym : SymPoly ℝ α σ := ⟨1, polyStar_one σ⟩
  let negOneSym : SymPoly ℝ α σ := ⟨-1, show IsSymPoly σ (-1) by unfold IsSymPoly; rw [polyStar_neg, polyStar_one]⟩
  let p₀ : Submodule ℝ (SymPoly ℝ α σ) := Submodule.span ℝ {oneSym}
  let coordOne : SymPoly ℝ α σ → ℝ := fun x =>
    if h : x ∈ p₀ then Classical.choose (Submodule.mem_span_singleton.mp h) else 0
  have hcoord_spec : ∀ a : ℝ, ∀ x : p₀, x.1 = a • oneSym → a = coordOne x.1 := by
    intro a x hax
    have hmem : x.1 ∈ p₀ := x.2
    have hch := Classical.choose_spec (Submodule.mem_span_singleton.mp hmem)
    dsimp only [coordOne]; simp only [hmem, ↓reduceDIte]
    have heq : (Classical.choose (Submodule.mem_span_singleton.mp hmem) - a) •
        (1 : FreeStarPoly ℝ α) = 0 := by
      simpa [oneSym, sub_smul, sub_eq_zero] using congrArg Subtype.val (hch.trans hax)
    by_contra hne
    have hsub0 : Classical.choose (Submodule.mem_span_singleton.mp hmem) - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have h1 : (1 : FreeStarPoly ℝ α) = 0 := by
      simpa [smul_smul, inv_mul_cancel₀ hsub0] using
        congrArg ((Classical.choose (Submodule.mem_span_singleton.mp hmem) - a)⁻¹ • ·) heq
    have hc0 : (1 : FreeStarPoly ℝ α).coeff (1 : FreeMonoid α) = 0 := by rw [h1]; rfl
    have hc1 : (1 : FreeStarPoly ℝ α).coeff (1 : FreeMonoid α) = 1 := by simp [MonoidAlgebra.one_def]
    linarith
  let f : p₀ →ₗ[ℝ] ℝ :=
    { toFun := fun x => coordOne x.1
      map_add' := fun x y => by
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp x.2
        obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp y.2
        have hxy : (x + y).1 = (a + b) • oneSym := by change x.1 + y.1 = _; rw [← ha, ← hb, add_smul]
        rw [← hcoord_spec (a + b) (x + y) hxy, ← hcoord_spec a x ha.symm, ← hcoord_spec b y hb.symm]
      map_smul' := fun r x => by
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp x.2
        have hrx : (r • x).1 = (r * a) • oneSym := by change r • x.1 = _; rw [← ha, mul_smul]
        rw [RingHom.id_apply, ← hcoord_spec (r * a) (r • x) hrx, ← hcoord_spec a x ha.symm]; rfl }
  have h1m : oneSym ∈ p₀ := Submodule.subset_span (Set.mem_singleton _)
  have hnm : negOneSym ∈ p₀ :=
    Submodule.mem_span_singleton.mpr ⟨-1, Subtype.ext (by simp [oneSym, negOneSym])⟩
  obtain ⟨H, _, _, _, X, hX_dom, h, hne, _⟩ := riesz_gns_counterexample_of_partial hσ hQ_sym hR
    hArch_R negOneSym.2 p₀ f h1m (hcoord_spec 1 ⟨oneSym, h1m⟩ (by simp)).symm hnm
    (by change coordOne negOneSym < 0
        rw [← hcoord_spec (-1) ⟨negOneSym, hnm⟩ (Subtype.ext (by simp [oneSym, negOneSym]))]; norm_num)
    (fun x hx => by
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp x.2
      rw [show f x = a from (hcoord_spec a x ha.symm).symm]
      by_contra! ha_neg
      have hm : InPureQuadMod σ Q (a • (1 : FreeStarPoly ℝ α)) := by simpa [← ha, oneSym] using hx
      have hs := inPureQuadMod_smul (inv_nonneg.mpr (neg_pos.mpr ha_neg).le) hm
      rw [smul_smul, show (-a)⁻¹ * a = -1 by field_simp [ha_neg.ne], neg_one_smul] at hs
      exact hneg1 hs)
    (fun y => by
      obtain ⟨r, _, hr⟩ := pureQuadMod_orderUnit hσ hR hArch_R y.2
      exact ⟨⟨r • oneSym, Submodule.smul_mem _ _ h1m⟩,
        by simpa [oneSym, freeC_eq_algebraMap, Algebra.smul_def] using hr⟩)
  exact ⟨H, inferInstance, inferInstance, inferInstance, X, hX_dom, ⟨⟨h, 0, hne⟩⟩⟩

/-- Non-emptiness vs. `-1 ∈ M_Q` dichotomy under Archimedean hypothesis:
every Hilbert-space domain `OpDomain σ Q X` collapses (`Subsingleton H`) iff `-1 ∈ M_Q`. -/
theorem opDomain_subsingleton_iff_neg_one_mem {α : Type} [Fintype α] [DecidableEq α]
    {σ : α → α} (hσ : Function.Involutive σ) {Q : List (FreeStarPoly ℝ α)}
    (hQ_sym : ∀ q ∈ Q, IsSymPoly σ q) (hArch : IsArchimedean σ Q) :
    (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (X : α → (H →L[ℝ] H)), OpDomain σ Q X → Subsingleton H) ↔
      InPureQuadMod σ Q (-1) := by
  constructor
  · intro hsub; by_contra hnot
    rcases hArch with ⟨R, hR, hArch_R⟩
    obtain ⟨H, _, _, _, X, hX_dom, _⟩ :=
      exists_nontrivial_opDomain_of_neg_one_not_mem hσ hQ_sym hR hArch_R hnot
    exact (not_subsingleton H) (hsub H X hX_dom)
  · intro hneg1 H _ _ _ X hX_dom
    refine ⟨fun a b => ?_⟩
    have hzero : ∀ v : H, v = 0 := fun v => by
      have hnn := opInner_nonneg_of_inPureQuadMod hX_dom hneg1 v
      rw [evalOp, map_neg, map_one, _root_.neg_apply, one_apply_eq_self, inner_neg_left] at hnn
      have hsq : ‖v‖ ^ 2 = inner ℝ v v := by
        rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg ‖v‖]))
    rw [hzero a, hzero b]

/-- **Helton–McCullough ('04) Archimedean Non-Commutative Positivstellensatz (`Trans. AMS '04`,
`doi:10.1090/S0002-9947-04-03433-6`)**:
under `IsArchimedean σ Q` and `∀ q ∈ Q, IsSymPoly σ q`, every symmetric `p` satisfying
`0 ≤ ⟨p(X) h, h⟩` on all Hilbert-space `*-`tuples in `OpDomain σ Q X` satisfies
`p + freeC ε ∈ M_Q` (without `q_i q_j` cross-products) for all `ε > 0`. -/
theorem helton_mccullough04_archimedean_positivstellensatz {α : Type} [Fintype α] [DecidableEq α]
    {σ : α → α} (hσ : Function.Involutive σ) {Q : List (FreeStarPoly ℝ α)}
    (hQ_sym : ∀ q ∈ Q, IsSymPoly σ q) (hArch : IsArchimedean σ Q)
    {p : FreeStarPoly ℝ α} (hp_sym : IsSymPoly σ p)
    (hpos : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (X : α → (H →L[ℝ] H)), OpDomain σ Q X → ∀ h : H, 0 ≤ inner ℝ (evalOp X p h) h) :
    ∀ ε : ℝ, 0 < ε → InPureQuadMod σ Q (p + freeC ε) := by
  classical
  intro ε hε; rcases hArch with ⟨R, hR, hArch_R⟩
  by_cases hneg1 : InPureQuadMod σ Q (-1)
  · obtain ⟨r, hr, hru⟩ := pureQuadMod_orderUnit hσ hR hArch_R
      (show IsSymPoly σ (p + freeC ε) by unfold IsSymPoly; rw [polyStar_add, hp_sym, polyStar_freeC])
    have hadd := inPureQuadMod_add hru (inPureQuadMod_smul hr hneg1)
    have hid : freeC r + (p + freeC ε) + r • (-1 : FreeStarPoly ℝ α) = p + freeC ε := by
      simp only [freeC_eq_algebraMap, Algebra.smul_def, mul_neg, mul_one]; abel
    rwa [hid] at hadd
  · by_contra hnot
    let S : Set ℝ := { t : ℝ | InPureQuadMod σ Q (p + freeC t) }
    have hS_ne : S.Nonempty := by
      obtain ⟨r, _, hr⟩ := pureQuadMod_orderUnit hσ hR hArch_R hp_sym
      exact ⟨r, by simpa [S, add_comm] using hr⟩
    have hS_bdd : BddBelow S := by
      have hneg_p : IsSymPoly σ (-p) := by unfold IsSymPoly; rw [polyStar_neg, hp_sym]
      obtain ⟨r, _, hr⟩ := pureQuadMod_orderUnit hσ hR hArch_R hneg_p
      refine ⟨-r, fun t ht => ?_⟩; by_contra! hlt
      have hsum := inPureQuadMod_add ht hr
      have hsum' : InPureQuadMod σ Q (freeC (t + r)) := by
        have hid : p + freeC t + (freeC r + -p) = freeC (t + r) := by
          simp [freeC_eq_algebraMap, map_add]; abel
        rwa [hid] at hsum
      have htr_pos : t + r ≠ 0 := by linarith
      have hs := inPureQuadMod_smul (inv_nonneg.mpr (by linarith : 0 ≤ -(t + r))) hsum'
      rw [freeC_eq_algebraMap, Algebra.smul_def, ← map_mul,
        show (-(t + r))⁻¹ * (t + r) = -1 by field_simp [htr_pos], map_neg, map_one] at hs
      exact hneg1 hs
    let t₀ : ℝ := sInf S
    have hε_le_t0 : ε ≤ t₀ := by
      refine le_csInf hS_ne fun t ht => ?_; by_contra! hlt
      have hadd := inPureQuadMod_add ht (inPureQuadMod_freeC σ Q (show 0 ≤ ε - t by linarith))
      rw [show p + freeC t + freeC (ε - t) = p + freeC ε by
        simp only [freeC_eq_algebraMap, ← map_add, add_assoc]; ring_nf] at hadd
      exact hnot hadd
    let oneSym : SymPoly ℝ α σ := ⟨1, polyStar_one σ⟩
    let pSym : SymPoly ℝ α σ := ⟨p, hp_sym⟩
    by_cases hp_in_span : pSym ∈ Submodule.span ℝ {oneSym}
    · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hp_in_span
      have hp_eq : p = freeC c := by
        simpa [oneSym, pSym, freeC_eq_algebraMap, Algebra.smul_def] using (congrArg Subtype.val hc).symm
      have hcε_neg : c + ε < 0 := by
        by_contra! hge; apply hnot
        rw [show p + freeC ε = freeC (c + ε) by rw [hp_eq]; simp [freeC_eq_algebraMap, map_add]]
        exact inPureQuadMod_freeC σ Q hge
      obtain ⟨H, _, _, _, X, hX_dom, hnt⟩ :=
        exists_nontrivial_opDomain_of_neg_one_not_mem hσ hQ_sym hR hArch_R hneg1
      obtain ⟨u, v, huv⟩ := hnt.exists_pair_ne
      let w : H := u - v
      have hquad := hpos H X hX_dom w
      have hw_pos : 0 < inner ℝ w w := by
        have hsq : ‖w‖ ^ 2 = inner ℝ w w := by
          rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real]
        rw [← hsq]; exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr huv))
      have hc1 : (algebraMap ℝ (H →L[ℝ] H) c) = c • (1 : H →L[ℝ] H) := by
        rw [Algebra.smul_def, mul_one]
      rw [hp_eq, evalOp, evalAlg_freeC, hc1, _root_.smul_apply, one_apply_eq_self, inner_smul_left,
        starRingEnd_apply, star_trivial] at hquad
      nlinarith
    · have hlin_uniq : ∀ (a₁ b₁ a₂ b₂ : ℝ),
          a₁ • oneSym + b₁ • pSym = a₂ • oneSym + b₂ • pSym → a₁ = a₂ ∧ b₁ = b₂ := by
        intro a₁ b₁ a₂ b₂ heq
        have hb : (b₁ - b₂) • pSym = (a₂ - a₁) • oneSym := by
          calc
            (b₁ - b₂) • pSym = (a₁ • oneSym + b₁ • pSym) - a₁ • oneSym - b₂ • pSym := by module
            _ = (a₂ • oneSym + b₂ • pSym) - a₁ • oneSym - b₂ • pSym := by rw [heq]
            _ = (a₂ - a₁) • oneSym := by module
        have hb0 : b₁ = b₂ := by
          by_contra hne; apply hp_in_span; rw [Submodule.mem_span_singleton]
          refine ⟨(b₁ - b₂)⁻¹ * (a₂ - a₁), ?_⟩
          simpa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne)] using
            (congrArg ((b₁ - b₂)⁻¹ • ·) hb).symm
        subst hb0
        have ha : (a₁ - a₂) • (1 : FreeStarPoly ℝ α) = 0 := by
          simpa [oneSym, sub_smul, sub_eq_zero] using congrArg Subtype.val heq
        have ha0 : a₁ = a₂ := by
          by_contra hne
          have h1 : (1 : FreeStarPoly ℝ α) = 0 := by
            simpa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne)] using
              congrArg ((a₁ - a₂)⁻¹ • ·) ha
          have hc0 : (1 : FreeStarPoly ℝ α).coeff (1 : FreeMonoid α) = 0 := by rw [h1]; rfl
          have hc1 : (1 : FreeStarPoly ℝ α).coeff (1 : FreeMonoid α) = 1 := by simp [MonoidAlgebra.one_def]
          linarith
        exact ⟨ha0, rfl⟩
      let dom : Submodule ℝ (SymPoly ℝ α σ) := Submodule.span ℝ {oneSym, pSym}
      have hdom_mem : ∀ x : SymPoly ℝ α σ, x ∈ dom ↔ ∃ a b : ℝ, x = a • oneSym + b • pSym :=
        fun x => by rw [Submodule.mem_span_pair]; simp only [eq_comm]
      let coeffPair : SymPoly ℝ α σ → ℝ × ℝ := fun x =>
        if h : x ∈ dom then
          (Classical.choose ((hdom_mem x).mp h),
           Classical.choose (Classical.choose_spec ((hdom_mem x).mp h)))
        else (0, 0)
      have hcoeffPair_eq : ∀ a b : ℝ, coeffPair (a • oneSym + b • pSym) = (a, b) := fun a b => by
        have hm : a • oneSym + b • pSym ∈ dom := (hdom_mem _).mpr ⟨a, b, rfl⟩
        dsimp only [coeffPair]; simp only [hm, ↓reduceDIte]
        have hspec := Classical.choose_spec (Classical.choose_spec ((hdom_mem _).mp hm))
        obtain ⟨ha, hb⟩ := hlin_uniq _ _ a b hspec.symm; exact Prod.ext ha hb
      let f : dom →ₗ[ℝ] ℝ :=
        { toFun := fun x => (coeffPair x.1).1 - (coeffPair x.1).2 * t₀
          map_add' := fun x y => by
            obtain ⟨ax, bx, hx⟩ := (hdom_mem x.1).mp x.2
            obtain ⟨ay, by_, hy⟩ := (hdom_mem y.1).mp y.2
            have hxy : (x + y).1 = (ax + ay) • oneSym + (bx + by_) • pSym := by
              change x.1 + y.1 = _; rw [hx, hy]; simp only [add_smul]; abel
            rw [hx, hy, hxy, hcoeffPair_eq, hcoeffPair_eq, hcoeffPair_eq]; ring
          map_smul' := fun r x => by
            obtain ⟨ax, bx, hx⟩ := (hdom_mem x.1).mp x.2
            have hrx : (r • x).1 = (r * ax) • oneSym + (r * bx) • pSym := by
              change r • x.1 = _; rw [hx, smul_add, smul_smul, smul_smul]
            rw [RingHom.id_apply, hx, hrx, hcoeffPair_eq, hcoeffPair_eq]; ring }
      have h1m : oneSym ∈ dom := (hdom_mem _).mpr ⟨1, 0, by simp⟩
      have hpm : pSym ∈ dom := (hdom_mem _).mpr ⟨0, 1, by simp⟩
      obtain ⟨H, _, _, _, X, hX_dom, h, _, hp_neg⟩ :=
        riesz_gns_counterexample_of_partial hσ hQ_sym hR hArch_R hp_sym dom f h1m
          (by change (coeffPair oneSym).1 - (coeffPair oneSym).2 * t₀ = 1
              rw [show oneSym = (1 : ℝ) • oneSym + (0 : ℝ) • pSym by simp, hcoeffPair_eq]; ring)
          hpm
          (by change (coeffPair pSym).1 - (coeffPair pSym).2 * t₀ < 0
              rw [show pSym = (0 : ℝ) • oneSym + (1 : ℝ) • pSym by simp, hcoeffPair_eq]; linarith)
          (fun x hx => by
            obtain ⟨a, b, hx_eq⟩ := (hdom_mem x.1).mp x.2
            have hfx : f x = a - b * t₀ := by
              change (coeffPair x.1).1 - (coeffPair x.1).2 * t₀ = _; rw [hx_eq, hcoeffPair_eq]
            rw [hfx]
            have hmq : InPureQuadMod σ Q (a • (1 : FreeStarPoly ℝ α) + b • p) := by
              simpa [hx_eq, oneSym, pSym] using hx
            rcases lt_trichotomy b 0 with hb_neg | rfl | hb_pos
            · by_contra! hlt
              have hdiv_lt : sInf S < a / b := by
                rw [lt_div_iff_of_neg hb_neg]; change a < t₀ * b; linarith
              obtain ⟨t, ht_S, ht_lt⟩ := exists_lt_of_csInf_lt hS_ne hdiv_lt
              have hsub_mem : InPureQuadMod σ Q ((-a / b) • (1 : FreeStarPoly ℝ α) - p) := by
                have hs := inPureQuadMod_smul (inv_nonneg.mpr (neg_pos.mpr hb_neg).le) hmq
                rwa [smul_add, smul_smul, smul_smul,
                  show (-b)⁻¹ * a = -a / b by field_simp [hb_neg.ne],
                  show (-b)⁻¹ * b = -1 by field_simp [hb_neg.ne], neg_one_smul,
                  ← sub_eq_add_neg] at hs
              have hcomb := inPureQuadMod_add ht_S hsub_mem
              have hneg_t : 0 < a / b - t := sub_pos.mpr ht_lt
              have hneg_c : InPureQuadMod σ Q ((-(a / b - t)) • (1 : FreeStarPoly ℝ α)) := by
                have hid : p + freeC t + ((-a / b) • (1 : FreeStarPoly ℝ α) - p) =
                    (-(a / b - t)) • (1 : FreeStarPoly ℝ α) := by
                  simp only [freeC_eq_algebraMap, Algebra.smul_def, mul_one, neg_div, map_neg, map_sub]
                  abel
                rwa [hid] at hcomb
              have hs := inPureQuadMod_smul (inv_nonneg.mpr hneg_t.le) hneg_c
              rw [smul_smul, show (a / b - t)⁻¹ * -(a / b - t) = -1 by field_simp [hneg_t.ne],
                neg_one_smul] at hs
              exact hneg1 hs
            · rw [zero_smul, add_zero] at hmq; rw [zero_mul, sub_zero]; by_contra! ha_neg
              have hs := inPureQuadMod_smul (inv_nonneg.mpr (neg_pos.mpr ha_neg).le) hmq
              rw [smul_smul, show (-a)⁻¹ * a = -1 by field_simp [ha_neg.ne], neg_one_smul] at hs
              exact hneg1 hs
            · have hin : a / b ∈ S := by
                have hs := inPureQuadMod_smul (inv_nonneg.mpr hb_pos.le) hmq
                have hid : b⁻¹ • (a • (1 : FreeStarPoly ℝ α) + b • p) = p + freeC (a / b) := by
                  rw [smul_add, smul_smul, smul_smul,
                    show b⁻¹ * a = a / b by field_simp [hb_pos.ne],
                    show b⁻¹ * b = 1 by field_simp [hb_pos.ne], one_smul]
                  simp only [freeC_eq_algebraMap, Algebra.smul_def, mul_one, add_comm]
                rwa [hid] at hs
              have hinf : t₀ ≤ a / b := csInf_le hS_bdd hin
              have hmul_le : t₀ * b ≤ a := (le_div_iff₀ hb_pos).mp hinf
              linarith)
          (fun y => by
            obtain ⟨r, _, hr⟩ := pureQuadMod_orderUnit hσ hR hArch_R y.2
            exact ⟨⟨r • oneSym, (hdom_mem _).mpr ⟨r, 0, by simp [zero_smul]⟩⟩,
              by simpa [oneSym, freeC_eq_algebraMap, Algebra.smul_def] using hr⟩)
      exact absurd (hpos H X hX_dom h) (not_le_of_gt hp_neg)

/-- Uniformly coercive corollary of Helton–McCullough '04: if `∃ δ > 0` with `δ ‖h‖² ≤ ⟨p(X) h, h⟩`
uniformly across all `OpDomain σ Q X`, then `p` itself lies in `InPureQuadMod σ Q` (no `+ ε`). -/
theorem helton_mccullough04_coercive_positivstellensatz {α : Type} [Fintype α] [DecidableEq α]
    {σ : α → α} (hσ : Function.Involutive σ) {Q : List (FreeStarPoly ℝ α)}
    (hQ_sym : ∀ q ∈ Q, IsSymPoly σ q) (hArch : IsArchimedean σ Q)
    {p : FreeStarPoly ℝ α} (hp_sym : IsSymPoly σ p) {δ : ℝ} (hδ : 0 < δ)
    (hcoercive : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (X : α → (H →L[ℝ] H)), OpDomain σ Q X → ∀ h : H, δ * ‖h‖ ^ 2 ≤ inner ℝ (evalOp X p h) h) :
    InPureQuadMod σ Q p := by
  have hp'_sym : IsSymPoly σ (p - freeC (δ / 2)) := by
    unfold IsSymPoly; rw [polyStar_sub, hp_sym, polyStar_freeC]
  have hpos' : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (X : α → (H →L[ℝ] H)), OpDomain σ Q X →
        ∀ h : H, 0 ≤ inner ℝ (evalOp X (p - freeC (δ / 2)) h) h := by
    intro H _ _ _ X hX h
    have hc : δ * ‖h‖ ^ 2 ≤ inner ℝ (evalAlg X p h) h := hcoercive H X hX h
    have hc1 : (algebraMap ℝ (H →L[ℝ] H) (δ / 2)) = (δ / 2) • (1 : H →L[ℝ] H) := by
      rw [Algebra.smul_def, mul_one]
    have hsq : ‖h‖ ^ 2 = inner ℝ h h := by
      rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real]
    rw [evalOp, map_sub, _root_.sub_apply, inner_sub_left, evalAlg_freeC,
      hc1, _root_.smul_apply, one_apply_eq_self, inner_smul_left,
      starRingEnd_apply, star_trivial, ← hsq]
    have hle : (δ / 2) * ‖h‖ ^ 2 ≤ δ * ‖h‖ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    linarith
  have hres := helton_mccullough04_archimedean_positivstellensatz hσ hQ_sym hArch hp'_sym hpos' (δ / 2) (by linarith)
  rwa [sub_add_cancel] at hres

end HeltonMcCullough2004

/-! ## Section 6: Prestel's Commutative Preordering vs. Quadratic Module Counterexample -/

section PrestelSeparation

/-- Commutative pure quadratic module `M_Q` in `MvPolynomial (Fin 2) ℝ`:
`s0 + ∑ (s_q * q)` with `IsCommSOS s0` and `IsCommSOS s_q` (`q ∈ Q`). -/
def InCommQuadMod (Q : List (MvPolynomial (Fin 2) ℝ)) (p : MvPolynomial (Fin 2) ℝ) : Prop :=
  ∃ (s0 : MvPolynomial (Fin 2) ℝ) (w : List (MvPolynomial (Fin 2) ℝ × MvPolynomial (Fin 2) ℝ)),
    IsCommSOS s0 ∧
    (∀ pair ∈ w, pair.1 ∈ Q ∧ IsCommSOS pair.2) ∧
    p = s0 + (w.map fun pair => pair.2 * pair.1).sum

/-- Prestel generator list `Q = [2x - 1, 2y - 1, 1 - xy]` in `MvPolynomial (Fin 2) ℝ`. -/
noncomputable def prestelQ : List (MvPolynomial (Fin 2) ℝ) :=
  [2 * MvPolynomial.X 0 - 1, 2 * MvPolynomial.X 1 - 1, 1 - MvPolynomial.X 0 * MvPolynomial.X 1]

/-- Multiplicative closure of `Q` (`1` or finite products of elements of `Q`). -/
def InProdClosure {R : Type*} [CommRing R] (Q : List R) (t : R) : Prop :=
  ∃ qs : List R, (∀ q ∈ qs, q ∈ Q) ∧ t = qs.prod

/-- Commutative Schmüdgen preordering `P_Q` allowing finite products of generators in `Q`. -/
def InCommPreorder (Q : List (MvPolynomial (Fin 2) ℝ)) (p : MvPolynomial (Fin 2) ℝ) : Prop :=
  ∃ terms : List (MvPolynomial (Fin 2) ℝ × MvPolynomial (Fin 2) ℝ),
    (∀ pair ∈ terms, IsCommSOS pair.1 ∧ InProdClosure Q pair.2) ∧
    p = (terms.map fun pair => pair.1 * pair.2).sum

/-- Prestel target polynomial `3 - x : MvPolynomial (Fin 2) ℝ`. -/
noncomputable def prestelTarget : MvPolynomial (Fin 2) ℝ :=
  3 - MvPolynomial.X 0

/-- Semialgebraic positivity: on `S_Q = {(x, y) | 2x - 1 ≥ 0, 2y - 1 ≥ 0, 1 - xy ≥ 0}`,
`3 - x ≥ 1 > 0`. -/
theorem prestel_domain_pos {x y : ℝ} (hx : 0 ≤ 2 * x - 1) (hy : 0 ≤ 2 * y - 1)
    (hxy : 0 ≤ 1 - x * y) : (1 : ℝ) ≤ MvPolynomial.eval ![x, y] prestelTarget := by
  simp only [prestelTarget, map_sub, map_ofNat, MvPolynomial.eval_X, Matrix.cons_val_zero]
  have hy_ge : 1 / 2 ≤ y := by linarith
  have hx_nonneg : 0 ≤ x := by linarith
  have hmul : x * (1 / 2) ≤ x * y := mul_le_mul_of_nonneg_left hy_ge hx_nonneg
  linarith

/-- Membership of `3 - x` in the commutative Schmüdgen preordering `P_Q`, witnessed by
`3 - x = 1 + 2*(1 - xy) + (1/2)*(2y - 1) + (1/2)*(2x - 1)*(2y - 1)`. -/
theorem prestel_in_preordering : InCommPreorder prestelQ prestelTarget := by
  let p1 : MvPolynomial (Fin 2) ℝ := 2 * MvPolynomial.X 0 - 1
  let p2 : MvPolynomial (Fin 2) ℝ := 2 * MvPolynomial.X 1 - 1
  let p3 : MvPolynomial (Fin 2) ℝ := 1 - MvPolynomial.X 0 * MvPolynomial.X 1
  have hsos_const : ∀ c : ℝ, 0 ≤ c → IsCommSOS (MvPolynomial.C c : MvPolynomial (Fin 2) ℝ) :=
    fun c hc => ⟨[MvPolynomial.C (Real.sqrt c)], by
      simp only [List.map_singleton, List.sum_cons, List.sum_nil, add_zero, ← map_mul,
        Real.mul_self_sqrt hc]⟩
  refine ⟨[(1, 1), (MvPolynomial.C 2, p3), (MvPolynomial.C (1 / 2), p2),
      (MvPolynomial.C (1 / 2), p1 * p2)], ?_, ?_⟩
  · intro pair hpair
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
    rcases hpair with rfl | rfl | rfl | rfl
    · exact ⟨⟨[1], by simp⟩, ⟨[], fun _ h => False.elim (List.not_mem_nil h), by simp⟩⟩
    · exact ⟨hsos_const 2 (by norm_num),
        ⟨[p3], fun q hq => by rw [List.mem_singleton.mp hq]; simp [prestelQ, p3], by simp⟩⟩
    · exact ⟨hsos_const (1 / 2) (by norm_num),
        ⟨[p2], fun q hq => by rw [List.mem_singleton.mp hq]; simp [prestelQ, p2], by simp⟩⟩
    · exact ⟨hsos_const (1 / 2) (by norm_num),
        ⟨[p1, p2], fun q hq => by
          rcases List.mem_cons.mp hq with rfl | hq
          · simp [prestelQ, p1]
          · rw [List.mem_singleton.mp hq]; simp [prestelQ, p2], by simp⟩⟩
  · simp only [prestelTarget, p1, p2, p3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, one_mul, map_ofNat]
    have h2c : (MvPolynomial.C (1 / 2 : ℝ) : MvPolynomial (Fin 2) ℝ) * 2 = 1 := by
      rw [← map_ofNat (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 2) ℝ) 2, ← map_mul]; norm_num
    rw [show (1 : MvPolynomial (Fin 2) ℝ) + (2 * (1 - MvPolynomial.X 0 * MvPolynomial.X 1) +
          (MvPolynomial.C (1 / 2 : ℝ) * (2 * MvPolynomial.X 1 - 1) +
            MvPolynomial.C (1 / 2 : ℝ) * ((2 * MvPolynomial.X 0 - 1) * (2 * MvPolynomial.X 1 - 1)))) =
        1 + (2 * (1 - MvPolynomial.X 0 * MvPolynomial.X 1) +
          (MvPolynomial.C (1 / 2 : ℝ) * 2) * (2 * MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 0)) by ring, h2c]
    ring

/-- Splitting `(s_q, q)` weights for `prestelQ` into `(s0, s1, s2, s3)`. -/
private lemma inCommQuadMod_prestelQ_canonical {p : MvPolynomial (Fin 2) ℝ}
    (hp : InCommQuadMod prestelQ p) :
    ∃ s0 s1 s2 s3 : MvPolynomial (Fin 2) ℝ,
      IsCommSOS s0 ∧ IsCommSOS s1 ∧ IsCommSOS s2 ∧ IsCommSOS s3 ∧
      p = s0 + s1 * (2 * MvPolynomial.X 0 - 1) + s2 * (2 * MvPolynomial.X 1 - 1) +
        s3 * (1 - MvPolynomial.X 0 * MvPolynomial.X 1) := by
  have hsos_add : ∀ {u v : MvPolynomial (Fin 2) ℝ}, IsCommSOS u → IsCommSOS v → IsCommSOS (u + v) :=
    fun ⟨l1, h1⟩ ⟨l2, h2⟩ => ⟨l1 ++ l2, by simp [h1, h2]⟩
  have hsos_zero : IsCommSOS (0 : MvPolynomial (Fin 2) ℝ) := ⟨[], by simp⟩
  rcases hp with ⟨s0, w, hs0, hw, rfl⟩
  suffices h : ∃ s1 s2 s3 : MvPolynomial (Fin 2) ℝ,
      IsCommSOS s1 ∧ IsCommSOS s2 ∧ IsCommSOS s3 ∧
      (w.map fun pair => pair.2 * pair.1).sum =
        s1 * (2 * MvPolynomial.X 0 - 1) + s2 * (2 * MvPolynomial.X 1 - 1) +
          s3 * (1 - MvPolynomial.X 0 * MvPolynomial.X 1) by
    rcases h with ⟨s1, s2, s3, hs1, hs2, hs3, heq⟩
    exact ⟨s0, s1, s2, s3, hs0, hs1, hs2, hs3, by rw [heq]; ring⟩
  induction w with
  | nil => exact ⟨0, 0, 0, hsos_zero, hsos_zero, hsos_zero, by simp⟩
  | cons pair ws ih =>
    rcases ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)) with ⟨s1, s2, s3, hs1, hs2, hs3, hsum⟩
    rcases hw pair List.mem_cons_self with ⟨hq, hsq⟩
    simp only [prestelQ, List.mem_cons, List.not_mem_nil, or_false] at hq
    simp only [List.map_cons, List.sum_cons, hsum]
    rcases hq with hq | hq | hq <;>
      [exact ⟨s1 + pair.2, s2, s3, hsos_add hs1 hsq, hs2, hs3, by rw [hq]; ring⟩;
       exact ⟨s1, s2 + pair.2, s3, hs1, hsos_add hs2 hsq, hs3, by rw [hq]; ring⟩;
       exact ⟨s1, s2, s3 + pair.2, hs1, hs2, hsos_add hs3 hsq, by rw [hq]; ring⟩]

/-- Any nonzero SOS `s = ∑ f_k^2` with `2 * D ≤ K` and `∀ f, deg f < D` has top-`w` monomial
`(2a, 2b)` with `0 < coeff`, and `s * (c₁ m₁ - c₂ m₂)` has top-`w` monomial `(2a, 2b) + m₁`. -/
private lemma sos_top_and_mul_diff (K D : Nat) (hDK : 2 * D ≤ K)
    (fs : List (MvPolynomial (Fin 2) ℝ)) (hD : ∀ f ∈ fs, ∀ m ∈ f.support, m 0 + m 1 < D)
    (hne : (fs.map fun f => f * f).sum ≠ 0) :
    let s := (fs.map fun f => f * f).sum
    ∃ a b : Nat, 2 * a + 2 * b < 2 * D ∧
      (∀ m ∈ s.support, K * (m 0 + m 1) + m 0 ≤ K * (2 * a + 2 * b) + 2 * a) ∧
      0 < s.coeff (biExp (2 * a) (2 * b)) ∧
      (∀ (m_top m_lo : Fin 2 →₀ ℕ) (c_top c_lo : ℝ) (g : MvPolynomial (Fin 2) ℝ),
        m_lo ≠ m_top → K * (m_lo 0 + m_lo 1) + m_lo 0 < K * (m_top 0 + m_top 1) + m_top 0 →
        g = MvPolynomial.monomial m_top c_top - MvPolynomial.monomial m_lo c_lo →
        (∀ m ∈ (s * g).support,
          K * (m 0 + m 1) + m 0 ≤
            K * ((biExp (2 * a) (2 * b) + m_top) 0 + (biExp (2 * a) (2 * b) + m_top) 1) +
              (biExp (2 * a) (2 * b) + m_top) 0) ∧
        (s * g).coeff (biExp (2 * a) (2 * b) + m_top) = s.coeff (biExp (2 * a) (2 * b)) * c_top) := by
  classical
  let s := (fs.map fun f => f * f).sum
  let w : (Fin 2 →₀ ℕ) →+ Nat :=
    { toFun := fun m => K * (m 0 + m 1) + m 0, map_zero' := by simp, map_add' := fun u v => by simp; ring }
  have hsum_eq : s = ∑ k : Fin fs.length, fs[k] * fs[k] := list_map_sum_eq_fin_sum fs _
  have hD_k : ∀ (k : Fin fs.length) {m : Fin 2 →₀ ℕ}, m ∈ fs[k].support → m 0 + m 1 < K :=
    fun k m hm => (hD fs[k] (List.get_mem fs k) m hm).trans_le (by omega)
  have hinj : ∀ (k₁ k₂ : Fin fs.length) (m₁ m₂ : Fin 2 →₀ ℕ),
      m₁ ∈ fs[k₁].support → m₂ ∈ fs[k₂].support → w m₁ = w m₂ → m₁ = m₂ :=
    fun k₁ k₂ m₁ m₂ hm₁ hm₂ heq => biWeight_inj K 0 (hD_k k₁ hm₁) (hD_k k₂ hm₂) heq
  let S : Finset (Σ _ : Fin fs.length, Fin 2 →₀ ℕ) := Finset.univ.sigma fun k => fs[k].support
  have hS_ne : S.Nonempty := by
    by_contra hsemp; rw [Finset.not_nonempty_iff_eq_empty] at hsemp
    apply hne; rw [show (fs.map fun f => f * f).sum = s from rfl, hsum_eq]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk_emp : fs[k].support = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun m hm => by
      have hmS : (⟨k, m⟩ : Σ _ : Fin fs.length, Fin 2 →₀ ℕ) ∈ S := Finset.mem_sigma.mpr ⟨Finset.mem_univ k, hm⟩
      rw [hsemp] at hmS; simp at hmS
    rw [MvPolynomial.support_eq_empty.mp hk_emp, zero_mul]
  obtain ⟨⟨k₁, m₁⟩, hmem₁, hmax₁⟩ := Finset.exists_mem_eq_sup S hS_ne (fun p => w p.2)
  have hm₁_mem : m₁ ∈ fs[k₁].support := (Finset.mem_sigma.mp hmem₁).2
  let a := m₁ 0; let b := m₁ 1; let ms := biExp (2 * a) (2 * b)
  have hw_le : ∀ (k : Fin fs.length) {m : Fin 2 →₀ ℕ}, m ∈ fs[k].support → w m ≤ w m₁ := fun k m hm => by
    change w m ≤ w (⟨k₁, m₁⟩ : Σ _ : Fin fs.length, Fin 2 →₀ ℕ).2
    rw [← hmax₁]
    exact Finset.le_sup (s := S) (f := fun p : Σ _ : Fin fs.length, Fin 2 →₀ ℕ => w p.2)
      (b := ⟨k, m⟩) (Finset.mem_sigma.mpr ⟨Finset.mem_univ k, hm⟩)
  have hs_max : ∀ m ∈ s.support, w m ≤ w ms := fun m hm => by
    rw [hsum_eq, MvPolynomial.mem_support_iff, mvCoeff_finset_sum] at hm
    obtain ⟨k, hk⟩ : ∃ k : Fin fs.length, (fs[k] * fs[k]).coeff m ≠ 0 := by
      by_contra! hall; exact hm (Finset.sum_eq_zero fun k _ => hall k)
    rw [MvPolynomial.coeff_mul] at hk
    obtain ⟨p, hp_mem, hp_ne⟩ : ∃ p ∈ Finset.antidiagonal m, fs[k].coeff p.1 * fs[k].coeff p.2 ≠ 0 := by
      by_contra! hall; exact hk (Finset.sum_eq_zero fun p hp => hall p hp)
    rw [Finset.mem_antidiagonal] at hp_mem
    have h1 := hw_le k (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hp_ne))
    have h2 := hw_le k (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hp_ne))
    have hwm : w m ≤ 2 * w m₁ := by rw [← hp_mem, map_add]; omega
    have heqm : w ms = 2 * w m₁ := by dsimp [w, ms, a, b]; simp [two_mul]; ring
    linarith
  have hs_pos : 0 < s.coeff ms := by
    rw [hsum_eq, mvCoeff_finset_sum,
      show ms = m₁ + m₁ by ext i; rcases fin2_cases i with rfl | rfl <;> simp [ms, a, b, two_mul]]
    have hterm : ∀ j : Fin fs.length, (fs[j] * fs[j]).coeff (m₁ + m₁) =
        (fs[j].coeff m₁) * (fs[j].coeff m₁) := fun j => by
      rw [MvPolynomial.coeff_mul]
      have hanti : ∑ p ∈ Finset.antidiagonal (m₁ + m₁), fs[j].coeff p.1 * fs[j].coeff p.2 =
          ∑ p ∈ Finset.antidiagonal (m₁ + m₁),
            if p = (m₁, m₁) then fs[j].coeff m₁ * fs[j].coeff m₁ else 0 := by
        refine Finset.sum_congr rfl fun p hp => ?_; rw [Finset.mem_antidiagonal] at hp
        by_cases hpeq : p = (m₁, m₁)
        · subst hpeq; simp
        · simp only [hpeq, ↓reduceIte]
          by_cases hp1 : p.1 ∈ fs[j].support
          · by_cases hp2 : p.2 ∈ fs[j].support
            · have hw1 := hw_le j hp1; have hw2 := hw_le j hp2
              have hwsum : w p.1 + w p.2 = w m₁ + w m₁ := by rw [← map_add, hp, map_add]
              exact False.elim (hpeq (Prod.ext (hinj j k₁ p.1 m₁ hp1 hm₁_mem (by omega))
                (hinj j k₁ p.2 m₁ hp2 hm₁_mem (by omega))))
            · rw [MvPolynomial.notMem_support_iff.mp hp2, mul_zero]
          · rw [MvPolynomial.notMem_support_iff.mp hp1, zero_mul]
      rw [hanti, Finset.sum_ite_eq']; simp [Finset.mem_antidiagonal]
    simp_rw [hterm]
    exact lt_of_lt_of_le (mul_self_pos.mpr (MvPolynomial.mem_support_iff.mp hm₁_mem))
      (Finset.single_le_sum (f := fun j : Fin fs.length => fs[j].coeff m₁ * fs[j].coeff m₁)
        (fun j _ => mul_self_nonneg _) (Finset.mem_univ k₁))
  have hab : 2 * a + 2 * b < 2 * D := by have := hD fs[k₁] (List.get_mem fs k₁) m₁ hm₁_mem; dsimp [a, b]; omega
  refine ⟨a, b, hab, (fun m hm => by simpa [s, w, ms] using hs_max m hm),
      (by simpa [s, ms] using hs_pos), fun m_top m_lo c_top c_lo g hm_ne hw_lt hg => ?_⟩
  have hs_inj : ∀ m ∈ s.support, w m = w ms → m = ms := fun m hm hwm => by
    have hm_lt : m 0 + m 1 < K := by
      have hm0 : w m ≤ w ms := hs_max m hm; dsimp [w, ms] at hm0; simp at hm0
      by_contra! hgt; have hadd : K ≤ m 0 + m 1 := hgt; have hmul := Nat.mul_le_mul_left K hadd
      have hlo : K * (2 * a + 2 * b + 1) ≤ K * K := Nat.mul_le_mul_left K (by omega)
      rw [mul_add, mul_one] at hlo
      have h2a : 2 * a < K := by omega
      omega
    exact biWeight_inj K 0 hm_lt (by simp [ms]; omega) hwm
  have hg_mem : ∀ m ∈ g.support, m = m_top ∨ m = m_lo := fun m hm => by
    rw [hg, MvPolynomial.mem_support_iff] at hm
    change (MvPolynomial.monomial m_top c_top).coeff m - (MvPolynomial.monomial m_lo c_lo).coeff m ≠ 0 at hm
    simp only [MvPolynomial.coeff_monomial] at hm
    by_cases h1 : m_top = m <;> [exact Or.inl h1.symm; by_cases h2 : m_lo = m <;>
      [exact Or.inr h2.symm; exact False.elim (hm (by simp [h1, h2]))]]
  have hg_max : ∀ m ∈ g.support, w m ≤ w m_top := fun m hm => by
    rcases hg_mem m hm with rfl | rfl <;> [exact le_rfl; exact hw_lt.le]
  have hg_eq : ∀ m ∈ g.support, w m = w m_top → m = m_top := fun m hm heqw => by
    rcases hg_mem m hm with rfl | rfl <;> [rfl; exact False.elim (hw_lt.ne heqw)]
  have hg_coeff : g.coeff m_top = c_top := by
    rw [hg]; change (MvPolynomial.monomial m_top c_top).coeff m_top -
      (MvPolynomial.monomial m_lo c_lo).coeff m_top = c_top
    simp [MvPolynomial.coeff_monomial, hm_ne]
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hm
    obtain ⟨p, hp_mem, hp_ne⟩ : ∃ p ∈ Finset.antidiagonal m, s.coeff p.1 * g.coeff p.2 ≠ 0 := by
      by_contra! hall; exact hm (Finset.sum_eq_zero fun p hp => hall p hp)
    rw [Finset.mem_antidiagonal] at hp_mem
    have h1 := hs_max p.1 (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hp_ne))
    have h2 := hg_max p.2 (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hp_ne))
    change w m ≤ w (ms + m_top); rw [← hp_mem, map_add, map_add]; exact Nat.add_le_add h1 h2
  · rw [MvPolynomial.coeff_mul]
    have hanti : ∑ p ∈ Finset.antidiagonal (ms + m_top), s.coeff p.1 * g.coeff p.2 =
        ∑ p ∈ Finset.antidiagonal (ms + m_top), if p = (ms, m_top) then s.coeff ms * c_top else 0 := by
      refine Finset.sum_congr rfl fun p hp => ?_; rw [Finset.mem_antidiagonal] at hp
      by_cases hpeq : p = (ms, m_top)
      · subst hpeq; simp [hg_coeff]
      · simp only [hpeq, ↓reduceIte]
        by_cases hp1 : p.1 ∈ s.support
        · by_cases hp2 : p.2 ∈ g.support
          · have hw1 := hs_max p.1 hp1; have hw2 := hg_max p.2 hp2
            have hwsum : w p.1 + w p.2 = w ms + w m_top := by rw [← map_add, hp, map_add]
            exact False.elim (hpeq (Prod.ext (hs_inj p.1 hp1 (by omega)) (hg_eq p.2 hp2 (by omega))))
          · rw [MvPolynomial.notMem_support_iff.mp hp2, mul_zero]
        · rw [MvPolynomial.notMem_support_iff.mp hp1, zero_mul]
    rw [hanti, Finset.sum_ite_eq']; simp only [Finset.mem_antidiagonal, ↓reduceIte]; rfl

/-- **Prestel's ('01) Commutative Separation**: `3 - x ∉ M_Q` (even though `3 - x ∈ P_Q` and
`3 - x ≥ 1 > 0` on `S_Q`), proving the necessity of `q_i q_j` cross-products in commutative
Positivstellensätze — eliminated in Helton–McCullough '04 via matrix/operator positivity. -/
theorem prestel_not_in_quadMod : ¬ InCommQuadMod prestelQ prestelTarget := by
  classical
  intro hquad
  obtain ⟨s0, s1, s2, s3, hs0, hs1, hs2, hs3, heq⟩ := inCommQuadMod_prestelQ_canonical hquad
  rcases hs0 with ⟨fs0, rfl⟩; rcases hs1 with ⟨fs1, rfl⟩
  rcases hs2 with ⟨fs2, rfl⟩; rcases hs3 with ⟨fs3, rfl⟩
  let degM : (Fin 2 →₀ ℕ) → Nat := fun m => m 0 + m 1
  let D : Nat := (fs0 ++ fs1 ++ fs2 ++ fs3).foldr (fun f d => max (f.support.sup degM) d) 0 + 3
  let K : Nat := 2 * D + 5
  have hD_list : ∀ f ∈ fs0 ++ fs1 ++ fs2 ++ fs3, ∀ m ∈ f.support, degM m < D := fun f hf m hm => by
    have hfold : ∀ (l : List (MvPolynomial (Fin 2) ℝ)), f ∈ l →
        f.support.sup degM ≤ l.foldr (fun g d => max (g.support.sup degM) d) 0 := fun l hl => by
      induction l with
      | nil => cases hl
      | cons g gs ih =>
        simp only [List.foldr_cons]; rcases List.mem_cons.mp hl with rfl | hgs
        · exact le_max_left _ _
        · exact (ih hgs).trans (le_max_right _ _)
    have hm_sup : degM m ≤ f.support.sup degM := Finset.le_sup hm
    have h3 := hfold _ hf; omega
  let t0 := (fs0.map fun f => f * f).sum
  let t1 := (fs1.map fun f => f * f).sum * (2 * MvPolynomial.X 0 - 1)
  let t2 := (fs2.map fun f => f * f).sum * (2 * MvPolynomial.X 1 - 1)
  let t3 := (fs3.map fun f => f * f).sum * (1 - MvPolynomial.X 0 * MvPolynomial.X 1)
  let w : (Fin 2 →₀ ℕ) → Nat := fun m => K * (m 0 + m 1) + m 0
  have hDK : 2 * D ≤ K := by omega
  have hs0_e : (Finsupp.single 0 1 : Fin 2 →₀ ℕ) = biExp 1 0 :=
    Finsupp.ext fun i => by rcases fin2_cases i with rfl | rfl <;> simp [biExp]
  have hs1_e : (Finsupp.single 1 1 : Fin 2 →₀ ℕ) = biExp 0 1 :=
    Finsupp.ext fun i => by rcases fin2_cases i with rfl | rfl <;> simp [biExp]
  have hx0_m : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) = MvPolynomial.monomial (biExp 1 0) 1 := by
    rw [show (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) = MvPolynomial.monomial (Finsupp.single 0 1) 1 from rfl,
      hs0_e]
  have hx1_m : (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) = MvPolynomial.monomial (biExp 0 1) 1 := by
    rw [show (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) = MvPolynomial.monomial (Finsupp.single 1 1) 1 from rfl,
      hs1_e]
  have h1_m : (1 : MvPolynomial (Fin 2) ℝ) = MvPolynomial.monomial (biExp 0 0) 1 := by
    rw [show biExp 0 0 = 0 by simp [biExp]]; rfl
  have hg1_mon : (2 * MvPolynomial.X 0 - 1 : MvPolynomial (Fin 2) ℝ) =
      MvPolynomial.monomial (biExp 1 0) 2 - MvPolynomial.monomial (biExp 0 0) 1 := by
    rw [show (2 : MvPolynomial (Fin 2) ℝ) = MvPolynomial.C 2 from rfl, hx0_m,
      MvPolynomial.C_mul_monomial, mul_one, h1_m]
  have hg2_mon : (2 * MvPolynomial.X 1 - 1 : MvPolynomial (Fin 2) ℝ) =
      MvPolynomial.monomial (biExp 0 1) 2 - MvPolynomial.monomial (biExp 0 0) 1 := by
    rw [show (2 : MvPolynomial (Fin 2) ℝ) = MvPolynomial.C 2 from rfl, hx1_m,
      MvPolynomial.C_mul_monomial, mul_one, h1_m]
  have hg3_mon : (1 - MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) =
      MvPolynomial.monomial (biExp 1 1) (-1) - MvPolynomial.monomial (biExp 0 0) (-1) := by
    rw [hx0_m, hx1_m, MvPolynomial.monomial_mul_monomial, mul_one,
      show biExp 1 0 + biExp 0 1 = biExp 1 1 from Finsupp.ext fun i => by
        rcases fin2_cases i with rfl | rfl <;> simp, h1_m]
    ext m; rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sub]
    simp only [MvPolynomial.coeff_monomial]; split_ifs <;> norm_num
  have htop0 : ∀ hne0 : t0 ≠ 0, ∃ m0 : Fin 2 →₀ ℕ,
      m0 0 % 2 = 0 ∧ m0 1 % 2 = 0 ∧ (∀ m ∈ t0.support, w m ≤ w m0) ∧ t0.coeff m0 ≠ 0 ∧ m0 0 + m0 1 < K := by
    intro hne0
    obtain ⟨a, b, hab, hmax, hpos, _⟩ :=
      sos_top_and_mul_diff K D hDK fs0 (fun f hf m hm => hD_list f (by simp [hf]) m hm) hne0
    exact ⟨biExp (2 * a) (2 * b), by simp, by simp, fun m hm => by simpa [w] using hmax m hm,
      hpos.ne', by simp; omega⟩
  have hmkTop : ∀ (fs : List (MvPolynomial (Fin 2) ℝ)) (hD : ∀ f ∈ fs, ∀ m ∈ f.support, m 0 + m 1 < D)
      (hne : (fs.map fun f => f * f).sum ≠ 0) (m_top m_lo : Fin 2 →₀ ℕ) (c_top c_lo : ℝ)
      (hc_top : c_top ≠ 0) (hm_ne : m_lo ≠ m_top) (hw_lt : w m_lo < w m_top)
      {g : MvPolynomial (Fin 2) ℝ} (hg : g = MvPolynomial.monomial m_top c_top - MvPolynomial.monomial m_lo c_lo),
      m_top 0 + m_top 1 ≤ 2 → ∃ m_res : Fin 2 →₀ ℕ,
        (∃ a b : Nat, m_res = biExp (2 * a) (2 * b) + m_top ∧
          ((fs.map fun f => f * f).sum * g).coeff m_res =
            (fs.map fun f => f * f).sum.coeff (biExp (2 * a) (2 * b)) * c_top ∧
          0 < (fs.map fun f => f * f).sum.coeff (biExp (2 * a) (2 * b))) ∧
        (∀ m ∈ ((fs.map fun f => f * f).sum * g).support, w m ≤ w m_res) ∧
        ((fs.map fun f => f * f).sum * g).coeff m_res ≠ 0 ∧ m_res 0 + m_res 1 < K := by
    intro fs hD hne m_top m_lo c_top c_lo hc_top hm_ne hw_lt g hg hm_top_deg
    obtain ⟨a, b, hab, _, hs_pos, hpair⟩ := sos_top_and_mul_diff K D hDK fs hD hne
    obtain ⟨hmax, hcoeff⟩ := hpair m_top m_lo c_top c_lo g hm_ne hw_lt hg
    exact ⟨biExp (2 * a) (2 * b) + m_top, ⟨a, b, rfl, hcoeff, hs_pos⟩,
      fun m hm => by simpa [w] using hmax m hm, by rw [hcoeff]; exact mul_ne_zero hs_pos.ne' hc_top, by simp; omega⟩
  have htop1 : ∀ hne1 : (fs1.map fun f => f * f).sum ≠ 0, ∃ m1 : Fin 2 →₀ ℕ,
      m1 0 % 2 = 1 ∧ m1 1 % 2 = 0 ∧ (∀ m ∈ t1.support, w m ≤ w m1) ∧ t1.coeff m1 ≠ 0 ∧
      m1 0 + m1 1 < K ∧ (m1 = biExp 1 0 → 0 < t1.coeff m1) := fun hne1 => by
    obtain ⟨_, ⟨a, b, rfl, hcoeff, _⟩, hmax, hnz, hK⟩ :=
      hmkTop fs1 (fun f hf m hm => hD_list f (by simp [hf]) m hm) hne1 (biExp 1 0) (biExp 0 0) 2 1 (by norm_num)
        (by intro h; have := (biExp_inj h).1; omega)
        (by dsimp [w]; simp only [biExp_zero_apply, biExp_one_apply]; omega) hg1_mon (by simp)
    refine ⟨_, by simp only [Finsupp.add_apply, biExp_zero_apply]; omega,
      by simp only [Finsupp.add_apply, biExp_one_apply]; omega, hmax, hnz, hK, fun _ => ?_⟩
    change 0 < ((fs1.map fun f => f * f).sum * (2 * MvPolynomial.X 0 - 1)).coeff _; rw [hcoeff]; linarith
  have htop2 : ∀ hne2 : (fs2.map fun f => f * f).sum ≠ 0, ∃ m2 : Fin 2 →₀ ℕ,
      m2 0 % 2 = 0 ∧ m2 1 % 2 = 1 ∧ (∀ m ∈ t2.support, w m ≤ w m2) ∧ t2.coeff m2 ≠ 0 ∧ m2 0 + m2 1 < K :=
    fun hne2 => by
      obtain ⟨_, ⟨a, b, rfl, _, _⟩, hmax, hnz, hK⟩ :=
        hmkTop fs2 (fun f hf m hm => hD_list f (by simp [hf]) m hm) hne2 (biExp 0 1) (biExp 0 0) 2 1 (by norm_num)
          (by intro h; have := (biExp_inj h).2; omega)
          (by dsimp [w]; simp only [biExp_zero_apply, biExp_one_apply]; omega) hg2_mon (by simp)
      exact ⟨_, by simp only [Finsupp.add_apply, biExp_zero_apply]; omega,
        by simp only [Finsupp.add_apply, biExp_one_apply]; omega, hmax, hnz, hK⟩
  have htop3 : ∀ hne3 : (fs3.map fun f => f * f).sum ≠ 0, ∃ m3 : Fin 2 →₀ ℕ,
      m3 0 % 2 = 1 ∧ m3 1 % 2 = 1 ∧ (∀ m ∈ t3.support, w m ≤ w m3) ∧ t3.coeff m3 ≠ 0 ∧ m3 0 + m3 1 < K :=
    fun hne3 => by
      obtain ⟨_, ⟨a, b, rfl, _, _⟩, hmax, hnz, hK⟩ :=
        hmkTop fs3 (fun f hf m hm => hD_list f (by simp [hf]) m hm) hne3 (biExp 1 1) (biExp 0 0) (-1) (-1)
          (by norm_num) (by intro h; have := (biExp_inj h).1; omega)
          (by dsimp [w]; simp only [biExp_zero_apply, biExp_one_apply]; omega) hg3_mon (by simp)
      exact ⟨_, by simp only [Finsupp.add_apply, biExp_zero_apply]; omega,
        by simp only [Finsupp.add_apply, biExp_one_apply]; omega, hmax, hnz, hK⟩
  have htarget_coeff : ∀ m : Fin 2 →₀ ℕ, prestelTarget.coeff m ≠ 0 → m = biExp 0 0 ∨ m = biExp 1 0 :=
    fun m hm => by
      have htm : prestelTarget = MvPolynomial.monomial (biExp 0 0) 3 - MvPolynomial.monomial (biExp 1 0) 1 := by
        unfold prestelTarget
        rw [show (3 : MvPolynomial (Fin 2) ℝ) = MvPolynomial.C 3 from rfl, ← mul_one (MvPolynomial.C 3),
          h1_m, MvPolynomial.C_mul_monomial, mul_one, hx0_m]
      rw [htm] at hm; change (MvPolynomial.monomial (biExp 0 0) (3 : ℝ)).coeff m -
        (MvPolynomial.monomial (biExp 1 0) (1 : ℝ)).coeff m ≠ 0 at hm
      simp only [MvPolynomial.coeff_monomial] at hm
      by_cases h00 : biExp 0 0 = m <;> [exact Or.inl h00.symm; by_cases h10 : biExp 1 0 = m <;>
        [exact Or.inr h10.symm; exact False.elim (hm (by simp [h00, h10]))]]
  have htarget_neg10 : prestelTarget.coeff (biExp 1 0) = -1 := by
    unfold prestelTarget
    change (3 : MvPolynomial (Fin 2) ℝ).coeff (biExp 1 0) -
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ).coeff (biExp 1 0) = -1
    have h3 : ((3 : MvPolynomial (Fin 2) ℝ)).coeff (biExp 1 0) = 0 := by
      rw [show (3 : MvPolynomial (Fin 2) ℝ) = MvPolynomial.C 3 from rfl, MvPolynomial.coeff_C, ite_eq_right_iff]
      intro h0; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h0; simp at this
    rw [h3, hx0_m, MvPolynomial.coeff_monomial]; simp only [↓reduceIte]; norm_num
  let w0 : Nat := if h : t0 = 0 then 0 else w (htop0 h).choose
  let w1 : Nat := if h : (fs1.map fun f => f * f).sum = 0 then 0 else w (htop1 h).choose
  let w2 : Nat := if h : (fs2.map fun f => f * f).sum = 0 then 0 else w (htop2 h).choose
  let w3 : Nat := if h : (fs3.map fun f => f * f).sum = 0 then 0 else w (htop3 h).choose
  let wmax := max (max w0 w1) (max w2 w3)
  have ht_le : (∀ m ∈ t0.support, w m ≤ wmax) ∧ (∀ m ∈ t1.support, w m ≤ wmax) ∧
      (∀ m ∈ t2.support, w m ≤ wmax) ∧ (∀ m ∈ t3.support, w m ≤ wmax) :=
    ⟨fun m hm => by
      by_cases h : t0 = 0
      · simp [h] at hm
      · exact ((htop0 h).choose_spec.2.2.1 m hm).trans (by dsimp [wmax, w0]; simp only [h, ↓reduceDIte]; omega),
     fun m hm => by
      by_cases h : (fs1.map fun f => f * f).sum = 0
      · simp [t1, h] at hm
      · exact ((htop1 h).choose_spec.2.2.1 m hm).trans (by dsimp [wmax, w1]; simp only [h, ↓reduceDIte]; omega),
     fun m hm => by
      by_cases h : (fs2.map fun f => f * f).sum = 0
      · simp [t2, h] at hm
      · exact ((htop2 h).choose_spec.2.2.1 m hm).trans (by dsimp [wmax, w2]; simp only [h, ↓reduceDIte]; omega),
     fun m hm => by
      by_cases h : (fs3.map fun f => f * f).sum = 0
      · simp [t3, h] at hm
      · exact ((htop3 h).choose_spec.2.2.1 m hm).trans (by dsimp [wmax, w3]; simp only [h, ↓reduceDIte]; omega)⟩
  have hsum_coeff : ∀ m, prestelTarget.coeff m = t0.coeff m + t1.coeff m + t2.coeff m + t3.coeff m :=
    fun m => by rw [heq]; rfl
  have hcz : ∀ (P : MvPolynomial (Fin 2) ℝ) (M : Fin 2 →₀ ℕ),
      (∀ m ∈ P.support, w m < w M) → P.coeff M = 0 := fun P M hlt => by
    by_contra hnz; exact absurd (hlt M (MvPolynomial.mem_support_iff.mpr hnz)) (lt_irrefl _)
  have hwmax_ne0 : 0 < wmax := by
    by_contra! hw0; have hle0 : wmax = 0 := Nat.eq_zero_of_le_zero hw0
    have hzc : ∀ P : MvPolynomial (Fin 2) ℝ, (∀ m ∈ P.support, w m ≤ wmax) → P.coeff (biExp 1 0) = 0 :=
      fun P hle => hcz P (biExp 1 0) fun m hm => by
        have := (hle m hm).trans_eq hle0; dsimp [w] at *; simp; omega
    have hc := hsum_coeff (biExp 1 0)
    rw [hzc t0 ht_le.1, hzc t1 ht_le.2.1, hzc t2 ht_le.2.2.1, hzc t3 ht_le.2.2.2, htarget_neg10] at hc
    norm_num at hc
  have hkill : ∀ (M m_P : Fin 2 →₀ ℕ) (P : MvPolynomial (Fin 2) ℝ),
      w M = wmax → M 0 + M 1 < K → (∀ m ∈ P.support, w m ≤ w m_P) → w m_P ≤ wmax →
      m_P 0 + m_P 1 < K → (M 0 % 2 ≠ m_P 0 % 2 ∨ M 1 % 2 ≠ m_P 1 % 2) → P.coeff M = 0 := by
    intro M m_P P hWM hMK hP_le hmP_max hmPK hpar
    refine hcz P M fun m hm => lt_of_le_of_ne (((hP_le m hm).trans hmP_max).trans_eq hWM.symm) fun hweq => by
      have hweqm : w m_P = w M := le_antisymm (hmP_max.trans_eq hWM.symm) (hweq ▸ hP_le m hm)
      have heqm : m_P = M := biWeight_inj K 0 hmPK hMK (by simpa [w] using hweqm)
      rw [heqm] at hpar; omega
  have hk0 : ∀ M, w M = wmax → M 0 + M 1 < K → M 0 % 2 = 1 ∨ M 1 % 2 = 1 → t0.coeff M = 0 := fun M hWM hMK hpar => by
    by_cases h : t0 = 0
    · simp [h]
    · obtain ⟨p0, p1, hle, _, hK⟩ := (htop0 h).choose_spec
      exact hkill M _ t0 hWM hMK hle (by dsimp [wmax, w0]; simp only [h, ↓reduceDIte]; omega) hK (by omega)
  have hk1 : ∀ M, w M = wmax → M 0 + M 1 < K → M 0 % 2 = 0 ∨ M 1 % 2 = 1 → t1.coeff M = 0 := fun M hWM hMK hpar => by
    by_cases h : (fs1.map fun f => f * f).sum = 0
    · simp [t1, h]
    · obtain ⟨p0, p1, hle, _, hK, _⟩ := (htop1 h).choose_spec
      exact hkill M _ t1 hWM hMK hle (by dsimp [wmax, w1]; simp only [h, ↓reduceDIte]; omega) hK (by omega)
  have hk2 : ∀ M, w M = wmax → M 0 + M 1 < K → M 0 % 2 = 1 ∨ M 1 % 2 = 0 → t2.coeff M = 0 := fun M hWM hMK hpar => by
    by_cases h : (fs2.map fun f => f * f).sum = 0
    · simp [t2, h]
    · obtain ⟨p0, p1, hle, _, hK⟩ := (htop2 h).choose_spec
      exact hkill M _ t2 hWM hMK hle (by dsimp [wmax, w2]; simp only [h, ↓reduceDIte]; omega) hK (by omega)
  have hk3 : ∀ M, w M = wmax → M 0 + M 1 < K → M 0 % 2 = 0 ∨ M 1 % 2 = 0 → t3.coeff M = 0 := fun M hWM hMK hpar => by
    by_cases h : (fs3.map fun f => f * f).sum = 0
    · simp [t3, h]
    · obtain ⟨p0, p1, hle, _, hK⟩ := (htop3 h).choose_spec
      exact hkill M _ t3 hWM hMK hle (by dsimp [wmax, w3]; simp only [h, ↓reduceDIte]; omega) hK (by omega)
  rcases (by dsimp [wmax]; omega : wmax = w0 ∨ wmax = w1 ∨ wmax = w2 ∨ wmax = w3) with hw | hw | hw | hw
  · have h0 : t0 ≠ 0 := fun hz => by rw [hw, show w0 = 0 by simp [w0, hz]] at hwmax_ne0; omega
    obtain ⟨hp0, hp1, _, hnz, hK⟩ := (htop0 h0).choose_spec
    have hWM : w (htop0 h0).choose = wmax := by simpa [w0, h0] using hw.symm
    have hpc : prestelTarget.coeff (htop0 h0).choose ≠ 0 := by
      rw [hsum_coeff, hk1 _ hWM hK (Or.inl hp0), hk2 _ hWM hK (Or.inr hp1),
        hk3 _ hWM hK (Or.inl hp0), add_zero, add_zero, add_zero]; exact hnz
    rcases htarget_coeff _ hpc with h00 | h10
    · rw [h00] at hWM; dsimp [w] at hWM; simp at hWM; omega
    · rw [h10] at hp0; simp at hp0
  · have h1 : (fs1.map fun f => f * f).sum ≠ 0 := fun hz => by
      rw [hw, show w1 = 0 by simp [w1, hz]] at hwmax_ne0; omega
    obtain ⟨hp0, hp1, _, hnz, hK, hpos10⟩ := (htop1 h1).choose_spec
    have hWM : w (htop1 h1).choose = wmax := by simpa [w1, h1] using hw.symm
    have hpc : prestelTarget.coeff (htop1 h1).choose ≠ 0 := by
      rw [hsum_coeff, hk0 _ hWM hK (Or.inl hp0), hk2 _ hWM hK (Or.inl hp0),
        hk3 _ hWM hK (Or.inr hp1), zero_add, add_zero, add_zero]; exact hnz
    rcases htarget_coeff _ hpc with h00 | h10
    · rw [h00] at hp0; simp at hp0
    · have hpt := hpos10 h10; rw [h10] at hpt
      have hc := hsum_coeff (biExp 1 0)
      rw [← h10, hk0 _ hWM hK (Or.inl hp0), hk2 _ hWM hK (Or.inl hp0),
        hk3 _ hWM hK (Or.inr hp1), zero_add, add_zero, add_zero, h10, htarget_neg10] at hc
      linarith
  · have h2 : (fs2.map fun f => f * f).sum ≠ 0 := fun hz => by
      rw [hw, show w2 = 0 by simp [w2, hz]] at hwmax_ne0; omega
    obtain ⟨hp0, hp1, _, hnz, hK⟩ := (htop2 h2).choose_spec
    have hWM : w (htop2 h2).choose = wmax := by simpa [w2, h2] using hw.symm
    have hpc : prestelTarget.coeff (htop2 h2).choose ≠ 0 := by
      rw [hsum_coeff, hk0 _ hWM hK (Or.inr hp1), hk1 _ hWM hK (Or.inl hp0),
        hk3 _ hWM hK (Or.inl hp0), zero_add, zero_add, add_zero]; exact hnz
    rcases htarget_coeff _ hpc with h00 | h10 <;> [rw [h00] at hp1; rw [h10] at hp1] <;> simp at hp1
  · have h3 : (fs3.map fun f => f * f).sum ≠ 0 := fun hz => by
      rw [hw, show w3 = 0 by simp [w3, hz]] at hwmax_ne0; omega
    obtain ⟨hp0, hp1, _, hnz, hK⟩ := (htop3 h3).choose_spec
    have hWM : w (htop3 h3).choose = wmax := by simpa [w3, h3] using hw.symm
    have hpc : prestelTarget.coeff (htop3 h3).choose ≠ 0 := by
      rw [hsum_coeff, hk0 _ hWM hK (Or.inl hp0), hk1 _ hWM hK (Or.inr hp1),
        hk2 _ hWM hK (Or.inl hp0), zero_add, zero_add, zero_add]; exact hnz
    rcases htarget_coeff _ hpc with h00 | h10
    · rw [h00] at hp0; simp at hp0
    · rw [h10] at hp1; simp at hp1

end PrestelSeparation
