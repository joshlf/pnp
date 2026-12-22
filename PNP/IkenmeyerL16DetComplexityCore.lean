/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.CaiChenLiCharNe2HessianCore

/-!
# Algebraic Complexity Models: Determinants, ABPs, IMMs, and Quantitative Comparisons

This module formalizes the computational models, complexity measures, and exact model-comparison
web from Christian Ikenmeyer and J. M. Landsberg, *"On the complexity of the permanent in various
computational models"* (*J. Pure Appl. Algebra* 221(12):2911-2927, 2017; `arXiv:1610.00159v1`),
Sections 2, 3 (Proposition 3.1), and 4 (Theorem 4.1(1),(3a),(4),(5), with Remark 4.5 models), anchored directly
on `PNP.CaiChenLiCharNe2HessianCore` (`AffineDetRep`, `HasDetRep`, `formalHessian`).

## Main Results

1. **Affine Forms and Regular / Rank-`k` Determinantal Representations (`Section 1`):**
   - Defines `AffineForm R sigma`, `linToPoly`, `linMatrix`, `IsRegularDetRep`,
     `HasRegularDetRep`, `IsRankKDetRep`, `HasRankKDetRep`, `HasRankKRegularDetRep`, `dc`, `rdc`.
   - Establishes row-scaling and negation transformations preserving rank bounds and regularity.
2. **ABPs, Layered ABPs, Degree-Layered ABPs, Rectangular IMMs, and Matrix Powering (`Section 2`):**
   - Defines topologically ordered acyclic `ABP`, `LayeredABP`, and `DegLayeredABP`, together with
     rectangular affine `RectIMM`, homogeneous `HomogIMM`, trace-form `TraceHomogIMM`, and
     homogeneous matrix powering `HomogMatPow`, and their complexity measures `abpc`, `labpc`,
     `dlabpc`, `immc`, `himmc`, `traceHimmc`, and `hmpc`.
   - Proves strict upper-triangular nilpotency, the path-sum inverse identity `(1 - A) * pathSum = 1`,
     and homogeneity of degree-layered ABPs.
3. **Exact Layered-ABP / Rectangular-IMM Equivalence (`Section 3`, Theorem 4.1(4)):**
   - Proves via a monotone layer-packing bijection `layerPack` that
     `HasLayeredABP R P (n + 1) <-> HasRectIMM R P n` and
     `HasDegLayeredABP R d P (n + 1) <-> HasHomogIMM R d P n`.
4. **Proposition 3.1 with Repaired Sign Parity (`Section 4`):**
   - Constructs the `(n - 1) x (n - 1)` matrix `Gamma_loops` from any `LayeredABP` of size `n >= 2`
     and length `L >= 1` by identifying source and sink and adding unit self-loops on non-root
     vertices.
   - Proves via explicit block Schur-complement elimination that `det(A) = (-1)^(L - 1) * P` over
     every commutative ring, yielding `dc P <= labpc P - 1` and (when `eval 0 P = 0`)
     `rdc P <= labpc P - 1` over every field, plus explicit `L = 1` and `L = 2` sign witnesses.
5. **Theorem 4.1(5) Repaired Homogenization & Constant-Path Contraction (`Section 5`):**
   - Proves `homogeneousComponent d (G.eval) = ((C * A_1)^d * C)_{src, snk}` for every `ABP`,
     converting any size-`n` `ABP` for a homogeneous degree-`d` polynomial (`1 <= d`) to a
     `DegLayeredABP` of size `2 + (d - 1) * n <= (d + 1) * n`, handling constant sink edges cleanly.
   - Provides explicit witnesses for the 1-indexed truncation bug and constant sink-edge deletion.
6. **Universality and Unconditional Theorem 4.1(1),(3a),(4),(5) (`Section 6`):**
   - Proves universality of `RectIMM`, `LayeredABP`, `ABP`, `AffineDetRep`, `DegLayeredABP`, and
     `HomogIMM` via a direct parallel-monomial lane construction, yielding unconditional `sInf`
     inequalities `dc <= labpc - 1`, `rdc <= labpc - 1`, `dc <= rdc`, `labpc = immc + 1`,
     `dlabpc = himmc + 1`, and `abpc <= labpc <= dlabpc <= (d + 1) * abpc`.
-/

set_option autoImplicit false

namespace PNP.IkenmeyerL16DetComplexityCore

open PNP.CaiChenLiCharNe2HessianCore

private theorem ite_eq_left {P : Prop} [Decidable P] {alpha : Sort*} {a b : alpha} (h : P) :
    (if P then a else b) = a := by simp [h]

private theorem ite_eq_right {P : Prop} [Decidable P] {alpha : Sort*} {a b : alpha} (h : Not P) :
    (if P then a else b) = b := by simp [h]

private theorem dite_eq_left {P : Prop} [Decidable P] {alpha : Sort*}
    {a : P -> alpha} {b : Not P -> alpha} (h : P) :
    (if hp : P then a hp else b hp) = a h := by simp [h]

private theorem dite_eq_right {P : Prop} [Decidable P] {alpha : Sort*}
    {a : P -> alpha} {b : Not P -> alpha} (h : Not P) :
    (if hp : P then a hp else b hp) = b h := by simp [h]

private theorem field_mul_inv_cancel {F : Type*} [Field F] {c : F} (hc : Ne c 0) :
    c * Inv.inv c = 1 := by
  simpa using Units.mul_inv (Units.mk0 c hc)

private theorem field_inv_mul_cancel {F : Type*} [Field F] {c : F} (hc : Ne c 0) :
    Inv.inv c * c = 1 := by
  rw [mul_comm]
  exact field_mul_inv_cancel hc

/-! ## Section 1: Affine Forms and Regular / Rank-k Determinantal Representations -/

section AffineAndDetRep

/-- An affine-linear form `c + sum_s a_s * X_s` over a ring `R` in variables indexed by `sigma`. -/
@[ext]
structure AffineForm (R : Type*) (sigma : Type*) where
  -- Constant coefficient.
  constTerm : R
  -- Homogeneous linear coefficients indexed by `sigma`.
  linCoeff : sigma -> R

/-- The zero affine-linear form. -/
def AffineForm.zero {R : Type*} [Zero R] {sigma : Type*} : AffineForm R sigma :=
  { constTerm := 0, linCoeff := fun _ => 0 }

/-- A constant affine-linear form. -/
def AffineForm.const {R : Type*} [Zero R] {sigma : Type*} (c : R) : AffineForm R sigma :=
  { constTerm := c, linCoeff := fun _ => 0 }

/-- A single-variable homogeneous linear form `c * X_s`. -/
def AffineForm.var {R : Type*} [Zero R] {sigma : Type*} [DecidableEq sigma]
    (s : sigma) (c : R) : AffineForm R sigma :=
  { constTerm := 0, linCoeff := fun t => if t = s then c else 0 }

/-- A purely homogeneous linear form `sum_s a_s * X_s`. -/
def AffineForm.linear {R : Type*} [Zero R] {sigma : Type*} (a : sigma -> R) :
    AffineForm R sigma :=
  { constTerm := 0, linCoeff := a }

/-- Pointwise addition of affine-linear forms. -/
def AffineForm.add {R : Type*} [Add R] {sigma : Type*}
    (f g : AffineForm R sigma) : AffineForm R sigma :=
  { constTerm := f.constTerm + g.constTerm
    linCoeff := fun s => f.linCoeff s + g.linCoeff s }

/-- Pointwise negation of an affine-linear form. -/
def AffineForm.neg {R : Type*} [Neg R] {sigma : Type*}
    (f : AffineForm R sigma) : AffineForm R sigma :=
  { constTerm := -f.constTerm, linCoeff := fun s => -f.linCoeff s }

/-- Scalar multiplication of an affine-linear form. -/
def AffineForm.smul {R : Type*} [Mul R] {sigma : Type*}
    (c : R) (f : AffineForm R sigma) : AffineForm R sigma :=
  { constTerm := c * f.constTerm, linCoeff := fun s => c * f.linCoeff s }

/-- Convert a homogeneous linear coefficient map `a : sigma -> R` into `MvPolynomial sigma R`. -/
noncomputable def linToPoly {R : Type*} [CommSemiring R] {sigma : Type*} [Fintype sigma]
    (a : sigma -> R) : MvPolynomial sigma R :=
  Finset.sum Finset.univ (fun s : sigma => MvPolynomial.C (a s) * MvPolynomial.X s)

/-- Convert an `AffineForm R sigma` into its multivariate polynomial `C c + sum_s C (a s) * X s`. -/
noncomputable def AffineForm.toPoly {R : Type*} [CommSemiring R] {sigma : Type*} [Fintype sigma]
    (f : AffineForm R sigma) : MvPolynomial sigma R :=
  MvPolynomial.C f.constTerm + linToPoly f.linCoeff

/-- `linToPoly` of the zero map is `0`. -/
@[simp] theorem linToPoly_zero {R : Type*} [CommSemiring R] {sigma : Type*} [Fintype sigma] :
    linToPoly (fun _ : sigma => (0 : R)) = 0 := by
  simp [linToPoly]

/-- `linToPoly` is additive. -/
theorem linToPoly_add {R : Type*} [CommSemiring R] {sigma : Type*} [Fintype sigma]
    (a b : sigma -> R) :
    linToPoly (fun s => a s + b s) = linToPoly a + linToPoly b := by
  simp only [linToPoly, map_add, add_mul, Finset.sum_add_distrib]

/-- `linToPoly` commutes with scalar multiplication. -/
theorem linToPoly_smul {R : Type*} [CommSemiring R] {sigma : Type*} [Fintype sigma]
    (c : R) (a : sigma -> R) :
    linToPoly (fun s => c * a s) = MvPolynomial.C c * linToPoly a := by
  simp only [linToPoly, map_mul, Finset.mul_sum, mul_assoc]

/-- `linToPoly` commutes with finite sums. -/
theorem linToPoly_sum {R : Type*} [CommSemiring R] {sigma idx : Type*} [Fintype sigma]
    (S : Finset idx) (a : idx -> sigma -> R) :
    linToPoly (fun s => Finset.sum S (fun i => a i s)) =
      Finset.sum S (fun i => linToPoly (a i)) := by
  simp only [linToPoly, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- `linToPoly` is homogeneous of degree `1`. -/
theorem linToPoly_isHomogeneous {R : Type*} [CommSemiring R] {sigma : Type*} [Fintype sigma]
    (a : sigma -> R) :
    (linToPoly a).IsHomogeneous 1 := by
  unfold linToPoly
  apply MvPolynomial.IsHomogeneous.sum
  intro s _
  have h1 : (MvPolynomial.C (a s) : MvPolynomial sigma R).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C sigma (a s)
  have h2 : (MvPolynomial.X s : MvPolynomial sigma R).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X R s
  simpa using h1.mul h2

/-- `toPoly` of `AffineForm.zero` is `0`. -/
@[simp] theorem AffineForm.toPoly_zero {R : Type*} [CommSemiring R] {sigma : Type*} [Fintype sigma] :
    (AffineForm.zero : AffineForm R sigma).toPoly = 0 := by
  simp [AffineForm.toPoly, AffineForm.zero]

/-- `toPoly` of `AffineForm.const c` is `MvPolynomial.C c`. -/
@[simp] theorem AffineForm.toPoly_const {R : Type*} [CommSemiring R] {sigma : Type*} [Fintype sigma]
    (c : R) :
    (AffineForm.const c : AffineForm R sigma).toPoly = MvPolynomial.C c := by
  simp [AffineForm.toPoly, AffineForm.const]

/-- `toPoly` of `AffineForm.linear a` is `linToPoly a`. -/
@[simp] theorem AffineForm.toPoly_linear {R : Type*} [CommSemiring R] {sigma : Type*}
    [Fintype sigma] (a : sigma -> R) :
    (AffineForm.linear a : AffineForm R sigma).toPoly = linToPoly a := by
  simp [AffineForm.toPoly, AffineForm.linear]

/-- `toPoly` of `AffineForm.var s c` is `C c * X s`. -/
@[simp] theorem AffineForm.toPoly_var {R : Type*} [CommSemiring R] {sigma : Type*}
    [Fintype sigma] [DecidableEq sigma] (s : sigma) (c : R) :
    (AffineForm.var s c : AffineForm R sigma).toPoly = MvPolynomial.C c * MvPolynomial.X s := by
  simp only [AffineForm.toPoly, AffineForm.var, map_zero, zero_add, linToPoly]
  rw [Finset.sum_eq_single s]
  . simp
  . intro t _ hts; simp [hts]
  . intro hs; exact False.elim (hs (Finset.mem_univ s))

/-- `toPoly` is additive. -/
theorem AffineForm.toPoly_add {R : Type*} [CommSemiring R] {sigma : Type*} [Fintype sigma]
    (f g : AffineForm R sigma) :
    (f.add g).toPoly = f.toPoly + g.toPoly := by
  simp only [AffineForm.toPoly, AffineForm.add, map_add, linToPoly_add]
  ring

/-- `toPoly` commutes with scalar multiplication. -/
theorem AffineForm.toPoly_smul {R : Type*} [CommSemiring R] {sigma : Type*} [Fintype sigma]
    (c : R) (f : AffineForm R sigma) :
    (f.smul c).toPoly = MvPolynomial.C c * f.toPoly := by
  simp only [AffineForm.toPoly, AffineForm.smul, map_mul, linToPoly_smul]
  ring

/-- Evaluating `AffineForm.toPoly` at `0` recovers `constTerm`. -/
@[simp] theorem AffineForm.eval_zero_toPoly {R : Type*} [CommSemiring R] {sigma : Type*}
    [Fintype sigma] (f : AffineForm R sigma) :
    MvPolynomial.eval (fun _ : sigma => (0 : R)) f.toPoly = f.constTerm := by
  simp [AffineForm.toPoly, linToPoly]

/-- Evaluating `linToPoly a` at `0` gives `0`. -/
@[simp] theorem eval_zero_linToPoly {R : Type*} [CommSemiring R] {sigma : Type*} [Fintype sigma]
    (a : sigma -> R) :
    MvPolynomial.eval (fun _ : sigma => (0 : R)) (linToPoly a) = 0 := by
  simp [linToPoly]

/-- Matrix of linear-coefficient slices `X^s` extracted from an `AffineDetRep`. -/
def linMatrix {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {f : MvPolynomial sigma R} {n : Nat}
    (rep : AffineDetRep R f n) (s : sigma) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => rep.linPart (i, j) s

/-- Regularity of a determinantal expression (`1 <= n` and `rank(Lambda) = n - 1`). -/
def IsRegularDetRep {F : Type*} [Field F] {sigma : Type*} [Fintype sigma]
    {f : MvPolynomial sigma F} {n : Nat} (rep : AffineDetRep F f n) : Prop :=
  1 <= n /\ rep.constPart.rank = n - 1

/-- Predicate asserting that `f` admits a size-`n` regular determinantal expression. -/
def HasRegularDetRep (F : Type*) [Field F] {sigma : Type*} [Fintype sigma]
    (f : MvPolynomial sigma F) (n : Nat) : Prop :=
  Exists fun rep : AffineDetRep F f n => IsRegularDetRep rep

/-- Rank-`k` property of a determinantal expression: every slice `X^s` has rank at most `k`. -/
def IsRankKDetRep {F : Type*} [Field F] {sigma : Type*} [Fintype sigma]
    {f : MvPolynomial sigma F} {n : Nat} (rep : AffineDetRep F f n) (k : Nat) : Prop :=
  forall s : sigma, (linMatrix rep s).rank <= k

/-- Predicate asserting that `f` admits a size-`n` rank-`k` determinantal expression. -/
def HasRankKDetRep (F : Type*) [Field F] {sigma : Type*} [Fintype sigma]
    (f : MvPolynomial sigma F) (n k : Nat) : Prop :=
  Exists fun rep : AffineDetRep F f n => IsRankKDetRep rep k

/-- Predicate asserting that `f` admits a size-`n` rank-`k` regular determinantal expression. -/
def HasRankKRegularDetRep (F : Type*) [Field F] {sigma : Type*} [Fintype sigma]
    (f : MvPolynomial sigma F) (n k : Nat) : Prop :=
  Exists fun rep : AffineDetRep F f n => IsRegularDetRep rep /\ IsRankKDetRep rep k

/-- Determinantal complexity `dc(f)`: smallest `n >= 1` with a size-`n` affine determinantal
representation. -/
noncomputable def dc (R : Type*) [CommRing R] {sigma : Type*} [Fintype sigma]
    (f : MvPolynomial sigma R) : Nat :=
  sInf { n : Nat | 1 <= n /\ HasDetRep R f n }

/-- Regular determinantal complexity `rdc(f)`: smallest `n >= 1` with a size-`n` regular
determinantal representation (`rank(Lambda) = n - 1`). -/
noncomputable def rdc (F : Type*) [Field F] {sigma : Type*} [Fintype sigma]
    (f : MvPolynomial sigma F) : Nat :=
  sInf { n : Nat | HasRegularDetRep F f n }

/-- Any regular determinantal representation yields a determinantal representation of the same
size (`dc <= rdc` whenever regular representations exist). -/
theorem dc_le_rdc_of_exists {F : Type*} [Field F] {sigma : Type*} [Fintype sigma]
    {f : MvPolynomial sigma F} (h : Exists fun n => HasRegularDetRep F f n) :
    dc F f <= rdc F f := by
  have hmem : HasRegularDetRep F f (rdc F f) := Nat.sInf_mem h
  cases hmem with
  | intro rep hreg =>
    exact Nat.sInf_le (And.intro hreg.1 (Nonempty.intro rep))

/-- The diagonal matrix scaling index `0` by `c` and leaving all other indices fixed. -/
def scaleFirstDiag (R : Type*) [CommRing R] (n : Nat) (c : R) : Matrix (Fin n) (Fin n) R :=
  Matrix.diagonal fun i : Fin n => if i.val = 0 then c else 1

/-- Determinant of `scaleFirstDiag R n c` is `c` whenever `1 <= n`. -/
theorem det_scaleFirstDiag {R : Type*} [CommRing R] {n : Nat} (hn : 1 <= n) (c : R) :
    (scaleFirstDiag R n c).det = c := by
  rw [scaleFirstDiag, Matrix.det_diagonal]
  rw [Finset.prod_eq_single (Fin.mk 0 hn)]
  . simp
  . intro i _ hi
    have hne : Ne i.val 0 := fun hz => hi (Fin.ext hz)
    simp [hne]
  . intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Scaling row `0` of an `AffineDetRep` by `c` yields an `AffineDetRep` of `C c * f`. -/
def scaleFirstRowDetRep {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {f : MvPolynomial sigma R} {n : Nat} (hn : 1 <= n)
    (rep : AffineDetRep R f n) (c : R) :
    AffineDetRep R (MvPolynomial.C c * f) n where
  constPart := scaleFirstDiag R n c * rep.constPart
  linPart := fun p s => (if p.1.val = 0 then c else 1) * rep.linPart p s
  det_eq := by
    let D : Matrix (Fin n) (Fin n) (MvPolynomial sigma R) :=
      (scaleFirstDiag R n c).map MvPolynomial.C
    let MA : Matrix (Fin n) (Fin n) (MvPolynomial sigma R) := Matrix.of fun i j =>
      MvPolynomial.C (rep.constPart i j) +
        Finset.sum Finset.univ (fun s : sigma =>
          MvPolynomial.C (rep.linPart (i, j) s) * MvPolynomial.X s)
    have hmat :
        Matrix.of (fun i j =>
          MvPolynomial.C ((scaleFirstDiag R n c * rep.constPart) i j) +
            Finset.sum Finset.univ (fun s : sigma =>
              MvPolynomial.C ((if i.val = 0 then c else 1) * rep.linPart (i, j) s) *
                MvPolynomial.X s)) = D * MA := by
      ext i j
      simp only [Matrix.of_apply, D, MA, scaleFirstDiag, Matrix.diagonal_mul]
      have hdiag : (Matrix.diagonal (fun k : Fin n => if k.val = 0 then c else 1)).map
          (MvPolynomial.C : RingHom R (MvPolynomial sigma R)) =
          Matrix.diagonal (fun k : Fin n => MvPolynomial.C (if k.val = 0 then c else 1)) := by
        ext a b
        by_cases hab : a = b
        . subst hab; simp
        . simp [hab]
      rw [hdiag, Matrix.diagonal_mul]
      simp only [Matrix.of_apply, map_mul, mul_add, Finset.mul_sum, mul_assoc]
    rw [hmat, Matrix.det_mul, rep.det_eq]
    have hdetD : D.det = MvPolynomial.C c := by
      have h1 := (RingHom.map_det (MvPolynomial.C : RingHom R (MvPolynomial sigma R))
        (scaleFirstDiag R n c)).symm
      rw [det_scaleFirstDiag hn c] at h1
      exact h1
    rw [hdetD]

/-- Scaling row `0` by a nonzero scalar preserves matrix rank. -/
theorem rank_scaleFirstDiag_mul {F : Type*} [Field F] {n : Nat} {c : F} (hc : Ne c 0)
    (M : Matrix (Fin n) (Fin n) F) :
    (scaleFirstDiag F n c * M).rank = M.rank := by
  have hinv : scaleFirstDiag F n (Inv.inv c) * (scaleFirstDiag F n c * M) = M := by
    ext i j
    simp only [scaleFirstDiag, Matrix.diagonal_mul]
    by_cases hi : i.val = 0
    . rw [ite_eq_left hi, ite_eq_left hi, <- mul_assoc, field_inv_mul_cancel hc, one_mul]
    . simp [hi]
  apply le_antisymm
  . exact Matrix.rank_mul_le_right _ _
  . calc M.rank
        = (scaleFirstDiag F n (Inv.inv c) * (scaleFirstDiag F n c * M)).rank :=
          congrArg Matrix.rank hinv.symm
      _ <= (scaleFirstDiag F n c * M).rank := Matrix.rank_mul_le_right _ _

/-- Scaling row `0` by a nonzero scalar preserves `IsRegularDetRep`. -/
theorem scaleFirstRowDetRep_isRegular {F : Type*} [Field F] {sigma : Type*} [Fintype sigma]
    {f : MvPolynomial sigma F} {n : Nat} (hn : 1 <= n)
    {rep : AffineDetRep F f n} (hreg : IsRegularDetRep rep) {c : F} (hc : Ne c 0) :
    IsRegularDetRep (scaleFirstRowDetRep hn rep c) := by
  refine And.intro hn ?_
  simpa [scaleFirstRowDetRep, rank_scaleFirstDiag_mul hc] using hreg.2

/-- Scaling row `0` by a nonzero scalar preserves `IsRankKDetRep`. -/
theorem scaleFirstRowDetRep_isRankK {F : Type*} [Field F] {sigma : Type*} [Fintype sigma]
    {f : MvPolynomial sigma F} {n : Nat} (hn : 1 <= n)
    {rep : AffineDetRep F f n} {k : Nat} (hrk : IsRankKDetRep rep k) {c : F} (hc : Ne c 0) :
    IsRankKDetRep (scaleFirstRowDetRep hn rep c) k := by
  intro s
  have hmat : linMatrix (scaleFirstRowDetRep hn rep c) s =
      scaleFirstDiag F n c * linMatrix rep s := by
    ext i j
    simp [linMatrix, scaleFirstRowDetRep, scaleFirstDiag, Matrix.diagonal_mul]
  rw [hmat, rank_scaleFirstDiag_mul hc]
  exact hrk s

/-- Negating row `0` of an `AffineDetRep` of `-f` yields an `AffineDetRep` of `f`. -/
noncomputable def negFirstRowDetRep {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {f : MvPolynomial sigma R} {n : Nat} (hn : 1 <= n)
    (rep : AffineDetRep R (-f) n) : AffineDetRep R f n where
  constPart := (scaleFirstRowDetRep hn rep (-1 : R)).constPart
  linPart := (scaleFirstRowDetRep hn rep (-1 : R)).linPart
  det_eq := by
    have h := (scaleFirstRowDetRep hn rep (-1 : R)).det_eq
    simpa using h

/-- Negating row `0` preserves `IsRegularDetRep`. -/
theorem negFirstRowDetRep_isRegular {F : Type*} [Field F] {sigma : Type*} [Fintype sigma]
    {f : MvPolynomial sigma F} {n : Nat} (hn : 1 <= n)
    {rep : AffineDetRep F (-f) n} (hreg : IsRegularDetRep rep) :
    IsRegularDetRep (negFirstRowDetRep hn rep) := by
  have hm1 : Ne (-1 : F) 0 := neg_ne_zero.mpr one_ne_zero
  exact scaleFirstRowDetRep_isRegular hn hreg hm1

end AffineAndDetRep

/-! ## Section 2: Strictly Upper-Triangular Nilpotency, ABPs, Layered ABPs, and IMMs -/

section ABPAndIMM

/-- A strictly upper-triangular matrix `M` satisfies `(M ^ k) i j = 0` whenever `j.val < i.val + k`. -/
theorem strictlyUpper_pow_apply_eq_zero {S : Type*} [Semiring S] {n : Nat}
    (M : Matrix (Fin n) (Fin n) S)
    (hU : forall i j : Fin n, j.val <= i.val -> M i j = 0) :
    forall (k : Nat) (i j : Fin n), j.val < i.val + k -> (M ^ k) i j = 0 := by
  intro k
  induction k with
  | zero =>
    intro i j hij
    have hne : Ne i j := fun heq => by subst heq; omega
    simp [hne]
  | succ k ih =>
    intro i j hij
    rw [pow_succ, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro r _
    by_cases hr : r.val < i.val + k
    . rw [ih i r hr, zero_mul]
    . have hle : j.val <= r.val := by omega
      rw [hU r j hle, mul_zero]

/-- Every strictly upper-triangular `n x n` matrix satisfies `M ^ n = 0`. -/
theorem strictlyUpper_pow_eq_zero {S : Type*} [Semiring S] {n : Nat}
    (M : Matrix (Fin n) (Fin n) S)
    (hU : forall i j : Fin n, j.val <= i.val -> M i j = 0) :
    M ^ n = 0 := by
  ext i j
  exact strictlyUpper_pow_apply_eq_zero M hU n i j (by omega)

/-- Every strictly upper-triangular `n x n` matrix satisfies `M ^ k = 0` for all `n <= k`. -/
theorem strictlyUpper_pow_eq_zero_of_ge {S : Type*} [Semiring S] {n k : Nat}
    (M : Matrix (Fin n) (Fin n) S)
    (hU : forall i j : Fin n, j.val <= i.val -> M i j = 0) (hk : n <= k) :
    M ^ k = 0 := by
  ext i j
  exact strictlyUpper_pow_apply_eq_zero M hU k i j (by omega)

/-- Product of an upper-triangular and a strictly upper-triangular matrix is strictly upper. -/
theorem strictlyUpper_mul_left {S : Type*} [Semiring S] {n : Nat}
    (U M : Matrix (Fin n) (Fin n) S)
    (hU : forall i j : Fin n, j.val < i.val -> U i j = 0)
    (hM : forall i j : Fin n, j.val <= i.val -> M i j = 0) :
    forall i j : Fin n, j.val <= i.val -> (U * M) i j = 0 := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro r _
  by_cases hr : r.val < i.val
  . rw [hU i r hr, zero_mul]
  . have hjr : j.val <= r.val := by omega
    rw [hM r j hjr, mul_zero]

/-- Geometric-series inverse identity for a nilpotent matrix: `(1 - M) * sum_{k < n} M^k = 1`. -/
theorem one_sub_mul_geomSum {S : Type*} [Ring S] {n : Nat}
    (M : Matrix (Fin n) (Fin n) S) (hM : M ^ n = 0) :
    (1 - M) * Finset.sum (Finset.range n) (fun k => M ^ k) = 1 := by
  have htel :
      (1 - M) * Finset.sum (Finset.range n) (fun k => M ^ k) = 1 - M ^ n := by
    rw [sub_mul, one_mul, Finset.mul_sum]
    have hshift :
        Finset.sum (Finset.range n) (fun k => M * M ^ k) =
          Finset.sum (Finset.range n) (fun k => M ^ (k + 1)) :=
      Finset.sum_congr rfl fun k _ => (pow_succ' M k).symm
    rw [hshift]
    have htele : forall t : Nat,
        Finset.sum (Finset.range t) (fun k => M ^ k) -
          Finset.sum (Finset.range t) (fun k => M ^ (k + 1)) = 1 - M ^ t := by
      intro t
      induction t with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ,
          sub_add_eq_sub_sub, add_sub_right_comm, ih]
        abel
    exact htele n
  rw [htel, hM, sub_zero]

/-- Right-side geometric-series inverse identity: `(sum_{k < n} M^k) * (1 - M) = 1`. -/
theorem geomSum_mul_one_sub {S : Type*} [Ring S] {n : Nat}
    (M : Matrix (Fin n) (Fin n) S) (hM : M ^ n = 0) :
    Finset.sum (Finset.range n) (fun k => M ^ k) * (1 - M) = 1 := by
  have htel :
      Finset.sum (Finset.range n) (fun k => M ^ k) * (1 - M) = 1 - M ^ n := by
    rw [mul_sub, mul_one, Finset.sum_mul]
    have hshift :
        Finset.sum (Finset.range n) (fun k => M ^ k * M) =
          Finset.sum (Finset.range n) (fun k => M ^ (k + 1)) :=
      Finset.sum_congr rfl fun k _ => (pow_succ M k).symm
    rw [hshift]
    have htele : forall t : Nat,
        Finset.sum (Finset.range t) (fun k => M ^ k) -
          Finset.sum (Finset.range t) (fun k => M ^ (k + 1)) = 1 - M ^ t := by
      intro t
      induction t with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ,
          sub_add_eq_sub_sub, add_sub_right_comm, ih]
        abel
    exact htele n
  rw [htel, hM, sub_zero]

/-- Determinant of a unit upper-triangular matrix `1 + N` (`N` strictly upper-triangular) is `1`. -/
theorem det_one_add_strictlyUpper {R : Type*} [CommRing R] {n : Nat}
    (N : Matrix (Fin n) (Fin n) R)
    (hN : forall i j : Fin n, j.val <= i.val -> N i j = 0) :
    (1 + N).det = 1 := by
  have htri : Matrix.BlockTriangular (1 + N) id := by
    intro i j hij
    have hlt : j.val < i.val := hij
    have hne : Ne i j := fun h => by subst h; omega
    simp only [Matrix.add_apply, Matrix.one_apply, ite_eq_right hne, zero_add]
    exact hN i j (Nat.le_of_lt hlt)
  rw [Matrix.det_of_isUpperTriangular htri]
  apply Finset.prod_eq_one
  intro i _
  simp only [Matrix.add_apply, Matrix.one_apply_eq, hN i i (le_refl _), add_zero]

/-- An Algebraic Branching Program (ABP) of size `n >= 2` on topologically ordered vertices `Fin n`,
with distinct source `src`, sink `snk`, and affine-linear edge labels `edgeWeight`. -/
structure ABP (R : Type*) [Zero R] (sigma : Type*) (n : Nat) where
  -- At least two vertices (distinct source and sink).
  size_ge_two : 2 <= n
  -- Source vertex.
  src : Fin n
  -- Sink vertex.
  snk : Fin n
  -- Source and sink are distinct.
  src_ne_snk : Ne src snk
  -- Affine-linear weight on each directed edge `u -> v`.
  edgeWeight : Fin n -> Fin n -> AffineForm R sigma
  -- Acyclicity via topological ordering: nonzero edges strictly increase vertex index.
  acyclic : forall u v : Fin n, v.val <= u.val -> edgeWeight u v = AffineForm.zero

/-- The polynomial adjacency matrix of an `ABP`. -/
noncomputable def ABP.adjMatrix {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {n : Nat} (G : ABP R sigma n) : Matrix (Fin n) (Fin n) (MvPolynomial sigma R) :=
  Matrix.of fun u v => (G.edgeWeight u v).toPoly

/-- Strict upper-triangularity of `ABP.adjMatrix`. -/
theorem ABP.adjMatrix_strictlyUpper {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {n : Nat} (G : ABP R sigma n) (u v : Fin n) (h : v.val <= u.val) :
    G.adjMatrix u v = 0 := by
  simp [ABP.adjMatrix, G.acyclic u v h]

/-- Nilpotency of `ABP.adjMatrix`. -/
theorem ABP.adjMatrix_pow_eq_zero {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {n : Nat} (G : ABP R sigma n) :
    G.adjMatrix ^ n = 0 :=
  strictlyUpper_pow_eq_zero G.adjMatrix G.adjMatrix_strictlyUpper

/-- All-pairs directed path-weight matrix `sum_{k < n} A^k` of an `ABP`. -/
noncomputable def ABP.pathSum {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {n : Nat} (G : ABP R sigma n) : Matrix (Fin n) (Fin n) (MvPolynomial sigma R) :=
  Finset.sum (Finset.range n) (fun k => G.adjMatrix ^ k)

/-- The polynomial computed by an `ABP` at vertex `v` (`Gamma_v`). -/
noncomputable def ABP.evalVertex {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {n : Nat} (G : ABP R sigma n) (v : Fin n) : MvPolynomial sigma R :=
  G.pathSum G.src v

/-- The output polynomial computed by an `ABP` (`Gamma_t`). -/
noncomputable def ABP.eval {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {n : Nat} (G : ABP R sigma n) : MvPolynomial sigma R :=
  G.evalVertex G.snk

/-- Path-sum vertex recurrence: `Gamma_v = [v = s] + sum_u Gamma_u * w(u, v)`. -/
theorem ABP.evalVertex_recurrence {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {n : Nat} (G : ABP R sigma n) (v : Fin n) :
    G.evalVertex v =
      (if G.src = v then (1 : MvPolynomial sigma R) else 0) +
        Finset.sum Finset.univ (fun u : Fin n => G.evalVertex u * G.adjMatrix u v) := by
  have hinv := geomSum_mul_one_sub G.adjMatrix G.adjMatrix_pow_eq_zero
  have hentry := congrArg (fun M => M G.src v) hinv
  change (G.pathSum * (1 - G.adjMatrix)) G.src v = (1 : Matrix (Fin n) (Fin n) _) G.src v at hentry
  rw [mul_sub, mul_one, Matrix.sub_apply, Matrix.one_apply] at hentry
  have hadd : G.pathSum G.src v =
      (if G.src = v then 1 else 0) + (G.pathSum * G.adjMatrix) G.src v :=
    eq_add_of_sub_eq hentry
  simpa [ABP.evalVertex, Matrix.mul_apply] using hadd

/-- A layered ABP of size `n >= 2` and length `numLayers >= 1` (Definition 2.1): source is the
unique vertex in layer `0`, sink is the unique vertex in layer `numLayers`, and every nonzero edge
goes strictly from layer `i` to layer `i + 1`. -/
structure LayeredABP (R : Type*) [Zero R] (sigma : Type*) (n : Nat) extends ABP R sigma n where
  -- Number of edge layers `L >= 1`.
  numLayers : Nat
  -- At least one edge layer so source and sink lie in distinct layers.
  numLayers_ge_one : 1 <= numLayers
  -- Layer assignment `0 <= layer v <= numLayers`.
  layer : Fin n -> Fin (numLayers + 1)
  -- Source lies in layer `0`.
  layer_src : (layer src).val = 0
  -- Sink lies in layer `numLayers`.
  layer_snk : (layer snk).val = numLayers
  -- Source is the unique vertex in layer `0`.
  unique_src : forall v : Fin n, (layer v).val = 0 -> v = src
  -- Sink is the unique vertex in layer `numLayers`.
  unique_snk : forall v : Fin n, (layer v).val = numLayers -> v = snk
  -- Every nonzero edge goes from layer `i` to layer `i + 1`.
  edge_layer : forall u v : Fin n, Ne (edgeWeight u v) AffineForm.zero ->
    (layer v).val = (layer u).val + 1

/-- In a `LayeredABP`, `(A ^ k) u v = 0` unless `(layer v).val = (layer u).val + k`. -/
theorem LayeredABP.adjMatrix_pow_layer {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {n : Nat} (G : LayeredABP R sigma n) :
    forall (k : Nat) (u v : Fin n),
      Ne (layer G v).val ((layer G u).val + k) -> (G.toABP.adjMatrix ^ k) u v = 0 := by
  intro k
  induction k with
  | zero =>
    intro u v hne
    have huv : Ne u v := fun h => hne (by subst h; omega)
    simp [huv]
  | succ k ih =>
    intro u v hne
    rw [pow_succ, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro w _
    by_cases hw : (G.layer w).val = (G.layer u).val + k
    . have hzero : G.edgeWeight w v = AffineForm.zero := by
        by_contra hnz
        have hl := G.edge_layer w v hnz
        omega
      simp [ABP.adjMatrix, hzero]
    . rw [ih u w hw, zero_mul]

/-- The output of a `LayeredABP` equals `(A ^ L)_{src, snk}` (paths of exact length `L`). -/
theorem LayeredABP.eval_eq_pow {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {n : Nat} (G : LayeredABP R sigma n) :
    G.toABP.eval = (G.toABP.adjMatrix ^ G.numLayers) G.src G.snk := by
  unfold ABP.eval ABP.evalVertex ABP.pathSum
  rw [Matrix.sum_apply]
  by_cases hLn : G.numLayers < n
  . rw [Finset.sum_eq_single G.numLayers]
    . intro k _ hkne
      apply G.adjMatrix_pow_layer k G.src G.snk
      rw [G.layer_src, G.layer_snk]; omega
    . intro hnotmem; exact False.elim (hnotmem (Finset.mem_range.mpr hLn))
  . have hge : n <= G.numLayers := Nat.le_of_not_lt hLn
    rw [strictlyUpper_pow_eq_zero_of_ge G.toABP.adjMatrix G.toABP.adjMatrix_strictlyUpper hge]
    simp only [Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro k hk
    have hklt : k < n := Finset.mem_range.mp hk
    apply G.adjMatrix_pow_layer k G.src G.snk
    rw [G.layer_src, G.layer_snk]; omega

/-- A degree-layered homogeneous ABP of degree `d >= 1` and size `n`: a `LayeredABP` of length `d`
in which every edge label is purely homogeneous linear (`constTerm = 0`). -/
structure DegLayeredABP (R : Type*) [Zero R] (sigma : Type*) (d n : Nat)
    extends LayeredABP R sigma n where
  -- Length coincides with degree `d`.
  numLayers_eq : numLayers = d
  -- Every edge label has zero constant term.
  edge_homog : forall u v : Fin n, (edgeWeight u v).constTerm = 0

/-- Every entry of `A ^ k` for a `DegLayeredABP` is homogeneous of degree `k`. -/
theorem DegLayeredABP.adjMatrix_pow_isHomogeneous {R : Type*} [CommRing R] {sigma : Type*}
    [Fintype sigma] {d n : Nat} (G : DegLayeredABP R sigma d n) :
    forall (k : Nat) (u v : Fin n), ((G.toLayeredABP.toABP.adjMatrix ^ k) u v).IsHomogeneous k := by
  intro k
  induction k with
  | zero =>
    intro u v
    by_cases huv : u = v
    . subst huv; simpa using MvPolynomial.isHomogeneous_one sigma R
    . simp [huv, MvPolynomial.isHomogeneous_zero]
  | succ k ih =>
    intro u v
    rw [pow_succ, Matrix.mul_apply]
    apply MvPolynomial.IsHomogeneous.sum
    intro w _
    have h2 : (G.toLayeredABP.toABP.adjMatrix w v).IsHomogeneous 1 := by
      have hc : (G.edgeWeight w v).constTerm = 0 := G.edge_homog w v
      have heq : G.toLayeredABP.toABP.adjMatrix w v = linToPoly (G.edgeWeight w v).linCoeff := by
        simp [ABP.adjMatrix, AffineForm.toPoly, hc]
      rw [heq]
      exact linToPoly_isHomogeneous _
    exact (ih u w).mul h2

/-- Every vertex `v` in a `DegLayeredABP` computes a homogeneous polynomial of degree `layer v`. -/
theorem DegLayeredABP.evalVertex_isHomogeneous {R : Type*} [CommRing R] {sigma : Type*}
    [Fintype sigma] {d n : Nat} (G : DegLayeredABP R sigma d n) (v : Fin n) :
    (G.toLayeredABP.toABP.evalVertex v).IsHomogeneous (G.layer v).val := by
  unfold ABP.evalVertex ABP.pathSum
  rw [Matrix.sum_apply]
  apply MvPolynomial.IsHomogeneous.sum
  intro k _
  by_cases hk : k = (G.layer v).val
  . rw [hk]; exact G.adjMatrix_pow_isHomogeneous (G.layer v).val G.src v
  . have hz : (G.toLayeredABP.toABP.adjMatrix ^ k) G.src v = 0 := by
      apply G.toLayeredABP.adjMatrix_pow_layer k G.src v
      rw [G.layer_src]; omega
    rw [hz]; exact MvPolynomial.isHomogeneous_zero sigma R _

/-- The output of a `DegLayeredABP` of degree `d` is homogeneous of degree `d`. -/
theorem DegLayeredABP.eval_isHomogeneous {R : Type*} [CommRing R] {sigma : Type*}
    [Fintype sigma] {d n : Nat} (G : DegLayeredABP R sigma d n) :
    G.toLayeredABP.toABP.eval.IsHomogeneous d := by
  have h := G.evalVertex_isHomogeneous G.snk
  rwa [G.layer_snk, G.numLayers_eq] at h

/-- A rectangular affine Iterated Matrix Multiplication presentation (`RectIMM`, matching
Theorem 4.1(4) Proof): widths `width 0 = 1`, `width len = 1`, affine matrices
`factors k : width k x width (k + 1)`, and total size `sum_{k < len} width k`. -/
structure RectIMM (R : Type*) (sigma : Type*) where
  -- Number of matrix factors `L >= 1`.
  len : Nat
  -- At least one factor.
  len_ge_one : 1 <= len
  -- Layer dimensions `n_0, n_1, ..., n_L`.
  width : Fin (len + 1) -> Nat
  -- Input row dimension is `1`.
  width_zero : width (Fin.mk 0 (Nat.zero_lt_succ len)) = 1
  -- Output column dimension is `1`.
  width_last : width (Fin.mk len (Nat.lt_succ_self len)) = 1
  -- Affine-linear factor matrices `B_k : n_k x n_{k+1}`.
  factors : (k : Fin len) ->
    Matrix (Fin (width k.castSucc)) (Fin (width k.succ)) (AffineForm R sigma)

/-- Total IMM size `n_0 + n_1 + ... + n_{L-1}`. -/
def RectIMM.size {R : Type*} {sigma : Type*} (M : RectIMM R sigma) : Nat :=
  Finset.sum Finset.univ (fun k : Fin M.len => M.width k.castSucc)

/-- Every `RectIMM` has `size >= 1` (since `width 0 = 1`). -/
theorem RectIMM.size_ge_one {R : Type*} {sigma : Type*} (M : RectIMM R sigma) :
    1 <= M.size := by
  unfold RectIMM.size
  have hle : M.width (Fin.mk 0 M.len_ge_one).castSucc <=
      Finset.sum Finset.univ (fun k : Fin M.len => M.width k.castSucc) :=
    Finset.single_le_sum (f := fun k : Fin M.len => M.width k.castSucc)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (Fin.mk 0 M.len_ge_one))
  have hw0 : M.width (Fin.mk 0 M.len_ge_one).castSucc = 1 := M.width_zero
  omega

/-- Prefix product `B_0 * ... * B_{k-1}` as a `1 x width(k)` row vector of polynomials. -/
noncomputable def RectIMM.evalPrefix {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    (M : RectIMM R sigma) :
    (k : Nat) -> (hk : k <= M.len) ->
      (Fin (M.width (Fin.mk k (Nat.lt_succ_of_le hk))) -> MvPolynomial sigma R)
  | 0, _ => fun _ => 1
  | k + 1, hk => fun j =>
      Finset.sum Finset.univ (fun i : Fin (M.width (Fin.mk k (by omega))) =>
        M.evalPrefix k (by omega) i * (M.factors (Fin.mk k (by omega)) i j).toPoly)

/-- Output polynomial of a `RectIMM`: entry `(0, 0)` of `B_0 * ... * B_{L-1}`. -/
noncomputable def RectIMM.eval {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    (M : RectIMM R sigma) : MvPolynomial sigma R :=
  M.evalPrefix M.len (le_refl M.len) (Fin.mk 0 (by rw [M.width_last]; exact Nat.zero_lt_one))

/-- A homogeneous Iterated Matrix Multiplication presentation (`HomogIMM`) of degree `d >= 1`. -/
structure HomogIMM (R : Type*) (sigma : Type*) (d : Nat) where
  -- Degree `d >= 1`.
  deg_ge_one : 1 <= d
  -- Layer dimensions `n_0, n_1, ..., n_d`.
  width : Fin (d + 1) -> Nat
  -- Input row dimension is `1`.
  width_zero : width (Fin.mk 0 (Nat.zero_lt_succ d)) = 1
  -- Output column dimension is `1`.
  width_last : width (Fin.mk d (Nat.lt_succ_self d)) = 1
  -- Homogeneous linear factor matrices `A_k : n_k x n_{k+1}`.
  factors : (k : Fin d) ->
    Matrix (Fin (width k.castSucc)) (Fin (width k.succ)) (sigma -> R)

/-- Total size `n_0 + ... + n_{d-1}` of a `HomogIMM`. -/
def HomogIMM.size {R : Type*} {sigma : Type*} {d : Nat} (M : HomogIMM R sigma d) : Nat :=
  Finset.sum Finset.univ (fun k : Fin d => M.width k.castSucc)

/-- Every `HomogIMM` has `size >= 1`. -/
theorem HomogIMM.size_ge_one {R : Type*} {sigma : Type*} {d : Nat} (M : HomogIMM R sigma d) :
    1 <= M.size := by
  unfold HomogIMM.size
  have hle : M.width (Fin.mk 0 M.deg_ge_one).castSucc <=
      Finset.sum Finset.univ (fun k : Fin d => M.width k.castSucc) :=
    Finset.single_le_sum (f := fun k : Fin d => M.width k.castSucc)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (Fin.mk 0 M.deg_ge_one))
  have hw0 : M.width (Fin.mk 0 M.deg_ge_one).castSucc = 1 := M.width_zero
  omega

/-- View a `HomogIMM` as a `RectIMM` with zero constant terms. -/
def HomogIMM.toRectIMM {R : Type*} [Zero R] {sigma : Type*} {d : Nat}
    (M : HomogIMM R sigma d) : RectIMM R sigma where
  len := d
  len_ge_one := M.deg_ge_one
  width := M.width
  width_zero := M.width_zero
  width_last := M.width_last
  factors := fun k => Matrix.of fun i j => AffineForm.linear (M.factors k i j)

/-- Prefix row vector `A_0 * ... * A_{k-1}` of a `HomogIMM`. -/
noncomputable def HomogIMM.evalPrefix {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {d : Nat} (M : HomogIMM R sigma d) (k : Nat) (hk : k <= d) :
    Fin (M.width (Fin.mk k (Nat.lt_succ_of_le hk))) -> MvPolynomial sigma R :=
  M.toRectIMM.evalPrefix k hk

/-- Output polynomial of a `HomogIMM`. -/
noncomputable def HomogIMM.eval {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {d : Nat} (M : HomogIMM R sigma d) : MvPolynomial sigma R :=
  M.toRectIMM.eval

/-- Step unfolding of `HomogIMM.evalPrefix` directly in terms of `linToPoly` and `M.factors`. -/
theorem HomogIMM.evalPrefix_succ {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {d : Nat} (M : HomogIMM R sigma d) (k : Nat) (hk : k + 1 <= d)
    (j : Fin (M.width (Fin.mk (k + 1) (Nat.lt_succ_of_le hk)))) :
    M.evalPrefix (k + 1) hk j =
      Finset.sum Finset.univ
        (fun i : Fin (M.width (Fin.mk k (Nat.lt_succ_of_le (Nat.le_of_lt hk)))) =>
          M.evalPrefix k (Nat.le_of_lt hk) i * linToPoly (M.factors (Fin.mk k hk) i j)) := by
  change Finset.sum Finset.univ (fun i =>
    M.evalPrefix k (Nat.le_of_lt hk) i *
      (AffineForm.linear (M.factors (Fin.mk k hk) i j)).toPoly) = _
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [AffineForm.toPoly_linear]

/-- A trace-form homogeneous IMM of degree `d >= 1` (`trace(A_0 * ... * A_{d-1})`). -/
structure TraceHomogIMM (R : Type*) (sigma : Type*) (d : Nat) where
  -- Degree `d >= 1`.
  deg_ge_one : 1 <= d
  -- Layer dimensions `n_0, ..., n_d` with `n_0 = n_d`.
  width : Fin (d + 1) -> Nat
  -- Cyclic boundary match `n_0 = n_d`.
  width_eq : width (Fin.mk 0 (Nat.zero_lt_succ d)) = width (Fin.mk d (Nat.lt_succ_self d))
  -- Homogeneous linear factor matrices `A_k : n_k x n_{k+1}`.
  factors : (k : Fin d) ->
    Matrix (Fin (width k.castSucc)) (Fin (width k.succ)) (sigma -> R)

/-- Total size `n_0 + ... + n_{d-1}` of a `TraceHomogIMM`. -/
def TraceHomogIMM.size {R : Type*} {sigma : Type*} {d : Nat} (M : TraceHomogIMM R sigma d) : Nat :=
  Finset.sum Finset.univ (fun k : Fin d => M.width k.castSucc)

/-- Prefix matrix product `A_0 * ... * A_{k-1}` of a `TraceHomogIMM`. -/
noncomputable def TraceHomogIMM.evalPrefix {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {d : Nat} (M : TraceHomogIMM R sigma d) :
    (k : Nat) -> (hk : k <= d) ->
      Matrix (Fin (M.width (Fin.mk 0 (Nat.zero_lt_succ d))))
        (Fin (M.width (Fin.mk k (Nat.lt_succ_of_le hk)))) (MvPolynomial sigma R)
  | 0, _ => 1
  | k + 1, hk =>
      M.evalPrefix k (by omega) *
        Matrix.of (fun i j => linToPoly (M.factors (Fin.mk k (by omega)) i j))

/-- Output polynomial `trace(A_0 * ... * A_{d-1})` of a `TraceHomogIMM`. -/
noncomputable def TraceHomogIMM.eval {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {d : Nat} (M : TraceHomogIMM R sigma d) : MvPolynomial sigma R :=
  Finset.sum Finset.univ (fun i : Fin (M.width (Fin.mk 0 (Nat.zero_lt_succ d))) =>
    M.evalPrefix d (le_refl d) i (Fin.mk i.val (by rw [<- M.width_eq]; exact i.isLt)))

/-- Homogeneous matrix powering representation `P = trace(A ^ d)` of size `n >= 1` (Remark 4.5). -/
structure HomogMatPow (R : Type*) (sigma : Type*) (d n : Nat) where
  -- Degree `d >= 1`.
  deg_ge_one : 1 <= d
  -- Matrix dimension `n >= 1`.
  size_ge_one : 1 <= n
  -- Homogeneous linear `n x n` matrix `A`.
  mat : Matrix (Fin n) (Fin n) (sigma -> R)

/-- Output polynomial `trace(A ^ d)` of a `HomogMatPow`. -/
noncomputable def HomogMatPow.eval {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {d n : Nat} (M : HomogMatPow R sigma d n) : MvPolynomial sigma R :=
  Matrix.trace ((Matrix.of fun i j => linToPoly (M.mat i j)) ^ d)

/-- Existence of a size-`n` ABP computing `P`. -/
def HasABP (R : Type*) [CommRing R] {sigma : Type*} [Fintype sigma]
    (P : MvPolynomial sigma R) (n : Nat) : Prop :=
  Exists fun G : ABP R sigma n => G.eval = P

/-- Existence of a size-`n` layered ABP computing `P`. -/
def HasLayeredABP (R : Type*) [CommRing R] {sigma : Type*} [Fintype sigma]
    (P : MvPolynomial sigma R) (n : Nat) : Prop :=
  Exists fun G : LayeredABP R sigma n => G.toABP.eval = P

/-- Existence of a size-`n` degree-layered homogeneous ABP of degree `d` computing `P`. -/
def HasDegLayeredABP (R : Type*) [CommRing R] {sigma : Type*} [Fintype sigma]
    (d : Nat) (P : MvPolynomial sigma R) (n : Nat) : Prop :=
  Exists fun G : DegLayeredABP R sigma d n => G.toLayeredABP.toABP.eval = P

/-- Existence of a size-`n` rectangular affine IMM computing `P`. -/
def HasRectIMM (R : Type*) [CommRing R] {sigma : Type*} [Fintype sigma]
    (P : MvPolynomial sigma R) (n : Nat) : Prop :=
  Exists fun M : RectIMM R sigma => M.size = n /\ M.eval = P

/-- Existence of a size-`n` homogeneous IMM of degree `d` computing `P`. -/
def HasHomogIMM (R : Type*) [CommRing R] {sigma : Type*} [Fintype sigma]
    (d : Nat) (P : MvPolynomial sigma R) (n : Nat) : Prop :=
  Exists fun M : HomogIMM R sigma d => M.size = n /\ M.eval = P

/-- Existence of a size-`n` trace-form homogeneous IMM of degree `d` computing `P`. -/
def HasTraceHomogIMM (R : Type*) [CommRing R] {sigma : Type*} [Fintype sigma]
    (d : Nat) (P : MvPolynomial sigma R) (n : Nat) : Prop :=
  Exists fun M : TraceHomogIMM R sigma d => M.size = n /\ M.eval = P

/-- Existence of a size-`n` homogeneous matrix powering presentation `trace(A ^ d) = P`. -/
def HasHomogMatPow (R : Type*) [CommRing R] {sigma : Type*} [Fintype sigma]
    (d : Nat) (P : MvPolynomial sigma R) (n : Nat) : Prop :=
  Exists fun M : HomogMatPow R sigma d n => M.eval = P

/-- Minimum ABP size `abpc(P)`. -/
noncomputable def abpc (R : Type*) [CommRing R] {sigma : Type*} [Fintype sigma]
    (P : MvPolynomial sigma R) : Nat :=
  sInf { n : Nat | HasABP R P n }

/-- Minimum layered ABP size `labpc(P)`. -/
noncomputable def labpc (R : Type*) [CommRing R] {sigma : Type*} [Fintype sigma]
    (P : MvPolynomial sigma R) : Nat :=
  sInf { n : Nat | HasLayeredABP R P n }

/-- Minimum degree-layered ABP size `dlabpc(d, P)`. -/
noncomputable def dlabpc (R : Type*) [CommRing R] {sigma : Type*} [Fintype sigma]
    (d : Nat) (P : MvPolynomial sigma R) : Nat :=
  sInf { n : Nat | HasDegLayeredABP R d P n }

/-- Minimum rectangular IMM size `immc(P)`. -/
noncomputable def immc (R : Type*) [CommRing R] {sigma : Type*} [Fintype sigma]
    (P : MvPolynomial sigma R) : Nat :=
  sInf { n : Nat | HasRectIMM R P n }

/-- Minimum homogeneous IMM size `himmc(d, P)`. -/
noncomputable def himmc (R : Type*) [CommRing R] {sigma : Type*} [Fintype sigma]
    (d : Nat) (P : MvPolynomial sigma R) : Nat :=
  sInf { n : Nat | HasHomogIMM R d P n }

/-- Minimum trace-form homogeneous IMM size `traceHimmc(d, P)`. -/
noncomputable def traceHimmc (R : Type*) [CommRing R] {sigma : Type*} [Fintype sigma]
    (d : Nat) (P : MvPolynomial sigma R) : Nat :=
  sInf { n : Nat | HasTraceHomogIMM R d P n }

/-- Minimum homogeneous matrix powering size `hmpc(d, P)`. -/
noncomputable def hmpc (R : Type*) [CommRing R] {sigma : Type*} [Fintype sigma]
    (d : Nat) (P : MvPolynomial sigma R) : Nat :=
  sInf { n : Nat | HasHomogMatPow R d P n }

end ABPAndIMM

/-! ## Section 3: Monotone Layer Packing & Layered-ABP / RectIMM Equivalence (Theorem 4.1(4)) -/

section LayeredIMMBridge

/-- Cumulative prefix offset `sum_{j < k} w j` for a family of layer widths `w : Fin m -> Nat`. -/
def layerOffset {m : Nat} (w : Fin m -> Nat) (k : Nat) : Nat :=
  Finset.sum (Finset.filter (fun j : Fin m => j.val < k) Finset.univ) w

/-- `layerOffset w 0 = 0`. -/
@[simp] theorem layerOffset_zero {m : Nat} (w : Fin m -> Nat) : layerOffset w 0 = 0 := by
  simp [layerOffset]

/-- `layerOffset w m = sum_j w j`. -/
theorem layerOffset_full {m : Nat} (w : Fin m -> Nat) :
    layerOffset w m = Finset.sum Finset.univ w := by
  unfold layerOffset
  congr 1; ext j; simp

/-- `layerOffset w (k + 1) = layerOffset w k + w k`. -/
theorem layerOffset_succ {m : Nat} (w : Fin m -> Nat) (k : Fin m) :
    layerOffset w (k.val + 1) = layerOffset w k.val + w k := by
  unfold layerOffset
  have hfilt : Finset.filter (fun j : Fin m => j.val < k.val + 1) Finset.univ =
      insert k (Finset.filter (fun j : Fin m => j.val < k.val) Finset.univ) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    . intro hj; by_cases h : j.val = k.val; exact Or.inl (Fin.ext h); exact Or.inr (by omega)
    . intro hj; cases hj with | inl h => subst h; omega | inr h => omega
  have hnm : Not (Membership.mem
      (Finset.filter (fun j : Fin m => j.val < k.val) Finset.univ) k) := by simp
  rw [hfilt, Finset.sum_insert hnm, add_comm]

/-- `layerOffset` is monotone in `k`. -/
theorem layerOffset_mono {m : Nat} (w : Fin m -> Nat) {a b : Nat} (hab : a <= b) :
    layerOffset w a <= layerOffset w b := by
  unfold layerOffset
  apply Finset.sum_le_sum_of_subset
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  omega

/-- Monotone packing of `Sigma k, Fin (w k)` into `Fin (sum w)`. -/
def layerPack {m : Nat} (w : Fin m -> Nat)
    (p : Sigma fun k : Fin m => Fin (w k)) : Fin (Finset.sum Finset.univ w) :=
  Fin.mk (layerOffset w p.1.val + p.2.val) (by
    have h1 := layerOffset_succ w p.1
    have h2 : layerOffset w (p.1.val + 1) <= layerOffset w m :=
      layerOffset_mono w (Nat.succ_le_of_lt p.1.isLt)
    rw [layerOffset_full] at h2
    have hp2 : p.2.val < w p.1 := p.2.isLt
    omega)

/-- `layerPack` strictly preserves layer order (`p.1 < q.1 -> layerPack p < layerPack q`). -/
theorem layerPack_strict_mono_layer {m : Nat} (w : Fin m -> Nat)
    {p q : Sigma fun k : Fin m => Fin (w k)} (h : p.1.val < q.1.val) :
    (layerPack w p).val < (layerPack w q).val := by
  have h1 := layerOffset_succ w p.1
  have h2 := layerOffset_mono w (show p.1.val + 1 <= q.1.val by omega)
  dsimp [layerPack]
  omega

/-- `layerPack` is bijective. -/
theorem layerPack_bijective {m : Nat} (w : Fin m -> Nat) :
    Function.Bijective (layerPack w) := by
  constructor
  . intro p q heq
    have hv : layerOffset w p.1.val + p.2.val = layerOffset w q.1.val + q.2.val :=
      congrArg Fin.val heq
    have hk : p.1 = q.1 := by
      apply Fin.ext
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      . have := layerPack_strict_mono_layer w hlt; dsimp [layerPack] at this; omega
      . have := layerPack_strict_mono_layer w hgt; dsimp [layerPack] at this; omega
    cases p with | mk k1 i1 =>
    cases q with | mk k2 i2 =>
    dsimp at hk; subst hk
    have hi : i1 = i2 := Fin.ext (by dsimp at hv; omega)
    subst hi; rfl
  . intro v
    have hrec : forall t : Nat, t <= m -> v.val < layerOffset w t ->
        Exists fun k : Fin m => k.val < t /\
          layerOffset w k.val <= v.val /\ v.val < layerOffset w (k.val + 1) := by
      intro t
      induction t with
      | zero => intro _ hlt; rw [layerOffset_zero] at hlt; omega
      | succ t ih =>
        intro ht hlt
        by_cases hvt : v.val < layerOffset w t
        . cases ih (by omega) hvt with
          | intro k hk => exact Exists.intro k (And.intro (by omega) hk.2)
        . exact Exists.intro (Fin.mk t (by omega))
            (And.intro (Nat.lt_succ_self t) (And.intro (by dsimp; omega) (by dsimp; exact hlt)))
    have hvlt : v.val < layerOffset w m := by rw [layerOffset_full]; exact v.isLt
    cases hrec m (le_refl m) hvlt with
    | intro k hk =>
      have hs := layerOffset_succ w k
      refine Exists.intro (Sigma.mk k (Fin.mk (v.val - layerOffset w k.val) (by omega))) ?_
      apply Fin.ext; dsimp [layerPack]; omega

/-- Equivalence `Sigma k, Fin (w k) <-> Fin (sum w)` ordered monotonically by layer. -/
noncomputable def layerEquiv {m : Nat} (w : Fin m -> Nat) :
    Equiv (Sigma fun k : Fin m => Fin (w k)) (Fin (Finset.sum Finset.univ w)) :=
  Equiv.ofBijective (layerPack w) (layerPack_bijective w)

/-- Total width across all `M.len + 1` layers of a `RectIMM` equals `M.size + 1`. -/
theorem RectIMM.sum_all_widths {R : Type*} {sigma : Type*} (M : RectIMM R sigma) :
    Finset.sum Finset.univ M.width = M.size + 1 := by
  rw [Fin.sum_univ_castSucc]
  have hlast : M.width (Fin.last M.len) = 1 := M.width_last
  rw [hlast]
  rfl

/-- Canonical equivalence `(Sigma k : Fin (M.len + 1), Fin (M.width k)) <-> Fin (M.size + 1)`. -/
noncomputable def RectIMM.vertexEquiv {R : Type*} {sigma : Type*} (M : RectIMM R sigma) :
    Equiv (Sigma fun k : Fin (M.len + 1) => Fin (M.width k)) (Fin (M.size + 1)) :=
  (layerEquiv M.width).trans (finCongr M.sum_all_widths)

/-- `M.vertexEquiv` strictly respects layer order. -/
theorem RectIMM.vertexEquiv_strict_mono {R : Type*} {sigma : Type*} (M : RectIMM R sigma)
    {p q : Sigma fun k : Fin (M.len + 1) => Fin (M.width k)} (h : p.1.val < q.1.val) :
    (M.vertexEquiv p).val < (M.vertexEquiv q).val :=
  layerPack_strict_mono_layer M.width h

/-- `M.vertexEquiv` sends `(0, 0)` to index `0`. -/
theorem RectIMM.vertexEquiv_src {R : Type*} {sigma : Type*} (M : RectIMM R sigma) :
    M.vertexEquiv (Sigma.mk (Fin.mk 0 (Nat.zero_lt_succ M.len))
      (Fin.mk 0 (by rw [M.width_zero]; exact Nat.zero_lt_one))) =
    Fin.mk 0 (by have := M.size_ge_one; omega) := by
  apply Fin.ext
  change layerOffset M.width 0 + 0 = 0
  simp

/-- `M.vertexEquiv` sends `(M.len, 0)` to index `M.size`. -/
theorem RectIMM.vertexEquiv_snk {R : Type*} {sigma : Type*} (M : RectIMM R sigma) :
    M.vertexEquiv (Sigma.mk (Fin.mk M.len (Nat.lt_succ_self M.len))
      (Fin.mk 0 (by rw [M.width_last]; exact Nat.zero_lt_one))) =
    Fin.mk M.size (Nat.lt_succ_self M.size) := by
  apply Fin.ext
  change layerOffset M.width M.len + 0 = M.size
  rw [add_zero]
  have hfull := layerOffset_succ M.width (Fin.mk M.len (Nat.lt_succ_self M.len))
  have hsum := layerOffset_full M.width
  rw [M.sum_all_widths] at hsum
  have hlast : M.width (Fin.mk M.len (Nat.lt_succ_self M.len)) = 1 := M.width_last
  dsimp at hfull
  omega

/-- Construct a `LayeredABP` of size `M.size + 1` directly from a `RectIMM` `M`. -/
noncomputable def RectIMM.toLayeredABP {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    (M : RectIMM R sigma) : LayeredABP R sigma (M.size + 1) where
  size_ge_two := by have := M.size_ge_one; omega
  src := Fin.mk 0 (by have := M.size_ge_one; omega)
  snk := Fin.mk M.size (Nat.lt_succ_self M.size)
  src_ne_snk := by
    intro h; have hv := congrArg Fin.val h; dsimp at hv
    have := M.size_ge_one; omega
  edgeWeight := fun u v =>
    let pu := M.vertexEquiv.symm u
    let pv := M.vertexEquiv.symm v
    if hstep : pv.1.val = pu.1.val + 1 then
      have hu : pu.1.val < M.len := by omega
      let k : Fin M.len := Fin.mk pu.1.val hu
      let iu : Fin (M.width k.castSucc) :=
        Fin.mk pu.2.val (by have : k.castSucc = pu.1 := Fin.ext rfl; rw [this]; exact pu.2.isLt)
      let iv : Fin (M.width k.succ) :=
        Fin.mk pv.2.val (by have : k.succ = pv.1 := Fin.ext (by dsimp [k]; omega); rw [this]; exact pv.2.isLt)
      M.factors k iu iv
    else AffineForm.zero
  acyclic := by
    intro u v huv
    dsimp only
    by_cases hstep : (M.vertexEquiv.symm v).1.val = (M.vertexEquiv.symm u).1.val + 1
    . exfalso
      have hlt := M.vertexEquiv_strict_mono
        (p := M.vertexEquiv.symm u) (q := M.vertexEquiv.symm v) (by omega)
      rw [M.vertexEquiv.apply_symm_apply, M.vertexEquiv.apply_symm_apply] at hlt
      omega
    . exact dite_eq_right hstep
  numLayers := M.len
  numLayers_ge_one := M.len_ge_one
  layer := fun v => (M.vertexEquiv.symm v).1
  layer_src := by
    have hsrc_symm : M.vertexEquiv.symm (Fin.mk 0 (by have := M.size_ge_one; omega)) =
        Sigma.mk (Fin.mk 0 (Nat.zero_lt_succ M.len))
          (Fin.mk 0 (by rw [M.width_zero]; exact Nat.zero_lt_one)) := by
      apply M.vertexEquiv.injective
      rw [M.vertexEquiv.apply_symm_apply]
      exact M.vertexEquiv_src.symm
    rw [hsrc_symm]
  layer_snk := by
    have hsnk_symm : M.vertexEquiv.symm (Fin.mk M.size (Nat.lt_succ_self M.size)) =
        Sigma.mk (Fin.mk M.len (Nat.lt_succ_self M.len))
          (Fin.mk 0 (by rw [M.width_last]; exact Nat.zero_lt_one)) := by
      apply M.vertexEquiv.injective
      rw [M.vertexEquiv.apply_symm_apply]
      exact M.vertexEquiv_snk.symm
    rw [hsnk_symm]
  unique_src := by
    intro v hv
    have hsrc_symm : M.vertexEquiv.symm (Fin.mk 0 (by have := M.size_ge_one; omega)) =
        Sigma.mk (Fin.mk 0 (Nat.zero_lt_succ M.len))
          (Fin.mk 0 (by rw [M.width_zero]; exact Nat.zero_lt_one)) := by
      apply M.vertexEquiv.injective
      rw [M.vertexEquiv.apply_symm_apply]
      exact M.vertexEquiv_src.symm
    apply M.vertexEquiv.symm.injective
    rw [hsrc_symm]
    cases h : M.vertexEquiv.symm v with
    | mk kv iv =>
      rw [h] at hv; dsimp at hv
      have hk : kv = Fin.mk 0 (Nat.zero_lt_succ M.len) := Fin.ext hv
      subst hk
      have hi : iv = Fin.mk 0 (by rw [M.width_zero]; exact Nat.zero_lt_one) :=
        Fin.ext (by have hw := M.width_zero; have := iv.isLt; omega)
      subst hi; rfl
  unique_snk := by
    intro v hv
    have hsnk_symm : M.vertexEquiv.symm (Fin.mk M.size (Nat.lt_succ_self M.size)) =
        Sigma.mk (Fin.mk M.len (Nat.lt_succ_self M.len))
          (Fin.mk 0 (by rw [M.width_last]; exact Nat.zero_lt_one)) := by
      apply M.vertexEquiv.injective
      rw [M.vertexEquiv.apply_symm_apply]
      exact M.vertexEquiv_snk.symm
    apply M.vertexEquiv.symm.injective
    rw [hsnk_symm]
    cases h : M.vertexEquiv.symm v with
    | mk kv iv =>
      rw [h] at hv; dsimp at hv
      have hk : kv = Fin.mk M.len (Nat.lt_succ_self M.len) := Fin.ext hv
      subst hk
      have hi : iv = Fin.mk 0 (by rw [M.width_last]; exact Nat.zero_lt_one) :=
        Fin.ext (by have hw := M.width_last; have := iv.isLt; omega)
      subst hi; rfl
  edge_layer := by
    intro u v hne
    dsimp only at hne
    by_cases hstep : (M.vertexEquiv.symm v).1.val = (M.vertexEquiv.symm u).1.val + 1
    . exact hstep
    . exfalso; exact hne (dite_eq_right hstep)

/-- `RectIMM.toLayeredABP` computes the exact same polynomial as `M`. -/
theorem RectIMM.toLayeredABP_eval {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    (M : RectIMM R sigma) :
    M.toLayeredABP.toABP.eval = M.eval := by
  let G := M.toLayeredABP
  let e := M.vertexEquiv
  have hpow : forall (k : Nat) (hk : k <= M.len)
      (j : Fin (M.width (Fin.mk k (Nat.lt_succ_of_le hk)))),
      (G.toABP.adjMatrix ^ k) G.src (e (Sigma.mk (Fin.mk k (Nat.lt_succ_of_le hk)) j)) =
        M.evalPrefix k hk j := by
    intro k
    induction k with
    | zero =>
      intro hk j
      have hsrc : e (Sigma.mk (Fin.mk 0 (Nat.lt_succ_of_le hk)) j) = G.src := by
        apply G.unique_src
        change (e.symm (e (Sigma.mk (Fin.mk 0 (Nat.lt_succ_of_le hk)) j))).1.val = 0
        rw [e.symm_apply_apply]
      rw [hsrc, pow_zero, Matrix.one_apply_eq]; rfl
    | succ k ih =>
      intro hk j
      rw [pow_succ, Matrix.mul_apply]
      unfold RectIMM.evalPrefix
      rw [<- e.sum_comp, Fintype.sum_sigma]
      rw [Finset.sum_eq_single (Fin.mk k (by omega))]
      . refine Finset.sum_congr rfl fun i _ => ?_
        rw [ih (by omega) i]
        congr 1
        have hedge : G.edgeWeight (e (Sigma.mk (Fin.mk k (by omega)) i))
            (e (Sigma.mk (Fin.mk (k + 1) (Nat.lt_succ_of_le hk)) j)) =
            M.factors (Fin.mk k (by omega)) i j := by
          have hgen : forall (pu pv : Sigma fun t : Fin (M.len + 1) => Fin (M.width t)),
              pu = Sigma.mk (Fin.mk k (by omega)) i ->
              pv = Sigma.mk (Fin.mk (k + 1) (Nat.lt_succ_of_le hk)) j ->
              (if hstep : pv.1.val = pu.1.val + 1 then
                have hu : pu.1.val < M.len := by omega
                let kf : Fin M.len := Fin.mk pu.1.val hu
                let iu : Fin (M.width kf.castSucc) :=
                  Fin.mk pu.2.val (by
                    have : kf.castSucc = pu.1 := Fin.ext rfl
                    rw [this]; exact pu.2.isLt)
                let iv : Fin (M.width kf.succ) :=
                  Fin.mk pv.2.val (by
                    have : kf.succ = pv.1 := Fin.ext (by dsimp [kf]; omega)
                    rw [this]; exact pv.2.isLt)
                M.factors kf iu iv
              else AffineForm.zero) = M.factors (Fin.mk k (by omega)) i j := by
            intro pu pv hpu hpv
            subst hpu; subst hpv
            rw [dite_eq_left rfl]; rfl
          exact hgen _ _ (e.symm_apply_apply _) (e.symm_apply_apply _)
        simp only [ABP.adjMatrix, Matrix.of_apply, hedge]
      . intro k' _ hk'
        apply Finset.sum_eq_zero
        intro i _
        have hz : (G.toABP.adjMatrix ^ k) G.src (e (Sigma.mk k' i)) = 0 := by
          apply G.adjMatrix_pow_layer k G.src (e (Sigma.mk k' i))
          rw [G.layer_src]
          have hl : (G.layer (e (Sigma.mk k' i))).val = k'.val := by
            change (e.symm (e (Sigma.mk k' i))).1.val = k'.val
            rw [e.symm_apply_apply]
          rw [hl]; intro h; apply hk'; exact Fin.ext (by dsimp; omega)
        rw [hz, zero_mul]
      . intro h; exact False.elim (h (Finset.mem_univ _))
  rw [G.eval_eq_pow]
  have hsnk : e (Sigma.mk (Fin.mk M.len (Nat.lt_succ_self M.len))
      (Fin.mk 0 (by rw [M.width_last]; exact Nat.zero_lt_one))) = G.snk := M.vertexEquiv_snk
  rw [<- hsnk]
  exact hpow M.len (le_refl M.len) _

/-- Convert a `HomogIMM` into a `DegLayeredABP` of size `M.size + 1`. -/
noncomputable def HomogIMM.toDegLayeredABP {R : Type*} [CommRing R] {sigma : Type*}
    [Fintype sigma] {d : Nat} (M : HomogIMM R sigma d) :
    DegLayeredABP R sigma d (M.size + 1) where
  toLayeredABP := M.toRectIMM.toLayeredABP
  numLayers_eq := rfl
  edge_homog := by
    intro u v
    dsimp only [RectIMM.toLayeredABP]
    by_cases h : (M.toRectIMM.vertexEquiv.symm v).1.val =
        (M.toRectIMM.vertexEquiv.symm u).1.val + 1
    . rw [dite_eq_left h]; rfl
    . rw [dite_eq_right h]; rfl

/-- `HomogIMM.toDegLayeredABP` computes the exact same polynomial as `M`. -/
theorem HomogIMM.toDegLayeredABP_eval {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {d : Nat} (M : HomogIMM R sigma d) :
    M.toDegLayeredABP.toLayeredABP.toABP.eval = M.eval :=
  M.toRectIMM.toLayeredABP_eval

/-- Set of vertices in layer `k` of a `LayeredABP`. -/
def LayeredABP.layerSet {R : Type*} [Zero R] {sigma : Type*} {n : Nat}
    (G : LayeredABP R sigma n) (k : Fin (G.numLayers + 1)) : Finset (Fin n) :=
  Finset.filter (fun v : Fin n => G.layer v = k) Finset.univ

/-- Equivalence indexing the vertices of layer `k` of a `LayeredABP` by `Fin (G.layerSet k).card`. -/
noncomputable def LayeredABP.equivLayer {R : Type*} [Zero R] {sigma : Type*} {n : Nat}
    (G : LayeredABP R sigma n) (k : Fin (G.numLayers + 1)) :
    Equiv (Fin (G.layerSet k).card) { v : Fin n // Membership.mem (G.layerSet k) v } :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe (G.layerSet k))).symm

/-- Extract a `RectIMM` of size `n - 1` from any `LayeredABP` of size `n >= 2`. -/
noncomputable def LayeredABP.toRectIMM {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {n : Nat} (G : LayeredABP R sigma n) : RectIMM R sigma where
  len := G.numLayers
  len_ge_one := G.numLayers_ge_one
  width := fun k => (G.layerSet k).card
  width_zero := by
    have hset : G.layerSet (Fin.mk 0 (Nat.zero_lt_succ G.numLayers)) = {G.src} := by
      ext v
      simp only [LayeredABP.layerSet, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      exact Iff.intro (fun hv => G.unique_src v (congrArg Fin.val hv))
        (fun hv => by subst hv; exact Fin.ext G.layer_src)
    rw [hset]; exact Finset.card_singleton G.src
  width_last := by
    have hset : G.layerSet (Fin.mk G.numLayers (Nat.lt_succ_self G.numLayers)) = {G.snk} := by
      ext v
      simp only [LayeredABP.layerSet, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      exact Iff.intro (fun hv => G.unique_snk v (congrArg Fin.val hv))
        (fun hv => by subst hv; exact Fin.ext G.layer_snk)
    rw [hset]; exact Finset.card_singleton G.snk
  factors := fun k => Matrix.of fun i j =>
    G.edgeWeight (G.equivLayer k.castSucc i).val (G.equivLayer k.succ j).val

/-- Size of `LayeredABP.toRectIMM` is `n - 1`. -/
theorem LayeredABP.toRectIMM_size {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {n : Nat} (G : LayeredABP R sigma n) :
    G.toRectIMM.size = n - 1 := by
  have hsum_all :
      Finset.sum Finset.univ (fun k : Fin (G.numLayers + 1) => (G.layerSet k).card) = n := by
    have hcard := Finset.card_eq_sum_card_fiberwise
      (f := G.layer) (s := (Finset.univ : Finset (Fin n)))
      (t := (Finset.univ : Finset (Fin (G.numLayers + 1)))) (fun _ _ => Finset.mem_univ _)
    simpa [LayeredABP.layerSet, Fintype.card_fin] using hcard.symm
  rw [Fin.sum_univ_castSucc] at hsum_all
  have hlast : (G.layerSet (Fin.last G.numLayers)).card = 1 := G.toRectIMM.width_last
  rw [hlast] at hsum_all
  change Finset.sum Finset.univ (fun k : Fin G.numLayers => (G.layerSet k.castSucc).card) = n - 1
  omega

/-- `LayeredABP.toRectIMM` computes the exact same polynomial as `G`. -/
theorem LayeredABP.toRectIMM_eval {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {n : Nat} (G : LayeredABP R sigma n) :
    G.toRectIMM.eval = G.toABP.eval := by
  have hpow : forall (k : Nat) (hk : k <= G.numLayers)
      (j : Fin (G.layerSet (Fin.mk k (Nat.lt_succ_of_le hk))).card),
      G.toRectIMM.evalPrefix k hk j =
        (G.toABP.adjMatrix ^ k) G.src (G.equivLayer (Fin.mk k (Nat.lt_succ_of_le hk)) j).val := by
    intro k
    induction k with
    | zero =>
      intro hk j
      have hmem := (G.equivLayer (Fin.mk 0 (Nat.lt_succ_of_le hk)) j).property
      simp only [LayeredABP.layerSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      have hv : (G.equivLayer (Fin.mk 0 (Nat.lt_succ_of_le hk)) j).val = G.src :=
        G.unique_src _ (congrArg Fin.val hmem)
      rw [hv, pow_zero, Matrix.one_apply_eq]; rfl
    | succ k ih =>
      intro hk j
      rw [pow_succ, Matrix.mul_apply]
      change Finset.sum Finset.univ
          (fun i : Fin (G.layerSet (Fin.mk k (Nat.lt_succ_of_le (Nat.le_of_lt hk)))).card =>
        G.toRectIMM.evalPrefix k (Nat.le_of_lt hk) i *
          (G.toRectIMM.factors (Fin.mk k hk) i j).toPoly) = _
      have hsub :
          Finset.sum Finset.univ (fun u : Fin n =>
            (G.toABP.adjMatrix ^ k) G.src u *
              G.toABP.adjMatrix u (G.equivLayer (Fin.mk (k + 1) (Nat.lt_succ_of_le hk)) j).val) =
          Finset.sum (G.layerSet (Fin.mk k (Nat.lt_succ_of_le (Nat.le_of_lt hk)))) (fun u : Fin n =>
            (G.toABP.adjMatrix ^ k) G.src u *
              G.toABP.adjMatrix u (G.equivLayer (Fin.mk (k + 1) (Nat.lt_succ_of_le hk)) j).val) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro u _ hu
        have hne : Ne (G.layer u).val k := by
          intro hlk; apply hu
          simp only [LayeredABP.layerSet, Finset.mem_filter, Finset.mem_univ, true_and]
          exact Fin.ext hlk
        have hz : (G.toABP.adjMatrix ^ k) G.src u = 0 := by
          apply G.adjMatrix_pow_layer k G.src u; rw [G.layer_src]; omega
        rw [hz, zero_mul]
      rw [hsub, <- Finset.sum_attach (G.layerSet (Fin.mk k (Nat.lt_succ_of_le (Nat.le_of_lt hk)))),
        <- Finset.univ_eq_attach]
      refine Fintype.sum_equiv (G.equivLayer (Fin.mk k (Nat.lt_succ_of_le (Nat.le_of_lt hk))))
        _ _ fun i => ?_
      rw [ih (Nat.le_of_lt hk) i]; rfl
  rw [G.eval_eq_pow]
  have hwl : (G.layerSet (Fin.mk G.numLayers (Nat.lt_succ_self G.numLayers))).card = 1 :=
    G.toRectIMM.width_last
  let j0 : Fin (G.layerSet (Fin.mk G.numLayers (Nat.lt_succ_self G.numLayers))).card :=
    Fin.mk 0 (by rw [hwl]; exact Nat.zero_lt_one)
  change G.toRectIMM.evalPrefix G.numLayers (le_refl G.numLayers) j0 = _
  rw [hpow G.numLayers (le_refl G.numLayers) j0]
  have hmem := (G.equivLayer (Fin.mk G.numLayers (Nat.lt_succ_self G.numLayers)) j0).property
  simp only [LayeredABP.layerSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  have hv : (G.equivLayer (Fin.mk G.numLayers (Nat.lt_succ_self G.numLayers)) j0).val = G.snk :=
    G.unique_snk _ (congrArg Fin.val hmem)
  rw [hv]

/-- Extract a `HomogIMM` of size `n - 1` from any `DegLayeredABP` of degree `d` and size `n`. -/
noncomputable def DegLayeredABP.toHomogIMM {R : Type*} [CommRing R] {sigma : Type*}
    [Fintype sigma] {d n : Nat} (G : DegLayeredABP R sigma d n) : HomogIMM R sigma d where
  deg_ge_one := by have := G.numLayers_ge_one; have := G.numLayers_eq; omega
  width := fun k => (G.toLayeredABP.layerSet
    (Fin.mk k.val (by have := G.numLayers_eq; omega))).card
  width_zero := G.toLayeredABP.toRectIMM.width_zero
  width_last := by
    have hfin : Fin.mk d (by have := G.numLayers_eq; omega) =
        Fin.mk G.toLayeredABP.numLayers (Nat.lt_succ_self G.toLayeredABP.numLayers) :=
      Fin.ext G.numLayers_eq.symm
    rw [hfin]; exact G.toLayeredABP.toRectIMM.width_last
  factors := fun k => Matrix.of fun i j =>
    (G.toLayeredABP.edgeWeight
      (G.toLayeredABP.equivLayer (Fin.mk k.val (by have := G.numLayers_eq; omega)) i).val
      (G.toLayeredABP.equivLayer (Fin.mk (k.val + 1) (by have := G.numLayers_eq; omega)) j).val).linCoeff

/-- Size of `DegLayeredABP.toHomogIMM` is `n - 1`. -/
theorem DegLayeredABP.toHomogIMM_size {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {d n : Nat} (G : DegLayeredABP R sigma d n) :
    G.toHomogIMM.size = n - 1 := by
  have h1 := G.toLayeredABP.toRectIMM_size
  unfold HomogIMM.size RectIMM.size at h1
  unfold HomogIMM.size
  let e : Equiv (Fin d) (Fin G.toLayeredABP.numLayers) := finCongr G.numLayers_eq.symm
  rw [<- h1]
  refine Fintype.sum_equiv e _ _ fun k => rfl

/-- `DegLayeredABP.toHomogIMM` computes the exact same polynomial as `G`. -/
theorem DegLayeredABP.toHomogIMM_eval {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {d n : Nat} (G : DegLayeredABP R sigma d n) :
    G.toHomogIMM.eval = G.toLayeredABP.toABP.eval := by
  cases G with
  | mk L hd hhom =>
    cases hd
    rw [<- L.toRectIMM_eval]
    let G0 : DegLayeredABP R sigma L.numLayers n := DegLayeredABP.mk L rfl hhom
    have hpref : forall (k : Nat) (hk : k <= L.numLayers)
        (j : Fin (L.layerSet (Fin.mk k (Nat.lt_succ_of_le hk))).card),
        G0.toHomogIMM.evalPrefix k hk j = L.toRectIMM.evalPrefix k hk j := by
      intro k
      induction k with
      | zero => intro _ _; rfl
      | succ k ih =>
        intro hk j
        rw [G0.toHomogIMM.evalPrefix_succ k hk j]
        change Finset.sum Finset.univ (fun i =>
            G0.toHomogIMM.evalPrefix k (Nat.le_of_lt hk) i *
              linToPoly (G0.toHomogIMM.factors (Fin.mk k hk) i j)) =
          Finset.sum Finset.univ (fun i =>
            L.toRectIMM.evalPrefix k (Nat.le_of_lt hk) i *
              (L.toRectIMM.factors (Fin.mk k hk) i j).toPoly)
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ih (Nat.le_of_lt hk) i]
        congr 1
        change linToPoly (L.toRectIMM.factors (Fin.mk k hk) i j).linCoeff =
          (L.toRectIMM.factors (Fin.mk k hk) i j).toPoly
        have hc : (L.toRectIMM.factors (Fin.mk k hk) i j).constTerm = 0 := hhom _ _
        simp [AffineForm.toPoly, hc]
    exact hpref L.numLayers (le_refl L.numLayers) _

/-- Exact size equivalence `HasLayeredABP R P (n + 1) <-> HasRectIMM R P n`. -/
theorem hasLayeredABP_succ_iff_hasRectIMM {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {P : MvPolynomial sigma R} {n : Nat} :
    HasLayeredABP R P (n + 1) <-> HasRectIMM R P n := by
  constructor
  . intro h
    cases h with
    | intro G hG =>
      refine Exists.intro G.toRectIMM (And.intro ?_ (by rw [G.toRectIMM_eval, hG]))
      rw [G.toRectIMM_size]; omega
  . intro h
    cases h with
    | intro M hM =>
      cases hM with
      | intro hsz hev =>
        subst hsz
        exact Exists.intro M.toLayeredABP (by rw [M.toLayeredABP_eval, hev])

/-- Exact size equivalence `HasDegLayeredABP R d P (n + 1) <-> HasHomogIMM R d P n`. -/
theorem hasDegLayeredABP_succ_iff_hasHomogIMM {R : Type*} [CommRing R] {sigma : Type*}
    [Fintype sigma] {d : Nat} {P : MvPolynomial sigma R} {n : Nat} :
    HasDegLayeredABP R d P (n + 1) <-> HasHomogIMM R d P n := by
  constructor
  . intro h
    cases h with
    | intro G hG =>
      refine Exists.intro G.toHomogIMM (And.intro ?_ (by rw [G.toHomogIMM_eval, hG]))
      rw [G.toHomogIMM_size]; omega
  . intro h
    cases h with
    | intro M hM =>
      cases hM with
      | intro hsz hev =>
        subst hsz
        exact Exists.intro M.toDegLayeredABP (by rw [M.toDegLayeredABP_eval, hev])

end LayeredIMMBridge

/-! ## Section 4: Proposition 3.1 (Layered ABP -> Regular Determinantal Expression, Repaired Sign) -/

section Proposition31

/-- Canonical `Gamma_loops` matrix constructed from a `RectIMM` `M` by identifying source and sink
of `M.toLayeredABP` into index `0` and adding unit self-loops on all non-root vertices. -/
noncomputable def RectIMM.gammaLoopsAffine {R : Type*} [CommRing R] {sigma : Type*}
    [Fintype sigma] (M : RectIMM R sigma) :
    Matrix (Fin M.size) (Fin M.size) (AffineForm R sigma) :=
  Matrix.of fun i j =>
    if i.val = 0 then
      if j.val = 0 then M.toLayeredABP.edgeWeight M.toLayeredABP.src M.toLayeredABP.snk
      else M.toLayeredABP.edgeWeight M.toLayeredABP.src (Fin.mk j.val (by omega))
    else
      if j.val = 0 then M.toLayeredABP.edgeWeight (Fin.mk i.val (by omega)) M.toLayeredABP.snk
      else if i = j then AffineForm.const (1 : R)
      else M.toLayeredABP.edgeWeight (Fin.mk i.val (by omega)) (Fin.mk j.val (by omega))

/-- Polynomial matrix corresponding to `RectIMM.gammaLoopsAffine`. -/
noncomputable def RectIMM.gammaLoopsPoly {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    (M : RectIMM R sigma) :
    Matrix (Fin M.size) (Fin M.size) (MvPolynomial sigma R) :=
  Matrix.of fun i j => (M.gammaLoopsAffine i j).toPoly

/-- Block Schur-complement determinant identity: for any `m >= 1` and block matrix
`[[c, r], [q, I + N]]` with strictly upper-triangular `N : (m - 1) x (m - 1)`,
`det A = c - r * (sum_{k < m - 1} (-N)^k) * q`. -/
theorem det_bordered_unitUpper {R : Type*} [CommRing R] {m : Nat} (hm : 1 <= m)
    (A : Matrix (Fin m) (Fin m) R)
    (hdiag : forall i : Fin m, 1 <= i.val -> A i i = 1)
    (hlow : forall i j : Fin m, 1 <= i.val -> 1 <= j.val -> j.val < i.val -> A i j = 0) :
    let m' := m - 1
    let N : Matrix (Fin m') (Fin m') R :=
      Matrix.of fun a b => if a = b then 0 else A (Fin.mk (a.val + 1) (by omega))
        (Fin.mk (b.val + 1) (by omega))
    let invUN : Matrix (Fin m') (Fin m') R :=
      Finset.sum (Finset.range m') (fun k => (-N) ^ k)
    A.det = A (Fin.mk 0 hm) (Fin.mk 0 hm) -
      Finset.sum Finset.univ (fun a : Fin m' =>
        Finset.sum Finset.univ (fun b : Fin m' =>
          A (Fin.mk 0 hm) (Fin.mk (a.val + 1) (by omega)) *
            invUN a b *
            A (Fin.mk (b.val + 1) (by omega)) (Fin.mk 0 hm))) := by
  intro m' N invUN
  have hN_upper : forall a b : Fin m', b.val <= a.val -> N a b = 0 := by
    intro a b hab
    dsimp only [N, Matrix.of_apply]
    by_cases heq : a = b
    . exact ite_eq_left heq
    . rw [ite_eq_right heq]
      have hlt : b.val < a.val := by
        by_contra hge; exact heq (Fin.ext (by omega))
      exact hlow (Fin.mk (a.val + 1) (by omega)) (Fin.mk (b.val + 1) (by omega))
        (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  have hnegN_pow : (-N) ^ m' = 0 :=
    strictlyUpper_pow_eq_zero (-N) (fun a b hab => by simp [hN_upper a b hab])
  have hinv_mul : invUN * (1 + N) = 1 := by
    have h1 : (1 : Matrix (Fin m') (Fin m') R) + N = 1 - (-N) := by rw [sub_neg_eq_add]
    rw [h1]
    exact geomSum_mul_one_sub (-N) hnegN_pow
  let row0Elim : Fin m' -> R := fun b =>
    Finset.sum Finset.univ (fun a : Fin m' =>
      A (Fin.mk 0 hm) (Fin.mk (a.val + 1) (by omega)) * invUN a b)
  let E : Matrix (Fin m) (Fin m) R := Matrix.of fun i j =>
    if i = j then 1
    else if i.val = 0 then
      if hj : 1 <= j.val then -row0Elim (Fin.mk (j.val - 1) (by omega)) else 0
    else 0
  have hE_det : E.det = 1 := by
    have htri : Matrix.BlockTriangular E id := by
      intro i j hij
      have hlt : j.val < i.val := hij
      have hne : Ne i j := fun h => by subst h; omega
      have hi0 : Ne i.val 0 := by omega
      simp [E, hne, hi0]
    rw [Matrix.det_of_isUpperTriangular htri]
    apply Finset.prod_eq_one
    intro i _; simp [E]
  let B : Matrix (Fin m) (Fin m) R := E * A
  -- Reusable expansion of `(E * A) 0 j` for any `j : Fin m`.
  have hB_row0_gen : forall j : Fin m,
      B (Fin.mk 0 hm) j = A (Fin.mk 0 hm) j -
        Finset.sum Finset.univ (fun b : Fin m' =>
          row0Elim b * A (Fin.mk (b.val + 1) (by omega)) j) := by
    intro j
    dsimp only [B]; rw [Matrix.mul_apply]
    let f : Fin m -> R := fun r => E (Fin.mk 0 hm) r * A r j
    have hsplit : Finset.sum Finset.univ f =
        f (Fin.mk 0 hm) + Finset.sum (Finset.univ.erase (Fin.mk 0 hm)) f :=
      (Finset.add_sum_erase Finset.univ f (Finset.mem_univ _)).symm
    rw [hsplit]
    have hf0 : f (Fin.mk 0 hm) = A (Fin.mk 0 hm) j := by simp [f, E]
    rw [hf0, sub_eq_add_neg]; congr 1
    rw [<- Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun r hr => Fin.mk (r.val - 1) (by
        have hne : Ne r (Fin.mk 0 hm) := (Finset.mem_erase.mp hr).1
        have hr0 : Ne r.val 0 := fun hz => hne (Fin.ext hz)
        omega)) ?_ ?_ ?_ ?_
    . intro _ _; exact Finset.mem_univ _
    . intro r1 hr1 r2 hr2 heq
      have h1 : Ne r1.val 0 := fun hz => (Finset.mem_erase.mp hr1).1 (Fin.ext hz)
      have h2 : Ne r2.val 0 := fun hz => (Finset.mem_erase.mp hr2).1 (Fin.ext hz)
      have hv := congrArg Fin.val heq; dsimp at hv; exact Fin.ext (by omega)
    . intro b _
      refine Exists.intro (Fin.mk (b.val + 1) (by omega)) ?_
      refine Exists.intro (Finset.mem_erase.mpr (And.intro ?_ (Finset.mem_univ _))) ?_
      . intro h; have := congrArg Fin.val h; dsimp at this; omega
      . apply Fin.ext; dsimp
    . intro r hr
      have hne : Ne r (Fin.mk 0 hm) := (Finset.mem_erase.mp hr).1
      have hr0 : Ne r.val 0 := fun hz => hne (Fin.ext hz)
      have hge : 1 <= r.val := by omega
      have hrf : Fin.mk (r.val - 1 + 1) (by omega) = r := Fin.ext (by dsimp; omega)
      have hne' : Ne (Fin.mk 0 hm) r := fun h => hne h.symm
      dsimp only [f]
      have hE0r : E (Fin.mk 0 hm) r = -row0Elim (Fin.mk (r.val - 1) (by omega)) := by
        simp [E, hne', hge]
      rw [hE0r, hrf, neg_mul]
  have hB_row0 : forall j : Fin m, 1 <= j.val -> B (Fin.mk 0 hm) j = 0 := by
    intro j hj
    rw [hB_row0_gen j]
    let j' : Fin m' := Fin.mk (j.val - 1) (by omega)
    have hA_eq : forall b : Fin m',
        A (Fin.mk (b.val + 1) (by omega)) j = (1 + N) b j' := by
      intro b
      have hjf : Fin.mk (j'.val + 1) (by omega) = j := Fin.ext (by dsimp [j']; omega)
      by_cases hbj : b = j'
      . subst hbj
        rw [Matrix.add_apply, Matrix.one_apply_eq, hjf]
        simp only [N, Matrix.of_apply, ite_true, add_zero]
        exact hdiag j hj
      . simp only [Matrix.add_apply, Matrix.one_apply, ite_eq_right hbj, zero_add,
          N, Matrix.of_apply, hjf]
    have hcollapse :
        Finset.sum Finset.univ (fun b : Fin m' =>
          row0Elim b * A (Fin.mk (b.val + 1) (by omega)) j) = A (Fin.mk 0 hm) j := by
      have h1 :
          Finset.sum Finset.univ (fun b : Fin m' =>
            row0Elim b * A (Fin.mk (b.val + 1) (by omega)) j) =
          Finset.sum Finset.univ (fun a : Fin m' =>
            A (Fin.mk 0 hm) (Fin.mk (a.val + 1) (by omega)) * ((invUN * (1 + N)) a j')) := by
        simp only [row0Elim, Finset.sum_mul, Matrix.mul_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [hA_eq b, mul_assoc]
      rw [h1, hinv_mul, Finset.sum_eq_single j']
      . have hjf : Fin.mk (j'.val + 1) (by omega) = j := Fin.ext (by dsimp [j']; omega)
        simp [Matrix.one_apply_eq, hjf]
      . intro a _ haj; simp [haj]
      . intro h; exact False.elim (h (Finset.mem_univ j'))
    rw [hcollapse, sub_self]
  have hB_rows : forall i j : Fin m, 1 <= i.val -> B i j = A i j := by
    intro i j hi
    dsimp only [B]; rw [Matrix.mul_apply, Finset.sum_eq_single i]
    . simp [E]
    . intro r _ hri
      have hi0 : Ne i.val 0 := by omega
      have hir : Ne i r := fun h => hri h.symm
      simp [E, hir, hi0]
    . intro h; exact False.elim (h (Finset.mem_univ i))
  have hB_det : B.det = B (Fin.mk 0 hm) (Fin.mk 0 hm) := by
    have hm1 : exists k : Nat, m = k + 1 := Exists.intro (m - 1) (by omega)
    cases hm1 with
    | intro k hk =>
      subst hk
      rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (Fin.mk 0 (Nat.zero_lt_succ k))]
      . simp only [pow_zero, one_mul]
        have hsub_det : (B.submatrix Fin.succ Fin.succ).det = 1 := by
          have htri : Matrix.BlockTriangular (B.submatrix Fin.succ Fin.succ) id := by
            intro a b hab
            have hlt : b.val < a.val := hab
            simp only [Matrix.submatrix_apply]
            rw [hB_rows a.succ b.succ (by simp)]
            exact hlow a.succ b.succ (by simp) (by simp) (by simp [hlt])
          rw [Matrix.det_of_isUpperTriangular htri]
          apply Finset.prod_eq_one
          intro a _
          simp only [Matrix.submatrix_apply]
          rw [hB_rows a.succ a.succ (by simp)]
          exact hdiag a.succ (by simp)
        have hsub_eq : B.submatrix Fin.succ (Fin.mk 0 (Nat.zero_lt_succ k)).succAbove =
            B.submatrix Fin.succ Fin.succ := by
          ext a b; simp [Matrix.submatrix_apply]
        rw [hsub_eq, hsub_det, mul_one]; rfl
      . intro j _ hj
        have hjpos : 1 <= j.val := by
          have hne : Ne j.val 0 := fun hz => hj (Fin.ext hz); omega
        change (-1 : R) ^ j.val * B (Fin.mk 0 (Nat.zero_lt_succ k)) j * _ = 0
        rw [hB_row0 j hjpos, mul_zero, zero_mul]
      . intro h; exact False.elim (h (Finset.mem_univ _))
  calc A.det = E.det * A.det := by rw [hE_det, one_mul]
    _ = B.det := (Matrix.det_mul E A).symm
    _ = B (Fin.mk 0 hm) (Fin.mk 0 hm) := hB_det
    _ = A (Fin.mk 0 hm) (Fin.mk 0 hm) -
        Finset.sum Finset.univ (fun b : Fin m' =>
          row0Elim b * A (Fin.mk (b.val + 1) (by omega)) (Fin.mk 0 hm)) :=
        hB_row0_gen (Fin.mk 0 hm)
    _ = _ := by
        congr 1
        simp only [row0Elim, Finset.sum_mul]
        exact Finset.sum_comm

/-- Proposition 3.1 exact determinant identity (repaired sign parity): for any `RectIMM` `M` of
length `L = M.len >= 1`, `det(M.gammaLoopsPoly) = (-1)^(L - 1) * M.eval` over every commutative
ring `R`. -/
theorem RectIMM.det_gammaLoopsPoly {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    (M : RectIMM R sigma) :
    M.gammaLoopsPoly.det = (-1 : MvPolynomial sigma R) ^ (M.len - 1) * M.eval := by
  let G := M.toLayeredABP
  have hm : 1 <= M.size := M.size_ge_one
  have hdiag : forall i : Fin M.size, 1 <= i.val -> M.gammaLoopsPoly i i = 1 := by
    intro i hi
    have hi0 : Ne i.val 0 := by omega
    simp [RectIMM.gammaLoopsPoly, RectIMM.gammaLoopsAffine, hi0]
  have hlow : forall i j : Fin M.size, 1 <= i.val -> 1 <= j.val -> j.val < i.val ->
      M.gammaLoopsPoly i j = 0 := by
    intro i j hi hj hlt
    have hi0 : Ne i.val 0 := by omega
    have hj0 : Ne j.val 0 := by omega
    have hij : Ne i j := fun h => by subst h; omega
    simp only [RectIMM.gammaLoopsPoly, RectIMM.gammaLoopsAffine, Matrix.of_apply,
      ite_eq_right hi0, ite_eq_right hj0, ite_eq_right hij]
    rw [G.toABP.acyclic _ _ (by dsimp; omega)]
    exact AffineForm.toPoly_zero
  have hdet := det_bordered_unitUpper hm M.gammaLoopsPoly hdiag hlow
  dsimp only at hdet
  rw [hdet]
  let m' := M.size - 1
  let N : Matrix (Fin m') (Fin m') (MvPolynomial sigma R) :=
    Matrix.of fun a b => if a = b then 0 else M.gammaLoopsPoly
      (Fin.mk (a.val + 1) (by omega)) (Fin.mk (b.val + 1) (by omega))
  have hN_eq : forall a b : Fin m',
      N a b = G.toABP.adjMatrix (Fin.mk (a.val + 1) (by omega))
        (Fin.mk (b.val + 1) (by omega)) := by
    intro a b
    dsimp only [N, Matrix.of_apply]
    by_cases hab : a = b
    . subst hab; rw [ite_eq_left rfl]; symm
      exact G.toABP.adjMatrix_strictlyUpper _ _ (le_refl _)
    . rw [ite_eq_right hab]
      have ha0 : Ne (a.val + 1) 0 := by omega
      have hb0 : Ne (b.val + 1) 0 := by omega
      have hne : Ne (Fin.mk (a.val + 1) (by omega) : Fin M.size)
          (Fin.mk (b.val + 1) (by omega)) := fun h =>
        hab (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      simp only [RectIMM.gammaLoopsPoly, RectIMM.gammaLoopsAffine, Matrix.of_apply,
        ite_eq_right ha0, ite_eq_right hb0, ite_eq_right hne, ABP.adjMatrix, G]
  -- Helper: restricting a sum over `Fin (M.size + 1)` to intermediate indices `1 .. M.size - 1`.
  have hsum_mid : forall f : Fin (M.size + 1) -> MvPolynomial sigma R,
      f (Fin.mk 0 (by omega)) = 0 -> f (Fin.mk M.size (Nat.lt_succ_self M.size)) = 0 ->
      Finset.sum Finset.univ f =
        Finset.sum Finset.univ (fun c : Fin m' => f (Fin.mk (c.val + 1) (by omega))) := by
    intro f h0 hs
    let emb : Fin m' -> Fin (M.size + 1) := fun c => Fin.mk (c.val + 1) (by omega)
    have hinj : Function.Injective emb := fun c1 c2 h =>
      Fin.ext (by have := congrArg Fin.val h; dsimp [emb] at this; omega)
    symm
    rw [<- Finset.sum_image (f := f) (fun c1 _ c2 _ h => hinj h)]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro w _ hw
    by_cases hw0 : w.val = 0
    . have hw' : w = Fin.mk 0 (by omega) := Fin.ext hw0
      rw [hw', h0]
    . by_cases hws : w.val = M.size
      . have hw' : w = Fin.mk M.size (Nat.lt_succ_self M.size) := Fin.ext hws
        rw [hw', hs]
      . exfalso; apply hw
        refine Finset.mem_image.mpr (Exists.intro (Fin.mk (w.val - 1) (by omega))
          (And.intro (Finset.mem_univ _) ?_))
        apply Fin.ext; dsimp [emb]; omega
  have hN_pow : forall (k : Nat) (a b : Fin m'),
      (N ^ k) a b = (G.toABP.adjMatrix ^ k) (Fin.mk (a.val + 1) (by omega))
        (Fin.mk (b.val + 1) (by omega)) := by
    intro k
    induction k with
    | zero =>
      intro a b
      by_cases hab : a = b
      . subst hab; simp [Matrix.one_apply_eq]
      . have hne : Ne (Fin.mk (a.val + 1) (by omega) : Fin (M.size + 1))
            (Fin.mk (b.val + 1) (by omega)) := fun h =>
          hab (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        simp [hab, hne]
    | succ k ih =>
      intro a b
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      rw [hsum_mid]
      . refine Finset.sum_congr rfl fun c _ => by rw [ih a c, hN_eq c b]
      . by_cases hk0 : k = 0
        . subst hk0; simp
        . rw [strictlyUpper_pow_apply_eq_zero G.toABP.adjMatrix G.toABP.adjMatrix_strictlyUpper
            k _ _ (by dsimp; omega), zero_mul]
      . rw [G.toABP.adjMatrix_strictlyUpper _ _ (by dsimp; omega), mul_zero]
  have h00 : M.gammaLoopsPoly (Fin.mk 0 hm) (Fin.mk 0 hm) = G.toABP.adjMatrix G.src G.snk := by
    simp only [RectIMM.gammaLoopsPoly, RectIMM.gammaLoopsAffine, Matrix.of_apply,
      ite_true, ABP.adjMatrix, G]
  have h0a : forall a : Fin m',
      M.gammaLoopsPoly (Fin.mk 0 hm) (Fin.mk (a.val + 1) (by omega)) =
        G.toABP.adjMatrix G.src (Fin.mk (a.val + 1) (by omega)) := by
    intro a; have ha0 : Ne (a.val + 1) 0 := by omega
    simp only [RectIMM.gammaLoopsPoly, RectIMM.gammaLoopsAffine, Matrix.of_apply,
      ite_true, ite_eq_right ha0, ABP.adjMatrix, G]
  have hb0 : forall b : Fin m',
      M.gammaLoopsPoly (Fin.mk (b.val + 1) (by omega)) (Fin.mk 0 hm) =
        G.toABP.adjMatrix (Fin.mk (b.val + 1) (by omega)) G.snk := by
    intro b; have hb0' : Ne (b.val + 1) 0 := by omega
    simp only [RectIMM.gammaLoopsPoly, RectIMM.gammaLoopsAffine, Matrix.of_apply,
      ite_eq_right hb0', ite_true, ABP.adjMatrix, G]
  have hnegN_entry : forall (k : Nat) (a b : Fin m'),
      ((-N) ^ k) a b = (-1 : MvPolynomial sigma R) ^ k * (N ^ k) a b := by
    intro k
    induction k with
    | zero => intro a b; simp
    | succ k ih =>
      intro a b
      rw [pow_succ (-N), pow_succ N, Matrix.mul_apply, Matrix.mul_apply,
        pow_succ (-1 : MvPolynomial sigma R), Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [ih a c, Matrix.neg_apply]; ring
  have hstep_k : forall k : Nat,
      Finset.sum Finset.univ (fun a : Fin m' =>
        Finset.sum Finset.univ (fun b : Fin m' =>
          G.toABP.adjMatrix G.src (Fin.mk (a.val + 1) (by omega)) *
            (((-N) ^ k) a b) *
            G.toABP.adjMatrix (Fin.mk (b.val + 1) (by omega)) G.snk)) =
      (-1 : MvPolynomial sigma R) ^ k * (G.toABP.adjMatrix ^ (k + 2)) G.src G.snk := by
    intro k
    have hpow2 : G.toABP.adjMatrix ^ (k + 2) =
        G.toABP.adjMatrix * (G.toABP.adjMatrix ^ k * G.toABP.adjMatrix) := by
      rw [pow_succ, pow_succ', Matrix.mul_assoc]
    rw [hpow2, Matrix.mul_apply, hsum_mid]
    . rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.mul_apply, hsum_mid]
      . rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hnegN_entry k a b, hN_pow k a b]; ring
      . by_cases hk0 : k = 0
        . subst hk0; simp
        . rw [strictlyUpper_pow_apply_eq_zero G.toABP.adjMatrix G.toABP.adjMatrix_strictlyUpper
            k _ _ (by dsimp; omega), zero_mul]
      . rw [G.toABP.adjMatrix_strictlyUpper _ G.snk (by
          have hsnk : G.snk.val = M.size := rfl; dsimp; omega), mul_zero]
    . rw [G.toABP.adjMatrix_strictlyUpper G.src _ (by
        have hsrc : G.src.val = 0 := rfl; dsimp; omega), zero_mul]
    . have hsnk_eq : Fin.mk M.size (Nat.lt_succ_self M.size) = G.snk := rfl
      rw [hsnk_eq, <- pow_succ, strictlyUpper_pow_apply_eq_zero G.toABP.adjMatrix
        G.toABP.adjMatrix_strictlyUpper (k + 1) G.snk G.snk (by omega), mul_zero]
  have htriple :
      Finset.sum Finset.univ (fun a : Fin m' =>
        Finset.sum Finset.univ (fun b : Fin m' =>
          M.gammaLoopsPoly (Fin.mk 0 hm) (Fin.mk (a.val + 1) (by omega)) *
            (Finset.sum (Finset.range m') (fun k => (-N) ^ k)) a b *
            M.gammaLoopsPoly (Fin.mk (b.val + 1) (by omega)) (Fin.mk 0 hm))) =
      Finset.sum (Finset.range m') (fun k =>
        (-1 : MvPolynomial sigma R) ^ k * (G.toABP.adjMatrix ^ (k + 2)) G.src G.snk) := by
    trans Finset.sum Finset.univ (fun a : Fin m' =>
      Finset.sum (Finset.range m') (fun k =>
        Finset.sum Finset.univ (fun b : Fin m' =>
          G.toABP.adjMatrix G.src (Fin.mk (a.val + 1) (by omega)) *
            (((-N) ^ k) a b) *
            G.toABP.adjMatrix (Fin.mk (b.val + 1) (by omega)) G.snk)))
    . refine Finset.sum_congr rfl fun a _ => ?_
      simp only [h0a, hb0, Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_comm
    . rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => hstep_k k
  rw [h00, htriple, <- M.toLayeredABP_eval, G.eval_eq_pow]
  have hL : G.numLayers = M.len := rfl
  rw [hL]
  by_cases hL1 : M.len = 1
  . rw [hL1]; simp only [Nat.sub_self, pow_zero, one_mul, pow_one]
    have hzero : Finset.sum (Finset.range m') (fun k =>
        (-1 : MvPolynomial sigma R) ^ k * (G.toABP.adjMatrix ^ (k + 2)) G.src G.snk) = 0 := by
      apply Finset.sum_eq_zero; intro k _
      rw [G.adjMatrix_pow_layer (k + 2) G.src G.snk (by rw [G.layer_src, G.layer_snk, hL, hL1]; omega),
        mul_zero]
    rw [hzero, sub_zero]
  . have hLge2 : 2 <= M.len := by have := M.len_ge_one; omega
    have h00_zero : G.toABP.adjMatrix G.src G.snk = 0 := by
      have h1 := G.adjMatrix_pow_layer 1 G.src G.snk (by rw [G.layer_src, G.layer_snk, hL]; omega)
      simpa [pow_one] using h1
    rw [h00_zero, zero_sub]
    by_cases hfit : M.len - 2 < m'
    . rw [Finset.sum_eq_single (M.len - 2)]
      . have hadd : M.len - 2 + 2 = M.len := by omega
        rw [hadd, <- neg_mul]
        congr 1
        have hs : M.len - 1 = (M.len - 2) + 1 := by omega
        rw [hs, pow_succ]; ring
      . intro k _ hkne
        rw [G.adjMatrix_pow_layer (k + 2) G.src G.snk (by rw [G.layer_src, G.layer_snk, hL]; omega),
          mul_zero]
      . intro h; exact False.elim (h (Finset.mem_range.mpr hfit))
    . have hge : M.size + 1 <= M.len := by omega
      rw [strictlyUpper_pow_eq_zero_of_ge G.toABP.adjMatrix G.toABP.adjMatrix_strictlyUpper hge,
        Matrix.zero_apply, mul_zero]
      have hsum_zero : Finset.sum (Finset.range m') (fun k =>
          (-1 : MvPolynomial sigma R) ^ k * (G.toABP.adjMatrix ^ (k + 2)) G.src G.snk) = 0 := by
        apply Finset.sum_eq_zero; intro k hk
        have hklt : k < m' := Finset.mem_range.mp hk
        rw [G.adjMatrix_pow_layer (k + 2) G.src G.snk (by rw [G.layer_src, G.layer_snk, hL]; omega),
          mul_zero]
      rw [hsum_zero, neg_zero]

/-- Build an `AffineDetRep` of `(-1)^(M.len - 1) * M.eval` of size `M.size` from a `RectIMM`. -/
noncomputable def RectIMM.toSignedAffineDetRep {R : Type*} [CommRing R] {sigma : Type*}
    [Fintype sigma] (M : RectIMM R sigma) :
    AffineDetRep R ((-1 : MvPolynomial sigma R) ^ (M.len - 1) * M.eval) M.size where
  constPart := Matrix.of fun i j => (M.gammaLoopsAffine i j).constTerm
  linPart := fun p s => (M.gammaLoopsAffine p.1 p.2).linCoeff s
  det_eq := M.det_gammaLoopsPoly

/-- Build an exact `AffineDetRep` of `M.eval` of size `M.size` from a `RectIMM` (flipping row `0`
when `M.len` is even, repairing the sign parity of Proposition 3.1). -/
noncomputable def RectIMM.toAffineDetRep {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    (M : RectIMM R sigma) : AffineDetRep R M.eval M.size :=
  let s : R := (-1 : R) ^ (M.len - 1)
  let rep0 := scaleFirstRowDetRep M.size_ge_one M.toSignedAffineDetRep s
  { constPart := rep0.constPart
    linPart := rep0.linPart
    det_eq := by
      have h : (Matrix.of fun i j =>
          MvPolynomial.C (rep0.constPart i j) +
            Finset.sum Finset.univ (fun v : sigma =>
              MvPolynomial.C (rep0.linPart (i, j) v) * MvPolynomial.X v)).det =
        MvPolynomial.C s * ((-1 : MvPolynomial sigma R) ^ (M.len - 1) * M.eval) := rep0.det_eq
      have hrhs : MvPolynomial.C s * ((-1 : MvPolynomial sigma R) ^ (M.len - 1) * M.eval) =
          M.eval := by
        have hC : MvPolynomial.C s = (-1 : MvPolynomial sigma R) ^ (M.len - 1) := by simp [s]
        rw [hC, <- mul_assoc, <- mul_pow]
        have hsq : ((-1 : MvPolynomial sigma R) * -1) = 1 := by ring
        rw [hsq, one_pow, one_mul]
      exact h.trans hrhs }

/-- Regularity of `RectIMM.toAffineDetRep` whenever `MvPolynomial.eval 0 M.eval = 0` (Proposition 3.1,
second part): the constant part has rank `M.size - 1` over every field `F`. -/
theorem RectIMM.toAffineDetRep_isRegular {F : Type*} [Field F] {sigma : Type*} [Fintype sigma]
    (M : RectIMM F sigma) (hzero : MvPolynomial.eval (fun _ : sigma => (0 : F)) M.eval = 0) :
    IsRegularDetRep M.toAffineDetRep := by
  have hs_ne : Ne ((-1 : F) ^ (M.len - 1)) 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hreg0 : IsRegularDetRep M.toSignedAffineDetRep := by
    refine And.intro M.size_ge_one ?_
    let Lam := M.toSignedAffineDetRep.constPart
    have hdet0 : Lam.det = 0 := by
      have h1 := M.toSignedAffineDetRep.det_evalAt (fun _ : sigma => (0 : F))
      have hevalAt : M.toSignedAffineDetRep.evalAt (fun _ : sigma => (0 : F)) = Lam := by
        ext i j; simp [AffineDetRep.evalAt, Lam]
      rw [hevalAt] at h1
      rw [h1, map_mul, hzero, mul_zero]
    have hrank_lt : Lam.rank < M.size := by
      by_contra hge
      have hle : Lam.rank <= M.size := by
        simpa [Fintype.card_fin] using Matrix.rank_le_card_height Lam
      have hker : LinearMap.ker Lam.mulVecLin = Bot.bot := by
        have hrk := LinearMap.finrank_range_add_finrank_ker Lam.mulVecLin
        rw [Module.finrank_fin_fun] at hrk
        have hran : Module.finrank F (LinearMap.range Lam.mulVecLin) = M.size := by
          change Lam.rank = M.size; omega
        exact Submodule.finrank_eq_zero.mp (by omega)
      have hsurj : Function.Surjective Lam.mulVecLin :=
        LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hker)
      choose cols hcols using fun j : Fin M.size => hsurj (Pi.single j (1 : F))
      let B : Matrix (Fin M.size) (Fin M.size) F := (Matrix.of cols).transpose
      have hLB : Lam * B = 1 := by
        ext i j
        have hc := congrFun (hcols j) i
        simpa [B, Matrix.mul_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
          Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
          using hc
      have h10 : (1 : F) = 0 := by
        calc (1 : F) = (1 : Matrix (Fin M.size) (Fin M.size) F).det := Matrix.det_one.symm
          _ = (Lam * B).det := congrArg Matrix.det hLB.symm
          _ = Lam.det * B.det := Matrix.det_mul Lam B
          _ = 0 := by rw [hdet0, zero_mul]
      exact one_ne_zero h10
    have hrank_ge : M.size - 1 <= Lam.rank := by
      let m' := M.size - 1
      let cols : Fin m' -> (Fin M.size -> F) := fun j i => Lam i (Fin.mk (j.val + 1) (by omega))
      have hmem : forall j : Fin m',
          Membership.mem (LinearMap.range Lam.mulVecLin) (cols j) := by
        intro j
        refine Exists.intro (Pi.single (Fin.mk (j.val + 1) (by omega)) (1 : F)) ?_
        ext i
        simp [cols, Matrix.mulVec, dotProduct, Pi.single_apply]
      have hli : LinearIndependent F cols := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hback : forall d : Nat, forall j : Fin m', m' - 1 - j.val = d -> g j = 0 := by
          intro d
          induction d using Nat.strong_induction_on with
          | h d ih =>
            intro j hdj
            have hrow := congrFun hg (Fin.mk (j.val + 1) (by omega))
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hrow
            rw [Finset.sum_eq_single j] at hrow
            . have hdiag1 : cols j (Fin.mk (j.val + 1) (by omega)) = 1 := by
                have hj0 : Ne (j.val + 1) 0 := by omega
                simp only [cols, Lam, RectIMM.toSignedAffineDetRep, RectIMM.gammaLoopsAffine,
                  Matrix.of_apply, ite_eq_right hj0, ite_true, AffineForm.const]
              rw [hdiag1, mul_one] at hrow; exact hrow
            . intro k _ hkj
              by_cases hlt : k.val < j.val
              . have hzero : cols k (Fin.mk (j.val + 1) (by omega)) = 0 := by
                  have hj0 : Ne (j.val + 1) 0 := by omega
                  have hk0 : Ne (k.val + 1) 0 := by omega
                  have hne : Ne (Fin.mk (j.val + 1) (by omega) : Fin M.size)
                      (Fin.mk (k.val + 1) (by omega)) := fun h =>
                    hkj (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
                  simp only [cols, Lam, RectIMM.toSignedAffineDetRep, Matrix.of_apply,
                    RectIMM.gammaLoopsAffine, ite_eq_right hj0, ite_eq_right hk0, ite_eq_right hne]
                  rw [M.toLayeredABP.toABP.acyclic _ _ (by dsimp; omega)]; rfl
                rw [hzero, mul_zero]
              . have hgk : g k = 0 := ih (m' - 1 - k.val) (by
                  have hgt : j.val < k.val := by
                    by_contra hle; exact hkj (Fin.ext (by omega))
                  omega) k rfl
                rw [hgk, zero_mul]
            . intro h; exact False.elim (h (Finset.mem_univ j))
        intro j; exact hback (m' - 1 - j.val) j rfl
      let colsSub : Fin m' -> LinearMap.range Lam.mulVecLin := fun j => Subtype.mk (cols j) (hmem j)
      have hliSub : LinearIndependent F colsSub := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        apply Fintype.linearIndependent_iff.mp hli g
        simpa [colsSub] using congrArg Subtype.val hg
      have hcard : m' <= Lam.rank := by
        simpa [Fintype.card_fin, Matrix.rank] using LinearIndependent.fintype_card_le_finrank hliSub
      exact hcard
    change Lam.rank = M.size - 1
    omega
  exact scaleFirstRowDetRep_isRegular M.size_ge_one hreg0 hs_ne

/-- Proposition 3.1 (constructive form): any size-`n` layered ABP yields a size-`(n - 1)`
determinantal representation over every commutative ring `R`. -/
theorem prop31_hasDetRep_of_hasLayeredABP {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {P : MvPolynomial sigma R} {n : Nat} (h : HasLayeredABP R P n) :
    1 <= n - 1 /\ HasDetRep R P (n - 1) := by
  cases h with
  | intro G hG =>
    have hn : 2 <= n := G.size_ge_two
    let M := G.toRectIMM
    have hsz : M.size = n - 1 := G.toRectIMM_size
    have hev : M.eval = P := by rw [G.toRectIMM_eval, hG]
    refine And.intro (by omega) ?_
    have hrep : AffineDetRep R P (n - 1) := by rw [<- hsz, <- hev]; exact M.toAffineDetRep
    exact Nonempty.intro hrep

/-- Proposition 3.1 (regular constructive form): any size-`n` layered ABP for `P` with `P(0) = 0`
yields a size-`(n - 1)` regular determinantal representation over every field `F`. -/
theorem prop31_hasRegularDetRep_of_hasLayeredABP {F : Type*} [Field F] {sigma : Type*}
    [Fintype sigma] {P : MvPolynomial sigma F} {n : Nat}
    (h : HasLayeredABP F P n) (hzero : MvPolynomial.eval (fun _ : sigma => (0 : F)) P = 0) :
    HasRegularDetRep F P (n - 1) := by
  cases h with
  | intro G hG =>
    let M := G.toRectIMM
    have hsz : M.size = n - 1 := G.toRectIMM_size
    have hev : M.eval = P := by rw [G.toRectIMM_eval, hG]
    have hreg : IsRegularDetRep M.toAffineDetRep :=
      M.toAffineDetRep_isRegular (by rw [hev]; exact hzero)
    rw [<- hsz, <- hev]
    exact Exists.intro M.toAffineDetRep hreg

/-- Concrete sign-parity witness at `L = 1`: `det([[X_0]]) = +X_0 = (-1)^(1-1) * X_0`,
refuting the printed claim that odd length gives `-det(A) = P`. -/
theorem prop31_sign_parity_L1_witness (R : Type*) [CommRing R] :
    Matrix.det (Matrix.of fun (_ _ : Fin 1) => (MvPolynomial.X (Fin.mk 0 Nat.zero_lt_one) :
      MvPolynomial (Fin 1) R)) =
      MvPolynomial.X (Fin.mk 0 Nat.zero_lt_one) := by
  simp

/-- Concrete sign-parity witness at `L = 2`: `det([[0, X_1], [X_0, 1]]) = -X_0 * X_1`,
refuting the printed claim that even length gives `+det(A) = P`. -/
theorem prop31_sign_parity_L2_witness (R : Type*) [CommRing R] :
    let x0 : MvPolynomial (Fin 2) R := MvPolynomial.X (Fin.mk 0 (by decide))
    let x1 : MvPolynomial (Fin 2) R := MvPolynomial.X (Fin.mk 1 (by decide))
    let A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) R) :=
      Matrix.of fun i j =>
        if i.val = 0 then (if j.val = 0 then 0 else x1)
        else (if j.val = 0 then x0 else 1)
    A.det = -(x0 * x1) := by
  intro x0 x1 A
  rw [Matrix.det_fin_two]
  simp only [A, Matrix.of_apply, Fin.val_zero, Fin.val_one]
  norm_num
  ring

end Proposition31

/-! ## Section 5: Theorem 4.1(5) Repaired Homogenization & Constant-Path Contraction -/

section Homogenization

/-- Constant adjacency matrix `A_0` of an `ABP`. -/
def ABP.constAdjMatrix {R : Type*} [Zero R] {sigma : Type*} {n : Nat}
    (G : ABP R sigma n) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun u v => (G.edgeWeight u v).constTerm

/-- Linear adjacency matrix `A_1` of an `ABP`. -/
noncomputable def ABP.linAdjMatrix {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {n : Nat} (G : ABP R sigma n) : Matrix (Fin n) (Fin n) (MvPolynomial sigma R) :=
  Matrix.of fun u v => linToPoly (G.edgeWeight u v).linCoeff

/-- Exact decomposition `A = C(A_0) + A_1` of an `ABP`'s adjacency matrix. -/
theorem ABP.adjMatrix_eq_const_add_lin {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {n : Nat} (G : ABP R sigma n) :
    G.adjMatrix = G.constAdjMatrix.map MvPolynomial.C + G.linAdjMatrix := by
  ext u v
  simp [ABP.adjMatrix, ABP.constAdjMatrix, ABP.linAdjMatrix, AffineForm.toPoly]

/-- Strict upper-triangularity of `G.constAdjMatrix`. -/
theorem ABP.constAdjMatrix_strictlyUpper {R : Type*} [Zero R] {sigma : Type*} {n : Nat}
    (G : ABP R sigma n) (u v : Fin n) (h : v.val <= u.val) :
    G.constAdjMatrix u v = 0 := by
  simp [ABP.constAdjMatrix, G.acyclic u v h, AffineForm.zero]

/-- Strict upper-triangularity of `G.linAdjMatrix`. -/
theorem ABP.linAdjMatrix_strictlyUpper {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {n : Nat} (G : ABP R sigma n) (u v : Fin n) (h : v.val <= u.val) :
    G.linAdjMatrix u v = 0 := by
  simp [ABP.linAdjMatrix, G.acyclic u v h, AffineForm.zero]

/-- Constant-path closure matrix `C = sum_{k < n} A_0^k = (I - A_0)^{-1}` of an `ABP`. -/
def ABP.constClosure {R : Type*} [Ring R] {sigma : Type*} {n : Nat}
    (G : ABP R sigma n) : Matrix (Fin n) (Fin n) R :=
  Finset.sum (Finset.range n) (fun k => G.constAdjMatrix ^ k)

/-- `G.constClosure` is upper-triangular (`C u v = 0` whenever `v < u`). -/
theorem ABP.constClosure_upper {R : Type*} [Ring R] {sigma : Type*} {n : Nat}
    (G : ABP R sigma n) (u v : Fin n) (h : v.val < u.val) :
    G.constClosure u v = 0 := by
  unfold ABP.constClosure
  rw [Matrix.sum_apply]
  apply Finset.sum_eq_zero; intro k _
  exact strictlyUpper_pow_apply_eq_zero G.constAdjMatrix G.constAdjMatrix_strictlyUpper k u v
    (by omega)

/-- Exact degree-`d` homogeneous-component formula for ANY `ABP` over any commutative ring `R`:
`homogeneousComponent d (G.eval) = ((C * A_1)^d * C)_{src, snk}`, where `C = (I - A_0)^{-1}`. -/
theorem ABP.homogeneousComponent_eval {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {n : Nat} (G : ABP R sigma n) (d : Nat) :
    MvPolynomial.homogeneousComponent d G.eval =
      ((G.constClosure.map (MvPolynomial.C : RingHom R (MvPolynomial sigma R)) *
          G.linAdjMatrix) ^ d *
        G.constClosure.map (MvPolynomial.C : RingHom R (MvPolynomial sigma R))) G.src G.snk := by
  let Cmat : Matrix (Fin n) (Fin n) (MvPolynomial sigma R) :=
    G.constClosure.map (MvPolynomial.C : RingHom R (MvPolynomial sigma R))
  let A0 : Matrix (Fin n) (Fin n) (MvPolynomial sigma R) :=
    G.constAdjMatrix.map (MvPolynomial.C : RingHom R (MvPolynomial sigma R))
  let A1 : Matrix (Fin n) (Fin n) (MvPolynomial sigma R) := G.linAdjMatrix
  let M : Matrix (Fin n) (Fin n) (MvPolynomial sigma R) := Cmat * A1
  have hC_upper : forall u v : Fin n, v.val < u.val -> Cmat u v = 0 := by
    intro u v h; simp [Cmat, G.constClosure_upper u v h]
  have hM_strict : forall u v : Fin n, v.val <= u.val -> M u v = 0 :=
    strictlyUpper_mul_left Cmat A1 hC_upper G.linAdjMatrix_strictlyUpper
  have hM_nilp : M ^ n = 0 := strictlyUpper_pow_eq_zero M hM_strict
  have hA0_nilp : G.constAdjMatrix ^ n = 0 :=
    strictlyUpper_pow_eq_zero G.constAdjMatrix G.constAdjMatrix_strictlyUpper
  have hC_inv : (1 - A0) * Cmat = 1 := by
    have h1 := one_sub_mul_geomSum G.constAdjMatrix hA0_nilp
    apply Matrix.ext; intro i j
    have hij := congrArg (fun X => (MvPolynomial.C (X i j) : MvPolynomial sigma R)) h1
    change (MvPolynomial.C : RingHom R (MvPolynomial sigma R))
        (((1 - G.constAdjMatrix) * G.constClosure) i j) =
      (MvPolynomial.C : RingHom R (MvPolynomial sigma R)) ((1 : Matrix (Fin n) (Fin n) R) i j)
      at hij
    simpa [A0, Cmat, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, map_sum,
      map_mul, map_sub] using hij
  have hfac : (1 - G.adjMatrix) = (1 - A0) * (1 - M) := by
    rw [mul_sub, mul_one, G.adjMatrix_eq_const_add_lin]
    change 1 - (A0 + A1) = (1 - A0) - (1 - A0) * (Cmat * A1)
    rw [<- Matrix.mul_assoc, hC_inv, one_mul]; abel
  have hpath_eq : G.pathSum = Finset.sum (Finset.range n) (fun k => M ^ k) * Cmat := by
    have h1 : G.pathSum * (1 - G.adjMatrix) = 1 :=
      geomSum_mul_one_sub G.adjMatrix G.adjMatrix_pow_eq_zero
    have h2 : (1 - G.adjMatrix) * (Finset.sum (Finset.range n) (fun k => M ^ k) * Cmat) = 1 := by
      rw [hfac, Matrix.mul_assoc, <- Matrix.mul_assoc (1 - M),
        one_sub_mul_geomSum M hM_nilp, one_mul, hC_inv]
    calc G.pathSum = G.pathSum * 1 := (Matrix.mul_one _).symm
      _ = G.pathSum * ((1 - G.adjMatrix) * (Finset.sum (Finset.range n) (fun k => M ^ k) * Cmat)) := by
          rw [h2]
      _ = (G.pathSum * (1 - G.adjMatrix)) * (Finset.sum (Finset.range n) (fun k => M ^ k) * Cmat) := by
          rw [Matrix.mul_assoc]
      _ = Finset.sum (Finset.range n) (fun k => M ^ k) * Cmat := by rw [h1, one_mul]
  have hM_homog1 : forall u v : Fin n, (M u v).IsHomogeneous 1 := by
    intro u v; dsimp only [M]; rw [Matrix.mul_apply]
    apply MvPolynomial.IsHomogeneous.sum; intro w _
    have h1 : (Cmat u w).IsHomogeneous 0 := MvPolynomial.isHomogeneous_C sigma (G.constClosure u w)
    have h2 : (A1 w v).IsHomogeneous 1 := linToPoly_isHomogeneous (G.edgeWeight w v).linCoeff
    simpa using h1.mul h2
  have hM_pow_homog : forall (k : Nat) (u v : Fin n), ((M ^ k) u v).IsHomogeneous k := by
    intro k
    induction k with
    | zero =>
      intro u v
      by_cases huv : u = v
      . subst huv; simpa using MvPolynomial.isHomogeneous_one sigma R
      . simp [huv, MvPolynomial.isHomogeneous_zero]
    | succ k ih =>
      intro u v; rw [pow_succ, Matrix.mul_apply]
      apply MvPolynomial.IsHomogeneous.sum; intro w _
      exact (ih u w).mul (hM_homog1 w v)
  have hMC_homog : forall (k : Nat) (u v : Fin n), ((M ^ k * Cmat) u v).IsHomogeneous k := by
    intro k u v; rw [Matrix.mul_apply]
    apply MvPolynomial.IsHomogeneous.sum; intro w _
    have h1 : ((M ^ k) u w).IsHomogeneous k := hM_pow_homog k u w
    have h2 : (Cmat w v).IsHomogeneous 0 := MvPolynomial.isHomogeneous_C sigma (G.constClosure w v)
    simpa using h1.mul h2
  have heval_sum : G.eval = Finset.sum (Finset.range n) (fun k => (M ^ k * Cmat) G.src G.snk) := by
    unfold ABP.eval ABP.evalVertex
    rw [hpath_eq, Finset.sum_mul, Matrix.sum_apply]
  rw [heval_sum, map_sum]
  by_cases hdn : d < n
  . rw [Finset.sum_eq_single d]
    . exact MvPolynomial.homogeneousComponent_eq_self (hMC_homog d G.src G.snk)
    . intro k _ hkd
      rw [MvPolynomial.homogeneousComponent_of_mem (hMC_homog k G.src G.snk)]
      exact ite_eq_right (fun h => hkd h.symm)
    . intro h; exact False.elim (h (Finset.mem_range.mpr hdn))
  . have hge : n <= d := Nat.le_of_not_lt hdn
    rw [strictlyUpper_pow_eq_zero_of_ge M hM_strict hge, Matrix.zero_mul, Matrix.zero_apply]
    apply Finset.sum_eq_zero; intro k hk
    have hklt : k < n := Finset.mem_range.mp hk
    rw [MvPolynomial.homogeneousComponent_of_mem (hMC_homog k G.src G.snk)]
    exact ite_eq_right (by omega)

/-- Repaired homogenization of an arbitrary `ABP` `G` of size `n` to a `HomogIMM` of degree `d >= 1`
and size `1 + (d - 1) * n` (giving a `DegLayeredABP` of size `2 + (d - 1) * n <= (d + 1) * n`),
handling constant sink edges cleanly. -/
def ABP.homogenizeToHomogIMM {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {n : Nat} (G : ABP R sigma n) (d : Nat) (hd : 1 <= d) : HomogIMM R sigma d :=
  let CL : Fin n -> Fin n -> sigma -> R := fun u v s =>
    Finset.sum Finset.univ (fun w : Fin n => G.constClosure u w * (G.edgeWeight w v).linCoeff s)
  let CLC : Fin n -> Fin n -> sigma -> R := fun u v s =>
    Finset.sum Finset.univ (fun w : Fin n => CL u w s * G.constClosure w v)
  let w : Fin (d + 1) -> Nat := fun k =>
    if k.val = 0 then 1 else if k.val = d then 1 else n
  have hw_mid : forall (t : Fin (d + 1)), Ne t.val 0 -> Ne t.val d -> w t = n := by
    intro t h0 hd'
    dsimp only [w]
    rw [ite_eq_right h0, ite_eq_right hd']
  { deg_ge_one := hd
    width := w
    width_zero := by simp [w]
    width_last := by
      have hd0 : Ne d 0 := by omega
      simp [w, hd0]
    factors := fun k => Matrix.of fun i j =>
      if hk0 : k.val = 0 then
        if hkd : k.val + 1 = d then CLC G.src G.snk
        else CL G.src (Fin.mk j.val (by
          have hw : w k.succ = n := hw_mid k.succ (by dsimp; omega) hkd
          rw [<- hw]; exact j.isLt))
      else if hkd : k.val + 1 = d then
        CLC (Fin.mk i.val (by
          have hw : w k.castSucc = n := hw_mid k.castSucc hk0 (by dsimp; omega)
          rw [<- hw]; exact i.isLt)) G.snk
      else
        CL (Fin.mk i.val (by
          have hw : w k.castSucc = n := hw_mid k.castSucc hk0 (by dsimp; omega)
          rw [<- hw]; exact i.isLt))
        (Fin.mk j.val (by
          have hw : w k.succ = n := hw_mid k.succ (by dsimp; omega) hkd
          rw [<- hw]; exact j.isLt)) }

/-- Size of `G.homogenizeToHomogIMM d hd` is `1 + (d - 1) * n`. -/
theorem ABP.homogenizeToHomogIMM_size {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {n : Nat} (G : ABP R sigma n) (d : Nat) (hd : 1 <= d) :
    (G.homogenizeToHomogIMM d hd).size = 1 + (d - 1) * n := by
  unfold HomogIMM.size ABP.homogenizeToHomogIMM
  dsimp only
  let k0 : Fin d := Fin.mk 0 hd
  rw [<- Finset.add_sum_erase _ _ (Finset.mem_univ k0)]
  have h0 : (if (k0.castSucc).val = 0 then 1 else if (k0.castSucc).val = d then 1 else n) = 1 := by
    simp [k0]
  rw [h0]; congr 1
  have hrest :
      Finset.sum (Finset.univ.erase k0) (fun k : Fin d =>
        if (k.castSucc).val = 0 then 1 else if (k.castSucc).val = d then 1 else n) =
      Finset.sum (Finset.univ.erase k0) (fun _ : Fin d => n) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk0 : Ne k.val 0 := fun hz => (Finset.mem_erase.mp hk).1 (Fin.ext hz)
    have hkd : Ne k.val d := by omega
    simp [hk0, hkd]
  rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k0),
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- `G.homogenizeToHomogIMM d hd` evaluates to `MvPolynomial.homogeneousComponent d G.eval`. -/
theorem ABP.homogenizeToHomogIMM_eval {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {n : Nat} (G : ABP R sigma n) (d : Nat) (hd : 1 <= d) :
    (G.homogenizeToHomogIMM d hd).eval = MvPolynomial.homogeneousComponent d G.eval := by
  rw [G.homogeneousComponent_eval d]
  let Cmat : Matrix (Fin n) (Fin n) (MvPolynomial sigma R) := G.constClosure.map MvPolynomial.C
  let M : Matrix (Fin n) (Fin n) (MvPolynomial sigma R) := Cmat * G.linAdjMatrix
  let H := G.homogenizeToHomogIMM d hd
  have hCL : forall u v : Fin n,
      linToPoly (fun s => Finset.sum Finset.univ (fun w : Fin n =>
        G.constClosure u w * (G.edgeWeight w v).linCoeff s)) = M u v := by
    intro u v; rw [linToPoly_sum]
    simp only [M, Cmat, ABP.linAdjMatrix, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply,
      linToPoly_smul]
  have hCLC : forall u v : Fin n,
      linToPoly (fun s => Finset.sum Finset.univ (fun w : Fin n =>
        Finset.sum Finset.univ (fun r : Fin n =>
          G.constClosure u r * (G.edgeWeight r w).linCoeff s) * G.constClosure w v)) =
      (M * Cmat) u v := by
    intro u v; rw [linToPoly_sum]
    simp only [Matrix.mul_apply, Cmat, Matrix.map_apply]
    refine Finset.sum_congr rfl fun w _ => ?_
    have h1 : (fun s => (Finset.sum Finset.univ (fun r : Fin n =>
          G.constClosure u r * (G.edgeWeight r w).linCoeff s)) * G.constClosure w v) =
        (fun s => G.constClosure w v * (Finset.sum Finset.univ (fun r : Fin n =>
          G.constClosure u r * (G.edgeWeight r w).linCoeff s))) := by ext s; ring
    rw [h1, linToPoly_smul, hCL u w, mul_comm]
  have hpref : forall (k : Nat) (hk1 : 1 <= k) (hkd : k < d)
      (j : Fin (H.width (Fin.mk k (by omega)))),
      H.evalPrefix k (Nat.le_of_lt hkd) j =
        (M ^ k) G.src (Fin.mk j.val (by
          have hk0 : Ne k 0 := by omega
          have hkd' : Ne k d := by omega
          have hw : H.width (Fin.mk k (by omega)) = n := by
            simp [H, ABP.homogenizeToHomogIMM, hk0, hkd']
          exact Nat.lt_of_lt_of_eq j.isLt hw)) := by
    intro k
    induction k with
    | zero => intro hk1; omega
    | succ k ih =>
      intro _ hkd j
      rw [H.evalPrefix_succ k (Nat.le_of_lt hkd) j]
      by_cases hk0 : k = 0
      . subst hk0
        have hw0 : H.width (Fin.mk 0 (Nat.zero_lt_succ d)) = 1 := H.width_zero
        rw [Finset.sum_eq_single (Fin.mk 0 (by rw [hw0]; exact Nat.zero_lt_one))]
        . have h1 : H.evalPrefix 0 (Nat.zero_le d)
              (Fin.mk 0 (by rw [hw0]; exact Nat.zero_lt_one)) = 1 := rfl
          rw [h1, one_mul, pow_one]
          have hne : Ne (0 + 1) d := by omega
          simp only [H, ABP.homogenizeToHomogIMM, hne, dite_true, dite_false]
          exact hCL G.src _
        . intro i _ hi; exfalso; exact hi (Fin.ext (by omega))
        . intro h; exact False.elim (h (Finset.mem_univ _))
      . have hk1 : 1 <= k := by omega
        have hwk : H.width (Fin.mk k (by omega)) = n := by
          have hkd' : Ne k d := by omega
          simp [H, ABP.homogenizeToHomogIMM, hk0, hkd']
        rw [pow_succ, Matrix.mul_apply]
        let e : Equiv (Fin (H.width (Fin.mk k (by omega)))) (Fin n) := finCongr hwk
        refine Fintype.sum_equiv e _ _ fun i => ?_
        rw [ih hk1 (by omega) i]
        have hne : Ne (k + 1) d := by omega
        have hfac :
            linToPoly (H.factors (Fin.mk k (Nat.le_of_lt hkd)) i j) =
              M (e i) (Fin.mk j.val (by
                have hw : H.width (Fin.mk (k + 1) (by omega)) = n := by
                  have h2 : Ne (k + 1) d := by omega
                  simp [H, ABP.homogenizeToHomogIMM, h2]
                exact Nat.lt_of_lt_of_eq j.isLt hw)) := by
          simp only [H, ABP.homogenizeToHomogIMM, hk0, hne, dite_false]
          exact hCL (e i) _
        rw [hfac]; rfl
  have hstep_d : Exists fun m : Nat => d = m + 1 := Exists.intro (d - 1) (by omega)
  cases hstep_d with
  | intro m hdm =>
    subst hdm
    change H.evalPrefix (m + 1) (le_refl (m + 1))
        (Fin.mk 0 (by rw [H.width_last]; exact Nat.zero_lt_one)) = _
    rw [H.evalPrefix_succ m (le_refl (m + 1))]
    by_cases hm0 : m = 0
    . subst hm0
      have hw0 : H.width (Fin.mk 0 (Nat.zero_lt_succ 1)) = 1 := H.width_zero
      rw [Finset.sum_eq_single (Fin.mk 0 (by rw [hw0]; exact Nat.zero_lt_one))]
      . have h1 : H.evalPrefix 0 (Nat.zero_le 1)
            (Fin.mk 0 (by rw [hw0]; exact Nat.zero_lt_one)) = 1 := rfl
        rw [h1, one_mul, pow_one]
        simp only [H, ABP.homogenizeToHomogIMM, Matrix.of_apply, dite_true]
        exact hCLC G.src G.snk
      . intro i _ hi; exfalso; exact hi (Fin.ext (by omega))
      . intro h; exact False.elim (h (Finset.mem_univ _))
    . have hm1 : 1 <= m := by omega
      have hwm : H.width (Fin.mk m (by omega)) = n := by
        simp [H, ABP.homogenizeToHomogIMM, hm0]
      have hpow_assoc : M ^ (m + 1) * Cmat = M ^ m * (M * Cmat) := by
        rw [pow_succ, Matrix.mul_assoc]
      rw [hpow_assoc, Matrix.mul_apply]
      let e : Equiv (Fin (H.width (Fin.mk m (by omega)))) (Fin n) := finCongr hwm
      refine Fintype.sum_equiv e _ _ fun i => ?_
      rw [hpref m hm1 (Nat.lt_succ_self m) i]
      have hfac :
          linToPoly (H.factors (Fin.mk m (Nat.lt_succ_self m)) i
            (Fin.mk 0 (Nat.lt_of_lt_of_eq Nat.zero_lt_one H.width_last.symm))) =
          (M * Cmat) (e i) G.snk := by
        simp only [H, ABP.homogenizeToHomogIMM, hm0, dite_false, dite_true]
        exact hCLC (e i) G.snk
      rw [hfac]; rfl

/-- Theorem 4.1(5) constructive bound: any size-`n` `ABP` computing a degree-`d` homogeneous
polynomial (`1 <= d`) converts to a `DegLayeredABP` of size `2 + (d - 1) * n <= (d + 1) * n`. -/
theorem thm41_part5_constructive {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {d n : Nat} (hd : 1 <= d) {P : MvPolynomial sigma R} (hP : P.IsHomogeneous d)
    (h : HasABP R P n) :
    HasDegLayeredABP R d P (2 + (d - 1) * n) /\ 2 + (d - 1) * n <= (d + 1) * n := by
  cases h with
  | intro G hG =>
    have hn : 2 <= n := G.size_ge_two
    let H := G.homogenizeToHomogIMM d hd
    have hsz : H.size + 1 = 2 + (d - 1) * n := by
      rw [G.homogenizeToHomogIMM_size d hd]; omega
    have hev : H.eval = P := by
      rw [G.homogenizeToHomogIMM_eval d hd, hG]
      exact MvPolynomial.homogeneousComponent_eq_self hP
    have hle_sz : 2 + (d - 1) * n <= (d + 1) * n := by
      have hmul : (d - 1) * n + 2 * n = (d + 1) * n := by
        have h1 : (d - 1) + 2 = d + 1 := by omega
        rw [<- add_mul, h1]
      omega
    refine And.intro ?_ hle_sz
    rw [<- hsz]
    exact Exists.intro H.toDegLayeredABP (by rw [H.toDegLayeredABP_eval, hev])

/-- Concrete witness for the 1-indexed homogenization off-by-one bug: in degree `d = 2`,
retaining linear edges only for `1 <= i <= d - 1` drops the degree-2 step, evaluating `X_0 * X_1`
to `0 != X_0 * X_1` whenever `R` is nontrivial. -/
theorem thm41_part5_oneIndexed_truncation_witness (R : Type*) [CommRing R] [Nontrivial R] :
    let x0 : MvPolynomial (Fin 2) R := MvPolynomial.X (Fin.mk 0 (by decide))
    let x1 : MvPolynomial (Fin 2) R := MvPolynomial.X (Fin.mk 1 (by decide))
    MvPolynomial.homogeneousComponent 2 x0 = 0 /\ Ne (0 : MvPolynomial (Fin 2) R) (x0 * x1) := by
  intro x0 x1
  refine And.intro ?_ ?_
  . rw [MvPolynomial.homogeneousComponent_of_mem
      (MvPolynomial.isHomogeneous_X R (Fin.mk 0 (by decide)))]
    exact ite_eq_right (by decide)
  . intro h0
    have hev := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (1 : R))) h0
    simp [x0, x1] at hev

/-- Concrete witness for the constant sink-edge contraction requirement: a 4-vertex ABP
`0 --X_0--> 1 --X_1--> 2 --1--> 3` computes `X_0 * X_1` even though sink `3` has zero incoming
linear edges, and `homogenizeToHomogIMM` recovers `X_0 * X_1` exactly. -/
theorem thm41_part5_const_sink_edge_witness (R : Type*) [CommRing R] :
    let x0 : MvPolynomial (Fin 2) R := MvPolynomial.X (Fin.mk 0 (by decide))
    let x1 : MvPolynomial (Fin 2) R := MvPolynomial.X (Fin.mk 1 (by decide))
    let G : ABP R (Fin 2) 4 :=
      { size_ge_two := by decide
        src := Fin.mk 0 (by decide)
        snk := Fin.mk 3 (by decide)
        src_ne_snk := by decide
        edgeWeight := fun u v =>
          if u.val = 0 /\ v.val = 1 then AffineForm.var (Fin.mk 0 (by decide)) 1
          else if u.val = 1 /\ v.val = 2 then AffineForm.var (Fin.mk 1 (by decide)) 1
          else if u.val = 2 /\ v.val = 3 then AffineForm.const 1
          else AffineForm.zero
        acyclic := by
          intro u v huv
          have h1 : Not (u.val = 0 /\ v.val = 1) := by omega
          have h2 : Not (u.val = 1 /\ v.val = 2) := by omega
          have h3 : Not (u.val = 2 /\ v.val = 3) := by omega
          rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3] }
    (forall u : Fin 4, G.linAdjMatrix u G.snk = 0) /\
      (G.homogenizeToHomogIMM 2 (by decide)).eval = x0 * x1 := by
  intro x0 x1 G
  refine And.intro ?_ ?_
  . intro u
    by_cases hu : u.val = 2
    . simp [ABP.linAdjMatrix, G, hu, AffineForm.const]
    . simp [ABP.linAdjMatrix, G, hu, AffineForm.zero]
  . rw [G.homogenizeToHomogIMM_eval 2 (by decide)]
    have heval : G.eval = x0 * x1 := by
      have hv0 : G.evalVertex (Fin.mk 0 (by decide)) = 1 := by
        rw [G.evalVertex_recurrence, ite_eq_left rfl]
        have hz : Finset.sum Finset.univ (fun u : Fin 4 =>
            G.evalVertex u * G.adjMatrix u (Fin.mk 0 (by decide))) = 0 :=
          Finset.sum_eq_zero fun u _ => by
            rw [G.adjMatrix_strictlyUpper u (Fin.mk 0 (by decide)) (Nat.zero_le _), mul_zero]
        rw [hz, add_zero]
      have hstep : forall (k : Nat) (hk : k + 1 < 4),
          G.evalVertex (Fin.mk (k + 1) hk) =
            G.evalVertex (Fin.mk k (by omega)) *
              G.adjMatrix (Fin.mk k (by omega)) (Fin.mk (k + 1) hk) := by
        intro k hk
        rw [G.evalVertex_recurrence,
          ite_eq_right (fun h => by have := congrArg Fin.val h; dsimp [G] at this; omega),
          zero_add, Finset.sum_eq_single (Fin.mk k (by omega))]
        . intro u _ hu
          have huk : Ne u.val k := fun h => hu (Fin.ext h)
          have h1 : Not (u.val = 0 /\ k + 1 = 1) := by omega
          have h2 : Not (u.val = 1 /\ k + 1 = 2) := by omega
          have h3 : Not (u.val = 2 /\ k + 1 = 3) := by omega
          simp only [ABP.adjMatrix, Matrix.of_apply, G]
          rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, AffineForm.toPoly_zero, mul_zero]
        . intro h; exact False.elim (h (Finset.mem_univ _))
      have hv1 : G.evalVertex (Fin.mk 1 (by decide)) = x0 := by
        rw [hstep 0 (by decide), hv0, one_mul]; simp [ABP.adjMatrix, G, x0]
      have hv2 : G.evalVertex (Fin.mk 2 (by decide)) = x0 * x1 := by
        rw [hstep 1 (by decide), hv1]; simp [ABP.adjMatrix, G, x1]
      have hv3 : G.evalVertex (Fin.mk 3 (by decide)) = x0 * x1 := by
        rw [hstep 2 (by decide), hv2]; simp [ABP.adjMatrix, G]
      exact hv3
    rw [heval]
    exact MvPolynomial.homogeneousComponent_eq_self
      ((MvPolynomial.isHomogeneous_X R _).mul (MvPolynomial.isHomogeneous_X R _))

end Homogenization

/-! ## Section 6: Parallel-Lane Universality and Unconditional Theorem 4.1(1),(4),(5) -/

section UniversalityAndWeb

/-- Direct parallel-lane `RectIMM` computing any finite sum of monomials `sum_{i : Fin m} C (c i) * prod (vs i)`
using `L = max 2 (1 + max_i (vs i).length)` layers and width `m` on intermediate layers. -/
def parallelMonomialRectIMM {R : Type*} [CommRing R] {sigma : Type*} [DecidableEq sigma]
    {m : Nat} (c : Fin m -> R) (vs : Fin m -> List sigma) (L : Nat) (hL : 2 <= L) :
    RectIMM R sigma :=
  let w : Fin (L + 1) -> Nat := fun k =>
    if k.val = 0 then 1 else if k.val = L then 1 else m
  have hw_mid : forall (t : Fin (L + 1)), Ne t.val 0 -> Ne t.val L -> w t = m := by
    intro t h0 hL'
    dsimp only [w]
    rw [ite_eq_right h0, ite_eq_right hL']
  let laneFactor : Fin m -> Nat -> AffineForm R sigma := fun r k =>
    let base : AffineForm R sigma :=
      if hk : k < (vs r).length then AffineForm.var ((vs r).get (Fin.mk k hk)) 1
      else AffineForm.const 1
    if k = 0 then base.smul (c r) else base
  { len := L
    len_ge_one := by omega
    width := w
    width_zero := by simp [w]
    width_last := by
      have h0 : Ne L 0 := by omega
      simp [w, h0]
    factors := fun k => Matrix.of fun i j =>
      if hk0 : k.val = 0 then
        have hne : Ne (k.val + 1) L := by omega
        have hw : w k.succ = m := hw_mid k.succ (by dsimp; omega) hne
        laneFactor (Fin.mk j.val (Nat.lt_of_lt_of_eq j.isLt hw)) 0
      else if hkL : k.val + 1 = L then
        have hw : w k.castSucc = m := hw_mid k.castSucc hk0 (by dsimp; omega)
        laneFactor (Fin.mk i.val (Nat.lt_of_lt_of_eq i.isLt hw)) k.val
      else
        have hwi : w k.castSucc = m := hw_mid k.castSucc hk0 (by dsimp; omega)
        have hwj : w k.succ = m := hw_mid k.succ (by dsimp; omega) hkL
        if i.val = j.val then laneFactor (Fin.mk i.val (Nat.lt_of_lt_of_eq i.isLt hwi)) k.val
        else AffineForm.zero }

/-- `parallelMonomialRectIMM` computes `sum_{r : Fin m} C (c r) * prod ((vs r).map X)`. -/
theorem parallelMonomialRectIMM_eval {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    [DecidableEq sigma] {m : Nat} (c : Fin m -> R) (vs : Fin m -> List sigma)
    (L : Nat) (hL : 2 <= L) (hlen : forall i : Fin m, (vs i).length <= L) :
    (parallelMonomialRectIMM c vs L hL).eval =
      Finset.sum Finset.univ (fun r : Fin m =>
        MvPolynomial.C (c r) * ((vs r).map MvPolynomial.X).prod) := by
  let lanePoly : Fin m -> Nat -> MvPolynomial sigma R := fun r k =>
    let base : MvPolynomial sigma R :=
      if hk : k < (vs r).length then MvPolynomial.X ((vs r).get (Fin.mk k hk)) else 1
    if k = 0 then MvPolynomial.C (c r) * base else base
  have htake_step : forall (r : Fin m) (k : Nat),
      MvPolynomial.C (c r) * (((vs r).take k).map MvPolynomial.X).prod * lanePoly r k =
        if k = 0 then MvPolynomial.C (c r) * lanePoly r 0
        else MvPolynomial.C (c r) * (((vs r).take (k + 1)).map MvPolynomial.X).prod := by
    intro r k
    by_cases hk0 : k = 0
    . subst hk0; simp [lanePoly]
    . rw [ite_eq_right hk0]
      dsimp only [lanePoly]; rw [ite_eq_right hk0]
      by_cases hlt : k < (vs r).length
      . rw [dite_eq_left hlt, List.take_succ_eq_append_getElem hlt, List.map_append,
          List.prod_append, List.map_singleton, List.prod_singleton, mul_assoc]
        rfl
      . rw [dite_eq_right hlt, mul_one]
        have hge : (vs r).length <= k := Nat.le_of_not_lt hlt
        rw [List.take_of_length_le hge, List.take_of_length_le (by omega)]
  -- For `1 <= k < L`, `evalPrefix k r = C (c r) * prod ((vs r).take k)`.
  have hpref : forall (k : Nat) (hk1 : 1 <= k) (hkL : k < L)
      (j : Fin ((parallelMonomialRectIMM c vs L hL).width
        (Fin.mk k (Nat.lt_succ_of_le (Nat.le_of_lt hkL))))),
      have hwk : (parallelMonomialRectIMM c vs L hL).width
          (Fin.mk k (Nat.lt_succ_of_le (Nat.le_of_lt hkL))) = m := by
        have h0 : Ne k 0 := by omega
        have hne : Ne k L := by omega
        simp [parallelMonomialRectIMM, h0, hne]
      let r : Fin m := Fin.mk j.val (Nat.lt_of_lt_of_eq j.isLt hwk)
      (parallelMonomialRectIMM c vs L hL).evalPrefix k (Nat.le_of_lt hkL) j =
        MvPolynomial.C (c r) * (((vs r).take k).map MvPolynomial.X).prod := by
    intro k
    induction k with
    | zero => intro hk1; omega
    | succ k ih =>
      intro _ hkL j hwk r
      unfold RectIMM.evalPrefix
      by_cases hk0 : k = 0
      . subst hk0
        have hw0 : (parallelMonomialRectIMM c vs L hL).width (Fin.mk 0 (Nat.zero_lt_succ L)) = 1 :=
          (parallelMonomialRectIMM c vs L hL).width_zero
        rw [Finset.sum_eq_single (Fin.mk 0 (by rw [hw0]; exact Nat.zero_lt_one))]
        . have h01 : (parallelMonomialRectIMM c vs L hL).evalPrefix 0 (Nat.zero_le L)
              (Fin.mk 0 (by rw [hw0]; exact Nat.zero_lt_one)) = 1 := rfl
          rw [h01, one_mul]
          have hfac0 : (parallelMonomialRectIMM c vs L hL).factors (Fin.mk 0 (show 0 < L by omega))
              (Fin.mk 0 (Nat.lt_of_lt_of_eq Nat.zero_lt_one hw0.symm)) j =
              AffineForm.smul (c r) (if hk : 0 < (vs r).length then
                AffineForm.var ((vs r).get (Fin.mk 0 hk)) (1 : R) else AffineForm.const 1) := rfl
          rw [hfac0, AffineForm.toPoly_smul]
          by_cases hlt : 0 < (vs r).length
          . rw [dite_eq_left hlt, AffineForm.toPoly_var, map_one, one_mul]
            have ht1 : (vs r).take 1 = [(vs r).get (Fin.mk 0 hlt)] := by
              simpa using List.take_succ_eq_append_getElem hlt
            rw [ht1]; simp [r]
          . rw [dite_eq_right hlt, AffineForm.toPoly_const, map_one, mul_one]
            have hnil : vs r = [] := List.eq_nil_of_length_eq_zero (by omega)
            simp [hnil, r]
        . intro i _ hi; exfalso; exact hi (Fin.ext (by omega))
        . intro h; exact False.elim (h (Finset.mem_univ _))
      . have hk1 : 1 <= k := by omega
        have hwk' : (parallelMonomialRectIMM c vs L hL).width
            (Fin.mk k (show k < L + 1 by omega)) = m := by
          have hne : Ne k L := by omega
          simp [parallelMonomialRectIMM, hk0, hne]
        have hneL : Ne (k + 1) L := by omega
        let i0 : Fin ((parallelMonomialRectIMM c vs L hL).width
            (Fin.mk k (show k < L + 1 by omega))) :=
          Fin.mk r.val (by rw [hwk']; exact r.isLt)
        rw [Finset.sum_eq_single i0]
        . rw [ih hk1 (by omega) i0]
          have hr_eq : Fin.mk i0.val (Nat.lt_of_lt_of_eq i0.isLt hwk') = r := Fin.ext rfl
          have hij : i0.val = j.val := rfl
          have hfac_mid : (parallelMonomialRectIMM c vs L hL).factors
              (Fin.mk k (show k < L by omega)) i0 j =
              (if hk' : k < (vs r).length then
                AffineForm.var ((vs r).get (Fin.mk k hk')) (1 : R)
                else AffineForm.const 1) := by
            change (if hk0 : k = 0 then _
              else if hkL' : k + 1 = L then _
              else if i0.val = j.val then
                if k = 0 then _
                else if hk' : k < (vs (Fin.mk i0.val (Nat.lt_of_lt_of_eq i0.isLt hwk'))).length then
                  AffineForm.var ((vs _).get (Fin.mk k hk')) (1 : R)
                else AffineForm.const 1
              else AffineForm.zero) = _
            rw [dite_eq_right hk0, dite_eq_right hneL, ite_eq_left hij, ite_eq_right hk0, hr_eq]
          rw [hfac_mid]
          have hfac : (if hk' : k < (vs r).length then
              AffineForm.var ((vs r).get (Fin.mk k hk')) (1 : R)
              else AffineForm.const 1).toPoly = lanePoly r k := by
            dsimp only [lanePoly]; rw [ite_eq_right hk0]
            by_cases hlt : k < (vs r).length
            . rw [dite_eq_left hlt, dite_eq_left hlt, AffineForm.toPoly_var, map_one, one_mul]
            . rw [dite_eq_right hlt, dite_eq_right hlt, AffineForm.toPoly_const, map_one]
          rw [hfac]
          have hst := htake_step r k
          rw [ite_eq_right hk0] at hst
          exact hst
        . intro i _ hi
          have hne : Ne i.val j.val := fun hv => hi (Fin.ext hv)
          have hfac_zero :
              (parallelMonomialRectIMM c vs L hL).factors (Fin.mk k (show k < L by omega)) i j =
                AffineForm.zero := by
            change (if hk0 : k = 0 then _
              else if hkL' : k + 1 = L then _
              else if i.val = j.val then _
              else AffineForm.zero) = AffineForm.zero
            rw [dite_eq_right hk0, dite_eq_right hneL, ite_eq_right hne]
          rw [hfac_zero, AffineForm.toPoly_zero, mul_zero]
        . intro h; exact False.elim (h (Finset.mem_univ i0))
  -- Evaluate at `k = L = (L - 1) + 1`.
  have hLm : Exists fun p : Nat => L = p + 1 := Exists.intro (L - 1) (by omega)
  cases hLm with
  | intro p hp =>
    subst hp
    have hp1 : 1 <= p := by omega
    have hp0 : Ne p 0 := by omega
    have hwp : (parallelMonomialRectIMM c vs (p + 1) hL).width
        (Fin.mk p (Nat.lt_succ_of_le (Nat.le_succ p))) = m := by
      simp [parallelMonomialRectIMM, hp0]
    have hwl : (parallelMonomialRectIMM c vs (p + 1) hL).width
        (Fin.mk (p + 1) (Nat.lt_succ_self (p + 1))) = 1 :=
      (parallelMonomialRectIMM c vs (p + 1) hL).width_last
    change Finset.sum Finset.univ
        (fun i : Fin ((parallelMonomialRectIMM c vs (p + 1) hL).width
          (Fin.mk p (Nat.lt_succ_of_le (Nat.le_succ p)))) =>
        (parallelMonomialRectIMM c vs (p + 1) hL).evalPrefix p (Nat.le_succ p) i *
          ((parallelMonomialRectIMM c vs (p + 1) hL).factors (Fin.mk p (Nat.lt_succ_self p)) i
            (Fin.mk 0 (Nat.lt_of_lt_of_eq Nat.zero_lt_one hwl.symm))).toPoly) = _
    let e : Equiv (Fin ((parallelMonomialRectIMM c vs (p + 1) hL).width
        (Fin.mk p (Nat.lt_succ_of_le (Nat.le_succ p))))) (Fin m) := finCongr hwp
    refine Fintype.sum_equiv e _ _ fun i => ?_
    rw [hpref p hp1 (Nat.lt_succ_self p) i]
    have hr_eq : Fin.mk i.val (Nat.lt_of_lt_of_eq i.isLt hwp) = e i := Fin.ext rfl
    have hfac_last : (parallelMonomialRectIMM c vs (p + 1) hL).factors
        (Fin.mk p (Nat.lt_succ_self p)) i
        (Fin.mk 0 (Nat.lt_of_lt_of_eq Nat.zero_lt_one hwl.symm)) =
        (if hk' : p < (vs (e i)).length then
          AffineForm.var ((vs (e i)).get (Fin.mk p hk')) (1 : R)
          else AffineForm.const 1) := by
      change (if hk0 : p = 0 then _
        else if hkL' : p + 1 = p + 1 then
          if p = 0 then _
          else if hk' : p < (vs (Fin.mk i.val (Nat.lt_of_lt_of_eq i.isLt hwp))).length then
            AffineForm.var ((vs _).get (Fin.mk p hk')) (1 : R)
          else AffineForm.const 1
        else _) = _
      rw [dite_eq_right hp0, dite_eq_left rfl, ite_eq_right hp0, hr_eq]
    rw [hfac_last]
    have hfac : (if hk' : p < (vs (e i)).length then
        AffineForm.var ((vs (e i)).get (Fin.mk p hk')) (1 : R)
        else AffineForm.const 1).toPoly = lanePoly (e i) p := by
      dsimp only [lanePoly]; rw [ite_eq_right hp0]
      by_cases hlt : p < (vs (e i)).length
      . rw [dite_eq_left hlt, dite_eq_left hlt, AffineForm.toPoly_var, map_one, one_mul]
      . rw [dite_eq_right hlt, dite_eq_right hlt, AffineForm.toPoly_const, map_one]
    rw [hfac]
    change MvPolynomial.C (c (e i)) * (((vs (e i)).take p).map MvPolynomial.X).prod *
        lanePoly (e i) p = _
    have hst := htake_step (e i) p
    rw [ite_eq_right hp0] at hst
    rw [hst, List.take_of_length_le (hlen (e i))]

/-- Universality: every multivariate polynomial `P : MvPolynomial sigma R` admits a `RectIMM`. -/
theorem exists_hasRectIMM {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    (P : MvPolynomial sigma R) :
    Exists fun n : Nat => HasRectIMM R P n := by
  classical
  let S := P.support
  let m := S.card
  let e : Equiv (Fin m) { d : Finsupp sigma Nat // Membership.mem S d } :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let c : Fin m -> R := fun r => P.coeff (e r).val
  let vs : Fin m -> List sigma := fun r =>
    (e r).val.support.toList.flatMap (fun s => List.replicate ((e r).val s) s)
  let L : Nat := 2 + Finset.sum Finset.univ (fun r : Fin m => (vs r).length)
  have hlen : forall r : Fin m, (vs r).length <= L := fun r => by
    have hle : (vs r).length <= Finset.sum Finset.univ (fun j : Fin m => (vs j).length) :=
      Finset.single_le_sum (f := fun j : Fin m => (vs j).length)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
    omega
  let M := parallelMonomialRectIMM c vs L (by omega)
  refine Exists.intro M.size (Exists.intro M (And.intro rfl ?_))
  rw [parallelMonomialRectIMM_eval c vs L (by omega) hlen]
  have hmon : forall r : Fin m,
      MvPolynomial.C (c r) * ((vs r).map MvPolynomial.X).prod =
        MvPolynomial.monomial (e r).val (P.coeff (e r).val) := by
    intro r
    rw [MvPolynomial.monomial_eq, Finsupp.prod]
    congr 1
    dsimp only [vs]
    have hflat : forall (l : List sigma),
        ((l.flatMap (fun s => List.replicate ((e r).val s) s)).map MvPolynomial.X).prod =
        (l.map (fun s => (MvPolynomial.X s : MvPolynomial sigma R) ^ (e r).val s)).prod := by
      intro l
      induction l with
      | nil => simp
      | cons s tl ih =>
        simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_cons,
          List.prod_cons, ih]
        congr 1
        simp
    rw [hflat, Finset.prod_eq_multiset_prod, <- Finset.coe_toList, Multiset.map_coe,
      Multiset.prod_coe]
  calc Finset.sum Finset.univ (fun r : Fin m =>
          MvPolynomial.C (c r) * ((vs r).map MvPolynomial.X).prod)
      = Finset.sum Finset.univ (fun r : Fin m =>
          MvPolynomial.monomial (e r).val (P.coeff (e r).val)) :=
        Finset.sum_congr rfl fun r _ => hmon r
    _ = Finset.sum S (fun d => MvPolynomial.monomial d (P.coeff d)) := by
        rw [<- Finset.sum_attach S]
        exact e.sum_comp (fun x : { d : Finsupp sigma Nat // Membership.mem S d } =>
          MvPolynomial.monomial x.val (P.coeff x.val))
    _ = P := (MvPolynomial.as_sum P).symm

/-- Universality for `LayeredABP`. -/
theorem exists_hasLayeredABP {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    (P : MvPolynomial sigma R) :
    Exists fun n : Nat => HasLayeredABP R P n := by
  cases exists_hasRectIMM P with
  | intro n h => exact Exists.intro (n + 1) (hasLayeredABP_succ_iff_hasRectIMM.mpr h)

/-- Universality for `ABP`. -/
theorem exists_hasABP {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    (P : MvPolynomial sigma R) :
    Exists fun n : Nat => HasABP R P n := by
  cases exists_hasLayeredABP P with
  | intro n h =>
    cases h with
    | intro G hG => exact Exists.intro n (Exists.intro G.toABP hG)

/-- Universality for `AffineDetRep` of size `>= 1`. -/
theorem exists_hasDetRep {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    (P : MvPolynomial sigma R) :
    Exists fun n : Nat => 1 <= n /\ HasDetRep R P n := by
  cases exists_hasLayeredABP P with
  | intro n h => exact Exists.intro (n - 1) (prop31_hasDetRep_of_hasLayeredABP h)

/-- Universality for `HasRegularDetRep` whenever `P(0) = 0`. -/
theorem exists_hasRegularDetRep {F : Type*} [Field F] {sigma : Type*} [Fintype sigma]
    {P : MvPolynomial sigma F} (hzero : MvPolynomial.eval (fun _ : sigma => (0 : F)) P = 0) :
    Exists fun n : Nat => HasRegularDetRep F P n := by
  cases exists_hasLayeredABP P with
  | intro n h => exact Exists.intro (n - 1) (prop31_hasRegularDetRep_of_hasLayeredABP h hzero)

/-- Universality for `DegLayeredABP` (`1 <= d`). -/
theorem exists_hasDegLayeredABP {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {d : Nat} (hd : 1 <= d) {P : MvPolynomial sigma R} (hP : P.IsHomogeneous d) :
    Exists fun n : Nat => HasDegLayeredABP R d P n := by
  cases exists_hasABP P with
  | intro n h => exact Exists.intro (2 + (d - 1) * n) (thm41_part5_constructive hd hP h).1

/-- Universality for `HomogIMM` (`1 <= d`). -/
theorem exists_hasHomogIMM {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {d : Nat} (hd : 1 <= d) {P : MvPolynomial sigma R} (hP : P.IsHomogeneous d) :
    Exists fun n : Nat => HasHomogIMM R d P n := by
  cases exists_hasDegLayeredABP hd hP with
  | intro n h =>
    cases h with
    | intro G hG =>
      exact Exists.intro (n - 1)
        (Exists.intro G.toHomogIMM (And.intro G.toHomogIMM_size (by rw [G.toHomogIMM_eval, hG])))

/-- Theorem 4.1(1a) / Proposition 3.1: `dc(P) <= labpc(P) - 1` unconditionally. -/
theorem thm41_part1_dc_le_labpc_sub_one {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    (P : MvPolynomial sigma R) :
    dc R P <= labpc R P - 1 :=
  Nat.sInf_le (prop31_hasDetRep_of_hasLayeredABP (Nat.sInf_mem (exists_hasLayeredABP P)))

/-- Theorem 4.1(1b) / Proposition 3.1: if `P(0) = 0`, then `rdc(P) <= labpc(P) - 1`. -/
theorem thm41_part1_rdc_le_labpc_sub_one {F : Type*} [Field F] {sigma : Type*} [Fintype sigma]
    {P : MvPolynomial sigma F} (hzero : MvPolynomial.eval (fun _ : sigma => (0 : F)) P = 0) :
    rdc F P <= labpc F P - 1 :=
  Nat.sInf_le (prop31_hasRegularDetRep_of_hasLayeredABP (Nat.sInf_mem (exists_hasLayeredABP P)) hzero)

/-- Theorem 4.1(3a): `dc(P) <= rdc(P)` whenever `P(0) = 0`. -/
theorem thm41_part3_dc_le_rdc {F : Type*} [Field F] {sigma : Type*} [Fintype sigma]
    {P : MvPolynomial sigma F} (hzero : MvPolynomial.eval (fun _ : sigma => (0 : F)) P = 0) :
    dc F P <= rdc F P :=
  dc_le_rdc_of_exists (exists_hasRegularDetRep hzero)

/-- Theorem 4.1(4a): `labpc(P) = immc(P) + 1` unconditionally. -/
theorem thm41_part4_labpc_eq_immc_add_one {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    (P : MvPolynomial sigma R) :
    labpc R P = immc R P + 1 := by
  apply le_antisymm
  . exact Nat.sInf_le (hasLayeredABP_succ_iff_hasRectIMM.mpr (Nat.sInf_mem (exists_hasRectIMM P)))
  . cases Nat.sInf_mem (exists_hasLayeredABP P) with
    | intro G hG =>
      have hge2 : 2 <= labpc R P := G.size_ge_two
      have hsucc : HasLayeredABP R P ((labpc R P - 1) + 1) := by
        have heq : (labpc R P - 1) + 1 = labpc R P := by omega
        rw [heq]; exact Exists.intro G hG
      have hle : immc R P <= labpc R P - 1 :=
        Nat.sInf_le (hasLayeredABP_succ_iff_hasRectIMM.mp hsucc)
      omega

/-- Theorem 4.1(4b): `dlabpc(d, P) = himmc(d, P) + 1` for degree-`d` homogeneous `P` (`1 <= d`). -/
theorem thm41_part4_dlabpc_eq_himmc_add_one {R : Type*} [CommRing R] {sigma : Type*}
    [Fintype sigma] {d : Nat} (hd : 1 <= d) {P : MvPolynomial sigma R} (hP : P.IsHomogeneous d) :
    dlabpc R d P = himmc R d P + 1 := by
  apply le_antisymm
  . exact Nat.sInf_le
      (hasDegLayeredABP_succ_iff_hasHomogIMM.mpr (Nat.sInf_mem (exists_hasHomogIMM hd hP)))
  . cases Nat.sInf_mem (exists_hasDegLayeredABP hd hP) with
    | intro G hG =>
      have hge2 : 2 <= dlabpc R d P := G.size_ge_two
      have hsucc : HasDegLayeredABP R d P ((dlabpc R d P - 1) + 1) := by
        have heq : (dlabpc R d P - 1) + 1 = dlabpc R d P := by omega
        rw [heq]; exact Exists.intro G hG
      have hle : himmc R d P <= dlabpc R d P - 1 :=
        Nat.sInf_le (hasDegLayeredABP_succ_iff_hasHomogIMM.mp hsucc)
      omega

/-- Theorem 4.1(5a): `abpc(P) <= labpc(P)` unconditionally. -/
theorem thm41_part5_abpc_le_labpc {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    (P : MvPolynomial sigma R) :
    abpc R P <= labpc R P := by
  cases Nat.sInf_mem (exists_hasLayeredABP P) with
  | intro G hG => exact Nat.sInf_le (Exists.intro G.toABP hG)

/-- Theorem 4.1(5b): `labpc(P) <= dlabpc(d, P)` for degree-`d` homogeneous `P` (`1 <= d`). -/
theorem thm41_part5_labpc_le_dlabpc {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {d : Nat} (hd : 1 <= d) {P : MvPolynomial sigma R} (hP : P.IsHomogeneous d) :
    labpc R P <= dlabpc R d P := by
  cases Nat.sInf_mem (exists_hasDegLayeredABP hd hP) with
  | intro G hG => exact Nat.sInf_le (Exists.intro G.toLayeredABP hG)

/-- Theorem 4.1(5c): `dlabpc(d, P) <= (d + 1) * abpc(P)` for degree-`d` homogeneous `P` (`1 <= d`). -/
theorem thm41_part5_dlabpc_le_mul_abpc {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {d : Nat} (hd : 1 <= d) {P : MvPolynomial sigma R} (hP : P.IsHomogeneous d) :
    dlabpc R d P <= (d + 1) * abpc R P := by
  have hc := thm41_part5_constructive hd hP (Nat.sInf_mem (exists_hasABP P))
  exact le_trans (Nat.sInf_le hc.1) hc.2

end UniversalityAndWeb


end PNP.IkenmeyerL16DetComplexityCore
