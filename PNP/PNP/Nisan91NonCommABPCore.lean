/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Non-Commutative Polynomials, Layered ABPs, Nisan Matrices, and Formula Compilation

This module lays the algebraic and computational foundations for Noam Nisan's *STOC 1991*
theory of non-commutative algebraic computation (*Lower bounds for non-commutative computation*,
pp. 410–418):

1. **Non-Commutative Polynomial Ring `NCPoly F n` (`Section 1`):**
   - Represents the free associative `F`-algebra `F⟨x₀, …, x_{n-1}⟩` as
     `MonoidAlgebra F (FreeMonoid (Fin n))` (finitely supported functions `List (Fin n) →₀ F`
     with word-concatenation multiplication `u ++ v`).
   - Provides coefficient extraction (`ncCoeff`), monomials (`ncMonomial`), variables (`ncVar`),
     scalars (`ncConst`), exact word-convolution multiplication (`ncCoeff_mul`), homogeneity
     (`IsHomogNCPoly`, `homogPart`), and the abelianization algebra homomorphism
     `ncToMvPoly : NCPoly F n →ₐ[F] MvPolynomial (Fin n) F`.

2. **Nisan's `k`-th Coefficient / Partial-Derivative Matrix (`Section 2`):**
   - Defines `nisanMat f d k : Matrix (Fin k → Fin n) (Fin (d - k) → Fin n) F` with entry
     `nisanMat f d k u v = ncCoeff (List.ofFn u ++ List.ofFn v) f`, together with its linearity
     properties.

3. **Layered Non-Commutative Algebraic Branching Programs (`Section 3`):**
   - Formalizes `NCABP F n d` with layer widths `width : Fin (d + 1) → Nat`, initial and final
     endpoint vectors `init` / `final`, and edge matrices `edge k hk i` for each layer `k < d`
     and variable `i : Fin n`.
   - Defines prefix and segment matrix products (`evalPrefix`, `evalSeg`), prefix/suffix state
     vectors (`prefixVec`, `suffixVec`), and the computed homogeneous degree-`d` polynomial
     `NCABP.evalPoly`.
   - Proves the exact prefix-suffix matrix factorization `nisanMat_evalPoly_eq_mul` at every
     layer `k ≤ d`, and endpoint normalization `NCABP.compressEndpoints` showing that any
     degree `d ≥ 1` `NCABP` normalizes to a single unit-weighted source (`width 0 = 1`) and
     single unit-weighted sink (`width d = 1`) without altering internal layer widths.

4. **Non-Commutative Algebraic Formulas & Formula-to-ABP Compilation (`Section 4`):**
   - Formalizes binary non-commutative algebraic formulas `NCFormula F n` (`const`, `var`,
     `add`, `mul`) with node count `NCFormula.size` and non-commutative evaluation
     `NCFormula.eval`.
   - Compiles every `NCFormula F n` via an ε-free weighted finite automaton (`NCWFA F n`,
     using Schützenberger's Cauchy-product block-matrix construction) into a layered
     `NCABP F n d` computing `homogPart d φ.eval` with total size `≤ (d + 1) * (φ.size + 1)`
     (and `≤ (d + 1) * φ.size` whenever `φ.eval` is a homogeneous degree-`d` polynomial).
-/

namespace PNP.Nisan91NonCommABPCore

open scoped BigOperators
open Matrix

/-! ## Section 1: Non-Commutative Polynomial Ring `NCPoly F n` -/

/-- The free associative `F`-algebra `F⟨x₀, …, x_{n-1}⟩` on `n` non-commuting variables,
represented as `MonoidAlgebra F (FreeMonoid (Fin n))`. -/
abbrev NCPoly (F : Type*) [Semiring F] (n : Nat) : Type _ :=
  MonoidAlgebra F (FreeMonoid (Fin n))

/-- Coefficient of word `w : List (Fin n)` in a non-commutative polynomial `f : NCPoly F n`. -/
def ncCoeff {F : Type*} [Semiring F] {n : Nat} (w : List (Fin n)) (f : NCPoly F n) : F :=
  f.coeff (FreeMonoid.ofList w)

/-- Single non-commutative monomial `c · w`. -/
noncomputable def ncMonomial {F : Type*} [Semiring F] {n : Nat}
    (w : List (Fin n)) (c : F) : NCPoly F n :=
  MonoidAlgebra.single (FreeMonoid.ofList w) c

/-- The `i`-th non-commuting variable `x_i`. -/
noncomputable def ncVar (F : Type*) [Semiring F] {n : Nat} (i : Fin n) : NCPoly F n :=
  ncMonomial [i] 1

/-- Scalar constant polynomial `c · 1`. -/
noncomputable def ncConst {F : Type*} [Semiring F] {n : Nat} (c : F) : NCPoly F n :=
  ncMonomial [] c

/-- Extensionality for `NCPoly`: equality of all word coefficients implies equality. -/
theorem ncCoeff_ext {F : Type*} [Semiring F] {n : Nat} {f g : NCPoly F n}
    (h : ∀ w : List (Fin n), ncCoeff w f = ncCoeff w g) : f = g := by
  ext m
  exact h (FreeMonoid.toList m)

/-- Word coefficient of `0` is `0`. -/
@[simp] theorem ncCoeff_zero {F : Type*} [Semiring F] {n : Nat} (w : List (Fin n)) :
    ncCoeff w (0 : NCPoly F n) = 0 := by
  simp [ncCoeff]

/-- Word coefficient of a sum is the sum of coefficients. -/
@[simp] theorem ncCoeff_add {F : Type*} [Semiring F] {n : Nat}
    (w : List (Fin n)) (f g : NCPoly F n) :
    ncCoeff w (f + g) = ncCoeff w f + ncCoeff w g := by
  simp [ncCoeff]

/-- Word coefficient of a difference is the difference of coefficients. -/
@[simp] theorem ncCoeff_sub {F : Type*} [Ring F] {n : Nat}
    (w : List (Fin n)) (f g : NCPoly F n) :
    ncCoeff w (f - g) = ncCoeff w f - ncCoeff w g := by
  simp [ncCoeff]

/-- Word coefficient of a negation is the negated coefficient. -/
@[simp] theorem ncCoeff_neg {F : Type*} [Ring F] {n : Nat}
    (w : List (Fin n)) (f : NCPoly F n) :
    ncCoeff w (-f) = -ncCoeff w f := by
  simp [ncCoeff]

/-- Word coefficient of a scalar multiple. -/
@[simp] theorem ncCoeff_smul {F : Type*} [Semiring F] {n : Nat}
    (w : List (Fin n)) (c : F) (f : NCPoly F n) :
    ncCoeff w (c • f) = c * ncCoeff w f := by
  simp [ncCoeff]

/-- Word coefficient of a single monomial `ncMonomial u c`. -/
@[simp] theorem ncCoeff_ncMonomial {F : Type*} [Semiring F] {n : Nat}
    (w u : List (Fin n)) (c : F) :
    ncCoeff w (ncMonomial u c) = if u = w then c else 0 := by
  simp only [ncCoeff, ncMonomial, MonoidAlgebra.coeff_single]
  by_cases h : u = w
  · subst h; simp
  · have h' : FreeMonoid.ofList u ≠ FreeMonoid.ofList w := by
      intro heq
      exact h (FreeMonoid.ofList.injective heq)
    simp [h, h']

/-- Word coefficient of a finite sum of `NCPoly`s. -/
theorem ncCoeff_sum {F : Type*} [Semiring F] {n : Nat} {ι : Type*}
    (s : Finset ι) (g : ι → NCPoly F n) (w : List (Fin n)) :
    ncCoeff w (∑ i ∈ s, g i) = ∑ i ∈ s, ncCoeff w (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ncCoeff_add, ih]

/-- Word coefficient of `ncConst c`. -/
@[simp] theorem ncCoeff_ncConst {F : Type*} [Semiring F] {n : Nat}
    (w : List (Fin n)) (c : F) :
    ncCoeff w (ncConst c) = if w = [] then c else 0 := by
  rw [ncConst, ncCoeff_ncMonomial]
  by_cases h : w = [] <;> simp [h, eq_comm]

/-- Word coefficient of `ncVar F i`. -/
@[simp] theorem ncCoeff_ncVar {F : Type*} [Semiring F] {n : Nat}
    (w : List (Fin n)) (i : Fin n) :
    ncCoeff w (ncVar F i) = if w = [i] then 1 else 0 := by
  rw [ncVar, ncCoeff_ncMonomial]
  by_cases h : w = [i] <;> simp [h, eq_comm]

/-- Multiplying two single monomials concatenates their words and multiplies coefficients. -/
theorem ncMonomial_mul_ncMonomial {F : Type*} [Semiring F] {n : Nat}
    (u v : List (Fin n)) (a b : F) :
    ncMonomial u a * ncMonomial v b = ncMonomial (u ++ v) (a * b) := by
  simp only [ncMonomial, MonoidAlgebra.single_mul_single]
  rfl

/-- Exact prefix-suffix convolution formula for the word coefficient of a product `f * g`. -/
theorem ncCoeff_mul {F : Type*} [Semiring F] {n : Nat}
    (w : List (Fin n)) (f g : NCPoly F n) :
    ncCoeff w (f * g) =
      ∑ k : Fin (w.length + 1), ncCoeff (w.take k.val) f * ncCoeff (w.drop k.val) g := by
  classical
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ ih1 ih2 =>
      rw [add_mul, ncCoeff_add, ih1, ih2, ← Finset.sum_add_distrib]
      congr 1; funext k
      rw [ncCoeff_add, add_mul]
  | single u a =>
      induction g using MonoidAlgebra.induction_linear with
      | zero => simp
      | add g₁ g₂ ih1 ih2 =>
          rw [mul_add, ncCoeff_add, ih1, ih2, ← Finset.sum_add_distrib]
          congr 1; funext k
          rw [ncCoeff_add, mul_add]
      | single v b =>
          change ncCoeff w (ncMonomial (FreeMonoid.toList u) a *
              ncMonomial (FreeMonoid.toList v) b) =
            ∑ k : Fin (w.length + 1),
              ncCoeff (w.take k.val) (ncMonomial (FreeMonoid.toList u) a) *
              ncCoeff (w.drop k.val) (ncMonomial (FreeMonoid.toList v) b)
          set ul := FreeMonoid.toList u
          set vl := FreeMonoid.toList v
          rw [ncMonomial_mul_ncMonomial, ncCoeff_ncMonomial]
          by_cases huv : ul ++ vl = w
          · simp only [huv, ↓reduceIte]
            have hlen : ul.length < w.length + 1 := by
              have := congrArg List.length huv
              simp only [List.length_append] at this
              omega
            rw [Finset.sum_eq_single ⟨ul.length, hlen⟩]
            · have ht : w.take ul.length = ul := by
                rw [← huv, List.take_left]
              have hd : w.drop ul.length = vl := by
                rw [← huv, List.drop_left]
              simp [ht, hd]
            · intro k _ hk
              simp only [ncCoeff_ncMonomial]
              by_cases htk : ul = w.take k.val
              · have hkeq : k.val = ul.length := by
                  have := congrArg List.length htk
                  rw [List.length_take] at this
                  omega
                exact absurd (Fin.ext hkeq) hk
              · simp [htk]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          · simp only [huv, ↓reduceIte]
            symm
            apply Finset.sum_eq_zero
            intro k _
            simp only [ncCoeff_ncMonomial]
            by_cases htk : ul = w.take k.val
            · by_cases hdk : vl = w.drop k.val
              · exfalso; apply huv
                rw [htk, hdk, List.take_append_drop]
              · simp [hdk]
            · simp [htk]

/-- A non-commutative polynomial `f` is homogeneous of degree `d` if every word with nonzero
coefficient has length `d`. -/
def IsHomogNCPoly {F : Type*} [Semiring F] {n : Nat} (d : Nat) (f : NCPoly F n) : Prop :=
  ∀ w : List (Fin n), ncCoeff w f ≠ 0 → w.length = d

/-- The homogeneous degree-`d` component of a non-commutative polynomial `f`. -/
noncomputable def homogPart {F : Type*} [Semiring F] {n : Nat}
    (d : Nat) (f : NCPoly F n) : NCPoly F n :=
  MonoidAlgebra.ofCoeff (f.coeff.filter (fun m => (FreeMonoid.toList m).length = d))

/-- Word coefficient of `homogPart d f`. -/
@[simp] theorem ncCoeff_homogPart {F : Type*} [Semiring F] {n : Nat}
    (d : Nat) (f : NCPoly F n) (w : List (Fin n)) :
    ncCoeff w (homogPart d f) = if w.length = d then ncCoeff w f else 0 := by
  by_cases h : w.length = d <;> simp [ncCoeff, homogPart, h]

/-- `homogPart d f` is homogeneous of degree `d`. -/
theorem homogPart_isHomog {F : Type*} [Semiring F] {n : Nat}
    (d : Nat) (f : NCPoly F n) : IsHomogNCPoly d (homogPart d f) := by
  intro w hw
  rw [ncCoeff_homogPart] at hw
  by_contra hne
  simp [hne] at hw

/-- If `f` is already homogeneous of degree `d`, then `homogPart d f = f`. -/
theorem homogPart_eq_self_of_isHomog {F : Type*} [Semiring F] {n : Nat}
    {d : Nat} {f : NCPoly F n} (hf : IsHomogNCPoly d f) : homogPart d f = f := by
  apply ncCoeff_ext
  intro w
  rw [ncCoeff_homogPart]
  split_ifs with hlen
  · rfl
  · symm
    by_contra hne
    exact hlen (hf w hne)

/-- Two homogeneous degree-`d` non-commutative polynomials are equal iff they agree on all
length-`d` words `List.ofFn w`. -/
theorem eq_of_isHomog_of_ncCoeff_ofFn {F : Type*} [Semiring F] {n d : Nat}
    {f g : NCPoly F n} (hf : IsHomogNCPoly d f) (hg : IsHomogNCPoly d g)
    (h : ∀ w : Fin d → Fin n, ncCoeff (List.ofFn w) f = ncCoeff (List.ofFn w) g) :
    f = g := by
  apply ncCoeff_ext
  intro w
  by_cases hlen : w.length = d
  · subst hlen
    have hw : w = List.ofFn (fun i : Fin w.length => w[i]) := by
      simp
    rw [hw]
    exact h _
  · have hfz : ncCoeff w f = 0 := by
      by_contra hne; exact hlen (hf w hne)
    have hgz : ncCoeff w g = 0 := by
      by_contra hne; exact hlen (hg w hne)
    rw [hfz, hgz]

/-- Zero is homogeneous of every degree `d`. -/
theorem isHomogNCPoly_zero {F : Type*} [Semiring F] {n : Nat} (d : Nat) :
    IsHomogNCPoly d (0 : NCPoly F n) := by
  intro w hw; simp at hw

/-- Sum of two homogeneous degree-`d` polynomials is homogeneous of degree `d`. -/
theorem isHomogNCPoly_add {F : Type*} [Semiring F] {n d : Nat} {f g : NCPoly F n}
    (hf : IsHomogNCPoly d f) (hg : IsHomogNCPoly d g) : IsHomogNCPoly d (f + g) := by
  intro w hw
  rw [ncCoeff_add] at hw
  by_contra hne
  have h1 : ncCoeff w f = 0 := by by_contra h; exact hne (hf w h)
  have h2 : ncCoeff w g = 0 := by by_contra h; exact hne (hg w h)
  rw [h1, h2, add_zero] at hw
  exact hw rfl

/-- Finite sum of homogeneous degree-`d` polynomials is homogeneous of degree `d`. -/
theorem isHomogNCPoly_sum {F : Type*} [Semiring F] {n d : Nat} {ι : Type*}
    (s : Finset ι) (g : ι → NCPoly F n) (hg : ∀ i ∈ s, IsHomogNCPoly d (g i)) :
    IsHomogNCPoly d (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isHomogNCPoly_zero d
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact isHomogNCPoly_add (hg a (Finset.mem_insert_self a s))
        (ih (fun i hi => hg i (Finset.mem_insert_of_mem hi)))

/-- Single monomial `ncMonomial w c` is homogeneous of degree `w.length`. -/
theorem isHomogNCPoly_ncMonomial {F : Type*} [Semiring F] {n : Nat}
    (w : List (Fin n)) (c : F) : IsHomogNCPoly w.length (ncMonomial w c) := by
  intro u hu
  rw [ncCoeff_ncMonomial] at hu
  split_ifs at hu with h
  · rw [← h]
  · exact absurd rfl hu

/-- Abelianization `F`-algebra homomorphism from `NCPoly F n` to `MvPolynomial (Fin n) F`,
sending each non-commuting variable `x_i` to `MvPolynomial.X i`. -/
noncomputable def ncToMvPoly {F : Type*} [CommSemiring F] {n : Nat} :
    NCPoly F n →ₐ[F] MvPolynomial (Fin n) F :=
  MonoidAlgebra.lift F (MvPolynomial (Fin n) F) (FreeMonoid (Fin n))
    (FreeMonoid.lift (MvPolynomial.X (R := F)))

/-- `ncToMvPoly` sends a monomial `ncMonomial w c` to `C c * ∏_{i ∈ w} X i`. -/
theorem ncToMvPoly_ncMonomial {F : Type*} [CommSemiring F] {n : Nat}
    (w : List (Fin n)) (c : F) :
    ncToMvPoly (ncMonomial w c) = MvPolynomial.C c * (w.map (MvPolynomial.X (R := F))).prod := by
  simp only [ncToMvPoly, ncMonomial, MonoidAlgebra.lift_single, Algebra.smul_def,
    MvPolynomial.algebraMap_eq]
  congr 1
  induction w with
  | nil => rfl
  | cons a t ih =>
      have hof : FreeMonoid.ofList (a :: t) = FreeMonoid.of a * FreeMonoid.ofList t := rfl
      rw [hof, map_mul, FreeMonoid.lift_eval_of, ih]
      simp

/-- `ncToMvPoly` sends `ncVar F i` to `MvPolynomial.X i`. -/
@[simp] theorem ncToMvPoly_ncVar {F : Type*} [CommSemiring F] {n : Nat} (i : Fin n) :
    ncToMvPoly (ncVar F i) = MvPolynomial.X i := by
  rw [ncVar, ncToMvPoly_ncMonomial]
  simp

/-- `ncToMvPoly` sends `ncConst c` to `MvPolynomial.C c`. -/
@[simp] theorem ncToMvPoly_ncConst {F : Type*} [CommSemiring F] {n : Nat} (c : F) :
    ncToMvPoly (n := n) (ncConst c) = MvPolynomial.C c := by
  rw [ncConst, ncToMvPoly_ncMonomial]
  simp

/-! ## Section 2: Nisan's `k`-th Coefficient Matrix `nisanMat` -/

/-- **Nisan's `k`-th coefficient / partial-derivative matrix (`nisanMat`):**
For `f : NCPoly F n`, degree `d`, and cut `k`, `nisanMat f d k` is the `n^k × n^{d-k}` matrix
indexed by length-`k` prefixes `u : Fin k → Fin n` and length-`(d - k)` suffixes
`v : Fin (d - k) → Fin n`, with entry `ncCoeff (List.ofFn u ++ List.ofFn v) f`. -/
def nisanMat {F : Type*} [Semiring F] {n : Nat}
    (f : NCPoly F n) (d k : Nat) :
    Matrix (Fin k → Fin n) (Fin (d - k) → Fin n) F :=
  fun u v => ncCoeff (List.ofFn u ++ List.ofFn v) f

/-- `nisanMat` of `0` is the zero matrix. -/
@[simp] theorem nisanMat_zero {F : Type*} [Semiring F] {n : Nat} (d k : Nat) :
    nisanMat (0 : NCPoly F n) d k = 0 := by
  ext u v; simp [nisanMat]

/-- `nisanMat` is additive in the polynomial. -/
theorem nisanMat_add {F : Type*} [Semiring F] {n : Nat}
    (f g : NCPoly F n) (d k : Nat) :
    nisanMat (f + g) d k = nisanMat f d k + nisanMat g d k := by
  ext u v; simp [nisanMat]

/-- `nisanMat` respects scalar multiplication. -/
theorem nisanMat_smul {F : Type*} [Semiring F] {n : Nat}
    (c : F) (f : NCPoly F n) (d k : Nat) :
    nisanMat (c • f) d k = c • nisanMat f d k := by
  ext u v; simp [nisanMat]

/-! ## Section 3: Layered Non-Commutative Algebraic Branching Programs (`NCABP`) -/

/-- **Layered Non-Commutative Algebraic Branching Program (`NCABP F n d`):**
A layered directed acyclic branching program of homogeneous degree `d` over `n` non-commuting
variables with coefficients in `F`. Layer `k : Fin (d + 1)` has `width k` vertices; `init` and
`final` assign weights to layers `0` and `d`; and for each layer transition `k < d` and
variable `i : Fin n`, `edge k hk i` is the `width k × width (k + 1)` matrix of edge weights
labeled by `x_i`. -/
structure NCABP (F : Type*) (n d : Nat) where
  width : Fin (d + 1) → Nat
  init : Fin (width ⟨0, Nat.zero_lt_succ d⟩) → F
  final : Fin (width ⟨d, Nat.lt_succ_self d⟩) → F
  edge : (k : Nat) → (hk : k < d) → Fin n →
    Matrix (Fin (width ⟨k, Nat.lt_succ_of_lt hk⟩)) (Fin (width ⟨k + 1, Nat.succ_lt_succ hk⟩)) F

/-- Total vertex count `∑_{k = 0}^d width k` of a layered `NCABP`. -/
def NCABP.totalSize {F : Type*} {n d : Nat} (B : NCABP F n d) : Nat :=
  ∑ k : Fin (d + 1), B.width k

/-- Product of edge matrices from layer `0` to layer `k` along word `w : Fin k → Fin n`. -/
def NCABP.evalPrefix {F : Type*} [Semiring F] {n d : Nat} (B : NCABP F n d) :
    (k : Nat) → (hk : k ≤ d) → (Fin k → Fin n) →
    Matrix (Fin (B.width ⟨0, Nat.zero_lt_succ d⟩)) (Fin (B.width ⟨k, Nat.lt_succ_of_le hk⟩)) F
  | 0, _, _ => 1
  | k + 1, hk, w =>
      B.evalPrefix k (Nat.le_of_succ_le hk) (fun j => w j.castSucc) *
        B.edge k hk (w ⟨k, Nat.lt_succ_self k⟩)

/-- Product of edge matrices from layer `k` to layer `k + m` along word `w : Fin m → Fin n`. -/
def NCABP.evalSeg {F : Type*} [Semiring F] {n d : Nat} (B : NCABP F n d)
    (k : Nat) : (m : Nat) → (hkm : k + m ≤ d) → (Fin m → Fin n) →
    Matrix (Fin (B.width ⟨k, by omega⟩)) (Fin (B.width ⟨k + m, by omega⟩)) F
  | 0, _, _ => 1
  | m + 1, hkm, w =>
      B.evalSeg k m (by omega) (fun j => w j.castSucc) *
        B.edge (k + m) hkm (w ⟨m, Nat.lt_succ_self m⟩)

/-- Concatenation of two fixed-length `Fin`-indexed words into a `Fin (k + m)`-indexed word. -/
def finWordAppend {n k m : Nat} (u : Fin k → Fin n) (v : Fin m → Fin n) : Fin (k + m) → Fin n :=
  fun i => if h : i.val < k then u ⟨i.val, h⟩ else v ⟨i.val - k, by omega⟩

/-- `List.ofFn` turns `finWordAppend u v` into `List.ofFn u ++ List.ofFn v`. -/
theorem list_ofFn_finWordAppend {n k m : Nat} (u : Fin k → Fin n) (v : Fin m → Fin n) :
    List.ofFn (finWordAppend u v) = List.ofFn u ++ List.ofFn v := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_ofFn, finWordAppend, List.getElem_append, List.length_ofFn]

/-- `evalPrefix` splits multiplicatively at any intermediate layer `k`:
`evalPrefix (k + m) (finWordAppend u v) = evalPrefix k u * evalSeg k m v`. -/
theorem NCABP.evalPrefix_add {F : Type*} [Semiring F] {n d : Nat} (B : NCABP F n d)
    (k : Nat) : ∀ (m : Nat) (hkm : k + m ≤ d) (u : Fin k → Fin n) (v : Fin m → Fin n),
    B.evalPrefix (k + m) hkm (finWordAppend u v) =
      B.evalPrefix k (by omega) u * B.evalSeg k m hkm v
  | 0, hkm, u, v => by
      have hfun : finWordAppend u v = u := by
        funext i
        simp [finWordAppend]
      rw [hfun, NCABP.evalSeg, Matrix.mul_one]
      rfl
  | m + 1, hkm, u, v => by
      have hcast :
          (fun j : Fin (k + m) => finWordAppend u v j.castSucc) =
            finWordAppend u (fun j : Fin m => v j.castSucc) := by
        funext j
        simp only [finWordAppend, Fin.val_castSucc]
        split_ifs with h <;> rfl
      have hlast : finWordAppend u v ⟨k + m, Nat.lt_succ_self (k + m)⟩ =
          v ⟨m, Nat.lt_succ_self m⟩ := by
        simp only [finWordAppend]
        have hnot : ¬ (k + m < k) := by omega
        simp [hnot]
      change B.evalPrefix (k + m) (Nat.le_of_succ_le hkm)
          (fun j => finWordAppend u v j.castSucc) *
          B.edge (k + m) hkm (finWordAppend u v ⟨k + m, Nat.lt_succ_self (k + m)⟩) =
        B.evalPrefix k (by omega) u *
          (B.evalSeg k m (by omega) (fun j => v j.castSucc) *
            B.edge (k + m) hkm (v ⟨m, Nat.lt_succ_self m⟩))
      rw [hcast, hlast, B.evalPrefix_add k m (by omega) u (fun j => v j.castSucc),
        Matrix.mul_assoc]

/-- Prefix row state vector at layer `k` reached by word `u : Fin k → Fin n`. -/
def NCABP.prefixVec {F : Type*} [Semiring F] {n d : Nat} (B : NCABP F n d)
    (k : Nat) (hk : k ≤ d) (u : Fin k → Fin n) :
    Fin (B.width ⟨k, Nat.lt_succ_of_le hk⟩) → F :=
  vecMul B.init (B.evalPrefix k hk u)

/-- Suffix column state vector at layer `k` for suffix word `v : Fin (d - k) → Fin n`. -/
def NCABP.suffixVec {F : Type*} [Semiring F] {n d : Nat} (B : NCABP F n d)
    (k : Nat) (hk : k ≤ d) (v : Fin (d - k) → Fin n) :
    Fin (B.width ⟨k, Nat.lt_succ_of_le hk⟩) → F :=
  (B.evalSeg k (d - k) (by omega) v) *ᵥ
    (fun q => B.final (Fin.cast (by congr 1; apply Fin.ext; dsimp; omega) q))

/-- Scalar coefficient assigned by `B` to length-`d` word `w : Fin d → Fin n`. -/
def NCABP.evalWordCoeff {F : Type*} [Semiring F] {n d : Nat}
    (B : NCABP F n d) (w : Fin d → Fin n) : F :=
  dotProduct B.init (B.evalPrefix d (le_refl d) w *ᵥ B.final)

/-- When `B` has unit-weighted single source (`width 0 = 1, init = 1`) and unit-weighted single
sink (`width d = 1, final = 1`), `evalWordCoeff w` is literally the `(0, 0)` matrix entry of
`evalPrefix d w`. -/
theorem NCABP.evalWordCoeff_singleSourceSink {F : Type*} [Semiring F] {n d : Nat}
    (B : NCABP F n d)
    (h0 : B.width ⟨0, Nat.zero_lt_succ d⟩ = 1)
    (hd : B.width ⟨d, Nat.lt_succ_self d⟩ = 1)
    (hinit : ∀ q, B.init q = 1)
    (hfinal : ∀ q, B.final q = 1)
    (w : Fin d → Fin n) :
    B.evalWordCoeff w =
      B.evalPrefix d (le_refl d) w ⟨0, by omega⟩ ⟨0, by omega⟩ := by
  simp only [NCABP.evalWordCoeff, dotProduct, mulVec, hinit, hfinal, one_mul, mul_one]
  have hsum0 : ∀ g : Fin (B.width ⟨0, Nat.zero_lt_succ d⟩) → F,
      (∑ i, g i) = g ⟨0, by omega⟩ := by
    intro g
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · intro i _ hi
      exfalso; apply hi; apply Fin.ext; have := i.isLt; dsimp; omega
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hsumd : ∀ g : Fin (B.width ⟨d, Nat.lt_succ_self d⟩) → F,
      (∑ j, g j) = g ⟨0, by omega⟩ := by
    intro g
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · intro j _ hj
      exfalso; apply hj; apply Fin.ext; have := j.isLt; dsimp; omega
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hsum0, hsumd]

/-- The homogeneous degree-`d` non-commutative polynomial computed by `B : NCABP F n d`. -/
noncomputable def NCABP.evalPoly {F : Type*} [Semiring F] {n d : Nat}
    (B : NCABP F n d) : NCPoly F n :=
  ∑ w : Fin d → Fin n, ncMonomial (List.ofFn w) (B.evalWordCoeff w)

/-- `B.evalPoly` is homogeneous of degree `d`. -/
theorem NCABP.evalPoly_isHomog {F : Type*} [Semiring F] {n d : Nat}
    (B : NCABP F n d) : IsHomogNCPoly d B.evalPoly := by
  apply isHomogNCPoly_sum
  intro w _
  have h := isHomogNCPoly_ncMonomial (List.ofFn w) (B.evalWordCoeff w)
  simpa using h

/-- The coefficient of `List.ofFn w` in `B.evalPoly` is `B.evalWordCoeff w`. -/
@[simp] theorem NCABP.ncCoeff_evalPoly_ofFn {F : Type*} [Semiring F] {n d : Nat}
    (B : NCABP F n d) (w : Fin d → Fin n) :
    ncCoeff (List.ofFn w) B.evalPoly = B.evalWordCoeff w := by
  rw [NCABP.evalPoly, ncCoeff_sum, Finset.sum_eq_single w]
  · simp
  · intro u _ hu
    rw [ncCoeff_ncMonomial]
    have hne : List.ofFn u ≠ List.ofFn w := by
      intro heq
      apply hu
      funext i
      have := congrArg (fun l => l[i.val]?) heq
      simp [i.isLt] at this
      exact this
    simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Helper relating `evalWordCoeff` along `List.ofFn u ++ List.ofFn v` to `dotProduct` of
`prefixVec` and `suffixVec`. -/
theorem NCABP.ncCoeff_evalPoly_append {F : Type*} [Semiring F] {n d : Nat}
    (B : NCABP F n d) (k : Nat) (hk : k ≤ d)
    (u : Fin k → Fin n) (v : Fin (d - k) → Fin n) :
    ncCoeff (List.ofFn u ++ List.ofFn v) B.evalPoly =
      dotProduct (B.prefixVec k hk u) (B.suffixVec k hk v) := by
  have hkd : k + (d - k) = d := Nat.add_sub_of_le hk
  let w : Fin d → Fin n := fun i => finWordAppend u v (Fin.cast hkd.symm i)
  have hw_list : List.ofFn w = List.ofFn u ++ List.ofFn v := by
    rw [← list_ofFn_finWordAppend]
    apply List.ext_getElem
    · simp [hkd]
    · intro i h1 h2
      simp [w]
  rw [← hw_list, B.ncCoeff_evalPoly_ofFn w, NCABP.evalWordCoeff]
  have hsplit :
      dotProduct B.init (B.evalPrefix d (le_refl d) w *ᵥ B.final) =
      dotProduct B.init
        (B.evalPrefix (k + (d - k)) (by omega) (finWordAppend u v) *ᵥ
          (fun q => B.final (Fin.cast (by congr 1; apply Fin.ext; dsimp; omega) q))) := by
    have hgen : ∀ (m : Nat) (hm : m = d) (w' : Fin m → Fin n),
        (∀ i : Fin m, w' i = w (Fin.cast hm i)) →
        dotProduct B.init (B.evalPrefix d (le_refl d) w *ᵥ B.final) =
        dotProduct B.init
          (B.evalPrefix m (le_of_eq hm) w' *ᵥ
            (fun q => B.final (Fin.cast (by congr 1; apply Fin.ext; dsimp; exact hm) q))) := by
      intro m hm w' hw'
      subst hm
      have : w' = w := funext hw'
      subst this
      rfl
    exact hgen (k + (d - k)) hkd (finWordAppend u v) (fun i => by simp [w])
  rw [hsplit, B.evalPrefix_add k (d - k) (by omega) u v]
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  rfl

/-- Prefix matrix `L_k` of `B` at layer `k`: rows indexed by `Fin k → Fin n`, columns by
`Fin (B.width k)`. -/
def NCABP.prefixMat {F : Type*} [Semiring F] {n d : Nat} (B : NCABP F n d)
    (k : Nat) (hk : k ≤ d) :
    Matrix (Fin k → Fin n) (Fin (B.width ⟨k, Nat.lt_succ_of_le hk⟩)) F :=
  fun u q => B.prefixVec k hk u q

/-- Suffix matrix `R_k` of `B` at layer `k`: rows indexed by `Fin (B.width k)`, columns by
`Fin (d - k) → Fin n`. -/
def NCABP.suffixMat {F : Type*} [Semiring F] {n d : Nat} (B : NCABP F n d)
    (k : Nat) (hk : k ≤ d) :
    Matrix (Fin (B.width ⟨k, Nat.lt_succ_of_le hk⟩)) (Fin (d - k) → Fin n) F :=
  fun q v => B.suffixVec k hk v q

/-- **Exact Layer-`k` Product Factorization (`nisanMat_evalPoly_eq_mul`):**
For every `B : NCABP F n d` and every layer `k ≤ d`, Nisan's `k`-th coefficient matrix
factors through layer `k` as `nisanMat B.evalPoly d k = B.prefixMat k hk * B.suffixMat k hk`. -/
theorem nisanMat_evalPoly_eq_mul {F : Type*} [Semiring F] {n d : Nat}
    (B : NCABP F n d) (k : Nat) (hk : k ≤ d) :
    nisanMat B.evalPoly d k = B.prefixMat k hk * B.suffixMat k hk := by
  ext u v
  simp only [nisanMat, Matrix.mul_apply, NCABP.prefixMat, NCABP.suffixMat]
  exact B.ncCoeff_evalPoly_append k hk u v

/-- Width profile for endpoint-compressed `NCABP` of degree `m + 2`. -/
private def compressWidth {F : Type*} {n m : Nat} (B : NCABP F n (m + 2))
    (k : Fin (m + 3)) : Nat :=
  if k.val = 0 then 1 else if k.val = m + 2 then 1 else B.width k

/-- Helper: `compressWidth` equals `B.width` on internal layers `0 < k < m + 2`. -/
private theorem compressWidth_eq {F : Type*} {n m : Nat} (B : NCABP F n (m + 2))
    (k : Fin (m + 3)) (h0 : k.val ≠ 0) (hl : k.val ≠ m + 2) :
    compressWidth B k = B.width k := by
  simp [compressWidth, h0, hl]

/-- Endpoint compression for degree `d ≥ 1`: normalizes any `NCABP F n d` to a single
unit-weighted source (`width 0 = 1`, `init = 1`) and single unit-weighted sink (`width d = 1`,
`final = 1`) while preserving all internal layer widths `0 < k < d` and the computed polynomial. -/
def NCABP.compressEndpoints {F : Type*} [Semiring F] {n : Nat} :
    {d : Nat} → (hd : 1 ≤ d) → NCABP F n d → NCABP F n d
  | 0, hd, _ => absurd hd (by omega)
  | 1, _, B =>
      { width := fun _ => 1
        init := fun _ => 1
        final := fun _ => 1
        edge := fun _ _ i =>
          Matrix.of (fun _ _ => dotProduct B.init (B.edge 0 (by omega) i *ᵥ B.final)) }
  | m + 2, _, B =>
      { width := compressWidth B
        init := fun _ => 1
        final := fun _ => 1
        edge := fun k hk i =>
          if hk0 : k = 0 then
            Matrix.of (fun _ q =>
              vecMul (B.init ∘ Fin.cast (by subst hk0; rfl)) (B.edge k hk i)
                (Fin.cast (compressWidth_eq B ⟨k + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)) q))
          else if hkl : k = m + 1 then
            Matrix.of (fun p _ =>
              (B.edge k hk i *ᵥ (B.final ∘ Fin.cast (by subst hkl; rfl)))
                (Fin.cast (compressWidth_eq B ⟨k, by omega⟩ (by dsimp; omega) (by dsimp; omega)) p))
          else
            Matrix.of (fun p q =>
              B.edge k hk i
                (Fin.cast (compressWidth_eq B ⟨k, by omega⟩ (by dsimp; omega) (by dsimp; omega)) p)
                (Fin.cast (compressWidth_eq B ⟨k + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)) q)) }

/-- `compressEndpoints` sets source width to `1`. -/
theorem NCABP.compressEndpoints_width_zero {F : Type*} [Semiring F] {n d : Nat}
    (hd : 1 ≤ d) (B : NCABP F n d) :
    (B.compressEndpoints hd).width ⟨0, Nat.zero_lt_succ d⟩ = 1 := by
  cases d with
  | zero => omega
  | succ m =>
      cases m with
      | zero => rfl
      | succ m' => rfl

/-- `compressEndpoints` sets sink width to `1`. -/
theorem NCABP.compressEndpoints_width_last {F : Type*} [Semiring F] {n d : Nat}
    (hd : 1 ≤ d) (B : NCABP F n d) :
    (B.compressEndpoints hd).width ⟨d, Nat.lt_succ_self d⟩ = 1 := by
  cases d with
  | zero => omega
  | succ m =>
      cases m with
      | zero => rfl
      | succ m' => simp [NCABP.compressEndpoints, compressWidth]

/-- `compressEndpoints` preserves all internal layer widths `0 < k < d`. -/
theorem NCABP.compressEndpoints_width_internal {F : Type*} [Semiring F] {n d : Nat}
    (hd : 1 ≤ d) (B : NCABP F n d) (k : Fin (d + 1)) (hk0 : 0 < k.val) (hkd : k.val < d) :
    (B.compressEndpoints hd).width k = B.width k := by
  cases d with
  | zero => omega
  | succ m =>
      cases m with
      | zero => omega
      | succ m' =>
          exact compressWidth_eq B k (by omega) (by omega)

/-- `compressEndpoints` sets `init = 1`. -/
theorem NCABP.compressEndpoints_init {F : Type*} [Semiring F] {n d : Nat}
    (hd : 1 ≤ d) (B : NCABP F n d)
    (q : Fin ((B.compressEndpoints hd).width ⟨0, Nat.zero_lt_succ d⟩)) :
    (B.compressEndpoints hd).init q = 1 := by
  cases d with
  | zero => omega
  | succ m =>
      cases m with
      | zero => rfl
      | succ m' => rfl

/-- `compressEndpoints` sets `final = 1`. -/
theorem NCABP.compressEndpoints_final {F : Type*} [Semiring F] {n d : Nat}
    (hd : 1 ≤ d) (B : NCABP F n d)
    (q : Fin ((B.compressEndpoints hd).width ⟨d, Nat.lt_succ_self d⟩)) :
    (B.compressEndpoints hd).final q = 1 := by
  cases d with
  | zero => omega
  | succ m =>
      cases m with
      | zero => rfl
      | succ m' => rfl

/-- Helper: internal `prefixVec` of `compressEndpoints` matches `B.prefixVec` for
`1 ≤ k ≤ m + 1`. -/
private theorem NCABP.compressEndpoints_prefixVec_aux {F : Type*} [Semiring F] {n m : Nat}
    (B : NCABP F n (m + 2)) :
    ∀ (k : Nat) (hk1 : 1 ≤ k) (hkm : k ≤ m + 1) (u : Fin k → Fin n)
      (q : Fin ((B.compressEndpoints (by omega)).width ⟨k, by omega⟩)),
      (B.compressEndpoints (by omega)).prefixVec k (by omega) u q =
        B.prefixVec k (by omega) u
          (Fin.cast (B.compressEndpoints_width_internal (by omega) ⟨k, by omega⟩
            (by dsimp; omega) (by dsimp; omega)) q)
  | 0, hk1, _, _, _ => absurd hk1 (by omega)
  | 1, _, hkm, u, q => by
      have h0 : (B.compressEndpoints (by omega)).width ⟨0, by omega⟩ = 1 :=
        B.compressEndpoints_width_zero (by omega)
      simp only [NCABP.prefixVec, NCABP.evalPrefix, Matrix.one_mul, vecMul, dotProduct]
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · have hi : (B.compressEndpoints (by omega)).init ⟨0, by omega⟩ = 1 := rfl
        rw [hi, one_mul]
        change vecMul (B.init ∘ Fin.cast rfl) (B.edge 0 (by omega) (u ⟨0, by omega⟩)) _ =
          ∑ x, B.init x * B.edge 0 (by omega) (u ⟨0, by omega⟩) x _
        simp only [vecMul, dotProduct, Function.comp_apply, Fin.cast_refl, id_eq]
        rfl
      · intro i _ hi
        exfalso; apply hi; apply Fin.ext; have := i.isLt; dsimp; omega
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
  | k + 2, _, hkm, u, q => by
      have ih := B.compressEndpoints_prefixVec_aux (k + 1) (by omega) (by omega)
        (fun j => u j.castSucc)
      have hne0 : k + 1 ≠ 0 := by omega
      have hnel : k + 1 ≠ m + 1 := by omega
      have hL : (B.compressEndpoints (by omega)).prefixVec (k + 2) (by omega) u q =
          vecMul ((B.compressEndpoints (by omega)).prefixVec (k + 1) (by omega)
              (fun j => u j.castSucc))
            ((B.compressEndpoints (by omega)).edge (k + 1) (by omega)
              (u ⟨k + 1, Nat.lt_succ_self _⟩)) q := by
        unfold NCABP.prefixVec
        rw [NCABP.evalPrefix, ← Matrix.vecMul_vecMul]
      have hR : B.prefixVec (k + 2) (by omega) u
            (Fin.cast (B.compressEndpoints_width_internal (by omega) ⟨k + 2, by omega⟩
              (by dsimp; omega) (by dsimp; omega)) q) =
          vecMul (B.prefixVec (k + 1) (by omega) (fun j => u j.castSucc))
            (B.edge (k + 1) (by omega) (u ⟨k + 1, Nat.lt_succ_self _⟩))
            (Fin.cast (B.compressEndpoints_width_internal (by omega) ⟨k + 2, by omega⟩
              (by dsimp; omega) (by dsimp; omega)) q) := by
        unfold NCABP.prefixVec
        rw [NCABP.evalPrefix, ← Matrix.vecMul_vecMul]
      rw [hL, hR]
      simp only [vecMul, dotProduct]
      have hw : (B.compressEndpoints (by omega)).width ⟨k + 1, by omega⟩ =
          B.width ⟨k + 1, by omega⟩ :=
        B.compressEndpoints_width_internal (by omega) ⟨k + 1, by omega⟩
          (by dsimp; omega) (by dsimp; omega)
      refine Fintype.sum_equiv (finCongr hw) _ _ ?_
      intro p
      rw [ih p]
      congr 1
      unfold NCABP.compressEndpoints
      simp only [hne0, hnel, ↓reduceDIte]
      rfl

/-- `compressEndpoints` preserves the computed polynomial `evalPoly`. -/
theorem NCABP.compressEndpoints_evalPoly {F : Type*} [Semiring F] {n d : Nat}
    (hd : 1 ≤ d) (B : NCABP F n d) :
    (B.compressEndpoints hd).evalPoly = B.evalPoly := by
  apply eq_of_isHomog_of_ncCoeff_ofFn (B.compressEndpoints hd).evalPoly_isHomog B.evalPoly_isHomog
  intro w
  rw [NCABP.ncCoeff_evalPoly_ofFn, NCABP.ncCoeff_evalPoly_ofFn]
  cases d with
  | zero => omega
  | succ m =>
      cases m with
      | zero =>
          simp only [NCABP.evalWordCoeff, NCABP.evalPrefix, Matrix.one_mul]
          change dotProduct (fun _ : Fin 1 => (1 : F))
              (Matrix.of (fun (_ _ : Fin 1) =>
                dotProduct B.init (B.edge 0 (by omega) (w ⟨0, by omega⟩) *ᵥ B.final)) *ᵥ
                (fun _ : Fin 1 => (1 : F))) =
            dotProduct B.init (B.edge 0 (by omega) (w ⟨0, by omega⟩) *ᵥ B.final)
          simp [dotProduct, mulVec]
      | succ m' =>
          have hl : (B.compressEndpoints (by omega : 1 ≤ m' + 2)).width ⟨m' + 2, by omega⟩ = 1 :=
            B.compressEndpoints_width_last (by omega)
          have hpre := B.compressEndpoints_prefixVec_aux (m' + 1) (by omega) (le_refl _)
            (fun j => w j.castSucc)
          have hne0 : m' + 1 ≠ 0 := by omega
          have hLHS :
              (B.compressEndpoints (by omega : 1 ≤ m' + 2)).evalWordCoeff w =
              dotProduct
                ((B.compressEndpoints (by omega : 1 ≤ m' + 2)).prefixVec (m' + 1) (by omega)
                  (fun j => w j.castSucc))
                ((B.compressEndpoints (by omega : 1 ≤ m' + 2)).edge (m' + 1) (by omega)
                  (w ⟨m' + 1, Nat.lt_succ_self _⟩) *ᵥ
                  (B.compressEndpoints (by omega : 1 ≤ m' + 2)).final) := by
            unfold NCABP.evalWordCoeff NCABP.prefixVec
            rw [NCABP.evalPrefix, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
          have hRHS :
              B.evalWordCoeff w =
              dotProduct
                (B.prefixVec (m' + 1) (by omega) (fun j => w j.castSucc))
                (B.edge (m' + 1) (by omega) (w ⟨m' + 1, Nat.lt_succ_self _⟩) *ᵥ B.final) := by
            unfold NCABP.evalWordCoeff NCABP.prefixVec
            rw [NCABP.evalPrefix, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
          rw [hLHS, hRHS]
          have hw : (B.compressEndpoints (by omega : 1 ≤ m' + 2)).width ⟨m' + 1, by omega⟩ =
              B.width ⟨m' + 1, by omega⟩ :=
            B.compressEndpoints_width_internal (by omega) ⟨m' + 1, by omega⟩
              (by dsimp; omega) (by dsimp; omega)
          simp only [dotProduct]
          refine Fintype.sum_equiv (finCongr hw) _ _ ?_
          intro p
          rw [hpre p]
          congr 1
          simp only [mulVec, dotProduct]
          let j0 : Fin ((B.compressEndpoints (by omega : 1 ≤ m' + 2)).width ⟨m' + 2, by omega⟩) :=
            ⟨0, by omega⟩
          rw [Finset.sum_eq_single j0]
          · have hf1 : (B.compressEndpoints (by omega : 1 ≤ m' + 2)).final j0 = 1 := rfl
            rw [hf1, mul_one]
            have hedge :
                (B.compressEndpoints (by omega : 1 ≤ m' + 2)).edge (m' + 1) (by omega)
                  (w ⟨m' + 1, Nat.lt_succ_self _⟩) p j0 =
                (B.edge (m' + 1) (by omega) (w ⟨m' + 1, Nat.lt_succ_self _⟩) *ᵥ B.final)
                  (Fin.cast hw p) := by
              unfold NCABP.compressEndpoints
              simp only [hne0, ↓reduceDIte]
              rfl
            rw [hedge]
            rfl
          · intro j _ hj
            exfalso; apply hj; apply Fin.ext; have := j.isLt; dsimp [j0]; omega
          · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- `compressEndpoints` has total size `(d - 1) * m + 2` when all layers of `B` have width `m`. -/
theorem NCABP.compressEndpoints_totalSize_of_const {F : Type*} [Semiring F] {n d m : Nat}
    (hd : 1 ≤ d) (B : NCABP F n d) (hw : ∀ k : Fin (d + 1), B.width k = m) :
    (B.compressEndpoints hd).totalSize = (d - 1) * m + 2 := by
  cases d with
  | zero => omega
  | succ r =>
      cases r with
      | zero =>
          simp [NCABP.totalSize, NCABP.compressEndpoints]
      | succ r' =>
          unfold NCABP.totalSize
          rw [Fin.sum_univ_succ]
          have h0 : (B.compressEndpoints hd).width 0 = 1 := B.compressEndpoints_width_zero hd
          rw [h0, Fin.sum_univ_castSucc]
          have hl : (B.compressEndpoints hd).width (Fin.last (r' + 1)).succ = 1 :=
            B.compressEndpoints_width_last hd
          rw [hl]
          have hmid :
              (∑ x : Fin (r' + 1), (B.compressEndpoints hd).width x.castSucc.succ) =
                (r' + 1) * m := by
            have heq : ∀ x : Fin (r' + 1), (B.compressEndpoints hd).width x.castSucc.succ = m := by
              intro x
              rw [B.compressEndpoints_width_internal hd x.castSucc.succ (by simp)
                (by simp)]
              exact hw _
            simp [heq]
          rw [hmid]
          have hsub : r' + 1 + 1 - 1 = r' + 1 := by omega
          rw [hsub]
          ring

/-! ## Section 4: Non-Commutative Algebraic Formulas & Formula-to-ABP Compilation -/

/-- Binary non-commutative algebraic formulas over `n` variables with coefficients in `F`. -/
inductive NCFormula (F : Type*) (n : Nat) : Type _
  | const (c : F) : NCFormula F n
  | var (i : Fin n) : NCFormula F n
  | add (φ ψ : NCFormula F n) : NCFormula F n
  | mul (φ ψ : NCFormula F n) : NCFormula F n

/-- Node count (size) of a non-commutative algebraic formula. -/
def NCFormula.size {F : Type*} {n : Nat} : NCFormula F n → Nat
  | .const _ => 1
  | .var _ => 1
  | .add φ ψ => φ.size + ψ.size + 1
  | .mul φ ψ => φ.size + ψ.size + 1

/-- Every non-commutative formula has size at least `1`. -/
theorem NCFormula.one_le_size {F : Type*} {n : Nat} (φ : NCFormula F n) : 1 ≤ φ.size := by
  cases φ <;> simp [NCFormula.size]

/-- Non-commutative polynomial evaluated by a formula `φ : NCFormula F n`. -/
noncomputable def NCFormula.eval {F : Type*} [Semiring F] {n : Nat} :
    NCFormula F n → NCPoly F n
  | .const c => ncConst c
  | .var i => ncVar F i
  | .add φ ψ => φ.eval + ψ.eval
  | .mul φ ψ => φ.eval * ψ.eval

/-- Degree bound: every word with nonzero coefficient in `φ.eval` has length at most `φ.size`. -/
theorem NCFormula.word_length_le_size {F : Type*} [Semiring F] {n : Nat} :
    ∀ (φ : NCFormula F n) (w : List (Fin n)), ncCoeff w φ.eval ≠ 0 → w.length ≤ φ.size
  | .const c, w, hw => by
      simp only [NCFormula.eval, ncCoeff_ncConst] at hw
      split_ifs at hw with h
      · simp [h, NCFormula.size]
      · exact absurd rfl hw
  | .var i, w, hw => by
      simp only [NCFormula.eval, ncCoeff_ncVar] at hw
      split_ifs at hw with h
      · simp [h, NCFormula.size]
      · exact absurd rfl hw
  | .add φ ψ, w, hw => by
      simp only [NCFormula.eval, ncCoeff_add] at hw
      by_cases h1 : ncCoeff w φ.eval = 0
      · rw [h1, zero_add] at hw
        have := word_length_le_size ψ w hw
        simp [NCFormula.size]; omega
      · have := word_length_le_size φ w h1
        simp [NCFormula.size]; omega
  | .mul φ ψ, w, hw => by
      simp only [NCFormula.eval, ncCoeff_mul] at hw
      have hex : ∃ k : Fin (w.length + 1),
          ncCoeff (w.take k.val) φ.eval * ncCoeff (w.drop k.val) ψ.eval ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hw (Finset.sum_eq_zero fun k _ => hall k)
      obtain ⟨k, hk⟩ := hex
      have h1 : ncCoeff (w.take k.val) φ.eval ≠ 0 := by
        intro hz; rw [hz, zero_mul] at hk; exact hk rfl
      have h2 : ncCoeff (w.drop k.val) ψ.eval ≠ 0 := by
        intro hz; rw [hz, mul_zero] at hk; exact hk rfl
      have hl1 := word_length_le_size φ (w.take k.val) h1
      have hl2 := word_length_le_size ψ (w.drop k.val) h2
      rw [List.length_take] at hl1
      rw [List.length_drop] at hl2
      simp only [NCFormula.size]
      omega

/-- Any formula computing a nonzero homogeneous degree-`d` polynomial has size at least `d`. -/
theorem NCFormula.deg_le_size_of_isHomog {F : Type*} [Semiring F] {n d : Nat}
    {φ : NCFormula F n} (h0 : φ.eval ≠ 0) (hhom : IsHomogNCPoly d φ.eval) :
    d ≤ φ.size := by
  have hex : ∃ w : List (Fin n), ncCoeff w φ.eval ≠ 0 := by
    by_contra hall
    push Not at hall
    exact h0 (ncCoeff_ext fun w => by simp [hall w])
  obtain ⟨w, hw⟩ := hex
  rw [← hhom w hw]
  exact φ.word_length_le_size w hw

/-- An ε-free weighted finite automaton (linear representation) over `F` and alphabet `Fin n`. -/
structure NCWFA (F : Type*) (n : Nat) where
  dim : Nat
  init : Fin dim → F
  step : Fin n → Matrix (Fin dim) (Fin dim) F
  final : Fin dim → F

/-- Matrix product `step(w₀) * … * step(w_{k-1})` of an `NCWFA` along a word `w : List (Fin n)`. -/
def NCWFA.evalMat {F : Type*} [Semiring F] {n : Nat} (W : NCWFA F n) :
    List (Fin n) → Matrix (Fin W.dim) (Fin W.dim) F
  | [] => 1
  | a :: w => W.step a * W.evalMat w

/-- `evalMat` is a monoid homomorphism on word concatenation. -/
theorem NCWFA.evalMat_append {F : Type*} [Semiring F] {n : Nat} (W : NCWFA F n) :
    ∀ u v : List (Fin n), W.evalMat (u ++ v) = W.evalMat u * W.evalMat v
  | [], v => by simp [NCWFA.evalMat]
  | a :: u, v => by
      simp only [List.cons_append, NCWFA.evalMat, W.evalMat_append u v, Matrix.mul_assoc]

/-- Scalar weight assigned by `W : NCWFA F n` to a word `w : List (Fin n)`. -/
def NCWFA.evalWord {F : Type*} [Semiring F] {n : Nat} (W : NCWFA F n)
    (w : List (Fin n)) : F :=
  dotProduct W.init (W.evalMat w *ᵥ W.final)

/-- `NCWFA` computing constant `ncConst c` in dimension `1`. -/
def NCWFA.const {F : Type*} [Semiring F] (n : Nat) (c : F) : NCWFA F n where
  dim := 1
  init := fun _ => c
  step := fun _ => 0
  final := fun _ => 1

/-- Correctness of `NCWFA.const`. -/
theorem NCWFA.const_evalWord {F : Type*} [Semiring F] (n : Nat) (c : F) (w : List (Fin n)) :
    (NCWFA.const n c).evalWord w = ncCoeff w (ncConst c) := by
  cases w with
  | nil =>
      change dotProduct (fun _ : Fin 1 => c) (1 *ᵥ (fun _ : Fin 1 => (1 : F))) = _
      simp [dotProduct]
  | cons a t =>
      have h0 : (NCWFA.const n c).step a * (NCWFA.const n c).evalMat t = 0 :=
        Matrix.zero_mul _
      simp only [NCWFA.evalWord, NCWFA.evalMat, h0, Matrix.zero_mulVec, dotProduct_zero,
        ncCoeff_ncConst]
      simp

/-- `NCWFA` computing variable `ncVar F i` in dimension `2`. -/
def NCWFA.var {F : Type*} [Semiring F] {n : Nat} (i : Fin n) : NCWFA F n where
  dim := 2
  init := ![1, 0]
  step := fun j =>
    if j = i then Matrix.of ![![0, 1], ![0, 0]] else 0
  final := ![0, 1]

/-- Correctness of `NCWFA.var`. -/
theorem NCWFA.var_evalWord {F : Type*} [Semiring F] {n : Nat} (i : Fin n) (w : List (Fin n)) :
    (NCWFA.var (F := F) i).evalWord w = ncCoeff w (ncVar F i) := by
  cases w with
  | nil =>
      change dotProduct (![1, 0] : Fin 2 → F) (1 *ᵥ (![0, 1] : Fin 2 → F)) = _
      simp [dotProduct, Fin.sum_univ_two]
  | cons a t =>
      cases t with
      | nil =>
          simp only [NCWFA.evalWord, NCWFA.evalMat, Matrix.mul_one]
          by_cases h : a = i
          · subst h
            change dotProduct (![1, 0] : Fin 2 → F)
              ((if a = a then Matrix.of ![![0, 1], ![0, 0]]
                else (0 : Matrix (Fin 2) (Fin 2) F)) *ᵥ (![0, 1] : Fin 2 → F)) = _
            simp [dotProduct, mulVec, Fin.sum_univ_two]
          · change dotProduct (![1, 0] : Fin 2 → F)
              ((if a = i then Matrix.of ![![0, 1], ![0, 0]]
                else (0 : Matrix (Fin 2) (Fin 2) F)) *ᵥ (![0, 1] : Fin 2 → F)) = _
            simp [h]
      | cons b t' =>
          have hnilp : (NCWFA.var (F := F) i).step a * (NCWFA.var (F := F) i).step b = 0 := by
            let E : Matrix (Fin 2) (Fin 2) F := Matrix.of ![![0, 1], ![0, 0]]
            change (if a = i then E else 0) * (if b = i then E else 0) = 0
            by_cases ha : a = i <;> by_cases hb : b = i
            · simp only [ha, hb, ↓reduceIte]
              ext p q
              fin_cases p <;> fin_cases q <;> simp [E, Matrix.mul_apply, Fin.sum_univ_two]
            · simp [ha, hb]
            · simp [ha, hb]
            · simp [ha, hb]
          simp only [NCWFA.evalWord, NCWFA.evalMat, ← Matrix.mul_assoc, hnilp,
            Matrix.zero_mul, Matrix.zero_mulVec, dotProduct_zero, ncCoeff_ncVar]
          simp

/-- Helper equivalence `Fin m₁ ⊕ Fin m₂ ≃ Fin (m₁ + m₂)`. -/
private def sumFinEquiv (m₁ m₂ : Nat) : Fin m₁ ⊕ Fin m₂ ≃ Fin (m₁ + m₂) :=
  finSumFinEquiv

/-- Reindexing square matrices by the same equivalence commutes with matrix multiplication. -/
private theorem reindex_mul {F : Type*} [Semiring F] {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (A B : Matrix α α F) :
    A.reindex e e * B.reindex e e = (A * B).reindex e e := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact e.symm.sum_comp (fun k => A (e.symm i) k * B k (e.symm j))

/-- Block-diagonal sum of two `NCWFA`s, of dimension `W₁.dim + W₂.dim`. -/
def NCWFA.add {F : Type*} [Semiring F] {n : Nat} (W₁ W₂ : NCWFA F n) : NCWFA F n where
  dim := W₁.dim + W₂.dim
  init := Sum.elim W₁.init W₂.init ∘ (sumFinEquiv W₁.dim W₂.dim).symm
  step := fun a =>
    (Matrix.fromBlocks (W₁.step a) 0 0 (W₂.step a)).reindex
      (sumFinEquiv W₁.dim W₂.dim) (sumFinEquiv W₁.dim W₂.dim)
  final := Sum.elim W₁.final W₂.final ∘ (sumFinEquiv W₁.dim W₂.dim).symm

/-- `evalMat` of `NCWFA.add` is block-diagonal. -/
private theorem NCWFA.add_evalMat {F : Type*} [Semiring F] {n : Nat}
    (W₁ W₂ : NCWFA F n) : ∀ w : List (Fin n),
    (W₁.add W₂).evalMat w =
      (Matrix.fromBlocks (W₁.evalMat w) 0 0 (W₂.evalMat w)).reindex
        (sumFinEquiv W₁.dim W₂.dim) (sumFinEquiv W₁.dim W₂.dim)
  | [] => by
      change (1 : Matrix (Fin (W₁.dim + W₂.dim)) (Fin (W₁.dim + W₂.dim)) F) =
        (Matrix.fromBlocks 1 0 0 1).reindex
          (sumFinEquiv W₁.dim W₂.dim) (sumFinEquiv W₁.dim W₂.dim)
      rw [Matrix.fromBlocks_one]
      ext p q
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
      by_cases h : p = q
      · subst h; simp
      · have h' : (sumFinEquiv W₁.dim W₂.dim).symm p ≠ (sumFinEquiv W₁.dim W₂.dim).symm q := by
          intro heq; exact h ((sumFinEquiv W₁.dim W₂.dim).symm.injective heq)
        simp [h, h']
  | a :: w => by
      change (W₁.add W₂).step a * (W₁.add W₂).evalMat w = _
      rw [W₁.add_evalMat W₂ w]
      change ((Matrix.fromBlocks (W₁.step a) 0 0 (W₂.step a)).reindex
          (sumFinEquiv W₁.dim W₂.dim) (sumFinEquiv W₁.dim W₂.dim)) *
        ((Matrix.fromBlocks (W₁.evalMat w) 0 0 (W₂.evalMat w)).reindex
          (sumFinEquiv W₁.dim W₂.dim) (sumFinEquiv W₁.dim W₂.dim)) = _
      rw [reindex_mul, Matrix.fromBlocks_multiply]
      simp [NCWFA.evalMat]

/-- Helper for bilinear forms on block matrices reindexed via `sumFinEquiv`. -/
private theorem dotProduct_fromBlocks_reindex {F : Type*} [Semiring F] {m₁ m₂ : Nat}
    (A : Matrix (Fin m₁) (Fin m₁) F) (B : Matrix (Fin m₁) (Fin m₂) F)
    (D : Matrix (Fin m₂) (Fin m₂) F)
    (u₁ v₁ : Fin m₁ → F) (u₂ v₂ : Fin m₂ → F) :
    dotProduct (Sum.elim u₁ u₂ ∘ (sumFinEquiv m₁ m₂).symm)
      (((Matrix.fromBlocks A B 0 D).reindex (sumFinEquiv m₁ m₂) (sumFinEquiv m₁ m₂)) *ᵥ
        (Sum.elim v₁ v₂ ∘ (sumFinEquiv m₁ m₂).symm)) =
      dotProduct u₁ (A *ᵥ v₁) + dotProduct u₁ (B *ᵥ v₂) + dotProduct u₂ (D *ᵥ v₂) := by
  let e := sumFinEquiv m₁ m₂
  have h1 :
      dotProduct (Sum.elim u₁ u₂ ∘ e.symm)
        (((Matrix.fromBlocks A B 0 D).reindex e e) *ᵥ (Sum.elim v₁ v₂ ∘ e.symm)) =
      ∑ x : Fin m₁ ⊕ Fin m₂,
        Sum.elim u₁ u₂ x *
          ∑ y : Fin m₁ ⊕ Fin m₂,
            Matrix.fromBlocks A B 0 D x y * Sum.elim v₁ v₂ y := by
    simp only [dotProduct, mulVec, Function.comp_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [e.symm.sum_comp (fun x => Sum.elim u₁ u₂ x *
      ∑ y : Fin (m₁ + m₂), Matrix.fromBlocks A B 0 D x (e.symm y) * Sum.elim v₁ v₂ (e.symm y))]
    congr 1; funext x; congr 1
    exact e.symm.sum_comp (fun y => Matrix.fromBlocks A B 0 D x y * Sum.elim v₁ v₂ y)
  rw [h1, Fintype.sum_sum_type]
  have hL :
      (∑ i : Fin m₁, u₁ i *
        ∑ y : Fin m₁ ⊕ Fin m₂, Matrix.fromBlocks A B 0 D (Sum.inl i) y * Sum.elim v₁ v₂ y) =
      dotProduct u₁ (A *ᵥ v₁) + dotProduct u₁ (B *ᵥ v₂) := by
    simp only [Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Sum.elim_inl, Sum.elim_inr, mul_add, Finset.sum_add_distrib, dotProduct, mulVec]
  have hR :
      (∑ j : Fin m₂, u₂ j *
        ∑ y : Fin m₁ ⊕ Fin m₂, Matrix.fromBlocks A B 0 D (Sum.inr j) y * Sum.elim v₁ v₂ y) =
      dotProduct u₂ (D *ᵥ v₂) := by
    simp [Fintype.sum_sum_type, dotProduct, mulVec]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [hL, hR]

/-- Correctness of `NCWFA.add`. -/
theorem NCWFA.add_evalWord {F : Type*} [Semiring F] {n : Nat}
    (W₁ W₂ : NCWFA F n) (w : List (Fin n)) :
    (W₁.add W₂).evalWord w = W₁.evalWord w + W₂.evalWord w := by
  change dotProduct (W₁.add W₂).init ((W₁.add W₂).evalMat w *ᵥ (W₁.add W₂).final) = _
  rw [W₁.add_evalMat W₂ w]
  change dotProduct (Sum.elim W₁.init W₂.init ∘ (sumFinEquiv W₁.dim W₂.dim).symm)
    (((Matrix.fromBlocks (W₁.evalMat w) 0 0 (W₂.evalMat w)).reindex
        (sumFinEquiv W₁.dim W₂.dim) (sumFinEquiv W₁.dim W₂.dim)) *ᵥ
      (Sum.elim W₁.final W₂.final ∘ (sumFinEquiv W₁.dim W₂.dim).symm)) = _
  rw [dotProduct_fromBlocks_reindex]
  simp [NCWFA.evalWord]

/-- Schützenberger's Cauchy-product `NCWFA` multiplying two `NCWFA`s in dimension
`W₁.dim + W₂.dim` with zero ε-transitions. -/
def NCWFA.mul {F : Type*} [CommSemiring F] {n : Nat} (W₁ W₂ : NCWFA F n) : NCWFA F n where
  dim := W₁.dim + W₂.dim
  init :=
    Sum.elim W₁.init ((dotProduct W₁.init W₁.final) • W₂.init) ∘
      (sumFinEquiv W₁.dim W₂.dim).symm
  step := fun a =>
    (Matrix.fromBlocks
        (W₁.step a)
        (vecMulVec (W₁.step a *ᵥ W₁.final) W₂.init)
        0
        (W₂.step a)).reindex
      (sumFinEquiv W₁.dim W₂.dim) (sumFinEquiv W₁.dim W₂.dim)
  final := Sum.elim 0 W₂.final ∘ (sumFinEquiv W₁.dim W₂.dim).symm

/-- Off-diagonal coupling block for `NCWFA.mul` along word `w`: sum over all nonempty prefixes
`u` of `w = u ++ v` of `(W₁.evalMat u *ᵥ W₁.final) ⊗ (W₂.init ᵥ* W₂.evalMat v)`. -/
private def mulCrossBlock {F : Type*} [CommSemiring F] {n : Nat}
    (W₁ W₂ : NCWFA F n) : List (Fin n) → Matrix (Fin W₁.dim) (Fin W₂.dim) F
  | [] => 0
  | a :: w =>
      vecMulVec (W₁.step a *ᵥ W₁.final) (vecMul W₂.init (W₂.evalMat w)) +
        W₁.step a * mulCrossBlock W₁ W₂ w

/-- Helper: `mulCrossBlock` applied to `W₂.final` computes the nonempty-prefix Cauchy convolution
of `W₁.evalWord` and `W₂.evalWord`. -/
private theorem mulCrossBlock_dot {F : Type*} [CommSemiring F] {n : Nat}
    (W₁ W₂ : NCWFA F n) : ∀ (w : List (Fin n)),
    dotProduct W₁.init (mulCrossBlock W₁ W₂ w *ᵥ W₂.final) +
      W₁.evalWord [] * W₂.evalWord w =
    ∑ k : Fin (w.length + 1), W₁.evalWord (w.take k.val) * W₂.evalWord (w.drop k.val)
  | [] => by
      simp [mulCrossBlock, NCWFA.evalWord, NCWFA.evalMat]
  | a :: w => by
      have hvec :
          dotProduct W₁.init
            (vecMulVec (W₁.step a *ᵥ W₁.final) (vecMul W₂.init (W₂.evalMat w)) *ᵥ W₂.final) =
          W₁.evalWord [a] * W₂.evalWord w := by
        simp only [dotProduct, mulVec, vecMulVec_apply, vecMul, NCWFA.evalWord, NCWFA.evalMat,
          Matrix.mul_one]
        calc
          ∑ i, W₁.init i * ∑ j, (∑ k, W₁.step a i k * W₁.final k) *
              (∑ l, W₂.init l * W₂.evalMat w l j) * W₂.final j
            = ∑ i, W₁.init i * ((∑ k, W₁.step a i k * W₁.final k) *
                ∑ j, (∑ l, W₂.init l * W₂.evalMat w l j) * W₂.final j) := by
              congr 1; funext i; congr 1
              rw [Finset.mul_sum]
              congr 1; funext j; ring
          _ = (∑ i, W₁.init i * ∑ k, W₁.step a i k * W₁.final k) *
                (∑ j, (∑ l, W₂.init l * W₂.evalMat w l j) * W₂.final j) := by
              rw [Finset.sum_mul]
              congr 1; funext i; ring
          _ = (∑ i, W₁.init i * ∑ k, W₁.step a i k * W₁.final k) *
                (∑ l, W₂.init l * ∑ j, W₂.evalMat w l j * W₂.final j) := by
              congr 1
              calc
                ∑ j, (∑ l, W₂.init l * W₂.evalMat w l j) * W₂.final j
                  = ∑ j, ∑ l, W₂.init l * (W₂.evalMat w l j * W₂.final j) := by
                    congr 1; funext j; rw [Finset.sum_mul]; congr 1; funext l; ring
                _ = ∑ l, ∑ j, W₂.init l * (W₂.evalMat w l j * W₂.final j) :=
                    Finset.sum_comm
                _ = ∑ l, W₂.init l * ∑ j, W₂.evalMat w l j * W₂.final j := by
                    congr 1; funext l; rw [← Finset.mul_sum]
      have hstep :
          dotProduct W₁.init ((W₁.step a * mulCrossBlock W₁ W₂ w) *ᵥ W₂.final) =
          ∑ k : Fin w.length,
            W₁.evalWord (a :: w.take (k.val + 1)) * W₂.evalWord (w.drop (k.val + 1)) := by
        have hgen : ∀ (v : Fin W₁.dim → F) (t : List (Fin n)),
            dotProduct v (mulCrossBlock W₁ W₂ t *ᵥ W₂.final) =
              ∑ k : Fin t.length,
                dotProduct v (W₁.evalMat (t.take (k.val + 1)) *ᵥ W₁.final) *
                  W₂.evalWord (t.drop (k.val + 1)) := by
          intro v t
          induction t generalizing v with
          | nil => simp [mulCrossBlock]
          | cons b t' iht =>
              rw [mulCrossBlock, Matrix.add_mulVec, dotProduct_add]
              simp only [List.length_cons]
              rw [Fin.sum_univ_succ]
              congr 1
              · simp only [Fin.val_zero, zero_add, List.take_succ_cons, List.take_zero,
                  List.drop_succ_cons, List.drop_zero, NCWFA.evalMat, Matrix.mul_one,
                  NCWFA.evalWord, dotProduct, mulVec, vecMulVec_apply, vecMul]
                calc
                  ∑ i, v i * ∑ j, (∑ k, W₁.step b i k * W₁.final k) *
                      (∑ l, W₂.init l * W₂.evalMat t' l j) * W₂.final j
                    = (∑ i, v i * ∑ k, W₁.step b i k * W₁.final k) *
                        (∑ j, (∑ l, W₂.init l * W₂.evalMat t' l j) * W₂.final j) := by
                      rw [Finset.sum_mul]
                      congr 1; funext i
                      rw [mul_assoc]
                      congr 1; rw [Finset.mul_sum]; congr 1; funext j; ring
                  _ = (∑ i, v i * ∑ k, W₁.step b i k * W₁.final k) *
                        (∑ l, W₂.init l * ∑ j, W₂.evalMat t' l j * W₂.final j) := by
                      congr 1
                      calc
                        ∑ j, (∑ l, W₂.init l * W₂.evalMat t' l j) * W₂.final j
                          = ∑ j, ∑ l, W₂.init l * (W₂.evalMat t' l j * W₂.final j) := by
                            congr 1; funext j; rw [Finset.sum_mul]; congr 1; funext l; ring
                        _ = ∑ l, ∑ j, W₂.init l * (W₂.evalMat t' l j * W₂.final j) :=
                            Finset.sum_comm
                        _ = ∑ l, W₂.init l * ∑ j, W₂.evalMat t' l j * W₂.final j := by
                            congr 1; funext l; rw [← Finset.mul_sum]
              · rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, iht (vecMul v (W₁.step b))]
                congr 1; funext k
                simp only [Fin.val_succ, List.take_succ_cons, List.drop_succ_cons, NCWFA.evalMat,
                  ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hgen (vecMul W₁.init (W₁.step a)) w]
        congr 1; funext k
        simp only [NCWFA.evalWord, NCWFA.evalMat, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      rw [mulCrossBlock, Matrix.add_mulVec, dotProduct_add, hvec, hstep]
      simp only [List.length_cons]
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, List.take_zero, List.drop_zero]
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_succ, Fin.val_zero, List.take_succ_cons, List.take_zero,
        List.drop_succ_cons, List.drop_zero]
      ring

/-- Upper-triangular block form of `(W₁.mul W₂).evalMat w`. -/
private theorem NCWFA.mul_evalMat {F : Type*} [CommSemiring F] {n : Nat}
    (W₁ W₂ : NCWFA F n) : ∀ w : List (Fin n),
    (W₁.mul W₂).evalMat w =
      (Matrix.fromBlocks (W₁.evalMat w) (mulCrossBlock W₁ W₂ w) 0 (W₂.evalMat w)).reindex
        (sumFinEquiv W₁.dim W₂.dim) (sumFinEquiv W₁.dim W₂.dim)
  | [] => by
      change (1 : Matrix (Fin (W₁.dim + W₂.dim)) (Fin (W₁.dim + W₂.dim)) F) =
        (Matrix.fromBlocks 1 0 0 1).reindex
          (sumFinEquiv W₁.dim W₂.dim) (sumFinEquiv W₁.dim W₂.dim)
      rw [Matrix.fromBlocks_one]
      ext p q
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
      by_cases h : p = q
      · subst h; simp
      · have h' : (sumFinEquiv W₁.dim W₂.dim).symm p ≠ (sumFinEquiv W₁.dim W₂.dim).symm q := by
          intro heq; exact h ((sumFinEquiv W₁.dim W₂.dim).symm.injective heq)
        simp [h, h']
  | a :: w => by
      change (W₁.mul W₂).step a * (W₁.mul W₂).evalMat w = _
      rw [W₁.mul_evalMat W₂ w]
      change ((Matrix.fromBlocks (W₁.step a)
          (vecMulVec (W₁.step a *ᵥ W₁.final) W₂.init) 0 (W₂.step a)).reindex
          (sumFinEquiv W₁.dim W₂.dim) (sumFinEquiv W₁.dim W₂.dim)) *
        ((Matrix.fromBlocks (W₁.evalMat w) (mulCrossBlock W₁ W₂ w) 0 (W₂.evalMat w)).reindex
          (sumFinEquiv W₁.dim W₂.dim) (sumFinEquiv W₁.dim W₂.dim)) = _
      rw [reindex_mul, Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
      congr 1
      have htop :
          W₁.step a * mulCrossBlock W₁ W₂ w +
            vecMulVec (W₁.step a *ᵥ W₁.final) W₂.init * W₂.evalMat w =
          mulCrossBlock W₁ W₂ (a :: w) := by
        rw [mulCrossBlock, add_comm]
        congr 1
        ext i j
        simp only [Matrix.mul_apply, vecMulVec_apply, vecMul, dotProduct]
        rw [Finset.mul_sum]
        congr 1; funext k; ring
      rw [htop]
      rfl

/-- Correctness of `NCWFA.mul`: its word weights equal the Cauchy convolution of `W₁` and `W₂`. -/
theorem NCWFA.mul_evalWord {F : Type*} [CommSemiring F] {n : Nat}
    (W₁ W₂ : NCWFA F n) (w : List (Fin n)) :
    (W₁.mul W₂).evalWord w =
      ∑ k : Fin (w.length + 1), W₁.evalWord (w.take k.val) * W₂.evalWord (w.drop k.val) := by
  rw [← mulCrossBlock_dot W₁ W₂ w]
  change dotProduct (W₁.mul W₂).init ((W₁.mul W₂).evalMat w *ᵥ (W₁.mul W₂).final) = _
  rw [W₁.mul_evalMat W₂ w]
  change dotProduct
      (Sum.elim W₁.init ((dotProduct W₁.init W₁.final) • W₂.init) ∘
        (sumFinEquiv W₁.dim W₂.dim).symm)
      (((Matrix.fromBlocks (W₁.evalMat w) (mulCrossBlock W₁ W₂ w) 0 (W₂.evalMat w)).reindex
          (sumFinEquiv W₁.dim W₂.dim) (sumFinEquiv W₁.dim W₂.dim)) *ᵥ
        (Sum.elim 0 W₂.final ∘ (sumFinEquiv W₁.dim W₂.dim).symm)) = _
  rw [dotProduct_fromBlocks_reindex]
  simp [NCWFA.evalWord, NCWFA.evalMat, smul_dotProduct]

/-- Compiles any `NCFormula F n` into an equivalent ε-free `NCWFA F n`. -/
def ncFormulaToWFA {F : Type*} [CommSemiring F] {n : Nat} : NCFormula F n → NCWFA F n
  | .const c => NCWFA.const n c
  | .var i => NCWFA.var i
  | .add φ ψ => (ncFormulaToWFA φ).add (ncFormulaToWFA ψ)
  | .mul φ ψ => (ncFormulaToWFA φ).mul (ncFormulaToWFA ψ)

/-- Dimension bound: `(ncFormulaToWFA φ).dim ≤ φ.size + 1`. -/
theorem ncFormulaToWFA_dim_le {F : Type*} [CommSemiring F] {n : Nat} :
    ∀ φ : NCFormula F n, (ncFormulaToWFA φ).dim ≤ φ.size + 1
  | .const _ => by simp [ncFormulaToWFA, NCWFA.const, NCFormula.size]
  | .var _ => by simp [ncFormulaToWFA, NCWFA.var, NCFormula.size]
  | .add φ ψ => by
      have h1 := ncFormulaToWFA_dim_le φ
      have h2 := ncFormulaToWFA_dim_le ψ
      simp [ncFormulaToWFA, NCWFA.add, NCFormula.size]; omega
  | .mul φ ψ => by
      have h1 := ncFormulaToWFA_dim_le φ
      have h2 := ncFormulaToWFA_dim_le ψ
      simp [ncFormulaToWFA, NCWFA.mul, NCFormula.size]; omega

/-- Correctness of `ncFormulaToWFA`: for every word `w`, the WFA weight equals `ncCoeff w φ.eval`. -/
theorem ncFormulaToWFA_evalWord {F : Type*} [CommSemiring F] {n : Nat} :
    ∀ (φ : NCFormula F n) (w : List (Fin n)),
      (ncFormulaToWFA φ).evalWord w = ncCoeff w φ.eval
  | .const c, w => NCWFA.const_evalWord n c w
  | .var i, w => NCWFA.var_evalWord i w
  | .add φ ψ, w => by
      rw [ncFormulaToWFA, NCWFA.add_evalWord, NCFormula.eval, ncCoeff_add,
        ncFormulaToWFA_evalWord φ w, ncFormulaToWFA_evalWord ψ w]
  | .mul φ ψ, w => by
      rw [ncFormulaToWFA, NCWFA.mul_evalWord, NCFormula.eval, ncCoeff_mul]
      congr 1; funext k
      rw [ncFormulaToWFA_evalWord φ _, ncFormulaToWFA_evalWord ψ _]

/-- Unrolls an `NCWFA F n` to a constant-width layered `NCABP F n d`. -/
def NCWFA.toLayeredNCABP {F : Type*} [Semiring F] {n : Nat}
    (W : NCWFA F n) (d : Nat) : NCABP F n d where
  width := fun _ => W.dim
  init := W.init
  final := W.final
  edge := fun _ _ i => W.step i

/-- Prefix matrix of `W.toLayeredNCABP d` equals `W.evalMat (List.ofFn w)`. -/
private theorem NCWFA.toLayeredNCABP_evalPrefix {F : Type*} [Semiring F] {n d : Nat}
    (W : NCWFA F n) : ∀ (k : Nat) (hk : k ≤ d) (w : Fin k → Fin n),
    (W.toLayeredNCABP d).evalPrefix k hk w = W.evalMat (List.ofFn w)
  | 0, _, _ => rfl
  | k + 1, hk, w => by
      rw [NCABP.evalPrefix, W.toLayeredNCABP_evalPrefix k (Nat.le_of_succ_le hk) _]
      have hlist : List.ofFn w = List.ofFn (fun j : Fin k => w j.castSucc) ++
          [w ⟨k, Nat.lt_succ_self k⟩] := by
        rw [List.ofFn_succ', List.concat_eq_append]
        rfl
      rw [hlist, W.evalMat_append]
      simp [NCWFA.evalMat]
      rfl

/-- `W.toLayeredNCABP d` computes the homogeneous degree-`d` polynomial with coefficients
`W.evalWord (List.ofFn w)`. -/
theorem NCWFA.toLayeredNCABP_evalWordCoeff {F : Type*} [Semiring F] {n d : Nat}
    (W : NCWFA F n) (w : Fin d → Fin n) :
    (W.toLayeredNCABP d).evalWordCoeff w = W.evalWord (List.ofFn w) := by
  rw [NCABP.evalWordCoeff, W.toLayeredNCABP_evalPrefix d (le_refl d) w]
  rfl

/-- **Non-Commutative Formula-to-ABP Compilation (`ncFormula_to_ncABP`):**
Every non-commutative algebraic formula `φ : NCFormula F n` and target degree `d : Nat`
compile to a layered `NCABP F n d` `B` computing `homogPart d φ.eval` with total size
`B.totalSize ≤ (d + 1) * (φ.size + 1)`. -/
theorem ncFormula_to_ncABP {F : Type*} [CommSemiring F] {n : Nat}
    (φ : NCFormula F n) (d : Nat) :
    ∃ B : NCABP F n d,
      B.evalPoly = homogPart d φ.eval ∧
      B.totalSize ≤ (d + 1) * (φ.size + 1) := by
  let W := ncFormulaToWFA φ
  refine ⟨W.toLayeredNCABP d, ?_, ?_⟩
  · apply eq_of_isHomog_of_ncCoeff_ofFn (W.toLayeredNCABP d).evalPoly_isHomog (homogPart_isHomog d _)
    intro w
    rw [NCABP.ncCoeff_evalPoly_ofFn, W.toLayeredNCABP_evalWordCoeff, ncCoeff_homogPart,
      List.length_ofFn]
    simp only [↓reduceIte]
    exact ncFormulaToWFA_evalWord φ (List.ofFn w)
  · have hsz : (W.toLayeredNCABP d).totalSize = (d + 1) * W.dim := by
      simp [NCABP.totalSize, NCWFA.toLayeredNCABP]
    rw [hsz]
    exact Nat.mul_le_mul_left (d + 1) (ncFormulaToWFA_dim_le φ)

/-- **Sharp Homogeneous Non-Commutative Formula-to-ABP Compilation
(`ncFormula_to_ncABP_of_isHomog`):**
If `φ : NCFormula F n` computes a homogeneous degree-`d` polynomial `f` (`φ.eval = f`), then
there exists a layered `NCABP F n d` `B` computing `f` with `B.totalSize ≤ (d + 1) * φ.size`. -/
theorem ncFormula_to_ncABP_of_isHomog {F : Type*} [CommSemiring F] {n d : Nat}
    (φ : NCFormula F n) {f : NCPoly F n} (heval : φ.eval = f) (hhom : IsHomogNCPoly d f) :
    ∃ B : NCABP F n d,
      B.evalPoly = f ∧
      B.totalSize ≤ (d + 1) * φ.size := by
  by_cases hf0 : f = 0
  · let B0 : NCABP F n d :=
      { width := fun _ => 0
        init := Fin.elim0
        final := Fin.elim0
        edge := fun _ _ _ => Matrix.of (fun i _ => Fin.elim0 i) }
    refine ⟨B0, ?_, ?_⟩
    · subst hf0
      apply eq_of_isHomog_of_ncCoeff_ofFn B0.evalPoly_isHomog (isHomogNCPoly_zero d)
      intro w
      simp [B0, NCABP.evalWordCoeff, dotProduct]
    · simp [B0, NCABP.totalSize]
  · have hdeg : d ≤ φ.size :=
      NCFormula.deg_le_size_of_isHomog (heval ▸ hf0) (heval ▸ hhom)
    have h1 : 1 ≤ φ.size := φ.one_le_size
    let W := ncFormulaToWFA φ
    have hWdim : W.dim ≤ φ.size + 1 := ncFormulaToWFA_dim_le φ
    have hWpoly : (W.toLayeredNCABP d).evalPoly = f := by
      apply eq_of_isHomog_of_ncCoeff_ofFn (W.toLayeredNCABP d).evalPoly_isHomog hhom
      intro w
      rw [NCABP.ncCoeff_evalPoly_ofFn, W.toLayeredNCABP_evalWordCoeff,
        ncFormulaToWFA_evalWord φ (List.ofFn w), heval]
    cases d with
    | zero =>
        let B0 : NCABP F n 0 :=
          { width := fun _ => 1
            init := fun _ => ncCoeff [] f
            final := fun _ => 1
            edge := fun _ hk => absurd hk (Nat.not_lt_zero _) }
        refine ⟨B0, ?_, ?_⟩
        · apply eq_of_isHomog_of_ncCoeff_ofFn B0.evalPoly_isHomog hhom
          intro w
          have hw : List.ofFn w = [] := by simp
          rw [NCABP.ncCoeff_evalPoly_ofFn, hw]
          simp [B0, NCABP.evalWordCoeff, NCABP.evalPrefix, dotProduct, mulVec]
        · simp [B0, NCABP.totalSize]; omega
    | succ r =>
        let B := (W.toLayeredNCABP (r + 1)).compressEndpoints (Nat.succ_pos r)
        refine ⟨B, ?_, ?_⟩
        · rw [NCABP.compressEndpoints_evalPoly, hWpoly]
        · have hsz : B.totalSize = r * W.dim + 2 :=
            NCABP.compressEndpoints_totalSize_of_const (Nat.succ_pos r)
              (W.toLayeredNCABP (r + 1)) (fun _ => rfl)
          rw [hsz]
          have hmul : r * W.dim ≤ r * (φ.size + 1) := Nat.mul_le_mul_left r hWdim
          cases r with
          | zero => simp; omega
          | succ r' => nlinarith

end PNP.Nisan91NonCommABPCore
