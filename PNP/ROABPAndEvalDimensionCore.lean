/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.IdealProofSystemCore
import PNP.AlgebraicNaturalProofsCore

/-!
# Read-Once Oblivious Algebraic Branching Programs (`ROABP`) & Nisan Evaluation-Dimension Rank

This module develops the foundational algebra, closure properties, algebraic-circuit compilation,
and Nisan rank lower-bound theory for **Read-Once Oblivious Algebraic Branching Programs
(`ROABP`)** over arbitrary commutative rings and fields:

1. **Variable Orderings, Matrix Polynomials, and Layered `ROABP`s (`Section 1`):**
   - Formalizes `VarOrder n` (computable bijections `Fin n ↔ Fin n`) and univariate matrix
     polynomials `MatPoly R w` evaluated via Horner's rule (`evalMatPoly`), yielding a fully
     computable `ROABP R n w` model parameterized by width `w` and syntactic `size`.
   - Establishes universal `R`-algebra evaluation (`evalHom`), `MvPolynomial` interpretation
     (`toMvPoly`), and ring-homomorphism functoriality (`eval₂Hom_toMvPoly`, `map_evalHom`).

2. **Algebraic Closure, Sparse-Polynomial Embedding, and `AlgCircuit` Compilation (`Section 2`):**
   - Proves closure of `ROABP` under constants (`width 1`), variables (`width 1`), scalar and
     univariate-product factors (`width 1`), block-diagonal addition (`w₁ + w₂`), Kronecker-product
     multiplication (`w₁ * w₂`), finite sums, `SparsePoly` compilation, and order-preserving
     constant variable restriction (`ROABP.restrict`, preserving `width`).
   - Compiles any `ROABP R n w` directly into a straight-line DAG `AlgCircuit R n`
     (`ROABP.toAlgCircuit`) of linear gate size `O(ROABP.size + n)`.

3. **Nisan Evaluation-Dimension Matrix, Möbius Inversion, and Rank Lower Bounds (`Section 3`):**
   - Defines the Boolean hypercube prefix-suffix evaluation matrix `evalMatrix σ t ht P` and
     multilinear coefficient matrix `coeffMatrix σ t ht P`, proving **functional invariance**:
     any two polynomials agreeing on `{0, 1}^n` share the exact same `evalMatrix`.
   - Proves **Nisan's Matrix-Rank Width Bound (`nisan_roabp_width_ge_evalMatrix_rank`,
     `nisan_roabp_width_ge_coeffMatrix_rank`)** over every `[Field F]`: if `B : ROABP F n w`
     agrees with `P` on `{0, 1}^n` (or computes `P` formally), then
     `(evalMatrix B.order t ht P).rank ≤ B.width`.
   - Proves characteristic-free subset Möbius inversion (`mobiusMat * zetaMat = 1`) and derives
     an unconditional `2 ^ m` ROABP width lower bound (`roabp_exp_width_lower_bound`) for the
     inner-product / equality polynomial `pairEqPoly m F = ∏_{i < m} (1 + x_i y_i)`.

## Literature Context & Related Formalizations
This formalization follows Noam Nisan (*STOC 1991*) and Michael A. Forbes, Amir Shpilka, Iddo
Tzameret, and Avi Wigderson (*CCC 2016* / *Theory of Computing* 17(10):1–88, 2021, `ECCC TR16-098`),
building on the `IPS` circuits of Joshua A. Grochow and Toniann Pitassi (*J. ACM* 65(6), 2018) and
the rank infrastructure of `PNP.AlgebraicNaturalProofsCore` (with algebraic circuit context from
Limaye, Srinivasan, and Tavenas, *FOCS 2021*). Constructively, `cslib-frontier`
(`Computability/Circuit/Arithmetic/ROABP.lean` and `ROABP/SplitRank.lean`) independently formalizes
ROABP split-rank primitives.
-/

namespace PNP.ROABPAndEvalDimension

open scoped BigOperators
open Matrix
open PNP.IdealProofSystem
open PNP.AlgebraicNaturalProofsCore

/-! ## Section 1: Variable Orderings, Matrix Polynomials, & `ROABP` Semantics -/

/-- Computable variable ordering bijection on `Fin n` pairing layer position `k : Fin n` with
variable index `v : Fin n`. -/
structure VarOrder (n : Nat) where
  posToVar : Fin n → Fin n
  varToPos : Fin n → Fin n
  left_inv : ∀ k : Fin n, varToPos (posToVar k) = k
  right_inv : ∀ v : Fin n, posToVar (varToPos v) = v

/-- Identity variable ordering `k ↦ k` on `Fin n`. -/
def VarOrder.id (n : Nat) : VarOrder n where
  posToVar := fun k => k
  varToPos := fun v => v
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Injectivity of `VarOrder.posToVar`. -/
theorem VarOrder.posToVar_injective {n : Nat} (σ : VarOrder n) :
    Function.Injective σ.posToVar := by
  intro a b h
  have := congrArg σ.varToPos h
  simpa [σ.left_inv] using this

/-- Injectivity of `VarOrder.varToPos`. -/
theorem VarOrder.varToPos_injective {n : Nat} (σ : VarOrder n) :
    Function.Injective σ.varToPos := by
  intro a b h
  have := congrArg σ.posToVar h
  simpa [σ.right_inv] using this

/-- Univariate `w × w` matrix polynomial represented computably as `[A₀, A₁, ..., A_d]`
representing `∑_{r ≤ d} A_r * X^r`. -/
abbrev MatPoly (R : Type) (w : Nat) : Type :=
  List (Matrix (Fin w) (Fin w) R)

/-- Horner evaluation of a `MatPoly R w` at scalar `s : S` along ring homomorphism `ι : R →+* S`. -/
def evalMatPoly {R S : Type} [CommRing R] [CommRing S] {w : Nat}
    (ι : R →+* S) (s : S) : MatPoly R w → Matrix (Fin w) (Fin w) S
  | [] => 0
  | A :: As => A.map ι + s • evalMatPoly ι s As

/-- Mapping `evalMatPoly` through a ring homomorphism `φ : S →+* T`. -/
theorem map_evalMatPoly {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {w : Nat}
    (ι : R →+* S) (φ : S →+* T) (s : S) :
    ∀ mp : MatPoly R w,
      (evalMatPoly ι s mp).map φ = evalMatPoly (φ.comp ι) (φ s) mp
  | [] => by ext i j; simp [evalMatPoly]
  | A :: As => by
      have ih := map_evalMatPoly ι φ s As
      ext i j
      have hij : φ (evalMatPoly ι s As i j) = evalMatPoly (φ.comp ι) (φ s) As i j := by
        simpa only [Matrix.map_apply] using congrArg (fun M => M i j) ih
      simp only [evalMatPoly, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, map_add, map_mul, RingHom.coe_comp, Function.comp_apply]
      rw [hij]

/-- Evaluating a singleton constant matrix polynomial `[A]` yields `A.map ι`. -/
@[simp] theorem evalMatPoly_singleton {R S : Type} [CommRing R] [CommRing S] {w : Nat}
    (ι : R →+* S) (s : S) (A : Matrix (Fin w) (Fin w) R) :
    evalMatPoly ι s [A] = A.map ι := by
  ext i j
  simp [evalMatPoly]

/-- Evaluating a degree-`1` matrix polynomial `[A₀, A₁]` yields `A₀.map ι + s • A₁.map ι`. -/
@[simp] theorem evalMatPoly_pair {R S : Type} [CommRing R] [CommRing S] {w : Nat}
    (ι : R →+* S) (s : S) (A₀ A₁ : Matrix (Fin w) (Fin w) R) :
    evalMatPoly ι s [A₀, A₁] = A₀.map ι + s • A₁.map ι := by
  ext i j
  simp [evalMatPoly]

/-- Pointwise sum of two `MatPoly R w`s of equal width. -/
def matPolyAdd {R : Type} [Add R] {w : Nat} : MatPoly R w → MatPoly R w → MatPoly R w
  | [], qs => qs
  | ps, [] => ps
  | p :: ps, q :: qs => (p + q) :: matPolyAdd ps qs

/-- `evalMatPoly` distributes over `matPolyAdd`. -/
theorem evalMatPoly_matPolyAdd {R S : Type} [CommRing R] [CommRing S] {w : Nat}
    (ι : R →+* S) (s : S) :
    ∀ ps qs : MatPoly R w,
      evalMatPoly ι s (matPolyAdd ps qs) = evalMatPoly ι s ps + evalMatPoly ι s qs
  | [], qs => by simp [matPolyAdd, evalMatPoly]
  | p :: ps, [] => by simp [matPolyAdd, evalMatPoly]
  | p :: ps, q :: qs => by
      rw [matPolyAdd, evalMatPoly, evalMatPoly_matPolyAdd ι s ps qs, evalMatPoly, evalMatPoly]
      ext i j
      simp [map_add, smul_add]
      ring

/-- Length bound for `matPolyAdd`. -/
theorem matPolyAdd_length_le {R : Type} [Add R] {w : Nat} :
    ∀ ps qs : MatPoly R w, (matPolyAdd ps qs).length ≤ max ps.length qs.length
  | [], qs => by simp [matPolyAdd]
  | p :: ps, [] => by simp [matPolyAdd]
  | p :: ps, q :: qs => by
      have ih := matPolyAdd_length_le ps qs
      simp only [matPolyAdd, List.length_cons] at ih ⊢
      omega

/-- Left-multiply every coefficient matrix of `mp` by scalar matrix `C`. -/
def matPolyMulLeft {R : Type} [CommRing R] {w : Nat}
    (C : Matrix (Fin w) (Fin w) R) (mp : MatPoly R w) : MatPoly R w :=
  mp.map (fun A => C * A)

/-- Right-multiply every coefficient matrix of `mp` by scalar matrix `C`. -/
def matPolyMulRight {R : Type} [CommRing R] {w : Nat}
    (mp : MatPoly R w) (C : Matrix (Fin w) (Fin w) R) : MatPoly R w :=
  mp.map (fun A => A * C)

private theorem matrix_map_mul {R S : Type} [CommRing R] [CommRing S] {w : Nat}
    (ι : R →+* S) (A B : Matrix (Fin w) (Fin w) R) :
    (A * B).map ι = A.map ι * B.map ι := by
  ext i j
  simp [Matrix.mul_apply, map_sum, map_mul]

/-- `evalMatPoly` commutes with left multiplication by a constant matrix `C`. -/
theorem evalMatPoly_matPolyMulLeft {R S : Type} [CommRing R] [CommRing S] {w : Nat}
    (ι : R →+* S) (s : S) (C : Matrix (Fin w) (Fin w) R) :
    ∀ mp : MatPoly R w,
      evalMatPoly ι s (matPolyMulLeft C mp) = C.map ι * evalMatPoly ι s mp
  | [] => by simp [matPolyMulLeft, evalMatPoly]
  | A :: As => by
      have ih := evalMatPoly_matPolyMulLeft ι s C As
      simp only [matPolyMulLeft, List.map_cons, evalMatPoly] at ih ⊢
      rw [ih, matrix_map_mul, Matrix.mul_add, Matrix.mul_smul]

/-- `evalMatPoly` commutes with right multiplication by a constant matrix `C`. -/
theorem evalMatPoly_matPolyMulRight {R S : Type} [CommRing R] [CommRing S] {w : Nat}
    (ι : R →+* S) (s : S) (C : Matrix (Fin w) (Fin w) R) :
    ∀ mp : MatPoly R w,
      evalMatPoly ι s (matPolyMulRight mp C) = evalMatPoly ι s mp * C.map ι
  | [] => by simp [matPolyMulRight, evalMatPoly]
  | A :: As => by
      have ih := evalMatPoly_matPolyMulRight ι s C As
      simp only [matPolyMulRight, List.map_cons, evalMatPoly] at ih ⊢
      rw [ih, matrix_map_mul, Matrix.add_mul, Matrix.smul_mul]

/-- Scale every coefficient matrix of `mp` by scalar `c : R`. -/
def matPolySmul {R : Type} [CommRing R] {w : Nat}
    (c : R) (mp : MatPoly R w) : MatPoly R w :=
  mp.map (fun A => c • A)

/-- `evalMatPoly` commutes with scalar multiplication. -/
theorem evalMatPoly_matPolySmul {R S : Type} [CommRing R] [CommRing S] {w : Nat}
    (ι : R →+* S) (s : S) (c : R) :
    ∀ mp : MatPoly R w,
      evalMatPoly ι s (matPolySmul c mp) = ι c • evalMatPoly ι s mp
  | [] => by simp [matPolySmul, evalMatPoly]
  | A :: As => by
      have ih := evalMatPoly_matPolySmul ι s c As
      simp only [matPolySmul, List.map_cons, evalMatPoly] at ih ⊢
      rw [ih]
      ext i j
      simp [map_mul]
      ring

/-- **Read-Once Oblivious Algebraic Branching Program (`ROABP R n w`):**
A layered algebraic branching program of width `w` over commutative ring `R` and `n` variables
following ordering `order : VarOrder n`, with initial vector `init`, univariate matrix-polynomial
layers `layers k` (`k : Fin n`) in variable `order.posToVar k`, and final vector `final`. -/
structure ROABP (R : Type) (n w : Nat) where
  order : VarOrder n
  init : Fin w → R
  layers : Fin n → MatPoly R w
  final : Fin w → R

/-- Width `w` of an `ROABP R n w`. -/
def ROABP.width {R : Type} {n w : Nat} (_ : ROABP R n w) : Nat := w

/-- Maximum coefficient-list length across all `n` layers of an `ROABP`. -/
def ROABP.maxLayerLen {R : Type} {n w : Nat} (B : ROABP R n w) : Nat :=
  ((List.finRange n).map fun k => (B.layers k).length).foldr max 0

private theorem roabp_mem_le_foldr_max {a : Nat} : ∀ {xs : List Nat}, a ∈ xs → a ≤ xs.foldr max 0
  | [], h => nomatch h
  | x :: xs, h => by
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp h with rfl | htl
      · exact le_max_left _ _
      · exact le_trans (roabp_mem_le_foldr_max htl) (le_max_right _ _)

/-- Every layer `k` of `B` has coefficient list length at most `B.maxLayerLen`. -/
theorem ROABP.layerLen_le_maxLayerLen {R : Type} {n w : Nat} (B : ROABP R n w) (k : Fin n) :
    (B.layers k).length ≤ B.maxLayerLen := by
  unfold ROABP.maxLayerLen
  exact roabp_mem_le_foldr_max (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)

/-- Syntactic size of an `ROABP R n w`: `n * (w * w * (B.maxLayerLen + 1)) + w + 1`. -/
def ROABP.size {R : Type} {n w : Nat} (B : ROABP R n w) : Nat :=
  n * (w * w * (B.maxLayerLen + 1)) + w + 1

/-- Every `ROABP` has `1 ≤ B.size` and `w ≤ B.size`. -/
theorem ROABP.width_le_size {R : Type} {n w : Nat} (B : ROABP R n w) :
    1 ≤ B.size ∧ B.width ≤ B.size := by
  unfold ROABP.size ROABP.width
  omega

/-- Product of a list of square `w × w` matrices over `S`. -/
def prodMatList {S : Type} [CommRing S] {w : Nat} :
    List (Matrix (Fin w) (Fin w) S) → Matrix (Fin w) (Fin w) S
  | [] => 1
  | M :: Ms => M * prodMatList Ms

/-- `prodMatList` distributes over list append. -/
@[simp] theorem prodMatList_append {S : Type} [CommRing S] {w : Nat} :
    ∀ As Bs : List (Matrix (Fin w) (Fin w) S),
      prodMatList (As ++ Bs) = prodMatList As * prodMatList Bs
  | [], Bs => by simp [prodMatList]
  | A :: As, Bs => by simp [prodMatList, prodMatList_append As Bs, Matrix.mul_assoc]

/-- Mapping a ring homomorphism `φ : S →+* T` commutes with `prodMatList`. -/
theorem map_prodMatList {S T : Type} [CommRing S] [CommRing T] {w : Nat} (φ : S →+* T) :
    ∀ Ms : List (Matrix (Fin w) (Fin w) S),
      (prodMatList Ms).map φ = prodMatList (Ms.map (fun M => M.map φ))
  | [] => by ext i j; by_cases hij : i = j <;> simp [prodMatList, hij]
  | M :: Ms => by
      simp only [prodMatList, List.map_cons]
      rw [matrix_map_mul, map_prodMatList φ Ms]

/-- Evaluate a list of layer indices `ks : List (Fin n)` of `B` into a single `w × w` matrix. -/
def ROABP.evalLayerList {R S : Type} [CommRing R] [CommRing S] {n w : Nat}
    (B : ROABP R n w) (ι : R →+* S) (x : Fin n → S) (ks : List (Fin n)) :
    Matrix (Fin w) (Fin w) S :=
  prodMatList (ks.map fun k => evalMatPoly ι (x (B.order.posToVar k)) (B.layers k))

/-- Universal `R`-algebra evaluation of an `ROABP R n w` at `x : Fin n → S`. -/
def ROABP.evalHom {R S : Type} [CommRing R] [CommRing S] {n w : Nat}
    (B : ROABP R n w) (ι : R →+* S) (x : Fin n → S) : S :=
  (vecMul (fun i => ι (B.init i)) (B.evalLayerList ι x (List.finRange n))) ⬝ᵥ
    (fun j => ι (B.final j))

/-- Pointwise evaluation of an `ROABP R n w` over `R`. -/
def ROABP.eval {R : Type} [CommRing R] {n w : Nat}
    (B : ROABP R n w) (x : Fin n → R) : R :=
  B.evalHom (RingHom.id R) x

/-- Canonical `MvPolynomial (Fin n) R` denoted by `B : ROABP R n w`. -/
noncomputable def ROABP.toMvPoly {R : Type} [CommRing R] {n w : Nat}
    (B : ROABP R n w) : MvPolynomial (Fin n) R :=
  B.evalHom MvPolynomial.C MvPolynomial.X

/-- Ring homomorphisms commute with `ROABP.evalHom`. -/
theorem ROABP.map_evalHom {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {n w : Nat}
    (ι : R →+* S) (φ : S →+* T) (B : ROABP R n w) (x : Fin n → S) :
    φ (B.evalHom ι x) = B.evalHom (φ.comp ι) (fun v => φ (x v)) := by
  unfold ROABP.evalHom ROABP.evalLayerList
  have hmat : (prodMatList ((List.finRange n).map fun k =>
      evalMatPoly ι (x (B.order.posToVar k)) (B.layers k))).map φ =
      prodMatList ((List.finRange n).map fun k =>
        evalMatPoly (φ.comp ι) (φ (x (B.order.posToVar k))) (B.layers k)) := by
    rw [map_prodMatList φ, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact map_evalMatPoly ι φ (x (B.order.posToVar k)) (B.layers k)
  have hij : ∀ i j : Fin w,
      φ (prodMatList ((List.finRange n).map fun k =>
        evalMatPoly ι (x (B.order.posToVar k)) (B.layers k)) i j) =
      prodMatList ((List.finRange n).map fun k =>
        evalMatPoly (φ.comp ι) (φ (x (B.order.posToVar k))) (B.layers k)) i j := by
    intro i j
    simpa only [Matrix.map_apply] using congrArg (fun M => M i j) hmat
  simp only [dotProduct, Matrix.vecMul, map_sum, map_mul]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [hij i j]
  rfl

/-- Evaluating `B.toMvPoly` via `MvPolynomial.eval₂Hom ι x` equals `B.evalHom ι x`. -/
theorem ROABP.eval₂Hom_toMvPoly {R S : Type} [CommRing R] [CommRing S] {n w : Nat}
    (ι : R →+* S) (B : ROABP R n w) (x : Fin n → S) :
    (MvPolynomial.eval₂Hom ι x) B.toMvPoly = B.evalHom ι x := by
  unfold ROABP.toMvPoly
  rw [B.map_evalHom MvPolynomial.C (MvPolynomial.eval₂Hom ι x) MvPolynomial.X]
  have hc : (MvPolynomial.eval₂Hom ι x).comp MvPolynomial.C = ι := by
    ext r; simp
  have hx : (fun v => (MvPolynomial.eval₂Hom ι x) (MvPolynomial.X v)) = x := by
    funext v; exact MvPolynomial.eval₂Hom_X' ι x v
  rw [hc, hx]

/-- Specialization of `ROABP.eval₂Hom_toMvPoly` at `ι = RingHom.id R`. -/
@[simp] theorem ROABP.eval_toMvPoly {R : Type} [CommRing R] {n w : Nat}
    (B : ROABP R n w) (x : Fin n → R) :
    MvPolynomial.eval x B.toMvPoly = B.eval x :=
  B.eval₂Hom_toMvPoly (RingHom.id R) x

/-- Prefix-suffix bilinear factorization of `B.evalHom ι x` at any cut `t : Nat`. -/
theorem ROABP.evalHom_split {R S : Type} [CommRing R] [CommRing S] {n w : Nat}
    (B : ROABP R n w) (ι : R →+* S) (x : Fin n → S) (t : Nat) :
    B.evalHom ι x =
      (vecMul (fun i => ι (B.init i)) (B.evalLayerList ι x ((List.finRange n).take t))) ⬝ᵥ
        ((B.evalLayerList ι x ((List.finRange n).drop t)) *ᵥ (fun j => ι (B.final j))) := by
  unfold ROABP.evalHom ROABP.evalLayerList
  have hsplit : List.finRange n = (List.finRange n).take t ++ (List.finRange n).drop t :=
    (List.take_append_drop t (List.finRange n)).symm
  conv_lhs => rw [hsplit, List.map_append, prodMatList_append]
  rw [← Matrix.vecMul_vecMul, Matrix.dotProduct_mulVec]

/-! ## Section 2: Closure Laws, `SparsePoly` Embedding, Restriction, & `AlgCircuit` Compiler -/

/-- Constant `c : R` as a width-`1` `ROABP R n 1` under arbitrary variable ordering `σ`. -/
def ROABP.const (R : Type) [CommRing R] {n : Nat} (σ : VarOrder n) (c : R) : ROABP R n 1 where
  order := σ
  init := fun _ => c
  layers := fun _ => [1]
  final := fun _ => 1

/-- Exact evaluation of `ROABP.const`. -/
@[simp] theorem ROABP.evalHom_const {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (σ : VarOrder n) (c : R) (ι : R →+* S) (x : Fin n → S) :
    (ROABP.const R σ c).evalHom ι x = ι c := by
  have hprod : ∀ ks : List (Fin n),
      (ROABP.const R σ c).evalLayerList ι x ks = (1 : Matrix (Fin 1) (Fin 1) S) := by
    intro ks
    induction ks with
    | nil => rfl
    | cons k ks ih =>
        dsimp only [ROABP.evalLayerList, List.map_cons, prodMatList]
        change evalMatPoly ι (x (σ.posToVar k)) [1] *
            (ROABP.const R σ c).evalLayerList ι x ks = 1
        rw [evalMatPoly_singleton, ih, Matrix.mul_one]
        ext i j; simp [Matrix.one_apply]
  unfold ROABP.evalHom
  rw [hprod]
  simp [ROABP.const, dotProduct]

private def mat1 {R : Type} (a : R) : Matrix (Fin 1) (Fin 1) R := fun _ _ => a

/-- Product of univariate polynomials `∏_{v : Fin n} p_v(x_v)` as a width-`1` `ROABP R n 1`
in **any** variable ordering `σ`. Each `uniCoeffs v : List R` lists `[a₀, a₁, ...]`. -/
def ROABP.univarProd (R : Type) [One R] {n : Nat} (σ : VarOrder n)
    (uniCoeffs : Fin n → List R) : ROABP R n 1 where
  order := σ
  init := fun _ => 1
  layers := fun k => (uniCoeffs (σ.posToVar k)).map mat1
  final := fun _ => 1

/-- Scalar Horner evaluation of a `List R` polynomial at `s : S`. -/
def evalUniPoly {R S : Type} [CommRing R] [CommRing S] (ι : R →+* S) (s : S) : List R → S
  | [] => 0
  | a :: as => ι a + s * evalUniPoly ι s as

/-- Exact evaluation of `ROABP.univarProd` as `∏_{k : Fin n} evalUniPoly ι (x (σ.posToVar k)) ...`. -/
theorem ROABP.evalHom_univarProd {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (σ : VarOrder n) (uniCoeffs : Fin n → List R) (ι : R →+* S) (x : Fin n → S) :
    (ROABP.univarProd R σ uniCoeffs).evalHom ι x =
      ((List.finRange n).map fun v => evalUniPoly ι (x v) (uniCoeffs v)).prod := by
  have heval_layer : ∀ (cs : List R) (s : S),
      evalMatPoly ι s (cs.map mat1) = Matrix.of (fun _ _ => evalUniPoly ι s cs) := by
    intro cs s
    induction cs with
    | nil => rfl
    | cons a as ih =>
        rw [List.map_cons, evalMatPoly, ih]
        ext i j
        simp [evalUniPoly, mat1, Matrix.add_apply, Matrix.map_apply, smul_eq_mul]
  have hlist : ∀ ks : List (Fin n),
      (ROABP.univarProd R σ uniCoeffs).evalLayerList ι x ks =
        Matrix.of (fun _ _ => (ks.map fun k =>
          evalUniPoly ι (x (σ.posToVar k)) (uniCoeffs (σ.posToVar k))).prod) := by
    intro ks
    induction ks with
    | nil =>
        ext i j
        fin_cases i; fin_cases j
        simp [ROABP.evalLayerList, prodMatList]
    | cons k ks ih =>
        dsimp only [ROABP.evalLayerList, List.map_cons, prodMatList]
        change evalMatPoly ι (x (σ.posToVar k)) ((uniCoeffs (σ.posToVar k)).map mat1) *
            (ROABP.univarProd R σ uniCoeffs).evalLayerList ι x ks = _
        rw [heval_layer, ih]
        ext i j
        simp [Matrix.mul_apply, List.prod_cons]
  unfold ROABP.evalHom
  rw [hlist (List.finRange n)]
  have hperm : ((List.finRange n).map fun k =>
      evalUniPoly ι (x (σ.posToVar k)) (uniCoeffs (σ.posToVar k))).prod =
      ((List.finRange n).map fun v => evalUniPoly ι (x v) (uniCoeffs v)).prod := by
    have hmap_lhs : ((List.finRange n).map fun k =>
        evalUniPoly ι (x (σ.posToVar k)) (uniCoeffs (σ.posToVar k))).prod =
        ∏ k : Fin n, evalUniPoly ι (x (σ.posToVar k)) (uniCoeffs (σ.posToVar k)) := by
      rw [← Fin.prod_ofFn]
      congr 1
      apply List.ext_getElem (by simp)
      intro i _ _; simp
    have hmap_rhs : ((List.finRange n).map fun v => evalUniPoly ι (x v) (uniCoeffs v)).prod =
        ∏ v : Fin n, evalUniPoly ι (x v) (uniCoeffs v) := by
      rw [← Fin.prod_ofFn]
      congr 1
      apply List.ext_getElem (by simp)
      intro i _ _; simp
    rw [hmap_lhs, hmap_rhs]
    let e : Fin n ≃ Fin n :=
      { toFun := σ.posToVar
        invFun := σ.varToPos
        left_inv := σ.left_inv
        right_inv := σ.right_inv }
    exact Fintype.prod_equiv e _ (fun v => evalUniPoly ι (x v) (uniCoeffs v)) (fun _ => rfl)
  have hdot1 : ∀ c : S,
      ((vecMul (fun (_ : Fin 1) => ι (1 : R)) (Matrix.of (fun (_ _ : Fin 1) => c))) ⬝ᵥ
        fun (_ : Fin 1) => ι (1 : R)) = c := fun c => by
    simp [dotProduct, Matrix.vecMul]
  change ((vecMul (fun _ => ι ((ROABP.univarProd R σ uniCoeffs).init 0))
      (Matrix.of fun _ _ => _)) ⬝ᵥ fun _ => ι ((ROABP.univarProd R σ uniCoeffs).final 0)) = _
  dsimp only [ROABP.univarProd]
  rw [hdot1]
  exact hperm

/-- Single variable `x_v` as a width-`1` `ROABP R n 1` in any variable ordering `σ`. -/
def ROABP.var (R : Type) [CommRing R] {n : Nat} (σ : VarOrder n) (v : Fin n) : ROABP R n 1 :=
  ROABP.univarProd R σ (fun u => if u = v then [0, 1] else [1])

/-- Exact evaluation of `ROABP.var`. -/
@[simp] theorem ROABP.evalHom_var {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (σ : VarOrder n) (v : Fin n) (ι : R →+* S) (x : Fin n → S) :
    (ROABP.var R σ v).evalHom ι x = x v := by
  unfold ROABP.var
  rw [ROABP.evalHom_univarProd]
  have h1 : ∀ u : Fin n,
      evalUniPoly ι (x u) (if u = v then ([0, 1] : List R) else [1]) =
        if u = v then x v else 1 := by
    intro u
    split_ifs with huv
    · subst huv; simp [evalUniPoly]
    · simp [evalUniPoly]
  have hprod : ((List.finRange n).map fun u =>
      evalUniPoly ι (x u) (if u = v then ([0, 1] : List R) else [1])).prod =
      ∏ u : Fin n, (if u = v then x v else 1) := by
    rw [← Fin.prod_ofFn]
    congr 1
    apply List.ext_getElem (by simp)
    intro i _ _; simp [h1]
  rw [hprod, Finset.prod_ite_eq']
  simp

/-- Scale an `ROABP R n w` by constant `c : R`, preserving width and ordering. -/
def ROABP.scale {R : Type} [CommRing R] {n w : Nat} (c : R) (B : ROABP R n w) : ROABP R n w where
  order := B.order
  init := fun i => c * B.init i
  layers := B.layers
  final := B.final

/-- Exact evaluation of `ROABP.scale`. -/
@[simp] theorem ROABP.evalHom_scale {R S : Type} [CommRing R] [CommRing S] {n w : Nat}
    (c : R) (B : ROABP R n w) (ι : R →+* S) (x : Fin n → S) :
    (B.scale c).evalHom ι x = ι c * B.evalHom ι x := by
  unfold ROABP.scale ROABP.evalHom ROABP.evalLayerList
  simp only [dotProduct, Matrix.vecMul, map_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hsum : (∑ i : Fin w, ι c * ι (B.init i) *
      prodMatList ((List.finRange n).map fun k =>
        evalMatPoly ι (x (B.order.posToVar k)) (B.layers k)) i j) =
      ι c * (∑ i : Fin w, ι (B.init i) *
        prodMatList ((List.finRange n).map fun k =>
          evalMatPoly ι (x (B.order.posToVar k)) (B.layers k)) i j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _; ring
  rw [hsum, mul_assoc]

private def blockVec {R : Type} {w₁ w₂ : Nat} (u₁ : Fin w₁ → R) (u₂ : Fin w₂ → R) :
    Fin (w₁ + w₂) → R := fun i =>
  if h : i.val < w₁ then u₁ ⟨i.val, h⟩ else u₂ ⟨i.val - w₁, by omega⟩

private def blockMat {R : Type} [Zero R] {w₁ w₂ : Nat}
    (A : Matrix (Fin w₁) (Fin w₁) R) (B : Matrix (Fin w₂) (Fin w₂) R) :
    Matrix (Fin (w₁ + w₂)) (Fin (w₁ + w₂)) R := fun i j =>
  if hi : i.val < w₁ then
    if hj : j.val < w₁ then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
  else
    if hj : j.val < w₁ then 0 else B ⟨i.val - w₁, by omega⟩ ⟨j.val - w₁, by omega⟩

private theorem blockMat_map {R S : Type} [CommRing R] [CommRing S] {w₁ w₂ : Nat}
    (ι : R →+* S) (A : Matrix (Fin w₁) (Fin w₁) R) (B : Matrix (Fin w₂) (Fin w₂) R) :
    (blockMat A B).map ι = blockMat (A.map ι) (B.map ι) := by
  ext i j
  dsimp only [Matrix.map_apply, blockMat]
  split_ifs <;> simp

private theorem blockMat_one {S : Type} [CommRing S] {w₁ w₂ : Nat} :
    blockMat (1 : Matrix (Fin w₁) (Fin w₁) S) (1 : Matrix (Fin w₂) (Fin w₂) S) = 1 := by
  ext i j
  dsimp only [blockMat, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i.val < w₁ <;> simp [hi]
  · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    by_cases hi : i.val < w₁ <;> by_cases hj : j.val < w₁
    · have hij1 : (⟨i.val, hi⟩ : Fin w₁) ≠ ⟨j.val, hj⟩ := fun h =>
        hne (congrArg (Fin.val : Fin w₁ → Nat) h)
      simp [hi, hj, hij, hij1]
    · simp [hi, hj, hij]
    · simp [hi, hj, hij]
    · have hij2 : (⟨i.val - w₁, by omega⟩ : Fin w₂) ≠ ⟨j.val - w₁, by omega⟩ := fun h =>
        hne (by have := congrArg (Fin.val : Fin w₂ → Nat) h; dsimp at this; omega)
      simp [hi, hj, hij, hij2]

private theorem sum_fin_add {M : Type} [AddCommMonoid M] {w₁ w₂ : Nat} (f : Fin (w₁ + w₂) → M) :
    (∑ k : Fin (w₁ + w₂), f k) =
      (∑ k : Fin w₁, f ⟨k.val, by omega⟩) + (∑ k : Fin w₂, f ⟨w₁ + k.val, by omega⟩) := by
  let e : Fin w₁ ⊕ Fin w₂ ≃ Fin (w₁ + w₂) :=
    { toFun := Sum.elim (fun k => ⟨k.val, by omega⟩) (fun k => ⟨w₁ + k.val, by omega⟩)
      invFun := fun k => if h : k.val < w₁ then Sum.inl ⟨k.val, h⟩ else Sum.inr ⟨k.val - w₁, by omega⟩
      left_inv := fun s => by
        cases s with
        | inl a => simp [a.isLt]
        | inr b =>
            have hnot : ¬ (w₁ + b.val < w₁) := by omega
            simp [hnot]
      right_inv := fun k => by
        by_cases h : k.val < w₁
        · simp [h]
        · apply Fin.ext; simp [h]; omega }
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
  rfl

private theorem blockMat_mul {S : Type} [CommRing S] {w₁ w₂ : Nat}
    (A₁ A₂ : Matrix (Fin w₁) (Fin w₁) S) (B₁ B₂ : Matrix (Fin w₂) (Fin w₂) S) :
    blockMat A₁ B₁ * blockMat A₂ B₂ = blockMat (A₁ * A₂) (B₁ * B₂) := by
  ext i j
  dsimp only [Matrix.mul_apply, blockMat]
  rw [sum_fin_add]
  have hk_lt : ∀ k : Fin w₁, k.val < w₁ := fun k => k.isLt
  have hw_not : ∀ k : Fin w₂, ¬ (w₁ + k.val < w₁) := fun k => by omega
  by_cases hi : i.val < w₁ <;> by_cases hj : j.val < w₁
  · simp only [hi, hj, ↓reduceDIte, hk_lt, hw_not, Fin.eta]
    have h1 : (∑ k : Fin w₁, A₁ ⟨i.val, hi⟩ k * A₂ k ⟨j.val, hj⟩) =
        (∑ k : Fin w₁, A₁ ⟨i.val, hi⟩ k * A₂ k ⟨j.val, hj⟩) := rfl
    simp [h1]
  · simp only [hi, hj, ↓reduceDIte, hk_lt, hw_not]
    simp
  · simp only [hi, hj, ↓reduceDIte, hk_lt, hw_not]
    simp
  · simp only [hi, hj, ↓reduceDIte, hk_lt, hw_not, Nat.add_sub_cancel_left, Fin.eta]
    simp

private theorem vecMul_blockMat_dot {S : Type} [CommRing S] {w₁ w₂ : Nat}
    (u₁ : Fin w₁ → S) (u₂ : Fin w₂ → S)
    (A : Matrix (Fin w₁) (Fin w₁) S) (B : Matrix (Fin w₂) (Fin w₂) S)
    (v₁ : Fin w₁ → S) (v₂ : Fin w₂ → S) :
    (vecMul (blockVec u₁ u₂) (blockMat A B)) ⬝ᵥ (blockVec v₁ v₂) =
      (vecMul u₁ A) ⬝ᵥ v₁ + (vecMul u₂ B) ⬝ᵥ v₂ := by
  simp only [dotProduct, Matrix.vecMul]
  rw [sum_fin_add]
  have hi_lt : ∀ i : Fin w₁, i.val < w₁ := fun i => i.isLt
  have hw_not : ∀ i : Fin w₂, ¬ (w₁ + i.val < w₁) := fun i => by omega
  congr 1
  · apply Finset.sum_congr rfl; intro j _
    simp only [blockVec, j.isLt, ↓reduceDIte, sum_fin_add, blockMat, hi_lt, hw_not, Fin.eta]
    simp
  · apply Finset.sum_congr rfl; intro j _
    have hnotj : ¬ (w₁ + j.val < w₁) := by omega
    simp only [blockVec, hnotj, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta, sum_fin_add,
      blockMat, hi_lt, hw_not]
    simp

private def matPolyBlockDiag {R : Type} [Zero R] {w₁ w₂ : Nat} :
    MatPoly R w₁ → MatPoly R w₂ → MatPoly R (w₁ + w₂)
  | [], [] => []
  | A :: As, [] => blockMat A 0 :: matPolyBlockDiag As []
  | [], B :: Bs => blockMat 0 B :: matPolyBlockDiag [] Bs
  | A :: As, B :: Bs => blockMat A B :: matPolyBlockDiag As Bs

private theorem evalMatPoly_blockDiag {R S : Type} [CommRing R] [CommRing S] {w₁ w₂ : Nat}
    (ι : R →+* S) (s : S) :
    ∀ (ps : MatPoly R w₁) (qs : MatPoly R w₂),
      evalMatPoly ι s (matPolyBlockDiag ps qs) =
        blockMat (evalMatPoly ι s ps) (evalMatPoly ι s qs)
  | [], [] => by
      ext i j
      simp [matPolyBlockDiag, evalMatPoly, blockMat]
  | A :: As, [] => by
      have ih := evalMatPoly_blockDiag (w₂ := w₂) ι s As []
      simp only [matPolyBlockDiag, evalMatPoly] at ih ⊢
      rw [ih, blockMat_map]
      ext i j
      dsimp only [blockMat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
      split_ifs <;> simp
  | [], B :: Bs => by
      have ih := evalMatPoly_blockDiag (w₁ := w₁) ι s [] Bs
      simp only [matPolyBlockDiag, evalMatPoly] at ih ⊢
      rw [ih, blockMat_map]
      ext i j
      dsimp only [blockMat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
      split_ifs <;> simp
  | A :: As, B :: Bs => by
      have ih := evalMatPoly_blockDiag ι s As Bs
      simp only [matPolyBlockDiag, evalMatPoly] at ih ⊢
      rw [ih, blockMat_map]
      ext i j
      dsimp only [blockMat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      split_ifs <;> simp

private theorem matPolyBlockDiag_length_le {R : Type} [Zero R] {w₁ w₂ : Nat} :
    ∀ (ps : MatPoly R w₁) (qs : MatPoly R w₂),
      (matPolyBlockDiag ps qs).length ≤ max ps.length qs.length
  | [], [] => by simp [matPolyBlockDiag]
  | A :: As, [] => by
      have ih := matPolyBlockDiag_length_le (w₂ := w₂) As []
      simp [matPolyBlockDiag] at ih ⊢; omega
  | [], B :: Bs => by
      have ih := matPolyBlockDiag_length_le (w₁ := w₁) [] Bs
      simp [matPolyBlockDiag] at ih ⊢; omega
  | A :: As, B :: Bs => by
      have ih := matPolyBlockDiag_length_le As Bs
      simp [matPolyBlockDiag] at ih ⊢; omega

/-- Block-diagonal sum of two `ROABP`s sharing the same variable ordering `B₁.order = B₂.order`,
achieving width `w₁ + w₂`. -/
def ROABP.add {R : Type} [Zero R] {n w₁ w₂ : Nat}
    (B₁ : ROABP R n w₁) (B₂ : ROABP R n w₂) (_hord : B₁.order = B₂.order) :
    ROABP R n (w₁ + w₂) where
  order := B₁.order
  init := blockVec B₁.init B₂.init
  layers := fun k => matPolyBlockDiag (B₁.layers k) (B₂.layers k)
  final := blockVec B₁.final B₂.final

/-- Exact evaluation of `ROABP.add`. -/
@[simp] theorem ROABP.evalHom_add {R S : Type} [CommRing R] [CommRing S] {n w₁ w₂ : Nat}
    (B₁ : ROABP R n w₁) (B₂ : ROABP R n w₂) (hord : B₁.order = B₂.order)
    (ι : R →+* S) (x : Fin n → S) :
    (B₁.add B₂ hord).evalHom ι x = B₁.evalHom ι x + B₂.evalHom ι x := by
  have hprod : ∀ ks : List (Fin n),
      (B₁.add B₂ hord).evalLayerList ι x ks =
        blockMat (B₁.evalLayerList ι x ks) (B₂.evalLayerList ι x ks) := by
    intro ks
    induction ks with
    | nil =>
        simp only [ROABP.evalLayerList, List.map_nil, prodMatList]
        exact blockMat_one.symm
    | cons k ks ih =>
        simp only [ROABP.evalLayerList, List.map_cons, prodMatList] at ih ⊢
        rw [ih]
        dsimp only [ROABP.add]
        rw [evalMatPoly_blockDiag, hord, blockMat_mul]
  unfold ROABP.evalHom
  rw [hprod]
  dsimp only [ROABP.add]
  have hinit : (fun i => ι (blockVec B₁.init B₂.init i)) =
      blockVec (fun i => ι (B₁.init i)) (fun i => ι (B₂.init i)) := by
    ext i; dsimp only [blockVec]; split_ifs <;> rfl
  have hfin : (fun j => ι (blockVec B₁.final B₂.final j)) =
      blockVec (fun j => ι (B₁.final j)) (fun j => ι (B₂.final j)) := by
    ext j; dsimp only [blockVec]; split_ifs <;> rfl
  rw [hinit, hfin, vecMul_blockMat_dot]

/-- Layer degree bound of `ROABP.add`. -/
theorem ROABP.maxLayerLen_add_le {R : Type} [Zero R] {n w₁ w₂ : Nat}
    (B₁ : ROABP R n w₁) (B₂ : ROABP R n w₂) (hord : B₁.order = B₂.order) :
    (B₁.add B₂ hord).maxLayerLen ≤ max B₁.maxLayerLen B₂.maxLayerLen := by
  unfold ROABP.maxLayerLen
  have hfold : ∀ (ks : List (Fin n)) (f : Fin n → Nat) (M : Nat),
      (∀ k ∈ ks, f k ≤ M) → (ks.map f).foldr max 0 ≤ M := by
    intro ks f M hM
    induction ks with
    | nil => simp
    | cons k ks ih =>
        simp only [List.map_cons, List.foldr_cons]
        exact max_le (hM k List.mem_cons_self)
          (ih fun u hu => hM u (List.mem_cons_of_mem k hu))
  refine hfold (List.finRange n) _ _ fun k _ => ?_
  exact le_trans (matPolyBlockDiag_length_le (B₁.layers k) (B₂.layers k))
    (max_le (le_trans (B₁.layerLen_le_maxLayerLen k) (le_max_left _ _))
            (le_trans (B₂.layerLen_le_maxLayerLen k) (le_max_right _ _)))

private def kronIdxLeft {w₁ w₂ : Nat} (i : Fin (w₁ * w₂)) : Fin w₁ :=
  ⟨i.val / w₂, Nat.div_lt_of_lt_mul (Nat.mul_comm w₁ w₂ ▸ i.isLt)⟩

private def kronIdxRight {w₁ w₂ : Nat} (i : Fin (w₁ * w₂)) : Fin w₂ :=
  ⟨i.val % w₂, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun h => by
    subst h; exact Nat.not_lt_zero _ i.isLt))⟩

private def kronEquiv (w₁ w₂ : Nat) : Fin w₁ × Fin w₂ ≃ Fin (w₁ * w₂) where
  toFun p := ⟨p.1.val * w₂ + p.2.val, by
    have h1 : p.1.val + 1 ≤ w₁ := p.1.isLt
    have h2 : p.2.val < w₂ := p.2.isLt
    calc p.1.val * w₂ + p.2.val < p.1.val * w₂ + w₂ := Nat.add_lt_add_left h2 _
      _ = (p.1.val + 1) * w₂ := by ring
      _ ≤ w₁ * w₂ := Nat.mul_le_mul_right w₂ h1⟩
  invFun i := (kronIdxLeft i, kronIdxRight i)
  left_inv p := by
    have hw₂ : 0 < w₂ := lt_of_le_of_lt (Nat.zero_le _) p.2.isLt
    ext
    · dsimp only [kronIdxLeft]
      rw [Nat.mul_comm p.1.val w₂, Nat.mul_add_div hw₂, Nat.div_eq_of_lt p.2.isLt, Nat.add_zero]
    · dsimp only [kronIdxRight]
      rw [Nat.mul_comm p.1.val w₂, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  right_inv i := by
    apply Fin.ext
    dsimp only [kronIdxLeft, kronIdxRight]
    rw [Nat.mul_comm (i.val / w₂) w₂, Nat.div_add_mod]

private def kronVec {S : Type} [Mul S] {w₁ w₂ : Nat}
    (u₁ : Fin w₁ → S) (u₂ : Fin w₂ → S) : Fin (w₁ * w₂) → S :=
  fun i => u₁ (kronIdxLeft i) * u₂ (kronIdxRight i)

private def kronMat {S : Type} [Mul S] {w₁ w₂ : Nat}
    (A : Matrix (Fin w₁) (Fin w₁) S) (B : Matrix (Fin w₂) (Fin w₂) S) :
    Matrix (Fin (w₁ * w₂)) (Fin (w₁ * w₂)) S :=
  fun i j => A (kronIdxLeft i) (kronIdxLeft j) * B (kronIdxRight i) (kronIdxRight j)

private theorem kronMat_map {R S : Type} [CommRing R] [CommRing S] {w₁ w₂ : Nat}
    (ι : R →+* S) (A : Matrix (Fin w₁) (Fin w₁) R) (B : Matrix (Fin w₂) (Fin w₂) R) :
    (kronMat A B).map ι = kronMat (A.map ι) (B.map ι) := by
  ext i j
  simp [kronMat, map_mul]

private theorem kronMat_one {S : Type} [CommRing S] {w₁ w₂ : Nat} :
    kronMat (1 : Matrix (Fin w₁) (Fin w₁) S) (1 : Matrix (Fin w₂) (Fin w₂) S) = 1 := by
  ext i j
  dsimp only [kronMat, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : kronIdxLeft i ≠ kronIdxLeft j ∨ kronIdxRight i ≠ kronIdxRight j := by
      by_contra hboth
      push Not at hboth
      apply hij
      have h1 := (kronEquiv w₁ w₂).right_inv i
      have h2 := (kronEquiv w₁ w₂).right_inv j
      rw [← h1, ← h2]
      exact congrArg (kronEquiv w₁ w₂) (Prod.ext hboth.1 hboth.2)
    rcases hne with hl | hr
    · simp [hij, hl]
    · simp [hij, hr]

private theorem sum_fin_mul {M : Type} [AddCommMonoid M] {w₁ w₂ : Nat} (f : Fin (w₁ * w₂) → M) :
    (∑ k : Fin (w₁ * w₂), f k) =
      ∑ a : Fin w₁, ∑ b : Fin w₂, f (kronEquiv w₁ w₂ (a, b)) := by
  rw [← Equiv.sum_comp (kronEquiv w₁ w₂), Fintype.sum_prod_type]

private theorem kronMat_mul {S : Type} [CommRing S] {w₁ w₂ : Nat}
    (A₁ A₂ : Matrix (Fin w₁) (Fin w₁) S) (B₁ B₂ : Matrix (Fin w₂) (Fin w₂) S) :
    kronMat A₁ B₁ * kronMat A₂ B₂ = kronMat (A₁ * A₂) (B₁ * B₂) := by
  ext i j
  dsimp only [Matrix.mul_apply, kronMat]
  rw [sum_fin_mul]
  have hterm : ∀ (a : Fin w₁) (b : Fin w₂),
      (A₁ (kronIdxLeft i) (kronIdxLeft (kronEquiv w₁ w₂ (a, b))) *
        B₁ (kronIdxRight i) (kronIdxRight (kronEquiv w₁ w₂ (a, b)))) *
      (A₂ (kronIdxLeft (kronEquiv w₁ w₂ (a, b))) (kronIdxLeft j) *
        B₂ (kronIdxRight (kronEquiv w₁ w₂ (a, b))) (kronIdxRight j)) =
      (A₁ (kronIdxLeft i) a * A₂ a (kronIdxLeft j)) *
        (B₁ (kronIdxRight i) b * B₂ b (kronIdxRight j)) := by
    intro a b
    have hinv := (kronEquiv w₁ w₂).left_inv (a, b)
    have hL : kronIdxLeft (kronEquiv w₁ w₂ (a, b)) = a := congrArg Prod.fst hinv
    have hR : kronIdxRight (kronEquiv w₁ w₂ (a, b)) = b := congrArg Prod.snd hinv
    rw [hL, hR]
    ring
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]

private theorem vecMul_kronMat_dot {S : Type} [CommRing S] {w₁ w₂ : Nat}
    (u₁ : Fin w₁ → S) (u₂ : Fin w₂ → S)
    (A : Matrix (Fin w₁) (Fin w₁) S) (B : Matrix (Fin w₂) (Fin w₂) S)
    (v₁ : Fin w₁ → S) (v₂ : Fin w₂ → S) :
    (vecMul (kronVec u₁ u₂) (kronMat A B)) ⬝ᵥ (kronVec v₁ v₂) =
      ((vecMul u₁ A) ⬝ᵥ v₁) * ((vecMul u₂ B) ⬝ᵥ v₂) := by
  have hvec : vecMul (kronVec u₁ u₂) (kronMat A B) = kronVec (vecMul u₁ A) (vecMul u₂ B) := by
    ext j
    dsimp only [Matrix.vecMul, dotProduct, kronVec, kronMat]
    rw [sum_fin_mul]
    have hterm : ∀ (a : Fin w₁) (b : Fin w₂),
        (u₁ (kronIdxLeft (kronEquiv w₁ w₂ (a, b))) * u₂ (kronIdxRight (kronEquiv w₁ w₂ (a, b)))) *
        (A (kronIdxLeft (kronEquiv w₁ w₂ (a, b))) (kronIdxLeft j) *
          B (kronIdxRight (kronEquiv w₁ w₂ (a, b))) (kronIdxRight j)) =
        (u₁ a * A a (kronIdxLeft j)) * (u₂ b * B b (kronIdxRight j)) := by
      intro a b
      have hinv := (kronEquiv w₁ w₂).left_inv (a, b)
      have hL : kronIdxLeft (kronEquiv w₁ w₂ (a, b)) = a := congrArg Prod.fst hinv
      have hR : kronIdxRight (kronEquiv w₁ w₂ (a, b)) = b := congrArg Prod.snd hinv
      rw [hL, hR]
      ring
    simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hvec]
  dsimp only [dotProduct, kronVec]
  rw [sum_fin_mul]
  have hterm2 : ∀ (a : Fin w₁) (b : Fin w₂),
      (vecMul u₁ A (kronIdxLeft (kronEquiv w₁ w₂ (a, b))) *
        vecMul u₂ B (kronIdxRight (kronEquiv w₁ w₂ (a, b)))) *
      (v₁ (kronIdxLeft (kronEquiv w₁ w₂ (a, b))) *
        v₂ (kronIdxRight (kronEquiv w₁ w₂ (a, b)))) =
      (vecMul u₁ A a * v₁ a) * (vecMul u₂ B b * v₂ b) := by
    intro a b
    have hinv := (kronEquiv w₁ w₂).left_inv (a, b)
    have hL : kronIdxLeft (kronEquiv w₁ w₂ (a, b)) = a := congrArg Prod.fst hinv
    have hR : kronIdxRight (kronEquiv w₁ w₂ (a, b)) = b := congrArg Prod.snd hinv
    rw [hL, hR]
    ring
  simp_rw [hterm2, ← Finset.mul_sum, ← Finset.sum_mul]

private def matPolyKronScalar {R : Type} [CommRing R] {w₁ w₂ : Nat}
    (A : Matrix (Fin w₁) (Fin w₁) R) : MatPoly R w₂ → MatPoly R (w₁ * w₂)
  | [] => []
  | B :: Bs => kronMat A B :: matPolyKronScalar A Bs

private theorem evalMatPoly_kronScalar {R S : Type} [CommRing R] [CommRing S] {w₁ w₂ : Nat}
    (ι : R →+* S) (s : S) (A : Matrix (Fin w₁) (Fin w₁) R) :
    ∀ Bs : MatPoly R w₂,
      evalMatPoly ι s (matPolyKronScalar A Bs) = kronMat (A.map ι) (evalMatPoly ι s Bs)
  | [] => by
      ext i j; simp [matPolyKronScalar, evalMatPoly, kronMat]
  | B :: Bs => by
      have ih := evalMatPoly_kronScalar ι s A Bs
      simp only [matPolyKronScalar, evalMatPoly] at ih ⊢
      rw [ih, kronMat_map]
      ext i j
      simp [kronMat, smul_eq_mul]
      ring

private def matPolyShift {R : Type} [Zero R] {w : Nat} (mp : MatPoly R w) : MatPoly R w :=
  0 :: mp

private theorem evalMatPoly_shift {R S : Type} [CommRing R] [CommRing S] {w : Nat}
    (ι : R →+* S) (s : S) (mp : MatPoly R w) :
    evalMatPoly ι s (matPolyShift mp) = s • evalMatPoly ι s mp := by
  ext i j
  simp [matPolyShift, evalMatPoly]

private def matPolyKron {R : Type} [CommRing R] {w₁ w₂ : Nat} :
    MatPoly R w₁ → MatPoly R w₂ → MatPoly R (w₁ * w₂)
  | [], _ => []
  | A :: As, Bs => matPolyAdd (matPolyKronScalar A Bs) (matPolyShift (matPolyKron As Bs))

private theorem evalMatPoly_kron {R S : Type} [CommRing R] [CommRing S] {w₁ w₂ : Nat}
    (ι : R →+* S) (s : S) (ps : MatPoly R w₁) (qs : MatPoly R w₂) :
    evalMatPoly ι s (matPolyKron ps qs) = kronMat (evalMatPoly ι s ps) (evalMatPoly ι s qs) := by
  induction ps with
  | nil =>
      ext i j; simp [matPolyKron, evalMatPoly, kronMat]
  | cons A As ih =>
      rw [matPolyKron, evalMatPoly_matPolyAdd, evalMatPoly_kronScalar, evalMatPoly_shift, ih,
        evalMatPoly]
      ext i j
      simp [kronMat, smul_eq_mul]
      ring

private theorem matPolyKronScalar_length {R : Type} [CommRing R] {w₁ w₂ : Nat}
    (A : Matrix (Fin w₁) (Fin w₁) R) :
    ∀ qs : MatPoly R w₂, (matPolyKronScalar A qs).length = qs.length
  | [] => rfl
  | _ :: qs => by simp [matPolyKronScalar, matPolyKronScalar_length A qs]

private theorem matPolyKron_length_le {R : Type} [CommRing R] {w₁ w₂ : Nat} :
    ∀ (ps : MatPoly R w₁) (qs : MatPoly R w₂),
      (matPolyKron ps qs).length ≤ ps.length + qs.length
  | [], qs => by simp [matPolyKron]
  | A :: As, qs => by
      have ih := matPolyKron_length_le As qs
      have hsc : (matPolyKronScalar A qs).length = qs.length := matPolyKronScalar_length A qs
      have hadd := matPolyAdd_length_le (matPolyKronScalar A qs) (matPolyShift (matPolyKron As qs))
      rw [matPolyKron]
      have hsh : (matPolyShift (matPolyKron As qs)).length = (matPolyKron As qs).length + 1 := rfl
      rw [hsc, hsh] at hadd
      simp only [List.length_cons] at ih ⊢
      omega

/-- Kronecker product of two `ROABP`s sharing the same variable ordering `B₁.order = B₂.order`,
computing `B₁ * B₂` in width `w₁ * w₂`. -/
def ROABP.mul {R : Type} [CommRing R] {n w₁ w₂ : Nat}
    (B₁ : ROABP R n w₁) (B₂ : ROABP R n w₂) (_hord : B₁.order = B₂.order) :
    ROABP R n (w₁ * w₂) where
  order := B₁.order
  init := kronVec B₁.init B₂.init
  layers := fun k => matPolyKron (B₁.layers k) (B₂.layers k)
  final := kronVec B₁.final B₂.final

/-- Exact evaluation of `ROABP.mul`. -/
@[simp] theorem ROABP.evalHom_mul {R S : Type} [CommRing R] [CommRing S] {n w₁ w₂ : Nat}
    (B₁ : ROABP R n w₁) (B₂ : ROABP R n w₂) (hord : B₁.order = B₂.order)
    (ι : R →+* S) (x : Fin n → S) :
    (B₁.mul B₂ hord).evalHom ι x = B₁.evalHom ι x * B₂.evalHom ι x := by
  have hprod : ∀ ks : List (Fin n),
      (B₁.mul B₂ hord).evalLayerList ι x ks =
        kronMat (B₁.evalLayerList ι x ks) (B₂.evalLayerList ι x ks) := by
    intro ks
    induction ks with
    | nil =>
        simp only [ROABP.evalLayerList, List.map_nil, prodMatList]
        exact kronMat_one.symm
    | cons k ks ih =>
        simp only [ROABP.evalLayerList, List.map_cons, prodMatList] at ih ⊢
        rw [ih]
        dsimp only [ROABP.mul]
        rw [evalMatPoly_kron, hord, kronMat_mul]
  unfold ROABP.evalHom
  rw [hprod]
  dsimp only [ROABP.mul]
  have hinit : (fun i => ι (kronVec B₁.init B₂.init i)) =
      kronVec (fun i => ι (B₁.init i)) (fun i => ι (B₂.init i)) := by
    ext i; simp [kronVec, map_mul]
  have hfin : (fun j => ι (kronVec B₁.final B₂.final j)) =
      kronVec (fun j => ι (B₁.final j)) (fun j => ι (B₂.final j)) := by
    ext j; simp [kronVec, map_mul]
  rw [hinit, hfin, vecMul_kronMat_dot]

/-- Layer degree bound of `ROABP.mul`. -/
theorem ROABP.maxLayerLen_mul_le {R : Type} [CommRing R] {n w₁ w₂ : Nat}
    (B₁ : ROABP R n w₁) (B₂ : ROABP R n w₂) (hord : B₁.order = B₂.order) :
    (B₁.mul B₂ hord).maxLayerLen ≤ B₁.maxLayerLen + B₂.maxLayerLen := by
  unfold ROABP.maxLayerLen
  have hfold : ∀ (ks : List (Fin n)) (f : Fin n → Nat) (M : Nat),
      (∀ k ∈ ks, f k ≤ M) → (ks.map f).foldr max 0 ≤ M := by
    intro ks f M hM
    induction ks with
    | nil => simp
    | cons k ks ih =>
        simp only [List.map_cons, List.foldr_cons]
        exact max_le (hM k List.mem_cons_self)
          (ih fun u hu => hM u (List.mem_cons_of_mem k hu))
  refine hfold (List.finRange n) _ _ fun k _ => ?_
  exact le_trans (matPolyKron_length_le (B₁.layers k) (B₂.layers k))
    (Nat.add_le_add (B₁.layerLen_le_maxLayerLen k) (B₂.layerLen_le_maxLayerLen k))

/-- Sum a list of `ROABP R n w₀`s (with identical width `w₀` and ordering `σ`), yielding width
`max 1 (xs.length * w₀)`. -/
def roabpListSumFixed (R : Type) [CommRing R] {n w₀ : Nat} (σ : VarOrder n) :
    (xs : List (ROABP R n w₀)) → (∀ B ∈ xs, B.order = σ) →
    Σ w, { B : ROABP R n w // B.order = σ ∧ w ≤ xs.length * w₀ + 1 }
  | [], _ => ⟨1, ⟨ROABP.const R σ 0, rfl, by omega⟩⟩
  | B :: Bs, h =>
      let rest := roabpListSumFixed R σ Bs (fun C hC => h C (List.mem_cons_of_mem B hC))
      have hB : B.order = σ := h B List.mem_cons_self
      ⟨w₀ + rest.1, ⟨B.add rest.2.1 (hB.trans rest.2.2.1.symm), hB, by
        have hlen := rest.2.2.2
        simp only [List.length_cons, Nat.succ_mul]
        omega⟩⟩

/-- Exact evaluation of `roabpListSumFixed`. -/
theorem roabpListSumFixed_evalHom {R S : Type} [CommRing R] [CommRing S] {n w₀ : Nat}
    (σ : VarOrder n) (xs : List (ROABP R n w₀)) (h : ∀ B ∈ xs, B.order = σ)
    (ι : R →+* S) (x : Fin n → S) :
    (roabpListSumFixed R σ xs h).2.1.evalHom ι x = (xs.map fun B => B.evalHom ι x).sum := by
  induction xs with
  | nil => simp [roabpListSumFixed]
  | cons B Bs ih =>
      dsimp only [roabpListSumFixed]
      rw [ROABP.evalHom_add, ih, List.map_cons, List.sum_cons]

private def monomialCoeffs {R : Type} [CommRing R] {n : Nat} (m : AlgMonomial n) : Fin n → List R :=
  fun v =>
    let deg := m.count v
    List.replicate deg 0 ++ [1]

private theorem evalUniPoly_replicate_zero_one {R S : Type} [CommRing R] [CommRing S]
    (ι : R →+* S) (s : S) :
    ∀ k : Nat, evalUniPoly ι s (List.replicate k 0 ++ [1]) = s ^ k
  | 0 => by simp [evalUniPoly]
  | k + 1 => by
      rw [List.replicate_succ, List.cons_append, evalUniPoly,
        evalUniPoly_replicate_zero_one ι s k, map_zero, zero_add, pow_succ']

private theorem list_prod_pow_count {S : Type} [CommRing S] {n : Nat}
    (x : Fin n → S) :
    ∀ m : List (Fin n),
      (m.map x).prod = ((List.finRange n).map fun v => x v ^ m.count v).prod
  | [] => by
      simp only [List.map_nil, List.prod_nil, List.count_nil]
      symm
      apply List.prod_eq_one
      intro u hu
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hu
      simp
  | v :: vs => by
      rw [List.map_cons, List.prod_cons, list_prod_pow_count x vs]
      have hsplit : ∀ (us : List (Fin n)) (hv : us.Nodup),
          (us.map fun u => x u ^ (v :: vs).count u).prod =
          (if v ∈ us then x v else 1) * (us.map fun u => x u ^ vs.count u).prod := by
        intro us hnd
        induction us with
        | nil => simp
        | cons u us ihu =>
            rw [List.nodup_cons] at hnd
            rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ihu hnd.2]
            by_cases huv : u = v
            · subst huv
              simp [pow_succ', hnd.1, mul_assoc]
            · simp [Ne.symm huv, mul_left_comm]
      rw [hsplit (List.finRange n) (List.nodup_finRange n)]
      simp

/-- Compile any `SparsePoly R n` into an `ROABP R n _` under **any** variable ordering `σ`,
with width at most `p.length + 1`. -/
def sparsePolyToROABP (R : Type) [CommRing R] {n : Nat} (σ : VarOrder n) (p : SparsePoly R n) :
    Σ w, { B : ROABP R n w // B.order = σ ∧ w ≤ p.length + 1 ∧
      B.maxLayerLen ≤ p.symbolSize + 1 } :=
  let terms : List (ROABP R n 1) :=
    p.map fun (c, m) => (ROABP.univarProd R σ (monomialCoeffs m)).scale c
  let res := roabpListSumFixed R σ terms (fun B hB => by
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hB
    rfl)
  ⟨res.1, ⟨res.2.1, res.2.2.1, by
    simpa [terms, List.length_map, Nat.mul_one] using res.2.2.2, by
    -- Each term has layer lengths ≤ m.length + 1 ≤ p.symbolSize + 1; max over block-diag preserves bound.
    have hdeg_terms : ∀ B ∈ terms, B.maxLayerLen ≤ p.symbolSize + 1 := by
      intro B hB
      obtain ⟨⟨c, m⟩, hmem, rfl⟩ := List.mem_map.mp hB
      have hm_le : m.length ≤ p.symbolSize := by
        have hsum : ∀ ts : SparsePoly R n, (c, m) ∈ ts → m.length ≤ SparsePoly.symbolSize ts := by
          intro ts hts
          induction ts with
          | nil => nomatch hts
          | cons hd tl ih =>
              rcases List.mem_cons.mp hts with heq | htl
              · subst heq
                simp only [SparsePoly.symbolSize, List.map_cons, List.sum_cons]
                omega
              · unfold SparsePoly.symbolSize at ih ⊢
                simp only [List.map_cons, List.sum_cons]
                have := ih htl
                omega
        exact hsum p hmem
      unfold ROABP.maxLayerLen ROABP.scale ROABP.univarProd
      have hfold : ∀ (ks : List (Fin n)) (f : Fin n → Nat) (M : Nat),
          (∀ k ∈ ks, f k ≤ M) → (ks.map f).foldr max 0 ≤ M := by
        intro ks f M hM
        induction ks with
        | nil => simp
        | cons k ks ih =>
            simp only [List.map_cons, List.foldr_cons]
            exact max_le (hM k List.mem_cons_self)
              (ih fun u hu => hM u (List.mem_cons_of_mem k hu))
      refine hfold (List.finRange n) _ _ fun k _ => ?_
      have hlen_coeff : ((monomialCoeffs (R := R) m (σ.posToVar k)).map
          (fun a (_ _ : Fin 1) => a)).length = m.count (σ.posToVar k) + 1 := by
        simp [monomialCoeffs]
      have hcnt : m.count (σ.posToVar k) ≤ m.length := List.count_le_length
      change ((monomialCoeffs (R := R) m (σ.posToVar k)).map
        (fun a (_ _ : Fin 1) => a)).length ≤ p.symbolSize + 1
      omega
    have hgen : ∀ (xs : List (ROABP R n 1)) (hx : ∀ B ∈ xs, B.order = σ),
        (∀ B ∈ xs, B.maxLayerLen ≤ p.symbolSize + 1) →
        (roabpListSumFixed R σ xs hx).2.1.maxLayerLen ≤ p.symbolSize + 1 := by
      intro xs hx hxs
      induction xs with
      | nil =>
          dsimp only [roabpListSumFixed]
          unfold ROABP.maxLayerLen ROABP.const
          have hfold : ∀ (ks : List (Fin n)),
              (ks.map fun _ : Fin n => ([1] : MatPoly R 1).length).foldr max 0 ≤ p.symbolSize + 1 := by
            intro ks
            induction ks with
            | nil => simp
            | cons _ ks ihk =>
                simp only [List.map_cons, List.foldr_cons, List.length_singleton]
                exact max_le (by omega) ihk
          exact hfold (List.finRange n)
      | cons B Bs ih =>
          dsimp only [roabpListSumFixed]
          refine le_trans (ROABP.maxLayerLen_add_le B _ _) (max_le ?_ ?_)
          · exact hxs B List.mem_cons_self
          · exact ih _ (fun C hC => hxs C (List.mem_cons_of_mem B hC))
    exact hgen terms _ hdeg_terms⟩⟩

/-- Semantic correctness of `sparsePolyToROABP`: evaluates identically to `SparsePoly.evalHom`. -/
theorem sparsePolyToROABP_evalHom {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (σ : VarOrder n) (p : SparsePoly R n) (ι : R →+* S) (x : Fin n → S) :
    (sparsePolyToROABP R σ p).2.1.evalHom ι x = SparsePoly.evalHom ι p x := by
  unfold sparsePolyToROABP
  dsimp only
  rw [roabpListSumFixed_evalHom, List.map_map]
  unfold SparsePoly.evalHom
  congr 1
  apply List.map_congr_left
  rintro ⟨c, m⟩ _
  dsimp only [Function.comp_def]
  rw [ROABP.evalHom_scale, ROABP.evalHom_univarProd]
  congr 1
  rw [list_prod_pow_count x m]
  congr 1
  apply List.map_congr_left
  intro v _
  exact evalUniPoly_replicate_zero_one ι (x v) (m.count v)

/-- Restrict an `ROABP R n w` onto an order-preserving subset of variables `emb : Fin m → Fin n`
while fixing all remaining variables via `fixVal : Fin n → R`, preserving exact width `w`. -/
private def prodEvalLayerRange {R : Type} [CommRing R] {n w : Nat}
    (B : ROABP R n w) (fixVal : Fin n → R) (lo hi : Nat) : Matrix (Fin w) (Fin w) R :=
  B.evalLayerList (RingHom.id R) fixVal
    (((List.finRange n).drop lo).take (hi - lo))

private theorem prodEvalLayerRange_split {R : Type} [CommRing R] {n w : Nat}
    (B : ROABP R n w) (fixVal : Fin n → R) {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) :
    prodEvalLayerRange B fixVal a c =
      prodEvalLayerRange B fixVal a b * prodEvalLayerRange B fixVal b c := by
  unfold prodEvalLayerRange ROABP.evalLayerList
  have hlen : (List.finRange n).length = n := List.length_finRange
  have htake_split : ((List.finRange n).drop a).take (c - a) =
      ((List.finRange n).drop a).take (b - a) ++
        (((List.finRange n).drop a).drop (b - a)).take (c - b) := by
    have h1 := (List.take_append_drop (b - a) (((List.finRange n).drop a).take (c - a))).symm
    have hmin : min (b - a) (c - a) = b - a := Nat.min_eq_left (by omega)
    rw [List.take_take, hmin, List.drop_take] at h1
    have hsub : c - a - (b - a) = c - b := by omega
    rw [hsub] at h1
    exact h1
  rw [htake_split, List.drop_drop, show a + (b - a) = b by omega, List.map_append,
    prodMatList_append]

private theorem prodEvalLayerRange_eq_evalLayer {R S : Type} [CommRing R] [CommRing S] {n w : Nat}
    (B : ROABP R n w) (fixVal : Fin n → R) (ι : R →+* S) (x : Fin n → S)
    {lo hi : Nat} (_hhi : hi ≤ n)
    (hx : ∀ k : Fin n, lo ≤ k.val → k.val < hi →
      x (B.order.posToVar k) = ι (fixVal (B.order.posToVar k))) :
    (prodEvalLayerRange B fixVal lo hi).map ι =
      B.evalLayerList ι x (((List.finRange n).drop lo).take (hi - lo)) := by
  unfold prodEvalLayerRange ROABP.evalLayerList
  rw [map_prodMatList, List.map_map]
  congr 1
  apply List.map_congr_left
  intro k hk
  have hmem_drop := List.mem_of_mem_take hk
  have hlo : lo ≤ k.val := by
    obtain ⟨i, _, hi_eq⟩ := List.mem_iff_getElem.mp hmem_drop
    simp only [List.getElem_drop, List.getElem_finRange] at hi_eq
    have := congrArg Fin.val hi_eq
    dsimp at this; omega
  have hlt_hi : k.val < hi := by
    obtain ⟨i, hi_len, hi_eq⟩ := List.mem_iff_getElem.mp hk
    have hi_sub : i < hi - lo := by simp at hi_len; omega
    simp only [List.getElem_take, List.getElem_drop, List.getElem_finRange] at hi_eq
    have := congrArg Fin.val hi_eq
    dsimp at this; omega
  have heq_x := hx k hlo hlt_hi
  dsimp only [Function.comp_def]
  rw [map_evalMatPoly, heq_x]
  have hcomp : ι.comp (RingHom.id R) = ι := by ext r; rfl
  rw [hcomp]

/-- Order-preserving restriction of `B : ROABP R n w` onto `m` surviving variables along
strictly-increasing active positions `pos : Fin m → Fin n` (`StrictMono (fun j => (pos j).val)`),
fixing all other variables via `fixVal : Fin n → R`. -/
def ROABP.restrict {R : Type} [CommRing R] {n w m : Nat}
    (B : ROABP R n w) (subOrder : VarOrder m) (pos : Fin m → Fin n) (fixVal : Fin n → R) :
    ROABP R m w where
  order := subOrder
  init :=
    match m with
    | 0 => vecMul B.init (prodEvalLayerRange B fixVal 0 n)
    | _ + 1 => vecMul B.init (prodEvalLayerRange B fixVal 0 (pos 0).val)
  layers := fun k =>
    let p := (pos k).val
    let hi := if hk : k.val + 1 < m then (pos ⟨k.val + 1, hk⟩).val else n
    matPolyMulRight (B.layers (pos k)) (prodEvalLayerRange B fixVal (p + 1) hi)
  final := B.final

/-- Exact evaluation of `ROABP.restrict` when `pos` is strictly monotone in `VarOrder` positions
and `x` agrees with `fixVal` off the active positions. -/
theorem ROABP.evalHom_restrict {R S : Type} [CommRing R] [CommRing S] {n w m : Nat}
    (B : ROABP R n w) (subOrder : VarOrder m) (pos : Fin m → Fin n)
    (hmono : ∀ j₁ j₂ : Fin m, j₁.val < j₂.val → (pos j₁).val < (pos j₂).val)
    (fixVal : Fin n → R) (ι : R →+* S) (y : Fin m → S) (x : Fin n → S)
    (hactive : ∀ k : Fin m, x (B.order.posToVar (pos k)) = y (subOrder.posToVar k))
    (hinactive : ∀ p : Fin n, (∀ k : Fin m, pos k ≠ p) →
      x (B.order.posToVar p) = ι (fixVal (B.order.posToVar p))) :
    (B.restrict subOrder pos fixVal).evalHom ι y = B.evalHom ι x := by
  have hlayer_split : ∀ (a b : Nat) (ha : a ≤ b) (hb : b ≤ n),
      B.evalLayerList ι x (((List.finRange n).drop a).take (b - a)) =
        prodMatList (((List.finRange n).drop a).take (b - a) |>.map
          fun k => evalMatPoly ι (x (B.order.posToVar k)) (B.layers k)) := fun _ _ _ _ => rfl
  cases m with
  | zero =>
      unfold ROABP.evalHom ROABP.restrict
      dsimp only
      have hdrop0 : ((List.finRange n).drop 0).take (n - 0) = List.finRange n := by
        simp [List.take_of_length_le]
      have hnone : ∀ k : Fin n, 0 ≤ k.val → k.val < n →
          x (B.order.posToVar k) = ι (fixVal (B.order.posToVar k)) := fun k _ _ =>
        hinactive k (fun j => Fin.elim0 j)
      have hmat := prodEvalLayerRange_eq_evalLayer B fixVal ι x (le_refl n) hnone (lo := 0)
      rw [hdrop0] at hmat
      have hvec : (fun i => ι (vecMul B.init (prodEvalLayerRange B fixVal 0 n) i)) =
          vecMul (fun i => ι (B.init i)) ((prodEvalLayerRange B fixVal 0 n).map ι) := by
        ext j
        simp [Matrix.vecMul, dotProduct, map_sum, map_mul]
      rw [hvec, hmat]
      have hnil : (List.finRange 0) = [] := rfl
      simp [ROABP.evalLayerList, hnil, prodMatList]
  | succ m' =>
      let hiAt (k : Fin (m' + 1)) : Nat :=
        if hk : k.val + 1 < m' + 1 then (pos ⟨k.val + 1, hk⟩).val else n
      have hhi_le : ∀ k : Fin (m' + 1), hiAt k ≤ n := fun k => by
        dsimp only [hiAt]; split_ifs with hk
        · exact Nat.le_of_lt (pos ⟨k.val + 1, hk⟩).isLt
        · exact le_refl n
      have hp_lt_hi : ∀ k : Fin (m' + 1), (pos k).val < hiAt k := fun k => by
        dsimp only [hiAt]; split_ifs with hk
        · exact hmono k ⟨k.val + 1, hk⟩ (Nat.lt_succ_self _)
        · exact (pos k).isLt
      have hgap_inactive : ∀ (j : Fin n) (k : Fin (m' + 1)),
          (pos k).val + 1 ≤ j.val → j.val < hiAt k → ∀ r : Fin (m' + 1), pos r ≠ j := by
        intro j k hlo hhi r hr
        subst hr
        by_cases hlt : r.val ≤ k.val
        · rcases Nat.eq_or_lt_of_le hlt with heq | hlt'
          · have : r = k := Fin.ext heq; subst this; omega
          · have := hmono r k hlt'; omega
        · have hge : k.val + 1 ≤ r.val := by omega
          dsimp only [hiAt] at hhi
          split_ifs at hhi with hk
          · rcases Nat.eq_or_lt_of_le hge with heq | hlt'
            · have : (⟨k.val + 1, hk⟩ : Fin (m' + 1)) = r := Fin.ext (by dsimp; exact heq)
              subst this; omega
            · have := hmono ⟨k.val + 1, hk⟩ r hlt'; omega
          · omega
      have hhead_inactive : ∀ (j : Fin n), j.val < (pos 0).val →
          ∀ r : Fin (m' + 1), pos r ≠ j := by
        intro j hj r hr
        subst hr
        by_cases hr0 : r.val = 0
        · have : r = 0 := Fin.ext hr0; subst this; omega
        · have := hmono 0 r (Nat.pos_of_ne_zero hr0); omega
      -- Show for any suffix `t ≤ m' + 1`, the restricted suffix product equals the original range
      -- `pos ⟨t, _⟩ .. n` (or `1` when `t = m' + 1`).
      have hsuffix : ∀ (t : Nat), t ≤ m' + 1 →
          (B.restrict subOrder pos fixVal).evalLayerList ι y ((List.finRange (m' + 1)).drop t) =
            if hlt : t < m' + 1 then
              B.evalLayerList ι x (((List.finRange n).drop (pos ⟨t, hlt⟩).val).take
                (n - (pos ⟨t, hlt⟩).val))
            else 1 := by
        have hrem : ∀ d : Nat, ∀ t : Nat, t ≤ m' + 1 → m' + 1 - t = d →
            (B.restrict subOrder pos fixVal).evalLayerList ι y ((List.finRange (m' + 1)).drop t) =
              if hlt : t < m' + 1 then
                B.evalLayerList ι x (((List.finRange n).drop (pos ⟨t, hlt⟩).val).take
                  (n - (pos ⟨t, hlt⟩).val))
              else 1 := by
          intro d
          induction d with
          | zero =>
              intro t ht hd
              have heq : t = m' + 1 := by omega
              subst heq
              simp [ROABP.evalLayerList, prodMatList, List.drop_of_length_le]
          | succ d ih =>
              intro t ht hd
              have hlt : t < m' + 1 := by omega
              let k : Fin (m' + 1) := ⟨t, hlt⟩
              have hdrop_cons : (List.finRange (m' + 1)).drop t =
                  k :: (List.finRange (m' + 1)).drop (t + 1) := by
                apply List.ext_getElem
                · simp; omega
                · intro i hi1 hi2
                  cases i with
                  | zero => simp [k]
                  | succ i' => simp; omega
              rw [hdrop_cons]
              dsimp only [ROABP.evalLayerList, List.map_cons, prodMatList]
              have hih := ih (t + 1) (by omega) (by omega)
              change evalMatPoly ι (y (subOrder.posToVar k))
                  ((B.restrict subOrder pos fixVal).layers k) *
                  (B.restrict subOrder pos fixVal).evalLayerList ι y
                    ((List.finRange (m' + 1)).drop (t + 1)) = _
              rw [hih]
              dsimp only [ROABP.restrict]
              rw [evalMatPoly_matPolyMulRight, ← hactive k]
              have hmap_gap := prodEvalLayerRange_eq_evalLayer B fixVal ι x (hhi_le k)
                (fun j hlo hhi => hinactive j (hgap_inactive j k hlo hhi))
              change (evalMatPoly ι (x (B.order.posToVar (pos k))) (B.layers (pos k)) *
                (prodEvalLayerRange B fixVal ((pos k).val + 1) (hiAt k)).map ι) * _ = _
              rw [hmap_gap]
              simp only [hlt, ↓reduceDIte]
              -- Combine single layer `pos k`, gap `pos k + 1 .. hiAt k`, and tail `hiAt k .. n`
              have hdrop_pk : ((List.finRange n).drop (pos k).val).take (n - (pos k).val) =
                  pos k :: ((List.finRange n).drop ((pos k).val + 1)).take
                    (n - ((pos k).val + 1)) := by
                apply List.ext_getElem
                · simp; omega
                · intro i hi1 hi2
                  cases i with
                  | zero => simp
                  | succ i' =>
                      simp only [List.getElem_cons_succ, List.getElem_take, List.getElem_drop,
                        List.getElem_finRange]
                      apply Fin.ext; dsimp; omega
              have hdrop_split : ((List.finRange n).drop ((pos k).val + 1)).take
                  (n - ((pos k).val + 1)) =
                  ((List.finRange n).drop ((pos k).val + 1)).take (hiAt k - ((pos k).val + 1)) ++
                  ((List.finRange n).drop (hiAt k)).take (n - hiAt k) := by
                have htake := (List.take_append_drop (hiAt k - ((pos k).val + 1))
                  (((List.finRange n).drop ((pos k).val + 1)).take (n - ((pos k).val + 1)))).symm
                have hmin : min (hiAt k - ((pos k).val + 1)) (n - ((pos k).val + 1)) =
                    hiAt k - ((pos k).val + 1) := Nat.min_eq_left (by have := hhi_le k; omega)
                rw [List.take_take, hmin, List.drop_take] at htake
                have hp1 : (pos k).val + 1 ≤ hiAt k := hp_lt_hi k
                have h1 : (pos k).val + 1 + (hiAt k - ((pos k).val + 1)) = hiAt k := by omega
                have h2 : n - ((pos k).val + 1) - (hiAt k - ((pos k).val + 1)) = n - hiAt k := by omega
                rw [List.drop_drop, h1, h2] at htake
                exact htake
              by_cases hk1 : t + 1 < m' + 1
              · have hhi_eq : hiAt k = (pos ⟨t + 1, hk1⟩).val := by
                  dsimp only [hiAt, k]; simp [hk1]
                simp only [hk1, ↓reduceDIte]
                rw [hdrop_pk, List.map_cons, prodMatList, hdrop_split, ← hhi_eq, List.map_append,
                  prodMatList_append, Matrix.mul_assoc]
                rfl
              · have hhi_eq : hiAt k = n := by dsimp only [hiAt, k]; simp [hk1]
                simp only [hk1, ↓reduceDIte, Matrix.mul_one]
                have htail_nil : ((List.finRange n).drop n).take (n - n) = [] := by simp
                rw [hdrop_pk, List.map_cons, prodMatList, hdrop_split, hhi_eq, htail_nil,
                  List.append_nil]
                rfl
        intro t ht
        exact hrem (m' + 1 - t) t ht rfl
      have h0 := hsuffix 0 (Nat.zero_le _)
      simp only [List.drop_zero, Nat.zero_lt_succ, ↓reduceDIte] at h0
      unfold ROABP.evalHom
      rw [h0]
      dsimp only [ROABP.restrict]
      have hvec : (fun i => ι (vecMul B.init (prodEvalLayerRange B fixVal 0 (pos 0).val) i)) =
          vecMul (fun i => ι (B.init i)) ((prodEvalLayerRange B fixVal 0 (pos 0).val).map ι) := by
        ext j; simp [Matrix.vecMul, dotProduct, map_sum, map_mul]
      have hhead_map := prodEvalLayerRange_eq_evalLayer B fixVal ι x (lo := 0) (Nat.le_of_lt (pos 0).isLt)
        (fun j _ hhi => hinactive j (hhead_inactive j hhi))
      rw [hvec, hhead_map]
      have hfin_split : List.finRange n =
          ((List.finRange n).drop 0).take ((pos 0).val - 0) ++
          ((List.finRange n).drop (pos 0).val).take (n - (pos 0).val) := by
        have h1 := (List.take_append_drop (pos 0).val (List.finRange n)).symm
        simp only [List.drop_zero, Nat.sub_zero]
        conv_lhs => rw [h1]
        congr 1
        have hlen : ((List.finRange n).drop (pos 0).val).length = n - (pos 0).val := by simp
        rw [← hlen, List.take_length]
      conv_rhs =>
        unfold ROABP.evalLayerList
        rw [hfin_split, List.map_append, prodMatList_append, ← Matrix.vecMul_vecMul]
      rfl

/-! ### Compiling `ROABP` into `AlgCircuit` -/

private def emitDotRow {R : Type} {n w : Nat} (b : AlgBuilder R n) (vecWires : Fin w → Nat)
    (row : Fin w → R) : List (Fin w) → AlgBuilder R n × Nat
  | [] => (b, 0)
  | i :: is =>
      let sc := b.emitConst (row i)
      let sm := sc.1.emitMul sc.2 (vecWires i)
      let rest := emitDotRow sm.1 vecWires row is
      rest.1.emitAdd sm.2 rest.2

private theorem emitDotRow_spec {R S : Type} [CommRing R] [CommRing S] {n w : Nat}
    (ι : R →+* S) (x : Fin n → S) (vecWires : Fin w → Nat) (row : Fin w → R) :
    ∀ (is : List (Fin w)) {b : AlgBuilder R n}, b.Seeded →
      (∀ i : Fin w, vecWires i < b.gates.length) →
      let res := emitDotRow b vecWires row is
      b.IsPrefix res.1 ∧
      res.1.gates.length ≤ b.gates.length + 3 * is.length ∧
      res.2 < res.1.gates.length ∧
      res.1.evalWire ι x res.2 = (is.map fun i => ι (row i) * b.evalWire ι x (vecWires i)).sum
  | [], b, hs, _ => by
      dsimp only [emitDotRow]
      have hb := hs.base_wires ι x
      refine ⟨AlgBuilder.IsPrefix.refl b, Nat.le_refl _, by omega, ?_⟩
      simp [hb.2.1]
  | i :: is, b, hs, hlt => by
      dsimp only [emitDotRow]
      have hsc := b.emitConst_spec (row i) ι x
      have hsm := (b.emitConst (row i)).1.emitMul_spec (b.emitConst (row i)).2 (vecWires i) ι x
      have hp1 : b.IsPrefix ((b.emitConst (row i)).1.emitMul (b.emitConst (row i)).2 (vecWires i)).1 :=
        hsc.1.trans hsm.1
      have hlt' : ∀ j : Fin w, vecWires j < _ := fun j =>
        Nat.lt_of_lt_of_le (hlt j) hp1.length_le
      have hih := emitDotRow_spec ι x vecWires row is (hs.mono hp1) hlt'
      let sm := (b.emitConst (row i)).1.emitMul (b.emitConst (row i)).2 (vecWires i)
      let rest := emitDotRow sm.1 vecWires row is
      have hsa := rest.1.emitAdd_spec sm.2 rest.2 ι x
      refine ⟨hp1.trans (hih.1.trans hsa.1), ?_, hsa.2.2.1, ?_⟩
      · have h1 : sm.1.gates.length = b.gates.length + 2 := by
          dsimp only [sm]; rw [hsm.2.1, hsc.2.1]
        have h2 : rest.1.gates.length ≤ sm.1.gates.length + 3 * is.length := hih.2.1
        have h3 : (rest.1.emitAdd sm.2 rest.2).1.gates.length = rest.1.gates.length + 1 := hsa.2.1
        have hlen : 3 * (i :: is).length = 3 * is.length + 3 := by
          simp [List.length_cons, Nat.mul_add]
        dsimp only [sm, rest] at h1 h2 h3
        change (rest.1.emitAdd sm.2 rest.2).1.gates.length ≤ _
        rw [hlen]
        dsimp only [sm, rest]
        omega
      · rw [hsa.2.2.2.1, hih.1.evalWire_eq hsm.2.2.1, hsm.2.2.2.1, hsc.2.2.2.1,
          hsc.1.evalWire_eq (hlt i), hih.2.2.2]
        simp only [List.map_cons, List.sum_cons]
        congr 1
        apply congrArg List.sum
        apply List.map_congr_left
        intro j _
        rw [hp1.evalWire_eq (hlt j)]

private def emitVecMatMul {R : Type} {n w : Nat} (b : AlgBuilder R n) (vecWires : Fin w → Nat)
    (M : Matrix (Fin w) (Fin w) R) : List (Fin w) → AlgBuilder R n × List Nat
  | [] => (b, [])
  | j :: js =>
      let sd := emitDotRow b vecWires (fun i => M i j) (List.finRange w)
      let rest := emitVecMatMul sd.1 vecWires M js
      (rest.1, sd.2 :: rest.2)

private theorem list_finRange_map_sum {M : Type} [AddCommMonoid M] (w : Nat) (f : Fin w → M) :
    ((List.finRange w).map f).sum = ∑ i : Fin w, f i := by
  rw [← Fin.sum_ofFn]
  congr 1
  apply List.ext_getElem (by simp)
  intro i _ _; simp

private theorem emitVecMatMul_spec {R S : Type} [CommRing R] [CommRing S] {n w : Nat}
    (ι : R →+* S) (x : Fin n → S) (vecWires : Fin w → Nat) (M : Matrix (Fin w) (Fin w) R) :
    ∀ (js : List (Fin w)) {b : AlgBuilder R n}, b.Seeded →
      (∀ i : Fin w, vecWires i < b.gates.length) →
      let res := emitVecMatMul b vecWires M js
      b.IsPrefix res.1 ∧
      res.1.gates.length ≤ b.gates.length + js.length * (3 * w) ∧
      res.2.length = js.length ∧
      (∀ wi ∈ res.2, wi < res.1.gates.length) ∧
      res.2.map (res.1.evalWire ι x) =
        js.map fun j => ∑ i : Fin w, b.evalWire ι x (vecWires i) * ι (M i j) := by
  intro js
  induction js with
  | nil =>
      intro b _ _
      dsimp only [emitVecMatMul]
      refine ⟨AlgBuilder.IsPrefix.refl b, Nat.le_add_right _ _, rfl, ?_, rfl⟩
      intro _ h; cases h
  | cons j js ih =>
      intro b hs hlt
      dsimp only [emitVecMatMul]
      have hsd := emitDotRow_spec ι x vecWires (fun i => M i j) (List.finRange w) hs hlt
      let sd := emitDotRow b vecWires (fun i => M i j) (List.finRange w)
      have hih := ih (hs.mono hsd.1) (fun i => Nat.lt_of_lt_of_le (hlt i) hsd.1.length_le)
      refine ⟨hsd.1.trans hih.1, ?_, congrArg Nat.succ hih.2.2.1, ?_, ?_⟩
      · have h1 : sd.1.gates.length ≤ b.gates.length + 3 * w := by
          have := hsd.2.1; rw [List.length_finRange] at this; exact this
        have h2 : (emitVecMatMul sd.1 vecWires M js).1.gates.length ≤
            sd.1.gates.length + js.length * (3 * w) := hih.2.1
        have hlen : (j :: js).length * (3 * w) = 3 * w + js.length * (3 * w) := by
          simp [List.length_cons, Nat.succ_mul, Nat.add_comm]
        rw [hlen]
        exact le_trans h2 (by omega)
      · intro wi hwi
        rcases List.mem_cons.mp hwi with rfl | hr
        · exact Nat.lt_of_lt_of_le hsd.2.2.1 hih.1.length_le
        · exact hih.2.2.2.1 wi hr
      · rw [List.map_cons, hih.1.evalWire_eq hsd.2.2.1, hsd.2.2.2, hih.2.2.2.2, List.map_cons]
        congr 1
        · rw [← list_finRange_map_sum w (fun i => b.evalWire ι x (vecWires i) * ι (M i j))]
          congr 1; apply List.map_congr_left; intro i _; ring
        · apply List.map_congr_left; intro j' _
          apply Finset.sum_congr rfl; intro i _
          rw [hsd.1.evalWire_eq (hlt i)]

private def emitVecMatPolyCombine {R : Type} {n w : Nat} (xw : Nat) (f g : Fin w → Nat)
    (b' : AlgBuilder R n) : List (Fin w) → AlgBuilder R n × List Nat
  | [] => (b', [])
  | j :: js =>
      let sm := b'.emitMul xw (g j)
      let sa := sm.1.emitAdd (f j) sm.2
      let tl := emitVecMatPolyCombine xw f g sa.1 js
      (tl.1, sa.2 :: tl.2)

private def emitVecMatPoly {R : Type} {n w : Nat} (b : AlgBuilder R n) (vecWires : Fin w → Nat)
    (xw : Nat) : MatPoly R w → AlgBuilder R n × (Fin w → Nat)
  | [] => (b, fun _ => 0)
  | A :: As =>
      let srec := emitVecMatPoly b vecWires xw As
      let sA := emitVecMatMul srec.1 vecWires A (List.finRange w)
      let sc := emitVecMatPolyCombine xw (fun j => sA.2.getD j.val 0) srec.2 sA.1 (List.finRange w)
      (sc.1, fun j => sc.2.getD j.val 0)

private theorem list_getD_eq_getElem {α : Type} (xs : List α) {i : Nat} (hi : i < xs.length) (d : α) :
    xs.getD i d = xs[i]'hi := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private theorem emitVecMatPolyCombine_spec {R S : Type} [CommRing R] [CommRing S] {n w : Nat}
    (ι : R →+* S) (x : Fin n → S) (xw : Nat) (f g : Fin w → Nat) :
    ∀ (js : List (Fin w)) {b : AlgBuilder R n},
      xw < b.gates.length →
      (∀ j : Fin w, f j < b.gates.length ∧ g j < b.gates.length) →
      let res := emitVecMatPolyCombine xw f g b js
      b.IsPrefix res.1 ∧
      res.1.gates.length = b.gates.length + 2 * js.length ∧
      res.2.length = js.length ∧
      (∀ wi ∈ res.2, wi < res.1.gates.length) ∧
      res.2.map (res.1.evalWire ι x) =
        js.map fun j => b.evalWire ι x (f j) + b.evalWire ι x xw * b.evalWire ι x (g j) := by
  intro js
  induction js with
  | nil =>
      intro b _ _
      dsimp only [emitVecMatPolyCombine]
      refine ⟨AlgBuilder.IsPrefix.refl b, Nat.add_zero _, rfl, ?_, rfl⟩
      intro _ h; cases h
  | cons j js ih =>
      intro b hxw hfg
      dsimp only [emitVecMatPolyCombine]
      have hsm := b.emitMul_spec xw (g j) ι x
      have hsa := (b.emitMul xw (g j)).1.emitAdd_spec (f j) (b.emitMul xw (g j)).2 ι x
      let sm := b.emitMul xw (g j)
      let sa := sm.1.emitAdd (f j) sm.2
      have hp1 : b.IsPrefix sa.1 := hsm.1.trans hsa.1
      have hih := ih (Nat.lt_of_lt_of_le hxw hp1.length_le) (fun u =>
        ⟨Nat.lt_of_lt_of_le (hfg u).1 hp1.length_le,
         Nat.lt_of_lt_of_le (hfg u).2 hp1.length_le⟩)
      refine ⟨hp1.trans hih.1, ?_, congrArg Nat.succ hih.2.2.1, ?_, ?_⟩
      · have hlen1 : sa.1.gates.length = b.gates.length + 2 := by
          dsimp only [sa, sm]; rw [hsa.2.1, hsm.2.1]
        have hlen2 := hih.2.1
        dsimp only [sa, sm] at hlen1 hlen2
        have hlen_c : (j :: js).length = js.length + 1 := List.length_cons
        rw [hlen_c]
        change (emitVecMatPolyCombine xw f g ((b.emitMul xw (g j)).1.emitAdd (f j)
          (b.emitMul xw (g j)).2).1 js).1.gates.length = _
        omega
      · intro wi hwi
        rcases List.mem_cons.mp hwi with rfl | hr
        · exact Nat.lt_of_lt_of_le hsa.2.2.1 hih.1.length_le
        · exact hih.2.2.2.1 wi hr
      · rw [List.map_cons, hih.1.evalWire_eq hsa.2.2.1, hsa.2.2.2.1, hsm.1.evalWire_eq (hfg j).1,
          hsm.2.2.2.1, hih.2.2.2.2, List.map_cons]
        congr 1
        apply List.map_congr_left; intro u _
        rw [hp1.evalWire_eq (hfg u).1, hp1.evalWire_eq hxw, hp1.evalWire_eq (hfg u).2]

private theorem emitVecMatPoly_spec {R S : Type} [CommRing R] [CommRing S] {n w : Nat}
    (ι : R →+* S) (x : Fin n → S) (vecWires : Fin w → Nat) (xw : Nat) :
    ∀ (mp : MatPoly R w) {b : AlgBuilder R n}, b.Seeded →
      xw < b.gates.length →
      (∀ i : Fin w, vecWires i < b.gates.length) →
      let res := emitVecMatPoly b vecWires xw mp
      b.IsPrefix res.1 ∧
      res.1.gates.length ≤ b.gates.length + mp.length * (3 * w * w + 2 * w) ∧
      (∀ j : Fin w, res.2 j < res.1.gates.length) ∧
      ∀ j : Fin w, res.1.evalWire ι x (res.2 j) =
        vecMul (fun i => b.evalWire ι x (vecWires i))
          (evalMatPoly ι (b.evalWire ι x xw) mp) j := by
  intro mp
  induction mp with
  | nil =>
      intro b hs _ _
      dsimp only [emitVecMatPoly]
      have hb := hs.base_wires ι x
      refine ⟨AlgBuilder.IsPrefix.refl b, Nat.le_add_right _ _, fun _ => by omega, fun j => ?_⟩
      simp [evalMatPoly, hb.2.1, Matrix.vecMul, dotProduct]
  | cons A As ih =>
      intro b hs hxw hlt
      dsimp only [emitVecMatPoly]
      have hrec := ih hs hxw hlt
      let srec := emitVecMatPoly b vecWires xw As
      have hsrec : srec.1.Seeded := hs.mono hrec.1
      have hxw1 : xw < srec.1.gates.length := Nat.lt_of_lt_of_le hxw hrec.1.length_le
      have hlt1 : ∀ i : Fin w, vecWires i < srec.1.gates.length := fun i =>
        Nat.lt_of_lt_of_le (hlt i) hrec.1.length_le
      have hsA := emitVecMatMul_spec ι x vecWires A (List.finRange w) hsrec hlt1
      let sA := emitVecMatMul srec.1 vecWires A (List.finRange w)
      have hcomb := emitVecMatPolyCombine_spec ι x xw
        (fun j => sA.2.getD j.val 0) srec.2 (List.finRange w)
        (Nat.lt_of_lt_of_le hxw1 hsA.1.length_le) (fun j => by
          have hj_len : j.val < sA.2.length := by rw [hsA.2.2.1, List.length_finRange]; exact j.isLt
          have hmem : sA.2.getD j.val 0 ∈ sA.2 := by
            rw [list_getD_eq_getElem sA.2 hj_len 0]
            exact List.getElem_mem _
          exact ⟨hsA.2.2.2.1 _ hmem, Nat.lt_of_lt_of_le (hrec.2.2.1 j) hsA.1.length_le⟩)
      let sc := emitVecMatPolyCombine xw (fun j => sA.2.getD j.val 0) srec.2 sA.1 (List.finRange w)
      refine ⟨hrec.1.trans (hsA.1.trans hcomb.1), ?_, fun j => ?_, fun j => ?_⟩
      · have h1 := hrec.2.1
        have h2 : sA.1.gates.length ≤ srec.1.gates.length + w * (3 * w) := by
          have := hsA.2.1; rw [List.length_finRange] at this; exact this
        have h3 : sc.1.gates.length = sA.1.gates.length + 2 * w := by
          have := hcomb.2.1; rw [List.length_finRange] at this; exact this
        have hmul : w * (3 * w) = 3 * w * w := by ring
        have hlen : (A :: As).length * (3 * w * w + 2 * w) =
            As.length * (3 * w * w + 2 * w) + (3 * w * w + 2 * w) := by
          simp [List.length_cons, Nat.succ_mul]
        dsimp only [sc, sA, srec] at h1 h2 h3 ⊢
        calc (emitVecMatPolyCombine xw (fun j => (emitVecMatMul (emitVecMatPoly b vecWires xw As).1
                vecWires A (List.finRange w)).2.getD j.val 0)
              (emitVecMatPoly b vecWires xw As).2
              (emitVecMatMul (emitVecMatPoly b vecWires xw As).1 vecWires A (List.finRange w)).1
              (List.finRange w)).1.gates.length
            = (emitVecMatMul (emitVecMatPoly b vecWires xw As).1 vecWires A
                (List.finRange w)).1.gates.length + 2 * w := h3
          _ ≤ ((emitVecMatPoly b vecWires xw As).1.gates.length + w * (3 * w)) + 2 * w :=
              Nat.add_le_add_right h2 _
          _ ≤ (b.gates.length + As.length * (3 * w * w + 2 * w) + w * (3 * w)) + 2 * w :=
              Nat.add_le_add_right (Nat.add_le_add_right h1 _) _
          _ = b.gates.length + (A :: As).length * (3 * w * w + 2 * w) := by
              rw [hmul, hlen]; ring
      · have hj_len : j.val < sc.2.length := by
          rw [hcomb.2.2.1, List.length_finRange]; exact j.isLt
        have hmem : sc.2.getD j.val 0 ∈ sc.2 := by
          rw [list_getD_eq_getElem sc.2 hj_len 0]
          exact List.getElem_mem _
        exact hcomb.2.2.2.1 _ hmem
      · have hmap := hcomb.2.2.2.2
        have hj_len1 : j.val < sc.2.length := by
          rw [hcomb.2.2.1, List.length_finRange]; exact j.isLt
        have hget := congrArg (fun xs : List S => xs.getD j.val 0) hmap
        have hj_rhs : j.val < ((List.finRange w).map fun j =>
            sA.1.evalWire ι x (sA.2.getD j.val 0) +
              sA.1.evalWire ι x xw * sA.1.evalWire ι x (srec.2 j)).length := by
          simp [List.length_finRange, j.isLt]
        rw [list_getD_eq_getElem _ hj_rhs 0, List.getElem_map, List.getElem_finRange] at hget
        simp only [Fin.cast_mk, Fin.eta] at hget
        have hj_m : j.val < (List.map (sc.1.evalWire ι x) sc.2).length := by simpa using hj_len1
        have hgetL : (List.map (sc.1.evalWire ι x) sc.2).getD j.val 0 =
            sc.1.evalWire ι x (sc.2.getD j.val 0) := by
          rw [list_getD_eq_getElem _ hj_m 0, List.getElem_map, list_getD_eq_getElem _ hj_len1 0]
        change sc.1.evalWire ι x (sc.2.getD j.val 0) = _
        rw [← hgetL, hget]
        have hsA_get : sA.1.evalWire ι x (sA.2.getD j.val 0) =
            ∑ i : Fin w, b.evalWire ι x (vecWires i) * ι (A i j) := by
          have hsA_map := hsA.2.2.2.2
          have hj_sA : j.val < sA.2.length := by rw [hsA.2.2.1, List.length_finRange]; exact j.isLt
          have hj_sAm : j.val < (List.map (sA.1.evalWire ι x) sA.2).length := by simpa using hj_sA
          have hgA := congrArg (fun xs : List S => xs.getD j.val 0) hsA_map
          have hj_r : j.val < ((List.finRange w).map fun j =>
              ∑ i : Fin w, srec.1.evalWire ι x (vecWires i) * ι (A i j)).length := by
            simp [List.length_finRange, j.isLt]
          rw [list_getD_eq_getElem _ hj_sAm 0, List.getElem_map,
            list_getD_eq_getElem _ hj_r 0, List.getElem_map, List.getElem_finRange] at hgA
          simp only [Fin.cast_mk, Fin.eta] at hgA
          rw [list_getD_eq_getElem _ hj_sA 0, hgA]
          apply Finset.sum_congr rfl; intro i _
          rw [hrec.1.evalWire_eq (hlt i)]
        rw [hsA_get, hsA.1.evalWire_eq hxw1, hrec.1.evalWire_eq hxw,
          hsA.1.evalWire_eq (hrec.2.2.1 j), hrec.2.2.2 j]
        simp only [evalMatPoly, Matrix.vecMul, dotProduct, Matrix.add_apply, Matrix.map_apply,
          Matrix.smul_apply, smul_eq_mul, mul_add, mul_left_comm, Finset.sum_add_distrib,
          ← Finset.mul_sum]

private def emitROABPLayers {R : Type} {n w : Nat} (B : ROABP R n w) (b : AlgBuilder R n)
    (vecWires : Fin w → Nat) : List (Fin n) → AlgBuilder R n × (Fin w → Nat)
  | [] => (b, vecWires)
  | k :: ks =>
      let xw := 3 + (B.order.posToVar k).val
      let s1 := emitVecMatPoly b vecWires xw (B.layers k)
      emitROABPLayers B s1.1 s1.2 ks

private theorem emitROABPLayers_spec {R S : Type} [CommRing R] [CommRing S] {n w : Nat}
    (B : ROABP R n w) (ι : R →+* S) (x : Fin n → S) :
    ∀ (ks : List (Fin n)) {b : AlgBuilder R n} (vecWires : Fin w → Nat),
      b.Seeded → 3 + n ≤ b.gates.length →
      (∀ v : Fin n, b.evalWire ι x (3 + v.val) = x v) →
      (∀ i : Fin w, vecWires i < b.gates.length) →
      let res := emitROABPLayers B b vecWires ks
      b.IsPrefix res.1 ∧
      res.1.gates.length ≤ b.gates.length + ks.length * (B.maxLayerLen * (3 * w * w + 2 * w)) ∧
      (∀ j : Fin w, res.2 j < res.1.gates.length) ∧
      ∀ j : Fin w, res.1.evalWire ι x (res.2 j) =
        vecMul (fun i => b.evalWire ι x (vecWires i)) (B.evalLayerList ι x ks) j := by
  intro ks
  induction ks with
  | nil =>
      intro b vecWires _ _ _ hlt
      dsimp only [emitROABPLayers]
      refine ⟨AlgBuilder.IsPrefix.refl b, Nat.le_add_right _ _, hlt, fun j => ?_⟩
      simp [ROABP.evalLayerList, prodMatList]
  | cons k ks ih =>
      intro b vecWires hs h3n hbase hlt
      dsimp only [emitROABPLayers]
      let xw := 3 + (B.order.posToVar k).val
      have hxw : xw < b.gates.length := by dsimp only [xw]; omega
      have hs1 := emitVecMatPoly_spec ι x vecWires xw (B.layers k) hs hxw hlt
      let s1 := emitVecMatPoly b vecWires xw (B.layers k)
      have hih := ih s1.2 (hs.mono hs1.1) (Nat.le_trans h3n hs1.1.length_le)
        (fun v => (hs1.1.evalWire_eq (by omega) ι x).trans (hbase v)) hs1.2.2.1
      refine ⟨hs1.1.trans hih.1, ?_, hih.2.2.1, fun j => ?_⟩
      · have hk_len := B.layerLen_le_maxLayerLen k
        have hm1 : (B.layers k).length * (3 * w * w + 2 * w) ≤
            B.maxLayerLen * (3 * w * w + 2 * w) := Nat.mul_le_mul_right _ hk_len
        have h1 : s1.1.gates.length ≤ b.gates.length + (B.layers k).length * (3 * w * w + 2 * w) :=
          hs1.2.1
        have h2 : (emitROABPLayers B s1.1 s1.2 ks).1.gates.length ≤
            s1.1.gates.length + ks.length * (B.maxLayerLen * (3 * w * w + 2 * w)) := hih.2.1
        have hlen : (k :: ks).length * (B.maxLayerLen * (3 * w * w + 2 * w)) =
            B.maxLayerLen * (3 * w * w + 2 * w) + ks.length * (B.maxLayerLen * (3 * w * w + 2 * w)) := by
          simp [List.length_cons, Nat.succ_mul, Nat.add_comm]
        rw [hlen]
        exact le_trans h2 (le_trans (Nat.add_le_add_right h1 _) (by
          have : b.gates.length + (B.layers k).length * (3 * w * w + 2 * w) +
              ks.length * (B.maxLayerLen * (3 * w * w + 2 * w)) ≤
              b.gates.length + (B.maxLayerLen * (3 * w * w + 2 * w) +
              ks.length * (B.maxLayerLen * (3 * w * w + 2 * w))) := by omega
          exact this))
      · rw [hih.2.2.2 j]
        have hvec_eq : (fun i => s1.1.evalWire ι x (s1.2 i)) =
            vecMul (fun i => b.evalWire ι x (vecWires i))
              (evalMatPoly ι (x (B.order.posToVar k)) (B.layers k)) := by
          ext i
          rw [hs1.2.2.2 i, hbase (B.order.posToVar k)]
        rw [hvec_eq, Matrix.vecMul_vecMul]
        rfl

private def emitInitVec {R : Type} {n w : Nat} (b : AlgBuilder R n) (u : Fin w → R) :
    List (Fin w) → AlgBuilder R n × List Nat
  | [] => (b, [])
  | i :: is =>
      let s1 := b.emitConst (u i)
      let rest := emitInitVec s1.1 u is
      (rest.1, s1.2 :: rest.2)

private theorem emitInitVec_spec {R S : Type} [CommRing R] [CommRing S] {n w : Nat}
    (ι : R →+* S) (x : Fin n → S) (u : Fin w → R) :
    ∀ (is : List (Fin w)) (b : AlgBuilder R n),
      let res := emitInitVec b u is
      b.IsPrefix res.1 ∧
      res.1.gates.length = b.gates.length + is.length ∧
      res.2.length = is.length ∧
      (∀ wi ∈ res.2, wi < res.1.gates.length) ∧
      res.2.map (res.1.evalWire ι x) = is.map (fun i => ι (u i)) := by
  intro is
  induction is with
  | nil =>
      intro b
      dsimp only [emitInitVec]
      refine ⟨AlgBuilder.IsPrefix.refl b, Nat.add_zero _, rfl, ?_, rfl⟩
      intro _ h; cases h
  | cons i is ih =>
      intro b
      dsimp only [emitInitVec]
      have hs1 := b.emitConst_spec (u i) ι x
      have hih := ih (b.emitConst (u i)).1
      refine ⟨hs1.1.trans hih.1, ?_, congrArg Nat.succ hih.2.2.1, ?_, ?_⟩
      · rw [hih.2.1, hs1.2.1]; simp only [List.length_cons]; omega
      · intro wi hwi
        rcases List.mem_cons.mp hwi with rfl | hr
        · exact Nat.lt_of_lt_of_le hs1.2.2.1 hih.1.length_le
        · exact hih.2.2.2.1 wi hr
      · rw [List.map_cons, hih.1.evalWire_eq hs1.2.2.1, hs1.2.2.2.1, hih.2.2.2.2, List.map_cons]

private def emitRoabpBaseVars {R : Type} {n : Nat} (b : AlgBuilder R n) : List (Fin n) → AlgBuilder R n
  | [] => b
  | v :: vs => emitRoabpBaseVars (b.emitVar v).1 vs

/-- Compile any `B : ROABP R n w` into an explicit straight-line DAG `AlgCircuit R n`. -/
def ROABP.toAlgCircuit {R : Type} [CommRing R] {n w : Nat} (B : ROABP R n w) : AlgCircuit R n :=
  let b₀ := emitRoabpBaseVars (AlgBuilder.init R n) (List.finRange n)
  let si := emitInitVec b₀ B.init (List.finRange w)
  let sl := emitROABPLayers B si.1 (fun i => si.2.getD i.val 0) (List.finRange n)
  let sd := emitDotRow sl.1 sl.2 B.final (List.finRange w)
  sd.1.toCircuit sd.2

private theorem emitBaseVars_spec_roabp {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (ι : R →+* S) (x : Fin n → S) :
    let b₀ := emitRoabpBaseVars (AlgBuilder.init R n) (List.finRange n)
    b₀.Seeded ∧ b₀.gates.length = 3 + n ∧
    ∀ v : Fin n, b₀.evalWire ι x (3 + v.val) = x v := by
  have hgen : ∀ (vs : List (Fin n)) (b : AlgBuilder R n),
      b.IsPrefix (emitRoabpBaseVars b vs) ∧ (emitRoabpBaseVars b vs).gates.length = b.gates.length + vs.length ∧
      ∀ (k : Nat) (hk : k < vs.length),
        (emitRoabpBaseVars b vs).evalWire ι x (b.gates.length + k) = x (vs[k]'hk) := by
    intro vs
    induction vs with
    | nil => intro b; exact ⟨AlgBuilder.IsPrefix.refl b, Nat.add_zero _, fun _ hk => nomatch hk⟩
    | cons v vs ih =>
        intro b
        dsimp only [emitRoabpBaseVars]
        have hv := b.emitVar_spec v ι x
        have hih := ih (b.emitVar v).1
        refine ⟨hv.1.trans hih.1, by rw [hih.2.1, hv.2.1]; simp only [List.length_cons]; omega, fun k hk => ?_⟩
        cases k with
        | zero =>
            simp only [Nat.add_zero, List.getElem_cons_zero]
            exact (hih.1.evalWire_eq hv.2.2.1 ι x).trans hv.2.2.2.1
        | succ k' =>
            have hk' : k' < vs.length := by simp only [List.length_cons] at hk; omega
            have heq : b.gates.length + (k' + 1) = (b.emitVar v).1.gates.length + k' := by
              rw [hv.2.1]; omega
            rw [heq]; exact hih.2.2 k' hk'
  have hinit := AlgBuilder.init_seeded R n
  have hg := hgen (List.finRange n) (AlgBuilder.init R n)
  refine ⟨hinit.1.mono hg.1, by rw [hg.2.1, hinit.2, List.length_finRange], fun v => ?_⟩
  have hlt : v.val < (List.finRange n).length := by rw [List.length_finRange]; exact v.isLt
  have he := hg.2.2 v.val hlt
  rw [hinit.2, List.getElem_finRange] at he
  exact he

/-- Exact evaluation and polynomial gate-size bound of `ROABP.toAlgCircuit`:
`B.toAlgCircuit.evalHom ι x = B.evalHom ι x` and `B.toAlgCircuit.size ≤ 6 * B.size + n + 4`. -/
theorem ROABP.toAlgCircuit_spec {R : Type} [CommRing R] {n w : Nat} (B : ROABP R n w) :
    B.toAlgCircuit.size ≤ 6 * B.size + n + 4 ∧
    ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
      B.toAlgCircuit.evalHom ι x = B.evalHom ι x := by
  have hsz : B.toAlgCircuit.size ≤ 6 * B.size + n + 4 := by
    have hb₀ := emitBaseVars_spec_roabp (n := n) (RingHom.id R) (fun _ => (0 : R))
    let b₀ := emitRoabpBaseVars (AlgBuilder.init R n) (List.finRange n)
    have hsi := emitInitVec_spec (RingHom.id R) (fun _ => (0 : R)) B.init (List.finRange w) b₀
    let si := emitInitVec b₀ B.init (List.finRange w)
    have hsl := emitROABPLayers_spec B (RingHom.id R) (fun _ => (0 : R)) (List.finRange n)
      (fun i => si.2.getD i.val 0)
      (hb₀.1.mono hsi.1) (by rw [hsi.2.1, hb₀.2.1, List.length_finRange]; omega)
      (fun v => (hsi.1.evalWire_eq (by rw [hb₀.2.1]; omega) _ _).trans (hb₀.2.2 v))
      (fun i => by
        have hi : i.val < si.2.length := by rw [hsi.2.2.1, List.length_finRange]; exact i.isLt
        have hm : si.2.getD i.val 0 ∈ si.2 := by
          rw [list_getD_eq_getElem si.2 hi 0]
          exact List.getElem_mem _
        exact hsi.2.2.2.1 _ hm)
    let sl := emitROABPLayers B si.1 (fun i => si.2.getD i.val 0) (List.finRange n)
    have hsd := emitDotRow_spec (RingHom.id R) (fun _ => (0 : R)) sl.2 B.final (List.finRange w)
      (hb₀.1.mono (hsi.1.trans hsl.1)) hsl.2.2.1
    unfold ROABP.toAlgCircuit AlgCircuit.size AlgBuilder.toCircuit ROABP.size
    dsimp only
    simp only [List.length_finRange] at hsi hsl hsd
    have hmul_b : B.maxLayerLen * (3 * w * w + 2 * w) ≤ 5 * (w * w * (B.maxLayerLen + 1)) := by
      have hw : w ≤ w * w := Nat.le_mul_self w
      have h5 : B.maxLayerLen * (3 * w * w + 2 * w) ≤ B.maxLayerLen * (5 * (w * w)) := by
        apply Nat.mul_le_mul_left
        calc 3 * w * w + 2 * w = 3 * (w * w) + 2 * w := by ring
          _ ≤ 3 * (w * w) + 2 * (w * w) := Nat.add_le_add_left (Nat.mul_le_mul_left 2 hw) _
          _ = 5 * (w * w) := by ring
      calc B.maxLayerLen * (3 * w * w + 2 * w)
          ≤ B.maxLayerLen * (5 * (w * w)) := h5
        _ ≤ (B.maxLayerLen + 1) * (5 * (w * w)) := Nat.mul_le_mul_right _ (Nat.le_succ _)
        _ = 5 * (w * w * (B.maxLayerLen + 1)) := by ring
    have hn5 : n * (B.maxLayerLen * (3 * w * w + 2 * w)) ≤
        5 * (n * (w * w * (B.maxLayerLen + 1))) := by
      calc n * (B.maxLayerLen * (3 * w * w + 2 * w))
          ≤ n * (5 * (w * w * (B.maxLayerLen + 1))) := Nat.mul_le_mul_left n hmul_b
        _ = 5 * (n * (w * w * (B.maxLayerLen + 1))) := by ring
    dsimp only [b₀, si, sl] at hb₀ hsi hsl hsd
    calc (emitDotRow (emitROABPLayers B (emitInitVec (emitRoabpBaseVars (AlgBuilder.init R n)
              (List.finRange n)) B.init (List.finRange w)).1
            (fun i => (emitInitVec (emitRoabpBaseVars (AlgBuilder.init R n)
              (List.finRange n)) B.init (List.finRange w)).2.getD i.val 0)
            (List.finRange n)).1
          (emitROABPLayers B (emitInitVec (emitRoabpBaseVars (AlgBuilder.init R n)
              (List.finRange n)) B.init (List.finRange w)).1
            (fun i => (emitInitVec (emitRoabpBaseVars (AlgBuilder.init R n)
              (List.finRange n)) B.init (List.finRange w)).2.getD i.val 0)
            (List.finRange n)).2
          B.final (List.finRange w)).1.gates.length + 1
        ≤ (emitROABPLayers B (emitInitVec (emitRoabpBaseVars (AlgBuilder.init R n)
              (List.finRange n)) B.init (List.finRange w)).1
            (fun i => (emitInitVec (emitRoabpBaseVars (AlgBuilder.init R n)
              (List.finRange n)) B.init (List.finRange w)).2.getD i.val 0)
            (List.finRange n)).1.gates.length + 3 * w + 1 := Nat.add_le_add_right hsd.2.1 1
      _ ≤ (emitInitVec (emitRoabpBaseVars (AlgBuilder.init R n) (List.finRange n)) B.init
              (List.finRange w)).1.gates.length +
            n * (B.maxLayerLen * (3 * w * w + 2 * w)) + 3 * w + 1 :=
          Nat.add_le_add_right (Nat.add_le_add_right hsl.2.1 _) _
      _ = (emitRoabpBaseVars (AlgBuilder.init R n) (List.finRange n)).gates.length + w +
            n * (B.maxLayerLen * (3 * w * w + 2 * w)) + 3 * w + 1 := by rw [hsi.2.1]
      _ = (3 + n) + w + n * (B.maxLayerLen * (3 * w * w + 2 * w)) + 3 * w + 1 := by rw [hb₀.2.1]
      _ ≤ 6 * (n * (w * w * (B.maxLayerLen + 1)) + w + 1) + n + 4 := by
          have := hn5; omega
  refine ⟨hsz, fun {S} _ ι x => ?_⟩
  have hb₀ := emitBaseVars_spec_roabp (n := n) ι x
  let b₀ := emitRoabpBaseVars (AlgBuilder.init R n) (List.finRange n)
  have hsi := emitInitVec_spec ι x B.init (List.finRange w) b₀
  let si := emitInitVec b₀ B.init (List.finRange w)
  have hsl := emitROABPLayers_spec B ι x (List.finRange n)
    (fun i => si.2.getD i.val 0)
    (hb₀.1.mono hsi.1) (by rw [hsi.2.1, hb₀.2.1, List.length_finRange]; omega)
    (fun v => (hsi.1.evalWire_eq (by rw [hb₀.2.1]; omega) ι x).trans (hb₀.2.2 v))
    (fun i => by
      have hi : i.val < si.2.length := by rw [hsi.2.2.1, List.length_finRange]; exact i.isLt
      have hm : si.2.getD i.val 0 ∈ si.2 := by
        rw [list_getD_eq_getElem si.2 hi 0]
        exact List.getElem_mem _
      exact hsi.2.2.2.1 _ hm)
  let sl := emitROABPLayers B si.1 (fun i => si.2.getD i.val 0) (List.finRange n)
  have hsd := emitDotRow_spec ι x sl.2 B.final (List.finRange w)
    (hb₀.1.mono (hsi.1.trans hsl.1)) hsl.2.2.1
  unfold ROABP.toAlgCircuit
  dsimp only
  rw [AlgBuilder.evalHom_toCircuit, hsd.2.2.2]
  have hsi_val : ∀ i : Fin w, si.1.evalWire ι x (si.2.getD i.val 0) = ι (B.init i) := by
    intro i
    have hi : i.val < si.2.length := by rw [hsi.2.2.1, List.length_finRange]; exact i.isLt
    have hi_m : i.val < (si.2.map (si.1.evalWire ι x)).length := by simpa using hi
    have hi_r : i.val < ((List.finRange w).map fun i => ι (B.init i)).length := by
      simp [List.length_finRange, i.isLt]
    have hg := congrArg (fun xs : List S => xs.getD i.val 0) hsi.2.2.2.2
    rw [list_getD_eq_getElem _ hi_m 0, List.getElem_map,
      list_getD_eq_getElem _ hi_r 0, List.getElem_map, List.getElem_finRange] at hg
    simp only [Fin.cast_mk, Fin.eta] at hg
    rw [list_getD_eq_getElem _ hi 0, hg]
  have hsl_eq : ∀ j : Fin w, sl.1.evalWire ι x (sl.2 j) =
      vecMul (fun i => ι (B.init i)) (B.evalLayerList ι x (List.finRange n)) j := by
    intro j
    have hinit : (fun i : Fin w => si.1.evalWire ι x (si.2.getD i.val 0)) =
        fun i => ι (B.init i) := funext hsi_val
    rw [hsl.2.2.2 j, hinit]
  unfold ROABP.evalHom
  dsimp only [dotProduct]
  rw [← list_finRange_map_sum w (fun j =>
    vecMul (fun i => ι (B.init i)) (B.evalLayerList ι x (List.finRange n)) j * ι (B.final j))]
  congr 1
  apply List.map_congr_left
  intro j _
  rw [hsl_eq j, mul_comm]

/-! ## Section 3: Nisan Evaluation-Dimension Matrix, Möbius Inversion, & Rank Lower Bounds -/

/-- Embed a Boolean tuple `a : Fin n → Bool` into `{0, 1}^n ⊆ F^n`. -/
def boolVec {F : Type} [Zero F] [One F] {n : Nat} (a : Fin n → Bool) : Fin n → F :=
  fun v => if a v then 1 else 0

/-- Combine prefix Boolean index `u : Fin (2 ^ t)` and suffix Boolean index `v : Fin (2 ^ (n - t))`
along variable ordering `σ : VarOrder n` into an evaluation vector `Fin n → F`. -/
def combineSplitAssign {F : Type} [Zero F] [One F] {n t : Nat}
    (σ : VarOrder n) (u : Fin (2 ^ t)) (v : Fin (2 ^ (n - t))) : Fin n → F :=
  fun var =>
    let k := σ.varToPos var
    if k.val < t then
      if (u.val / 2 ^ k.val) % 2 = 1 then 1 else 0
    else
      if (v.val / 2 ^ (k.val - t)) % 2 = 1 then 1 else 0

/-- `combineSplitAssign` at `σ.posToVar k` depends only on `u` when `k.val < t`. -/
@[simp] theorem combineSplitAssign_prefix {F : Type} [Zero F] [One F] {n t : Nat}
    (σ : VarOrder n) (u : Fin (2 ^ t)) (v : Fin (2 ^ (n - t)))
    (k : Fin n) (hk : k.val < t) :
    combineSplitAssign (F := F) σ u v (σ.posToVar k) =
      if (u.val / 2 ^ k.val) % 2 = 1 then 1 else 0 := by
  simp [combineSplitAssign, σ.left_inv, hk]

/-- `combineSplitAssign` at `σ.posToVar k` depends only on `v` when `t ≤ k.val`. -/
@[simp] theorem combineSplitAssign_suffix {F : Type} [Zero F] [One F] {n t : Nat}
    (σ : VarOrder n) (u : Fin (2 ^ t)) (v : Fin (2 ^ (n - t)))
    (k : Fin n) (hk : t ≤ k.val) :
    combineSplitAssign (F := F) σ u v (σ.posToVar k) =
      if (v.val / 2 ^ (k.val - t)) % 2 = 1 then 1 else 0 := by
  have hnot : ¬ (k.val < t) := by omega
  simp [combineSplitAssign, σ.left_inv, hnot]

/-- **Nisan Prefix-Suffix Evaluation Matrix (`evalMatrix σ t P`):**
`2 ^ t × 2 ^ (n - t)` matrix whose `(u, v)` entry is `P(combineSplitAssign σ u v)` over `{0, 1}^n`. -/
noncomputable def evalMatrix {n t : Nat} {F : Type} [CommSemiring F]
    (σ : VarOrder n) (P : MvPolynomial (Fin n) F) :
    Matrix (Fin (2 ^ t)) (Fin (2 ^ (n - t))) F :=
  Matrix.of fun u v => MvPolynomial.eval (combineSplitAssign (F := F) σ u v) P

/-- **Functional Invariance of `evalMatrix`:**
Two polynomials `P, Q : MvPolynomial (Fin n) F` that agree on `{0, 1}^n` have identical
evaluation matrices at every cut `(σ, t)`. -/
theorem evalMatrix_eq_of_bool_agree {n t : Nat} {F : Type} [CommSemiring F]
    (σ : VarOrder n) {P Q : MvPolynomial (Fin n) F}
    (hagree : ∀ a : Fin n → Bool,
      MvPolynomial.eval (boolVec a) P = MvPolynomial.eval (boolVec a) Q) :
    evalMatrix σ (t := t) P = evalMatrix σ (t := t) Q := by
  ext u v
  unfold evalMatrix
  let a : Fin n → Bool := fun var =>
    let k := σ.varToPos var
    if k.val < t then decide ((u.val / 2 ^ k.val) % 2 = 1)
    else decide ((v.val / 2 ^ (k.val - t)) % 2 = 1)
  have hc : combineSplitAssign (F := F) σ u v = boolVec a := by
    funext var
    dsimp only [combineSplitAssign, boolVec, a]
    split_ifs <;> simp_all
  simp only [Matrix.of_apply, hc, hagree a]

/-- `evalMatrix` preserves addition. -/
theorem evalMatrix_add {n t : Nat} {F : Type} [CommSemiring F]
    (σ : VarOrder n) (P Q : MvPolynomial (Fin n) F) :
    evalMatrix σ (t := t) (P + Q) = evalMatrix σ (t := t) P + evalMatrix σ (t := t) Q := by
  ext u v; simp [evalMatrix]

/-- `evalMatrix` preserves scalar multiplication. -/
theorem evalMatrix_smul {n t : Nat} {F : Type} [CommSemiring F]
    (σ : VarOrder n) (c : F) (P : MvPolynomial (Fin n) F) :
    evalMatrix σ (t := t) (c • P) = c • evalMatrix σ (t := t) P := by
  ext u v; simp [evalMatrix]

/-- Constructive `HasFactorRank` bound for `ROABP`: if `B : ROABP R n w` agrees with `P` on all
Boolean inputs `{0, 1}^n`, then `evalMatrix B.order (t := t) P` has factor rank at most `w`. -/
theorem roabp_evalMatrix_hasFactorRank {R : Type} [CommRing R] {n w : Nat}
    (B : ROABP R n w) (t : Nat) {P : MvPolynomial (Fin n) R}
    (hagree : ∀ a : Fin n → Bool,
      MvPolynomial.eval (boolVec a) P = MvPolynomial.eval (boolVec a) B.toMvPoly) :
    HasFactorRank (evalMatrix B.order (t := t) P) w := by
  rw [evalMatrix_eq_of_bool_agree B.order hagree]
  let prefAssign (u : Fin (2 ^ t)) : Fin n → R := fun var =>
    if (B.order.varToPos var).val < t then
      if (u.val / 2 ^ (B.order.varToPos var).val) % 2 = 1 then 1 else 0
    else 0
  let suffAssign (v : Fin (2 ^ (n - t))) : Fin n → R := fun var =>
    if t ≤ (B.order.varToPos var).val then
      if (v.val / 2 ^ ((B.order.varToPos var).val - t)) % 2 = 1 then 1 else 0
    else 0
  let uVec (q : Fin w) (u : Fin (2 ^ t)) : R :=
    vecMul B.init (B.evalLayerList (RingHom.id R) (prefAssign u) ((List.finRange n).take t)) q
  let vVec (q : Fin w) (v : Fin (2 ^ (n - t))) : R :=
    ((B.evalLayerList (RingHom.id R) (suffAssign v) ((List.finRange n).drop t)) *ᵥ B.final) q
  refine ⟨uVec, vVec, ?_⟩
  ext u v
  simp only [evalMatrix, Matrix.of_apply]
  rw [ROABP.eval_toMvPoly, ROABP.eval, ROABP.evalHom_split B (RingHom.id R)
    (combineSplitAssign B.order u v) t]
  have hpref : B.evalLayerList (RingHom.id R) (combineSplitAssign B.order u v)
      ((List.finRange n).take t) =
      B.evalLayerList (RingHom.id R) (prefAssign u) ((List.finRange n).take t) := by
    unfold ROABP.evalLayerList
    congr 1
    apply List.map_congr_left
    intro k hk
    have hk_lt : k.val < t := by
      obtain ⟨i, hi_len, hi_eq⟩ := List.mem_iff_getElem.mp hk
      have hit : i < t := by simp at hi_len; omega
      simp only [List.getElem_take, List.getElem_finRange] at hi_eq
      have := congrArg Fin.val hi_eq
      dsimp at this; omega
    have heq : combineSplitAssign (F := R) B.order u v (B.order.posToVar k) =
        prefAssign u (B.order.posToVar k) := by
      simp [combineSplitAssign, prefAssign, B.order.left_inv, hk_lt]
    rw [heq]
  have hsuff : B.evalLayerList (RingHom.id R) (combineSplitAssign B.order u v)
      ((List.finRange n).drop t) =
      B.evalLayerList (RingHom.id R) (suffAssign v) ((List.finRange n).drop t) := by
    unfold ROABP.evalLayerList
    congr 1
    apply List.map_congr_left
    intro k hk
    have hk_ge : t ≤ k.val := by
      obtain ⟨i, hi_len, hi_eq⟩ := List.mem_iff_getElem.mp hk
      simp only [List.getElem_drop, List.getElem_finRange] at hi_eq
      have := congrArg Fin.val hi_eq
      dsimp at this; omega
    have heq : combineSplitAssign (F := R) B.order u v (B.order.posToVar k) =
        suffAssign v (B.order.posToVar k) := by
      have hnot : ¬ (k.val < t) := by omega
      simp [combineSplitAssign, suffAssign, B.order.left_inv, hnot, hk_ge]
    rw [heq]
  rw [hpref, hsuff]
  simp only [uVec, vVec, dotProduct, Matrix.sum_apply, Matrix.vecMulVec_apply, RingHom.id_apply]

/-- **Nisan Evaluation-Dimension Matrix-Rank Theorem (`nisan_roabp_width_ge_evalMatrix_rank`):**
Over every `[Field F]`, if an `ROABP F n w` agrees with polynomial `P` on `{0, 1}^n`, then
at every cut `t : Nat`, `(evalMatrix B.order (t := t) P).rank ≤ B.width`. -/
theorem nisan_roabp_width_ge_evalMatrix_rank {F : Type} [Field F] {n w : Nat}
    (B : ROABP F n w) (t : Nat) {P : MvPolynomial (Fin n) F}
    (hagree : ∀ a : Fin n → Bool,
      MvPolynomial.eval (boolVec a) P = MvPolynomial.eval (boolVec a) B.toMvPoly) :
    (evalMatrix B.order (t := t) P).rank ≤ B.width :=
  Matrix.rank_le_of_hasFactorRank (roabp_evalMatrix_hasFactorRank B t hagree)

/-- Subset-mask predicate on `Fin (2 ^ m)`: bit `i` of `u` is `1`. -/
def bitMem (m : Nat) (i : Fin m) (u : Fin (2 ^ m)) : Bool :=
  decide ((u.val / 2 ^ i.val) % 2 = 1)

/-- Subset relation `A ⊆ S` on bitmasks `Fin (2 ^ m)`. -/
def maskSubset (m : Nat) (A S : Fin (2 ^ m)) : Bool :=
  (List.finRange m).all fun i => !bitMem m i A || bitMem m i S

/-- Cardinality `|A|` (Hamming weight) of a bitmask `A : Fin (2 ^ m)`. -/
def maskWeight (m : Nat) (A : Fin (2 ^ m)) : Nat :=
  ((List.finRange m).filter fun i => bitMem m i A).length

/-- Zeta matrix `zetaMat m F` (`Z_{S, A} = 1` if `A ⊆ S`, `0` otherwise). -/
def zetaMat (m : Nat) (F : Type) [Zero F] [One F] : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) F :=
  Matrix.of fun S A => if maskSubset m A S then 1 else 0

/-- Möbius matrix `mobiusMat m F` (`μ_{A, B} = (-1)^{|A| - |B|}` if `B ⊆ A`, `0` otherwise). -/
def mobiusMat (m : Nat) (F : Type) [CommRing F] : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) F :=
  Matrix.of fun A B => if maskSubset m B A then (-1 : F) ^ (maskWeight m A - maskWeight m B) else 0

private theorem bitMem_mask_eq_maskExp {m : Nat} (i : Fin m) (A : Fin (2 ^ m)) :
    (if bitMem m i A then 1 else 0) = maskExp m A i := by
  simp [bitMem, maskExp]

private theorem maskSubset_iff {m : Nat} (A S : Fin (2 ^ m)) :
    maskSubset m A S = true ↔ ∀ i : Fin m, bitMem m i A = true → bitMem m i S = true := by
  unfold maskSubset
  rw [List.all_eq_true]
  constructor
  · intro h i hi
    have := h i (List.mem_finRange i)
    simp [hi] at this
    exact this
  · intro h i _
    cases ha : bitMem m i A
    · simp
    · simp [h i ha]

private theorem maskSubset_refl {m : Nat} (A : Fin (2 ^ m)) : maskSubset m A A = true :=
  (maskSubset_iff A A).mpr fun _ h => h

private theorem maskSubset_antisymm {m : Nat} {A B : Fin (2 ^ m)}
    (h1 : maskSubset m A B = true) (h2 : maskSubset m B A = true) : A = B := by
  apply maskExp_injective m
  funext i
  have ha := (maskSubset_iff A B).mp h1 i
  have hb := (maskSubset_iff B A).mp h2 i
  rw [← bitMem_mask_eq_maskExp, ← bitMem_mask_eq_maskExp]
  cases ha_b : bitMem m i A <;> cases hb_b : bitMem m i B <;> simp_all

private theorem maskSubset_trans {m : Nat} {A B C : Fin (2 ^ m)}
    (h1 : maskSubset m A B = true) (h2 : maskSubset m B C = true) : maskSubset m A C = true :=
  (maskSubset_iff A C).mpr fun i hi => (maskSubset_iff B C).mp h2 i ((maskSubset_iff A B).mp h1 i hi)

private theorem maskWeight_sub_eq {m : Nat} {A B : Fin (2 ^ m)} (h : maskSubset m B A = true) :
    maskWeight m A - maskWeight m B =
      ((List.finRange m).filter fun i => bitMem m i A && !bitMem m i B).length := by
  have hlen : ∀ xs : List (Fin m),
      (∀ i ∈ xs, bitMem m i B = true → bitMem m i A = true) →
      (xs.filter fun i => bitMem m i A).length =
        (xs.filter fun i => bitMem m i B).length +
          (xs.filter fun i => bitMem m i A && !bitMem m i B).length := by
    intro xs hxs
    induction xs with
    | nil => simp
    | cons x xs ih =>
        have hih := ih (fun i hi => hxs i (List.mem_cons_of_mem x hi))
        have hx := hxs x List.mem_cons_self
        rw [List.filter_cons, List.filter_cons, List.filter_cons]
        cases hxa : bitMem m x A <;> cases hxb : bitMem m x B
        · simp [hih]
        · exfalso; have := hx hxb; rw [hxa] at this; cases this
        · simp [hih]; omega
        · simp [hih]; omega
  have heq := hlen (List.finRange m) (fun i _ => (maskSubset_iff B A).mp h i)
  unfold maskWeight
  omega

private theorem bool_subset_prod_sum {F : Type} [CommRing F] (m : Nat)
    (b s : Fin m → Bool) (hsub : ∀ i, b i = true → s i = true) :
    (∏ i : Fin m, ((if b i then (1 : F) else if s i then 1 + (-1 : F) else 1))) =
      if b = s then 1 else 0 := by
  by_cases hbs : b = s
  · subst hbs
    simp only [↓reduceIte]
    apply Finset.prod_eq_one
    intro i _
    cases b i <;> simp
  · have hex : ∃ i : Fin m, b i = false ∧ s i = true := by
      by_contra hnone
      push Not at hnone
      apply hbs
      funext i
      cases hbi : b i <;> cases hsi : s i
      · rfl
      · exact False.elim (hnone i hbi hsi)
      · exact absurd (hsub i hbi) (by rw [hsi]; decide)
      · rfl
    obtain ⟨i₀, hb0, hs1⟩ := hex
    simp only [hbs, ↓reduceIte]
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    simp [hb0, hs1]

private theorem sum_fin_pow2_split {M : Type} [AddCommMonoid M] :
    ∀ (m : Nat) (g : (Fin m → Bool) → M),
      (∑ a : Fin (2 ^ m), g (fun i => bitMem m i a)) = ∑ f : Fin m → Bool, g f := by
  intro m g
  let e : Fin (2 ^ m) ≃ (Fin m → Bool) :=
    { toFun := fun a i => bitMem m i a
      invFun := fun f =>
        ⟨∑ i : Fin m, if f i then 2 ^ i.val else 0, by
          have hsum : (∑ i : Fin m, if f i then 2 ^ i.val else 0) ≤ ∑ i : Fin m, 2 ^ i.val :=
            Finset.sum_le_sum fun i _ => by split_ifs; exact le_refl _; exact Nat.zero_le _
          have hpow : ∀ k : Nat, (∑ i : Fin k, 2 ^ i.val) + 1 = 2 ^ k := by
            intro k
            induction k with
            | zero => simp
            | succ k ihk =>
                rw [Fin.sum_univ_succ]
                have htail : (∑ i : Fin k, 2 ^ i.succ.val) = 2 * ∑ i : Fin k, 2 ^ i.val := by
                  rw [Finset.mul_sum]
                  apply Finset.sum_congr rfl; intro i _
                  rw [Fin.val_succ, Nat.pow_succ']
                simp only [Fin.val_zero, Nat.pow_zero, htail]
                rw [Nat.pow_succ']
                omega
          have hlt := hpow m
          omega⟩
      left_inv := fun a => by
        apply maskExp_injective m
        funext i
        rw [← bitMem_mask_eq_maskExp, ← bitMem_mask_eq_maskExp]
        -- Bit decomposition matches `bitMem`:
        have hbit : ∀ (k : Nat) (f : Fin k → Bool) (j : Fin k),
            ((∑ i : Fin k, if f i then 2 ^ i.val else 0) / 2 ^ j.val) % 2 =
              if f j then 1 else 0 := by
          intro k
          induction k with
          | zero => intro f j; exact Fin.elim0 j
          | succ k ihk =>
              intro f j
              rw [Fin.sum_univ_succ]
              have htail : (∑ i : Fin k, if f i.succ then 2 ^ i.succ.val else 0) =
                  2 * ∑ i : Fin k, if f i.succ then 2 ^ i.val else 0 := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl; intro i _
                split_ifs <;> simp [Nat.pow_succ']
              simp only [Fin.val_zero, Nat.pow_zero, htail]
              refine Fin.cases ?_ (fun j' => ?_) j
              · simp only [Fin.val_zero, Nat.pow_zero, Nat.div_one]
                cases f 0 <;> simp [Nat.add_mul_mod_self_left]
              · simp only [Fin.val_succ, Nat.pow_succ']
                rw [← Nat.div_div_eq_div_mul]
                have h01 : (if f 0 then 1 else 0) < 2 := by split_ifs <;> omega
                have hdiv2 : ((if f 0 then 1 else 0) +
                    2 * ∑ i : Fin k, if f i.succ then 2 ^ i.val else 0) / 2 =
                    ∑ i : Fin k, if f i.succ then 2 ^ i.val else 0 := by
                  rw [Nat.add_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h01, Nat.add_zero]
                rw [hdiv2]
                exact ihk (fun i => f i.succ) j'
        have hb := hbit m (fun j => bitMem m j a) i
        change (if decide (((∑ j : Fin m, if bitMem m j a then 2 ^ j.val else 0) / 2 ^ i.val) % 2 = 1)
          then 1 else 0) = if bitMem m i a then 1 else 0
        rw [hb]
        cases bitMem m i a <;> simp
      right_inv := fun f => by
        funext j
        have hbit : ∀ (k : Nat) (f : Fin k → Bool) (j : Fin k),
            ((∑ i : Fin k, if f i then 2 ^ i.val else 0) / 2 ^ j.val) % 2 =
              if f j then 1 else 0 := by
          intro k
          induction k with
          | zero => intro f j; exact Fin.elim0 j
          | succ k ihk =>
              intro f j
              rw [Fin.sum_univ_succ]
              have htail : (∑ i : Fin k, if f i.succ then 2 ^ i.succ.val else 0) =
                  2 * ∑ i : Fin k, if f i.succ then 2 ^ i.val else 0 := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl; intro i _
                split_ifs <;> simp [Nat.pow_succ']
              simp only [Fin.val_zero, Nat.pow_zero, htail]
              refine Fin.cases ?_ (fun j' => ?_) j
              · simp only [Fin.val_zero, Nat.pow_zero, Nat.div_one]
                cases f 0 <;> simp [Nat.add_mul_mod_self_left]
              · simp only [Fin.val_succ, Nat.pow_succ']
                rw [← Nat.div_div_eq_div_mul]
                have h01 : (if f 0 then 1 else 0) < 2 := by split_ifs <;> omega
                have hdiv2 : ((if f 0 then 1 else 0) +
                    2 * ∑ i : Fin k, if f i.succ then 2 ^ i.val else 0) / 2 =
                    ∑ i : Fin k, if f i.succ then 2 ^ i.val else 0 := by
                  rw [Nat.add_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h01, Nat.add_zero]
                rw [hdiv2]
                exact ihk (fun i => f i.succ) j'
        dsimp only [bitMem]
        rw [hbit m f j]
        cases f j <;> simp }
  exact Equiv.sum_comp e g

/-- **Subset Möbius Inversion Identity (`mobiusMat_mul_zetaMat`):**
Over every commutative ring `F`, `mobiusMat m F * zetaMat m F = 1`. -/
theorem mobiusMat_mul_zetaMat (m : Nat) (F : Type) [CommRing F] :
    mobiusMat m F * zetaMat m F = 1 := by
  classical
  ext S B
  dsimp only [Matrix.mul_apply, mobiusMat, zetaMat, Matrix.of_apply, Matrix.one_apply]
  by_cases hBS : maskSubset m B S = true
  · have hsum_eq : (∑ A : Fin (2 ^ m),
        (if maskSubset m A S then (-1 : F) ^ (maskWeight m S - maskWeight m A) else 0) *
          (if maskSubset m B A then 1 else 0)) =
        ∑ A : Fin (2 ^ m),
          ∏ i : Fin m, if bitMem m i B then (if bitMem m i A then 1 else 0)
            else if bitMem m i S then (if bitMem m i A then 1 else -1) else (if bitMem m i A then 0 else 1) := by
      apply Finset.sum_congr rfl; intro A _
      by_cases hAS : maskSubset m A S = true <;> by_cases hBA : maskSubset m B A = true
      · simp only [hAS, hBA, ↓reduceIte, mul_one]
        rw [maskWeight_sub_eq hAS]
        have hdiff_pow : (-1 : F) ^ ((List.finRange m).filter fun i => bitMem m i S && !bitMem m i A).length =
            ∏ i : Fin m, if bitMem m i S && !bitMem m i A then -1 else 1 := by
          have hgen : ∀ (xs : List (Fin m)) (hnd : xs.Nodup),
              (-1 : F) ^ (xs.filter fun i => bitMem m i S && !bitMem m i A).length =
                ∏ i ∈ xs.toFinset, if bitMem m i S && !bitMem m i A then -1 else 1 := by
            intro xs hnd
            induction xs with
            | nil => simp
            | cons x xs ih =>
                rw [List.nodup_cons] at hnd
                have hx_not : x ∉ xs.toFinset := by simpa using hnd.1
                rw [List.toFinset_cons, Finset.prod_insert hx_not, List.filter_cons]
                cases hcond : bitMem m x S && !bitMem m x A
                · simp [ih hnd.2]
                · simp [ih hnd.2, pow_succ']
          have hto : (List.finRange m).toFinset = Finset.univ := by ext i; simp
          have h0 := hgen (List.finRange m) (List.nodup_finRange m)
          rwa [hto] at h0
        rw [hdiff_pow]
        apply Finset.prod_congr rfl; intro i _
        have h1 := (maskSubset_iff A S).mp hAS i
        have h2 := (maskSubset_iff B A).mp hBA i
        cases hbi : bitMem m i B <;> cases hai : bitMem m i A <;> cases hsi : bitMem m i S <;>
          simp_all
      · simp [hAS, hBA]
        have hex : ∃ i : Fin m, bitMem m i B = true ∧ bitMem m i A = false := by
          by_contra hnone; push Not at hnone
          apply hBA; apply (maskSubset_iff B A).mpr; intro i hi
          cases ha : bitMem m i A
          · exact False.elim (hnone i hi ha)
          · rfl
        obtain ⟨i₀, hb1, ha0⟩ := hex
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        simp [hb1, ha0]
      · simp [hAS, hBA]
        have hex : ∃ i : Fin m, bitMem m i A = true ∧ bitMem m i S = false := by
          by_contra hnone; push Not at hnone
          apply hAS; apply (maskSubset_iff A S).mpr; intro i hi
          cases hs : bitMem m i S
          · exact False.elim (hnone i hi hs)
          · rfl
        obtain ⟨i₀, ha1, hs0⟩ := hex
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        have hb0 : bitMem m i₀ B = false := by
          cases hb : bitMem m i₀ B
          · rfl
          · have := (maskSubset_iff B S).mp hBS i₀ hb; rw [hs0] at this; cases this
        simp [hb0, ha1, hs0]
      · simp [hAS, hBA]
        have hex : ∃ i : Fin m, bitMem m i B = true ∧ bitMem m i A = false := by
          by_contra hnone; push Not at hnone
          apply hBA; apply (maskSubset_iff B A).mpr; intro i hi
          cases ha : bitMem m i A
          · exact False.elim (hnone i hi ha)
          · rfl
        obtain ⟨i₀, hb1, ha0⟩ := hex
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        simp [hb1, ha0]
    rw [hsum_eq, sum_fin_pow2_split m (fun f => ∏ i : Fin m,
      if bitMem m i B then (if f i then 1 else 0)
      else if bitMem m i S then (if f i then 1 else -1) else (if f i then 0 else 1))]
    rw [← Fintype.prod_sum (fun i (b : Bool) =>
      if bitMem m i B then (if b then (1 : F) else 0)
      else if bitMem m i S then (if b then 1 else -1) else (if b then 0 else 1))]
    have hprod_sum : (∏ i : Fin m, ∑ b : Bool,
        if bitMem m i B then (if b then (1 : F) else 0)
        else if bitMem m i S then (if b then 1 else -1) else (if b then 0 else 1)) =
        ∏ i : Fin m, (if bitMem m i B then (1 : F) else if bitMem m i S then 1 + (-1 : F) else 1) := by
      apply Finset.prod_congr rfl; intro i _
      cases bitMem m i B <;> cases bitMem m i S <;> simp
    rw [hprod_sum, bool_subset_prod_sum m (fun i => bitMem m i B) (fun i => bitMem m i S)
      ((maskSubset_iff B S).mp hBS)]
    by_cases hSB : S = B
    · subst hSB; simp
    · have hne : (fun i => bitMem m i B) ≠ (fun i => bitMem m i S) := by
        intro heq; apply hSB; apply maskExp_injective m; funext i
        rw [← bitMem_mask_eq_maskExp, ← bitMem_mask_eq_maskExp, congrFun heq i]
      simp [hSB, hne]
  · have hne : S ≠ B := fun h => by subst h; exact hBS (maskSubset_refl _)
    simp only [hne, ↓reduceIte]
    apply Finset.sum_eq_zero; intro A _
    by_cases hAS : maskSubset m A S = true <;> by_cases hBA : maskSubset m B A = true
    · exfalso; exact hBS (maskSubset_trans hBA hAS)
    · simp [hAS, hBA]
    · simp [hAS, hBA]
    · simp [hAS, hBA]

/-- Transpose of `mobiusMat_mul_zetaMat`: `(zetaMat m F)ᵀ * (mobiusMat m F)ᵀ = 1`. -/
theorem zetaMat_transpose_mul_mobiusMat_transpose (m : Nat) (F : Type) [CommRing F] :
    (zetaMat m F)ᵀ * (mobiusMat m F)ᵀ = 1 := by
  rw [← Matrix.transpose_mul, mobiusMat_mul_zetaMat, Matrix.transpose_one]

/-- Rank transfer across `zetaMat` congruence: for any `2^m × 2^m` diagonal matrix `D`,
`rank (zetaMat m F * D * (zetaMat m F)ᵀ) = rank D`. -/
theorem rank_zeta_congruence {m : Nat} {F : Type} [Field F]
    (D : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) F) :
    (zetaMat m F * D * (zetaMat m F)ᵀ).rank = D.rank := by
  apply le_antisymm
  · exact (Matrix.rank_mul_le_left (zetaMat m F * D) (zetaMat m F)ᵀ).trans
      (Matrix.rank_mul_le_right (zetaMat m F) D)
  · have hinv : mobiusMat m F * ((zetaMat m F * D * (zetaMat m F)ᵀ) * (mobiusMat m F)ᵀ) = D := by
      calc mobiusMat m F * ((zetaMat m F * D * (zetaMat m F)ᵀ) * (mobiusMat m F)ᵀ)
          = (mobiusMat m F * zetaMat m F) * D * ((zetaMat m F)ᵀ * (mobiusMat m F)ᵀ) := by
            simp only [Matrix.mul_assoc]
        _ = 1 * D * 1 := by rw [mobiusMat_mul_zetaMat, zetaMat_transpose_mul_mobiusMat_transpose]
        _ = D := by simp
    conv_lhs => rw [← hinv]
    exact (Matrix.rank_mul_le_right (mobiusMat m F)
      ((zetaMat m F * D * (zetaMat m F)ᵀ) * (mobiusMat m F)ᵀ)).trans
      (Matrix.rank_mul_le_left (zetaMat m F * D * (zetaMat m F)ᵀ) (mobiusMat m F)ᵀ)

/-- Explicit bipartite equality/inner-product polynomial `∏_{i < m} (1 + x_i y_i)` in
`2 * m` variables. -/
noncomputable def pairEqPoly (m : Nat) (F : Type) [CommSemiring F] : MvPolynomial (Fin (2 * m)) F :=
  ∏ i : Fin m, (1 + MvPolynomial.X ⟨i.val, by omega⟩ * MvPolynomial.X ⟨m + i.val, by omega⟩)

/-- **Exact `evalMatrix` Identity for `pairEqPoly`:**
`evalMatrix (VarOrder.id (2 * m)) (t := m) (pairEqPoly m F)` reindexed via `2 * m - m = m` equals
`zetaMat m F * (zetaMat m F)ᵀ`. -/
theorem evalMatrix_pairEqPoly (m : Nat) (F : Type) [CommRing F] :
    (evalMatrix (VarOrder.id (2 * m)) (t := m) (pairEqPoly m F)).reindex
      (Equiv.refl (Fin (2 ^ m))) (finCongr (congrArg (2 ^ ·) (by omega : 2 * m - m = m))) =
      zetaMat m F * (zetaMat m F)ᵀ := by
  classical
  ext u v
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.coe_refl, id_eq,
    evalMatrix, pairEqPoly, Matrix.of_apply, map_prod, map_add, map_one, map_mul,
    MvPolynomial.eval_X, Matrix.mul_apply, zetaMat, Matrix.transpose_apply]
  have hL : ∀ i : Fin m,
      combineSplitAssign (F := F) (VarOrder.id (2 * m)) u
        ((finCongr (congrArg (2 ^ ·) (by omega : 2 * m - m = m))).symm v) ⟨i.val, by omega⟩ =
        if bitMem m i u then 1 else 0 := fun i => by
    by_cases hbit : (u.val / 2 ^ i.val) % 2 = 1
    · simp [combineSplitAssign, VarOrder.id, i.isLt, bitMem, hbit]
    · simp [combineSplitAssign, VarOrder.id, i.isLt, bitMem, hbit]
  have hR : ∀ i : Fin m,
      combineSplitAssign (F := F) (VarOrder.id (2 * m)) u
        ((finCongr (congrArg (2 ^ ·) (by omega : 2 * m - m = m))).symm v) ⟨m + i.val, by omega⟩ =
        if bitMem m i v then 1 else 0 := fun i => by
    have hnot : ¬ (m + i.val < m) := by omega
    by_cases hbit : (v.val / 2 ^ i.val) % 2 = 1
    · simp [combineSplitAssign, VarOrder.id, hnot, bitMem, hbit]
    · simp [combineSplitAssign, VarOrder.id, hnot, bitMem, hbit]
  simp only [hL, hR]
  have hprod_sum : (∏ i : Fin m, (1 + (if bitMem m i u then (1 : F) else 0) *
      (if bitMem m i v then 1 else 0))) =
      ∑ f : Fin m → Bool, ∏ i : Fin m,
        (if f i then (if bitMem m i u && bitMem m i v then (1 : F) else 0) else 1) := by
    calc (∏ i : Fin m, (1 + (if bitMem m i u then (1 : F) else 0) *
          (if bitMem m i v then 1 else 0)))
        = ∏ i : Fin m, ∑ b : Bool,
            (if b then (if bitMem m i u && bitMem m i v then (1 : F) else 0) else 1) := by
          apply Finset.prod_congr rfl; intro i _
          cases bitMem m i u <;> cases bitMem m i v
          · simp
          · simp
          · simp
          · simp; ring
      _ = ∑ f : Fin m → Bool, ∏ i : Fin m,
            (if f i then (if bitMem m i u && bitMem m i v then (1 : F) else 0) else 1) :=
          Fintype.prod_sum _
  rw [hprod_sum, ← sum_fin_pow2_split m (fun f => ∏ i : Fin m,
    if f i then (if bitMem m i u && bitMem m i v then (1 : F) else 0) else 1)]
  apply Finset.sum_congr rfl; intro A _
  by_cases hAu : maskSubset m A u = true <;> by_cases hAv : maskSubset m A v = true
  · simp [hAu, hAv]
    apply Finset.prod_eq_one; intro i _
    by_cases ha : bitMem m i A = true
    · simp [ha, (maskSubset_iff A u).mp hAu i ha, (maskSubset_iff A v).mp hAv i ha]
    · simp [ha]
  · simp [hAu, hAv]
    have hex : ∃ i : Fin m, bitMem m i A = true ∧ bitMem m i v = false := by
      by_contra hnone; push Not at hnone
      apply hAv; apply (maskSubset_iff A v).mpr; intro i hi
      cases hv : bitMem m i v
      · exact False.elim (hnone i hi hv)
      · rfl
    obtain ⟨i₀, ha1, hv0⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    simp [ha1, hv0]
  · simp [hAu, hAv]
    have hex : ∃ i : Fin m, bitMem m i A = true ∧ bitMem m i u = false := by
      by_contra hnone; push Not at hnone
      apply hAu; apply (maskSubset_iff A u).mpr; intro i hi
      cases hu : bitMem m i u
      · exact False.elim (hnone i hi hu)
      · rfl
    obtain ⟨i₀, ha1, hu0⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    simp [ha1, hu0]
  · simp [hAu, hAv]
    have hex : ∃ i : Fin m, bitMem m i A = true ∧ bitMem m i u = false := by
      by_contra hnone; push Not at hnone
      apply hAu; apply (maskSubset_iff A u).mpr; intro i hi
      cases hu : bitMem m i u
      · exact False.elim (hnone i hi hu)
      · rfl
    obtain ⟨i₀, ha1, hu0⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    simp [ha1, hu0]

/-- Over every `[Field F]`, `evalMatrix (VarOrder.id (2 * m)) (t := m) (pairEqPoly m F)` has
exact full rank `2 ^ m`. -/
theorem evalMatrix_pairEqPoly_rank_eq (m : Nat) (F : Type) [Field F] :
    (evalMatrix (VarOrder.id (2 * m)) (t := m) (pairEqPoly m F)).rank = 2 ^ m := by
  have hreindex : (evalMatrix (VarOrder.id (2 * m)) (t := m) (pairEqPoly m F)).rank =
      ((evalMatrix (VarOrder.id (2 * m)) (t := m) (pairEqPoly m F)).reindex
        (Equiv.refl (Fin (2 ^ m))) (finCongr (congrArg (2 ^ ·) (by omega : 2 * m - m = m)))).rank := by
    exact (Matrix.rank_reindex _ _ _).symm
  rw [hreindex, evalMatrix_pairEqPoly]
  have h1 : zetaMat m F * (zetaMat m F)ᵀ = zetaMat m F * 1 * (zetaMat m F)ᵀ := by simp
  rw [h1, rank_zeta_congruence, Matrix.rank_one, Fintype.card_fin]

/-- **Unconditional Exponential `ROABP` Width & Size Lower Bound (`roabp_exp_width_lower_bound`):**
Over every `[Field F]`, any `ROABP F (2 * m) w` under the split ordering `VarOrder.id (2 * m)`
that agrees with `pairEqPoly m F` on `{0, 1}^{2 * m}` (in particular, any `ROABP` computing
`pairEqPoly m F` formally) must satisfy `2 ^ m ≤ B.width` and `2 ^ m ≤ B.size`. -/
theorem roabp_exp_width_lower_bound {F : Type} [Field F] {m w : Nat}
    (B : ROABP F (2 * m) w) (hord : B.order = VarOrder.id (2 * m))
    (hagree : ∀ a : Fin (2 * m) → Bool,
      MvPolynomial.eval (boolVec a) (pairEqPoly m F) = MvPolynomial.eval (boolVec a) B.toMvPoly) :
    2 ^ m ≤ B.width ∧ 2 ^ m ≤ B.size := by
  have hrank := nisan_roabp_width_ge_evalMatrix_rank B m hagree
  rw [hord, evalMatrix_pairEqPoly_rank_eq] at hrank
  exact ⟨hrank, le_trans hrank B.width_le_size.2⟩

end PNP.ROABPAndEvalDimension
