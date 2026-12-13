/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CommROABPFiniteDiffOperatorCore
import PNP.SaxenaDiagonalDualityPITCore
import PNP.NisanWigdersonESymDepth3LB
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Basic.Real.Basic

/-!
# Commutative Matrix Algebras, Linear Basis Lift, & Bezout Idempotents (`RT22`)

This module establishes the black-box-free algebraic core for C. Ramya and Anamay Tengse,
*"On Finer Separations Between Subclasses of Read-Once Oblivious ABPs"*, *STACS 2022*, LIPIcs
Vol. 219, pp. 53:1–53:18 (`doi:10.4230/LIPIcs.STACS.2022.53`, `arXiv:2201.06432`,
`doi:10.48550/arXiv.2201.06432`), replacing `[MMM93]` and `[MS95]` completely via finite-dimensional
algebra:

1. **Diagonal `ROABP` Equivalence (`Observation 4.1`), Tensor Rank (`Remark 1.14`), & Base
   Constructions (`Section 1`):**
   - Establishes `HasDiagROABPWidth.of_width_le_one`, `HasDiagROABPWidth.mono`, and the exact
     equivalence `diagROABP_iff_sumOfUnivProds` between width-`w` diagonal `ROABP`s and sums
     of at most `w` separable univariate products `SumOfUnivProds`.
   - Formalizes `RT22` `Constructions 1.3–1.4` (`ESym^d_n` commutative `ROABP` and Ben-Or
     diagonal `ROABP`) and `Constructions 1.6–1.7` (`(∑ x_i)^d` via Saxena duality).
2. **Commutative `ROABP` Matrix Subalgebra & Linear Basis Lift (`Section 2`):**
   - Extracts the unital commutative `F`-subalgebra `ROABPAlg B ≤ Matrix (Fin w) (Fin w) F`
     (`dim_F ≤ w^2`) from any `IsCommutativeROABP B`.
   - Lifts every layer matrix `A_{k,r}` linearly in an `F`-basis of `ROABPAlg B` to construct
     `liftROABPPoly B b : MvPolynomial (Fin m) (MvPolynomial (Fin n) F)` of `t`-degree **`≤ n`**
     (improving the printed `n * w^2` bound), recovering `B.toMvPoly` identically under the linear
     functional `roabpEvalFunctional B` and yielding a single `UnivProdGate F n` at any point `y`.
3. **Complete Bezout Orthogonal-Idempotent Splitting & Dimension-Drop Nilpotency (`Section 3`):**
   - Over `[Field F] [IsAlgClosed F]`, splits minimal polynomials using `IsAlgClosed.exists_root`
     and univariate Bezout coprimality (`IsCoprime ((X - C α)^e) q`) into pairwise orthogonal
     idempotents `R ≅ ∏_u R_u` (`∑ m_u = m ≤ w^2`), where each local factor `R_u` satisfies
     `IsLocalScalarAlg F R_u` with explicit `AlgHom` `χ_u : R →ₐ[F] F`.
   - Proves `localScalarAlg_pow_finrank_eq_bot` (`𝔪_u^{m_u} = 0`) in elementary dimension-drop
     style without determinants, plus the real-rotation `2 × 2` matrix counterexample demonstrating
     the necessity of `[IsAlgClosed F]`.
-/

set_option autoImplicit false

namespace PNP.RT22CommAlgebraBezoutCore

open scoped BigOperators
open Matrix
open PNP.AlgebraicNaturalProofsCore
open PNP.Depth3HomogeneousCircuitAndPDCore
open PNP.ROABPAndEvalDimension
open PNP.CommROABPFiniteDiffOperatorCore
open PNP.SaxenaDiagonalDualityPITCore
open PNP.NisanWigdersonESymDepth3LB

/-! ## Section 1: Diagonal `ROABP`s, `SumOfUnivProds`, & `RT22` Base Constructions -/

section DiagROABPEquiv

/-- Every `ROABP` of width `≤ 1` is automatically diagonal. -/
theorem isDiagonalROABP_of_width_le_one {R : Type} [Zero R] {n w : Nat}
    (hw : w ≤ 1) (B : ROABP R n w) : IsDiagonalROABP B := by
  intro k A _ i j hij
  exact absurd (Fin.ext (by omega)) hij

/-- Width-`0` or width-`1` commutative `ROABP`s are already diagonal of the same width. -/
theorem HasDiagROABPWidth.of_width_le_one {R : Type} [CommRing R] {n w : Nat}
    {f : MvPolynomial (Fin n) R} (hw : w ≤ 1) (hcomm : HasCommROABPWidth R f w) :
    HasDiagROABPWidth R f w := by
  obtain ⟨B, _, hB⟩ := hcomm
  exact ⟨B, isDiagonalROABP_of_width_le_one hw B, hB⟩

/-- Zero-width diagonal `ROABP` computing `0`. -/
def zeroDiagROABP (R : Type) [Zero R] (n : Nat) : ROABP R n 0 where
  order := VarOrder.id n
  init := Fin.elim0
  layers := fun _ => []
  final := Fin.elim0

/-- `zeroDiagROABP R n` is diagonal and computes `0`. -/
theorem zeroDiagROABP_spec (R : Type) [CommRing R] (n : Nat) :
    IsDiagonalROABP (zeroDiagROABP R n) ∧ (zeroDiagROABP R n).toMvPoly = 0 := by
  refine ⟨fun _ _ _ i => Fin.elim0 i, ?_⟩
  simp [ROABP.toMvPoly, ROABP.evalHom, zeroDiagROABP, dotProduct]

private theorem diag_prodMatList {S : Type} [CommRing S] {w : Nat} :
    ∀ (ms : List (Matrix (Fin w) (Fin w) S)),
      (∀ M ∈ ms, ∀ i j : Fin w, i ≠ j → M i j = 0) →
      ∀ i j : Fin w, prodMatList ms i j =
        if i = j then (ms.map fun M => M i i).prod else 0
  | [], _, i, j => by
      by_cases hij : i = j
      · subst hij; simp [prodMatList]
      · simp [prodMatList, hij]
  | M :: ms, hms, i, j => by
      have hM : ∀ a b : Fin w, a ≠ b → M a b = 0 := hms M List.mem_cons_self
      have htail := diag_prodMatList ms (fun A hA => hms A (List.mem_cons_of_mem M hA))
      simp only [prodMatList, Matrix.mul_apply, List.map_cons, List.prod_cons]
      rw [Finset.sum_eq_single i]
      · rw [htail i j]
        by_cases hij : i = j <;> simp [hij]
      · intro k _ hki
        rw [hM i k (Ne.symm hki), zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i) hi

private theorem evalMatPoly_diag {R S : Type} [CommRing R] [CommRing S] {w : Nat}
    (ι : R →+* S) (s : S) :
    ∀ (mp : MatPoly R w), (∀ A ∈ mp, ∀ i j : Fin w, i ≠ j → A i j = 0) →
      ∀ i j : Fin w, i ≠ j → evalMatPoly ι s mp i j = 0
  | [], _, i, j, _ => by simp [evalMatPoly]
  | A :: As, hmp, i, j, hij => by
      have hA := hmp A List.mem_cons_self i j hij
      have hAs := evalMatPoly_diag ι s As (fun B hB => hmp B (List.mem_cons_of_mem A hB)) i j hij
      simp [evalMatPoly, hA, hAs]

private noncomputable def diagLayerToPoly {R : Type} [CommSemiring R] {w : Nat}
    (mp : MatPoly R w) (u : Fin w) : Polynomial R :=
  match mp with
  | [] => 0
  | A :: As => Polynomial.C (A u u) + Polynomial.X * diagLayerToPoly As u

private theorem aeval_diagLayerToPoly {R S : Type} [CommRing R] [CommRing S] {w : Nat}
    (ι : R →+* S) (s : S) (u : Fin w) (mp : MatPoly R w) :
    evalMatPoly ι s mp u u =
      Polynomial.eval s ((diagLayerToPoly mp u).map ι) := by
  induction mp with
  | nil => simp [evalMatPoly, diagLayerToPoly]
  | cons A As ih =>
      simp only [evalMatPoly, diagLayerToPoly, Matrix.add_apply, Matrix.map_apply,
        Matrix.smul_apply, smul_eq_mul, Polynomial.map_add, Polynomial.map_C,
        Polynomial.map_mul, Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_mul, Polynomial.eval_X]
      rw [ih]

/-- Convert a `SumOfUnivProds R n` into an explicit diagonal `ROABP` of width `w` whenever
`S.gates.length ≤ w` (padding extra rows/columns by zero). -/
noncomputable def sumOfUnivProdsToDiagROABP {R : Type} [CommRing R] {n : Nat}
    (S : SumOfUnivProds R n) (w D : Nat) : ROABP R n w where
  order := VarOrder.id n
  init := fun u => if h : u.val < S.gates.length then S.gates[u.val].coeff else 0
  layers := fun v => (List.range (D + 1)).map fun r =>
    Matrix.diagonal fun u : Fin w =>
      if h : u.val < S.gates.length then (S.gates[u.val].factors v).coeff r else 0
  final := fun u => if _ : u.val < S.gates.length then 1 else 0

/-- `sumOfUnivProdsToDiagROABP` is diagonal. -/
theorem sumOfUnivProdsToDiagROABP_isDiagonal {R : Type} [CommRing R] {n : Nat}
    (S : SumOfUnivProds R n) (w D : Nat) :
    IsDiagonalROABP (sumOfUnivProdsToDiagROABP S w D) := by
  intro v A hA i j hij
  rcases List.mem_map.mp hA with ⟨r, _, rfl⟩
  exact Matrix.diagonal_apply_ne _ hij

private theorem evalMatPoly_diagonal_range_gen {R S : Type} [CommRing R] [CommRing S] {w : Nat}
    (ι : R →+* S) (f : Fin w → Polynomial R) (s : S) (u : Fin w) :
    ∀ (d : Nat),
      evalMatPoly ι s ((List.range d).map fun r => Matrix.diagonal fun i => (f i).coeff r) u u =
        ∑ r ∈ Finset.range d, ι ((f u).coeff r) * s ^ r := by
  intro d
  have haux : ∀ (a d : Nat),
      evalMatPoly ι s ((List.range d).map fun r =>
        Matrix.diagonal fun i => (f i).coeff (a + r)) u u =
        ∑ r ∈ Finset.range d, ι ((f u).coeff (a + r)) * s ^ r := by
    intro a d
    induction d generalizing a with
    | zero => simp [evalMatPoly]
    | succ d ih =>
        have hstep : (List.range (d + 1)).map
              (fun r => Matrix.diagonal fun i => (f i).coeff (a + r)) =
            (Matrix.diagonal fun i => (f i).coeff a) ::
              ((List.range d).map fun r => Matrix.diagonal fun i => (f i).coeff ((a + 1) + r)) := by
          rw [List.range_succ_eq_map, List.map_cons]
          simp only [add_zero, List.map_map, Function.comp_def]
          congr 1
          refine List.map_congr_left fun r _ => ?_
          congr 1; funext i; congr 1; omega
        rw [hstep, evalMatPoly]
        simp only [Matrix.add_apply, Matrix.map_apply, Matrix.diagonal_apply_eq,
          Matrix.smul_apply, smul_eq_mul]
        rw [ih (a + 1), Finset.sum_range_succ', Finset.mul_sum, add_comm]
        simp only [pow_zero, mul_one]
        congr 1
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [show a + (r + 1) = a + 1 + r by omega, pow_succ']
        ring
  simpa using haux 0 d

/-- `sumOfUnivProdsToDiagROABP` computes `S.toMvPoly` identically whenever `S.gates.length ≤ w`
and `D` bounds the univariate degrees in `S`. -/
theorem sumOfUnivProdsToDiagROABP_toMvPoly {R : Type} [CommRing R] {n : Nat}
    (S : SumOfUnivProds R n) {w D : Nat} (hle : S.gates.length ≤ w)
    (hD : ∀ g ∈ S.gates, ∀ v : Fin n, (g.factors v).natDegree ≤ D) :
    (sumOfUnivProdsToDiagROABP S w D).toMvPoly = S.toMvPoly := by
  set B := sumOfUnivProdsToDiagROABP S w D
  have hdiag : IsDiagonalROABP B := sumOfUnivProdsToDiagROABP_isDiagonal S w D
  let facFn (v : Fin n) (u : Fin w) : Polynomial R :=
    if h : u.val < S.gates.length then S.gates[u.val].factors v else 0
  have hlayer_diag : ∀ ks : List (Fin n),
      ∀ M ∈ (ks.map fun k => evalMatPoly (MvPolynomial.C : R →+* MvPolynomial (Fin n) R)
        (MvPolynomial.X (B.order.posToVar k)) (B.layers k)),
      ∀ i j : Fin w, i ≠ j → M i j = 0 := by
    intro ks M hM i j hij
    rcases List.mem_map.mp hM with ⟨k, _, rfl⟩
    exact evalMatPoly_diag _ _ _ (fun A hA => hdiag k A hA) i j hij
  have heval_mat : ∀ (v : Fin n) (u : Fin w),
      evalMatPoly (MvPolynomial.C : R →+* MvPolynomial (Fin n) R)
        (MvPolynomial.X v) ((sumOfUnivProdsToDiagROABP S w D).layers v) u u =
        Polynomial.aeval (MvPolynomial.X v) (facFn v u) := by
    intro v u
    have hlayer_eq : (sumOfUnivProdsToDiagROABP S w D).layers v =
        (List.range (D + 1)).map fun r => Matrix.diagonal fun i => (facFn v i).coeff r := by
      refine List.map_congr_left fun r _ => ?_
      congr 1; funext i
      dsimp only [facFn]
      split_ifs <;> simp
    rw [hlayer_eq, evalMatPoly_diagonal_range_gen]
    have hdeg : (facFn v u).natDegree ≤ D := by
      dsimp only [facFn]
      split_ifs with hu
      · exact hD S.gates[u.val] (List.getElem_mem hu) v
      · simp
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [Algebra.smul_def, MvPolynomial.algebraMap_eq]
  unfold ROABP.toMvPoly ROABP.evalHom ROABP.evalLayerList
  have hprod := diag_prodMatList
    ((List.finRange n).map fun k => evalMatPoly (MvPolynomial.C : R →+* MvPolynomial (Fin n) R)
      (MvPolynomial.X (B.order.posToVar k)) (B.layers k)) (hlayer_diag _)
  simp only [dotProduct, Matrix.vecMul]
  have hrow : ∀ j : Fin w,
      (∑ i : Fin w,
        MvPolynomial.C (B.init i) *
          prodMatList ((List.finRange n).map fun k =>
            evalMatPoly (MvPolynomial.C : R →+* MvPolynomial (Fin n) R)
              (MvPolynomial.X (B.order.posToVar k)) (B.layers k)) i j) =
        MvPolynomial.C (B.init j) *
          (((List.finRange n).map fun k =>
            evalMatPoly (MvPolynomial.C : R →+* MvPolynomial (Fin n) R)
              (MvPolynomial.X (B.order.posToVar k)) (B.layers k)).map fun M => M j j).prod := by
    intro j
    rw [Finset.sum_eq_single j]
    · simp only [hprod j j, ↓reduceIte]
    · intro i _ hij
      simp only [hprod i j, hij, ↓reduceIte, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  simp_rw [hrow]
  have hsum_w : (∑ j : Fin w, MvPolynomial.C (B.init j) *
      (((List.finRange n).map fun k =>
        evalMatPoly (MvPolynomial.C : R →+* MvPolynomial (Fin n) R)
          (MvPolynomial.X (B.order.posToVar k)) (B.layers k)).map fun M => M j j).prod *
      MvPolynomial.C (B.final j)) =
      ∑ u : Fin S.gates.length, S.gates[u.val].toMvPoly := by
    have hterm_pos : ∀ (j : Fin w) (hj : j.val < S.gates.length),
        MvPolynomial.C (B.init j) *
          (((List.finRange n).map fun k =>
            evalMatPoly (MvPolynomial.C : R →+* MvPolynomial (Fin n) R)
              (MvPolynomial.X (B.order.posToVar k)) (B.layers k)).map fun M => M j j).prod *
          MvPolynomial.C (B.final j) = S.gates[j.val].toMvPoly := by
      intro j hj
      have hprod_eq : (((List.finRange n).map fun k =>
            evalMatPoly (MvPolynomial.C : R →+* MvPolynomial (Fin n) R)
              (MvPolynomial.X (B.order.posToVar k)) (B.layers k)).map fun M => M j j).prod =
          ∏ k : Fin n, Polynomial.aeval (MvPolynomial.X k : MvPolynomial (Fin n) R)
            (S.gates[j.val].factors k) := by
        have hfn : List.ofFn (fun k : Fin n =>
            evalMatPoly (MvPolynomial.C : R →+* MvPolynomial (Fin n) R)
              (MvPolynomial.X (B.order.posToVar k)) (B.layers k) j j) =
            ((List.finRange n).map fun k =>
              evalMatPoly (MvPolynomial.C : R →+* MvPolynomial (Fin n) R)
                (MvPolynomial.X (B.order.posToVar k)) (B.layers k)).map fun M => M j j := by
          apply List.ext_getElem (by simp)
          intro i _ _; simp
        rw [← hfn, Fin.prod_ofFn]
        refine Finset.prod_congr rfl fun k _ => ?_
        have hev := heval_mat k j
        dsimp only [B, VarOrder.id, facFn] at hev ⊢
        simp only [hj, ↓reduceDIte] at hev
        exact hev
      rw [hprod_eq]
      dsimp only [B, sumOfUnivProdsToDiagROABP]
      simp only [hj, ↓reduceDIte, map_one, mul_one]
      unfold UnivProdGate.toMvPoly
      congr 1
    have hterm_neg : ∀ (j : Fin w), ¬ j.val < S.gates.length →
        MvPolynomial.C (B.init j) *
          (((List.finRange n).map fun k =>
            evalMatPoly (MvPolynomial.C : R →+* MvPolynomial (Fin n) R)
              (MvPolynomial.X (B.order.posToVar k)) (B.layers k)).map fun M => M j j).prod *
          MvPolynomial.C (B.final j) = 0 := by
      intro j hj
      dsimp only [B, sumOfUnivProdsToDiagROABP]
      simp [hj]
    let s : Finset (Fin w) := Finset.univ.filter (fun j : Fin w => j.val < S.gates.length)
    rw [← Finset.sum_subset (Finset.filter_subset (fun j : Fin w => j.val < S.gates.length)
        Finset.univ)]
    · refine Finset.sum_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Fin.ext (congrArg (fun x : Fin S.gates.length => x.val) h))
        (fun u _ => ⟨⟨u.val, lt_of_lt_of_le u.isLt hle⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isLt⟩, rfl⟩)
        (fun j hj => hterm_pos j (Finset.mem_filter.mp hj).2)
    · intro j _ hj
      exact hterm_neg j (fun hlt => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
  rw [hsum_w]
  unfold SumOfUnivProds.toMvPoly
  have hfn_sum : List.ofFn (fun u : Fin S.gates.length => S.gates[u.val].toMvPoly) =
      S.gates.map UnivProdGate.toMvPoly := by
    apply List.ext_getElem (by simp)
    intro i _ _; simp
  rw [← hfn_sum, Fin.sum_ofFn]

/-- A `SumOfUnivProds R n` compiles to a diagonal `ROABP` of any width `w ≥ S.gates.length`. -/
theorem sumOfUnivProds_to_hasDiagROABPWidth {R : Type} [CommRing R] {n : Nat}
    (S : SumOfUnivProds R n) {w : Nat} (hle : S.gates.length ≤ w) :
    HasDiagROABPWidth R S.toMvPoly w := by
  let D : Nat := (S.gates.map fun g =>
    ((List.finRange n).map fun v => (g.factors v).natDegree).foldr max 0).foldr max 0
  have hD : ∀ g ∈ S.gates, ∀ v : Fin n, (g.factors v).natDegree ≤ D := by
    intro g hg v
    have hmem_le : ∀ {a : Nat} {xs : List Nat}, a ∈ xs → a ≤ xs.foldr max 0 := by
      intro a xs ha
      induction xs with
      | nil => simp at ha
      | cons x xs ih =>
          simp only [List.foldr_cons]
          rcases List.mem_cons.mp ha with rfl | htl
          · exact le_max_left _ _
          · exact le_trans (ih htl) (le_max_right _ _)
    have hv : (g.factors v).natDegree ≤
        ((List.finRange n).map fun u => (g.factors u).natDegree).foldr max 0 :=
      hmem_le (List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩)
    exact le_trans hv (hmem_le (List.mem_map.mpr ⟨g, hg, rfl⟩))
  exact ⟨sumOfUnivProdsToDiagROABP S w D,
    sumOfUnivProdsToDiagROABP_isDiagonal S w D,
    sumOfUnivProdsToDiagROABP_toMvPoly S hle hD⟩

/-- **Observation 4.1 (`diagROABP_iff_sumOfUnivProds`) & Remark 1.14 (Tensor Rank):**
Over any `[CommRing F]`, `f` has a diagonal `ROABP` of width `w` if and only if `f` is a sum
of at most `w` separable univariate product gates `SumOfUnivProds F n`. -/
theorem diagROABP_iff_sumOfUnivProds {F : Type} [CommRing F] {n w : Nat}
    (f : MvPolynomial (Fin n) F) :
    HasDiagROABPWidth F f w ↔
      ∃ S : SumOfUnivProds F n, S.gates.length ≤ w ∧ S.toMvPoly = f := by
  constructor
  · rintro ⟨B, hdiag, rfl⟩
    let layerPoly (v : Fin n) (u : Fin w) : Polynomial F :=
      diagLayerToPoly (B.layers (B.order.varToPos v)) u
    let S : SumOfUnivProds F n :=
      ⟨(List.finRange w).map fun u => ⟨B.init u * B.final u, fun v => layerPoly v u⟩⟩
    refine ⟨S, by simp [S], ?_⟩
    have hdiag_layer : ∀ ks : List (Fin n),
        ∀ M ∈ (ks.map fun k => evalMatPoly (MvPolynomial.C : F →+* MvPolynomial (Fin n) F)
          (MvPolynomial.X (B.order.posToVar k)) (B.layers k)),
        ∀ i j : Fin w, i ≠ j → M i j = 0 := by
      intro ks M hM i j hij
      rcases List.mem_map.mp hM with ⟨k, _, rfl⟩
      exact evalMatPoly_diag _ _ _ (fun A hA => hdiag k A hA) i j hij
    have hprod := diag_prodMatList
      ((List.finRange n).map fun k => evalMatPoly (MvPolynomial.C : F →+* MvPolynomial (Fin n) F)
        (MvPolynomial.X (B.order.posToVar k)) (B.layers k)) (hdiag_layer _)
    have hS_sum : S.toMvPoly = ∑ u : Fin w,
        MvPolynomial.C (B.init u * B.final u) *
          ∏ v : Fin n, Polynomial.aeval (MvPolynomial.X v) (layerPoly v u) := by
      unfold S SumOfUnivProds.toMvPoly
      rw [List.map_map, ← Fin.sum_univ_def]
      rfl
    rw [hS_sum]
    unfold ROABP.toMvPoly ROABP.evalHom ROABP.evalLayerList
    simp only [dotProduct, Matrix.vecMul]
    have hrow : ∀ j : Fin w,
        (∑ i : Fin w, MvPolynomial.C (B.init i) *
          prodMatList ((List.finRange n).map fun k =>
            evalMatPoly (MvPolynomial.C : F →+* MvPolynomial (Fin n) F)
              (MvPolynomial.X (B.order.posToVar k)) (B.layers k)) i j) =
          MvPolynomial.C (B.init j) *
            (((List.finRange n).map fun k =>
              evalMatPoly (MvPolynomial.C : F →+* MvPolynomial (Fin n) F)
                (MvPolynomial.X (B.order.posToVar k)) (B.layers k)).map fun M => M j j).prod := by
      intro j
      rw [Finset.sum_eq_single j]
      · simp only [hprod j j, ↓reduceIte]
      · intro i _ hij
        simp only [hprod i j, hij, ↓reduceIte, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    simp_rw [hrow]
    refine Finset.sum_congr rfl fun u _ => ?_
    have heval_factor : ∀ k : Fin n,
        evalMatPoly (MvPolynomial.C : F →+* MvPolynomial (Fin n) F)
          (MvPolynomial.X (B.order.posToVar k)) (B.layers k) u u =
          Polynomial.aeval (MvPolynomial.X (B.order.posToVar k))
            (layerPoly (B.order.posToVar k) u) := by
      intro k
      have hord : B.order.varToPos (B.order.posToVar k) = k := B.order.left_inv k
      dsimp only [layerPoly]
      rw [hord]
      have hspec := aeval_diagLayerToPoly (MvPolynomial.C : F →+* MvPolynomial (Fin n) F)
        (MvPolynomial.X (B.order.posToVar k)) u (B.layers k)
      rw [hspec]
      clear hspec hord
      induction (B.layers k) with
      | nil => simp [diagLayerToPoly]
      | cons A As ih =>
          simp only [diagLayerToPoly, Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul,
            Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
            Polynomial.eval_X, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
            MvPolynomial.algebraMap_eq] at ih ⊢
          rw [ih]
    have hprod_eq : (((List.finRange n).map fun k =>
          evalMatPoly (MvPolynomial.C : F →+* MvPolynomial (Fin n) F)
            (MvPolynomial.X (B.order.posToVar k)) (B.layers k)).map fun M => M u u).prod =
        ∏ v : Fin n, Polynomial.aeval (MvPolynomial.X v) (layerPoly v u) := by
      rw [List.map_map]
      have hfn : List.ofFn (fun k : Fin n =>
          evalMatPoly (MvPolynomial.C : F →+* MvPolynomial (Fin n) F)
            (MvPolynomial.X (B.order.posToVar k)) (B.layers k) u u) =
          (List.finRange n).map
            ((fun M : Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) F) => M u u) ∘ fun k =>
              evalMatPoly (MvPolynomial.C : F →+* MvPolynomial (Fin n) F)
                (MvPolynomial.X (B.order.posToVar k)) (B.layers k)) := by
        apply List.ext_getElem (by simp)
        intro i _ _; simp
      rw [← hfn, Fin.prod_ofFn]
      have h1 : (∏ k : Fin n, evalMatPoly (MvPolynomial.C : F →+* MvPolynomial (Fin n) F)
          (MvPolynomial.X (B.order.posToVar k)) (B.layers k) u u) =
          ∏ k : Fin n, Polynomial.aeval (MvPolynomial.X (B.order.posToVar k))
            (layerPoly (B.order.posToVar k) u) :=
        Finset.prod_congr rfl fun k _ => heval_factor k
      rw [h1]
      let e : Fin n ≃ Fin n :=
        { toFun := B.order.posToVar
          invFun := B.order.varToPos
          left_inv := B.order.left_inv
          right_inv := B.order.right_inv }
      exact Fintype.prod_equiv e _ (fun v => Polynomial.aeval (MvPolynomial.X v) (layerPoly v u))
        (fun _ => rfl)
    rw [hprod_eq, map_mul]
    ring
  · rintro ⟨S, hlen, rfl⟩
    exact sumOfUnivProds_to_hasDiagROABPWidth S hlen

/-- Monotonicity of diagonal `ROABP` width (`w₁ ≤ w₂`). -/
theorem HasDiagROABPWidth.mono {F : Type} [CommRing F] {n w₁ w₂ : Nat}
    {f : MvPolynomial (Fin n) F} (hle : w₁ ≤ w₂) (h : HasDiagROABPWidth F f w₁) :
    HasDiagROABPWidth F f w₂ := by
  obtain ⟨S, hSlen, hS⟩ := (diagROABP_iff_sumOfUnivProds f).mp h
  exact (diagROABP_iff_sumOfUnivProds f).mpr ⟨S, le_trans hSlen hle, hS⟩

/-- Superdiagonal nilpotent shift matrix `N[k, k+1] = 1` of dimension `(d + 1) × (d + 1)`
(`RT22 Construction 1.3`). -/
def esymShiftMat (R : Type) [Zero R] [One R] (d : Nat) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) R :=
  Matrix.of fun k m => if k.val + 1 = m.val then 1 else 0

/-- Commutative `ROABP` of width `d + 1` computing `MvPolynomial.esymm (Fin n) R d`
(`RT22 Construction 1.3`). -/
def esymCommROABP (R : Type) [CommRing R] (n d : Nat) : ROABP R n (d + 1) where
  order := VarOrder.id n
  init := fun k => if k.val = 0 then 1 else 0
  layers := fun _ => [1, esymShiftMat R d]
  final := fun k => if k.val = d then 1 else 0

/-- `esymCommROABP R n d` is commutative over every `[CommRing R]`. -/
theorem esymCommROABP_isCommutative (R : Type) [CommRing R] (n d : Nat) :
    IsCommutativeROABP (esymCommROABP R n d) := by
  intro _ _ A₁ A₂ h₁ h₂
  rcases List.mem_cons.mp h₁ with rfl | h₁'
  · rcases List.mem_cons.mp h₂ with rfl | h₂'
    · rfl
    · rw [List.mem_singleton.mp h₂', one_mul, mul_one]
  · rw [List.mem_singleton.mp h₁']
    rcases List.mem_cons.mp h₂ with rfl | h₂'
    · rw [mul_one, one_mul]
    · rw [List.mem_singleton.mp h₂']

private theorem esymmOn_step (R : Type) [CommRing R] {n d : Nat}
    (a : Fin n) (suf : Finset (Fin n)) (ha : a ∉ suf) (k : Fin (d + 1)) :
    (esymmOn suf (d - k.val) +
      if k.val < d then MvPolynomial.X a * esymmOn suf (d - (k.val + 1)) else 0 :
        MvPolynomial (Fin n) R) =
      esymmOn (insert a suf) (d - k.val) := by
  by_cases hk : k.val < d
  · simp only [hk, ↓reduceIte]
    unfold esymmOn
    have hpart : (insert a suf).powersetCard (d - k.val) =
        suf.powersetCard (d - k.val) ∪
          (suf.powersetCard (d - (k.val + 1))).image (insert a) := by
      ext T
      simp only [Finset.mem_powersetCard, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨hTsub, hTcard⟩
        by_cases haT : a ∈ T
        · right
          refine ⟨T.erase a, ⟨fun x hx => ?_, ?_⟩, Finset.insert_erase haT⟩
          · have hxT := hTsub (Finset.erase_subset _ _ hx)
            exact (Finset.mem_insert.mp hxT).resolve_left (Finset.ne_of_mem_erase hx)
          · rw [Finset.card_erase_of_mem haT, hTcard]; omega
        · left
          refine ⟨fun x hx => ?_, hTcard⟩
          exact (Finset.mem_insert.mp (hTsub hx)).resolve_left fun h => haT (h ▸ hx)
      · rintro (⟨hTsub, hTcard⟩ | ⟨S, ⟨hSsub, hScard⟩, rfl⟩)
        · exact ⟨hTsub.trans (Finset.subset_insert _ _), hTcard⟩
        · have haS : a ∉ S := fun h => ha (hSsub h)
          refine ⟨Finset.insert_subset_insert a hSsub, ?_⟩
          rw [Finset.card_insert_of_notMem haS, hScard]
          omega
    have hdisj : Disjoint (suf.powersetCard (d - k.val))
        ((suf.powersetCard (d - (k.val + 1))).image (insert a)) := by
      rw [Finset.disjoint_left]
      intro T hT1 hT2
      rcases Finset.mem_powersetCard.mp hT1 with ⟨hTsub, _⟩
      rcases Finset.mem_image.mp hT2 with ⟨S, _, rfl⟩
      exact ha (hTsub (Finset.mem_insert_self a S))
    rw [hpart, Finset.sum_union hdisj, Finset.sum_image, Finset.mul_sum]
    · congr 1
      refine Finset.sum_congr rfl fun S hS => ?_
      have haS : a ∉ S := fun h => ha ((Finset.mem_powersetCard.mp hS).1 h)
      rw [Finset.prod_insert haS]
    · intro S₁ hS₁ S₂ hS₂ heq
      have ha1 : a ∉ S₁ := fun h => ha ((Finset.mem_powersetCard.mp hS₁).1 h)
      have ha2 : a ∉ S₂ := fun h => ha ((Finset.mem_powersetCard.mp hS₂).1 h)
      ext x
      by_cases hxa : x = a
      · subst hxa; exact iff_of_false ha1 ha2
      · have := congrArg (fun T : Finset (Fin n) => x ∈ T) heq
        simpa [Finset.mem_insert, hxa] using this
  · simp only [hk, ↓reduceIte, add_zero]
    have hdk : d - k.val = 0 := by omega
    simp [hdk]

private theorem esymShift_step_mulVec (R : Type) [CommRing R] {n d : Nat}
    (a : Fin n) (suf : Finset (Fin n)) (ha : a ∉ suf) :
    ((1 : Matrix (Fin (d + 1)) (Fin (d + 1)) (MvPolynomial (Fin n) R)) +
      (MvPolynomial.X a : MvPolynomial (Fin n) R) •
        (esymShiftMat R d).map (MvPolynomial.C : R →+* MvPolynomial (Fin n) R)) *ᵥ
      (fun k : Fin (d + 1) => esymmOn suf (d - k.val)) =
    fun k : Fin (d + 1) => esymmOn (insert a suf) (d - k.val) := by
  funext k
  rw [Matrix.mulVec, dotProduct]
  have hterm : ∀ x : Fin (d + 1),
      ((1 : Matrix (Fin (d + 1)) (Fin (d + 1)) (MvPolynomial (Fin n) R)) +
        (MvPolynomial.X a : MvPolynomial (Fin n) R) •
          (esymShiftMat R d).map (MvPolynomial.C : R →+* MvPolynomial (Fin n) R)) k x *
        esymmOn suf (d - x.val) =
      (if k = x then (1 : MvPolynomial (Fin n) R) else 0) * esymmOn suf (d - x.val) +
        (MvPolynomial.X a *
          MvPolynomial.C (if k.val + 1 = x.val then (1 : R) else 0)) *
          esymmOn suf (d - x.val) := by
    intro x
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, esymShiftMat, Matrix.of_apply, add_mul]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hdiag : (∑ x : Fin (d + 1),
      (if k = x then (1 : MvPolynomial (Fin n) R) else 0) * esymmOn suf (d - x.val)) =
      esymmOn suf (d - k.val) := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro x _ hxk; simp [Ne.symm hxk]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hsuper : (∑ x : Fin (d + 1),
      (MvPolynomial.X a * MvPolynomial.C (if k.val + 1 = x.val then (1 : R) else 0)) *
        esymmOn suf (d - x.val)) =
      if k.val < d then MvPolynomial.X a * esymmOn suf (d - (k.val + 1)) else 0 := by
    by_cases hk : k.val < d
    · simp only [hk, ↓reduceIte]
      let k1 : Fin (d + 1) := ⟨k.val + 1, by omega⟩
      rw [Finset.sum_eq_single k1]
      · simp [k1]
      · intro x _ hxk1
        have hne : k.val + 1 ≠ x.val := fun h => hxk1 (Fin.ext h.symm)
        simp [hne]
      · intro hk1; exact absurd (Finset.mem_univ k1) hk1
    · simp only [hk, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ => ?_
      have hne : k.val + 1 ≠ x.val := by omega
      simp [hne]
  rw [hdiag, hsuper]
  exact esymmOn_step R a suf ha k

/-- **RT22 Construction 1.3 (`esymCommROABP_toMvPoly`):** Over every `[CommRing R]`,
`esymCommROABP R n d` has width `d + 1` and computes `MvPolynomial.esymm (Fin n) R d`. -/
theorem esymCommROABP_toMvPoly (R : Type) [CommRing R] (n d : Nat) :
    (esymCommROABP R n d).toMvPoly = MvPolynomial.esymm (Fin n) R d := by
  let suffVec (suf : Finset (Fin n)) (k : Fin (d + 1)) : MvPolynomial (Fin n) R :=
    esymmOn suf (d - k.val)
  have hfold : ∀ (ks : List (Fin n)), ks.Nodup →
      (esymCommROABP R n d).evalLayerList (MvPolynomial.C : R →+* MvPolynomial (Fin n) R)
        MvPolynomial.X ks *ᵥ suffVec ∅ = suffVec ks.toFinset := by
    intro ks hnd
    induction ks with
    | nil => simp [ROABP.evalLayerList, prodMatList]
    | cons a tl ih =>
        rw [List.nodup_cons] at hnd
        simp only [ROABP.evalLayerList, List.map_cons, prodMatList]
        rw [← Matrix.mulVec_mulVec]
        change evalMatPoly (MvPolynomial.C : R →+* MvPolynomial (Fin n) R)
            (MvPolynomial.X ((esymCommROABP R n d).order.posToVar a))
            ((esymCommROABP R n d).layers a) *ᵥ
            ((esymCommROABP R n d).evalLayerList MvPolynomial.C MvPolynomial.X tl *ᵥ suffVec ∅) = _
        rw [ih hnd.2, List.toFinset_cons]
        have ha : a ∉ tl.toFinset := by simpa using hnd.1
        have hev : evalMatPoly (MvPolynomial.C : R →+* MvPolynomial (Fin n) R)
            (MvPolynomial.X ((esymCommROABP R n d).order.posToVar a))
            ((esymCommROABP R n d).layers a) =
            (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) (MvPolynomial (Fin n) R)) +
              (MvPolynomial.X a : MvPolynomial (Fin n) R) •
                (esymShiftMat R d).map (MvPolynomial.C : R →+* MvPolynomial (Fin n) R) := by
          apply Matrix.ext; intro i j
          by_cases hij : i = j <;> simp [esymCommROABP, VarOrder.id, hij]
        rw [hev]
        exact esymShift_step_mulVec R a tl.toFinset ha
  have hfin_empty : suffVec ∅ = fun k => MvPolynomial.C (if k.val = d then (1 : R) else 0) := by
    funext k
    dsimp only [suffVec]
    by_cases hkd : k.val = d
    · simp [hkd]
    · have hlt : (∅ : Finset (Fin n)).card < d - k.val := by simp; omega
      rw [esymmOn_eq_zero_of_lt _ hlt]
      simp [hkd]
  unfold ROABP.toMvPoly ROABP.evalHom
  rw [← Matrix.dotProduct_mulVec]
  have hf := hfold (List.finRange n) (List.nodup_finRange n)
  change (fun i => MvPolynomial.C ((esymCommROABP R n d).init i)) ⬝ᵥ
      ((esymCommROABP R n d).evalLayerList MvPolynomial.C MvPolynomial.X (List.finRange n) *ᵥ
        fun k => MvPolynomial.C (if k.val = d then (1 : R) else 0)) = _
  rw [← hfin_empty, hf]
  have hto : (List.finRange n).toFinset = Finset.univ := by ext x; simp
  rw [hto, ← esymmOn_univ]
  simp only [dotProduct, esymCommROABP, suffVec]
  rw [Finset.sum_eq_single (0 : Fin (d + 1))]
  · simp
  · intro k _ hk0
    have hkv : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
    simp [hkv]
  · intro h0; exact absurd (Finset.mem_univ (0 : Fin (d + 1))) h0

/-- **RT22 Construction 1.4 (Ben-Or Diagonal `ROABP` for `ESym`):** Over any `[Field F]
[CharZero F]`, `MvPolynomial.esymm (Fin n) F d` has a diagonal `ROABP` of width `n + 1`. -/
theorem benOr_esym_hasDiagROABPWidth (F : Type) [Field F] [CharZero F] (n d : Nat) :
    HasDiagROABPWidth F (MvPolynomial.esymm (Fin n) F d) (n + 1) := by
  let α : Fin (n + 1) → F := fun j => (j.val : F)
  have hα : Function.Injective α := fun i j h => Fin.ext (Nat.cast_injective h)
  have hben := benOrESymCircuit_toMvPoly α hα d
  let S : SumOfUnivProds F n :=
    ⟨(List.finRange (n + 1)).map fun j =>
      { coeff := (Lagrange.basis Finset.univ α j).coeff d
        factors := fun v => Polynomial.C 1 + Polynomial.C (α j) * Polynomial.X }⟩
  have hSto : S.toMvPoly = MvPolynomial.esymm (Fin n) F d := by
    rw [← hben]
    unfold S SumOfUnivProds.toMvPoly benOrESymCircuit Depth3SPS.toMvPoly
    simp only [List.map_map]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_apply, UnivProdGate.toMvPoly, Depth3ProdGate.toMvPoly,
      List.map_map, ← Fin.prod_univ_def]
    congr 1
    refine Finset.prod_congr rfl fun v _ => ?_
    simp only [LinearForm.toMvPoly, map_add, map_one, map_mul,
      Polynomial.aeval_C, Polynomial.aeval_X, MvPolynomial.algebraMap_eq]
    rw [Finset.sum_eq_single v]
    · simp [mul_comm]
    · intro r _ hrv; simp [hrv]
    · intro hv; exact absurd (Finset.mem_univ v) hv
  rw [← hSto]
  exact sumOfUnivProds_to_hasDiagROABPWidth S (by simp [S])

/-- Coefficient matrix `M_r` in `RT22 Construction 1.6` for `(∑ x_i)^d`:
`(M_r)[k, m] = Nat.choose (d - k) r` when `k + r = m` and `0` otherwise. -/
def linearSumPowMat (R : Type) [CommRing R] (d r : Nat) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) R :=
  Matrix.of fun k m => if k.val + r = m.val then ((d - k.val).choose r : R) else 0

/-- Commutative `ROABP` of width `d + 1` computing `(∑ i : Fin n, MvPolynomial.X i) ^ d`
(`RT22 Construction 1.6`). -/
def linearSumPowCommROABP (R : Type) [CommRing R] (n d : Nat) : ROABP R n (d + 1) where
  order := VarOrder.id n
  init := fun k => if k.val = 0 then 1 else 0
  layers := fun _ => (List.range (d + 1)).map (linearSumPowMat R d)
  final := fun k => if k.val = d then 1 else 0

/-- `linearSumPowCommROABP R n d` is commutative over every `[CommRing R]`. -/
theorem linearSumPowCommROABP_isCommutative (R : Type) [CommRing R] (n d : Nat) :
    IsCommutativeROABP (linearSumPowCommROABP R n d) := by
  intro _ _ A₁ A₂ h₁ h₂
  rcases List.mem_map.mp h₁ with ⟨r₁, hr₁, rfl⟩
  rcases List.mem_map.mp h₂ with ⟨r₂, hr₂, rfl⟩
  ext a b
  have hmul : ∀ u v : Nat, (linearSumPowMat R d u * linearSumPowMat R d v) a b =
      if a.val + u + v = b.val then
        (((d - a.val).choose (u + v) * (u + v).choose u : Nat) : R)
      else 0 := by
    intro u v
    simp only [Matrix.mul_apply, linearSumPowMat, Matrix.of_apply]
    by_cases hsum : a.val + u + v = b.val
    · have hle : a.val + u ≤ d := by omega
      have hle_uv : u + v ≤ d - a.val := by omega
      let c : Fin (d + 1) := ⟨a.val + u, by omega⟩
      rw [Finset.sum_eq_single c]
      · have hc1 : a.val + u = c.val := rfl
        have hc2 : c.val + v = b.val := hsum
        simp only [hc1, hc2, ↓reduceIte]
        have hch := @Nat.choose_mul (d - a.val) (u + v) u (Nat.le_add_right u v)
        have hsub : u + v - u = v := Nat.add_sub_cancel_left u v
        rw [hsub] at hch
        have hc_sub : d - c.val = d - a.val - u := by dsimp [c]; omega
        have hcast := congrArg (Nat.cast : Nat → R) hch
        rw [hc_sub]
        simpa [Nat.cast_mul] using hcast.symm
      · intro x _ hxc
        have hne : a.val + u ≠ x.val := fun h => hxc (Fin.ext h.symm)
        simp [hne]
      · intro hc; exact absurd (Finset.mem_univ c) hc
    · simp only [hsum, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ => ?_
      split_ifs with h1 h2
      · exfalso; omega
      · simp
      · simp
      · simp
  rw [hmul r₁ r₂, hmul r₂ r₁, Nat.add_right_comm a.val r₁ r₂, Nat.add_comm r₁ r₂]
  rw [← Nat.choose_symm (Nat.le_add_left r₁ r₂), Nat.add_sub_cancel]

/-- **RT22 Construction 1.6 (`linearSumPowCommROABP_toMvPoly`):** Over every `[CommRing R]`,
`linearSumPowCommROABP R n d` computes `(∑ i : Fin n, MvPolynomial.X i) ^ d`. -/
theorem linearSumPowCommROABP_toMvPoly (R : Type) [CommRing R] (n d : Nat) :
    (linearSumPowCommROABP R n d).toMvPoly = (∑ i : Fin n, MvPolynomial.X i) ^ d := by
  let S_ring := MvPolynomial (Fin n) R
  let suffVec (suf : Finset (Fin n)) (k : Fin (d + 1)) : S_ring :=
    (∑ i ∈ suf, MvPolynomial.X i) ^ (d - k.val)
  have hlayer_ev : ∀ (a : Fin n) (suf : Finset (Fin n)), a ∉ suf →
      evalMatPoly (MvPolynomial.C : R →+* S_ring) (MvPolynomial.X a)
        ((linearSumPowCommROABP R n d).layers a) *ᵥ suffVec suf =
      suffVec (insert a suf) := by
    intro a suf ha
    funext k
    have hgen : ∀ (b c : Nat) (f : Nat → Matrix (Fin (d + 1)) (Fin (d + 1)) R),
        evalMatPoly (MvPolynomial.C : R →+* S_ring) (MvPolynomial.X a)
          ((List.range c).map fun r => f (b + r)) *ᵥ suffVec suf =
        fun row => ∑ r ∈ Finset.range c,
          MvPolynomial.X a ^ r * ∑ col : Fin (d + 1),
            MvPolynomial.C (f (b + r) row col) * suffVec suf col := by
      intro b c f
      induction c generalizing b with
      | zero => funext row; simp [evalMatPoly]
      | succ c ih =>
          have hstep : (List.range (c + 1)).map (fun r => f (b + r)) =
              f b :: (List.range c).map (fun r => f ((b + 1) + r)) := by
            rw [List.range_succ_eq_map, List.map_cons, add_zero, List.map_map]
            congr 1
            refine List.map_congr_left fun r _ => ?_
            simp only [Function.comp_apply]
            congr 1; omega
          rw [hstep]
          funext row
          simp only [evalMatPoly, Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.map_apply,
            Matrix.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
          have ih' := congrFun (ih (b + 1)) row
          have htail : (∑ x : Fin (d + 1), MvPolynomial.X a *
              evalMatPoly (MvPolynomial.C : R →+* S_ring) (MvPolynomial.X a)
                ((List.range c).map fun r => f ((b + 1) + r)) row x * suffVec suf x) =
              MvPolynomial.X a * ((evalMatPoly (MvPolynomial.C : R →+* S_ring) (MvPolynomial.X a)
                ((List.range c).map fun r => f ((b + 1) + r)) *ᵥ suffVec suf) row) := by
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => by ring
          rw [htail, ih', Finset.sum_range_succ', Finset.mul_sum, add_comm]
          simp only [add_zero, pow_zero, one_mul]
          congr 1
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [show b + (r + 1) = b + 1 + r by omega, pow_succ']
          ring
    have hg := congrFun (hgen 0 (d + 1) (linearSumPowMat R d)) k
    simp only [zero_add] at hg
    dsimp only [linearSumPowCommROABP]
    rw [hg]
    have hterm : ∀ r ∈ Finset.range (d + 1),
        MvPolynomial.X a ^ r * ∑ col : Fin (d + 1),
          MvPolynomial.C (linearSumPowMat R d r k col) * suffVec suf col =
        if r ≤ d - k.val then
          MvPolynomial.X a ^ r * (∑ i ∈ suf, MvPolynomial.X i) ^ (d - k.val - r) *
            ((d - k.val).choose r : S_ring)
        else 0 := by
      intro r hr
      rw [Finset.mem_range] at hr
      by_cases hle : r ≤ d - k.val
      · simp only [hle, ↓reduceIte]
        let m : Fin (d + 1) := ⟨k.val + r, by omega⟩
        rw [Finset.sum_eq_single m]
        · simp only [linearSumPowMat, Matrix.of_apply, show k.val + r = m.val from rfl,
            ↓reduceIte, map_natCast, suffVec]
          have hsub : d - m.val = d - k.val - r := by dsimp [m]; omega
          rw [hsub]; ring
        · intro col _ hcol
          have hne : k.val + r ≠ col.val := fun h => hcol (Fin.ext h.symm)
          simp [linearSumPowMat, hne]
        · intro hm; exact absurd (Finset.mem_univ m) hm
      · simp only [hle, ↓reduceIte]
        rw [Finset.sum_eq_zero, mul_zero]
        intro col _
        have hne : k.val + r ≠ col.val := by omega
        simp [linearSumPowMat, hne]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    have hfilt : (Finset.range (d + 1)).filter (· ≤ d - k.val) = Finset.range (d - k.val + 1) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt]
    simp only [suffVec, Finset.sum_insert ha, add_pow]
  have hfold : ∀ (ks : List (Fin n)), ks.Nodup →
      (linearSumPowCommROABP R n d).evalLayerList (MvPolynomial.C : R →+* S_ring)
        MvPolynomial.X ks *ᵥ suffVec ∅ = suffVec ks.toFinset := by
    intro ks hnd
    induction ks with
    | nil => simp [ROABP.evalLayerList, prodMatList]
    | cons a tl ih =>
        rw [List.nodup_cons] at hnd
        simp only [ROABP.evalLayerList, List.map_cons, prodMatList]
        rw [← Matrix.mulVec_mulVec]
        change evalMatPoly (MvPolynomial.C : R →+* S_ring)
            (MvPolynomial.X ((linearSumPowCommROABP R n d).order.posToVar a))
            ((linearSumPowCommROABP R n d).layers a) *ᵥ
            ((linearSumPowCommROABP R n d).evalLayerList (MvPolynomial.C : R →+* S_ring)
              MvPolynomial.X tl *ᵥ suffVec ∅) = _
        rw [ih hnd.2, List.toFinset_cons]
        have hord : (linearSumPowCommROABP R n d).order.posToVar a = a := rfl
        rw [hord]
        exact hlayer_ev a tl.toFinset (by simpa using hnd.1)
  have hfin_empty : suffVec ∅ = fun k => MvPolynomial.C (if k.val = d then (1 : R) else 0) := by
    funext k
    dsimp only [suffVec]
    by_cases hkd : k.val = d
    · simp [hkd]
    · have hpos : d - k.val ≠ 0 := by omega
      simp [hkd, hpos]
  unfold ROABP.toMvPoly ROABP.evalHom
  rw [← Matrix.dotProduct_mulVec]
  have hf := hfold (List.finRange n) (List.nodup_finRange n)
  change (fun i => MvPolynomial.C ((linearSumPowCommROABP R n d).init i)) ⬝ᵥ
      ((linearSumPowCommROABP R n d).evalLayerList MvPolynomial.C MvPolynomial.X
        (List.finRange n) *ᵥ fun k => MvPolynomial.C (if k.val = d then (1 : R) else 0)) = _
  rw [← hfin_empty, hf]
  have hto : (List.finRange n).toFinset = Finset.univ := by ext x; simp
  rw [hto]
  simp only [dotProduct, linearSumPowCommROABP, suffVec]
  rw [Finset.sum_eq_single (0 : Fin (d + 1))]
  · simp
  · intro k _ hk0
    have hkv : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
    simp [hkv]
  · intro h0; exact absurd (Finset.mem_univ (0 : Fin (d + 1))) h0

/-- **RT22 Construction 1.7 (Saxena Duality Diagonal `ROABP` for `(∑ x_i)^d`):**
Composing `SaxenaDiagonalDualityPITCore.saxena_pureDiag_duality` with
`sumOfUnivProds_to_hasDiagROABPWidth` yields a diagonal `ROABP` of width `(n + 1) * d + 1`
computing `(∑ i : Fin n, MvPolynomial.X i) ^ d` over `ℚ`. -/
theorem saxena_linearSumPow_hasDiagROABPWidth (n d : Nat) :
    HasDiagROABPWidth ℚ ((∑ i : Fin n, MvPolynomial.X i) ^ d) ((n + 1) * d + 1) := by
  let C : PureDiagCircuit ℚ n := ⟨[⟨1, ⟨0, fun _ => 1⟩, d⟩]⟩
  have hpoly : C.toMvPoly = (∑ i : Fin n, MvPolynomial.X i) ^ d := by
    simp [C, PureDiagCircuit.toMvPoly, PureDiagTerm.toMvPoly, LinearForm.toMvPoly]
  obtain ⟨hlen, _, hsum⟩ := saxena_pureDiag_duality C
  have hlen' : C.toSumOfUnivProds.gates.length ≤ (n + 1) * d + 1 := by
    simpa [C, PureDiagCircuit.maxExp] using hlen
  rw [← hpoly, ← hsum]
  exact sumOfUnivProds_to_hasDiagROABPWidth C.toSumOfUnivProds hlen'

end DiagROABPEquiv

/-! ## Section 2: Commutative `ROABP` Matrix Subalgebra & Linear Basis Lift -/

section CommAlgAndBasisLift

/-- Set of all layer coefficient matrices occurring in `B : ROABP F n w`. -/
def roabpMatSet {F : Type} {n w : Nat} (B : ROABP F n w) :
    Set (Matrix (Fin w) (Fin w) F) :=
  { M | ∃ k : Fin n, M ∈ B.layers k }

/-- Unital `F`-subalgebra of `Matrix (Fin w) (Fin w) F` generated by the layer matrices of `B`. -/
abbrev ROABPAlg {F : Type} [Field F] {n w : Nat} (B : ROABP F n w) : Type :=
  Algebra.adjoin F (roabpMatSet B)

/-- Whenever `IsCommutativeROABP B`, any two elements of `ROABPAlg B` commute. -/
theorem roabpAlg_mul_comm {F : Type} [Field F] {n w : Nat}
    {B : ROABP F n w} (hcomm : IsCommutativeROABP B) (x y : ROABPAlg B) :
    x * y = y * x := by
  have hgen : ∀ s ∈ roabpMatSet B, ∀ z ∈ Algebra.adjoin F (roabpMatSet B), s * z = z * s := by
    intro s ⟨k₁, hk₁⟩ z hz
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
    · intro s' ⟨k₂, hk₂⟩
      exact hcomm k₁ k₂ s s' hk₁ hk₂
    · intro c
      exact (Algebra.commutes c s).symm
    · intro a b _ _ ha hb
      rw [mul_add, add_mul, ha, hb]
    · intro a b _ _ ha hb
      rw [← mul_assoc, ha, mul_assoc, hb, ← mul_assoc]
  apply Subtype.ext
  change x.1 * y.1 = y.1 * x.1
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ x.2
  · intro s hs
    exact hgen s hs y.1 y.2
  · intro c
    exact Algebra.commutes c y.1
  · intro a b _ _ ha hb
    rw [add_mul, mul_add, ha, hb]
  · intro a b _ _ ha hb
    rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]

/-- Wrapper around `ROABPAlg B` exposing canonical diamond-free `CommRing` and `Algebra F`
instances whenever `IsCommutativeROABP B`. -/
@[ext]
structure CommROABPAlg {F : Type} [Field F] {n w : Nat}
    (B : ROABP F n w) (_ : IsCommutativeROABP B) : Type where
  val : ROABPAlg B

/-- Underlying matrix in `Matrix (Fin w) (Fin w) F` of an element of `CommROABPAlg B hcomm`. -/
def CommROABPAlg.toMat {F : Type} [Field F] {n w : Nat}
    {B : ROABP F n w} {hcomm : IsCommutativeROABP B}
    (x : CommROABPAlg B hcomm) : Matrix (Fin w) (Fin w) F :=
  x.val.1

-- Canonical `CommRing` structure on `CommROABPAlg B hcomm`.
noncomputable instance commROABPAlgCommRing {F : Type} [Field F] {n w : Nat}
    (B : ROABP F n w) (hcomm : IsCommutativeROABP B) : CommRing (CommROABPAlg B hcomm) :=
  letI : Zero (CommROABPAlg B hcomm) := ⟨⟨0⟩⟩
  letI : One (CommROABPAlg B hcomm) := ⟨⟨1⟩⟩
  letI : Add (CommROABPAlg B hcomm) := ⟨fun a b => ⟨a.val + b.val⟩⟩
  letI : Mul (CommROABPAlg B hcomm) := ⟨fun a b => ⟨a.val * b.val⟩⟩
  letI : Neg (CommROABPAlg B hcomm) := ⟨fun a => ⟨-a.val⟩⟩
  letI : Sub (CommROABPAlg B hcomm) := ⟨fun a b => ⟨a.val - b.val⟩⟩
  letI : NatCast (CommROABPAlg B hcomm) := ⟨fun n => ⟨n⟩⟩
  letI : IntCast (CommROABPAlg B hcomm) := ⟨fun n => ⟨n⟩⟩
  { zero := 0
    one := 1
    add := (· + ·)
    mul := (· * ·)
    neg := (- ·)
    sub := (· - ·)
    natCast := Nat.cast
    intCast := Int.cast
    add_assoc := fun a b c => CommROABPAlg.ext (add_assoc a.val b.val c.val)
    zero_add := fun a => CommROABPAlg.ext (zero_add a.val)
    add_zero := fun a => CommROABPAlg.ext (add_zero a.val)
    nsmul := nsmulRec
    nsmul_zero := fun _ => rfl
    nsmul_succ := fun _ _ => rfl
    sub_eq_add_neg := fun a b => CommROABPAlg.ext (sub_eq_add_neg a.val b.val)
    zsmul := zsmulRec nsmulRec
    zsmul_zero' := fun _ => rfl
    zsmul_succ' := fun _ _ => rfl
    zsmul_neg' := fun _ _ => rfl
    neg_add_cancel := fun a => CommROABPAlg.ext (neg_add_cancel a.val)
    add_comm := fun a b => CommROABPAlg.ext (add_comm a.val b.val)
    left_distrib := fun a b c => CommROABPAlg.ext (left_distrib a.val b.val c.val)
    right_distrib := fun a b c => CommROABPAlg.ext (right_distrib a.val b.val c.val)
    zero_mul := fun a => CommROABPAlg.ext (zero_mul a.val)
    mul_zero := fun a => CommROABPAlg.ext (mul_zero a.val)
    mul_assoc := fun a b c => CommROABPAlg.ext (mul_assoc a.val b.val c.val)
    one_mul := fun a => CommROABPAlg.ext (one_mul a.val)
    mul_one := fun a => CommROABPAlg.ext (mul_one a.val)
    natCast_zero := CommROABPAlg.ext Nat.cast_zero
    natCast_succ := fun n => CommROABPAlg.ext (Nat.cast_succ n)
    intCast_ofNat := fun n => CommROABPAlg.ext (Int.cast_natCast n)
    intCast_negSucc := fun n => CommROABPAlg.ext (Int.cast_negSucc n)
    npow := npowRec
    npow_zero := fun _ => rfl
    npow_succ := fun _ _ => rfl
    mul_comm := fun a b => CommROABPAlg.ext (roabpAlg_mul_comm hcomm a.val b.val) }

/-- Scalar multiplication of `CommROABPAlg B hcomm` by `F`. -/
instance commROABPAlgSMul {F : Type} [Field F] {n w : Nat}
    (B : ROABP F n w) (hcomm : IsCommutativeROABP B) : SMul F (CommROABPAlg B hcomm) where
  smul c x := ⟨c • x.val⟩

-- Canonical `Algebra F` structure on `CommROABPAlg B hcomm`.
noncomputable instance commROABPAlgAlgebra {F : Type} [Field F] {n w : Nat}
    (B : ROABP F n w) (hcomm : IsCommutativeROABP B) : Algebra F (CommROABPAlg B hcomm) where
  algebraMap :=
    { toFun := fun c => ⟨algebraMap F (ROABPAlg B) c⟩
      map_one' := CommROABPAlg.ext (map_one _)
      map_zero' := CommROABPAlg.ext (map_zero _)
      map_add' c₁ c₂ := CommROABPAlg.ext (map_add _ c₁ c₂)
      map_mul' c₁ c₂ := CommROABPAlg.ext (map_mul _ c₁ c₂) }
  commutes' c x := CommROABPAlg.ext (Algebra.commutes c x.val)
  smul_def' c x := CommROABPAlg.ext (Algebra.smul_def c x.val)

/-- `F`-linear equivalence `CommROABPAlg B hcomm ≃ₗ[F] ROABPAlg B`. -/
def CommROABPAlg.toSubalgEquiv {F : Type} [Field F] {n w : Nat}
    (B : ROABP F n w) (hcomm : IsCommutativeROABP B) :
    CommROABPAlg B hcomm ≃ₗ[F] ROABPAlg B where
  toFun := CommROABPAlg.val
  invFun := CommROABPAlg.mk
  left_inv a := by cases a; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Dimension of `CommROABPAlg B hcomm` over `F` is at most `w ^ 2`. -/
theorem commROABPAlg_finrank_le {F : Type} [Field F] {n w : Nat}
    (B : ROABP F n w) (hcomm : IsCommutativeROABP B) :
    Module.Finite F (CommROABPAlg B hcomm) ∧ Module.finrank F (CommROABPAlg B hcomm) ≤ w ^ 2 := by
  let e : Matrix (Fin w) (Fin w) F ≃ₗ[F] (Fin w × Fin w → F) :=
    { toFun := fun M p => M p.1 p.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f => Matrix.of fun i j => f (i, j)
      left_inv := fun M => by ext i j; rfl
      right_inv := fun f => by ext ⟨i, j⟩; rfl }
  have hfin_mat : Module.Finite F (Matrix (Fin w) (Fin w) F) := Module.Finite.equiv e.symm
  have hdim_mat : Module.finrank F (Matrix (Fin w) (Fin w) F) = w ^ 2 := by
    rw [LinearEquiv.finrank_eq e, Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
      Fintype.card_fin, sq]
  have hfin_sub : Module.Finite F (ROABPAlg B) := by
    change Module.Finite F ((Algebra.adjoin F (roabpMatSet B)).toSubmodule)
    exact inferInstance
  have hfin_wrap : Module.Finite F (CommROABPAlg B hcomm) :=
    Module.Finite.equiv (CommROABPAlg.toSubalgEquiv B hcomm).symm
  refine ⟨hfin_wrap, ?_⟩
  have hle := Submodule.finrank_le (Algebra.adjoin F (roabpMatSet B)).toSubmodule
  change Module.finrank F (ROABPAlg B) ≤ Module.finrank F (Matrix (Fin w) (Fin w) F) at hle
  rw [LinearEquiv.finrank_eq (CommROABPAlg.toSubalgEquiv B hcomm)]
  omega

private theorem toMat_zero {F : Type} [Field F] {n w : Nat}
    {B : ROABP F n w} {hcomm : IsCommutativeROABP B} :
    (0 : CommROABPAlg B hcomm).toMat = 0 :=
  Subalgebra.coe_zero _

private theorem toMat_one {F : Type} [Field F] {n w : Nat}
    {B : ROABP F n w} {hcomm : IsCommutativeROABP B} :
    (1 : CommROABPAlg B hcomm).toMat = 1 :=
  Subalgebra.coe_one _

private theorem toMat_add {F : Type} [Field F] {n w : Nat}
    {B : ROABP F n w} {hcomm : IsCommutativeROABP B} (a b : CommROABPAlg B hcomm) :
    (a + b).toMat = a.toMat + b.toMat :=
  rfl

private theorem toMat_mul {F : Type} [Field F] {n w : Nat}
    {B : ROABP F n w} {hcomm : IsCommutativeROABP B} (a b : CommROABPAlg B hcomm) :
    (a * b).toMat = a.toMat * b.toMat :=
  rfl

private theorem toMat_smul {F : Type} [Field F] {n w : Nat}
    {B : ROABP F n w} {hcomm : IsCommutativeROABP B} (c : F) (a : CommROABPAlg B hcomm) :
    (c • a).toMat = c • a.toMat :=
  rfl

/-- Linear functional `λ₀(M) = B.init ⬝ᵥ (M.toMat *ᵥ B.final)` on `CommROABPAlg B hcomm`. -/
def roabpEvalFunctional {F : Type} [Field F] {n w : Nat}
    (B : ROABP F n w) (hcomm : IsCommutativeROABP B) :
    CommROABPAlg B hcomm →ₗ[F] F where
  toFun M := B.init ⬝ᵥ (M.toMat *ᵥ B.final)
  map_add' M₁ M₂ := by
    simp only [toMat_add, Matrix.add_mulVec, dotProduct_add]
  map_smul' c M := by
    simp only [dotProduct, Matrix.mulVec, RingHom.id_apply, toMat_smul, Matrix.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

/-- Layer coefficient matrix `r` of layer `k` packaged inside `CommROABPAlg B hcomm`
(`0` past list length). -/
noncomputable def roabpLayerCoeffAlg {F : Type} [Field F] {n w : Nat}
    (B : ROABP F n w) (hcomm : IsCommutativeROABP B) (k : Fin n) (r : Nat) :
    CommROABPAlg B hcomm :=
  if hr : r < (B.layers k).length then
    ⟨⟨(B.layers k).get ⟨r, hr⟩, Algebra.subset_adjoin ⟨k, List.getElem_mem hr⟩⟩⟩
  else 0

/-- Univariate polynomial in `x_{σ(k)}` corresponding to the `j`-th basis component of layer `k`. -/
noncomputable def liftLayerPoly {F : Type} [Field F] {n w m : Nat}
    (B : ROABP F n w) (hcomm : IsCommutativeROABP B)
    (b : Module.Basis (Fin m) F (CommROABPAlg B hcomm))
    (k : Fin n) (j : Fin m) : Polynomial F :=
  ∑ r ∈ Finset.range (B.layers k).length,
    Polynomial.C (b.repr (roabpLayerCoeffAlg B hcomm k r) j) * Polynomial.X ^ r

/-- `liftLayerPoly B hcomm b k j` has degree at most `B.maxLayerLen`. -/
theorem liftLayerPoly_natDegree_le {F : Type} [Field F] {n w m : Nat}
    (B : ROABP F n w) (hcomm : IsCommutativeROABP B)
    (b : Module.Basis (Fin m) F (CommROABPAlg B hcomm))
    (k : Fin n) (j : Fin m) :
    (liftLayerPoly B hcomm b k j).natDegree ≤ B.maxLayerLen := by
  have h1 : (liftLayerPoly B hcomm b k j).natDegree ≤ (B.layers k).length := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun r hr => ?_
    unfold liftLayerPoly
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun s hs => ?_
    rw [Finset.mem_range] at hs
    rw [Polynomial.coeff_C_mul_X_pow]
    have hne : r ≠ s := by omega
    simp [hne]
  exact h1.trans (B.layerLen_le_maxLayerLen k)

/-- `t`-linear factor `G_k(t, x_{σ(k)})` inside `MvPolynomial (Fin m) (MvPolynomial (Fin n) F)`
lifting layer `k` in basis `b`. -/
noncomputable def liftLayerFactor {F : Type} [Field F] {n w m : Nat}
    (B : ROABP F n w) (hcomm : IsCommutativeROABP B)
    (b : Module.Basis (Fin m) F (CommROABPAlg B hcomm)) (k : Fin n) :
    MvPolynomial (Fin m) (MvPolynomial (Fin n) F) :=
  ∑ j : Fin m,
    MvPolynomial.C (Polynomial.aeval (MvPolynomial.X (B.order.posToVar k))
      (liftLayerPoly B hcomm b k j)) * MvPolynomial.X j

/-- Product `G(t, x) = ∏ k, G_k(t, x_{σ(k)})` in `MvPolynomial (Fin m) (MvPolynomial (Fin n) F)`
(`Lemma 4.3` with improved `t`-degree `≤ n`). -/
noncomputable def liftROABPPoly {F : Type} [Field F] {n w m : Nat}
    (B : ROABP F n w) (hcomm : IsCommutativeROABP B)
    (b : Module.Basis (Fin m) F (CommROABPAlg B hcomm)) :
    MvPolynomial (Fin m) (MvPolynomial (Fin n) F) :=
  ∏ k : Fin n, liftLayerFactor B hcomm b k

/-- Each `liftLayerFactor B hcomm b k` has `t`-degree at most `1`. -/
theorem liftLayerFactor_totalDegree_le {F : Type} [Field F] {n w m : Nat}
    (B : ROABP F n w) (hcomm : IsCommutativeROABP B)
    (b : Module.Basis (Fin m) F (CommROABPAlg B hcomm)) (k : Fin n) :
    (liftLayerFactor B hcomm b k).totalDegree ≤ 1 := by
  unfold liftLayerFactor
  refine (MvPolynomial.totalDegree_finsetSum Finset.univ _).trans (Finset.sup_le fun j _ => ?_)
  have hX : (MvPolynomial.X j : MvPolynomial (Fin m) (MvPolynomial (Fin n) F)).totalDegree ≤ 1 := by
    rw [MvPolynomial.X]
    exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
  exact (MvPolynomial.totalDegree_mul _ _).trans (by
    rw [MvPolynomial.totalDegree_C, zero_add]; exact hX)

/-- **Tightened `Lemma 4.3` Degree Bound (`liftROABPPoly_totalDegree_le`):**
`liftROABPPoly B hcomm b` has `t`-degree at most `n` (improving the printed `n * w^2` bound). -/
theorem liftROABPPoly_totalDegree_le {F : Type} [Field F] {n w m : Nat}
    (B : ROABP F n w) (hcomm : IsCommutativeROABP B)
    (b : Module.Basis (Fin m) F (CommROABPAlg B hcomm)) :
    (liftROABPPoly B hcomm b).totalDegree ≤ n := by
  unfold liftROABPPoly
  calc (∏ k : Fin n, liftLayerFactor B hcomm b k).totalDegree
      ≤ ∑ k : Fin n, (liftLayerFactor B hcomm b k).totalDegree :=
        MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ ∑ _k : Fin n, 1 := Finset.sum_le_sum fun k _ => liftLayerFactor_totalDegree_le B hcomm b k
    _ = n := by simp

/-- Evaluating `liftROABPPoly B hcomm b` at any scalar point `y : Fin m → F` produces a single
separable univariate product gate `UnivProdGate F n` of degree at most `B.maxLayerLen`. -/
noncomputable def liftPointGate {F : Type} [Field F] {n w m : Nat}
    (B : ROABP F n w) (hcomm : IsCommutativeROABP B)
    (b : Module.Basis (Fin m) F (CommROABPAlg B hcomm)) (y : Fin m → F) :
    UnivProdGate F n where
  coeff := 1
  factors := fun v =>
    ∑ j : Fin m, Polynomial.C (y j) * liftLayerPoly B hcomm b (B.order.varToPos v) j

/-- Each univariate factor of `liftPointGate B hcomm b y` has degree at most `B.maxLayerLen`. -/
theorem liftPointGate_natDegree_le {F : Type} [Field F] {n w m : Nat}
    (B : ROABP F n w) (hcomm : IsCommutativeROABP B)
    (b : Module.Basis (Fin m) F (CommROABPAlg B hcomm)) (y : Fin m → F) (v : Fin n) :
    ((liftPointGate B hcomm b y).factors v).natDegree ≤ B.maxLayerLen := by
  dsimp only [liftPointGate]
  refine (Polynomial.natDegree_sum_le (Finset.univ : Finset (Fin m)) _).trans
    (Finset.sup_le fun j _ => ?_)
  exact (Polynomial.natDegree_C_mul_le _ _).trans (liftLayerPoly_natDegree_le B hcomm b _ j)

/-- Evaluating `liftROABPPoly B hcomm b` at `t = (MvPolynomial.C ∘ y)` equals
`(liftPointGate B hcomm b y).toMvPoly`. -/
theorem liftROABPPoly_eval_at_point {F : Type} [Field F] {n w m : Nat}
    (B : ROABP F n w) (hcomm : IsCommutativeROABP B)
    (b : Module.Basis (Fin m) F (CommROABPAlg B hcomm)) (y : Fin m → F) :
    MvPolynomial.eval (fun j => MvPolynomial.C (y j)) (liftROABPPoly B hcomm b) =
      (liftPointGate B hcomm b y).toMvPoly := by
  unfold liftROABPPoly liftLayerFactor liftPointGate UnivProdGate.toMvPoly
  rw [map_one, one_mul, map_prod]
  let e : Fin n ≃ Fin n :=
    { toFun := B.order.posToVar
      invFun := B.order.varToPos
      left_inv := B.order.left_inv
      right_inv := B.order.right_inv }
  rw [← Fintype.prod_equiv e _
    (fun v => Polynomial.aeval (MvPolynomial.X v)
      (∑ j : Fin m, Polynomial.C (y j) * liftLayerPoly B hcomm b (B.order.varToPos v) j))
    (fun _ => rfl)]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp only [e, Equiv.coe_fn_mk, B.order.left_inv, map_sum, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm]

private noncomputable def embedPolyMatEntry {F : Type} [Field F] {n w : Nat}
    (B : ROABP F n w) (hcomm : IsCommutativeROABP B)
    (P : MvPolynomial (Fin n) (CommROABPAlg B hcomm)) (i j : Fin w) :
    MvPolynomial (Fin n) F :=
  ∑ μ ∈ P.support, MvPolynomial.monomial μ ((P.coeff μ).toMat i j)

private theorem coeff_embedPolyMatEntry {F : Type} [Field F] {n w : Nat}
    (B : ROABP F n w) (hcomm : IsCommutativeROABP B)
    (P : MvPolynomial (Fin n) (CommROABPAlg B hcomm)) (i j : Fin w) (μ : Fin n →₀ ℕ) :
    (embedPolyMatEntry B hcomm P i j).coeff μ = (P.coeff μ).toMat i j := by
  unfold embedPolyMatEntry
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hμ : μ ∈ P.support
  · rw [Finset.sum_eq_single μ]
    · simp
    · intro ν _ hν; simp [hν]
    · intro h; exact absurd hμ h
  · rw [Finset.sum_eq_zero]
    · have h0 : P.coeff μ = 0 := MvPolynomial.notMem_support_iff.mp hμ
      rw [h0]; rfl
    · intro ν hν
      have hne : ν ≠ μ := fun h => hμ (h ▸ hν)
      simp [hne]

/-- Ring homomorphism embedding `MvPolynomial (Fin n) (CommROABPAlg B hcomm)` into
`Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) F)` entrywise. -/
noncomputable def embedPolyMat {F : Type} [Field F] {n w : Nat}
    (B : ROABP F n w) (hcomm : IsCommutativeROABP B) :
    MvPolynomial (Fin n) (CommROABPAlg B hcomm) →+* Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) F) where
  toFun P := Matrix.of fun i j => embedPolyMatEntry B hcomm P i j
  map_one' := by
    apply Matrix.ext; intro i j; apply MvPolynomial.ext; intro μ
    rw [Matrix.of_apply, coeff_embedPolyMatEntry]
    change ((1 : MvPolynomial (Fin n) (CommROABPAlg B hcomm)).coeff μ).toMat i j =
      ((1 : Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) F)) i j).coeff μ
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.one_apply_eq, MvPolynomial.coeff_one]
      by_cases hμ : 0 = μ
      · subst hμ; simp [toMat_one]
      · simp [hμ, toMat_zero]
    · simp only [Matrix.one_apply_ne hij, MvPolynomial.coeff_one]
      by_cases hμ : 0 = μ
      · subst hμ; simp [toMat_one, hij]
      · simp [hμ, toMat_zero]
  map_zero' := by
    apply Matrix.ext; intro i j; apply MvPolynomial.ext; intro μ
    rw [Matrix.of_apply, coeff_embedPolyMatEntry]
    change ((0 : MvPolynomial (Fin n) (CommROABPAlg B hcomm)).coeff μ).toMat i j =
      ((0 : Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) F)) i j).coeff μ
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, Matrix.zero_apply, toMat_zero]
  map_add' P Q := by
    apply Matrix.ext; intro i j; apply MvPolynomial.ext; intro μ
    rw [Matrix.of_apply, coeff_embedPolyMatEntry]
    change ((P + Q).coeff μ).toMat i j =
      (((Matrix.of fun i j => embedPolyMatEntry B hcomm P i j) +
        (Matrix.of fun i j => embedPolyMatEntry B hcomm Q i j)) i j).coeff μ
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Matrix.add_apply,
      Matrix.of_apply, coeff_embedPolyMatEntry, toMat_add]
  map_mul' P Q := by
    apply Matrix.ext; intro i j; apply MvPolynomial.ext; intro μ
    simp only [Matrix.of_apply, Matrix.mul_apply]
    rw [coeff_embedPolyMatEntry, MvPolynomial.coeff_mul]
    have htoMat_sum : ∀ (s : Finset ((Fin n →₀ ℕ) × (Fin n →₀ ℕ)))
        (f : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → CommROABPAlg B hcomm),
        (∑ x ∈ s, f x).toMat i j = ∑ x ∈ s, (f x).toMat i j := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp [toMat_zero]
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, toMat_add, Matrix.add_apply, ih]
    rw [htoMat_sum]
    simp_rw [toMat_mul, Matrix.mul_apply]
    rw [Finset.sum_comm, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [coeff_embedPolyMatEntry, coeff_embedPolyMatEntry]

private theorem embedPolyMat_C {F : Type} [Field F] {n w : Nat}
    (B : ROABP F n w) (hcomm : IsCommutativeROABP B) (a : CommROABPAlg B hcomm) :
    embedPolyMat B hcomm (MvPolynomial.C a) = a.toMat.map MvPolynomial.C := by
  apply Matrix.ext; intro i j; apply MvPolynomial.ext; intro μ
  change (embedPolyMatEntry B hcomm (MvPolynomial.C a) i j).coeff μ =
    (MvPolynomial.C (a.toMat i j)).coeff μ
  rw [coeff_embedPolyMatEntry, MvPolynomial.coeff_C, MvPolynomial.coeff_C]
  split_ifs <;> rfl

private theorem embedPolyMat_X {F : Type} [Field F] {n w : Nat}
    (B : ROABP F n w) (hcomm : IsCommutativeROABP B) (v : Fin n) :
    embedPolyMat B hcomm (MvPolynomial.X v) =
      (MvPolynomial.X v : MvPolynomial (Fin n) F) •
        (1 : Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) F)) := by
  apply Matrix.ext; intro i j; apply MvPolynomial.ext; intro μ
  change (embedPolyMatEntry B hcomm (MvPolynomial.X v) i j).coeff μ =
    (((MvPolynomial.X v : MvPolynomial (Fin n) F) •
      (1 : Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) F))) i j).coeff μ
  rw [coeff_embedPolyMatEntry, MvPolynomial.coeff_X]
  by_cases hμ : Finsupp.single v 1 = μ
  · subst hμ
    simp only [↓reduceIte, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp [toMat_one, MvPolynomial.coeff_X]
    · simp [toMat_one, hij]
  · simp only [hμ, ↓reduceIte, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      rw [toMat_zero, Matrix.zero_apply]
      simp [MvPolynomial.coeff_X, hμ]
    · rw [toMat_zero, Matrix.zero_apply]
      simp [hij]

private theorem embedPolyMat_list_prod {F : Type} [Field F] {n w : Nat}
    (B : ROABP F n w) (hcomm : IsCommutativeROABP B) :
    ∀ ms : List (MvPolynomial (Fin n) (CommROABPAlg B hcomm)),
      embedPolyMat B hcomm ms.prod = prodMatList (ms.map (embedPolyMat B hcomm))
  | [] => by simp [prodMatList]
  | m :: ms => by simp [prodMatList, embedPolyMat_list_prod B hcomm ms]

private theorem evalMatPoly_as_sum_range {F S : Type} [Field F] [CommRing S] {w : Nat}
    (ι : F →+* S) (s : S) :
    ∀ mp : MatPoly F w,
      evalMatPoly ι s mp = ∑ r ∈ Finset.range mp.length,
        ((mp.getD r 0).map ι) * (s • (1 : Matrix (Fin w) (Fin w) S)) ^ r
  | [] => by simp [evalMatPoly]
  | A :: As => by
      have ih := evalMatPoly_as_sum_range ι s As
      rw [evalMatPoly, ih, List.length_cons, Finset.sum_range_succ',
        add_comm (∑ r ∈ Finset.range As.length, _)]
      simp only [List.getD_cons_zero, pow_zero, mul_one]
      congr 1
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [List.getD_cons_succ, pow_succ, ← mul_assoc]
      apply Matrix.ext; intro i j
      simp [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
      ring

/-- Coefficientwise application of an `F`-linear map `ψ : R →ₗ[F] F` to `MvPolynomial (Fin n) R`
producing an `MvPolynomial (Fin n) F`. -/
noncomputable def applyAlgCoeffLinear {F R : Type} [Field F] [CommRing R] [Algebra F R] {n : Nat}
    (ψ : R →ₗ[F] F) (P : MvPolynomial (Fin n) R) : MvPolynomial (Fin n) F :=
  ∑ μ ∈ P.support, MvPolynomial.monomial μ (ψ (P.coeff μ))

private theorem coeff_applyAlgCoeffLinear {F R : Type} [Field F] [CommRing R] [Algebra F R]
    {n : Nat} (ψ : R →ₗ[F] F) (P : MvPolynomial (Fin n) R) (μ : Fin n →₀ ℕ) :
    (applyAlgCoeffLinear ψ P).coeff μ = ψ (P.coeff μ) := by
  unfold applyAlgCoeffLinear
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hμ : μ ∈ P.support
  · rw [Finset.sum_eq_single μ]
    · simp
    · intro ν _ hν; simp [hν]
    · intro h; exact absurd hμ h
  · rw [Finset.sum_eq_zero]
    · have h0 : P.coeff μ = 0 := MvPolynomial.notMem_support_iff.mp hμ
      rw [h0, map_zero]
    · intro ν hν
      have hne : ν ≠ μ := fun h => hμ (h ▸ hν)
      simp [hne]

/-- **Basis-Lift Evaluation Recovery (`liftROABPPoly_eval_basis_recover`):**
Evaluating `liftROABPPoly B hcomm b` at the basis elements `b : Fin m → CommROABPAlg B hcomm`
and applying `roabpEvalFunctional B hcomm` termwise recovers `B.toMvPoly` identically. -/
theorem liftROABPPoly_eval_basis_recover {F : Type} [Field F] {n w m : Nat}
    (B : ROABP F n w) (hcomm : IsCommutativeROABP B)
    (b : Module.Basis (Fin m) F (CommROABPAlg B hcomm)) :
    (∑ ν ∈ (liftROABPPoly B hcomm b).support,
      roabpEvalFunctional B hcomm (∏ j : Fin m, b j ^ ν j) •
        ((liftROABPPoly B hcomm b).coeff ν)) = B.toMvPoly := by
  let S := MvPolynomial (Fin n) F
  let R := CommROABPAlg B hcomm
  let RS := MvPolynomial (Fin n) R
  let ι : S →+* RS := MvPolynomial.map (algebraMap F R)
  let evB : MvPolynomial (Fin m) S →+* RS := MvPolynomial.eval₂Hom ι (fun j => MvPolynomial.C (b j))
  have hfac_eq : ∀ k : Fin n,
      embedPolyMat B hcomm (evB (liftLayerFactor B hcomm b k)) =
        evalMatPoly (MvPolynomial.C : F →+* S) (MvPolynomial.X (B.order.posToVar k))
          (B.layers k) := by
    intro k
    have hev_fac : evB (liftLayerFactor B hcomm b k) =
        ∑ r ∈ Finset.range (B.layers k).length,
          MvPolynomial.C (roabpLayerCoeffAlg B hcomm k r) *
            MvPolynomial.X (B.order.posToVar k) ^ r := by
      unfold liftLayerFactor
      simp only [evB, map_sum, map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']
      have hterm : ∀ j : Fin m,
          ι (Polynomial.aeval (MvPolynomial.X (B.order.posToVar k))
              (liftLayerPoly B hcomm b k j)) * MvPolynomial.C (b j) =
            ∑ r ∈ Finset.range (B.layers k).length,
              MvPolynomial.C (b.repr (roabpLayerCoeffAlg B hcomm k r) j • b j) *
                MvPolynomial.X (B.order.posToVar k) ^ r := by
        intro j
        unfold liftLayerPoly
        rw [map_sum, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, MvPolynomial.algebraMap_eq]
        have hιC : ι (MvPolynomial.C (b.repr (roabpLayerCoeffAlg B hcomm k r) j)) =
            MvPolynomial.C (algebraMap F R (b.repr (roabpLayerCoeffAlg B hcomm k r) j)) :=
          MvPolynomial.map_C (algebraMap F R) _
        have hιX : ι (MvPolynomial.X (B.order.posToVar k)) = MvPolynomial.X (B.order.posToVar k) :=
          MvPolynomial.map_X (algebraMap F R) _
        rw [hιC, hιX, Algebra.smul_def, mul_right_comm, ← MvPolynomial.C_mul]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_mul]
      congr 1
      rw [← map_sum, b.sum_repr (roabpLayerCoeffAlg B hcomm k r)]
    rw [hev_fac, map_sum, evalMatPoly_as_sum_range]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_range] at hr
    rw [map_mul, map_pow, embedPolyMat_C, embedPolyMat_X]
    dsimp only [roabpLayerCoeffAlg, CommROABPAlg.toMat]
    simp only [hr, ↓reduceDIte]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]
    rfl
  have hprod_eq : embedPolyMat B hcomm (evB (liftROABPPoly B hcomm b)) =
      B.evalLayerList (MvPolynomial.C : F →+* S) MvPolynomial.X (List.finRange n) := by
    unfold liftROABPPoly ROABP.evalLayerList
    rw [map_prod, Fin.prod_univ_def, embedPolyMat_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun k _ => ?_
    exact hfac_eq k
  have hfunc_mat : ∀ P : RS,
      applyAlgCoeffLinear (roabpEvalFunctional B hcomm) P =
        (fun i => MvPolynomial.C (B.init i)) ⬝ᵥ
          ((embedPolyMat B hcomm P) *ᵥ (fun j => MvPolynomial.C (B.final j))) := by
    intro P
    apply MvPolynomial.ext; intro μ
    rw [coeff_applyAlgCoeffLinear]
    simp only [dotProduct, Matrix.mulVec, MvPolynomial.coeff_sum]
    have hrow : ∀ i : Fin w,
        (MvPolynomial.C (B.init i) *
          ∑ j : Fin w, embedPolyMatEntry B hcomm P i j * MvPolynomial.C (B.final j)).coeff μ =
        B.init i * ∑ j : Fin w, (P.coeff μ).toMat i j * B.final j := by
      intro i
      rw [Finset.mul_sum, MvPolynomial.coeff_sum]
      have hterm : ∀ j : Fin w,
          (MvPolynomial.C (B.init i) *
            (embedPolyMatEntry B hcomm P i j * MvPolynomial.C (B.final j))).coeff μ =
          B.init i * ((P.coeff μ).toMat i j * B.final j) := by
        intro j
        rw [← mul_assoc, mul_comm _ (MvPolynomial.C (B.final j)), MvPolynomial.coeff_C_mul,
          mul_comm (B.final j), MvPolynomial.coeff_C_mul, coeff_embedPolyMatEntry]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
    change roabpEvalFunctional B hcomm (P.coeff μ) =
      ∑ i : Fin w, (MvPolynomial.C (B.init i) *
        ∑ j : Fin w, embedPolyMat B hcomm P i j * MvPolynomial.C (B.final j)).coeff μ
    have heq_row : ∀ i : Fin w,
        (MvPolynomial.C (B.init i) *
          ∑ j : Fin w, embedPolyMat B hcomm P i j * MvPolynomial.C (B.final j)).coeff μ =
        B.init i * ∑ j : Fin w, (P.coeff μ).toMat i j * B.final j := fun i => hrow i
    simp_rw [heq_row]
    rfl
  have hfunc_ev : ∀ p : MvPolynomial (Fin m) S,
      applyAlgCoeffLinear (roabpEvalFunctional B hcomm) (evB p) =
        ∑ ν ∈ p.support, roabpEvalFunctional B hcomm (∏ j : Fin m, b j ^ ν j) • (p.coeff ν) := by
    intro p
    let fMap : MvPolynomial (Fin m) S →ₗ[F] S :=
      { toFun := fun q => applyAlgCoeffLinear (roabpEvalFunctional B hcomm) (evB q)
        map_add' q₁ q₂ := by
          apply MvPolynomial.ext; intro μ
          rw [coeff_applyAlgCoeffLinear, map_add evB, AddMonoidAlgebra.coeff_add,
            Finsupp.add_apply, map_add (roabpEvalFunctional B hcomm),
            AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_applyAlgCoeffLinear,
            coeff_applyAlgCoeffLinear]
        map_smul' c q := by
          apply MvPolynomial.ext; intro μ
          rw [coeff_applyAlgCoeffLinear]
          change roabpEvalFunctional B hcomm ((evB (c • q)).coeff μ) =
            (c • applyAlgCoeffLinear (roabpEvalFunctional B hcomm) (evB q)).coeff μ
          have hsm : evB (c • q) = c • evB q := by
            rw [Algebra.smul_def, map_mul, Algebra.smul_def]
            congr 1
            change evB (MvPolynomial.C (MvPolynomial.C c)) = MvPolynomial.C (algebraMap F R c)
            rw [MvPolynomial.eval₂Hom_C]
            exact MvPolynomial.map_C (algebraMap F R) c
          rw [hsm]
          have hcoeff_sm : (c • evB q).coeff μ = c • ((evB q).coeff μ) := by
            rw [Algebra.smul_def, Algebra.smul_def]
            change ((MvPolynomial.C (algebraMap F R c)) * evB q).coeff μ =
              algebraMap F R c * (evB q).coeff μ
            rw [MvPolynomial.coeff_C_mul]
          rw [hcoeff_sm, map_smul, MvPolynomial.coeff_smul, coeff_applyAlgCoeffLinear,
            smul_eq_mul] }
    have hp_decomp : p = ∑ ν ∈ p.support, MvPolynomial.monomial ν (p.coeff ν) :=
      MvPolynomial.as_sum p
    conv_lhs => rw [show applyAlgCoeffLinear (roabpEvalFunctional B hcomm) (evB p) = fMap p from rfl,
      hp_decomp, map_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    change applyAlgCoeffLinear (roabpEvalFunctional B hcomm)
        (evB (MvPolynomial.monomial ν (p.coeff ν))) =
      roabpEvalFunctional B hcomm (∏ j : Fin m, b j ^ ν j) • p.coeff ν
    have hev_mon : evB (MvPolynomial.monomial ν (p.coeff ν)) =
        ι (p.coeff ν) * MvPolynomial.C (∏ j : Fin m, b j ^ ν j) := by
      have hm : MvPolynomial.monomial ν (p.coeff ν) =
          MvPolynomial.C (p.coeff ν) * ∏ j : Fin m, MvPolynomial.X j ^ ν j := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod]
        congr 1
        rw [← Finset.prod_subset (Finset.subset_univ ν.support)]
        intro j _ hj
        simp [Finsupp.notMem_support_iff.mp hj]
      rw [hm, map_mul, MvPolynomial.eval₂Hom_C, map_prod, map_prod]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      simp [evB]
    rw [hev_mon]
    apply MvPolynomial.ext; intro μ
    rw [coeff_applyAlgCoeffLinear, mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_smul,
      smul_eq_mul]
    have hιc : (ι (p.coeff ν)).coeff μ = algebraMap F R ((p.coeff ν).coeff μ) :=
      MvPolynomial.coeff_map (algebraMap F R) (p.coeff ν) μ
    rw [hιc, mul_comm _ (algebraMap F R _), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  have h1 := hfunc_ev (liftROABPPoly B hcomm b)
  have h2 := hfunc_mat (evB (liftROABPPoly B hcomm b))
  rw [← h1, h2, hprod_eq]
  unfold ROABP.toMvPoly ROABP.evalHom
  rw [← Matrix.dotProduct_mulVec]

end CommAlgAndBasisLift

/-! ## Section 3: Complete Bezout Idempotent Splitting & Dimension-Drop Nilpotency -/

section BezoutSplittingAndNilpotency

/-- A commutative `F`-algebra `R` is local-scalar when it is nontrivial and every element decomposes
as a scalar `algebraMap F R α` plus a nilpotent element. -/
def IsLocalScalarAlg (F R : Type) [Field F] [CommRing R] [Algebra F R] : Prop :=
  Nontrivial R ∧ ∀ x : R, ∃ α : F, IsNilpotent (x - algebraMap F R α)

private theorem localScalarAlg_scalar_unique {F R : Type} [Field F] [CommRing R] [Algebra F R]
    [Nontrivial R] {α β : F} (hnil : IsNilpotent (algebraMap F R α - algebraMap F R β)) :
    α = β := by
  by_contra hne
  have hdiff : α - β ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨k, hk⟩ := hnil
  rw [← map_sub, ← map_pow] at hk
  have hinj : Function.Injective (algebraMap F R) := RingHom.injective (algebraMap F R)
  have h0 : (α - β) ^ k = 0 := hinj (by simpa using hk)
  exact pow_ne_zero k hdiff h0

/-- Unique scalar part `χ(x) : F` extracted from a local-scalar algebra `IsLocalScalarAlg F R`. -/
noncomputable def localScalarVal {F R : Type} [Field F] [CommRing R] [Algebra F R]
    (hloc : IsLocalScalarAlg F R) (x : R) : F :=
  Classical.choose (hloc.2 x)

private theorem localScalarVal_spec {F R : Type} [Field F] [CommRing R] [Algebra F R]
    (hloc : IsLocalScalarAlg F R) (x : R) :
    IsNilpotent (x - algebraMap F R (localScalarVal hloc x)) :=
  Classical.choose_spec (hloc.2 x)

private theorem isNilpotent_neg_comm {R : Type} [CommRing R] {x : R}
    (hx : IsNilpotent x) : IsNilpotent (-x) := by
  obtain ⟨k, hk⟩ := hx
  refine ⟨k, ?_⟩
  rw [neg_pow, hk, mul_zero]

private theorem isNilpotent_mul_left_comm {R : Type} [CommRing R] (a : R) {x : R}
    (hx : IsNilpotent x) : IsNilpotent (a * x) := by
  obtain ⟨k, hk⟩ := hx
  refine ⟨k, ?_⟩
  rw [mul_pow, hk, mul_zero]

private theorem isNilpotent_mul_right_comm {R : Type} [CommRing R] {x : R} (b : R)
    (hx : IsNilpotent x) : IsNilpotent (x * b) := by
  rw [mul_comm]
  exact isNilpotent_mul_left_comm b hx

private theorem isNilpotent_add_comm {R : Type} [CommRing R] {x y : R}
    (hx : IsNilpotent x) (hy : IsNilpotent y) : IsNilpotent (x + y) := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  refine ⟨a + b, ?_⟩
  rw [add_pow]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Finset.mem_range] at hi
  by_cases hia : a ≤ i
  · have hxa : x ^ i = 0 := by
      have hd : i = a + (i - a) := by omega
      rw [hd, pow_add, ha, zero_mul]
    simp [hxa]
  · have hyb : y ^ (a + b - i) = 0 := by
      have hd : a + b - i = b + (a + b - i - b) := by omega
      rw [hd, pow_add, hb, zero_mul]
    simp [hyb]

private theorem isNilpotent_sub_comm {R : Type} [CommRing R] {x y : R}
    (hx : IsNilpotent x) (hy : IsNilpotent y) : IsNilpotent (x - y) := by
  rw [sub_eq_add_neg]
  exact isNilpotent_add_comm hx (isNilpotent_neg_comm hy)

private theorem localScalarVal_eq_of_isNilpotent {F R : Type} [Field F] [CommRing R] [Algebra F R]
    (hloc : IsLocalScalarAlg F R) {x : R} {α : F}
    (h : IsNilpotent (x - algebraMap F R α)) :
    localScalarVal hloc x = α := by
  have : Nontrivial R := hloc.1
  have hsub : IsNilpotent (algebraMap F R α - algebraMap F R (localScalarVal hloc x)) := by
    have heq : algebraMap F R α - algebraMap F R (localScalarVal hloc x) =
        (x - algebraMap F R (localScalarVal hloc x)) - (x - algebraMap F R α) := by ring
    rw [heq]
    exact isNilpotent_sub_comm (localScalarVal_spec hloc x) h
  exact (localScalarAlg_scalar_unique hsub).symm

/-- Canonical `F`-algebra homomorphism `χ : R →ₐ[F] F` on a local-scalar `F`-algebra. -/
noncomputable def localScalarHom {F R : Type} [Field F] [CommRing R] [Algebra F R]
    (hloc : IsLocalScalarAlg F R) : R →ₐ[F] F where
  toFun := localScalarVal hloc
  map_one' := by
    refine localScalarVal_eq_of_isNilpotent hloc ?_
    rw [map_one, sub_self]
    exact IsNilpotent.zero
  map_zero' := by
    refine localScalarVal_eq_of_isNilpotent hloc ?_
    rw [map_zero, sub_self]
    exact IsNilpotent.zero
  map_add' x y := by
    refine localScalarVal_eq_of_isNilpotent hloc ?_
    have heq : (x + y) - algebraMap F R (localScalarVal hloc x + localScalarVal hloc y) =
        (x - algebraMap F R (localScalarVal hloc x)) +
          (y - algebraMap F R (localScalarVal hloc y)) := by
      rw [map_add]; ring
    rw [heq]
    exact isNilpotent_add_comm (localScalarVal_spec hloc x) (localScalarVal_spec hloc y)
  map_mul' x y := by
    refine localScalarVal_eq_of_isNilpotent hloc ?_
    have heq : x * y - algebraMap F R (localScalarVal hloc x * localScalarVal hloc y) =
        (x - algebraMap F R (localScalarVal hloc x)) * y +
          algebraMap F R (localScalarVal hloc x) *
            (y - algebraMap F R (localScalarVal hloc y)) := by
      rw [map_mul]; ring
    rw [heq]
    exact isNilpotent_add_comm
      (isNilpotent_mul_right_comm y (localScalarVal_spec hloc x))
      (isNilpotent_mul_left_comm _ (localScalarVal_spec hloc y))
  commutes' c := by
    refine localScalarVal_eq_of_isNilpotent hloc ?_
    rw [Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    exact IsNilpotent.zero

/-- Unique maximal ideal `𝔪 = ker(localScalarHom hloc)` of a local-scalar `F`-algebra. -/
noncomputable def localMaxIdeal {F R : Type} [Field F] [CommRing R] [Algebra F R]
    (hloc : IsLocalScalarAlg F R) : Ideal R :=
  RingHom.ker (localScalarHom hloc).toRingHom

/-- Membership in `localMaxIdeal hloc` is equivalent to nilpotency. -/
theorem mem_localMaxIdeal_iff_isNilpotent {F R : Type} [Field F] [CommRing R] [Algebra F R]
    (hloc : IsLocalScalarAlg F R) (z : R) :
    z ∈ localMaxIdeal hloc ↔ IsNilpotent z := by
  constructor
  · intro hz
    have h0 : localScalarVal hloc z = 0 := hz
    have hspec := localScalarVal_spec hloc z
    rw [h0, map_zero, sub_zero] at hspec
    exact hspec
  · intro hnil
    change localScalarVal hloc z = 0
    refine localScalarVal_eq_of_isNilpotent hloc ?_
    simpa [map_zero, sub_zero] using hnil

private theorem ideal_span_mul_step {F R : Type} [Field F] [CommRing R] [Algebra F R]
    {s r : Nat} (v : Fin s → R) {a b : R}
    (ha : a ∈ Submodule.span F { z | ∃ f : Fin r → Fin s, z = ∏ t : Fin r, v (f t) })
    (hb : b ∈ Submodule.span F { z | ∃ g : Fin 1 → Fin s, z = ∏ t : Fin 1, v (g t) }) :
    a * b ∈ Submodule.span F { z | ∃ f : Fin (r + 1) → Fin s, z = ∏ t : Fin (r + 1), v (f t) } := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨f, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
    · rintro _ ⟨g, rfl⟩
      refine Submodule.subset_span ⟨Fin.snoc f (g 0), ?_⟩
      rw [Fin.prod_univ_one, Fin.prod_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last]
    · simp
    · intro x y _ _ hx hy; rw [mul_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx
  · simp
  · intro x y _ _ hx hy; rw [add_mul]; exact Submodule.add_mem _ hx hy
  · intro c x _ hx; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx

private theorem ideal_pow_le_finProd_span {F R : Type} [Field F] [CommRing R] [Algebra F R]
    (I : Ideal R) {s : Nat} (v : Fin s → R)
    (hv_span : (I.restrictScalars F : Submodule F R) ≤ Submodule.span F (Set.range v)) :
    ∀ r : Nat, 1 ≤ r →
      ((I ^ r).restrictScalars F : Submodule F R) ≤
        Submodule.span F { z | ∃ f : Fin r → Fin s, z = ∏ t : Fin r, v (f t) } := by
  intro r hr
  induction r with
  | zero => omega
  | succ r ih =>
      by_cases hr0 : r = 0
      · subst hr0
        rw [pow_one]
        refine hv_span.trans (Submodule.span_mono ?_)
        rintro _ ⟨i, rfl⟩
        exact ⟨fun _ => i, by simp⟩
      · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
        have ih' := ih hr1
        have h1 : ((I ^ 1).restrictScalars F : Submodule F R) ≤
            Submodule.span F { z | ∃ f : Fin 1 → Fin s, z = ∏ t : Fin 1, v (f t) } := by
          rw [pow_one]
          refine hv_span.trans (Submodule.span_mono ?_)
          rintro _ ⟨i, rfl⟩
          exact ⟨fun _ => i, by simp⟩
        rw [pow_succ]
        intro z hz
        change z ∈ I ^ r * I at hz
        refine Submodule.mul_induction_on hz ?_ ?_
        · intro a ha b hb
          exact ideal_span_mul_step v (ih' ha) (h1 (by simpa using hb))
        · intro x y hx hy
          exact Submodule.add_mem _ hx hy

private theorem finProd_nilpotent_zero {R : Type} [CommRing R] {s : Nat}
    (v : Fin s → R) (k : Fin s → Nat) (hk : ∀ i : Fin s, v i ^ k i = 0)
    (f : Fin (1 + ∑ i : Fin s, k i) → Fin s) :
    (∏ t, v (f t)) = 0 := by
  by_cases hs : s = 0
  · subst hs
    exact Fin.elim0 (f ⟨0, by simp⟩)
  · let N := 1 + ∑ i : Fin s, k i
    have hsum_card : ∑ i : Fin s, (Finset.univ.filter fun t : Fin N => f t = i).card = N := by
      have hfib := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin N))
        (Finset.univ : Finset (Fin s)) f
      simpa using hfib
    have hex : ∃ i₀ : Fin s, k i₀ < (Finset.univ.filter fun t : Fin N => f t = i₀).card := by
      by_contra hle_all
      push Not at hle_all
      have hle_sum : ∑ i : Fin s, (Finset.univ.filter fun t : Fin N => f t = i).card ≤
          ∑ i : Fin s, k i := Finset.sum_le_sum fun i _ => hle_all i
      omega
    obtain ⟨i₀, hi₀⟩ := hex
    let fib : Finset (Fin N) := Finset.univ.filter fun t : Fin N => f t = i₀
    have hcard : k i₀ < fib.card := hi₀
    have hsub_fib : (∏ t ∈ fib, v (f t)) = v i₀ ^ fib.card := by
      calc ∏ t ∈ fib, v (f t)
          = ∏ _t ∈ fib, v i₀ := Finset.prod_congr rfl fun t ht => by
              rw [(Finset.mem_filter.mp ht).2]
        _ = v i₀ ^ fib.card := Finset.prod_const _
    have hpow0 : v i₀ ^ fib.card = 0 := by
      have hdecomp : fib.card = k i₀ + (fib.card - k i₀) := by omega
      rw [hdecomp, pow_add, hk i₀, zero_mul]
    rw [← Finset.prod_sdiff (Finset.subset_univ fib), hsub_fib, hpow0, mul_zero]

private theorem localMaxIdeal_pow_eq_bot_large {F R : Type} [Field F] [CommRing R] [Algebra F R]
    [Module.Finite F R] (hloc : IsLocalScalarAlg F R) :
    ∃ N : Nat, 1 ≤ N ∧ (localMaxIdeal hloc) ^ N = ⊥ := by
  let I : Ideal R := localMaxIdeal hloc
  let IF : Submodule F R := I.restrictScalars F
  let s : Nat := Module.finrank F IF
  let b : Module.Basis (Fin s) F IF := Module.finBasis F IF
  let v : Fin s → R := fun i => (b i).1
  have hnil : ∀ i : Fin s, ∃ k : Nat, v i ^ k = 0 := fun i =>
    (mem_localMaxIdeal_iff_isNilpotent hloc (v i)).mp (b i).2
  let k : Fin s → Nat := fun i => Classical.choose (hnil i)
  have hk : ∀ i : Fin s, v i ^ k i = 0 := fun i => Classical.choose_spec (hnil i)
  let N : Nat := 1 + ∑ i : Fin s, k i
  refine ⟨N, by omega, ?_⟩
  have hv_span : IF ≤ Submodule.span F (Set.range v) := by
    intro z hz
    have hm : (⟨z, hz⟩ : IF) ∈ Submodule.span F (Set.range fun i => b i) := by
      rw [b.span_eq]; trivial
    have himg := Submodule.mem_map_of_mem (f := IF.subtype) hm
    rw [Submodule.map_span] at himg
    change z ∈ Submodule.span F (Subtype.val '' Set.range fun i => b i) at himg
    rwa [← Set.range_comp] at himg
  have hpow := ideal_pow_le_finProd_span I v hv_span N (by omega)
  rw [eq_bot_iff]
  intro z hz
  have hz_sp := hpow hz
  have hle_bot : Submodule.span F { w | ∃ f : Fin N → Fin s, w = ∏ t : Fin N, v (f t) } ≤
      (⊥ : Submodule F R) := by
    rw [Submodule.span_le]
    rintro w ⟨f, rfl⟩
    exact finProd_nilpotent_zero v k hk f
  exact hle_bot hz_sp

/-- **10-Line Dimension-Drop Nilpotency (`localScalarAlg_pow_finrank_eq_bot`):**
For every finite-dimensional local-scalar `F`-algebra `R`, `𝔪^{dim_F R} = 0` without
determinants or `[MMM93]`/`[MS95]`. -/
theorem localScalarAlg_pow_finrank_eq_bot {F R : Type} [Field F] [CommRing R] [Algebra F R]
    [Module.Finite F R] (hloc : IsLocalScalarAlg F R) :
    (localMaxIdeal hloc) ^ (Module.finrank F R) = ⊥ := by
  let I : Ideal R := localMaxIdeal hloc
  obtain ⟨N, _, hIN⟩ := localMaxIdeal_pow_eq_bot_large hloc
  have hstab : ∀ t : Nat, I ^ (t + 1) = I ^ t → I ^ t = ⊥ := by
    intro t ht
    have hconst : ∀ m : Nat, I ^ (t + m) = I ^ t := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [← add_assoc, pow_succ, ih, ← pow_succ, ht]
    have hle : I ^ t ≤ I ^ N := by
      rw [← hconst N, add_comm]
      exact Ideal.pow_le_pow_right (Nat.le_add_right N t)
    rw [hIN] at hle
    exact le_bot_iff.mp hle
  have hstep : ∀ t : Nat,
      I ^ t = ⊥ ∨ Module.finrank F ((I ^ t).restrictScalars F) + t ≤ Module.finrank F R := by
    intro t
    induction t with
    | zero =>
        right
        simpa using Submodule.finrank_le ((I ^ 0).restrictScalars F)
    | succ t ih =>
        rcases ih with hbot | hdim
        · left
          rw [pow_succ, hbot, Ideal.bot_mul]
        · by_cases heq : I ^ (t + 1) = I ^ t
          · left
            rw [heq]
            exact hstab t heq
          · right
            have hle_ideal : I ^ (t + 1) ≤ I ^ t := Ideal.pow_le_pow_right (Nat.le_succ t)
            have hlt : (I ^ (t + 1)).restrictScalars F < (I ^ t).restrictScalars F :=
              lt_of_le_of_ne hle_ideal fun h => heq (Submodule.ext fun x => by
                have := Submodule.ext_iff.mp h x
                simpa using this)
            have hlt_dim : Module.finrank F ((I ^ (t + 1)).restrictScalars F) <
                Module.finrank F ((I ^ t).restrictScalars F) :=
              Submodule.finrank_lt_finrank_of_lt hlt
            omega
  rcases hstep (Module.finrank F R) with hbot | hdim
  · exact hbot
  · have h0 : Module.finrank F ((I ^ (Module.finrank F R)).restrictScalars F) = 0 := by omega
    have hbot_sub : (I ^ (Module.finrank F R)).restrictScalars F = ⊥ :=
      Submodule.finrank_eq_zero.mp h0
    exact Submodule.ext fun x => by
      have := Submodule.ext_iff.mp hbot_sub x
      simpa using this

/-- Every monomial product of `≥ dim_F R` elements from `localMaxIdeal hloc` vanishes. -/
theorem localScalarAlg_prod_nilpotent_eq_zero {F R : Type} [Field F] [CommRing R] [Algebra F R]
    [Module.Finite F R] (hloc : IsLocalScalarAlg F R) {m : Nat} (y : Fin m → R)
    (hy : ∀ j : Fin m, y j ∈ localMaxIdeal hloc) {e : Fin m →₀ Nat}
    (hdeg : Module.finrank F R ≤ e.sum fun _ k => k) :
    (∏ j : Fin m, y j ^ e j) = 0 := by
  have hmem_gen : ∀ s : Finset (Fin m),
      (∏ j ∈ s, y j ^ e j) ∈ (localMaxIdeal hloc) ^ (∑ j ∈ s, e j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add]
        exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hy a) (e a)) ih
  have hmem : (∏ j : Fin m, y j ^ e j) ∈ (localMaxIdeal hloc) ^ (∑ j : Fin m, e j) :=
    hmem_gen Finset.univ
  have hsum_eq : (∑ j : Fin m, e j) = e.sum fun _ k => k := by
    rw [Finsupp.sum, ← Finset.sum_subset (Finset.subset_univ e.support)]
    intro j _ hj
    exact Finsupp.notMem_support_iff.mp hj
  have hle : (localMaxIdeal hloc) ^ (∑ j : Fin m, e j) ≤
      (localMaxIdeal hloc) ^ (Module.finrank F R) :=
    Ideal.pow_le_pow_right (hsum_eq ▸ hdeg)
  have hbot := hle hmem
  rw [localScalarAlg_pow_finrank_eq_bot hloc] at hbot
  exact hbot

/-- Single-step algebraic splitting over `[IsAlgClosed F]`: whenever a nontrivial finite-dim
commutative `F`-algebra is not local-scalar, `minpoly` + Bezout coprimality produces nontrivial
orthogonal idempotents `e₁ + e₂ = 1`. -/
theorem bezout_idempotent_split_step {F R : Type} [Field F] [IsAlgClosed F]
    [CommRing R] [Algebra F R] [Module.Finite F R]
    (hnt : Nontrivial R) (hnloc : ¬ IsLocalScalarAlg F R) :
    ∃ e₁ e₂ : R, e₁ + e₂ = 1 ∧ e₁ * e₂ = 0 ∧ e₁ * e₁ = e₁ ∧ e₂ * e₂ = e₂ ∧
      e₁ ≠ 0 ∧ e₂ ≠ 0 := by
  have hx_ex : ∃ x : R, ∀ α : F, ¬ IsNilpotent (x - algebraMap F R α) := by
    by_contra hall
    push Not at hall
    exact hnloc ⟨hnt, hall⟩
  obtain ⟨x, hx⟩ := hx_ex
  let p : Polynomial F := minpoly F x
  have hint : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  have hmon : p.Monic := minpoly.monic hint
  have hp0 : p ≠ 0 := hmon.ne_zero
  have hdeg_pos : 0 < p.natDegree := minpoly.natDegree_pos hint
  have hdeg_ne : p.degree ≠ 0 :=
    (Polynomial.natDegree_pos_iff_degree_pos.mp hdeg_pos).ne'
  obtain ⟨α, hroot⟩ := IsAlgClosed.exists_root p hdeg_ne
  let r : Nat := p.rootMultiplicity α
  have hr_pos : 1 ≤ r := (Polynomial.rootMultiplicity_pos hp0).mpr hroot
  obtain ⟨q, hp_eq⟩ := Polynomial.pow_rootMultiplicity_dvd p α
  have hq0 : q ≠ 0 := by
    intro hq
    rw [hq, mul_zero] at hp_eq
    exact hp0 hp_eq
  have hq_eval : q.eval α ≠ 0 := by
    intro hqα
    have hdvd : Polynomial.X - Polynomial.C α ∣ q := Polynomial.dvd_iff_isRoot.mpr hqα
    obtain ⟨q', hq'⟩ := hdvd
    have hdvd_succ : (Polynomial.X - Polynomial.C α) ^ (r + 1) ∣ p := by
      refine ⟨q', ?_⟩
      rw [hp_eq, hq', pow_succ]
      ring
    exact absurd ((Polynomial.le_rootMultiplicity_iff hp0).mpr hdvd_succ) (by omega)
  have hq_deg_pos : 1 ≤ q.natDegree := by
    by_contra hq_le
    have hq0_deg : q.natDegree = 0 := by omega
    rw [Polynomial.natDegree_eq_zero] at hq0_deg
    obtain ⟨c, hqc⟩ := hq0_deg
    rw [← hqc] at hp_eq
    have hlead_rhs : (((Polynomial.X - Polynomial.C α) ^ r) * Polynomial.C c).leadingCoeff = c := by
      have hm : ((Polynomial.X - Polynomial.C α) ^ r).Monic := (Polynomial.monic_X_sub_C α).pow r
      rw [Polynomial.leadingCoeff_mul, hm.leadingCoeff, one_mul, Polynomial.leadingCoeff_C]
    have hc1 : c = 1 := by
      have := hmon.leadingCoeff
      rw [hp_eq, hlead_rhs] at this
      exact this
    rw [hc1, map_one, mul_one] at hp_eq
    have haev : Polynomial.aeval x p = 0 := minpoly.aeval F x
    rw [hp_eq, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at haev
    exact hx α ⟨r, haev⟩
  have hcop_lin : IsCoprime (Polynomial.X - Polynomial.C α) q := by
    let u : Polynomial F := -Polynomial.C (q.eval α)⁻¹ * (q /ₘ (Polynomial.X - Polynomial.C α))
    let v : Polynomial F := Polynomial.C (q.eval α)⁻¹
    refine ⟨u, v, ?_⟩
    have hmod := Polynomial.modByMonic_add_div q (Polynomial.X - Polynomial.C α)
    rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at hmod
    have hcomb : Polynomial.C (q.eval α) = q - (Polynomial.X - Polynomial.C α) *
        (q /ₘ (Polynomial.X - Polynomial.C α)) := by
      linear_combination hmod
    calc u * (Polynomial.X - Polynomial.C α) + v * q
        = Polynomial.C (q.eval α)⁻¹ *
            (q - (Polynomial.X - Polynomial.C α) * (q /ₘ (Polynomial.X - Polynomial.C α))) := by
          dsimp [u, v]; ring
      _ = Polynomial.C (q.eval α)⁻¹ * Polynomial.C (q.eval α) := by rw [← hcomb]
      _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hq_eval, map_one]
  obtain ⟨a, b, hab⟩ := hcop_lin.pow_left (m := r)
  let e₂ : R := Polynomial.aeval x (a * (Polynomial.X - Polynomial.C α) ^ r)
  let e₁ : R := Polynomial.aeval x (b * q)
  have hsum : e₁ + e₂ = 1 := by
    dsimp [e₁, e₂]
    rw [← map_add, add_comm (b * q), hab, map_one]
  have hmul0 : e₁ * e₂ = 0 := by
    dsimp [e₁, e₂]
    rw [← map_mul]
    have hfac : (b * q) * (a * (Polynomial.X - Polynomial.C α) ^ r) = (b * a) * p := by
      rw [hp_eq]; ring
    rw [hfac, map_mul, minpoly.aeval, mul_zero]
  have he1_sq : e₁ * e₁ = e₁ := by
    calc e₁ * e₁ = e₁ * (1 - e₂) := by rw [← hsum]; ring
      _ = e₁ - e₁ * e₂ := by ring
      _ = e₁ := by rw [hmul0, sub_zero]
  have he2_sq : e₂ * e₂ = e₂ := by
    calc e₂ * e₂ = (1 - e₁) * e₂ := by rw [← hsum]; ring
      _ = e₂ - e₁ * e₂ := by ring
      _ = e₂ := by rw [hmul0, sub_zero]
  have hr_deg_lt : ((Polynomial.X - Polynomial.C α) ^ r).natDegree < p.natDegree := by
    have hXr : (Polynomial.X - Polynomial.C α) ^ r ≠ 0 :=
      ((Polynomial.monic_X_sub_C α).pow r).ne_zero
    rw [hp_eq, Polynomial.natDegree_mul hXr hq0]
    omega
  have hq_deg_lt : q.natDegree < p.natDegree := by
    have hXr : (Polynomial.X - Polynomial.C α) ^ r ≠ 0 :=
      ((Polynomial.monic_X_sub_C α).pow r).ne_zero
    have hXr_deg : ((Polynomial.X - Polynomial.C α) ^ r).natDegree = r := by
      simp [Polynomial.natDegree_pow]
    rw [hp_eq, Polynomial.natDegree_mul hXr hq0, hXr_deg]
    omega
  have he1_ne : e₁ ≠ 0 := by
    intro he1_0
    rw [he1_0, zero_add] at hsum
    have hq_zero : Polynomial.aeval x q = 0 := by
      have haev : Polynomial.aeval x q * e₂ = 0 := by
        dsimp [e₂]
        rw [← map_mul]
        have hfac : q * (a * (Polynomial.X - Polynomial.C α) ^ r) = a * p := by
          rw [hp_eq]; ring
        rw [hfac, map_mul, minpoly.aeval, mul_zero]
      rwa [hsum, mul_one] at haev
    have hdvd := minpoly.dvd F x hq_zero
    have hle : p.natDegree ≤ q.natDegree := Polynomial.natDegree_le_of_dvd hdvd hq0
    omega
  have he2_ne : e₂ ≠ 0 := by
    intro he2_0
    rw [he2_0, add_zero] at hsum
    have hr_zero : Polynomial.aeval x ((Polynomial.X - Polynomial.C α) ^ r) = 0 := by
      have haev : Polynomial.aeval x ((Polynomial.X - Polynomial.C α) ^ r) * e₁ = 0 := by
        dsimp [e₁]
        rw [← map_mul]
        have hfac : (Polynomial.X - Polynomial.C α) ^ r * (b * q) = b * p := by
          rw [hp_eq]; ring
        rw [hfac, map_mul, minpoly.aeval, mul_zero]
      rwa [hsum, mul_one] at haev
    have hdvd := minpoly.dvd F x hr_zero
    have hXr : (Polynomial.X - Polynomial.C α) ^ r ≠ 0 :=
      ((Polynomial.monic_X_sub_C α).pow r).ne_zero
    have hle : p.natDegree ≤ ((Polynomial.X - Polynomial.C α) ^ r).natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd hXr
    omega
  exact ⟨e₁, e₂, hsum, hmul0, he1_sq, he2_sq, he1_ne, he2_ne⟩

/-- Single local-scalar factor `(e_u, R_u, π_u)` inside a finite-dimensional commutative
`F`-algebra decomposition `R ≅ ∏_u R_u`. -/
structure LocalFactor (F R : Type) [Field F] [CommRing R] [Algebra F R] where
  -- Orthogonal idempotent in `R` corresponding to this factor.
  idem : R
  -- Idempotence `idem * idem = idem`.
  idem_sq : idem * idem = idem
  -- Local-scalar quotient algebra `R_u`.
  localRing : Type
  -- Commutative ring instance on `localRing`.
  [localCommRing : CommRing localRing]
  -- `F`-algebra instance on `localRing`.
  [localAlgebra : Algebra F localRing]
  -- Finite-dimensionality of `localRing` over `F`.
  [localFinite : Module.Finite F localRing]
  -- Local-scalar decomposition guarantee on `localRing`.
  isLocal : IsLocalScalarAlg F localRing
  -- Surjective `F`-algebra projection `π_u : R →ₐ[F] localRing`.
  proj : R →ₐ[F] localRing
  -- `proj` maps `idem` to `1`.
  proj_idem : proj idem = 1
  -- Kernel characterization: `proj x = 0 ↔ idem * x = 0`.
  proj_ker_idem : ∀ x : R, proj x = 0 ↔ idem * x = 0
  -- Strict positivity of the factor dimension `dim_F R_u ≥ 1`.
  finrank_pos : 0 < Module.finrank F localRing

attribute [instance] LocalFactor.localCommRing LocalFactor.localAlgebra LocalFactor.localFinite

/-- Complete orthogonal-idempotent decomposition `R ≅ ∏_u R_u` of a finite-dimensional
commutative `F`-algebra into local-scalar factors (`∑ m_u = dim_F R`). -/
structure LocalScalarDecomp (F R : Type) [Field F] [CommRing R] [Algebra F R] where
  -- List of local-scalar factors.
  factors : List (LocalFactor F R)
  -- Sum of orthogonal idempotents equals `1`.
  sum_idem : (factors.map LocalFactor.idem).sum = 1
  -- Distinct factors have annihilating idempotents (`e_u * e_v = 0`).
  pairwise_ortho : factors.Pairwise fun a b => a.idem * b.idem = 0
  -- Factor dimensions partition `dim_F R`.
  sum_finrank : (factors.map fun f => Module.finrank F f.localRing).sum = Module.finrank F R

private theorem idem_mul_eq_of_quot_eq {R : Type} [CommRing R]
    {e : R} (he : e * e = e) {x y : R}
    (hxy : Ideal.Quotient.mk (Ideal.span {1 - e}) x =
      Ideal.Quotient.mk (Ideal.span {1 - e}) y) :
    e * x = e * y := by
  have hmem : x - y ∈ Ideal.span {1 - e} :=
    Ideal.Quotient.eq.mp hxy
  rw [Ideal.mem_span_singleton] at hmem
  obtain ⟨a, ha⟩ := hmem
  have hzero : e * (x - y) = 0 := by
    rw [ha]
    calc e * ((1 - e) * a) = (e - e * e) * a := by ring
      _ = (e - e) * a := by rw [he]
      _ = 0 := by ring
  exact sub_eq_zero.mp (by linear_combination hzero)

private noncomputable def liftLocalFactor {F R : Type} [Field F] [CommRing R] [Algebra F R]
    (e : R) (he : e * e = e)
    (f : LocalFactor F (R ⧸ Ideal.span {1 - e})) : LocalFactor F R :=
  let I : Ideal R := Ideal.span {1 - e}
  let π : R →ₐ[F] (R ⧸ I) := Ideal.Quotient.mkₐ F I
  let u : R := e * Quotient.out f.idem
  have hπ_out : ∀ q : R ⧸ I, π (Quotient.out q) = q :=
    fun q => Quotient.out_eq q
  have hπ_e : π e = 1 := by
    have hmem : 1 - e ∈ I := Ideal.subset_span (Set.mem_singleton (1 - e))
    have h0 : π (1 - e) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [map_sub, map_one] at h0
    exact (sub_eq_zero.mp h0).symm
  have hπ_u : π u = f.idem := by
    dsimp [u]
    rw [map_mul, hπ_e, one_mul, hπ_out]
  have hu_mul : e * u = u := by
    dsimp [u]
    rw [← mul_assoc, he]
  have hu_sq : u * u = u := by
    have hq : π (u * u) = π u := by
      rw [map_mul, hπ_u, f.idem_sq]
    have hmul := idem_mul_eq_of_quot_eq he hq
    rwa [show e * (u * u) = (e * u) * u by ring, hu_mul] at hmul
  { idem := u
    idem_sq := hu_sq
    localRing := f.localRing
    localCommRing := f.localCommRing
    localAlgebra := f.localAlgebra
    localFinite := f.localFinite
    isLocal := f.isLocal
    proj := f.proj.comp π
    proj_idem := by
      change f.proj (π u) = 1
      rw [hπ_u, f.proj_idem]
    proj_ker_idem := fun x => by
      change f.proj (π x) = 0 ↔ u * x = 0
      rw [f.proj_ker_idem, ← hπ_u, ← map_mul]
      constructor
      · intro h
        have hq : π (u * x) = π 0 := by rwa [map_zero]
        have hmul := idem_mul_eq_of_quot_eq he hq
        rwa [mul_zero, ← mul_assoc, hu_mul] at hmul
      · intro h
        rw [h, map_zero]
    finrank_pos := f.finrank_pos }

private theorem split_quot_linearEquiv {F R : Type} [Field F] [CommRing R] [Algebra F R]
    {e₁ e₂ : R} (hsum : e₁ + e₂ = 1) (hmul : e₁ * e₂ = 0) (he1 : e₁ * e₁ = e₁)
    (he2 : e₂ * e₂ = e₂) :
    Nonempty (R ≃ₗ[F] (R ⧸ Ideal.span {1 - e₁}) × (R ⧸ Ideal.span {1 - e₂})) := by
  let I₁ : Ideal R := Ideal.span {1 - e₁}
  let I₂ : Ideal R := Ideal.span {1 - e₂}
  let qMap1 : R →ₗ[F] (R ⧸ I₁) := (Ideal.Quotient.mkₐ F I₁).toLinearMap
  let qMap2 : R →ₗ[F] (R ⧸ I₂) := (Ideal.Quotient.mkₐ F I₂).toLinearMap
  let fwd : R →ₗ[F] (R ⧸ I₁) × (R ⧸ I₂) := LinearMap.prod qMap1 qMap2
  let hinv_wd : (R ⧸ I₁) × (R ⧸ I₂) → R := fun q =>
    e₁ * Quotient.out q.1 + e₂ * Quotient.out q.2
  have hmk₁_e1 : Ideal.Quotient.mk I₁ e₁ = 1 := by
    have h0 : Ideal.Quotient.mk I₁ (1 - e₁) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [map_sub, map_one] at h0
    exact (sub_eq_zero.mp h0).symm
  have hmk₂_e2 : Ideal.Quotient.mk I₂ e₂ = 1 := by
    have h0 : Ideal.Quotient.mk I₂ (1 - e₂) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [map_sub, map_one] at h0
    exact (sub_eq_zero.mp h0).symm
  have hmk₁_e2 : Ideal.Quotient.mk I₁ e₂ = 0 := by
    have he2' : e₂ = e₂ * (1 - e₁) := by rw [mul_sub, mul_one, mul_comm e₂ e₁, hmul, sub_zero]
    rw [he2']
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mul_mem_left I₁ e₂ (Ideal.subset_span rfl))
  have hmk₂_e1 : Ideal.Quotient.mk I₂ e₁ = 0 := by
    have he1' : e₁ = e₁ * (1 - e₂) := by rw [mul_sub, mul_one, hmul, sub_zero]
    rw [he1']
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mul_mem_left I₂ e₁ (Ideal.subset_span rfl))
  have hlinv : Function.LeftInverse hinv_wd fwd := by
    intro x
    dsimp [hinv_wd, fwd, qMap1, qMap2]
    have h1 := idem_mul_eq_of_quot_eq he1 (Quotient.out_eq (Ideal.Quotient.mk I₁ x))
    have h2 := idem_mul_eq_of_quot_eq he2 (Quotient.out_eq (Ideal.Quotient.mk I₂ x))
    change e₁ * Quotient.out (Ideal.Quotient.mk I₁ x) +
        e₂ * Quotient.out (Ideal.Quotient.mk I₂ x) = x
    rw [h1, h2, ← add_mul, hsum, one_mul]
  have hrinv : Function.RightInverse hinv_wd fwd := by
    rintro ⟨q₁, q₂⟩
    dsimp [hinv_wd, fwd, qMap1, qMap2]
    have hmk_out₁ : ∀ q : R ⧸ I₁, Ideal.Quotient.mk I₁ (Quotient.out q) = q := Quotient.out_eq
    have hmk_out₂ : ∀ q : R ⧸ I₂, Ideal.Quotient.mk I₂ (Quotient.out q) = q := Quotient.out_eq
    ext
    · change Ideal.Quotient.mk I₁ (e₁ * Quotient.out q₁ + e₂ * Quotient.out q₂) = q₁
      rw [map_add, map_mul, map_mul, hmk₁_e1, hmk₁_e2, one_mul, zero_mul, add_zero, hmk_out₁]
    · change Ideal.Quotient.mk I₂ (e₁ * Quotient.out q₁ + e₂ * Quotient.out q₂) = q₂
      rw [map_add, map_mul, map_mul, hmk₂_e1, hmk₂_e2, zero_mul, one_mul, zero_add, hmk_out₂]
  exact ⟨LinearEquiv.ofBijective fwd ⟨hlinv.injective, hrinv.surjective⟩⟩

private theorem liftLocalFactor_sum_idem {F R : Type} [Field F] [CommRing R] [Algebra F R]
    (e : R) (he : e * e = e) (D : LocalScalarDecomp F (R ⧸ Ideal.span {1 - e})) :
    ((D.factors.map (liftLocalFactor e he)).map LocalFactor.idem).sum = e := by
  let I : Ideal R := Ideal.span {1 - e}
  let L := D.factors.map (liftLocalFactor e he)
  have hmk_out : ∀ q : R ⧸ I, Ideal.Quotient.mk I (Quotient.out q) = q := Quotient.out_eq
  have hmk_e : Ideal.Quotient.mk I e = 1 := by
    have h0 : Ideal.Quotient.mk I (1 - e) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [map_sub, map_one] at h0
    exact (sub_eq_zero.mp h0).symm
  have hπ_sum : Ideal.Quotient.mk I (L.map LocalFactor.idem).sum = Ideal.Quotient.mk I e := by
    rw [hmk_e, ← D.sum_idem]
    dsimp [L]
    rw [List.map_map, map_list_sum, List.map_map]
    congr 1
    refine List.map_congr_left fun f _ => ?_
    simp only [Function.comp_apply, liftLocalFactor, map_mul, hmk_e, one_mul, hmk_out]
  have hmul_sum := idem_mul_eq_of_quot_eq he hπ_sum
  have hleft : e * (L.map LocalFactor.idem).sum = (L.map LocalFactor.idem).sum := by
    have hmul_sum_list : ∀ (a : R) (xs : List R), a * xs.sum = (xs.map (a * ·)).sum := by
      intro a xs
      induction xs with
      | nil => simp
      | cons x xs ih => simp [mul_add, ih]
    dsimp [L]
    rw [List.map_map, hmul_sum_list, List.map_map]
    congr 1
    refine List.map_congr_left fun f _ => ?_
    simp only [Function.comp_apply, liftLocalFactor, ← mul_assoc, he]
  rwa [hleft, he] at hmul_sum

private theorem liftLocalFactor_pairwise_ortho {F R : Type} [Field F] [CommRing R] [Algebra F R]
    (e : R) (he : e * e = e) (D : LocalScalarDecomp F (R ⧸ Ideal.span {1 - e})) :
    (D.factors.map (liftLocalFactor e he)).Pairwise fun a b => a.idem * b.idem = 0 := by
  let I : Ideal R := Ideal.span {1 - e}
  have hmk_out : ∀ q : R ⧸ I, Ideal.Quotient.mk I (Quotient.out q) = q := Quotient.out_eq
  have hmk_e : Ideal.Quotient.mk I e = 1 := by
    have h0 : Ideal.Quotient.mk I (1 - e) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [map_sub, map_one] at h0
    exact (sub_eq_zero.mp h0).symm
  rw [List.pairwise_map]
  refine D.pairwise_ortho.imp ?_
  intro f g hfg
  dsimp only [liftLocalFactor]
  have hq : Ideal.Quotient.mk I ((e * Quotient.out f.idem) * (e * Quotient.out g.idem)) =
      Ideal.Quotient.mk I 0 := by
    rw [map_mul, map_mul, map_mul, hmk_e, one_mul, one_mul, hmk_out, hmk_out, hfg, map_zero]
  have hm := idem_mul_eq_of_quot_eq he hq
  have hsimp : e * ((e * Quotient.out f.idem) * (e * Quotient.out g.idem)) =
      (e * Quotient.out f.idem) * (e * Quotient.out g.idem) := by
    calc e * ((e * Quotient.out f.idem) * (e * Quotient.out g.idem))
        = ((e * e) * Quotient.out f.idem) * (e * Quotient.out g.idem) := by ring
      _ = (e * Quotient.out f.idem) * (e * Quotient.out g.idem) := by rw [he]
  rwa [hsimp, mul_zero] at hm

/-- **Complete Bezout Orthogonal-Idempotent Splitting (`commAlg_bezout_idempotent_split`):**
Over any `[Field F] [IsAlgClosed F]`, every finite-dimensional commutative `F`-algebra `R`
splits completely into orthogonal local-scalar factors `R ≅ ∏_u R_u` (`∑ m_u = dim_F R`),
with `0` `[MMM93]` / `[MS95]` black boxes. -/
theorem commAlg_bezout_idempotent_split {F : Type} [Field F] [IsAlgClosed F] :
    ∀ (d : Nat) (R : Type) [CommRing R] [Algebra F R] [Module.Finite F R],
      Module.finrank F R = d → Nonempty (LocalScalarDecomp F R) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
      intro R _ _ _ hd
      by_cases hsub : Subsingleton R
      · have hd0 : Module.finrank F R = 0 := by
          have : Subsingleton R := hsub
          exact Module.finrank_zero_of_subsingleton
        exact ⟨⟨[], by simpa using (Subsingleton.elim (0 : R) 1), List.Pairwise.nil, by simp [hd0]⟩⟩
      · have hnt : Nontrivial R := not_subsingleton_iff_nontrivial.mp hsub
        by_cases hloc : IsLocalScalarAlg F R
        · have hpos : 0 < Module.finrank F R := Module.finrank_pos
          exact ⟨⟨[{
            idem := 1
            idem_sq := mul_one 1
            localRing := R
            isLocal := hloc
            proj := AlgHom.id F R
            proj_idem := rfl
            proj_ker_idem := fun x => by simp
            finrank_pos := hpos }],
            by simp, by simp, by simp⟩⟩
        · obtain ⟨e₁, e₂, hsum, hmul, he1, he2, he1_ne, he2_ne⟩ :=
            bezout_idempotent_split_step hnt hloc
          let I₁ : Ideal R := Ideal.span {1 - e₁}
          let I₂ : Ideal R := Ideal.span {1 - e₂}
          let R₁ := R ⧸ I₁
          let R₂ := R ⧸ I₂
          obtain ⟨eqv⟩ := split_quot_linearEquiv (F := F) hsum hmul he1 he2
          have hdim_sum : Module.finrank F R₁ + Module.finrank F R₂ = Module.finrank F R := by
            rw [← Module.finrank_prod (R := F) (M := R₁) (M' := R₂)]
            exact (LinearEquiv.finrank_eq eqv).symm
          have hnt₁ : Nontrivial R₁ := by
            refine nontrivial_iff.mpr ⟨Ideal.Quotient.mk I₁ e₁, 0, fun h => ?_⟩
            have h0 := idem_mul_eq_of_quot_eq he1 h
            rw [he1, mul_zero] at h0
            exact he1_ne h0
          have hnt₂ : Nontrivial R₂ := by
            refine nontrivial_iff.mpr ⟨Ideal.Quotient.mk I₂ e₂, 0, fun h => ?_⟩
            have h0 := idem_mul_eq_of_quot_eq he2 h
            rw [he2, mul_zero] at h0
            exact he2_ne h0
          have hpos₁ : 0 < Module.finrank F R₁ := by
            let _ : Nontrivial R₁ := hnt₁
            exact Module.finrank_pos
          have hpos₂ : 0 < Module.finrank F R₂ := by
            let _ : Nontrivial R₂ := hnt₂
            exact Module.finrank_pos
          have hlt₁ : Module.finrank F R₁ < d := by omega
          have hlt₂ : Module.finrank F R₂ < d := by omega
          obtain ⟨D₁⟩ := ih (Module.finrank F R₁) hlt₁ R₁ rfl
          obtain ⟨D₂⟩ := ih (Module.finrank F R₂) hlt₂ R₂ rfl
          let L₁ := D₁.factors.map (liftLocalFactor e₁ he1)
          let L₂ := D₂.factors.map (liftLocalFactor e₂ he2)
          have hsum₁ : (L₁.map LocalFactor.idem).sum = e₁ :=
            liftLocalFactor_sum_idem e₁ he1 D₁
          have hsum₂ : (L₂.map LocalFactor.idem).sum = e₂ :=
            liftLocalFactor_sum_idem e₂ he2 D₂
          have horth₁ : L₁.Pairwise fun a b => a.idem * b.idem = 0 :=
            liftLocalFactor_pairwise_ortho e₁ he1 D₁
          have horth₂ : L₂.Pairwise fun a b => a.idem * b.idem = 0 :=
            liftLocalFactor_pairwise_ortho e₂ he2 D₂
          have horth_cross : ∀ a ∈ L₁, ∀ b ∈ L₂, a.idem * b.idem = 0 := by
            intro a ha b hb
            rcases List.mem_map.mp ha with ⟨f, _, rfl⟩
            rcases List.mem_map.mp hb with ⟨g, _, rfl⟩
            dsimp only [liftLocalFactor]
            calc (e₁ * Quotient.out f.idem) * (e₂ * Quotient.out g.idem)
                = (e₁ * e₂) * (Quotient.out f.idem * Quotient.out g.idem) := by ring
              _ = 0 := by rw [hmul, zero_mul]
          refine ⟨{
            factors := L₁ ++ L₂
            sum_idem := by rw [List.map_append, List.sum_append, hsum₁, hsum₂, hsum]
            pairwise_ortho := List.pairwise_append.mpr ⟨horth₁, horth₂, horth_cross⟩
            sum_finrank := by
              rw [List.map_append, List.sum_append]
              have hfr₁ : (L₁.map fun f => Module.finrank F f.localRing).sum =
                  Module.finrank F R₁ := by
                dsimp [L₁]; rw [List.map_map]; exact D₁.sum_finrank
              have hfr₂ : (L₂.map fun f => Module.finrank F f.localRing).sum =
                  Module.finrank F R₂ := by
                dsimp [L₂]; rw [List.map_map]; exact D₂.sum_finrank
              rw [hfr₁, hfr₂, hdim_sum] }⟩

private theorem list_length_le_map_sum {α : Type*} (g : α → Nat)
    (hg : ∀ x : α, 1 ≤ g x) : ∀ xs : List α, xs.length ≤ (xs.map g).sum
  | [] => by simp
  | x :: xs => by
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have hx := hg x
      have ih := list_length_le_map_sum g hg xs
      omega

/-- Number of local-scalar factors in `D : LocalScalarDecomp F R` is at most `dim_F R`. -/
theorem LocalScalarDecomp.factors_length_le {F R : Type} [Field F] [CommRing R] [Algebra F R]
    (D : LocalScalarDecomp F R) :
    D.factors.length ≤ Module.finrank F R := by
  have hle : D.factors.length ≤ (D.factors.map fun f => Module.finrank F f.localRing).sum :=
    list_length_le_map_sum (fun f : LocalFactor F R => Module.finrank F f.localRing)
      (fun (f : LocalFactor F R) => f.finrank_pos) D.factors
  linarith [hle, D.sum_finrank]

/-- The `90°` real rotation matrix `J₂ = [[0, -1], [1, 0]]` over `ℝ`. -/
def realRotMat : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, -1; 1, 0]

/-- `1`-variable, width-`2` real commutative `ROABP` generated by `1` and `realRotMat`. -/
def realRotCommROABP : ROABP ℝ 1 2 where
  order := VarOrder.id 1
  init := ![1, 0]
  layers := fun _ => [1, realRotMat]
  final := ![0, 1]

/-- `realRotCommROABP` is commutative. -/
theorem realRotCommROABP_isCommutative : IsCommutativeROABP realRotCommROABP := by
  intro _ _ A₁ A₂ h₁ h₂
  rcases List.mem_cons.mp h₁ with rfl | h₁'
  · rcases List.mem_cons.mp h₂ with rfl | h₂'
    · rfl
    · rw [List.mem_singleton.mp h₂', one_mul, mul_one]
  · rw [List.mem_singleton.mp h₁']
    rcases List.mem_cons.mp h₂ with rfl | h₂'
    · rw [mul_one, one_mul]
    · rw [List.mem_singleton.mp h₂']

/-- **Non-Algebraically-Closed Counterexample (`real_rotation_no_local_scalar_decomp`):**
Over `ℝ`, the `2 × 2` commutative `ROABP` generated by `realRotMat` (`J₂^2 = -I`) has no
`ℝ`-algebra homomorphism `CommROABPAlg →ₐ[ℝ] ℝ` and hence no `LocalScalarDecomp ℝ`. -/
theorem real_rotation_no_local_scalar_decomp :
    (∀ _ : CommROABPAlg realRotCommROABP realRotCommROABP_isCommutative →ₐ[ℝ] ℝ, False) ∧
    (∀ _ : LocalScalarDecomp ℝ (CommROABPAlg realRotCommROABP realRotCommROABP_isCommutative),
      False) := by
  let R := CommROABPAlg realRotCommROABP realRotCommROABP_isCommutative
  let j : R := roabpLayerCoeffAlg realRotCommROABP realRotCommROABP_isCommutative 0 1
  have hj_sq : j * j = -1 := by
    apply CommROABPAlg.ext
    apply Subtype.ext
    change j.toMat * j.toMat = -1
    have hj_mat : j.toMat = realRotMat := by
      simp [j, roabpLayerCoeffAlg, realRotCommROABP, CommROABPAlg.toMat]
    rw [hj_mat]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [realRotMat, Matrix.mul_apply, Fin.sum_univ_two]
  have hno_hom : ∀ χ : R →ₐ[ℝ] ℝ, False := by
    intro χ
    have hsq : χ j * χ j = -1 := by
      rw [← map_mul, hj_sq, map_neg, map_one]
    have hnonneg : (0 : ℝ) ≤ χ j * χ j := mul_self_nonneg (χ j)
    linarith
  refine ⟨hno_hom, fun D => ?_⟩
  cases hfac : D.factors with
  | nil =>
      have h01 : (0 : R) = 1 := by
        have hsum := D.sum_idem
        rw [hfac, List.map_nil, List.sum_nil] at hsum
        exact hsum
      have h10 : ((1 : R).toMat 0 0) = (0 : R).toMat 0 0 := by
        rw [← h01]
      simp [toMat_one, toMat_zero] at h10
  | cons f _ =>
      exact hno_hom ((localScalarHom f.isLocal).comp f.proj)

end BezoutSplittingAndNilpotency

end PNP.RT22CommAlgebraBezoutCore
