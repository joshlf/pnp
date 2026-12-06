/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SchwartzZippelAndPITCore
import PNP.IdealProofSystemCore
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.ZMod.Basic

/-!
# Bounded-Depth Root Closure (`DSY '09`) & Black-Box Multivariate Factoring (`KT '90`)

This module formalizes two foundational pillars of algebraic circuit factoring and
hardness-randomness beyond white-box characteristic-zero `VP` closure:

1. **Bounded-Depth Arithmetic Circuits & Affine Substitution (`Section 1`):**
   - Defines unbounded-fan-in layered `BoundedDepthCircuit F n` with affine linear-form leaves
     (`lin`), weighted linear-combination gates (`sum`), and product gates (`prod`), with exact
     `depth`, `size`, `formalDegree`, `toMvPoly`, and `substLin` (depth-preserving affine shift).

2. **`DSY '09` Bounded-Depth Root/Factor Closure (`Section 2`):**
   - Formalizes Dvir, Shpilka, and Yehudayoff (*"Hardness-Randomness Tradeoffs for Bounded Depth
     Arithmetic Circuits"*, *SIAM J. Comput.* 39(4):1279–1293, 2009, `doi:10.1137/080735850`).
   - Proves characteristic-guarded separability reduction (`dsy_separable_derivative_exists`):
     if `P_Y.eval f = 0` and `ringChar F = 0 ∨ r < ringChar F`, then `k := P_Y.rootMultiplicity f`
     satisfies `1 ≤ k ≤ r` and `Q_Y := derivative^[k - 1] P_Y` has simple root `f`.
   - Constructs the truncated Catalan-tree power series `dsyTreePoly F r m` of support size
     `≤ (m + 1)^r`, proving `dsy_bounded_depth_root_closure` (`depth ≤ P.depth + 3`,
     `size ≤ poly(s, D, (m + 1)^r)`) under `ringChar F = 0 ∨ max m r < ringChar F` (and under
     `ringChar F = 0 ∨ m < ringChar F` when `r ≤ m`), plus the explicit `char = 2` Frobenius
     inseparability counterexample `y^2 - (1 + x)` (`dsy_char2_frobenius_counterexample`).

3. **`KT '90` Black-Box Multivariate GCD & Factoring (`Section 3`):**
   - Formalizes Kaltofen and Trager (*"Computing with polynomials given by black boxes for their
     evaluations: Greatest common divisors, factorization, separation of numerators and
     denominators"*, *J. Symbolic Comput.* 9(3):301–320, 1990,
     `doi:10.1016/S0747-7171(08)80015-6`).
   - Constructs `lineRestrict`, `planeRestrict`, `(D + 1)^2`-query 2D Lagrange plane recovery
     (`kt90RecoverPlanePoly`), bivariate `F[t][s]` Hensel factor lifting (`kt90BivariateHenselLift`),
     the black-box factor evaluator `kt90EvalFactor` (`kt90_blackbox_factor_eval_correct`), the
     black-box GCD evaluator `kt90EvalGCD` (`kt90_blackbox_gcd_correct`), and the Schwartz–Zippel
     good-direction density bound (`kt90_good_direction_count_le`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.DSYBoundedDepthRootClosureAndKT90

open scoped BigOperators Polynomial
open PNP.IdealProofSystem
open PNP.SchwartzZippelPIT

/-! ## Section 1: Bounded-Depth Arithmetic Circuits & Affine Substitution -/

section BoundedDepthCircuits

/-- Unbounded-fan-in layered arithmetic circuit over `F` in `n` variables with affine linear
forms at depth `0`, weighted sums (`sum`), and products (`prod`). -/
inductive BoundedDepthCircuit (F : Type) (n : Nat) : Type
  | lin (c₀ : F) (coeff : Fin n → F) : BoundedDepthCircuit F n
  | sum (terms : List (F × BoundedDepthCircuit F n)) : BoundedDepthCircuit F n
  | prod (factors : List (BoundedDepthCircuit F n)) : BoundedDepthCircuit F n

namespace BoundedDepthCircuit

private theorem list_map_attach_fst_eq {α β : Type} (l : List α) (g : α → β) :
    (l.attach.map fun p => g p.1) = l.map g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, ih]

private theorem totalDegree_C_mul_le_local {R : Type} [CommSemiring R] {σ : Type}
    (c : R) (p : MvPolynomial σ R) :
    (MvPolynomial.C c * p).totalDegree ≤ p.totalDegree := by
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  rw [MvPolynomial.totalDegree_C, zero_add]

/-- Syntactic alternating depth (`lin` has depth `0`; `sum` and `prod` add `1`). -/
def depth {F : Type} {n : Nat} : BoundedDepthCircuit F n → Nat
  | .lin _ _ => 0
  | .sum ts => 1 + (ts.attach.map fun p => p.1.2.depth).foldr max 0
  | .prod fs => 1 + (fs.attach.map fun f => f.1.depth).foldr max 0
termination_by c => sizeOf c
decreasing_by
  · have hmem := List.sizeOf_lt_of_mem p.2
    have hlt : sizeOf p.1.2 < sizeOf p.1 := by
      rcases p.1 with ⟨a, c⟩
      change sizeOf c < 1 + sizeOf a + sizeOf c
      omega
    have hsum : sizeOf (BoundedDepthCircuit.sum ts) = 1 + sizeOf ts := by
      simp only [BoundedDepthCircuit.sum.sizeOf_spec]
    omega
  · have hmem := List.sizeOf_lt_of_mem f.2
    have hprod : sizeOf (BoundedDepthCircuit.prod fs) = 1 + sizeOf fs := by
      simp only [BoundedDepthCircuit.prod.sizeOf_spec]
    omega

/-- `depth` equation for an affine linear leaf. -/
@[simp] theorem depth_lin {F : Type} {n : Nat} (c₀ : F) (coeff : Fin n → F) :
    (BoundedDepthCircuit.lin c₀ coeff).depth = 0 := by
  rw [depth]

/-- `depth` equation for a weighted sum gate. -/
@[simp] theorem depth_sum {F : Type} {n : Nat} (ts : List (F × BoundedDepthCircuit F n)) :
    (BoundedDepthCircuit.sum ts).depth = 1 + (ts.map fun p => p.2.depth).foldr max 0 := by
  rw [depth, list_map_attach_fst_eq ts (fun p => p.2.depth)]

/-- `depth` equation for a product gate. -/
@[simp] theorem depth_prod {F : Type} {n : Nat} (fs : List (BoundedDepthCircuit F n)) :
    (BoundedDepthCircuit.prod fs).depth = 1 + (fs.map depth).foldr max 0 := by
  rw [depth, list_map_attach_fst_eq fs depth]

/-- Syntactic circuit size (number of gates/nodes). -/
def size {F : Type} {n : Nat} : BoundedDepthCircuit F n → Nat
  | .lin _ _ => 1
  | .sum ts => 1 + (ts.attach.map fun p => p.1.2.size).sum
  | .prod fs => 1 + (fs.attach.map fun f => f.1.size).sum
termination_by c => sizeOf c
decreasing_by
  · have hmem := List.sizeOf_lt_of_mem p.2
    have hlt : sizeOf p.1.2 < sizeOf p.1 := by
      rcases p.1 with ⟨a, c⟩
      change sizeOf c < 1 + sizeOf a + sizeOf c
      omega
    have hsum : sizeOf (BoundedDepthCircuit.sum ts) = 1 + sizeOf ts := by
      simp only [BoundedDepthCircuit.sum.sizeOf_spec]
    omega
  · have hmem := List.sizeOf_lt_of_mem f.2
    have hprod : sizeOf (BoundedDepthCircuit.prod fs) = 1 + sizeOf fs := by
      simp only [BoundedDepthCircuit.prod.sizeOf_spec]
    omega

/-- `size` equation for an affine linear leaf. -/
@[simp] theorem size_lin {F : Type} {n : Nat} (c₀ : F) (coeff : Fin n → F) :
    (BoundedDepthCircuit.lin c₀ coeff).size = 1 := by
  rw [size]

/-- `size` equation for a weighted sum gate. -/
@[simp] theorem size_sum {F : Type} {n : Nat} (ts : List (F × BoundedDepthCircuit F n)) :
    (BoundedDepthCircuit.sum ts).size = 1 + (ts.map fun p => p.2.size).sum := by
  rw [size, list_map_attach_fst_eq ts (fun p => p.2.size)]

/-- `size` equation for a product gate. -/
@[simp] theorem size_prod {F : Type} {n : Nat} (fs : List (BoundedDepthCircuit F n)) :
    (BoundedDepthCircuit.prod fs).size = 1 + (fs.map size).sum := by
  rw [size, list_map_attach_fst_eq fs size]

/-- Every `BoundedDepthCircuit` has `size ≥ 1`. -/
theorem one_le_size {F : Type} {n : Nat} (C : BoundedDepthCircuit F n) : 1 ≤ C.size := by
  cases C <;> simp

/-- Syntactic formal degree upper bound. -/
def formalDegree {F : Type} {n : Nat} : BoundedDepthCircuit F n → Nat
  | .lin _ _ => 1
  | .sum ts => (ts.attach.map fun p => p.1.2.formalDegree).foldr max 0
  | .prod fs => (fs.attach.map fun f => f.1.formalDegree).sum
termination_by c => sizeOf c
decreasing_by
  · have hmem := List.sizeOf_lt_of_mem p.2
    have hlt : sizeOf p.1.2 < sizeOf p.1 := by
      rcases p.1 with ⟨a, c⟩
      change sizeOf c < 1 + sizeOf a + sizeOf c
      omega
    have hsum : sizeOf (BoundedDepthCircuit.sum ts) = 1 + sizeOf ts := by
      simp only [BoundedDepthCircuit.sum.sizeOf_spec]
    omega
  · have hmem := List.sizeOf_lt_of_mem f.2
    have hprod : sizeOf (BoundedDepthCircuit.prod fs) = 1 + sizeOf fs := by
      simp only [BoundedDepthCircuit.prod.sizeOf_spec]
    omega

/-- `formalDegree` equation for an affine linear leaf. -/
@[simp] theorem formalDegree_lin {F : Type} {n : Nat} (c₀ : F) (coeff : Fin n → F) :
    (BoundedDepthCircuit.lin c₀ coeff).formalDegree = 1 := by
  rw [formalDegree]

/-- `formalDegree` equation for a weighted sum gate. -/
@[simp] theorem formalDegree_sum {F : Type} {n : Nat}
    (ts : List (F × BoundedDepthCircuit F n)) :
    (BoundedDepthCircuit.sum ts).formalDegree =
      (ts.map fun p => p.2.formalDegree).foldr max 0 := by
  rw [formalDegree, list_map_attach_fst_eq ts (fun p => p.2.formalDegree)]

/-- `formalDegree` equation for a product gate. -/
@[simp] theorem formalDegree_prod {F : Type} {n : Nat} (fs : List (BoundedDepthCircuit F n)) :
    (BoundedDepthCircuit.prod fs).formalDegree = (fs.map formalDegree).sum := by
  rw [formalDegree, list_map_attach_fst_eq fs formalDegree]

/-- Formal multivariate polynomial computed by a `BoundedDepthCircuit`. -/
noncomputable def toMvPoly {F : Type} [CommSemiring F] {n : Nat} :
    BoundedDepthCircuit F n → MvPolynomial (Fin n) F
  | .lin c₀ coeff => MvPolynomial.C c₀ + ∑ i : Fin n, MvPolynomial.C (coeff i) * MvPolynomial.X i
  | .sum ts => (ts.attach.map fun p => MvPolynomial.C p.1.1 * p.1.2.toMvPoly).sum
  | .prod fs => (fs.attach.map fun f => f.1.toMvPoly).prod
termination_by c => sizeOf c
decreasing_by
  · have hmem := List.sizeOf_lt_of_mem p.2
    have hlt : sizeOf p.1.2 < sizeOf p.1 := by
      rcases p.1 with ⟨a, c⟩
      change sizeOf c < 1 + sizeOf a + sizeOf c
      omega
    have hsum : sizeOf (BoundedDepthCircuit.sum ts) = 1 + sizeOf ts := by
      simp only [BoundedDepthCircuit.sum.sizeOf_spec]
    omega
  · have hmem := List.sizeOf_lt_of_mem f.2
    have hprod : sizeOf (BoundedDepthCircuit.prod fs) = 1 + sizeOf fs := by
      simp only [BoundedDepthCircuit.prod.sizeOf_spec]
    omega

/-- `toMvPoly` equation for an affine linear leaf. -/
@[simp] theorem toMvPoly_lin {F : Type} [CommSemiring F] {n : Nat}
    (c₀ : F) (coeff : Fin n → F) :
    (BoundedDepthCircuit.lin c₀ coeff).toMvPoly =
      MvPolynomial.C c₀ + ∑ i : Fin n, MvPolynomial.C (coeff i) * MvPolynomial.X i := by
  rw [toMvPoly]

/-- `toMvPoly` equation for a weighted sum gate. -/
@[simp] theorem toMvPoly_sum {F : Type} [CommSemiring F] {n : Nat}
    (ts : List (F × BoundedDepthCircuit F n)) :
    (BoundedDepthCircuit.sum ts).toMvPoly =
      (ts.map fun p => MvPolynomial.C p.1 * p.2.toMvPoly).sum := by
  rw [toMvPoly, list_map_attach_fst_eq ts (fun p => MvPolynomial.C p.1 * p.2.toMvPoly)]

/-- `toMvPoly` equation for a product gate. -/
@[simp] theorem toMvPoly_prod {F : Type} [CommSemiring F] {n : Nat}
    (fs : List (BoundedDepthCircuit F n)) :
    (BoundedDepthCircuit.prod fs).toMvPoly = (fs.map toMvPoly).prod := by
  rw [toMvPoly, list_map_attach_fst_eq fs toMvPoly]

/-- Concrete evaluation of a `BoundedDepthCircuit` at `x : Fin n → F`. -/
def eval {F : Type} [CommSemiring F] {n : Nat} (x : Fin n → F) :
    BoundedDepthCircuit F n → F
  | .lin c₀ coeff => c₀ + ∑ i : Fin n, coeff i * x i
  | .sum ts => (ts.attach.map fun p => p.1.1 * eval x p.1.2).sum
  | .prod fs => (fs.attach.map fun f => eval x f.1).prod
termination_by c => sizeOf c
decreasing_by
  · have hmem := List.sizeOf_lt_of_mem p.2
    have hlt : sizeOf p.1.2 < sizeOf p.1 := by
      rcases p.1 with ⟨a, c⟩
      change sizeOf c < 1 + sizeOf a + sizeOf c
      omega
    have hsum : sizeOf (BoundedDepthCircuit.sum ts) = 1 + sizeOf ts := by
      simp only [BoundedDepthCircuit.sum.sizeOf_spec]
    omega
  · have hmem := List.sizeOf_lt_of_mem f.2
    have hprod : sizeOf (BoundedDepthCircuit.prod fs) = 1 + sizeOf fs := by
      simp only [BoundedDepthCircuit.prod.sizeOf_spec]
    omega

/-- `eval` equation for an affine linear leaf. -/
@[simp] theorem eval_lin {F : Type} [CommSemiring F] {n : Nat} (x : Fin n → F)
    (c₀ : F) (coeff : Fin n → F) :
    (BoundedDepthCircuit.lin c₀ coeff).eval x = c₀ + ∑ i : Fin n, coeff i * x i := by
  rw [eval]

/-- `eval` equation for a weighted sum gate. -/
@[simp] theorem eval_sum {F : Type} [CommSemiring F] {n : Nat} (x : Fin n → F)
    (ts : List (F × BoundedDepthCircuit F n)) :
    (BoundedDepthCircuit.sum ts).eval x = (ts.map fun p => p.1 * eval x p.2).sum := by
  rw [eval, list_map_attach_fst_eq ts (fun p => p.1 * eval x p.2)]

/-- `eval` equation for a product gate. -/
@[simp] theorem eval_prod {F : Type} [CommSemiring F] {n : Nat} (x : Fin n → F)
    (fs : List (BoundedDepthCircuit F n)) :
    (BoundedDepthCircuit.prod fs).eval x = (fs.map (eval x)).prod := by
  rw [eval, list_map_attach_fst_eq fs (eval x)]

/-- Custom structural recursion principle for `BoundedDepthCircuit` exposing induction hypotheses
over all child subcircuits in `sum` and `prod`. -/
@[elab_as_elim]
theorem rec_on {F : Type} {n : Nat} {P : BoundedDepthCircuit F n → Prop}
    (h_lin : ∀ c₀ coeff, P (.lin c₀ coeff))
    (h_sum : ∀ ts, (∀ p ∈ ts, P p.2) → P (.sum ts))
    (h_prod : ∀ fs, (∀ f ∈ fs, P f) → P (.prod fs)) :
    ∀ C : BoundedDepthCircuit F n, P C := by
  intro C
  suffices h : ∀ s : Nat, ∀ C : BoundedDepthCircuit F n, sizeOf C ≤ s → P C from
    h (sizeOf C) C le_rfl
  intro s
  induction s with
  | zero =>
    intro C hle
    cases C with
    | lin => simp only [BoundedDepthCircuit.lin.sizeOf_spec] at hle; omega
    | sum => simp only [BoundedDepthCircuit.sum.sizeOf_spec] at hle; omega
    | prod => simp only [BoundedDepthCircuit.prod.sizeOf_spec] at hle; omega
  | succ s ih =>
    intro C hle
    cases C with
    | lin c₀ coeff => exact h_lin c₀ coeff
    | sum ts =>
      refine h_sum ts fun p hp => ih p.2 ?_
      have hmem := List.sizeOf_lt_of_mem hp
      have hlt : sizeOf p.2 < sizeOf p := by
        rcases p with ⟨a, c⟩
        change sizeOf c < 1 + sizeOf a + sizeOf c
        omega
      have hsum : sizeOf (BoundedDepthCircuit.sum ts) = 1 + sizeOf ts := by
        simp only [BoundedDepthCircuit.sum.sizeOf_spec]
      omega
    | prod fs =>
      refine h_prod fs fun f hf => ih f ?_
      have hmem := List.sizeOf_lt_of_mem hf
      have hprod : sizeOf (BoundedDepthCircuit.prod fs) = 1 + sizeOf fs := by
        simp only [BoundedDepthCircuit.prod.sizeOf_spec]
      omega

/-- `eval` agrees with `MvPolynomial.eval` of `toMvPoly`. -/
theorem eval_eq_eval_toMvPoly {F : Type} [CommSemiring F] {n : Nat} (x : Fin n → F)
    (C : BoundedDepthCircuit F n) :
    C.eval x = MvPolynomial.eval x C.toMvPoly := by
  induction C using BoundedDepthCircuit.rec_on with
  | h_lin c₀ coeff =>
    simp [map_add, map_sum, map_mul]
  | h_sum ts ih =>
    simp only [eval_sum, toMvPoly_sum]
    induction ts with
    | nil => simp
    | cons t ts' ih_list =>
      simp only [List.map_cons, List.sum_cons, map_add, map_mul, MvPolynomial.eval_C]
      rw [ih t (by simp), ih_list (fun u hu => ih u (List.mem_cons_of_mem t hu))]
  | h_prod fs ih =>
    simp only [eval_prod, toMvPoly_prod]
    induction fs with
    | nil => simp
    | cons f fs' ih_list =>
      simp only [List.map_cons, List.prod_cons, map_mul]
      rw [ih f (by simp), ih_list (fun u hu => ih u (List.mem_cons_of_mem f hu))]

/-- `C.toMvPoly.totalDegree ≤ C.formalDegree`. -/
theorem totalDegree_toMvPoly_le {F : Type} [CommSemiring F] {n : Nat}
    (C : BoundedDepthCircuit F n) :
    C.toMvPoly.totalDegree ≤ C.formalDegree := by
  induction C using BoundedDepthCircuit.rec_on with
  | h_lin c₀ coeff =>
    simp only [toMvPoly_lin, formalDegree_lin]
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · simp
    · refine le_trans (MvPolynomial.totalDegree_finsetSum Finset.univ _) ?_
      refine Finset.sup_le fun i _ => ?_
      refine le_trans (totalDegree_C_mul_le_local _ _) ?_
      rw [MvPolynomial.X]
      exact le_trans (MvPolynomial.totalDegree_monomial_le _ _) (by simp)
  | h_sum ts ih =>
    simp only [toMvPoly_sum, formalDegree_sum]
    induction ts with
    | nil => simp
    | cons t ts' ih_list =>
      simp only [List.map_cons, List.sum_cons, List.foldr_cons]
      refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
      · exact le_trans (totalDegree_C_mul_le_local _ _)
          (le_trans (ih t (by simp)) (le_max_left _ _))
      · exact le_trans (ih_list (fun u hu => ih u (List.mem_cons_of_mem t hu))) (le_max_right _ _)
  | h_prod fs ih =>
    simp only [toMvPoly_prod, formalDegree_prod]
    induction fs with
    | nil => simp
    | cons f fs' ih_list =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      exact le_trans (MvPolynomial.totalDegree_mul _ _)
        (Nat.add_le_add (ih f (by simp)) (ih_list (fun u hu => ih u (List.mem_cons_of_mem f hu))))

/-- Depth- and size-preserving affine substitution `X 0 ↦ yConst` and
`X (i.succ) ↦ aShift i + tScalar * X i` on a `BoundedDepthCircuit F (n + 1)`. -/
def substLin {F : Type} [CommSemiring F] {n : Nat}
    (tScalar : F) (aShift : Fin n → F) (yConst : F) :
    BoundedDepthCircuit F (n + 1) → BoundedDepthCircuit F n
  | .lin c₀ coeff =>
    .lin (c₀ + coeff 0 * yConst + ∑ i : Fin n, coeff i.succ * aShift i)
      (fun i => coeff i.succ * tScalar)
  | .sum ts => .sum (ts.attach.map fun p => (p.1.1, substLin tScalar aShift yConst p.1.2))
  | .prod fs => .prod (fs.attach.map fun f => substLin tScalar aShift yConst f.1)
termination_by c => sizeOf c
decreasing_by
  · have hmem := List.sizeOf_lt_of_mem p.2
    have hlt : sizeOf p.1.2 < sizeOf p.1 := by
      rcases p.1 with ⟨a, c⟩
      change sizeOf c < 1 + sizeOf a + sizeOf c
      omega
    have hsum : sizeOf (BoundedDepthCircuit.sum ts) = 1 + sizeOf ts := by
      simp only [BoundedDepthCircuit.sum.sizeOf_spec]
    omega
  · have hmem := List.sizeOf_lt_of_mem f.2
    have hprod : sizeOf (BoundedDepthCircuit.prod fs) = 1 + sizeOf fs := by
      simp only [BoundedDepthCircuit.prod.sizeOf_spec]
    omega

/-- `substLin` equation for an affine linear leaf. -/
@[simp] theorem substLin_lin {F : Type} [CommSemiring F] {n : Nat}
    (tScalar : F) (aShift : Fin n → F) (yConst : F)
    (c₀ : F) (coeff : Fin (n + 1) → F) :
    (BoundedDepthCircuit.lin c₀ coeff).substLin tScalar aShift yConst =
      BoundedDepthCircuit.lin
        (c₀ + coeff 0 * yConst + ∑ i : Fin n, coeff i.succ * aShift i)
        (fun i => coeff i.succ * tScalar) := by
  rw [substLin]

/-- `substLin` equation for a weighted sum gate. -/
@[simp] theorem substLin_sum {F : Type} [CommSemiring F] {n : Nat}
    (tScalar : F) (aShift : Fin n → F) (yConst : F)
    (ts : List (F × BoundedDepthCircuit F (n + 1))) :
    (BoundedDepthCircuit.sum ts).substLin tScalar aShift yConst =
      BoundedDepthCircuit.sum (ts.map fun p => (p.1, p.2.substLin tScalar aShift yConst)) := by
  rw [substLin, list_map_attach_fst_eq ts (fun p => (p.1, p.2.substLin tScalar aShift yConst))]

/-- `substLin` equation for a product gate. -/
@[simp] theorem substLin_prod {F : Type} [CommSemiring F] {n : Nat}
    (tScalar : F) (aShift : Fin n → F) (yConst : F)
    (fs : List (BoundedDepthCircuit F (n + 1))) :
    (BoundedDepthCircuit.prod fs).substLin tScalar aShift yConst =
      BoundedDepthCircuit.prod (fs.map (substLin tScalar aShift yConst)) := by
  rw [substLin, list_map_attach_fst_eq fs (substLin tScalar aShift yConst)]

/-- `substLin` preserves `depth` identically. -/
theorem substLin_depth {F : Type} [CommSemiring F] {n : Nat}
    (tScalar : F) (aShift : Fin n → F) (yConst : F) (C : BoundedDepthCircuit F (n + 1)) :
    (C.substLin tScalar aShift yConst).depth = C.depth := by
  induction C using BoundedDepthCircuit.rec_on with
  | h_lin c₀ coeff => simp
  | h_sum ts ih =>
    simp only [substLin_sum, depth_sum, List.map_map]
    congr 1
    induction ts with
    | nil => rfl
    | cons t ts' ih_list =>
      simp only [List.map_cons, List.foldr_cons, Function.comp_apply]
      rw [ih t (by simp), ih_list (fun u hu => ih u (List.mem_cons_of_mem t hu))]
  | h_prod fs ih =>
    simp only [substLin_prod, depth_prod, List.map_map]
    congr 1
    induction fs with
    | nil => rfl
    | cons f fs' ih_list =>
      simp only [List.map_cons, List.foldr_cons, Function.comp_apply]
      rw [ih f (by simp), ih_list (fun u hu => ih u (List.mem_cons_of_mem f hu))]

/-- `substLin` preserves `size` identically. -/
theorem substLin_size {F : Type} [CommSemiring F] {n : Nat}
    (tScalar : F) (aShift : Fin n → F) (yConst : F) (C : BoundedDepthCircuit F (n + 1)) :
    (C.substLin tScalar aShift yConst).size = C.size := by
  induction C using BoundedDepthCircuit.rec_on with
  | h_lin c₀ coeff => simp
  | h_sum ts ih =>
    simp only [substLin_sum, size_sum, List.map_map]
    congr 1
    induction ts with
    | nil => rfl
    | cons t ts' ih_list =>
      simp only [List.map_cons, List.sum_cons, Function.comp_apply]
      rw [ih t (by simp), ih_list (fun u hu => ih u (List.mem_cons_of_mem t hu))]
  | h_prod fs ih =>
    simp only [substLin_prod, size_prod, List.map_map]
    congr 1
    induction fs with
    | nil => rfl
    | cons f fs' ih_list =>
      simp only [List.map_cons, List.sum_cons, Function.comp_apply]
      rw [ih f (by simp), ih_list (fun u hu => ih u (List.mem_cons_of_mem f hu))]

/-- `substLin` computes the affine-shifted polynomial
`MvPolynomial.eval₂ MvPolynomial.C (Fin.cases (MvPolynomial.C yConst) ...) C.toMvPoly`. -/
theorem substLin_toMvPoly {F : Type} [CommSemiring F] {n : Nat}
    (tScalar : F) (aShift : Fin n → F) (yConst : F) (C : BoundedDepthCircuit F (n + 1)) :
    (C.substLin tScalar aShift yConst).toMvPoly =
      MvPolynomial.eval₂ MvPolynomial.C
        (Fin.cases (MvPolynomial.C yConst)
          (fun i => MvPolynomial.C (aShift i) + MvPolynomial.C tScalar * MvPolynomial.X i))
        C.toMvPoly := by
  let φ : MvPolynomial (Fin (n + 1)) F →+* MvPolynomial (Fin n) F :=
    MvPolynomial.eval₂Hom MvPolynomial.C
      (Fin.cases (MvPolynomial.C yConst)
        (fun i => MvPolynomial.C (aShift i) + MvPolynomial.C tScalar * MvPolynomial.X i))
  change (C.substLin tScalar aShift yConst).toMvPoly = φ C.toMvPoly
  induction C using BoundedDepthCircuit.rec_on with
  | h_lin c₀ coeff =>
    simp only [substLin_lin, toMvPoly_lin, map_add, map_sum, map_mul,
      φ, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X]
    rw [Fin.sum_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ, mul_add, Finset.sum_add_distrib]
    have hcomm : (∑ x : Fin n, MvPolynomial.C (coeff x.succ) * MvPolynomial.C tScalar * MvPolynomial.X x) =
        ∑ x : Fin n, MvPolynomial.C tScalar * MvPolynomial.C (coeff x.succ) * MvPolynomial.X x :=
      Finset.sum_congr rfl fun x _ => by ring
    rw [hcomm]
    ring
  | h_sum ts ih =>
    simp only [substLin_sum, toMvPoly_sum]
    induction ts with
    | nil => simp [map_zero]
    | cons t ts' ih_list =>
      simp only [List.map_cons, List.sum_cons, map_add, map_mul]
      have hc : φ (MvPolynomial.C t.1) = MvPolynomial.C t.1 := by
        dsimp only [φ]
        rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
      rw [hc, ih t (by simp), ih_list (fun u hu => ih u (List.mem_cons_of_mem t hu))]
  | h_prod fs ih =>
    simp only [substLin_prod, toMvPoly_prod]
    induction fs with
    | nil => simp [map_one]
    | cons f fs' ih_list =>
      simp only [List.map_cons, List.prod_cons, map_mul]
      rw [ih f (by simp), ih_list (fun u hu => ih u (List.mem_cons_of_mem f hu))]

/-- Depth bound for `sum ts` when every child has depth `≤ d`. -/
theorem sum_depth_le {F : Type} {n : Nat} (ts : List (F × BoundedDepthCircuit F n)) (d : Nat)
    (hd : ∀ p ∈ ts, p.2.depth ≤ d) :
    (BoundedDepthCircuit.sum ts).depth ≤ d + 1 := by
  simp only [depth_sum]
  have hfold : (ts.map fun p => p.2.depth).foldr max 0 ≤ d := by
    induction ts with
    | nil => simp
    | cons t ts' ih =>
      simp only [List.map_cons, List.foldr_cons]
      exact max_le (hd t List.mem_cons_self) (ih fun u hu => hd u (List.mem_cons_of_mem t hu))
  omega

/-- Depth bound for `prod fs` when every child has depth `≤ d`. -/
theorem prod_depth_le {F : Type} {n : Nat} (fs : List (BoundedDepthCircuit F n)) (d : Nat)
    (hd : ∀ f ∈ fs, f.depth ≤ d) :
    (BoundedDepthCircuit.prod fs).depth ≤ d + 1 := by
  simp only [depth_prod]
  have hfold : (fs.map BoundedDepthCircuit.depth).foldr max 0 ≤ d := by
    induction fs with
    | nil => simp
    | cons f fs' ih =>
      simp only [List.map_cons, List.foldr_cons]
      exact max_le (hd f List.mem_cons_self) (ih fun u hu => hd u (List.mem_cons_of_mem f hu))
  omega

/-- Size bound for `sum ts` when `ts.length ≤ L` and every child has `size ≤ S`. -/
theorem sum_size_le {F : Type} {n : Nat} (ts : List (F × BoundedDepthCircuit F n)) (L S : Nat)
    (hL : ts.length ≤ L) (hS : ∀ p ∈ ts, p.2.size ≤ S) :
    (BoundedDepthCircuit.sum ts).size ≤ 1 + L * S := by
  simp only [size_sum]
  have hsum_gen : ∀ l : List (F × BoundedDepthCircuit F n),
      (∀ p ∈ l, p.2.size ≤ S) → (l.map fun p => p.2.size).sum ≤ l.length * S := by
    intro l hl
    induction l with
    | nil => simp
    | cons t ts' ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have h1 := hl t List.mem_cons_self
      have h2 := ih (fun u hu => hl u (List.mem_cons_of_mem t hu))
      omega
  have hsum := hsum_gen ts hS
  have hmul : ts.length * S ≤ L * S := Nat.mul_le_mul_right S hL
  omega

/-- Size bound for `prod fs` when `fs.length ≤ L` and every child has `size ≤ S`. -/
theorem prod_size_le {F : Type} {n : Nat} (fs : List (BoundedDepthCircuit F n)) (L S : Nat)
    (hL : fs.length ≤ L) (hS : ∀ f ∈ fs, f.size ≤ S) :
    (BoundedDepthCircuit.prod fs).size ≤ 1 + L * S := by
  simp only [size_prod]
  have hsum_gen : ∀ l : List (BoundedDepthCircuit F n),
      (∀ f ∈ l, f.size ≤ S) → (l.map BoundedDepthCircuit.size).sum ≤ l.length * S := by
    intro l hl
    induction l with
    | nil => simp
    | cons f fs' ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have h1 := hl f List.mem_cons_self
      have h2 := ih (fun u hu => hl u (List.mem_cons_of_mem f hu))
      omega
  have hsum := hsum_gen fs hS
  have hmul : fs.length * S ≤ L * S := Nat.mul_le_mul_right S hL
  omega

end BoundedDepthCircuit

end BoundedDepthCircuits

/-! ## Section 2: `DSY '09` Bounded-Depth Root Closure & `char = 2` Counterexample -/

section DSYBoundedDepthRootClosure

private theorem iterate_deriv_pow_mul {R : Type} [CommRing R] (f : R) :
    ∀ (k j : Nat) (U : Polynomial R), j ≤ k →
      ∃ Q : Polynomial R,
        Polynomial.derivative^[j] ((Polynomial.X - Polynomial.C f) ^ k * U) =
          (Polynomial.X - Polynomial.C f) ^ (k - j) *
            ((Nat.descFactorial k j : R) • U + (Polynomial.X - Polynomial.C f) * Q)
  | _, 0, _, _ => ⟨0, by simp⟩
  | 0, _ + 1, _, hj => absurd hj (by omega)
  | k + 1, j + 1, U, hj => by
    obtain ⟨Q, hQ⟩ := iterate_deriv_pow_mul f (k + 1) j U (by omega)
    rw [Function.iterate_succ_apply', hQ]
    set Xf := Polynomial.X - Polynomial.C f
    set m := k + 1 - j
    have hm_eq : m = (k - j) + 1 := by omega
    have hderiv_Xf : Polynomial.derivative Xf = 1 := by simp [Xf]
    have hderiv_pow : Polynomial.derivative (Xf ^ m) = (m : Polynomial R) * Xf ^ (k - j) := by
      rw [hm_eq, Polynomial.derivative_pow, hderiv_Xf, mul_one, Nat.add_sub_cancel]
      simp [Xf]
    rw [Polynomial.derivative_mul, hderiv_pow]
    have hm_split : Xf ^ m = Xf ^ (k - j) * Xf := by rw [hm_eq, pow_succ]
    let Q' := Polynomial.derivative ((Nat.descFactorial (k + 1) j : R) • U + Xf * Q) +
      (m : Polynomial R) * Q
    refine ⟨Q', ?_⟩
    have hdesc : (Nat.descFactorial (k + 1) (j + 1) : R) =
        (m : R) * (Nat.descFactorial (k + 1) j : R) := by
      have hnat : Nat.descFactorial (k + 1) (j + 1) = m * Nat.descFactorial (k + 1) j := by
        rw [Nat.descFactorial_succ, Nat.mul_comm]
      simpa [Nat.cast_mul] using congrArg (Nat.cast : Nat → R) hnat
    have hk_sub : k + 1 - (j + 1) = k - j := by omega
    rw [hk_sub, hm_split]
    simp only [Q', hdesc, Algebra.smul_def, Polynomial.algebraMap_eq, ← Polynomial.C_eq_natCast,
      Polynomial.C_mul]
    ring

private theorem prime_dvd_factorial_le_local {p : Nat} (hp : Nat.Prime p) :
    ∀ k : Nat, p ∣ k.factorial → p ≤ k
  | 0, hdvd => by
    have hle := Nat.le_of_dvd (by decide : 0 < Nat.factorial 0) hdvd
    have h0 : Nat.factorial 0 = 1 := rfl
    have h2 := hp.two_le
    omega
  | k + 1, hdvd => by
    rw [Nat.factorial_succ] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact Nat.le_of_dvd (Nat.succ_pos k) h1
    · exact le_trans (prime_dvd_factorial_le_local hp k h2) (Nat.le_succ k)

/-- **Characteristic-Guarded Separability Reduction (`dsy_separable_derivative_exists`):**
Over any field `F` with `ringChar F = 0 ∨ r < ringChar F`, if a nonzero polynomial
`P_Y : (MvPolynomial (Fin n) F)[Y]` of `Y`-degree `≤ r` vanishes at `f : MvPolynomial (Fin n) F`,
then `k := P_Y.rootMultiplicity f` satisfies `1 ≤ k ≤ r`, and `Q_Y := derivative^[k - 1] P_Y`
satisfies `Q_Y.eval f = 0`, `(Polynomial.derivative Q_Y).eval f ≠ 0`, and `Q_Y.natDegree ≤ r`. -/
theorem dsy_separable_derivative_exists {F : Type} [Field F] {n r : Nat}
    (hchar : ringChar F = 0 ∨ r < ringChar F)
    {P_Y : Polynomial (MvPolynomial (Fin n) F)} (hP_ne : P_Y ≠ 0) (hP_deg : P_Y.natDegree ≤ r)
    {f : MvPolynomial (Fin n) F} (hroot : P_Y.eval f = 0) :
    ∃ k : Nat, 1 ≤ k ∧ k ≤ r ∧
      let Q_Y := Polynomial.derivative^[k - 1] P_Y
      Q_Y.eval f = 0 ∧ (Polynomial.derivative Q_Y).eval f ≠ 0 ∧ Q_Y.natDegree ≤ r := by
  let k := P_Y.rootMultiplicity f
  have hk_pos : 1 ≤ k := (Polynomial.rootMultiplicity_pos hP_ne).mpr (Polynomial.IsRoot.def.mpr hroot)
  have hk_le_deg : k ≤ P_Y.natDegree := by
    have hd := Polynomial.natDegree_le_of_dvd (Polynomial.pow_rootMultiplicity_dvd P_Y f) hP_ne
    simpa [((Polynomial.monic_X_sub_C f).pow k).natDegree_pow] using hd
  have hk_le : k ≤ r := le_trans hk_le_deg hP_deg
  have hdvd : (Polynomial.X - Polynomial.C f) ^ k ∣ P_Y := Polynomial.pow_rootMultiplicity_dvd P_Y f
  rcases hdvd with ⟨U, hPU⟩
  have hU_ne_root : U.eval f ≠ 0 := by
    intro hU0
    have hdvd_U : Polynomial.X - Polynomial.C f ∣ U :=
      Polynomial.dvd_iff_isRoot.mpr (Polynomial.IsRoot.def.mpr hU0)
    have hdvd_succ : (Polynomial.X - Polynomial.C f) ^ (k + 1) ∣ P_Y := by
      rcases hdvd_U with ⟨V, rfl⟩
      refine ⟨V, ?_⟩
      rw [hPU, pow_succ]
      ring
    exact (Polynomial.pow_rootMultiplicity_not_dvd hP_ne f) hdvd_succ
  obtain ⟨R, hQ_eq⟩ := iterate_deriv_pow_mul f k (k - 1) U (by omega)
  rw [← hPU] at hQ_eq
  have hsub : k - (k - 1) = 1 := by omega
  rw [hsub, pow_one] at hQ_eq
  let Q_Y := Polynomial.derivative^[k - 1] P_Y
  have hQ_eval : Q_Y.eval f = 0 := by
    change (Polynomial.derivative^[k - 1] P_Y).eval f = 0
    rw [hQ_eq]
    simp
  have hdesc_eq : Nat.descFactorial k (k - 1) = k.factorial := by
    rw [Nat.descFactorial_eq_div (by omega : k - 1 ≤ k), hsub, Nat.factorial_one, Nat.div_one]
  have hk_fac_ne : ((k.factorial : F)) ≠ 0 := by
    intro h0
    have hdvd_char : ringChar F ∣ k.factorial :=
      (CharP.cast_eq_zero_iff F (ringChar F) k.factorial).mp (by simpa using h0)
    rcases hchar with hc0 | hcr
    · rw [hc0, zero_dvd_iff] at hdvd_char
      exact Nat.factorial_ne_zero k hdvd_char
    · have hp : Nat.Prime (ringChar F) :=
        (CharP.char_is_prime_or_zero F (ringChar F)).resolve_right (by omega)
      have hle : ringChar F ≤ k := prime_dvd_factorial_le_local hp k hdvd_char
      omega
  have hQ_deriv : (Polynomial.derivative Q_Y).eval f ≠ 0 := by
    change (Polynomial.derivative (Polynomial.derivative^[k - 1] P_Y)).eval f ≠ 0
    rw [hQ_eq, Polynomial.derivative_mul]
    have h1 : Polynomial.derivative (Polynomial.X - Polynomial.C f) = 1 := by simp
    rw [h1, one_mul]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_self, zero_mul, add_zero, Polynomial.eval_smul, nsmul_eq_mul,
      hdesc_eq]
    have hcast : ((k.factorial : MvPolynomial (Fin n) F)) = MvPolynomial.C (k.factorial : F) := by
      simp
    rw [hcast]
    intro h0
    have hmul_zero : (MvPolynomial.C (k.factorial : F) * U.eval f) = 0 := by
      simpa using h0
    rcases mul_eq_zero.mp hmul_zero with hC0 | hU0
    · apply hk_fac_ne
      exact MvPolynomial.C_injective (Fin n) F (by simpa using hC0)
    · exact hU_ne_root hU0
  have hQ_deg : Q_Y.natDegree ≤ r := by
    have hle : ∀ j : Nat, (Polynomial.derivative^[j] P_Y).natDegree ≤ P_Y.natDegree := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        exact le_trans (Polynomial.natDegree_derivative_le (p := Polynomial.derivative^[j] P_Y))
          (le_trans (Nat.sub_le _ 1) ih)
    exact le_trans (hle (k - 1)) hP_deg
  exact ⟨k, hk_pos, hk_le, hQ_eval, hQ_deriv, hQ_deg⟩

private theorem support_X_eq_single_aux {R : Type} [CommSemiring R] {σ : Type}
    {i : σ} {m : σ →₀ Nat} (hm : m ∈ (MvPolynomial.X i : MvPolynomial σ R).support) :
    m = Finsupp.single i 1 := by
  classical
  have hc := MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_X] at hc
  split_ifs at hc with h
  · exact h.symm
  · exact absurd rfl hc

private def wt1 {r : Nat} (e : Fin (r + 1) →₀ Nat) : Nat :=
  if hr : 1 ≤ r then e ⟨1, by omega⟩ else 0

private def wt01 {r : Nat} (e : Fin (r + 1) →₀ Nat) : Nat :=
  e 0 + wt1 e

/-- Truncate a multivariate polynomial in `Fin (r + 1)` variables to monomials satisfying
`e 0 + (if 1 ≤ r then e 1 else 0) ≤ m`. -/
noncomputable def truncWt {F : Type} [CommSemiring F] {r : Nat} (m : Nat)
    (W : MvPolynomial (Fin (r + 1)) F) : MvPolynomial (Fin (r + 1)) F :=
  ∑ e ∈ W.support with wt01 e ≤ m, MvPolynomial.monomial e (W.coeff e)

@[simp] private theorem wt1_add {r : Nat} (a b : Fin (r + 1) →₀ Nat) :
    wt1 (a + b) = wt1 a + wt1 b := by
  unfold wt1; split_ifs <;> simp

@[simp] private theorem wt01_add {r : Nat} (a b : Fin (r + 1) →₀ Nat) :
    wt01 (a + b) = wt01 a + wt01 b := by
  unfold wt01; rw [Finsupp.coe_add, Pi.add_apply, wt1_add]; omega

@[simp] private theorem wt01_zero {r : Nat} : wt01 (0 : Fin (r + 1) →₀ Nat) = 0 := by
  simp [wt01, wt1]

@[simp] private theorem coeff_truncWt {F : Type} [CommSemiring F] {r : Nat} (m : Nat)
    (W : MvPolynomial (Fin (r + 1)) F) (e : Fin (r + 1) →₀ Nat) :
    (truncWt m W).coeff e = if wt01 e ≤ m then W.coeff e else 0 := by
  classical
  unfold truncWt
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hle : wt01 e ≤ m
  · simp only [hle, ↓reduceIte]
    by_cases he : e ∈ W.support
    · rw [Finset.sum_eq_single e]
      · simp
      · intro b _ hne; simp [hne]
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨he, hle⟩) hnot
    · rw [MvPolynomial.notMem_support_iff.mp he]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hne : b ≠ e := fun h => he (h ▸ (Finset.mem_filter.mp hb).1)
      simp [hne]
  · simp only [hle, ↓reduceIte]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hb_le : wt01 b ≤ m := (Finset.mem_filter.mp hb).2
    have hne : b ≠ e := fun h => hle (h ▸ hb_le)
    simp [hne]

private theorem truncWt_sub {F : Type} [CommRing F] {r : Nat} (m : Nat)
    (A B : MvPolynomial (Fin (r + 1)) F) :
    truncWt m (A - B) = truncWt m A - truncWt m B := by
  ext e; simp only [MvPolynomial.coeff_sub, coeff_truncWt]; split_ifs <;> simp

/-- One contraction step `W ↦ truncWt m (X 0 + X 1 * W + ∑_{j ≥ 2} X j * W^j)` generating the
Catalan-tree power series solution to `Y_0 + (-1 + Y_1) * W + ∑_{j ≥ 2} Y_j * W^j = 0`. -/
noncomputable def dsyTreeStep {F : Type} [CommSemiring F] (r m : Nat)
    (W : MvPolynomial (Fin (r + 1)) F) : MvPolynomial (Fin (r + 1)) F :=
  let lin1 := if hr : 1 ≤ r then MvPolynomial.X ⟨1, by omega⟩ * W else 0
  truncWt m (MvPolynomial.X 0 + lin1 +
    ∑ j : Fin (r + 1), if 2 ≤ j.val then MvPolynomial.X j * W ^ j.val else 0)

/-- Truncated Catalan-tree power series `dsyTreePoly F r m` obtained by `m + 1` iterations of
`dsyTreeStep r m` from `0`. -/
noncomputable def dsyTreePoly (F : Type) [CommSemiring F] (r m : Nat) :
    MvPolynomial (Fin (r + 1)) F :=
  (dsyTreeStep r m)^[m + 1] 0

private def WtGe {F : Type} [CommSemiring F] {r : Nat} (t : Nat)
    (P : MvPolynomial (Fin (r + 1)) F) : Prop :=
  ∀ e ∈ P.support, t ≤ wt01 e

private theorem wtGe_zero {F : Type} [CommSemiring F] {r : Nat} (t : Nat) :
    WtGe t (0 : MvPolynomial (Fin (r + 1)) F) := fun _ he => by simp at he

private theorem wtGe_add {F : Type} [CommSemiring F] {r : Nat} {t : Nat}
    {A B : MvPolynomial (Fin (r + 1)) F} (hA : WtGe t A) (hB : WtGe t B) :
    WtGe t (A + B) := fun e he => by
  rcases Finset.mem_union.mp (MvPolynomial.support_add he) with ha | hb
  · exact hA e ha
  · exact hB e hb

private theorem wtGe_mul {F : Type} [CommSemiring F] {r : Nat} {t₁ t₂ : Nat}
    {A B : MvPolynomial (Fin (r + 1)) F} (hA : WtGe t₁ A) (hB : WtGe t₂ B) :
    WtGe (t₁ + t₂) (A * B) := fun _ he => by
  rcases Finset.mem_add.mp (MvPolynomial.support_mul A B he) with ⟨a, ha, b, hb, rfl⟩
  rw [wt01_add]; exact Nat.add_le_add (hA a ha) (hB b hb)

private theorem wtGe_pow {F : Type} [CommSemiring F] {r : Nat} {t : Nat}
    {A : MvPolynomial (Fin (r + 1)) F} (hA : WtGe t A) :
    ∀ j : Nat, WtGe (j * t) (A ^ j)
  | 0 => fun e he => by
    have hc := MvPolynomial.mem_support_iff.mp he
    rw [pow_zero, ← MvPolynomial.C_1, MvPolynomial.coeff_C] at hc
    split_ifs at hc with h
    · subst h; simp
    · exact absurd rfl hc
  | j + 1 => by
    rw [pow_succ']
    have := wtGe_mul hA (wtGe_pow hA j)
    simpa [Nat.succ_mul, Nat.add_comm] using this

private theorem wtGe_truncWt {F : Type} [CommSemiring F] {r : Nat} {m t : Nat}
    {A : MvPolynomial (Fin (r + 1)) F} (hA : WtGe t A) :
    WtGe t (truncWt m A) := fun e he => by
  have hc : (truncWt m A).coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
  rw [coeff_truncWt] at hc
  split_ifs at hc
  · exact hA e (MvPolynomial.mem_support_iff.mpr hc)
  · exact absurd rfl hc

private theorem wtGe_sum {F : Type} [CommSemiring F] {r : Nat} {t : Nat} {ι : Type}
    (s : Finset ι) (g : ι → MvPolynomial (Fin (r + 1)) F) (hg : ∀ i ∈ s, WtGe t (g i)) :
    WtGe t (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact wtGe_zero t
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact wtGe_add (hg i (Finset.mem_insert_self i s)) (ih fun j hj => hg j (Finset.mem_insert_of_mem hj))

private theorem wtGe_X_zero {F : Type} [CommSemiring F] {r : Nat} :
    WtGe 1 (MvPolynomial.X (0 : Fin (r + 1)) : MvPolynomial (Fin (r + 1)) F) := fun _ he => by
  have h1 := support_X_eq_single_aux he
  subst h1; simp [wt01]

private theorem wtGe_X_one {F : Type} [CommSemiring F] {r : Nat} (hr : 1 ≤ r) :
    WtGe 1 (MvPolynomial.X ⟨1, by omega⟩ : MvPolynomial (Fin (r + 1)) F) := fun _ he => by
  have h1 := support_X_eq_single_aux he
  subst h1; simp [wt01, wt1, hr]

private theorem dsyTreeStep_iter_wtGe_one {F : Type} [CommSemiring F] (r m : Nat) :
    ∀ t : Nat, WtGe 1 ((dsyTreeStep r m)^[t] 0 : MvPolynomial (Fin (r + 1)) F)
  | 0 => wtGe_zero 1
  | t + 1 => by
    rw [Function.iterate_succ_apply']
    have ih := dsyTreeStep_iter_wtGe_one (F := F) r m t
    refine wtGe_truncWt (wtGe_add (wtGe_add wtGe_X_zero ?_) ?_)
    · split_ifs with hr
      · have := wtGe_mul (wtGe_X_one (F := F) hr) ih
        exact fun e he => by have := this e he; omega
      · exact wtGe_zero 1
    · refine wtGe_sum Finset.univ _ fun j _ => ?_
      split_ifs with hj
      · have hp := wtGe_pow ih j.val
        have hm := wtGe_mul (fun _ _ => Nat.zero_le _ :
          WtGe 0 (MvPolynomial.X j : MvPolynomial (Fin (r + 1)) F)) hp
        exact fun e he => by
          have hhm := hm e he
          simp only [zero_add, Nat.mul_one] at hhm
          omega
      · exact wtGe_zero 1

private theorem dsyTreeStep_iter_diff_wtGe {F : Type} [CommRing F] (r m : Nat) :
    ∀ t : Nat,
      WtGe (t + 1) ((dsyTreeStep r m)^[t + 1] 0 - (dsyTreeStep r m)^[t] 0 :
        MvPolynomial (Fin (r + 1)) F)
  | 0 => by
    have hstep0 : dsyTreeStep r m (0 : MvPolynomial (Fin (r + 1)) F) =
        truncWt m (MvPolynomial.X 0) := by
      unfold dsyTreeStep
      dsimp only
      have hlin : (if hr : 1 ≤ r then MvPolynomial.X ⟨1, by omega⟩ * (0 : MvPolynomial (Fin (r + 1)) F)
          else 0) = 0 := by split_ifs <;> simp
      have hsum0 : (∑ j : Fin (r + 1), if 2 ≤ j.val then
          MvPolynomial.X j * (0 : MvPolynomial (Fin (r + 1)) F) ^ j.val else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        split_ifs with hj
        · rw [zero_pow (by omega), mul_zero]
        · rfl
      rw [hlin, hsum0, add_zero, add_zero]
    rw [Function.iterate_zero, Function.iterate_one, id_eq, sub_zero, hstep0]
    exact wtGe_truncWt wtGe_X_zero
  | t + 1 => by
    have hrew_diff :
        (dsyTreeStep r m)^[t + 1 + 1] (0 : MvPolynomial (Fin (r + 1)) F) -
          (dsyTreeStep r m)^[t + 1] 0 =
        dsyTreeStep r m ((dsyTreeStep r m)^[t + 1] 0) -
          dsyTreeStep r m ((dsyTreeStep r m)^[t] 0) := by
      rw [show t + 1 + 1 = (t + 1).succ from rfl,
        Function.iterate_succ_apply' (dsyTreeStep r m) (t + 1) 0,
        Function.iterate_succ_apply' (dsyTreeStep r m) t 0]
    change WtGe (t + 2) ((dsyTreeStep r m)^[t + 1 + 1] 0 - (dsyTreeStep r m)^[t + 1] 0)
    rw [hrew_diff]
    set A : MvPolynomial (Fin (r + 1)) F := (dsyTreeStep r m)^[t + 1] 0
    set B : MvPolynomial (Fin (r + 1)) F := (dsyTreeStep r m)^[t] 0
    have ih := dsyTreeStep_iter_diff_wtGe (F := F) r m t
    have hA1 := dsyTreeStep_iter_wtGe_one (F := F) r m (t + 1)
    have hB1 := dsyTreeStep_iter_wtGe_one (F := F) r m t
    have hdiff_raw :
        dsyTreeStep r m A - dsyTreeStep r m B =
          truncWt m ((if hr : 1 ≤ r then MvPolynomial.X ⟨1, by omega⟩ * (A - B) else 0) +
            ∑ j : Fin (r + 1), if 2 ≤ j.val then MvPolynomial.X j * (A ^ j.val - B ^ j.val) else 0) := by
      unfold dsyTreeStep
      rw [← truncWt_sub]
      congr 1
      have hsum_sub :
          (∑ j : Fin (r + 1), if 2 ≤ j.val then MvPolynomial.X j * A ^ j.val else
              (0 : MvPolynomial (Fin (r + 1)) F)) -
            (∑ j : Fin (r + 1), if 2 ≤ j.val then MvPolynomial.X j * B ^ j.val else 0) =
            ∑ j : Fin (r + 1), if 2 ≤ j.val then MvPolynomial.X j * (A ^ j.val - B ^ j.val) else 0 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      have hsplit : ∀ p1 p2 q1 q2 : MvPolynomial (Fin (r + 1)) F,
          (p1 + p2) - (q1 + q2) = (p1 - q1) + (p2 - q2) := fun _ _ _ _ => by ring
      by_cases hr : 1 ≤ r
      · have hlin_sub : ∀ X0 X1 Y Z : MvPolynomial (Fin (r + 1)) F,
            (X0 + X1 * Y) - (X0 + X1 * Z) = X1 * (Y - Z) := fun _ _ _ _ => by ring
        simp only [hr, ↓reduceDIte]
        rw [hsplit, hlin_sub (MvPolynomial.X 0) (MvPolynomial.X ⟨1, by omega⟩) A B, hsum_sub]
      · have hlin_sub : ∀ X0 : MvPolynomial (Fin (r + 1)) F,
            (X0 + 0) - (X0 + 0) = 0 := fun _ => by ring
        simp only [hr, ↓reduceDIte]
        rw [hsplit, hlin_sub (MvPolynomial.X 0), hsum_sub]
    rw [hdiff_raw]
    refine wtGe_truncWt (wtGe_add ?_ ?_)
    · split_ifs with hr
      · have := wtGe_mul (wtGe_X_one (F := F) hr) ih
        exact fun e he => by have := this e he; omega
      · exact wtGe_zero (t + 2)
    · refine wtGe_sum Finset.univ _ fun j _ => ?_
      split_ifs with hj
      · have hpow_diff : A ^ j.val - B ^ j.val =
            (A - B) * (∑ u ∈ Finset.range j.val, A ^ u * B ^ (j.val - 1 - u)) := by
          clear ih hA1 hB1 hdiff_raw
          induction j.val with
          | zero => simp
          | succ k ihk =>
            rcases Nat.eq_zero_or_pos k with rfl | hk_pos
            · simp
            · rw [Finset.sum_range_succ, mul_add]
              have hsub : ∀ u ∈ Finset.range k, k - u = (k - 1 - u) + 1 := by
                intro u hu; rw [Finset.mem_range] at hu; omega
              have hcancel : ∑ u ∈ Finset.range k, A ^ u * B ^ (k + 1 - 1 - u) =
                  ∑ u ∈ Finset.range k, A ^ u * B ^ (k - u) :=
                Finset.sum_congr rfl fun u _ => by rw [Nat.add_sub_cancel]
              have hrew : ∑ u ∈ Finset.range k, A ^ u * B ^ (k - u) =
                  B * ∑ u ∈ Finset.range k, A ^ u * B ^ (k - 1 - u) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun u hu => ?_
                rw [hsub u hu, pow_succ]; ring
              rw [hcancel, hrew, mul_left_comm, ← ihk]
              simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]; ring
        rw [hpow_diff]
        have hC_ge : WtGe 1 (∑ u ∈ Finset.range j.val, A ^ u * B ^ (j.val - 1 - u)) := by
          refine wtGe_sum (Finset.range j.val) _ fun u hu => ?_
          rw [Finset.mem_range] at hu
          have hm := wtGe_mul (wtGe_pow hA1 u) (wtGe_pow hB1 (j.val - 1 - u))
          exact fun e he => by
            have := hm e he
            have : 1 ≤ u * 1 + (j.val - 1 - u) * 1 := by omega
            omega
        have hprod := wtGe_mul ih hC_ge
        have hXprod := wtGe_mul (fun _ _ => Nat.zero_le _ :
          WtGe 0 (MvPolynomial.X j : MvPolynomial (Fin (r + 1)) F)) hprod
        exact fun e he => by have := hXprod e he; omega
      · exact wtGe_zero (t + 2)

/-- Fixed-point property: `dsyTreeStep r m (dsyTreePoly F r m) = dsyTreePoly F r m`. -/
theorem dsyTreePoly_fixed_point (F : Type) [Field F] (r m : Nat) :
    dsyTreeStep r m (dsyTreePoly F r m) = dsyTreePoly F r m := by
  have hdiff := dsyTreeStep_iter_diff_wtGe (F := F) r m (m + 1)
  rw [Function.iterate_succ_apply'] at hdiff
  change WtGe (m + 2) (dsyTreeStep r m (dsyTreePoly F r m) - dsyTreePoly F r m) at hdiff
  rw [← sub_eq_zero]
  ext e
  by_cases he : e ∈ (dsyTreeStep r m (dsyTreePoly F r m) - dsyTreePoly F r m).support
  · have hge := hdiff e he
    have hc : (dsyTreeStep r m (dsyTreePoly F r m) - dsyTreePoly F r m).coeff e ≠ 0 :=
      MvPolynomial.mem_support_iff.mp he
    rw [MvPolynomial.coeff_sub] at hc
    have hnot : ¬ wt01 e ≤ m := by omega
    have h1 : (dsyTreeStep r m (dsyTreePoly F r m)).coeff e = 0 := by
      unfold dsyTreeStep
      rw [coeff_truncWt]
      simp only [hnot, ↓reduceIte]
    have h2 : (dsyTreePoly F r m).coeff e = 0 := by
      unfold dsyTreePoly
      rw [Function.iterate_succ_apply']
      unfold dsyTreeStep
      rw [coeff_truncWt]
      simp only [hnot, ↓reduceIte]
    rw [h1, h2, sub_zero] at hc
    exact absurd rfl hc
  · exact MvPolynomial.notMem_support_iff.mp he

private def treeBalanced {r : Nat} (e : Fin (r + 1) →₀ Nat) : Prop :=
  e 0 = 1 + ∑ j : Fin (r + 1), if 2 ≤ j.val then (j.val - 1) * e j else 0

private theorem treeBalanced_add_X1 {r : Nat} (hr : 1 ≤ r) {b : Fin (r + 1) →₀ Nat}
    (hb : treeBalanced b) :
    treeBalanced (Finsupp.single ⟨1, by omega⟩ 1 + b) := by
  unfold treeBalanced at hb ⊢
  let idx1 : Fin (r + 1) := ⟨1, Nat.lt_succ_of_le hr⟩
  have h0 : (Finsupp.single idx1 (1 : Nat) + b) 0 = b 0 := by
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
    have hne0 : idx1 ≠ 0 := by intro h; have := congrArg Fin.val h; simp [idx1] at this
    simp [hne0]
  rw [h0, hb]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hj
  · have hne : (⟨1, Nat.lt_succ_of_le hr⟩ : Fin (r + 1)) ≠ j :=
      fun h => by subst h; simp at hj
    simp only [idx1, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, hne, ↓reduceIte,
      zero_add]
  · rfl

private theorem treeBalanced_sum_pow {F : Type} [CommSemiring F] {r : Nat}
    (j0 : Fin (r + 1)) (hj0 : 2 ≤ j0.val)
    {W : MvPolynomial (Fin (r + 1)) F}
    (hW : ∀ e ∈ W.support, treeBalanced e) :
    ∀ k : Nat, ∀ b ∈ (W ^ k).support,
      b 0 = k + ∑ j : Fin (r + 1), if 2 ≤ j.val then (j.val - 1) * b j else 0
  | 0, b, hb => by
    have hc := MvPolynomial.mem_support_iff.mp hb
    rw [pow_zero, ← MvPolynomial.C_1, MvPolynomial.coeff_C] at hc
    split_ifs at hc with h
    · subst h; simp
    · exact absurd rfl hc
  | k + 1, b, hb => by
    rw [pow_succ'] at hb
    rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hb) with ⟨b1, hb1, b2, hb2, rfl⟩
    have h1 := hW b1 hb1
    have h2 := treeBalanced_sum_pow j0 hj0 hW k b2 hb2
    unfold treeBalanced at h1
    simp only [Finsupp.coe_add, Pi.add_apply]
    have hterm_eq :
        (∑ j : Fin (r + 1), if 2 ≤ j.val then (j.val - 1) * (b1 j + b2 j) else 0) =
          (∑ j : Fin (r + 1), if 2 ≤ j.val then (j.val - 1) * b1 j else 0) +
          (∑ j : Fin (r + 1), if 2 ≤ j.val then (j.val - 1) * b2 j else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [hterm_eq]; omega

private theorem dsyTreeStep_iter_support_props {F : Type} [Field F] (r m : Nat) :
    ∀ t : Nat, ∀ e ∈ ((dsyTreeStep r m)^[t] 0 : MvPolynomial (Fin (r + 1)) F).support,
      wt01 e ≤ m ∧ treeBalanced e
  | 0, e, he => by simp at he
  | t + 1, e, he => by
    rw [Function.iterate_succ_apply'] at he
    have ih := dsyTreeStep_iter_support_props (F := F) r m t
    set W : MvPolynomial (Fin (r + 1)) F := (dsyTreeStep r m)^[t] 0
    have hcoeff : (dsyTreeStep r m W).coeff e ≠ 0 :=
      MvPolynomial.mem_support_iff.mp he
    unfold dsyTreeStep at hcoeff
    dsimp only at hcoeff
    rw [coeff_truncWt] at hcoeff
    by_cases hle : wt01 e ≤ m
    · simp only [hle, ↓reduceIte] at hcoeff
      refine ⟨hle, ?_⟩
      have he_sup := MvPolynomial.mem_support_iff.mpr hcoeff
      rcases Finset.mem_union.mp (MvPolynomial.support_add he_sup) with h12 | h3
      · rcases Finset.mem_union.mp (MvPolynomial.support_add h12) with h1 | h2
        · have h1' := support_X_eq_single_aux h1
          subst h1'
          unfold treeBalanced
          have hs0 : (∑ j : Fin (r + 1),
              if 2 ≤ j.val then (j.val - 1) * (Finsupp.single (0 : Fin (r + 1)) 1) j else 0) =
              0 := by
            refine Finset.sum_eq_zero fun j _ => ?_
            split_ifs with hj
            · have hj0 : (0 : Fin (r + 1)) ≠ j := fun h => by subst h; simp at hj
              simp [Finsupp.single_apply, hj0]
            · rfl
          rw [hs0]; simp
        · split_ifs at h2 with hr
          · rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ h2) with ⟨a, ha, b, hb, rfl⟩
            have ha' := support_X_eq_single_aux ha
            subst ha'
            have hidx : (⟨1, by omega⟩ : Fin (r + 1)) = ⟨1, Nat.lt_succ_of_le hr⟩ := rfl
            rw [hidx]
            exact treeBalanced_add_X1 hr (ih b hb).2
          · simp at h2
      · have hex : ∃ j : Fin (r + 1), 2 ≤ j.val ∧ e ∈ (MvPolynomial.X j * W ^ j.val).support := by
          have hgen : ∀ s : Finset (Fin (r + 1)),
              e ∈ (∑ j ∈ s, if 2 ≤ j.val then MvPolynomial.X j * W ^ j.val else 0).support →
              ∃ j ∈ s, 2 ≤ j.val ∧ e ∈ (MvPolynomial.X j * W ^ j.val).support := by
            intro s
            induction s using Finset.induction_on with
            | empty => intro hs; simp at hs
            | @insert j s hj ihs =>
              intro hs
              rw [Finset.sum_insert hj] at hs
              rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with hhere | hrest
              · split_ifs at hhere with h2j
                · exact ⟨j, Finset.mem_insert_self j s, h2j, hhere⟩
                · simp at hhere
              · obtain ⟨j', hj', h2j', hmem'⟩ := ihs hrest
                exact ⟨j', Finset.mem_insert_of_mem hj', h2j', hmem'⟩
          obtain ⟨j, _, h2j, hmem⟩ := hgen Finset.univ h3
          exact ⟨j, h2j, hmem⟩
        rcases hex with ⟨j₀, hj₀, hej⟩
        rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hej) with ⟨a, ha, b, hb, rfl⟩
        have ha' := support_X_eq_single_aux ha
        subst ha'
        have hb_bal := treeBalanced_sum_pow j₀ hj₀ (fun u hu => (ih u hu).2) j₀.val b hb
        unfold treeBalanced
        have h0 : (Finsupp.single j₀ (1 : Nat) + b) 0 = b 0 := by
          have hj0_ne : j₀ ≠ 0 := fun h => by subst h; simp at hj₀
          simp [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, hj0_ne]
        rw [h0, hb_bal]
        have hsum_eq :
            (∑ j : Fin (r + 1), if 2 ≤ j.val then
              (j.val - 1) * (Finsupp.single j₀ (1 : Nat) + b) j else 0) =
              (j₀.val - 1) +
              (∑ j : Fin (r + 1), if 2 ≤ j.val then (j.val - 1) * b j else 0) := by
          have hterm : ∀ j : Fin (r + 1),
              (if 2 ≤ j.val then (j.val - 1) * (Finsupp.single j₀ (1 : Nat) + b) j else 0) =
                (if j = j₀ then j₀.val - 1 else 0) +
                (if 2 ≤ j.val then (j.val - 1) * b j else 0) := by
            intro j
            by_cases hjj : j = j₀
            · subst hjj
              simp only [hj₀, ↓reduceIte, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
              ring
            · have h2ne : j₀ ≠ j := fun h => hjj h.symm
              split_ifs <;> simp [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, h2ne]
          rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_add_distrib]
          simp
        rw [hsum_eq]; omega
    · simp only [hle, ↓reduceIte] at hcoeff
      exact absurd rfl hcoeff

/-- Support cardinality bound: `(dsyTreePoly F r m).support.card ≤ (m + 1) ^ r`. -/
theorem dsyTreePoly_support_card_le (F : Type) [Field F] (r m : Nat) :
    (dsyTreePoly F r m).support.card ≤ (m + 1) ^ r := by
  have hprop : ∀ e ∈ (dsyTreePoly F r m).support, wt01 e ≤ m ∧ treeBalanced e :=
    dsyTreeStep_iter_support_props r m (m + 1)
  let proj : (Fin (r + 1) →₀ Nat) → (Fin r → Fin (m + 1)) := fun e i =>
    if _h : e i.succ ≤ m then ⟨e i.succ, by omega⟩ else ⟨0, by omega⟩
  have hbound_i : ∀ e ∈ (dsyTreePoly F r m).support, ∀ i : Fin r, e i.succ ≤ m := by
    intro e he i
    obtain ⟨hwt, hbal⟩ := hprop e he
    by_cases hi1 : i.val = 0
    · have hisucc : i.succ = ⟨1, by omega⟩ := Fin.ext (by simp [hi1])
      have hr : 1 ≤ r := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
      have h1 : wt1 e = e i.succ := by
        unfold wt1
        simp only [hr, ↓reduceDIte, hisucc]
      have h01 : e 0 + wt1 e ≤ m := hwt
      omega
    · have hi2 : 2 ≤ i.succ.val := by simp; omega
      have hle_sum : (i.succ.val - 1) * e i.succ ≤
          ∑ j : Fin (r + 1), if 2 ≤ j.val then (j.val - 1) * e j else 0 := by
        have hterm := Finset.single_le_sum (f := fun j : Fin (r + 1) =>
          if 2 ≤ j.val then (j.val - 1) * e j else 0) (fun j _ => by omega) (Finset.mem_univ i.succ)
        simp only [Fin.val_succ, Nat.add_sub_cancel] at hterm ⊢
        have hi1 : 1 ≤ i.val := by omega
        have h2' : 2 ≤ i.val + 1 := by omega
        simp only [h2', ↓reduceIte] at hterm
        exact hterm
      have h1_le : 1 ≤ i.succ.val - 1 := by omega
      have he_le_e0 : e i.succ ≤ e 0 := by unfold treeBalanced at hbal; nlinarith
      have h01 : e 0 + wt1 e ≤ m := hwt
      omega
  have hinj : Set.InjOn proj ((dsyTreePoly F r m).support : Set (Fin (r + 1) →₀ Nat)) := by
    intro a ha b hb heq
    have hsucc : ∀ i : Fin r, a i.succ = b i.succ := by
      intro i
      have ha_le := hbound_i a ha i
      have hb_le := hbound_i b hb i
      have hpi : proj a i = proj b i := congrFun heq i
      dsimp only [proj] at hpi
      simp only [ha_le, hb_le, ↓reduceDIte] at hpi
      exact Fin.ext_iff.mp hpi
    have h0_eq : a 0 = b 0 := by
      have ha_bal := (hprop a ha).2
      have hb_bal := (hprop b hb).2
      unfold treeBalanced at ha_bal hb_bal
      rw [ha_bal, hb_bal]
      congr 1
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.val_zero, show ¬ (2 ≤ 0) by omega, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hsucc i]
    ext j
    exact Fin.cases h0_eq hsucc j
  calc (dsyTreePoly F r m).support.card
      = ((dsyTreePoly F r m).support.image proj).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (Fin r → Fin (m + 1)) := Finset.card_le_univ _
    _ = (m + 1) ^ r := by simp [Fintype.card_fun, Fintype.card_fin]

/-- Total degree bound for every monomial in `dsyTreePoly F r m`: `∑ j, e j ≤ 2 * m`. -/
theorem dsyTreePoly_deg_le {F : Type} [Field F] (r m : Nat)
    {e : Fin (r + 1) →₀ Nat} (he : e ∈ (dsyTreePoly F r m).support) :
    (∑ j : Fin (r + 1), e j) ≤ 2 * m := by
  obtain ⟨hwt, hbal⟩ := dsyTreeStep_iter_support_props (F := F) r m (m + 1) e he
  have htail : ∑ i : Fin r, e i.succ ≤ wt1 e + (e 0 - 1) := by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp
    · obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
      subst hr'
      rw [Fin.sum_univ_succ]
      have hr1 : 1 ≤ r' + 1 := by omega
      have hi0 : ((0 : Fin (r' + 1)).succ) = ⟨1, by omega⟩ := Fin.ext rfl
      have h1 : wt1 e = e ((0 : Fin (r' + 1)).succ) := by
        unfold wt1
        simp only [hr1, ↓reduceDIte, hi0]
      have hrest : ∑ i : Fin r', e (Fin.succ (Fin.succ i)) ≤ e 0 - 1 := by
        unfold treeBalanced at hbal
        have hsum_le : ∑ i : Fin r', e i.succ.succ ≤
            ∑ j : Fin (r'.succ + 1), if 2 ≤ j.val then (j.val - 1) * e j else 0 := by
          rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
          simp only [Fin.val_zero, Fin.val_succ, show ¬ (2 ≤ 0) by omega, ↓reduceIte, zero_add,
            show ¬ (2 ≤ 1) by omega]
          refine Finset.sum_le_sum fun i _ => ?_
          have h2 : 2 ≤ i.val + 1 + 1 := by omega
          simp only [h2, ↓reduceIte]
          exact Nat.le_mul_of_pos_left _ (by omega)
        have he0_eq : ∑ j : Fin (r'.succ + 1), (if 2 ≤ j.val then (j.val - 1) * e j else 0) =
            e 0 - 1 := by
          clear * - hbal
          omega
        exact le_trans hsum_le (le_of_eq he0_eq)
      clear * - h1 hrest
      omega
  have he0_pos : 1 ≤ e 0 := by unfold treeBalanced at hbal; omega
  have hwt' : e 0 + wt1 e ≤ m := hwt
  rw [Fin.sum_univ_succ]
  have hle : ∀ a b : Nat, 1 ≤ a → a + b ≤ m → a + (b + (a - 1)) ≤ 2 * m := fun a b ha hm => by
    omega
  exact le_trans (Nat.add_le_add_left htail (e 0)) (hle (e 0) (wt1 e) he0_pos hwt')

private theorem poly_X_dvd_of_coeff_zero {A : Type} [CommRing A] (p : Polynomial A)
    (hp : p.coeff 0 = 0) : Polynomial.X ∣ p :=
  Polynomial.X_dvd_iff.mpr hp

private theorem dsyTreePoly_eval_mod_t {F : Type} [Field F] {n r m : Nat} (hr : 1 ≤ r)
    (Q₀ R : Polynomial (MvPolynomial (Fin n) F))
    (Q_hi : Fin (r + 1) → Polynomial (MvPolynomial (Fin n) F))
    (z : Polynomial (MvPolynomial (Fin n) F))
    (hQ₀ : Q₀.coeff 0 = 0) (hR : R.coeff 0 = 0) (hz0 : z.coeff 0 = 0)
    (heq : Q₀ + (-1 + R) * z +
      ∑ j : Fin (r + 1), (if 2 ≤ j.val then Q_hi j * z ^ j.val else 0) = 0) :
    let ev : Fin (r + 1) → Polynomial (MvPolynomial (Fin n) F) := fun j =>
      if j.val = 0 then Q₀ else if j.val = 1 then R else Q_hi j
    let Φ := MvPolynomial.eval₂ (Polynomial.C.comp MvPolynomial.C) ev (dsyTreePoly F r m)
    ∀ k : Nat, k ≤ m → z.coeff k = Φ.coeff k := by
  intro ev Φ
  have hdiv_eval : ∀ e : Fin (r + 1) →₀ Nat,
      Polynomial.X ^ (wt01 e) ∣ (Finset.univ.prod fun j : Fin (r + 1) => (ev j) ^ e j) := by
    intro e
    unfold wt01 wt1
    simp only [hr, ↓reduceDIte]
    have h0 : Polynomial.X ^ e 0 ∣ (ev 0) ^ e 0 := by
      simpa [ev] using pow_dvd_pow_of_dvd (poly_X_dvd_of_coeff_zero Q₀ hQ₀) (e 0)
    have h1 : Polynomial.X ^ e ⟨1, by omega⟩ ∣ (ev ⟨1, by omega⟩) ^ e ⟨1, by omega⟩ := by
      simpa [ev] using pow_dvd_pow_of_dvd (poly_X_dvd_of_coeff_zero R hR) (e ⟨1, by omega⟩)
    have hmul_dvd : Polynomial.X ^ (e 0 + e ⟨1, by omega⟩) ∣
        (ev 0) ^ e 0 * (ev ⟨1, by omega⟩) ^ e ⟨1, by omega⟩ := by
      rw [pow_add]; exact mul_dvd_mul h0 h1
    have hne : (0 : Fin (r + 1)) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    have hprod_dvd : (ev 0) ^ e 0 * (ev ⟨1, by omega⟩) ^ e ⟨1, by omega⟩ ∣
        Finset.univ.prod fun j : Fin (r + 1) => (ev j) ^ e j := by
      rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin (r + 1))) _
        (Finset.mem_univ (0 : Fin (r + 1)))]
      refine mul_dvd_mul_left _ ?_
      have hmem1 : (⟨1, by omega⟩ : Fin (r + 1)) ∈
          (Finset.univ : Finset (Fin (r + 1))).erase 0 :=
        Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase ((Finset.univ : Finset (Fin (r + 1))).erase 0) _ hmem1]
      exact dvd_mul_right _ _
    exact dvd_trans hmul_dvd hprod_dvd
  have hX_dvd_eval₂ : ∀ P : MvPolynomial (Fin (r + 1)) F,
      (∀ e ∈ P.support, m + 1 ≤ wt01 e) →
      Polynomial.X ^ (m + 1) ∣ MvPolynomial.eval₂ (Polynomial.C.comp MvPolynomial.C) ev P := by
    intro P hP
    rw [P.as_sum, MvPolynomial.eval₂_sum]
    refine Finset.dvd_sum fun e he => ?_
    rw [MvPolynomial.eval₂_monomial]
    refine dvd_mul_of_dvd_right ?_ _
    have hd1 : (Polynomial.X : Polynomial (MvPolynomial (Fin n) F)) ^ (m + 1) ∣ Polynomial.X ^ wt01 e :=
      pow_dvd_pow _ (hP e he)
    have hprod_eq : (e.prod fun j k => (ev j) ^ k) =
        Finset.univ.prod fun j : Fin (r + 1) => (ev j) ^ e j :=
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _)
    rw [hprod_eq]
    exact dvd_trans hd1 (hdiv_eval e)
  have htrunc_mod : ∀ P : MvPolynomial (Fin (r + 1)) F,
      Polynomial.X ^ (m + 1) ∣
        MvPolynomial.eval₂ (Polynomial.C.comp MvPolynomial.C) ev P -
          MvPolynomial.eval₂ (Polynomial.C.comp MvPolynomial.C) ev (truncWt m P) := by
    intro P
    rw [← MvPolynomial.eval₂_sub]
    refine hX_dvd_eval₂ _ fun e he => ?_
    have hc : (P - truncWt m P).coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
    rw [MvPolynomial.coeff_sub, coeff_truncWt] at hc
    split_ifs at hc with hle
    · rw [sub_self] at hc; exact absurd rfl hc
    · omega
  let rhsPoly : MvPolynomial (Fin (r + 1)) F :=
    MvPolynomial.X 0 + (if hr' : 1 ≤ r then MvPolynomial.X ⟨1, by omega⟩ * dsyTreePoly F r m else 0) +
      ∑ j : Fin (r + 1), if 2 ≤ j.val then MvPolynomial.X j * (dsyTreePoly F r m) ^ j.val else 0
  have hΦ_mod : Polynomial.X ^ (m + 1) ∣
      (Q₀ + R * Φ + ∑ j : Fin (r + 1), if 2 ≤ j.val then Q_hi j * Φ ^ j.val else 0) - Φ := by
    have hrhs_eval : MvPolynomial.eval₂ (Polynomial.C.comp MvPolynomial.C) ev rhsPoly =
        Q₀ + R * Φ + ∑ j : Fin (r + 1), if 2 ≤ j.val then Q_hi j * Φ ^ j.val else 0 := by
      dsimp only [rhsPoly]
      simp only [MvPolynomial.eval₂_add, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_X]
      have hev0 : ev 0 = Q₀ := by simp [ev]
      have hev1 : ev ⟨1, by omega⟩ = R := by simp [ev]
      have hsum_ev :
          (∑ x : Fin (r + 1), MvPolynomial.eval₂ (Polynomial.C.comp MvPolynomial.C) ev
            (if 2 ≤ x.val then MvPolynomial.X x * (dsyTreePoly F r m) ^ x.val else 0)) =
            ∑ j : Fin (r + 1), if 2 ≤ j.val then Q_hi j * Φ ^ j.val else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs with hj
        · have hj0 : j.val ≠ 0 := by omega
          have hj1 : j.val ≠ 1 := by omega
          rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.eval₂_pow]
          dsimp only [ev]
          simp only [hj0, hj1, ↓reduceIte]
          rfl
        · simp
      have hrhs1 : MvPolynomial.eval₂ (Polynomial.C.comp MvPolynomial.C) ev
          (if hr' : 1 ≤ r then MvPolynomial.X ⟨1, by omega⟩ * dsyTreePoly F r m else 0) =
          R * Φ := by
        simp only [hr, ↓reduceDIte, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, hev1]
        rfl
      rw [hev0, hrhs1, hsum_ev]
    have hfix : truncWt m rhsPoly = dsyTreePoly F r m := by
      have hf := dsyTreePoly_fixed_point F r m
      unfold dsyTreeStep at hf
      dsimp only [rhsPoly]
      simpa only [hr, ↓reduceDIte] using hf
    have hd := htrunc_mod rhsPoly
    rw [hrhs_eval, hfix] at hd
    exact hd
  have hz_eq : z = Q₀ + R * z + ∑ j : Fin (r + 1), if 2 ≤ j.val then Q_hi j * z ^ j.val else 0 := by
    have : z - (Q₀ + R * z + ∑ j : Fin (r + 1), if 2 ≤ j.val then Q_hi j * z ^ j.val else 0) = 0 := by
      calc _ = -(Q₀ + (-1 + R) * z +
          ∑ j : Fin (r + 1), if 2 ≤ j.val then Q_hi j * z ^ j.val else 0) := by ring
        _ = 0 := by rw [heq, neg_zero]
    exact sub_eq_zero.mp this
  have hpow_fac : ∀ (A B : Polynomial (MvPolynomial (Fin n) F)) (k : Nat),
      A ^ k - B ^ k = (A - B) * ∑ u ∈ Finset.range k, A ^ u * B ^ (k - 1 - u) := by
    intro A B k
    induction k with
    | zero => simp
    | succ k ihk =>
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · simp
      · rw [Finset.sum_range_succ, mul_add]
        have hsub : ∀ u ∈ Finset.range k, k - u = (k - 1 - u) + 1 := by
          intro u hu; rw [Finset.mem_range] at hu; omega
        have hcancel : ∑ u ∈ Finset.range k, A ^ u * B ^ (k + 1 - 1 - u) =
            ∑ u ∈ Finset.range k, A ^ u * B ^ (k - u) := by
          refine Finset.sum_congr rfl fun u _ => by rw [Nat.add_sub_cancel]
        have hrew : ∑ u ∈ Finset.range k, A ^ u * B ^ (k - u) =
            B * ∑ u ∈ Finset.range k, A ^ u * B ^ (k - 1 - u) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u hu => ?_
          rw [hsub u hu, pow_succ]; ring
        rw [hcancel, hrew, mul_left_comm, ← ihk]
        simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]; ring
  let U : Polynomial (MvPolynomial (Fin n) F) :=
    1 - R - ∑ j : Fin (r + 1),
      if 2 ≤ j.val then Q_hi j * ∑ u ∈ Finset.range j.val, Φ ^ u * z ^ (j.val - 1 - u) else 0
  have hprod_dvd : Polynomial.X ^ (m + 1) ∣ (Φ - z) * U := by
    have hrew : (Φ - z) * U =
        -((Q₀ + R * Φ + ∑ j : Fin (r + 1), if 2 ≤ j.val then Q_hi j * Φ ^ j.val else 0) - Φ -
          ((Q₀ + R * z + ∑ j : Fin (r + 1), if 2 ≤ j.val then Q_hi j * z ^ j.val else 0) - z)) := by
      have h1 : (Φ - z) * (1 - R - ∑ j : Fin (r + 1),
          if 2 ≤ j.val then Q_hi j * ∑ u ∈ Finset.range j.val, Φ ^ u * z ^ (j.val - 1 - u) else 0) =
          (Φ - z) - R * (Φ - z) - ∑ j : Fin (r + 1),
            if 2 ≤ j.val then Q_hi j * (Φ ^ j.val - z ^ j.val) else 0 := by
        rw [mul_sub, mul_sub, mul_one, mul_comm (Φ - z) R, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs
        · rw [hpow_fac Φ z j.val]; ring
        · simp
      have hsum_split :
          (∑ j : Fin (r + 1), if 2 ≤ j.val then Q_hi j * (Φ ^ j.val - z ^ j.val) else 0) =
            (∑ j : Fin (r + 1), if 2 ≤ j.val then Q_hi j * Φ ^ j.val else 0) -
              (∑ j : Fin (r + 1), if 2 ≤ j.val then Q_hi j * z ^ j.val else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      rw [h1, hsum_split]
      ring
    rw [hrew]
    have hneg : ∀ b : Polynomial (MvPolynomial (Fin n) F),
        (Polynomial.X : Polynomial (MvPolynomial (Fin n) F)) ^ (m + 1) ∣ b →
        (Polynomial.X : Polynomial (MvPolynomial (Fin n) F)) ^ (m + 1) ∣ -b :=
      fun _ h => dvd_neg.mpr h
    exact hneg _ (by rw [← hz_eq, sub_self, sub_zero]; exact hΦ_mod)
  have hΦ0 : Φ.coeff 0 = 0 := by
    have hX_dvd_Φ : Polynomial.X ∣ Φ := by
      dsimp only [Φ]
      rw [(dsyTreePoly F r m).as_sum, MvPolynomial.eval₂_sum]
      refine Finset.dvd_sum fun e he => ?_
      rw [MvPolynomial.eval₂_monomial]
      refine dvd_mul_of_dvd_right ?_ _
      have h1 : 1 ≤ wt01 e := dsyTreeStep_iter_wtGe_one (F := F) r m (m + 1) e he
      have hd1 : (Polynomial.X : Polynomial (MvPolynomial (Fin n) F)) ^ 1 ∣
          Polynomial.X ^ wt01 e := pow_dvd_pow _ h1
      have hprod_eq : (e.prod fun j k => (ev j) ^ k) =
          Finset.univ.prod fun j : Fin (r + 1) => (ev j) ^ e j :=
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _)
      rw [hprod_eq]
      exact dvd_trans (by simpa using hd1) (hdiv_eval e)
    rcases hX_dvd_Φ with ⟨W, hW⟩
    rw [hW, Polynomial.coeff_X_mul_zero]
  have hU0 : U.coeff 0 = 1 := by
    have hpow_zero_coeff : ∀ (p : Polynomial (MvPolynomial (Fin n) F)) (k : Nat),
        p.coeff 0 = 0 → 1 ≤ k → (p ^ k).coeff 0 = 0 := by
      intro p k hp hk
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', rfl⟩
      rw [pow_succ', Polynomial.mul_coeff_zero, hp, zero_mul]
    have hsum0 : (∑ j : Fin (r + 1), if 2 ≤ j.val then
        Q_hi j * ∑ u ∈ Finset.range j.val, Φ ^ u * z ^ (j.val - 1 - u) else 0).coeff 0 = 0 := by
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs with hj
      · have hinner : (∑ u ∈ Finset.range j.val, Φ ^ u * z ^ (j.val - 1 - u)).coeff 0 = 0 := by
          rw [Polynomial.finsetSum_coeff]
          refine Finset.sum_eq_zero fun u hu => ?_
          rw [Finset.mem_range] at hu
          rw [Polynomial.mul_coeff_zero]
          rcases Nat.eq_zero_or_pos u with rfl | hu_pos
          · rw [Nat.sub_zero, hpow_zero_coeff z (j.val - 1) hz0 (by omega), mul_zero]
          · rw [hpow_zero_coeff Φ u hΦ0 hu_pos, zero_mul]
        rw [Polynomial.mul_coeff_zero, hinner, mul_zero]
      · simp
    dsimp only [U]
    rw [Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_one_zero, hR, sub_zero,
      hsum0, sub_zero]
  have hΔ : ∀ k : Nat, k ≤ m → (Φ - z).coeff k = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      have hprod_k : ((Φ - z) * U).coeff k = 0 := by
        rcases hprod_dvd with ⟨W, hW⟩
        rw [hW, Polynomial.coeff_X_pow_mul']
        simp [show ¬ (m + 1 ≤ k) by omega]
      rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => (Φ - z).coeff a * U.coeff b), Finset.sum_range_succ] at hprod_k
      have hpre : ∑ i ∈ Finset.range k, (Φ - z).coeff i * U.coeff (k - i) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [ih i hi (by omega), zero_mul]
      rw [hpre, zero_add, Nat.sub_self, hU0, mul_one] at hprod_k
      exact hprod_k
  intro k hk
  have := hΔ k hk
  rw [Polynomial.coeff_sub, sub_eq_zero] at this
  exact this.symm

/-- Explicit size bound `poly(s, D, (m + 1)^r)` for `DSY '09` depth-`(d + 3)` root closure. -/
def dsySizeBound (s D m r : Nat) : Nat :=
  2 + (2 * m * D + 1) * (m + 1) ^ r * (1 + 2 * m * ((r + 1) * s + 2))

private noncomputable def tShiftHom {F : Type} [CommRing F] {n : Nat}
    (a : Fin n → F) : MvPolynomial (Fin n) F →+* Polynomial (MvPolynomial (Fin n) F) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (fun i => Polynomial.C (MvPolynomial.C (a i)) +
      Polynomial.C (MvPolynomial.X i - MvPolynomial.C (a i)) * Polynomial.X)

private theorem tShiftHom_eval_zero {F : Type} [CommRing F] {n : Nat}
    (a : Fin n → F) (g : MvPolynomial (Fin n) F) :
    (tShiftHom a g).eval 0 = MvPolynomial.C (g.eval a) := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [tShiftHom]
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p i ih =>
    simp only [tShiftHom, map_mul, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X,
      Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
      mul_zero, add_zero] at ih ⊢
    rw [ih]
    simp

private theorem tShiftHom_eval_one {F : Type} [CommRing F] {n : Nat}
    (a : Fin n → F) (g : MvPolynomial (Fin n) F) :
    (tShiftHom a g).eval 1 = g := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [tShiftHom]
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p i ih =>
    simp only [tShiftHom, map_mul, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X,
      Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
      mul_one, add_sub_cancel] at ih ⊢
    rw [ih]

private theorem tShiftHom_natDegree_le {F : Type} [CommRing F] {n : Nat}
    (a : Fin n → F) (g : MvPolynomial (Fin n) F) :
    (tShiftHom a g).natDegree ≤ g.totalDegree := by
  unfold tShiftHom
  conv_lhs => rw [g.as_sum, map_sum]
  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  refine Finset.sup_le fun m hm => ?_
  simp only [Function.comp_def]
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial, RingHom.comp_apply]
  refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
  have hprod : (m.prod fun i k => (Polynomial.C (MvPolynomial.C (a i)) +
      Polynomial.C (MvPolynomial.X i - MvPolynomial.C (a i)) * Polynomial.X) ^ k).natDegree ≤
      m.sum fun _ k => k := by
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.sum_fintype _ _ (fun _ => rfl)]
    refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
    refine Finset.sum_le_sum fun i _ => ?_
    refine le_trans Polynomial.natDegree_pow_le ?_
    have hdeg1 : (Polynomial.C (MvPolynomial.C (a i)) +
        Polynomial.C (MvPolynomial.X i - MvPolynomial.C (a i)) * Polynomial.X).natDegree ≤ 1 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
      exact le_trans (Polynomial.natDegree_C_mul_le _ _) Polynomial.natDegree_X_le
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (m i) hdeg1
  exact le_trans hprod (MvPolynomial.le_totalDegree hm)

private theorem tShiftHom_eval_C {F : Type} [CommRing F] {n : Nat}
    (a : Fin n → F) (t₀ : F) (g : MvPolynomial (Fin n) F) :
    (tShiftHom a g).eval (MvPolynomial.C t₀) =
      MvPolynomial.eval₂ MvPolynomial.C
        (fun i => MvPolynomial.C (a i - t₀ * a i) + MvPolynomial.C t₀ * MvPolynomial.X i) g := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [tShiftHom]
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p i ih =>
    simp only [tShiftHom, map_mul, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_X, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X] at ih ⊢
    rw [ih]
    simp only [map_sub, map_mul]
    ring

private theorem degree_sum_range_lt_local {R : Type} [CommSemiring R] :
    ∀ (N : Nat) (c : Nat → R),
      (∑ i ∈ Finset.range N, Polynomial.C (c i) * Polynomial.X ^ i).degree < (N : WithBot Nat)
  | 0, _ => by simp
  | N + 1, c => by
    refine lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr ?_)
    refine Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_)
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    simp [Polynomial.coeff_C_mul_X_pow, show k ≠ i by omega]

private theorem mvPoly_poly_lagrange_y_extract {F : Type} [Field F] {n r : Nat}
    (P_Y : Polynomial (MvPolynomial (Fin n) F)) (hdeg : P_Y.natDegree ≤ r)
    (yNodes : Fin (r + 1) → F) (hinj : Function.Injective yNodes)
    (k : Nat) (f₀ : F) (j : Nat) :
    ((Polynomial.derivative^[k] P_Y).comp (Polynomial.X + Polynomial.C (MvPolynomial.C f₀))).coeff j =
      ∑ q : Fin (r + 1),
        MvPolynomial.C
          (((Polynomial.derivative^[k] (Lagrange.basis Finset.univ yNodes q)).comp
            (Polynomial.X + Polynomial.C f₀)).coeff j) *
          P_Y.eval (MvPolynomial.C (yNodes q)) := by
  have hlag_poly : P_Y = ∑ q : Fin (r + 1),
      Polynomial.C (P_Y.eval (MvPolynomial.C (yNodes q))) *
        (Lagrange.basis Finset.univ yNodes q).map MvPolynomial.C := by
    ext d m
    let Pm : Polynomial F := ∑ i ∈ Finset.range (r + 1),
      Polynomial.C ((P_Y.coeff i).coeff m) * Polynomial.X ^ i
    have hPm_deg : Pm.degree < (Finset.univ : Finset (Fin (r + 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact degree_sum_range_lt_local (r + 1) fun i => (P_Y.coeff i).coeff m
    have hPm_eq := Lagrange.eq_interpolate (v := yNodes) (s := Finset.univ)
      (fun _ _ _ _ h => hinj h) hPm_deg
    rw [Lagrange.interpolate_eq_sum] at hPm_eq
    have hPm_basis : Pm = ∑ q : Fin (r + 1),
        Polynomial.C (Pm.eval (yNodes q)) * Lagrange.basis Finset.univ yNodes q := by
      convert hPm_eq using 2 with q
      simp only [Lagrange.basis, Lagrange.basisDivisor, div_eq_mul_inv, Polynomial.C_mul,
        Finset.prod_mul_distrib, ← map_prod Polynomial.C, ← Finset.prod_inv_distrib, mul_assoc]
    have hPm_eval : ∀ y : F, Pm.eval y = (P_Y.eval (MvPolynomial.C y)).coeff m := by
      intro y
      rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt hdeg (Nat.lt_succ_self r)),
        MvPolynomial.coeff_sum]
      simp only [Pm, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X,
        ← map_pow (MvPolynomial.C (R := F) (σ := Fin n))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm (P_Y.coeff i), MvPolynomial.coeff_C_mul, mul_comm]
    have hPm_coeff : Pm.coeff d = (P_Y.coeff d).coeff m := by
      dsimp only [Pm]
      rw [Polynomial.finsetSum_coeff]
      by_cases hd : d < r + 1
      · rw [Finset.sum_eq_single d]
        · simp
        · intro i _ hne; simp [Polynomial.coeff_C_mul_X_pow, hne.symm]
        · intro hnot; exact absurd (Finset.mem_range.mpr hd) hnot
      · have hd_gt : P_Y.natDegree < d := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hd_gt]
        simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [Finset.mem_range] at hi
        simp [Polynomial.coeff_C_mul_X_pow, show d ≠ i by omega]
    have hcoeff_d := congrArg (fun p : Polynomial F => p.coeff d) hPm_basis
    rw [hPm_coeff] at hcoeff_d
    rw [hcoeff_d, Polynomial.finsetSum_coeff]
    symm
    rw [Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_map,
      mul_comm (P_Y.eval (MvPolynomial.C (yNodes q))), MvPolynomial.coeff_C_mul,
      ← hPm_eval, mul_comm]
  conv_lhs => rw [hlag_poly]
  have hderiv_map : ∀ (u : Polynomial F) (t : Nat),
      Polynomial.derivative^[t] (u.map (MvPolynomial.C (R := F) (σ := Fin n))) =
        (Polynomial.derivative^[t] u).map (MvPolynomial.C (R := F) (σ := Fin n)) := by
    intro u t
    induction t with
    | zero => simp
    | succ t iht => rw [Function.iterate_succ_apply', iht, Function.iterate_succ_apply',
        Polynomial.derivative_map]
  have hcomp_map : ∀ (u : Polynomial F),
      (u.map (MvPolynomial.C (R := F) (σ := Fin n))).comp
          (Polynomial.X + Polynomial.C (MvPolynomial.C f₀)) =
        (u.comp (Polynomial.X + Polynomial.C f₀)).map
          (MvPolynomial.C (R := F) (σ := Fin n)) := by
    intro u
    have hmapX : (Polynomial.X + Polynomial.C f₀).map (MvPolynomial.C (R := F) (σ := Fin n)) =
        Polynomial.X + Polynomial.C (MvPolynomial.C f₀) := by
      simp [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
    rw [← hmapX, ← Polynomial.map_comp]
  have hderiv_sum : ∀ (s : Finset (Fin (r + 1))) (g : Fin (r + 1) → Polynomial (MvPolynomial (Fin n) F))
      (t : Nat),
      Polynomial.derivative^[t] (∑ q ∈ s, g q) = ∑ q ∈ s, Polynomial.derivative^[t] (g q) := by
    intro s g t
    induction t with
    | zero => simp
    | succ t iht =>
      rw [Function.iterate_succ_apply', iht, Polynomial.derivative_sum]
      exact Finset.sum_congr rfl fun q _ => (Function.iterate_succ_apply' _ _ _).symm
  have hderiv_C_mul : ∀ (c : MvPolynomial (Fin n) F) (u : Polynomial (MvPolynomial (Fin n) F))
      (t : Nat),
      Polynomial.derivative^[t] (Polynomial.C c * u) = Polynomial.C c * Polynomial.derivative^[t] u := by
    intro c u t
    induction t with
    | zero => simp
    | succ t iht => rw [Function.iterate_succ_apply', iht, Function.iterate_succ_apply',
        Polynomial.derivative_C_mul]
  rw [hderiv_sum]
  simp_rw [hderiv_C_mul, hderiv_map, Polynomial.sum_comp, Polynomial.C_mul_comp,
    hcomp_map, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_map]
  refine Finset.sum_congr rfl fun q _ => mul_comm _ _

private theorem mvPoly_poly_lagrange_t_extract {F : Type} [Field F] {n D : Nat}
    (Φ : Polynomial (MvPolynomial (Fin n) F)) (hdeg : Φ.natDegree ≤ D)
    (tPts : Fin (D + 1) → F) (hinj : Function.Injective tPts) (u : Nat) :
    Φ.coeff u =
      ∑ ℓ : Fin (D + 1),
        MvPolynomial.C ((Lagrange.basis Finset.univ tPts ℓ).coeff u) *
          Φ.eval (MvPolynomial.C (tPts ℓ)) := by
  have h := mvPoly_poly_lagrange_y_extract Φ hdeg tPts hinj 0 0 u
  simpa using h

private theorem finSuccEquiv_C_eq {F : Type} [CommRing F] {n : Nat} (c : F) :
    MvPolynomial.finSuccEquiv F n (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
  simpa [MvPolynomial.algebraMap_eq] using (MvPolynomial.finSuccEquiv F n).commutes c

private theorem eval_finSuccEquiv_C {F : Type} [CommRing F] {n : Nat}
    (P : MvPolynomial (Fin (n + 1)) F) (t₀ : F) (a : Fin n → F) (y₀ : F) :
    (tShiftHom a ((MvPolynomial.finSuccEquiv F n P).eval (MvPolynomial.C y₀))).eval
      (MvPolynomial.C t₀) =
      MvPolynomial.eval₂ MvPolynomial.C
        (Fin.cases (MvPolynomial.C y₀)
          (fun i => MvPolynomial.C (a i - t₀ * a i) + MvPolynomial.C t₀ * MvPolynomial.X i))
        P := by
  rw [tShiftHom_eval_C]
  have h1 : ∀ Q : MvPolynomial (Fin (n + 1)) F,
      MvPolynomial.eval₂ MvPolynomial.C
        (fun i => MvPolynomial.C (a i - t₀ * a i) + MvPolynomial.C t₀ * MvPolynomial.X i)
        ((MvPolynomial.finSuccEquiv F n Q).eval (MvPolynomial.C y₀)) =
      MvPolynomial.eval₂ MvPolynomial.C
        (Fin.cases (MvPolynomial.C y₀)
          (fun i => MvPolynomial.C (a i - t₀ * a i) + MvPolynomial.C t₀ * MvPolynomial.X i)) Q := by
    intro Q
    let ψ : MvPolynomial (Fin n) F →+* MvPolynomial (Fin n) F :=
      MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i => MvPolynomial.C (a i - t₀ * a i) + MvPolynomial.C t₀ * MvPolynomial.X i)
    have hC_y : ψ (MvPolynomial.C y₀) = MvPolynomial.C y₀ := by simp [ψ]
    have hev : ∀ U : Polynomial (MvPolynomial (Fin n) F),
        ψ (U.eval (MvPolynomial.C y₀)) = (U.map ψ).eval (MvPolynomial.C y₀) := by
      intro U
      induction U using Polynomial.induction_on with
      | C c => simp [hC_y]
      | add u v ihu ihv => simp only [Polynomial.eval_add, Polynomial.map_add, map_add, ihu, ihv]
      | monomial _ c =>
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
          map_mul, map_pow, hC_y]
    change ψ ((MvPolynomial.finSuccEquiv F n Q).eval (MvPolynomial.C y₀)) = _
    rw [hev]
    induction Q using MvPolynomial.induction_on with
    | C c => rw [finSuccEquiv_C_eq, Polynomial.map_C, Polynomial.eval_C]; simp [ψ]
    | add p q ihp ihq =>
      simp only [map_add, Polynomial.map_add, Polynomial.eval_add, MvPolynomial.eval₂_add, ihp, ihq]
    | mul_X p i ih =>
      simp only [map_mul, Polynomial.map_mul, Polynomial.eval_mul, MvPolynomial.eval₂_mul, ih]
      congr 1
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X, Polynomial.eval_X,
          MvPolynomial.eval₂_X, Fin.cases_zero]
      · simp only [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C, Polynomial.eval_C,
          MvPolynomial.eval₂_X, Fin.cases_succ]
        dsimp only [ψ]
        simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
  exact h1 P

private theorem totalDegree_eval_C_le {F : Type} [CommRing F] {n : Nat}
    (P : MvPolynomial (Fin (n + 1)) F) (y₀ : F) :
    ((MvPolynomial.finSuccEquiv F n P).eval (MvPolynomial.C y₀)).totalDegree ≤ P.totalDegree := by
  have heq : (MvPolynomial.finSuccEquiv F n P).eval (MvPolynomial.C y₀) =
      MvPolynomial.eval₂ MvPolynomial.C (Fin.cases (MvPolynomial.C y₀) MvPolynomial.X) P := by
    induction P using MvPolynomial.induction_on with
    | C c => simp [finSuccEquiv_C_eq]
    | add p q ihp ihq => simp only [map_add, Polynomial.eval_add, MvPolynomial.eval₂_add, ihp, ihq]
    | mul_X p i ih =>
      simp only [map_mul, Polynomial.eval_mul, MvPolynomial.eval₂_mul, ih]
      congr 1
      refine Fin.cases (by simp [MvPolynomial.finSuccEquiv_X_zero])
        (fun j => by simp [MvPolynomial.finSuccEquiv_X_succ]) i
  conv_lhs => rw [heq, P.as_sum, MvPolynomial.eval₂_sum]
  refine le_trans (MvPolynomial.totalDegree_finsetSum P.support _) ?_
  refine Finset.sup_le fun m hm => ?_
  rw [MvPolynomial.eval₂_monomial]
  refine le_trans (le_trans (MvPolynomial.totalDegree_mul _ _)
    (by rw [MvPolynomial.totalDegree_C, zero_add])) ?_
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_succ]
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  simp only [Fin.cases_zero, Fin.cases_succ, ← MvPolynomial.C_pow, MvPolynomial.totalDegree_C,
    zero_add]
  refine le_trans (MvPolynomial.totalDegree_finsetProd Finset.univ _) ?_
  have hsum_le : ∑ i : Fin n, ((MvPolynomial.X i : MvPolynomial (Fin n) F) ^ m i.succ).totalDegree ≤
      ∑ i : Fin n, m i.succ := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hdeg_X : (MvPolynomial.X i : MvPolynomial (Fin n) F).totalDegree ≤ 1 := by
      rw [MvPolynomial.X]; exact le_trans (MvPolynomial.totalDegree_monomial_le _ _) (by simp)
    exact le_trans (MvPolynomial.totalDegree_pow _ _)
      (by simpa using Nat.mul_le_mul_left (m i.succ) hdeg_X)
  have hm_deg : ∑ i : Fin n, m i.succ ≤ P.totalDegree := by
    have h1 := MvPolynomial.le_totalDegree hm
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_succ] at h1
    omega
  exact hsum_le.trans hm_deg

private theorem totalDegree_finSuccEquiv_coeff_le {F : Type} [CommRing F] {n : Nat}
    (P : MvPolynomial (Fin (n + 1)) F) (j : Nat) :
    ((MvPolynomial.finSuccEquiv F n P).coeff j).totalDegree ≤ P.totalDegree := by
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun m' hm' => ?_
  have hnz : ((MvPolynomial.finSuccEquiv F n P).coeff j).coeff m' ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hm'
  rw [MvPolynomial.finSuccEquiv_coeff_coeff m' P j] at hnz
  have hmem : Finsupp.cons j m' ∈ P.support := MvPolynomial.mem_support_iff.mpr hnz
  have hle := MvPolynomial.le_totalDegree hmem
  have hsum : (Finsupp.cons j m').sum (fun _ e => e) =
      j + m'.sum (fun _ e => e) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
      Fin.sum_univ_succ]
    simp only [Finsupp.cons_zero, Finsupp.cons_succ]
  omega

private theorem totalDegree_iterate_deriv_coeff_le {F : Type} [CommRing F] {n : Nat}
    (P : MvPolynomial (Fin (n + 1)) F) :
    ∀ (t j : Nat),
      ((Polynomial.derivative^[t] (MvPolynomial.finSuccEquiv F n P)).coeff j).totalDegree ≤
        P.totalDegree
  | 0, j => by
    simpa using totalDegree_finSuccEquiv_coeff_le P j
  | t + 1, j => by
    rw [Function.iterate_succ_apply', Polynomial.coeff_derivative]
    have hcast : ((j : MvPolynomial (Fin n) F) + 1) = MvPolynomial.C ((j + 1 : Nat) : F) := by
      simp
    rw [mul_comm, hcast]
    refine le_trans (le_trans (MvPolynomial.totalDegree_mul _ _)
      (by rw [MvPolynomial.totalDegree_C, zero_add])) ?_
    exact totalDegree_iterate_deriv_coeff_le P t (j + 1)

private noncomputable def dsyQTerms {F : Type} [Field F] [DecidableEq F] {n r : Nat}
    (P : BoundedDepthCircuit F (n + 1)) (a : Fin n → F) (f₀ c_neg_inv : F) (k : Nat)
    (yPts : Fin (r + 1) → F) (t_ℓ : F) (j : Fin (r + 1)) :
    List (F × BoundedDepthCircuit F n) :=
  (List.finRange (r + 1)).map fun q =>
    (c_neg_inv * ((Polynomial.derivative^[k - 1] (Lagrange.basis Finset.univ yPts q)).comp
      (Polynomial.X + Polynomial.C f₀)).coeff j.val,
      P.substLin t_ℓ (fun i => a i - t_ℓ * a i) (yPts q))

private noncomputable def dsyQNode {F : Type} [Field F] [DecidableEq F] {n r : Nat}
    (P : BoundedDepthCircuit F (n + 1)) (a : Fin n → F) (f₀ c_neg_inv : F) (k : Nat)
    (yPts : Fin (r + 1) → F) (t_ℓ : F) (j : Fin (r + 1)) : BoundedDepthCircuit F n :=
  let terms := dsyQTerms P a f₀ c_neg_inv k yPts t_ℓ j
  if j.val = 1 then .sum ((1, .lin 1 0) :: terms) else .sum terms

private noncomputable def dsyBuildCircuit {F : Type} [Field F] [DecidableEq F] {n m r : Nat}
    (P : BoundedDepthCircuit F (n + 1)) (a : Fin n → F) (f₀ c_neg_inv : F) (k : Nat)
    (yPts : Fin (r + 1) → F) (tPts : Fin (2 * m * P.formalDegree + 1) → F) :
    BoundedDepthCircuit F n :=
  let monomCircuit (ℓ : Fin (2 * m * P.formalDegree + 1)) (e : Fin (r + 1) →₀ Nat) :
      BoundedDepthCircuit F n :=
    .prod ((List.finRange (r + 1)).flatMap fun j =>
      List.replicate (e j) (dsyQNode P a f₀ c_neg_inv k yPts (tPts ℓ) j))
  let allTerms : List (F × BoundedDepthCircuit F n) :=
    (List.finRange (2 * m * P.formalDegree + 1)).flatMap fun ℓ =>
      let w_t : F := ∑ u ∈ Finset.range (m + 1), (Lagrange.basis Finset.univ tPts ℓ).coeff u
      (dsyTreePoly F r m).support.toList.map fun e =>
        ((dsyTreePoly F r m).coeff e * w_t, monomCircuit ℓ e)
  .sum ((f₀, .lin 1 0) :: allTerms)

private theorem dsyBuildCircuit_depth_le {F : Type} [Field F] [DecidableEq F] {n m r : Nat}
    (P : BoundedDepthCircuit F (n + 1)) (a : Fin n → F) (f₀ c_neg_inv : F) (k : Nat)
    (yPts : Fin (r + 1) → F) (tPts : Fin (2 * m * P.formalDegree + 1) → F) :
    (dsyBuildCircuit P a f₀ c_neg_inv k yPts tPts).depth ≤ P.depth + 3 := by
  dsimp only [dsyBuildCircuit]
  refine BoundedDepthCircuit.sum_depth_le _ (P.depth + 2) ?_
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp'
  · simp [BoundedDepthCircuit.depth]
  · rw [List.mem_flatMap] at hp'
    rcases hp' with ⟨ℓ, _, hp''⟩
    rw [List.mem_map] at hp''
    rcases hp'' with ⟨e, _, rfl⟩
    refine BoundedDepthCircuit.prod_depth_le _ (P.depth + 1) ?_
    intro g hg
    rw [List.mem_flatMap] at hg
    rcases hg with ⟨j, _, hg'⟩
    have hg_eq : g = dsyQNode P a f₀ c_neg_inv k yPts (tPts ℓ) j :=
      List.mem_replicate.mp hg' |>.2
    subst hg_eq
    dsimp only [dsyQNode, dsyQTerms]
    split_ifs
    · refine BoundedDepthCircuit.sum_depth_le _ P.depth ?_
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht'
      · simp [BoundedDepthCircuit.depth]
      · rw [List.mem_map] at ht'; rcases ht' with ⟨q, _, rfl⟩; rw [BoundedDepthCircuit.substLin_depth]
    · refine BoundedDepthCircuit.sum_depth_le _ P.depth ?_
      intro t ht
      rw [List.mem_map] at ht; rcases ht with ⟨q, _, rfl⟩; rw [BoundedDepthCircuit.substLin_depth]

private theorem sum_finRange_eq {α : Type} [AddCommMonoid α] :
    ∀ (k : Nat) (g : Fin k → α), ((List.finRange k).map g).sum = ∑ i : Fin k, g i := by
  intro k g
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, Fin.sum_univ_succ]
    simp only [List.map_map, Function.comp_def, ih]

private theorem prod_finRange_eq {α : Type} [CommMonoid α] :
    ∀ (k : Nat) (g : Fin k → α), ((List.finRange k).map g).prod = ∏ i : Fin k, g i := by
  intro k g
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.finRange_succ, List.map_cons, List.prod_cons, Fin.prod_univ_succ]
    simp only [List.map_map, Function.comp_def, ih]

private theorem list_sum_attach_size {F α : Type} [CommSemiring F] {n : Nat}
    (l : List (α × BoundedDepthCircuit F n)) :
    (l.attach.map fun p => p.1.2.size).sum = (l.map fun p => p.2.size).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.attach_cons, List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
    rw [ih]

private theorem list_map_length_sum_le {α β : Type} (l : List α) (f : α → List β) (K : Nat)
    (hK : ∀ x ∈ l, (f x).length ≤ K) :
    (l.map fun x => (f x).length).sum ≤ l.length * K := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    rw [Nat.add_comm (tl.length * K) K]
    exact Nat.add_le_add (hK hd List.mem_cons_self)
      (ih fun x hx => hK x (List.mem_cons_of_mem hd hx))

private theorem dsyBuildCircuit_size_le {F : Type} [Field F] [DecidableEq F] {n m r : Nat}
    (P : BoundedDepthCircuit F (n + 1)) (a : Fin n → F) (f₀ c_neg_inv : F) (k : Nat)
    (yPts : Fin (r + 1) → F) (tPts : Fin (2 * m * P.formalDegree + 1) → F) :
    (dsyBuildCircuit P a f₀ c_neg_inv k yPts tPts).size ≤
      dsySizeBound P.size P.formalDegree m r := by
  dsimp only [dsyBuildCircuit, dsySizeBound]
  set S_q := (r + 1) * P.size + 2
  set S_m := 1 + 2 * m * S_q
  have hq_size : ∀ (ℓ : Fin (2 * m * P.formalDegree + 1)) (j : Fin (r + 1)),
      (dsyQNode P a f₀ c_neg_inv k yPts (tPts ℓ) j).size ≤ S_q := by
    intro ℓ j
    have hterms_len : (dsyQTerms P a f₀ c_neg_inv k yPts (tPts ℓ) j).length = r + 1 := by
      simp [dsyQTerms]
    have hterms_sum :
        ((dsyQTerms P a f₀ c_neg_inv k yPts (tPts ℓ) j).map fun p => p.2.size).sum =
          (r + 1) * P.size := by
      dsimp only [dsyQTerms]
      rw [List.map_map]
      simp only [Function.comp_def, BoundedDepthCircuit.substLin_size, List.map_const',
        List.length_finRange, List.sum_replicate, smul_eq_mul]
    dsimp only [dsyQNode]
    split_ifs
    · simp only [BoundedDepthCircuit.size, list_sum_attach_size, List.map_cons, List.sum_cons,
        hterms_sum, S_q]
      omega
    · simp only [BoundedDepthCircuit.size, list_sum_attach_size, hterms_sum, S_q]
      omega
  have hm_size : ∀ (ℓ : Fin (2 * m * P.formalDegree + 1)) (e : Fin (r + 1) →₀ Nat),
      e ∈ (dsyTreePoly F r m).support →
      (BoundedDepthCircuit.prod ((List.finRange (r + 1)).flatMap fun j =>
        List.replicate (e j) (dsyQNode P a f₀ c_neg_inv k yPts (tPts ℓ) j))).size ≤ S_m := by
    intro ℓ e he
    refine BoundedDepthCircuit.prod_size_le _ (2 * m) S_q ?_ ?_
    · rw [List.length_flatMap]
      simp only [List.map_map, Function.comp_def, List.length_replicate]
      have hsum_eq : (List.map e (List.finRange (r + 1))).sum = ∑ j : Fin (r + 1), e j :=
        sum_finRange_eq (r + 1) e
      rw [hsum_eq]
      exact dsyTreePoly_deg_le (F := F) r m he
    · intro g hg
      rw [List.mem_flatMap] at hg
      rcases hg with ⟨j, _, hg'⟩
      rw [(List.mem_replicate.mp hg').2]
      exact hq_size ℓ j
  let allTerms :=
    (List.finRange (2 * m * P.formalDegree + 1)).flatMap fun ℓ =>
      let w_t : F := ∑ u ∈ Finset.range (m + 1), (Lagrange.basis Finset.univ tPts ℓ).coeff u
      (dsyTreePoly F r m).support.toList.map fun e =>
        ((dsyTreePoly F r m).coeff e * w_t,
          BoundedDepthCircuit.prod ((List.finRange (r + 1)).flatMap fun j =>
            List.replicate (e j) (dsyQNode P a f₀ c_neg_inv k yPts (tPts ℓ) j)))
  change (BoundedDepthCircuit.sum ((f₀, BoundedDepthCircuit.lin 1 0) :: allTerms)).size ≤ _
  have hall_len : allTerms.length ≤ (2 * m * P.formalDegree + 1) * (m + 1) ^ r := by
    dsimp only [allTerms]
    rw [List.length_flatMap]
    have hcard : (dsyTreePoly F r m).support.toList.length ≤ (m + 1) ^ r := by
      rw [Finset.length_toList]
      exact dsyTreePoly_support_card_le F r m
    refine le_trans (list_map_length_sum_le (List.finRange (2 * m * P.formalDegree + 1))
      _ ((m + 1) ^ r) fun _ _ => by rw [List.length_map]; exact hcard) ?_
    simp [List.length_finRange]
  have hall_sum : (allTerms.map fun p => p.2.size).sum ≤ allTerms.length * S_m := by
    have hmem : ∀ p ∈ allTerms, p.2.size ≤ S_m := by
      intro p hp
      dsimp only [allTerms] at hp
      rw [List.mem_flatMap] at hp
      rcases hp with ⟨ℓ, _, hp'⟩
      rw [List.mem_map] at hp'
      rcases hp' with ⟨e, he, rfl⟩
      exact hm_size ℓ e (Finset.mem_toList.mp he)
    have haux : ∀ l : List (F × BoundedDepthCircuit F n),
        (∀ p ∈ l, p.2.size ≤ S_m) → (l.map fun p => p.2.size).sum ≤ l.length * S_m := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons hd tl ih =>
        intro hl
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        rw [Nat.add_comm (tl.length * S_m) S_m]
        exact Nat.add_le_add (hl hd List.mem_cons_self)
          (ih fun q hq => hl q (List.mem_cons_of_mem hd hq))
    exact haux allTerms hmem
  simp only [BoundedDepthCircuit.size, list_sum_attach_size, List.map_cons, List.sum_cons]
  have hmul : allTerms.length * S_m ≤ (2 * m * P.formalDegree + 1) * (m + 1) ^ r * S_m :=
    Nat.mul_le_mul_right S_m hall_len
  omega

private theorem finset_inj_family_exists {F : Type} (S : Finset F) (k : Nat) (hk : k ≤ S.card) :
    ∃ f : Fin k → F, Function.Injective f ∧ ∀ i, f i ∈ S := by
  classical
  let e : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let f : Fin k → F := fun i => (e.symm ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩).1
  refine ⟨f, ?_, fun i => (e.symm ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩).2⟩
  intro i j hij
  have hij' : e.symm ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ =
      e.symm ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ := Subtype.ext hij
  have hfin := Fin.ext_iff.mp (e.symm.injective hij')
  exact Fin.ext hfin

/-- **Main `DSY '09` Bounded-Depth Root Closure Theorem (`dsy_bounded_depth_root_closure`):**
Let `P : BoundedDepthCircuit F (n + 1)` (`P.toMvPoly ≠ 0`) have depth `d`, size `s`, formal degree
`D`, and `deg_y P ≤ r` (`1 ≤ r`). Suppose `f : MvPolynomial (Fin n) F` has `f.totalDegree ≤ m`
and satisfies `P(x, f(x)) = 0`. Under the Frobenius separability guard
`ringChar F = 0 ∨ r < ringChar F` and on any finite evaluation grid `S : Finset F` with
`r + 1 ≤ S.card`, `2 * m * D + 1 ≤ S.card`, and `D + r * m < S.card`, `f` has a
`BoundedDepthCircuit F n` `C_f` of depth `≤ d + 3` and size `≤ dsySizeBound s D m r`
(`poly(s, D, (m + 1)^r)`). -/
theorem dsy_bounded_depth_root_closure {F : Type} [Field F] [DecidableEq F] {n m r : Nat}
    (hchar : ringChar F = 0 ∨ r < ringChar F)
    (P : BoundedDepthCircuit F (n + 1)) (hP_ne : P.toMvPoly ≠ 0)
    (hPy_deg : (MvPolynomial.finSuccEquiv F n P.toMvPoly).natDegree ≤ r)
    {f : MvPolynomial (Fin n) F} (hf_deg : f.totalDegree ≤ m)
    (hroot : (MvPolynomial.finSuccEquiv F n P.toMvPoly).eval f = 0)
    (S : Finset F) (hSy : r + 1 ≤ S.card) (hSt : 2 * m * P.formalDegree + 1 ≤ S.card)
    (hSa : P.formalDegree + r * m < S.card) :
    ∃ C_f : BoundedDepthCircuit F n,
      C_f.toMvPoly = f ∧
      C_f.depth ≤ P.depth + 3 ∧
      C_f.size ≤ dsySizeBound P.size P.formalDegree m r := by
  classical
  let P_Y := MvPolynomial.finSuccEquiv F n P.toMvPoly
  have hPY_ne : P_Y ≠ 0 := by
    intro h0; exact hP_ne ((MvPolynomial.finSuccEquiv F n).injective (by simpa [P_Y] using h0))
  obtain ⟨k, hk_pos, hk_le, hQ_root, hQ_deriv, hQ_deg⟩ :=
    dsy_separable_derivative_exists hchar hPY_ne hPy_deg hroot
  let Q_Y := Polynomial.derivative^[k - 1] P_Y
  have hr_pos : 1 ≤ r := le_trans hk_pos hk_le
  let derivQ_at_f : MvPolynomial (Fin n) F := (Polynomial.derivative Q_Y).eval f
  have hderivQ_deg : derivQ_at_f.totalDegree ≤ P.formalDegree + r * m := by
    have hpoly_deg : (Polynomial.derivative Q_Y).natDegree ≤ r :=
      le_trans (Polynomial.natDegree_derivative_le (p := Q_Y)) (le_trans (Nat.sub_le _ 1) hQ_deg)
    dsimp only [derivQ_at_f]
    rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt hpoly_deg (Nat.lt_succ_self r))]
    refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
    refine Finset.sup_le fun j hj => ?_
    rw [Finset.mem_range] at hj
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    have hcoeff_deg : ((Polynomial.derivative Q_Y).coeff j).totalDegree ≤ P.formalDegree := by
      have hk_rew : Polynomial.derivative Q_Y = Polynomial.derivative^[k] P_Y := by
        rw [← Function.iterate_succ_apply' Polynomial.derivative (k - 1) P_Y,
          Nat.succ_eq_add_one, Nat.sub_add_cancel hk_pos]
      rw [hk_rew]
      exact le_trans (totalDegree_iterate_deriv_coeff_le P.toMvPoly k j) P.totalDegree_toMvPoly_le
    have hfpow_deg : (f ^ j).totalDegree ≤ r * m := by
      refine le_trans (MvPolynomial.totalDegree_pow _ _) ?_
      exact Nat.le_trans (Nat.mul_le_mul_left j hf_deg) (Nat.mul_le_mul_right m (by omega))
    exact Nat.add_le_add hcoeff_deg hfpow_deg
  obtain ⟨a, _, ha_nz⟩ := schwartz_zippel_nonzero_point_exists hQ_deriv hderivQ_deg hSa
  obtain ⟨yPts, hy_inj, _⟩ := finset_inj_family_exists S (r + 1) hSy
  obtain ⟨tPts, ht_inj, _⟩ := finset_inj_family_exists S (2 * m * P.formalDegree + 1) hSt
  let f₀ : F := f.eval a
  let c : F := derivQ_at_f.eval a
  have hc_nz : c ≠ 0 := ha_nz
  let c_neg_inv : F := -c⁻¹
  let Q_tilde : Polynomial (Polynomial (MvPolynomial (Fin n) F)) := Q_Y.map (tShiftHom a)
  let Q_shift : Polynomial (Polynomial (MvPolynomial (Fin n) F)) :=
    Q_tilde.comp (Polynomial.X + Polynomial.C (Polynomial.C (MvPolynomial.C f₀)))
  let z : Polynomial (MvPolynomial (Fin n) F) :=
    tShiftHom a f - Polynomial.C (MvPolynomial.C f₀)
  have hz0 : z.coeff 0 = 0 := by
    have hev0 : z.eval 0 = 0 := by
      simp [z, tShiftHom_eval_zero, f₀]
    rw [Polynomial.coeff_zero_eq_eval_zero]
    exact hev0
  have hz_deg : z.natDegree ≤ m := by
    dsimp only [z]
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (by simp))
    exact le_trans (tShiftHom_natDegree_le a f) hf_deg
  have hQ_shift_deg : Q_shift.natDegree ≤ r := by
    refine le_trans Polynomial.natDegree_comp_le ?_
    have hcomp_deg : (Polynomial.X + Polynomial.C (Polynomial.C (MvPolynomial.C f₀) :
        Polynomial (MvPolynomial (Fin n) F))).natDegree = 1 := by
      compute_degree!
    rw [hcomp_deg, mul_one]
    exact le_trans Polynomial.natDegree_map_le hQ_deg
  have hQ_shift_ev_z : Q_shift.eval z = 0 := by
    dsimp only [Q_shift]
    rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    have hadd : z + Polynomial.C (MvPolynomial.C f₀) = tShiftHom a f := by
      dsimp only [z]; ring
    rw [hadd]
    change (Q_Y.map (tShiftHom a)).eval (tShiftHom a f) = 0
    have hev_map : (Q_Y.map (tShiftHom a)).eval (tShiftHom a f) =
        tShiftHom a (Q_Y.eval f) := by
      rw [← Polynomial.eval₂_eq_eval_map]
      change Q_Y.eval₂ ((tShiftHom a).comp (RingHom.id _)) (tShiftHom a f) =
        tShiftHom a (Q_Y.eval₂ (RingHom.id _) f)
      exact (Polynomial.hom_eval₂ Q_Y (RingHom.id _) (tShiftHom a) f).symm
    rw [hev_map, hQ_root, map_zero]
  have hQ_shift_eq_sum :
      Q_shift.eval z = ∑ j : Fin (r + 1), Q_shift.coeff j.val * z ^ j.val := by
    rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt hQ_shift_deg (Nat.lt_succ_self r))]
    rw [Fin.sum_univ_eq_sum_range (fun j => Q_shift.coeff j * z ^ j) (r + 1)]
  let Q₀ : Polynomial (MvPolynomial (Fin n) F) :=
    Polynomial.C (MvPolynomial.C c_neg_inv) * Q_shift.coeff 0
  let R : Polynomial (MvPolynomial (Fin n) F) :=
    1 + Polynomial.C (MvPolynomial.C c_neg_inv) * Q_shift.coeff 1
  let Q_hi : Fin (r + 1) → Polynomial (MvPolynomial (Fin n) F) := fun j =>
    Polynomial.C (MvPolynomial.C c_neg_inv) * Q_shift.coeff j.val
  have hQ0_coeff0 : Q₀.coeff 0 = 0 := by
    have h0 : (Q_shift.coeff 0).coeff 0 = 0 := by
      have hsub := hQ_shift_ev_z
      have hev0 := congrArg (fun p : Polynomial (MvPolynomial (Fin n) F) => p.eval 0) hsub
      rw [hQ_shift_eq_sum] at hev0
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_zero, ← Polynomial.coeff_zero_eq_eval_zero] at hev0
      rw [Fin.sum_univ_succ] at hev0
      have htail0 : ∑ i : Fin r, (Q_shift.coeff i.succ.val).coeff 0 *
          (z.coeff 0) ^ i.succ.val = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [hz0, zero_pow (Nat.ne_of_gt i.succ_pos), mul_zero]
      simp only [Fin.val_zero, pow_zero, mul_one, htail0, add_zero] at hev0
      exact hev0
    dsimp only [Q₀]
    rw [Polynomial.coeff_C_mul, h0, mul_zero]
  have hQ_shift_deriv1 : Q_shift.coeff 1 =
      (Polynomial.derivative Q_tilde).eval (Polynomial.C (MvPolynomial.C f₀)) := by
    have hderiv_comp : Polynomial.derivative Q_shift =
        (Polynomial.derivative Q_tilde).comp
          (Polynomial.X + Polynomial.C (Polynomial.C (MvPolynomial.C f₀))) := by
      dsimp only [Q_shift]
      rw [Polynomial.derivative_comp]
      simp
    have hc1 := congrArg (fun p => p.eval 0) hderiv_comp
    rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      zero_add] at hc1
    have hc1' : (Polynomial.derivative Q_shift).eval 0 = Q_shift.coeff 1 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
      simp
    exact hc1'.symm.trans hc1
  have hR_coeff0 : R.coeff 0 = 0 := by
    have h1_ev : (Q_shift.coeff 1).coeff 0 = MvPolynomial.C c := by
      rw [Polynomial.coeff_zero_eq_eval_zero, hQ_shift_deriv1]
      have hdt : Polynomial.derivative Q_tilde = (Polynomial.derivative Q_Y).map (tShiftHom a) := by
        dsimp only [Q_tilde]
        exact Polynomial.derivative_map Q_Y (tShiftHom a)
      rw [hdt, ← Polynomial.eval₂_eq_eval_map]
      have hcomm : (Polynomial.derivative Q_Y).eval₂ (tShiftHom a) (Polynomial.C (MvPolynomial.C f₀)) =
          tShiftHom a ((Polynomial.derivative Q_Y).eval (MvPolynomial.C f₀)) := by
        induction (Polynomial.derivative Q_Y) using Polynomial.induction_on with
        | C p => simp [Polynomial.eval₂_C, Polynomial.eval_C]
        | add p q ihp ihq => simp only [Polynomial.eval₂_add, Polynomial.eval_add, map_add, ihp, ihq]
        | monomial n' p =>
          simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X,
            Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
            map_mul, map_pow]
          have hbase : Polynomial.C (MvPolynomial.C f₀) = tShiftHom a (MvPolynomial.C f₀) := by
            simp only [tShiftHom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, RingHom.comp_apply]
          rw [hbase]
      rw [hcomm]
      have hev0_eq : ∀ U : Polynomial (MvPolynomial (Fin n) F),
          (tShiftHom a (U.eval (MvPolynomial.C f₀))).eval 0 =
            MvPolynomial.C ((U.eval f).eval a) := by
        intro U
        rw [tShiftHom_eval_zero]
        congr 1
        have heval_a : MvPolynomial.eval a (U.eval (MvPolynomial.C f₀)) =
            MvPolynomial.eval a (U.eval f) := by
          induction U using Polynomial.induction_on with
          | C p => simp
          | add p q ihp ihq => simp [Polynomial.eval_add, map_add, ihp, ihq]
          | monomial n' p =>
            simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
              Polynomial.eval_X, map_mul, map_pow, MvPolynomial.eval_C, f₀]
        exact heval_a
      exact hev0_eq (Polynomial.derivative Q_Y)
    dsimp only [R]
    rw [Polynomial.coeff_add, Polynomial.coeff_one_zero, Polynomial.coeff_C_mul, h1_ev]
    simp only [← MvPolynomial.C_mul, c_neg_inv, neg_mul, inv_mul_cancel₀ hc_nz, map_neg, map_one,
      add_neg_cancel]
  have htree_eq : Q₀ + (-1 + R) * z +
      ∑ j : Fin (r + 1), (if 2 ≤ j.val then Q_hi j * z ^ j.val else 0) = 0 := by
    have hleft : Q₀ + (-1 + R) * z +
        ∑ j : Fin (r + 1), (if 2 ≤ j.val then Q_hi j * z ^ j.val else 0) =
        Polynomial.C (MvPolynomial.C c_neg_inv) *
          ∑ j : Fin (r + 1), Q_shift.coeff j.val * z ^ j.val := by
      have h1 : (-1 + R) * z = (Polynomial.C (MvPolynomial.C c_neg_inv) * Q_shift.coeff 1) * z := by
        dsimp only [R]; ring
      rw [h1, Finset.mul_sum]
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨r', hr'⟩
      subst hr'
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, Nat.reduceLeDiff, ↓reduceIte, pow_zero, mul_one,
        pow_one, Q₀, Q_hi, zero_add]
      have hassoc :
          (∑ x : Fin r', Polynomial.C (MvPolynomial.C c_neg_inv) *
            Q_shift.coeff (x.val + 1 + 1) * z ^ (x.val + 1 + 1)) =
          ∑ x : Fin r', Polynomial.C (MvPolynomial.C c_neg_inv) *
            (Q_shift.coeff (x.val + 1 + 1) * z ^ (x.val + 1 + 1)) :=
        Finset.sum_congr rfl fun x _ => mul_assoc _ _ _
      rw [hassoc]
      ring
    rw [hleft, ← hQ_shift_eq_sum, hQ_shift_ev_z, mul_zero]
  let ev : Fin (r + 1) → Polynomial (MvPolynomial (Fin n) F) := fun j =>
    if j.val = 0 then Q₀ else if j.val = 1 then R else Q_hi j
  let Φ := MvPolynomial.eval₂ (Polynomial.C.comp MvPolynomial.C) ev (dsyTreePoly F r m)
  have htree_coeff : ∀ u : Nat, u ≤ m → z.coeff u = Φ.coeff u :=
    dsyTreePoly_eval_mod_t hr_pos Q₀ R Q_hi z hQ0_coeff0 hR_coeff0 hz0 htree_eq
  have hQ_shift_comp_eq :
      Q_shift = (Q_Y.comp (Polynomial.X + Polynomial.C (MvPolynomial.C f₀))).map (tShiftHom a) := by
    dsimp only [Q_shift, Q_tilde]
    have hmapX :
        (Polynomial.X + Polynomial.C (MvPolynomial.C f₀)).map (tShiftHom a) =
          Polynomial.X + Polynomial.C (Polynomial.C (MvPolynomial.C f₀)) := by
      simp [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, tShiftHom]
    rw [← hmapX, ← Polynomial.map_comp]
  have hQ_comp_coeff_deg : ∀ j : Nat,
      ((Q_Y.comp (Polynomial.X + Polynomial.C (MvPolynomial.C f₀))).coeff j).totalDegree ≤
        P.formalDegree := by
    intro j
    have hU_eq : Q_Y = ∑ i ∈ Finset.range (Q_Y.natDegree + 1),
        Polynomial.C (Q_Y.coeff i) * Polynomial.X ^ i := by
      refine Polynomial.ext fun d => ?_
      rw [Polynomial.finsetSum_coeff]
      by_cases hd : d < Q_Y.natDegree + 1
      · rw [Finset.sum_eq_single d]
        · simp
        · intro i _ hne; simp [Polynomial.coeff_C_mul_X_pow, hne.symm]
        · intro hnot; exact absurd (Finset.mem_range.mpr hd) hnot
      · have hd_gt : Q_Y.natDegree < d := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hd_gt]
        symm
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [Finset.mem_range] at hi
        simp [Polynomial.coeff_C_mul_X_pow, show d ≠ i by omega]
    conv_lhs => rw [hU_eq]
    rw [Polynomial.sum_comp, Polynomial.finsetSum_coeff]
    refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
    refine Finset.sup_le fun i _ => ?_
    rw [Polynomial.C_mul_comp, Polynomial.X_pow_comp, Polynomial.coeff_C_mul]
    have hmap_pow :
        (((Polynomial.X + Polynomial.C (MvPolynomial.C (R := F) (σ := Fin n) f₀)) ^ i).coeff j) =
          MvPolynomial.C (((Polynomial.X + Polynomial.C f₀) ^ i).coeff j) := by
      have hmapX :
          (Polynomial.X + Polynomial.C f₀).map (MvPolynomial.C (R := F) (σ := Fin n)) =
            Polynomial.X + Polynomial.C (MvPolynomial.C f₀) := by
        simp [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
      rw [← hmapX, ← Polynomial.map_pow, Polynomial.coeff_map]
    rw [hmap_pow, mul_comm]
    refine le_trans (le_trans (MvPolynomial.totalDegree_mul _ _)
      (by rw [MvPolynomial.totalDegree_C, zero_add])) ?_
    have hk_rew : Q_Y = Polynomial.derivative^[k - 1] P_Y := rfl
    rw [hk_rew]
    exact le_trans (totalDegree_iterate_deriv_coeff_le P.toMvPoly (k - 1) i) P.totalDegree_toMvPoly_le
  have hQ_shift_tdeg : ∀ j : Nat, (Q_shift.coeff j).natDegree ≤ P.formalDegree := by
    intro j
    rw [hQ_shift_comp_eq, Polynomial.coeff_map]
    exact le_trans (tShiftHom_natDegree_le a _) (hQ_comp_coeff_deg j)
  have hev_tdeg : ∀ j : Fin (r + 1), (ev j).natDegree ≤ P.formalDegree := by
    intro j
    dsimp only [ev]
    split_ifs
    · dsimp only [Q₀]
      exact (Polynomial.natDegree_C_mul_le (MvPolynomial.C c_neg_inv) _).trans (hQ_shift_tdeg 0)
    · dsimp only [R]
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
      exact (Polynomial.natDegree_C_mul_le (MvPolynomial.C c_neg_inv) _).trans (hQ_shift_tdeg 1)
    · dsimp only [Q_hi]
      exact (Polynomial.natDegree_C_mul_le (MvPolynomial.C c_neg_inv) _).trans (hQ_shift_tdeg j.val)
  have hΦ_tdeg : Φ.natDegree ≤ 2 * m * P.formalDegree := by
    dsimp only [Φ]
    rw [(dsyTreePoly F r m).as_sum, MvPolynomial.eval₂_sum]
    refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
    refine Finset.sup_le fun e he => ?_
    simp only [Function.comp_def]
    rw [MvPolynomial.eval₂_monomial]
    simp only [RingHom.comp_apply]
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
    calc (∑ j : Fin (r + 1), ((ev j) ^ e j).natDegree)
        ≤ ∑ j : Fin (r + 1), e j * (ev j).natDegree := by
          refine Finset.sum_le_sum fun j _ => Polynomial.natDegree_pow_le
      _ ≤ ∑ j : Fin (r + 1), e j * P.formalDegree := by
          refine Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (hev_tdeg j)
      _ = (∑ j : Fin (r + 1), e j) * P.formalDegree := (Finset.sum_mul _ _ _).symm
      _ ≤ (2 * m) * P.formalDegree := Nat.mul_le_mul_right _ (dsyTreePoly_deg_le (F := F) r m he)
  let C_f := dsyBuildCircuit P a f₀ c_neg_inv k yPts tPts
  have hqNode_eval : ∀ (ℓ : Fin (2 * m * P.formalDegree + 1)) (j : Fin (r + 1)),
      (BoundedDepthCircuit.sum (dsyQTerms P a f₀ c_neg_inv k yPts (tPts ℓ) j)).toMvPoly =
      (Polynomial.C (MvPolynomial.C c_neg_inv) * Q_shift.coeff j.val).eval
        (MvPolynomial.C (tPts ℓ)) := by
    intro ℓ j
    dsimp only [dsyQTerms]
    simp only [BoundedDepthCircuit.toMvPoly_sum, List.map_map, Function.comp_def]
    rw [sum_finRange_eq]
    have hsub_eq : ∀ q : Fin (r + 1),
        (P.substLin (tPts ℓ) (fun i => a i - tPts ℓ * a i) (yPts q)).toMvPoly =
          (tShiftHom a (P_Y.eval (MvPolynomial.C (yPts q)))).eval (MvPolynomial.C (tPts ℓ)) := by
      intro q
      rw [BoundedDepthCircuit.substLin_toMvPoly]
      exact (eval_finSuccEquiv_C P.toMvPoly (tPts ℓ) a (yPts q)).symm
    have hlag := mvPoly_poly_lagrange_y_extract P_Y hPy_deg yPts hy_inj (k - 1) f₀ j.val
    have hlag_shift := congrArg (tShiftHom a) hlag
    have hleft_shift : tShiftHom a
        (((Polynomial.derivative^[k - 1] P_Y).comp
          (Polynomial.X + Polynomial.C (MvPolynomial.C f₀))).coeff j.val) =
        Q_shift.coeff j.val := by
      rw [hQ_shift_comp_eq, Polynomial.coeff_map]
    rw [hleft_shift, map_sum] at hlag_shift
    have hlag_ev := congrArg (fun p : Polynomial (MvPolynomial (Fin n) F) =>
      p.eval (MvPolynomial.C (tPts ℓ))) hlag_shift
    rw [Polynomial.eval_finsetSum] at hlag_ev
    have hterm_ev : ∀ q : Fin (r + 1),
        MvPolynomial.C (c_neg_inv *
          ((Polynomial.derivative^[k - 1] (Lagrange.basis Finset.univ yPts q)).comp
            (Polynomial.X + Polynomial.C f₀)).coeff j.val) *
          (P.substLin (tPts ℓ) (fun i => a i - tPts ℓ * a i) (yPts q)).toMvPoly =
        MvPolynomial.C c_neg_inv *
          ((tShiftHom a
            (MvPolynomial.C (((Polynomial.derivative^[k - 1]
              (Lagrange.basis Finset.univ yPts q)).comp
                (Polynomial.X + Polynomial.C f₀)).coeff j.val) *
              P_Y.eval (MvPolynomial.C (yPts q)))).eval (MvPolynomial.C (tPts ℓ))) := by
      intro q
      conv_rhs => rw [map_mul, Polynomial.eval_mul]
      rw [hsub_eq q]
      have hc_t : tShiftHom a (MvPolynomial.C (((Polynomial.derivative^[k - 1]
          (Lagrange.basis Finset.univ yPts q)).comp
            (Polynomial.X + Polynomial.C f₀)).coeff j.val)) =
          Polynomial.C (MvPolynomial.C (((Polynomial.derivative^[k - 1]
            (Lagrange.basis Finset.univ yPts q)).comp
              (Polynomial.X + Polynomial.C f₀)).coeff j.val)) := by
        simp [tShiftHom]
      rw [hc_t, Polynomial.eval_C, map_mul, mul_assoc]
    rw [Finset.sum_congr rfl fun q _ => hterm_ev q, ← Finset.mul_sum, ← hlag_ev]
    have hm := Polynomial.eval_mul (p := Polynomial.C (MvPolynomial.C c_neg_inv))
      (q := Q_shift.coeff j.val) (x := MvPolynomial.C (tPts ℓ))
    rw [Polynomial.eval_C] at hm
    exact hm.symm
  have hev_eq_qNode : ∀ (ℓ : Fin (2 * m * P.formalDegree + 1)) (j : Fin (r + 1)),
      (dsyQNode P a f₀ c_neg_inv k yPts (tPts ℓ) j).toMvPoly =
      (ev j).eval (MvPolynomial.C (tPts ℓ)) := by
    intro ℓ j
    dsimp only [dsyQNode]
    by_cases hj1 : j.val = 1
    · simp only [hj1, ↓reduceIte, Nat.one_ne_zero, ev, R]
      rw [BoundedDepthCircuit.toMvPoly_sum, List.map_cons, List.sum_cons]
      have hlin1 : (BoundedDepthCircuit.lin (F := F) (n := n) 1 0).toMvPoly = 1 := by
        simp [BoundedDepthCircuit.toMvPoly_lin]
      rw [MvPolynomial.C_1, one_mul, hlin1, Polynomial.eval_add, Polynomial.eval_one]
      have hrest := hqNode_eval ℓ j
      rw [BoundedDepthCircuit.toMvPoly_sum] at hrest
      rw [hj1] at hrest
      simp only [dsyQTerms, List.map_map, Function.comp_def] at hrest ⊢
      rw [hrest]
    · by_cases hj0 : j.val = 0
      · simp only [hj1, ↓reduceIte, hj0, ev, Q₀]
        have hrest := hqNode_eval ℓ j
        rw [hj0] at hrest
        exact hrest
      · simp only [hj1, ↓reduceIte, hj0, ev, Q_hi]
        exact hqNode_eval ℓ j
  have hΦ_eval : ∀ ℓ : Fin (2 * m * P.formalDegree + 1),
      Φ.eval (MvPolynomial.C (tPts ℓ)) =
        ∑ e ∈ (dsyTreePoly F r m).support,
          MvPolynomial.C ((dsyTreePoly F r m).coeff e) *
            (BoundedDepthCircuit.prod ((List.finRange (r + 1)).flatMap fun j =>
              List.replicate (e j) (dsyQNode P a f₀ c_neg_inv k yPts (tPts ℓ) j))).toMvPoly := by
    intro ℓ
    dsimp only [Φ]
    conv_lhs => rw [(dsyTreePoly F r m).as_sum, MvPolynomial.eval₂_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [MvPolynomial.eval₂_monomial, RingHom.comp_apply, Polynomial.eval_mul, Polynomial.eval_C,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Polynomial.eval_prod]
    congr 1
    rw [BoundedDepthCircuit.toMvPoly_prod, List.map_flatMap]
    have hprod_flat :
        ((List.finRange (r + 1)).flatMap fun j =>
          (List.replicate (e j) (dsyQNode P a f₀ c_neg_inv k yPts (tPts ℓ) j)).map
            BoundedDepthCircuit.toMvPoly).prod =
        ((List.finRange (r + 1)).map fun j =>
          ((ev j).eval (MvPolynomial.C (tPts ℓ))) ^ e j).prod := by
      have hflat_prod : ∀ {α : Type} (l : List α) (g : α → List (MvPolynomial (Fin n) F)),
          (l.flatMap g).prod = (l.map fun x => (g x).prod).prod := by
        intro α l g
        induction l with
        | nil => simp
        | cons hd tl ih => simp [List.flatMap_cons, List.prod_append, ih]
      rw [hflat_prod]
      congr 1
      refine List.map_congr_left fun j _ => ?_
      rw [List.map_replicate, List.prod_replicate, hev_eq_qNode ℓ j]
    rw [hprod_flat, prod_finRange_eq]
    exact (Finset.prod_congr rfl fun j _ => by rw [Polynomial.eval_pow]).symm
  have hCf_eq : C_f.toMvPoly = f := by
    have hz1 : z.eval 1 = ∑ u ∈ Finset.range (m + 1), z.coeff u := by
      have hz_sum : z = ∑ u ∈ Finset.range (m + 1),
          Polynomial.C (z.coeff u) * Polynomial.X ^ u := by
        refine Polynomial.ext fun d => ?_
        rw [Polynomial.finsetSum_coeff]
        by_cases hd : d < m + 1
        · rw [Finset.sum_eq_single d]
          · simp
          · intro i _ hne; simp [Polynomial.coeff_C_mul_X_pow, hne.symm]
          · intro hnot; exact absurd (Finset.mem_range.mpr hd) hnot
        · have hd_gt : z.natDegree < d := by omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hd_gt]
          symm
          refine Finset.sum_eq_zero fun i hi => ?_
          rw [Finset.mem_range] at hi
          simp [Polynomial.coeff_C_mul_X_pow, show d ≠ i by omega]
      conv_lhs => rw [hz_sum]
      simp [Polynomial.eval_finsetSum]
    have hcoeff_sum : ∑ u ∈ Finset.range (m + 1), z.coeff u =
        ∑ ℓ : Fin (2 * m * P.formalDegree + 1),
          MvPolynomial.C
            (∑ u ∈ Finset.range (m + 1), (Lagrange.basis Finset.univ tPts ℓ).coeff u) *
            Φ.eval (MvPolynomial.C (tPts ℓ)) := by
      calc ∑ u ∈ Finset.range (m + 1), z.coeff u
          = ∑ u ∈ Finset.range (m + 1), Φ.coeff u := by
            refine Finset.sum_congr rfl fun u hu => ?_
            exact htree_coeff u (Nat.lt_succ_iff.mp (Finset.mem_range.mp hu))
        _ = ∑ u ∈ Finset.range (m + 1), ∑ ℓ : Fin (2 * m * P.formalDegree + 1),
              MvPolynomial.C ((Lagrange.basis Finset.univ tPts ℓ).coeff u) *
                Φ.eval (MvPolynomial.C (tPts ℓ)) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            exact mvPoly_poly_lagrange_t_extract Φ hΦ_tdeg tPts ht_inj u
        _ = ∑ ℓ : Fin (2 * m * P.formalDegree + 1), ∑ u ∈ Finset.range (m + 1),
              MvPolynomial.C ((Lagrange.basis Finset.univ tPts ℓ).coeff u) *
                Φ.eval (MvPolynomial.C (tPts ℓ)) := Finset.sum_comm
        _ = ∑ ℓ : Fin (2 * m * P.formalDegree + 1),
              MvPolynomial.C
                (∑ u ∈ Finset.range (m + 1), (Lagrange.basis Finset.univ tPts ℓ).coeff u) *
                Φ.eval (MvPolynomial.C (tPts ℓ)) := by
            refine Finset.sum_congr rfl fun ℓ _ => ?_
            rw [← Finset.sum_mul, ← map_sum]
    have hCf_unfold : C_f.toMvPoly = MvPolynomial.C f₀ +
        ∑ ℓ : Fin (2 * m * P.formalDegree + 1),
          MvPolynomial.C
            (∑ u ∈ Finset.range (m + 1), (Lagrange.basis Finset.univ tPts ℓ).coeff u) *
            Φ.eval (MvPolynomial.C (tPts ℓ)) := by
      dsimp only [C_f, dsyBuildCircuit]
      rw [BoundedDepthCircuit.toMvPoly_sum, List.map_cons, List.sum_cons]
      have hlin1 : (BoundedDepthCircuit.lin (F := F) (n := n) 1 0).toMvPoly = 1 := by
        simp [BoundedDepthCircuit.toMvPoly_lin]
      rw [hlin1, mul_one]
      congr 1
      have hflat_sum : ∀ {α : Type} (l : List α) (g : α → List (MvPolynomial (Fin n) F)),
          (l.flatMap g).sum = (l.map fun x => (g x).sum).sum := by
        intro α l g
        induction l with
        | nil => simp
        | cons hd tl ih => simp [List.flatMap_cons, List.sum_append, ih]
      rw [List.map_flatMap, hflat_sum, sum_finRange_eq]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [List.map_map]
      simp only [Function.comp_def, MvPolynomial.C_mul]
      have hlist_eq :
          ((dsyTreePoly F r m).support.toList.map fun e =>
            MvPolynomial.C ((dsyTreePoly F r m).coeff e) *
              MvPolynomial.C (∑ u ∈ Finset.range (m + 1),
                (Lagrange.basis Finset.univ tPts ℓ).coeff u) *
              (BoundedDepthCircuit.prod ((List.finRange (r + 1)).flatMap fun j =>
                List.replicate (e j) (dsyQNode P a f₀ c_neg_inv k yPts (tPts ℓ) j))).toMvPoly).sum =
          MvPolynomial.C (∑ u ∈ Finset.range (m + 1),
            (Lagrange.basis Finset.univ tPts ℓ).coeff u) *
            Φ.eval (MvPolynomial.C (tPts ℓ)) := by
        rw [hΦ_eval ℓ, Finset.mul_sum, ← Finset.sum_map_toList (dsyTreePoly F r m).support]
        congr 1
        refine List.map_congr_left fun e _ => by ring
      convert hlist_eq using 2
    rw [hCf_unfold, ← hcoeff_sum, ← hz1]
    dsimp only [z]
    rw [Polynomial.eval_sub, Polynomial.eval_C, tShiftHom_eval_one]
    ring
  exact ⟨C_f, hCf_eq, dsyBuildCircuit_depth_le _ _ _ _ _ _ _,
    dsyBuildCircuit_size_le _ _ _ _ _ _ _⟩

/-- Characteristic-`max m r` formulation of `DSY '09` root closure (`r ≤ m` corollary):
if `r ≤ m` and `ringChar F = 0 ∨ m < ringChar F`, then `dsy_bounded_depth_root_closure`
applies directly. -/
theorem dsy_bounded_depth_root_closure_of_le {F : Type} [Field F] [DecidableEq F] {n m r : Nat}
    (hchar : ringChar F = 0 ∨ m < ringChar F) (hrm : r ≤ m)
    (P : BoundedDepthCircuit F (n + 1)) (hP_ne : P.toMvPoly ≠ 0)
    (hPy_deg : (MvPolynomial.finSuccEquiv F n P.toMvPoly).natDegree ≤ r)
    {f : MvPolynomial (Fin n) F} (hf_deg : f.totalDegree ≤ m)
    (hroot : (MvPolynomial.finSuccEquiv F n P.toMvPoly).eval f = 0)
    (S : Finset F) (hSy : r + 1 ≤ S.card) (hSt : 2 * m * P.formalDegree + 1 ≤ S.card)
    (hSa : P.formalDegree + r * m < S.card) :
    ∃ C_f : BoundedDepthCircuit F n,
      C_f.toMvPoly = f ∧
      C_f.depth ≤ P.depth + 3 ∧
      C_f.size ≤ dsySizeBound P.size P.formalDegree m r :=
  dsy_bounded_depth_root_closure
    (hchar.elim Or.inl (fun hm => Or.inr (lt_of_le_of_lt hrm hm)))
    P hP_ne hPy_deg hf_deg hroot S hSy hSt hSa

/-- Characteristic-zero specialization of `dsy_bounded_depth_root_closure`. -/
theorem dsy_bounded_depth_root_closure_charZero {F : Type} [Field F] [CharZero F] [DecidableEq F]
    {n m r : Nat}
    (P : BoundedDepthCircuit F (n + 1)) (hP_ne : P.toMvPoly ≠ 0)
    (hPy_deg : (MvPolynomial.finSuccEquiv F n P.toMvPoly).natDegree ≤ r)
    {f : MvPolynomial (Fin n) F} (hf_deg : f.totalDegree ≤ m)
    (hroot : (MvPolynomial.finSuccEquiv F n P.toMvPoly).eval f = 0)
    (S : Finset F) (hSy : r + 1 ≤ S.card) (hSt : 2 * m * P.formalDegree + 1 ≤ S.card)
    (hSa : P.formalDegree + r * m < S.card) :
    ∃ C_f : BoundedDepthCircuit F n,
      C_f.toMvPoly = f ∧
      C_f.depth ≤ P.depth + 3 ∧
      C_f.size ≤ dsySizeBound P.size P.formalDegree m r :=
  dsy_bounded_depth_root_closure (Or.inl ringChar.eq_zero)
    P hP_ne hPy_deg hf_deg hroot S hSy hSt hSa

/-- **DSY '09 Characteristic-2 Frobenius Counterexample (`dsy_char2_frobenius_counterexample`):**
Over `ZMod 2`, the depth-2 polynomial `P(x, y) = y^2 - (1 + x)` has identically zero `y`-derivative
(`∂_y P = 0`) and admits no polynomial root `f ∈ (ZMod 2)[x]`; furthermore, for `P_sq = y^2 - (1+x)^2`,
`f = 1 + x` is a root of degree `m = 1` yet `∂_y P_sq = 0`, showing why `char(F) = 0 ∨ char(F) > m`
(and `> r`) is strictly necessary. -/
theorem dsy_char2_frobenius_counterexample :
    let x : MvPolynomial (Fin 1) (ZMod 2) := MvPolynomial.X 0
    let P : Polynomial (MvPolynomial (Fin 1) (ZMod 2)) := Polynomial.X ^ 2 - Polynomial.C (1 + x)
    let P_sq : Polynomial (MvPolynomial (Fin 1) (ZMod 2)) :=
      Polynomial.X ^ 2 - Polynomial.C ((1 + x) ^ 2)
    Polynomial.derivative P = 0 ∧
    (¬ ∃ f : MvPolynomial (Fin 1) (ZMod 2), P.eval f = 0) ∧
    P_sq.eval (1 + x) = 0 ∧
    Polynomial.derivative P_sq = 0 := by
  intro x P P_sq
  have h2_mv : (2 : MvPolynomial (Fin 1) (ZMod 2)) = 0 := by
    have hz : ((2 : Nat) : ZMod 2) = 0 := by decide
    change ((2 : Nat) : MvPolynomial (Fin 1) (ZMod 2)) = 0
    rw [← map_natCast (MvPolynomial.C (R := ZMod 2) (σ := Fin 1)) 2, hz, map_zero]
  have hd1 : Polynomial.derivative P = 0 := by
    dsimp only [P]
    rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C, sub_zero]
    simp only [Nat.cast_ofNat, h2_mv, Polynomial.C_0, zero_mul]
  have hd2 : Polynomial.derivative P_sq = 0 := by
    dsimp only [P_sq]
    rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C, sub_zero]
    simp only [Nat.cast_ofNat, h2_mv, Polynomial.C_0, zero_mul]
  have hev : P_sq.eval (1 + x) = 0 := by
    dsimp only [P_sq]
    simp
  have hnoroot : ¬ ∃ f : MvPolynomial (Fin 1) (ZMod 2), P.eval f = 0 := by
    rintro ⟨f, hf⟩
    dsimp only [P] at hf
    simp only [Polynomial.eval_sub, Polynomial.eval_X_pow, Polynomial.eval_C, sub_eq_zero] at hf
    have hcoeff := congrArg (fun p : MvPolynomial (Fin 1) (ZMod 2) =>
      p.coeff (Finsupp.single 0 1)) hf
    have hlhs : (f ^ 2).coeff (Finsupp.single 0 1) = 0 := by
      rw [sq, MvPolynomial.coeff_mul]
      have hanti : Finset.antidiagonal (Finsupp.single (0 : Fin 1) 1) =
          {(0, Finsupp.single 0 1), (Finsupp.single 0 1, 0)} := by
        ext ⟨a, b⟩
        simp only [Finset.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
        constructor
        · intro hab
          have h0 : a 0 + b 0 = 1 := by
            have := congrArg (fun m : Fin 1 →₀ Nat => m 0) hab
            simpa using this
          have ha_or : a 0 = 0 ∨ a 0 = 1 := by omega
          rcases ha_or with ha0 | ha1
          · left
            refine ⟨?_, ?_⟩
            · exact Finsupp.ext fun i => by fin_cases i; exact ha0
            · exact Finsupp.ext fun i => by fin_cases i; simp; omega
          · right
            refine ⟨?_, ?_⟩
            · exact Finsupp.ext fun i => by fin_cases i; simp; exact ha1
            · exact Finsupp.ext fun i => by fin_cases i; simp; omega
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
      rw [hanti, Finset.sum_pair]
      · have hmul : f.coeff 0 * f.coeff (Finsupp.single 0 1) +
            f.coeff (Finsupp.single 0 1) * f.coeff 0 =
            (2 : ZMod 2) * (f.coeff 0 * f.coeff (Finsupp.single 0 1)) := by ring
        rw [hmul]
        have hz : (2 : ZMod 2) = 0 := by decide
        rw [hz, zero_mul]
      · intro h0
        have := congrArg (fun p => p.1 0) h0
        simp at this
    have hrhs : (1 + x).coeff (Finsupp.single 0 1) = (1 : ZMod 2) := by
      dsimp only [x]
      have hadd : (1 + MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)).coeff (Finsupp.single 0 1) =
          (1 : MvPolynomial (Fin 1) (ZMod 2)).coeff (Finsupp.single 0 1) +
            (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)).coeff (Finsupp.single 0 1) := by
        rw [AddMonoidAlgebra.coeff_add]; rfl
      have h1 : (1 : MvPolynomial (Fin 1) (ZMod 2)).coeff (Finsupp.single 0 1) = 0 := by
        rw [← MvPolynomial.C_1, MvPolynomial.coeff_C]
        split_ifs with h
        · have := congrArg (fun m : Fin 1 →₀ Nat => m 0) h
          simp at this
        · rfl
      have h2' : (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)).coeff (Finsupp.single 0 1) = 1 := by
        rw [MvPolynomial.coeff_X]
        simp
      rw [hadd, h1, h2', zero_add]
    rw [hlhs, hrhs] at hcoeff
    exact absurd hcoeff (by decide)
  exact ⟨hd1, hnoroot, hev, hd2⟩

end DSYBoundedDepthRootClosure

/-! ## Section 3: `KT '90` Black-Box Multivariate Factoring & GCD -/

section KT90BlackBoxFactoring

/-- 1D line restriction `s ↦ P(a + s • b)` in `F[s]`. -/
noncomputable def lineRestrict {F : Type} [CommRing F] {n : Nat}
    (a b : Fin n → F) : MvPolynomial (Fin n) F →+* Polynomial F :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X)

/-- Evaluation of `lineRestrict a b P` at `s : F` equals `P(a + s • b)`. -/
theorem lineRestrict_eval {F : Type} [CommRing F] {n : Nat}
    (a b : Fin n → F) (P : MvPolynomial (Fin n) F) (s : F) :
    (lineRestrict a b P).eval s = MvPolynomial.eval (fun i => a i + b i * s) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [lineRestrict]
  | add p q ihp ihq => simp [map_add, Polynomial.eval_add, ihp, ihq]
  | mul_X p i ih =>
    simp only [lineRestrict, map_mul, Polynomial.eval_mul, MvPolynomial.coe_eval₂Hom,
      MvPolynomial.eval₂_X, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
      MvPolynomial.eval_mul, MvPolynomial.eval_X] at ih ⊢
    rw [ih]

/-- 2D affine plane query point `(1 - t) a + t x + s b = a + s b + t (x - a)`. -/
def planeEvalPoint {F : Type} [CommRing F] {n : Nat}
    (a b x : Fin n → F) (t s : F) : Fin n → F :=
  fun i => a i + b i * s + (x i - a i) * t

/-- 2D plane restriction `(t, s) ↦ P(a + s b + t (x - a))` in `F[s][t]`. -/
noncomputable def planeRestrict {F : Type} [CommRing F] {n : Nat}
    (a b x : Fin n → F) : MvPolynomial (Fin n) F →+* Polynomial (Polynomial F) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
    (fun i => Polynomial.C (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X) +
      Polynomial.C (Polynomial.C (x i - a i)) * Polynomial.X)

/-- At `t = 0`, `planeRestrict a b x P` specializes to `lineRestrict a b P`. -/
theorem planeRestrict_eval_zero {F : Type} [CommRing F] {n : Nat}
    (a b x : Fin n → F) (P : MvPolynomial (Fin n) F) :
    (planeRestrict a b x P).eval 0 = lineRestrict a b P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [planeRestrict, lineRestrict]
  | add p q ihp ihq => simp [map_add, Polynomial.eval_add, ihp, ihq]
  | mul_X p i ih =>
    simp only [planeRestrict, lineRestrict, map_mul, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X,
      Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
      mul_zero, add_zero] at ih ⊢
    rw [ih]

/-- Evaluating `planeRestrict a b x P` at `t` and `s` equals `P(planeEvalPoint a b x t s)`. -/
theorem planeRestrict_eval_eval {F : Type} [CommRing F] {n : Nat}
    (a b x : Fin n → F) (P : MvPolynomial (Fin n) F) (t s : F) :
    ((planeRestrict a b x P).eval (Polynomial.C t)).eval s =
      MvPolynomial.eval (planeEvalPoint a b x t s) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [planeRestrict]
  | add p q ihp ihq => simp [map_add, Polynomial.eval_add, ihp, ihq]
  | mul_X p i ih =>
    simp only [planeRestrict, map_mul, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X,
      Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
      MvPolynomial.eval_mul, MvPolynomial.eval_X, planeEvalPoint] at ih ⊢
    rw [ih]

/-- At `t = 1, s = 0`, `planeRestrict a b x P` evaluates exactly to `P.eval x`. -/
theorem planeRestrict_eval_one_zero {F : Type} [CommRing F] {n : Nat}
    (a b x : Fin n → F) (P : MvPolynomial (Fin n) F) :
    ((planeRestrict a b x P).eval 1).eval 0 = MvPolynomial.eval x P := by
  have h := planeRestrict_eval_eval a b x P 1 0
  simp only [Polynomial.C_1] at h
  have hpt : planeEvalPoint a b x 1 0 = x := funext fun i => by simp [planeEvalPoint]
  rw [h, hpt]

private def PlaneDegLE {F : Type} [CommRing F] (A : Polynomial (Polynomial F)) (d : Nat) : Prop :=
  ∀ k : Nat, A.coeff k ≠ 0 → (A.coeff k).natDegree + k ≤ d

private theorem planeDegLE_mono {F : Type} [CommRing F] {A : Polynomial (Polynomial F)} {d₁ d₂ : Nat}
    (h : PlaneDegLE A d₁) (hle : d₁ ≤ d₂) : PlaneDegLE A d₂ :=
  fun k hk => le_trans (h k hk) hle

private theorem planeDegLE_C_C {F : Type} [CommRing F] (c : F) :
    PlaneDegLE (Polynomial.C (Polynomial.C c)) 0 := by
  intro k hk
  have hk0 : k = 0 := by
    by_contra hne
    exact hk (by simp [Polynomial.coeff_C, hne])
  subst hk0
  simp

private theorem planeDegLE_add {F : Type} [CommRing F] {A B : Polynomial (Polynomial F)} {d : Nat}
    (hA : PlaneDegLE A d) (hB : PlaneDegLE B d) : PlaneDegLE (A + B) d := by
  intro k hk
  rw [Polynomial.coeff_add] at hk ⊢
  have hk_le : k ≤ d := by
    by_cases hAk : A.coeff k = 0
    · rw [hAk, zero_add] at hk
      exact Nat.le_trans (Nat.le_add_left k _) (hB k hk)
    · exact Nat.le_trans (Nat.le_add_left k _) (hA k hAk)
  refine Nat.le_trans (Nat.add_le_add_right (Polynomial.natDegree_add_le _ _) k) ?_
  have hmax : max (A.coeff k).natDegree (B.coeff k).natDegree + k ≤ d := by
    have hA_le : (A.coeff k).natDegree + k ≤ d := by
      by_cases hAk : A.coeff k = 0
      · simp [hAk, hk_le]
      · exact hA k hAk
    have hB_le : (B.coeff k).natDegree + k ≤ d := by
      by_cases hBk : B.coeff k = 0
      · simp [hBk, hk_le]
      · exact hB k hBk
    rcases le_total (A.coeff k).natDegree (B.coeff k).natDegree with hm | hm
    · rw [max_eq_right hm]; exact hB_le
    · rw [max_eq_left hm]; exact hA_le
  exact hmax

private theorem planeDegLE_natDegree_sum_le {F : Type} [CommRing F] {ι : Type} (s : Finset ι)
    (g : ι → Polynomial F) (M : Nat) (hg : ∀ x ∈ s, (g x).natDegree ≤ M) :
    (∑ x ∈ s, g x).natDegree ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact le_trans (Polynomial.natDegree_add_le _ _)
      (max_le (hg x (Finset.mem_insert_self x s))
        (ih fun y hy => hg y (Finset.mem_insert_of_mem hy)))

private theorem planeDegLE_mul {F : Type} [CommRing F] {A B : Polynomial (Polynomial F)}
    {dA dB : Nat} (hA : PlaneDegLE A dA) (hB : PlaneDegLE B dB) :
    PlaneDegLE (A * B) (dA + dB) := by
  intro k hk
  rw [Polynomial.coeff_mul] at hk ⊢
  have hex : ∃ p ∈ Finset.antidiagonal k, A.coeff p.1 * B.coeff p.2 ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hk (Finset.sum_eq_zero hnone)
  rcases hex with ⟨⟨i₀, j₀⟩, hij₀, hp0⟩
  have hsum0 : i₀ + j₀ = k := Finset.mem_antidiagonal.mp hij₀
  have hAi₀ : A.coeff i₀ ≠ 0 := left_ne_zero_of_mul hp0
  have hBj₀ : B.coeff j₀ ≠ 0 := right_ne_zero_of_mul hp0
  have hk_le : k ≤ dA + dB := by
    have ha := hA i₀ hAi₀
    have hb := hB j₀ hBj₀
    omega
  have hdeg_sum : (∑ x ∈ Finset.antidiagonal k, A.coeff x.1 * B.coeff x.2).natDegree ≤
      dA + dB - k := by
    refine planeDegLE_natDegree_sum_le (Finset.antidiagonal k) _ (dA + dB - k) fun p hp => ?_
    rcases p with ⟨i, j⟩
    have hij_eq : i + j = k := Finset.mem_antidiagonal.mp hp
    dsimp only
    by_cases hAi : A.coeff i = 0
    · simp [hAi]
    · by_cases hBj : B.coeff j = 0
      · simp [hBj]
      · have ha := hA i hAi
        have hb := hB j hBj
        exact le_trans Polynomial.natDegree_mul_le (by omega)
  omega

private theorem planeDegLE_finset_sum {F : Type} [CommRing F] {ι : Type} (s : Finset ι)
    (g : ι → Polynomial (Polynomial F)) (d : Nat)
    (hg : ∀ x ∈ s, PlaneDegLE (g x) d) : PlaneDegLE (∑ x ∈ s, g x) d := by
  classical
  induction s using Finset.induction_on with
  | empty => intro k hk; simp at hk
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact planeDegLE_add (hg x (Finset.mem_insert_self x s))
      (ih fun y hy => hg y (Finset.mem_insert_of_mem hy))

private theorem planeDegLE_pow {F : Type} [CommRing F] {A : Polynomial (Polynomial F)} {d : Nat}
    (hA : PlaneDegLE A d) : ∀ m : Nat, PlaneDegLE (A ^ m) (m * d)
  | 0 => by simpa using planeDegLE_C_C (1 : F)
  | m + 1 => by
    rw [pow_succ]
    exact planeDegLE_mono (planeDegLE_mul (planeDegLE_pow hA m) hA) (by rw [Nat.succ_mul])

/-- Joint `(s, t)`-degree bound for `planeRestrict a b x P`: for every `k` with nonzero
`t^k`-coefficient, `((planeRestrict a b x P).coeff k).natDegree + k ≤ P.totalDegree`. -/
theorem planeRestrict_deg_sum_le {F : Type} [CommRing F] {n : Nat}
    (a b x : Fin n → F) (P : MvPolynomial (Fin n) F) :
    ∀ k : Nat, (planeRestrict a b x P).coeff k ≠ 0 →
      ((planeRestrict a b x P).coeff k).natDegree + k ≤ P.totalDegree := by
  change PlaneDegLE (planeRestrict a b x P) P.totalDegree
  have hlin : ∀ i : Fin n,
      PlaneDegLE (Polynomial.C (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X) +
        Polynomial.C (Polynomial.C (x i - a i)) * Polynomial.X) 1 := by
    intro i k hk
    rcases k with _ | _ | k
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_mul_X_zero,
        add_zero, Nat.add_zero]
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
      exact le_trans (Polynomial.natDegree_C_mul_le _ _) Polynomial.natDegree_X_le
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C_of_ne_zero (by decide : 1 ≠ 0),
        Polynomial.coeff_C_mul_X, ↓reduceIte, zero_add, Polynomial.natDegree_C,
        Nat.zero_add, le_refl]
    · have h0 : k + 2 ≠ 0 := by omega
      have h1 : k + 2 ≠ 1 := by omega
      rw [Polynomial.coeff_add, Polynomial.coeff_C_of_ne_zero h0, zero_add,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_of_ne_one h1, mul_zero] at hk
      exact absurd rfl hk
  conv_lhs => dsimp only [planeRestrict]; rw [P.as_sum, map_sum]
  refine planeDegLE_finset_sum P.support _ P.totalDegree fun m hm => ?_
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial]
  have hdeg_m : m.sum (fun _ e => e) ≤ P.totalDegree := MvPolynomial.le_totalDegree hm
  have hC : PlaneDegLE (Polynomial.C (Polynomial.C (P.coeff m))) 0 := planeDegLE_C_C _
  have hprod : PlaneDegLE
      (m.prod fun i e =>
        (Polynomial.C (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X) +
          Polynomial.C (Polynomial.C (x i - a i)) * Polynomial.X) ^ e)
      (m.sum fun _ e => e) := by
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.sum_fintype _ _ (fun _ => rfl)]
    clear hdeg_m hm
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simpa using planeDegLE_C_C (1 : F)
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      refine planeDegLE_mul ?_ ih
      simpa [Nat.mul_one] using planeDegLE_pow (hlin i) (m i)
  refine planeDegLE_mono ?_ (by omega)
  simpa using planeDegLE_mul hC hprod

/-- Outer `t`-degree bound for `planeRestrict a b x P`. -/
theorem planeRestrict_natDegree_le {F : Type} [CommRing F] {n : Nat}
    (a b x : Fin n → F) (P : MvPolynomial (Fin n) F) :
    (planeRestrict a b x P).natDegree ≤ P.totalDegree := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  by_contra hne
  have hle := planeRestrict_deg_sum_le a b x P k hne
  omega

/-- Evaluated `s`-degree bound for `planeRestrict a b x P` at any scalar `t₀ : F`. -/
theorem planeRestrict_eval_natDegree_le {F : Type} [CommRing F] {n : Nat}
    (a b x : Fin n → F) (P : MvPolynomial (Fin n) F) (t₀ : F) :
    ((planeRestrict a b x P).eval (Polynomial.C t₀)).natDegree ≤ P.totalDegree := by
  rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt (planeRestrict_natDegree_le a b x P)
    (Nat.lt_succ_self P.totalDegree))]
  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  refine Finset.sup_le fun k _ => ?_
  simp only [Function.comp_def]
  rw [← Polynomial.C_pow, mul_comm]
  refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
  by_cases hk : (planeRestrict a b x P).coeff k = 0
  · simp [hk]
  · have hle := planeRestrict_deg_sum_le a b x P k hk
    omega

/-- `(D + 1)^2`-query 2D Lagrange black-box plane recovery in `F[s][t]`. -/
noncomputable def kt90RecoverPlanePoly {F : Type} [Field F] {n D : Nat}
    (bb : (Fin n → F) → F) (a b x : Fin n → F)
    (tPts sPts : Fin (D + 1) → F) : Polynomial (Polynomial F) :=
  let lineAt (u : Fin (D + 1)) : Polynomial F :=
    Lagrange.interpolate Finset.univ sPts (fun v => bb (planeEvalPoint a b x (tPts u) (sPts v)))
  ∑ u : Fin (D + 1),
    Polynomial.C (lineAt u) * (Lagrange.basis Finset.univ tPts u).map Polynomial.C

/-- Exactness of `(D + 1)^2`-query 2D Lagrange recovery (`kt90RecoverPlanePoly_eq`) whenever
`bb` computes `P.eval` with `P.totalDegree ≤ D` and `tPts, sPts` are distinct interpolation grids. -/
theorem kt90RecoverPlanePoly_eq {F : Type} [Field F] {n D : Nat}
    (P : MvPolynomial (Fin n) F) (hP_deg : P.totalDegree ≤ D)
    (a b x : Fin n → F) (tPts sPts : Fin (D + 1) → F)
    (ht_inj : Function.Injective tPts) (hs_inj : Function.Injective sPts) :
    kt90RecoverPlanePoly (fun pt => MvPolynomial.eval pt P) a b x tPts sPts =
      planeRestrict a b x P := by
  let Q := planeRestrict a b x P
  have hline : ∀ u : Fin (D + 1),
      Lagrange.interpolate Finset.univ sPts
        (fun v => MvPolynomial.eval (planeEvalPoint a b x (tPts u) (sPts v)) P) =
        Q.eval (Polynomial.C (tPts u)) := by
    intro u
    have heval_eq : (fun v => MvPolynomial.eval (planeEvalPoint a b x (tPts u) (sPts v)) P) =
        fun v => (Q.eval (Polynomial.C (tPts u))).eval (sPts v) := by
      ext v; exact (planeRestrict_eval_eval a b x P (tPts u) (sPts v)).symm
    rw [heval_eq]
    have hdeg_s : (Q.eval (Polynomial.C (tPts u))).degree <
        (Finset.univ : Finset (Fin (D + 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree
        (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le
          (le_trans (planeRestrict_eval_natDegree_le a b x P (tPts u)) hP_deg)))
    exact (Lagrange.eq_interpolate (fun _ _ _ _ h => hs_inj h) hdeg_s).symm
  dsimp only [kt90RecoverPlanePoly]
  have hsum_eq :
      (∑ u : Fin (D + 1),
        Polynomial.C (Q.eval (Polynomial.C (tPts u))) *
          (Lagrange.basis Finset.univ tPts u).map Polynomial.C) = Q := by
    ext k d
    let Q_d : Polynomial F := ∑ i ∈ Finset.range (D + 1),
      Polynomial.C ((Q.coeff i).coeff d) * Polynomial.X ^ i
    have hQd_deg : Q_d.degree < (Finset.univ : Finset (Fin (D + 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact degree_sum_range_lt_local (D + 1) fun i => (Q.coeff i).coeff d
    have hQd_eq := Lagrange.eq_interpolate (v := tPts) (s := Finset.univ)
      (fun _ _ _ _ h => ht_inj h) hQd_deg
    rw [Lagrange.interpolate_eq_sum] at hQd_eq
    have hQd_basis : Q_d = ∑ u : Fin (D + 1),
        Polynomial.C (Q_d.eval (tPts u)) * Lagrange.basis Finset.univ tPts u := by
      convert hQd_eq using 2 with u
      simp only [Lagrange.basis, Lagrange.basisDivisor, div_eq_mul_inv, Polynomial.C_mul,
        Finset.prod_mul_distrib, ← map_prod Polynomial.C, ← Finset.prod_inv_distrib, mul_assoc]
    have hQd_eval : ∀ t : F, Q_d.eval t = (Q.eval (Polynomial.C t)).coeff d := by
      intro t
      have hQ_deg : Q.natDegree ≤ D := le_trans (planeRestrict_natDegree_le a b x P) hP_deg
      rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt hQ_deg (Nat.lt_succ_self D)),
        Polynomial.finsetSum_coeff]
      simp only [Q_d, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, ← Polynomial.C_pow, Polynomial.coeff_mul_C,
        Polynomial.coeff_C_mul, mul_comm]
    have hQd_coeff : Q_d.coeff k = (Q.coeff k).coeff d := by
      dsimp only [Q_d]
      rw [Polynomial.finsetSum_coeff]
      by_cases hk : k < D + 1
      · rw [Finset.sum_eq_single k]
        · simp
        · intro i _ hne; simp [Polynomial.coeff_C_mul_X_pow, hne.symm]
        · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
      · have hQ_deg : Q.natDegree ≤ D := le_trans (planeRestrict_natDegree_le a b x P) hP_deg
        have hk_gt : Q.natDegree < k := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk_gt, Polynomial.coeff_zero]
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [Finset.mem_range] at hi
        simp [Polynomial.coeff_C_mul_X_pow, show k ≠ i by omega]
    have hc_k := congrArg (fun p : Polynomial F => p.coeff k) hQd_basis
    rw [hQd_coeff] at hc_k
    rw [hc_k, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_map,
      hQd_eval]
    refine Finset.sum_congr rfl fun u _ => by simp [Polynomial.coeff_C_mul, mul_comm]
  calc ∑ u : Fin (D + 1),
        Polynomial.C (Lagrange.interpolate Finset.univ sPts
          (fun v => MvPolynomial.eval (planeEvalPoint a b x (tPts u) (sPts v)) P)) *
          (Lagrange.basis Finset.univ tPts u).map Polynomial.C
      = ∑ u : Fin (D + 1),
          Polynomial.C (Q.eval (Polynomial.C (tPts u))) *
            (Lagrange.basis Finset.univ tPts u).map Polynomial.C :=
        Finset.sum_congr rfl fun u _ => by rw [hline u]
    _ = Q := hsum_eq

/-- Single `KT '90` bivariate Hensel lifting step in `F[s][t]` modulo `t^(k + 2)`. -/
noncomputable def kt90HenselStep {F : Type} [Field F] (P_ts : Polynomial (Polynomial F))
    (g₀ h₀ v₀ : Polynomial F) (k : Nat)
    (st : Polynomial (Polynomial F) × Polynomial (Polynomial F)) :
    Polynomial (Polynomial F) × Polynomial (Polynomial F) :=
  let E := (P_ts - st.1 * st.2).coeff (k + 1)
  let dG := (v₀ * E) %ₘ g₀
  let dH := (E - h₀ * dG) /ₘ g₀
  (st.1 + Polynomial.C dG * Polynomial.X ^ (k + 1),
   st.2 + Polynomial.C dH * Polynomial.X ^ (k + 1))

/-- `D`-step `KT '90` bivariate Hensel lifting in `F[s][t]` starting from `(C g₀, C h₀)`. -/
noncomputable def kt90BivariateHenselLift {F : Type} [Field F] (P_ts : Polynomial (Polynomial F))
    (g₀ h₀ v₀ : Polynomial F) (D : Nat) :
    Polynomial (Polynomial F) × Polynomial (Polynomial F) :=
  (List.range D).foldl (fun st k => kt90HenselStep P_ts g₀ h₀ v₀ k st)
    (Polynomial.C g₀, Polynomial.C h₀)

/-- `KT '90` black-box factor evaluator at query point `x : Fin n → F`. -/
noncomputable def kt90EvalFactor {F : Type} [Field F] {n D : Nat}
    (bb_f : (Fin n → F) → F) (a b : Fin n → F) (tPts sPts : Fin (D + 1) → F)
    (g₀ h₀ v₀ : Polynomial F) (x : Fin n → F) : F :=
  let P_ts := kt90RecoverPlanePoly bb_f a b x tPts sPts
  let G_lift := (kt90BivariateHenselLift P_ts g₀ h₀ v₀ D).1
  (G_lift.eval 1).eval 0

private theorem mul_modByMonic_right_local {F : Type} [Field F]
    (q p : Polynomial F) (hq : q.Monic) : (p * q) %ₘ q = 0 :=
  (Polynomial.modByMonic_eq_zero_iff_dvd hq).mpr (dvd_mul_left q p)

private theorem add_mul_modByMonic_right_local {F : Type} [Field F]
    (a b q : Polynomial F) (hq : q.Monic) : (a + b * q) %ₘ q = a %ₘ q := by
  rw [Polynomial.add_modByMonic, mul_modByMonic_right_local q b hq, add_zero]

private theorem coeff_mul_succ_split_local {A : Type} [CommRing A]
    (P Q : Polynomial A) (k : Nat) :
    (P * Q).coeff (k + 1) = P.coeff 0 * Q.coeff (k + 1) +
      (∑ x ∈ Finset.range k, P.coeff (x + 1) * Q.coeff (k - x)) +
      P.coeff (k + 1) * Q.coeff 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => P.coeff a * Q.coeff b)]
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [Nat.sub_zero, Nat.sub_self]
  have hsub : ∀ x ∈ Finset.range k, k + 1 - (x + 1) = k - x := by intro x _; omega
  rw [Finset.sum_congr rfl fun x hx => by rw [hsub x hx]]
  ring

private theorem kt90_hensel_lift_invariant {F : Type} [Field F]
    {G_true H_true : Polynomial (Polynomial F)}
    {g₀ h₀ u₀ v₀ : Polynomial F}
    (hg₀_mon : g₀.Monic) (hbez : u₀ * g₀ + v₀ * h₀ = 1)
    (hg₀ : G_true.coeff 0 = g₀) (hh₀ : H_true.coeff 0 = h₀)
    (hg_mod : ∀ i : Nat, 1 ≤ i → (G_true.coeff i) %ₘ g₀ = G_true.coeff i) :
    ∀ k : Nat,
      let st := kt90BivariateHenselLift (G_true * H_true) g₀ h₀ v₀ k
      (∀ i ≤ k, st.1.coeff i = G_true.coeff i ∧ st.2.coeff i = H_true.coeff i) ∧
      (∀ i > k, st.1.coeff i = 0 ∧ st.2.coeff i = 0) := by
  intro k
  induction k with
  | zero =>
    dsimp only [kt90BivariateHenselLift, List.range_zero, List.foldl_nil]
    refine ⟨?_, ?_⟩
    · intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      simp [hg₀, hh₀]
    · intro i hi
      have hne : i ≠ 0 := by omega
      simp [Polynomial.coeff_C, hne]
  | succ k ih =>
    rcases ih with ⟨hlo, hhi⟩
    dsimp only [kt90BivariateHenselLift] at hlo hhi ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set st := (List.range k).foldl
      (fun s i => kt90HenselStep (G_true * H_true) g₀ h₀ v₀ i s)
      (Polynomial.C g₀, Polynomial.C h₀)
    dsimp only [kt90HenselStep]
    set E := (G_true * H_true - st.1 * st.2).coeff (k + 1)
    have hE_eq : E = g₀ * H_true.coeff (k + 1) + h₀ * G_true.coeff (k + 1) := by
      dsimp only [E]
      rw [Polynomial.coeff_sub, coeff_mul_succ_split_local G_true H_true k,
        coeff_mul_succ_split_local st.1 st.2 k, hg₀, hh₀]
      have hst0_1 : st.1.coeff 0 = g₀ := (hlo 0 (Nat.zero_le k)).1.trans hg₀
      have hst0_2 : st.2.coeff 0 = h₀ := (hlo 0 (Nat.zero_le k)).2.trans hh₀
      have hst1_k1 : st.1.coeff (k + 1) = 0 := (hhi (k + 1) (by omega)).1
      have hst2_k1 : st.2.coeff (k + 1) = 0 := (hhi (k + 1) (by omega)).2
      rw [hst0_1, hst0_2, hst1_k1, hst2_k1, zero_mul, mul_zero, add_zero, zero_add]
      have hmid : ∑ x ∈ Finset.range k, G_true.coeff (x + 1) * H_true.coeff (k - x) =
          ∑ x ∈ Finset.range k, st.1.coeff (x + 1) * st.2.coeff (k - x) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [Finset.mem_range] at hx
        rw [(hlo (x + 1) (by omega)).1, (hlo (k - x) (by omega)).2]
      rw [hmid]
      ring
    set dG := (v₀ * E) %ₘ g₀
    have hdG_eq : dG = G_true.coeff (k + 1) := by
      dsimp only [dG]
      have hrew : v₀ * E = G_true.coeff (k + 1) +
          (v₀ * H_true.coeff (k + 1) - u₀ * G_true.coeff (k + 1)) * g₀ := by
        rw [hE_eq]
        calc v₀ * (g₀ * H_true.coeff (k + 1) + h₀ * G_true.coeff (k + 1))
            = v₀ * g₀ * H_true.coeff (k + 1) + (v₀ * h₀) * G_true.coeff (k + 1) := by ring
          _ = v₀ * g₀ * H_true.coeff (k + 1) + (1 - u₀ * g₀) * G_true.coeff (k + 1) := by
              rw [show v₀ * h₀ = 1 - u₀ * g₀ from eq_sub_of_add_eq' hbez]
          _ = _ := by ring
      rw [hrew, add_mul_modByMonic_right_local _ _ g₀ hg₀_mon]
      exact hg_mod (k + 1) (by omega)
    set dH := (E - h₀ * dG) /ₘ g₀
    have hdH_eq : dH = H_true.coeff (k + 1) := by
      dsimp only [dH]
      have hsub_eq : E - h₀ * dG = g₀ * H_true.coeff (k + 1) := by
        rw [hE_eq, hdG_eq]; ring
      rw [hsub_eq]
      have hdiv_mod := Polynomial.modByMonic_add_div (g₀ * H_true.coeff (k + 1)) g₀
      have hmod0 : (g₀ * H_true.coeff (k + 1)) %ₘ g₀ = 0 := by
        rw [mul_comm]; exact mul_modByMonic_right_local g₀ _ hg₀_mon
      rw [hmod0, zero_add] at hdiv_mod
      exact mul_left_cancel₀ hg₀_mon.ne_zero hdiv_mod
    refine ⟨?_, ?_⟩
    · intro i hi
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow]
      by_cases hik : i ≤ k
      · have hne : i ≠ k + 1 := by omega
        simp [hne, hlo i hik]
      · have hik1 : i = k + 1 := by omega
        subst hik1
        simp [(hhi (k + 1) (by omega)).1, (hhi (k + 1) (by omega)).2, hdG_eq, hdH_eq]
    · intro i hi
      have hne : i ≠ k + 1 := by omega
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, hne, ↓reduceIte, add_zero]
      exact hhi i (by omega)

private noncomputable def homogPart {F : Type} [CommRing F] {n : Nat} (d : Nat)
    (P : MvPolynomial (Fin n) F) : MvPolynomial (Fin n) F :=
  ∑ m ∈ P.support.filter (fun m => m.sum (fun _ e => e) = d),
    MvPolynomial.monomial m (P.coeff m)

private theorem coeff_homogPart {F : Type} [CommRing F] {n : Nat} (d : Nat)
    (P : MvPolynomial (Fin n) F) (m : Fin n →₀ Nat) :
    (homogPart d P).coeff m = if m.sum (fun _ e => e) = d then P.coeff m else 0 := by
  classical
  dsimp only [homogPart]
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hm : m.sum (fun _ e => e) = d
  · simp only [hm, ↓reduceIte]
    by_cases hmem : m ∈ P.support
    · rw [Finset.sum_eq_single m]
      · simp
      · intro b _ hne; simp [hne]
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hmem, hm⟩) hnot
    · have hc0 : P.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hmem
      rw [hc0]
      refine Finset.sum_eq_zero fun b hb => ?_
      by_cases hbm : b = m
      · subst hbm; simp [hc0]
      · simp [hbm]
  · simp only [hm, ↓reduceIte]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hb_deg : b.sum (fun _ e => e) = d := (Finset.mem_filter.mp hb).2
    have hbm : b ≠ m := fun h => hm (h ▸ hb_deg)
    simp [hbm]

/-- Top homogeneous component `P_{deg(P)}` of `P : MvPolynomial (Fin n) F`. -/
noncomputable def topHomogPart {F : Type} [CommRing F] {n : Nat}
    (P : MvPolynomial (Fin n) F) : MvPolynomial (Fin n) F :=
  homogPart P.totalDegree P

/-- `topHomogPart P` is nonzero whenever `P ≠ 0`. -/
theorem topHomogPart_ne_zero {F : Type} [CommRing F] {n : Nat}
    {P : MvPolynomial (Fin n) F} (hP : P ≠ 0) : topHomogPart P ≠ 0 := by
  classical
  have hne : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP
  obtain ⟨m, hm, hm_max⟩ := Finset.exists_max_image P.support (fun s => s.sum fun _ e => e) hne
  have hm_deg : m.sum (fun _ e => e) = P.totalDegree := by
    apply le_antisymm
    · exact MvPolynomial.le_totalDegree hm
    · rw [MvPolynomial.totalDegree]
      exact Finset.sup_le fun s hs => hm_max s hs
  intro h0
  have hcoeff := congrArg (fun Q : MvPolynomial (Fin n) F => Q.coeff m) h0
  dsimp only [topHomogPart] at hcoeff
  rw [coeff_homogPart] at hcoeff
  simp only [hm_deg, ↓reduceIte, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero,
    Pi.zero_apply] at hcoeff
  exact (MvPolynomial.mem_support_iff.mp hm) hcoeff

private theorem totalDegree_mul_eq_of_ne_zero {F : Type} [Field F] {n : Nat}
    {g h : MvPolynomial (Fin n) F} (hg : g ≠ 0) (hh : h ≠ 0) :
    (g * h).totalDegree = g.totalDegree + h.totalDegree := by
  apply le_antisymm (MvPolynomial.totalDegree_mul g h)
  have htop_mul : topHomogPart g * topHomogPart h ≠ 0 :=
    mul_ne_zero (topHomogPart_ne_zero hg) (topHomogPart_ne_zero hh)
  have hcomp_eq : homogPart (g.totalDegree + h.totalDegree) (g * h) =
      topHomogPart g * topHomogPart h := by
    ext m
    rw [coeff_homogPart, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    split_ifs with hm
    · refine Finset.sum_congr rfl fun ⟨a, b⟩ hab => ?_
      have hab_eq : a + b = m := Finset.mem_antidiagonal.mp hab
      have hm_sum : (a + b).sum (fun _ e => e) = a.sum (fun _ e => e) + b.sum (fun _ e => e) := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
          Finsupp.sum_fintype _ _ (fun _ => rfl)]
        simp [Finset.sum_add_distrib]
      dsimp only [topHomogPart]
      rw [coeff_homogPart, coeff_homogPart]
      by_cases ha_mem : a ∈ g.support
      · by_cases hb_mem : b ∈ h.support
        · have ha_le : a.sum (fun _ e => e) ≤ g.totalDegree := MvPolynomial.le_totalDegree ha_mem
          have hb_le : b.sum (fun _ e => e) ≤ h.totalDegree := MvPolynomial.le_totalDegree hb_mem
          have ha_eq : a.sum (fun _ e => e) = g.totalDegree := by
            rw [← hab_eq, hm_sum] at hm; omega
          have hb_eq : b.sum (fun _ e => e) = h.totalDegree := by
            rw [← hab_eq, hm_sum] at hm; omega
          simp [ha_eq, hb_eq]
        · have hb0 : h.coeff b = 0 := by simpa [MvPolynomial.mem_support_iff] using hb_mem
          simp [hb0]
      · have ha0 : g.coeff a = 0 := by simpa [MvPolynomial.mem_support_iff] using ha_mem
        simp [ha0]
    · symm
      refine Finset.sum_eq_zero fun ⟨a, b⟩ hab => ?_
      have hab_eq : a + b = m := Finset.mem_antidiagonal.mp hab
      have hm_sum : (a + b).sum (fun _ e => e) = a.sum (fun _ e => e) + b.sum (fun _ e => e) := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
          Finsupp.sum_fintype _ _ (fun _ => rfl)]
        simp [Finset.sum_add_distrib]
      dsimp only [topHomogPart]
      rw [coeff_homogPart, coeff_homogPart]
      by_cases ha_eq : a.sum (fun _ e => e) = g.totalDegree
      · have hb_ne : b.sum (fun _ e => e) ≠ h.totalDegree := by
          intro hb_eq; rw [← hab_eq, hm_sum, ha_eq, hb_eq] at hm; exact hm rfl
        simp [hb_ne]
      · simp [ha_eq]
  have hcomp_ne : homogPart (g.totalDegree + h.totalDegree) (g * h) ≠ 0 := by
    rw [hcomp_eq]; exact htop_mul
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hcomp_ne
  have hc := MvPolynomial.mem_support_iff.mp hm
  rw [coeff_homogPart] at hc
  split_ifs at hc with hm_deg
  · have hm_mem : m ∈ (g * h).support := MvPolynomial.mem_support_iff.mpr hc
    rw [← hm_deg]
    exact MvPolynomial.le_totalDegree hm_mem
  · exact absurd rfl hc

/-- **Main `KT '90` Black-Box Factor Evaluation Correctness (`kt90_blackbox_factor_eval_correct`):**
Suppose `f = g * h` (`f ≠ 0`, `f.totalDegree ≤ D`) over `F` and on the anchor line `a + s b`, the
restrictions `g₀ = lineRestrict a b g` and `h₀ = lineRestrict a b h` satisfy `g₀.Monic`,
`u₀ * g₀ + v₀ * h₀ = 1`, and `g₀.natDegree = g.totalDegree`.
Then for EVERY point `x : Fin n → F`, the `(D + 1)^2`-query procedure `kt90EvalFactor` evaluates
`g.eval x` exactly. -/
theorem kt90_blackbox_factor_eval_correct {F : Type} [Field F] {n D : Nat}
    {f g h : MvPolynomial (Fin n) F} (hf_mul : f = g * h) (hf_ne : f ≠ 0)
    (hf_deg : f.totalDegree ≤ D)
    (a b : Fin n → F) (tPts sPts : Fin (D + 1) → F)
    (ht_inj : Function.Injective tPts) (hs_inj : Function.Injective sPts)
    {g₀ h₀ u₀ v₀ : Polynomial F}
    (hg₀_eq : g₀ = lineRestrict a b g) (hh₀_eq : h₀ = lineRestrict a b h)
    (hg₀_mon : g₀.Monic) (hbez : u₀ * g₀ + v₀ * h₀ = 1)
    (hg_deg_eq : g.totalDegree = g₀.natDegree) :
    ∀ x : Fin n → F,
      kt90EvalFactor (fun pt => MvPolynomial.eval pt f) a b tPts sPts g₀ h₀ v₀ x =
        MvPolynomial.eval x g := by
  intro x
  dsimp only [kt90EvalFactor]
  rw [kt90RecoverPlanePoly_eq f hf_deg a b x tPts sPts ht_inj hs_inj, hf_mul, map_mul]
  let G_true := planeRestrict a b x g
  let H_true := planeRestrict a b x h
  have hg_ne : g ≠ 0 := by intro h0; apply hf_ne; rw [hf_mul, h0, zero_mul]
  have hh_ne : h ≠ 0 := by intro h0; apply hf_ne; rw [hf_mul, h0, mul_zero]
  have hg_le_D : g.totalDegree ≤ D := by
    have hsum := totalDegree_mul_eq_of_ne_zero hg_ne hh_ne
    rw [← hf_mul] at hsum
    omega
  have hg₀ : G_true.coeff 0 = g₀ := by
    rw [hg₀_eq, ← planeRestrict_eval_zero a b x g, Polynomial.coeff_zero_eq_eval_zero]
  have hh₀ : H_true.coeff 0 = h₀ := by
    rw [hh₀_eq, ← planeRestrict_eval_zero a b x h, Polynomial.coeff_zero_eq_eval_zero]
  have hg_mod : ∀ i : Nat, 1 ≤ i → (G_true.coeff i) %ₘ g₀ = G_true.coeff i := by
    intro i hi
    by_cases h0 : G_true.coeff i = 0
    · rw [h0, Polynomial.zero_modByMonic]
    · have hle : (G_true.coeff i).natDegree + i ≤ g.totalDegree := by
        dsimp only [G_true]; exact planeRestrict_deg_sum_le a b x g i h0
      have hlt : (G_true.coeff i).natDegree < g₀.natDegree := by omega
      exact (Polynomial.modByMonic_eq_self_iff hg₀_mon).mpr (Polynomial.degree_lt_degree hlt)
  have hinv := (kt90_hensel_lift_invariant hg₀_mon hbez hg₀ hh₀ hg_mod D).1
  have hG_deg : G_true.natDegree ≤ D := le_trans (planeRestrict_natDegree_le a b x g) hg_le_D
  set G_lift := (kt90BivariateHenselLift (G_true * H_true) g₀ h₀ v₀ D).1
  have hGlift_deg : G_lift.natDegree ≤ D := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
    exact (kt90_hensel_lift_invariant hg₀_mon hbez hg₀ hh₀ hg_mod D).2 i hi |>.1
  have hG_eq : G_lift = G_true := by
    refine Polynomial.ext fun i => ?_
    by_cases hi : i ≤ D
    · exact (hinv i hi).1
    · have hi1 : G_lift.natDegree < i := by omega
      have hi2 : G_true.natDegree < i := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi1,
        Polynomial.coeff_eq_zero_of_natDegree_lt hi2]
  rw [hG_eq]
  exact planeRestrict_eval_one_zero a b x g

/-- `KT '90` black-box GCD evaluator (`kt90EvalGCD`):
recovers the univariate restrictions `f₀, g₀` on the anchor line `a + s b`, normalizes
`d₀ := normalize(gcd(f₀, g₀))` to be monic, forms the cofactor `q₀ := f₀ /ₘ d₀` and Bézout
multiplier `v₀`, and lifts `d₀` to `(x)` via `kt90EvalFactor`. -/
noncomputable def kt90EvalGCD {F : Type} [Field F] [DecidableEq F] {n D : Nat}
    (bb_f bb_g : (Fin n → F) → F) (a b : Fin n → F) (tPts sPts : Fin (D + 1) → F)
    (x : Fin n → F) : F :=
  let f₀ : Polynomial F :=
    Lagrange.interpolate Finset.univ sPts (fun v => bb_f (fun i => a i + b i * sPts v))
  let g₀ : Polynomial F :=
    Lagrange.interpolate Finset.univ sPts (fun v => bb_g (fun i => a i + b i * sPts v))
  let d_raw := EuclideanDomain.gcd f₀ g₀
  let d₀ := Polynomial.C d_raw.leadingCoeff⁻¹ * d_raw
  let q₀ := f₀ /ₘ d₀
  let c_bez := EuclideanDomain.gcd d₀ q₀
  let v₀ := Polynomial.C (c_bez.coeff 0)⁻¹ * EuclideanDomain.gcdB d₀ q₀
  kt90EvalFactor bb_f a b tPts sPts d₀ q₀ v₀ x

/-- **Main `KT '90` Black-Box Multivariate GCD Correctness (`kt90_blackbox_gcd_correct`):**
Suppose `f = d * q` (`f ≠ 0`, `f.totalDegree ≤ D`), `g.totalDegree ≤ D`, and on a good anchor line
`a + s b`:
1. `d₀_true = lineRestrict a b d` is monic of degree `d.totalDegree`;
2. `Associated (EuclideanDomain.gcd (lineRestrict a b f) (lineRestrict a b g)) d₀_true`;
3. `IsCoprime d₀_true (lineRestrict a b q)`.
Then for EVERY query `x : Fin n → F`, `kt90EvalGCD` evaluates `d.eval x` exactly. -/
theorem kt90_blackbox_gcd_correct {F : Type} [Field F] [DecidableEq F] {n D : Nat}
    {f g d q : MvPolynomial (Fin n) F}
    (hf_mul : f = d * q) (hf_ne : f ≠ 0)
    (hf_deg : f.totalDegree ≤ D) (hg_deg : g.totalDegree ≤ D)
    (a b : Fin n → F) (tPts sPts : Fin (D + 1) → F)
    (ht_inj : Function.Injective tPts) (hs_inj : Function.Injective sPts)
    (hd_mon : (lineRestrict a b d).Monic)
    (hd_deg_eq : d.totalDegree = (lineRestrict a b d).natDegree)
    (hgcd_assoc : Associated (EuclideanDomain.gcd (lineRestrict a b f) (lineRestrict a b g))
      (lineRestrict a b d))
    (hcop : IsCoprime (lineRestrict a b d) (lineRestrict a b q)) :
    ∀ x : Fin n → F,
      kt90EvalGCD (fun pt => MvPolynomial.eval pt f) (fun pt => MvPolynomial.eval pt g)
        a b tPts sPts x = MvPolynomial.eval x d := by
  intro x
  dsimp only [kt90EvalGCD]
  have hline_deg : ∀ P : MvPolynomial (Fin n) F, (lineRestrict a b P).natDegree ≤ P.totalDegree := by
    intro P
    rw [← planeRestrict_eval_zero a b x P]
    simpa only [Polynomial.C_0] using planeRestrict_eval_natDegree_le a b x P 0
  have hf₀_eq :
      Lagrange.interpolate Finset.univ sPts
        (fun v => MvPolynomial.eval (fun i => a i + b i * sPts v) f) =
        lineRestrict a b f := by
    have hev : (fun v => MvPolynomial.eval (fun i => a i + b i * sPts v) f) =
        fun v => (lineRestrict a b f).eval (sPts v) := by
      ext v; exact (lineRestrict_eval a b f (sPts v)).symm
    rw [hev]
    have hdeg_f : (lineRestrict a b f).degree < (Finset.univ : Finset (Fin (D + 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree
        (WithBot.coe_lt_coe.mpr (lt_of_le_of_lt (le_trans (hline_deg f) hf_deg) (Nat.lt_succ_self D)))
    exact (Lagrange.eq_interpolate (fun _ _ _ _ h => hs_inj h) hdeg_f).symm
  have hg₀_eq :
      Lagrange.interpolate Finset.univ sPts
        (fun v => MvPolynomial.eval (fun i => a i + b i * sPts v) g) =
        lineRestrict a b g := by
    have hev : (fun v => MvPolynomial.eval (fun i => a i + b i * sPts v) g) =
        fun v => (lineRestrict a b g).eval (sPts v) := by
      ext v; exact (lineRestrict_eval a b g (sPts v)).symm
    rw [hev]
    have hdeg_g : (lineRestrict a b g).degree < (Finset.univ : Finset (Fin (D + 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree
        (WithBot.coe_lt_coe.mpr (lt_of_le_of_lt (le_trans (hline_deg g) hg_deg) (Nat.lt_succ_self D)))
    exact (Lagrange.eq_interpolate (fun _ _ _ _ h => hs_inj h) hdeg_g).symm
  rw [hf₀_eq, hg₀_eq]
  set f₀ := lineRestrict a b f
  set g₀ := lineRestrict a b g
  set d_true := lineRestrict a b d
  set q_true := lineRestrict a b q
  set d_raw := EuclideanDomain.gcd f₀ g₀
  set d₀ := Polynomial.C d_raw.leadingCoeff⁻¹ * d_raw
  have hd_raw_ne : d_raw ≠ 0 := by
    intro h0
    rw [h0] at hgcd_assoc
    exact hd_mon.ne_zero ((associated_zero_iff_eq_zero d_true).mp hgcd_assoc.symm)
  have hd₀_mon : d₀.Monic := by
    dsimp only [d₀]
    rw [mul_comm]
    exact Polynomial.monic_mul_leadingCoeff_inv hd_raw_ne
  have hd₀_assoc : Associated d₀ d_true := by
    have hc_unit : IsUnit (Polynomial.C d_raw.leadingCoeff⁻¹ : Polynomial F) :=
      RingHom.isUnit_map Polynomial.C ((inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hd_raw_ne)).isUnit)
    exact Associated.trans (associated_unit_mul_left _ _ hc_unit) hgcd_assoc
  have hd₀_eq : d₀ = d_true := Polynomial.eq_of_monic_of_associated hd₀_mon hd_mon hd₀_assoc
  have hq₀_eq : f₀ /ₘ d₀ = q_true := by
    have hf₀_mul : f₀ = d_true * q_true := by
      dsimp only [f₀, d_true, q_true]; rw [hf_mul, map_mul]
    rw [hd₀_eq, hf₀_mul]
    have hdiv_mod := Polynomial.modByMonic_add_div (d_true * q_true) d_true
    have hmod0 : (d_true * q_true) %ₘ d_true = 0 := by
      rw [mul_comm]; exact mul_modByMonic_right_local d_true q_true hd_mon
    rw [hmod0, zero_add] at hdiv_mod
    exact mul_left_cancel₀ hd_mon.ne_zero hdiv_mod
  rw [hd₀_eq] at hq₀_eq
  rw [hd₀_eq, hq₀_eq]
  set c_bez := EuclideanDomain.gcd d_true q_true
  have hc_unit : IsUnit c_bez := by
    have hdvd1 : c_bez ∣ d_true := EuclideanDomain.gcd_dvd_left d_true q_true
    have hdvd2 : c_bez ∣ q_true := EuclideanDomain.gcd_dvd_right d_true q_true
    exact hcop.isUnit_of_dvd' hdvd1 hdvd2
  rcases Polynomial.isUnit_iff.mp hc_unit with ⟨r_u, hr_unit, hr_eq⟩
  have hc0_eq : c_bez.coeff 0 = r_u := by rw [← hr_eq, Polynomial.coeff_C_zero]
  have hr_ne' : c_bez.coeff 0 ≠ 0 := by rw [hc0_eq]; exact hr_unit.ne_zero
  have hbez : (Polynomial.C (c_bez.coeff 0)⁻¹ * EuclideanDomain.gcdA d_true q_true) * d_true +
      (Polynomial.C (c_bez.coeff 0)⁻¹ * EuclideanDomain.gcdB d_true q_true) * q_true = 1 := by
    have heuc : d_true * EuclideanDomain.gcdA d_true q_true +
        q_true * EuclideanDomain.gcdB d_true q_true = c_bez :=
      (EuclideanDomain.gcd_eq_gcd_ab d_true q_true).symm
    have hinv : Polynomial.C (c_bez.coeff 0)⁻¹ * c_bez = 1 := by
      rw [← hr_eq, Polynomial.coeff_C_zero, ← Polynomial.C_mul, inv_mul_cancel₀ hr_unit.ne_zero,
        Polynomial.C_1]
    calc (Polynomial.C (c_bez.coeff 0)⁻¹ * EuclideanDomain.gcdA d_true q_true) * d_true +
          (Polynomial.C (c_bez.coeff 0)⁻¹ * EuclideanDomain.gcdB d_true q_true) * q_true
        = Polynomial.C (c_bez.coeff 0)⁻¹ *
            (d_true * EuclideanDomain.gcdA d_true q_true +
              q_true * EuclideanDomain.gcdB d_true q_true) := by ring
      _ = Polynomial.C (c_bez.coeff 0)⁻¹ * c_bez := by rw [heuc]
      _ = 1 := hinv
  exact kt90_blackbox_factor_eval_correct hf_mul hf_ne hf_deg a b tPts sPts ht_inj hs_inj
    rfl rfl hd_mon hbez hd_deg_eq x

private theorem coeff_mul_eq_sum_range_local {A : Type} [CommSemiring A]
    (P Q : Polynomial A) (k : Nat) :
    (P * Q).coeff k = ∑ j ∈ Finset.range (k + 1), P.coeff j * Q.coeff (k - j) := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j l => P.coeff j * Q.coeff l)]

private theorem lineRestrict_coeff_totalDegree_eq_eval_topHomogPart
    {F : Type} [CommRing F] {n : Nat}
    (a b : Fin n → F) (P : MvPolynomial (Fin n) F) :
    (lineRestrict a b P).coeff P.totalDegree = MvPolynomial.eval b (topHomogPart P) := by
  classical
  have hdeg_lin : ∀ (i : Fin n) (k : Nat),
      (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X).coeff k =
        if k = 0 then a i else if k = 1 then b i else 0 := by
    intro i k
    rcases k with _ | _ | k <;> simp
  have hcoeff_prod : ∀ (s : Finset (Fin n)) (m : Fin n →₀ Nat),
      ((∏ i ∈ s, (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X) ^ m i).coeff
        (∑ i ∈ s, m i)) = ∏ i ∈ s, (b i) ^ m i ∧
      (∀ k, ∑ i ∈ s, m i < k →
        ((∏ i ∈ s, (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X) ^ m i).coeff k) = 0) := by
    intro s m
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty, Polynomial.coeff_one, ↓reduceIte, true_and]
      intro k hk
      simp [show k ≠ 0 by omega]
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi]
      have hpow_i : ∀ (e : Nat),
          (((Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X) ^ e).coeff e = (b i) ^ e) ∧
          (∀ k, e < k → ((Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X) ^ e).coeff k = 0) := by
        intro e
        induction e with
        | zero =>
          simp only [pow_zero, Polynomial.coeff_one, ↓reduceIte, true_and]
          intro k hk; simp [show k ≠ 0 by omega]
        | succ e ihe =>
          rw [pow_succ, coeff_mul_eq_sum_range_local]
          refine ⟨?_, ?_⟩
          · rw [Finset.sum_eq_single e]
            · rw [Nat.add_sub_cancel_left, ihe.1, hdeg_lin i 1, pow_succ]; simp
            · intro j hj hne
              rw [Finset.mem_range] at hj
              rcases Nat.lt_trichotomy j e with hlt | heq | hgt
              · have hc2 : (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X).coeff
                    (e + 1 - j) = 0 := by
                  rw [hdeg_lin i (e + 1 - j)]
                  simp only [show ¬(e + 1 - j = 0) by omega, show ¬(e + 1 - j = 1) by omega,
                    ↓reduceIte]
                rw [hc2, mul_zero]
              · exact absurd heq hne
              · rw [ihe.2 j hgt, zero_mul]
            · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
          · intro k hk
            rw [coeff_mul_eq_sum_range_local]
            refine Finset.sum_eq_zero fun j hj => ?_
            rw [Finset.mem_range] at hj
            rcases le_or_gt j e with hle | hgt
            · have hc2 : (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X).coeff (k - j) = 0 := by
                rw [hdeg_lin i (k - j)]
                simp only [show ¬(k - j = 0) by omega, show ¬(k - j = 1) by omega, ↓reduceIte]
              rw [hc2, mul_zero]
            · rw [ihe.2 j hgt, zero_mul]
      have hi_e := hpow_i (m i)
      refine ⟨?_, ?_⟩
      · rw [coeff_mul_eq_sum_range_local, Finset.sum_eq_single (m i)]
        · rw [Nat.add_sub_cancel_left, hi_e.1, ih.1]
        · intro j hj hne
          rw [Finset.mem_range] at hj
          rcases Nat.lt_trichotomy j (m i) with hlt | heq | hgt
          · rw [ih.2 _ (by omega), mul_zero]
          · exact absurd heq hne
          · rw [hi_e.2 j hgt, zero_mul]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · intro k hk
        rw [coeff_mul_eq_sum_range_local]
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [Finset.mem_range] at hj
        rcases le_or_gt j (m i) with hle | hgt
        · rw [ih.2 _ (by omega), mul_zero]
        · rw [hi_e.2 j hgt, zero_mul]
  have hP_lhs : lineRestrict a b P =
      ∑ m ∈ P.support, lineRestrict a b (MvPolynomial.monomial m (P.coeff m)) := by
    conv_lhs => rw [P.as_sum, map_sum]
  rw [hP_lhs, Polynomial.finsetSum_coeff]
  dsimp only [topHomogPart, homogPart]
  rw [MvPolynomial.eval_sum]
  have hsum_filt :
      ∑ m ∈ P.support,
        ((lineRestrict a b (MvPolynomial.monomial m (P.coeff m))).coeff P.totalDegree) =
      ∑ m ∈ P.support.filter (fun m => m.sum (fun _ e => e) = P.totalDegree),
        ((lineRestrict a b (MvPolynomial.monomial m (P.coeff m))).coeff P.totalDegree) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m hm => ?_
    dsimp only [lineRestrict]
    rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial, Polynomial.coeff_C_mul,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    have hprod := hcoeff_prod Finset.univ m
    rw [(Finsupp.sum_fintype m (fun _ e => e) (fun _ => rfl)).symm] at hprod
    have hle : m.sum (fun _ e => e) ≤ P.totalDegree := MvPolynomial.le_totalDegree hm
    split_ifs with hm_eq
    · rfl
    · rw [hprod.2 P.totalDegree (lt_of_le_of_ne hle hm_eq), mul_zero]
  rw [hsum_filt]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm_eq : m.sum (fun _ e => e) = P.totalDegree := (Finset.mem_filter.mp hm).2
  dsimp only [lineRestrict]
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial, Polynomial.coeff_C_mul,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  have hprod := hcoeff_prod Finset.univ m
  rw [(Finsupp.sum_fintype m (fun _ e => e) (fun _ => rfl)).symm, hm_eq] at hprod
  rw [hprod.1, MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]

/-- **Schwartz–Zippel Good-Direction Density Bound (`kt90_good_direction_count_le`):**
For any nonzero polynomial `P : MvPolynomial (Fin n) F` over a field `F`, any base point `a`, and
any finite grid `S : Finset F`, at most `P.totalDegree * |S|^(n - 1)` direction vectors `b ∈ S^n`
fail to preserve the total degree `(lineRestrict a b P).natDegree = P.totalDegree`. -/
theorem kt90_good_direction_count_le {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (a : Fin n → F) {P : MvPolynomial (Fin n) F} (hP : P ≠ 0) (S : Finset F) :
    ((gridPoints n S).filter fun b => (lineRestrict a b P).natDegree < P.totalDegree).card ≤
      P.totalDegree * S.card ^ (n - 1) := by
  have htop_ne : topHomogPart P ≠ 0 := topHomogPart_ne_zero hP
  have htop_deg : (topHomogPart P).totalDegree ≤ P.totalDegree := by
    rw [MvPolynomial.totalDegree]
    refine Finset.sup_le fun m hm => ?_
    have hc := MvPolynomial.mem_support_iff.mp hm
    dsimp only [topHomogPart] at hc; rw [coeff_homogPart] at hc
    split_ifs at hc with hdeg
    · exact hdeg.le
    · exact absurd rfl hc
  have hsub : (gridPoints n S).filter (fun b => (lineRestrict a b P).natDegree < P.totalDegree) ⊆
      gridZeros (topHomogPart P) S := by
    intro b hb
    rw [Finset.mem_filter] at hb; rw [mem_gridZeros]
    refine ⟨mem_gridPoints.mp hb.1, ?_⟩
    rw [← lineRestrict_coeff_totalDegree_eq_eval_topHomogPart a b P]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt hb.2
  exact le_trans (Finset.card_le_card hsub) (schwartz_zippel_deg_bound htop_ne htop_deg S)

end KT90BlackBoxFactoring

end PNP.DSYBoundedDepthRootClosureAndKT90

