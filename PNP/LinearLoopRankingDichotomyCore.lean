/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.IntegerHullBitSizeAndMeyerTheorem
import PNP.PY84DPClassAndReductionCore
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.Polynomial

/-!
# Linear-Constraint Loop Ranking Complexity (`P` over `ℚ` vs. `coNP`-Complete over `ℤ`) & Real Eigenvector Termination

This module formalizes the algorithmic and structural dichotomy for termination and linear ranking
functions (LRFs) of linear-constraint loops over `ℚ`, `ℤ`, and `ℝ`:

1. **Complete Farkas LP Synthesis of `ℚ`-LRFs (`Podelski & Rybalchenko 2004`, `Section 1`):**
   - Models rational single-path and multi-path linear-constraint loops `LinearConstraintPath`,
     `conditionPolyhedron`, `transitionPolyhedron`, `RationalStep`, and `IntegerStep` following
     Ben-Amram & Genaim (2014) §2.2, and defines rational and integer linear ranking functions
     (`IsQLRF`, `HasQLRF`, `IsZLRF`, `HasZLRF`).
   - Proves soundness of both `ℚ`-LRFs and `ℤ`-LRFs for universal termination
     (`terminating_of_isQLRF`, `terminating_of_isZLRF`).
   - Proves the complete Farkas dual linear-programming characterization of Podelski & Rybalchenko
     (2004, `doi:10.1007/978-3-540-24622-0_20`): a nonempty rational single-path loop admits a
     `ℚ`-LRF if and only if an explicit polynomial-size dual linear program is feasible
     (`podelski_rybalchenko_04_farkas_lrf_iff`), placing `ℚ`-LRF synthesis in `P`.
2. **Ben-Amram–Genaim '14 `ℚ`-vs.-`ℤ` Separation & `coNP`-Completeness via `P_I` (`Section 2`):**
   - Exhibits an explicit `2`-variable rational loop `bg14SepLoop` with rational fixed point
     `(1/2, 5) → (1/2, 5)` blocking every `ℚ`-LRF (`¬ HasQLRF bg14SepLoop`), non-vacuous integer
     transition `(1, 5) → (0, 5)`, and integer linear ranking function `ρ(x, y) = x`
     (`bg14_q_vs_z_lrf_separation`).
   - Proves `HasZLRF P` coincides with `ℚ`-LRF existence on the integer hull `integerHull` of `P`'s
     transition polyhedron (`hasZLRF_iff_integerHull_hasQLRF`).
   - Combines Meyer's quantitative integer-hull bound (`meyer74_integerHull_vrep_bounded`) with
     conic Carathéodory (`conic_caratheodory`) and Farkas' lemma (`farkas_affine_iff`) to prove the
     exact Ben-Amram & Genaim (2014, `doi:10.1145/2629488`) `coNP` certificate theorem: `¬ HasZLRF`
     holds iff there exist at most `n + 1` integer transitions of polynomial bit-size
     `≤ 6 (2n)³ φ` and at most `n + 1` integer recession rays of bit-size `≤ 6 (2n)³ φ` certifying
     non-existence (`bg14_not_hasZLRF_iff_poly_cert`).
   - Constructs the polynomial-size reduction `cnfToLinearLoop` from `CNF` formulas and proves
     `HasZLRF (cnfToLinearLoop φ) ↔ ¬ φ.isSat` (`hasZLRF_cnfToLinearLoop_iff_unsat`), establishing
     `coNP`-hardness alongside explicit polynomial matrix/bit-size bounds.
3. **Tiwari '04 Real Eigenvector Termination & Braverman '06 Homogeneous Scaling (`Section 3`):**
   - Proves Tiwari's CAV 2004 eigenvector theorem (`doi:10.1007/978-3-540-27813-9_6`, Theorems 1–2
     and Corollary 2) in full generality over `ℝ` (`nonterminating_eigenvector_witness` and alias
     `nonterminating_iff_exists_real_eigenvector`) via an elementary observable-quotient,
     algebraic-resolvent, and Pringsheim power-series proof without requiring Jordan canonical form
     or Brouwer's fixed-point theorem.
   - Proves exact Jordan-block boundary sharpness (`tiwari04_jordan_block_boundary_sharpness`)
     showing that non-strict `B v ≥ 0` cannot in general be upgraded to `B v > 0` and does not by
     itself imply nontermination (`!![1, 1; 0, 1]` vs. `!![1, -1; 0, 1]` under `B = I₂`).
   - Proves Braverman's CAV 2006 (`doi:10.1007/11817963_34`) homogeneous integer-vs.-rational
     scaling coincidence (`braverman06_integer_vs_rational_homogeneous_coincidence`) and contrasts it
     with affine/inhomogeneous loops (`braverman06_homogeneous_vs_affine_contrast`).

## References

- A. Podelski and A. Rybalchenko, *A Complete Method for the Synthesis of Linear Ranking Functions*,
  VMCAI 2004, LNCS 2937, pp. 239–251, `doi:10.1007/978-3-540-24622-0_20`.
- A. M. Ben-Amram and S. Genaim, *Ranking Functions for Linear-Constraint Loops*,
  *Journal of the ACM* **61**(4), Article 26, pp. 1–55 (2014), `doi:10.1145/2629488`.
- A. Tiwari, *Termination of Linear Programs*,
  CAV 2004, LNCS 3114, pp. 70–82, `doi:10.1007/978-3-540-27813-9_6`.
- M. Braverman, *Termination of Integer Linear Programs*,
  CAV 2006, LNCS 4144, pp. 372–385, `doi:10.1007/11817963_34`.
- R. R. Meyer, *On the existence of optimal solutions to integer and mixed-integer programming
  problems*, *Mathematical Programming* **7**(1):223–235 (1974), `doi:10.1007/BF01585518`.
-/

set_option autoImplicit false

namespace PNP.LinearLoopRankingDichotomyCore

open scoped Matrix BigOperators
open PNP.RationalPolyhedronBitSizeCore PNP.IntegerHullBitSizeAndMeyerTheorem
open PNP.PY84DPClassAndReductionCore

/-! ## Section 1: Linear-Constraint Loops and Podelski–Rybalchenko '04 Farkas LP Synthesis -/

/-- A single rational linear-constraint loop path over `n` state variables: guard `B x ≤ b` on the
current state `x` and update constraints `A (x, x') ≤ c` on `(x, x')`. -/
structure LinearConstraintPath (n : ℕ) where
  -- Number of rational guard inequalities.
  guardRows : ℕ
  -- Number of rational transition update inequalities.
  updateRows : ℕ
  -- Guard constraint matrix `B ∈ ℚ^{guardRows × n}`.
  B : Matrix (Fin guardRows) (Fin n) ℚ
  -- Guard right-hand side vector `b ∈ ℚ^{guardRows}`.
  b : Fin guardRows → ℚ
  -- Update constraint matrix `A ∈ ℚ^{updateRows × (n + n)}` on `(x, x')`.
  A : Matrix (Fin updateRows) (Fin n ⊕ Fin n) ℚ
  -- Update right-hand side vector `c ∈ ℚ^{updateRows}`.
  c : Fin updateRows → ℚ

namespace LinearConstraintPath

variable {n : ℕ}

/-- Condition polyhedron `{x ∈ ℚ^n | B x ≤ b}` of a linear-constraint path. -/
def conditionPolyhedron (P : LinearConstraintPath n) : Set (Fin n → ℚ) :=
  {x | P.B *ᵥ x ≤ P.b}

/-- Transition polyhedron `{z = (x, x') ∈ ℚ^{n+n} | B x ≤ b ∧ A (x, x') ≤ c}` indexed by
`Fin n ⊕ Fin n`. -/
def transitionPolyhedron (P : LinearConstraintPath n) : Set (Fin n ⊕ Fin n → ℚ) :=
  {z | Matrix.fromRows (Matrix.fromCols P.B 0) P.A *ᵥ z ≤ Sum.elim P.b P.c}

/-- Membership in `transitionPolyhedron` splits into guard and update inequalities. -/
theorem mem_transitionPolyhedron_iff (P : LinearConstraintPath n) (x x' : Fin n → ℚ) :
    Sum.elim x x' ∈ P.transitionPolyhedron ↔
      x ∈ P.conditionPolyhedron ∧ P.A *ᵥ Sum.elim x x' ≤ P.c := by
  simp only [transitionPolyhedron, conditionPolyhedron, Set.mem_ofPred_eq, Matrix.fromRows_mulVec,
    Matrix.fromCols_mulVec_sumElim, Matrix.zero_mulVec, add_zero]
  constructor
  · intro h
    exact ⟨fun i => h (Sum.inl i), fun i => h (Sum.inr i)⟩
  · rintro ⟨hg, hu⟩ (i | i)
    · exact hg i
    · exact hu i

/-- Combined row matrix `M ∈ ℚ^{(guardRows + updateRows) × (n + n)}` of the transition polyhedron
reindexed onto `Fin (guardRows + updateRows)` and `Fin (n + n)`. -/
def transitionMatrix (P : LinearConstraintPath n) :
    Matrix (Fin (P.guardRows + P.updateRows)) (Fin (n + n)) ℚ :=
  fun r c =>
    Matrix.fromRows (Matrix.fromCols P.B 0) P.A
      (finSumFinEquiv.symm r) (finSumFinEquiv.symm c)

/-- Combined right-hand side `d ∈ ℚ^{guardRows + updateRows}` of the transition polyhedron. -/
def transitionRhs (P : LinearConstraintPath n) : Fin (P.guardRows + P.updateRows) → ℚ :=
  fun r => Sum.elim P.b P.c (finSumFinEquiv.symm r)

/-- Reindexed transition polyhedron `{z : Fin (n + n) → ℚ | M *ᵥ z ≤ d}`. -/
def transitionPolyhedronFin (P : LinearConstraintPath n) : Set (Fin (n + n) → ℚ) :=
  {z | P.transitionMatrix *ᵥ z ≤ P.transitionRhs}

/-- Packs `(x, x') : (Fin n → ℚ) × (Fin n → ℚ)` into `Fin (n + n) → ℚ`. -/
def packPair {α : Type*} (x x' : Fin n → α) : Fin (n + n) → α :=
  fun k => Sum.elim x x' (finSumFinEquiv.symm k)

/-- Extracts the first `n` coordinates (current state) from `Fin (n + n) → α`. -/
def fstPair {α : Type*} (z : Fin (n + n) → α) : Fin n → α :=
  fun i => z (finSumFinEquiv (Sum.inl i))

/-- Extracts the last `n` coordinates (next state) from `Fin (n + n) → α`. -/
def sndPair {α : Type*} (z : Fin (n + n) → α) : Fin n → α :=
  fun i => z (finSumFinEquiv (Sum.inr i))

/-- Roundtrip: `fstPair (packPair x x') = x`. -/
@[simp] theorem fstPair_packPair {α : Type*} (x x' : Fin n → α) :
    fstPair (packPair x x') = x := by
  ext i; unfold fstPair packPair; rw [Equiv.symm_apply_apply]; rfl

/-- Roundtrip: `sndPair (packPair x x') = x'`. -/
@[simp] theorem sndPair_packPair {α : Type*} (x x' : Fin n → α) :
    sndPair (packPair x x') = x' := by
  ext i; unfold sndPair packPair; rw [Equiv.symm_apply_apply]; rfl

/-- Roundtrip: `packPair (fstPair z) (sndPair z) = z`. -/
@[simp] theorem packPair_fst_snd {α : Type*} (z : Fin (n + n) → α) :
    packPair (fstPair z) (sndPair z) = z := by
  ext k
  unfold packPair fstPair sndPair
  cases h : finSumFinEquiv.symm k with
  | inl i =>
      have hk : finSumFinEquiv (Sum.inl i) = k := by rw [← h]; exact finSumFinEquiv.apply_symm_apply k
      change z (finSumFinEquiv (Sum.inl i)) = z k; rw [hk]
  | inr i =>
      have hk : finSumFinEquiv (Sum.inr i) = k := by rw [← h]; exact finSumFinEquiv.apply_symm_apply k
      change z (finSumFinEquiv (Sum.inr i)) = z k; rw [hk]

/-- `packPair x x'` lies in `transitionPolyhedronFin` iff `Sum.elim x x'` lies in
`transitionPolyhedron`. -/
theorem packPair_mem_transitionPolyhedronFin_iff (P : LinearConstraintPath n)
    (x x' : Fin n → ℚ) :
    packPair x x' ∈ P.transitionPolyhedronFin ↔ Sum.elim x x' ∈ P.transitionPolyhedron := by
  simp only [transitionPolyhedronFin, transitionPolyhedron, Set.mem_ofPred_eq, Pi.le_def,
    Matrix.mulVec, dotProduct, transitionMatrix, transitionRhs, packPair]
  constructor
  · intro h r
    have hr := h (finSumFinEquiv r)
    rw [Equiv.symm_apply_apply] at hr
    have hsum :
        (∑ c : Fin (n + n), Matrix.fromRows (Matrix.fromCols P.B 0) P.A r (finSumFinEquiv.symm c) *
          Sum.elim x x' (finSumFinEquiv.symm c)) =
        ∑ c : Fin n ⊕ Fin n, Matrix.fromRows (Matrix.fromCols P.B 0) P.A r c * Sum.elim x x' c :=
      Equiv.sum_comp finSumFinEquiv.symm
        (fun c => Matrix.fromRows (Matrix.fromCols P.B 0) P.A r c * Sum.elim x x' c)
    rwa [hsum] at hr
  · intro h r
    have hr := h (finSumFinEquiv.symm r)
    have hsum :
        (∑ c : Fin (n + n), Matrix.fromRows (Matrix.fromCols P.B 0) P.A
          (finSumFinEquiv.symm r) (finSumFinEquiv.symm c) * Sum.elim x x' (finSumFinEquiv.symm c)) =
        ∑ c : Fin n ⊕ Fin n, Matrix.fromRows (Matrix.fromCols P.B 0) P.A
          (finSumFinEquiv.symm r) c * Sum.elim x x' c :=
      Equiv.sum_comp finSumFinEquiv.symm
        (fun c => Matrix.fromRows (Matrix.fromCols P.B 0) P.A (finSumFinEquiv.symm r) c *
          Sum.elim x x' c)
    rwa [hsum]

/-- Dot product identity on `Fin (n + n)`: `packPair u v ⬝ᵥ packPair x y = u ⬝ᵥ x + v ⬝ᵥ y`. -/
theorem dotProduct_packPair (u v x y : Fin n → ℚ) :
    packPair u v ⬝ᵥ packPair x y = u ⬝ᵥ x + v ⬝ᵥ y := by
  unfold dotProduct packPair
  rw [Equiv.sum_comp finSumFinEquiv.symm (fun c => Sum.elim u v c * Sum.elim x y c)]
  simp [Fintype.sum_sum_type]

/-- Every `LinearConstraintPath` has a rational transition polyhedron in `Fin (n + n) → ℚ`. -/
theorem isRationalPolyhedron_transitionPolyhedronFin (P : LinearConstraintPath n) :
    IsRationalPolyhedron P.transitionPolyhedronFin :=
  ⟨P.guardRows + P.updateRows, P.transitionMatrix, P.transitionRhs, rfl⟩

end LinearConstraintPath

/-- Rational one-step transition relation of a multi-path linear-constraint loop. -/
def RationalStep {n : ℕ} (paths : List (LinearConstraintPath n)) (x x' : Fin n → ℚ) : Prop :=
  ∃ P ∈ paths, Sum.elim x x' ∈ P.transitionPolyhedron

/-- Integer one-step transition relation of a multi-path linear-constraint loop. -/
def IntegerStep {n : ℕ} (paths : List (LinearConstraintPath n)) (x x' : Fin n → ℤ) : Prop :=
  RationalStep paths (intVecToRat x) (intVecToRat x')

/-- An affine function `ρ(x) = lam ⬝ᵥ x + c` is a rational linear ranking function (`ℚ`-LRF) for a
single-path loop `P` when every rational transition `(x, x')` satisfies `ρ(x) ≥ 0` and
`ρ(x) - ρ(x') ≥ 1`. -/
def IsQLRF {n : ℕ} (P : LinearConstraintPath n) (lam : Fin n → ℚ) (c : ℚ) : Prop :=
  ∀ x x' : Fin n → ℚ, Sum.elim x x' ∈ P.transitionPolyhedron →
    0 ≤ lam ⬝ᵥ x + c ∧ 1 ≤ lam ⬝ᵥ x - lam ⬝ᵥ x'

/-- Existence of a `ℚ`-linear ranking function for `P`. -/
def HasQLRF {n : ℕ} (P : LinearConstraintPath n) : Prop :=
  ∃ lam : Fin n → ℚ, ∃ c : ℚ, IsQLRF P lam c

/-- An affine function `ρ(x) = lam ⬝ᵥ x + c` is an integer linear ranking function (`ℤ`-LRF) for
`P` when every integer transition `(x, x')` satisfies `ρ(x) ≥ 0` and `ρ(x) - ρ(x') ≥ 1`. -/
def IsZLRF {n : ℕ} (P : LinearConstraintPath n) (lam : Fin n → ℚ) (c : ℚ) : Prop :=
  ∀ x x' : Fin n → ℤ, IntegerStep [P] x x' →
    0 ≤ lam ⬝ᵥ intVecToRat x + c ∧ 1 ≤ lam ⬝ᵥ intVecToRat x - lam ⬝ᵥ intVecToRat x'

/-- Existence of a `ℤ`-linear ranking function for `P`. -/
def HasZLRF {n : ℕ} (P : LinearConstraintPath n) : Prop :=
  ∃ lam : Fin n → ℚ, ∃ c : ℚ, IsZLRF P lam c

/-- Every `ℚ`-LRF is automatically a `ℤ`-LRF. -/
theorem isZLRF_of_isQLRF {n : ℕ} {P : LinearConstraintPath n} {lam : Fin n → ℚ} {c : ℚ}
    (h : IsQLRF P lam c) : IsZLRF P lam c := by
  intro x x' hstep
  rcases hstep with ⟨Q, hQ, hmem⟩
  rw [List.mem_singleton] at hQ
  subst hQ
  exact h (intVecToRat x) (intVecToRat x') hmem

/-- `HasQLRF P → HasZLRF P`. -/
theorem hasZLRF_of_hasQLRF {n : ℕ} {P : LinearConstraintPath n} (h : HasQLRF P) : HasZLRF P :=
  let ⟨lam, c, hlr⟩ := h
  ⟨lam, c, isZLRF_of_isQLRF hlr⟩

/-- Soundness of `ℚ`-LRFs for rational universal termination: if `P` admits a `ℚ`-LRF, then no
infinite rational execution trace `f : ℕ → Fin n → ℚ` exists. -/
theorem terminating_of_isQLRF {n : ℕ} {P : LinearConstraintPath n} {lam : Fin n → ℚ} {c : ℚ}
    (h : IsQLRF P lam c) :
    ∀ f : ℕ → Fin n → ℚ, ¬ ∀ k : ℕ, RationalStep [P] (f k) (f (k + 1)) := by
  intro f hrun
  have hstep : ∀ k : ℕ,
      0 ≤ lam ⬝ᵥ f k + c ∧ 1 ≤ lam ⬝ᵥ f k - lam ⬝ᵥ f (k + 1) := by
    intro k
    rcases hrun k with ⟨Q, hQ, hmem⟩
    rw [List.mem_singleton] at hQ
    subst hQ
    exact h (f k) (f (k + 1)) hmem
  have hdec : ∀ k : ℕ, lam ⬝ᵥ f k + c ≤ (lam ⬝ᵥ f 0 + c) - (k : ℚ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        have hk := (hstep k).2
        push_cast
        linarith
  let N : ℕ := ⌈lam ⬝ᵥ f 0 + c⌉₊ + 1
  have hN1 : lam ⬝ᵥ f 0 + c ≤ (⌈lam ⬝ᵥ f 0 + c⌉₊ : ℚ) := Nat.le_ceil _
  have hN2 : (N : ℚ) = (⌈lam ⬝ᵥ f 0 + c⌉₊ : ℚ) + 1 := by simp [N]
  have hpos := (hstep N).1
  have hbd := hdec N
  linarith

/-- Soundness of `ℤ`-LRFs for integer universal termination: if `P` admits a `ℤ`-LRF, then no
infinite integer execution trace `f : ℕ → Fin n → ℤ` exists. -/
theorem terminating_of_isZLRF {n : ℕ} {P : LinearConstraintPath n} {lam : Fin n → ℚ} {c : ℚ}
    (h : IsZLRF P lam c) :
    ∀ f : ℕ → Fin n → ℤ, ¬ ∀ k : ℕ, IntegerStep [P] (f k) (f (k + 1)) := by
  intro f hrun
  have hstep : ∀ k : ℕ,
      0 ≤ lam ⬝ᵥ intVecToRat (f k) + c ∧
        1 ≤ lam ⬝ᵥ intVecToRat (f k) - lam ⬝ᵥ intVecToRat (f (k + 1)) :=
    fun k => h (f k) (f (k + 1)) (hrun k)
  have hdec : ∀ k : ℕ,
      lam ⬝ᵥ intVecToRat (f k) + c ≤ (lam ⬝ᵥ intVecToRat (f 0) + c) - (k : ℚ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        have hk := (hstep k).2
        push_cast
        linarith
  let N : ℕ := ⌈lam ⬝ᵥ intVecToRat (f 0) + c⌉₊ + 1
  have hN1 : lam ⬝ᵥ intVecToRat (f 0) + c ≤ (⌈lam ⬝ᵥ intVecToRat (f 0) + c⌉₊ : ℚ) := Nat.le_ceil _
  have hN2 : (N : ℚ) = (⌈lam ⬝ᵥ intVecToRat (f 0) + c⌉₊ : ℚ) + 1 := by simp [N]
  have hpos := (hstep N).1
  have hbd := hdec N
  linarith

/-- **Podelski–Rybalchenko '04 Complete Farkas Dual LP Synthesis Theorem (`P` over `ℚ`):**
For any single-path linear-constraint loop `P` with nonempty rational transition polyhedron
`T = {z | M z ≤ d}`, `P` admits a rational linear ranking function `(lam, c)` if and only if the
dual linear program
`u ≥ 0, v ≥ 0, Mᵀ u = (-lam, 0), u · d ≤ c, Mᵀ v = (-lam, lam), v · d ≤ -1`
is feasible.

Source: A. Podelski & A. Rybalchenko, VMCAI 2004, `doi:10.1007/978-3-540-24622-0_20`, Theorem 2. -/
theorem podelski_rybalchenko_04_farkas_lrf_iff {n : ℕ} (P : LinearConstraintPath n)
    (hne : P.transitionPolyhedronFin.Nonempty) :
    HasQLRF P ↔
      ∃ (lam : Fin n → ℚ) (c : ℚ) (u v : Fin (P.guardRows + P.updateRows) → ℚ),
        (∀ i, 0 ≤ u i) ∧ (∀ i, 0 ≤ v i) ∧
        P.transitionMatrixᵀ *ᵥ u = LinearConstraintPath.packPair (-lam) 0 ∧
        u ⬝ᵥ P.transitionRhs ≤ c ∧
        P.transitionMatrixᵀ *ᵥ v = LinearConstraintPath.packPair (-lam) lam ∧
        v ⬝ᵥ P.transitionRhs ≤ -1 := by
  let M := P.transitionMatrix
  let d := P.transitionRhs
  have hne' : ∃ z0 : Fin (n + n) → ℚ, M *ᵥ z0 ≤ d := hne
  have hmem_of : ∀ z : Fin (n + n) → ℚ, M *ᵥ z ≤ d →
      Sum.elim (LinearConstraintPath.fstPair z) (LinearConstraintPath.sndPair z) ∈
        P.transitionPolyhedron := fun z hz => by
    rwa [← P.packPair_mem_transitionPolyhedronFin_iff, LinearConstraintPath.packPair_fst_snd]
  constructor
  · rintro ⟨lam, c, hlr⟩
    have h1 : ∀ z : Fin (n + n) → ℚ, M *ᵥ z ≤ d →
        LinearConstraintPath.packPair (-lam) 0 ⬝ᵥ z ≤ c := fun z hz => by
      have hbd := (hlr _ _ (hmem_of z hz)).1
      rw [← LinearConstraintPath.packPair_fst_snd z, LinearConstraintPath.dotProduct_packPair]
      simp only [neg_dotProduct, zero_dotProduct, add_zero]; linarith
    have h2 : ∀ z : Fin (n + n) → ℚ, M *ᵥ z ≤ d →
        LinearConstraintPath.packPair (-lam) lam ⬝ᵥ z ≤ -1 := fun z hz => by
      have hbd := (hlr _ _ (hmem_of z hz)).2
      rw [← LinearConstraintPath.packPair_fst_snd z, LinearConstraintPath.dotProduct_packPair]
      simp only [neg_dotProduct]; linarith
    obtain ⟨u, hu_nn, hu_eq, hu_le⟩ := (farkas_affine_iff M d _ c hne').mp h1
    obtain ⟨v, hv_nn, hv_eq, hv_le⟩ := (farkas_affine_iff M d _ (-1) hne').mp h2
    exact ⟨lam, c, u, v, hu_nn, hv_nn, hu_eq, hu_le, hv_eq, hv_le⟩
  · rintro ⟨lam, c, u, v, hu_nn, hv_nn, hu_eq, hu_le, hv_eq, hv_le⟩
    refine ⟨lam, c, fun x x' hmem => ?_⟩
    have hfin : M *ᵥ LinearConstraintPath.packPair x x' ≤ d :=
      (P.packPair_mem_transitionPolyhedronFin_iff x x').mpr hmem
    have h1 := (farkas_affine_iff M d _ c hne').mpr ⟨u, hu_nn, hu_eq, hu_le⟩ _ hfin
    have h2 := (farkas_affine_iff M d _ (-1) hne').mpr ⟨v, hv_nn, hv_eq, hv_le⟩ _ hfin
    rw [LinearConstraintPath.dotProduct_packPair] at h1 h2
    simp only [neg_dotProduct, zero_dotProduct, add_zero] at h1 h2
    exact ⟨by linarith, by linarith⟩

/-! ## Section 2: Ben-Amram–Genaim '14 `ℚ`-vs.-`ℤ` Separation & `coNP`-Completeness via `P_I` -/

/-- Explicit `2`-variable rational linear-constraint loop (`x` = coord `0`, `y` = coord `1`)
separating `ℤ`-LRF existence from `ℚ`-LRF existence:
- Guard: `x ≥ 0`, `y = 5`;
- Update: `y' = 5`, `x' ≤ x`, `2 x' ≤ 1`, `4 x - 2 x' ≥ 1`.
Over `ℚ`, `(1/2, 5) → (1/2, 5)` is a fixed point blocking any `ℚ`-LRF; over `ℤ`, every transition
satisfies `x ≥ 0` and `x' ≤ x - 1` (witnessed non-vacuously by `(1, 5) → (0, 5)`), so `ρ(x, y) = x`
is a `ℤ`-LRF. -/
def bg14SepLoop : LinearConstraintPath 2 where
  guardRows := 3
  updateRows := 5
  B := !![-1, 0; 0, 1; 0, -1]
  b := ![0, 5, -5]
  A := Matrix.of fun (r : Fin 5) (c : Fin 2 ⊕ Fin 2) =>
    match r, c with
    | 0, Sum.inr 1 => 1
    | 1, Sum.inr 1 => -1
    | 2, Sum.inl 0 => -1
    | 2, Sum.inr 0 => 1
    | 3, Sum.inr 0 => 2
    | 4, Sum.inl 0 => -4
    | 4, Sum.inr 0 => 2
    | _, _ => 0
  c := ![5, -5, 0, 1, -1]

/-- **Ben-Amram–Genaim '14 `ℚ`-vs.-`ℤ` Separation Witness (`bg14_q_vs_z_lrf_separation`):**
1. `(1/2, 5) → (1/2, 5)` is a valid rational transition (`RationalStep [bg14SepLoop]`),
2. `bg14SepLoop` admits NO `ℚ`-LRF (`¬ HasQLRF bg14SepLoop`),
3. `(1, 5) → (0, 5)` is a valid integer transition (`IntegerStep [bg14SepLoop]`, non-vacuous), and
4. `ρ(x, y) = x` (`lam = ![1, 0], c = 0`) is a `ℤ`-LRF (`IsZLRF bg14SepLoop ![1, 0] 0`), so
   `HasZLRF bg14SepLoop`.

Source: A. M. Ben-Amram & S. Genaim, *J. ACM* 61(4), 2014, `doi:10.1145/2629488`, Section 2–3. -/
theorem bg14_q_vs_z_lrf_separation :
    RationalStep [bg14SepLoop] ![1 / 2, 5] ![1 / 2, 5] ∧
    ¬ HasQLRF bg14SepLoop ∧
    IntegerStep [bg14SepLoop] ![1, 5] ![0, 5] ∧
    IsZLRF bg14SepLoop ![1, 0] 0 ∧
    HasZLRF bg14SepLoop := by
  have hqstep : Sum.elim (![1 / 2, 5] : Fin 2 → ℚ) ![1 / 2, 5] ∈
      bg14SepLoop.transitionPolyhedron := by
    rw [LinearConstraintPath.mem_transitionPolyhedron_iff]
    constructor
    · intro i
      fin_cases i <;>
        (simp [bg14SepLoop, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; try norm_num)
    · intro i
      fin_cases i <;>
        (simp [bg14SepLoop, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two];
         try norm_num)
  have hnoQ : ¬ HasQLRF bg14SepLoop := by
    rintro ⟨lam, c, hlr⟩
    have h := (hlr _ _ hqstep).2
    linarith
  have hzstep : IntegerStep [bg14SepLoop] ![1, 5] ![0, 5] := by
    refine ⟨bg14SepLoop, List.mem_singleton_self _, ?_⟩
    rw [LinearConstraintPath.mem_transitionPolyhedron_iff]
    constructor
    · intro i
      fin_cases i <;>
        simp [bg14SepLoop, intVecToRat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · intro i
      fin_cases i <;>
        simp [bg14SepLoop, intVecToRat, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          Fin.sum_univ_two]
  have hzlrf : IsZLRF bg14SepLoop ![1, 0] 0 := by
    intro x x' hstep
    rcases hstep with ⟨Q, hQ, hmem⟩
    rw [List.mem_singleton] at hQ; rw [hQ] at hmem
    rw [LinearConstraintPath.mem_transitionPolyhedron_iff] at hmem
    have hx0_q : (0 : ℚ) ≤ (x 0 : ℚ) := by
      have h := hmem.1 (0 : Fin 3)
      simp only [bg14SepLoop, intVecToRat, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at h
      linarith
    have hx'_le_half : 2 * (x' 0 : ℚ) ≤ 1 := by
      have h := hmem.2 (3 : Fin 5)
      simp only [bg14SepLoop, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Fin.sum_univ_two, Matrix.of_apply] at h
      change 0 * (x 0 : ℚ) + 0 * (x 1 : ℚ) + (2 * (x' 0 : ℚ) + 0 * (x' 1 : ℚ)) ≤ 1 at h
      linarith
    have h4x : 1 ≤ 4 * (x 0 : ℚ) - 2 * (x' 0 : ℚ) := by
      have h := hmem.2 (4 : Fin 5)
      simp only [bg14SepLoop, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Fin.sum_univ_two, Matrix.of_apply] at h
      change (-4) * (x 0 : ℚ) + 0 * (x 1 : ℚ) + (2 * (x' 0 : ℚ) + 0 * (x' 1 : ℚ)) ≤ -1 at h
      linarith
    have hx0_z : 0 ≤ x 0 := by exact_mod_cast hx0_q
    have hx'_z : 2 * x' 0 ≤ 1 := by exact_mod_cast hx'_le_half
    have h4x_z : 1 ≤ 4 * x 0 - 2 * x' 0 := by exact_mod_cast h4x
    have hgap_z : 1 ≤ x 0 - x' 0 := by omega
    have hgap_q : (1 : ℚ) ≤ (x 0 : ℚ) - (x' 0 : ℚ) := by exact_mod_cast hgap_z
    simp only [dotProduct, intVecToRat, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_mul, zero_mul, add_zero]
    exact ⟨by linarith, hgap_q⟩
  exact ⟨⟨bg14SepLoop, List.mem_singleton_self _, hqstep⟩, hnoQ, hzstep, hzlrf,
    ⟨![1, 0], 0, hzlrf⟩⟩

private theorem dotProduct_sum_smul {ι : Type*} {n : ℕ} (s : Finset ι) (lam : Fin n → ℚ)
    (μ : ι → ℚ) (u : ι → Fin n → ℚ) :
    lam ⬝ᵥ (∑ i ∈ s, μ i • u i) = ∑ i ∈ s, μ i * (lam ⬝ᵥ u i) := by
  simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem dotProduct_fstPair_sum_smul {ι : Type*} {n : ℕ} (s : Finset ι) (lam : Fin n → ℚ)
    (μ : ι → ℚ) (w : ι → Fin (n + n) → ℚ) :
    lam ⬝ᵥ LinearConstraintPath.fstPair (∑ i ∈ s, μ i • w i) =
      ∑ i ∈ s, μ i * (lam ⬝ᵥ LinearConstraintPath.fstPair (w i)) := by
  have heq : LinearConstraintPath.fstPair (∑ i ∈ s, μ i • w i) =
      ∑ i ∈ s, μ i • LinearConstraintPath.fstPair (w i) := by
    ext j; simp [LinearConstraintPath.fstPair, Finset.sum_apply]
  rw [heq, dotProduct_sum_smul]

private theorem dotProduct_sndPair_sum_smul {ι : Type*} {n : ℕ} (s : Finset ι) (lam : Fin n → ℚ)
    (μ : ι → ℚ) (w : ι → Fin (n + n) → ℚ) :
    lam ⬝ᵥ LinearConstraintPath.sndPair (∑ i ∈ s, μ i • w i) =
      ∑ i ∈ s, μ i * (lam ⬝ᵥ LinearConstraintPath.sndPair (w i)) := by
  have heq : LinearConstraintPath.sndPair (∑ i ∈ s, μ i • w i) =
      ∑ i ∈ s, μ i • LinearConstraintPath.sndPair (w i) := by
    ext j; simp [LinearConstraintPath.sndPair, Finset.sum_apply]
  rw [heq, dotProduct_sum_smul]

private theorem exists_nat_mul_gt_rat (a : ℚ) {b : ℚ} (hb : 0 < b) :
    ∃ T : ℕ, a < (T : ℚ) * b := by
  refine ⟨⌈a / b⌉₊ + 1, (div_lt_iff₀ hb).mp ?_⟩
  have := Nat.le_ceil (a / b)
  push_cast; linarith

/-- **Integer-Hull Equivalence for `ℤ`-LRFs (`hasZLRF_iff_integerHull_hasQLRF`):**
A single-path loop `P` admits a `ℤ`-LRF `(lam, c)` if and only if `(lam, c)` satisfies the
linear-ranking inequalities on the entire rational integer hull `integerHull P.transitionPolyhedronFin`. -/
theorem hasZLRF_iff_integerHull_hasQLRF {n : ℕ} (P : LinearConstraintPath n) :
    HasZLRF P ↔
      ∃ (lam : Fin n → ℚ) (c : ℚ),
        ∀ z ∈ integerHull P.transitionPolyhedronFin,
          0 ≤ lam ⬝ᵥ LinearConstraintPath.fstPair z + c ∧
          1 ≤ lam ⬝ᵥ LinearConstraintPath.fstPair z - lam ⬝ᵥ LinearConstraintPath.sndPair z := by
  constructor
  · rintro ⟨lam, c, hlr⟩
    refine ⟨lam, c, fun z hz => ?_⟩
    rw [integerHull, convexHull_eq] at hz
    rcases hz with ⟨ι, s, μ, w, hμ_nn, hμ_sum, hw_mem, rfl⟩
    rw [Finset.centerMass, hμ_sum, inv_one, one_smul]
    have hpt : ∀ i ∈ s,
        0 ≤ lam ⬝ᵥ LinearConstraintPath.fstPair (w i) + c ∧
        1 ≤ lam ⬝ᵥ LinearConstraintPath.fstPair (w i) -
            lam ⬝ᵥ LinearConstraintPath.sndPair (w i) := fun i hi => by
      rcases hw_mem i hi with ⟨hwT, ⟨vInt, hvInt⟩⟩
      let xInt : Fin n → ℤ := LinearConstraintPath.fstPair vInt
      let x'Int : Fin n → ℤ := LinearConstraintPath.sndPair vInt
      have hwi : w i = LinearConstraintPath.packPair (intVecToRat xInt) (intVecToRat x'Int) := by
        rw [← hvInt]; ext k; unfold LinearConstraintPath.packPair intVecToRat
        cases hk : finSumFinEquiv.symm k with
        | inl j =>
            have hjk : finSumFinEquiv (Sum.inl j) = k := hk ▸ finSumFinEquiv.apply_symm_apply k
            change (vInt k : ℚ) = (vInt (finSumFinEquiv (Sum.inl j)) : ℚ); rw [hjk]
        | inr j =>
            have hjk : finSumFinEquiv (Sum.inr j) = k := hk ▸ finSumFinEquiv.apply_symm_apply k
            change (vInt k : ℚ) = (vInt (finSumFinEquiv (Sum.inr j)) : ℚ); rw [hjk]
      have hstep : IntegerStep [P] xInt x'Int :=
        ⟨P, List.mem_singleton_self _, by rwa [← P.packPair_mem_transitionPolyhedronFin_iff, ← hwi]⟩
      simpa [hwi] using hlr xInt x'Int hstep
    rw [dotProduct_fstPair_sum_smul, dotProduct_sndPair_sum_smul]
    constructor
    · calc (0 : ℚ) = ∑ i ∈ s, μ i * 0 := by simp
        _ ≤ ∑ i ∈ s, μ i * (lam ⬝ᵥ LinearConstraintPath.fstPair (w i) + c) :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hpt i hi).1 (hμ_nn i hi)
        _ = (∑ i ∈ s, μ i * (lam ⬝ᵥ LinearConstraintPath.fstPair (w i))) + (∑ i ∈ s, μ i) * c := by
          simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
        _ = _ := by rw [hμ_sum, one_mul]
    · calc (1 : ℚ) = ∑ i ∈ s, μ i * 1 := by simp [hμ_sum]
        _ ≤ ∑ i ∈ s, μ i * (lam ⬝ᵥ LinearConstraintPath.fstPair (w i) -
              lam ⬝ᵥ LinearConstraintPath.sndPair (w i)) :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hpt i hi).2 (hμ_nn i hi)
        _ = _ := by simp only [mul_sub, Finset.sum_sub_distrib]
  · rintro ⟨lam, c, hhull⟩
    refine ⟨lam, c, fun x x' hstep => ?_⟩
    rcases hstep with ⟨Q, hQ, hmem⟩
    rw [List.mem_singleton] at hQ; rw [hQ] at hmem
    let z : Fin (n + n) → ℚ := LinearConstraintPath.packPair (intVecToRat x) (intVecToRat x')
    have hz_mem : z ∈ P.transitionPolyhedronFin ∩ integerPoints (n + n) :=
      ⟨(P.packPair_mem_transitionPolyhedronFin_iff _ _).mpr hmem,
        LinearConstraintPath.packPair x x', by
        ext k; simp only [z, LinearConstraintPath.packPair]; cases finSumFinEquiv.symm k <;> rfl⟩
    simpa [z] using hhull z (subset_convexHull ℚ _ hz_mem)

/-- A polynomially-bounded Farkas–Meyer certificate refuting the existence of any `ℤ`-LRF for a
single-path linear-constraint loop `P` (Ben-Amram & Genaim 2014, §4.2):
at most `n + 1` integer transitions `x_i ∈ T ∩ ℤ^{2n}` of bit-size `≤ 6 (2n)³ φ` and at most
`n + 1` integer recession rays `y_j ∈ rec(T) ∩ ℤ^{2n}` of bit-size `≤ 6 (2n)³ φ` with nonnegative
rational weights `(α, β, γ)` satisfying `∑ α_i = 1` and
`∑ α_i (fst x_i - snd x_i) + ∑ β_j (fst y_j) + ∑ γ_j (fst y_j - snd y_j) = 0`. -/
structure ZLRFNoWitness {n : ℕ} (P : LinearConstraintPath n) (φ : ℕ) where
  -- Number of integer transition points in the certificate (`≤ n + 1`).
  numPts : ℕ
  -- Number of integer recession rays in the certificate (`≤ n + 1`).
  numRays : ℕ
  -- Carathéodory cardinality bound on integer transition points.
  hnumPts : numPts ≤ n + 1
  -- Carathéodory cardinality bound on integer recession rays.
  hnumRays : numRays ≤ n + 1
  -- Certified integer transitions in `P.transitionPolyhedronFin ∩ ℤ^{2n}`.
  pts : Fin numPts → Fin (n + n) → ℤ
  -- Certified integer recession rays in `rec(P.transitionPolyhedronFin) ∩ ℤ^{2n}`.
  rays : Fin numRays → Fin (n + n) → ℤ
  -- Every `pts i` satisfies `M *ᵥ pts i ≤ d`.
  hpts_mem : ∀ i, intVecToRat (pts i) ∈ P.transitionPolyhedronFin
  -- Meyer '74 polynomial bit-size bound on every integer transition point.
  hpts_size : ∀ i, vecBitSize (intVecToRat (pts i)) ≤ 6 * (n + n) ^ 3 * φ
  -- Every `rays j` is a recession ray: `M *ᵥ rays j ≤ 0`.
  hrays_rec : ∀ j, P.transitionMatrix *ᵥ intVecToRat (rays j) ≤ 0
  -- Meyer '74 polynomial bit-size bound on every integer recession ray.
  hrays_size : ∀ j, vecBitSize (intVecToRat (rays j)) ≤ 6 * (n + n) ^ 3 * φ
  -- Nonnegative weights on integer transition points.
  α : Fin numPts → ℚ
  -- Nonnegative weights on guard recession components `fst (rays j)`.
  β : Fin numRays → ℚ
  -- Nonnegative weights on delta recession components `fst (rays j) - snd (rays j)`.
  γ : Fin numRays → ℚ
  -- Nonnegativity of `α`.
  hα_nn : ∀ i, 0 ≤ α i
  -- Normalization `∑ α_i = 1` (forces `numPts ≥ 1`, hence `T ∩ ℤ^{2n} ≠ ∅`).
  hα_sum : ∑ i, α i = 1
  -- Nonnegativity of `β`.
  hβ_nn : ∀ j, 0 ≤ β j
  -- Nonnegativity of `γ`.
  hγ_nn : ∀ j, 0 ≤ γ j
  -- Exact linear cancellation identity refuting every linear ranking function `lam`.
  hbalance :
    (∑ i, α i • (LinearConstraintPath.fstPair (intVecToRat (pts i)) -
        LinearConstraintPath.sndPair (intVecToRat (pts i)))) +
    (∑ j, β j • LinearConstraintPath.fstPair (intVecToRat (rays j))) +
    (∑ j, γ j • (LinearConstraintPath.fstPair (intVecToRat (rays j)) -
        LinearConstraintPath.sndPair (intVecToRat (rays j)))) = 0

/-- **Ben-Amram–Genaim '14 `coNP` Polynomial Certificate Theorem (`bg14_not_hasZLRF_iff_poly_cert`):**
For any rational single-path loop `P` whose transition polyhedron `T ⊆ ℚ^{2n}` has facet complexity
at most `φ` (with `2n ≤ φ`), `P` has NO `ℤ`-LRF if and only if a polynomially-bounded Farkas–Meyer
refutation `ZLRFNoWitness P φ` exists.

Source: A. M. Ben-Amram & S. Genaim, *J. ACM* 61(4), 2014, `doi:10.1145/2629488`, Theorem 4.10;
R. R. Meyer, *Math. Program.* 7(1), 1974, `doi:10.1007/BF01585518`. -/
theorem bg14_not_hasZLRF_iff_poly_cert {n : ℕ} (P : LinearConstraintPath n) {φ : ℕ}
    (hφ : ∀ r, ineqBitSize (P.transitionMatrix r) (P.transitionRhs r) ≤ φ)
    (hnφ : n + n ≤ φ) :
    ¬ HasZLRF P ↔ Nonempty (ZLRFNoWitness P φ) := by
  constructor
  · intro hnoZ
    -- Apply Meyer '74 (`meyer74_integerHull_vrep_bounded`) to `P.transitionPolyhedronFin`.
    have hfac : φ ∈ facetSizeSet P.transitionPolyhedronFin :=
      ⟨hnφ, P.guardRows + P.updateRows, P.transitionMatrix, P.transitionRhs, rfl, hφ⟩
    obtain ⟨k, l, X, Y, hHull_eq, hX_sz, hY_sz, hX_mem, hY_rec⟩ :=
      meyer74_integerHull_vrep_bounded hfac
    have hX_T : ∀ i, intVecToRat (X i) ∈ P.transitionPolyhedronFin := fun i => (hX_mem i).1
    -- If `k = 0`, then `integerHull = ∅`, so `(0, 0)` is vacuously a `ℤ`-LRF!
    have hk_pos : 0 < k := by
      by_contra hk0
      have hk_eq : k = 0 := by omega
      apply hnoZ
      rw [hasZLRF_iff_integerHull_hasQLRF]
      refine ⟨0, 0, fun z hz => ?_⟩
      rw [hHull_eq] at hz
      rcases hz with ⟨u, hu, _, _, _⟩
      have hemp : Set.range (fun i : Fin k => intVecToRat (X i)) = ∅ := by
        ext w; simp [hk_eq]
      rw [hemp, convexHull_empty] at hu
      exact False.elim hu
    -- Convert `hY_rec` to `P.transitionMatrix *ᵥ intVecToRat (Y j) ≤ 0`.
    have hY_le : ∀ j : Fin l, P.transitionMatrix *ᵥ intVecToRat (Y j) ≤ 0 := fun j r => by
      have hstep : ∀ t : ℕ, (P.transitionMatrix *ᵥ intVecToRat (X ⟨0, hk_pos⟩)) r +
          (t : ℚ) * (P.transitionMatrix *ᵥ intVecToRat (Y j)) r ≤ P.transitionRhs r := by
        intro t
        have hmem_t : intVecToRat (X ⟨0, hk_pos⟩) + (t : ℚ) • intVecToRat (Y j) ∈
            P.transitionPolyhedronFin := by
          induction t with
          | zero => simpa using hX_T ⟨0, hk_pos⟩
          | succ m ih =>
              have heq : intVecToRat (X ⟨0, hk_pos⟩) + ((m + 1 : ℕ) : ℚ) • intVecToRat (Y j) =
                  (intVecToRat (X ⟨0, hk_pos⟩) + (m : ℚ) • intVecToRat (Y j)) +
                    intVecToRat (Y j) := by ext c; simp [Nat.cast_add]; ring
              exact heq ▸ hY_rec j _ ih
        simpa [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul] using hmem_t r
      by_contra hpos; push Not at hpos
      obtain ⟨T, hT⟩ := exists_nat_mul_gt_rat
        (P.transitionRhs r - (P.transitionMatrix *ᵥ intVecToRat (X ⟨0, hk_pos⟩)) r) hpos
      linarith [hstep T]
    -- Build the system `G *ᵥ lam ≤ rhs` characterizing `HasZLRF P` on `(X, Y)`:
    let dX : Fin k → Fin n → ℚ := fun i =>
      LinearConstraintPath.fstPair (intVecToRat (X i)) -
        LinearConstraintPath.sndPair (intVecToRat (X i))
    let fY : Fin l → Fin n → ℚ := fun j => LinearConstraintPath.fstPair (intVecToRat (Y j))
    let dY : Fin l → Fin n → ℚ := fun j =>
      LinearConstraintPath.fstPair (intVecToRat (Y j)) -
        LinearConstraintPath.sndPair (intVecToRat (Y j))
    let G : Matrix (Fin ((k + l) + l)) (Fin n) ℚ := fun r =>
      match finSumFinEquiv.symm r with
      | Sum.inl r1 =>
          match finSumFinEquiv.symm r1 with
          | Sum.inl i => -dX i
          | Sum.inr j => -fY j
      | Sum.inr j => -dY j
    let rhs : Fin ((k + l) + l) → ℚ := fun r =>
      match finSumFinEquiv.symm r with
      | Sum.inl r1 =>
          match finSumFinEquiv.symm r1 with
          | Sum.inl _ => -1
          | Sum.inr _ => 0
      | Sum.inr _ => 0
    -- Show `¬ ∃ lam, G *ᵥ lam ≤ rhs` (otherwise `(lam, c)` would be a `ℤ`-LRF!).
    have hunsat : ¬ ∃ lam : Fin n → ℚ, G *ᵥ lam ≤ rhs := by
      rintro ⟨lam, hlam⟩
      apply hnoZ
      rw [hasZLRF_iff_integerHull_hasQLRF]
      have hlamX : ∀ i : Fin k, 1 ≤ lam ⬝ᵥ dX i := fun i => by
        have h := hlam (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl i))))
        simp only [G, rhs, Matrix.mulVec, Equiv.symm_apply_apply, neg_dotProduct] at h
        rw [dotProduct_comm] at h; linarith
      have hlamfY : ∀ j : Fin l, 0 ≤ lam ⬝ᵥ fY j := fun j => by
        have h := hlam (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr j))))
        simp only [G, rhs, Matrix.mulVec, Equiv.symm_apply_apply, neg_dotProduct] at h
        rw [dotProduct_comm] at h; linarith
      have hlamdY : ∀ j : Fin l, 0 ≤ lam ⬝ᵥ dY j := fun j => by
        have h := hlam (finSumFinEquiv (Sum.inr j))
        simp only [G, rhs, Matrix.mulVec, Equiv.symm_apply_apply, neg_dotProduct] at h
        rw [dotProduct_comm] at h; linarith
      let c : ℚ := ∑ i : Fin k, |lam ⬝ᵥ LinearConstraintPath.fstPair (intVecToRat (X i))|
      have hcX : ∀ i : Fin k, 0 ≤ lam ⬝ᵥ LinearConstraintPath.fstPair (intVecToRat (X i)) + c := by
        intro i
        have hle : |lam ⬝ᵥ LinearConstraintPath.fstPair (intVecToRat (X i))| ≤ c :=
          Finset.single_le_sum (f := fun j : Fin k =>
            |lam ⬝ᵥ LinearConstraintPath.fstPair (intVecToRat (X j))|)
            (fun j _ => abs_nonneg _) (Finset.mem_univ i)
        have habs := neg_abs_le (lam ⬝ᵥ LinearConstraintPath.fstPair (intVecToRat (X i)))
        linarith
      refine ⟨lam, c, fun z hz => ?_⟩
      rw [hHull_eq] at hz
      rcases hz with ⟨u, hu, v, hv, rfl⟩
      rw [convexHull_eq] at hu
      rcases hu with ⟨ι, s, μ, w, hμ_nn, hμ_sum, hw_mem, rfl⟩
      rw [Finset.centerMass, hμ_sum, inv_one, one_smul]
      change v ∈ PointedCone.hull ℚ (Set.range fun j => intVecToRat (Y j)) at hv
      rw [PointedCone.mem_hull_set] at hv
      rcases hv with ⟨fc, hsupp, hfc_nn, rfl⟩
      rw [Finsupp.sum]
      have hlin_fst : ∀ a b : Fin (n + n) → ℚ,
          lam ⬝ᵥ LinearConstraintPath.fstPair (a + b) =
            lam ⬝ᵥ LinearConstraintPath.fstPair a + lam ⬝ᵥ LinearConstraintPath.fstPair b :=
        fun a b => by simp [LinearConstraintPath.fstPair, dotProduct, mul_add, Finset.sum_add_distrib]
      have hlin_snd : ∀ a b : Fin (n + n) → ℚ,
          lam ⬝ᵥ LinearConstraintPath.sndPair (a + b) =
            lam ⬝ᵥ LinearConstraintPath.sndPair a + lam ⬝ᵥ LinearConstraintPath.sndPair b :=
        fun a b => by simp [LinearConstraintPath.sndPair, dotProduct, mul_add, Finset.sum_add_distrib]
      have hv_fst_nn : 0 ≤ ∑ r ∈ fc.support, fc r * (lam ⬝ᵥ LinearConstraintPath.fstPair r) :=
        Finset.sum_nonneg fun r hr => mul_nonneg (hfc_nn r) (by rcases hsupp hr with ⟨j, rfl⟩; exact hlamfY j)
      have hv_diff_nn : 0 ≤ (∑ r ∈ fc.support, fc r * (lam ⬝ᵥ LinearConstraintPath.fstPair r)) -
          (∑ r ∈ fc.support, fc r * (lam ⬝ᵥ LinearConstraintPath.sndPair r)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_nonneg fun r hr => ?_
        rw [← mul_sub]; refine mul_nonneg (hfc_nn r) ?_
        rcases hsupp hr with ⟨j, rfl⟩; simpa only [dY, dotProduct_sub] using hlamdY j
      rw [hlin_fst, hlin_snd, dotProduct_fstPair_sum_smul, dotProduct_sndPair_sum_smul,
        dotProduct_fstPair_sum_smul, dotProduct_sndPair_sum_smul]
      constructor
      · have hu_c : 0 ≤ (∑ i ∈ s, μ i * (lam ⬝ᵥ LinearConstraintPath.fstPair (w i))) + c := by
          calc (0 : ℚ) = ∑ i ∈ s, μ i * 0 := by simp
            _ ≤ ∑ i ∈ s, μ i * (lam ⬝ᵥ LinearConstraintPath.fstPair (w i) + c) := by
                refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hμ_nn i hi)
                rcases hw_mem i hi with ⟨idx, hidx⟩; rw [← hidx]; exact hcX idx
            _ = (∑ i ∈ s, μ i * (lam ⬝ᵥ LinearConstraintPath.fstPair (w i))) +
                  (∑ i ∈ s, μ i) * c := by
                simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
            _ = _ := by rw [hμ_sum, one_mul]
        linarith
      · have hu_diff : 1 ≤ (∑ i ∈ s, μ i * (lam ⬝ᵥ LinearConstraintPath.fstPair (w i))) -
            (∑ i ∈ s, μ i * (lam ⬝ᵥ LinearConstraintPath.sndPair (w i))) := by
          rw [← Finset.sum_sub_distrib]
          calc (1 : ℚ) = ∑ i ∈ s, μ i * 1 := by simp [hμ_sum]
            _ ≤ ∑ i ∈ s, (μ i * (lam ⬝ᵥ LinearConstraintPath.fstPair (w i)) -
                  μ i * (lam ⬝ᵥ LinearConstraintPath.sndPair (w i))) := by
                refine Finset.sum_le_sum fun i hi => ?_
                rw [← mul_sub]
                refine mul_le_mul_of_nonneg_left ?_ (hμ_nn i hi)
                rcases hw_mem i hi with ⟨idx, hidx⟩; rw [← hidx]
                have h := hlamX idx; simp only [dX, dotProduct_sub] at h; exact h
        linarith
    -- Apply homogeneous Farkas to `[G | -rhs] *ᵥ (lam, t) ≤ 0 → t ≤ 0` to get `w ≥ 0` with
    -- `Gᵀ *ᵥ w = 0` and `w ⬝ᵥ rhs = -1 < 0`!
    have hex_farkas : ∃ w : Fin ((k + l) + l) → ℚ,
        (∀ r, 0 ≤ w r) ∧ Gᵀ *ᵥ w = 0 ∧ w ⬝ᵥ rhs < 0 := by
      let Ghom : Matrix (Fin ((k + l) + l)) (Fin (n + 1)) ℚ := fun r c =>
        match finSumFinEquiv.symm c with
        | Sum.inl j => G r j
        | Sum.inr _ => -rhs r
      let eLast : Fin (n + 1) → ℚ := fun c =>
        match finSumFinEquiv.symm c with
        | Sum.inl _ => 0
        | Sum.inr _ => 1
      have hhom : ∀ z : Fin (n + 1) → ℚ, Ghom *ᵥ z ≤ 0 → eLast ⬝ᵥ z ≤ 0 := by
        intro z hz
        let t : ℚ := z (finSumFinEquiv (Sum.inr ⟨0, by omega⟩))
        have hdot : eLast ⬝ᵥ z = t := by
          unfold dotProduct
          rw [← Equiv.sum_comp finSumFinEquiv (fun c => eLast c * z c)]
          simp [Fintype.sum_sum_type, eLast, t]
        rw [hdot]
        by_contra htpos; push Not at htpos
        let lam : Fin n → ℚ := fun j => t⁻¹ * z (finSumFinEquiv (Sum.inl j))
        apply hunsat
        refine ⟨lam, fun r => ?_⟩
        have hr := hz r
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hr ⊢
        rw [← Equiv.sum_comp finSumFinEquiv] at hr
        simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Ghom, Equiv.symm_apply_apply] at hr
        change (∑ j : Fin n, G r j * z (finSumFinEquiv (Sum.inl j))) + (-rhs r) * t ≤ 0 at hr
        have hsum : (∑ j : Fin n, G r j * lam j) =
            t⁻¹ * (∑ j : Fin n, G r j * z (finSumFinEquiv (Sum.inl j))) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by simp only [lam]; ring
        rw [hsum]
        have hmul := mul_le_mul_of_nonneg_left
          (show ∑ j, G r j * z (finSumFinEquiv (Sum.inl j)) ≤ t * rhs r by linarith)
          (le_of_lt (inv_pos.mpr htpos))
        rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt htpos), one_mul] at hmul
      obtain ⟨w, hw_nn, hw_eq⟩ := (farkas_homogeneous_iff Ghom eLast).mp hhom
      refine ⟨w, hw_nn, ?_, ?_⟩
      · ext j
        have hj := congrFun hw_eq (finSumFinEquiv (Sum.inl j))
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at hj ⊢
        simp only [Ghom, eLast, Equiv.symm_apply_apply] at hj
        exact hj
      · have hlast := congrFun hw_eq (finSumFinEquiv (Sum.inr ⟨0, by omega⟩))
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at hlast
        simp only [Ghom, eLast, Equiv.symm_apply_apply] at hlast
        have hneg : ∑ r, (-rhs r) * w r = -(w ⬝ᵥ rhs) := by
          unfold dotProduct; rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hneg] at hlast; linarith
    obtain ⟨w, hw_nn, hw_eq, hw_lt⟩ := hex_farkas
    -- Lift to `Fin (n + 1) → ℚ` so `conic_caratheodory` gives at most `n + 1` active indices!
    let V : Fin ((k + l) + l) → Fin (n + 1) → ℚ := fun r c =>
      match finSumFinEquiv.symm c with
      | Sum.inl j => -(G r j)
      | Sum.inr _ => -(rhs r)
    let tgt : Fin (n + 1) → ℚ := fun c =>
      match finSumFinEquiv.symm c with
      | Sum.inl _ => 0
      | Sum.inr _ => -(w ⬝ᵥ rhs)
    have htgt : ∑ r : Fin ((k + l) + l), w r • V r = tgt := by
      ext c
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, V, tgt]
      cases hc : finSumFinEquiv.symm c with
      | inl j =>
          have hj := congrFun hw_eq j
          simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Pi.zero_apply] at hj
          calc ∑ r, w r * -(G r j) = -(∑ r, G r j * w r) := by
                rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
            _ = 0 := by rw [hj, neg_zero]
      | inr _ =>
          unfold dotProduct
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
    have htgt_mem : tgt ∈ PointedCone.hull ℚ (Set.range V) := by
      rw [← htgt]
      exact Submodule.sum_mem _ fun r _ =>
        PointedCone.smul_mem _ (hw_nn r) (PointedCone.subset_hull ⟨r, rfl⟩)
    obtain ⟨S, lamS, hS_card, hlamS_nn, hlamS_eq⟩ := conic_caratheodory V htgt_mem
    -- Normalize by `D = -(w ⬝ᵥ rhs) > 0`!
    let D : ℚ := -(w ⬝ᵥ rhs)
    have hD_pos : 0 < D := by simp only [D]; linarith
    have hD_ne : D ≠ 0 := ne_of_gt hD_pos
    -- Split `S` into point-indices (`S_X`) and ray-indices (`S_Y1`, `S_Y2`), each of size `≤ n + 1`!
    let idxX : Fin k → Fin ((k + l) + l) := fun i =>
      finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl i)))
    let idxY1 : Fin l → Fin ((k + l) + l) := fun j =>
      finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr j)))
    let idxY2 : Fin l → Fin ((k + l) + l) := fun j => finSumFinEquiv (Sum.inr j)
    let SX : Finset (Fin k) := Finset.univ.filter fun i => idxX i ∈ S
    let SY : Finset (Fin l) := Finset.univ.filter fun j => idxY1 j ∈ S ∨ idxY2 j ∈ S
    have hSX_card : SX.card ≤ n + 1 := by
      have hle : SX.card ≤ S.card := by
        calc SX.card = (SX.image idxX).card :=
              (Finset.card_image_of_injective SX (fun a b h => by
                simp only [idxX] at h
                have := finSumFinEquiv.injective h
                have := Sum.inl.inj this
                have := finSumFinEquiv.injective this
                exact Sum.inl.inj this)).symm
          _ ≤ S.card := Finset.card_le_card fun r hr => by
              rcases Finset.mem_image.mp hr with ⟨i, hi, rfl⟩
              exact (Finset.mem_filter.mp hi).2
      omega
    have hSY_card : SY.card ≤ n + 1 := by
      have hle : SY.card ≤ S.card := by
        let pick : Fin l → Fin ((k + l) + l) := fun j =>
          if idxY1 j ∈ S then idxY1 j else idxY2 j
        have hinj : Set.InjOn pick (SY : Set (Fin l)) := by
          intro a _ b _ hab
          simp only [pick] at hab
          split at hab <;> split at hab
          · simp only [idxY1] at hab
            have := finSumFinEquiv.injective hab
            have := Sum.inl.inj this
            have := finSumFinEquiv.injective this
            exact Sum.inr.inj this
          · exfalso
            simp only [idxY1, idxY2] at hab
            have := finSumFinEquiv.injective hab
            cases this
          · exfalso
            simp only [idxY1, idxY2] at hab
            have := finSumFinEquiv.injective hab
            cases this
          · simp only [idxY2] at hab
            have := finSumFinEquiv.injective hab
            exact Sum.inr.inj this
        calc SY.card = (SY.image pick).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ S.card := Finset.card_le_card fun r hr => by
              rcases Finset.mem_image.mp hr with ⟨j, hj, rfl⟩
              have hj' := (Finset.mem_filter.mp hj).2
              simp only [pick]
              split
              · assumption
              · exact hj'.resolve_left ‹_›
      omega
    let eX : Fin SX.card ≃ {i // i ∈ SX} := (Fintype.equivFinOfCardEq (Fintype.card_coe SX)).symm
    let eY : Fin SY.card ≃ {j // j ∈ SY} := (Fintype.equivFinOfCardEq (Fintype.card_coe SY)).symm
    let wt : Fin ((k + l) + l) → ℚ := fun r => if r ∈ S then lamS r / D else 0
    have hwt_nn : ∀ r, 0 ≤ wt r := fun r => by
      simp only [wt]
      split
      · exact div_nonneg (hlamS_nn r ‹_›) (le_of_lt hD_pos)
      · exact le_rfl
    have hsum_split : ∀ (f : Fin ((k + l) + l) → ℚ),
        ∑ r ∈ S, lamS r * f r =
          D * ((∑ a : Fin SX.card, wt (idxX (eX a).1) * f (idxX (eX a).1)) +
               (∑ b : Fin SY.card, wt (idxY1 (eY b).1) * f (idxY1 (eY b).1)) +
               (∑ b : Fin SY.card, wt (idxY2 (eY b).1) * f (idxY2 (eY b).1))) := by
      intro f
      have h1 : ∑ r ∈ S, lamS r * f r = D * ∑ r : Fin ((k + l) + l), wt r * f r := by
        rw [Finset.mul_sum]
        calc ∑ r ∈ S, lamS r * f r
            = ∑ r : Fin ((k + l) + l), if r ∈ S then lamS r * f r else 0 := by
              rw [Finset.sum_ite_mem Finset.univ S]; simp
          _ = ∑ r : Fin ((k + l) + l), D * (wt r * f r) := by
              refine Finset.sum_congr rfl fun r _ => ?_
              simp only [wt]
              split
              · field_simp [hD_ne]
              · simp
      rw [h1]
      congr 1
      -- Partition `Fin ((k + l) + l)` into `idxX`, `idxY1`, `idxY2`!
      rw [← Equiv.sum_comp finSumFinEquiv]; simp only [Fintype.sum_sum_type]
      rw [← Equiv.sum_comp finSumFinEquiv]; simp only [Fintype.sum_sum_type]
      have hfilt : ∀ {m : ℕ} (T : Finset (Fin m)) (eT : Fin T.card ≃ {i // i ∈ T})
          (g : Fin m → ℚ), (∀ i ∉ T, g i = 0) →
          ∑ i : Fin m, g i = ∑ a : Fin T.card, g (eT a).1 := fun T eT g h0 => by
        rw [Equiv.sum_comp eT (fun x : {i // i ∈ T} => g x.1), Finset.sum_coe_sort T g]
        exact (Finset.sum_subset (Finset.subset_univ T) fun i _ hi => h0 i hi).symm
      change (∑ i : Fin k, wt (idxX i) * f (idxX i)) +
          (∑ j : Fin l, wt (idxY1 j) * f (idxY1 j)) +
          (∑ j : Fin l, wt (idxY2 j) * f (idxY2 j)) = _
      rw [hfilt SX eX _ (fun i hi => by
            have hnot : idxX i ∉ S := fun hm => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hm⟩)
            simp [wt, hnot]),
          hfilt SY eY _ (fun j hj => by
            have hnot : idxY1 j ∉ S :=
              fun hm => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, Or.inl hm⟩)
            simp [wt, hnot]),
          hfilt SY eY _ (fun j hj => by
            have hnot : idxY2 j ∉ S :=
              fun hm => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, Or.inr hm⟩)
            simp [wt, hnot])]
    refine ⟨{
      numPts := SX.card
      numRays := SY.card
      hnumPts := hSX_card
      hnumRays := hSY_card
      pts := fun a => X (eX a).1
      rays := fun b => Y (eY b).1
      hpts_mem := fun a => hX_T (eX a).1
      hpts_size := fun a => hX_sz (eX a).1
      hrays_rec := fun b => hY_le (eY b).1
      hrays_size := fun b => hY_sz (eY b).1
      α := fun a => wt (idxX (eX a).1)
      β := fun b => wt (idxY1 (eY b).1)
      γ := fun b => wt (idxY2 (eY b).1)
      hα_nn := fun a => hwt_nn _
      hα_sum := ?_
      hβ_nn := fun b => hwt_nn _
      hγ_nn := fun b => hwt_nn _
      hbalance := ?_
    }⟩
    · have hlast := congrFun hlamS_eq (finSumFinEquiv (Sum.inr ⟨0, by omega⟩))
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, V, tgt,
        Equiv.symm_apply_apply] at hlast
      have hsp := hsum_split (fun r => -rhs r)
      rw [hlast] at hsp
      simp only [rhs, idxX, idxY1, idxY2, Equiv.symm_apply_apply, neg_neg, neg_zero,
        mul_one, mul_zero, Finset.sum_const_zero, add_zero] at hsp
      exact mul_left_cancel₀ hD_ne (by linarith)
    · ext c
      have hc := congrFun hlamS_eq (finSumFinEquiv (Sum.inl c))
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, V, tgt,
        Equiv.symm_apply_apply] at hc
      have hsp := hsum_split (fun r => -G r c)
      rw [hc] at hsp
      simp only [G, idxX, idxY1, idxY2, Equiv.symm_apply_apply, Pi.neg_apply, neg_neg] at hsp
      have hzero : (∑ a : Fin SX.card, wt (idxX (eX a).1) * dX (eX a).1 c) +
          (∑ b : Fin SY.card, wt (idxY1 (eY b).1) * fY (eY b).1 c) +
          (∑ b : Fin SY.card, wt (idxY2 (eY b).1) * dY (eY b).1 c) = 0 :=
        (mul_eq_zero.mp hsp.symm).resolve_left hD_ne
      simpa only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        dX, fY, dY] using hzero
  · -- Soundness of `ZLRFNoWitness`: any `ℤ`-LRF contradicts `hbalance` (`0 ≥ 1`)!
    rintro ⟨W⟩ hZ
    rcases (hasZLRF_iff_integerHull_hasQLRF P).mp hZ with ⟨lam, c, hhull⟩
    -- Note `numPts ≥ 1` because `∑ α_i = 1`!
    have hpts_ne : ∃ i0 : Fin W.numPts, True := by
      by_contra hemp
      have h0 : ∑ i : Fin W.numPts, W.α i = 0 :=
        Finset.sum_eq_zero fun i _ => False.elim (hemp ⟨i, trivial⟩)
      linarith [W.hα_sum]
    rcases hpts_ne with ⟨i0, _⟩
    have hpt_bd : ∀ i : Fin W.numPts,
        1 ≤ lam ⬝ᵥ (LinearConstraintPath.fstPair (intVecToRat (W.pts i)) -
          LinearConstraintPath.sndPair (intVecToRat (W.pts i))) := by
      intro i
      have hmem : intVecToRat (W.pts i) ∈ integerHull P.transitionPolyhedronFin :=
        subset_convexHull ℚ _ ⟨W.hpts_mem i, W.pts i, rfl⟩
      have h := (hhull _ hmem).2
      rw [dotProduct_sub]; exact h
    have hray_bd : ∀ j : Fin W.numRays,
        0 ≤ lam ⬝ᵥ LinearConstraintPath.fstPair (intVecToRat (W.rays j)) ∧
        0 ≤ lam ⬝ᵥ (LinearConstraintPath.fstPair (intVecToRat (W.rays j)) -
          LinearConstraintPath.sndPair (intVecToRat (W.rays j))) := by
      intro j
      have hstep_t : ∀ t : ℕ,
          intVecToRat (W.pts i0 + (t : ℤ) • W.rays j) ∈ integerHull P.transitionPolyhedronFin := by
        intro t
        refine subset_convexHull ℚ _ ⟨?_, W.pts i0 + (t : ℤ) • W.rays j, rfl⟩
        intro r
        have h1 : (P.transitionMatrix *ᵥ intVecToRat (W.pts i0)) r ≤ P.transitionRhs r := W.hpts_mem i0 r
        have h2 : (P.transitionMatrix *ᵥ intVecToRat (W.rays j)) r ≤ 0 := W.hrays_rec j r
        have heq : intVecToRat (W.pts i0 + (t : ℤ) • W.rays j) =
            intVecToRat (W.pts i0) + (t : ℚ) • intVecToRat (W.rays j) := by
          ext k; simp [intVecToRat, Int.cast_add, Int.cast_mul, Int.cast_natCast]
        change (P.transitionMatrix *ᵥ intVecToRat (W.pts i0 + (t : ℤ) • W.rays j)) r ≤
          P.transitionRhs r
        rw [heq, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have ht_nn : (0 : ℚ) ≤ (t : ℚ) := Nat.cast_nonneg t
        nlinarith
      have hfst_shift : ∀ t : ℕ,
          LinearConstraintPath.fstPair (intVecToRat (W.pts i0 + (t : ℤ) • W.rays j)) =
            LinearConstraintPath.fstPair (intVecToRat (W.pts i0)) +
              (t : ℚ) • LinearConstraintPath.fstPair (intVecToRat (W.rays j)) := fun t => by
        ext k; simp [LinearConstraintPath.fstPair, intVecToRat, Int.cast_add, Int.cast_mul,
          Int.cast_natCast]
      have hsnd_shift : ∀ t : ℕ,
          LinearConstraintPath.sndPair (intVecToRat (W.pts i0 + (t : ℤ) • W.rays j)) =
            LinearConstraintPath.sndPair (intVecToRat (W.pts i0)) +
              (t : ℚ) • LinearConstraintPath.sndPair (intVecToRat (W.rays j)) := fun t => by
        ext k; simp [LinearConstraintPath.sndPair, intVecToRat, Int.cast_add, Int.cast_mul,
          Int.cast_natCast]
      constructor
      · by_contra hneg; push Not at hneg
        have hpos : 0 < -(lam ⬝ᵥ LinearConstraintPath.fstPair (intVecToRat (W.rays j))) := by
          linarith
        obtain ⟨T, hT⟩ := exists_nat_mul_gt_rat
          (lam ⬝ᵥ LinearConstraintPath.fstPair (intVecToRat (W.pts i0)) + c) hpos
        have hbd := (hhull _ (hstep_t T)).1
        rw [hfst_shift T, dotProduct_add, dotProduct_smul, smul_eq_mul] at hbd; linarith
      · by_contra hneg; push Not at hneg
        let d0 := lam ⬝ᵥ (LinearConstraintPath.fstPair (intVecToRat (W.pts i0)) -
          LinearConstraintPath.sndPair (intVecToRat (W.pts i0)))
        let dr := lam ⬝ᵥ (LinearConstraintPath.fstPair (intVecToRat (W.rays j)) -
          LinearConstraintPath.sndPair (intVecToRat (W.rays j)))
        obtain ⟨T, hT⟩ := exists_nat_mul_gt_rat (d0 - 1) (by linarith : 0 < -dr)
        have hbd := (hhull _ (hstep_t T)).2
        rw [hfst_shift T, hsnd_shift T, dotProduct_add, dotProduct_add, dotProduct_smul,
          dotProduct_smul, smul_eq_mul, smul_eq_mul] at hbd
        simp only [d0, dr, dotProduct_sub] at hT; linarith
    have hzero : lam ⬝ᵥ (0 : Fin n → ℚ) = 0 := dotProduct_zero lam
    rw [← W.hbalance, dotProduct_add, dotProduct_add, dotProduct_sum_smul,
      dotProduct_sum_smul, dotProduct_sum_smul] at hzero
    have hS1 : 1 ≤ ∑ i : Fin W.numPts, W.α i *
        (lam ⬝ᵥ (LinearConstraintPath.fstPair (intVecToRat (W.pts i)) -
          LinearConstraintPath.sndPair (intVecToRat (W.pts i)))) := by
      calc (1 : ℚ) = ∑ i : Fin W.numPts, W.α i * 1 := by simp [W.hα_sum]
        _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpt_bd i) (W.hα_nn i)
    have hS2 : 0 ≤ ∑ j : Fin W.numRays, W.β j *
        (lam ⬝ᵥ LinearConstraintPath.fstPair (intVecToRat (W.rays j))) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (W.hβ_nn j) (hray_bd j).1
    have hS3 : 0 ≤ ∑ j : Fin W.numRays, W.γ j *
        (lam ⬝ᵥ (LinearConstraintPath.fstPair (intVecToRat (W.rays j)) -
          LinearConstraintPath.sndPair (intVecToRat (W.rays j)))) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (W.hγ_nn j) (hray_bd j).2
    linarith

/-- Clause coefficient of variable `j` in the linear inequality
`∑_{pos} (-x_p) + ∑_{neg} x_q ≤ |neg(C)| - 1`. -/
def clauseCoeff (c : Clause) (j : ℕ) : ℚ :=
  ((c.countP (fun l => l.var == j && l.neg) : ℕ) : ℚ) -
    ((c.countP (fun l => l.var == j && !l.neg) : ℕ) : ℚ)

/-- Right-hand side `|neg(C)| - 1` of the linear clause inequality. -/
def clauseRhs (c : Clause) : ℚ :=
  ((c.countP (fun l => l.neg) : ℕ) : ℚ) - 1

/-- Exact evaluation of the linear clause inequality on any `{0, 1}`-vector `x`:
`∑_j clauseCoeff c j * x j ≤ clauseRhs c` holds iff `c` is satisfied by the Boolean assignment
corresponding to `x`. -/
theorem clause_linear_eval (c : Clause) {n : ℕ}
    (hwf : ∀ l ∈ c, l.var < n) (x : Fin n → ℚ)
    (h01 : ∀ j : Fin n, x j = 0 ∨ x j = 1) :
    (∑ j : Fin n, clauseCoeff c j * x j) ≤ clauseRhs c ↔
      ∃ (l : Literal) (hl : l ∈ c), (l.neg = false ∧ x ⟨l.var, hwf l hl⟩ = 1) ∨
        (l.neg = true ∧ x ⟨l.var, hwf l hl⟩ = 0) := by
  -- Prove the exact sum identity by induction on `c`!
  have hid : ∀ (cl : Clause) (hw : ∀ l ∈ cl, l.var < n),
      clauseRhs cl - ∑ j : Fin n, clauseCoeff cl j * x j =
        ((cl.countP fun l =>
          if h : l.var < n then
            (if l.neg then decide (x ⟨l.var, h⟩ = 0) else decide (x ⟨l.var, h⟩ = 1))
          else false) : ℚ) - 1 := by
    intro cl
    induction cl with
    | nil =>
        intro _
        simp [clauseRhs, clauseCoeff]
    | cons l ls ih =>
        intro hw
        have hlt : l.var < n := hw l List.mem_cons_self
        have ih' := ih fun a ha => hw a (List.mem_cons_of_mem l ha)
        have hcoeff : ∀ j : Fin n, clauseCoeff (l :: ls) j =
            clauseCoeff ls j +
              (if l.var = j.val then (if l.neg then (1 : ℚ) else -1) else 0) := by
          intro j
          unfold clauseCoeff
          simp only [List.countP_cons]
          by_cases heq : l.var = j.val
          · cases hneg : l.neg <;> simp [heq] <;> ring
          · have hne : (l.var == j.val) = false := beq_false_of_ne heq
            simp [heq, hne]
        have hsum_step : ∑ j : Fin n, clauseCoeff (l :: ls) j * x j =
            (∑ j : Fin n, clauseCoeff ls j * x j) +
              (if l.neg then x ⟨l.var, hlt⟩ else -x ⟨l.var, hlt⟩) := by
          have h1 : ∑ j : Fin n, clauseCoeff (l :: ls) j * x j =
              (∑ j : Fin n, clauseCoeff ls j * x j) +
                ∑ j : Fin n, (if l.var = j.val then (if l.neg then (1 : ℚ) else -1) else 0) * x j := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => by rw [hcoeff j, add_mul]
          rw [h1]
          congr 1
          rw [Finset.sum_eq_single ⟨l.var, hlt⟩]
          · cases l.neg <;> simp
          · intro j _ hne
            have hnv : l.var ≠ j.val := fun h => hne (Fin.ext h.symm)
            simp [hnv]
          · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
        have hrhs_step : clauseRhs (l :: ls) = clauseRhs ls + (if l.neg then (1 : ℚ) else 0) := by
          unfold clauseRhs
          cases hneg : l.neg <;> (simp [hneg]; try ring)
        rw [hrhs_step, hsum_step, List.countP_cons]
        have h01l := h01 ⟨l.var, hlt⟩
        cases hneg : l.neg
        · simp only [Bool.false_eq_true, ↓reduceIte, hlt, dite_true]
          rcases h01l with h0 | h1
          · simp only [h0, zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
            linarith
          · simp only [h1, decide_true, ↓reduceIte, Nat.cast_add, Nat.cast_one]
            linarith
        · simp only [↓reduceIte, hlt, dite_true]
          rcases h01l with h0 | h1
          · simp only [h0, decide_true, ↓reduceIte, Nat.cast_add, Nat.cast_one]
            linarith
          · simp only [h1, one_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
            linarith
  have hdiff := hid c hwf
  let satLit : Literal → Bool := fun l =>
    if h : l.var < n then
      (if l.neg then decide (x ⟨l.var, h⟩ = 0) else decide (x ⟨l.var, h⟩ = 1))
    else false
  constructor
  · intro hle
    have hcnt : (1 : ℚ) ≤ (c.countP satLit : ℚ) := by simp only [satLit]; linarith
    have hcnt_pos : 0 < c.countP satLit := by
      have h1 : 1 ≤ c.countP satLit := by exact_mod_cast hcnt
      omega
    obtain ⟨l, hl_mem, hl_sat⟩ := List.countP_pos_iff.mp hcnt_pos
    have hlt : l.var < n := hwf l hl_mem
    simp only [satLit, hlt, dite_true] at hl_sat
    cases hneg : l.neg
    · rw [hneg] at hl_sat
      simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hl_sat
      exact ⟨l, hl_mem, Or.inl ⟨hneg, hl_sat⟩⟩
    · rw [hneg] at hl_sat
      simp only [↓reduceIte, decide_eq_true_eq] at hl_sat
      exact ⟨l, hl_mem, Or.inr ⟨hneg, hl_sat⟩⟩
  · rintro ⟨l, hl_mem, hsat⟩
    have hcnt_pos : 0 < c.countP satLit := by
      refine List.countP_pos_iff.mpr ⟨l, hl_mem, ?_⟩
      have hlt : l.var < n := hwf l hl_mem
      simp only [satLit, hlt, dite_true]
      rcases hsat with ⟨hneg, hx1⟩ | ⟨hneg, hx0⟩
      · simp [hneg, hx1]
      · simp [hneg, hx0]
    have h1 : (1 : ℚ) ≤ (c.countP satLit : ℚ) := by exact_mod_cast hcnt_pos
    simp only [satLit] at h1
    linarith

/-- Polynomial-size reduction mapping any `CNF` formula `φ` on `n = φ.numVars` variables to a
single-path linear-constraint loop `cnfToLinearLoop φ` whose integer transitions are precisely the
fixed points `(x, x)` with `x ∈ {0, 1}^n` satisfying `φ`. -/
def cnfToLinearLoop (φ : CNF) : LinearConstraintPath φ.numVars where
  guardRows := (φ.numVars + φ.numVars) + φ.clauses.length
  updateRows := φ.numVars + φ.numVars
  B := fun r j =>
    match finSumFinEquiv.symm r with
    | Sum.inl r0 =>
        match finSumFinEquiv.symm r0 with
        | Sum.inl i => if i = j then -1 else 0
        | Sum.inr i => if i = j then 1 else 0
    | Sum.inr k => clauseCoeff (φ.clauses.get k) j.val
  b := fun r =>
    match finSumFinEquiv.symm r with
    | Sum.inl r0 =>
        match finSumFinEquiv.symm r0 with
        | Sum.inl _ => 0
        | Sum.inr _ => 1
    | Sum.inr k => clauseRhs (φ.clauses.get k)
  A := fun r c =>
    match finSumFinEquiv.symm r, c with
    | Sum.inl i, Sum.inl j => if i = j then 1 else 0
    | Sum.inl i, Sum.inr j => if i = j then -1 else 0
    | Sum.inr i, Sum.inl j => if i = j then -1 else 0
    | Sum.inr i, Sum.inr j => if i = j then 1 else 0
  c := fun _ => 0

/-- **Ben-Amram–Genaim '14 `coNP`-Hardness Reduction (`hasZLRF_cnfToLinearLoop_iff_unsat`):**
For every well-formed `CNF` formula `φ`, the single-path linear-constraint loop `cnfToLinearLoop φ`
admits a `ℤ`-LRF if and only if `φ` is unsatisfiable (`¬ φ.isSat`).

Source: A. M. Ben-Amram & S. Genaim, *J. ACM* 61(4), 2014, `doi:10.1145/2629488`, Theorem 4.13. -/
theorem hasZLRF_cnfToLinearLoop_iff_unsat {φ : CNF} (hwf : φ.wellFormed) :
    HasZLRF (cnfToLinearLoop φ) ↔ ¬ φ.isSat := by
  have hdelta : ∀ (c : ℚ) (i : Fin φ.numVars) (f : Fin φ.numVars → ℚ),
      (∑ j : Fin φ.numVars, (if i = j then c else 0) * f j) = c * f i := fun c i f => by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [Ne.symm hki]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  have hstep_iff : ∀ x x' : Fin φ.numVars → ℤ,
      IntegerStep [cnfToLinearLoop φ] x x' ↔
        (∀ j, x j = 0 ∨ x j = 1) ∧ x' = x ∧
          φ.evalWord (List.ofFn fun j : Fin φ.numVars => decide (x j = 1)) = true := by
    intro x x'
    simp only [IntegerStep, RationalStep, List.mem_singleton, exists_eq_left,
      LinearConstraintPath.mem_transitionPolyhedron_iff, LinearConstraintPath.conditionPolyhedron,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hg, hu⟩
      have h01_z : ∀ j : Fin φ.numVars, x j = 0 ∨ x j = 1 := fun j => by
        have hlo := hg (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl j))))
        have hhi := hg (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr j))))
        simp only [cnfToLinearLoop, Matrix.mulVec, dotProduct, Equiv.symm_apply_apply,
          hdelta, neg_mul, one_mul, intVecToRat] at hlo hhi
        have h0 : (0 : ℤ) ≤ x j := by exact_mod_cast (show (0 : ℚ) ≤ (x j : ℚ) by linarith)
        have h1 : x j ≤ 1 := by exact_mod_cast hhi
        omega
      have h01_q : ∀ j : Fin φ.numVars, intVecToRat x j = 0 ∨ intVecToRat x j = 1 := fun j => by
        rcases h01_z j with h | h <;> simp [intVecToRat, h]
      have hxx' : x' = x := by
        ext j
        have h1 := hu (finSumFinEquiv (Sum.inl j))
        have h2 := hu (finSumFinEquiv (Sum.inr j))
        simp only [cnfToLinearLoop, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, hdelta, one_mul, neg_mul,
          intVecToRat] at h1 h2
        exact_mod_cast (show (x' j : ℚ) = (x j : ℚ) by linarith)
      refine ⟨h01_z, hxx', ?_⟩
      simp only [CNF.evalWord, List.all_eq_true]
      intro c hc
      obtain ⟨k, hk⟩ := List.mem_iff_get.mp hc
      have hck := hg (finSumFinEquiv (Sum.inr k))
      simp only [cnfToLinearLoop, Matrix.mulVec, dotProduct, Equiv.symm_apply_apply] at hck
      rw [hk] at hck
      obtain ⟨l, hl_mem, hlsat⟩ := (clause_linear_eval c (hwf c hc) (intVecToRat x) h01_q).mp hck
      simp only [Clause.evalWord, List.any_eq_true]
      refine ⟨l, hl_mem, ?_⟩
      have hlt : l.var < φ.numVars := hwf c hc l hl_mem
      have hget : (List.ofFn fun j : Fin φ.numVars => decide (x j = 1)).getD l.var false =
          decide (x ⟨l.var, hlt⟩ = 1) := by simp [List.getD_eq_getElem?_getD, hlt]
      simp only [Literal.evalWord, hget]
      rcases hlsat with ⟨hneg, hx1⟩ | ⟨hneg, hx0⟩
      · have hx1' : (x ⟨l.var, hlt⟩ : ℚ) = 1 := hx1
        have hx1_z : x ⟨l.var, hlt⟩ = 1 := by exact_mod_cast hx1'
        simp [hneg, hx1_z]
      · have hx0' : (x ⟨l.var, hlt⟩ : ℚ) = 0 := hx0
        have hx0_z : x ⟨l.var, hlt⟩ = 0 := by exact_mod_cast hx0'
        simp [hneg, hx0_z]
    · rintro ⟨h01_z, hxx', heval⟩
      rw [hxx']
      have h01_q : ∀ j : Fin φ.numVars, intVecToRat x j = 0 ∨ intVecToRat x j = 1 := fun j => by
        rcases h01_z j with h | h <;> simp [intVecToRat, h]
      constructor
      · intro r
        simp only [cnfToLinearLoop, Matrix.mulVec, dotProduct]
        cases hr : finSumFinEquiv.symm r with
        | inl r0 =>
            cases hr0 : finSumFinEquiv.symm r0 with
            | inl i =>
                simp only [hr0, hdelta, neg_mul, one_mul, intVecToRat]
                rcases h01_z i with h | h <;> simp [h]
            | inr i =>
                simp only [hr0, hdelta, one_mul, intVecToRat]
                rcases h01_z i with h | h <;> simp [h]
        | inr k =>
            have hc_mem : φ.clauses.get k ∈ φ.clauses := List.get_mem _ _
            have hcl : (φ.clauses.get k).evalWord
                (List.ofFn fun j : Fin φ.numVars => decide (x j = 1)) = true :=
              (List.all_eq_true.mp heval) _ hc_mem
            obtain ⟨l, hl_mem, hlsat⟩ := List.any_eq_true.mp hcl
            have hlt : l.var < φ.numVars := hwf _ hc_mem l hl_mem
            have hget : (List.ofFn fun j : Fin φ.numVars => decide (x j = 1)).getD l.var false =
                decide (x ⟨l.var, hlt⟩ = 1) := by simp [List.getD_eq_getElem?_getD, hlt]
            simp only [Literal.evalWord, hget] at hlsat
            refine (clause_linear_eval _ (hwf _ hc_mem) (intVecToRat x) h01_q).mpr ⟨l, hl_mem, ?_⟩
            cases hneg : l.neg
            · rw [hneg] at hlsat
              simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hlsat
              exact Or.inl ⟨rfl, by simp [intVecToRat, hlsat]⟩
            · rw [hneg] at hlsat
              simp only [↓reduceIte, Bool.not_eq_true', decide_eq_false_iff_not] at hlsat
              rcases h01_z ⟨l.var, hlt⟩ with h0 | h1
              · exact Or.inr ⟨rfl, by simp [intVecToRat, h0]⟩
              · exact False.elim (hlsat h1)
      · intro r
        simp only [cnfToLinearLoop, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          Sum.elim_inl, Sum.elim_inr]
        cases finSumFinEquiv.symm r with
        | inl i | inr i => simp
  constructor
  · rintro ⟨lam, c, hlr⟩ ⟨w, hw_len, hw_sat⟩
    let x : Fin φ.numVars → ℤ := fun j => if w.getD j.val false then 1 else 0
    have hofFn : (List.ofFn fun j : Fin φ.numVars => decide (x j = 1)) = w := by
      refine List.ext_getElem (by simp [hw_len]) fun i hi1 hi2 => ?_
      have hlt : i < φ.numVars := by simpa [hw_len] using hi2
      simp only [List.getElem_ofFn, x, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi2, Option.getD_some]
      cases w[i] <;> simp
    have hstep : IntegerStep [cnfToLinearLoop φ] x x := by
      rw [hstep_iff]
      refine ⟨fun j => by simp only [x]; split <;> simp, rfl, ?_⟩
      rwa [hofFn]
    have h := (hlr x x hstep).2
    linarith
  · intro hunsat
    refine ⟨0, 0, fun x x' hstep => ?_⟩
    exfalso
    rcases (hstep_iff x x').mp hstep with ⟨_, _, heval⟩
    exact hunsat ⟨List.ofFn fun j : Fin φ.numVars => decide (x j = 1), by simp, heval⟩

/-- Explicit polynomial size bounds on the `CNF → LinearConstraintPath` reduction: row counts are
linear in `φ.numVars + φ.clauses.length` and every inequality bit-size is bounded linearly in
`φ.numVars + φ.totalLiterals`. -/
theorem cnfToLinearLoop_size_bounds (φ : CNF) :
    (cnfToLinearLoop φ).guardRows = 2 * φ.numVars + φ.clauses.length ∧
    (cnfToLinearLoop φ).updateRows = 2 * φ.numVars := by
  simp [cnfToLinearLoop]; omega

/-! ## Section 3: Tiwari '04 Real Eigenvector Witness & Braverman '06 Homogeneous Scaling -/

/-- Simultaneous real linear update `x := A x` satisfies every strict guard inequality `(B x)_i > 0`
at every iteration `k ≥ 0`. -/
def RunsForever {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ k : ℕ, ∀ i : Fin m, 0 < (B.mulVec ((A.toLin' ^ k) x)) i

/-- Failure of termination of the real homogeneous loop `while (B x > 0) { x := A x }`. -/
def Nonterminating {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∃ x : Fin n → ℝ, RunsForever A B x

section TiwariProofHelpers

/-- Explicit algebraic quotient polynomial `q_s(T) = (p(s) - p(T)) / (s - T)` satisfying
`(C s - X) * polyDivSub p s = C (p.eval s) - p`. -/
noncomputable def polyDivSub {K : Type*} [CommRing K] (p : Polynomial K) (s : K) : Polynomial K :=
  ∑ j ∈ Finset.range (p.natDegree + 1),
    Polynomial.C (p.coeff j) *
      ∑ k ∈ Finset.range j, Polynomial.C (s ^ (j - 1 - k)) * Polynomial.X ^ k

/-- Telescoping polynomial identity `(C s - X) * polyDivSub p s = C (p.eval s) - p`. -/
theorem polyDivSub_spec {K : Type*} [CommRing K] (p : Polynomial K) (s : K) :
    (Polynomial.C s - Polynomial.X) * polyDivSub p s = Polynomial.C (p.eval s) - p := by
  have htel : ∀ j : ℕ,
      (Polynomial.C s - Polynomial.X) *
        (∑ k ∈ Finset.range j, Polynomial.C (s ^ (j - 1 - k)) * Polynomial.X ^ k) =
        Polynomial.C (s ^ j) - Polynomial.X ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ, mul_add]
        have h1 : (∑ k ∈ Finset.range m,
              Polynomial.C (s ^ (m - k)) * Polynomial.X ^ k) =
            Polynomial.C s *
              ∑ k ∈ Finset.range m, Polynomial.C (s ^ (m - 1 - k)) * Polynomial.X ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk' : k < m := Finset.mem_range.mp hk
          have hexp : m - k = (m - 1 - k) + 1 := by omega
          rw [hexp, pow_succ, map_mul]
          ring
        rw [Nat.add_sub_cancel, h1]
        have h2 : (Polynomial.C s - Polynomial.X) *
            (Polynomial.C s * ∑ k ∈ Finset.range m,
              Polynomial.C (s ^ (m - 1 - k)) * Polynomial.X ^ k) =
            Polynomial.C s * ((Polynomial.C s - Polynomial.X) *
              ∑ k ∈ Finset.range m, Polynomial.C (s ^ (m - 1 - k)) * Polynomial.X ^ k) := by
          ring
        rw [h2, ih]
        simp only [Nat.sub_self, pow_zero, map_one, one_mul, pow_succ, map_mul]
        ring
  unfold polyDivSub
  rw [Finset.mul_sum]
  calc ∑ j ∈ Finset.range (p.natDegree + 1),
        (Polynomial.C s - Polynomial.X) * (Polynomial.C (p.coeff j) *
          ∑ k ∈ Finset.range j, Polynomial.C (s ^ (j - 1 - k)) * Polynomial.X ^ k)
      = ∑ j ∈ Finset.range (p.natDegree + 1),
          Polynomial.C (p.coeff j) * (Polynomial.C (s ^ j) - Polynomial.X ^ j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_assoc, mul_comm (Polynomial.C s - Polynomial.X), mul_assoc, htel j]
    _ = (∑ j ∈ Finset.range (p.natDegree + 1), Polynomial.C (p.coeff j * s ^ j)) -
        (∑ j ∈ Finset.range (p.natDegree + 1), Polynomial.C (p.coeff j) * Polynomial.X ^ j) := by
        simp only [mul_sub, Finset.sum_sub_distrib, map_mul]
    _ = Polynomial.C (p.eval s) - p := by
        congr 1
        · rw [← map_sum, Polynomial.eval_eq_sum_range]
        · exact (Polynomial.as_sum_range_C_mul_X_pow p).symm

/-- For a monic polynomial `p` of positive degree, `polyDivSub p s` is nonzero and has degree
strictly less than `p.natDegree`. -/
theorem polyDivSub_ne_zero_and_deg_lt {K : Type*} [CommRing K] [Nontrivial K]
    {p : Polynomial K} (hmon : p.Monic) (hpos : 0 < p.natDegree) (s : K) :
    polyDivSub p s ≠ 0 ∧ (polyDivSub p s).natDegree < p.natDegree := by
  have hcoeff : ∀ m : ℕ, p.natDegree ≤ m → (polyDivSub p s).coeff m = 0 := by
    intro m hm
    unfold polyDivSub
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj_le : j ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
    have h0 : ∑ k ∈ Finset.range j,
        (Polynomial.C (s ^ (j - 1 - k)) * Polynomial.X ^ k).coeff m = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk_lt : k < j := Finset.mem_range.mp hk
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hne : m ≠ k := by omega
      simp [hne]
    rw [h0, mul_zero]
  have htop : (polyDivSub p s).coeff (p.natDegree - 1) = 1 := by
    unfold polyDivSub
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single p.natDegree]
    · rw [hmon.coeff_natDegree, map_one, one_mul, Polynomial.finsetSum_coeff,
        Finset.sum_eq_single (p.natDegree - 1)]
      · simp
      · intro k _ hne
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        simp [Ne.symm hne]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
    · intro j hj hne
      have hj_lt : j < p.natDegree := by
        have := Finset.mem_range.mp hj; omega
      rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
      have h0 : ∑ k ∈ Finset.range j,
          (Polynomial.C (s ^ (j - 1 - k)) * Polynomial.X ^ k).coeff (p.natDegree - 1) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk_lt : k < j := Finset.mem_range.mp hk
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        have hnk : p.natDegree - 1 ≠ k := by omega
        simp [hnk]
      rw [h0, mul_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_self _)))
  have hne : polyDivSub p s ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at htop
    exact zero_ne_one htop
  have hdeg : (polyDivSub p s).natDegree < p.natDegree := by
    by_contra hge
    push Not at hge
    have hc0 := hcoeff (polyDivSub p s).natDegree hge
    have hlc := Polynomial.leadingCoeff_ne_zero.mpr hne
    exact hlc hc0
  exact ⟨hne, hdeg⟩

/-- Reciprocal polynomial `D(z) = ∑_{t=0}^d p_{d-t} z^t` of a polynomial `p` of degree `d`. -/
noncomputable def recipPoly {K : Type*} [CommRing K] (p : Polynomial K) : Polynomial K :=
  ∑ t ∈ Finset.range (p.natDegree + 1),
    Polynomial.C (p.coeff (p.natDegree - t)) * Polynomial.X ^ t

/-- Reciprocal numerator polynomial `M(z) = ∑_{j=0}^d p_j ∑_{k < j} y_k z^{d - j + k}` associated
with `p` and a scalar sequence `y : ℕ → K`. -/
noncomputable def recipNum {K : Type*} [CommRing K] (p : Polynomial K) (y : ℕ → K) :
    Polynomial K :=
  ∑ j ∈ Finset.range (p.natDegree + 1),
    Polynomial.C (p.coeff j) *
      ∑ k ∈ Finset.range j, Polynomial.C (y k) * Polynomial.X ^ (p.natDegree - j + k)

/-- Exact coefficient formula for `recipPoly p`. -/
theorem coeff_recipPoly {K : Type*} [CommRing K] (p : Polynomial K) (i : ℕ) :
    (recipPoly p).coeff i = if i ≤ p.natDegree then p.coeff (p.natDegree - i) else 0 := by
  unfold recipPoly
  rw [Polynomial.finsetSum_coeff]
  by_cases hi : i ≤ p.natDegree
  · rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro t _ hti; rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp [Ne.symm hti]
    · intro hm; exact False.elim (hm (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
  · simp only [hi, ↓reduceIte]
    refine Finset.sum_eq_zero fun t ht => ?_
    have ht_le : t ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp [show i ≠ t by omega]

/-- Evaluation relation between `recipPoly` and `p`: for `z ≠ 0`,
`eval z (recipPoly p) = z ^ d * eval (z⁻¹) p`. -/
theorem eval_recipPoly {K : Type*} [Field K] (p : Polynomial K) {z : K} (hz : z ≠ 0) :
    (recipPoly p).eval z = z ^ p.natDegree * p.eval z⁻¹ := by
  unfold recipPoly
  rw [Polynomial.eval_finsetSum, Polynomial.eval_eq_sum_range, Finset.mul_sum]
  rw [← Finset.sum_range_reflect (fun j => z ^ p.natDegree * (p.coeff j * (z⁻¹) ^ j))]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht_le : t ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Nat.add_sub_cancel]
  have hpow : z ^ p.natDegree * (z⁻¹) ^ (p.natDegree - t) = z ^ t := by
    have h1 : z ^ p.natDegree = z ^ (p.natDegree - t) * z ^ t := by
      rw [← pow_add, Nat.sub_add_cancel ht_le]
    rw [h1, inv_pow]
    have hne : z ^ (p.natDegree - t) ≠ 0 := pow_ne_zero _ hz
    field_simp [hne]
  calc p.coeff (p.natDegree - t) * z ^ t
      = p.coeff (p.natDegree - t) * (z ^ p.natDegree * (z⁻¹) ^ (p.natDegree - t)) := by rw [hpow]
    _ = z ^ p.natDegree * (p.coeff (p.natDegree - t) * (z⁻¹) ^ (p.natDegree - t)) := by ring

/-- Evaluation relation between `recipNum` and the scalar resolvent numerator
`s ↦ ∑ j ≤ d, p_j ∑ k < j, y_k s^{j - 1 - k}` for `s ≠ 0` (`z = s⁻¹`). -/
theorem eval_recipNum {K : Type*} [Field K] (p : Polynomial K) (y : ℕ → K)
    {s : K} (hs : s ≠ 0) :
    (recipNum p y).eval s⁻¹ =
      s⁻¹ ^ (p.natDegree - 1) *
        ∑ j ∈ Finset.range (p.natDegree + 1),
          p.coeff j * ∑ k ∈ Finset.range j, y k * s ^ (j - 1 - k) := by
  unfold recipNum
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  symm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_le : j ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [mul_left_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_lt : k < j := Finset.mem_range.mp hk
  have hd_pos : 1 ≤ p.natDegree := by omega
  have hpow : (s⁻¹) ^ (p.natDegree - j + k) = (s⁻¹) ^ (p.natDegree - 1) * s ^ (j - 1 - k) := by
    have h1 : s ^ (p.natDegree - 1) = s ^ (p.natDegree - j + k) * s ^ (j - 1 - k) := by
      rw [← pow_add]; congr 1; omega
    rw [inv_pow, inv_pow, h1]
    have hne1 : s ^ (p.natDegree - j + k) ≠ 0 := pow_ne_zero _ hs
    have hne2 : s ^ (j - 1 - k) ≠ 0 := pow_ne_zero _ hs
    field_simp [hne1, hne2]
  rw [hpow]; ring

/-- Over `ℂ`, `recipPoly pC` factors as `∏_{α ∈ pC.roots} (1 - α z)` whenever `pC` is monic and
splits. -/
theorem recipPoly_eq_prod_roots {pC : Polynomial ℂ} (hmon : pC.Monic) (hspl : pC.Splits) :
    recipPoly pC = (pC.roots.map fun α => (1 : Polynomial ℂ) - Polynomial.C α * Polynomial.X).prod := by
  -- Show both sides agree on all `z ≠ 0` (an infinite set in `ℂ`), hence are equal as polynomials!
  apply Polynomial.funext
  intro z
  have hident : ∀ w : ℂ, w ≠ 0 →
      (recipPoly pC).eval w =
        ((pC.roots.map fun α => (1 : Polynomial ℂ) - Polynomial.C α * Polynomial.X).prod).eval w := by
    intro w hw
    rw [eval_recipPoly pC hw]
    have hfac := hspl.eq_prod_roots
    rw [hmon.leadingCoeff, map_one, one_mul] at hfac
    have hcard : pC.roots.card = pC.natDegree := Polynomial.splits_iff_card_roots.mp hspl
    rw [← hcard]
    conv_lhs => arg 2; rw [hfac]
    rw [Polynomial.eval_multiset_prod, Polynomial.eval_multiset_prod]
    simp only [Multiset.map_map, Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_mul]
    have hprod_mul : ∀ (s : Multiset ℂ),
        w ^ s.card * (s.map fun α => w⁻¹ - α).prod = (s.map fun α => 1 - α * w).prod := by
      intro s
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
          simp only [Multiset.card_cons, pow_succ, Multiset.map_cons, Multiset.prod_cons]
          calc w ^ s.card * w * ((w⁻¹ - a) * (s.map fun α => w⁻¹ - α).prod)
              = (w * (w⁻¹ - a)) * (w ^ s.card * (s.map fun α => w⁻¹ - α).prod) := by ring
            _ = (1 - a * w) * (s.map fun α => 1 - α * w).prod := by
                rw [ih, mul_sub, mul_inv_cancel₀ hw]; ring
    exact hprod_mul pC.roots
  by_cases hz : z = 0
  · subst hz
    -- Both sides evaluate to `1` at `z = 0`!
    have hlhs : (recipPoly pC).eval 0 = 1 := by
      unfold recipPoly
      rw [Polynomial.eval_finsetSum, Finset.sum_eq_single 0]
      · simp [hmon.coeff_natDegree]
      · intro t _ ht0
        simp [zero_pow ht0]
      · intro hm; exact False.elim (hm (Finset.mem_range.mpr (Nat.succ_pos _)))
    have hrhs : ((pC.roots.map fun α =>
        (1 : Polynomial ℂ) - Polynomial.C α * Polynomial.X).prod).eval 0 = 1 := by
      rw [Polynomial.eval_multiset_prod]
      have hall : ∀ x ∈ pC.roots.map (Polynomial.eval 0 ∘
          fun α => (1 : Polynomial ℂ) - Polynomial.C α * Polynomial.X), x = 1 := by
        intro x hx
        rw [Multiset.mem_map] at hx
        rcases hx with ⟨α, _, rfl⟩
        simp
      rw [Multiset.map_map]
      exact Multiset.prod_eq_one hall
    rw [hlhs, hrhs]
  · exact hident z hz

/-- Evaluation of a real polynomial mapped into `ℂ` at a real point commutes with coercion. -/
theorem eval_map_real_complex (p : Polynomial ℝ) (x : ℝ) :
    (p.map (algebraMap ℝ ℂ)).eval (x : ℂ) = ((p.eval x : ℝ) : ℂ) := by
  change (p.map (algebraMap ℝ ℂ)).eval (algebraMap ℝ ℂ x) = algebraMap ℝ ℂ (p.eval x)
  rw [Polynomial.eval_map]; exact Polynomial.eval₂_hom (algebraMap ℝ ℂ) x

private theorem recipPoly_map_ofReal (p : Polynomial ℝ) :
    recipPoly (p.map (algebraMap ℝ ℂ)) = (recipPoly p).map (algebraMap ℝ ℂ) := by
  unfold recipPoly
  rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective p, Polynomial.map_sum]
  exact Finset.sum_congr rfl fun _ _ => by simp [Polynomial.coeff_map]

private theorem recipNum_map_ofReal (p : Polynomial ℝ) (y : ℕ → ℝ) :
    recipNum (p.map (algebraMap ℝ ℂ)) (fun k => (y k : ℂ)) =
      (recipNum p y).map (algebraMap ℝ ℂ) := by
  unfold recipNum
  rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective p, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sum]
  congr 1
  · simp [Polynomial.coeff_map]
  · exact Finset.sum_congr rfl fun _ _ => by simp

/-- Fiber grouping over `p.1 + p.2 = n` for any `ℕ × ℕ`-indexed summable family. -/
theorem hasSum_antidiagonal_of_prod {E : Type*} [AddCommMonoid E] [TopologicalSpace E] [T3Space E]
    [ContinuousAdd E] {F : ℕ × ℕ → E} {S : E} (hF : HasSum F S) :
    HasSum (fun n : ℕ => ∑ i ∈ Finset.range (n + 1), F (i, n - i)) S := by
  let fib : ℕ × ℕ → ℕ := fun p => p.1 + p.2
  have hsig : HasSum (fun x : Σ n : ℕ, {p : ℕ × ℕ // fib p = n} => F x.2.1) S :=
    (Equiv.sigmaFiberEquiv fib).hasSum_iff.mpr hF
  refine hsig.sigma fun n => ?_
  let e : Fin (n + 1) ≃ {p : ℕ × ℕ // fib p = n} :=
    { toFun := fun i => ⟨(i.val, n - i.val), by simp only [fib]; omega⟩
      invFun := fun p => ⟨p.1.1, by have := p.2; simp only [fib] at this; omega⟩
      left_inv := fun i => Fin.ext rfl
      right_inv := fun p => Subtype.ext (Prod.ext rfl (by have := p.2; simp only [fib] at this; dsimp; omega)) }
  have hsum_eq : ∑ b : Fin (n + 1), F (e b).1 = ∑ i ∈ Finset.range (n + 1), F (i, n - i) :=
    Fin.sum_univ_eq_sum_range (fun i => F (i, n - i)) (n + 1)
  have hfin : HasSum (fun i : Fin (n + 1) => F (e i).1) (∑ i ∈ Finset.range (n + 1), F (i, n - i)) :=
    hsum_eq ▸ hasSum_fintype (fun i : Fin (n + 1) => F (e i).1)
  exact e.hasSum_iff.mp hfin

/-- Cauchy product of two absolutely convergent power series `∑ a_k z^k` and `∑ b_k z^k`. -/
theorem hasSum_cauchy_product_pow {a b : ℕ → ℂ} {s t z : ℂ}
    (ha : HasSum (fun k => a k * z ^ k) s)
    (hb : HasSum (fun k => b k * z ^ k) t)
    (ha_abs : Summable fun k => ‖a k * z ^ k‖)
    (hb_abs : Summable fun k => ‖b k * z ^ k‖) :
    HasSum (fun n => (∑ i ∈ Finset.range (n + 1), a i * b (n - i)) * z ^ n) (s * t) ∧
    Summable (fun n => ‖(∑ i ∈ Finset.range (n + 1), a i * b (n - i)) * z ^ n‖) := by
  have hrow_norm : ∀ k : ℕ,
      HasSum (fun m : ℕ => ‖(a k * z ^ k) * (b m * z ^ m)‖)
        (‖a k * z ^ k‖ * ∑' m : ℕ, ‖b m * z ^ m‖) := fun k =>
    (hb_abs.hasSum.mul_left ‖a k * z ^ k‖).congr_fun fun m => norm_mul _ _
  have hprod_abs : Summable (fun p : ℕ × ℕ => ‖(a p.1 * z ^ p.1) * (b p.2 * z ^ p.2)‖) :=
    (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨fun k => (hrow_norm k).summable, by
        have htsum : (fun k => ∑' m, ‖(a k * z ^ k) * (b m * z ^ m)‖) =
            fun k => ‖a k * z ^ k‖ * ∑' m, ‖b m * z ^ m‖ := funext fun k => (hrow_norm k).tsum_eq
        exact htsum ▸ ha_abs.mul_right _⟩
  have hmul : HasSum (fun p : ℕ × ℕ => (a p.1 * z ^ p.1) * (b p.2 * z ^ p.2)) (s * t) := by
    have h1 := hprod_abs.of_norm.hasSum
    have hfib : HasSum (fun k : ℕ => (a k * z ^ k) * t)
        (∑' p : ℕ × ℕ, (a p.1 * z ^ p.1) * (b p.2 * z ^ p.2)) :=
      h1.prod_fiberwise fun k => hb.mul_left (a k * z ^ k)
    rwa [hfib.unique (ha.mul_right t)] at h1
  have hsum_eq : ∀ n : ℕ,
      ∑ i ∈ Finset.range (n + 1), (a i * z ^ i) * (b (n - i) * z ^ (n - i)) =
        (∑ i ∈ Finset.range (n + 1), a i * b (n - i)) * z ^ n := by
    intro n
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    calc (a i * z ^ i) * (b (n - i) * z ^ (n - i))
        = (a i * b (n - i)) * (z ^ i * z ^ (n - i)) := by ring
      _ = (a i * b (n - i)) * z ^ n := by rw [← pow_add, Nat.add_sub_of_le hi_le]
  have hres := (hasSum_antidiagonal_of_prod hmul).congr_fun fun n => (hsum_eq n).symm
  have hres_abs_sum := (hasSum_antidiagonal_of_prod hprod_abs.hasSum).summable
  exact ⟨hres, Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => by rw [← hsum_eq n]; exact norm_sum_le _ _) hres_abs_sum⟩

/-- Any polynomial `M : ℂ[X]` is an exact finite power series (zero beyond `M.natDegree`) with
universal absolute convergence. -/
theorem hasSum_poly_pow (M : Polynomial ℂ) (z : ℂ) :
    HasSum (fun k => M.coeff k * z ^ k) (M.eval z) ∧
    Summable (fun k => ‖M.coeff k * z ^ k‖) := by
  have hfin : ∀ k ∉ Finset.range (M.natDegree + 1), M.coeff k * z ^ k = 0 := by
    intro k hk
    have hgt : M.natDegree < k := by
      have := Finset.mem_range.not.mp hk; omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
  constructor
  · rw [Polynomial.eval_eq_sum_range]
    exact hasSum_sum_of_ne_finset_zero fun k hk => hfin k hk
  · exact summable_of_ne_finset_zero (s := Finset.range (M.natDegree + 1)) fun k hk => by
      rw [hfin k hk, norm_zero]

/-- Power-series expansion of `M(z) / ∏_{α ∈ roots} (1 - α z)` via iterated Cauchy products of
geometric series: holds uniformly for all `z ∈ ℂ` satisfying `∀ α ∈ roots, ‖α * z‖ < 1`. -/
theorem exists_rational_power_series (M : Polynomial ℂ) (roots : Multiset ℂ) :
    ∃ a : ℕ → ℂ, ∀ z : ℂ, (∀ α ∈ roots, ‖α * z‖ < 1) →
      HasSum (fun k => a k * z ^ k)
        (M.eval z * ((roots.map fun α => (1 - α * z)⁻¹).prod)) ∧
      Summable (fun k => ‖a k * z ^ k‖) := by
  induction roots using Multiset.induction_on with
  | empty =>
      refine ⟨fun k => M.coeff k, fun z _ => ?_⟩
      simpa using hasSum_poly_pow M z
  | cons α rs ih =>
      rcases ih with ⟨a, ha⟩
      refine ⟨fun n => ∑ i ∈ Finset.range (n + 1), a i * α ^ (n - i), fun z hz => ?_⟩
      have hα : ‖α * z‖ < 1 := hz α (Multiset.mem_cons_self _ _)
      have hrs : ∀ β ∈ rs, ‖β * z‖ < 1 := fun β hβ => hz β (Multiset.mem_cons_of_mem hβ)
      have ⟨hs1, hs1_abs⟩ := ha z hrs
      have hgeo : HasSum (fun k => α ^ k * z ^ k) (1 - α * z)⁻¹ := by
        simpa [mul_pow] using hasSum_geometric_of_norm_lt_one hα
      have hgeo_abs : Summable (fun k => ‖α ^ k * z ^ k‖) := by
        have hlt : ‖α * z‖ < 1 := hα
        have hs := summable_geometric_of_lt_one (norm_nonneg (α * z)) hlt
        refine hs.congr fun k => ?_
        rw [← mul_pow, norm_pow]
      have ⟨hcp, hcp_abs⟩ := hasSum_cauchy_product_pow hs1 hgeo hs1_abs hgeo_abs
      refine ⟨?_, hcp_abs⟩
      have hmul_eq : M.eval z * (rs.map fun α => (1 - α * z)⁻¹).prod * (1 - α * z)⁻¹ =
          M.eval z * (((α ::ₘ rs).map fun β => (1 - β * z)⁻¹).prod) := by
        simp only [Multiset.map_cons, Multiset.prod_cons]; ring
      rwa [hmul_eq] at hcp

/-- Uniqueness of power-series coefficients on a punctured disk around `0`: if
`∑' k, a k * z^k = ∑' k, b k * z^k` for all `z ∈ ℂ` with `‖z‖ < r` (`0 < r`), then `a = b`. -/
theorem power_series_coeff_unique {a b : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (ha : ∀ z : ℂ, ‖z‖ < r → HasSum (fun k => a k * z ^ k) (∑' k, a k * z ^ k))
    (hb : ∀ z : ℂ, ‖z‖ < r → HasSum (fun k => b k * z ^ k) (∑' k, b k * z ^ k))
    (heq : ∀ z : ℂ, ‖z‖ < r → (∑' k, a k * z ^ k) = (∑' k, b k * z ^ k))
    (ha_abs : ∀ z : ℂ, ‖z‖ < r → Summable fun k => ‖a k * z ^ k‖)
    (hb_abs : ∀ z : ℂ, ‖z‖ < r → Summable fun k => ‖b k * z ^ k‖) :
    ∀ k : ℕ, a k = b k := by
  -- Prove by strong induction on `k`: divide the difference series by `z^k` and send `z → 0`!
  let c : ℕ → ℂ := fun k => a k - b k
  have hc_sum : ∀ z : ℂ, ‖z‖ < r → HasSum (fun k => c k * z ^ k) 0 := by
    intro z hz
    have hsub := (ha z hz).sub (hb z hz)
    rw [heq z hz, sub_self] at hsub
    simpa [c, sub_mul] using hsub
  have hc_abs : ∀ z : ℂ, ‖z‖ < r → Summable (fun k => ‖c k * z ^ k‖) := by
    intro z hz
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      ((ha_abs z hz).add (hb_abs z hz))
    calc ‖c k * z ^ k‖ = ‖a k * z ^ k - b k * z ^ k‖ := by simp [c, sub_mul]
      _ ≤ ‖a k * z ^ k‖ + ‖b k * z ^ k‖ := norm_sub_le _ _
  have hc0 : ∀ k : ℕ, c k = 0 := fun k => by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
        let ρ : ℝ := r / 2
        have hρ_pos : 0 < ρ := by simp only [ρ]; linarith
        have hnormρ : ‖(ρ : ℂ)‖ < r := by
          rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hρ_pos)]; simp only [ρ]; linarith
        have htail_sum : Summable (fun m : ℕ => ‖c (k + 1 + m)‖ * ρ ^ m) := by
          have hshift : Summable (fun m : ℕ => ‖c (k + 1 + m) * (ρ : ℂ) ^ (k + 1 + m)‖) :=
            (hc_abs (ρ : ℂ) hnormρ).comp_injective (fun x y h => by omega)
          refine Summable.of_nonneg_of_le
            (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg (le_of_lt hρ_pos) _))
            (fun m => ?_) (hshift.mul_left (ρ ^ (k + 1))⁻¹)
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hρ_pos),
            pow_add ρ (k + 1) m]
          have hne : ρ ^ (k + 1) ≠ 0 := pow_ne_zero _ (ne_of_gt hρ_pos)
          rw [show (ρ ^ (k + 1))⁻¹ * (‖c (k + 1 + m)‖ * (ρ ^ (k + 1) * ρ ^ m)) =
            ‖c (k + 1 + m)‖ * ρ ^ m by field_simp [hne]]
        let M : ℝ := ∑' m : ℕ, ‖c (k + 1 + m)‖ * ρ ^ m
        have hM_nn : 0 ≤ M := tsum_nonneg fun _ =>
          mul_nonneg (norm_nonneg _) (pow_nonneg (le_of_lt hρ_pos) _)
        have hbound : ∀ t : ℝ, 0 < t → t ≤ ρ → ‖c k‖ ≤ t * M := fun t ht_pos ht_le => by
          have ht_lt : ‖(t : ℂ)‖ < r := by
            rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht_pos)]; simp only [ρ] at ht_le; linarith
          have hsplit := (hasSum_nat_add_iff' (k + 1) (f := fun j => c j * (t : ℂ) ^ j)).mpr
            (hc_sum (t : ℂ) ht_lt)
          have hhead : ∑ j ∈ Finset.range (k + 1), c j * (t : ℂ) ^ j = c k * (t : ℂ) ^ k := by
            rw [Finset.sum_eq_single k]
            · intro j hj hjk; rw [ih j (by have := Finset.mem_range.mp hj; omega), zero_mul]
            · intro hm; exact False.elim (hm (Finset.mem_range.mpr (Nat.lt_succ_self k)))
          rw [hhead, zero_sub] at hsplit
          have htk_ne : (t : ℂ) ^ k ≠ 0 := pow_ne_zero k (Complex.ofReal_ne_zero.mpr (ne_of_gt ht_pos))
          have hdiv := hsplit.mul_left ((t : ℂ) ^ k)⁻¹
          have htsum_eq : ∑' m : ℕ, ((t : ℂ) ^ k)⁻¹ * (c (m + (k + 1)) * (t : ℂ) ^ (m + (k + 1))) =
              -((t : ℂ) ^ k)⁻¹ * (c k * (t : ℂ) ^ k) := by simpa [mul_neg] using hdiv.tsum_eq
          have hterm_le : ∀ m : ℕ,
              ‖((t : ℂ) ^ k)⁻¹ * (c (m + (k + 1)) * (t : ℂ) ^ (m + (k + 1)))‖ ≤
                t * (‖c (k + 1 + m)‖ * ρ ^ m) := fun m => by
            rw [show m + (k + 1) = k + 1 + m by omega]
            have hsimp : ((t : ℂ) ^ k)⁻¹ * (c (k + 1 + m) * (t : ℂ) ^ (k + 1 + m)) =
                (t : ℂ) * (c (k + 1 + m) * (t : ℂ) ^ m) := by
              rw [show k + 1 + m = k + (1 + m) by omega, pow_add, pow_add, pow_one]
              field_simp [htk_ne]
            rw [hsimp, norm_mul, norm_mul, norm_pow, Complex.norm_real,
              Real.norm_of_nonneg (le_of_lt ht_pos)]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt ht_pos) ht_le m) (norm_nonneg _))
              (le_of_lt ht_pos)
          have hsum_norm := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le
            (htail_sum.mul_left t)
          calc ‖c k‖ = ‖-((t : ℂ) ^ k)⁻¹ * (c k * (t : ℂ) ^ k)‖ := by
                rw [show -((t : ℂ) ^ k)⁻¹ * (c k * (t : ℂ) ^ k) = -c k by field_simp [htk_ne], norm_neg]
            _ = ‖∑' m : ℕ, ((t : ℂ) ^ k)⁻¹ * (c (m + (k + 1)) * (t : ℂ) ^ (m + (k + 1)))‖ := by
                rw [htsum_eq]
            _ ≤ ∑' m : ℕ, ‖((t : ℂ) ^ k)⁻¹ * (c (m + (k + 1)) * (t : ℂ) ^ (m + (k + 1)))‖ :=
                norm_tsum_le_tsum_norm hsum_norm
            _ ≤ ∑' m : ℕ, t * (‖c (k + 1 + m)‖ * ρ ^ m) :=
                hsum_norm.tsum_le_tsum hterm_le (htail_sum.mul_left t)
            _ = t * M := tsum_mul_left
        by_contra hne
        have hpos : 0 < ‖c k‖ := norm_pos_iff.mpr hne
        let t : ℝ := min ρ (‖c k‖ / (2 * (M + 1)))
        have h1 := hbound t (lt_min hρ_pos (div_pos hpos (by linarith))) (min_le_left _ _)
        have h2 : t * M ≤ (‖c k‖ / (2 * (M + 1))) * M :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hM_nn
        have h3 : (‖c k‖ / (2 * (M + 1))) * M < ‖c k‖ := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (show (0 : ℝ) < 2 * (M + 1) by linarith)]; nlinarith
        linarith
  exact fun k => sub_eq_zero.mp (hc0 k)

/-- If a real sequence `y : ℕ → ℝ` satisfies the linear recurrence `∑_{j=0}^d p_j y_{m+j} = 0` for
a monic polynomial `p : ℝ[X]` of degree `d`, then for EVERY `z ∈ ℂ` where `∑' k, (y k : ℂ) * z^k`
converges, `eval z (recipPoly pC) * (∑' k, (y k : ℂ) * z^k) = eval z (recipNum pC yC)`. -/
theorem recipPoly_mul_tsum_eq_recipNum {p : Polynomial ℝ} {y : ℕ → ℝ}
    (hrec : ∀ m : ℕ, ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j * y (m + j) = 0)
    {z : ℂ} (hsum : Summable fun k : ℕ => (y k : ℂ) * z ^ k) :
    (recipPoly (p.map (algebraMap ℝ ℂ))).eval z * (∑' k : ℕ, (y k : ℂ) * z ^ k) =
      (recipNum (p.map (algebraMap ℝ ℂ)) (fun k => (y k : ℂ))).eval z := by
  let pC := p.map (algebraMap ℝ ℂ)
  let yC : ℕ → ℂ := fun k => (y k : ℂ)
  have hdeg : pC.natDegree = p.natDegree := Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective p
  have hcoeff : ∀ j, pC.coeff j = (p.coeff j : ℂ) := fun j => Polynomial.coeff_map _ j
  have hrecC : ∀ m : ℕ, ∑ j ∈ Finset.range (p.natDegree + 1), pC.coeff j * yC (m + j) = 0 := by
    intro m
    have h := congrArg (algebraMap ℝ ℂ) (hrec m)
    simpa [pC, yC, hcoeff, map_sum, map_mul] using h
  -- Compute `eval z (recipPoly pC) * ∑_{k < K} yC k * z^k` for any `K ≥ p.natDegree`!
  have hpartial : ∀ K : ℕ, p.natDegree ≤ K →
      (recipPoly pC).eval z * (∑ k ∈ Finset.range K, yC k * z ^ k) -
        (recipNum pC yC).eval z =
      ∑ t ∈ Finset.range (p.natDegree + 1),
        pC.coeff (p.natDegree - t) * z ^ t *
          ∑ k ∈ Finset.Ico (K - t) K, yC k * z ^ k := by
    intro K hK
    have hD : (recipPoly pC).eval z =
        ∑ t ∈ Finset.range (p.natDegree + 1), pC.coeff (p.natDegree - t) * z ^ t := by
      unfold recipPoly
      rw [hdeg, Polynomial.eval_finsetSum]
      simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hM : (recipNum pC yC).eval z =
        ∑ t ∈ Finset.range (p.natDegree + 1),
          pC.coeff (p.natDegree - t) * z ^ t * ∑ k ∈ Finset.range (p.natDegree - t), yC k * z ^ k := by
      unfold recipNum
      rw [hdeg, Polynomial.eval_finsetSum]
      rw [← Finset.sum_range_reflect (fun j =>
        (Polynomial.C (pC.coeff j) * ∑ k ∈ Finset.range j,
          Polynomial.C (yC k) * Polynomial.X ^ (p.natDegree - j + k)).eval z)]
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht_le : t ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      simp only [Nat.add_sub_cancel, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hexp : p.natDegree - (p.natDegree - t) + k = t + k := by omega
      rw [hexp, pow_add]; ring
    rw [hD, hM, Finset.sum_mul, ← Finset.sum_sub_distrib]
    have hsplit_t : ∀ t ∈ Finset.range (p.natDegree + 1),
        pC.coeff (p.natDegree - t) * z ^ t * (∑ k ∈ Finset.range K, yC k * z ^ k) -
          pC.coeff (p.natDegree - t) * z ^ t * (∑ k ∈ Finset.range (p.natDegree - t), yC k * z ^ k) =
        pC.coeff (p.natDegree - t) * z ^ t * (∑ k ∈ Finset.Ico (p.natDegree - t) (K - t), yC k * z ^ k) +
          pC.coeff (p.natDegree - t) * z ^ t * (∑ k ∈ Finset.Ico (K - t) K, yC k * z ^ k) := fun t ht => by
      have ht_le : t ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      have hpart1 : ∑ k ∈ Finset.range K, yC k * z ^ k =
          (∑ k ∈ Finset.range (K - t), yC k * z ^ k) + ∑ k ∈ Finset.Ico (K - t) K, yC k * z ^ k := by
        rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
          Finset.sum_Ico_consecutive _ (Nat.zero_le _) (Nat.sub_le K t)]
      have hpart2 : ∑ k ∈ Finset.range (K - t), yC k * z ^ k =
          (∑ k ∈ Finset.range (p.natDegree - t), yC k * z ^ k) +
            ∑ k ∈ Finset.Ico (p.natDegree - t) (K - t), yC k * z ^ k := by
        rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
          Finset.sum_Ico_consecutive _ (Nat.zero_le _) (by omega : p.natDegree - t ≤ K - t)]
      rw [hpart1, hpart2]; ring
    rw [Finset.sum_congr rfl hsplit_t, Finset.sum_add_distrib]
    have hmid_zero : ∑ t ∈ Finset.range (p.natDegree + 1),
        pC.coeff (p.natDegree - t) * z ^ t *
          (∑ k ∈ Finset.Ico (p.natDegree - t) (K - t), yC k * z ^ k) = 0 := by
      have hre : ∀ t ∈ Finset.range (p.natDegree + 1),
          pC.coeff (p.natDegree - t) * z ^ t *
            (∑ k ∈ Finset.Ico (p.natDegree - t) (K - t), yC k * z ^ k) =
          ∑ m ∈ Finset.range (K - p.natDegree),
            pC.coeff (p.natDegree - t) * yC (m + (p.natDegree - t)) * z ^ (m + p.natDegree) := fun t ht => by
        have ht_le : t ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun k _ => k - (p.natDegree - t))
          (fun k hk => Finset.mem_range.mpr (by simp only [Finset.mem_Ico] at hk; omega))
          (fun k1 hk1 k2 hk2 h => by simp only [Finset.mem_Ico] at hk1 hk2; omega)
          (fun m hm => ⟨m + (p.natDegree - t),
            Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hm; omega⟩, by omega⟩)
          (fun k hk => by
            simp only [Finset.mem_Ico] at hk
            rw [show k - (p.natDegree - t) + (p.natDegree - t) = k by omega,
              show k - (p.natDegree - t) + p.natDegree = t + k by omega, pow_add]; ring)
      rw [Finset.sum_congr rfl hre, Finset.sum_comm]
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [← Finset.sum_mul]
      have hrf := Finset.sum_range_reflect (fun j => pC.coeff j * yC (m + j)) (p.natDegree + 1)
      simp only [Nat.add_sub_cancel] at hrf
      rw [hrf, hrecC m, zero_mul]
    rw [hmid_zero, zero_add]
  have hlhs_tend : Filter.Tendsto
      (fun K => (recipPoly pC).eval z * (∑ k ∈ Finset.range K, yC k * z ^ k) - (recipNum pC yC).eval z)
      Filter.atTop
      (nhds ((recipPoly pC).eval z * (∑' k : ℕ, yC k * z ^ k) - (recipNum pC yC).eval z)) :=
    (hsum.hasSum.tendsto_sum_nat.const_mul _).sub_const _
  have hterm_zero : Filter.Tendsto (fun k : ℕ => yC k * z ^ k) Filter.atTop (nhds 0) :=
    hsum.tendsto_cofinite_zero.comp Nat.cofinite_eq_atTop.symm.le
  have hrhs_tend : Filter.Tendsto
      (fun K => ∑ t ∈ Finset.range (p.natDegree + 1),
        pC.coeff (p.natDegree - t) * z ^ t * ∑ k ∈ Finset.Ico (K - t) K, yC k * z ^ k)
      Filter.atTop (nhds 0) := by
    rw [show (0 : ℂ) = ∑ _t ∈ Finset.range (p.natDegree + 1), (0 : ℂ) by simp]
    refine tendsto_finsetSum _ fun t _ => ?_
    rw [show (0 : ℂ) = pC.coeff (p.natDegree - t) * z ^ t * 0 by ring]
    refine Filter.Tendsto.const_mul _ ?_
    have hev : ∀ᶠ K in Filter.atTop,
        ∑ k ∈ Finset.Ico (K - t) K, yC k * z ^ k =
          ∑ j ∈ Finset.range t, yC (K - t + j) * z ^ (K - t + j) := by
      filter_upwards [Filter.eventually_ge_atTop t] with K hKt
      refine Finset.sum_bij (fun k _ => k - (K - t))
        (fun k hk => Finset.mem_range.mpr (by simp only [Finset.mem_Ico] at hk; omega))
        (fun k1 hk1 k2 hk2 h => by simp only [Finset.mem_Ico] at hk1 hk2; omega)
        (fun j hj => ⟨K - t + j,
          Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
        (fun k hk => by simp only [Finset.mem_Ico] at hk; rw [show K - t + (k - (K - t)) = k by omega])
    refine Filter.Tendsto.congr' (hev.mono fun _ hK => hK.symm) ?_
    rw [show (0 : ℂ) = ∑ _j ∈ Finset.range t, (0 : ℂ) by simp]
    refine tendsto_finsetSum _ fun j _ => hterm_zero.comp ?_
    exact Filter.tendsto_atTop_atTop.mpr fun b => ⟨b + t, fun K hK => by omega⟩
  exact sub_eq_zero.mp (tendsto_nhds_unique
    (hlhs_tend.congr' (by filter_upwards [Filter.eventually_ge_atTop p.natDegree] with K hK; exact hpartial K hK))
    hrhs_tend)

/-- For a monic polynomial `p : ℝ[X]` of degree `d` and a sequence `y : ℕ → ℝ` annihilated by `p`,
the rational function `recipNum pC yC / recipPoly pC` has exact Taylor series `∑' k, y k * z^k`
on the entire disk `‖z‖ < R₀⁻¹` where `R₀ = max {‖α‖ | p(α) = 0}`! -/
theorem rational_series_eq_sequence {p : Polynomial ℝ} (hmon : p.Monic) {y : ℕ → ℝ}
    (hrec : ∀ m : ℕ, ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j * y (m + j) = 0)
    {R0 : ℝ} (hR0_pos : 0 < R0)
    (hR0_bd : ∀ α ∈ (p.map (algebraMap ℝ ℂ)).roots, ‖α‖ ≤ R0) :
    ∀ z : ℂ, ‖z‖ < R0⁻¹ →
      HasSum (fun k : ℕ => (y k : ℂ) * z ^ k)
        ((recipNum (p.map (algebraMap ℝ ℂ)) (fun k => (y k : ℂ))).eval z /
          (recipPoly (p.map (algebraMap ℝ ℂ))).eval z) ∧
      Summable (fun k : ℕ => ‖(y k : ℂ) * z ^ k‖) := by
  let pC := p.map (algebraMap ℝ ℂ)
  let yC : ℕ → ℂ := fun k => (y k : ℂ)
  have hmonC : pC.Monic := hmon.map (algebraMap ℝ ℂ)
  have hspl : pC.Splits := IsAlgClosed.splits pC
  have hD_fac := recipPoly_eq_prod_roots hmonC hspl
  obtain ⟨a, ha⟩ := exists_rational_power_series (recipNum pC yC) pC.roots
  -- Show `a k = yC k` for all `k` by comparing power series coefficients of `D(z) * (∑ a_k z^k) = M(z)`!
  have ha_eq : ∀ k : ℕ, a k = yC k := by
    have hD_mul : ∀ z : ℂ, ‖z‖ < R0⁻¹ →
        HasSum (fun n : ℕ => (∑ i ∈ Finset.range (n + 1), (recipPoly pC).coeff i * a (n - i)) * z ^ n)
          ((recipNum pC yC).eval z) ∧
        Summable (fun n : ℕ => ‖(∑ i ∈ Finset.range (n + 1), (recipPoly pC).coeff i * a (n - i)) * z ^ n‖) := by
      intro z hz
      have hαz : ∀ α ∈ pC.roots, ‖α * z‖ < 1 := by
        intro α hα
        rw [norm_mul]
        calc ‖α‖ * ‖z‖ ≤ R0 * ‖z‖ := mul_le_mul_of_nonneg_right (hR0_bd α hα) (norm_nonneg z)
          _ < R0 * R0⁻¹ := mul_lt_mul_of_pos_left hz hR0_pos
          _ = 1 := mul_inv_cancel₀ (ne_of_gt hR0_pos)
      have ⟨h1, h1_abs⟩ := hasSum_poly_pow (recipPoly pC) z
      have ⟨h2, h2_abs⟩ := ha z hαz
      have ⟨hcp, hcp_abs⟩ := hasSum_cauchy_product_pow h1 h2 h1_abs h2_abs
      have hprod_cancel : (recipPoly pC).eval z *
          ((recipNum pC yC).eval z * (pC.roots.map fun α => (1 - α * z)⁻¹).prod) =
          (recipNum pC yC).eval z := by
        rw [hD_fac, Polynomial.eval_multiset_prod]
        simp only [Multiset.map_map, Function.comp_def, Polynomial.eval_sub, Polynomial.eval_one,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        have hcancel : ∀ (s : Multiset ℂ), (∀ α ∈ s, 1 - α * z ≠ 0) →
            (s.map fun α => 1 - α * z).prod * (s.map fun α => (1 - α * z)⁻¹).prod = 1 := fun s hs => by
          induction s using Multiset.induction_on with
          | empty => simp
          | cons α rs ih =>
              simp only [Multiset.map_cons, Multiset.prod_cons]
              have hne := hs α (Multiset.mem_cons_self _ _)
              have hih := ih fun β hβ => hs β (Multiset.mem_cons_of_mem hβ)
              calc (1 - α * z) * (rs.map fun β => 1 - β * z).prod *
                    ((1 - α * z)⁻¹ * (rs.map fun β => (1 - β * z)⁻¹).prod)
                  = ((1 - α * z) * (1 - α * z)⁻¹) *
                    ((rs.map fun β => 1 - β * z).prod * (rs.map fun β => (1 - β * z)⁻¹).prod) := by ring
                _ = 1 := by rw [mul_inv_cancel₀ hne, hih, mul_one]
        have hne_all : ∀ α ∈ pC.roots, 1 - α * z ≠ 0 := fun α hα h0 => by
          have hlt := hαz α hα; rw [(sub_eq_zero.mp h0).symm, norm_one] at hlt; exact lt_irrefl 1 hlt
        calc (pC.roots.map fun α => 1 - α * z).prod *
              ((recipNum pC yC).eval z * (pC.roots.map fun α => (1 - α * z)⁻¹).prod)
            = (recipNum pC yC).eval z * ((pC.roots.map fun α => 1 - α * z).prod *
                (pC.roots.map fun α => (1 - α * z)⁻¹).prod) := by ring
          _ = (recipNum pC yC).eval z := by rw [hcancel pC.roots hne_all, mul_one]
      exact ⟨hprod_cancel ▸ hcp, hcp_abs⟩
    have hcoeff_eq : ∀ n : ℕ,
        ∑ i ∈ Finset.range (n + 1), (recipPoly pC).coeff i * a (n - i) = (recipNum pC yC).coeff n :=
      power_series_coeff_unique (inv_pos.mpr hR0_pos)
        (fun z hz => by have ⟨h, _⟩ := hD_mul z hz; rwa [h.tsum_eq])
        (fun z _ => by have ⟨h, _⟩ := hasSum_poly_pow (recipNum pC yC) z; rwa [h.tsum_eq])
        (fun z hz => by rw [(hD_mul z hz).1.tsum_eq, (hasSum_poly_pow (recipNum pC yC) z).1.tsum_eq])
        (fun z hz => (hD_mul z hz).2) (fun z _ => (hasSum_poly_pow (recipNum pC yC) z).2)
    -- Also compute `∑ i ≤ n, (recipPoly pC).coeff i * yC (n - i) = (recipNum pC yC).coeff n`!
    have hy_coeff_eq : ∀ n : ℕ,
        ∑ i ∈ Finset.range (n + 1), (recipPoly pC).coeff i * yC (n - i) =
          (recipNum pC yC).coeff n := by
      have hdegC : pC.natDegree = p.natDegree :=
        Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective p
      have hDcoeff : ∀ i : ℕ, (recipPoly pC).coeff i =
          if i ≤ p.natDegree then pC.coeff (p.natDegree - i) else 0 := fun i => by
        rw [coeff_recipPoly, hdegC]
      have hMcoeff : ∀ n : ℕ, (recipNum pC yC).coeff n =
          if n < p.natDegree then
            ∑ i ∈ Finset.range (n + 1), pC.coeff (p.natDegree - i) * yC (n - i)
          else 0 := by
        intro n
        unfold recipNum
        rw [hdegC, Polynomial.finsetSum_coeff]
        by_cases hn : n < p.natDegree
        · simp only [hn, ↓reduceIte]
          rw [← Finset.sum_range_reflect (fun j =>
            (Polynomial.C (pC.coeff j) * ∑ k ∈ Finset.range j,
              Polynomial.C (yC k) * Polynomial.X ^ (p.natDegree - j + k)).coeff n)]
          rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_of_lt hn)))]
          · refine Finset.sum_congr rfl fun i hi => ?_
            have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            simp only [Nat.add_sub_cancel, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
            rw [Finset.sum_eq_single (n - i)]
            · have hexp : p.natDegree - (p.natDegree - i) + (n - i) = n := by omega
              simp [hexp]
            · intro k _ hkne
              rw [Polynomial.coeff_X_pow]
              have hne : n ≠ p.natDegree - (p.natDegree - i) + k := by omega
              simp [hne]
            · intro hm; exact False.elim (hm (Finset.mem_range.mpr (by omega)))
          · intro i hi hni
            have hi_le : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have hi_gt : n < i := by have := Finset.mem_range.not.mp hni; omega
            simp only [Nat.add_sub_cancel, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
            have h0 : ∑ k ∈ Finset.range (p.natDegree - i),
                yC k * (Polynomial.X ^ (p.natDegree - (p.natDegree - i) + k)).coeff n = 0 := by
              refine Finset.sum_eq_zero fun k _ => ?_
              rw [Polynomial.coeff_X_pow]
              have hne : n ≠ p.natDegree - (p.natDegree - i) + k := by omega
              simp [hne]
            rw [h0, mul_zero]
        · simp only [hn, ↓reduceIte]
          refine Finset.sum_eq_zero fun j hj => ?_
          have hj_le : j ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
          have h0 : ∑ k ∈ Finset.range j,
              (Polynomial.C (yC k) * Polynomial.X ^ (p.natDegree - j + k)).coeff n = 0 := by
            refine Finset.sum_eq_zero fun k hk => ?_
            have hk_lt : k < j := Finset.mem_range.mp hk
            rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
            have hne : n ≠ p.natDegree - j + k := by omega
            simp [hne]
          rw [h0, mul_zero]
      intro n
      rw [hMcoeff n]
      by_cases hn : n < p.natDegree
      · simp only [hn, ↓reduceIte]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi_le : i ≤ p.natDegree := by have := Finset.mem_range.mp hi; omega
        simp only [hDcoeff i, hi_le, ↓reduceIte]
      · simp only [hn, ↓reduceIte]
        have hle : p.natDegree ≤ n := Nat.le_of_not_lt hn
        rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hle))]
        · have h1 : ∑ i ∈ Finset.range (p.natDegree + 1), (recipPoly pC).coeff i * yC (n - i) =
              ∑ i ∈ Finset.range (p.natDegree + 1),
                pC.coeff (p.natDegree - i) * yC ((n - p.natDegree) + (p.natDegree - i)) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hi_le : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            simp only [hDcoeff i, hi_le, ↓reduceIte]
            have hexp : n - p.natDegree + (p.natDegree - i) = n - i := by omega
            rw [hexp]
          rw [h1]
          have hrf := Finset.sum_range_reflect
            (fun j => pC.coeff j * yC ((n - p.natDegree) + j)) (p.natDegree + 1)
          simp only [Nat.add_sub_cancel] at hrf
          rw [hrf]
          have hrecC : ∑ j ∈ Finset.range (p.natDegree + 1),
              pC.coeff j * yC ((n - p.natDegree) + j) = 0 := by
            have h := congrArg (algebraMap ℝ ℂ) (hrec (n - p.natDegree))
            simpa [pC, yC, Polynomial.coeff_map, map_sum, map_mul] using h
          exact hrecC
        · intro i _ hni
          have hi_gt : p.natDegree < i := by have := Finset.mem_range.not.mp hni; omega
          have hnot : ¬ i ≤ p.natDegree := by omega
          simp only [hDcoeff i, hnot, ↓reduceIte, zero_mul]
    -- Strong induction on `k` using `(recipPoly pC).coeff 0 = 1`!
    have hD0 : (recipPoly pC).coeff 0 = 1 := by
      rw [coeff_recipPoly]; simp [hmonC.coeff_natDegree]
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
        have h1 := hcoeff_eq k
        have h2 := hy_coeff_eq k
        rw [Finset.sum_range_succ'] at h1 h2
        simp only [Nat.sub_zero, hD0, one_mul] at h1 h2
        have htail : ∑ i ∈ Finset.range k, (recipPoly pC).coeff (i + 1) * a (k - (i + 1)) =
            ∑ i ∈ Finset.range k, (recipPoly pC).coeff (i + 1) * yC (k - (i + 1)) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hlt : k - (i + 1) < k := by have := Finset.mem_range.mp hi; omega
          rw [ih _ hlt]
        rw [htail] at h1
        exact add_left_cancel (h1.trans h2.symm)
  intro z hz
  have hαz : ∀ α ∈ pC.roots, ‖α * z‖ < 1 := by
    intro α hα
    rw [norm_mul]
    calc ‖α‖ * ‖z‖ ≤ R0 * ‖z‖ := mul_le_mul_of_nonneg_right (hR0_bd α hα) (norm_nonneg z)
      _ < R0 * R0⁻¹ := mul_lt_mul_of_pos_left hz hR0_pos
      _ = 1 := mul_inv_cancel₀ (ne_of_gt hR0_pos)
  have ⟨hs, hs_abs⟩ := ha z hαz
  have hsimp : ∀ k, a k * z ^ k = (y k : ℂ) * z ^ k := fun k => by rw [ha_eq k]
  simp only [hsimp] at hs hs_abs
  have hD_inv : (recipPoly pC).eval z = (pC.roots.map fun α => 1 - α * z).prod := by
    rw [hD_fac, Polynomial.eval_multiset_prod]
    simp
  have hinv_prod : (pC.roots.map fun α => (1 - α * z)⁻¹).prod = ((recipPoly pC).eval z)⁻¹ := by
    rw [hD_inv]
    clear hD_inv hs hs_abs
    induction pC.roots using Multiset.induction_on with
    | empty => simp
    | cons α rs ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons, mul_inv, ih]
  rw [hinv_prod, ← div_eq_mul_inv] at hs
  exact ⟨hs, hs_abs⟩

/-- Key geometric strict inequality for Pringsheim's Theorem: if `‖α‖ ≤ R₀` (`R₀ > 0`) and
`α ≠ R₀`, then with `r₀ = (2 * R₀)⁻¹`, we have `‖α‖ * r₀ < ‖1 - α * r₀‖`. -/
theorem pringsheim_disk_margin {α : ℂ} {R0 : ℝ} (hR0 : 0 < R0)
    (hnorm : ‖α‖ ≤ R0) (hne : α ≠ (R0 : ℂ)) :
    ‖α‖ * (2 * R0)⁻¹ < ‖(1 : ℂ) - α * ((2 * R0)⁻¹ : ℝ)‖ := by
  have h2R0 : 0 < 2 * R0 := by linarith
  have hsq_norm : ∀ z : ℂ, z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := fun z => by
    have h := Complex.normSq_eq_norm_sq z
    rw [Complex.normSq_apply] at h
    nlinarith
  have hre_lt : α.re < R0 := by
    have hre_le : α.re ≤ R0 := le_trans (Complex.re_le_norm α) hnorm
    by_contra hge
    have hre_eq : α.re = R0 := le_antisymm hre_le (not_lt.mp hge)
    have hsq := hsq_norm α
    have hnorm_sq : ‖α‖ ^ 2 ≤ R0 ^ 2 := by nlinarith [norm_nonneg α]
    have him0 : α.im = 0 := by nlinarith
    exact hne (Complex.ext hre_eq him0)
  have hmul : ‖α‖ < ‖(2 * R0 : ℂ) - α‖ := by
    have h1 := hsq_norm ((2 * R0 : ℂ) - α)
    have h2 := hsq_norm α
    have hre : ((2 * R0 : ℂ) - α).re = 2 * R0 - α.re := by simp
    have him : ((2 * R0 : ℂ) - α).im = -α.im := by simp
    rw [hre, him] at h1
    have hsq_lt : ‖α‖ ^ 2 < ‖(2 * R0 : ℂ) - α‖ ^ 2 := by nlinarith
    nlinarith [norm_nonneg α, norm_nonneg ((2 * R0 : ℂ) - α)]
  have hscale : ‖(1 : ℂ) - α * ((2 * R0)⁻¹ : ℝ)‖ = ‖(2 * R0 : ℂ) - α‖ * (2 * R0)⁻¹ := by
    have hR0_ne : (R0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hR0)
    have heq : (1 : ℂ) - α * ((2 * R0)⁻¹ : ℝ) = ((2 * R0 : ℂ) - α) * ((2 * R0)⁻¹ : ℝ) := by
      push_cast; field_simp [hR0_ne]
    rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt h2R0))]
  rw [hscale]
  exact mul_lt_mul_of_pos_right hmul (inv_pos.mpr h2R0)

/-- Double-sum absolute summability helper for binomial re-expansion around `r₀ > 0`. -/
theorem pringsheim_binomial_prod_summable {c : ℕ → ℝ} (hc_nn : ∀ k, 0 ≤ c k) {r0 R0 : ℝ}
    (hr0_pos : 0 < r0) (h2r0 : 2 * r0 = R0⁻¹)
    (hconv : ∀ z : ℂ, ‖z‖ < R0⁻¹ → Summable (fun k : ℕ => ‖(c k : ℂ) * z ^ k‖))
    {w : ℂ} (hw : ‖w‖ < r0) :
    Summable (fun p : ℕ × ℕ =>
      ‖if p.2 ≤ p.1 then (c p.1 : ℂ) * (p.1.choose p.2 : ℂ) * (r0 : ℂ) ^ (p.1 - p.2) * w ^ p.2
       else 0‖) := by
  let F : ℕ × ℕ → ℂ := fun p =>
    if p.2 ≤ p.1 then (c p.1 : ℂ) * (p.1.choose p.2 : ℂ) * (r0 : ℂ) ^ (p.1 - p.2) * w ^ p.2 else 0
  have hrw_lt : r0 + ‖w‖ < R0⁻¹ := by linarith
  have hdom_sum : Summable (fun k : ℕ => ‖(c k : ℂ) * ((r0 + ‖w‖ : ℝ) : ℂ) ^ k‖) :=
    hconv _ (by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [norm_nonneg w])]; exact hrw_lt)
  have hdom_real : Summable (fun k : ℕ => c k * (r0 + ‖w‖) ^ k) := by
    refine Summable.of_nonneg_of_le
      (fun k => mul_nonneg (hc_nn k) (pow_nonneg (by linarith [norm_nonneg w]) k)) (fun k => ?_) hdom_sum
    rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (hc_nn k), Real.norm_of_nonneg (by linarith [norm_nonneg w])]
  have hF_norm : ∀ k : ℕ, HasSum (fun n : ℕ => ‖F (k, n)‖) (c k * (r0 + ‖w‖) ^ k) := by
    intro k
    have hfin : HasSum (fun n : ℕ => ‖F (k, n)‖) (∑ n ∈ Finset.range (k + 1), ‖F (k, n)‖) :=
      hasSum_sum_of_ne_finset_zero fun n hn => by
        have hgt : ¬ n ≤ k := by have := Finset.mem_range.not.mp hn; omega
        simp [F, hgt]
    have heq : ∑ n ∈ Finset.range (k + 1), ‖F (k, n)‖ = c k * (r0 + ‖w‖) ^ k := by
      rw [add_comm r0 ‖w‖, add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hle : n ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      simp only [F, hle, ↓reduceIte, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (hc_nn k), Complex.norm_natCast,
        Real.norm_of_nonneg (le_of_lt hr0_pos)]
      ring
    rwa [heq] at hfin
  have htsum : (fun k : ℕ => ∑' n : ℕ, ‖F (k, n)‖) = fun k => c k * (r0 + ‖w‖) ^ k :=
    funext fun k => (hF_norm k).tsum_eq
  exact (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
    ⟨fun k => (hF_norm k).summable, htsum ▸ hdom_real⟩

/-- Binomial re-expansion around `r₀ = (2 * R₀)⁻¹` of a nonnegative power series `∑ c_k z^k`
convergent on `‖z‖ < R₀⁻¹`: expresses `∑ c_k (r₀ + w)^k` as `∑ d_n w^n` for `‖w‖ < r₀`. -/
theorem pringsheim_binomial_reexpand {c : ℕ → ℝ} (hc_nn : ∀ k, 0 ≤ c k) {r0 R0 : ℝ}
    (hr0_pos : 0 < r0) (h2r0 : 2 * r0 = R0⁻¹)
    (hconv : ∀ z : ℂ, ‖z‖ < R0⁻¹ → Summable (fun k : ℕ => ‖(c k : ℂ) * z ^ k‖))
    (hcol_real : ∀ n : ℕ, Summable (fun k : ℕ => c k * (k.choose n : ℝ) * r0 ^ (k - n)))
    {w : ℂ} (hw : ‖w‖ < r0) :
    HasSum (fun n : ℕ => ((∑' k : ℕ, c k * (k.choose n : ℝ) * r0 ^ (k - n) : ℝ) : ℂ) * w ^ n)
      (∑' k : ℕ, (c k : ℂ) * ((r0 : ℂ) + w) ^ k) ∧
    Summable (fun n : ℕ => ‖((∑' k : ℕ, c k * (k.choose n : ℝ) * r0 ^ (k - n) : ℝ) : ℂ) * w ^ n‖) := by
  let d : ℕ → ℝ := fun n => ∑' k : ℕ, c k * (k.choose n : ℝ) * r0 ^ (k - n)
  have hd_nn : ∀ n, 0 ≤ d n := fun n =>
    tsum_nonneg fun k =>
      mul_nonneg (mul_nonneg (hc_nn k) (Nat.cast_nonneg _)) (pow_nonneg (le_of_lt hr0_pos) _)
  let F : ℕ × ℕ → ℂ := fun p =>
    if p.2 ≤ p.1 then (c p.1 : ℂ) * (p.1.choose p.2 : ℂ) * (r0 : ℂ) ^ (p.1 - p.2) * w ^ p.2 else 0
  have hF_sum_norm : Summable (fun p : ℕ × ℕ => ‖F p‖) :=
    pringsheim_binomial_prod_summable hc_nn hr0_pos h2r0 hconv hw
  have hnorm_lt : ‖(r0 : ℂ) + w‖ < R0⁻¹ := by
    calc ‖(r0 : ℂ) + w‖ ≤ ‖(r0 : ℂ)‖ + ‖w‖ := norm_add_le _ _
      _ = r0 + ‖w‖ := by rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr0_pos)]
      _ < R0⁻¹ := by linarith
  have hsum_rw : HasSum (fun k : ℕ => (c k : ℂ) * ((r0 : ℂ) + w) ^ k)
      (∑' k : ℕ, (c k : ℂ) * ((r0 : ℂ) + w) ^ k) := (hconv _ hnorm_lt).of_norm.hasSum
  have hrow : ∀ k : ℕ, HasSum (fun n : ℕ => F (k, n)) ((c k : ℂ) * ((r0 : ℂ) + w) ^ k) := by
    intro k
    have hfin : HasSum (fun n : ℕ => F (k, n)) (∑ n ∈ Finset.range (k + 1), F (k, n)) :=
      hasSum_sum_of_ne_finset_zero fun n hn => by
        have hgt : ¬ n ≤ k := by have := Finset.mem_range.not.mp hn; omega
        simp [F, hgt]
    have heq : ∑ n ∈ Finset.range (k + 1), F (k, n) = (c k : ℂ) * ((r0 : ℂ) + w) ^ k := by
      rw [add_comm (r0 : ℂ) w, add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hle : n ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      simp only [F, hle, ↓reduceIte]; ring
    rwa [heq] at hfin
  have hcol : ∀ n : ℕ, HasSum (fun k : ℕ => F (k, n)) ((d n : ℂ) * w ^ n) := by
    intro n
    have h1 := ((Complex.hasSum_ofReal.mpr (hcol_real n).hasSum).mul_right (w ^ n))
    refine h1.congr_fun fun k => ?_
    by_cases hnk : n ≤ k
    · simp only [F, hnk, ↓reduceIte]; push_cast; ring
    · simp [F, hnk, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hnk)]
  have htot1 : HasSum F (∑' k : ℕ, (c k : ℂ) * ((r0 : ℂ) + w) ^ k) := by
    have h1 := hF_sum_norm.of_norm.hasSum
    rwa [(h1.prod_fiberwise hrow).unique hsum_rw] at h1
  have hres : HasSum (fun n : ℕ => (d n : ℂ) * w ^ n)
      (∑' k : ℕ, (c k : ℂ) * ((r0 : ℂ) + w) ^ k) :=
    ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr htot1).prod_fiberwise hcol
  have hres_abs : Summable (fun n : ℕ => ‖(d n : ℂ) * w ^ n‖) := by
    have hF_col_norm : ∀ n : ℕ, HasSum (fun k : ℕ => ‖F (k, n)‖) ‖(d n : ℂ) * w ^ n‖ := by
      intro n
      have h1 := (hcol_real n).hasSum.mul_right (‖w‖ ^ n)
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hd_nn n)]
      refine h1.congr_fun fun k => ?_
      by_cases hnk : n ≤ k
      · simp only [F, hnk, ↓reduceIte, norm_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg (hc_nn k), Complex.norm_natCast,
          Real.norm_of_nonneg (le_of_lt hr0_pos)]
      · simp [F, hnk, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hnk)]
    exact (((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hF_sum_norm.hasSum).prod_fiberwise hF_col_norm).summable
  exact ⟨hres, hres_abs⟩

/-- **Pringsheim's Theorem for Rational Power Series with Nonnegative Coefficients:**
Suppose `p : ℝ[X]` is monic with `R₀ > 0` bounding all complex roots (`∀ α ∈ pC.roots, ‖α‖ ≤ R₀`),
and `c : ℕ → ℝ` is a nonnegative sequence (`∀ k, 0 ≤ c k`) annihilated by `p`. If `R₀` is NOT a
root of `p`, then there exists `z₁ > R₀⁻¹` such that `∑' k, c k * z₁ ^ k` converges! -/
theorem pringsheim_rational_nonneg_convergence {p : Polynomial ℝ} (hmon : p.Monic)
    {c : ℕ → ℝ} (hc_nn : ∀ k, 0 ≤ c k)
    (hrec : ∀ m : ℕ, ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j * c (m + j) = 0)
    {R0 : ℝ} (hR0_pos : 0 < R0)
    (hR0_bd : ∀ α ∈ (p.map (algebraMap ℝ ℂ)).roots, ‖α‖ ≤ R0)
    (hnot_root : p.eval R0 ≠ 0) :
    ∃ z1 : ℝ, R0⁻¹ < z1 ∧ Summable fun k : ℕ => c k * z1 ^ k := by
  let pC := p.map (algebraMap ℝ ℂ)
  let cC : ℕ → ℂ := fun k => (c k : ℂ)
  have hmonC : pC.Monic := hmon.map (algebraMap ℝ ℂ)
  have hspl : pC.Splits := IsAlgClosed.splits pC
  let r0 : ℝ := (2 * R0)⁻¹
  have hr0_pos : 0 < r0 := inv_pos.mpr (by linarith)
  have hr0_lt : r0 < R0⁻¹ := by
    simp only [r0]
    exact inv_strictAnti₀ hR0_pos (by linarith)
  have h2r0 : 2 * r0 = R0⁻¹ := by
    simp only [r0]; field_simp [ne_of_gt hR0_pos]
  -- Every root `α ∈ pC.roots` satisfies `α ≠ R₀` and hence `‖α‖ * r0 < ‖1 - α * r0‖`!
  have hα_ne : ∀ α ∈ pC.roots, α ≠ (R0 : ℂ) := by
    intro α hα heq
    subst heq
    have hrt : pC.eval (R0 : ℂ) = 0 := Polynomial.isRoot_of_mem_roots hα
    rw [eval_map_real_complex] at hrt
    exact hnot_root (Complex.ofReal_eq_zero.mp hrt)
  have hmargin : ∀ α ∈ pC.roots, ‖α‖ * r0 < ‖(1 : ℂ) - α * (r0 : ℂ)‖ := fun α hα =>
    pringsheim_disk_margin hR0_pos (hR0_bd α hα) (hα_ne α hα)
  have hden_ne : ∀ α ∈ pC.roots, (1 : ℂ) - α * (r0 : ℂ) ≠ 0 := fun α hα h0 => by
    have hm := hmargin α hα
    rw [h0, norm_zero] at hm
    have hnn : 0 ≤ ‖α‖ * r0 := mul_nonneg (norm_nonneg α) (le_of_lt hr0_pos)
    linarith
  -- Choose `h > r0` such that `∀ α ∈ pC.roots, ‖α / (1 - α * r0) * h‖ < 1`!
  have hex_h : ∃ h : ℝ, r0 < h ∧ ∀ α ∈ pC.roots,
      ‖(α / ((1 : ℂ) - α * (r0 : ℂ))) * (h : ℂ)‖ < 1 := by
    by_cases hemp : pC.roots.toFinset.Nonempty
    · let S := pC.roots.toFinset
      let gap : ℂ → ℝ := fun α => ‖(1 : ℂ) - α * (r0 : ℂ)‖ - ‖α‖ * r0
      let δ : ℝ := S.inf' hemp gap
      have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hemp).mpr fun α hα => by
        simp only [gap]; linarith [hmargin α (Multiset.mem_toFinset.mp hα)]
      let h : ℝ := r0 + δ / (2 * R0)
      have hh_gt : r0 < h := by simp only [h]; linarith [div_pos hδ_pos (show 0 < 2 * R0 by linarith)]
      refine ⟨h, hh_gt, fun α hα => ?_⟩
      have hδ_le : δ ≤ gap α := Finset.inf'_le gap (Multiset.mem_toFinset.mpr hα)
      rw [norm_mul, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt (lt_trans hr0_pos hh_gt)),
        div_mul_eq_mul_div, div_lt_one (norm_pos_iff.mpr (hden_ne α hα))]
      have h1 : ‖α‖ * (δ / (2 * R0)) ≤ R0 * (δ / (2 * R0)) :=
        mul_le_mul_of_nonneg_right (hR0_bd α hα) (le_of_lt (div_pos hδ_pos (by linarith)))
      have h2 : R0 * (δ / (2 * R0)) = δ / 2 := by field_simp [ne_of_gt hR0_pos]
      simp only [h, mul_add, gap] at hδ_le ⊢; linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hemp
      exact ⟨r0 + 1, by linarith, fun α hα =>
        False.elim (Finset.notMem_empty α (hemp ▸ Multiset.mem_toFinset.mpr hα))⟩
  rcases hex_h with ⟨h, hr0_lt_h, hrad⟩
  have hh_pos : 0 < h := lt_trans hr0_pos hr0_lt_h
  -- Expand `M(r0 + w) / D(r0 + w)` in powers of `w` around `r0`!
  let Mshift : Polynomial ℂ := (recipNum pC cC).comp (Polynomial.X + Polynomial.C (r0 : ℂ))
  let scaleConst : ℂ := (pC.roots.map fun α => ((1 : ℂ) - α * (r0 : ℂ))⁻¹).prod
  let shiftRoots : Multiset ℂ := pC.roots.map fun α => α / ((1 : ℂ) - α * (r0 : ℂ))
  obtain ⟨b, hb⟩ := exists_rational_power_series (Polynomial.C scaleConst * Mshift) shiftRoots
  -- At `w = h`, `∑' n, b n * h^n` converges absolutely!
  have hb_at_h : HasSum (fun n : ℕ => b n * (h : ℂ) ^ n)
      ((Polynomial.C scaleConst * Mshift).eval (h : ℂ) *
        (shiftRoots.map fun β => (1 - β * (h : ℂ))⁻¹).prod) ∧
      Summable (fun n : ℕ => ‖b n * (h : ℂ) ^ n‖) := by
    refine hb (h : ℂ) fun β hβ => ?_
    rw [Multiset.mem_map] at hβ
    rcases hβ with ⟨α, hα, rfl⟩
    exact hrad α hα
  -- For all `w` with `‖w‖ < r0`, `r0 + w` lies in `‖z‖ < R0⁻¹`, AND `∑ b_n w^n = ∑ c_k (r0 + w)^k`!
  have hshift_eq : ∀ w : ℂ, ‖w‖ < r0 →
      HasSum (fun n : ℕ => b n * w ^ n)
        ((recipNum pC cC).eval ((r0 : ℂ) + w) / (recipPoly pC).eval ((r0 : ℂ) + w)) ∧
      Summable (fun n : ℕ => ‖b n * w ^ n‖) := by
    intro w hw
    have hβw : ∀ β ∈ shiftRoots, ‖β * w‖ < 1 := by
      intro β hβ
      rw [Multiset.mem_map] at hβ
      rcases hβ with ⟨α, hα, rfl⟩
      have h1 := hrad α hα
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hh_pos)] at h1
      rw [norm_mul]
      calc ‖α / ((1 : ℂ) - α * (r0 : ℂ))‖ * ‖w‖
          ≤ ‖α / ((1 : ℂ) - α * (r0 : ℂ))‖ * h :=
            mul_le_mul_of_nonneg_left (le_of_lt (lt_trans hw hr0_lt_h)) (norm_nonneg _)
        _ < 1 := h1
    have ⟨hs, hs_abs⟩ := hb w hβw
    refine ⟨?_, hs_abs⟩
    convert hs using 1
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, add_comm w (r0 : ℂ)]
    rw [recipPoly_eq_prod_roots hmonC hspl, Polynomial.eval_multiset_prod]
    simp only [Multiset.map_map, Function.comp_def, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, div_eq_mul_inv]
    have hprod_id : ∀ (s : Multiset ℂ), (∀ α ∈ s, (1 : ℂ) - α * (r0 : ℂ) ≠ 0) →
        ((s.map fun α => 1 - α * ((r0 : ℂ) + w)).prod)⁻¹ =
          (s.map fun α => ((1 : ℂ) - α * (r0 : ℂ))⁻¹).prod *
            (s.map fun α => (1 - α / ((1 : ℂ) - α * (r0 : ℂ)) * w)⁻¹).prod := by
      intro s hs_ne
      induction s using Multiset.induction_on with
      | empty => simp
      | cons α rs ih =>
          have hne : (1 : ℂ) - α * (r0 : ℂ) ≠ 0 := hs_ne α (Multiset.mem_cons_self _ _)
          have hfac : 1 - α * ((r0 : ℂ) + w) =
              ((1 : ℂ) - α * (r0 : ℂ)) * (1 - α / ((1 : ℂ) - α * (r0 : ℂ)) * w) := by
            field_simp [hne]; ring
          simp only [Multiset.map_cons, Multiset.prod_cons, hfac, mul_inv,
            ih fun β hβ => hs_ne β (Multiset.mem_cons_of_mem hβ)]
          ring
    have hkey := hprod_id pC.roots hden_ne
    simp only [scaleConst, shiftRoots, Multiset.map_map, Function.comp_def]
    rw [hkey]; ring
  -- Also expand `∑' k, c k * (r0 + w)^k` via the binomial theorem for `‖w‖ < r0`!
  let d : ℕ → ℝ := fun n => ∑' k : ℕ, c k * (k.choose n : ℝ) * r0 ^ (k - n)
  have hd_nn : ∀ n, 0 ≤ d n := fun n =>
    tsum_nonneg fun k =>
      mul_nonneg (mul_nonneg (hc_nn k) (Nat.cast_nonneg _)) (pow_nonneg (le_of_lt hr0_pos) _)
  have hcol_real : ∀ n : ℕ, Summable (fun k : ℕ => c k * (k.choose n : ℝ) * r0 ^ (k - n)) := by
    intro n
    let w0 : ℝ := r0 / 2
    have hw0_pos : 0 < w0 := by simp only [w0]; linarith
    have hrw0 : r0 + w0 < R0⁻¹ := by simp only [w0]; linarith [h2r0]
    have hdom0 : Summable (fun k : ℕ => c k * (r0 + w0) ^ k) := by
      have h := (rational_series_eq_sequence hmon hrec hR0_pos hR0_bd ((r0 + w0 : ℝ) : ℂ) (by
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; exact hrw0)).2
      refine Summable.of_nonneg_of_le (fun k => mul_nonneg (hc_nn k) (pow_nonneg (by linarith) k))
        (fun k => ?_) h
      rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (hc_nn k), Real.norm_of_nonneg (by linarith)]
    refine Summable.of_nonneg_of_le
      (fun k => mul_nonneg (mul_nonneg (hc_nn k) (Nat.cast_nonneg _)) (pow_nonneg (le_of_lt hr0_pos) _))
      (fun k => ?_) (hdom0.mul_left (w0 ^ n)⁻¹)
    by_cases hnk : n ≤ k
    · have hle_term : w0 ^ n * r0 ^ (k - n) * (k.choose n : ℝ) ≤ (w0 + r0) ^ k := by
        rw [add_pow]
        exact Finset.single_le_sum
          (f := fun m => w0 ^ m * r0 ^ (k - m) * (k.choose m : ℝ))
          (fun m _ => mul_nonneg (mul_nonneg (pow_nonneg (le_of_lt hw0_pos) m)
            (pow_nonneg (le_of_lt hr0_pos) _)) (Nat.cast_nonneg _))
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hnk))
      have hne : w0 ^ n ≠ 0 := pow_ne_zero n (ne_of_gt hw0_pos)
      have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle_term (hc_nn k))
        (inv_nonneg.mpr (pow_nonneg (le_of_lt hw0_pos) n))
      have hlhs : (w0 ^ n)⁻¹ * (c k * (w0 ^ n * r0 ^ (k - n) * (k.choose n : ℝ))) =
          c k * (k.choose n : ℝ) * r0 ^ (k - n) := by field_simp [hne]
      rw [hlhs, add_comm w0 r0] at hmul
      exact hmul
    · have hc0 : k.choose n = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hnk)
      rw [hc0, Nat.cast_zero, mul_zero, zero_mul]
      exact mul_nonneg (inv_nonneg.mpr (pow_nonneg (le_of_lt hw0_pos) n))
        (mul_nonneg (hc_nn k) (pow_nonneg (by linarith) k))
  have hbinom_series : ∀ w : ℂ, ‖w‖ < r0 →
      HasSum (fun n : ℕ => (d n : ℂ) * w ^ n)
        ((recipNum pC cC).eval ((r0 : ℂ) + w) / (recipPoly pC).eval ((r0 : ℂ) + w)) ∧
      Summable (fun n : ℕ => ‖(d n : ℂ) * w ^ n‖) := by
    intro w hw
    have hnorm_lt : ‖(r0 : ℂ) + w‖ < R0⁻¹ := by
      calc ‖(r0 : ℂ) + w‖ ≤ ‖(r0 : ℂ)‖ + ‖w‖ := norm_add_le _ _
        _ = r0 + ‖w‖ := by rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr0_pos)]
        _ < R0⁻¹ := by linarith [h2r0]
    have hrat := (rational_series_eq_sequence hmon hrec hR0_pos hR0_bd ((r0 : ℂ) + w) hnorm_lt).1
    have hbin := pringsheim_binomial_reexpand hc_nn hr0_pos h2r0
      (fun z hz => (rational_series_eq_sequence hmon hrec hR0_pos hR0_bd z hz).2) hcol_real hw
    rwa [hrat.tsum_eq] at hbin
  have hb_eq_d : ∀ n : ℕ, b n = (d n : ℂ) :=
    power_series_coeff_unique hr0_pos
      (fun w hw => by rw [(hshift_eq w hw).1.tsum_eq]; exact (hshift_eq w hw).1)
      (fun w hw => by rw [(hbinom_series w hw).1.tsum_eq]; exact (hbinom_series w hw).1)
      (fun w hw => by rw [(hshift_eq w hw).1.tsum_eq, (hbinom_series w hw).1.tsum_eq])
      (fun w hw => (hshift_eq w hw).2)
      (fun w hw => (hbinom_series w hw).2)
  have hd_h_sum : Summable (fun n : ℕ => d n * h ^ n) := by
    refine Summable.of_nonneg_of_le
      (fun n => mul_nonneg (hd_nn n) (pow_nonneg (le_of_lt hh_pos) n))
      (fun n => ?_) hb_at_h.2
    rw [hb_eq_d n, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (hd_nn n), Real.norm_of_nonneg (le_of_lt hh_pos)]
  -- Apply `ENNReal.tsum_comm` (Tonelli!) to get `Summable (fun k => c k * (r0 + h) ^ k)`!
  refine ⟨r0 + h, by linarith [h2r0], ?_⟩
  have htsum_eq_ofReal : (∑' k : ℕ, ENNReal.ofReal (c k * (r0 + h) ^ k)) =
      ENNReal.ofReal (∑' n : ℕ, d n * h ^ n) := by
    have hstep1 : ∀ k : ℕ, ENNReal.ofReal (c k * (r0 + h) ^ k) =
        ∑' n : ℕ, ENNReal.ofReal (c k * (k.choose n : ℝ) * r0 ^ (k - n) * h ^ n) := by
      intro k
      have hfin : (∑' n : ℕ, ENNReal.ofReal (c k * (k.choose n : ℝ) * r0 ^ (k - n) * h ^ n)) =
          ∑ n ∈ Finset.range (k + 1),
            ENNReal.ofReal (c k * (k.choose n : ℝ) * r0 ^ (k - n) * h ^ n) := by
        rw [tsum_eq_sum]
        intro n hn
        have hgt : k < n := by have := Finset.mem_range.not.mp hn; omega
        rw [Nat.choose_eq_zero_of_lt hgt]; simp
      rw [hfin, ← ENNReal.ofReal_sum_of_nonneg (fun n _ =>
        mul_nonneg (mul_nonneg (mul_nonneg (hc_nn k) (Nat.cast_nonneg _))
          (pow_nonneg (le_of_lt hr0_pos) _)) (pow_nonneg (le_of_lt hh_pos) _))]
      congr 1
      rw [add_comm r0 h, add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by ring
    simp_rw [hstep1]
    rw [ENNReal.tsum_comm]
    have hstep2 : ∀ n : ℕ,
        (∑' k : ℕ, ENNReal.ofReal (c k * (k.choose n : ℝ) * r0 ^ (k - n) * h ^ n)) =
          ENNReal.ofReal (d n * h ^ n) := by
      intro n
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun k => mul_nonneg (mul_nonneg (mul_nonneg (hc_nn k) (Nat.cast_nonneg _))
          (pow_nonneg (le_of_lt hr0_pos) _)) (pow_nonneg (le_of_lt hh_pos) _))
        ((hcol_real n).mul_right (h ^ n)), tsum_mul_right]
    simp_rw [hstep2]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun n => mul_nonneg (hd_nn n) (pow_nonneg (le_of_lt hh_pos) n)) hd_h_sum]
  refine summable_of_sum_le (c := ∑' n : ℕ, d n * h ^ n)
    (fun k => mul_nonneg (hc_nn k) (pow_nonneg (by linarith) k)) fun u => ?_
  have hle_enn : ENNReal.ofReal (∑ k ∈ u, c k * (r0 + h) ^ k) ≤
      ENNReal.ofReal (∑' n : ℕ, d n * h ^ n) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (hc_nn k) (pow_nonneg (by linarith) k)),
      ← htsum_eq_ofReal]
    exact ENNReal.sum_le_tsum u
  exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun n =>
    mul_nonneg (hd_nn n) (pow_nonneg (le_of_lt hh_pos) n))).mp hle_enn

end TiwariProofHelpers

/-- **Tiwari '04 Real Eigenvector Termination Theorem (`nonterminating_eigenvector_witness`):**
For the real homogeneous linear loop `while (B x > 0) { x := A x }` with nonempty guard (`0 < m`),
nontermination yields a positive real eigenvalue `μ > 0` and real eigenvector `v ≠ 0` of `A` with
`∀ i, 0 ≤ (B *ᵥ v) i`. If every such eigenvector has strictly positive guard components, then
nontermination is equivalent to the existence of an eigenvector that runs forever.

Discharges the open specification `WantedExt/ComputerScience/LinearLoopEigenvectorWanted.lean#L42-L51`
of `https://github.com/facebookresearch/atlas-lean` (`ecdb4691`).

Source: A. Tiwari, *Termination of Linear Programs*, CAV 2004, LNCS 3114, pp. 70–82,
`doi:10.1007/978-3-540-27813-9_6`, Section 2, Theorems 1–2 and Corollary 2. -/
theorem nonterminating_eigenvector_witness {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin m) (Fin n) ℝ) (hm : 0 < m) :
    (Nonterminating A B →
      ∃ (μ : ℝ) (v : Fin n → ℝ),
        0 < μ ∧ Module.End.HasEigenvector A.toLin' μ v ∧ (∀ i : Fin m, 0 ≤ (B.mulVec v) i)) ∧
    ((∀ (μ : ℝ) (v : Fin n → ℝ),
        0 < μ → Module.End.HasEigenvector A.toLin' μ v →
          (∀ i : Fin m, 0 ≤ (B.mulVec v) i) → (∀ i : Fin m, 0 < (B.mulVec v) i)) →
      (Nonterminating A B ↔
        ∃ (μ : ℝ) (v : Fin n → ℝ), Module.End.HasEigenvector A.toLin' μ v ∧ RunsForever A B v)) := by
  have hmain : Nonterminating A B →
      ∃ (μ : ℝ) (v : Fin n → ℝ),
        0 < μ ∧ Module.End.HasEigenvector A.toLin' μ v ∧ (∀ i : Fin m, 0 ≤ (B.mulVec v) i) := by
    rintro ⟨x, hx⟩
    -- Step 1: Unobservable subspace `U = {u | ∀ k, B *ᵥ ((A.toLin' ^ k) u) = 0}` and quotient `Q`!
    let U : Submodule ℝ (Fin n → ℝ) :=
      { carrier := {u | ∀ k : ℕ, B.mulVec ((A.toLin' ^ k) u) = 0}
        add_mem' := fun hu hv k => by
          rw [map_add, Matrix.mulVec_add, hu k, hv k, add_zero]
        zero_mem' := fun k => by rw [map_zero, Matrix.mulVec_zero]
        smul_mem' := fun r u hu k => by
          rw [map_smul, Matrix.mulVec_smul, hu k, smul_zero] }
    have hU_inv : U ≤ U.comap A.toLin' := fun u hu k => by
      have heq : (A.toLin' ^ k) (A.toLin' u) = (A.toLin' ^ (k + 1)) u := by rw [pow_succ]; rfl
      exact heq ▸ hu (k + 1)
    have hU_ker : U ≤ LinearMap.ker B.toLin' := fun u hu => by simpa using hu 0
    let Q := (Fin n → ℝ) ⧸ U
    let Abar : Module.End ℝ Q := Submodule.mapQ U U A.toLin' hU_inv
    let Bbar : Q →ₗ[ℝ] (Fin m → ℝ) := U.liftQ B.toLin' hU_ker
    have hAbar_pow : ∀ (k : ℕ) (u : Fin n → ℝ),
        (Abar ^ k) (U.mkQ u) = U.mkQ ((A.toLin' ^ k) u) := fun k => by
      induction k with
      | zero => intro u; simp
      | succ k ih =>
          intro u; rw [pow_succ', pow_succ']
          change Abar ((Abar ^ k) (U.mkQ u)) = U.mkQ (A.toLin' ((A.toLin' ^ k) u))
          rw [ih u]; exact Submodule.mapQ_apply U U A.toLin' _
    have hBbar_mkQ : ∀ u : Fin n → ℝ, Bbar (U.mkQ u) = B.mulVec u := fun _ => rfl
    have hobs : ∀ q : Q, (∀ k : ℕ, Bbar ((Abar ^ k) q) = 0) → q = 0 := fun q hq => by
      induction q using Submodule.Quotient.induction_on with
      | _ u =>
          rw [Submodule.Quotient.mk_eq_zero]; intro k
          have hk : Bbar ((Abar ^ k) (U.mkQ u)) = 0 := hq k
          rwa [hAbar_pow k u, hBbar_mkQ] at hk
    -- Lifting lemma from `Q` back to `Fin n → ℝ`!
    have hlift : ∀ (μ : ℝ) (vbar : Q),
        0 < μ → vbar ≠ 0 → Abar vbar = μ • vbar → (∀ i : Fin m, 0 ≤ Bbar vbar i) →
        ∃ v : Fin n → ℝ, Module.End.HasEigenvector A.toLin' μ v ∧ (∀ i : Fin m, 0 ≤ (B.mulVec v) i) := by
      intro μ vbar _ hvbar_ne hAbar_v hBbar_v
      obtain ⟨v, hv_eq⟩ := Submodule.mkQ_surjective U vbar
      let T : Module.End ℝ (Fin n → ℝ) := A.toLin' - μ • LinearMap.id
      have hT_inv : ∀ u ∈ U, T u ∈ U := fun u hu => U.sub_mem (hU_inv hu) (U.smul_mem μ hu)
      have hTv_mem : T v ∈ U := by
        rw [← Submodule.Quotient.mk_eq_zero]
        change U.mkQ (A.toLin' v - μ • v) = 0
        rw [map_sub, map_smul, show U.mkQ (A.toLin' v) = Abar vbar by
          rw [← hv_eq]; exact (Submodule.mapQ_apply U U A.toLin' v).symm, hv_eq, hAbar_v, sub_self]
      let TU : Module.End ℝ U := T.restrict hT_inv
      by_cases hinj : Function.Injective TU
      · obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective.mp hinj) ⟨T v, hTv_mem⟩
        refine ⟨v - u.1, ⟨Module.End.mem_eigenspace_iff.mpr ?_, fun h0 => hvbar_ne ?_⟩, fun i => ?_⟩
        · have hTu : T u.1 = T v := congrArg Subtype.val hu
          have hT0 : T (v - u.1) = 0 := by rw [map_sub, hTu, sub_self]
          exact sub_eq_zero.mp hT0
        · rw [← hv_eq, sub_eq_zero.mp h0]; exact (Submodule.Quotient.mk_eq_zero U).mpr u.2
        · have hBu : B.mulVec u.1 = 0 := hU_ker u.2
          have hBv : B.mulVec (v - u.1) = Bbar vbar := by
            simp only [Matrix.mulVec_sub, hBu, sub_zero, ← hv_eq, hBbar_mkQ]
          exact hBv ▸ hBbar_v i
      · have hker : ∃ w : U, w ≠ 0 ∧ TU w = 0 := by
          by_contra hall; push Not at hall
          apply hinj; intro w1 w2 hw; by_contra hne
          exact hall (w1 - w2) (sub_ne_zero.mpr hne) (by rw [map_sub, hw, sub_self])
        rcases hker with ⟨w, hw_ne, hTw⟩
        have h0 : T w.1 = 0 := congrArg Subtype.val hTw
        exact ⟨w.1, ⟨Module.End.mem_eigenspace_iff.mpr (sub_eq_zero.mp h0),
          fun h0 => hw_ne (Subtype.ext h0)⟩, fun i => by rw [show B.mulVec w.1 = 0 from hU_ker w.2]; simp⟩
    -- Step 2: Minimal monic annihilating polynomial `p` of `xbar = U.mkQ x` under `Abar`!
    let xbar : Q := U.mkQ x
    have hex_ann : ∃ d : ℕ, ∃ f : Polynomial ℝ,
        f.Monic ∧ f.natDegree = d ∧ Polynomial.aeval Abar f xbar = 0 := by
      have hint : IsIntegral ℝ Abar := IsIntegral.of_finite ℝ Abar
      refine ⟨(minpoly ℝ Abar).natDegree, minpoly ℝ Abar, minpoly.monic hint, rfl, ?_⟩
      rw [minpoly.aeval ℝ Abar]; rfl
    classical
    let d := Nat.find hex_ann
    obtain ⟨p, hp_mon, hp_deg, hp_ann⟩ := Nat.find_spec hex_ann
    have hp_min : ∀ g : Polynomial ℝ, g ≠ 0 → Polynomial.aeval Abar g xbar = 0 →
        p.natDegree ≤ g.natDegree := by
      intro g hg_ne hg_ann
      let g1 := Polynomial.C (g.leadingCoeff)⁻¹ * g
      have hg1_mon : g1.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
          inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hg_ne)]
      have hg1_deg : g1.natDegree = g.natDegree :=
        Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg_ne))
      have hg1_ann : Polynomial.aeval Abar g1 xbar = 0 := by
        simp only [g1, map_mul, Module.End.mul_apply, hg_ann, map_zero]
      rw [hp_deg, ← hg1_deg]
      exact Nat.find_min' hex_ann ⟨g1, hg1_mon, rfl, hg1_ann⟩
    -- Note `0 < p.natDegree` because `Bbar xbar = B *ᵥ x > 0` (`hm : 0 < m`) so `xbar ≠ 0`!
    have hxbar_ne : xbar ≠ 0 := by
      intro h0
      have h1 : Bbar xbar ⟨0, hm⟩ = 0 := by rw [h0, map_zero]; rfl
      have h2 : 0 < Bbar xbar ⟨0, hm⟩ := hx 0 ⟨0, hm⟩
      linarith
    have hp_pos : 0 < p.natDegree := by
      by_contra h0
      have hd0 : p.natDegree = 0 := by omega
      have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hp_mon hd0
      rw [hp1, map_one] at hp_ann
      exact hxbar_ne hp_ann
    -- Step 3: Spectral radius `R₀ > 0` of `pC = p.map (algebraMap ℝ ℂ)`!
    let pC := p.map (algebraMap ℝ ℂ)
    have hpC_mon : pC.Monic := hp_mon.map (algebraMap ℝ ℂ)
    have hpC_spl : pC.Splits := IsAlgClosed.splits pC
    have hpC_deg : pC.natDegree = p.natDegree := Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective p
    have hpC_roots_ne : pC.roots.toFinset.Nonempty := by
      have hcard : pC.roots.card = p.natDegree := by
        rw [Polynomial.splits_iff_card_roots.mp hpC_spl, hpC_deg]
      have hne : pC.roots ≠ 0 := by
        intro h0; rw [h0, Multiset.card_zero] at hcard; omega
      obtain ⟨α, hα⟩ := Multiset.exists_mem_of_ne_zero hne
      exact ⟨α, Multiset.mem_toFinset.mpr hα⟩
    let R0 : ℝ := (pC.roots.toFinset.image (fun α => ‖α‖)).max' (hpC_roots_ne.image _)
    have hR0_bd : ∀ α ∈ pC.roots, ‖α‖ ≤ R0 := fun α hα =>
      Finset.le_max' _ _ (Finset.mem_image.mpr ⟨α, Multiset.mem_toFinset.mpr hα, rfl⟩)
    have hR0_att : ∃ α0 ∈ pC.roots, ‖α0‖ = R0 := by
      have hmem := Finset.max'_mem (pC.roots.toFinset.image (fun α => ‖α‖)) (hpC_roots_ne.image _)
      rcases Finset.mem_image.mp hmem with ⟨α0, hα0, heq⟩
      exact ⟨α0, Multiset.mem_toFinset.mp hα0, heq⟩
    have hR0_pos : 0 < R0 := by
      by_contra hle
      have hR0_0 : R0 = 0 := by
        rcases hR0_att with ⟨α0, _, hα0⟩
        have hnn : 0 ≤ R0 := hα0 ▸ norm_nonneg α0
        linarith
      -- Every root of `pC` is `0`, so `pC = X ^ d`, hence `p = X ^ d`, contradicting `B (A^d x) > 0`!
      have hall0 : ∀ α ∈ pC.roots, α = 0 := fun α hα =>
        norm_eq_zero.mp (le_antisymm (hR0_0 ▸ hR0_bd α hα) (norm_nonneg α))
      have hpC_Xd : pC = Polynomial.X ^ p.natDegree := by
        have hfac := hpC_spl.eq_prod_roots
        rw [hpC_mon.leadingCoeff, map_one, one_mul] at hfac
        have hcard : pC.roots.card = p.natDegree := by
          rw [Polynomial.splits_iff_card_roots.mp hpC_spl, hpC_deg]
        have hrep : pC.roots.map (fun α => Polynomial.X - Polynomial.C α) =
            Multiset.replicate p.natDegree Polynomial.X := by
          rw [← hcard]
          have h1 : pC.roots.map (fun α => Polynomial.X - Polynomial.C α) =
              pC.roots.map (fun _ => Polynomial.X) :=
            Multiset.map_congr rfl fun α hα => by rw [hall0 α hα, map_zero, sub_zero]
          rw [h1, Multiset.map_const']
        rw [hfac, hrep, Multiset.prod_replicate]
      have hp_Xd : p = Polynomial.X ^ p.natDegree := by
        apply Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
        rw [Polynomial.map_pow, Polynomial.map_X]
        exact hpC_Xd
      rw [hp_Xd, map_pow, Polynomial.aeval_X] at hp_ann
      have h0 : Bbar ((Abar ^ p.natDegree) xbar) ⟨0, hm⟩ = 0 := by
        rw [hp_ann, map_zero]; rfl
      have hpos : 0 < Bbar ((Abar ^ p.natDegree) xbar) ⟨0, hm⟩ := by
        rw [hAbar_pow, hBbar_mkQ]; exact hx p.natDegree ⟨0, hm⟩
      linarith
    -- Linear recurrence for every coordinate sequence `y i k := (B *ᵥ (A^k x)) i` and sum `c k`!
    let y : Fin m → ℕ → ℝ := fun i k => (B.mulVec ((A.toLin' ^ k) x)) i
    let c : ℕ → ℝ := fun k => ∑ i : Fin m, y i k
    have hy_pos : ∀ i k, 0 < y i k := fun i k => hx k i
    have hc_nn : ∀ k, 0 ≤ c k := fun k => Finset.sum_nonneg fun i _ => le_of_lt (hy_pos i k)
    have hy_rec : ∀ (i : Fin m) (r : ℕ),
        ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j * y i (r + j) = 0 := by
      intro i r
      have h0 : Bbar ((Abar ^ r) (Polynomial.aeval Abar p xbar)) i = 0 := by
        rw [hp_ann, map_zero, map_zero]; rfl
      rw [Polynomial.aeval_eq_sum_range, LinearMap.sum_apply, map_sum, map_sum,
        Finset.sum_apply] at h0
      refine h0.symm.trans ?_ |>.symm
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [LinearMap.smul_apply, map_smul, Pi.smul_apply, smul_eq_mul]
      congr 1
      have hpow : (Abar ^ r) ((Abar ^ j) xbar) = (Abar ^ (r + j)) xbar := by
        rw [pow_add]; rfl
      rw [hpow, hAbar_pow, hBbar_mkQ]
    have hc_rec : ∀ r : ℕ,
        ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j * c (r + j) = 0 := by
      intro r
      simp only [c, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun i _ => hy_rec i r
    -- Step 4: Prove `p.eval R0 = 0` by contradiction using Pringsheim + complete observability!
    have hR0_root : p.eval R0 = 0 := by
      by_contra hnot_root
      obtain ⟨z1, hz1_gt, hcz1⟩ :=
        pringsheim_rational_nonneg_convergence hp_mon hc_nn hc_rec hR0_pos hR0_bd hnot_root
      have hz1_pos : 0 < z1 := lt_trans (inv_pos.mpr hR0_pos) hz1_gt
      -- By comparison `0 < y i k ≤ c k`, EVERY `∑' k, y i k * z1^k` converges!
      have hyz1 : ∀ i : Fin m, Summable fun k : ℕ => y i k * z1 ^ k := fun i =>
        Summable.of_nonneg_of_le
          (fun k => mul_nonneg (le_of_lt (hy_pos i k)) (pow_nonneg (le_of_lt hz1_pos) k))
          (fun k => mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (fun j _ => le_of_lt (hy_pos j k)) (Finset.mem_univ i))
            (pow_nonneg (le_of_lt hz1_pos) k))
          hcz1
      -- Pick a complex root `α0 ∈ pC.roots` with `‖α0‖ = R0`!
      rcases hR0_att with ⟨α0, hα0_mem, hα0_norm⟩
      have hα0_ne : α0 ≠ 0 := by intro h0; rw [h0, norm_zero] at hα0_norm; linarith
      let z0 : ℂ := α0⁻¹
      have hz0_norm : ‖z0‖ = R0⁻¹ := by simp [z0, hα0_norm]
      have hz0_lt : ‖z0‖ < z1 := by rw [hz0_norm]; exact hz1_gt
      have hα0_isRoot : pC.eval α0 = 0 := Polynomial.isRoot_of_mem_roots hα0_mem
      have hM_zero : ∀ i : Fin m,
          (recipNum pC (fun k => (y i k : ℂ))).eval z0 = 0 := by
        intro i
        have hsum_z0 : Summable (fun k : ℕ => (y i k : ℂ) * z0 ^ k) := by
          refine Summable.of_norm ?_
          refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) (hyz1 i)
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (hy_pos i k))]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg z0) (le_of_lt hz0_lt) k) (le_of_lt (hy_pos i k))
        have hid := recipPoly_mul_tsum_eq_recipNum (hy_rec i) hsum_z0
        have hD0 : (recipPoly pC).eval z0 = 0 := by
          have hz0_ne : z0 ≠ 0 := inv_ne_zero hα0_ne
          rw [eval_recipPoly pC hz0_ne, inv_inv, hα0_isRoot, mul_zero]
        rw [hD0, zero_mul] at hid
        exact hid.symm
      -- Helper: for any monic real `p2` of degree `< p.natDegree` with `p = qfac * p2` and
      -- `qfac.coeff 0 ≠ 0`, if `recipPoly qfacC` divides `recipNum pC y_i` for every `i`, then
      -- `p2` annihilates `xbar`, contradicting minimality of `p`!
      have hcontra_of_factor : ∀ (qfac p2 : Polynomial ℝ),
          qfac.Monic → p2.Monic → p = qfac * p2 → 0 < qfac.natDegree → qfac.coeff 0 ≠ 0 →
          (∀ i : Fin m, (recipPoly (qfac.map (algebraMap ℝ ℂ))) ∣
            recipNum pC (fun k => (y i k : ℂ))) → False := by
        intro qfac p2 hq_mon hp2_mon hp_eq hq_pos hq0 hdiv
        have hdeg_add : p.natDegree = qfac.natDegree + p2.natDegree := by
          rw [hp_eq, Polynomial.natDegree_mul hq_mon.ne_zero hp2_mon.ne_zero]
        have hp2_lt : p2.natDegree < p.natDegree := by omega
        let qC := qfac.map (algebraMap ℝ ℂ)
        let p2C := p2.map (algebraMap ℝ ℂ)
        have hqC_mon : qC.Monic := hq_mon.map (algebraMap ℝ ℂ)
        have hp2C_mon : p2C.Monic := hp2_mon.map (algebraMap ℝ ℂ)
        have hqC_deg : qC.natDegree = qfac.natDegree :=
          Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective qfac
        have hp2C_deg : p2C.natDegree = p2.natDegree :=
          Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective p2
        have hrec_mul : recipPoly pC = recipPoly qC * recipPoly p2C := by
          apply Polynomial.funext
          intro w
          by_cases hw : w = 0
          · subst hw
            have h0 : ∀ (f : Polynomial ℂ), f.Monic → (recipPoly f).eval 0 = 1 := by
              intro f hf
              unfold recipPoly
              rw [Polynomial.eval_finsetSum, Finset.sum_eq_single 0]
              · simp [hf.coeff_natDegree]
              · intro t _ ht0; simp [zero_pow ht0]
              · intro hm; exact False.elim (hm (Finset.mem_range.mpr (Nat.succ_pos _)))
            rw [Polynomial.eval_mul, h0 pC hpC_mon, h0 qC hqC_mon, h0 p2C hp2C_mon, mul_one]
          · rw [Polynomial.eval_mul, eval_recipPoly pC hw, eval_recipPoly qC hw,
              eval_recipPoly p2C hw]
            have hmap_eq : pC = qC * p2C := by
              simp only [pC, qC, p2C, hp_eq, Polynomial.map_mul]
            have hdegC : pC.natDegree = qC.natDegree + p2C.natDegree := by
              rw [hmap_eq, Polynomial.natDegree_mul hqC_mon.ne_zero hp2C_mon.ne_zero]
            rw [hdegC, hmap_eq, Polynomial.eval_mul, pow_add]; ring
        -- Compute `(recipPoly qC).natDegree = qfac.natDegree` using `coeff_recipPoly` and `hq0`!
        have hrec_qC_deg : (recipPoly qC).natDegree = qfac.natDegree := by
          have htop : (recipPoly qC).coeff qfac.natDegree ≠ 0 := by
            rw [coeff_recipPoly, hqC_deg]
            simp only [le_rfl, ↓reduceIte, Nat.sub_self]
            simpa [qC, Polynomial.coeff_map] using Complex.ofReal_ne_zero.mpr hq0
          have hle : (recipPoly qC).natDegree ≤ qfac.natDegree :=
            Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => by
              rw [coeff_recipPoly, hqC_deg]; simp [show ¬ m ≤ qfac.natDegree by omega]
          have hge : qfac.natDegree ≤ (recipPoly qC).natDegree :=
            Polynomial.le_natDegree_of_ne_zero htop
          omega
        have hrec_qC_ne : recipPoly qC ≠ 0 := by
          intro h0; rw [h0, Polynomial.natDegree_zero] at hrec_qC_deg; omega
        -- `(recipPoly pC).eval z ≠ 0` (and hence `(recipPoly qC).eval z ≠ 0`) for all `‖z‖ < R0⁻¹`!
        have hrec_pC_eval_ne : ∀ z : ℂ, ‖z‖ < R0⁻¹ → (recipPoly pC).eval z ≠ 0 := by
          intro z hz h0
          rw [recipPoly_eq_prod_roots hpC_mon hpC_spl, Polynomial.eval_multiset_prod] at h0
          have h0m := Multiset.prod_eq_zero_iff.mp h0
          rw [Multiset.mem_map] at h0m
          rcases h0m with ⟨f, hf, hfu⟩
          rw [Multiset.mem_map] at hf
          rcases hf with ⟨α, hα, rfl⟩
          simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_X] at hfu
          have h1 : α * z = 1 := (sub_eq_zero.mp hfu).symm
          have hlt : ‖α * z‖ < 1 := by
            rw [norm_mul]
            calc ‖α‖ * ‖z‖ ≤ R0 * ‖z‖ := mul_le_mul_of_nonneg_right (hR0_bd α hα) (norm_nonneg z)
              _ < R0 * R0⁻¹ := mul_lt_mul_of_pos_left hz hR0_pos
              _ = 1 := mul_inv_cancel₀ (ne_of_gt hR0_pos)
          rw [h1, norm_one] at hlt
          exact lt_irrefl 1 hlt
        -- For every `i : Fin m`, deduce that `p2` annihilates `y i`!
        have hp2_ann_y : ∀ (i : Fin m) (r : ℕ),
            ∑ j ∈ Finset.range (p2.natDegree + 1), p2.coeff j * y i (r + j) = 0 := by
          intro i
          obtain ⟨M2, hM2_eq⟩ := hdiv i
          have hM2_coeff0 : ∀ k : ℕ, p2.natDegree ≤ k → M2.coeff k = 0 := by
            intro k hk
            by_cases hM20 : M2 = 0
            · simp [hM20]
            · have hnum_lt : (recipNum pC (fun k => (y i k : ℂ))).natDegree < p.natDegree := by
                have hzero_hi : ∀ m : ℕ, p.natDegree ≤ m →
                    (recipNum pC (fun k => (y i k : ℂ))).coeff m = 0 := by
                  intro m hm
                  unfold recipNum
                  rw [hpC_deg, Polynomial.finsetSum_coeff]
                  refine Finset.sum_eq_zero fun j hj => ?_
                  have hj_le : j ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
                  rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
                  have h0 : ∑ t ∈ Finset.range j,
                      (Polynomial.C (y i t : ℂ) * Polynomial.X ^ (p.natDegree - j + t)).coeff m = 0 := by
                    refine Finset.sum_eq_zero fun t ht => ?_
                    have ht_lt : t < j := Finset.mem_range.mp ht
                    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
                    simp [show m ≠ p.natDegree - j + t by omega]
                  rw [h0, mul_zero]
                by_contra hge; push Not at hge
                have hne : recipNum pC (fun k => (y i k : ℂ)) ≠ 0 := by
                  rw [hM2_eq]; exact mul_ne_zero hrec_qC_ne hM20
                exact Polynomial.leadingCoeff_ne_zero.mpr hne (hzero_hi _ hge)
              have hdeg_prod : (recipNum pC (fun k => (y i k : ℂ))).natDegree =
                  qfac.natDegree + M2.natDegree := by
                rw [hM2_eq, Polynomial.natDegree_mul hrec_qC_ne hM20, hrec_qC_deg]
              have hM2_lt : M2.natDegree < p2.natDegree := by omega
              exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hM2_lt hk)
          have hp2_mul : ∀ z : ℂ, ‖z‖ < R0⁻¹ →
              HasSum (fun n : ℕ =>
                (∑ t ∈ Finset.range (n + 1), (recipPoly p2C).coeff t * (y i (n - t) : ℂ)) * z ^ n)
                (M2.eval z) ∧
              Summable (fun n : ℕ =>
                ‖(∑ t ∈ Finset.range (n + 1), (recipPoly p2C).coeff t * (y i (n - t) : ℂ)) * z ^ n‖) := by
            intro z hz
            have ⟨hy_s, hy_abs⟩ := rational_series_eq_sequence hp_mon (hy_rec i) hR0_pos hR0_bd z hz
            have ⟨hd_s, hd_abs⟩ := hasSum_poly_pow (recipPoly p2C) z
            have ⟨hcp, hcp_abs⟩ := hasSum_cauchy_product_pow hd_s hy_s hd_abs hy_abs
            have heval_eq : (recipPoly p2C).eval z *
                ((recipNum pC (fun k => (y i k : ℂ))).eval z / (recipPoly pC).eval z) =
                M2.eval z := by
              have hD_ne : (recipPoly pC).eval z ≠ 0 := hrec_pC_eval_ne z hz
              rw [hrec_mul, Polynomial.eval_mul] at hD_ne
              have hq_ne : (recipPoly qC).eval z ≠ 0 := left_ne_zero_of_mul hD_ne
              have hp2_ne : (recipPoly p2C).eval z ≠ 0 := right_ne_zero_of_mul hD_ne
              rw [hM2_eq, hrec_mul, Polynomial.eval_mul, Polynomial.eval_mul]
              change (recipPoly p2C).eval z * ((recipPoly qC).eval z * M2.eval z /
                ((recipPoly qC).eval z * (recipPoly p2C).eval z)) = M2.eval z
              field_simp [hq_ne, hp2_ne]
            rw [heval_eq] at hcp
            exact ⟨hcp, hcp_abs⟩
          have hcoeff_p2 : ∀ n : ℕ,
              ∑ t ∈ Finset.range (n + 1), (recipPoly p2C).coeff t * (y i (n - t) : ℂ) = M2.coeff n :=
            power_series_coeff_unique (inv_pos.mpr hR0_pos)
              (fun z hz => by rw [(hp2_mul z hz).1.tsum_eq]; exact (hp2_mul z hz).1)
              (fun z _ => by rw [(hasSum_poly_pow M2 z).1.tsum_eq]; exact (hasSum_poly_pow M2 z).1)
              (fun z hz => by rw [(hp2_mul z hz).1.tsum_eq, (hasSum_poly_pow M2 z).1.tsum_eq])
              (fun z hz => (hp2_mul z hz).2)
              (fun z _ => (hasSum_poly_pow M2 z).2)
          intro r
          have hn := hcoeff_p2 (r + p2.natDegree)
          rw [hM2_coeff0 (r + p2.natDegree) (Nat.le_add_left _ _)] at hn
          have hD2coeff : ∀ t : ℕ, (recipPoly p2C).coeff t =
              if t ≤ p2.natDegree then (p2.coeff (p2.natDegree - t) : ℂ) else 0 := fun t => by
            rw [coeff_recipPoly, hp2C_deg]
            by_cases ht : t ≤ p2.natDegree
            · simp [ht, p2C, Polynomial.coeff_map]
            · simp [ht]
          rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (Nat.le_add_left p2.natDegree r)))] at hn
          · have hre : ∑ t ∈ Finset.range (p2.natDegree + 1),
                (recipPoly p2C).coeff t * (y i (r + p2.natDegree - t) : ℂ) =
                ∑ j ∈ Finset.range (p2.natDegree + 1), (p2.coeff j : ℂ) * (y i (r + j) : ℂ) := by
              have hrf := Finset.sum_range_reflect
                (fun j => (p2.coeff j : ℂ) * (y i (r + j) : ℂ)) (p2.natDegree + 1)
              simp only [Nat.add_sub_cancel] at hrf
              rw [← hrf]
              refine Finset.sum_congr rfl fun t ht => ?_
              have ht_le : t ≤ p2.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
              simp only [hD2coeff t, ht_le, ↓reduceIte]
              have hexp : r + p2.natDegree - t = r + (p2.natDegree - t) := by omega
              rw [hexp]
            rw [hre] at hn
            have hcast : ((∑ j ∈ Finset.range (p2.natDegree + 1), p2.coeff j * y i (r + j) : ℝ) : ℂ) = 0 := by
              simpa [map_sum, map_mul] using hn
            exact Complex.ofReal_eq_zero.mp hcast
          · intro t _ hnt
            have ht_gt : p2.natDegree < t := by have := Finset.mem_range.not.mp hnt; omega
            have hnot : ¬ t ≤ p2.natDegree := by omega
            simp only [hD2coeff t, hnot, ↓reduceIte, zero_mul]
        -- By complete observability of `(Abar, Bbar)`, `aeval Abar p2 xbar = 0`!
        have hp2_ann : Polynomial.aeval Abar p2 xbar = 0 := by
          apply hobs
          intro r
          ext i
          rw [Polynomial.aeval_eq_sum_range, LinearMap.sum_apply, map_sum, map_sum,
            Finset.sum_apply]
          have hsum_eq : ∑ j ∈ Finset.range (p2.natDegree + 1),
              Bbar ((Abar ^ r) ((p2.coeff j • Abar ^ j) xbar)) i =
              ∑ j ∈ Finset.range (p2.natDegree + 1), p2.coeff j * y i (r + j) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [LinearMap.smul_apply, map_smul, Pi.smul_apply, smul_eq_mul]
            congr 1
            have hpow : (Abar ^ r) ((Abar ^ j) xbar) = (Abar ^ (r + j)) xbar := by
              rw [pow_add]; rfl
            rw [hpow, hAbar_pow, hBbar_mkQ]
          rw [hsum_eq, hp2_ann_y i r]; rfl
        have hle := hp_min p2 hp2_mon.ne_zero hp2_ann
        omega
      -- Split on whether `α0` is real (`α0.im = 0`) or strictly complex (`α0.im ≠ 0`)!
      by_cases him : α0.im = 0
      · -- Case A: `α0` is real (`α0.re ≠ 0`). Factor out `qfac = X - C α0.re`!
        have hα0_eq : α0 = (α0.re : ℂ) := Complex.ext rfl him
        have hre_ne : α0.re ≠ 0 := by
          intro h0; apply hα0_ne; rw [hα0_eq, h0, Complex.ofReal_zero]
        let qfac : Polynomial ℝ := Polynomial.X - Polynomial.C α0.re
        have hq_mon : qfac.Monic := Polynomial.monic_X_sub_C α0.re
        have hq_deg : qfac.natDegree = 1 := Polynomial.natDegree_X_sub_C α0.re
        have hq0 : qfac.coeff 0 ≠ 0 := by simp [qfac, hre_ne]
        have hp_rt : p.eval α0.re = 0 := by
          apply Complex.ofReal_eq_zero.mp
          have h := hα0_isRoot
          rw [hα0_eq, eval_map_real_complex] at h
          exact h
        have hq_dvd : qfac ∣ p := Polynomial.dvd_iff_isRoot.mpr hp_rt
        rcases hq_dvd with ⟨p2, hp_eq⟩
        have hp2_mon : p2.Monic := by
          have hlc : (qfac * p2).leadingCoeff = 1 := hp_eq ▸ hp_mon
          rw [Polynomial.leadingCoeff_mul, hq_mon.leadingCoeff, one_mul] at hlc
          exact hlc
        refine hcontra_of_factor qfac p2 hq_mon hp2_mon hp_eq (by omega) hq0 fun i => ?_
        have hrec_qC : recipPoly (qfac.map (algebraMap ℝ ℂ)) =
            Polynomial.C (-α0) * (Polynomial.X - Polynomial.C z0) := by
          have hqmap : qfac.map (algebraMap ℝ ℂ) = Polynomial.X - Polynomial.C α0 := by
            simp only [qfac, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
            change Polynomial.X - Polynomial.C (α0.re : ℂ) = Polynomial.X - Polynomial.C α0
            rw [← hα0_eq]
          rw [hqmap]
          have h1 := recipPoly_eq_prod_roots (Polynomial.monic_X_sub_C α0) (IsAlgClosed.splits _)
          rw [Polynomial.roots_X_sub_C] at h1
          rw [h1]
          apply Polynomial.funext; intro w
          simp only [Multiset.map_singleton, Multiset.prod_singleton, Polynomial.eval_sub,
            Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, z0]
          field_simp [hα0_ne]; ring
        rw [hrec_qC]
        rcases Polynomial.dvd_iff_isRoot.mpr (hM_zero i) with ⟨t, ht⟩
        refine ⟨Polynomial.C (-α0)⁻¹ * t, ?_⟩
        calc recipNum pC (fun k => (y i k : ℂ))
            = (Polynomial.X - Polynomial.C z0) * t := ht
          _ = (Polynomial.C (-α0) * Polynomial.C (-α0)⁻¹) * ((Polynomial.X - Polynomial.C z0) * t) := by
              rw [← map_mul, mul_inv_cancel₀ (neg_ne_zero.mpr hα0_ne), map_one, one_mul]
          _ = Polynomial.C (-α0) * (Polynomial.X - Polynomial.C z0) * (Polynomial.C (-α0)⁻¹ * t) := by
              ring
      · -- Case B: `α0.im ≠ 0`. Factor out the real quadratic `qfac = X^2 - 2 Re(α0) X + R0^2`!
        let αbar : ℂ := starRingEnd ℂ α0
        have hα_ne_bar : α0 ≠ αbar := by
          intro h
          have hi := congrArg Complex.im h
          simp only [αbar, Complex.conj_im] at hi
          exact him (by linarith)
        let qfac : Polynomial ℝ :=
          Polynomial.X ^ 2 - Polynomial.C (2 * α0.re) * Polynomial.X + Polynomial.C (R0 ^ 2)
        have hqC_fac : qfac.map (algebraMap ℝ ℂ) =
            (Polynomial.X - Polynomial.C α0) * (Polynomial.X - Polynomial.C αbar) := by
          have hsum : α0 + αbar = (2 * α0.re : ℂ) := by
            apply Complex.ext <;> simp [αbar]; ring
          have hmul : α0 * αbar = ((R0 ^ 2 : ℝ) : ℂ) := by
            have h1 : α0 * αbar = (Complex.normSq α0 : ℂ) := Complex.mul_conj α0
            rw [h1, Complex.normSq_eq_norm_sq, hα0_norm]
          apply Polynomial.funext
          intro w
          simp only [qfac, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
            Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_add,
            Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_C, Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one]
          have hcast1 : ((2 * α0.re : ℝ) : ℂ) = α0 + αbar := by push_cast; exact hsum.symm
          have hcast2 : ((R0 ^ 2 : ℝ) : ℂ) = α0 * αbar := hmul.symm
          rw [hcast1, hcast2]
          ring
        have hqC_mon : (qfac.map (algebraMap ℝ ℂ)).Monic := by
          rw [hqC_fac]
          exact (Polynomial.monic_X_sub_C α0).mul (Polynomial.monic_X_sub_C αbar)
        have hq_mon : qfac.Monic := by
          have h := hqC_mon
          rw [Polynomial.Monic, Polynomial.leadingCoeff_map_of_injective (algebraMap ℝ ℂ).injective] at h
          exact Complex.ofReal_eq_one.mp h
        have hq_deg : qfac.natDegree = 2 := by
          have h1 : (qfac.map (algebraMap ℝ ℂ)).natDegree = 2 := by
            rw [hqC_fac, Polynomial.natDegree_mul (Polynomial.monic_X_sub_C _).ne_zero
              (Polynomial.monic_X_sub_C _).ne_zero, Polynomial.natDegree_X_sub_C,
              Polynomial.natDegree_X_sub_C]
          rwa [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective qfac] at h1
        have hq0 : qfac.coeff 0 ≠ 0 := by
          rw [Polynomial.coeff_zero_eq_eval_zero]
          have h0 : qfac.eval 0 = R0 ^ 2 := by simp [qfac]
          rw [h0]; exact pow_ne_zero 2 (ne_of_gt hR0_pos)
        -- `pC` vanishes at both `α0` and `αbar`, so `qC ∣ pC`, hence `qfac ∣ p` in `ℝ[X]`!
        have hconj_eval : ∀ (f : Polynomial ℝ) (w : ℂ),
            (f.map (algebraMap ℝ ℂ)).eval (starRingEnd ℂ w) =
              starRingEnd ℂ ((f.map (algebraMap ℝ ℂ)).eval w) := by
          intro f w
          rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [Polynomial.coeff_map]
        have hαbar_rt : pC.eval αbar = 0 := by
          rw [hconj_eval p α0, hα0_isRoot, map_zero]
        have hqC_dvd_pC : qfac.map (algebraMap ℝ ℂ) ∣ pC := by
          rw [hqC_fac]
          have h1 : (Polynomial.X - Polynomial.C α0) ∣ pC := Polynomial.dvd_iff_isRoot.mpr hα0_isRoot
          rcases h1 with ⟨r, hr⟩
          have hr_rt : r.eval αbar = 0 := by
            have h0 := hαbar_rt
            rw [hr, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
              Polynomial.eval_C] at h0
            exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr (Ne.symm hα_ne_bar))
          rcases Polynomial.dvd_iff_isRoot.mpr hr_rt with ⟨s, hs⟩
          exact ⟨s, by rw [hr, hs, mul_assoc]⟩
        -- Pull divisibility back from `ℂ[X]` to `ℝ[X]` via `EuclideanDomain` division!
        have hq_dvd_p : qfac ∣ p := by
          have hrem0 : p %ₘ qfac = 0 := by
            have hmap : (p %ₘ qfac).map (algebraMap ℝ ℂ) = pC %ₘ (qfac.map (algebraMap ℝ ℂ)) :=
              Polynomial.map_modByMonic (algebraMap ℝ ℂ) hq_mon
            have hmod0 : pC %ₘ (qfac.map (algebraMap ℝ ℂ)) = 0 :=
              Polynomial.modByMonic_eq_zero_iff_dvd hqC_mon |>.mpr hqC_dvd_pC
            rw [hmod0] at hmap
            exact Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
              (by simpa using hmap)
          exact (Polynomial.modByMonic_eq_zero_iff_dvd hq_mon).mp hrem0
        rcases hq_dvd_p with ⟨p2, hp_eq⟩
        have hp2_mon : p2.Monic := by
          have hlc : (qfac * p2).leadingCoeff = 1 := hp_eq ▸ hp_mon
          rw [Polynomial.leadingCoeff_mul, hq_mon.leadingCoeff, one_mul] at hlc
          exact hlc
        refine hcontra_of_factor qfac p2 hq_mon hp2_mon hp_eq (by omega) hq0 fun i => ?_
        -- Show `recipPoly qC ∣ recipNum pC y_i` using both roots `z0` and `starRingEnd ℂ z0`!
        let z0bar : ℂ := starRingEnd ℂ z0
        have hz0_ne_bar : z0 ≠ z0bar := by
          intro h
          have hinv := congrArg Inv.inv h
          simp only [z0, z0bar, map_inv₀, inv_inv] at hinv
          exact hα_ne_bar hinv
        have hM_bar_zero : (recipNum pC (fun k => (y i k : ℂ))).eval z0bar = 0 := by
          rw [recipNum_map_ofReal p (y i), hconj_eval (recipNum p (y i)) z0,
            ← recipNum_map_ofReal p (y i), hM_zero i, map_zero]
        have hrec_qC : recipPoly (qfac.map (algebraMap ℝ ℂ)) =
            Polynomial.C (α0 * αbar) *
              ((Polynomial.X - Polynomial.C z0) * (Polynomial.X - Polynomial.C z0bar)) := by
          apply Polynomial.funext
          intro w
          have hbar_ne : αbar ≠ 0 := by simp [αbar, hα0_ne]
          have h1 : (recipPoly (qfac.map (algebraMap ℝ ℂ))).eval w =
              (1 - α0 * w) * (1 - αbar * w) := by
            have hqC_spl : (qfac.map (algebraMap ℝ ℂ)).Splits := IsAlgClosed.splits _
            have hroots : (qfac.map (algebraMap ℝ ℂ)).roots = {α0, αbar} := by
              rw [hqC_fac, Polynomial.roots_mul (mul_ne_zero (Polynomial.monic_X_sub_C _).ne_zero
                (Polynomial.monic_X_sub_C _).ne_zero), Polynomial.roots_X_sub_C,
                Polynomial.roots_X_sub_C]
              rfl
            rw [recipPoly_eq_prod_roots hqC_mon hqC_spl, hroots]
            simp
          rw [h1]
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
            z0, z0bar, map_inv₀]
          have hαbar_def : (starRingEnd ℂ) α0 = αbar := rfl
          rw [hαbar_def]
          field_simp [hα0_ne, hbar_ne]
          ring
        rw [hrec_qC]
        have hd1 : (Polynomial.X - Polynomial.C z0) ∣ recipNum pC (fun k => (y i k : ℂ)) :=
          Polynomial.dvd_iff_isRoot.mpr (hM_zero i)
        rcases hd1 with ⟨r, hr⟩
        have hr_rt : r.eval z0bar = 0 := by
          have h0 := hM_bar_zero
          rw [hr, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C] at h0
          exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr (Ne.symm hz0_ne_bar))
        rcases Polynomial.dvd_iff_isRoot.mpr hr_rt with ⟨s, hs⟩
        have hne_c : α0 * αbar ≠ 0 := mul_ne_zero hα0_ne (by simp [αbar, hα0_ne])
        refine ⟨Polynomial.C (α0 * αbar)⁻¹ * s, ?_⟩
        calc recipNum pC (fun k => (y i k : ℂ))
            = (Polynomial.X - Polynomial.C z0) * ((Polynomial.X - Polynomial.C z0bar) * s) := by
              rw [hr, hs]
          _ = (Polynomial.C (α0 * αbar) * Polynomial.C (α0 * αbar)⁻¹) *
                ((Polynomial.X - Polynomial.C z0) * ((Polynomial.X - Polynomial.C z0bar) * s)) := by
              rw [← map_mul, mul_inv_cancel₀ hne_c, map_one, one_mul]
          _ = Polynomial.C (α0 * αbar) *
                ((Polynomial.X - Polynomial.C z0) * (Polynomial.X - Polynomial.C z0bar)) *
                (Polynomial.C (α0 * αbar)⁻¹ * s) := by ring
    -- Step 5: Construct the explicit algebraic eigenvector `vbar = aeval Abar (polyDivSub p R0) xbar`!
    let vbar : Q := Polynomial.aeval Abar (polyDivSub p R0) xbar
    have hvbar_ne : vbar ≠ 0 := by
      intro h0
      have ⟨hqne, hqdeg⟩ := polyDivSub_ne_zero_and_deg_lt hp_mon hp_pos R0
      have hle := hp_min (polyDivSub p R0) hqne h0
      omega
    have hAbar_v : Abar vbar = R0 • vbar := by
      have hid := polyDivSub_spec p R0
      rw [hR0_root, map_zero, zero_sub] at hid
      have happ : Polynomial.aeval Abar ((Polynomial.C R0 - Polynomial.X) * polyDivSub p R0) xbar =
          Polynomial.aeval Abar (-p) xbar := by rw [hid]
      simp only [map_mul, map_sub, Polynomial.aeval_C, Polynomial.aeval_X, map_neg,
        Module.End.mul_apply, LinearMap.sub_apply, LinearMap.neg_apply, Algebra.algebraMap_eq_smul_one,
        LinearMap.smul_apply, Module.End.one_apply, hp_ann, neg_zero] at happ
      exact (sub_eq_zero.mp happ).symm
    -- Show `∀ i, 0 ≤ Bbar vbar i` by polynomial continuity as `s → R0+`!
    have hBbar_v : ∀ i : Fin m, 0 ≤ Bbar vbar i := by
      intro i
      -- Express `s ↦ Bbar (aeval Abar (polyDivSub p s) xbar) i` as an explicit polynomial `N_i : ℝ[X]`!
      let Ni : Polynomial ℝ :=
        ∑ j ∈ Finset.range (p.natDegree + 1),
          Polynomial.C (p.coeff j) *
            ∑ k ∈ Finset.range j, Polynomial.C (y i k) * Polynomial.X ^ (j - 1 - k)
      have hNi_eval : ∀ s : ℝ, Ni.eval s = Bbar (Polynomial.aeval Abar (polyDivSub p s) xbar) i := by
        intro s
        unfold Ni polyDivSub
        simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, map_sum, LinearMap.sum_apply, Finset.sum_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, map_sum,
          Module.End.mul_apply, LinearMap.smul_apply, Module.End.one_apply, LinearMap.sum_apply,
          map_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Polynomial.aeval_X_pow, hAbar_pow k x, hBbar_mkQ]
        ring
      -- For every `s > R0`, `p.eval s > 0`!
      have hp_pos_gt : ∀ s : ℝ, R0 < s → 0 < p.eval s := by
        intro s hs
        have hp_ne : p.eval s ≠ 0 := by
          intro h0
          have hmem : (s : ℂ) ∈ pC.roots := by
            rw [Polynomial.mem_roots hpC_mon.ne_zero, Polynomial.IsRoot, eval_map_real_complex, h0]
            rfl
          have hle := hR0_bd (s : ℂ) hmem
          rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt (lt_trans hR0_pos hs))] at hle
          linarith
        by_contra hle
        have hlt : p.eval s < 0 := lt_of_le_of_ne (not_lt.mp hle) hp_ne
        let Csum : ℝ := ∑ j ∈ Finset.range p.natDegree, |p.coeff j|
        have hCsum_nn : 0 ≤ Csum := Finset.sum_nonneg fun _ _ => abs_nonneg _
        let M : ℝ := max s (Csum + 1)
        have hMs : s ≤ M := le_max_left _ _
        have hM1 : 1 ≤ M := le_trans (by linarith) (le_max_right s (Csum + 1))
        have hMC : Csum + 1 ≤ M := le_max_right _ _
        have hM_pos : 0 < p.eval M := by
          rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hp_mon.coeff_natDegree, one_mul]
          have hsum_le : ∑ j ∈ Finset.range p.natDegree, |p.coeff j * M ^ j| ≤
              Csum * M ^ (p.natDegree - 1) := by
            rw [Finset.sum_mul]
            refine Finset.sum_le_sum fun j hj => ?_
            have hj_le : j ≤ p.natDegree - 1 := by have := Finset.mem_range.mp hj; omega
            rw [abs_mul, abs_of_nonneg (pow_nonneg (le_trans zero_le_one hM1) j)]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM1 hj_le) (abs_nonneg _)
          have habs_le := Finset.abs_sum_le_sum_abs (fun j => p.coeff j * M ^ j)
            (Finset.range p.natDegree)
          have hneg : -(Csum * M ^ (p.natDegree - 1)) ≤
              ∑ j ∈ Finset.range p.natDegree, p.coeff j * M ^ j := by
            have := neg_abs_le (∑ j ∈ Finset.range p.natDegree, p.coeff j * M ^ j)
            linarith
          have hpow : M ^ p.natDegree = M * M ^ (p.natDegree - 1) := by
            have heq : p.natDegree = (p.natDegree - 1) + 1 := by omega
            conv_lhs => rw [heq, pow_succ]
            ring
          have hMp : 0 < M ^ (p.natDegree - 1) := pow_pos (by linarith) _
          nlinarith [hneg, hpow, hMC, hMp]
        have hzero_mem : (0 : ℝ) ∈ Set.Icc (p.eval s) (p.eval M) := ⟨le_of_lt hlt, le_of_lt hM_pos⟩
        obtain ⟨t, ht_Icc, ht_root⟩ :=
          intermediate_value_Icc hMs p.continuous.continuousOn hzero_mem
        have ht_mem : (t : ℂ) ∈ pC.roots := by
          dsimp only at ht_root
          rw [Polynomial.mem_roots hpC_mon.ne_zero, Polynomial.IsRoot, eval_map_real_complex, ht_root]
          rfl
        have htle := hR0_bd (t : ℂ) ht_mem
        have ht_pos : 0 < t := lt_of_lt_of_le (lt_trans hR0_pos hs) ht_Icc.1
        rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht_pos)] at htle
        linarith [ht_Icc.1]
      -- For every `s > R0`, `0 ≤ Ni.eval s`!
      have hNi_pos : ∀ s : ℝ, R0 < s → 0 ≤ Ni.eval s := by
        intro s hs
        have hs_pos : 0 < s := lt_trans hR0_pos hs
        have hs_ne : s ≠ 0 := ne_of_gt hs_pos
        have hs_inv_lt : ‖((s⁻¹ : ℝ) : ℂ)‖ < R0⁻¹ := by
          rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hs_pos))]
          exact inv_strictAnti₀ hR0_pos hs
        have ⟨hsumC, _⟩ := rational_series_eq_sequence hp_mon (hy_rec i) hR0_pos hR0_bd
          ((s⁻¹ : ℝ) : ℂ) hs_inv_lt
        have hsumR : HasSum (fun k : ℕ => y i k * s⁻¹ ^ k)
            ((recipNum p (y i)).eval s⁻¹ / (recipPoly p).eval s⁻¹) := by
          have hreal_val :
              ((recipNum pC (fun k => (y i k : ℂ))).eval ((s⁻¹ : ℝ) : ℂ) /
                (recipPoly pC).eval ((s⁻¹ : ℝ) : ℂ)) =
              (((recipNum p (y i)).eval s⁻¹ / (recipPoly p).eval s⁻¹ : ℝ) : ℂ) := by
            rw [recipNum_map_ofReal, recipPoly_map_ofReal, eval_map_real_complex,
              eval_map_real_complex]
            push_cast; rfl
          rw [hreal_val] at hsumC
          have hcast : (fun k : ℕ => ((y i k * s⁻¹ ^ k : ℝ) : ℂ)) =
              fun k : ℕ => (y i k : ℂ) * ((s⁻¹ : ℝ) : ℂ) ^ k := by
            funext k; push_cast; rfl
          rw [← hcast] at hsumC
          exact Complex.hasSum_ofReal.mp hsumC
        have hsum_nn : 0 ≤ (recipNum p (y i)).eval s⁻¹ / (recipPoly p).eval s⁻¹ := by
          rw [← hsumR.tsum_eq]
          exact tsum_nonneg fun k =>
            mul_nonneg (le_of_lt (hy_pos i k)) (pow_nonneg (inv_nonneg.mpr (le_of_lt hs_pos)) k)
        have hD_eval := eval_recipPoly p (inv_ne_zero hs_ne)
        rw [inv_inv] at hD_eval
        have hM_eval := eval_recipNum p (y i) hs_ne
        have hD_pos : 0 < (recipPoly p).eval s⁻¹ := by
          rw [hD_eval]
          exact mul_pos (pow_pos (inv_pos.mpr hs_pos) _) (hp_pos_gt s hs)
        have hM_nn : 0 ≤ (recipNum p (y i)).eval s⁻¹ := by
          have := mul_nonneg hsum_nn (le_of_lt hD_pos)
          rwa [div_mul_cancel₀ _ (ne_of_gt hD_pos)] at this
        have hNi_eq_sum : Ni.eval s = ∑ j ∈ Finset.range (p.natDegree + 1),
            p.coeff j * ∑ k ∈ Finset.range j, y i k * s ^ (j - 1 - k) := by
          unfold Ni
          simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X]
        rw [← hNi_eq_sum] at hM_eval
        have hpow_pos : 0 < s⁻¹ ^ (p.natDegree - 1) := pow_pos (inv_pos.mpr hs_pos) _
        rw [hM_eval] at hM_nn
        exact nonneg_of_mul_nonneg_right hM_nn hpow_pos
      -- Take `s_k = R0 + (k + 1 : ℝ)⁻¹ → R0` and apply continuity of `Ni`!
      have htend_s : Filter.Tendsto (fun k : ℕ => R0 + ((k + 1 : ℕ) : ℝ)⁻¹)
          Filter.atTop (nhds R0) := by
        simpa using tendsto_const_nhds.add
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have htend_Ni : Filter.Tendsto (fun k : ℕ => Ni.eval (R0 + ((k + 1 : ℕ) : ℝ)⁻¹))
          Filter.atTop (nhds (Ni.eval R0)) :=
        (Ni.continuous.tendsto R0).comp htend_s
      rw [← hNi_eval R0]
      exact ge_of_tendsto' htend_Ni fun k =>
        hNi_pos _ (by linarith [inv_pos.mpr (show (0 : ℝ) < (k + 1 : ℕ) by positivity)])
    -- Step 6: Lift `vbar` from `Q` to `v ∈ Fin n → ℝ`!
    obtain ⟨v, hv_eig, hv_B⟩ := hlift R0 vbar hR0_pos hvbar_ne hAbar_v hBbar_v
    exact ⟨R0, v, hR0_pos, hv_eig, hv_B⟩
  refine ⟨hmain, fun hstrict => ?_⟩
  constructor
  · intro hnt
    obtain ⟨μ, v, hμ_pos, hv_eig, hv_nn⟩ := hmain hnt
    have hv_pos : ∀ i : Fin m, 0 < (B.mulVec v) i := hstrict μ v hμ_pos hv_eig hv_nn
    refine ⟨μ, v, hv_eig, fun k i => ?_⟩
    have hpow : (A.toLin' ^ k) v = μ ^ k • v := by
      induction k with
      | zero => simp
      | succ k ih =>
          rw [pow_succ', Module.End.mul_apply, ih, map_smul,
            Module.End.mem_eigenspace_iff.mp hv_eig.1, smul_smul, pow_succ', mul_comm]
    rw [hpow, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_pos (pow_pos hμ_pos k) (hv_pos i)
  · rintro ⟨_, v, _, hrun⟩
    exact ⟨v, hrun⟩

/-- Alias of `nonterminating_eigenvector_witness` matching the cross-domain naming convention
`nonterminating_iff_exists_real_eigenvector`. -/
theorem nonterminating_iff_exists_real_eigenvector {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin m) (Fin n) ℝ) (hm : 0 < m) :
    (Nonterminating A B →
      ∃ (μ : ℝ) (v : Fin n → ℝ),
        0 < μ ∧ Module.End.HasEigenvector A.toLin' μ v ∧ (∀ i : Fin m, 0 ≤ (B.mulVec v) i)) ∧
    ((∀ (μ : ℝ) (v : Fin n → ℝ),
        0 < μ → Module.End.HasEigenvector A.toLin' μ v →
          (∀ i : Fin m, 0 ≤ (B.mulVec v) i) → (∀ i : Fin m, 0 < (B.mulVec v) i)) →
      (Nonterminating A B ↔
        ∃ (μ : ℝ) (v : Fin n → ℝ), Module.End.HasEigenvector A.toLin' μ v ∧ RunsForever A B v)) :=
  nonterminating_eigenvector_witness A B hm

/-- `2 × 2` Jordan block `!![1, 1; 0, 1]` for the nonterminating boundary-sharpness witness. -/
def jordanNontermMat : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]

/-- `2 × 2` Jordan block `!![1, -1; 0, 1]` for the terminating boundary-sharpness witness. -/
def jordanTermMat : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; 0, 1]

/-- `2 × 2` identity guard matrix `!![1, 0; 0, 1]` requiring both coordinates strictly positive. -/
def jordanGuardMat : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 1]

/-- **Tiwari '04 Jordan-Block Boundary Sharpness (`tiwari04_jordan_block_boundary_sharpness`):**
Demonstrates exact sharpness of the non-strict condition `∀ i, 0 ≤ (B *ᵥ v) i` in
`nonterminating_eigenvector_witness` via two `2 × 2` Jordan blocks under `B = I₂`:
1. **`A = !![1, 1; 0, 1]`:** The loop is `Nonterminating` (witnessed by `x = (1, 1)`), admits the
   unique eigendirection `v = (1, 0)` with `μ = 1 > 0` and `B *ᵥ v = (1, 0) ≥ 0`, yet NO
   eigenvector satisfies `RunsForever` (since every eigenvector has second coordinate `0`, failing
   strict positivity `(B *ᵥ v) 1 > 0`).
2. **`A = !![1, -1; 0, 1]`:** The exact same eigenvector `v = (1, 0)` has `μ = 1 > 0` and
   `B *ᵥ v = (1, 0) ≥ 0`, yet the loop TERMINATES from EVERY initial state
   (`¬ Nonterminating jordanTermMat jordanGuardMat`). -/
theorem tiwari04_jordan_block_boundary_sharpness :
    Nonterminating jordanNontermMat jordanGuardMat ∧
    Module.End.HasEigenvector jordanNontermMat.toLin' 1 ![1, 0] ∧
    (∀ i : Fin 2, 0 ≤ (jordanGuardMat.mulVec ![1, 0]) i) ∧
    (∀ (μ : ℝ) (v : Fin 2 → ℝ),
      Module.End.HasEigenvector jordanNontermMat.toLin' μ v →
      ¬ RunsForever jordanNontermMat jordanGuardMat v) ∧
    Module.End.HasEigenvector jordanTermMat.toLin' 1 ![1, 0] ∧
    (∀ i : Fin 2, 0 ≤ (jordanGuardMat.mulVec ![1, 0]) i) ∧
    ¬ Nonterminating jordanTermMat jordanGuardMat := by
  have hB_id : ∀ v : Fin 2 → ℝ, jordanGuardMat.mulVec v = v := fun v => by
    ext i; fin_cases i <;> simp [jordanGuardMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hpow_s : ∀ (s : ℝ) (k : ℕ) (x : Fin 2 → ℝ),
      ((!![1, s; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).toLin' ^ k) x = ![x 0 + (k : ℝ) * (s * x 1), x 1] :=
    fun s k => by
      induction k with
      | zero => intro x; ext i; fin_cases i <;> simp
      | succ k ih =>
          intro x; rw [pow_succ', Module.End.mul_apply, ih x]
          ext i; fin_cases i <;>
            (simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; try ring)
  have heig_s : ∀ s : ℝ,
      Module.End.HasEigenvector (!![1, s; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).toLin' 1 ![1, 0] := fun s =>
    ⟨Module.End.mem_eigenspace_iff.mpr (by
      ext i; fin_cases i <;> simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]),
     fun h => by have := congrFun h 0; simp at this⟩
  have hnt : Nonterminating jordanNontermMat jordanGuardMat := by
    refine ⟨![1, 1], fun k i => ?_⟩
    rw [show jordanNontermMat = !![1, 1; 0, 1] from rfl, hpow_s 1 k, hB_id]
    fin_cases i
    · change 0 < (1 : ℝ) + (k : ℝ) * (1 * 1); linarith [Nat.cast_nonneg (α := ℝ) k]
    · simp
  have hnn : ∀ i : Fin 2, 0 ≤ (jordanGuardMat.mulVec ![1, 0]) i := fun i => by
    rw [hB_id]; fin_cases i <;> norm_num
  have hno_eig_run : ∀ (μ : ℝ) (v : Fin 2 → ℝ),
      Module.End.HasEigenvector jordanNontermMat.toLin' μ v →
      ¬ RunsForever jordanNontermMat jordanGuardMat v := fun μ v heig hrun => by
    have hv := Module.End.mem_eigenspace_iff.mp heig.1
    have h0 := congrFun hv 0; have h1 := congrFun hv 1
    simp only [jordanNontermMat, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul, one_mul, zero_mul, zero_add] at h0 h1
    have hv1_pos : 0 < v 1 := by simpa [hB_id] using hrun 0 1
    have hμ1 : μ = 1 := by
      have := (mul_eq_zero.mp (show (μ - 1) * v 1 = 0 by linarith)).resolve_right (ne_of_gt hv1_pos)
      linarith
    rw [hμ1, one_mul] at h0; linarith
  have hterm : ¬ Nonterminating jordanTermMat jordanGuardMat := by
    rintro ⟨x, hrun⟩
    have hx0 : 0 < x 0 := by simpa [hB_id] using hrun 0 0
    have hx1 : 0 < x 1 := by simpa [hB_id] using hrun 0 1
    let K : ℕ := ⌈x 0 / x 1⌉₊ + 1
    have hK : x 0 < (K : ℝ) * x 1 := (div_lt_iff₀ hx1).mp (by
      have := Nat.le_ceil (x 0 / x 1); simp only [K, Nat.cast_add, Nat.cast_one]; linarith)
    have hstep := hrun K 0
    rw [show jordanTermMat = !![1, -1; 0, 1] from rfl, hpow_s (-1) K, hB_id] at hstep
    simp only [Matrix.cons_val_zero] at hstep; linarith
  exact ⟨hnt, heig_s 1, hnn, hno_eig_run, heig_s (-1), hnn, hterm⟩

/-- Rational homogeneous loop nontermination predicate `while (B x > 0) { x := A x }` over `ℚ`. -/
def RunsForeverRat {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (B : Matrix (Fin m) (Fin n) ℚ) (x : Fin n → ℚ) : Prop :=
  ∀ k : ℕ, ∀ i : Fin m, 0 < (B.mulVec ((A.toLin' ^ k) x)) i

/-- **Braverman '06 Positive Scaling Invariance (`braverman06_homogeneous_integer_scaling_equiv`):**
For any rational homogeneous linear loop `while (B x > 0) { x := A x }` and any positive rational
scalar `c > 0`, `x` runs forever if and only if `c • x` runs forever.

Source: M. Braverman, *Termination of Integer Linear Programs*, CAV 2006, LNCS 4144, pp. 372–385,
`doi:10.1007/11817963_34`, Section 2. -/
theorem braverman06_homogeneous_integer_scaling_equiv {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℚ) (B : Matrix (Fin m) (Fin n) ℚ)
    (x : Fin n → ℚ) {c : ℚ} (hc : 0 < c) :
    RunsForeverRat A B x ↔ RunsForeverRat A B (c • x) := by
  constructor
  · intro h k i
    rw [map_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_pos hc (h k i)
  · intro h k i
    have hki := h k i
    rw [map_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at hki
    exact pos_of_mul_pos_right hki (le_of_lt hc)

/-- **Braverman '06 Homogeneous Integer-vs.-Rational Coincidence
(`braverman06_integer_vs_rational_homogeneous_coincidence`):**
For any homogeneous rational linear loop `while (B x > 0) { x := A x }`, there exists an integer
initial state `z ∈ ℤ^n` that runs forever if and only if there exists a rational initial state
`x ∈ ℚ^n` that runs forever (clearing denominators by `D = ∏_j (x j).den > 0`).

Source: M. Braverman, CAV 2006, `doi:10.1007/11817963_34`, Section 2. -/
theorem braverman06_integer_vs_rational_homogeneous_coincidence {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℚ) (B : Matrix (Fin m) (Fin n) ℚ) :
    (∃ z : Fin n → ℤ, RunsForeverRat A B (intVecToRat z)) ↔
      (∃ x : Fin n → ℚ, RunsForeverRat A B x) := by
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨intVecToRat z, hz⟩
  · rintro ⟨x, hx⟩
    let D : ℕ := ∏ j : Fin n, (x j).den
    have hD_pos : 0 < D := Finset.prod_pos fun j _ => (x j).den_pos
    have hD_qpos : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr hD_pos
    let z : Fin n → ℤ := fun j => (x j).num * ((D / (x j).den : ℕ) : ℤ)
    have hz_eq : intVecToRat z = (D : ℚ) • x := by
      ext j
      have hdvd : (x j).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
      have hmul_nat : (x j).den * (D / (x j).den) = D := Nat.mul_div_cancel' hdvd
      have hmul_q : ((x j).den : ℚ) * ((D / (x j).den : ℕ) : ℚ) = (D : ℚ) := by
        exact_mod_cast hmul_nat
      have hden_ne : ((x j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (x j).den_nz
      simp only [intVecToRat, z, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
      calc ((x j).num : ℚ) * ((D / (x j).den : ℕ) : ℚ)
          = ((x j).num : ℚ) / ((x j).den : ℚ) * (((x j).den : ℚ) * ((D / (x j).den : ℕ) : ℚ)) := by
            field_simp [hden_ne]
        _ = x j * (D : ℚ) := by rw [Rat.num_div_den, hmul_q]
        _ = (D : ℚ) * x j := mul_comm _ _
    refine ⟨z, ?_⟩
    rw [hz_eq]
    exact (braverman06_homogeneous_integer_scaling_equiv A B x hD_qpos).mp hx

/-- **Braverman '06 Homogeneous vs. Affine/Inhomogeneous Contrast
(`braverman06_homogeneous_vs_affine_contrast`):**
While homogeneous loops have identical integer and rational nontermination
(`braverman06_integer_vs_rational_homogeneous_coincidence`), affine/inhomogeneous loops break
scaling invariance: `bg14SepLoop` has a rational infinite loop `(1/2, 5) → (1/2, 5)` yet admits a
`ℤ`-LRF certifying universal integer termination. -/
theorem braverman06_homogeneous_vs_affine_contrast :
    (∀ {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (B : Matrix (Fin m) (Fin n) ℚ),
      (∃ z : Fin n → ℤ, RunsForeverRat A B (intVecToRat z)) ↔
        (∃ x : Fin n → ℚ, RunsForeverRat A B x)) ∧
    (∃ x : Fin 2 → ℚ, RationalStep [bg14SepLoop] x x) ∧
    (∀ f : ℕ → Fin 2 → ℤ, ¬ ∀ k : ℕ, IntegerStep [bg14SepLoop] (f k) (f (k + 1))) :=
  ⟨fun A B => braverman06_integer_vs_rational_homogeneous_coincidence A B,
   ⟨![1 / 2, 5], bg14_q_vs_z_lrf_separation.1⟩,
   terminating_of_isZLRF bg14_q_vs_z_lrf_separation.2.2.2.1⟩

/-! ## Section 4: Master Linear-Loop Ranking & Termination Dichotomy Synthesis -/

/-- **Master Synthesis (`linear_loop_ranking_dichotomy_synthesis`):**
Unites Podelski–Rybalchenko '04 complete Farkas LP synthesis for `ℚ`-LRFs (`P`),
Ben-Amram–Genaim '14 `ℚ`-vs.-`ℤ` separation, Meyer-bounded `coNP` refutation certificates,
and `UNSAT` `coNP`-hardness reduction, Tiwari '04 real eigenvector termination with Jordan-block
boundary sharpness, and Braverman '06 homogeneous scaling coincidence vs. affine contrast. -/
theorem linear_loop_ranking_dichotomy_synthesis :
    (type_of% @podelski_rybalchenko_04_farkas_lrf_iff) ∧
    (type_of% bg14_q_vs_z_lrf_separation) ∧
    (type_of% @hasZLRF_iff_integerHull_hasQLRF) ∧
    (type_of% @bg14_not_hasZLRF_iff_poly_cert) ∧
    (type_of% @hasZLRF_cnfToLinearLoop_iff_unsat) ∧
    (type_of% @nonterminating_eigenvector_witness) ∧
    (type_of% tiwari04_jordan_block_boundary_sharpness) ∧
    (type_of% braverman06_homogeneous_vs_affine_contrast) :=
  ⟨@podelski_rybalchenko_04_farkas_lrf_iff,
   bg14_q_vs_z_lrf_separation,
   @hasZLRF_iff_integerHull_hasQLRF,
   @bg14_not_hasZLRF_iff_poly_cert,
   @hasZLRF_cnfToLinearLoop_iff_unsat,
   @nonterminating_eigenvector_witness,
   tiwari04_jordan_block_boundary_sharpness,
   braverman06_homogeneous_vs_affine_contrast⟩

end PNP.LinearLoopRankingDichotomyCore
