/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Hull
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.RationalPolyhedronBitSizeCore
import PNP.SATCertificate
import PNP.Vavasis09BoundedIntermediateSimplexCore
import PNP.Vavasis09ExactNMFAndP1Core

/-!
# Strong NP-Hardness of `INTERMEDIATE SIMPLEX` and `EXACT NMF` via 3-SAT (Vavasis 2009)

This module formalizes Section 3 (`Theorem 4`) and the end-to-end Cook–Levin strong NP-hardness
reduction of Stephen A. Vavasis, *On the complexity of nonnegative matrix factorization*
(*SIAM J. Optim.* **20**(3):1364–1377, 2009/2010, https://doi.org/10.1137/070709967 ,
https://arxiv.org/abs/0708.4149 ):

1. **Bounded `Theorem 4` Polytope and Point Set (`Section 1`):**
   - Formalizes `ThreeSATInstance` with the required guards `p ≥ 1` and three pairwise distinct
     variables per clause.
   - Augments Vavasis Eq. `(3)` with the `q` explicit polynomial upper-bound inequalities
     `v_j ≤ 5 * max(q, 1)`, making `P_Φ` a bounded rational polytope (`IsBoundedPolyhedron`) while
     preserving full augmented rank `3p + q + 1`, full homogeneous point rank `3p + q + 1`, and
     containment `S_Φ ⊆ P_Φ`.
2. **Full `3-SAT ↔ BoundedIntermediateSimplex ↔ ExactNMF` Equivalence (`Section 2`):**
   - Proves `vavasis_theorem4_forward` (via `vavasis_lemma1_unique` on every 3-vertex `x_i`-block
     and Vavasis Eqs. `(5)–(11)`) and `vavasis_theorem4_converse` (with explicit `μ = 5/8` and
     `λ_j = 5 * max(q, 1)`) over any linearly ordered field `K`, specializing immediately to both
     `ℚ` and `ℝ`, and chains with repaired Theorem 3 and Theorem 1 on the cleared integer matrix
     `16p · W₀ H₀`.
3. **Strong Polynomial Integer Matrix Builder (`Section 3`):**
   - Computes the exact `Nat` entries of `16p · W₀ H₀`, proves the polynomial entry bound
     `≤ 16 * p * (5 * max q 1 + 4)` (strong NP-hardness), and proves `Primrec`.
4. **Inline `Primrec` Polish/RPN Tseitin `satWord → 3-SAT` Compiler (`Section 4`):**
   - Compiles arbitrary binary `SATCertificate.Word` inputs directly from `SATCertificate.tokenize`
     into valid 3-SAT instances with three distinct variables per clause and `p ≥ 1`, proving exact
     equisatisfiability against `SATCertificate.satWord`, linear size bounds, and `Primrec`.
5. **Binary `exactNMFWord` Codec and Cook–Levin NP-Hardness (`Section 5`):**
   - Defines a self-delimiting binary codec for nonnegative integer-matrix `EXACT NMF` instances and
     proves `SATCertificate.PolyPrimrecReduces SATCertificate.satWord exactNMFWord` (over `ℝ`),
     `SATCertificate.PolyPrimrecReduces SATCertificate.satWord exactNMFWordRat` (over `ℚ`), and the
     resulting Cook–Levin NP-hardness corollaries for every `L` with `SATCertificate.InNP L`.
-/

set_option autoImplicit false

open scoped Matrix BigOperators

namespace PNP.Vavasis09ThreeSATToExactNMFTheorem

open PNP.Vavasis09ExactNMFAndP1Core
open PNP.Vavasis09BoundedIntermediateSimplexCore
open PNP.SATCertificate

/-! ## Section 1: 3-SAT Instances, Bounded `Theorem 4` Polytope `P_Φ`, and Point Set `S_Φ` -/

section Theorem4Construction

/-- A valid 3-SAT instance with `p ≥ 1` Boolean variables (`x₀, ..., x_{p-1}`) and `q` clauses,
each containing three literals (`(var, true)` = plain `x_i`, `(var, false)` = negated `x̃_i`) over
pairwise distinct variables. -/
structure ThreeSATInstance where
  -- Number of Boolean variables (`p ≥ 1`).
  p : ℕ
  -- Nonempty-variable guard (`p ≥ 1`) required by Vavasis Theorem 4 (`b` divides by `p` and
  -- `u₀ ≤ 1` witnesses full augmented rank `3p + q + 1`).
  hp : 1 ≤ p
  -- Number of 3-literal clauses (`q ≥ 0`).
  q : ℕ
  -- Clause literal table: `lits j a = (i, true)` for `x_i ∈ c_j`, `(i, false)` for `x̃_i ∈ c_j`.
  lits : Fin q → Fin 3 → Fin p × Bool
  -- No variable appears twice in the same clause.
  distinct : ∀ (j : Fin q) (a b : Fin 3), a ≠ b → (lits j a).1 ≠ (lits j b).1

/-- Satisfaction of a `ThreeSATInstance` by a truth assignment `σ : Fin Φ.p → Bool`. -/
def ThreeSATInstance.Satisfies (Φ : ThreeSATInstance) (σ : Fin Φ.p → Bool) : Prop :=
  ∀ j : Fin Φ.q, ∃ a : Fin 3, σ (Φ.lits j a).1 = (Φ.lits j a).2

/-- Satisfiability of a `ThreeSATInstance`. -/
def ThreeSATInstance.Satisfiable (Φ : ThreeSATInstance) : Prop :=
  ∃ σ : Fin Φ.p → Bool, Φ.Satisfies σ

/-- Ambient Euclidean dimension `3p + q` of the Theorem 4 polytope `P_Φ`. -/
def ThreeSATInstance.dim (Φ : ThreeSATInstance) : ℕ := 3 * Φ.p + Φ.q

/-- Number of linear inequalities `6p + 5q` defining the bounded Theorem 4 polytope `P_Φ`. -/
def ThreeSATInstance.nIneq (Φ : ThreeSATInstance) : ℕ := 6 * Φ.p + 5 * Φ.q

/-- Number of target points `2 + q + 4p` in Vavasis Eq. `(4)`. -/
def ThreeSATInstance.mPts (Φ : ThreeSATInstance) : ℕ := 2 + Φ.q + 4 * Φ.p

/-- Explicit polynomial upper bound `5 * max(q, 1)` on every clause coordinate `v_j`, making `P_Φ`
a bounded polytope and providing the explicit converse witness `λ_j = 5 * max(q, 1)`. -/
def ThreeSATInstance.vBound (Φ : ThreeSATInstance) : ℕ := 5 * max Φ.q 1

/-- Coordinate index of `s_i` inside `Fin (3p + q)`. -/
def ThreeSATInstance.sIdx (Φ : ThreeSATInstance) (i : Fin Φ.p) : Fin Φ.dim :=
  ⟨i.val, by unfold ThreeSATInstance.dim; omega⟩
/-- Coordinate index of `t_i` inside `Fin (3p + q)`. -/
def ThreeSATInstance.tIdx (Φ : ThreeSATInstance) (i : Fin Φ.p) : Fin Φ.dim :=
  ⟨Φ.p + i.val, by unfold ThreeSATInstance.dim; omega⟩
/-- Coordinate index of `u_i` inside `Fin (3p + q)`. -/
def ThreeSATInstance.uIdx (Φ : ThreeSATInstance) (i : Fin Φ.p) : Fin Φ.dim :=
  ⟨2 * Φ.p + i.val, by unfold ThreeSATInstance.dim; omega⟩
/-- Coordinate index of `v_j` inside `Fin (3p + q)`. -/
def ThreeSATInstance.vIdx (Φ : ThreeSATInstance) (j : Fin Φ.q) : Fin Φ.dim :=
  ⟨3 * Φ.p + j.val, by unfold ThreeSATInstance.dim; omega⟩
/-- Target point index `0` (origin). -/
def ThreeSATInstance.pt0 (Φ : ThreeSATInstance) : Fin Φ.mPts := ⟨0, by unfold ThreeSATInstance.mPts; omega⟩
/-- Target point index `1` (`b`). -/
def ThreeSATInstance.ptB (Φ : ThreeSATInstance) : Fin Φ.mPts := ⟨1, by unfold ThreeSATInstance.mPts; omega⟩
/-- Target point index of `h_j` (`j : Fin Φ.q`). -/
def ThreeSATInstance.ptH (Φ : ThreeSATInstance) (j : Fin Φ.q) : Fin Φ.mPts :=
  ⟨2 + j.val, by unfold ThreeSATInstance.mPts; omega⟩
/-- Target point index of `r_{1,i}` (`i : Fin Φ.p`). -/
def ThreeSATInstance.ptR1 (Φ : ThreeSATInstance) (i : Fin Φ.p) : Fin Φ.mPts :=
  ⟨2 + Φ.q + i.val, by unfold ThreeSATInstance.mPts; omega⟩
/-- Target point index of `r_{2,i}` (`i : Fin Φ.p`). -/
def ThreeSATInstance.ptR2 (Φ : ThreeSATInstance) (i : Fin Φ.p) : Fin Φ.mPts :=
  ⟨2 + Φ.q + Φ.p + i.val, by unfold ThreeSATInstance.mPts; omega⟩
/-- Target point index of `r_{3,i}` (`i : Fin Φ.p`). -/
def ThreeSATInstance.ptR3 (Φ : ThreeSATInstance) (i : Fin Φ.p) : Fin Φ.mPts :=
  ⟨2 + Φ.q + 2 * Φ.p + i.val, by unfold ThreeSATInstance.mPts; omega⟩
/-- Target point index of `r_{4,i}` (`i : Fin Φ.p`). -/
def ThreeSATInstance.ptR4 (Φ : ThreeSATInstance) (i : Fin Φ.p) : Fin Φ.mPts :=
  ⟨2 + Φ.q + 3 * Φ.p + i.val, by unfold ThreeSATInstance.mPts; omega⟩
/-- Inequality row index for `s_i ≥ 0`. -/
def ThreeSATInstance.ineqS0 (Φ : ThreeSATInstance) (i : Fin Φ.p) : Fin Φ.nIneq :=
  ⟨i.val, by unfold ThreeSATInstance.nIneq; omega⟩
/-- Inequality row index for `u_i - s_i ≥ 0`. -/
def ThreeSATInstance.ineqSU (Φ : ThreeSATInstance) (i : Fin Φ.p) : Fin Φ.nIneq :=
  ⟨Φ.p + i.val, by unfold ThreeSATInstance.nIneq; omega⟩
/-- Inequality row index for `t_i ≥ 0`. -/
def ThreeSATInstance.ineqT0 (Φ : ThreeSATInstance) (i : Fin Φ.p) : Fin Φ.nIneq :=
  ⟨2 * Φ.p + i.val, by unfold ThreeSATInstance.nIneq; omega⟩
/-- Inequality row index for `u_i - t_i ≥ 0`. -/
def ThreeSATInstance.ineqTU (Φ : ThreeSATInstance) (i : Fin Φ.p) : Fin Φ.nIneq :=
  ⟨3 * Φ.p + i.val, by unfold ThreeSATInstance.nIneq; omega⟩
/-- Inequality row index for `u_i ≥ 0`. -/
def ThreeSATInstance.ineqU0 (Φ : ThreeSATInstance) (i : Fin Φ.p) : Fin Φ.nIneq :=
  ⟨4 * Φ.p + i.val, by unfold ThreeSATInstance.nIneq; omega⟩
/-- Inequality row index for `-u_i ≥ -1`. -/
def ThreeSATInstance.ineqU1 (Φ : ThreeSATInstance) (i : Fin Φ.p) : Fin Φ.nIneq :=
  ⟨5 * Φ.p + i.val, by unfold ThreeSATInstance.nIneq; omega⟩
/-- Inequality row index for `v_j ≥ 0`. -/
def ThreeSATInstance.ineqV0 (Φ : ThreeSATInstance) (j : Fin Φ.q) : Fin Φ.nIneq :=
  ⟨6 * Φ.p + j.val, by unfold ThreeSATInstance.nIneq; omega⟩
/-- Inequality row index for `-v_j ≥ -vBound`. -/
def ThreeSATInstance.ineqVM (Φ : ThreeSATInstance) (j : Fin Φ.q) : Fin Φ.nIneq :=
  ⟨6 * Φ.p + Φ.q + j.val, by unfold ThreeSATInstance.nIneq; omega⟩
/-- Inequality row index for the `a`-th literal constraint of clause `j`. -/
def ThreeSATInstance.ineqCl (Φ : ThreeSATInstance) (j : Fin Φ.q) (a : Fin 3) : Fin Φ.nIneq :=
  ⟨6 * Φ.p + 2 * Φ.q + 3 * j.val + a.val, by unfold ThreeSATInstance.nIneq; omega⟩

private theorem fin_dim_cases (Φ : ThreeSATInstance) (col : Fin Φ.dim) :
    (∃ i, col = Φ.sIdx i) ∨ (∃ i, col = Φ.tIdx i) ∨
      (∃ i, col = Φ.uIdx i) ∨ (∃ j, col = Φ.vIdx j) := by
  have hlt : col.val < 3 * Φ.p + Φ.q := col.isLt
  by_cases h1 : col.val < Φ.p
  · exact Or.inl ⟨⟨col.val, h1⟩, Fin.ext rfl⟩
  by_cases h2 : col.val < 2 * Φ.p
  · exact Or.inr (Or.inl ⟨⟨col.val - Φ.p, by omega⟩, Fin.ext (by simp [ThreeSATInstance.tIdx]; omega)⟩)
  by_cases h3 : col.val < 3 * Φ.p
  · exact Or.inr (Or.inr (Or.inl ⟨⟨col.val - 2 * Φ.p, by omega⟩, Fin.ext (by simp [ThreeSATInstance.uIdx]; omega)⟩))
  exact Or.inr (Or.inr (Or.inr ⟨⟨col.val - 3 * Φ.p, by omega⟩, Fin.ext (by simp [ThreeSATInstance.vIdx]; omega)⟩))

private theorem fin_ineq_cases (Φ : ThreeSATInstance) (r : Fin Φ.nIneq) :
    (∃ i, r = Φ.ineqS0 i) ∨ (∃ i, r = Φ.ineqSU i) ∨ (∃ i, r = Φ.ineqT0 i) ∨
    (∃ i, r = Φ.ineqTU i) ∨ (∃ i, r = Φ.ineqU0 i) ∨ (∃ i, r = Φ.ineqU1 i) ∨
    (∃ j, r = Φ.ineqV0 j) ∨ (∃ j, r = Φ.ineqVM j) ∨ (∃ j a, r = Φ.ineqCl j a) := by
  have hlt : r.val < 6 * Φ.p + 5 * Φ.q := r.isLt
  by_cases h1 : r.val < Φ.p; · exact Or.inl ⟨⟨r.val, h1⟩, Fin.ext rfl⟩
  by_cases h2 : r.val < 2 * Φ.p
  · exact Or.inr (Or.inl ⟨⟨r.val - Φ.p, by omega⟩, Fin.ext (by simp [ThreeSATInstance.ineqSU]; omega)⟩)
  by_cases h3 : r.val < 3 * Φ.p
  · exact Or.inr (Or.inr (Or.inl ⟨⟨r.val - 2 * Φ.p, by omega⟩, Fin.ext (by simp [ThreeSATInstance.ineqT0]; omega)⟩))
  by_cases h4 : r.val < 4 * Φ.p
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨r.val - 3 * Φ.p, by omega⟩,
      Fin.ext (by simp [ThreeSATInstance.ineqTU]; omega)⟩)))
  by_cases h5 : r.val < 5 * Φ.p
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨r.val - 4 * Φ.p, by omega⟩,
      Fin.ext (by simp [ThreeSATInstance.ineqU0]; omega)⟩))))
  by_cases h6 : r.val < 6 * Φ.p
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨r.val - 5 * Φ.p, by omega⟩,
      Fin.ext (by simp [ThreeSATInstance.ineqU1]; omega)⟩)))))
  by_cases h7 : r.val < 6 * Φ.p + Φ.q
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨⟨r.val - 6 * Φ.p, by omega⟩, Fin.ext (by simp [ThreeSATInstance.ineqV0]; omega)⟩))))))
  by_cases h8 : r.val < 6 * Φ.p + 2 * Φ.q
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨⟨r.val - (6 * Φ.p + Φ.q), by omega⟩, Fin.ext (by simp [ThreeSATInstance.ineqVM]; omega)⟩)))))))
  let rem := r.val - (6 * Φ.p + 2 * Φ.q)
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    ⟨⟨rem / 3, by omega⟩, ⟨rem % 3, Nat.mod_lt _ (by decide)⟩,
      Fin.ext (by simp [ThreeSATInstance.ineqCl, rem]; omega)⟩)))))))

private theorem fin_mPts_cases (Φ : ThreeSATInstance) (r : Fin Φ.mPts) :
    r = Φ.pt0 ∨ r = Φ.ptB ∨ (∃ j, r = Φ.ptH j) ∨ (∃ i, r = Φ.ptR1 i) ∨
      (∃ i, r = Φ.ptR2 i) ∨ (∃ i, r = Φ.ptR3 i) ∨ (∃ i, r = Φ.ptR4 i) := by
  have hlt : r.val < 2 + Φ.q + 4 * Φ.p := r.isLt
  by_cases h0 : r.val = 0; · exact Or.inl (Fin.ext h0)
  by_cases h1 : r.val = 1; · exact Or.inr (Or.inl (Fin.ext h1))
  by_cases hH : r.val < 2 + Φ.q
  · exact Or.inr (Or.inr (Or.inl ⟨⟨r.val - 2, by omega⟩, Fin.ext (by simp [ThreeSATInstance.ptH]; omega)⟩))
  by_cases hR1 : r.val < 2 + Φ.q + Φ.p
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨r.val - (2 + Φ.q), by omega⟩,
      Fin.ext (by simp [ThreeSATInstance.ptR1]; omega)⟩)))
  by_cases hR2 : r.val < 2 + Φ.q + 2 * Φ.p
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨r.val - (2 + Φ.q + Φ.p), by omega⟩,
      Fin.ext (by simp [ThreeSATInstance.ptR2]; omega)⟩))))
  by_cases hR3 : r.val < 2 + Φ.q + 3 * Φ.p
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨r.val - (2 + Φ.q + 2 * Φ.p), by omega⟩,
      Fin.ext (by simp [ThreeSATInstance.ptR3]; omega)⟩)))))
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨r.val - (2 + Φ.q + 3 * Φ.p), by omega⟩,
    Fin.ext (by simp [ThreeSATInstance.ptR4]; omega)⟩)))))

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

-- Clause row entry helper for `thm4A`, avoiding nested `let` blocks inside `dite`.
private def thm4ClauseEntry (Φ : ThreeSATInstance) (K : Type*) [Field K]
    (j : Fin Φ.q) (a : Fin 3) (col : Fin Φ.dim) : K :=
  let clLit := Φ.lits j a
  let i := clLit.1.val
  if clLit.2 then
    if col.val = 3 * Φ.p + j.val then 1
    else if col.val = i then 2
    else if col.val = Φ.p + i then -2
    else if col.val = 2 * Φ.p + i then 1
    else 0
  else
    if col.val = 3 * Φ.p + j.val then 1
    else if col.val = i then -1
    else if col.val = Φ.p + i then 2
    else 0

/-- Constraint matrix `A_Φ ∈ K^{(6p+5q) × (3p+q)}` for the bounded Theorem 4 polytope `P_Φ`. -/
def thm4A (Φ : ThreeSATInstance) (K : Type*) [Field K] :
    Matrix (Fin Φ.nIneq) (Fin Φ.dim) K := fun row col =>
  if row.val < Φ.p then
    if col.val = row.val then 1 else 0
  else if row.val < 2 * Φ.p then
    if col.val = 2 * Φ.p + (row.val - Φ.p) then 1
    else if col.val = row.val - Φ.p then -1 else 0
  else if row.val < 3 * Φ.p then
    if col.val = Φ.p + (row.val - 2 * Φ.p) then 1 else 0
  else if row.val < 4 * Φ.p then
    if col.val = 2 * Φ.p + (row.val - 3 * Φ.p) then 1
    else if col.val = Φ.p + (row.val - 3 * Φ.p) then -1 else 0
  else if row.val < 5 * Φ.p then
    if col.val = 2 * Φ.p + (row.val - 4 * Φ.p) then 1 else 0
  else if row.val < 6 * Φ.p then
    if col.val = 2 * Φ.p + (row.val - 5 * Φ.p) then -1 else 0
  else if row.val < 6 * Φ.p + Φ.q then
    if col.val = 3 * Φ.p + (row.val - 6 * Φ.p) then 1 else 0
  else if row.val < 6 * Φ.p + 2 * Φ.q then
    if col.val = 3 * Φ.p + (row.val - (6 * Φ.p + Φ.q)) then -1 else 0
  else
    let rem := row.val - (6 * Φ.p + 2 * Φ.q)
    if hj : rem / 3 < Φ.q then
      thm4ClauseEntry Φ K ⟨rem / 3, hj⟩ ⟨rem % 3, Nat.mod_lt _ (by decide)⟩ col
    else 0

/-- Right-hand side vector `b_Φ ∈ K^{6p+5q}` for the bounded Theorem 4 polytope `P_Φ`: `-1` on
`u_i ≤ 1`, `-vBound` on `v_j ≤ 5 * max(q, 1)`, and `0` on all other rows. -/
def thm4b (Φ : ThreeSATInstance) (K : Type*) [Field K] : Fin Φ.nIneq → K := fun row =>
  if 5 * Φ.p ≤ row.val ∧ row.val < 6 * Φ.p then -1
  else if 6 * Φ.p + Φ.q ≤ row.val ∧ row.val < 6 * Φ.p + 2 * Φ.q then -(Φ.vBound : K)
  else 0

/-- Target point family `S_Φ : Fin (2 + q + 4p) → K^{3p+q}` of Vavasis Eq. `(4)`. -/
def thm4S (Φ : ThreeSATInstance) (K : Type*) [Field K] : Fin Φ.mPts → Fin Φ.dim → K :=
  fun r col =>
    if r.val = 0 then 0
    else if r.val = 1 then
      if col.val < Φ.p then (1 : K) / (4 * (Φ.p : K))
      else if col.val < 2 * Φ.p then (1 : K) / (4 * (Φ.p : K))
      else if col.val < 3 * Φ.p then (1 : K) / (2 * (Φ.p : K))
      else (5 : K) / (16 * (Φ.p : K))
    else if r.val < 2 + Φ.q then
      if col.val = 3 * Φ.p + (r.val - 2) then 1 else 0
    else if r.val < 2 + Φ.q + Φ.p then
      let i := r.val - (2 + Φ.q)
      if col.val = Φ.p + i then 1 / 4
      else if col.val = 2 * Φ.p + i then 1 / 2
      else if 3 * Φ.p ≤ col.val then 1 else 0
    else if r.val < 2 + Φ.q + 2 * Φ.p then
      let i := r.val - (2 + Φ.q + Φ.p)
      if col.val = i then 1 / 2
      else if col.val = Φ.p + i then 1 / 4
      else if col.val = 2 * Φ.p + i then 1 / 2
      else if 3 * Φ.p ≤ col.val then 1 else 0
    else if r.val < 2 + Φ.q + 3 * Φ.p then
      let i := r.val - (2 + Φ.q + 2 * Φ.p)
      if col.val = i then 1 / 4
      else if col.val = Φ.p + i then 1 / 8
      else if col.val = 2 * Φ.p + i then 1 / 2
      else if 3 * Φ.p ≤ col.val then 1 else 0
    else
      let i := r.val - (2 + Φ.q + 3 * Φ.p)
      if col.val = i then 1 / 4
      else if col.val = Φ.p + i then 3 / 8
      else if col.val = 2 * Φ.p + i then 1 / 2
      else if 3 * Φ.p ≤ col.val then 1 else 0

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem thm4b_eval (Φ : ThreeSATInstance) :
    (∀ i, thm4b Φ K (Φ.ineqS0 i) = 0) ∧ (∀ i, thm4b Φ K (Φ.ineqSU i) = 0) ∧
    (∀ i, thm4b Φ K (Φ.ineqT0 i) = 0) ∧ (∀ i, thm4b Φ K (Φ.ineqTU i) = 0) ∧
    (∀ i, thm4b Φ K (Φ.ineqU0 i) = 0) ∧ (∀ i, thm4b Φ K (Φ.ineqU1 i) = -1) ∧
    (∀ j, thm4b Φ K (Φ.ineqV0 j) = 0) ∧ (∀ j, thm4b Φ K (Φ.ineqVM j) = -(Φ.vBound : K)) ∧
    (∀ j a, thm4b Φ K (Φ.ineqCl j a) = 0) := by
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_,
    fun i => ?_, fun j => ?_, fun j => ?_, fun j a => ?_⟩
  · have := i.isLt; dsimp only [thm4b, ThreeSATInstance.ineqS0]; split_ifs <;> first | rfl | omega
  · have := i.isLt; dsimp only [thm4b, ThreeSATInstance.ineqSU]; split_ifs <;> first | rfl | omega
  · have := i.isLt; dsimp only [thm4b, ThreeSATInstance.ineqT0]; split_ifs <;> first | rfl | omega
  · have := i.isLt; dsimp only [thm4b, ThreeSATInstance.ineqTU]; split_ifs <;> first | rfl | omega
  · have := i.isLt; dsimp only [thm4b, ThreeSATInstance.ineqU0]; split_ifs <;> first | rfl | omega
  · have := i.isLt; dsimp only [thm4b, ThreeSATInstance.ineqU1]; split_ifs <;> first | rfl | omega
  · have := j.isLt; dsimp only [thm4b, ThreeSATInstance.ineqV0]; split_ifs <;> first | rfl | omega
  · have := j.isLt; dsimp only [thm4b, ThreeSATInstance.ineqVM]; split_ifs <;> first | rfl | omega
  · have := j.isLt; have := a.isLt
    dsimp only [thm4b, ThreeSATInstance.ineqCl]; split_ifs <;> first | rfl | omega

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem dot_single_val {N : ℕ} (c₀ : Fin N) (v : K) (row x : Fin N → K)
    (hrow : ∀ c : Fin N, row c = if c.val = c₀.val then v else 0) :
    row ⬝ᵥ x = v * x c₀ := by
  rw [dotProduct, Finset.sum_eq_single c₀]
  · simp [hrow c₀]
  · intro c _ hc
    have hne : c.val ≠ c₀.val := fun h => hc (Fin.ext h)
    simp [hrow c, hne]
  · intro h; exact False.elim (h (Finset.mem_univ _))

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem dot_pair_val {N : ℕ} (c₁ c₂ : Fin N) (hne : c₁.val ≠ c₂.val)
    (v₁ v₂ : K) (row x : Fin N → K)
    (hrow : ∀ c : Fin N, row c = if c.val = c₁.val then v₁ else if c.val = c₂.val then v₂ else 0) :
    row ⬝ᵥ x = v₁ * x c₁ + v₂ * x c₂ := by
  have hneF : c₁ ≠ c₂ := fun h => hne (congrArg Fin.val h)
  rw [dotProduct, ← Finset.sum_subset (Finset.subset_univ ({c₁, c₂} : Finset (Fin N)))]
  · rw [Finset.sum_pair hneF, hrow c₁, hrow c₂]
    simp [hne.symm]
  · intro c _ hc
    have h1 : c.val ≠ c₁.val := fun h => hc (by simp [Fin.ext h])
    have h2 : c.val ≠ c₂.val := fun h => hc (by simp [Fin.ext h])
    simp [hrow c, h1, h2]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Evaluation of `(thm4A Φ K *ᵥ x)` on all nine inequality families of `P_Φ`. -/
theorem thm4A_mulVec_eval (Φ : ThreeSATInstance) (x : Fin Φ.dim → K) :
    (∀ i : Fin Φ.p, (thm4A Φ K *ᵥ x) (Φ.ineqS0 i) = x (Φ.sIdx i)) ∧
    (∀ i : Fin Φ.p, (thm4A Φ K *ᵥ x) (Φ.ineqSU i) = x (Φ.uIdx i) - x (Φ.sIdx i)) ∧
    (∀ i : Fin Φ.p, (thm4A Φ K *ᵥ x) (Φ.ineqT0 i) = x (Φ.tIdx i)) ∧
    (∀ i : Fin Φ.p, (thm4A Φ K *ᵥ x) (Φ.ineqTU i) = x (Φ.uIdx i) - x (Φ.tIdx i)) ∧
    (∀ i : Fin Φ.p, (thm4A Φ K *ᵥ x) (Φ.ineqU0 i) = x (Φ.uIdx i)) ∧
    (∀ i : Fin Φ.p, (thm4A Φ K *ᵥ x) (Φ.ineqU1 i) = -x (Φ.uIdx i)) ∧
    (∀ j : Fin Φ.q, (thm4A Φ K *ᵥ x) (Φ.ineqV0 j) = x (Φ.vIdx j)) ∧
    (∀ j : Fin Φ.q, (thm4A Φ K *ᵥ x) (Φ.ineqVM j) = -x (Φ.vIdx j)) ∧
    (∀ (j : Fin Φ.q) (a : Fin 3),
      (thm4A Φ K *ᵥ x) (Φ.ineqCl j a) =
        if (Φ.lits j a).2 then
          x (Φ.vIdx j) + 2 * x (Φ.sIdx (Φ.lits j a).1) - 2 * x (Φ.tIdx (Φ.lits j a).1) +
            x (Φ.uIdx (Φ.lits j a).1)
        else
          x (Φ.vIdx j) - x (Φ.sIdx (Φ.lits j a).1) + 2 * x (Φ.tIdx (Φ.lits j a).1)) := by
  have hp := Φ.hp
  have nl (a b : ℕ) (h : b ≤ a) : ¬ a < b := Nat.not_lt.mpr h
  have nl3 (a : ℕ) (h : 3 * Φ.p ≤ a) : ¬ a < Φ.p ∧ ¬ a < 2 * Φ.p ∧ ¬ a < 3 * Φ.p :=
    ⟨by omega, by omega, by omega⟩
  have nl6 (a : ℕ) (h : 6 * Φ.p ≤ a) :
      ¬ a < Φ.p ∧ ¬ a < 2 * Φ.p ∧ ¬ a < 3 * Φ.p ∧ ¬ a < 4 * Φ.p ∧ ¬ a < 5 * Φ.p ∧ ¬ a < 6 * Φ.p :=
    ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; rw [Matrix.mulVec, dot_single_val (Φ.sIdx i) 1 _ x]; · ring
    · intro c; dsimp only [thm4A, ThreeSATInstance.ineqS0, ThreeSATInstance.sIdx]
      simp only [i.isLt, ↓reduceIte]; rfl
  · intro i
    rw [Matrix.mulVec, dot_pair_val (Φ.uIdx i) (Φ.sIdx i)
      (by dsimp [ThreeSATInstance.uIdx, ThreeSATInstance.sIdx]; omega) 1 (-1) _ x]; · ring
    · intro c; have := i.isLt
      dsimp only [thm4A, ThreeSATInstance.ineqSU, ThreeSATInstance.uIdx, ThreeSATInstance.sIdx]
      simp only [nl (Φ.p + i.val) Φ.p (by omega), show Φ.p + i.val < 2 * Φ.p by omega,
        show Φ.p + i.val - Φ.p = i.val by omega, ↓reduceIte]; rfl
  · intro i; rw [Matrix.mulVec, dot_single_val (Φ.tIdx i) 1 _ x]; · ring
    · intro c; have := i.isLt; dsimp only [thm4A, ThreeSATInstance.ineqT0, ThreeSATInstance.tIdx]
      simp only [nl (2 * Φ.p + i.val) Φ.p (by omega), nl (2 * Φ.p + i.val) (2 * Φ.p) (by omega),
        show 2 * Φ.p + i.val < 3 * Φ.p by omega, show 2 * Φ.p + i.val - 2 * Φ.p = i.val by omega, ↓reduceIte]; rfl
  · intro i
    rw [Matrix.mulVec, dot_pair_val (Φ.uIdx i) (Φ.tIdx i)
      (by dsimp [ThreeSATInstance.uIdx, ThreeSATInstance.tIdx]; omega) 1 (-1) _ x]; · ring
    · intro c; have := i.isLt
      dsimp only [thm4A, ThreeSATInstance.ineqTU, ThreeSATInstance.uIdx, ThreeSATInstance.tIdx]
      simp only [nl3 (3 * Φ.p + i.val) (by omega), show 3 * Φ.p + i.val < 4 * Φ.p by omega,
        show 3 * Φ.p + i.val - 3 * Φ.p = i.val by omega, ↓reduceIte]; rfl
  · intro i; rw [Matrix.mulVec, dot_single_val (Φ.uIdx i) 1 _ x]; · ring
    · intro c; have := i.isLt; dsimp only [thm4A, ThreeSATInstance.ineqU0, ThreeSATInstance.uIdx]
      simp only [nl3 (4 * Φ.p + i.val) (by omega), nl (4 * Φ.p + i.val) (4 * Φ.p) (by omega),
        show 4 * Φ.p + i.val < 5 * Φ.p by omega, show 4 * Φ.p + i.val - 4 * Φ.p = i.val by omega, ↓reduceIte]; rfl
  · intro i; rw [Matrix.mulVec, dot_single_val (Φ.uIdx i) (-1) _ x]; · ring
    · intro c; have := i.isLt; dsimp only [thm4A, ThreeSATInstance.ineqU1, ThreeSATInstance.uIdx]
      simp only [nl3 (5 * Φ.p + i.val) (by omega), nl (5 * Φ.p + i.val) (4 * Φ.p) (by omega),
        nl (5 * Φ.p + i.val) (5 * Φ.p) (by omega), show 5 * Φ.p + i.val < 6 * Φ.p by omega,
        show 5 * Φ.p + i.val - 5 * Φ.p = i.val by omega, ↓reduceIte]; rfl
  · intro j; rw [Matrix.mulVec, dot_single_val (Φ.vIdx j) 1 _ x]; · ring
    · intro c; have := j.isLt; dsimp only [thm4A, ThreeSATInstance.ineqV0, ThreeSATInstance.vIdx]
      simp only [nl6 (6 * Φ.p + j.val) (by omega), show 6 * Φ.p + j.val < 6 * Φ.p + Φ.q by omega,
        show 6 * Φ.p + j.val - 6 * Φ.p = j.val by omega, ↓reduceIte]; rfl
  · intro j; rw [Matrix.mulVec, dot_single_val (Φ.vIdx j) (-1) _ x]; · ring
    · intro c; have := j.isLt; dsimp only [thm4A, ThreeSATInstance.ineqVM, ThreeSATInstance.vIdx]
      simp only [nl6 (6 * Φ.p + Φ.q + j.val) (by omega),
        nl (6 * Φ.p + Φ.q + j.val) (6 * Φ.p + Φ.q) (by omega),
        show 6 * Φ.p + Φ.q + j.val < 6 * Φ.p + 2 * Φ.q by omega,
        show 6 * Φ.p + Φ.q + j.val - (6 * Φ.p + Φ.q) = j.val by omega, ↓reduceIte]; rfl
  · intro j a
    let i := (Φ.lits j a).1
    have hilt := i.isLt; have hjlt := j.isLt; have halt := a.isLt
    have hrem : 6 * Φ.p + 2 * Φ.q + 3 * j.val + a.val - (6 * Φ.p + 2 * Φ.q) = 3 * j.val + a.val := by omega
    have hdiv : (3 * j.val + a.val) / 3 = j.val := by omega
    have hmod : (3 * j.val + a.val) % 3 = a.val := by omega
    have hrow_eq : ∀ col : Fin Φ.dim, thm4A Φ K (Φ.ineqCl j a) col = thm4ClauseEntry Φ K j a col := fun col => by
      dsimp only [thm4A, ThreeSATInstance.ineqCl]
      simp only [nl6 (6 * Φ.p + 2 * Φ.q + 3 * j.val + a.val) (by omega),
        nl (6 * Φ.p + 2 * Φ.q + 3 * j.val + a.val) (6 * Φ.p + Φ.q) (by omega),
        nl (6 * Φ.p + 2 * Φ.q + 3 * j.val + a.val) (6 * Φ.p + 2 * Φ.q) (by omega),
        hrem, hdiv, hmod, hjlt, ↓reduceIte, ↓reduceDIte, Fin.eta]
    have neF : ∀ a b : Fin Φ.dim, a.val ≠ b.val → a ≠ b := fun _ _ h heq => h (congrArg Fin.val heq)
    have hne_vs := neF (Φ.vIdx j) (Φ.sIdx i) (by dsimp [ThreeSATInstance.vIdx, ThreeSATInstance.sIdx]; omega)
    have hne_vt := neF (Φ.vIdx j) (Φ.tIdx i) (by dsimp [ThreeSATInstance.vIdx, ThreeSATInstance.tIdx]; omega)
    have hne_vu := neF (Φ.vIdx j) (Φ.uIdx i) (by dsimp [ThreeSATInstance.vIdx, ThreeSATInstance.uIdx]; omega)
    have hne_st := neF (Φ.sIdx i) (Φ.tIdx i) (by dsimp [ThreeSATInstance.sIdx, ThreeSATInstance.tIdx]; omega)
    have hne_su := neF (Φ.sIdx i) (Φ.uIdx i) (by dsimp [ThreeSATInstance.sIdx, ThreeSATInstance.uIdx]; omega)
    have hne_tu := neF (Φ.tIdx i) (Φ.uIdx i) (by dsimp [ThreeSATInstance.tIdx, ThreeSATInstance.uIdx]; omega)
    let S4 : Finset (Fin Φ.dim) := {Φ.vIdx j, Φ.sIdx i, Φ.tIdx i, Φ.uIdx i}
    rw [Matrix.mulVec, dotProduct, ← Finset.sum_subset (Finset.subset_univ S4)]
    · rw [Finset.sum_insert (by simp [hne_vs, hne_vt, hne_vu]), Finset.sum_insert (by simp [hne_st, hne_su]),
        Finset.sum_insert (by simp [hne_tu]), Finset.sum_singleton]
      simp only [hrow_eq, thm4ClauseEntry, ThreeSATInstance.vIdx, ThreeSATInstance.sIdx,
        ThreeSATInstance.tIdx, ThreeSATInstance.uIdx, i]
      have h1 : (Φ.lits j a).1.val ≠ 3 * Φ.p + j.val := by omega
      have h2 : Φ.p + (Φ.lits j a).1.val ≠ 3 * Φ.p + j.val := by omega
      have h3 : Φ.p + (Φ.lits j a).1.val ≠ (Φ.lits j a).1.val := by omega
      have h4 : 2 * Φ.p + (Φ.lits j a).1.val ≠ 3 * Φ.p + j.val := by omega
      have h5 : 2 * Φ.p + (Φ.lits j a).1.val ≠ (Φ.lits j a).1.val := by omega
      have h6 : 2 * Φ.p + (Φ.lits j a).1.val ≠ Φ.p + (Φ.lits j a).1.val := by omega
      cases (Φ.lits j a).2
      · simp only [Bool.false_eq_true, ↓reduceIte, h1, h2, h3, h4, h5, h6]; ring
      · simp only [↓reduceIte, h1, h2, h3, h4, h5, h6]; ring
    · intro c _ hc
      have hcv : c.val ≠ 3 * Φ.p + j.val := fun h => hc (by simp [S4, ThreeSATInstance.vIdx, Fin.ext_iff, h])
      have hcs : c.val ≠ i.val := fun h => hc (by simp [S4, ThreeSATInstance.sIdx, Fin.ext_iff, h])
      have hct : c.val ≠ Φ.p + i.val := fun h => hc (by simp [S4, ThreeSATInstance.tIdx, Fin.ext_iff, h])
      have hcu : c.val ≠ 2 * Φ.p + i.val := fun h => hc (by simp [S4, ThreeSATInstance.uIdx, Fin.ext_iff, h])
      rw [hrow_eq, thm4ClauseEntry]; cases (Φ.lits j a).2 <;> simp [hcv, hcs, hct, hcu, i]

/-- Characterization of `x ∈ polyhedron (thm4A Φ K) (thm4b Φ K)` as Vavasis Eq. `(3)` augmented
with the explicit polynomial upper bounds `v_j ≤ 5 * max(q, 1)`. -/
theorem mem_thm4Polyhedron_iff (Φ : ThreeSATInstance) (x : Fin Φ.dim → K) :
    x ∈ polyhedron (thm4A Φ K) (thm4b Φ K) ↔
      (∀ i : Fin Φ.p, 0 ≤ x (Φ.sIdx i) ∧ x (Φ.sIdx i) ≤ x (Φ.uIdx i)) ∧
      (∀ i : Fin Φ.p, 0 ≤ x (Φ.tIdx i) ∧ x (Φ.tIdx i) ≤ x (Φ.uIdx i)) ∧
      (∀ i : Fin Φ.p, 0 ≤ x (Φ.uIdx i) ∧ x (Φ.uIdx i) ≤ 1) ∧
      (∀ j : Fin Φ.q, 0 ≤ x (Φ.vIdx j) ∧ x (Φ.vIdx j) ≤ (Φ.vBound : K)) ∧
      (∀ (j : Fin Φ.q) (a : Fin 3),
        if (Φ.lits j a).2 then
          2 * x (Φ.tIdx (Φ.lits j a).1) - 2 * x (Φ.sIdx (Φ.lits j a).1) -
            x (Φ.uIdx (Φ.lits j a).1) ≤ x (Φ.vIdx j)
        else
          x (Φ.sIdx (Φ.lits j a).1) - 2 * x (Φ.tIdx (Φ.lits j a).1) ≤ x (Φ.vIdx j)) := by
  rcases thm4A_mulVec_eval (K := K) Φ x with ⟨hS0, hSU, hT0, hTU, hU0, hU1, hV0, hVM, hCl⟩
  rcases thm4b_eval (K := K) Φ with ⟨bS0, bSU, bT0, bTU, bU0, bU1, bV0, bVM, bCl⟩
  constructor
  · intro hx
    refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun j => ?_, fun j a => ?_⟩
    · have h1 := hx (Φ.ineqS0 i); have h2 := hx (Φ.ineqSU i)
      rw [hS0, bS0] at h1; rw [hSU, bSU] at h2; exact ⟨h1, by linarith⟩
    · have h1 := hx (Φ.ineqT0 i); have h2 := hx (Φ.ineqTU i)
      rw [hT0, bT0] at h1; rw [hTU, bTU] at h2; exact ⟨h1, by linarith⟩
    · have h1 := hx (Φ.ineqU0 i); have h2 := hx (Φ.ineqU1 i)
      rw [hU0, bU0] at h1; rw [hU1, bU1] at h2; exact ⟨h1, by linarith⟩
    · have h1 := hx (Φ.ineqV0 j); have h2 := hx (Φ.ineqVM j)
      rw [hV0, bV0] at h1; rw [hVM, bVM] at h2; exact ⟨h1, by linarith⟩
    · have h1 := hx (Φ.ineqCl j a); rw [hCl, bCl] at h1
      cases hb : (Φ.lits j a).2 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at h1 ⊢ <;> linarith
  · rintro ⟨hs, ht, hu, hv, hcl⟩ r
    rcases fin_ineq_cases Φ r with
      ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
      ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, a, rfl⟩
    · rw [hS0, bS0]; exact (hs i).1
    · rw [hSU, bSU]; linarith [(hs i).2]
    · rw [hT0, bT0]; exact (ht i).1
    · rw [hTU, bTU]; linarith [(ht i).2]
    · rw [hU0, bU0]; exact (hu i).1
    · rw [hU1, bU1]; linarith [(hu i).2]
    · rw [hV0, bV0]; exact (hv j).1
    · rw [hVM, bVM]; linarith [(hv j).2]
    · rw [hCl, bCl]; have hja := hcl j a
      cases hb : (Φ.lits j a).2 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hja ⊢ <;> linarith

/-- The bounded Theorem 4 polytope `P_Φ` has trivial recession cone (`IsBoundedPolyhedron`). -/
theorem thm4A_isBounded (Φ : ThreeSATInstance) : IsBoundedPolyhedron (thm4A Φ K) := by
  intro r hr
  rcases thm4A_mulVec_eval (K := K) Φ r with ⟨hS0, hSU, hT0, hTU, hU0, hU1, hV0, hVM, _⟩
  ext col
  rcases fin_dim_cases Φ col with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩
  · have := hr (Φ.ineqS0 i); have := hr (Φ.ineqSU i)
    have := hr (Φ.ineqU0 i); have := hr (Φ.ineqU1 i)
    rw [hS0] at *; rw [hSU] at *; rw [hU0] at *; rw [hU1] at *; change r (Φ.sIdx i) = 0; linarith
  · have := hr (Φ.ineqT0 i); have := hr (Φ.ineqTU i)
    have := hr (Φ.ineqU0 i); have := hr (Φ.ineqU1 i)
    rw [hT0] at *; rw [hTU] at *; rw [hU0] at *; rw [hU1] at *; change r (Φ.tIdx i) = 0; linarith
  · have := hr (Φ.ineqU0 i); have := hr (Φ.ineqU1 i)
    rw [hU0] at *; rw [hU1] at *; change r (Φ.uIdx i) = 0; linarith
  · have := hr (Φ.ineqV0 j); have := hr (Φ.ineqVM j)
    rw [hV0] at *; rw [hVM] at *; change r (Φ.vIdx j) = 0; linarith

omit [LinearOrder K] [IsStrictOrderedRing K] in
-- Full column rank criterion via trivial kernel of `mulVec`.
private theorem rank_eq_of_mulVec_eq_zero {m k : ℕ} (M : Matrix (Fin m) (Fin k) K)
    (hinj : ∀ x : Fin k → K, M *ᵥ x = 0 → x = 0) : M.rank = k := by
  have hker : LinearMap.ker M.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro x hx; exact hinj x hx
  have hfr := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [hker, finrank_bot, add_zero] at hfr
  simpa [Matrix.rank] using hfr

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The augmented matrix `[A_Φ, b_Φ]` has full column rank `3p + q + 1`. -/
theorem thm4_augMatrix_rank (Φ : ThreeSATInstance) :
    (augMatrix (thm4A Φ K) (thm4b Φ K)).rank = Φ.dim + 1 := by
  refine rank_eq_of_mulVec_eq_zero _ fun x hx => ?_
  let xh : Fin Φ.dim → K := fun c => x c.castSucc
  let xl : K := x (Fin.last Φ.dim)
  have hrow : ∀ r : Fin Φ.nIneq, (thm4A Φ K *ᵥ xh) r + thm4b Φ K r * xl = 0 := by
    intro r
    have h0 := congrFun hx r
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc] at h0
    have hsum : ∑ c : Fin Φ.dim, augMatrix (thm4A Φ K) (thm4b Φ K) r c.castSucc * x c.castSucc =
        (thm4A Φ K *ᵥ xh) r := by
      rw [Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun c _ => by simp [augMatrix, xh]
    rw [hsum] at h0
    simpa [augMatrix, xl] using h0
  rcases thm4A_mulVec_eval (K := K) Φ xh with ⟨hS0, _, hT0, _, hU0, hU1, hV0, _, _⟩
  rcases thm4b_eval (K := K) Φ with ⟨bS0, _, bT0, _, bU0, bU1, bV0, _, _⟩
  have hs0 : ∀ i, xh (Φ.sIdx i) = 0 := fun i => by
    have := hrow (Φ.ineqS0 i); rw [hS0, bS0, zero_mul, add_zero] at this; exact this
  have ht0 : ∀ i, xh (Φ.tIdx i) = 0 := fun i => by
    have := hrow (Φ.ineqT0 i); rw [hT0, bT0, zero_mul, add_zero] at this; exact this
  have hu0 : ∀ i, xh (Φ.uIdx i) = 0 := fun i => by
    have := hrow (Φ.ineqU0 i); rw [hU0, bU0, zero_mul, add_zero] at this; exact this
  have hv0 : ∀ j, xh (Φ.vIdx j) = 0 := fun j => by
    have := hrow (Φ.ineqV0 j); rw [hV0, bV0, zero_mul, add_zero] at this; exact this
  have hxl : xl = 0 := by
    have := hrow (Φ.ineqU1 ⟨0, Φ.hp⟩)
    rw [hU1, bU1, hu0] at this; linear_combination -this
  ext c
  refine Fin.lastCases hxl (fun d => ?_) c
  change xh d = 0
  rcases fin_dim_cases Φ d with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩
  · exact hs0 i
  · exact ht0 i
  · exact hu0 i
  · exact hv0 j

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Coordinate evaluation of `thm4S Φ K` on all seven point families of Vavasis Eq. `(4)`. -/
theorem thm4S_eval (Φ : ThreeSATInstance) :
    (∀ col, thm4S Φ K Φ.pt0 col = 0) ∧
    (∀ i, thm4S Φ K Φ.ptB (Φ.sIdx i) = 1 / (4 * (Φ.p : K))) ∧
    (∀ i, thm4S Φ K Φ.ptB (Φ.tIdx i) = 1 / (4 * (Φ.p : K))) ∧
    (∀ i, thm4S Φ K Φ.ptB (Φ.uIdx i) = 1 / (2 * (Φ.p : K))) ∧
    (∀ j, thm4S Φ K Φ.ptB (Φ.vIdx j) = 5 / (16 * (Φ.p : K))) ∧
    (∀ (j : Fin Φ.q) (col : Fin Φ.dim),
      thm4S Φ K (Φ.ptH j) col = if col = Φ.vIdx j then 1 else 0) ∧
    (∀ (i : Fin Φ.p) (col : Fin Φ.dim),
      thm4S Φ K (Φ.ptR1 i) col =
        if col = Φ.tIdx i then 1 / 4 else if col = Φ.uIdx i then 1 / 2
        else if 3 * Φ.p ≤ col.val then 1 else 0) ∧
    (∀ (i : Fin Φ.p) (col : Fin Φ.dim),
      thm4S Φ K (Φ.ptR2 i) col =
        if col = Φ.sIdx i then 1 / 2 else if col = Φ.tIdx i then 1 / 4
        else if col = Φ.uIdx i then 1 / 2 else if 3 * Φ.p ≤ col.val then 1 else 0) ∧
    (∀ (i : Fin Φ.p) (col : Fin Φ.dim),
      thm4S Φ K (Φ.ptR3 i) col =
        if col = Φ.sIdx i then 1 / 4 else if col = Φ.tIdx i then 1 / 8
        else if col = Φ.uIdx i then 1 / 2 else if 3 * Φ.p ≤ col.val then 1 else 0) ∧
    (∀ (i : Fin Φ.p) (col : Fin Φ.dim),
      thm4S Φ K (Φ.ptR4 i) col =
        if col = Φ.sIdx i then 1 / 4 else if col = Φ.tIdx i then 3 / 8
        else if col = Φ.uIdx i then 1 / 2 else if 3 * Φ.p ≤ col.val then 1 else 0) := by
  have nl (a b : ℕ) (h : b ≤ a) : ¬ a < b := Nat.not_lt.mpr h
  have nlR (a : ℕ) (h : 2 + Φ.q + 2 * Φ.p ≤ a) :
      a ≠ 0 ∧ a ≠ 1 ∧ ¬ a < 2 + Φ.q ∧ ¬ a < 2 + Φ.q + Φ.p ∧ ¬ a < 2 + Φ.q + 2 * Φ.p :=
    ⟨by omega, by omega, by omega, by omega, by omega⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro col; simp [thm4S, ThreeSATInstance.pt0]
  · intro i; simp [thm4S, ThreeSATInstance.ptB, ThreeSATInstance.sIdx, i.isLt]
  · intro i; have := i.isLt; dsimp only [thm4S, ThreeSATInstance.ptB, ThreeSATInstance.tIdx]
    simp only [Nat.one_ne_zero, nl (Φ.p + i.val) Φ.p (by omega), show Φ.p + i.val < 2 * Φ.p by omega, ↓reduceIte]
  · intro i; have := i.isLt; dsimp only [thm4S, ThreeSATInstance.ptB, ThreeSATInstance.uIdx]
    simp only [Nat.one_ne_zero, nl (2 * Φ.p + i.val) Φ.p (by omega), nl (2 * Φ.p + i.val) (2 * Φ.p) (by omega),
      show 2 * Φ.p + i.val < 3 * Φ.p by omega, ↓reduceIte]
  · intro j; dsimp only [thm4S, ThreeSATInstance.ptB, ThreeSATInstance.vIdx]
    simp only [Nat.one_ne_zero, nl (3 * Φ.p + j.val) Φ.p (by omega), nl (3 * Φ.p + j.val) (2 * Φ.p) (by omega),
      nl (3 * Φ.p + j.val) (3 * Φ.p) (by omega), ↓reduceIte]
  · intro j col; have := j.isLt; simp only [Fin.ext_iff]
    dsimp only [thm4S, ThreeSATInstance.ptH, ThreeSATInstance.vIdx]
    simp only [show 2 + j.val ≠ 0 by omega, show 2 + j.val ≠ 1 by omega,
      show 2 + j.val < 2 + Φ.q by omega, show 2 + j.val - 2 = j.val by omega, ↓reduceIte]; rfl
  · intro i col; have := i.isLt; simp only [Fin.ext_iff]
    dsimp only [thm4S, ThreeSATInstance.ptR1, ThreeSATInstance.tIdx, ThreeSATInstance.uIdx]
    simp only [show 2 + Φ.q + i.val ≠ 0 by omega, show 2 + Φ.q + i.val ≠ 1 by omega,
      nl (2 + Φ.q + i.val) (2 + Φ.q) (by omega), show 2 + Φ.q + i.val < 2 + Φ.q + Φ.p by omega,
      show 2 + Φ.q + i.val - (2 + Φ.q) = i.val by omega, ↓reduceIte]; rfl
  · intro i col; have := i.isLt; simp only [Fin.ext_iff]
    dsimp only [thm4S, ThreeSATInstance.ptR2, ThreeSATInstance.sIdx, ThreeSATInstance.tIdx, ThreeSATInstance.uIdx]
    simp only [show 2 + Φ.q + Φ.p + i.val ≠ 0 by omega, show 2 + Φ.q + Φ.p + i.val ≠ 1 by omega,
      nl (2 + Φ.q + Φ.p + i.val) (2 + Φ.q) (by omega), nl (2 + Φ.q + Φ.p + i.val) (2 + Φ.q + Φ.p) (by omega),
      show 2 + Φ.q + Φ.p + i.val < 2 + Φ.q + 2 * Φ.p by omega,
      show 2 + Φ.q + Φ.p + i.val - (2 + Φ.q + Φ.p) = i.val by omega, ↓reduceIte]; rfl
  · intro i col; have := i.isLt; simp only [Fin.ext_iff]
    dsimp only [thm4S, ThreeSATInstance.ptR3, ThreeSATInstance.sIdx, ThreeSATInstance.tIdx, ThreeSATInstance.uIdx]
    simp only [nlR (2 + Φ.q + 2 * Φ.p + i.val) (by omega),
      show 2 + Φ.q + 2 * Φ.p + i.val < 2 + Φ.q + 3 * Φ.p by omega,
      show 2 + Φ.q + 2 * Φ.p + i.val - (2 + Φ.q + 2 * Φ.p) = i.val by omega, ↓reduceIte]; rfl
  · intro i col; have := i.isLt; simp only [Fin.ext_iff]
    dsimp only [thm4S, ThreeSATInstance.ptR4, ThreeSATInstance.sIdx, ThreeSATInstance.tIdx, ThreeSATInstance.uIdx]
    simp only [nlR (2 + Φ.q + 3 * Φ.p + i.val) (by omega),
      nl (2 + Φ.q + 3 * Φ.p + i.val) (2 + Φ.q + 3 * Φ.p) (by omega),
      show 2 + Φ.q + 3 * Φ.p + i.val - (2 + Φ.q + 3 * Φ.p) = i.val by omega, ↓reduceIte]; rfl

-- Coordinate block evaluation for `ptR1..ptR4` (eliminates repeated `Fin.ext_iff` arithmetic).
omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem thm4S_rblock_coords (Φ : ThreeSATInstance) (i0 : Fin Φ.p) :
    ((∀ i, thm4S Φ K (Φ.ptR1 i0) (Φ.sIdx i) = 0) ∧
     (∀ i, thm4S Φ K (Φ.ptR1 i0) (Φ.tIdx i) = if i = i0 then 1 / 4 else 0) ∧
     (∀ i, thm4S Φ K (Φ.ptR1 i0) (Φ.uIdx i) = if i = i0 then 1 / 2 else 0) ∧
     (∀ j, thm4S Φ K (Φ.ptR1 i0) (Φ.vIdx j) = 1)) ∧
    ((∀ i, thm4S Φ K (Φ.ptR2 i0) (Φ.sIdx i) = if i = i0 then 1 / 2 else 0) ∧
     (∀ i, thm4S Φ K (Φ.ptR2 i0) (Φ.tIdx i) = if i = i0 then 1 / 4 else 0) ∧
     (∀ i, thm4S Φ K (Φ.ptR2 i0) (Φ.uIdx i) = if i = i0 then 1 / 2 else 0) ∧
     (∀ j, thm4S Φ K (Φ.ptR2 i0) (Φ.vIdx j) = 1)) ∧
    ((∀ i, thm4S Φ K (Φ.ptR3 i0) (Φ.sIdx i) = if i = i0 then 1 / 4 else 0) ∧
     (∀ i, thm4S Φ K (Φ.ptR3 i0) (Φ.tIdx i) = if i = i0 then 1 / 8 else 0) ∧
     (∀ i, thm4S Φ K (Φ.ptR3 i0) (Φ.uIdx i) = if i = i0 then 1 / 2 else 0) ∧
     (∀ j, thm4S Φ K (Φ.ptR3 i0) (Φ.vIdx j) = 1)) ∧
    ((∀ i, thm4S Φ K (Φ.ptR4 i0) (Φ.sIdx i) = if i = i0 then 1 / 4 else 0) ∧
     (∀ i, thm4S Φ K (Φ.ptR4 i0) (Φ.tIdx i) = if i = i0 then 3 / 8 else 0) ∧
     (∀ i, thm4S Φ K (Φ.ptR4 i0) (Φ.uIdx i) = if i = i0 then 1 / 2 else 0) ∧
     (∀ j, thm4S Φ K (Φ.ptR4 i0) (Φ.vIdx j) = 1)) := by
  rcases thm4S_eval (K := K) Φ with ⟨_, _, _, _, _, _, hR1, hR2, hR3, hR4⟩
  have hlt0 := i0.isLt
  have hneF : ∀ a b : Fin Φ.dim, a.val ≠ b.val → a ≠ b := fun _ _ h heq => h (congrArg Fin.val heq)
  have h1 (i : Fin Φ.p) : Φ.sIdx i ≠ Φ.tIdx i0 ∧ Φ.sIdx i ≠ Φ.uIdx i0 ∧ ¬ (3 * Φ.p ≤ (Φ.sIdx i).val) :=
    have := i.isLt
    ⟨hneF _ _ (by dsimp [ThreeSATInstance.sIdx, ThreeSATInstance.tIdx]; omega),
     hneF _ _ (by dsimp [ThreeSATInstance.sIdx, ThreeSATInstance.uIdx]; omega),
     by dsimp [ThreeSATInstance.sIdx]; omega⟩
  have h2 (i : Fin Φ.p) : Φ.tIdx i ≠ Φ.sIdx i0 ∧ Φ.tIdx i ≠ Φ.uIdx i0 ∧ ¬ (3 * Φ.p ≤ (Φ.tIdx i).val) :=
    have := i.isLt
    ⟨hneF _ _ (by dsimp [ThreeSATInstance.tIdx, ThreeSATInstance.sIdx]; omega),
     hneF _ _ (by dsimp [ThreeSATInstance.tIdx, ThreeSATInstance.uIdx]; omega),
     by dsimp [ThreeSATInstance.tIdx]; omega⟩
  have h3 (i : Fin Φ.p) : Φ.uIdx i ≠ Φ.sIdx i0 ∧ Φ.uIdx i ≠ Φ.tIdx i0 ∧ ¬ (3 * Φ.p ≤ (Φ.uIdx i).val) :=
    have := i.isLt
    ⟨hneF _ _ (by dsimp [ThreeSATInstance.uIdx, ThreeSATInstance.sIdx]; omega),
     hneF _ _ (by dsimp [ThreeSATInstance.uIdx, ThreeSATInstance.tIdx]; omega),
     by dsimp [ThreeSATInstance.uIdx]; omega⟩
  have h4 (j : Fin Φ.q) : Φ.vIdx j ≠ Φ.sIdx i0 ∧ Φ.vIdx j ≠ Φ.tIdx i0 ∧ Φ.vIdx j ≠ Φ.uIdx i0 ∧
      3 * Φ.p ≤ (Φ.vIdx j).val :=
    ⟨hneF _ _ (by dsimp [ThreeSATInstance.vIdx, ThreeSATInstance.sIdx]; omega),
     hneF _ _ (by dsimp [ThreeSATInstance.vIdx, ThreeSATInstance.tIdx]; omega),
     hneF _ _ (by dsimp [ThreeSATInstance.vIdx, ThreeSATInstance.uIdx]; omega), by dsimp [ThreeSATInstance.vIdx]; omega⟩
  have hs_iff (i : Fin Φ.p) : (Φ.sIdx i = Φ.sIdx i0) ↔ i = i0 := by simp [Fin.ext_iff, ThreeSATInstance.sIdx]
  have ht_iff (i : Fin Φ.p) : (Φ.tIdx i = Φ.tIdx i0) ↔ i = i0 := by simp [Fin.ext_iff, ThreeSATInstance.tIdx]
  have hu_iff (i : Fin Φ.p) : (Φ.uIdx i = Φ.uIdx i0) ↔ i = i0 := by simp [Fin.ext_iff, ThreeSATInstance.uIdx]
  exact ⟨⟨fun i => by rw [hR1]; simp [(h1 i).1, (h1 i).2.1, (h1 i).2.2],
          fun i => by rw [hR1]; simp [ht_iff i, (h2 i).2.1, (h2 i).2.2],
          fun i => by rw [hR1]; simp [(h3 i).2.1, hu_iff i, (h3 i).2.2],
          fun j => by rw [hR1]; simp [(h4 j).2.1, (h4 j).2.2.1, (h4 j).2.2.2]⟩,
         ⟨fun i => by rw [hR2]; simp [hs_iff i, (h1 i).1, (h1 i).2.1, (h1 i).2.2],
          fun i => by rw [hR2]; simp [(h2 i).1, ht_iff i, (h2 i).2.1, (h2 i).2.2],
          fun i => by rw [hR2]; simp [(h3 i).1, (h3 i).2.1, hu_iff i, (h3 i).2.2],
          fun j => by rw [hR2]; simp [(h4 j).1, (h4 j).2.1, (h4 j).2.2.1, (h4 j).2.2.2]⟩,
         ⟨fun i => by rw [hR3]; simp [hs_iff i, (h1 i).1, (h1 i).2.1, (h1 i).2.2],
          fun i => by rw [hR3]; simp [(h2 i).1, ht_iff i, (h2 i).2.1, (h2 i).2.2],
          fun i => by rw [hR3]; simp [(h3 i).1, (h3 i).2.1, hu_iff i, (h3 i).2.2],
          fun j => by rw [hR3]; simp [(h4 j).1, (h4 j).2.1, (h4 j).2.2.1, (h4 j).2.2.2]⟩,
         ⟨fun i => by rw [hR4]; simp [hs_iff i, (h1 i).1, (h1 i).2.1, (h1 i).2.2],
          fun i => by rw [hR4]; simp [(h2 i).1, ht_iff i, (h2 i).2.1, (h2 i).2.2],
          fun i => by rw [hR4]; simp [(h3 i).1, (h3 i).2.1, hu_iff i, (h3 i).2.2],
          fun j => by rw [hR4]; simp [(h4 j).1, (h4 j).2.1, (h4 j).2.2.1, (h4 j).2.2.2]⟩⟩

/-- Every point of `S_Φ` lies in the bounded Theorem 4 polytope `P_Φ`. -/
theorem thm4S_mem_polyhedron (Φ : ThreeSATInstance) (r : Fin Φ.mPts) :
    thm4S Φ K r ∈ polyhedron (thm4A Φ K) (thm4b Φ K) := by
  rcases thm4S_eval (K := K) Φ with ⟨h0, hBs, hBt, hBu, hBv, hH, _, _, _, _⟩
  have hp_pos : (0 : K) < (Φ.p : K) := Nat.cast_pos.mpr Φ.hp
  have hp_ge1 : (1 : K) ≤ (Φ.p : K) := by exact_mod_cast Φ.hp
  have hM_ge5 : (5 : K) ≤ (Φ.vBound : K) := by
    have : 5 ≤ Φ.vBound := by unfold ThreeSATInstance.vBound; omega
    exact_mod_cast this
  have check_rblock (rPt : Fin Φ.mPts) (sVal tVal uVal : K) (i0 : Fin Φ.p)
      (hs_eq : ∀ i, thm4S Φ K rPt (Φ.sIdx i) = if i = i0 then sVal else 0)
      (ht_eq : ∀ i, thm4S Φ K rPt (Φ.tIdx i) = if i = i0 then tVal else 0)
      (hu_eq : ∀ i, thm4S Φ K rPt (Φ.uIdx i) = if i = i0 then uVal else 0)
      (hv_eq : ∀ j, thm4S Φ K rPt (Φ.vIdx j) = 1)
      (hbds : 0 ≤ sVal ∧ sVal ≤ uVal ∧ 0 ≤ tVal ∧ tVal ≤ uVal ∧ 0 ≤ uVal ∧ uVal ≤ 1 ∧
        sVal - 2 * tVal ≤ 1 ∧ 2 * tVal - 2 * sVal - uVal ≤ 1) :
      thm4S Φ K rPt ∈ polyhedron (thm4A Φ K) (thm4b Φ K) := by
    rw [mem_thm4Polyhedron_iff]; rcases hbds with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨fun i => by rw [hs_eq, hu_eq]; split_ifs <;> exact ⟨by linarith, by linarith⟩,
      fun i => by rw [ht_eq, hu_eq]; split_ifs <;> exact ⟨by linarith, by linarith⟩,
      fun i => by rw [hu_eq]; split_ifs <;> exact ⟨by linarith, by linarith⟩,
      fun j => by rw [hv_eq]; exact ⟨by norm_num, by linarith⟩, fun j a => ?_⟩
    cases (Φ.lits j a).2
    · simp only [Bool.false_eq_true, ↓reduceIte, hs_eq, ht_eq, hv_eq]; split_ifs <;> linarith
    · simp only [↓reduceIte, hs_eq, ht_eq, hu_eq, hv_eq]; split_ifs <;> linarith
  rcases fin_mPts_cases Φ r with
    rfl | rfl | ⟨j0, rfl⟩ | ⟨i0, rfl⟩ | ⟨i0, rfl⟩ | ⟨i0, rfl⟩ | ⟨i0, rfl⟩
  · rw [mem_thm4Polyhedron_iff]
    exact ⟨fun _ => by simp [h0], fun _ => by simp [h0], fun _ => by simp [h0],
      fun _ => by simp [h0], fun j a => by cases (Φ.lits j a).2 <;> simp [h0]⟩
  · rw [mem_thm4Polyhedron_iff]
    have h2p : (0 : K) < 2 * (Φ.p : K) := by linarith
    have h16p : (0 : K) < 16 * (Φ.p : K) := by linarith
    refine ⟨fun i => ⟨by rw [hBs]; positivity, by rw [hBs, hBu]; exact one_div_le_one_div_of_le h2p (by linarith)⟩,
      fun i => ⟨by rw [hBt]; positivity, by rw [hBt, hBu]; exact one_div_le_one_div_of_le h2p (by linarith)⟩,
      fun i => ⟨by rw [hBu]; positivity, by rw [hBu, div_le_one h2p]; linarith⟩,
      fun j => ⟨by rw [hBv]; positivity, by rw [hBv, div_le_iff₀ h16p]; nlinarith⟩, fun j a => ?_⟩
    have : (0 : K) ≤ 1 / (4 * (Φ.p : K)) := by positivity
    have : (0 : K) ≤ 1 / (2 * (Φ.p : K)) := by positivity
    have : (0 : K) ≤ 5 / (16 * (Φ.p : K)) := by positivity
    cases (Φ.lits j a).2
    · simp only [Bool.false_eq_true, ↓reduceIte, hBs, hBt, hBv]; linarith
    · simp only [↓reduceIte, hBs, hBt, hBu, hBv]; linarith
  · rw [mem_thm4Polyhedron_iff]
    have hlt0 (c : Fin Φ.dim) (hc : c.val < 3 * Φ.p) : thm4S Φ K (Φ.ptH j0) c = 0 := by
      have hne : c ≠ Φ.vIdx j0 := fun h => by
        have := congrArg Fin.val h; dsimp [ThreeSATInstance.vIdx] at this; omega
      simp only [hH, hne, ↓reduceIte]
    have hs0 (i : Fin Φ.p) := hlt0 (Φ.sIdx i) (by have := i.isLt; dsimp [ThreeSATInstance.sIdx]; omega)
    have ht0 (i : Fin Φ.p) := hlt0 (Φ.tIdx i) (by have := i.isLt; dsimp [ThreeSATInstance.tIdx]; omega)
    have hu0 (i : Fin Φ.p) := hlt0 (Φ.uIdx i) (by have := i.isLt; dsimp [ThreeSATInstance.uIdx]; omega)
    refine ⟨fun _ => by simp [hs0, hu0], fun _ => by simp [ht0, hu0], fun _ => by simp [hu0],
      fun j => by rw [hH]; split_ifs <;> exact ⟨by linarith, by linarith⟩, fun j a => ?_⟩
    cases (Φ.lits j a).2
    · simp only [Bool.false_eq_true, ↓reduceIte, hs0, ht0, hH]; split_ifs <;> norm_num
    · simp only [↓reduceIte, hs0, ht0, hu0, hH]; split_ifs <;> norm_num
  · rcases (thm4S_rblock_coords (K := K) Φ i0).1 with ⟨hs, ht, hu, hv⟩
    exact check_rblock _ 0 (1 / 4) (1 / 2) i0 (fun i => by simp [hs]) ht hu hv (by norm_num)
  · rcases (thm4S_rblock_coords (K := K) Φ i0).2.1 with ⟨hs, ht, hu, hv⟩
    exact check_rblock _ (1 / 2) (1 / 4) (1 / 2) i0 hs ht hu hv (by norm_num)
  · rcases (thm4S_rblock_coords (K := K) Φ i0).2.2.1 with ⟨hs, ht, hu, hv⟩
    exact check_rblock _ (1 / 4) (1 / 8) (1 / 2) i0 hs ht hu hv (by norm_num)
  · rcases (thm4S_rblock_coords (K := K) Φ i0).2.2.2 with ⟨hs, ht, hu, hv⟩
    exact check_rblock _ (1 / 4) (3 / 8) (1 / 2) i0 hs ht hu hv (by norm_num)

/-- The homogeneous point matrix `simplexW0 (thm4S Φ K)` has full column rank `3p + q + 1`. -/
theorem thm4_simplexW0_rank (Φ : ThreeSATInstance) :
    (simplexW0 (thm4S Φ K)).rank = Φ.dim + 1 := by
  refine rank_eq_of_mulVec_eq_zero _ fun x hx => ?_
  let xh : Fin Φ.dim → K := fun c => x c.castSucc
  let xl : K := x (Fin.last Φ.dim)
  have hrow : ∀ r : Fin Φ.mPts, thm4S Φ K r ⬝ᵥ xh + xl = 0 := by
    intro r
    have h0 := congrFun hx r
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc] at h0
    have hsum : ∑ c : Fin Φ.dim, simplexW0 (thm4S Φ K) r c.castSucc * x c.castSucc =
        thm4S Φ K r ⬝ᵥ xh := by
      rw [dotProduct]
      exact Finset.sum_congr rfl fun c _ => by simp [simplexW0_castSucc, xh]
    rw [hsum] at h0
    simpa [simplexW0_last, xl] using h0
  rcases thm4S_eval (K := K) Φ with ⟨h0, _, _, _, _, hH, hR1, hR2, hR3, _⟩
  have hxl : xl = 0 := by
    have := hrow Φ.pt0
    have hz : thm4S Φ K Φ.pt0 ⬝ᵥ xh = 0 := by
      rw [dotProduct]; exact Finset.sum_eq_zero fun c _ => by simp [h0 c]
    rw [hz, zero_add] at this; exact this
  have hv0 : ∀ j : Fin Φ.q, xh (Φ.vIdx j) = 0 := fun j => by
    have h1 := hrow (Φ.ptH j)
    rw [hxl, add_zero] at h1
    have hd : thm4S Φ K (Φ.ptH j) ⬝ᵥ xh = xh (Φ.vIdx j) := by
      rw [dotProduct, Finset.sum_eq_single (Φ.vIdx j)]
      · simp [hH]
      · intro c _ hc; simp [hH, hc]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rwa [hd] at h1
  have hstu : ∀ i : Fin Φ.p, xh (Φ.sIdx i) = 0 ∧ xh (Φ.tIdx i) = 0 ∧ xh (Φ.uIdx i) = 0 := by
    intro i; have := Φ.hp
    have neF : ∀ a b : Fin Φ.dim, a.val ≠ b.val → a ≠ b := fun _ _ h heq => h (congrArg Fin.val heq)
    have hst := neF (Φ.sIdx i) (Φ.tIdx i) (by dsimp [ThreeSATInstance.sIdx, ThreeSATInstance.tIdx]; omega)
    have hsu := neF (Φ.sIdx i) (Φ.uIdx i) (by dsimp [ThreeSATInstance.sIdx, ThreeSATInstance.uIdx]; omega)
    have htu := neF (Φ.tIdx i) (Φ.uIdx i) (by dsimp [ThreeSATInstance.tIdx, ThreeSATInstance.uIdx]; omega)
    have hr1 := hrow (Φ.ptR1 i); have hr2 := hrow (Φ.ptR2 i); have hr3 := hrow (Φ.ptR3 i)
    rw [hxl, add_zero] at hr1 hr2 hr3
    have hsub (rPt : Fin Φ.mPts)
        (hsupp : ∀ c : Fin Φ.dim, c ≠ Φ.sIdx i → c ≠ Φ.tIdx i → c ≠ Φ.uIdx i →
          ¬ (3 * Φ.p ≤ c.val) → thm4S Φ K rPt c = 0) :
        thm4S Φ K rPt ⬝ᵥ xh = thm4S Φ K rPt (Φ.sIdx i) * xh (Φ.sIdx i) +
          thm4S Φ K rPt (Φ.tIdx i) * xh (Φ.tIdx i) + thm4S Φ K rPt (Φ.uIdx i) * xh (Φ.uIdx i) := by
      let S3 : Finset (Fin Φ.dim) := {Φ.sIdx i, Φ.tIdx i, Φ.uIdx i}
      rw [dotProduct, ← Finset.sum_subset (Finset.subset_univ S3)]
      · rw [Finset.sum_insert (by simp [hst, hsu]), Finset.sum_insert (by simp [htu]), Finset.sum_singleton]; ring
      · intro c _ hc
        by_cases h3p : 3 * Φ.p ≤ c.val
        · have hlt : c.val < 3 * Φ.p + Φ.q := c.isLt
          have hcv : c = Φ.vIdx ⟨c.val - 3 * Φ.p, by omega⟩ := Fin.ext (by simp [ThreeSATInstance.vIdx]; omega)
          rw [hcv, hv0, mul_zero]
        · rw [hsupp c (fun h => hc (by simp [S3, h])) (fun h => hc (by simp [S3, h]))
            (fun h => hc (by simp [S3, h])) h3p, zero_mul]
    rw [hsub _ fun c _ h2 h3 h4 => by rw [hR1]; simp [h2, h3, h4]] at hr1
    rw [hsub _ fun c h1 h2 h3 h4 => by rw [hR2]; simp [h1, h2, h3, h4]] at hr2
    rw [hsub _ fun c h1 h2 h3 h4 => by rw [hR3]; simp [h1, h2, h3, h4]] at hr3
    rcases thm4S_rblock_coords (K := K) Φ i with ⟨⟨s1, t1, u1, _⟩, ⟨s2, t2, u2, _⟩, ⟨s3, t3, u3, _⟩, _⟩
    simp only [s1, t1, u1, s2, t2, u2, s3, t3, u3, ↓reduceIte] at hr1 hr2 hr3
    exact ⟨by linarith, by linarith, by linarith⟩
  ext c
  refine Fin.lastCases hxl (fun d => ?_) c
  change xh d = 0
  rcases fin_dim_cases Φ d with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩
  · exact (hstu i).1
  · exact (hstu i).2.1
  · exact (hstu i).2.2
  · exact hv0 j

/-- The bounded Theorem 4 construction `(thm4A Φ K, thm4b Φ K, thm4S Φ K)` satisfies all
hypotheses of `BoundedIntermediateSimplexInstance`. -/
theorem thm4_boundedIntermediateSimplexInstance (Φ : ThreeSATInstance) :
    BoundedIntermediateSimplexInstance (thm4A Φ K) (thm4b Φ K) (thm4S Φ K) :=
  ⟨⟨by unfold ThreeSATInstance.dim; have := Φ.hp; omega,
    thm4_augMatrix_rank Φ, thm4_simplexW0_rank Φ, thm4S_mem_polyhedron Φ⟩, thm4A_isBounded Φ⟩

end Theorem4Construction

/-! ## Section 2: `Theorem 4` Forward, Converse, and Exact NMF Equivalence (`ℚ` and `ℝ`) -/

section Theorem4Proof

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Predicate asserting that `x ∈ K^{3p+q}` vanishes on all variable blocks `i' ≠ i`. -/
def IsXiSupported (Φ : ThreeSATInstance) (i : Fin Φ.p) (x : Fin Φ.dim → K) : Prop :=
  ∀ i' : Fin Φ.p, i' ≠ i → x (Φ.sIdx i') = 0 ∧ x (Φ.tIdx i') = 0 ∧ x (Φ.uIdx i') = 0

/-- Predicate asserting that `x` is supported only on the `i`-th variable block (plus `v`) and has
strictly positive `u_i > 0`. -/
def IsXiPositive (Φ : ThreeSATInstance) (i : Fin Φ.p) (x : Fin Φ.dim → K) : Prop :=
  IsXiSupported Φ i x ∧ 0 < x (Φ.uIdx i)

-- Steps 1–5 of Vavasis Theorem 4 forward direction: partition vertices and classify each `V i`.
private theorem thm4_forward_classify (Φ : ThreeSATInstance)
    {g : Fin (Φ.dim + 1) → Fin Φ.dim → K}
    (hgP : ∀ a, g a ∈ polyhedron (thm4A Φ K) (thm4b Φ K))
    (hcov : ∀ r, thm4S Φ K r ∈ convexHull K (Set.range g)) :
    ∃ (a0 : Fin (Φ.dim + 1)) (aH : Fin Φ.q → Fin (Φ.dim + 1))
      (V : Fin Φ.p → Finset (Fin (Φ.dim + 1))) (σ : Fin Φ.p → Bool)
      (vIdx3 : Fin Φ.p → Fin 3 → Fin (Φ.dim + 1)),
      g a0 = 0 ∧
      (∀ j c, c ≠ Φ.vIdx j → g (aH j) c = 0) ∧
      (∀ i1 i2, i1 ≠ i2 → Disjoint (V i1) (V i2)) ∧
      (∀ a, a = a0 ∨ (∃ j, a = aH j) ∨ (∃ i, a ∈ V i)) ∧
      (∀ i a, a ∈ V i → IsXiSupported Φ i (g a)) ∧
      (∀ i, Function.Injective (vIdx3 i) ∧ (∀ k, vIdx3 i k ∈ V i) ∧
        (∀ a ∈ V i, ∃ k, vIdx3 i k = a) ∧
        let μ (k : Fin 3) := g (vIdx3 i k) (Φ.uIdx i)
        (if σ i then
          (g (vIdx3 i 0) (Φ.sIdx i) = μ 0 ∧ g (vIdx3 i 0) (Φ.tIdx i) = 0) ∧
          (g (vIdx3 i 1) (Φ.sIdx i) = μ 1 ∧ g (vIdx3 i 1) (Φ.tIdx i) = μ 1) ∧
          (g (vIdx3 i 2) (Φ.sIdx i) = 0 ∧ g (vIdx3 i 2) (Φ.tIdx i) = μ 2 / 2)
        else
          (g (vIdx3 i 0) (Φ.sIdx i) = 0 ∧ g (vIdx3 i 0) (Φ.tIdx i) = 0) ∧
          (g (vIdx3 i 1) (Φ.sIdx i) = 0 ∧ g (vIdx3 i 1) (Φ.tIdx i) = μ 1) ∧
          (g (vIdx3 i 2) (Φ.sIdx i) = μ 2 ∧ g (vIdx3 i 2) (Φ.tIdx i) = μ 2 / 2))) := by
  classical
  rcases thm4S_eval (K := K) Φ with ⟨h0, _, _, _, _, hH, _, _, _, _⟩
  have hg_ineq := fun a => (mem_thm4Polyhedron_iff Φ (g a)).mp (hgP a)
  have hg_nn : ∀ (a : Fin (Φ.dim + 1)) (c : Fin Φ.dim), 0 ≤ g a c := fun a c => by
    rcases fin_dim_cases Φ c with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact ((hg_ineq a).1 i).1
    · exact ((hg_ineq a).2.1 i).1
    · exact ((hg_ineq a).2.2.1 i).1
    · exact ((hg_ineq a).2.2.2.1 j).1
  have zero_coord {x : Fin Φ.dim → K} {w : Fin (Φ.dim + 1) → K}
      (hw_nn : ∀ a, 0 ≤ w a) (hw_eq : ∑ a, w a • g a = x) {a : Fin (Φ.dim + 1)} (hwa : 0 < w a)
      {c : Fin Φ.dim} (hxc : x c = 0) : g a c = 0 := by
    have hsum : ∑ b : Fin (Φ.dim + 1), w b * g b c = 0 := by
      have := congrFun hw_eq c; simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hxc] using this
    exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
      mul_nonneg (hw_nn b) (hg_nn b c)).mp hsum a (Finset.mem_univ a))).resolve_left hwa.ne'
  have pos_of_sum_one {w : Fin (Φ.dim + 1) → K} (hnn : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) : ∃ a, 0 < w a := by
    by_contra hall; push Not at hall
    have : ∑ a, w a = 0 := Finset.sum_eq_zero fun a _ => le_antisymm (hall a) (hnn a); linarith
  obtain ⟨w0, hw0_nn, hw0_sum, hw0_eq⟩ := mem_convexHull_range_iff.mp (hcov Φ.pt0)
  obtain ⟨a0, ha0⟩ := pos_of_sum_one hw0_nn hw0_sum
  have hga0 : g a0 = 0 := funext fun c => zero_coord hw0_nn hw0_eq ha0 (h0 c)
  have hex_aH : ∀ j : Fin Φ.q, ∃ aj : Fin (Φ.dim + 1),
      1 ≤ g aj (Φ.vIdx j) ∧ ∀ c : Fin Φ.dim, c ≠ Φ.vIdx j → g aj c = 0 := fun j => by
    obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ := mem_convexHull_range_iff.mp (hcov (Φ.ptH j))
    have hvj : ∑ a, w a * g a (Φ.vIdx j) = 1 := by
      simpa [hH, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hw_eq (Φ.vIdx j)
    have hex_ge1 : ∃ aj, 0 < w aj ∧ 1 ≤ g aj (Φ.vIdx j) := by
      by_contra hall; push Not at hall
      obtain ⟨a1, ha1⟩ := pos_of_sum_one hw_nn hw_sum
      have hlt : ∑ a, w a * g a (Φ.vIdx j) < ∑ a, w a :=
        Finset.sum_lt_sum (fun a _ => by
          by_cases hwa : 0 < w a
          · have := hall a hwa; nlinarith
          · simp [le_antisymm (le_of_not_gt hwa) (hw_nn a)])
          ⟨a1, Finset.mem_univ _, by have := hall a1 ha1; nlinarith⟩
      linarith
    obtain ⟨aj, hwaj, hge1⟩ := hex_ge1
    exact ⟨aj, hge1, fun c hc => zero_coord hw_nn hw_eq hwaj (by simp [hH j c, hc])⟩
  choose aH haH_ge1 haH_zero using hex_aH
  let V (i : Fin Φ.p) : Finset (Fin (Φ.dim + 1)) := Finset.univ.filter fun a => IsXiPositive Φ i (g a)
  have hsum_V_of_rblock (i : Fin Φ.p) (rPt : Fin Φ.mPts)
      (hother : ∀ i', i' ≠ i → thm4S Φ K rPt (Φ.sIdx i') = 0 ∧
        thm4S Φ K rPt (Φ.tIdx i') = 0 ∧ thm4S Φ K rPt (Φ.uIdx i') = 0)
      {w : Fin (Φ.dim + 1) → K} (hw_nn : ∀ a, 0 ≤ w a) (hw_eq : ∑ a, w a • g a = thm4S Φ K rPt)
      (coord : Fin Φ.dim) (hc : coord = Φ.sIdx i ∨ coord = Φ.tIdx i ∨ coord = Φ.uIdx i) :
      ∑ a ∈ V i, w a * g a coord = thm4S Φ K rPt coord := by
    have hfull : ∑ a, w a * g a coord = thm4S Φ K rPt coord := by
      have := congrFun hw_eq coord; simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
    rw [← hfull]; symm; rw [← Finset.sum_subset (Finset.subset_univ (V i))]
    intro a _ ha_not
    by_cases hwa : 0 < w a
    · have hsupp : IsXiSupported Φ i (g a) := fun i' hi' =>
        ⟨zero_coord hw_nn hw_eq hwa (hother i' hi').1,
         zero_coord hw_nn hw_eq hwa (hother i' hi').2.1,
         zero_coord hw_nn hw_eq hwa (hother i' hi').2.2⟩
      have hu0 : g a (Φ.uIdx i) = 0 := le_antisymm (le_of_not_gt fun hp =>
        ha_not (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hsupp, hp⟩)) ((hg_ineq a).2.2.1 i).1
      have hs0 : g a (Φ.sIdx i) = 0 := le_antisymm (by linarith [((hg_ineq a).1 i).2]) ((hg_ineq a).1 i).1
      have ht0 : g a (Φ.tIdx i) = 0 := le_antisymm (by linarith [((hg_ineq a).2.1 i).2]) ((hg_ineq a).2.1 i).1
      rcases hc with rfl | rfl | rfl <;> simp [hs0, ht0, hu0]
    · simp [le_antisymm (le_of_not_gt hwa) (hw_nn a)]
  have hV_card_ge3 : ∀ i : Fin Φ.p, 3 ≤ (V i).card := by
    intro i
    rcases thm4S_rblock_coords (K := K) Φ i with ⟨⟨s1, t1, u1, _⟩, ⟨s2, t2, u2, _⟩, ⟨s3, t3, u3, _⟩, _⟩
    let eV : Fin (V i).card ≃ {a : Fin (Φ.dim + 1) // a ∈ V i} := (V i).equivFin.symm
    let proj (x : Fin Φ.dim → K) : Fin 3 → K := ![x (Φ.sIdx i), x (Φ.tIdx i), x (Φ.uIdx i)]
    let rPts : Fin 3 → Fin Φ.mPts := ![Φ.ptR1 i, Φ.ptR2 i, Φ.ptR3 i]
    have hcoeff : ∀ k : Fin 3, ∃ c : Fin (V i).card → K,
        proj (thm4S Φ K (rPts k)) = ∑ t : Fin (V i).card, c t • proj (g (eV t).val) := by
      intro k
      obtain ⟨w, hw_nn, _, hw_eq⟩ := mem_convexHull_range_iff.mp (hcov (rPts k))
      have hoth : ∀ i', i' ≠ i → thm4S Φ K (rPts k) (Φ.sIdx i') = 0 ∧
          thm4S Φ K (rPts k) (Φ.tIdx i') = 0 ∧ thm4S Φ K (rPts k) (Φ.uIdx i') = 0 := fun i' hi' => by
        fin_cases k <;> simp [rPts, s1, t1, u1, s2, t2, u2, s3, t3, u3, hi']
      refine ⟨fun t => w (eV t).val, ?_⟩
      ext coord; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hsum_eq (c0 : Fin Φ.dim) (hc0 : c0 = Φ.sIdx i ∨ c0 = Φ.tIdx i ∨ c0 = Φ.uIdx i) :
          thm4S Φ K (rPts k) c0 = ∑ t : Fin (V i).card, w (eV t).val * g (eV t).val c0 := by
        rw [← hsum_V_of_rblock i (rPts k) hoth hw_nn hw_eq c0 hc0, ← Finset.sum_attach (V i)]
        exact (Finset.sum_equiv eV (by simp) (fun _ _ => rfl)).symm
      fin_cases coord
      · exact hsum_eq (Φ.sIdx i) (Or.inl rfl)
      · exact hsum_eq (Φ.tIdx i) (Or.inr (Or.inl rfl))
      · exact hsum_eq (Φ.uIdx i) (Or.inr (Or.inr rfl))
    choose C hC using hcoeff
    let M3 : Matrix (Fin 3) (Fin 3) K := fun k coord => proj (thm4S Φ K (rPts k)) coord
    let Gmat : Matrix (Fin (V i).card) (Fin 3) K := fun t coord => proj (g (eV t).val) coord
    have hfac : M3 = Matrix.of C * Gmat := by
      ext k coord
      change proj (thm4S Φ K (rPts k)) coord = ∑ x, C k x * proj (g (eV x).val) coord
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun (hC k) coord
    have hM3_val : M3 = !![0, (1 : K) / 4, 1 / 2; 1 / 2, 1 / 4, 1 / 2; 1 / 4, 1 / 8, 1 / 2] := by
      ext k coord; fin_cases k <;> fin_cases coord <;>
        simp [M3, proj, rPts, s1, t1, u1, s2, t2, u2, s3, t3, u3]
    have hM3_rk : M3.rank = 3 := (isUnit_det_iff_rank_eq M3).mp <| by
      rw [hM3_val, Matrix.det_fin_three]; exact isUnit_iff_ne_zero.mpr (by norm_num)
    calc 3 = M3.rank := hM3_rk.symm
      _ = (Matrix.of C * Gmat).rank := by rw [hfac]
      _ ≤ Gmat.rank := Matrix.rank_mul_le_right _ _
      _ ≤ (V i).card := by simpa using Matrix.rank_le_height Gmat
  let Hset : Finset (Fin (Φ.dim + 1)) := Finset.univ.image aH
  have haH_inj : Function.Injective aH := fun j1 j2 h => by
    by_contra hne
    have hge := haH_ge1 j1
    have h0' := haH_zero j2 (Φ.vIdx j1) (fun heq => hne (Fin.ext (by
      have hv := congrArg Fin.val heq; dsimp [ThreeSATInstance.vIdx] at hv; omega)))
    rw [h] at hge; linarith
  have ha0_not_H : a0 ∉ Hset := by
    simp only [Hset, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro j h; have hge := haH_ge1 j; rw [h, hga0] at hge; simp at hge; linarith
  have hdisj_V : ∀ i1 i2 : Fin Φ.p, i1 ≠ i2 → Disjoint (V i1) (V i2) := fun i1 i2 hne =>
    Finset.disjoint_left.mpr fun a ha1 ha2 => by
      linarith [(Finset.mem_filter.mp ha1).2.2, ((Finset.mem_filter.mp ha2).2.1 i1 hne).2.2]
  have hV_disj_a0 : ∀ i : Fin Φ.p, a0 ∉ V i := fun i ha => by
    have hp := (Finset.mem_filter.mp ha).2.2; rw [hga0] at hp; simp at hp
  have hV_disj_H : ∀ i : Fin Φ.p, Disjoint (V i) Hset := fun i =>
    Finset.disjoint_left.mpr fun a haV haH => by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp haH
      have h0' := haH_zero j (Φ.uIdx i) (fun h => by
        have hv := congrArg Fin.val h; have := i.isLt
        dsimp [ThreeSATInstance.uIdx, ThreeSATInstance.vIdx] at hv; omega)
      linarith [(Finset.mem_filter.mp haV).2.2]
  let Vall : Finset (Fin (Φ.dim + 1)) := Finset.univ.biUnion V
  have hVall_card : Vall.card = ∑ i : Fin Φ.p, (V i).card :=
    Finset.card_biUnion fun i1 _ i2 _ h => hdisj_V i1 i2 h
  have hVall_disj_H : Disjoint Vall Hset := Finset.disjoint_left.mpr fun a haV haH => by
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp haV; exact Finset.disjoint_left.mp (hV_disj_H i) hi haH
  have ha0_not_Vall : a0 ∉ Vall := fun ha => by
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp ha; exact hV_disj_a0 i hi
  let Uall : Finset (Fin (Φ.dim + 1)) := insert a0 (Hset ∪ Vall)
  have hUall_card : Uall.card = 1 + Φ.q + ∑ i : Fin Φ.p, (V i).card := by
    rw [Finset.card_insert_of_notMem (by simp [ha0_not_H, ha0_not_Vall]),
      Finset.card_union_of_disjoint hVall_disj_H.symm,
      Finset.card_image_of_injective _ haH_inj, Finset.card_univ, Fintype.card_fin, hVall_card]; omega
  have hUall_le : Uall.card ≤ Φ.dim + 1 :=
    (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)
  have hsum_ge : 3 * Φ.p ≤ ∑ i : Fin Φ.p, (V i).card :=
    (show 3 * Φ.p = ∑ _i : Fin Φ.p, 3 by simp [mul_comm]).trans_le (Finset.sum_le_sum fun i _ => hV_card_ge3 i)
  have hdim_eq : Φ.dim = 3 * Φ.p + Φ.q := rfl
  have hsum_eq : ∑ i : Fin Φ.p, (V i).card = 3 * Φ.p :=
    le_antisymm (by omega) hsum_ge
  have hV_card_eq3 : ∀ i : Fin Φ.p, (V i).card = 3 := fun i => by
    by_contra hne
    have hgt : 3 < (V i).card := lt_of_le_of_ne (hV_card_ge3 i) (Ne.symm hne)
    have hstrict : ∑ _j : Fin Φ.p, 3 < ∑ j : Fin Φ.p, (V j).card :=
      Finset.sum_lt_sum (fun j _ => hV_card_ge3 j) ⟨i, Finset.mem_univ i, hgt⟩
    have h3p : ∑ _j : Fin Φ.p, 3 = 3 * Φ.p := by simp [mul_comm]
    omega
  have hUall_univ : Uall = Finset.univ := Finset.eq_univ_of_card _ <| by
    rw [hUall_card, hsum_eq, Fintype.card_fin]; unfold ThreeSATInstance.dim; omega
  have hpart : ∀ a, a = a0 ∨ (∃ j, a = aH j) ∨ (∃ i, a ∈ V i) := fun a => by
    have haU : a ∈ Uall := hUall_univ ▸ Finset.mem_univ a
    simp only [Uall, Hset, Vall, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_biUnion, Finset.mem_univ, true_and] at haU
    rcases haU with rfl | ⟨j, rfl⟩ | ⟨i, hi⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨j, rfl⟩)
    · exact Or.inr (Or.inr ⟨i, hi⟩)
  have hclassify : ∀ i : Fin Φ.p, ∃ (bit : Bool) (idx : Fin 3 → Fin (Φ.dim + 1)),
      Function.Injective idx ∧ (∀ k : Fin 3, idx k ∈ V i) ∧ (∀ a ∈ V i, ∃ k, idx k = a) ∧
      let μ (k : Fin 3) := g (idx k) (Φ.uIdx i)
      (if bit then
        (g (idx 0) (Φ.sIdx i) = μ 0 ∧ g (idx 0) (Φ.tIdx i) = 0) ∧
        (g (idx 1) (Φ.sIdx i) = μ 1 ∧ g (idx 1) (Φ.tIdx i) = μ 1) ∧
        (g (idx 2) (Φ.sIdx i) = 0 ∧ g (idx 2) (Φ.tIdx i) = μ 2 / 2)
      else
        (g (idx 0) (Φ.sIdx i) = 0 ∧ g (idx 0) (Φ.tIdx i) = 0) ∧
        (g (idx 1) (Φ.sIdx i) = 0 ∧ g (idx 1) (Φ.tIdx i) = μ 1) ∧
        (g (idx 2) (Φ.sIdx i) = μ 2 ∧ g (idx 2) (Φ.tIdx i) = μ 2 / 2)) := by
    intro i
    rcases thm4S_rblock_coords (K := K) Φ i with
      ⟨⟨s1, t1, u1, _⟩, ⟨s2, t2, u2, _⟩, ⟨s3, t3, u3, _⟩, ⟨s4, t4, u4, _⟩⟩
    let eV3 : Fin 3 ≃ {a : Fin (Φ.dim + 1) // a ∈ V i} :=
      (finCongr (hV_card_eq3 i).symm).trans (V i).equivFin.symm
    let p2 (k : Fin 3) : Fin 2 → K :=
      ![g (eV3 k).val (Φ.sIdx i) / g (eV3 k).val (Φ.uIdx i),
        g (eV3 k).val (Φ.tIdx i) / g (eV3 k).val (Φ.uIdx i)]
    have hμ_pos : ∀ k : Fin 3, 0 < g (eV3 k).val (Φ.uIdx i) :=
      fun k => (Finset.mem_filter.mp (eV3 k).property).2.2
    have hp2_in : ∀ k : Fin 3, p2 k ∈ polyhedron (gadgetA K) (gadgetb K) := fun k => by
      rw [mem_gadgetP_iff]; have hμ := hμ_pos k; have hiq := hg_ineq (eV3 k).val
      exact ⟨div_nonneg (hiq.1 i).1 hμ.le, (div_le_one hμ).mpr (hiq.1 i).2,
        div_nonneg (hiq.2.1 i).1 hμ.le, (div_le_one hμ).mpr (hiq.2.1 i).2⟩
    have hp2_cov : ∀ r : Fin 4, gadgetS K r ∈ convexHull K (Set.range p2) := by
      intro r
      let rPt : Fin Φ.mPts := match r with
        | 0 => Φ.ptR1 i | 1 => Φ.ptR2 i | 2 => Φ.ptR3 i | 3 => Φ.ptR4 i
      obtain ⟨w, hw_nn, _, hw_eq⟩ := mem_convexHull_range_iff.mp (hcov rPt)
      have hoth : ∀ i', i' ≠ i → thm4S Φ K rPt (Φ.sIdx i') = 0 ∧
          thm4S Φ K rPt (Φ.tIdx i') = 0 ∧ thm4S Φ K rPt (Φ.uIdx i') = 0 := fun i' hi' => by
        fin_cases r <;> simp [rPt, s1, t1, u1, s2, t2, u2, s3, t3, u3, s4, t4, u4, hi']
      have hsum_V (c0 : Fin Φ.dim) (hc0 : c0 = Φ.sIdx i ∨ c0 = Φ.tIdx i ∨ c0 = Φ.uIdx i) :
          ∑ k : Fin 3, w (eV3 k).val * g (eV3 k).val c0 = thm4S Φ K rPt c0 := by
        rw [← hsum_V_of_rblock i rPt hoth hw_nn hw_eq c0 hc0, ← Finset.sum_attach (V i)]
        exact Finset.sum_equiv eV3 (by simp) (fun _ _ => rfl)
      have hvals : thm4S Φ K rPt (Φ.uIdx i) = 1 / 2 ∧
          2 * thm4S Φ K rPt (Φ.sIdx i) = gadgetS K r 0 ∧
          2 * thm4S Φ K rPt (Φ.tIdx i) = gadgetS K r 1 := by
        fin_cases r <;> simp [rPt, gadgetS, s1, t1, u1, s2, t2, u2, s3, t3, u3, s4, t4, u4] <;> norm_num
      rw [mem_convexHull_range_iff]
      let β : Fin 3 → K := fun k => 2 * w (eV3 k).val * g (eV3 k).val (Φ.uIdx i)
      refine ⟨β, fun k => mul_nonneg (mul_nonneg (by norm_num) (hw_nn _)) (hμ_pos k).le, ?_, ?_⟩
      · have hsu := hsum_V (Φ.uIdx i) (Or.inr (Or.inr rfl)); rw [hvals.1] at hsu
        have : ∑ k : Fin 3, β k = 2 * ∑ k : Fin 3, w (eV3 k).val * g (eV3 k).val (Φ.uIdx i) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by dsimp [β]; ring
        rw [this, hsu]; norm_num
      · ext a2
        refine Fin.cases ?_ (fun a2' => Fin.cases ?_ (fun x => Fin.elim0 x) a2') a2
        · have hss := hsum_V (Φ.sIdx i) (Or.inl rfl)
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, p2, Matrix.cons_val_zero]
          have : ∑ k : Fin 3, β k * (g (eV3 k).val (Φ.sIdx i) / g (eV3 k).val (Φ.uIdx i)) =
              2 * ∑ k : Fin 3, w (eV3 k).val * g (eV3 k).val (Φ.sIdx i) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by
              have hne := (hμ_pos k).ne'; dsimp [β]; field_simp [hne]
          rw [this, hss, hvals.2.1]
        · have hst := hsum_V (Φ.tIdx i) (Or.inr (Or.inl rfl))
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, p2, Matrix.cons_val_succ,
            Matrix.cons_val_zero]
          have : ∑ k : Fin 3, β k * (g (eV3 k).val (Φ.tIdx i) / g (eV3 k).val (Φ.uIdx i)) =
              2 * ∑ k : Fin 3, w (eV3 k).val * g (eV3 k).val (Φ.tIdx i) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by
              have hne := (hμ_pos k).ne'; dsimp [β]; field_simp [hne]
          rw [this, hst, hvals.2.2]; rfl
    have extract_perm (T : Fin 3 → Fin 2 → K) (hTinj : Function.Injective T)
        (hreq : Set.range p2 = Set.range T) :
        ∃ perm : Fin 3 → Fin 3, Function.Injective perm ∧ ∀ k, p2 (perm k) = T k := by
      have hex : ∀ k, ∃ j, p2 j = T k := fun k => by rw [← Set.mem_range, hreq]; exact Set.mem_range_self k
      choose perm hperm using hex
      exact ⟨perm, fun k1 k2 h => hTinj (by rw [← hperm k1, ← hperm k2, h]), hperm⟩
    have mul_of_div (k : Fin 3) (x y : K) (h : p2 k = ![x, y]) :
        g (eV3 k).val (Φ.sIdx i) = g (eV3 k).val (Φ.uIdx i) * x ∧
        g (eV3 k).val (Φ.tIdx i) = g (eV3 k).val (Φ.uIdx i) * y := by
      have hne := (hμ_pos k).ne'; have h0' := congrFun h 0; have h1' := congrFun h 1
      simp [p2] at h0' h1'
      exact ⟨by rw [← h0']; field_simp [hne], by rw [← h1']; field_simp [hne]⟩
    have finish (bit : Bool) (T : Fin 3 → Fin 2 → K) (x0 y0 x1 y1 x2 y2 : K)
        (hT : T 0 = ![x0, y0] ∧ T 1 = ![x1, y1] ∧ T 2 = ![x2, y2])
        (hTinj : Function.Injective T) (hreq : Set.range p2 = Set.range T) :
        ∃ idx : Fin 3 → Fin (Φ.dim + 1),
          Function.Injective idx ∧ (∀ k, idx k ∈ V i) ∧ (∀ a ∈ V i, ∃ k, idx k = a) ∧
          (g (idx 0) (Φ.sIdx i) = g (idx 0) (Φ.uIdx i) * x0 ∧
           g (idx 0) (Φ.tIdx i) = g (idx 0) (Φ.uIdx i) * y0) ∧
          (g (idx 1) (Φ.sIdx i) = g (idx 1) (Φ.uIdx i) * x1 ∧
           g (idx 1) (Φ.tIdx i) = g (idx 1) (Φ.uIdx i) * y1) ∧
          (g (idx 2) (Φ.sIdx i) = g (idx 2) (Φ.uIdx i) * x2 ∧
           g (idx 2) (Φ.tIdx i) = g (idx 2) (Φ.uIdx i) * y2) := by
      let _ := bit
      obtain ⟨perm, hpinj, hpeq⟩ := extract_perm T hTinj hreq
      have hpsurj := Finite.surjective_of_injective hpinj
      exact ⟨fun k => (eV3 (perm k)).val, fun _ _ h => hpinj (eV3.injective (Subtype.ext h)),
        fun k => (eV3 (perm k)).property,
        fun a ha => let ⟨j, hj⟩ := hpsurj (eV3.symm ⟨a, ha⟩); ⟨j, by simp [hj]⟩,
        mul_of_div (perm 0) x0 y0 ((hpeq 0).trans hT.1),
        mul_of_div (perm 1) x1 y1 ((hpeq 1).trans hT.2.1),
        mul_of_div (perm 2) x2 y2 ((hpeq 2).trans hT.2.2)⟩
    rcases vavasis_lemma1_unique p2 hp2_in hp2_cov with hT0 | hT1
    · obtain ⟨idx, hi, hm, hs, h0', h1', h2'⟩ := finish false (gadgetT0 K) 0 0 0 1 1 (1 / 2)
        ⟨rfl, rfl, rfl⟩ (fun a b hab => by
          fin_cases a <;> fin_cases b <;> try rfl
          all_goals (exfalso; have h0 := congrFun hab 0; have h1 := congrFun hab 1; simp [gadgetT0] at h0 h1)) hT0
      refine ⟨false, idx, hi, hm, hs, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨⟨by linarith [h0'.1], by linarith [h0'.2]⟩, ⟨by linarith [h1'.1], by linarith [h1'.2]⟩,
        ⟨by linarith [h2'.1], by linarith [h2'.2]⟩⟩
    · obtain ⟨idx, hi, hm, hs, h0', h1', h2'⟩ := finish true (gadgetT1 K) 1 0 1 1 0 (1 / 2)
        ⟨rfl, rfl, rfl⟩ (fun a b hab => by
          fin_cases a <;> fin_cases b <;> try rfl
          all_goals (exfalso; have h0 := congrFun hab 0; have h1 := congrFun hab 1; simp [gadgetT1] at h0 h1)) hT1
      refine ⟨true, idx, hi, hm, hs, ?_⟩
      simp only [↓reduceIte]
      exact ⟨⟨by linarith [h0'.1], by linarith [h0'.2]⟩, ⟨by linarith [h1'.1], by linarith [h1'.2]⟩,
        ⟨by linarith [h2'.1], by linarith [h2'.2]⟩⟩
  choose σ vIdx3 hvIdx using hclassify
  exact ⟨a0, aH, V, σ, vIdx3, hga0, haH_zero, hdisj_V, hpart,
    fun i a ha => (Finset.mem_filter.mp ha).2.1, hvIdx⟩

/-- **Vavasis (2009) Theorem 4 Forward Direction:** Any intermediate simplex `T = conv(g)` with
`S_Φ ⊆ T ⊆ P_Φ` partitions its `3p + q + 1` vertices into `{0}`, `q` clause-ray vertices, and `p`
disjoint 3-vertex blocks on which `vavasis_lemma1_unique` forces a truth assignment `σ` satisfying
`Φ`. -/
theorem vavasis_theorem4_forward (Φ : ThreeSATInstance)
    (hsol : HasIntermediateSimplex (thm4A Φ K) (thm4b Φ K) (thm4S Φ K)) :
    Φ.Satisfiable := by
  classical
  rcases hsol with ⟨g, _, hgP, hcov⟩
  obtain ⟨a0, aH, V, σ, vIdx3, hga0, haH_zero, hdisj_V, hpart, hVsupp, hvIdx⟩ :=
    thm4_forward_classify Φ hgP hcov
  rcases thm4S_eval (K := K) Φ with ⟨_, hBs, hBt, hBu, hBv, _, _, _, _, _⟩
  have hg_ineq := fun a => (mem_thm4Polyhedron_iff Φ (g a)).mp (hgP a)
  have hg_nn : ∀ (a : Fin (Φ.dim + 1)) (c : Fin Φ.dim), 0 ≤ g a c := fun a c => by
    rcases fin_dim_cases Φ c with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact ((hg_ineq a).1 i).1
    · exact ((hg_ineq a).2.1 i).1
    · exact ((hg_ineq a).2.2.1 i).1
    · exact ((hg_ineq a).2.2.2.1 j).1
  obtain ⟨wB, hwB_nn, _, hwB_eq⟩ := mem_convexHull_range_iff.mp (hcov Φ.ptB)
  have hp_pos : (0 : K) < (Φ.p : K) := Nat.cast_pos.mpr Φ.hp
  have hαμ : ∀ i : Fin Φ.p,
      wB (vIdx3 i 0) * g (vIdx3 i 0) (Φ.uIdx i) = 1 / (8 * (Φ.p : K)) ∧
      wB (vIdx3 i 1) * g (vIdx3 i 1) (Φ.uIdx i) = 1 / (8 * (Φ.p : K)) ∧
      wB (vIdx3 i 2) * g (vIdx3 i 2) (Φ.uIdx i) = 1 / (4 * (Φ.p : K)) := by
    intro i; rcases hvIdx i with ⟨hvIdx_inj, hvIdx_mem, hvIdx_surj, hvIdx_coords⟩
    have hsum_blk (coord : Fin Φ.dim) (hc : coord = Φ.sIdx i ∨ coord = Φ.tIdx i ∨ coord = Φ.uIdx i) :
        wB (vIdx3 i 0) * g (vIdx3 i 0) coord + wB (vIdx3 i 1) * g (vIdx3 i 1) coord +
          wB (vIdx3 i 2) * g (vIdx3 i 2) coord = thm4S Φ K Φ.ptB coord := by
      have hfull : ∑ a, wB a * g a coord = thm4S Φ K Φ.ptB coord := by
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hwB_eq coord
      have hsub : ∑ a, wB a * g a coord = ∑ a ∈ V i, wB a * g a coord := by
        rw [← Finset.sum_subset (Finset.subset_univ (V i))]
        intro a _ ha_not; rcases hpart a with rfl | ⟨j, rfl⟩ | ⟨i', hai'⟩
        · simp [hga0]
        · have hne_v : coord ≠ Φ.vIdx j := by
            rcases hc with rfl | rfl | rfl <;>
              (intro h; have hv := congrArg Fin.val h; have := i.isLt
               dsimp [ThreeSATInstance.sIdx, ThreeSATInstance.tIdx, ThreeSATInstance.uIdx,
                 ThreeSATInstance.vIdx] at hv; omega)
          simp [haH_zero j coord hne_v]
        · have hsupp := hVsupp i' a hai' i (fun h => ha_not (h ▸ hai'))
          rcases hc with rfl | rfl | rfl <;> simp [hsupp]
      rw [← hfull, hsub]
      have hV_eq : V i = {vIdx3 i 0, vIdx3 i 1, vIdx3 i 2} := by
        ext a; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ha => let ⟨k, hk⟩ := hvIdx_surj a ha; by subst hk; fin_cases k <;> simp,
          by rintro (rfl | rfl | rfl) <;> exact hvIdx_mem _⟩
      have h01 : vIdx3 i 0 ≠ vIdx3 i 1 := fun h => by have := hvIdx_inj h; simp at this
      have h02 : vIdx3 i 0 ≠ vIdx3 i 2 := fun h => by have := hvIdx_inj h; simp at this
      have h12 : vIdx3 i 1 ≠ vIdx3 i 2 := fun h => by have := hvIdx_inj h; simp at this
      rw [hV_eq, Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
        Finset.sum_singleton]; ring
    have hs_eq := hsum_blk (Φ.sIdx i) (Or.inl rfl); rw [hBs i] at hs_eq
    have ht_eq := hsum_blk (Φ.tIdx i) (Or.inr (Or.inl rfl)); rw [hBt i] at ht_eq
    have hu_eq := hsum_blk (Φ.uIdx i) (Or.inr (Or.inr rfl)); rw [hBu i] at hu_eq
    set x0 := wB (vIdx3 i 0) * g (vIdx3 i 0) (Φ.uIdx i)
    set x1 := wB (vIdx3 i 1) * g (vIdx3 i 1) (Φ.uIdx i)
    set x2 := wB (vIdx3 i 2) * g (vIdx3 i 2) (Φ.uIdx i)
    have h14 : (1 : K) / (4 * (Φ.p : K)) = 2 * (1 / (8 * (Φ.p : K))) := by field_simp [hp_pos.ne']; ring
    have h12 : (1 : K) / (2 * (Φ.p : K)) = 4 * (1 / (8 * (Φ.p : K))) := by field_simp [hp_pos.ne']; ring
    have hx2h : wB (vIdx3 i 2) * (g (vIdx3 i 2) (Φ.uIdx i) / 2) = x2 / 2 := by dsimp [x2]; ring
    cases hσ : σ i <;> (
      simp only [hσ, Bool.false_eq_true, ↓reduceIte] at hvIdx_coords
      rcases hvIdx_coords with ⟨⟨hs0, ht0⟩, ⟨hs1, ht1⟩, ⟨hs2, ht2⟩⟩
      rw [hs0, hs1, hs2] at hs_eq; rw [ht0, ht1, ht2, hx2h] at ht_eq
      simp only [mul_zero, zero_add, add_zero] at hs_eq ht_eq
      exact ⟨by linarith, by linarith, by linarith⟩)
  refine ⟨σ, fun j => ?_⟩
  by_contra hunsat; push Not at hunsat
  let pick (l : Fin 3) : Fin (Φ.dim + 1) :=
    if σ (Φ.lits j l).1 then vIdx3 (Φ.lits j l).1 0 else vIdx3 (Φ.lits j l).1 1
  have hpick_inj : Function.Injective pick := fun l1 l2 heq => by
    by_contra hne
    have h1 : pick l1 ∈ V (Φ.lits j l1).1 := by dsimp [pick]; split_ifs <;> exact (hvIdx _).2.1 _
    have h2 : pick l2 ∈ V (Φ.lits j l2).1 := by dsimp [pick]; split_ifs <;> exact (hvIdx _).2.1 _
    rw [heq] at h1; exact Finset.disjoint_left.mp (hdisj_V _ _ (Φ.distinct j l1 l2 hne)) h1 h2
  have hpick_ge : ∀ l : Fin 3, 1 / (8 * (Φ.p : K)) ≤ wB (pick l) * g (pick l) (Φ.vIdx j) := by
    intro l; let i := (Φ.lits j l).1
    have hfal := hunsat l; have hco := (hvIdx i).2.2.2; have hcl := (hg_ineq (pick l)).2.2.2.2 j l
    cases hσ : σ i
    · have hpol : (Φ.lits j l).2 = true := by
        have hσ' : σ (Φ.lits j l).1 = false := hσ
        revert hfal; rw [hσ']; cases (Φ.lits j l).2 <;> decide
      have hpk : pick l = vIdx3 i 1 := by simp [pick, i, hσ]
      simp only [hσ, Bool.false_eq_true, ↓reduceIte] at hco
      simp only [hpol, ↓reduceIte, hpk] at hcl
      have hgv : g (vIdx3 i 1) (Φ.uIdx i) ≤ g (vIdx3 i 1) (Φ.vIdx j) := by rcases hco.2.1 with ⟨_, _⟩; linarith
      rw [hpk, ← (hαμ i).2.1]; exact mul_le_mul_of_nonneg_left hgv (hwB_nn _)
    · have hpol : (Φ.lits j l).2 = false := by
        have hσ' : σ (Φ.lits j l).1 = true := hσ
        revert hfal; rw [hσ']; cases (Φ.lits j l).2 <;> decide
      have hpk : pick l = vIdx3 i 0 := by simp [pick, i, hσ]
      simp only [hσ, ↓reduceIte] at hco
      simp only [hpol, Bool.false_eq_true, ↓reduceIte, hpk] at hcl
      have hgv : g (vIdx3 i 0) (Φ.uIdx i) ≤ g (vIdx3 i 0) (Φ.vIdx j) := by rcases hco.1 with ⟨_, _⟩; linarith
      rw [hpk, ← (hαμ i).1]; exact mul_le_mul_of_nonneg_left hgv (hwB_nn _)
  have hbv_eq : ∑ a, wB a * g a (Φ.vIdx j) = 5 / (16 * (Φ.p : K)) := by
    have := congrFun hwB_eq (Φ.vIdx j)
    simpa [hBv j, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
  have hsum3 : 3 * (1 / (8 * (Φ.p : K))) ≤ 5 / (16 * (Φ.p : K)) := by
    rw [← hbv_eq]
    calc 3 * (1 / (8 * (Φ.p : K))) = ∑ _l : Fin 3, (1 / (8 * (Φ.p : K))) := by simp
      _ ≤ ∑ l : Fin 3, wB (pick l) * g (pick l) (Φ.vIdx j) := Finset.sum_le_sum fun l _ => hpick_ge l
      _ = ∑ a ∈ Finset.univ.image pick, wB a * g a (Φ.vIdx j) :=
          (Finset.sum_image (f := fun a => wB a * g a (Φ.vIdx j)) fun _ _ _ _ h => hpick_inj h).symm
      _ ≤ ∑ a, wB a * g a (Φ.vIdx j) :=
          Finset.sum_le_univ_sum_of_nonneg fun a => mul_nonneg (hwB_nn a) (hg_nn a (Φ.vIdx j))
  have h16p : (0 : K) < 16 * (Φ.p : K) := by linarith
  have h65 : (6 : K) / (16 * (Φ.p : K)) ≤ 5 / (16 * (Φ.p : K)) := by
    have : 3 * (1 / (8 * (Φ.p : K))) = 6 / (16 * (Φ.p : K)) := by field_simp [hp_pos.ne']; ring
    linarith
  have : (6 : K) ≤ 5 := (div_le_div_iff_of_pos_right h16p).mp h65
  linarith

-- Vertex indices for the converse simplex `thm4ConverseGVec`: origin, clause rays, and variable triples.
private def thm4V0Idx (Φ : ThreeSATInstance) : Fin (Φ.dim + 1) :=
  ⟨0, by unfold ThreeSATInstance.dim; omega⟩

private def thm4VHIdx (Φ : ThreeSATInstance) (j : Fin Φ.q) : Fin (Φ.dim + 1) :=
  ⟨1 + j.val, by unfold ThreeSATInstance.dim; omega⟩

private def thm4VGIdx (Φ : ThreeSATInstance) (i : Fin Φ.p) (k : Fin 3) : Fin (Φ.dim + 1) :=
  ⟨1 + Φ.q + 3 * i.val + k.val, by unfold ThreeSATInstance.dim; omega⟩

-- Computable converse simplex vertices `gVec` (`μ = 5/8`, `λ_j = 5 * max(q, 1)`), no `Classical`.
private def thm4ConverseGVec (Φ : ThreeSATInstance) (K : Type*) [Field K]
    (σ : Fin Φ.p → Bool) (idx : Fin (Φ.dim + 1)) (col : Fin Φ.dim) : K :=
  let M : K := (Φ.vBound : K)
  if idx.val = 0 then 0
  else if idx.val < 1 + Φ.q then
    if col.val = 3 * Φ.p + (idx.val - 1) then M else 0
  else
    let rem := idx.val - (1 + Φ.q)
    if hi : rem / 3 < Φ.p then
      let i : Fin Φ.p := ⟨rem / 3, hi⟩
      let kVal := rem % 3
      if kVal = 0 then
        if col.val = i.val then if σ i then 5 / 8 else 0
        else if col.val = Φ.p + i.val then 0
        else if col.val = 2 * Φ.p + i.val then 5 / 8
        else if h3 : 3 * Φ.p ≤ col.val then
          let j : Fin Φ.q := ⟨col.val - 3 * Φ.p, by have := col.isLt; unfold ThreeSATInstance.dim at *; omega⟩
          if σ i = true ∧ ∃ a : Fin 3, Φ.lits j a = (i, false) then 5 / 8 else 0
        else 0
      else if kVal = 1 then
        if col.val = i.val then if σ i then 5 / 8 else 0
        else if col.val = Φ.p + i.val then 5 / 8
        else if col.val = 2 * Φ.p + i.val then 5 / 8
        else if h3 : 3 * Φ.p ≤ col.val then
          let j : Fin Φ.q := ⟨col.val - 3 * Φ.p, by have := col.isLt; unfold ThreeSATInstance.dim at *; omega⟩
          if σ i = false ∧ ∃ a : Fin 3, Φ.lits j a = (i, true) then 5 / 8 else 0
        else 0
      else
        if col.val = i.val then if σ i then 0 else 5 / 8
        else if col.val = Φ.p + i.val then 5 / 16
        else if col.val = 2 * Φ.p + i.val then 5 / 8
        else 0
    else 0

-- Coordinate evaluation of `thm4ConverseGVec` without `split_ifs` blowup.
omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem thm4ConverseGVec_eval (Φ : ThreeSATInstance) (σ : Fin Φ.p → Bool) :
    (∀ col, thm4ConverseGVec Φ K σ (thm4V0Idx Φ) col = 0) ∧
    (∀ j col, thm4ConverseGVec Φ K σ (thm4VHIdx Φ j) col = if col = Φ.vIdx j then (Φ.vBound : K) else 0) ∧
    (∀ i k i', thm4ConverseGVec Φ K σ (thm4VGIdx Φ i k) (Φ.sIdx i') =
      if i' = i then
        match k with | 0 => if σ i then 5 / 8 else 0 | 1 => if σ i then 5 / 8 else 0
                     | 2 => if σ i then 0 else 5 / 8
      else 0) ∧
    (∀ i k i', thm4ConverseGVec Φ K σ (thm4VGIdx Φ i k) (Φ.tIdx i') =
      if i' = i then match k with | 0 => 0 | 1 => 5 / 8 | 2 => 5 / 16 else 0) ∧
    (∀ i k i', thm4ConverseGVec Φ K σ (thm4VGIdx Φ i k) (Φ.uIdx i') = if i' = i then 5 / 8 else 0) ∧
    (∀ i k j, thm4ConverseGVec Φ K σ (thm4VGIdx Φ i k) (Φ.vIdx j) =
      match k with
      | 0 => if σ i = true ∧ ∃ a : Fin 3, Φ.lits j a = (i, false) then 5 / 8 else 0
      | 1 => if σ i = false ∧ ∃ a : Fin 3, Φ.lits j a = (i, true) then 5 / 8 else 0
      | 2 => 0) := by
  have hidx (i : Fin Φ.p) (k : Fin 3) :
      1 + Φ.q + 3 * i.val + k.val ≠ 0 ∧ ¬ (1 + Φ.q + 3 * i.val + k.val < 1 + Φ.q) ∧
      1 + Φ.q + 3 * i.val + k.val - (1 + Φ.q) = 3 * i.val + k.val ∧
      (3 * i.val + k.val) / 3 = i.val ∧ (3 * i.val + k.val) % 3 = k.val := by
    have := k.isLt; exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  refine ⟨fun col => by simp [thm4ConverseGVec, thm4V0Idx],
    fun j col => by
      simp only [Fin.ext_iff]; dsimp only [thm4ConverseGVec, thm4VHIdx, ThreeSATInstance.vIdx]
      have := j.isLt
      simp only [show 1 + j.val ≠ 0 by omega, show 1 + j.val < 1 + Φ.q by omega,
        show 1 + j.val - 1 = j.val by omega, ↓reduceIte]; rfl,
    fun i k i' => ?_, fun i k i' => ?_, fun i k i' => ?_, fun i k j => ?_⟩
  · have := i.isLt; have := i'.isLt; rcases hidx i k with ⟨h0, h1, h2, h3, h4⟩; rcases k with ⟨k, hk⟩
    dsimp only [thm4ConverseGVec, thm4VGIdx, ThreeSATInstance.sIdx]
    simp only [h0, h1, h2, h3, h4, i.isLt, ↓reduceIte, ↓reduceDIte, Fin.eta]
    interval_cases k <;> (
      by_cases h : i' = i
      · subst h; simp
      · have hne : i'.val ≠ i.val := fun hv => h (Fin.ext hv)
        simp [h, hne, show i'.val ≠ Φ.p + i.val by omega,
          show i'.val ≠ 2 * Φ.p + i.val by omega, show ¬ (3 * Φ.p ≤ i'.val) by omega])
  · have := i.isLt; have := i'.isLt; have := Φ.hp; rcases hidx i k with ⟨h0, h1, h2, h3, h4⟩; rcases k with ⟨k, hk⟩
    dsimp only [thm4ConverseGVec, thm4VGIdx, ThreeSATInstance.tIdx]
    simp only [h0, h1, h2, h3, h4, i.isLt, ↓reduceIte, ↓reduceDIte, Fin.eta]
    interval_cases k <;> (
      by_cases h : i' = i
      · subst h; simp [show Φ.p ≠ 0 by omega]
      · have hne : i'.val ≠ i.val := fun hv => h (Fin.ext hv)
        simp [h, hne, show Φ.p + i'.val ≠ i.val by omega,
          show Φ.p + i'.val ≠ 2 * Φ.p + i.val by omega, show ¬ (3 * Φ.p ≤ Φ.p + i'.val) by omega])
  · have := i.isLt; have := i'.isLt; have := Φ.hp; rcases hidx i k with ⟨h0, h1, h2, h3, h4⟩; rcases k with ⟨k, hk⟩
    dsimp only [thm4ConverseGVec, thm4VGIdx, ThreeSATInstance.uIdx]
    simp only [h0, h1, h2, h3, h4, i.isLt, ↓reduceIte, ↓reduceDIte, Fin.eta]
    interval_cases k <;> (
      by_cases h : i' = i
      · subst h; simp [show Φ.p ≠ 0 by omega]
      · have hne : i'.val ≠ i.val := fun hv => h (Fin.ext hv)
        simp [h, hne, show 2 * Φ.p + i'.val ≠ i.val by omega, show 2 * Φ.p + i'.val ≠ Φ.p + i.val by omega,
          show ¬ (3 * Φ.p ≤ 2 * Φ.p + i'.val) by omega])
  · have := i.isLt; have := j.isLt; rcases hidx i k with ⟨h0, h1, h2, h3, h4⟩; rcases k with ⟨k, hk⟩
    dsimp only [thm4ConverseGVec, thm4VGIdx, ThreeSATInstance.vIdx]
    simp only [h0, h1, h2, h3, h4, i.isLt, show 3 * Φ.p + j.val ≠ i.val by omega,
      show 3 * Φ.p + j.val ≠ Φ.p + i.val by omega, show 3 * Φ.p + j.val ≠ 2 * Φ.p + i.val by omega,
      show 3 * Φ.p ≤ 3 * Φ.p + j.val by omega, show 3 * Φ.p + j.val - 3 * Φ.p = j.val by omega,
      ↓reduceIte, ↓reduceDIte, Fin.eta]
    interval_cases k <;> simp

-- Every vertex of `thm4ConverseGVec Φ K σ` lies in `polyhedron (thm4A Φ K) (thm4b Φ K)`.
private theorem thm4ConverseGVec_mem (Φ : ThreeSATInstance) (σ : Fin Φ.p → Bool)
    (idx : Fin (Φ.dim + 1)) :
    thm4ConverseGVec Φ K σ idx ∈ polyhedron (thm4A Φ K) (thm4b Φ K) := by
  have hM_ge5 : (5 : K) ≤ (Φ.vBound : K) := by
    have : 5 ≤ Φ.vBound := by unfold ThreeSATInstance.vBound; omega
    exact_mod_cast this
  rcases thm4ConverseGVec_eval (K := K) Φ σ with ⟨hg_v0, hg_vH, hg_vG_s, hg_vG_t, hg_vG_u, hg_vG_v⟩
  rw [mem_thm4Polyhedron_iff]
  by_cases h0i : idx.val = 0
  · rw [(Fin.ext h0i : idx = thm4V0Idx Φ)]
    refine ⟨fun _ => by simp [hg_v0], fun _ => by simp [hg_v0], fun _ => by simp [hg_v0],
      fun _ => by simp [hg_v0], fun j a => by cases (Φ.lits j a).2 <;> simp [hg_v0]⟩
  · by_cases hHi : idx.val < 1 + Φ.q
    · let j0 : Fin Φ.q := ⟨idx.val - 1, by omega⟩
      rw [(Fin.ext (by dsimp [thm4VHIdx, j0]; omega) : idx = thm4VHIdx Φ j0)]
      have hlt0 (c : Fin Φ.dim) (hc : c.val < 3 * Φ.p) : thm4ConverseGVec Φ K σ (thm4VHIdx Φ j0) c = 0 := by
        have hne : c ≠ Φ.vIdx j0 := fun h => by
          have := congrArg Fin.val h; dsimp [ThreeSATInstance.vIdx] at this; omega
        simp only [hg_vH, hne, ↓reduceIte]
      have hs0 (i : Fin Φ.p) := hlt0 (Φ.sIdx i) (by have := i.isLt; dsimp [ThreeSATInstance.sIdx]; omega)
      have ht0 (i : Fin Φ.p) := hlt0 (Φ.tIdx i) (by have := i.isLt; dsimp [ThreeSATInstance.tIdx]; omega)
      have hu0 (i : Fin Φ.p) := hlt0 (Φ.uIdx i) (by have := i.isLt; dsimp [ThreeSATInstance.uIdx]; omega)
      refine ⟨fun _ => by simp [hs0, hu0], fun _ => by simp [ht0, hu0], fun _ => by simp [hu0],
        fun j => by rw [hg_vH]; split_ifs <;> exact ⟨by linarith, by linarith⟩, fun j a => ?_⟩
      cases (Φ.lits j a).2
      · simp only [Bool.false_eq_true, ↓reduceIte, hs0, ht0, hg_vH]; split_ifs <;> linarith
      · simp only [↓reduceIte, hs0, ht0, hu0, hg_vH]; split_ifs <;> linarith
    · have hlt : idx.val < 3 * Φ.p + Φ.q + 1 := idx.isLt; let rem := idx.val - (1 + Φ.q)
      obtain ⟨i0, hi0⟩ : ∃ i0 : Fin Φ.p, i0.val = rem / 3 := ⟨⟨rem / 3, by omega⟩, rfl⟩
      obtain ⟨k0, hk0⟩ : ∃ k0 : Fin 3, k0.val = rem % 3 := ⟨⟨rem % 3, Nat.mod_lt _ (by decide)⟩, rfl⟩
      rw [(Fin.ext (by dsimp [thm4VGIdx, rem]; omega) : idx = thm4VGIdx Φ i0 k0)]
      refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun j => ?_, fun j a => ?_⟩
      · rw [hg_vG_s, hg_vG_u]; by_cases h : i = i0
        · subst h; simp only [↓reduceIte]; rcases k0 with ⟨k0, hk⟩; interval_cases k0 <;> cases σ i <;> norm_num
        · simp [h]
      · rw [hg_vG_t, hg_vG_u]; by_cases h : i = i0
        · subst h; simp only [↓reduceIte]; rcases k0 with ⟨k0, hk⟩; interval_cases k0 <;> norm_num
        · simp [h]
      · rw [hg_vG_u]; by_cases h : i = i0; · subst h; simp only [↓reduceIte]; norm_num
        · simp [h]
      · rw [hg_vG_v]; rcases k0 with ⟨k0, hk⟩
        interval_cases k0 <;> (try split_ifs) <;> exact ⟨by norm_num, by linarith⟩
      · cases hpol : (Φ.lits j a).2
        · simp only [Bool.false_eq_true, ↓reduceIte, hg_vG_s, hg_vG_t, hg_vG_v]
          by_cases h : (Φ.lits j a).1 = i0
          · have hhas : ∃ a' : Fin 3, Φ.lits j a' = (i0, false) := ⟨a, Prod.ext h hpol⟩
            simp only [h, ↓reduceIte]; rcases k0 with ⟨k0, hk⟩; interval_cases k0
            · cases σ i0; · norm_num
              · simp only [hhas, and_self, ↓reduceIte]; norm_num
            · cases σ i0 <;> (simp only [true_and, Bool.false_eq_true, Bool.true_eq_false, false_and, ↓reduceIte]
                              try split_ifs) <;> norm_num
            · cases σ i0 <;> norm_num
          · simp only [h, ↓reduceIte]; rcases k0 with ⟨k0, hk⟩; interval_cases k0 <;> (try split_ifs) <;> norm_num
        · simp only [↓reduceIte, hg_vG_s, hg_vG_t, hg_vG_u, hg_vG_v]
          by_cases h : (Φ.lits j a).1 = i0
          · have hhas : ∃ a' : Fin 3, Φ.lits j a' = (i0, true) := ⟨a, Prod.ext h hpol⟩
            simp only [h, ↓reduceIte]; rcases k0 with ⟨k0, hk⟩; interval_cases k0
            · cases σ i0 <;> (simp only [true_and, Bool.false_eq_true, false_and, ↓reduceIte]
                              try split_ifs) <;> norm_num
            · cases σ i0
              · simp only [hhas, and_self, Bool.false_eq_true, ↓reduceIte]; norm_num
              · simp only [Bool.true_eq_false, false_and, ↓reduceIte]; norm_num
            · cases σ i0 <;> norm_num
          · simp only [h, ↓reduceIte]; rcases k0 with ⟨k0, hk⟩; interval_cases k0 <;> (try split_ifs) <;> norm_num

/-- **Vavasis (2009) Theorem 4 Converse Direction (Bounded Polytope Repair):** Any satisfying
assignment `σ` of `Φ` constructs an explicit bounded intermediate simplex `T = conv(g)` with
`μ = 5 / 8` and `λ_j = 5 * max(q, 1)` inside `P_Φ` covering `S_Φ`. -/
theorem vavasis_theorem4_converse (Φ : ThreeSATInstance) (hsat : Φ.Satisfiable) :
    HasIntermediateSimplex (thm4A Φ K) (thm4b Φ K) (thm4S Φ K) := by
  classical
  rcases hsat with ⟨σ, hσ⟩
  rcases thm4S_eval (K := K) Φ with ⟨h0, hBs, hBt, hBu, hBv, hH, _, _, _, _⟩
  let M : K := (Φ.vBound : K)
  have hM_ge5 : (5 : K) ≤ M := by
    have : 5 ≤ Φ.vBound := by unfold ThreeSATInstance.vBound; omega
    dsimp [M]; exact_mod_cast this
  have hM_pos : 0 < M := by linarith
  have hq_le_M : (Φ.q : K) / M ≤ 1 / 5 := by
    have hq5 : (5 * Φ.q : ℕ) ≤ Φ.vBound := by unfold ThreeSATInstance.vBound; omega
    have hq5K : 5 * (Φ.q : K) ≤ M := by dsimp [M]; exact_mod_cast hq5
    rw [div_le_div_iff₀ hM_pos (by norm_num : (0 : K) < 5)]; linarith
  rcases thm4ConverseGVec_eval (K := K) Φ σ with ⟨hg_v0, hg_vH, hg_vG_s, hg_vG_t, hg_vG_u, hg_vG_v⟩
  have hgP : ∀ idx : Fin (Φ.dim + 1),
      thm4ConverseGVec Φ K σ idx ∈ polyhedron (thm4A Φ K) (thm4b Φ K) :=
    thm4ConverseGVec_mem Φ σ
  -- 2. Convex-combination assembly helper over `thm4V0Idx`, `thm4VHIdx`, `thm4VGIdx`.
  have mem_conv (x : Fin Φ.dim → K) (wH : Fin Φ.q → K) (wG : Fin Φ.p → Fin 3 → K)
      (hwH : ∀ j, 0 ≤ wH j) (hwG : ∀ i k, 0 ≤ wG i k)
      (hsum_le : (∑ j : Fin Φ.q, wH j) + ∑ i : Fin Φ.p, ∑ k : Fin 3, wG i k ≤ 1)
      (hs_ok : ∀ i, ∑ k : Fin 3, wG i k * thm4ConverseGVec Φ K σ (thm4VGIdx Φ i k) (Φ.sIdx i) =
        x (Φ.sIdx i))
      (ht_ok : ∀ i, ∑ k : Fin 3, wG i k * thm4ConverseGVec Φ K σ (thm4VGIdx Φ i k) (Φ.tIdx i) =
        x (Φ.tIdx i))
      (hu_ok : ∀ i, ∑ k : Fin 3, wG i k * thm4ConverseGVec Φ K σ (thm4VGIdx Φ i k) (Φ.uIdx i) =
        x (Φ.uIdx i))
      (hv_ok : ∀ j, wH j * M +
        ∑ i : Fin Φ.p, ∑ k : Fin 3, wG i k * thm4ConverseGVec Φ K σ (thm4VGIdx Φ i k) (Φ.vIdx j) =
        x (Φ.vIdx j)) : x ∈ convexHull K (Set.range (thm4ConverseGVec Φ K σ)) := by
    rw [mem_convexHull_range_iff]
    let slack : K := 1 - ((∑ j : Fin Φ.q, wH j) + ∑ i : Fin Φ.p, ∑ k : Fin 3, wG i k)
    let w : Fin (Φ.dim + 1) → K := fun idx =>
      if h0 : idx.val = 0 then slack
      else if h1 : idx.val < 1 + Φ.q then wH ⟨idx.val - 1, by omega⟩
      else
        let rem := idx.val - (1 + Φ.q)
        if h2 : rem / 3 < Φ.p then wG ⟨rem / 3, h2⟩ ⟨rem % 3, Nat.mod_lt _ (by decide)⟩ else 0
    have hw_v0 : w (thm4V0Idx Φ) = slack := by simp [w, thm4V0Idx]
    have hw_vH : ∀ j, w (thm4VHIdx Φ j) = wH j := fun j => by simp [w, thm4VHIdx, j.isLt]
    have hw_vG : ∀ i k, w (thm4VGIdx Φ i k) = wG i k := fun i k => by
      have hrem : 1 + Φ.q + 3 * i.val + k.val - (1 + Φ.q) = 3 * i.val + k.val := by omega
      have hdiv : (3 * i.val + k.val) / 3 = i.val := by have := k.isLt; omega
      have hmod : (3 * i.val + k.val) % 3 = k.val := by have := k.isLt; omega
      dsimp only [w, thm4VGIdx]
      simp only [show 1 + Φ.q + 3 * i.val + k.val ≠ 0 by omega,
        show ¬ (1 + Φ.q + 3 * i.val + k.val < 1 + Φ.q) by omega, hrem, hdiv, hmod, i.isLt,
        ↓reduceDIte, Fin.eta]
    have sum_part (f : Fin (Φ.dim + 1) → K) :
        ∑ idx : Fin (Φ.dim + 1), f idx =
          f (thm4V0Idx Φ) + (∑ j : Fin Φ.q, f (thm4VHIdx Φ j)) +
            ∑ i : Fin Φ.p, ∑ k : Fin 3, f (thm4VGIdx Φ i k) := by
      let S1 := Finset.univ.image (thm4VHIdx Φ)
      let S2 := (Finset.univ ×ˢ (Finset.univ : Finset (Fin 3))).image (fun ik => thm4VGIdx Φ ik.1 ik.2)
      have hvH_inj : Function.Injective (thm4VHIdx Φ) := fun j1 j2 h => Fin.ext (by
        have := congrArg Fin.val h; dsimp [thm4VHIdx] at this; omega)
      have hvG_inj : Function.Injective (fun ik : Fin Φ.p × Fin 3 => thm4VGIdx Φ ik.1 ik.2) := by
        rintro ⟨i1, k1⟩ ⟨i2, k2⟩ h
        have hv : 1 + Φ.q + 3 * i1.val + k1.val = 1 + Φ.q + 3 * i2.val + k2.val := congrArg Fin.val h
        have hk1 := k1.isLt; have hk2 := k2.isLt
        have hi : i1.val = i2.val := by omega
        have hk : k1.val = k2.val := by omega
        exact Prod.ext (Fin.ext hi) (Fin.ext hk)
      have hdisj12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun a ha1 ha2 => by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha1
        obtain ⟨⟨i, k⟩, _, heq⟩ := Finset.mem_image.mp ha2
        have hv := congrArg Fin.val heq; have := j.isLt; dsimp [thm4VHIdx, thm4VGIdx] at hv; omega
      have h0_not : thm4V0Idx Φ ∉ S1 ∪ S2 := by
        simp only [Finset.mem_union, S1, S2, Finset.mem_image, Finset.mem_univ, Finset.mem_product,
          true_and, Fin.ext_iff, thm4V0Idx, thm4VHIdx, thm4VGIdx, not_or, not_exists]
        exact ⟨fun _ => by omega, fun _ => by omega⟩
      have huniv : Finset.univ = insert (thm4V0Idx Φ) (S1 ∪ S2) := by
        ext idx; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, S1, S2,
          Finset.mem_image, Finset.mem_product, true_and, true_iff]
        by_cases h0i : idx.val = 0
        · exact Or.inl (Fin.ext h0i)
        · by_cases h1i : idx.val < 1 + Φ.q
          · exact Or.inr (Or.inl ⟨⟨idx.val - 1, by omega⟩, Fin.ext (by dsimp [thm4VHIdx]; omega)⟩)
          · have hlt : idx.val < 3 * Φ.p + Φ.q + 1 := idx.isLt
            let rem := idx.val - (1 + Φ.q)
            exact Or.inr (Or.inr ⟨(⟨rem / 3, by omega⟩, ⟨rem % 3, Nat.mod_lt _ (by decide)⟩),
              Fin.ext (by dsimp [thm4VGIdx, rem]; omega)⟩)
      rw [huniv, Finset.sum_insert h0_not, Finset.sum_union hdisj12,
        Finset.sum_image (fun _ _ _ _ h => hvH_inj h),
        Finset.sum_image (fun _ _ _ _ h => hvG_inj h), Finset.sum_product]; ring
    refine ⟨w, fun idx => by dsimp [w]; split_ifs <;> [linarith; exact hwH _; exact hwG _ _; exact le_refl 0],
      by rw [sum_part, hw_v0]; simp only [hw_vH, hw_vG, slack]; ring, ?_⟩
    ext col; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [sum_part, hw_v0, hg_v0, mul_zero, zero_add]; simp only [hw_vH, hw_vG]
    have hH0 (c : Fin Φ.dim) (hc : c.val < 3 * Φ.p) :
        ∑ j : Fin Φ.q, wH j * thm4ConverseGVec Φ K σ (thm4VHIdx Φ j) c = 0 :=
      Finset.sum_eq_zero fun j _ => by
        rw [hg_vH]; simp [show c ≠ Φ.vIdx j from fun h => by
          have := congrArg Fin.val h; dsimp [ThreeSATInstance.vIdx] at this; omega]
    rcases fin_dim_cases Φ col with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩
    · rw [hH0 (Φ.sIdx i) (by have := i.isLt; dsimp [ThreeSATInstance.sIdx]; omega), zero_add,
        Finset.sum_eq_single i]
      · exact hs_ok i
      · intro i' _ hi'; exact Finset.sum_eq_zero fun k _ => by simp [hg_vG_s, Ne.symm hi']
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · rw [hH0 (Φ.tIdx i) (by have := i.isLt; dsimp [ThreeSATInstance.tIdx]; omega), zero_add,
        Finset.sum_eq_single i]
      · exact ht_ok i
      · intro i' _ hi'; exact Finset.sum_eq_zero fun k _ => by simp [hg_vG_t, Ne.symm hi']
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · rw [hH0 (Φ.uIdx i) (by have := i.isLt; dsimp [ThreeSATInstance.uIdx]; omega), zero_add,
        Finset.sum_eq_single i]
      · exact hu_ok i
      · intro i' _ hi'; exact Finset.sum_eq_zero fun k _ => by simp [hg_vG_u, Ne.symm hi']
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · have hHj : ∑ j' : Fin Φ.q, wH j' * thm4ConverseGVec Φ K σ (thm4VHIdx Φ j') (Φ.vIdx j) = wH j * M := by
        rw [Finset.sum_eq_single j]
        · simp [hg_vH, M]
        · intro j' _ hj'
          have hne : Φ.vIdx j ≠ Φ.vIdx j' := fun heq => hj' (Fin.ext (by
            have := congrArg Fin.val heq; simp [ThreeSATInstance.vIdx] at this; omega))
          simp [hg_vH, hne]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      rw [hHj]; exact hv_ok j
  -- 3. Cover every `r : Fin Φ.mPts`.
  have cover_rblock (rPt : Fin Φ.mPts) (i0 : Fin Φ.p) (a0 a1 a2 : K)
      (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (hasum : a0 + a1 + a2 = 4 / 5)
      (sVal tVal uVal : K)
      (hs_r : ∀ i, thm4S Φ K rPt (Φ.sIdx i) = if i = i0 then sVal else 0)
      (ht_r : ∀ i, thm4S Φ K rPt (Φ.tIdx i) = if i = i0 then tVal else 0)
      (hu_r : ∀ i, thm4S Φ K rPt (Φ.uIdx i) = if i = i0 then uVal else 0)
      (hv_r : ∀ j, thm4S Φ K rPt (Φ.vIdx j) = 1)
      (hs_ok : a0 * thm4ConverseGVec Φ K σ (thm4VGIdx Φ i0 0) (Φ.sIdx i0) +
        a1 * thm4ConverseGVec Φ K σ (thm4VGIdx Φ i0 1) (Φ.sIdx i0) +
        a2 * thm4ConverseGVec Φ K σ (thm4VGIdx Φ i0 2) (Φ.sIdx i0) = sVal)
      (ht_ok : a0 * thm4ConverseGVec Φ K σ (thm4VGIdx Φ i0 0) (Φ.tIdx i0) +
        a1 * thm4ConverseGVec Φ K σ (thm4VGIdx Φ i0 1) (Φ.tIdx i0) +
        a2 * thm4ConverseGVec Φ K σ (thm4VGIdx Φ i0 2) (Φ.tIdx i0) = tVal)
      (hu_ok : a0 * thm4ConverseGVec Φ K σ (thm4VGIdx Φ i0 0) (Φ.uIdx i0) +
        a1 * thm4ConverseGVec Φ K σ (thm4VGIdx Φ i0 1) (Φ.uIdx i0) +
        a2 * thm4ConverseGVec Φ K σ (thm4VGIdx Φ i0 2) (Φ.uIdx i0) = uVal)
      (hv_le1 : ∀ j, a0 * thm4ConverseGVec Φ K σ (thm4VGIdx Φ i0 0) (Φ.vIdx j) +
        a1 * thm4ConverseGVec Φ K σ (thm4VGIdx Φ i0 1) (Φ.vIdx j) +
        a2 * thm4ConverseGVec Φ K σ (thm4VGIdx Φ i0 2) (Φ.vIdx j) ≤ 1) :
      thm4S Φ K rPt ∈ convexHull K (Set.range (thm4ConverseGVec Φ K σ)) := by
    let wG : Fin Φ.p → Fin 3 → K := fun i k => if i = i0 then ![a0, a1, a2] k else 0
    let cV (j : Fin Φ.q) : K := a0 * thm4ConverseGVec Φ K σ (thm4VGIdx Φ i0 0) (Φ.vIdx j) +
      a1 * thm4ConverseGVec Φ K σ (thm4VGIdx Φ i0 1) (Φ.vIdx j) +
      a2 * thm4ConverseGVec Φ K σ (thm4VGIdx Φ i0 2) (Φ.vIdx j)
    have hcV_nn : ∀ j, 0 ≤ cV j := fun j => by
      have h0' := (((mem_thm4Polyhedron_iff Φ _).mp (hgP (thm4VGIdx Φ i0 0))).2.2.2.1 j).1
      have h1' := (((mem_thm4Polyhedron_iff Φ _).mp (hgP (thm4VGIdx Φ i0 1))).2.2.2.1 j).1
      have h2' := (((mem_thm4Polyhedron_iff Φ _).mp (hgP (thm4VGIdx Φ i0 2))).2.2.2.1 j).1
      dsimp [cV]; nlinarith
    let wH : Fin Φ.q → K := fun j => (1 - cV j) / M
    refine mem_conv (thm4S Φ K rPt) wH wG
      (fun j => div_nonneg (sub_nonneg.mpr (hv_le1 j)) hM_pos.le)
      (fun i k => by dsimp [wG]; split_ifs <;> [fin_cases k <;> assumption; exact le_refl 0])
      ?_ ?_ ?_ ?_ ?_
    · have hsumG : ∑ i, ∑ k, wG i k = 4 / 5 := by
        rw [Finset.sum_eq_single i0]; · simp [wG, Fin.sum_univ_three, hasum]
        · intro i _ hi; simp [wG, hi]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      have hsumH : ∑ j, wH j ≤ (Φ.q : K) / M := calc
        ∑ j, (1 - cV j) / M ≤ ∑ _j : Fin Φ.q, (1 : K) / M :=
          Finset.sum_le_sum fun j _ => div_le_div_of_nonneg_right (by linarith [hcV_nn j]) hM_pos.le
        _ = (Φ.q : K) / M := by simp [div_eq_mul_inv]
      linarith
    · intro i; rw [hs_r]; by_cases h : i = i0; · subst h; simpa [wG, Fin.sum_univ_three] using hs_ok
      · simp [wG, h]
    · intro i; rw [ht_r]; by_cases h : i = i0; · subst h; simpa [wG, Fin.sum_univ_three] using ht_ok
      · simp [wG, h]
    · intro i; rw [hu_r]; by_cases h : i = i0; · subst h; simpa [wG, Fin.sum_univ_three] using hu_ok
      · simp [wG, h]
    · intro j
      have hsumG_v : ∑ i, ∑ k, wG i k * thm4ConverseGVec Φ K σ (thm4VGIdx Φ i k) (Φ.vIdx j) = cV j := by
        rw [Finset.sum_eq_single i0]; · simp [wG, cV, Fin.sum_univ_three]
        · intro i _ hi; simp [wG, hi]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      rw [hsumG_v, hv_r j]; dsimp [wH]; field_simp [hM_pos.ne']; ring
  have hcov : ∀ r : Fin Φ.mPts, thm4S Φ K r ∈ convexHull K (Set.range (thm4ConverseGVec Φ K σ)) := by
    intro r
    rcases fin_mPts_cases Φ r with
      rfl | rfl | ⟨j0, rfl⟩ | ⟨i0, rfl⟩ | ⟨i0, rfl⟩ | ⟨i0, rfl⟩ | ⟨i0, rfl⟩
    · exact mem_conv _ (fun _ => 0) (fun _ _ => 0) (fun _ => le_refl 0) (fun _ _ => le_refl 0)
        (by simp) (fun _ => by simp [h0]) (fun _ => by simp [h0])
        (fun _ => by simp [h0]) (fun _ => by simp [h0])
    · have hp_pos : (0 : K) < (Φ.p : K) := Nat.cast_pos.mpr Φ.hp
      have hp_ge1 : (1 : K) ≤ (Φ.p : K) := by exact_mod_cast Φ.hp
      let wG : Fin Φ.p → Fin 3 → K := fun _ k =>
        match k with | 0 => 1 / (5 * (Φ.p : K)) | 1 => 1 / (5 * (Φ.p : K)) | 2 => 2 / (5 * (Φ.p : K))
      let cV (j : Fin Φ.q) : K :=
        ∑ i, ∑ k, wG i k * thm4ConverseGVec Φ K σ (thm4VGIdx Φ i k) (Φ.vIdx j)
      have hcV_nn : ∀ j, 0 ≤ cV j := fun j =>
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
          mul_nonneg (by fin_cases k <;> positivity)
            (((mem_thm4Polyhedron_iff Φ _).mp (hgP (thm4VGIdx Φ i k))).2.2.2.1 j).1
      have hcV_le : ∀ j, cV j ≤ 5 / (16 * (Φ.p : K)) := by
        intro j; obtain ⟨aSat, haSat⟩ := hσ j
        have hterm_i (i : Fin Φ.p) :
            ∑ k, wG i k * thm4ConverseGVec Φ K σ (thm4VGIdx Φ i k) (Φ.vIdx j) =
            if ∃ a : Fin 3, (Φ.lits j a).1 = i ∧ σ i ≠ (Φ.lits j a).2 then 1 / (8 * (Φ.p : K)) else 0 := by
          rw [Fin.sum_univ_three]; simp only [wG, hg_vG_v, mul_zero, add_zero]
          have hiff (b : Bool) : (∃ a : Fin 3, Φ.lits j a = (i, !b)) ↔
              ∃ a : Fin 3, (Φ.lits j a).1 = i ∧ b ≠ (Φ.lits j a).2 :=
            ⟨fun ⟨a, ha⟩ => ⟨a, by simp [ha]⟩,
             fun ⟨a, h1, h2⟩ => ⟨a, Prod.ext h1 (by cases b <;> cases hb : (Φ.lits j a).2 <;> simp [hb] at h2 ⊢)⟩⟩
          cases hσi : σ i
          · simp only [Bool.false_eq_true, false_and, ↓reduceIte, mul_zero, zero_add, true_and]
            by_cases hh : ∃ a : Fin 3, Φ.lits j a = (i, true)
            · simp only [hh, (hiff false).mp hh, ↓reduceIte]; field_simp [hp_pos.ne']
            · simp only [hh, mt (hiff false).mpr hh, ↓reduceIte, mul_zero]
          · simp only [true_and, Bool.true_eq_false, false_and, ↓reduceIte, mul_zero, add_zero]
            by_cases hh : ∃ a : Fin 3, Φ.lits j a = (i, false)
            · simp only [hh, (hiff true).mp hh, ↓reduceIte]; field_simp [hp_pos.ne']
            · simp only [hh, mt (hiff true).mpr hh, ↓reduceIte, mul_zero]
        let falVars : Finset (Fin Φ.p) :=
          (Finset.univ.filter fun a : Fin 3 => a ≠ aSat).image (fun a => (Φ.lits j a).1)
        have hfal_card : falVars.card ≤ 2 := calc
          falVars.card ≤ (Finset.univ.filter fun a : Fin 3 => a ≠ aSat).card := Finset.card_image_le
          _ = 2 := by fin_cases aSat <;> decide
        have hcV_eq : cV j ≤ (falVars.card : K) * (1 / (8 * (Φ.p : K))) := by
          dsimp [cV]
          calc ∑ i, ∑ k, wG i k * thm4ConverseGVec Φ K σ (thm4VGIdx Φ i k) (Φ.vIdx j)
              ≤ ∑ _i ∈ falVars, (1 / (8 * (Φ.p : K))) := by
                rw [← Finset.sum_subset (Finset.subset_univ falVars)]
                · exact Finset.sum_le_sum fun i _ => by
                    rw [hterm_i i]; split_ifs <;> [exact le_refl _; positivity]
                · intro i _ hi_not; rw [hterm_i i]; split_ifs with hex
                  · exfalso; obtain ⟨a, ha1, ha2⟩ := hex
                    exact hi_not (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a,
                      fun h => by subst h; rw [ha1] at haSat; exact ha2 haSat⟩, ha1⟩)
                  · rfl
            _ = (falVars.card : K) * (1 / (8 * (Φ.p : K))) := by simp [nsmul_eq_mul]
        have hcardK : (falVars.card : K) ≤ 2 := by exact_mod_cast hfal_card
        have h8p : (0 : K) ≤ 1 / (8 * (Φ.p : K)) := by positivity
        have h2_le_5 : 2 * (1 / (8 * (Φ.p : K))) ≤ 5 / (16 * (Φ.p : K)) := by
          rw [show (2 : K) * (1 / (8 * (Φ.p : K))) = 4 / (16 * (Φ.p : K)) by
            field_simp [hp_pos.ne']; ring]
          exact div_le_div_of_nonneg_right (by norm_num) (by linarith)
        nlinarith
      let wH : Fin Φ.q → K := fun j => (5 / (16 * (Φ.p : K)) - cV j) / M
      refine mem_conv _ wH wG (fun j => div_nonneg (sub_nonneg.mpr (hcV_le j)) hM_pos.le)
        (fun _ k => by fin_cases k <;> positivity) ?_ ?_ ?_ ?_ ?_
      · have hsumG : ∑ i, ∑ k, wG i k = 4 / 5 := by
          have hi : ∀ i : Fin Φ.p, ∑ k, wG i k = 4 / (5 * (Φ.p : K)) := fun i => by
            rw [Fin.sum_univ_three]; dsimp [wG]; field_simp [hp_pos.ne']; ring
          simp only [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hp_pos.ne']
        have h516 : (5 : K) / (16 * (Φ.p : K)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        have hsumH : ∑ j, wH j ≤ (Φ.q : K) / M := calc
          ∑ j, (5 / (16 * (Φ.p : K)) - cV j) / M ≤ ∑ _j : Fin Φ.q, (1 : K) / M :=
            Finset.sum_le_sum fun j _ => div_le_div_of_nonneg_right (by linarith [hcV_nn j]) hM_pos.le
          _ = (Φ.q : K) / M := by simp [div_eq_mul_inv]
        linarith
      · intro i; rw [hBs i, Fin.sum_univ_three]; simp only [wG, hg_vG_s, ↓reduceIte]
        cases σ i <;> (simp only [Bool.false_eq_true, ↓reduceIte]; field_simp [hp_pos.ne']; ring)
      · intro i; rw [hBt i, Fin.sum_univ_three]; simp only [wG, hg_vG_t, ↓reduceIte]; field_simp [hp_pos.ne']; ring
      · intro i; rw [hBu i, Fin.sum_univ_three]; simp only [wG, hg_vG_u, ↓reduceIte]; field_simp [hp_pos.ne']; ring
      · intro j; rw [hBv j]; dsimp [wH, cV]; field_simp [hM_pos.ne']; ring
    · let wH : Fin Φ.q → K := fun j => if j = j0 then M⁻¹ else 0
      refine mem_conv _ wH (fun _ _ => 0) (fun j => by dsimp [wH]; split_ifs <;> positivity)
        (fun _ _ => le_refl 0) ?_ ?_ ?_ ?_ ?_
      · have hsumH : ∑ j, wH j = M⁻¹ := by
          rw [Finset.sum_eq_single j0]; · simp [wH]
          · intro j _ hj; simp [wH, hj]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        simp only [Finset.sum_const_zero, add_zero, hsumH]; exact inv_le_one_of_one_le₀ (by linarith)
      · intro i; simp [hH, Fin.ext_iff, ThreeSATInstance.sIdx, ThreeSATInstance.vIdx]; have := i.isLt; omega
      · intro i; simp [hH, Fin.ext_iff, ThreeSATInstance.tIdx, ThreeSATInstance.vIdx]; have := i.isLt; omega
      · intro i; simp [hH, Fin.ext_iff, ThreeSATInstance.uIdx, ThreeSATInstance.vIdx]; have := i.isLt; omega
      · intro j; simp only [zero_mul, Finset.sum_const_zero, add_zero, hH]; dsimp [wH]
        by_cases hj : j = j0; · subst hj; simp [inv_mul_cancel₀ hM_pos.ne']
        · have hne : j.val ≠ j0.val := fun h => hj (Fin.ext h)
          simp [hj, hne, Fin.ext_iff, ThreeSATInstance.vIdx]
    · rcases (thm4S_rblock_coords (K := K) Φ i0).1 with ⟨hs, ht, hu, hv⟩
      cases hσi : σ i0
      · exact cover_rblock _ i0 (2 / 5) (2 / 5) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          0 (1 / 4) (1 / 2) (fun i => by simp [hs]) ht hu hv
          (by simp [hg_vG_s, hσi]) (by simp [hg_vG_t]; norm_num) (by simp [hg_vG_u]; norm_num)
          (fun j => by simp only [hg_vG_v, hσi, Bool.false_eq_true, false_and, ↓reduceIte]; split_ifs <;> norm_num)
      · exact cover_rblock _ i0 0 0 (4 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          0 (1 / 4) (1 / 2) (fun i => by simp [hs]) ht hu hv
          (by simp [hg_vG_s, hσi]) (by simp [hg_vG_t]; norm_num) (by simp [hg_vG_u]; norm_num)
          (fun j => by simp [hg_vG_v])
    · rcases (thm4S_rblock_coords (K := K) Φ i0).2.1 with ⟨hs, ht, hu, hv⟩
      cases hσi : σ i0
      · exact cover_rblock _ i0 0 0 (4 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (1 / 2) (1 / 4) (1 / 2) hs ht hu hv (by simp [hg_vG_s, hσi]; norm_num)
          (by simp [hg_vG_t]; norm_num) (by simp [hg_vG_u]; norm_num) (fun j => by simp [hg_vG_v])
      · exact cover_rblock _ i0 (2 / 5) (2 / 5) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (1 / 2) (1 / 4) (1 / 2) hs ht hu hv (by simp [hg_vG_s, hσi]; norm_num)
          (by simp [hg_vG_t]; norm_num) (by simp [hg_vG_u]; norm_num)
          (fun j => by simp only [hg_vG_v, hσi, Bool.true_eq_false, false_and, ↓reduceIte]; split_ifs <;> norm_num)
    · rcases (thm4S_rblock_coords (K := K) Φ i0).2.2.1 with ⟨hs, ht, hu, hv⟩
      exact cover_rblock _ i0 (2 / 5) 0 (2 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (1 / 4) (1 / 8) (1 / 2) hs ht hu hv (by simp only [hg_vG_s, ↓reduceIte]; cases σ i0 <;> norm_num)
        (by simp [hg_vG_t]; norm_num) (by simp [hg_vG_u]; norm_num)
        (fun j => by simp only [hg_vG_v]; split_ifs <;> norm_num)
    · rcases (thm4S_rblock_coords (K := K) Φ i0).2.2.2 with ⟨hs, ht, hu, hv⟩
      exact cover_rblock _ i0 0 (2 / 5) (2 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (1 / 4) (3 / 8) (1 / 2) hs ht hu hv (by simp only [hg_vG_s, ↓reduceIte]; cases σ i0 <;> norm_num)
        (by simp [hg_vG_t]; norm_num) (by simp [hg_vG_u]; norm_num)
        (fun j => by simp only [hg_vG_v]; split_ifs <;> norm_num)
  exact ⟨thm4ConverseGVec Φ K σ,
    affineIndependent_of_covers_fullRank (thm4S Φ K) _ (thm4_simplexW0_rank Φ) hcov,
    hgP, hcov⟩

/-- **Vavasis (2009) Theorem 4 (`3-SAT ↔ BoundedIntermediateSimplex`):** Over any linearly ordered
field `K` (hence both `ℚ` and `ℝ`), `Φ` is satisfiable if and only if the bounded Theorem 4
instance `(thm4A Φ K, thm4b Φ K, thm4S Φ K)` admits an intermediate simplex. -/
theorem vavasis_theorem4_iff (Φ : ThreeSATInstance) :
    Φ.Satisfiable ↔ HasIntermediateSimplex (thm4A Φ K) (thm4b Φ K) (thm4S Φ K) :=
  ⟨vavasis_theorem4_converse Φ, vavasis_theorem4_forward Φ⟩

/-- The cleared integer-valued `EXACT NMF` matrix `16p · W₀ H₀` associated with a 3-SAT instance
`Φ`, coerced into any field `K`. -/
def thm4IntMatrix (Φ : ThreeSATInstance) (K : Type*) [Field K] :
    Matrix (Fin Φ.mPts) (Fin Φ.nIneq) K :=
  (16 * (Φ.p : K)) • (simplexW0 (thm4S Φ K) * simplexH0 (thm4A Φ K) (thm4b Φ K))

/-- **End-to-End Algebraic Chain (`3-SAT ↔ BoundedIntermediateSimplex ↔ EXACT NMF`):** For any
`ThreeSATInstance Φ` and any linearly ordered field `K`, `thm4IntMatrix Φ K` is a valid
rank-`(3p+q+1)` `ExactNMFInstance`, and `Φ.Satisfiable ↔ HasIntermediateSimplex ↔ HasExactNMF`. -/
theorem vavasis_threeSAT_iff_exactNMF (Φ : ThreeSATInstance) :
    ExactNMFInstance (thm4IntMatrix Φ K) (Φ.dim + 1) ∧
    (Φ.Satisfiable ↔ HasIntermediateSimplex (thm4A Φ K) (thm4b Φ K) (thm4S Φ K)) ∧
    (Φ.Satisfiable ↔ HasExactNMF (thm4IntMatrix Φ K) (Φ.dim + 1)) := by
  have hbis := thm4_boundedIntermediateSimplexInstance (K := K) Φ
  have hthm3 := vavasis_theorem3_repaired_iff (thm4A Φ K) (thm4b Φ K) (thm4S Φ K) hbis
  have hthm1 := vavasis_theorem1_p1_iff_exactNMF _ _ hthm3.1.1
  have h16p : (0 : K) < 16 * (Φ.p : K) := by
    have : (0 : K) < (Φ.p : K) := Nat.cast_pos.mpr Φ.hp; linarith
  have hinst : ExactNMFInstance (thm4IntMatrix Φ K) (Φ.dim + 1) :=
    (exactNMFInstance_smul_iff h16p).mpr hthm1.1
  have h4 := vavasis_theorem4_iff (K := K) Φ
  have hnmf_iff : Φ.Satisfiable ↔ HasExactNMF (thm4IntMatrix Φ K) (Φ.dim + 1) := by
    rw [thm4IntMatrix, hasExactNMF_smul_iff h16p]; exact h4.trans hthm3.2.2
  exact ⟨hinst, h4, hnmf_iff⟩

/-- **Rational and Real Equivalence on Vavasis Reduction Matrices:** `thm4IntMatrix Φ ℚ` has an
exact rank-`(3p+q+1)` nonnegative factorization over `ℚ` iff `thm4IntMatrix Φ ℝ` has one over `ℝ`
iff `Φ` is satisfiable. -/
theorem vavasis_threeSAT_exactNMF_rat_iff_real (Φ : ThreeSATInstance) :
    (HasExactNMF (thm4IntMatrix Φ ℚ) (Φ.dim + 1) ↔ Φ.Satisfiable) ∧
    (HasExactNMF (thm4IntMatrix Φ ℝ) (Φ.dim + 1) ↔ Φ.Satisfiable) ∧
    (HasExactNMF (thm4IntMatrix Φ ℚ) (Φ.dim + 1) ↔
      HasExactNMF (thm4IntMatrix Φ ℝ) (Φ.dim + 1)) := by
  have hQ := (vavasis_threeSAT_iff_exactNMF (K := ℚ) Φ).2.2
  have hR := (vavasis_threeSAT_iff_exactNMF (K := ℝ) Φ).2.2
  exact ⟨hQ.symm, hR.symm, hQ.symm.trans hR⟩

end Theorem4Proof

/-! ## Section 3: Exact `Nat` Matrix Builder `16p · W₀ H₀` and Polynomial Entry Bound -/

section RawIntegerMatrix

/-- Raw primitive-recursive literal `(varIdx, isPositive)`. -/
abbrev RawLit := Nat × Bool

/-- Raw primitive-recursive 3-literal clause `(l₀, (l₁, l₂))`. -/
abbrev RawClause3 := RawLit × (RawLit × RawLit)

/-- Raw primitive-recursive 3-SAT instance `(p, clauses)`. -/
abbrev Raw3SAT := Nat × List RawClause3

/-- Validity predicate for a `Raw3SAT` instance: `p ≥ 1`, all variable indices `< p`, and three
pairwise distinct variables per clause. -/
def Raw3SATValid (raw : Raw3SAT) : Prop :=
  1 ≤ raw.1 ∧ ∀ cl ∈ raw.2,
    cl.1.1 < raw.1 ∧ cl.2.1.1 < raw.1 ∧ cl.2.2.1 < raw.1 ∧
    cl.1.1 ≠ cl.2.1.1 ∧ cl.1.1 ≠ cl.2.2.1 ∧ cl.2.1.1 ≠ cl.2.2.1

/-- Convert a valid `Raw3SAT` instance into a typed `ThreeSATInstance`. -/
def Raw3SAT.toThreeSAT (raw : Raw3SAT) (h : Raw3SATValid raw) : ThreeSATInstance where
  p := raw.1
  hp := h.1
  q := raw.2.length
  lits := fun j a =>
    let cl := raw.2[j.val]'j.isLt
    have hcl := h.2 cl (List.getElem_mem j.isLt)
    match a with
    | 0 => (⟨cl.1.1, hcl.1⟩, cl.1.2)
    | 1 => (⟨cl.2.1.1, hcl.2.1⟩, cl.2.1.2)
    | 2 => (⟨cl.2.2.1, hcl.2.2.1⟩, cl.2.2.2)
  distinct := by
    intro j a b hab
    let cl := raw.2[j.val]'j.isLt
    have hcl := h.2 cl (List.getElem_mem j.isLt)
    match a, b with
    | 0, 0 | 1, 1 | 2, 2 => exact absurd rfl hab
    | 0, 1 => exact fun heq => hcl.2.2.2.1 (congrArg Fin.val heq)
    | 1, 0 => exact fun heq => hcl.2.2.2.1 (congrArg Fin.val heq).symm
    | 0, 2 => exact fun heq => hcl.2.2.2.2.1 (congrArg Fin.val heq)
    | 2, 0 => exact fun heq => hcl.2.2.2.2.1 (congrArg Fin.val heq).symm
    | 1, 2 => exact fun heq => hcl.2.2.2.2.2 (congrArg Fin.val heq)
    | 2, 1 => exact fun heq => hcl.2.2.2.2.2 (congrArg Fin.val heq).symm

/-- Exact `Nat` coordinate `(16p · S_Φ)_{r, s_i}` for row `r` and variable `i`. -/
def wIntS (p q r i : Nat) : Nat :=
  if r = 1 then 4
  else if r = 2 + q + p + i then 8 * p
  else if r = 2 + q + 2 * p + i then 4 * p
  else if r = 2 + q + 3 * p + i then 4 * p
  else 0

/-- Exact `Nat` coordinate `(16p · S_Φ)_{r, t_i}` for row `r` and variable `i`. -/
def wIntT (p q r i : Nat) : Nat :=
  if r = 1 then 4
  else if r = 2 + q + i then 4 * p
  else if r = 2 + q + p + i then 4 * p
  else if r = 2 + q + 2 * p + i then 2 * p
  else if r = 2 + q + 3 * p + i then 6 * p
  else 0

/-- Exact `Nat` coordinate `(16p · S_Φ)_{r, u_i}` for row `r` and variable `i`. -/
def wIntU (p q r i : Nat) : Nat :=
  if r = 1 then 8
  else if r = 2 + q + i then 8 * p
  else if r = 2 + q + p + i then 8 * p
  else if r = 2 + q + 2 * p + i then 8 * p
  else if r = 2 + q + 3 * p + i then 8 * p
  else 0

/-- Exact `Nat` coordinate `(16p · S_Φ)_{r, v_j}` for row `r` and clause `j`. -/
def wIntV (p q r j : Nat) : Nat :=
  if r = 1 then 5
  else if r = 2 + j then 16 * p
  else if 2 + q ≤ r then 16 * p
  else 0

/-- Extract the `a`-th literal (`a ∈ {0, 1, 2}`) of clause `j` from a `List RawClause3`. -/
def rawClauseLit (clauses : List RawClause3) (j a : Nat) : RawLit :=
  let cl := clauses.getD j ((0, false), ((0, false), (0, false)))
  if a = 0 then cl.1 else if a = 1 then cl.2.1 else cl.2.2

/-- Exact `Nat` entry `(16p · W₀ H₀)_{r, c}` for row `r` and column `c`. -/
def rawNMFEntry (p q : Nat) (clauses : List RawClause3) (r c : Nat) : Nat :=
  let vB := 5 * max q 1
  if c < p then wIntS p q r c
  else if c < 2 * p then wIntU p q r (c - p) - wIntS p q r (c - p)
  else if c < 3 * p then wIntT p q r (c - 2 * p)
  else if c < 4 * p then wIntU p q r (c - 3 * p) - wIntT p q r (c - 3 * p)
  else if c < 5 * p then wIntU p q r (c - 4 * p)
  else if c < 6 * p then 16 * p - wIntU p q r (c - 5 * p)
  else if c < 6 * p + q then wIntV p q r (c - 6 * p)
  else if c < 6 * p + 2 * q then 16 * p * vB - wIntV p q r (c - (6 * p + q))
  else
    let rem := c - (6 * p + 2 * q)
    let j := rem / 3
    let a := rem % 3
    let clLit := rawClauseLit clauses j a
    let i := clLit.1
    if clLit.2 then
      (wIntV p q r j + 2 * wIntS p q r i + wIntU p q r i) - 2 * wIntT p q r i
    else
      (wIntV p q r j + 2 * wIntT p q r i) - wIntS p q r i

/-- Strong polynomial entry-magnitude bound: every entry of `rawNMFEntry` is bounded by
`16 * p * (5 * max q 1 + 4)` (polynomial in `p` and `q`). -/
theorem rawNMFEntry_le (p q : Nat) (hp : 1 ≤ p) (clauses : List RawClause3) (r c : Nat) :
    rawNMFEntry p q clauses r c ≤ 16 * p * (5 * max q 1 + 4) := by
  have hS : ∀ i, wIntS p q r i ≤ 8 * p := fun i => by unfold wIntS; split_ifs <;> omega
  have hT : ∀ i, wIntT p q r i ≤ 6 * p := fun i => by unfold wIntT; split_ifs <;> omega
  have hU : ∀ i, wIntU p q r i ≤ 8 * p := fun i => by unfold wIntU; split_ifs <;> omega
  have hV : ∀ j, wIntV p q r j ≤ 16 * p := fun j => by unfold wIntV; split_ifs <;> omega
  have h16p_le : 16 * p * 5 ≤ 16 * p * (5 * max q 1) := Nat.mul_le_mul_left _ (by omega)
  unfold rawNMFEntry
  split_ifs
  · have := hS c; nlinarith
  · exact (Nat.sub_le _ _).trans (by have := hU (c - p); nlinarith)
  · have := hT (c - 2 * p); nlinarith
  · exact (Nat.sub_le _ _).trans (by have := hU (c - 3 * p); nlinarith)
  · have := hU (c - 4 * p); nlinarith
  · exact (Nat.sub_le _ _).trans (by nlinarith)
  · have := hV (c - 6 * p); nlinarith
  · exact (Nat.sub_le _ _).trans (by nlinarith)
  · have := hV ((c - (6 * p + 2 * q)) / 3)
    have := hS (rawClauseLit clauses ((c - (6 * p + 2 * q)) / 3) ((c - (6 * p + 2 * q)) % 3)).1
    have := hT (rawClauseLit clauses ((c - (6 * p + 2 * q)) / 3) ((c - (6 * p + 2 * q)) % 3)).1
    have := hU (rawClauseLit clauses ((c - (6 * p + 2 * q)) / 3) ((c - (6 * p + 2 * q)) % 3)).1
    dsimp only; split_ifs <;> exact (Nat.sub_le _ _).trans (by nlinarith)

section EntryCoercion

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Exact coordinate cast identities: `wIntS/T/U/V` equal `(16 * Φ.p : K) * thm4S Φ K r ...`. -/
theorem wInt_cast_eq (Φ : ThreeSATInstance) (r : Fin Φ.mPts) :
    (∀ i : Fin Φ.p, (wIntS Φ.p Φ.q r.val i.val : K) =
      (16 * (Φ.p : K)) * thm4S Φ K r (Φ.sIdx i)) ∧
    (∀ i : Fin Φ.p, (wIntT Φ.p Φ.q r.val i.val : K) =
      (16 * (Φ.p : K)) * thm4S Φ K r (Φ.tIdx i)) ∧
    (∀ i : Fin Φ.p, (wIntU Φ.p Φ.q r.val i.val : K) =
      (16 * (Φ.p : K)) * thm4S Φ K r (Φ.uIdx i)) ∧
    (∀ j : Fin Φ.q, (wIntV Φ.p Φ.q r.val j.val : K) =
      (16 * (Φ.p : K)) * thm4S Φ K r (Φ.vIdx j)) := by
  have hp_pos : (0 : K) < (Φ.p : K) := Nat.cast_pos.mpr Φ.hp
  have hp_ne : (Φ.p : K) ≠ 0 := hp_pos.ne'
  rcases thm4S_eval (K := K) Φ with ⟨h0, hBs, hBt, hBu, hBv, hH, _, _, _, _⟩
  have rblock_eval (k : ℕ) (hk : k < 4) (i0 : Fin Φ.p) :
      (∀ i : Fin Φ.p, wIntS Φ.p Φ.q (2 + Φ.q + k * Φ.p + i0.val) i.val =
        if i = i0 then (if k = 0 then 0 else if k = 1 then 8 * Φ.p else 4 * Φ.p) else 0) ∧
      (∀ i : Fin Φ.p, wIntT Φ.p Φ.q (2 + Φ.q + k * Φ.p + i0.val) i.val =
        if i = i0 then (if k = 2 then 2 * Φ.p else if k = 3 then 6 * Φ.p else 4 * Φ.p) else 0) ∧
      (∀ i : Fin Φ.p, wIntU Φ.p Φ.q (2 + Φ.q + k * Φ.p + i0.val) i.val =
        if i = i0 then 8 * Φ.p else 0) ∧
      (∀ j : Fin Φ.q, wIntV Φ.p Φ.q (2 + Φ.q + k * Φ.p + i0.val) j.val = 16 * Φ.p) := by
    have hi0 := i0.isLt; have := Φ.hp
    refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun j => ?_⟩
    · have := i.isLt; dsimp only [wIntS]
      by_cases h : i = i0
      · subst h; simp only [↓reduceIte]
        interval_cases k
        · simp [show 2 + Φ.q + i.val ≠ 1 by omega, show Φ.p ≠ 0 by omega]
        · simp [show 2 + Φ.q + Φ.p + i.val ≠ 1 by omega]
        · simp [show 2 + Φ.q + 2 * Φ.p + i.val ≠ 1 by omega, show 2 * Φ.p ≠ Φ.p by omega]
        · simp [show 2 + Φ.q + 3 * Φ.p + i.val ≠ 1 by omega, show 3 * Φ.p ≠ Φ.p by omega,
            show 3 * Φ.p ≠ 2 * Φ.p by omega]
      · have hne : i.val ≠ i0.val := fun hv => h (Fin.ext hv)
        simp only [h, ↓reduceIte]; interval_cases k <;> (split_ifs <;> omega)
    · have := i.isLt; dsimp only [wIntT]
      by_cases h : i = i0
      · subst h; simp only [↓reduceIte]
        interval_cases k
        · simp [show 2 + Φ.q + i.val ≠ 1 by omega]
        · simp [show 2 + Φ.q + Φ.p + i.val ≠ 1 by omega, show Φ.p ≠ 0 by omega]
        · simp [show 2 + Φ.q + 2 * Φ.p + i.val ≠ 1 by omega, show Φ.p ≠ 0 by omega,
            show 2 * Φ.p ≠ Φ.p by omega]
        · simp [show 2 + Φ.q + 3 * Φ.p + i.val ≠ 1 by omega, show Φ.p ≠ 0 by omega,
            show 3 * Φ.p ≠ Φ.p by omega, show 3 * Φ.p ≠ 2 * Φ.p by omega]
      · have hne : i.val ≠ i0.val := fun hv => h (Fin.ext hv)
        simp only [h, ↓reduceIte]; interval_cases k <;> (split_ifs <;> omega)
    · have := i.isLt; dsimp only [wIntU]
      by_cases h : i = i0
      · subst h; simp only [↓reduceIte]; interval_cases k <;> (split_ifs <;> omega)
      · have hne : i.val ≠ i0.val := fun hv => h (Fin.ext hv)
        simp only [h, ↓reduceIte]; interval_cases k <;> (split_ifs <;> omega)
    · have := j.isLt; dsimp only [wIntV]
      simp only [show 2 + Φ.q + k * Φ.p + i0.val ≠ 1 by omega,
        show 2 + Φ.q + k * Φ.p + i0.val ≠ 2 + j.val by omega,
        show 2 + Φ.q ≤ 2 + Φ.q + k * Φ.p + i0.val by omega, ↓reduceIte]
  have hlow (r0 : ℕ) (hr1 : r0 ≠ 1) (hrq : r0 < 2 + Φ.q) (i : Fin Φ.p) :
      wIntS Φ.p Φ.q r0 i.val = 0 ∧ wIntT Φ.p Φ.q r0 i.val = 0 ∧ wIntU Φ.p Φ.q r0 i.val = 0 :=
    ⟨by unfold wIntS; split_ifs <;> omega, by unfold wIntT; split_ifs <;> omega,
     by unfold wIntU; split_ifs <;> omega⟩
  have hrb (rPt : Fin Φ.mPts) (k : ℕ) (hk : k < 4) (i0 : Fin Φ.p) (sV tV : K) (ns nt : ℕ)
      (hval : rPt.val = 2 + Φ.q + k * Φ.p + i0.val)
      (hns : (if k = 0 then 0 else if k = 1 then 8 * Φ.p else 4 * Φ.p) = ns)
      (hnt : (if k = 2 then 2 * Φ.p else if k = 3 then 6 * Φ.p else 4 * Φ.p) = nt)
      (hsC : (ns : K) = 16 * (Φ.p : K) * sV) (htC : (nt : K) = 16 * (Φ.p : K) * tV)
      (hs : ∀ i, thm4S Φ K rPt (Φ.sIdx i) = if i = i0 then sV else 0)
      (ht : ∀ i, thm4S Φ K rPt (Φ.tIdx i) = if i = i0 then tV else 0)
      (hu : ∀ i, thm4S Φ K rPt (Φ.uIdx i) = if i = i0 then 1 / 2 else 0)
      (hv : ∀ j, thm4S Φ K rPt (Φ.vIdx j) = 1) :
      (∀ i, (wIntS Φ.p Φ.q rPt.val i.val : K) = 16 * (Φ.p : K) * thm4S Φ K rPt (Φ.sIdx i)) ∧
      (∀ i, (wIntT Φ.p Φ.q rPt.val i.val : K) = 16 * (Φ.p : K) * thm4S Φ K rPt (Φ.tIdx i)) ∧
      (∀ i, (wIntU Φ.p Φ.q rPt.val i.val : K) = 16 * (Φ.p : K) * thm4S Φ K rPt (Φ.uIdx i)) ∧
      (∀ j, (wIntV Φ.p Φ.q rPt.val j.val : K) = 16 * (Φ.p : K) * thm4S Φ K rPt (Φ.vIdx j)) := by
    rcases rblock_eval k hk i0 with ⟨ws, wt, wu, wv⟩
    exact ⟨fun i => by rw [hval, ws, hns, hs]; by_cases h : i = i0 <;> simp [h, hsC],
      fun i => by rw [hval, wt, hnt, ht]; by_cases h : i = i0 <;> simp [h, htC],
      fun i => by rw [hval, wu, hu]; by_cases h : i = i0 <;> simp [h]; ring,
      fun j => by rw [hval, wv, hv]; push_cast; ring⟩
  rcases fin_mPts_cases Φ r with
    rfl | rfl | ⟨j0, rfl⟩ | ⟨i0, rfl⟩ | ⟨i0, rfl⟩ | ⟨i0, rfl⟩ | ⟨i0, rfl⟩
  · have hlow0 (i : Fin Φ.p) := hlow 0 (by decide) (by omega) i
    refine ⟨fun i => by rw [h0, mul_zero]; change (wIntS Φ.p Φ.q 0 i.val : K) = 0; rw [(hlow0 i).1, Nat.cast_zero],
      fun i => by rw [h0, mul_zero]; change (wIntT Φ.p Φ.q 0 i.val : K) = 0; rw [(hlow0 i).2.1, Nat.cast_zero],
      fun i => by rw [h0, mul_zero]; change (wIntU Φ.p Φ.q 0 i.val : K) = 0; rw [(hlow0 i).2.2, Nat.cast_zero],
      fun j => by
        rw [h0, mul_zero]; change (wIntV Φ.p Φ.q 0 j.val : K) = 0
        rw [show wIntV Φ.p Φ.q 0 j.val = 0 by unfold wIntV; split_ifs <;> omega, Nat.cast_zero]⟩
  · exact ⟨fun i => by rw [hBs]; dsimp [wIntS, ThreeSATInstance.ptB]; field_simp [hp_ne]; ring,
      fun i => by rw [hBt]; dsimp [wIntT, ThreeSATInstance.ptB]; field_simp [hp_ne]; ring,
      fun i => by rw [hBu]; dsimp [wIntU, ThreeSATInstance.ptB]; field_simp [hp_ne]; ring,
      fun j => by rw [hBv]; dsimp [wIntV, ThreeSATInstance.ptB]; field_simp [hp_ne]⟩
  · have hj0 := j0.isLt
    have hneq (c : Fin Φ.dim) (hc : c.val < 3 * Φ.p) : c ≠ Φ.vIdx j0 := fun h => by
      have := congrArg Fin.val h; dsimp [ThreeSATInstance.vIdx] at this; omega
    have hlowH (i : Fin Φ.p) := hlow (Φ.ptH j0).val
      (by dsimp [ThreeSATInstance.ptH]; omega) (by dsimp [ThreeSATInstance.ptH]; omega) i
    refine ⟨fun i => by
        simp only [hH, hneq (Φ.sIdx i) (by have := i.isLt; dsimp [ThreeSATInstance.sIdx]; omega), ↓reduceIte,
          mul_zero, (hlowH i).1, Nat.cast_zero],
      fun i => by
        simp only [hH, hneq (Φ.tIdx i) (by have := i.isLt; dsimp [ThreeSATInstance.tIdx]; omega), ↓reduceIte,
          mul_zero, (hlowH i).2.1, Nat.cast_zero],
      fun i => by
        simp only [hH, hneq (Φ.uIdx i) (by have := i.isLt; dsimp [ThreeSATInstance.uIdx]; omega), ↓reduceIte,
          mul_zero, (hlowH i).2.2, Nat.cast_zero],
      fun j => ?_⟩
    rw [hH]; dsimp only [wIntV, ThreeSATInstance.ptH]
    by_cases hjj : j = j0
    · subst hjj; simp [show 2 + j.val ≠ 1 by omega]
    · have hne : j.val ≠ j0.val := fun h => hjj (Fin.ext h)
      have hneV : Φ.vIdx j ≠ Φ.vIdx j0 := fun h =>
        hne (by have := congrArg Fin.val h; dsimp [ThreeSATInstance.vIdx] at this; omega)
      simp only [hneV, ↓reduceIte, mul_zero, show 2 + j0.val ≠ 1 by omega, show 2 + j0.val ≠ 2 + j.val by omega,
        show ¬ (2 + Φ.q ≤ 2 + j0.val) by omega, Nat.cast_zero]
  · rcases (thm4S_rblock_coords (K := K) Φ i0).1 with ⟨hs, ht, hu, hv⟩
    exact hrb _ 0 (by decide) i0 0 (1 / 4) 0 (4 * Φ.p) (by dsimp [ThreeSATInstance.ptR1]; omega) rfl rfl
      (by simp) (by push_cast; ring) (fun i => by simp [hs]) ht hu hv
  · rcases (thm4S_rblock_coords (K := K) Φ i0).2.1 with ⟨hs, ht, hu, hv⟩
    exact hrb _ 1 (by decide) i0 (1 / 2) (1 / 4) (8 * Φ.p) (4 * Φ.p) (by dsimp [ThreeSATInstance.ptR2]; omega) rfl rfl
      (by push_cast; ring) (by push_cast; ring) hs ht hu hv
  · rcases (thm4S_rblock_coords (K := K) Φ i0).2.2.1 with ⟨hs, ht, hu, hv⟩
    exact hrb _ 2 (by decide) i0 (1 / 4) (1 / 8) (4 * Φ.p) (2 * Φ.p) rfl rfl rfl
      (by push_cast; ring) (by push_cast; ring) hs ht hu hv
  · rcases (thm4S_rblock_coords (K := K) Φ i0).2.2.2 with ⟨hs, ht, hu, hv⟩
    exact hrb _ 3 (by decide) i0 (1 / 4) (3 / 8) (4 * Φ.p) (6 * Φ.p) rfl rfl rfl
      (by push_cast; ring) (by push_cast; ring) hs ht hu hv

/-- **Exact Integer Matrix Identity:** Casting `rawNMFEntry` from `ℕ` to any linearly ordered
field `K` matches `thm4IntMatrix (raw.toThreeSAT h) K` entry-for-entry. -/
theorem rawNMFEntry_cast_eq (raw : Raw3SAT) (h : Raw3SATValid raw)
    (r : Fin (raw.toThreeSAT h).mPts) (c : Fin (raw.toThreeSAT h).nIneq) :
    (rawNMFEntry raw.1 raw.2.length raw.2 r.val c.val : K) =
      thm4IntMatrix (raw.toThreeSAT h) K r c := by
  let Φ := raw.toThreeSAT h
  have hEntry : thm4IntMatrix Φ K r c =
      (16 * (Φ.p : K)) * ((thm4A Φ K *ᵥ thm4S Φ K r) c - thm4b Φ K c) := by
    rw [thm4IntMatrix, Matrix.smul_apply, smul_eq_mul, simplexW0_mul_simplexH0_apply]
  rw [hEntry]
  have hmem := (mem_thm4Polyhedron_iff Φ (thm4S Φ K r)).mp (thm4S_mem_polyhedron Φ r)
  rcases wInt_cast_eq (K := K) Φ r with ⟨hWS, hWT, hWU, hWV⟩
  rcases thm4A_mulVec_eval (K := K) Φ (thm4S Φ K r) with
    ⟨hS0, hSU, hT0, hTU, hU0, hU1, hV0, hVM, hCl⟩
  rcases thm4b_eval (K := K) Φ with ⟨bS0, bSU, bT0, bTU, bU0, bU1, bV0, bVM, bCl⟩
  have h16p_nn : (0 : K) ≤ 16 * (Φ.p : K) := by positivity
  have nat_le_of_cast {a b : ℕ} (hle : (a : K) ≤ (b : K)) : a ≤ b := by exact_mod_cast hle
  have nl (a b : ℕ) (h : b ≤ a) : ¬ a < b := Nat.not_lt.mpr h
  have nl3 (a : ℕ) (h : 3 * raw.1 ≤ a) : ¬ a < raw.1 ∧ ¬ a < 2 * raw.1 ∧ ¬ a < 3 * raw.1 :=
    ⟨by omega, by omega, by omega⟩
  have nl6 (a : ℕ) (h : 6 * raw.1 ≤ a) :
      ¬ a < raw.1 ∧ ¬ a < 2 * raw.1 ∧ ¬ a < 3 * raw.1 ∧ ¬ a < 4 * raw.1 ∧ ¬ a < 5 * raw.1 ∧ ¬ a < 6 * raw.1 :=
    ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  rcases fin_ineq_cases Φ c with
    ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, a, rfl⟩
  · rw [hS0, bS0, sub_zero, ← hWS i]; have hi : i.val < raw.1 := i.isLt
    dsimp only [rawNMFEntry, ThreeSATInstance.ineqS0, Φ, Raw3SAT.toThreeSAT]; simp only [hi, ↓reduceIte]
  · rw [hSU, bSU, sub_zero]
    have hle : wIntS Φ.p Φ.q r.val i.val ≤ wIntU Φ.p Φ.q r.val i.val := nat_le_of_cast <| by
      rw [hWS i, hWU i]; exact mul_le_mul_of_nonneg_left (hmem.1 i).2 h16p_nn
    have heq : rawNMFEntry raw.1 raw.2.length raw.2 r.val (Φ.ineqSU i).val =
        wIntU Φ.p Φ.q r.val i.val - wIntS Φ.p Φ.q r.val i.val := by
      have hi : i.val < raw.1 := i.isLt; dsimp only [rawNMFEntry, ThreeSATInstance.ineqSU, Φ, Raw3SAT.toThreeSAT]
      simp only [nl (raw.1 + i.val) raw.1 (by omega), show raw.1 + i.val < 2 * raw.1 by omega,
        show raw.1 + i.val - raw.1 = i.val by omega, ↓reduceIte]
    rw [heq, Nat.cast_sub hle, hWU i, hWS i]; ring
  · rw [hT0, bT0, sub_zero, ← hWT i]; have hi : i.val < raw.1 := i.isLt
    dsimp only [rawNMFEntry, ThreeSATInstance.ineqT0, Φ, Raw3SAT.toThreeSAT]
    simp only [nl (2 * raw.1 + i.val) raw.1 (by omega), nl (2 * raw.1 + i.val) (2 * raw.1) (by omega),
      show 2 * raw.1 + i.val < 3 * raw.1 by omega, show 2 * raw.1 + i.val - 2 * raw.1 = i.val by omega, ↓reduceIte]
  · rw [hTU, bTU, sub_zero]
    have hle : wIntT Φ.p Φ.q r.val i.val ≤ wIntU Φ.p Φ.q r.val i.val := nat_le_of_cast <| by
      rw [hWT i, hWU i]; exact mul_le_mul_of_nonneg_left (hmem.2.1 i).2 h16p_nn
    have heq : rawNMFEntry raw.1 raw.2.length raw.2 r.val (Φ.ineqTU i).val =
        wIntU Φ.p Φ.q r.val i.val - wIntT Φ.p Φ.q r.val i.val := by
      have hi : i.val < raw.1 := i.isLt; dsimp only [rawNMFEntry, ThreeSATInstance.ineqTU, Φ, Raw3SAT.toThreeSAT]
      simp only [nl3 (3 * raw.1 + i.val) (by omega), show 3 * raw.1 + i.val < 4 * raw.1 by omega,
        show 3 * raw.1 + i.val - 3 * raw.1 = i.val by omega, ↓reduceIte]
    rw [heq, Nat.cast_sub hle, hWU i, hWT i]; ring
  · rw [hU0, bU0, sub_zero, ← hWU i]; have hi : i.val < raw.1 := i.isLt
    dsimp only [rawNMFEntry, ThreeSATInstance.ineqU0, Φ, Raw3SAT.toThreeSAT]
    simp only [nl3 (4 * raw.1 + i.val) (by omega), nl (4 * raw.1 + i.val) (4 * raw.1) (by omega),
      show 4 * raw.1 + i.val < 5 * raw.1 by omega, show 4 * raw.1 + i.val - 4 * raw.1 = i.val by omega, ↓reduceIte]
  · rw [hU1, bU1]
    have hle : wIntU Φ.p Φ.q r.val i.val ≤ 16 * Φ.p := nat_le_of_cast <| by
      rw [hWU i]; push_cast; have := mul_le_mul_of_nonneg_left (hmem.2.2.1 i).2 h16p_nn; linarith
    have heq : rawNMFEntry raw.1 raw.2.length raw.2 r.val (Φ.ineqU1 i).val =
        16 * Φ.p - wIntU Φ.p Φ.q r.val i.val := by
      have hi : i.val < raw.1 := i.isLt; dsimp only [rawNMFEntry, ThreeSATInstance.ineqU1, Φ, Raw3SAT.toThreeSAT]
      simp only [nl3 (5 * raw.1 + i.val) (by omega), nl (5 * raw.1 + i.val) (4 * raw.1) (by omega),
        nl (5 * raw.1 + i.val) (5 * raw.1) (by omega),
        show 5 * raw.1 + i.val < 6 * raw.1 by omega, show 5 * raw.1 + i.val - 5 * raw.1 = i.val by omega, ↓reduceIte]
    rw [heq, Nat.cast_sub hle, hWU i]; push_cast; ring
  · rw [hV0, bV0, sub_zero, ← hWV j]; have hj : j.val < raw.2.length := j.isLt
    dsimp only [rawNMFEntry, ThreeSATInstance.ineqV0, Φ, Raw3SAT.toThreeSAT]
    simp only [nl6 (6 * raw.1 + j.val) (by omega), show 6 * raw.1 + j.val < 6 * raw.1 + raw.2.length by omega,
      show 6 * raw.1 + j.val - 6 * raw.1 = j.val by omega, ↓reduceIte]
  · rw [hVM, bVM]
    have hle : wIntV Φ.p Φ.q r.val j.val ≤ 16 * Φ.p * Φ.vBound := nat_le_of_cast <| by
      rw [hWV j]; push_cast; have := mul_le_mul_of_nonneg_left (hmem.2.2.2.1 j).2 h16p_nn; linarith
    have heq : rawNMFEntry raw.1 raw.2.length raw.2 r.val (Φ.ineqVM j).val =
        16 * Φ.p * Φ.vBound - wIntV Φ.p Φ.q r.val j.val := by
      have hj : j.val < raw.2.length := j.isLt
      dsimp only [rawNMFEntry, ThreeSATInstance.ineqVM, ThreeSATInstance.vBound, Φ, Raw3SAT.toThreeSAT]
      simp only [nl6 (6 * raw.1 + raw.2.length + j.val) (by omega),
        nl (6 * raw.1 + raw.2.length + j.val) (6 * raw.1 + raw.2.length) (by omega),
        show 6 * raw.1 + raw.2.length + j.val < 6 * raw.1 + 2 * raw.2.length by omega,
        show 6 * raw.1 + raw.2.length + j.val - (6 * raw.1 + raw.2.length) = j.val by omega, ↓reduceIte]
    rw [heq, Nat.cast_sub hle, hWV j]; push_cast; ring
  · rw [hCl, bCl, sub_zero]; have hjlt : j.val < raw.2.length := j.isLt; have halt : a.val < 3 := a.isLt
    have hlit_eq : rawClauseLit raw.2 j.val a.val = ((Φ.lits j a).1.val, (Φ.lits j a).2) := by
      simp only [rawClauseLit, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt,
        Option.getD_some, Φ, Raw3SAT.toThreeSAT]; fin_cases a <;> rfl
    have hcl_ineq := hmem.2.2.2.2 j a; let i := (Φ.lits j a).1
    have hrem : 6 * raw.1 + 2 * raw.2.length + 3 * j.val + a.val - (6 * raw.1 + 2 * raw.2.length) =
        3 * j.val + a.val := by omega
    have hdiv : (3 * j.val + a.val) / 3 = j.val := by omega
    have hmod : (3 * j.val + a.val) % 3 = a.val := by omega
    have hraw_cl : rawNMFEntry raw.1 raw.2.length raw.2 r.val (Φ.ineqCl j a).val =
        if (Φ.lits j a).2 then
          (wIntV Φ.p Φ.q r.val j.val + 2 * wIntS Φ.p Φ.q r.val i.val + wIntU Φ.p Φ.q r.val i.val) -
            2 * wIntT Φ.p Φ.q r.val i.val
        else (wIntV Φ.p Φ.q r.val j.val + 2 * wIntT Φ.p Φ.q r.val i.val) - wIntS Φ.p Φ.q r.val i.val := by
      dsimp only [rawNMFEntry, ThreeSATInstance.ineqCl, Φ, Raw3SAT.toThreeSAT]
      simp only [nl6 (6 * raw.1 + 2 * raw.2.length + 3 * j.val + a.val) (by omega),
        nl (6 * raw.1 + 2 * raw.2.length + 3 * j.val + a.val) (6 * raw.1 + raw.2.length) (by omega),
        nl (6 * raw.1 + 2 * raw.2.length + 3 * j.val + a.val) (6 * raw.1 + 2 * raw.2.length) (by omega),
        hrem, hdiv, hmod, hlit_eq, ↓reduceIte, i]; rfl
    rw [hraw_cl]; cases hpol : (Φ.lits j a).2
    · simp only [hpol, Bool.false_eq_true, ↓reduceIte] at hcl_ineq ⊢
      have hle : wIntS Φ.p Φ.q r.val i.val ≤ wIntV Φ.p Φ.q r.val j.val + 2 * wIntT Φ.p Φ.q r.val i.val :=
        nat_le_of_cast <| by push_cast; rw [hWS i, hWT i, hWV j]; linarith [mul_le_mul_of_nonneg_left hcl_ineq h16p_nn]
      rw [Nat.cast_sub hle]; push_cast; rw [hWS i, hWT i, hWV j]; ring
    · simp only [hpol, ↓reduceIte] at hcl_ineq ⊢
      have hle : 2 * wIntT Φ.p Φ.q r.val i.val ≤
          wIntV Φ.p Φ.q r.val j.val + 2 * wIntS Φ.p Φ.q r.val i.val + wIntU Φ.p Φ.q r.val i.val :=
        nat_le_of_cast <| by
          push_cast; rw [hWS i, hWT i, hWU i, hWV j]; linarith [mul_le_mul_of_nonneg_left hcl_ineq h16p_nn]
      rw [Nat.cast_sub hle]; push_cast; rw [hWS i, hWT i, hWU i, hWV j]; ring

end EntryCoercion

/-- Build the full `(2 + q + 4p) × (6p + 5q)` integer matrix `16p · W₀ H₀` as a `List (List Nat)`. -/
def buildRawNMFMatrix (raw : Raw3SAT) : List (List Nat) :=
  let p := raw.1
  let q := raw.2.length
  (List.range (2 + q + 4 * p)).map fun r =>
    (List.range (6 * p + 5 * q)).map fun c =>
      rawNMFEntry p q raw.2 r c

section PrimrecMatrixBuilder
open Primrec

private theorem wIntS_primrec :
    Primrec (fun a : (Nat × Nat) × (Nat × Nat) => wIntS a.1.1 a.1.2 a.2.1 a.2.2) := by
  let D := (Nat × Nat) × (Nat × Nat)
  have p : Primrec (fun a : D => a.1.1) := fst.comp fst; have q : Primrec (fun a : D => a.1.2) := snd.comp fst
  have r : Primrec (fun a : D => a.2.1) := fst.comp snd; have i : Primrec (fun a : D => a.2.2) := snd.comp snd
  have c2q := nat_add.comp (const 2) q
  exact Primrec.ite (Primrec.eq.comp r (const 1)) (const 4) <|
    Primrec.ite (Primrec.eq.comp r (nat_add.comp (nat_add.comp c2q p) i)) (nat_mul.comp (const 8) p) <|
    Primrec.ite (Primrec.eq.comp r (nat_add.comp (nat_add.comp c2q (nat_mul.comp (const 2) p)) i))
      (nat_mul.comp (const 4) p) <|
    Primrec.ite (Primrec.eq.comp r (nat_add.comp (nat_add.comp c2q (nat_mul.comp (const 3) p)) i))
      (nat_mul.comp (const 4) p) (const 0)

private theorem wIntT_primrec :
    Primrec (fun a : (Nat × Nat) × (Nat × Nat) => wIntT a.1.1 a.1.2 a.2.1 a.2.2) := by
  let D := (Nat × Nat) × (Nat × Nat)
  have p : Primrec (fun a : D => a.1.1) := fst.comp fst; have q : Primrec (fun a : D => a.1.2) := snd.comp fst
  have r : Primrec (fun a : D => a.2.1) := fst.comp snd; have i : Primrec (fun a : D => a.2.2) := snd.comp snd
  have c2q := nat_add.comp (const 2) q
  exact Primrec.ite (Primrec.eq.comp r (const 1)) (const 4) <|
    Primrec.ite (Primrec.eq.comp r (nat_add.comp c2q i)) (nat_mul.comp (const 4) p) <|
    Primrec.ite (Primrec.eq.comp r (nat_add.comp (nat_add.comp c2q p) i)) (nat_mul.comp (const 4) p) <|
    Primrec.ite (Primrec.eq.comp r (nat_add.comp (nat_add.comp c2q (nat_mul.comp (const 2) p)) i))
      (nat_mul.comp (const 2) p) <|
    Primrec.ite (Primrec.eq.comp r (nat_add.comp (nat_add.comp c2q (nat_mul.comp (const 3) p)) i))
      (nat_mul.comp (const 6) p) (const 0)

private theorem wIntU_primrec :
    Primrec (fun a : (Nat × Nat) × (Nat × Nat) => wIntU a.1.1 a.1.2 a.2.1 a.2.2) := by
  let D := (Nat × Nat) × (Nat × Nat)
  have p : Primrec (fun a : D => a.1.1) := fst.comp fst; have q : Primrec (fun a : D => a.1.2) := snd.comp fst
  have r : Primrec (fun a : D => a.2.1) := fst.comp snd; have i : Primrec (fun a : D => a.2.2) := snd.comp snd
  have c2q := nat_add.comp (const 2) q
  exact Primrec.ite (Primrec.eq.comp r (const 1)) (const 8) <|
    Primrec.ite (Primrec.eq.comp r (nat_add.comp c2q i)) (nat_mul.comp (const 8) p) <|
    Primrec.ite (Primrec.eq.comp r (nat_add.comp (nat_add.comp c2q p) i)) (nat_mul.comp (const 8) p) <|
    Primrec.ite (Primrec.eq.comp r (nat_add.comp (nat_add.comp c2q (nat_mul.comp (const 2) p)) i))
      (nat_mul.comp (const 8) p) <|
    Primrec.ite (Primrec.eq.comp r (nat_add.comp (nat_add.comp c2q (nat_mul.comp (const 3) p)) i))
      (nat_mul.comp (const 8) p) (const 0)

private theorem wIntV_primrec :
    Primrec (fun a : (Nat × Nat) × (Nat × Nat) => wIntV a.1.1 a.1.2 a.2.1 a.2.2) := by
  let D := (Nat × Nat) × (Nat × Nat)
  have p : Primrec (fun a : D => a.1.1) := fst.comp fst; have q : Primrec (fun a : D => a.1.2) := snd.comp fst
  have r : Primrec (fun a : D => a.2.1) := fst.comp snd; have j : Primrec (fun a : D => a.2.2) := snd.comp snd
  exact Primrec.ite (Primrec.eq.comp r (const 1)) (const 5) <|
    Primrec.ite (Primrec.eq.comp r (nat_add.comp (const 2) j)) (nat_mul.comp (const 16) p) <|
    Primrec.ite (nat_le.comp (nat_add.comp (const 2) q) r) (nat_mul.comp (const 16) p) (const 0)

private theorem rawClauseLit_primrec :
    Primrec (fun a : List RawClause3 × (Nat × Nat) => rawClauseLit a.1 a.2.1 a.2.2) := by
  have cls := (fst : Primrec fun a : List RawClause3 × (Nat × Nat) => a.1)
  have j := fst.comp (snd : Primrec fun a : List RawClause3 × (Nat × Nat) => a.2)
  have idx := snd.comp (snd : Primrec fun a : List RawClause3 × (Nat × Nat) => a.2)
  have cl := option_getD.comp (list_getElem?.comp cls j)
    (const (((0, false), ((0, false), (0, false))) : RawClause3))
  refine (Primrec.ite (Primrec.eq.comp idx (const 0)) (fst.comp cl) <|
    Primrec.ite (Primrec.eq.comp idx (const 1)) (fst.comp (snd.comp cl))
      (snd.comp (snd.comp cl))).of_eq fun a => ?_
  simp [rawClauseLit, List.getD_eq_getElem?_getD]

private theorem rawNMFEntry_primrec :
    Primrec (fun a : (Raw3SAT × Nat) × Nat =>
      rawNMFEntry a.1.1.1 a.1.1.2.length a.1.1.2 a.1.2 a.2) := by
  let Dom := (Raw3SAT × Nat) × Nat
  have p : Primrec (fun a : Dom => a.1.1.1) := fst.comp (fst.comp fst)
  have cls : Primrec (fun a : Dom => a.1.1.2) := snd.comp (fst.comp fst)
  have q : Primrec (fun a : Dom => a.1.1.2.length) := list_length.comp cls
  have r : Primrec (fun a : Dom => a.1.2) := snd.comp fst
  have c : Primrec (fun a : Dom => a.2) := snd
  have pq : Primrec (fun a : Dom => (a.1.1.1, a.1.1.2.length)) := p.pair q
  let mkS {f : Dom → Nat} (hf : Primrec f) := wIntS_primrec.comp (pq.pair (r.pair hf))
  let mkT {f : Dom → Nat} (hf : Primrec f) := wIntT_primrec.comp (pq.pair (r.pair hf))
  let mkU {f : Dom → Nat} (hf : Primrec f) := wIntU_primrec.comp (pq.pair (r.pair hf))
  let mkV {f : Dom → Nat} (hf : Primrec f) := wIntV_primrec.comp (pq.pair (r.pair hf))
  have p2 := nat_mul.comp (const 2) p; have p3 := nat_mul.comp (const 3) p
  have p4 := nat_mul.comp (const 4) p; have p5 := nat_mul.comp (const 5) p
  have p6 := nat_mul.comp (const 6) p; have p16 := nat_mul.comp (const 16) p
  have p6q := nat_add.comp p6 q; have p6q2 := nat_add.comp p6 (nat_mul.comp (const 2) q)
  have vB := nat_mul.comp (const 5) (Primrec.ite (nat_le.comp (const 1) q) q (const 1))
  have rem := nat_sub.comp c p6q2
  have jCl := nat_div.comp rem (const 3); have aCl := nat_mod.comp rem (const 3)
  have clLit := rawClauseLit_primrec.comp (cls.pair (jCl.pair aCl))
  have iCl := fst.comp clLit; have polCl := snd.comp clLit
  have brPos := nat_sub.comp
    (nat_add.comp (nat_add.comp (mkV jCl) (nat_mul.comp (const 2) (mkS iCl))) (mkU iCl))
    (nat_mul.comp (const 2) (mkT iCl))
  have brNeg := nat_sub.comp
    (nat_add.comp (mkV jCl) (nat_mul.comp (const 2) (mkT iCl))) (mkS iCl)
  have brCl := Primrec.cond polCl brPos brNeg
  refine (Primrec.ite (nat_lt.comp c p) (mkS c) <|
    Primrec.ite (nat_lt.comp c p2) (nat_sub.comp (mkU (nat_sub.comp c p)) (mkS (nat_sub.comp c p))) <|
    Primrec.ite (nat_lt.comp c p3) (mkT (nat_sub.comp c p2)) <|
    Primrec.ite (nat_lt.comp c p4) (nat_sub.comp (mkU (nat_sub.comp c p3)) (mkT (nat_sub.comp c p3))) <|
    Primrec.ite (nat_lt.comp c p5) (mkU (nat_sub.comp c p4)) <|
    Primrec.ite (nat_lt.comp c p6) (nat_sub.comp p16 (mkU (nat_sub.comp c p5))) <|
    Primrec.ite (nat_lt.comp c p6q) (mkV (nat_sub.comp c p6)) <|
    Primrec.ite (nat_lt.comp c p6q2)
      (nat_sub.comp (nat_mul.comp p16 vB) (mkV (nat_sub.comp c p6q))) brCl).of_eq fun a => ?_
  have hmax : (if 1 ≤ a.1.1.2.length then a.1.1.2.length else 1) = max a.1.1.2.length 1 := by
    split_ifs <;> omega
  simp only [rawNMFEntry, hmax, Bool.cond_eq_ite]

/-- `buildRawNMFMatrix` is primitive recursive. -/
theorem buildRawNMFMatrix_primrec : Primrec buildRawNMFMatrix := by
  have hrow : Primrec₂ (fun (raw : Raw3SAT) (r : Nat) =>
      (List.range (6 * raw.1 + 5 * raw.2.length)).map fun c =>
        rawNMFEntry raw.1 raw.2.length raw.2 r c) :=
    list_map
      (list_range.comp (nat_add.comp (nat_mul.comp (const 6) (fst.comp fst))
        (nat_mul.comp (const 5) (list_length.comp (snd.comp fst)))))
      rawNMFEntry_primrec.to₂
  exact list_map
    (list_range.comp (nat_add.comp (nat_add.comp (const 2) (list_length.comp snd))
      (nat_mul.comp (const 4) fst)))
    hrow

end PrimrecMatrixBuilder

end RawIntegerMatrix

/-! ## Section 4: Inline `Primrec` Polish/RPN Tseitin `satWord → 3-SAT` Compiler -/

section TseitinCompiler

/-- Raw clause of arity `1`, `2`, or `3` represented as `(arity, (l0, (l1, l2)))` for `Primrec`. -/
abbrev RawFlexClause := Nat × (RawLit × (RawLit × RawLit))

/-- State `(ok, (nextVar, (stk, clauses)))` of the single-pass RPN Tseitin compiler. -/
abbrev TseitinState := Bool × (Nat × (List Nat × List RawFlexClause))

/-- One token step of the RPN Tseitin compiler matching `SATCertificate.rpnStep` in lockstep. -/
def tseitinStep (st : TseitinState) (tok : Nat) : TseitinState :=
  let ok := st.1; let nv := st.2.1; let stk := st.2.2.1; let cls := st.2.2.2
  let dL : RawLit := (0, false)
  if !ok then (false, (0, ([], [])))
  else match tok with
  | 0 => (true, (nv + 1, (nv :: stk, (1, ((nv, false), (dL, dL))) :: cls)))
  | 1 => match stk with
      | a :: tl => (true, (nv + 1, (nv :: tl,
          (2, ((nv, true), ((a, true), dL))) :: (2, ((nv, false), ((a, false), dL))) :: cls)))
      | [] => (false, (0, ([], [])))
  | 2 => match stk with
      | a :: b :: tl =>
          if a = b then
            (true, (nv + 1, (nv :: tl,
              (2, ((nv, false), ((a, true), dL))) :: (2, ((nv, true), ((a, false), dL))) :: cls)))
          else
            (true, (nv + 1, (nv :: tl,
              (2, ((nv, false), ((a, true), dL))) :: (2, ((nv, false), ((b, true), dL))) ::
                (3, ((nv, true), ((a, false), (b, false)))) :: cls)))
      | _ => (false, (0, ([], [])))
  | k + 3 => (true, (nv, (k :: stk, cls)))

/-- Expand a flexible 1/2/3-clause into 3-clauses with pairwise distinct variables using two fresh
padding variables `u` and `v`. -/
def padFlexClause (u v : Nat) (fc : RawFlexClause) : List RawClause3 :=
  let l0 := fc.2.1; let l1 := fc.2.2.1; let l2 := fc.2.2.2
  if fc.1 = 1 then
    [(l0, ((u, true), (v, true))), (l0, ((u, true), (v, false))),
     (l0, ((u, false), (v, true))), (l0, ((u, false), (v, false)))]
  else if fc.1 = 2 then
    [(l0, (l1, (u, true))), (l0, (l1, (u, false)))]
  else
    [(l0, (l1, l2))]

/-- Fixed canonical unsatisfiable 3-SAT instance on `p = 3` variables (all 8 sign combinations). -/
def canonicalUnsat3SAT : Raw3SAT :=
  (3, [((0, true), ((1, true), (2, true))), ((0, true), ((1, true), (2, false))),
       ((0, true), ((1, false), (2, true))), ((0, true), ((1, false), (2, false))),
       ((0, false), ((1, true), (2, true))), ((0, false), ((1, true), (2, false))),
       ((0, false), ((1, false), (2, true))), ((0, false), ((1, false), (2, false)))])

/-- Inline RPN Tseitin compiler `Word → Raw3SAT`: tokenizes `xs` via `SATCertificate.tokenize`,
runs `tseitinStep` over the reversed token stream, pads clauses with two fresh variables `u, v`,
and falls back to `canonicalUnsat3SAT` on malformed inputs. -/
def compileSatWordTo3SAT (xs : Word) : Raw3SAT :=
  let ts := tokenize xs
  if ts.1 = 1 then
    let res := ts.2.2.2.foldl tseitinStep (true, (ts.2.1, ([], [])))
    if res.1 then
      match res.2.2.1 with
      | [root] =>
          let nv := res.2.1
          let rootCl : RawFlexClause := (1, ((root, true), ((0, false), (0, false))))
          (nv + 2, (rootCl :: res.2.2.2).flatMap (padFlexClause nv (nv + 1)))
      | _ => canonicalUnsat3SAT
    else canonicalUnsat3SAT
  else canonicalUnsat3SAT

/-- Truth evaluation of a `RawFlexClause` under an assignment `ρ : Nat → Bool`. -/
def evalFlexClause (ρ : Nat → Bool) (fc : RawFlexClause) : Prop :=
  if fc.1 = 1 then ρ fc.2.1.1 = fc.2.1.2
  else if fc.1 = 2 then ρ fc.2.1.1 = fc.2.1.2 ∨ ρ fc.2.2.1.1 = fc.2.2.1.2
  else ρ fc.2.1.1 = fc.2.1.2 ∨ ρ fc.2.2.1.1 = fc.2.2.1.2 ∨ ρ fc.2.2.2.1 = fc.2.2.2.2

/-- Structural validity of a `RawFlexClause` below variable bound `nv`. -/
def FlexClauseValid (nv : Nat) (fc : RawFlexClause) : Prop :=
  if fc.1 = 1 then fc.2.1.1 < nv
  else if fc.1 = 2 then fc.2.1.1 < nv ∧ fc.2.2.1.1 < nv ∧ fc.2.1.1 ≠ fc.2.2.1.1
  else
    fc.2.1.1 < nv ∧ fc.2.2.1.1 < nv ∧ fc.2.2.2.1 < nv ∧
    fc.2.1.1 ≠ fc.2.2.1.1 ∧ fc.2.1.1 ≠ fc.2.2.2.1 ∧ fc.2.2.1.1 ≠ fc.2.2.2.1

private theorem flexClauseValid_mono {nv1 nv2 : Nat} {fc : RawFlexClause}
    (hle : nv1 ≤ nv2) (hv : FlexClauseValid nv1 fc) : FlexClauseValid nv2 fc := by
  unfold FlexClauseValid at hv ⊢; split_ifs at hv ⊢ <;> omega

private theorem tseitin_false_absorb (ts : List Nat) :
    (ts.foldl tseitinStep (false, (0, ([], [])))).1 = false := by
  induction ts with
  | nil => rfl
  | cons _ ts ih => simpa [tseitinStep] using ih

private theorem tseitin_false_ne (ts : List Nat)
    (h : (ts.foldl tseitinStep (false, (0, ([], [])))).1 = true) : False := by
  rw [tseitin_false_absorb] at h; simp at h

/-- `tokenize` invariant: `arity + revTokens.length ≤ xs.length` and every token in `revTokens` is
`< arity + 3`. -/
theorem tokenize_invariant (xs : Word) :
    (tokenize xs).2.1 + (tokenize xs).2.2.2.length ≤ xs.length ∧
    (∀ t ∈ (tokenize xs).2.2.2, t < (tokenize xs).2.1 + 3) := by
  have hstep : ∀ (bs : Word) (st : TokState),
      (∀ t ∈ st.2.2.2, t < st.2.1 + 3) → (st.1 = 0 → st.2.2.2 = []) →
      (bs.foldl tokStep st).2.1 + (bs.foldl tokStep st).2.2.2.length ≤
        st.2.1 + st.2.2.2.length + bs.length ∧
      (∀ t ∈ (bs.foldl tokStep st).2.2.2, t < (bs.foldl tokStep st).2.1 + 3) := by
    intro bs; induction bs with
    | nil => intro st ht _; exact ⟨by simp, ht⟩
    | cons b bs ih =>
        intro ⟨ph, n, cur, rev⟩ ht hph0
        simp only [List.foldl_cons, List.length_cons]
        have h1 : (tokStep (ph, n, cur, rev) b).2.1 + (tokStep (ph, n, cur, rev) b).2.2.2.length ≤
            n + rev.length + 1 ∧
            (∀ t ∈ (tokStep (ph, n, cur, rev) b).2.2.2, t < (tokStep (ph, n, cur, rev) b).2.1 + 3) ∧
            ((tokStep (ph, n, cur, rev) b).1 = 0 → (tokStep (ph, n, cur, rev) b).2.2.2 = []) := by
          rcases ph with _ | _ | _ | _ | _ | _ | _
          · have hr : rev = [] := hph0 rfl; subst hr; cases b <;> simp [tokStep]
          · cases b
            · exact ⟨by simp [tokStep], by simpa [tokStep] using ht, by simp [tokStep]⟩
            · exact ⟨by simp [tokStep], by simpa [tokStep] using ht, by simp [tokStep]⟩
          · cases b <;> simp only [tokStep, ↓reduceIte, Bool.false_eq_true, List.length_cons,
              List.mem_cons, forall_eq_or_imp] <;> exact ⟨by omega, ⟨by omega, ht⟩, by simp⟩
          · cases b <;> simp only [tokStep, ↓reduceIte, Bool.false_eq_true, List.length_cons,
              List.mem_cons, forall_eq_or_imp]
            · exact ⟨by omega, ⟨by omega, ht⟩, by simp⟩
            · exact ⟨by omega, ht, by simp⟩
          · cases b
            · simp [tokStep]
            · exact ⟨by simp [tokStep], by simpa [tokStep] using ht, by simp [tokStep]⟩
          · cases b
            · simp only [tokStep, Bool.false_eq_true, ↓reduceIte]
              split_ifs with hlt
              · refine ⟨by simp; omega, fun t hm => ?_, by simp⟩
                dsimp only at hm ⊢
                rcases List.mem_cons.mp hm with rfl | hm
                · omega
                · exact ht t hm
              · simp
            · exact ⟨by simp [tokStep], by simpa [tokStep] using ht, by simp [tokStep]⟩
          · simp [tokStep]
        obtain ⟨h2, h3⟩ := ih (tokStep (ph, n, cur, rev) b) h1.2.1 h1.2.2
        exact ⟨by omega, h3⟩
  simpa [tokenize] using hstep xs (0, (0, (0, []))) (by simp) (by simp)

/-- Pack the first `n` bits of `ρ : Nat → Bool` into a natural number `< 2 ^ n`. -/
def packBoolFn (ρ : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => packBoolFn ρ n + if ρ n then 2 ^ n else 0

/-- `packBoolFn ρ n < 2 ^ n`. -/
theorem packBoolFn_lt (ρ : Nat → Bool) (n : Nat) : packBoolFn ρ n < 2 ^ n := by
  induction n with
  | zero => simp [packBoolFn]
  | succ n ih => simp only [packBoolFn, Nat.pow_succ]; cases ρ n <;> simp <;> omega

/-- `(packBoolFn ρ n).testBit k = ρ k` for all `k < n`. -/
theorem testBit_packBoolFn (ρ : Nat → Bool) (n k : Nat) (hk : k < n) :
    (packBoolFn ρ n).testBit k = ρ k := by
  induction n with
  | zero => omega
  | succ n ih =>
      have hdiv (a b : Nat) (ha : a < 2 ^ n) :
          (a + b * 2 ^ n).testBit k = if k < n then a.testBit k else b.testBit (k - n) := by
        rw [Nat.testBit, Nat.testBit, Nat.testBit]
        by_cases hkn : k < n
        · simp only [hkn, ↓reduceIte, Nat.shiftRight_eq_div_pow]
          have hpow : 2 ^ n = 2 ^ k * 2 ^ (n - k) := by rw [← Nat.pow_add, Nat.add_sub_of_le hkn.le]
          have hshift : (a + b * 2 ^ n) / 2 ^ k = a / 2 ^ k + b * 2 ^ (n - k) := by
            rw [hpow, ← Nat.mul_assoc, Nat.mul_comm b, Nat.mul_assoc,
              Nat.add_mul_div_left _ _ (Nat.two_pow_pos k)]
          rw [hshift]
          obtain ⟨q, hq⟩ : 2 ∣ 2 ^ (n - k) := by
            obtain ⟨m, hm⟩ : ∃ m, n - k = m + 1 := ⟨n - k - 1, by omega⟩
            rw [hm, Nat.pow_succ]; exact dvd_mul_left 2 _
          rw [Nat.land_comm 1, Nat.land_comm 1]
          simp only [Nat.and_one_is_mod]
          rw [hq, show b * (2 * q) = 2 * (b * q) by ring, Nat.add_mul_mod_self_left]
        · have heq : k = n := by omega
          subst heq
          simp only [lt_irrefl, ↓reduceIte, Nat.shiftRight_eq_div_pow, Nat.sub_self, Nat.pow_zero, Nat.div_one]
          rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt ha, zero_add]
      have h1 : packBoolFn ρ (n + 1) = packBoolFn ρ n + (if ρ n then 1 else 0) * 2 ^ n := by
        rw [packBoolFn]; cases ρ n <;> simp
      rw [h1, hdiv _ _ (packBoolFn_lt ρ n)]
      by_cases hkn : k < n
      · simp only [hkn, ↓reduceIte]; exact ih hkn
      · have heq : k = n := by omega
        subst heq; simp only [lt_irrefl, ↓reduceIte, Nat.sub_self]; cases ρ k <;> simp

private theorem tseitin_lockstep_foldl (n : Nat) (rev : List Nat) (hrev : ∀ t ∈ rev, t < n + 3) :
    ∀ (okT : Bool) (nv : Nat) (stkT : List Nat) (cls : List RawFlexClause)
      (a : Nat) (okR : Bool) (stkR : List Bool),
      okT = okR →
      (okT = true → n ≤ nv ∧ stkT.length = stkR.length ∧
        (∀ v ∈ stkT, v < nv) ∧ (∀ fc ∈ cls, FlexClauseValid nv fc)) →
      let outT := rev.foldl tseitinStep (okT, (nv, (stkT, cls)))
      let outR := rev.foldl (rpnStep a) (okR, stkR)
      outT.1 = outR.1 ∧
      (outT.1 = true → nv ≤ outT.2.1 ∧ outT.2.1 ≤ nv + rev.length ∧
        outT.2.2.2.length ≤ cls.length + 3 * rev.length ∧
        outT.2.2.1.length = outR.2.length ∧
        (∀ v ∈ outT.2.2.1, v < outT.2.1) ∧ (∀ fc ∈ outT.2.2.2, FlexClauseValid outT.2.1 fc)) := by
  induction rev with
  | nil =>
      intro okT nv stkT cls a okR stkR hok hinv
      refine ⟨hok, fun h1 => let ⟨_, hlen, hv, hfc⟩ := hinv h1; ⟨le_refl _, by simp, by simp, hlen, hv, hfc⟩⟩
  | cons tok rev ih =>
      intro okT nv stkT cls a okR stkR hok hinv
      have htok : tok < n + 3 := hrev tok (by simp)
      have hrev' : ∀ t ∈ rev, t < n + 3 := fun t ht => hrev t (List.mem_cons_of_mem _ ht)
      subst hok
      cases okT
      · obtain ⟨h1, _⟩ := ih hrev' false 0 [] [] a false [] rfl (by simp)
        exact ⟨by simpa [tseitinStep, rpnStep] using h1,
          fun ht => False.elim (tseitin_false_ne rev (by simpa [tseitinStep] using ht))⟩
      · rcases hinv rfl with ⟨hn, hlen, hv, hfc⟩
        have hfail1 := (ih hrev' false 0 [] [] a false [] rfl (by simp)).1
        rcases tok with _ | _ | _ | k
        · obtain ⟨h1, h2⟩ := ih hrev' true (nv + 1) (nv :: stkT)
            ((1, ((nv, false), ((0, false), (0, false)))) :: cls) a true (false :: stkR) rfl <|
            fun _ => ⟨by omega, by simp [hlen],
              fun v hm => by rcases List.mem_cons.mp hm with rfl | hm <;> [omega; exact Nat.lt_succ_of_lt (hv v hm)],
              fun fc hm => by rcases List.mem_cons.mp hm with rfl | hm <;>
                [simp [FlexClauseValid]; exact flexClauseValid_mono (Nat.le_succ nv) (hfc fc hm)]⟩
          refine ⟨by simpa [tseitinStep, rpnStep] using h1, fun ht => ?_⟩
          obtain ⟨hge, hnv, hcl, hl, hvo, hfco⟩ := h2 (by simpa [tseitinStep] using ht)
          simp only [List.foldl_cons, List.length_cons, tseitinStep, rpnStep,
            Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
          exact ⟨by omega, by omega, by simp at hcl; omega, hl, hvo, hfco⟩
        · rcases stkT with _ | ⟨x, tlT⟩ <;> rcases stkR with _ | ⟨b, tlR⟩ <;> first | (simp at hlen; done) | skip
          · exact ⟨by simpa [tseitinStep, rpnStep] using hfail1,
              fun ht => False.elim (tseitin_false_ne rev (by simpa [tseitinStep] using ht))⟩
          · have hx := hv x (by simp)
            obtain ⟨h1, h2⟩ := ih hrev' true (nv + 1) (nv :: tlT)
              ((2, ((nv, true), ((x, true), (0, false)))) ::
                (2, ((nv, false), ((x, false), (0, false)))) :: cls) a true ((!b) :: tlR) rfl <|
              fun _ => ⟨by omega, by simp at hlen ⊢; omega,
                fun v hm => by rcases List.mem_cons.mp hm with rfl | hm <;>
                  [omega; exact Nat.lt_succ_of_lt (hv v (List.mem_cons_of_mem _ hm))],
                fun fc hm => by
                  rcases List.mem_cons.mp hm with rfl | hm; · simp [FlexClauseValid]; omega
                  rcases List.mem_cons.mp hm with rfl | hm; · simp [FlexClauseValid]; omega
                  exact flexClauseValid_mono (Nat.le_succ nv) (hfc fc hm)⟩
            refine ⟨by simpa [tseitinStep, rpnStep] using h1, fun ht => ?_⟩
            obtain ⟨hge, hnv, hcl, hl, hvo, hfco⟩ := h2 (by simpa [tseitinStep] using ht)
            simp only [List.foldl_cons, List.length_cons, tseitinStep, rpnStep,
              Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
            exact ⟨by omega, by omega, by simp at hcl; omega, hl, hvo, hfco⟩
        · rcases stkT with _ | ⟨x, _ | ⟨y, tlT⟩⟩ <;> rcases stkR with _ | ⟨b1, _ | ⟨b2, tlR⟩⟩ <;>
            first | (simp at hlen; done) | skip
          · exact ⟨by simpa [tseitinStep, rpnStep] using hfail1,
              fun ht => False.elim (tseitin_false_ne rev (by simpa [tseitinStep] using ht))⟩
          · exact ⟨by simpa [tseitinStep, rpnStep] using hfail1,
              fun ht => False.elim (tseitin_false_ne rev (by simpa [tseitinStep] using ht))⟩
          · have hx := hv x (by simp); have hy := hv y (by simp)
            by_cases hxy : x = y
            · subst hxy
              obtain ⟨h1, h2⟩ := ih hrev' true (nv + 1) (nv :: tlT)
                ((2, ((nv, false), ((x, true), (0, false)))) ::
                  (2, ((nv, true), ((x, false), (0, false)))) :: cls) a true ((b1 && b2) :: tlR) rfl <|
                fun _ => ⟨by omega, by simp at hlen ⊢; omega,
                  fun v hm => by rcases List.mem_cons.mp hm with rfl | hm <;>
                    [omega; exact Nat.lt_succ_of_lt (hv v (by simp [hm]))],
                  fun fc hm => by
                    rcases List.mem_cons.mp hm with rfl | hm; · simp [FlexClauseValid]; omega
                    rcases List.mem_cons.mp hm with rfl | hm; · simp [FlexClauseValid]; omega
                    exact flexClauseValid_mono (Nat.le_succ nv) (hfc fc hm)⟩
              refine ⟨by simpa [tseitinStep, rpnStep] using h1, fun ht => ?_⟩
              obtain ⟨hge, hnv, hcl, hl, hvo, hfco⟩ := h2 (by simpa [tseitinStep] using ht)
              simp only [List.foldl_cons, List.length_cons, tseitinStep, rpnStep,
                Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
              exact ⟨by omega, by omega, by simp at hcl; omega, hl, hvo, hfco⟩
            · obtain ⟨h1, h2⟩ := ih hrev' true (nv + 1) (nv :: tlT)
                ((2, ((nv, false), ((x, true), (0, false)))) ::
                  (2, ((nv, false), ((y, true), (0, false)))) ::
                  (3, ((nv, true), ((x, false), (y, false)))) :: cls) a true ((b1 && b2) :: tlR) rfl <|
                fun _ => ⟨by omega, by simp at hlen ⊢; omega,
                  fun v hm => by rcases List.mem_cons.mp hm with rfl | hm <;>
                    [omega; exact Nat.lt_succ_of_lt (hv v (by simp [hm]))],
                  fun fc hm => by
                    rcases List.mem_cons.mp hm with rfl | hm; · simp [FlexClauseValid]; omega
                    rcases List.mem_cons.mp hm with rfl | hm; · simp [FlexClauseValid]; omega
                    rcases List.mem_cons.mp hm with rfl | hm; · simp [FlexClauseValid]; omega
                    exact flexClauseValid_mono (Nat.le_succ nv) (hfc fc hm)⟩
              refine ⟨by simpa [tseitinStep, rpnStep, hxy] using h1, fun ht => ?_⟩
              obtain ⟨hge, hnv, hcl, hl, hvo, hfco⟩ := h2 (by simpa [tseitinStep, hxy] using ht)
              simp only [List.foldl_cons, List.length_cons, tseitinStep, rpnStep,
                Bool.not_true, Bool.false_eq_true, ↓reduceIte, hxy] at h1 ⊢
              exact ⟨by omega, by omega, by simp at hcl; omega, hl, hvo, hfco⟩
        · obtain ⟨h1, h2⟩ := ih hrev' true nv (k :: stkT) cls a true (a.testBit k :: stkR) rfl <|
            fun _ => ⟨hn, by simp [hlen],
              fun v hm => by rcases List.mem_cons.mp hm with rfl | hm <;> [omega; exact hv v hm], hfc⟩
          refine ⟨by simpa [tseitinStep, rpnStep] using h1, fun ht => ?_⟩
          obtain ⟨hge, hnv, hcl, hl, hvo, hfco⟩ := h2 (by simpa [tseitinStep] using ht)
          simp only [List.foldl_cons, List.length_cons, tseitinStep, rpnStep,
            Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
          exact ⟨hge, by omega, by omega, hl, hvo, hfco⟩

private theorem tseitin_forward_foldl (n : Nat) (rev : List Nat) (hrev : ∀ t ∈ rev, t < n + 3) :
    ∀ (nv : Nat) (stkT : List Nat) (cls : List RawFlexClause) (a : Nat) (stkR : List Bool) (ρ : Nat → Bool),
      n ≤ nv → (∀ k < n, ρ k = a.testBit k) → stkT.map ρ = stkR →
      (∀ v ∈ stkT, v < nv) → (∀ fc ∈ cls, FlexClauseValid nv fc ∧ evalFlexClause ρ fc) →
      (rev.foldl tseitinStep (true, (nv, (stkT, cls)))).1 = true →
      ∃ ρ' : Nat → Bool,
        (∀ v < nv, ρ' v = ρ v) ∧
        (rev.foldl tseitinStep (true, (nv, (stkT, cls)))).2.2.1.map ρ' =
          (rev.foldl (rpnStep a) (true, stkR)).2 ∧
        (∀ fc ∈ (rev.foldl tseitinStep (true, (nv, (stkT, cls)))).2.2.2, evalFlexClause ρ' fc) := by
  induction rev with
  | nil => intro _ _ _ _ _ ρ _ _ hmap _ hcls _; exact ⟨ρ, fun _ _ => rfl, hmap, fun fc hf => (hcls fc hf).2⟩
  | cons tok rev ih =>
      intro nv stkT cls a stkR ρ hn hρn hmap hv hcls houtT
      have htok : tok < n + 3 := hrev tok (by simp)
      have hrev' : ∀ t ∈ rev, t < n + 3 := fun t ht => hrev t (List.mem_cons_of_mem _ ht)
      have eval_upd {fc : RawFlexClause} {val : Bool} (hfv : FlexClauseValid nv fc)
          (hev : evalFlexClause ρ fc) : evalFlexClause (fun u => if u = nv then val else ρ u) fc := by
        unfold FlexClauseValid at hfv; unfold evalFlexClause at hev ⊢
        split_ifs at hfv hev ⊢
        · simpa [show fc.2.1.1 ≠ nv by omega] using hev
        · simpa [show fc.2.1.1 ≠ nv by omega, show fc.2.2.1.1 ≠ nv by omega] using hev
        · simpa [show fc.2.1.1 ≠ nv by omega, show fc.2.2.1.1 ≠ nv by omega,
            show fc.2.2.2.1 ≠ nv by omega] using hev
      have map_upd {l : List Nat} {val : Bool} (hlv : ∀ v ∈ l, v < nv) :
          l.map (fun u => if u = nv then val else ρ u) = l.map ρ :=
        List.map_congr_left fun v hvmem => by simp [(hlv v hvmem).ne]
      rcases tok with _ | _ | _ | k
      · let ρ1 : Nat → Bool := fun u => if u = nv then false else ρ u
        obtain ⟨ρ', hagree, hmap', hcls'⟩ := ih hrev' (nv + 1) (nv :: stkT)
          ((1, ((nv, false), ((0, false), (0, false)))) :: cls) a (false :: stkR) ρ1
          (by omega) (fun k hk => by simp [ρ1, show k ≠ nv by omega, hρn k hk])
          (by rw [List.map_cons]; simp only [ρ1, ↓reduceIte]; rw [map_upd hv, hmap])
          (fun v hm => by rcases List.mem_cons.mp hm with rfl | hm <;> [omega; exact Nat.lt_succ_of_lt (hv v hm)])
          (fun fc hm => by
            rcases List.mem_cons.mp hm with rfl | hm
            · exact ⟨by simp [FlexClauseValid], by simp [evalFlexClause, ρ1]⟩
            · exact ⟨flexClauseValid_mono (Nat.le_succ nv) (hcls fc hm).1, eval_upd (hcls fc hm).1 (hcls fc hm).2⟩)
          (by simpa [tseitinStep] using houtT)
        exact ⟨ρ', fun v hlt => by rw [hagree v (by omega)]; simp [ρ1, hlt.ne],
          by simpa [tseitinStep, rpnStep] using hmap', by simpa [tseitinStep] using hcls'⟩
      · rcases stkT with _ | ⟨x, tlT⟩
        · exact False.elim (tseitin_false_ne rev (by simpa [tseitinStep] using houtT))
        · rcases stkR with _ | ⟨b, tlR⟩; · simp at hmap
          simp only [List.map_cons, List.cons.injEq] at hmap; rcases hmap with ⟨hxb, htl_map⟩
          have hx := hv x (by simp); have htl_v : ∀ v ∈ tlT, v < nv := fun v h => hv v (List.mem_cons_of_mem _ h)
          let ρ1 : Nat → Bool := fun u => if u = nv then !b else ρ u
          obtain ⟨ρ', hagree, hmap', hcls'⟩ := ih hrev' (nv + 1) (nv :: tlT)
            ((2, ((nv, true), ((x, true), (0, false)))) ::
              (2, ((nv, false), ((x, false), (0, false)))) :: cls) a ((!b) :: tlR) ρ1
            (by omega) (fun k hk => by simp [ρ1, show k ≠ nv by omega, hρn k hk])
            (by simp [ρ1, map_upd htl_v, htl_map])
            (fun v hm => by rcases List.mem_cons.mp hm with rfl | hm <;> [omega; exact Nat.lt_succ_of_lt (htl_v v hm)])
            (fun fc hm => by
              rcases List.mem_cons.mp hm with rfl | hm
              · exact ⟨by simp [FlexClauseValid]; omega,
                  by simp only [evalFlexClause, ρ1, ↓reduceIte, hx.ne, hxb]; cases b <;> simp⟩
              rcases List.mem_cons.mp hm with rfl | hm
              · exact ⟨by simp [FlexClauseValid]; omega,
                  by simp only [evalFlexClause, ρ1, ↓reduceIte, hx.ne, hxb]; cases b <;> simp⟩
              exact ⟨flexClauseValid_mono (Nat.le_succ nv) (hcls fc hm).1, eval_upd (hcls fc hm).1 (hcls fc hm).2⟩)
            (by simpa [tseitinStep] using houtT)
          exact ⟨ρ', fun v hlt => by rw [hagree v (by omega)]; simp [ρ1, hlt.ne],
            by simpa [tseitinStep, rpnStep] using hmap', by simpa [tseitinStep] using hcls'⟩
      · rcases stkT with _ | ⟨x, _ | ⟨y, tlT⟩⟩
        · exact False.elim (tseitin_false_ne rev (by simpa [tseitinStep] using houtT))
        · exact False.elim (tseitin_false_ne rev (by simpa [tseitinStep] using houtT))
        · rcases stkR with _ | ⟨b1, _ | ⟨b2, tlR⟩⟩ <;> first | (simp at hmap; done) | skip
          simp only [List.map_cons, List.cons.injEq] at hmap; rcases hmap with ⟨hxb1, hyb2, htl_map⟩
          have hx := hv x (by simp); have hy := hv y (by simp)
          have htl_v : ∀ v ∈ tlT, v < nv := fun v h => hv v (by simp [h])
          let ρ1 : Nat → Bool := fun u => if u = nv then (b1 && b2) else ρ u
          have htl_succ : ∀ v ∈ nv :: tlT, v < nv + 1 := fun v hm => by
            rcases List.mem_cons.mp hm with rfl | hm <;> [omega; exact Nat.lt_succ_of_lt (htl_v v hm)]
          by_cases hxy : x = y
          · have hb12 : b1 = b2 := by rw [← hxb1, ← hyb2, hxy]
            obtain ⟨ρ', hagree, hmap', hcls'⟩ := ih hrev' (nv + 1) (nv :: tlT)
              ((2, ((nv, false), ((x, true), (0, false)))) ::
                (2, ((nv, true), ((x, false), (0, false)))) :: cls) a ((b1 && b2) :: tlR) ρ1
              (by omega) (fun k hk => by simp [ρ1, show k ≠ nv by omega, hρn k hk])
              (by simp [ρ1, map_upd htl_v, htl_map]) htl_succ
              (fun fc hm => by
                rcases List.mem_cons.mp hm with rfl | hm
                · exact ⟨by simp [FlexClauseValid]; omega,
                    by simp only [evalFlexClause, ρ1, ↓reduceIte, hx.ne, hxb1, hb12]; cases b2 <;> simp⟩
                rcases List.mem_cons.mp hm with rfl | hm
                · exact ⟨by simp [FlexClauseValid]; omega,
                    by simp only [evalFlexClause, ρ1, ↓reduceIte, hx.ne, hxb1, hb12]; cases b2 <;> simp⟩
                exact ⟨flexClauseValid_mono (Nat.le_succ nv) (hcls fc hm).1, eval_upd (hcls fc hm).1 (hcls fc hm).2⟩)
              (by simpa [tseitinStep, hxy] using houtT)
            exact ⟨ρ', fun v hlt => by rw [hagree v (by omega)]; simp [ρ1, hlt.ne],
              by simpa [tseitinStep, rpnStep, hxy] using hmap', by simpa [tseitinStep, hxy] using hcls'⟩
          · obtain ⟨ρ', hagree, hmap', hcls'⟩ := ih hrev' (nv + 1) (nv :: tlT)
              ((2, ((nv, false), ((x, true), (0, false)))) ::
                (2, ((nv, false), ((y, true), (0, false)))) ::
                (3, ((nv, true), ((x, false), (y, false)))) :: cls) a ((b1 && b2) :: tlR) ρ1
              (by omega) (fun k hk => by simp [ρ1, show k ≠ nv by omega, hρn k hk])
              (by simp [ρ1, map_upd htl_v, htl_map]) htl_succ
              (fun fc hm => by
                rcases List.mem_cons.mp hm with rfl | hm
                · exact ⟨by simp [FlexClauseValid]; omega,
                    by simp only [evalFlexClause, ρ1, ↓reduceIte, hx.ne, hxb1]; cases b1 <;> cases b2 <;> simp⟩
                rcases List.mem_cons.mp hm with rfl | hm
                · exact ⟨by simp [FlexClauseValid]; omega,
                    by simp only [evalFlexClause, ρ1, ↓reduceIte, hy.ne, hyb2]; cases b1 <;> cases b2 <;> simp⟩
                rcases List.mem_cons.mp hm with rfl | hm
                · exact ⟨by simp [FlexClauseValid]; omega,
                    by simp only [evalFlexClause, ρ1, ↓reduceIte, hx.ne, hy.ne, hxb1, hyb2]
                       cases b1 <;> cases b2 <;> simp⟩
                exact ⟨flexClauseValid_mono (Nat.le_succ nv) (hcls fc hm).1, eval_upd (hcls fc hm).1 (hcls fc hm).2⟩)
              (by simpa [tseitinStep, hxy] using houtT)
            exact ⟨ρ', fun v hlt => by rw [hagree v (by omega)]; simp [ρ1, hlt.ne],
              by simpa [tseitinStep, rpnStep, hxy] using hmap', by simpa [tseitinStep, hxy] using hcls'⟩
      · obtain ⟨ρ', hagree, hmap', hcls'⟩ := ih hrev' nv (k :: stkT) cls
          a (a.testBit k :: stkR) ρ hn hρn (by simp [hρn k (by omega), hmap])
          (fun v hm => by rcases List.mem_cons.mp hm with rfl | hm <;> [omega; exact hv v hm])
          hcls (by simpa [tseitinStep] using houtT)
        exact ⟨ρ', hagree, by simpa [tseitinStep, rpnStep] using hmap', by simpa [tseitinStep] using hcls'⟩

private theorem tseitin_clauses_subset (rev : List Nat) :
    ∀ (stT : TseitinState), (rev.foldl tseitinStep stT).1 = true →
      ∀ fc ∈ stT.2.2.2, fc ∈ (rev.foldl tseitinStep stT).2.2.2 := by
  induction rev with
  | nil => intro _ _ _ h; exact h
  | cons tok rev ih =>
      intro ⟨okT, nv, stkT, cls⟩ hout fc hfc
      cases okT
      · exact False.elim (tseitin_false_ne rev (by simpa [tseitinStep] using hout))
      · simp only [List.foldl_cons] at hout ⊢; apply ih _ hout
        rcases tok with _ | _ | _ | k
        · exact List.mem_cons_of_mem _ hfc
        · rcases stkT with _ | ⟨x, tlT⟩
          · exact False.elim (tseitin_false_ne rev (by simpa [tseitinStep] using hout))
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hfc)
        · rcases stkT with _ | ⟨x, _ | ⟨y, tlT⟩⟩
          · exact False.elim (tseitin_false_ne rev (by simpa [tseitinStep] using hout))
          · exact False.elim (tseitin_false_ne rev (by simpa [tseitinStep] using hout))
          · simp only [tseitinStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> simp [hfc]
        · exact hfc

private theorem tseitin_backward_foldl (n : Nat) (rev : List Nat) (hrev : ∀ t ∈ rev, t < n + 3) :
    ∀ (stT : TseitinState) (stR : Bool × List Bool) (ρ : Nat → Bool),
      stT.1 = true → stR.1 = true → stT.2.2.1.map ρ = stR.2 →
      (rev.foldl tseitinStep stT).1 = true →
      (∀ fc ∈ (rev.foldl tseitinStep stT).2.2.2, evalFlexClause ρ fc) →
      (rev.foldl tseitinStep stT).2.2.1.map ρ = (rev.foldl (rpnStep (packBoolFn ρ n)) stR).2 := by
  induction rev with
  | nil => intro _ _ _ _ _ hmap _ _; exact hmap
  | cons tok rev ih =>
      intro ⟨okT, nv, stkT, cls⟩ ⟨okR, stkR⟩ ρ hokT hokR hmap houtT hsat
      have htok : tok < n + 3 := hrev tok (by simp)
      have hrev' : ∀ t ∈ rev, t < n + 3 := fun t ht => hrev t (List.mem_cons_of_mem _ ht)
      dsimp only at hokT hokR hmap houtT hsat; subst hokT; subst hokR
      have hsub := fun {fc} (h : fc ∈ (tseitinStep (true, (nv, (stkT, cls))) tok).2.2.2) =>
        hsat fc (tseitin_clauses_subset rev _ (by simpa using houtT) fc h)
      rcases tok with _ | _ | _ | k
      · have hnv0 : ρ nv = false := by
          simpa [evalFlexClause] using hsub (by simp [tseitinStep] : (1, ((nv, false), ((0, false), (0, false)))) ∈ _)
        simpa [tseitinStep, rpnStep] using ih hrev' _ (true, false :: stkR) ρ rfl rfl
          (by simp [hnv0, hmap]) (by simpa [tseitinStep] using houtT) (by simpa [tseitinStep] using hsat)
      · rcases stkT with _ | ⟨x, tlT⟩
        · exact False.elim (tseitin_false_ne rev (by simpa [tseitinStep] using houtT))
        · rcases stkR with _ | ⟨b, tlR⟩; · simp at hmap
          simp only [List.map_cons, List.cons.injEq] at hmap; rcases hmap with ⟨hxb, htl⟩
          have hcl1 := hsub (by simp [tseitinStep] : (2, ((nv, true), ((x, true), (0, false)))) ∈ _)
          have hcl2 := hsub (by simp [tseitinStep] : (2, ((nv, false), ((x, false), (0, false)))) ∈ _)
          simp only [evalFlexClause, ↓reduceIte, hxb] at hcl1 hcl2
          have hnv_eq : ρ nv = !b := by revert hcl1 hcl2; cases ρ nv <;> cases b <;> decide
          simpa [tseitinStep, rpnStep] using ih hrev' _ (true, (!b) :: tlR) ρ rfl rfl
            (by simp [hnv_eq, htl]) (by simpa [tseitinStep] using houtT) (by simpa [tseitinStep] using hsat)
      · rcases stkT with _ | ⟨x, _ | ⟨y, tlT⟩⟩
        · exact False.elim (tseitin_false_ne rev (by simpa [tseitinStep] using houtT))
        · exact False.elim (tseitin_false_ne rev (by simpa [tseitinStep] using houtT))
        · rcases stkR with _ | ⟨b1, _ | ⟨b2, tlR⟩⟩ <;> first | (simp at hmap; done) | skip
          simp only [List.map_cons, List.cons.injEq] at hmap; rcases hmap with ⟨hxb1, hyb2, htl⟩
          by_cases hxy : x = y
          · have hb12 : b1 = b2 := by rw [← hxb1, ← hyb2, hxy]
            have hcl1 := hsub (by simp [tseitinStep, hxy] : (2, ((nv, false), ((x, true), (0, false)))) ∈ _)
            have hcl2 := hsub (by simp [tseitinStep, hxy] : (2, ((nv, true), ((x, false), (0, false)))) ∈ _)
            simp only [evalFlexClause, ↓reduceIte, hxb1, hb12] at hcl1 hcl2
            have hnv_eq : ρ nv = (b1 && b2) := by rw [hb12]; revert hcl1 hcl2; cases ρ nv <;> cases b2 <;> decide
            simpa [tseitinStep, rpnStep, hxy] using ih hrev' _ (true, (b1 && b2) :: tlR) ρ rfl rfl
              (by simp [hnv_eq, htl]) (by simpa [tseitinStep, hxy] using houtT)
              (by simpa [tseitinStep, hxy] using hsat)
          · have hcl1 := hsub (by simp [tseitinStep, hxy] : (2, ((nv, false), ((x, true), (0, false)))) ∈ _)
            have hcl2 := hsub (by simp [tseitinStep, hxy] : (2, ((nv, false), ((y, true), (0, false)))) ∈ _)
            have hcl3 := hsub (by simp [tseitinStep, hxy] : (3, ((nv, true), ((x, false), (y, false)))) ∈ _)
            simp only [evalFlexClause, ↓reduceIte, hxb1, hyb2] at hcl1 hcl2 hcl3
            have hnv_eq : ρ nv = (b1 && b2) := by revert hcl1 hcl2 hcl3; cases ρ nv <;> cases b1 <;> cases b2 <;> decide
            simpa [tseitinStep, rpnStep, hxy] using ih hrev' _ (true, (b1 && b2) :: tlR) ρ rfl rfl
              (by simp [hnv_eq, htl]) (by simpa [tseitinStep, hxy] using houtT)
              (by simpa [tseitinStep, hxy] using hsat)
      · have hbit := testBit_packBoolFn ρ n k (by omega)
        simpa [tseitinStep, rpnStep] using ih hrev' _ (true, (packBoolFn ρ n).testBit k :: stkR) ρ rfl rfl
          (by simp [hbit, hmap]) (by simpa [tseitinStep] using houtT) (by simpa [tseitinStep] using hsat)

/-- `canonicalUnsat3SAT` is valid and unsatisfiable. -/
theorem canonicalUnsat3SAT_valid_unsat :
    ∃ h : Raw3SATValid canonicalUnsat3SAT, ¬ (canonicalUnsat3SAT.toThreeSAT h).Satisfiable := by
  have hv : Raw3SATValid canonicalUnsat3SAT := by
    refine ⟨by decide, fun cl hcl => ?_⟩
    simp only [canonicalUnsat3SAT, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  refine ⟨hv, fun ⟨σ, hσ⟩ => ?_⟩
  let i0 : Fin (canonicalUnsat3SAT.toThreeSAT hv).p := ⟨0, by change 0 < 3; decide⟩
  let i1 : Fin (canonicalUnsat3SAT.toThreeSAT hv).p := ⟨1, by change 1 < 3; decide⟩
  let i2 : Fin (canonicalUnsat3SAT.toThreeSAT hv).p := ⟨2, by change 2 < 3; decide⟩
  have hcl_contra (j : Fin 8) (b0 b1 b2 : Bool)
      (hj : (canonicalUnsat3SAT.toThreeSAT hv).lits ⟨j.val, j.isLt⟩ 0 = (i0, b0) ∧
            (canonicalUnsat3SAT.toThreeSAT hv).lits ⟨j.val, j.isLt⟩ 1 = (i1, b1) ∧
            (canonicalUnsat3SAT.toThreeSAT hv).lits ⟨j.val, j.isLt⟩ 2 = (i2, b2))
      (h0 : σ i0 ≠ b0) (h1 : σ i1 ≠ b1) (h2 : σ i2 ≠ b2) : False := by
    obtain ⟨a, ha⟩ := hσ ⟨j.val, j.isLt⟩
    fin_cases a <;> [exact h0 (by simpa [hj.1] using ha);
      exact h1 (by simpa [hj.2.1] using ha); exact h2 (by simpa [hj.2.2] using ha)]
  cases h0 : σ i0 <;> cases h1 : σ i1 <;> cases h2 : σ i2
  · exact hcl_contra 0 true true true ⟨rfl, rfl, rfl⟩ (by simp [h0]) (by simp [h1]) (by simp [h2])
  · exact hcl_contra 1 true true false ⟨rfl, rfl, rfl⟩ (by simp [h0]) (by simp [h1]) (by simp [h2])
  · exact hcl_contra 2 true false true ⟨rfl, rfl, rfl⟩ (by simp [h0]) (by simp [h1]) (by simp [h2])
  · exact hcl_contra 3 true false false ⟨rfl, rfl, rfl⟩ (by simp [h0]) (by simp [h1]) (by simp [h2])
  · exact hcl_contra 4 false true true ⟨rfl, rfl, rfl⟩ (by simp [h0]) (by simp [h1]) (by simp [h2])
  · exact hcl_contra 5 false true false ⟨rfl, rfl, rfl⟩ (by simp [h0]) (by simp [h1]) (by simp [h2])
  · exact hcl_contra 6 false false true ⟨rfl, rfl, rfl⟩ (by simp [h0]) (by simp [h1]) (by simp [h2])
  · exact hcl_contra 7 false false false ⟨rfl, rfl, rfl⟩ (by simp [h0]) (by simp [h1]) (by simp [h2])

/-- `compileSatWordTo3SAT xs` always produces a valid `Raw3SAT` instance with linear size bounds
`p ≤ xs.length + 3` and `q ≤ 12 * xs.length + 8`. -/
theorem compileSatWordTo3SAT_valid_and_bounds (xs : Word) :
    Raw3SATValid (compileSatWordTo3SAT xs) ∧
    (compileSatWordTo3SAT xs).1 ≤ xs.length + 3 ∧
    (compileSatWordTo3SAT xs).2.length ≤ 12 * xs.length + 8 := by
  have hunsat := canonicalUnsat3SAT_valid_unsat.choose
  have htok := tokenize_invariant xs
  unfold compileSatWordTo3SAT; dsimp only
  split_ifs with hph hok
  · let n := (tokenize xs).2.1
    let rev := (tokenize xs).2.2.2
    let res := rev.foldl tseitinStep (true, (n, ([], [])))
    obtain ⟨_, hnv_le, hcls_le, _, hv_stk, hfc_cls⟩ :=
      (tseitin_lockstep_foldl n rev htok.2 true n [] [] 0 true [] rfl (by simp)).2 hok
    rcases hstk : res.2.2.1 with _ | ⟨root, _ | _⟩
    · exact ⟨hunsat, by simp [canonicalUnsat3SAT], by simp [canonicalUnsat3SAT]⟩
    · have hroot : root < res.2.1 := hv_stk root (by change root ∈ res.2.2.1; rw [hstk]; simp)
      have hpad_valid : ∀ fc, FlexClauseValid res.2.1 fc →
          ∀ cl ∈ padFlexClause res.2.1 (res.2.1 + 1) fc,
            cl.1.1 < res.2.1 + 2 ∧ cl.2.1.1 < res.2.1 + 2 ∧ cl.2.2.1 < res.2.1 + 2 ∧
            cl.1.1 ≠ cl.2.1.1 ∧ cl.1.1 ≠ cl.2.2.1 ∧ cl.2.1.1 ≠ cl.2.2.1 := by
        intro fc hfv cl hcl; unfold FlexClauseValid at hfv; unfold padFlexClause at hcl; dsimp only at hcl
        split_ifs at hfv hcl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
        · rcases hcl with rfl | rfl | rfl | rfl <;>
            (dsimp only; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩)
        · rcases hcl with rfl | rfl <;>
            (dsimp only; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩)
        · rcases hcl with rfl
          dsimp only; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      have hpad_len : ∀ L : List RawFlexClause,
          (L.flatMap (padFlexClause res.2.1 (res.2.1 + 1))).length ≤ 4 * L.length := by
        intro L; induction L with
        | nil => simp
        | cons fc tl ih =>
            rw [List.flatMap_cons, List.length_append, List.length_cons]
            have : (padFlexClause res.2.1 (res.2.1 + 1) fc).length ≤ 4 := by
              unfold padFlexClause; split_ifs <;> simp
            omega
      have hnv_le' : res.2.1 ≤ n + rev.length := hnv_le
      have hcls_le' : res.2.2.2.length ≤ 3 * rev.length := by simpa using hcls_le
      have htok1 : n + rev.length ≤ xs.length := htok.1
      refine ⟨⟨by dsimp only; omega, fun cl hcl => ?_⟩, ?_, ?_⟩
      · obtain ⟨fc, hfc, hmem⟩ := List.mem_flatMap.mp hcl
        rcases List.mem_cons.mp hfc with rfl | hfc
        · exact hpad_valid _ (by simp [FlexClauseValid, hroot]) cl hmem
        · exact hpad_valid _ (hfc_cls fc hfc) cl hmem
      · change res.2.1 + 2 ≤ xs.length + 3; omega
      · have hfl := hpad_len ((1, ((root, true), ((0, false), (0, false)))) :: res.2.2.2)
        simp only [List.length_cons] at hfl
        change (((1, ((root, true), ((0, false), (0, false)))) :: res.2.2.2).flatMap
          (padFlexClause res.2.1 (res.2.1 + 1))).length ≤ 12 * xs.length + 8
        omega
    · exact ⟨hunsat, by simp [canonicalUnsat3SAT], by simp [canonicalUnsat3SAT]⟩
  · exact ⟨hunsat, by simp [canonicalUnsat3SAT], by simp [canonicalUnsat3SAT]⟩
  · exact ⟨hunsat, by simp [canonicalUnsat3SAT], by simp [canonicalUnsat3SAT]⟩

/-- **Exact Equisatisfiability of the Inline Tseitin Compiler:** `SATCertificate.satWord xs = true`
if and only if the compiled 3-SAT instance `compileSatWordTo3SAT xs` is satisfiable. -/
theorem compileSatWordTo3SAT_sat_iff (xs : Word) :
    satWord xs = true ↔
      ((compileSatWordTo3SAT xs).toThreeSAT
        (compileSatWordTo3SAT_valid_and_bounds xs).1).Satisfiable := by
  rw [← satWordRPN_eq_satWord, satWordRPN]
  have hunsat_not : ∀ h : Raw3SATValid canonicalUnsat3SAT,
      ¬ (canonicalUnsat3SAT.toThreeSAT h).Satisfiable := fun h => by
    obtain ⟨h0, hnot⟩ := canonicalUnsat3SAT_valid_unsat; exact hnot
  have hsat_congr : ∀ (r1 r2 : Raw3SAT) (h1 : Raw3SATValid r1) (h2 : Raw3SATValid r2), r1 = r2 →
      ((r1.toThreeSAT h1).Satisfiable ↔ (r2.toThreeSAT h2).Satisfiable) := by
    rintro r _ h1 h2 rfl; exact Iff.rfl
  have fallback_unsat (hcomp : compileSatWordTo3SAT xs = canonicalUnsat3SAT)
      (hfalse : ((tokenize xs).1 == 1 && (List.range (2 ^ (tokenize xs).2.1)).any fun a =>
        evalFormulaNat xs a == some true) = false) :
      ((tokenize xs).1 == 1 && (List.range (2 ^ (tokenize xs).2.1)).any fun a =>
        evalFormulaNat xs a == some true) = true ↔
      ((compileSatWordTo3SAT xs).toThreeSAT
        (compileSatWordTo3SAT_valid_and_bounds xs).1).Satisfiable := by
    rw [hfalse]; constructor
    · intro h; simp at h
    · intro hsat; exfalso
      exact hunsat_not _ ((hsat_congr _ _ _ (hcomp ▸ (compileSatWordTo3SAT_valid_and_bounds xs).1) hcomp).mp hsat)
  have htok := tokenize_invariant xs
  by_cases hph : (tokenize xs).1 = 1
  · let n := (tokenize xs).2.1
    let rev := (tokenize xs).2.2.2
    let res := rev.foldl tseitinStep (true, (n, ([], [])))
    have hlock := fun a => tseitin_lockstep_foldl n rev htok.2 true n [] [] a true [] rfl (by simp)
    by_cases hok : res.1 = true
    · rcases hstk : res.2.2.1 with _ | ⟨root, _ | ⟨r2, tl⟩⟩
      · refine fallback_unsat (by simp [compileSatWordTo3SAT, hph, hok, res, rev, n, hstk]) ?_
        have hnone : ∀ a, evalFormulaNat xs a = none := fun a => by
          unfold evalFormulaNat; simp only [hph, ↓reduceIte]
          have hr1 : (rev.foldl (rpnStep a) (true, [])).1 = true := (hlock a).1.symm.trans hok
          have hrnil : (rev.foldl (rpnStep a) (true, [])).2 = [] :=
            List.eq_nil_of_length_eq_zero (by rw [← ((hlock a).2 hok).2.2.2.1, hstk]; rfl)
          change (if (rev.foldl (rpnStep a) (true, [])).1 = true then _ else none) = none
          simp only [hr1, ↓reduceIte]; rw [hrnil]
        simp [hph, hnone]
      · let nv := res.2.1
        let rootCl : RawFlexClause := (1, ((root, true), ((0, false), (0, false))))
        let allFlex := rootCl :: res.2.2.2
        have hcomp_eq : compileSatWordTo3SAT xs =
            (nv + 2, allFlex.flatMap (padFlexClause nv (nv + 1))) := by
          simp [compileSatWordTo3SAT, hph, hok, res, rev, n, hstk, nv, allFlex, rootCl]
        have pad_sat_iff (ρ : Fin (nv + 2) → Bool) (fc : RawFlexClause) (hfv : FlexClauseValid nv fc) :
            (∀ cl ∈ padFlexClause nv (nv + 1) fc,
              ∀ h1 h2 h3, ρ ⟨cl.1.1, h1⟩ = cl.1.2 ∨ ρ ⟨cl.2.1.1, h2⟩ = cl.2.1.2 ∨
                ρ ⟨cl.2.2.1, h3⟩ = cl.2.2.2) ↔
            evalFlexClause (fun u => if h : u < nv + 2 then ρ ⟨u, h⟩ else false) fc := by
          unfold FlexClauseValid at hfv; unfold padFlexClause evalFlexClause; dsimp only
          by_cases h1c : fc.1 = 1
          · simp only [h1c, ↓reduceIte] at hfv ⊢
            have hlt : fc.2.1.1 < nv + 2 := (by omega)
            have hu_lt : nv < nv + 2 := (by omega); have hv_lt : nv + 1 < nv + 2 := (by omega)
            simp only [hlt, ↓reduceDIte]; constructor
            · intro h; cases hu : ρ ⟨nv, hu_lt⟩ <;> cases hv : ρ ⟨nv + 1, hv_lt⟩
              · simpa [hu, hv] using h (fc.2.1, ((nv, true), (nv + 1, true))) (by simp) hlt hu_lt hv_lt
              · simpa [hu, hv] using h (fc.2.1, ((nv, true), (nv + 1, false))) (by simp) hlt hu_lt hv_lt
              · simpa [hu, hv] using h (fc.2.1, ((nv, false), (nv + 1, true))) (by simp) hlt hu_lt hv_lt
              · simpa [hu, hv] using h (fc.2.1, ((nv, false), (nv + 1, false))) (by simp) hlt hu_lt hv_lt
            · intro h cl hcl _ _ _; simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
              rcases hcl with rfl | rfl | rfl | rfl <;> exact Or.inl h
          · simp only [h1c, ↓reduceIte] at hfv ⊢
            by_cases h2c : fc.1 = 2
            · simp only [h2c, ↓reduceIte] at hfv ⊢
              have hlt1 : fc.2.1.1 < nv + 2 := (by omega); have hlt2 : fc.2.2.1.1 < nv + 2 := (by omega)
              have hu_lt : nv < nv + 2 := (by omega)
              simp only [hlt1, hlt2, ↓reduceDIte]; constructor
              · intro h; cases hu : ρ ⟨nv, hu_lt⟩
                · simpa [hu] using h (fc.2.1, (fc.2.2.1, (nv, true))) (by simp) hlt1 hlt2 hu_lt
                · simpa [hu] using h (fc.2.1, (fc.2.2.1, (nv, false))) (by simp) hlt1 hlt2 hu_lt
              · intro h cl hcl _ _ _; simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
                rcases hcl with rfl | rfl <;> rcases h with h1 | h2 <;>
                  [exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inl h1; exact Or.inr (Or.inl h2)]
            · simp only [h2c, ↓reduceIte] at hfv ⊢
              have hlt1 : fc.2.1.1 < nv + 2 := (by omega); have hlt2 : fc.2.2.1.1 < nv + 2 := (by omega)
              have hlt3 : fc.2.2.2.1 < nv + 2 := (by omega)
              simp only [hlt1, hlt2, hlt3, ↓reduceDIte]
              exact ⟨fun h => h _ (by simp) hlt1 hlt2 hlt3, fun h cl hcl _ _ _ => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl; rcases hcl with rfl; exact h⟩
        have hvalid_allFlex : ∀ fc ∈ allFlex, FlexClauseValid nv fc := fun fc hfc => by
          obtain ⟨_, _, _, _, hv_stk, hfc_cls⟩ := (hlock 0).2 hok
          rcases List.mem_cons.mp hfc with rfl | hfc
          · have hrt : root < nv := hv_stk root (by change root ∈ res.2.2.1; rw [hstk]; simp)
            simp [rootCl, FlexClauseValid, hrt]
          · exact hfc_cls fc hfc
        have hsat_iff_flex :
            ((compileSatWordTo3SAT xs).toThreeSAT
              (compileSatWordTo3SAT_valid_and_bounds xs).1).Satisfiable ↔
            ∃ ρ : Nat → Bool, ∀ fc ∈ allFlex, evalFlexClause ρ fc := by
          have hv_comp : Raw3SATValid (nv + 2, allFlex.flatMap (padFlexClause nv (nv + 1))) :=
            hcomp_eq ▸ (compileSatWordTo3SAT_valid_and_bounds xs).1
          rw [hsat_congr _ _ _ hv_comp hcomp_eq]; constructor
          · rintro ⟨σ, hσ⟩
            refine ⟨fun u => if h : u < nv + 2 then σ ⟨u, h⟩ else false, fun fc hfc => ?_⟩
            exact (pad_sat_iff σ fc (hvalid_allFlex fc hfc)).mp fun cl hcl h1 h2 h3 => by
              obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp (List.mem_flatMap.mpr ⟨fc, hfc, hcl⟩)
              obtain ⟨a, ha⟩ := hσ ⟨idx, hidx_lt⟩
              fin_cases a
              · exact Or.inl (by simpa [Raw3SAT.toThreeSAT, hidx_eq] using ha)
              · exact Or.inr (Or.inl (by simpa [Raw3SAT.toThreeSAT, hidx_eq] using ha))
              · exact Or.inr (Or.inr (by simpa [Raw3SAT.toThreeSAT, hidx_eq] using ha))
          · rintro ⟨ρ, hρ⟩
            let σ : Fin (nv + 2) → Bool := fun i => ρ i.val
            refine ⟨σ, fun j => ?_⟩
            have hmem := List.getElem_mem j.isLt
            obtain ⟨fc, hfc, hcl⟩ := List.mem_flatMap.mp hmem
            have hev_ext : evalFlexClause (fun u => if h : u < nv + 2 then σ ⟨u, h⟩ else false) fc := by
              have hfv := hvalid_allFlex fc hfc; have hev := hρ fc hfc
              unfold FlexClauseValid at hfv; unfold evalFlexClause at hev ⊢
              split_ifs at hfv hev ⊢
              · simpa [σ, show fc.2.1.1 < nv + 2 by omega] using hev
              · simpa [σ, show fc.2.1.1 < nv + 2 by omega, show fc.2.2.1.1 < nv + 2 by omega] using hev
              · simpa [σ, show fc.2.1.1 < nv + 2 by omega, show fc.2.2.1.1 < nv + 2 by omega,
                  show fc.2.2.2.1 < nv + 2 by omega] using hev
            have hclv := hv_comp.2 _ hmem
            rcases (pad_sat_iff σ fc (hvalid_allFlex fc hfc)).mpr hev_ext _ hcl hclv.1 hclv.2.1 hclv.2.2.1 with
              h0 | h1 | h2
            · exact ⟨0, h0⟩
            · exact ⟨1, h1⟩
            · exact ⟨2, h2⟩
        rw [hsat_iff_flex]
        simp only [hph, beq_self_eq_true, Bool.true_and, List.any_eq_true, List.mem_range, beq_iff_eq]
        constructor
        · rintro ⟨a, _, ha⟩
          unfold evalFormulaNat at ha; simp only [hph, ↓reduceIte] at ha
          have hr1 : (rev.foldl (rpnStep a) (true, [])).1 = true := (hlock a).1.symm.trans hok
          change (if (rev.foldl (rpnStep a) (true, [])).1 = true then _ else none) = some true at ha
          simp only [hr1, ↓reduceIte] at ha
          rcases hr2 : (rev.foldl (rpnStep a) (true, [])).2 with _ | ⟨b, _ | _⟩
          · rw [hr2] at ha; simp at ha
          · rw [hr2] at ha; have hb : b = true := by simpa using ha
            subst hb
            obtain ⟨ρ', _, hmap', hcls'⟩ := tseitin_forward_foldl n rev htok.2
              n [] [] a [] (fun k => a.testBit k) (le_refl n) (fun _ _ => rfl) rfl (by simp) (by simp) hok
            refine ⟨ρ', fun fc hfc => ?_⟩
            rcases List.mem_cons.mp hfc with rfl | hfc
            · change ρ' root = true
              have hm : [root].map ρ' = [true] := by
                change res.2.2.1.map ρ' = (rev.foldl (rpnStep a) (true, [])).2 at hmap'; rwa [hstk, hr2] at hmap'
              simpa using hm
            · exact hcls' fc hfc
          · rw [hr2] at ha; simp at ha
        · rintro ⟨ρ, hρ⟩
          refine ⟨packBoolFn ρ n, packBoolFn_lt ρ n, ?_⟩
          have hroot_true : ρ root = true := by simpa [rootCl, evalFlexClause] using hρ rootCl (by simp [allFlex])
          have hmap := tseitin_backward_foldl n rev htok.2 (true, (n, ([], []))) (true, []) ρ
            rfl rfl rfl hok (fun fc hfc => hρ fc (List.mem_cons_of_mem _ hfc))
          have hr1 : (rev.foldl (rpnStep (packBoolFn ρ n)) (true, [])).1 = true :=
            (hlock (packBoolFn ρ n)).1.symm.trans hok
          have hr2 : (rev.foldl (rpnStep (packBoolFn ρ n)) (true, [])).2 = [true] := by
            change res.2.2.1.map ρ = _ at hmap; rw [← hmap, hstk]; simp [hroot_true]
          unfold evalFormulaNat; simp only [hph, ↓reduceIte]
          change (if (rev.foldl (rpnStep (packBoolFn ρ n)) (true, [])).1 = true then
            match (rev.foldl (rpnStep (packBoolFn ρ n)) (true, [])).2 with
            | [b] => some b | _ => none else none) = some true
          simp only [hr1, ↓reduceIte, hr2]
      · refine fallback_unsat (by simp [compileSatWordTo3SAT, hph, hok, res, rev, n, hstk]) ?_
        have hnone : ∀ a, evalFormulaNat xs a = none := fun a => by
          unfold evalFormulaNat; simp only [hph, ↓reduceIte]
          have hr1 : (rev.foldl (rpnStep a) (true, [])).1 = true := (hlock a).1.symm.trans hok
          have hrlen : (rev.foldl (rpnStep a) (true, [])).2.length = tl.length + 2 := by
            rw [← ((hlock a).2 hok).2.2.2.1, hstk]; simp
          change (if (rev.foldl (rpnStep a) (true, [])).1 = true then _ else none) = none
          simp only [hr1, ↓reduceIte]
          rcases h : (rev.foldl (rpnStep a) (true, [])).2 with _ | ⟨_, _ | _⟩ <;> first | rfl | (simp [h] at hrlen)
        simp [hph, hnone]
    · have hokf : res.1 = false := by cases h : res.1 <;> simp_all
      refine fallback_unsat (by simp [compileSatWordTo3SAT, hph, hokf, res, rev, n]) ?_
      have hnone : ∀ a, evalFormulaNat xs a = none := fun a => by
        unfold evalFormulaNat; simp only [hph, ↓reduceIte]
        have hr1 : (rev.foldl (rpnStep a) (true, [])).1 = false := (hlock a).1.symm.trans hokf
        change (if (rev.foldl (rpnStep a) (true, [])).1 = true then _ else none) = none; simp [hr1]
      simp [hph, hnone]
  · exact fallback_unsat (by simp [compileSatWordTo3SAT, hph]) (by simp [beq_false_of_ne hph])

section PrimrecTseitin
open Primrec

private theorem tokStep_primrec' : Primrec₂ tokStep := by
  have ph : Primrec (fun p : TokState × Bool => p.1.1) := fst.comp fst
  have n : Primrec (fun p : TokState × Bool => p.1.2.1) := fst.comp (snd.comp fst)
  have cur : Primrec (fun p : TokState × Bool => p.1.2.2.1) := fst.comp (snd.comp (snd.comp fst))
  have rev : Primrec (fun p : TokState × Bool => p.1.2.2.2) := snd.comp (snd.comp (snd.comp fst))
  have b : Primrec (fun p : TokState × Bool => p.2) := snd
  let mk {cph cn ccur : TokState × Bool → Nat} {crev : TokState × Bool → List Nat}
      (hph : Primrec cph) (hn : Primrec cn) (hcur : Primrec ccur)
      (hrev : Primrec crev) : Primrec (fun p : TokState × Bool => (cph p, (cn p, (ccur p, crev p)))) :=
    hph.pair (hn.pair (hcur.pair hrev))
  have err := mk (const 6) (const 0) (const 0) (const ([] : List Nat))
  have br0 := cond b (mk (const 0) (succ.comp n) (const 0) (const [])) (mk (const 1) n (const 0) (const []))
  have br1 := cond b (mk (const 3) n (const 0) rev) (mk (const 2) n (const 0) rev)
  have br2 := cond b (mk (const 1) n (const 0) (list_cons.comp (const 1) rev))
    (mk (const 1) n (const 0) (list_cons.comp (const 0) rev))
  have br3 := cond b (mk (const 4) n (const 0) rev) (mk (const 1) n (const 0) (list_cons.comp (const 2) rev))
  have br4 := cond b (mk (const 5) n (const 0) rev) err
  have br5 := cond b (mk (const 5) n (succ.comp cur) rev)
    (Primrec.ite (nat_lt.comp cur n)
      (mk (const 1) n (const 0) (list_cons.comp (nat_add.comp cur (const 3)) rev)) err)
  refine (Primrec.ite (Primrec.eq.comp ph (const 0)) br0 <|
    Primrec.ite (Primrec.eq.comp ph (const 1)) br1 <|
    Primrec.ite (Primrec.eq.comp ph (const 2)) br2 <|
    Primrec.ite (Primrec.eq.comp ph (const 3)) br3 <|
    Primrec.ite (Primrec.eq.comp ph (const 4)) br4 <|
    Primrec.ite (Primrec.eq.comp ph (const 5)) br5 err).of_eq fun ⟨⟨phv, nv, curv, revv⟩, bit⟩ => ?_
  match phv with
  | 0 | 1 | 2 | 3 | 4 | 5 => simp [tokStep, Bool.cond_eq_ite]
  | _ + 6 => simp [tokStep]

private theorem tokenize_primrec' : Primrec tokenize :=
  list_foldl Primrec.id (const (0, (0, (0, []))))
    (tokStep_primrec'.comp (fst.comp snd) (snd.comp snd)).to₂

private theorem tseitinStep_primrec : Primrec₂ tseitinStep := by
  let Dom := TseitinState × Nat
  have ok : Primrec (fun p : Dom => p.1.1) := fst.comp fst
  have nv : Primrec (fun p : Dom => p.1.2.1) := fst.comp (snd.comp fst)
  have stk : Primrec (fun p : Dom => p.1.2.2.1) := fst.comp (snd.comp (snd.comp fst))
  have cls : Primrec (fun p : Dom => p.1.2.2.2) := snd.comp (snd.comp (snd.comp fst))
  have tok : Primrec (fun p : Dom => p.2) := snd
  have fail : Primrec (fun _ : Dom => (false, (0, (([] : List Nat), ([] : List RawFlexClause))))) := const _
  let dL : RawLit := (0, false)
  let mkF {ft : Dom → Nat} {fl0 fl1 fl2 : Dom → RawLit}
      (ht : Primrec ft) (h0 : Primrec fl0) (h1 : Primrec fl1) (h2 : Primrec fl2) :
      Primrec (fun p : Dom => (ft p, (fl0 p, (fl1 p, fl2 p)))) :=
    ht.pair (h0.pair (h1.pair h2))
  have hd1 := option_getD.comp (list_head?.comp stk) (const 0)
  have tl1 := list_tail.comp stk
  have hd2 := option_getD.comp (list_head?.comp tl1) (const 0)
  have tl2 := list_tail.comp tl1
  have c0 := (const true).pair ((succ.comp nv).pair ((list_cons.comp nv stk).pair
    (list_cons.comp (mkF (const 1) (nv.pair (const false)) (const dL) (const dL)) cls)))
  have c1_body := (const true).pair ((succ.comp nv).pair ((list_cons.comp nv tl1).pair
    (list_cons.comp (mkF (const 2) (nv.pair (const true)) (hd1.pair (const true)) (const dL))
      (list_cons.comp (mkF (const 2) (nv.pair (const false)) (hd1.pair (const false)) (const dL)) cls))))
  have c1 := Primrec.ite (nat_le.comp (const 1) (list_length.comp stk)) c1_body fail
  have c2_eq := (const true).pair ((succ.comp nv).pair ((list_cons.comp nv tl2).pair
    (list_cons.comp (mkF (const 2) (nv.pair (const false)) (hd1.pair (const true)) (const dL))
      (list_cons.comp (mkF (const 2) (nv.pair (const true)) (hd1.pair (const false)) (const dL)) cls))))
  have c2_ne := (const true).pair ((succ.comp nv).pair ((list_cons.comp nv tl2).pair
    (list_cons.comp (mkF (const 2) (nv.pair (const false)) (hd1.pair (const true)) (const dL))
      (list_cons.comp (mkF (const 2) (nv.pair (const false)) (hd2.pair (const true)) (const dL))
        (list_cons.comp (mkF (const 3) (nv.pair (const true)) (hd1.pair (const false))
          (hd2.pair (const false))) cls)))))
  have c2 := Primrec.ite (nat_le.comp (const 2) (list_length.comp stk))
    (Primrec.ite (Primrec.eq.comp hd1 hd2) c2_eq c2_ne) fail
  have cvar := (const true).pair (nv.pair ((list_cons.comp (nat_sub.comp tok (const 3)) stk).pair cls))
  refine (cond (Primrec.not.comp ok) fail <|
    Primrec.ite (Primrec.eq.comp tok (const 0)) c0 <|
    Primrec.ite (Primrec.eq.comp tok (const 1)) c1 <|
    Primrec.ite (Primrec.eq.comp tok (const 2)) c2 cvar).of_eq
    fun ⟨⟨okv, nvv, stkv, clsv⟩, tokv⟩ => ?_
  cases okv
  · simp [tseitinStep]
  · rcases tokv with _ | _ | _ | k
    · simp [tseitinStep, dL]
    · rcases stkv with _ | ⟨x, tl⟩ <;> simp [tseitinStep, dL]
    · rcases stkv with _ | ⟨x, _ | ⟨y, tl⟩⟩ <;> first | (simp [tseitinStep]; done) | skip
      by_cases hxy : x = y <;> simp [tseitinStep, dL, hxy]
    · simp [tseitinStep]

private theorem padFlexClause_primrec :
    Primrec (fun a : (Nat × Nat) × RawFlexClause => padFlexClause a.1.1 a.1.2 a.2) := by
  let Dom := (Nat × Nat) × RawFlexClause
  have u : Primrec (fun a : Dom => a.1.1) := fst.comp fst; have v : Primrec (fun a : Dom => a.1.2) := snd.comp fst
  have tag : Primrec (fun a : Dom => a.2.1) := fst.comp snd
  have l0 : Primrec (fun a : Dom => a.2.2.1) := fst.comp (snd.comp snd)
  have l1 : Primrec (fun a : Dom => a.2.2.2.1) := fst.comp (snd.comp (snd.comp snd))
  have l2 : Primrec (fun a : Dom => a.2.2.2.2) := snd.comp (snd.comp (snd.comp snd))
  have ut := u.pair (const true); have uf := u.pair (const false)
  have vt := v.pair (const true); have vf := v.pair (const false)
  have br1 := list_cons.comp (l0.pair (ut.pair vt)) <| list_cons.comp (l0.pair (ut.pair vf)) <|
    list_cons.comp (l0.pair (uf.pair vt)) <| list_cons.comp (l0.pair (uf.pair vf)) (const ([] : List RawClause3))
  have br2 := list_cons.comp (l0.pair (l1.pair ut)) <|
    list_cons.comp (l0.pair (l1.pair uf)) (const ([] : List RawClause3))
  have br3 := list_cons.comp (l0.pair (l1.pair l2)) (const ([] : List RawClause3))
  exact Primrec.ite (Primrec.eq.comp tag (const 1)) br1 <| Primrec.ite (Primrec.eq.comp tag (const 2)) br2 br3

/-- `compileSatWordTo3SAT` is primitive recursive. -/
theorem compileSatWordTo3SAT_primrec : Primrec compileSatWordTo3SAT := by
  have ts := tokenize_primrec'; have ph := fst.comp ts; have n := fst.comp (snd.comp ts)
  have rev := snd.comp (snd.comp (snd.comp ts))
  have init : Primrec (fun xs : Word => (true, ((tokenize xs).2.1, (([] : List Nat), ([] : List RawFlexClause))))) :=
    (const true).pair (n.pair ((const []).pair (const [])))
  have res := list_foldl rev init (tseitinStep_primrec.comp (fst.comp snd) (snd.comp snd)).to₂
  have rok := fst.comp res; have nv := fst.comp (snd.comp res)
  have stk := fst.comp (snd.comp (snd.comp res)); have cls := snd.comp (snd.comp (snd.comp res))
  have root := option_getD.comp (list_head?.comp stk) (const 0)
  have rootCl := (const 1).pair ((root.pair (const true)).pair (const ((0, false), (0, false))))
  have padded := list_flatMap (list_cons.comp rootCl cls)
    (padFlexClause_primrec.comp (((nv.comp fst).pair ((succ.comp nv).comp fst)).pair snd)).to₂
  refine (Primrec.ite (Primrec.eq.comp ph (const 1))
    (cond rok (Primrec.ite (Primrec.eq.comp (list_length.comp stk) (const 1))
      ((nat_add.comp nv (const 2)).pair padded) (const canonicalUnsat3SAT)) (const canonicalUnsat3SAT))
    (const canonicalUnsat3SAT)).of_eq fun xs => ?_
  simp only [compileSatWordTo3SAT, Bool.cond_eq_ite]
  split_ifs with hph hok hlen
  · rcases h : ((tokenize xs).2.2.2.foldl tseitinStep (true, ((tokenize xs).2.1, ([], [])))).2.2.1 with
      _ | ⟨r0, _ | _⟩ <;> first | (simp; done) | (simp [h] at hlen)
  · rcases h : ((tokenize xs).2.2.2.foldl tseitinStep (true, ((tokenize xs).2.1, ([], [])))).2.2.1 with
      _ | ⟨r0, _ | _⟩ <;> first | rfl | (simp [h] at hlen)
  · rfl
  · rfl

end PrimrecTseitin

end TseitinCompiler

/-! ## Section 5: `PolyPrimrecReduces satWord exactNMFWord` and Cook–Levin NP-Hardness -/

section BinaryCodecAndCookLevin

/-- End-to-end many-one reduction `Word → Word` compiling a binary formula `xs` via
`compileSatWordTo3SAT` -> `buildRawNMFMatrix` -> `encodeRawNMF`. -/
def satToExactNMFWord (xs : Word) : Word :=
  let raw := compileSatWordTo3SAT xs
  let p := raw.1; let q := raw.2.length
  encodeRawNMF (2 + q + 4 * p) (6 * p + 5 * q) (3 * p + q + 1) (buildRawNMFMatrix raw)

/-- `satToExactNMFWord` is primitive recursive. -/
theorem satToExactNMFWord_primrec : Primrec satToExactNMFWord := by
  have raw := compileSatWordTo3SAT_primrec
  have p := Primrec.fst.comp raw; have q := Primrec.list_length.comp (Primrec.snd.comp raw)
  have m := Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 2) q) (Primrec.nat_mul.comp (Primrec.const 4) p)
  have n := Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 6) p) (Primrec.nat_mul.comp (Primrec.const 5) q)
  have k := Primrec.succ.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) p) q)
  exact (encodeRawNMF_primrec.comp ((m.pair (n.pair k)).pair (buildRawNMFMatrix_primrec.comp raw))).of_eq
    fun xs => by simp [satToExactNMFWord]

/-- Polynomial output bit-length bound for `satToExactNMFWord`: `(satToExactNMFWord xs).length ≤
100000000 * (xs.length + 1) ^ 4`. -/
theorem satToExactNMFWord_length_le (xs : Word) :
    (satToExactNMFWord xs).length ≤ 100000000 * (xs.length + 1) ^ 4 := by
  have hraw := compileSatWordTo3SAT_valid_and_bounds xs
  set N := xs.length + 1; have hN1 : 1 ≤ N := by omega
  set raw := compileSatWordTo3SAT xs; set p := raw.1; set q := raw.2.length
  have hp_ge1 : 1 ≤ p := hraw.1.1; have hp_le : p ≤ 4 * N := (by omega); have hq_le : q ≤ 20 * N := (by omega)
  have hm_le : 2 + q + 4 * p ≤ 40 * N := (by omega); have hn_le : 6 * p + 5 * q ≤ 130 * N := (by omega)
  have hk_le : 3 * p + q + 1 ≤ 35 * N := (by omega)
  have hmaxE (r c : Nat) : rawNMFEntry p q raw.2 r c ≤ 8000 * N ^ 2 := calc
    rawNMFEntry p q raw.2 r c ≤ 16 * p * (5 * max q 1 + 4) := rawNMFEntry_le p q hp_ge1 raw.2 r c
    _ ≤ (64 * N) * (105 * N) := Nat.mul_le_mul (by omega) (by omega)
    _ ≤ 8000 * N ^ 2 := by nlinarith
  have hflat_len : ∀ {α : Type} (L : List α) (f : α → Word) (B : Nat),
      (∀ x ∈ L, (f x).length ≤ B) → (L.flatMap f).length ≤ L.length * B := by
    intro α L f B hB; induction L with
    | nil => simp
    | cons x xs ih =>
        rw [List.flatMap_cons, List.length_append, List.length_cons]
        have := hB x (by simp); have := ih (fun y hy => hB y (List.mem_cons_of_mem _ hy)); nlinarith
  have hrow_len : ∀ row ∈ buildRawNMFMatrix raw,
      (row.flatMap encodeNatBin).length ≤ (6 * p + 5 * q) * (16003 * N ^ 2) := by
    intro row hrow; simp only [buildRawNMFMatrix, List.mem_map, List.mem_range] at hrow; rcases hrow with ⟨r, _, rfl⟩
    let rwList := (List.range (6 * raw.1 + 5 * raw.2.length)).map fun c => rawNMFEntry raw.1 raw.2.length raw.2 r c
    change (rwList.flatMap encodeNatBin).length ≤ _; rw [← (show rwList.length = 6 * p + 5 * q by simp [rwList, p, q])]
    refine hflat_len rwList encodeNatBin (16003 * N ^ 2) fun v hv => ?_
    simp only [rwList, List.mem_map, List.mem_range] at hv; rcases hv with ⟨c, _, rfl⟩
    have := encodeNatBin_length_le (rawNMFEntry raw.1 raw.2.length raw.2 r c)
    have : rawNMFEntry raw.1 raw.2.length raw.2 r c ≤ 8000 * N ^ 2 := hmaxE r c
    have : 1 ≤ N ^ 2 := Nat.one_le_pow 2 N hN1; omega
  have hmat_len : ((buildRawNMFMatrix raw).flatMap fun row => row.flatMap encodeNatBin).length ≤
      (2 + q + 4 * p) * ((6 * p + 5 * q) * (16003 * N ^ 2)) := by
    rw [← (show (buildRawNMFMatrix raw).length = 2 + q + 4 * p by simp [buildRawNMFMatrix, p, q])]
    exact hflat_len _ _ _ hrow_len
  change (encodeRawNMF (2 + q + 4 * p) (6 * p + 5 * q) (3 * p + q + 1) (buildRawNMFMatrix raw)).length ≤ _
  unfold encodeRawNMF; simp only [List.length_append]
  have hm_b := encodeNatBin_length_le (2 + q + 4 * p); have hn_b := encodeNatBin_length_le (6 * p + 5 * q)
  have hk_b := encodeNatBin_length_le (3 * p + q + 1)
  have hN1_le_N4 : N ≤ N ^ 4 := (pow_one N).symm.trans_le (Nat.pow_le_pow_right hN1 (by decide))
  have h1_le_N4 : 1 ≤ N ^ 4 := Nat.one_le_pow 4 N hN1
  have hprod_le : (2 + q + 4 * p) * ((6 * p + 5 * q) * (16003 * N ^ 2)) ≤ 84000000 * N ^ 4 := calc
    (2 + q + 4 * p) * ((6 * p + 5 * q) * (16003 * N ^ 2))
        ≤ (40 * N) * ((130 * N) * (16003 * N ^ 2)) := Nat.mul_le_mul hm_le (Nat.mul_le_mul_right _ hn_le)
    _ ≤ 84000000 * N ^ 4 := by nlinarith
  omega

/-- Correctness of `satToExactNMFWord` for both real (`exactNMFWord`) and rational
(`exactNMFWordRat`) exact NMF languages. -/
theorem satWord_eq_exactNMFWord (xs : Word) :
    satWord xs = exactNMFWord (satToExactNMFWord xs) ∧
    satWord xs = exactNMFWordRat (satToExactNMFWord xs) := by
  have hraw := compileSatWordTo3SAT_valid_and_bounds xs
  let raw := compileSatWordTo3SAT xs; let Φ := raw.toThreeSAT hraw.1
  let rows := buildRawNMFMatrix raw
  have hm : rows.length = Φ.mPts := by simp [rows, buildRawNMFMatrix, Φ, Raw3SAT.toThreeSAT, ThreeSATInstance.mPts]
  have hn : ∀ row ∈ rows, row.length = Φ.nIneq := fun row hrow => by
    simp only [rows, buildRawNMFMatrix, List.mem_map, List.mem_range] at hrow
    rcases hrow with ⟨r, _, rfl⟩; simp [Φ, Raw3SAT.toThreeSAT, ThreeSATInstance.nIneq]
  obtain ⟨hlen, hdec⟩ := decodeRawNMF_encodeRawNMF Φ.mPts Φ.nIneq (Φ.dim + 1) rows hm hn
  have hdec' : decodeRawNMF (satToExactNMFWord xs) =
      some ⟨Φ.mPts, Φ.nIneq, Φ.dim + 1, rows.flatten, hlen⟩ := by
    simpa [satToExactNMFWord, Φ, Raw3SAT.toThreeSAT, ThreeSATInstance.mPts,
      ThreeSATInstance.nIneq, ThreeSATInstance.dim, raw, rows] using hdec
  have hmat_eq : ∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K],
      (⟨Φ.mPts, Φ.nIneq, Φ.dim + 1, rows.flatten, hlen⟩ : NatNMFInstance).toMatrix K =
        thm4IntMatrix Φ K := by
    intro K _ _ _; ext r c
    rw [← rawNMFEntry_cast_eq raw hraw.1 r c]; simp only [NatNMFInstance.toMatrix]
    have hflat_get : ∀ (L : List (List Nat)) (N r0 c0 : Nat),
        (∀ row ∈ L, row.length = N) → (hr : r0 < L.length) → c0 < N →
        L.flatten.getD (r0 * N + c0) 0 = (L[r0]'hr).getD c0 0 := by
      intro L; induction L with
      | nil => intro _ _ _ _ hr; simp at hr
      | cons row rs ih =>
          intro N r0 c0 hN hr hc; cases r0 with
          | zero =>
              simp only [Nat.zero_mul, zero_add, List.flatten_cons, List.getD_eq_getElem?_getD,
                List.getElem_cons_zero]
              rw [List.getElem?_append_left (by rw [hN row (by simp)]; exact hc)]
          | succ r0' =>
              have hidx : (r0' + 1) * N + c0 = row.length + (r0' * N + c0) := by rw [hN row (by simp)]; ring
              simp only [List.flatten_cons, List.getD_eq_getElem?_getD, hidx,
                List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
                List.getElem_cons_succ]
              have hr' : r0' < rs.length := by simp at hr; omega
              simpa [List.getD_eq_getElem?_getD] using
                ih N r0' c0 (fun x hx => hN x (List.mem_cons_of_mem _ hx)) hr' hc
    rw [hflat_get rows Φ.nIneq r.val c.val hn (by rw [hm]; exact r.isLt) c.isLt]
    rw [show rows[r.val]'(by rw [hm]; exact r.isLt) =
        (List.range Φ.nIneq).map fun c' => rawNMFEntry raw.1 raw.2.length raw.2 r.val c' by
      simp [rows, buildRawNMFMatrix, Φ, Raw3SAT.toThreeSAT, ThreeSATInstance.nIneq]]
    simp [List.getD_eq_getElem?_getD]
  have hsat := compileSatWordTo3SAT_sat_iff xs
  have hchainR := vavasis_threeSAT_iff_exactNMF (K := ℝ) Φ
  have hchainQ := vavasis_threeSAT_iff_exactNMF (K := ℚ) Φ
  exact ⟨Bool.eq_iff_iff.mpr <| by
      simp only [exactNMFWord, hdec', decide_eq_true_eq, hmat_eq ℝ]
      exact hsat.trans ⟨fun h => ⟨hchainR.1, hchainR.2.2.mp h⟩, fun h => hchainR.2.2.mpr h.2⟩,
    Bool.eq_iff_iff.mpr <| by
      simp only [exactNMFWordRat, hdec', decide_eq_true_eq, hmat_eq ℚ]
      exact hsat.trans ⟨fun h => ⟨hchainQ.1, hchainQ.2.2.mp h⟩, fun h => hchainQ.2.2.mpr h.2⟩⟩

/-- Transitivity of `SATCertificate.PolyPrimrecReduces`. -/
theorem polyPrimrecReduces_trans {L₁ L₂ L₃ : Word → Bool}
    (h12 : PolyPrimrecReduces L₁ L₂) (h23 : PolyPrimrecReduces L₂ L₃) :
    PolyPrimrecReduces L₁ L₃ := by
  rcases h12 with ⟨f1, C1, d1, hf1, hlen1, heq1⟩
  rcases h23 with ⟨f2, C2, d2, hf2, hlen2, heq2⟩
  refine ⟨fun x => f2 (f1 x), C2 * (C1 + 1) ^ d2, d1 * d2, hf2.comp hf1, fun x => ?_,
    fun x => (heq1 x).trans (heq2 (f1 x))⟩
  have h1 : (f1 x).length + 1 ≤ (C1 + 1) * (x.length + 1) ^ d1 := by
    have : 1 ≤ (x.length + 1) ^ d1 := Nat.one_le_pow d1 _ (Nat.succ_pos _)
    have := hlen1 x; nlinarith
  calc (f2 (f1 x)).length ≤ C2 * ((f1 x).length + 1) ^ d2 := hlen2 (f1 x)
    _ ≤ C2 * ((C1 + 1) * (x.length + 1) ^ d1) ^ d2 := Nat.mul_le_mul_left C2 (Nat.pow_le_pow_left h1 d2)
    _ = C2 * (C1 + 1) ^ d2 * (x.length + 1) ^ (d1 * d2) := by
        rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc]

/-- **Vavasis (2009) Main Complexity Theorem (Real `EXACT NMF`):** `satWord` reduces via a
polynomial-size primitive-recursive many-one reduction to `exactNMFWord`. -/
theorem vavasis_satWord_polyPrimrecReduces_exactNMFWord :
    PolyPrimrecReduces satWord exactNMFWord :=
  ⟨satToExactNMFWord, 100000000, 4, satToExactNMFWord_primrec,
    satToExactNMFWord_length_le, fun x => (satWord_eq_exactNMFWord x).1⟩

/-- **Vavasis (2009) Main Complexity Theorem (Rational `EXACT NMF`):** `satWord` reduces via a
polynomial-size primitive-recursive many-one reduction to `exactNMFWordRat`. -/
theorem vavasis_satWord_polyPrimrecReduces_exactNMFWordRat :
    PolyPrimrecReduces satWord exactNMFWordRat :=
  ⟨satToExactNMFWord, 100000000, 4, satToExactNMFWord_primrec,
    satToExactNMFWord_length_le, fun x => (satWord_eq_exactNMFWord x).2⟩

/-- **Cook–Levin NP-Hardness of Real `EXACT NMF`:** Every language `L` in `SATCertificate.InNP`
admits a polynomial-size primitive-recursive many-one reduction to `exactNMFWord`. -/
theorem vavasis_exactNMF_np_hard {L : Word → Bool} (hL : InNP L) :
    PolyPrimrecReduces L exactNMFWord :=
  polyPrimrecReduces_trans (inNP_polyPrimrecReduces_satWord hL)
    vavasis_satWord_polyPrimrecReduces_exactNMFWord

/-- **Cook–Levin NP-Hardness of Rational `EXACT NMF`:** Every language `L` in `SATCertificate.InNP`
admits a polynomial-size primitive-recursive many-one reduction to `exactNMFWordRat`. -/
theorem vavasis_exactNMF_rat_np_hard {L : Word → Bool} (hL : InNP L) :
    PolyPrimrecReduces L exactNMFWordRat :=
  polyPrimrecReduces_trans (inNP_polyPrimrecReduces_satWord hL)
    vavasis_satWord_polyPrimrecReduces_exactNMFWordRat

end BinaryCodecAndCookLevin

end PNP.Vavasis09ThreeSATToExactNMFTheorem
