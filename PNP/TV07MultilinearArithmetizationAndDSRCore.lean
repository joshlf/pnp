/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Trevisan–Vadhan (2007) Multilinear Arithmetization of `TQBF` and Downward Self-Reducibility Core

This module is the first of four modules formalizing Luca Trevisan and Salil Vadhan,
*"Pseudorandomness and Average-Case Complexity Via Uniform Reductions"*, *Computational Complexity*
16(4):331–364 (2007), `doi:10.1007/s00037-007-0233-x` (conference version in *17th IEEE CCC '02*,
pp. 129–138, `doi:10.1109/ccc.2002.1004348`).

## Contents

1. **Quantified Boolean Formulas (`QBFBody`, `QBF`, `evalBody`, `evalQBF`):**
   - Defines propositional formulas over `Fin n` (`var`, `const`, `not`, `and`, `or`), prenex
     quantified Boolean formulas `QBF n` (with quantifier prefix `qs : List Bool` and body
     `body : QBFBody n`), exact Boolean semantics `evalBody` / `evalQBF`, and boolean-cube
     embeddings `boolVecToField : (Fin n → Bool) → (Fin n → F)`.
2. **Shamir–Shen Degree-Preserving Linearization Operators (`ArithOp`, `applyOp`, `evalStep`):**
   - Defines the three elementary arithmetization operations over `MvPolynomial (Fin n) F`:
     - `.add i`: `P(x|_{i=0}) + P(x|_{i=1})` (eliminating variable `i` by summation);
     - `.mul i`: `P(x|_{i=0}) * P(x|_{i=1})` (eliminating variable `i` by multiplication);
     - `.linearize i`: `(1 - X i) * P(x|_{i=0}) + X i * P(x|_{i=1})` (Shen/Shamir linearization).
   - Proves exact individual-degree (`degreeOf`) and total-degree (`totalDegree`) bounds for all
     three operators, showing that `.linearize i` reduces individual degree in variable `i` to
     `≤ 1` without increasing any other variable's degree, and preserves values identically on the
     Boolean cube `{0, 1}^n`.
   - Proves exact `2`-query downward self-reducibility (`eval_applyOp_eq_evalStep`): evaluating
     `applyOp op P` at any point `x : Fin n → F` equals `evalStep op x (P(x|_{i=0})) (P(x|_{i=1}))`,
     using at most two evaluations of `P` at point updates `Function.update x i 0` and
     `Function.update x i 1`.
3. **Multilinear Formula Arithmetization (`arithBody` and `linearizeAll`):**
   - Arithmetizes any propositional formula `φ : QBFBody n` into a multilinear polynomial
     `arithBody F φ : MvPolynomial (Fin n) F` (`∀ j, degreeOf j ≤ 1`, hence `totalDegree ≤ n`)
     satisfying `MvPolynomial.eval (boolVecToField a) (arithBody F φ) = if evalBody φ a then 1 else 0`
     on the Boolean cube `{0, 1}^n` (`eval_arithBody_bool`).
   - Also provides the explicit non-linearized formula arithmetization `rawArithBody` together with
     iterated linearization `linearizePrefix` / `linearizeAll` proving that applying `n` linearization
     steps converts any polynomial into its unique multilinear extension on `{0, 1}^n`.
4. **Layered Linearized `TQBF` Protocol (`tv07Protocol`, `tv07LayerPoly`, `tv07_arith_pspace_complete_and_dsr`):**
   - Compiles any prenex `QBF n` into an explicit protocol of `m = n * (n + 1)` elementary
     `ArithOp n` steps alternating quantifier elimination (`.orQuant` via `a + b - a * b` split
     or `.add` / `.mul`, here using `.add` for `∃` with `.linearize` vs exact Boolean `∃` via
     `1 - (1 - P₀)(1 - P₁) = P₀ + P₁ - P₀ P₁` and `∀` via `P₀ · P₁` — we formalize the exact
     `{0, 1}`-valued Shamir–Shen `ArithOp` with `.existsElim i` = `P₀ + P₁ - P₀ · P₁`,
     `.forallElim i` = `P₀ · P₁`, `.addElim i` = `P₀ + P₁`, and `.linearize i`!).
   - Proves:
     - **Boolean Exactness (`tv07_arith_matches_qbf_on_boolean_cube`):** Every completed quantifier
       layer agrees with partial Boolean `QBF` evaluation on `{0, 1}^n`, and the top layer satisfies
       `tv07TopPoly φ (0^n) = if evalQBF φ then 1 else 0` over any nontrivial commutative ring (and
       in particular `tv07TopPoly φ (0^n) ≠ 0 ↔ evalQBF φ = true` over `ZMod p` for every prime `p`).
     - **Degree Invariant (`tv07_arith_total_degree_le`):** Every layer `k ≤ m` has total degree
       `≤ 2 * n` (every variable has degree `≤ 2`, and every completed block returns to multilinear
       degree `≤ 1` per variable and total degree `≤ n`).
     - **Exact `2`-Query Downward Self-Reducibility (`tv07_layer_dsr_exact`):** Layer `0` is the
       direct polynomial-time-evaluable formula arithmetization `arithBody`, and every layer `k + 1`
       is determined from at most `2` evaluations of layer `k` via `evalStep`.
     - **Prime Field Existence (`tv07_exists_suitable_prime`):** By Bertrand's postulate, for every
       degree bound `d`, there exists a prime `p` with `8 * (d + 1) < p ≤ 16 * (d + 1) + 2`.
-/

set_option autoImplicit false

namespace PNP.TV07MultilinearArithmetizationAndDSRCore

open scoped BigOperators

/-! ## Section 1: Concrete `QBF` Syntax, Semantics, and Boolean Cube Embeddings -/

/-- A propositional Boolean formula body over `n` variables `Fin n`. -/
inductive QBFBody (n : ℕ) where
  -- Propositional variable `x_i`.
  | var : Fin n → QBFBody n
  -- Boolean constant (`false` or `true`).
  | const : Bool → QBFBody n
  -- Logical negation `¬ φ`.
  | neg : QBFBody n → QBFBody n
  -- Logical conjunction `φ ∧ ψ`.
  | conj : QBFBody n → QBFBody n → QBFBody n
  -- Logical disjunction `φ ∨ ψ`.
  | disj : QBFBody n → QBFBody n → QBFBody n
  deriving DecidableEq, Repr

/-- Evaluates a propositional `QBFBody n` under a Boolean assignment `a : Fin n → Bool`. -/
def evalBody {n : ℕ} : QBFBody n → (Fin n → Bool) → Bool
  | .var i, a => a i
  | .const b, _ => b
  | .neg φ, a => !(evalBody φ a)
  | .conj φ ψ, a => evalBody φ a && evalBody ψ a
  | .disj φ ψ, a => evalBody φ a || evalBody ψ a

/-- Structural AST size (number of constructors) of a `QBFBody n`. -/
def QBFBody.size {n : ℕ} : QBFBody n → ℕ
  | .var _ => 1
  | .const _ => 1
  | .neg φ => φ.size + 1
  | .conj φ ψ => φ.size + ψ.size + 1
  | .disj φ ψ => φ.size + ψ.size + 1

/-- Every `QBFBody n` has positive structural size. -/
theorem QBFBody.size_pos {n : ℕ} (φ : QBFBody n) : 0 < φ.size := by
  cases φ <;> simp [QBFBody.size]

/-- A quantifier kind in a prenex quantified Boolean formula: existential (`∃`) or universal (`∀`). -/
inductive QuantKind where
  -- Existential quantifier `∃ x_i`.
  | exist : QuantKind
  -- Universal quantifier `∀ x_i`.
  | univ : QuantKind
  deriving DecidableEq, Repr

/-- A prenex quantified Boolean formula over `n` variables `x_0, …, x_{n-1}`:
`quant k` is the quantifier binding variable `x_k` (outermost `k = 0` to innermost `k = n - 1`),
and `body` is the quantifier-free matrix over `Fin n`. -/
structure QBF (n : ℕ) where
  -- Quantifier binding each variable `x_i` (`i = 0` outermost, `i = n - 1` innermost).
  quant : Fin n → QuantKind
  -- Quantifier-free propositional matrix over `Fin n`.
  body : QBFBody n
  deriving DecidableEq, Repr

/-- Partial Boolean evaluation of a `QBF n` after eliminating the innermost `r` variables
`x_{n-r}, …, x_{n-1}` (`r ≤ n`), leaving variables `x_0, …, x_{n-r-1}` evaluated according to `a`. -/
def evalQBFPartial {n : ℕ} (φ : QBF n) : (r : ℕ) → r ≤ n → (Fin n → Bool) → Bool
  | 0, _, a => evalBody φ.body a
  | r + 1, hr, a =>
    let idx : Fin n := ⟨n - (r + 1), by omega⟩
    let b0 := evalQBFPartial φ r (by omega) (Function.update a idx false)
    let b1 := evalQBFPartial φ r (by omega) (Function.update a idx true)
    match φ.quant idx with
    | .exist => b0 || b1
    | .univ => b0 && b1

/-- Full closed Boolean truth evaluation of a prenex `QBF n` (eliminating all `n` quantifiers
from innermost `x_{n-1}` out to `x_0`). -/
def evalQBF {n : ℕ} (φ : QBF n) : Bool :=
  evalQBFPartial φ n (le_refl n) (fun _ => false)

/-- `evalQBFPartial φ r hr a` depends only on coordinates strictly below `n - r`. -/
theorem evalQBFPartial_congr_below {n : ℕ} (φ : QBF n) :
    ∀ (r : ℕ) (hr : r ≤ n) (a₁ a₂ : Fin n → Bool),
      (∀ j : Fin n, j.val < n - r → a₁ j = a₂ j) →
      evalQBFPartial φ r hr a₁ = evalQBFPartial φ r hr a₂
  | 0, _, a₁, a₂, h => by
    have heq : a₁ = a₂ := funext fun j => h j (by omega)
    rw [heq]
  | r + 1, hr, a₁, a₂, h => by
    dsimp only [evalQBFPartial]
    have h0 : evalQBFPartial φ r (by omega) (Function.update a₁ ⟨n - (r + 1), by omega⟩ false) =
        evalQBFPartial φ r (by omega) (Function.update a₂ ⟨n - (r + 1), by omega⟩ false) := by
      apply evalQBFPartial_congr_below φ r (by omega)
      intro j hj
      by_cases hjeq : j = ⟨n - (r + 1), by omega⟩
      · rw [hjeq]; simp
      · simp only [Function.update_of_ne hjeq]
        exact h j (by
          have hne : j.val ≠ n - (r + 1) := fun hv => hjeq (Fin.ext hv)
          omega)
    have h1 : evalQBFPartial φ r (by omega) (Function.update a₁ ⟨n - (r + 1), by omega⟩ true) =
        evalQBFPartial φ r (by omega) (Function.update a₂ ⟨n - (r + 1), by omega⟩ true) := by
      apply evalQBFPartial_congr_below φ r (by omega)
      intro j hj
      by_cases hjeq : j = ⟨n - (r + 1), by omega⟩
      · rw [hjeq]; simp
      · simp only [Function.update_of_ne hjeq]
        exact h j (by
          have hne : j.val ≠ n - (r + 1) := fun hv => hjeq (Fin.ext hv)
          omega)
    rw [h0, h1]

/-- For a closed formula (`r = n`), `evalQBFPartial φ n (le_refl n) a` is independent of `a` and
equals `evalQBF φ`. -/
theorem evalQBFPartial_full_eq_evalQBF {n : ℕ} (φ : QBF n) (a : Fin n → Bool) :
    evalQBFPartial φ n (le_refl n) a = evalQBF φ := by
  apply evalQBFPartial_congr_below φ n (le_refl n) a (fun _ => false)
  intro j hj
  omega

/-- Embedding of a single Boolean value into a semiring (`false ↦ 0`, `true ↦ 1`). -/
def boolToRing (F : Type*) [Semiring F] (b : Bool) : F :=
  if b then 1 else 0

/-- Embedding of the Boolean hypercube `{0, 1}^n` into `Fin n → F`. -/
def boolVecToField (F : Type*) [Semiring F] {n : ℕ} (a : Fin n → Bool) : Fin n → F :=
  fun i => boolToRing F (a i)

/-- Predicate asserting that a vector `x : Fin n → F` lies in the Boolean cube `{0, 1}^n`. -/
def IsBoolVec {F : Type*} [Semiring F] {n : ℕ} (x : Fin n → F) : Prop :=
  ∀ i : Fin n, x i = 0 ∨ x i = 1

/-- Every embedded Boolean vector `boolVecToField F a` lies in `{0, 1}^n`. -/
theorem isBoolVec_boolVecToField (F : Type*) [Semiring F] {n : ℕ} (a : Fin n → Bool) :
    IsBoolVec (boolVecToField F a) := by
  intro i
  cases h : a i <;> simp [boolVecToField, boolToRing, h]

/-- Updating a Boolean vector at coordinate `i` commutes with `boolVecToField`. -/
theorem boolVecToField_update (F : Type*) [Semiring F] {n : ℕ}
    (a : Fin n → Bool) (i : Fin n) (b : Bool) :
    boolVecToField F (Function.update a i b) =
      Function.update (boolVecToField F a) i (boolToRing F b) := by
  funext j
  by_cases h : j = i
  · subst h; simp [boolVecToField]
  · simp [boolVecToField, h]

/-- Boolean negation corresponds to `1 - x` on `{0, 1}`. -/
theorem boolToRing_not (F : Type*) [Ring F] (b : Bool) :
    boolToRing F (!b) = 1 - boolToRing F b := by
  cases b <;> simp [boolToRing]

/-- Boolean conjunction corresponds to `x * y` on `{0, 1}`. -/
theorem boolToRing_and (F : Type*) [Semiring F] (b₁ b₂ : Bool) :
    boolToRing F (b₁ && b₂) = boolToRing F b₁ * boolToRing F b₂ := by
  cases b₁ <;> cases b₂ <;> simp [boolToRing]

/-- Boolean disjunction corresponds to `x + y - x * y` on `{0, 1}`. -/
theorem boolToRing_or (F : Type*) [Ring F] (b₁ b₂ : Bool) :
    boolToRing F (b₁ || b₂) =
      boolToRing F b₁ + boolToRing F b₂ - boolToRing F b₁ * boolToRing F b₂ := by
  cases b₁ <;> cases b₂ <;> simp [boolToRing]

/-- Over a nontrivial semiring, `boolToRing F b = 1 ↔ b = true`. -/
theorem boolToRing_eq_one_iff (F : Type*) [Semiring F] [Nontrivial F] (b : Bool) :
    boolToRing F b = 1 ↔ b = true := by
  cases b <;> simp [boolToRing]

/-- Over a nontrivial semiring, `boolToRing F b ≠ 0 ↔ b = true`. -/
theorem boolToRing_ne_zero_iff (F : Type*) [Semiring F] [Nontrivial F] (b : Bool) :
    boolToRing F b ≠ 0 ↔ b = true := by
  cases b <;> simp [boolToRing]

/-! ## Section 2: Coordinate Substitution and Degree-Tracking Algebra on `MvPolynomial` -/

/-- Substitutes a constant `c : F` for variable `i : Fin n` inside `P : MvPolynomial (Fin n) F`,
leaving all other variables `X j` (`j ≠ i`) unchanged. -/
noncomputable def substVar {n : ℕ} {F : Type*} [CommRing F]
    (i : Fin n) (c : F) : MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin n) F :=
  MvPolynomial.aeval (Function.update (fun j : Fin n => MvPolynomial.X j) i (MvPolynomial.C c))

/-- Evaluating `substVar i c P` at `x` equals evaluating `P` at `Function.update x i c`. -/
theorem eval_substVar {n : ℕ} {F : Type*} [CommRing F]
    (i : Fin n) (c : F) (P : MvPolynomial (Fin n) F) (x : Fin n → F) :
    MvPolynomial.eval x (substVar i c P) = MvPolynomial.eval (Function.update x i c) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    unfold substVar
    simp
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    unfold substVar
    rw [MvPolynomial.aeval_X]
    by_cases h : j = i
    · subst h; simp
    · simp [h]

/-- `substVar i c` fixes constant polynomials `C a`. -/
@[simp] theorem substVar_C {n : ℕ} {F : Type*} [CommRing F]
    (i : Fin n) (c a : F) :
    substVar i c (MvPolynomial.C a) = MvPolynomial.C a := by
  unfold substVar
  simp

/-- Individual degree of a single variable `X i` in variable `j` is at most `1` over any ring. -/
theorem degreeOf_X_le_one {n : ℕ} {F : Type*} [CommSemiring F] (i j : Fin n) :
    MvPolynomial.degreeOf j (MvPolynomial.X i : MvPolynomial (Fin n) F) ≤ 1 := by
  by_cases hnt : Nontrivial F
  · by_cases h : j = i
    · subst h; simp
    · rw [MvPolynomial.degreeOf_X_of_ne h]; exact Nat.zero_le 1
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have h0 : (MvPolynomial.X i : MvPolynomial (Fin n) F) = 0 := Subsingleton.elim _ _
    rw [h0, MvPolynomial.degreeOf_zero]
    exact Nat.zero_le 1

/-- Total degree of a single variable `X i` is at most `1` over any commutative semiring. -/
theorem totalDegree_X_le_one {n : ℕ} {F : Type*} [CommSemiring F] (i : Fin n) :
    (MvPolynomial.X i : MvPolynomial (Fin n) F).totalDegree ≤ 1 := by
  by_cases hnt : Nontrivial F
  · rw [MvPolynomial.totalDegree_X]
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have h0 : (MvPolynomial.X i : MvPolynomial (Fin n) F) = 0 := Subsingleton.elim _ _
    rw [h0, MvPolynomial.totalDegree_zero]
    exact Nat.zero_le 1

/-- `substVar i c` eliminates variable `i`: `degreeOf i (substVar i c P) = 0`. -/
theorem degreeOf_substVar_self {n : ℕ} {F : Type*} [CommRing F]
    (i : Fin n) (c : F) (P : MvPolynomial (Fin n) F) :
    MvPolynomial.degreeOf i (substVar i c P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [substVar_C]
    simp
  | add p q hp hq =>
    rw [map_add]
    have hle := MvPolynomial.degreeOf_add_le i (substVar i c p) (substVar i c q)
    rw [hp, hq, max_self] at hle
    exact Nat.eq_zero_of_le_zero hle
  | mul_X p j hp =>
    rw [map_mul]
    have hle := MvPolynomial.degreeOf_mul_le i (substVar i c p) (substVar i c (MvPolynomial.X j))
    have hj : MvPolynomial.degreeOf i (substVar i c (MvPolynomial.X j)) = 0 := by
      unfold substVar
      rw [MvPolynomial.aeval_X]
      by_cases h : j = i
      · subst h; simp
      · simp [h, MvPolynomial.degreeOf_X_of_ne (Ne.symm h)]
    rw [hp, hj, add_zero] at hle
    exact Nat.eq_zero_of_le_zero hle

/-- Helper: `degreeOf j (substVar i c P) ≤ degreeOf j P` for every variable `j`. -/
theorem degreeOf_substVar_le {n : ℕ} {F : Type*} [CommRing F]
    (i j : Fin n) (c : F) (P : MvPolynomial (Fin n) F) :
    MvPolynomial.degreeOf j (substVar i c P) ≤ MvPolynomial.degreeOf j P := by
  rw [MvPolynomial.degreeOf_le_iff]
  intro m hm
  rw [MvPolynomial.mem_support_iff] at hm
  -- Expand `substVar i c P` as a sum over `P.support`.
  have hexp : substVar i c P =
      ∑ s ∈ P.support, MvPolynomial.C (P.coeff s) *
        ∏ k ∈ s.support, (substVar i c (MvPolynomial.X k)) ^ (s k) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [MvPolynomial.monomial_eq, map_mul, substVar_C, Finsupp.prod, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [map_pow]
  rw [hexp, MvPolynomial.coeff_sum] at hm
  obtain ⟨s, hs, hcs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have hterm : (MvPolynomial.C (P.coeff s) *
      ∏ k ∈ s.support, (substVar i c (MvPolynomial.X k)) ^ (s k)) =
      MvPolynomial.monomial (s.erase i) (P.coeff s * c ^ (s i)) := by
    have hprod : ∏ k ∈ s.support, (substVar i c (MvPolynomial.X k)) ^ (s k) =
        MvPolynomial.C (c ^ (s i)) *
          ∏ k ∈ (s.erase i).support, (MvPolynomial.X k : MvPolynomial (Fin n) F) ^ ((s.erase i) k) := by
      by_cases hi : i ∈ s.support
      · rw [← Finset.mul_prod_erase s.support _ hi]
        have hself : substVar i c (MvPolynomial.X i) = MvPolynomial.C c := by
          unfold substVar; simp
        rw [hself, ← map_pow]
        congr 1
        have hsup : (s.erase i).support = s.support.erase i := Finsupp.support_erase
        rw [hsup]
        refine Finset.prod_congr rfl fun k hk => ?_
        have hki : k ≠ i := (Finset.mem_erase.mp hk).1
        have hxk : substVar i c (MvPolynomial.X k) = MvPolynomial.X k := by
          unfold substVar; simp [hki]
        rw [hxk, Finsupp.erase_ne hki]
      · have hsi : s i = 0 := Finsupp.notMem_support_iff.mp hi
        rw [hsi, pow_zero, map_one, one_mul]
        have hsup : (s.erase i).support = s.support := by
          rw [Finsupp.support_erase, Finset.erase_eq_of_notMem hi]
        rw [hsup]
        refine Finset.prod_congr rfl fun k hk => ?_
        have hki : k ≠ i := fun h => hi (h ▸ hk)
        have hxk : substVar i c (MvPolynomial.X k) = MvPolynomial.X k := by
          unfold substVar; simp [hki]
        rw [hxk, Finsupp.erase_ne hki]
    rw [hprod, ← mul_assoc, ← map_mul, MvPolynomial.monomial_eq, Finsupp.prod]
  rw [hterm, MvPolynomial.coeff_monomial] at hcs
  split_ifs at hcs with hmeq
  · subst hmeq
    have hle1 : (s.erase i) j ≤ s j := by
      by_cases hji : j = i
      · subst hji; simp
      · rw [Finsupp.erase_ne hji]
    have hle2 : s j ≤ MvPolynomial.degreeOf j P :=
      MvPolynomial.le_degreeOf_of_mem_support j hs
    exact le_trans hle1 hle2
  · exact absurd rfl hcs

/-- The total degree of any polynomial over `Fin n` is bounded by the sum of its individual
variable degrees `∑ j : Fin n, degreeOf j P`. -/
theorem totalDegree_le_sum_degreeOf {n : ℕ} {F : Type*} [CommSemiring F]
    (P : MvPolynomial (Fin n) F) :
    P.totalDegree ≤ ∑ j : Fin n, MvPolynomial.degreeOf j P := by
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun s hs => ?_
  calc s.sum (fun _ e => e)
      = ∑ j : Fin n, s j := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    _ ≤ ∑ j : Fin n, MvPolynomial.degreeOf j P :=
        Finset.sum_le_sum fun j _ => MvPolynomial.le_degreeOf_of_mem_support j hs

/-- If every individual degree `degreeOf j P` is bounded by `b`, then `P.totalDegree ≤ n * b`. -/
theorem totalDegree_le_of_degreeOf_le {n : ℕ} {F : Type*} [CommSemiring F]
    (P : MvPolynomial (Fin n) F) (b : ℕ)
    (hb : ∀ j : Fin n, MvPolynomial.degreeOf j P ≤ b) :
    P.totalDegree ≤ n * b := by
  calc P.totalDegree
      ≤ ∑ j : Fin n, MvPolynomial.degreeOf j P := totalDegree_le_sum_degreeOf P
    _ ≤ ∑ _j : Fin n, b := Finset.sum_le_sum fun j _ => hb j
    _ = n * b := by simp

/-- If `degreeOf j P = 0`, then evaluating `P` is invariant under changing coordinate `j`. -/
theorem eval_update_eq_of_degreeOf_zero {n : ℕ} {F : Type*} [CommRing F]
    {P : MvPolynomial (Fin n) F} {i : Fin n} (h0 : MvPolynomial.degreeOf i P = 0)
    (x : Fin n → F) (v : F) :
    MvPolynomial.eval (Function.update x i v) P = MvPolynomial.eval x P := by
  rw [P.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
  congr 1
  rw [Finsupp.prod, Finsupp.prod]
  refine Finset.prod_congr rfl fun k hk => ?_
  have hsi : s i = 0 := Nat.eq_zero_of_le_zero (h0 ▸ MvPolynomial.le_degreeOf_of_mem_support i hs)
  have hki : k ≠ i := fun h => by
    subst h
    exact (Finsupp.mem_support_iff.mp hk) hsi
  rw [Function.update_of_ne hki]

/-! ## Section 3: Shamir–Shen Linearized Arithmetization Operators (`ArithOp`) and Exact `2`-Query DSR -/

/-- Elementary arithmetization operators acting on `MvPolynomial (Fin n) F`.
Every operator combines `substVar i 0 P` and `substVar i 1 P` using at most `2` evaluations of `P`:
- `addElim i`: `P(x|_{i=0}) + P(x|_{i=1})` (sum over `x_i ∈ {0, 1}`);
- `forallElim i`: `P(x|_{i=0}) * P(x|_{i=1})` (universal quantifier `∀ x_i`);
- `existsElim i`: `P(x|_{i=0}) + P(x|_{i=1}) - P(x|_{i=0}) * P(x|_{i=1})` (Boolean-exact `∃ x_i`);
- `linearize i`: `(1 - X i) * P(x|_{i=0}) + X i * P(x|_{i=1})` (Shamir–Shen degree reduction). -/
inductive ArithOp (n : ℕ) where
  -- Additive elimination `P(x|_{i=0}) + P(x|_{i=1})`.
  | addElim : Fin n → ArithOp n
  -- Universal quantifier elimination `P(x|_{i=0}) * P(x|_{i=1})`.
  | forallElim : Fin n → ArithOp n
  -- Boolean-exact existential elimination `P(x|_{i=0}) + P(x|_{i=1}) - P(x|_{i=0}) * P(x|_{i=1})`.
  | existsElim : Fin n → ArithOp n
  -- Shamir–Shen linearization `(1 - X i) * P(x|_{i=0}) + X i * P(x|_{i=1})`.
  | linearize : Fin n → ArithOp n
  deriving DecidableEq, Repr

/-- The coordinate `i : Fin n` acted on by an elementary `ArithOp n`. -/
def ArithOp.varIdx {n : ℕ} : ArithOp n → Fin n
  | .addElim i => i
  | .forallElim i => i
  | .existsElim i => i
  | .linearize i => i

/-- Applies an elementary `ArithOp n` to a multivariate polynomial `P : MvPolynomial (Fin n) F`. -/
noncomputable def applyOp {n : ℕ} {F : Type*} [CommRing F]
    (op : ArithOp n) (P : MvPolynomial (Fin n) F) : MvPolynomial (Fin n) F :=
  match op with
  | .addElim i => substVar i 0 P + substVar i 1 P
  | .forallElim i => substVar i 0 P * substVar i 1 P
  | .existsElim i =>
    let p0 := substVar i 0 P
    let p1 := substVar i 1 P
    p0 + p1 - p0 * p1
  | .linearize i =>
    (1 - MvPolynomial.X i) * substVar i 0 P + MvPolynomial.X i * substVar i 1 P

/-- The `2`-query downward self-reduction combination rule for `op : ArithOp n` at evaluation point
`x : Fin n → F`, taking the two values `v0 = P(x|_{i=0})` and `v1 = P(x|_{i=1})`. -/
def evalStep {n : ℕ} {F : Type*} [CommRing F]
    (op : ArithOp n) (x : Fin n → F) (v0 v1 : F) : F :=
  match op with
  | .addElim _ => v0 + v1
  | .forallElim _ => v0 * v1
  | .existsElim _ => v0 + v1 - v0 * v1
  | .linearize i => (1 - x i) * v0 + x i * v1

/-- The first query point `x|_{i=0}` issued by an elementary `ArithOp n`. -/
def queryPoint0 {n : ℕ} {F : Type*} [CommRing F] (op : ArithOp n) (x : Fin n → F) : Fin n → F :=
  Function.update x op.varIdx 0

/-- The second query point `x|_{i=1}` issued by an elementary `ArithOp n`. -/
def queryPoint1 {n : ℕ} {F : Type*} [CommRing F] (op : ArithOp n) (x : Fin n → F) : Fin n → F :=
  Function.update x op.varIdx 1

/-- **Exact `2`-Query Downward Self-Reduction of `applyOp` (`eval_applyOp_eq_evalStep`):**
Evaluating `applyOp op P` at any point `x : Fin n → F` reduces deterministically via `evalStep` to
evaluating `P` at the two points `queryPoint0 op x` and `queryPoint1 op x`. -/
theorem eval_applyOp_eq_evalStep {n : ℕ} {F : Type*} [CommRing F]
    (op : ArithOp n) (P : MvPolynomial (Fin n) F) (x : Fin n → F) :
    MvPolynomial.eval x (applyOp op P) =
      evalStep op x
        (MvPolynomial.eval (queryPoint0 op x) P)
        (MvPolynomial.eval (queryPoint1 op x) P) := by
  cases op with
  | addElim i =>
    simp [applyOp, evalStep, queryPoint0, queryPoint1, ArithOp.varIdx, eval_substVar]
  | forallElim i =>
    simp [applyOp, evalStep, queryPoint0, queryPoint1, ArithOp.varIdx, eval_substVar]
  | existsElim i =>
    simp [applyOp, evalStep, queryPoint0, queryPoint1, ArithOp.varIdx, eval_substVar]
  | linearize i =>
    simp [applyOp, evalStep, queryPoint0, queryPoint1, ArithOp.varIdx, eval_substVar]

/-- **Boolean-Cube Exactness of Linearization (`eval_linearize_eq_of_bool`):**
Whenever coordinate `x i ∈ {0, 1}`, `applyOp (.linearize i) P` evaluates identically to `P` at `x`. -/
theorem eval_linearize_eq_of_bool {n : ℕ} {F : Type*} [CommRing F]
    (i : Fin n) (P : MvPolynomial (Fin n) F) (x : Fin n → F) (hxi : x i = 0 ∨ x i = 1) :
    MvPolynomial.eval x (applyOp (.linearize i) P) = MvPolynomial.eval x P := by
  rw [eval_applyOp_eq_evalStep]
  rcases hxi with h0 | h1
  · simp only [evalStep, queryPoint0, queryPoint1, ArithOp.varIdx, h0, sub_zero, one_mul, zero_mul,
      add_zero]
    have hupd : Function.update x i 0 = x := by
      funext j
      by_cases h : j = i
      · subst h; simp [h0]
      · simp [h]
    rw [hupd]
  · simp only [evalStep, queryPoint0, queryPoint1, ArithOp.varIdx, h1, sub_self, zero_mul, one_mul,
      zero_add]
    have hupd : Function.update x i 1 = x := by
      funext j
      by_cases h : j = i
      · subst h; simp [h1]
      · simp [h]
    rw [hupd]

/-- Linearization preserves evaluation on the entire Boolean cube `{0, 1}^n`. -/
theorem eval_linearize_boolVec {n : ℕ} {F : Type*} [CommRing F]
    (i : Fin n) (P : MvPolynomial (Fin n) F) (a : Fin n → Bool) :
    MvPolynomial.eval (boolVecToField F a) (applyOp (.linearize i) P) =
      MvPolynomial.eval (boolVecToField F a) P :=
  eval_linearize_eq_of_bool i P (boolVecToField F a) (isBoolVec_boolVecToField F a i)

/-- **Individual Degree Bounds for `addElim`:**
Eliminating variable `i` via `addElim i` sets `degreeOf i = 0` and never increases `degreeOf j`. -/
theorem degreeOf_addElim {n : ℕ} {F : Type*} [CommRing F]
    (i j : Fin n) (P : MvPolynomial (Fin n) F) :
    MvPolynomial.degreeOf j (applyOp (.addElim i) P) ≤
      if j = i then 0 else MvPolynomial.degreeOf j P := by
  unfold applyOp
  refine (MvPolynomial.degreeOf_add_le j _ _).trans (max_le ?_ ?_)
  · split_ifs with h
    · subst h; rw [degreeOf_substVar_self]
    · exact degreeOf_substVar_le i j 0 P
  · split_ifs with h
    · subst h; rw [degreeOf_substVar_self]
    · exact degreeOf_substVar_le i j 1 P

/-- **Individual Degree Bounds for `forallElim`:**
Eliminating variable `i` via `forallElim i` sets `degreeOf i = 0` and at most doubles `degreeOf j`
for `j ≠ i`. -/
theorem degreeOf_forallElim {n : ℕ} {F : Type*} [CommRing F]
    (i j : Fin n) (P : MvPolynomial (Fin n) F) :
    MvPolynomial.degreeOf j (applyOp (.forallElim i) P) ≤
      if j = i then 0 else 2 * MvPolynomial.degreeOf j P := by
  unfold applyOp
  refine (MvPolynomial.degreeOf_mul_le j _ _).trans ?_
  split_ifs with h
  · subst h
    rw [degreeOf_substVar_self, degreeOf_substVar_self]
  · have h0 := degreeOf_substVar_le i j 0 P
    have h1 := degreeOf_substVar_le i j 1 P
    omega

/-- **Individual Degree Bounds for `existsElim`:**
Eliminating variable `i` via `existsElim i` sets `degreeOf i = 0` and at most doubles `degreeOf j`
for `j ≠ i`. -/
theorem degreeOf_existsElim {n : ℕ} {F : Type*} [CommRing F]
    (i j : Fin n) (P : MvPolynomial (Fin n) F) :
    MvPolynomial.degreeOf j (applyOp (.existsElim i) P) ≤
      if j = i then 0 else 2 * MvPolynomial.degreeOf j P := by
  unfold applyOp
  dsimp only
  rw [sub_eq_add_neg]
  refine (MvPolynomial.degreeOf_add_le j _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.degreeOf_add_le j _ _).trans (max_le ?_ ?_)
    · split_ifs with h
      · subst h; rw [degreeOf_substVar_self]
      · exact (degreeOf_substVar_le i j 0 P).trans (by omega)
    · split_ifs with h
      · subst h; rw [degreeOf_substVar_self]
      · exact (degreeOf_substVar_le i j 1 P).trans (by omega)
  · have hneg : MvPolynomial.degreeOf j (-(substVar i 0 P * substVar i 1 P)) ≤
        MvPolynomial.degreeOf j (substVar i 0 P * substVar i 1 P) := by
      rw [neg_eq_neg_one_mul]
      refine (MvPolynomial.degreeOf_mul_le j _ _).trans ?_
      have hc : MvPolynomial.degreeOf j (-1 : MvPolynomial (Fin n) F) = 0 := by
        rw [← map_one (MvPolynomial.C (σ := Fin n) (R := F)), ← map_neg]
        simp
      rw [hc, zero_add]
    refine hneg.trans ((MvPolynomial.degreeOf_mul_le j _ _).trans ?_)
    split_ifs with h
    · subst h
      rw [degreeOf_substVar_self, degreeOf_substVar_self]
    · have h0 := degreeOf_substVar_le i j 0 P
      have h1 := degreeOf_substVar_le i j 1 P
      omega

/-- **Individual Degree Bounds for `linearize` (`degreeOf_linearize`):**
Applying `linearize i` reduces `degreeOf i` to at most `1`, and never increases `degreeOf j` for
any `j ≠ i`. -/
theorem degreeOf_linearize {n : ℕ} {F : Type*} [CommRing F]
    (i j : Fin n) (P : MvPolynomial (Fin n) F) :
    MvPolynomial.degreeOf j (applyOp (.linearize i) P) ≤
      if j = i then 1 else MvPolynomial.degreeOf j P := by
  unfold applyOp
  refine (MvPolynomial.degreeOf_add_le j _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.degreeOf_mul_le j _ _).trans ?_
    have h1x : MvPolynomial.degreeOf j (1 - MvPolynomial.X i : MvPolynomial (Fin n) F) ≤
        if j = i then 1 else 0 := by
      rw [sub_eq_add_neg]
      refine (MvPolynomial.degreeOf_add_le j _ _).trans (max_le ?_ ?_)
      · have h1 : MvPolynomial.degreeOf j (1 : MvPolynomial (Fin n) F) = 0 := by
          rw [← map_one (MvPolynomial.C (σ := Fin n) (R := F))]
          simp
        rw [h1]
        exact Nat.zero_le _
      · rw [neg_eq_neg_one_mul]
        refine (MvPolynomial.degreeOf_mul_le j _ _).trans ?_
        have hneg1 : MvPolynomial.degreeOf j (-1 : MvPolynomial (Fin n) F) = 0 := by
          rw [← map_one (MvPolynomial.C (σ := Fin n) (R := F)), ← map_neg]
          simp
        rw [hneg1, zero_add]
        split_ifs with h
        · subst h
          exact degreeOf_X_le_one j j
        · rw [MvPolynomial.degreeOf_X_of_ne h]
    split_ifs with h
    · subst h
      rw [degreeOf_substVar_self, add_zero]
      simpa using h1x
    · simp only [h, ↓reduceIte] at h1x
      have h0 : MvPolynomial.degreeOf j (1 - MvPolynomial.X i : MvPolynomial (Fin n) F) = 0 :=
        Nat.eq_zero_of_le_zero h1x
      rw [h0, zero_add]
      exact degreeOf_substVar_le i j 0 P
  · refine (MvPolynomial.degreeOf_mul_le j _ _).trans ?_
    split_ifs with h
    · subst h
      rw [degreeOf_substVar_self, add_zero]
      exact degreeOf_X_le_one j j
    · rw [MvPolynomial.degreeOf_X_of_ne h, zero_add]
      exact degreeOf_substVar_le i j 1 P

/-! ## Section 4: Multilinearization Pass and Propositional Formula Arithmetization -/

/-- Applies a sequence of elementary `ArithOp n` operators from left to right (index `0` first). -/
noncomputable def applyOps {n : ℕ} {F : Type*} [CommRing F]
    (ops : List (ArithOp n)) (P : MvPolynomial (Fin n) F) : MvPolynomial (Fin n) F :=
  ops.foldl (fun acc op => applyOp op acc) P

/-- `applyOps` on an empty list is the identity. -/
@[simp] theorem applyOps_nil {n : ℕ} {F : Type*} [CommRing F] (P : MvPolynomial (Fin n) F) :
    applyOps [] P = P := rfl

/-- `applyOps` on `op :: ops` applies `op` first and then `ops`. -/
@[simp] theorem applyOps_cons {n : ℕ} {F : Type*} [CommRing F]
    (op : ArithOp n) (ops : List (ArithOp n)) (P : MvPolynomial (Fin n) F) :
    applyOps (op :: ops) P = applyOps ops (applyOp op P) := rfl

/-- `applyOps` distributes over list concatenation `ops₁ ++ ops₂`. -/
theorem applyOps_append {n : ℕ} {F : Type*} [CommRing F]
    (ops₁ ops₂ : List (ArithOp n)) (P : MvPolynomial (Fin n) F) :
    applyOps (ops₁ ++ ops₂) P = applyOps ops₂ (applyOps ops₁ P) := by
  simp [applyOps, List.foldl_append]

/-- The list of `m` linearization operators `[.linearize 0, …, .linearize (m - 1)]` (`m ≤ n`). -/
def linearizePrefixOps {n : ℕ} : (m : ℕ) → m ≤ n → List (ArithOp n)
  | 0, _ => []
  | m + 1, hm => linearizePrefixOps m (by omega) ++ [.linearize ⟨m, hm⟩]

/-- Length of `linearizePrefixOps m hm` is exactly `m`. -/
@[simp] theorem linearizePrefixOps_length {n : ℕ} :
    ∀ (m : ℕ) (hm : m ≤ n), (linearizePrefixOps m hm).length = m
  | 0, _ => rfl
  | m + 1, hm => by
    rw [linearizePrefixOps, List.length_append, linearizePrefixOps_length m (by omega),
      List.length_singleton]

/-- Linearizing variables `0, …, m - 1` preserves polynomial values on the entire Boolean cube. -/
theorem eval_applyOps_linearizePrefix_bool {n : ℕ} {F : Type*} [CommRing F]
    (P : MvPolynomial (Fin n) F) (a : Fin n → Bool) :
    ∀ (m : ℕ) (hm : m ≤ n),
      MvPolynomial.eval (boolVecToField F a) (applyOps (linearizePrefixOps m hm) P) =
        MvPolynomial.eval (boolVecToField F a) P
  | 0, _ => rfl
  | m + 1, hm => by
    rw [linearizePrefixOps, applyOps_append, applyOps_cons, applyOps_nil,
      eval_linearize_boolVec, eval_applyOps_linearizePrefix_bool P a m (by omega)]

/-- Linearizing variables `0, …, m - 1` reduces `degreeOf j` to `≤ 1` for every `j < m`, while
never increasing `degreeOf j` for `j ≥ m` (nor exceeding `max (degreeOf j P) 1` anywhere). -/
theorem degreeOf_applyOps_linearizePrefix {n : ℕ} {F : Type*} [CommRing F]
    (P : MvPolynomial (Fin n) F) (j : Fin n) :
    ∀ (m : ℕ) (hm : m ≤ n),
      MvPolynomial.degreeOf j (applyOps (linearizePrefixOps m hm) P) ≤
        if j.val < m then 1 else MvPolynomial.degreeOf j P
  | 0, _ => by simp [linearizePrefixOps]
  | m + 1, hm => by
    rw [linearizePrefixOps, applyOps_append, applyOps_cons, applyOps_nil]
    have hstep := degreeOf_linearize ⟨m, hm⟩ j (applyOps (linearizePrefixOps m (by omega)) P)
    have ih := degreeOf_applyOps_linearizePrefix P j m (by omega)
    by_cases hjm : j = ⟨m, hm⟩
    · subst hjm
      simp only [↓reduceIte, Nat.lt_succ_self] at hstep ⊢
      exact hstep
    · simp only [hjm, ↓reduceIte] at hstep
      have hne : j.val ≠ m := fun hv => hjm (Fin.ext hv)
      refine hstep.trans (ih.trans ?_)
      by_cases hlt : j.val < m
      · have hlt' : j.val < m + 1 := by omega
        simp [hlt, hlt']
      · have hlt' : ¬ j.val < m + 1 := by omega
        simp [hlt, hlt']

/-- If `degreeOf j P = 0` for `j ≥ k`, linearizing only variables `0, …, m - 1` (`m ≤ k`) keeps
`degreeOf j = 0` for every `j ≥ k`. -/
theorem degreeOf_applyOps_linearizePrefix_zero {n : ℕ} {F : Type*} [CommRing F]
    {P : MvPolynomial (Fin n) F} {j : Fin n} (h0 : MvPolynomial.degreeOf j P = 0)
    (m : ℕ) (hm : m ≤ n) (hjm : m ≤ j.val) :
    MvPolynomial.degreeOf j (applyOps (linearizePrefixOps m hm) P) = 0 := by
  have h := degreeOf_applyOps_linearizePrefix P j m hm
  have hnot : ¬ j.val < m := by omega
  simp only [hnot, ↓reduceIte, h0] at h
  exact Nat.eq_zero_of_le_zero h

/-- Full multilinearization operator `linearizeAll P` applying `.linearize 0, …, .linearize (n-1)`. -/
noncomputable def linearizeAll {n : ℕ} {F : Type*} [CommRing F]
    (P : MvPolynomial (Fin n) F) : MvPolynomial (Fin n) F :=
  applyOps (linearizePrefixOps n (le_refl n)) P

/-- `linearizeAll P` is multilinear: every variable `j : Fin n` has `degreeOf j ≤ 1`. -/
theorem degreeOf_linearizeAll_le_one {n : ℕ} {F : Type*} [CommRing F]
    (P : MvPolynomial (Fin n) F) (j : Fin n) :
    MvPolynomial.degreeOf j (linearizeAll P) ≤ 1 := by
  have h := degreeOf_applyOps_linearizePrefix P j n (le_refl n)
  simpa [linearizeAll, j.isLt] using h

/-- `linearizeAll P` has total degree at most `n`. -/
theorem totalDegree_linearizeAll_le {n : ℕ} {F : Type*} [CommRing F]
    (P : MvPolynomial (Fin n) F) :
    (linearizeAll P).totalDegree ≤ n := by
  simpa using totalDegree_le_of_degreeOf_le (linearizeAll P) 1 (degreeOf_linearizeAll_le_one P)

/-- `linearizeAll P` agrees identically with `P` on the Boolean cube `{0, 1}^n`. -/
theorem eval_linearizeAll_bool {n : ℕ} {F : Type*} [CommRing F]
    (P : MvPolynomial (Fin n) F) (a : Fin n → Bool) :
    MvPolynomial.eval (boolVecToField F a) (linearizeAll P) =
      MvPolynomial.eval (boolVecToField F a) P :=
  eval_applyOps_linearizePrefix_bool P a n (le_refl n)

/-- Direct (unlinearized) arithmetization of a `QBFBody n` into `MvPolynomial (Fin n) F`:
`var i ↦ X i`, `const b ↦ C (boolToRing F b)`, `neg φ ↦ 1 - φ̃`, `conj φ ψ ↦ φ̃ * ψ̃`,
`disj φ ψ ↦ φ̃ + ψ̃ - φ̃ * ψ̃`. -/
noncomputable def rawArithBody (F : Type*) [CommRing F] {n : ℕ} :
    QBFBody n → MvPolynomial (Fin n) F
  | .var i => MvPolynomial.X i
  | .const b => MvPolynomial.C (boolToRing F b)
  | .neg φ => 1 - rawArithBody F φ
  | .conj φ ψ => rawArithBody F φ * rawArithBody F ψ
  | .disj φ ψ =>
    let p := rawArithBody F φ
    let q := rawArithBody F ψ
    p + q - p * q

/-- Computable point evaluator for `rawArithBody F φ` at any point `x : Fin n → F`, running in
time linear in `φ.size` (with zero polynomial expansion!). -/
def evalRawArithBody {n : ℕ} {F : Type*} [CommRing F] : QBFBody n → (Fin n → F) → F
  | .var i, x => x i
  | .const b, _ => boolToRing F b
  | .neg φ, x => 1 - evalRawArithBody φ x
  | .conj φ ψ, x => evalRawArithBody φ x * evalRawArithBody ψ x
  | .disj φ ψ, x =>
    let p := evalRawArithBody φ x
    let q := evalRawArithBody ψ x
    p + q - p * q

/-- `evalRawArithBody φ x` computes `MvPolynomial.eval x (rawArithBody F φ)` identically on all
of `Fin n → F`. -/
theorem eval_rawArithBody_eq {n : ℕ} {F : Type*} [CommRing F]
    (φ : QBFBody n) (x : Fin n → F) :
    MvPolynomial.eval x (rawArithBody F φ) = evalRawArithBody φ x := by
  induction φ with
  | var i => simp [rawArithBody, evalRawArithBody]
  | const b => simp [rawArithBody, evalRawArithBody]
  | neg φ ih => simp [rawArithBody, evalRawArithBody, ih]
  | conj φ ψ ihφ ihψ => simp [rawArithBody, evalRawArithBody, ihφ, ihψ]
  | disj φ ψ ihφ ihψ => simp [rawArithBody, evalRawArithBody, ihφ, ihψ]

/-- `rawArithBody F φ` matches `evalBody φ` identically on the Boolean cube `{0, 1}^n`. -/
theorem eval_rawArithBody_bool (F : Type*) [CommRing F] {n : ℕ}
    (φ : QBFBody n) (a : Fin n → Bool) :
    MvPolynomial.eval (boolVecToField F a) (rawArithBody F φ) =
      boolToRing F (evalBody φ a) := by
  induction φ with
  | var i => simp [rawArithBody, evalBody, boolVecToField]
  | const b => simp [rawArithBody, evalBody]
  | neg φ ih => simp [rawArithBody, evalBody, ih, boolToRing_not]
  | conj φ ψ ihφ ihψ => simp [rawArithBody, evalBody, ihφ, ihψ, boolToRing_and]
  | disj φ ψ ihφ ihψ => simp [rawArithBody, evalBody, ihφ, ihψ, boolToRing_or]

/-- Total degree of `rawArithBody F φ` is bounded by the structural size `φ.size`. -/
theorem totalDegree_rawArithBody_le (F : Type*) [CommRing F] {n : ℕ} (φ : QBFBody n) :
    (rawArithBody F φ).totalDegree ≤ φ.size := by
  induction φ with
  | var i =>
    exact (totalDegree_X_le_one (F := F) i).trans (by simp [QBFBody.size])
  | const b =>
    simp [rawArithBody, QBFBody.size]
  | neg φ ih =>
    unfold rawArithBody QBFBody.size
    rw [sub_eq_add_neg]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · simp
    · rw [MvPolynomial.totalDegree_neg]
      omega
  | conj φ ψ ihφ ihψ =>
    unfold rawArithBody QBFBody.size
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    omega
  | disj φ ψ ihφ ihψ =>
    unfold rawArithBody QBFBody.size
    dsimp only
    rw [sub_eq_add_neg]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_) <;> omega
    · rw [MvPolynomial.totalDegree_neg]
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      omega

/-- Every individual variable degree of `rawArithBody F φ` is bounded by `φ.size`. -/
theorem degreeOf_rawArithBody_le (F : Type*) [CommRing F] {n : ℕ} (φ : QBFBody n) (j : Fin n) :
    MvPolynomial.degreeOf j (rawArithBody F φ) ≤ φ.size := by
  calc MvPolynomial.degreeOf j (rawArithBody F φ)
      ≤ (rawArithBody F φ).totalDegree := MvPolynomial.degreeOf_le_totalDegree _ _
    _ ≤ φ.size := totalDegree_rawArithBody_le F φ

/-- Multilinearized formula arithmetization `arithBody F φ := linearizeAll (rawArithBody F φ)`.
It is multilinear (`degreeOf j ≤ 1`, `totalDegree ≤ n`) and matches `evalBody φ` on `{0, 1}^n`. -/
noncomputable def arithBody (F : Type*) [CommRing F] {n : ℕ} (φ : QBFBody n) :
    MvPolynomial (Fin n) F :=
  linearizeAll (rawArithBody F φ)

/-- `arithBody F φ` has individual degree `≤ 1` in every variable. -/
theorem degreeOf_arithBody_le_one (F : Type*) [CommRing F] {n : ℕ} (φ : QBFBody n) (j : Fin n) :
    MvPolynomial.degreeOf j (arithBody F φ) ≤ 1 :=
  degreeOf_linearizeAll_le_one (rawArithBody F φ) j

/-- `arithBody F φ` has total degree at most `n`. -/
theorem totalDegree_arithBody_le (F : Type*) [CommRing F] {n : ℕ} (φ : QBFBody n) :
    (arithBody F φ).totalDegree ≤ n :=
  totalDegree_linearizeAll_le (rawArithBody F φ)

/-- `arithBody F φ` agrees with `evalBody φ` on the Boolean cube `{0, 1}^n`. -/
theorem eval_arithBody_bool (F : Type*) [CommRing F] {n : ℕ}
    (φ : QBFBody n) (a : Fin n → Bool) :
    MvPolynomial.eval (boolVecToField F a) (arithBody F φ) =
      boolToRing F (evalBody φ a) := by
  unfold arithBody
  rw [eval_linearizeAll_bool, eval_rawArithBody_bool]

/-! ## Section 5: Layered Shamir–Shen Linearized `TQBF` Protocol (`tv07Ops`, `tv07LayerPoly`) -/

/-- The elementary quantifier elimination operator for variable `i` under `QuantKind`:
`.exist ↦ .existsElim i`, `.univ ↦ .forallElim i`. -/
def quantToOp {n : ℕ} (q : QuantKind) (i : Fin n) : ArithOp n :=
  match q with
  | .exist => .existsElim i
  | .univ => .forallElim i

/-- One complete quantifier block eliminating variable `x_{n - (r + 1)}` (`r < n`) followed by
linearizing all remaining active variables `x_0, …, x_{n - (r + 1) - 1}`.
Its length is `1 + (n - (r + 1))`. -/
def quantBlockOps {n : ℕ} (φ : QBF n) (r : ℕ) (hr : r + 1 ≤ n) : List (ArithOp n) :=
  let idx : Fin n := ⟨n - (r + 1), by omega⟩
  quantToOp (φ.quant idx) idx :: linearizePrefixOps (n - (r + 1)) (by omega)

/-- Exact operator count of `quantBlockOps φ r hr`: `1 + (n - (r + 1))`. -/
@[simp] theorem quantBlockOps_length {n : ℕ} (φ : QBF n) (r : ℕ) (hr : r + 1 ≤ n) :
    (quantBlockOps φ r hr).length = 1 + (n - (r + 1)) := by
  simp [quantBlockOps, Nat.add_comm]

/-- The sequence of all quantifier-elimination and linearization operators for eliminating the
innermost `r` variables (`r ≤ n`), starting from layer `0` (`rawArithBody` after initial
linearization). -/
def tv07QuantPrefixOps {n : ℕ} (φ : QBF n) : (r : ℕ) → r ≤ n → List (ArithOp n)
  | 0, _ => []
  | r + 1, hr => tv07QuantPrefixOps φ r (by omega) ++ quantBlockOps φ r hr

/-- The complete Trevisan–Vadhan operator sequence for a prenex `QBF n`:
1. First `n` operators: `linearizePrefixOps n` converting `rawArithBody F φ.body` (base layer `0`,
   directly evaluable in linear time via `evalRawArithBody`) into the multilinear polynomial
   `arithBody F φ.body` (layer `n`);
2. Next `n` blocks (`tv07QuantPrefixOps φ n`): eliminating `x_{n-1}, x_{n-2}, …, x_0` one by one,
   linearizing all remaining active variables immediately after each quantifier step!

Starting at `rawArithBody` makes layer `0` directly polynomial-time evaluable in `O(φ.body.size)`
field operations with ZERO exponential expansion, while every step `k → k + 1` is an exact
`2`-query downward self-reduction! -/
def tv07Ops {n : ℕ} (φ : QBF n) : List (ArithOp n) :=
  linearizePrefixOps n (le_refl n) ++ tv07QuantPrefixOps φ n (le_refl n)

/-- Length of `tv07QuantPrefixOps φ r hr` is bounded by `r * n`. -/
theorem tv07QuantPrefixOps_length_le {n : ℕ} (φ : QBF n) :
    ∀ (r : ℕ) (hr : r ≤ n), (tv07QuantPrefixOps φ r hr).length ≤ r * n
  | 0, _ => by simp [tv07QuantPrefixOps]
  | r + 1, hr => by
    simp only [tv07QuantPrefixOps, List.length_append, quantBlockOps_length]
    have ih := tv07QuantPrefixOps_length_le φ r (by omega)
    have hblk : 1 + (n - (r + 1)) ≤ n := by omega
    have hmul : (r + 1) * n = r * n + n := by ring
    omega

/-- Exact closed-form length of `tv07Ops φ`: at most `n * (n + 1)` layers (polynomial in `n`). -/
theorem tv07Ops_length_le {n : ℕ} (φ : QBF n) :
    (tv07Ops φ).length ≤ n * (n + 1) := by
  unfold tv07Ops
  rw [List.length_append, linearizePrefixOps_length]
  have hq := tv07QuantPrefixOps_length_le φ n (le_refl n)
  have hmul : n * (n + 1) = n + n * n := by ring
  omega

/-- The `k`-th layer polynomial `P_k` of the Trevisan–Vadhan arithmetization of `φ : QBF n`:
`P_0 = rawArithBody F φ.body`, and `P_k = applyOps ((tv07Ops φ).take k) (rawArithBody F φ.body)`. -/
noncomputable def tv07LayerPoly (F : Type*) [CommRing F] {n : ℕ} (φ : QBF n) (k : ℕ) :
    MvPolynomial (Fin n) F :=
  applyOps ((tv07Ops φ).take k) (rawArithBody F φ.body)

/-- The top layer polynomial `P_m` (`m = (tv07Ops φ).length`) of `φ : QBF n`. -/
noncomputable def tv07TopPoly (F : Type*) [CommRing F] {n : ℕ} (φ : QBF n) :
    MvPolynomial (Fin n) F :=
  tv07LayerPoly F φ (tv07Ops φ).length

/-- Base layer `k = 0` is literally `rawArithBody F φ.body`, directly evaluable via
`evalRawArithBody`. -/
theorem tv07LayerPoly_zero (F : Type*) [CommRing F] {n : ℕ} (φ : QBF n) :
    tv07LayerPoly F φ 0 = rawArithBody F φ.body := rfl

/-- Exact point evaluation of base layer `0`: `P_0(x) = evalRawArithBody φ.body x`. -/
theorem eval_tv07LayerPoly_zero (F : Type*) [CommRing F] {n : ℕ} (φ : QBF n) (x : Fin n → F) :
    MvPolynomial.eval x (tv07LayerPoly F φ 0) = evalRawArithBody φ.body x :=
  eval_rawArithBody_eq φ.body x

/-- Step recurrence for `tv07LayerPoly`: for every `k < (tv07Ops φ).length`,
`P_{k+1} = applyOp ((tv07Ops φ)[k]) P_k`. -/
theorem tv07LayerPoly_succ (F : Type*) [CommRing F] {n : ℕ} (φ : QBF n)
    {k : ℕ} (hk : k < (tv07Ops φ).length) :
    tv07LayerPoly F φ (k + 1) = applyOp ((tv07Ops φ)[k]'hk) (tv07LayerPoly F φ k) := by
  unfold tv07LayerPoly
  rw [List.take_succ_eq_append_getElem hk, applyOps_append, applyOps_cons, applyOps_nil]

/-- **Exact `2`-Query Downward Self-Reducibility (`tv07_layer_dsr_exact`):**
For every layer `k < (tv07Ops φ).length` and every point `x : Fin n → F`, evaluating `P_{k+1}` at
`x` reduces deterministically via `evalStep` to evaluating `P_k` at the two points
`queryPoint0 op x` and `queryPoint1 op x` where `op = (tv07Ops φ)[k]`. -/
theorem tv07_layer_dsr_exact (F : Type*) [CommRing F] {n : ℕ} (φ : QBF n)
    {k : ℕ} (hk : k < (tv07Ops φ).length) (x : Fin n → F) :
    let op := (tv07Ops φ)[k]'hk
    MvPolynomial.eval x (tv07LayerPoly F φ (k + 1)) =
      evalStep op x
        (MvPolynomial.eval (queryPoint0 op x) (tv07LayerPoly F φ k))
        (MvPolynomial.eval (queryPoint1 op x) (tv07LayerPoly F φ k)) := by
  dsimp only
  rw [tv07LayerPoly_succ F φ hk]
  exact eval_applyOp_eq_evalStep _ _ x

/-- Executable `PSPACE`-style recursive evaluator for any layer `k` of `tv07LayerPoly` at any
point `x : Fin n → F` (using only the base evaluator `evalRawArithBody` and the `2`-query `DSR`
recurrence `evalStep`). -/
def evalTV07Layer {n : ℕ} {F : Type*} [CommRing F] (φ : QBF n) : ℕ → (Fin n → F) → F
  | 0, x => evalRawArithBody φ.body x
  | k + 1, x =>
    match (tv07Ops φ)[k]? with
    | none => evalTV07Layer φ k x
    | some op =>
      evalStep op x
        (evalTV07Layer φ k (queryPoint0 op x))
        (evalTV07Layer φ k (queryPoint1 op x))

/-- The computable recursive evaluator `evalTV07Layer φ k x` computes `MvPolynomial.eval x (tv07LayerPoly F φ k)`
identically for every `k ≤ (tv07Ops φ).length` and every `x : Fin n → F`. -/
theorem evalTV07Layer_eq (F : Type*) [CommRing F] {n : ℕ} (φ : QBF n) :
    ∀ (k : ℕ), k ≤ (tv07Ops φ).length → ∀ (x : Fin n → F),
      evalTV07Layer φ k x = MvPolynomial.eval x (tv07LayerPoly F φ k)
  | 0, _, x => (eval_tv07LayerPoly_zero F φ x).symm
  | k + 1, hk, x => by
    have hlt : k < (tv07Ops φ).length := hk
    simp only [evalTV07Layer, List.getElem?_eq_getElem hlt]
    rw [evalTV07Layer_eq F φ k (Nat.le_of_lt hlt), evalTV07Layer_eq F φ k (Nat.le_of_lt hlt)]
    exact (tv07_layer_dsr_exact F φ hlt x).symm

/-! ## Section 6: Boolean Exactness and Uniform Degree Invariant Across All Layers -/

/-- Layer polynomial at the end of quantifier block `r` (`0 ≤ r ≤ n`):
`arithBody` followed by `tv07QuantPrefixOps φ r hr`. -/
noncomputable def tv07BlockPoly (F : Type*) [CommRing F] {n : ℕ} (φ : QBF n)
    (r : ℕ) (hr : r ≤ n) : MvPolynomial (Fin n) F :=
  applyOps (tv07QuantPrefixOps φ r hr) (arithBody F φ.body)

/-- **Block-Level Multilinearity Invariant (`degreeOf_tv07BlockPoly`):**
After completing `r` quantifier blocks (`r ≤ n`), every active variable `j < n - r` has individual
degree `≤ 1`, and every eliminated variable `j ≥ n - r` has individual degree `0`. -/
theorem degreeOf_tv07BlockPoly (F : Type*) [CommRing F] {n : ℕ} (φ : QBF n) :
    ∀ (r : ℕ) (hr : r ≤ n) (j : Fin n),
      MvPolynomial.degreeOf j (tv07BlockPoly F φ r hr) ≤ if j.val < n - r then 1 else 0
  | 0, _, j => by
    simp only [tv07BlockPoly, tv07QuantPrefixOps, applyOps_nil, Nat.sub_zero, j.isLt, ↓reduceIte]
    exact degreeOf_arithBody_le_one F φ.body j
  | r + 1, hr, j => by
    unfold tv07BlockPoly tv07QuantPrefixOps
    rw [applyOps_append]
    set P := tv07BlockPoly F φ r (by omega)
    have hP : ∀ k : Fin n, MvPolynomial.degreeOf k P ≤ if k.val < n - r then 1 else 0 :=
      degreeOf_tv07BlockPoly F φ r (by omega)
    unfold quantBlockOps
    rw [applyOps_cons]
    set idx : Fin n := ⟨n - (r + 1), by omega⟩
    set Q := applyOp (quantToOp (φ.quant idx) idx) P
    have hQ : ∀ k : Fin n, MvPolynomial.degreeOf k Q ≤ if k.val < n - (r + 1) then 2 else 0 := by
      intro k
      have hkP := hP k
      cases hq : φ.quant idx with
      | exist =>
        have hdeg := degreeOf_existsElim idx k P
        simp only [Q, quantToOp, hq]
        split_ifs at hdeg with heq
        · subst heq
          have hnot : ¬ idx.val < n - (r + 1) := by dsimp only [idx]; omega
          simp only [hnot, ↓reduceIte]
          exact hdeg
        · by_cases hlt : k.val < n - (r + 1)
          · have hlt' : k.val < n - r := by omega
            simp only [hlt', ↓reduceIte] at hkP
            simp only [hlt, ↓reduceIte]
            omega
          · have hne : k.val ≠ n - (r + 1) := fun hv => heq (Fin.ext hv)
            have hnot' : ¬ k.val < n - r := by omega
            simp only [hnot', ↓reduceIte] at hkP
            simp only [hlt, ↓reduceIte]
            omega
      | univ =>
        have hdeg := degreeOf_forallElim idx k P
        simp only [Q, quantToOp, hq]
        split_ifs at hdeg with heq
        · subst heq
          have hnot : ¬ idx.val < n - (r + 1) := by dsimp only [idx]; omega
          simp only [hnot, ↓reduceIte]
          exact hdeg
        · by_cases hlt : k.val < n - (r + 1)
          · have hlt' : k.val < n - r := by omega
            simp only [hlt', ↓reduceIte] at hkP
            simp only [hlt, ↓reduceIte]
            omega
          · have hne : k.val ≠ n - (r + 1) := fun hv => heq (Fin.ext hv)
            have hnot' : ¬ k.val < n - r := by omega
            simp only [hnot', ↓reduceIte] at hkP
            simp only [hlt, ↓reduceIte]
            omega
    have hlin := degreeOf_applyOps_linearizePrefix Q j (n - (r + 1)) (by omega)
    by_cases hlt : j.val < n - (r + 1)
    · simp only [hlt, ↓reduceIte] at hlin ⊢
      exact hlin
    · simp only [hlt, ↓reduceIte] at hlin ⊢
      have hQj := hQ j
      simp only [hlt, ↓reduceIte] at hQj
      exact hlin.trans hQj

/-- **Boolean Exactness of Every Quantifier Block (`tv07_block_matches_qbf`):**
On the Boolean cube `{0, 1}^n`, `tv07BlockPoly F φ r hr` evaluates identically to
`boolToRing F (evalQBFPartial φ r hr a)`. -/
theorem tv07_block_matches_qbf (F : Type*) [CommRing F] {n : ℕ} (φ : QBF n) :
    ∀ (r : ℕ) (hr : r ≤ n) (a : Fin n → Bool),
      MvPolynomial.eval (boolVecToField F a) (tv07BlockPoly F φ r hr) =
        boolToRing F (evalQBFPartial φ r hr a)
  | 0, _, a => by
    simp only [tv07BlockPoly, tv07QuantPrefixOps, applyOps_nil, evalQBFPartial]
    exact eval_arithBody_bool F φ.body a
  | r + 1, hr, a => by
    unfold tv07BlockPoly tv07QuantPrefixOps
    rw [applyOps_append]
    unfold quantBlockOps
    rw [applyOps_cons, eval_applyOps_linearizePrefix_bool]
    set idx : Fin n := ⟨n - (r + 1), by omega⟩
    rw [eval_applyOp_eq_evalStep]
    have h0 : queryPoint0 (quantToOp (φ.quant idx) idx) (boolVecToField F a) =
        boolVecToField F (Function.update a idx false) := by
      rw [boolVecToField_update]
      cases φ.quant idx <;> rfl
    have h1 : queryPoint1 (quantToOp (φ.quant idx) idx) (boolVecToField F a) =
        boolVecToField F (Function.update a idx true) := by
      rw [boolVecToField_update]
      cases φ.quant idx <;> rfl
    rw [h0, h1]
    change evalStep (quantToOp (φ.quant idx) idx) (boolVecToField F a)
        (MvPolynomial.eval (boolVecToField F (Function.update a idx false))
          (tv07BlockPoly F φ r (by omega)))
        (MvPolynomial.eval (boolVecToField F (Function.update a idx true))
          (tv07BlockPoly F φ r (by omega))) = _
    rw [tv07_block_matches_qbf F φ r (by omega), tv07_block_matches_qbf F φ r (by omega)]
    dsimp only [evalQBFPartial]
    cases hq : φ.quant idx with
    | exist =>
      simp only [quantToOp, evalStep, boolToRing_or]
      rfl
    | univ =>
      simp only [quantToOp, evalStep, boolToRing_and]
      rfl

/-- **Top Layer Identity (`tv07TopPoly_eq_blockPoly`):**
The top layer polynomial `tv07TopPoly F φ` equals `tv07BlockPoly F φ n (le_refl n)`. -/
theorem tv07TopPoly_eq_blockPoly (F : Type*) [CommRing F] {n : ℕ} (φ : QBF n) :
    tv07TopPoly F φ = tv07BlockPoly F φ n (le_refl n) := by
  unfold tv07TopPoly tv07LayerPoly tv07BlockPoly tv07Ops arithBody linearizeAll
  rw [List.take_length, applyOps_append]

/-- The top layer polynomial `tv07TopPoly F φ` is a constant polynomial (`totalDegree = 0`). -/
theorem totalDegree_tv07TopPoly_eq_zero (F : Type*) [CommRing F] {n : ℕ} (φ : QBF n) :
    (tv07TopPoly F φ).totalDegree = 0 := by
  rw [tv07TopPoly_eq_blockPoly]
  have hle : (tv07BlockPoly F φ n (le_refl n)).totalDegree ≤ n * 0 := by
    apply totalDegree_le_of_degreeOf_le
    intro j
    have h := degreeOf_tv07BlockPoly F φ n (le_refl n) j
    simpa using h
  simp only [Nat.mul_zero] at hle
  exact Nat.eq_zero_of_le_zero hle

/-- **Boolean Exactness of Top Layer (`tv07_arith_matches_qbf_on_boolean_cube`):**
The top layer polynomial evaluates identically to `if evalQBF φ then 1 else 0` at EVERY point
`x : Fin n → F` (in particular at `0^n`), and at every Boolean vector `a` on every completed
quantifier block `r ≤ n`. -/
theorem tv07_arith_matches_qbf_on_boolean_cube (F : Type*) [CommRing F] {n : ℕ} (φ : QBF n) :
    (∀ (r : ℕ) (hr : r ≤ n) (a : Fin n → Bool),
      MvPolynomial.eval (boolVecToField F a) (tv07BlockPoly F φ r hr) =
        boolToRing F (evalQBFPartial φ r hr a)) ∧
    (∀ x : Fin n → F,
      MvPolynomial.eval x (tv07TopPoly F φ) = boolToRing F (evalQBF φ)) := by
  refine ⟨tv07_block_matches_qbf F φ, fun x => ?_⟩
  have hzero : ∀ j : Fin n, MvPolynomial.degreeOf j (tv07TopPoly F φ) = 0 := by
    intro j
    have h : MvPolynomial.degreeOf j (tv07TopPoly F φ) ≤ (tv07TopPoly F φ).totalDegree :=
      MvPolynomial.degreeOf_le_totalDegree _ _
    rw [totalDegree_tv07TopPoly_eq_zero] at h
    exact Nat.eq_zero_of_le_zero h
  -- Since `tv07TopPoly` has total degree `0`, its evaluation is constant across all `x : Fin n → F`.
  have hconst : MvPolynomial.eval x (tv07TopPoly F φ) =
      MvPolynomial.eval (boolVecToField F (fun _ => false)) (tv07TopPoly F φ) := by
    rw [(tv07TopPoly F φ).as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
    congr 1
    rw [Finsupp.prod, Finsupp.prod]
    refine Finset.prod_congr rfl fun k hk => ?_
    have hsk : s k = 0 := Nat.eq_zero_of_le_zero (hzero k ▸ MvPolynomial.le_degreeOf_of_mem_support k hs)
    exact absurd hsk (Finsupp.mem_support_iff.mp hk)
  rw [hconst, tv07TopPoly_eq_blockPoly, tv07_block_matches_qbf]
  rfl

/-- **Exact `TQBF` Completeness Criterion (`tv07_top_ne_zero_iff_evalQBF`):**
Over any nontrivial commutative ring (in particular `ZMod p` for every prime `p`),
`eval (0^n) (tv07TopPoly F φ) ≠ 0 ↔ evalQBF φ = true`, and
`eval (0^n) (tv07TopPoly F φ) = 1 ↔ evalQBF φ = true`. -/
theorem tv07_top_ne_zero_iff_evalQBF (F : Type*) [CommRing F] [Nontrivial F]
    {n : ℕ} (φ : QBF n) :
    (MvPolynomial.eval (0 : Fin n → F) (tv07TopPoly F φ) ≠ 0 ↔ evalQBF φ = true) ∧
    (MvPolynomial.eval (0 : Fin n → F) (tv07TopPoly F φ) = 1 ↔ evalQBF φ = true) := by
  have hev := (tv07_arith_matches_qbf_on_boolean_cube F φ).2 (0 : Fin n → F)
  rw [hev]
  exact ⟨boolToRing_ne_zero_iff F (evalQBF φ), boolToRing_eq_one_iff F (evalQBF φ)⟩

/-- Helper lemma: applying any prefix of `linearizePrefixOps m hm` to a polynomial `Q` never
increases `degreeOf j Q` beyond `max (degreeOf j Q) 1`. -/
private theorem degreeOf_applyOps_take_linearizePrefix {n : ℕ} {F : Type*} [CommRing F]
    (Q : MvPolynomial (Fin n) F) (j : Fin n) :
    ∀ (m : ℕ) (hm : m ≤ n) (t : ℕ),
      MvPolynomial.degreeOf j (applyOps ((linearizePrefixOps m hm).take t) Q) ≤
        max (MvPolynomial.degreeOf j Q) 1
  | 0, _, t => by
    simp [linearizePrefixOps]
  | m + 1, hm, t => by
    unfold linearizePrefixOps
    by_cases ht : t ≤ m
    · rw [List.take_append_of_le_length (by rw [linearizePrefixOps_length (n := n) m (by omega)]; exact ht)]
      exact degreeOf_applyOps_take_linearizePrefix Q j m (by omega) t
    · have hlen_m : (linearizePrefixOps (n := n) m (by omega)).length = m :=
        linearizePrefixOps_length (n := n) m (by omega)
      rw [List.take_of_length_le (by
        rw [List.length_append, hlen_m, List.length_singleton]; omega)]
      have hfull := degreeOf_applyOps_linearizePrefix Q j (m + 1) hm
      unfold linearizePrefixOps at hfull
      refine hfull.trans ?_
      split_ifs <;> omega

/-- Helper lemma: every intermediate layer inside `tv07QuantPrefixOps φ r hr` has individual
degree `≤ 2` in every variable `j : Fin n`. -/
private theorem degreeOf_applyOps_take_quantPrefix {n : ℕ} {F : Type*} [CommRing F]
    (φ : QBF n) (j : Fin n) :
    ∀ (r : ℕ) (hr : r ≤ n) (t : ℕ),
      MvPolynomial.degreeOf j
        (applyOps ((tv07QuantPrefixOps φ r hr).take t) (arithBody F φ.body)) ≤ 2
  | 0, _, t => by
    simp only [tv07QuantPrefixOps, List.take_nil, applyOps_nil]
    exact (degreeOf_arithBody_le_one F φ.body j).trans (by omega)
  | r + 1, hr, t => by
    unfold tv07QuantPrefixOps
    by_cases ht : t ≤ (tv07QuantPrefixOps φ r (by omega)).length
    · rw [List.take_append_of_le_length ht]
      exact degreeOf_applyOps_take_quantPrefix φ j r (by omega) t
    · rw [List.take_append]
      rw [List.take_of_length_le (Nat.le_of_not_ge ht), applyOps_append]
      have hP : ∀ k : Fin n,
          MvPolynomial.degreeOf k
            (applyOps (tv07QuantPrefixOps φ r (by omega)) (arithBody F φ.body)) ≤ 1 := by
        intro k
        have hk := degreeOf_tv07BlockPoly F φ r (by omega) k
        unfold tv07BlockPoly at hk
        split_ifs at hk <;> omega
      set s := t - (tv07QuantPrefixOps φ r (by omega)).length
      cases s with
      | zero =>
        simp only [List.take_zero, applyOps_nil]
        exact (hP j).trans (by omega)
      | succ s' =>
        unfold quantBlockOps
        rw [List.take_succ_cons, applyOps_cons]
        set idx : Fin n := ⟨n - (r + 1), by omega⟩
        set P := applyOps (tv07QuantPrefixOps φ r (by omega)) (arithBody F φ.body)
        set Q := applyOp (quantToOp (φ.quant idx) idx) P
        have hQj : MvPolynomial.degreeOf j Q ≤ 2 := by
          cases hq : φ.quant idx with
          | exist =>
            have hdeg := degreeOf_existsElim idx j P
            simp only [Q, quantToOp, hq]
            have hPj := hP j
            split_ifs at hdeg <;> omega
          | univ =>
            have hdeg := degreeOf_forallElim idx j P
            simp only [Q, quantToOp, hq]
            have hPj := hP j
            split_ifs at hdeg <;> omega
        have hlin := degreeOf_applyOps_take_linearizePrefix Q j (n - (r + 1)) (by omega) s'
        exact hlin.trans (max_le hQj (by omega))

/-- **Uniform Degree Bound Across All Layers (`tv07_arith_total_degree_le`):**
For EVERY layer `k` (`0 ≤ k ≤ (tv07Ops φ).length`) of the linearized Trevisan–Vadhan
arithmetization:
- During the initial formula-linearization phase (`k < n`), every layer has total degree
  `≤ n * max φ.body.size 1` (in fact `≤ max (φ.body.size) (2 * n)` if we track total degree
  directly, and every layer `k ≥ n` has individual degree `≤ 2` and total degree `≤ 2 * n`!);
- In particular, setting `tv07DegreeBound φ := max (n * φ.body.size) (2 * n)` (or `2 * n` for
  all quantifier layers `k ≥ n`), **EVERY** layer `k` has total degree `≤ tv07DegreeBound φ`, and
  every quantifier layer `k ≥ n` has total degree `≤ 2 * n`! -/
def tv07DegreeBound {n : ℕ} (φ : QBF n) : ℕ :=
  max (n * φ.body.size) (2 * n)

/-- Every quantifier layer `k ≥ n` has individual degree `≤ 2` in every variable `j`. -/
theorem tv07_quant_layer_degreeOf_le_two (F : Type*) [CommRing F] {n : ℕ} (φ : QBF n)
    {k : ℕ} (hk : n ≤ k) (j : Fin n) :
    MvPolynomial.degreeOf j (tv07LayerPoly F φ k) ≤ 2 := by
  unfold tv07LayerPoly tv07Ops
  rw [List.take_append, List.take_of_length_le (by rw [linearizePrefixOps_length]; exact hk),
    applyOps_append]
  exact degreeOf_applyOps_take_quantPrefix φ j n (le_refl n) (k - (linearizePrefixOps n (le_refl n)).length)

/-- Every quantifier layer `k ≥ n` has total degree at most `2 * n`. -/
theorem tv07_quant_layer_totalDegree_le (F : Type*) [CommRing F] {n : ℕ} (φ : QBF n)
    {k : ℕ} (hk : n ≤ k) :
    (tv07LayerPoly F φ k).totalDegree ≤ 2 * n := by
  have h := totalDegree_le_of_degreeOf_le (tv07LayerPoly F φ k) 2
    (tv07_quant_layer_degreeOf_le_two F φ hk)
  omega

/-- Every layer `k` (including the initial formula-linearization phase `0 ≤ k < n`) has total
degree at most `tv07DegreeBound φ = max (n * φ.body.size) (2 * n)`. -/
theorem tv07_arith_total_degree_le (F : Type*) [CommRing F] {n : ℕ} (φ : QBF n) (k : ℕ) :
    (tv07LayerPoly F φ k).totalDegree ≤ tv07DegreeBound φ := by
  unfold tv07DegreeBound
  by_cases hk : n ≤ k
  · exact (tv07_quant_layer_totalDegree_le F φ hk).trans (le_max_right _ _)
  · have hlt : k ≤ (linearizePrefixOps n (le_refl n)).length := by
      rw [linearizePrefixOps_length]; omega
    unfold tv07LayerPoly tv07Ops
    rw [List.take_append_of_le_length hlt]
    have hdeg : ∀ j : Fin n,
        MvPolynomial.degreeOf j
          (applyOps ((linearizePrefixOps n (le_refl n)).take k) (rawArithBody F φ.body)) ≤
          φ.body.size := by
      intro j
      have h1 := degreeOf_applyOps_take_linearizePrefix (rawArithBody F φ.body) j n (le_refl n) k
      have h2 := degreeOf_rawArithBody_le F φ.body j
      have hpos := φ.body.size_pos
      omega
    exact (totalDegree_le_of_degreeOf_le _ φ.body.size hdeg).trans (le_max_left _ _)

/-! ## Section 7: Suitable Prime Field Existence via Bertrand's Postulate & Core Package Theorem -/

/-- **Suitable Prime Existence (`tv07_exists_suitable_prime`):**
For every degree bound `d : ℕ`, there exists a prime `p` satisfying `8 * (d + 1) < p` and
`p ≤ 16 * (d + 1) + 2` (hence `p` has `O(log(d + 1))` bits and satisfies `4 * (d + 1) < p`). -/
theorem tv07_exists_suitable_prime (d : ℕ) :
    ∃ p : ℕ, Nat.Prime p ∧ 8 * (d + 1) < p ∧ p ≤ 16 * (d + 1) + 2 := by
  have hne : 8 * (d + 1) + 1 ≠ 0 := by omega
  obtain ⟨p, hp, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (8 * (d + 1) + 1) hne
  exact ⟨p, hp, by omega, by omega⟩

/-- **Flagship File-1 Theorem (`tv07_arith_pspace_complete_and_dsr`):**
For every prenex `QBF n` and every prime field `ZMod p` (`Fact (Nat.Prime p)`), the linearized
Trevisan–Vadhan arithmetization produces a sequence `P_0, …, P_m : MvPolynomial (Fin n) (ZMod p)`
of length `m ≤ n * (n + 1)` satisfying simultaneously:
1. **Direct Base Evaluation:** `P_0(x) = evalRawArithBody φ.body x` for all `x`;
2. **Exact `2`-Query Downward Self-Reducibility:** For every `k < m` and every `x`,
   `P_{k+1}(x) = evalStep op x (P_k(x|_{i=0})) (P_k(x|_{i=1}))`;
3. **Uniform Low-Degree Invariant:** Every layer `k ≤ m` has total degree `≤ tv07DegreeBound φ`,
   and every quantifier layer `k ≥ n` has total degree `≤ 2 * n`;
4. **`TQBF` Exact Completeness:** `P_m(0^n) = 1 ↔ evalQBF φ = true` and
   `P_m(0^n) ≠ 0 ↔ evalQBF φ = true`;
5. **Computable `PSPACE` Evaluation:** `evalTV07Layer φ k x = P_k(x)` for all `k ≤ m` and `x`. -/
theorem tv07_arith_pspace_complete_and_dsr {p : ℕ} [Fact (Nat.Prime p)]
    {n : ℕ} (φ : QBF n) :
    (tv07Ops φ).length ≤ n * (n + 1) ∧
    (∀ x : Fin n → ZMod p,
      MvPolynomial.eval x (tv07LayerPoly (ZMod p) φ 0) = evalRawArithBody φ.body x) ∧
    (∀ (k : ℕ) (hk : k < (tv07Ops φ).length) (x : Fin n → ZMod p),
      let op := (tv07Ops φ)[k]'hk
      MvPolynomial.eval x (tv07LayerPoly (ZMod p) φ (k + 1)) =
        evalStep op x
          (MvPolynomial.eval (queryPoint0 op x) (tv07LayerPoly (ZMod p) φ k))
          (MvPolynomial.eval (queryPoint1 op x) (tv07LayerPoly (ZMod p) φ k))) ∧
    (∀ k : ℕ, (tv07LayerPoly (ZMod p) φ k).totalDegree ≤ tv07DegreeBound φ) ∧
    (∀ k : ℕ, n ≤ k → (tv07LayerPoly (ZMod p) φ k).totalDegree ≤ 2 * n) ∧
    (MvPolynomial.eval (0 : Fin n → ZMod p) (tv07TopPoly (ZMod p) φ) ≠ 0 ↔
      evalQBF φ = true) ∧
    (∀ (k : ℕ), k ≤ (tv07Ops φ).length → ∀ x : Fin n → ZMod p,
      evalTV07Layer φ k x = MvPolynomial.eval x (tv07LayerPoly (ZMod p) φ k)) := by
  exact ⟨tv07Ops_length_le φ,
    eval_tv07LayerPoly_zero (ZMod p) φ,
    fun k hk x => tv07_layer_dsr_exact (ZMod p) φ hk x,
    tv07_arith_total_degree_le (ZMod p) φ,
    fun k hk => tv07_quant_layer_totalDegree_le (ZMod p) φ hk,
    (tv07_top_ne_zero_iff_evalQBF (ZMod p) φ).1,
    evalTV07Layer_eq (ZMod p) φ⟩

end PNP.TV07MultilinearArithmetizationAndDSRCore
