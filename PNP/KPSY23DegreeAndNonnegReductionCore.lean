/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HiddenPointerChasingMultipassLBCore
import PNP.CommunicationComplexityClassesCore
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# KPSY '23 Multilinear Predicate Degree, 1-Pass Streaming Upper Bound, & Nonnegative `AND_d` Reduction

This module formalizes Sections 1.1, 2.2, and 3 (Theorem 4, Corollary 5, and repaired Corollary 6)
of Gillat Kol, Dmitry Paramonov, Raghuvansh R. Saxena, and Huacheng Yu, *Characterizing the
Multi-Pass Streaming Complexity for Solving Boolean CSPs Exactly*, *14th Innovations in Theoretical
Computer Science Conference (ITCS 2023)*, LIPIcs Vol. 251, pp. 80:1–80:15,
`https://doi.org/10.4230/LIPIcs.ITCS.2023.80`:

1. **Boolean CSP & Positive-CSP Syntax and Exact Value (`Section 2.2`):**
   - Defines `CSPLiteral n`, `CSPClause n k`, `PosCSPLiteral n`, `PosCSPClause n k`, literal
     negation and formal-clause substitution, assignment values (`cspAssignVal`, `posCspAssignVal`),
     and exact optimum values (`MaxCSPVal`, `MaxPosCSPVal`, `MaxANDVal`) together with their
     decision predicates (`MaxCSPDecide`, `MaxPosCSPDecide`, `MaxANDDecide`).
2. **Exact Integer Möbius Inversion & Multilinear Predicate Degree (`Section 2.2`):**
   - Constructs the Möbius multilinear coefficients `mobiusCoeffInt` / `mobiusCoeff`, proves exact
     evaluation (`mobius_multilinear_eval`) and uniqueness over both `ℤ` and `ℝ`
     (`multilinear_coeff_unique`, `real_multilinear_coeff_eq_int`), and defines `predicateDegree f`.
3. **Deterministic 1-Pass `O_k(n^{deg(f)} log m)` Streaming Algorithm (`Section 1.1`):**
   - Expands each `k`-literal `f`-clause into an integer polynomial over monomials of degree
     `≤ predicateDegree f` (`clauseCoeff`) bounded by `8 ^ k`, proves `(n + 1) ^ d` monomial-count
     growth (`numDegMonoms_le_pow`), and constructs an explicit 1-pass `MultiPassStreamAlgo`
     (`onePassCSPDegreeAlgo`) computing `MaxCSPVal f Ψ` in
     `≤ (n + 1) ^ predicateDegree f * (3 * k + ⌈log₂(2m + 1)⌉)` bits.
4. **Repaired `Theorem 4`, `Corollary 5`, & Repaired One-Sided `Corollary 6` (`Section 3`):**
   - Proves `kpsy23_theorem4_nonneg_and_reduction` (`w' * AND_d(x) + w = Ψ_Φ(x)` with `w' > 0`,
     `w ≥ 0`, and nonnegative rational `α_C, α ≥ 0`) via coordinate-free iterative cancellation
     under the single natural-number potential `∑_{S ∈ badSets H} (2^d + 1)^{|S|}`.
   - Derives `Corollary 5` (`kpsy23_corollary5_maxand_to_maxcsp_bpp` and deterministic
     `kpsy23_corollary5_maxand_to_maxcsp_det`) preserving equal two-party clause counts.
   - Formalizes both the `52 / 25 > 2` overshoot falsifying the published two-sided formula in
     Corollary 6 under one-sided Equation (2) (`kpsy23_cor6_published_formula_overshoots`) and the
     repaired one-sided `(1 - (1 + α · 2^d) ε')`-approximation streaming reduction
     (`kpsy23_corollary6_repaired_onesided_approx`, `compileApproxMaxANDStream_solves`).

## References

- Gillat Kol, Dmitry Paramonov, Raghuvansh R. Saxena, and Huacheng Yu (2023), *Characterizing the
  Multi-Pass Streaming Complexity for Solving Boolean CSPs Exactly*, *ITCS 2023*, LIPIcs Vol. 251,
  Art. 80, pp. 80:1–80:15 (`https://doi.org/10.4230/LIPIcs.ITCS.2023.80`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.KPSY23DegreeAndNonnegReductionCore

private theorem ite_true {α : Sort*} {c : Prop} [Decidable c] (hc : c) {t e : α} :
    (if c then t else e) = t := by
  split_ifs; rfl

private theorem ite_false {α : Sort*} {c : Prop} [Decidable c] (hc : ¬c) {t e : α} :
    (if c then t else e) = e := by
  split_ifs; rfl

open Finset
open scoped BigOperators
open PNP.DeterministicQueryLiftingCore (DetCommProtocol HasCCCost)
open PNP.CommunicationComplexityClassesCore (PubRandProtocol countFin HasBPPCost)
open PNP.HiddenPointerChasingMultipassLBCore (MultiPassStreamAlgo RandMultiPassStreamAlgo)

/-! ## Section 1: Boolean CSP & Positive-CSP Syntax, Substitution, and Exact Values -/

/-- A literal or Boolean constant over `n` Boolean variables: `X_n = {0, 1, x_0, ¬x_0, ..., ¬x_{n-1}}`. -/
inductive CSPLiteral (n : ℕ) where
  | const (b : Bool)
  | var (i : Fin n)
  | negVar (i : Fin n)
  deriving DecidableEq, Repr

/-- Explicit equivalence between `CSPLiteral n` and `Bool ⊕ (Fin n ⊕ Fin n)`. -/
def CSPLiteral.equivSum (n : ℕ) : CSPLiteral n ≃ Bool ⊕ (Fin n ⊕ Fin n) where
  toFun
    | .const b => .inl b
    | .var i => .inr (.inl i)
    | .negVar i => .inr (.inr i)
  invFun
    | .inl b => .const b
    | .inr (.inl i) => .var i
    | .inr (.inr i) => .negVar i
  left_inv L := by cases L <;> rfl
  right_inv s := by rcases s with b | (i | i) <;> rfl

instance instFintypeCSPLiteral (n : ℕ) : Fintype (CSPLiteral n) :=
  Fintype.ofEquiv (Bool ⊕ (Fin n ⊕ Fin n)) (CSPLiteral.equivSum n).symm

/-- Exact cardinality `|X_n| = 2n + 2` of literals and constants over `n` variables. -/
theorem card_cspLiteral (n : ℕ) : Fintype.card (CSPLiteral n) = 2 * n + 2 := by
  rw [Fintype.card_congr (CSPLiteral.equivSum n)]
  simp only [Fintype.card_sum, Fintype.card_bool, Fintype.card_fin]
  omega

/-- Evaluate a literal `L : CSPLiteral n` under variable assignment `x : Fin n → Bool`. -/
def CSPLiteral.eval {n : ℕ} (L : CSPLiteral n) (x : Fin n → Bool) : Bool :=
  match L with
  | .const b => b
  | .var i => x i
  | .negVar i => !(x i)

/-- Syntactic negation of a literal in `X_n` (`0 ↔ 1`, `x_i ↔ ¬x_i`). -/
def CSPLiteral.neg {n : ℕ} : CSPLiteral n → CSPLiteral n
  | .const b => .const (!b)
  | .var i => .negVar i
  | .negVar i => .var i

/-- Syntactic negation negates literal evaluation pointwise. -/
@[simp]
theorem CSPLiteral.eval_neg {n : ℕ} (L : CSPLiteral n) (x : Fin n → Bool) :
    L.neg.eval x = !(L.eval x) := by
  cases L <;> simp [CSPLiteral.neg, CSPLiteral.eval]

/-- Double syntactic negation is the identity on `CSPLiteral n`. -/
@[simp]
theorem CSPLiteral.neg_neg {n : ℕ} (L : CSPLiteral n) : L.neg.neg = L := by
  cases L <;> simp [CSPLiteral.neg]

/-- Substitute a `d`-tuple of target literals `C : Fin d → CSPLiteral n` into a formal literal
`L : CSPLiteral d`. -/
def CSPLiteral.subst {d n : ℕ} (L : CSPLiteral d) (C : Fin d → CSPLiteral n) : CSPLiteral n :=
  match L with
  | .const b => .const b
  | .var j => C j
  | .negVar j => (C j).neg

/-- Evaluating a substituted literal coincides with evaluating `L` on the evaluated tuple `C`. -/
@[simp]
theorem CSPLiteral.eval_subst {d n : ℕ} (L : CSPLiteral d) (C : Fin d → CSPLiteral n)
    (x : Fin n → Bool) :
    (L.subst C).eval x = L.eval (fun j => (C j).eval x) := by
  cases L with
  | const _ => rfl
  | var _ => rfl
  | negVar j => exact CSPLiteral.eval_neg (C j) x

/-- A `k`-arity CSP clause over `n` Boolean variables (`C ∈ X_n^k`). -/
abbrev CSPClause (n k : ℕ) := Fin k → CSPLiteral n

/-- Evaluate predicate `f : (Fin k → Bool) → Bool` on clause `C : CSPClause n k` at `x`. -/
def CSPClause.evalPred {n k : ℕ} (f : (Fin k → Bool) → Bool) (C : CSPClause n k)
    (x : Fin n → Bool) : Bool :=
  f (fun j => (C j).eval x)

/-- `0/1` satisfaction value of `C : CSPClause n k` under predicate `f` and assignment `x`. -/
def CSPClause.satVal {n k : ℕ} (f : (Fin k → Bool) → Bool) (C : CSPClause n k)
    (x : Fin n → Bool) : ℕ :=
  if C.evalPred f x then 1 else 0

/-- Compose a formal `k`-clause `C' : CSPClause d k` over `d` formal variables with a `d`-clause
`C : CSPClause n d` over `n` target variables. -/
def CSPClause.subst {d n k : ℕ} (C' : CSPClause d k) (C : CSPClause n d) : CSPClause n k :=
  fun j => (C' j).subst C

/-- Clause composition commutes identically with predicate evaluation. -/
@[simp]
theorem CSPClause.evalPred_subst {d n k : ℕ} (f : (Fin k → Bool) → Bool)
    (C' : CSPClause d k) (C : CSPClause n d) (x : Fin n → Bool) :
    (C'.subst C).evalPred f x = C'.evalPred f (fun j => (C j).eval x) := by
  simp [CSPClause.evalPred, CSPClause.subst]

/-- Clause composition commutes identically with `0/1` satisfaction value. -/
@[simp]
theorem CSPClause.satVal_subst {d n k : ℕ} (f : (Fin k → Bool) → Bool)
    (C' : CSPClause d k) (C : CSPClause n d) (x : Fin n → Bool) :
    (C'.subst C).satVal f x = C'.satVal f (fun j => (C j).eval x) := by
  simp [CSPClause.satVal]

/-- A positive CSP literal (`{0, 1, x_0, ..., x_{n-1}}`, forbidding variable negations). -/
inductive PosCSPLiteral (n : ℕ) where
  | const (b : Bool)
  | var (i : Fin n)
  deriving DecidableEq, Repr

/-- Explicit equivalence between `PosCSPLiteral n` and `Bool ⊕ Fin n`. -/
def PosCSPLiteral.equivSum (n : ℕ) : PosCSPLiteral n ≃ Bool ⊕ Fin n where
  toFun
    | .const b => .inl b
    | .var i => .inr i
  invFun
    | .inl b => .const b
    | .inr i => .var i
  left_inv L := by cases L <;> rfl
  right_inv s := by cases s <;> rfl

instance instFintypePosCSPLiteral (n : ℕ) : Fintype (PosCSPLiteral n) :=
  Fintype.ofEquiv (Bool ⊕ Fin n) (PosCSPLiteral.equivSum n).symm

/-- Embed a positive literal into `CSPLiteral n`. -/
def PosCSPLiteral.toCSPLiteral {n : ℕ} : PosCSPLiteral n → CSPLiteral n
  | .const b => .const b
  | .var i => .var i

/-- Evaluate a positive literal under assignment `x : Fin n → Bool`. -/
def PosCSPLiteral.eval {n : ℕ} (L : PosCSPLiteral n) (x : Fin n → Bool) : Bool :=
  L.toCSPLiteral.eval x

/-- A `k`-arity positive CSP clause over `n` variables (`C ∈ {0, 1, x_0, ..., x_{n-1}}^k`). -/
abbrev PosCSPClause (n k : ℕ) := Fin k → PosCSPLiteral n

/-- Embed a positive `k`-clause into `CSPClause n k`. -/
def PosCSPClause.toCSPClause {n k : ℕ} (C : PosCSPClause n k) : CSPClause n k :=
  fun j => (C j).toCSPLiteral

/-- Number of clauses in `Ψ : List (CSPClause n k)` satisfied by assignment `x : Fin n → Bool`. -/
def cspAssignVal {n k : ℕ} (f : (Fin k → Bool) → Bool) (Ψ : List (CSPClause n k))
    (x : Fin n → Bool) : ℕ :=
  (Ψ.map fun C => C.satVal f x).sum

/-- The empty clause list satisfies `0` clauses under every assignment. -/
@[simp]
theorem cspAssignVal_nil {n k : ℕ} (f : (Fin k → Bool) → Bool) (x : Fin n → Bool) :
    cspAssignVal f [] x = 0 := rfl

/-- Prepending clause `C` adds `C.satVal f x` to `cspAssignVal f Ψ x`. -/
@[simp]
theorem cspAssignVal_cons {n k : ℕ} (f : (Fin k → Bool) → Bool) (C : CSPClause n k)
    (Ψ : List (CSPClause n k)) (x : Fin n → Bool) :
    cspAssignVal f (C :: Ψ) x = C.satVal f x + cspAssignVal f Ψ x := by
  simp [cspAssignVal]

/-- Assignment value is additive across concatenated clause lists. -/
@[simp]
theorem cspAssignVal_append {n k : ℕ} (f : (Fin k → Bool) → Bool)
    (Ψ₁ Ψ₂ : List (CSPClause n k)) (x : Fin n → Bool) :
    cspAssignVal f (Ψ₁ ++ Ψ₂) x = cspAssignVal f Ψ₁ x + cspAssignVal f Ψ₂ x := by
  simp [cspAssignVal, List.map_append, List.sum_append]

/-- Every assignment satisfies at most `Ψ.length` clauses. -/
theorem cspAssignVal_le_length {n k : ℕ} (f : (Fin k → Bool) → Bool)
    (Ψ : List (CSPClause n k)) (x : Fin n → Bool) :
    cspAssignVal f Ψ x ≤ Ψ.length := by
  induction Ψ with
  | nil => simp
  | cons C Ψ ih =>
      simp only [cspAssignVal_cons, List.length_cons, CSPClause.satVal]
      split_ifs <;> omega

/-- Exact value `Max-CSP_n^f(Ψ) = max_{x ∈ {0, 1}^n} Ψ(x)` (Equation 1). -/
def MaxCSPVal {n k : ℕ} (f : (Fin k → Bool) → Bool) (Ψ : List (CSPClause n k)) : ℕ :=
  (Finset.univ : Finset (Fin n → Bool)).sup (cspAssignVal f Ψ)

/-- Any assignment `x` achieves at most `MaxCSPVal f Ψ`. -/
theorem cspAssignVal_le_MaxCSPVal {n k : ℕ} (f : (Fin k → Bool) → Bool)
    (Ψ : List (CSPClause n k)) (x : Fin n → Bool) :
    cspAssignVal f Ψ x ≤ MaxCSPVal f Ψ :=
  Finset.le_sup (Finset.mem_univ x)

/-- There exists an optimal assignment `x : Fin n → Bool` attaining `MaxCSPVal f Ψ`. -/
theorem exists_assign_eq_MaxCSPVal {n k : ℕ} (f : (Fin k → Bool) → Bool)
    (Ψ : List (CSPClause n k)) :
    ∃ x : Fin n → Bool, cspAssignVal f Ψ x = MaxCSPVal f Ψ := by
  have hne : (Finset.univ : Finset (Fin n → Bool)).Nonempty := ⟨fun _ => false, Finset.mem_univ _⟩
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin n → Bool)) hne
    (cspAssignVal f Ψ)
  exact ⟨x, hx.symm⟩

/-- Upper-bounding `MaxCSPVal f Ψ` is equivalent to upper-bounding every assignment. -/
theorem MaxCSPVal_le_iff {n k : ℕ} (f : (Fin k → Bool) → Bool)
    (Ψ : List (CSPClause n k)) (B : ℕ) :
    MaxCSPVal f Ψ ≤ B ↔ ∀ x : Fin n → Bool, cspAssignVal f Ψ x ≤ B := by
  simp [MaxCSPVal, Finset.sup_le_iff]

/-- Lower-bounding `MaxCSPVal f Ψ` is equivalent to exhibiting one witness assignment. -/
theorem le_MaxCSPVal_iff {n k : ℕ} (f : (Fin k → Bool) → Bool)
    (Ψ : List (CSPClause n k)) (B : ℕ) :
    B ≤ MaxCSPVal f Ψ ↔ ∃ x : Fin n → Bool, B ≤ cspAssignVal f Ψ x := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := exists_assign_eq_MaxCSPVal f Ψ
    exact ⟨x, hx ▸ h⟩
  · rintro ⟨x, hx⟩
    exact le_trans hx (cspAssignVal_le_MaxCSPVal f Ψ x)

/-- `MaxCSPVal f Ψ` never exceeds the total number of clauses `Ψ.length`. -/
theorem MaxCSPVal_le_length {n k : ℕ} (f : (Fin k → Bool) → Bool) (Ψ : List (CSPClause n k)) :
    MaxCSPVal f Ψ ≤ Ψ.length :=
  (MaxCSPVal_le_iff f Ψ Ψ.length).mpr (cspAssignVal_le_length f Ψ)

/-- Number of positive clauses in `Ψ : List (PosCSPClause n k)` satisfied by `x`. -/
def posCspAssignVal {n k : ℕ} (f : (Fin k → Bool) → Bool) (Ψ : List (PosCSPClause n k))
    (x : Fin n → Bool) : ℕ :=
  cspAssignVal f (Ψ.map PosCSPClause.toCSPClause) x

/-- Exact value `Max-Pos-CSP_n^f(Ψ)` over positive clauses. -/
def MaxPosCSPVal {n k : ℕ} (f : (Fin k → Bool) → Bool) (Ψ : List (PosCSPClause n k)) : ℕ :=
  MaxCSPVal f (Ψ.map PosCSPClause.toCSPClause)

/-- The `d`-bit conjunction predicate `AND_d(x_0, ..., x_{d-1}) = ⋀_{j < d} x_j`. -/
def andPred (d : ℕ) (x : Fin d → Bool) : Bool :=
  (List.finRange d).all fun j => x j

/-- `andPred d x = true` iff every coordinate `j : Fin d` is `true`. -/
theorem andPred_eq_true_iff {d : ℕ} {x : Fin d → Bool} :
    andPred d x = true ↔ ∀ j : Fin d, x j = true := by
  simp [andPred, List.all_eq_true, List.mem_finRange]

/-- Exact value `Max-AND_n^d(Ψ) = Max-CSP_n^{AND_d}(Ψ)`. -/
def MaxANDVal (n d : ℕ) (Ψ : List (CSPClause n d)) : ℕ :=
  MaxCSPVal (andPred d) Ψ

/-- Exact decision predicate for `Max-CSP_n^f(Ψ, v)`: returns `true` iff `MaxCSPVal f Ψ ≥ v`. -/
def MaxCSPDecide {n k : ℕ} (f : (Fin k → Bool) → Bool) (Ψ : List (CSPClause n k)) (v : ℕ) : Bool :=
  decide (v ≤ MaxCSPVal f Ψ)

/-- Exact decision predicate for `Max-Pos-CSP_n^f(Ψ, v)`: returns `true` iff `MaxPosCSPVal f Ψ ≥ v`. -/
def MaxPosCSPDecide {n k : ℕ} (f : (Fin k → Bool) → Bool) (Ψ : List (PosCSPClause n k))
    (v : ℕ) : Bool :=
  decide (v ≤ MaxPosCSPVal f Ψ)

/-- Exact decision predicate for `Max-AND_n^d(Ψ, v)`: returns `true` iff `MaxANDVal n d Ψ ≥ v`. -/
def MaxANDDecide (n d : ℕ) (Ψ : List (CSPClause n d)) (v : ℕ) : Bool :=
  decide (v ≤ MaxANDVal n d Ψ)

/-! ## Section 2: Exact Integer Möbius Inversion & Multilinear Predicate Degree -/

/-- Convert `Bool` to `{0, 1} ⊆ ℤ`. -/
def boolToInt (b : Bool) : ℤ :=
  if b then 1 else 0

/-- Characteristic Boolean assignment `1_T : Fin k → Bool` of a subset `T : Finset (Fin k)`. -/
def indVec {k : ℕ} (T : Finset (Fin k)) : Fin k → Bool :=
  fun i => decide (i ∈ T)

/-- Subset `{i : Fin k | x i = true}` of true coordinates of `x : Fin k → Bool`. -/
def trueSet {k : ℕ} (x : Fin k → Bool) : Finset (Fin k) :=
  Finset.univ.filter fun i => x i = true

/-- Coordinate `i` belongs to `trueSet x` iff `x i = true`. -/
@[simp]
theorem mem_trueSet {k : ℕ} {x : Fin k → Bool} {i : Fin k} :
    i ∈ trueSet x ↔ x i = true := by
  simp [trueSet]

/-- Taking `trueSet` of an indicator vector `indVec T` recovers `T`. -/
@[simp]
theorem trueSet_indVec {k : ℕ} (T : Finset (Fin k)) : trueSet (indVec T) = T := by
  ext i; simp [trueSet, indVec]

/-- Taking `indVec` of `trueSet x` recovers `x`. -/
@[simp]
theorem indVec_trueSet {k : ℕ} (x : Fin k → Bool) : indVec (trueSet x) = x := by
  funext i; simp [indVec, trueSet]

/-- Multilinear monomial `T_S(x) = ∏_{i ∈ S} x_i ∈ {0, 1} ⊆ ℤ`. -/
def monoEval {k : ℕ} (S : Finset (Fin k)) (x : Fin k → Bool) : ℤ :=
  if S ⊆ trueSet x then 1 else 0

/-- `monoEval S x` coincides with the integer product `∏ i ∈ S, boolToInt (x i)`. -/
theorem monoEval_eq_prod {k : ℕ} (S : Finset (Fin k)) (x : Fin k → Bool) :
    monoEval S x = ∏ i ∈ S, boolToInt (x i) := by
  unfold monoEval boolToInt
  by_cases h : S ⊆ trueSet x
  · rw [ite_true h]
    symm
    apply Finset.prod_eq_one
    intro i hi
    have hxi : x i = true := mem_trueSet.mp (h hi)
    simp [hxi]
  · rw [ite_false h]
    rw [Finset.not_subset] at h
    obtain ⟨i, hiS, hnot⟩ := h
    have hxi : x i = false := by
      cases hx : x i
      · rfl
      · exact False.elim (hnot (mem_trueSet.mpr hx))
    symm
    exact Finset.prod_eq_zero hiS (by simp [hxi])

/-- Alternating sum `∑_{U ⊆ A} (-1)^{|U|} = [A = ∅]` over the powerset of a finite set `A`. -/
theorem alternating_powerset_sum {α : Type*} [DecidableEq α] (A : Finset α) :
    ∑ U ∈ A.powerset, (-1 : ℤ) ^ U.card = if A = ∅ then 1 else 0 := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a B ha ih =>
      have hne : insert a B ≠ ∅ := Finset.insert_ne_empty a B
      rw [ite_false hne, Finset.powerset_insert, Finset.sum_union]
      · have himg : ∑ U ∈ B.powerset.image (insert a), (-1 : ℤ) ^ U.card =
            - ∑ U ∈ B.powerset, (-1 : ℤ) ^ U.card := by
          rw [Finset.sum_image]
          · have hcongr : ∑ U ∈ B.powerset, (-1 : ℤ) ^ (insert a U).card =
                ∑ U ∈ B.powerset, (-1 : ℤ) * (-1 : ℤ) ^ U.card := by
              refine Finset.sum_congr rfl fun U hU => ?_
              have haU : a ∉ U := fun hmem => ha ((Finset.mem_powerset.mp hU) hmem)
              rw [Finset.card_insert_of_notMem haU, pow_succ]
              ring
            rw [hcongr, ← Finset.mul_sum]
            ring
          · intro U₁ hU₁ U₂ hU₂ heq
            have ha₁ : a ∉ U₁ := fun hmem => ha ((Finset.mem_powerset.mp hU₁) hmem)
            have ha₂ : a ∉ U₂ := fun hmem => ha ((Finset.mem_powerset.mp hU₂) hmem)
            have h1 : (insert a U₁).erase a = U₁ := Finset.erase_insert ha₁
            have h2 : (insert a U₂).erase a = U₂ := Finset.erase_insert ha₂
            rw [← h1, ← h2, heq]
        rw [himg]
        omega
      · rw [Finset.disjoint_left]
        intro U hU₁ hU₂
        obtain ⟨V, _, rfl⟩ := Finset.mem_image.mp hU₂
        exact ha ((Finset.mem_powerset.mp hU₁) (Finset.mem_insert_self a V))

/-- Integer Möbius coefficient `F_S = ∑_{T ⊆ S} (-1)^{|S| - |T|} F(1_T)` of `F : {0, 1}^k → ℤ`. -/
def mobiusCoeffInt {k : ℕ} (F : (Fin k → Bool) → ℤ) (S : Finset (Fin k)) : ℤ :=
  ∑ T ∈ S.powerset, (-1 : ℤ) ^ (S.card - T.card) * F (indVec T)

private theorem interval_alternating_sum {k : ℕ} (T X : Finset (Fin k)) (hTX : T ⊆ X) :
    ∑ S ∈ X.powerset.filter (fun S => T ⊆ S), (-1 : ℤ) ^ (S.card - T.card) =
      if T = X then 1 else 0 := by
  have hbij : ∑ S ∈ X.powerset.filter (fun S => T ⊆ S), (-1 : ℤ) ^ (S.card - T.card) =
      ∑ U ∈ (X \ T).powerset, (-1 : ℤ) ^ U.card := by
    symm
    refine Finset.sum_bij (fun U _ => T ∪ U) ?_ ?_ ?_ ?_
    · intro U hU
      have hUX : U ⊆ X \ T := Finset.mem_powerset.mp hU
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.union_subset hTX (hUX.trans sdiff_subset), Finset.subset_union_left⟩
    · intro U₁ hU₁ U₂ hU₂ heq
      have hdisj₁ : Disjoint T U₁ :=
        Disjoint.mono_right (Finset.mem_powerset.mp hU₁) disjoint_sdiff_self_right
      have hdisj₂ : Disjoint T U₂ :=
        Disjoint.mono_right (Finset.mem_powerset.mp hU₂) disjoint_sdiff_self_right
      ext i
      constructor
      · intro hi
        have hiu : i ∈ T ∪ U₂ := heq ▸ Finset.mem_union_right T hi
        rcases Finset.mem_union.mp hiu with hiT | hi2
        · exact False.elim (Finset.disjoint_left.mp hdisj₁ hiT hi)
        · exact hi2
      · intro hi
        have hiu : i ∈ T ∪ U₁ := heq.symm ▸ Finset.mem_union_right T hi
        rcases Finset.mem_union.mp hiu with hiT | hi1
        · exact False.elim (Finset.disjoint_left.mp hdisj₂ hiT hi)
        · exact hi1
    · intro S hS
      rw [Finset.mem_filter, Finset.mem_powerset] at hS
      refine ⟨S \ T, Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hS.1 ( Subset.refl T)), ?_⟩
      exact Finset.union_sdiff_of_subset hS.2
    · intro U hU
      have hdisj : Disjoint T U :=
        Disjoint.mono_right (Finset.mem_powerset.mp hU) disjoint_sdiff_self_right
      rw [Finset.card_union_of_disjoint hdisj, Nat.add_sub_cancel_left]
  rw [hbij, alternating_powerset_sum]
  have hiff : X \ T = ∅ ↔ T = X := by
    rw [sdiff_eq_empty_iff_subset]
    exact ⟨fun h => Subset.antisymm hTX h, fun h => h ▸ Subset.refl X⟩
  by_cases h : T = X
  · simp [h]
  · have hne : X \ T ≠ ∅ := fun he => h (hiff.mp he)
    simp [h, hne]

/-- **Exact Integer Multilinear Representation (`mobius_multilinear_eval`):**
Every integer-valued Boolean cube function `F : (Fin k → Bool) → ℤ` equals its unique multilinear
polynomial `∑_{S ⊆ [k]} F_S T_S(x)` at every `x ∈ {0, 1}^k`. -/
theorem mobius_multilinear_eval {k : ℕ} (F : (Fin k → Bool) → ℤ) (x : Fin k → Bool) :
    ∑ S : Finset (Fin k), mobiusCoeffInt F S * monoEval S x = F x := by
  let X := trueSet x
  have hsub : ∑ S : Finset (Fin k), mobiusCoeffInt F S * monoEval S x =
      ∑ S ∈ X.powerset, mobiusCoeffInt F S := by
    rw [← Finset.sum_subset (Finset.subset_univ X.powerset)]
    · refine Finset.sum_congr rfl fun S hS => ?_
      have hSX : S ⊆ X := Finset.mem_powerset.mp hS
      simp [monoEval, X, hSX]
    · intro S _ hnot
      have hSX : ¬(S ⊆ X) := fun h => hnot (Finset.mem_powerset.mpr h)
      simp [monoEval, X, hSX]
  rw [hsub]
  have hexp : ∑ S ∈ X.powerset, mobiusCoeffInt F S =
      ∑ S ∈ X.powerset, ∑ T ∈ X.powerset,
        if T ⊆ S then (-1 : ℤ) ^ (S.card - T.card) * F (indVec T) else 0 := by
    refine Finset.sum_congr rfl fun S hS => ?_
    have hSX : S ⊆ X := Finset.mem_powerset.mp hS
    unfold mobiusCoeffInt
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext T
    simp only [Finset.mem_powerset, Finset.mem_filter]
    exact ⟨fun hTS => ⟨hTS.trans hSX, hTS⟩, fun h => h.2⟩
  rw [hexp, Finset.sum_comm]
  have dinner : ∀ T ∈ X.powerset,
      (∑ S ∈ X.powerset, if T ⊆ S then (-1 : ℤ) ^ (S.card - T.card) * F (indVec T) else 0) =
        if T = X then F (indVec X) else 0 := by
    intro T hT
    rw [← Finset.sum_filter, ← Finset.sum_mul,
      interval_alternating_sum T X (Finset.mem_powerset.mp hT)]
    by_cases h : T = X <;> simp [h]
  rw [Finset.sum_congr rfl dinner]
  simp [X]

/-- Möbius transform of a single monomial `monoEval R` isolates `S = R`. -/
theorem mobiusCoeffInt_monoEval {k : ℕ} (R S : Finset (Fin k)) :
    mobiusCoeffInt (monoEval R) S = if R = S then 1 else 0 := by
  unfold mobiusCoeffInt
  have hrew : ∑ T ∈ S.powerset, (-1 : ℤ) ^ (S.card - T.card) * monoEval R (indVec T) =
      ∑ T ∈ S.powerset.filter (fun T => R ⊆ T), (-1 : ℤ) ^ (S.card - T.card) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun T _ => ?_
    simp [monoEval]
  rw [hrew]
  by_cases hRS : R ⊆ S
  · have hsign : ∀ T ∈ S.powerset.filter (fun T => R ⊆ T),
        (-1 : ℤ) ^ (S.card - T.card) = (-1 : ℤ) ^ (S.card - R.card) * (-1 : ℤ) ^ (T.card - R.card) := by
      intro T hT
      have hTS : T.card ≤ S.card := Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1)
      have hRT : R.card ≤ T.card := Finset.card_le_card (Finset.mem_filter.mp hT).2
      have hsplit : S.card - R.card = (S.card - T.card) + (T.card - R.card) := by omega
      have hsq : (-1 : ℤ) ^ (T.card - R.card) * (-1 : ℤ) ^ (T.card - R.card) = 1 := by
        rw [← mul_pow]; norm_num
      rw [hsplit, pow_add, mul_assoc, hsq, mul_one]
    rw [Finset.sum_congr rfl hsign, ← Finset.mul_sum, interval_alternating_sum R S hRS]
    by_cases heq : R = S
    · subst heq; simp
    · simp [heq]
  · have hemp : S.powerset.filter (fun T => R ⊆ T) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro T hT hRT
      exact hRS (hRT.trans (Finset.mem_powerset.mp hT))
    have hne : R ≠ S := fun h => hRS (h ▸ Subset.refl S)
    simp [hemp, hne]

/-- **Uniqueness of Integer Multilinear Coefficients (`multilinear_coeff_unique`):**
Any integer table `c : Finset (Fin k) → ℤ` representing `F` pointwise equals `mobiusCoeffInt F`. -/
theorem multilinear_coeff_unique {k : ℕ} {F : (Fin k → Bool) → ℤ} {c : Finset (Fin k) → ℤ}
    (hc : ∀ x : Fin k → Bool, ∑ R : Finset (Fin k), c R * monoEval R x = F x)
    (S : Finset (Fin k)) :
    c S = mobiusCoeffInt F S := by
  have hF : F = fun x => ∑ R : Finset (Fin k), c R * monoEval R x := funext fun x => (hc x).symm
  rw [hF]
  unfold mobiusCoeffInt
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ R : Finset (Fin k),
      (∑ T ∈ S.powerset, (-1 : ℤ) ^ (S.card - T.card) * (c R * monoEval R (indVec T))) =
        c R * mobiusCoeffInt (monoEval R) S := by
    intro R
    unfold mobiusCoeffInt
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => by ring
  simp_rw [hterm, mobiusCoeffInt_monoEval]
  simp

/-- **Integrality & Uniqueness of Real Multilinear Coefficients (`real_multilinear_coeff_eq_int`,
`Section 2.2`):** Any real multilinear polynomial agreeing with `F : {0, 1}^k → ℤ` on `{0, 1}^k`
has integer coefficients identically equal to `(mobiusCoeffInt F S : ℝ)`. -/
theorem real_multilinear_coeff_eq_int {k : ℕ} (F : (Fin k → Bool) → ℤ) (c : Finset (Fin k) → ℝ)
    (hc : ∀ x : Fin k → Bool,
      ∑ R : Finset (Fin k), c R * (∏ i ∈ R, (boolToInt (x i) : ℝ)) = (F x : ℝ))
    (S : Finset (Fin k)) :
    c S = (mobiusCoeffInt F S : ℝ) := by
  have hmob : (mobiusCoeffInt F S : ℝ) =
      ∑ T ∈ S.powerset, ((-1 : ℝ) ^ (S.card - T.card)) * (F (indVec T) : ℝ) := by
    unfold mobiusCoeffInt
    push_cast
    rfl
  rw [hmob]
  simp_rw [← hc]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ R : Finset (Fin k),
      (∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) *
        (c R * ∏ i ∈ R, (boolToInt (indVec T i) : ℝ))) =
        c R * (mobiusCoeffInt (monoEval R) S : ℝ) := by
    intro R
    have hmR : (mobiusCoeffInt (monoEval R) S : ℝ) =
        ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) * (monoEval R (indVec T) : ℝ) := by
      unfold mobiusCoeffInt; push_cast; rfl
    rw [hmR, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    have hprod : (∏ i ∈ R, (boolToInt (indVec T i) : ℝ)) = (monoEval R (indVec T) : ℝ) := by
      rw [monoEval_eq_prod]; push_cast; rfl
    rw [hprod]
    ring
  simp_rw [hterm, mobiusCoeffInt_monoEval]
  simp

/-- Integer Möbius coefficient `f_S` of a Boolean predicate `f : (Fin k → Bool) → Bool`. -/
def mobiusCoeff {k : ℕ} (f : (Fin k → Bool) → Bool) (S : Finset (Fin k)) : ℤ :=
  mobiusCoeffInt (fun x => boolToInt (f x)) S

/-- Exact multilinear identity `∑_{S ⊆ [k]} f_S T_S(x) = f(x)` for a Boolean predicate `f`. -/
theorem mobiusCoeff_eval {k : ℕ} (f : (Fin k → Bool) → Bool) (x : Fin k → Bool) :
    ∑ S : Finset (Fin k), mobiusCoeff f S * monoEval S x = boolToInt (f x) :=
  mobius_multilinear_eval (fun y => boolToInt (f y)) x

/-- Magnitude bound `|f_S| ≤ 2^k` on every Möbius coefficient of a Boolean predicate `f`. -/
theorem mobiusCoeff_natAbs_le {k : ℕ} (f : (Fin k → Bool) → Bool) (S : Finset (Fin k)) :
    (mobiusCoeff f S).natAbs ≤ 2 ^ k := by
  have h1 : (mobiusCoeff f S).natAbs ≤
      ∑ T ∈ S.powerset, ((-1 : ℤ) ^ (S.card - T.card) * boolToInt (f (indVec T))).natAbs := by
    unfold mobiusCoeff mobiusCoeffInt
    exact Int.natAbs_sum_le _ _
  have h2 : ∑ T ∈ S.powerset, ((-1 : ℤ) ^ (S.card - T.card) * boolToInt (f (indVec T))).natAbs ≤
      ∑ _T ∈ S.powerset, 1 := by
    refine Finset.sum_le_sum fun T _ => ?_
    rw [Int.natAbs_mul, Int.natAbs_pow]
    have hbo : (boolToInt (f (indVec T))).natAbs ≤ 1 := by
      unfold boolToInt; cases f (indVec T) <;> decide
    simpa using hbo
  have h3 : S.powerset.card ≤ 2 ^ k := by
    rw [Finset.card_powerset]
    exact Nat.pow_le_pow_right (by decide) ((Finset.card_le_univ S).trans (by simp))
  rw [Finset.sum_const, smul_eq_mul, mul_one] at h2
  exact le_trans h1 (le_trans h2 h3)

/-- Multilinear degree `deg(f)` of a Boolean predicate `f : (Fin k → Bool) → Bool` (`Section 2.2`). -/
def predicateDegree {k : ℕ} (f : (Fin k → Bool) → Bool) : ℕ :=
  ((Finset.univ : Finset (Finset (Fin k))).filter fun S => mobiusCoeff f S ≠ 0).sup Finset.card

/-- Every `k`-ary Boolean predicate has `deg(f) ≤ k`. -/
theorem predicateDegree_le {k : ℕ} (f : (Fin k → Bool) → Bool) : predicateDegree f ≤ k := by
  unfold predicateDegree
  rw [Finset.sup_le_iff]
  intro S _
  exact (Finset.card_le_univ S).trans (by simp)

/-- Every subset `S` with `|S| > deg(f)` has `f_S = 0`. -/
theorem mobiusCoeff_eq_zero_of_gt_degree {k : ℕ} (f : (Fin k → Bool) → Bool)
    (S : Finset (Fin k)) (hgt : predicateDegree f < S.card) :
    mobiusCoeff f S = 0 := by
  by_contra hne
  have hle : S.card ≤ predicateDegree f := by
    unfold predicateDegree
    exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hne⟩)
  omega

/-- Whenever `1 ≤ predicateDegree f`, there exists a subset `S ⊆ [k]` of size `deg(f)` with
`mobiusCoeff f S ≠ 0`. -/
theorem exists_max_degree_finset {k : ℕ} (f : (Fin k → Bool) → Bool)
    (hpos : 1 ≤ predicateDegree f) :
    ∃ S : Finset (Fin k), S.card = predicateDegree f ∧ mobiusCoeff f S ≠ 0 := by
  let supp := (Finset.univ : Finset (Finset (Fin k))).filter fun S => mobiusCoeff f S ≠ 0
  have hne : supp.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hz : predicateDegree f = 0 := by simp [predicateDegree, supp, hemp]
    omega
  obtain ⟨S, hS, hcard⟩ := Finset.exists_mem_eq_sup supp hne Finset.card
  exact ⟨S, hcard.symm, (Finset.mem_filter.mp hS).2⟩

/-- `deg(f) = 0` iff `f` is a constant Boolean predicate. -/
theorem predicateDegree_eq_zero_iff_const {k : ℕ} (f : (Fin k → Bool) → Bool) :
    predicateDegree f = 0 ↔ ∀ x : Fin k → Bool, f x = f (fun _ => false) := by
  constructor
  · intro hdeg x
    have heval := mobiusCoeff_eval f x
    have heval0 := mobiusCoeff_eval f (fun _ => false)
    have honly : ∀ y : Fin k → Bool,
        ∑ S : Finset (Fin k), mobiusCoeff f S * monoEval S y = mobiusCoeff f ∅ := by
      intro y
      rw [Finset.sum_eq_single ∅]
      · simp [monoEval]
      · intro S _ hSne
        have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSne)
        rw [mobiusCoeff_eq_zero_of_gt_degree f S (by omega), zero_mul]
      · intro h; exact False.elim (h (Finset.mem_univ ∅))
    rw [honly x] at heval
    rw [honly (fun _ => false)] at heval0
    have hbi : boolToInt (f x) = boolToInt (f (fun _ => false)) := heval.symm.trans heval0
    cases h1 : f x <;> cases h2 : f (fun _ => false) <;> simp [boolToInt, h1, h2] at hbi ⊢
  · intro hconst
    rw [← Nat.le_zero]
    unfold predicateDegree
    rw [Finset.sup_le_iff]
    intro S hS
    have hne := (Finset.mem_filter.mp hS).2
    by_cases hemp : S = ∅
    · simp [hemp]
    · exfalso
      apply hne
      unfold mobiusCoeff mobiusCoeffInt
      have hsame : ∀ T ∈ S.powerset, boolToInt (f (indVec T)) = boolToInt (f (fun _ => false)) :=
        fun T _ => by rw [hconst (indVec T)]
      have hfactor : ∑ T ∈ S.powerset, (-1 : ℤ) ^ (S.card - T.card) * boolToInt (f (indVec T)) =
          (∑ T ∈ S.powerset, (-1 : ℤ) ^ (S.card - T.card)) * boolToInt (f (fun _ => false)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun T hT => by rw [hsame T hT]
      rw [hfactor]
      have hzero : ∑ T ∈ S.powerset, (-1 : ℤ) ^ (S.card - T.card) = 0 := by
        have h := alternating_powerset_sum S
        rw [ite_false hemp] at h
        have hsign : ∀ T ∈ S.powerset,
            (-1 : ℤ) ^ (S.card - T.card) = (-1 : ℤ) ^ S.card * (-1 : ℤ) ^ T.card := by
          intro T hT
          have hTS : T.card ≤ S.card := Finset.card_le_card (Finset.mem_powerset.mp hT)
          have hsp : S.card = (S.card - T.card) + T.card := by omega
          have hsq : (-1 : ℤ) ^ T.card * (-1 : ℤ) ^ T.card = 1 := by
            rw [← mul_pow]; norm_num
          conv_rhs => rw [hsp]
          rw [pow_add, mul_assoc, hsq, mul_one]
        rw [Finset.sum_congr rfl hsign, ← Finset.mul_sum, h, mul_zero]
      rw [hzero, zero_mul]

/-- The `d`-bit conjunction `andPred d` has multilinear degree `d`. -/
theorem predicateDegree_andPred (d : ℕ) : predicateDegree (andPred d) = d := by
  have hrep : ∀ x : Fin d → Bool,
      ∑ R : Finset (Fin d), (if R = Finset.univ then (1 : ℤ) else 0) * monoEval R x =
        boolToInt (andPred d x) := by
    intro x
    rw [Finset.sum_eq_single Finset.univ]
    · simp only [↓reduceIte, one_mul, monoEval, boolToInt]
      have hiff : Finset.univ ⊆ trueSet x ↔ andPred d x = true := by
        rw [andPred_eq_true_iff]
        exact ⟨fun h j => mem_trueSet.mp (h (Finset.mem_univ j)),
          fun h j _ => mem_trueSet.mpr (h j)⟩
      by_cases ha : andPred d x = true
      · simp [ha, hiff.mpr ha]
      · have hnot : ¬(Finset.univ ⊆ trueSet x) := fun h => ha (hiff.mp h)
        cases hb : andPred d x
        · simp [hnot]
        · exact False.elim (ha hb)
    · intro R _ hne; simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hcoeff : ∀ S : Finset (Fin d),
      mobiusCoeff (andPred d) S = if S = Finset.univ then 1 else 0 := by
    intro S
    symm
    exact multilinear_coeff_unique hrep S
  apply le_antisymm (predicateDegree_le (andPred d))
  have hmem : (Finset.univ : Finset (Fin d)) ∈
      (Finset.univ : Finset (Finset (Fin d))).filter (fun S => mobiusCoeff (andPred d) S ≠ 0) := by
    simp [hcoeff]
  have hle := Finset.le_sup (f := Finset.card) hmem
  simpa [predicateDegree] using hle

/-! ## Section 3: Deterministic 1-Pass `O_k(n^{deg(f)} log m)` Streaming Upper Bound -/

/-- Multiply a single monomial term `(c, T)` by literal `L : CSPLiteral n` inside `{0, 1}^n`. -/
private def mulLitTerm {n : ℕ} (L : CSPLiteral n) (p : ℤ × Finset (Fin n)) :
    List (ℤ × Finset (Fin n)) :=
  match L with
  | .const false => []
  | .const true => [(p.1, p.2)]
  | .var i => [(p.1, insert i p.2)]
  | .negVar i => [(p.1, p.2), (-p.1, insert i p.2)]

/-- Expand a product of literals `ls : List (CSPLiteral n)` into multilinear monomial terms. -/
private def expandLitList {n : ℕ} : List (CSPLiteral n) → List (ℤ × Finset (Fin n))
  | [] => [(1, ∅)]
  | L :: ls => (expandLitList ls).flatMap (mulLitTerm L)

private theorem mulLitTerm_eval {n : ℕ} (L : CSPLiteral n) (p : ℤ × Finset (Fin n))
    (x : Fin n → Bool) :
    ((mulLitTerm L p).map fun q => q.1 * monoEval q.2 x).sum =
      boolToInt (L.eval x) * (p.1 * monoEval p.2 x) := by
  have hins : ∀ i : Fin n,
      monoEval (insert i p.2) x = boolToInt (x i) * monoEval p.2 x := by
    intro i
    rw [monoEval_eq_prod, monoEval_eq_prod]
    by_cases hi : i ∈ p.2
    · rw [Finset.insert_eq_of_mem hi]
      cases hxi : x i
      · have hz : ∏ j ∈ p.2, boolToInt (x j) = 0 :=
          Finset.prod_eq_zero hi (by simp [boolToInt, hxi])
        rw [hz]
        simp [boolToInt, hxi]
      · simp [boolToInt, hxi]
    · rw [Finset.prod_insert hi]
  cases L with
  | const b =>
      cases b <;> simp [mulLitTerm, CSPLiteral.eval, boolToInt]
  | var i =>
      simp only [mulLitTerm, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        CSPLiteral.eval, hins i]
      ring
  | negVar i =>
      simp only [mulLitTerm, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        CSPLiteral.eval, hins i]
      cases hxi : x i <;> simp [boolToInt]

private theorem expandLitList_eval {n : ℕ} (ls : List (CSPLiteral n)) (x : Fin n → Bool) :
    ((expandLitList ls).map fun q => q.1 * monoEval q.2 x).sum =
      (ls.map fun L => boolToInt (L.eval x)).prod := by
  induction ls with
  | nil => simp [expandLitList, monoEval]
  | cons L ls ih =>
      simp only [expandLitList, List.map_cons, List.prod_cons, ← ih]
      have hflat : ∀ l : List (ℤ × Finset (Fin n)),
          ((l.flatMap (mulLitTerm L)).map fun q => q.1 * monoEval q.2 x).sum =
            boolToInt (L.eval x) * (l.map fun p => p.1 * monoEval p.2 x).sum := by
        intro l
        induction l with
        | nil => simp
        | cons p l ihl =>
            simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
              List.sum_cons, ihl, mulLitTerm_eval]
            ring
      exact hflat (expandLitList ls)

private theorem expandLitList_spec {n : ℕ} (ls : List (CSPLiteral n)) :
    (expandLitList ls).length ≤ 2 ^ ls.length ∧
    ∀ q ∈ expandLitList ls, q.2.card ≤ ls.length ∧ q.1.natAbs ≤ 1 := by
  induction ls with
  | nil =>
      simp [expandLitList]
  | cons L ls ih =>
      rcases ih with ⟨hlen, hmem⟩
      constructor
      · have hflen : ∀ l : List (ℤ × Finset (Fin n)),
            (l.flatMap (mulLitTerm L)).length ≤ 2 * l.length := by
          intro l
          induction l with
          | nil => simp
          | cons p l ihl =>
              simp only [List.flatMap_cons, List.length_append, List.length_cons]
              have hm : (mulLitTerm L p).length ≤ 2 := by
                cases L with
                | const b => cases b <;> simp [mulLitTerm]
                | var _ => simp [mulLitTerm]
                | negVar _ => simp [mulLitTerm]
              omega
        calc (expandLitList (L :: ls)).length
            ≤ 2 * (expandLitList ls).length := hflen _
          _ ≤ 2 * 2 ^ ls.length := Nat.mul_le_mul_left 2 hlen
          _ = 2 ^ (L :: ls).length := by simp [Nat.pow_succ, Nat.mul_comm]
      · intro q hq
        simp only [expandLitList, List.mem_flatMap] at hq
        obtain ⟨p, hp, hqp⟩ := hq
        obtain ⟨hpcard, hpabs⟩ := hmem p hp
        cases L with
        | const b =>
            cases b <;> simp [mulLitTerm] at hqp
            subst hqp
            exact ⟨le_trans hpcard (Nat.le_succ _), hpabs⟩
        | var i =>
            simp [mulLitTerm] at hqp
            subst hqp
            exact ⟨le_trans (Finset.card_insert_le i p.2) (Nat.succ_le_succ hpcard), hpabs⟩
        | negVar i =>
            simp [mulLitTerm] at hqp
            rcases hqp with rfl | rfl
            · exact ⟨le_trans hpcard (Nat.le_succ _), hpabs⟩
            · exact ⟨le_trans (Finset.card_insert_le i p.2) (Nat.succ_le_succ hpcard),
                by simpa using hpabs⟩

/-- Subtype of multilinear monomials over `n` variables of degree at most `d`. -/
abbrev DegMonom (n d : ℕ) := {T : Finset (Fin n) // T.card ≤ d}

/-- Number of multilinear monomials of degree `≤ d` over `n` variables (`∑_{j=0}^d C(n, j)`). -/
def numDegMonoms (n d : ℕ) : ℕ :=
  Fintype.card (DegMonom n d)

private theorem pow_succ_ge_add_prev (a d : ℕ) :
    a ^ (d + 1) + a ^ d ≤ (a + 1) ^ (d + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
      calc a ^ (d + 2) + a ^ (d + 1)
          = a * (a ^ (d + 1) + a ^ d) := by ring
        _ ≤ (a + 1) * (a ^ (d + 1) + a ^ d) := Nat.mul_le_mul_right _ (Nat.le_succ a)
        _ ≤ (a + 1) * (a + 1) ^ (d + 1) := Nat.mul_le_mul_left _ ih
        _ = (a + 1) ^ (d + 2) := by ring

/-- The number of multilinear monomials of degree `≤ d` over `n` variables satisfies
`numDegMonoms n d ≤ (n + 1) ^ d` for all `n, d : ℕ`. -/
theorem numDegMonoms_le_pow (n d : ℕ) : numDegMonoms n d ≤ (n + 1) ^ d := by
  induction n generalizing d with
  | zero =>
      have hcard : numDegMonoms 0 d ≤ Fintype.card (Finset (Fin 0)) :=
        Fintype.card_subtype_le _
      have h1 : Fintype.card (Finset (Fin 0)) = 1 := by simp
      have hpow : 1 ≤ (0 + 1) ^ d := by simp
      omega
  | succ n ih =>
      cases d with
      | zero =>
          have hcard : numDegMonoms (n + 1) 0 ≤ 1 := by
            rw [numDegMonoms, Fintype.card_le_one_iff]
            rintro ⟨T₁, h₁⟩ ⟨T₂, h₂⟩
            apply Subtype.ext
            dsimp only
            rw [Nat.le_zero, Finset.card_eq_zero] at h₁ h₂
            rw [h₁, h₂]
          simpa using hcard
      | succ d =>
          let last : Fin (n + 1) := Fin.last n
          let split : DegMonom (n + 1) (d + 1) → DegMonom n (d + 1) ⊕ DegMonom n d := fun T =>
            if hlast : last ∈ T.1 then
              .inr ⟨(T.1.erase last).preimage Fin.castSucc
                (fun _ _ _ _ h => Fin.castSucc_inj.mp h), by
                have hsub : ((T.1.erase last).preimage Fin.castSucc
                    (fun _ _ _ _ h => Fin.castSucc_inj.mp h)).image Fin.castSucc ⊆
                    T.1.erase last := by
                  intro x hx
                  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
                  exact Finset.mem_preimage.mp hy
                have hci : (((T.1.erase last).preimage Fin.castSucc
                    (fun _ _ _ _ h => Fin.castSucc_inj.mp h)).image Fin.castSucc).card =
                    ((T.1.erase last).preimage Fin.castSucc
                      (fun _ _ _ _ h => Fin.castSucc_inj.mp h)).card :=
                  Finset.card_image_of_injective _ fun _ _ h => Fin.castSucc_inj.mp h
                have hle1 : ((T.1.erase last).preimage Fin.castSucc
                    (fun _ _ _ _ h => Fin.castSucc_inj.mp h)).card ≤ (T.1.erase last).card := by
                  rw [← hci]; exact Finset.card_le_card hsub
                have her := Finset.card_erase_of_mem hlast
                have hT := T.2
                omega⟩
            else
              .inl ⟨T.1.preimage Fin.castSucc (fun _ _ _ _ h => Fin.castSucc_inj.mp h), by
                have hsub : (T.1.preimage Fin.castSucc
                    (fun _ _ _ _ h => Fin.castSucc_inj.mp h)).image Fin.castSucc ⊆ T.1 := by
                  intro x hx
                  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
                  exact Finset.mem_preimage.mp hy
                have hci : ((T.1.preimage Fin.castSucc
                    (fun _ _ _ _ h => Fin.castSucc_inj.mp h)).image Fin.castSucc).card =
                    (T.1.preimage Fin.castSucc
                      (fun _ _ _ _ h => Fin.castSucc_inj.mp h)).card :=
                  Finset.card_image_of_injective _ fun _ _ h => Fin.castSucc_inj.mp h
                have hle1 : (T.1.preimage Fin.castSucc
                    (fun _ _ _ _ h => Fin.castSucc_inj.mp h)).card ≤ T.1.card := by
                  rw [← hci]; exact Finset.card_le_card hsub
                exact le_trans hle1 T.2⟩
          have hinj : Function.Injective split := by
            rintro ⟨T₁, h₁⟩ ⟨T₂, h₂⟩ heq
            apply Subtype.ext
            dsimp only
            ext x
            by_cases hl₁ : last ∈ T₁ <;> by_cases hl₂ : last ∈ T₂
            · simp only [split, hl₁, hl₂, ↓reduceDIte, Sum.inr.injEq, Subtype.mk.injEq] at heq
              refine Fin.lastCases ?_ ?_ x
              · simp [last, hl₁, hl₂]
              · intro i
                have hm := Finset.ext_iff.mp heq i
                exact ⟨fun hx => (Finset.mem_erase.mp (Finset.mem_preimage.mp (hm.mp
                    (Finset.mem_preimage.mpr (Finset.mem_erase.mpr
                      ⟨Fin.castSucc_ne_last i, hx⟩))))).2,
                  fun hx => (Finset.mem_erase.mp (Finset.mem_preimage.mp (hm.mpr
                    (Finset.mem_preimage.mpr (Finset.mem_erase.mpr
                      ⟨Fin.castSucc_ne_last i, hx⟩))))).2⟩
            · simp [split, hl₁, hl₂] at heq
            · simp [split, hl₁, hl₂] at heq
            · simp only [split, hl₁, hl₂, ↓reduceDIte, Sum.inl.injEq, Subtype.mk.injEq] at heq
              refine Fin.lastCases ?_ ?_ x
              · simp [last, hl₁, hl₂]
              · intro i
                have hm := Finset.ext_iff.mp heq i
                exact ⟨fun hx => Finset.mem_preimage.mp (hm.mp (Finset.mem_preimage.mpr hx)),
                  fun hx => Finset.mem_preimage.mp (hm.mpr (Finset.mem_preimage.mpr hx))⟩
          have hle_sum : numDegMonoms (n + 1) (d + 1) ≤
              numDegMonoms n (d + 1) + numDegMonoms n d := by
            have hc := Fintype.card_le_of_injective split hinj
            simpa [numDegMonoms, Fintype.card_sum] using hc
          calc numDegMonoms (n + 1) (d + 1)
              ≤ numDegMonoms n (d + 1) + numDegMonoms n d := hle_sum
            _ ≤ (n + 1) ^ (d + 1) + (n + 1) ^ d := Nat.add_le_add (ih (d + 1)) (ih d)
            _ ≤ (n + 2) ^ (d + 1) := pow_succ_ge_add_prev (n + 1) d

/-- Coefficient of monomial `T` (`|T| ≤ deg(f)`) in the multilinear polynomial of clause `C`. -/
def clauseCoeff {n k : ℕ} (f : (Fin k → Bool) → Bool) (C : CSPClause n k)
    (T : DegMonom n (predicateDegree f)) : ℤ :=
  ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun S => mobiusCoeff f S ≠ 0),
    mobiusCoeff f S *
      (((expandLitList (((List.finRange k).filter (· ∈ S)).map C)).filter
        fun q => q.2 = T.1).map Prod.fst).sum

/-- Evaluating `∑_{|T| ≤ deg(f)} clauseCoeff f C T * T(x)` recovers `C.satVal f x` identically. -/
theorem clauseCoeff_eval {n k : ℕ} (f : (Fin k → Bool) → Bool) (C : CSPClause n k)
    (x : Fin n → Bool) :
    ∑ T : DegMonom n (predicateDegree f), clauseCoeff f C T * monoEval T.1 x =
      (C.satVal f x : ℤ) := by
  unfold clauseCoeff
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  let supp := (Finset.univ : Finset (Finset (Fin k))).filter fun S => mobiusCoeff f S ≠ 0
  have hS_term : ∀ S ∈ supp,
      (∑ T : DegMonom n (predicateDegree f),
        mobiusCoeff f S *
          ((((expandLitList (((List.finRange k).filter (· ∈ S)).map C)).filter
            fun q => q.2 = T.1).map Prod.fst).sum) * monoEval T.1 x) =
        mobiusCoeff f S * monoEval S (fun j => (C j).eval x) := by
    intro S hS
    have hScard : S.card ≤ predicateDegree f := by
      unfold predicateDegree
      exact Finset.le_sup hS
    let ls := ((List.finRange k).filter (· ∈ S)).map C
    have hlslen : ls.length = S.card := by
      rw [List.length_map]
      have hfeq : ((List.finRange k).filter (· ∈ S)).toFinset = S := by
        ext j; simp [List.mem_finRange]
      conv_rhs => rw [← hfeq]
      exact (List.toFinset_card_of_nodup ((List.nodup_finRange k).filter _)).symm
    have hspec := (expandLitList_spec ls).2
    have hpart : ∀ l : List (ℤ × Finset (Fin n)),
        (∀ q ∈ l, q.2.card ≤ predicateDegree f) →
        (∑ T : DegMonom n (predicateDegree f),
          (((l.filter fun q => q.2 = T.1).map Prod.fst).sum) * monoEval T.1 x) =
          (l.map fun q => q.1 * monoEval q.2 x).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons q l ihl =>
          have hq : q.2.card ≤ predicateDegree f := hl q (List.mem_cons_self ..)
          have hrest : ∀ r ∈ l, r.2.card ≤ predicateDegree f :=
            fun r hr => hl r (List.mem_cons_of_mem q hr)
          have hsplit : ∀ T : DegMonom n (predicateDegree f),
              ((((q :: l).filter fun r => r.2 = T.1).map Prod.fst).sum) * monoEval T.1 x =
                (if q.2 = T.1 then q.1 * monoEval T.1 x else 0) +
                (((l.filter fun r => r.2 = T.1).map Prod.fst).sum) * monoEval T.1 x := by
            intro T
            by_cases hqT : q.2 = T.1
            · simp [List.filter_cons, hqT, add_mul]
            · simp [List.filter_cons, hqT]
          simp_rw [hsplit]
          rw [Finset.sum_add_distrib, ihl hrest]
          have hsingle : (∑ T : DegMonom n (predicateDegree f),
              if q.2 = T.1 then q.1 * monoEval T.1 x else 0) = q.1 * monoEval q.2 x := by
            rw [Finset.sum_eq_single ⟨q.2, hq⟩]
            · simp
            · intro T _ hne
              have hv : q.2 ≠ T.1 := fun he => hne (Subtype.ext he.symm)
              simp [hv]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          rw [hsingle, List.map_cons, List.sum_cons]
    have hfactor : (∑ T : DegMonom n (predicateDegree f),
        mobiusCoeff f S *
          ((((expandLitList ls).filter fun q => q.2 = T.1).map Prod.fst).sum) *
            monoEval T.1 x) =
        mobiusCoeff f S *
          (∑ T : DegMonom n (predicateDegree f),
            (((expandLitList ls).filter fun q => q.2 = T.1).map Prod.fst).sum *
              monoEval T.1 x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => by ring
    rw [hfactor, hpart (expandLitList ls) (fun q hq => by
      have := (hspec q hq).1; omega)]
    rw [expandLitList_eval]
    congr 1
    rw [monoEval_eq_prod]
    simp only [ls, List.map_map]
    have hnodup : ((List.finRange k).filter (· ∈ S)).Nodup :=
      (List.nodup_finRange k).filter _
    have hfeq : ((List.finRange k).filter (· ∈ S)).toFinset = S := by
      ext j; simp [List.mem_finRange]
    conv_rhs => rw [← hfeq]
    rw [List.prod_toFinset _ hnodup]
    simp [Function.comp_def]
  rw [Finset.sum_congr rfl hS_term]
  have hfull : ∑ S ∈ supp, mobiusCoeff f S * monoEval S (fun j => (C j).eval x) =
      ∑ S : Finset (Fin k), mobiusCoeff f S * monoEval S (fun j => (C j).eval x) := by
    apply Finset.sum_subset (Finset.subset_univ supp)
    intro S _ hnot
    have hz : mobiusCoeff f S = 0 := by
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hne⟩)
    simp [hz]
  rw [hfull, mobiusCoeff_eval]
  unfold CSPClause.satVal CSPClause.evalPred boolToInt
  cases f (fun j => (C j).eval x) <;> simp

/-- Magnitude bound `|clauseCoeff f C T| ≤ 8 ^ k` for every clause `C` and monomial `T`. -/
theorem clauseCoeff_natAbs_le {n k : ℕ} (f : (Fin k → Bool) → Bool) (C : CSPClause n k)
    (T : DegMonom n (predicateDegree f)) :
    (clauseCoeff f C T).natAbs ≤ 8 ^ k := by
  let supp := (Finset.univ : Finset (Finset (Fin k))).filter fun S => mobiusCoeff f S ≠ 0
  have h1 : (clauseCoeff f C T).natAbs ≤
      ∑ S ∈ supp, (mobiusCoeff f S *
        (((expandLitList (((List.finRange k).filter (· ∈ S)).map C)).filter
          fun q => q.2 = T.1).map Prod.fst).sum).natAbs :=
    Int.natAbs_sum_le _ _
  have h2 : ∑ S ∈ supp, (mobiusCoeff f S *
      (((expandLitList (((List.finRange k).filter (· ∈ S)).map C)).filter
        fun q => q.2 = T.1).map Prod.fst).sum).natAbs ≤
      ∑ _S : Finset (Fin k), 4 ^ k := by
    calc ∑ S ∈ supp, (mobiusCoeff f S *
        (((expandLitList (((List.finRange k).filter (· ∈ S)).map C)).filter
          fun q => q.2 = T.1).map Prod.fst).sum).natAbs
        ≤ ∑ S : Finset (Fin k), (mobiusCoeff f S *
            (((expandLitList (((List.finRange k).filter (· ∈ S)).map C)).filter
              fun q => q.2 = T.1).map Prod.fst).sum).natAbs :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ ≤ ∑ _S : Finset (Fin k), 4 ^ k := by
          refine Finset.sum_le_sum fun S _ => ?_
          rw [Int.natAbs_mul]
          have hm := mobiusCoeff_natAbs_le f S
          let ls := ((List.finRange k).filter (· ∈ S)).map C
          have hlslen : ls.length ≤ k := by
            rw [List.length_map]
            exact le_trans (List.length_filter_le _ _) (by simp)
          obtain ⟨hexplen, hexpabs⟩ := expandLitList_spec ls
          have hsum_le : ∀ l : List (ℤ × Finset (Fin n)),
              (∀ q ∈ l, q.1.natAbs ≤ 1) →
              (((l.filter fun q => q.2 = T.1).map Prod.fst).sum).natAbs ≤ l.length := by
            intro l hl
            induction l with
            | nil => simp
            | cons q l ihl =>
                have hq := hl q (List.mem_cons_self ..)
                have hr := ihl (fun r hr => hl r (List.mem_cons_of_mem q hr))
                by_cases hqT : q.2 = T.1
                · simp [List.filter_cons, hqT]
                  exact le_trans (Int.natAbs_add_le _ _) (by omega)
                · simp [List.filter_cons, hqT]
                  omega
          have hs : ((((expandLitList ls).filter fun q => q.2 = T.1).map Prod.fst).sum).natAbs ≤
              2 ^ k :=
            le_trans (hsum_le _ fun q hq => (hexpabs q hq).2)
              (le_trans hexplen (Nat.pow_le_pow_right (by decide) hlslen))
          calc (mobiusCoeff f S).natAbs *
              ((((expandLitList ls).filter fun q => q.2 = T.1).map Prod.fst).sum).natAbs
              ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul hm hs
            _ = 4 ^ k := by
                have h4 : (4 : ℕ) = 2 * 2 := rfl
                rw [h4, Nat.mul_pow]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
    smul_eq_mul] at h2
  have h8 : 2 ^ k * 4 ^ k = 8 ^ k := by
    have : (8 : ℕ) = 2 * 4 := rfl
    rw [this, Nat.mul_pow]
  rw [h8] at h2
  exact le_trans h1 h2

/-- Workspace bit count of the 1-pass multilinear-counter CSP streaming algorithm. -/
def onePassCSPSpace {k : ℕ} (f : (Fin k → Bool) → Bool) (n mBound : ℕ) : ℕ :=
  numDegMonoms n (predicateDegree f) * Nat.clog 2 (2 * mBound * 8 ^ k + 1)

/-- Quantitative `O_k(n^{deg(f)} log m)` workspace upper bound for `onePassCSPSpace`. -/
theorem onePassCSPSpace_le {k : ℕ} (f : (Fin k → Bool) → Bool) (n mBound : ℕ) :
    onePassCSPSpace f n mBound ≤
      (n + 1) ^ predicateDegree f * (3 * k + Nat.clog 2 (2 * mBound + 1)) := by
  unfold onePassCSPSpace
  apply Nat.mul_le_mul (numDegMonoms_le_pow n (predicateDegree f))
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  have h1 : 2 * mBound + 1 ≤ 2 ^ Nat.clog 2 (2 * mBound + 1) :=
    Nat.le_pow_clog (by decide : 1 < 2) (2 * mBound + 1)
  have h8 : 8 ^ k = 2 ^ (3 * k) := by
    rw [pow_mul]; rfl
  calc 2 * mBound * 8 ^ k + 1
      ≤ 2 * mBound * 8 ^ k + 8 ^ k :=
        Nat.add_le_add_left (Nat.one_le_pow k 8 (by decide)) _
    _ = 8 ^ k * (2 * mBound + 1) := by ring
    _ = 2 ^ (3 * k) * (2 * mBound + 1) := by rw [h8]
    _ ≤ 2 ^ (3 * k) * 2 ^ Nat.clog 2 (2 * mBound + 1) := Nat.mul_le_mul_left _ h1
    _ = 2 ^ (3 * k + Nat.clog 2 (2 * mBound + 1)) := by rw [← Nat.pow_add]

private abbrev CounterTable {k : ℕ} (f : (Fin k → Bool) → Bool) (n mBound : ℕ) :=
  DegMonom n (predicateDegree f) → Fin (2 * mBound * 8 ^ k + 1)

private theorem counterTable_card_le {k : ℕ} (f : (Fin k → Bool) → Bool) (n mBound : ℕ) :
    Fintype.card (CounterTable f n mBound) ≤ 2 ^ onePassCSPSpace f n mBound := by
  unfold CounterTable
  rw [Fintype.card_fun, Fintype.card_fin, onePassCSPSpace,
    Nat.mul_comm (numDegMonoms n (predicateDegree f)) _, pow_mul, ← numDegMonoms]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) _) _

private def zeroCounterTable {k : ℕ} (f : (Fin k → Bool) → Bool) (n mBound : ℕ) :
    CounterTable f n mBound :=
  fun _ => ⟨mBound * 8 ^ k, by
    have : 2 * mBound * 8 ^ k = 2 * (mBound * 8 ^ k) := Nat.mul_assoc 2 mBound (8 ^ k)
    omega⟩

private noncomputable def encCounterTable {k : ℕ} (f : (Fin k → Bool) → Bool) (n mBound : ℕ)
    (tbl : CounterTable f n mBound) : Fin (2 ^ onePassCSPSpace f n mBound) :=
  let e := Fintype.equivFin (CounterTable f n mBound)
  ⟨(e tbl).1, lt_of_lt_of_le (e tbl).2 (counterTable_card_le f n mBound)⟩

private noncomputable def decCounterTable {k : ℕ} (f : (Fin k → Bool) → Bool) (n mBound : ℕ)
    (q : Fin (2 ^ onePassCSPSpace f n mBound)) : CounterTable f n mBound :=
  if h : q.1 < Fintype.card (CounterTable f n mBound) then
    (Fintype.equivFin (CounterTable f n mBound)).symm ⟨q.1, h⟩
  else zeroCounterTable f n mBound

private theorem decCounterTable_enc {k : ℕ} (f : (Fin k → Bool) → Bool) (n mBound : ℕ)
    (tbl : CounterTable f n mBound) :
    decCounterTable f n mBound (encCounterTable f n mBound tbl) = tbl := by
  unfold decCounterTable encCounterTable
  dsimp only
  simp only [(Fintype.equivFin (CounterTable f n mBound) tbl).2, ↓reduceDIte]
  exact (Fintype.equivFin (CounterTable f n mBound)).symm_apply_apply tbl

/-- Deterministic 1-pass `MultiPassStreamAlgo` (`Section 1.1`) maintaining exact degree-`≤ deg(f)`
multilinear counters in `onePassCSPSpace f n mBound` bits and outputting `MaxCSPVal f Ψ`. -/
noncomputable def onePassCSPDegreeAlgo {k : ℕ} (f : (Fin k → Bool) → Bool) (n mBound : ℕ) :
    MultiPassStreamAlgo (CSPClause n k) ℕ (onePassCSPSpace f n mBound) :=
  let B : ℕ := mBound * 8 ^ k
  { init := encCounterTable f n mBound (zeroCounterTable f n mBound)
    step := fun q C =>
      let tbl := decCounterTable f n mBound q
      encCounterTable f n mBound fun T =>
        let cur : ℤ := (tbl T).1 - (B : ℤ) + clauseCoeff f C T
        let clamped : ℕ := Int.toNat (min (max cur (-(B : ℤ))) (B : ℤ) + (B : ℤ))
        ⟨min clamped (2 * B), by
          have h1 : min clamped (2 * B) ≤ 2 * B := Nat.min_le_right _ _
          have h2 : 2 * mBound * 8 ^ k = 2 * B := Nat.mul_assoc 2 mBound (8 ^ k)
          omega⟩
    decode := fun q =>
      let tbl := decCounterTable f n mBound q
      (Finset.univ : Finset (Fin n → Bool)).sup fun x =>
        Int.toNat (∑ T : DegMonom n (predicateDegree f),
          ((tbl T).1 - (B : ℤ)) * monoEval T.1 x) }

/-- **Exact 1-Pass `O_k(n^{deg(f)} log m)` Streaming Upper Bound (`onePassCSPDegreeAlgo_correct`,
`Section 1.1`):** For any Boolean predicate `f : {0, 1}^k → {0, 1}` and any clause stream `Ψ` of
length `≤ mBound`, `onePassCSPDegreeAlgo f n mBound` outputs `MaxCSPVal f Ψ` in 1 pass. -/
theorem onePassCSPDegreeAlgo_correct {k : ℕ} (f : (Fin k → Bool) → Bool) (n mBound : ℕ)
    (Ψ : List (CSPClause n k)) (hΨ : Ψ.length ≤ mBound) :
    (onePassCSPDegreeAlgo f n mBound).evalPasses 1 Ψ = MaxCSPVal f Ψ := by
  let B : ℕ := mBound * 8 ^ k
  have hinv : ∀ (σ : List (CSPClause n k)) (acc : DegMonom n (predicateDegree f) → ℤ)
      (tbl : CounterTable f n mBound),
      (∀ T, ((tbl T).1 : ℤ) - (B : ℤ) = acc T) →
      (∀ T, (acc T).natAbs + σ.length * 8 ^ k ≤ B) →
      ∃ tbl' : CounterTable f n mBound,
        (onePassCSPDegreeAlgo f n mBound).runPass (encCounterTable f n mBound tbl) σ =
          encCounterTable f n mBound tbl' ∧
        ∀ T, ((tbl' T).1 : ℤ) - (B : ℤ) =
          acc T + (σ.map fun C => clauseCoeff f C T).sum := by
    intro σ
    induction σ with
    | nil =>
        intro acc tbl htbl _
        refine ⟨tbl, rfl, fun T => by simp [htbl T]⟩
    | cons C σ ih =>
        intro acc tbl htbl hbd
        let tbl1 : CounterTable f n mBound := fun T =>
          let cur : ℤ := (tbl T).1 - (B : ℤ) + clauseCoeff f C T
          let clamped : ℕ := Int.toNat (min (max cur (-(B : ℤ))) (B : ℤ) + (B : ℤ))
          ⟨min clamped (2 * B), by
            have h1 : min clamped (2 * B) ≤ 2 * B := Nat.min_le_right _ _
            have h2 : 2 * mBound * 8 ^ k = 2 * B := Nat.mul_assoc 2 mBound (8 ^ k)
            omega⟩
        have hstep : (onePassCSPDegreeAlgo f n mBound).step
            (encCounterTable f n mBound tbl) C = encCounterTable f n mBound tbl1 := by
          unfold onePassCSPDegreeAlgo
          dsimp only
          congr 1
          funext T
          apply Fin.ext
          simp only [decCounterTable_enc]
          rfl
        let acc1 : DegMonom n (predicateDegree f) → ℤ := fun T => acc T + clauseCoeff f C T
        have hbd1 : ∀ T, (acc1 T).natAbs + σ.length * 8 ^ k ≤ B := by
          intro T
          dsimp only [acc1]
          have htri := Int.natAbs_add_le (acc T) (clauseCoeff f C T)
          have hc := clauseCoeff_natAbs_le f C T
          have hbT := hbd T
          simp only [List.length_cons] at hbT
          have : (acc T).natAbs + (σ.length + 1) * 8 ^ k =
              (acc T).natAbs + 8 ^ k + σ.length * 8 ^ k := by ring
          omega
        have htbl1 : ∀ T, ((tbl1 T).1 : ℤ) - (B : ℤ) = acc1 T := by
          intro T
          have habs : (acc1 T).natAbs ≤ B := le_trans (Nat.le_add_right _ _) (hbd1 T)
          have hlo : -(B : ℤ) ≤ acc1 T := by
            have h1 := Int.le_natAbs (a := -acc1 T)
            rw [Int.natAbs_neg] at h1
            omega
          have hhi : acc1 T ≤ (B : ℤ) := by
            have := Int.le_natAbs (a := acc1 T); omega
          dsimp [tbl1, acc1]
          rw [htbl T, max_eq_left hlo, min_eq_left hhi]
          have hnn : 0 ≤ acc1 T + (B : ℤ) := by dsimp [acc1] at hlo; omega
          have h2B : Int.toNat (acc1 T + (B : ℤ)) ≤ 2 * B := by
            dsimp [acc1] at hhi ⊢; omega
          rw [Nat.min_eq_left h2B, Int.toNat_of_nonneg hnn]
          dsimp [acc1]; ring
        obtain ⟨tbl', hrun, hfin⟩ := ih acc1 tbl1 htbl1 hbd1
        refine ⟨tbl', ?_, fun T => ?_⟩
        · simp only [MultiPassStreamAlgo.runPass, List.foldl_cons]
          rw [hstep]
          exact hrun
        · rw [hfin T]
          simp only [acc1, List.map_cons, List.sum_cons]
          ring
  obtain ⟨tbl', hrun, hfin⟩ := hinv Ψ (fun _ => 0) (zeroCounterTable f n mBound)
    (fun _ => by dsimp [zeroCounterTable, B]; omega)
    (fun _ => by simp only [Int.natAbs_zero, zero_add]; exact Nat.mul_le_mul_right _ hΨ)
  simp only [MultiPassStreamAlgo.evalPasses, MultiPassStreamAlgo.runPassesFrom]
  change (onePassCSPDegreeAlgo f n mBound).decode
      ((onePassCSPDegreeAlgo f n mBound).runPass
        (encCounterTable f n mBound (zeroCounterTable f n mBound)) Ψ) = MaxCSPVal f Ψ
  rw [hrun]
  dsimp [onePassCSPDegreeAlgo]
  rw [decCounterTable_enc]
  unfold MaxCSPVal
  congr 1
  funext x
  have hsum_eq : ∑ T : DegMonom n (predicateDegree f), ((tbl' T).1 - (B : ℤ)) * monoEval T.1 x =
      (cspAssignVal f Ψ x : ℤ) := by
    simp_rw [hfin, zero_add]
    have hlist : ∀ σ : List (CSPClause n k),
        ∑ T : DegMonom n (predicateDegree f),
          (σ.map fun C => clauseCoeff f C T).sum * monoEval T.1 x =
          (cspAssignVal f σ x : ℤ) := by
      intro σ
      induction σ with
      | nil => simp
      | cons C σ ihs =>
          simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ihs,
            clauseCoeff_eval, cspAssignVal_cons, Nat.cast_add]
    exact hlist Ψ
  have hBcast : ((mBound : ℤ) * 8 ^ k) = (B : ℤ) := by
    exact_mod_cast (rfl : mBound * 8 ^ k = B)
  simp_rw [hBcast]
  rw [hsum_eq, Int.toNat_natCast]

/-! ## Section 4: Repaired `Theorem 4` (Lexicographic Nonnegative Reduction `AND_d → f`) -/

/-- Set of proper nonempty subsets `∅ ⊂ S ⊂ [d]` carrying a nonzero Möbius coefficient in `H`. -/
private def badSets {d : ℕ} (H : (Fin d → Bool) → ℤ) : Finset (Finset (Fin d)) :=
  (Finset.univ : Finset (Finset (Fin d))).filter fun S =>
    S.Nonempty ∧ S ≠ Finset.univ ∧ mobiusCoeffInt H S ≠ 0

/-- Single-integer termination potential `∑_{S ∈ badSets H} (2^d + 1)^{|S|}` for Theorem 4. -/
private def elimPotential {d : ℕ} (H : (Fin d → Bool) → ℤ) : ℕ :=
  ∑ S ∈ badSets H, (2 ^ d + 1) ^ S.card

private theorem subst_proj_mobius {d : ℕ} (H : (Fin d → Bool) → ℤ)
    (SStar : Finset (Fin d)) (iStar : Fin d) (hi : iStar ∈ SStar) :
    let proj : (Fin d → Bool) → (Fin d → Bool) := fun x r =>
      if r = iStar then !(x iStar) else if r ∈ SStar then x r else false
    ∀ S : Finset (Fin d),
      mobiusCoeffInt (fun x => H (proj x)) S =
        if S ⊆ SStar then
          if iStar ∈ S then -mobiusCoeffInt H S
          else mobiusCoeffInt H S + mobiusCoeffInt H (insert iStar S)
        else 0 := by
  intro proj S
  let c : Finset (Fin d) → ℤ := fun R =>
    if R ⊆ SStar then
      if iStar ∈ R then -mobiusCoeffInt H R
      else mobiusCoeffInt H R + mobiusCoeffInt H (insert iStar R)
    else 0
  suffices hrep : ∀ x : Fin d → Bool,
      ∑ R : Finset (Fin d), c R * monoEval R x = H (proj x) by
    exact (multilinear_coeff_unique hrep S).symm
  intro x
  rw [← mobius_multilinear_eval H (proj x)]
  have hmono : ∀ T : Finset (Fin d),
      monoEval T (proj x) =
        if T ⊆ SStar then
          if iStar ∈ T then monoEval (T.erase iStar) x - monoEval T x
          else monoEval T x
        else 0 := by
    intro T
    by_cases hTS : T ⊆ SStar
    · rw [ite_true hTS]
      by_cases hiT : iStar ∈ T
      · rw [ite_true hiT, monoEval_eq_prod, monoEval_eq_prod, monoEval_eq_prod]
        rw [← Finset.insert_erase hiT, Finset.prod_insert (Finset.notMem_erase iStar T),
          Finset.prod_insert (Finset.notMem_erase iStar T)]
        have hrest : ∏ r ∈ T.erase iStar, boolToInt (proj x r) =
            ∏ r ∈ T.erase iStar, boolToInt (x r) := by
          refine Finset.prod_congr rfl fun r hr => ?_
          have hne : r ≠ iStar := Finset.ne_of_mem_erase hr
          have hrS : r ∈ SStar := hTS (Finset.mem_of_mem_erase hr)
          simp [proj, hne, hrS]
        rw [hrest]
        have hpi : proj x iStar = !(x iStar) := by simp [proj]
        rw [hpi]
        cases hxi : x iStar <;> simp [boolToInt, hxi]
      · rw [ite_false hiT, monoEval_eq_prod, monoEval_eq_prod]
        refine Finset.prod_congr rfl fun r hr => ?_
        have hne : r ≠ iStar := fun h => hiT (h ▸ hr)
        have hrS : r ∈ SStar := hTS hr
        simp [proj, hne, hrS]
    · rw [ite_false hTS]
      rw [Finset.not_subset] at hTS
      obtain ⟨r, hrT, hrnot⟩ := hTS
      have hne : r ≠ iStar := fun h => hrnot (h ▸ hi)
      rw [monoEval_eq_prod]
      exact Finset.prod_eq_zero hrT (by simp [proj, hne, hrnot, boolToInt])
  simp_rw [hmono]
  let P0 := SStar.powerset.filter fun R => iStar ∉ R
  have hpart : ∀ F : Finset (Fin d) → ℤ,
      (∀ R, ¬(R ⊆ SStar) → F R = 0) →
      ∑ R : Finset (Fin d), F R = ∑ U ∈ P0, (F U + F (insert iStar U)) := by
    intro F hF0
    have hsub : ∑ R : Finset (Fin d), F R = ∑ R ∈ SStar.powerset, F R := by
      rw [← Finset.sum_subset (Finset.subset_univ SStar.powerset)]
      intro R _ hnot
      exact hF0 R fun h => hnot (Finset.mem_powerset.mpr h)
    rw [hsub, ← Finset.sum_filter_add_sum_filter_not SStar.powerset (fun R => iStar ∉ R),
      Finset.sum_add_distrib]
    congr 1
    symm
    refine Finset.sum_bij (fun U _ => insert iStar U) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro U hU
      rw [Finset.mem_filter, Finset.mem_powerset] at hU ⊢
      exact ⟨Finset.insert_subset_iff.mpr ⟨hi, hU.1⟩, not_not.mpr (Finset.mem_insert_self _ _)⟩
    · intro U₁ hU₁ U₂ hU₂ heq
      have h1 : iStar ∉ U₁ := (Finset.mem_filter.mp hU₁).2
      have h2 : iStar ∉ U₂ := (Finset.mem_filter.mp hU₂).2
      have := congrArg (fun s => s.erase iStar) heq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    · intro R hR
      rw [Finset.mem_filter, Finset.mem_powerset, not_not] at hR
      refine ⟨R.erase iStar, ?_, Finset.insert_erase hR.2⟩
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨(Finset.erase_subset iStar R).trans hR.1, Finset.notMem_erase iStar R⟩
  rw [hpart (fun R => c R * monoEval R x) (fun R hR => by simp [c, hR]),
    hpart (fun T => mobiusCoeffInt H T *
      (if T ⊆ SStar then if iStar ∈ T then monoEval (T.erase iStar) x - monoEval T x
        else monoEval T x else 0)) (fun T hT => by simp [hT])]
  refine Finset.sum_congr rfl fun U hU => ?_
  have hUS : U ⊆ SStar := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
  have hiU : iStar ∉ U := (Finset.mem_filter.mp hU).2
  have hinsS : insert iStar U ⊆ SStar := Finset.insert_subset_iff.mpr ⟨hi, hUS⟩
  have hi_ins : iStar ∈ insert iStar U := Finset.mem_insert_self iStar U
  have her : (insert iStar U).erase iStar = U := Finset.erase_insert hiU
  simp only [c, hUS, hiU, hinsS, hi_ins, ↓reduceIte, her]
  ring

private theorem pow_sum_lt_next_pow (d dStar : ℕ) (hdStar : 1 ≤ dStar) :
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun S => S.card < dStar),
      (2 ^ d + 1) ^ S.card < (2 ^ d + 1) ^ dStar := by
  have hle : ∑ S ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun S => S.card < dStar),
      (2 ^ d + 1) ^ S.card ≤
      ∑ _S : Finset (Fin d), (2 ^ d + 1) ^ (dStar - 1) := by
    calc ∑ S ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun S => S.card < dStar),
        (2 ^ d + 1) ^ S.card
        ≤ ∑ S ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun S => S.card < dStar),
            (2 ^ d + 1) ^ (dStar - 1) := by
          refine Finset.sum_le_sum fun S hS => ?_
          have hlt := (Finset.mem_filter.mp hS).2
          exact Nat.pow_le_pow_right (by positivity) (by omega)
      _ ≤ ∑ _S : Finset (Fin d), (2 ^ d + 1) ^ (dStar - 1) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
    smul_eq_mul] at hle
  have hpow_pos : 0 < (2 ^ d + 1) ^ (dStar - 1) := Nat.pos_of_ne_zero (by positivity)
  calc ∑ S ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun S => S.card < dStar),
      (2 ^ d + 1) ^ S.card
      ≤ 2 ^ d * (2 ^ d + 1) ^ (dStar - 1) := hle
    _ < (2 ^ d + 1) * (2 ^ d + 1) ^ (dStar - 1) := by
        nlinarith
    _ = (2 ^ d + 1) ^ dStar := by
        have hd1 : dStar - 1 + 1 = dStar := by omega
        rw [← pow_succ', hd1]

private theorem theorem4_elim_loop {d k : ℕ} (hd : 1 ≤ d) (f : (Fin k → Bool) → Bool) :
    ∀ (P : ℕ) (Φ : List (CSPClause d k)),
      elimPotential (fun x => (cspAssignVal f Φ x : ℤ)) ≤ P →
      0 < mobiusCoeffInt (fun x => (cspAssignVal f Φ x : ℤ)) Finset.univ →
      ∃ (Φ' : List (CSPClause d k)) (w' w : ℕ),
        0 < w' ∧
        ∀ x : Fin d → Bool,
          w' * (if andPred d x then 1 else 0) + w = cspAssignVal f Φ' x := by
  intro P
  induction P using Nat.strongRecOn with
  | ind P ih =>
      intro Φ hP htop
      let H : (Fin d → Bool) → ℤ := fun x => (cspAssignVal f Φ x : ℤ)
      by_cases hemp : badSets H = ∅
      · refine ⟨Φ, (mobiusCoeffInt H Finset.univ).toNat, cspAssignVal f Φ (fun _ => false),
          by dsimp [H]; omega, fun x => ?_⟩
        have heval := mobius_multilinear_eval H x
        have hsplit : ∑ S : Finset (Fin d), mobiusCoeffInt H S * monoEval S x =
            mobiusCoeffInt H ∅ * monoEval ∅ x +
              mobiusCoeffInt H Finset.univ * monoEval Finset.univ x := by
          have hne_eu : (∅ : Finset (Fin d)) ≠ Finset.univ := by
            intro h
            have hc := congrArg Finset.card h
            simp at hc; omega
          rw [← Finset.sum_subset (s₁ := {∅, Finset.univ}) (Finset.subset_univ _)]
          · rw [Finset.sum_pair hne_eu]
          · intro S _ hnot
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            have hz : mobiusCoeffInt H S = 0 := by
              by_contra hnz
              have hmem : S ∈ badSets H := Finset.mem_filter.mpr
                ⟨Finset.mem_univ S, Finset.nonempty_iff_ne_empty.mpr hnot.1, hnot.2, hnz⟩
              rw [hemp] at hmem
              exact Finset.notMem_empty S hmem
            simp [hz]
        rw [hsplit] at heval
        have h0 : mobiusCoeffInt H ∅ = (cspAssignVal f Φ (fun _ => false) : ℤ) := by
          have hind0 : (indVec (∅ : Finset (Fin d))) = fun _ => false := by
            funext i; simp [indVec]
          unfold mobiusCoeffInt
          simp [H, hind0]
        have hm0 : monoEval (∅ : Finset (Fin d)) x = 1 := by simp [monoEval]
        have hmu : monoEval (Finset.univ : Finset (Fin d)) x =
            (if andPred d x then (1 : ℤ) else 0) := by
          unfold monoEval
          have hiff : (Finset.univ : Finset (Fin d)) ⊆ trueSet x ↔ andPred d x = true := by
            rw [andPred_eq_true_iff]
            exact ⟨fun h j => mem_trueSet.mp (h (Finset.mem_univ j)),
              fun h j _ => mem_trueSet.mpr (h j)⟩
          by_cases ha : andPred d x = true
          · simp [ha, hiff.mpr ha]
          · have hnot : ¬((Finset.univ : Finset (Fin d)) ⊆ trueSet x) :=
              fun h => ha (hiff.mp h)
            cases hb : andPred d x
            · simp [hnot]
            · exact False.elim (ha hb)
        rw [h0, hm0, hmu] at heval
        have hw' : ((mobiusCoeffInt H Finset.univ).toNat : ℤ) = mobiusCoeffInt H Finset.univ :=
          Int.toNat_of_nonneg (le_of_lt htop)
        have hcast : ((mobiusCoeffInt H Finset.univ).toNat : ℤ) *
            (if andPred d x then (1 : ℤ) else 0) + (cspAssignVal f Φ (fun _ => false) : ℤ) =
            (cspAssignVal f Φ x : ℤ) := by
          rw [hw']
          dsimp [H] at heval
          linarith
        cases ha : andPred d x <;> simp [ha] at hcast ⊢ <;> omega
      · have hne : (badSets H).Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
        obtain ⟨SStar, hSStar, hdStar_eq⟩ := Finset.exists_mem_eq_sup (badSets H) hne Finset.card
        let dStar := (badSets H).sup Finset.card
        have hSStar_card : SStar.card = dStar := hdStar_eq.symm
        obtain ⟨_, hSStar_ne, hSStar_ne_u, hSStar_nz⟩ := Finset.mem_filter.mp hSStar
        obtain ⟨iStar, hiStar⟩ := hSStar_ne
        have hdStar_pos : 1 ≤ dStar := by
          rw [← hSStar_card]; exact Finset.card_pos.mpr ⟨iStar, hiStar⟩
        have hdStar_lt : dStar < d := by
          rw [← hSStar_card]
          have hle : SStar.card ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_le_univ SStar
          have hne_c : SStar.card ≠ (Finset.univ : Finset (Fin d)).card := fun hc =>
            hSStar_ne_u (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by omega))
          simp at hle hne_c
          omega
        let sub : CSPClause d d := fun r =>
          if r = iStar then .negVar iStar
          else if r ∈ SStar then .var r
          else .const false
        let Φ2 : List (CSPClause d k) := Φ ++ Φ.map (fun C => C.subst sub)
        let G : (Fin d → Bool) → ℤ := fun x => (cspAssignVal f Φ2 x : ℤ)
        let proj : (Fin d → Bool) → (Fin d → Bool) := fun x r =>
          if r = iStar then !(x iStar) else if r ∈ SStar then x r else false
        have hsub_eval : ∀ (x : Fin d → Bool) (r : Fin d), (sub r).eval x = proj x r := by
          intro x r
          dsimp [sub, proj]
          by_cases h1 : r = iStar
          · subst h1; simp [CSPLiteral.eval]
          · simp only [h1, ↓reduceIte]
            by_cases h2 : r ∈ SStar <;> simp [h2, CSPLiteral.eval]
        have hG_eq : ∀ x : Fin d → Bool, G x = H x + H (proj x) := by
          intro x
          dsimp [G, H, Φ2]
          rw [cspAssignVal_append, Nat.cast_add]
          congr 1
          have hmap : ∀ σ : List (CSPClause d k),
              cspAssignVal f (σ.map fun C => C.subst sub) x = cspAssignVal f σ (proj x) := by
            intro σ
            induction σ with
            | nil => rfl
            | cons C σ ihs =>
                simp only [List.map_cons, cspAssignVal_cons, CSPClause.satVal_subst, ihs]
                have hfe : (fun j => (sub j).eval x) = proj x := funext (hsub_eval x)
                rw [hfe]
          rw [hmap Φ]
        have hG_mob : ∀ S : Finset (Fin d),
            mobiusCoeffInt G S = mobiusCoeffInt H S + mobiusCoeffInt (fun x => H (proj x)) S := by
          intro S
          unfold mobiusCoeffInt
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun T _ => ?_
          rw [hG_eq (indVec T)]
          ring
        have hproj_mob := subst_proj_mobius H SStar iStar hiStar
        have hG_top : 0 < mobiusCoeffInt G Finset.univ := by
          have hnot_sub : ¬((Finset.univ : Finset (Fin d)) ⊆ SStar) := by
            intro hsub
            have hc := Finset.card_le_card hsub
            simp [hSStar_card] at hc
            omega
          rw [hG_mob, hproj_mob, ite_false hnot_sub, add_zero]
          exact htop
        have hG_SStar : SStar ∉ badSets G := by
          intro hmem
          have hnz := (Finset.mem_filter.mp hmem).2.2.2
          apply hnz
          rw [hG_mob, hproj_mob, ite_true (Subset.refl SStar), ite_true hiStar]
          ring
        have hG_ge : ∀ S ∈ badSets G, dStar ≤ S.card → S ∈ (badSets H).erase SStar := by
          intro S hSG hge
          rw [Finset.mem_erase]
          refine ⟨fun he => hG_SStar (he ▸ hSG), ?_⟩
          obtain ⟨_, hSne, hSneu, hGnz⟩ := Finset.mem_filter.mp hSG
          have hnot_sub : ¬(S ⊆ SStar) := by
            intro hsub
            have hle := Finset.card_le_card hsub
            have heq_card : S.card = SStar.card := by omega
            have heqS := Finset.eq_of_subset_of_card_le hsub (by omega)
            exact hG_SStar (heqS ▸ hSG)
          rw [hG_mob, hproj_mob, ite_false hnot_sub, add_zero] at hGnz
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ S, hSne, hSneu, hGnz⟩
        have hpot_lt : elimPotential G < elimPotential H := by
          unfold elimPotential
          rw [← Finset.sum_filter_add_sum_filter_not (badSets G) (fun S => dStar ≤ S.card),
            ← Finset.sum_filter_add_sum_filter_not (badSets H) (fun S => dStar ≤ S.card)]
          have hSStar_hi : SStar ∈ (badSets H).filter (fun S => dStar ≤ S.card) :=
            Finset.mem_filter.mpr ⟨hSStar, by omega⟩
          have hsub_hi : (badSets G).filter (fun S => dStar ≤ S.card) ⊆
              ((badSets H).filter (fun S => dStar ≤ S.card)).erase SStar := by
            intro S hS
            obtain ⟨hSG, hge⟩ := Finset.mem_filter.mp hS
            have her := hG_ge S hSG hge
            rw [Finset.mem_erase] at her ⊢
            exact ⟨her.1, Finset.mem_filter.mpr ⟨her.2, hge⟩⟩
          have hhi_le : ∑ S ∈ (badSets G).filter (fun S => dStar ≤ S.card), (2 ^ d + 1) ^ S.card +
              (2 ^ d + 1) ^ dStar ≤
              ∑ S ∈ (badSets H).filter (fun S => dStar ≤ S.card), (2 ^ d + 1) ^ S.card := by
            have h1 : ∑ S ∈ (badSets G).filter (fun S => dStar ≤ S.card), (2 ^ d + 1) ^ S.card ≤
                ∑ S ∈ ((badSets H).filter (fun S => dStar ≤ S.card)).erase SStar,
                  (2 ^ d + 1) ^ S.card :=
              Finset.sum_le_sum_of_subset hsub_hi
            have h2 := Finset.sum_erase_add ((badSets H).filter fun S => dStar ≤ S.card)
              (fun S => (2 ^ d + 1) ^ S.card) hSStar_hi
            rw [hSStar_card] at h2
            omega
          have hlo_lt : ∑ S ∈ (badSets G).filter (fun S => ¬dStar ≤ S.card),
              (2 ^ d + 1) ^ S.card < (2 ^ d + 1) ^ dStar := by
            have hsub_lo : (badSets G).filter (fun S => ¬dStar ≤ S.card) ⊆
                (Finset.univ : Finset (Finset (Fin d))).filter (fun S => S.card < dStar) := by
              intro S hS
              have hlt := (Finset.mem_filter.mp hS).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ S, by omega⟩
            exact lt_of_le_of_lt (Finset.sum_le_sum_of_subset hsub_lo)
              (pow_sum_lt_next_pow d dStar hdStar_pos)
          omega
        exact ih (elimPotential G) (lt_of_lt_of_le hpot_lt hP) Φ2 (le_refl _) hG_top

/-- **Repaired `Theorem 4` — Nonnegative Clause-List & Rational `AND_d → f` Reduction
(`kpsy23_theorem4_nonneg_and_reduction`, `[KPSY23-E3]`):**
For every Boolean predicate `f : {0, 1}^k → {0, 1}` of multilinear degree `d = predicateDegree f`
with `1 ≤ d`, there exist a nonempty finite list `Φ₀ : List (CSPClause d k)` of `f`-clauses over
`d` variables, a positive integer `w' > 0`, and a nonnegative integer `w ≥ 0` such that for every
`x ∈ {0, 1}^d`:
1. `w' * [AND_d(x)] + w = cspAssignVal f Φ₀ x` (exact nonnegative integer clause combination), and
2. Setting `α_C = count(C, Φ₀) / w' ≥ 0` and `α = w / w' ≥ 0` yields the rational identity
   `[AND_d(x)] = ∑_{C ∈ X_d^k} α_C f(C(x)) - α` of KPSY '23 Theorem 4. -/
theorem kpsy23_theorem4_nonneg_and_reduction {k d : ℕ} (hd : 1 ≤ d)
    (f : (Fin k → Bool) → Bool) (hdeg : predicateDegree f = d) :
    ∃ (Φ₀ : List (CSPClause d k)) (w' w : ℕ),
      0 < w' ∧
      (∀ x : Fin d → Bool,
        w' * (if andPred d x then 1 else 0) + w = cspAssignVal f Φ₀ x) ∧
      ∃ (αC : CSPClause d k → ℚ) (α : ℚ),
        (∀ C, 0 ≤ αC C) ∧ 0 ≤ α ∧ α = (w : ℚ) / (w' : ℚ) ∧
        ∀ x : Fin d → Bool,
          (if andPred d x then (1 : ℚ) else 0) =
            (∑ C : CSPClause d k, αC C * (if C.evalPred f x then (1 : ℚ) else 0)) - α := by
  obtain ⟨S₀, hS₀_card, hS₀_nz⟩ := exists_max_degree_finset f (hdeg ▸ hd)
  rw [hdeg] at hS₀_card
  let eS : Fin d ≃ S₀ := (Fintype.equivFinOfCardEq (by simp [hS₀_card])).symm
  let i₀ : Fin d := ⟨0, hd⟩
  let negTop : Bool := decide (mobiusCoeff f S₀ < 0)
  let Cinit : CSPClause d k := fun j =>
    if hj : j ∈ S₀ then
      let r : Fin d := eS.symm ⟨j, hj⟩
      if r = i₀ ∧ negTop = true then .negVar i₀ else .var r
    else .const false
  let Hinit : (Fin d → Bool) → ℤ := fun x => (cspAssignVal f [Cinit] x : ℤ)
  have htop_init : 0 < mobiusCoeffInt Hinit Finset.univ := by
    let mapX : (Fin d → Bool) → (Fin k → Bool) := fun x j => Cinit j |>.eval x
    have hH_eval : ∀ x : Fin d → Bool,
        Hinit x = ∑ S ∈ S₀.powerset, mobiusCoeff f S * monoEval S (mapX x) := by
      intro x
      dsimp [Hinit]
      simp only [cspAssignVal_cons, cspAssignVal_nil, add_zero, CSPClause.satVal,
        CSPClause.evalPred]
      change (((if f (mapX x) then 1 else 0) : ℕ) : ℤ) = _
      have hbi : (((if f (mapX x) then 1 else 0) : ℕ) : ℤ) = boolToInt (f (mapX x)) := by
        unfold boolToInt; cases f (mapX x) <;> rfl
      rw [hbi, ← mobiusCoeff_eval f (mapX x)]
      symm
      apply Finset.sum_subset (Finset.subset_univ S₀.powerset)
      intro S _ hnot
      have hnotS : ¬(S ⊆ S₀) := fun h => hnot (Finset.mem_powerset.mpr h)
      rw [Finset.not_subset] at hnotS
      obtain ⟨j, hjS, hjnot⟩ := hnotS
      have h0 : monoEval S (mapX x) = 0 := by
        rw [monoEval_eq_prod]
        exact Finset.prod_eq_zero hjS (by simp [mapX, Cinit, hjnot, CSPLiteral.eval, boolToInt])
      simp [h0]
    let preSet : Finset (Fin k) → Finset (Fin d) := fun S =>
      Finset.univ.filter fun r : Fin d => (eS r).1 ∈ S
    have hmono_S : ∀ (S : Finset (Fin k)) (_hS : S ⊆ S₀) (x : Fin d → Bool),
        monoEval S (mapX x) =
          if negTop = true ∧ (eS i₀).1 ∈ S then
            monoEval ((preSet S).erase i₀) x - monoEval (preSet S) x
          else monoEval (preSet S) x := by
      intro S hS x
      have hbij : ∏ j ∈ S, boolToInt (mapX x j) =
          ∏ r ∈ preSet S, boolToInt (mapX x (eS r).1) := by
        symm
        refine Finset.prod_bij (fun r _ => (eS r).1) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro r hr; exact (Finset.mem_filter.mp hr).2
        · intro r₁ _ r₂ _ heq; exact eS.injective (Subtype.ext heq)
        · intro j hj
          refine ⟨eS.symm ⟨j, hS hj⟩, ?_, by simp⟩
          simp [preSet, hj]
      rw [monoEval_eq_prod, hbij]
      have hval : ∀ r : Fin d, mapX x (eS r).1 =
          if r = i₀ ∧ negTop = true then !(x i₀) else x r := by
        intro r
        dsimp [mapX, Cinit]
        simp only [(eS r).2, ↓reduceDIte, Equiv.symm_apply_apply]
        split_ifs with hcond
        · simp [CSPLiteral.eval]
        · simp [CSPLiteral.eval]
      by_cases hcond : negTop = true ∧ (eS i₀).1 ∈ S
      · rw [ite_true hcond, monoEval_eq_prod, monoEval_eq_prod]
        have hi_pre : i₀ ∈ preSet S := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hcond.2⟩
        rw [← Finset.insert_erase hi_pre, Finset.prod_insert (Finset.notMem_erase _ _),
          Finset.prod_insert (Finset.notMem_erase _ _)]
        have hrest : ∏ r ∈ (preSet S).erase i₀, boolToInt (mapX x (eS r).1) =
            ∏ r ∈ (preSet S).erase i₀, boolToInt (x r) := by
          refine Finset.prod_congr rfl fun r hr => ?_
          have hne : r ≠ i₀ := Finset.ne_of_mem_erase hr
          rw [hval r, ite_false (fun h => hne h.1)]
        rw [hrest, hval i₀, ite_true ⟨rfl, hcond.1⟩]
        cases hxi : x i₀ <;> simp [boolToInt, hxi]
      · rw [ite_false hcond, monoEval_eq_prod]
        refine Finset.prod_congr rfl fun r hr => ?_
        rw [hval r, ite_false]
        rintro ⟨rfl, hneg⟩
        exact hcond ⟨hneg, (Finset.mem_filter.mp hr).2⟩
    have hmob_lin : mobiusCoeffInt Hinit Finset.univ =
        ∑ S ∈ S₀.powerset, mobiusCoeff f S *
          mobiusCoeffInt (fun x => monoEval S (mapX x)) Finset.univ := by
      conv_lhs => unfold mobiusCoeffInt
      simp_rw [hH_eval, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      unfold mobiusCoeffInt
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => by ring
    rw [hmob_lin, Finset.sum_eq_single S₀]
    · have hpre_S₀ : preSet S₀ = Finset.univ := by
        ext r; simp [preSet, (eS r).2]
      have hterm : mobiusCoeffInt (fun x => monoEval S₀ (mapX x)) Finset.univ =
          if negTop = true then -1 else 1 := by
        have hfn : (fun x => monoEval S₀ (mapX x)) =
            if negTop = true then
              fun x => monoEval ((Finset.univ : Finset (Fin d)).erase i₀) x -
                monoEval Finset.univ x
            else monoEval Finset.univ := by
          funext x
          rw [hmono_S S₀ (Subset.refl S₀) x, hpre_S₀]
          by_cases hn : negTop = true
          · simp [hn, (eS i₀).2]
          · simp [hn]
        rw [hfn]
        by_cases hn : negTop = true
        · rw [ite_true hn]
          have hsub : mobiusCoeffInt
              (fun x => monoEval ((Finset.univ : Finset (Fin d)).erase i₀) x -
                monoEval (Finset.univ : Finset (Fin d)) x) Finset.univ =
              mobiusCoeffInt (monoEval ((Finset.univ : Finset (Fin d)).erase i₀)) Finset.univ -
                mobiusCoeffInt (monoEval (Finset.univ : Finset (Fin d))) Finset.univ := by
            unfold mobiusCoeffInt
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun T _ => by ring
          have hne_er : (Finset.univ : Finset (Fin d)).erase i₀ ≠ Finset.univ := by
            intro he
            have := Finset.notMem_erase i₀ (Finset.univ : Finset (Fin d))
            rw [he] at this
            exact this (Finset.mem_univ i₀)
          rw [hsub, mobiusCoeffInt_monoEval, mobiusCoeffInt_monoEval, ite_false hne_er, ite_true rfl]
          simp [hn]
        · rw [ite_false hn, mobiusCoeffInt_monoEval, ite_true rfl, ite_false hn]
      rw [hterm]
      by_cases hlt : mobiusCoeff f S₀ < 0
      · have hn : negTop = true := decide_eq_true hlt
        rw [ite_true hn]; omega
      · have hn : negTop = false := decide_eq_false hlt
        have hgt : 0 < mobiusCoeff f S₀ := by omega
        rw [ite_false (by simp [hn])]; omega
    · intro S hS hneS
      have hSS₀ : S ⊆ S₀ := Finset.mem_powerset.mp hS
      have hcard_lt : (preSet S).card < d := by
        have hle : (preSet S).card ≤ S.card := by
          have hinj : Function.Injective (fun r : Fin d => (eS r).1) :=
            fun r₁ r₂ h => eS.injective (Subtype.ext h)
          have himg : (preSet S).image (fun r => (eS r).1) ⊆ S := by
            intro j hj
            obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hj
            exact (Finset.mem_filter.mp hr).2
          rw [← Finset.card_image_of_injective (preSet S) hinj]
          exact Finset.card_le_card himg
        have hSlt : S.card < d := by
          have h1 := Finset.card_le_card hSS₀
          have h2 : S.card ≠ S₀.card := fun hc =>
            hneS (Finset.eq_of_subset_of_card_le hSS₀ (by omega))
          omega
        omega
      have hne_u : preSet S ≠ Finset.univ := by
        intro he
        have := congrArg Finset.card he
        simp at this; omega
      have hne_er : (preSet S).erase i₀ ≠ Finset.univ := by
        intro he
        have hc := Finset.card_erase_le (s := preSet S) (a := i₀)
        rw [he] at hc
        simp at hc; omega
      have hfn : (fun x => monoEval S (mapX x)) =
          if negTop = true ∧ (eS i₀).1 ∈ S then
            fun x => monoEval ((preSet S).erase i₀) x - monoEval (preSet S) x
          else monoEval (preSet S) := by
        funext x
        rw [hmono_S S hSS₀ x]
        split_ifs <;> rfl
      have hz : mobiusCoeffInt (fun x => monoEval S (mapX x)) Finset.univ = 0 := by
        rw [hfn]
        split_ifs
        · have hsub : mobiusCoeffInt
              (fun x => monoEval ((preSet S).erase i₀) x - monoEval (preSet S) x) Finset.univ =
              mobiusCoeffInt (monoEval ((preSet S).erase i₀)) Finset.univ -
                mobiusCoeffInt (monoEval (preSet S)) Finset.univ := by
            unfold mobiusCoeffInt
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun T _ => by ring
          rw [hsub, mobiusCoeffInt_monoEval, mobiusCoeffInt_monoEval, ite_false hne_er, ite_false hne_u]
          rfl
        · rw [mobiusCoeffInt_monoEval, ite_false hne_u]
      rw [hz, mul_zero]
    · intro h; exact False.elim (h (Finset.mem_powerset.mpr (Subset.refl S₀)))
  obtain ⟨Φ₀, w', w, hw', heq⟩ :=
    theorem4_elim_loop hd f (elimPotential Hinit) [Cinit] (le_refl _) htop_init
  refine ⟨Φ₀, w', w, hw', heq,
    fun C => ((Φ₀.countP fun D => D == C) : ℚ) / (w' : ℚ), (w : ℚ) / (w' : ℚ),
    fun C => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), rfl, fun x => ?_⟩
  have hcount : (cspAssignVal f Φ₀ x : ℚ) =
      ∑ C : CSPClause d k, ((Φ₀.countP fun D => D == C) : ℚ) *
        (if C.evalPred f x then (1 : ℚ) else 0) := by
    have hnat : ∀ Φs : List (CSPClause d k),
        cspAssignVal f Φs x =
          ∑ C : CSPClause d k, (Φs.countP fun D => D == C) * C.satVal f x := by
      intro Φs
      induction Φs with
      | nil => simp
      | cons C₀ Ψ ih =>
          simp only [cspAssignVal_cons, List.countP_cons, ih]
          have hsplit : ∀ C : CSPClause d k,
              ((Ψ.countP fun D => D == C) + if (C₀ == C) = true then 1 else 0) * C.satVal f x =
                (if C = C₀ then C₀.satVal f x else 0) +
                (Ψ.countP fun D => D == C) * C.satVal f x := by
            intro C
            by_cases hC : C = C₀
            · subst hC; simp [add_mul, Nat.add_comm]
            · have hb : (C₀ == C) = false := beq_false_of_ne (Ne.symm hC)
              simp [hC, hb]
          simp_rw [hsplit]
          rw [Finset.sum_add_distrib]
          simp
    rw [hnat Φ₀]
    push_cast
    refine Finset.sum_congr rfl fun C _ => ?_
    unfold CSPClause.satVal
    split_ifs <;> simp
  have hw'q : (w' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hw')
  have hq : (w' : ℚ) * (if andPred d x then (1 : ℚ) else 0) + (w : ℚ) =
      (cspAssignVal f Φ₀ x : ℚ) := by
    have := congrArg (fun m : ℕ => (m : ℚ)) (heq x)
    cases h : andPred d x <;> simp [h] at this ⊢ <;> exact_mod_cast this
  have hsum_div : (∑ C : CSPClause d k,
      ((Φ₀.countP fun D => D == C) : ℚ) / (w' : ℚ) *
        (if C.evalPred f x then (1 : ℚ) else 0)) =
      (cspAssignVal f Φ₀ x : ℚ) / (w' : ℚ) := by
    rw [hcount, Finset.sum_div]
    refine Finset.sum_congr rfl fun C _ => by ring
  rw [hsum_div, ← hq]
  field_simp [hw'q]
  ring

/-! ## Section 5: `Corollary 5` & Repaired One-Sided `Corollary 6` (`[KPSY23-E2]`) -/

/-- Fixed-length CSP clause list subtype `{Ψ : List (CSPClause n k) // Ψ.length = m}`. -/
abbrev SizedCSPList (n k m : ℕ) := {Ψ : List (CSPClause n k) // Ψ.length = m}

/-- Fixed-length positive CSP clause list subtype `{Ψ : List (PosCSPClause n k) // Ψ.length = m}`. -/
abbrev SizedPosCSPList (n k m : ℕ) := {Ψ : List (PosCSPClause n k) // Ψ.length = m}

/-- Two-party `Max-CSP_n^f` communication problem on fixed clause counts `(mA, mB)` and target `v`. -/
def maxCSPCommFn {k : ℕ} (f : (Fin k → Bool) → Bool) (n mA mB v : ℕ)
    (ΨA : SizedCSPList n k mA) (ΨB : SizedCSPList n k mB) : Bool :=
  MaxCSPDecide f (ΨA.1 ++ ΨB.1) v

/-- Two-party `Max-Pos-CSP_n^f` communication problem on fixed clause counts `(mA, mB)` and `v`. -/
def maxPosCSPCommFn {k : ℕ} (f : (Fin k → Bool) → Bool) (n mA mB v : ℕ)
    (ΨA : SizedPosCSPList n k mA) (ΨB : SizedPosCSPList n k mB) : Bool :=
  MaxPosCSPDecide f (ΨA.1 ++ ΨB.1) v

/-- Two-party `Max-AND_n^d` communication problem on fixed clause counts `(mA, mB)` and target `v`. -/
def maxANDCommFn (n d mA mB v : ℕ)
    (ΨA : SizedCSPList n d mA) (ΨB : SizedCSPList n d mB) : Bool :=
  MaxANDDecide n d (ΨA.1 ++ ΨB.1) v

/-- Pull a deterministic protocol back along zero-communication local preprocessing maps. -/
def pullbackDetProto {X Y X' Y' α : Type} (π : DetCommProtocol X' Y' α)
    (fA : X → X') (fB : Y → Y') : DetCommProtocol X Y α :=
  match π with
  | .leaf out => .leaf out
  | .alice f l r => .alice (f ∘ fA) (pullbackDetProto l fA fB) (pullbackDetProto r fA fB)
  | .bob g l r => .bob (g ∘ fB) (pullbackDetProto l fA fB) (pullbackDetProto r fA fB)

/-- Pulling back a deterministic protocol evaluates `π` on `(fA x, fB y)`. -/
@[simp]
theorem pullbackDetProto_eval {X Y X' Y' α : Type} (π : DetCommProtocol X' Y' α)
    (fA : X → X') (fB : Y → Y') (x : X) (y : Y) :
    (pullbackDetProto π fA fB).eval x y = π.eval (fA x) (fB y) := by
  induction π with
  | leaf _ => rfl
  | alice f l r ihL ihR =>
      dsimp [pullbackDetProto, DetCommProtocol.eval]
      rw [ihL, ihR]
  | bob g l r ihL ihR =>
      dsimp [pullbackDetProto, DetCommProtocol.eval]
      rw [ihL, ihR]

/-- Pulling back a deterministic protocol preserves worst-case communication cost. -/
@[simp]
theorem pullbackDetProto_ccCost {X Y X' Y' α : Type} (π : DetCommProtocol X' Y' α)
    (fA : X → X') (fB : Y → Y') :
    (pullbackDetProto π fA fB).ccCost = π.ccCost := by
  induction π with
  | leaf _ => rfl
  | alice _ _ _ ihL ihR => simp [pullbackDetProto, DetCommProtocol.ccCost, ihL, ihR]
  | bob _ _ _ ihL ihR => simp [pullbackDetProto, DetCommProtocol.ccCost, ihL, ihR]

/-- Zero-communication input preprocessing preserves `HasCCCost` identically. -/
theorem hasCCCost_of_pullback {X Y X' Y' : Type} {f : X → Y → Bool} {g : X' → Y' → Bool}
    {c : ℕ} (fA : X → X') (fB : Y → Y') (heq : ∀ x y, f x y = g (fA x) (fB y))
    (hg : HasCCCost g c) : HasCCCost f c := by
  rcases hg with ⟨π, hcost, hcomp⟩
  refine ⟨pullbackDetProto π fA fB, by simpa using hcost, fun x y => ?_⟩
  rw [pullbackDetProto_eval, hcomp, heq]

/-- Zero-communication input preprocessing preserves `HasBPPCost` identically. -/
theorem hasBPPCost_of_pullback {X Y X' Y' : Type} {f : X → Y → Bool} {g : X' → Y' → Bool}
    {c : ℕ} (fA : X → X') (fB : Y → Y') (heq : ∀ x y, f x y = g (fA x) (fB y))
    (hg : HasBPPCost g c) : HasBPPCost f c := by
  rcases hg with ⟨π, hcost, herr⟩
  refine ⟨{
    R := π.R
    hR := π.hR
    prot := fun r => pullbackDetProto (π.prot r) fA fB
    cost := π.cost
    cost_le := fun r => by simpa using π.cost_le r
  }, hcost, fun x y => ?_⟩
  simpa [heq x y] using herr (fA x) (fB y)

/-- Expand a list of `d`-clauses `Ψ` by substituting each clause into a template `Φ₀`. -/
def expandClauseStream {d n k : ℕ} (Φ₀ : List (CSPClause d k))
    (Ψ : List (CSPClause n d)) : List (CSPClause n k) :=
  Ψ.flatMap fun C => Φ₀.map fun C' => C'.subst C

/-- Clause-stream expansion commutes with list concatenation. -/
@[simp]
theorem expandClauseStream_append {d n k : ℕ} (Φ₀ : List (CSPClause d k))
    (Ψ₁ Ψ₂ : List (CSPClause n d)) :
    expandClauseStream Φ₀ (Ψ₁ ++ Ψ₂) =
      expandClauseStream Φ₀ Ψ₁ ++ expandClauseStream Φ₀ Ψ₂ := by
  simp [expandClauseStream, List.flatMap_append]

/-- Expanding `Ψ` against template `Φ₀` multiplies length by `Φ₀.length`. -/
@[simp]
theorem expandClauseStream_length {d n k : ℕ} (Φ₀ : List (CSPClause d k))
    (Ψ : List (CSPClause n d)) :
    (expandClauseStream Φ₀ Ψ).length = Ψ.length * Φ₀.length := by
  induction Ψ with
  | nil => simp [expandClauseStream]
  | cons C Ψ ih =>
      simp only [expandClauseStream, List.flatMap_cons, List.length_append, List.length_map,
        List.length_cons] at ih ⊢
      rw [ih]
      ring

/-- Exact optimum scaling `w' · MaxANDVal n d Ψ + w · |Ψ| = MaxCSPVal f (expandClauseStream Φ₀ Ψ)`. -/
theorem expandClauseStream_MaxCSPVal_eq {d n k : ℕ} (f : (Fin k → Bool) → Bool)
    (Φ₀ : List (CSPClause d k)) {w' w : ℕ}
    (hΦ₀ : ∀ y : Fin d → Bool,
      w' * (if andPred d y then 1 else 0) + w = cspAssignVal f Φ₀ y)
    (Ψ : List (CSPClause n d)) :
    w' * MaxANDVal n d Ψ + w * Ψ.length = MaxCSPVal f (expandClauseStream Φ₀ Ψ) := by
  have hpt : ∀ x : Fin n → Bool,
      w' * cspAssignVal (andPred d) Ψ x + w * Ψ.length =
        cspAssignVal f (expandClauseStream Φ₀ Ψ) x := by
    intro x
    induction Ψ with
    | nil => simp [expandClauseStream]
    | cons C Ψ ih =>
        simp only [expandClauseStream, List.flatMap_cons, cspAssignVal_append,
          cspAssignVal_cons, List.length_cons] at ih ⊢
        have h1 : ∀ Φs : List (CSPClause d k),
            cspAssignVal f (Φs.map fun C' => C'.subst C) x =
              cspAssignVal f Φs (fun j => (C j).eval x) := by
          intro Φs
          induction Φs with
          | nil => rfl
          | cons C' Φs ihf => simp [cspAssignVal_cons, ihf]
        rw [h1 Φ₀, ← hΦ₀ (fun j => (C j).eval x)]
        unfold CSPClause.satVal CSPClause.evalPred
        linarith
  apply le_antisymm
  · obtain ⟨x, hx⟩ := exists_assign_eq_MaxCSPVal (andPred d) Ψ
    rw [MaxANDVal, ← hx, hpt x]
    exact cspAssignVal_le_MaxCSPVal f (expandClauseStream Φ₀ Ψ) x
  · rw [MaxCSPVal_le_iff]
    intro x
    rw [← hpt x]
    exact Nat.add_le_add_right
      (Nat.mul_le_mul_left w' (cspAssignVal_le_MaxCSPVal (andPred d) Ψ x)) _

/-- **`Corollary 5` — Randomized Communication Reduction `CC(Max-AND_n^{deg(f)}) ≤ CC(Max-CSP_n^f)`
(`kpsy23_corollary5_maxand_to_maxcsp_bpp`):**
For every Boolean predicate `f : {0, 1}^k → {0, 1}`, there exists a blowup factor `L ≥ 0` such that
for all `n, mA, mB, v, c`, solving `Max-CSP_n^f` on clause counts `(mA * L, mB * L)` within `BPP`
communication cost `c` solves `Max-AND_n^{deg(f)}` on clause counts `(mA, mB)` within cost `c`
(preserving equal half-sizes `mA = mB`). -/
theorem kpsy23_corollary5_maxand_to_maxcsp_bpp {k : ℕ} (f : (Fin k → Bool) → Bool) :
    ∃ L : ℕ, ∀ (n mA mB v c : ℕ),
      (∀ u : ℕ, HasBPPCost (maxCSPCommFn f n (mA * L) (mB * L) u) c) →
      HasBPPCost (maxANDCommFn n (predicateDegree f) mA mB v) c := by
  by_cases hd0 : predicateDegree f = 0
  · refine ⟨0, fun n mA mB v c _ => ?_⟩
    have hconst : ∀ (ΨA : SizedCSPList n 0 mA) (ΨB : SizedCSPList n 0 mB),
        maxANDCommFn n 0 mA mB v ΨA ΨB = decide (v ≤ mA + mB) := by
      intro ΨA ΨB
      have hall : ∀ (Ψ : List (CSPClause n 0)) (x : Fin n → Bool),
          cspAssignVal (andPred 0) Ψ x = Ψ.length := by
        intro Ψ x
        induction Ψ with
        | nil => rfl
        | cons C Ψ ih =>
            have htrue : C.satVal (andPred 0) x = 1 := by
              simp [CSPClause.satVal, CSPClause.evalPred, andPred]
            simp [htrue, ih, Nat.add_comm]
      have hval : MaxANDVal n 0 (ΨA.1 ++ ΨB.1) = mA + mB := by
        apply le_antisymm
        · simpa [MaxANDVal, ΨA.2, ΨB.2] using MaxCSPVal_le_length (andPred 0) (ΨA.1 ++ ΨB.1)
        · have hle := cspAssignVal_le_MaxCSPVal (andPred 0) (ΨA.1 ++ ΨB.1) (fun _ => false)
          rw [hall] at hle
          simpa [MaxANDVal, ΨA.2, ΨB.2] using hle
      simp [maxANDCommFn, MaxANDDecide, hval]
    rw [hd0]
    refine ⟨{
      R := 1
      hR := Nat.zero_lt_one
      prot := fun _ => .leaf (decide (v ≤ mA + mB))
      cost := 0
      cost_le := fun _ => le_refl 0
    }, Nat.zero_le c, fun ΨA ΨB => ?_⟩
    have hzero : countFin (fun _ : Fin 1 =>
        decide (v ≤ mA + mB) != maxANDCommFn n 0 mA mB v ΨA ΨB) = 0 := by
      rw [hconst ΨA ΨB]
      simp [countFin]
    simp [DetCommProtocol.eval, hzero]
  · have hd : 1 ≤ predicateDegree f := Nat.pos_of_ne_zero hd0
    obtain ⟨Φ₀, w', w, hw', hΦ₀, _⟩ := kpsy23_theorem4_nonneg_and_reduction hd f rfl
    refine ⟨Φ₀.length, fun n mA mB v c hCSP => ?_⟩
    let u := w' * v + w * (mA + mB)
    apply hasBPPCost_of_pullback
      (fun ΨA : SizedCSPList n (predicateDegree f) mA =>
        ⟨expandClauseStream Φ₀ ΨA.1, by simp [ΨA.2]⟩)
      (fun ΨB : SizedCSPList n (predicateDegree f) mB =>
        ⟨expandClauseStream Φ₀ ΨB.1, by simp [ΨB.2]⟩)
      ?_ (hCSP u)
    intro ΨA ΨB
    unfold maxANDCommFn maxCSPCommFn MaxANDDecide MaxCSPDecide
    dsimp only
    rw [← expandClauseStream_append]
    have hval := expandClauseStream_MaxCSPVal_eq f Φ₀ hΦ₀ (ΨA.1 ++ ΨB.1)
    have hlen : (ΨA.1 ++ ΨB.1).length = mA + mB := by simp [ΨA.2, ΨB.2]
    rw [hlen] at hval
    have hiff : v ≤ MaxANDVal n (predicateDegree f) (ΨA.1 ++ ΨB.1) ↔
        u ≤ MaxCSPVal f (expandClauseStream Φ₀ (ΨA.1 ++ ΨB.1)) := by
      rw [← hval]
      dsimp [u]
      constructor
      · intro h; exact Nat.add_le_add_right (Nat.mul_le_mul_left w' h) _
      · intro h
        have hm : w' * v ≤ w' * MaxANDVal n (predicateDegree f) (ΨA.1 ++ ΨB.1) := by omega
        exact Nat.le_of_mul_le_mul_left hm hw'
    simp [hiff]

/-- **`Corollary 5` — Deterministic Communication Reduction (`kpsy23_corollary5_maxand_to_maxcsp_det`):**
Deterministic communication counterpart of Corollary 5. -/
theorem kpsy23_corollary5_maxand_to_maxcsp_det {k : ℕ} (f : (Fin k → Bool) → Bool) :
    ∃ L : ℕ, ∀ (n mA mB v c : ℕ),
      (∀ u : ℕ, HasCCCost (maxCSPCommFn f n (mA * L) (mB * L) u) c) →
      HasCCCost (maxANDCommFn n (predicateDegree f) mA mB v) c := by
  by_cases hd0 : predicateDegree f = 0
  · refine ⟨0, fun n mA mB v c _ => ?_⟩
    rw [hd0]
    refine ⟨.leaf (decide (v ≤ mA + mB)), Nat.zero_le c, fun ΨA ΨB => ?_⟩
    have hall : ∀ (Ψ : List (CSPClause n 0)) (x : Fin n → Bool),
        cspAssignVal (andPred 0) Ψ x = Ψ.length := by
      intro Ψ x
      induction Ψ with
      | nil => rfl
      | cons C Ψ ih =>
          have htrue : C.satVal (andPred 0) x = 1 := by
            simp [CSPClause.satVal, CSPClause.evalPred, andPred]
          simp [htrue, ih, Nat.add_comm]
    have hval : MaxANDVal n 0 (ΨA.1 ++ ΨB.1) = mA + mB := by
      apply le_antisymm
      · simpa [MaxANDVal, ΨA.2, ΨB.2] using MaxCSPVal_le_length (andPred 0) (ΨA.1 ++ ΨB.1)
      · have hle := cspAssignVal_le_MaxCSPVal (andPred 0) (ΨA.1 ++ ΨB.1) (fun _ => false)
        rw [hall] at hle
        simpa [MaxANDVal, ΨA.2, ΨB.2] using hle
    simp [DetCommProtocol.eval, maxANDCommFn, MaxANDDecide, hval]
  · have hd : 1 ≤ predicateDegree f := Nat.pos_of_ne_zero hd0
    obtain ⟨Φ₀, w', w, hw', hΦ₀, _⟩ := kpsy23_theorem4_nonneg_and_reduction hd f rfl
    refine ⟨Φ₀.length, fun n mA mB v c hCSP => ?_⟩
    let u := w' * v + w * (mA + mB)
    apply hasCCCost_of_pullback
      (fun ΨA : SizedCSPList n (predicateDegree f) mA =>
        ⟨expandClauseStream Φ₀ ΨA.1, by simp [ΨA.2]⟩)
      (fun ΨB : SizedCSPList n (predicateDegree f) mB =>
        ⟨expandClauseStream Φ₀ ΨB.1, by simp [ΨB.2]⟩)
      ?_ (hCSP u)
    intro ΨA ΨB
    unfold maxANDCommFn maxCSPCommFn MaxANDDecide MaxCSPDecide
    dsimp only
    rw [← expandClauseStream_append]
    have hval := expandClauseStream_MaxCSPVal_eq f Φ₀ hΦ₀ (ΨA.1 ++ ΨB.1)
    have hlen : (ΨA.1 ++ ΨB.1).length = mA + mB := by simp [ΨA.2, ΨB.2]
    rw [hlen] at hval
    have hiff : v ≤ MaxANDVal n (predicateDegree f) (ΨA.1 ++ ΨB.1) ↔
        u ≤ MaxCSPVal f (expandClauseStream Φ₀ (ΨA.1 ++ ΨB.1)) := by
      rw [← hval]
      dsimp [u]
      constructor
      · intro h; exact Nat.add_le_add_right (Nat.mul_le_mul_left w' h) _
      · intro h
        have hm : w' * v ≤ w' * MaxANDVal n (predicateDegree f) (ΨA.1 ++ ΨB.1) := by omega
        exact Nat.le_of_mul_le_mul_left hm hw'
    simp [hiff]

/-- **`[KPSY23-E2]` Falsification Witness for Published `Corollary 6` Estimator:**
On `w' = 1, w = 2, m = 4, OPT_Ψ = 2, OPT_Φ = w' · OPT_Ψ + w · m = 10`, and `ε' = 1 / 100`, an
exact sub-algorithm return `v' = 10 = OPT_Φ` satisfies the one-sided guarantee
`(1 - ε') · OPT_Φ ≤ v' ≤ OPT_Φ` of Equation (2), yet the published estimator
`v_pub = (v' - (1 - ε') · w · m) / w'` evaluates to `52 / 25 > 2 = OPT_Ψ`, violating Equation (2)'s
upper bound `v ≤ OPT_Ψ`. -/
theorem kpsy23_cor6_published_formula_overshoots :
    let w' : ℚ := 1
    let w : ℚ := 2
    let m : ℚ := 4
    let optPsi : ℚ := 2
    let optPhi : ℚ := w' * optPsi + w * m
    let eps' : ℚ := 1 / 100
    let v' : ℚ := optPhi
    let vPub : ℚ := (v' - (1 - eps') * w * m) / w'
    (1 - eps') * optPhi ≤ v' ∧ v' ≤ optPhi ∧ vPub = 52 / 25 ∧ optPsi < vPub := by
  norm_num

/-- Syntactic satisfiability test for a `d`-conjunction clause `C : CSPClause n d`: true iff no
entry is `.const false` and no variable `i` appears both positively and negatively in `C`. -/
def CSPClause.isAndSatisfiable {n d : ℕ} (C : CSPClause n d) : Bool :=
  ((List.finRange d).all fun j => C j != .const false) &&
  ((List.finRange d).all fun j₁ => (List.finRange d).all fun j₂ =>
    match C j₁, C j₂ with
    | .var i₁, .negVar i₂ => i₁ != i₂
    | _, _ => true)

/-- `C.isAndSatisfiable = true` iff some assignment `x : Fin n → Bool` satisfies `C` under `AND_d`. -/
theorem CSPClause.isAndSatisfiable_iff {n d : ℕ} (C : CSPClause n d) :
    C.isAndSatisfiable = true ↔ ∃ x : Fin n → Bool, C.evalPred (andPred d) x = true := by
  constructor
  · intro hsat
    simp only [CSPClause.isAndSatisfiable, Bool.and_eq_true, List.all_eq_true,
      List.mem_finRange, bne_iff_ne] at hsat
    rcases hsat with ⟨hnof, hnoc⟩
    let x₀ : Fin n → Bool := fun i => decide (∃ j : Fin d, C j = .var i)
    refine ⟨x₀, ?_⟩
    unfold CSPClause.evalPred
    rw [andPred_eq_true_iff]
    intro j
    cases hCj : C j with
    | const b =>
        cases b
        · exact False.elim (hnof j trivial hCj)
        · rfl
    | var i =>
        dsimp [CSPLiteral.eval, x₀]
        exact decide_eq_true ⟨j, hCj⟩
    | negVar i =>
        dsimp [CSPLiteral.eval, x₀]
        rw [Bool.not_eq_true']
        apply decide_eq_false
        rintro ⟨j₁, hj₁⟩
        have h := hnoc j₁ trivial j trivial
        simp [hj₁, hCj] at h
  · rintro ⟨x, hx⟩
    unfold CSPClause.evalPred at hx
    rw [andPred_eq_true_iff] at hx
    simp only [CSPClause.isAndSatisfiable, Bool.and_eq_true, List.all_eq_true,
      List.mem_finRange, bne_iff_ne]
    refine ⟨fun j _ hcf => ?_, fun j₁ _ j₂ _ => ?_⟩
    · have := hx j; simp [hcf, CSPLiteral.eval] at this
    · cases h1 : C j₁ <;> cases h2 : C j₂ <;> simp
      intro heq
      subst heq
      have hx1 := hx j₁
      have hx2 := hx j₂
      simp [h1, h2, CSPLiteral.eval] at hx1 hx2
      rw [hx1] at hx2
      exact Bool.false_ne_true hx2.symm

/-- Filtering out unsatisfiable `AND_d` clauses leaves `cspAssignVal (andPred d)` unchanged on every
assignment `x`. -/
theorem filter_isAndSatisfiable_assignVal {n d : ℕ} (Ψ : List (CSPClause n d))
    (x : Fin n → Bool) :
    cspAssignVal (andPred d) (Ψ.filter CSPClause.isAndSatisfiable) x =
      cspAssignVal (andPred d) Ψ x := by
  induction Ψ with
  | nil => rfl
  | cons C Ψ ih =>
      by_cases hC : C.isAndSatisfiable = true
      · simp [List.filter_cons, hC, ih]
      · have h0 : C.satVal (andPred d) x = 0 := by
          unfold CSPClause.satVal
          rw [ite_false]
          intro hev
          exact hC ((CSPClause.isAndSatisfiable_iff C).mpr ⟨x, hev⟩)
        have hCf : C.isAndSatisfiable = false := Bool.eq_false_iff.mpr hC
        simp [List.filter_cons, hCf, h0, ih]

/-- Filtering out unsatisfiable `AND_d` clauses preserves `MaxANDVal n d Ψ` identically. -/
theorem filter_isAndSatisfiable_MaxANDVal {n d : ℕ} (Ψ : List (CSPClause n d)) :
    MaxANDVal n d (Ψ.filter CSPClause.isAndSatisfiable) = MaxANDVal n d Ψ := by
  unfold MaxANDVal MaxCSPVal
  congr 1
  funext x
  exact filter_isAndSatisfiable_assignVal Ψ x

/-- Probabilistic-method bound: every satisfiable `AND_d` clause is satisfied by at least a `2^{-d}`
fraction of `{0, 1}^n`, so any list `Ψ` of `m` satisfiable `AND_d` clauses satisfies
`m ≤ 2^d · MaxANDVal n d Ψ`. -/
theorem satisfiable_MaxANDVal_ge_div_two_pow {n d : ℕ} (Ψ : List (CSPClause n d))
    (hsat : ∀ C ∈ Ψ, C.isAndSatisfiable = true) :
    Ψ.length ≤ 2 ^ d * MaxANDVal n d Ψ := by
  have hclause : ∀ C ∈ Ψ, 2 ^ n ≤ 2 ^ d * ∑ x : Fin n → Bool, C.satVal (andPred d) x := by
    intro C hC
    obtain ⟨x₀, hx₀⟩ := (CSPClause.isAndSatisfiable_iff C).mp (hsat C hC)
    unfold CSPClause.evalPred at hx₀
    rw [andPred_eq_true_iff] at hx₀
    let varOf : CSPLiteral n → Option (Fin n)
      | .const _ => none
      | .var i => some i
      | .negVar i => some i
    let V : Finset (Fin n) := (Finset.univ : Finset (Fin d)).biUnion fun j =>
      match varOf (C j) with
      | none => ∅
      | some i => {i}
    have hVcard : V.card ≤ d := by
      calc V.card
          ≤ ∑ j : Fin d, (match varOf (C j) with | none => (∅ : Finset (Fin n)) | some i => {i}).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _j : Fin d, 1 := by
            refine Finset.sum_le_sum fun j _ => ?_
            cases varOf (C j) <;> simp
        _ = d := by simp
    let agree : Finset (Fin n → Bool) :=
      Finset.univ.filter fun x => ∀ i ∈ V, x i = x₀ i
    have hagree_sat : ∀ x ∈ agree, C.satVal (andPred d) x = 1 := by
      intro x hx
      have hxa := (Finset.mem_filter.mp hx).2
      unfold CSPClause.satVal CSPClause.evalPred
      rw [ite_true]
      rw [andPred_eq_true_iff]
      intro j
      have h0 := hx₀ j
      cases hCj : C j with
      | const b => simpa [hCj, CSPLiteral.eval] using h0
      | var i =>
          have hiV : i ∈ V := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, by simp [varOf, hCj]⟩
          simp [CSPLiteral.eval, hxa i hiV]
          simpa [hCj, CSPLiteral.eval] using h0
      | negVar i =>
          have hiV : i ∈ V := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, by simp [varOf, hCj]⟩
          simp [CSPLiteral.eval, hxa i hiV]
          simpa [hCj, CSPLiteral.eval] using h0
    have hagree_card : agree.card = 2 ^ (n - V.card) := by
      let freeVars := (Finset.univ : Finset (Fin n)) \ V
      let eqv : (freeVars → Bool) ≃ agree :=
        { toFun := fun g => ⟨fun i => if hi : i ∈ V then x₀ i else g ⟨i, Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ i, hi⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => by
              simp [hi]⟩⟩
          invFun := fun x i => x.1 i.1
          left_inv := fun g => by
            funext ⟨i, hi⟩
            have hnot : i ∉ V := (Finset.mem_sdiff.mp hi).2
            simp [hnot]
          right_inv := fun ⟨x, hx⟩ => by
            apply Subtype.ext; funext i
            have hxa := (Finset.mem_filter.mp hx).2
            by_cases hi : i ∈ V
            · simp [hi, hxa i hi]
            · simp [hi] }
      rw [← Fintype.card_coe, ← Fintype.card_congr eqv, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ V), Finset.card_univ,
        Fintype.card_fin]
    have hsum_ge : agree.card ≤ ∑ x : Fin n → Bool, C.satVal (andPred d) x := by
      calc agree.card
          = ∑ x ∈ agree, 1 := by simp
        _ = ∑ x ∈ agree, C.satVal (andPred d) x :=
            Finset.sum_congr rfl fun x hx => (hagree_sat x hx).symm
        _ ≤ ∑ x : Fin n → Bool, C.satVal (andPred d) x :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    calc 2 ^ n
        ≤ 2 ^ (d + (n - V.card)) := by
          apply Nat.pow_le_pow_right (by decide)
          have hVn : V.card ≤ n := (Finset.card_le_univ V).trans (by simp)
          omega
      _ = 2 ^ d * 2 ^ (n - V.card) := Nat.pow_add 2 d (n - V.card)
      _ = 2 ^ d * agree.card := by rw [hagree_card]
      _ ≤ 2 ^ d * ∑ x : Fin n → Bool, C.satVal (andPred d) x := Nat.mul_le_mul_left _ hsum_ge
  have htot : Ψ.length * 2 ^ n ≤ 2 ^ d * ∑ x : Fin n → Bool, cspAssignVal (andPred d) Ψ x := by
    have hswap : ∀ σ : List (CSPClause n d),
        (∀ C ∈ σ, 2 ^ n ≤ 2 ^ d * ∑ x : Fin n → Bool, C.satVal (andPred d) x) →
        σ.length * 2 ^ n ≤ 2 ^ d * ∑ x : Fin n → Bool, cspAssignVal (andPred d) σ x := by
      intro σ hσ
      induction σ with
      | nil => simp
      | cons C σ ih =>
          have hC := hσ C (List.mem_cons_self ..)
          have hrest := ih fun D hD => hσ D (List.mem_cons_of_mem C hD)
          simp only [List.length_cons, cspAssignVal_cons, Finset.sum_add_distrib]
          calc (σ.length + 1) * 2 ^ n
              = 2 ^ n + σ.length * 2 ^ n := by ring
            _ ≤ 2 ^ d * (∑ x : Fin n → Bool, C.satVal (andPred d) x) +
                2 ^ d * (∑ x : Fin n → Bool, cspAssignVal (andPred d) σ x) :=
              Nat.add_le_add hC hrest
            _ = 2 ^ d * ((∑ x : Fin n → Bool, C.satVal (andPred d) x) +
                ∑ x : Fin n → Bool, cspAssignVal (andPred d) σ x) := by ring
    exact hswap Ψ hclause
  have hmax : ∑ x : Fin n → Bool, cspAssignVal (andPred d) Ψ x ≤ 2 ^ n * MaxANDVal n d Ψ := by
    calc ∑ x : Fin n → Bool, cspAssignVal (andPred d) Ψ x
        ≤ ∑ _x : Fin n → Bool, MaxANDVal n d Ψ :=
          Finset.sum_le_sum fun x _ => cspAssignVal_le_MaxCSPVal (andPred d) Ψ x
      _ = 2 ^ n * MaxANDVal n d Ψ := by
          simp [Finset.sum_const, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hmul : Ψ.length * 2 ^ n ≤ (2 ^ d * MaxANDVal n d Ψ) * 2 ^ n := by
    calc Ψ.length * 2 ^ n
        ≤ 2 ^ d * (2 ^ n * MaxANDVal n d Ψ) :=
          le_trans htot (Nat.mul_le_mul_left _ hmax)
      _ = (2 ^ d * MaxANDVal n d Ψ) * 2 ^ n := by ring
  exact Nat.le_of_mul_le_mul_right hmul (Nat.two_pow_pos n)

/-- **Repaired `Corollary 6` — One-Sided Approximation Preservation (`[KPSY23-E2]`,
`kpsy23_corollary6_repaired_onesided_approx`):**
Let `Ψ` be any `Max-AND_n^d` instance (`d = deg(f) ≥ 1`), let `Ψ_sat` filter `Ψ` to satisfiable
clauses (`m_sat = |Ψ_sat|`), and let `Φ_sat = expandClauseStream Φ₀ Ψ_sat` under Theorem 4
(`w' > 0, w ≥ 0, α = w / w'`). Whenever `v'` is a one-sided `(1 - ε')`-approximation to
`Max-CSP_n^f(Φ_sat)` (`(1 - ε') · OPT_Φ ≤ v' ≤ OPT_Φ`, `ε' ≥ 0`), the repaired estimator
`v = (v' - w · m_sat) / w'` satisfies both one-sided bounds of Equation (2):
`(1 - (1 + α · 2^d) · ε') · MaxANDVal n d Ψ ≤ v ∧ v ≤ MaxANDVal n d Ψ`. -/
theorem kpsy23_corollary6_repaired_onesided_approx {k d n : ℕ}
    (f : (Fin k → Bool) → Bool) (Φ₀ : List (CSPClause d k)) {w' w : ℕ} (hw' : 0 < w')
    (hΦ₀ : ∀ y : Fin d → Bool,
      w' * (if andPred d y then 1 else 0) + w = cspAssignVal f Φ₀ y)
    (Ψ : List (CSPClause n d)) {ε' v' : ℝ} (hε' : 0 ≤ ε')
    (hlo : (1 - ε') * (MaxCSPVal f (expandClauseStream Φ₀ (Ψ.filter CSPClause.isAndSatisfiable)) : ℝ) ≤ v')
    (hhi : v' ≤ (MaxCSPVal f (expandClauseStream Φ₀ (Ψ.filter CSPClause.isAndSatisfiable)) : ℝ)) :
    let mSat := (Ψ.filter CSPClause.isAndSatisfiable).length
    let α : ℝ := (w : ℝ) / (w' : ℝ)
    let ε : ℝ := (1 + α * (2 : ℝ) ^ d) * ε'
    let v : ℝ := (v' - (w * mSat : ℝ)) / (w' : ℝ)
    (1 - ε) * (MaxANDVal n d Ψ : ℝ) ≤ v ∧ v ≤ (MaxANDVal n d Ψ : ℝ) := by
  intro mSat α ε v
  have hscale := expandClauseStream_MaxCSPVal_eq f Φ₀ hΦ₀ (Ψ.filter CSPClause.isAndSatisfiable)
  rw [filter_isAndSatisfiable_MaxANDVal] at hscale
  have hmsat_le : (mSat : ℝ) ≤ (2 : ℝ) ^ d * (MaxANDVal n d Ψ : ℝ) := by
    have hnat := satisfiable_MaxANDVal_ge_div_two_pow (Ψ.filter CSPClause.isAndSatisfiable)
      (fun C hC => (List.mem_filter.mp hC).2)
    rw [filter_isAndSatisfiable_MaxANDVal] at hnat
    exact_mod_cast hnat
  have hw'pos : (0 : ℝ) < (w' : ℝ) := Nat.cast_pos.mpr hw'
  have hw'ne : (w' : ℝ) ≠ 0 := ne_of_gt hw'pos
  have hoptPhi : (MaxCSPVal f (expandClauseStream Φ₀ (Ψ.filter CSPClause.isAndSatisfiable)) : ℝ) =
      (w' : ℝ) * (MaxANDVal n d Ψ : ℝ) + (w : ℝ) * (mSat : ℝ) := by
    exact_mod_cast hscale.symm
  rw [hoptPhi] at hlo hhi
  constructor
  · have hwnn : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
    have hαnn : 0 ≤ α := div_nonneg hwnn (le_of_lt hw'pos)
    have h1 : (1 - ε') * (MaxANDVal n d Ψ : ℝ) - ε' * α * (mSat : ℝ) ≤ v := by
      dsimp [v, α]
      rw [le_div_iff₀ hw'pos]
      have : ((1 - ε') * (MaxANDVal n d Ψ : ℝ) - ε' * ((w : ℝ) / (w' : ℝ)) * (mSat : ℝ)) * (w' : ℝ) =
          (1 - ε') * ((w' : ℝ) * (MaxANDVal n d Ψ : ℝ) + (w : ℝ) * (mSat : ℝ)) -
            (w : ℝ) * (mSat : ℝ) := by
        field_simp [hw'ne]
        ring
      linarith
    have h2 : ε' * α * (mSat : ℝ) ≤ ε' * α * ((2 : ℝ) ^ d * (MaxANDVal n d Ψ : ℝ)) :=
      mul_le_mul_of_nonneg_left hmsat_le (mul_nonneg hε' hαnn)
    have h3 : (1 - ε) * (MaxANDVal n d Ψ : ℝ) =
        (1 - ε') * (MaxANDVal n d Ψ : ℝ) - ε' * α * ((2 : ℝ) ^ d * (MaxANDVal n d Ψ : ℝ)) := by
      dsimp [ε]; ring
    linarith
  · dsimp [v]
    rw [div_le_iff₀ hw'pos]
    linarith

/-- Compile a `p`-pass randomized streaming `(1 - ε')`-approximator `A` for `Max-CSP_n^f` into a
`p`-pass randomized streaming `(1 - (1 + α · 2^d) ε')`-approximator for `Max-AND_n^d` using at most
`S + ⌈log₂(p · mBound + 1)⌉` bits of workspace (`Repaired Corollary 6`). -/
def compileApproxMaxANDStream {k d n S : ℕ}
    (Φ₀ : List (CSPClause d k)) (w' w p mBound : ℕ)
    (A : RandMultiPassStreamAlgo (CSPClause n k) ℕ S) :
    RandMultiPassStreamAlgo (CSPClause n d) ℚ (S + Nat.clog 2 (p * mBound + 1)) :=
  let cBits := Nat.clog 2 (p * mBound + 1)
  let pack (qA : Fin (2 ^ S)) (cnt : Fin (2 ^ cBits)) : Fin (2 ^ (S + cBits)) :=
    ⟨qA.1 * 2 ^ cBits + cnt.1, by
      rw [Nat.pow_add]
      have h1 := qA.2
      have h2 := cnt.2
      nlinarith [Nat.two_pow_pos cBits]⟩
  let unpackA (q : Fin (2 ^ (S + cBits))) : Fin (2 ^ S) :=
    ⟨q.1 / 2 ^ cBits, by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos cBits), ← Nat.pow_add]
      exact q.2⟩
  let unpackCnt (q : Fin (2 ^ (S + cBits))) : Fin (2 ^ cBits) :=
    ⟨q.1 % 2 ^ cBits, Nat.mod_lt _ (Nat.two_pow_pos cBits)⟩
  { seeds := A.seeds
    μ := A.μ
    μ_nonneg := A.μ_nonneg
    μ_sum := A.μ_sum
    algo := fun r =>
      { init := pack (A.algo r).init ⟨0, Nat.two_pow_pos cBits⟩
        step := fun q C =>
          if C.isAndSatisfiable then
            let qA' := (Φ₀.map fun C' => C'.subst C).foldl (A.algo r).step (unpackA q)
            let nextCnt := min ((unpackCnt q).1 + 1) (p * mBound)
            have hlt : nextCnt < 2 ^ cBits := by
              have hle : nextCnt ≤ p * mBound := Nat.min_le_right _ _
              have hpow : p * mBound + 1 ≤ 2 ^ cBits :=
                Nat.le_pow_clog (by decide : 1 < 2) (p * mBound + 1)
              omega
            pack qA' ⟨nextCnt, hlt⟩
          else q
        decode := fun q =>
          let v' := (A.algo r).decode (unpackA q)
          let mSat := (unpackCnt q).1 / p
          ((v' : ℚ) - (w * mSat : ℚ)) / (w' : ℚ) } }

/-- **End-to-End Streaming Correctness of `compileApproxMaxANDStream` (`Repaired Corollary 6`):**
If `A` solves one-sided `(1 - ε')`-approximate `Max-CSP_n^f` in `p ≥ 1` passes with probability at
least `2 / 3`, then `compileApproxMaxANDStream Φ₀ w' w p mBound A` solves one-sided
`(1 - (1 + (w / w') · 2^d) ε')`-approximate `Max-AND_n^d` in `p` passes on every stream `Ψ` of
length `≤ mBound` with probability at least `2 / 3` using `S + ⌈log₂(p · mBound + 1)⌉` bits. -/
theorem compileApproxMaxANDStream_solves {k d n S : ℕ}
    (f : (Fin k → Bool) → Bool) (Φ₀ : List (CSPClause d k)) {w' w p mBound : ℕ}
    (hw' : 0 < w') (hp : 1 ≤ p)
    (hΦ₀ : ∀ y : Fin d → Bool,
      w' * (if andPred d y then 1 else 0) + w = cspAssignVal f Φ₀ y)
    (A : RandMultiPassStreamAlgo (CSPClause n k) ℕ S) {ε' : ℝ} (hε' : 0 ≤ ε')
    (Ψ : List (CSPClause n d)) (hΨ : Ψ.length ≤ mBound)
    (hA : (2 / 3 : ℝ) ≤ ∑ r : Fin A.seeds,
      if (1 - ε') * (MaxCSPVal f (expandClauseStream Φ₀ (Ψ.filter CSPClause.isAndSatisfiable)) : ℝ) ≤
          ((A.algo r).evalPasses p (expandClauseStream Φ₀ (Ψ.filter CSPClause.isAndSatisfiable)) : ℝ) ∧
         (((A.algo r).evalPasses p (expandClauseStream Φ₀ (Ψ.filter CSPClause.isAndSatisfiable)) : ℝ) ≤
          (MaxCSPVal f (expandClauseStream Φ₀ (Ψ.filter CSPClause.isAndSatisfiable)) : ℝ))
      then A.μ r else 0) :
    let α : ℝ := (w : ℝ) / (w' : ℝ)
    let ε : ℝ := (1 + α * (2 : ℝ) ^ d) * ε'
    let B := compileApproxMaxANDStream Φ₀ w' w p mBound A
    (2 / 3 : ℝ) ≤ ∑ r : Fin B.seeds,
      if (1 - ε) * (MaxANDVal n d Ψ : ℝ) ≤ (((B.algo r).evalPasses p Ψ : ℚ) : ℝ) ∧
         ((((B.algo r).evalPasses p Ψ : ℚ) : ℝ) ≤ (MaxANDVal n d Ψ : ℝ))
      then B.μ r else 0 := by
  intro α ε B
  let cBits := Nat.clog 2 (p * mBound + 1)
  let pack (qA : Fin (2 ^ S)) (cnt : Fin (2 ^ cBits)) : Fin (2 ^ (S + cBits)) :=
    ⟨qA.1 * 2 ^ cBits + cnt.1, by
      rw [Nat.pow_add]; have h1 := qA.2; have h2 := cnt.2; nlinarith [Nat.two_pow_pos cBits]⟩
  have hunpackA : ∀ qA cnt, (pack qA cnt).1 / 2 ^ cBits = qA.1 := by
    intro qA cnt
    dsimp [pack]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos cBits),
      Nat.div_eq_of_lt cnt.2, zero_add]
  have hunpackC : ∀ qA cnt, (pack qA cnt).1 % 2 ^ cBits = cnt.1 := by
    intro qA cnt
    dsimp [pack]
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt cnt.2]
  have hsingle : ∀ (r : Fin A.seeds) (σ : List (CSPClause n d)) (qA : Fin (2 ^ S))
      (cnt : Fin (2 ^ cBits)),
      cnt.1 + (σ.filter CSPClause.isAndSatisfiable).length ≤ p * mBound →
      ∃ cnt' : Fin (2 ^ cBits),
        cnt'.1 = cnt.1 + (σ.filter CSPClause.isAndSatisfiable).length ∧
        (B.algo r).runPass (pack qA cnt) σ =
          pack ((A.algo r).runPass qA (expandClauseStream Φ₀ (σ.filter CSPClause.isAndSatisfiable)))
            cnt' := by
    intro r σ
    induction σ with
    | nil =>
        intro qA cnt _
        exact ⟨cnt, by simp, rfl⟩
    | cons C σ ih =>
        intro qA cnt hbd
        by_cases hC : C.isAndSatisfiable = true
        · simp only [List.filter_cons, hC, ↓reduceIte, List.length_cons] at hbd ⊢
          have hlt : min (cnt.1 + 1) (p * mBound) < 2 ^ cBits := by
            have hpow : p * mBound + 1 ≤ 2 ^ cBits :=
              Nat.le_pow_clog (by decide : 1 < 2) (p * mBound + 1)
            have hle := Nat.min_le_right (cnt.1 + 1) (p * mBound)
            omega
          let cnt1 : Fin (2 ^ cBits) := ⟨min (cnt.1 + 1) (p * mBound), hlt⟩
          have hcnt1 : cnt1.1 = cnt.1 + 1 := Nat.min_eq_left (by omega)
          let qA1 := (Φ₀.map fun C' => C'.subst C).foldl (A.algo r).step qA
          have hstep : (B.algo r).step (pack qA cnt) C = pack qA1 cnt1 := by
            dsimp [B, compileApproxMaxANDStream]
            rw [ite_true hC]
            have hua : (⟨(pack qA cnt).1 / 2 ^ cBits, by
                rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos cBits), ← Nat.pow_add]
                exact (pack qA cnt).2⟩ : Fin (2 ^ S)) = qA := Fin.ext (hunpackA qA cnt)
            apply Fin.ext
            dsimp [pack, qA1, cnt1]
            rw [hua, hunpackC qA cnt]
          obtain ⟨cnt', hce, hrun⟩ := ih qA1 cnt1 (by omega)
          refine ⟨cnt', by omega, ?_⟩
          simp only [MultiPassStreamAlgo.runPass, List.foldl_cons] at hrun ⊢
          rw [hstep, hrun]
          simp [expandClauseStream, List.flatMap_cons, List.foldl_append, qA1]
        · have hCf : C.isAndSatisfiable = false := Bool.eq_false_iff.mpr hC
          simp only [List.filter_cons, hCf, Bool.false_eq_true, ↓reduceIte] at hbd ⊢
          have hstep : (B.algo r).step (pack qA cnt) C = pack qA cnt := by
            dsimp [B, compileApproxMaxANDStream]
            rw [ite_false hC]
          obtain ⟨cnt', hce, hrun⟩ := ih qA cnt hbd
          refine ⟨cnt', hce, ?_⟩
          simp only [MultiPassStreamAlgo.runPass, List.foldl_cons] at hrun ⊢
          rw [hstep, hrun]
  let mSat := (Ψ.filter CSPClause.isAndSatisfiable).length
  have hmSat_le : mSat ≤ mBound := le_trans (List.length_filter_le _ _) hΨ
  have hmulti : ∀ (r : Fin A.seeds) (t : ℕ), t ≤ p →
      ∃ cnt : Fin (2 ^ cBits),
        cnt.1 = t * mSat ∧
        (B.algo r).runPassesFrom Ψ t (B.algo r).init =
          pack ((A.algo r).runPassesFrom (expandClauseStream Φ₀ (Ψ.filter CSPClause.isAndSatisfiable))
            t (A.algo r).init) cnt := by
    intro r t
    induction t with
    | zero =>
        intro _
        exact ⟨⟨0, Nat.two_pow_pos cBits⟩, by simp, rfl⟩
    | succ t ih =>
        intro htp
        obtain ⟨cnt, hce, hrun⟩ := ih (Nat.le_of_succ_le htp)
        rw [MultiPassStreamAlgo.runPassesFrom_succ_right, hrun,
          MultiPassStreamAlgo.runPassesFrom_succ_right]
        have hbd : cnt.1 + mSat ≤ p * mBound := by
          rw [hce]
          calc t * mSat + mSat = (t + 1) * mSat := by ring
            _ ≤ p * mBound := Nat.mul_le_mul htp hmSat_le
        obtain ⟨cnt', hce', hpass⟩ := hsingle r Ψ _ cnt hbd
        refine ⟨cnt', ?_, hpass⟩
        rw [hce', hce]; ring
  have heval : ∀ r : Fin A.seeds,
      (((B.algo r).evalPasses p Ψ : ℚ) : ℝ) =
        (((A.algo r).evalPasses p (expandClauseStream Φ₀ (Ψ.filter CSPClause.isAndSatisfiable)) : ℝ) -
          (w * mSat : ℝ)) / (w' : ℝ) := by
    intro r
    obtain ⟨cnt, hce, hrun⟩ := hmulti r p (le_refl p)
    unfold MultiPassStreamAlgo.evalPasses
    rw [hrun]
    dsimp [B, compileApproxMaxANDStream]
    have hA_eq : (⟨(pack ((A.algo r).runPassesFrom
        (expandClauseStream Φ₀ (Ψ.filter CSPClause.isAndSatisfiable)) p (A.algo r).init) cnt).1 /
        2 ^ cBits, by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos cBits), ← Nat.pow_add]
          exact (pack _ cnt).2⟩ : Fin (2 ^ S)) =
        (A.algo r).runPassesFrom (expandClauseStream Φ₀ (Ψ.filter CSPClause.isAndSatisfiable))
          p (A.algo r).init := by
      apply Fin.ext; exact hunpackA _ _
    rw [hA_eq, hunpackC, hce, Nat.mul_div_right mSat hp]
    push_cast
    rfl
  refine le_trans hA (Finset.sum_le_sum fun r _ => ?_)
  by_cases h1 :
      (1 - ε') * (MaxCSPVal f (expandClauseStream Φ₀ (Ψ.filter CSPClause.isAndSatisfiable)) : ℝ) ≤
        ((A.algo r).evalPasses p (expandClauseStream Φ₀ (Ψ.filter CSPClause.isAndSatisfiable)) : ℝ) ∧
      (((A.algo r).evalPasses p (expandClauseStream Φ₀ (Ψ.filter CSPClause.isAndSatisfiable)) : ℝ) ≤
        (MaxCSPVal f (expandClauseStream Φ₀ (Ψ.filter CSPClause.isAndSatisfiable)) : ℝ))
  · have h2 : (1 - ε) * (MaxANDVal n d Ψ : ℝ) ≤ (((B.algo r).evalPasses p Ψ : ℚ) : ℝ) ∧
        ((((B.algo r).evalPasses p Ψ : ℚ) : ℝ) ≤ (MaxANDVal n d Ψ : ℝ)) := by
      rw [heval r]
      exact kpsy23_corollary6_repaired_onesided_approx f Φ₀ hw' hΦ₀ Ψ hε' h1.1 h1.2
    rw [ite_true h1, ite_true h2]
    exact le_refl _
  · rw [ite_false h1]
    split_ifs
    · exact A.μ_nonneg r
    · exact le_refl 0

end PNP.KPSY23DegreeAndNonnegReductionCore
