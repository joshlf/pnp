/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.LovaszSchrijverPSDCore
import PNP.LiftAndProjectGrandAtlas
import PNP.CuttingPlanesRealInterpolationCore
import PNP.BrokenMosquitoScreenRealLB

/-!
# DAG-Like Lovász–Schrijver (`LS₀`, `LS`, `LS₊`), Split-Cut Proofs, & `PHP_n` Separations

This module formalizes DAG-like proof systems over exact rational linear inequalities `aᵀ x ≥ b`
(`QLineq n`) across three nested lift-and-project levels:

1. **Dash Split-Cut & `LS₀` Branch-and-Cut DAG Proofs (`LS0SplitDAGProof`, `PureLS0DAGProof`):**
   - Sequential DAG derivations from CNF clauses and `{0, 1}` box axioms closed under non-negative
     addition (`add`), scaling (`scale`), Chvátal–Gomory integer division (`cgDiv`), single-variable
     Lovász–Schrijver `N₀` branching cuts `(1 - x_v) · p₀ + x_v · p₁` (`branchVar`), and general
     integer split disjunctions `(πᵀ x ≤ π₀) ∨ (πᵀ x ≥ π₀ + 1)` (`splitCut`).
   - Isolates pure `LS₀` (`PureLS0DAGProof`: omitting `cgDiv` and general `splitCut`).
   - Proves unconditional soundness (`ls0SplitDAGProof_sound`), polynomial embeddings
     `DAGRes ≤_p Pure-LS₀ ≤_p LS₀+Split` (`dagRes_embeds_in_pureLS0DAG`,
     `cp_embeds_in_ls0SplitDAG`), and an explicit `O(n³)` pure `LS₀` refutation of `phpCNF n`
     (`php_pureLS0DAG_poly_size`).

2. **Full Matrix-Cut `LS` & Semidefinite `LS₊` DAG Proofs (`LSDAGProof`, `LSPlusDAGProof`):**
   - Each derived linear line `target : QLineq n` is justified from prior linear lines by a
     certificate of non-negative linear combinations (`linTerms`), literal-lifted products
     `c · l · p_i` modulo `x_v² = x_v` (`liftTerms`), and — in `LSPlusDAGProof` — rational
     sum-of-squares PSD matrix cuts `c · q²` (`sqTerms`, including direct `LDLTFactorization`
     compilation via `ldltSqTerms`), checked by decidable multilinear equivalence (`equivBool`).
   - Restricting `sqTerms = []` gives `LSDAGProof`, yielding immediate embedding `LS ≤_p LS₊`
     (`lsDAG_embeds_in_lsPlusDAG`), `Pure-LS₀ ≤_p LS` (`pureLS0DAG_embeds_in_lsDAG`), and
     linear-size compilation of `LSPlusDAGProof` into `LovaszSchrijverPSDCore.LSPlusCNFProof`
     (`lsPlusDAG_to_lsPlusCNF`).

3. **`1`-Round `O(n³)` `LS₊` DAG Refutation of `PHP_n` (`php_lsPlusDAG_poly_size`):**
   - Compiles the Grigoriev–Hirsch–Pasechnik `1`-round semidefinite hole cut directly into `n`
     `matrixCut` steps, giving an `LSPlusDAGProof (phpCNF n)` with `O(n³)` total DAG weight.

## Literature Context

- László Lovász and Alexander Schrijver (1991), *Cones of matrices and set-functions and 0–1
  optimization*, SIAM J. Optim. 1(2), 166–190.
- Jan Krajíček (1997), *Interpolation theorems, lower bounds for proof systems, and independence
  results for bounded arithmetic*, J. Symbolic Logic 62(2), 457–486.
- Pavel Pudlák (1997), *Lower bounds for resolution and cutting plane proofs and monotone
  computations*, J. Symbolic Logic 62(3), 981–998.
- Pavel Pudlák (1999), *On the complexity of propositional calculus*, in *Sets and Proofs*,
  London Math. Soc. Lecture Note Ser. 258, Cambridge University Press, pp. 197–218.
- Sanjeeb Dash (2002 / 2005), *Exponential lower bounds on the lengths of some classes of
  branch-and-cut proofs*, IPCO 2002 / Math. Oper. Res. 30(3), 678–700, 2005,
  `doi:10.1287/moor.1050.0151`.
- Sanjeeb Dash (2010), *On the complexity of cutting-plane proofs using split cuts*, Oper. Res.
  Lett. 38(2), 109–114.
- Dima Grigoriev, Edward A. Hirsch, and Dmitrii V. Pasechnik (2002), *Complexity of
  semi-algebraic proofs*, Moscow Math. J. 2(4), 647–679.
- Mateus de Oliveira Oliveira and Pavel Pudlák (2019), *Representations of monotone Boolean
  functions by linear programs*, Comput. Complex.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.LSAndLSPlusDAGProofCore

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.OptimalProofSystems
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP (PSimulates cnfSize)
open PNP.SheraliAdamsCore
open PNP.SumOfSquaresCoreAndDuality
open PNP.SoSAndSheraliAdamsAtlas (qmlPoly_equiv_of_forall_eval qmlBool)
open PNP.ChvatalGomoryRankCore (PolySystem InUnitCube FracSol IntSol cpHoldsQ cpLhsQ
  assignToRat cpHoldsQ_assignToRat_iff cnfToPolySystem cnfToPolySystem_intSol_iff
  cnf_unsat_iff_no_intSol)
open PNP.LovaszSchrijverPSDCore
open PNP.LSPlusProtectionAndPHPLowerBound (IsRatSOSPSD LDLTFactorization ldlt_quadForm_eq
  bilinForm quadForm)
open PNP.CliqueCardinalityLSPlusSeparation (listOrderedPairs mem_listOrderedPairs_of_pairwise
  listOrderedPairs_length_le pairwise_lt_finRange)
open PNP.PudlakRealMonotoneCore (canonClauseIneq cp_p_simulates_dagRes clauseIsTaut
  clauseHasPos clauseHasNeg)
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons)

/-! ## Section 1: Exact Rational Linear Inequalities (`QLineq`) & Multilinear Bridges -/

/-- Exact rational sum over a list. -/
def qSum {α : Type} (xs : List α) (f : α → ℚ) : ℚ :=
  xs.foldr (fun x acc => f x + acc) 0

private theorem qSum_nil {α : Type} (f : α → ℚ) : qSum [] f = 0 := rfl

private theorem qSum_cons {α : Type} (x : α) (xs : List α) (f : α → ℚ) :
    qSum (x :: xs) f = f x + qSum xs f := rfl

private theorem qSum_eq_ratSum {α : Type} (xs : List α) (f : α → ℚ) :
    qSum xs f = ratSum xs f := by
  induction xs with
  | nil => rfl
  | cons x rest ih => rw [qSum_cons, ratSum_cons, ih]

private theorem qSum_congr {α : Type} {xs : List α} {f g : α → ℚ}
    (h : ∀ x ∈ xs, f x = g x) : qSum xs f = qSum xs g := by
  rw [qSum_eq_ratSum, qSum_eq_ratSum]
  exact ratSum_congr h

private theorem qSum_add {α : Type} (xs : List α) (f g : α → ℚ) :
    qSum xs (fun x => f x + g x) = qSum xs f + qSum xs g := by
  rw [qSum_eq_ratSum, qSum_eq_ratSum, qSum_eq_ratSum]
  exact ratSum_add xs f g

private theorem qSum_mul_left {α : Type} (c : ℚ) (xs : List α) (f : α → ℚ) :
    qSum xs (fun x => c * f x) = c * qSum xs f := by
  rw [qSum_eq_ratSum, qSum_eq_ratSum]
  exact ratSum_mul_left c xs f

private theorem qSum_zero_of_all {α : Type} {xs : List α} {f : α → ℚ}
    (h : ∀ x ∈ xs, f x = 0) : qSum xs f = 0 := by
  rw [qSum_eq_ratSum]
  exact ratSum_zero_of_all h

private theorem qSum_ite_eq_of_nodup {α : Type} [DecidableEq α]
    {xs : List α} (hnd : xs.Nodup) {u : α} (hm : u ∈ xs) (g : α → ℚ) :
    qSum xs (fun v => if v = u then g v else 0) = g u := by
  induction xs with
  | nil => cases hm
  | cons y ys ih =>
      obtain ⟨hyn, hys⟩ := List.nodup_cons.mp hnd
      rw [qSum_cons]
      rcases List.mem_cons.mp hm with rfl | hmy
      · have hz : qSum ys (fun v => if v = u then g v else 0) = 0 :=
          qSum_zero_of_all fun w hw => by have hne : w ≠ u := fun e => hyn (e ▸ hw); simp [hne]
        rw [hz, add_zero]; simp
      · have hne : y ≠ u := fun e => hyn (e ▸ hmy)
        simp [hne, ih hys hmy]

private theorem qSum_intCast {α : Type} (xs : List α) (f : α → Int) :
    qSum xs (fun x => (f x : ℚ)) = ((intSum xs f : Int) : ℚ) := by
  induction xs with
  | nil => simp [qSum, intSum_nil]
  | cons x rest ih => rw [qSum_cons, intSum_cons, Int.cast_add, ih]

private theorem qSum_image_eq {α β : Type} [DecidableEq α] [DecidableEq β]
    (L : List β) (hL : L.Nodup) (f : α → β) (hf : ∀ x y, f x = f y → x = y)
    (xs : List α) (hxs : xs.Nodup) (hsub : ∀ x ∈ xs, f x ∈ L) (g : β → ℚ) :
    qSum L (fun v => if v ∈ xs.map f then g v else 0) = qSum xs (fun x => g (f x)) := by
  induction xs with
  | nil => exact qSum_zero_of_all fun v _ => rfl
  | cons x rest ih =>
      obtain ⟨hxnin, hrest⟩ := List.nodup_cons.mp hxs
      have hxnin_map : f x ∉ rest.map f := by
        intro hm
        obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hm
        exact hxnin ((hf y x hyx) ▸ hy)
      have hsplit : qSum L (fun v => if v ∈ (x :: rest).map f then g v else 0) =
          qSum L (fun v => (if v = f x then g v else 0) +
            (if v ∈ rest.map f then g v else 0)) := by
        refine qSum_congr fun v _ => ?_
        by_cases hvx : v = f x
        · subst hvx; simp [List.map_cons, List.mem_cons, hxnin_map]
        · simp [List.map_cons, List.mem_cons, hvx]
      rw [hsplit, qSum_add, qSum_ite_eq_of_nodup hL (hsub x List.mem_cons_self),
        ih hrest (fun y hy => hsub y (List.mem_cons_of_mem x hy)), qSum_cons]

private theorem intSum_ite_eq_of_nodup {α : Type} [DecidableEq α]
    {xs : List α} (hnd : xs.Nodup) {u : α} (hm : u ∈ xs) (g : α → Int) :
    intSum xs (fun v => if v = u then g v else 0) = g u := by
  have hq : ((intSum xs (fun v => if v = u then g v else 0) : Int) : ℚ) = ((g u : Int) : ℚ) := by
    rw [← qSum_intCast]
    have hcon : qSum xs (fun v => ((if v = u then g v else 0 : Int) : ℚ)) =
        qSum xs (fun v => if v = u then (g v : ℚ) else 0) :=
      qSum_congr fun v _ => by split_ifs <;> rfl
    rw [hcon, qSum_ite_eq_of_nodup hnd hm]
  exact Int.cast_injective hq

/-- Linear inequality `∑_{v : Fin n} coeffs v * x_v ≥ rhs` over exact rationals `ℚ`. -/
structure QLineq (n : Nat) where
  -- Linear coefficient vector over `Fin n`.
  coeffs : Fin n → ℚ
  -- Right-hand-side lower bound threshold.
  rhs : ℚ

/-- Extensionality for `QLineq`. -/
@[ext] theorem QLineq.ext {n : Nat} {l₁ l₂ : QLineq n}
    (hc : ∀ v, l₁.coeffs v = l₂.coeffs v) (hr : l₁.rhs = l₂.rhs) : l₁ = l₂ := by
  cases l₁; cases l₂; congr 1; exact funext hc

/-- Zero linear inequality `0 ≥ 0`. -/
def QLineq.zero (n : Nat) : QLineq n := ⟨fun _ => 0, 0⟩

/-- Constant tautology inequality `0 ≥ -1` (`1 ≥ 0`). -/
def QLineq.one (n : Nat) : QLineq n := ⟨fun _ => 0, -1⟩

/-- Non-negativity box axiom `x_v ≥ 0`. -/
def QLineq.varNonneg {n : Nat} (v : Fin n) : QLineq n :=
  ⟨fun w => if w = v then 1 else 0, 0⟩

/-- Upper-bound box axiom `-x_v ≥ -1` (`1 - x_v ≥ 0`). -/
def QLineq.varUpper {n : Nat} (v : Fin n) : QLineq n :=
  ⟨fun w => if w = v then -1 else 0, -1⟩

/-- Pointwise addition of two linear inequalities `l₁ + l₂`. -/
def QLineq.add {n : Nat} (l₁ l₂ : QLineq n) : QLineq n :=
  ⟨fun v => l₁.coeffs v + l₂.coeffs v, l₁.rhs + l₂.rhs⟩

/-- Non-negative rational scaling `c · l`. -/
def QLineq.scale {n : Nat} (c : ℚ) (l : QLineq n) : QLineq n :=
  ⟨fun v => c * l.coeffs v, c * l.rhs⟩

/-- Add a single-variable coefficient shift and RHS shift to a linear inequality. -/
def QLineq.addVarTerm {n : Nat} (v : Fin n) (c rhsOff : ℚ) (l : QLineq n) : QLineq n :=
  ⟨fun w => l.coeffs w + (if w = v then c else 0), l.rhs + rhsOff⟩

/-- Add a scaled integer vector `c · π` and RHS shift to a linear inequality. -/
def QLineq.addIntLin {n : Nat} (π : Fin n → Int) (c rhsOff : ℚ) (l : QLineq n) : QLineq n :=
  ⟨fun w => l.coeffs w + c * (π w : ℚ), l.rhs + rhsOff⟩

/-- Decidable syntactic equality check between two `QLineq n`. -/
def QLineq.beq {n : Nat} (l₁ l₂ : QLineq n) : Bool :=
  (List.finRange n).all (fun v => decide (l₁.coeffs v = l₂.coeffs v)) && decide (l₁.rhs = l₂.rhs)

/-- Soundness and completeness of `QLineq.beq`. -/
theorem QLineq.beq_iff {n : Nat} {l₁ l₂ : QLineq n} : l₁.beq l₂ = true ↔ l₁ = l₂ := by
  dsimp only [QLineq.beq]
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq]
  constructor
  · rintro ⟨hc, hr⟩
    cases l₁; cases l₂
    simp only [QLineq.mk.injEq]
    exact ⟨funext hc, hr⟩
  · intro h; subst h; exact ⟨fun _ => rfl, rfl⟩

/-- Evaluate the linear left-hand side `∑_v l.coeffs v * x_v` at `x : Fin n → ℚ`. -/
def QLineq.evalLHS {n : Nat} (l : QLineq n) (x : Fin n → ℚ) : ℚ :=
  qSum (List.finRange n) (fun v => l.coeffs v * x v)

/-- Evaluate the linear left-hand side at a Boolean assignment `a : Assignment n`. -/
def QLineq.evalBool {n : Nat} (l : QLineq n) (a : Assignment n) : ℚ :=
  qSum (List.finRange n) (fun v => if a v then l.coeffs v else 0)

/-- Satisfaction of `l : QLineq n` at fractional point `x : Fin n → ℚ`. -/
def QLineq.Holds {n : Nat} (l : QLineq n) (x : Fin n → ℚ) : Prop :=
  l.rhs ≤ l.evalLHS x

/-- Satisfaction of `l : QLineq n` at Boolean assignment `a : Assignment n`. -/
def QLineq.HoldsBool {n : Nat} (l : QLineq n) (a : Assignment n) : Prop :=
  l.rhs ≤ l.evalBool a

/-- Convert a `QLineq n` into an `AffineForm n` representing `evalLHS x - rhs`. -/
def QLineq.toAffineForm {n : Nat} (l : QLineq n) : AffineForm n :=
  ⟨-l.rhs, l.coeffs⟩

/-- Convert a `QLineq n` into a degree-`≤ 1` multilinear polynomial `QMLPoly n`. -/
def QLineq.toQMLPoly {n : Nat} (l : QLineq n) : QMLPoly n :=
  l.toAffineForm.toQMLPoly

/-- Lift an integer Cutting Planes inequality `CPLineq n` into `QLineq n`. -/
def QLineq.ofCPLineq {n : Nat} (l : CPLineq n) : QLineq n :=
  ⟨fun v => (l.coeffs v : ℚ), (l.rhs : ℚ)⟩

/-- Convert a propositional clause `c : Clause n` into its canonical rational linear inequality. -/
def QLineq.ofClause {n : Nat} (c : Clause n) : QLineq n :=
  QLineq.ofCPLineq (clauseToCPLineq c)

/-- Test whether `l : QLineq n` is a syntactic contradiction `0ᵀ x ≥ d` with `d > 0`. -/
def QLineq.isContradiction {n : Nat} (l : QLineq n) : Bool :=
  (List.finRange n).all (fun v => decide (l.coeffs v = 0)) && decide (0 < l.rhs)

/-- Check that every coordinate coefficient of `l` is an integer multiple of `d : Nat`. -/
def QLineq.isIntMultiple {n : Nat} (d : Nat) (l : QLineq n) : Bool :=
  decide (0 < d) &&
    (List.finRange n).all
      (fun v => decide (((⌊l.coeffs v / (d : ℚ)⌋ : Int) : ℚ) = l.coeffs v / (d : ℚ)))

/-- Chvátal–Gomory division step `l.coeffs / d ≥ ⌈l.rhs / d⌉`. -/
def QLineq.cgDiv {n : Nat} (d : Nat) (l : QLineq n) : QLineq n :=
  ⟨fun v => ((⌊l.coeffs v / (d : ℚ)⌋ : Int) : ℚ), ((⌈l.rhs / (d : ℚ)⌉ : Int) : ℚ)⟩

/-- Boolean evaluation matches `evalLHS` on `{0, 1}`-cast assignments. -/
theorem QLineq.evalBool_eq_evalLHS {n : Nat} (l : QLineq n) (a : Assignment n) :
    l.evalBool a = l.evalLHS (fun v => if a v then 1 else 0) := by
  dsimp only [QLineq.evalBool, QLineq.evalLHS]
  refine qSum_congr fun v _ => ?_
  cases a v <;> simp

/-- Evaluating `l.toAffineForm` on `a` equals `l.evalBool a - l.rhs`. -/
theorem QLineq.toAffineForm_evalQ {n : Nat} (l : QLineq n) (a : Assignment n) :
    l.toAffineForm.evalQ a = l.evalBool a - l.rhs := by
  dsimp only [QLineq.toAffineForm, AffineForm.evalQ, QLineq.evalBool]
  rw [← qSum_eq_ratSum]
  ring

/-- Evaluating `l.toQMLPoly` on `a` equals `l.evalBool a - l.rhs`. -/
theorem QLineq.toQMLPoly_evalQ {n : Nat} (l : QLineq n) (a : Assignment n) :
    l.toQMLPoly.evalQ a = l.evalBool a - l.rhs := by
  dsimp only [QLineq.toQMLPoly]
  rw [AffineForm.toQMLPoly_evalQ, l.toAffineForm_evalQ]

/-- `l.toQMLPoly` has syntactic degree at most `1`. -/
theorem QLineq.toQMLPoly_maxDeg_le {n : Nat} (l : QLineq n) : l.toQMLPoly.maxDeg ≤ 1 :=
  l.toAffineForm.toQMLPoly_maxDeg_le

/-- `l.HoldsBool a` iff `0 ≤ l.toQMLPoly.evalQ a`. -/
theorem QLineq.holdsBool_iff_evalQ {n : Nat} (l : QLineq n) (a : Assignment n) :
    l.HoldsBool a ↔ 0 ≤ l.toQMLPoly.evalQ a := by
  rw [QLineq.HoldsBool, l.toQMLPoly_evalQ]
  constructor <;> intro h <;> linarith

/-- Evaluating `l₁.add l₂` on `a` sums `l₁.evalBool a` and `l₂.evalBool a`. -/
theorem QLineq.add_evalBool {n : Nat} (l₁ l₂ : QLineq n) (a : Assignment n) :
    (l₁.add l₂).evalBool a = l₁.evalBool a + l₂.evalBool a := by
  dsimp only [QLineq.add, QLineq.evalBool]
  rw [← qSum_add]
  exact qSum_congr fun v _ => by cases a v <;> simp

/-- Evaluating `l.scale c` on `a` scales `l.evalBool a` by `c`. -/
theorem QLineq.scale_evalBool {n : Nat} (c : ℚ) (l : QLineq n) (a : Assignment n) :
    (l.scale c).evalBool a = c * l.evalBool a := by
  dsimp only [QLineq.scale, QLineq.evalBool]
  rw [← qSum_mul_left]
  exact qSum_congr fun v _ => by cases a v <;> simp

/-- Evaluating `l.addVarTerm v c r` on `a`. -/
theorem QLineq.addVarTerm_evalBool {n : Nat} (v : Fin n) (c r : ℚ) (l : QLineq n)
    (a : Assignment n) :
    (l.addVarTerm v c r).evalBool a = l.evalBool a + (if a v then c else 0) := by
  dsimp only [QLineq.addVarTerm, QLineq.evalBool]
  have h1 : qSum (List.finRange n) (fun w => if a w then l.coeffs w + (if w = v then c else 0) else 0) =
      qSum (List.finRange n) (fun w => (if a w then l.coeffs w else 0) +
        (if w = v then (if a w then c else 0) else 0)) := by
    refine qSum_congr fun w _ => ?_
    cases a w <;> split_ifs <;> simp
  rw [h1, qSum_add]
  congr 1
  have hgen : ∀ (xs : List (Fin n)), xs.Nodup → v ∈ xs →
      qSum xs (fun w => if w = v then (if a w then c else 0) else 0) = if a v then c else 0 := by
    intro xs hnd hm
    induction xs with
    | nil => cases hm
    | cons y ys ih =>
        obtain ⟨hyn, hys⟩ := List.nodup_cons.mp hnd
        rw [qSum_cons]
        rcases List.mem_cons.mp hm with rfl | hmy
        · have hz : qSum ys (fun w => if w = v then (if a w then c else 0) else 0) = 0 :=
            qSum_zero_of_all fun w hw => by have hne : w ≠ v := fun e => hyn (e ▸ hw); simp [hne]
          rw [hz, add_zero]; simp
        · have hne : y ≠ v := fun e => hyn (e ▸ hmy)
          simp [hne, ih hys hmy]
  exact hgen (List.finRange n) (List.nodup_finRange n) (List.mem_finRange v)

/-- Evaluating `l.addIntLin π c r` on `a`. -/
theorem QLineq.addIntLin_evalBool {n : Nat} (π : Fin n → Int) (c r : ℚ) (l : QLineq n)
    (a : Assignment n) :
    (l.addIntLin π c r).evalBool a =
      l.evalBool a + c * ((intSum (List.finRange n) (fun w => if a w then π w else 0) : Int) : ℚ) := by
  dsimp only [QLineq.addIntLin, QLineq.evalBool]
  have h1 : qSum (List.finRange n) (fun w => if a w then l.coeffs w + c * (π w : ℚ) else 0) =
      qSum (List.finRange n) (fun w => (if a w then l.coeffs w else 0) +
        c * (if a w then (π w : ℚ) else 0)) := by
    refine qSum_congr fun w _ => ?_
    cases a w <;> simp
  rw [h1, qSum_add, qSum_mul_left]
  congr 2
  rw [← qSum_intCast]
  exact qSum_congr fun w _ => by cases a w <;> simp

/-- Equivalence `QLineq.ofCPLineq l` vs integer `CPLineq.eval`. -/
theorem QLineq.ofCPLineq_holdsBool_iff {n : Nat} (l : CPLineq n) (a : Assignment n) :
    (QLineq.ofCPLineq l).HoldsBool a ↔ l.eval a = true := by
  rw [CPLineq.eval_eq_true_iff, QLineq.HoldsBool, QLineq.evalBool, QLineq.ofCPLineq]
  have hsum : qSum (List.finRange n) (fun v => if a v then (l.coeffs v : ℚ) else 0) =
      ((intSum (List.finRange n) (fun v => if a v then l.coeffs v else 0) : Int) : ℚ) := by
    rw [← qSum_intCast]
    exact qSum_congr fun v _ => by cases a v <;> simp
  rw [hsum]
  change (l.rhs : ℚ) ≤ (l.lhs a : ℚ) ↔ l.rhs ≤ l.lhs a
  exact Int.cast_le

/-- Soundness of `QLineq.ofClause c`: every satisfying assignment makes `(QLineq.ofClause c).HoldsBool a`. -/
theorem QLineq.ofClause_holdsBool {n : Nat} (c : Clause n) (a : Assignment n) :
    c.eval a = true → (QLineq.ofClause c).HoldsBool a := by
  intro hc
  rw [QLineq.ofClause, QLineq.ofCPLineq_holdsBool_iff]
  exact clauseToCPLineq_sound c a hc

/-- `QLineq.ofClause c` is multilinearly equivalent to `QMLPoly.ofClause c`. -/
theorem QLineq.ofClause_toQMLPoly_equiv {n : Nat} (c : Clause n) :
    (QLineq.ofClause c).toQMLPoly.Equiv (QMLPoly.ofClause c) := by
  refine qmlPoly_equiv_of_forall_eval fun a => ?_
  rw [QLineq.toQMLPoly_evalQ, QLineq.ofClause, QLineq.ofCPLineq, QLineq.evalBool]
  rw [QMLPoly.ofClause, PNP.SumOfSquaresCoreAndDuality.QMLPoly.evalQ_ofMLPoly, clausePoly_eval_eq]
  have h1 : qSum (List.finRange n) (fun v => if a v then ((clauseToCPLineq c).coeffs v : ℚ) else 0) =
      ((intSum (List.finRange n) (fun v => if a v then (clauseToCPLineq c).coeffs v else 0) : Int) : ℚ) := by
    rw [← qSum_intCast]
    exact qSum_congr fun v _ => by cases a v <;> simp
  have hcp : intSum (List.finRange n) (fun v => if a v then (clauseToCPLineq c).coeffs v else 0) +
      intSum c (fun l => if l.sign then (0 : Int) else 1) =
      intSum c (fun l => if l.eval a then (1 : Int) else 0) := by
    change (clauseToCPLineq c).lhs a + intSum c (fun l => if l.sign then (0 : Int) else 1) =
      intSum c (fun l => if l.eval a then (1 : Int) else 0)
    have heq : (clauseToCPLineq c).lhs a =
        intSum c (fun l => if a l.var then (if l.sign then (1 : Int) else -1) else 0) := by
      dsimp only [CPLineq.lhs, clauseToCPLineq]
      have hsplit : intSum (List.finRange n)
          (fun i => if a i then intSum c
            (fun l => if l.var == i then (if l.sign then (1 : Int) else -1) else 0) else 0) =
          intSum (List.finRange n) (fun i =>
            intSum c (fun l => if a i then
              (if l.var == i then (if l.sign then (1 : Int) else -1) else 0) else 0)) := by
        refine PNP.ThresholdAndNaturalProofsFrontier.intSum_congr fun i _ => ?_
        cases a i
        · have h0 : intSum c (fun _ => (0 : Int)) = 0 := by
            rw [PNP.ThresholdAndNaturalProofsFrontier.intSum_const, Int.mul_zero]
          exact h0.symm
        · rfl
      rw [hsplit, PNP.ThresholdAndNaturalProofsFrontier.intSum_comm]
      refine PNP.ThresholdAndNaturalProofsFrontier.intSum_congr fun l _ => ?_
      have hgen : ∀ (xs : List (Fin n)), xs.Nodup → l.var ∈ xs →
          intSum xs (fun i => if a i then
            (if l.var == i then (if l.sign then (1 : Int) else -1) else 0) else 0) =
          if a l.var then (if l.sign then (1 : Int) else -1) else 0 := by
        intro xs hnd hm
        induction xs with
        | nil => cases hm
        | cons y ys ih =>
            obtain ⟨hyn, hys⟩ := List.nodup_cons.mp hnd
            rw [intSum_cons]
            rcases List.mem_cons.mp hm with rfl | hmy
            · have hz : intSum ys (fun i => if a i then
                  (if l.var == i then (if l.sign then (1 : Int) else -1) else 0) else 0) = 0 := by
                clear ih hm hnd hys
                induction ys with
                | nil => rfl
                | cons u us ihu =>
                    rw [intSum_cons]
                    have hu_nin : u ≠ l.var := fun e => hyn (e ▸ List.mem_cons_self)
                    have hbf : (l.var == u) = false := decide_eq_false (Ne.symm hu_nin)
                    have hu0 : (if a u then
                        (if l.var == u then (if l.sign then (1 : Int) else -1) else 0) else 0) = 0 := by
                      cases a u <;> simp [hbf]
                    rw [hu0, Int.zero_add]
                    exact ihu (fun hmem => hyn (List.mem_cons_of_mem _ hmem))
              rw [hz, Int.add_zero]
              have hbs : (l.var == l.var) = true := decide_eq_true rfl
              simp [hbs]
            · have hne : y ≠ l.var := fun e => hyn (e ▸ hmy)
              have hbf : (l.var == y) = false := decide_eq_false (Ne.symm hne)
              have hy0 : (if a y then
                  (if l.var == y then (if l.sign then (1 : Int) else -1) else 0) else 0) = 0 := by
                cases a y <;> simp [hbf]
              rw [hy0, Int.zero_add, ih hys hmy]
      exact hgen (List.finRange n) (List.nodup_finRange n) (List.mem_finRange _)
    rw [heq, ← PNP.ThresholdAndNaturalProofsFrontier.intSum_add]
    refine PNP.ThresholdAndNaturalProofsFrontier.intSum_congr fun l _ => ?_
    rcases hv : a l.var with _ | _ <;> rcases hs : l.sign with _ | _ <;>
      simp only [Lit.eval, hv, hs, ↓reduceIte, Bool.false_eq_true] <;> rfl
  rw [h1]
  have hi : intSum (List.finRange n) (fun v => if a v then (clauseToCPLineq c).coeffs v else 0) -
      (clauseToCPLineq c).rhs =
      intSum c (fun l => if l.eval a then (1 : Int) else 0) - 1 := by
    have hrhs : (clauseToCPLineq c).rhs = 1 - intSum c (fun l => if l.sign then (0 : Int) else 1) := rfl
    omega
  have hcast : ((intSum (List.finRange n) (fun v => if a v then (clauseToCPLineq c).coeffs v else 0) : Int) : ℚ) -
      ((clauseToCPLineq c).rhs : ℚ) =
      ((intSum c (fun l => if l.eval a then (1 : Int) else 0) - 1 : Int) : ℚ) := by
    rw [← Int.cast_sub, hi]
  rw [hcast]

/-! ## Section 2: Dash `LS₀` + Split-Cut DAG Proofs (`LS0SplitDAGProof`, `PureLS0DAGProof`) -/

/-- A single inference step in a DAG-like Lovász–Schrijver `N₀` / Split-Cut / Cutting Planes
refutation over exact rational linear inequalities `QLineq n`. -/
inductive LS0SplitDAGStep (n : Nat) where
  -- Introduce the linear inequality of CNF clause `c ∈ cnf`.
  | axiomClause (c : Clause n)
  -- Introduce the non-negativity axiom `x_v ≥ 0`.
  | axiomNonneg (v : Fin n)
  -- Introduce the upper-bound axiom `1 - x_v ≥ 0`.
  | axiomUpper (v : Fin n)
  -- Introduce the tautology `1 ≥ 0` (`0 ≥ -1`).
  | axiomOne
  -- Add two prior linear inequalities `i` and `j`.
  | add (i j : Nat)
  -- Scale prior linear inequality `i` by a non-negative rational scalar `c ≥ 0`.
  | scale (c : ℚ) (i : Nat)
  -- Divide prior integer-multiple linear inequality `i` by positive `d : Nat` with ceiling RHS.
  | cgDiv (d : Nat) (i : Nat)
  -- Lovász–Schrijver `N₀` single-variable branching cut on `x_v ∈ {0, 1}`:
  -- combines `line_{i₀} = target + α · x_v` and `line_{i₁} = target + β · (1 - x_v)` (`α, β ≥ 0`).
  | branchVar (v : Fin n) (i₀ i₁ : Nat) (α β : ℚ) (target : QLineq n)
  -- General integer split cut on `(πᵀ x ≤ π₀) ∨ (πᵀ x ≥ π₀ + 1)` (`α, β > 0`):
  -- combines `line_{i₀} = target + α · (πᵀ x - π₀)` and `line_{i₁} = target + β · (π₀ + 1 - πᵀ x)`.
  | splitCut (π : Fin n → Int) (π₀ : Int) (i₀ i₁ : Nat) (α β : ℚ) (target : QLineq n)

/-- Flag identifying pure `LS₀` (`N₀` without CG division or general integer split cuts). -/
def LS0SplitDAGStep.isPureLS0 {n : Nat} : LS0SplitDAGStep n → Bool
  | .cgDiv _ _ => false
  | .splitCut _ _ _ _ _ _ _ => false
  | _ => true

/-- Compute the `QLineq n` line derived by an `LS0SplitDAGStep`. -/
def LS0SplitDAGStep.ineq {n : Nat} (prev : List (QLineq n)) : LS0SplitDAGStep n → QLineq n
  | .axiomClause c => QLineq.ofClause c
  | .axiomNonneg v => QLineq.varNonneg v
  | .axiomUpper v => QLineq.varUpper v
  | .axiomOne => QLineq.one n
  | .add i j => (prev.getD i (.zero n)).add (prev.getD j (.zero n))
  | .scale c i => (prev.getD i (.zero n)).scale c
  | .cgDiv d i => (prev.getD i (.zero n)).cgDiv d
  | .branchVar _ _ _ _ _ target => target
  | .splitCut _ _ _ _ _ _ target => target

/-- Computable local validity check for an `LS0SplitDAGStep`. -/
def LS0SplitDAGStep.isValid {n : Nat} (cnf : CNF n) (prev : List (QLineq n)) :
    LS0SplitDAGStep n → Bool
  | .axiomClause c => decide (c ∈ cnf)
  | .axiomNonneg _ => true
  | .axiomUpper _ => true
  | .axiomOne => true
  | .add i j => decide (i < prev.length) && decide (j < prev.length)
  | .scale c i => decide (i < prev.length) && decide (0 ≤ c)
  | .cgDiv d i => decide (i < prev.length) && (prev.getD i (.zero n)).isIntMultiple d
  | .branchVar v i₀ i₁ α β target =>
      decide (i₀ < prev.length) && decide (i₁ < prev.length) &&
      decide (0 ≤ α) && decide (0 ≤ β) &&
      (prev.getD i₀ (.zero n)).beq (target.addVarTerm v α 0) &&
      (prev.getD i₁ (.zero n)).beq (target.addVarTerm v (-β) (-β))
  | .splitCut π π₀ i₀ i₁ α β target =>
      decide (i₀ < prev.length) && decide (i₁ < prev.length) &&
      decide (0 < α) && decide (0 < β) &&
      (prev.getD i₀ (.zero n)).beq (target.addIntLin π α (α * (π₀ : ℚ))) &&
      (prev.getD i₁ (.zero n)).beq (target.addIntLin π (-β) (-β * ((π₀ + 1 : Int) : ℚ)))

/-- Execute a list of `LS0SplitDAGStep`s sequentially, accumulating derived `QLineq n` lines. -/
def ls0SplitRun {n : Nat} (prev : List (QLineq n)) : List (LS0SplitDAGStep n) → List (QLineq n)
  | [] => prev
  | s :: ss => ls0SplitRun (prev ++ [s.ineq prev]) ss

/-- Sequential validity checker for `LS0SplitDAGStep` derivations. -/
def ls0SplitStepsValid {n : Nat} (cnf : CNF n) (prev : List (QLineq n)) :
    List (LS0SplitDAGStep n) → Bool
  | [] => true
  | s :: ss => s.isValid cnf prev && ls0SplitStepsValid cnf (prev ++ [s.ineq prev]) ss

/-- Length of `ls0SplitRun prev ss` equals `prev.length + ss.length`. -/
theorem ls0SplitRun_length {n : Nat} (prev : List (QLineq n)) (ss : List (LS0SplitDAGStep n)) :
    (ls0SplitRun prev ss).length = prev.length + ss.length := by
  induction ss generalizing prev with
  | nil => exact (Nat.add_zero _).symm
  | cons s ss ih => rw [ls0SplitRun, ih, List.length_append, List.length_singleton, List.length_cons]; omega

/-- Prefix preservation of `ls0SplitRun` under `getD`. -/
theorem ls0SplitRun_prefix_getD {n : Nat} (prev : List (QLineq n)) (ss : List (LS0SplitDAGStep n))
    {i : Nat} (hi : i < prev.length) :
    (ls0SplitRun prev ss).getD i (.zero n) = prev.getD i (.zero n) := by
  induction ss generalizing prev with
  | nil => rfl
  | cons s ss ih =>
      have hi' : i < (prev ++ [s.ineq prev]).length := by
        rw [List.length_append, List.length_singleton]; omega
      rw [ls0SplitRun, ih _ hi']
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- Concatenation compatibility of `ls0SplitRun`. -/
theorem ls0SplitRun_append {n : Nat} (prev : List (QLineq n)) (s₁ s₂ : List (LS0SplitDAGStep n)) :
    ls0SplitRun prev (s₁ ++ s₂) = ls0SplitRun (ls0SplitRun prev s₁) s₂ := by
  induction s₁ generalizing prev with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, ls0SplitRun, ih]

/-- Concatenation compatibility of `ls0SplitStepsValid`. -/
theorem ls0SplitStepsValid_append {n : Nat} (cnf : CNF n) (prev : List (QLineq n))
    (s₁ s₂ : List (LS0SplitDAGStep n)) :
    ls0SplitStepsValid cnf prev (s₁ ++ s₂) =
      (ls0SplitStepsValid cnf prev s₁ && ls0SplitStepsValid cnf (ls0SplitRun prev s₁) s₂) := by
  induction s₁ generalizing prev with
  | nil => simp [ls0SplitStepsValid, ls0SplitRun]
  | cons s ss ih => simp only [List.cons_append, ls0SplitStepsValid, ls0SplitRun, ih, Bool.and_assoc]

/-- `ls0SplitRun` on a singleton step appends `s.ineq prev`. -/
theorem ls0SplitRun_singleton {n : Nat} (prev : List (QLineq n)) (s : LS0SplitDAGStep n) :
    ls0SplitRun prev [s] = prev ++ [s.ineq prev] := rfl

/-- `ls0SplitStepsValid` on a singleton step reduces to `s.isValid cnf prev`. -/
theorem ls0SplitStepsValid_singleton {n : Nat} (cnf : CNF n) (prev : List (QLineq n))
    (s : LS0SplitDAGStep n) :
    ls0SplitStepsValid cnf prev [s] = s.isValid cnf prev := by
  simp [ls0SplitStepsValid]

/-- Appending a single step preserves `ls0SplitStepsValid`. -/
theorem ls0SplitStepsValid_append_singleton {n : Nat} (cnf : CNF n) (prev : List (QLineq n))
    (ss : List (LS0SplitDAGStep n)) (s : LS0SplitDAGStep n) :
    ls0SplitStepsValid cnf prev (ss ++ [s]) =
      (ls0SplitStepsValid cnf prev ss && s.isValid cnf (ls0SplitRun prev ss)) := by
  rw [ls0SplitStepsValid_append, ls0SplitStepsValid_singleton]

/-- Looking up the appended step at `prev.length + ss.length` yields `s.ineq (ls0SplitRun prev ss)`. -/
theorem ls0SplitRun_append_singleton_getD {n : Nat} (prev : List (QLineq n))
    (ss : List (LS0SplitDAGStep n)) (s : LS0SplitDAGStep n) :
    (ls0SplitRun prev (ss ++ [s])).getD (prev.length + ss.length) (.zero n) =
      s.ineq (ls0SplitRun prev ss) := by
  rw [ls0SplitRun_append, ls0SplitRun_singleton, ← ls0SplitRun_length prev ss]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

/-- DAG refutation in Dash's `LS₀` + Split-Cut + Cutting Planes proof system (`LS0SplitDAGProof`). -/
structure LS0SplitDAGProof {n : Nat} (cnf : CNF n) where
  -- Sequence of derivation steps.
  steps : List (LS0SplitDAGStep n)
  -- Validity check for `steps`.
  valid : ls0SplitStepsValid cnf [] steps = true
  -- Non-emptiness of `steps`.
  nonempty : steps ≠ []
  -- Final derived line is a syntactic contradiction `0ᵀ x ≥ d` (`d > 0`).
  last_contra : ((ls0SplitRun [] steps).getD (steps.length - 1) (.zero n)).isContradiction = true

/-- Step count (DAG size) of an `LS0SplitDAGProof`. -/
def LS0SplitDAGProof.size {n : Nat} {cnf : CNF n} (π : LS0SplitDAGProof cnf) : Nat :=
  π.steps.length

/-- Pure Lovász–Schrijver `N₀` (`LS₀`) DAG refutation (only conic combinations, `{0, 1}` box axioms,
and single-variable `N₀` branching `branchVar`, with zero CG divisions or general split cuts). -/
structure PureLS0DAGProof {n : Nat} (cnf : CNF n) extends LS0SplitDAGProof cnf where
  -- Every step uses only pure `LS₀` rules.
  pure_ls0 : steps.all LS0SplitDAGStep.isPureLS0 = true

private theorem ls0SplitStep_sound {n : Nat} {cnf : CNF n} {prev : List (QLineq n)}
    {s : LS0SplitDAGStep n} (hs : s.isValid cnf prev = true) {a : Assignment n}
    (ha : cnf.eval a = true)
    (hprev : ∀ i < prev.length, (prev.getD i (.zero n)).HoldsBool a) :
    (s.ineq prev).HoldsBool a := by
  cases s with
  | axiomClause c =>
      have hc : c ∈ cnf := of_decide_eq_true hs
      exact QLineq.ofClause_holdsBool c a ((CNF.eval_eq_true_iff cnf a).mp ha c hc)
  | axiomNonneg v =>
      dsimp only [LS0SplitDAGStep.ineq, QLineq.HoldsBool, QLineq.evalBool, QLineq.varNonneg]
      have hgen : ∀ (xs : List (Fin n)),
          0 ≤ qSum xs (fun w => if a w then (if w = v then (1 : ℚ) else 0) else 0) := by
        intro xs
        induction xs with
        | nil => simp [qSum_nil]
        | cons y ys ih =>
            rw [qSum_cons]
            refine add_nonneg ?_ ih
            cases a y <;> split_ifs <;> norm_num
      exact hgen (List.finRange n)
  | axiomUpper v =>
      dsimp only [LS0SplitDAGStep.ineq, QLineq.HoldsBool, QLineq.evalBool, QLineq.varUpper]
      have hsub : qSum (List.finRange n) (fun w => if a w then (if w = v then (-1 : ℚ) else 0) else 0) =
          if a v then -1 else 0 := by
        have hcon : qSum (List.finRange n) (fun w => if a w then (if w = v then (-1 : ℚ) else 0) else 0) =
            qSum (List.finRange n) (fun w => if w = v then (if a w then (-1 : ℚ) else 0) else 0) :=
          qSum_congr fun w _ => by cases a w <;> split_ifs <;> rfl
        rw [hcon, qSum_ite_eq_of_nodup (List.nodup_finRange n) (List.mem_finRange v)]
      rw [hsub]
      cases a v <;> norm_num
  | axiomOne =>
      dsimp only [LS0SplitDAGStep.ineq, QLineq.HoldsBool, QLineq.evalBool, QLineq.one]
      have hz : qSum (List.finRange n) (fun w => if a w then (0 : ℚ) else 0) = 0 :=
        qSum_zero_of_all fun w _ => by cases a w <;> rfl
      rw [hz]; norm_num
  | add i j =>
      simp only [LS0SplitDAGStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
      dsimp only [LS0SplitDAGStep.ineq, QLineq.HoldsBool]
      rw [QLineq.add_evalBool]
      exact add_le_add (hprev i hs.1) (hprev j hs.2)
  | scale c i =>
      simp only [LS0SplitDAGStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
      dsimp only [LS0SplitDAGStep.ineq, QLineq.HoldsBool]
      rw [QLineq.scale_evalBool]
      exact mul_le_mul_of_nonneg_left (hprev i hs.1) hs.2
  | cgDiv d i =>
      simp only [LS0SplitDAGStep.isValid, QLineq.isIntMultiple, Bool.and_eq_true, decide_eq_true_eq,
        List.all_eq_true, List.mem_finRange, true_implies] at hs
      have hi : i < prev.length := hs.1
      have hd : 0 < d := hs.2.1
      have hdiv : ∀ v : Fin n,
          ((⌊(prev.getD i (.zero n)).coeffs v / (d : ℚ)⌋ : Int) : ℚ) =
            (prev.getD i (.zero n)).coeffs v / (d : ℚ) := hs.2.2
      let l := prev.getD i (.zero n)
      have hl : l.rhs ≤ l.evalBool a := hprev i hi
      let k : Int := intSum (List.finRange n) (fun v => if a v then ⌊l.coeffs v / (d : ℚ)⌋ else 0)
      have hd_pos : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd
      have hd_ne : (d : ℚ) ≠ 0 := ne_of_gt hd_pos
      have hmul : l.evalBool a = (d : ℚ) * (k : ℚ) := by
        dsimp only [l, QLineq.evalBool, k]
        rw [← qSum_intCast, ← qSum_mul_left]
        refine qSum_congr fun v _ => ?_
        cases a v
        · simp
        · simp only [↓reduceIte]
          rw [hdiv v]
          field_simp [hd_ne]
      have hle_k : l.rhs / (d : ℚ) ≤ (k : ℚ) := (div_le_iff₀ hd_pos).mpr (by rw [hmul] at hl; linarith)
      have hceil : ((⌈l.rhs / (d : ℚ)⌉ : Int) : ℚ) ≤ (k : ℚ) := Int.cast_le.mpr (Int.ceil_le.mpr hle_k)
      dsimp only [LS0SplitDAGStep.ineq, QLineq.HoldsBool, QLineq.cgDiv, QLineq.evalBool]
      have heval : qSum (List.finRange n) (fun v => if a v then ((⌊l.coeffs v / (d : ℚ)⌋ : Int) : ℚ) else 0) =
          (k : ℚ) := by
        dsimp only [k]; rw [← qSum_intCast]
        exact qSum_congr fun v _ => by cases a v <;> simp
      rw [heval]
      exact hceil
  | branchVar v i₀ i₁ α β target =>
      simp only [LS0SplitDAGStep.isValid, Bool.and_eq_true, decide_eq_true_eq, QLineq.beq_iff] at hs
      obtain ⟨⟨⟨⟨⟨hi₀, hi₁⟩, _⟩, _⟩, h0⟩, h1⟩ := hs
      dsimp only [LS0SplitDAGStep.ineq, QLineq.HoldsBool]
      cases hav : a v
      · have hp0 := hprev i₀ hi₀
        rw [h0, QLineq.HoldsBool, QLineq.addVarTerm_evalBool, hav] at hp0
        simp only [QLineq.addVarTerm, Bool.false_eq_true, ↓reduceIte, add_zero] at hp0
        exact hp0
      · have hp1 := hprev i₁ hi₁
        rw [h1, QLineq.HoldsBool, QLineq.addVarTerm_evalBool, hav] at hp1
        simp only [QLineq.addVarTerm, ↓reduceIte] at hp1
        linarith
  | splitCut π π₀ i₀ i₁ α β target =>
      simp only [LS0SplitDAGStep.isValid, Bool.and_eq_true, decide_eq_true_eq, QLineq.beq_iff] at hs
      obtain ⟨⟨⟨⟨⟨hi₀, hi₁⟩, hα⟩, hβ⟩, h0⟩, h1⟩ := hs
      dsimp only [LS0SplitDAGStep.ineq, QLineq.HoldsBool]
      let piVal : Int := intSum (List.finRange n) (fun w => if a w then π w else 0)
      by_cases hle : piVal ≤ π₀
      · have hp0 := hprev i₀ hi₀
        rw [h0, QLineq.HoldsBool, QLineq.addIntLin_evalBool] at hp0
        dsimp only [QLineq.addIntLin] at hp0
        have hdiff : ((piVal : Int) : ℚ) - (π₀ : ℚ) ≤ 0 := by
          have : (piVal : ℚ) ≤ (π₀ : ℚ) := Int.cast_le.mpr hle
          linarith
        have hterm : α * (((piVal : Int) : ℚ) - (π₀ : ℚ)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (le_of_lt hα) hdiff
        linarith
      · have hge : π₀ + 1 ≤ piVal := by omega
        have hp1 := hprev i₁ hi₁
        rw [h1, QLineq.HoldsBool, QLineq.addIntLin_evalBool] at hp1
        dsimp only [QLineq.addIntLin] at hp1
        have hdiff : (((π₀ + 1 : Int) : ℚ) - (piVal : ℚ)) ≤ 0 := by
          have : ((π₀ + 1 : Int) : ℚ) ≤ (piVal : ℚ) := Int.cast_le.mpr hge
          linarith
        have hterm : β * (((π₀ + 1 : Int) : ℚ) - (piVal : ℚ)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (le_of_lt hβ) hdiff
        linarith

private theorem ls0SplitSteps_sound_inv {n : Nat} (cnf : CNF n) (steps : List (LS0SplitDAGStep n)) :
    ∀ (prev : List (QLineq n)) (a : Assignment n),
      cnf.eval a = true →
      ls0SplitStepsValid cnf prev steps = true →
      (∀ i < prev.length, (prev.getD i (.zero n)).HoldsBool a) →
      ∀ i < (ls0SplitRun prev steps).length,
        ((ls0SplitRun prev steps).getD i (.zero n)).HoldsBool a := by
  induction steps with
  | nil => intro prev _ _ _ hprev i hi; exact hprev i hi
  | cons s ss ih =>
      intro prev a ha hv hprev i hi
      simp only [ls0SplitStepsValid, Bool.and_eq_true] at hv
      refine ih (prev ++ [s.ineq prev]) a ha hv.2 (fun k hk => ?_) i hi
      rw [List.length_append, List.length_singleton] at hk
      by_cases hlt : k < prev.length
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
        exact hprev k hlt
      · have heq : k = prev.length := by omega
        subst heq
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        exact ls0SplitStep_sound hv.1 ha hprev

/-- **Unconditional Soundness of `LS0SplitDAGProof`:**
Every CNF admitting an `LS0SplitDAGProof` (and hence every `PureLS0DAGProof`) is unsatisfiable. -/
theorem ls0SplitDAGProof_sound {n : Nat} {cnf : CNF n} (π : LS0SplitDAGProof cnf) :
    cnf.Unsatisfiable := by
  intro a
  cases ha : cnf.eval a with
  | false => rfl
  | true =>
      exfalso
      have hinv := ls0SplitSteps_sound_inv cnf π.steps [] a ha π.valid
        (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
      have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
      have hlt : π.steps.length - 1 < (ls0SplitRun [] π.steps).length := by
        rw [ls0SplitRun_length, List.length_nil, Nat.zero_add]
        exact Nat.sub_lt hpos Nat.one_pos
      have hholds := hinv (π.steps.length - 1) hlt
      have hcon := π.last_contra
      dsimp only [QLineq.isContradiction] at hcon
      rw [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcon
      have hcon1 : ∀ v : Fin n,
          ((ls0SplitRun [] π.steps).getD (π.steps.length - 1) (.zero n)).coeffs v = 0 :=
        fun v => of_decide_eq_true (hcon.1 v (List.mem_finRange v))
      have heval0 : ((ls0SplitRun [] π.steps).getD (π.steps.length - 1) (.zero n)).evalBool a = 0 := by
        dsimp only [QLineq.evalBool]
        refine qSum_zero_of_all fun v _ => ?_
        rw [hcon1 v]
        cases a v <;> rfl
      dsimp only [QLineq.HoldsBool] at hholds
      rw [heval0] at hholds
      linarith [hcon.2]

/-- Dash `LS₀ + Split + CP` packaged as a `CNFProofSystem` (size = `π.size`). -/
def ls0SplitDAGSystem : CNFProofSystem where
  Proof := fun cnf => LS0SplitDAGProof cnf
  size := fun π => π.size
  sound := fun π => ls0SplitDAGProof_sound π

/-- Pure `LS₀` (`N₀`) packaged as a `CNFProofSystem` (size = `π.size`). -/
def pureLS0DAGSystem : CNFProofSystem where
  Proof := fun cnf => PureLS0DAGProof cnf
  size := fun π => π.size
  sound := fun π => ls0SplitDAGProof_sound π.toLS0SplitDAGProof

/-! ## Section 3: Polynomial Embeddings (`CP`, `DAGRes`, `Pure-LS₀`) & `O(n³)` `Pure-LS₀` `PHP` -/

private theorem ceilDiv_eq_rat_ceil (b : Int) {d : Nat} (hd : 0 < d) :
    ((ceilDiv b d : Int) : ℚ) = ((⌈(b : ℚ) / (d : ℚ)⌉ : Int) : ℚ) := by
  have hdZ : (0 : Int) < (d : Int) := Int.natCast_pos.mpr hd
  have hdiv := Int.mul_ediv_add_emod (-b) (d : Int)
  have h0 : 0 ≤ (-b) % (d : Int) := Int.emod_nonneg (-b) (ne_of_gt hdZ)
  have hlt : (-b) % (d : Int) < (d : Int) := Int.emod_lt_of_pos (-b) hdZ
  let q : Int := -((-b) / (d : Int))
  have hq_def : ceilDiv b d = q := rfl
  have hlow : (d : Int) * (q - 1) < b := by
    have : (d : Int) * ((-b) / (d : Int)) + (-b) % (d : Int) = -b := hdiv
    have hq_eq : (-b) / (d : Int) = -q := by dsimp only [q]; omega
    rw [hq_eq] at this
    have : b = (d : Int) * q - (-b) % (d : Int) := by linarith
    nlinarith
  have hhigh : b ≤ (d : Int) * q := by
    have : (d : Int) * ((-b) / (d : Int)) + (-b) % (d : Int) = -b := hdiv
    have hq_eq : (-b) / (d : Int) = -q := by dsimp only [q]; omega
    rw [hq_eq] at this
    linarith
  have hdQ : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd
  have hlowQ : ((q - 1 : Int) : ℚ) < (b : ℚ) / (d : ℚ) := by
    rw [lt_div_iff₀ hdQ]
    have h1 : ((q - 1 : Int) : ℚ) * (d : ℚ) < (b : ℚ) := by exact_mod_cast (by linarith : (q - 1) * (d : Int) < b)
    exact h1
  have hhighQ : (b : ℚ) / (d : ℚ) ≤ (q : ℚ) := by
    rw [div_le_iff₀ hdQ]
    exact_mod_cast (by linarith : b ≤ q * (d : Int))
  have hc_le : ⌈(b : ℚ) / (d : ℚ)⌉ ≤ q := Int.ceil_le.mpr hhighQ
  have hc_gt : q - 1 < ⌈(b : ℚ) / (d : ℚ)⌉ := by
    by_contra hle
    have hle' : ⌈(b : ℚ) / (d : ℚ)⌉ ≤ q - 1 := Int.not_lt.mp hle
    have hleQ : (⌈(b : ℚ) / (d : ℚ)⌉ : ℚ) ≤ ((q - 1 : Int) : ℚ) := Int.cast_le.mpr hle'
    have hle_b := Int.le_ceil ((b : ℚ) / (d : ℚ))
    linarith
  have heq : ⌈(b : ℚ) / (d : ℚ)⌉ = q := by omega
  rw [hq_def, heq]

private theorem int_ediv_rat_floor (a : Int) {d : Nat} (hd : 0 < d) (hmod : a % (d : Int) = 0) :
    ((⌊(a : ℚ) / (d : ℚ)⌋ : Int) : ℚ) = (a : ℚ) / (d : ℚ) ∧
      ((a / (d : Int) : Int) : ℚ) = ((⌊(a : ℚ) / (d : ℚ)⌋ : Int) : ℚ) := by
  have hdQ : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd
  have hd_ne : (d : ℚ) ≠ 0 := ne_of_gt hdQ
  have hdiv := Int.mul_ediv_add_emod a (d : Int)
  rw [hmod, Int.add_zero] at hdiv
  have ha : (a : ℚ) = (d : ℚ) * ((a / (d : Int) : Int) : ℚ) := by exact_mod_cast hdiv.symm
  have hq : (a : ℚ) / (d : ℚ) = ((a / (d : Int) : Int) : ℚ) := by
    rw [ha, mul_div_cancel_left₀ _ hd_ne]
  rw [hq, Int.floor_intCast]
  exact ⟨rfl, rfl⟩

/-- Translate a Cutting Planes step `CPStep n` into an `LS0SplitDAGStep n` (preserving line count). -/
def cpStepToLS0Split {n : Nat} : CPStep n → LS0SplitDAGStep n
  | .axiomNonneg v => .axiomNonneg v
  | .axiomUpper v => .axiomUpper v
  | .axiomClause c => .axiomClause c
  | .add i j => .add i j
  | .scale k i => .scale (k : ℚ) i
  | .div d i => .cgDiv d i

private theorem cpStepToLS0Split_ineq {n : Nat} {cnf : CNF n}
    (prevCP : List (CPLineq n)) (s : CPStep n) (hs : s.isValid cnf prevCP = true) :
    (cpStepToLS0Split s).ineq (prevCP.map QLineq.ofCPLineq) =
      QLineq.ofCPLineq (s.ineq prevCP) := by
  cases s with
  | axiomNonneg v =>
      dsimp only [cpStepToLS0Split, LS0SplitDAGStep.ineq, QLineq.varNonneg, CPStep.ineq, QLineq.ofCPLineq]
      congr 1; funext w
      by_cases hw : w = v <;> simp [hw]
  | axiomUpper v =>
      dsimp only [cpStepToLS0Split, LS0SplitDAGStep.ineq, QLineq.varUpper, CPStep.ineq, QLineq.ofCPLineq]
      congr 1; funext w
      by_cases hw : w = v <;> simp [hw]
  | axiomClause c => rfl
  | add i j =>
      simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
      dsimp only [cpStepToLS0Split, LS0SplitDAGStep.ineq, CPStep.ineq]
      have hgi : (prevCP.map QLineq.ofCPLineq).getD i (.zero n) =
          QLineq.ofCPLineq (prevCP.getD i (.zero n)) := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases prevCP[i]? <;> rfl
      have hgj : (prevCP.map QLineq.ofCPLineq).getD j (.zero n) =
          QLineq.ofCPLineq (prevCP.getD j (.zero n)) := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases prevCP[j]? <;> rfl
      rw [hgi, hgj]
      dsimp only [QLineq.add, CPLineq.add, QLineq.ofCPLineq]
      congr 1
      · funext v; simp [Int.cast_add]
      · simp [Int.cast_add]
  | scale k i =>
      dsimp only [cpStepToLS0Split, LS0SplitDAGStep.ineq, CPStep.ineq]
      have hgi : (prevCP.map QLineq.ofCPLineq).getD i (.zero n) =
          QLineq.ofCPLineq (prevCP.getD i (.zero n)) := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases prevCP[i]? <;> rfl
      rw [hgi]
      dsimp only [QLineq.scale, CPLineq.scale, QLineq.ofCPLineq]
      congr 1
      · funext v; simp [Int.cast_mul, Int.cast_natCast]
      · simp [Int.cast_mul, Int.cast_natCast]
  | div d i =>
      simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        List.mem_finRange, true_implies, beq_iff_eq] at hs
      have hd : 0 < d := hs.1.2
      have hmod : ∀ v : Fin n, (prevCP.getD i (.zero n)).coeffs v % (d : Int) = 0 := hs.2
      dsimp only [cpStepToLS0Split, LS0SplitDAGStep.ineq, CPStep.ineq]
      have hgi : (prevCP.map QLineq.ofCPLineq).getD i (.zero n) =
          QLineq.ofCPLineq (prevCP.getD i (.zero n)) := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases prevCP[i]? <;> rfl
      rw [hgi]
      dsimp only [QLineq.cgDiv, CPLineq.div, QLineq.ofCPLineq]
      congr 1
      · funext v
        exact (int_ediv_rat_floor ((prevCP.getD i (.zero n)).coeffs v) hd (hmod v)).2.symm
      · exact (ceilDiv_eq_rat_ceil (prevCP.getD i (.zero n)).rhs hd).symm

private theorem cpStepToLS0Split_valid {n : Nat} {cnf : CNF n}
    (prevCP : List (CPLineq n)) (s : CPStep n) (hs : s.isValid cnf prevCP = true) :
    (cpStepToLS0Split s).isValid cnf (prevCP.map QLineq.ofCPLineq) = true := by
  cases s with
  | axiomNonneg v => rfl
  | axiomUpper v => rfl
  | axiomClause c => exact hs
  | add i j =>
      simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
      simp only [cpStepToLS0Split, LS0SplitDAGStep.isValid, Bool.and_eq_true, decide_eq_true_eq,
        List.length_map]
      exact hs
  | scale k i =>
      simp only [CPStep.isValid, decide_eq_true_eq] at hs
      simp only [cpStepToLS0Split, LS0SplitDAGStep.isValid, Bool.and_eq_true, decide_eq_true_eq,
        List.length_map]
      exact ⟨hs, Nat.cast_nonneg k⟩
  | div d i =>
      simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        List.mem_finRange, true_implies, beq_iff_eq] at hs
      simp only [cpStepToLS0Split, LS0SplitDAGStep.isValid, QLineq.isIntMultiple,
        Bool.and_eq_true, decide_eq_true_eq, List.length_map, List.all_eq_true,
        List.mem_finRange, true_implies]
      refine ⟨hs.1.1, hs.1.2, fun v => ?_⟩
      have hgi : (prevCP.map QLineq.ofCPLineq).getD i (.zero n) =
          QLineq.ofCPLineq (prevCP.getD i (.zero n)) := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases prevCP[i]? <;> rfl
      rw [hgi]
      exact (int_ediv_rat_floor ((prevCP.getD i (.zero n)).coeffs v) hs.1.2 (hs.2 v)).1

private theorem cp_to_ls0Split_inv {n : Nat} {cnf : CNF n} (ss : List (CPStep n)) :
    ∀ (prevCP : List (CPLineq n)),
      cpStepsValid cnf prevCP ss = true →
      ls0SplitStepsValid cnf (prevCP.map QLineq.ofCPLineq) (ss.map cpStepToLS0Split) = true ∧
        ls0SplitRun (prevCP.map QLineq.ofCPLineq) (ss.map cpStepToLS0Split) =
          (cpRun prevCP ss).map QLineq.ofCPLineq := by
  induction ss with
  | nil => intro prevCP _; exact ⟨rfl, rfl⟩
  | cons s rest ih =>
      intro prevCP hv
      have hv' : s.isValid cnf prevCP = true ∧ cpStepsValid cnf (prevCP ++ [s.ineq prevCP]) rest = true := by
        change (s.isValid cnf prevCP && cpStepsValid cnf (prevCP ++ [s.ineq prevCP]) rest) = true at hv
        exact Bool.and_eq_true _ _ |>.mp hv
      have hs1 := cpStepToLS0Split_valid prevCP s hv'.1
      have hineq := cpStepToLS0Split_ineq prevCP s hv'.1
      have hih := ih (prevCP ++ [s.ineq prevCP]) hv'.2
      have hmap : (prevCP ++ [s.ineq prevCP]).map QLineq.ofCPLineq =
          prevCP.map QLineq.ofCPLineq ++ [(cpStepToLS0Split s).ineq (prevCP.map QLineq.ofCPLineq)] := by
        rw [List.map_append, List.map_singleton, hineq]
      refine ⟨?_, ?_⟩
      · change ls0SplitStepsValid cnf (prevCP.map QLineq.ofCPLineq)
            (cpStepToLS0Split s :: rest.map cpStepToLS0Split) = true
        rw [ls0SplitStepsValid, hs1, Bool.true_and, ← hmap]
        exact hih.1
      · change ls0SplitRun (prevCP.map QLineq.ofCPLineq)
            (cpStepToLS0Split s :: rest.map cpStepToLS0Split) = _
        rw [ls0SplitRun, ← hmap]
        exact hih.2

/-- Exact linear translation of any Cutting Planes proof `π : CPProof cnf` into `LS0SplitDAGProof cnf`
of identical length (`ρ.size = π.size`). -/
def cp_to_ls0SplitDAG {n : Nat} {cnf : CNF n} (π : CPProof cnf) : LS0SplitDAGProof cnf :=
  let h := cp_to_ls0Split_inv π.steps [] π.valid
  { steps := π.steps.map cpStepToLS0Split
    valid := h.1
    nonempty := by
      intro hnil
      exact π.nonempty (List.map_eq_nil_iff.mp hnil)
    last_contra := by
      have hrun := h.2
      rw [List.map_nil] at hrun
      rw [List.length_map, hrun]
      have hl := π.last_contra
      dsimp only [CPLineq.isContradiction] at hl
      rw [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hl
      have hlt : π.steps.length - 1 < (cpRun [] π.steps).length := by
        rw [cpRun_length, List.length_nil, Nat.zero_add]
        exact Nat.sub_lt (List.length_pos_of_ne_nil π.nonempty) Nat.one_pos
      have hgi : ((cpRun [] π.steps).map QLineq.ofCPLineq).getD (π.steps.length - 1) (.zero n) =
          QLineq.ofCPLineq ((cpRun [] π.steps).getD (π.steps.length - 1) (.zero n)) := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        rw [List.getElem?_eq_getElem hlt]
        rfl
      rw [hgi]
      dsimp only [QLineq.isContradiction, QLineq.ofCPLineq]
      rw [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
      refine ⟨fun v hv => ?_, ?_⟩
      · have h0 := beq_iff_eq.mp (hl.1 v hv)
        exact decide_eq_true (by rw [h0]; rfl)
      · have h1 : (1 : Int) ≤ ((cpRun [] π.steps).getD (π.steps.length - 1) (.zero n)).rhs := hl.2
        have : (0 : ℚ) < (((cpRun [] π.steps).getD (π.steps.length - 1) (.zero n)).rhs : ℚ) := by
          exact_mod_cast (by omega : (0 : Int) < ((cpRun [] π.steps).getD (π.steps.length - 1) (.zero n)).rhs)
        exact this }

/-- **Cutting Planes Embeds Linearly in `LS₀ + Split` (`CP ≤_p LS₀ + Split`):**
Every Cutting Planes refutation converts line-for-line (`ρ.size ≤ π.size`) into an `LS0SplitDAGProof`. -/
theorem cp_embeds_in_ls0SplitDAG : PSimulates ls0SplitDAGSystem cuttingPlanesSystem := by
  refine ⟨1, 1, fun {n cnf} π => ?_⟩
  refine ⟨cp_to_ls0SplitDAG π, ?_⟩
  change (π.steps.map cpStepToLS0Split).length ≤ 1 * (π.size + cnfSize cnf + n + 2) ^ 1
  rw [List.length_map, one_mul, pow_one]
  change π.steps.length ≤ π.steps.length + cnfSize cnf + n + 2
  omega

private theorem getD_append_self {α : Type} (xs : List α) (x d : α) :
    (xs ++ [x]).getD xs.length d = x := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private theorem getD_append_lt {α : Type} (xs ys : List α) (d : α) {i : Nat} (hi : i < xs.length) :
    (xs ++ ys).getD i d = xs.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem ls0SplitStepsValid_pair {n : Nat} (cnf : CNF n) (prev : List (QLineq n))
    (s₁ s₂ : LS0SplitDAGStep n) :
    ls0SplitStepsValid cnf prev [s₁, s₂] =
      (s₁.isValid cnf prev && s₂.isValid cnf (prev ++ [s₁.ineq prev])) := by
  simp only [ls0SplitStepsValid, ls0SplitRun, Bool.and_true]

private theorem ls0SplitStepsValid_triple {n : Nat} (cnf : CNF n) (prev : List (QLineq n))
    (s₁ s₂ s₃ : LS0SplitDAGStep n) :
    let p1 := prev ++ [s₁.ineq prev]
    let p2 := p1 ++ [s₂.ineq p1]
    ls0SplitStepsValid cnf prev [s₁, s₂, s₃] =
      (s₁.isValid cnf prev && s₂.isValid cnf p1 && s₃.isValid cnf p2) := by
  simp only [ls0SplitStepsValid, ls0SplitRun, Bool.and_true, Bool.and_assoc]

private def boxLine {n : Nat} (pos neg : Fin n → Nat) (xs : List (Fin n)) : QLineq n :=
  { coeffs := fun v => if v ∈ xs then (pos v : ℚ) - (neg v : ℚ) else 0
    rhs := -((intSum xs (fun v => (neg v : Int)) : Int) : ℚ) }

private def boxLitSteps {n : Nat} (isPos : Bool) (v : Fin n) (k curBase sumIdx : Nat) :
    List (LS0SplitDAGStep n) × Nat :=
  if k = 0 then ([], sumIdx)
  else ([if isPos then .axiomNonneg v else .axiomUpper v,
         .scale (k : ℚ) curBase,
         .add sumIdx (curBase + 1)], curBase + 2)

private theorem boxLitSteps_pure {n : Nat} (isPos : Bool) (v : Fin n) (k curBase sumIdx : Nat) :
    (boxLitSteps isPos v k curBase sumIdx).1.all LS0SplitDAGStep.isPureLS0 = true := by
  dsimp only [boxLitSteps]
  split_ifs <;> cases isPos <;> rfl

private theorem boxLitSteps_len {n : Nat} (isPos : Bool) (v : Fin n) (k curBase sumIdx : Nat) :
    (boxLitSteps isPos v k curBase sumIdx).1.length ≤ 3 := by
  dsimp only [boxLitSteps]
  split_ifs <;> simp

private theorem boxLitSteps_spec {n : Nat} (cnf : CNF n) (isPos : Bool) (v : Fin n) (k : Nat)
    (prev : List (QLineq n)) (sumIdx : Nat) (hsIdx : sumIdx < prev.length) :
    let res := boxLitSteps isPos v k prev.length sumIdx
    ls0SplitStepsValid cnf prev res.1 = true ∧
    res.2 < prev.length + res.1.length ∧
    (ls0SplitRun prev res.1).getD res.2 (.zero n) =
      if k = 0 then prev.getD sumIdx (.zero n)
      else (prev.getD sumIdx (.zero n)).add
        ((if isPos then QLineq.varNonneg v else QLineq.varUpper v).scale (k : ℚ)) := by
  dsimp only [boxLitSteps]
  by_cases hk0 : k = 0
  · simp only [hk0, ↓reduceIte]
    refine ⟨rfl, by simpa using hsIdx, rfl⟩
  · simp only [hk0, ↓reduceIte]
    let ax : LS0SplitDAGStep n := if isPos then .axiomNonneg v else .axiomUpper v
    let axQ : QLineq n := if isPos then QLineq.varNonneg v else QLineq.varUpper v
    have hax_eq : ax.ineq prev = axQ := by cases isPos <;> rfl
    have hax_val : ax.isValid cnf prev = true := by cases isPos <;> rfl
    let p1 := prev ++ [axQ]
    let p2 := p1 ++ [axQ.scale (k : ℚ)]
    have hp1_len : p1.length = prev.length + 1 := by simp [p1]
    have hp2_len : p2.length = prev.length + 2 := by simp [p2, hp1_len]
    have hget1 : (LS0SplitDAGStep.scale (k : ℚ) prev.length).ineq p1 = axQ.scale (k : ℚ) := by
      dsimp only [LS0SplitDAGStep.ineq, p1]; rw [getD_append_self]
    have hval2 : (LS0SplitDAGStep.scale (k : ℚ) prev.length).isValid cnf p1 = true := by
      simp only [LS0SplitDAGStep.isValid, Bool.and_eq_true, decide_eq_true_eq, hp1_len]
      exact ⟨Nat.lt_succ_self _, Nat.cast_nonneg k⟩
    have hval3 : (LS0SplitDAGStep.add sumIdx (prev.length + 1)).isValid cnf p2 = true := by
      simp only [LS0SplitDAGStep.isValid, Bool.and_eq_true, decide_eq_true_eq, hp2_len]
      exact ⟨by omega, by omega⟩
    refine ⟨?_, ?_, ?_⟩
    · change ls0SplitStepsValid cnf prev [ax, .scale (k : ℚ) prev.length, .add sumIdx (prev.length + 1)] = true
      rw [ls0SplitStepsValid_triple]
      have hp1eq : prev ++ [ax.ineq prev] = p1 := by rw [hax_eq]
      have hp2eq : p1 ++ [(LS0SplitDAGStep.scale (k : ℚ) prev.length).ineq p1] = p2 := by
        rw [hget1]
      rw [hax_val, Bool.true_and, hp1eq, hval2, Bool.true_and, hp2eq, hval3]
    · simp only [List.length_cons, List.length_nil]; omega
    · change (ls0SplitRun prev [ax, .scale (k : ℚ) prev.length, .add sumIdx (prev.length + 1)]).getD
        (prev.length + 2) (.zero n) = _
      dsimp only [ls0SplitRun]
      rw [hax_eq]
      change (ls0SplitRun p1 [.scale (k : ℚ) prev.length, .add sumIdx (prev.length + 1)]).getD
        (prev.length + 2) (.zero n) = _
      dsimp only [ls0SplitRun]
      rw [hget1]
      change (p2 ++ [(LS0SplitDAGStep.add sumIdx (prev.length + 1)).ineq p2]).getD
        (prev.length + 2) (.zero n) = _
      rw [← hp2_len, getD_append_self]
      dsimp only [LS0SplitDAGStep.ineq]
      have hps : p2.getD sumIdx (.zero n) = prev.getD sumIdx (.zero n) := by
        dsimp only [p2, p1]; rw [List.append_assoc, getD_append_lt _ _ _ hsIdx]
      have hpk : p2.getD (prev.length + 1) (.zero n) = axQ.scale (k : ℚ) := by
        dsimp only [p2]; rw [← hp1_len, getD_append_self]
      rw [hps, hpk]

private def boxVarStep {n : Nat} (v : Fin n) (p q curBase sumIdx : Nat) :
    List (LS0SplitDAGStep n) × Nat :=
  let (s1, idx1) := boxLitSteps true v p curBase sumIdx
  let (s2, idx2) := boxLitSteps false v q (curBase + s1.length) idx1
  (s1 ++ s2, idx2)

private theorem boxVarStep_spec {n : Nat} (cnf : CNF n) (pos neg : Fin n → Nat)
    (v : Fin n) (vs : List (Fin n)) (hvnin : v ∉ vs) (prev : List (QLineq n)) (sumIdx : Nat)
    (hsIdx : sumIdx < prev.length)
    (hprev : prev.getD sumIdx (.zero n) = boxLine pos neg vs) :
    let res := boxVarStep v (pos v) (neg v) prev.length sumIdx
    res.1.all LS0SplitDAGStep.isPureLS0 = true ∧
    ls0SplitStepsValid cnf prev res.1 = true ∧
    res.1.length ≤ 6 ∧
    res.2 < prev.length + res.1.length ∧
    (ls0SplitRun prev res.1).getD res.2 (.zero n) = boxLine pos neg (v :: vs) := by
  dsimp only [boxVarStep]
  have h1 := boxLitSteps_spec cnf true v (pos v) prev sumIdx hsIdx
  let s1 := (boxLitSteps true v (pos v) prev.length sumIdx).1
  let idx1 := (boxLitSteps true v (pos v) prev.length sumIdx).2
  let prev1 := ls0SplitRun prev s1
  have hp1len : prev1.length = prev.length + s1.length := ls0SplitRun_length prev s1
  have h2 := boxLitSteps_spec cnf false v (neg v) prev1 idx1 (by rw [hp1len]; exact h1.2.1)
  rw [hp1len] at h2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [List.all_append, boxLitSteps_pure, boxLitSteps_pure]; rfl
  · rw [ls0SplitStepsValid_append, h1.1, h2.1]; rfl
  · rw [List.length_append]
    have hl1 := boxLitSteps_len (n := n) true v (pos v) prev.length sumIdx
    have hl2 := boxLitSteps_len (n := n) false v (neg v) (prev.length + s1.length) idx1
    dsimp only [s1, idx1] at hl2 ⊢
    omega
  · rw [List.length_append]
    have hlt2 := h2.2.1
    dsimp only [s1, idx1] at hlt2 ⊢
    omega
  · rw [ls0SplitRun_append]
    change (ls0SplitRun prev1 _).getD _ (.zero n) = _
    rw [h2.2.2, h1.2.2, hprev]
    ext w
    · dsimp only [boxLine, QLineq.add, QLineq.scale, QLineq.varNonneg, QLineq.varUpper]
      by_cases hp : pos v = 0 <;> by_cases hq : neg v = 0 <;>
        by_cases hw : w = v <;> (simp [hp, hq, hw, hvnin]; try ring)
    · dsimp only [boxLine, QLineq.add, QLineq.scale, QLineq.varNonneg, QLineq.varUpper]
      rw [intSum_cons]
      by_cases hp : pos v = 0 <;> by_cases hq : neg v = 0
      · simp [hp, hq]
      · simp [hp, hq]
      · simp [hp, hq]
      · simp [hp, hq]

private def boxComboAux {n : Nat} (pos neg : Fin n → Nat) :
    List (Fin n) → Nat → List (LS0SplitDAGStep n) × Nat
  | [], baseIdx => ([.axiomOne, .scale 0 baseIdx], baseIdx + 1)
  | v :: vs, baseIdx =>
      let (sub, sIdx) := boxComboAux pos neg vs baseIdx
      let (s12, finalIdx) := boxVarStep v (pos v) (neg v) (baseIdx + sub.length) sIdx
      (sub ++ s12, finalIdx)

private theorem boxComboAux_spec {n : Nat} (cnf : CNF n) (pos neg : Fin n → Nat) :
    ∀ (vs : List (Fin n)), vs.Nodup →
    ∀ (prev : List (QLineq n)),
      let res := boxComboAux pos neg vs prev.length
      res.1.all LS0SplitDAGStep.isPureLS0 = true ∧
      ls0SplitStepsValid cnf prev res.1 = true ∧
      res.1.length ≤ 6 * vs.length + 2 ∧
      res.2 < prev.length + res.1.length ∧
      (ls0SplitRun prev res.1).getD res.2 (.zero n) = boxLine pos neg vs := by
  intro vs hnd
  induction vs with
  | nil =>
      intro prev
      dsimp only [boxComboAux]
      have hval : ls0SplitStepsValid cnf prev [.axiomOne, .scale 0 prev.length] = true := by
        rw [ls0SplitStepsValid_pair]
        simp only [LS0SplitDAGStep.isValid, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq,
          List.length_append, List.length_singleton]
        exact ⟨Nat.lt_succ_self _, le_refl _⟩
      refine ⟨rfl, hval, by simp, by simp, ?_⟩
      dsimp only [ls0SplitRun, LS0SplitDAGStep.ineq]
      have hlen1 : prev.length + 1 = (prev ++ [QLineq.one n]).length := by simp
      rw [hlen1, getD_append_self, getD_append_self]
      ext w <;> simp [QLineq.scale, QLineq.one, boxLine]
  | cons v rest ih =>
      intro prev
      obtain ⟨hvnin, hrestnd⟩ := List.nodup_cons.mp hnd
      have hsub := ih hrestnd prev
      dsimp only [boxComboAux]
      let sub := (boxComboAux pos neg rest prev.length).1
      let sIdx := (boxComboAux pos neg rest prev.length).2
      let prev1 := ls0SplitRun prev sub
      have hp1len : prev1.length = prev.length + sub.length := ls0SplitRun_length prev sub
      have hvar := boxVarStep_spec cnf pos neg v rest hvnin prev1 sIdx
        (by rw [hp1len]; exact hsub.2.2.2.1) hsub.2.2.2.2
      rw [hp1len] at hvar
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [List.all_append, hsub.1, hvar.1]; rfl
      · rw [ls0SplitStepsValid_append, hsub.2.1, hvar.2.1]; rfl
      · rw [List.length_append, List.length_cons]
        have hl1 := hsub.2.2.1
        have hl2 := hvar.2.2.1
        dsimp only [sub, sIdx] at hl2 ⊢
        omega
      · rw [List.length_append]
        have hlt2 := hvar.2.2.2.1
        dsimp only [sub, sIdx] at hlt2 ⊢
        omega
      · rw [ls0SplitRun_append]; exact hvar.2.2.2.2

/-- Construct pure-`LS₀` steps deriving `∑_v (pos v * x_v + neg v * (1 - x_v)) ≥ 0`. -/
private def boxComboSteps {n : Nat} (pos neg : Fin n → Nat) (baseIdx : Nat) :
    List (LS0SplitDAGStep n) × Nat :=
  boxComboAux pos neg (List.finRange n) baseIdx

private def boxComboLine {n : Nat} (pos neg : Fin n → Nat) : QLineq n :=
  { coeffs := fun v => (pos v : ℚ) - (neg v : ℚ)
    rhs := -((intSum (List.finRange n) (fun v => (neg v : Int)) : Int) : ℚ) }

private theorem boxComboSteps_spec {n : Nat} (cnf : CNF n) (pos neg : Fin n → Nat)
    (prev : List (QLineq n)) :
    let res := boxComboSteps pos neg prev.length
    res.1.all LS0SplitDAGStep.isPureLS0 = true ∧
    ls0SplitStepsValid cnf prev res.1 = true ∧
    res.1.length ≤ 6 * n + 2 ∧
    res.2 < prev.length + res.1.length ∧
    (ls0SplitRun prev res.1).getD res.2 (.zero n) = boxComboLine pos neg := by
  have h := boxComboAux_spec cnf pos neg (List.finRange n) (List.nodup_finRange n) prev
  rw [List.length_finRange] at h
  dsimp only [boxComboSteps]
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
  rw [h.2.2.2.2]
  ext v <;> simp [boxLine, boxComboLine, List.mem_finRange]

private def excessLine {n : Nat} (c : Clause n) (ex : Fin n → Nat) : QLineq n :=
  { coeffs := fun w =>
      if clauseHasPos c w then (1 + ex w : ℚ)
      else if clauseHasNeg c w then -((1 + ex w : ℚ)) else 0
    rhs := 1 - ((intSum (List.finRange n)
      (fun w => if clauseHasNeg c w then (1 + ex w : Int) else 0) : Int) : ℚ) }

private theorem excessLine_zero {n : Nat} (c : Clause n) (hnt : clauseIsTaut c = false) :
    excessLine c (fun _ => 0) = QLineq.ofCPLineq (canonClauseIneq c) := by
  dsimp only [excessLine, QLineq.ofCPLineq, canonClauseIneq]
  simp only [hnt, Bool.false_eq_true, ↓reduceIte]
  ext w
  · by_cases hp : clauseHasPos c w = true
    · simp [hp]
    · by_cases hn : clauseHasNeg c w = true <;> simp [hp, hn]
  · have hcon : intSum (List.finRange n) (fun w => if clauseHasNeg c w then (1 + (0 : Nat) : Int) else 0) =
        intSum (List.finRange n) (fun w => if clauseHasNeg c w = true then (1 : Int) else 0) :=
      PNP.ThresholdAndNaturalProofsFrontier.intSum_congr fun w _ => by split_ifs <;> simp
    rw [hcon, Int.cast_sub]; simp

private theorem dagMemBool_iff_mem {α : Type} [DecidableEq α] (x : α) (xs : List α) :
    memBool x xs = true ↔ x ∈ xs := by
  dsimp only [memBool]
  simp only [List.any_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨y, hy, hxy⟩ => hxy ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩

private theorem clause_not_pos_and_neg {n : Nat} (c : Clause n) (hnt : clauseIsTaut c = false)
    (v : Fin n) : ¬(clauseHasPos c v = true ∧ clauseHasNeg c v = true) := by
  intro ⟨hp, hn⟩
  have ht : clauseIsTaut c = true := by
    dsimp only [clauseIsTaut]
    rw [List.any_eq_true]
    exact ⟨v, List.mem_finRange v, (Bool.and_eq_true _ _).mpr ⟨hp, hn⟩⟩
  rw [ht] at hnt; cases hnt

private theorem intSum_split_at_var {n : Nat} (v : Fin n) (f : Fin n → Int) :
    intSum (List.finRange n) f = f v + intSum (List.finRange n) (fun w => if w = v then 0 else f w) := by
  have h1 : intSum (List.finRange n) f =
      intSum (List.finRange n) (fun w => (if w = v then f w else 0) + (if w = v then 0 else f w)) :=
    PNP.ThresholdAndNaturalProofsFrontier.intSum_congr fun w _ => by split_ifs <;> omega
  rw [h1, PNP.ThresholdAndNaturalProofsFrontier.intSum_add,
    intSum_ite_eq_of_nodup (List.nodup_finRange n) (List.mem_finRange v)]

private def stripOneVar {n : Nat} (c : Clause n) (v : Fin n) (ex : Fin n → Nat)
    (baseIdx curIdx : Nat) : List (LS0SplitDAGStep n) × Nat :=
  let ex' : Fin n → Nat := fun w => if w = v then 0 else ex w
  if ex v = 0 then ([], curIdx)
  else if clauseHasPos c v then
    let posF := fun w => if w ≠ v ∧ clauseHasPos c w then 1 + ex' w else 0
    let negF := fun w => if w ≠ v ∧ clauseHasNeg c w then 1 + ex' w else 0
    let (bs, bIdx) := boxComboSteps posF negF baseIdx
    (bs ++ [.branchVar v curIdx bIdx (ex v : ℚ) 1 (excessLine c ex')], baseIdx + bs.length)
  else if clauseHasNeg c v then
    let posF := fun w => if w ≠ v ∧ clauseHasPos c w then 1 + ex' w else 0
    let negF := fun w => if w ≠ v ∧ clauseHasNeg c w then 1 + ex' w else 0
    let (bs, bIdx) := boxComboSteps posF negF baseIdx
    (bs ++ [.branchVar v bIdx curIdx 1 (ex v : ℚ) (excessLine c ex')], baseIdx + bs.length)
  else ([], curIdx)

private theorem stripOneVar_pure_and_len {n : Nat} (c : Clause n) (v : Fin n) (ex : Fin n → Nat)
    (baseIdx curIdx : Nat) :
    (stripOneVar c v ex baseIdx curIdx).1.all LS0SplitDAGStep.isPureLS0 = true ∧
      (stripOneVar c v ex baseIdx curIdx).1.length ≤ 6 * n + 3 := by
  dsimp only [stripOneVar]
  by_cases hex0 : ex v = 0
  · simp only [hex0, ↓reduceIte]; exact ⟨rfl, by simp⟩
  · simp only [hex0, ↓reduceIte]
    by_cases hp : clauseHasPos c v = true
    · simp only [hp, ↓reduceIte]
      have hbs := boxComboSteps_spec ([] : CNF n)
        (fun w => if w ≠ v ∧ clauseHasPos c w then 1 + (if w = v then 0 else ex w) else 0)
        (fun w => if w ≠ v ∧ clauseHasNeg c w then 1 + (if w = v then 0 else ex w) else 0)
        (List.replicate baseIdx (.zero n))
      rw [List.length_replicate] at hbs
      refine ⟨?_, ?_⟩
      · rw [List.all_append, hbs.1]; rfl
      · rw [List.length_append, List.length_singleton]; have := hbs.2.2.1; omega
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      by_cases hn : clauseHasNeg c v = true
      · simp only [hn, ↓reduceIte]
        have hbs := boxComboSteps_spec ([] : CNF n)
          (fun w => if w ≠ v ∧ clauseHasPos c w then 1 + (if w = v then 0 else ex w) else 0)
          (fun w => if w ≠ v ∧ clauseHasNeg c w then 1 + (if w = v then 0 else ex w) else 0)
          (List.replicate baseIdx (.zero n))
        rw [List.length_replicate] at hbs
        refine ⟨?_, ?_⟩
        · rw [List.all_append, hbs.1]; rfl
        · rw [List.length_append, List.length_singleton]; have := hbs.2.2.1; omega
      · simp only [hn, Bool.false_eq_true, ↓reduceIte]; exact ⟨rfl, by simp⟩

private theorem stripOneVar_spec {n : Nat} (cnf : CNF n) (c : Clause n) (hnt : clauseIsTaut c = false)
    (v : Fin n) (ex : Fin n → Nat)
    (hzero : ¬clauseHasPos c v = true → ¬clauseHasNeg c v = true → ex v = 0)
    (prev : List (QLineq n)) (curIdx : Nat) (hcur : curIdx < prev.length)
    (hline : prev.getD curIdx (.zero n) = excessLine c ex) :
    let ex' : Fin n → Nat := fun w => if w = v then 0 else ex w
    let res := stripOneVar c v ex prev.length curIdx
    ls0SplitStepsValid cnf prev res.1 = true ∧
    res.2 < prev.length + res.1.length ∧
    (ls0SplitRun prev res.1).getD res.2 (.zero n) = excessLine c ex' := by
  intro ex'
  dsimp only [stripOneVar]
  by_cases hex0 : ex v = 0
  · simp only [hex0, ↓reduceIte, ls0SplitStepsValid, List.length_nil, Nat.add_zero, ls0SplitRun,
      true_and]
    refine ⟨hcur, ?_⟩
    rw [hline]
    ext w
    · dsimp only [excessLine]; by_cases hw : w = v <;> simp [ex', hex0, hw]
    · dsimp only [excessLine]; congr 2
      refine PNP.ThresholdAndNaturalProofsFrontier.intSum_congr fun w _ => ?_
      by_cases hw : w = v <;> simp [ex', hex0, hw]
  · simp only [hex0, ↓reduceIte]
    let posF := fun w => if w ≠ v ∧ clauseHasPos c w then 1 + ex' w else 0
    let negF := fun w => if w ≠ v ∧ clauseHasNeg c w then 1 + ex' w else 0
    have hbs := boxComboSteps_spec cnf posF negF prev
    let bs := (boxComboSteps posF negF prev.length).1
    let bIdx := (boxComboSteps posF negF prev.length).2
    let prev1 := ls0SplitRun prev bs
    have hp1len : prev1.length = prev.length + bs.length := ls0SplitRun_length prev bs
    have hcur1 : prev1.getD curIdx (.zero n) = excessLine c ex := by
      dsimp only [prev1]; rw [ls0SplitRun_prefix_getD prev _ hcur, hline]
    have hcur_lt1 : curIdx < prev1.length := by rw [hp1len]; omega
    have hb_lt1 : bIdx < prev1.length := by rw [hp1len]; exact hbs.2.2.2.1
    by_cases hp : clauseHasPos c v = true
    · have hn : clauseHasNeg c v = false :=
        Bool.eq_false_iff.mpr fun h => clause_not_pos_and_neg c hnt v ⟨hp, h⟩
      simp only [hp, ↓reduceIte]
      have hbox_eq : prev1.getD bIdx (.zero n) = (excessLine c ex').addVarTerm v (-1) (-1) := by
        change (ls0SplitRun prev bs).getD bIdx (.zero n) = _
        rw [hbs.2.2.2.2]
        ext w
        · dsimp only [boxComboLine, QLineq.addVarTerm, excessLine, posF, negF]
          by_cases hw : w = v
          · subst hw; simp [hp, hn, ex']
          · by_cases hpw : clauseHasPos c w = true <;>
              by_cases hnw : clauseHasNeg c w = true
            · exact False.elim (clause_not_pos_and_neg c hnt w ⟨hpw, hnw⟩)
            · simp [hw, hpw, hnw, ex']
            · simp [hw, hpw, hnw, ex']
            · simp [hw, hpw, hnw, ex']
        · dsimp only [boxComboLine, QLineq.addVarTerm, excessLine, negF]
          have hs := intSum_split_at_var v
            (fun w => if clauseHasNeg c w then ((1 + ex' w : Nat) : Int) else 0)
          have hnv0 : (if clauseHasNeg c v = true then ((1 + ex' v : Nat) : Int) else 0) = 0 := by
            simp [hn]
          rw [hnv0, Int.zero_add] at hs
          have hcast : intSum (List.finRange n) (fun w =>
              ((if w ≠ v ∧ clauseHasNeg c w = true then 1 + ex' w else 0 : Nat) : Int)) =
              intSum (List.finRange n) (fun w => if w ≠ v ∧ clauseHasNeg c w = true then
                ((1 + ex' w : Nat) : Int) else 0) :=
            PNP.ThresholdAndNaturalProofsFrontier.intSum_congr fun w _ => by split_ifs <;> simp
          have hcon : intSum (List.finRange n) (fun w => if w ≠ v ∧ clauseHasNeg c w = true then
              ((1 + ex' w : Nat) : Int) else 0) =
              intSum (List.finRange n) (fun w => if w = v then 0
                else if clauseHasNeg c w = true then ((1 + ex' w : Nat) : Int) else 0) :=
            PNP.ThresholdAndNaturalProofsFrontier.intSum_congr fun w _ => by
              by_cases hw : w = v <;> simp [hw]
          have hcon2 : intSum (List.finRange n) (fun w => if clauseHasNeg c w = true then
              ((1 + ex' w : Nat) : Int) else 0) =
              intSum (List.finRange n) (fun w => if clauseHasNeg c w = true then (1 + ex' w : Int) else 0) :=
            PNP.ThresholdAndNaturalProofsFrontier.intSum_congr fun w _ => by split_ifs <;> simp
          rw [hcast, hcon, ← hs, hcon2]; ring
      have h0_eq : prev1.getD curIdx (.zero n) = (excessLine c ex').addVarTerm v (ex v : ℚ) 0 := by
        rw [hcur1]
        ext w
        · dsimp only [excessLine, QLineq.addVarTerm]
          by_cases hw : w = v
          · subst hw; simp [hp, ex']
          · simp [hw, ex']
        · dsimp only [excessLine, QLineq.addVarTerm]
          rw [add_zero]; congr 2
          refine PNP.ThresholdAndNaturalProofsFrontier.intSum_congr fun w _ => ?_
          by_cases hw : w = v
          · subst hw; simp [hn]
          · simp [hw, ex']
      let bStep := LS0SplitDAGStep.branchVar v curIdx bIdx (ex v : ℚ) 1 (excessLine c ex')
      have hbv : bStep.isValid cnf prev1 = true := by
        simp only [bStep, LS0SplitDAGStep.isValid, Bool.and_eq_true, decide_eq_true_eq, QLineq.beq_iff]
        exact ⟨⟨⟨⟨⟨hcur_lt1, hb_lt1⟩, Nat.cast_nonneg _⟩, zero_le_one⟩, h0_eq⟩, hbox_eq⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [ls0SplitStepsValid_append_singleton, hbs.2.1, Bool.true_and]; exact hbv
      · rw [List.length_append, List.length_singleton]; omega
      · rw [ls0SplitRun_append_singleton_getD]; rfl
    · by_cases hn : clauseHasNeg c v = true
      · simp only [hp, hn, Bool.false_eq_true, ↓reduceIte]
        have hbox_eq : prev1.getD bIdx (.zero n) = (excessLine c ex').addVarTerm v 1 0 := by
          change (ls0SplitRun prev bs).getD bIdx (.zero n) = _
          rw [hbs.2.2.2.2]
          ext w
          · dsimp only [boxComboLine, QLineq.addVarTerm, excessLine, posF, negF]
            by_cases hw : w = v
            · subst hw; simp [hp, hn, ex']
            · by_cases hpw : clauseHasPos c w = true <;>
                by_cases hnw : clauseHasNeg c w = true
              · exact False.elim (clause_not_pos_and_neg c hnt w ⟨hpw, hnw⟩)
              · simp [hw, hpw, hnw, ex']
              · simp [hw, hpw, hnw, ex']
              · simp [hw, hpw, hnw, ex']
          · dsimp only [boxComboLine, QLineq.addVarTerm, excessLine, negF]
            have hs := intSum_split_at_var v
              (fun w => if clauseHasNeg c w then ((1 + ex' w : Nat) : Int) else 0)
            have hexv0 : ex' v = 0 := by simp [ex']
            have hnv1 : (if clauseHasNeg c v = true then ((1 + ex' v : Nat) : Int) else 0) = 1 := by
              simp [hn, hexv0]
            rw [hnv1] at hs
            have hcast : intSum (List.finRange n) (fun w =>
                ((if w ≠ v ∧ clauseHasNeg c w = true then 1 + ex' w else 0 : Nat) : Int)) =
                intSum (List.finRange n) (fun w => if w ≠ v ∧ clauseHasNeg c w = true then
                  ((1 + ex' w : Nat) : Int) else 0) :=
              PNP.ThresholdAndNaturalProofsFrontier.intSum_congr fun w _ => by split_ifs <;> simp
            have hcon : intSum (List.finRange n) (fun w => if w ≠ v ∧ clauseHasNeg c w = true then
                ((1 + ex' w : Nat) : Int) else 0) =
                intSum (List.finRange n) (fun w => if w = v then 0
                  else if clauseHasNeg c w = true then ((1 + ex' w : Nat) : Int) else 0) :=
              PNP.ThresholdAndNaturalProofsFrontier.intSum_congr fun w _ => by
                by_cases hw : w = v <;> simp [hw]
            have hcon2 : intSum (List.finRange n) (fun w => if clauseHasNeg c w = true then
                ((1 + ex' w : Nat) : Int) else 0) =
                intSum (List.finRange n) (fun w => if clauseHasNeg c w = true then (1 + ex' w : Int) else 0) :=
              PNP.ThresholdAndNaturalProofsFrontier.intSum_congr fun w _ => by split_ifs <;> simp
            rw [hcast, hcon]
            have hs' : intSum (List.finRange n) (fun w => if w = v then 0
                else if clauseHasNeg c w = true then ((1 + ex' w : Nat) : Int) else 0) =
                intSum (List.finRange n) (fun w => if clauseHasNeg c w = true then (1 + ex' w : Int) else 0) - 1 := by
              rw [← hcon2, hs]; omega
            rw [hs']; push_cast; ring
        have h1_eq : prev1.getD curIdx (.zero n) =
            (excessLine c ex').addVarTerm v (-(ex v : ℚ)) (-(ex v : ℚ)) := by
          rw [hcur1]
          ext w
          · dsimp only [excessLine, QLineq.addVarTerm]
            by_cases hw : w = v
            · subst hw; simp [hp, hn, ex']; ring
            · simp [hw, ex']
          · dsimp only [excessLine, QLineq.addVarTerm]
            have hs1 := intSum_split_at_var v (fun w => if clauseHasNeg c w then (1 + ex w : Int) else 0)
            have hs2 := intSum_split_at_var v (fun w => if clauseHasNeg c w then (1 + ex' w : Int) else 0)
            have hcon : intSum (List.finRange n) (fun w => if w = v then 0
                else if clauseHasNeg c w = true then (1 + ex w : Int) else 0) =
                intSum (List.finRange n) (fun w => if w = v then 0
                  else if clauseHasNeg c w = true then (1 + ex' w : Int) else 0) :=
              PNP.ThresholdAndNaturalProofsFrontier.intSum_congr fun w _ => by
                by_cases hw : w = v <;> simp [hw, ex']
            have hexv0 : ex' v = 0 := by simp [ex']
            rw [hs1, hs2, hcon]
            simp only [hn, ↓reduceIte, hexv0]
            push_cast; ring
        let bStep := LS0SplitDAGStep.branchVar v bIdx curIdx 1 (ex v : ℚ) (excessLine c ex')
        have hbv : bStep.isValid cnf prev1 = true := by
          simp only [bStep, LS0SplitDAGStep.isValid, Bool.and_eq_true, decide_eq_true_eq, QLineq.beq_iff]
          exact ⟨⟨⟨⟨⟨hb_lt1, hcur_lt1⟩, zero_le_one⟩, Nat.cast_nonneg _⟩, hbox_eq⟩, h1_eq⟩
        refine ⟨?_, ?_, ?_⟩
        · rw [ls0SplitStepsValid_append_singleton, hbs.2.1, Bool.true_and]; exact hbv
        · rw [List.length_append, List.length_singleton]; omega
        · rw [ls0SplitRun_append_singleton_getD]; rfl
      · exact False.elim (hex0 (hzero hp hn))

private def stripExcessAux {n : Nat} (c : Clause n) :
    List (Fin n) → (Fin n → Nat) → Nat → Nat → List (LS0SplitDAGStep n) × Nat
  | [], _ex, _baseIdx, curIdx => ([], curIdx)
  | v :: vs, ex, baseIdx, curIdx =>
      let r1 := stripOneVar c v ex baseIdx curIdx
      let ex' : Fin n → Nat := fun w => if w = v then 0 else ex w
      let r2 := stripExcessAux c vs ex' (baseIdx + r1.1.length) r1.2
      (r1.1 ++ r2.1, r2.2)

private theorem stripExcessAux_spec {n : Nat} (cnf : CNF n) (c : Clause n) (hnt : clauseIsTaut c = false) :
    ∀ (vs : List (Fin n)) (ex : Fin n → Nat),
      (∀ v, ¬clauseHasPos c v = true → ¬clauseHasNeg c v = true → ex v = 0) →
      ∀ (prev : List (QLineq n)) (curIdx : Nat),
      curIdx < prev.length →
      prev.getD curIdx (.zero n) = excessLine c ex →
      let res := stripExcessAux c vs ex prev.length curIdx
      res.1.all LS0SplitDAGStep.isPureLS0 = true ∧
      ls0SplitStepsValid cnf prev res.1 = true ∧
      res.1.length ≤ (6 * n + 3) * vs.length ∧
      res.2 < prev.length + res.1.length ∧
      (ls0SplitRun prev res.1).getD res.2 (.zero n) =
        excessLine c (fun w => if w ∈ vs then 0 else ex w) := by
  intro vs
  induction vs with
  | nil =>
      intro ex _ prev curIdx hcur hline
      dsimp only [stripExcessAux]
      refine ⟨rfl, rfl, Nat.zero_le _, hcur, ?_⟩
      rw [ls0SplitRun, hline]; rfl
  | cons v rest ih =>
      intro ex hzero prev curIdx hcur hline
      dsimp only [stripExcessAux]
      have h1 := stripOneVar_spec cnf c hnt v ex (hzero v) prev curIdx hcur hline
      have hpl := stripOneVar_pure_and_len c v ex prev.length curIdx
      let s1 := (stripOneVar c v ex prev.length curIdx).1
      let idx1 := (stripOneVar c v ex prev.length curIdx).2
      let ex' : Fin n → Nat := fun w => if w = v then 0 else ex w
      have hzero' : ∀ w, ¬clauseHasPos c w = true → ¬clauseHasNeg c w = true → ex' w = 0 := by
        intro w hwp hwn; dsimp only [ex']; split_ifs
        · rfl
        · exact hzero w hwp hwn
      let prev1 := ls0SplitRun prev s1
      have hp1len : prev1.length = prev.length + s1.length := ls0SplitRun_length prev s1
      have hih := ih ex' hzero' prev1 idx1 (by rw [hp1len]; exact h1.2.1) h1.2.2
      rw [hp1len] at hih
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [List.all_append, hpl.1, hih.1]; rfl
      · rw [ls0SplitStepsValid_append, h1.1, hih.2.1]; rfl
      · rw [List.length_append, List.length_cons, Nat.mul_succ]
        have hl1 := hpl.2; have hl2 := hih.2.2.1; dsimp only [s1, idx1, ex'] at hl1 hl2 ⊢; omega
      · rw [List.length_append]
        have hlt := hih.2.2.2.1; dsimp only [s1, idx1, ex'] at hlt ⊢; omega
      · rw [ls0SplitRun_append, hih.2.2.2.2]
        congr 1; funext w
        simp only [List.mem_cons]
        by_cases hwr : w ∈ rest <;> by_cases hwv : w = v <;> simp [ex', hwr, hwv]

private def stripExcessSteps {n : Nat} (c : Clause n) (ex : Fin n → Nat)
    (baseIdx curIdx : Nat) : List (LS0SplitDAGStep n) × Nat :=
  stripExcessAux c (List.finRange n) ex baseIdx curIdx

private theorem stripExcessSteps_spec {n : Nat} (cnf : CNF n) (c : Clause n) (hnt : clauseIsTaut c = false)
    (ex : Fin n → Nat) (hzero : ∀ v, ¬clauseHasPos c v = true → ¬clauseHasNeg c v = true → ex v = 0)
    (prev : List (QLineq n)) (curIdx : Nat) (hcur : curIdx < prev.length)
    (hline : prev.getD curIdx (.zero n) = excessLine c ex) :
    let res := stripExcessSteps c ex prev.length curIdx
    res.1.all LS0SplitDAGStep.isPureLS0 = true ∧
    ls0SplitStepsValid cnf prev res.1 = true ∧
    res.1.length ≤ (6 * n + 3) * n ∧
    res.2 < prev.length + res.1.length ∧
    (ls0SplitRun prev res.1).getD res.2 (.zero n) = QLineq.ofCPLineq (canonClauseIneq c) := by
  have h := stripExcessAux_spec cnf c hnt (List.finRange n) ex hzero prev curIdx hcur hline
  rw [List.length_finRange] at h
  dsimp only [stripExcessSteps]
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
  rw [h.2.2.2.2]
  have hfun : (fun w : Fin n => if w ∈ List.finRange n then 0 else ex w) = fun _ => 0 := by
    funext w; simp [List.mem_finRange]
  rw [hfun, excessLine_zero c hnt]

private def countLit {n : Nat} (lt : Lit n) : Clause n → Nat
  | [] => 0
  | x :: xs => (if x = lt then 1 else 0) + countLit lt xs

private theorem countLit_pos_iff_mem {n : Nat} (lt : Lit n) (c : Clause n) :
    0 < countLit lt c ↔ lt ∈ c := by
  induction c with
  | nil => simp [countLit]
  | cons x xs ih =>
      rw [countLit, List.mem_cons]
      split_ifs with hxy
      · subst hxy; simp
      · simp [Ne.symm hxy, ih]

private theorem ofClause_eq_excessLine {n : Nat} (c : Clause n) (hnt : clauseIsTaut c = false) :
    QLineq.ofClause c = excessLine c (fun w =>
      if clauseHasPos c w then countLit ⟨w, true⟩ c - 1
      else if clauseHasNeg c w then countLit ⟨w, false⟩ c - 1
      else 0) := by
  have hcon : ∀ (c0 : Clause n) (w : Fin n),
      (intSum c0 (fun l => if l.var == w then if l.sign then (1 : Int) else -1 else 0) : Int) =
        (countLit ⟨w, true⟩ c0 : Int) - (countLit ⟨w, false⟩ c0 : Int) := by
    intro c0 w
    induction c0 with
    | nil => rfl
    | cons l ls ih =>
        rw [intSum_cons, countLit, countLit, ih]
        rcases l with ⟨v, s⟩
        by_cases hvw : v = w
        · subst hvw; cases s <;> simp <;> omega
        · have hv1 : (⟨v, s⟩ : Lit n) ≠ ⟨w, true⟩ := fun e => hvw (congrArg Lit.var e)
          have hv2 : (⟨v, s⟩ : Lit n) ≠ ⟨w, false⟩ := fun e => hvw (congrArg Lit.var e)
          have hbf : (v == w) = false := decide_eq_false hvw
          simp [hv1, hv2, hbf]
  have hneg : ∀ (c0 : Clause n),
      intSum c0 (fun l => if l.sign then (0 : Int) else 1) =
        intSum (List.finRange n) (fun w => (countLit ⟨w, false⟩ c0 : Int)) := by
    intro c0
    induction c0 with
    | nil =>
        have h0 : intSum (List.finRange n) (fun _ => (0 : Int)) = 0 := by
          rw [PNP.ThresholdAndNaturalProofsFrontier.intSum_const, Int.mul_zero]
        exact h0.symm
    | cons l ls ih =>
        rw [intSum_cons, ih]
        have hstep : intSum (List.finRange n) (fun w => (countLit ⟨w, false⟩ (l :: ls) : Int)) =
            intSum (List.finRange n) (fun w =>
              ((if l = ⟨w, false⟩ then (1 : Int) else 0) + (countLit ⟨w, false⟩ ls : Int))) :=
          PNP.ThresholdAndNaturalProofsFrontier.intSum_congr fun w _ => by
            rw [countLit]; push_cast; ring
        rw [hstep, PNP.ThresholdAndNaturalProofsFrontier.intSum_add]
        congr 1
        rcases l with ⟨v, s⟩; cases s
        · have h1 : intSum (List.finRange n)
              (fun w => if (⟨v, false⟩ : Lit n) = ⟨w, false⟩ then (1 : Int) else 0) =
              intSum (List.finRange n) (fun w => if w = v then (1 : Int) else 0) :=
            PNP.ThresholdAndNaturalProofsFrontier.intSum_congr fun w _ => by
              by_cases hw : w = v
              · subst hw; simp
              · have : (⟨v, false⟩ : Lit n) ≠ ⟨w, false⟩ := fun e => hw (congrArg Lit.var e.symm)
                simp [hw, this]
          rw [h1, intSum_ite_eq_of_nodup (List.nodup_finRange n) (List.mem_finRange v)]; rfl
        · have h0 : intSum (List.finRange n)
              (fun w => if (⟨v, true⟩ : Lit n) = ⟨w, false⟩ then (1 : Int) else 0) =
              intSum (List.finRange n) (fun _ => (0 : Int)) :=
            PNP.ThresholdAndNaturalProofsFrontier.intSum_congr fun w _ => by
              have : (⟨v, true⟩ : Lit n) ≠ ⟨w, false⟩ := fun e => by cases e
              simp [this]
          rw [h0, PNP.ThresholdAndNaturalProofsFrontier.intSum_const, Int.mul_zero]; rfl
  ext w
  · dsimp only [QLineq.ofClause, QLineq.ofCPLineq, excessLine, clauseToCPLineq]
    rw [hcon c w]
    by_cases hp : clauseHasPos c w = true
    · have hn : clauseHasNeg c w = false :=
        Bool.eq_false_iff.mpr fun h => clause_not_pos_and_neg c hnt w ⟨hp, h⟩
      have hc0 : countLit ⟨w, false⟩ c = 0 := by
        by_contra hne
        have hn2 : clauseHasNeg c w = true :=
          (dagMemBool_iff_mem _ c).mpr ((countLit_pos_iff_mem ⟨w, false⟩ c).mp (Nat.pos_of_ne_zero hne))
        rw [hn2] at hn; cases hn
      have hcp : 0 < countLit ⟨w, true⟩ c :=
        (countLit_pos_iff_mem ⟨w, true⟩ c).mpr ((dagMemBool_iff_mem _ c).mp hp)
      simp only [hp, ↓reduceIte, hc0]
      exact_mod_cast (by omega : (countLit ⟨w, true⟩ c : Int) - 0 = 1 + ((countLit ⟨w, true⟩ c - 1 : Nat) : Int))
    · by_cases hn : clauseHasNeg c w = true
      · have hcp0 : countLit ⟨w, true⟩ c = 0 := by
          by_contra hne
          exact hp ((dagMemBool_iff_mem _ c).mpr ((countLit_pos_iff_mem ⟨w, true⟩ c).mp (Nat.pos_of_ne_zero hne)))
        have hcn : 0 < countLit ⟨w, false⟩ c :=
          (countLit_pos_iff_mem ⟨w, false⟩ c).mpr ((dagMemBool_iff_mem _ c).mp hn)
        simp only [hp, hn, Bool.false_eq_true, ↓reduceIte, hcp0]
        exact_mod_cast (by omega :
          (0 : Int) - (countLit ⟨w, false⟩ c : Int) = -((1 + ((countLit ⟨w, false⟩ c - 1 : Nat) : Int))))
      · have hcp0 : countLit ⟨w, true⟩ c = 0 := by
          by_contra hne
          exact hp ((dagMemBool_iff_mem _ c).mpr ((countLit_pos_iff_mem ⟨w, true⟩ c).mp (Nat.pos_of_ne_zero hne)))
        have hcn0 : countLit ⟨w, false⟩ c = 0 := by
          by_contra hne
          exact hn ((dagMemBool_iff_mem _ c).mpr ((countLit_pos_iff_mem ⟨w, false⟩ c).mp (Nat.pos_of_ne_zero hne)))
        simp only [hp, hn, Bool.false_eq_true, ↓reduceIte, hcp0, hcn0]; rfl
  · dsimp only [QLineq.ofClause, QLineq.ofCPLineq, excessLine, clauseToCPLineq]
    rw [hneg c]
    have hi : intSum (List.finRange n) (fun w => (countLit ⟨w, false⟩ c : Int)) =
        intSum (List.finRange n) (fun w => if clauseHasNeg c w then
          ((1 + (if clauseHasPos c w then countLit ⟨w, true⟩ c - 1
            else if clauseHasNeg c w then countLit ⟨w, false⟩ c - 1 else 0) : Nat) : Int) else 0) := by
      refine PNP.ThresholdAndNaturalProofsFrontier.intSum_congr fun w _ => ?_
      by_cases hp : clauseHasPos c w = true
      · have hn : clauseHasNeg c w = false :=
          Bool.eq_false_iff.mpr fun h => clause_not_pos_and_neg c hnt w ⟨hp, h⟩
        have hc0 : countLit ⟨w, false⟩ c = 0 := by
          by_contra hne
          have hn2 : clauseHasNeg c w = true :=
            (dagMemBool_iff_mem _ c).mpr ((countLit_pos_iff_mem ⟨w, false⟩ c).mp (Nat.pos_of_ne_zero hne))
          rw [hn2] at hn; cases hn
        simp [hp, hn, hc0]
      · by_cases hn : clauseHasNeg c w = true
        · have hcn : 0 < countLit ⟨w, false⟩ c :=
            (countLit_pos_iff_mem ⟨w, false⟩ c).mpr ((dagMemBool_iff_mem _ c).mp hn)
          simp only [hp, hn, Bool.false_eq_true, ↓reduceIte]; omega
        · have hcn0 : countLit ⟨w, false⟩ c = 0 := by
            by_contra hne
            exact hn ((dagMemBool_iff_mem _ c).mpr ((countLit_pos_iff_mem ⟨w, false⟩ c).mp (Nat.pos_of_ne_zero hne)))
          simp [hp, hn, hcn0]
    rw [hi]
    push_cast; rfl

private def weakenBuilder {n : Nat} (c₀ c : Clause n) (idx baseIdx : Nat) :
    List (LS0SplitDAGStep n) × Nat :=
  let posExtra := fun w => if clauseHasPos c w && !clauseHasPos c₀ w then 1 else 0
  let negExtra := fun w => if clauseHasNeg c w && !clauseHasNeg c₀ w then 1 else 0
  let r := boxComboSteps posExtra negExtra baseIdx
  (r.1 ++ [.add idx r.2], baseIdx + r.1.length)

private theorem weakenBuilder_spec {n : Nat} (cnf : CNF n) (c₀ c : Clause n)
    (hnt : clauseIsTaut c = false) (hsub : ∀ lt ∈ c₀, lt ∈ c)
    (prev : List (QLineq n)) (idx : Nat) (hidx : idx < prev.length)
    (hline : prev.getD idx (.zero n) = QLineq.ofCPLineq (canonClauseIneq c₀)) :
    let res := weakenBuilder c₀ c idx prev.length
    res.1.all LS0SplitDAGStep.isPureLS0 = true ∧
    ls0SplitStepsValid cnf prev res.1 = true ∧
    res.1.length ≤ 6 * n + 3 ∧
    res.2 < prev.length + res.1.length ∧
    (ls0SplitRun prev res.1).getD res.2 (.zero n) = QLineq.ofCPLineq (canonClauseIneq c) := by
  have hnt0 : clauseIsTaut c₀ = false := by
    by_contra hnot
    obtain ⟨v, _, hv⟩ := List.any_eq_true.mp (Bool.eq_true_of_not_eq_false hnot)
    obtain ⟨hp0, hn0⟩ := Bool.and_eq_true _ _ |>.mp hv
    exact clause_not_pos_and_neg c hnt v
      ⟨(dagMemBool_iff_mem _ c).mpr (hsub _ ((dagMemBool_iff_mem _ c₀).mp hp0)),
       (dagMemBool_iff_mem _ c).mpr (hsub _ ((dagMemBool_iff_mem _ c₀).mp hn0))⟩
  dsimp only [weakenBuilder]
  let posExtra := fun w => if clauseHasPos c w && !clauseHasPos c₀ w then 1 else 0
  let negExtra := fun w => if clauseHasNeg c w && !clauseHasNeg c₀ w then 1 else 0
  have hbs := boxComboSteps_spec cnf posExtra negExtra prev
  let bs := (boxComboSteps posExtra negExtra prev.length).1
  let bIdx := (boxComboSteps posExtra negExtra prev.length).2
  let prev1 := ls0SplitRun prev bs
  have hp1len : prev1.length = prev.length + bs.length := ls0SplitRun_length prev bs
  have hadv : (LS0SplitDAGStep.add (n := n) idx bIdx).isValid cnf prev1 = true := by
    simp only [LS0SplitDAGStep.isValid, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by rw [hp1len]; exact Nat.lt_of_lt_of_le hidx (Nat.le_add_right _ _),
      by rw [hp1len]; exact hbs.2.2.2.1⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [List.all_append, hbs.1]; rfl
  · rw [ls0SplitStepsValid_append_singleton, hbs.2.1, Bool.true_and]; exact hadv
  · rw [List.length_append, List.length_singleton]
    have hl := hbs.2.2.1; dsimp only [bs, posExtra, negExtra] at hl ⊢; omega
  · rw [List.length_append, List.length_singleton]; omega
  · rw [ls0SplitRun_append_singleton_getD]
    dsimp only [LS0SplitDAGStep.ineq]
    have hpi : prev1.getD idx (.zero n) = QLineq.ofCPLineq (canonClauseIneq c₀) := by
      dsimp only [prev1]; rw [ls0SplitRun_prefix_getD prev _ hidx, hline]
    have hpb : prev1.getD bIdx (.zero n) = boxComboLine posExtra negExtra := hbs.2.2.2.2
    rw [hpi, hpb, ← excessLine_zero c₀ hnt0, ← excessLine_zero c hnt]
    have hsubp : ∀ w, clauseHasPos c₀ w = true → clauseHasPos c w = true := fun w h =>
      (dagMemBool_iff_mem _ c).mpr (hsub _ ((dagMemBool_iff_mem _ c₀).mp h))
    have hsubn : ∀ w, clauseHasNeg c₀ w = true → clauseHasNeg c w = true := fun w h =>
      (dagMemBool_iff_mem _ c).mpr (hsub _ ((dagMemBool_iff_mem _ c₀).mp h))
    ext w
    · dsimp only [QLineq.add, excessLine, boxComboLine, posExtra, negExtra]
      by_cases hp0 : clauseHasPos c₀ w = true <;> by_cases hn0 : clauseHasNeg c₀ w = true <;>
        by_cases hpc : clauseHasPos c w = true <;> by_cases hnc : clauseHasNeg c w = true
      all_goals try exact False.elim (clause_not_pos_and_neg c hnt w ⟨hpc, hnc⟩)
      all_goals try exact False.elim (clause_not_pos_and_neg c₀ hnt0 w ⟨hp0, hn0⟩)
      all_goals try exact False.elim (hpc (hsubp w hp0))
      all_goals try exact False.elim (hnc (hsubn w hn0))
      all_goals (simp [hp0, hn0, hpc, hnc]; try norm_num)
    · dsimp only [QLineq.add, excessLine, boxComboLine]
      have hsum : intSum (List.finRange n) (fun w => if clauseHasNeg c₀ w then (1 : Int) else 0) +
          intSum (List.finRange n)
            (fun w => if clauseHasNeg c w && !clauseHasNeg c₀ w then (1 : Int) else 0) =
          intSum (List.finRange n) (fun w => if clauseHasNeg c w then (1 : Int) else 0) := by
        rw [← PNP.ThresholdAndNaturalProofsFrontier.intSum_add]
        refine PNP.ThresholdAndNaturalProofsFrontier.intSum_congr fun w _ => ?_
        by_cases hn0 : clauseHasNeg c₀ w = true <;> by_cases hnc : clauseHasNeg c w = true
        · simp [hn0, hnc]
        · exact False.elim (hnc (hsubn w hn0))
        · simp [hn0, hnc]
        · simp [hn0, hnc]
      have hcon1 : intSum (List.finRange n) (fun w => if clauseHasNeg c₀ w = true then (1 + (0 : Nat) : Int) else 0) =
          intSum (List.finRange n) (fun w => if clauseHasNeg c₀ w then (1 : Int) else 0) :=
        PNP.ThresholdAndNaturalProofsFrontier.intSum_congr fun w _ => by split_ifs <;> rfl
      have hcon2 : intSum (List.finRange n) (fun w => (negExtra w : Int)) =
          intSum (List.finRange n) (fun w => if clauseHasNeg c w && !clauseHasNeg c₀ w then (1 : Int) else 0) :=
        PNP.ThresholdAndNaturalProofsFrontier.intSum_congr fun w _ => by
          dsimp only [negExtra]
          cases clauseHasNeg c w <;> cases clauseHasNeg c₀ w <;> rfl
      have hcon3 : intSum (List.finRange n) (fun w => if clauseHasNeg c w = true then (1 + (0 : Nat) : Int) else 0) =
          intSum (List.finRange n) (fun w => if clauseHasNeg c w then (1 : Int) else 0) :=
        PNP.ThresholdAndNaturalProofsFrontier.intSum_congr fun w _ => by split_ifs <;> rfl
      rw [hcon1, hcon2, hcon3]
      have hi : (1 - intSum (List.finRange n) (fun w => if clauseHasNeg c₀ w then (1 : Int) else 0)) +
          -intSum (List.finRange n)
            (fun w => if clauseHasNeg c w && !clauseHasNeg c₀ w then (1 : Int) else 0) =
          1 - intSum (List.finRange n) (fun w => if clauseHasNeg c w then (1 : Int) else 0) := by omega
      have hq := congrArg (Int.cast : Int → ℚ) hi
      push_cast at hq ⊢; linarith

private def dagResStepToPureLS0 {n : Nat} (prevCl : List (Clause n)) (idxMap : List Nat)
    (baseIdx : Nat) (s : DAGResStep n) : List (LS0SplitDAGStep n) × Nat :=
  let c := s.clause
  if clauseIsTaut c then
    ([.axiomOne, .scale 0 baseIdx], baseIdx + 1)
  else match s with
  | .axiomClause c0 =>
      let ex : Fin n → Nat := fun w =>
        if clauseHasPos c0 w then countLit ⟨w, true⟩ c0 - 1
        else if clauseHasNeg c0 w then countLit ⟨w, false⟩ c0 - 1
        else 0
      let r0 := stripExcessSteps c0 ex (baseIdx + 1) baseIdx
      (.axiomClause c0 :: r0.1, r0.2)
  | .weaken idx c0 =>
      weakenBuilder (prevCl.getD idx []) c0 (idxMap.getD idx 0) baseIdx
  | .resolve v iL iR c0 =>
      let cL := prevCl.getD iL []
      let cR := prevCl.getD iR []
      if clauseIsTaut cL then
        weakenBuilder cR c0 (idxMap.getD iR 0) baseIdx
      else if clauseIsTaut cR then
        weakenBuilder cL c0 (idxMap.getD iL 0) baseIdx
      else
        let idxL := idxMap.getD iL 0
        let idxR := idxMap.getD iR 0
        let sAdd1 := LS0SplitDAGStep.add idxL idxR
        let posExtra := fun w =>
          if clauseHasPos c0 w && (w == v || (!clauseHasPos cL w && !clauseHasPos cR w)) then 1 else 0
        let negExtra := fun w =>
          if clauseHasNeg c0 w && (w == v || (!clauseHasNeg cL w && !clauseHasNeg cR w)) then 1 else 0
        let r1 := boxComboSteps posExtra negExtra (baseIdx + 1)
        let sAdd2 : LS0SplitDAGStep n := LS0SplitDAGStep.add baseIdx r1.2
        let sum2Idx := baseIdx + 1 + r1.1.length
        let ex : Fin n → Nat := fun w =>
          if w ≠ v && ((clauseHasPos cL w && clauseHasPos cR w) ||
              (clauseHasNeg cL w && clauseHasNeg cR w)) then 1 else 0
        let r2 := stripExcessSteps c0 ex (sum2Idx + 1) sum2Idx
        ([sAdd1] ++ r1.1 ++ [sAdd2] ++ r2.1, r2.2)

private theorem dagResStepToPureLS0_spec {n : Nat} (cnf : CNF n) (prevCl : List (Clause n))
    (idxMap : List Nat) (prev : List (QLineq n)) (s : DAGResStep n)
    (hs : s.isValid cnf prevCl = true)
    (hinv : ∀ i < prevCl.length, idxMap.getD i 0 < prev.length ∧
      prev.getD (idxMap.getD i 0) (.zero n) = QLineq.ofCPLineq (canonClauseIneq (prevCl.getD i []))) :
    let res := dagResStepToPureLS0 prevCl idxMap prev.length s
    res.1.all LS0SplitDAGStep.isPureLS0 = true ∧
    ls0SplitStepsValid cnf prev res.1 = true ∧
    res.1.length ≤ (6 * n + 3) * n + 6 * n + 10 ∧
    res.2 < prev.length + res.1.length ∧
    (ls0SplitRun prev res.1).getD res.2 (.zero n) = QLineq.ofCPLineq (canonClauseIneq s.clause) := by
  dsimp only [dagResStepToPureLS0]
  by_cases htaut : clauseIsTaut s.clause = true
  · simp only [htaut, ↓reduceIte]
    have hval : ls0SplitStepsValid cnf prev [.axiomOne, .scale 0 prev.length] = true := by
      rw [ls0SplitStepsValid_pair]
      simp only [LS0SplitDAGStep.isValid, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq,
        List.length_append, List.length_singleton]
      exact ⟨Nat.lt_succ_self _, le_refl _⟩
    refine ⟨rfl, hval, by simp, by simp, ?_⟩
    dsimp only [ls0SplitRun, LS0SplitDAGStep.ineq]
    have hlen1 : prev.length + 1 = (prev ++ [QLineq.one n]).length := by simp
    rw [hlen1, getD_append_self, getD_append_self]
    ext w <;> simp [QLineq.scale, QLineq.one, QLineq.ofCPLineq, canonClauseIneq, htaut, CPLineq.zero]
  · have hnt : clauseIsTaut s.clause = false := Bool.eq_false_of_not_eq_true htaut
    simp only [hnt, Bool.false_eq_true, ↓reduceIte]
    cases s with
    | axiomClause c0 =>
        dsimp only [DAGResStep.clause] at hnt ⊢
        simp only [DAGResStep.isValid, decide_eq_true_eq] at hs
        let ex : Fin n → Nat := fun w =>
          if clauseHasPos c0 w then countLit ⟨w, true⟩ c0 - 1
          else if clauseHasNeg c0 w then countLit ⟨w, false⟩ c0 - 1
          else 0
        have hzero : ∀ w, ¬clauseHasPos c0 w = true → ¬clauseHasNeg c0 w = true → ex w = 0 := by
          intro w hp hn; simp [ex, hp, hn]
        let prev0 := ls0SplitRun prev [.axiomClause c0]
        have hp0v : ls0SplitStepsValid cnf prev [.axiomClause c0] = true := by
          simp only [ls0SplitStepsValid, LS0SplitDAGStep.isValid, decide_eq_true_eq, Bool.and_true]
          exact hs
        have hp0len : prev0.length = prev.length + 1 := by
          dsimp only [prev0]; rw [ls0SplitRun_length, List.length_singleton]
        have hp0line : prev0.getD prev.length (.zero n) = excessLine c0 ex := by
          dsimp only [prev0, ls0SplitRun, LS0SplitDAGStep.ineq]
          rw [getD_append_self]; exact ofClause_eq_excessLine c0 hnt
        have hst := stripExcessSteps_spec cnf c0 hnt ex hzero prev0 prev.length
          (by rw [hp0len]; omega) hp0line
        rw [hp0len] at hst
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · dsimp only [List.all_cons]; rw [hst.1]; rfl
        · change ls0SplitStepsValid cnf prev ([.axiomClause c0] ++ _) = true
          rw [ls0SplitStepsValid_append, hp0v, Bool.true_and]
          exact hst.2.1
        · rw [List.length_cons]; have hl := hst.2.2.1; nlinarith
        · rw [List.length_cons]; have hlt := hst.2.2.2.1; dsimp only [ex] at hlt ⊢; omega
        · change (ls0SplitRun prev ([.axiomClause c0] ++ _)).getD _ (.zero n) = _
          rw [ls0SplitRun_append]; exact hst.2.2.2.2
    | weaken idx c0 =>
        dsimp only [DAGResStep.clause] at hnt ⊢
        simp only [DAGResStep.isValid] at hs
        cases hget : prevCl[idx]? with
        | none => rw [hget] at hs; cases hs
        | some c₀ =>
            rw [hget] at hs
            have hidx : idx < prevCl.length := by
              by_contra hge
              rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget; cases hget
            have hc₀ : prevCl.getD idx [] = c₀ := by
              simp only [List.getD_eq_getElem?_getD, hget, Option.getD_some]
            have hsub : ∀ lt ∈ prevCl.getD idx [], lt ∈ c0 := by
              rw [hc₀]
              simp only [List.all_eq_true, decide_eq_true_eq] at hs
              exact hs
            obtain ⟨hidx_lt, hidx_line⟩ := hinv idx hidx
            have hw := weakenBuilder_spec cnf (prevCl.getD idx []) c0 hnt hsub prev (idxMap.getD idx 0)
              hidx_lt hidx_line
            refine ⟨hw.1, hw.2.1, by have := hw.2.2.1; omega, hw.2.2.2.1, hw.2.2.2.2⟩
    | resolve v iL iR c0 =>
        dsimp only [DAGResStep.clause] at hnt ⊢
        simp only [DAGResStep.isValid] at hs
        cases hL : prevCl[iL]? with
        | none => rw [hL] at hs; cases hs
        | some cL_val =>
            cases hR : prevCl[iR]? with
            | none => rw [hL, hR] at hs; cases hs
            | some cR_val =>
                rw [hL, hR] at hs
                simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hs
                obtain ⟨⟨⟨hvL, hvR⟩, hsubL⟩, hsubR⟩ := hs
                have hiL : iL < prevCl.length := by
                  by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hL; cases hL
                have hiR : iR < prevCl.length := by
                  by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hR; cases hR
                have hcLeq : prevCl.getD iL [] = cL_val := by
                  simp only [List.getD_eq_getElem?_getD, hL, Option.getD_some]
                have hcReq : prevCl.getD iR [] = cR_val := by
                  simp only [List.getD_eq_getElem?_getD, hR, Option.getD_some]
                rw [← hcLeq] at hvL hsubL
                rw [← hcReq] at hvR hsubR
                obtain ⟨hiL_lt, hiL_line⟩ := hinv iL hiL
                obtain ⟨hiR_lt, hiR_line⟩ := hinv iR hiR
                let cL := prevCl.getD iL []
                let cR := prevCl.getD iR []
                by_cases htL : clauseIsTaut cL = true
                · have hsub : ∀ lt ∈ cR, lt ∈ c0 := by
                    have hvc : (⟨v, false⟩ : Lit n) ∈ c0 := by
                      obtain ⟨w, _, hw⟩ := List.any_eq_true.mp htL
                      obtain ⟨hwp, hwn⟩ := Bool.and_eq_true _ _ |>.mp hw
                      have hwpc := (dagMemBool_iff_mem _ cL).mp hwp
                      have hwnc := (dagMemBool_iff_mem _ cL).mp hwn
                      by_cases hwv : w = v
                      · subst hwv
                        rcases hsubL _ hwnc with heq | hmem
                        · cases heq
                        · exact hmem
                      · have h1 : (⟨w, true⟩ : Lit n) ∈ c0 := by
                          rcases hsubL _ hwpc with heq | hmem
                          · exact False.elim (hwv (congrArg Lit.var heq))
                          · exact hmem
                        have h2 : (⟨w, false⟩ : Lit n) ∈ c0 := by
                          rcases hsubL _ hwnc with heq | hmem
                          · exact False.elim (hwv (congrArg Lit.var heq))
                          · exact hmem
                        exact False.elim (clause_not_pos_and_neg c0 hnt w
                          ⟨(dagMemBool_iff_mem _ c0).mpr h1, (dagMemBool_iff_mem _ c0).mpr h2⟩)
                    intro lt hlt
                    rcases hsubR lt hlt with rfl | hmem
                    · exact hvc
                    · exact hmem
                  have hw := weakenBuilder_spec cnf cR c0 hnt hsub prev (idxMap.getD iR 0) hiR_lt hiR_line
                  dsimp only [cL] at htL
                  simp only [htL, ↓reduceIte]
                  exact ⟨hw.1, hw.2.1, by have := hw.2.2.1; nlinarith, hw.2.2.2.1, hw.2.2.2.2⟩
                · have hntL : clauseIsTaut cL = false := Bool.eq_false_of_not_eq_true htL
                  dsimp only [cL] at hntL
                  simp only [hntL, Bool.false_eq_true, ↓reduceIte]
                  by_cases htR : clauseIsTaut cR = true
                  · have hsub : ∀ lt ∈ cL, lt ∈ c0 := by
                      have hvc : (⟨v, true⟩ : Lit n) ∈ c0 := by
                        obtain ⟨w, _, hw⟩ := List.any_eq_true.mp htR
                        obtain ⟨hwp, hwn⟩ := Bool.and_eq_true _ _ |>.mp hw
                        have hwpc := (dagMemBool_iff_mem _ cR).mp hwp
                        have hwnc := (dagMemBool_iff_mem _ cR).mp hwn
                        by_cases hwv : w = v
                        · subst hwv
                          rcases hsubR _ hwpc with heq | hmem
                          · cases heq
                          · exact hmem
                        · have h1 : (⟨w, true⟩ : Lit n) ∈ c0 := by
                            rcases hsubR _ hwpc with heq | hmem
                            · exact False.elim (hwv (congrArg Lit.var heq))
                            · exact hmem
                          have h2 : (⟨w, false⟩ : Lit n) ∈ c0 := by
                            rcases hsubR _ hwnc with heq | hmem
                            · exact False.elim (hwv (congrArg Lit.var heq))
                            · exact hmem
                          exact False.elim (clause_not_pos_and_neg c0 hnt w
                            ⟨(dagMemBool_iff_mem _ c0).mpr h1, (dagMemBool_iff_mem _ c0).mpr h2⟩)
                      intro lt hlt
                      rcases hsubL lt hlt with rfl | hmem
                      · exact hvc
                      · exact hmem
                    have hw := weakenBuilder_spec cnf cL c0 hnt hsub prev (idxMap.getD iL 0) hiL_lt hiL_line
                    dsimp only [cR] at htR
                    simp only [htR, ↓reduceIte]
                    exact ⟨hw.1, hw.2.1, by have := hw.2.2.1; nlinarith, hw.2.2.2.1, hw.2.2.2.2⟩
                  · have hntR : clauseIsTaut cR = false := Bool.eq_false_of_not_eq_true htR
                    have hntR' : clauseIsTaut (prevCl.getD iR []) = false := hntR
                    simp only [hntR', Bool.false_eq_true, ↓reduceIte]
                    let idxL := idxMap.getD iL 0
                    let idxR := idxMap.getD iR 0
                    let sAdd1 : LS0SplitDAGStep n := LS0SplitDAGStep.add idxL idxR
                    let prev1 := ls0SplitRun prev [sAdd1]
                    have hp1len : prev1.length = prev.length + 1 := by
                      dsimp only [prev1]; rw [ls0SplitRun_length, List.length_singleton]
                    have hp1v : ls0SplitStepsValid cnf prev [sAdd1] = true := by
                      simp only [ls0SplitStepsValid, sAdd1, LS0SplitDAGStep.isValid, Bool.and_eq_true,
                        decide_eq_true_eq, Bool.and_true]
                      exact ⟨hiL_lt, hiR_lt⟩
                    have hadd1_line : prev1.getD prev.length (.zero n) =
                        (QLineq.ofCPLineq (canonClauseIneq cL)).add (QLineq.ofCPLineq (canonClauseIneq cR)) := by
                      dsimp only [prev1, ls0SplitRun, sAdd1, LS0SplitDAGStep.ineq]
                      rw [getD_append_self, hiL_line, hiR_line]
                    let posExtra := fun w =>
                      if clauseHasPos c0 w && (w == v || (!clauseHasPos cL w && !clauseHasPos cR w)) then 1 else 0
                    let negExtra := fun w =>
                      if clauseHasNeg c0 w && (w == v || (!clauseHasNeg cL w && !clauseHasNeg cR w)) then 1 else 0
                    have hbs := boxComboSteps_spec cnf posExtra negExtra prev1
                    rw [hp1len] at hbs
                    let bs := (boxComboSteps posExtra negExtra (prev.length + 1)).1
                    let bIdx := (boxComboSteps posExtra negExtra (prev.length + 1)).2
                    let prev2 := ls0SplitRun prev1 bs
                    have hp2len : prev2.length = prev.length + 1 + bs.length := by
                      dsimp only [prev2]; rw [ls0SplitRun_length, hp1len]
                    let sAdd2 : LS0SplitDAGStep n := LS0SplitDAGStep.add prev.length bIdx
                    let sum2Idx := prev.length + 1 + bs.length
                    let prev3 := ls0SplitRun prev2 [sAdd2]
                    have hp3len : prev3.length = sum2Idx + 1 := by
                      dsimp only [prev3, sum2Idx]; rw [ls0SplitRun_length, List.length_singleton, ← hp2len]
                    have hsAdd2v : ls0SplitStepsValid cnf prev2 [sAdd2] = true := by
                      simp only [ls0SplitStepsValid, sAdd2, LS0SplitDAGStep.isValid, Bool.and_eq_true,
                        decide_eq_true_eq, Bool.and_true]
                      dsimp only [prev2, prev1]
                      rw [ls0SplitRun_length, ls0SplitRun_length, List.length_singleton]
                      exact ⟨by omega, hbs.2.2.2.1⟩
                    let ex : Fin n → Nat := fun w =>
                      if w ≠ v && ((clauseHasPos cL w && clauseHasPos cR w) ||
                          (clauseHasNeg cL w && clauseHasNeg cR w)) then 1 else 0
                    have hcLv_pos : clauseHasPos cL v = true := (dagMemBool_iff_mem _ cL).mpr hvL
                    have hcLv_neg : clauseHasNeg cL v = false :=
                      Bool.eq_false_iff.mpr fun h => clause_not_pos_and_neg cL hntL v ⟨hcLv_pos, h⟩
                    have hcRv_neg : clauseHasNeg cR v = true := (dagMemBool_iff_mem _ cR).mpr hvR
                    have hcRv_pos : clauseHasPos cR v = false :=
                      Bool.eq_false_iff.mpr fun h => clause_not_pos_and_neg cR hntR v ⟨h, hcRv_neg⟩
                    have hwL_pos : ∀ w ≠ v, clauseHasPos cL w = true → clauseHasPos c0 w = true := fun w hw h => by
                      rcases hsubL _ ((dagMemBool_iff_mem _ cL).mp h) with heq | hmem
                      · exact False.elim (hw (congrArg Lit.var heq))
                      · exact (dagMemBool_iff_mem _ c0).mpr hmem
                    have hwL_neg : ∀ w ≠ v, clauseHasNeg cL w = true → clauseHasNeg c0 w = true := fun w hw h => by
                      rcases hsubL _ ((dagMemBool_iff_mem _ cL).mp h) with heq | hmem
                      · cases heq
                      · exact (dagMemBool_iff_mem _ c0).mpr hmem
                    have hwR_pos : ∀ w ≠ v, clauseHasPos cR w = true → clauseHasPos c0 w = true := fun w hw h => by
                      rcases hsubR _ ((dagMemBool_iff_mem _ cR).mp h) with heq | hmem
                      · cases heq
                      · exact (dagMemBool_iff_mem _ c0).mpr hmem
                    have hwR_neg : ∀ w ≠ v, clauseHasNeg cR w = true → clauseHasNeg c0 w = true := fun w hw h => by
                      rcases hsubR _ ((dagMemBool_iff_mem _ cR).mp h) with heq | hmem
                      · exact False.elim (hw (congrArg Lit.var heq))
                      · exact (dagMemBool_iff_mem _ c0).mpr hmem
                    have hsum2_line : prev3.getD sum2Idx (.zero n) = excessLine c0 ex := by
                      dsimp only [prev3, sum2Idx]
                      rw [← hp2len, ls0SplitRun_singleton, getD_append_self]
                      dsimp only [sAdd2, LS0SplitDAGStep.ineq]
                      have h1 : prev2.getD prev.length (.zero n) =
                          (QLineq.ofCPLineq (canonClauseIneq cL)).add
                            (QLineq.ofCPLineq (canonClauseIneq cR)) := by
                        dsimp only [prev2]
                        rw [ls0SplitRun_prefix_getD prev1 _ (by rw [hp1len]; omega), hadd1_line]
                      have h2 : prev2.getD bIdx (.zero n) = boxComboLine posExtra negExtra := hbs.2.2.2.2
                      rw [h1, h2, ← excessLine_zero cL hntL, ← excessLine_zero cR hntR]
                      ext w
                      · dsimp only [QLineq.add, excessLine, boxComboLine, posExtra, negExtra, ex]
                        by_cases hw : w = v
                        · subst hw
                          by_cases hpc : clauseHasPos c0 w = true <;>
                            by_cases hnc : clauseHasNeg c0 w = true
                          · exact False.elim (clause_not_pos_and_neg c0 hnt w ⟨hpc, hnc⟩)
                          · simp [hcLv_pos, hcLv_neg, hcRv_pos, hcRv_neg, hpc, hnc]
                          · simp [hcLv_pos, hcLv_neg, hcRv_pos, hcRv_neg, hpc, hnc]
                          · simp [hcLv_pos, hcLv_neg, hcRv_pos, hcRv_neg, hpc, hnc]
                        · by_cases hpL : clauseHasPos cL w = true <;> by_cases hnL : clauseHasNeg cL w = true <;>
                            by_cases hpR : clauseHasPos cR w = true <;> by_cases hnR : clauseHasNeg cR w = true <;>
                            by_cases hpc : clauseHasPos c0 w = true <;> by_cases hnc : clauseHasNeg c0 w = true
                          all_goals try exact False.elim (clause_not_pos_and_neg cL hntL w ⟨hpL, hnL⟩)
                          all_goals try exact False.elim (clause_not_pos_and_neg cR hntR w ⟨hpR, hnR⟩)
                          all_goals try exact False.elim (clause_not_pos_and_neg c0 hnt w ⟨hpc, hnc⟩)
                          all_goals try exact False.elim (hpc (hwL_pos w hw hpL))
                          all_goals try exact False.elim (hnc (hwL_neg w hw hnL))
                          all_goals try exact False.elim (hpc (hwR_pos w hw hpR))
                          all_goals try exact False.elim (hnc (hwR_neg w hw hnR))
                          all_goals (simp [hw, hpL, hnL, hpR, hnR, hpc, hnc]; try norm_num)
                      · dsimp only [QLineq.add, excessLine, boxComboLine, negExtra, ex]
                        have hsplitL := intSum_split_at_var v
                          (fun w => if clauseHasNeg cL w = true then (1 + (0 : Nat) : Int) else 0)
                        have hsplitR := intSum_split_at_var v
                          (fun w => if clauseHasNeg cR w = true then (1 + (0 : Nat) : Int) else 0)
                        have hsplitE := intSum_split_at_var v (fun w => ((negExtra w : Nat) : Int))
                        have hsplit0 := intSum_split_at_var v (fun w => if clauseHasNeg c0 w = true then
                            ((1 + (if w ≠ v && ((clauseHasPos cL w && clauseHasPos cR w) ||
                              (clauseHasNeg cL w && clauseHasNeg cR w)) then 1 else 0) : Nat) : Int)
                            else 0)
                        have hconRest :
                            intSum (List.finRange n) (fun w => if w = v then (0 : Int) else
                              if clauseHasNeg cL w = true then 1 else 0) +
                            intSum (List.finRange n) (fun w => if w = v then (0 : Int) else
                              if clauseHasNeg cR w = true then 1 else 0) +
                            intSum (List.finRange n) (fun w => if w = v then (0 : Int) else
                              (negExtra w : Int)) =
                            intSum (List.finRange n) (fun w => if w = v then (0 : Int) else
                              if clauseHasNeg c0 w = true then
                                ((1 + (if w ≠ v && ((clauseHasPos cL w && clauseHasPos cR w) ||
                                  (clauseHasNeg cL w && clauseHasNeg cR w)) then 1 else 0) : Nat) : Int) else 0) := by
                          rw [← PNP.ThresholdAndNaturalProofsFrontier.intSum_add,
                            ← PNP.ThresholdAndNaturalProofsFrontier.intSum_add]
                          refine PNP.ThresholdAndNaturalProofsFrontier.intSum_congr fun w _ => ?_
                          by_cases hw : w = v
                          · simp [hw]
                          · by_cases hnL : clauseHasNeg cL w = true <;>
                              by_cases hnR : clauseHasNeg cR w = true <;>
                              by_cases hpL : clauseHasPos cL w = true <;>
                              by_cases hpR : clauseHasPos cR w = true <;>
                              by_cases hnc : clauseHasNeg c0 w = true
                            all_goals try exact False.elim (clause_not_pos_and_neg c0 hnt w ⟨hwL_pos w hw hpL, hnc⟩)
                            all_goals try exact False.elim (clause_not_pos_and_neg c0 hnt w ⟨hwR_pos w hw hpR, hnc⟩)
                            all_goals try exact False.elim (clause_not_pos_and_neg cL hntL w ⟨hpL, hnL⟩)
                            all_goals try exact False.elim (clause_not_pos_and_neg cR hntR w ⟨hpR, hnR⟩)
                            all_goals try exact False.elim (hnc (hwL_neg w hw hnL))
                            all_goals try exact False.elim (hnc (hwR_neg w hw hnR))
                            all_goals simp [hw, hnL, hnR, hpL, hpR, hnc, negExtra]
                        have hL0 : intSum (List.finRange n) (fun w =>
                            if clauseHasNeg cL w = true then (1 + (0 : Nat) : Int) else 0) =
                            intSum (List.finRange n) (fun w => if w = v then 0
                              else if clauseHasNeg cL w = true then 1 else 0) := by
                          rw [hsplitL, show (if clauseHasNeg cL v = true then (1 + (0 : Nat) : Int) else 0) = 0 by
                            simp [hcLv_neg], Int.zero_add]
                          exact PNP.ThresholdAndNaturalProofsFrontier.intSum_congr fun w _ => by
                            split_ifs <;> rfl
                        have hR0 : intSum (List.finRange n) (fun w =>
                            if clauseHasNeg cR w = true then (1 + (0 : Nat) : Int) else 0) =
                            1 + intSum (List.finRange n) (fun w => if w = v then 0
                              else if clauseHasNeg cR w = true then 1 else 0) := by
                          rw [hsplitR, show (if clauseHasNeg cR v = true then (1 + (0 : Nat) : Int) else 0) = 1 by
                            simp [hcRv_neg]]
                          congr 1
                        have hE0 : intSum (List.finRange n) (fun w => (negExtra w : Int)) =
                            (if clauseHasNeg c0 v = true then (1 : Int) else 0) +
                            intSum (List.finRange n) (fun w => if w = v then 0 else (negExtra w : Int)) := by
                          rw [hsplitE]; congr 1
                          by_cases hnc : clauseHasNeg c0 v = true <;> simp [negExtra, hnc]
                        have hT0 : intSum (List.finRange n) (fun w => if clauseHasNeg c0 w = true then
                            ((1 + (if w ≠ v && ((clauseHasPos cL w && clauseHasPos cR w) ||
                              (clauseHasNeg cL w && clauseHasNeg cR w)) then 1 else 0) : Nat) : Int) else 0) =
                            (if clauseHasNeg c0 v = true then (1 : Int) else 0) +
                            intSum (List.finRange n) (fun w => if w = v then (0 : Int) else
                              if clauseHasNeg c0 w = true then
                                ((1 + (if w ≠ v && ((clauseHasPos cL w && clauseHasPos cR w) ||
                                  (clauseHasNeg cL w && clauseHasNeg cR w)) then 1 else 0) : Nat) : Int) else 0) := by
                          rw [hsplit0]; congr 1
                          by_cases hnc : clauseHasNeg c0 v = true <;> simp [hnc]
                        have hint : (1 - intSum (List.finRange n) (fun w =>
                            if clauseHasNeg cL w = true then (1 + (0 : Nat) : Int) else 0)) +
                            (1 - intSum (List.finRange n) (fun w =>
                              if clauseHasNeg cR w = true then (1 + (0 : Nat) : Int) else 0)) +
                            -intSum (List.finRange n) (fun w => (negExtra w : Int)) =
                            1 - intSum (List.finRange n) (fun w => if clauseHasNeg c0 w = true then
                              ((1 + (if w ≠ v && ((clauseHasPos cL w && clauseHasPos cR w) ||
                                (clauseHasNeg cL w && clauseHasNeg cR w)) then 1 else 0) : Nat) : Int) else 0) := by
                          rw [hL0, hR0, hE0, hT0]; omega
                        have hq := congrArg (Int.cast : Int → ℚ) hint
                        dsimp only [negExtra] at hq
                        push_cast at hq ⊢; linarith
                    have hzero : ∀ w, ¬clauseHasPos c0 w = true → ¬clauseHasNeg c0 w = true → ex w = 0 := by
                      intro w hwp hwn
                      dsimp only [ex]; split_ifs with hc
                      · exfalso
                        obtain ⟨hw, hor⟩ := Bool.and_eq_true _ _ |>.mp hc
                        have hwne : w ≠ v := of_decide_eq_true hw
                        rcases Bool.or_eq_true _ _ |>.mp hor with hp | hn
                        · exact hwp (hwL_pos w hwne (Bool.and_eq_true _ _ |>.mp hp).1)
                        · exact hwn (hwL_neg w hwne (Bool.and_eq_true _ _ |>.mp hn).1)
                      · rfl
                    have hst := stripExcessSteps_spec cnf c0 hnt ex hzero prev3 sum2Idx
                      (by rw [hp3len]; omega) hsum2_line
                    rw [hp3len] at hst
                    dsimp only [cL, cR, idxL, idxR, bs, posExtra, negExtra, ex, sum2Idx] at hbs hst
                    dsimp only [prev3, prev2, prev1] at hsAdd2v hst
                    rw [← ls0SplitRun_append] at hsAdd2v
                    rw [← ls0SplitRun_append, ← ls0SplitRun_append, ← List.append_assoc] at hst
                    refine ⟨?_, ?_, ?_, ?_, ?_⟩
                    · simp only [List.all_append, List.all_cons, List.all_nil, hbs.1, hst.1]; rfl
                    · rw [ls0SplitStepsValid_append, ls0SplitStepsValid_append, ls0SplitStepsValid_append,
                        hp1v, hbs.2.1, hsAdd2v, hst.2.1]; rfl
                    · simp only [List.length_append, List.length_singleton]
                      have := hbs.2.2.1; have := hst.2.2.1; omega
                    · simp only [List.length_append, List.length_singleton]
                      have := hst.2.2.2.1; omega
                    · rw [ls0SplitRun_append, ls0SplitRun_append, ls0SplitRun_append]
                      have hst5 := hst.2.2.2.2
                      rw [ls0SplitRun_append, ls0SplitRun_append] at hst5
                      exact hst5

private def dagResStepsCompileAux {n : Nat} :
    List (DAGResStep n) → List (Clause n) → List Nat → Nat → List (LS0SplitDAGStep n) × List Nat
  | [], _prevCl, idxMap, _baseIdx => ([], idxMap)
  | s :: ss, prevCl, idxMap, baseIdx =>
      let (emitted, outIdx) := dagResStepToPureLS0 prevCl idxMap baseIdx s
      let (rest, finalMap) := dagResStepsCompileAux ss (prevCl ++ [s.clause]) (idxMap ++ [outIdx])
        (baseIdx + emitted.length)
      (emitted ++ rest, finalMap)

private theorem dagResStepsCompileAux_spec {n : Nat} (cnf : CNF n) :
    ∀ (ss : List (DAGResStep n)) (prevCl : List (Clause n)) (idxMap : List Nat) (prev : List (QLineq n)),
      dagStepsValid cnf prevCl ss = true →
      idxMap.length = prevCl.length →
      (∀ i < prevCl.length, idxMap.getD i 0 < prev.length ∧
        prev.getD (idxMap.getD i 0) (.zero n) = QLineq.ofCPLineq (canonClauseIneq (prevCl.getD i []))) →
      let res := dagResStepsCompileAux ss prevCl idxMap prev.length
      res.1.all LS0SplitDAGStep.isPureLS0 = true ∧
      ls0SplitStepsValid cnf prev res.1 = true ∧
      res.1.length ≤ ((6 * n + 3) * n + 6 * n + 10) * ss.length ∧
      res.2.length = prevCl.length + ss.length ∧
      (∀ i < prevCl.length + ss.length, res.2.getD i 0 < prev.length + res.1.length ∧
        (ls0SplitRun prev res.1).getD (res.2.getD i 0) (.zero n) =
          QLineq.ofCPLineq (canonClauseIneq ((prevCl ++ ss.map DAGResStep.clause).getD i []))) := by
  intro ss
  induction ss with
  | nil =>
      intro prevCl idxMap prev _ hlen hinv
      dsimp only [dagResStepsCompileAux]
      refine ⟨rfl, rfl, Nat.zero_le _, by simpa using hlen, fun i hi => ?_⟩
      rw [List.length_nil, Nat.add_zero] at hi
      simp only [List.map_nil, List.append_nil, List.length_nil, Nat.add_zero]
      exact hinv i hi
  | cons s rest ih =>
      intro prevCl idxMap prev hv hlen hinv
      simp only [dagStepsValid, Bool.and_eq_true] at hv
      dsimp only [dagResStepsCompileAux]
      have h1 := dagResStepToPureLS0_spec cnf prevCl idxMap prev s hv.1 hinv
      let emitted := (dagResStepToPureLS0 prevCl idxMap prev.length s).1
      let outIdx := (dagResStepToPureLS0 prevCl idxMap prev.length s).2
      let prev1 := ls0SplitRun prev emitted
      have hp1len : prev1.length = prev.length + emitted.length := ls0SplitRun_length prev emitted
      have hlen1 : (idxMap ++ [outIdx]).length = (prevCl ++ [s.clause]).length := by simp [hlen]
      have hinv1 : ∀ i < (prevCl ++ [s.clause]).length, (idxMap ++ [outIdx]).getD i 0 < prev1.length ∧
          prev1.getD ((idxMap ++ [outIdx]).getD i 0) (.zero n) =
            QLineq.ofCPLineq (canonClauseIneq ((prevCl ++ [s.clause]).getD i [])) := by
        intro i hi
        rw [List.length_append, List.length_singleton] at hi
        by_cases hlt : i < prevCl.length
        · rw [getD_append_lt _ _ _ (by omega), getD_append_lt _ _ _ hlt]
          obtain ⟨hltp, hlinep⟩ := hinv i hlt
          refine ⟨by rw [hp1len]; exact Nat.lt_of_lt_of_le hltp (Nat.le_add_right _ _), ?_⟩
          dsimp only [prev1]; rw [ls0SplitRun_prefix_getD prev _ hltp, hlinep]
        · have heq : i = prevCl.length := by omega
          subst heq
          have hm : (idxMap ++ [outIdx]).getD prevCl.length 0 = outIdx := by rw [← hlen, getD_append_self]
          have hc : (prevCl ++ [s.clause]).getD prevCl.length [] = s.clause := getD_append_self _ _ _
          rw [hm, hc, hp1len]
          exact ⟨h1.2.2.2.1, h1.2.2.2.2⟩
      have hih := ih (prevCl ++ [s.clause]) (idxMap ++ [outIdx]) prev1 hv.2 hlen1 hinv1
      rw [hp1len] at hih
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [List.all_append, h1.1, hih.1]; rfl
      · rw [ls0SplitStepsValid_append, h1.2.1, hih.2.1]; rfl
      · rw [List.length_append, List.length_cons, Nat.mul_succ]
        have hl1 := h1.2.2.1; have hl2 := hih.2.2.1; dsimp only [emitted, outIdx] at hl2 ⊢; omega
      · rw [hih.2.2.2.1, List.length_append, List.length_singleton, List.length_cons]; omega
      · intro i hi
        simp only [List.length_append, List.length_cons, List.length_map] at hi ⊢
        have hi' : i < (prevCl ++ [s.clause]).length + rest.length := by
          rw [List.length_append, List.length_singleton]; omega
        obtain ⟨hli, hlinei⟩ := hih.2.2.2.2 i hi'
        refine ⟨by dsimp only [emitted, outIdx] at hli ⊢; omega, ?_⟩
        rw [ls0SplitRun_append, hlinei]
        congr 2; simp [List.append_assoc]

/-- Compile any general DAG Resolution refutation `π : DAGResProof cnf` into a pure `LS₀` (`N₀`) DAG
refutation `PureLS0DAGProof cnf` (using zero CG divisions or general split cuts) in polynomial size. -/
def dagRes_to_pureLS0DAG {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) : PureLS0DAGProof cnf :=
  let compiled := dagResStepsCompileAux π.steps [] [] 0
  let hspec := dagResStepsCompileAux_spec cnf π.steps [] [] [] π.valid rfl
    (fun _ h => False.elim (Nat.not_lt_zero _ h))
  let finIdx := compiled.2.getD (π.steps.length - 1) 0
  let lastStep : LS0SplitDAGStep n := .scale 1 finIdx
  let stepsAll := compiled.1 ++ [lastStep]
  { steps := stepsAll
    valid := by
      have hsp := hspec
      simp only [List.length_nil] at hsp
      have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
      have hlt := (hsp.2.2.2.2 (π.steps.length - 1) (by omega)).1
      dsimp only [stepsAll, compiled, finIdx, lastStep] at hlt ⊢
      rw [ls0SplitStepsValid_append_singleton, hsp.2.1, Bool.true_and]
      simp only [LS0SplitDAGStep.isValid, Bool.and_eq_true, decide_eq_true_eq]
      rw [ls0SplitRun_length, List.length_nil, Nat.zero_add]
      exact ⟨by omega, zero_le_one⟩
    nonempty := by simp [stepsAll]
    last_contra := by
      have hsp := hspec
      simp only [List.length_nil] at hsp
      have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
      have hget := (hsp.2.2.2.2 (π.steps.length - 1) (by omega)).2
      have hcl_last : (π.steps.map DAGResStep.clause).getD (π.steps.length - 1) [] = [] := by
        have hgl := π.last_nil
        rw [List.getLast_eq_getElem π.nonempty] at hgl
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem (by omega : π.steps.length - 1 < π.steps.length), Option.map_some,
          Option.getD_some]
        exact hgl
      rw [List.nil_append, hcl_last] at hget
      have heq_len : stepsAll.length - 1 = ([] : List (QLineq n)).length + compiled.1.length := by
        simp [stepsAll]
      dsimp only [stepsAll]
      rw [heq_len, ls0SplitRun_append_singleton_getD]
      dsimp only [lastStep, LS0SplitDAGStep.ineq, compiled, finIdx]
      rw [hget]
      dsimp only [QLineq.scale, QLineq.ofCPLineq, canonClauseIneq]
      have hntnil : clauseIsTaut ([] : Clause n) = false := by
        simp [clauseIsTaut, clauseHasPos, memBool]
      simp only [hntnil, Bool.false_eq_true, ↓reduceIte, QLineq.isContradiction, Bool.and_eq_true,
        List.all_eq_true, decide_eq_true_eq]
      refine ⟨fun v _ => by simp [clauseHasPos, clauseHasNeg, memBool], ?_⟩
      have hz : intSum (List.finRange n)
          (fun v => if clauseHasNeg ([] : Clause n) v = true then (1 : Int) else 0) = 0 := by
        have hcon : intSum (List.finRange n)
            (fun v => if clauseHasNeg ([] : Clause n) v = true then (1 : Int) else 0) =
            intSum (List.finRange n) (fun _ => (0 : Int)) :=
          PNP.ThresholdAndNaturalProofsFrontier.intSum_congr fun _ _ => rfl
        rw [hcon, PNP.ThresholdAndNaturalProofsFrontier.intSum_const, Int.mul_zero]
      rw [hz]; norm_num
    pure_ls0 := by
      have hsp := hspec; simp only [List.length_nil] at hsp
      dsimp only [stepsAll, compiled]; rw [List.all_append, hsp.1]; rfl }

/-- **DAG Resolution Embeds Polynomially in Pure `LS₀` (`DAGRes ≤_p Pure-LS₀`):**
Every general DAG Resolution refutation embeds in `PureLS0DAGProof` with zero CG divisions or general splits. -/
theorem dagRes_embeds_in_pureLS0DAG : PSimulates pureLS0DAGSystem dagResSystem := by
  refine ⟨11, 3, fun {n cnf} π => ?_⟩
  refine ⟨dagRes_to_pureLS0DAG π, ?_⟩
  have hspec := (dagResStepsCompileAux_spec cnf π.steps [] [] [] π.valid rfl
    (fun _ h => False.elim (Nat.not_lt_zero _ h))).2.2.1
  simp only [List.length_nil] at hspec
  change (dagRes_to_pureLS0DAG π).steps.length ≤ 11 * (π.steps.length + cnfSize cnf + n + 2) ^ 3
  dsimp only [dagRes_to_pureLS0DAG]
  rw [List.length_append, List.length_singleton]
  let S := π.steps.length + cnfSize cnf + n + 2
  have hle : (6 * n + 3) * n + 6 * n + 10 ≤ 10 * (n + 2) ^ 2 := by nlinarith
  have hm1 : (n + 2) ^ 2 ≤ S ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hm2 : π.steps.length ≤ S := by omega
  have hmul : 10 * (n + 2) ^ 2 * π.steps.length ≤ 10 * S ^ 2 * S :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 10 hm1) hm2
  have hpow : 10 * S ^ 2 * S + 1 ≤ 11 * S ^ 3 := by
    have hs1 : 1 ≤ S ^ 3 := Nat.one_le_pow 3 S (by omega)
    nlinarith
  have hstep : (dagResStepsCompileAux π.steps [] [] 0).1.length ≤ 10 * (n + 2) ^ 2 * π.steps.length :=
    Nat.le_trans hspec (Nat.mul_le_mul_right _ hle)
  dsimp only [S] at hmul hpow; omega

private def phpHoleBoundLine (n : Nat) (j : Fin n) (k : Nat) : QLineq ((n + 1) * n) :=
  { coeffs := fun v =>
      if ∃ i : Fin (n + 1), i.val ≤ k ∧ phpVar n i j = v then -1 else 0
    rhs := -1 }

private def phpHoleInjSumAux (n : Nat) (j : Fin n) (k1 : Fin (n + 1)) (baseIdx : Nat) :
    (m : Nat) → m < k1.val → List (LS0SplitDAGStep ((n + 1) * n)) × Nat
  | 0, hm =>
      ([.axiomClause (phpInjectivityClause n ⟨0, Nat.lt_trans hm k1.isLt⟩ k1 j)], baseIdx)
  | m + 1, hm =>
      let r := phpHoleInjSumAux n j k1 baseIdx m (Nat.lt_trans (Nat.lt_succ_self _) hm)
      let im : Fin (n + 1) := ⟨m + 1, Nat.lt_trans hm k1.isLt⟩
      let clIdx := baseIdx + r.1.length
      (r.1 ++ [.axiomClause (phpInjectivityClause n im k1 j), .add r.2 clIdx], clIdx + 1)

private theorem phpHoleInjSumAux_spec (n : Nat) (j : Fin n) (k1 : Fin (n + 1))
    (prev : List (QLineq ((n + 1) * n))) :
    ∀ (m : Nat) (hm : m < k1.val),
      let res := phpHoleInjSumAux n j k1 prev.length m hm
      res.1.all LS0SplitDAGStep.isPureLS0 = true ∧
      ls0SplitStepsValid (phpCNF n) prev res.1 = true ∧
      res.1.length ≤ 2 * m + 1 ∧
      res.2 < prev.length + res.1.length ∧
      (ls0SplitRun prev res.1).getD res.2 (.zero ((n + 1) * n)) =
        (phpHoleBoundLine n j m).addVarTerm (phpVar n k1 j) (-((m + 1 : Nat) : ℚ)) (-((m : Nat) : ℚ)) := by
  intro m
  induction m with
  | zero =>
      intro hm
      dsimp only [phpHoleInjSumAux]
      let i0 : Fin (n + 1) := ⟨0, Nat.lt_trans hm k1.isLt⟩
      have hmem : phpInjectivityClause n i0 k1 j ∈ phpCNF n := phpInjectivityClause_mem_phpCNF hm j
      refine ⟨rfl, ?_, by simp, by simp, ?_⟩
      · dsimp only [i0] at hmem
        simp only [ls0SplitStepsValid, LS0SplitDAGStep.isValid, Bool.and_true, decide_eq_true_eq]
        exact hmem
      · dsimp only [ls0SplitRun, LS0SplitDAGStep.ineq]
        rw [getD_append_self]
        ext v
        · dsimp only [QLineq.ofClause, QLineq.ofCPLineq, clauseToCPLineq, phpInjectivityClause,
            QLineq.addVarTerm, phpHoleBoundLine]
          have hcon : (intSum ([⟨phpVar n i0 j, false⟩, ⟨phpVar n k1 j, false⟩] : Clause ((n + 1) * n))
              (fun l => if l.var == v then if l.sign then (1 : Int) else -1 else 0) : Int) =
              (if phpVar n i0 j = v then (-1 : Int) else 0) +
              (if phpVar n k1 j = v then (-1 : Int) else 0) := by
            rw [intSum_cons, intSum_cons, intSum_nil, Int.add_zero]
            by_cases h1 : phpVar n i0 j = v <;> by_cases h2 : phpVar n k1 j = v <;> simp [h1, h2]
          rw [hcon]
          have hne : phpVar n i0 j ≠ phpVar n k1 j := fun heq => by
            have := congrArg Fin.val (phpVar_inj heq).1; dsimp only [i0] at this; omega
          have hi0 : i0 = (0 : Fin (n + 1)) := rfl
          rw [hi0] at hne
          by_cases h1 : phpVar n i0 j = v
          · rw [hi0] at h1
            have h1' : v = phpVar n 0 j := h1.symm
            rw [h1']
            have hne_beq : (phpVar n k1 j == phpVar n 0 j) = false := beq_false_of_ne (Ne.symm hne)
            have hex0 : ∃ i : Fin (n + 1), i.val ≤ 0 ∧ phpVar n i j = phpVar n 0 j := ⟨0, le_refl _, rfl⟩
            simp [hne, Ne.symm hne, hne_beq, hex0, hi0]
          · rw [hi0] at h1
            by_cases h2 : phpVar n k1 j = v
            · rw [← h2]
              have hne_beq : (phpVar n 0 j == phpVar n k1 j) = false := beq_false_of_ne hne
              have hk : ¬∃ i : Fin (n + 1), i.val ≤ 0 ∧ phpVar n i j = phpVar n k1 j := by
                rintro ⟨i, hi0', hiv⟩
                have hi : i = 0 := Fin.ext (Nat.le_zero.mp hi0')
                exact hne (hi ▸ hiv)
              simp [h1, Ne.symm h1, hne, Ne.symm hne, hne_beq, hk, hi0]
            · have hnex : ¬∃ i : Fin (n + 1), i.val ≤ 0 ∧ phpVar n i j = v := by
                rintro ⟨i, hi0', hiv⟩
                have hi : i = 0 := Fin.ext (Nat.le_zero.mp hi0')
                exact h1 (hi ▸ hiv)
              simp [h1, Ne.symm h1, h2, Ne.symm h2, hnex, hi0]
        · dsimp only [QLineq.ofClause, QLineq.ofCPLineq, clauseToCPLineq, phpInjectivityClause,
            QLineq.addVarTerm, phpHoleBoundLine]
          rw [intSum_cons, intSum_cons, intSum_nil]; simp
  | succ m' ihm =>
      intro hm
      dsimp only [phpHoleInjSumAux]
      have hm' : m' < k1.val := Nat.lt_trans (Nat.lt_succ_self _) hm
      have hsub := ihm hm'
      let sub := (phpHoleInjSumAux n j k1 prev.length m' hm').1
      let prevSum := (phpHoleInjSumAux n j k1 prev.length m' hm').2
      let im : Fin (n + 1) := ⟨m' + 1, Nat.lt_trans hm k1.isLt⟩
      let prev1 := ls0SplitRun prev sub
      have hp1len : prev1.length = prev.length + sub.length := ls0SplitRun_length prev sub
      let cl := phpInjectivityClause n im k1 j
      have hp1v : ls0SplitStepsValid (phpCNF n) prev1 [.axiomClause cl, .add prevSum prev1.length] = true := by
        rw [ls0SplitStepsValid_pair]
        simp only [LS0SplitDAGStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.length_append,
          List.length_singleton]
        refine ⟨phpInjectivityClause_mem_phpCNF hm j, ?_, Nat.lt_succ_self _⟩
        rw [hp1len]; exact Nat.lt_trans hsub.2.2.2.1 (Nat.lt_succ_self _)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [List.all_append, hsub.1]; rfl
      · rw [ls0SplitStepsValid_append, hsub.2.1, Bool.true_and, ← hp1len]; exact hp1v
      · rw [List.length_append, List.length_cons, List.length_singleton]
        have := hsub.2.2.1; dsimp only [sub] at *; omega
      · rw [List.length_append, List.length_cons, List.length_singleton]
        have := hsub.2.2.2.1; dsimp only [sub, prevSum] at *; omega
      · rw [ls0SplitRun_append]
        change (ls0SplitRun prev1 [.axiomClause cl, .add prevSum (prev.length + sub.length)]).getD
          (prev.length + sub.length + 1) (.zero _) = _
        rw [← hp1len]
        dsimp only [ls0SplitRun, LS0SplitDAGStep.ineq]
        have hlen2 : prev1.length + 1 = (prev1 ++ [QLineq.ofClause cl]).length := by simp
        rw [hlen2, getD_append_self]
        have hprevS : (prev1 ++ [QLineq.ofClause cl]).getD prevSum (.zero _) =
            (phpHoleBoundLine n j m').addVarTerm (phpVar n k1 j) (-((m' + 1 : Nat) : ℚ)) (-((m' : Nat) : ℚ)) := by
          rw [getD_append_lt _ _ _ (by rw [hp1len]; exact hsub.2.2.2.1)]; exact hsub.2.2.2.2
        rw [hprevS, getD_append_self]
        ext v
        · dsimp only [QLineq.add, QLineq.ofClause, QLineq.ofCPLineq, clauseToCPLineq, cl,
            phpInjectivityClause, QLineq.addVarTerm, phpHoleBoundLine]
          have hcon : (intSum ([⟨phpVar n im j, false⟩, ⟨phpVar n k1 j, false⟩] : Clause ((n + 1) * n))
              (fun l => if l.var == v then if l.sign then (1 : Int) else -1 else 0) : Int) =
              (if phpVar n im j = v then (-1 : Int) else 0) +
              (if phpVar n k1 j = v then (-1 : Int) else 0) := by
            rw [intSum_cons, intSum_cons, intSum_nil, Int.add_zero]
            by_cases h1 : phpVar n im j = v <;> by_cases h2 : phpVar n k1 j = v <;> simp [h1, h2]
          rw [hcon]
          have hne : phpVar n im j ≠ phpVar n k1 j := fun heq => by
            have := congrArg Fin.val (phpVar_inj heq).1; dsimp only [im] at this; omega
          by_cases h1 : phpVar n im j = v
          · subst h1
            have hn_old : ¬∃ i : Fin (n + 1), i.val ≤ m' ∧ phpVar n i j = phpVar n im j := by
              rintro ⟨i, him', hiv⟩
              have := congrArg Fin.val (phpVar_inj hiv).1; dsimp only [im] at this; omega
            have hy_new : ∃ i : Fin (n + 1), i.val ≤ m' + 1 ∧ phpVar n i j = phpVar n im j :=
              ⟨im, le_refl _, rfl⟩
            simp [hne, Ne.symm hne, hn_old, hy_new]
          · by_cases h2 : phpVar n k1 j = v
            · subst h2
              have hn_old : ¬∃ i : Fin (n + 1), i.val ≤ m' ∧ phpVar n i j = phpVar n k1 j := by
                rintro ⟨i, him', hiv⟩; have := congrArg Fin.val (phpVar_inj hiv).1; omega
              have hn_new : ¬∃ i : Fin (n + 1), i.val ≤ m' + 1 ∧ phpVar n i j = phpVar n k1 j := by
                rintro ⟨i, him', hiv⟩; have := congrArg Fin.val (phpVar_inj hiv).1; omega
              simp [h1, Ne.symm h1, hn_old, hn_new]; ring
            · have heqv : (∃ i : Fin (n + 1), i.val ≤ m' + 1 ∧ phpVar n i j = v) ↔
                  (∃ i : Fin (n + 1), i.val ≤ m' ∧ phpVar n i j = v) := by
                constructor
                · rintro ⟨i, hi, hiv⟩
                  have hne_i : i.val ≠ m' + 1 := fun e =>
                    h1 (by have hi' : i = im := Fin.ext (by dsimp only [im]; exact e); rw [← hi']; exact hiv)
                  exact ⟨i, by omega, hiv⟩
                · rintro ⟨i, hi, hiv⟩; exact ⟨i, by omega, hiv⟩
              by_cases hex : ∃ i : Fin (n + 1), i.val ≤ m' ∧ phpVar n i j = v
              · simp [h1, Ne.symm h1, h2, Ne.symm h2, hex, heqv.mpr hex, im]
              · have hnx : ¬∃ i : Fin (n + 1), i.val ≤ m' + 1 ∧ phpVar n i j = v := fun h => hex (heqv.mp h)
                simp [h1, Ne.symm h1, h2, Ne.symm h2, hex, hnx, im]
        · dsimp only [QLineq.add, QLineq.ofClause, QLineq.ofCPLineq, clauseToCPLineq, cl,
            phpInjectivityClause, QLineq.addVarTerm, phpHoleBoundLine]
          rw [intSum_cons, intSum_cons, intSum_nil]; push_cast; ring

private def phpHolePrefixAux (n : Nat) (j : Fin n) (baseIdx : Nat) :
    (k : Nat) → k ≤ n → List (LS0SplitDAGStep ((n + 1) * n)) × Nat
  | 0, _hk =>
      ([.axiomUpper (phpVar n ⟨0, Nat.zero_lt_succ n⟩ j)], baseIdx)
  | k + 1, hk =>
      let r1 := phpHolePrefixAux n j baseIdx k (Nat.le_of_succ_le hk)
      let k1 : Fin (n + 1) := ⟨k + 1, Nat.lt_succ_of_le hk⟩
      let r2 := phpHoleInjSumAux n j k1 (baseIdx + r1.1.length) k (Nat.lt_succ_self k)
      let bIdx := baseIdx + r1.1.length + r2.1.length
      (r1.1 ++ r2.1 ++ [.branchVar (phpVar n k1 j) r1.2 r2.2 1 (k : ℚ) (phpHoleBoundLine n j (k + 1))], bIdx)

private theorem phpHolePrefixAux_spec (n : Nat) (j : Fin n) (prev : List (QLineq ((n + 1) * n))) :
    ∀ (k : Nat) (hk : k ≤ n),
      let res := phpHolePrefixAux n j prev.length k hk
      res.1.all LS0SplitDAGStep.isPureLS0 = true ∧
      ls0SplitStepsValid (phpCNF n) prev res.1 = true ∧
      res.1.length ≤ (k + 1) * (2 * k + 1) ∧
      res.2 < prev.length + res.1.length ∧
      (ls0SplitRun prev res.1).getD res.2 (.zero ((n + 1) * n)) = phpHoleBoundLine n j k := by
  intro k
  induction k with
  | zero =>
      intro hk
      dsimp only [phpHolePrefixAux]
      refine ⟨rfl, rfl, by simp, by simp, ?_⟩
      dsimp only [ls0SplitRun, LS0SplitDAGStep.ineq]
      rw [getD_append_self]
      ext v
      · dsimp only [QLineq.varUpper, phpHoleBoundLine]
        let i0 : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
        have hi0 : i0 = (0 : Fin (n + 1)) := rfl
        by_cases hv : v = phpVar n i0 j
        · subst hv
          have hex0 : ∃ i : Fin (n + 1), i.val ≤ 0 ∧ phpVar n i j = phpVar n i0 j := ⟨i0, le_refl _, rfl⟩
          simp [hex0, hi0]
        · rw [hi0] at hv
          have hne : ¬∃ i : Fin (n + 1), i.val ≤ 0 ∧ phpVar n i j = v := by
            rintro ⟨i, hi, hiv⟩
            have hi' : (0 : Fin (n + 1)) = i := Fin.ext (Nat.le_zero.mp hi).symm
            exact hv ((congrArg (fun t => phpVar n t j) hi').trans hiv).symm
          simp [hv, Ne.symm hv, hne, hi0]
      · rfl
  | succ k' ih =>
      intro hk
      dsimp only [phpHolePrefixAux]
      have hk' : k' ≤ n := Nat.le_of_succ_le hk
      have hsub := ih hk'
      let sub := (phpHolePrefixAux n j prev.length k' hk').1
      let prevIdx := (phpHolePrefixAux n j prev.length k' hk').2
      let k1 : Fin (n + 1) := ⟨k' + 1, Nat.lt_succ_of_le hk⟩
      let prev1 := ls0SplitRun prev sub
      have hp1len : prev1.length = prev.length + sub.length := ls0SplitRun_length prev sub
      have hinj := phpHoleInjSumAux_spec n j k1 prev1 k' (Nat.lt_succ_self k')
      rw [hp1len] at hinj
      let injS := (phpHoleInjSumAux n j k1 (prev.length + sub.length) k' (Nat.lt_succ_self k')).1
      let injIdx := (phpHoleInjSumAux n j k1 (prev.length + sub.length) k' (Nat.lt_succ_self k')).2
      let prev2 := ls0SplitRun prev1 injS
      have hp2len : prev2.length = prev1.length + injS.length := ls0SplitRun_length prev1 injS
      let bStep := LS0SplitDAGStep.branchVar (phpVar n k1 j) prevIdx injIdx 1 (k' : ℚ)
        (phpHoleBoundLine n j (k' + 1))
      have heqv_v : ∀ v ≠ phpVar n k1 j,
          (∃ i : Fin (n + 1), i.val ≤ k' + 1 ∧ phpVar n i j = v) ↔
            (∃ i : Fin (n + 1), i.val ≤ k' ∧ phpVar n i j = v) := by
        intro v hv
        constructor
        · rintro ⟨i, hi, hiv⟩
          have hne_i : i.val ≠ k' + 1 := fun e => hv (hiv.symm.trans (congrArg (fun t => phpVar n t j)
            (Fin.ext (by dsimp only [k1]; omega))))
          exact ⟨i, by omega, hiv⟩
        · rintro ⟨i, hi, hiv⟩; exact ⟨i, by omega, hiv⟩
      have hnk : ¬∃ i : Fin (n + 1), i.val ≤ k' ∧ phpVar n i j = phpVar n k1 j := by
        rintro ⟨i, hik, hiv⟩; have := congrArg Fin.val (phpVar_inj hiv).1; dsimp only [k1] at this; omega
      have hyk : ∃ i : Fin (n + 1), i.val ≤ k' + 1 ∧ phpVar n i j = phpVar n k1 j := ⟨k1, le_refl _, rfl⟩
      have hp0_eq : prev2.getD prevIdx (.zero _) =
          (phpHoleBoundLine n j (k' + 1)).addVarTerm (phpVar n k1 j) 1 0 := by
        dsimp only [prev2]
        rw [ls0SplitRun_prefix_getD prev1 _ (by rw [hp1len]; exact hsub.2.2.2.1), hsub.2.2.2.2]
        ext v
        · dsimp only [phpHoleBoundLine, QLineq.addVarTerm]
          by_cases hv : v = phpVar n k1 j
          · subst hv; simp [hnk, hyk]
          · by_cases hex : ∃ i : Fin (n + 1), i.val ≤ k' ∧ phpVar n i j = v
            · simp [hv, hex, (heqv_v v hv).mpr hex]
            · have hnx : ¬∃ i : Fin (n + 1), i.val ≤ k' + 1 ∧ phpVar n i j = v :=
                fun h => hex ((heqv_v v hv).mp h)
              simp [hv, hex, hnx]
        · dsimp only [phpHoleBoundLine, QLineq.addVarTerm]; ring
      have hp1_eq : prev2.getD injIdx (.zero _) =
          (phpHoleBoundLine n j (k' + 1)).addVarTerm (phpVar n k1 j) (-((k' : ℚ))) (-((k' : ℚ))) := by
        dsimp only [prev2]; rw [hinj.2.2.2.2]
        ext v
        · dsimp only [phpHoleBoundLine, QLineq.addVarTerm]
          by_cases hv : v = phpVar n k1 j
          · subst hv; simp [hnk, hyk]
          · by_cases hex : ∃ i : Fin (n + 1), i.val ≤ k' ∧ phpVar n i j = v
            · simp [hv, hex, (heqv_v v hv).mpr hex]
            · have hnx : ¬∃ i : Fin (n + 1), i.val ≤ k' + 1 ∧ phpVar n i j = v :=
                fun h => hex ((heqv_v v hv).mp h)
              simp [hv, hex, hnx]
        · dsimp only [phpHoleBoundLine, QLineq.addVarTerm]
      have hbv : bStep.isValid (phpCNF n) prev2 = true := by
        simp only [bStep, LS0SplitDAGStep.isValid, Bool.and_eq_true, decide_eq_true_eq, QLineq.beq_iff]
        refine ⟨⟨⟨⟨⟨?_, ?_⟩, zero_le_one⟩, Nat.cast_nonneg _⟩, hp0_eq⟩, hp1_eq⟩
        · rw [hp2len, hp1len]
          have hlt := hsub.2.2.2.1; dsimp only [sub, prevIdx] at hlt ⊢; omega
        · rw [hp2len, hp1len]; exact hinj.2.2.2.1
      dsimp only [sub, injS, k1] at hsub hinj
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.all_append, List.all_cons, List.all_nil, hsub.1, hinj.1]; rfl
      · rw [ls0SplitStepsValid_append_singleton, ls0SplitStepsValid_append, hsub.2.1, Bool.true_and,
          hinj.2.1, Bool.true_and]
        dsimp only [prev2, prev1] at hbv
        rw [ls0SplitRun_append]
        exact hbv
      · simp only [List.length_append, List.length_singleton]
        have h1 := hsub.2.2.1; have h2 := hinj.2.2.1; nlinarith
      · simp only [List.length_append, List.length_singleton]; omega
      · rw [Nat.add_assoc, ← List.length_append (as := sub), ls0SplitRun_append_singleton_getD]
        rfl

private def phpAllHolesAux (n : Nat) :
    List (Fin n) → Nat → List (LS0SplitDAGStep ((n + 1) * n)) × Nat
  | [], baseIdx => ([.axiomOne, .scale 0 baseIdx], baseIdx + 1)
  | j :: js, baseIdx =>
      let r1 := phpAllHolesAux n js baseIdx
      let r2 := phpHolePrefixAux n j (baseIdx + r1.1.length) n (le_refl n)
      (r1.1 ++ r2.1 ++ [.add r1.2 r2.2], baseIdx + r1.1.length + r2.1.length)

private def phpAllHolesLine (n : Nat) (js : List (Fin n)) : QLineq ((n + 1) * n) :=
  { coeffs := fun v => if (decodePhpVar n v).2 ∈ js then -1 else 0
    rhs := -((js.length : Nat) : ℚ) }

private theorem phpAllHolesAux_spec (n : Nat) :
    ∀ (js : List (Fin n)), js.Nodup → ∀ (prev : List (QLineq ((n + 1) * n))),
      let res := phpAllHolesAux n js prev.length
      res.1.all LS0SplitDAGStep.isPureLS0 = true ∧
      ls0SplitStepsValid (phpCNF n) prev res.1 = true ∧
      res.1.length ≤ js.length * ((n + 1) * (2 * n + 1) + 1) + 2 ∧
      res.2 < prev.length + res.1.length ∧
      (ls0SplitRun prev res.1).getD res.2 (.zero ((n + 1) * n)) = phpAllHolesLine n js := by
  intro js hnd
  induction js with
  | nil =>
      intro prev
      dsimp only [phpAllHolesAux]
      have hval : ls0SplitStepsValid (phpCNF n) prev [.axiomOne, .scale 0 prev.length] = true := by
        rw [ls0SplitStepsValid_pair]
        simp only [LS0SplitDAGStep.isValid, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq,
          List.length_append, List.length_singleton]
        exact ⟨Nat.lt_succ_self _, le_refl _⟩
      refine ⟨rfl, hval, by simp, by simp, ?_⟩
      dsimp only [ls0SplitRun, LS0SplitDAGStep.ineq]
      have hlen : prev.length + 1 = (prev ++ [QLineq.one _]).length := by simp
      rw [hlen, getD_append_self, getD_append_self]
      ext v <;> simp [QLineq.scale, QLineq.one, phpAllHolesLine]
  | cons j rest ih =>
      intro prev
      obtain ⟨hjnin, hrestnd⟩ := List.nodup_cons.mp hnd
      have hsub := ih hrestnd prev
      dsimp only [phpAllHolesAux]
      let sub := (phpAllHolesAux n rest prev.length).1
      let prevIdx := (phpAllHolesAux n rest prev.length).2
      let prev1 := ls0SplitRun prev sub
      have hp1len : prev1.length = prev.length + sub.length := ls0SplitRun_length prev sub
      have hj := phpHolePrefixAux_spec n j prev1 n (le_refl n)
      rw [hp1len] at hj
      let hjS := (phpHolePrefixAux n j (prev.length + sub.length) n (le_refl n)).1
      let jIdx := (phpHolePrefixAux n j (prev.length + sub.length) n (le_refl n)).2
      let prev2 := ls0SplitRun prev1 hjS
      have hp2len : prev2.length = prev1.length + hjS.length := ls0SplitRun_length prev1 hjS
      have hadv : (LS0SplitDAGStep.add (n := (n + 1) * n) prevIdx jIdx).isValid (phpCNF n) prev2 = true := by
        simp only [LS0SplitDAGStep.isValid, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨?_, ?_⟩
        · rw [hp2len, hp1len]; have hlt := hsub.2.2.2.1; dsimp only [sub, prevIdx] at hlt ⊢; omega
        · rw [hp2len, hp1len]; exact hj.2.2.2.1
      dsimp only [sub, hjS] at hsub hj
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.all_append, List.all_cons, List.all_nil, hsub.1, hj.1]; rfl
      · rw [ls0SplitStepsValid_append_singleton, ls0SplitStepsValid_append, hsub.2.1, Bool.true_and,
          hj.2.1, Bool.true_and]
        dsimp only [prev2, prev1] at hadv
        rw [← ls0SplitRun_append] at hadv
        exact hadv
      · rw [List.length_append, List.length_append, List.length_singleton, List.length_cons]
        exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add hsub.2.2.1 hj.2.2.1) 1) (le_of_eq (by ring))
      · simp only [List.length_append, List.length_singleton]; omega
      · rw [Nat.add_assoc, ← List.length_append (as := sub), ls0SplitRun_append_singleton_getD]
        dsimp only [LS0SplitDAGStep.ineq]
        rw [ls0SplitRun_append]
        have hp_get : prev2.getD prevIdx (.zero _) = phpAllHolesLine n rest := by
          dsimp only [prev2]
          rw [ls0SplitRun_prefix_getD prev1 _ (by rw [hp1len]; exact hsub.2.2.2.1), hsub.2.2.2.2]
        rw [hp_get, hj.2.2.2.2]
        ext v
        · dsimp only [QLineq.add, phpAllHolesLine, phpHoleBoundLine]
          let i := (decodePhpVar n v).1
          let jv := (decodePhpVar n v).2
          have hv : v = phpVar n i jv := (phpVar_decodePhpVar n v).symm
          by_cases hjv : jv = j
          · have hex : ∃ i' : Fin (n + 1), i'.val ≤ n ∧ phpVar n i' j = v :=
              ⟨i, Nat.lt_succ_iff.mp i.isLt, by rw [← hjv]; exact hv.symm⟩
            simp [List.mem_cons, hjv, hjnin, hex, jv]
          · have hnex : ¬∃ i' : Fin (n + 1), i'.val ≤ n ∧ phpVar n i' j = v := by
              rintro ⟨i', _, hiv⟩; exact hjv (phpVar_inj (hiv.trans hv)).2.symm
            simp [List.mem_cons, hjv, hnex, jv]
        · dsimp only [QLineq.add, phpAllHolesLine, phpHoleBoundLine]
          rw [List.length_cons]; push_cast; ring

private def phpAllPigeonsAux (n : Nat) :
    List (Fin (n + 1)) → Nat → List (LS0SplitDAGStep ((n + 1) * n)) × Nat
  | [], baseIdx => ([.axiomOne, .scale 0 baseIdx], baseIdx + 1)
  | i :: is, baseIdx =>
      let r := phpAllPigeonsAux n is baseIdx
      let clIdx := baseIdx + r.1.length
      (r.1 ++ [.axiomClause (phpTotalityClause n i), .add r.2 clIdx], clIdx + 1)

private def phpAllPigeonsLine (n : Nat) (is : List (Fin (n + 1))) : QLineq ((n + 1) * n) :=
  { coeffs := fun v => if (decodePhpVar n v).1 ∈ is then 1 else 0
    rhs := (is.length : ℚ) }

private theorem phpAllPigeonsAux_spec (n : Nat) :
    ∀ (is : List (Fin (n + 1))), is.Nodup → ∀ (prev : List (QLineq ((n + 1) * n))),
      let res := phpAllPigeonsAux n is prev.length
      res.1.all LS0SplitDAGStep.isPureLS0 = true ∧
      ls0SplitStepsValid (phpCNF n) prev res.1 = true ∧
      res.1.length ≤ 2 * is.length + 2 ∧
      res.2 < prev.length + res.1.length ∧
      (ls0SplitRun prev res.1).getD res.2 (.zero ((n + 1) * n)) = phpAllPigeonsLine n is := by
  intro is hnd
  induction is with
  | nil =>
      intro prev
      dsimp only [phpAllPigeonsAux]
      have hval : ls0SplitStepsValid (phpCNF n) prev [.axiomOne, .scale 0 prev.length] = true := by
        rw [ls0SplitStepsValid_pair]
        simp only [LS0SplitDAGStep.isValid, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq,
          List.length_append, List.length_singleton]
        exact ⟨Nat.lt_succ_self _, le_refl _⟩
      refine ⟨rfl, hval, by simp, by simp, ?_⟩
      dsimp only [ls0SplitRun, LS0SplitDAGStep.ineq]
      have hlen : prev.length + 1 = (prev ++ [QLineq.one _]).length := by simp
      rw [hlen, getD_append_self, getD_append_self]
      ext v <;> simp [QLineq.scale, QLineq.one, phpAllPigeonsLine]
  | cons i rest ih =>
      intro prev
      obtain ⟨hinin, hrestnd⟩ := List.nodup_cons.mp hnd
      have hsub := ih hrestnd prev
      dsimp only [phpAllPigeonsAux]
      let sub := (phpAllPigeonsAux n rest prev.length).1
      let prevIdx := (phpAllPigeonsAux n rest prev.length).2
      let prev1 := ls0SplitRun prev sub
      have hp1len : prev1.length = prev.length + sub.length := ls0SplitRun_length prev sub
      have hp1v : ls0SplitStepsValid (phpCNF n) prev1
          [.axiomClause (phpTotalityClause n i), .add prevIdx prev1.length] = true := by
        rw [ls0SplitStepsValid_pair]
        simp only [LS0SplitDAGStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.length_append,
          List.length_singleton]
        exact ⟨phpTotalityClause_mem_phpCNF n i,
          Nat.lt_trans (by rw [hp1len]; exact hsub.2.2.2.1) (Nat.lt_succ_self _), Nat.lt_succ_self _⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [List.all_append, hsub.1]; rfl
      · rw [ls0SplitStepsValid_append, hsub.2.1, Bool.true_and, ← hp1len]; exact hp1v
      · simp only [List.length_append, List.length_cons, List.length_singleton]
        exact Nat.le_trans (Nat.add_le_add_right hsub.2.2.1 (1 + 1)) (by omega)
      · simp only [List.length_append, List.length_cons, List.length_singleton]
        have hlt := hsub.2.2.2.1; omega
      · rw [ls0SplitRun_append]
        change (ls0SplitRun prev1 [.axiomClause (phpTotalityClause n i), .add prevIdx (prev.length + sub.length)]).getD
          (prev.length + sub.length + 1) (.zero _) = _
        rw [← hp1len]
        dsimp only [ls0SplitRun, LS0SplitDAGStep.ineq]
        have hlen2 : prev1.length + 1 = (prev1 ++ [QLineq.ofClause (phpTotalityClause n i)]).length := by simp
        rw [hlen2, getD_append_self]
        have hp_get : (prev1 ++ [QLineq.ofClause (phpTotalityClause n i)]).getD prevIdx (.zero _) =
            phpAllPigeonsLine n rest := by
          rw [getD_append_lt _ _ _ (by rw [hp1len]; exact hsub.2.2.2.1)]; exact hsub.2.2.2.2
        rw [hp_get, getD_append_self]
        ext v
        · dsimp only [QLineq.add, phpAllPigeonsLine, QLineq.ofClause, QLineq.ofCPLineq, clauseToCPLineq,
            phpTotalityClause]
          have hcon : (intSum ((List.finRange n).map fun j => ({ var := phpVar n i j, sign := true } :
              Lit ((n + 1) * n)))
              (fun l => if l.var == v then if l.sign then (1 : Int) else -1 else 0) : Int) =
              if (decodePhpVar n v).1 = i then 1 else 0 := by
            have hmap : intSum ((List.finRange n).map fun j => ({ var := phpVar n i j, sign := true } :
                Lit ((n + 1) * n)))
                (fun l => if l.var == v then if l.sign then (1 : Int) else -1 else 0) =
                intSum (List.finRange n) (fun j => if j = (decodePhpVar n v).2 then
                  (if (decodePhpVar n v).1 = i then (1 : Int) else 0) else 0) := by
              clear hsub hp1v
              induction (List.finRange n) with
              | nil => rfl
              | cons j js ihj =>
                  rw [List.map_cons, intSum_cons, intSum_cons, ihj]; congr 1
                  have hv : v = phpVar n (decodePhpVar n v).1 (decodePhpVar n v).2 :=
                    (phpVar_decodePhpVar n v).symm
                  by_cases hjv : j = (decodePhpVar n v).2 <;> by_cases hiv : (decodePhpVar n v).1 = i
                  · rw [← hjv, hiv] at hv; subst hv; simp
                  · have hne : phpVar n i j ≠ v := fun e => hiv (phpVar_inj (e.trans hv)).1.symm
                    rw [beq_false_of_ne hne]; simp [hjv, hiv]
                  · have hne : phpVar n i j ≠ v := fun e => hjv (phpVar_inj (e.trans hv)).2
                    rw [beq_false_of_ne hne]; simp [hjv]
                  · have hne : phpVar n i j ≠ v := fun e => hjv (phpVar_inj (e.trans hv)).2
                    rw [beq_false_of_ne hne]; simp [hjv]
            rw [hmap, intSum_ite_eq_of_nodup (List.nodup_finRange n) (List.mem_finRange _)]
          rw [hcon]
          by_cases hiv : (decodePhpVar n v).1 = i
          · simp [List.mem_cons, hiv, hinin]
          · simp [List.mem_cons, hiv]
        · dsimp only [QLineq.add, phpAllPigeonsLine, QLineq.ofClause, QLineq.ofCPLineq, clauseToCPLineq,
            phpTotalityClause]
          have hz : intSum ((List.finRange n).map fun j => ({ var := phpVar n i j, sign := true } :
              Lit ((n + 1) * n))) (fun l => if l.sign then (0 : Int) else 1) = 0 := by
            clear hsub hp1v
            induction (List.finRange n) with
            | nil => rfl
            | cons j js ihj => rw [List.map_cons, intSum_cons, ihj]; rfl
          rw [hz, List.length_cons]; push_cast; ring

/-- **Polynomial-Size `O(n³)` Pure `LS₀` (`N₀`) DAG Refutation of `PHP(n + 1, n)`:**
Unlike `DAGRes` or `TreeSA` (which require `2^{Ω(n)}` size on `phpCNF n`), pure `LS₀` without CG
division or general split cuts admits an explicit `≤ 4 * (n + 1) ^ 3 + 10` DAG refutation. -/
theorem php_pureLS0DAG_poly_size (n : Nat) :
    ∃ π : PureLS0DAGProof (phpCNF n), π.size ≤ 4 * (n + 1) ^ 3 + 10 := by
  let holes := phpAllHolesAux n (List.finRange n) 0
  have hh := phpAllHolesAux_spec n (List.finRange n) (List.nodup_finRange n) []
  simp only [List.length_nil] at hh
  let prev1 := ls0SplitRun [] holes.1
  have hp1len : prev1.length = holes.1.length := by
    dsimp only [prev1]; rw [ls0SplitRun_length, List.length_nil, Nat.zero_add]
  let pigs := phpAllPigeonsAux n (List.finRange (n + 1)) holes.1.length
  have hp := phpAllPigeonsAux_spec n (List.finRange (n + 1)) (List.nodup_finRange (n + 1)) prev1
  rw [hp1len] at hp
  let prev2 := ls0SplitRun prev1 pigs.1
  have hp2len : prev2.length = holes.1.length + pigs.1.length := by
    dsimp only [prev2]; rw [ls0SplitRun_length, hp1len]
  let stepsAll := holes.1 ++ pigs.1 ++ [.add holes.2 pigs.2]
  refine ⟨{
    steps := stepsAll
    valid := by
      dsimp only [stepsAll]
      rw [ls0SplitStepsValid_append_singleton, ls0SplitStepsValid_append, hh.2.1, Bool.true_and,
        hp.2.1, Bool.true_and]
      simp only [LS0SplitDAGStep.isValid, Bool.and_eq_true, decide_eq_true_eq]
      have h1 := hh.2.2.2.1; have h2 := hp.2.2.2.1
      dsimp only [holes, pigs] at h1 h2 ⊢
      rw [ls0SplitRun_length, List.length_append, List.length_nil, Nat.zero_add]
      omega
    nonempty := by simp [stepsAll]
    last_contra := by
      have heq_len : stepsAll.length - 1 = ([] : List (QLineq ((n + 1) * n))).length + (holes.1 ++ pigs.1).length := by
        simp [stepsAll]
      dsimp only [stepsAll]
      rw [heq_len, ls0SplitRun_append_singleton_getD]
      dsimp only [LS0SplitDAGStep.ineq]
      rw [ls0SplitRun_append]
      have h1 : (ls0SplitRun prev1 pigs.1).getD holes.2 (.zero _) = phpAllHolesLine n (List.finRange n) := by
        dsimp only [prev1]
        rw [ls0SplitRun_prefix_getD (ls0SplitRun [] holes.1) _
          (by rw [ls0SplitRun_length, List.length_nil, Nat.zero_add]
              exact Nat.lt_of_lt_of_eq hh.2.2.2.1 (Nat.zero_add _)),
          hh.2.2.2.2]
      dsimp only [prev1] at hp
      rw [h1, hp.2.2.2.2]
      dsimp only [QLineq.add, phpAllHolesLine, phpAllPigeonsLine, QLineq.isContradiction]
      rw [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.length_finRange, List.length_finRange]
      refine ⟨fun v _ => decide_eq_true (by simp [List.mem_finRange]), ?_⟩
      push_cast; linarith
    pure_ls0 := by
      dsimp only [stepsAll, holes, pigs] at *
      simp only [List.all_append, List.all_cons, List.all_nil, hh.1, hp.1]; rfl
  }, ?_⟩
  change stepsAll.length ≤ 4 * (n + 1) ^ 3 + 10
  dsimp only [stepsAll]
  rw [List.length_append, List.length_append, List.length_singleton]
  have hhl := hh.2.2.1; have hpl := hp.2.2.1
  rw [List.length_finRange] at hhl hpl
  dsimp only [holes, pigs] at hhl hpl ⊢
  have hb : n * ((n + 1) * (2 * n + 1) + 1) + 2 + (2 * (n + 1) + 2) + 1 ≤ 4 * (n + 1) ^ 3 + 10 := by
    nlinarith
  omega

end PNP.LSAndLSPlusDAGProofCore
