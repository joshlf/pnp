/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BussFregePHPPolyProof

/-!
# Bounded-Depth Propositional Sequent Calculus `LK_d`, Restrictions, & Mutual Simulations

This module formalizes Jan Krajíček's bounded-depth propositional sequent calculus `LK_d`
(*Lower Bounds to the Size of Constant-Depth Propositional Proofs*, J. Symbolic Logic 59(1):73–86,
1994, `doi:10.2307/2275250`) with unbounded fan-in conjunctions (`bigAnd`) and disjunctions
(`bigOr`), explicit logical alternation depth `≤ d`, soundness, closure under partial
truth assignments (restrictions), and constructive mutual polynomial simulations:

- `LK_d ≡_p AC⁰_d-Frege` for every `d ≥ 1` at the **exact same depth `d`**, connecting cleanly to
  `PNP.ParisWilkieAC0FregeCore.ac0PKFregeSystem` (while `LK_0` embeds CNF clauses directly as
  depth-`0` sequents of atomic variables; its mutual `p`-simulation with `DAGRes` is established in
  `PNP.KrajicekSipserAndDepthHierarchyCore`).

All definitions in this module are computable and all theorems rely only on standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main Components

1. **Unbounded-Fan-In Formula Algebra & Partial Restrictions (`Section 1`):**
   - `LKFormula n` over `{var, const, neg, bigAnd, bigOr}` with computable structural `DecidableEq`,
     Boolean evaluation `LKFormula.eval`, logical alternation depth `LKFormula.depth`, AST symbol
     size `LKFormula.size`, and depth-preserving De Morgan dualization `LKFormula.dualNeg`.
   - `LKRestriction n` (partial truth assignments `Fin n → Option Bool`), syntactic formula
     restriction `LKFormula.restrict`, exact semantic agreement (`LKFormula.eval_restrict`), and
     depth/size non-increase (`LKFormula.depth_restrict_le`, `LKFormula.size_restrict_le`).
2. **Bounded-Depth Sequent Calculus `LK_d` & Soundness (`Section 2`):**
   - Two-sided sequents `LKSequent n`, depth-`0` clause embedding `clauseToLKSequent` (bounded by
     size `2 * n + 1` regardless of duplicate literals), full DAG Gentzen rules `LKStep n`
     (`ax`, `hyp`, `constFalseL`, `constTrueR`, `struct`, `cut`, `negL`, `negR`, `bigAndL`,
     `bigAndR`, `bigOrL`, `bigOrR`), and `LKDerivation` / `LKRefutation` packaged as
     `lkSystem d : CNFProofSystem`.
   - Soundness (`lkDerivation_sound`, `lkRefutation_sound`), explicit structural
     combinators on `LKBuilder` (weakening, contraction), and depth monotonicity
     (`lkSystem_p_simulates_of_le`).
3. **Closure Under Partial Truth Assignments (`Section 3`):**
   - `restrictClause`, `restrictCNF`, and `lkDerivation_restrict`: every depth-`d` `LK` derivation
     from `cnf` restricts to a depth-`≤ d` `LK` derivation from `restrictCNF ρ cnf` with linear
     symbol-size bound.
4. **Exact Mutual `p`-Simulation `LK_d ≡_p AC⁰_d`-Frege (`Section 4`):**
   - Exact depth/size/semantics-preserving bijection `lkToAC02` / `ac02ToLK` with XOR-free
     `AC02Formula n`.
   - `lk_to_ac0Frege_poly` (`d ≥ 1`) and `ac0Frege_to_lk_poly` (all `d`), yielding
     `lk_p_equiv_ac0PKFrege`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BoundedDepthSequentLKCore

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.BussFregePHP

/-! ## Section 1: Unbounded-Fan-In Formula Algebra (`LKFormula`) & Partial Restrictions -/

/-- Unbounded-fan-in propositional formulas over `n` Boolean variables for Krajíček's bounded-depth
sequent calculus `LK_d`. -/
inductive LKFormula (n : Nat) where
  | var (v : Fin n)
  | const (b : Bool)
  | neg (φ : LKFormula n)
  | bigAnd (fs : List (LKFormula n))
  | bigOr (fs : List (LKFormula n))
  deriving Repr

mutual
  /-- Computable structural decidable equality on `LKFormula n`. -/
  def decEqLKFormula {n : Nat} : (φ ψ : LKFormula n) → Decidable (φ = ψ)
    | .var u, .var v =>
        if h : u = v then isTrue (h ▸ rfl)
        else isFalse (fun e => h (LKFormula.var.inj e))
    | .const a, .const b =>
        if h : a = b then isTrue (h ▸ rfl)
        else isFalse (fun e => h (LKFormula.const.inj e))
    | .neg φ, .neg ψ =>
        match decEqLKFormula φ ψ with
        | isTrue h => isTrue (h ▸ rfl)
        | isFalse h => isFalse (fun e => h (LKFormula.neg.inj e))
    | .bigAnd fs, .bigAnd gs =>
        match decEqLKList fs gs with
        | isTrue h => isTrue (h ▸ rfl)
        | isFalse h => isFalse (fun e => h (LKFormula.bigAnd.inj e))
    | .bigOr fs, .bigOr gs =>
        match decEqLKList fs gs with
        | isTrue h => isTrue (h ▸ rfl)
        | isFalse h => isFalse (fun e => h (LKFormula.bigOr.inj e))
    | .var _, .const _ | .var _, .neg _ | .var _, .bigAnd _ | .var _, .bigOr _
    | .const _, .var _ | .const _, .neg _ | .const _, .bigAnd _ | .const _, .bigOr _
    | .neg _, .var _ | .neg _, .const _ | .neg _, .bigAnd _ | .neg _, .bigOr _
    | .bigAnd _, .var _ | .bigAnd _, .const _ | .bigAnd _, .neg _ | .bigAnd _, .bigOr _
    | .bigOr _, .var _ | .bigOr _, .const _ | .bigOr _, .neg _ | .bigOr _, .bigAnd _ =>
        isFalse (fun e => nomatch e)

  /-- Computable structural decidable equality on lists of `LKFormula n`. -/
  def decEqLKList {n : Nat} : (xs ys : List (LKFormula n)) → Decidable (xs = ys)
    | [], [] => isTrue rfl
    | [], _ :: _ | _ :: _, [] => isFalse (fun e => nomatch e)
    | x :: xs, y :: ys =>
        match decEqLKFormula x y, decEqLKList xs ys with
        | isTrue hx, isTrue hxs => isTrue (hx ▸ hxs ▸ rfl)
        | isFalse hx, _ => isFalse (fun e => hx (List.cons.inj e).1)
        | _, isFalse hxs => isFalse (fun e => hxs (List.cons.inj e).2)
end

/-- Choice-free `DecidableEq` instance for `LKFormula n`. -/
instance instDecEqLKFormula {n : Nat} : DecidableEq (LKFormula n) := decEqLKFormula

/-- Boolean evaluation of an `LKFormula n` under total assignment `a : Assignment n`. -/
def LKFormula.eval {n : Nat} (a : Assignment n) : LKFormula n → Bool
  | .var v => a v
  | .const b => b
  | .neg φ => !(φ.eval a)
  | .bigAnd fs => evalAnd a fs
  | .bigOr fs => evalOr a fs
where
  -- Conjunction evaluation over a list of `LKFormula n`.
  evalAnd {n : Nat} (a : Assignment n) : List (LKFormula n) → Bool
    | [] => true
    | f :: fs => f.eval a && evalAnd a fs
  -- Disjunction evaluation over a list of `LKFormula n`.
  evalOr {n : Nat} (a : Assignment n) : List (LKFormula n) → Bool
    | [] => false
    | f :: fs => f.eval a || evalOr a fs

/-- `evalAnd` agrees with `List.all`. -/
theorem LKFormula.evalAnd_eq_all {n : Nat} (a : Assignment n) (fs : List (LKFormula n)) :
    LKFormula.eval.evalAnd a fs = fs.all (LKFormula.eval a) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [LKFormula.eval.evalAnd, ih]

/-- `evalOr` agrees with `List.any`. -/
theorem LKFormula.evalOr_eq_any {n : Nat} (a : Assignment n) (fs : List (LKFormula n)) :
    LKFormula.eval.evalOr a fs = fs.any (LKFormula.eval a) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [LKFormula.eval.evalOr, ih]

/-- Logical connective depth of an `LKFormula n`: atoms and constants have depth `0`, negation
adds `0`, and each unbounded-fan-in `bigAnd`/`bigOr` layer adds `1`. -/
def LKFormula.depth {n : Nat} : LKFormula n → Nat
  | .var _ | .const _ => 0
  | .neg φ => φ.depth
  | .bigAnd fs | .bigOr fs => 1 + maxDepth fs
where
  -- Maximum depth over a list of `LKFormula n`.
  maxDepth {n : Nat} : List (LKFormula n) → Nat
    | [] => 0
    | f :: fs => max f.depth (maxDepth fs)

/-- AST symbol size of an `LKFormula n`. -/
def LKFormula.size {n : Nat} : LKFormula n → Nat
  | .var _ | .const _ => 1
  | .neg φ => 1 + φ.size
  | .bigAnd fs | .bigOr fs => 1 + sumSize fs
where
  -- Sum of AST sizes over a list of `LKFormula n`.
  sumSize {n : Nat} : List (LKFormula n) → Nat
    | [] => 0
    | f :: fs => f.size + sumSize fs

/-- Every `LKFormula n` has AST symbol size at least `1`. -/
theorem LKFormula.size_pos {n : Nat} (φ : LKFormula n) : 1 ≤ φ.size := by
  cases φ <;> simp [LKFormula.size]

/-- `maxDepth fs ≤ b` iff every formula in `fs` has depth `≤ b`. -/
theorem LKFormula.maxDepth_le_iff {n : Nat} (fs : List (LKFormula n)) (b : Nat) :
    LKFormula.depth.maxDepth fs ≤ b ↔ ∀ f ∈ fs, f.depth ≤ b := by
  induction fs with
  | nil => simp [LKFormula.depth.maxDepth]
  | cons f fs ih =>
      simp only [LKFormula.depth.maxDepth, Nat.max_le, ih]
      constructor
      · rintro ⟨hf, hfs⟩ g hg
        rcases List.mem_cons.mp hg with rfl | hr
        · exact hf
        · exact hfs g hr
      · intro hall
        exact ⟨hall f List.mem_cons_self, fun g hg => hall g (List.mem_cons_of_mem _ hg)⟩

/-- `sumSize` distributes over list append. -/
theorem LKFormula.sumSize_append {n : Nat} (xs ys : List (LKFormula n)) :
    LKFormula.size.sumSize (xs ++ ys) =
      LKFormula.size.sumSize xs + LKFormula.size.sumSize ys := by
  induction xs with
  | nil => simp [LKFormula.size.sumSize]
  | cons x xs ih => simp only [List.cons_append, LKFormula.size.sumSize, ih]; omega

/-- `sumSize` is bounded by `fs.length * b` when every element has size `≤ b`. -/
theorem LKFormula.sumSize_le_mul {n : Nat} (fs : List (LKFormula n)) (b : Nat)
    (h : ∀ f ∈ fs, f.size ≤ b) :
    LKFormula.size.sumSize fs ≤ fs.length * b := by
  induction fs with
  | nil => simp [LKFormula.size.sumSize]
  | cons f fs ih =>
      simp only [LKFormula.size.sumSize, List.length_cons, Nat.add_mul, Nat.one_mul]
      have hf := h f List.mem_cons_self
      have hfs := ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
      omega

/-- De Morgan dual negation of an `LKFormula n` pushing negation through `bigAnd`/`bigOr` while
preserving exact depth. -/
def LKFormula.dualNeg {n : Nat} : LKFormula n → LKFormula n
  | .var v => .neg (.var v)
  | .const b => .const (!b)
  | .neg φ => φ
  | .bigAnd fs => .bigOr (dualNegList fs)
  | .bigOr fs => .bigAnd (dualNegList fs)
where
  -- Elementwise De Morgan dualization over a list.
  dualNegList {n : Nat} : List (LKFormula n) → List (LKFormula n)
    | [] => []
    | f :: fs => f.dualNeg :: dualNegList fs

/-- Exact semantic agreement of `LKFormula.dualNeg`: `(φ.dualNeg).eval a = !(φ.eval a)`. -/
theorem LKFormula.eval_dualNeg {n : Nat} (a : Assignment n) :
    ∀ φ : LKFormula n, φ.dualNeg.eval a = !(φ.eval a)
  | .var _ => rfl
  | .const _ => rfl
  | .neg φ => by simp [LKFormula.dualNeg, LKFormula.eval]
  | .bigAnd fs => by
      dsimp only [LKFormula.dualNeg, LKFormula.eval]
      exact eval_dualNeg_and a fs
  | .bigOr fs => by
      dsimp only [LKFormula.dualNeg, LKFormula.eval]
      exact eval_dualNeg_or a fs
where
  eval_dualNeg_and {n : Nat} (a : Assignment n) :
      ∀ fs : List (LKFormula n),
        LKFormula.eval.evalOr a (LKFormula.dualNeg.dualNegList fs) =
          !(LKFormula.eval.evalAnd a fs)
    | [] => rfl
    | f :: fs => by
        dsimp only [LKFormula.dualNeg.dualNegList, LKFormula.eval.evalOr, LKFormula.eval.evalAnd]
        rw [LKFormula.eval_dualNeg a f, eval_dualNeg_and a fs, Bool.not_and]
  eval_dualNeg_or {n : Nat} (a : Assignment n) :
      ∀ fs : List (LKFormula n),
        LKFormula.eval.evalAnd a (LKFormula.dualNeg.dualNegList fs) =
          !(LKFormula.eval.evalOr a fs)
    | [] => rfl
    | f :: fs => by
        dsimp only [LKFormula.dualNeg.dualNegList, LKFormula.eval.evalAnd, LKFormula.eval.evalOr]
        rw [LKFormula.eval_dualNeg a f, eval_dualNeg_or a fs, Bool.not_or]

/-- `LKFormula.dualNeg` preserves formula depth identically. -/
theorem LKFormula.depth_dualNeg {n : Nat} :
    ∀ φ : LKFormula n, φ.dualNeg.depth = φ.depth
  | .var _ | .const _ | .neg _ => rfl
  | .bigAnd fs => by
      dsimp only [LKFormula.dualNeg, LKFormula.depth]
      rw [maxDepth_dualNegList fs]
  | .bigOr fs => by
      dsimp only [LKFormula.dualNeg, LKFormula.depth]
      rw [maxDepth_dualNegList fs]
where
  maxDepth_dualNegList {n : Nat} :
      ∀ fs : List (LKFormula n),
        LKFormula.depth.maxDepth (LKFormula.dualNeg.dualNegList fs) =
          LKFormula.depth.maxDepth fs
    | [] => rfl
    | f :: fs => by
        dsimp only [LKFormula.dualNeg.dualNegList, LKFormula.depth.maxDepth]
        rw [LKFormula.depth_dualNeg f, maxDepth_dualNegList fs]

/-- A partial truth assignment (restriction) over `n` propositional variables. -/
abbrev LKRestriction (n : Nat) := Fin n → Option Bool

/-- The empty restriction leaving every variable unassigned. -/
def LKRestriction.empty (n : Nat) : LKRestriction n := fun _ => none

/-- Extend a partial restriction `ρ` with a fallback total assignment `a`. -/
def LKRestriction.extend {n : Nat} (ρ : LKRestriction n) (a : Assignment n) : Assignment n :=
  fun v => (ρ v).getD (a v)

/-- Consistency predicate: total assignment `a` agrees with every variable fixed by `ρ`. -/
def LKRestriction.Consistent {n : Nat} (ρ : LKRestriction n) (a : Assignment n) : Prop :=
  ∀ v b, ρ v = some b → a v = b

/-- Extending `ρ` by any `ρ`-consistent total assignment `a` recovers `a` pointwise. -/
theorem LKRestriction.extend_eq_of_consistent {n : Nat} {ρ : LKRestriction n} {a : Assignment n}
    (hc : ρ.Consistent a) : ρ.extend a = a := by
  funext v
  dsimp only [LKRestriction.extend]
  cases hv : ρ v with
  | none => rfl
  | some b => exact (hc v b hv).symm

/-- Syntactic application of a partial restriction `ρ` to an `LKFormula n`, substituting each
assigned variable `v ↦ some b` by `.const b`. -/
def LKFormula.restrict {n : Nat} (ρ : LKRestriction n) : LKFormula n → LKFormula n
  | .var v => match ρ v with | some b => .const b | none => .var v
  | .const b => .const b
  | .neg φ => .neg (φ.restrict ρ)
  | .bigAnd fs => .bigAnd (restrictList ρ fs)
  | .bigOr fs => .bigOr (restrictList ρ fs)
where
  -- Elementwise restriction over a list of `LKFormula n`.
  restrictList {n : Nat} (ρ : LKRestriction n) : List (LKFormula n) → List (LKFormula n)
    | [] => []
    | f :: fs => f.restrict ρ :: restrictList ρ fs

/-- `restrictList` equals `List.map (LKFormula.restrict ρ)`. -/
theorem LKFormula.restrictList_eq_map {n : Nat} (ρ : LKRestriction n) (fs : List (LKFormula n)) :
    LKFormula.restrict.restrictList ρ fs = fs.map (LKFormula.restrict ρ) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [LKFormula.restrict.restrictList, ih]

/-- Exact semantic preservation under restriction: `(φ.restrict ρ).eval a = φ.eval (ρ.extend a)`. -/
theorem LKFormula.eval_restrict {n : Nat} (ρ : LKRestriction n) (a : Assignment n) :
    ∀ φ : LKFormula n, (φ.restrict ρ).eval a = φ.eval (ρ.extend a)
  | .var v => by
      dsimp only [LKFormula.restrict, LKRestriction.extend, LKFormula.eval]
      cases hv : ρ v <;> simp [LKFormula.eval]
  | .const _ => rfl
  | .neg φ => by
      dsimp only [LKFormula.restrict, LKFormula.eval]
      rw [LKFormula.eval_restrict ρ a φ]
  | .bigAnd fs => by
      dsimp only [LKFormula.restrict, LKFormula.eval]
      exact evalAnd_restrict ρ a fs
  | .bigOr fs => by
      dsimp only [LKFormula.restrict, LKFormula.eval]
      exact evalOr_restrict ρ a fs
where
  evalAnd_restrict {n : Nat} (ρ : LKRestriction n) (a : Assignment n) :
      ∀ fs : List (LKFormula n),
        LKFormula.eval.evalAnd a (LKFormula.restrict.restrictList ρ fs) =
          LKFormula.eval.evalAnd (ρ.extend a) fs
    | [] => rfl
    | f :: fs => by
        dsimp only [LKFormula.restrict.restrictList, LKFormula.eval.evalAnd]
        rw [LKFormula.eval_restrict ρ a f, evalAnd_restrict ρ a fs]
  evalOr_restrict {n : Nat} (ρ : LKRestriction n) (a : Assignment n) :
      ∀ fs : List (LKFormula n),
        LKFormula.eval.evalOr a (LKFormula.restrict.restrictList ρ fs) =
          LKFormula.eval.evalOr (ρ.extend a) fs
    | [] => rfl
    | f :: fs => by
        dsimp only [LKFormula.restrict.restrictList, LKFormula.eval.evalOr]
        rw [LKFormula.eval_restrict ρ a f, evalOr_restrict ρ a fs]

/-- Restricting an `LKFormula n` preserves exact depth (`(φ.restrict ρ).depth = φ.depth`). -/
theorem LKFormula.depth_restrict {n : Nat} (ρ : LKRestriction n) :
    ∀ φ : LKFormula n, (φ.restrict ρ).depth = φ.depth
  | .var v => by dsimp only [LKFormula.restrict]; cases ρ v <;> rfl
  | .const _ => rfl
  | .neg φ => by dsimp only [LKFormula.restrict, LKFormula.depth]; exact LKFormula.depth_restrict ρ φ
  | .bigAnd fs => by
      dsimp only [LKFormula.restrict, LKFormula.depth]
      rw [maxDepth_restrictList ρ fs]
  | .bigOr fs => by
      dsimp only [LKFormula.restrict, LKFormula.depth]
      rw [maxDepth_restrictList ρ fs]
where
  maxDepth_restrictList {n : Nat} (ρ : LKRestriction n) :
      ∀ fs : List (LKFormula n),
        LKFormula.depth.maxDepth (LKFormula.restrict.restrictList ρ fs) =
          LKFormula.depth.maxDepth fs
    | [] => rfl
    | f :: fs => by
        dsimp only [LKFormula.restrict.restrictList, LKFormula.depth.maxDepth]
        rw [LKFormula.depth_restrict ρ f, maxDepth_restrictList ρ fs]

/-- Restricting an `LKFormula n` never increases depth. -/
theorem LKFormula.depth_restrict_le {n : Nat} (ρ : LKRestriction n) (φ : LKFormula n) :
    (φ.restrict ρ).depth ≤ φ.depth := by
  rw [LKFormula.depth_restrict]

/-- Restricting an `LKFormula n` preserves exact AST symbol size (`(φ.restrict ρ).size = φ.size`). -/
theorem LKFormula.size_restrict {n : Nat} (ρ : LKRestriction n) :
    ∀ φ : LKFormula n, (φ.restrict ρ).size = φ.size
  | .var v => by dsimp only [LKFormula.restrict]; cases ρ v <;> rfl
  | .const _ => rfl
  | .neg φ => by dsimp only [LKFormula.restrict, LKFormula.size]; rw [LKFormula.size_restrict ρ φ]
  | .bigAnd fs => by
      dsimp only [LKFormula.restrict, LKFormula.size]
      rw [sumSize_restrictList ρ fs]
  | .bigOr fs => by
      dsimp only [LKFormula.restrict, LKFormula.size]
      rw [sumSize_restrictList ρ fs]
where
  sumSize_restrictList {n : Nat} (ρ : LKRestriction n) :
      ∀ fs : List (LKFormula n),
        LKFormula.size.sumSize (LKFormula.restrict.restrictList ρ fs) =
          LKFormula.size.sumSize fs
    | [] => rfl
    | f :: fs => by
        dsimp only [LKFormula.restrict.restrictList, LKFormula.size.sumSize]
        rw [LKFormula.size_restrict ρ f, sumSize_restrictList ρ fs]

/-- Restricting an `LKFormula n` never increases AST symbol size. -/
theorem LKFormula.size_restrict_le {n : Nat} (ρ : LKRestriction n) (φ : LKFormula n) :
    (φ.restrict ρ).size ≤ φ.size := by
  rw [LKFormula.size_restrict]

/-! ## Section 2: Bounded-Depth Propositional Sequent Calculus `LK_d` & Soundness -/

/-- Two-sided propositional sequent `lhs ⇒ rhs` in `LK_d`. -/
structure LKSequent (n : Nat) where
  lhs : List (LKFormula n)
  rhs : List (LKFormula n)
  deriving DecidableEq, Repr

/-- Semantic truth of an `LKSequent n` under assignment `a`: `(⋀ lhs) → (⋁ rhs)`. -/
def LKSequent.eval {n : Nat} (a : Assignment n) (S : LKSequent n) : Bool :=
  !(S.lhs.all (LKFormula.eval a)) || S.rhs.any (LKFormula.eval a)

/-- Characterization of `LKSequent.eval a S = true` as universal-to-existential implication. -/
theorem LKSequent.eval_eq_true_iff {n : Nat} (a : Assignment n) (S : LKSequent n) :
    S.eval a = true ↔
      ((∀ φ ∈ S.lhs, φ.eval a = true) → ∃ ψ ∈ S.rhs, ψ.eval a = true) := by
  dsimp only [LKSequent.eval]
  cases hl : S.lhs.all (LKFormula.eval a) <;> cases hr : S.rhs.any (LKFormula.eval a)
  · simp only [Bool.not_false, Bool.true_or, true_iff]
    intro hall
    have ht : S.lhs.all (LKFormula.eval a) = true := List.all_eq_true.mpr hall
    rw [ht] at hl; cases hl
  · simp only [Bool.not_false, Bool.true_or, true_iff]
    intro _; exact List.any_eq_true.mp hr
  · simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, false_iff]
    intro h
    obtain ⟨ψ, hψ, hev⟩ := h (List.all_eq_true.mp hl)
    have ht : S.rhs.any (LKFormula.eval a) = true := List.any_eq_true.mpr ⟨ψ, hψ, hev⟩
    rw [ht] at hr; cases hr
  · simp only [Bool.not_true, Bool.false_or, true_iff]
    intro _; exact List.any_eq_true.mp hr

/-- Maximum logical depth of all formulas appearing in `S`. -/
def LKSequent.depth {n : Nat} (S : LKSequent n) : Nat :=
  max (LKFormula.depth.maxDepth S.lhs) (LKFormula.depth.maxDepth S.rhs)

/-- Total symbol size of all formulas appearing in `S`, plus `1`. -/
def LKSequent.size {n : Nat} (S : LKSequent n) : Nat :=
  LKFormula.size.sumSize S.lhs + LKFormula.size.sumSize S.rhs + 1

/-- Restrict every formula in an `LKSequent n` by `ρ`. -/
def LKSequent.restrict {n : Nat} (ρ : LKRestriction n) (S : LKSequent n) : LKSequent n :=
  ⟨S.lhs.map (LKFormula.restrict ρ), S.rhs.map (LKFormula.restrict ρ)⟩

/-- Exact semantic preservation for `LKSequent.restrict`. -/
theorem LKSequent.eval_restrict {n : Nat} (ρ : LKRestriction n) (a : Assignment n)
    (S : LKSequent n) :
    (S.restrict ρ).eval a = S.eval (ρ.extend a) := by
  dsimp only [LKSequent.restrict, LKSequent.eval]
  have hl : (S.lhs.map (LKFormula.restrict ρ)).all (LKFormula.eval a) =
      S.lhs.all (LKFormula.eval (ρ.extend a)) := by
    induction S.lhs with
    | nil => rfl
    | cons f fs ih => simp [LKFormula.eval_restrict, ih]
  have hr : (S.rhs.map (LKFormula.restrict ρ)).any (LKFormula.eval a) =
      S.rhs.any (LKFormula.eval (ρ.extend a)) := by
    induction S.rhs with
    | nil => rfl
    | cons f fs ih => simp [LKFormula.eval_restrict, ih]
  rw [hl, hr]

/-- Exact depth preservation for `LKSequent.restrict`. -/
theorem LKSequent.depth_restrict {n : Nat} (ρ : LKRestriction n) (S : LKSequent n) :
    (S.restrict ρ).depth = S.depth := by
  dsimp only [LKSequent.restrict, LKSequent.depth]
  have h : ∀ xs : List (LKFormula n),
      LKFormula.depth.maxDepth (xs.map (LKFormula.restrict ρ)) =
        LKFormula.depth.maxDepth xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [LKFormula.depth.maxDepth, LKFormula.depth_restrict, ih]
  rw [h S.lhs, h S.rhs]

/-- Exact size preservation for `LKSequent.restrict`. -/
theorem LKSequent.size_restrict {n : Nat} (ρ : LKRestriction n) (S : LKSequent n) :
    (S.restrict ρ).size = S.size := by
  dsimp only [LKSequent.restrict, LKSequent.size]
  have h : ∀ xs : List (LKFormula n),
      LKFormula.size.sumSize (xs.map (LKFormula.restrict ρ)) =
        LKFormula.size.sumSize xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [LKFormula.size.sumSize, LKFormula.size_restrict, ih]
  rw [h S.lhs, h S.rhs]

/-- Translate a CNF literal into a depth-`0` `LKFormula n`. -/
def litToLK {n : Nat} (l : Lit n) : LKFormula n :=
  if l.sign then .var l.var else .neg (.var l.var)

/-- `litToLK l` has exact depth `0`. -/
@[simp] theorem litToLK_depth {n : Nat} (l : Lit n) : (litToLK l).depth = 0 := by
  dsimp only [litToLK]; cases l.sign <;> rfl

/-- `litToLK l` agrees semantically with `Lit.eval`. -/
@[simp] theorem litToLK_eval {n : Nat} (l : Lit n) (a : Assignment n) :
    (litToLK l).eval a = l.eval a := by
  cases h1 : l.sign <;> cases h2 : a l.var <;> simp [litToLK, Lit.eval, LKFormula.eval, h1, h2]

/-- Variables appearing negatively in clause `c`, deduplicated in index order as `LKFormula.var`. -/
def clauseNegVars {n : Nat} (c : Clause n) : List (LKFormula n) :=
  ((List.finRange n).filter fun v => decide ((⟨v, false⟩ : Lit n) ∈ c)).map LKFormula.var

/-- Variables appearing positively in clause `c`, deduplicated in index order as `LKFormula.var`. -/
def clausePosVars {n : Nat} (c : Clause n) : List (LKFormula n) :=
  ((List.finRange n).filter fun v => decide ((⟨v, true⟩ : Lit n) ∈ c)).map LKFormula.var

/-- Depth-`0` sequent representation of a CNF clause `c`: `negVars c ⇒ posVars c`. Because both
cedents contain only deduplicated atomic variables, depth is `0` and size is at most `2 * n + 1`. -/
def clauseToLKSequent {n : Nat} (c : Clause n) : LKSequent n :=
  ⟨clauseNegVars c, clausePosVars c⟩

/-- Membership characterization for `clauseNegVars c`. -/
theorem mem_clauseNegVars_iff {n : Nat} {c : Clause n} {φ : LKFormula n} :
    φ ∈ clauseNegVars c ↔ ∃ v : Fin n, φ = .var v ∧ (⟨v, false⟩ : Lit n) ∈ c := by
  dsimp only [clauseNegVars]
  rw [List.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [List.mem_filter] at hv
    exact ⟨v, rfl, of_decide_eq_true hv.2⟩
  · rintro ⟨v, rfl, hmem⟩
    exact ⟨v, List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true hmem⟩, rfl⟩

/-- Membership characterization for `clausePosVars c`. -/
theorem mem_clausePosVars_iff {n : Nat} {c : Clause n} {φ : LKFormula n} :
    φ ∈ clausePosVars c ↔ ∃ v : Fin n, φ = .var v ∧ (⟨v, true⟩ : Lit n) ∈ c := by
  dsimp only [clausePosVars]
  rw [List.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [List.mem_filter] at hv
    exact ⟨v, rfl, of_decide_eq_true hv.2⟩
  · rintro ⟨v, rfl, hmem⟩
    exact ⟨v, List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true hmem⟩, rfl⟩

/-- `clauseToLKSequent [] = ⟨[], []⟩`. -/
@[simp] theorem clauseToLKSequent_nil {n : Nat} :
    clauseToLKSequent ([] : Clause n) = ⟨[], []⟩ := by
  dsimp only [clauseToLKSequent, clauseNegVars, clausePosVars]
  have h1 : ((List.finRange n).filter fun v => decide ((⟨v, false⟩ : Lit n) ∈ ([] : Clause n))) = [] := by
    apply List.filter_eq_nil_iff.mpr; intro v _; simp
  have h2 : ((List.finRange n).filter fun v => decide ((⟨v, true⟩ : Lit n) ∈ ([] : Clause n))) = [] := by
    apply List.filter_eq_nil_iff.mpr; intro v _; simp
  rw [h1, h2]; rfl

/-- Every `clauseToLKSequent c` has exact logical depth `0`. -/
@[simp] theorem clauseToLKSequent_depth {n : Nat} (c : Clause n) :
    (clauseToLKSequent c).depth = 0 := by
  have h0 : ∀ xs : List (LKFormula n), (∀ φ ∈ xs, φ.depth = 0) →
      LKFormula.depth.maxDepth xs = 0 := by
    intro xs hxs
    exact Nat.eq_zero_of_le_zero ((LKFormula.maxDepth_le_iff xs 0).mpr fun φ hφ =>
      by rw [hxs φ hφ])
  dsimp only [LKSequent.depth, clauseToLKSequent]
  rw [h0 (clauseNegVars c) (fun φ hφ => by obtain ⟨v, rfl, _⟩ := mem_clauseNegVars_iff.mp hφ; rfl),
      h0 (clausePosVars c) (fun φ hφ => by obtain ⟨v, rfl, _⟩ := mem_clausePosVars_iff.mp hφ; rfl)]
  rfl

/-- Every `clauseToLKSequent c` has symbol size at most `2 * n + 1`. -/
theorem clauseToLKSequent_size_le {n : Nat} (c : Clause n) :
    (clauseToLKSequent c).size ≤ 2 * n + 1 := by
  dsimp only [LKSequent.size, clauseToLKSequent]
  have hL : LKFormula.size.sumSize (clauseNegVars c) ≤ (clauseNegVars c).length * 1 :=
    LKFormula.sumSize_le_mul _ 1 fun φ hφ => by
      obtain ⟨v, rfl, _⟩ := mem_clauseNegVars_iff.mp hφ; exact Nat.le_refl 1
  have hR : LKFormula.size.sumSize (clausePosVars c) ≤ (clausePosVars c).length * 1 :=
    LKFormula.sumSize_le_mul _ 1 fun φ hφ => by
      obtain ⟨v, rfl, _⟩ := mem_clausePosVars_iff.mp hφ; exact Nat.le_refl 1
  have hlenL : (clauseNegVars c).length ≤ n := by
    dsimp only [clauseNegVars]
    rw [List.length_map]
    exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  have hlenR : (clausePosVars c).length ≤ n := by
    dsimp only [clausePosVars]
    rw [List.length_map]
    exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  omega

/-- Exact semantic agreement between `clauseToLKSequent c` and `Clause.eval`. -/
theorem clauseToLKSequent_eval {n : Nat} (a : Assignment n) (c : Clause n) :
    (clauseToLKSequent c).eval a = c.eval a := by
  cases hce : c.eval a with
  | true =>
      refine (LKSequent.eval_eq_true_iff a (clauseToLKSequent c)).mpr fun hall => ?_
      dsimp only [Clause.eval] at hce
      obtain ⟨l, hl, hlev⟩ := List.any_eq_true.mp hce
      cases hs : l.sign with
      | true =>
          have hv : a l.var = true := by
            dsimp only [Lit.eval] at hlev; rw [hs] at hlev; exact beq_iff_eq.mp hlev
          have hmem : (⟨l.var, true⟩ : Lit n) ∈ c := by
            have : l = ⟨l.var, true⟩ := by cases l; simp_all
            rwa [← this]
          exact ⟨.var l.var, mem_clausePosVars_iff.mpr ⟨l.var, rfl, hmem⟩, hv⟩
      | false =>
          have hv : a l.var = false := by
            dsimp only [Lit.eval] at hlev; rw [hs] at hlev; exact beq_iff_eq.mp hlev
          have hmem : (⟨l.var, false⟩ : Lit n) ∈ c := by
            have : l = ⟨l.var, false⟩ := by cases l; simp_all
            rwa [← this]
          have htr := hall (.var l.var) (mem_clauseNegVars_iff.mpr ⟨l.var, rfl, hmem⟩)
          dsimp only [LKFormula.eval] at htr
          rw [hv] at htr; cases htr
  | false =>
      cases hse : (clauseToLKSequent c).eval a with
      | false => rfl
      | true =>
          exfalso
          have himp := (LKSequent.eval_eq_true_iff a (clauseToLKSequent c)).mp hse
          have hall : ∀ φ ∈ (clauseToLKSequent c).lhs, φ.eval a = true := by
            intro φ hφ
            obtain ⟨v, rfl, hmem⟩ := mem_clauseNegVars_iff.mp hφ
            dsimp only [LKFormula.eval]
            cases ha : a v with
            | true => rfl
            | false =>
                exfalso
                have htrue : c.eval a = true :=
                  List.any_eq_true.mpr ⟨⟨v, false⟩, hmem, by simp [Lit.eval, ha]⟩
                rw [htrue] at hce; cases hce
          obtain ⟨ψ, hψ, hψt⟩ := himp hall
          obtain ⟨v, rfl, hmem⟩ := mem_clausePosVars_iff.mp hψ
          have htrue : c.eval a = true :=
            List.any_eq_true.mpr ⟨⟨v, true⟩, hmem, by simpa [Lit.eval, LKFormula.eval] using hψt⟩
          rw [htrue] at hce; cases hce

/-- Single DAG derivation step in Krajíček's bounded-depth propositional sequent calculus `LK_d`.
Structural rules (weakening, contraction, exchange) are unified via `struct`, and CNF hypotheses
enter as depth-`0` sequents via `hyp`. -/
inductive LKStep (n : Nat) where
  | ax (φ : LKFormula n)
  | hyp (c : Clause n)
  | constFalseL
  | constTrueR
  | struct (i : Nat) (Γ' Δ' : List (LKFormula n))
  | cut (i j : Nat) (φ : LKFormula n) (Γ Δ : List (LKFormula n))
  | negL (i : Nat) (φ : LKFormula n) (Γ Δ : List (LKFormula n))
  | negR (i : Nat) (φ : LKFormula n) (Γ Δ : List (LKFormula n))
  | bigAndL (i k : Nat) (fs Γ Δ : List (LKFormula n))
  | bigAndR (idxs : List Nat) (fs Γ Δ : List (LKFormula n))
  | bigOrL (idxs : List Nat) (fs Γ Δ : List (LKFormula n))
  | bigOrR (i k : Nat) (fs Γ Δ : List (LKFormula n))
  deriving DecidableEq, Repr

/-- Conclusion sequent produced by an `LKStep n`. -/
def LKStep.sequent {n : Nat} : LKStep n → LKSequent n
  | .ax φ => ⟨[φ], [φ]⟩
  | .hyp c => clauseToLKSequent c
  | .constFalseL => ⟨[.const false], []⟩
  | .constTrueR => ⟨[], [.const true]⟩
  | .struct _ Γ' Δ' => ⟨Γ', Δ'⟩
  | .cut _ _ _ Γ Δ => ⟨Γ, Δ⟩
  | .negL _ φ Γ Δ => ⟨.neg φ :: Γ, Δ⟩
  | .negR _ φ Γ Δ => ⟨Γ, .neg φ :: Δ⟩
  | .bigAndL _ _ fs Γ Δ => ⟨.bigAnd fs :: Γ, Δ⟩
  | .bigAndR _ fs Γ Δ => ⟨Γ, .bigAnd fs :: Δ⟩
  | .bigOrL _ fs Γ Δ => ⟨.bigOr fs :: Γ, Δ⟩
  | .bigOrR _ _ fs Γ Δ => ⟨Γ, .bigOr fs :: Δ⟩

/-- Decidable local validity of an `LKStep n` relative to CNF `cnf` and prior trace `prev`. -/
def LKStep.isValid {n : Nat} (cnf : CNF n) (prev : List (LKSequent n)) : LKStep n → Bool
  | .ax _ => true
  | .hyp c => decide (c ∈ cnf)
  | .constFalseL | .constTrueR => true
  | .struct i Γ' Δ' =>
      match prev[i]? with
      | some S => listSubsetBool S.lhs Γ' && listSubsetBool S.rhs Δ'
      | none => false
  | .cut i j φ Γ Δ =>
      decide (prev[i]? = some ⟨Γ, φ :: Δ⟩) && decide (prev[j]? = some ⟨φ :: Γ, Δ⟩)
  | .negL i φ Γ Δ => decide (prev[i]? = some ⟨Γ, φ :: Δ⟩)
  | .negR i φ Γ Δ => decide (prev[i]? = some ⟨φ :: Γ, Δ⟩)
  | .bigAndL i k fs Γ Δ =>
      decide (k < fs.length) && decide (prev[i]? = some ⟨fs.getD k (.const false) :: Γ, Δ⟩)
  | .bigAndR idxs fs Γ Δ =>
      decide (idxs.length = fs.length) &&
      (idxs.zip fs).all fun p => decide (prev[p.1]? = some ⟨Γ, p.2 :: Δ⟩)
  | .bigOrL idxs fs Γ Δ =>
      decide (idxs.length = fs.length) &&
      (idxs.zip fs).all fun p => decide (prev[p.1]? = some ⟨p.2 :: Γ, Δ⟩)
  | .bigOrR i k fs Γ Δ =>
      decide (k < fs.length) && decide (prev[i]? = some ⟨Γ, fs.getD k (.const false) :: Δ⟩)

/-- Execute a list of `LKStep n`s starting from `prev`, accumulating all derived sequents. -/
def lkRun {n : Nat} (prev : List (LKSequent n)) : List (LKStep n) → List (LKSequent n)
  | [] => prev
  | s :: ss => lkRun (prev ++ [s.sequent]) ss

/-- Check that every step in `ss` is valid relative to `cnf` and the running sequent trace. -/
def lkStepsValid {n : Nat} (cnf : CNF n) (prev : List (LKSequent n)) : List (LKStep n) → Bool
  | [] => true
  | s :: ss => s.isValid cnf prev && lkStepsValid cnf (prev ++ [s.sequent]) ss

/-- Length of `lkRun prev ss`. -/
theorem lkRun_length {n : Nat} (prev : List (LKSequent n)) (ss : List (LKStep n)) :
    (lkRun prev ss).length = prev.length + ss.length := by
  induction ss generalizing prev with
  | nil => exact (Nat.add_zero _).symm
  | cons s ss ih =>
      rw [lkRun, ih, List.length_append, List.length_singleton, List.length_cons]
      omega

/-- Append law for `lkRun`. -/
theorem lkRun_append {n : Nat} (prev : List (LKSequent n)) (s₁ s₂ : List (LKStep n)) :
    lkRun prev (s₁ ++ s₂) = lkRun (lkRun prev s₁) s₂ := by
  induction s₁ generalizing prev with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, lkRun, ih]

/-- Append law for `lkStepsValid`. -/
theorem lkStepsValid_append {n : Nat} (cnf : CNF n) (prev : List (LKSequent n))
    (s₁ s₂ : List (LKStep n)) :
    lkStepsValid cnf prev (s₁ ++ s₂) =
      (lkStepsValid cnf prev s₁ && lkStepsValid cnf (lkRun prev s₁) s₂) := by
  induction s₁ generalizing prev with
  | nil => simp only [List.nil_append, lkStepsValid, lkRun, Bool.true_and]
  | cons s ss ih => simp only [List.cons_append, lkStepsValid, lkRun, ih, Bool.and_assoc]

/-- Prefix preservation of `lkRun`: earlier trace indices are preserved as new steps execute. -/
theorem lkRun_getElem?_of_lt {n : Nat} :
    ∀ (ss : List (LKStep n)) (prev : List (LKSequent n)) (i : Nat),
      i < prev.length → GetElem?.getElem? (lkRun prev ss) i = prev[i]?
  | [], _, _, _ => rfl
  | s :: ss, prev, i, hi => by
      dsimp only [lkRun]
      have hi' : i < (prev ++ [s.sequent]).length := by simp; omega
      rw [lkRun_getElem?_of_lt ss (prev ++ [s.sequent]) i hi', List.getElem?_append_left hi]

/-- Explicit characterization of `lkRun`: `lkRun prev ss = prev ++ ss.map LKStep.sequent`. -/
theorem lkRun_eq_append_map {n : Nat} (prev : List (LKSequent n)) (ss : List (LKStep n)) :
    lkRun prev ss = prev ++ ss.map LKStep.sequent := by
  induction ss generalizing prev with
  | nil => simp [lkRun]
  | cons s ss ih =>
      simp only [lkRun, ih, List.map_cons, List.append_assoc, List.singleton_append]

private theorem lkStep_sound {n : Nat} {cnf : CNF n} {prev : List (LKSequent n)} {s : LKStep n}
    {a : Assignment n} (hcnf : cnf.eval a = true)
    (hprev : ∀ S ∈ prev, S.eval a = true)
    (hv : s.isValid cnf prev = true) :
    s.sequent.eval a = true := by
  cases s with
  | ax φ =>
      refine (LKSequent.eval_eq_true_iff a _).mpr fun hall => ?_
      exact ⟨φ, List.mem_cons_self, hall φ List.mem_cons_self⟩
  | hyp c =>
      dsimp only [LKStep.isValid, LKStep.sequent] at hv ⊢
      rw [clauseToLKSequent_eval]
      exact List.all_eq_true.mp hcnf c (of_decide_eq_true hv)
  | constFalseL =>
      refine (LKSequent.eval_eq_true_iff a _).mpr fun hall => ?_
      have hf := hall (.const false) List.mem_cons_self
      cases hf
  | constTrueR =>
      refine (LKSequent.eval_eq_true_iff a _).mpr fun _ => ?_
      exact ⟨.const true, List.mem_cons_self, rfl⟩
  | struct i Γ' Δ' =>
      dsimp only [LKStep.isValid, LKStep.sequent] at hv ⊢
      cases hi : prev[i]? with
      | none => rw [hi] at hv; cases hv
      | some S =>
          rw [hi, Bool.and_eq_true] at hv
          have hS := (LKSequent.eval_eq_true_iff a S).mp (hprev S (List.mem_of_getElem? hi))
          have hL := (listSubsetBool_eq_true_iff _ _).mp hv.1
          have hR := (listSubsetBool_eq_true_iff _ _).mp hv.2
          refine (LKSequent.eval_eq_true_iff a _).mpr fun hall => ?_
          obtain ⟨ψ, hψ, hψt⟩ := hS fun φ hφ => hall φ (hL φ hφ)
          exact ⟨ψ, hR ψ hψ, hψt⟩
  | cut i j φ Γ Δ =>
      dsimp only [LKStep.isValid, LKStep.sequent] at hv ⊢
      rw [Bool.and_eq_true] at hv
      have h1 := (LKSequent.eval_eq_true_iff a _).mp
        (hprev _ (List.mem_of_getElem? (of_decide_eq_true hv.1)))
      have h2 := (LKSequent.eval_eq_true_iff a _).mp
        (hprev _ (List.mem_of_getElem? (of_decide_eq_true hv.2)))
      refine (LKSequent.eval_eq_true_iff a _).mpr fun hall => ?_
      obtain ⟨ψ, hψ, hψt⟩ := h1 hall
      rcases List.mem_cons.mp hψ with rfl | hmem
      · exact h2 fun χ hχ => by
          rcases List.mem_cons.mp hχ with rfl | hχ'
          · exact hψt
          · exact hall χ hχ'
      · exact ⟨ψ, hmem, hψt⟩
  | negL i φ Γ Δ =>
      dsimp only [LKStep.isValid, LKStep.sequent] at hv ⊢
      have h1 := (LKSequent.eval_eq_true_iff a _).mp
        (hprev _ (List.mem_of_getElem? (of_decide_eq_true hv)))
      refine (LKSequent.eval_eq_true_iff a _).mpr fun hall => ?_
      have hneg := hall (.neg φ) List.mem_cons_self
      obtain ⟨ψ, hψ, hψt⟩ := h1 fun χ hχ => hall χ (List.mem_cons_of_mem _ hχ)
      rcases List.mem_cons.mp hψ with rfl | hmem
      · dsimp only [LKFormula.eval] at hneg; rw [hψt] at hneg; cases hneg
      · exact ⟨ψ, hmem, hψt⟩
  | negR i φ Γ Δ =>
      dsimp only [LKStep.isValid, LKStep.sequent] at hv ⊢
      have h1 := (LKSequent.eval_eq_true_iff a _).mp
        (hprev _ (List.mem_of_getElem? (of_decide_eq_true hv)))
      refine (LKSequent.eval_eq_true_iff a _).mpr fun hall => ?_
      cases hφ : φ.eval a with
      | false => exact ⟨.neg φ, List.mem_cons_self, by simp [LKFormula.eval, hφ]⟩
      | true =>
          obtain ⟨ψ, hψ, hψt⟩ := h1 fun χ hχ => by
            rcases List.mem_cons.mp hχ with rfl | hχ'
            · exact hφ
            · exact hall χ hχ'
          exact ⟨ψ, List.mem_cons_of_mem _ hψ, hψt⟩
  | bigAndL i k fs Γ Δ =>
      dsimp only [LKStep.isValid, LKStep.sequent] at hv ⊢
      rw [Bool.and_eq_true] at hv
      have hk : k < fs.length := of_decide_eq_true hv.1
      have h1 := (LKSequent.eval_eq_true_iff a _).mp
        (hprev _ (List.mem_of_getElem? (of_decide_eq_true hv.2)))
      refine (LKSequent.eval_eq_true_iff a _).mpr fun hall => ?_
      have hand := hall (.bigAnd fs) List.mem_cons_self
      dsimp only [LKFormula.eval] at hand
      rw [LKFormula.evalAnd_eq_all] at hand
      have hfk : (fs.getD k (.const false)).eval a = true := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
        exact List.all_eq_true.mp hand (fs[k]'hk) (List.getElem_mem hk)
      exact h1 fun χ hχ => by
        rcases List.mem_cons.mp hχ with rfl | hχ'
        · exact hfk
        · exact hall χ (List.mem_cons_of_mem _ hχ')
  | bigAndR idxs fs Γ Δ =>
      dsimp only [LKStep.isValid, LKStep.sequent] at hv ⊢
      rw [Bool.and_eq_true] at hv
      have hlen : idxs.length = fs.length := of_decide_eq_true hv.1
      have hzip := List.all_eq_true.mp hv.2
      refine (LKSequent.eval_eq_true_iff a _).mpr fun hall => ?_
      cases hand : fs.all (LKFormula.eval a) with
      | true =>
          exact ⟨.bigAnd fs, List.mem_cons_self, by
            dsimp only [LKFormula.eval]; rw [LKFormula.evalAnd_eq_all]; exact hand⟩
      | false =>
          have hex : ∃ f ∈ fs, f.eval a = false := by
            clear hv hlen hzip hall
            induction fs with
            | nil => cases hand
            | cons f rest ih =>
                simp only [List.all_cons, Bool.and_eq_false_iff] at hand
                rcases hand with hf | hrest
                · exact ⟨f, List.mem_cons_self, hf⟩
                · obtain ⟨g, hg, hgf⟩ := ih hrest
                  exact ⟨g, List.mem_cons_of_mem _ hg, hgf⟩
          obtain ⟨f, hf, hff⟩ := hex
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hf
          have hpair : (idxs[k]'(by omega), fs[k]'hk) ∈ idxs.zip fs := by
            rw [List.mem_iff_getElem]; exact ⟨k, by simp [hlen, hk], by simp⟩
          have hp := (LKSequent.eval_eq_true_iff a _).mp
            (hprev _ (List.mem_of_getElem? (of_decide_eq_true (hzip _ hpair))))
          obtain ⟨ψ, hψ, hψt⟩ := hp hall
          rcases List.mem_cons.mp hψ with rfl | hmem
          · rw [hff] at hψt; cases hψt
          · exact ⟨ψ, List.mem_cons_of_mem _ hmem, hψt⟩
  | bigOrL idxs fs Γ Δ =>
      dsimp only [LKStep.isValid, LKStep.sequent] at hv ⊢
      rw [Bool.and_eq_true] at hv
      have hlen : idxs.length = fs.length := of_decide_eq_true hv.1
      have hzip := List.all_eq_true.mp hv.2
      refine (LKSequent.eval_eq_true_iff a _).mpr fun hall => ?_
      have hor := hall (.bigOr fs) List.mem_cons_self
      dsimp only [LKFormula.eval] at hor
      rw [LKFormula.evalOr_eq_any] at hor
      obtain ⟨f, hf, hft⟩ := List.any_eq_true.mp hor
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hf
      have hpair : (idxs[k]'(by omega), fs[k]'hk) ∈ idxs.zip fs := by
        rw [List.mem_iff_getElem]; exact ⟨k, by simp [hlen, hk], by simp⟩
      have hp := (LKSequent.eval_eq_true_iff a _).mp
        (hprev _ (List.mem_of_getElem? (of_decide_eq_true (hzip _ hpair))))
      exact hp fun χ hχ => by
        rcases List.mem_cons.mp hχ with rfl | hχ'
        · exact hft
        · exact hall χ (List.mem_cons_of_mem _ hχ')
  | bigOrR i k fs Γ Δ =>
      dsimp only [LKStep.isValid, LKStep.sequent] at hv ⊢
      rw [Bool.and_eq_true] at hv
      have hk : k < fs.length := of_decide_eq_true hv.1
      have h1 := (LKSequent.eval_eq_true_iff a _).mp
        (hprev _ (List.mem_of_getElem? (of_decide_eq_true hv.2)))
      refine (LKSequent.eval_eq_true_iff a _).mpr fun hall => ?_
      obtain ⟨ψ, hψ, hψt⟩ := h1 hall
      rcases List.mem_cons.mp hψ with rfl | hmem
      · refine ⟨.bigOr fs, List.mem_cons_self, ?_⟩
        dsimp only [LKFormula.eval]
        rw [LKFormula.evalOr_eq_any]
        refine List.any_eq_true.mpr ⟨fs[k]'hk, List.getElem_mem hk, ?_⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at hψt
        exact hψt
      · exact ⟨ψ, List.mem_cons_of_mem _ hmem, hψt⟩

private theorem lkStepsValid_sound_inv {n : Nat} (cnf : CNF n) (steps : List (LKStep n))
    (prev : List (LKSequent n)) (a : Assignment n) (hcnf : cnf.eval a = true)
    (hv : lkStepsValid cnf prev steps = true) (hprev : ∀ S ∈ prev, S.eval a = true) :
    ∀ S ∈ lkRun prev steps, S.eval a = true := by
  induction steps generalizing prev with
  | nil => exact hprev
  | cons s ss ih =>
      simp only [lkStepsValid, Bool.and_eq_true] at hv
      have hs := lkStep_sound hcnf hprev hv.1
      exact ih (prev ++ [s.sequent]) hv.2 fun S hS => by
        rcases List.mem_append.mp hS with hp | hlast
        · exact hprev S hp
        · rcases List.mem_singleton.mp hlast with rfl; exact hs

/-- Fold-max characterization for list depths. -/
theorem foldl_max_lkDepth_le_iff {n : Nat} (l : List (LKSequent n)) (init d : Nat) :
    l.foldl (fun acc S => max acc S.depth) init ≤ d ↔ init ≤ d ∧ ∀ S ∈ l, S.depth ≤ d := by
  induction l generalizing init with
  | nil => simp
  | cons S ss ih =>
      rw [List.foldl_cons, ih]
      constructor
      · rintro ⟨hm, hall⟩
        refine ⟨Nat.le_trans (Nat.le_max_left _ _) hm, fun T hT => ?_⟩
        rcases List.mem_cons.mp hT with rfl | hr
        · exact Nat.le_trans (Nat.le_max_right _ _) hm
        · exact hall T hr
      · rintro ⟨hi, hall⟩
        exact ⟨Nat.max_le.mpr ⟨hi, hall S List.mem_cons_self⟩,
          fun T hT => hall T (List.mem_cons_of_mem _ hT)⟩

/-- Fold-sum characterization for sequent symbol sizes. -/
theorem foldl_add_lkSize_eq {n : Nat} (l : List (LKSequent n)) (init : Nat) :
    l.foldl (fun acc S => acc + S.size) init = init + (l.map LKSequent.size).sum := by
  induction l generalizing init with
  | nil => simp
  | cons S ss ih =>
      rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
      omega

/-- Concrete bounded-depth `LK_d` derivation of `target` from `cnf` with maximum formula depth
`≤ d`. -/
structure LKDerivation {n : Nat} (cnf : CNF n) (d : Nat) (target : LKSequent n) where
  steps : List (LKStep n)
  valid : lkStepsValid cnf [] steps = true
  nonempty : steps ≠ []
  last_eq : (lkRun [] steps).getD (steps.length - 1) ⟨[], []⟩ = target
  depth_le : (lkRun [] steps).foldl (fun acc S => max acc S.depth) 0 ≤ d

/-- Total symbol size of an `LKDerivation`. -/
def LKDerivation.symbolSize {n : Nat} {cnf : CNF n} {d : Nat} {target : LKSequent n}
    (π : LKDerivation cnf d target) : Nat :=
  (lkRun [] π.steps).foldl (fun acc S => acc + S.size) 0 + 1

/-- Step count (number of proof lines) of an `LKDerivation`. -/
def LKDerivation.stepCount {n : Nat} {cnf : CNF n} {d : Nat} {target : LKSequent n}
    (π : LKDerivation cnf d target) : Nat :=
  π.steps.length

/-- Step count is strictly bounded by `symbolSize` (`stepCount < symbolSize`). -/
theorem LKDerivation.stepCount_lt_symbolSize {n : Nat} {cnf : CNF n} {d : Nat}
    {target : LKSequent n} (π : LKDerivation cnf d target) :
    π.stepCount < π.symbolSize := by
  dsimp only [LKDerivation.stepCount, LKDerivation.symbolSize]
  rw [foldl_add_lkSize_eq, Nat.zero_add]
  have hge : ∀ l : List (LKSequent n), l.length ≤ (l.map LKSequent.size).sum := by
    intro l
    induction l with
    | nil => simp
    | cons S ss ih =>
        simp only [List.length_cons, List.map_cons, List.sum_cons, LKSequent.size]
        omega
  have hl := hge (lkRun [] π.steps)
  rw [lkRun_length, List.length_nil, Nat.zero_add] at hl
  omega

/-- Concrete bounded-depth `LK_d` refutation deriving the empty sequent `⟨[], []⟩`. -/
abbrev LKRefutation {n : Nat} (cnf : CNF n) (d : Nat) :=
  LKDerivation cnf d ⟨[], []⟩

/-- **Choice-free Soundness of `LK_d` (`lkDerivation_sound`):**
Every `LKDerivation cnf d target` certifies `cnf.eval a = true → target.eval a = true`. -/
theorem lkDerivation_sound {n : Nat} {cnf : CNF n} {d : Nat} {target : LKSequent n}
    (π : LKDerivation cnf d target) :
    ∀ a : Assignment n, cnf.eval a = true → target.eval a = true := by
  intro a ha
  have hall := lkStepsValid_sound_inv cnf π.steps [] a ha π.valid (fun _ h => by cases h)
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlt : π.steps.length - 1 < (lkRun [] π.steps).length := by
    rw [lkRun_length, List.length_nil, Nat.zero_add]
    exact Nat.sub_lt hpos Nat.one_pos
  have hmem : (lkRun [] π.steps).getD (π.steps.length - 1) ⟨[], []⟩ ∈ lkRun [] π.steps := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.getElem_mem hlt
  have hev := hall _ hmem
  rwa [π.last_eq] at hev

/-- Every `LKRefutation cnf d` certifies `cnf.Unsatisfiable`. -/
theorem lkRefutation_sound {n : Nat} {cnf : CNF n} {d : Nat} (π : LKRefutation cnf d) :
    cnf.Unsatisfiable := by
  intro a
  cases ha : cnf.eval a with
  | false => rfl
  | true =>
      exfalso
      have h := lkDerivation_sound π a ha
      cases h

/-- Krajíček's depth-`d` propositional sequent calculus `LK_d` packaged as a `CNFProofSystem`. -/
def lkSystem (d : Nat) : CNFProofSystem where
  Proof := fun cnf => LKRefutation cnf d
  size := fun π => π.symbolSize
  sound := fun π => lkRefutation_sound π

/-- Monotone depth widening for `LKDerivation`, preserving exact `symbolSize` and `stepCount`. -/
def lkDerivation_widen_depth {n : Nat} {cnf : CNF n} {d₁ d₂ : Nat} {target : LKSequent n}
    (hd : d₁ ≤ d₂) (π : LKDerivation cnf d₁ target) :
    { π' : LKDerivation cnf d₂ target // π'.symbolSize = π.symbolSize } :=
  ⟨{ steps := π.steps
     valid := π.valid
     nonempty := π.nonempty
     last_eq := π.last_eq
     depth_le := Nat.le_trans π.depth_le hd }, rfl⟩

/-- Monotone depth widening for `LKRefutation`. -/
def lkRefutation_widen_depth {n : Nat} {cnf : CNF n} {d₁ d₂ : Nat}
    (hd : d₁ ≤ d₂) (π : LKRefutation cnf d₁) :
    { π' : LKRefutation cnf d₂ // π'.symbolSize = π.symbolSize } :=
  lkDerivation_widen_depth hd π

/-- Whenever `d₁ ≤ d₂`, `LK_{d₂}` `p`-simulates `LK_{d₁}` with zero size overhead. -/
theorem lkSystem_p_simulates_of_le {d₁ d₂ : Nat} (hd : d₁ ≤ d₂) :
    PSimulates (lkSystem d₂) (lkSystem d₁) := by
  refine ⟨1, 1, fun {n cnf} π => ?_⟩
  obtain ⟨π', hsz⟩ := lkRefutation_widen_depth hd π
  refine ⟨π', ?_⟩
  show π'.symbolSize ≤ 1 * (π.symbolSize + cnfSize cnf + n + 2) ^ 1
  rw [hsz, Nat.pow_one, Nat.one_mul]
  omega

/-- Incremental builder accumulating valid `LKStep n`s within depth bound `d` and per-sequent size
bound `maxSz`. -/
structure LKBuilder {n : Nat} (cnf : CNF n) (d maxSz : Nat) where
  steps : List (LKStep n)
  valid : lkStepsValid cnf [] steps = true
  depth_le : ∀ S ∈ lkRun [] steps, S.depth ≤ d
  size_le : ∀ S ∈ lkRun [] steps, S.size ≤ maxSz

/-- Empty `LKBuilder`. -/
def LKBuilder.empty {n : Nat} (cnf : CNF n) (d maxSz : Nat) : LKBuilder cnf d maxSz where
  steps := []
  valid := rfl
  depth_le := fun _ h => by cases h
  size_le := fun _ h => by cases h

/-- Append one valid step `s` to an `LKBuilder`, returning the updated builder and step index. -/
def LKBuilder.push {n : Nat} {cnf : CNF n} {d maxSz : Nat} (B : LKBuilder cnf d maxSz)
    (s : LKStep n) (hv : s.isValid cnf (lkRun [] B.steps) = true)
    (hdep : s.sequent.depth ≤ d) (hsz : s.sequent.size ≤ maxSz) :
    LKBuilder cnf d maxSz × Nat :=
  let B' : LKBuilder cnf d maxSz :=
    { steps := B.steps ++ [s]
      valid := by
        rw [lkStepsValid_append, B.valid, Bool.true_and]
        dsimp only [lkStepsValid]
        rw [hv]; rfl
      depth_le := fun S hS => by
        rw [lkRun_append] at hS
        dsimp only [lkRun] at hS
        rcases List.mem_append.mp hS with hp | hs
        · exact B.depth_le S hp
        · rcases List.mem_singleton.mp hs with rfl; exact hdep
      size_le := fun S hS => by
        rw [lkRun_append] at hS
        dsimp only [lkRun] at hS
        rcases List.mem_append.mp hS with hp | hs
        · exact B.size_le S hp
        · rcases List.mem_singleton.mp hs with rfl; exact hsz }
  (B', B.steps.length)

/-- Lookup of the newly pushed step in `LKBuilder.push`. -/
theorem LKBuilder.push_getElem? {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (B : LKBuilder cnf d maxSz) (s : LKStep n)
    (hv : s.isValid cnf (lkRun [] B.steps) = true)
    (hdep : s.sequent.depth ≤ d) (hsz : s.sequent.size ≤ maxSz) :
    GetElem?.getElem? (lkRun [] (B.push s hv hdep hsz).1.steps) (B.push s hv hdep hsz).2 =
      some s.sequent := by
  dsimp only [LKBuilder.push]
  rw [lkRun_append]
  dsimp only [lkRun]
  have hlen : (lkRun [] B.steps).length = B.steps.length := by
    rw [lkRun_length, List.length_nil, Nat.zero_add]
  rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
  rfl

/-- Explicit left-weakening combinator on `LKBuilder`: from `Γ ⇒ Δ` derive `φ :: Γ ⇒ Δ`. -/
def LKBuilder.weakL {n : Nat} {cnf : CNF n} {d maxSz : Nat} (B : LKBuilder cnf d maxSz)
    (i : Nat) (φ : LKFormula n) (Γ Δ : List (LKFormula n))
    (hi : GetElem?.getElem? (lkRun [] B.steps) i = some ⟨Γ, Δ⟩)
    (hdep : (⟨φ :: Γ, Δ⟩ : LKSequent n).depth ≤ d)
    (hsz : (⟨φ :: Γ, Δ⟩ : LKSequent n).size ≤ maxSz) : LKBuilder cnf d maxSz × Nat :=
  B.push (.struct i (φ :: Γ) Δ)
    (by dsimp only [LKStep.isValid]; rw [hi, Bool.and_eq_true]
        exact ⟨(listSubsetBool_eq_true_iff _ _).mpr fun _ h => List.mem_cons_of_mem _ h,
               (listSubsetBool_eq_true_iff _ _).mpr fun _ h => h⟩) hdep hsz

/-- Explicit right-weakening combinator on `LKBuilder`: from `Γ ⇒ Δ` derive `Γ ⇒ φ :: Δ`. -/
def LKBuilder.weakR {n : Nat} {cnf : CNF n} {d maxSz : Nat} (B : LKBuilder cnf d maxSz)
    (i : Nat) (φ : LKFormula n) (Γ Δ : List (LKFormula n))
    (hi : GetElem?.getElem? (lkRun [] B.steps) i = some ⟨Γ, Δ⟩)
    (hdep : (⟨Γ, φ :: Δ⟩ : LKSequent n).depth ≤ d)
    (hsz : (⟨Γ, φ :: Δ⟩ : LKSequent n).size ≤ maxSz) : LKBuilder cnf d maxSz × Nat :=
  B.push (.struct i Γ (φ :: Δ))
    (by dsimp only [LKStep.isValid]; rw [hi, Bool.and_eq_true]
        exact ⟨(listSubsetBool_eq_true_iff _ _).mpr fun _ h => h,
               (listSubsetBool_eq_true_iff _ _).mpr fun _ h => List.mem_cons_of_mem _ h⟩) hdep hsz

/-- Explicit left-contraction combinator on `LKBuilder`: from `φ :: φ :: Γ ⇒ Δ` derive `φ :: Γ ⇒ Δ`. -/
def LKBuilder.contrL {n : Nat} {cnf : CNF n} {d maxSz : Nat} (B : LKBuilder cnf d maxSz)
    (i : Nat) (φ : LKFormula n) (Γ Δ : List (LKFormula n))
    (hi : GetElem?.getElem? (lkRun [] B.steps) i = some ⟨φ :: φ :: Γ, Δ⟩)
    (hdep : (⟨φ :: Γ, Δ⟩ : LKSequent n).depth ≤ d)
    (hsz : (⟨φ :: Γ, Δ⟩ : LKSequent n).size ≤ maxSz) : LKBuilder cnf d maxSz × Nat :=
  B.push (.struct i (φ :: Γ) Δ)
    (by dsimp only [LKStep.isValid]; rw [hi, Bool.and_eq_true]
        exact ⟨(listSubsetBool_eq_true_iff _ _).mpr fun _ h => by
                 rcases List.mem_cons.mp h with rfl | h' <;> [exact List.mem_cons_self; exact h'],
               (listSubsetBool_eq_true_iff _ _).mpr fun _ h => h⟩) hdep hsz

/-- Explicit right-contraction combinator on `LKBuilder`: from `Γ ⇒ φ :: φ :: Δ` derive `Γ ⇒ φ :: Δ`. -/
def LKBuilder.contrR {n : Nat} {cnf : CNF n} {d maxSz : Nat} (B : LKBuilder cnf d maxSz)
    (i : Nat) (φ : LKFormula n) (Γ Δ : List (LKFormula n))
    (hi : GetElem?.getElem? (lkRun [] B.steps) i = some ⟨Γ, φ :: φ :: Δ⟩)
    (hdep : (⟨Γ, φ :: Δ⟩ : LKSequent n).depth ≤ d)
    (hsz : (⟨Γ, φ :: Δ⟩ : LKSequent n).size ≤ maxSz) : LKBuilder cnf d maxSz × Nat :=
  B.push (.struct i Γ (φ :: Δ))
    (by dsimp only [LKStep.isValid]; rw [hi, Bool.and_eq_true]
        exact ⟨(listSubsetBool_eq_true_iff _ _).mpr fun _ h => h,
               (listSubsetBool_eq_true_iff _ _).mpr fun _ h => by
                 rcases List.mem_cons.mp h with rfl | h' <;> [exact List.mem_cons_self; exact h']⟩) hdep hsz

/-- Extract an `LKDerivation` from a non-empty `LKBuilder` whose last step derives `target`,
bounding `symbolSize` by `B.steps.length * maxSz + 1`. -/
def LKBuilder.toDerivation {n : Nat} {cnf : CNF n} {d maxSz : Nat} (B : LKBuilder cnf d maxSz)
    {target : LKSequent n} (hne : B.steps ≠ [])
    (hlast : (lkRun [] B.steps).getD (B.steps.length - 1) ⟨[], []⟩ = target) :
    { π : LKDerivation cnf d target // π.symbolSize ≤ B.steps.length * maxSz + 1 } :=
  let π : LKDerivation cnf d target :=
    { steps := B.steps
      valid := B.valid
      nonempty := hne
      last_eq := hlast
      depth_le := (foldl_max_lkDepth_le_iff (lkRun [] B.steps) 0 d).mpr ⟨Nat.zero_le d, B.depth_le⟩ }
  ⟨π, by
    dsimp only [LKDerivation.symbolSize, π]
    rw [foldl_add_lkSize_eq, Nat.zero_add]
    have hsum : ∀ l : List (LKSequent n), (∀ S ∈ l, S.size ≤ maxSz) →
        (l.map LKSequent.size).sum ≤ l.length * maxSz := fun l hl => by
      induction l with
      | nil => simp
      | cons S ss ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
          have := hl S List.mem_cons_self
          have := ih fun T hT => hl T (List.mem_cons_of_mem _ hT); omega
    have h := hsum (lkRun [] B.steps) B.size_le
    rw [lkRun_length, List.length_nil, Nat.zero_add] at h; omega⟩

/-! ## Section 3: Closure of `LK_d` Under Partial Truth Assignments (`LKRestriction`) -/

/-- Check whether partial restriction `ρ` already satisfies clause `c`. -/
def clauseSatByRes {n : Nat} (ρ : LKRestriction n) (c : Clause n) : Bool :=
  c.any fun l => match ρ l.var with | some b => b == l.sign | none => false

/-- Constructively find a literal in `c` satisfied by `ρ`, if one exists. -/
def findSatLit {n : Nat} (ρ : LKRestriction n) : Clause n → Option (Lit n)
  | [] => none
  | l :: ls =>
      match ρ l.var with
      | some b => if b == l.sign then some l else findSatLit ρ ls
      | none => findSatLit ρ ls

private theorem findSatLit_spec {n : Nat} (ρ : LKRestriction n) :
    ∀ c : Clause n,
      (∀ l, findSatLit ρ c = some l → l ∈ c ∧
        (match ρ l.var with | some b => b == l.sign | none => false) = true) ∧
      (findSatLit ρ c = none → clauseSatByRes ρ c = false)
  | [] => ⟨(fun _ h => nomatch h), (fun _ => rfl)⟩
  | l :: ls => by
      obtain ⟨ih1, ih2⟩ := findSatLit_spec ρ ls
      dsimp only [findSatLit, clauseSatByRes]
      cases hrv : ρ l.var with
      | none =>
          refine ⟨fun x hx => ?_, fun hn => ?_⟩
          · obtain ⟨hm, hs⟩ := ih1 x hx; exact ⟨List.mem_cons_of_mem _ hm, hs⟩
          · simp only [List.any_cons, hrv, Bool.false_or]; exact ih2 hn
      | some b =>
          cases hbs : (b == l.sign) with
          | true =>
              refine ⟨fun x hx => ?_, fun hn => by simp [hbs] at hn⟩
              simp only [hbs, ↓reduceIte, Option.some.injEq] at hx
              subst hx
              exact ⟨List.mem_cons_self, by simp [hrv, hbs]⟩
          | false =>
              refine ⟨fun x hx => ?_, fun hn => ?_⟩
              · simp only [hbs, Bool.false_eq_true, ↓reduceIte] at hx
                obtain ⟨hm, hs⟩ := ih1 x hx; exact ⟨List.mem_cons_of_mem _ hm, hs⟩
              · simp only [hbs, Bool.false_eq_true, ↓reduceIte] at hn
                simp only [List.any_cons, hrv, hbs, Bool.false_or]; exact ih2 hn

/-- Strip all literals assigned by `ρ` from a clause `c`. -/
def restrictClause {n : Nat} (ρ : LKRestriction n) (c : Clause n) : Clause n :=
  c.filter fun l => (ρ l.var).isNone

/-- Apply partial restriction `ρ` to a CNF `cnf`: drop clauses already satisfied by `ρ` and strip
falsified literals from the remaining clauses. -/
def restrictCNF {n : Nat} (ρ : LKRestriction n) (cnf : CNF n) : CNF n :=
  (cnf.filter fun c => !(clauseSatByRes ρ c)).map (restrictClause ρ)

/-- Semantic characterization of `restrictClause`: if `c` is not already satisfied by `ρ`, then
`(restrictClause ρ c).eval a = c.eval (ρ.extend a)`. -/
theorem eval_restrictClause_of_not_sat {n : Nat} (ρ : LKRestriction n) (a : Assignment n)
    (c : Clause n) (hns : clauseSatByRes ρ c = false) :
    (restrictClause ρ c).eval a = c.eval (ρ.extend a) := by
  dsimp only [restrictClause, Clause.eval]
  induction c with
  | nil => rfl
  | cons l ls ih =>
      simp only [clauseSatByRes, List.any_cons, Bool.or_eq_false_iff] at hns
      rw [List.filter_cons]
      cases hv : ρ l.var with
      | none =>
          simp only [Option.isNone_none, ↓reduceIte, List.any_cons]
          have hl : l.eval a = l.eval (ρ.extend a) := by
            dsimp only [Lit.eval, LKRestriction.extend]; rw [hv]; rfl
          rw [hl, ih hns.2]
      | some b =>
          simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, List.any_cons]
          have hne : b ≠ l.sign := by
            intro heq; simp [hv, heq] at hns
          have hlf : l.eval (ρ.extend a) = false := by
            dsimp only [Lit.eval, LKRestriction.extend]; rw [hv, Option.getD_some]
            cases b <;> cases hls : l.sign <;> simp_all
          rw [hlf, Bool.false_or, ih hns.2]

/-- Exact semantic preservation for `restrictCNF`: `(restrictCNF ρ cnf).eval a = cnf.eval (ρ.extend a)`. -/
theorem eval_restrictCNF {n : Nat} (ρ : LKRestriction n) (a : Assignment n) (cnf : CNF n) :
    (restrictCNF ρ cnf).eval a = cnf.eval (ρ.extend a) := by
  dsimp only [restrictCNF, CNF.eval]
  induction cnf with
  | nil => rfl
  | cons c cs ih =>
      rw [List.filter_cons, List.all_cons]
      cases hsat : clauseSatByRes ρ c with
      | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hc : c.eval (ρ.extend a) = true := by
            obtain ⟨l, hl, hlb⟩ := List.any_eq_true.mp hsat
            refine List.any_eq_true.mpr ⟨l, hl, ?_⟩
            dsimp only [Lit.eval, LKRestriction.extend]
            cases hv : ρ l.var with
            | none => rw [hv] at hlb; cases hlb
            | some b =>
                rw [hv] at hlb
                have heq : b = l.sign := beq_iff_eq.mp hlb
                rw [Option.getD_some, heq]; cases l.sign <;> rfl
          rw [hc, Bool.true_and, ih]
      | false =>
          simp only [Bool.not_false, ↓reduceIte, List.map_cons, List.all_cons]
          rw [eval_restrictClause_of_not_sat ρ a c hsat, ih]

private theorem mem_restrict_map {n : Nat} (ρ : LKRestriction n) (xs ys : List (LKFormula n))
    (h : ∀ x ∈ xs, x ∈ ys) :
    ∀ x ∈ xs.map (LKFormula.restrict ρ), x ∈ ys.map (LKFormula.restrict ρ) := by
  intro x hx
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
  exact List.mem_map.mpr ⟨u, h u hu, rfl⟩

private theorem restrict_getD {n : Nat} (ρ : LKRestriction n) (fs : List (LKFormula n)) (k : Nat)
    (hk : k < fs.length) :
    (fs.map (LKFormula.restrict ρ)).getD k (.const false) =
      (fs.getD k (.const false)).restrict ρ := by
  have hk' : k < (fs.map (LKFormula.restrict ρ)).length := by simp [hk]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some,
      List.getElem_map]

private theorem idxMap_spec_push {α β : Type} (defA : α) (f : α → β)
    {prev : List α} {idxMap : List Nat} {runOld extra : List β} {x : α} {newIdx : Nat}
    (hlen : idxMap.length = prev.length)
    (hspec : ∀ i, i < prev.length →
      GetElem?.getElem? runOld (idxMap.getD i 0) = some (f ((prev[i]?).getD defA)))
    (hnew : GetElem?.getElem? (runOld ++ extra) newIdx = some (f x)) :
    ∀ i, i < (prev ++ [x]).length →
      GetElem?.getElem? (runOld ++ extra) ((idxMap ++ [newIdx]).getD i 0) =
        some (f ((GetElem?.getElem? (prev ++ [x]) i).getD defA)) := by
  intro i hi
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hlt : i < prev.length
  · have h1 : (idxMap ++ [newIdx]).getD i 0 = idxMap.getD i 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hlen]; omega),
          ← List.getD_eq_getElem?_getD]
    rw [h1]
    have hs := hspec i hlt
    have hidx_lt : idxMap.getD i 0 < runOld.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hs; cases hs
    rw [List.getElem?_append_left hidx_lt, hs, List.getElem?_append_left hlt]
  · have heq : i = prev.length := by omega
    subst heq
    have h1 : (idxMap ++ [newIdx]).getD prev.length 0 = newIdx := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen]),
          hlen, Nat.sub_self]; rfl
    rw [h1, hnew, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl

private theorem sum_le_len_mul_generic {α : Type} (sz : α → Nat) (l : List α) (B : Nat)
    (hB : ∀ x ∈ l, sz x ≤ B) : (l.map sz).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons X xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      have h1 := hB X List.mem_cons_self
      have h2 := ih fun Y hY => hB Y (List.mem_cons_of_mem _ hY)
      omega

private theorem clause_len_le_cnfSize_loc {n : Nat} {cnf : CNF n} {c : Clause n}
    (hc : c ∈ cnf) : c.length ≤ cnfSize cnf := by
  induction cnf with
  | nil => cases hc
  | cons d ds ih =>
      dsimp only [cnfSize]
      rcases List.mem_cons.mp hc with rfl | hr
      · omega
      · have := ih hr; omega

private theorem foldl_add_ac0Size_eq {n : Nat} (l : List (AC0Sequent n)) (init : Nat) :
    l.foldl (fun acc S => acc + S.size) init = init + (l.map AC0Sequent.size).sum := by
  induction l generalizing init with
  | nil => simp
  | cons S ss ih => rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]; omega

/-- State of the step-by-step restriction compiler translating an `LK_d` trace into a restricted
`LK_d` trace over `restrictCNF ρ cnf` with index map `idxMap`. -/
private structure RestrictState {n : Nat} (cnf : CNF n) (ρ : LKRestriction n) (d : Nat)
    (prev : List (LKSequent n)) where
  steps : List (LKStep n)
  valid : lkStepsValid (restrictCNF ρ cnf) [] steps = true
  depth_le : ∀ S ∈ lkRun [] steps, S.depth ≤ d
  idxMap : List Nat
  idxMap_len : idxMap.length = prev.length
  idxMap_spec : ∀ i, i < prev.length →
    GetElem?.getElem? (lkRun [] steps) (idxMap.getD i 0) =
      some ((prev[i]?).getD ⟨[], []⟩ |>.restrict ρ)
  size_le : (lkRun [] steps).foldl (fun acc S => acc + S.size) 0 ≤
    2 * (prev.foldl (fun acc S => acc + S.size) 0) + 4 * prev.length

private def restrict_emit_step {n : Nat} {cnf : CNF n} {ρ : LKRestriction n} {d : Nat}
    {prev : List (LKSequent n)} (st : RestrictState cnf ρ d prev)
    (s : LKStep n) (hv : s.isValid cnf prev = true) (hdep : s.sequent.depth ≤ d) :
    RestrictState cnf ρ d (prev ++ [s.sequent]) := by
  -- Helper for appending a single restricted step `s'` whose sequent is `s.sequent.restrict ρ`.
  have mkSingle : ∀ (s' : LKStep n), s'.sequent = s.sequent.restrict ρ →
      s'.isValid (restrictCNF ρ cnf) (lkRun [] st.steps) = true →
      RestrictState cnf ρ d (prev ++ [s.sequent]) := fun s' hseq hv' =>
    { steps := st.steps ++ [s']
      valid := by
        rw [lkStepsValid_append, st.valid, Bool.true_and]
        dsimp only [lkStepsValid]; rw [hv']; rfl
      depth_le := fun S hS => by
        rw [lkRun_append] at hS; dsimp only [lkRun] at hS
        rcases List.mem_append.mp hS with hp | hs
        · exact st.depth_le S hp
        · rcases List.mem_singleton.mp hs with rfl
          rw [hseq, LKSequent.depth_restrict]; exact hdep
      idxMap := st.idxMap ++ [st.steps.length]
      idxMap_len := by simp [st.idxMap_len]
      idxMap_spec := by
        rw [lkRun_append]; dsimp only [lkRun]
        refine idxMap_spec_push ⟨[], []⟩ (LKSequent.restrict ρ) st.idxMap_len st.idxMap_spec ?_
        have hlen : (lkRun [] st.steps).length = st.steps.length := by
          rw [lkRun_length, List.length_nil, Nat.zero_add]
        rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]; simp [hseq]
      size_le := by
        rw [lkRun_append]; dsimp only [lkRun]
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil,
            List.foldl_append, List.foldl_cons, List.foldl_nil,
            List.length_append, List.length_singleton, hseq, LKSequent.size_restrict]
        have := st.size_le
        omega }
  -- Helper for appending two steps `[s1, s2]` where `s2.sequent = s.sequent.restrict ρ`.
  have mkPair : ∀ (s₁ s₂ : LKStep n),
      s₁.isValid (restrictCNF ρ cnf) (lkRun [] st.steps) = true →
      s₁.sequent.depth ≤ d →
      s₁.sequent.size ≤ s.sequent.size + 2 →
      s₂.sequent = s.sequent.restrict ρ →
      s₂.isValid (restrictCNF ρ cnf) (lkRun [] st.steps ++ [s₁.sequent]) = true →
      RestrictState cnf ρ d (prev ++ [s.sequent]) := fun s₁ s₂ hv₁ hdep₁ hsz₁ hseq₂ hv₂ =>
    { steps := st.steps ++ [s₁, s₂]
      valid := by
        rw [lkStepsValid_append, st.valid, Bool.true_and]
        dsimp only [lkStepsValid]; rw [hv₁, Bool.true_and, hv₂]; rfl
      depth_le := fun S hS => by
        rw [lkRun_append] at hS; dsimp only [lkRun] at hS
        rcases List.mem_append.mp hS with h12 | hs₂
        · rcases List.mem_append.mp h12 with hp | hs₁
          · exact st.depth_le S hp
          · rcases List.mem_singleton.mp hs₁ with rfl; exact hdep₁
        · rcases List.mem_singleton.mp hs₂ with rfl
          rw [hseq₂, LKSequent.depth_restrict]; exact hdep
      idxMap := st.idxMap ++ [st.steps.length + 1]
      idxMap_len := by simp [st.idxMap_len]
      idxMap_spec := by
        rw [lkRun_append]; dsimp only [lkRun]; rw [List.append_assoc]
        refine idxMap_spec_push ⟨[], []⟩ (LKSequent.restrict ρ) st.idxMap_len st.idxMap_spec ?_
        have hlen : (lkRun [] st.steps).length = st.steps.length := by
          rw [lkRun_length, List.length_nil, Nat.zero_add]
        rw [List.getElem?_append_right (by omega), hlen,
            show st.steps.length + 1 - st.steps.length = 1 by omega]; simp [hseq₂]
      size_le := by
        rw [lkRun_append]; dsimp only [lkRun]
        rw [List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
            List.foldl_cons, List.foldl_nil,
            List.foldl_append, List.foldl_cons, List.foldl_nil,
            List.length_append, List.length_singleton, hseq₂, LKSequent.size_restrict]
        have := st.size_le
        omega }
  -- Helper: lookup `prev[i]? = some T` gives `(lkRun [] st.steps)[st.idxMap.getD i 0]? = some (T.restrict ρ)`.
  have lookup : ∀ {i : Nat} {T : LKSequent n}, prev[i]? = some T →
      GetElem?.getElem? (lkRun [] st.steps) (st.idxMap.getD i 0) = some (T.restrict ρ) := fun {i T} hi => by
    have hlt : i < prev.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hi; cases hi
    have hsp := st.idxMap_spec i hlt
    rw [hi, Option.getD_some] at hsp
    exact hsp
  cases s with
  | ax φ =>
      exact mkSingle (.ax (φ.restrict ρ)) rfl rfl
  | constFalseL =>
      exact mkSingle .constFalseL rfl rfl
  | constTrueR =>
      exact mkSingle .constTrueR rfl rfl
  | hyp c =>
      dsimp only [LKStep.isValid] at hv
      have hc_mem : c ∈ cnf := of_decide_eq_true hv
      cases hfind : findSatLit ρ c with
      | some l =>
          -- Literal `l ∈ c` is satisfied by `ρ`: either `.const true ∈ rhs` or `.const false ∈ lhs`.
          obtain ⟨hl, hlb⟩ := (findSatLit_spec ρ c).1 l hfind
          cases hrv : ρ l.var with
          | none => rw [hrv] at hlb; cases hlb
          | some b =>
              rw [hrv] at hlb
              have hbs : b = l.sign := beq_iff_eq.mp hlb
              cases hls : l.sign with
              | true =>
                  have hb : b = true := by rw [hbs, hls]
                  have hpos : LKFormula.var l.var ∈ clausePosVars c :=
                    mem_clausePosVars_iff.mpr ⟨l.var, rfl, by
                      have : l = ⟨l.var, true⟩ := by cases l; simp_all
                      rwa [← this]⟩
                  have htr_mem : LKFormula.const true ∈
                      ((clauseToLKSequent c).restrict ρ).rhs := by
                    dsimp only [LKSequent.restrict, clauseToLKSequent]
                    refine List.mem_map.mpr ⟨.var l.var, hpos, ?_⟩
                    dsimp only [LKFormula.restrict]; rw [hrv, hb]
                  refine mkPair .constTrueR
                    (.struct st.steps.length ((clauseToLKSequent c).restrict ρ).lhs
                      ((clauseToLKSequent c).restrict ρ).rhs)
                    rfl (Nat.zero_le d)
                    (by
                      have h1 : (LKStep.constTrueR : LKStep n).sequent.size = 2 := rfl
                      have h2 : 1 ≤ (LKStep.hyp c).sequent.size := by
                        dsimp only [LKStep.sequent, LKSequent.size]; omega
                      omega)
                    rfl ?_
                  dsimp only [LKStep.isValid]
                  have hlen : (lkRun [] st.steps).length = st.steps.length := by
                    rw [lkRun_length, List.length_nil, Nat.zero_add]
                  rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
                  dsimp only [List.getElem?_cons_zero, LKStep.sequent]
                  rw [Bool.and_eq_true]
                  exact ⟨(listSubsetBool_eq_true_iff _ _).mpr (fun _ h => by cases h),
                         (listSubsetBool_eq_true_iff _ _).mpr (fun x hx => by
                           rcases List.mem_singleton.mp hx with rfl; exact htr_mem)⟩
              | false =>
                  have hb : b = false := by rw [hbs, hls]
                  have hneg : LKFormula.var l.var ∈ clauseNegVars c :=
                    mem_clauseNegVars_iff.mpr ⟨l.var, rfl, by
                      have : l = ⟨l.var, false⟩ := by cases l; simp_all
                      rwa [← this]⟩
                  have hfl_mem : LKFormula.const false ∈
                      ((clauseToLKSequent c).restrict ρ).lhs := by
                    dsimp only [LKSequent.restrict, clauseToLKSequent]
                    refine List.mem_map.mpr ⟨.var l.var, hneg, ?_⟩
                    dsimp only [LKFormula.restrict]; rw [hrv, hb]
                  refine mkPair .constFalseL
                    (.struct st.steps.length ((clauseToLKSequent c).restrict ρ).lhs
                      ((clauseToLKSequent c).restrict ρ).rhs)
                    rfl (Nat.zero_le d)
                    (by
                      have h1 : (LKStep.constFalseL : LKStep n).sequent.size = 2 := rfl
                      have h2 : 1 ≤ (LKStep.hyp c).sequent.size := by
                        dsimp only [LKStep.sequent, LKSequent.size]; omega
                      omega)
                    rfl ?_
                  dsimp only [LKStep.isValid]
                  have hlen : (lkRun [] st.steps).length = st.steps.length := by
                    rw [lkRun_length, List.length_nil, Nat.zero_add]
                  rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
                  dsimp only [List.getElem?_cons_zero, LKStep.sequent]
                  rw [Bool.and_eq_true]
                  exact ⟨(listSubsetBool_eq_true_iff _ _).mpr (fun x hx => by
                           rcases List.mem_singleton.mp hx with rfl; exact hfl_mem),
                         (listSubsetBool_eq_true_iff _ _).mpr (fun _ h => by cases h)⟩
      | none =>
          have hsat : clauseSatByRes ρ c = false := (findSatLit_spec ρ c).2 hfind
          have hrc_mem : restrictClause ρ c ∈ restrictCNF ρ cnf := by
            dsimp only [restrictCNF]
            refine List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hc_mem, by simp [hsat]⟩, rfl⟩
          have hsubL : ∀ x ∈ (clauseToLKSequent (restrictClause ρ c)).lhs,
              x ∈ ((clauseToLKSequent c).restrict ρ).lhs := by
            intro x hx
            obtain ⟨v, rfl, hmem⟩ := mem_clauseNegVars_iff.mp hx
            dsimp only [restrictClause] at hmem
            obtain ⟨hc_l, hnone⟩ := List.mem_filter.mp hmem
            have hrv : ρ v = none := Option.isNone_iff_eq_none.mp hnone
            refine List.mem_map.mpr ⟨.var v, mem_clauseNegVars_iff.mpr ⟨v, rfl, hc_l⟩, ?_⟩
            dsimp only [LKFormula.restrict]; rw [hrv]
          have hsubR : ∀ x ∈ (clauseToLKSequent (restrictClause ρ c)).rhs,
              x ∈ ((clauseToLKSequent c).restrict ρ).rhs := by
            intro x hx
            obtain ⟨v, rfl, hmem⟩ := mem_clausePosVars_iff.mp hx
            dsimp only [restrictClause] at hmem
            obtain ⟨hc_l, hnone⟩ := List.mem_filter.mp hmem
            have hrv : ρ v = none := Option.isNone_iff_eq_none.mp hnone
            refine List.mem_map.mpr ⟨.var v, mem_clausePosVars_iff.mpr ⟨v, rfl, hc_l⟩, ?_⟩
            dsimp only [LKFormula.restrict]; rw [hrv]
          have hsz_rc : (clauseToLKSequent (restrictClause ρ c)).size ≤
              (clauseToLKSequent c).size + 2 := by
            -- Every element of `clauseNegVars (restrictClause ρ c)` appears in `clauseNegVars c` (both nodup).
            dsimp only [LKSequent.size, clauseToLKSequent]
            have hlenSub : ∀ (p q : Fin n → Bool), (∀ v, p v = true → q v = true) →
                ((List.finRange n).filter p).length ≤ ((List.finRange n).filter q).length := by
              intro p q hpq
              have aux : ∀ (l : List (Fin n)),
                  (l.filter p).length ≤ (l.filter q).length := by
                intro l
                induction l with
                | nil => simp
                | cons a as ih =>
                    rw [List.filter_cons, List.filter_cons]
                    cases hp : p a with
                    | true =>
                        have hq := hpq a hp
                        simp [hq]; omega
                    | false =>
                        cases q a <;> simp <;> omega
              exact aux (List.finRange n)
            have hsumVar : ∀ (l : List (Fin n)),
                LKFormula.size.sumSize (l.map LKFormula.var) = l.length := by
              intro l
              induction l with
              | nil => rfl
              | cons a as ih => simp [LKFormula.size.sumSize, LKFormula.size, ih]; omega
            dsimp only [clauseNegVars, clausePosVars]
            rw [hsumVar, hsumVar, hsumVar, hsumVar]
            have h1 := hlenSub
              (fun v => decide ((⟨v, false⟩ : Lit n) ∈ restrictClause ρ c))
              (fun v => decide ((⟨v, false⟩ : Lit n) ∈ c))
              (fun v hv => decide_eq_true (List.mem_filter.mp (of_decide_eq_true hv)).1)
            have h2 := hlenSub
              (fun v => decide ((⟨v, true⟩ : Lit n) ∈ restrictClause ρ c))
              (fun v => decide ((⟨v, true⟩ : Lit n) ∈ c))
              (fun v hv => decide_eq_true (List.mem_filter.mp (of_decide_eq_true hv)).1)
            omega
          refine mkPair (.hyp (restrictClause ρ c))
            (.struct st.steps.length ((clauseToLKSequent c).restrict ρ).lhs
              ((clauseToLKSequent c).restrict ρ).rhs)
            (decide_eq_true hrc_mem)
            (by rw [LKStep.sequent, clauseToLKSequent_depth]; exact Nat.zero_le d)
            hsz_rc rfl ?_
          dsimp only [LKStep.isValid]
          have hlen : (lkRun [] st.steps).length = st.steps.length := by
            rw [lkRun_length, List.length_nil, Nat.zero_add]
          rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
          dsimp only [List.getElem?_cons_zero, LKStep.sequent]
          rw [Bool.and_eq_true]
          exact ⟨(listSubsetBool_eq_true_iff _ _).mpr hsubL,
                 (listSubsetBool_eq_true_iff _ _).mpr hsubR⟩
  | struct i Γ' Δ' =>
      dsimp only [LKStep.isValid] at hv
      cases hi : prev[i]? with
      | none => rw [hi] at hv; cases hv
      | some S =>
          rw [hi, Bool.and_eq_true] at hv
          refine mkSingle (.struct (st.idxMap.getD i 0) (Γ'.map (LKFormula.restrict ρ))
            (Δ'.map (LKFormula.restrict ρ))) rfl ?_
          dsimp only [LKStep.isValid]
          rw [lookup hi, Bool.and_eq_true]
          exact ⟨(listSubsetBool_eq_true_iff _ _).mpr
                   (mem_restrict_map ρ S.lhs Γ' ((listSubsetBool_eq_true_iff _ _).mp hv.1)),
                 (listSubsetBool_eq_true_iff _ _).mpr
                   (mem_restrict_map ρ S.rhs Δ' ((listSubsetBool_eq_true_iff _ _).mp hv.2))⟩
  | cut i j φ Γ Δ =>
      dsimp only [LKStep.isValid] at hv
      rw [Bool.and_eq_true] at hv
      refine mkSingle (.cut (st.idxMap.getD i 0) (st.idxMap.getD j 0) (φ.restrict ρ)
        (Γ.map (LKFormula.restrict ρ)) (Δ.map (LKFormula.restrict ρ))) rfl ?_
      dsimp only [LKStep.isValid]
      rw [Bool.and_eq_true]
      exact ⟨decide_eq_true (lookup (of_decide_eq_true hv.1)),
             decide_eq_true (lookup (of_decide_eq_true hv.2))⟩
  | negL i φ Γ Δ =>
      dsimp only [LKStep.isValid] at hv
      refine mkSingle (.negL (st.idxMap.getD i 0) (φ.restrict ρ)
        (Γ.map (LKFormula.restrict ρ)) (Δ.map (LKFormula.restrict ρ))) rfl ?_
      dsimp only [LKStep.isValid]
      exact decide_eq_true (lookup (of_decide_eq_true hv))
  | negR i φ Γ Δ =>
      dsimp only [LKStep.isValid] at hv
      refine mkSingle (.negR (st.idxMap.getD i 0) (φ.restrict ρ)
        (Γ.map (LKFormula.restrict ρ)) (Δ.map (LKFormula.restrict ρ))) rfl ?_
      dsimp only [LKStep.isValid]
      exact decide_eq_true (lookup (of_decide_eq_true hv))
  | bigAndL i k fs Γ Δ =>
      dsimp only [LKStep.isValid] at hv
      rw [Bool.and_eq_true] at hv
      have hk : k < fs.length := of_decide_eq_true hv.1
      refine mkSingle (.bigAndL (st.idxMap.getD i 0) k (fs.map (LKFormula.restrict ρ))
        (Γ.map (LKFormula.restrict ρ)) (Δ.map (LKFormula.restrict ρ)))
        (by simp [LKStep.sequent, LKSequent.restrict, LKFormula.restrict,
                  LKFormula.restrictList_eq_map]) ?_
      dsimp only [LKStep.isValid]
      rw [Bool.and_eq_true, restrict_getD ρ fs k hk]
      exact ⟨decide_eq_true (by simp [hk]), decide_eq_true (lookup (of_decide_eq_true hv.2))⟩
  | bigAndR idxs fs Γ Δ =>
      dsimp only [LKStep.isValid] at hv
      rw [Bool.and_eq_true] at hv
      have hlen : idxs.length = fs.length := of_decide_eq_true hv.1
      have hzip := List.all_eq_true.mp hv.2
      refine mkSingle (.bigAndR (idxs.map fun idx => st.idxMap.getD idx 0)
        (fs.map (LKFormula.restrict ρ)) (Γ.map (LKFormula.restrict ρ))
        (Δ.map (LKFormula.restrict ρ)))
        (by simp [LKStep.sequent, LKSequent.restrict, LKFormula.restrict,
                  LKFormula.restrictList_eq_map]) ?_
      dsimp only [LKStep.isValid]
      rw [Bool.and_eq_true]
      refine ⟨decide_eq_true (by simp [hlen]), List.all_eq_true.mpr fun p hp => ?_⟩
      obtain ⟨k, hk, hpk⟩ := List.mem_iff_getElem.mp hp
      have hk_len : k < fs.length := by simp [hlen] at hk; omega
      have hpair : (idxs[k]'(by omega), fs[k]'hk_len) ∈ idxs.zip fs := by
        rw [List.mem_iff_getElem]; exact ⟨k, by simp [hlen, hk_len], by simp⟩
      have hlu := lookup (of_decide_eq_true (hzip _ hpair))
      have hp_eq : p = (st.idxMap.getD (idxs[k]'(by omega)) 0,
          (fs[k]'hk_len).restrict ρ) := by
        rw [← hpk]; simp
      rw [hp_eq]
      exact decide_eq_true hlu
  | bigOrL idxs fs Γ Δ =>
      dsimp only [LKStep.isValid] at hv
      rw [Bool.and_eq_true] at hv
      have hlen : idxs.length = fs.length := of_decide_eq_true hv.1
      have hzip := List.all_eq_true.mp hv.2
      refine mkSingle (.bigOrL (idxs.map fun idx => st.idxMap.getD idx 0)
        (fs.map (LKFormula.restrict ρ)) (Γ.map (LKFormula.restrict ρ))
        (Δ.map (LKFormula.restrict ρ)))
        (by simp [LKStep.sequent, LKSequent.restrict, LKFormula.restrict,
                  LKFormula.restrictList_eq_map]) ?_
      dsimp only [LKStep.isValid]
      rw [Bool.and_eq_true]
      refine ⟨decide_eq_true (by simp [hlen]), List.all_eq_true.mpr fun p hp => ?_⟩
      obtain ⟨k, hk, hpk⟩ := List.mem_iff_getElem.mp hp
      have hk_len : k < fs.length := by simp [hlen] at hk; omega
      have hpair : (idxs[k]'(by omega), fs[k]'hk_len) ∈ idxs.zip fs := by
        rw [List.mem_iff_getElem]; exact ⟨k, by simp [hlen, hk_len], by simp⟩
      have hlu := lookup (of_decide_eq_true (hzip _ hpair))
      have hp_eq : p = (st.idxMap.getD (idxs[k]'(by omega)) 0,
          (fs[k]'hk_len).restrict ρ) := by
        rw [← hpk]; simp
      rw [hp_eq]
      exact decide_eq_true hlu
  | bigOrR i k fs Γ Δ =>
      dsimp only [LKStep.isValid] at hv
      rw [Bool.and_eq_true] at hv
      have hk : k < fs.length := of_decide_eq_true hv.1
      refine mkSingle (.bigOrR (st.idxMap.getD i 0) k (fs.map (LKFormula.restrict ρ))
        (Γ.map (LKFormula.restrict ρ)) (Δ.map (LKFormula.restrict ρ)))
        (by simp [LKStep.sequent, LKSequent.restrict, LKFormula.restrict,
                  LKFormula.restrictList_eq_map]) ?_
      dsimp only [LKStep.isValid]
      rw [Bool.and_eq_true, restrict_getD ρ fs k hk]
      exact ⟨decide_eq_true (by simp [hk]), decide_eq_true (lookup (of_decide_eq_true hv.2))⟩

private def restrictTrace {n : Nat} (cnf : CNF n) (ρ : LKRestriction n) (d : Nat) :
    ∀ (steps : List (LKStep n)) (prev : List (LKSequent n)),
      lkStepsValid cnf prev steps = true →
      (∀ S ∈ lkRun prev steps, S.depth ≤ d) →
      RestrictState cnf ρ d prev →
      RestrictState cnf ρ d (lkRun prev steps)
  | [], _, _, _, st => st
  | s :: ss, prev, hv, hdep, st =>
      have hv' : s.isValid cnf prev = true ∧ lkStepsValid cnf (prev ++ [s.sequent]) ss = true :=
        Bool.and_eq_true _ _ |>.mp hv
      have hs_mem : s.sequent ∈ lkRun (prev ++ [s.sequent]) ss := by
        rw [lkRun_eq_append_map]
        exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
      let st1 := restrict_emit_step st s hv'.1 (hdep s.sequent hs_mem)
      restrictTrace cnf ρ d ss (prev ++ [s.sequent]) hv'.2 hdep st1

/-- **Closure of `LK_d` under Partial Truth Assignments (`lkDerivation_restrict`):**
Applying any partial restriction `ρ : LKRestriction n` to a depth-`d` `LKDerivation cnf d target`
yields a valid depth-`d` `LKDerivation (restrictCNF ρ cnf) d (target.restrict ρ)` with linear
symbol-size bound `≤ 7 * π.symbolSize`. -/
def lkDerivation_restrict {n : Nat} {cnf : CNF n} {d : Nat} {target : LKSequent n}
    (ρ : LKRestriction n) (π : LKDerivation cnf d target) :
    { π' : LKDerivation (restrictCNF ρ cnf) d (target.restrict ρ) //
      π'.symbolSize ≤ 7 * π.symbolSize } := by
  have hdep_all : ∀ S ∈ lkRun [] π.steps, S.depth ≤ d :=
    ((foldl_max_lkDepth_le_iff (lkRun [] π.steps) 0 d).mp π.depth_le).2
  let st0 : RestrictState cnf ρ d [] :=
    { steps := []
      valid := rfl
      depth_le := fun _ h => by cases h
      idxMap := []
      idxMap_len := rfl
      idxMap_spec := fun _ h => by cases h
      size_le := Nat.zero_le 0 }
  let stF := restrictTrace cnf ρ d π.steps [] π.valid hdep_all st0
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlt : π.steps.length - 1 < (lkRun [] π.steps).length := by
    rw [lkRun_length, List.length_nil, Nat.zero_add]; omega
  have hlast_idx := stF.idxMap_spec (π.steps.length - 1) hlt
  have hprev_last : GetElem?.getElem? (lkRun [] π.steps) (π.steps.length - 1) = some target := by
    have h1 := π.last_eq
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at h1
    rw [List.getElem?_eq_getElem hlt, h1]
  rw [hprev_last, Option.getD_some] at hlast_idx
  -- Append one final `struct` step copying the restricted target to the last position.
  let idx := stF.idxMap.getD (π.steps.length - 1) 0
  let sEnd : LKStep n := .struct idx (target.restrict ρ).lhs (target.restrict ρ).rhs
  have hvEnd : sEnd.isValid (restrictCNF ρ cnf) (lkRun [] stF.steps) = true := by
    dsimp only [sEnd, LKStep.isValid]
    rw [hlast_idx, Bool.and_eq_true]
    exact ⟨(listSubsetBool_eq_true_iff _ _).mpr fun _ h => h,
           (listSubsetBool_eq_true_iff _ _).mpr fun _ h => h⟩
  have ht_dep : target.depth ≤ d := by
    have hmem : target ∈ lkRun [] π.steps := List.mem_of_getElem? hprev_last
    exact hdep_all target hmem
  have ht_sz : target.size ≤ (lkRun [] π.steps).foldl (fun acc S => acc + S.size) 0 := by
    have hmem : target ∈ lkRun [] π.steps := List.mem_of_getElem? hprev_last
    rw [foldl_add_lkSize_eq, Nat.zero_add]
    exact List.le_sum_of_mem (List.mem_map.mpr ⟨target, hmem, rfl⟩)
  let stepsFinal := stF.steps ++ [sEnd]
  have hneFinal : stepsFinal ≠ [] := by simp [stepsFinal]
  have hvalidFinal : lkStepsValid (restrictCNF ρ cnf) [] stepsFinal = true := by
    dsimp only [stepsFinal]
    rw [lkStepsValid_append, stF.valid, Bool.true_and]
    dsimp only [lkStepsValid]; rw [hvEnd]; rfl
  have hdepFinal : (lkRun [] stepsFinal).foldl (fun acc S => max acc S.depth) 0 ≤ d := by
    refine (foldl_max_lkDepth_le_iff _ 0 d).mpr ⟨Nat.zero_le d, fun S hS => ?_⟩
    dsimp only [stepsFinal] at hS
    rw [lkRun_append] at hS; dsimp only [lkRun] at hS
    rcases List.mem_append.mp hS with hp | hs
    · exact stF.depth_le S hp
    · rcases List.mem_singleton.mp hs with rfl
      dsimp only [sEnd, LKStep.sequent]
      rw [LKSequent.depth_restrict]; exact ht_dep
  have hlastFinal : (lkRun [] stepsFinal).getD (stepsFinal.length - 1) ⟨[], []⟩ =
      target.restrict ρ := by
    dsimp only [stepsFinal]
    rw [lkRun_append]; dsimp only [lkRun]
    have hlen : (lkRun [] stF.steps).length = stF.steps.length := by
      rw [lkRun_length, List.length_nil, Nat.zero_add]
    rw [List.getD_eq_getElem?_getD, List.length_append, List.length_singleton,
        Nat.add_sub_cancel, List.getElem?_append_right (by omega), hlen, Nat.sub_self]
    rfl
  refine ⟨{ steps := stepsFinal
            valid := hvalidFinal
            nonempty := hneFinal
            last_eq := hlastFinal
            depth_le := hdepFinal }, ?_⟩
  dsimp only [LKDerivation.symbolSize, stepsFinal]
  rw [lkRun_append]; dsimp only [lkRun]
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hstF := stF.size_le
  have hlen_le : (lkRun [] π.steps).length ≤ (lkRun [] π.steps).foldl (fun acc S => acc + S.size) 0 := by
    rw [foldl_add_lkSize_eq, Nat.zero_add]
    have aux : ∀ l : List (LKSequent n), l.length ≤ (l.map LKSequent.size).sum := by
      intro l
      induction l with
      | nil => simp
      | cons S ss ih => simp only [List.length_cons, List.map_cons, List.sum_cons, LKSequent.size]; omega
    exact aux _
  have hsEnd_sz : sEnd.sequent.size = target.size := by
    dsimp only [sEnd, LKStep.sequent]
    exact LKSequent.size_restrict ρ target
  rw [hsEnd_sz]
  omega

/-- Specialization of `lkDerivation_restrict` to `LKRefutation`: restricting a refutation of `cnf`
by `ρ` produces a refutation of `restrictCNF ρ cnf` at the exact same depth `d`. -/
def lkRefutation_restrict {n : Nat} {cnf : CNF n} {d : Nat} (ρ : LKRestriction n)
    (π : LKRefutation cnf d) :
    { π' : LKRefutation (restrictCNF ρ cnf) d // π'.symbolSize ≤ 7 * π.symbolSize } :=
  lkDerivation_restrict ρ π

/-! ## Section 4: Exact Mutual `p`-Simulation `LK_d ≡_p AC⁰_d`-Frege (`d ≥ 1`) -/

/-- Translate an `LKFormula n` into an XOR-free `AC02Formula n`. -/
def lkToAC02 {n : Nat} : LKFormula n → AC02Formula n
  | .var v => .var v
  | .const b => .const b
  | .neg φ => .neg (lkToAC02 φ)
  | .bigAnd fs => .andList (lkToAC02List fs)
  | .bigOr fs => .orList (lkToAC02List fs)
where
  -- Elementwise translation over a list of `LKFormula n`.
  lkToAC02List {n : Nat} : List (LKFormula n) → List (AC02Formula n)
    | [] => []
    | f :: fs => lkToAC02 f :: lkToAC02List fs

/-- `lkToAC02List` equals `List.map lkToAC02`. -/
theorem lkToAC02List_eq_map {n : Nat} (fs : List (LKFormula n)) :
    lkToAC02.lkToAC02List fs = fs.map lkToAC02 := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [lkToAC02.lkToAC02List, ih]

/-- Translate an `AC02Formula n` into an `LKFormula n` (mapping unreachable `xorList` to `.const false`). -/
def ac02ToLK {n : Nat} : AC02Formula n → LKFormula n
  | .var v => .var v
  | .const b => .const b
  | .neg φ => .neg (ac02ToLK φ)
  | .andList fs => .bigAnd (ac02ToLKList fs)
  | .orList fs => .bigOr (ac02ToLKList fs)
  | .xorList _ => .const false
where
  -- Elementwise translation over a list of `AC02Formula n`.
  ac02ToLKList {n : Nat} : List (AC02Formula n) → List (LKFormula n)
    | [] => []
    | f :: fs => ac02ToLK f :: ac02ToLKList fs

/-- `ac02ToLKList` equals `List.map ac02ToLK`. -/
theorem ac02ToLKList_eq_map {n : Nat} (fs : List (AC02Formula n)) :
    ac02ToLK.ac02ToLKList fs = fs.map ac02ToLK := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [ac02ToLK.ac02ToLKList, ih]

/-- Every `lkToAC02 φ` is XOR-free (`hasNoXor = true`). -/
theorem lkToAC02_hasNoXor {n : Nat} : ∀ φ : LKFormula n, (lkToAC02 φ).hasNoXor = true
  | .var _ | .const _ => rfl
  | .neg φ => lkToAC02_hasNoXor φ
  | .bigAnd fs => aux fs
  | .bigOr fs => aux fs
where
  aux {n : Nat} : ∀ fs : List (LKFormula n),
      AC02Formula.hasNoXor.allNoXor (lkToAC02.lkToAC02List fs) = true
    | [] => rfl
    | f :: fs => by
        dsimp only [lkToAC02.lkToAC02List, AC02Formula.hasNoXor.allNoXor]
        rw [lkToAC02_hasNoXor f, aux fs]; rfl

/-- `lkToAC02` preserves exact formula evaluation. -/
theorem lkToAC02_eval {n : Nat} (a : Assignment n) :
    ∀ φ : LKFormula n, (lkToAC02 φ).eval a = φ.eval a
  | .var _ | .const _ => rfl
  | .neg φ => by simp [lkToAC02, AC02Formula.eval, LKFormula.eval, lkToAC02_eval a φ]
  | .bigAnd fs => auxAnd a fs
  | .bigOr fs => auxOr a fs
where
  auxAnd {n : Nat} (a : Assignment n) : ∀ fs : List (LKFormula n),
      AC02Formula.eval.evalAnd a (lkToAC02.lkToAC02List fs) = LKFormula.eval.evalAnd a fs
    | [] => rfl
    | f :: fs => by
        dsimp only [lkToAC02.lkToAC02List, AC02Formula.eval.evalAnd, LKFormula.eval.evalAnd]
        rw [lkToAC02_eval a f, auxAnd a fs]
  auxOr {n : Nat} (a : Assignment n) : ∀ fs : List (LKFormula n),
      AC02Formula.eval.evalOr a (lkToAC02.lkToAC02List fs) = LKFormula.eval.evalOr a fs
    | [] => rfl
    | f :: fs => by
        dsimp only [lkToAC02.lkToAC02List, AC02Formula.eval.evalOr, LKFormula.eval.evalOr]
        rw [lkToAC02_eval a f, auxOr a fs]

/-- `lkToAC02` preserves exact formula depth. -/
theorem lkToAC02_depth {n : Nat} : ∀ φ : LKFormula n, (lkToAC02 φ).depth = φ.depth
  | .var _ | .const _ => rfl
  | .neg φ => lkToAC02_depth φ
  | .bigAnd fs => congrArg (1 + ·) (aux fs)
  | .bigOr fs => congrArg (1 + ·) (aux fs)
where
  aux {n : Nat} : ∀ fs : List (LKFormula n),
      AC02Formula.depth.maxDepth (lkToAC02.lkToAC02List fs) = LKFormula.depth.maxDepth fs
    | [] => rfl
    | f :: fs => by
        dsimp only [lkToAC02.lkToAC02List, AC02Formula.depth.maxDepth, LKFormula.depth.maxDepth]
        rw [lkToAC02_depth f, aux fs]

/-- `lkToAC02` preserves exact AST symbol size. -/
theorem lkToAC02_size {n : Nat} : ∀ φ : LKFormula n, (lkToAC02 φ).size = φ.size
  | .var _ | .const _ => rfl
  | .neg φ => congrArg (1 + ·) (lkToAC02_size φ)
  | .bigAnd fs => congrArg (1 + ·) (aux fs)
  | .bigOr fs => congrArg (1 + ·) (aux fs)
where
  aux {n : Nat} : ∀ fs : List (LKFormula n),
      AC02Formula.size.sumSize (lkToAC02.lkToAC02List fs) = LKFormula.size.sumSize fs
    | [] => rfl
    | f :: fs => by
        dsimp only [lkToAC02.lkToAC02List, AC02Formula.size.sumSize, LKFormula.size.sumSize]
        rw [lkToAC02_size f, aux fs]

/-- Round-trip `ac02ToLK (lkToAC02 φ) = φ`. -/
theorem ac02ToLK_lkToAC02 {n : Nat} : ∀ φ : LKFormula n, ac02ToLK (lkToAC02 φ) = φ
  | .var _ | .const _ => rfl
  | .neg φ => congrArg LKFormula.neg (ac02ToLK_lkToAC02 φ)
  | .bigAnd fs => congrArg LKFormula.bigAnd (aux fs)
  | .bigOr fs => congrArg LKFormula.bigOr (aux fs)
where
  aux {n : Nat} : ∀ fs : List (LKFormula n),
      ac02ToLK.ac02ToLKList (lkToAC02.lkToAC02List fs) = fs
    | [] => rfl
    | f :: fs => by
        dsimp only [lkToAC02.lkToAC02List, ac02ToLK.ac02ToLKList]
        rw [ac02ToLK_lkToAC02 f, aux fs]

/-- Round-trip `lkToAC02 (ac02ToLK φ) = φ` on every XOR-free `AC02Formula n`. -/
theorem lkToAC02_ac02ToLK {n : Nat} :
    ∀ φ : AC02Formula n, φ.hasNoXor = true → lkToAC02 (ac02ToLK φ) = φ
  | .var _, _ | .const _, _ => rfl
  | .neg φ, h => congrArg AC02Formula.neg (lkToAC02_ac02ToLK φ h)
  | .andList fs, h => congrArg AC02Formula.andList (aux fs h)
  | .orList fs, h => congrArg AC02Formula.orList (aux fs h)
  | .xorList _, h => by cases h
where
  aux {n : Nat} : ∀ fs : List (AC02Formula n),
      AC02Formula.hasNoXor.allNoXor fs = true →
      lkToAC02.lkToAC02List (ac02ToLK.ac02ToLKList fs) = fs
    | [], _ => rfl
    | f :: fs, h => by
        dsimp only [AC02Formula.hasNoXor.allNoXor] at h
        rw [Bool.and_eq_true] at h
        dsimp only [ac02ToLK.ac02ToLKList, lkToAC02.lkToAC02List]
        rw [lkToAC02_ac02ToLK f h.1, aux fs h.2]

/-- `ac02ToLK` preserves exact depth on every XOR-free `AC02Formula n`. -/
theorem ac02ToLK_depth {n : Nat} (φ : AC02Formula n) (h : φ.hasNoXor = true) :
    (ac02ToLK φ).depth = φ.depth := by
  rw [← lkToAC02_depth (ac02ToLK φ), lkToAC02_ac02ToLK φ h]

/-- `ac02ToLK` preserves exact AST size on every XOR-free `AC02Formula n`. -/
theorem ac02ToLK_size {n : Nat} (φ : AC02Formula n) (h : φ.hasNoXor = true) :
    (ac02ToLK φ).size = φ.size := by
  rw [← lkToAC02_size (ac02ToLK φ), lkToAC02_ac02ToLK φ h]

/-- `ac02ToLK` preserves exact Boolean evaluation on every XOR-free `AC02Formula n`. -/
theorem ac02ToLK_eval {n : Nat} (a : Assignment n) (φ : AC02Formula n) (h : φ.hasNoXor = true) :
    (ac02ToLK φ).eval a = φ.eval a := by
  rw [← lkToAC02_eval a (ac02ToLK φ), lkToAC02_ac02ToLK φ h]

/-- Translate an `LKSequent n` into an `AC0Sequent n`. -/
def lkSeqToAC0 {n : Nat} (S : LKSequent n) : AC0Sequent n :=
  ⟨S.lhs.map lkToAC02, S.rhs.map lkToAC02⟩

/-- Translate an `AC0Sequent n` into an `LKSequent n`. -/
def ac0SeqToLK {n : Nat} (S : AC0Sequent n) : LKSequent n :=
  ⟨S.lhs.map ac02ToLK, S.rhs.map ac02ToLK⟩

/-- Every `lkSeqToAC0 S` is XOR-free. -/
theorem lkSeqToAC0_hasNoXor {n : Nat} (S : LKSequent n) : (lkSeqToAC0 S).hasNoXor = true := by
  dsimp only [lkSeqToAC0, AC0Sequent.hasNoXor]
  rw [Bool.and_eq_true]
  exact ⟨List.all_eq_true.mpr fun f hf => by obtain ⟨u, _, rfl⟩ := List.mem_map.mp hf; exact lkToAC02_hasNoXor u,
         List.all_eq_true.mpr fun f hf => by obtain ⟨u, _, rfl⟩ := List.mem_map.mp hf; exact lkToAC02_hasNoXor u⟩

/-- `lkSeqToAC0` preserves exact depth. -/
theorem lkSeqToAC0_depth {n : Nat} (S : LKSequent n) : (lkSeqToAC0 S).depth = S.depth := by
  have h : ∀ xs : List (LKFormula n),
      AC02Formula.depth.maxDepth (xs.map lkToAC02) = LKFormula.depth.maxDepth xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [AC02Formula.depth.maxDepth, LKFormula.depth.maxDepth, lkToAC02_depth, ih]
  dsimp only [lkSeqToAC0, AC0Sequent.depth, LKSequent.depth]
  rw [h S.lhs, h S.rhs]

/-- `lkSeqToAC0` preserves exact symbol size. -/
theorem lkSeqToAC0_size {n : Nat} (S : LKSequent n) : (lkSeqToAC0 S).size = S.size := by
  have h : ∀ xs : List (LKFormula n),
      AC02Formula.size.sumSize (xs.map lkToAC02) = LKFormula.size.sumSize xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [AC02Formula.size.sumSize, LKFormula.size.sumSize, lkToAC02_size, ih]
  dsimp only [lkSeqToAC0, AC0Sequent.size, LKSequent.size]
  rw [h S.lhs, h S.rhs]

/-- `ac0SeqToLK` preserves exact depth on XOR-free `AC0Sequent n`. -/
theorem ac0SeqToLK_depth {n : Nat} (S : AC0Sequent n) (h : S.hasNoXor = true) :
    (ac0SeqToLK S).depth = S.depth := by
  dsimp only [AC0Sequent.hasNoXor] at h
  rw [Bool.and_eq_true] at h
  have aux : ∀ xs : List (AC02Formula n), xs.all AC02Formula.hasNoXor = true →
      LKFormula.depth.maxDepth (xs.map ac02ToLK) = AC02Formula.depth.maxDepth xs := by
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
        simp only [List.all_cons, Bool.and_eq_true] at hxs
        simp [LKFormula.depth.maxDepth, AC02Formula.depth.maxDepth, ac02ToLK_depth x hxs.1, ih hxs.2]
  dsimp only [ac0SeqToLK, LKSequent.depth, AC0Sequent.depth]
  rw [aux S.lhs h.1, aux S.rhs h.2]

/-- `ac0SeqToLK` preserves exact symbol size on XOR-free `AC0Sequent n`. -/
theorem ac0SeqToLK_size {n : Nat} (S : AC0Sequent n) (h : S.hasNoXor = true) :
    (ac0SeqToLK S).size = S.size := by
  dsimp only [AC0Sequent.hasNoXor] at h
  rw [Bool.and_eq_true] at h
  have aux : ∀ xs : List (AC02Formula n), xs.all AC02Formula.hasNoXor = true →
      LKFormula.size.sumSize (xs.map ac02ToLK) = AC02Formula.size.sumSize xs := by
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
        simp only [List.all_cons, Bool.and_eq_true] at hxs
        simp [LKFormula.size.sumSize, AC02Formula.size.sumSize, ac02ToLK_size x hxs.1, ih hxs.2]
  dsimp only [ac0SeqToLK, LKSequent.size, AC0Sequent.size]
  rw [aux S.lhs h.1, aux S.rhs h.2]

/-! ### Part 4A: `LK_d → AC⁰_d`-Frege (`d ≥ 1`, Exact Same Depth) -/

private structure LKToAC0State {n : Nat} (cnf : CNF n) (d : Nat) (prev : List (LKSequent n)) where
  steps : List (AC0FregeStep n)
  valid : ac0FregeStepsValid cnf [] steps = true
  depth_le : ∀ S ∈ ac0FregeRun [] steps, S.depth ≤ d
  no_xor : ∀ S ∈ ac0FregeRun [] steps, S.hasNoXor = true
  idxMap : List Nat
  idxMap_len : idxMap.length = prev.length
  idxMap_spec : ∀ i, i < prev.length →
    GetElem?.getElem? (ac0FregeRun [] steps) (idxMap.getD i 0) =
      some (lkSeqToAC0 ((prev[i]?).getD ⟨[], []⟩))
  size_le : (ac0FregeRun [] steps).foldl (fun acc S => acc + S.size) 0 ≤
    (24 * (cnfSize cnf + n + 2) ^ 2) * (prev.foldl (fun acc S => acc + S.size) 0)

private theorem ac0FregeRun_eq_append_map {n : Nat} (prev : List (AC0Sequent n))
    (ss : List (AC0FregeStep n)) :
    ac0FregeRun prev ss = prev ++ ss.map AC0FregeStep.sequent := by
  induction ss generalizing prev with
  | nil => simp [ac0FregeRun]
  | cons s ss ih =>
      simp only [ac0FregeRun, ih, List.map_cons, List.append_assoc, List.singleton_append]

private theorem ac0_all_hasNoXor_map {n : Nat} (fs : List (LKFormula n)) :
    (fs.map lkToAC02).all AC02Formula.hasNoXor = true :=
  List.all_eq_true.mpr fun f hf => by
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hf; exact lkToAC02_hasNoXor u

private theorem lkToAC02_getD {n : Nat} (fs : List (LKFormula n)) (k : Nat) (hk : k < fs.length) :
    (fs.map lkToAC02).getD k (.const false) = lkToAC02 (fs.getD k (.const false)) := by
  have hk' : k < (fs.map lkToAC02).length := by simp [hk]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some,
      List.getElem_map]

private def buildClauseBranchesRaw {n : Nat} (c : Clause n) (curLen : Nat) :
    List (Lit n) → List (AC0FregeStep n) × List Nat
  | [] => ([], [])
  | l :: ls =>
      let Γ := (clauseNegVars c).map lkToAC02
      let Δ := (clausePosVars c).map lkToAC02
      let pref : List (AC0FregeStep n) :=
        if l.sign then
          [.ax (.var l.var), .struct curLen (litToAC02 l :: Γ) Δ]
        else
          [.ax (.var l.var), .negL curLen (.var l.var) [.var l.var] [],
           .struct (curLen + 1) (litToAC02 l :: Γ) Δ]
      let idxL := curLen + pref.length - 1
      let sub := buildClauseBranchesRaw c (curLen + pref.length) ls
      (pref ++ sub.1, idxL :: sub.2)

private theorem buildClauseBranchesRaw_spec {n : Nat} (cnf : CNF n) (c : Clause n) :
    ∀ (ls : List (Lit n)) (baseSteps : List (AC0FregeStep n)),
      ac0FregeStepsValid cnf [] baseSteps = true →
      (∀ l ∈ ls, l ∈ c) →
      let r := buildClauseBranchesRaw c baseSteps.length ls
      ac0FregeStepsValid cnf [] (baseSteps ++ r.1) = true ∧
      r.2.length = ls.length ∧
      (∀ S ∈ r.1.map AC0FregeStep.sequent,
        S.depth = 0 ∧ S.hasNoXor = true ∧ S.size ≤ 2 * n + 4) ∧
      r.1.length ≤ 3 * ls.length ∧
      (∀ p ∈ r.2.zip (ls.map litToAC02),
        GetElem?.getElem? (ac0FregeRun [] (baseSteps ++ r.1)) p.1 =
          some ⟨p.2 :: (clauseNegVars c).map lkToAC02, (clausePosVars c).map lkToAC02⟩)
  | [], baseSteps, hvalid, _ => by
      dsimp only [buildClauseBranchesRaw]
      exact ⟨by simpa using hvalid, rfl, (fun _ h => nomatch h), Nat.zero_le 0,
             (fun _ h => nomatch h)⟩
  | l :: ls, baseSteps, hvalid, hmem => by
      have hl_c : l ∈ c := hmem l List.mem_cons_self
      let Γ := (clauseNegVars c).map lkToAC02
      let Δ := (clausePosVars c).map lkToAC02
      have hΓ_nx : Γ.all AC02Formula.hasNoXor = true := ac0_all_hasNoXor_map _
      have hΔ_nx : Δ.all AC02Formula.hasNoXor = true := ac0_all_hasNoXor_map _
      have hΓΔ_dep : max (AC02Formula.depth.maxDepth Γ) (AC02Formula.depth.maxDepth Δ) = 0 := by
        have := lkSeqToAC0_depth (clauseToLKSequent c)
        rw [clauseToLKSequent_depth] at this
        exact this
      have hΓ_dep : AC02Formula.depth.maxDepth Γ = 0 := Nat.eq_zero_of_le_zero (by omega)
      have hΔ_dep : AC02Formula.depth.maxDepth Δ = 0 := Nat.eq_zero_of_le_zero (by omega)
      have hsz_seq : AC02Formula.size.sumSize Γ + AC02Formula.size.sumSize Δ + 1 ≤ 2 * n + 1 := by
        have h1 := lkSeqToAC0_size (clauseToLKSequent c)
        have h2 := clauseToLKSequent_size_le c
        have h3 : (lkSeqToAC0 (clauseToLKSequent c)).size ≤ 2 * n + 1 := by omega
        exact h3
      let curLen := baseSteps.length
      have hlenRun : (ac0FregeRun [] baseSteps).length = curLen := by
        rw [ac0FregeRun_length, List.length_nil, Nat.zero_add]
      let pref : List (AC0FregeStep n) :=
        if l.sign then
          [.ax (.var l.var), .struct curLen (litToAC02 l :: Γ) Δ]
        else
          [.ax (.var l.var), .negL curLen (.var l.var) [.var l.var] [],
           .struct (curLen + 1) (litToAC02 l :: Γ) Δ]
      let idxL := curLen + pref.length - 1
      have hpref_valid : ac0FregeStepsValid cnf [] (baseSteps ++ pref) = true := by
        rw [ac0FregeStepsValid_append, hvalid, Bool.true_and]
        cases hls : l.sign with
        | true =>
            have hlit : litToAC02 l = .var l.var := by dsimp only [litToAC02]; rw [hls]; rfl
            have hpos : .var l.var ∈ Δ := List.mem_map.mpr
              ⟨.var l.var, mem_clausePosVars_iff.mpr ⟨l.var, rfl, by
                have : l = ⟨l.var, true⟩ := by cases l; simp_all
                rwa [← this]⟩, rfl⟩
            have hpeq : pref = [.ax (.var l.var), .struct curLen (litToAC02 l :: Γ) Δ] := by
              dsimp only [pref]; rw [hls]; rfl
            rw [hpeq]
            dsimp only [ac0FregeStepsValid]
            rw [Bool.and_eq_true, Bool.and_eq_true]
            refine ⟨rfl, ?_, rfl⟩
            dsimp only [AC0FregeStep.isValid]
            rw [List.getElem?_append_right (by omega), hlenRun, Nat.sub_self]
            simp only [List.getElem?_cons_zero, AC0FregeStep.sequent, Bool.and_eq_true,
              List.all_cons, hlit]
            refine ⟨⟨⟨(listSubsetBool_ac0_eq_true_iff _ _).mpr fun x hx => by
                        rcases List.mem_singleton.mp hx with rfl; exact List.mem_cons_self,
                      (listSubsetBool_ac0_eq_true_iff _ _).mpr fun x hx => by
                        rcases List.mem_singleton.mp hx with rfl; exact hpos⟩,
                     ⟨rfl, hΓ_nx⟩⟩, hΔ_nx⟩
        | false =>
            have hlit : litToAC02 l = .neg (.var l.var) := by dsimp only [litToAC02]; rw [hls]; rfl
            have hneg : .var l.var ∈ Γ := List.mem_map.mpr
              ⟨.var l.var, mem_clauseNegVars_iff.mpr ⟨l.var, rfl, by
                have : l = ⟨l.var, false⟩ := by cases l; simp_all
                rwa [← this]⟩, rfl⟩
            have hpeq : pref = [.ax (.var l.var), .negL curLen (.var l.var) [.var l.var] [],
                .struct (curLen + 1) (litToAC02 l :: Γ) Δ] := by
              dsimp only [pref]; rw [hls]; rfl
            rw [hpeq]
            dsimp only [ac0FregeStepsValid]
            rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
            refine ⟨rfl, ?_, ?_, rfl⟩
            · dsimp only [AC0FregeStep.isValid]
              rw [List.getElem?_append_right (by omega), hlenRun, Nat.sub_self]
              exact decide_eq_true rfl
            · dsimp only [AC0FregeStep.isValid]
              have hlen2 : (ac0FregeRun [] baseSteps ++ [(AC0FregeStep.ax (.var l.var)).sequent]).length =
                  curLen + 1 := by simp [hlenRun]
              rw [List.getElem?_append_right (by omega), hlen2, Nat.sub_self]
              simp only [List.getElem?_cons_zero, AC0FregeStep.sequent, Bool.and_eq_true,
                List.all_cons, hlit]
              refine ⟨⟨⟨(listSubsetBool_ac0_eq_true_iff _ _).mpr fun x hx => by
                          rcases List.mem_cons.mp hx with rfl | hx'
                          · exact List.mem_cons_self
                          · rcases List.mem_singleton.mp hx' with rfl; exact List.mem_cons_of_mem _ hneg,
                        (listSubsetBool_ac0_eq_true_iff _ _).mpr fun _ h => by cases h⟩,
                       ⟨rfl, hΓ_nx⟩⟩, hΔ_nx⟩
      have hpref_props : ∀ S ∈ pref.map AC0FregeStep.sequent,
          S.depth = 0 ∧ S.hasNoXor = true ∧ S.size ≤ 2 * n + 4 := by
        intro S hS
        cases hls : l.sign with
        | true =>
            have hpeq : pref = [.ax (.var l.var), .struct curLen (litToAC02 l :: Γ) Δ] := by
              dsimp only [pref]; rw [hls]; rfl
            rw [hpeq] at hS
            simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hS
            have hlit : litToAC02 l = .var l.var := by dsimp only [litToAC02]; rw [hls]; rfl
            rcases hS with rfl | rfl
            · exact ⟨rfl, rfl, by dsimp only [AC0FregeStep.sequent, AC0Sequent.size,
                AC02Formula.size.sumSize, AC02Formula.size]; omega⟩
            · refine ⟨?_, ?_, ?_⟩
              · dsimp only [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth]
                rw [hlit, hΓ_dep, hΔ_dep]; rfl
              · dsimp only [AC0FregeStep.sequent, AC0Sequent.hasNoXor]
                rw [hlit, List.all_cons, hΓ_nx, hΔ_nx]; rfl
              · dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]
                rw [hlit]; dsimp only [AC02Formula.size]; omega
        | false =>
            have hpeq : pref = [.ax (.var l.var), .negL curLen (.var l.var) [.var l.var] [],
                .struct (curLen + 1) (litToAC02 l :: Γ) Δ] := by
              dsimp only [pref]; rw [hls]; rfl
            rw [hpeq] at hS
            simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hS
            have hlit : litToAC02 l = .neg (.var l.var) := by dsimp only [litToAC02]; rw [hls]; rfl
            rcases hS with rfl | rfl | rfl
            · exact ⟨rfl, rfl, by dsimp only [AC0FregeStep.sequent, AC0Sequent.size,
                AC02Formula.size.sumSize, AC02Formula.size]; omega⟩
            · exact ⟨rfl, rfl, by dsimp only [AC0FregeStep.sequent, AC0Sequent.size,
                AC02Formula.size.sumSize, AC02Formula.size]; omega⟩
            · refine ⟨?_, ?_, ?_⟩
              · dsimp only [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth]
                rw [hlit, hΓ_dep, hΔ_dep]; rfl
              · dsimp only [AC0FregeStep.sequent, AC0Sequent.hasNoXor]
                rw [hlit, List.all_cons, hΓ_nx, hΔ_nx]; rfl
              · dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]
                rw [hlit]; dsimp only [AC02Formula.size]; omega
      have hpref_len : pref.length ≤ 3 := by
        dsimp only [pref]; cases l.sign <;> simp
      have hidx_get : GetElem?.getElem? (ac0FregeRun [] (baseSteps ++ pref)) idxL =
          some ⟨litToAC02 l :: Γ, Δ⟩ := by
        rw [ac0FregeRun_eq_append_map, List.nil_append, List.map_append]
        dsimp only [idxL, pref]
        cases hls : l.sign with
        | true =>
            simp only [↓reduceIte, List.length_cons, List.length_nil]
            have hge : baseSteps.length ≤ curLen + 2 - 1 := by dsimp only [curLen]; omega
            rw [List.getElem?_append_right (by simpa using hge)]
            have hsub : curLen + 2 - 1 - (baseSteps.map AC0FregeStep.sequent).length = 1 := by
              rw [List.length_map]; dsimp only [curLen]; omega
            rw [hsub]; rfl
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil]
            have hge : baseSteps.length ≤ curLen + 3 - 1 := by dsimp only [curLen]; omega
            rw [List.getElem?_append_right (by simpa using hge)]
            have hsub : curLen + 3 - 1 - (baseSteps.map AC0FregeStep.sequent).length = 2 := by
              rw [List.length_map]; dsimp only [curLen]; omega
            rw [hsub]; rfl
      have ih := buildClauseBranchesRaw_spec cnf c ls (baseSteps ++ pref) hpref_valid
        (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
      rw [List.length_append] at ih
      have hraw : buildClauseBranchesRaw c baseSteps.length (l :: ls) =
          (pref ++ (buildClauseBranchesRaw c (baseSteps.length + pref.length) ls).1,
           idxL :: (buildClauseBranchesRaw c (baseSteps.length + pref.length) ls).2) := rfl
      change ac0FregeStepsValid cnf [] (baseSteps ++ (buildClauseBranchesRaw c baseSteps.length (l :: ls)).1) = true ∧ _
      rw [hraw]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [← List.append_assoc]; exact ih.1
      · simp [ih.2.1]
      · intro S hS
        rw [List.map_append] at hS
        rcases List.mem_append.mp hS with h1 | h2
        · exact hpref_props S h1
        · exact ih.2.2.1 S h2
      · rw [List.length_append, List.length_cons]
        have h1 := ih.2.2.2.1
        omega
      · intro p hp
        rw [List.map_cons, List.zip_cons_cons] at hp
        rcases List.mem_cons.mp hp with rfl | hrest
        · rw [← List.append_assoc, ac0FregeRun_append]
          have hlt : idxL < (ac0FregeRun [] (baseSteps ++ pref)).length := by
            by_contra hge
            rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hidx_get; cases hidx_get
          rw [ac0FregeRun_eq_append_map, List.getElem?_append_left hlt, hidx_get]
        · rw [← List.append_assoc]
          exact ih.2.2.2.2 p hrest

private def buildClauseBranches {n : Nat} (cnf : CNF n) (c : Clause n)
    (baseSteps : List (AC0FregeStep n))
    (hvalid : ac0FregeStepsValid cnf [] baseSteps = true)
    (ls : List (Lit n)) (hmem : ∀ l ∈ ls, l ∈ c) :
    { r : List (AC0FregeStep n) × List Nat //
      ac0FregeStepsValid cnf [] (baseSteps ++ r.1) = true ∧
      r.2.length = ls.length ∧
      (∀ S ∈ r.1.map AC0FregeStep.sequent, S.depth = 0 ∧ S.hasNoXor = true ∧ S.size ≤ 2 * n + 4) ∧
      r.1.length ≤ 3 * ls.length ∧
      (∀ p ∈ r.2.zip (ls.map litToAC02),
        GetElem?.getElem? (ac0FregeRun [] (baseSteps ++ r.1)) p.1 =
          some ⟨p.2 :: (clauseNegVars c).map lkToAC02, (clausePosVars c).map lkToAC02⟩) } :=
  ⟨buildClauseBranchesRaw c baseSteps.length ls,
   buildClauseBranchesRaw_spec cnf c ls baseSteps hvalid hmem⟩

private def lkToAC0_emit_step {n : Nat} {cnf : CNF n} {d : Nat} (hd : 1 ≤ d)
    {prev : List (LKSequent n)} (st : LKToAC0State cnf d prev)
    (s : LKStep n) (hv : s.isValid cnf prev = true) (hdep : s.sequent.depth ≤ d) :
    LKToAC0State cnf d (prev ++ [s.sequent]) := by
  have lookup : ∀ {i : Nat} {T : LKSequent n}, prev[i]? = some T →
      GetElem?.getElem? (ac0FregeRun [] st.steps) (st.idxMap.getD i 0) = some (lkSeqToAC0 T) := fun {i T} hi => by
    have hlt : i < prev.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hi; cases hi
    have hsp := st.idxMap_spec i hlt
    rw [hi, Option.getD_some] at hsp
    exact hsp
  have mkSingle : ∀ (s' : AC0FregeStep n), s'.sequent = lkSeqToAC0 s.sequent →
      s'.isValid cnf (ac0FregeRun [] st.steps) = true →
      LKToAC0State cnf d (prev ++ [s.sequent]) := fun s' hseq hv' =>
    { steps := st.steps ++ [s']
      valid := by
        rw [ac0FregeStepsValid_append, st.valid, Bool.true_and]
        dsimp only [ac0FregeStepsValid]; rw [hv']; rfl
      depth_le := fun S hS => by
        rw [ac0FregeRun_append] at hS; dsimp only [ac0FregeRun] at hS
        rcases List.mem_append.mp hS with hp | hs
        · exact st.depth_le S hp
        · rcases List.mem_singleton.mp hs with rfl
          rw [hseq, lkSeqToAC0_depth]; exact hdep
      no_xor := fun S hS => by
        rw [ac0FregeRun_append] at hS; dsimp only [ac0FregeRun] at hS
        rcases List.mem_append.mp hS with hp | hs
        · exact st.no_xor S hp
        · rcases List.mem_singleton.mp hs with rfl
          rw [hseq]; exact lkSeqToAC0_hasNoXor _
      idxMap := st.idxMap ++ [st.steps.length]
      idxMap_len := by simp [st.idxMap_len]
      idxMap_spec := by
        rw [ac0FregeRun_append]; dsimp only [ac0FregeRun]
        refine idxMap_spec_push ⟨[], []⟩ lkSeqToAC0 st.idxMap_len st.idxMap_spec ?_
        have hlen : (ac0FregeRun [] st.steps).length = st.steps.length := by
          rw [ac0FregeRun_length, List.length_nil, Nat.zero_add]
        rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]; simp [hseq]
      size_le := by
        rw [ac0FregeRun_append]; dsimp only [ac0FregeRun]
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil,
            List.foldl_append, List.foldl_cons, List.foldl_nil, hseq, lkSeqToAC0_size]
        have hst := st.size_le
        have hmul : s.sequent.size ≤ (24 * (cnfSize cnf + n + 2) ^ 2) * s.sequent.size :=
          Nat.le_mul_of_pos_left _ (by have := Nat.one_le_pow 2 (cnfSize cnf + n + 2) (by omega); omega)
        rw [Nat.mul_add]
        omega }
  cases s with
  | ax φ =>
      exact mkSingle (.ax (lkToAC02 φ)) rfl (lkToAC02_hasNoXor φ)
  | constFalseL =>
      exact mkSingle .constFalseL rfl rfl
  | constTrueR =>
      exact mkSingle .constTrueR rfl rfl
  | hyp c =>
      dsimp only [LKStep.isValid] at hv
      have hc_mem : c ∈ cnf := of_decide_eq_true hv
      have hc_len_le : c.length ≤ cnfSize cnf := clause_len_le_cnfSize_loc hc_mem
      let Γ := (clauseNegVars c).map lkToAC02
      let Δ := (clausePosVars c).map lkToAC02
      have hΓ_nx : Γ.all AC02Formula.hasNoXor = true := ac0_all_hasNoXor_map _
      have hΔ_nx : Δ.all AC02Formula.hasNoXor = true := ac0_all_hasNoXor_map _
      -- Step A: build branch derivations for every literal in `c`.
      let br := buildClauseBranches cnf c st.steps st.valid c (fun _ h => h)
      let s1 := st.steps ++ br.1.1
      let idxOrL := s1.length
      let stepOrL : AC0FregeStep n := .orL br.1.2 (c.map litToAC02) Γ Δ
      let idxHyp := s1.length + 1
      let stepHyp : AC0FregeStep n := .hyp c
      let idxWk := s1.length + 2
      let stepWk : AC0FregeStep n := .struct idxHyp Γ (clauseToAC02 c :: Δ)
      let idxCut := s1.length + 3
      let stepCut : AC0FregeStep n := .cut idxWk idxOrL (clauseToAC02 c) Γ Δ
      let tail : List (AC0FregeStep n) := [stepOrL, stepHyp, stepWk, stepCut]
      let allSteps := s1 ++ tail
      have hlen1 : (ac0FregeRun [] s1).length = s1.length := by
        rw [ac0FregeRun_length, List.length_nil, Nat.zero_add]
      have hcl_dep : (clauseToAC02 c).depth = 1 := by
        dsimp only [clauseToAC02, AC02Formula.depth]
        have hm : ∀ ls : List (Lit n),
            AC02Formula.depth.maxDepth (ls.map litToAC02) = 0 := by
          intro ls
          induction ls with
          | nil => rfl
          | cons l rest ih =>
              simp only [List.map_cons, AC02Formula.depth.maxDepth, ih]
              dsimp only [litToAC02]; cases l.sign <;> rfl
        rw [hm c]
      have hcl_nx : (clauseToAC02 c).hasNoXor = true := by
        have hv_h : (AC0FregeStep.hyp c).isValid cnf [] = true := decide_eq_true hc_mem
        have h := AC0FregeStep.hasNoXor_of_valid hv_h (fun _ h => by cases h)
        simpa [AC0FregeStep.sequent, AC0Sequent.hasNoXor] using h
      have hcl_sz : (clauseToAC02 c).size ≤ 2 * c.length + 1 := by
        dsimp only [clauseToAC02, AC02Formula.size]
        have hs : ∀ ls : List (Lit n),
            AC02Formula.size.sumSize (ls.map litToAC02) ≤ 2 * ls.length := by
          intro ls
          induction ls with
          | nil => simp [AC02Formula.size.sumSize]
          | cons l rest ih =>
              simp only [List.map_cons, AC02Formula.size.sumSize, List.length_cons]
              have hl : (litToAC02 l).size ≤ 2 := by
                dsimp only [litToAC02]; cases l.sign <;> simp [AC02Formula.size]
              omega
        have := hs c; omega
      have hΓΔ_dep : max (AC02Formula.depth.maxDepth Γ) (AC02Formula.depth.maxDepth Δ) = 0 := by
        have := lkSeqToAC0_depth (clauseToLKSequent c)
        rw [clauseToLKSequent_depth] at this
        exact this
      have hΓΔ_sz : AC02Formula.size.sumSize Γ + AC02Formula.size.sumSize Δ + 1 ≤ 2 * n + 1 := by
        have h1 := lkSeqToAC0_size (clauseToLKSequent c)
        have h2 := clauseToLKSequent_size_le c
        have h3 : (lkSeqToAC0 (clauseToLKSequent c)).size ≤ 2 * n + 1 := by omega
        exact h3
      have hv_all : ac0FregeStepsValid cnf [] allSteps = true := by
        dsimp only [allSteps, tail]
        rw [ac0FregeStepsValid_append, br.2.1, Bool.true_and]
        dsimp only [ac0FregeStepsValid]
        rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
        refine ⟨?_, ?_, ?_, ?_, rfl⟩
        · dsimp only [stepOrL, AC0FregeStep.isValid]
          simp only [Bool.and_eq_true]
          exact ⟨⟨⟨decide_eq_true (by simp [br.2.2.1]), hΓ_nx⟩, hΔ_nx⟩,
                 List.all_eq_true.mpr fun p hp => decide_eq_true (br.2.2.2.2.2 p hp)⟩
        · exact decide_eq_true hc_mem
        · dsimp only [stepWk, AC0FregeStep.isValid]
          have hlen2 : (ac0FregeRun [] s1 ++ [stepOrL.sequent]).length = s1.length + 1 := by
            simp [hlen1]
          rw [List.getElem?_append_right (by omega), hlen2, Nat.sub_self]
          dsimp only [List.getElem?_cons_zero, stepHyp, AC0FregeStep.sequent]
          simp only [Bool.and_eq_true, List.all_cons]
          exact ⟨⟨⟨(listSubsetBool_ac0_eq_true_iff _ _).mpr (fun _ h => by cases h),
                   (listSubsetBool_ac0_eq_true_iff _ _).mpr (fun x hx => by
                     rcases List.mem_singleton.mp hx with rfl; exact List.mem_cons_self)⟩,
                  hΓ_nx⟩, ⟨hcl_nx, hΔ_nx⟩⟩
        · dsimp only [stepCut, AC0FregeStep.isValid]
          rw [Bool.and_eq_true]
          have hlen1' : (ac0FregeRun [] s1).length = s1.length := hlen1
          constructor
          · apply decide_eq_true
            have hlen3 : ((ac0FregeRun [] s1 ++ [stepOrL.sequent]) ++ [stepHyp.sequent]).length =
                s1.length + 2 := by simp [hlen1']
            rw [List.getElem?_append_right (by omega), hlen3, Nat.sub_self]
            rfl
          · apply decide_eq_true
            have hlt0 : idxOrL < (ac0FregeRun [] s1 ++ [stepOrL.sequent]).length := by
              simp [idxOrL, hlen1']
            rw [List.append_assoc, List.append_assoc,
                List.getElem?_append_right (by simp [idxOrL, hlen1']), hlen1', Nat.sub_self]
            rfl
      have htail_props : ∀ S ∈ tail.map AC0FregeStep.sequent,
          S.depth ≤ d ∧ S.hasNoXor = true ∧ S.size ≤ 2 * c.length + 2 * n + 3 := by
        intro S hS; dsimp only [tail] at hS
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hS
        rcases hS with rfl | rfl | rfl | rfl
        · refine ⟨?_, ?_, ?_⟩
          · dsimp only [stepOrL, AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth]
            change max (max (clauseToAC02 c).depth (AC02Formula.depth.maxDepth Γ))
                (AC02Formula.depth.maxDepth Δ) ≤ d; rw [hcl_dep]; omega
          · dsimp only [stepOrL, AC0FregeStep.sequent, AC0Sequent.hasNoXor]
            simp only [List.all_cons, Bool.and_eq_true]; exact ⟨⟨hcl_nx, hΓ_nx⟩, hΔ_nx⟩
          · dsimp only [stepOrL, AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]
            change (clauseToAC02 c).size + AC02Formula.size.sumSize Γ +
                AC02Formula.size.sumSize Δ + 1 ≤ _; omega
        · refine ⟨by dsimp only [stepHyp, AC0FregeStep.sequent, AC0Sequent.depth,
                      AC02Formula.depth.maxDepth]; rw [hcl_dep]; omega,
                  by dsimp only [stepHyp, AC0FregeStep.sequent, AC0Sequent.hasNoXor]; simp [hcl_nx],
                  by dsimp only [stepHyp, AC0FregeStep.sequent, AC0Sequent.size,
                      AC02Formula.size.sumSize]; omega⟩
        · refine ⟨by dsimp only [stepWk, AC0FregeStep.sequent, AC0Sequent.depth,
                      AC02Formula.depth.maxDepth]; rw [hcl_dep]; omega,
                  by dsimp only [stepWk, AC0FregeStep.sequent, AC0Sequent.hasNoXor]
                     simp [hcl_nx, hΓ_nx, hΔ_nx],
                  by dsimp only [stepWk, AC0FregeStep.sequent, AC0Sequent.size,
                      AC02Formula.size.sumSize]; omega⟩
        · refine ⟨by dsimp only [stepCut, AC0FregeStep.sequent, AC0Sequent.depth]; omega,
                  by dsimp only [stepCut, AC0FregeStep.sequent, AC0Sequent.hasNoXor]
                     simp [hΓ_nx, hΔ_nx],
                  by dsimp only [stepCut, AC0FregeStep.sequent, AC0Sequent.size]; omega⟩
      refine
        { steps := allSteps
          valid := hv_all
          depth_le := fun S hS => by
            dsimp only [allSteps, s1] at hS
            rw [ac0FregeRun_append, ac0FregeRun_append] at hS
            rw [ac0FregeRun_eq_append_map, ac0FregeRun_eq_append_map] at hS
            rcases List.mem_append.mp hS with h12 | ht
            · rcases List.mem_append.mp h12 with hp | hb
              · exact st.depth_le S hp
              · rw [(br.2.2.2.1 S hb).1]; exact Nat.zero_le d
            · exact (htail_props S ht).1
          no_xor := fun S hS => by
            dsimp only [allSteps, s1] at hS
            rw [ac0FregeRun_append, ac0FregeRun_append] at hS
            rw [ac0FregeRun_eq_append_map, ac0FregeRun_eq_append_map] at hS
            rcases List.mem_append.mp hS with h12 | ht
            · rcases List.mem_append.mp h12 with hp | hb
              · exact st.no_xor S hp
              · exact (br.2.2.2.1 S hb).2.1
            · exact (htail_props S ht).2.1
          idxMap := st.idxMap ++ [idxCut]
          idxMap_len := by simp [st.idxMap_len]
          idxMap_spec := by
            dsimp only [allSteps, s1]
            rw [List.append_assoc, ac0FregeRun_append, ac0FregeRun_eq_append_map]
            refine idxMap_spec_push ⟨[], []⟩ lkSeqToAC0 st.idxMap_len st.idxMap_spec ?_
            rw [← ac0FregeRun_eq_append_map, ← ac0FregeRun_append, ← List.append_assoc,
                ac0FregeRun_append, ac0FregeRun_eq_append_map,
                List.getElem?_append_right (by rw [hlen1]; dsimp only [idxCut]; omega), hlen1,
                show idxCut - s1.length = 3 by dsimp only [idxCut]; omega]; rfl
          size_le := by
            dsimp only [allSteps, s1]
            rw [ac0FregeRun_append, ac0FregeRun_append,
                ac0FregeRun_eq_append_map, ac0FregeRun_eq_append_map]
            rw [List.foldl_append, List.foldl_append, List.foldl_append, List.foldl_cons,
                List.foldl_nil]
            rw [foldl_add_ac0Size_eq (tail.map AC0FregeStep.sequent),
                foldl_add_ac0Size_eq (br.1.1.map AC0FregeStep.sequent)]
            have hbr_sum : ((br.1.1.map AC0FregeStep.sequent).map AC0Sequent.size).sum ≤
                (3 * c.length) * (2 * n + 4) := by
              have h1 := sum_le_len_mul_generic AC0Sequent.size _ (2 * n + 4)
                fun S hS => (br.2.2.2.1 S hS).2.2
              rw [List.length_map] at h1
              exact Nat.le_trans h1 (Nat.mul_le_mul_right _ br.2.2.2.2.1)
            have htail_sum : ((tail.map AC0FregeStep.sequent).map AC0Sequent.size).sum ≤
                4 * (2 * c.length + 2 * n + 3) := by
              have h1 := sum_le_len_mul_generic AC0Sequent.size _ (2 * c.length + 2 * n + 3)
                fun S hS => (htail_props S hS).2.2
              simpa [tail] using h1
            have hst := st.size_le
            have hsz_ge1 : 1 ≤ (LKStep.hyp c).sequent.size := by
              dsimp only [LKStep.sequent, LKSequent.size]; omega
            have hadded : (3 * c.length) * (2 * n + 4) + 4 * (2 * c.length + 2 * n + 3) ≤
                (24 * (cnfSize cnf + n + 2) ^ 2) * (LKStep.hyp c).sequent.size := by
              let M := cnfSize cnf + n + 2
              have hcM : c.length ≤ M := by dsimp only [M]; omega
              have hnM : n + 2 ≤ M := by dsimp only [M]; omega
              have h1 : (3 * c.length) * (2 * n + 4) ≤ 6 * M ^ 2 := by
                have ha : 3 * c.length ≤ 3 * M := Nat.mul_le_mul_left 3 hcM
                have hb : 2 * n + 4 ≤ 2 * M := by omega
                calc (3 * c.length) * (2 * n + 4) ≤ (3 * M) * (2 * M) := Nat.mul_le_mul ha hb
                  _ = 6 * M ^ 2 := by rw [Nat.pow_two]; ring
              have h2 : 4 * (2 * c.length + 2 * n + 3) ≤ 8 * M ^ 2 := by
                have hM1 : 1 ≤ M := by dsimp only [M]; omega
                have hMsq : M ≤ M ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left M hM1
                omega
              have h3 : 24 * M ^ 2 ≤ (24 * M ^ 2) * (LKStep.hyp c).sequent.size :=
                Nat.le_mul_of_pos_right _ hsz_ge1
              change _ ≤ (24 * M ^ 2) * (LKStep.hyp c).sequent.size
              omega
            rw [Nat.mul_add]
            omega }
  | struct i Γ' Δ' =>
      dsimp only [LKStep.isValid] at hv
      cases hi : prev[i]? with
      | none => rw [hi] at hv; cases hv
      | some S =>
          rw [hi, Bool.and_eq_true] at hv
          refine mkSingle (.struct (st.idxMap.getD i 0) (Γ'.map lkToAC02) (Δ'.map lkToAC02)) rfl ?_
          dsimp only [AC0FregeStep.isValid]
          rw [lookup hi]
          simp only [Bool.and_eq_true]
          exact ⟨⟨⟨(listSubsetBool_ac0_eq_true_iff _ _).mpr (fun x hx => by
                    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
                    exact List.mem_map.mpr ⟨u, (listSubsetBool_eq_true_iff _ _).mp hv.1 u hu, rfl⟩),
                  (listSubsetBool_ac0_eq_true_iff _ _).mpr (fun x hx => by
                    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
                    exact List.mem_map.mpr ⟨u, (listSubsetBool_eq_true_iff _ _).mp hv.2 u hu, rfl⟩)⟩,
                 ac0_all_hasNoXor_map Γ'⟩, ac0_all_hasNoXor_map Δ'⟩
  | cut i j φ Γ Δ =>
      dsimp only [LKStep.isValid] at hv
      rw [Bool.and_eq_true] at hv
      refine mkSingle (.cut (st.idxMap.getD i 0) (st.idxMap.getD j 0) (lkToAC02 φ)
        (Γ.map lkToAC02) (Δ.map lkToAC02)) rfl ?_
      dsimp only [AC0FregeStep.isValid]
      rw [Bool.and_eq_true]
      exact ⟨decide_eq_true (lookup (of_decide_eq_true hv.1)),
             decide_eq_true (lookup (of_decide_eq_true hv.2))⟩
  | negL i φ Γ Δ =>
      dsimp only [LKStep.isValid] at hv
      refine mkSingle (.negL (st.idxMap.getD i 0) (lkToAC02 φ) (Γ.map lkToAC02) (Δ.map lkToAC02))
        rfl (decide_eq_true (lookup (of_decide_eq_true hv)))
  | negR i φ Γ Δ =>
      dsimp only [LKStep.isValid] at hv
      refine mkSingle (.negR (st.idxMap.getD i 0) (lkToAC02 φ) (Γ.map lkToAC02) (Δ.map lkToAC02))
        rfl (decide_eq_true (lookup (of_decide_eq_true hv)))
  | bigAndL i k fs Γ Δ =>
      dsimp only [LKStep.isValid] at hv
      rw [Bool.and_eq_true] at hv
      have hk : k < fs.length := of_decide_eq_true hv.1
      refine mkSingle (.andL (st.idxMap.getD i 0) k (fs.map lkToAC02)
        (Γ.map lkToAC02) (Δ.map lkToAC02))
        (by simp [AC0FregeStep.sequent, lkSeqToAC0, LKStep.sequent, lkToAC02, lkToAC02List_eq_map]) ?_
      dsimp only [AC0FregeStep.isValid]
      simp only [Bool.and_eq_true, lkToAC02_getD fs k hk]
      exact ⟨⟨decide_eq_true (by simp [hk]), ac0_all_hasNoXor_map fs⟩,
             decide_eq_true (lookup (of_decide_eq_true hv.2))⟩
  | bigAndR idxs fs Γ Δ =>
      dsimp only [LKStep.isValid] at hv
      rw [Bool.and_eq_true] at hv
      have hlen : idxs.length = fs.length := of_decide_eq_true hv.1
      have hzip := List.all_eq_true.mp hv.2
      refine mkSingle (.andR (idxs.map fun idx => st.idxMap.getD idx 0) (fs.map lkToAC02)
        (Γ.map lkToAC02) (Δ.map lkToAC02))
        (by simp [AC0FregeStep.sequent, lkSeqToAC0, LKStep.sequent, lkToAC02, lkToAC02List_eq_map]) ?_
      dsimp only [AC0FregeStep.isValid]
      simp only [Bool.and_eq_true]
      refine ⟨⟨⟨decide_eq_true (by simp [hlen]), ac0_all_hasNoXor_map Γ⟩,
               ac0_all_hasNoXor_map Δ⟩, List.all_eq_true.mpr fun p hp => ?_⟩
      obtain ⟨k, hk, hpk⟩ := List.mem_iff_getElem.mp hp
      have hk_len : k < fs.length := by simp [hlen] at hk; omega
      have hpair : (idxs[k]'(by omega), fs[k]'hk_len) ∈ idxs.zip fs := by
        rw [List.mem_iff_getElem]; exact ⟨k, by simp [hlen, hk_len], by simp⟩
      have hlu := lookup (of_decide_eq_true (hzip _ hpair))
      have hp_eq : p = (st.idxMap.getD (idxs[k]'(by omega)) 0, lkToAC02 (fs[k]'hk_len)) := by
        rw [← hpk]; simp
      rw [hp_eq]
      exact decide_eq_true hlu
  | bigOrL idxs fs Γ Δ =>
      dsimp only [LKStep.isValid] at hv
      rw [Bool.and_eq_true] at hv
      have hlen : idxs.length = fs.length := of_decide_eq_true hv.1
      have hzip := List.all_eq_true.mp hv.2
      refine mkSingle (.orL (idxs.map fun idx => st.idxMap.getD idx 0) (fs.map lkToAC02)
        (Γ.map lkToAC02) (Δ.map lkToAC02))
        (by simp [AC0FregeStep.sequent, lkSeqToAC0, LKStep.sequent, lkToAC02, lkToAC02List_eq_map]) ?_
      dsimp only [AC0FregeStep.isValid]
      simp only [Bool.and_eq_true]
      refine ⟨⟨⟨decide_eq_true (by simp [hlen]), ac0_all_hasNoXor_map Γ⟩,
               ac0_all_hasNoXor_map Δ⟩, List.all_eq_true.mpr fun p hp => ?_⟩
      obtain ⟨k, hk, hpk⟩ := List.mem_iff_getElem.mp hp
      have hk_len : k < fs.length := by simp [hlen] at hk; omega
      have hpair : (idxs[k]'(by omega), fs[k]'hk_len) ∈ idxs.zip fs := by
        rw [List.mem_iff_getElem]; exact ⟨k, by simp [hlen, hk_len], by simp⟩
      have hlu := lookup (of_decide_eq_true (hzip _ hpair))
      have hp_eq : p = (st.idxMap.getD (idxs[k]'(by omega)) 0, lkToAC02 (fs[k]'hk_len)) := by
        rw [← hpk]; simp
      rw [hp_eq]
      exact decide_eq_true hlu
  | bigOrR i k fs Γ Δ =>
      dsimp only [LKStep.isValid] at hv
      rw [Bool.and_eq_true] at hv
      have hk : k < fs.length := of_decide_eq_true hv.1
      refine mkSingle (.orR (st.idxMap.getD i 0) k (fs.map lkToAC02)
        (Γ.map lkToAC02) (Δ.map lkToAC02))
        (by simp [AC0FregeStep.sequent, lkSeqToAC0, LKStep.sequent, lkToAC02, lkToAC02List_eq_map]) ?_
      dsimp only [AC0FregeStep.isValid]
      simp only [Bool.and_eq_true, lkToAC02_getD fs k hk]
      exact ⟨⟨decide_eq_true (by simp [hk]), ac0_all_hasNoXor_map fs⟩,
             decide_eq_true (lookup (of_decide_eq_true hv.2))⟩

private def lkToAC0Trace {n : Nat} (cnf : CNF n) (d : Nat) (hd : 1 ≤ d) :
    ∀ (steps : List (LKStep n)) (prev : List (LKSequent n)),
      lkStepsValid cnf prev steps = true →
      (∀ S ∈ lkRun prev steps, S.depth ≤ d) →
      LKToAC0State cnf d prev →
      LKToAC0State cnf d (lkRun prev steps)
  | [], _, _, _, st => st
  | s :: ss, prev, hv, hdep, st =>
      have hv' : s.isValid cnf prev = true ∧ lkStepsValid cnf (prev ++ [s.sequent]) ss = true :=
        Bool.and_eq_true _ _ |>.mp hv
      have hs_mem : s.sequent ∈ lkRun (prev ++ [s.sequent]) ss := by
        rw [lkRun_eq_append_map]
        exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
      let st1 := lkToAC0_emit_step hd st s hv'.1 (hdep s.sequent hs_mem)
      lkToAC0Trace cnf d hd ss (prev ++ [s.sequent]) hv'.2 hdep st1

private theorem foldl_max_ac0Depth_le_iff {n : Nat} (l : List (AC0Sequent n)) (init d : Nat) :
    l.foldl (fun acc S => max acc S.depth) init ≤ d ↔ init ≤ d ∧ ∀ S ∈ l, S.depth ≤ d := by
  induction l generalizing init with
  | nil => simp
  | cons S ss ih =>
      rw [List.foldl_cons, ih]
      exact ⟨fun ⟨hm, ha⟩ => ⟨Nat.le_trans (Nat.le_max_left _ _) hm, fun T hT => by
               rcases List.mem_cons.mp hT with rfl | hr
               · exact Nat.le_trans (Nat.le_max_right _ _) hm
               · exact ha T hr⟩,
             fun ⟨hi, ha⟩ => ⟨Nat.max_le.mpr ⟨hi, ha S List.mem_cons_self⟩,
               fun T hT => ha T (List.mem_cons_of_mem _ hT)⟩⟩

/-- **Constructive `LK_d → AC⁰_d`-Frege Compilation (`lk_to_ac0Frege_poly`, `d ≥ 1`):**
Every depth-`d` (`d ≥ 1`) `LK` derivation `π : LKDerivation cnf d target` compiles constructively
into an `AC0FregeDerivation cnf d (lkSeqToAC0 target)` at the **exact same depth `d`** with
explicit polynomial symbol size `≤ (24 * (cnfSize cnf + n + 2) ^ 2 + 1) * π.symbolSize`. -/
def lk_to_ac0Frege_poly {n : Nat} {cnf : CNF n} {d : Nat} (hd : 1 ≤ d) {target : LKSequent n}
    (π : LKDerivation cnf d target) :
    { π' : AC0FregeDerivation cnf d (lkSeqToAC0 target) //
      π'.symbolSize ≤ (24 * (cnfSize cnf + n + 2) ^ 2 + 1) * π.symbolSize } := by
  have hdep_all : ∀ S ∈ lkRun [] π.steps, S.depth ≤ d :=
    ((foldl_max_lkDepth_le_iff (lkRun [] π.steps) 0 d).mp π.depth_le).2
  let st0 : LKToAC0State cnf d [] :=
    { steps := []
      valid := rfl
      depth_le := fun _ h => by cases h
      no_xor := fun _ h => by cases h
      idxMap := []
      idxMap_len := rfl
      idxMap_spec := fun _ h => by cases h
      size_le := Nat.zero_le 0 }
  let stF := lkToAC0Trace cnf d hd π.steps [] π.valid hdep_all st0
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlt : π.steps.length - 1 < (lkRun [] π.steps).length := by
    rw [lkRun_length, List.length_nil, Nat.zero_add]; omega
  have hprev_last : GetElem?.getElem? (lkRun [] π.steps) (π.steps.length - 1) = some target := by
    have h1 := π.last_eq
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at h1
    rw [List.getElem?_eq_getElem hlt, h1]
  have hlast_idx := stF.idxMap_spec (π.steps.length - 1) hlt
  rw [hprev_last, Option.getD_some] at hlast_idx
  let idx := stF.idxMap.getD (π.steps.length - 1) 0
  let sEnd : AC0FregeStep n := .struct idx (lkSeqToAC0 target).lhs (lkSeqToAC0 target).rhs
  have hvEnd : sEnd.isValid cnf (ac0FregeRun [] stF.steps) = true := by
    dsimp only [sEnd, AC0FregeStep.isValid]
    rw [hlast_idx]
    have hnx := lkSeqToAC0_hasNoXor target
    dsimp only [AC0Sequent.hasNoXor] at hnx
    rw [Bool.and_eq_true] at hnx
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨(listSubsetBool_ac0_eq_true_iff _ _).mpr fun _ h => h,
             (listSubsetBool_ac0_eq_true_iff _ _).mpr fun _ h => h⟩, hnx.1⟩, hnx.2⟩
  have ht_dep : target.depth ≤ d := hdep_all target (List.mem_of_getElem? hprev_last)
  have ht_sz : target.size ≤ (lkRun [] π.steps).foldl (fun acc S => acc + S.size) 0 := by
    rw [foldl_add_lkSize_eq, Nat.zero_add]
    exact List.le_sum_of_mem (List.mem_map.mpr ⟨target, List.mem_of_getElem? hprev_last, rfl⟩)
  let stepsFinal := stF.steps ++ [sEnd]
  have hvalidFinal : ac0FregeStepsValid cnf [] stepsFinal = true := by
    dsimp only [stepsFinal]
    rw [ac0FregeStepsValid_append, stF.valid, Bool.true_and]
    dsimp only [ac0FregeStepsValid]; rw [hvEnd]; rfl
  have hdep_all_final : ∀ S ∈ ac0FregeRun [] stepsFinal, S.depth ≤ d := by
    intro S hS
    dsimp only [stepsFinal] at hS
    rw [ac0FregeRun_append] at hS; dsimp only [ac0FregeRun] at hS
    rcases List.mem_append.mp hS with hp | hs
    · exact stF.depth_le S hp
    · rcases List.mem_singleton.mp hs with rfl
      dsimp only [sEnd, AC0FregeStep.sequent]; rw [lkSeqToAC0_depth]; exact ht_dep
  have hdepFinal : (ac0FregeRun [] stepsFinal).foldl (fun acc S => max acc S.depth) 0 ≤ d :=
    (foldl_max_ac0Depth_le_iff _ 0 d).mpr ⟨Nat.zero_le d, hdep_all_final⟩
  have hnxFinal : (ac0FregeRun [] stepsFinal).all AC0Sequent.hasNoXor = true := by
    refine List.all_eq_true.mpr fun S hS => ?_
    dsimp only [stepsFinal] at hS
    rw [ac0FregeRun_append] at hS; dsimp only [ac0FregeRun] at hS
    rcases List.mem_append.mp hS with hp | hs
    · exact stF.no_xor S hp
    · rcases List.mem_singleton.mp hs with rfl
      dsimp only [sEnd, AC0FregeStep.sequent]; exact lkSeqToAC0_hasNoXor target
  have hlastFinal : (ac0FregeRun [] stepsFinal).getD (stepsFinal.length - 1) ⟨[], []⟩ =
      lkSeqToAC0 target := by
    dsimp only [stepsFinal]
    rw [ac0FregeRun_append]; dsimp only [ac0FregeRun]
    have hlen : (ac0FregeRun [] stF.steps).length = stF.steps.length := by
      rw [ac0FregeRun_length, List.length_nil, Nat.zero_add]
    rw [List.getD_eq_getElem?_getD, List.length_append, List.length_singleton,
        Nat.add_sub_cancel, List.getElem?_append_right (by omega), hlen, Nat.sub_self]
    rfl
  refine ⟨{ steps := stepsFinal
            valid := hvalidFinal
            nonempty := by simp [stepsFinal]
            last_eq := hlastFinal
            depth_le := hdepFinal
            no_xor := hnxFinal }, ?_⟩
  dsimp only [AC0FregeDerivation.symbolSize, LKDerivation.symbolSize, stepsFinal]
  rw [ac0FregeRun_append]; dsimp only [ac0FregeRun]
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hstF := stF.size_le
  have hsEnd_sz : sEnd.sequent.size = target.size := by
    dsimp only [sEnd, AC0FregeStep.sequent]; exact lkSeqToAC0_size target
  rw [hsEnd_sz]
  let K := 24 * (cnfSize cnf + n + 2) ^ 2
  have h1 : (ac0FregeRun [] stF.steps).foldl (fun acc S => acc + S.size) 0 ≤
      K * (lkRun [] π.steps).foldl (fun acc S => acc + S.size) 0 := hstF
  change _ ≤ (K + 1) * ((lkRun [] π.steps).foldl (fun acc S => acc + S.size) 0 + 1)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
  omega

/-- For every `d ≥ 1`, `ac0PKFregeSystem d` `p`-simulates `lkSystem d`. -/
theorem ac0PKFrege_p_simulates_lk {d : Nat} (hd : 1 ≤ d) :
    PSimulates (ac0PKFregeSystem d) (lkSystem d) := by
  refine ⟨25, 3, fun {n cnf} π => ?_⟩
  obtain ⟨π', hsz⟩ := lk_to_ac0Frege_poly hd π
  refine ⟨π', ?_⟩
  show π'.symbolSize ≤ 25 * (π.symbolSize + cnfSize cnf + n + 2) ^ 3
  let M := π.symbolSize + cnfSize cnf + n + 2
  have h1 : 24 * (cnfSize cnf + n + 2) ^ 2 + 1 ≤ 25 * M ^ 2 := by
    have hle : cnfSize cnf + n + 2 ≤ M := by dsimp only [M]; omega
    have hsq := Nat.pow_le_pow_left hle 2
    have hM1 : 1 ≤ M ^ 2 := Nat.one_le_pow 2 M (by dsimp only [M]; omega)
    omega
  have h2 : π.symbolSize ≤ M := by dsimp only [M]; omega
  calc π'.symbolSize ≤ (24 * (cnfSize cnf + n + 2) ^ 2 + 1) * π.symbolSize := hsz
    _ ≤ (25 * M ^ 2) * M := Nat.mul_le_mul h1 h2
    _ = 25 * M ^ 3 := by rw [Nat.mul_assoc, ← Nat.pow_succ]

/-! ### Part 4B: `AC⁰_d`-Frege → `LK_d` (All `d : Nat`, Exact Same Depth) -/

/-- Find the index of `φ` inside `fs` constructively, returning `0` if absent. -/
private def findFormulaIdx {n : Nat} (φ : LKFormula n) : List (LKFormula n) → Nat
  | [] => 0
  | x :: xs => if φ = x then 0 else findFormulaIdx φ xs + 1

private theorem findFormulaIdx_spec {n : Nat} (φ : LKFormula n) :
    ∀ fs : List (LKFormula n), φ ∈ fs →
      findFormulaIdx φ fs < fs.length ∧
      fs.getD (findFormulaIdx φ fs) (.const false) = φ
  | [], h => by cases h
  | x :: xs, h => by
      dsimp only [findFormulaIdx]
      by_cases hfx : φ = x
      · subst hfx
        simp only [↓reduceIte, List.length_cons, Nat.zero_lt_succ, true_and]
        rfl
      · simp only [hfx, ↓reduceIte, List.length_cons]
        have hm : φ ∈ xs := by
          rcases List.mem_cons.mp h with rfl | hr
          · exact absurd rfl hfx
          · exact hr
        obtain ⟨hlt, hget⟩ := findFormulaIdx_spec φ xs hm
        refine ⟨by omega, ?_⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, ← List.getD_eq_getElem?_getD]
        exact hget

/-- Move every formula in `negL` from LHS to `.neg` on RHS via `negR`, starting from `curIdx`. -/
private def shiftNegsSteps {n : Nat} :
    List (LKFormula n) → List (LKFormula n) → Nat → List (LKStep n)
  | [], _, _ => []
  | φ :: rest, rhs, curIdx =>
      .negR curIdx φ rest rhs :: shiftNegsSteps rest (.neg φ :: rhs) (curIdx + 1)

private theorem shiftNegsSteps_spec {n : Nat} (cnf : CNF n) :
    ∀ (negL rhs : List (LKFormula n)) (base : List (LKStep n)),
      lkStepsValid cnf [] base = true →
      0 < base.length →
      GetElem?.getElem? (lkRun [] base) (base.length - 1) = some ⟨negL, rhs⟩ →
      let ss := shiftNegsSteps negL rhs (base.length - 1)
      lkStepsValid cnf [] (base ++ ss) = true ∧
      ss.length = negL.length ∧
      GetElem?.getElem? (lkRun [] (base ++ ss)) ((base ++ ss).length - 1) =
        some ⟨[], negL.reverse.map LKFormula.neg ++ rhs⟩ ∧
      (∀ S ∈ ss.map LKStep.sequent,
        S.depth ≤ max (LKFormula.depth.maxDepth negL) (LKFormula.depth.maxDepth rhs) ∧
        S.size ≤ 2 * LKFormula.size.sumSize negL + LKFormula.size.sumSize rhs + 1)
  | [], rhs, base, hv, hpos, hlast => by
      dsimp only [shiftNegsSteps]
      refine ⟨by simpa using hv, rfl, by simpa using hlast, fun _ h => by cases h⟩
  | φ :: rest, rhs, base, hv, hpos, hlast => by
      let curIdx := base.length - 1
      let s0 : LKStep n := .negR curIdx φ rest rhs
      have hlenB : (lkRun [] base).length = base.length := by
        rw [lkRun_length, List.length_nil, Nat.zero_add]
      have hv0 : lkStepsValid cnf [] (base ++ [s0]) = true := by
        rw [lkStepsValid_append, hv, Bool.true_and]
        dsimp only [lkStepsValid, s0, LKStep.isValid]
        rw [decide_eq_true hlast]; rfl
      have hlast0 : GetElem?.getElem? (lkRun [] (base ++ [s0])) ((base ++ [s0]).length - 1) =
          some ⟨rest, .neg φ :: rhs⟩ := by
        rw [lkRun_append]; dsimp only [lkRun]
        rw [List.length_append, List.length_singleton, Nat.add_sub_cancel,
            List.getElem?_append_right (by omega), hlenB, Nat.sub_self]
        rfl
      have hlen1 : (base ++ [s0]).length - 1 = curIdx + 1 := by
        rw [List.length_append, List.length_singleton]; dsimp only [curIdx]; omega
      have ih := shiftNegsSteps_spec cnf rest (.neg φ :: rhs) (base ++ [s0]) hv0 (by simp) hlast0
      rw [hlen1] at ih
      dsimp only [curIdx] at ih
      dsimp only [shiftNegsSteps]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [List.append_assoc] using ih.1
      · simp [ih.2.1]
      · have hrev : (φ :: rest).reverse.map LKFormula.neg ++ rhs =
            rest.reverse.map LKFormula.neg ++ (.neg φ :: rhs) := by simp
        rw [hrev]
        simpa [List.append_assoc] using ih.2.2.1
      · intro S hS
        rw [List.map_cons] at hS
        rcases List.mem_cons.mp hS with rfl | hr
        · refine ⟨?_, ?_⟩
          · dsimp only [s0, LKStep.sequent, LKSequent.depth, LKFormula.depth.maxDepth, LKFormula.depth]
            omega
          · dsimp only [s0, LKStep.sequent, LKSequent.size, LKFormula.size.sumSize, LKFormula.size]
            have hφ1 : 1 ≤ φ.size := φ.size_pos
            omega
        · obtain ⟨hd', hs'⟩ := ih.2.2.2 S hr
          refine ⟨?_, ?_⟩
          · dsimp only [LKFormula.depth.maxDepth, LKFormula.depth] at hd' ⊢; omega
          · dsimp only [LKFormula.size.sumSize, LKFormula.size] at hs' ⊢
            have hφ1 : 1 ≤ φ.size := φ.size_pos
            omega

/-- Pack each literal `ψ` in `rem` on the RHS into `.bigOr lits` via `bigOrR` + `struct` contraction. -/
private def packOrSteps {n : Nat} (lits : List (LKFormula n)) :
    List (LKFormula n) → Nat → List (LKStep n)
  | [], _ => []
  | ψ :: rest, curIdx =>
      let k := findFormulaIdx ψ lits
      let s1 : LKStep n := .bigOrR curIdx k lits [] (rest ++ [.bigOr lits])
      let s2 : LKStep n := .struct (curIdx + 1) [] (rest ++ [.bigOr lits])
      s1 :: s2 :: packOrSteps lits rest (curIdx + 2)

private theorem packOrSteps_spec {n : Nat} (cnf : CNF n) (lits : List (LKFormula n))
    (hlits_dep : ∀ f ∈ lits, f.depth = 0) :
    ∀ (rem : List (LKFormula n)) (base : List (LKStep n)),
      lkStepsValid cnf [] base = true →
      0 < base.length →
      GetElem?.getElem? (lkRun [] base) (base.length - 1) = some ⟨[], rem ++ [.bigOr lits]⟩ →
      (∀ ψ ∈ rem, ψ ∈ lits) →
      let ss := packOrSteps lits rem (base.length - 1)
      lkStepsValid cnf [] (base ++ ss) = true ∧
      ss.length = 2 * rem.length ∧
      GetElem?.getElem? (lkRun [] (base ++ ss)) ((base ++ ss).length - 1) =
        some ⟨[], [.bigOr lits]⟩ ∧
      (∀ S ∈ ss.map LKStep.sequent,
        S.depth ≤ 1 ∧
        S.size ≤ LKFormula.size.sumSize rem + 2 * (LKFormula.bigOr lits).size + 1)
  | [], base, hv, _, hlast, _ => by
      dsimp only [packOrSteps]
      refine ⟨by simpa using hv, rfl, by simpa using hlast, fun _ h => by cases h⟩
  | ψ :: rest, base, hv, hpos, hlast, hsub => by
      let curIdx := base.length - 1
      let k := findFormulaIdx ψ lits
      obtain ⟨hk_lt, hk_get⟩ := findFormulaIdx_spec ψ lits (hsub ψ List.mem_cons_self)
      let s1 : LKStep n := .bigOrR curIdx k lits [] (rest ++ [.bigOr lits])
      let s2 : LKStep n := .struct (curIdx + 1) [] (rest ++ [.bigOr lits])
      have hlenB : (lkRun [] base).length = base.length := by
        rw [lkRun_length, List.length_nil, Nat.zero_add]
      have hv1 : lkStepsValid cnf [] (base ++ [s1, s2]) = true := by
        rw [lkStepsValid_append, hv, Bool.true_and]
        dsimp only [lkStepsValid]
        rw [Bool.and_eq_true, Bool.and_eq_true]
        refine ⟨?_, ?_, rfl⟩
        · dsimp only [s1, LKStep.isValid]
          rw [Bool.and_eq_true, hk_get]
          exact ⟨decide_eq_true hk_lt, decide_eq_true hlast⟩
        · dsimp only [s2, LKStep.isValid]
          have hidx : curIdx + 1 = (lkRun [] base).length := by dsimp only [curIdx]; omega
          rw [List.getElem?_append_right (by omega), hidx, Nat.sub_self]
          simp only [List.getElem?_cons_zero, s1, LKStep.sequent, Bool.and_eq_true]
          refine ⟨((listSubsetBool_eq_true_iff _ _).mpr fun _ h => by cases h),
                  ((listSubsetBool_eq_true_iff _ _).mpr fun x hx => ?_)⟩
          rcases List.mem_cons.mp hx with rfl | hr
          · exact List.mem_append_right _ List.mem_cons_self
          · exact hr
      have hlast1 : GetElem?.getElem? (lkRun [] (base ++ [s1, s2]))
          ((base ++ [s1, s2]).length - 1) = some ⟨[], rest ++ [.bigOr lits]⟩ := by
        rw [lkRun_append]; dsimp only [lkRun]
        rw [List.length_append, List.length_cons, List.length_singleton]
        have hsub2 : base.length + 2 - 1 = (lkRun [] base ++ [s1.sequent]).length := by
          simp [hlenB]
        rw [List.getElem?_append_right (by omega), hsub2, Nat.sub_self]
        rfl
      have hlen2 : (base ++ [s1, s2]).length - 1 = curIdx + 2 := by
        rw [List.length_append, List.length_cons, List.length_singleton]
        dsimp only [curIdx]; omega
      have ih := packOrSteps_spec cnf lits hlits_dep rest (base ++ [s1, s2]) hv1 (by simp) hlast1
        (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
      rw [hlen2] at ih
      dsimp only [curIdx] at ih
      have hdep_big : (LKFormula.bigOr lits).depth = 1 := by
        dsimp only [LKFormula.depth]
        have hm : LKFormula.depth.maxDepth lits = 0 :=
          Nat.eq_zero_of_le_zero ((LKFormula.maxDepth_le_iff lits 0).mpr fun f hf =>
            by rw [hlits_dep f hf])
        rw [hm]
      have hdep_rest : LKFormula.depth.maxDepth (rest ++ [.bigOr lits]) ≤ 1 := by
        refine (LKFormula.maxDepth_le_iff _ 1).mpr fun f hf => ?_
        rcases List.mem_append.mp hf with hr | hb
        · rw [hlits_dep f (hsub f (List.mem_cons_of_mem _ hr))]; exact Nat.zero_le 1
        · rcases List.mem_singleton.mp hb with rfl; rw [hdep_big]
      dsimp only [packOrSteps]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [List.append_assoc] using ih.1
      · simp only [List.length_cons, ih.2.1]; omega
      · simpa [List.append_assoc] using ih.2.2.1
      · intro S hS
        rw [List.map_cons, List.map_cons] at hS
        rcases List.mem_cons.mp hS with rfl | hS'
        · refine ⟨?_, ?_⟩
          · dsimp only [s1, LKStep.sequent, LKSequent.depth, LKFormula.depth.maxDepth]
            rw [hdep_big]; omega
          · dsimp only [s1, LKStep.sequent, LKSequent.size, LKFormula.size.sumSize]
            rw [LKFormula.sumSize_append]; dsimp only [LKFormula.size.sumSize]; omega
        · rcases List.mem_cons.mp hS' with rfl | hr
          · refine ⟨?_, ?_⟩
            · dsimp only [s2, LKStep.sequent, LKSequent.depth, LKFormula.depth.maxDepth]; omega
            · dsimp only [s2, LKStep.sequent, LKSequent.size, LKFormula.size.sumSize]
              rw [LKFormula.sumSize_append]; dsimp only [LKFormula.size.sumSize]; omega
          · obtain ⟨hd', hs'⟩ := ih.2.2.2 S hr
            exact ⟨hd', by dsimp only [LKFormula.size.sumSize] at hs' ⊢; omega⟩

private structure AC0ToLKState {n : Nat} (cnf : CNF n) (d : Nat) (prev : List (AC0Sequent n)) where
  steps : List (LKStep n)
  valid : lkStepsValid cnf [] steps = true
  depth_le : ∀ S ∈ lkRun [] steps, S.depth ≤ d
  idxMap : List Nat
  idxMap_len : idxMap.length = prev.length
  idxMap_spec : ∀ i, i < prev.length →
    GetElem?.getElem? (lkRun [] steps) (idxMap.getD i 0) =
      some (ac0SeqToLK ((prev[i]?).getD ⟨[], []⟩))
  size_le : (lkRun [] steps).foldl (fun acc S => acc + S.size) 0 ≤
    (24 * (cnfSize cnf + n + 2) ^ 2) * (prev.foldl (fun acc S => acc + S.size) 0)

private theorem ac02ToLK_clauseToAC02 {n : Nat} (c : Clause n) :
    ac02ToLK (clauseToAC02 c) = .bigOr (c.map litToLK) := by
  dsimp only [clauseToAC02, ac02ToLK]
  rw [ac02ToLKList_eq_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro l _
  dsimp only [Function.comp_apply, litToAC02, litToLK]
  cases l.sign <;> rfl

private theorem ac02ToLK_getD {n : Nat} (fs : List (AC02Formula n)) (k : Nat) (hk : k < fs.length) :
    (fs.map ac02ToLK).getD k (.const false) = ac02ToLK (fs.getD k (.const false)) := by
  have hk' : k < (fs.map ac02ToLK).length := by simp [hk]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some,
      List.getElem_map]

private def ac0ToLK_emit_step {n : Nat} {cnf : CNF n} {d : Nat}
    {prev : List (AC0Sequent n)} (st : AC0ToLKState cnf d prev)
    (s : AC0FregeStep n) (hv : s.isValid cnf prev = true)
    (hprev_nx : ∀ S ∈ prev, S.hasNoXor = true)
    (hdep : s.sequent.depth ≤ d) :
    AC0ToLKState cnf d (prev ++ [s.sequent]) := by
  have hs_nx : s.sequent.hasNoXor = true := AC0FregeStep.hasNoXor_of_valid hv hprev_nx
  have lookup : ∀ {i : Nat} {T : AC0Sequent n}, prev[i]? = some T →
      GetElem?.getElem? (lkRun [] st.steps) (st.idxMap.getD i 0) = some (ac0SeqToLK T) :=
    fun {i T} hi => by
      have hlt : i < prev.length := by
        by_contra hge
        rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hi; cases hi
      have hsp := st.idxMap_spec i hlt
      rw [hi, Option.getD_some] at hsp
      exact hsp
  have mkSingle : ∀ (s' : LKStep n), s'.sequent = ac0SeqToLK s.sequent →
      s'.isValid cnf (lkRun [] st.steps) = true →
      AC0ToLKState cnf d (prev ++ [s.sequent]) := fun s' hseq hv' =>
    { steps := st.steps ++ [s']
      valid := by
        rw [lkStepsValid_append, st.valid, Bool.true_and]
        dsimp only [lkStepsValid]; rw [hv']; rfl
      depth_le := fun S hS => by
        rw [lkRun_append] at hS; dsimp only [lkRun] at hS
        rcases List.mem_append.mp hS with hp | hs
        · exact st.depth_le S hp
        · rcases List.mem_singleton.mp hs with rfl
          rw [hseq, ac0SeqToLK_depth _ hs_nx]; exact hdep
      idxMap := st.idxMap ++ [st.steps.length]
      idxMap_len := by simp [st.idxMap_len]
      idxMap_spec := by
        rw [lkRun_append]; dsimp only [lkRun]
        refine idxMap_spec_push ⟨[], []⟩ ac0SeqToLK st.idxMap_len st.idxMap_spec ?_
        have hlen : (lkRun [] st.steps).length = st.steps.length := by
          rw [lkRun_length, List.length_nil, Nat.zero_add]
        rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]; simp [hseq]
      size_le := by
        rw [lkRun_append]; dsimp only [lkRun]
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil,
            List.foldl_append, List.foldl_cons, List.foldl_nil, hseq, ac0SeqToLK_size _ hs_nx]
        have hst := st.size_le
        have hmul : s.sequent.size ≤ (24 * (cnfSize cnf + n + 2) ^ 2) * s.sequent.size :=
          Nat.le_mul_of_pos_left _ (by have := Nat.one_le_pow 2 (cnfSize cnf + n + 2) (by omega); omega)
        rw [Nat.mul_add]; omega }
  cases s with
  | ax φ => exact mkSingle (.ax (ac02ToLK φ)) rfl rfl
  | constFalseL => exact mkSingle .constFalseL rfl rfl
  | constTrueR => exact mkSingle .constTrueR rfl rfl
  | hyp c =>
      dsimp only [AC0FregeStep.isValid] at hv
      have hc_mem : c ∈ cnf := of_decide_eq_true hv
      have hd1 : 1 ≤ d := by
        have hcl : (clauseToAC02 c).depth = 1 := by
          dsimp only [clauseToAC02, AC02Formula.depth]
          have hm : ∀ ls : List (Lit n), AC02Formula.depth.maxDepth (ls.map litToAC02) = 0 := by
            intro ls; induction ls with
            | nil => rfl
            | cons l rest ih =>
                simp only [List.map_cons, AC02Formula.depth.maxDepth, ih]
                dsimp only [litToAC02]; cases l.sign <;> rfl
          rw [hm c]
        dsimp only [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth] at hdep
        rw [hcl] at hdep; omega
      let lits := c.map litToLK
      let rem := (clauseNegVars c).reverse.map LKFormula.neg ++ clausePosVars c
      -- Step 1: emit `.hyp c`.
      let base1 := st.steps ++ [.hyp c]
      have hlen0 : (lkRun [] st.steps).length = st.steps.length := by
        rw [lkRun_length, List.length_nil, Nat.zero_add]
      have hv1 : lkStepsValid cnf [] base1 = true := by
        dsimp only [base1]
        rw [lkStepsValid_append, st.valid, Bool.true_and]
        dsimp only [lkStepsValid, LKStep.isValid]; rw [decide_eq_true hc_mem]; rfl
      have hlast1 : GetElem?.getElem? (lkRun [] base1) (base1.length - 1) =
          some ⟨clauseNegVars c, clausePosVars c⟩ := by
        dsimp only [base1]; rw [lkRun_append]; dsimp only [lkRun]
        rw [List.length_append, List.length_singleton, Nat.add_sub_cancel,
            List.getElem?_append_right (by omega), hlen0, Nat.sub_self]; rfl
      -- Step 2: shift all `clauseNegVars c` from LHS to RHS via `negR`.
      let ssShift := shiftNegsSteps (clauseNegVars c) (clausePosVars c) (base1.length - 1)
      have hShift := shiftNegsSteps_spec cnf (clauseNegVars c) (clausePosVars c) base1 hv1
        (by simp [base1]) hlast1
      let base2 := base1 ++ ssShift
      -- Step 3: weaken RHS to `rem ++ [.bigOr lits]`.
      let sWk : LKStep n := .struct (base2.length - 1) [] (rem ++ [.bigOr lits])
      let base3 := base2 ++ [sWk]
      have hlen2 : (lkRun [] base2).length = base2.length := by
        rw [lkRun_length, List.length_nil, Nat.zero_add]
      have hv3 : lkStepsValid cnf [] base3 = true := by
        dsimp only [base3]
        rw [lkStepsValid_append, hShift.1, Bool.true_and]
        dsimp only [lkStepsValid, sWk, LKStep.isValid]
        rw [hShift.2.2.1]
        simp only [Bool.and_eq_true]
        exact ⟨⟨((listSubsetBool_eq_true_iff _ _).mpr fun _ h => by cases h),
                ((listSubsetBool_eq_true_iff _ _).mpr fun x hx => List.mem_append_left _ hx)⟩,
               trivial⟩
      have hlast3 : GetElem?.getElem? (lkRun [] base3) (base3.length - 1) =
          some ⟨[], rem ++ [.bigOr lits]⟩ := by
        dsimp only [base3]; rw [lkRun_append]; dsimp only [lkRun]
        rw [List.length_append, List.length_singleton, Nat.add_sub_cancel,
            List.getElem?_append_right (by omega), hlen2, Nat.sub_self]; rfl
      -- Step 4: pack every element of `rem` into `.bigOr lits`.
      have hlits_dep : ∀ f ∈ lits, f.depth = 0 := fun f hf => by
        obtain ⟨l, _, rfl⟩ := List.mem_map.mp hf; exact litToLK_depth l
      have hrem_sub : ∀ ψ ∈ rem, ψ ∈ lits := fun ψ hψ => by
        dsimp only [rem, lits] at hψ ⊢
        rcases List.mem_append.mp hψ with hN | hP
        · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hN
          have hf' := List.mem_reverse.mp hf
          obtain ⟨v, rfl, hm⟩ := mem_clauseNegVars_iff.mp hf'
          exact List.mem_map.mpr ⟨⟨v, false⟩, hm, rfl⟩
        · obtain ⟨v, rfl, hm⟩ := mem_clausePosVars_iff.mp hP
          exact List.mem_map.mpr ⟨⟨v, true⟩, hm, rfl⟩
      let ssPack := packOrSteps lits rem (base3.length - 1)
      have hPack := packOrSteps_spec cnf lits hlits_dep rem base3 hv3 (by simp [base3]) hlast3 hrem_sub
      let allSteps := base3 ++ ssPack
      have hseq_eq : (⟨[], [.bigOr lits]⟩ : LKSequent n) = ac0SeqToLK (AC0FregeStep.hyp c).sequent := by
        dsimp only [AC0FregeStep.sequent, ac0SeqToLK, lits]
        simp [ac02ToLK_clauseToAC02]
      have hneg_dep : LKFormula.depth.maxDepth (clauseNegVars c) = 0 := by
        have := clauseToLKSequent_depth c
        dsimp only [clauseToLKSequent, LKSequent.depth] at this; omega
      have hpos_dep : LKFormula.depth.maxDepth (clausePosVars c) = 0 := by
        have := clauseToLKSequent_depth c
        dsimp only [clauseToLKSequent, LKSequent.depth] at this; omega
      have hbig_dep : (LKFormula.bigOr lits).depth = 1 := by
        dsimp only [LKFormula.depth]
        have hm : LKFormula.depth.maxDepth lits = 0 :=
          Nat.eq_zero_of_le_zero ((LKFormula.maxDepth_le_iff lits 0).mpr fun f hf =>
            by rw [hlits_dep f hf])
        rw [hm]
      have hrem_dep : LKFormula.depth.maxDepth rem = 0 :=
        Nat.eq_zero_of_le_zero ((LKFormula.maxDepth_le_iff rem 0).mpr fun f hf =>
          by rw [hlits_dep f (hrem_sub f hf)])
      have hcl_len : c.length ≤ cnfSize cnf := clause_len_le_cnfSize_loc hc_mem
      have hneg_len : (clauseNegVars c).length ≤ n := by
        dsimp only [clauseNegVars]; rw [List.length_map]
        exact Nat.le_trans (List.length_filter_le _ _) (by simp)
      have hpos_len : (clausePosVars c).length ≤ n := by
        dsimp only [clausePosVars]; rw [List.length_map]
        exact Nat.le_trans (List.length_filter_le _ _) (by simp)
      have hneg_sum : LKFormula.size.sumSize (clauseNegVars c) ≤ n := by
        have := LKFormula.sumSize_le_mul (clauseNegVars c) 1 fun f hf => by
          obtain ⟨v, rfl, _⟩ := mem_clauseNegVars_iff.mp hf; exact Nat.le_refl 1
        omega
      have hpos_sum : LKFormula.size.sumSize (clausePosVars c) ≤ n := by
        have := LKFormula.sumSize_le_mul (clausePosVars c) 1 fun f hf => by
          obtain ⟨v, rfl, _⟩ := mem_clausePosVars_iff.mp hf; exact Nat.le_refl 1
        omega
      have hrem_sum : LKFormula.size.sumSize rem ≤ 3 * n := by
        dsimp only [rem]
        rw [LKFormula.sumSize_append]
        have h1 : LKFormula.size.sumSize ((clauseNegVars c).reverse.map LKFormula.neg) ≤
            ((clauseNegVars c).reverse.map LKFormula.neg).length * 2 :=
          LKFormula.sumSize_le_mul _ 2 fun f hf => by
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hf
            obtain ⟨v, rfl, _⟩ := mem_clauseNegVars_iff.mp (List.mem_reverse.mp hu)
            simp [LKFormula.size]
        rw [List.length_map, List.length_reverse] at h1
        omega
      have hbig_sz : (LKFormula.bigOr lits).size ≤ 2 * c.length + 1 := by
        dsimp only [LKFormula.size, lits]
        have h1 : LKFormula.size.sumSize (c.map litToLK) ≤ (c.map litToLK).length * 2 :=
          LKFormula.sumSize_le_mul _ 2 fun f hf => by
            obtain ⟨l, _, rfl⟩ := List.mem_map.mp hf
            dsimp only [litToLK]; cases l.sign <;> simp [LKFormula.size]
        rw [List.length_map] at h1; omega
      refine
        { steps := allSteps
          valid := hPack.1
          depth_le := fun S hS => by
            dsimp only [allSteps, base3, base2, base1] at hS
            rw [lkRun_append, lkRun_append, lkRun_append, lkRun_append] at hS
            rw [lkRun_eq_append_map, lkRun_eq_append_map, lkRun_eq_append_map,
                lkRun_eq_append_map] at hS
            rcases List.mem_append.mp hS with h123 | hP
            · rcases List.mem_append.mp h123 with h12 | hW
              · rcases List.mem_append.mp h12 with h1 | hSh
                · rcases List.mem_append.mp h1 with hp | hH
                  · exact st.depth_le S hp
                  · rcases List.mem_singleton.mp hH with rfl
                    dsimp only [LKStep.sequent]; rw [clauseToLKSequent_depth]; exact Nat.zero_le d
                · have hsd := (hShift.2.2.2 S hSh).1
                  rw [hneg_dep, hpos_dep] at hsd; omega
              · rcases List.mem_singleton.mp hW with rfl
                dsimp only [sWk, LKStep.sequent, LKSequent.depth, LKFormula.depth.maxDepth]
                have hm : LKFormula.depth.maxDepth (rem ++ [.bigOr lits]) ≤ 1 := by
                  refine (LKFormula.maxDepth_le_iff _ 1).mpr fun f hf => ?_
                  rcases List.mem_append.mp hf with hr | hb
                  · rw [hlits_dep f (hrem_sub f hr)]; exact Nat.zero_le 1
                  · rcases List.mem_singleton.mp hb with rfl; rw [hbig_dep]
                omega
            · have := (hPack.2.2.2 S hP).1; omega
          idxMap := st.idxMap ++ [allSteps.length - 1]
          idxMap_len := by simp [st.idxMap_len]
          idxMap_spec := by
            dsimp only [allSteps, base3, base2, base1]
            rw [List.append_assoc, List.append_assoc, List.append_assoc,
                lkRun_append, lkRun_eq_append_map]
            refine idxMap_spec_push ⟨[], []⟩ ac0SeqToLK st.idxMap_len st.idxMap_spec ?_
            rw [← lkRun_eq_append_map, ← lkRun_append,
                ← List.append_assoc, ← List.append_assoc, ← List.append_assoc]
            change GetElem?.getElem? (lkRun [] allSteps) (allSteps.length - 1) = _
            rw [hPack.2.2.1, hseq_eq]
          size_le := by
            dsimp only [allSteps, base3, base2, base1]
            rw [lkRun_append, lkRun_append, lkRun_append, lkRun_append,
                lkRun_eq_append_map, lkRun_eq_append_map, lkRun_eq_append_map, lkRun_eq_append_map]
            rw [List.foldl_append, List.foldl_append, List.foldl_append, List.foldl_append,
                List.foldl_append, List.foldl_cons, List.foldl_nil]
            rw [foldl_add_lkSize_eq (ssPack.map LKStep.sequent),
                foldl_add_lkSize_eq ([sWk].map LKStep.sequent),
                foldl_add_lkSize_eq (ssShift.map LKStep.sequent),
                foldl_add_lkSize_eq ([.hyp c].map LKStep.sequent)]
            have hHyp_sum : (([LKStep.hyp c].map LKStep.sequent).map LKSequent.size).sum ≤ 2 * n + 1 := by
              simpa [LKStep.sequent] using clauseToLKSequent_size_le c
            have hSh_sum : ((ssShift.map LKStep.sequent).map LKSequent.size).sum ≤ n * (3 * n + 1) := by
              have h1 := sum_le_len_mul_generic LKSequent.size _
                (2 * LKFormula.size.sumSize (clauseNegVars c) +
                  LKFormula.size.sumSize (clausePosVars c) + 1) fun S hS => (hShift.2.2.2 S hS).2
              rw [List.length_map, hShift.2.1] at h1
              exact Nat.le_trans h1 (Nat.mul_le_mul hneg_len (by omega))
            have hWk_sum : (([sWk].map LKStep.sequent).map LKSequent.size).sum ≤
                3 * n + 2 * c.length + 2 := by
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
                sWk, LKStep.sequent, LKSequent.size, LKFormula.size.sumSize]
              rw [LKFormula.sumSize_append]; dsimp only [LKFormula.size.sumSize]; omega
            have hPk_sum : ((ssPack.map LKStep.sequent).map LKSequent.size).sum ≤
                (4 * n) * (3 * n + 4 * c.length + 3) := by
              have h1 := sum_le_len_mul_generic LKSequent.size _
                (LKFormula.size.sumSize rem + 2 * (LKFormula.bigOr lits).size + 1)
                fun S hS => (hPack.2.2.2 S hS).2
              rw [List.length_map, hPack.2.1] at h1
              have hrem_len : rem.length ≤ 2 * n := by
                dsimp only [rem]; simp; omega
              exact Nat.le_trans h1 (Nat.mul_le_mul (by omega) (by omega))
            let M := cnfSize cnf + n + 2
            have h1 : n * (3 * n + 1) ≤ 3 * M ^ 2 := by
              have ha : n ≤ M := by dsimp only [M]; omega
              have hb : 3 * n + 1 ≤ 3 * M := by dsimp only [M]; omega
              calc n * (3 * n + 1) ≤ M * (3 * M) := Nat.mul_le_mul ha hb
                _ = 3 * M ^ 2 := by rw [Nat.pow_two]; ring
            have h2 : (4 * n) * (3 * n + 4 * c.length + 3) ≤ 16 * M ^ 2 := by
              have ha : 4 * n ≤ 4 * M := by dsimp only [M]; omega
              have hb : 3 * n + 4 * c.length + 3 ≤ 4 * M := by dsimp only [M]; omega
              calc (4 * n) * (3 * n + 4 * c.length + 3) ≤ (4 * M) * (4 * M) := Nat.mul_le_mul ha hb
                _ = 16 * M ^ 2 := by rw [Nat.pow_two]; ring
            have h3 : (2 * n + 1) + (3 * n + 2 * c.length + 2) ≤ 5 * M ^ 2 := by
              have hM1 : 1 ≤ M := by dsimp only [M]; omega
              have hMsq : M ≤ M ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left M hM1
              have hlin : (2 * n + 1) + (3 * n + 2 * c.length + 2) ≤ 5 * M := by dsimp only [M]; omega
              have h5 : 5 * M ≤ 5 * M ^ 2 := Nat.mul_le_mul_left 5 hMsq
              omega
            have hsz_ge1 : 1 ≤ (AC0FregeStep.hyp c).sequent.size := by
              dsimp only [AC0FregeStep.sequent, AC0Sequent.size]; omega
            have hst' : (lkRun [] st.steps).foldl (fun acc S => acc + S.size) 0 ≤
                (24 * M ^ 2) * (prev.foldl (fun acc S => acc + S.size) 0) := st.size_le
            have hmul : 24 * M ^ 2 ≤ (24 * M ^ 2) * (AC0FregeStep.hyp c).sequent.size :=
              Nat.le_mul_of_pos_right _ hsz_ge1
            change _ ≤ (24 * M ^ 2) * ((prev.foldl (fun acc S => acc + S.size) 0) +
                (AC0FregeStep.hyp c).sequent.size)
            rw [Nat.mul_add]
            omega }
  | struct i Γ' Δ' =>
      dsimp only [AC0FregeStep.isValid] at hv
      cases hi : prev[i]? with
      | none => rw [hi] at hv; cases hv
      | some S =>
          rw [hi] at hv
          simp only [Bool.and_eq_true] at hv
          refine mkSingle (.struct (st.idxMap.getD i 0) (Γ'.map ac02ToLK) (Δ'.map ac02ToLK)) rfl ?_
          dsimp only [LKStep.isValid]
          rw [lookup hi, Bool.and_eq_true]
          exact ⟨(listSubsetBool_eq_true_iff _ _).mpr (fun x hx => by
                   obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
                   exact List.mem_map.mpr ⟨u, (listSubsetBool_ac0_eq_true_iff _ _).mp hv.1.1.1 u hu, rfl⟩),
                 (listSubsetBool_eq_true_iff _ _).mpr (fun x hx => by
                   obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
                   exact List.mem_map.mpr ⟨u, (listSubsetBool_ac0_eq_true_iff _ _).mp hv.1.1.2 u hu, rfl⟩)⟩
  | cut i j φ Γ Δ =>
      dsimp only [AC0FregeStep.isValid] at hv
      rw [Bool.and_eq_true] at hv
      refine mkSingle (.cut (st.idxMap.getD i 0) (st.idxMap.getD j 0) (ac02ToLK φ)
        (Γ.map ac02ToLK) (Δ.map ac02ToLK)) rfl ?_
      dsimp only [LKStep.isValid]
      rw [Bool.and_eq_true]
      exact ⟨decide_eq_true (lookup (of_decide_eq_true hv.1)),
             decide_eq_true (lookup (of_decide_eq_true hv.2))⟩
  | negL i φ Γ Δ =>
      dsimp only [AC0FregeStep.isValid] at hv
      refine mkSingle (.negL (st.idxMap.getD i 0) (ac02ToLK φ) (Γ.map ac02ToLK) (Δ.map ac02ToLK))
        rfl (decide_eq_true (lookup (of_decide_eq_true hv)))
  | negR i φ Γ Δ =>
      dsimp only [AC0FregeStep.isValid] at hv
      refine mkSingle (.negR (st.idxMap.getD i 0) (ac02ToLK φ) (Γ.map ac02ToLK) (Δ.map ac02ToLK))
        rfl (decide_eq_true (lookup (of_decide_eq_true hv)))
  | andL i k fs Γ Δ =>
      dsimp only [AC0FregeStep.isValid] at hv
      simp only [Bool.and_eq_true] at hv
      have hk : k < fs.length := of_decide_eq_true hv.1.1
      refine mkSingle (.bigAndL (st.idxMap.getD i 0) k (fs.map ac02ToLK)
        (Γ.map ac02ToLK) (Δ.map ac02ToLK))
        (by simp [LKStep.sequent, ac0SeqToLK, AC0FregeStep.sequent, ac02ToLK, ac02ToLKList_eq_map]) ?_
      dsimp only [LKStep.isValid]
      rw [Bool.and_eq_true, ac02ToLK_getD fs k hk]
      exact ⟨decide_eq_true (by simp [hk]), decide_eq_true (lookup (of_decide_eq_true hv.2))⟩
  | andR idxs fs Γ Δ =>
      dsimp only [AC0FregeStep.isValid] at hv
      simp only [Bool.and_eq_true] at hv
      have hlen : idxs.length = fs.length := of_decide_eq_true hv.1.1.1
      have hzip := List.all_eq_true.mp hv.2
      refine mkSingle (.bigAndR (idxs.map fun idx => st.idxMap.getD idx 0) (fs.map ac02ToLK)
        (Γ.map ac02ToLK) (Δ.map ac02ToLK))
        (by simp [LKStep.sequent, ac0SeqToLK, AC0FregeStep.sequent, ac02ToLK, ac02ToLKList_eq_map]) ?_
      dsimp only [LKStep.isValid]
      rw [Bool.and_eq_true]
      refine ⟨decide_eq_true (by simp [hlen]), List.all_eq_true.mpr fun p hp => ?_⟩
      obtain ⟨k, hk, hpk⟩ := List.mem_iff_getElem.mp hp
      have hk_len : k < fs.length := by simp [hlen] at hk; omega
      have hpair : (idxs[k]'(by omega), fs[k]'hk_len) ∈ idxs.zip fs := by
        rw [List.mem_iff_getElem]; exact ⟨k, by simp [hlen, hk_len], by simp⟩
      have hlu := lookup (of_decide_eq_true (hzip _ hpair))
      have hp_eq : p = (st.idxMap.getD (idxs[k]'(by omega)) 0, ac02ToLK (fs[k]'hk_len)) := by
        rw [← hpk]; simp
      rw [hp_eq]
      exact decide_eq_true hlu
  | orL idxs fs Γ Δ =>
      dsimp only [AC0FregeStep.isValid] at hv
      simp only [Bool.and_eq_true] at hv
      have hlen : idxs.length = fs.length := of_decide_eq_true hv.1.1.1
      have hzip := List.all_eq_true.mp hv.2
      refine mkSingle (.bigOrL (idxs.map fun idx => st.idxMap.getD idx 0) (fs.map ac02ToLK)
        (Γ.map ac02ToLK) (Δ.map ac02ToLK))
        (by simp [LKStep.sequent, ac0SeqToLK, AC0FregeStep.sequent, ac02ToLK, ac02ToLKList_eq_map]) ?_
      dsimp only [LKStep.isValid]
      rw [Bool.and_eq_true]
      refine ⟨decide_eq_true (by simp [hlen]), List.all_eq_true.mpr fun p hp => ?_⟩
      obtain ⟨k, hk, hpk⟩ := List.mem_iff_getElem.mp hp
      have hk_len : k < fs.length := by simp [hlen] at hk; omega
      have hpair : (idxs[k]'(by omega), fs[k]'hk_len) ∈ idxs.zip fs := by
        rw [List.mem_iff_getElem]; exact ⟨k, by simp [hlen, hk_len], by simp⟩
      have hlu := lookup (of_decide_eq_true (hzip _ hpair))
      have hp_eq : p = (st.idxMap.getD (idxs[k]'(by omega)) 0, ac02ToLK (fs[k]'hk_len)) := by
        rw [← hpk]; simp
      rw [hp_eq]
      exact decide_eq_true hlu
  | orR i k fs Γ Δ =>
      dsimp only [AC0FregeStep.isValid] at hv
      simp only [Bool.and_eq_true] at hv
      have hk : k < fs.length := of_decide_eq_true hv.1.1
      refine mkSingle (.bigOrR (st.idxMap.getD i 0) k (fs.map ac02ToLK)
        (Γ.map ac02ToLK) (Δ.map ac02ToLK))
        (by simp [LKStep.sequent, ac0SeqToLK, AC0FregeStep.sequent, ac02ToLK, ac02ToLKList_eq_map]) ?_
      dsimp only [LKStep.isValid]
      rw [Bool.and_eq_true, ac02ToLK_getD fs k hk]
      exact ⟨decide_eq_true (by simp [hk]), decide_eq_true (lookup (of_decide_eq_true hv.2))⟩

private def ac0ToLKTrace {n : Nat} (cnf : CNF n) (d : Nat) :
    ∀ (steps : List (AC0FregeStep n)) (prev : List (AC0Sequent n)),
      ac0FregeStepsValid cnf prev steps = true →
      (∀ S ∈ prev, S.hasNoXor = true) →
      (∀ S ∈ ac0FregeRun prev steps, S.depth ≤ d) →
      AC0ToLKState cnf d prev →
      AC0ToLKState cnf d (ac0FregeRun prev steps)
  | [], _, _, _, _, st => st
  | s :: ss, prev, hv, hprev_nx, hdep, st =>
      have hv' : s.isValid cnf prev = true ∧
          ac0FregeStepsValid cnf (prev ++ [s.sequent]) ss = true :=
        Bool.and_eq_true _ _ |>.mp hv
      have hs_mem : s.sequent ∈ ac0FregeRun (prev ++ [s.sequent]) ss := by
        rw [ac0FregeRun_eq_append_map]
        exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
      have hs_nx : s.sequent.hasNoXor = true := AC0FregeStep.hasNoXor_of_valid hv'.1 hprev_nx
      let st1 := ac0ToLK_emit_step st s hv'.1 hprev_nx (hdep s.sequent hs_mem)
      ac0ToLKTrace cnf d ss (prev ++ [s.sequent]) hv'.2
        (fun S hS => by
          rcases List.mem_append.mp hS with hp | hs
          · exact hprev_nx S hp
          · rcases List.mem_singleton.mp hs with rfl; exact hs_nx)
        hdep st1

/-- **Constructive `AC⁰_d`-Frege → `LK_d` Compilation (`ac0Frege_to_lk_poly`, all `d : Nat`):**
Every depth-`d` pure `AC⁰`-Frege derivation `π : AC0FregeDerivation cnf d target` compiles
constructively into an `LKDerivation cnf d (ac0SeqToLK target)` at the **exact same depth `d`**
with explicit polynomial symbol size `≤ (24 * (cnfSize cnf + n + 2) ^ 2 + 1) * π.symbolSize`. -/
def ac0Frege_to_lk_poly {n : Nat} {cnf : CNF n} {d : Nat} {target : AC0Sequent n}
    (π : AC0FregeDerivation cnf d target) :
    { π' : LKDerivation cnf d (ac0SeqToLK target) //
      π'.symbolSize ≤ (24 * (cnfSize cnf + n + 2) ^ 2 + 1) * π.symbolSize } := by
  have hdep_all : ∀ S ∈ ac0FregeRun [] π.steps, S.depth ≤ d :=
    ((foldl_max_ac0Depth_le_iff _ 0 d).mp π.depth_le).2
  let st0 : AC0ToLKState cnf d [] :=
    { steps := []
      valid := rfl
      depth_le := fun _ h => by cases h
      idxMap := []
      idxMap_len := rfl
      idxMap_spec := fun _ h => by cases h
      size_le := Nat.zero_le 0 }
  let stF := ac0ToLKTrace cnf d π.steps [] π.valid (fun _ h => by cases h) hdep_all st0
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlt : π.steps.length - 1 < (ac0FregeRun [] π.steps).length := by
    rw [ac0FregeRun_length, List.length_nil, Nat.zero_add]; omega
  have hprev_last : GetElem?.getElem? (ac0FregeRun [] π.steps) (π.steps.length - 1) =
      some target := by
    have h1 := π.last_eq
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at h1
    rw [List.getElem?_eq_getElem hlt, h1]
  have hlast_idx := stF.idxMap_spec (π.steps.length - 1) hlt
  rw [hprev_last, Option.getD_some] at hlast_idx
  let idx := stF.idxMap.getD (π.steps.length - 1) 0
  let sEnd : LKStep n := .struct idx (ac0SeqToLK target).lhs (ac0SeqToLK target).rhs
  have hvEnd : sEnd.isValid cnf (lkRun [] stF.steps) = true := by
    dsimp only [sEnd, LKStep.isValid]
    rw [hlast_idx, Bool.and_eq_true]
    exact ⟨(listSubsetBool_eq_true_iff _ _).mpr fun _ h => h,
           (listSubsetBool_eq_true_iff _ _).mpr fun _ h => h⟩
  have ht_mem : target ∈ ac0FregeRun [] π.steps := List.mem_of_getElem? hprev_last
  have ht_nx : target.hasNoXor = true := List.all_eq_true.mp π.no_xor target ht_mem
  have ht_dep : target.depth ≤ d := hdep_all target ht_mem
  have ht_sz : target.size ≤ (ac0FregeRun [] π.steps).foldl (fun acc S => acc + S.size) 0 := by
    rw [foldl_add_ac0Size_eq _ 0, Nat.zero_add]
    exact List.le_sum_of_mem (List.mem_map.mpr ⟨target, ht_mem, rfl⟩)
  let stepsFinal := stF.steps ++ [sEnd]
  have hvalidFinal : lkStepsValid cnf [] stepsFinal = true := by
    dsimp only [stepsFinal]
    rw [lkStepsValid_append, stF.valid, Bool.true_and]
    dsimp only [lkStepsValid]; rw [hvEnd]; rfl
  have hdepFinal : (lkRun [] stepsFinal).foldl (fun acc S => max acc S.depth) 0 ≤ d := by
    refine (foldl_max_lkDepth_le_iff _ 0 d).mpr ⟨Nat.zero_le d, fun S hS => ?_⟩
    dsimp only [stepsFinal] at hS
    rw [lkRun_append] at hS; dsimp only [lkRun] at hS
    rcases List.mem_append.mp hS with hp | hs
    · exact stF.depth_le S hp
    · rcases List.mem_singleton.mp hs with rfl
      dsimp only [sEnd, LKStep.sequent]; rw [ac0SeqToLK_depth _ ht_nx]; exact ht_dep
  have hlastFinal : (lkRun [] stepsFinal).getD (stepsFinal.length - 1) ⟨[], []⟩ =
      ac0SeqToLK target := by
    dsimp only [stepsFinal]
    rw [lkRun_append]; dsimp only [lkRun]
    have hlen : (lkRun [] stF.steps).length = stF.steps.length := by
      rw [lkRun_length, List.length_nil, Nat.zero_add]
    rw [List.getD_eq_getElem?_getD, List.length_append, List.length_singleton,
        Nat.add_sub_cancel, List.getElem?_append_right (by omega), hlen, Nat.sub_self]
    rfl
  refine ⟨{ steps := stepsFinal
            valid := hvalidFinal
            nonempty := by simp [stepsFinal]
            last_eq := hlastFinal
            depth_le := hdepFinal }, ?_⟩
  dsimp only [LKDerivation.symbolSize, AC0FregeDerivation.symbolSize, stepsFinal]
  rw [lkRun_append]; dsimp only [lkRun]
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hstF := stF.size_le
  have hsEnd_sz : sEnd.sequent.size = target.size := by
    dsimp only [sEnd, LKStep.sequent]; exact ac0SeqToLK_size _ ht_nx
  rw [hsEnd_sz]
  let K := 24 * (cnfSize cnf + n + 2) ^ 2
  change _ ≤ (K + 1) * ((ac0FregeRun [] π.steps).foldl (fun acc S => acc + S.size) 0 + 1)
  have h1 : (lkRun [] stF.steps).foldl (fun acc S => acc + S.size) 0 ≤
      K * (ac0FregeRun [] π.steps).foldl (fun acc S => acc + S.size) 0 := hstF
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
  omega

/-- For every `d : Nat`, `lkSystem d` `p`-simulates `ac0PKFregeSystem d`. -/
theorem lk_p_simulates_ac0PKFrege (d : Nat) :
    PSimulates (lkSystem d) (ac0PKFregeSystem d) := by
  refine ⟨25, 3, fun {n cnf} π => ?_⟩
  obtain ⟨π', hsz⟩ := ac0Frege_to_lk_poly π
  refine ⟨π', ?_⟩
  show π'.symbolSize ≤ 25 * (π.symbolSize + cnfSize cnf + n + 2) ^ 3
  let M := π.symbolSize + cnfSize cnf + n + 2
  have h1 : 24 * (cnfSize cnf + n + 2) ^ 2 + 1 ≤ 25 * M ^ 2 := by
    have hle : cnfSize cnf + n + 2 ≤ M := by dsimp only [M]; omega
    have hsq := Nat.pow_le_pow_left hle 2
    have hM1 : 1 ≤ M ^ 2 := Nat.one_le_pow 2 M (by dsimp only [M]; omega)
    omega
  have h2 : π.symbolSize ≤ M := by dsimp only [M]; omega
  calc π'.symbolSize ≤ (24 * (cnfSize cnf + n + 2) ^ 2 + 1) * π.symbolSize := hsz
    _ ≤ (25 * M ^ 2) * M := Nat.mul_le_mul h1 h2
    _ = 25 * M ^ 3 := by rw [Nat.mul_assoc, ← Nat.pow_succ]

/-- **Exact Mutual `p`-Simulation `LK_d ≡_p AC⁰_d`-Frege (`lk_p_equiv_ac0PKFrege`):**
For every depth `d ≥ 1`, Krajíček's `lkSystem d` and `ac0PKFregeSystem d` polynomially simulate
each other at the **exact same depth `d`**. -/
theorem lk_p_equiv_ac0PKFrege (d : Nat) (hd : 1 ≤ d) :
    PSimulates (lkSystem d) (ac0PKFregeSystem d) ∧
    PSimulates (ac0PKFregeSystem d) (lkSystem d) :=
  ⟨lk_p_simulates_ac0PKFrege d, ac0PKFrege_p_simulates_lk hd⟩

end PNP.BoundedDepthSequentLKCore
