/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DiscretelyOrderedModulesCore
import PNP.KrajicekResAndCPCommInterp
import PNP.GalesiPudlakThapenCPSpace
import PNP.PudlakRealMonotoneCore
import PNP.BussFregePHPPolyProof

/-!
# Krajíček's First-Order `DOM` Proof Calculus, Propositional Translation, & Shepherdson Separation

This module formalizes the propositional translation, linear-size equivalence, completeness, and
non-standard model separation between Krajíček's first-order theory of Discretely Ordered Modules
(`DOM`) and Cutting Planes (`CP` / `CP*`), following Jan Krajíček, *Discretely Ordered Modules as
a First-Order Extension of the Cutting Planes Proof System*, *The Journal of Symbolic Logic*
63(4):1582–1596, 1998, and John C. Shepherdson (1964):

1. **First-Order Module Terms, Atomic Inequalities, and the `DOM-Seq` Calculus (`Section 1`):**
   - `DOMTerm n`: structured first-order `DOM` linear module terms (`0`, `1_M`, `x_v`, `t₁ + t₂`,
     `-t`, `c • t`) with genuine evaluation in every `DOMModule R M` (`DOMTerm.eval`) and exact
     affine normal form (`DOMTerm.eval_eq_affine`).
   - `DOMAtom n`: first-order atomic inequalities `t₁ ≥ t₂` with semantics `DOMAtom.holds` proved
     equivalent across all `DOMModule`s to canonical `CPLineq` evaluation
     (`DOMAtom.holds_iff_cpLineq`).
   - `DOMStep n` and `DOMProof cnf`: the first-order linear-inequality derivation calculus with
     Boolean domain axioms (`0 ≤ x_v ≤ 1_M`), clause axioms, addition, non-negative scaling,
     scalar Chvátal–Gomory division-rounding, algebraic `DOMTerm` identity rewrites, and RHS
     weakening, together with `DOMStarBound` (bounded-coefficient `DOM*` fragment) and derived
     linear-combination macros (`domLinCombSteps`).

2. **Exact Propositional Translation, Completeness, & `DOM ↔ CP` Equivalence (`Section 2`):**
   - `dom_to_cp_translation`: compiles every `π : DOMProof cnf` into a `CPProof cnf` with linear
     size bound `π_cp.size ≤ 5 * π.size`.
   - `domStar_to_cpStar_translation`: preserves bounded coefficients into `CP*`
     (`DOMStarBound π M → CPStarBound π_cp (max M 1)`).
   - `cp_to_dom_embedding`: 1-to-1 size- and coefficient-preserving embedding `CPProof → DOMProof`.
   - `DOMBoundedForm n` and `cnfUnsatDOMSentence cnf`: closed first-order bounded-quantifier `DOM`
     sentences `∀ x_0 ∈ [0, 1_M], …, ∀ x_{n-1} ∈ [0, 1_M], ⋁_{c ∈ cnf} (clause_c ≤ 0)` with exact
     Tarski semantics across all `DOMModule`s (`cnfUnsatDOMSentence_holds_iff`).
   - `dom_sound_in_every_dom`, `dom_complete_for_unsat_cnf`, `dom_ineq_refutation_iff_cp`,
     `dom_propositional_translation`, and `dom_p_equiv_cp`
     (`PSimulates domProofSystem cuttingPlanesSystem ∧ PSimulates cuttingPlanesSystem domProofSystem`).

3. **Non-Standard Shepherdson Model Separation (`Section 3`):**
   - `dom_nonstandard_model_shepherdson`: combines `shepherdsonPoly_isDOM` (`ℤ + t · ℚ[t]`) and
     `int_isDOM` (`ℤ`) to witness simultaneously: (a) a non-standard infinite element `t > ofInt z`
     for all `z : ℤ`; (b) universal positive-integer and `2 ^ k` divisibility of `t` (impossible
     for any positive element of `ℤ`); (c) a proper inductive cut `StdCut ⊊ M_poly` refuting full
     induction; (d) failure of the `∀∃` ring-induction sentence `∀ x ≥ 0, ∃ y, y² ≤ x < (y + 1)²`
     (which holds in `ℤ`); and (e) full soundness of `DOM` and `CP` refutations in `M_poly`.

## References

- Jan Krajíček, *Discretely Ordered Modules as a First-Order Extension of the Cutting Planes Proof
  System*, J. Symbolic Logic 63(4):1582–1596, 1998 (`doi:10.2307/2586668`).
- John C. Shepherdson, *A Non-Standard Model for a Free Variable Fragment of Number Theory*,
  Bull. Acad. Polon. Sci. 12:79–86, 1964.
- Nicola Galesi, Pavel Pudlák, and Neil Thapen, *The Space Complexity of Cutting Planes
  Refutations*, Theory of Computing 13(19):1–27, 2017.
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.KrajicekDOMToCPTranslation

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.OptimalProofSystems
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP
open PNP.BlackboardProofSpaceCore
open PNP.GalesiPudlakThapenCPSpace
open PNP.PudlakRealMonotoneCore
open PNP.KrajicekResAndCPCommInterp
open PNP.DiscretelyOrderedModulesCore
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons intSum_congr intSum_add)

/-! ## Section 1: First-Order Module Terms, Atomic Inequalities, & `DOM-Seq` Calculus -/

/-- First-order linear module terms over `n` variables `x_0, …, x_{n-1}` in the language of `DOM`. -/
inductive DOMTerm (n : Nat) where
  | zero : DOMTerm n
  | one : DOMTerm n
  | var (v : Fin n) : DOMTerm n
  | add (t₁ t₂ : DOMTerm n) : DOMTerm n
  | neg (t : DOMTerm n) : DOMTerm n
  | zsmul (c : Int) (t : DOMTerm n) : DOMTerm n
  deriving DecidableEq, Repr

/-- Evaluate a `DOMTerm n` in an arbitrary `DOMModule R M` under assignment `ρ : Fin n → M`. -/
def DOMTerm.eval {α M : Type*} {R : DiscretelyOrderedRing α} (D : DOMModule R M)
    {n : Nat} : DOMTerm n → (Fin n → M) → M
  | .zero, _ => D.zero
  | .one, _ => D.one
  | .var v, ρ => ρ v
  | .add t₁ t₂, ρ => D.add (t₁.eval D ρ) (t₂.eval D ρ)
  | .neg t, ρ => D.neg (t.eval D ρ)
  | .zsmul c t, ρ => D.smul (R.ofInt c) (t.eval D ρ)

/-- Integer coefficient of variable `v` in the affine normal form of `DOMTerm n`. -/
def DOMTerm.coeff {n : Nat} : DOMTerm n → Fin n → Int
  | .zero, _ => 0
  | .one, _ => 0
  | .var w, v => if w == v then 1 else 0
  | .add t₁ t₂, v => t₁.coeff v + t₂.coeff v
  | .neg t, v => -t.coeff v
  | .zsmul c t, v => c * t.coeff v

/-- Integer constant offset (multiple of `1_M`) in the affine normal form of `DOMTerm n`. -/
def DOMTerm.const {n : Nat} : DOMTerm n → Int
  | .zero => 0
  | .one => 1
  | .var _ => 0
  | .add t₁ t₂ => t₁.const + t₂.const
  | .neg t => -t.const
  | .zsmul c t => c * t.const

/-- **Exact Affine Normal Form (`DOMTerm.eval_eq_affine`):**
In every `DOMModule R M`, every `DOMTerm n` evaluates identically to its affine normal form
`(∑_v coeff(v) • ρ(v)) + ofInt(const)`. -/
theorem DOMTerm.eval_eq_affine {α M : Type*} {R : DiscretelyOrderedRing α} (D : DOMModule R M)
    {n : Nat} (t : DOMTerm n) (ρ : Fin n → M) :
    t.eval D ρ = D.add (domSum D (List.finRange n)
      (fun v => D.smul (R.ofInt (t.coeff v)) (ρ v))) (D.ofInt t.const) := by
  induction t with
  | zero =>
      simp only [DOMTerm.eval, DOMTerm.coeff, DOMTerm.const, D.ofInt_zero, D.add_zero]
      exact (domSum_zero_of_forall D fun v _ => by simp [D.zero_smul]).symm
  | one =>
      simp only [DOMTerm.eval, DOMTerm.coeff, DOMTerm.const, D.ofInt_one]
      rw [domSum_zero_of_forall D fun v _ => by simp [D.zero_smul], D.zero_add]
  | var w =>
      simp only [DOMTerm.eval, DOMTerm.coeff, DOMTerm.const, D.ofInt_zero, D.add_zero]
      have hsingle := domSum_single_of_nodup D (List.nodup_finRange n) (List.mem_finRange w)
        (f := fun v => D.smul (R.ofInt (if w == v then (1 : Int) else 0)) (ρ v))
        fun v _ hne => by
          have hbf : (w == v) = false := decide_eq_false (fun h => hne h.symm)
          simp [hbf, D.zero_smul]
      rw [hsingle]
      have hbself : (w == w) = true := decide_eq_true rfl
      simp [hbself, D.one_smul]
  | add t₁ t₂ ih₁ ih₂ =>
      simp only [DOMTerm.eval, DOMTerm.coeff, DOMTerm.const, ih₁, ih₂, D.ofInt_add]
      have hsum : domSum D (List.finRange n)
          (fun v => D.smul (R.ofInt (t₁.coeff v + t₂.coeff v)) (ρ v)) =
          D.add (domSum D (List.finRange n) (fun v => D.smul (R.ofInt (t₁.coeff v)) (ρ v)))
            (domSum D (List.finRange n) (fun v => D.smul (R.ofInt (t₂.coeff v)) (ρ v))) := by
        rw [← domSum_add D]
        exact domSum_congr D fun v _ => by rw [R.ofInt_add, D.add_smul]
      rw [hsum]
      calc
        D.add (D.add (domSum D (List.finRange n) fun v => D.smul (R.ofInt (t₁.coeff v)) (ρ v))
              (D.ofInt t₁.const))
            (D.add (domSum D (List.finRange n) fun v => D.smul (R.ofInt (t₂.coeff v)) (ρ v))
              (D.ofInt t₂.const))
            = D.add (domSum D (List.finRange n) fun v => D.smul (R.ofInt (t₁.coeff v)) (ρ v))
                (D.add (D.ofInt t₁.const)
                  (D.add (domSum D (List.finRange n) fun v => D.smul (R.ofInt (t₂.coeff v)) (ρ v))
                    (D.ofInt t₂.const))) := D.add_assoc _ _ _
        _ = D.add (domSum D (List.finRange n) fun v => D.smul (R.ofInt (t₁.coeff v)) (ρ v))
                (D.add (domSum D (List.finRange n) fun v => D.smul (R.ofInt (t₂.coeff v)) (ρ v))
                  (D.add (D.ofInt t₁.const) (D.ofInt t₂.const))) := by
              rw [← D.add_assoc (D.ofInt t₁.const),
                D.add_comm (D.ofInt t₁.const), D.add_assoc]
        _ = D.add (D.add (domSum D (List.finRange n) fun v => D.smul (R.ofInt (t₁.coeff v)) (ρ v))
                  (domSum D (List.finRange n) fun v => D.smul (R.ofInt (t₂.coeff v)) (ρ v)))
                (D.add (D.ofInt t₁.const) (D.ofInt t₂.const)) := (D.add_assoc _ _ _).symm
  | neg t ih =>
      simp only [DOMTerm.eval, DOMTerm.coeff, DOMTerm.const, ih, D.neg_add, D.ofInt_neg]
      have hneg : domSum D (List.finRange n) (fun v => D.smul (R.ofInt (-t.coeff v)) (ρ v)) =
          D.neg (domSum D (List.finRange n) (fun v => D.smul (R.ofInt (t.coeff v)) (ρ v))) := by
        have h1 : domSum D (List.finRange n) (fun v => D.smul (R.ofInt (-t.coeff v)) (ρ v)) =
            D.smul (R.ofInt (-1)) (domSum D (List.finRange n)
              (fun v => D.smul (R.ofInt (t.coeff v)) (ρ v))) := by
          rw [domSum_smul_left D]
          exact domSum_congr D fun v _ => by
            rw [← D.mul_smul, ← R.ofInt_mul, Int.neg_one_mul]
        rw [h1, R.ofInt_neg, R.ofInt_one, D.neg_smul, D.one_smul]
      rw [hneg]
  | zsmul c t ih =>
      simp only [DOMTerm.eval, DOMTerm.coeff, DOMTerm.const, ih, D.smul_add, D.ofInt_mul]
      rw [domSum_smul_left D]
      congr 1
      exact domSum_congr D fun v _ => by rw [← D.mul_smul, ← R.ofInt_mul]

/-- A first-order atomic `DOM` inequality `lhs ≥ rhs` (`rhs ≤ lhs`) between `DOMTerm n`s. -/
structure DOMAtom (n : Nat) where
  -- Left-hand side module term (upper side of `≥`).
  lhs : DOMTerm n
  -- Right-hand side module term (lower side of `≥`).
  rhs : DOMTerm n
  deriving DecidableEq, Repr

/-- Semantic satisfaction of a `DOMAtom n` in `D : DOMModule R M`: `rhs.eval ≤ lhs.eval`. -/
def DOMAtom.holds {α M : Type*} {R : DiscretelyOrderedRing α} (D : DOMModule R M)
    {n : Nat} (a : DOMAtom n) (ρ : Fin n → M) : Prop :=
  D.le (a.rhs.eval D ρ) (a.lhs.eval D ρ)

/-- Canonical `CPLineq n` form of a `DOMAtom n`:
`∑_v (lhs.coeff v - rhs.coeff v) • x_v ≥ rhs.const - lhs.const`. -/
def DOMAtom.toCPLineq {n : Nat} (a : DOMAtom n) : CPLineq n where
  coeffs := fun v => a.lhs.coeff v - a.rhs.coeff v
  rhs := a.rhs.const - a.lhs.const

/-- **Semantic Equivalence of Atomic `DOM` Inequalities and `CPLineq` (`DOMAtom.holds_iff_cpLineq`):**
For EVERY `DOMModule R M` and EVERY assignment `ρ : Fin n → M` (not necessarily Boolean),
`a.holds D ρ ↔ cpLineqEvalDOM D a.toCPLineq ρ`. -/
theorem DOMAtom.holds_iff_cpLineq {α M : Type*} {R : DiscretelyOrderedRing α} (D : DOMModule R M)
    {n : Nat} (a : DOMAtom n) (ρ : Fin n → M) :
    a.holds D ρ ↔ cpLineqEvalDOM D a.toCPLineq ρ := by
  dsimp only [DOMAtom.holds, cpLineqEvalDOM, cpLineqLhsDOM, DOMAtom.toCPLineq]
  rw [a.rhs.eval_eq_affine D ρ, a.lhs.eval_eq_affine D ρ]
  let sL := domSum D (List.finRange n) (fun v => D.smul (R.ofInt (a.lhs.coeff v)) (ρ v))
  let sR := domSum D (List.finRange n) (fun v => D.smul (R.ofInt (a.rhs.coeff v)) (ρ v))
  have hsDiff : domSum D (List.finRange n)
      (fun v => D.smul (R.ofInt (a.lhs.coeff v - a.rhs.coeff v)) (ρ v)) =
      D.add sL (D.neg sR) := by
    have hneg : D.neg sR = domSum D (List.finRange n)
        (fun v => D.smul (R.ofInt (-a.rhs.coeff v)) (ρ v)) := by
      have h1 : domSum D (List.finRange n) (fun v => D.smul (R.ofInt (-a.rhs.coeff v)) (ρ v)) =
          D.smul (R.ofInt (-1)) sR := by
        rw [domSum_smul_left D]
        exact domSum_congr D fun v _ => by
          rw [← D.mul_smul, ← R.ofInt_mul, Int.neg_one_mul]
      rw [h1, R.ofInt_neg, R.ofInt_one, D.neg_smul, D.one_smul]
    rw [hneg, ← domSum_add D]
    exact domSum_congr D fun v _ => by
      rw [Int.sub_eq_add_neg, R.ofInt_add, D.add_smul]
  rw [hsDiff, Int.sub_eq_add_neg, D.ofInt_add, D.ofInt_neg]
  change D.le (D.add sR (D.ofInt a.rhs.const)) (D.add sL (D.ofInt a.lhs.const)) ↔
    D.le (D.add (D.ofInt a.rhs.const) (D.neg (D.ofInt a.lhs.const))) (D.add sL (D.neg sR))
  constructor
  · intro h
    have h1 := D.add_le_add_right h (D.add (D.neg sR) (D.neg (D.ofInt a.lhs.const)))
    have hl : D.add (D.add sR (D.ofInt a.rhs.const))
        (D.add (D.neg sR) (D.neg (D.ofInt a.lhs.const))) =
        D.add (D.ofInt a.rhs.const) (D.neg (D.ofInt a.lhs.const)) := by
      calc
        D.add (D.add sR (D.ofInt a.rhs.const)) (D.add (D.neg sR) (D.neg (D.ofInt a.lhs.const)))
            = D.add sR (D.add (D.ofInt a.rhs.const)
                (D.add (D.neg sR) (D.neg (D.ofInt a.lhs.const)))) := D.add_assoc _ _ _
        _ = D.add sR (D.add (D.neg sR)
                (D.add (D.ofInt a.rhs.const) (D.neg (D.ofInt a.lhs.const)))) := by
              rw [← D.add_assoc (D.ofInt a.rhs.const), D.add_comm (D.ofInt a.rhs.const),
                D.add_assoc]
        _ = D.add (D.add sR (D.neg sR))
                (D.add (D.ofInt a.rhs.const) (D.neg (D.ofInt a.lhs.const))) := (D.add_assoc _ _ _).symm
        _ = D.add (D.ofInt a.rhs.const) (D.neg (D.ofInt a.lhs.const)) := by
              rw [D.add_neg_cancel, D.zero_add]
    have hr : D.add (D.add sL (D.ofInt a.lhs.const))
        (D.add (D.neg sR) (D.neg (D.ofInt a.lhs.const))) =
        D.add sL (D.neg sR) := by
      calc
        D.add (D.add sL (D.ofInt a.lhs.const)) (D.add (D.neg sR) (D.neg (D.ofInt a.lhs.const)))
            = D.add sL (D.add (D.ofInt a.lhs.const)
                (D.add (D.neg (D.ofInt a.lhs.const)) (D.neg sR))) := by
              rw [D.add_assoc, D.add_comm (D.neg sR)]
        _ = D.add sL (D.add (D.add (D.ofInt a.lhs.const) (D.neg (D.ofInt a.lhs.const)))
                (D.neg sR)) := by rw [← D.add_assoc (D.ofInt a.lhs.const)]
        _ = D.add sL (D.neg sR) := by rw [D.add_neg_cancel, D.zero_add]
    rwa [hl, hr] at h1
  · intro h
    have h1 := D.add_le_add_right h (D.add sR (D.ofInt a.lhs.const))
    have hl : D.add (D.add (D.ofInt a.rhs.const) (D.neg (D.ofInt a.lhs.const)))
        (D.add sR (D.ofInt a.lhs.const)) =
        D.add sR (D.ofInt a.rhs.const) := by
      calc
        D.add (D.add (D.ofInt a.rhs.const) (D.neg (D.ofInt a.lhs.const)))
            (D.add sR (D.ofInt a.lhs.const))
            = D.add (D.ofInt a.rhs.const) (D.add (D.neg (D.ofInt a.lhs.const))
                (D.add (D.ofInt a.lhs.const) sR)) := by
              rw [D.add_assoc, D.add_comm sR]
        _ = D.add (D.ofInt a.rhs.const)
                (D.add (D.add (D.neg (D.ofInt a.lhs.const)) (D.ofInt a.lhs.const)) sR) := by
              rw [← D.add_assoc (D.neg (D.ofInt a.lhs.const))]
        _ = D.add sR (D.ofInt a.rhs.const) := by
              rw [D.neg_add_cancel, D.zero_add, D.add_comm]
    have hr : D.add (D.add sL (D.neg sR)) (D.add sR (D.ofInt a.lhs.const)) =
        D.add sL (D.ofInt a.lhs.const) := by
      calc
        D.add (D.add sL (D.neg sR)) (D.add sR (D.ofInt a.lhs.const))
            = D.add sL (D.add (D.add (D.neg sR) sR) (D.ofInt a.lhs.const)) := by
              rw [D.add_assoc, ← D.add_assoc (D.neg sR)]
        _ = D.add sL (D.ofInt a.lhs.const) := by rw [D.neg_add_cancel, D.zero_add]
    rwa [hl, hr] at h1

/-- First-order `DOM-Seq` derivation steps over Boolean-bounded module variables `x_0, …, x_{n-1}`.
Extends raw `CPStep` with algebraic `DOMTerm` identity rewrites (`termRewrite`) and RHS weakening
(`weakenRhs`). -/
inductive DOMStep (n : Nat) where
  | boolLower (v : Fin n)
  | boolUpper (v : Fin n)
  | clauseAx (c : Clause n)
  | add (i j : Nat)
  | scale (k : Nat) (i : Nat)
  | divRound (d : Nat) (i : Nat)
  | termRewrite (a : DOMAtom n) (i : Nat)
  | weakenRhs (delta : Nat) (i : Nat)
  deriving DecidableEq, Repr

/-- Compute the canonical `CPLineq n` derived by a `DOMStep n`. -/
def DOMStep.ineq {n : Nat} (prev : List (CPLineq n)) : DOMStep n → CPLineq n
  | .boolLower v => ⟨fun w => if w == v then 1 else 0, 0⟩
  | .boolUpper v => ⟨fun w => if w == v then -1 else 0, -1⟩
  | .clauseAx c => clauseToCPLineq c
  | .add i j => (prev.getD i (.zero n)).add (prev.getD j (.zero n))
  | .scale k i => (prev.getD i (.zero n)).scale k
  | .divRound d i => (prev.getD i (.zero n)).div d
  | .termRewrite a _ => a.toCPLineq
  | .weakenRhs delta i =>
      let l := prev.getD i (.zero n)
      ⟨l.coeffs, l.rhs - (delta : Int)⟩

/-- Validity checker for a single `DOMStep n` against `cnf` and previously derived lines `prev`. -/
def DOMStep.isValid {n : Nat} (cnf : CNF n) (prev : List (CPLineq n)) : DOMStep n → Bool
  | .boolLower _ => true
  | .boolUpper _ => true
  | .clauseAx c => decide (c ∈ cnf)
  | .add i j => decide (i < prev.length) && decide (j < prev.length)
  | .scale _ i => decide (i < prev.length)
  | .divRound d i =>
      decide (i < prev.length) && decide (0 < d) &&
      (List.finRange n).all (fun v => (prev.getD i (.zero n)).coeffs v % (d : Int) == 0)
  | .termRewrite a i =>
      let l := prev.getD i (.zero n)
      let l' := a.toCPLineq
      decide (i < prev.length) &&
      (List.finRange n).all (fun v => l'.coeffs v == l.coeffs v) &&
      (l'.rhs == l.rhs)
  | .weakenRhs delta i =>
      decide (i < prev.length) && (decide (delta = 0) || decide (0 < n))

/-- Execute a list of `DOMStep`s, accumulating all derived linear inequalities. -/
def domRun {n : Nat} (prev : List (CPLineq n)) : List (DOMStep n) → List (CPLineq n)
  | [] => prev
  | s :: ss => domRun (prev ++ [s.ineq prev]) ss

/-- Check sequential validity of a list of `DOMStep`s against `cnf` and `prev`. -/
def domStepsValid {n : Nat} (cnf : CNF n) (prev : List (CPLineq n)) : List (DOMStep n) → Bool
  | [] => true
  | s :: ss => s.isValid cnf prev && domStepsValid cnf (prev ++ [s.ineq prev]) ss

/-- Length of `domRun prev ss` equals `prev.length + ss.length`. -/
theorem domRun_length {n : Nat} (prev : List (CPLineq n)) (ss : List (DOMStep n)) :
    (domRun prev ss).length = prev.length + ss.length := by
  induction ss generalizing prev with
  | nil => exact (Nat.add_zero _).symm
  | cons s ss ih =>
      rw [domRun, ih, List.length_append, List.length_singleton, List.length_cons]
      omega

/-- A `DOM` refutation (`DOM-Seq` derivation of `0 ≥ 1`) of a propositional CNF `cnf`. -/
structure DOMProof {n : Nat} (cnf : CNF n) where
  -- Sequence of first-order `DOM` linear-inequality derivation steps.
  steps : List (DOMStep n)
  -- Every step is locally valid with respect to `cnf` and preceding lines.
  valid : domStepsValid cnf [] steps = true
  -- The derivation contains at least one line.
  nonempty : steps ≠ []
  -- The final derived inequality is a syntactic contradiction `0 ≥ b` with `b ≥ 1`.
  last_contra : ((domRun [] steps).getD (steps.length - 1) (.zero n)).isContradiction = true

/-- Number of lines in a `DOMProof`. -/
def DOMProof.size {n : Nat} {cnf : CNF n} (π : DOMProof cnf) : Nat :=
  π.steps.length

/-- Line derived at step `j` of a `DOMProof`. -/
def domLine {n : Nat} {cnf : CNF n} (π : DOMProof cnf) (j : Nat) : CPLineq n :=
  (domRun [] π.steps).getD j (.zero n)

/-- Bounded-coefficient `DOM*` predicate: every coefficient of every derived line lies in
`[-M, M]`. -/
def DOMStarBound {n : Nat} {cnf : CNF n} (π : DOMProof cnf) (M : Nat) : Prop :=
  ∀ j, j < π.steps.length → ∀ v, -(M : Int) ≤ (domLine π j).coeffs v ∧ (domLine π j).coeffs v ≤ M

/-- Derived 3-step `DOM` macro for a non-negative linear combination `k₁ • L_i + k₂ • L_j` at base
index `base`. -/
def domLinCombSteps {n : Nat} (k₁ k₂ i j base : Nat) : List (DOMStep n) :=
  [.scale k₁ i, .scale k₂ j, .add base (base + 1)]

/-! ## Section 2: Linear-Size Translation `DOM → CP`, `DOM* → CP*`, Completeness, & Sentences -/

/-- Compile one `DOMStep n` using an index map `idxMap : List Nat` mapping each `DOM` line index
to its line index in the target `CP` derivation. -/
def compileDOMStep {n : Nat} (idxMap : List Nat) (cpLen : Nat) : DOMStep n → List (CPStep n)
  | .boolLower v => [.axiomNonneg v]
  | .boolUpper v => [.axiomUpper v]
  | .clauseAx c => [.axiomClause c]
  | .add i j => [.add (idxMap.getD i 0) (idxMap.getD j 0)]
  | .scale k i => [.scale k (idxMap.getD i 0)]
  | .divRound d i => [.div d (idxMap.getD i 0)]
  | .termRewrite _ i => [.scale 1 (idxMap.getD i 0)]
  | .weakenRhs delta i =>
      if delta = 0 then
        [.scale 1 (idxMap.getD i 0)]
      else if hn : 0 < n then
        let v0 : Fin n := ⟨0, hn⟩
        [ .axiomNonneg v0,
          .axiomUpper v0,
          .add cpLen (cpLen + 1),
          .scale delta (cpLen + 2),
          .add (idxMap.getD i 0) (cpLen + 3) ]
      else
        [.scale 1 (idxMap.getD i 0)]

/-- Length of `compileDOMStep` is always between `1` and `5`. -/
theorem compileDOMStep_length_bounds {n : Nat} (idxMap : List Nat) (cpLen : Nat) (s : DOMStep n) :
    1 ≤ (compileDOMStep idxMap cpLen s).length ∧ (compileDOMStep idxMap cpLen s).length ≤ 5 := by
  cases s with
  | weakenRhs delta i =>
      dsimp only [compileDOMStep]
      split_ifs <;> simp
  | _ => simp [compileDOMStep]

private def compileDOMStepsAux {n : Nat} (idxMap : List Nat) (cpLen : Nat) :
    List (DOMStep n) → List (CPStep n) × List Nat
  | [] => ([], idxMap)
  | s :: ss =>
      let emitted := compileDOMStep idxMap cpLen s
      let newIdx := cpLen + emitted.length - 1
      let (rest, finalMap) := compileDOMStepsAux (idxMap ++ [newIdx]) (cpLen + emitted.length) ss
      (emitted ++ rest, finalMap)

private theorem cpLineq_ext {n : Nat} {l₁ l₂ : CPLineq n}
    (hc : ∀ v : Fin n, l₁.coeffs v = l₂.coeffs v) (hr : l₁.rhs = l₂.rhs) : l₁ = l₂ := by
  cases l₁; cases l₂
  simp only [CPLineq.mk.injEq]
  exact ⟨funext hc, hr⟩

private theorem cpLineq_scale_one {n : Nat} (l : CPLineq n) : l.scale 1 = l := by
  apply cpLineq_ext
  · intro v; change (1 : Int) * l.coeffs v = l.coeffs v; ring
  · change (1 : Int) * l.rhs = l.rhs; ring

private theorem list_getD_append_last {α : Type*} (xs : List α) (x : α) (d : α) :
    (xs ++ [x]).getD xs.length d = x := by
  simp only [List.getD_eq_getElem?_getD,
    List.getElem?_append_right (Nat.le_refl xs.length), Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some]

private theorem list_getD_append_left {α : Type*} (xs ys : List α) {i : Nat}
    (hi : i < xs.length) (d : α) :
    (xs ++ ys).getD i d = xs.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem compileDOMStep_spec {n : Nat} (cnf : CNF n)
    (domPrev : List (CPLineq n)) (cpPrev : List (CPLineq n)) (idxMap : List Nat)
    (_hLen : idxMap.length = domPrev.length)
    (hMap : ∀ i < domPrev.length,
      idxMap.getD i 0 < cpPrev.length ∧
      cpPrev.getD (idxMap.getD i 0) (.zero n) = domPrev.getD i (.zero n))
    (s : DOMStep n) (hval : s.isValid cnf domPrev = true) :
    let emitted := compileDOMStep idxMap cpPrev.length s
    let cpNext := cpRun cpPrev emitted
    cpStepsValid cnf cpPrev emitted = true ∧
    cpNext.getD (cpPrev.length + emitted.length - 1) (.zero n) = s.ineq domPrev ∧
    (∀ M : Nat,
      (∀ v, -(M : Int) ≤ (s.ineq domPrev).coeffs v ∧ (s.ineq domPrev).coeffs v ≤ M) →
      ∀ j, cpPrev.length ≤ j → j < cpNext.length →
        ∀ v, -((max M 1 : Nat) : Int) ≤ (cpNext.getD j (.zero n)).coeffs v ∧
             (cpNext.getD j (.zero n)).coeffs v ≤ ((max M 1 : Nat) : Int)) := by
  have hsingle : ∀ (st : CPStep n),
      st.isValid cnf cpPrev = true →
      st.ineq cpPrev = s.ineq domPrev →
      cpStepsValid cnf cpPrev [st] = true ∧
      (cpRun cpPrev [st]).getD (cpPrev.length + ([st] : List (CPStep n)).length - 1) (.zero n) =
        s.ineq domPrev ∧
      (∀ M : Nat,
        (∀ v, -(M : Int) ≤ (s.ineq domPrev).coeffs v ∧ (s.ineq domPrev).coeffs v ≤ M) →
        ∀ j, cpPrev.length ≤ j → j < (cpRun cpPrev [st]).length →
          ∀ v, -((max M 1 : Nat) : Int) ≤ ((cpRun cpPrev [st]).getD j (.zero n)).coeffs v ∧
               ((cpRun cpPrev [st]).getD j (.zero n)).coeffs v ≤ ((max M 1 : Nat) : Int)) := by
    intro st hst heq
    refine ⟨by simp [cpStepsValid, hst], ?_, ?_⟩
    · simp only [cpRun, List.length_singleton, Nat.add_sub_cancel, list_getD_append_last, heq]
    · intro M hM j hj1 hj2 v
      rw [cpRun_length, List.length_singleton] at hj2
      have hj : j = cpPrev.length := by omega
      subst hj
      simp only [cpRun, list_getD_append_last, heq]
      have hv := hM v
      have hleM : (M : Int) ≤ ((max M 1 : Nat) : Int) := by
        exact_mod_cast Nat.le_max_left M 1
      omega
  cases s with
  | boolLower v =>
      exact hsingle (.axiomNonneg v) rfl rfl
  | boolUpper v =>
      exact hsingle (.axiomUpper v) rfl rfl
  | clauseAx c =>
      exact hsingle (.axiomClause c) hval rfl
  | add i j =>
      simp only [DOMStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hval
      obtain ⟨hi_lt, hi_eq⟩ := hMap i hval.1
      obtain ⟨hj_lt, hj_eq⟩ := hMap j hval.2
      apply hsingle (.add (idxMap.getD i 0) (idxMap.getD j 0))
      · simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hi_lt, hj_lt⟩
      · simp only [CPStep.ineq, DOMStep.ineq, hi_eq, hj_eq]
  | scale k i =>
      have hi : i < domPrev.length := of_decide_eq_true hval
      obtain ⟨hi_lt, hi_eq⟩ := hMap i hi
      apply hsingle (.scale k (idxMap.getD i 0))
      · simp only [CPStep.isValid, decide_eq_true_eq]
        exact hi_lt
      · simp only [CPStep.ineq, DOMStep.ineq, hi_eq]
  | divRound d i =>
      simp only [DOMStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        beq_iff_eq] at hval
      obtain ⟨hi_lt, hi_eq⟩ := hMap i hval.1.1
      apply hsingle (.div d (idxMap.getD i 0))
      · simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
          beq_iff_eq, hi_eq]
        exact ⟨⟨hi_lt, hval.1.2⟩, hval.2⟩
      · simp only [CPStep.ineq, DOMStep.ineq, hi_eq]
  | termRewrite a i =>
      simp only [DOMStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        beq_iff_eq] at hval
      obtain ⟨hi_lt, hi_eq⟩ := hMap i hval.1.1
      apply hsingle (.scale 1 (idxMap.getD i 0))
      · simp only [CPStep.isValid, decide_eq_true_eq]
        exact hi_lt
      · simp only [CPStep.ineq, DOMStep.ineq, hi_eq, cpLineq_scale_one]
        apply cpLineq_ext
        · intro v; exact (hval.1.2 v (List.mem_finRange v)).symm
        · exact hval.2.symm
  | weakenRhs delta i =>
      simp only [DOMStep.isValid, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hval
      obtain ⟨hi_lt, hi_eq⟩ := hMap i hval.1
      by_cases hdel : delta = 0
      · subst hdel
        have hem : compileDOMStep (n := n) idxMap cpPrev.length (.weakenRhs 0 i) =
            [.scale 1 (idxMap.getD i 0)] := by
          simp [compileDOMStep]
        rw [hem]
        apply hsingle (.scale 1 (idxMap.getD i 0))
        · simp only [CPStep.isValid, decide_eq_true_eq]
          exact hi_lt
        · simp only [CPStep.ineq, DOMStep.ineq, hi_eq, cpLineq_scale_one]
          apply cpLineq_ext
          · intro v; rfl
          · simp
      · have hn : 0 < n := by
          rcases hval.2 with h0 | hn
          · exact absurd h0 hdel
          · exact hn
        have hem : compileDOMStep idxMap cpPrev.length (.weakenRhs delta i) =
            [ .axiomNonneg ⟨0, hn⟩,
              .axiomUpper ⟨0, hn⟩,
              .add cpPrev.length (cpPrev.length + 1),
              .scale delta (cpPrev.length + 2),
              .add (idxMap.getD i 0) (cpPrev.length + 3) ] := by
          simp [compileDOMStep, hdel, hn]
        rw [hem]
        let v0 : Fin n := ⟨0, hn⟩
        let L0 : CPLineq n := ⟨fun w => if w == v0 then 1 else 0, 0⟩
        let L1 : CPLineq n := ⟨fun w => if w == v0 then -1 else 0, -1⟩
        let L2 : CPLineq n := L0.add L1
        let L3 : CPLineq n := L2.scale delta
        let L4 : CPLineq n := (domPrev.getD i (.zero n)).add L3
        have hL2 : L2 = ⟨fun _ => 0, -1⟩ := by
          apply cpLineq_ext
          · intro w; dsimp only [L2, L0, L1, CPLineq.add]; split_ifs <;> ring
          · dsimp only [L2, L0, L1, CPLineq.add]; ring
        have hL3 : L3 = ⟨fun _ => 0, -(delta : Int)⟩ := by
          rw [show L3 = L2.scale delta from rfl, hL2]
          apply cpLineq_ext
          · intro w; simp [CPLineq.scale]
          · simp [CPLineq.scale]
        have hL4 : L4 = DOMStep.ineq domPrev (.weakenRhs delta i) := by
          rw [show L4 = (domPrev.getD i (.zero n)).add L3 from rfl, hL3]
          apply cpLineq_ext
          · intro w; simp [CPLineq.add, DOMStep.ineq]
          · simp [CPLineq.add, DOMStep.ineq, Int.sub_eq_add_neg]
        let p1 := cpPrev ++ [L0]
        let p2 := p1 ++ [L1]
        let p3 := p2 ++ [L2]
        let p4 := p3 ++ [L3]
        let p5 := p4 ++ [L4]
        have hp1_len : p1.length = cpPrev.length + 1 := by simp [p1]
        have hp2_len : p2.length = cpPrev.length + 2 := by simp [p2, hp1_len]
        have hp3_len : p3.length = cpPrev.length + 3 := by simp [p3, hp2_len]
        have hp4_len : p4.length = cpPrev.length + 4 := by simp [p4, hp3_len]
        have hp5_len : p5.length = cpPrev.length + 5 := by simp [p5, hp4_len]
        have hp2_0 : p2.getD cpPrev.length (.zero n) = L0 := by
          rw [show p2 = p1 ++ [L1] from rfl,
            list_getD_append_left p1 [L1] (by omega), list_getD_append_last]
        have hp2_1 : p2.getD (cpPrev.length + 1) (.zero n) = L1 := by
          rw [show p2 = p1 ++ [L1] from rfl, ← hp1_len, list_getD_append_last]
        have hp3_2 : p3.getD (cpPrev.length + 2) (.zero n) = L2 := by
          rw [show p3 = p2 ++ [L2] from rfl, ← hp2_len, list_getD_append_last]
        have hp4_i : p4.getD (idxMap.getD i 0) (.zero n) = domPrev.getD i (.zero n) := by
          rw [show p4 = p3 ++ [L3] from rfl, list_getD_append_left p3 [L3] (by omega),
            show p3 = p2 ++ [L2] from rfl, list_getD_append_left p2 [L2] (by omega),
            show p2 = p1 ++ [L1] from rfl, list_getD_append_left p1 [L1] (by omega),
            show p1 = cpPrev ++ [L0] from rfl, list_getD_append_left cpPrev [L0] hi_lt, hi_eq]
        have hp4_3 : p4.getD (cpPrev.length + 3) (.zero n) = L3 := by
          rw [show p4 = p3 ++ [L3] from rfl, ← hp3_len, list_getD_append_last]
        have hrun : cpRun cpPrev
            [ .axiomNonneg v0, .axiomUpper v0, .add cpPrev.length (cpPrev.length + 1),
              .scale delta (cpPrev.length + 2), .add (idxMap.getD i 0) (cpPrev.length + 3) ] =
            p5 := by
          simp only [cpRun, CPStep.ineq]
          change cpRun p1 [.axiomUpper v0, .add cpPrev.length (cpPrev.length + 1),
            .scale delta (cpPrev.length + 2), .add (idxMap.getD i 0) (cpPrev.length + 3)] = p5
          simp only [cpRun, CPStep.ineq]
          change cpRun p2 [.add cpPrev.length (cpPrev.length + 1),
            .scale delta (cpPrev.length + 2), .add (idxMap.getD i 0) (cpPrev.length + 3)] = p5
          simp only [cpRun, CPStep.ineq, hp2_0, hp2_1]
          change cpRun p3 [.scale delta (cpPrev.length + 2),
            .add (idxMap.getD i 0) (cpPrev.length + 3)] = p5
          simp only [cpRun, CPStep.ineq, hp3_2]
          change cpRun p4 [.add (idxMap.getD i 0) (cpPrev.length + 3)] = p5
          simp only [cpRun, CPStep.ineq, hp4_i, hp4_3]
          rfl
        have hval5 : cpStepsValid cnf cpPrev
            [ .axiomNonneg v0, .axiomUpper v0, .add cpPrev.length (cpPrev.length + 1),
              .scale delta (cpPrev.length + 2), .add (idxMap.getD i 0) (cpPrev.length + 3) ] =
            true := by
          rw [cpStepsValid, show (CPStep.axiomNonneg v0).isValid cnf cpPrev = true from rfl,
            Bool.true_and]
          change cpStepsValid cnf p1 [.axiomUpper v0, .add cpPrev.length (cpPrev.length + 1),
            .scale delta (cpPrev.length + 2), .add (idxMap.getD i 0) (cpPrev.length + 3)] = true
          rw [cpStepsValid, show (CPStep.axiomUpper v0).isValid cnf p1 = true from rfl,
            Bool.true_and]
          change cpStepsValid cnf p2 [.add cpPrev.length (cpPrev.length + 1),
            .scale delta (cpPrev.length + 2), .add (idxMap.getD i 0) (cpPrev.length + 3)] = true
          rw [cpStepsValid]
          have hv2 : (CPStep.add cpPrev.length (cpPrev.length + 1)).isValid cnf p2 = true := by
            simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq, hp2_len]; omega
          have hi2 : (CPStep.add cpPrev.length (cpPrev.length + 1)).ineq p2 = L2 := by
            simp only [CPStep.ineq, hp2_0, hp2_1]; rfl
          rw [hv2, hi2, Bool.true_and]
          change cpStepsValid cnf p3 [.scale delta (cpPrev.length + 2),
            .add (idxMap.getD i 0) (cpPrev.length + 3)] = true
          rw [cpStepsValid]
          have hv3 : (CPStep.scale delta (cpPrev.length + 2)).isValid cnf p3 = true := by
            simp only [CPStep.isValid, decide_eq_true_eq, hp3_len]; omega
          have hi3 : (CPStep.scale delta (cpPrev.length + 2)).ineq p3 = L3 := by
            simp only [CPStep.ineq, hp3_2]; rfl
          rw [hv3, hi3, Bool.true_and]
          change cpStepsValid cnf p4 [.add (idxMap.getD i 0) (cpPrev.length + 3)] = true
          rw [cpStepsValid]
          have hv4 : (CPStep.add (idxMap.getD i 0) (cpPrev.length + 3)).isValid cnf p4 = true := by
            simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq, hp4_len]; omega
          rw [hv4, Bool.true_and]; rfl
        refine ⟨hval5, ?_, ?_⟩
        · rw [hrun]
          have hidx : cpPrev.length + 5 - 1 = p4.length := by omega
          simp only [List.length_cons, List.length_nil]
          rw [hidx, show p5 = p4 ++ [L4] from rfl, list_getD_append_last, hL4]
        · intro M hM j hj1 hj2 w
          rw [hrun] at hj2 ⊢
          rw [hp5_len] at hj2
          have hle1 : (1 : Int) ≤ ((max M 1 : Nat) : Int) := by
            exact_mod_cast Nat.le_max_right M 1
          have hleM : (M : Int) ≤ ((max M 1 : Nat) : Int) := by
            exact_mod_cast Nat.le_max_left M 1
          have hL2c : L2.coeffs w = 0 := by rw [hL2]
          have hL3c : L3.coeffs w = 0 := by rw [hL3]
          have hcases : j = cpPrev.length ∨ j = cpPrev.length + 1 ∨ j = cpPrev.length + 2 ∨
              j = cpPrev.length + 3 ∨ j = cpPrev.length + 4 := by omega
          rcases hcases with rfl | rfl | rfl | rfl | rfl
          · have hget : p5.getD cpPrev.length (.zero n) = L0 := by
              rw [show p5 = p4 ++ [L4] from rfl, list_getD_append_left p4 [L4] (by omega),
                show p4 = p3 ++ [L3] from rfl, list_getD_append_left p3 [L3] (by omega),
                show p3 = p2 ++ [L2] from rfl, list_getD_append_left p2 [L2] (by omega), hp2_0]
            rw [hget]; dsimp only [L0]; split_ifs <;> omega
          · have hget : p5.getD (cpPrev.length + 1) (.zero n) = L1 := by
              rw [show p5 = p4 ++ [L4] from rfl, list_getD_append_left p4 [L4] (by omega),
                show p4 = p3 ++ [L3] from rfl, list_getD_append_left p3 [L3] (by omega),
                show p3 = p2 ++ [L2] from rfl, list_getD_append_left p2 [L2] (by omega), hp2_1]
            rw [hget]; dsimp only [L1]; split_ifs <;> omega
          · have hget : p5.getD (cpPrev.length + 2) (.zero n) = L2 := by
              rw [show p5 = p4 ++ [L4] from rfl, list_getD_append_left p4 [L4] (by omega),
                show p4 = p3 ++ [L3] from rfl, list_getD_append_left p3 [L3] (by omega), hp3_2]
            rw [hget, hL2c]; omega
          · have hget : p5.getD (cpPrev.length + 3) (.zero n) = L3 := by
              rw [show p5 = p4 ++ [L4] from rfl, list_getD_append_left p4 [L4] (by omega), hp4_3]
            rw [hget, hL3c]; omega
          · have hget : p5.getD (cpPrev.length + 4) (.zero n) = L4 := by
              rw [show p5 = p4 ++ [L4] from rfl, ← hp4_len, list_getD_append_last]
            rw [hget, hL4]
            have hw := hM w
            omega

private theorem compileDOMStepsAux_spec {n : Nat} (cnf : CNF n) (ss : List (DOMStep n)) :
    ∀ (domPrev cpPrev : List (CPLineq n)) (idxMap : List Nat),
      idxMap.length = domPrev.length →
      (∀ i < domPrev.length,
        idxMap.getD i 0 < cpPrev.length ∧
        cpPrev.getD (idxMap.getD i 0) (.zero n) = domPrev.getD i (.zero n)) →
      domStepsValid cnf domPrev ss = true →
      let res := compileDOMStepsAux idxMap cpPrev.length ss
      let cpFinal := cpRun cpPrev res.1
      let domFinal := domRun domPrev ss
      res.1.length ≤ 5 * ss.length ∧
      (ss ≠ [] → 1 ≤ res.1.length) ∧
      cpStepsValid cnf cpPrev res.1 = true ∧
      res.2.length = domFinal.length ∧
      (∀ i < domFinal.length,
        res.2.getD i 0 < cpFinal.length ∧
        cpFinal.getD (res.2.getD i 0) (.zero n) = domFinal.getD i (.zero n)) ∧
      (ss ≠ [] →
        cpFinal.getD (cpFinal.length - 1) (.zero n) = domFinal.getD (domFinal.length - 1) (.zero n)) ∧
      (∀ M : Nat,
        (∀ i, domPrev.length ≤ i → i < domFinal.length →
          ∀ v, -(M : Int) ≤ (domFinal.getD i (.zero n)).coeffs v ∧
               (domFinal.getD i (.zero n)).coeffs v ≤ M) →
        ∀ j, cpPrev.length ≤ j → j < cpFinal.length →
          ∀ v, -((max M 1 : Nat) : Int) ≤ (cpFinal.getD j (.zero n)).coeffs v ∧
               (cpFinal.getD j (.zero n)).coeffs v ≤ ((max M 1 : Nat) : Int)) := by
  induction ss with
  | nil =>
      intro domPrev cpPrev idxMap hLen hMap _
      refine ⟨by simp [compileDOMStepsAux], fun h => absurd rfl h,
        by simp [compileDOMStepsAux, cpStepsValid], hLen, hMap,
        fun h => absurd rfl h, fun _ _ j hj1 hj2 => by
          simp only [compileDOMStepsAux, cpRun] at hj2; omega⟩
  | cons s ss ih =>
      intro domPrev cpPrev idxMap hLen hMap hval
      simp only [domStepsValid, Bool.and_eq_true] at hval
      let emitted := compileDOMStep idxMap cpPrev.length s
      let cpMid := cpRun cpPrev emitted
      let domMid := domPrev ++ [s.ineq domPrev]
      let newIdx := cpPrev.length + emitted.length - 1
      let idxMapMid := idxMap ++ [newIdx]
      have hEmBounds := compileDOMStep_length_bounds idxMap cpPrev.length s
      have hEm1 : 1 ≤ emitted.length := hEmBounds.1
      have hEm5 : emitted.length ≤ 5 := hEmBounds.2
      have hMidLen : cpMid.length = cpPrev.length + emitted.length := cpRun_length cpPrev emitted
      obtain ⟨hEmVal, hEmEq, hEmBound⟩ :=
        compileDOMStep_spec cnf domPrev cpPrev idxMap hLen hMap s hval.1
      have hLenMid : idxMapMid.length = domMid.length := by
        simp [idxMapMid, domMid, hLen]
      have hMapMid : ∀ i < domMid.length,
          idxMapMid.getD i 0 < cpMid.length ∧
          cpMid.getD (idxMapMid.getD i 0) (.zero n) = domMid.getD i (.zero n) := by
        intro i hi
        simp only [domMid, List.length_append, List.length_singleton] at hi
        by_cases hlt : i < domPrev.length
        · have hidx_eq : idxMapMid.getD i 0 = idxMap.getD i 0 :=
            list_getD_append_left idxMap [newIdx] (by omega) 0
          have hdom_eq : domMid.getD i (.zero n) = domPrev.getD i (.zero n) :=
            list_getD_append_left domPrev [s.ineq domPrev] hlt (.zero n)
          obtain ⟨h1, h2⟩ := hMap i hlt
          rw [hidx_eq, hdom_eq]
          exact ⟨by omega, by rw [cpRun_prefix_getD cpPrev emitted h1, h2]⟩
        · have heq : i = domPrev.length := by omega
          subst heq
          have hidx_eq : idxMapMid.getD domPrev.length 0 = newIdx := by
            rw [show idxMapMid = idxMap ++ [newIdx] from rfl, ← hLen, list_getD_append_last]
          have hdom_eq : domMid.getD domPrev.length (.zero n) = s.ineq domPrev :=
            list_getD_append_last domPrev (s.ineq domPrev) (.zero n)
          rw [hidx_eq, hdom_eq]
          have hnew_lt : newIdx < cpMid.length := by dsimp only [newIdx]; omega
          exact ⟨hnew_lt, hEmEq⟩
      have hIH := ih domMid cpMid idxMapMid hLenMid hMapMid hval.2
      simp only [compileDOMStepsAux]
      have hRecEq : compileDOMStepsAux idxMapMid cpMid.length ss =
          compileDOMStepsAux idxMapMid (cpPrev.length + emitted.length) ss := by
        rw [hMidLen]
      rw [hRecEq] at hIH
      rcases hIH with ⟨hLenRest, hPosRest, hValRest, hMapLenRest, hMapRest, hLastRest, hBndRest⟩
      have hRunEq : cpRun cpPrev (emitted ++ (compileDOMStepsAux idxMapMid
          (cpPrev.length + emitted.length) ss).1) =
          cpRun cpMid (compileDOMStepsAux idxMapMid (cpPrev.length + emitted.length) ss).1 :=
        cpRun_append cpPrev emitted _
      have hValAll : cpStepsValid cnf cpPrev (emitted ++ (compileDOMStepsAux idxMapMid
          (cpPrev.length + emitted.length) ss).1) = true := by
        rw [cpStepsValid_append, hEmVal, Bool.true_and]
        exact hValRest
      refine ⟨?_, ?_, hValAll, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_append, List.length_cons]
        change emitted.length + (compileDOMStepsAux idxMapMid (cpPrev.length + emitted.length) ss).1.length ≤
          5 * (ss.length + 1)
        omega
      · intro _
        simp only [List.length_append]
        change 1 ≤ emitted.length + (compileDOMStepsAux idxMapMid
          (cpPrev.length + emitted.length) ss).1.length
        omega
      · exact hMapLenRest
      · rw [hRunEq]; exact hMapRest
      · intro _
        rw [hRunEq]
        cases ss with
        | nil =>
            simp only [compileDOMStepsAux, cpRun, domRun, hMidLen]
            have hdomL : domMid.length - 1 = domPrev.length := by
              simp [domMid]
            rw [hdomL, list_getD_append_last]
            exact hEmEq
        | cons s' ss' =>
            exact hLastRest (List.cons_ne_nil s' ss')
      · intro M hM j hj1 hj2 v
        rw [hRunEq] at hj2 ⊢
        by_cases hjMid : j < cpMid.length
        · rw [cpRun_prefix_getD cpMid _ hjMid]
          have hdom_mid_eq : (domRun domMid ss).getD domPrev.length (.zero n) = s.ineq domPrev := by
            have hlt : domPrev.length < domMid.length := by simp [domMid]
            have hpref : ∀ (ts : List (DOMStep n)) (p : List (CPLineq n)) {k : Nat},
                k < p.length → (domRun p ts).getD k (.zero n) = p.getD k (.zero n) := by
              intro ts
              induction ts with
              | nil => intro p k _; rfl
              | cons t ts ih_t =>
                  intro p k hk
                  have hk' : k < (p ++ [t.ineq p]).length := by simp; omega
                  rw [domRun, ih_t (p ++ [t.ineq p]) hk', list_getD_append_left p _ hk]
            rw [hpref ss domMid hlt, list_getD_append_last]
          have hdom_len : domPrev.length < (domRun domMid ss).length := by
            rw [domRun_length]; simp [domMid]; omega
          have hM_s : ∀ w, -(M : Int) ≤ (s.ineq domPrev).coeffs w ∧ (s.ineq domPrev).coeffs w ≤ M := by
            intro w
            have h := hM domPrev.length (Nat.le_refl _) hdom_len w
            change -(M : Int) ≤ ((domRun domMid ss).getD domPrev.length (.zero n)).coeffs w ∧
              ((domRun domMid ss).getD domPrev.length (.zero n)).coeffs w ≤ M at h
            rwa [hdom_mid_eq] at h
          exact hEmBound M hM_s j hj1 hjMid v
        · apply hBndRest M _ j (by omega) hj2 v
          intro i hi1 hi2 w
          have hi0 : domPrev.length ≤ i := by
            simp only [domMid, List.length_append, List.length_singleton] at hi1; omega
          exact hM i hi0 hi2 w

/-- **Linear-Size Propositional Translation `DOM → CP` (`domToCPProof`):**
Every `DOMProof cnf` compiles constructively into a `CPProof cnf` with `π_cp.size ≤ 5 * π.size`. -/
def domToCPProof {n : Nat} {cnf : CNF n} (π : DOMProof cnf) : CPProof cnf :=
  let res := compileDOMStepsAux [] 0 π.steps
  have hspec := compileDOMStepsAux_spec cnf π.steps [] [] [] rfl
    (fun _ h => absurd h (Nat.not_lt_zero _)) π.valid
  { steps := res.1
    valid := hspec.2.2.1
    nonempty := by
      intro hnil
      have hpos : 1 ≤ res.1.length := hspec.2.1 π.nonempty
      rw [hnil] at hpos
      exact Nat.not_lt_zero 0 hpos
    last_contra := by
      have hlast : (cpRun [] res.1).getD ((cpRun [] res.1).length - 1) (.zero n) =
          (domRun [] π.steps).getD ((domRun [] π.steps).length - 1) (.zero n) :=
        hspec.2.2.2.2.2.1 π.nonempty
      have hlen_cp : (cpRun [] res.1).length = res.1.length := by
        rw [cpRun_length, List.length_nil, Nat.zero_add]
      have hlen_dom : (domRun [] π.steps).length = π.steps.length := by
        rw [domRun_length, List.length_nil, Nat.zero_add]
      rw [hlen_cp, hlen_dom] at hlast
      rw [hlast]
      exact π.last_contra }

/-- **Linear Size Bound (`dom_to_cp_translation`):**
`domToCPProof π` has size at most `5 * π.size`. -/
theorem dom_to_cp_translation {n : Nat} {cnf : CNF n} (π : DOMProof cnf) :
    (domToCPProof π).size ≤ 5 * π.size :=
  (compileDOMStepsAux_spec cnf π.steps [] [] [] rfl
    (fun _ h => absurd h (Nat.not_lt_zero _)) π.valid).1

/-- **Bounded-Coefficient Translation `DOM* → CP*` (`domStar_to_cpStar_translation`):**
If `π : DOMProof cnf` has all coefficients in `[-M, M]` (`DOMStarBound π M`), then
`domToCPProof π` is a `CP*` refutation with coefficient bound `max M 1` and size `≤ 5 * π.size`. -/
theorem domStar_to_cpStar_translation {n : Nat} {cnf : CNF n} (π : DOMProof cnf) (M : Nat)
    (hM : DOMStarBound π M) :
    CPStarBound (domToCPProof π) (max M 1) ∧ (domToCPProof π).size ≤ 5 * π.size := by
  have hspec := compileDOMStepsAux_spec cnf π.steps [] [] [] rfl
    (fun _ h => absurd h (Nat.not_lt_zero _)) π.valid
  refine ⟨fun j hj v => ?_, hspec.1⟩
  have hlen_cp : (cpRun [] (domToCPProof π).steps).length = (domToCPProof π).steps.length := by
    rw [cpRun_length, List.length_nil, Nat.zero_add]
  have hlen_dom : (domRun [] π.steps).length = π.steps.length := by
    rw [domRun_length, List.length_nil, Nat.zero_add]
  have hj' : j < (cpRun [] (compileDOMStepsAux [] ([] : List (CPLineq n)).length π.steps).1).length := by
    change j < (cpRun [] (domToCPProof π).steps).length
    rw [hlen_cp]; exact hj
  apply hspec.2.2.2.2.2.2 M _ j (Nat.zero_le j) hj' v
  intro i _ hi w
  rw [hlen_dom] at hi
  exact hM i hi w

/-- Embed a single `CPStep n` directly into a `DOMStep n`. -/
def cpStepToDOMStep {n : Nat} : CPStep n → DOMStep n
  | .axiomNonneg v => .boolLower v
  | .axiomUpper v => .boolUpper v
  | .axiomClause c => .clauseAx c
  | .add i j => .add i j
  | .scale k i => .scale k i
  | .div d i => .divRound d i

private theorem domRun_map_cpStep {n : Nat} (ss : List (CPStep n)) :
    ∀ prev : List (CPLineq n), domRun prev (ss.map cpStepToDOMStep) = cpRun prev ss := by
  induction ss with
  | nil => intro prev; rfl
  | cons s ss ih =>
      intro prev
      have hineq : (cpStepToDOMStep s).ineq prev = s.ineq prev := by
        cases s <;> rfl
      simp only [List.map_cons, domRun, cpRun, hineq, ih]

private theorem domStepsValid_map_cpStep {n : Nat} (cnf : CNF n) (ss : List (CPStep n)) :
    ∀ prev : List (CPLineq n),
      domStepsValid cnf prev (ss.map cpStepToDOMStep) = cpStepsValid cnf prev ss := by
  induction ss with
  | nil => intro prev; rfl
  | cons s ss ih =>
      intro prev
      have hineq : (cpStepToDOMStep s).ineq prev = s.ineq prev := by
        cases s <;> rfl
      have hval : (cpStepToDOMStep s).isValid cnf prev = s.isValid cnf prev := by
        cases s <;> rfl
      simp only [List.map_cons, domStepsValid, cpStepsValid, hval, hineq, ih]

/-- **Exact 1-to-1 Embedding `CP → DOM` (`cpToDOMProof`):**
Every Cutting Planes refutation `π : CPProof cnf` embeds directly into a `DOMProof cnf` of
identical length and identical derived lines. -/
def cpToDOMProof {n : Nat} {cnf : CNF n} (π : CPProof cnf) : DOMProof cnf where
  steps := π.steps.map cpStepToDOMStep
  valid := by rw [domStepsValid_map_cpStep]; exact π.valid
  nonempty := by intro h; exact π.nonempty (List.map_eq_nil_iff.mp h)
  last_contra := by
    rw [domRun_map_cpStep, List.length_map]
    exact π.last_contra

/-- **Size- and Coefficient-Preserving `CP → DOM` Embedding (`cp_to_dom_embedding`):**
`cpToDOMProof π` has exact size `π.size` and preserves `CPStarBound π M → DOMStarBound _ M`. -/
theorem cp_to_dom_embedding {n : Nat} {cnf : CNF n} (π : CPProof cnf) :
    (cpToDOMProof π).size = π.size ∧
    (∀ M : Nat, CPStarBound π M → DOMStarBound (cpToDOMProof π) M) := by
  refine ⟨List.length_map .., fun M hM j hj v => ?_⟩
  have hj' : j < π.steps.length := by simpa [cpToDOMProof] using hj
  have hline : domLine (cpToDOMProof π) j = cpLine π j := by
    dsimp only [domLine, cpLine, cpToDOMProof]
    rw [domRun_map_cpStep]
  rw [hline]
  exact hM j hj' v

/-- **Exact Equi-Provability (`dom_ineq_refutation_iff_cp`):**
A CNF `cnf` admits a `DOM` refutation iff it admits a Cutting Planes refutation. -/
theorem dom_ineq_refutation_iff_cp {n : Nat} (cnf : CNF n) :
    Nonempty (DOMProof cnf) ↔ Nonempty (CPProof cnf) :=
  ⟨fun ⟨π⟩ => ⟨domToCPProof π⟩, fun ⟨π⟩ => ⟨cpToDOMProof π⟩⟩

/-- **Exact Completeness of `DOM` for Unsatisfiable CNFs (`dom_complete_for_unsat_cnf`):**
Every unsatisfiable propositional CNF `cnf` admits a constructive `DOMProof cnf` (via
Galesi–Pudlák–Thapen constant-space Cutting Planes completeness and `cpToDOMProof`). -/
theorem dom_complete_for_unsat_cnf {n : Nat} {cnf : CNF n} (hunsat : cnf.Unsatisfiable) :
    Nonempty (DOMProof cnf) :=
  ⟨cpToDOMProof (cpSpace_to_cpProof (cp_constant_five_line_space_completeness hunsat).val)⟩

/-- First-order bounded-quantifier `DOM` formulas over `n` free module variables:
atomic inequalities `DOMAtom`, conjunctions, disjunctions, and bounded `[0, 1_M]` quantifiers
`∀ x ∈ [0, 1_M], φ` and `∃ x ∈ [0, 1_M], φ`. -/
inductive DOMBoundedForm : Nat → Type where
  | atom {n : Nat} (a : DOMAtom n) : DOMBoundedForm n
  | and {n : Nat} (φ ψ : DOMBoundedForm n) : DOMBoundedForm n
  | or {n : Nat} (φ ψ : DOMBoundedForm n) : DOMBoundedForm n
  | forallBool {n : Nat} (φ : DOMBoundedForm (n + 1)) : DOMBoundedForm n
  | existsBool {n : Nat} (φ : DOMBoundedForm (n + 1)) : DOMBoundedForm n

/-- Tarski satisfaction of a `DOMBoundedForm n` in any `DOMModule R M`. -/
def DOMBoundedForm.holds {α M : Type*} {R : DiscretelyOrderedRing α} (D : DOMModule R M) :
    {n : Nat} → DOMBoundedForm n → (Fin n → M) → Prop
  | _, .atom a, ρ => a.holds D ρ
  | _, .and φ ψ, ρ => φ.holds D ρ ∧ ψ.holds D ρ
  | _, .or φ ψ, ρ => φ.holds D ρ ∨ ψ.holds D ρ
  | _, .forallBool φ, ρ => ∀ x : M, D.le D.zero x ∧ D.le x D.one → φ.holds D (Fin.cons x ρ)
  | _, .existsBool φ, ρ => ∃ x : M, D.le D.zero x ∧ D.le x D.one ∧ φ.holds D (Fin.cons x ρ)

/-- First-order `DOMTerm n` expressing the literal sum `∑_{pos} x_i + ∑_{neg} (1_M - x_j)` of a
clause `c`. -/
def clauseDOMTerm {n : Nat} : Clause n → DOMTerm n
  | [] => .zero
  | l :: ls =>
      .add (if l.sign then .var l.var else .add .one (.neg (.var l.var))) (clauseDOMTerm ls)

/-- First-order atomic `DOM` inequality `0 ≥ ∑_{pos} x_i + ∑_{neg} (1_M - x_j)` asserting that
clause `c` is falsified on a `[0, 1_M]` assignment. -/
def clauseNegDOMAtom {n : Nat} (c : Clause n) : DOMAtom n :=
  ⟨.zero, clauseDOMTerm c⟩

/-- Disjunction `⋁_{c ∈ cnf} (clause_c ≤ 0)` asserting that at least one clause of `cnf` fails. -/
def cnfFalsifiedDOMBody {n : Nat} : CNF n → DOMBoundedForm n
  | [] => .atom ⟨.zero, .one⟩
  | c :: cs => .or (.atom (clauseNegDOMAtom c)) (cnfFalsifiedDOMBody cs)

/-- Universally quantify all `k` remaining variables over `[0, 1_M]`. -/
def forallBoolPrefix : (k : Nat) → DOMBoundedForm k → DOMBoundedForm 0
  | 0, φ => φ
  | k + 1, φ => forallBoolPrefix k (.forallBool φ)

/-- Closed first-order bounded-quantifier `DOM` sentence
`∀ x_0 ∈ [0, 1_M], …, ∀ x_{n-1} ∈ [0, 1_M], ⋁_{c ∈ cnf} (clause_c ≤ 0)` asserting the
unsatisfiability of `cnf` in any `DOMModule`. -/
def cnfUnsatDOMSentence {n : Nat} (cnf : CNF n) : DOMBoundedForm 0 :=
  forallBoolPrefix n (cnfFalsifiedDOMBody cnf)

private theorem clauseDOMTerm_eval_bool {α M : Type*} {R : DiscretelyOrderedRing α}
    (D : DOMModule R M) {n : Nat} (c : Clause n) (a : Assignment n) :
    (clauseDOMTerm c).eval D (ofBoolAssign D a) =
      D.ofInt (intSum c (fun l => if l.eval a then 1 else 0)) := by
  induction c with
  | nil => simp [clauseDOMTerm, DOMTerm.eval, intSum_nil]
  | cons l ls ih =>
      simp only [clauseDOMTerm, DOMTerm.eval, intSum_cons, D.ofInt_add, ih]
      congr 1
      rcases l with ⟨v, sign⟩
      dsimp only [Lit.eval]
      cases sign <;> simp only [DOMTerm.eval, ofBoolAssign, Bool.false_eq_true, ↓reduceIte]
      · by_cases hv : a v = true <;> simp [hv, D.neg_zero, D.add_zero, D.add_neg_cancel]
      · by_cases hv : a v = true <;> simp [hv]

private theorem clauseNegDOMAtom_holds_iff {α M : Type*} {R : DiscretelyOrderedRing α}
    (D : DOMModule R M) {n : Nat} (c : Clause n) (a : Assignment n) :
    (clauseNegDOMAtom c).holds D (ofBoolAssign D a) ↔ c.eval a = false := by
  dsimp only [clauseNegDOMAtom, DOMAtom.holds, DOMTerm.eval]
  rw [clauseDOMTerm_eval_bool D c a, ← D.ofInt_zero, D.ofInt_le_iff]
  have hnn : ∀ cs : Clause n, 0 ≤ intSum cs (fun l => if l.eval a then 1 else 0) := by
    intro cs
    induction cs with
    | nil => simp [intSum_nil]
    | cons x xs ih =>
        rw [intSum_cons]
        cases x.eval a <;> omega
  constructor
  · intro hle
    cases hev : c.eval a with
    | false => rfl
    | true =>
        have hpos : 1 ≤ intSum c (fun l => if l.eval a then 1 else 0) := by
          clear hle
          induction c with
          | nil => cases hev
          | cons x xs ih =>
              rw [intSum_cons]
              simp only [Clause.eval_cons, Bool.or_eq_true] at hev
              have hxs := hnn xs
              rcases hev with hx | hxs'
              · rw [hx]; simp only [↓reduceIte]; omega
              · have := ih hxs'; cases x.eval a <;> omega
        omega
  · intro hf
    have hz : intSum c (fun l => if l.eval a then 1 else 0) = 0 := by
      induction c with
      | nil => rfl
      | cons x xs ih =>
          rw [intSum_cons]
          simp only [Clause.eval_cons, Bool.or_eq_false_iff] at hf
          rw [hf.1, ih hf.2]; rfl
    omega

private theorem cnfFalsifiedDOMBody_holds_iff {α M : Type*} {R : DiscretelyOrderedRing α}
    (D : DOMModule R M) {n : Nat} (cnf : CNF n) (a : Assignment n) :
    (cnfFalsifiedDOMBody cnf).holds D (ofBoolAssign D a) ↔ cnf.eval a = false := by
  induction cnf with
  | nil =>
      dsimp only [cnfFalsifiedDOMBody, DOMBoundedForm.holds, DOMAtom.holds, DOMTerm.eval,
        CNF.eval]
      constructor
      · intro h; exact absurd h (D.not_le_of_lt D.zero_lt_one)
      · intro h; cases h
  | cons c cs ih =>
      simp only [cnfFalsifiedDOMBody, DOMBoundedForm.holds, clauseNegDOMAtom_holds_iff, ih,
        CNF.eval, List.all_cons, Bool.and_eq_false_iff]

private theorem forallBoolPrefix_holds_iff {α M : Type*} {R : DiscretelyOrderedRing α}
    (D : DOMModule R M) :
    ∀ {k : Nat} (φ : DOMBoundedForm k),
      (forallBoolPrefix k φ).holds D Fin.elim0 ↔
        ∀ ρ : Fin k → M, IsBooleanDOMAssign D ρ → φ.holds D ρ := by
  intro k
  induction k with
  | zero =>
      intro φ
      constructor
      · intro h ρ _
        have hρ : ρ = Fin.elim0 := funext fun i => Fin.elim0 i
        rwa [hρ]
      · intro h
        exact h Fin.elim0 (fun i => Fin.elim0 i)
  | succ k ih =>
      intro φ
      simp only [forallBoolPrefix, ih, DOMBoundedForm.holds]
      constructor
      · intro h ρ hρ
        have hcons : Fin.cons (ρ 0) (fun i : Fin k => ρ i.succ) = ρ := by
          funext i
          refine Fin.cases ?_ ?_ i
          · rfl
          · intro j; rfl
        rw [← hcons]
        exact h (fun i => ρ i.succ) (fun i => hρ i.succ) (ρ 0) (hρ 0)
      · intro h ρ hρ x hx
        apply h (Fin.cons x ρ)
        intro i
        refine Fin.cases ?_ ?_ i
        · exact hx
        · intro j; exact hρ j

/-- **Model-Invariance of Bounded Universal CNF Sentences (`cnfUnsatDOMSentence_holds_iff`):**
For EVERY discretely ordered ring `R` and EVERY `D : DOMModule R M` (standard `ℤ`, non-standard
`ℤ + t · ℚ[t]`, or arbitrary `DOM` model), `(cnfUnsatDOMSentence cnf).holds D Fin.elim0` holds
if and only if `cnf` is propositionally unsatisfiable. -/
theorem cnfUnsatDOMSentence_holds_iff {α M : Type*} {R : DiscretelyOrderedRing α}
    (D : DOMModule R M) {n : Nat} (cnf : CNF n) :
    (cnfUnsatDOMSentence cnf).holds D Fin.elim0 ↔ cnf.Unsatisfiable := by
  rw [cnfUnsatDOMSentence, forallBoolPrefix_holds_iff]
  constructor
  · intro h a
    exact (cnfFalsifiedDOMBody_holds_iff D cnf a).mp
      (h (ofBoolAssign D a) (ofBoolAssign_isBoolean D a))
  · intro hunsat ρ hρ
    obtain ⟨a, rfl⟩ := dom_boolAssign_equiv D hρ
    rw [cnfFalsifiedDOMBody_holds_iff]
    exact hunsat a

/-- **Exact Semantic Soundness of `DOMProof` in Every `DOM` (`dom_sound_in_every_dom`):**
Every `π : DOMProof cnf` certifies both `(cnfUnsatDOMSentence cnf).holds D Fin.elim0` and that no
`[0, 1_M]`-bounded assignment satisfies all clause inequalities of `cnf` in any `DOMModule R M`. -/
theorem dom_sound_in_every_dom {α M : Type*} {R : DiscretelyOrderedRing α} (D : DOMModule R M)
    {n : Nat} {cnf : CNF n} (π : DOMProof cnf) :
    (cnfUnsatDOMSentence cnf).holds D Fin.elim0 ∧
    ∀ ρ : Fin n → M, IsBooleanDOMAssign D ρ → ¬ (∀ c ∈ cnf, cpLineqEvalDOM D (clauseToCPLineq c) ρ) :=
  ⟨(cnfUnsatDOMSentence_holds_iff D cnf).mpr (cp_sound (domToCPProof π)),
   fun _ hρ => cp_sound_in_every_dom D (domToCPProof π) hρ⟩

/-- **Krajíček (1998) Propositional Translation & Completeness Theorem
(`dom_propositional_translation`):**
Unifies syntactic `DOM` refutations, Cutting Planes refutations, universal validity across all
`DOM` models, truth in the standard model `ℤ`, truth in the non-standard Shepherdson model
`ℤ + t · ℚ[t]`, and propositional unsatisfiability. -/
theorem dom_propositional_translation {n : Nat} (cnf : CNF n) :
    (Nonempty (DOMProof cnf) ↔ Nonempty (CPProof cnf)) ∧
    (Nonempty (DOMProof cnf) ↔ cnf.Unsatisfiable) ∧
    (Nonempty (DOMProof cnf) ↔
      (cnfUnsatDOMSentence cnf).holds int_isDOM Fin.elim0) ∧
    (Nonempty (DOMProof cnf) ↔
      (cnfUnsatDOMSentence cnf).holds ShepherdsonPoly.shepherdsonPoly_isDOM Fin.elim0) := by
  have h1 : Nonempty (DOMProof cnf) ↔ Nonempty (CPProof cnf) := dom_ineq_refutation_iff_cp cnf
  have h2 : Nonempty (DOMProof cnf) ↔ cnf.Unsatisfiable :=
    ⟨fun ⟨π⟩ => cp_sound (domToCPProof π), dom_complete_for_unsat_cnf⟩
  exact ⟨h1, h2,
    h2.trans (cnfUnsatDOMSentence_holds_iff int_isDOM cnf).symm,
    h2.trans (cnfUnsatDOMSentence_holds_iff ShepherdsonPoly.shepherdsonPoly_isDOM cnf).symm⟩

/-- Proof system `domProofSystem : CNFProofSystem` for Krajíček's `DOM-Seq` calculus. -/
def domProofSystem : CNFProofSystem where
  Proof cnf := DOMProof cnf
  size π := π.size
  sound π := cp_sound (domToCPProof π)

/-- **Linear Polynomial Equivalence `DOM =_p CP` (`dom_p_equiv_cp`):**
`domProofSystem` and `cuttingPlanesSystem` p-simulate each other with linear overhead (`≤ 5 * S`
and `= S`). -/
theorem dom_p_equiv_cp :
    PSimulates domProofSystem cuttingPlanesSystem ∧
    PSimulates cuttingPlanesSystem domProofSystem := by
  refine ⟨⟨1, 1, fun {n cnf} π => ?_⟩, ⟨5, 1, fun {n cnf} π => ?_⟩⟩
  · refine ⟨cpToDOMProof π, ?_⟩
    change (cpToDOMProof π).size ≤ 1 * (π.size + cnfSize cnf + n + 2) ^ 1
    rw [(cp_to_dom_embedding π).1, Nat.pow_one, Nat.one_mul]
    omega
  · refine ⟨domToCPProof π, ?_⟩
    change (domToCPProof π).size ≤ 5 * (π.size + cnfSize cnf + n + 2) ^ 1
    have h := dom_to_cp_translation π
    rw [Nat.pow_one]
    omega

/-! ## Section 3: Non-Standard Shepherdson Model Separation (`dom_nonstandard_model_shepherdson`) -/

/-- The standard natural-number cut `StdCut ⊆ ShepherdsonPoly` consisting of `{ofInt n | n : Nat}`. -/
def ShepherdsonStdCut (p : ShepherdsonPoly) : Prop :=
  ∃ n : Nat, p = ShepherdsonPoly.shepherdsonPoly_isDOM.ofInt (n : Int)

/-- **Proper Inductive Cut in `ShepherdsonPoly` (`standard_cut_proper_in_shepherdson`):**
`ShepherdsonStdCut` contains `0`, is closed under `x ↦ x + 1_M`, yet omits the non-negative
element `t = ShepherdsonPoly.indet`, showing that `DOM` (without induction) admits non-standard
elements outside the standard cut. -/
theorem standard_cut_proper_in_shepherdson :
    ShepherdsonStdCut ShepherdsonPoly.zero ∧
    (∀ x, ShepherdsonStdCut x → ShepherdsonStdCut (ShepherdsonPoly.add x ShepherdsonPoly.one)) ∧
    ShepherdsonPoly.shepherdsonPoly_isDOM.le ShepherdsonPoly.zero ShepherdsonPoly.indet ∧
    ¬ ShepherdsonStdCut ShepherdsonPoly.indet := by
  refine ⟨⟨0, (ShepherdsonPoly.shepherdsonPoly_isDOM.ofInt_zero).symm⟩, ?_, ?_, ?_⟩
  · rintro x ⟨n, rfl⟩
    refine ⟨n + 1, ?_⟩
    change ShepherdsonPoly.shepherdsonPoly_isDOM.add
        (ShepherdsonPoly.shepherdsonPoly_isDOM.ofInt (n : Int))
        ShepherdsonPoly.shepherdsonPoly_isDOM.one =
      ShepherdsonPoly.shepherdsonPoly_isDOM.ofInt ((n + 1 : Nat) : Int)
    rw [← ShepherdsonPoly.shepherdsonPoly_isDOM.ofInt_one,
      ← ShepherdsonPoly.shepherdsonPoly_isDOM.ofInt_add]
    congr 1
  · have h0 := (ShepherdsonPoly.shepherdson_t_infinite 0).1
    rwa [ShepherdsonPoly.shepherdsonPoly_isDOM.ofInt_zero] at h0
  · rintro ⟨n, hn⟩
    have hlt := ShepherdsonPoly.shepherdson_t_infinite (n : Int)
    exact hlt.2 hn.symm

/-- **Finite `2`-adic Descent in Standard `ℤ` (`int_no_all_two_pow_divisible`):**
In the standard model `ℤ`, no strictly positive integer is divisible by `2 ^ k` for all `k : Nat`. -/
theorem int_no_all_two_pow_divisible (x : Int) (hx : 0 < x) :
    ¬ ∀ k : Nat, ∃ q : Int, ((2 ^ k : Nat) : Int) * q = x := by
  intro hall
  cases x with
  | ofNat n =>
      have hn_pos : 0 < n := by change 0 < (n : Int) at hx; omega
      obtain ⟨q, hq⟩ := hall n
      have hq_pos : 0 < q := by
        by_contra hle
        have hq0 : q ≤ 0 := by omega
        have h2p : (0 : Int) < ((2 ^ n : Nat) : Int) := by
          exact_mod_cast Nat.two_pow_pos n
        have hmul : ((2 ^ n : Nat) : Int) * q ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hq0
        change ((2 ^ n : Nat) : Int) * q = (n : Int) at hq
        omega
      have hlt : n < 2 ^ n := Nat.lt_two_pow_self
      have h2_le : ((2 ^ n : Nat) : Int) ≤ ((2 ^ n : Nat) : Int) * q := by
        have h2p : (0 : Int) ≤ ((2 ^ n : Nat) : Int) := Int.natCast_nonneg _
        have h1 : ((2 ^ n : Nat) : Int) * 1 ≤ ((2 ^ n : Nat) : Int) * q :=
          Int.mul_le_mul_of_nonneg_left (by omega) h2p
        simpa using h1
      change ((2 ^ n : Nat) : Int) * q = (n : Int) at hq
      omega
  | negSucc n => omega

/-- **Non-Standard Shepherdson Model Separation (`dom_nonstandard_model_shepherdson`):**
Witnesses that Krajíček's `DOM` admits the explicit non-standard model `M_poly = ℤ + t · ℚ[t]`
separating `DOM` from standard arithmetic `ℤ` on four concrete properties while preserving exact
soundness of all `DOM` and `CP` refutations:
1. `t` exceeds every standard integer (`∀ z : ℤ, ofInt z < t`),
2. `t` is divisible by every `2 ^ k` (whereas no positive `x ∈ ℤ` is),
3. the standard cut `ShepherdsonStdCut` is a proper inductive cut of `M_poly`,
4. the `∀∃` ring-induction sentence `∀ x ≥ 0, ∃ y, y² ≤ x < (y + 1)²` holds in `ℤ` and fails at
   `t` in `M_poly`,
5. every `DOMProof` remains sound in `M_poly`. -/
theorem dom_nonstandard_model_shepherdson :
    (∀ z : Int, ShepherdsonPoly.shepherdsonPoly_isDOM.lt
      (ShepherdsonPoly.shepherdsonPoly_isDOM.ofInt z) ShepherdsonPoly.indet) ∧
    ((∀ k : Nat, ∃ q : ShepherdsonPoly,
        ShepherdsonPoly.shepherdsonPoly_isDOM.smul ((2 ^ k : Nat) : Int) q =
          ShepherdsonPoly.indet) ∧
      (∀ x : Int, 0 < x → ¬ ∀ k : Nat, ∃ q : Int, ((2 ^ k : Nat) : Int) * q = x)) ∧
    (ShepherdsonStdCut ShepherdsonPoly.zero ∧
      (∀ x, ShepherdsonStdCut x → ShepherdsonStdCut (ShepherdsonPoly.add x ShepherdsonPoly.one)) ∧
      ¬ ShepherdsonStdCut ShepherdsonPoly.indet) ∧
    ((∀ x : Int, 0 ≤ x → ∃ y : Int, 0 ≤ y ∧ y * y ≤ x ∧ x < (y + 1) * (y + 1)) ∧
      ¬ ∃ y : ShepherdsonPoly,
        ShepherdsonPoly.shepherdsonPoly_isDOM.le (ShepherdsonPoly.mul y y) ShepherdsonPoly.indet ∧
        ShepherdsonPoly.shepherdsonPoly_isDOM.lt ShepherdsonPoly.indet
          (ShepherdsonPoly.mul (ShepherdsonPoly.add y ShepherdsonPoly.one)
            (ShepherdsonPoly.add y ShepherdsonPoly.one))) ∧
    (∀ {n : Nat} {cnf : CNF n} (_π : DOMProof cnf),
      (cnfUnsatDOMSentence cnf).holds ShepherdsonPoly.shepherdsonPoly_isDOM Fin.elim0) :=
  ⟨ShepherdsonPoly.shepherdson_t_infinite,
   ⟨ShepherdsonPoly.shepherdson_t_two_pow_divisible, int_no_all_two_pow_divisible⟩,
   ⟨standard_cut_proper_in_shepherdson.1, standard_cut_proper_in_shepherdson.2.1,
    standard_cut_proper_in_shepherdson.2.2.2⟩,
   ⟨int_has_sqrt, ShepherdsonPoly.shepherdson_no_sqrt_t⟩,
   fun π => (dom_sound_in_every_dom ShepherdsonPoly.shepherdsonPoly_isDOM π).1⟩

end PNP.KrajicekDOMToCPTranslation
