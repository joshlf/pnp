/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Submodular Complexity Measures: Lattice, Formulas, DAGs, and Canonical Families

This module establishes the foundational algebraic, syntactic, and measure-theoretic framework
for Alexander A. Razborov, *On Submodular Complexity Measures*, in *Boolean Function Complexity*
(London Mathematical Society Lecture Note Series 169, ed. M. S. Paterson, Cambridge University
Press), pp. 76–83 (1992), `doi:10.1017/cbo9780511526633.007`.

## Main Components

1. **Boolean Function Lattice, Formulas, and DAG Circuits (`Section 1`):**
   - `BoolFn n := (Fin n → Bool) → Bool` with pointwise lattice operations `fnOr`, `fnAnd`,
     `fnNot`, `fnXor`, constants `fnZero`/`fnOne`, literals `fnLit`, pointwise order `fnLe`,
     and `parityFn n`.
   - De Morgan formulas (`DeMorganFormula n`), general `{const, var, not, and, or}` formulas
     (`GeneralFormula n`) with zero-overhead De Morgan compilation `toDeMorgan`, full binary-basis
     `B_2` formulas (`B2Formula n`), and acyclic Boolean DAG circuits (`BoolDAG n`) with
     `DeMorganFormula.toDAG`.
2. **Formal & Submodular Complexity Measures (`Section 2`):**
   - `FormalComplexityMeasure n` (`SubadditiveMeasure n`) and full-basis `B2FormalMeasure n`,
     with universal formula lower-bound transfers (`formalMeasure_le_leafSize`,
     `formalMeasure_le_minDeMorganLeafSize`, `b2Measure_le_leafSize`).
   - `WeightedSubmodularMeasure n M`, `SubmodularMeasure n`, `SymmetricSubmodularMeasure n`,
     and `MonotoneSubmodularMeasure n`, including the structural collapse theorems for
     monotone submodular measures.
3. **Submodular Identities and Closure Laws (`Section 3`):**
   - Disjoint-extension diminishing marginal returns (`submod_diminishing_returns_disjoint`) and
     unrestricted monotone diminishing marginal returns (`monotone_submod_diminishing_returns`),
     finite join/meet subadditivity, and closure under addition, scaling, dualization, and
     coordinate restriction.
4. **Canonical Submodular Complexity Measures (`Section 4`):**
   - **Matroid & Linear Subspace Rank Connectivity** (`SubmodularRankFn`, `matroidConnMeasure`,
     `linearSubspaceRankFn` over any field `F`, and Razborov's matrix-rank measure
     `matrixRankMeasure`).
   - **Shannon Entropy & Symmetric Mutual Information** (`ProbDist`, `shannonEntropy`,
     strong subadditivity `shannonEntropy_submod` proved from Gibbs' inequality, and
     `shannonMutualInfoMeasure`).
   - **Hypercube Edge-Boundary / Average Sensitivity** (`avgSens`, `avgSensMeasure`, proving
     submodularity, complement symmetry, unit literal value, and `avgSens (parityFn n) = n`).
-/

namespace PNP.Raz92SubmodularMeasureCore

open scoped BigOperators

/-! ## Section 1: Boolean Functions, Formulas, and Acyclic DAG Circuits -/

/-- An `n`-variable Boolean function `(Fin n → Bool) → Bool`. -/
abbrev BoolFn (n : Nat) : Type := (Fin n → Bool) → Bool

/-- Constant-false Boolean function on `n` variables. -/
def fnZero (n : Nat) : BoolFn n := fun _ => false

/-- Constant-true Boolean function on `n` variables. -/
def fnOne (n : Nat) : BoolFn n := fun _ => true

/-- Positive coordinate projection `x_i`. -/
def fnVar {n : Nat} (i : Fin n) : BoolFn n := fun x => x i

/-- Boolean literal function: `x_i` when `pos = true` and `¬x_i` when `pos = false`. -/
def fnLit {n : Nat} (i : Fin n) (pos : Bool) : BoolFn n :=
  fun x => if pos then x i else !(x i)

/-- Pointwise Boolean negation `¬f`. -/
def fnNot {n : Nat} (f : BoolFn n) : BoolFn n := fun x => !(f x)

/-- Pointwise Boolean disjunction `f ∨ g`. -/
def fnOr {n : Nat} (f g : BoolFn n) : BoolFn n := fun x => f x || g x

/-- Pointwise Boolean conjunction `f ∧ g`. -/
def fnAnd {n : Nat} (f g : BoolFn n) : BoolFn n := fun x => f x && g x

/-- Pointwise Boolean exclusive-OR `f ⊕ g`. -/
def fnXor {n : Nat} (f g : BoolFn n) : BoolFn n := fun x => xor (f x) (g x)

/-- Pointwise implication order on `BoolFn n`: `f ≤ g` iff `f x = true → g x = true`. -/
def fnLe {n : Nat} (f g : BoolFn n) : Prop :=
  ∀ x : Fin n → Bool, f x = true → g x = true

/-- `fnLit i true` coincides with `fnVar i`. -/
@[simp] theorem fnLit_true {n : Nat} (i : Fin n) : fnLit i true = fnVar i := rfl

/-- `fnNot (fnLit i pos)` equals `fnLit i (!pos)`. -/
@[simp] theorem fnNot_fnLit {n : Nat} (i : Fin n) (pos : Bool) :
    fnNot (fnLit i pos) = fnLit i (!pos) := by
  funext x
  cases pos <;> simp [fnNot, fnLit]

/-- Double negation `fnNot (fnNot f)` equals `f`. -/
@[simp] theorem fnNot_fnNot {n : Nat} (f : BoolFn n) : fnNot (fnNot f) = f := by
  funext x
  simp [fnNot]

/-- `fnNot (fnZero n)` equals `fnOne n`. -/
@[simp] theorem fnNot_fnZero (n : Nat) : fnNot (fnZero n) = fnOne n := rfl

/-- `fnNot (fnOne n)` equals `fnZero n`. -/
@[simp] theorem fnNot_fnOne (n : Nat) : fnNot (fnOne n) = fnZero n := rfl

/-- Commutativity of `fnOr`. -/
theorem fnOr_comm {n : Nat} (f g : BoolFn n) : fnOr f g = fnOr g f := by
  funext x; simp [fnOr, Bool.or_comm]

/-- Commutativity of `fnAnd`. -/
theorem fnAnd_comm {n : Nat} (f g : BoolFn n) : fnAnd f g = fnAnd g f := by
  funext x; simp [fnAnd, Bool.and_comm]

/-- Associativity of `fnOr`. -/
theorem fnOr_assoc {n : Nat} (f g h : BoolFn n) :
    fnOr (fnOr f g) h = fnOr f (fnOr g h) := by
  funext x; simp [fnOr, Bool.or_assoc]

/-- Associativity of `fnAnd`. -/
theorem fnAnd_assoc {n : Nat} (f g h : BoolFn n) :
    fnAnd (fnAnd f g) h = fnAnd f (fnAnd g h) := by
  funext x; simp [fnAnd, Bool.and_assoc]

/-- Left identity of `fnOr` with `fnZero`. -/
@[simp] theorem fnOr_zero_left {n : Nat} (f : BoolFn n) : fnOr (fnZero n) f = f := by
  funext x; simp [fnOr, fnZero]

/-- Right identity of `fnOr` with `fnZero`. -/
@[simp] theorem fnOr_zero_right {n : Nat} (f : BoolFn n) : fnOr f (fnZero n) = f := by
  funext x; simp [fnOr, fnZero]

/-- Left identity of `fnAnd` with `fnOne`. -/
@[simp] theorem fnAnd_one_left {n : Nat} (f : BoolFn n) : fnAnd (fnOne n) f = f := by
  funext x; simp [fnAnd, fnOne]

/-- Right identity of `fnAnd` with `fnOne`. -/
@[simp] theorem fnAnd_one_right {n : Nat} (f : BoolFn n) : fnAnd f (fnOne n) = f := by
  funext x; simp [fnAnd, fnOne]

/-- Complement join `f ∨ ¬f = 1`. -/
@[simp] theorem fnOr_not_self {n : Nat} (f : BoolFn n) : fnOr f (fnNot f) = fnOne n := by
  funext x; simp only [fnOr, fnNot, fnOne]; cases f x <;> rfl

/-- Complement meet `f ∧ ¬f = 0`. -/
@[simp] theorem fnAnd_not_self {n : Nat} (f : BoolFn n) : fnAnd f (fnNot f) = fnZero n := by
  funext x; simp only [fnAnd, fnNot, fnZero]; cases f x <;> rfl

/-- De Morgan law for `fnNot (fnOr f g)`. -/
@[simp] theorem fnNot_fnOr {n : Nat} (f g : BoolFn n) :
    fnNot (fnOr f g) = fnAnd (fnNot f) (fnNot g) := by
  funext x; simp [fnNot, fnOr, fnAnd, Bool.not_or]

/-- De Morgan law for `fnNot (fnAnd f g)`. -/
@[simp] theorem fnNot_fnAnd {n : Nat} (f g : BoolFn n) :
    fnNot (fnAnd f g) = fnOr (fnNot f) (fnNot g) := by
  funext x; simp [fnNot, fnOr, fnAnd, Bool.not_and]

/-- Distributivity `f ∧ (g ∨ h) = (f ∧ g) ∨ (f ∧ h)`. -/
theorem fnAnd_fnOr_distrib_left {n : Nat} (f g h : BoolFn n) :
    fnAnd f (fnOr g h) = fnOr (fnAnd f g) (fnAnd f h) := by
  funext x; simp only [fnAnd, fnOr]; cases f x <;> cases g x <;> cases h x <;> rfl

/-- Reflexivity of `fnLe`. -/
theorem fnLe_refl {n : Nat} (f : BoolFn n) : fnLe f f := fun _ h => h

/-- Transitivity of `fnLe`. -/
theorem fnLe_trans {n : Nat} {f g h : BoolFn n} (h1 : fnLe f g) (h2 : fnLe g h) : fnLe f h :=
  fun x hx => h2 x (h1 x hx)

/-- Antisymmetry of `fnLe`. -/
theorem fnLe_antisymm {n : Nat} {f g : BoolFn n} (h1 : fnLe f g) (h2 : fnLe g f) : f = g := by
  funext x
  cases hfx : f x <;> cases hgx : g x
  · rfl
  · exact absurd (h2 x hgx) (by simp [hfx])
  · exact absurd (h1 x hfx) (by simp [hgx])
  · rfl

/-- `fnZero n` is the bottom element under `fnLe`. -/
theorem fnZero_le {n : Nat} (f : BoolFn n) : fnLe (fnZero n) f := by
  intro x hx; simp [fnZero] at hx

/-- `fnOne n` is the top element under `fnLe`. -/
theorem fnLe_one {n : Nat} (f : BoolFn n) : fnLe f (fnOne n) := fun _ _ => rfl

/-- `f ≤ f ∨ g`. -/
theorem fnLe_fnOr_left {n : Nat} (f g : BoolFn n) : fnLe f (fnOr f g) := by
  intro x hx; simp [fnOr, hx]

/-- `g ≤ f ∨ g`. -/
theorem fnLe_fnOr_right {n : Nat} (f g : BoolFn n) : fnLe g (fnOr f g) := by
  intro x hx; simp [fnOr, hx]

/-- `f ∧ g ≤ f`. -/
theorem fnAnd_le_left {n : Nat} (f g : BoolFn n) : fnLe (fnAnd f g) f := by
  intro x hx; exact (Bool.and_eq_true_iff.mp hx).1

/-- `f ∧ g ≤ g`. -/
theorem fnAnd_le_right {n : Nat} (f g : BoolFn n) : fnLe (fnAnd f g) g := by
  intro x hx; exact (Bool.and_eq_true_iff.mp hx).2

/-- `fnLe f g` holds iff `fnOr f g = g`. -/
theorem fnLe_iff_fnOr_eq {n : Nat} {f g : BoolFn n} : fnLe f g ↔ fnOr f g = g := by
  constructor
  · intro h
    funext x
    cases hfx : f x
    · simp [fnOr, hfx]
    · simp [fnOr, hfx, h x hfx]
  · intro h x hx
    rw [← h]
    simp [fnOr, hx]

/-- `fnLe f g` holds iff `fnAnd f g = f`. -/
theorem fnLe_iff_fnAnd_eq {n : Nat} {f g : BoolFn n} : fnLe f g ↔ fnAnd f g = f := by
  constructor
  · intro h
    funext x
    cases hfx : f x
    · simp [fnAnd, hfx]
    · simp [fnAnd, hfx, h x hfx]
  · intro h x hx
    rw [← h] at hx
    exact (Bool.and_eq_true_iff.mp hx).2

/-- Flipping coordinate `i` of a Boolean assignment `x : Fin n → Bool`. -/
def flipBit {n : Nat} (x : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  Function.update x i (!(x i))

/-- Double bit-flip returns the original assignment. -/
@[simp] theorem flipBit_flipBit {n : Nat} (x : Fin n → Bool) (i : Fin n) :
    flipBit (flipBit x i) i = x := by
  ext j
  by_cases hj : j = i
  · subst hj; simp [flipBit]
  · simp [flipBit, Function.update_of_ne hj]

/-- `flipBit` is an involution hence injective. -/
theorem flipBit_injective {n : Nat} (i : Fin n) :
    Function.Injective (fun x : Fin n → Bool => flipBit x i) := by
  intro x y h
  have := congrArg (fun z => flipBit z i) h
  simpa using this

/-- The `n`-variable parity function `x_0 ⊕ x_1 ⊕ ... ⊕ x_{n-1}`. -/
def parityFn (n : Nat) : BoolFn n :=
  fun x => (List.finRange n).foldl (fun acc i => xor acc (x i)) false

private theorem foldl_xor_init {n : Nat} (xs : List (Fin n)) (init : Bool)
    (x : Fin n → Bool) :
    xs.foldl (fun acc i => xor acc (x i)) init =
      xor init (xs.foldl (fun acc i => xor acc (x i)) false) := by
  induction xs generalizing init with
  | nil => simp
  | cons a xs ih =>
      simp only [List.foldl_cons, Bool.false_xor]
      rw [ih (xor init (x a)), ih (x a), Bool.xor_assoc]

private theorem foldl_xor_agree {n : Nat} (f₁ f₂ : Fin n → Bool) :
    ∀ (l : List (Fin n)) (init : Bool), (∀ j ∈ l, f₁ j = f₂ j) →
      l.foldl (fun acc j => xor acc (f₁ j)) init =
        l.foldl (fun acc j => xor acc (f₂ j)) init
  | [], _, _ => rfl
  | a :: l, init, h => by
      simp only [List.foldl_cons, h a List.mem_cons_self]
      exact foldl_xor_agree f₁ f₂ l _ fun j hj => h j (List.mem_cons_of_mem a hj)

/-- Flipping any single coordinate negates `parityFn n`. -/
theorem parityFn_flipBit {n : Nat} (x : Fin n → Bool) (i : Fin n) :
    parityFn n (flipBit x i) = !(parityFn n x) := by
  unfold parityFn
  suffices h : ∀ (l : List (Fin n)), l.Nodup → i ∈ l →
      l.foldl (fun acc j => xor acc (flipBit x i j)) false =
        !(l.foldl (fun acc j => xor acc (x j)) false) from
    h (List.finRange n) (List.nodup_finRange n) (List.mem_finRange i)
  intro l hnd hmem
  induction l with
  | nil => cases hmem
  | cons a l ih =>
      obtain ⟨ha_not, hl_nd⟩ := List.nodup_cons.mp hnd
      simp only [List.foldl_cons, Bool.false_xor]
      rw [foldl_xor_init l (flipBit x i a), foldl_xor_init l (x a)]
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · have hsame : l.foldl (fun acc j => xor acc (flipBit x i j)) false =
            l.foldl (fun acc j => xor acc (x j)) false :=
          foldl_xor_agree _ _ l false fun j hj => by
            have hji : j ≠ i := fun h => ha_not (h ▸ hj)
            simp [flipBit, Function.update_of_ne hji]
        rw [hsame]
        simp only [flipBit, Function.update_self]
        cases x i <;> cases l.foldl (fun acc j => xor acc (x j)) false <;> rfl
      · have hia : a ≠ i := fun h => ha_not (h ▸ hmem')
        have hflip : flipBit x i a = x a := by simp [flipBit, Function.update_of_ne hia]
        rw [hflip, ih hl_nd hmem']
        cases x a <;> cases l.foldl (fun acc j => xor acc (x j)) false <;> rfl

/-- Binary De Morgan formula over constants, positive/negative literals, `∧`, and `∨`. -/
inductive DeMorganFormula (n : Nat) : Type where
  | const (b : Bool) : DeMorganFormula n
  | lit (i : Fin n) (pos : Bool) : DeMorganFormula n
  | and (l r : DeMorganFormula n) : DeMorganFormula n
  | or (l r : DeMorganFormula n) : DeMorganFormula n
  deriving DecidableEq, Repr

/-- Boolean evaluation of a De Morgan formula. -/
def DeMorganFormula.eval {n : Nat} : DeMorganFormula n → BoolFn n
  | .const b, _ => b
  | .lit i pos, x => fnLit i pos x
  | .and l r, x => l.eval x && r.eval x
  | .or l r, x => l.eval x || r.eval x

/-- Literal leaf count `L(φ)` of a De Morgan formula (constants have size `0`). -/
def DeMorganFormula.leafSize {n : Nat} : DeMorganFormula n → Nat
  | .const _ => 0
  | .lit _ _ => 1
  | .and l r => l.leafSize + r.leafSize
  | .or l r => l.leafSize + r.leafSize

/-- Total leaf count (counting both constant and literal leaves). -/
def DeMorganFormula.totalLeafSize {n : Nat} : DeMorganFormula n → Nat
  | .const _ => 1
  | .lit _ _ => 1
  | .and l r => l.totalLeafSize + r.totalLeafSize
  | .or l r => l.totalLeafSize + r.totalLeafSize

/-- `leafSize ≤ totalLeafSize` for every De Morgan formula. -/
theorem DeMorganFormula.leafSize_le_totalLeafSize {n : Nat} (φ : DeMorganFormula n) :
    φ.leafSize ≤ φ.totalLeafSize := by
  induction φ with
  | const _ => exact Nat.zero_le 1
  | lit _ _ => exact Nat.le_refl 1
  | and _ _ ihl ihr => exact Nat.add_le_add ihl ihr
  | or _ _ ihl ihr => exact Nat.add_le_add ihl ihr

/-- Binary gate depth of a De Morgan formula. -/
def DeMorganFormula.depth {n : Nat} : DeMorganFormula n → Nat
  | .const _ => 0
  | .lit _ _ => 0
  | .and l r => max l.depth r.depth + 1
  | .or l r => max l.depth r.depth + 1

/-- Negate a De Morgan formula by pushing negation to the leaves without changing `leafSize`. -/
def DeMorganFormula.negForm {n : Nat} : DeMorganFormula n → DeMorganFormula n
  | .const b => .const (!b)
  | .lit i pos => .lit i (!pos)
  | .and l r => .or l.negForm r.negForm
  | .or l r => .and l.negForm r.negForm

/-- `negForm` evaluates to `fnNot φ.eval`. -/
@[simp] theorem DeMorganFormula.eval_negForm {n : Nat} (φ : DeMorganFormula n) :
    φ.negForm.eval = fnNot φ.eval := by
  funext x
  induction φ with
  | const _ => rfl
  | lit i pos => cases pos <;> simp [negForm, eval, fnNot, fnLit]
  | and _ _ ihl ihr => simp [negForm, eval, fnNot, ihl, ihr, Bool.not_and]
  | or _ _ ihl ihr => simp [negForm, eval, fnNot, ihl, ihr, Bool.not_or]

/-- `negForm` preserves `leafSize`. -/
@[simp] theorem DeMorganFormula.leafSize_negForm {n : Nat} (φ : DeMorganFormula n) :
    φ.negForm.leafSize = φ.leafSize := by
  induction φ with
  | const _ => rfl
  | lit _ _ => rfl
  | and _ _ ihl ihr => simp [negForm, leafSize, ihl, ihr]
  | or _ _ ihl ihr => simp [negForm, leafSize, ihl, ihr]

/-- Arbitrary Boolean formula over `{const, var, not, and, or}`. -/
inductive GeneralFormula (n : Nat) : Type where
  | const (b : Bool) : GeneralFormula n
  | var (i : Fin n) : GeneralFormula n
  | not (sub : GeneralFormula n) : GeneralFormula n
  | and (l r : GeneralFormula n) : GeneralFormula n
  | or (l r : GeneralFormula n) : GeneralFormula n
  deriving DecidableEq, Repr

/-- Boolean evaluation of a `GeneralFormula n`. -/
def GeneralFormula.eval {n : Nat} : GeneralFormula n → BoolFn n
  | .const b, _ => b
  | .var i, x => x i
  | .not sub, x => !(sub.eval x)
  | .and l r, x => l.eval x && r.eval x
  | .or l r, x => l.eval x || r.eval x

/-- Variable leaf count of a `GeneralFormula n`. -/
def GeneralFormula.leafSize {n : Nat} : GeneralFormula n → Nat
  | .const _ => 0
  | .var _ => 1
  | .not sub => sub.leafSize
  | .and l r => l.leafSize + r.leafSize
  | .or l r => l.leafSize + r.leafSize

/-- Compile a `GeneralFormula n` into a `DeMorganFormula n` with zero leaf-size overhead. -/
def GeneralFormula.toDeMorgan {n : Nat} : GeneralFormula n → DeMorganFormula n
  | .const b => .const b
  | .var i => .lit i true
  | .not sub => sub.toDeMorgan.negForm
  | .and l r => .and l.toDeMorgan r.toDeMorgan
  | .or l r => .or l.toDeMorgan r.toDeMorgan

/-- `toDeMorgan` preserves evaluation identically. -/
@[simp] theorem GeneralFormula.eval_toDeMorgan {n : Nat} (φ : GeneralFormula n) :
    φ.toDeMorgan.eval = φ.eval := by
  funext x
  induction φ with
  | const _ => rfl
  | var _ => rfl
  | not _ ih =>
      simp only [toDeMorgan, eval, DeMorganFormula.eval_negForm, fnNot]
      rw [ih]
  | and _ _ ihl ihr =>
      simp only [toDeMorgan, eval, DeMorganFormula.eval]
      rw [ihl, ihr]
  | or _ _ ihl ihr =>
      simp only [toDeMorgan, eval, DeMorganFormula.eval]
      rw [ihl, ihr]

/-- `toDeMorgan` preserves leaf size identically. -/
@[simp] theorem GeneralFormula.leafSize_toDeMorgan {n : Nat} (φ : GeneralFormula n) :
    φ.toDeMorgan.leafSize = φ.leafSize := by
  induction φ with
  | const _ => rfl
  | var _ => rfl
  | not _ ih => simp [toDeMorgan, leafSize, ih]
  | and _ _ ihl ihr => simp [toDeMorgan, leafSize, DeMorganFormula.leafSize, ihl, ihr]
  | or _ _ ihl ihr => simp [toDeMorgan, leafSize, DeMorganFormula.leafSize, ihl, ihr]

/-- Binary Boolean gate operation in the full basis `B_2` (`16` truth tables). -/
structure B2Op : Type where
  -- Output on `(false, false)`.
  f00 : Bool
  -- Output on `(false, true)`.
  f01 : Bool
  -- Output on `(true, false)`.
  f10 : Bool
  -- Output on `(true, true)`.
  f11 : Bool
  deriving DecidableEq, Repr

/-- Evaluate a `B2Op` on two Boolean values. -/
def B2Op.eval (op : B2Op) (a b : Bool) : Bool :=
  match a, b with
  | false, false => op.f00
  | false, true => op.f01
  | true, false => op.f10
  | true, true => op.f11

/-- Conjunction operator in `B_2`. -/
def B2Op.andOp : B2Op := ⟨false, false, false, true⟩

/-- Disjunction operator in `B_2`. -/
def B2Op.orOp : B2Op := ⟨false, true, true, true⟩

/-- Exclusive-OR operator in `B_2`. -/
def B2Op.xorOp : B2Op := ⟨false, true, true, false⟩

/-- Boolean formula over the full binary basis `B_2`. -/
inductive B2Formula (n : Nat) : Type where
  | const (b : Bool) : B2Formula n
  | var (i : Fin n) : B2Formula n
  | gate (op : B2Op) (l r : B2Formula n) : B2Formula n
  deriving DecidableEq, Repr

/-- Evaluate a `B2Formula n` on assignment `x`. -/
def B2Formula.eval {n : Nat} : B2Formula n → BoolFn n
  | .const b, _ => b
  | .var i, x => x i
  | .gate op l r, x => op.eval (l.eval x) (r.eval x)

/-- Variable leaf count of a `B2Formula n`. -/
def B2Formula.leafSize {n : Nat} : B2Formula n → Nat
  | .const _ => 0
  | .var _ => 1
  | .gate _ l r => l.leafSize + r.leafSize

/-- Compile a `DeMorganFormula n` into a `B2Formula n` preserving semantics and leaf size. -/
def DeMorganFormula.toB2 {n : Nat} : DeMorganFormula n → B2Formula n
  | .const b => .const b
  | .lit i true => .var i
  | .lit i false => .gate ⟨true, true, false, false⟩ (.var i) (.const false)
  | .and l r => .gate B2Op.andOp l.toB2 r.toB2
  | .or l r => .gate B2Op.orOp l.toB2 r.toB2

/-- `DeMorganFormula.toB2` preserves Boolean evaluation identically. -/
@[simp] theorem DeMorganFormula.eval_toB2 {n : Nat} (φ : DeMorganFormula n) :
    φ.toB2.eval = φ.eval := by
  funext x
  induction φ with
  | const _ => rfl
  | lit i pos =>
      cases pos
      · simp only [toB2, B2Formula.eval, eval, fnLit, Bool.false_eq_true, ↓reduceIte]
        cases x i <;> rfl
      · rfl
  | and _ _ ihl ihr =>
      simp only [toB2, B2Formula.eval, B2Op.eval, B2Op.andOp, eval]
      rw [ihl, ihr]
      cases DeMorganFormula.eval _ x <;> cases DeMorganFormula.eval _ x <;> rfl
  | or _ _ ihl ihr =>
      simp only [toB2, B2Formula.eval, B2Op.eval, B2Op.orOp, eval]
      rw [ihl, ihr]
      cases DeMorganFormula.eval _ x <;> cases DeMorganFormula.eval _ x <;> rfl

/-- `DeMorganFormula.toB2` preserves leaf size identically. -/
@[simp] theorem DeMorganFormula.leafSize_toB2 {n : Nat} (φ : DeMorganFormula n) :
    φ.toB2.leafSize = φ.leafSize := by
  induction φ with
  | const _ => rfl
  | lit _ pos => cases pos <;> rfl
  | and _ _ ihl ihr => simp [toB2, B2Formula.leafSize, leafSize, ihl, ihr]
  | or _ _ ihl ihr => simp [toB2, B2Formula.leafSize, leafSize, ihl, ihr]

private def liftB2Formula {k n : Nat} (hk : k ≤ n) : B2Formula k → B2Formula n
  | .const b => .const b
  | .var i => .var ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩
  | .gate op l r => .gate op (liftB2Formula hk l) (liftB2Formula hk r)

/-- Linear-size `B_2` formula computing `parityFn n` in `n` variable leaves. -/
def parityB2Formula : (n : Nat) → B2Formula n
  | 0 => .const false
  | m + 1 =>
      let prev : B2Formula (m + 1) := liftB2Formula (Nat.le_succ m) (parityB2Formula m)
      .gate B2Op.xorOp prev (.var ⟨m, Nat.lt_succ_self m⟩)

private theorem parityB2Formula_lift_eval {k n : Nat} (hk : k ≤ n) (φ : B2Formula k)
    (x : Fin n → Bool) :
    (liftB2Formula hk φ).eval x = φ.eval (fun i => x ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩) := by
  induction φ with
  | const _ => rfl
  | var _ => rfl
  | gate op l r ihl ihr =>
      simp only [liftB2Formula, B2Formula.eval]
      rw [ihl, ihr]

private theorem parityB2Formula_lift_size {k n : Nat} (hk : k ≤ n) (φ : B2Formula k) :
    (liftB2Formula hk φ).leafSize = φ.leafSize := by
  induction φ with
  | const _ => rfl
  | var _ => rfl
  | gate op l r ihl ihr =>
      simp only [liftB2Formula, B2Formula.leafSize]
      rw [ihl, ihr]

/-- `parityB2Formula n` evaluates identically to `parityFn n`. -/
theorem parityB2Formula_eval (n : Nat) : (parityB2Formula n).eval = parityFn n := by
  funext x
  induction n with
  | zero => rfl
  | succ m ih =>
      unfold parityB2Formula B2Formula.eval
      rw [parityB2Formula_lift_eval (Nat.le_succ m)]
      have hih := ih (fun i : Fin m => x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      rw [hih]
      simp only [B2Op.eval, B2Op.xorOp, B2Formula.eval, parityFn]
      have hsplit : List.finRange (m + 1) =
          (List.finRange m).map (fun i => ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ++
            [⟨m, Nat.lt_succ_self m⟩] := by
        apply List.ext_getElem
        · simp
        · intro k hk1 hk2
          simp only [List.length_finRange] at hk1
          by_cases hkm : k < m
          · simp [List.getElem_append_left, hkm]
          · have hkeq : k = m := by omega
            subst hkeq
            simp [List.getElem_append_right]
      rw [hsplit, List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_map]
      cases (List.finRange m).foldl (fun acc i => xor acc (x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
        false <;> cases x ⟨m, Nat.lt_succ_self m⟩ <;> rfl

/-- `parityB2Formula n` uses exactly `n` variable leaves. -/
theorem parityB2Formula_leafSize (n : Nat) : (parityB2Formula n).leafSize = n := by
  induction n with
  | zero => rfl
  | succ m ih =>
      simp only [parityB2Formula, B2Formula.leafSize, parityB2Formula_lift_size, ih]

/-- Acyclic Boolean DAG circuit over `B_2` (`n` input wires `0 .. n-1`, gates `n + i`). -/
structure BoolDAG (n : Nat) : Type where
  -- Topological list of binary `B_2` gates `(op, lhs, rhs)`.
  gates : List (B2Op × Nat × Nat)
  -- Output wire index (`< n + gates.length`).
  out : Nat
  -- Output constant flag when `gates = []` and `n = 0` or constant output is selected.
  outConst : Option Bool := none
  deriving DecidableEq, Repr

/-- Number of internal binary gates in a `BoolDAG n`. -/
def BoolDAG.size {n : Nat} (C : BoolDAG n) : Nat := C.gates.length

/-- Topological well-formedness of a `BoolDAG n`. -/
def BoolDAG.WellFormed {n : Nat} (C : BoolDAG n) : Prop :=
  (C.outConst = none → C.out < n + C.gates.length) ∧
  ∀ (i : Nat) (hi : i < C.gates.length),
    C.gates[i].2.1 < n + i ∧ C.gates[i].2.2 < n + i

/-- Evaluate a topological list of `B_2` gates sequentially, appending each gate output to `vals`. -/
def evalDAGAux (gates : List (B2Op × Nat × Nat)) (vals : List Bool) : List Bool :=
  match gates with
  | [] => vals
  | (op, l, r) :: gs =>
      let v := op.eval (vals.getD l false) (vals.getD r false)
      evalDAGAux gs (vals ++ [v])

/-- Evaluate a `BoolDAG n` on an assignment `x : Fin n → Bool`. -/
def BoolDAG.eval {n : Nat} (C : BoolDAG n) (x : Fin n → Bool) : Bool :=
  match C.outConst with
  | some b => b
  | none =>
      let init := (List.finRange n).map x
      (evalDAGAux C.gates init).getD C.out false

private theorem evalDAGAux_length (gs : List (B2Op × Nat × Nat)) (vals : List Bool) :
    (evalDAGAux gs vals).length = vals.length + gs.length := by
  induction gs generalizing vals with
  | nil => simp [evalDAGAux]
  | cons g gs ih =>
      simp only [evalDAGAux, ih, List.length_append, List.length_cons, List.length_nil]
      omega

private theorem evalDAGAux_prefix (gs : List (B2Op × Nat × Nat)) (vals : List Bool)
    {k : Nat} (hk : k < vals.length) :
    (evalDAGAux gs vals).getD k false = vals.getD k false := by
  induction gs generalizing vals with
  | nil => rfl
  | cons g gs ih =>
      simp only [evalDAGAux]
      rw [ih (vals ++ [_]) (by simp; omega)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

private theorem evalDAGAux_append (gs₁ gs₂ : List (B2Op × Nat × Nat)) (vals : List Bool) :
    evalDAGAux (gs₁ ++ gs₂) vals = evalDAGAux gs₂ (evalDAGAux gs₁ vals) := by
  induction gs₁ generalizing vals with
  | nil => rfl
  | cons g gs₁ ih => simp [evalDAGAux, ih]

private def compileDMtoDAG {n : Nat} :
    Nat → DeMorganFormula n → List (B2Op × Nat × Nat) × Nat
  | base, .const false => ([(⟨false, false, false, false⟩, 0, 0)], base)
  | base, .const true => ([(⟨true, true, true, true⟩, 0, 0)], base)
  | _, .lit i true => ([], i.val)
  | base, .lit i false => ([(⟨true, true, false, false⟩, i.val, i.val)], base)
  | base, .and l r =>
      let (gl, wl) := compileDMtoDAG base l
      let (gr, wr) := compileDMtoDAG (base + gl.length) r
      (gl ++ gr ++ [(B2Op.andOp, wl, wr)], base + gl.length + gr.length)
  | base, .or l r =>
      let (gl, wl) := compileDMtoDAG base l
      let (gr, wr) := compileDMtoDAG (base + gl.length) r
      (gl ++ gr ++ [(B2Op.orOp, wl, wr)], base + gl.length + gr.length)

private theorem list_getElem_append_three {α : Type*} (a b : List α) (c : α)
    (i : Nat) (hi : i < (a ++ b ++ [c]).length) :
    (a ++ b ++ [c])[i]'hi =
      if h1 : i < a.length then a[i]'h1
      else if h2 : i < a.length + b.length then b[i - a.length]'(by omega)
      else c := by
  simp only [List.length_append, List.length_singleton] at hi
  by_cases h1 : i < a.length
  · have h12 : i < (a ++ b).length := by simp; omega
    rw [List.getElem_append_left h12, List.getElem_append_left h1]
    simp [h1]
  · by_cases h2 : i < a.length + b.length
    · have h12 : i < (a ++ b).length := by simp; omega
      rw [List.getElem_append_left h12, List.getElem_append_right (by omega)]
      simp [h1, h2]
    · have hieq : i = (a ++ b).length := by simp; omega
      rw [List.getElem_append_right (by omega)]
      simp [hieq]

private theorem compileDMtoDAG_wf {n : Nat} (base : Nat) (hbase : 1 ≤ base) (hn : n ≤ base)
    (φ : DeMorganFormula n) :
    (compileDMtoDAG base φ).2 < base + (compileDMtoDAG base φ).1.length ∧
    ∀ (i : Nat) (hi : i < (compileDMtoDAG base φ).1.length),
      (compileDMtoDAG base φ).1[i].2.1 < base + i ∧
      (compileDMtoDAG base φ).1[i].2.2 < base + i := by
  induction φ generalizing base with
  | const b =>
      cases b <;> refine ⟨by simp [compileDMtoDAG], fun i hi => ?_⟩ <;>
        (simp only [compileDMtoDAG, List.length_singleton] at hi;
         have hi0 : i = 0 := by omega
         subst hi0; simp [compileDMtoDAG]; omega)
  | lit i pos =>
      cases pos
      · refine ⟨by simp [compileDMtoDAG], fun j hj => ?_⟩
        simp only [compileDMtoDAG, List.length_singleton] at hj
        have hj0 : j = 0 := by omega
        subst hj0; simp [compileDMtoDAG]; omega
      · refine ⟨by simp [compileDMtoDAG]; omega, fun j hj => ?_⟩
        simp [compileDMtoDAG] at hj
  | and l r ihl ihr =>
      obtain ⟨hlw, hlg⟩ := ihl base hbase hn
      obtain ⟨hrw, hrg⟩ := ihr (base + (compileDMtoDAG base l).1.length) (by omega) (by omega)
      dsimp only [compileDMtoDAG]
      refine ⟨by simp; omega, fun i hi => ?_⟩
      rw [list_getElem_append_three]
      split_ifs with h1 h2
      · exact hlg i h1
      · have h := hrg (i - (compileDMtoDAG base l).1.length) (by
          simp only [List.length_append, List.length_singleton] at hi; omega)
        exact ⟨by omega, by omega⟩
      · simp only [List.length_append, List.length_singleton] at hi
        dsimp only
        exact ⟨by omega, by omega⟩
  | or l r ihl ihr =>
      obtain ⟨hlw, hlg⟩ := ihl base hbase hn
      obtain ⟨hrw, hrg⟩ := ihr (base + (compileDMtoDAG base l).1.length) (by omega) (by omega)
      dsimp only [compileDMtoDAG]
      refine ⟨by simp; omega, fun i hi => ?_⟩
      rw [list_getElem_append_three]
      split_ifs with h1 h2
      · exact hlg i h1
      · have h := hrg (i - (compileDMtoDAG base l).1.length) (by
          simp only [List.length_append, List.length_singleton] at hi; omega)
        exact ⟨by omega, by omega⟩
      · simp only [List.length_append, List.length_singleton] at hi
        dsimp only
        exact ⟨by omega, by omega⟩

private theorem compileDMtoDAG_eval {n : Nat} (φ : DeMorganFormula n) (x : Fin n → Bool)
    (base : Nat) (hbase1 : 1 ≤ base) (hbase : n ≤ base) (vals : List Bool)
    (hlen : vals.length = base) (hvals : ∀ i : Fin n, vals.getD i.val false = x i) :
    (evalDAGAux (compileDMtoDAG base φ).1 vals).getD (compileDMtoDAG base φ).2 false =
      φ.eval x := by
  induction φ generalizing base vals with
  | const b =>
      cases b <;>
        (simp only [compileDMtoDAG, evalDAGAux, DeMorganFormula.eval]
         rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen, Nat.sub_self]
         simp only [List.getElem?_cons_zero, Option.getD_some, B2Op.eval]
         cases vals.getD 0 false <;> rfl)
  | lit i pos =>
      cases pos
      · simp only [compileDMtoDAG, evalDAGAux, DeMorganFormula.eval, fnLit, Bool.false_eq_true,
          ↓reduceIte, B2Op.eval]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen, Nat.sub_self]
        simp only [List.getElem?_cons_zero, Option.getD_some, hvals i]
        cases x i <;> rfl
      · simp only [compileDMtoDAG, evalDAGAux, DeMorganFormula.eval, fnLit, ↓reduceIte]
        exact hvals i
  | and l r ihl ihr =>
      set gl := (compileDMtoDAG base l).1
      set wl := (compileDMtoDAG base l).2
      set gr := (compileDMtoDAG (base + gl.length) r).1
      set wr := (compileDMtoDAG (base + gl.length) r).2
      have hwfL := compileDMtoDAG_wf base hbase1 hbase l
      have hwfR := compileDMtoDAG_wf (base + gl.length) (by omega) (by omega) r
      dsimp only [compileDMtoDAG]
      rw [evalDAGAux_append, evalDAGAux_append]
      set v1 := evalDAGAux gl vals
      have hv1_len : v1.length = base + gl.length := by
        rw [evalDAGAux_length, hlen]
      have hv1_x : ∀ i : Fin n, v1.getD i.val false = x i := fun i => by
        rw [evalDAGAux_prefix gl vals (by omega), hvals i]
      set v2 := evalDAGAux gr v1
      have hv2_len : v2.length = base + gl.length + gr.length := by
        rw [evalDAGAux_length, hv1_len, Nat.add_assoc]
      have hwl_eq : v2.getD wl false = l.eval x := by
        rw [evalDAGAux_prefix gr v1 (by rw [hv1_len]; exact hwfL.1)]
        exact ihl base hbase1 hbase vals hlen hvals
      have hwr_eq : v2.getD wr false = r.eval x :=
        ihr (base + gl.length) (by omega) (by omega) v1 hv1_len hv1_x
      simp only [evalDAGAux, DeMorganFormula.eval]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hv2_len]), hv2_len,
        Nat.sub_self]
      simp only [List.getElem?_cons_zero, Option.getD_some]
      change B2Op.andOp.eval (v2.getD wl false) (v2.getD wr false) = (l.eval x && r.eval x)
      rw [hwl_eq, hwr_eq]
      simp only [B2Op.eval, B2Op.andOp]
      cases l.eval x <;> cases r.eval x <;> rfl
  | or l r ihl ihr =>
      set gl := (compileDMtoDAG base l).1
      set wl := (compileDMtoDAG base l).2
      set gr := (compileDMtoDAG (base + gl.length) r).1
      set wr := (compileDMtoDAG (base + gl.length) r).2
      have hwfL := compileDMtoDAG_wf base hbase1 hbase l
      have hwfR := compileDMtoDAG_wf (base + gl.length) (by omega) (by omega) r
      dsimp only [compileDMtoDAG]
      rw [evalDAGAux_append, evalDAGAux_append]
      set v1 := evalDAGAux gl vals
      have hv1_len : v1.length = base + gl.length := by
        rw [evalDAGAux_length, hlen]
      have hv1_x : ∀ i : Fin n, v1.getD i.val false = x i := fun i => by
        rw [evalDAGAux_prefix gl vals (by omega), hvals i]
      set v2 := evalDAGAux gr v1
      have hv2_len : v2.length = base + gl.length + gr.length := by
        rw [evalDAGAux_length, hv1_len, Nat.add_assoc]
      have hwl_eq : v2.getD wl false = l.eval x := by
        rw [evalDAGAux_prefix gr v1 (by rw [hv1_len]; exact hwfL.1)]
        exact ihl base hbase1 hbase vals hlen hvals
      have hwr_eq : v2.getD wr false = r.eval x :=
        ihr (base + gl.length) (by omega) (by omega) v1 hv1_len hv1_x
      simp only [evalDAGAux, DeMorganFormula.eval]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hv2_len]), hv2_len,
        Nat.sub_self]
      simp only [List.getElem?_cons_zero, Option.getD_some]
      change B2Op.orOp.eval (v2.getD wl false) (v2.getD wr false) = (l.eval x || r.eval x)
      rw [hwl_eq, hwr_eq]
      simp only [B2Op.eval, B2Op.orOp]
      cases l.eval x <;> cases r.eval x <;> rfl

private theorem totalLeafSize_pos {n : Nat} (φ : DeMorganFormula n) : 1 ≤ φ.totalLeafSize := by
  induction φ with
  | const _ => exact le_refl 1
  | lit _ _ => exact le_refl 1
  | and _ _ ihl _ => simp [DeMorganFormula.totalLeafSize]; omega
  | or _ _ ihl _ => simp [DeMorganFormula.totalLeafSize]; omega

private theorem compileDMtoDAG_length_le {n : Nat} (base : Nat) (φ : DeMorganFormula n) :
    (compileDMtoDAG base φ).1.length ≤ 2 * φ.totalLeafSize - 1 := by
  induction φ generalizing base with
  | const b => cases b <;> simp [compileDMtoDAG, DeMorganFormula.totalLeafSize]
  | lit i pos => cases pos <;> simp [compileDMtoDAG, DeMorganFormula.totalLeafSize]
  | and l r ihl ihr =>
      dsimp only [compileDMtoDAG, DeMorganFormula.totalLeafSize]
      simp only [List.length_append, List.length_singleton]
      have h1 := ihl base
      have h2 := ihr (base + (compileDMtoDAG base l).1.length)
      have hp1 := totalLeafSize_pos l
      have hp2 := totalLeafSize_pos r
      omega
  | or l r ihl ihr =>
      dsimp only [compileDMtoDAG, DeMorganFormula.totalLeafSize]
      simp only [List.length_append, List.length_singleton]
      have h1 := ihl base
      have h2 := ihr (base + (compileDMtoDAG base l).1.length)
      have hp1 := totalLeafSize_pos l
      have hp2 := totalLeafSize_pos r
      omega

/-- Compile a `DeMorganFormula n` into a well-formed `BoolDAG n`. -/
def DeMorganFormula.toDAG {n : Nat} (φ : DeMorganFormula n) : BoolDAG n :=
  if h : 0 < n then
    let (gs, w) := compileDMtoDAG n φ
    { gates := gs, out := w, outConst := none }
  else
    { gates := []
      out := 0
      outConst := some (φ.eval (fun i => False.elim (h (Nat.zero_lt_of_lt i.isLt)))) }

/-- `DeMorganFormula.toDAG` always yields a well-formed `BoolDAG n`. -/
theorem DeMorganFormula.toDAG_wellFormed {n : Nat} (φ : DeMorganFormula n) :
    φ.toDAG.WellFormed := by
  unfold DeMorganFormula.toDAG
  split_ifs with h
  · have hw := compileDMtoDAG_wf n h (le_refl n) φ
    exact ⟨fun _ => hw.1, hw.2⟩
  · exact ⟨fun hc => by simp at hc, fun i hi => by simp at hi⟩

/-- `DeMorganFormula.toDAG` preserves Boolean evaluation identically. -/
theorem DeMorganFormula.eval_toDAG {n : Nat} (φ : DeMorganFormula n) :
    φ.toDAG.eval = φ.eval := by
  funext x
  unfold BoolDAG.eval DeMorganFormula.toDAG
  split_ifs with h
  · dsimp only
    refine compileDMtoDAG_eval φ x n h (le_refl n) ((List.finRange n).map x) (by simp) fun i => ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), List.getElem_map,
      List.getElem_finRange]
    rfl
  · dsimp only
    congr 1
    funext i
    exact False.elim (h (Nat.zero_lt_of_lt i.isLt))

/-- `DeMorganFormula.toDAG` uses at most `2 * φ.totalLeafSize - 1` gates. -/
theorem DeMorganFormula.toDAG_size_le {n : Nat} (φ : DeMorganFormula n) :
    φ.toDAG.size ≤ 2 * φ.totalLeafSize - 1 := by
  unfold BoolDAG.size DeMorganFormula.toDAG
  split_ifs
  · exact compileDMtoDAG_length_le n φ
  · simp

private def restrictBitFn {n : Nat} (f : BoolFn (n + 1)) (b : Bool) : BoolFn n :=
  fun y => f (Fin.cases b y)

private def liftTailDM {n : Nat} : DeMorganFormula n → DeMorganFormula (n + 1)
  | .const b => .const b
  | .lit i pos => .lit i.succ pos
  | .and l r => .and (liftTailDM l) (liftTailDM r)
  | .or l r => .or (liftTailDM l) (liftTailDM r)

private theorem eval_liftTailDM {n : Nat} (φ : DeMorganFormula n) (x : Fin (n + 1) → Bool) :
    (liftTailDM φ).eval x = φ.eval (fun j => x j.succ) := by
  induction φ with
  | const _ => rfl
  | lit _ pos => cases pos <;> rfl
  | and _ _ ihl ihr => simp [liftTailDM, DeMorganFormula.eval, ihl, ihr]
  | or _ _ ihl ihr => simp [liftTailDM, DeMorganFormula.eval, ihl, ihr]

/-- Every Boolean function `f : BoolFn n` is computed by some `DeMorganFormula n`. -/
theorem exists_deMorganFormula {n : Nat} (f : BoolFn n) :
    ∃ φ : DeMorganFormula n, φ.eval = f := by
  induction n with
  | zero =>
      refine ⟨.const (f Fin.elim0), funext fun x => ?_⟩
      have hx : x = Fin.elim0 := funext fun i => Fin.elim0 i
      rw [hx]; rfl
  | succ m ih =>
      obtain ⟨φ₀, h₀⟩ := ih (restrictBitFn f false)
      obtain ⟨φ₁, h₁⟩ := ih (restrictBitFn f true)
      refine ⟨.or (.and (.lit 0 true) (liftTailDM φ₁))
        (.and (.lit 0 false) (liftTailDM φ₀)), funext fun x => ?_⟩
      simp only [DeMorganFormula.eval, fnLit, ↓reduceIte, Bool.false_eq_true,
        eval_liftTailDM, h₀, h₁, restrictBitFn]
      have hx : x = Fin.cons (x 0) (fun j => x j.succ) :=
        funext (Fin.cases rfl (fun _ => rfl))
      cases hx0 : x 0 with
      | false =>
          have hx' : (fun i => Fin.cases false (fun j => x j.succ) i) = x := by
            funext i; exact Fin.cases (by simp [hx0]) (fun _ => rfl) i
          simp [hx']
      | true =>
          have hx' : (fun i => Fin.cases true (fun j => x j.succ) i) = x := by
            funext i; exact Fin.cases (by simp [hx0]) (fun _ => rfl) i
          simp [hx']

/-- Minimum De Morgan formula leaf size `L*(f)` over all `φ : DeMorganFormula n` with `φ.eval = f`. -/
noncomputable def minDeMorganLeafSize {n : Nat} (f : BoolFn n) : Nat :=
  sInf { k : Nat | ∃ φ : DeMorganFormula n, φ.eval = f ∧ φ.leafSize = k }

/-- `minDeMorganLeafSize f` is achieved by an explicit formula computing `f`. -/
theorem minDeMorganLeafSize_achievable {n : Nat} (f : BoolFn n) :
    ∃ φ : DeMorganFormula n, φ.eval = f ∧ φ.leafSize = minDeMorganLeafSize f := by
  have hne : { k : Nat | ∃ φ : DeMorganFormula n, φ.eval = f ∧ φ.leafSize = k }.Nonempty := by
    obtain ⟨φ, hφ⟩ := exists_deMorganFormula f
    exact ⟨φ.leafSize, φ, hφ, rfl⟩
  exact Nat.sInf_mem hne

/-- Any `φ : DeMorganFormula n` computing `f` satisfies `minDeMorganLeafSize f ≤ φ.leafSize`. -/
theorem minDeMorganLeafSize_le {n : Nat} {f : BoolFn n} (φ : DeMorganFormula n)
    (hφ : φ.eval = f) : minDeMorganLeafSize f ≤ φ.leafSize :=
  Nat.sInf_le ⟨φ, hφ, rfl⟩

/-- Minimum `B_2` formula leaf size `L_{B_2}(f)` over all `φ : B2Formula n` computing `f`. -/
noncomputable def minB2LeafSize {n : Nat} (f : BoolFn n) : Nat :=
  sInf { k : Nat | ∃ φ : B2Formula n, φ.eval = f ∧ φ.leafSize = k }

/-- Every `f : BoolFn n` admits a `B2Formula n` computing `f`. -/
theorem exists_b2Formula {n : Nat} (f : BoolFn n) : ∃ φ : B2Formula n, φ.eval = f := by
  obtain ⟨φ, hφ⟩ := exists_deMorganFormula f
  exact ⟨φ.toB2, by rw [DeMorganFormula.eval_toB2, hφ]⟩

/-- Any `φ : B2Formula n` computing `f` satisfies `minB2LeafSize f ≤ φ.leafSize`. -/
theorem minB2LeafSize_le {n : Nat} {f : BoolFn n} (φ : B2Formula n) (hφ : φ.eval = f) :
    minB2LeafSize f ≤ φ.leafSize :=
  Nat.sInf_le ⟨φ, hφ, rfl⟩

/-! ## Section 2: Formal Complexity Measures and Submodular Complexity Measures -/

/-- A formal complexity measure (subadditive measure) on `BoolFn n`: non-negative,
vanishing on constants `0` and `1`, bounded by `1` on literals, and subadditive under `∨` and `∧`. -/
structure FormalComplexityMeasure (n : Nat) : Type where
  -- Measure value assigned to each `n`-variable Boolean function.
  val : BoolFn n → ℝ
  -- Non-negativity on all Boolean functions.
  nonneg : ∀ f : BoolFn n, 0 ≤ val f
  -- Vanishing on constant `0`.
  zero_eq : val (fnZero n) = 0
  -- Vanishing on constant `1`.
  one_eq : val (fnOne n) = 0
  -- Unit upper bound on positive and negative literals.
  lit_le_one : ∀ (i : Fin n) (pos : Bool), val (fnLit i pos) ≤ 1
  -- Subadditivity under Boolean disjunction.
  or_le : ∀ f g : BoolFn n, val (fnOr f g) ≤ val f + val g
  -- Subadditivity under Boolean conjunction.
  and_le : ∀ f g : BoolFn n, val (fnAnd f g) ≤ val f + val g

/-- Alias emphasizing subadditivity over `{∨, ∧}`. -/
abbrev SubadditiveMeasure (n : Nat) : Type := FormalComplexityMeasure n

/-- Universal De Morgan formula lower-bound transfer: for any formal complexity measure `μ`
and any `DeMorganFormula n` computing `f`, `μ.val f ≤ φ.leafSize`. -/
theorem formalMeasure_le_leafSize {n : Nat} (μ : FormalComplexityMeasure n)
    {f : BoolFn n} (φ : DeMorganFormula n) (hφ : φ.eval = f) :
    μ.val f ≤ (φ.leafSize : ℝ) := by
  subst hφ
  induction φ with
  | const b =>
      cases b
      · rw [show (DeMorganFormula.const false).eval = fnZero n from rfl,
          DeMorganFormula.leafSize, Nat.cast_zero, μ.zero_eq]
      · rw [show (DeMorganFormula.const true).eval = fnOne n from rfl,
          DeMorganFormula.leafSize, Nat.cast_zero, μ.one_eq]
  | lit i pos =>
      simpa [DeMorganFormula.eval, DeMorganFormula.leafSize] using μ.lit_le_one i pos
  | and l r ihl ihr =>
      change μ.val (fnAnd l.eval r.eval) ≤ ((l.leafSize + r.leafSize : Nat) : ℝ)
      push_cast
      exact (μ.and_le l.eval r.eval).trans (add_le_add ihl ihr)
  | or l r ihl ihr =>
      change μ.val (fnOr l.eval r.eval) ≤ ((l.leafSize + r.leafSize : Nat) : ℝ)
      push_cast
      exact (μ.or_le l.eval r.eval).trans (add_le_add ihl ihr)

/-- General-formula lower-bound transfer via `GeneralFormula.toDeMorgan`. -/
theorem formalMeasure_le_generalLeafSize {n : Nat} (μ : FormalComplexityMeasure n)
    {f : BoolFn n} (φ : GeneralFormula n) (hφ : φ.eval = f) :
    μ.val f ≤ (φ.leafSize : ℝ) := by
  have h := formalMeasure_le_leafSize μ φ.toDeMorgan (by rw [GeneralFormula.eval_toDeMorgan, hφ])
  simpa using h

/-- Semantic minimal De Morgan formula lower-bound transfer: `μ.val f ≤ minDeMorganLeafSize f`. -/
theorem formalMeasure_le_minDeMorganLeafSize {n : Nat} (μ : FormalComplexityMeasure n)
    (f : BoolFn n) : μ.val f ≤ (minDeMorganLeafSize f : ℝ) := by
  obtain ⟨φ, hev, hsz⟩ := minDeMorganLeafSize_achievable f
  rw [← hsz]
  exact formalMeasure_le_leafSize μ φ hev

/-- Complement-invariant and full-basis `B_2` subadditive formal complexity measure. -/
structure B2FormalMeasure (n : Nat) extends FormalComplexityMeasure n where
  -- Subadditivity under arbitrary binary Boolean operations `op : Bool → Bool → Bool`.
  op_le : ∀ (op : B2Op) (f g : BoolFn n),
    val (fun x => op.eval (f x) (g x)) ≤ val f + val g

/-- Every `B2FormalMeasure n` lower-bounds `B2Formula.leafSize`. -/
theorem b2Measure_le_leafSize {n : Nat} (μ : B2FormalMeasure n)
    {f : BoolFn n} (φ : B2Formula n) (hφ : φ.eval = f) :
    μ.val f ≤ (φ.leafSize : ℝ) := by
  subst hφ
  induction φ with
  | const b =>
      cases b
      · rw [show (B2Formula.const false).eval = fnZero n from rfl,
          B2Formula.leafSize, Nat.cast_zero, μ.zero_eq]
      · rw [show (B2Formula.const true).eval = fnOne n from rfl,
          B2Formula.leafSize, Nat.cast_zero, μ.one_eq]
  | var i =>
      rw [show (B2Formula.var i).eval = fnLit i true from rfl,
        show ((B2Formula.var i).leafSize : ℝ) = 1 from by simp [B2Formula.leafSize]]
      exact μ.lit_le_one i true
  | gate op l r ihl ihr =>
      change μ.val (fun x => op.eval (l.eval x) (r.eval x)) ≤
        ((l.leafSize + r.leafSize : Nat) : ℝ)
      push_cast
      exact (μ.op_le op l.eval r.eval).trans (add_le_add ihl ihr)

/-- A submodular complexity measure on `BoolFn n` with literal ceiling `M`:
non-negative, vanishing on `0` and `1`, bounded by `M` on literals, and satisfying
`μ(f ∨ g) + μ(f ∧ g) ≤ μ(f) + μ(g)`. -/
structure WeightedSubmodularMeasure (n : Nat) (M : ℝ) : Type where
  -- Measure value assigned to each Boolean function.
  val : BoolFn n → ℝ
  -- Non-negativity on all Boolean functions.
  nonneg : ∀ f : BoolFn n, 0 ≤ val f
  -- Vanishing on constant `0`.
  zero_eq : val (fnZero n) = 0
  -- Vanishing on constant `1`.
  one_eq : val (fnOne n) = 0
  -- Literal upper bound `μ(x_i) ≤ M` and `μ(¬x_i) ≤ M`.
  lit_le : ∀ (i : Fin n) (pos : Bool), val (fnLit i pos) ≤ M
  -- Lattice submodularity `μ(f ∨ g) + μ(f ∧ g) ≤ μ(f) + μ(g)`.
  submod : ∀ f g : BoolFn n, val (fnOr f g) + val (fnAnd f g) ≤ val f + val g

/-- Standard unit-normalized submodular formal complexity measure (`M = 1`). -/
abbrev SubmodularMeasure (n : Nat) : Type := WeightedSubmodularMeasure n 1

/-- Every `SubmodularMeasure n` automatically induces a `FormalComplexityMeasure n`
(submodularity + non-negativity implies subadditivity under `∨` and `∧`). -/
def SubmodularMeasure.toFormalMeasure {n : Nat} (μ : SubmodularMeasure n) :
    FormalComplexityMeasure n where
  val := μ.val
  nonneg := μ.nonneg
  zero_eq := μ.zero_eq
  one_eq := μ.one_eq
  lit_le_one := μ.lit_le
  or_le f g := by linarith [μ.submod f g, μ.nonneg (fnAnd f g)]
  and_le f g := by linarith [μ.submod f g, μ.nonneg (fnOr f g)]

/-- Any `SubmodularMeasure n` lower-bounds De Morgan formula leaf size `L(φ)`. -/
theorem submodularMeasure_le_leafSize {n : Nat} (μ : SubmodularMeasure n)
    {f : BoolFn n} (φ : DeMorganFormula n) (hφ : φ.eval = f) :
    μ.val f ≤ (φ.leafSize : ℝ) :=
  formalMeasure_le_leafSize μ.toFormalMeasure φ hφ

/-- A complement-symmetric submodular complexity measure (`μ(¬f) = μ(f)`). -/
structure SymmetricSubmodularMeasure (n : Nat) extends SubmodularMeasure n where
  -- Complement symmetry `μ(¬f) = μ(f)`.
  symm : ∀ f : BoolFn n, val (fnNot f) = val f

/-- A monotone submodular complexity measure on `BoolFn n`: non-negative, vanishing at `0`,
bounded by `1` on positive variables, monotone under `fnLe`, and submodular. -/
structure MonotoneSubmodularMeasure (n : Nat) : Type where
  -- Measure value assigned to each Boolean function.
  val : BoolFn n → ℝ
  -- Non-negativity.
  nonneg : ∀ f : BoolFn n, 0 ≤ val f
  -- Vanishing at constant `0`.
  zero_eq : val (fnZero n) = 0
  -- Positive literal bound `μ(x_i) ≤ 1`.
  lit_pos_le_one : ∀ i : Fin n, val (fnVar i) ≤ 1
  -- Monotonicity under pointwise implication `f ≤ g`.
  mono : ∀ f g : BoolFn n, fnLe f g → val f ≤ val g
  -- Lattice submodularity.
  submod : ∀ f g : BoolFn n, val (fnOr f g) + val (fnAnd f g) ≤ val f + val g

/-- Finite disjunction of `fnVar` over a list of indices. -/
def varDisj {n : Nat} : List (Fin n) → BoolFn n
  | [] => fnZero n
  | i :: is => fnOr (fnVar i) (varDisj is)

private theorem varDisj_eval_true_iff {n : Nat} (is : List (Fin n)) (x : Fin n → Bool) :
    varDisj is x = true ↔ ∃ i ∈ is, x i = true := by
  induction is with
  | nil => simp [varDisj, fnZero]
  | cons a is ih =>
      simp only [varDisj, fnOr, fnVar, Bool.or_eq_true, ih]
      exact ⟨fun h => h.elim (fun ha => ⟨a, List.mem_cons_self, ha⟩)
        (fun ⟨j, hj, hxj⟩ => ⟨j, List.mem_cons_of_mem a hj, hxj⟩),
        fun ⟨j, hj, hxj⟩ => (List.mem_cons.mp hj).elim (fun heq => Or.inl (heq ▸ hxj))
          (fun hj' => Or.inr ⟨j, hj', hxj⟩)⟩

/-- Subadditive bound on `varDisj is` for any `MonotoneSubmodularMeasure`. -/
theorem monotoneSubmodular_varDisj_le {n : Nat} (μ : MonotoneSubmodularMeasure n)
    (is : List (Fin n)) : μ.val (varDisj is) ≤ (is.length : ℝ) := by
  induction is with
  | nil => simp [varDisj, μ.zero_eq]
  | cons a is ih =>
      simp only [varDisj, List.length_cons, Nat.cast_add, Nat.cast_one]
      have hs := μ.submod (fnVar a) (varDisj is)
      have hn := μ.nonneg (fnAnd (fnVar a) (varDisj is))
      have hl := μ.lit_pos_le_one a
      linarith

/-- **Monotone Submodular Dichotomy (Part 1):**
If a `MonotoneSubmodularMeasure` additionally satisfies `val (fnOne n) = 0`, it vanishes
identically everywhere; if it satisfies `val (fnLit i false) ≤ 1` for some `i`, then `val f ≤ 2`
everywhere; and without either extra hypothesis, every function vanishing at `0^n` obeys
`val f ≤ n`. -/
theorem monotoneSubmodular_collapse {n : Nat} (μ : MonotoneSubmodularMeasure n) :
    (μ.val (fnOne n) = 0 → ∀ f : BoolFn n, μ.val f = 0) ∧
    (∀ i : Fin n, μ.val (fnLit i false) ≤ 1 → ∀ f : BoolFn n, μ.val f ≤ 2) ∧
    (∀ f : BoolFn n, f (fun _ => false) = false → μ.val f ≤ (n : ℝ)) := by
  refine ⟨fun h1 f => ?_, fun i hi f => ?_, fun f hf0 => ?_⟩
  · have hle := μ.mono f (fnOne n) (fnLe_one f)
    have hge := μ.nonneg f
    linarith
  · have hsum := μ.submod (fnLit i true) (fnLit i false)
    have hor : fnOr (fnLit i true) (fnLit i false) = fnOne n := by
      funext x; simp only [fnOr, fnLit, fnOne]; cases x i <;> rfl
    rw [hor, fnLit_true] at hsum
    have hle := μ.mono f (fnOne n) (fnLe_one f)
    have hn := μ.nonneg (fnAnd (fnLit i true) (fnLit i false))
    rw [fnLit_true] at hn
    have hpos := μ.lit_pos_le_one i
    linarith
  · have hle_disj : fnLe f (varDisj (List.finRange n)) := by
      intro x hfx
      rw [varDisj_eval_true_iff]
      by_contra hnone
      push Not at hnone
      have hx0 : x = (fun _ => false) := by
        funext j
        exact Bool.eq_false_iff.mpr (hnone j (List.mem_finRange j))
      rw [hx0, hf0] at hfx
      cases hfx
    have hm := μ.mono f (varDisj (List.finRange n)) hle_disj
    have hd := monotoneSubmodular_varDisj_le μ (List.finRange n)
    simp only [List.length_finRange] at hd
    exact hm.trans hd

/-! ## Section 3: Fundamental Submodular Identities and Closure Properties -/

/-- **Diminishing Marginal Returns (Disjoint Extension):**
For any submodular measure `μ` (even without monotonicity), whenever `g ≤ f` and `f ∧ h ≤ g`
(in particular when `h` is disjoint from `f`), `μ(f ∨ h) - μ(f) ≤ μ(g ∨ h) - μ(g)`. -/
theorem submod_diminishing_returns_disjoint {n : Nat} {M : ℝ}
    (μ : WeightedSubmodularMeasure n M) {f g h : BoolFn n}
    (hgf : fnLe g f) (hdisj : fnLe (fnAnd f h) g) :
    μ.val (fnOr f h) - μ.val f ≤ μ.val (fnOr g h) - μ.val g := by
  have hs := μ.submod f (fnOr g h)
  have hor_eq : fnOr f (fnOr g h) = fnOr f h := by
    apply fnLe_antisymm
    · intro x hx
      simp only [fnOr, Bool.or_eq_true] at hx ⊢
      rcases hx with hf | (hg | hh)
      · exact Or.inl hf
      · exact Or.inl (hgf x hg)
      · exact Or.inr hh
    · intro x hx
      simp only [fnOr, Bool.or_eq_true] at hx ⊢
      rcases hx with hf | hh
      · exact Or.inl hf
      · exact Or.inr (Or.inr hh)
  have hand_eq : fnAnd f (fnOr g h) = g := by
    apply fnLe_antisymm
    · intro x hx
      simp only [fnAnd, fnOr, Bool.and_eq_true, Bool.or_eq_true] at hx
      rcases hx with ⟨hf, hg | hh⟩
      · exact hg
      · exact hdisj x (Bool.and_eq_true_iff.mpr ⟨hf, hh⟩)
    · intro x hg
      simp only [fnAnd, fnOr, Bool.and_eq_true, Bool.or_eq_true]
      exact ⟨hgf x hg, Or.inl hg⟩
  rw [hor_eq, hand_eq] at hs
  linarith

/-- **Diminishing Marginal Returns (Monotone Submodular Case):**
For any `MonotoneSubmodularMeasure n`, `g ≤ f` implies `μ(f ∨ h) - μ(f) ≤ μ(g ∨ h) - μ(g)`
for every `h : BoolFn n`. -/
theorem monotone_submod_diminishing_returns {n : Nat}
    (μ : MonotoneSubmodularMeasure n) {f g h : BoolFn n} (hgf : fnLe g f) :
    μ.val (fnOr f h) - μ.val f ≤ μ.val (fnOr g h) - μ.val g := by
  have hs := μ.submod f (fnOr g h)
  have hor_eq : fnOr f (fnOr g h) = fnOr f h := by
    apply fnLe_antisymm
    · intro x hx
      simp only [fnOr, Bool.or_eq_true] at hx ⊢
      rcases hx with hf | (hg | hh)
      · exact Or.inl hf
      · exact Or.inl (hgf x hg)
      · exact Or.inr hh
    · intro x hx
      simp only [fnOr, Bool.or_eq_true] at hx ⊢
      exact hx.elim Or.inl (fun hh => Or.inr (Or.inr hh))
  have hg_le : fnLe g (fnAnd f (fnOr g h)) := fun x hg => by
    simp only [fnAnd, fnOr, Bool.and_eq_true, Bool.or_eq_true]
    exact ⟨hgf x hg, Or.inl hg⟩
  have hm := μ.mono g (fnAnd f (fnOr g h)) hg_le
  rw [hor_eq] at hs
  linarith

/-- Finite list-disjunction of Boolean functions. -/
def listOr {n : Nat} : List (BoolFn n) → BoolFn n
  | [] => fnZero n
  | f :: fs => fnOr f (listOr fs)

/-- Finite list-conjunction of Boolean functions. -/
def listAnd {n : Nat} : List (BoolFn n) → BoolFn n
  | [] => fnOne n
  | f :: fs => fnAnd f (listAnd fs)

/-- Finite-join subadditivity for any `WeightedSubmodularMeasure`. -/
theorem submod_listOr_le {n : Nat} {M : ℝ} (μ : WeightedSubmodularMeasure n M) :
    ∀ fs : List (BoolFn n), μ.val (listOr fs) ≤ (fs.map μ.val).sum
  | [] => by simp [listOr, μ.zero_eq]
  | f :: fs => by
      simp only [listOr, List.map_cons, List.sum_cons]
      have hs := μ.submod f (listOr fs)
      have hn := μ.nonneg (fnAnd f (listOr fs))
      have ih := submod_listOr_le μ fs
      linarith

/-- Finite-meet subadditivity for any `WeightedSubmodularMeasure`. -/
theorem submod_listAnd_le {n : Nat} {M : ℝ} (μ : WeightedSubmodularMeasure n M) :
    ∀ fs : List (BoolFn n), μ.val (listAnd fs) ≤ (fs.map μ.val).sum
  | [] => by simp [listAnd, μ.one_eq]
  | f :: fs => by
      simp only [listAnd, List.map_cons, List.sum_cons]
      have hs := μ.submod f (listAnd fs)
      have hn := μ.nonneg (fnOr f (listAnd fs))
      have ih := submod_listAnd_le μ fs
      linarith

/-- Pointwise sum of two weighted submodular measures is weighted submodular. -/
def WeightedSubmodularMeasure.add {n : Nat} {M₁ M₂ : ℝ}
    (μ₁ : WeightedSubmodularMeasure n M₁) (μ₂ : WeightedSubmodularMeasure n M₂) :
    WeightedSubmodularMeasure n (M₁ + M₂) where
  val f := μ₁.val f + μ₂.val f
  nonneg f := add_nonneg (μ₁.nonneg f) (μ₂.nonneg f)
  zero_eq := by simp [μ₁.zero_eq, μ₂.zero_eq]
  one_eq := by simp [μ₁.one_eq, μ₂.one_eq]
  lit_le i pos := add_le_add (μ₁.lit_le i pos) (μ₂.lit_le i pos)
  submod f g := by
    have h1 := μ₁.submod f g
    have h2 := μ₂.submod f g
    linarith

/-- Non-negative scalar multiple of a weighted submodular measure. -/
def WeightedSubmodularMeasure.smul {n : Nat} {M : ℝ} (c : ℝ) (hc : 0 ≤ c)
    (μ : WeightedSubmodularMeasure n M) : WeightedSubmodularMeasure n (c * M) where
  val f := c * μ.val f
  nonneg f := mul_nonneg hc (μ.nonneg f)
  zero_eq := by simp [μ.zero_eq]
  one_eq := by simp [μ.one_eq]
  lit_le i pos := mul_le_mul_of_nonneg_left (μ.lit_le i pos) hc
  submod f g := by
    have h := mul_le_mul_of_nonneg_left (μ.submod f g) hc
    linarith

/-- Complement dual `f ↦ μ(¬f)` of a weighted submodular measure is weighted submodular. -/
def WeightedSubmodularMeasure.dual {n : Nat} {M : ℝ}
    (μ : WeightedSubmodularMeasure n M) : WeightedSubmodularMeasure n M where
  val f := μ.val (fnNot f)
  nonneg f := μ.nonneg (fnNot f)
  zero_eq := by rw [fnNot_fnZero, μ.one_eq]
  one_eq := by rw [fnNot_fnOne, μ.zero_eq]
  lit_le i pos := by rw [fnNot_fnLit]; exact μ.lit_le i (!pos)
  submod f g := by
    rw [fnNot_fnOr, fnNot_fnAnd, add_comm]
    exact μ.submod (fnNot f) (fnNot g)

/-- Restriction of a Boolean function `g : BoolFn n` to `BoolFn (n + 1)` via inserting bit `b` at `k`. -/
def insertBit {n : Nat} (k : Fin (n + 1)) (b : Bool) (x : Fin n → Bool) : Fin (n + 1) → Bool :=
  Fin.insertNth k b x

/-- Embed an `n`-variable function into `(n + 1)` variables by ignoring coordinate `k` (`x_k = b`). -/
def liftFixBit {n : Nat} (k : Fin (n + 1)) (g : BoolFn n) : BoolFn (n + 1) :=
  fun y => g (Fin.removeNth k y)

/-- `liftFixBit k` commutes with `fnOr`, `fnAnd`, `fnNot`, constants, and literals. -/
@[simp] theorem liftFixBit_fnZero {n : Nat} (k : Fin (n + 1)) :
    liftFixBit k (fnZero n) = fnZero (n + 1) := rfl

/-- `liftFixBit k` preserves `fnOne`. -/
@[simp] theorem liftFixBit_fnOne {n : Nat} (k : Fin (n + 1)) :
    liftFixBit k (fnOne n) = fnOne (n + 1) := rfl

/-- `liftFixBit k` preserves `fnOr`. -/
@[simp] theorem liftFixBit_fnOr {n : Nat} (k : Fin (n + 1)) (f g : BoolFn n) :
    liftFixBit k (fnOr f g) = fnOr (liftFixBit k f) (liftFixBit k g) := rfl

/-- `liftFixBit k` preserves `fnAnd`. -/
@[simp] theorem liftFixBit_fnAnd {n : Nat} (k : Fin (n + 1)) (f g : BoolFn n) :
    liftFixBit k (fnAnd f g) = fnAnd (liftFixBit k f) (liftFixBit k g) := rfl

/-- `liftFixBit k` sends `fnLit i pos` to `fnLit (k.succAbove i) pos`. -/
@[simp] theorem liftFixBit_fnLit {n : Nat} (k : Fin (n + 1)) (i : Fin n) (pos : Bool) :
    liftFixBit k (fnLit i pos) = fnLit (k.succAbove i) pos := by
  funext y
  cases pos <;> simp [liftFixBit, fnLit, Fin.removeNth_apply]

/-- Pulling back a weighted submodular measure from `n + 1` variables to `n` variables along
`liftFixBit k` preserves weighted submodularity. -/
def WeightedSubmodularMeasure.pullback {n : Nat} {M : ℝ} (k : Fin (n + 1))
    (μ : WeightedSubmodularMeasure (n + 1) M) : WeightedSubmodularMeasure n M where
  val g := μ.val (liftFixBit k g)
  nonneg g := μ.nonneg _
  zero_eq := by rw [liftFixBit_fnZero, μ.zero_eq]
  one_eq := by rw [liftFixBit_fnOne, μ.one_eq]
  lit_le i pos := by rw [liftFixBit_fnLit]; exact μ.lit_le (k.succAbove i) pos
  submod f g := by rw [liftFixBit_fnOr, liftFixBit_fnAnd]; exact μ.submod _ _

/-! ## Section 4: Canonical Submodular Complexity Measures -/

/-! ### 4.1 Matroid Rank Connectivity and Linear Subspace Rank Over Arbitrary Fields -/

/-- Abstract non-negative, monotone, submodular rank function on `BoolFn n` vanishing at `0`. -/
structure SubmodularRankFn (n : Nat) : Type where
  -- Rank function on `BoolFn n`.
  rank : BoolFn n → ℝ
  -- Empty function has rank `0`.
  rank_zero : rank (fnZero n) = 0
  -- Non-negativity of rank.
  rank_nonneg : ∀ f : BoolFn n, 0 ≤ rank f
  -- Monotonicity under pointwise implication `f ≤ g`.
  rank_mono : ∀ f g : BoolFn n, fnLe f g → rank f ≤ rank g
  -- Submodularity `r(f ∨ g) + r(f ∧ g) ≤ r(f) + r(g)`.
  rank_submod : ∀ f g : BoolFn n, rank (fnOr f g) + rank (fnAnd f g) ≤ rank f + rank g

/-- Connectivity function `λ_r(f) := r(f) + r(¬f) - r(1)` associated to a `SubmodularRankFn`. -/
def matroidConnVal {n : Nat} (r : SubmodularRankFn n) (f : BoolFn n) : ℝ :=
  r.rank f + r.rank (fnNot f) - r.rank (fnOne n)

/-- Non-negativity of `matroidConnVal`. -/
theorem matroidConnVal_nonneg {n : Nat} (r : SubmodularRankFn n) (f : BoolFn n) :
    0 ≤ matroidConnVal r f := by
  have hs := r.rank_submod f (fnNot f)
  rw [fnOr_not_self, fnAnd_not_self, r.rank_zero] at hs
  unfold matroidConnVal
  linarith

/-- `matroidConnVal` vanishes on `0` and `1`. -/
theorem matroidConnVal_const {n : Nat} (r : SubmodularRankFn n) :
    matroidConnVal r (fnZero n) = 0 ∧ matroidConnVal r (fnOne n) = 0 := by
  unfold matroidConnVal
  rw [fnNot_fnZero, fnNot_fnOne, r.rank_zero]
  exact ⟨by ring, by ring⟩

/-- `matroidConnVal` is complement-symmetric. -/
theorem matroidConnVal_symm {n : Nat} (r : SubmodularRankFn n) (f : BoolFn n) :
    matroidConnVal r (fnNot f) = matroidConnVal r f := by
  unfold matroidConnVal
  rw [fnNot_fnNot, add_comm (r.rank (fnNot f))]

/-- `matroidConnVal` is submodular. -/
theorem matroidConnVal_submod {n : Nat} (r : SubmodularRankFn n) (f g : BoolFn n) :
    matroidConnVal r (fnOr f g) + matroidConnVal r (fnAnd f g) ≤
      matroidConnVal r f + matroidConnVal r g := by
  have h1 := r.rank_submod f g
  have h2 := r.rank_submod (fnNot f) (fnNot g)
  rw [← fnNot_fnAnd, ← fnNot_fnOr] at h2
  unfold matroidConnVal
  linarith

private theorem le_listFoldl_max (xs : List ℝ) (init : ℝ) :
    init ≤ xs.foldl max init ∧ ∀ a ∈ xs, a ≤ xs.foldl max init := by
  induction xs generalizing init with
  | nil => exact ⟨le_refl init, fun _ h => by cases h⟩
  | cons x xs ih =>
      simp only [List.foldl_cons]
      have ⟨h1, h2⟩ := ih (max init x)
      refine ⟨(le_max_left init x).trans h1, fun a ha => ?_⟩
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact (le_max_right init a).trans h1
      · exact h2 a ha'

/-- Normalized literal ceiling `max 1 (max_{ℓ} μ(ℓ))` across all literals `x_i, ¬x_i`. -/
def litMaxBound {n : Nat} (μ : BoolFn n → ℝ) : ℝ :=
  ((List.finRange n).flatMap fun i => [μ (fnLit i true), μ (fnLit i false)]).foldl max 1

/-- `1 ≤ litMaxBound μ` always holds, and every literal value is bounded by `litMaxBound μ`. -/
theorem litMaxBound_spec {n : Nat} (μ : BoolFn n → ℝ) :
    1 ≤ litMaxBound μ ∧ ∀ (i : Fin n) (pos : Bool), μ (fnLit i pos) ≤ litMaxBound μ := by
  have ⟨h1, h2⟩ := le_listFoldl_max
    ((List.finRange n).flatMap fun i => [μ (fnLit i true), μ (fnLit i false)]) 1
  refine ⟨h1, fun i pos => h2 _ ?_⟩
  refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩
  cases pos <;> simp

/-- Normalized `SymmetricSubmodularMeasure n` induced by any `SubmodularRankFn n`. -/
noncomputable def matroidConnMeasure {n : Nat} (r : SubmodularRankFn n) :
    SymmetricSubmodularMeasure n :=
  let c := litMaxBound (matroidConnVal r)
  have hc1 : 1 ≤ c := (litMaxBound_spec (matroidConnVal r)).1
  have hc0 : 0 < c := by linarith
  { val := fun f => matroidConnVal r f / c
    nonneg := fun f => div_nonneg (matroidConnVal_nonneg r f) hc0.le
    zero_eq := by rw [(matroidConnVal_const r).1, zero_div]
    one_eq := by rw [(matroidConnVal_const r).2, zero_div]
    lit_le := fun i pos => (div_le_one hc0).mpr ((litMaxBound_spec (matroidConnVal r)).2 i pos)
    submod := fun f g => by
      have h := div_le_div_of_nonneg_right (matroidConnVal_submod r f g) hc0.le
      simpa [add_div] using h
    symm := fun f => by rw [matroidConnVal_symm r f] }

/-- Submodule spanned by `vec x` over inputs `x` satisfying `f x = true`. -/
noncomputable def fnSpan {n : Nat} {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (vec : (Fin n → Bool) → V) (f : BoolFn n) : Submodule F V :=
  Submodule.span F (vec '' {x : Fin n → Bool | f x = true})

/-- `SubmodularRankFn n` induced by `Module.finrank F` of `fnSpan vec f` over any field `F`. -/
noncomputable def linearSubspaceRankFn {n : Nat} {F V : Type*}
    [Field F] [AddCommGroup V] [Module F V] [Module.Finite F V]
    (vec : (Fin n → Bool) → V) : SubmodularRankFn n where
  rank f := (Module.finrank F (fnSpan vec f) : ℝ)
  rank_zero := by
    have hempty : {x : Fin n → Bool | fnZero n x = true} = ∅ := by
      ext x; simp [fnZero]
    have hbot : fnSpan (F := F) (V := V) vec (fnZero n) = ⊥ := by
      unfold fnSpan
      rw [hempty, Set.image_empty, Submodule.span_empty]
    have hle : Module.finrank F (fnSpan (F := F) (V := V) vec (fnZero n)) ≤
        Module.finrank F (⊥ : Submodule F V) := Submodule.finrank_mono hbot.le
    have hbot0 : Module.finrank F (⊥ : Submodule F V) = 0 := by simp
    rw [hbot0] at hle
    rw [Nat.le_zero.mp hle, Nat.cast_zero]
  rank_nonneg f := Nat.cast_nonneg _
  rank_mono f g hfg := by
    have hsub : {x : Fin n → Bool | f x = true} ⊆ {x : Fin n → Bool | g x = true} :=
      fun x hx => hfg x hx
    have hle : fnSpan (F := F) vec f ≤ fnSpan vec g :=
      Submodule.span_mono (Set.image_mono hsub)
    exact Nat.cast_le.mpr (Submodule.finrank_mono hle)
  rank_submod f g := by
    have hor : {x : Fin n → Bool | fnOr f g x = true} =
        {x : Fin n → Bool | f x = true} ∪ {x : Fin n → Bool | g x = true} := by
      ext x; simp [fnOr, Bool.or_eq_true]
    have hsup : fnSpan (F := F) vec (fnOr f g) = fnSpan vec f ⊔ fnSpan vec g := by
      unfold fnSpan
      rw [hor, Set.image_union, Submodule.span_union]
    have hinf : fnSpan (F := F) vec (fnAnd f g) ≤ fnSpan vec f ⊓ fnSpan vec g := by
      unfold fnSpan
      rw [Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      have hx' := Bool.and_eq_true_iff.mp hx
      exact ⟨Submodule.subset_span ⟨x, hx'.1, rfl⟩, Submodule.subset_span ⟨x, hx'.2, rfl⟩⟩
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (fnSpan (F := F) vec f)
      (fnSpan (F := F) vec g)
    have hmono := Submodule.finrank_mono hinf
    have hnat : Module.finrank F (fnSpan (F := F) vec (fnOr f g)) +
        Module.finrank F (fnSpan (F := F) vec (fnAnd f g)) ≤
        Module.finrank F (fnSpan (F := F) vec f) + Module.finrank F (fnSpan (F := F) vec g) := by
      rw [hsup]; omega
    rw [← Nat.cast_add, ← Nat.cast_add]
    exact Nat.cast_le.mpr hnat

/-- Razborov's matrix restriction `A_g` keeping entry `(u, v)` iff `g (πU u) = true`
and `g (πV v) = false`. -/
def funcMat {n : Nat} {U V F : Type*} [Zero F]
    (A : Matrix U V F) (πU : U → Fin n → Bool) (πV : V → Fin n → Bool)
    (g : BoolFn n) : Matrix U V F :=
  Matrix.of fun u v => if g (πU u) && !(g (πV v)) then A u v else 0

private def rectMat {U V F : Type*} [Zero F] (A : Matrix U V F)
    (R : U → Bool) (C : V → Bool) : Matrix U V F :=
  Matrix.of fun u v => if R u && C v then A u v else 0

private theorem rectMat_transpose {U V F : Type*} [Zero F]
    (A : Matrix U V F) (R : U → Bool) (C : V → Bool) :
    (rectMat A R C).transpose = rectMat A.transpose C R := by
  ext v u; simp [rectMat, Bool.and_comm]

private theorem span_row_rectMat {U V F : Type*} [Fintype U] [Fintype V] [Field F]
    (A : Matrix U V F) (R : U → Bool) (C : V → Bool) :
    Submodule.span F (Set.range (rectMat A R C).row) =
      Submodule.span F ((fun u => (rectMat A (fun _ => true) C).row u) '' {u | R u = true}) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨u, rfl⟩
    by_cases hu : R u = true
    · refine Submodule.subset_span ⟨u, hu, ?_⟩
      ext v; simp [rectMat, hu]
    · have hzero : (rectMat A R C).row u = 0 := by ext v; simp [rectMat, hu]
      rw [hzero]; exact Submodule.zero_mem _
  · rw [Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    have hu' : R u = true := hu
    refine Submodule.subset_span ⟨u, ?_⟩
    ext v; simp [rectMat, hu']

private theorem rank_rectMat_row_union {U V F : Type*} [Fintype U] [Fintype V] [Field F]
    (A : Matrix U V F) (R₁ R₂ : U → Bool) (C : V → Bool) :
    (rectMat A (fun u => R₁ u || R₂ u) C).rank +
        (rectMat A (fun u => R₁ u && R₂ u) C).rank ≤
      (rectMat A R₁ C).rank + (rectMat A R₂ C).rank := by
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row,
    Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
  rw [span_row_rectMat, span_row_rectMat, span_row_rectMat, span_row_rectMat]
  let f : U → (V → F) := fun u => (rectMat A (fun _ => true) C).row u
  let W₁ : Submodule F (V → F) := Submodule.span F (f '' {u | R₁ u = true})
  let W₂ : Submodule F (V → F) := Submodule.span F (f '' {u | R₂ u = true})
  have hsup : Submodule.span F (f '' {u | (R₁ u || R₂ u) = true}) = W₁ ⊔ W₂ := by
    have hset : {u | (R₁ u || R₂ u) = true} = {u | R₁ u = true} ∪ {u | R₂ u = true} := by
      ext u; simp [Bool.or_eq_true]
    rw [hset, Set.image_union, Submodule.span_union]
  have hinf : Submodule.span F (f '' {u | (R₁ u && R₂ u) = true}) ≤ W₁ ⊓ W₂ := by
    rw [Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    have h12 := Bool.and_eq_true_iff.mp hu
    exact ⟨Submodule.subset_span ⟨u, h12.1, rfl⟩, Submodule.subset_span ⟨u, h12.2, rfl⟩⟩
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
  have hmono := Submodule.finrank_mono hinf
  change Module.finrank F (Submodule.span F (f '' {u | (R₁ u || R₂ u) = true})) +
      Module.finrank F (Submodule.span F (f '' {u | (R₁ u && R₂ u) = true})) ≤
    Module.finrank F W₁ + Module.finrank F W₂
  rw [hsup]; omega

private theorem rank_rectMat_col_union {U V F : Type*} [Fintype U] [Fintype V] [Field F]
    (A : Matrix U V F) (R : U → Bool) (C₁ C₂ : V → Bool) :
    (rectMat A R (fun v => C₁ v || C₂ v)).rank +
        (rectMat A R (fun v => C₁ v && C₂ v)).rank ≤
      (rectMat A R C₁).rank + (rectMat A R C₂).rank := by
  have h := rank_rectMat_row_union A.transpose C₁ C₂ R
  simpa only [← rectMat_transpose, Matrix.rank_transpose] using h

private theorem rank_rectMat_corner {U V F : Type*} [Fintype U] [Fintype V] [Field F]
    (A : Matrix U V F) {R' R : U → Bool} {C' C : V → Bool}
    (hR : ∀ u, R' u = true → R u = true) (hC : ∀ v, C' v = true → C v = true) :
    (rectMat A R C').rank + (rectMat A R' C).rank ≤
      (rectMat A R C).rank + (rectMat A R' C').rank := by
  let M : Matrix U V F := rectMat A R C
  let MR : Matrix U V F := rectMat A R C'
  let MC : Matrix U V F := rectMat A R' C
  let M0 : Matrix U V F := rectMat A R' C'
  let π : (U → F) →ₗ[F] (U → F) :=
    { toFun := fun w u => if R' u then w u else 0
      map_add' := fun x y => by ext u; by_cases h : R' u = true <;> simp [h]
      map_smul' := fun c x => by ext u; by_cases h : R' u = true <;> simp [h] }
  let W : Submodule F (U → F) := LinearMap.range M.mulVecLin
  let W₁ : Submodule F (U → F) := LinearMap.range MR.mulVecLin
  have hW₁_le_W : W₁ ≤ W := by
    rintro _ ⟨x, rfl⟩
    refine ⟨fun v => if C' v then x v else 0, ?_⟩
    ext u
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M, MR, rectMat, Matrix.of_apply]
    refine Finset.sum_congr rfl fun v _ => ?_
    cases hcv : C' v with
    | false => simp
    | true => simp [hC v hcv]
  have hπ_M : ∀ x : V → F, π (M.mulVecLin x) = MC.mulVecLin x := fun x => by
    ext u
    simp only [π, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVecLin_apply, Matrix.mulVec,
      dotProduct, M, MC, rectMat, Matrix.of_apply]
    cases hr : R' u with
    | false => simp
    | true => simp [hR u hr]
  have hπ_MR : ∀ x : V → F, π (MR.mulVecLin x) = M0.mulVecLin x := fun x => by
    ext u
    simp only [π, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVecLin_apply, Matrix.mulVec,
      dotProduct, MR, M0, rectMat, Matrix.of_apply]
    cases hr : R' u with
    | false => simp
    | true => simp [hR u hr]
  have hrange_W : LinearMap.range (π.domRestrict W) = LinearMap.range MC.mulVecLin := by
    ext y
    simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, Subtype.exists]
    exact ⟨fun ⟨_, ⟨x, rfl⟩, h⟩ => ⟨x, h ▸ (hπ_M x).symm⟩,
      fun ⟨x, h⟩ => ⟨M.mulVecLin x, ⟨x, rfl⟩, h ▸ hπ_M x⟩⟩
  have hrange_W₁ : LinearMap.range (π.domRestrict W₁) = LinearMap.range M0.mulVecLin := by
    ext y
    simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, Subtype.exists]
    exact ⟨fun ⟨_, ⟨x, rfl⟩, h⟩ => ⟨x, h ▸ (hπ_MR x).symm⟩,
      fun ⟨x, h⟩ => ⟨MR.mulVecLin x, ⟨x, rfl⟩, h ▸ hπ_MR x⟩⟩
  have hrn_W := LinearMap.finrank_range_add_finrank_ker (π.domRestrict W)
  have hrn_W₁ := LinearMap.finrank_range_add_finrank_ker (π.domRestrict W₁)
  rw [hrange_W] at hrn_W
  rw [hrange_W₁] at hrn_W₁
  let incl : LinearMap.ker (π.domRestrict W₁) →ₗ[F] LinearMap.ker (π.domRestrict W) :=
    { toFun := fun ⟨⟨v, hv₁⟩, hker⟩ => ⟨⟨v, hW₁_le_W hv₁⟩, hker⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective incl := fun x y h => by
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z => z.1.1) h
  have hker_le := LinearMap.finrank_le_finrank_of_injective hinj
  change Module.finrank F W₁ + Module.finrank F (LinearMap.range MC.mulVecLin) ≤
    Module.finrank F W + Module.finrank F (LinearMap.range M0.mulVecLin)
  omega

/-- Over **every** field `F`, `g ↦ (funcMat A πU πV g).rank` is submodular. -/
theorem matrixRank_submod {n : Nat} {U V F : Type*} [Fintype U] [Fintype V] [Field F]
    (A : Matrix U V F) (πU : U → Fin n → Bool) (πV : V → Fin n → Bool)
    (g₁ g₂ : BoolFn n) :
    (funcMat A πU πV (fnOr g₁ g₂)).rank + (funcMat A πU πV (fnAnd g₁ g₂)).rank ≤
      (funcMat A πU πV g₁).rank + (funcMat A πU πV g₂).rank := by
  let R₁ : U → Bool := fun u => g₁ (πU u)
  let R₂ : U → Bool := fun u => g₂ (πU u)
  let C₁ : V → Bool := fun v => !(g₁ (πV v))
  let C₂ : V → Bool := fun v => !(g₂ (πV v))
  have hor_eq : funcMat A πU πV (fnOr g₁ g₂) =
      rectMat A (fun u => R₁ u || R₂ u) (fun v => C₁ v && C₂ v) := by
    ext u v; simp [funcMat, rectMat, fnOr, R₁, R₂, C₁, C₂, Bool.not_or]
  have hand_eq : funcMat A πU πV (fnAnd g₁ g₂) =
      rectMat A (fun u => R₁ u && R₂ u) (fun v => C₁ v || C₂ v) := by
    ext u v; simp [funcMat, rectMat, fnAnd, R₁, R₂, C₁, C₂, Bool.not_and]
  have h1 := rank_rectMat_row_union A R₁ R₂ (fun v => C₁ v && C₂ v)
  have h2 := rank_rectMat_col_union A (fun u => R₁ u && R₂ u) C₁ C₂
  have h3 := rank_rectMat_corner A (R' := fun u => R₁ u && R₂ u) (R := R₁)
    (C' := fun v => C₁ v && C₂ v) (C := C₁)
    (fun u hu => (Bool.and_eq_true_iff.mp hu).1)
    (fun v hv => (Bool.and_eq_true_iff.mp hv).1)
  have h4 := rank_rectMat_corner A (R' := fun u => R₁ u && R₂ u) (R := R₂)
    (C' := fun v => C₁ v && C₂ v) (C := C₂)
    (fun u hu => (Bool.and_eq_true_iff.mp hu).2)
    (fun v hv => (Bool.and_eq_true_iff.mp hv).2)
  rw [hor_eq, hand_eq]
  change (rectMat A (fun u => R₁ u || R₂ u) (fun v => C₁ v && C₂ v)).rank +
      (rectMat A (fun u => R₁ u && R₂ u) (fun v => C₁ v || C₂ v)).rank ≤
    (rectMat A R₁ C₁).rank + (rectMat A R₂ C₂).rank
  omega

/-- Normalized `SubmodularMeasure n` induced by Razborov's matrix rank over any field `F`. -/
noncomputable def matrixRankMeasure {n : Nat} {U V F : Type*}
    [Fintype U] [Fintype V] [Field F]
    (A : Matrix U V F) (πU : U → Fin n → Bool) (πV : V → Fin n → Bool) :
    SubmodularMeasure n :=
  let raw : BoolFn n → ℝ := fun g => ((funcMat A πU πV g).rank : ℝ)
  let c := litMaxBound raw
  have hc1 : 1 ≤ c := (litMaxBound_spec raw).1
  have hc0 : 0 < c := by linarith
  { val := fun g => raw g / c
    nonneg := fun g => div_nonneg (Nat.cast_nonneg _) hc0.le
    zero_eq := by
      have hz : funcMat A πU πV (fnZero n) = 0 := by ext u v; simp [funcMat, fnZero]
      simp [raw, hz]
    one_eq := by
      have ho : funcMat A πU πV (fnOne n) = 0 := by ext u v; simp [funcMat, fnOne]
      simp [raw, ho]
    lit_le := fun i pos => (div_le_one hc0).mpr ((litMaxBound_spec raw).2 i pos)
    submod := fun g₁ g₂ => by
      have hnat := matrixRank_submod A πU πV g₁ g₂
      have hr : raw (fnOr g₁ g₂) + raw (fnAnd g₁ g₂) ≤ raw g₁ + raw g₂ := by
        simp only [raw, ← Nat.cast_add]
        exact Nat.cast_le.mpr hnat
      have hd := div_le_div_of_nonneg_right hr hc0.le
      simpa [add_div] using hd }

/-! ### 4.2 Shannon Entropy and Symmetric Mutual-Information Submodular Measure -/

/-- Discrete probability distribution on a finite type `α`. -/
structure ProbDist (α : Type*) [Fintype α] : Type _ where
  -- Point mass function.
  p : α → ℝ
  -- Non-negativity of probabilities.
  nonneg : ∀ a : α, 0 ≤ p a
  -- Normalization to total probability `1`.
  sum_eq_one : ∑ a : α, p a = 1

/-- Coordinate-masked projection `maskVec T z` zeroing bits outside `T : Finset (Fin m)`. -/
def maskVec {m : Nat} (T : Finset (Fin m)) (z : Fin m → Bool) : Fin m → Bool :=
  fun j => if j ∈ T then z j else false

private theorem maskVec_idem {m : Nat} {A B : Finset (Fin m)} (hab : A ⊆ B)
    (z : Fin m → Bool) : maskVec A (maskVec B z) = maskVec A z := by
  ext j
  by_cases hjA : j ∈ A
  · simp [maskVec, hjA, hab hjA]
  · simp [maskVec, hjA]

private theorem maskVec_union_inj {m : Nat} (A B : Finset (Fin m))
    {u₁ u₂ : Fin m → Bool}
    (hu₁ : ∃ z, maskVec (A ∪ B) z = u₁) (hu₂ : ∃ z, maskVec (A ∪ B) z = u₂)
    (hA : maskVec A u₁ = maskVec A u₂) (hB : maskVec B u₁ = maskVec B u₂) :
    u₁ = u₂ := by
  obtain ⟨z₁, rfl⟩ := hu₁
  obtain ⟨z₂, rfl⟩ := hu₂
  ext j
  by_cases hjA : j ∈ A
  · have := congrFun hA j
    simpa [maskVec, hjA] using this
  · by_cases hjB : j ∈ B
    · have := congrFun hB j
      simpa [maskVec, hjB] using this
    · simp [maskVec, hjA, hjB]

/-- Marginal probability mass function of `P` on the masked image of `T : Finset (Fin m)`. -/
def marginalProb {m : Nat} (P : ProbDist (Fin m → Bool)) (T : Finset (Fin m))
    (u : Fin m → Bool) : ℝ :=
  ∑ z : Fin m → Bool, if maskVec T z = u then P.p z else 0

/-- Marginal probabilities are non-negative. -/
theorem marginalProb_nonneg {m : Nat} (P : ProbDist (Fin m → Bool)) (T : Finset (Fin m))
    (u : Fin m → Bool) : 0 ≤ marginalProb P T u :=
  Finset.sum_nonneg fun z _ => by split_ifs; exact P.nonneg z; exact le_refl 0

/-- Marginal probabilities sum to `1`. -/
theorem marginalProb_sum_one {m : Nat} (P : ProbDist (Fin m → Bool)) (T : Finset (Fin m)) :
    ∑ u : Fin m → Bool, marginalProb P T u = 1 := by
  unfold marginalProb
  rw [Finset.sum_comm]
  have h1 : ∀ z : Fin m → Bool,
      (∑ u : Fin m → Bool, if maskVec T z = u then P.p z else 0) = P.p z := fun z => by
    simp
  simp_rw [h1]
  exact P.sum_eq_one

private theorem marginalProb_subset_sum {m : Nat} (P : ProbDist (Fin m → Bool))
    {A B : Finset (Fin m)} (hab : A ⊆ B) (a : Fin m → Bool) :
    (∑ b : Fin m → Bool, if maskVec A b = a then marginalProb P B b else 0) =
      marginalProb P A a := by
  unfold marginalProb
  calc (∑ b : Fin m → Bool, if maskVec A b = a then
        ∑ z : Fin m → Bool, if maskVec B z = b then P.p z else 0 else 0)
      = ∑ b : Fin m → Bool, ∑ z : Fin m → Bool,
          if maskVec A b = a ∧ maskVec B z = b then P.p z else 0 := by
          refine Finset.sum_congr rfl fun b _ => ?_
          split_ifs with h
          · exact Finset.sum_congr rfl fun z _ => by simp [h]
          · simp [h]
    _ = ∑ z : Fin m → Bool, ∑ b : Fin m → Bool,
          if maskVec A b = a ∧ maskVec B z = b then P.p z else 0 := Finset.sum_comm
    _ = ∑ z : Fin m → Bool, if maskVec A z = a then P.p z else 0 := by
          refine Finset.sum_congr rfl fun z _ => ?_
          have hcond : (∑ b : Fin m → Bool,
              if maskVec A b = a ∧ maskVec B z = b then P.p z else 0) =
              ∑ b : Fin m → Bool,
                if b = maskVec B z then (if maskVec A (maskVec B z) = a then P.p z else 0)
                else 0 := by
            refine Finset.sum_congr rfl fun b _ => ?_
            by_cases hb : b = maskVec B z
            · subst hb; simp
            · have hb' : ¬(maskVec B z = b) := fun h => hb h.symm
              simp [hb, hb']
          rw [hcond, Finset.sum_ite_eq']
          simp [maskVec_idem hab]

private theorem marginalProb_le_subset {m : Nat} (P : ProbDist (Fin m → Bool))
    {A B : Finset (Fin m)} (hab : A ⊆ B) (u : Fin m → Bool) :
    marginalProb P B u ≤ marginalProb P A (maskVec A u) := by
  rw [← marginalProb_subset_sum P hab (maskVec A u)]
  refine Finset.single_le_sum (fun b _ => by
    split_ifs; exact marginalProb_nonneg P B b; exact le_refl 0) (Finset.mem_univ u) |>.trans_eq' ?_
  simp

/-- Shannon entropy `H(T) := - ∑ u, p_T(u) * log(p_T(u))` of the marginal on `T : Finset (Fin m)`. -/
noncomputable def shannonEntropy {m : Nat} (P : ProbDist (Fin m → Bool))
    (T : Finset (Fin m)) : ℝ :=
  - ∑ u : Fin m → Bool, marginalProb P T u * Real.log (marginalProb P T u)

/-- Non-negativity of Shannon entropy (`0 ≤ H(T)`). -/
theorem shannonEntropy_nonneg {m : Nat} (P : ProbDist (Fin m → Bool)) (T : Finset (Fin m)) :
    0 ≤ shannonEntropy P T := by
  unfold shannonEntropy
  rw [neg_nonneg]
  refine Finset.sum_nonpos fun u _ => ?_
  have h0 := marginalProb_nonneg P T u
  have h1 : marginalProb P T u ≤ 1 := by
    rw [← marginalProb_sum_one P T]
    exact Finset.single_le_sum (fun v _ => marginalProb_nonneg P T v) (Finset.mem_univ u)
  rcases eq_or_lt_of_le h0 with hz | hp
  · rw [← hz]; simp
  · exact mul_nonpos_of_nonneg_of_nonpos h0 (Real.log_nonpos h0 h1)

/-- Monotonicity of Shannon entropy (`A ⊆ B → H(A) ≤ H(B)`). -/
theorem shannonEntropy_mono {m : Nat} (P : ProbDist (Fin m → Bool))
    {A B : Finset (Fin m)} (hab : A ⊆ B) :
    shannonEntropy P A ≤ shannonEntropy P B := by
  unfold shannonEntropy
  have hrew : (∑ a : Fin m → Bool, marginalProb P A a * Real.log (marginalProb P A a)) =
      ∑ b : Fin m → Bool, marginalProb P B b * Real.log (marginalProb P A (maskVec A b)) := by
    have hsub : ∀ a : Fin m → Bool,
        marginalProb P A a * Real.log (marginalProb P A a) =
          ∑ b : Fin m → Bool,
            if maskVec A b = a then marginalProb P B b * Real.log (marginalProb P A a) else 0 := by
      intro a
      calc marginalProb P A a * Real.log (marginalProb P A a)
          = (∑ b : Fin m → Bool, if maskVec A b = a then marginalProb P B b else 0) *
              Real.log (marginalProb P A a) := by rw [marginalProb_subset_sum P hab a]
        _ = ∑ b : Fin m → Bool, (if maskVec A b = a then marginalProb P B b else 0) *
              Real.log (marginalProb P A a) := Finset.sum_mul _ _ _
        _ = ∑ b : Fin m → Bool,
              if maskVec A b = a then marginalProb P B b * Real.log (marginalProb P A a) else 0 := by
            refine Finset.sum_congr rfl fun b _ => ?_; split_ifs <;> simp
    simp_rw [hsub]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hcond : (∑ a : Fin m → Bool,
        if maskVec A b = a then marginalProb P B b * Real.log (marginalProb P A a) else 0) =
        marginalProb P B b * Real.log (marginalProb P A (maskVec A b)) := by
      simp
    exact hcond
  have hterm : ∀ b : Fin m → Bool,
      marginalProb P B b * Real.log (marginalProb P B b) ≤
        marginalProb P B b * Real.log (marginalProb P A (maskVec A b)) := fun b => by
    have hb0 := marginalProb_nonneg P B b
    rcases eq_or_lt_of_le hb0 with hz | hp
    · rw [← hz]; simp
    · have hle := marginalProb_le_subset P hab b
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hp hle) hb0
  have hsum : (∑ b : Fin m → Bool, marginalProb P B b * Real.log (marginalProb P B b)) ≤
      ∑ b : Fin m → Bool, marginalProb P B b * Real.log (marginalProb P A (maskVec A b)) :=
    Finset.sum_le_sum fun b _ => hterm b
  rw [← hrew] at hsum
  linarith

/-- **Strong Subadditivity of Shannon Entropy (`shannonEntropy_submod`):**
`H(A ∪ B) + H(A ∩ B) ≤ H(A) + H(B)` for any finite joint distribution `P` and subsets `A, B`. -/
theorem shannonEntropy_submod {m : Nat} (P : ProbDist (Fin m → Bool))
    (A B : Finset (Fin m)) :
    shannonEntropy P (A ∪ B) + shannonEntropy P (A ∩ B) ≤
      shannonEntropy P A + shannonEntropy P B := by
  let U := A ∪ B
  let W := A ∩ B
  have hAU : A ⊆ U := Finset.subset_union_left
  have hBU : B ⊆ U := Finset.subset_union_right
  have hWA : W ⊆ A := Finset.inter_subset_left
  have hWB : W ⊆ B := Finset.inter_subset_right
  have hWU : W ⊆ U := hWA.trans hAU
  -- Express H(A), H(B), H(W) as sums over u weighted by p_U(u)
  have hsum_push : ∀ {T : Finset (Fin m)}, T ⊆ U →
      (∑ t : Fin m → Bool, marginalProb P T t * Real.log (marginalProb P T t)) =
      ∑ u : Fin m → Bool, marginalProb P U u * Real.log (marginalProb P T (maskVec T u)) := by
    intro T hTU
    have hsub : ∀ t : Fin m → Bool,
        marginalProb P T t * Real.log (marginalProb P T t) =
          ∑ u : Fin m → Bool,
            if maskVec T u = t then marginalProb P U u * Real.log (marginalProb P T t) else 0 := by
      intro t
      calc marginalProb P T t * Real.log (marginalProb P T t)
          = (∑ u : Fin m → Bool, if maskVec T u = t then marginalProb P U u else 0) *
              Real.log (marginalProb P T t) := by rw [marginalProb_subset_sum P hTU t]
        _ = ∑ u : Fin m → Bool, (if maskVec T u = t then marginalProb P U u else 0) *
              Real.log (marginalProb P T t) := Finset.sum_mul _ _ _
        _ = ∑ u : Fin m → Bool,
              if maskVec T u = t then marginalProb P U u * Real.log (marginalProb P T t) else 0 := by
            refine Finset.sum_congr rfl fun u _ => ?_; split_ifs <;> simp
    simp_rw [hsub]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => by simp
  -- Define product surrogate q(u) on the support of U
  let q : (Fin m → Bool) → ℝ := fun u =>
    if ∃ z : Fin m → Bool, maskVec U z = u then
      if marginalProb P W (maskVec W u) = 0 then 0
      else marginalProb P A (maskVec A u) * marginalProb P B (maskVec B u) /
        marginalProb P W (maskVec W u)
    else 0
  have hq_nonneg : ∀ u, 0 ≤ q u := fun u => by
    dsimp only [q]
    split_ifs
    · exact le_refl (0 : ℝ)
    · exact div_nonneg (mul_nonneg (marginalProb_nonneg P A _) (marginalProb_nonneg P B _))
        (marginalProb_nonneg P W _)
    · exact le_refl (0 : ℝ)
  have hq_sum_le : ∑ u : Fin m → Bool, q u ≤ 1 := by
    let φ : (Fin m → Bool) → (Fin m → Bool) × (Fin m → Bool) :=
      fun u => (maskVec A u, maskVec B u)
    have hsum1 : ∑ u : Fin m → Bool, q u ≤
        ∑ u ∈ Finset.univ.filter (fun u => ∃ z, maskVec U z = u),
          if marginalProb P W (maskVec W u) = 0 then 0 else
            marginalProb P A (maskVec A u) * marginalProb P B (maskVec B u) /
              marginalProb P W (maskVec W u) := by
      rw [Finset.sum_filter]
    let S_U := Finset.univ.filter (fun u : Fin m → Bool => ∃ z, maskVec U z = u)
    have hinj : Set.InjOn φ (S_U : Set (Fin m → Bool)) := by
      intro u₁ hu₁ u₂ hu₂ heq
      have h₁ : ∃ z, maskVec U z = u₁ := (Finset.mem_filter.mp hu₁).2
      have h₂ : ∃ z, maskVec U z = u₂ := (Finset.mem_filter.mp hu₂).2
      exact maskVec_union_inj A B h₁ h₂ (congrArg Prod.fst heq) (congrArg Prod.snd heq)
    have himg : ∀ u ∈ S_U, φ u ∈ Finset.univ.filter (fun p : (Fin m → Bool) × (Fin m → Bool) =>
        maskVec W p.1 = maskVec W p.2) := by
      intro u _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, φ]
      rw [maskVec_idem hWA u, maskVec_idem hWB u]
    have hstep1 : (∑ u ∈ S_U,
          if marginalProb P W (maskVec W u) = 0 then 0 else
            marginalProb P A (maskVec A u) * marginalProb P B (maskVec B u) /
              marginalProb P W (maskVec W u)) ≤
        ∑ p ∈ Finset.univ.filter (fun p : (Fin m → Bool) × (Fin m → Bool) =>
            maskVec W p.1 = maskVec W p.2),
          if marginalProb P W (maskVec W p.1) = 0 then 0 else
            marginalProb P A p.1 * marginalProb P B p.2 /
              marginalProb P W (maskVec W p.1) := by
      have hrew : (∑ u ∈ S_U,
          if marginalProb P W (maskVec W u) = 0 then 0 else
            marginalProb P A (maskVec A u) * marginalProb P B (maskVec B u) /
              marginalProb P W (maskVec W u)) =
          ∑ u ∈ S_U, (fun p : (Fin m → Bool) × (Fin m → Bool) =>
            if marginalProb P W (maskVec W p.1) = 0 then 0 else
              marginalProb P A p.1 * marginalProb P B p.2 /
                marginalProb P W (maskVec W p.1)) (φ u) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        dsimp only [φ]
        rw [maskVec_idem hWA u]
      rw [hrew, ← Finset.sum_image (f := fun p : (Fin m → Bool) × (Fin m → Bool) =>
          if marginalProb P W (maskVec W p.1) = 0 then 0 else
            marginalProb P A p.1 * marginalProb P B p.2 /
              marginalProb P W (maskVec W p.1)) hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr himg) ?_
      intro p _ _
      split_ifs
      · exact le_refl 0
      · exact div_nonneg (mul_nonneg (marginalProb_nonneg P A _) (marginalProb_nonneg P B _))
          (marginalProb_nonneg P W _)
    -- Partition by w = maskVec W p.1
    have hstep2 : (∑ p ∈ Finset.univ.filter (fun p : (Fin m → Bool) × (Fin m → Bool) =>
            maskVec W p.1 = maskVec W p.2),
          if marginalProb P W (maskVec W p.1) = 0 then 0 else
            marginalProb P A p.1 * marginalProb P B p.2 /
              marginalProb P W (maskVec W p.1)) = 1 := by
      have hfib : (∑ p ∈ Finset.univ.filter (fun p : (Fin m → Bool) × (Fin m → Bool) =>
            maskVec W p.1 = maskVec W p.2),
          if marginalProb P W (maskVec W p.1) = 0 then 0 else
            marginalProb P A p.1 * marginalProb P B p.2 /
              marginalProb P W (maskVec W p.1)) =
          ∑ w : Fin m → Bool,
            if marginalProb P W w = 0 then 0 else
              ((∑ a : Fin m → Bool, if maskVec W a = w then marginalProb P A a else 0) *
               (∑ b : Fin m → Bool, if maskVec W b = w then marginalProb P B b else 0)) /
                marginalProb P W w := by
        -- Expand both sides as triple/double sums
        have hl : (∑ p ∈ Finset.univ.filter (fun p : (Fin m → Bool) × (Fin m → Bool) =>
              maskVec W p.1 = maskVec W p.2),
            if marginalProb P W (maskVec W p.1) = 0 then 0 else
              marginalProb P A p.1 * marginalProb P B p.2 /
                marginalProb P W (maskVec W p.1)) =
            ∑ w : Fin m → Bool, ∑ p : (Fin m → Bool) × (Fin m → Bool),
              if maskVec W p.1 = w ∧ maskVec W p.2 = w then
                (if marginalProb P W w = 0 then 0 else
                  marginalProb P A p.1 * marginalProb P B p.2 / marginalProb P W w)
              else 0 := by
          rw [Finset.sum_filter, Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          by_cases hpeq : maskVec W p.1 = maskVec W p.2
          · have h1 : (∑ w : Fin m → Bool,
                if maskVec W p.1 = w ∧ maskVec W p.2 = w then
                  (if marginalProb P W w = 0 then 0 else
                    marginalProb P A p.1 * marginalProb P B p.2 / marginalProb P W w)
                else 0) =
                ∑ w : Fin m → Bool, if w = maskVec W p.1 then
                  (if marginalProb P W w = 0 then 0 else
                    marginalProb P A p.1 * marginalProb P B p.2 / marginalProb P W w)
                else 0 := by
              refine Finset.sum_congr rfl fun w _ => ?_
              by_cases hw : w = maskVec W p.1
              · subst hw; simp [hpeq]
              · have hw' : ¬(maskVec W p.1 = w) := fun h => hw h.symm
                simp [hw, hw']
            have houter :
                (if maskVec W p.1 = maskVec W p.2 then
                  if marginalProb P W (maskVec W p.1) = 0 then 0 else
                    marginalProb P A p.1 * marginalProb P B p.2 / marginalProb P W (maskVec W p.1)
                  else 0) =
                if marginalProb P W (maskVec W p.1) = 0 then 0 else
                  marginalProb P A p.1 * marginalProb P B p.2 / marginalProb P W (maskVec W p.1) := by
              simp [hpeq]
            rw [houter, h1]
            simp
          · have h0 : ∀ w : Fin m → Bool, ¬(maskVec W p.1 = w ∧ maskVec W p.2 = w) :=
              fun w ⟨h1, h2⟩ => hpeq (h1.trans h2.symm)
            simp [hpeq, h0]
        rw [hl]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Fintype.sum_prod_type]
        by_cases hw0 : marginalProb P W w = 0
        · simp [hw0]
        · simp only [hw0, ↓reduceIte]
          have hfact : (∑ a : Fin m → Bool, ∑ b : Fin m → Bool,
              if maskVec W a = w ∧ maskVec W b = w then
                marginalProb P A a * marginalProb P B b / marginalProb P W w
              else 0) =
              ((∑ a : Fin m → Bool, if maskVec W a = w then marginalProb P A a else 0) *
               (∑ b : Fin m → Bool, if maskVec W b = w then marginalProb P B b else 0)) /
                marginalProb P W w := by
            rw [Finset.sum_mul_sum, div_eq_mul_inv, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => ?_
            by_cases ha : maskVec W a = w <;> by_cases hb : maskVec W b = w <;>
              simp [ha, hb, div_eq_mul_inv]
          exact hfact
      rw [hfib]
      have hsimp : (∑ w : Fin m → Bool,
          if marginalProb P W w = 0 then 0 else
            ((∑ a : Fin m → Bool, if maskVec W a = w then marginalProb P A a else 0) *
             (∑ b : Fin m → Bool, if maskVec W b = w then marginalProb P B b else 0)) /
              marginalProb P W w) =
          ∑ w : Fin m → Bool, marginalProb P W w := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [marginalProb_subset_sum P hWA w, marginalProb_subset_sum P hWB w]
        by_cases hw0 : marginalProb P W w = 0
        · simp [hw0]
        · simp only [hw0, ↓reduceIte]
          field_simp
      rw [hsimp, marginalProb_sum_one P W]
    exact hsum1.trans (hstep1.trans hstep2.le)
  -- Apply Gibbs' inequality: p_U(u) * log(q(u) / p_U(u)) ≤ q(u) - p_U(u)
  have hgibbs : ∀ u : Fin m → Bool,
      marginalProb P U u * Real.log (marginalProb P U u) +
        marginalProb P U u * Real.log (marginalProb P W (maskVec W u)) ≥
      marginalProb P U u * Real.log (marginalProb P A (maskVec A u)) +
        marginalProb P U u * Real.log (marginalProb P B (maskVec B u)) +
        (marginalProb P U u - q u) := by
    intro u
    have hu0 := marginalProb_nonneg P U u
    rcases eq_or_lt_of_le hu0 with hz | hp
    · rw [← hz]; simp; exact hq_nonneg u
    · -- Since marginalProb P U u > 0, there exists z with maskVec U z = u
      have hex : ∃ z : Fin m → Bool, maskVec U z = u := by
        by_contra hnone
        have hz : marginalProb P U u = 0 := by
          unfold marginalProb
          refine Finset.sum_eq_zero fun z _ => ?_
          have hne : maskVec U z ≠ u := fun h => hnone ⟨z, h⟩
          simp [hne]
        linarith
      have ha_pos : 0 < marginalProb P A (maskVec A u) :=
        lt_of_lt_of_le hp (marginalProb_le_subset P hAU u)
      have hb_pos : 0 < marginalProb P B (maskVec B u) :=
        lt_of_lt_of_le hp (marginalProb_le_subset P hBU u)
      have hw_pos : 0 < marginalProb P W (maskVec W u) :=
        lt_of_lt_of_le hp (marginalProb_le_subset P hWU u)
      have hq_val : q u =
          marginalProb P A (maskVec A u) * marginalProb P B (maskVec B u) /
            marginalProb P W (maskVec W u) := by
        simp only [q, hex, ↓reduceIte, hw_pos.ne']
      have hq_pos : 0 < q u := by rw [hq_val]; positivity
      have hlog := Real.log_le_sub_one_of_pos (div_pos hq_pos hp)
      have hmul := mul_le_mul_of_nonneg_left hlog hp.le
      have hlog_eq : Real.log (q u / marginalProb P U u) =
          Real.log (marginalProb P A (maskVec A u)) +
          Real.log (marginalProb P B (maskVec B u)) -
          Real.log (marginalProb P W (maskVec W u)) -
          Real.log (marginalProb P U u) := by
        rw [Real.log_div hq_pos.ne' hp.ne', hq_val,
          Real.log_div (mul_pos ha_pos hb_pos).ne' hw_pos.ne',
          Real.log_mul ha_pos.ne' hb_pos.ne']
      rw [hlog_eq] at hmul
      have hmul_rhs : marginalProb P U u * (q u / marginalProb P U u - 1) =
          q u - marginalProb P U u := by
        field_simp
      rw [hmul_rhs] at hmul
      linarith
  have hsum_gibbs :=
    Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m → Bool))) fun u _ => hgibbs u
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, marginalProb_sum_one P U] at hsum_gibbs
  change shannonEntropy P U + shannonEntropy P W ≤ shannonEntropy P A + shannonEntropy P B
  unfold shannonEntropy
  rw [hsum_push hAU, hsum_push hBU, hsum_push hWU]
  linarith

private def shannonCover {n m : Nat} (S : (Fin n → Bool) → Finset (Fin m))
    (g : BoolFn n) : Finset (Fin m) :=
  (Finset.univ.filter fun x => g x = true).biUnion S

/-- Symmetric mutual-information measure induced by a joint probability distribution `P`
and assignment-to-variable-subset map `S : (Fin n → Bool) → Finset (Fin m)`. -/
noncomputable def shannonMutualInfoVal {n m : Nat} (P : ProbDist (Fin m → Bool))
    (S : (Fin n → Bool) → Finset (Fin m)) (f : BoolFn n) : ℝ :=
  shannonEntropy P (shannonCover S f) + shannonEntropy P (shannonCover S (fnNot f)) -
    shannonEntropy P (shannonCover S (fnOne n))

private theorem shannonMutualInfo_cover_or {n m : Nat}
    (S : (Fin n → Bool) → Finset (Fin m)) (f g : BoolFn n) :
    shannonCover S (fnOr f g) = shannonCover S f ∪ shannonCover S g := by
  ext a
  simp only [shannonCover, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    fnOr, Bool.or_eq_true, Finset.mem_union]
  constructor
  · rintro ⟨x, hf | hg, ha⟩
    · exact Or.inl ⟨x, hf, ha⟩
    · exact Or.inr ⟨x, hg, ha⟩
  · rintro (⟨x, hf, ha⟩ | ⟨x, hg, ha⟩)
    · exact ⟨x, Or.inl hf, ha⟩
    · exact ⟨x, Or.inr hg, ha⟩

private theorem shannonMutualInfo_cover_and_subset {n m : Nat}
    (S : (Fin n → Bool) → Finset (Fin m)) (f g : BoolFn n) :
    shannonCover S (fnAnd f g) ⊆ shannonCover S f ∩ shannonCover S g := by
  intro a ha
  simp only [shannonCover, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    fnAnd, Bool.and_eq_true] at ha
  obtain ⟨x, ⟨hf, hg⟩, hax⟩ := ha
  exact Finset.mem_inter.mpr
    ⟨Finset.mem_biUnion.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hf⟩, hax⟩,
     Finset.mem_biUnion.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hg⟩, hax⟩⟩

private theorem shannonCoverRank_zero {n m : Nat} (P : ProbDist (Fin m → Bool))
    (S : (Fin n → Bool) → Finset (Fin m)) :
    shannonEntropy P (shannonCover S (fnZero n)) = 0 := by
  have h0 : shannonCover S (fnZero n) = ∅ := by
    ext a; simp [shannonCover, fnZero]
  rw [h0]
  unfold shannonEntropy
  have hsum : (∑ u : Fin m → Bool, marginalProb P ∅ u * Real.log (marginalProb P ∅ u)) = 0 := by
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases hu : u = fun _ => false
    · subst hu
      have h1 : marginalProb P ∅ (fun _ => false) = 1 := by
        unfold marginalProb
        have hall : ∀ z : Fin m → Bool, maskVec (∅ : Finset (Fin m)) z = (fun _ => false) :=
          fun z => by ext j; simp [maskVec]
        simp_rw [hall, ite_true]
        exact P.sum_eq_one
      simp [h1]
    · have h0' : marginalProb P ∅ u = 0 := by
        unfold marginalProb
        refine Finset.sum_eq_zero fun z _ => ?_
        have hne : maskVec (∅ : Finset (Fin m)) z ≠ u := fun h => hu (by
          ext j; have := congrFun h j; simpa [maskVec] using this)
        simp [hne]
      simp [h0']
  rw [hsum, neg_zero]

private theorem shannonCoverRank_mono {n m : Nat} (P : ProbDist (Fin m → Bool))
    (S : (Fin n → Bool) → Finset (Fin m)) (f g : BoolFn n) (hfg : fnLe f g) :
    shannonEntropy P (shannonCover S f) ≤ shannonEntropy P (shannonCover S g) := by
  refine shannonEntropy_mono P ?_
  intro a ha
  simp only [shannonCover, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    at ha ⊢
  obtain ⟨x, hx, hax⟩ := ha
  exact ⟨x, hfg x hx, hax⟩

private theorem shannonCoverRank_submod {n m : Nat} (P : ProbDist (Fin m → Bool))
    (S : (Fin n → Bool) → Finset (Fin m)) (f g : BoolFn n) :
    shannonEntropy P (shannonCover S (fnOr f g)) +
      shannonEntropy P (shannonCover S (fnAnd f g)) ≤
    shannonEntropy P (shannonCover S f) + shannonEntropy P (shannonCover S g) := by
  have h1 := shannonEntropy_mono P (shannonMutualInfo_cover_and_subset S f g)
  have h2 := shannonEntropy_submod P (shannonCover S f) (shannonCover S g)
  rw [shannonMutualInfo_cover_or S f g]
  linarith

private noncomputable def shannonCoverRankFn {n m : Nat} (P : ProbDist (Fin m → Bool))
    (S : (Fin n → Bool) → Finset (Fin m)) : SubmodularRankFn n where
  rank g := shannonEntropy P (shannonCover S g)
  rank_zero := shannonCoverRank_zero P S
  rank_nonneg g := shannonEntropy_nonneg P (shannonCover S g)
  rank_mono f g hfg := shannonCoverRank_mono P S f g hfg
  rank_submod f g := shannonCoverRank_submod P S f g

/-- Normalized `SymmetricSubmodularMeasure n` from Shannon mutual information across `P` and `S`. -/
noncomputable def shannonMutualInfoMeasure {n m : Nat} (P : ProbDist (Fin m → Bool))
    (S : (Fin n → Bool) → Finset (Fin m)) : SymmetricSubmodularMeasure n :=
  matroidConnMeasure (shannonCoverRankFn P S)

/-! ### 4.3 Hypercube Edge Boundary and Average Sensitivity -/

/-- Number of directed Hamming-1 pairs `(x, i)` where `f x ≠ f (flipBit x i)`. -/
def edgeBoundaryCount {n : Nat} (f : BoolFn n) : Nat :=
  ((Finset.univ : Finset ((Fin n → Bool) × Fin n)).filter
    fun p => f p.1 != f (flipBit p.1 p.2)).card

/-- Normalized hypercube average sensitivity `avgSens(f) = |∂f| / 2^n` (`0` at `n = 0`). -/
noncomputable def avgSens {n : Nat} (f : BoolFn n) : ℝ :=
  if n = 0 then 0 else (edgeBoundaryCount f : ℝ) / ((2 ^ n : Nat) : ℝ)

/-- `avgSens` is non-negative. -/
theorem avgSens_nonneg {n : Nat} (f : BoolFn n) : 0 ≤ avgSens f := by
  unfold avgSens; split_ifs <;> positivity

/-- `avgSens` vanishes on constant `0` and constant `1`. -/
theorem avgSens_const {n : Nat} : avgSens (fnZero n) = 0 ∧ avgSens (fnOne n) = 0 := by
  have hz : edgeBoundaryCount (fnZero n) = 0 := by
    unfold edgeBoundaryCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _; simp [fnZero]
  have ho : edgeBoundaryCount (fnOne n) = 0 := by
    unfold edgeBoundaryCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _; simp [fnOne]
  unfold avgSens
  split_ifs <;> simp [hz, ho]

/-- `avgSens` is complement-symmetric: `avgSens (¬f) = avgSens f`. -/
theorem avgSens_symm {n : Nat} (f : BoolFn n) : avgSens (fnNot f) = avgSens f := by
  have hcard : edgeBoundaryCount (fnNot f) = edgeBoundaryCount f := by
    unfold edgeBoundaryCount
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, fnNot]
    cases hf1 : f p.1 <;> cases hf2 : f (flipBit p.1 p.2) <;> simp [hf1, hf2]
  unfold avgSens
  rw [hcard]

/-- On every literal `fnLit i pos`, `avgSens` equals `1`. -/
theorem avgSens_lit {n : Nat} (i : Fin n) (pos : Bool) :
    avgSens (fnLit i pos) = 1 := by
  have hne : n ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)
  simp only [avgSens, hne, ↓reduceIte]
  have hcard : edgeBoundaryCount (fnLit i pos) = 2 ^ n := by
    unfold edgeBoundaryCount
    have hfilt : (Finset.univ.filter fun p : (Fin n → Bool) × Fin n =>
          fnLit i pos p.1 != fnLit i pos (flipBit p.1 p.2)) =
        (Finset.univ : Finset (Fin n → Bool)) ×ˢ ({i} : Finset (Fin n)) := by
      ext ⟨x, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_singleton]
      by_cases hji : j = i
      · subst hji
        have hfl : flipBit x j j = !x j := by simp [flipBit]
        simp only [fnLit, hfl, iff_true]
        cases pos <;> cases x j <;> simp
      · have hne' : i ≠ j := fun h => hji h.symm
        have hfl : flipBit x j i = x i := by simp [flipBit, hne']
        simp only [fnLit, hfl, hji, iff_false]
        cases pos <;> cases x i <;> simp
    rw [hfilt, Finset.card_product, Finset.card_singleton, Nat.mul_one, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [hcard]
  have hpos : ((2 ^ n : Nat) : ℝ) ≠ 0 := by positivity
  exact div_self hpos

private theorem bool_edge_submod_pt (a a' b b' : Bool) :
    (if (a || b) != (a' || b') then 1 else 0) +
    (if (a && b) != (a' && b') then 1 else 0) ≤
    (if a != a' then 1 else 0) + (if b != b' then 1 else 0) := by
  cases a <;> cases a' <;> cases b <;> cases b' <;> decide

/-- Hypercube edge-boundary count is submodular: `|∂(f ∨ g)| + |∂(f ∧ g)| ≤ |∂f| + |∂g|`. -/
theorem edgeBoundaryCount_submod {n : Nat} (f g : BoolFn n) :
    edgeBoundaryCount (fnOr f g) + edgeBoundaryCount (fnAnd f g) ≤
      edgeBoundaryCount f + edgeBoundaryCount g := by
  let ind (h : BoolFn n) (p : (Fin n → Bool) × Fin n) : Nat :=
    if h p.1 != h (flipBit p.1 p.2) then 1 else 0
  have hcard (h : BoolFn n) :
      edgeBoundaryCount h = ∑ p : (Fin n → Bool) × Fin n, ind h p := by
    unfold edgeBoundaryCount
    rw [Finset.card_filter]
  rw [hcard, hcard, hcard, hcard, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  exact bool_edge_submod_pt (f p.1) (f (flipBit p.1 p.2)) (g p.1) (g (flipBit p.1 p.2))

/-- `avgSens` is submodular over `BoolFn n`. -/
theorem avgSens_submod {n : Nat} (f g : BoolFn n) :
    avgSens (fnOr f g) + avgSens (fnAnd f g) ≤ avgSens f + avgSens g := by
  unfold avgSens
  split_ifs
  · norm_num
  · have hsub : (edgeBoundaryCount (fnOr f g) : ℝ) + (edgeBoundaryCount (fnAnd f g) : ℝ) ≤
        (edgeBoundaryCount f : ℝ) + (edgeBoundaryCount g : ℝ) := by
      exact_mod_cast edgeBoundaryCount_submod f g
    have hpos : (0 : ℝ) < ((2 ^ n : Nat) : ℝ) := by positivity
    rw [← add_div, ← add_div]
    exact div_le_div_of_nonneg_right hsub hpos.le

/-- `parityFn n` has exact average sensitivity `n`. -/
theorem avgSens_parityFn (n : Nat) : avgSens (parityFn n) = (n : ℝ) := by
  unfold avgSens
  split_ifs with h0
  · subst h0; simp
  · have hfilt : (Finset.univ.filter fun p : (Fin n → Bool) × Fin n =>
        parityFn n p.1 != parityFn n (flipBit p.1 p.2)) = Finset.univ := by
      ext ⟨x, i⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, parityFn_flipBit, iff_true]
      cases parityFn n x <;> simp
    have hcard : edgeBoundaryCount (parityFn n) = 2 ^ n * n := by
      unfold edgeBoundaryCount
      rw [hfilt, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin]
    rw [hcard, Nat.cast_mul]
    have hne : ((2 ^ n : Nat) : ℝ) ≠ 0 := by positivity
    field_simp [hne]

/-- Hypercube average sensitivity packaged as a canonical `SymmetricSubmodularMeasure n`
attaining `avgSens (parityFn n) = n`. -/
noncomputable def avgSensMeasure (n : Nat) : SymmetricSubmodularMeasure n where
  val := avgSens
  nonneg := avgSens_nonneg
  zero_eq := avgSens_const.1
  one_eq := avgSens_const.2
  lit_le := fun i pos => le_of_eq (avgSens_lit i pos)
  submod := avgSens_submod
  symm := avgSens_symm

end PNP.Raz92SubmodularMeasureCore
