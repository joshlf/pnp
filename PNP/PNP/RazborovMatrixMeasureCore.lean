/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MonotoneKWAndRazborovBarrier
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Razborov's Matrix-Rank Formula Lower-Bound Framework and Submodularity

This module formalizes the foundational framework of Alexander A. Razborov's matrix-rank method
for Boolean formula lower bounds (*Combinatorica* **10**(1):81–93, 1990,
`doi:10.1007/bf02122698`, and *Boolean Function Complexity*, LMS Lecture Note Series 169,
pp. 76–83, 1992) over an arbitrary field `F`:

1. **General, De Morgan, and Monotone Boolean Formulas (`GeneralFormula`, `DeMorganFormula`,
   `MonoFormula`):**
   - Defines arbitrary Boolean formulas over `{const, var, not, and, or}` (`GeneralFormula n`),
     De Morgan formulas with negations pushed to leaves (`DeMorganFormula n`), and leaf-size
     measures (`leafSize`, `totalSize`), bridging directly to
     `PNP.MonotoneKWAndRazborovBarrier.MonoFormula`.
   - Proves exact De Morgan normal-form compilation `GeneralFormula.toDeMorgan` preserving
     semantics (`eval`) and literal leaf count (`leafSize`) with zero overhead.

2. **Formula-Induced Karchmer–Wigderson Rectangle Partitions (`formula_kw_partition`,
   `monoFormula_kw_partition`):**
   - Proves that every `DeMorganFormula n` computing `f : Assignment n → Bool` partitions
     `U × V` (for any `U ⊆ f⁻¹(1)` and `V ⊆ f⁻¹(0)`) into at most `Φ.leafSize` pairwise disjoint
     combinatorial rectangles, each contained in a literal rectangle `litRect i pos`.
   - Proves the monotone counterpart: every `MonoFormula n` computing `f` partitions `U × V`
     into at most `Φ.leafSize` pairwise disjoint combinatorial rectangles, each contained in a
     positive literal rectangle `posLitRect i`.

3. **Characteristic-Free Matrix-Rank Calculus and Submodularity (`razborov_matrix_rank_submodular`):**
   - For any field `F`, finite index types `U`, `V`, and matrix `A : Matrix U V F`, defines
     combinatorial rectangle restriction `restrictMat A R C` and Boolean-function restriction
     `funcMat A πU πV g` (`(u, v) ↦ if g (πU u) ∧ ¬g (πV v) then A u v else 0`).
   - Proves subadditivity (`matrix_rank_add_le`, `matrix_rank_list_sum_le`), subrectangle
     monotonicity (`rank_restrictMat_mono`), row-union and column-union submodularity, the
     corner-block rank-nullity inequality (`rank_restrictMat_corner`), and **Razborov's exact
     matrix-rank submodularity theorem** (`razborov_matrix_rank_submodular`):
     `rank(A_{g₁ ∨ g₂}) + rank(A_{g₁ ∧ g₂}) ≤ rank(A_{g₁}) + rank(A_{g₂})` over every field `F`.

4. **Formal Complexity Measures and Razborov's Formula & Span-Program Lower Bounds:**
   - Defines general and monotone subadditive/submodular formal complexity measures
     (`IsFormalMeasure`, `IsMonoFormalMeasure`, `IsSubmodularMeasure`), proving
     `formalMeasure_le_leafSize` and `monoFormalMeasure_le_leafSize`.
   - Derives **Razborov's Matrix-Rank Formula Lower Bound** (`razborov_matrix_rank_lb` and
     `razborov_monotone_matrix_rank_lb`):
     `A.rank ≤ Φ.leafSize * maxLitRank` (general) and `A.rank ≤ Φ.leafSize * maxPosLitRank`
     (monotone), as well as the stronger **Monotone Span-Cover Lower Bound**
     (`razborov_monotone_span_cover_lb`) over every field `F`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.RazborovMatrixMeasureCore

open scoped BigOperators
open Matrix
open PNP.FiniteSearch (Assignment)
open PNP.MonotoneKWAndRazborovBarrier (MonoFormula)

/-! ## Section 1: Boolean Formulas (`DeMorganFormula`, `GeneralFormula`, `MonoFormula`) -/

/-- Boolean literal function `x_i` (`pos = true`) or `¬x_i` (`pos = false`). -/
def litFn {n : Nat} (i : Fin n) (pos : Bool) : Assignment n → Bool :=
  fun x => if pos then x i else !(x i)

/-- Pointwise disjunction of two Boolean functions on `Assignment n`. -/
def orFn {n : Nat} (g₁ g₂ : Assignment n → Bool) : Assignment n → Bool :=
  fun x => g₁ x || g₂ x

/-- Pointwise conjunction of two Boolean functions on `Assignment n`. -/
def andFn {n : Nat} (g₁ g₂ : Assignment n → Bool) : Assignment n → Bool :=
  fun x => g₁ x && g₂ x

/-- Pointwise negation of a Boolean function on `Assignment n`. -/
def notFn {n : Nat} (g : Assignment n → Bool) : Assignment n → Bool :=
  fun x => !(g x)

/-- Constant-false Boolean function on `n` variables. -/
def constFalseFn (n : Nat) : Assignment n → Bool := fun _ => false

/-- Constant-true Boolean function on `n` variables. -/
def constTrueFn (n : Nat) : Assignment n → Bool := fun _ => true

/-- Fan-in-2 De Morgan Boolean formula with negations pushed to literal leaves. -/
inductive DeMorganFormula (n : Nat) where
  | const (b : Bool)
  | literal (i : Fin n) (pos : Bool)
  | and (l r : DeMorganFormula n)
  | or (l r : DeMorganFormula n)
  deriving DecidableEq, Repr

/-- Evaluate a `DeMorganFormula n` on a Boolean assignment `x`. -/
def DeMorganFormula.eval {n : Nat} : DeMorganFormula n → Assignment n → Bool
  | .const b, _ => b
  | .literal i pos, x => litFn i pos x
  | .and l r, x => l.eval x && r.eval x
  | .or l r, x => l.eval x || r.eval x

/-- Number of literal leaves (standard De Morgan formula size `L(Φ)`). -/
def DeMorganFormula.leafSize {n : Nat} : DeMorganFormula n → Nat
  | .const _ => 0
  | .literal _ _ => 1
  | .and l r => l.leafSize + r.leafSize
  | .or l r => l.leafSize + r.leafSize

/-- Total leaf count including constant leaves. -/
def DeMorganFormula.totalLeafSize {n : Nat} : DeMorganFormula n → Nat
  | .const _ => 1
  | .literal _ _ => 1
  | .and l r => l.totalLeafSize + r.totalLeafSize
  | .or l r => l.totalLeafSize + r.totalLeafSize

/-- `leafSize` is bounded above by `totalLeafSize`. -/
theorem DeMorganFormula.leafSize_le_totalLeafSize {n : Nat} (φ : DeMorganFormula n) :
    φ.leafSize ≤ φ.totalLeafSize := by
  induction φ with
  | const _ => exact Nat.zero_le 1
  | literal _ _ => exact Nat.le_refl 1
  | and l r ihl ihr => exact Nat.add_le_add ihl ihr
  | or l r ihl ihr => exact Nat.add_le_add ihl ihr

/-- Push a Boolean negation through a `DeMorganFormula n` via De Morgan's laws without
increasing `leafSize`. -/
def DeMorganFormula.neg {n : Nat} : DeMorganFormula n → DeMorganFormula n
  | .const b => .const (!b)
  | .literal i pos => .literal i (!pos)
  | .and l r => .or l.neg r.neg
  | .or l r => .and l.neg r.neg

/-- `DeMorganFormula.neg` negates formula evaluation pointwise. -/
@[simp] theorem DeMorganFormula.eval_neg {n : Nat} (φ : DeMorganFormula n) (x : Assignment n) :
    φ.neg.eval x = !(φ.eval x) := by
  induction φ with
  | const b => rfl
  | literal i pos =>
      cases pos <;> simp [DeMorganFormula.neg, DeMorganFormula.eval, litFn]
  | and l r ihl ihr =>
      simp [DeMorganFormula.neg, DeMorganFormula.eval, ihl, ihr, Bool.not_and]
  | or l r ihl ihr =>
      simp [DeMorganFormula.neg, DeMorganFormula.eval, ihl, ihr, Bool.not_or]

/-- `DeMorganFormula.neg` preserves literal leaf count identically. -/
@[simp] theorem DeMorganFormula.leafSize_neg {n : Nat} (φ : DeMorganFormula n) :
    φ.neg.leafSize = φ.leafSize := by
  induction φ with
  | const _ => rfl
  | literal _ _ => rfl
  | and _ _ ihl ihr => simp [DeMorganFormula.neg, DeMorganFormula.leafSize, ihl, ihr]
  | or _ _ ihl ihr => simp [DeMorganFormula.neg, DeMorganFormula.leafSize, ihl, ihr]

/-- Arbitrary Boolean formula over `{const, var, not, and, or}`. -/
inductive GeneralFormula (n : Nat) where
  | const (b : Bool)
  | var (i : Fin n)
  | not (sub : GeneralFormula n)
  | and (l r : GeneralFormula n)
  | or (l r : GeneralFormula n)
  deriving DecidableEq, Repr

/-- Evaluate a `GeneralFormula n` on a Boolean assignment `x`. -/
def GeneralFormula.eval {n : Nat} : GeneralFormula n → Assignment n → Bool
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

/-- Compile a `GeneralFormula n` into a `DeMorganFormula n` by pushing negations to leaves. -/
def GeneralFormula.toDeMorgan {n : Nat} : GeneralFormula n → DeMorganFormula n
  | .const b => .const b
  | .var i => .literal i true
  | .not sub => sub.toDeMorgan.neg
  | .and l r => .and l.toDeMorgan r.toDeMorgan
  | .or l r => .or l.toDeMorgan r.toDeMorgan

/-- `GeneralFormula.toDeMorgan` preserves semantics identically. -/
@[simp] theorem GeneralFormula.eval_toDeMorgan {n : Nat} (φ : GeneralFormula n)
    (x : Assignment n) : φ.toDeMorgan.eval x = φ.eval x := by
  induction φ with
  | const _ => rfl
  | var _ => rfl
  | not sub ih => simp [GeneralFormula.toDeMorgan, GeneralFormula.eval, ih]
  | and l r ihl ihr => simp [GeneralFormula.toDeMorgan, GeneralFormula.eval,
      DeMorganFormula.eval, ihl, ihr]
  | or l r ihl ihr => simp [GeneralFormula.toDeMorgan, GeneralFormula.eval,
      DeMorganFormula.eval, ihl, ihr]

/-- `GeneralFormula.toDeMorgan` preserves variable leaf count identically. -/
@[simp] theorem GeneralFormula.leafSize_toDeMorgan {n : Nat} (φ : GeneralFormula n) :
    φ.toDeMorgan.leafSize = φ.leafSize := by
  induction φ with
  | const _ => rfl
  | var _ => rfl
  | not sub ih => simp [GeneralFormula.toDeMorgan, GeneralFormula.leafSize, ih]
  | and l r ihl ihr => simp [GeneralFormula.toDeMorgan, GeneralFormula.leafSize,
      DeMorganFormula.leafSize, ihl, ihr]
  | or l r ihl ihr => simp [GeneralFormula.toDeMorgan, GeneralFormula.leafSize,
      DeMorganFormula.leafSize, ihl, ihr]

/-- Variable leaf count of a `MonoFormula n` (from `PNP.MonotoneKWAndRazborovBarrier`). -/
def monoLeafSize {n : Nat} : MonoFormula n → Nat
  | .const _ => 0
  | .var _ => 1
  | .and l r => monoLeafSize l + monoLeafSize r
  | .or l r => monoLeafSize l + monoLeafSize r

/-- Embed a `MonoFormula n` into `DeMorganFormula n` with positive literals only. -/
def monoToDeMorgan {n : Nat} : MonoFormula n → DeMorganFormula n
  | .const b => .const b
  | .var i => .literal i true
  | .and l r => .and (monoToDeMorgan l) (monoToDeMorgan r)
  | .or l r => .or (monoToDeMorgan l) (monoToDeMorgan r)

/-- `monoToDeMorgan` preserves semantics identically. -/
@[simp] theorem monoToDeMorgan_eval {n : Nat} (φ : MonoFormula n) (x : Assignment n) :
    (monoToDeMorgan φ).eval x = φ.eval x := by
  induction φ with
  | const _ => rfl
  | var _ => rfl
  | and l r ihl ihr => simp [monoToDeMorgan, DeMorganFormula.eval, MonoFormula.eval, ihl, ihr]
  | or l r ihl ihr => simp [monoToDeMorgan, DeMorganFormula.eval, MonoFormula.eval, ihl, ihr]

/-- `monoToDeMorgan` preserves leaf size identically. -/
@[simp] theorem monoToDeMorgan_leafSize {n : Nat} (φ : MonoFormula n) :
    (monoToDeMorgan φ).leafSize = monoLeafSize φ := by
  induction φ with
  | const _ => rfl
  | var _ => rfl
  | and l r ihl ihr => simp [monoToDeMorgan, DeMorganFormula.leafSize, monoLeafSize, ihl, ihr]
  | or l r ihl ihr => simp [monoToDeMorgan, DeMorganFormula.leafSize, monoLeafSize, ihl, ihr]

/-- Predicate asserting that `φ : DeMorganFormula n` computes `f : Assignment n → Bool`. -/
def ComputesDeMorgan {n : Nat} (φ : DeMorganFormula n) (f : Assignment n → Bool) : Prop :=
  ∀ x : Assignment n, φ.eval x = f x

/-- Predicate asserting that `φ : MonoFormula n` computes `f : Assignment n → Bool`. -/
def ComputesMonoFormula {n : Nat} (φ : MonoFormula n) (f : Assignment n → Bool) : Prop :=
  ∀ x : Assignment n, φ.eval x = f x

/-! ## Section 2: Combinatorial Rectangles & Formula-Induced KW Partitions -/

/-- A combinatorial rectangle on `U × V`, specified by row and column indicator predicates. -/
structure KWRect (U V : Type*) where
  -- Row membership predicate.
  row : U → Bool
  -- Column membership predicate.
  col : V → Bool

/-- Membership of a pair `(u, v)` in a combinatorial rectangle `Q`. -/
def KWRect.mem {U V : Type*} (Q : KWRect U V) (u : U) (v : V) : Bool :=
  Q.row u && Q.col v

/-- Rectangle containment: every row of `Q₁` lies in `Q₂` and every column of `Q₁` lies in `Q₂`. -/
def KWRect.SubRect {U V : Type*} (Q₁ Q₂ : KWRect U V) : Prop :=
  (∀ u, Q₁.row u = true → Q₂.row u = true) ∧
  (∀ v, Q₁.col v = true → Q₂.col v = true)

/-- The full rectangle `U × V`. -/
def KWRect.full (U V : Type*) : KWRect U V where
  row _ := true
  col _ := true

/-- The literal rectangle `R_{i, pos}` induced on `U × V` via projections `πU`, `πV`. -/
def litRect {n : Nat} {U V : Type*} (πU : U → Assignment n) (πV : V → Assignment n)
    (i : Fin n) (pos : Bool) : KWRect U V where
  row u := litFn i pos (πU u)
  col v := !(litFn i pos (πV v))

/-- The positive literal rectangle `R_{i, true}` induced on `U × V`. -/
def posLitRect {n : Nat} {U V : Type*} (πU : U → Assignment n) (πV : V → Assignment n)
    (i : Fin n) : KWRect U V :=
  litRect πU πV i true

/-- A pairwise-disjoint list of combinatorial rectangles partitioning a target rectangle `T`. -/
structure DisjointRectPartition {U V : Type*} (T : KWRect U V) where
  -- The list of rectangle pieces.
  pieces : List (KWRect U V)
  -- Exact partition property: for every `(u, v)`, the count of pieces containing `(u, v)`
  -- equals `1` if `(u, v) ∈ T` and `0` otherwise.
  exact_count : ∀ u v,
    (pieces.filter fun Q => Q.mem u v).length = if T.mem u v then 1 else 0

private theorem bool_split_row (a b c : Bool) :
    ((if a && c && b then 1 else 0) + (if a && !c && b then 1 else 0) : Nat) =
      if a && b then 1 else 0 := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem bool_split_col (a b c : Bool) :
    ((if a && (b && !c) then 1 else 0) + (if a && (b && c) then 1 else 0) : Nat) =
      if a && b then 1 else 0 := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Every `DeMorganFormula n` partitions any valid subrectangle `T` (where `φ` outputs `true` on
rows of `T` and `false` on columns of `T`) into at most `φ.leafSize` pairwise disjoint
combinatorial rectangles, each contained in some literal rectangle `litRect πU πV i pos`. -/
theorem deMorgan_subrect_kw_partition {n : Nat} {U V : Type*}
    (πU : U → Assignment n) (πV : V → Assignment n)
    (φ : DeMorganFormula n) (T : KWRect U V)
    (hU : ∀ u, T.row u = true → φ.eval (πU u) = true)
    (hV : ∀ v, T.col v = true → φ.eval (πV v) = false) :
    ∃ P : DisjointRectPartition T,
      P.pieces.length ≤ φ.leafSize ∧
      ∀ Q ∈ P.pieces, ∃ i pos, Q.SubRect (litRect πU πV i pos) := by
  induction φ generalizing T with
  | const b =>
      refine ⟨⟨[], fun u v => ?_⟩, Nat.le_refl 0, fun _ h => by cases h⟩
      cases b
      · have hrow : T.row u = false := by
          cases hr : T.row u with
          | false => rfl
          | true =>
              have := hU u hr
              simp [DeMorganFormula.eval] at this
        simp [KWRect.mem, hrow]
      · have hcol : T.col v = false := by
          cases hc : T.col v with
          | false => rfl
          | true =>
              have := hV v hc
              simp [DeMorganFormula.eval] at this
        simp [KWRect.mem, hcol]
  | literal i pos =>
      refine ⟨⟨[T], fun u v => ?_⟩, Nat.le_refl 1, fun Q hQ => ?_⟩
      · cases h : T.mem u v <;> simp [h]
      · simp only [List.mem_singleton] at hQ
        subst hQ
        refine ⟨i, pos, fun u hu => ?_, fun v hv => ?_⟩
        · simpa [litRect, DeMorganFormula.eval] using hU u hu
        · have hv' := hV v hv
          simp [litRect, DeMorganFormula.eval] at hv' ⊢
          exact hv'
  | or l r ihl ihr =>
      let T₁ : KWRect U V := ⟨fun u => T.row u && l.eval (πU u), T.col⟩
      let T₂ : KWRect U V := ⟨fun u => T.row u && !(l.eval (πU u)), T.col⟩
      have hU₁ : ∀ u, T₁.row u = true → l.eval (πU u) = true := by
        intro u hu; exact (Bool.and_eq_true_iff.mp hu).2
      have hV₁ : ∀ v, T₁.col v = true → l.eval (πV v) = false := by
        intro v hv
        have := hV v hv
        simp only [DeMorganFormula.eval, Bool.or_eq_false_iff] at this
        exact this.1
      have hU₂ : ∀ u, T₂.row u = true → r.eval (πU u) = true := by
        intro u hu
        have ⟨hTu, hnl⟩ := Bool.and_eq_true_iff.mp hu
        have hor := hU u hTu
        simp only [DeMorganFormula.eval] at hor
        cases hl : l.eval (πU u) with
        | true => simp [hl] at hnl
        | false => simpa [hl] using hor
      have hV₂ : ∀ v, T₂.col v = true → r.eval (πV v) = false := by
        intro v hv
        have := hV v hv
        simp only [DeMorganFormula.eval, Bool.or_eq_false_iff] at this
        exact this.2
      obtain ⟨P₁, hlen₁, hsub₁⟩ := ihl T₁ hU₁ hV₁
      obtain ⟨P₂, hlen₂, hsub₂⟩ := ihr T₂ hU₂ hV₂
      refine ⟨⟨P₁.pieces ++ P₂.pieces, fun u v => ?_⟩, ?_, fun Q hQ => ?_⟩
      · rw [List.filter_append, List.length_append, P₁.exact_count u v, P₂.exact_count u v]
        exact bool_split_row (T.row u) (T.col v) (l.eval (πU u))
      · rw [List.length_append]
        exact Nat.add_le_add hlen₁ hlen₂
      · rcases List.mem_append.mp hQ with h₁ | h₂
        · exact hsub₁ Q h₁
        · exact hsub₂ Q h₂
  | and l r ihl ihr =>
      let T₁ : KWRect U V := ⟨T.row, fun v => T.col v && !(l.eval (πV v))⟩
      let T₂ : KWRect U V := ⟨T.row, fun v => T.col v && l.eval (πV v)⟩
      have hU₁ : ∀ u, T₁.row u = true → l.eval (πU u) = true := by
        intro u hu
        have := hU u hu
        simp only [DeMorganFormula.eval, Bool.and_eq_true_iff] at this
        exact this.1
      have hV₁ : ∀ v, T₁.col v = true → l.eval (πV v) = false := by
        intro v hv
        have hnl := (Bool.and_eq_true_iff.mp hv).2
        cases hl : l.eval (πV v) with
        | false => rfl
        | true => simp [hl] at hnl
      have hU₂ : ∀ u, T₂.row u = true → r.eval (πU u) = true := by
        intro u hu
        have := hU u hu
        simp only [DeMorganFormula.eval, Bool.and_eq_true_iff] at this
        exact this.2
      have hV₂ : ∀ v, T₂.col v = true → r.eval (πV v) = false := by
        intro v hv
        have ⟨hTv, hl⟩ := Bool.and_eq_true_iff.mp hv
        have hand := hV v hTv
        simp only [DeMorganFormula.eval] at hand
        simpa [hl] using hand
      obtain ⟨P₁, hlen₁, hsub₁⟩ := ihl T₁ hU₁ hV₁
      obtain ⟨P₂, hlen₂, hsub₂⟩ := ihr T₂ hU₂ hV₂
      refine ⟨⟨P₁.pieces ++ P₂.pieces, fun u v => ?_⟩, ?_, fun Q hQ => ?_⟩
      · rw [List.filter_append, List.length_append, P₁.exact_count u v, P₂.exact_count u v]
        exact bool_split_col (T.row u) (T.col v) (l.eval (πV v))
      · rw [List.length_append]
        exact Nat.add_le_add hlen₁ hlen₂
      · rcases List.mem_append.mp hQ with h₁ | h₂
        · exact hsub₁ Q h₁
        · exact hsub₂ Q h₂

/-- **Formula-Induced KW Partition (`formula_kw_partition`):** Every `DeMorganFormula n` computing
`f` partitions `U × V` (for any `U ⊆ f⁻¹(1)`, `V ⊆ f⁻¹(0)`) into at most `φ.leafSize` pairwise
disjoint combinatorial rectangles, each contained in a literal rectangle `litRect πU πV i pos`. -/
theorem formula_kw_partition {n : Nat} {U V : Type*}
    (πU : U → Assignment n) (πV : V → Assignment n)
    {f : Assignment n → Bool} (φ : DeMorganFormula n)
    (hφ : ComputesDeMorgan φ f)
    (hU : ∀ u, f (πU u) = true) (hV : ∀ v, f (πV v) = false) :
    ∃ P : DisjointRectPartition (KWRect.full U V),
      P.pieces.length ≤ φ.leafSize ∧
      ∀ Q ∈ P.pieces, ∃ i pos, Q.SubRect (litRect πU πV i pos) :=
  deMorgan_subrect_kw_partition πU πV φ (KWRect.full U V)
    (fun u _ => (hφ (πU u)).trans (hU u))
    (fun v _ => (hφ (πV v)).trans (hV v))

/-- Monotone counterpart: every `MonoFormula n` partitions any valid subrectangle `T` into at
most `monoLeafSize φ` pairwise disjoint combinatorial rectangles, each contained in a positive
literal rectangle `posLitRect πU πV i`. -/
theorem mono_subrect_kw_partition {n : Nat} {U V : Type*}
    (πU : U → Assignment n) (πV : V → Assignment n)
    (φ : MonoFormula n) (T : KWRect U V)
    (hU : ∀ u, T.row u = true → φ.eval (πU u) = true)
    (hV : ∀ v, T.col v = true → φ.eval (πV v) = false) :
    ∃ P : DisjointRectPartition T,
      P.pieces.length ≤ monoLeafSize φ ∧
      ∀ Q ∈ P.pieces, ∃ i, Q.SubRect (posLitRect πU πV i) := by
  induction φ generalizing T with
  | const b =>
      refine ⟨⟨[], fun u v => ?_⟩, Nat.le_refl 0, fun _ h => by cases h⟩
      cases b
      · have hrow : T.row u = false := by
          cases hr : T.row u with
          | false => rfl
          | true =>
              have := hU u hr
              simp [MonoFormula.eval] at this
        simp [KWRect.mem, hrow]
      · have hcol : T.col v = false := by
          cases hc : T.col v with
          | false => rfl
          | true =>
              have := hV v hc
              simp [MonoFormula.eval] at this
        simp [KWRect.mem, hcol]
  | var i =>
      refine ⟨⟨[T], fun u v => ?_⟩, Nat.le_refl 1, fun Q hQ => ?_⟩
      · cases h : T.mem u v <;> simp [h]
      · simp only [List.mem_singleton] at hQ
        subst hQ
        refine ⟨i, fun u hu => ?_, fun v hv => ?_⟩
        · simpa [posLitRect, litRect, litFn, MonoFormula.eval] using hU u hu
        · have hv' := hV v hv
          simp [posLitRect, litRect, litFn, MonoFormula.eval] at hv' ⊢
          exact hv'
  | or l r ihl ihr =>
      let T₁ : KWRect U V := ⟨fun u => T.row u && l.eval (πU u), T.col⟩
      let T₂ : KWRect U V := ⟨fun u => T.row u && !(l.eval (πU u)), T.col⟩
      have hU₁ : ∀ u, T₁.row u = true → l.eval (πU u) = true :=
        fun u hu => (Bool.and_eq_true_iff.mp hu).2
      have hV₁ : ∀ v, T₁.col v = true → l.eval (πV v) = false := by
        intro v hv
        have := hV v hv
        simp only [MonoFormula.eval, Bool.or_eq_false_iff] at this
        exact this.1
      have hU₂ : ∀ u, T₂.row u = true → r.eval (πU u) = true := by
        intro u hu
        have ⟨hTu, hnl⟩ := Bool.and_eq_true_iff.mp hu
        have hor := hU u hTu
        simp only [MonoFormula.eval] at hor
        cases hl : l.eval (πU u) with
        | true => simp [hl] at hnl
        | false => simpa [hl] using hor
      have hV₂ : ∀ v, T₂.col v = true → r.eval (πV v) = false := by
        intro v hv
        have := hV v hv
        simp only [MonoFormula.eval, Bool.or_eq_false_iff] at this
        exact this.2
      obtain ⟨P₁, hlen₁, hsub₁⟩ := ihl T₁ hU₁ hV₁
      obtain ⟨P₂, hlen₂, hsub₂⟩ := ihr T₂ hU₂ hV₂
      refine ⟨⟨P₁.pieces ++ P₂.pieces, fun u v => ?_⟩, ?_, fun Q hQ => ?_⟩
      · rw [List.filter_append, List.length_append, P₁.exact_count u v, P₂.exact_count u v]
        exact bool_split_row (T.row u) (T.col v) (l.eval (πU u))
      · rw [List.length_append]
        exact Nat.add_le_add hlen₁ hlen₂
      · rcases List.mem_append.mp hQ with h₁ | h₂
        · exact hsub₁ Q h₁
        · exact hsub₂ Q h₂
  | and l r ihl ihr =>
      let T₁ : KWRect U V := ⟨T.row, fun v => T.col v && !(l.eval (πV v))⟩
      let T₂ : KWRect U V := ⟨T.row, fun v => T.col v && l.eval (πV v)⟩
      have hU₁ : ∀ u, T₁.row u = true → l.eval (πU u) = true := by
        intro u hu
        have := hU u hu
        simp only [MonoFormula.eval, Bool.and_eq_true_iff] at this
        exact this.1
      have hV₁ : ∀ v, T₁.col v = true → l.eval (πV v) = false := by
        intro v hv
        have hnl := (Bool.and_eq_true_iff.mp hv).2
        cases hl : l.eval (πV v) with
        | false => rfl
        | true => simp [hl] at hnl
      have hU₂ : ∀ u, T₂.row u = true → r.eval (πU u) = true := by
        intro u hu
        have := hU u hu
        simp only [MonoFormula.eval, Bool.and_eq_true_iff] at this
        exact this.2
      have hV₂ : ∀ v, T₂.col v = true → r.eval (πV v) = false := by
        intro v hv
        have ⟨hTv, hl⟩ := Bool.and_eq_true_iff.mp hv
        have hand := hV v hTv
        simp only [MonoFormula.eval] at hand
        simpa [hl] using hand
      obtain ⟨P₁, hlen₁, hsub₁⟩ := ihl T₁ hU₁ hV₁
      obtain ⟨P₂, hlen₂, hsub₂⟩ := ihr T₂ hU₂ hV₂
      refine ⟨⟨P₁.pieces ++ P₂.pieces, fun u v => ?_⟩, ?_, fun Q hQ => ?_⟩
      · rw [List.filter_append, List.length_append, P₁.exact_count u v, P₂.exact_count u v]
        exact bool_split_col (T.row u) (T.col v) (l.eval (πV v))
      · rw [List.length_append]
        exact Nat.add_le_add hlen₁ hlen₂
      · rcases List.mem_append.mp hQ with h₁ | h₂
        · exact hsub₁ Q h₁
        · exact hsub₂ Q h₂

/-- **Monotone Formula-Induced KW Partition (`monoFormula_kw_partition`):** Every `MonoFormula n`
computing `f` partitions `U × V` into at most `monoLeafSize φ` pairwise disjoint combinatorial
rectangles, each contained in a positive literal rectangle `posLitRect πU πV i`. -/
theorem monoFormula_kw_partition {n : Nat} {U V : Type*}
    (πU : U → Assignment n) (πV : V → Assignment n)
    {f : Assignment n → Bool} (φ : MonoFormula n)
    (hφ : ComputesMonoFormula φ f)
    (hU : ∀ u, f (πU u) = true) (hV : ∀ v, f (πV v) = false) :
    ∃ P : DisjointRectPartition (KWRect.full U V),
      P.pieces.length ≤ monoLeafSize φ ∧
      ∀ Q ∈ P.pieces, ∃ i, Q.SubRect (posLitRect πU πV i) :=
  mono_subrect_kw_partition πU πV φ (KWRect.full U V)
    (fun u _ => (hφ (πU u)).trans (hU u))
    (fun v _ => (hφ (πV v)).trans (hV v))

/-! ## Section 3: Matrix Restriction, Rank Calculus, & Submodularity Over Every Field -/

/-- Restrict a matrix `A : Matrix U V F` to a combinatorial rectangle `R × C`, zeroing all
entries outside `R × C`. -/
def restrictMat {U V F : Type*} [Zero F] (A : Matrix U V F)
    (R : U → Bool) (C : V → Bool) : Matrix U V F :=
  Matrix.of fun u v => if R u && C v then A u v else 0

/-- Restrict a matrix `A : Matrix U V F` to a `KWRect U V`. -/
def restrictRect {U V F : Type*} [Zero F] (A : Matrix U V F) (Q : KWRect U V) : Matrix U V F :=
  restrictMat A Q.row Q.col

/-- Razborov's Boolean-function submatrix `A_g`: keeps entry `(u, v)` iff `g (πU u) = true`
and `g (πV v) = false`, and zeros all other entries. -/
def funcMat {n : Nat} {U V F : Type*} [Zero F]
    (A : Matrix U V F) (πU : U → Assignment n) (πV : V → Assignment n)
    (g : Assignment n → Bool) : Matrix U V F :=
  restrictMat A (fun u => g (πU u)) (fun v => !(g (πV v)))

/-- Restricting to the full rectangle leaves `A` unchanged. -/
@[simp] theorem restrictRect_full {U V F : Type*} [Zero F] (A : Matrix U V F) :
    restrictRect A (KWRect.full U V) = A := by
  ext u v; simp [restrictRect, restrictMat, KWRect.full]

/-- If `f (πU u) = true` for all `u` and `f (πV v) = false` for all `v`, then `A_f = A`. -/
theorem funcMat_eq_self {n : Nat} {U V F : Type*} [Zero F]
    (A : Matrix U V F) (πU : U → Assignment n) (πV : V → Assignment n)
    {f : Assignment n → Bool} (hU : ∀ u, f (πU u) = true) (hV : ∀ v, f (πV v) = false) :
    funcMat A πU πV f = A := by
  ext u v; simp [funcMat, restrictMat, hU u, hV v]

/-- For a constant function, `funcMat A πU πV (constFalseFn n) = 0`. -/
@[simp] theorem funcMat_constFalse {n : Nat} {U V F : Type*} [Zero F]
    (A : Matrix U V F) (πU : U → Assignment n) (πV : V → Assignment n) :
    funcMat A πU πV (constFalseFn n) = 0 := by
  ext u v; simp [funcMat, restrictMat, constFalseFn]

/-- For a constant function, `funcMat A πU πV (constTrueFn n) = 0`. -/
@[simp] theorem funcMat_constTrue {n : Nat} {U V F : Type*} [Zero F]
    (A : Matrix U V F) (πU : U → Assignment n) (πV : V → Assignment n) :
    funcMat A πU πV (constTrueFn n) = 0 := by
  ext u v; simp [funcMat, restrictMat, constTrueFn]

/-- `funcMat` of a literal agrees with `restrictRect` on `litRect`. -/
theorem funcMat_lit_eq_restrictRect {n : Nat} {U V F : Type*} [Zero F]
    (A : Matrix U V F) (πU : U → Assignment n) (πV : V → Assignment n)
    (i : Fin n) (pos : Bool) :
    funcMat A πU πV (litFn i pos) = restrictRect A (litRect πU πV i pos) := rfl

/-- Transpose swaps row and column predicates of `restrictMat`. -/
theorem restrictMat_transpose {U V F : Type*} [Zero F]
    (A : Matrix U V F) (R : U → Bool) (C : V → Bool) :
    (restrictMat A R C)ᵀ = restrictMat Aᵀ C R := by
  ext v u
  simp only [transpose_apply, restrictMat, of_apply, Bool.and_comm]

/-- Subadditivity of `Matrix.rank` over an arbitrary field `F`. -/
theorem matrix_rank_add_le {U V F : Type*} [Fintype U] [Fintype V] [Field F]
    (A B : Matrix U V F) : (A + B).rank ≤ A.rank + B.rank := by
  have hle : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    rw [Matrix.mulVecLin_add, LinearMap.add_apply]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  have hfin : Module.finrank F (LinearMap.range (A + B).mulVecLin) ≤
      Module.finrank F (LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin :
        Submodule F (U → F)) := Submodule.finrank_mono hle
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  simp only [Matrix.rank] at *
  omega

/-- Subadditivity of `Matrix.rank` over a list sum of matrices. -/
theorem matrix_rank_list_sum_le {U V F : Type*} [Fintype U] [Fintype V] [Field F]
    (Ms : List (Matrix U V F)) :
    Ms.sum.rank ≤ (Ms.map Matrix.rank).sum := by
  induction Ms with
  | nil => simp [Matrix.rank_zero]
  | cons M Ms ih =>
      simp only [List.sum_cons, List.map_cons]
      exact (matrix_rank_add_le M Ms.sum).trans (Nat.add_le_add_left ih M.rank)

/-- Entrywise sum of `restrictRect A Q` across a disjoint partition equals `restrictRect A T`. -/
theorem list_sum_restrictRect_of_partition {U V F : Type*} [AddCommMonoid F]
    (A : Matrix U V F) {T : KWRect U V} (P : DisjointRectPartition T) :
    (P.pieces.map (restrictRect A)).sum = restrictRect A T := by
  ext u v
  have hsum_apply : ∀ (ls : List (Matrix U V F)), ls.sum u v = (ls.map fun M => M u v).sum := by
    intro ls
    induction ls with
    | nil => simp
    | cons M ls ih => simp [ih]
  rw [hsum_apply, List.map_map]
  have hfilt : ∀ (qs : List (KWRect U V)),
      (qs.map fun Q => restrictRect A Q u v).sum =
        ((qs.filter fun Q => Q.mem u v).length) • A u v := by
    intro qs
    induction qs with
    | nil => simp
    | cons Q qs ih =>
        rw [List.map_cons, List.sum_cons, List.filter_cons, ih]
        have hhead : restrictRect A Q u v = if Q.mem u v then A u v else 0 := rfl
        rw [hhead]
        cases hQ : Q.mem u v with
        | true => simp [succ_nsmul']
        | false => simp
  have h1 := hfilt P.pieces
  rw [show (List.map ((fun M : Matrix U V F => M u v) ∘ restrictRect A) P.pieces) =
      (P.pieces.map fun Q => restrictRect A Q u v) from rfl, h1, P.exact_count u v]
  have hT : restrictRect A T u v = if T.mem u v then A u v else 0 := rfl
  rw [hT]
  cases T.mem u v <;> simp

/-- Diagonal indicator matrix for a Boolean predicate `P : α → Bool`. -/
def diagPred {α F : Type*} [DecidableEq α] [Zero F] [One F] (P : α → Bool) : Matrix α α F :=
  Matrix.diagonal fun a => if P a then 1 else 0

/-- Factoring a nested rectangle restriction via left/right diagonal projection matrices. -/
theorem restrictMat_eq_diag_mul_diag {U V F : Type*}
    [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] [Semiring F]
    (A : Matrix U V F) {R₁ R₂ : U → Bool} {C₁ C₂ : V → Bool}
    (hR : ∀ u, R₁ u = true → R₂ u = true) (hC : ∀ v, C₁ v = true → C₂ v = true) :
    restrictMat A R₁ C₁ = diagPred R₁ * restrictMat A R₂ C₂ * diagPred C₁ := by
  ext u v
  simp only [diagPred, Matrix.diagonal_mul, Matrix.mul_diagonal, restrictMat, of_apply]
  cases h1 : R₁ u with
  | false => simp
  | true =>
      have h2 := hR u h1
      cases hc1 : C₁ v with
      | false => simp
      | true =>
          have hc2 := hC v hc1
          simp [h2, hc2]

/-- **Subrectangle Rank Monotonicity (`rank_restrictMat_mono`):** Shrinking the row or column
predicate of `restrictMat` never increases matrix rank over any field `F`. -/
theorem rank_restrictMat_mono {U V F : Type*} [Fintype U] [Fintype V] [Field F]
    (A : Matrix U V F) {R₁ R₂ : U → Bool} {C₁ C₂ : V → Bool}
    (hR : ∀ u, R₁ u = true → R₂ u = true) (hC : ∀ v, C₁ v = true → C₂ v = true) :
    (restrictMat A R₁ C₁).rank ≤ (restrictMat A R₂ C₂).rank := by
  classical
  rw [restrictMat_eq_diag_mul_diag A hR hC]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- **Subrectangle Rank Monotonicity for `KWRect`.** -/
theorem rank_restrictRect_mono {U V F : Type*} [Fintype U] [Fintype V] [Field F]
    (A : Matrix U V F) {Q₁ Q₂ : KWRect U V} (hsub : Q₁.SubRect Q₂) :
    (restrictRect A Q₁).rank ≤ (restrictRect A Q₂).rank :=
  rank_restrictMat_mono A hsub.1 hsub.2

/-- Row space of `restrictMat A R C` equals the span of rows `u` with `R u = true` of
`restrictMat A (fun _ => true) C`. -/
private theorem span_row_restrictMat {U V F : Type*} [Fintype U] [Fintype V] [Field F]
    (A : Matrix U V F) (R : U → Bool) (C : V → Bool) :
    Submodule.span F (Set.range (restrictMat A R C).row) =
      Submodule.span F ((fun u => (restrictMat A (fun _ => true) C).row u) '' {u | R u = true}) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨u, rfl⟩
    by_cases hu : R u = true
    · refine Submodule.subset_span ⟨u, hu, ?_⟩
      ext v; simp [restrictMat, hu]
    · have hzero : (restrictMat A R C).row u = 0 := by
        ext v; simp [restrictMat, hu]
      rw [hzero]
      exact Submodule.zero_mem _
  · rw [Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    have hu' : R u = true := hu
    refine Submodule.subset_span ⟨u, ?_⟩
    ext v; simp [restrictMat, hu']

/-- **Row-Union Submodularity (`rank_restrictMat_row_union`):** Over any field `F`, restricting
columns to `C` and taking row union/intersection satisfies Grassmann submodularity. -/
theorem rank_restrictMat_row_union {U V F : Type*} [Fintype U] [Fintype V] [Field F]
    (A : Matrix U V F) (R₁ R₂ : U → Bool) (C : V → Bool) :
    (restrictMat A (fun u => R₁ u || R₂ u) C).rank +
        (restrictMat A (fun u => R₁ u && R₂ u) C).rank ≤
      (restrictMat A R₁ C).rank + (restrictMat A R₂ C).rank := by
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row,
    Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
  rw [span_row_restrictMat, span_row_restrictMat, span_row_restrictMat, span_row_restrictMat]
  let f : U → (V → F) := fun u => (restrictMat A (fun _ => true) C).row u
  let W₁ : Submodule F (V → F) := Submodule.span F (f '' {u | R₁ u = true})
  let W₂ : Submodule F (V → F) := Submodule.span F (f '' {u | R₂ u = true})
  have hsup : Submodule.span F (f '' {u | (R₁ u || R₂ u) = true}) = W₁ ⊔ W₂ := by
    have hset : {u | (R₁ u || R₂ u) = true} = {u | R₁ u = true} ∪ {u | R₂ u = true} := by
      ext u; simp [Bool.or_eq_true]
    rw [hset, Set.image_union, Submodule.span_union]
  have hinf : Submodule.span F (f '' {u | (R₁ u && R₂ u) = true}) ≤ W₁ ⊓ W₂ := by
    rw [Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hu
    exact ⟨Submodule.subset_span ⟨u, h1, rfl⟩, Submodule.subset_span ⟨u, h2, rfl⟩⟩
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
  have hmono := Submodule.finrank_mono hinf
  change Module.finrank F (Submodule.span F (f '' {u | (R₁ u || R₂ u) = true})) +
      Module.finrank F (Submodule.span F (f '' {u | (R₁ u && R₂ u) = true})) ≤
    Module.finrank F W₁ + Module.finrank F W₂
  rw [hsup]
  omega

/-- **Column-Union Submodularity (`rank_restrictMat_col_union`):** Dual of
`rank_restrictMat_row_union` via matrix transposition over any field `F`. -/
theorem rank_restrictMat_col_union {U V F : Type*} [Fintype U] [Fintype V] [Field F]
    (A : Matrix U V F) (R : U → Bool) (C₁ C₂ : V → Bool) :
    (restrictMat A R (fun v => C₁ v || C₂ v)).rank +
        (restrictMat A R (fun v => C₁ v && C₂ v)).rank ≤
      (restrictMat A R C₁).rank + (restrictMat A R C₂).rank := by
  have h := rank_restrictMat_row_union Aᵀ C₁ C₂ R
  simpa only [← restrictMat_transpose, Matrix.rank_transpose] using h

/-- **Corner-Block Rank Submodularity (`rank_restrictMat_corner`):** For any nested predicates
`R' ≤ R` and `C' ≤ C` and any matrix `A` over a field `F`,
`rank(A|_{R, C'}) + rank(A|_{R', C}) ≤ rank(A|_{R, C}) + rank(A|_{R', C'})`.
Proved via rank-nullity on coordinate projection onto `R'`. -/
theorem rank_restrictMat_corner {U V F : Type*} [Fintype U] [Fintype V] [Field F]
    (A : Matrix U V F) {R' R : U → Bool} {C' C : V → Bool}
    (hR : ∀ u, R' u = true → R u = true) (hC : ∀ v, C' v = true → C v = true) :
    (restrictMat A R C').rank + (restrictMat A R' C).rank ≤
      (restrictMat A R C).rank + (restrictMat A R' C').rank := by
  let M : Matrix U V F := restrictMat A R C
  let MR : Matrix U V F := restrictMat A R C'
  let MC : Matrix U V F := restrictMat A R' C
  let M0 : Matrix U V F := restrictMat A R' C'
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
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M, MR, restrictMat, of_apply]
    refine Finset.sum_congr rfl fun v _ => ?_
    cases hcv : C' v with
    | false => simp
    | true => simp [hC v hcv]
  have hπ_M : ∀ x : V → F, π (M.mulVecLin x) = MC.mulVecLin x := by
    intro x; ext u
    simp only [π, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVecLin_apply, Matrix.mulVec,
      dotProduct, M, MC, restrictMat, of_apply]
    cases hr : R' u with
    | false => simp
    | true => simp [hR u hr]
  have hπ_MR : ∀ x : V → F, π (MR.mulVecLin x) = M0.mulVecLin x := by
    intro x; ext u
    simp only [π, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVecLin_apply, Matrix.mulVec,
      dotProduct, MR, M0, restrictMat, of_apply]
    cases hr : R' u with
    | false => simp
    | true => simp [hR u hr]
  have hrange_W : LinearMap.range (π.domRestrict W) = LinearMap.range MC.mulVecLin := by
    ext y
    simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, Subtype.exists]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x, (hπ_M x).symm⟩
    · rintro ⟨x, rfl⟩; exact ⟨M.mulVecLin x, ⟨x, rfl⟩, hπ_M x⟩
  have hrange_W₁ : LinearMap.range (π.domRestrict W₁) = LinearMap.range M0.mulVecLin := by
    ext y
    simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, Subtype.exists]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x, (hπ_MR x).symm⟩
    · rintro ⟨x, rfl⟩; exact ⟨MR.mulVecLin x, ⟨x, rfl⟩, hπ_MR x⟩
  have hrn_W := LinearMap.finrank_range_add_finrank_ker (π.domRestrict W)
  have hrn_W₁ := LinearMap.finrank_range_add_finrank_ker (π.domRestrict W₁)
  rw [hrange_W] at hrn_W
  rw [hrange_W₁] at hrn_W₁
  let incl : LinearMap.ker (π.domRestrict W₁) →ₗ[F] LinearMap.ker (π.domRestrict W) :=
    { toFun := fun ⟨⟨v, hv₁⟩, hker⟩ => ⟨⟨v, hW₁_le_W hv₁⟩, hker⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective incl := by
    intro ⟨⟨v₁, _⟩, _⟩ ⟨⟨v₂, _⟩, _⟩ h
    have hv : v₁ = v₂ := congrArg (fun z => z.1.1) h
    subst hv; rfl
  have hker_le : Module.finrank F (LinearMap.ker (π.domRestrict W₁)) ≤
      Module.finrank F (LinearMap.ker (π.domRestrict W)) :=
    LinearMap.finrank_le_finrank_of_injective hinj
  change Module.finrank F W₁ + Module.finrank F (LinearMap.range MC.mulVecLin) ≤
    Module.finrank F W + Module.finrank F (LinearMap.range M0.mulVecLin)
  omega

/-- **Razborov's Matrix-Rank Submodularity Theorem (`razborov_matrix_rank_submodular`):**
Over every field `F`, for any matrix `A : Matrix U V F` and any Boolean functions
`g₁, g₂ : Assignment n → Bool`, the rank complexity measure `g ↦ (funcMat A πU πV g).rank`
is strictly submodular:
`rank(A_{g₁ ∨ g₂}) + rank(A_{g₁ ∧ g₂}) ≤ rank(A_{g₁}) + rank(A_{g₂})`. -/
theorem razborov_matrix_rank_submodular {n : Nat} {U V F : Type*}
    [Fintype U] [Fintype V] [Field F]
    (A : Matrix U V F) (πU : U → Assignment n) (πV : V → Assignment n)
    (g₁ g₂ : Assignment n → Bool) :
    (funcMat A πU πV (orFn g₁ g₂)).rank + (funcMat A πU πV (andFn g₁ g₂)).rank ≤
      (funcMat A πU πV g₁).rank + (funcMat A πU πV g₂).rank := by
  let R₁ : U → Bool := fun u => g₁ (πU u)
  let R₂ : U → Bool := fun u => g₂ (πU u)
  let C₁ : V → Bool := fun v => !(g₁ (πV v))
  let C₂ : V → Bool := fun v => !(g₂ (πV v))
  have hor_eq : funcMat A πU πV (orFn g₁ g₂) =
      restrictMat A (fun u => R₁ u || R₂ u) (fun v => C₁ v && C₂ v) := by
    ext u v; simp [funcMat, restrictMat, orFn, R₁, R₂, C₁, C₂, Bool.not_or]
  have hand_eq : funcMat A πU πV (andFn g₁ g₂) =
      restrictMat A (fun u => R₁ u && R₂ u) (fun v => C₁ v || C₂ v) := by
    ext u v; simp [funcMat, restrictMat, andFn, R₁, R₂, C₁, C₂, Bool.not_and]
  have h1 := rank_restrictMat_row_union A R₁ R₂ (fun v => C₁ v && C₂ v)
  have h2 := rank_restrictMat_col_union A (fun u => R₁ u && R₂ u) C₁ C₂
  have h3 := rank_restrictMat_corner A
    (R' := fun u => R₁ u && R₂ u) (R := R₁)
    (C' := fun v => C₁ v && C₂ v) (C := C₁)
    (fun u hu => (Bool.and_eq_true_iff.mp hu).1)
    (fun v hv => (Bool.and_eq_true_iff.mp hv).1)
  have h4 := rank_restrictMat_corner A
    (R' := fun u => R₁ u && R₂ u) (R := R₂)
    (C' := fun v => C₁ v && C₂ v) (C := C₂)
    (fun u hu => (Bool.and_eq_true_iff.mp hu).2)
    (fun v hv => (Bool.and_eq_true_iff.mp hv).2)
  rw [hor_eq, hand_eq]
  change (restrictMat A (fun u => R₁ u || R₂ u) (fun v => C₁ v && C₂ v)).rank +
      (restrictMat A (fun u => R₁ u && R₂ u) (fun v => C₁ v || C₂ v)).rank ≤
    (restrictMat A R₁ C₁).rank + (restrictMat A R₂ C₂).rank
  omega

/-! ## Section 4: Formal Complexity Measures & Razborov's Matrix-Rank Formula Lower Bounds -/

/-- A nonnegative integer complexity measure `μ : (Assignment n → Bool) → Nat` is **submodular**
if `μ(g₁ ∨ g₂) + μ(g₁ ∧ g₂) ≤ μ(g₁) + μ(g₂)` for all Boolean functions `g₁, g₂`. -/
def IsSubmodularMeasure {n : Nat} (μ : (Assignment n → Bool) → Nat) : Prop :=
  ∀ g₁ g₂ : Assignment n → Bool, μ (orFn g₁ g₂) + μ (andFn g₁ g₂) ≤ μ g₁ + μ g₂

/-- A **formal complexity measure** for general De Morgan formulas with literal bound `M`:
vanishes on constants, is bounded by `M` on all `2n` literals, and is subadditive under `∨` and `∧`. -/
structure IsFormalMeasure {n : Nat} (μ : (Assignment n → Bool) → Nat) (M : Nat) : Prop where
  -- Vanishes on constant `false`.
  zero_false : μ (constFalseFn n) = 0
  -- Vanishes on constant `true`.
  zero_true : μ (constTrueFn n) = 0
  -- Bounded by `M` on every positive and negative literal.
  lit_le : ∀ (i : Fin n) (pos : Bool), μ (litFn i pos) ≤ M
  -- Subadditive under disjunction.
  or_le : ∀ g₁ g₂, μ (orFn g₁ g₂) ≤ μ g₁ + μ g₂
  -- Subadditive under conjunction.
  and_le : ∀ g₁ g₂, μ (andFn g₁ g₂) ≤ μ g₁ + μ g₂

/-- A **monotone formal complexity measure** with positive-literal bound `M`: vanishes on
constants, is bounded by `M` on all `n` positive literals `x_i`, and is subadditive under
`∨` and `∧`. -/
structure IsMonoFormalMeasure {n : Nat} (μ : (Assignment n → Bool) → Nat) (M : Nat) : Prop where
  -- Vanishes on constant `false`.
  zero_false : μ (constFalseFn n) = 0
  -- Vanishes on constant `true`.
  zero_true : μ (constTrueFn n) = 0
  -- Bounded by `M` on every positive literal `x_i`.
  posLit_le : ∀ i : Fin n, μ (litFn i true) ≤ M
  -- Subadditive under disjunction.
  or_le : ∀ g₁ g₂, μ (orFn g₁ g₂) ≤ μ g₁ + μ g₂
  -- Subadditive under conjunction.
  and_le : ∀ g₁ g₂, μ (andFn g₁ g₂) ≤ μ g₁ + μ g₂

/-- Every submodular measure is automatically subadditive under both `∨` and `∧`. -/
theorem IsSubmodularMeasure.or_le {n : Nat} {μ : (Assignment n → Bool) → Nat}
    (h : IsSubmodularMeasure μ) (g₁ g₂ : Assignment n → Bool) :
    μ (orFn g₁ g₂) ≤ μ g₁ + μ g₂ := by
  have := h g₁ g₂; omega

/-- Every submodular measure is automatically subadditive under `∧`. -/
theorem IsSubmodularMeasure.and_le {n : Nat} {μ : (Assignment n → Bool) → Nat}
    (h : IsSubmodularMeasure μ) (g₁ g₂ : Assignment n → Bool) :
    μ (andFn g₁ g₂) ≤ μ g₁ + μ g₂ := by
  have := h g₁ g₂; omega

/-- **Formal Complexity Measure Lower Bound (`formalMeasure_le_leafSize`):** For any formal
complexity measure `μ` with literal bound `M`, every `DeMorganFormula n` computing `f` satisfies
`μ f ≤ φ.leafSize * M`. -/
theorem formalMeasure_le_leafSize {n : Nat} {μ : (Assignment n → Bool) → Nat} {M : Nat}
    (hμ : IsFormalMeasure μ M) {f : Assignment n → Bool} (φ : DeMorganFormula n)
    (hφ : ComputesDeMorgan φ f) :
    μ f ≤ φ.leafSize * M := by
  have hfun : f = φ.eval := funext fun x => (hφ x).symm
  rw [hfun]
  clear hφ hfun f
  induction φ with
  | const b =>
      cases b
      · change μ (constFalseFn n) ≤ 0 * M; rw [hμ.zero_false]; omega
      · change μ (constTrueFn n) ≤ 0 * M; rw [hμ.zero_true]; omega
  | literal i pos =>
      change μ (litFn i pos) ≤ 1 * M
      simpa [Nat.one_mul] using hμ.lit_le i pos
  | and l r ihl ihr =>
      change μ (andFn l.eval r.eval) ≤ (l.leafSize + r.leafSize) * M
      rw [Nat.add_mul]
      exact (hμ.and_le l.eval r.eval).trans (Nat.add_le_add ihl ihr)
  | or l r ihl ihr =>
      change μ (orFn l.eval r.eval) ≤ (l.leafSize + r.leafSize) * M
      rw [Nat.add_mul]
      exact (hμ.or_le l.eval r.eval).trans (Nat.add_le_add ihl ihr)

/-- **Monotone Formal Complexity Measure Lower Bound (`monoFormalMeasure_le_leafSize`):**
For any monotone formal complexity measure `μ` with positive-literal bound `M`, every
`MonoFormula n` computing `f` satisfies `μ f ≤ monoLeafSize φ * M`. -/
theorem monoFormalMeasure_le_leafSize {n : Nat} {μ : (Assignment n → Bool) → Nat} {M : Nat}
    (hμ : IsMonoFormalMeasure μ M) {f : Assignment n → Bool} (φ : MonoFormula n)
    (hφ : ComputesMonoFormula φ f) :
    μ f ≤ monoLeafSize φ * M := by
  have hfun : f = φ.eval := funext fun x => (hφ x).symm
  rw [hfun]
  clear hφ hfun f
  induction φ with
  | const b =>
      cases b
      · change μ (constFalseFn n) ≤ 0 * M; rw [hμ.zero_false]; omega
      · change μ (constTrueFn n) ≤ 0 * M; rw [hμ.zero_true]; omega
  | var i =>
      change μ (litFn i true) ≤ 1 * M
      simpa [Nat.one_mul] using hμ.posLit_le i
  | and l r ihl ihr =>
      change μ (andFn l.eval r.eval) ≤ (monoLeafSize l + monoLeafSize r) * M
      rw [Nat.add_mul]
      exact (hμ.and_le l.eval r.eval).trans (Nat.add_le_add ihl ihr)
  | or l r ihl ihr =>
      change μ (orFn l.eval r.eval) ≤ (monoLeafSize l + monoLeafSize r) * M
      rw [Nat.add_mul]
      exact (hμ.or_le l.eval r.eval).trans (Nat.add_le_add ihl ihr)

/-- Maximum rank of `A` restricted to any of the `2n` literal rectangles `R_{i, pos}`. -/
noncomputable def maxLitRank {n : Nat} {U V F : Type*} [Fintype U] [Fintype V] [Field F]
    (A : Matrix U V F) (πU : U → Assignment n) (πV : V → Assignment n) : Nat :=
  (Finset.univ.image fun p : Fin n × Bool =>
    (funcMat A πU πV (litFn p.1 p.2)).rank).max.getD 0

/-- Maximum rank of `A` restricted to any of the `n` positive literal rectangles `R_{i, true}`. -/
noncomputable def maxPosLitRank {n : Nat} {U V F : Type*} [Fintype U] [Fintype V] [Field F]
    (A : Matrix U V F) (πU : U → Assignment n) (πV : V → Assignment n) : Nat :=
  (Finset.univ.image fun i : Fin n =>
    (funcMat A πU πV (litFn i true)).rank).max.getD 0

/-- Every literal submatrix rank is bounded by `maxLitRank`. -/
theorem rank_funcMat_lit_le_maxLitRank {n : Nat} {U V F : Type*} [Fintype U] [Fintype V] [Field F]
    (A : Matrix U V F) (πU : U → Assignment n) (πV : V → Assignment n)
    (i : Fin n) (pos : Bool) :
    (funcMat A πU πV (litFn i pos)).rank ≤ maxLitRank A πU πV := by
  unfold maxLitRank
  set s := Finset.univ.image fun p : Fin n × Bool => (funcMat A πU πV (litFn p.1 p.2)).rank
  have hmem : (funcMat A πU πV (litFn i pos)).rank ∈ s :=
    Finset.mem_image.mpr ⟨(i, pos), Finset.mem_univ _, rfl⟩
  obtain ⟨m, hm⟩ := Finset.max_of_mem hmem
  rw [hm]
  exact Finset.le_max_of_eq hmem hm

/-- Every positive literal submatrix rank is bounded by `maxPosLitRank`. -/
theorem rank_funcMat_posLit_le_maxPosLitRank {n : Nat} {U V F : Type*}
    [Fintype U] [Fintype V] [Field F]
    (A : Matrix U V F) (πU : U → Assignment n) (πV : V → Assignment n) (i : Fin n) :
    (funcMat A πU πV (litFn i true)).rank ≤ maxPosLitRank A πU πV := by
  unfold maxPosLitRank
  set s := Finset.univ.image fun j : Fin n => (funcMat A πU πV (litFn j true)).rank
  have hmem : (funcMat A πU πV (litFn i true)).rank ∈ s :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  obtain ⟨m, hm⟩ := Finset.max_of_mem hmem
  rw [hm]
  exact Finset.le_max_of_eq hmem hm

/-- `maxPosLitRank` is bounded by any uniform bound `M` on positive literal submatrix ranks. -/
theorem maxPosLitRank_le_of_forall {n : Nat} {U V F : Type*} [Fintype U] [Fintype V] [Field F]
    (A : Matrix U V F) (πU : U → Assignment n) (πV : V → Assignment n) {M : Nat}
    (h : ∀ i : Fin n, (funcMat A πU πV (litFn i true)).rank ≤ M) :
    maxPosLitRank A πU πV ≤ M := by
  unfold maxPosLitRank
  set s := Finset.univ.image fun j : Fin n => (funcMat A πU πV (litFn j true)).rank
  cases hmax : s.max with
  | bot => exact Nat.zero_le M
  | coe m =>
      have hm_mem : m ∈ s := Finset.mem_of_max hmax
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm_mem
      exact h i

/-- `maxLitRank` is bounded by any uniform bound `M` on all literal submatrix ranks. -/
theorem maxLitRank_le_of_forall {n : Nat} {U V F : Type*} [Fintype U] [Fintype V] [Field F]
    (A : Matrix U V F) (πU : U → Assignment n) (πV : V → Assignment n) {M : Nat}
    (h : ∀ (i : Fin n) (pos : Bool), (funcMat A πU πV (litFn i pos)).rank ≤ M) :
    maxLitRank A πU πV ≤ M := by
  unfold maxLitRank
  set s := Finset.univ.image fun p : Fin n × Bool => (funcMat A πU πV (litFn p.1 p.2)).rank
  cases hmax : s.max with
  | bot => exact Nat.zero_le M
  | coe m =>
      have hm_mem : m ∈ s := Finset.mem_of_max hmax
      obtain ⟨⟨i, pos⟩, _, rfl⟩ := Finset.mem_image.mp hm_mem
      exact h i pos

/-- Razborov's matrix-rank measure `g ↦ (funcMat A πU πV g).rank` is a valid general
`IsFormalMeasure` with literal bound `maxLitRank A πU πV` over every field `F`. -/
theorem razborov_matrix_rank_isFormalMeasure {n : Nat} {U V F : Type*}
    [Fintype U] [Fintype V] [Field F]
    (A : Matrix U V F) (πU : U → Assignment n) (πV : V → Assignment n) :
    IsFormalMeasure (fun g => (funcMat A πU πV g).rank) (maxLitRank A πU πV) where
  zero_false := by simp [funcMat_constFalse, Matrix.rank_zero]
  zero_true := by simp [funcMat_constTrue, Matrix.rank_zero]
  lit_le := rank_funcMat_lit_le_maxLitRank A πU πV
  or_le g₁ g₂ := by
    have := razborov_matrix_rank_submodular A πU πV g₁ g₂; omega
  and_le g₁ g₂ := by
    have := razborov_matrix_rank_submodular A πU πV g₁ g₂; omega

/-- Razborov's matrix-rank measure `g ↦ (funcMat A πU πV g).rank` is a valid monotone
`IsMonoFormalMeasure` with positive-literal bound `maxPosLitRank A πU πV` over every field `F`. -/
theorem razborov_matrix_rank_isMonoFormalMeasure {n : Nat} {U V F : Type*}
    [Fintype U] [Fintype V] [Field F]
    (A : Matrix U V F) (πU : U → Assignment n) (πV : V → Assignment n) :
    IsMonoFormalMeasure (fun g => (funcMat A πU πV g).rank) (maxPosLitRank A πU πV) where
  zero_false := by simp [funcMat_constFalse, Matrix.rank_zero]
  zero_true := by simp [funcMat_constTrue, Matrix.rank_zero]
  posLit_le := rank_funcMat_posLit_le_maxPosLitRank A πU πV
  or_le g₁ g₂ := by
    have := razborov_matrix_rank_submodular A πU πV g₁ g₂; omega
  and_le g₁ g₂ := by
    have := razborov_matrix_rank_submodular A πU πV g₁ g₂; omega

/-- **Razborov's Matrix-Rank Formula Lower Bound (`razborov_matrix_rank_lb`):**
Over every field `F`, for any Boolean function `f`, any `U ⊆ f⁻¹(1)` and `V ⊆ f⁻¹(0)`, any
matrix `A : Matrix U V F`, and any `DeMorganFormula n` computing `f`:
`A.rank ≤ φ.leafSize * maxLitRank A πU πV`. -/
theorem razborov_matrix_rank_lb {n : Nat} {U V F : Type*}
    [Fintype U] [Fintype V] [Field F]
    (A : Matrix U V F) (πU : U → Assignment n) (πV : V → Assignment n)
    {f : Assignment n → Bool} (φ : DeMorganFormula n) (hφ : ComputesDeMorgan φ f)
    (hU : ∀ u, f (πU u) = true) (hV : ∀ v, f (πV v) = false) :
    A.rank ≤ φ.leafSize * maxLitRank A πU πV := by
  have h := formalMeasure_le_leafSize (razborov_matrix_rank_isFormalMeasure A πU πV) φ hφ
  rwa [funcMat_eq_self A πU πV hU hV] at h

/-- **Razborov's Monotone Matrix-Rank Formula Lower Bound (`razborov_monotone_matrix_rank_lb`):**
Over every field `F`, for any Boolean function `f`, any `U ⊆ f⁻¹(1)` and `V ⊆ f⁻¹(0)`, any
matrix `A : Matrix U V F`, and any `MonoFormula n` computing `f`:
`A.rank ≤ monoLeafSize φ * maxPosLitRank A πU πV`. -/
theorem razborov_monotone_matrix_rank_lb {n : Nat} {U V F : Type*}
    [Fintype U] [Fintype V] [Field F]
    (A : Matrix U V F) (πU : U → Assignment n) (πV : V → Assignment n)
    {f : Assignment n → Bool} (φ : MonoFormula n) (hφ : ComputesMonoFormula φ f)
    (hU : ∀ u, f (πU u) = true) (hV : ∀ v, f (πV v) = false) :
    A.rank ≤ monoLeafSize φ * maxPosLitRank A πU πV := by
  have h := monoFormalMeasure_le_leafSize (razborov_matrix_rank_isMonoFormalMeasure A πU πV) φ hφ
  rwa [funcMat_eq_self A πU πV hU hV] at h

/-- Direct partition-based proof of Razborov's matrix-rank lower bound via
`formula_kw_partition` and subrectangle monotonicity `rank_restrictRect_mono`. -/
theorem razborov_matrix_rank_lb_via_partition {n : Nat} {U V F : Type*}
    [Fintype U] [Fintype V] [Field F]
    (A : Matrix U V F) (πU : U → Assignment n) (πV : V → Assignment n)
    {f : Assignment n → Bool} (φ : DeMorganFormula n) (hφ : ComputesDeMorgan φ f)
    (hU : ∀ u, f (πU u) = true) (hV : ∀ v, f (πV v) = false) :
    A.rank ≤ φ.leafSize * maxLitRank A πU πV := by
  obtain ⟨P, hlen, hsub⟩ := formula_kw_partition πU πV φ hφ hU hV
  have hsum := list_sum_restrictRect_of_partition A P
  rw [restrictRect_full] at hsum
  have hrank : A.rank ≤ ((P.pieces.map (restrictRect A)).map Matrix.rank).sum := by
    calc A.rank = (P.pieces.map (restrictRect A)).sum.rank := by rw [hsum]
      _ ≤ ((P.pieces.map (restrictRect A)).map Matrix.rank).sum :=
        matrix_rank_list_sum_le (P.pieces.map (restrictRect A))
  have hterm : ∀ Q ∈ P.pieces, (restrictRect A Q).rank ≤ maxLitRank A πU πV := by
    intro Q hQ
    obtain ⟨i, pos, hQsub⟩ := hsub Q hQ
    exact (rank_restrictRect_mono A hQsub).trans
      (by simpa [funcMat_lit_eq_restrictRect] using rank_funcMat_lit_le_maxLitRank A πU πV i pos)
  have hbound : ∀ (qs : List (KWRect U V)),
      (∀ Q ∈ qs, (restrictRect A Q).rank ≤ maxLitRank A πU πV) →
      ((qs.map (restrictRect A)).map Matrix.rank).sum ≤ qs.length * maxLitRank A πU πV := by
    intro qs hqs
    induction qs with
    | nil => simp
    | cons Q qs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        have h1 := hqs Q List.mem_cons_self
        have h2 := ih fun Q' hQ' => hqs Q' (List.mem_cons_of_mem Q hQ')
        omega
  exact hrank.trans ((hbound P.pieces hterm).trans (Nat.mul_le_mul_right _ hlen))

/-- A **monotone span-program rank-1 cover** of size `s` over `F` for `(U, V, πU, πV)`:
a family of `s` rank-1 outer products `α_j ⊗ β_j`, each supported on a positive literal
rectangle `posLitRect πU πV (var j)`, whose entrywise sum is the all-ones matrix `J_{U × V}`.
By Karchmer–Wigderson (1993) and Gál (2001), every monotone span program of size `s` over `F`
induces such a cover of size `s`. -/
structure MonoSpanCover (F : Type*) [Semiring F] {n : Nat} {U V : Type*}
    (πU : U → Assignment n) (πV : V → Assignment n) where
  -- Number of rank-1 pieces (span program size).
  size : Nat
  -- Positive variable label of each piece.
  var : Fin size → Fin n
  -- Row weights of each rank-1 piece.
  rowWt : Fin size → U → F
  -- Column weights of each rank-1 piece.
  colWt : Fin size → V → F
  -- Row weights vanish outside `{u | πU u (var j) = true}`.
  row_supp : ∀ j u, πU u (var j) = false → rowWt j u = 0
  -- Column weights vanish outside `{v | πV v (var j) = false}`.
  col_supp : ∀ j v, πV v (var j) = true → colWt j v = 0
  -- Sum of rank-1 pieces equals `1` on every `(u, v) ∈ U × V`.
  sum_eq_one : ∀ u v, (∑ j : Fin size, rowWt j u * colWt j v) = 1

/-- **Razborov's Matrix-Rank Monotone Span-Program Lower Bound
(`razborov_monotone_span_cover_lb`):** Over every field `F`, every `MonoSpanCover F πU πV`
satisfies `A.rank ≤ C.size * maxPosLitRank A πU πV`. -/
theorem razborov_monotone_span_cover_lb {n : Nat} {U V F : Type*}
    [Fintype U] [Fintype V] [Field F]
    (A : Matrix U V F) (πU : U → Assignment n) (πV : V → Assignment n)
    (C : MonoSpanCover F πU πV) :
    A.rank ≤ C.size * maxPosLitRank A πU πV := by
  classical
  let term : Fin C.size → Matrix U V F := fun j =>
    Matrix.diagonal (C.rowWt j) * funcMat A πU πV (litFn (C.var j) true) *
      Matrix.diagonal (C.colWt j)
  have hsumA : (∑ j : Fin C.size, term j) = A := by
    ext u v
    rw [Matrix.sum_apply]
    have hterm : ∀ j : Fin C.size, term j u v = (C.rowWt j u * C.colWt j v) * A u v := by
      intro j
      simp only [term, Matrix.diagonal_mul, Matrix.mul_diagonal, funcMat, restrictMat,
        of_apply, litFn, ↓reduceIte]
      cases hu : πU u (C.var j) with
      | false =>
          rw [C.row_supp j u hu]
          simp
      | true =>
          cases hv : πV v (C.var j) with
          | true =>
              rw [C.col_supp j v hv]
              simp
          | false =>
              simp only [Bool.not_false, Bool.and_self, ↓reduceIte]
              ring
    simp_rw [hterm, ← Finset.sum_mul, C.sum_eq_one u v, one_mul]
  have hrank_sum : ∀ (s : Finset (Fin C.size)),
      (∑ j ∈ s, term j).rank ≤ s.card * maxPosLitRank A πU πV := by
    intro s
    induction s using Finset.induction with
    | empty => simp [Matrix.rank_zero]
    | insert j s hj ih =>
        rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj, Nat.succ_mul]
        have h1 : (term j).rank ≤ maxPosLitRank A πU πV := by
          have hle1 : (term j).rank ≤ (funcMat A πU πV (litFn (C.var j) true)).rank :=
            (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
          exact hle1.trans (rank_funcMat_posLit_le_maxPosLitRank A πU πV (C.var j))
        have h2 := matrix_rank_add_le (term j) (∑ k ∈ s, term k)
        omega
  have hfin := hrank_sum Finset.univ
  rw [hsumA, Finset.card_univ, Fintype.card_fin] at hfin
  exact hfin

end PNP.RazborovMatrixMeasureCore
