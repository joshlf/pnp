/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Analysis.Convex.Independent
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.BenOr83AlgebraicCompTreeCore
import PNP.BenOr83MilnorThomBettiCore
import PNP.GabrielovVorobjovSubPfaffianBettiCore
import PNP.BenOr83ElementDistinctnessLBTheorem

/-!
# Geometric Decision Tree Lower Bounds (Yao 1981 & Lubiw–Rácz 1991)

This module formalizes two foundational lower-bound proofs in computational geometry in the
bounded-order algebraic decision-tree model:

1. **Lubiw–Rácz (1991) Fixed-Order `ℤⁿ` Integer Element Distinctness Lower Bound (`Section 1`):**
   - Formalizes bounded-degree algebraic decision trees `AlgebraicDecisionTree N d`,
     integer element distinctness (`DecidesIntegerDistinctness`), dominated-segment alignment
     filtering (`Segment`, `IsRedundant`, `DecidesAllGood`), and the exact affine reduction
     `le_height_of_decidesAllGood`, matching `IntegerElementDistinctnessWanted.lean` and
     `AlignmentFilterLowerBound.lean` (`doi:10.1016/0890-5401(91)90034-Y`,
     `doi:10.1093/bioinformatics/bty597`).
   - Implements the leading-homogeneous asymptotic tree transformation `asymptoticTree` (`T_∞` via
     `MvPolynomial.homogeneousComponent`) and strict-path pruning `strictTree`, proving that any
     tree deciding integer element distinctness transforms into a bounded-degree tree whose
     acceptance set is open, excludes all non-injective diagonals, and separates at least `n!`
     path-connected components (`lubiw_racz91_strict_tree_components`).
   - Proves the `d = 1` lower bound **unconditionally** (`lubiw_racz91_unconditional_linear_lb`)
     via `milnorThomRealBound_one`, and discharges `exists_le_height_of_decidesIntegerDistinctness`
     and `le_height_of_decidesAllGood` for all `d ≥ 1` under `MilnorThomRealBound d` or
     `RealMorseBezoutInterface`.
2. **Yao (1981) Unconditional Linear Impossibility & Quadratic Hull Lower Bound (`Section 2`):**
   - Proves `(n - 1)!` path-connected components for `ConvexIndependent` planar point configurations
     in `ℝ^{2n}` using parabola witnesses (`yao81_hasAtLeastComponents_convexHull`,
     `doi:10.1145/322276.322289`).
   - Proves **unconditional** impossibility of deciding planar convex-hull independence in any
     linear (`d = 1`) algebraic decision tree for `n ≥ 3` (`yao81_linear_tree_impossibility`),
     via convex leaf cells and explicit quadratic-curvature witnesses.
   - Proves the `Ω(n log n)` quadratic (`d = 2`) algebraic decision-tree lower bound under
     `MilnorThomRealBound 2` or `RealMorseBezoutInterface`
     (`yao81_quadratic_hull_lb_of_milnorThom`, `yao81_quadratic_hull_lb_of_interface`).
-/

namespace PNP.Yao81LubiwRacz91GeomDecisionTreeLBCore

open PNP.BenOr83AlgebraicCompTreeCore
open PNP.BenOr83MilnorThomBettiCore
open PNP.GabrielovVorobjovSubPfaffianBettiCore
open PNP.BenOr83ElementDistinctnessLBTheorem

/-! ## Section 1: Bounded-Order Algebraic Decision Trees & Lubiw–Rácz (1991) -/

/-- Bounded-order algebraic decision tree on `N` real coordinates with polynomial tests of total
degree at most `d`. Each internal node branches on negative, zero, or positive evaluation. -/
inductive AlgebraicDecisionTree (N d : ℕ) [NeZero N] [NeZero d] where
  | leaf (answer : Bool)
  | branch (test : MvPolynomial (Fin N) ℝ) (hdegree : test.totalDegree ≤ d)
      (negative zero positive : AlgebraicDecisionTree N d)

namespace AlgebraicDecisionTree

variable {N d : ℕ} [NeZero N] [NeZero d]

/-- Execute an algebraic decision tree on a real input vector, returning its verdict and the
number of polynomial tests evaluated. -/
noncomputable def run : AlgebraicDecisionTree N d → (Fin N → ℝ) → Bool × ℕ
  | .leaf a, _ => (a, 0)
  | .branch f _ neg zero pos, x =>
    let v := MvPolynomial.eval x f
    let r := if v < 0 then run neg x else if v = 0 then run zero x else run pos x
    (r.1, r.2 + 1)

/-- Worst-case query depth (height) of an algebraic decision tree. -/
def height : AlgebraicDecisionTree N d → ℕ
  | .leaf _ => 0
  | .branch _ _ neg zero pos => max (height neg) (max (height zero) (height pos)) + 1

/-- Real acceptance set `{x | (t.run x).1 = true}` of an algebraic decision tree. -/
def acceptSet (t : AlgebraicDecisionTree N d) : Set (Fin N → ℝ) :=
  {x | (t.run x).1 = true}

/-- Unfolding lemma for `run` on a leaf. -/
@[simp] theorem run_leaf (a : Bool) (x : Fin N → ℝ) :
    (leaf (d := d) a).run x = (a, 0) := by
  simp only [run]

/-- Unfolding lemma for `run` on an internal test node. -/
theorem run_branch (f : MvPolynomial (Fin N) ℝ) (hf : f.totalDegree ≤ d)
    (neg zero pos : AlgebraicDecisionTree N d) (x : Fin N → ℝ) :
    (branch f hf neg zero pos).run x =
      let v := MvPolynomial.eval x f
      let r := if v < 0 then neg.run x else if v = 0 then zero.run x else pos.run x
      (r.1, r.2 + 1) := by
  simp only [run]

/-- Height of a leaf node is `0`. -/
@[simp] theorem height_leaf (a : Bool) : (leaf (N := N) (d := d) a).height = 0 := by
  simp only [height]

/-- Height of a branching node is one plus the maximum child height. -/
theorem height_branch (f : MvPolynomial (Fin N) ℝ) (hf : f.totalDegree ≤ d)
    (neg zero pos : AlgebraicDecisionTree N d) :
    (branch f hf neg zero pos).height = max neg.height (max zero.height pos.height) + 1 := by
  simp only [height]

/-- Convert an `AlgebraicDecisionTree N d` into a `BenOr83AlgebraicCompTreeCore.ADT ℝ N`. -/
noncomputable def toBenOrADT : AlgebraicDecisionTree N d → ADT ℝ N
  | .leaf a => .leaf a
  | .branch f _ neg zero pos => .branch f (toBenOrADT neg) (toBenOrADT zero) (toBenOrADT pos)

/-- Verdict invariance under `toBenOrADT`. -/
theorem toBenOrADT_eval (t : AlgebraicDecisionTree N d) (x : Fin N → ℝ) :
    t.toBenOrADT.eval x = (t.run x).1 := by
  induction t with
  | leaf a => simp [toBenOrADT, ADT.eval, run]
  | branch f hf neg zero pos ihn ihz ihp =>
    simp only [toBenOrADT, ADT.eval, run]
    split_ifs <;> assumption

/-- Acceptance-set invariance under `toBenOrADT`. -/
theorem toBenOrADT_acceptSet (t : AlgebraicDecisionTree N d) :
    t.toBenOrADT.acceptSet = t.acceptSet := by
  ext x
  simp only [ADT.acceptSet, acceptSet, Set.mem_ofPred_eq, toBenOrADT_eval]

/-- Depth of `toBenOrADT t` equals `t.height`. -/
theorem toBenOrADT_depth (t : AlgebraicDecisionTree N d) :
    t.toBenOrADT.depth = t.height := by
  induction t with
  | leaf _ => rfl
  | branch f hf neg zero pos ihn ihz ihp =>
    simp only [toBenOrADT, ADT.depth, height, ihn, ihz, ihp]
    omega

/-- Every test polynomial in `toBenOrADT t` has total degree at most `d`. -/
theorem toBenOrADT_maxDegree_le (t : AlgebraicDecisionTree N d) :
    t.toBenOrADT.maxDegree ≤ d := by
  induction t with
  | leaf _ => exact Nat.zero_le d
  | branch f hf neg zero pos ihn ihz ihp =>
    simp only [toBenOrADT, ADT.maxDegree]
    exact max_le hf (max_le ihn (max_le ihz ihp))

end AlgebraicDecisionTree

/-- Closed integer interval `[b, e]` with an integer quality score `w`. -/
structure Segment (α : Type*) [LE α] where
  -- Left endpoint of the interval.
  b : α
  -- Right endpoint of the interval.
  e : α
  -- Alignment quality score.
  w : ℤ
  -- Nonemptiness invariant `b ≤ e`.
  hle : b ≤ e

/-- Membership in a closed integer interval `[s.b, s.e]`. -/
def Segment.Covers (s : Segment ℤ) (x : ℤ) : Prop :=
  s.b ≤ x ∧ x ≤ s.e

/-- Segment `i` is redundant if every point in `S i` is covered by some strictly higher-score
segment `S j`. -/
def IsRedundant {n : ℕ} (S : Fin n → Segment ℤ) (i : Fin n) : Prop :=
  ∀ x, (S i).Covers x → ∃ j, (S j).Covers x ∧ (S i).w < (S j).w

/-- Real encoding vector of `n` integer segments `[b i, e i]` with scores `w i`. -/
noncomputable def segmentInput {n : ℕ} (b e w : Fin n → ℤ) : Fin (3 * n) → ℝ := fun k =>
  ((![b, e, w] (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 : ℤ) : ℝ)

/-- Construct the segment family indexed by `Fin n` from valid endpoints and scores. -/
def segmentsOf {n : ℕ} (b e w : Fin n → ℤ) (h : ∀ i, b i ≤ e i) : Fin n → Segment ℤ :=
  fun i => ⟨b i, e i, w i, h i⟩

/-- Predicate stating that a decision tree on `3 * n` real coordinates decides whether no
integer segment is redundant. -/
def DecidesAllGood {n d : ℕ} [NeZero n] [NeZero d]
    (T : AlgebraicDecisionTree (3 * n) d) : Prop :=
  ∀ (b e w : Fin n → ℤ) (h : ∀ i, b i ≤ e i),
    (T.run (segmentInput b e w)).1 = true ↔ ∀ i, ¬ IsRedundant (segmentsOf b e w h) i

/-- Predicate stating that a decision tree on `n` real coordinates decides pairwise distinctness
on all integer inputs `Fin n → ℤ`. -/
def DecidesIntegerDistinctness {n d : ℕ} [NeZero n] [NeZero d]
    (T : AlgebraicDecisionTree n d) : Prop :=
  ∀ x : Fin n → ℤ, (T.run fun i => (x i : ℝ)).1 = true ↔ Function.Injective x

private theorem totalDegree_bind₁_le {N M : ℕ} (σ : Fin N → MvPolynomial (Fin M) ℝ)
    (hσ : ∀ k, (σ k).totalDegree ≤ 1) (f : MvPolynomial (Fin N) ℝ) :
    (MvPolynomial.bind₁ σ f).totalDegree ≤ f.totalDegree := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [MvPolynomial.bind₁_monomial]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => MvPolynomial.totalDegree_pow _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hσ i)).trans ?_
  simp only [mul_one]
  exact MvPolynomial.le_totalDegree hm

private theorem eval_bind₁ {N M : ℕ} (x : Fin M → ℝ) (σ : Fin N → MvPolynomial (Fin M) ℝ)
    (f : MvPolynomial (Fin N) ℝ) :
    MvPolynomial.eval x (MvPolynomial.bind₁ σ f) =
      MvPolynomial.eval (fun k => MvPolynomial.eval x (σ k)) f :=
  MvPolynomial.eval₂Hom_bind₁ (RingHom.id ℝ) x σ f

private noncomputable def substTree {N M d : ℕ} [NeZero N] [NeZero M] [NeZero d]
    (σ : Fin N → MvPolynomial (Fin M) ℝ) (hσ : ∀ k, (σ k).totalDegree ≤ 1) :
    AlgebraicDecisionTree N d → AlgebraicDecisionTree M d
  | .leaf a => .leaf a
  | .branch f hf neg zero pos =>
    .branch (MvPolynomial.bind₁ σ f) ((totalDegree_bind₁_le σ hσ f).trans hf)
      (substTree σ hσ neg) (substTree σ hσ zero) (substTree σ hσ pos)

private theorem run_substTree {N M d : ℕ} [NeZero N] [NeZero M] [NeZero d]
    (σ : Fin N → MvPolynomial (Fin M) ℝ) (hσ : ∀ k, (σ k).totalDegree ≤ 1)
    (T : AlgebraicDecisionTree N d) (x : Fin M → ℝ) :
    (substTree σ hσ T).run x = T.run fun k => MvPolynomial.eval x (σ k) := by
  induction T with
  | leaf a => simp [substTree]
  | branch f hf neg zero pos ihn ihz ihp =>
    simp only [substTree, AlgebraicDecisionTree.run_branch, eval_bind₁, ihn, ihz, ihp]

private theorem height_substTree {N M d : ℕ} [NeZero N] [NeZero M] [NeZero d]
    (σ : Fin N → MvPolynomial (Fin M) ℝ) (hσ : ∀ k, (σ k).totalDegree ≤ 1)
    (T : AlgebraicDecisionTree N d) : (substTree σ hσ T).height = T.height := by
  induction T with
  | leaf a => simp [substTree]
  | branch f hf neg zero pos ihn ihz ihp =>
    simp only [substTree, AlgebraicDecisionTree.height_branch, ihn, ihz, ihp]

private noncomputable def reductionMap (n : ℕ) : Fin (3 * n) → MvPolynomial (Fin n) ℝ :=
  fun k => ![MvPolynomial.X (finProdFinEquiv.symm k).2,
    MvPolynomial.X (finProdFinEquiv.symm k).2,
    MvPolynomial.C (((finProdFinEquiv.symm k).2 : ℕ) : ℝ)] (finProdFinEquiv.symm k).1

private theorem totalDegree_reductionMap (n : ℕ) (k : Fin (3 * n)) :
    (reductionMap n k).totalDegree ≤ 1 := by
  unfold reductionMap
  generalize finProdFinEquiv.symm k = q
  obtain ⟨c, i⟩ := q
  fin_cases c
  · simp [MvPolynomial.totalDegree_X]
  · simp [MvPolynomial.totalDegree_X]
  · exact (le_of_eq (MvPolynomial.totalDegree_C _)).trans zero_le_one

private theorem eval_reductionMap {n : ℕ} (x : Fin n → ℤ) (k : Fin (3 * n)) :
    MvPolynomial.eval (fun i => (x i : ℝ)) (reductionMap n k) =
      segmentInput x x (fun i => ((i : ℕ) : ℤ)) k := by
  unfold reductionMap segmentInput
  generalize finProdFinEquiv.symm k = q
  obtain ⟨c, i⟩ := q
  fin_cases c <;> simp

private theorem allGood_iff_injective {n : ℕ} (x : Fin n → ℤ) :
    (∀ i, ¬ IsRedundant (segmentsOf x x (fun i => ((i : ℕ) : ℤ)) fun _ => le_rfl) i) ↔
      Function.Injective x := by
  constructor
  · intro h i j hij
    by_contra hne
    have key : ∀ a b : Fin n, a < b → x a = x b → False := by
      intro a b hab hxab
      refine h a fun y hy => ⟨b, ?_, ?_⟩
      · simp only [segmentsOf, Segment.Covers] at hy ⊢
        omega
      · simpa [segmentsOf] using hab
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact key i j hlt hij
    · exact key j i hlt hij.symm
  · intro hx i hred
    obtain ⟨j, hj, hlt⟩ := hred (x i) ⟨le_rfl, le_rfl⟩
    have hji : j = i := hx (by simp only [segmentsOf, Segment.Covers] at hj; omega)
    subst hji
    exact lt_irrefl _ hlt

/-- Exact affine reduction from `DecidesAllGood` on `3 * n` coordinates to
`DecidesIntegerDistinctness` on `n` coordinates preserving order `d` and height. -/
theorem exists_decidesIntegerDistinctness_of_decidesAllGood {n d : ℕ} [NeZero n] [NeZero d]
    (T : AlgebraicDecisionTree (3 * n) d) (hT : DecidesAllGood T) :
    ∃ T' : AlgebraicDecisionTree n d, DecidesIntegerDistinctness T' ∧ T'.height = T.height := by
  refine ⟨substTree (reductionMap n) (totalDegree_reductionMap n) T, fun x => ?_,
    height_substTree _ _ _⟩
  rw [run_substTree]
  have hin : (fun k => MvPolynomial.eval (fun i => (x i : ℝ)) (reductionMap n k)) =
      segmentInput x x (fun i => ((i : ℕ) : ℤ)) := funext (eval_reductionMap x)
  rw [hin, hT x x _ fun _ => le_rfl]
  exact allGood_iff_injective x

/-- Transfers any `Ω(n log n)` height lower bound for integer element distinctness to the
all-good segment-filtering problem (`AlignmentFilterLowerBound.le_height_of_decidesAllGood`). -/
theorem le_height_of_decidesAllGood {d : ℕ} [NeZero d] {c : ℝ} {N₀ : ℕ}
    (h : ∀ n, N₀ ≤ n → ∀ [NeZero n] (T : AlgebraicDecisionTree n d),
      DecidesIntegerDistinctness T → c * n * Real.log n ≤ T.height)
    {n : ℕ} (hn : N₀ ≤ n) [NeZero n] (T : AlgebraicDecisionTree (3 * n) d)
    (hT : DecidesAllGood T) : c * n * Real.log n ≤ T.height := by
  obtain ⟨T', hT', hh⟩ := exists_decidesIntegerDistinctness_of_decidesAllGood T hT
  have := h n hn T' hT'
  rwa [hh] at this

/-! ### Homogeneous Leading-Component Splitting & Strict-Branch Openness -/

private theorem eval_smul_of_isHomogeneous {n k : ℕ} {φ : MvPolynomial (Fin n) ℝ}
    (hφ : φ.IsHomogeneous k) (M : ℝ) (x : Fin n → ℝ) :
    MvPolynomial.eval (fun i => M * x i) φ = M ^ k * MvPolynomial.eval x φ := by
  simp only [MvPolynomial.eval_eq']
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hdeg : (∑ i : Fin n, e i) = k := by
    have h1 := hφ (MvPolynomial.mem_support_iff.mp he)
    simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at h1
    rw [← Finsupp.sum_fintype e (fun _ c => c) (fun _ => rfl), h1]
  have hprod : (∏ i : Fin n, (M * x i) ^ e i) = M ^ k * ∏ i : Fin n, x i ^ e i := by
    simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  rw [hprod]
  ring

private theorem eval_smul_eq_sum {n d : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (hf : f.totalDegree ≤ d) (M : ℝ) (x : Fin n → ℝ) :
    MvPolynomial.eval (fun i => M * x i) f =
      ∑ k ∈ Finset.range (d + 1), M ^ k * MvPolynomial.eval x (MvPolynomial.homogeneousComponent k f) := by
  have hsub : Finset.range (f.totalDegree + 1) ⊆ Finset.range (d + 1) :=
    Finset.range_mono (Nat.succ_le_succ hf)
  have hsum : f = ∑ k ∈ Finset.range (d + 1), MvPolynomial.homogeneousComponent k f := by
    refine (MvPolynomial.sum_homogeneousComponent f).symm.trans (Finset.sum_subset hsub fun k _ hk => ?_)
    simp only [Finset.mem_range, not_lt] at hk
    exact MvPolynomial.homogeneousComponent_eq_zero k f hk
  conv_lhs => rw [hsum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact eval_smul_of_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous k f) M x

private theorem exists_sign_large_scale {c : ℕ → ℝ} {k₀ : ℕ} {s : ℝ}
    (hs : s = 1 ∨ s = -1) (hk₀ : 0 < s * c k₀) :
    ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ M : ℝ, M₀ ≤ M →
      0 < s * ∑ k ∈ Finset.range (k₀ + 1), M ^ k * c k := by
  cases k₀ with
  | zero =>
    refine ⟨1, zero_lt_one, fun M _ => ?_⟩
    simpa using hk₀
  | succ m =>
    let B : ℝ := ∑ k ∈ Finset.range (m + 1), |c k|
    have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hsc_pos : 0 < s * c (m + 1) := hk₀
    refine ⟨1 + (B + 1) / (s * c (m + 1)), by positivity, fun M hM => ?_⟩
    have hM_ge1 : 1 ≤ M := by
      have hdiv : 0 ≤ (B + 1) / (s * c (m + 1)) := by positivity
      linarith
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
    have hlow_abs : |∑ k ∈ Finset.range (m + 1), M ^ k * c k| ≤ M ^ m * B := by
      calc |∑ k ∈ Finset.range (m + 1), M ^ k * c k|
        _ ≤ ∑ k ∈ Finset.range (m + 1), |M ^ k * c k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range (m + 1), M ^ m * |c k| := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            rw [abs_mul, abs_of_pos (pow_pos hM_pos k)]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM_ge1 hk_le) (abs_nonneg _)
        _ = M ^ m * B := by rw [← Finset.mul_sum]
    have hlow : -(M ^ m * B) ≤ s * ∑ k ∈ Finset.range (m + 1), M ^ k * c k := by
      have habs : |s * ∑ k ∈ Finset.range (m + 1), M ^ k * c k| ≤ M ^ m * B := by
        rw [abs_mul]
        have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
        rw [hs_abs, one_mul]
        exact hlow_abs
      exact (abs_le.mp habs).1
    have hlin : B < M * (s * c (m + 1)) := by
      have hmul : (B + 1) ≤ (M - 1) * (s * c (m + 1)) := by
        rw [← div_le_iff₀ hsc_pos]
        linarith
      nlinarith
    rw [Finset.sum_range_succ, mul_add]
    have hpow : M ^ (m + 1) * (s * c (m + 1)) = M ^ m * (M * (s * c (m + 1))) := by
      rw [pow_succ]; ring
    have heq_s : s * (M ^ (m + 1) * c (m + 1)) = M ^ m * (M * (s * c (m + 1))) := by
      calc s * (M ^ (m + 1) * c (m + 1))
        _ = M ^ (m + 1) * (s * c (m + 1)) := by ring
        _ = M ^ m * (M * (s * c (m + 1))) := hpow
    rw [heq_s]
    have hdiff : 0 < M ^ m * (M * (s * c (m + 1)) - B) :=
      mul_pos (pow_pos hM_pos m) (sub_pos.mpr hlin)
    linarith

private theorem run_branch_fst {N d : ℕ} [NeZero N] [NeZero d]
    (f : MvPolynomial (Fin N) ℝ) (hf : f.totalDegree ≤ d)
    (neg zero pos : AlgebraicDecisionTree N d) (x : Fin N → ℝ) :
    ((AlgebraicDecisionTree.branch f hf neg zero pos).run x).1 =
      if MvPolynomial.eval x f < 0 then (neg.run x).1
      else if MvPolynomial.eval x f = 0 then (zero.run x).1
      else (pos.run x).1 := by
  simp only [AlgebraicDecisionTree.run_branch]
  split_ifs <;> rfl

/-- Homogeneous component cascade testing `k = d, d - 1, ..., 0` of `f` from highest degree
downward, returning `neg` on the first negative component, `pos` on the first positive component,
and `zero` when every component vanishes. -/
noncomputable def evalCascade {N d : ℕ} [NeZero N] [NeZero d]
    (f : MvPolynomial (Fin N) ℝ) :
    (k : ℕ) → k ≤ d → AlgebraicDecisionTree N d → AlgebraicDecisionTree N d →
      AlgebraicDecisionTree N d → AlgebraicDecisionTree N d
  | 0, hk, neg, zero, pos =>
    .branch (MvPolynomial.homogeneousComponent 0 f)
      (le_trans (MvPolynomial.homogeneousComponent_isHomogeneous 0 f).totalDegree_le hk)
      neg zero pos
  | k + 1, hk, neg, zero, pos =>
    .branch (MvPolynomial.homogeneousComponent (k + 1) f)
      (le_trans (MvPolynomial.homogeneousComponent_isHomogeneous (k + 1) f).totalDegree_le hk)
      neg (evalCascade f k (Nat.le_of_succ_le hk) neg zero pos) pos

private theorem evalCascade_height_le {N d : ℕ} [NeZero N] [NeZero d]
    (f : MvPolynomial (Fin N) ℝ) (k : ℕ) (hk : k ≤ d)
    (neg zero pos : AlgebraicDecisionTree N d) :
    (evalCascade f k hk neg zero pos).height ≤
      max neg.height (max zero.height pos.height) + (k + 1) := by
  induction k with
  | zero =>
    simp only [evalCascade, AlgebraicDecisionTree.height]
    omega
  | succ m ih =>
    simp only [evalCascade, AlgebraicDecisionTree.height]
    have ih' := ih (Nat.le_of_succ_le hk)
    omega

/-- Lubiw–Rácz (1991) asymptotic homogeneous decision tree `T_∞` replacing each polynomial test `f`
by its descending homogeneous component cascade (`MvPolynomial.homogeneousComponent`). -/
noncomputable def asymptoticTree {N d : ℕ} [NeZero N] [NeZero d] :
    AlgebraicDecisionTree N d → AlgebraicDecisionTree N d
  | .leaf a => .leaf a
  | .branch f _ neg zero pos =>
    evalCascade f d le_rfl (asymptoticTree neg) (asymptoticTree zero) (asymptoticTree pos)

/-- Height inflation bound for `asymptoticTree`: `(asymptoticTree T).height ≤ (d + 1) * T.height`. -/
theorem asymptoticTree_height_le {N d : ℕ} [NeZero N] [NeZero d]
    (T : AlgebraicDecisionTree N d) :
    (asymptoticTree T).height ≤ (d + 1) * T.height := by
  induction T with
  | leaf a => simp [asymptoticTree]
  | branch f hf neg zero pos ihn ihz ihp =>
    simp only [asymptoticTree, AlgebraicDecisionTree.height_branch]
    have hc := evalCascade_height_le f d le_rfl
      (asymptoticTree neg) (asymptoticTree zero) (asymptoticTree pos)
    have hmax : max (asymptoticTree neg).height
        (max (asymptoticTree zero).height (asymptoticTree pos).height) ≤
        (d + 1) * max neg.height (max zero.height pos.height) := by
      refine max_le (ihn.trans (Nat.mul_le_mul_left _ (le_max_left _ _))) ?_
      refine max_le (ihz.trans (Nat.mul_le_mul_left _ ((le_max_left _ _).trans (le_max_right _ _))))
        (ihp.trans (Nat.mul_le_mul_left _ ((le_max_right _ _).trans (le_max_right _ _))))
    rw [Nat.mul_add, Nat.mul_one]
    omega

private theorem evalCascade_run_eq_large {N d : ℕ} [NeZero N] [NeZero d]
    (f : MvPolynomial (Fin N) ℝ) (k : ℕ) (hk : k ≤ d)
    (neg zero pos : AlgebraicDecisionTree N d) (x : Fin N → ℝ)
    (hhigher : ∀ j, k < j → j ≤ d →
      MvPolynomial.eval x (MvPolynomial.homogeneousComponent j f) = 0)
    (M₀_n M₀_z M₀_p : ℝ) (hn_pos : 0 < M₀_n) (hz_pos : 0 < M₀_z) (hp_pos : 0 < M₀_p)
    (hfdeg : f.totalDegree ≤ d)
    (hneg : ∀ M : ℝ, M₀_n ≤ M →
      ((asymptoticTree neg).run x).1 = (neg.run fun i => M * x i).1)
    (hzero : ∀ M : ℝ, M₀_z ≤ M →
      ((asymptoticTree zero).run x).1 = (zero.run fun i => M * x i).1)
    (hpos : ∀ M : ℝ, M₀_p ≤ M →
      ((asymptoticTree pos).run x).1 = (pos.run fun i => M * x i).1) :
    ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ M : ℝ, M₀ ≤ M →
      ((evalCascade f k hk (asymptoticTree neg) (asymptoticTree zero) (asymptoticTree pos)).run x).1 =
        (if MvPolynomial.eval (fun i => M * x i) f < 0 then (neg.run fun i => M * x i).1
         else if MvPolynomial.eval (fun i => M * x i) f = 0 then (zero.run fun i => M * x i).1
         else (pos.run fun i => M * x i).1) := by
  induction k with
  | zero =>
    let c₀ := MvPolynomial.eval x (MvPolynomial.homogeneousComponent 0 f)
    have heval_const : ∀ M : ℝ, MvPolynomial.eval (fun i => M * x i) f = c₀ := by
      intro M
      rw [eval_smul_eq_sum f hfdeg M x, Finset.sum_range_succ']
      have htail : ∑ j ∈ Finset.range d,
          M ^ (j + 1) * MvPolynomial.eval x (MvPolynomial.homogeneousComponent (j + 1) f) = 0 :=
        Finset.sum_eq_zero fun j hj => by
          rw [hhigher (j + 1) (Nat.zero_lt_succ j) (Nat.succ_le_of_lt (Finset.mem_range.mp hj)),
            mul_zero]
      rw [htail, zero_add, pow_zero, one_mul]
    simp only [evalCascade, run_branch_fst]
    rcases lt_trichotomy c₀ 0 with hc | hc | hc
    · refine ⟨M₀_n, hn_pos, fun M hM => ?_⟩
      have hc' : MvPolynomial.eval x (MvPolynomial.homogeneousComponent 0 f) < 0 := hc
      rw [heval_const M]
      simp only [hc', hc, ↓reduceIte]
      exact hneg M hM
    · refine ⟨M₀_z, hz_pos, fun M hM => ?_⟩
      have hc' : MvPolynomial.eval x (MvPolynomial.homogeneousComponent 0 f) = 0 := hc
      rw [heval_const M]
      simp only [hc', hc, lt_irrefl, ↓reduceIte]
      exact hzero M hM
    · refine ⟨M₀_p, hp_pos, fun M hM => ?_⟩
      have hnl : ¬ MvPolynomial.eval x (MvPolynomial.homogeneousComponent 0 f) < 0 := by linarith
      have hne : MvPolynomial.eval x (MvPolynomial.homogeneousComponent 0 f) ≠ 0 := by linarith
      have hc_nl : ¬ c₀ < 0 := by linarith
      have hc_ne : c₀ ≠ 0 := by linarith
      rw [heval_const M]
      simp only [hnl, hne, hc_nl, hc_ne, ↓reduceIte]
      exact hpos M hM
  | succ m ih =>
    let cm := MvPolynomial.eval x (MvPolynomial.homogeneousComponent (m + 1) f)
    have hsplit : ∀ M : ℝ, MvPolynomial.eval (fun i => M * x i) f =
        ∑ j ∈ Finset.range (m + 2),
          M ^ j * MvPolynomial.eval x (MvPolynomial.homogeneousComponent j f) := by
      intro M
      rw [eval_smul_eq_sum f hfdeg M x]
      have htrunc := Finset.sum_range_add
        (fun j => M ^ j * MvPolynomial.eval x (MvPolynomial.homogeneousComponent j f))
        (m + 2) (d + 1 - (m + 2))
      have hplus : m + 2 + (d + 1 - (m + 2)) = d + 1 := by omega
      rw [hplus] at htrunc
      rw [htrunc]
      have htail : ∑ j ∈ Finset.range (d + 1 - (m + 2)),
          M ^ (m + 2 + j) *
            MvPolynomial.eval x (MvPolynomial.homogeneousComponent (m + 2 + j) f) = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have hjlt := Finset.mem_range.mp hj
          rw [hhigher (m + 2 + j) (by omega) (by omega), mul_zero]
      rw [htail, add_zero]
    rcases lt_trichotomy cm 0 with hcm | hcm | hcm
    · obtain ⟨M_s, hMs_pos, hMs⟩ := exists_sign_large_scale (s := -1)
        (c := fun j => MvPolynomial.eval x (MvPolynomial.homogeneousComponent j f))
        (Or.inr rfl) (by dsimp only [cm] at hcm; linarith)
      refine ⟨max M₀_n M_s, lt_of_lt_of_le hn_pos (le_max_left _ _), fun M hM => ?_⟩
      have hneg_M : MvPolynomial.eval (fun i => M * x i) f < 0 := by
        rw [hsplit M]
        have := hMs M ((le_max_right M₀_n M_s).trans hM)
        linarith
      have hcm' : MvPolynomial.eval x (MvPolynomial.homogeneousComponent (m + 1) f) < 0 := hcm
      simp only [evalCascade, run_branch_fst, hcm', hneg_M, ↓reduceIte]
      exact hneg M ((le_max_left M₀_n M_s).trans hM)
    · have hhi' : ∀ j, m < j → j ≤ d →
          MvPolynomial.eval x (MvPolynomial.homogeneousComponent j f) = 0 := by
        intro j hjm hjd
        by_cases hjeq : j = m + 1
        · subst hjeq; exact hcm
        · exact hhigher j (by omega) hjd
      obtain ⟨M₀, hM₀_pos, hM₀⟩ := ih (Nat.le_of_succ_le hk) hhi'
      refine ⟨M₀, hM₀_pos, fun M hM => ?_⟩
      have hcm' : MvPolynomial.eval x (MvPolynomial.homogeneousComponent (m + 1) f) = 0 := hcm
      simp only [evalCascade, run_branch_fst, hcm', lt_irrefl, ↓reduceIte]
      exact hM₀ M hM
    · obtain ⟨M_s, hMs_pos, hMs⟩ := exists_sign_large_scale (s := 1)
        (c := fun j => MvPolynomial.eval x (MvPolynomial.homogeneousComponent j f))
        (Or.inl rfl) (by dsimp only [cm] at hcm; linarith)
      refine ⟨max M₀_p M_s, lt_of_lt_of_le hp_pos (le_max_left _ _), fun M hM => ?_⟩
      have hpos_M : 0 < MvPolynomial.eval (fun i => M * x i) f := by
        rw [hsplit M]
        have := hMs M ((le_max_right M₀_p M_s).trans hM)
        linarith
      have hcm_nl : ¬ MvPolynomial.eval x (MvPolynomial.homogeneousComponent (m + 1) f) < 0 := by
        linarith
      have hcm_ne : MvPolynomial.eval x (MvPolynomial.homogeneousComponent (m + 1) f) ≠ 0 := by
        linarith
      have hM_nl : ¬ MvPolynomial.eval (fun i => M * x i) f < 0 := by linarith
      have hM_ne : MvPolynomial.eval (fun i => M * x i) f ≠ 0 := by linarith
      simp only [evalCascade, run_branch_fst, hcm_nl, hcm_ne, hM_nl, hM_ne, ↓reduceIte]
      exact hpos M ((le_max_left M₀_p M_s).trans hM)

/-- Every point `x : Fin N → ℝ` has a scaling threshold `M₀ > 0` such that `(asymptoticTree T).run x`
matches `(T.run (M • x)).1` for all `M ≥ M₀`. -/
theorem asymptoticTree_run_eq_large {N d : ℕ} [NeZero N] [NeZero d]
    (T : AlgebraicDecisionTree N d) (x : Fin N → ℝ) :
    ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ M : ℝ, M₀ ≤ M →
      ((asymptoticTree T).run x).1 = (T.run fun i => M * x i).1 := by
  induction T with
  | leaf a =>
    exact ⟨1, zero_lt_one, fun _ _ => rfl⟩
  | branch f hf neg zero pos ihn ihz ihp =>
    obtain ⟨M₀_n, hn_pos, hn⟩ := ihn
    obtain ⟨M₀_z, hz_pos, hz⟩ := ihz
    obtain ⟨M₀_p, hp_pos, hp⟩ := ihp
    have heq := evalCascade_run_eq_large f d le_rfl neg zero pos x
      (fun j hj hd => by omega) M₀_n M₀_z M₀_p hn_pos hz_pos hp_pos hf hn hz hp
    obtain ⟨M₀, hM₀_pos, hM₀⟩ := heq
    refine ⟨M₀, hM₀_pos, fun M hM => ?_⟩
    simp only [asymptoticTree, run_branch_fst]
    exact hM₀ M hM

/-- Rational lifting lemma (Lubiw–Rácz 1991): if `T` decides integer element distinctness on
`ℤⁿ`, then `asymptoticTree T` decides pairwise distinctness on **all** rational vectors `ℚⁿ`. -/
theorem asymptoticTree_decidesRatDistinctness {n d : ℕ} [NeZero n] [NeZero d]
    (T : AlgebraicDecisionTree n d) (hT : DecidesIntegerDistinctness T) :
    ∀ q : Fin n → ℚ, ((asymptoticTree T).run fun i => (q i : ℝ)).1 = true ↔
      Function.Injective q := by
  intro q
  obtain ⟨M₀, _, hM₀⟩ := asymptoticTree_run_eq_large T (fun i => (q i : ℝ))
  let L : ℕ := ∏ i : Fin n, (q i).den
  have hL_pos : 0 < L := Finset.prod_pos fun i _ => (q i).pos
  obtain ⟨m, hm_ge⟩ := exists_nat_gt M₀
  let m' : ℕ := max 1 m
  have hm'_pos : 0 < m' := lt_of_lt_of_le zero_lt_one (le_max_left 1 m)
  let scale : ℕ := m' * L
  have hscale_pos : 0 < scale := Nat.mul_pos hm'_pos hL_pos
  have hscale_ge : M₀ ≤ (scale : ℝ) := by
    have hm_le : (m : ℝ) ≤ (scale : ℝ) := by
      exact_mod_cast le_trans (le_max_right 1 m)
        (Nat.le_mul_of_pos_right m' hL_pos)
    linarith
  have hrat_eq_int : ∀ i : Fin n, ∃ zi : ℤ, ((scale : ℝ) * (q i : ℝ)) = (zi : ℝ) := by
    intro i
    have hdvd : (q i).den ∣ L := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    obtain ⟨k, hk⟩ := hdvd
    refine ⟨(m' : ℤ) * (k : ℤ) * (q i).num, ?_⟩
    have hq_rat : (scale : ℚ) * q i = ((m' : ℤ) * (k : ℤ) * (q i).num : ℤ) := by
      have hmul_den : q i * ((q i).den : ℚ) = ((q i).num : ℚ) := Rat.mul_den_eq_num (q i)
      calc (scale : ℚ) * q i
        _ = ((m' : ℚ) * (k : ℚ)) * (q i * ((q i).den : ℚ)) := by
            dsimp only [scale]; rw [hk]; push_cast; ring
        _ = ((m' : ℚ) * (k : ℚ)) * ((q i).num : ℚ) := by rw [hmul_den]
        _ = ((m' : ℤ) * (k : ℤ) * (q i).num : ℤ) := by push_cast; ring
    exact_mod_cast hq_rat
  choose z hz using hrat_eq_int
  have hrun_eq : ((asymptoticTree T).run fun i => (q i : ℝ)).1 =
      (T.run fun i => (z i : ℝ)).1 := by
    rw [hM₀ (scale : ℝ) hscale_ge, congrArg (fun f => (T.run f).1) (funext hz)]
  rw [hrun_eq, hT z]
  constructor
  · intro hinj i j hij
    apply hinj
    have hreal : (z i : ℝ) = (z j : ℝ) := by
      rw [← hz i, ← hz j, hij]
    exact_mod_cast hreal
  · intro hinj i j hij
    apply hinj
    have hreal : (scale : ℝ) * (q i : ℝ) = (scale : ℝ) * (q j : ℝ) := by
      rw [hz i, hz j, hij]
    have hscale_ne : (scale : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hscale_pos.ne'
    exact_mod_cast mul_left_cancel₀ hscale_ne hreal

/-- Prune zero-equality branches of nonzero polynomials and eliminate identically zero polynomial
tests (`f = 0 ↦ zero`). Keeps only open sign-cell paths of nonzero tests. -/
noncomputable def strictTree {N d : ℕ} [NeZero N] [NeZero d] :
    AlgebraicDecisionTree N d → AlgebraicDecisionTree N d
  | .leaf a => .leaf a
  | .branch f hf neg zero pos =>
    if f = 0 then strictTree zero
    else .branch f hf (strictTree neg) (.leaf false) (strictTree pos)

/-- Height of `strictTree T` is at most `T.height`. -/
theorem strictTree_height_le {N d : ℕ} [NeZero N] [NeZero d] (T : AlgebraicDecisionTree N d) :
    (strictTree T).height ≤ T.height := by
  induction T with
  | leaf a => simp [strictTree]
  | branch f hf neg zero pos ihn ihz ihp =>
    by_cases hf0 : f = 0
    · simp only [strictTree, hf0, ↓reduceIte, AlgebraicDecisionTree.height_branch]
      omega
    · simp only [strictTree, hf0, ↓reduceIte, AlgebraicDecisionTree.height_branch,
        AlgebraicDecisionTree.height_leaf]
      omega

private theorem mvPoly_continuous_eval {N : ℕ} (f : MvPolynomial (Fin N) ℝ) :
    Continuous (fun x : Fin N → ℝ => MvPolynomial.eval x f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simpa only [MvPolynomial.eval_C] using (continuous_const : Continuous (fun _ : Fin N → ℝ => a))
  | add p q ihp ihq =>
    simp_rw [map_add]
    exact ihp.add ihq
  | mul_X p i ihp =>
    simp_rw [map_mul, MvPolynomial.eval_X]
    exact ihp.mul (continuous_apply i)

/-- Acceptance set of `strictTree T` is an open subset of `ℝ^N`. -/
theorem isOpen_strictTree_acceptSet {N d : ℕ} [NeZero N] [NeZero d]
    (T : AlgebraicDecisionTree N d) : IsOpen (strictTree T).acceptSet := by
  induction T with
  | leaf a =>
    cases a
    · have hempty :
          (strictTree (AlgebraicDecisionTree.leaf (N := N) (d := d) false)).acceptSet = ∅ := by
        ext x; simp [strictTree, AlgebraicDecisionTree.acceptSet]
      rw [hempty]; exact isOpen_empty
    · have huniv :
          (strictTree (AlgebraicDecisionTree.leaf (N := N) (d := d) true)).acceptSet =
            Set.univ := by
        ext x; simp [strictTree, AlgebraicDecisionTree.acceptSet]
      rw [huniv]; exact isOpen_univ
  | branch f hf neg zero pos ihn ihz ihp =>
    by_cases hf0 : f = 0
    · simpa [strictTree, hf0] using ihz
    · have heq : (strictTree (AlgebraicDecisionTree.branch f hf neg zero pos)).acceptSet =
          ({x | MvPolynomial.eval x f < 0} ∩ (strictTree neg).acceptSet) ∪
          ({x | 0 < MvPolynomial.eval x f} ∩ (strictTree pos).acceptSet) := by
        ext x
        simp only [strictTree, hf0, ↓reduceIte, AlgebraicDecisionTree.acceptSet,
          Set.mem_ofPred_eq, run_branch_fst, Set.mem_union, Set.mem_inter_iff]
        rcases lt_trichotomy (MvPolynomial.eval x f) 0 with hlt | heq0 | hgt
        · have hnot : ¬ 0 < MvPolynomial.eval x f := by linarith
          simp [hlt, hnot]
        · simp [AlgebraicDecisionTree.run, heq0]
        · have hnot : ¬ MvPolynomial.eval x f < 0 := by linarith
          have hne : MvPolynomial.eval x f ≠ 0 := by linarith
          simp [hgt, hnot, hne]
      rw [heq]
      have hcont := mvPoly_continuous_eval f
      exact ((isOpen_lt hcont continuous_const).inter ihn).union
        ((isOpen_lt continuous_const hcont).inter ihp)

/-- Acceptance set of `strictTree T` is always contained in `T.acceptSet`. -/
theorem strictTree_acceptSet_subset {N d : ℕ} [NeZero N] [NeZero d]
    (T : AlgebraicDecisionTree N d) : (strictTree T).acceptSet ⊆ T.acceptSet := by
  intro x hx
  induction T with
  | leaf a => simpa [strictTree, AlgebraicDecisionTree.acceptSet] using hx
  | branch f hf neg zero pos ihn ihz ihp =>
    by_cases hf0 : f = 0
    · simp only [strictTree, hf0, ↓reduceIte] at hx
      simp only [AlgebraicDecisionTree.acceptSet, Set.mem_ofPred_eq,
        run_branch_fst, hf0, map_zero, lt_irrefl, ↓reduceIte]
      exact ihz hx
    · simp only [strictTree, hf0, ↓reduceIte, AlgebraicDecisionTree.acceptSet,
        Set.mem_ofPred_eq, run_branch_fst] at hx ⊢
      split_ifs at hx ⊢
      · exact ihn hx
      · simp [AlgebraicDecisionTree.run] at hx
      · exact ihp hx

private theorem openBox_mem_of_isOpen {N : ℕ} {B : Set (Fin N → ℝ)} {x : Fin N → ℝ}
    (hB_open : IsOpen B) (hx : x ∈ B) :
    ∃ a b : Fin N → ℝ, (∀ i, x i ∈ Set.Ioo (a i) (b i)) ∧
      Set.pi Set.univ (fun i => Set.Ioo (a i) (b i)) ⊆ B := by
  rw [isOpen_pi_iff] at hB_open
  obtain ⟨s, t, ht_open_mem, ht_sub⟩ := hB_open x hx
  have hinterval : ∀ i : Fin N, ∃ ab : ℝ × ℝ,
      x i ∈ Set.Ioo ab.1 ab.2 ∧ (i ∈ s → Set.Ioo ab.1 ab.2 ⊆ t i) := by
    intro i
    by_cases his : i ∈ s
    · obtain ⟨ho, hmem⟩ := ht_open_mem i his
      rw [Metric.isOpen_iff] at ho
      obtain ⟨r, hr_pos, hr_sub⟩ := ho (x i) hmem
      refine ⟨(x i - r, x i + r), ⟨by linarith, by linarith⟩, fun _ y hy => hr_sub ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    · exact ⟨(x i - 1, x i + 1), ⟨by linarith, by linarith⟩, fun h => absurd h his⟩
  choose ab hab_mem hab_sub using hinterval
  refine ⟨fun i => (ab i).1, fun i => (ab i).2, hab_mem, fun y hy => ht_sub ?_⟩
  intro i his
  exact hab_sub i his (hy i (Set.mem_univ i))

private theorem openBox_of_isOpen_nonempty {N : ℕ} {B : Set (Fin N → ℝ)}
    (hB_open : IsOpen B) (hB_ne : B.Nonempty) :
    ∃ a b : Fin N → ℝ, (∀ i, a i < b i) ∧
      Set.pi Set.univ (fun i => Set.Ioo (a i) (b i)) ⊆ B := by
  obtain ⟨x, hx⟩ := hB_ne
  obtain ⟨a, b, hab_mem, hsub⟩ := openBox_mem_of_isOpen hB_open hx
  exact ⟨a, b, fun i => (hab_mem i).1.trans (hab_mem i).2, hsub⟩

private theorem exists_rat_mem_of_isOpen_nonempty {N : ℕ} {B : Set (Fin N → ℝ)}
    (hB_open : IsOpen B) (hB_ne : B.Nonempty) :
    ∃ q : Fin N → ℚ, (fun i => (q i : ℝ)) ∈ B := by
  obtain ⟨a, b, hab, hsub⟩ := openBox_of_isOpen_nonempty hB_open hB_ne
  choose q hqa hqb using fun i => exists_rat_btwn (hab i)
  exact ⟨q, hsub fun i _ => ⟨hqa i, hqb i⟩⟩

private theorem eq_zero_of_forall_eval_openBox {N : ℕ} (f : MvPolynomial (Fin N) ℝ)
    {a b : Fin N → ℝ} (hab : ∀ i, a i < b i)
    (hzero : ∀ x : Fin N → ℝ, (∀ i, x i ∈ Set.Ioo (a i) (b i)) → MvPolynomial.eval x f = 0) :
    f = 0 := by
  induction N with
  | zero =>
    have hC : f = MvPolynomial.C (f.coeff 0) := MvPolynomial.eq_C_of_isEmpty f
    rw [hC]
    have h0 := hzero Fin.elim0 (fun i => Fin.elim0 i)
    rw [hC, MvPolynomial.eval_C] at h0
    simp [h0]
  | succ m ih =>
    let p : Polynomial (MvPolynomial (Fin m) ℝ) := MvPolynomial.finSuccEquiv ℝ m f
    have hp_zero : p = 0 := by
      apply Polynomial.ext
      intro k
      simp only [Polynomial.coeff_zero]
      refine ih (p.coeff k) (fun i => hab i.succ) (fun y hy => ?_)
      let py : Polynomial ℝ := p.map (MvPolynomial.eval y)
      have hroots : ∀ t ∈ Set.Ioo (a 0) (b 0), py.IsRoot t := by
        intro t ht
        have heval : Polynomial.eval t py = MvPolynomial.eval (Fin.cons t y) f := by
          dsimp only [py, p]
          exact (MvPolynomial.eval_eq_eval_mv_eval' y t f).symm
        rw [Polynomial.IsRoot, heval]
        refine hzero (Fin.cons t y) fun i => ?_
        refine Fin.cases ?_ ?_ i
        · exact ht
        · intro j; exact hy j
      have hinf : (Set.Ioo (a 0) (b 0)).Infinite := Set.Ioo_infinite (hab 0)
      have hpy_zero : py = 0 := by
        by_contra hne
        exact hinf ((Polynomial.finite_setOfPred_isRoot hne).subset hroots)
      have hc := congrArg (fun q : Polynomial ℝ => q.coeff k) hpy_zero
      simpa [py] using hc
    exact (MvPolynomial.finSuccEquiv ℝ m).injective (by simpa [p] using hp_zero)

private theorem exists_eval_ne_zero_of_isOpen_nonempty {N : ℕ} (f : MvPolynomial (Fin N) ℝ)
    (hf : f ≠ 0) {B : Set (Fin N → ℝ)} (hB_open : IsOpen B) (hB_ne : B.Nonempty) :
    ∃ x ∈ B, MvPolynomial.eval x f ≠ 0 := by
  obtain ⟨a, b, hab, hsub⟩ := openBox_of_isOpen_nonempty hB_open hB_ne
  by_contra hno
  push Not at hno
  exact hf (eq_zero_of_forall_eval_openBox f hab fun x hx => hno x (hsub fun i _ => hx i))

private theorem exists_rat_strictTree_of_open {N d : ℕ} [NeZero N] [NeZero d]
    (T : AlgebraicDecisionTree N d) {B : Set (Fin N → ℝ)}
    (hB_open : IsOpen B) (hB_ne : B.Nonempty)
    (haccept : ∀ q : Fin N → ℚ, (fun i => (q i : ℝ)) ∈ B → (T.run fun i => (q i : ℝ)).1 = true) :
    ∃ q : Fin N → ℚ, (fun i => (q i : ℝ)) ∈ B ∧ (fun i => (q i : ℝ)) ∈ (strictTree T).acceptSet := by
  induction T generalizing B with
  | leaf a =>
    obtain ⟨q, hqB⟩ := exists_rat_mem_of_isOpen_nonempty hB_open hB_ne
    have ha := haccept q hqB
    simp only [AlgebraicDecisionTree.run_leaf] at ha
    subst ha
    exact ⟨q, hqB, by simp [strictTree, AlgebraicDecisionTree.acceptSet]⟩
  | branch f hf neg zero pos ihn ihz ihp =>
    by_cases hf0 : f = 0
    · simp only [strictTree, hf0, ↓reduceIte]
      refine ihz hB_open hB_ne fun q hqB => ?_
      have hq := haccept q hqB
      simpa only [run_branch_fst, hf0, map_zero, lt_irrefl, ↓reduceIte] using hq
    · obtain ⟨x₀, hx₀B, hx₀ne⟩ := exists_eval_ne_zero_of_isOpen_nonempty f hf0 hB_open hB_ne
      have hcont := mvPoly_continuous_eval f
      rcases lt_or_gt_of_ne hx₀ne with hlt | hgt
      · let B' := B ∩ {x | MvPolynomial.eval x f < 0}
        have hB'_open : IsOpen B' := hB_open.inter (isOpen_lt hcont continuous_const)
        have hB'_ne : B'.Nonempty := ⟨x₀, hx₀B, hlt⟩
        obtain ⟨q, hqB', hqS⟩ := ihn hB'_open hB'_ne fun q hq => by
          have hqrun := haccept q hq.1
          have hqneg : MvPolynomial.eval (fun i => (q i : ℝ)) f < 0 := hq.2
          simp only [run_branch_fst, hqneg, ↓reduceIte] at hqrun
          exact hqrun
        refine ⟨q, hqB'.1, ?_⟩
        have hqneg : MvPolynomial.eval (fun i => (q i : ℝ)) f < 0 := hqB'.2
        change ((strictTree (AlgebraicDecisionTree.branch f hf neg zero pos)).run
          fun i => (q i : ℝ)).1 = true
        simp only [strictTree, hf0, ↓reduceIte, run_branch_fst, hqneg]
        exact hqS
      · let B' := B ∩ {x | 0 < MvPolynomial.eval x f}
        have hB'_open : IsOpen B' := hB_open.inter (isOpen_lt continuous_const hcont)
        have hB'_ne : B'.Nonempty := ⟨x₀, hx₀B, hgt⟩
        obtain ⟨q, hqB', hqS⟩ := ihp hB'_open hB'_ne fun q hq => by
          have hqrun := haccept q hq.1
          have hqpos : 0 < MvPolynomial.eval (fun i => (q i : ℝ)) f := hq.2
          have hnl : ¬ MvPolynomial.eval (fun i => (q i : ℝ)) f < 0 := by linarith
          have hne : MvPolynomial.eval (fun i => (q i : ℝ)) f ≠ 0 := by linarith
          simp only [run_branch_fst, hnl, hne, ↓reduceIte] at hqrun
          exact hqrun
        refine ⟨q, hqB'.1, ?_⟩
        have hqpos : 0 < MvPolynomial.eval (fun i => (q i : ℝ)) f := hqB'.2
        have hnl : ¬ MvPolynomial.eval (fun i => (q i : ℝ)) f < 0 := by linarith
        have hne : MvPolynomial.eval (fun i => (q i : ℝ)) f ≠ 0 := by linarith
        change ((strictTree (AlgebraicDecisionTree.branch f hf neg zero pos)).run
          fun i => (q i : ℝ)).1 = true
        simp only [strictTree, hf0, ↓reduceIte, run_branch_fst, hnl, hne]
        exact hqS

/-- Core topological theorem of Lubiw–Rácz (1991): for any `T` deciding integer element
distinctness, `S = strictTree (asymptoticTree T)` accepts an open subset of `elementDistinctnessSet n`
with at least `n!` path-connected components and height `≤ (d + 1) * T.height`. -/
theorem lubiw_racz91_strict_tree_components {n d : ℕ} [NeZero n] [NeZero d]
    (T : AlgebraicDecisionTree n d) (hT : DecidesIntegerDistinctness T) :
    let S := strictTree (asymptoticTree T)
    S.height ≤ (d + 1) * T.height ∧
    S.acceptSet ⊆ elementDistinctnessSet n ∧
    HasAtLeastComponents S.acceptSet (Nat.factorial n) := by
  intro S
  have hh : S.height ≤ (d + 1) * T.height :=
    (strictTree_height_le (asymptoticTree T)).trans (asymptoticTree_height_le T)
  have hrat := asymptoticTree_decidesRatDistinctness T hT
  have hsub : S.acceptSet ⊆ elementDistinctnessSet n := by
    intro x hx i j hij hxeq
    obtain ⟨a, b, hab_mem, hsub_box⟩ :=
      openBox_mem_of_isOpen (isOpen_strictTree_acceptSet (asymptoticTree T)) hx
    have hcoord : ∀ k : Fin n, ∃ qk : ℚ, (qk : ℝ) ∈ Set.Ioo (a k) (b k) := fun k =>
      exists_rat_btwn ((hab_mem k).1.trans (hab_mem k).2)
    have hlo_lt_hi : max (a i) (a j) < min (b i) (b j) := by
      rw [max_lt_iff, lt_min_iff, lt_min_iff]
      have hi1 := (hab_mem i).1
      have hi2 := (hab_mem i).2
      have hj1 := (hab_mem j).1
      have hj2 := (hab_mem j).2
      rw [hxeq] at hi1 hi2
      exact ⟨⟨hi1.trans hi2, hi1.trans hj2⟩, ⟨hj1.trans hi2, hj1.trans hj2⟩⟩
    obtain ⟨q₀, hq₀1, hq₀2⟩ := exists_rat_btwn hlo_lt_hi
    have hq₀i : (q₀ : ℝ) ∈ Set.Ioo (a i) (b i) :=
      ⟨(le_max_left (a i) (a j)).trans_lt hq₀1, hq₀2.trans_le (min_le_left (b i) (b j))⟩
    have hq₀j : (q₀ : ℝ) ∈ Set.Ioo (a j) (b j) :=
      ⟨(le_max_right (a i) (a j)).trans_lt hq₀1, hq₀2.trans_le (min_le_right (b i) (b j))⟩
    choose q hq_mem using hcoord
    let q' : Fin n → ℚ := fun k => if k = i ∨ k = j then q₀ else q k
    have hq'_mem : (fun k => (q' k : ℝ)) ∈ S.acceptSet := by
      apply hsub_box
      intro k _
      dsimp only [q']
      split_ifs with hk
      · rcases hk with rfl | rfl
        · exact hq₀i
        · exact hq₀j
      · exact hq_mem k
    have hq'_asym : (fun k => (q' k : ℝ)) ∈ (asymptoticTree T).acceptSet :=
      strictTree_acceptSet_subset (asymptoticTree T) hq'_mem
    have hinj : Function.Injective q' := (hrat q').mp hq'_asym
    have hq'ij : q' i = q' j := by simp [q']
    exact hij (hinj hq'ij)
  let U : Equiv.Perm (Fin n) → Set (Fin n → ℝ) :=
    fun σ => {x | ∀ i j : Fin n, (σ i).val < (σ j).val → x i < x j}
  have hU_open : ∀ σ : Equiv.Perm (Fin n), IsOpen (U σ) := by
    intro σ
    have heq : U σ = ⋂ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => (σ p.1).val < (σ p.2).val),
        {x : Fin n → ℝ | x p.1 < x p.2} := by
      ext x
      simp [U]
    rw [heq]
    exact isOpen_biInter_finset fun p _ => isOpen_lt (continuous_apply p.1) (continuous_apply p.2)
  have hU_ne : ∀ σ : Equiv.Perm (Fin n), (U σ).Nonempty := by
    intro σ
    refine ⟨fun i => ((σ i).val : ℝ), fun i j hij => ?_⟩
    exact Nat.cast_lt.mpr hij
  have hU_rat : ∀ (σ : Equiv.Perm (Fin n)) (q : Fin n → ℚ),
      (fun i => (q i : ℝ)) ∈ U σ → ((asymptoticTree T).run fun i => (q i : ℝ)).1 = true := by
    intro σ q hq
    refine (hrat q).mpr fun i j hqij => ?_
    by_contra hne
    rcases lt_or_gt_of_ne (σ.injective.ne hne) with hlt | hlt
    · have h1 : (q i : ℝ) < (q j : ℝ) := hq i j (Fin.lt_def.mp hlt)
      have h2 : (q i : ℝ) = (q j : ℝ) := congrArg (fun r : ℚ => (r : ℝ)) hqij
      linarith
    · have h1 : (q j : ℝ) < (q i : ℝ) := hq j i (Fin.lt_def.mp hlt)
      have h2 : (q i : ℝ) = (q j : ℝ) := congrArg (fun r : ℚ => (r : ℝ)) hqij
      linarith
  have hw_ex : ∀ σ : Equiv.Perm (Fin n), ∃ w : Fin n → ℝ, w ∈ U σ ∧ w ∈ S.acceptSet := by
    intro σ
    obtain ⟨q, hqU, hqS⟩ :=
      exists_rat_strictTree_of_open (asymptoticTree T) (hU_open σ) (hU_ne σ) (hU_rat σ)
    exact ⟨fun i => (q i : ℝ), hqU, hqS⟩
  choose w hwU hwS using hw_ex
  have hcard : Fintype.card (Equiv.Perm (Fin n)) = Nat.factorial n := by
    rw [Fintype.card_perm, Fintype.card_fin]
  refine ⟨hh, hsub, ?_⟩
  rw [← hcard]
  apply hasAtLeastComponents_of_witnesses w hwS
  intro σ τ hne
  obtain ⟨i, j, hσlt, hτlt⟩ := exists_inversion_of_perm_ne hne
  have hij : i ≠ j := fun h => by subst h; exact lt_irrefl _ hσlt
  let f : (Fin n → ℝ) → ℝ := fun x => x i - x j
  have hf_cont : Continuous f := (continuous_apply i).sub (continuous_apply j)
  have hf_ne : ∀ z ∈ S.acceptSet, f z ≠ 0 := by
    intro z hz h0
    exact hsub hz i j hij (sub_eq_zero.mp h0)
  have hσ_neg : f (w σ) < 0 := sub_neg.mpr (hwU σ i j hσlt)
  have hτ_pos : 0 < f (w τ) := sub_pos.mpr (hwU τ j i hτlt)
  exact not_joinedIn_of_continuous_ne_zero hf_cont hf_ne hσ_neg hτ_pos

private theorem lubiw_racz91_factorial_growth {d n : ℕ} (hd : 1 ≤ d)
    (hn : max 20 (4 * (2 * d) ^ 4 + 8) ≤ n) :
    let k := n / 4
    n ≤ 5 * k ∧ n ≤ k ^ 2 ∧
      k ^ k * (d * (2 * d - 1) ^ n) ≤ Nat.factorial n := by
  intro k
  have hk_ge5 : 5 ≤ k := by dsimp only [k]; omega
  have hn_le_5k : n ≤ 5 * k := by dsimp only [k]; omega
  have h4k_le : 4 * k ≤ n := by dsimp only [k]; omega
  have hn_le_4k3 : n ≤ 4 * k + 3 := by dsimp only [k]; omega
  have hk_sq : 4 * k + 3 ≤ k ^ 2 := by
    have : (k - 4) * k ≥ k := Nat.le_mul_of_pos_left k (by omega)
    nlinarith
  have hn_le_ksq : n ≤ k ^ 2 := le_trans hn_le_4k3 hk_sq
  have h2d4_le : (2 * d) ^ 4 ≤ k := by dsimp only [k]; omega
  have hd_cube : d * (2 * d) ^ 3 ≤ k := by
    have : d * (2 * d) ^ 3 ≤ (2 * d) ^ 4 := by
      have : (2 * d) ^ 4 = (2 * d) * (2 * d) ^ 3 := by ring
      rw [this]
      exact Nat.mul_le_mul_right _ (by omega)
    exact le_trans this h2d4_le
  have hpow1 : d * (2 * d - 1) ^ n ≤ k ^ (k + 1) := by
    have hbase : 2 * d - 1 ≤ 2 * d := Nat.sub_le _ _
    have hpow_le : (2 * d - 1) ^ n ≤ (2 * d) ^ (4 * k + 3) :=
      le_trans (Nat.pow_le_pow_left hbase n)
        (Nat.pow_le_pow_right (by omega) hn_le_4k3)
    have hsplit : (2 * d) ^ (4 * k + 3) = (2 * d) ^ 3 * ((2 * d) ^ 4) ^ k := by
      rw [pow_add, pow_mul]; ring
    have hpow_k : ((2 * d) ^ 4) ^ k ≤ k ^ k := Nat.pow_le_pow_left h2d4_le k
    calc d * (2 * d - 1) ^ n
      _ ≤ d * ((2 * d) ^ 3 * ((2 * d) ^ 4) ^ k) := by
          rw [← hsplit]; exact Nat.mul_le_mul_left d hpow_le
      _ = (d * (2 * d) ^ 3) * ((2 * d) ^ 4) ^ k := by ring
      _ ≤ k * k ^ k := Nat.mul_le_mul hd_cube hpow_k
      _ = k ^ (k + 1) := by rw [pow_succ']
  have hk_le_4pow : ∀ m : ℕ, m ≤ 4 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by omega)
      rw [pow_succ]
      omega
  have hpow2 : k ^ k * k ^ (k + 1) ≤ (n / 2) ^ (n / 2) := by
    have h2k_le : 2 * k ≤ n / 2 := by dsimp only [k]; omega
    have h1_le_2k : 1 ≤ 2 * k := by omega
    calc k ^ k * k ^ (k + 1)
      _ = k * k ^ (2 * k) := by rw [pow_succ', two_mul, pow_add]; ring
      _ ≤ 4 ^ k * k ^ (2 * k) := Nat.mul_le_mul_right _ (hk_le_4pow k)
      _ = (2 * k) ^ (2 * k) := by
          rw [mul_pow, show (2 : ℕ) ^ (2 * k) = (2 ^ 2) ^ k by rw [← pow_mul],
            show (2 : ℕ) ^ 2 = 4 by norm_num]
      _ ≤ (n / 2) ^ (2 * k) := Nat.pow_le_pow_left h2k_le _
      _ ≤ (n / 2) ^ (n / 2) := Nat.pow_le_pow_right (by omega) h2k_le
  refine ⟨hn_le_5k, hn_le_ksq, ?_⟩
  exact le_trans (Nat.mul_le_mul_left (k ^ k) hpow1)
    (le_trans hpow2 (half_pow_half_le_factorial n))

/-- **Lubiw–Rácz (1991) `Ω(n log n)` Lower Bound under `MilnorThomRealBound d`:** for every
order `d ≥ 1`, assuming `MilnorThomRealBound d`, integer element distinctness requires depth
at least `c * n * Real.log n` for all `n ≥ N₀`. -/
theorem lubiw_racz91_integer_distinctness_lb_of_milnorThom (d : ℕ) [NeZero d]
    (hMT : MilnorThomRealBound d) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → ∀ [NeZero n] (T : AlgebraicDecisionTree n d),
      DecidesIntegerDistinctness T → c * n * Real.log n ≤ T.height := by
  have hd : 1 ≤ d := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne d))
  let denom : ℝ := 10 * (((d + 1 : ℕ) : ℝ) * Real.log ((6 * d : ℕ) : ℝ))
  have h6d_gt1 : (1 : ℝ) < ((6 * d : ℕ) : ℝ) := by
    have : 1 < 6 * d := by omega
    exact_mod_cast this
  have hlog6d_pos : 0 < Real.log ((6 * d : ℕ) : ℝ) := Real.log_pos h6d_gt1
  have hdenom_pos : 0 < denom := by positivity
  refine ⟨1 / denom, by positivity, max 20 (4 * (2 * d) ^ 4 + 8), ?_⟩
  intro n hn _ T hT
  obtain ⟨hh, _, hcomp⟩ := lubiw_racz91_strict_tree_components T hT
  let S := strictTree (asymptoticTree T)
  have hcomp_adt : HasAtLeastComponents S.toBenOrADT.acceptSet (Nat.factorial n) := by
    rwa [S.toBenOrADT_acceptSet]
  have hbound_adt := adt_degree_d_componentBound hd hMT S.toBenOrADT S.toBenOrADT_maxDegree_le
  have hnat_le := hasAtLeastComponents_le_componentBound hcomp_adt hbound_adt
  rw [S.toBenOrADT_depth] at hnat_le
  have hbase_ge1 : 1 ≤ 2 * d - 1 := by omega
  have hexp_le : n + S.height - 1 ≤ n + S.height := by omega
  have hpow_mono : (2 * d - 1) ^ (n + S.height - 1) ≤ (2 * d - 1) ^ (n + S.height) :=
    Nat.pow_le_pow_right hbase_ge1 hexp_le
  have hup_mul : Nat.factorial n ≤
      (3 * (2 * d - 1)) ^ S.height * (d * (2 * d - 1) ^ n) := by
    calc Nat.factorial n
      _ ≤ 3 ^ S.height * (d * (2 * d - 1) ^ (n + S.height - 1)) := hnat_le
      _ ≤ 3 ^ S.height * (d * (2 * d - 1) ^ (n + S.height)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left d hpow_mono)
      _ = (3 * (2 * d - 1)) ^ S.height * (d * (2 * d - 1) ^ n) := by
          rw [pow_add, mul_pow]; ring
  obtain ⟨hn_le_5k, hn_le_ksq, hfact_lb⟩ := lubiw_racz91_factorial_growth hd hn
  let k := n / 4
  have hfac_pos : 0 < d * (2 * d - 1) ^ n := Nat.mul_pos hd (Nat.pow_pos hbase_ge1)
  have hk_pow_le : k ^ k ≤ (3 * (2 * d - 1)) ^ ((d + 1) * T.height) := by
    have hmul_le : k ^ k * (d * (2 * d - 1) ^ n) ≤
        (3 * (2 * d - 1)) ^ S.height * (d * (2 * d - 1) ^ n) :=
      le_trans hfact_lb hup_mul
    have hcancel := Nat.le_of_mul_le_mul_right hmul_le hfac_pos
    exact le_trans hcancel (Nat.pow_le_pow_right (by omega) hh)
  have hk_real_pos : (0 : ℝ) < (k : ℝ) := by
    have : 0 < k := by dsimp only [k]; omega
    exact_mod_cast this
  have hbase_real_pos : (0 : ℝ) < ((3 * (2 * d - 1) : ℕ) : ℝ) := by
    have : 0 < 3 * (2 * d - 1) := by omega
    exact_mod_cast this
  have hcast_le : ((k ^ k : ℕ) : ℝ) ≤ (((3 * (2 * d - 1)) ^ ((d + 1) * T.height) : ℕ) : ℝ) := by
    exact_mod_cast hk_pow_le
  have hlog_le : Real.log ((k : ℝ) ^ k) ≤
      Real.log (((3 * (2 * d - 1) : ℕ) : ℝ) ^ ((d + 1) * T.height)) := by
    apply Real.log_le_log (pow_pos hk_real_pos k)
    push_cast at hcast_le ⊢
    exact hcast_le
  rw [Real.log_pow, Real.log_pow] at hlog_le
  have hlog_base_le : Real.log ((3 * (2 * d - 1) : ℕ) : ℝ) ≤ Real.log ((6 * d : ℕ) : ℝ) := by
    apply Real.log_le_log hbase_real_pos
    have : 3 * (2 * d - 1) ≤ 6 * d := by omega
    exact_mod_cast this
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hlog_n_le : Real.log (n : ℝ) ≤ 2 * Real.log (k : ℝ) := by
    have hnsq : (n : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : ((n : ℕ) : ℝ) ≤ ((k ^ 2 : ℕ) : ℝ) := by exact_mod_cast hn_le_ksq
      push_cast at this; exact this
    have h1 := Real.log_le_log hn_pos hnsq
    rwa [Real.log_pow] at h1
  have hn5k : (n : ℝ) ≤ 5 * (k : ℝ) := by
    have : ((n : ℕ) : ℝ) ≤ ((5 * k : ℕ) : ℝ) := by exact_mod_cast hn_le_5k
    push_cast at this; exact this
  have hlog_n_nonneg : 0 ≤ Real.log (n : ℝ) := by
    apply Real.log_nonneg
    have : 1 ≤ n := by omega
    exact_mod_cast this
  have hlog_k_nonneg : 0 ≤ Real.log (k : ℝ) := by linarith
  have hleft_mul : (n : ℝ) * Real.log (n : ℝ) ≤ 10 * ((k : ℝ) * Real.log (k : ℝ)) := by
    calc (n : ℝ) * Real.log (n : ℝ)
      _ ≤ (5 * (k : ℝ)) * (2 * Real.log (k : ℝ)) :=
          mul_le_mul hn5k hlog_n_le hlog_n_nonneg (by positivity)
      _ = 10 * ((k : ℝ) * Real.log (k : ℝ)) := by ring
  have hright_mul : 10 * ((k : ℝ) * Real.log (k : ℝ)) ≤ denom * (T.height : ℝ) := by
    have hdp_pos : (0 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) * (T.height : ℝ) := by positivity
    calc 10 * ((k : ℝ) * Real.log (k : ℝ))
      _ ≤ 10 * ((((d + 1) * T.height : ℕ) : ℝ) * Real.log ((3 * (2 * d - 1) : ℕ) : ℝ)) := by
          exact mul_le_mul_of_nonneg_left hlog_le (by norm_num)
      _ = 10 * ((((d + 1 : ℕ) : ℝ) * (T.height : ℝ)) * Real.log ((3 * (2 * d - 1) : ℕ) : ℝ)) := by
          push_cast; ring
      _ ≤ 10 * ((((d + 1 : ℕ) : ℝ) * (T.height : ℝ)) * Real.log ((6 * d : ℕ) : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul_of_nonneg_left hlog_base_le hdp_pos
      _ = denom * (T.height : ℝ) := by dsimp only [denom]; ring
  have hcomb : (n : ℝ) * Real.log (n : ℝ) ≤ denom * (T.height : ℝ) := le_trans hleft_mul hright_mul
  calc (1 / denom) * (n : ℝ) * Real.log (n : ℝ)
    _ = ((n : ℝ) * Real.log (n : ℝ)) / denom := by ring
    _ ≤ (T.height : ℝ) := (div_le_iff₀ hdenom_pos).mpr (by linarith)

/-- **Unconditional `d = 1` Integer Element Distinctness Lower Bound (Lubiw–Rácz 1991):**
discharges `IntegerElementDistinctnessWanted.lean` unconditionally at `d = 1` using the affine
convexity bound `milnorThomRealBound_one`. -/
theorem lubiw_racz91_unconditional_linear_lb :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → ∀ [NeZero n] (T : AlgebraicDecisionTree n 1),
      DecidesIntegerDistinctness T → c * n * Real.log n ≤ T.height :=
  lubiw_racz91_integer_distinctness_lb_of_milnorThom 1 milnorThomRealBound_one

/-- **Lubiw–Rácz (1991) General-Order Discharge under `RealMorseBezoutInterface`:** discharges
`exists_le_height_of_decidesIntegerDistinctness` for every `d ≥ 1`. -/
theorem lubiw_racz91_integer_distinctness_lb_of_interface (d : ℕ) [NeZero d]
    (hInt : RealMorseBezoutInterface) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → ∀ [NeZero n] (T : AlgebraicDecisionTree n d),
      DecidesIntegerDistinctness T → c * n * Real.log n ≤ T.height :=
  lubiw_racz91_integer_distinctness_lb_of_milnorThom d
    (milnorThomRealBound_of_interface hInt (Nat.succ_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne d))))

/-- **Alignment Filter Lower Bound Discharge (`AlignmentFilterLowerBound.le_height_of_decidesAllGood`):**
under `MilnorThomRealBound d`, every order-`d` tree deciding dominated-interval alignment filtering
has height `≥ c * n * Real.log n` for `n ≥ N₀`. -/
theorem lubiw_racz91_alignment_filter_lb_of_milnorThom (d : ℕ) [NeZero d]
    (hMT : MilnorThomRealBound d) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → ∀ [NeZero n] (T : AlgebraicDecisionTree (3 * n) d),
      DecidesAllGood T → c * n * Real.log n ≤ T.height := by
  obtain ⟨c, hc, N₀, hN₀⟩ := lubiw_racz91_integer_distinctness_lb_of_milnorThom d hMT
  exact ⟨c, hc, N₀, fun n hn _ T hT => le_height_of_decidesAllGood hN₀ hn T hT⟩

/-- **Unconditional `d = 1` Alignment Filter Lower Bound:** linear algebraic decision trees deciding
`DecidesAllGood` require height `Ω(n log n)` unconditionally. -/
theorem lubiw_racz91_unconditional_linear_alignment_filter_lb :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → ∀ [NeZero n] (T : AlgebraicDecisionTree (3 * n) 1),
      DecidesAllGood T → c * n * Real.log n ≤ T.height :=
  lubiw_racz91_alignment_filter_lb_of_milnorThom 1 milnorThomRealBound_one

/-! ## Section 2: Yao (1981) Convex-Hull Lower Bound in `ℝ^{2n}` -/

/-- Decode a coordinate vector `x : Fin (2 * n) → ℝ` into `n` planar points `(x_{2k}, x_{2k+1})`. -/
def ptsOfVec {n : ℕ} (x : Fin (2 * n) → ℝ) : Fin n → ℝ × ℝ :=
  fun k => (x ⟨2 * k.val, by omega⟩, x ⟨2 * k.val + 1, by omega⟩)

private theorem ptsOfVec_continuous {n : ℕ} : Continuous (@ptsOfVec n) := by
  refine continuous_pi fun k => Continuous.prodMk ?_ ?_
  · exact continuous_apply _
  · exact continuous_apply _

/-- Twice the signed triangle area `(b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)`. -/
def planarTurn (a b c : ℝ × ℝ) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- Planar convex-hull vertex-set recognition language: all `n` input points are extreme vertices
of their convex hull (`ConvexIndependent ℝ`). -/
def convexHullInputSet (n : ℕ) : Set (Fin (2 * n) → ℝ) :=
  {x | ConvexIndependent ℝ (ptsOfVec x)}

private theorem notMem_convexHull_of_linear_sep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : E → ℝ) (haff : ∀ (a b : ℝ) (p q : E), a + b = 1 → L (a • p + b • q) = a * L p + b * L q)
    {S : Set E} {p₀ : E} {c : ℝ}
    (hS : ∀ q ∈ S, c < L q) (hp₀ : L p₀ ≤ c) : p₀ ∉ convexHull ℝ S := by
  have hconv : Convex ℝ {y : E | c < L y} := by
    intro x hx y hy a b ha hb hab
    change c < L (a • x + b • y)
    rw [haff a b x y hab]
    rcases eq_or_lt_of_le ha with rfl | haPos
    · have hb1 : b = 1 := by linarith
      rw [hb1, zero_mul, zero_add, one_mul]
      exact hy
    · calc c = a * c + b * c := by rw [← add_mul, hab, one_mul]
        _ < a * L x + b * L y :=
            add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx haPos)
              (mul_le_mul_of_nonneg_left (le_of_lt hy) hb)
  intro hmem
  have hsub := convexHull_min hS hconv hmem
  change c < L p₀ at hsub
  linarith

private theorem convexIndependent_of_planar_seps {n : ℕ} {p : Fin n → ℝ × ℝ}
    (hsep : ∀ i : Fin n, ∃ L : (ℝ × ℝ) → ℝ,
      (∀ (a b : ℝ) (u v : ℝ × ℝ), a + b = 1 → L (a • u + b • v) = a * L u + b * L v) ∧
      ∃ c : ℝ, L (p i) ≤ c ∧ ∀ j : Fin n, j ≠ i → c < L (p j)) :
    ConvexIndependent ℝ p := by
  rw [convexIndependent_iff_notMem_convexHull_sdiff]
  intro i s hmem
  obtain ⟨L, haff, c, hpi, hpj⟩ := hsep i
  refine notMem_convexHull_of_linear_sep L haff ?_ hpi hmem
  rintro q ⟨j, ⟨_, hjne⟩, rfl⟩
  exact hpj j (by simpa [Set.mem_singleton_iff] using hjne)

private theorem not_convexIndependent_of_collinear {n : ℕ} {p : Fin n → ℝ × ℝ}
    {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hzero : planarTurn (p i) (p j) (p k) = 0) :
    ¬ ConvexIndependent ℝ p := by
  intro hcv
  by_cases hpij : p i = p j
  · have hmem : p i ∈ convexHull ℝ (p '' (Set.univ \ {i})) := by
      apply subset_convexHull
      exact ⟨j, ⟨Set.mem_univ j, by simp [hij.symm]⟩, hpij.symm⟩
    exact (convexIndependent_iff_notMem_convexHull_sdiff.mp hcv) i Set.univ hmem
  · have ht_ex : ∃ t : ℝ, p k - p i = t • (p j - p i) := by
      by_cases hx : (p j).1 - (p i).1 = 0
      · have hy : (p j).2 - (p i).2 ≠ 0 :=
          fun h => hpij (Prod.ext (by linarith) (by linarith))
        have hkx : (p k).1 - (p i).1 = 0 := by
          dsimp only [planarTurn] at hzero
          rw [hx, zero_mul, zero_sub, neg_eq_zero] at hzero
          exact (mul_eq_zero.mp hzero).resolve_left hy
        refine ⟨((p k).2 - (p i).2) / ((p j).2 - (p i).2), Prod.ext ?_ ?_⟩
        · show (p k).1 - (p i).1 = _ * ((p j).1 - (p i).1)
          rw [hx, hkx, mul_zero]
        · show (p k).2 - (p i).2 = _ * ((p j).2 - (p i).2)
          rw [div_mul_cancel₀ _ hy]
      · refine ⟨((p k).1 - (p i).1) / ((p j).1 - (p i).1), Prod.ext ?_ ?_⟩
        · show (p k).1 - (p i).1 = _ * ((p j).1 - (p i).1)
          rw [div_mul_cancel₀ _ hx]
        · show (p k).2 - (p i).2 = _ * ((p j).2 - (p i).2)
          dsimp only [planarTurn] at hzero
          have hmul : ((p k).2 - (p i).2) * ((p j).1 - (p i).1) =
              ((p k).1 - (p i).1) * ((p j).2 - (p i).2) := by linarith
          rw [div_mul_eq_mul_div, eq_div_iff hx, hmul]
    obtain ⟨t, ht⟩ := ht_ex
    have hkx : (p k).1 - (p i).1 = t * ((p j).1 - (p i).1) := congrArg Prod.fst ht
    have hky : (p k).2 - (p i).2 = t * ((p j).2 - (p i).2) := congrArg Prod.snd ht
    rcases lt_trichotomy t 0 with ht0 | rfl | ht0
    · have h1t : 0 < 1 - t := by linarith
      have hp_seg : (1 / (1 - t)) • p k + (-t / (1 - t)) • p j = p i := by
        ext
        · show (1 / (1 - t)) * (p k).1 + (-t / (1 - t)) * (p j).1 = (p i).1
          field_simp [h1t.ne']; linarith
        · show (1 / (1 - t)) * (p k).2 + (-t / (1 - t)) * (p j).2 = (p i).2
          field_simp [h1t.ne']; linarith
      have hconv := convex_convexHull ℝ (p '' (Set.univ \ {i}))
      have hmk : p k ∈ convexHull ℝ (p '' (Set.univ \ {i})) :=
        subset_convexHull ℝ _ ⟨k, ⟨Set.mem_univ k, by simp [hik.symm]⟩, rfl⟩
      have hmj : p j ∈ convexHull ℝ (p '' (Set.univ \ {i})) :=
        subset_convexHull ℝ _ ⟨j, ⟨Set.mem_univ j, by simp [hij.symm]⟩, rfl⟩
      have hmem := @hconv _ hmk _ hmj (1 / (1 - t)) (-t / (1 - t))
        (div_nonneg zero_le_one h1t.le) (div_nonneg (by linarith) h1t.le)
        (by field_simp [h1t.ne']; ring)
      rw [hp_seg] at hmem
      exact (convexIndependent_iff_notMem_convexHull_sdiff.mp hcv) i Set.univ hmem
    · have hpki : p k = p i := Prod.ext (by linarith) (by linarith)
      have hmem : p i ∈ convexHull ℝ (p '' (Set.univ \ {i})) :=
        subset_convexHull ℝ _ ⟨k, ⟨Set.mem_univ k, by simp [hik.symm]⟩, hpki⟩
      exact (convexIndependent_iff_notMem_convexHull_sdiff.mp hcv) i Set.univ hmem
    · by_cases ht1 : t ≤ 1
      · have hp_seg : (1 - t) • p i + t • p j = p k := by
          ext
          · show (1 - t) * (p i).1 + t * (p j).1 = (p k).1; linarith
          · show (1 - t) * (p i).2 + t * (p j).2 = (p k).2; linarith
        have hconv := convex_convexHull ℝ (p '' (Set.univ \ {k}))
        have hmi : p i ∈ convexHull ℝ (p '' (Set.univ \ {k})) :=
          subset_convexHull ℝ _ ⟨i, ⟨Set.mem_univ i, by simp [hik]⟩, rfl⟩
        have hmj : p j ∈ convexHull ℝ (p '' (Set.univ \ {k})) :=
          subset_convexHull ℝ _ ⟨j, ⟨Set.mem_univ j, by simp [hjk]⟩, rfl⟩
        have hmem := @hconv _ hmi _ hmj (1 - t) t (by linarith) ht0.le (by ring)
        rw [hp_seg] at hmem
        exact (convexIndependent_iff_notMem_convexHull_sdiff.mp hcv) k Set.univ hmem
      · have ht_pos : 0 < t := ht0
        have hp_seg : ((t - 1) / t) • p i + (1 / t) • p k = p j := by
          ext
          · show ((t - 1) / t) * (p i).1 + (1 / t) * (p k).1 = (p j).1
            field_simp [ht_pos.ne']; linarith
          · show ((t - 1) / t) * (p i).2 + (1 / t) * (p k).2 = (p j).2
            field_simp [ht_pos.ne']; linarith
        have hconv := convex_convexHull ℝ (p '' (Set.univ \ {j}))
        have hmi : p i ∈ convexHull ℝ (p '' (Set.univ \ {j})) :=
          subset_convexHull ℝ _ ⟨i, ⟨Set.mem_univ i, by simp [hij]⟩, rfl⟩
        have hmk : p k ∈ convexHull ℝ (p '' (Set.univ \ {j})) :=
          subset_convexHull ℝ _ ⟨k, ⟨Set.mem_univ k, by simp [hjk.symm]⟩, rfl⟩
        have hmem := @hconv _ hmi _ hmk ((t - 1) / t) (1 / t)
          (div_nonneg (by linarith) ht_pos.le) (div_nonneg zero_le_one ht_pos.le)
          (by field_simp [ht_pos.ne']; ring)
        rw [hp_seg] at hmem
        exact (convexIndependent_iff_notMem_convexHull_sdiff.mp hcv) j Set.univ hmem

private noncomputable def parabolaVec {n : ℕ} (t : Fin n → ℝ) : Fin (2 * n) → ℝ :=
  fun k => if k.val % 2 = 0 then t ⟨k.val / 2, by omega⟩ else (t ⟨k.val / 2, by omega⟩) ^ 2

private theorem ptsOfVec_parabolaVec {n : ℕ} (t : Fin n → ℝ) :
    ptsOfVec (parabolaVec t) = fun k => (t k, (t k) ^ 2) := by
  ext k
  · simp [ptsOfVec, parabolaVec]
  · simp [ptsOfVec, parabolaVec, Nat.mul_add_div]

private theorem convexIndependent_parabola {n : ℕ} {t : Fin n → ℝ} (ht : Function.Injective t) :
    ConvexIndependent ℝ (fun i : Fin n => (t i, t i ^ 2)) := by
  refine convexIndependent_of_planar_seps fun i => ?_
  refine ⟨fun q => q.2 - 2 * t i * q.1, fun a b u v _ => by simp; ring, -(t i ^ 2), ?_, ?_⟩
  · ring_nf; exact le_rfl
  · intro j hji
    have hne : t j - t i ≠ 0 := sub_ne_zero.mpr (ht.ne hji)
    have hpos : 0 < (t j - t i) ^ 2 := sq_pos_of_ne_zero hne
    change -(t i ^ 2) < (t j) ^ 2 - 2 * t i * t j
    nlinarith

private def hullPermCoord {n : ℕ} (σ : Equiv.Perm (Fin (n - 1))) (i : Fin n) : ℝ :=
  if h : i.val = 0 then 0 else ((σ ⟨i.val - 1, by omega⟩).val + 1 : ℕ)

private theorem hullPermCoord_injective {n : ℕ} (σ : Equiv.Perm (Fin (n - 1))) :
    Function.Injective (hullPermCoord σ) := by
  intro i j hij
  dsimp only [hullPermCoord] at hij
  by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
  · exact Fin.ext (hi.trans hj.symm)
  · simp only [hi, hj, ↓reduceDIte] at hij
    have hpos : (0 : ℝ) < (((σ ⟨j.val - 1, by omega⟩).val + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_pos _
    linarith
  · simp only [hi, hj, ↓reduceDIte] at hij
    have hpos : (0 : ℝ) < (((σ ⟨i.val - 1, by omega⟩).val + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_pos _
    linarith
  · simp only [hi, hj, ↓reduceDIte] at hij
    have hnat : (σ ⟨i.val - 1, by omega⟩).val + 1 = (σ ⟨j.val - 1, by omega⟩).val + 1 :=
      Nat.cast_injective hij
    have hfin : σ ⟨i.val - 1, by omega⟩ = σ ⟨j.val - 1, by omega⟩ := Fin.ext (by omega)
    have hsub := congrArg Fin.val (σ.injective hfin)
    exact Fin.ext (by dsimp only at hsub; omega)

/-- **Yao (1981) `(n - 1)!` Path-Connected Component Lower Bound:** for `n ≥ 3`, the planar
convex-hull independence set `convexHullInputSet n` in `ℝ^{2n}` has at least `(n - 1)!`
pairwise path-separated components. -/
theorem yao81_hasAtLeastComponents_convexHull {n : ℕ} (hn : 3 ≤ n) :
    HasAtLeastComponents (convexHullInputSet n) (Nat.factorial (n - 1)) := by
  have hcard : Fintype.card (Equiv.Perm (Fin (n - 1))) = Nat.factorial (n - 1) := by
    rw [Fintype.card_perm, Fintype.card_fin]
  rw [← hcard]
  let w : Equiv.Perm (Fin (n - 1)) → Fin (2 * n) → ℝ :=
    fun σ => parabolaVec (hullPermCoord σ)
  apply hasAtLeastComponents_of_witnesses w
  · intro σ
    change ConvexIndependent ℝ (ptsOfVec (parabolaVec (hullPermCoord σ)))
    rw [ptsOfVec_parabolaVec]
    exact convexIndependent_parabola (hullPermCoord_injective σ)
  · intro σ τ hne
    obtain ⟨i₀, j₀, hσlt, hτlt⟩ := exists_inversion_of_perm_ne hne
    let i : Fin n := ⟨i₀.val + 1, by omega⟩
    let j : Fin n := ⟨j₀.val + 1, by omega⟩
    let z : Fin n := ⟨0, by omega⟩
    have hiz : z ≠ i := fun h => by have := congrArg Fin.val h; dsimp [z, i] at this; omega
    have hjz : z ≠ j := fun h => by have := congrArg Fin.val h; dsimp [z, j] at this; omega
    have hij : i ≠ j := fun h => by
      have := congrArg Fin.val h
      dsimp only [i, j] at this
      have : i₀ = j₀ := Fin.ext (by omega)
      subst this; exact lt_irrefl _ hσlt
    let f : (Fin (2 * n) → ℝ) → ℝ := fun x =>
      planarTurn (ptsOfVec x z) (ptsOfVec x i) (ptsOfVec x j)
    have hf_cont : Continuous f := by
      have hz_c : Continuous (fun x : Fin (2 * n) → ℝ => ptsOfVec x z) :=
        (continuous_apply z).comp ptsOfVec_continuous
      have hi_c : Continuous (fun x : Fin (2 * n) → ℝ => ptsOfVec x i) :=
        (continuous_apply i).comp ptsOfVec_continuous
      have hj_c : Continuous (fun x : Fin (2 * n) → ℝ => ptsOfVec x j) :=
        (continuous_apply j).comp ptsOfVec_continuous
      have hx_c : Continuous (fun p : ℝ × ℝ => p.1) := continuous_fst
      have hy_c : Continuous (fun p : ℝ × ℝ => p.2) := continuous_snd
      exact (((hx_c.comp hi_c).sub (hx_c.comp hz_c)).mul
          ((hy_c.comp hj_c).sub (hy_c.comp hz_c))).sub
        (((hy_c.comp hi_c).sub (hy_c.comp hz_c)).mul
          ((hx_c.comp hj_c).sub (hx_c.comp hz_c)))
    have hf_ne : ∀ x ∈ convexHullInputSet n, f x ≠ 0 := by
      intro x hx h0
      exact not_convexIndependent_of_collinear hiz hij hjz h0 hx
    have hpar_eval : ∀ (π : Equiv.Perm (Fin (n - 1))),
        f (w π) =
          hullPermCoord π i * hullPermCoord π j *
            (hullPermCoord π j - hullPermCoord π i) := by
      intro π
      dsimp only [f, w]
      rw [ptsOfVec_parabolaVec]
      have hz0 : hullPermCoord π z = 0 := by simp [hullPermCoord, z]
      dsimp only [planarTurn]
      rw [hz0]
      ring
    have hσ_pos : 0 < f (w σ) := by
      rw [hpar_eval σ]
      have hi_pos : (0 : ℝ) < hullPermCoord σ i := by
        simp only [hullPermCoord, i, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
        exact_mod_cast Nat.succ_pos _
      have hj_pos : (0 : ℝ) < hullPermCoord σ j := by
        simp only [hullPermCoord, j, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
        exact_mod_cast Nat.succ_pos _
      have hij_lt : hullPermCoord σ i < hullPermCoord σ j := by
        simp only [hullPermCoord, i, j, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
          Nat.add_sub_cancel]
        exact_mod_cast Nat.succ_lt_succ hσlt
      exact mul_pos (mul_pos hi_pos hj_pos) (sub_pos.mpr hij_lt)
    have hτ_neg : f (w τ) < 0 := by
      rw [hpar_eval τ]
      have hi_pos : (0 : ℝ) < hullPermCoord τ i := by
        simp only [hullPermCoord, i, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
        exact_mod_cast Nat.succ_pos _
      have hj_pos : (0 : ℝ) < hullPermCoord τ j := by
        simp only [hullPermCoord, j, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
        exact_mod_cast Nat.succ_pos _
      have hij_lt : hullPermCoord τ j < hullPermCoord τ i := by
        simp only [hullPermCoord, i, j, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
          Nat.add_sub_cancel]
        exact_mod_cast Nat.succ_lt_succ hτlt
      exact mul_neg_of_pos_of_neg (mul_pos hi_pos hj_pos) (sub_neg.mpr hij_lt)
    exact fun hjoin => not_joinedIn_of_continuous_ne_zero hf_cont hf_ne hτ_neg hσ_pos hjoin.symm

private noncomputable def linCounterPts (n : ℕ) (t : ℝ) : Fin n → ℝ × ℝ := fun k =>
  if k.val = 0 then (0, 0)
  else if k.val = 1 then (t, 1)
  else if k.val = 2 then (t ^ 2 - 1, t)
  else (-((k.val : ℝ)), (k.val : ℝ) ^ 2)

private noncomputable def linCounterVec (n : ℕ) (t : ℝ) : Fin (2 * n) → ℝ := fun idx =>
  if idx.val % 2 = 0 then (linCounterPts n t ⟨idx.val / 2, by omega⟩).1
  else (linCounterPts n t ⟨idx.val / 2, by omega⟩).2

private theorem ptsOfVec_linCounterVec (n : ℕ) (t : ℝ) :
    ptsOfVec (linCounterVec n t) = linCounterPts n t := by
  ext k
  · simp [ptsOfVec, linCounterVec]
  · simp [ptsOfVec, linCounterVec, Nat.mul_add_div]

private theorem convexIndependent_linCounterPts {n : ℕ} (_hn : 3 ≤ n) {t : ℝ} (ht : 3 ≤ t) :
    ConvexIndependent ℝ (linCounterPts n t) := by
  refine convexIndependent_of_planar_seps fun i => ?_
  by_cases hi0 : i.val = 0
  · refine ⟨fun q => q.2, fun a b u v _ => by simp, 0, ?_, ?_⟩
    · simp [linCounterPts, hi0]
    · intro j hj
      have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext (h.trans hi0.symm))
      dsimp only [linCounterPts]
      have hj0' : ¬ j.val = 0 := hj0
      simp only [hj0', ↓reduceIte]
      split_ifs with hj1 hj2
      · norm_num
      · linarith
      · have hj3 : 3 ≤ j.val := by omega
        have hjr : (3 : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast hj3
        change (0 : ℝ) < (j.val : ℝ) ^ 2
        nlinarith
  · by_cases hi1 : i.val = 1
    · refine ⟨fun q => -(t * q.1 - (t ^ 2 - 1) * q.2),
        fun a b u v _ => by simp; ring, -(1 / 2), ?_, ?_⟩
      · simp only [linCounterPts, hi1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
        linarith [show t * t = t ^ 2 by ring]
      · intro j hj
        have hj1 : j.val ≠ 1 := fun h => hj (Fin.ext (h.trans hi1.symm))
        dsimp only [linCounterPts]
        by_cases hj0 : j.val = 0
        · simp [hj0]
        · by_cases hj2 : j.val = 2
          · simp only [hj2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
            linarith [show t * (t ^ 2 - 1) - (t ^ 2 - 1) * t = 0 by ring]
          · simp only [hj0, hj1, hj2, ↓reduceIte]
            have hj3 : 3 ≤ j.val := by omega
            have hjr : (3 : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast hj3
            have ht2 : (8 : ℝ) ≤ t ^ 2 - 1 := by nlinarith
            have hj2_sq : (9 : ℝ) ≤ (j.val : ℝ) ^ 2 := by nlinarith
            have hmul_prod : (72 : ℝ) ≤ (t ^ 2 - 1) * (j.val : ℝ) ^ 2 := by nlinarith
            have htj : (0 : ℝ) ≤ t * (j.val : ℝ) := by positivity
            change -(1 / 2) < -(t * (-(j.val : ℝ)) - (t ^ 2 - 1) * ((j.val : ℝ) ^ 2))
            linarith
    · by_cases hi2 : i.val = 2
      · refine ⟨fun q => -q.1, fun a b u v _ => by simp; ring, -(t ^ 2 - 1), ?_, ?_⟩
        · simp [linCounterPts, hi2]
        · intro j hj
          have hj2 : j.val ≠ 2 := fun h => hj (Fin.ext (h.trans hi2.symm))
          have ht_sq : 3 * t ≤ t ^ 2 := by nlinarith
          dsimp only [linCounterPts]
          by_cases hj0 : j.val = 0
          · simp only [hj0, ↓reduceIte, neg_lt_neg_iff]; nlinarith
          · by_cases hj1 : j.val = 1
            · simp only [hj1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, neg_lt_neg_iff]; linarith
            · simp only [hj0, hj1, hj2, ↓reduceIte, neg_lt_neg_iff]
              have hj_pos : (0 : ℝ) < (j.val : ℝ) := by
                have : 0 < j.val := by omega
                exact_mod_cast this
              nlinarith
      · refine ⟨fun q => q.2 + 2 * (i.val : ℝ) * q.1,
          fun a b u v _ => by simp; ring, -((i.val : ℝ) ^ 2), ?_, ?_⟩
        · simp [linCounterPts, hi0, hi1, hi2]; ring_nf; exact le_rfl
        · intro j hj
          have hi3 : 3 ≤ i.val := by omega
          have hir : (3 : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast hi3
          have hir_sq : (9 : ℝ) ≤ (i.val : ℝ) ^ 2 := by nlinarith
          dsimp only [linCounterPts]
          by_cases hj0 : j.val = 0
          · simp only [hj0, ↓reduceIte]
            change -((i.val : ℝ) ^ 2) < 0 + 2 * (i.val : ℝ) * 0
            linarith
          · by_cases hj1 : j.val = 1
            · simp only [hj1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
              have hit : 0 ≤ (i.val : ℝ) * t := by positivity
              change -((i.val : ℝ) ^ 2) < 1 + 2 * (i.val : ℝ) * t
              linarith
            · by_cases hj2 : j.val = 2
              · simp only [hj2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
                have ht2 : (8 : ℝ) ≤ t ^ 2 - 1 := by nlinarith
                have hit2 : 0 ≤ (i.val : ℝ) * (t ^ 2 - 1) := by positivity
                change -((i.val : ℝ) ^ 2) < t + 2 * (i.val : ℝ) * (t ^ 2 - 1)
                linarith
              · simp only [hj0, hj1, hj2, ↓reduceIte]
                have hne : (j.val : ℝ) - (i.val : ℝ) ≠ 0 := by
                  intro h
                  have hnat : j.val = i.val := Nat.cast_injective (sub_eq_zero.mp h)
                  exact hj (Fin.ext hnat)
                have hsq : 0 < ((j.val : ℝ) - (i.val : ℝ)) ^ 2 := sq_pos_of_ne_zero hne
                change -((i.val : ℝ) ^ 2) < (j.val : ℝ) ^ 2 + 2 * (i.val : ℝ) * (-(j.val : ℝ))
                nlinarith

/-- **Yao (1981) Unconditional Linear Impossibility Theorem:** for `n ≥ 3`, no linear (`d = 1`)
algebraic decision tree of any finite height can decide `convexHullInputSet n` in `ℝ^{2n}`. -/
theorem yao81_linear_tree_impossibility {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (T : AlgebraicDecisionTree (2 * n) 1)
    (hdec : T.acceptSet = convexHullInputSet n) : False := by
  let T' := T.toBenOrADT
  have hT'acc : T'.acceptSet = convexHullInputSet n := by
    rw [T.toBenOrADT_acceptSet, hdec]
  have hlin : T'.IsLinear := T.toBenOrADT_maxDegree_le
  have hcells := T'.acceptSet_eq_biUnion_yesCells
  let t : Fin (T'.yesCells.length + 1) → ℝ := fun k => 3 * ((k.val : ℝ) + 1)
  have ht_mem : ∀ k : Fin (T'.yesCells.length + 1),
      linCounterVec n (t k) ∈ T'.acceptSet := by
    intro k
    rw [hT'acc]
    change ConvexIndependent ℝ (ptsOfVec (linCounterVec n (t k)))
    rw [ptsOfVec_linCounterVec]
    have ht3 : 3 ≤ t k := by dsimp only [t]; linarith [show (0 : ℝ) ≤ (k.val : ℝ) by positivity]
    exact convexIndependent_linCounterPts hn ht3
  have hcell_ex : ∀ k : Fin (T'.yesCells.length + 1),
      ∃ idx : Fin T'.yesCells.length, linCounterVec n (t k) ∈ (T'.yesCells[idx.val]).region := by
    intro k
    have hx := ht_mem k
    rw [hcells, Set.mem_iUnion₂] at hx
    obtain ⟨c, hc, hxc⟩ := hx
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hc
    exact ⟨⟨idx, hidx⟩, hxc⟩
  choose idx hidx using hcell_ex
  have hcard_lt : Fintype.card (Fin T'.yesCells.length) <
      Fintype.card (Fin (T'.yesCells.length + 1)) := by
    simp
  obtain ⟨a, b, hab, hidx_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt idx hcard_lt
  let c := T'.yesCells[idx a]
  have hc_mem : c ∈ T'.yesCells := List.getElem_mem (idx a).isLt
  have hc_deg : c.maxDegree ≤ 1 := by
    simp only [ADT.yesCells, List.mem_map, List.mem_filter] at hc_mem
    obtain ⟨cb, ⟨hcb, _⟩, hceq⟩ := hc_mem
    rw [← hceq]
    exact le_trans (T'.leafCells_bounds cb hcb).2 hlin
  have hc_conv : Convex ℝ c.region := convex_region_of_maxDegree_le_one c hc_deg
  have ha_reg : linCounterVec n (t a) ∈ c.region := hidx a
  have hb_reg : linCounterVec n (t b) ∈ c.region := by
    change linCounterVec n (t b) ∈ (T'.yesCells[idx a]).region
    rw [hidx_eq]
    exact hidx b
  let mid : Fin (2 * n) → ℝ :=
    (1 / 2 : ℝ) • linCounterVec n (t a) + (1 / 2 : ℝ) • linCounterVec n (t b)
  have hmid_reg : mid ∈ c.region :=
    hc_conv ha_reg hb_reg (by norm_num) (by norm_num) (by norm_num)
  let p0 : Fin n := ⟨0, by omega⟩
  let p1 : Fin n := ⟨1, by omega⟩
  let p2 : Fin n := ⟨2, by omega⟩
  have h01 : p0 ≠ p1 := fun h => by have := congrArg Fin.val h; dsimp [p0, p1] at this; omega
  have h12 : p1 ≠ p2 := fun h => by have := congrArg Fin.val h; dsimp [p1, p2] at this; omega
  have h02 : p0 ≠ p2 := fun h => by have := congrArg Fin.val h; dsimp [p0, p2] at this; omega
  let turn : (Fin (2 * n) → ℝ) → ℝ := fun x =>
    planarTurn (ptsOfVec x p0) (ptsOfVec x p1) (ptsOfVec x p2)
  have hturn_a : turn (linCounterVec n (t a)) = 1 := by
    dsimp only [turn]
    rw [ptsOfVec_linCounterVec]
    simp [linCounterPts, planarTurn, p0, p1, p2]
    ring
  have hpts_mid : ∀ k : Fin n, ptsOfVec mid k =
      (1 / 2 : ℝ) • ptsOfVec (linCounterVec n (t a)) k +
        (1 / 2 : ℝ) • ptsOfVec (linCounterVec n (t b)) k := by
    intro k
    ext <;> simp [mid, ptsOfVec]
  have hturn_mid : turn mid = 1 - (t a - t b) ^ 2 / 4 := by
    dsimp only [turn]
    rw [hpts_mid p0, hpts_mid p1, hpts_mid p2, ptsOfVec_linCounterVec, ptsOfVec_linCounterVec]
    simp [linCounterPts, planarTurn, p0, p1, p2]
    ring
  have hdiff_ge : 3 ≤ |t a - t b| := by
    have hval_ne : a.val ≠ b.val := fun h => hab (Fin.ext h)
    dsimp only [t]
    rcases lt_or_gt_of_ne hval_ne with hlt | hlt
    · have : (a.val + 1 : ℕ) ≤ b.val := hlt
      have hreal : ((a.val : ℝ) + 1) ≤ (b.val : ℝ) := by exact_mod_cast this
      rw [abs_of_neg (by linarith)]
      linarith
    · have : (b.val + 1 : ℕ) ≤ a.val := hlt
      have hreal : ((b.val : ℝ) + 1) ≤ (a.val : ℝ) := by exact_mod_cast this
      rw [abs_of_pos (by linarith)]
      linarith
  have hmid_neg : turn mid < 0 := by
    rw [hturn_mid]
    have hsq : 9 ≤ (t a - t b) ^ 2 := by
      rw [← sq_abs]
      nlinarith
    linarith
  let pathFn : ℝ → Fin (2 * n) → ℝ := fun s =>
    (1 - s) • linCounterVec n (t a) + s • mid
  have hpath_cont : Continuous pathFn :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hturn_cont : Continuous (fun s => turn (pathFn s)) := by
    have hz_c : Continuous (fun s : ℝ => ptsOfVec (pathFn s) p0) :=
      (continuous_apply p0).comp (ptsOfVec_continuous.comp hpath_cont)
    have hi_c : Continuous (fun s : ℝ => ptsOfVec (pathFn s) p1) :=
      (continuous_apply p1).comp (ptsOfVec_continuous.comp hpath_cont)
    have hj_c : Continuous (fun s : ℝ => ptsOfVec (pathFn s) p2) :=
      (continuous_apply p2).comp (ptsOfVec_continuous.comp hpath_cont)
    have hx_c : Continuous (fun p : ℝ × ℝ => p.1) := continuous_fst
    have hy_c : Continuous (fun p : ℝ × ℝ => p.2) := continuous_snd
    exact (((hx_c.comp hi_c).sub (hx_c.comp hz_c)).mul
        ((hy_c.comp hj_c).sub (hy_c.comp hz_c))).sub
      (((hy_c.comp hi_c).sub (hy_c.comp hz_c)).mul
        ((hx_c.comp hj_c).sub (hx_c.comp hz_c)))
  have hzero_Icc : (0 : ℝ) ∈ Set.Icc (turn (pathFn 1)) (turn (pathFn 0)) := by
    have h0 : pathFn 0 = linCounterVec n (t a) := by ext; simp [pathFn]
    have h1 : pathFn 1 = mid := by ext; simp [pathFn]
    rw [h0, h1, hturn_a]
    exact ⟨hmid_neg.le, zero_le_one⟩
  obtain ⟨s₀, hs₀, hturn0⟩ :=
    intermediate_value_Icc' (zero_le_one (α := ℝ)) hturn_cont.continuousOn hzero_Icc
  have hs₀_reg : pathFn s₀ ∈ c.region :=
    hc_conv ha_reg hmid_reg (by linarith [hs₀.2]) hs₀.1 (by ring)
  have hs₀_acc : pathFn s₀ ∈ T'.acceptSet := by
    rw [hcells, Set.mem_iUnion₂]
    exact ⟨c, hc_mem, hs₀_reg⟩
  rw [hT'acc] at hs₀_acc
  exact not_convexIndependent_of_collinear h01 h12 h02 hturn0 hs₀_acc

/-- **Yao (1981) `Ω(n log n)` Quadratic (`deg ≤ 2`) Planar Convex Hull Lower Bound under
`MilnorThomRealBound 2`:** for every `n ≥ 3`, any degree-`≤ 2` algebraic decision tree in `ℝ^{2n}`
deciding `convexHullInputSet n` has height at least `((n - 1) / 2 * log₃((n - 1) / 2) - 2n - 1) / 2`.
-/
theorem yao81_quadratic_hull_lb_of_milnorThom (hMT : MilnorThomRealBound 2) {n : ℕ} [NeZero n]
    (hn : 3 ≤ n) (T : AlgebraicDecisionTree (2 * n) 2)
    (hdec : T.acceptSet = convexHullInputSet n) :
    (((n - 1) / 2 : ℕ) : ℝ) * Real.logb 3 (((n - 1) / 2 : ℕ) : ℝ) -
      (2 * n : ℝ) - 1 ≤ 2 * (T.height : ℝ) := by
  let T' := T.toBenOrADT
  have hcomp : HasAtLeastComponents T'.acceptSet (Nat.factorial (n - 1)) := by
    rw [T.toBenOrADT_acceptSet, hdec]
    exact yao81_hasAtLeastComponents_convexHull hn
  have hbound := adt_degree_d_componentBound (by decide : 1 ≤ 2) hMT T' T.toBenOrADT_maxDegree_le
  have hnat := hasAtLeastComponents_le_componentBound hcomp hbound
  rw [T.toBenOrADT_depth] at hnat
  have hup : Nat.factorial (n - 1) ≤ 3 ^ (2 * n + 2 * T.height) := by
    have h1 : 3 ^ T.height * (2 * (2 * 2 - 1) ^ (2 * n + T.height - 1)) ≤
        3 ^ T.height * (3 * 3 ^ (2 * n + T.height - 1)) := by
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide))
    have h2 : 3 ^ T.height * (3 * 3 ^ (2 * n + T.height - 1)) =
        3 ^ (2 * n + 2 * T.height) := by
      have hsub1 : (2 * n + T.height - 1) + 1 = 2 * n + T.height := by omega
      calc 3 ^ T.height * (3 * 3 ^ (2 * n + T.height - 1))
        _ = 3 ^ T.height * 3 ^ (2 * n + T.height) := by
            rw [mul_comm 3, ← pow_succ, hsub1]
        _ = 3 ^ (2 * n + 2 * T.height) := by
            rw [← pow_add]; congr 1; omega
    exact le_trans hnat (le_trans h1 h2.le)
  have hlog_fac := logb_le_of_nat_le_pow (by decide : 1 < 3)
    (Nat.factorial_pos (n - 1)) hup
  have hhalf := half_mul_logb_le_logb_factorial (b := 3) (by decide : 1 < 3) (by omega : 2 ≤ n - 1)
  have hcomb : (((n - 1) / 2 : ℕ) : ℝ) * Real.logb 3 (((n - 1) / 2 : ℕ) : ℝ) ≤
      (2 * n : ℝ) + 2 * (T.height : ℝ) := by
    have hc : ((2 * n + 2 * T.height : ℕ) : ℝ) = (2 * n : ℝ) + 2 * (T.height : ℝ) := by
      push_cast; ring
    norm_num at hlog_fac hhalf
    linarith
  linarith

/-- **Yao (1981) `Ω(n log n)` Quadratic Planar Convex Hull Lower Bound under
`RealMorseBezoutInterface`:** instantiates `MilnorThomRealBound 2` from the real Morse–Bézout
interface. -/
theorem yao81_quadratic_hull_lb_of_interface (hInt : RealMorseBezoutInterface)
    {n : ℕ} [NeZero n] (hn : 3 ≤ n) (T : AlgebraicDecisionTree (2 * n) 2)
    (hdec : T.acceptSet = convexHullInputSet n) :
    (((n - 1) / 2 : ℕ) : ℝ) * Real.logb 3 (((n - 1) / 2 : ℕ) : ℝ) -
      (2 * n : ℝ) - 1 ≤ 2 * (T.height : ℝ) :=
  yao81_quadratic_hull_lb_of_milnorThom (milnorThomRealBound_of_interface hInt (by decide : 1 ≤ 2))
    hn T hdec

end PNP.Yao81LubiwRacz91GeomDecisionTreeLBCore

