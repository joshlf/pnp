/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SherstovPatternMatrixSpectrumCore
import PNP.GoosPitassiCBSLiftingEngine
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Sequences

/-!
# Generalized Discrepancy, Approximate Rank, Sign-Rank, & Pattern Matrix Lower Bounds

This module completes the communication-complexity, approximate-rank, and sign-rank lower-bound
machinery of Alexander A. Sherstov (*The Pattern Matrix Method*, *SIAM J. Comput.* 40(6):1969–2000,
2011, `doi:10.1137/080733644`; *STOC 2008*, pp. 85–94, `doi:10.1145/1374376.1374392`):

1. **Generalized Discrepancy & 55-Fold Majority Amplification (`Section 1`):**
   - Proves the weighted rectangle correlation bound `corr_le_weighted`, monochromatic rectangle
     partition correlation bound `monoRectPartition_weighted_corr_le`, and the generalized
     discrepancy lower bound for public-coin randomized protocols
     `randComm_generalized_discrepancy_lb`.
   - Defines sequential protocol composition `protoBind` / `protoSeqList` and 55-fold independent
     majority amplification `RandProtocol.maj55`, proving via exact second-moment (Chebyshev)
     concentration that `1/3`-error amplifies to `2/15`-error at `55×` cost
     (`randProtocol_majority_amp`).

2. **Approximate Rank & Pattern Matrix Lifting Theorems (`Section 2`):**
   - Proves the rank-factorization equivalence `rank_le_iff_exists_mul` (`M.rank ≤ r ↔ M = A * B`)
     and the spectral discrepancy bound `approxRank_generalized_discrepancy_lb` via orthogonalized
     Gram diagonalization (`IsHermitian.spectral_theorem`).
   - Derives the unconditional Pattern Matrix lifting bounds (`Theorem 4.7` & `Theorem 4.8`):
     deterministic partition number (`sherstov_patternMatrix_monoRectPartition_lb`), deterministic
     communication (`sherstov_patternMatrix_detComm_lb`), approximate rank
     (`sherstov_patternMatrix_approxRank_lb`, `sherstov_patternMatrix_approxRank_oneThird_lb`),
     and `1/3`-error public-coin randomized communication
     (`sherstov_patternMatrix_randComm_oneThird_lb`).

3. **Private-Coin `PP^{cc}`, Sign-Rank, Forster Balancing, & Smooth Threshold Lifting (`Section 3`):**
   - Defines private-coin `PP^{cc}` protocols `PrivRandProtocol` / `PrivComputesPP` and sign-rank
     `HasSignRankLe`, proving Paturi–Simon `HasSignRankLe (sgnFnMatrix F) (2 ^ P.cost)`.
   - Proves Forster's isotropic subspace balancing theorem `forster_subspace_balancing` via
     max-density minimal-dimension reduction, inductive compactness with Schur-complement /
     projection determinant control, and smooth rank-1 perturbation stationarity.
   - Derives `generalized_forster_signRank_lb` and Sherstov's smooth threshold-degree Pattern
     Matrix sign-rank and `PP^{cc}` lower bound (`sherstov_patternMatrix_smooth_signRank_and_pp_lb`).

4. **Concrete Unconditional Separations (`Section 4`):**
   - Specializes the lifting theorems to `OR_n` (`Ω(√n · log t)` randomized communication and
     `t^{Ω(√n)}` approximate rank), `AND_n`, and `PARITY_n` (`Ω(n · log t)` randomized
     communication and `Ω(n · log t)` private-coin `PP^{cc}` unconditionally).

## Honest Scope Notes

- All theorems in this module are proved unconditionally under `[propext, Classical.choice, Quot.sound]`.
- The `PP^{cc}` lower bound targets private-coin protocols (`PrivRandProtocol`) with strict
  majority advantage (`> 1/2`), matching the Paturi–Simon sign-rank characterization; unrestricted
  public-coin `1/2 + ε` guessing has `O(1)` cost and is not the `PP^{cc}` model here.
- Smooth threshold-degree lifting (`sherstov_patternMatrix_smooth_signRank_and_pp_lb`) takes
  explicit dual smoothness parameters `(η, ρ)` (`η / 2^n ≤ |ψ z|` outside `Z_bad` of size
  `≤ ρ * 2^n`). For `PARITY_n`, `parityDual` satisfies `η = 1, ρ = 0` (`Z_bad = ∅`), giving an
  unconditional `t^{n / 2}` sign-rank and `(n / 2) * log₂ t` `PP^{cc}` lower bound; smoothness
  conversion for `OR_n` / `AND_n` via linear-programming duality is noted without extra assertions.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace PNP.SherstovDiscrepancyAndCommLB

open scoped BigOperators Matrix InnerProductSpace
open Filter Topology Unitary
open PNP.SherstovApproxDegreeDualCore
open PNP.SherstovPatternMatrixSpectrumCore
open PNP.DeterministicQueryLiftingCore (DetCommProtocol MonoRect MonoRectPartition
  detComm_to_rectPartition detComm_to_rectPartition_size)
open PNP.GoosPitassiCBSLiftingEngine (RandProtocol)

/-- Rewrite `(if P then a else b) = a` from `h : P` cleanly. -/
private theorem ite_eq_left' {α : Type*} {P : Prop} [Decidable P] (a b : α) (h : P) :
    (if P then a else b) = a := by
  split_ifs
  rfl

/-- Rewrite `(if P then a else b) = b` from `h : ¬P` cleanly. -/
private theorem ite_eq_right' {α : Type*} {P : Prop} [Decidable P] (a b : α) (h : ¬P) :
    (if P then a else b) = b := by
  split_ifs
  rfl

/-- Split a sum over `X × Y` across the monochromatic rectangles of a `MonoRectPartition`. -/
private theorem monoRectPartition_sum_split {X Y α : Type} [Fintype X] [Fintype Y]
    {F : X → Y → α} (P : MonoRectPartition F) (g : X → Y → α → ℝ) :
    (∑ x : X, ∑ y : Y, g x y (F x y)) =
      ∑ i : Fin P.parts.length,
        ∑ x ∈ Finset.univ.filter (fun x : X => (P.parts[i.val]'i.isLt).A x = true),
          ∑ y ∈ Finset.univ.filter (fun y : Y => (P.parts[i.val]'i.isLt).B y = true),
            g x y (P.parts[i.val]'i.isLt).val := by
  classical
  have huniq : ∀ x : X, ∀ y : Y,
      ∃! i : Fin P.parts.length, (P.parts[i.val]'i.isLt).mem x y = true := by
    intro x y
    obtain ⟨rc, hrc, hmem⟩ := P.covers x y
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hrc
    refine ⟨⟨i, hi⟩, hmem, ?_⟩
    intro j hj
    by_contra hne
    have hval : i ≠ j.val := fun h => hne (Fin.ext h.symm)
    exact P.disjoint i j.val hi j.isLt hval x y ⟨hmem, hj⟩
  let idx : X → Y → Fin P.parts.length := fun x y => Classical.choose (huniq x y)
  have hidx_mem : ∀ x y, (P.parts[(idx x y).val]'(idx x y).isLt).mem x y = true := fun x y =>
    (Classical.choose_spec (huniq x y)).1
  have hidx_uniq : ∀ x y (i : Fin P.parts.length),
      (P.parts[i.val]'i.isLt).mem x y = true → i = idx x y := fun x y i hi =>
    (Classical.choose_spec (huniq x y)).2 i hi
  have hpt : ∀ x : X, ∀ y : Y,
      g x y (F x y) = ∑ i : Fin P.parts.length,
        if (P.parts[i.val]'i.isLt).mem x y = true then
          g x y (P.parts[i.val]'i.isLt).val
        else 0 := by
    intro x y
    rw [Finset.sum_eq_single (idx x y)]
    · have hmon := P.monochromatic _ (List.getElem_mem _) x y (hidx_mem x y)
      rw [ite_eq_left' _ _ (hidx_mem x y), hmon]
    · intro i _ hne
      exact ite_eq_right' _ _ (fun h => hne (hidx_uniq x y i h))
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  calc
    ∑ x : X, ∑ y : Y, g x y (F x y)
      = ∑ x : X, ∑ y : Y, ∑ i : Fin P.parts.length,
          if (P.parts[i.val]'i.isLt).mem x y = true then
            g x y (P.parts[i.val]'i.isLt).val
          else 0 := Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hpt x y
    _ = ∑ x : X, ∑ i : Fin P.parts.length, ∑ y : Y,
          if (P.parts[i.val]'i.isLt).mem x y = true then
            g x y (P.parts[i.val]'i.isLt).val
          else 0 := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i : Fin P.parts.length, ∑ x : X, ∑ y : Y,
          if (P.parts[i.val]'i.isLt).mem x y = true then
            g x y (P.parts[i.val]'i.isLt).val
          else 0 := Finset.sum_comm
    _ = ∑ i : Fin P.parts.length,
          ∑ x ∈ Finset.univ.filter (fun x : X => (P.parts[i.val]'i.isLt).A x = true),
            ∑ y ∈ Finset.univ.filter (fun y : Y => (P.parts[i.val]'i.isLt).B y = true),
              g x y (P.parts[i.val]'i.isLt).val := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hfx : (∑ x : X, ∑ y : Y,
            if (P.parts[i.val]'i.isLt).mem x y = true then
              g x y (P.parts[i.val]'i.isLt).val
            else 0) =
            ∑ x : X, if (P.parts[i.val]'i.isLt).A x = true then
              ∑ y ∈ Finset.univ.filter (fun y : Y => (P.parts[i.val]'i.isLt).B y = true),
                g x y (P.parts[i.val]'i.isLt).val
            else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : (P.parts[i.val]'i.isLt).A x = true
          · simp only [hx, ↓reduceIte, MonoRect.mem, Bool.true_and]
            rw [Finset.sum_filter]
          · simp only [hx, ↓reduceIte, MonoRect.mem, Bool.false_and, Bool.false_eq_true]
            exact Finset.sum_eq_zero fun _ _ => rfl
        rw [hfx, ← Finset.sum_filter]

/-- Agreement between `GoosPitassiCBSLiftingEngine.sgn` and `SherstovApproxDegreeDualCore.sgn`. -/
@[simp]
theorem gpSgn_eq_sgn (b : Bool) : PNP.GoosPitassiCBSLiftingEngine.sgn b = sgn b := by
  cases b <;> rfl

/-- Squaring `sgn b` yields `1`. -/
@[simp]
theorem sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by
  cases b <;> norm_num [sgn]

/-- `|sgn b| = 1`. -/
@[simp]
theorem abs_sgn_eq_one (b : Bool) : |sgn b| = 1 := by
  cases b <;> norm_num [sgn]

/-! ## Section 1: Generalized Discrepancy, Partitions, & 55-Fold Amplification -/

/-- **Weighted Discrepancy Rectangle Correlation (`corr_le_weighted`):**
If every combinatorial rectangle `A × B` has `|∑_{A × B} Ψ| ≤ D`, then every deterministic protocol
`P` satisfies `|∑_{A × B} Ψ(a, b) · (-1)^{P(a, b)}| ≤ 2^{cost(P)} · D` on every rectangle. -/
theorem corr_le_weighted {X Y : Type} (Ψ : X → Y → ℝ) (D : ℝ)
    (hD : ∀ (A : Finset X) (B : Finset Y), |∑ a ∈ A, ∑ b ∈ B, Ψ a b| ≤ D) :
    ∀ (P : DetCommProtocol X Y Bool) (A : Finset X) (B : Finset Y),
      |∑ a ∈ A, ∑ b ∈ B, Ψ a b * sgn (P.eval a b)| ≤ (2 : ℝ) ^ P.ccCost * D := by
  classical
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD ∅ ∅)
  intro P
  induction P with
  | leaf out =>
      intro A B
      have hrw : (∑ a ∈ A, ∑ b ∈ B, Ψ a b * sgn ((DetCommProtocol.leaf out).eval a b)) =
          sgn out * ∑ a ∈ A, ∑ b ∈ B, Ψ a b := by
        simp only [DetCommProtocol.eval, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        ring
      rw [hrw, abs_mul, abs_sgn_eq_one, one_mul, DetCommProtocol.ccCost, pow_zero, one_mul]
      exact hD A B
  | alice f l r ihl ihr =>
      intro A B
      have hsplit := Finset.sum_filter_add_sum_filter_not A (fun a => f a = true)
        (fun a => ∑ b ∈ B, Ψ a b * sgn ((DetCommProtocol.alice f l r).eval a b))
      have h1 : (∑ a ∈ A.filter (fun a => f a = true),
          ∑ b ∈ B, Ψ a b * sgn ((DetCommProtocol.alice f l r).eval a b)) =
          ∑ a ∈ A.filter (fun a => f a = true), ∑ b ∈ B, Ψ a b * sgn (r.eval a b) :=
        Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b _ => by
          simp [DetCommProtocol.eval, (Finset.mem_filter.mp ha).2]
      have h2 : (∑ a ∈ A.filter (fun a => ¬ f a = true),
          ∑ b ∈ B, Ψ a b * sgn ((DetCommProtocol.alice f l r).eval a b)) =
          ∑ a ∈ A.filter (fun a => ¬ f a = true), ∑ b ∈ B, Ψ a b * sgn (l.eval a b) :=
        Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b _ => by
          simp [DetCommProtocol.eval, (Finset.mem_filter.mp ha).2]
      rw [← hsplit, h1, h2]
      have hr := ihr (A.filter (fun a => f a = true)) B
      have hl := ihl (A.filter (fun a => ¬ f a = true)) B
      have hpr : (2 : ℝ) ^ r.ccCost ≤ 2 ^ max l.ccCost r.ccCost :=
        pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
      have hpl : (2 : ℝ) ^ l.ccCost ≤ 2 ^ max l.ccCost r.ccCost :=
        pow_le_pow_right₀ (by norm_num) (le_max_left _ _)
      have hadd := (abs_add_le _ _).trans (add_le_add hr hl)
      have hmul : (2 : ℝ) ^ r.ccCost * D + (2 : ℝ) ^ l.ccCost * D ≤
          (2 : ℝ) ^ (DetCommProtocol.alice f l r).ccCost * D := by
        have h1 := add_le_add (mul_le_mul_of_nonneg_right hpr hD0) (mul_le_mul_of_nonneg_right hpl hD0)
        exact h1.trans_eq (by simp only [DetCommProtocol.ccCost, pow_succ]; ring)
      exact hadd.trans hmul
  | bob g l r ihl ihr =>
      intro A B
      have hrow : ∀ a ∈ A, (∑ b ∈ B, Ψ a b * sgn ((DetCommProtocol.bob g l r).eval a b)) =
          ∑ b ∈ B.filter (fun b => g b = true), Ψ a b * sgn (r.eval a b) +
          ∑ b ∈ B.filter (fun b => ¬ g b = true), Ψ a b * sgn (l.eval a b) := by
        intro a _
        rw [← Finset.sum_filter_add_sum_filter_not B (fun b => g b = true)]
        congr 1 <;> refine Finset.sum_congr rfl fun b hb => by
          simp [DetCommProtocol.eval, (Finset.mem_filter.mp hb).2]
      rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib]
      have hr := ihr A (B.filter (fun b => g b = true))
      have hl := ihl A (B.filter (fun b => ¬ g b = true))
      have hpr : (2 : ℝ) ^ r.ccCost ≤ 2 ^ max l.ccCost r.ccCost :=
        pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
      have hpl : (2 : ℝ) ^ l.ccCost ≤ 2 ^ max l.ccCost r.ccCost :=
        pow_le_pow_right₀ (by norm_num) (le_max_left _ _)
      have hadd := (abs_add_le _ _).trans (add_le_add hr hl)
      have hmul : (2 : ℝ) ^ r.ccCost * D + (2 : ℝ) ^ l.ccCost * D ≤
          (2 : ℝ) ^ (DetCommProtocol.bob g l r).ccCost * D := by
        have h1 := add_le_add (mul_le_mul_of_nonneg_right hpr hD0) (mul_le_mul_of_nonneg_right hpl hD0)
        exact h1.trans_eq (by simp only [DetCommProtocol.ccCost, pow_succ]; ring)
      exact hadd.trans hmul

/-- **Monochromatic Partition Generalized Correlation Bound:**
Any `MonoRectPartition F` of size `P.size` satisfies `|∑_{x, y} Ψ(x, y) · (-1)^{F(x, y)}| ≤ P.size · D`. -/
theorem monoRectPartition_weighted_corr_le {X Y : Type} [Fintype X] [Fintype Y]
    {F : X → Y → Bool} (P : MonoRectPartition F) (Ψ : X → Y → ℝ) (D : ℝ)
    (hD : ∀ (A : Finset X) (B : Finset Y), |∑ a ∈ A, ∑ b ∈ B, Ψ a b| ≤ D) :
    |∑ x : X, ∑ y : Y, Ψ x y * sgn (F x y)| ≤ (P.size : ℝ) * D := by
  classical
  have hdecomp := monoRectPartition_sum_split P (fun x y out => Ψ x y * sgn out)
  rw [hdecomp]
  calc
    |∑ i : Fin P.parts.length,
        ∑ x ∈ Finset.univ.filter (fun x : X => (P.parts[i.val]'i.isLt).A x = true),
          ∑ y ∈ Finset.univ.filter (fun y : Y => (P.parts[i.val]'i.isLt).B y = true),
            Ψ x y * sgn (P.parts[i.val]'i.isLt).val|
      ≤ ∑ i : Fin P.parts.length,
          |∑ x ∈ Finset.univ.filter (fun x : X => (P.parts[i.val]'i.isLt).A x = true),
            ∑ y ∈ Finset.univ.filter (fun y : Y => (P.parts[i.val]'i.isLt).B y = true),
              Ψ x y * sgn (P.parts[i.val]'i.isLt).val| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin P.parts.length, D := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hfac : (∑ x ∈ Finset.univ.filter (fun x : X => (P.parts[i.val]'i.isLt).A x = true),
            ∑ y ∈ Finset.univ.filter (fun y : Y => (P.parts[i.val]'i.isLt).B y = true),
              Ψ x y * sgn (P.parts[i.val]'i.isLt).val) =
            sgn (P.parts[i.val]'i.isLt).val *
              ∑ x ∈ Finset.univ.filter (fun x : X => (P.parts[i.val]'i.isLt).A x = true),
                ∑ y ∈ Finset.univ.filter (fun y : Y => (P.parts[i.val]'i.isLt).B y = true), Ψ x y := by
          simp_rw [Finset.mul_sum, mul_comm (sgn (P.parts[i.val]'i.isLt).val)]
        rw [hfac, abs_mul, abs_sgn_eq_one, one_mul]
        exact hD _ _
    _ = (P.size : ℝ) * D := by
        simp [MonoRectPartition.size, Finset.sum_const, nsmul_eq_mul]

/-- **Generalized Discrepancy Method for Public-Coin Randomized Protocols:**
For any weight matrix `Ψ` with rectangle discrepancy `≤ D` and `∑_{x,y} |Ψ(x,y)| ≤ L1`,
if `corr ≤ ∑_{x,y} Ψ(x,y) · (-1)^{F(x,y)}` and `P` computes `F` with error `≤ ε`, then
`corr - 2 · ε · L1 ≤ 2^{P.cost} · D`. -/
theorem randComm_generalized_discrepancy_lb {X Y : Type} [Fintype X] [Fintype Y]
    (F : X → Y → Bool) (Ψ : X → Y → ℝ) (D L1 corr ε : ℝ)
    (hD : ∀ (A : Finset X) (B : Finset Y), |∑ a ∈ A, ∑ b ∈ B, Ψ a b| ≤ D)
    (hL1 : (∑ x : X, ∑ y : Y, |Ψ x y|) ≤ L1)
    (hcorr : corr ≤ ∑ x : X, ∑ y : Y, Ψ x y * sgn (F x y))
    (P : RandProtocol X Y Bool) (hε : 0 ≤ ε)
    (hP : P.ErrLe (fun x y v => v = F x y) ε) :
    corr - 2 * ε * L1 ≤ (2 : ℝ) ^ P.cost * D := by
  classical
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD ∅ ∅)
  have hN_pos : (0 : ℝ) < Fintype.card P.Seed := Nat.cast_pos.mpr Fintype.card_pos
  have hseed_ub : (∑ r : P.Seed, ∑ x : X, ∑ y : Y, Ψ x y * sgn ((P.run r).eval x y)) ≤
      (Fintype.card P.Seed : ℝ) * ((2 : ℝ) ^ P.cost * D) := by
    calc
      ∑ r : P.Seed, ∑ x : X, ∑ y : Y, Ψ x y * sgn ((P.run r).eval x y)
        ≤ ∑ _r : P.Seed, (2 : ℝ) ^ P.cost * D := by
          refine Finset.sum_le_sum fun r _ => ?_
          have hcr := corr_le_weighted Ψ D hD (P.run r) Finset.univ Finset.univ
          have hp : (2 : ℝ) ^ (P.run r).ccCost ≤ (2 : ℝ) ^ P.cost :=
            pow_le_pow_right₀ (by norm_num) (P.ccCost_le_cost r)
          exact (le_abs_self _).trans (hcr.trans (mul_le_mul_of_nonneg_right hp hD0))
      _ = (Fintype.card P.Seed : ℝ) * ((2 : ℝ) ^ P.cost * D) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hdiff_pt : ∀ (x : X) (y : Y) (r : P.Seed),
      Ψ x y * sgn (F x y) - Ψ x y * sgn ((P.run r).eval x y) ≤
        2 * |Ψ x y| * (if ¬ (P.run r).eval x y = F x y then (1 : ℝ) else 0) := by
    intro x y r
    by_cases heq : (P.run r).eval x y = F x y
    · simp only [heq, not_true_eq_false, ↓reduceIte, mul_zero, sub_self, le_refl]
    · simp only [heq, not_false_eq_true, ↓reduceIte, mul_one]
      have hsub : Ψ x y * sgn (F x y) - Ψ x y * sgn ((P.run r).eval x y) =
          Ψ x y * (sgn (F x y) - sgn ((P.run r).eval x y)) := by ring
      rw [hsub]
      calc
        Ψ x y * (sgn (F x y) - sgn ((P.run r).eval x y))
          ≤ |Ψ x y * (sgn (F x y) - sgn ((P.run r).eval x y))| := le_abs_self _
        _ = |Ψ x y| * |sgn (F x y) - sgn ((P.run r).eval x y)| := abs_mul _ _
        _ ≤ |Ψ x y| * (|sgn (F x y)| + |sgn ((P.run r).eval x y)|) :=
            mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)
        _ = 2 * |Ψ x y| := by rw [abs_sgn_eq_one, abs_sgn_eq_one]; ring
  have hdiff_sum : (Fintype.card P.Seed : ℝ) * (∑ x : X, ∑ y : Y, Ψ x y * sgn (F x y)) -
      (∑ r : P.Seed, ∑ x : X, ∑ y : Y, Ψ x y * sgn ((P.run r).eval x y)) ≤
        (Fintype.card P.Seed : ℝ) * (2 * ε * L1) := by
    have hlhs : (Fintype.card P.Seed : ℝ) * (∑ x : X, ∑ y : Y, Ψ x y * sgn (F x y)) -
        (∑ r : P.Seed, ∑ x : X, ∑ y : Y, Ψ x y * sgn ((P.run r).eval x y)) =
        ∑ x : X, ∑ y : Y, ∑ r : P.Seed,
          (Ψ x y * sgn (F x y) - Ψ x y * sgn ((P.run r).eval x y)) := by
      have h1 : (Fintype.card P.Seed : ℝ) * (∑ x : X, ∑ y : Y, Ψ x y * sgn (F x y)) =
          ∑ x : X, ∑ y : Y, ∑ _r : P.Seed, Ψ x y * sgn (F x y) := by
        simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
      have h2 : (∑ r : P.Seed, ∑ x : X, ∑ y : Y, Ψ x y * sgn ((P.run r).eval x y)) =
          ∑ x : X, ∑ y : Y, ∑ r : P.Seed, Ψ x y * sgn ((P.run r).eval x y) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      rw [h1, h2]
      simp_rw [← Finset.sum_sub_distrib]
    rw [hlhs]
    calc
      ∑ x : X, ∑ y : Y, ∑ r : P.Seed,
          (Ψ x y * sgn (F x y) - Ψ x y * sgn ((P.run r).eval x y))
        ≤ ∑ x : X, ∑ y : Y, ∑ r : P.Seed,
            2 * |Ψ x y| * (if ¬ (P.run r).eval x y = F x y then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
            Finset.sum_le_sum fun r _ => hdiff_pt x y r
      _ = ∑ x : X, ∑ y : Y,
            2 * |Ψ x y| * (P.count (fun v => ¬ v = F x y) x y : ℝ) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.mul_sum]
          congr 1
          dsimp only [RandProtocol.count]
          push_cast
          rfl
      _ ≤ ∑ x : X, ∑ y : Y, 2 * |Ψ x y| * (ε * Fintype.card P.Seed) := by
          refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
          exact mul_le_mul_of_nonneg_left (hP x y) (by positivity)
      _ = (Fintype.card P.Seed : ℝ) * (2 * ε * ∑ x : X, ∑ y : Y, |Ψ x y|) := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
          ring
      _ ≤ (Fintype.card P.Seed : ℝ) * (2 * ε * L1) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL1 (by positivity))
            (le_of_lt hN_pos)
  have hscaled : (Fintype.card P.Seed : ℝ) * (corr - 2 * ε * L1) ≤
      (Fintype.card P.Seed : ℝ) * ((2 : ℝ) ^ P.cost * D) := by
    have hc := mul_le_mul_of_nonneg_left hcorr (le_of_lt hN_pos)
    linarith
  exact le_of_mul_le_mul_left hscaled hN_pos

/-- Sequential composition `protoBind P k` runs `P` first and feeds its output `a` to `k a`. -/
def protoBind {X Y A B : Type} :
    DetCommProtocol X Y A → (A → DetCommProtocol X Y B) → DetCommProtocol X Y B
  | .leaf a, k => k a
  | .alice f l r, k => .alice f (protoBind l k) (protoBind r k)
  | .bob g l r, k => .bob g (protoBind l k) (protoBind r k)

/-- Semantics of `protoBind`: `(protoBind P k).eval x y = (k (P.eval x y)).eval x y`. -/
@[simp]
theorem protoBind_eval {X Y A B : Type} (P : DetCommProtocol X Y A)
    (k : A → DetCommProtocol X Y B) (x : X) (y : Y) :
    (protoBind P k).eval x y = (k (P.eval x y)).eval x y := by
  induction P with
  | leaf a => rfl
  | alice f l r ihl ihr =>
      dsimp only [protoBind, DetCommProtocol.eval]
      cases f x <;> simp [ihl, ihr]
  | bob g l r ihl ihr =>
      dsimp only [protoBind, DetCommProtocol.eval]
      cases g y <;> simp [ihl, ihr]

/-- Communication cost of `protoBind`: if every continuation `k a` has cost `≤ C`, then
`(protoBind P k).ccCost ≤ P.ccCost + C`. -/
theorem protoBind_ccCost_le {X Y A B : Type} (P : DetCommProtocol X Y A)
    (k : A → DetCommProtocol X Y B) {C : ℕ} (hC : ∀ a, (k a).ccCost ≤ C) :
    (protoBind P k).ccCost ≤ P.ccCost + C := by
  induction P with
  | leaf a => exact (hC a).trans (Nat.le_add_left C 0)
  | alice f l r ihl ihr =>
      dsimp only [protoBind, DetCommProtocol.ccCost]
      have hmax : max (protoBind l k).ccCost (protoBind r k).ccCost ≤ max l.ccCost r.ccCost + C :=
        max_le (ihl.trans (Nat.add_le_add_right (le_max_left _ _) C))
          (ihr.trans (Nat.add_le_add_right (le_max_right _ _) C))
      omega
  | bob g l r ihl ihr =>
      dsimp only [protoBind, DetCommProtocol.ccCost]
      have hmax : max (protoBind l k).ccCost (protoBind r k).ccCost ≤ max l.ccCost r.ccCost + C :=
        max_le (ihl.trans (Nat.add_le_add_right (le_max_left _ _) C))
          (ihr.trans (Nat.add_le_add_right (le_max_right _ _) C))
      omega

/-- Sequentially run a list of Boolean deterministic protocols and aggregate their outputs. -/
def protoSeqList {X Y O : Type} :
    List (DetCommProtocol X Y Bool) → (List Bool → O) → DetCommProtocol X Y O
  | [], k => .leaf (k [])
  | P :: Ps, k => protoBind P (fun b => protoSeqList Ps (fun bs => k (b :: bs)))

/-- Evaluation of `protoSeqList L k` equals `k (L.map (fun P => P.eval x y))`. -/
theorem protoSeqList_eval {X Y O : Type} :
    ∀ (L : List (DetCommProtocol X Y Bool)) (k : List Bool → O) (x : X) (y : Y),
      (protoSeqList L k).eval x y = k (L.map (fun P => P.eval x y))
  | [], k, _, _ => rfl
  | P :: Ps, k, x, y => by
      simp only [protoSeqList, protoBind_eval, List.map_cons]
      exact protoSeqList_eval Ps (fun bs => k (P.eval x y :: bs)) x y

/-- Communication cost of `protoSeqList` is bounded by the sum of protocol costs. -/
theorem protoSeqList_ccCost_le {X Y O : Type} :
    ∀ (L : List (DetCommProtocol X Y Bool)) (k : List Bool → O),
      (protoSeqList L k).ccCost ≤ (L.map DetCommProtocol.ccCost).sum
  | [], _ => Nat.le_refl 0
  | P :: Ps, k => by
      dsimp only [protoSeqList, List.map_cons, List.sum_cons]
      exact (protoBind_ccCost_le P _ (fun b => protoSeqList_ccCost_le Ps (fun bs => k (b :: bs)))).trans
        (Nat.le_refl _)

/-- Count `true` entries in a `List Bool`. -/
def countTrueList : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + countTrueList bs

/-- Relation between `countTrueList (List.ofFn b)` and finite sum of indicators. -/
theorem countTrueList_ofFn :
    ∀ {k : ℕ} (b : Fin k → Bool),
      countTrueList (List.ofFn b) = ∑ i : Fin k, if b i then 1 else 0
  | 0, _ => rfl
  | k + 1, b => by
      rw [List.ofFn_succ, countTrueList, Fin.sum_univ_succ, countTrueList_ofFn]

/-- Coordinate extraction equivalence separating index `i` from `k ≠ i` in `Fin m → α`. -/
private def piSplitAtEquiv {m : ℕ} {α : Type*} (i : Fin m) :
    (Fin m → α) ≃ α × ({k : Fin m // k ≠ i} → α) where
  toFun s := (s i, fun k => s k.1)
  invFun p k := if hk : k = i then p.1 else p.2 ⟨k, hk⟩
  left_inv s := funext fun k => by
    dsimp only
    split_ifs with hk
    · subst hk; rfl
    · rfl
  right_inv p := Prod.ext
    (by dsimp only; split_ifs with hk <;> first | rfl | exact absurd rfl hk)
    (funext fun k => by dsimp only; split_ifs with hk <;> first | rfl | exact absurd hk k.2)

/-- 55-fold independent majority amplification of a Boolean public-coin protocol `P`. -/
def maj55 {X Y : Type} (P : RandProtocol X Y Bool) : RandProtocol X Y Bool where
  Seed := Fin 55 → P.Seed
  run s := protoSeqList (List.ofFn fun i : Fin 55 => P.run (s i))
    (fun bs => decide (28 ≤ countTrueList bs))

/-- The worst-case cost of `maj55 P` is at most `55 * P.cost`. -/
theorem maj55_cost_le {X Y : Type} (P : RandProtocol X Y Bool) :
    (maj55 P).cost ≤ 55 * P.cost := by
  dsimp only [RandProtocol.cost, maj55]
  refine Finset.sup_le fun s _ => ?_
  have h1 := protoSeqList_ccCost_le (List.ofFn fun i : Fin 55 => P.run (s i))
    (fun bs => decide (28 ≤ countTrueList bs))
  have hmap : (List.map DetCommProtocol.ccCost (List.ofFn fun i : Fin 55 => P.run (s i))).sum =
      ∑ i : Fin 55, (P.run (s i)).ccCost := by
    rw [List.map_ofFn, List.sum_ofFn]
    rfl
  have hsum : (∑ i : Fin 55, (P.run (s i)).ccCost) ≤ 55 * P.cost := by
    calc
      ∑ i : Fin 55, (P.run (s i)).ccCost ≤ ∑ _i : Fin 55, P.cost :=
        Finset.sum_le_sum fun i _ => P.ccCost_le_cost (s i)
      _ = 55 * P.cost := by simp [Finset.sum_const]
  exact h1.trans (hmap ▸ hsum)

/-- Count bound for a 55-bit majority failure: if `majority` of `b : Fin 55 → Bool` disagrees
with `target`, then at least `28` coordinates disagree with `target`. -/
private theorem maj55_bad_count (b : Fin 55 → Bool) (target : Bool)
    (hbad : ¬ decide (28 ≤ countTrueList (List.ofFn b)) = target) :
    (28 : ℕ) ≤ ∑ i : Fin 55, if b i = target then (0 : ℕ) else 1 := by
  rw [countTrueList_ofFn] at hbad
  have hsum : (∑ i : Fin 55, if b i = true then 1 else 0) +
      (∑ i : Fin 55, if b i = false then 1 else 0) = 55 := by
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ i : Fin 55, (if b i = true then 1 else 0) + (if b i = false then 1 else 0) = 1 :=
      fun i => by cases b i <;> rfl
    simp [h1]
  cases target
  · have hcT : 28 ≤ ∑ i : Fin 55, if b i = true then 1 else 0 := by
      by_contra hlt; exact hbad (by rw [decide_eq_false hlt])
    have heq : (∑ i : Fin 55, if b i = false then 0 else 1) =
        ∑ i : Fin 55, if b i = true then 1 else 0 :=
      Finset.sum_congr rfl fun i _ => by cases b i <;> rfl
    omega
  · have hcT : (∑ i : Fin 55, if b i = true then 1 else 0) < 28 := by
      by_contra hge; exact hbad (by rw [decide_eq_true (Nat.not_lt.mp hge)])
    have heq : (∑ i : Fin 55, if b i = true then 0 else 1) =
        ∑ i : Fin 55, if b i = false then 1 else 0 :=
      Finset.sum_congr rfl fun i _ => by cases b i <;> rfl
    omega

/-- **Chebyshev 55-Fold Majority Amplification (`randProtocol_majority_amp`):**
If `P` errs with probability at most `1/3` on every input `(x, y)`, then `maj55 P` has cost
at most `55 * P.cost` and error at most `2/15` on every input `(x, y)`. -/
theorem randProtocol_majority_amp {X Y : Type} (F : X → Y → Bool) (P : RandProtocol X Y Bool)
    (hP : P.ErrLe (fun x y v => v = F x y) (1 / 3)) :
    (maj55 P).cost ≤ 55 * P.cost ∧ (maj55 P).ErrLe (fun x y v => v = F x y) (2 / 15) := by
  refine ⟨maj55_cost_le P, fun x y => ?_⟩
  let w : P.Seed → ℝ := fun r => if (P.run r).eval x y = F x y then 0 else 1
  have hw01 : ∀ r, w r = 0 ∨ w r = 1 := fun r => by dsimp only [w]; split_ifs <;> simp
  have hwsq : ∀ r, w r ^ 2 = w r := fun r => by rcases hw01 r with h | h <;> simp [h]
  let N : ℝ := (Fintype.card P.Seed : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hN_ne : N ≠ 0 := ne_of_gt hN_pos
  let S : ℝ := ∑ r : P.Seed, w r
  have hS_eq_count : S = (P.count (fun v => ¬ v = F x y) x y : ℝ) := by
    dsimp only [S, RandProtocol.count, w]
    push_cast
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> simp
  let e : ℝ := S / N
  have he0 : 0 ≤ e := div_nonneg (Finset.sum_nonneg fun r _ => by dsimp only [w]; split_ifs <;> norm_num)
    (le_of_lt hN_pos)
  have he13 : e ≤ 1 / 3 := by
    dsimp only [e]
    rw [div_le_iff₀ hN_pos, hS_eq_count]
    exact hP x y
  have hmean0 : (∑ r : P.Seed, (w r - e)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp only [S, e, N]
    field_simp [hN_ne]
    ring
  have hvar_single : (∑ r : P.Seed, (w r - e) ^ 2) = N * e * (1 - e) := by
    have hexp : (∑ r : P.Seed, (w r - e) ^ 2) = ∑ r : P.Seed, (w r - 2 * e * w r + e ^ 2) :=
      Finset.sum_congr rfl fun r _ => by rw [sub_sq, hwsq r]; ring
    rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hSN : S = N * e := by dsimp only [e]; field_simp [hN_ne]
    change S - 2 * e * S + N * e ^ 2 = N * e * (1 - e)
    rw [hSN]
    ring
  have he_prod_le : e * (1 - e) ≤ 2 / 9 := by
    have hp : 0 ≤ (1 / 3 - e) * (2 / 3 - e) := mul_nonneg (by linarith) (by linarith)
    linarith
  let N55 : ℝ := (Fintype.card (Fin 55 → P.Seed) : ℝ)
  have hcard55 : ∀ i : Fin 55,
      N55 = N * (Fintype.card ({k : Fin 55 // k ≠ i} → P.Seed) : ℝ) := by
    intro i
    dsimp only [N55, N]
    rw [Fintype.card_congr (piSplitAtEquiv (α := P.Seed) i), Fintype.card_prod]
    push_cast
    rfl
  let Yf : Fin 55 → (Fin 55 → P.Seed) → ℝ := fun i s => w (s i) - e
  have hdiag : ∀ i : Fin 55, (∑ s : Fin 55 → P.Seed, Yf i s * Yf i s) ≤ N55 * (2 / 9) := by
    intro i
    have heqv := Fintype.sum_equiv (piSplitAtEquiv (α := P.Seed) i)
      (fun s => Yf i s * Yf i s)
      (fun p : P.Seed × ({k : Fin 55 // k ≠ i} → P.Seed) => (w p.1 - e) ^ 2)
      (fun s => by change (w (s i) - e) * (w (s i) - e) = (w (s i) - e) ^ 2; ring)
    rw [heqv, Fintype.sum_prod_type]
    dsimp only
    simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum, hvar_single, hcard55 i]
    have heq : (Fintype.card ({k : Fin 55 // k ≠ i} → P.Seed) : ℝ) * (N * e * (1 - e)) =
        (N * (Fintype.card ({k : Fin 55 // k ≠ i} → P.Seed) : ℝ)) * (e * (1 - e)) := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left he_prod_le (by positivity)
  have hoff : ∀ i j : Fin 55, i ≠ j → (∑ s : Fin 55 → P.Seed, Yf i s * Yf j s) = 0 := by
    intro i j hij
    have hjne : j ≠ i := hij.symm
    have heqv := Fintype.sum_equiv (piSplitAtEquiv (α := P.Seed) i)
      (fun s => Yf i s * Yf j s)
      (fun p : P.Seed × ({k : Fin 55 // k ≠ i} → P.Seed) =>
        (w p.1 - e) * (w (p.2 ⟨j, hjne⟩) - e))
      (fun _ => rfl)
    rw [heqv, Fintype.sum_prod_type]
    dsimp only
    have hsplit : (∑ x_1 : P.Seed, ∑ x_2 : {k : Fin 55 // k ≠ i} → P.Seed,
        (w x_1 - e) * (w (x_2 ⟨j, hjne⟩) - e)) =
        (∑ x_1 : P.Seed, (w x_1 - e)) *
          (∑ x_2 : {k : Fin 55 // k ≠ i} → P.Seed, (w (x_2 ⟨j, hjne⟩) - e)) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hsplit, hmean0, zero_mul]
  have hvar_sum : (∑ s : Fin 55 → P.Seed, (∑ i : Fin 55, Yf i s) ^ 2) ≤ N55 * (110 / 9) := by
    have hsq : ∀ s : Fin 55 → P.Seed,
        (∑ i : Fin 55, Yf i s) ^ 2 = ∑ i : Fin 55, ∑ j : Fin 55, Yf i s * Yf j s := by
      intro s; rw [sq, Finset.sum_mul_sum]
    simp_rw [hsq]
    rw [Finset.sum_comm]
    have hsw : (∑ i : Fin 55, ∑ s : Fin 55 → P.Seed, ∑ j : Fin 55, Yf i s * Yf j s) =
        ∑ i : Fin 55, ∑ j : Fin 55, ∑ s : Fin 55 → P.Seed, Yf i s * Yf j s :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hsw]
    calc
      ∑ i : Fin 55, ∑ j : Fin 55, ∑ s : Fin 55 → P.Seed, Yf i s * Yf j s
        = ∑ i : Fin 55, ∑ s : Fin 55 → P.Seed, Yf i s * Yf i s := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single i]
          · intro j _ hj; exact hoff i j hj.symm
          · intro hi; exact absurd (Finset.mem_univ _) hi
      _ ≤ ∑ _i : Fin 55, N55 * (2 / 9) := Finset.sum_le_sum fun i _ => hdiag i
      _ = N55 * (110 / 9) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have herr_iff : ∀ s : Fin 55 → P.Seed,
      (¬ ((maj55 P).run s).eval x y = F x y) → 28 ≤ ∑ i : Fin 55, w (s i) := by
    intro s hbad
    dsimp only [maj55] at hbad
    rw [protoSeqList_eval, List.map_ofFn] at hbad
    have hbad' : ¬ decide (28 ≤ countTrueList (List.ofFn fun i : Fin 55 => (P.run (s i)).eval x y)) =
        F x y := hbad
    have hw_nat := maj55_bad_count (fun i => (P.run (s i)).eval x y) (F x y) hbad'
    have hw_real : (28 : ℝ) ≤
        ((∑ i : Fin 55, if (P.run (s i)).eval x y = F x y then (0 : ℕ) else 1 : ℕ) : ℝ) := by
      exact_mod_cast hw_nat
    refine hw_real.trans_eq ?_
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [w]
    split_ifs <;> simp
  have hterm_lb : ∀ s : Fin 55 → P.Seed,
      (if ¬ ((maj55 P).run s).eval x y = F x y then (841 / 9 : ℝ) else 0) ≤
        (∑ i : Fin 55, Yf i s) ^ 2 := by
    intro s
    by_cases hbad : ¬ ((maj55 P).run s).eval x y = F x y
    · rw [ite_eq_left' _ _ hbad]
      have h28 := herr_iff s hbad
      have hsum_e : (∑ i : Fin 55, e) ≤ 55 / 3 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        linarith
      have hdiff29 : (29 / 3 : ℝ) ≤ ∑ i : Fin 55, Yf i s := by
        have hrw : (∑ i : Fin 55, Yf i s) = (∑ i : Fin 55, w (s i)) - ∑ i : Fin 55, e := by
          dsimp only [Yf]
          rw [Finset.sum_sub_distrib]
        linarith
      nlinarith
    · rw [ite_eq_right' _ _ hbad]
      exact sq_nonneg _
  have hsum_lb : (841 / 9 : ℝ) * ((maj55 P).count (fun v => ¬ v = F x y) x y : ℝ) ≤
      N55 * (110 / 9) := by
    calc
      (841 / 9 : ℝ) * ((maj55 P).count (fun v => ¬ v = F x y) x y : ℝ)
        = ∑ s : Fin 55 → P.Seed,
            if ¬ ((maj55 P).run s).eval x y = F x y then (841 / 9 : ℝ) else 0 := by
          dsimp only [RandProtocol.count]
          push_cast
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          split_ifs <;> ring
      _ ≤ ∑ s : Fin 55 → P.Seed, (∑ i : Fin 55, Yf i s) ^ 2 :=
          Finset.sum_le_sum fun s _ => hterm_lb s
      _ ≤ N55 * (110 / 9) := hvar_sum
  change ((maj55 P).count (fun v => ¬ v = F x y) x y : ℝ) ≤ (2 / 15 : ℝ) * N55
  linarith

/-! ## Section 2: Matrix Rank, Approximate Rank, & Pattern Matrix Lifting Theorems -/

/-- Exact equivalence between `M.rank ≤ r` and existence of an `X × Fin r` by `Fin r × Y`
factorization `M = A * B`. -/
theorem rank_le_iff_exists_mul {X Y : Type} [Fintype X] [Fintype Y] (M : Matrix X Y ℝ) (r : ℕ) :
    M.rank ≤ r ↔ ∃ (A : Matrix X (Fin r) ℝ) (B : Matrix (Fin r) Y ℝ), M = A * B := by
  classical
  constructor
  · intro hr
    let S : Submodule ℝ (X → ℝ) := LinearMap.range M.mulVecLin
    have hfin : Module.finrank ℝ S = M.rank := by rw [Matrix.rank]
    let b := Module.finBasis ℝ S
    let A : Matrix X (Fin r) ℝ := fun x i =>
      if hi : i.val < Module.finrank ℝ S then (b ⟨i.val, hi⟩).1 x else 0
    have hcol_mem : ∀ y : Y, M.col y ∈ S := by
      intro y
      refine ⟨Pi.single y 1, ?_⟩
      ext x
      simp [Matrix.mulVec, Matrix.col_apply]
    let B : Matrix (Fin r) Y ℝ := fun i y =>
      if hi : i.val < Module.finrank ℝ S then b.repr ⟨M.col y, hcol_mem y⟩ ⟨i.val, hi⟩ else 0
    refine ⟨A, B, ?_⟩
    ext x y
    rw [Matrix.mul_apply]
    have hcol_eq : (∑ k : Fin (Module.finrank ℝ S),
        b.repr ⟨M.col y, hcol_mem y⟩ k • (b k).1) = M.col y := by
      have hsr := congrArg Subtype.val (b.sum_repr ⟨M.col y, hcol_mem y⟩)
      simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using hsr
    have hx_eval : (∑ k : Fin (Module.finrank ℝ S),
        (b k).1 x * b.repr ⟨M.col y, hcol_mem y⟩ k) = M x y := by
      have hx := congrFun hcol_eq x
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm, Matrix.col_apply] using hx
    rw [← hx_eval]
    have hsub : (∑ i : Fin r, A x i * B i y) =
        ∑ k : Fin (Module.finrank ℝ S), (b k).1 x * b.repr ⟨M.col y, hcol_mem y⟩ k := by
      have hkr : Module.finrank ℝ S ≤ r := hfin.trans_le hr
      have hsplit : (∑ i : Fin r, A x i * B i y) =
          ∑ i : Fin r, if hi : i.val < Module.finrank ℝ S then
            (b ⟨i.val, hi⟩).1 x * b.repr ⟨M.col y, hcol_mem y⟩ ⟨i.val, hi⟩ else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [A, B]
        split_ifs <;> simp
      rw [hsplit]
      let f : Fin r → ℝ := fun i => if hi : i.val < Module.finrank ℝ S then
        (b ⟨i.val, hi⟩).1 x * b.repr ⟨M.col y, hcol_mem y⟩ ⟨i.val, hi⟩ else 0
      change (∑ i : Fin r, f i) = _
      let hemb : Fin (Module.finrank ℝ S) ↪ Fin r := Fin.castLEEmb hkr
      have hrest : ∀ i ∈ (Finset.univ : Finset (Fin r)),
          i ∉ Finset.map hemb (Finset.univ : Finset (Fin (Module.finrank ℝ S))) → f i = 0 := by
        intro i _ hi
        have hge : Module.finrank ℝ S ≤ i.val := by
          by_contra hlt
          have hlt' : i.val < Module.finrank ℝ S := Nat.lt_of_not_ge hlt
          apply hi
          rw [Finset.mem_map]
          exact ⟨⟨i.val, hlt'⟩, Finset.mem_univ _, Fin.ext rfl⟩
        have hnot : ¬ i.val < Module.finrank ℝ S := Nat.not_lt.mpr hge
        dsimp only [f]
        split_ifs; rfl
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.map hemb Finset.univ)) hrest,
        Finset.sum_map]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk_lt : (hemb k).val < Module.finrank ℝ S := k.isLt
      dsimp only [f]
      split_ifs; rfl
    exact hsub.symm
  · rintro ⟨A, B, rfl⟩
    exact (Matrix.rank_mul_le_left A B).trans (by simpa using Matrix.rank_le_card_width A)

/-- Approximate rank `rank_δ(F) ≤ r`: some rank-`≤ r` real matrix approximates `F` uniformly
within entrywise error `δ`. -/
def HasApproxRankLe {X Y : Type} [Fintype X] [Fintype Y]
    (F : Matrix X Y ℝ) (δ : ℝ) (r : ℕ) : Prop :=
  ∃ M : Matrix X Y ℝ, M.rank ≤ r ∧ ∀ x y, |M x y - F x y| ≤ δ

/-- **Spectral Discrepancy Bound for Low-Rank Approximations (`approxRank_generalized_discrepancy_lb`):**
If `Ψ` has spectral norm at most `S_spec` and `M` has rank at most `r`, then
`|∑_{x,y} Ψ(x,y) · M(x,y)| ≤ √r · S_spec · √(∑_{x,y} M(x,y)^2)`.
Furthermore, if `∀ x y, |M x y - sgn(F x y)| ≤ γ` with `0 ≤ γ`, then
`|∑_{x,y} Ψ(x,y) · M(x,y)| ≤ √r · S_spec · √(|X| · |Y|) · (1 + γ)`. -/
theorem approxRank_generalized_discrepancy_lb {X Y : Type} [Fintype X] [Fintype Y]
    (Ψ : Matrix X Y ℝ) (S_spec : ℝ) (hS_nn : 0 ≤ S_spec)
    (hSpec : ∀ (u : X → ℝ) (v : Y → ℝ),
      |dotProduct u (Ψ *ᵥ v)| ≤ S_spec * Real.sqrt (dotProduct u u) * Real.sqrt (dotProduct v v))
    {M : Matrix X Y ℝ} {r : ℕ} (hr : M.rank ≤ r) :
    |∑ x : X, ∑ y : Y, Ψ x y * M x y| ≤
      Real.sqrt (r : ℝ) * S_spec * Real.sqrt (∑ x : X, ∑ y : Y, M x y ^ 2) := by
  classical
  obtain ⟨A, B, hM_eq⟩ := (rank_le_iff_exists_mul M r).mp hr
  let G : Matrix (Fin r) (Fin r) ℝ := Aᵀ * A
  have hG : G.IsHermitian := by
    simpa [G, Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.isHermitian_conjTranspose_mul_self A
  let U : Matrix (Fin r) (Fin r) ℝ := (hG.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℝ)
  have hUtU : Uᵀ * U = 1 := by
    have hu := Matrix.mem_unitaryGroup_iff'.mp hG.eigenvectorUnitary.prop
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hu
  have hUUt : U * Uᵀ = 1 := by
    have hu := Matrix.mem_unitaryGroup_iff.mp hG.eigenvectorUnitary.prop
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hu
  let A' : Matrix X (Fin r) ℝ := A * U
  let B' : Matrix (Fin r) (Fin r) ℝ := Uᵀ
  let B'' : Matrix (Fin r) Y ℝ := B' * B
  have hM_eq' : M = A' * B'' := by
    calc
      M = A * B := hM_eq
      _ = A * ((1 : Matrix (Fin r) (Fin r) ℝ) * B) := by rw [Matrix.one_mul]
      _ = A * ((U * Uᵀ) * B) := by rw [hUUt]
      _ = A' * B'' := by simp only [A', B'', B', Matrix.mul_assoc]
  have hAtA' : A'ᵀ * A' = Matrix.diagonal hG.eigenvalues := by
    have hsp := hG.spectral_theorem
    have hsp' : G = U * Matrix.diagonal hG.eigenvalues * Uᵀ := by
      simpa [U, conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using hsp
    calc
      A'ᵀ * A' = Uᵀ * (Aᵀ * A) * U := by simp only [A', Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Uᵀ * (U * Matrix.diagonal hG.eigenvalues * Uᵀ) * U := by rw [← hsp']
      _ = (Uᵀ * U) * Matrix.diagonal hG.eigenvalues * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal hG.eigenvalues := by rw [hUtU, Matrix.one_mul, Matrix.mul_one]
  have horth : ∀ i j : Fin r, i ≠ j → dotProduct (fun x => A' x i) (fun x => A' x j) = 0 := by
    intro i j hij
    have he := congrFun (congrFun hAtA' i) j
    simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.diagonal_apply, hij] using he
  have hfrob : (∑ x : X, ∑ y : Y, M x y ^ 2) =
      ∑ i : Fin r, dotProduct (fun x => A' x i) (fun x => A' x i) *
        dotProduct (fun y => B'' i y) (fun y => B'' i y) := by
    have hterm : ∀ x : X, ∀ y : Y,
        M x y ^ 2 = ∑ i : Fin r, ∑ j : Fin r, (A' x i * A' x j) * (B'' i y * B'' j y) := by
      intro x y
      have hm : M x y = ∑ i : Fin r, A' x i * B'' i y := by
        rw [hM_eq', Matrix.mul_apply]
      rw [hm, sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hsw1 : (∑ y : Y, ∑ x : X, ∑ i : Fin r, ∑ j : Fin r,
        (A' x i * A' x j) * (B'' i y * B'' j y)) =
        ∑ i : Fin r, ∑ j : Fin r,
          (∑ x : X, A' x i * A' x j) * (∑ y : Y, B'' i y * B'' j y) := by
      rw [Finset.sum_comm]
      have hsw2 : (∑ x : X, ∑ y : Y, ∑ i : Fin r, ∑ j : Fin r,
          (A' x i * A' x j) * (B'' i y * B'' j y)) =
          ∑ x : X, ∑ i : Fin r, ∑ j : Fin r, ∑ y : Y,
            (A' x i * A' x j) * (B'' i y * B'' j y) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => Finset.sum_comm
      rw [hsw2]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hsw1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rfl
    · intro j _ hij
      have h0 : dotProduct (fun x => A' x i) (fun x => A' x j) = 0 := horth i j hij.symm
      dsimp only [dotProduct] at h0
      rw [h0, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ _) hi
  have hinner : (∑ x : X, ∑ y : Y, Ψ x y * M x y) =
      ∑ i : Fin r, dotProduct (fun x => A' x i) (Ψ *ᵥ (fun y => B'' i y)) := by
    have hrw : ∀ x : X, ∀ y : Y, Ψ x y * M x y = ∑ i : Fin r, A' x i * (Ψ x y * B'' i y) := by
      intro x y
      have hm : M x y = ∑ i : Fin r, A' x i * B'' i y := by
        rw [hM_eq', Matrix.mul_apply]
      rw [hm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hrw]
    rw [Finset.sum_comm]
    have hsw : (∑ y : Y, ∑ x : X, ∑ i : Fin r, A' x i * (Ψ x y * B'' i y)) =
        ∑ i : Fin r, ∑ x : X, A' x i * ∑ y : Y, Ψ x y * B'' i y := by
      rw [Finset.sum_comm]
      have ha : (∑ x : X, ∑ y : Y, ∑ i : Fin r, A' x i * (Ψ x y * B'' i y)) =
          ∑ x : X, ∑ i : Fin r, ∑ y : Y, A' x i * (Ψ x y * B'' i y) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
      rw [ha, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
    rw [hsw]
    refine Finset.sum_congr rfl fun i _ => ?_
    rfl
  rw [hinner]
  have hsum_abs : |∑ i : Fin r, dotProduct (fun x => A' x i) (Ψ *ᵥ (fun y => B'' i y))| ≤
      S_spec * ∑ i : Fin r,
        Real.sqrt (dotProduct (fun x => A' x i) (fun x => A' x i)) *
          Real.sqrt (dotProduct (fun y => B'' i y) (fun y => B'' i y)) := by
    calc
      |∑ i : Fin r, dotProduct (fun x => A' x i) (Ψ *ᵥ (fun y => B'' i y))|
        ≤ ∑ i : Fin r, |dotProduct (fun x => A' x i) (Ψ *ᵥ (fun y => B'' i y))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin r, S_spec *
            Real.sqrt (dotProduct (fun x => A' x i) (fun x => A' x i)) *
            Real.sqrt (dotProduct (fun y => B'' i y) (fun y => B'' i y)) :=
          Finset.sum_le_sum fun i _ => hSpec (fun x => A' x i) (fun y => B'' i y)
      _ = S_spec * ∑ i : Fin r,
            Real.sqrt (dotProduct (fun x => A' x i) (fun x => A' x i)) *
              Real.sqrt (dotProduct (fun y => B'' i y) (fun y => B'' i y)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
  have hcs : (∑ i : Fin r, (1 : ℝ) *
      Real.sqrt (dotProduct (fun x => A' x i) (fun x => A' x i) *
        dotProduct (fun y => B'' i y) (fun y => B'' i y))) ≤
      Real.sqrt (r : ℝ) * Real.sqrt (∑ x : X, ∑ y : Y, M x y ^ 2) := by
    have hsum_cs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin r))
      (fun _ => (1 : ℝ))
      (fun i => Real.sqrt (dotProduct (fun x => A' x i) (fun x => A' x i) *
        dotProduct (fun y => B'' i y) (fun y => B'' i y)))
    have h1 : (∑ _i : Fin r, (1 : ℝ) ^ 2) = (r : ℝ) := by simp [Finset.sum_const]
    have h2 : (∑ i : Fin r,
        (Real.sqrt (dotProduct (fun x => A' x i) (fun x => A' x i) *
          dotProduct (fun y => B'' i y) (fun y => B'' i y))) ^ 2) =
        ∑ x : X, ∑ y : Y, M x y ^ 2 := by
      rw [hfrob]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hnn : 0 ≤ dotProduct (fun x => A' x i) (fun x => A' x i) *
          dotProduct (fun y => B'' i y) (fun y => B'' i y) :=
        mul_nonneg (Finset.sum_nonneg fun x _ => mul_self_nonneg _)
          (Finset.sum_nonneg fun y _ => mul_self_nonneg _)
      exact Real.sq_sqrt hnn
    simpa only [h1, h2] using hsum_cs
  have hrw_sqrt : (∑ i : Fin r,
      Real.sqrt (dotProduct (fun x => A' x i) (fun x => A' x i)) *
        Real.sqrt (dotProduct (fun y => B'' i y) (fun y => B'' i y))) =
      ∑ i : Fin r, (1 : ℝ) *
        Real.sqrt (dotProduct (fun x => A' x i) (fun x => A' x i) *
          dotProduct (fun y => B'' i y) (fun y => B'' i y)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hnnx : 0 ≤ dotProduct (fun x => A' x i) (fun x => A' x i) :=
      Finset.sum_nonneg fun x _ => mul_self_nonneg _
    rw [one_mul, ← Real.sqrt_mul hnnx]
  calc
    |∑ i : Fin r, dotProduct (fun x => A' x i) (Ψ *ᵥ (fun y => B'' i y))|
      ≤ S_spec * (Real.sqrt (r : ℝ) * Real.sqrt (∑ x : X, ∑ y : Y, M x y ^ 2)) := by
        rw [hrw_sqrt] at hsum_abs
        exact hsum_abs.trans (mul_le_mul_of_nonneg_left hcs hS_nn)
    _ = Real.sqrt (r : ℝ) * S_spec * Real.sqrt (∑ x : X, ∑ y : Y, M x y ^ 2) := by ring

/-- Every dual polynomial orthogonal to degree `≤ d` induces rectangle discrepancy at most
`√((1 / t)^{d + 1})` in the normalized matrix `pmDualMatrix n t ψ`. -/
theorem pmDualMatrix_rect_bound {n t d : ℕ} (ht : 0 < t)
    (ψ : (Fin n → Bool) → ℝ)
    (hl1 : (∑ z : Fin n → Bool, |ψ z|) = 1)
    (horth : ∀ S : Finset (Fin n), S.card ≤ d → (∑ z : Fin n → Bool, ψ z * walshChi S z) = 0)
    (A : Finset (PMRow n t)) (B : Finset (PMCol n t)) :
    |∑ x ∈ A, ∑ vw ∈ B, pmDualMatrix n t ψ x vw| ≤
      Real.sqrt ((1 / (t : ℝ)) ^ (d + 1)) := by
  classical
  have hspec := (patternMatrix_dual_spectral_bound n ht hl1 horth).2.2
  let u : PMRow n t → ℝ := fun x => if x ∈ A then 1 else 0
  let v : PMCol n t → ℝ := fun vw => if vw ∈ B then 1 else 0
  have hdu : dotProduct u u = (A.card : ℝ) := by
    dsimp only [dotProduct, u]
    have hrw : ∀ x : PMRow n t,
        (if x ∈ A then (1 : ℝ) else 0) * (if x ∈ A then 1 else 0) =
          if x ∈ A then 1 else 0 := fun x => by split_ifs <;> ring
    simp_rw [hrw, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2; ext x; simp
  have hdv : dotProduct v v = (B.card : ℝ) := by
    dsimp only [dotProduct, v]
    have hrw : ∀ vw : PMCol n t,
        (if vw ∈ B then (1 : ℝ) else 0) * (if vw ∈ B then 1 else 0) =
          if vw ∈ B then 1 else 0 := fun vw => by split_ifs <;> ring
    simp_rw [hrw, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2; ext vw; simp
  have hdot : dotProduct u (pmDualMatrix n t ψ *ᵥ v) = ∑ x ∈ A, ∑ vw ∈ B, pmDualMatrix n t ψ x vw := by
    dsimp only [dotProduct, Matrix.mulVec, u, v]
    have h2 : (∑ x : PMRow n t, if x ∈ A then ∑ vw ∈ B, pmDualMatrix n t ψ x vw else 0) =
        ∑ x ∈ A, ∑ vw ∈ B, pmDualMatrix n t ψ x vw := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext x; simp) fun _ _ => rfl
    calc
      ∑ x : PMRow n t, (if x ∈ A then (1 : ℝ) else 0) *
          (∑ vw : PMCol n t, pmDualMatrix n t ψ x vw * (if vw ∈ B then 1 else 0))
        = ∑ x : PMRow n t, (if x ∈ A then ∑ vw ∈ B, pmDualMatrix n t ψ x vw else 0) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : x ∈ A
          · rw [ite_eq_left' _ _ hx, one_mul, ite_eq_left' _ _ hx]
            have hr : ∀ vw : PMCol n t,
                pmDualMatrix n t ψ x vw * (if vw ∈ B then (1 : ℝ) else 0) =
                  if vw ∈ B then pmDualMatrix n t ψ x vw else 0 := fun vw => by split_ifs <;> ring
            simp_rw [hr, ← Finset.sum_filter]
            refine Finset.sum_congr (by ext vw; simp) fun _ _ => rfl
          · rw [ite_eq_right' _ _ hx, zero_mul, ite_eq_right' _ _ hx]
      _ = ∑ x ∈ A, ∑ vw ∈ B, pmDualMatrix n t ψ x vw := h2
  have hdim_pos : 0 < (Fintype.card (PMRow n t) : ℝ) * (Fintype.card (PMCol n t) : ℝ) := by
    rw [card_pmRow, card_pmCol]
    have hp : 0 < t := ht
    positivity
  have hsqrt_dim_pos : 0 < Real.sqrt ((Fintype.card (PMRow n t) : ℝ) * (Fintype.card (PMCol n t) : ℝ)) :=
    Real.sqrt_pos.mpr hdim_pos
  have huv : Real.sqrt (dotProduct u u) * Real.sqrt (dotProduct v v) ≤
      Real.sqrt ((Fintype.card (PMRow n t) : ℝ) * (Fintype.card (PMCol n t) : ℝ)) := by
    rw [hdu, hdv, ← Real.sqrt_mul (Nat.cast_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    have hA : (A.card : ℝ) ≤ Fintype.card (PMRow n t) := by exact_mod_cast Finset.card_le_univ A
    have hB : (B.card : ℝ) ≤ Fintype.card (PMCol n t) := by exact_mod_cast Finset.card_le_univ B
    exact mul_le_mul hA hB (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hbnd := hspec u v
  rw [hdot] at hbnd
  have hmul_le : Real.sqrt ((Fintype.card (PMRow n t) : ℝ) * (Fintype.card (PMCol n t) : ℝ)) *
      |∑ x ∈ A, ∑ vw ∈ B, pmDualMatrix n t ψ x vw| ≤
      Real.sqrt ((1 / (t : ℝ)) ^ (d + 1)) *
        Real.sqrt ((Fintype.card (PMRow n t) : ℝ) * (Fintype.card (PMCol n t) : ℝ)) := by
    calc
      Real.sqrt ((Fintype.card (PMRow n t) : ℝ) * (Fintype.card (PMCol n t) : ℝ)) *
          |∑ x ∈ A, ∑ vw ∈ B, pmDualMatrix n t ψ x vw|
        ≤ Real.sqrt ((1 / (t : ℝ)) ^ (d + 1)) * Real.sqrt (dotProduct u u) * Real.sqrt (dotProduct v v) := hbnd
      _ = Real.sqrt ((1 / (t : ℝ)) ^ (d + 1)) * (Real.sqrt (dotProduct u u) * Real.sqrt (dotProduct v v)) := by ring
      _ ≤ Real.sqrt ((1 / (t : ℝ)) ^ (d + 1)) *
            Real.sqrt ((Fintype.card (PMRow n t) : ℝ) * (Fintype.card (PMCol n t) : ℝ)) :=
          mul_le_mul_of_nonneg_left huv (Real.sqrt_nonneg _)
  rw [mul_comm (Real.sqrt ((1 / (t : ℝ)) ^ (d + 1)))] at hmul_le
  exact le_of_mul_le_mul_left hmul_le hsqrt_dim_pos

/-- Helper squaring a strict bound `(a : ℝ) < b * Real.sqrt ((1 / t) ^ (d + 1))` when `0 < t`
and `0 ≤ a` into `a ^ 2 * t ^ (d + 1) < b ^ 2`. -/
private theorem sq_lt_of_lt_mul_sqrt_inv_pow {t d : ℕ} (ht : 0 < t) {a b : ℝ}
    (ha : 0 ≤ a) (h : a < b * Real.sqrt ((1 / (t : ℝ)) ^ (d + 1))) :
    a ^ 2 * (t : ℝ) ^ (d + 1) < b ^ 2 := by
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have ht_pow_pos : (0 : ℝ) < (t : ℝ) ^ (d + 1) := pow_pos ht_pos _
  have hb : 0 ≤ b := by
    by_contra hneg
    have hlt : b < 0 := lt_of_not_ge hneg
    have hprod : b * Real.sqrt ((1 / (t : ℝ)) ^ (d + 1)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_lt hlt) (Real.sqrt_nonneg _)
    linarith
  have hsq : a ^ 2 < (b * Real.sqrt ((1 / (t : ℝ)) ^ (d + 1))) ^ 2 := by
    have heq : |a| = a := abs_of_nonneg ha
    have hpos_rhs : 0 ≤ b * Real.sqrt ((1 / (t : ℝ)) ^ (d + 1)) :=
      mul_nonneg hb (Real.sqrt_nonneg _)
    nlinarith
  have hrhs : (b * Real.sqrt ((1 / (t : ℝ)) ^ (d + 1))) ^ 2 = b ^ 2 * (1 / (t : ℝ)) ^ (d + 1) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  rw [hrhs] at hsq
  have hmul := mul_lt_mul_of_pos_right hsq ht_pow_pos
  have hid : (b ^ 2 * (1 / (t : ℝ)) ^ (d + 1)) * (t : ℝ) ^ (d + 1) = b ^ 2 := by
    rw [one_div, inv_pow]
    field_simp [ne_of_gt ht_pow_pos]
  linarith

/-- **Pattern Matrix Monochromatic Partition Lower Bound (`Theorem 4.7`, Partition Form):**
If `deg_ε(f) > d` (`¬ HasApproxDegLe (sgnFn f) ε d` with `0 ≤ ε`), then every monochromatic
rectangle partition `P` of `f ∘ pmExtract` satisfies `ε ^ 2 * t ^ (d + 1) < P.size ^ 2`. -/
theorem sherstov_patternMatrix_monoRectPartition_lb {n t d : ℕ} (ht : 0 < t)
    (f : (Fin n → Bool) → Bool) {ε : ℝ} (hε : 0 ≤ ε)
    (hdeg : ¬ HasApproxDegLe (sgnFn f) ε d)
    (P : MonoRectPartition (fun (x : PMRow n t) (vw : PMCol n t) => f (pmExtract x vw))) :
    ε ^ 2 * (t : ℝ) ^ (d + 1) < (P.size : ℝ) ^ 2 := by
  obtain ⟨ψ, hl1, horth, hcorr⟩ := (approxDeg_gt_iff_exists_dual (sgnFn f) hε d).mp hdeg
  have hbd := (patternMatrix_dual_spectral_bound n ht hl1 horth).2.1 (sgnFn f)
  have hpart := monoRectPartition_weighted_corr_le P (pmDualMatrix n t ψ)
    (Real.sqrt ((1 / (t : ℝ)) ^ (d + 1))) (pmDualMatrix_rect_bound ht ψ hl1 horth)
  have heps_lt : ε < (P.size : ℝ) * Real.sqrt ((1 / (t : ℝ)) ^ (d + 1)) := by
    calc
      ε < ∑ z : Fin n → Bool, ψ z * sgnFn f z := hcorr
      _ = ∑ x : PMRow n t, ∑ vw : PMCol n t, pmDualMatrix n t ψ x vw * sgnFn f (pmExtract x vw) :=
          hbd.symm
      _ ≤ |∑ x : PMRow n t, ∑ vw : PMCol n t,
            pmDualMatrix n t ψ x vw * sgn (f (pmExtract x vw))| := le_abs_self _
      _ ≤ (P.size : ℝ) * Real.sqrt ((1 / (t : ℝ)) ^ (d + 1)) := hpart
  exact sq_lt_of_lt_mul_sqrt_inv_pow ht hε heps_lt

/-- **Pattern Matrix Deterministic Communication Lower Bound:**
If `deg_ε(f) > d` (`0 ≤ ε`), then every deterministic protocol `π` computing `f ∘ pmExtract`
satisfies `ε ^ 2 * t ^ (d + 1) < 4 ^ π.ccCost`. -/
theorem sherstov_patternMatrix_detComm_lb {n t d : ℕ} (ht : 0 < t)
    (f : (Fin n → Bool) → Bool) {ε : ℝ} (hε : 0 ≤ ε)
    (hdeg : ¬ HasApproxDegLe (sgnFn f) ε d)
    (π : DetCommProtocol (PMRow n t) (PMCol n t) Bool)
    (hπ : π.ComputesFn (fun x vw => f (pmExtract x vw))) :
    ε ^ 2 * (t : ℝ) ^ (d + 1) < (4 : ℝ) ^ π.ccCost := by
  let P := detComm_to_rectPartition π hπ
  have hsz : P.size ≤ 2 ^ π.ccCost := by
    rw [detComm_to_rectPartition_size]
    exact π.leafCount_le_two_pow_ccCost
  have hlb := sherstov_patternMatrix_monoRectPartition_lb ht f hε hdeg P
  have hpow : (P.size : ℝ) ^ 2 ≤ (4 : ℝ) ^ π.ccCost := by
    have h2 : (P.size : ℝ) ≤ (2 : ℝ) ^ π.ccCost := by exact_mod_cast hsz
    calc
      (P.size : ℝ) ^ 2 ≤ ((2 : ℝ) ^ π.ccCost) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) h2 2
      _ = (4 : ℝ) ^ π.ccCost := by
        rw [← pow_mul, mul_comm π.ccCost 2, pow_mul]
        norm_num
  exact lt_of_lt_of_le hlb hpow

/-- **Pattern Matrix Approximate-Rank Lower Bound (`Theorem 4.8`):**
If `deg_ε(f) > d` and `0 ≤ γ < ε`, then every matrix `M` approximating `sgn ∘ f ∘ pmExtract`
within `γ` satisfies `(ε - γ) ^ 2 * t ^ (d + 1) < M.rank * (1 + γ) ^ 2`. -/
theorem sherstov_patternMatrix_approxRank_lb {n t d r : ℕ} (ht : 0 < t)
    (f : (Fin n → Bool) → Bool) {ε γ : ℝ} (hγ0 : 0 ≤ γ) (hγε : γ < ε)
    (hdeg : ¬ HasApproxDegLe (sgnFn f) ε d)
    (hr : HasApproxRankLe (fun (x : PMRow n t) (vw : PMCol n t) => sgn (f (pmExtract x vw))) γ r) :
    (ε - γ) ^ 2 * (t : ℝ) ^ (d + 1) < (r : ℝ) * (1 + γ) ^ 2 := by
  have hε : 0 ≤ ε := hγ0.trans (le_of_lt hγε)
  obtain ⟨ψ, hl1, horth, hcorr⟩ := (approxDeg_gt_iff_exists_dual (sgnFn f) hε d).mp hdeg
  obtain ⟨hpmL1, hpmLift, hpmSpec⟩ := patternMatrix_dual_spectral_bound n ht hl1 horth
  obtain ⟨M, hMrank, hMerr⟩ := hr
  have hdim_pos : 0 < (Fintype.card (PMRow n t) : ℝ) * (Fintype.card (PMCol n t) : ℝ) := by
    rw [card_pmRow, card_pmCol]
    have hp : 0 < t := ht
    positivity
  have hsqrt_dim_pos : 0 < Real.sqrt ((Fintype.card (PMRow n t) : ℝ) * (Fintype.card (PMCol n t) : ℝ)) :=
    Real.sqrt_pos.mpr hdim_pos
  let S_spec : ℝ := Real.sqrt ((1 / (t : ℝ)) ^ (d + 1)) /
    Real.sqrt ((Fintype.card (PMRow n t) : ℝ) * (Fintype.card (PMCol n t) : ℝ))
  have hS_nn : 0 ≤ S_spec := by positivity
  have hSpec' : ∀ (u : PMRow n t → ℝ) (v : PMCol n t → ℝ),
      |dotProduct u (pmDualMatrix n t ψ *ᵥ v)| ≤
        S_spec * Real.sqrt (dotProduct u u) * Real.sqrt (dotProduct v v) := by
    intro u v
    have hsp := hpmSpec u v
    dsimp only [S_spec]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hsqrt_dim_pos]
    linarith
  have har := approxRank_generalized_discrepancy_lb (pmDualMatrix n t ψ) S_spec hS_nn hSpec' hMrank
  have hfrob_bd : (∑ x : PMRow n t, ∑ vw : PMCol n t, M x vw ^ 2) ≤
      ((Fintype.card (PMRow n t) : ℝ) * (Fintype.card (PMCol n t) : ℝ)) * (1 + γ) ^ 2 := by
    have hpt : ∀ x vw, M x vw ^ 2 ≤ (1 + γ) ^ 2 := by
      intro x vw
      have hsub := hMerr x vw
      have hab : |M x vw| ≤ 1 + γ := by
        calc
          |M x vw| = |(M x vw - sgn (f (pmExtract x vw))) + sgn (f (pmExtract x vw))| := by
            congr 1; ring
          _ ≤ |M x vw - sgn (f (pmExtract x vw))| + |sgn (f (pmExtract x vw))| := abs_add_le _ _
          _ ≤ γ + 1 := by rw [abs_sgn_eq_one]; linarith
          _ = 1 + γ := by ring
      nlinarith [abs_le.mp hab]
    calc
      ∑ x : PMRow n t, ∑ vw : PMCol n t, M x vw ^ 2
        ≤ ∑ _x : PMRow n t, ∑ _vw : PMCol n t, (1 + γ) ^ 2 :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun vw _ => hpt x vw
      _ = ((Fintype.card (PMRow n t) : ℝ) * (Fintype.card (PMCol n t) : ℝ)) * (1 + γ) ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hM_ub : |∑ x : PMRow n t, ∑ vw : PMCol n t, pmDualMatrix n t ψ x vw * M x vw| ≤
      (Real.sqrt (r : ℝ) * (1 + γ)) * Real.sqrt ((1 / (t : ℝ)) ^ (d + 1)) := by
    have hsq_dim : Real.sqrt (((Fintype.card (PMRow n t) : ℝ) * (Fintype.card (PMCol n t) : ℝ)) *
        (1 + γ) ^ 2) =
        Real.sqrt ((Fintype.card (PMRow n t) : ℝ) * (Fintype.card (PMCol n t) : ℝ)) * (1 + γ) := by
      rw [Real.sqrt_mul (le_of_lt hdim_pos), Real.sqrt_sq (by linarith)]
    calc
      |∑ x : PMRow n t, ∑ vw : PMCol n t, pmDualMatrix n t ψ x vw * M x vw|
        ≤ Real.sqrt (r : ℝ) * S_spec * Real.sqrt (∑ x : PMRow n t, ∑ vw : PMCol n t, M x vw ^ 2) := har
      _ ≤ Real.sqrt (r : ℝ) * S_spec *
            Real.sqrt (((Fintype.card (PMRow n t) : ℝ) * (Fintype.card (PMCol n t) : ℝ)) *
              (1 + γ) ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hfrob_bd) (mul_nonneg (Real.sqrt_nonneg _) hS_nn)
      _ = (Real.sqrt (r : ℝ) * (1 + γ)) * Real.sqrt ((1 / (t : ℝ)) ^ (d + 1)) := by
          rw [hsq_dim]
          dsimp only [S_spec]
          field_simp [ne_of_gt hsqrt_dim_pos]
  have hdiff_bd : |∑ x : PMRow n t, ∑ vw : PMCol n t,
      pmDualMatrix n t ψ x vw * (sgn (f (pmExtract x vw)) - M x vw)| ≤ γ := by
    calc
      |∑ x : PMRow n t, ∑ vw : PMCol n t,
          pmDualMatrix n t ψ x vw * (sgn (f (pmExtract x vw)) - M x vw)|
        ≤ ∑ x : PMRow n t, ∑ vw : PMCol n t,
            |pmDualMatrix n t ψ x vw * (sgn (f (pmExtract x vw)) - M x vw)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          exact Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x : PMRow n t, ∑ vw : PMCol n t, |pmDualMatrix n t ψ x vw| * γ := by
          refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun vw _ => ?_
          rw [abs_mul, abs_sub_comm]
          exact mul_le_mul_of_nonneg_left (hMerr x vw) (abs_nonneg _)
      _ = γ * ∑ x : PMRow n t, ∑ vw : PMCol n t, |pmDualMatrix n t ψ x vw| := by
          simp_rw [← Finset.sum_mul]
          ring
      _ = γ := by rw [hpmL1, mul_one]
  have hinner_eq : (∑ x : PMRow n t, ∑ vw : PMCol n t,
        pmDualMatrix n t ψ x vw * sgn (f (pmExtract x vw))) -
      (∑ x : PMRow n t, ∑ vw : PMCol n t, pmDualMatrix n t ψ x vw * M x vw) =
      ∑ x : PMRow n t, ∑ vw : PMCol n t,
        pmDualMatrix n t ψ x vw * (sgn (f (pmExtract x vw)) - M x vw) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  have hM_lb : ε - γ < (Real.sqrt (r : ℝ) * (1 + γ)) * Real.sqrt ((1 / (t : ℝ)) ^ (d + 1)) := by
    have hdiff_le := (abs_le.mp hdiff_bd).2
    rw [← hinner_eq] at hdiff_le
    have hcorr' : ε < ∑ x : PMRow n t, ∑ vw : PMCol n t,
        pmDualMatrix n t ψ x vw * sgn (f (pmExtract x vw)) := by
      change ε < ∑ x : PMRow n t, ∑ vw : PMCol n t,
        pmDualMatrix n t ψ x vw * sgnFn f (pmExtract x vw)
      rw [hpmLift (sgnFn f)]
      exact hcorr
    have hM_le := (le_abs_self _).trans hM_ub
    linarith
  have hsq := sq_lt_of_lt_mul_sqrt_inv_pow ht (by linarith) hM_lb
  have hrw : (Real.sqrt (r : ℝ) * (1 + γ)) ^ 2 = (r : ℝ) * (1 + γ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg r)]
  linarith

/-- `(1/3)`-approximate rank lower bound: from `¬ HasApproxDegLe (sgnFn f) (1/3) d`, any
matrix `M` approximating `sgn ∘ f ∘ pmExtract` within `1/3` satisfies `t ^ (d / 81 + 1) < 16 * r`,
and any matrix approximating within `1/6` satisfies `t ^ (d + 1) < 49 * r`. -/
theorem sherstov_patternMatrix_approxRank_oneThird_lb {n t d : ℕ} (ht : 0 < t)
    (f : (Fin n → Bool) → Bool)
    (hdeg : ¬ HasApproxDegLe (sgnFn f) (1 / 3) d) :
    (∀ r : ℕ, HasApproxRankLe
        (fun (x : PMRow n t) (vw : PMCol n t) => sgn (f (pmExtract x vw))) (1 / 3) r →
      (t : ℝ) ^ (d / 81 + 1) < 16 * (r : ℝ)) ∧
    (∀ r : ℕ, HasApproxRankLe
        (fun (x : PMRow n t) (vw : PMCol n t) => sgn (f (pmExtract x vw))) (1 / 6) r →
      (t : ℝ) ^ (d + 1) < 49 * (r : ℝ)) := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · have hdeg23 : ¬ HasApproxDegLe (sgnFn f) (2 / 3) (d / 81) := by
      intro h
      have h81 := approxDeg_two_thirds_le_81_mul_one_third f h
      have hle : 81 * (d / 81) ≤ d := Nat.mul_div_le d 81
      exact hdeg (hasApproxDegLe_mono (le_refl _) hle h81)
    have hlb := sherstov_patternMatrix_approxRank_lb ht f (by norm_num) (by norm_num) hdeg23 hr
    linarith
  · have hlb := sherstov_patternMatrix_approxRank_lb ht f (by norm_num) (by norm_num) hdeg hr
    linarith

/-- **Pattern Matrix Randomized Communication Lower Bound (Arbitrary Gap `2δ < ε`):**
If `deg_ε(f) > d`, `0 ≤ δ`, and `2δ < ε`, then any public-coin protocol `P` computing
`f ∘ pmExtract` with error `≤ δ` satisfies `(ε - 2δ) ^ 2 * t ^ (d + 1) < 4 ^ P.cost`. -/
theorem sherstov_patternMatrix_randComm_lb {n t d : ℕ} (ht : 0 < t)
    (f : (Fin n → Bool) → Bool) {ε δ : ℝ} (hδ0 : 0 ≤ δ) (hgap : 2 * δ < ε)
    (hdeg : ¬ HasApproxDegLe (sgnFn f) ε d)
    (P : RandProtocol (PMRow n t) (PMCol n t) Bool)
    (hP : P.ErrLe (fun x vw v => v = f (pmExtract x vw)) δ) :
    (ε - 2 * δ) ^ 2 * (t : ℝ) ^ (d + 1) < (4 : ℝ) ^ P.cost := by
  have hε : 0 ≤ ε := (by positivity : (0 : ℝ) ≤ 2 * δ).trans (le_of_lt hgap)
  obtain ⟨ψ, hl1, horth, hcorr⟩ := (approxDeg_gt_iff_exists_dual (sgnFn f) hε d).mp hdeg
  obtain ⟨hpmL1, hpmLift, _⟩ := patternMatrix_dual_spectral_bound n ht hl1 horth
  have hdisc := randComm_generalized_discrepancy_lb
    (fun x vw => f (pmExtract x vw)) (pmDualMatrix n t ψ)
    (Real.sqrt ((1 / (t : ℝ)) ^ (d + 1))) 1 (∑ z : Fin n → Bool, ψ z * sgnFn f z) δ
    (pmDualMatrix_rect_bound ht ψ hl1 horth)
    (le_of_eq hpmL1)
    (le_of_eq (hpmLift (sgnFn f)).symm) P hδ0 hP
  have hlt : ε - 2 * δ < (2 : ℝ) ^ P.cost * Real.sqrt ((1 / (t : ℝ)) ^ (d + 1)) := by linarith
  have hsq := sq_lt_of_lt_mul_sqrt_inv_pow ht (by linarith) hlt
  have hrw : ((2 : ℝ) ^ P.cost) ^ 2 = (4 : ℝ) ^ P.cost := by
    rw [← pow_mul, mul_comm P.cost 2, pow_mul]
    norm_num
  linarith

/-- **Pattern Matrix `(1/3)`-Error Randomized Communication Lower Bound (`Theorem 4.7`):**
If `deg_{1/3}(f) > d`, then every public-coin protocol computing `f ∘ pmExtract` with error
at most `1/3` satisfies `t ^ (d + 1) < 225 * 4 ^ (55 * P.cost)`, and consequently
`((d + 1 : ℕ) : ℝ) * log₂ t - log₂ 225 < 110 * P.cost`. -/
theorem sherstov_patternMatrix_randComm_oneThird_lb {n t d : ℕ} (ht : 0 < t)
    (f : (Fin n → Bool) → Bool)
    (hdeg : ¬ HasApproxDegLe (sgnFn f) (1 / 3) d)
    (P : RandProtocol (PMRow n t) (PMCol n t) Bool)
    (hP : P.ErrLe (fun x vw v => v = f (pmExtract x vw)) (1 / 3)) :
    (t : ℝ) ^ (d + 1) < 225 * (4 : ℝ) ^ (55 * P.cost) ∧
    ((d + 1 : ℕ) : ℝ) * Real.logb 2 t - Real.logb 2 225 < 110 * (P.cost : ℝ) := by
  obtain ⟨hcost, herr⟩ := randProtocol_majority_amp (fun x vw => f (pmExtract x vw)) P hP
  have hlb := sherstov_patternMatrix_randComm_lb ht f (by norm_num) (by norm_num) hdeg (maj55 P) herr
  have hpow : (4 : ℝ) ^ (maj55 P).cost ≤ (4 : ℝ) ^ (55 * P.cost) :=
    pow_le_pow_right₀ (by norm_num) hcost
  have hmain : (t : ℝ) ^ (d + 1) < 225 * (4 : ℝ) ^ (55 * P.cost) := by
    nlinarith
  refine ⟨hmain, ?_⟩
  have htwo : (1 : ℝ) < 2 := by norm_num
  have hpow_pos : (0 : ℝ) < (t : ℝ) ^ (d + 1) := pow_pos (Nat.cast_pos.mpr ht) _
  have hlog := Real.logb_lt_logb htwo hpow_pos hmain
  rw [Real.logb_pow, Real.logb_mul (by norm_num) (by positivity)] at hlog
  have h4pow : Real.logb 2 ((4 : ℝ) ^ (55 * P.cost)) = ((2 * (55 * P.cost) : ℕ) : ℝ) := by
    have h4eq : (4 : ℝ) ^ (55 * P.cost) = (2 : ℝ) ^ (2 * (55 * P.cost)) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    rw [h4eq, Real.logb_pow, Real.logb_self_eq_one htwo, mul_one]
  rw [h4pow] at hlog
  push_cast at hlog ⊢
  linarith

/-! ## Section 3: Private-Coin `PP^{cc}`, Sign-Rank, Forster Balancing, & Threshold Lifting -/

/-- A private-coin two-party randomized protocol: Alice samples `SeedA`, Bob samples `SeedB`
independently, and they run a deterministic protocol on `(X × SeedA) × (Y × SeedB)`. -/
structure PrivRandProtocol (X Y O : Type) where
  -- Alice's private random seed type.
  SeedA : Type
  -- Bob's private random seed type.
  SeedB : Type
  [seedAFintype : Fintype SeedA]
  [seedANonempty : Nonempty SeedA]
  [seedBFintype : Fintype SeedB]
  [seedBNonempty : Nonempty SeedB]
  -- Deterministic protocol executed on augmented inputs `(x, sa)` and `(y, sb)`.
  run : DetCommProtocol (X × SeedA) (Y × SeedB) O

attribute [instance] PrivRandProtocol.seedAFintype PrivRandProtocol.seedANonempty
  PrivRandProtocol.seedBFintype PrivRandProtocol.seedBNonempty

/-- Communication cost of a private-coin protocol `PrivRandProtocol`. -/
def PrivRandProtocol.cost {X Y O : Type} (P : PrivRandProtocol X Y O) : ℕ :=
  P.run.ccCost

/-- Private-coin `PP^{cc}` acceptance: on every input `(x, y)`, strictly more than half of all
private seed pairs `(sa, sb)` produce `F x y`. -/
def PrivComputesPP {X Y : Type} (P : PrivRandProtocol X Y Bool) (F : X → Y → Bool) : Prop :=
  ∀ x y, ((Fintype.card P.SeedA * Fintype.card P.SeedB : ℕ) : ℝ) <
    2 * ∑ sa : P.SeedA, ∑ sb : P.SeedB,
      if P.run.eval (x, sa) (y, sb) = F x y then (1 : ℝ) else 0

/-- Sign-rank `rank_±(S) ≤ r`: `S` is realized in sign (`S x y · ⟨u x, v y⟩ > 0`) by
`r`-dimensional real vectors `u x` and `v y`. -/
def HasSignRankLe {X Y : Type} (S : Matrix X Y ℝ) (r : ℕ) : Prop :=
  ∃ (u : X → Fin r → ℝ) (v : Y → Fin r → ℝ), ∀ x y, 0 < S x y * dotProduct (u x) (v y)

/-- **Paturi–Simon Lemma (`paturi_simon_signRank_le_two_pow_pp`):**
Any private-coin `PP^{cc}` protocol of cost `c` computing `F` witnesses
`rank_±((-1)^F) ≤ 2 ^ c`. -/
theorem paturi_simon_signRank_le_two_pow_pp {X Y : Type} (F : X → Y → Bool)
    (P : PrivRandProtocol X Y Bool) (hP : PrivComputesPP P F) :
    HasSignRankLe (fun x y => sgn (F x y)) (2 ^ P.cost) := by
  classical
  let evalF : (X × P.SeedA) → (Y × P.SeedB) → Bool := fun xa yb => P.run.eval xa yb
  let part := detComm_to_rectPartition P.run (fun _ _ => rfl : P.run.ComputesFn evalF)
  let L := part.parts.length
  have hL : L ≤ 2 ^ P.cost := by
    exact (detComm_to_rectPartition_size P.run (fun _ _ => rfl : P.run.ComputesFn evalF)).trans_le
      P.run.leafCount_le_two_pow_ccCost
  let u0 : X → Fin L → ℝ := fun x k =>
    ∑ sa : P.SeedA, if (part.parts[k.val]'k.isLt).A (x, sa) = true then
      sgn (part.parts[k.val]'k.isLt).val else 0
  let v0 : Y → Fin L → ℝ := fun y k =>
    ∑ sb : P.SeedB, if (part.parts[k.val]'k.isLt).B (y, sb) = true then (1 : ℝ) else 0
  have hsum_eq : ∀ x y, dotProduct (u0 x) (v0 y) =
      ∑ sa : P.SeedA, ∑ sb : P.SeedB, sgn (P.run.eval (x, sa) (y, sb)) := by
    intro x y
    have hrhs : (∑ sa : P.SeedA, ∑ sb : P.SeedB, sgn (P.run.eval (x, sa) (y, sb))) =
        ∑ k : Fin L,
          (∑ sa : P.SeedA, if (part.parts[k.val]'k.isLt).A (x, sa) = true then
            sgn (part.parts[k.val]'k.isLt).val else 0) *
          (∑ sb : P.SeedB, if (part.parts[k.val]'k.isLt).B (y, sb) = true then (1 : ℝ) else 0) := by
      have huniq : ∀ sa : P.SeedA, ∀ sb : P.SeedB,
          ∃! k : Fin L, (part.parts[k.val]'k.isLt).mem (x, sa) (y, sb) = true := by
        intro sa sb
        obtain ⟨rc, hrc, hmem⟩ := part.covers (x, sa) (y, sb)
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hrc
        refine ⟨⟨k, hk⟩, hmem, fun j hj => ?_⟩
        by_contra hne
        exact part.disjoint k j.val hk j.isLt (fun h => hne (Fin.ext h.symm)) (x, sa) (y, sb)
          ⟨hmem, hj⟩
      let idx := fun sa sb => Classical.choose (huniq sa sb)
      have hmem_idx : ∀ sa sb,
          (part.parts[(idx sa sb).val]'(idx sa sb).isLt).mem (x, sa) (y, sb) = true :=
        fun sa sb => (Classical.choose_spec (huniq sa sb)).1
      have huniq_idx : ∀ sa sb (k : Fin L),
          (part.parts[k.val]'k.isLt).mem (x, sa) (y, sb) = true → k = idx sa sb :=
        fun sa sb k hk => (Classical.choose_spec (huniq sa sb)).2 k hk
      have hpt : ∀ sa sb,
          sgn (P.run.eval (x, sa) (y, sb)) =
            ∑ k : Fin L, if (part.parts[k.val]'k.isLt).mem (x, sa) (y, sb) = true then
              sgn (part.parts[k.val]'k.isLt).val else 0 := by
        intro sa sb
        rw [Finset.sum_eq_single (idx sa sb)]
        · have hmon := part.monochromatic _ (List.getElem_mem _) (x, sa) (y, sb) (hmem_idx sa sb)
          rw [ite_eq_left' _ _ (hmem_idx sa sb)]
          exact congrArg sgn hmon
        · intro k _ hne
          exact ite_eq_right' _ _ (fun h => hne (huniq_idx sa sb k h))
        · intro hk; exact absurd (Finset.mem_univ _) hk
      calc
        ∑ sa : P.SeedA, ∑ sb : P.SeedB, sgn (P.run.eval (x, sa) (y, sb))
          = ∑ sa : P.SeedA, ∑ sb : P.SeedB, ∑ k : Fin L,
              if (part.parts[k.val]'k.isLt).mem (x, sa) (y, sb) = true then
                sgn (part.parts[k.val]'k.isLt).val else 0 :=
            Finset.sum_congr rfl fun sa _ => Finset.sum_congr rfl fun sb _ => hpt sa sb
        _ = ∑ sa : P.SeedA, ∑ k : Fin L, ∑ sb : P.SeedB,
              if (part.parts[k.val]'k.isLt).mem (x, sa) (y, sb) = true then
                sgn (part.parts[k.val]'k.isLt).val else 0 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k : Fin L, ∑ sa : P.SeedA, ∑ sb : P.SeedB,
              if (part.parts[k.val]'k.isLt).mem (x, sa) (y, sb) = true then
                sgn (part.parts[k.val]'k.isLt).val else 0 := Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun sa _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun sb _ => ?_
            dsimp only [MonoRect.mem]
            by_cases ha : (part.parts[k.val]'k.isLt).A (x, sa) = true <;>
              by_cases hb : (part.parts[k.val]'k.isLt).B (y, sb) = true <;>
              simp [ha, hb]
    exact hrhs.symm
  let u : X → Fin (2 ^ P.cost) → ℝ := fun x j =>
    if hj : j.val < L then u0 x ⟨j.val, hj⟩ else 0
  let v : Y → Fin (2 ^ P.cost) → ℝ := fun y j =>
    if hj : j.val < L then v0 y ⟨j.val, hj⟩ else 0
  refine ⟨u, v, fun x y => ?_⟩
  have hdot : dotProduct (u x) (v y) = dotProduct (u0 x) (v0 y) := by
    dsimp only [dotProduct, u, v]
    have hsplit : (∑ j : Fin (2 ^ P.cost),
        (if hj : j.val < L then u0 x ⟨j.val, hj⟩ else 0) *
          (if hj : j.val < L then v0 y ⟨j.val, hj⟩ else 0)) =
        ∑ j : Fin (2 ^ P.cost),
          if hj : j.val < L then u0 x ⟨j.val, hj⟩ * v0 y ⟨j.val, hj⟩ else 0 :=
      Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
    rw [hsplit]
    let f : Fin (2 ^ P.cost) → ℝ := fun j =>
      if hj : j.val < L then u0 x ⟨j.val, hj⟩ * v0 y ⟨j.val, hj⟩ else 0
    change (∑ j : Fin (2 ^ P.cost), f j) = ∑ k : Fin L, u0 x k * v0 y k
    let hemb : Fin L ↪ Fin (2 ^ P.cost) := Fin.castLEEmb hL
    have hrest : ∀ j ∈ (Finset.univ : Finset (Fin (2 ^ P.cost))),
        j ∉ Finset.map hemb (Finset.univ : Finset (Fin L)) → f j = 0 := by
      intro j _ hj
      have hge : L ≤ j.val := by
        by_contra hlt
        exact hj (Finset.mem_map.mpr ⟨⟨j.val, Nat.lt_of_not_ge hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      dsimp only [f]
      split_ifs <;> first | rfl | exact absurd ‹_› (Nat.not_lt.mpr hge)
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.map hemb Finset.univ)) hrest, Finset.sum_map]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk_lt : (hemb k).val < L := k.isLt
    dsimp only [f]
    split_ifs; rfl
  rw [hdot, hsum_eq]
  have hpos : sgn (F x y) * ∑ sa : P.SeedA, ∑ sb : P.SeedB, sgn (P.run.eval (x, sa) (y, sb)) =
      2 * (∑ sa : P.SeedA, ∑ sb : P.SeedB,
        if P.run.eval (x, sa) (y, sb) = F x y then (1 : ℝ) else 0) -
        ((Fintype.card P.SeedA * Fintype.card P.SeedB : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
    have hrw : ∀ sa : P.SeedA,
        sgn (F x y) * ∑ sb : P.SeedB, sgn (P.run.eval (x, sa) (y, sb)) =
          ∑ sb : P.SeedB, (2 * (if P.run.eval (x, sa) (y, sb) = F x y then (1 : ℝ) else 0) - 1) := by
      intro sa
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun sb _ => ?_
      cases hF : F x y <;> cases he : P.run.eval (x, sa) (y, sb) <;> norm_num [sgn]
    simp_rw [hrw, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      ← Finset.mul_sum]
    push_cast
    ring
  rw [hpos]
  linarith [hP x y]

/-! ### Helper Calculus, Compactness, & Matrix Inequalities for Forster's Balancing Theorem -/

/-- `LinearEquiv` between a `comap` submodule and the target submodule under a linear equivalence. -/
private def linearEquivComap {E F : Type*} [AddCommGroup E] [AddCommGroup F]
    [Module ℝ E] [Module ℝ F] (e : E ≃ₗ[ℝ] F) (S : Submodule ℝ F) :
    S.comap e.toLinearMap ≃ₗ[ℝ] S where
  toFun x := ⟨e x.1, x.2⟩
  invFun y := ⟨e.symm y.1, by simp⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_add' x y := Subtype.ext (e.map_add x.1 y.1)
  map_smul' a x := Subtype.ext (e.map_smul a x.1)

/-- Cauchy–Schwarz bound for two unit real vectors: `a ⬝ᵥ a = 1 → b ⬝ᵥ b = 1 → |a ⬝ᵥ b| ≤ 1`. -/
private theorem abs_dotProduct_le_one {k : ℕ} {a b : Fin k → ℝ}
    (ha : dotProduct a a = 1) (hb : dotProduct b b = 1) :
    |dotProduct a b| ≤ 1 := by
  have hcs_abs := Finset.abs_sum_le_sum_abs (fun i : Fin k => a i * b i) Finset.univ
  have hcs2 := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin k))
    (fun i => |a i|) (fun i => |b i|)
  have h1a : (∑ i : Fin k, |a i| ^ 2) = 1 := by simpa [dotProduct, sq, sq_abs] using ha
  have h2a : (∑ i : Fin k, |b i| ^ 2) = 1 := by simpa [dotProduct, sq, sq_abs] using hb
  simp only [h1a, h2a, Real.sqrt_one, mul_one] at hcs2
  exact hcs_abs.trans (by simpa [dotProduct, abs_mul] using hcs2)

/-- Normalization of a nonzero finite real vector produces unit Euclidean norm squared `1`. -/
private theorem normalize_dotProduct_eq_one {k : ℕ} {w : Fin k → ℝ} (hw : w ≠ 0) :
    dotProduct ((Real.sqrt (dotProduct w w))⁻¹ • w)
      ((Real.sqrt (dotProduct w w))⁻¹ • w) = 1 := by
  have hww_pos : 0 < dotProduct w w := lt_of_le_of_ne
    (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    (fun h0 => hw (dotProduct_self_eq_zero.mp h0.symm))
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
    Real.mul_self_sqrt (le_of_lt hww_pos), inv_mul_cancel₀ (ne_of_gt hww_pos)]

/-- Derivative of a finite product of scalar functions `t ↦ ∏ i ∈ s, g i t` at `t₀` where
every factor satisfies `g i t₀ = 1` with derivative `g' i` equals `∑ i ∈ s, g' i`. -/
private theorem hasDerivAt_finset_prod_one {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (g : ι → ℝ → ℝ) (g' : ι → ℝ) (t₀ : ℝ)
    (hg1 : ∀ i ∈ s, g i t₀ = 1) (hd : ∀ i ∈ s, HasDerivAt (g i) (g' i) t₀) :
    HasDerivAt (fun t => ∏ i ∈ s, g i t) (∑ i ∈ s, g' i) t₀ := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t₀ (1 : ℝ)
  | @insert a s ha ih =>
      have hsub1 : ∀ i ∈ s, g i t₀ = 1 := fun i hi => hg1 i (Finset.mem_insert_of_mem hi)
      have hsubd : ∀ i ∈ s, HasDerivAt (g i) (g' i) t₀ := fun i hi =>
        hd i (Finset.mem_insert_of_mem hi)
      have hprod_t₀ : (∏ i ∈ s, g i t₀) = 1 := Finset.prod_eq_one hsub1
      have hderiv := (hd a (Finset.mem_insert_self a s)).mul (ih hsub1 hsubd)
      have hfun : (g a * fun t => ∏ i ∈ s, g i t) = fun t => ∏ i ∈ insert a s, g i t :=
        funext fun t => (Finset.prod_insert (f := fun i => g i t) ha).symm
      rw [hfun, hg1 a (Finset.mem_insert_self a s), hprod_t₀, one_mul, mul_one] at hderiv
      rw [Finset.sum_insert ha]
      exact hderiv

/-- Frobenius norm squared `∑ r s, A r s ^ 2` of a square `m × m` real matrix. -/
private def frobNormSq (m : ℕ) (A : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  ∑ r : Fin m, ∑ s : Fin m, A r s ^ 2

/-- Frobenius unit sphere `{A | frobNormSq m A = 1}` in `Matrix (Fin m) (Fin m) ℝ`. -/
private def frobSphere (m : ℕ) : Set (Matrix (Fin m) (Fin m) ℝ) :=
  { A | frobNormSq m A = 1 }

/-- `frobNormSq m A = 0` holds iff `A = 0`. -/
private theorem frobNormSq_eq_zero_iff {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    frobNormSq m A = 0 ↔ A = 0 := by
  constructor
  · intro h0
    ext r s
    have hr1 : (∑ t : Fin m, A r t ^ 2) = 0 := le_antisymm
      ((Finset.single_le_sum (fun r' _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.mem_univ r)).trans (le_of_eq h0))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hs1 : A r s ^ 2 = 0 := le_antisymm
      ((Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ s)).trans (le_of_eq hr1))
      (sq_nonneg _)
    exact sq_eq_zero_iff.mp hs1
  · intro hz
    subst hz
    simp [frobNormSq]

/-- Every entry of a matrix on `frobSphere m` lies in `[-1, 1]`. -/
private theorem frobSphere_sub_Icc {m : ℕ} :
    frobSphere m ⊆ Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (-1 : ℝ) 1 := by
  intro A hA r _ s _
  have hle1 : A r s ^ 2 ≤ 1 := by
    have hr1 : (∑ t : Fin m, A r t ^ 2) ≤ 1 := by
      have : frobNormSq m A = 1 := hA
      rw [← this]
      exact Finset.single_le_sum (fun r' _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.mem_univ r)
    have hs1 : A r s ^ 2 ≤ ∑ t : Fin m, A r t ^ 2 :=
      Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ s)
    linarith
  exact abs_le.mp (by nlinarith [abs_nonneg (A r s), sq_abs (A r s)])

/-- The Frobenius unit sphere `frobSphere m` is compact. -/
private theorem isCompact_frobSphere (m : ℕ) : IsCompact (frobSphere m) := by
  have hclosed : IsClosed (frobSphere m) := isClosed_eq
    (continuous_finsetSum _ fun r _ => continuous_finsetSum _ fun s _ =>
      ((continuous_apply s).comp (continuous_apply r)).pow 2)
    continuous_const
  exact (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset
    hclosed frobSphere_sub_Icc

/-- Gram matrix `Mᵀ * M` of any real matrix `M` is positive semidefinite. -/
private theorem transpose_mul_self_posSemidef {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) :
    (Mᵀ * M).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun x => ?_)
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  · simp only [star_trivial]
    calc
      dotProduct x ((Mᵀ * M) *ᵥ x) = dotProduct (x ᵥ* Mᵀ) (M *ᵥ x) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      _ = dotProduct (M *ᵥ x) (M *ᵥ x) := by rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
      _ = ∑ i : Fin m, (M *ᵥ x) i ^ 2 := by
        dsimp only [dotProduct]
        exact Finset.sum_congr rfl fun i _ => (sq ((M *ᵥ x) i)).symm
      _ ≥ 0 := Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Pointwise product monotonicity for nonnegative real-valued functions over a `Finset`. -/
private theorem real_prod_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
        ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

/-- Sum of a `ℕ`-valued function over `{i : Fin (n + 1) | i < u.succ}` splits off index `0`. -/
private theorem fin_sum_filter_lt_succ {n : ℕ} (u : Fin n) (f : Fin (n + 1) → ℕ) :
    (∑ i ∈ Finset.univ.filter (· < u.succ), f i) =
      f 0 + ∑ j ∈ Finset.univ.filter (· < u), f j.succ := by
  rw [Finset.sum_filter, Fin.sum_univ_succ, ite_eq_left' _ _ (Fin.succ_pos u), Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fin.succ_lt_succ_iff]

/-- **Antitone Exponent-Majorization Inequality:**
If `μ : Fin k → ℝ` is nonnegative and antitone (`i ≤ j → μ j ≤ μ i`), and `p, q : Fin k → ℕ`
satisfy prefix dominance `∀ t, ∑ i < t, p i ≤ ∑ i < t, q i` and equal total weight
`∑ i, p i = ∑ i, q i`, then `∏ i, μ i ^ p i ≤ ∏ i, μ i ^ q i`. -/
private theorem antitone_prod_pow_le_of_prefix_le :
    ∀ k : ℕ, ∀ (μ : Fin k → ℝ), (∀ i, 0 ≤ μ i) → Antitone μ →
      ∀ (p q : Fin k → ℕ),
        (∀ t : Fin k, (∑ i ∈ Finset.univ.filter (· < t), p i) ≤
          ∑ i ∈ Finset.univ.filter (· < t), q i) →
        (∑ i : Fin k, p i) = ∑ i : Fin k, q i →
        (∏ i : Fin k, μ i ^ p i) ≤ ∏ i : Fin k, μ i ^ q i
  | 0, _, _, _, _, _, _, _ => by simp
  | 1, μ, _, _, p, q, _, htot => by
      have hpq : p 0 = q 0 := by simpa using htot
      simp [hpq]
  | m + 2, μ, hnn, hanti, p, q, hpref, htot => by
      have hp0 : p 0 ≤ q 0 := by
        have h := hpref ⟨1, by omega⟩
        have hflt : Finset.univ.filter (· < (⟨1, by omega⟩ : Fin (m + 2))) = {0} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.lt_def, Fin.ext_iff]
          exact Nat.lt_one_iff
        rw [hflt, Finset.sum_singleton, Finset.sum_singleton] at h
        exact h
      let d : ℕ := q 0 - p 0
      let q' : Fin (m + 1) → ℕ := Fin.cons (q 1 + d) (fun j => q j.succ.succ)
      have hq'_tot : (∑ j : Fin (m + 1), p j.succ) = ∑ j : Fin (m + 1), q' j := by
        have htail : (∑ j : Fin m, q' j.succ) = ∑ j : Fin m, q j.succ.succ :=
          Finset.sum_congr rfl fun j _ => by simp [q']
        have hp_sum := Fin.sum_univ_succ p
        have hq_sum := Fin.sum_univ_succ q
        have hq1_sum := Fin.sum_univ_succ (fun j : Fin (m + 1) => q j.succ)
        have hq'_sum := Fin.sum_univ_succ q'
        change ∑ i : Fin (m + 2), p i = p 0 + ∑ j : Fin (m + 1), p j.succ at hp_sum
        change ∑ i : Fin (m + 2), q i = q 0 + ∑ j : Fin (m + 1), q j.succ at hq_sum
        change ∑ j : Fin (m + 1), q j.succ = q 1 + ∑ j : Fin m, q j.succ.succ at hq1_sum
        change ∑ j : Fin (m + 1), q' j = (q 1 + d) + ∑ j : Fin m, q' j.succ at hq'_sum
        rw [htail] at hq'_sum
        omega
      have hq'_pref : ∀ t : Fin (m + 1),
          (∑ j ∈ Finset.univ.filter (· < t), p j.succ) ≤
            ∑ j ∈ Finset.univ.filter (· < t), q' j := by
        intro t
        cases t using Fin.cases with
        | zero => simp
        | succ s =>
            have htail : (∑ j ∈ Finset.univ.filter (· < s), q' j.succ) =
                ∑ j ∈ Finset.univ.filter (· < s), q j.succ.succ :=
              Finset.sum_congr rfl fun j _ => by simp [q']
            have hq0_eq : q 0 = p 0 + d := by omega
            have h1 : p 0 + ∑ j ∈ Finset.univ.filter (· < s.succ), p j.succ =
                ∑ i ∈ Finset.univ.filter (· < s.succ.succ), p i :=
              (fin_sum_filter_lt_succ s.succ p).symm
            have h2 : (∑ i ∈ Finset.univ.filter (· < s.succ.succ), q i) =
                q 0 + ∑ j ∈ Finset.univ.filter (· < s.succ), q j.succ :=
              fin_sum_filter_lt_succ s.succ q
            have h3 : (∑ j ∈ Finset.univ.filter (· < s.succ), q j.succ) =
                q (Fin.succ 0) + ∑ j ∈ Finset.univ.filter (· < s), q j.succ.succ :=
              fin_sum_filter_lt_succ s (fun j : Fin (m + 1) => q j.succ)
            have h4 : (∑ j ∈ Finset.univ.filter (· < s.succ), q' j) =
                (q 1 + d) + ∑ j ∈ Finset.univ.filter (· < s), q' j.succ :=
              fin_sum_filter_lt_succ s q'
            have hq1_0 : q (Fin.succ 0) = q 1 := rfl
            have hadd_le : p 0 + ∑ j ∈ Finset.univ.filter (· < s.succ), p j.succ ≤
                p 0 + ∑ j ∈ Finset.univ.filter (· < s.succ), q' j := by
              calc
                p 0 + ∑ j ∈ Finset.univ.filter (· < s.succ), p j.succ
                  = ∑ i ∈ Finset.univ.filter (· < s.succ.succ), p i := h1
                _ ≤ ∑ i ∈ Finset.univ.filter (· < s.succ.succ), q i := hpref s.succ.succ
                _ = q 0 + ∑ j ∈ Finset.univ.filter (· < s.succ), q j.succ := h2
                _ = (p 0 + d) + (q 1 + ∑ j ∈ Finset.univ.filter (· < s), q j.succ.succ) := by
                    rw [hq0_eq, h3, hq1_0]
                _ = p 0 + ((q 1 + d) + ∑ j ∈ Finset.univ.filter (· < s), q' j.succ) := by
                    rw [htail]; omega
                _ = p 0 + ∑ j ∈ Finset.univ.filter (· < s.succ), q' j := by rw [h4]
            exact Nat.add_le_add_iff_left.mp hadd_le
      have hih := antitone_prod_pow_le_of_prefix_le (m + 1) (fun j => μ j.succ)
        (fun j => hnn j.succ) (fun i j hij => hanti (Fin.succ_le_succ_iff.mpr hij))
        (fun j => p j.succ) q' hq'_pref hq'_tot
      have hpow_le : μ 1 ^ d ≤ μ 0 ^ d :=
        pow_le_pow_left₀ (hnn 1) (hanti (Fin.zero_le 1)) d
      have hq'_prod : (∏ j : Fin (m + 1), μ j.succ ^ q' j) =
          μ 1 ^ d * ∏ j : Fin (m + 1), μ j.succ ^ q j.succ := by
        rw [Fin.prod_univ_succ (fun j : Fin (m + 1) => μ j.succ ^ q' j),
          Fin.prod_univ_succ (fun j : Fin (m + 1) => μ j.succ ^ q j.succ)]
        have h01 : (μ (0 : Fin (m + 1)).succ) = μ 1 := rfl
        have hq'0 : q' 0 = q 1 + d := rfl
        have hq1_0 : q (Fin.succ 0) = q 1 := rfl
        have htail : (∏ j : Fin m, μ j.succ.succ ^ q' j.succ) =
            ∏ j : Fin m, μ j.succ.succ ^ q j.succ.succ :=
          Finset.prod_congr rfl fun j _ => by simp [q']
        rw [hq'0, h01, hq1_0, htail, pow_add]
        ring
      rw [Fin.prod_univ_succ (fun i : Fin (m + 2) => μ i ^ p i),
        Fin.prod_univ_succ (fun i : Fin (m + 2) => μ i ^ q i)]
      calc
        μ 0 ^ p 0 * ∏ j : Fin (m + 1), μ j.succ ^ p j.succ
          ≤ μ 0 ^ p 0 * ∏ j : Fin (m + 1), μ j.succ ^ q' j :=
            mul_le_mul_of_nonneg_left hih (pow_nonneg (hnn 0) _)
        _ = (μ 0 ^ p 0 * μ 1 ^ d) * ∏ j : Fin (m + 1), μ j.succ ^ q j.succ := by
            rw [hq'_prod]; ring
        _ ≤ (μ 0 ^ p 0 * μ 0 ^ d) * ∏ j : Fin (m + 1), μ j.succ ^ q j.succ := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow_le (pow_nonneg (hnn 0) _)) ?_
            exact Finset.prod_nonneg fun j _ => pow_nonneg (hnn j.succ) _
        _ = μ 0 ^ q 0 * ∏ j : Fin (m + 1), μ j.succ ^ q j.succ := by
            have hadd : p 0 + d = q 0 := by omega
            rw [← pow_add, hadd]

/-- Every finite vector `f : Fin m → ℝ` has a sorting permutation `σ : Equiv.Perm (Fin m)`
with `Antitone (f ∘ σ)`. -/
private theorem exists_descending_perm {m : ℕ} (f : Fin m → ℝ) :
    ∃ σ : Equiv.Perm (Fin m), Antitone (f ∘ σ) := by
  classical
  let score : Equiv.Perm (Fin m) → ℝ := fun σ =>
    ∑ k : Fin m, ((m - k.val : ℕ) : ℝ) * f (σ k)
  obtain ⟨σ, _, hσ_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Equiv.Perm (Fin m)))
    score Finset.univ_nonempty
  refine ⟨σ, fun i j hij => ?_⟩
  rcases eq_or_lt_of_le hij with rfl | hij_lt
  · exact le_rfl
  · let τ : Equiv.Perm (Fin m) := σ * Equiv.swap i j
    have hle : score τ ≤ score σ := hσ_max τ (Finset.mem_univ τ)
    have hdiff : score τ - score σ =
        ((j.val : ℝ) - (i.val : ℝ)) * (f (σ j) - f (σ i)) := by
      have hsub : score τ - score σ =
          ∑ k : Fin m, ((m - k.val : ℕ) : ℝ) * (f (τ k) - f (σ k)) := by
        dsimp only [score]
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hsub]
      have hrest : ∀ k ∈ (Finset.univ : Finset (Fin m)), k ∉ ({i, j} : Finset (Fin m)) →
          ((m - k.val : ℕ) : ℝ) * (f (τ k) - f (σ k)) = 0 := by
        intro k _ hk
        rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        have hτk : τ k = σ k := congrArg σ (Equiv.swap_apply_of_ne_of_ne hk.1 hk.2)
        rw [hτk, sub_self, mul_zero]
      rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin m))) hrest,
        Finset.sum_pair (ne_of_lt hij_lt)]
      have hτi : τ i = σ j := congrArg σ (Equiv.swap_apply_left i j)
      have hτj : τ j = σ i := congrArg σ (Equiv.swap_apply_right i j)
      rw [hτi, hτj, Nat.cast_sub (le_of_lt i.isLt), Nat.cast_sub (le_of_lt j.isLt)]
      ring
    have hpos : (0 : ℝ) < (j.val : ℝ) - (i.val : ℝ) := by
      have hlt : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij_lt
      linarith
    change f (σ j) ≤ f (σ i)
    nlinarith

/-- Orthogonal tail subspace `{w : Fin m → ℝ | ∀ j, j.val < r₀ → dotProduct (v j) w = 0}`. -/
private def orthoTailSubmodule (m r₀ : ℕ) (v : Fin m → Fin m → ℝ) :
    Submodule ℝ (Fin m → ℝ) where
  carrier := { w | ∀ j : Fin m, j.val < r₀ → dotProduct (v j) w = 0 }
  zero_mem' := fun _ _ => dotProduct_zero _
  add_mem' := fun ha hb j hj => by rw [dotProduct_add, ha j hj, hb j hj, add_zero]
  smul_mem' := fun a _ ha j hj => by rw [dotProduct_smul, ha j hj, smul_zero]

/-- Orthonormal vectors `v : Fin m → Fin m → ℝ` span all of `Fin m → ℝ` (nonzero vectors have
a nonzero coordinate) and cut out `orthoTailSubmodule m r₀ v` of exact dimension `m - r₀`. -/
private theorem orthogonal_subspace_finrank {m r₀ : ℕ} (hr₀ : r₀ ≤ m)
    (v : Fin m → Fin m → ℝ)
    (hv : ∀ r s : Fin m, dotProduct (v r) (v s) = if r = s then 1 else 0) :
    (∀ w : Fin m → ℝ, w ≠ 0 → ∃ r : Fin m, dotProduct (v r) w ≠ 0) ∧
      Module.finrank ℝ (orthoTailSubmodule m r₀ v) = m - r₀ := by
  let V : Matrix (Fin m) (Fin m) ℝ := Matrix.of v
  have hVVt : V * Vᵀ = 1 := by
    ext r s
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hdot : (∑ c : Fin m, V r c * Vᵀ c s) = dotProduct (v r) (v s) := rfl
    rw [hdot, hv r s]
  have hVtV : Vᵀ * V = 1 := mul_eq_one_comm.mp hVVt
  have hVw : ∀ (w : Fin m → ℝ) (r : Fin m), (V *ᵥ w) r = dotProduct (v r) w := fun _ _ => rfl
  let L : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun w => V *ᵥ w
      invFun := fun z => Vᵀ *ᵥ z
      map_add' := Matrix.mulVec_add V
      map_smul' := Matrix.mulVec_smul V
      left_inv := fun w => by dsimp only; rw [Matrix.mulVec_mulVec, hVtV, Matrix.one_mulVec]
      right_inv := fun z => by dsimp only; rw [Matrix.mulVec_mulVec, hVVt, Matrix.one_mulVec] }
  have hspan : ∀ w : Fin m → ℝ, w ≠ 0 → ∃ r : Fin m, dotProduct (v r) w ≠ 0 := by
    intro w hw
    by_contra hnone
    push Not at hnone
    have hLw0 : L w = 0 := funext fun r => (hVw w r).trans (hnone r)
    exact hw (L.injective (by rw [hLw0, map_zero]))
  let extY : (Fin (m - r₀) → ℝ) → Fin m → ℝ := fun y j =>
    if hj : r₀ ≤ j.val then y ⟨j.val - r₀, by omega⟩ else 0
  let e : orthoTailSubmodule m r₀ v ≃ₗ[ℝ] (Fin (m - r₀) → ℝ) :=
    { toFun := fun w i => L w.1 ⟨r₀ + i.val, by omega⟩
      invFun := fun y =>
        ⟨L.symm (extY y), by
          intro j hj
          have hL := congrFun (L.apply_symm_apply (extY y)) j
          have hj_not : ¬ r₀ ≤ j.val := Nat.not_le.mpr hj
          change L (L.symm (extY y)) j = 0
          rw [hL]
          dsimp only [extY]
          simp only [hj_not, ↓reduceDIte]⟩
      map_add' := fun w₁ w₂ => funext fun i => by simp [L.map_add]
      map_smul' := fun c w => funext fun i => by simp [L.map_smul]
      left_inv := fun w => by
        refine Subtype.ext (L.injective ?_)
        rw [L.apply_symm_apply]
        ext j
        dsimp only [extY]
        by_cases hj : r₀ ≤ j.val
        · simp only [hj, ↓reduceDIte]
          exact congrArg (L w.1) (Fin.ext (by dsimp only; omega))
        · simp only [hj, ↓reduceDIte]
          exact (w.2 j (Nat.lt_of_not_ge hj)).symm
      right_inv := fun y => by
        ext i
        change L (L.symm (extY y)) ⟨r₀ + i.val, by omega⟩ = y i
        rw [L.apply_symm_apply]
        dsimp only [extY]
        have hge : r₀ ≤ (⟨r₀ + i.val, by omega⟩ : Fin m).val := Nat.le_add_right r₀ i.val
        simp only [hge, ↓reduceDIte]
        exact congrArg y (Fin.ext (by dsimp only; omega)) }
  exact ⟨hspan, e.finrank_eq.trans (Module.finrank_fin_fun ℝ)⟩

/- Objective ratio maximized in Forster's balancing proof:
`|A.det|^{2|I|} / (∏ i, ‖A *ᵥ u i‖_2^2)^m`. -/
private noncomputable def forsterRatio (m : ℕ) {I : Type} [Fintype I] (u : I → Fin m → ℝ)
    (A : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  |A.det| ^ (2 * Fintype.card I) / (∏ i : I, dotProduct (A *ᵥ u i) (A *ᵥ u i)) ^ m

/-- Continuity of `forsterRatio m u` along sequences converging to an invertible limit `Astar`. -/
private theorem forsterRatio_tendsto_of_det_ne_zero {m : ℕ} {I : Type} [Fintype I]
    {u : I → Fin m → ℝ} (hu_ne : ∀ i, u i ≠ 0)
    {As : ℕ → Matrix (Fin m) (Fin m) ℝ} {Astar : Matrix (Fin m) (Fin m) ℝ}
    (hdet : Astar.det ≠ 0)
    (hlim : Tendsto As atTop (nhds Astar)) :
    Tendsto (fun n => forsterRatio m u (As n)) atTop (nhds (forsterRatio m u Astar)) := by
  have hAstar_u : ∀ i : I, Astar *ᵥ u i ≠ 0 := fun i h0 =>
    hu_ne i (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr hdet)) (by simpa using h0))
  have hcont_entry : ∀ r s : Fin m, Continuous (fun A : Matrix (Fin m) (Fin m) ℝ => A r s) :=
    fun r s => (continuous_apply s).comp (continuous_apply r :
      Continuous fun A : Matrix (Fin m) (Fin m) ℝ => A r)
  have hcont_num : Continuous (fun A : Matrix (Fin m) (Fin m) ℝ =>
      |A.det| ^ (2 * Fintype.card I)) :=
    (continuous_abs.comp continuous_id.matrix_det).pow _
  have hcont_den : Continuous (fun A : Matrix (Fin m) (Fin m) ℝ =>
      (∏ i : I, dotProduct (A *ᵥ u i) (A *ᵥ u i)) ^ m) := by
    simp only [dotProduct, Matrix.mulVec]
    refine (continuous_finsetProd _ fun i _ => ?_).pow _
    refine continuous_finsetSum _ fun r _ => Continuous.mul ?_ ?_ <;>
      exact continuous_finsetSum _ fun s _ => (hcont_entry r s).mul continuous_const
  have hden_ne : (∏ i : I, dotProduct (Astar *ᵥ u i) (Astar *ᵥ u i)) ^ m ≠ 0 :=
    pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ =>
      fun h0 => hAstar_u i (dotProduct_self_eq_zero.mp h0))
  exact (hcont_num.continuousAt.tendsto.comp hlim).div
    (hcont_den.continuousAt.tendsto.comp hlim) hden_ne

/-- Boundedness of `forsterRatio m u` on `S_unit := {A ∈ frobSphere m | ∀ i, A *ᵥ u i ≠ 0}`,
derived from singularity decay `hdecay`. -/
private theorem forster_bounded_on_sphere_of_decay {m : ℕ} {I : Type} [Fintype I]
    {u : I → Fin m → ℝ} (hu_ne : ∀ i, u i ≠ 0)
    (hdecay : ∀ (As : ℕ → Matrix (Fin m) (Fin m) ℝ) (Astar : Matrix (Fin m) (Fin m) ℝ),
      (∀ n, As n ∈ frobSphere m) → (∀ n i, As n *ᵥ u i ≠ 0) →
      Astar ∈ frobSphere m → Astar.det = 0 →
      Tendsto As atTop (nhds Astar) →
      Tendsto (fun n => forsterRatio m u (As n)) atTop (nhds 0)) :
    BddAbove (forsterRatio m u '' { A : Matrix (Fin m) (Fin m) ℝ |
      A ∈ frobSphere m ∧ ∀ i, A *ᵥ u i ≠ 0 }) := by
  have : FirstCountableTopology (Matrix (Fin m) (Fin m) ℝ) :=
    inferInstanceAs (FirstCountableTopology (Fin m → Fin m → ℝ))
  by_contra hnb
  rw [not_bddAbove_iff] at hnb
  have hnb' : ∀ n : ℕ, ∃ A : Matrix (Fin m) (Fin m) ℝ,
      (A ∈ frobSphere m ∧ ∀ i, A *ᵥ u i ≠ 0) ∧ (n + 1 : ℝ) < forsterRatio m u A := by
    intro n
    obtain ⟨y, ⟨A, hA, rfl⟩, hy⟩ := hnb (n + 1 : ℝ)
    exact ⟨A, hA, hy⟩
  choose As hAs_mem hAs_gt using hnb'
  obtain ⟨Astar, hAstar_mem, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_frobSphere m).tendsto_subseq (fun n => (hAs_mem n).1)
  have hAstar_det0 : Astar.det = 0 := by
    by_contra hne
    have hlim_ratio := forsterRatio_tendsto_of_det_ne_zero hu_ne hne hφ_lim
    obtain ⟨K, hK⟩ := eventually_atTop.mp
      (hlim_ratio.eventually (gt_mem_nhds (by linarith : forsterRatio m u Astar < forsterRatio m u Astar + 1)))
    let hk_big := Nat.ceil (forsterRatio m u Astar + 1)
    have hge : hk_big ≤ φ (max K hk_big) := le_trans (le_max_right K hk_big) (hφ_mono.id_le _)
    have h1 := hK (max K hk_big) (le_max_left K hk_big)
    have h2 := hAs_gt (φ (max K hk_big))
    have h3 : forsterRatio m u Astar + 1 ≤ (φ (max K hk_big) : ℝ) + 1 := by
      have hceil := Nat.le_ceil (forsterRatio m u Astar + 1)
      have hge' : (hk_big : ℝ) ≤ (φ (max K hk_big) : ℝ) := by exact_mod_cast hge
      linarith
    dsimp only [Function.comp_def] at h1
    linarith
  have hlim0 := hdecay (fun n => As (φ n)) Astar (fun n => (hAs_mem (φ n)).1)
    (fun n i => (hAs_mem (φ n)).2 i) hAstar_mem hAstar_det0 hφ_lim
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hlim0.eventually (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1)))
  have h1 := hK K (le_refl K)
  have h2 := hAs_gt (φ K)
  have h3 : (1 : ℝ) ≤ (φ K : ℝ) + 1 := by
    have : (0 : ℝ) ≤ φ K := Nat.cast_nonneg _
    linarith
  linarith

/-- Witness `(Real.sqrt m)⁻¹ • 1` lies on `frobSphere m` and satisfies `A₀ *ᵥ u i ≠ 0` and
`0 < forsterRatio m u A₀`. -/
private theorem frobSphere_base_witness {m : ℕ} (hm : 1 ≤ m) {I : Type} [Fintype I]
    {u : I → Fin m → ℝ} (hu_ne : ∀ i, u i ≠ 0) :
    let A₀ : Matrix (Fin m) (Fin m) ℝ := (Real.sqrt m)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ)
    A₀ ∈ frobSphere m ∧ (∀ i, A₀ *ᵥ u i ≠ 0) ∧ 0 < forsterRatio m u A₀ := by
  intro A₀
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hA₀_frob : A₀ ∈ frobSphere m := by
    change frobNormSq m A₀ = 1
    dsimp only [frobNormSq]
    have hrw : ∀ r s : Fin m, A₀ r s ^ 2 = if r = s then (m : ℝ)⁻¹ else 0 := by
      intro r s
      dsimp only [A₀, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
      by_cases hrs : r = s
      · subst hrs; simp [inv_pow, Real.sq_sqrt (le_of_lt hm_pos)]
      · simp [hrs]
    simp_rw [hrw]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_inv_cancel₀ (ne_of_gt hm_pos)]
  have hA₀_u : ∀ i : I, A₀ *ᵥ u i ≠ 0 := by
    intro i h0
    have h1 : (Real.sqrt m)⁻¹ • u i = 0 := by
      rwa [show A₀ = (Real.sqrt m)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) from rfl,
        Matrix.smul_mulVec, Matrix.one_mulVec] at h0
    rcases smul_eq_zero.mp h1 with hinv | hu0
    · exact inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr hm_pos)) hinv
    · exact hu_ne i hu0
  have hA₀_pos : 0 < forsterRatio m u A₀ := by
    have hdet0 : A₀.det ≠ 0 := by
      rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
      exact pow_ne_zero _ (inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr hm_pos)))
    have hden0 : 0 < (∏ i : I, dotProduct (A₀ *ᵥ u i) (A₀ *ᵥ u i)) ^ m :=
      pow_pos (Finset.prod_pos fun i _ => lt_of_le_of_ne
        (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
        (fun h0 => hA₀_u i (dotProduct_self_eq_zero.mp h0.symm))) _
    exact div_pos (pow_pos (abs_pos.mpr hdet0) _) hden0
  exact ⟨hA₀_frob, hA₀_u, hA₀_pos⟩

open Classical in
/-- **Forster Decay Along Singular Matrix Limits (`forster_tendsto_zero_of_det_zero`):**
If `(A_n)` converges to a singular matrix `A^*` (`A^*.det = 0`) on the Frobenius unit sphere
with `∀ n i, A_n *ᵥ u i ≠ 0`, under the tight subspace-stability hypothesis
`∀ U, 0 < dim U < m → c · #{i | u i ∈ U} < dim U` and `c · |I| = m`, then
`|A_n.det|^{2|I|} / (∏ i, ‖A_n u i‖_2^2)^m → 0`. -/
private theorem forster_tendsto_zero_of_det_zero (m : ℕ) (hm : 1 ≤ m)
    (I : Type) [Fintype I] [Nonempty I] (u : I → Fin m → ℝ) (c : ℝ)
    (hc : 0 < c) (hu_ne : ∀ i, u i ≠ 0)
    (hcm : c * (Fintype.card I : ℝ) = m)
    (hstab : ∀ U : Submodule ℝ (Fin m → ℝ), 0 < Module.finrank ℝ U → Module.finrank ℝ U < m →
      c * ((Finset.univ.filter fun i => u i ∈ U).card : ℝ) < (Module.finrank ℝ U : ℝ))
    (As : ℕ → Matrix (Fin m) (Fin m) ℝ) (Astar : Matrix (Fin m) (Fin m) ℝ)
    (hAs_frob : ∀ n, As n ∈ frobSphere m) (hAs_u : ∀ n i, As n *ᵥ u i ≠ 0)
    (_hAstar_frob : Astar ∈ frobSphere m) (hAstar_det : Astar.det = 0)
    (hlim : Tendsto As atTop (nhds Astar)) :
    Tendsto (fun n => forsterRatio m u (As n)) atTop (nhds 0) := by
  classical
  have : FirstCountableTopology (Fin m → Fin m → ℝ) := inferInstance
  by_contra hnt
  rw [Metric.tendsto_atTop] at hnt
  push Not at hnt
  obtain ⟨ε, hε, hfreq⟩ := hnt
  have hratio_nn : ∀ A : Matrix (Fin m) (Fin m) ℝ, 0 ≤ forsterRatio m u A := fun A =>
    div_nonneg (pow_nonneg (abs_nonneg _) _)
      (pow_nonneg (Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _) _)
  have hnext : ∀ n : ℕ, ∃ k : ℕ, n + 1 ≤ k ∧ ε ≤ forsterRatio m u (As k) := by
    intro n
    obtain ⟨k, hk_ge, hk_dist⟩ := hfreq (n + 1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hratio_nn (As k))] at hk_dist
    exact ⟨k, hk_ge, hk_dist⟩
  let φ0 : ℕ → ℕ := Nat.rec (Classical.choose (hfreq 0))
    fun _ prev => Classical.choose (hnext prev)
  have hφ0_mono : StrictMono φ0 := strictMono_nat_of_lt_succ fun n =>
    (Classical.choose_spec (hnext (φ0 n))).1
  have hφ0_ge : ∀ n : ℕ, ε ≤ forsterRatio m u (As (φ0 n)) := fun n => by
    cases n with
    | zero =>
        have h := (Classical.choose_spec (hfreq 0)).2
        have h0 : φ0 0 = Classical.choose (hfreq 0) := rfl
        rw [h0]
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hratio_nn (As (Classical.choose (hfreq 0))))] at h
    | succ n => exact (Classical.choose_spec (hnext (φ0 n))).2
  let B : ℕ → Matrix (Fin m) (Fin m) ℝ := fun k => As (φ0 k)
  have hB_lim : Tendsto B atTop (nhds Astar) := hlim.comp hφ0_mono.tendsto_atTop
  -- Diagonalize `(B k)ᵀ * B k` with descending eigenvalues `μ k` and orthonormal eigenvectors `v k`.
  let G : ℕ → Matrix (Fin m) (Fin m) ℝ := fun k => (B k)ᵀ * B k
  let hG_psd : ∀ k, (G k).PosSemidef := fun k => transpose_mul_self_posSemidef (B k)
  let hG_herm : ∀ k, (G k).IsHermitian := fun k => (hG_psd k).isHermitian
  choose σ hσ_anti using fun k => exists_descending_perm (hG_herm k).eigenvalues
  let μ : ℕ → Fin m → ℝ := fun k r => (hG_herm k).eigenvalues (σ k r)
  let U : ℕ → Matrix (Fin m) (Fin m) ℝ := fun k =>
    ((hG_herm k).eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)
  let v : ℕ → Fin m → Fin m → ℝ := fun k r j => U k j (σ k r)
  have hμ_nn : ∀ k r, 0 ≤ μ k r := fun k r => (hG_psd k).eigenvalues_nonneg (σ k r)
  have hμ_anti : ∀ k, Antitone (μ k) := hσ_anti
  have hUtU : ∀ k, (U k)ᵀ * U k = 1 := fun k => by
    have hu := Matrix.mem_unitaryGroup_iff'.mp (hG_herm k).eigenvectorUnitary.prop
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hu
  have hv_orth : ∀ (k : ℕ) (r s : Fin m), dotProduct (v k r) (v k s) = if r = s then 1 else 0 := by
    intro k r s
    have hdot : dotProduct (v k r) (v k s) = ((U k)ᵀ * U k) (σ k r) (σ k s) := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.transpose_apply]
    rw [hdot, hUtU k, Matrix.one_apply]
    simp only [(σ k).injective.eq_iff]
  have hsp : ∀ k, G k = U k * Matrix.diagonal (hG_herm k).eigenvalues * (U k)ᵀ := fun k => by
    simpa [U, conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using
      (hG_herm k).spectral_theorem
  have hμ_sum : ∀ k, (∑ r : Fin m, μ k r) = 1 := fun k => by
    have htr1 : (∑ r : Fin m, μ k r) = (Matrix.diagonal (hG_herm k).eigenvalues).trace := by
      rw [Matrix.trace_diagonal]
      exact Fintype.sum_equiv (σ k) _ _ (fun _ => rfl)
    have htr2 : (Matrix.diagonal (hG_herm k).eigenvalues).trace = (G k).trace := by
      calc
        (Matrix.diagonal (hG_herm k).eigenvalues).trace
          = (Matrix.diagonal (hG_herm k).eigenvalues * ((U k)ᵀ * U k)).trace := by
            rw [hUtU k, Matrix.mul_one]
        _ = (U k * Matrix.diagonal (hG_herm k).eigenvalues * (U k)ᵀ).trace := by
            rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]; simp [Matrix.mul_assoc]
        _ = (G k).trace := by rw [← hsp k]
    have htr3 : (G k).trace = frobNormSq m (B k) := by
      simp only [G, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, frobNormSq]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => by ring
    rw [htr1, htr2, htr3]
    exact hAs_frob (φ0 k)
  have hμ_prod : ∀ k, (∏ r : Fin m, μ k r) = (B k).det ^ 2 := fun k => by
    have hdet_eq : (G k).det = ∏ i : Fin m, (hG_herm k).eigenvalues i := by
      simpa using (hG_herm k).det_eq_prod_eigenvalues
    rw [Fintype.prod_equiv (σ k) _ _ (fun _ => rfl), ← hdet_eq]
    dsimp only [G]
    rw [Matrix.det_mul, Matrix.det_transpose, sq]
  have hB_norm : ∀ k (w : Fin m → ℝ),
      dotProduct (B k *ᵥ w) (B k *ᵥ w) = ∑ r : Fin m, μ k r * dotProduct (v k r) w ^ 2 := by
    intro k w
    have hquad : dotProduct (B k *ᵥ w) (B k *ᵥ w) = dotProduct w (G k *ᵥ w) := by
      calc
        dotProduct (B k *ᵥ w) (B k *ᵥ w) = dotProduct ((B k *ᵥ w) ᵥ* B k) w :=
          Matrix.dotProduct_mulVec _ _ _
        _ = dotProduct ((B k)ᵀ *ᵥ (B k *ᵥ w)) w := by rw [← Matrix.mulVec_transpose]
        _ = dotProduct w (G k *ᵥ w) := by dsimp only [G]; rw [Matrix.mulVec_mulVec, dotProduct_comm]
    let z : Fin m → ℝ := (U k)ᵀ *ᵥ w
    have hz_eq : ∀ r : Fin m, z (σ k r) = dotProduct (v k r) w := fun r => rfl
    calc
      dotProduct (B k *ᵥ w) (B k *ᵥ w) = dotProduct w (G k *ᵥ w) := hquad
      _ = dotProduct w ((U k * Matrix.diagonal (hG_herm k).eigenvalues * (U k)ᵀ) *ᵥ w) := by
          conv_lhs => rw [hsp k]
      _ = dotProduct w (U k *ᵥ (Matrix.diagonal (hG_herm k).eigenvalues *ᵥ z)) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = dotProduct z (Matrix.diagonal (hG_herm k).eigenvalues *ᵥ z) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = ∑ j : Fin m, (hG_herm k).eigenvalues j * z j ^ 2 := by
          simp only [dotProduct, Matrix.mulVec_diagonal]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ r : Fin m, μ k r * dotProduct (v k r) w ^ 2 := by
          refine (Fintype.sum_equiv (σ k)
            (fun r => μ k r * dotProduct (v k r) w ^ 2)
            (fun j => (hG_herm k).eigenvalues j * z j ^ 2) fun r => ?_).symm
          dsimp only [μ]; rw [hz_eq r]
  -- Extract a convergent subsequence of orthonormal frames `v (φ n) → vstar`.
  let box : Set (Fin m → Fin m → ℝ) :=
    Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (-1 : ℝ) 1
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hv_box : ∀ k, v k ∈ box := fun k r _ j _ => by
    have hle1 : v k r j ^ 2 ≤ 1 := by
      have hsum : (∑ t : Fin m, v k r t ^ 2) = 1 := by
        have h1 : (∑ t : Fin m, v k r t ^ 2) = dotProduct (v k r) (v k r) :=
          Finset.sum_congr rfl fun t _ => sq (v k r t)
        rw [h1, hv_orth k r r, ite_eq_left' _ _ rfl]
      exact (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans_eq hsum
    exact abs_le.mp (by nlinarith [abs_nonneg (v k r j), sq_abs (v k r j)])
  obtain ⟨vstar, _, φ, hφ_mono, hφ_lim⟩ := hbox.tendsto_subseq hv_box
  have hvs_orth : ∀ r s : Fin m, dotProduct (vstar r) (vstar s) = if r = s then 1 else 0 := by
    intro r s
    have ht_v : ∀ p j : Fin m, Tendsto (fun n => v (φ n) p j) atTop (nhds (vstar p j)) :=
      fun p j => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hφ_lim p) j
    have hdot_lim : Tendsto (fun n => dotProduct (v (φ n) r) (v (φ n) s))
        atTop (nhds (dotProduct (vstar r) (vstar s))) :=
      tendsto_finsetSum _ fun j _ => (ht_v r j).mul (ht_v s j)
    have hconst : Tendsto (fun n => dotProduct (v (φ n) r) (v (φ n) s))
        atTop (nhds (if r = s then (1 : ℝ) else 0)) := by
      have hrw : (fun n => dotProduct (v (φ n) r) (v (φ n) s)) =
          fun _ => if r = s then (1 : ℝ) else 0 := funext fun n => hv_orth (φ n) r s
      rw [hrw]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hdot_lim hconst
  have hspan : ∀ w : Fin m → ℝ, w ≠ 0 → ∃ r : Fin m, dotProduct (vstar r) w ≠ 0 :=
    (orthogonal_subspace_finrank (le_refl m) vstar hvs_orth).1
  -- Map each vector `u i` to its first nonzero coordinate `k_idx i` in the limiting frame `vstar`.
  have hasCoord : ∀ i : I, ∃ idx : ℕ, ∃ hidx : idx < m, dotProduct (vstar ⟨idx, hidx⟩) (u i) ≠ 0 := by
    intro i
    obtain ⟨r, hr⟩ := hspan (u i) (hu_ne i)
    exact ⟨r.val, r.isLt, by simpa using hr⟩
  let k_idx : I → Fin m := fun i =>
    ⟨Nat.find (hasCoord i), (Nat.find_spec (hasCoord i)).1⟩
  have hk_ne : ∀ i : I, dotProduct (vstar (k_idx i)) (u i) ≠ 0 := fun i =>
    (Nat.find_spec (hasCoord i)).2
  have hk_lt : ∀ i : I, ∀ j : Fin m, j < k_idx i → dotProduct (vstar j) (u i) = 0 := by
    intro i j hj
    by_contra h0
    exact Nat.find_min (hasCoord i) (Fin.lt_def.mp hj) ⟨j.isLt, by simpa using h0⟩
  -- Uniform lower bound `c0 ≤ (v (φ n) (k_idx i) ⬝ᵥ u i)^2` for large `n`.
  let c0 : ℝ := Finset.univ.inf' Finset.univ_nonempty
    fun i : I => dotProduct (vstar (k_idx i)) (u i) ^ 2 / 2
  have hc0_pos : 0 < c0 := by
    rw [Finset.lt_inf'_iff]
    intro i _
    exact div_pos (sq_pos_of_ne_zero (hk_ne i)) zero_lt_two
  have hev_i : ∀ i : I, ∃ Ni : ℕ, ∀ n, Ni ≤ n →
      c0 ≤ dotProduct (v (φ n) (k_idx i)) (u i) ^ 2 := by
    intro i
    have hlt_c0 : c0 < dotProduct (vstar (k_idx i)) (u i) ^ 2 := by
      have hle := Finset.inf'_le (f := fun j : I => dotProduct (vstar (k_idx j)) (u j) ^ 2 / 2)
        (Finset.mem_univ i)
      have hpos := sq_pos_of_ne_zero (hk_ne i)
      dsimp only [c0] at hle ⊢
      linarith
    have hdot_lim : Tendsto (fun n => dotProduct (v (φ n) (k_idx i)) (u i) ^ 2)
        atTop (nhds (dotProduct (vstar (k_idx i)) (u i) ^ 2)) :=
      (tendsto_finsetSum _ fun j _ =>
        ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hφ_lim (k_idx i)) j).mul_const (u i j))).pow 2
    exact eventually_atTop.mp (hdot_lim.eventually (Ici_mem_nhds hlt_c0))
  choose Ns hNs using hev_i
  let N0 : ℕ := Finset.univ.sup Ns
  -- Partition `I` by `k_idx` and verify the majorization exponent condition via `hstab`.
  let a : Fin m → ℕ := fun r => (Finset.univ.filter fun i : I => k_idx i = r).card
  have hsum_filter_a : ∀ P : Fin m → Prop, ∀ [DecidablePred P],
      (∑ r ∈ Finset.univ.filter P, a r) = (Finset.univ.filter fun i : I => P (k_idx i)).card := by
    intro P _
    simp only [a, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hrw : (∑ r ∈ Finset.univ.filter P, if k_idx i = r then (1 : ℕ) else 0) =
        ∑ r ∈ Finset.univ.filter P, if r = k_idx i then (1 : ℕ) else 0 :=
      Finset.sum_congr rfl fun r _ => by
        by_cases h : k_idx i = r
        · subst h; simp
        · simp [h, Ne.symm h]
    rw [hrw, Finset.sum_ite_eq']
    simp
  have ha_tot : (∑ r : Fin m, a r) = Fintype.card I := by
    have h := hsum_filter_a (fun _ => True)
    simpa using h
  let m_last : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
  let p : Fin m → ℕ := fun r => Fintype.card I + if r.val = 0 then 1 else 0
  let q : Fin m → ℕ := fun r => m * a r + if r.val = m - 1 then 1 else 0
  have hp_sum_ind : (∑ r : Fin m, if r.val = 0 then (1 : ℕ) else 0) = 1 := by
    have hval : (∑ r : Fin m, if (0 : ℕ) = r.val then (1 : ℕ) else 0) = 1 := by
      have hrw : (∑ r : Fin m, if r = (⟨0, hm⟩ : Fin m) then (1 : ℕ) else 0) = 1 := by simp
      rw [← hrw]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hr : r = ⟨0, hm⟩
      · subst hr; simp
      · have hne : (0 : ℕ) ≠ r.val := fun h => hr (Fin.ext h.symm)
        simp [hr, hne]
    simpa [eq_comm] using hval
  have hq_sum_ind : (∑ r : Fin m, if r.val = m - 1 then (1 : ℕ) else 0) = 1 := by
    have hrw : (∑ r : Fin m, if r = m_last then (1 : ℕ) else 0) = 1 := by simp
    rw [← hrw]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : r = m_last
    · subst hr; simp [m_last]
    · have hne : r.val ≠ m - 1 := fun h => hr (Fin.ext h)
      simp [hr, hne]
  have hpq_tot : (∑ r : Fin m, p r) = ∑ r : Fin m, q r := by
    dsimp only [p, q]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum, ha_tot, hp_sum_ind, hq_sum_ind]
  have hpq_pref : ∀ t : Fin m,
      (∑ r ∈ Finset.univ.filter (· < t), p r) ≤
        ∑ r ∈ Finset.univ.filter (· < t), q r := by
    intro t
    by_cases ht0 : t.val = 0
    · have ht_eq : t = ⟨0, hm⟩ := Fin.ext ht0
      subst ht_eq
      have hemp : (Finset.univ.filter (· < (⟨0, hm⟩ : Fin m))) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun r hr =>
          Nat.not_lt_zero r.val (Fin.lt_def.mp (Finset.mem_filter.mp hr).2)
      simp [hemp]
    · have ht_pos : 0 < t.val := Nat.pos_of_ne_zero ht0
      have hcard_flt : (Finset.univ.filter (· < t)).card = t.val := by
        have hbij : Finset.univ.filter (· < t) =
            Finset.map (Fin.castLEEmb (le_of_lt t.isLt)) (Finset.univ : Finset (Fin t.val)) := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Fin.castLEEmb_apply, Fin.lt_def]
          constructor
          · intro hrt; exact ⟨⟨r.val, hrt⟩, Fin.ext rfl⟩
          · rintro ⟨s, rfl⟩; exact s.isLt
        rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      have hp_flt : (∑ r ∈ Finset.univ.filter (· < t), p r) = t.val * Fintype.card I + 1 := by
        dsimp only [p]
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hcard_flt]
        have h1 : (∑ r ∈ Finset.univ.filter (· < t), if r.val = 0 then (1 : ℕ) else 0) = 1 := by
          have h0_mem : (⟨0, hm⟩ : Fin m) ∈ Finset.univ.filter (· < t) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr ht_pos⟩
          have hrw : (∑ r ∈ Finset.univ.filter (· < t),
              if r.val = 0 then (1 : ℕ) else 0) =
              ∑ r ∈ Finset.univ.filter (· < t), if r = (⟨0, hm⟩ : Fin m) then (1 : ℕ) else 0 :=
            Finset.sum_congr rfl fun r _ => by
              by_cases hr : r = ⟨0, hm⟩
              · subst hr; simp
              · have hne : r.val ≠ 0 := fun h => hr (Fin.ext h)
                simp [hr, hne]
          rw [hrw, Finset.sum_ite_eq', ite_eq_left' _ _ h0_mem]
        rw [h1]
      have hq_flt : (∑ r ∈ Finset.univ.filter (· < t), q r) =
          m * ∑ r ∈ Finset.univ.filter (· < t), a r := by
        dsimp only [q]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        have h0 : (∑ r ∈ Finset.univ.filter (· < t), if r.val = m - 1 then (1 : ℕ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun r hr => ?_
          have hr_lt : r.val < t.val := Fin.lt_def.mp (Finset.mem_filter.mp hr).2
          have hne : r.val ≠ m - 1 := by have := t.isLt; omega
          simp [hne]
        rw [h0, add_zero]
      let n_ge : ℕ := (Finset.univ.filter fun i : I => t ≤ k_idx i).card
      have hpart_I : (∑ r ∈ Finset.univ.filter (· < t), a r) + n_ge = Fintype.card I := by
        rw [hsum_filter_a (· < t)]
        simp only [n_ge, Finset.card_filter, ← Finset.sum_add_distrib]
        have heq1 : ∀ i : I,
            (if k_idx i < t then (1 : ℕ) else 0) + (if t ≤ k_idx i then (1 : ℕ) else 0) = 1 :=
          fun i => by
            rcases lt_or_ge (k_idx i) t with hlt | hge
            · simp [hlt, not_le.mpr hlt]
            · simp [hge, not_lt.mpr hge]
        simp_rw [heq1, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
      let Ft : Submodule ℝ (Fin m → ℝ) := orthoTailSubmodule m t.val vstar
      have hFt_dim : Module.finrank ℝ Ft = m - t.val :=
        (orthogonal_subspace_finrank (le_of_lt t.isLt) vstar hvs_orth).2
      have hFt_pos : 0 < Module.finrank ℝ Ft := by rw [hFt_dim]; exact Nat.sub_pos_of_lt t.isLt
      have hFt_lt : Module.finrank ℝ Ft < m := by rw [hFt_dim]; omega
      have hn_ge_le : n_ge ≤ (Finset.univ.filter fun i : I => u i ∈ Ft).card := by
        refine Finset.card_le_card fun i hi => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        intro j hj
        exact hk_lt i j (Fin.lt_def.mpr (lt_of_lt_of_le hj (Fin.le_def.mp hi)))
      have hstab_Ft : c * (n_ge : ℝ) < ((m - t.val : ℕ) : ℝ) := by
        have h1 : c * (n_ge : ℝ) ≤ c * ((Finset.univ.filter fun i : I => u i ∈ Ft).card : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hn_ge_le) (le_of_lt hc)
        have h2 := hstab Ft hFt_pos hFt_lt
        rw [hFt_dim] at h2
        exact h1.trans_lt h2
      have hmul_lt : (m : ℝ) * (n_ge : ℝ) < ((m - t.val : ℕ) : ℝ) * (Fintype.card I : ℝ) := by
        have hIpos : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
        calc
          (m : ℝ) * (n_ge : ℝ) = (c * (Fintype.card I : ℝ)) * (n_ge : ℝ) := by rw [hcm]
          _ = (c * (n_ge : ℝ)) * (Fintype.card I : ℝ) := by ring
          _ < ((m - t.val : ℕ) : ℝ) * (Fintype.card I : ℝ) := mul_lt_mul_of_pos_right hstab_Ft hIpos
      have hnat_lt : m * n_ge < (m - t.val) * Fintype.card I := by exact_mod_cast hmul_lt
      have hdiff_mul : t.val * Fintype.card I + 1 ≤ m * (∑ r ∈ Finset.univ.filter (· < t), a r) := by
        have hsub : (m - t.val) * Fintype.card I = m * Fintype.card I - t.val * Fintype.card I :=
          Nat.sub_mul m t.val (Fintype.card I)
        have hsub2 : m * (∑ r ∈ Finset.univ.filter (· < t), a r) + m * n_ge = m * Fintype.card I := by
          rw [← mul_add, hpart_I]
        omega
      rw [hp_flt, hq_flt]
      exact hdiff_mul
  -- Bound `forsterRatio m u (B (φ n)) ≤ C * μ (φ n) m_last` for `n ≥ N0`.
  have hprod_fiber : ∀ k, ∏ i : I, μ k (k_idx i) = ∏ r : Fin m, μ k r ^ a r := fun k => by
    have hgen : ∀ s : Finset I,
        ∏ i ∈ s, μ k (k_idx i) = ∏ r : Fin m, μ k r ^ (s.filter fun i => k_idx i = r).card := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
          rw [Finset.prod_insert hi, ih]
          rw [← Finset.mul_prod_erase Finset.univ
              (fun r => μ k r ^ (s.filter fun j => k_idx j = r).card) (Finset.mem_univ (k_idx i)),
            ← Finset.mul_prod_erase Finset.univ
              (fun r => μ k r ^ ((insert i s).filter fun j => k_idx j = r).card)
              (Finset.mem_univ (k_idx i))]
          have hi_not : i ∉ s.filter (fun j => k_idx j = k_idx i) := fun h =>
            hi (Finset.mem_filter.mp h).1
          have hcard_hit : ((insert i s).filter fun j => k_idx j = k_idx i).card =
              (s.filter fun j => k_idx j = k_idx i).card + 1 := by
            rw [Finset.filter_insert, ite_eq_left' _ _ rfl, Finset.card_insert_of_notMem hi_not]
          have hrest_eq : (∏ r ∈ Finset.univ.erase (k_idx i),
              μ k r ^ (s.filter fun j => k_idx j = r).card) =
              ∏ r ∈ Finset.univ.erase (k_idx i),
              μ k r ^ ((insert i s).filter fun j => k_idx j = r).card := by
            refine Finset.prod_congr rfl fun r hr => ?_
            have hne : k_idx i ≠ r := (Finset.mem_erase.mp hr).1.symm
            rw [Finset.filter_insert, ite_eq_right' _ _ hne]
          rw [hcard_hit, pow_succ', hrest_eq]
          ring
    exact hgen Finset.univ
  have hratio_bnd : ∀ n, N0 ≤ n →
      forsterRatio m u (B (φ n)) ≤ ((m : ℝ) / c0 ^ (m * Fintype.card I)) * μ (φ n) m_last := by
    intro n hn
    have hmaj := antitone_prod_pow_le_of_prefix_le m (μ (φ n)) (hμ_nn (φ n)) (hμ_anti (φ n))
      p q hpq_pref hpq_tot
    have hp_prod : (∏ r : Fin m, μ (φ n) r ^ p r) =
        μ (φ n) ⟨0, hm⟩ * |(B (φ n)).det| ^ (2 * Fintype.card I) := by
      have h1 : ∀ r : Fin m, μ (φ n) r ^ p r =
          μ (φ n) r ^ Fintype.card I * (if r = ⟨0, hm⟩ then μ (φ n) ⟨0, hm⟩ else 1) := fun r => by
        dsimp only [p]
        by_cases hr : r = ⟨0, hm⟩
        · subst hr; simp [pow_add]
        · have hne : r.val ≠ 0 := fun h => hr (Fin.ext h)
          simp [hr, hne]
      rw [Finset.prod_congr rfl (fun r _ => h1 r), Finset.prod_mul_distrib,
        Finset.prod_ite_eq', ite_eq_left' _ _ (Finset.mem_univ _), Finset.prod_pow, hμ_prod (φ n),
        ← sq_abs ((B (φ n)).det), ← pow_mul, mul_comm]
    have hq_prod : (∏ r : Fin m, μ (φ n) r ^ q r) =
        μ (φ n) m_last * ∏ r : Fin m, μ (φ n) r ^ (m * a r) := by
      have h1 : ∀ r : Fin m, μ (φ n) r ^ q r =
          μ (φ n) r ^ (m * a r) * (if r = m_last then μ (φ n) m_last else 1) := fun r => by
        dsimp only [q]
        by_cases hr : r = m_last
        · subst hr; simp [m_last, pow_add]
        · have hne : r.val ≠ m - 1 := fun h => hr (Fin.ext h)
          simp [hr, hne]
      rw [Finset.prod_congr rfl (fun r _ => h1 r), Finset.prod_mul_distrib,
        Finset.prod_ite_eq', ite_eq_left' _ _ (Finset.mem_univ _)]
      ring
    rw [hp_prod, hq_prod] at hmaj
    have hμ0_lb : 1 ≤ (m : ℝ) * μ (φ n) ⟨0, hm⟩ := by
      calc
        (1 : ℝ) = ∑ r : Fin m, μ (φ n) r := (hμ_sum (φ n)).symm
        _ ≤ ∑ _ : Fin m, μ (φ n) ⟨0, hm⟩ :=
            Finset.sum_le_sum fun r _ => hμ_anti (φ n) (Fin.le_def.mpr (Nat.zero_le r.val))
        _ = (m : ℝ) * μ (φ n) ⟨0, hm⟩ := by simp [Finset.card_univ, Fintype.card_fin]
    have hlhs_le : |(B (φ n)).det| ^ (2 * Fintype.card I) ≤
        (m : ℝ) * μ (φ n) m_last * ∏ r : Fin m, μ (φ n) r ^ (m * a r) := by
      have h1 : |(B (φ n)).det| ^ (2 * Fintype.card I) ≤
          ((m : ℝ) * μ (φ n) ⟨0, hm⟩) * |(B (φ n)).det| ^ (2 * Fintype.card I) :=
        le_mul_of_one_le_left (pow_nonneg (abs_nonneg _) _) hμ0_lb
      have h2 : (m : ℝ) * (μ (φ n) ⟨0, hm⟩ * |(B (φ n)).det| ^ (2 * Fintype.card I)) ≤
          (m : ℝ) * (μ (φ n) m_last * ∏ r : Fin m, μ (φ n) r ^ (m * a r)) :=
        mul_le_mul_of_nonneg_left hmaj (Nat.cast_nonneg m)
      linarith
    have hterm_i : ∀ i : I, c0 * μ (φ n) (k_idx i) ≤
        dotProduct (B (φ n) *ᵥ u i) (B (φ n) *ᵥ u i) := by
      intro i
      have hi_le : c0 ≤ dotProduct (v (φ n) (k_idx i)) (u i) ^ 2 :=
        hNs i n ((Finset.le_sup (f := Ns) (Finset.mem_univ i)).trans hn)
      calc
        c0 * μ (φ n) (k_idx i)
          ≤ dotProduct (v (φ n) (k_idx i)) (u i) ^ 2 * μ (φ n) (k_idx i) :=
            mul_le_mul_of_nonneg_right hi_le (hμ_nn (φ n) (k_idx i))
        _ = μ (φ n) (k_idx i) * dotProduct (v (φ n) (k_idx i)) (u i) ^ 2 := mul_comm _ _
        _ ≤ ∑ r : Fin m, μ (φ n) r * dotProduct (v (φ n) r) (u i) ^ 2 :=
            Finset.single_le_sum (f := fun r => μ (φ n) r * dotProduct (v (φ n) r) (u i) ^ 2)
              (fun r _ => mul_nonneg (hμ_nn (φ n) r) (sq_nonneg _))
              (Finset.mem_univ (k_idx i))
        _ = dotProduct (B (φ n) *ᵥ u i) (B (φ n) *ᵥ u i) := (hB_norm (φ n) (u i)).symm
    have hprod_lb : c0 ^ (m * Fintype.card I) * ∏ r : Fin m, μ (φ n) r ^ (m * a r) ≤
        (∏ i : I, dotProduct (B (φ n) *ᵥ u i) (B (φ n) *ᵥ u i)) ^ m := by
      have hprod1 : (∏ _i : I, c0) * (∏ i : I, μ (φ n) (k_idx i)) ≤
          ∏ i : I, dotProduct (B (φ n) *ᵥ u i) (B (φ n) *ᵥ u i) := by
        rw [← Finset.prod_mul_distrib]
        exact real_prod_le_prod Finset.univ
          (fun i => c0 * μ (φ n) (k_idx i))
          (fun i => dotProduct (B (φ n) *ᵥ u i) (B (φ n) *ᵥ u i))
          (fun i _ => mul_nonneg (le_of_lt hc0_pos) (hμ_nn (φ n) _))
          (fun i _ => hterm_i i)
      have hpow1 := pow_le_pow_left₀
        (mul_nonneg (Finset.prod_nonneg fun _ _ => le_of_lt hc0_pos)
          (Finset.prod_nonneg fun _ _ => hμ_nn (φ n) _))
        hprod1 m
      have hc0_p : ((∏ _i : I, c0) ^ m) = c0 ^ (m * Fintype.card I) := by
        rw [Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm (Fintype.card I) m]
      have hμ_p : (∏ i : I, μ (φ n) (k_idx i)) ^ m = ∏ r : Fin m, μ (φ n) r ^ (m * a r) := by
        rw [hprod_fiber (φ n), ← Finset.prod_pow]
        refine Finset.prod_congr rfl fun r _ => ?_
        rw [← pow_mul, mul_comm (a r) m]
      rwa [mul_pow, hc0_p, hμ_p] at hpow1
    have hden_pos : 0 < (∏ i : I, dotProduct (B (φ n) *ᵥ u i) (B (φ n) *ᵥ u i)) ^ m :=
      pow_pos (Finset.prod_pos fun i _ => lt_of_le_of_ne
        (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
        (fun h0 => hAs_u (φ0 (φ n)) i (dotProduct_self_eq_zero.mp h0.symm))) m
    have hc0_pow_pos : 0 < c0 ^ (m * Fintype.card I) := pow_pos hc0_pos _
    have hcross : c0 ^ (m * Fintype.card I) * |(B (φ n)).det| ^ (2 * Fintype.card I) ≤
        ((m : ℝ) * μ (φ n) m_last) *
          (∏ i : I, dotProduct (B (φ n) *ᵥ u i) (B (φ n) *ᵥ u i)) ^ m := by
      calc
        c0 ^ (m * Fintype.card I) * |(B (φ n)).det| ^ (2 * Fintype.card I)
          ≤ c0 ^ (m * Fintype.card I) *
              ((m : ℝ) * μ (φ n) m_last * ∏ r : Fin m, μ (φ n) r ^ (m * a r)) :=
            mul_le_mul_of_nonneg_left hlhs_le (le_of_lt hc0_pow_pos)
        _ = ((m : ℝ) * μ (φ n) m_last) *
              (c0 ^ (m * Fintype.card I) * ∏ r : Fin m, μ (φ n) r ^ (m * a r)) := by ring
        _ ≤ ((m : ℝ) * μ (φ n) m_last) *
              (∏ i : I, dotProduct (B (φ n) *ᵥ u i) (B (φ n) *ᵥ u i)) ^ m :=
            mul_le_mul_of_nonneg_left hprod_lb
              (mul_nonneg (Nat.cast_nonneg m) (hμ_nn (φ n) m_last))
    dsimp only [forsterRatio]
    rw [div_le_iff₀ hden_pos]
    calc
      |(B (φ n)).det| ^ (2 * Fintype.card I)
        = (c0 ^ (m * Fintype.card I) * |(B (φ n)).det| ^ (2 * Fintype.card I)) /
            c0 ^ (m * Fintype.card I) := (mul_div_cancel_left₀ _ (ne_of_gt hc0_pow_pos)).symm
      _ ≤ (((m : ℝ) * μ (φ n) m_last) *
            (∏ i : I, dotProduct (B (φ n) *ᵥ u i) (B (φ n) *ᵥ u i)) ^ m) /
            c0 ^ (m * Fintype.card I) :=
          div_le_div_of_nonneg_right hcross (le_of_lt hc0_pow_pos)
      _ = ((m : ℝ) / c0 ^ (m * Fintype.card I)) * μ (φ n) m_last *
            (∏ i : I, dotProduct (B (φ n) *ᵥ u i) (B (φ n) *ᵥ u i)) ^ m := by ring
  -- Show `μ (φ n) m_last → 0` and reach contradiction with `hφ0_ge`.
  have hdet_lim0 : Tendsto (fun n => (B (φ n)).det ^ 2) atTop (nhds 0) := by
    have hBφ_lim : Tendsto (fun n => B (φ n)) atTop (nhds Astar) := hB_lim.comp hφ_mono.tendsto_atTop
    have hdet2 : Tendsto (fun n => (B (φ n)).det ^ 2) atTop (nhds (Astar.det ^ 2)) :=
      ((continuous_id.matrix_det.pow 2).continuousAt.tendsto).comp hBφ_lim
    simpa [hAstar_det] using hdet2
  have hμ_last_lim0 : Tendsto (fun n => μ (φ n) m_last) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hdet_lim0.eventually (Iio_mem_nhds (pow_pos hδ m)))
    refine ⟨N, fun n hn => ?_⟩
    have hpow_le : μ (φ n) m_last ^ m ≤ (B (φ n)).det ^ 2 := by
      calc
        μ (φ n) m_last ^ m = ∏ _ : Fin m, μ (φ n) m_last := by
          simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ ∏ r : Fin m, μ (φ n) r :=
            real_prod_le_prod Finset.univ
              (fun _ => μ (φ n) m_last) (fun r => μ (φ n) r)
              (fun _ _ => hμ_nn (φ n) m_last)
              fun r _ => hμ_anti (φ n) (Fin.le_def.mpr (Nat.le_pred_of_lt r.isLt))
        _ = (B (φ n)).det ^ 2 := hμ_prod (φ n)
    have hpow_lt : μ (φ n) m_last ^ m < δ ^ m := lt_of_le_of_lt hpow_le (hN n hn)
    have hlt : μ (φ n) m_last < δ := lt_of_pow_lt_pow_left₀ m (le_of_lt hδ) hpow_lt
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hμ_nn (φ n) m_last)]
  have hbound_lim0 : Tendsto (fun n => ((m : ℝ) / c0 ^ (m * Fintype.card I)) * μ (φ n) m_last)
      atTop (nhds 0) := by
    simpa using hμ_last_lim0.const_mul ((m : ℝ) / c0 ^ (m * Fintype.card I))
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp (hbound_lim0.eventually (Iio_mem_nhds hε))
  let n_bad : ℕ := max N0 N1
  have hle1 : ε ≤ forsterRatio m u (B (φ n_bad)) := hφ0_ge (φ n_bad)
  have hle2 : forsterRatio m u (B (φ n_bad)) ≤
      ((m : ℝ) / c0 ^ (m * Fintype.card I)) * μ (φ n_bad) m_last :=
    hratio_bnd n_bad (le_max_left N0 N1)
  have hlt3 : ((m : ℝ) / c0 ^ (m * Fintype.card I)) * μ (φ n_bad) m_last < ε :=
    hN1 n_bad (le_max_right N0 N1)
  linarith

/-- **Forster's Isotropic Balancing Theorem (`forster_subspace_balancing`):**
Given `0 < r`, finite nonempty `X` and `Y`, and nonzero vectors `u : X → Fin r → ℝ`,
`v : Y → Fin r → ℝ` with `∀ x y, dotProduct (u x) (v y) ≠ 0`, there exist a nonempty subset
`X' : Finset X`, dimension `k'` (`1 ≤ k' ≤ r`), and unit vectors `u'' : X → Fin k' → ℝ`,
`v'' : Y → Fin k' → ℝ` satisfying:
1. Density guarantee: `k' * Fintype.card X ≤ r * X'.card`.
2. Normalization: `∀ x ∈ X', dotProduct (u'' x) (u'' x) = 1` and
   `∀ y, dotProduct (v'' y) (v'' y) = 1`.
3. Positive sign-preserving correspondence: for every `x ∈ X'` and `y : Y`, there exists
   `λ > 0` with `dotProduct (u'' x) (v'' y) = λ * dotProduct (u x) (v y)`.
4. Isotropic Parseval frame on `X'`: for all `w : Fin k' → ℝ`,
   `∑ x ∈ X', dotProduct w (u'' x) ^ 2 = ((X'.card : ℝ) / k') * dotProduct w w`. -/
theorem forster_subspace_balancing {r : ℕ} (hr : 0 < r)
    {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y]
    (u : X → Fin r → ℝ) (v : Y → Fin r → ℝ)
    (hnonzero : ∀ x y, dotProduct (u x) (v y) ≠ 0) :
    ∃ (X' : Finset X) (k' : ℕ) (u'' : X → Fin k' → ℝ) (v'' : Y → Fin k' → ℝ),
      X'.Nonempty ∧ 1 ≤ k' ∧ k' ≤ r ∧ k' * Fintype.card X ≤ r * X'.card ∧
      (∀ x ∈ X', dotProduct (u'' x) (u'' x) = 1) ∧
      (∀ y : Y, dotProduct (v'' y) (v'' y) = 1) ∧
      (∀ x ∈ X', ∀ y : Y, ∃ s : ℝ, 0 < s ∧ dotProduct (u'' x) (v'' y) = s * dotProduct (u x) (v y)) ∧
      (∀ w : Fin k' → ℝ,
        (∑ x ∈ X', dotProduct w (u'' x) ^ 2) = ((X'.card : ℝ) / k') * dotProduct w w) := by
  classical
  have : Nonempty (Fin 1) := ⟨0⟩
  by_cases hy : Nonempty Y
  · obtain ⟨y₀⟩ := hy
    have : Nonempty Y := ⟨y₀⟩
    have hu_ne : ∀ x : X, u x ≠ 0 := fun x h0 => by
      have := hnonzero x y₀
      rw [h0, zero_dotProduct] at this
      exact this rfl
    let uSpan : Finset X → Submodule ℝ (Fin r → ℝ) := fun S =>
      Submodule.span ℝ (Set.image u (S : Set X))
    let subDim : Finset X → ℕ := fun S => Module.finrank ℝ (uSpan S)
    have hsubDim_pos : ∀ S : Finset X, S.Nonempty → 1 ≤ subDim S := by
      rintro S ⟨x, hx⟩
      exact Module.finrank_pos_iff.mpr
        ⟨0, ⟨u x, Submodule.subset_span ⟨x, hx, rfl⟩⟩, fun h => hu_ne x (congrArg Subtype.val h).symm⟩
    have hsubDim_le : ∀ S : Finset X, subDim S ≤ r := fun S =>
      (Submodule.finrank_le _).trans (by simp)
    let cands : Finset (Finset X) := Finset.univ.filter Finset.Nonempty
    have hcands_ne : cands.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Finset.univ_nonempty⟩⟩
    let dens : Finset X → ℝ := fun S => (S.card : ℝ) / (subDim S : ℝ)
    obtain ⟨Smax, hSmax_mem, hSmax_max⟩ := Finset.exists_max_image cands dens hcands_ne
    let maxCands : Finset (Finset X) := cands.filter (fun S => dens S = dens Smax)
    have hmaxCands_ne : maxCands.Nonempty := ⟨Smax, Finset.mem_filter.mpr ⟨hSmax_mem, rfl⟩⟩
    obtain ⟨X', hX'_mem, hX'_min⟩ := Finset.exists_min_image maxCands subDim hmaxCands_ne
    have hX'_ne : X'.Nonempty := (Finset.mem_filter.mp (Finset.mem_filter.mp hX'_mem).1).2
    have hX'_dens : dens X' = dens Smax := (Finset.mem_filter.mp hX'_mem).2
    let k' : ℕ := subDim X'
    have hk'_pos : 1 ≤ k' := hsubDim_pos X' hX'_ne
    have hk'_le : k' ≤ r := hsubDim_le X'
    have hdens_ge : k' * Fintype.card X ≤ r * X'.card := by
      have huniv_le : dens Finset.univ ≤ dens X' := by
        rw [hX'_dens]
        exact hSmax_max Finset.univ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.univ_nonempty⟩)
      have hdu_pos : (0 : ℝ) < subDim Finset.univ := Nat.cast_pos.mpr (hsubDim_pos _ Finset.univ_nonempty)
      have hk'_r_pos : (0 : ℝ) < k' := Nat.cast_pos.mpr hk'_pos
      have hk'_real : (k' : ℝ) * (Fintype.card X : ℝ) ≤ (subDim Finset.univ : ℝ) * (X'.card : ℝ) := by
        dsimp only [dens] at huniv_le
        rw [Finset.card_univ, div_le_div_iff₀ hdu_pos hk'_r_pos] at huniv_le
        linarith
      have hmul : (subDim Finset.univ : ℝ) * (X'.card : ℝ) ≤ (r : ℝ) * (X'.card : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hsubDim_le Finset.univ) (Nat.cast_nonneg _)
      exact_mod_cast hk'_real.trans hmul
    -- Change of orthonormal basis onto `WX' ⊆ EuclideanSpace ℝ (Fin r)`.
    let eLp : (EuclideanSpace ℝ (Fin r)) ≃ₗ[ℝ] (Fin r → ℝ) := WithLp.linearEquiv 2 ℝ (Fin r → ℝ)
    let WX' : Submodule ℝ (EuclideanSpace ℝ (Fin r)) := (uSpan X').comap eLp.toLinearMap
    have hWX'_dim : Module.finrank ℝ WX' = k' := (linearEquivComap eLp (uSpan X')).finrank_eq
    let b : OrthonormalBasis (Fin k') ℝ WX' :=
      (stdOrthonormalBasis ℝ WX').reindex (Fintype.equivFinOfCardEq (by simp [hWX'_dim]))
    let coords : (Fin r → ℝ) →ₗ[ℝ] (Fin k' → ℝ) :=
      { toFun := fun z j => ⟪(b j : EuclideanSpace ℝ (Fin r)), eLp.symm z⟫_ℝ
        map_add' := fun z₁ z₂ => funext fun j => by simp [map_add, inner_add_right]
        map_smul' := fun a z => funext fun j => by simp [map_smul, inner_smul_right] }
    let X'Sub := { x : X // x ∈ X' }
    have hX'Sub_ne : Nonempty X'Sub := ⟨⟨hX'_ne.choose, hX'_ne.choose_spec⟩⟩
    let u' : X'Sub → Fin k' → ℝ := fun x => coords (u x.1)
    let v' : Y → Fin k' → ℝ := fun y => coords (v y)
    have hmem_WX' : ∀ x : X'Sub, eLp.symm (u x.1) ∈ WX' := fun x => by
      change eLp (eLp.symm (u x.1)) ∈ uSpan X'
      rw [eLp.apply_symm_apply]
      exact Submodule.subset_span ⟨x.1, x.2, rfl⟩
    have hdot_uv' : ∀ (x : X'Sub) (y : Y), dotProduct (u' x) (v' y) = dotProduct (u x.1) (v y) := by
      intro x y
      have hrep := b.sum_repr ⟨eLp.symm (u x.1), hmem_WX' x⟩
      have hrep_E : eLp.symm (u x.1) = ∑ j : Fin k', u' x j • (b j : EuclideanSpace ℝ (Fin r)) := by
        have hval := congrArg (fun w : WX' => (w : EuclideanSpace ℝ (Fin r))) hrep
        simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, u', coords,
          LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_inner, OrthonormalBasis.repr_apply_apply] using
          hval.symm
      calc
        dotProduct (u' x) (v' y)
          = ∑ j : Fin k', u' x j * ⟪(b j : EuclideanSpace ℝ (Fin r)), eLp.symm (v y)⟫_ℝ := rfl
        _ = ⟪∑ j : Fin k', u' x j • (b j : EuclideanSpace ℝ (Fin r)), eLp.symm (v y)⟫_ℝ := by
            simp_rw [sum_inner, real_inner_smul_left]
        _ = ⟪eLp.symm (u x.1), eLp.symm (v y)⟫_ℝ := by rw [← hrep_E]
        _ = dotProduct (u x.1) (v y) := by
            simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
            exact dotProduct_comm _ _
    have hu'_ne : ∀ x : X'Sub, u' x ≠ 0 := fun x h0 => by
      have := hdot_uv' x y₀
      rw [h0, zero_dotProduct] at this
      exact hnonzero x.1 y₀ this.symm
    let c : ℝ := (k' : ℝ) / (X'.card : ℝ)
    have hc_pos : 0 < c := div_pos (Nat.cast_pos.mpr hk'_pos) (Nat.cast_pos.mpr hX'_ne.card_pos)
    have hc_all : c * (Fintype.card X'Sub : ℝ) = k' := by
      rw [Fintype.card_coe]
      have hxne : (X'.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hX'_ne.card_pos)
      dsimp only [c]; rw [div_mul_cancel₀ _ hxne]
    have hstab' : ∀ U' : Submodule ℝ (Fin k' → ℝ),
        0 < Module.finrank ℝ U' → Module.finrank ℝ U' < k' →
        c * ((Finset.univ.filter fun x : X'Sub => u' x ∈ U').card : ℝ) <
          (Module.finrank ℝ U' : ℝ) := by
      intro U' hU'_pos hU'_lt
      let coordsW : WX' ≃ₗ[ℝ] (Fin k' → ℝ) :=
        b.repr.toLinearEquiv.trans (WithLp.linearEquiv 2 ℝ (Fin k' → ℝ))
      let UW : Submodule ℝ WX' := U'.comap coordsW.toLinearMap
      have hUW_dim : Module.finrank ℝ UW = Module.finrank ℝ U' :=
        (linearEquivComap coordsW U').finrank_eq
      let U : Submodule ℝ (Fin r → ℝ) := (UW.map WX'.subtype).map eLp.toLinearMap
      have hinj_e : Function.Injective (eLp.toLinearMap.comp WX'.subtype) :=
        eLp.injective.comp Subtype.val_injective
      have hU_dim : Module.finrank ℝ U = Module.finrank ℝ U' := by
        have hmap : U = UW.map (eLp.toLinearMap.comp WX'.subtype) := (Submodule.map_comp _ _ _).symm
        rw [hmap, (Submodule.equivMapOfInjective _ hinj_e UW).finrank_eq.symm, hUW_dim]
      have hx_mem_U : ∀ x : X'Sub, u' x ∈ U' → u x.1 ∈ U := by
        intro x hx
        have hcoordsW : coordsW ⟨eLp.symm (u x.1), hmem_WX' x⟩ = u' x := by
          ext j; simp [coordsW, u', coords, OrthonormalBasis.repr_apply_apply]
        have hmem_UW : ⟨eLp.symm (u x.1), hmem_WX' x⟩ ∈ UW := by
          change coordsW ⟨eLp.symm (u x.1), hmem_WX' x⟩ ∈ U'
          rwa [hcoordsW]
        exact ⟨eLp.symm (u x.1), ⟨⟨eLp.symm (u x.1), hmem_WX' x⟩, hmem_UW, rfl⟩,
          eLp.apply_symm_apply (u x.1)⟩
      let SU : Finset X := X'.filter fun x => u x ∈ U
      by_cases hSU_ne : SU.Nonempty
      · have hSU_in : SU ∈ cands := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSU_ne⟩
        have hSU_span : uSpan SU ≤ U := Submodule.span_le.mpr fun _ ⟨x, hx, hux⟩ =>
          hux ▸ (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
        have hdim_SU_le : subDim SU ≤ Module.finrank ℝ U' :=
          (Submodule.finrank_mono hSU_span).trans (le_of_eq hU_dim)
        have hdim_SU_pos : 0 < subDim SU := hsubDim_pos SU hSU_ne
        have hdens_strict : dens SU < dens X' := by
          rcases lt_or_eq_of_le (hSmax_max SU hSU_in) with hlt | heq
          · exact hX'_dens ▸ hlt
          · have := hX'_min SU (Finset.mem_filter.mpr ⟨hSU_in, heq⟩)
            omega
        have hcard_eq : (Finset.univ.filter fun x : X'Sub => u' x ∈ U').card ≤ SU.card := by
          refine Finset.card_le_card_of_injOn Subtype.val (fun x hx => ?_)
            (fun _ _ _ _ h => Subtype.ext h)
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact Finset.mem_filter.mpr ⟨x.2, hx_mem_U x hx⟩
        have hdSU : (SU.card : ℝ) / (subDim SU : ℝ) < c⁻¹ := by
          dsimp only [dens, c] at hdens_strict ⊢; rwa [inv_div]
        have hSU_lt_dim : (SU.card : ℝ) / (Module.finrank ℝ U' : ℝ) < c⁻¹ :=
          (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
            (Nat.cast_pos.mpr hdim_SU_pos) (by exact_mod_cast hdim_SU_le)).trans_lt hdSU
        have hmul : c * (SU.card : ℝ) < (Module.finrank ℝ U' : ℝ) := by
          rw [div_lt_iff₀ (Nat.cast_pos.mpr hU'_pos)] at hSU_lt_dim
          have := mul_lt_mul_of_pos_left hSU_lt_dim hc_pos
          rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hc_pos), one_mul] at this
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by exact_mod_cast hcard_eq)
          (le_of_lt hc_pos)) hmul
      · have hfilt_empty : (Finset.univ.filter fun x : X'Sub => u' x ∈ U') = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun x hx =>
            hSU_ne ⟨x.1, Finset.mem_filter.mpr ⟨x.2, hx_mem_U x (Finset.mem_filter.mp hx).2⟩⟩
        rw [hfilt_empty, Finset.card_empty, Nat.cast_zero, mul_zero]
        exact Nat.cast_pos.mpr hU'_pos
    -- Boundedness + attainment of maximizer `Astar` on `frobSphere k'`.
    let ratio : Matrix (Fin k') (Fin k') ℝ → ℝ := forsterRatio k' u'
    let S_unit : Set (Matrix (Fin k') (Fin k') ℝ) :=
      { A | A ∈ frobSphere k' ∧ ∀ x : X'Sub, A *ᵥ u' x ≠ 0 }
    let A₀ : Matrix (Fin k') (Fin k') ℝ :=
      (Real.sqrt k')⁻¹ • (1 : Matrix (Fin k') (Fin k') ℝ)
    have hA₀_w := frobSphere_base_witness hk'_pos hu'_ne
    have hA₀_mem : A₀ ∈ S_unit := ⟨hA₀_w.1, hA₀_w.2.1⟩
    have hA₀_pos : 0 < ratio A₀ := hA₀_w.2.2
    have hdecay_k' := forster_tendsto_zero_of_det_zero k' hk'_pos X'Sub u' c hc_pos hu'_ne hc_all hstab'
    have hBdd_unit : BddAbove (ratio '' S_unit) :=
      forster_bounded_on_sphere_of_decay hu'_ne hdecay_k'
    let Mstar : ℝ := sSup (ratio '' S_unit)
    have hMstar_pos : 0 < Mstar := lt_of_lt_of_le hA₀_pos (le_csSup hBdd_unit ⟨A₀, hA₀_mem, rfl⟩)
    have hseq : ∀ n : ℕ, ∃ A ∈ S_unit, Mstar - 1 / ((n : ℝ) + 1) < ratio A := by
      intro n
      obtain ⟨y, hy_mem, hy_gt⟩ := exists_lt_of_lt_csSup (s := ratio '' S_unit)
        ⟨ratio A₀, A₀, hA₀_mem, rfl⟩
        (sub_lt_self Mstar (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
      obtain ⟨A, hA_mem, rfl⟩ := hy_mem
      exact ⟨A, hA_mem, hy_gt⟩
    choose Aseq hAseq_mem hAseq_gt using hseq
    have : FirstCountableTopology (Matrix (Fin k') (Fin k') ℝ) :=
      inferInstanceAs (FirstCountableTopology (Fin k' → Fin k' → ℝ))
    obtain ⟨Astar, hAstar_mem, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_frobSphere k').tendsto_subseq (fun n => (hAseq_mem n).1)
    have hlim_lower : Tendsto (fun n => Mstar - 1 / ((φ n : ℝ) + 1)) atTop (nhds Mstar) := by
      have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((φ n : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (Filter.Tendsto.atTop_add
          (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop) tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub hinv
    have hAstar_det_ne : Astar.det ≠ 0 := by
      intro hdet0
      have hlim0 := hdecay_k' (fun n => Aseq (φ n)) Astar
        (fun n => (hAseq_mem (φ n)).1) (fun n x => (hAseq_mem (φ n)).2 x)
        hAstar_mem hdet0 hφ_lim
      obtain ⟨N1, hN1⟩ := eventually_atTop.mp (hlim0.eventually
        (Iio_mem_nhds (by linarith [hMstar_pos] : (0 : ℝ) < Mstar / 3)))
      obtain ⟨N2, hN2⟩ := eventually_atTop.mp (hlim_lower.eventually
        (Ioi_mem_nhds (by linarith [hMstar_pos] : 2 * Mstar / 3 < Mstar)))
      have h1 := hN1 (max N1 N2) (le_max_left _ _)
      have h2 := hN2 (max N1 N2) (le_max_right _ _)
      have h3 := hAseq_gt (φ (max N1 N2))
      linarith
    have hAstar_u : ∀ x : X'Sub, Astar *ᵥ u' x ≠ 0 := fun x h0 =>
      hu'_ne x (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
        (isUnit_iff_ne_zero.mpr hAstar_det_ne)) (by simpa using h0))
    have hAstar_val : ratio Astar = Mstar := by
      have hle : ratio Astar ≤ Mstar := le_csSup hBdd_unit ⟨Astar, ⟨hAstar_mem, hAstar_u⟩, rfl⟩
      have hlim_ratio := forsterRatio_tendsto_of_det_ne_zero hu'_ne hAstar_det_ne hφ_lim
      refine le_antisymm hle (le_of_not_gt fun hgap => ?_)
      have hmid1 : ratio Astar < (ratio Astar + Mstar) / 2 := by linarith
      have hmid2 : (ratio Astar + Mstar) / 2 < Mstar := by linarith
      obtain ⟨N1, hN1⟩ := eventually_atTop.mp (hlim_ratio.eventually (Iio_mem_nhds hmid1))
      obtain ⟨N2, hN2⟩ := eventually_atTop.mp (hlim_lower.eventually (Ioi_mem_nhds hmid2))
      have h1 := hN1 (max N1 N2) (le_max_left _ _)
      have h2 := hN2 (max N1 N2) (le_max_right _ _)
      have h3 := hAseq_gt (φ (max N1 N2))
      dsimp only [Function.comp_def] at h1
      linarith
    -- Global maximum across ALL matrices with `∀ x, A *ᵥ u' x ≠ 0` by scale invariance.
    have hglobal_max : ∀ A : Matrix (Fin k') (Fin k') ℝ, (∀ x : X'Sub, A *ᵥ u' x ≠ 0) →
        ratio A ≤ ratio Astar := by
      intro A hAu
      let nsq : ℝ := frobNormSq k' A
      have hnsq_pos : 0 < nsq := by
        obtain ⟨x0⟩ := hX'Sub_ne
        have h0 : A ≠ 0 := fun hz => hAu x0 (by rw [hz, Matrix.zero_mulVec])
        by_contra hle
        exact h0 ((frobNormSq_eq_zero_iff A).mp (le_antisymm (not_lt.mp hle)
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)))
      let sc : ℝ := Real.sqrt nsq
      have hsc_pos : 0 < sc := Real.sqrt_pos.mpr hnsq_pos
      have hsc_sq : sc ^ 2 = nsq := Real.sq_sqrt (le_of_lt hnsq_pos)
      let A1 : Matrix (Fin k') (Fin k') ℝ := sc⁻¹ • A
      have hA1_frob : A1 ∈ frobSphere k' := by
        change frobNormSq k' A1 = 1
        dsimp only [frobNormSq]
        calc
          ∑ r : Fin k', ∑ s : Fin k', A1 r s ^ 2
            = (sc ^ 2)⁻¹ * nsq := by
              simp only [A1, Matrix.smul_apply, smul_eq_mul, mul_pow, inv_pow, ← Finset.mul_sum, nsq,
                frobNormSq]
          _ = 1 := by rw [hsc_sq, inv_mul_cancel₀ (ne_of_gt hnsq_pos)]
      have hA1_u : ∀ x : X'Sub, A1 *ᵥ u' x ≠ 0 := fun x h0 => by
        have h1 : sc⁻¹ • (A *ᵥ u' x) = 0 := by simpa [A1, Matrix.smul_mulVec] using h0
        rcases smul_eq_zero.mp h1 with hi | hax
        · exact inv_ne_zero (ne_of_gt hsc_pos) hi
        · exact hAu x hax
      have hscale : ratio A1 = ratio A := by
        have hnum : |A1.det| ^ (2 * Fintype.card X'Sub) =
            (sc⁻¹) ^ (2 * k' * Fintype.card X'Sub) * |A.det| ^ (2 * Fintype.card X'Sub) := by
          rw [show A1 = sc⁻¹ • A from rfl, Matrix.det_smul, Fintype.card_fin, abs_mul,
            abs_pow, abs_of_pos (inv_pos.mpr hsc_pos), mul_pow, ← pow_mul,
            show k' * (2 * Fintype.card X'Sub) = 2 * k' * Fintype.card X'Sub by ring]
        have hden : (∏ x : X'Sub, dotProduct (A1 *ᵥ u' x) (A1 *ᵥ u' x)) ^ k' =
            (sc⁻¹) ^ (2 * k' * Fintype.card X'Sub) *
              (∏ x : X'Sub, dotProduct (A *ᵥ u' x) (A *ᵥ u' x)) ^ k' := by
          have hrw : ∀ x : X'Sub, dotProduct (A1 *ᵥ u' x) (A1 *ᵥ u' x) =
              (sc⁻¹) ^ 2 * dotProduct (A *ᵥ u' x) (A *ᵥ u' x) := fun x => by
            rw [show A1 = sc⁻¹ • A from rfl, Matrix.smul_mulVec, dotProduct_smul, smul_dotProduct]
            simp only [smul_eq_mul]; ring
          simp_rw [hrw, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, mul_pow,
            ← pow_mul]
          congr 2; ring
        dsimp only [ratio, forsterRatio]
        rw [hnum, hden]
        field_simp [pow_ne_zero _ (inv_ne_zero (ne_of_gt hsc_pos))]
      rw [← hscale, hAstar_val]
      exact le_csSup hBdd_unit ⟨A1, ⟨hA1_frob, hA1_u⟩, rfl⟩
    -- Define normalized vectors `u''` and `v''` from `Astar` and `Astar⁻¹ᵀ`.
    let AinvT : Matrix (Fin k') (Fin k') ℝ := (Astar⁻¹)ᵀ
    have hAinv_mul : Astar⁻¹ * Astar = 1 :=
      Matrix.nonsing_inv_mul Astar (isUnit_iff_ne_zero.mpr hAstar_det_ne)
    have huv_inv : ∀ (x : X'Sub) (y : Y),
        dotProduct (Astar *ᵥ u' x) (AinvT *ᵥ v' y) = dotProduct (u x.1) (v y) := by
      intro x y
      calc
        dotProduct (Astar *ᵥ u' x) (AinvT *ᵥ v' y)
          = dotProduct (AinvTᵀ *ᵥ (Astar *ᵥ u' x)) (v' y) := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = dotProduct ((Astar⁻¹ * Astar) *ᵥ u' x) (v' y) := by
            dsimp only [AinvT]; rw [Matrix.transpose_transpose, Matrix.mulVec_mulVec]
        _ = dotProduct (u x.1) (v y) := by rw [hAinv_mul, Matrix.one_mulVec, hdot_uv']
    have hAv_ne : ∀ y : Y, AinvT *ᵥ v' y ≠ 0 := by
      obtain ⟨x0⟩ := hX'Sub_ne
      intro y h0
      have := huv_inv x0 y
      rw [h0, dotProduct_zero] at this
      exact hnonzero x0.1 y this.symm
    let u'' : X → Fin k' → ℝ := fun x =>
      if x ∈ X' then
        (Real.sqrt (dotProduct (Astar *ᵥ coords (u x)) (Astar *ᵥ coords (u x))))⁻¹ •
          (Astar *ᵥ coords (u x))
      else fun _ => 0
    let v'' : Y → Fin k' → ℝ := fun y =>
      (Real.sqrt (dotProduct (AinvT *ᵥ v' y) (AinvT *ᵥ v' y)))⁻¹ • (AinvT *ᵥ v' y)
    have hu''_norm : ∀ x ∈ X', dotProduct (u'' x) (u'' x) = 1 := fun x hx => by
      dsimp only [u'']
      rw [ite_eq_left' _ _ hx]
      exact normalize_dotProduct_eq_one (hAstar_u ⟨x, hx⟩)
    have hv''_norm : ∀ y : Y, dotProduct (v'' y) (v'' y) = 1 := fun y =>
      normalize_dotProduct_eq_one (hAv_ne y)
    have hsign_pres : ∀ x ∈ X', ∀ y : Y,
        ∃ s : ℝ, 0 < s ∧ dotProduct (u'' x) (v'' y) = s * dotProduct (u x) (v y) := by
      intro x hx y
      let wx : Fin k' → ℝ := Astar *ᵥ u' ⟨x, hx⟩
      let wy : Fin k' → ℝ := AinvT *ᵥ v' y
      have hwx_pos : 0 < dotProduct wx wx := lt_of_le_of_ne (Finset.sum_nonneg fun r _ => mul_self_nonneg _)
        (fun h0 => hAstar_u ⟨x, hx⟩ (dotProduct_self_eq_zero.mp h0.symm))
      have hwy_pos : 0 < dotProduct wy wy := lt_of_le_of_ne (Finset.sum_nonneg fun r _ => mul_self_nonneg _)
        (fun h0 => hAv_ne y (dotProduct_self_eq_zero.mp h0.symm))
      refine ⟨(Real.sqrt (dotProduct wx wx))⁻¹ * (Real.sqrt (dotProduct wy wy))⁻¹,
        mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hwx_pos)) (inv_pos.mpr (Real.sqrt_pos.mpr hwy_pos)), ?_⟩
      dsimp only [u'']
      rw [ite_eq_left' _ _ hx]
      change dotProduct ((Real.sqrt (dotProduct wx wx))⁻¹ • wx)
        ((Real.sqrt (dotProduct wy wy))⁻¹ • wy) = _
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, huv_inv ⟨x, hx⟩ y]
      ring
    -- Isotropic stationarity via `IsLocalMax.hasDerivAt_eq_zero` on unit vectors `w`.
    have hiso_unit : ∀ w : Fin k' → ℝ, dotProduct w w = 1 →
        (∑ x ∈ X', dotProduct w (u'' x) ^ 2) = (X'.card : ℝ) / k' := by
      intro w hw1
      let α : X'Sub → ℝ := fun x => dotProduct w (u'' x.1) ^ 2
      have hα_le1 : ∀ x : X'Sub, α x ≤ 1 := fun x => by
        have hab := abs_dotProduct_le_one hw1 (hu''_norm x.1 x.2)
        nlinarith [abs_nonneg (dotProduct w (u'' x.1)), sq_abs (dotProduct w (u'' x.1))]
      let g : ℝ → ℝ := fun t =>
        (1 + t) ^ (2 * Fintype.card X'Sub) /
          (∏ x : X'Sub, (1 + (2 * t + t ^ 2) * α x)) ^ k'
      have hratio_Astar_pos : 0 < ratio Astar := by rw [hAstar_val]; exact hMstar_pos
      have hg_local : IsLocalMax g 0 := by
        refine Filter.eventually_of_mem (Ioo_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0)
          (by norm_num : (0 : ℝ) < 1 / 2)) fun t ht => ?_
        have ht_pos : 0 < 1 + t := by linarith [ht.1]
        let Mt : Matrix (Fin k') (Fin k') ℝ :=
          1 + Matrix.replicateCol Unit (t • w) * Matrix.replicateRow Unit w
        have hMt_det : Mt.det = 1 + t := by
          dsimp only [Mt]
          rw [Matrix.det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, smul_eq_mul, hw1,
            mul_one]
        have hMtA_u : ∀ x : X'Sub, (Mt * Astar) *ᵥ u' x ≠ 0 := fun x h0 => hAstar_u x <| by
          rw [← Matrix.mulVec_mulVec] at h0
          exact Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
            (isUnit_iff_ne_zero.mpr (by rw [hMt_det]; exact ne_of_gt ht_pos))) (by simpa using h0)
        have hMt_norm : ∀ x : X'Sub,
            dotProduct ((Mt * Astar) *ᵥ u' x) ((Mt * Astar) *ᵥ u' x) =
              dotProduct (Astar *ᵥ u' x) (Astar *ᵥ u' x) * (1 + (2 * t + t ^ 2) * α x) := by
          intro x
          let vx : Fin k' → ℝ := Astar *ᵥ u' x
          have hvx_pos : 0 < dotProduct vx vx := lt_of_le_of_ne
            (Finset.sum_nonneg fun r _ => mul_self_nonneg _)
            (fun h0 => hAstar_u x (dotProduct_self_eq_zero.mp h0.symm))
          have hMv : Mt *ᵥ vx = vx + (t * dotProduct w vx) • w := by
            dsimp only [Mt]
            rw [Matrix.add_mulVec, Matrix.one_mulVec]
            congr 1; ext i
            simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.replicateCol_apply,
              Matrix.replicateRow_apply, Fintype.sum_unique, Pi.smul_apply, smul_eq_mul]
            rw [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ => by ring
          have hdot_expand : dotProduct (vx + (t * dotProduct w vx) • w)
              (vx + (t * dotProduct w vx) • w) =
              dotProduct vx vx + (2 * t + t ^ 2) * dotProduct w vx ^ 2 := by
            simp only [dotProduct_add, add_dotProduct, smul_dotProduct, dotProduct_smul,
              smul_eq_mul, hw1, dotProduct_comm vx w]
            ring
          have hα_rel : dotProduct w vx ^ 2 = dotProduct vx vx * α x := by
            have hu_eq : u'' x.1 = (Real.sqrt (dotProduct vx vx))⁻¹ • vx := by
              dsimp only [u'']; exact ite_eq_left' _ _ x.2
            dsimp only [α]
            rw [hu_eq, dotProduct_smul, smul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt (le_of_lt hvx_pos)]
            field_simp [ne_of_gt hvx_pos]
          rw [← Matrix.mulVec_mulVec]
          change dotProduct (Mt *ᵥ vx) (Mt *ᵥ vx) = _
          rw [hMv, hdot_expand, hα_rel]; ring
        have hratio_eq : ratio (Mt * Astar) = ratio Astar * g t := by
          have hnum : |(Mt * Astar).det| ^ (2 * Fintype.card X'Sub) =
              (1 + t) ^ (2 * Fintype.card X'Sub) * |Astar.det| ^ (2 * Fintype.card X'Sub) := by
            rw [Matrix.det_mul, hMt_det, abs_mul, abs_of_pos ht_pos, mul_pow]
          have hden : (∏ x : X'Sub, dotProduct ((Mt * Astar) *ᵥ u' x) ((Mt * Astar) *ᵥ u' x)) ^ k' =
              (∏ x : X'Sub, dotProduct (Astar *ᵥ u' x) (Astar *ᵥ u' x)) ^ k' *
                (∏ x : X'Sub, (1 + (2 * t + t ^ 2) * α x)) ^ k' := by
            simp_rw [hMt_norm, Finset.prod_mul_distrib, mul_pow]
          dsimp only [ratio, forsterRatio, g]
          rw [hnum, hden]; ring
        have hg_le := hglobal_max (Mt * Astar) hMtA_u
        have hgt1 : ratio Astar * g t ≤ ratio Astar * 1 := by simpa [hratio_eq] using hg_le
        simpa [g] using le_of_mul_le_mul_left hgt1 hratio_Astar_pos
      have hderiv_num : HasDerivAt (fun t : ℝ => (1 + t) ^ (2 * Fintype.card X'Sub))
          ((2 * Fintype.card X'Sub : ℕ) : ℝ) 0 := by
        convert ((hasDerivAt_id (0 : ℝ)).const_add 1).pow (2 * Fintype.card X'Sub) using 1
        · ext t; rfl
        · simp
      have hderiv_den : HasDerivAt (fun t : ℝ =>
          (∏ x : X'Sub, (1 + (2 * t + t ^ 2) * α x)) ^ k')
          ((k' : ℝ) * ∑ x : X'Sub, 2 * α x) 0 := by
        have hfac : ∀ x ∈ (Finset.univ : Finset X'Sub),
            HasDerivAt (fun t : ℝ => 1 + (2 * t + t ^ 2) * α x) (2 * α x) 0 := fun x _ => by
          simpa using (((((hasDerivAt_id (0 : ℝ)).const_mul 2).add (hasDerivAt_pow 2 (0 : ℝ))).mul_const
            (α x))).const_add 1
        have hp := (hasDerivAt_finset_prod_one Finset.univ
          (fun x t => 1 + (2 * t + t ^ 2) * α x) (fun x => 2 * α x) 0
          (fun _ _ => by simp) hfac).pow k'
        convert hp using 1
        simp [mul_comm]
      have hzero := hg_local.hasDerivAt_eq_zero (hderiv_num.div hderiv_den (by simp))
      have h1_zero : (1 + (0 : ℝ)) ^ (2 * Fintype.card X'Sub) = 1 := by simp
      have h1_prod : (∏ x : X'Sub, (1 + (2 * (0 : ℝ) + 0 ^ 2) * α x)) = 1 := by simp
      rw [h1_zero, h1_prod, one_pow, mul_one, one_mul, one_pow, div_one] at hzero
      have hsum_α : (∑ x ∈ X', dotProduct w (u'' x) ^ 2) = ∑ x : X'Sub, α x :=
        (Finset.sum_coe_sort X' (fun x => dotProduct w (u'' x) ^ 2)).symm
      rw [hsum_α]
      rw [← Finset.mul_sum, Fintype.card_coe] at hzero
      push_cast at hzero
      rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hk'_pos))]
      linarith
    have hiso_all : ∀ w : Fin k' → ℝ,
        (∑ x ∈ X', dotProduct w (u'' x) ^ 2) = ((X'.card : ℝ) / k') * dotProduct w w := by
      intro w
      by_cases hw0 : w = 0
      · subst hw0; simp
      · have hww_pos : 0 < dotProduct w w := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
          (fun h0 => hw0 (dotProduct_self_eq_zero.mp h0.symm))
        let nrm := Real.sqrt (dotProduct w w)
        have hnrm_pos : 0 < nrm := Real.sqrt_pos.mpr hww_pos
        let wn : Fin k' → ℝ := nrm⁻¹ • w
        have hu_wn := hiso_unit wn (normalize_dotProduct_eq_one hw0)
        have hrw : (∑ x ∈ X', dotProduct w (u'' x) ^ 2) =
            nrm ^ 2 * ∑ x ∈ X', dotProduct wn (u'' x) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          have hw_eq : w = nrm • wn := by
            dsimp only [wn]; rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hnrm_pos), one_smul]
          conv_lhs => rw [hw_eq, smul_dotProduct, smul_eq_mul, mul_pow]
        rw [hrw, hu_wn, show nrm ^ 2 = dotProduct w w from Real.sq_sqrt (le_of_lt hww_pos)]
        ring
    exact ⟨X', k', u'', v'', hX'_ne, hk'_pos, hk'_le, hdens_ge, hu''_norm, hv''_norm,
      hsign_pres, hiso_all⟩
  · -- Degenerate empty-`Y` case: `k' = 1`, `X' = univ`.
    refine ⟨Finset.univ, 1, fun _ _ => 1, fun y => False.elim (hy ⟨y⟩),
      Finset.univ_nonempty, le_rfl, hr,
      (by simpa only [one_mul, Finset.card_univ] using Nat.le_mul_of_pos_left (Fintype.card X) hr),
      ?_, ?_, ?_, ?_⟩
    · intro x _; simp [dotProduct]
    · intro y; exact False.elim (hy ⟨y⟩)
    · intro x _ y; exact False.elim (hy ⟨y⟩)
    · intro w; simp [dotProduct, sq, Finset.sum_const, nsmul_eq_mul]

/-- **Generalized Forster Sign-Rank Lower Bound (`generalized_forster_signRank_lb`):**
Let `S : Matrix X Y ℝ` have entries in `{+1, -1}` (`rank_±(S) ≤ r`), and let `Ψ : Matrix X Y ℝ`
have spectral norm at most `S_spec` and agree in sign with `S` everywhere (`0 ≤ S x y * Ψ x y`).
If `|Ψ x y| ≥ γ > 0` outside an exception set `E : Finset (X × Y)`, then:
`γ · (|X| · |Y| / r - |E|) ≤ S_spec · √(|X| · |Y|)`.
Consequently, either `|X| · |Y| ≤ 2 · r · |E|` or `γ · √(|X| · |Y|) ≤ 2 · r · S_spec`
(and when `E = ∅`, `γ · √(|X| · |Y|) ≤ r · S_spec` sharply). -/
theorem generalized_forster_signRank_lb {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y]
    {S : Matrix X Y ℝ} {r : ℕ} (hS : ∀ x y, S x y = 1 ∨ S x y = -1)
    (hsr : HasSignRankLe S r)
    (Ψ : Matrix X Y ℝ) (E : Finset (X × Y)) (γ S_spec : ℝ)
    (hγ : 0 < γ) (hS_nn : 0 ≤ S_spec)
    (hSign : ∀ x y, 0 ≤ S x y * Ψ x y)
    (hSmooth : ∀ p : X × Y, p ∉ E → γ ≤ |Ψ p.1 p.2|)
    (hSpec : ∀ (u : X → ℝ) (v : Y → ℝ),
      |dotProduct u (Ψ *ᵥ v)| ≤ S_spec * Real.sqrt (dotProduct u u) * Real.sqrt (dotProduct v v)) :
    (γ * (((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / (r : ℝ) - (E.card : ℝ)) ≤
      S_spec * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) ∧
    ((((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤ 2 * (r : ℝ) * (E.card : ℝ)) ∨
      γ * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤ 2 * (r : ℝ) * S_spec) ∧
    (E = ∅ → γ * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤ (r : ℝ) * S_spec) := by
  classical
  by_cases hy : Nonempty Y
  · obtain ⟨y0⟩ := hy
    have : Nonempty Y := ⟨y0⟩
    obtain ⟨x0⟩ := ‹Nonempty X›
    obtain ⟨u, v, huv⟩ := hsr
    have hr_pos : 0 < r := by
      by_contra h0
      have hr0 : r = 0 := Nat.eq_zero_of_not_pos h0
      subst hr0
      have := huv x0 y0
      simp [dotProduct] at this
    have hnonzero : ∀ x y, dotProduct (u x) (v y) ≠ 0 := by
      intro x y h0
      have := huv x y
      rw [h0, mul_zero] at this
      exact lt_irrefl 0 this
    obtain ⟨X', k', u'', v'', hX'_ne, hk'_pos, _, hdens, hu''_norm, hv''_norm, hsign_pres, hiso⟩ :=
      forster_subspace_balancing hr_pos u v hnonzero
    have hXY_pos : 0 < (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) :=
      mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)
    have hsqrtXY_pos : 0 < Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) :=
      Real.sqrt_pos.mpr hXY_pos
    have hdot_le1 : ∀ x ∈ X', ∀ y : Y, |dotProduct (u'' x) (v'' y)| ≤ 1 := fun x hx y =>
      abs_dotProduct_le_one (hu''_norm x hx) (hv''_norm y)
    have hpt_agree : ∀ x ∈ X', ∀ y : Y,
        Ψ x y * dotProduct (u'' x) (v'' y) = |Ψ x y| * |dotProduct (u'' x) (v'' y)| := by
      intro x hx y
      obtain ⟨s, hs, heq⟩ := hsign_pres x hx y
      have hs1 : 0 < S x y * dotProduct (u'' x) (v'' y) := by
        rw [heq, show S x y * (s * dotProduct (u x) (v y)) = s * (S x y * dotProduct (u x) (v y)) by ring]
        exact mul_pos hs (huv x y)
      have hs_sq : S x y ^ 2 = 1 := by
        rcases hS x y with h1 | h1 <;> simp [h1]
      have ha1 : |Ψ x y| = S x y * Ψ x y := by
        have hsnn := hSign x y
        rcases hS x y with h1 | h1
        · rw [h1, one_mul] at hsnn ⊢
          exact abs_of_nonneg hsnn
        · rw [h1, neg_one_mul] at hsnn ⊢
          rw [abs_of_nonpos (by linarith)]
      have ha2 : |dotProduct (u'' x) (v'' y)| = S x y * dotProduct (u'' x) (v'' y) := by
        rcases hS x y with h1 | h1
        · rw [h1, one_mul] at hs1 ⊢
          exact abs_of_pos hs1
        · rw [h1, neg_one_mul] at hs1 ⊢
          exact abs_of_neg (by linarith)
      calc
        Ψ x y * dotProduct (u'' x) (v'' y)
          = (S x y ^ 2) * (Ψ x y * dotProduct (u'' x) (v'' y)) := by rw [hs_sq, one_mul]
        _ = (S x y * Ψ x y) * (S x y * dotProduct (u'' x) (v'' y)) := by ring
        _ = |Ψ x y| * |dotProduct (u'' x) (v'' y)| := by rw [← ha1, ← ha2]
    have hpt_ineq : ∀ x ∈ X', ∀ y : Y,
        γ * (dotProduct (u'' x) (v'' y) ^ 2 - (if (x, y) ∈ E then (1 : ℝ) else 0)) ≤
          Ψ x y * dotProduct (u'' x) (v'' y) := by
      intro x hx y
      have h1 := hdot_le1 x hx y
      have hsq_le : dotProduct (u'' x) (v'' y) ^ 2 ≤ |dotProduct (u'' x) (v'' y)| := by
        nlinarith [abs_nonneg (dotProduct (u'' x) (v'' y)), sq_abs (dotProduct (u'' x) (v'' y))]
      rw [hpt_agree x hx y]
      by_cases hE : (x, y) ∈ E
      · rw [ite_eq_left' _ _ hE]
        have hsub : dotProduct (u'' x) (v'' y) ^ 2 - 1 ≤ 0 := by linarith
        exact (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hγ) hsub).trans
          (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      · rw [ite_eq_right' _ _ hE, sub_zero]
        exact (mul_le_mul_of_nonneg_left hsq_le (le_of_lt hγ)).trans
          (mul_le_mul_of_nonneg_right (hSmooth (x, y) hE) (abs_nonneg _))
    have hsum_sq_lb : (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) / (r : ℝ) ≤
        ∑ x ∈ X', ∑ y : Y, dotProduct (u'' x) (v'' y) ^ 2 := by
      have hdens_r : (k' : ℝ) * (Fintype.card X : ℝ) ≤ (r : ℝ) * (X'.card : ℝ) := by
        exact_mod_cast hdens
      have hk'_r : (0 : ℝ) < k' := Nat.cast_pos.mpr hk'_pos
      have hr_r : (0 : ℝ) < r := Nat.cast_pos.mpr hr_pos
      have hdiv : (Fintype.card X : ℝ) / (r : ℝ) ≤ (X'.card : ℝ) / (k' : ℝ) := by
        rw [div_le_div_iff₀ hr_r hk'_r]
        linarith [hdens_r]
      have hsum_eq : (∑ x ∈ X', ∑ y : Y, dotProduct (u'' x) (v'' y) ^ 2) =
          (Fintype.card Y : ℝ) * ((X'.card : ℝ) / (k' : ℝ)) := by
        rw [Finset.sum_comm]
        have hrw : ∀ y : Y, (∑ x ∈ X', dotProduct (u'' x) (v'' y) ^ 2) = (X'.card : ℝ) / (k' : ℝ) := by
          intro y
          simp_rw [dotProduct_comm _ (v'' y)]
          rw [hiso (v'' y), hv''_norm y, mul_one]
        simp_rw [hrw, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [hsum_eq, mul_div_assoc]
      calc
        (Fintype.card X : ℝ) * ((Fintype.card Y : ℝ) / (r : ℝ))
          = (Fintype.card Y : ℝ) * ((Fintype.card X : ℝ) / (r : ℝ)) := by ring
        _ ≤ (Fintype.card Y : ℝ) * ((X'.card : ℝ) / (k' : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg _)
    have hsum_E_exact : (∑ x ∈ X', ∑ y : Y, if (x, y) ∈ E then (1 : ℝ) else 0) ≤ (E.card : ℝ) := by
      rw [(Finset.sum_product' X' Finset.univ
          (fun x y => if (x, y) ∈ E then (1 : ℝ) else 0)).symm,
        ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast Finset.card_le_card
        (fun _ hp => (Finset.mem_filter.mp hp).2 : _ ⊆ E)
    have hinner_ub : (∑ x ∈ X', ∑ y : Y, Ψ x y * dotProduct (u'' x) (v'' y)) ≤
        S_spec * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
      let u' : X → Fin k' → ℝ := fun x j => if x ∈ X' then u'' x j else 0
      have hrew : (∑ x ∈ X', ∑ y : Y, Ψ x y * dotProduct (u'' x) (v'' y)) =
          ∑ j : Fin k', dotProduct (fun x => u' x j) (Ψ *ᵥ (fun y => v'' y j)) := by
        have hx : ∀ j : Fin k', dotProduct (fun x => u' x j) (Ψ *ᵥ (fun y => v'' y j)) =
            ∑ x ∈ X', ∑ y : Y, Ψ x y * (u'' x j * v'' y j) := fun j => by
          have heq : ∀ x : X, u' x j * (Ψ *ᵥ (fun y => v'' y j)) x =
              if x ∈ X' then ∑ y : Y, Ψ x y * (u'' x j * v'' y j) else 0 := fun x => by
            dsimp only [u']
            by_cases hx' : x ∈ X'
            · rw [ite_eq_left' _ _ hx', ite_eq_left' _ _ hx', Matrix.mulVec, dotProduct, Finset.mul_sum]
              exact Finset.sum_congr rfl fun y _ => by ring
            · simp [hx']
          dsimp only [dotProduct]
          simp_rw [heq, Finset.sum_ite_mem, Finset.univ_inter]
        simp_rw [hx]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        dsimp only [dotProduct]
        rw [Finset.mul_sum]
      rw [hrew]
      have hu_sum : (∑ j : Fin k', dotProduct (fun x => u' x j) (fun x => u' x j)) =
          (X'.card : ℝ) := by
        have ht : ∀ j (x : X), u' x j * u' x j = if x ∈ X' then u'' x j ^ 2 else 0 := fun j x => by
          by_cases hx : x ∈ X' <;> simp [u', hx, sq]
        simp_rw [dotProduct, ht, Finset.sum_ite_mem, Finset.univ_inter]
        rw [Finset.sum_comm, Finset.sum_congr rfl (fun x hx => by
          simpa [dotProduct, sq] using hu''_norm x hx), Finset.sum_const, nsmul_eq_mul, mul_one]
      have hv_sum : (∑ j : Fin k', dotProduct (fun y => v'' y j) (fun y => v'' y j)) =
          (Fintype.card Y : ℝ) := by
        dsimp only [dotProduct]
        rw [Finset.sum_comm, Finset.sum_congr rfl (fun y _ => by simpa [dotProduct] using hv''_norm y),
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin k'))
        (fun j => Real.sqrt (dotProduct (fun x => u' x j) (fun x => u' x j)))
        (fun j => Real.sqrt (dotProduct (fun y => v'' y j) (fun y => v'' y j)))
      rw [show (∑ j : Fin k', Real.sqrt (dotProduct (fun x => u' x j) (fun x => u' x j)) ^ 2) =
            (X'.card : ℝ) from by
          rw [← hu_sum]
          exact Finset.sum_congr rfl fun _ _ =>
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ => mul_self_nonneg _),
        show (∑ j : Fin k', Real.sqrt (dotProduct (fun y => v'' y j) (fun y => v'' y j)) ^ 2) =
            (Fintype.card Y : ℝ) from by
          rw [← hv_sum]
          exact Finset.sum_congr rfl fun _ _ =>
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)] at hcs
      have hX'_le : (X'.card : ℝ) ≤ (Fintype.card X : ℝ) := by exact_mod_cast Finset.card_le_univ X'
      calc
        ∑ j : Fin k', dotProduct (fun x => u' x j) (Ψ *ᵥ (fun y => v'' y j))
          ≤ ∑ j : Fin k', |dotProduct (fun x => u' x j) (Ψ *ᵥ (fun y => v'' y j))| :=
            Finset.sum_le_sum fun _ _ => le_abs_self _
        _ ≤ ∑ j : Fin k', S_spec *
              Real.sqrt (dotProduct (fun x => u' x j) (fun x => u' x j)) *
              Real.sqrt (dotProduct (fun y => v'' y j) (fun y => v'' y j)) :=
            Finset.sum_le_sum fun j _ => hSpec _ _
        _ = S_spec * ∑ j : Fin k',
              Real.sqrt (dotProduct (fun x => u' x j) (fun x => u' x j)) *
              Real.sqrt (dotProduct (fun y => v'' y j) (fun y => v'' y j)) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ S_spec * (Real.sqrt (X'.card : ℝ) * Real.sqrt (Fintype.card Y : ℝ)) :=
            mul_le_mul_of_nonneg_left hcs hS_nn
        _ ≤ S_spec * (Real.sqrt (Fintype.card X : ℝ) * Real.sqrt (Fintype.card Y : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hX'_le) (Real.sqrt_nonneg _)) hS_nn
        _ = S_spec * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
            rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
    have hmain : γ * (((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / (r : ℝ) - (E.card : ℝ)) ≤
        S_spec * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
      have hsum_pt : (∑ x ∈ X', ∑ y : Y,
          γ * (dotProduct (u'' x) (v'' y) ^ 2 - (if (x, y) ∈ E then (1 : ℝ) else 0))) ≤
          ∑ x ∈ X', ∑ y : Y, Ψ x y * dotProduct (u'' x) (v'' y) :=
        Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y _ => hpt_ineq x hx y
      have hsum_fac : (∑ x ∈ X', ∑ y : Y,
          γ * (dotProduct (u'' x) (v'' y) ^ 2 - (if (x, y) ∈ E then (1 : ℝ) else 0))) =
          γ * ((∑ x ∈ X', ∑ y : Y, dotProduct (u'' x) (v'' y) ^ 2) -
            (∑ x ∈ X', ∑ y : Y, if (x, y) ∈ E then (1 : ℝ) else 0)) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hsum_fac] at hsum_pt
      exact (mul_le_mul_of_nonneg_left (sub_le_sub hsum_sq_lb hsum_E_exact) (le_of_lt hγ)).trans
        (hsum_pt.trans hinner_ub)
    have hclear : ∀ C : ℝ, 0 < C →
        γ * (((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / C) ≤
          S_spec * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) →
        γ * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤ C * S_spec := by
      intro C hC h1
      have hmul : γ * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤
          C * (S_spec * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) := by
        rwa [mul_div_assoc', div_le_iff₀ hC, mul_comm _ C] at h1
      have hmul2 : (γ * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) *
            Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤
          (C * S_spec) * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
        calc
          (γ * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) *
              Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))
            = γ * (Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) *
                Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) := mul_assoc _ _ _
          _ = γ * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
              rw [Real.mul_self_sqrt (le_of_lt hXY_pos)]
          _ ≤ C * (S_spec * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) := hmul
          _ = (C * S_spec) * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by ring
      exact le_of_mul_le_mul_right hmul2 hsqrtXY_pos
    refine ⟨hmain, ?_, ?_⟩
    · by_cases hE_big : (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) ≤ 2 * (r : ℝ) * (E.card : ℝ)
      · exact Or.inl hE_big
      · have hr_r_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr_pos
        have hE_lt : (E.card : ℝ) < ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / (2 * (r : ℝ)) := by
          rw [lt_div_iff₀ (by positivity)]
          linarith [lt_of_not_ge hE_big]
        have hhalf : ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / (2 * (r : ℝ)) ≤
            ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / (r : ℝ) - (E.card : ℝ) := by
          have h2 : ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / (r : ℝ) -
              ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / (2 * (r : ℝ)) =
              ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / (2 * (r : ℝ)) := by ring
          linarith
        exact Or.inr (hclear (2 * (r : ℝ)) (by positivity)
          ((mul_le_mul_of_nonneg_left hhalf (le_of_lt hγ)).trans hmain))
    · intro hE_empty
      rw [hE_empty, Finset.card_empty, Nat.cast_zero, sub_zero] at hmain
      exact hclear (r : ℝ) (Nat.cast_pos.mpr hr_pos) hmain
  · have hY0 : Fintype.card Y = 0 := Fintype.card_eq_zero_iff.mpr ⟨fun y => hy ⟨y⟩⟩
    simp [hY0]
    exact ⟨mul_nonneg (le_of_lt hγ) (Nat.cast_nonneg _),
      Or.inl (by positivity), fun _ => mul_nonneg (Nat.cast_nonneg _) hS_nn⟩

/-- **Sherstov Smooth Threshold-Degree Pattern Matrix Sign-Rank & `PP^{cc}` Lower Bound:**
If `ψ` is a threshold dual for `f` of degree `d` (`IsThresholdDual (sgnFn f) d ψ`) whose
entries satisfy `η / 2^n ≤ |ψ z|` outside an exceptional set `Z_bad` of size at most `ρ * 2^n`
(`0 < η`, `0 ≤ ρ`), then for every `0 < t`:
1. Any sign-rank `r` realization of `sgn ∘ f ∘ pmExtract` satisfies
   `1 ≤ 2 · ρ · r ∨ η · √(t^{d + 1}) ≤ 2 · r` (and `η · √(t^{d + 1}) ≤ r` if `Z_bad = ∅`).
2. Any private-coin `PP^{cc}` protocol `P` computing `f ∘ pmExtract` satisfies
   `1 ≤ 2 · ρ · 2^{P.cost} ∨ η^2 · t^{d + 1} ≤ 4 · 4^{P.cost}`
   (and `η^2 · t^{d + 1} ≤ 4^{P.cost}` if `Z_bad = ∅`). -/
theorem sherstov_patternMatrix_smooth_signRank_and_pp_lb {n t d : ℕ} (ht : 0 < t)
    (f : (Fin n → Bool) → Bool) (ψ : (Fin n → Bool) → ℝ)
    (hdual : IsThresholdDual (sgnFn f) d ψ)
    (Z_bad : Finset (Fin n → Bool)) (η ρ : ℝ) (hη : 0 < η) (_hρ : 0 ≤ ρ)
    (hBad : (Z_bad.card : ℝ) ≤ ρ * ((2 ^ n : ℕ) : ℝ))
    (hSmooth : ∀ z : Fin n → Bool, z ∉ Z_bad → η / ((2 ^ n : ℕ) : ℝ) ≤ |ψ z|) :
    (∀ r : ℕ, HasSignRankLe (fun (x : PMRow n t) (vw : PMCol n t) => sgn (f (pmExtract x vw))) r →
      (1 ≤ 2 * (r : ℝ) * ρ ∨ η * Real.sqrt ((t : ℝ) ^ (d + 1)) ≤ 2 * (r : ℝ)) ∧
      (Z_bad = ∅ → η * Real.sqrt ((t : ℝ) ^ (d + 1)) ≤ (r : ℝ))) ∧
    (∀ P : PrivRandProtocol (PMRow n t) (PMCol n t) Bool,
      PrivComputesPP P (fun x vw => f (pmExtract x vw)) →
      (1 ≤ 2 * ((2 ^ P.cost : ℕ) : ℝ) * ρ ∨
        η ^ 2 * (t : ℝ) ^ (d + 1) ≤ 4 * (4 : ℝ) ^ P.cost) ∧
      (Z_bad = ∅ → η ^ 2 * (t : ℝ) ^ (d + 1) ≤ (4 : ℝ) ^ P.cost)) := by
  classical
  obtain ⟨hl1, horth, hsign_z⟩ := hdual
  have hspec := (patternMatrix_dual_spectral_bound n ht hl1 horth).2.2
  let dimRC : ℝ := (Fintype.card (PMRow n t) : ℝ) * (Fintype.card (PMCol n t) : ℝ)
  let denom : ℝ := (Fintype.card (PMRow n t) : ℝ) * (Fintype.card (PMChoice n t) : ℝ)
  have hp : 0 < t := ht
  have hdim_pos : 0 < dimRC := by dsimp only [dimRC]; rw [card_pmRow, card_pmCol]; positivity
  have hdenom_pos : 0 < denom := by dsimp only [denom]; rw [card_pmRow, card_pmChoice]; positivity
  have hdim_eq : dimRC = denom * ((2 ^ n : ℕ) : ℝ) := by
    dsimp only [dimRC, denom]; rw [card_pmRow, card_pmCol, card_pmChoice]; push_cast; ring
  let E : Finset (PMRow n t × PMCol n t) := Finset.univ.filter fun p => pmExtract p.1 p.2 ∈ Z_bad
  have hE_card : (E.card : ℝ) = denom * (Z_bad.card : ℝ) := by
    have h1 : (E.card : ℝ) = ∑ x : PMRow n t, ∑ V : PMChoice n t, ∑ w : Fin n → Bool,
        if pmExtract x (V, w) ∈ Z_bad then (1 : ℝ) else 0 := by
      dsimp only [E]; rw [Finset.card_filter, Nat.cast_sum]; push_cast
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun x _ => Fintype.sum_prod_type _
    have hinner : ∀ (x : PMRow n t) (V : PMChoice n t),
        (∑ w : Fin n → Bool, if pmExtract x (V, w) ∈ Z_bad then (1 : ℝ) else 0) =
          (Z_bad.card : ℝ) := by
      intro x V
      let eW : (Fin n → Bool) ≃ (Fin n → Bool) :=
        { toFun := fun w i => xor (x i (V i)) (w i)
          invFun := fun z i => xor (x i (V i)) (z i)
          left_inv := fun w => funext fun i => by dsimp only; cases x i (V i) <;> cases w i <;> rfl
          right_inv := fun z => funext fun i => by dsimp only; cases x i (V i) <;> cases z i <;> rfl }
      rw [Fintype.sum_equiv eW (fun w => if pmExtract x (V, w) ∈ Z_bad then (1 : ℝ) else 0)
          (fun z => if z ∈ Z_bad then (1 : ℝ) else 0) (fun _ => rfl),
        ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2; ext z; simp
    simp_rw [hinner] at h1
    rw [h1]; simp [denom, Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hE_le : (E.card : ℝ) ≤ ρ * dimRC := by
    rw [hE_card, hdim_eq]
    exact (mul_le_mul_of_nonneg_left hBad (le_of_lt hdenom_pos)).trans_eq (by ring)
  let γ : ℝ := η / dimRC
  have hγ : 0 < γ := div_pos hη hdim_pos
  let S_spec : ℝ := Real.sqrt ((1 / (t : ℝ)) ^ (d + 1)) / Real.sqrt dimRC
  have hS_nn : 0 ≤ S_spec := by positivity
  have hSpec' : ∀ (u : PMRow n t → ℝ) (v : PMCol n t → ℝ),
      |dotProduct u (pmDualMatrix n t ψ *ᵥ v)| ≤
        S_spec * Real.sqrt (dotProduct u u) * Real.sqrt (dotProduct v v) := by
    intro u v; dsimp only [S_spec]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.mpr hdim_pos)]
    linarith [hspec u v]
  have hdenom_card : (((Fintype.card (PMRow n t) * t ^ n : ℕ) : ℝ)) = denom := by
    dsimp only [denom]; rw [card_pmChoice]; push_cast; rfl
  have hSign_mat : ∀ x vw, 0 ≤ sgn (f (pmExtract x vw)) * pmDualMatrix n t ψ x vw := by
    intro x vw
    dsimp only [pmDualMatrix, Matrix.smul_apply, smul_eq_mul, patternMatrix]
    rw [hdenom_card, show sgn (f (pmExtract x vw)) * (denom⁻¹ * ψ (pmExtract x vw)) =
      denom⁻¹ * (ψ (pmExtract x vw) * sgnFn f (pmExtract x vw)) by dsimp only [sgnFn]; ring]
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt hdenom_pos)) (hsign_z (pmExtract x vw))
  have hSmooth_mat : ∀ p : PMRow n t × PMCol n t, p ∉ E → γ ≤ |pmDualMatrix n t ψ p.1 p.2| := by
    intro p hp
    have hpz : pmExtract p.1 p.2 ∉ Z_bad := fun hm =>
      hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
    dsimp only [pmDualMatrix, Matrix.smul_apply, smul_eq_mul, patternMatrix]
    rw [hdenom_card, abs_mul, abs_of_pos (inv_pos.mpr hdenom_pos)]
    have hsm := hSmooth (pmExtract p.1 p.2) hpz
    calc
      γ = denom⁻¹ * (η / ((2 ^ n : ℕ) : ℝ)) := by
        dsimp only [γ]; rw [hdim_eq]; field_simp [ne_of_gt hdenom_pos]
      _ ≤ denom⁻¹ * |ψ (pmExtract p.1 p.2)| :=
        mul_le_mul_of_nonneg_left hsm (inv_nonneg.mpr (le_of_lt hdenom_pos))
  have hsr_fn : ∀ r : ℕ, HasSignRankLe (fun (x : PMRow n t) (vw : PMCol n t) => sgn (f (pmExtract x vw))) r →
      (1 ≤ 2 * (r : ℝ) * ρ ∨ η * Real.sqrt ((t : ℝ) ^ (d + 1)) ≤ 2 * (r : ℝ)) ∧
      (Z_bad = ∅ → η * Real.sqrt ((t : ℝ) ^ (d + 1)) ≤ (r : ℝ)) := by
    intro r hsr
    have hgf := generalized_forster_signRank_lb (fun x vw => by cases f (pmExtract x vw) <;> simp [sgn])
      hsr (pmDualMatrix n t ψ) E γ S_spec hγ hS_nn hSign_mat hSmooth_mat hSpec'
    have hprod_eq : γ * Real.sqrt dimRC = η / Real.sqrt dimRC := by
      have hsq : Real.sqrt dimRC * Real.sqrt dimRC = dimRC := Real.mul_self_sqrt (le_of_lt hdim_pos)
      have hsne : Real.sqrt dimRC ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hdim_pos)
      dsimp only [γ]
      calc (η / dimRC) * Real.sqrt dimRC
          = (η / (Real.sqrt dimRC * Real.sqrt dimRC)) * Real.sqrt dimRC := by rw [hsq]
        _ = η / Real.sqrt dimRC := by field_simp [hsne]
    have hsqrt_t : Real.sqrt ((1 / (t : ℝ)) ^ (d + 1)) = (Real.sqrt ((t : ℝ) ^ (d + 1)))⁻¹ := by
      rw [one_div, inv_pow, Real.sqrt_inv]
    have hprod_clear : ∀ C : ℝ, γ * Real.sqrt dimRC ≤ C * S_spec →
        η * Real.sqrt ((t : ℝ) ^ (d + 1)) ≤ C := by
      intro C hC; rw [hprod_eq] at hC; dsimp only [S_spec] at hC; rw [hsqrt_t] at hC
      have hsqrt_dim : 0 < Real.sqrt dimRC := Real.sqrt_pos.mpr hdim_pos
      have h1 := mul_le_mul_of_nonneg_right hC (le_of_lt hsqrt_dim)
      field_simp [ne_of_gt hsqrt_dim] at h1; exact h1
    refine ⟨?_, fun hZb => hprod_clear (r : ℝ) (hgf.2.2 (Finset.eq_empty_iff_forall_notMem.mpr fun p hp =>
      by have hm := (Finset.mem_filter.mp hp).2; rw [hZb] at hm; exact Finset.notMem_empty _ hm))⟩
    rcases hgf.2.1 with hE_or | hR_or
    · left
      have hdim_le : dimRC ≤ 2 * (r : ℝ) * (ρ * dimRC) :=
        hE_or.trans (mul_le_mul_of_nonneg_left hE_le (by positivity))
      exact le_of_mul_le_mul_left (by linarith : dimRC * 1 ≤ dimRC * (2 * (r : ℝ) * ρ)) hdim_pos
    · exact Or.inr (hprod_clear (2 * (r : ℝ)) hR_or)
  refine ⟨hsr_fn, fun P hP => ?_⟩
  have hps := paturi_simon_signRank_le_two_pow_pp (fun x vw => f (pmExtract x vw)) P hP
  obtain ⟨h1, h2⟩ := hsr_fn (2 ^ P.cost) hps
  have h2sq : ∀ C : ℝ, 0 ≤ C →
      η * Real.sqrt ((t : ℝ) ^ (d + 1)) ≤ C * ((2 ^ P.cost : ℕ) : ℝ) →
      η ^ 2 * (t : ℝ) ^ (d + 1) ≤ C ^ 2 * (4 : ℝ) ^ P.cost := by
    intro C hC hle
    have hsq := pow_le_pow_left₀ (mul_nonneg (le_of_lt hη) (Real.sqrt_nonneg _)) hle 2
    rw [mul_pow, Real.sq_sqrt (pow_nonneg (Nat.cast_nonneg t) _), mul_pow] at hsq
    have h4 : (((2 ^ P.cost : ℕ) : ℝ)) ^ 2 = (4 : ℝ) ^ P.cost := by
      push_cast; rw [← pow_mul, mul_comm P.cost 2, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
    rw [h4] at hsq; exact hsq
  exact ⟨h1.imp id (fun h => by have hs := h2sq 2 (by norm_num) h; linarith),
    fun hZ => by simpa using h2sq 1 zero_le_one (by simpa using h2 hZ)⟩

/-! ## Section 4: Concrete Unconditional Separations (`OR_n`, `AND_n`, `PARITY_n`) -/

/-- **Unconditional `OR_n` Pattern Matrix Lower Bounds (`R_{1/3}^{cc}` and `rank_{1/3}`):**
For every `n d t : ℕ` with `0 < t` and `8 * d^2 < n`:
1. Every `(1/3)`-error public-coin protocol computing `orBool ∘ pmExtract` satisfies
   `t ^ (d + 1) < 225 * 4 ^ (55 * P.cost)`.
2. Every `(1/3)`-approximate rank realization of `sgn ∘ orBool ∘ pmExtract` satisfies
   `t ^ (d / 81 + 1) < 16 * r`, and every `(1/6)`-approximate rank realization satisfies
   `t ^ (d + 1) < 49 * r`. -/
theorem or_patternMatrix_unconditional_lb {n d t : ℕ} (ht : 0 < t) (hdn : 8 * d ^ 2 < n) :
    (∀ P : RandProtocol (PMRow n t) (PMCol n t) Bool,
      P.ErrLe (fun x vw v => v = orBool (pmExtract x vw)) (1 / 3) →
      (t : ℝ) ^ (d + 1) < 225 * (4 : ℝ) ^ (55 * P.cost) ∧
      ((d + 1 : ℕ) : ℝ) * Real.logb 2 t - Real.logb 2 225 < 110 * (P.cost : ℝ)) ∧
    (∀ r : ℕ, HasApproxRankLe (fun (x : PMRow n t) (vw : PMCol n t) => sgn (orBool (pmExtract x vw))) (1 / 3) r →
      (t : ℝ) ^ (d / 81 + 1) < 16 * (r : ℝ)) ∧
    (∀ r : ℕ, HasApproxRankLe (fun (x : PMRow n t) (vw : PMCol n t) => sgn (orBool (pmExtract x vw))) (1 / 6) r →
      (t : ℝ) ^ (d + 1) < 49 * (r : ℝ)) := by
  have hdeg := or_not_hasApproxDegLe_of_eight_sq_lt hdn
  exact ⟨sherstov_patternMatrix_randComm_oneThird_lb ht orBool hdeg,
    (sherstov_patternMatrix_approxRank_oneThird_lb ht orBool hdeg).1,
    (sherstov_patternMatrix_approxRank_oneThird_lb ht orBool hdeg).2⟩

/-- **Unconditional `AND_n` Pattern Matrix Lower Bounds (`R_{1/3}^{cc}` and `rank_{1/3}`):**
For every `n d t : ℕ` with `0 < t` and `8 * d^2 < n`, `andBool ∘ pmExtract` satisfies the
identical `Ω(√n · log t)` randomized communication and `t^{Ω(√n)}` approximate-rank bounds. -/
theorem and_patternMatrix_unconditional_lb {n d t : ℕ} (ht : 0 < t) (hdn : 8 * d ^ 2 < n) :
    (∀ P : RandProtocol (PMRow n t) (PMCol n t) Bool,
      P.ErrLe (fun x vw v => v = andBool (pmExtract x vw)) (1 / 3) →
      (t : ℝ) ^ (d + 1) < 225 * (4 : ℝ) ^ (55 * P.cost) ∧
      ((d + 1 : ℕ) : ℝ) * Real.logb 2 t - Real.logb 2 225 < 110 * (P.cost : ℝ)) ∧
    (∀ r : ℕ, HasApproxRankLe (fun (x : PMRow n t) (vw : PMCol n t) => sgn (andBool (pmExtract x vw))) (1 / 3) r →
      (t : ℝ) ^ (d / 81 + 1) < 16 * (r : ℝ)) ∧
    (∀ r : ℕ, HasApproxRankLe (fun (x : PMRow n t) (vw : PMCol n t) => sgn (andBool (pmExtract x vw))) (1 / 6) r →
      (t : ℝ) ^ (d + 1) < 49 * (r : ℝ)) := by
  have hdeg := and_not_hasApproxDegLe_of_eight_sq_lt hdn
  exact ⟨sherstov_patternMatrix_randComm_oneThird_lb ht andBool hdeg,
    (sherstov_patternMatrix_approxRank_oneThird_lb ht andBool hdeg).1,
    (sherstov_patternMatrix_approxRank_oneThird_lb ht andBool hdeg).2⟩

/-- **Unconditional `PARITY_n` Pattern Matrix Randomized, Sign-Rank, & `PP^{cc}` Lower Bounds:**
For every `1 ≤ n` and `0 < t`:
1. `(1/3)`-error randomized communication: `t^n < 225 * 4^(55 * P.cost)` and
   `n * log₂ t - log₂ 225 < 110 * P.cost`.
2. Exact sign-rank: `√(t^n) ≤ r` unconditionally (`parityDual` has `η = 1, ρ = 0, Z_bad = ∅`).
3. Private-coin `PP^{cc}`: `t^n ≤ 4^{P.cost}`, i.e., `(n / 2) * log₂ t ≤ P.cost`. -/
theorem parity_patternMatrix_unconditional_lb {n t : ℕ} (hn : 1 ≤ n) (ht : 0 < t) :
    (∀ P : RandProtocol (PMRow n t) (PMCol n t) Bool,
      P.ErrLe (fun x vw v => v = parityBool (pmExtract x vw)) (1 / 3) →
      (t : ℝ) ^ n < 225 * (4 : ℝ) ^ (55 * P.cost) ∧
      (n : ℝ) * Real.logb 2 t - Real.logb 2 225 < 110 * (P.cost : ℝ)) ∧
    (∀ r : ℕ, HasSignRankLe (fun (x : PMRow n t) (vw : PMCol n t) => sgn (parityBool (pmExtract x vw))) r →
      Real.sqrt ((t : ℝ) ^ n) ≤ (r : ℝ)) ∧
    (∀ P : PrivRandProtocol (PMRow n t) (PMCol n t) Bool,
      PrivComputesPP P (fun x vw => parityBool (pmExtract x vw)) →
      (t : ℝ) ^ n ≤ (4 : ℝ) ^ P.cost ∧ ((n : ℝ) / 2) * Real.logb 2 t ≤ (P.cost : ℝ)) := by
  have hsub1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have happrox_deg : ¬ HasApproxDegLe (sgnFn (parityBool (n := n))) (1 / 3) (n - 1) :=
    (parity_deg_exact_lb hn).1 (by norm_num)
  obtain ⟨_, hdual, _, habs_dual⟩ := parityDual_spec hn
  have hsmooth : ∀ z : Fin n → Bool, z ∉ (∅ : Finset (Fin n → Bool)) →
      (1 : ℝ) / ((2 ^ n : ℕ) : ℝ) ≤ |parityDual n z| := fun z _ => by
    rw [habs_dual z, one_div]
  have hsm := sherstov_patternMatrix_smooth_signRank_and_pp_lb ht parityBool (parityDual n)
    hdual ∅ 1 0 zero_lt_one le_rfl (by simp) hsmooth
  refine ⟨?_, fun r hr => ?_, fun P hP => ?_⟩
  · have := sherstov_patternMatrix_randComm_oneThird_lb ht (parityBool (n := n)) happrox_deg
    simpa [hsub1] using this
  · simpa [hsub1] using (hsm.1 r hr).2 rfl
  · have hpp : (t : ℝ) ^ n ≤ (4 : ℝ) ^ P.cost := by
      simpa [hsub1] using (hsm.2 P hP).2 rfl
    refine ⟨hpp, ?_⟩
    have htwo : (1 : ℝ) < 2 := by norm_num
    have hpow_pos : (0 : ℝ) < (t : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr ht) _
    have hlog := Real.logb_le_logb_of_le htwo hpow_pos hpp
    rw [Real.logb_pow] at hlog
    have h4pow : Real.logb 2 ((4 : ℝ) ^ P.cost) = ((2 * P.cost : ℕ) : ℝ) := by
      have h4eq : (4 : ℝ) ^ P.cost = (2 : ℝ) ^ (2 * P.cost) := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
      rw [h4eq, Real.logb_pow, Real.logb_self_eq_one htwo, mul_one]
    rw [h4pow] at hlog
    push_cast at hlog
    linarith

end PNP.SherstovDiscrepancyAndCommLB