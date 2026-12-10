/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BBCMWBlockSensitivityDegreeCore
import PNP.DruckerMinimaxSymmetricDistCore

/-!
# LZ '23 Module 1: Smooth Hypergraph Covers, Fractional Certificates, & Bounded Block Markov

This module develops the complexity measures for `[0, 1]`-bounded functions on the Boolean cube,
finite minimax LP duality between smooth block distributions and fractional coordinate covers, and
the degree-`d` bounded block Markov inequality from Shachar Lovett and Jiapeng Zhang,
*"Fractional Certificates for Bounded Functions"*, *14th Innovations in Theoretical Computer
Science Conference (ITCS 2023)*, LIPIcs Vol. 251, Art. 84, pp. 84:1–84:13,
`https://doi.org/10.4230/LIPIcs.ITCS.2023.84` (Sections 2 and 3.1).

## Main Contents

1. **Bounded `[0, 1]` Functions & `ε`-Sensitive Blocks (`Section 1`):**
   - `IsUnitBounded`, `flipBlock` involutive and symmetric-difference algebra (`flipBlock_symmDiff`),
     input difference sets `diffSet`, and `ε`-sensitive block families `sensBlocks f x ε` (`S_ε(f, x)`).
2. **Integral Complexity Measures & Zero-Black-Box Lemma 14 (`Section 2`):**
   - `ε`-block sensitivity `bsEpsAt` / `bsEps` (Definition 5), `ε`-certificate complexity
     `certEpsAt` / `certEps` and its agreement characterization `isEpsCert_iff_agree` (Definition 6),
     tolerance-free block sensitivity `totalBSAt` / `totalBS` (Definition 11), `Claim 12`
     (`ε · BS_ε(f) ≤ BS(f)`), and **`Lemma 14`** (`BS(f) ≤ 2 d²` for `[0, 1]`-bounded polynomials
     of degree `≤ d`), proved directly from `BBCMWBlockSensitivityDegreeCore.abs_sum_block_diff_le`
     by partitioning disjoint blocks into positive and negative difference sets.
3. **Smooth Distributions, Fractional Covers, & Claim 19 via Finite Minimax (`Section 3`):**
   - `IsPSmooth` (Definition 16), `pSmooth` (Definition 17), `pCover` (Definition 18), **`Claim 19`**
     (`pSmooth S = pCover S` together with exact attainment of both optima) derived directly from
     `DruckerMinimaxSymmetricDistCore.finite_minimax`, plus **`Claims 20, 21, and 22`** (`1/n`
     lower bound, conditioned membership bound `q / p`, and `(p k)²`-smoothness of pairwise
     intersections `⋃_{i ≠ j} (y_i ∩ y_j)`).
4. **Fractional Block Sensitivity, Fractional Certificates, Lemma 10, & Example 9 (`Section 4`):**
   - `fbsEpsAt` / `fbsEps` (Definition 7) and `fcEpsAt` / `fcEps` (Definition 8) incorporating the
     repaired Section 3.1 reciprocal `FC_ε(f, x) = 1 / pCover(S_ε(f, x))` and explicit empty-set
     guard `S_ε(f, x) = ∅ ⇒ FBS_ε(f, x) = FC_ε(f, x) = 0` (`[LZ23-P2-E4]`), **`Lemma 10`**
     (`BS_ε(f, x) ≤ FBS_ε(f, x) = FC_ε(f, x) ≤ C_ε(f, x)`), and **`Example 9`** separating
     `C_{1/2}(avgFn) = Ω(n)` from `FC_ε(avgFn) ≤ 1 / ε` on the normalized Hamming weight function.
-/

set_option autoImplicit false

namespace PNP.LZ23SmoothCoverAndBlockMarkovCore

open Finset
open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.BBCMWQuantumQueryPolyCore (bitVal bitVal_true bitVal_false mono DegLe degLe_bit
  degLe_const)
open PNP.CriticalBlockSensitivityCore (flipBlock flipBlock_empty flipBlock_of_mem
  flipBlock_of_not_mem BlocksDisjoint)
open PNP.BBCMWBlockSensitivityDegreeCore (abs_sum_block_diff_le)
open PNP.DruckerStatisticalConcealingCore (IsDist)
open PNP.DruckerMinimaxSymmetricDistCore (distSet diracDist isDist_diracDist bil bil_diracDist
  bil_eq_sum_col finite_minimax)

/-! ## Section 1: Bounded `[0, 1]` Functions, Block Algebra, & `ε`-Sensitive Blocks -/

section BoundedAndBlocks

variable {n : ℕ}

/-- A real-valued function on `{0, 1}^n` is `[0, 1]`-bounded (`f : {0, 1}^n → [0, 1]`). -/
def IsUnitBounded (f : Assignment n → ℝ) : Prop :=
  ∀ x : Assignment n, 0 ≤ f x ∧ f x ≤ 1

/-- Any two outputs of a `[0, 1]`-bounded function differ by at most `1`. -/
theorem IsUnitBounded.abs_sub_le_one {f : Assignment n → ℝ} (hf : IsUnitBounded f)
    (x y : Assignment n) : |f x - f y| ≤ 1 := by
  have hx := hf x
  have hy := hf y
  rw [abs_le]
  constructor <;> linarith

/-- Constant functions in `[0, 1]` are unit-bounded. -/
theorem isUnitBounded_const {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    IsUnitBounded (fun _ : Assignment n => c) :=
  fun _ => ⟨hc0, hc1⟩

/-- Boolean `0/1`-valued functions promoted via `bitVal ℝ` are unit-bounded. -/
theorem isUnitBounded_bitVal (g : Assignment n → Bool) :
    IsUnitBounded (fun x => bitVal ℝ (g x)) := by
  intro x
  cases hx : g x <;> simp [hx]

/-- Complementing a unit-bounded function `x ↦ 1 - f x` preserves `[0, 1]`-boundedness. -/
theorem IsUnitBounded.one_sub {f : Assignment n → ℝ} (hf : IsUnitBounded f) :
    IsUnitBounded (fun x => 1 - f x) := by
  intro x
  have hx := hf x
  exact ⟨by linarith, by linarith⟩

/-- Flipping the same block twice restores the original input (`(x ⊕ B) ⊕ B = x`). -/
@[simp] theorem flipBlock_self (x : Assignment n) (B : Finset (Fin n)) :
    flipBlock (flipBlock x B) B = x := by
  funext i
  by_cases hi : i ∈ B
  · simp [flipBlock, hi]
  · simp [flipBlock, hi]

/-- Sequential block flips compose via set symmetric difference (`(x ⊕ A) ⊕ B = x ⊕ (A ∆ B)`). -/
theorem flipBlock_symmDiff (x : Assignment n) (A B : Finset (Fin n)) :
    flipBlock (flipBlock x A) B = flipBlock x (symmDiff A B) := by
  funext i
  by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;>
    simp [flipBlock, Finset.mem_symmDiff, hA, hB]

/-- Sequential block flips commute (`(x ⊕ A) ⊕ B = (x ⊕ B) ⊕ A`). -/
theorem flipBlock_comm (x : Assignment n) (A B : Finset (Fin n)) :
    flipBlock (flipBlock x A) B = flipBlock (flipBlock x B) A := by
  rw [flipBlock_symmDiff, flipBlock_symmDiff, symmDiff_comm]

/-- The set of coordinates on which `x` and `y` disagree (`{i ∈ [n] : y_i ≠ x_i}`). -/
def diffSet (x y : Assignment n) : Finset (Fin n) :=
  Finset.univ.filter fun i => y i ≠ x i

/-- Membership in `diffSet x y` holds iff `y i ≠ x i`. -/
@[simp] theorem mem_diffSet {x y : Assignment n} {i : Fin n} :
    i ∈ diffSet x y ↔ y i ≠ x i := by
  simp [diffSet]

/-- Flipping `diffSet x y` on `x` yields `y` (`x ⊕ diffSet(x, y) = y`). -/
@[simp] theorem flipBlock_diffSet (x y : Assignment n) :
    flipBlock x (diffSet x y) = y := by
  funext i
  by_cases h : y i = x i
  · simp [flipBlock, diffSet, h]
  · have hi : i ∈ diffSet x y := mem_diffSet.mpr h
    rw [flipBlock_of_mem hi]
    cases hx : x i <;> cases hy : y i <;> simp_all

/-- The disagreement set between `x` and `x ⊕ B` is `B`. -/
@[simp] theorem diffSet_flipBlock (x : Assignment n) (B : Finset (Fin n)) :
    diffSet x (flipBlock x B) = B := by
  ext i
  by_cases hi : i ∈ B <;> simp [diffSet, flipBlock, hi]

/-- Self-disagreement is empty. -/
@[simp] theorem diffSet_self (x : Assignment n) : diffSet x x = ∅ := by
  ext i
  simp [diffSet]

/-- The family `S_ε(f, x)` of `ε`-sensitive blocks for `f` at `x`:
`{B ⊆ [n] : |f(x ⊕ B) - f(x)| ≥ ε}` (Lovett–Zhang Section 2). -/
noncomputable def sensBlocks (f : Assignment n → ℝ) (x : Assignment n) (ε : ℝ) :
    Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.filter fun B => ε ≤ |f (flipBlock x B) - f x|

/-- Membership characterization for `sensBlocks f x ε`. -/
@[simp] theorem mem_sensBlocks {f : Assignment n → ℝ} {x : Assignment n} {ε : ℝ}
    {B : Finset (Fin n)} :
    B ∈ sensBlocks f x ε ↔ ε ≤ |f (flipBlock x B) - f x| := by
  classical
  simp [sensBlocks]

/-- For `ε > 0`, the empty block is never `ε`-sensitive (`∅ ∉ S_ε(f, x)`). -/
theorem empty_notMem_sensBlocks {f : Assignment n → ℝ} {x : Assignment n} {ε : ℝ} (hε : 0 < ε) :
    (∅ : Finset (Fin n)) ∉ sensBlocks f x ε := by
  rw [mem_sensBlocks, flipBlock_empty, sub_self, abs_zero]
  linarith

/-- For `ε > 0`, every `ε`-sensitive block is nonempty. -/
theorem nonempty_of_mem_sensBlocks {f : Assignment n → ℝ} {x : Assignment n} {ε : ℝ}
    (hε : 0 < ε) {B : Finset (Fin n)} (hB : B ∈ sensBlocks f x ε) : B.Nonempty := by
  rcases B.eq_empty_or_nonempty with rfl | hne
  · exact absurd hB (empty_notMem_sensBlocks hε)
  · exact hne

/-- If `S_ε(f, x)` is nonempty for `ε > 0`, the ambient dimension satisfies `0 < n`. -/
theorem pos_dim_of_sensBlocks_nonempty {f : Assignment n → ℝ} {x : Assignment n} {ε : ℝ}
    (hε : 0 < ε) (hS : (sensBlocks f x ε).Nonempty) : 0 < n := by
  obtain ⟨B, hB⟩ := hS
  obtain ⟨i, _⟩ := nonempty_of_mem_sensBlocks hε hB
  exact Nat.zero_lt_of_lt i.isLt

/-- `S_ε(f, x)` shrinks monotonically as the tolerance `ε` increases. -/
theorem sensBlocks_anti (f : Assignment n → ℝ) (x : Assignment n) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    sensBlocks f x ε₂ ⊆ sensBlocks f x ε₁ := by
  intro B hB
  rw [mem_sensBlocks] at hB ⊢
  exact le_trans hε hB

/-- Symmetry of sensitivity under block flip: `B ∈ S_ε(f, x) ↔ B ∈ S_ε(f, x ⊕ B)`. -/
theorem mem_sensBlocks_flipBlock_iff (f : Assignment n → ℝ) (x : Assignment n) (ε : ℝ)
    (B : Finset (Fin n)) :
    B ∈ sensBlocks f (flipBlock x B) ε ↔ B ∈ sensBlocks f x ε := by
  rw [mem_sensBlocks, mem_sensBlocks, flipBlock_self, abs_sub_comm]

/-- For a `[0, 1]`-bounded function and `ε > 1`, there are no `ε`-sensitive blocks. -/
theorem sensBlocks_eq_empty_of_gt_one {f : Assignment n → ℝ} (hf : IsUnitBounded f)
    (x : Assignment n) {ε : ℝ} (hε : 1 < ε) : sensBlocks f x ε = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro B hB
  rw [mem_sensBlocks] at hB
  have h1 := hf.abs_sub_le_one (flipBlock x B) x
  linarith

/-- A degree-`0` multilinear polynomial is constant on `{0, 1}^n`. -/
theorem eq_const_of_degLe_zero {f : Assignment n → ℝ} (hf : DegLe ℝ f 0)
    (x y : Assignment n) : f x = f y := by
  obtain ⟨c, hc, hrep⟩ := hf
  rw [hrep x, hrep y]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hS : S = ∅
  · subst hS; simp
  · have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
    simp [hc S hpos]

/-- For a degree-`0` polynomial and `ε > 0`, `S_ε(f, x) = ∅`. -/
theorem sensBlocks_eq_empty_of_degLe_zero {f : Assignment n → ℝ} (hf : DegLe ℝ f 0)
    (x : Assignment n) {ε : ℝ} (hε : 0 < ε) : sensBlocks f x ε = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro B hB
  rw [mem_sensBlocks, eq_const_of_degLe_zero hf (flipBlock x B) x, sub_self, abs_zero] at hB
  linarith

end BoundedAndBlocks

/-! ## Section 2: Integral Complexity Measures (`BS_ε`, `C_ε`, `BS`) & Zero-Black-Box Lemma 14 -/

section IntegralMeasures

variable {n : ℕ}

/-- `BS_ε(f, x) ≥ k`: there exist `k` pairwise disjoint blocks in `S_ε(f, x)`
(Lovett–Zhang Definition 5). -/
def HasEpsSensitiveBlocks (f : Assignment n → ℝ) (x : Assignment n) (ε : ℝ) (k : ℕ) : Prop :=
  ∃ B : Fin k → Finset (Fin n), BlocksDisjoint B ∧ ∀ i : Fin k, B i ∈ sensBlocks f x ε

/-- Zero `ε`-sensitive blocks always exist. -/
theorem hasEpsSensitiveBlocks_zero (f : Assignment n → ℝ) (x : Assignment n) (ε : ℝ) :
    HasEpsSensitiveBlocks f x ε 0 :=
  ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩

/-- For `ε > 0`, at most `n` pairwise disjoint `ε`-sensitive blocks fit in `[n]`. -/
theorem HasEpsSensitiveBlocks.le_n {f : Assignment n → ℝ} {x : Assignment n} {ε : ℝ}
    (hε : 0 < ε) {k : ℕ} (h : HasEpsSensitiveBlocks f x ε k) : k ≤ n := by
  obtain ⟨B, hdisj, hsens⟩ := h
  have hne : ∀ i : Fin k, (B i).Nonempty := fun i => nonempty_of_mem_sensBlocks hε (hsens i)
  choose g hg using hne
  have hinj : Function.Injective g := by
    intro i j hij
    by_contra hne'
    exact Finset.disjoint_left.mp (hdisj i j hne') (hg i) (hij ▸ hg j)
  simpa using Fintype.card_le_of_injective g hinj

/-- Downward closure of `HasEpsSensitiveBlocks` in `k`. -/
theorem HasEpsSensitiveBlocks.mono_k {f : Assignment n → ℝ} {x : Assignment n} {ε : ℝ}
    {k k' : ℕ} (h : HasEpsSensitiveBlocks f x ε k) (hk : k' ≤ k) :
    HasEpsSensitiveBlocks f x ε k' := by
  obtain ⟨B, hdisj, hsens⟩ := h
  refine ⟨fun i => B (Fin.castLE hk i), fun i j hij => hdisj _ _ ?_, fun i => hsens _⟩
  exact fun heq => hij (Fin.castLE_injective hk heq)

/-- Antitonicity of `HasEpsSensitiveBlocks` in `ε`. -/
theorem HasEpsSensitiveBlocks.anti_eps {f : Assignment n → ℝ} {x : Assignment n} {ε₁ ε₂ : ℝ}
    (hε : ε₁ ≤ ε₂) {k : ℕ} (h : HasEpsSensitiveBlocks f x ε₂ k) :
    HasEpsSensitiveBlocks f x ε₁ k := by
  obtain ⟨B, hdisj, hsens⟩ := h
  exact ⟨B, hdisj, fun i => sensBlocks_anti f x hε (hsens i)⟩

/-- **Definition 5 (`BS_ε(f, x)`):** `ε`-block sensitivity of `f` at `x` (guarded to `0` if
`ε ≤ 0`). -/
noncomputable def bsEpsAt (f : Assignment n → ℝ) (x : Assignment n) (ε : ℝ) : ℕ := by
  classical
  exact if 0 < ε then Nat.findGreatest (HasEpsSensitiveBlocks f x ε) n else 0

/-- Global `ε`-block sensitivity `BS_ε(f) = max_x BS_ε(f, x)`. -/
noncomputable def bsEps (f : Assignment n → ℝ) (ε : ℝ) : ℕ :=
  Finset.univ.sup fun x => bsEpsAt f x ε

/-- `bsEpsAt f x ε` is witnessed by `bsEpsAt f x ε` pairwise disjoint `ε`-sensitive blocks. -/
theorem hasEpsSensitiveBlocks_bsEpsAt (f : Assignment n → ℝ) (x : Assignment n) (ε : ℝ) :
    HasEpsSensitiveBlocks f x ε (bsEpsAt f x ε) := by
  classical
  unfold bsEpsAt
  split_ifs with hε
  · exact Nat.findGreatest_spec (Nat.zero_le n) (hasEpsSensitiveBlocks_zero f x ε)
  · exact hasEpsSensitiveBlocks_zero f x ε

/-- For `ε > 0`, every pairwise disjoint `ε`-sensitive block family has size `≤ bsEpsAt f x ε`. -/
theorem le_bsEpsAt {f : Assignment n → ℝ} {x : Assignment n} {ε : ℝ} (hε : 0 < ε) {k : ℕ}
    (h : HasEpsSensitiveBlocks f x ε k) : k ≤ bsEpsAt f x ε := by
  classical
  unfold bsEpsAt
  rw [ite_eq_left hε]
  exact Nat.le_findGreatest (h.le_n hε) h

/-- Local `ε`-block sensitivity is bounded by global `ε`-block sensitivity. -/
theorem bsEpsAt_le_bsEps (f : Assignment n → ℝ) (x : Assignment n) (ε : ℝ) :
    bsEpsAt f x ε ≤ bsEps f ε :=
  Finset.le_sup (f := fun z => bsEpsAt f z ε) (Finset.mem_univ x)

/-- For `ε > 0`, every pairwise disjoint `ε`-sensitive block family has size `≤ bsEps f ε`. -/
theorem le_bsEps {f : Assignment n → ℝ} {x : Assignment n} {ε : ℝ} (hε : 0 < ε) {k : ℕ}
    (h : HasEpsSensitiveBlocks f x ε k) : k ≤ bsEps f ε :=
  (le_bsEpsAt hε h).trans (bsEpsAt_le_bsEps f x ε)

/-- `bsEpsAt f x ε ≤ n`. -/
theorem bsEpsAt_le_n (f : Assignment n → ℝ) (x : Assignment n) (ε : ℝ) :
    bsEpsAt f x ε ≤ n := by
  classical
  unfold bsEpsAt
  split_ifs
  · exact Nat.findGreatest_le n
  · exact Nat.zero_le n

/-- `bsEps f ε ≤ n`. -/
theorem bsEps_le_n (f : Assignment n → ℝ) (ε : ℝ) : bsEps f ε ≤ n :=
  Finset.sup_le fun x _ => bsEpsAt_le_n f x ε

/-- When `S_ε(f, x) = ∅`, `bsEpsAt f x ε = 0`. -/
theorem bsEpsAt_eq_zero_of_sensBlocks_empty {f : Assignment n → ℝ} {x : Assignment n} {ε : ℝ}
    (h : sensBlocks f x ε = ∅) : bsEpsAt f x ε = 0 := by
  have hk := hasEpsSensitiveBlocks_bsEpsAt f x ε
  rcases Nat.eq_zero_or_pos (bsEpsAt f x ε) with h0 | hpos
  · exact h0
  · obtain ⟨B, -, hsens⟩ := hk
    have hmem := hsens ⟨0, hpos⟩
    rw [h] at hmem
    exact absurd hmem (Finset.notMem_empty _)

/-- A set `I ⊆ [n]` is an `ε`-certificate for `f` at `x` when `I` intersects every `B ∈ S_ε(f, x)`
(Lovett–Zhang Definition 6). -/
def IsEpsCert (f : Assignment n → ℝ) (x : Assignment n) (ε : ℝ) (I : Finset (Fin n)) : Prop :=
  ∀ B ∈ sensBlocks f x ε, (I ∩ B).Nonempty

/-- **Definition 6 Equivalence:** `I` intersects all blocks in `S_ε(f, x)` iff every `y` agreeing
with `x` on `I` satisfies `|f y - f x| < ε`. -/
theorem isEpsCert_iff_agree (f : Assignment n → ℝ) (x : Assignment n) (ε : ℝ)
    (I : Finset (Fin n)) :
    IsEpsCert f x ε I ↔ ∀ y : Assignment n, (∀ i ∈ I, y i = x i) → |f y - f x| < ε := by
  constructor
  · intro hcert y hagree
    by_contra hnot
    have hge : ε ≤ |f y - f x| := le_of_not_gt hnot
    have hmem : diffSet x y ∈ sensBlocks f x ε := by
      rw [mem_sensBlocks, flipBlock_diffSet]
      exact hge
    obtain ⟨i, hi⟩ := hcert _ hmem
    obtain ⟨hiI, hiD⟩ := Finset.mem_inter.mp hi
    exact (mem_diffSet.mp hiD) (hagree i hiI)
  · intro hagree B hB
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hsame : ∀ i ∈ I, flipBlock x B i = x i := by
      intro i hiI
      refine flipBlock_of_not_mem fun hiB => ?_
      have : i ∈ (∅ : Finset (Fin n)) := hempty ▸ Finset.mem_inter.mpr ⟨hiI, hiB⟩
      exact Finset.notMem_empty i this
    have hlt := hagree (flipBlock x B) hsame
    have hge := mem_sensBlocks.mp hB
    linarith

/-- For `ε > 0`, the full coordinate set `Finset.univ` is always an `ε`-certificate. -/
theorem isEpsCert_univ {f : Assignment n → ℝ} {x : Assignment n} {ε : ℝ} (hε : 0 < ε) :
    IsEpsCert f x ε Finset.univ := by
  intro B hB
  rw [Finset.univ_inter]
  exact nonempty_of_mem_sensBlocks hε hB

/-- The empty set is an `ε`-certificate iff `S_ε(f, x) = ∅`. -/
theorem isEpsCert_empty_iff (f : Assignment n → ℝ) (x : Assignment n) (ε : ℝ) :
    IsEpsCert f x ε ∅ ↔ sensBlocks f x ε = ∅ := by
  constructor
  · intro h
    rw [Finset.eq_empty_iff_forall_notMem]
    intro B hB
    obtain ⟨i, hi⟩ := h B hB
    rw [Finset.empty_inter] at hi
    exact Finset.notMem_empty i hi
  · intro h B hB
    rw [h] at hB
    exact absurd hB (Finset.notMem_empty _)

/-- **Definition 6 (`C_ε(f, x)`):** `ε`-certificate complexity of `f` at `x`, defined as the
minimum cardinality of an `ε`-certificate (or `0` when no `ε`-certificate exists, which occurs only
if `ε ≤ 0` and `∅ ∈ S_ε`). -/
noncomputable def certEpsAt (f : Assignment n → ℝ) (x : Assignment n) (ε : ℝ) : ℕ := by
  classical
  exact if h : ∃ I : Finset (Fin n), IsEpsCert f x ε I then
    (Finset.univ.filter (IsEpsCert f x ε)).inf'
      ⟨h.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.choose_spec⟩⟩ Finset.card
  else 0

/-- Global `ε`-certificate complexity `C_ε(f) = max_x C_ε(f, x)`. -/
noncomputable def certEps (f : Assignment n → ℝ) (ε : ℝ) : ℕ :=
  Finset.univ.sup fun x => certEpsAt f x ε

/-- For `ε > 0`, `certEpsAt f x ε` is attained by an `ε`-certificate `I` of size `certEpsAt f x ε`. -/
theorem exists_isEpsCert_card_eq_certEpsAt {f : Assignment n → ℝ} {x : Assignment n} {ε : ℝ}
    (hε : 0 < ε) :
    ∃ I : Finset (Fin n), IsEpsCert f x ε I ∧ I.card = certEpsAt f x ε := by
  classical
  have hex : ∃ I : Finset (Fin n), IsEpsCert f x ε I := ⟨Finset.univ, isEpsCert_univ hε⟩
  have hne : (Finset.univ.filter (IsEpsCert f x ε)).Nonempty :=
    ⟨hex.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex.choose_spec⟩⟩
  obtain ⟨I, hImem, hIeq⟩ := Finset.exists_mem_eq_inf' hne Finset.card
  refine ⟨I, (Finset.mem_filter.mp hImem).2, ?_⟩
  unfold certEpsAt
  rw [dite_eq_left hex]
  exact hIeq.symm

/-- Every `ε`-certificate has cardinality at least `certEpsAt f x ε`. -/
theorem certEpsAt_le_card {f : Assignment n → ℝ} {x : Assignment n} {ε : ℝ}
    {I : Finset (Fin n)} (hI : IsEpsCert f x ε I) : certEpsAt f x ε ≤ I.card := by
  classical
  have hex : ∃ J : Finset (Fin n), IsEpsCert f x ε J := ⟨I, hI⟩
  unfold certEpsAt
  rw [dite_eq_left hex]
  exact Finset.inf'_le Finset.card (Finset.mem_filter.mpr ⟨Finset.mem_univ I, hI⟩)

/-- Local `ε`-certificate complexity is bounded by global `ε`-certificate complexity. -/
theorem certEpsAt_le_certEps (f : Assignment n → ℝ) (x : Assignment n) (ε : ℝ) :
    certEpsAt f x ε ≤ certEps f ε :=
  Finset.le_sup (f := fun z => certEpsAt f z ε) (Finset.mem_univ x)

/-- `certEpsAt f x ε ≤ n` for `ε > 0`. -/
theorem certEpsAt_le_n {f : Assignment n → ℝ} {x : Assignment n} {ε : ℝ} (hε : 0 < ε) :
    certEpsAt f x ε ≤ n := by
  calc certEpsAt f x ε ≤ (Finset.univ : Finset (Fin n)).card :=
        certEpsAt_le_card (isEpsCert_univ hε)
    _ = n := Finset.card_fin n

/-- When `S_ε(f, x) = ∅`, `certEpsAt f x ε = 0`. -/
theorem certEpsAt_eq_zero_of_sensBlocks_empty {f : Assignment n → ℝ} {x : Assignment n} {ε : ℝ}
    (h : sensBlocks f x ε = ∅) : certEpsAt f x ε = 0 :=
  Nat.eq_zero_of_le_zero (certEpsAt_le_card ((isEpsCert_empty_iff f x ε).mpr h))

/-- The finite family of all `n`-tuples of pairwise disjoint blocks in `[n]` (possibly empty).
Every arbitrary-length pairwise disjoint block family `B : Fin k → Finset (Fin n)` has at most `n`
nonempty blocks and therefore has the exact same variation sum as an element of
`disjointBlockFamilies n`. -/
noncomputable def disjointBlockFamilies (n : ℕ) : Finset (Fin n → Finset (Fin n)) := by
  classical
  exact Finset.univ.filter BlocksDisjoint

/-- The all-empty `n`-tuple of blocks is pairwise disjoint. -/
theorem emptyFamily_mem_disjointBlockFamilies (n : ℕ) :
    (fun _ : Fin n => (∅ : Finset (Fin n))) ∈ disjointBlockFamilies n := by
  classical
  rw [disjointBlockFamilies, Finset.mem_filter]
  exact ⟨Finset.mem_univ _, fun _ _ _ => Finset.disjoint_empty_left _⟩

/-- **Definition 11 (`BS(f, x)`):** tolerance-free total-variation block sensitivity of `f` at `x`,
`max_{B_1, …, B_k pairwise disjoint} ∑_i |f(x) - f(x ⊕ B_i)|`. -/
noncomputable def totalBSAt (f : Assignment n → ℝ) (x : Assignment n) : ℝ :=
  (disjointBlockFamilies n).sup' ⟨_, emptyFamily_mem_disjointBlockFamilies n⟩
    fun B => ∑ i : Fin n, |f x - f (flipBlock x (B i))|

/-- Global tolerance-free block sensitivity `BS(f) = max_x BS(f, x)`. -/
noncomputable def totalBS (f : Assignment n → ℝ) : ℝ :=
  Finset.univ.sup' ⟨fun _ => false, Finset.mem_univ _⟩ (totalBSAt f)

/-- `BS(f, x) ≥ 0`. -/
theorem totalBSAt_nonneg (f : Assignment n → ℝ) (x : Assignment n) : 0 ≤ totalBSAt f x := by
  have h0 : (0 : ℝ) =
      ∑ _i : Fin n, |f x - f (flipBlock x (∅ : Finset (Fin n)))| := by
    simp
  rw [h0]
  exact Finset.le_sup' (fun B : Fin n → Finset (Fin n) =>
    ∑ i : Fin n, |f x - f (flipBlock x (B i))|) (emptyFamily_mem_disjointBlockFamilies n)

/-- `BS(f, x) ≤ BS(f)`. -/
theorem totalBSAt_le_totalBS (f : Assignment n → ℝ) (x : Assignment n) :
    totalBSAt f x ≤ totalBS f :=
  Finset.le_sup' (totalBSAt f) (Finset.mem_univ x)

/-- `BS(f) ≥ 0`. -/
theorem totalBS_nonneg (f : Assignment n → ℝ) : 0 ≤ totalBS f :=
  le_trans (totalBSAt_nonneg f (fun _ => false)) (totalBSAt_le_totalBS f (fun _ => false))

/-- `totalBSAt f x` is attained by a pairwise disjoint family of `n` blocks. -/
theorem exists_blocks_eq_totalBSAt (f : Assignment n → ℝ) (x : Assignment n) :
    ∃ B : Fin n → Finset (Fin n),
      BlocksDisjoint B ∧ ∑ i : Fin n, |f x - f (flipBlock x (B i))| = totalBSAt f x := by
  classical
  obtain ⟨B, hBmem, hBeq⟩ := Finset.exists_mem_eq_sup'
    ⟨_, emptyFamily_mem_disjointBlockFamilies n⟩
    (fun B : Fin n → Finset (Fin n) => ∑ i : Fin n, |f x - f (flipBlock x (B i))|)
  exact ⟨B, (Finset.mem_filter.mp hBmem).2, hBeq.symm⟩

/-- `totalBS f` is attained at some input `x ∈ {0, 1}^n`. -/
theorem exists_eq_totalBS (f : Assignment n → ℝ) : ∃ x : Assignment n, totalBSAt f x = totalBS f := by
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_sup'
    ⟨fun _ : Fin n => false, Finset.mem_univ _⟩ (totalBSAt f)
  exact ⟨x, hx.symm⟩

/-- **Arbitrary-arity disjoint-block bound for `BS(f, x)`:** for *any* `k : ℕ` and *any* pairwise
disjoint family `B : Fin k → Finset (Fin n)`,
`∑_{i : Fin k} |f(x) - f(x ⊕ B_i)| ≤ totalBSAt f x`. -/
theorem sum_block_diff_le_totalBSAt (f : Assignment n → ℝ) (x : Assignment n) {k : ℕ}
    {B : Fin k → Finset (Fin n)} (hB : BlocksDisjoint B) :
    ∑ i : Fin k, |f x - f (flipBlock x (B i))| ≤ totalBSAt f x := by
  classical
  let nz : Finset (Fin k) := Finset.univ.filter fun i => (B i).Nonempty
  have hcard : nz.card ≤ n := by
    have hne : ∀ u : ↥nz, (B u.1).Nonempty := fun u => (Finset.mem_filter.mp u.2).2
    choose pick hpick using hne
    have hinj : Function.Injective pick := by
      intro u v huv
      by_contra hne'
      have hne_val : u.1 ≠ v.1 := fun h => hne' (Subtype.ext h)
      exact Finset.disjoint_left.mp (hB u.1 v.1 hne_val) (hpick u) (huv ▸ hpick v)
    simpa using Fintype.card_le_of_injective pick hinj
  let e : Fin nz.card ≃ ↥nz := nz.equivFin.symm
  let B' : Fin n → Finset (Fin n) := fun j =>
    if h : j.val < nz.card then B (e ⟨j.val, h⟩).1 else ∅
  have hB'_disj : BlocksDisjoint B' := by
    intro j₁ j₂ hj
    dsimp only [B']
    split_ifs with h₁ h₂ h₂
    · refine hB _ _ fun heq => hj ?_
      have he : (⟨j₁.val, h₁⟩ : Fin nz.card) = ⟨j₂.val, h₂⟩ :=
        e.injective (Subtype.ext heq)
      exact Fin.ext (congrArg (fun z : Fin nz.card => z.val) he)
    · exact Finset.disjoint_empty_right _
    · exact Finset.disjoint_empty_left _
    · exact Finset.disjoint_empty_left _
  have hB'_mem : B' ∈ disjointBlockFamilies n := by
    rw [disjointBlockFamilies, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hB'_disj⟩
  have hsum_eq : ∑ i : Fin k, |f x - f (flipBlock x (B i))| =
      ∑ j : Fin n, |f x - f (flipBlock x (B' j))| := by
    have h1 : ∑ i : Fin k, |f x - f (flipBlock x (B i))| =
        ∑ i ∈ nz, |f x - f (flipBlock x (B i))| := by
      symm
      refine Finset.sum_subset (Finset.subset_univ nz) fun i _ hi => ?_
      have hemp : B i = ∅ := by
        rw [ ← Finset.not_nonempty_iff_eq_empty]
        exact fun hne => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      simp [hemp]
    have h2 : ∑ i ∈ nz, |f x - f (flipBlock x (B i))| =
        ∑ u : Fin nz.card, |f x - f (flipBlock x (B (e u).1))| := by
      rw [← Finset.sum_coe_sort nz]
      exact (Fintype.sum_equiv e
        (fun u : Fin nz.card => |f x - f (flipBlock x (B (e u).1))|)
        (fun s : ↥nz => |f x - f (flipBlock x (B s.1))|)
        fun _ => rfl).symm
    have h3 : ∑ j : Fin n, |f x - f (flipBlock x (B' j))| =
        ∑ j : Fin n, if h : j.val < nz.card then
          |f x - f (flipBlock x (B (e ⟨j.val, h⟩).1))| else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [B']
      split_ifs with h
      · rfl
      · simp
    have h4 : (∑ j : Fin n, if h : j.val < nz.card then
          |f x - f (flipBlock x (B (e ⟨j.val, h⟩).1))| else 0) =
        ∑ u : Fin nz.card, |f x - f (flipBlock x (B (e u).1))| := by
      symm
      refine Finset.sum_bij_ne_zero (fun (u : Fin nz.card) _ _ => Fin.castLE hcard u)
        (fun _ _ _ => Finset.mem_univ _)
        (fun u₁ _ _ u₂ _ _ h => Fin.castLE_injective hcard h)
        (fun j _ hj => ?_)
        (fun u _ _ => by simp [u.isLt])
      have hlt : j.val < nz.card := by
        by_contra hge
        simp [hge] at hj
      exact ⟨⟨j.val, hlt⟩, Finset.mem_univ _, by simpa [hlt] using hj, Fin.ext rfl⟩
    rw [h1, h2, h3, h4]
  rw [hsum_eq]
  exact Finset.le_sup' (fun C : Fin n → Finset (Fin n) =>
    ∑ i : Fin n, |f x - f (flipBlock x (C i))|) hB'_mem

/-- **Claim 12 (local form, Lovett–Zhang Section 2):** `BS(f, x) ≥ ε · BS_ε(f, x)` for all
`ε > 0`. -/
theorem claim12_totalBSAt_ge_eps_mul_bsEpsAt (f : Assignment n → ℝ) (x : Assignment n) {ε : ℝ}
    (_hε : 0 < ε) :
    ε * (bsEpsAt f x ε : ℝ) ≤ totalBSAt f x := by
  obtain ⟨B, hdisj, hsens⟩ := hasEpsSensitiveBlocks_bsEpsAt f x ε
  calc ε * (bsEpsAt f x ε : ℝ)
      = ∑ _i : Fin (bsEpsAt f x ε), ε := by simp [mul_comm]
    _ ≤ ∑ i : Fin (bsEpsAt f x ε), |f x - f (flipBlock x (B i))| := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_sub_comm]
        exact mem_sensBlocks.mp (hsens i)
    _ ≤ totalBSAt f x := sum_block_diff_le_totalBSAt f x hdisj

/-- **Claim 12 (global form):** `BS(f) ≥ ε · BS_ε(f)` for all `ε > 0`. -/
theorem claim12_totalBS_ge_eps_mul_bsEps (f : Assignment n → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ε * (bsEps f ε : ℝ) ≤ totalBS f := by
  have hsup : (bsEps f ε : ℝ) * ε ≤ totalBS f := by
    have hnat : bsEps f ε ≤ Nat.floor (totalBS f / ε) := by
      refine Finset.sup_le fun x _ => ?_
      rw [Nat.le_floor_iff (div_nonneg (totalBS_nonneg f) hε.le)]
      rw [le_div_iff₀ hε]
      calc (bsEpsAt f x ε : ℝ) * ε = ε * (bsEpsAt f x ε : ℝ) := mul_comm _ _
        _ ≤ totalBSAt f x := claim12_totalBSAt_ge_eps_mul_bsEpsAt f x hε
        _ ≤ totalBS f := totalBSAt_le_totalBS f x
    have hreal : (bsEps f ε : ℝ) ≤ totalBS f / ε :=
      le_trans (Nat.cast_le.mpr hnat)
        (Nat.floor_le (div_nonneg (totalBS_nonneg f) hε.le))
    rwa [le_div_iff₀ hε] at hreal
  linarith

/-- **Claim 12 (division form):** `BS_ε(f) ≤ BS(f) / ε` for all `ε > 0`. -/
theorem claim12_bsEps_le_div (f : Assignment n → ℝ) {ε : ℝ} (hε : 0 < ε) :
    (bsEps f ε : ℝ) ≤ totalBS f / ε := by
  rw [le_div_iff₀ hε, mul_comm]
  exact claim12_totalBS_ge_eps_mul_bsEps f hε

/-- **Zero-Black-Box Lemma 14 (block-sum form):** for any `[0, 1]`-bounded real multilinear
polynomial `f` of degree at most `d` and any pairwise disjoint blocks `B_1, …, B_k` at `x`,
`∑_{i=1}^k |f(x) - f(x ⊕ B_i)| ≤ 2 d²`.
Proved in 10 lines directly from `BBCMWBlockSensitivityDegreeCore.abs_sum_block_diff_le` applied
separately to the positive-change blocks `{i : f(x) ≤ f(x ⊕ B_i)}` and negative-change blocks
`{i : f(x ⊕ B_i) < f(x)}`. -/
theorem lemma14_sum_block_diff_le_two_deg_sq {f : Assignment n → ℝ} {d : ℕ}
    (hbnd : IsUnitBounded f) (hdeg : DegLe ℝ f d) (x : Assignment n) {k : ℕ}
    {B : Fin k → Finset (Fin n)} (hB : BlocksDisjoint B) :
    ∑ i : Fin k, |f x - f (flipBlock x (B i))| ≤ 2 * (d : ℝ) ^ 2 := by
  classical
  let Ipos : Finset (Fin k) := Finset.univ.filter fun i => f x ≤ f (flipBlock x (B i))
  let Ineg : Finset (Fin k) := Finset.univ.filter fun i => f (flipBlock x (B i)) < f x
  let ePos : Fin Ipos.card ≃ ↥Ipos := Ipos.equivFin.symm
  let eNeg : Fin Ineg.card ≃ ↥Ineg := Ineg.equivFin.symm
  have hBpos : BlocksDisjoint (fun u : Fin Ipos.card => B (ePos u).1) :=
    fun u v huv => hB _ _ fun h => huv (ePos.injective (Subtype.ext h))
  have hBneg : BlocksDisjoint (fun u : Fin Ineg.card => B (eNeg u).1) :=
    fun u v huv => hB _ _ fun h => huv (eNeg.injective (Subtype.ext h))
  have hMpos := abs_sum_block_diff_le hdeg (by norm_num : (0 : ℝ) < 1) hbnd x hBpos
  have hMneg := abs_sum_block_diff_le hdeg (by norm_num : (0 : ℝ) < 1) hbnd x hBneg
  have hpos_sum : ∑ i ∈ Ipos, |f x - f (flipBlock x (B i))| ≤ (d : ℝ) ^ 2 := by
    have heq : ∑ i ∈ Ipos, |f x - f (flipBlock x (B i))| =
        ∑ u : Fin Ipos.card, (f (flipBlock x (B (ePos u).1)) - f x) := by
      have h1 : ∑ i ∈ Ipos, |f x - f (flipBlock x (B i))| =
          ∑ i ∈ Ipos, (f (flipBlock x (B i)) - f x) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hle := (Finset.mem_filter.mp hi).2
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      rw [h1, ← Finset.sum_coe_sort Ipos]
      exact (Fintype.sum_equiv ePos
        (fun u : Fin Ipos.card => f (flipBlock x (B (ePos u).1)) - f x)
        (fun s : ↥Ipos => f (flipBlock x (B s.1)) - f x)
        fun _ => rfl).symm
    rw [heq]
    have hle := le_abs_self (∑ u : Fin Ipos.card, (f (flipBlock x (B (ePos u).1)) - f x))
    linarith
  have hneg_sum : ∑ i ∈ Ineg, |f x - f (flipBlock x (B i))| ≤ (d : ℝ) ^ 2 := by
    have heq : ∑ i ∈ Ineg, |f x - f (flipBlock x (B i))| =
        -(∑ u : Fin Ineg.card, (f (flipBlock x (B (eNeg u).1)) - f x)) := by
      have h1 : ∑ i ∈ Ineg, |f x - f (flipBlock x (B i))| =
          ∑ i ∈ Ineg, (f x - f (flipBlock x (B i))) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hlt := (Finset.mem_filter.mp hi).2
        exact abs_of_pos (sub_pos.mpr hlt)
      rw [h1, ← Finset.sum_coe_sort Ineg]
      have h2 : (∑ s : ↥Ineg, (f x - f (flipBlock x (B s.1)))) =
          ∑ u : Fin Ineg.card, (f x - f (flipBlock x (B (eNeg u).1))) :=
        (Fintype.sum_equiv eNeg
          (fun u : Fin Ineg.card => f x - f (flipBlock x (B (eNeg u).1)))
          (fun s : ↥Ineg => f x - f (flipBlock x (B s.1)))
          fun _ => rfl).symm
      rw [h2, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun u _ => by ring
    rw [heq]
    have hle := neg_le_abs (∑ u : Fin Ineg.card, (f (flipBlock x (B (eNeg u).1)) - f x))
    linarith
  have hsplit : ∑ i : Fin k, |f x - f (flipBlock x (B i))| =
      (∑ i ∈ Ipos, |f x - f (flipBlock x (B i))|) +
      (∑ i ∈ Ineg, |f x - f (flipBlock x (B i))|) := by
    have hdisj : Disjoint Ipos Ineg :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => not_lt_of_ge h1 h2
    have hunion : Ipos ∪ Ineg = Finset.univ := by
      ext i
      simp only [Ipos, Ineg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_of_true (le_or_gt (f x) (f (flipBlock x (B i)))) trivial
    rw [← Finset.sum_union hdisj, hunion]
  linarith

/-- **Lemma 14 (local form):** `BS(f, x) ≤ 2 d²` for `[0, 1]`-bounded degree-`≤ d` polynomials. -/
theorem lemma14_totalBSAt_le_two_deg_sq {f : Assignment n → ℝ} {d : ℕ}
    (hbnd : IsUnitBounded f) (hdeg : DegLe ℝ f d) (x : Assignment n) :
    totalBSAt f x ≤ 2 * (d : ℝ) ^ 2 := by
  obtain ⟨B, hB, hBeq⟩ := exists_blocks_eq_totalBSAt f x
  rw [← hBeq]
  exact lemma14_sum_block_diff_le_two_deg_sq hbnd hdeg x hB

/-- **Lemma 14 (global form, Lovett–Zhang Section 2.1 / Filmus–Hatami–Keller–Lifshitz):**
`BS(f) ≤ 2 d²` for every `[0, 1]`-bounded function computed by a degree-`≤ d` polynomial. -/
theorem lemma14_totalBS_le_two_deg_sq {f : Assignment n → ℝ} {d : ℕ}
    (hbnd : IsUnitBounded f) (hdeg : DegLe ℝ f d) :
    totalBS f ≤ 2 * (d : ℝ) ^ 2 := by
  obtain ⟨x, hx⟩ := exists_eq_totalBS f
  rw [← hx]
  exact lemma14_totalBSAt_le_two_deg_sq hbnd hdeg x

end IntegralMeasures

/-! ## Section 3: Smoothness, Fractional Covers, Claim 19 via `finite_minimax`, & Claims 20–22 -/

section SmoothAndCover

variable {n : ℕ}

/-- A distribution `D : Finset (Fin n) → ℝ` is supported on `S` when `D B = 0` for all `B ∉ S`. -/
def SupportedOn (D : Finset (Fin n) → ℝ) (S : Finset (Finset (Fin n))) : Prop :=
  ∀ B : Finset (Fin n), B ∉ S → D B = 0

/-- Coordinate marginal `Pr_{B ∼ D}[i ∈ B]` of a block distribution `D`. -/
noncomputable def coordProb (D : Finset (Fin n) → ℝ) (i : Fin n) : ℝ :=
  ∑ B : Finset (Fin n), if i ∈ B then D B else 0

/-- **Definition 16 (`p`-smooth distribution):** `D` is a probability distribution over subsets of
`[n]` satisfying `Pr_{B ∼ D}[i ∈ B] ≤ p` for all `i ∈ [n]`. -/
def IsPSmooth (D : Finset (Fin n) → ℝ) (p : ℝ) : Prop :=
  IsDist D ∧ ∀ i : Fin n, coordProb D i ≤ p

/-- Coordinate marginals of a distribution are nonnegative. -/
theorem coordProb_nonneg {D : Finset (Fin n) → ℝ} (hD : IsDist D) (i : Fin n) :
    0 ≤ coordProb D i :=
  Finset.sum_nonneg fun B _ => by split_ifs <;> [exact hD.nonneg B; exact le_rfl]

/-- Coordinate marginals of a distribution are at most `1`. -/
theorem coordProb_le_one {D : Finset (Fin n) → ℝ} (hD : IsDist D) (i : Fin n) :
    coordProb D i ≤ 1 := by
  calc coordProb D i ≤ ∑ B : Finset (Fin n), D B :=
        Finset.sum_le_sum fun B _ => by split_ifs <;> [exact le_rfl; exact hD.nonneg B]
    _ = 1 := hD.sum_eq_one

/-- Restricted sum identity for a distribution supported on `S`. -/
theorem sum_supportedOn_eq_one {D : Finset (Fin n) → ℝ} {S : Finset (Finset (Fin n))}
    (hD : IsDist D) (hsupp : SupportedOn D S) : ∑ B ∈ S, D B = 1 := by
  rw [← hD.sum_eq_one]
  exact Finset.sum_subset (Finset.subset_univ S) fun B _ hB => hsupp B hB

/-- Restricted `coordProb` formula for a distribution supported on `S`. -/
theorem coordProb_eq_sum_supportedOn {D : Finset (Fin n) → ℝ} {S : Finset (Finset (Fin n))}
    (hsupp : SupportedOn D S) (i : Fin n) :
    coordProb D i = ∑ B ∈ S, if i ∈ B then D B else 0 := by
  unfold coordProb
  symm
  refine Finset.sum_subset (Finset.subset_univ S) fun B _ hB => ?_
  simp [hsupp B hB]

/-- **Definition 17 (`p_smooth(S)`):** minimal `p ≥ 0` admitting a `p`-smooth distribution
supported on `S` (explicitly `0` if `S = ∅`). -/
noncomputable def pSmooth (S : Finset (Finset (Fin n))) : ℝ := by
  classical
  exact if S.Nonempty then
    sInf {p : ℝ | 0 ≤ p ∧ ∃ D : Finset (Fin n) → ℝ, SupportedOn D S ∧ IsPSmooth D p}
  else 0

/-- **Definition 18 (`p_cover(S)`):** maximal `p` admitting a coordinate distribution `π` on `[n]`
with `Pr_{i ∼ π}[i ∈ B] ≥ p` for every `B ∈ S` (explicitly `0` if `S = ∅` or `n = 0`). -/
noncomputable def pCover (S : Finset (Finset (Fin n))) : ℝ := by
  classical
  exact if S.Nonempty ∧ 0 < n then
    sSup {p : ℝ | ∃ π : Fin n → ℝ, IsDist π ∧
      ∀ B ∈ S, p ≤ ∑ i : Fin n, if i ∈ B then π i else 0}
  else 0

/-- Incidence matrix `A(B, i) = 1_{i ∈ B}` of the hypergraph `S` on vertex set `[n]`. -/
private def incidencePayoff (S : Finset (Finset (Fin n))) (B : ↥S) (i : Fin n) : ℝ :=
  if i ∈ B.1 then 1 else 0

/-- Saddle-point lemma for `incidencePayoff S` when `S.Nonempty` and `0 < n`, proved directly from
`DruckerMinimaxSymmetricDistCore.finite_minimax`. -/
theorem exists_saddle_smooth_and_cover {S : Finset (Finset (Fin n))}
    (hS : S.Nonempty) (hn : 0 < n) :
    ∃ v : ℝ, (0 ≤ v ∧ v ≤ 1) ∧
      (∃ D : Finset (Fin n) → ℝ, SupportedOn D S ∧ IsPSmooth D v) ∧
      (∃ π : Fin n → ℝ, IsDist π ∧ ∀ B ∈ S, v ≤ ∑ i : Fin n, if i ∈ B then π i else 0) ∧
      (∀ (p : ℝ) (D : Finset (Fin n) → ℝ), SupportedOn D S → IsPSmooth D p → v ≤ p) ∧
      (∀ (q : ℝ) (π : Fin n → ℝ), IsDist π →
        (∀ B ∈ S, q ≤ ∑ i : Fin n, if i ∈ B then π i else 0) → q ≤ v) := by
  classical
  have : Nonempty ↥S := hS.to_subtype
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨ν, hν, π, hπ, hsad⟩ := finite_minimax (incidencePayoff S)
  let v : ℝ := bil (incidencePayoff S) ν π
  let D : Finset (Fin n) → ℝ := fun B => if h : B ∈ S then ν ⟨B, h⟩ else 0
  have hD_supp : SupportedOn D S := fun B hB => dite_eq_right hB
  have hD_dist : IsDist D := by
    refine IsDist.mk (fun B => by dsimp only [D]; split_ifs with h <;> [exact hν.nonneg _; norm_num]) ?_
    have h1 : ∑ B : Finset (Fin n), D B = ∑ B ∈ S, D B :=
      (Finset.sum_subset (Finset.subset_univ S) fun B _ hB => dite_eq_right hB).symm
    rw [h1, ← Finset.sum_coe_sort S]
    have h2 : ∑ b : ↥S, D b.1 = ∑ b : ↥S, ν b :=
      Finset.sum_congr rfl fun b _ => dite_eq_left b.2
    rw [h2]
    exact hν.sum_eq_one
  have hD_coord : ∀ i : Fin n, coordProb D i = bil (incidencePayoff S) ν (diracDist i) := by
    intro i
    rw [coordProb_eq_sum_supportedOn hD_supp, bil_diracDist, ← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun b _ => ?_
    dsimp only [D, incidencePayoff]
    rw [dite_eq_left b.2]
    split_ifs <;> ring
  have hD_smooth : IsPSmooth D v := by
    refine ⟨hD_dist, fun i => ?_⟩
    rw [hD_coord i]
    exact hsad ν hν (diracDist i) (isDist_diracDist i)
  have hπ_cover : ∀ B ∈ S, v ≤ ∑ i : Fin n, if i ∈ B then π i else 0 := by
    intro B hB
    have hrow : bil (incidencePayoff S) (diracDist ⟨B, hB⟩) π =
        ∑ i : Fin n, if i ∈ B then π i else 0 := by
      unfold bil diracDist incidencePayoff
      rw [Finset.sum_eq_single (⟨B, hB⟩ : ↥S)]
      · refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i ∈ B <;> simp [hi]
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [← hrow]
    exact hsad (diracDist (⟨B, hB⟩ : ↥S)) (isDist_diracDist (⟨B, hB⟩ : ↥S)) π hπ
  have hv0 : 0 ≤ v := le_trans (coordProb_nonneg hD_dist ⟨0, hn⟩) (hD_smooth.2 ⟨0, hn⟩)
  have hv1 : v ≤ 1 := by
    have ⟨B₀, hB₀⟩ := hS
    refine le_trans (hπ_cover B₀ hB₀) ?_
    calc (∑ i : Fin n, if i ∈ B₀ then π i else 0) ≤ ∑ i : Fin n, π i :=
          Finset.sum_le_sum fun i _ => by split_ifs <;> [exact le_rfl; exact hπ.nonneg i]
      _ = 1 := hπ.sum_eq_one
  have hlow : ∀ (p : ℝ) (D' : Finset (Fin n) → ℝ), SupportedOn D' S → IsPSmooth D' p → v ≤ p := by
    intro p D' hsupp' ⟨hD', hp'⟩
    let ν' : ↥S → ℝ := fun b => D' b.1
    have hν' : ν' ∈ distSet ↥S := by
      refine IsDist.mk (fun b => hD'.nonneg b.1) ?_
      dsimp only [ν']
      rw [Finset.sum_coe_sort S]
      exact sum_supportedOn_eq_one hD' hsupp'
    calc v ≤ bil (incidencePayoff S) ν' π := hsad ν' hν' π hπ
      _ = ∑ i : Fin n, π i * coordProb D' i := by
          rw [bil_eq_sum_col]
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          rw [coordProb_eq_sum_supportedOn hsupp', ← Finset.sum_coe_sort S]
          refine Finset.sum_congr rfl fun b _ => ?_
          dsimp only [ν', incidencePayoff]
          split_ifs <;> ring
      _ ≤ ∑ i : Fin n, π i * p :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hp' i) (hπ.nonneg i)
      _ = p := by rw [← Finset.sum_mul, hπ.sum_eq_one, one_mul]
  have hhigh : ∀ (q : ℝ) (π' : Fin n → ℝ), IsDist π' →
      (∀ B ∈ S, q ≤ ∑ i : Fin n, if i ∈ B then π' i else 0) → q ≤ v := by
    intro q π' hπ' hq'
    calc q = ∑ b : ↥S, ν b * q := by rw [← Finset.sum_mul, hν.sum_eq_one, one_mul]
      _ ≤ ∑ b : ↥S, ν b * (∑ i : Fin n, if i ∈ b.1 then π' i else 0) :=
          Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hq' b.1 b.2) (hν.nonneg b)
      _ = bil (incidencePayoff S) ν π' := by
          unfold bil incidencePayoff
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> ring
      _ ≤ v := hsad ν hν π' hπ'
  exact ⟨v, ⟨hv0, hv1⟩, ⟨D, hD_supp, hD_smooth⟩, ⟨π, hπ, hπ_cover⟩, hlow, hhigh⟩

/-- **Claim 19 (`p_smooth(S) = p_cover(S)`, Lovett–Zhang Section 3.1):**
LP duality between smooth distributions on `S` and fractional coordinate covers of `S`, proved in
full generality for every `n : ℕ` and every `S ⊆ 2^{[n]}` via `finite_minimax`. -/
theorem claim19_pSmooth_eq_pCover (S : Finset (Finset (Fin n))) :
    pSmooth S = pCover S := by
  classical
  by_cases hS : S.Nonempty
  · by_cases hn : 0 < n
    · obtain ⟨v, ⟨hv0, _⟩, hD, hπ, hlow, hhigh⟩ := exists_saddle_smooth_and_cover hS hn
      have hsInf : pSmooth S = v := by
        unfold pSmooth
        rw [ite_eq_left hS]
        refine le_antisymm ?_ ?_
        · refine csInf_le ⟨0, fun p hp => hp.1⟩ ⟨hv0, hD⟩
        · refine le_csInf ⟨v, hv0, hD⟩ fun p ⟨_, D', hsupp', hsm'⟩ => hlow p D' hsupp' hsm'
      have hsSup : pCover S = v := by
        unfold pCover
        rw [ite_eq_left ⟨hS, hn⟩]
        refine le_antisymm ?_ ?_
        · refine csSup_le ⟨v, hπ⟩ fun q ⟨π', hπ', hq'⟩ => hhigh q π' hπ' hq'
        · refine le_csSup ⟨v, fun q ⟨π', hπ', hq'⟩ => hhigh q π' hπ' hq'⟩ hπ
      rw [hsInf, hsSup]
    · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
      subst hn0
      have hcov : pCover S = 0 := by
        unfold pCover
        rw [ite_eq_right (fun h => Nat.lt_irrefl 0 h.2)]
      rw [hcov]
      unfold pSmooth
      rw [ite_eq_left hS]
      have ⟨B₀, hB₀⟩ := hS
      have hB₀_emp : B₀ = ∅ := Subsingleton.elim B₀ ∅
      subst hB₀_emp
      let D₀ : Finset (Fin 0) → ℝ := fun _ => 1
      have hD₀_dist : IsDist D₀ := by
        refine IsDist.mk (fun _ => by norm_num) ?_
        have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
          ext B
          rw [Finset.mem_singleton]
          exact iff_of_true (Finset.eq_empty_of_forall_notMem fun i : Fin 0 => Fin.elim0 i)
            (Finset.mem_univ B) |>.symm
        rw [huniv]; simp [D₀]
      have hD₀_supp : SupportedOn D₀ S := fun B hB =>
        absurd (Subsingleton.elim B ∅ ▸ hB₀) hB
      have hD₀_sm : IsPSmooth D₀ 0 := ⟨hD₀_dist, fun i => Fin.elim0 i⟩
      refine le_antisymm ?_ ?_
      · exact csInf_le ⟨0, fun p hp => hp.1⟩ ⟨le_rfl, D₀, hD₀_supp, hD₀_sm⟩
      · exact le_csInf ⟨0, le_rfl, D₀, hD₀_supp, hD₀_sm⟩ fun p hp => hp.1
  · unfold pSmooth pCover
    rw [ite_eq_right hS, ite_eq_right (fun h => hS h.1)]

/-- `pSmooth S` is attained by a `pSmooth S`-smooth distribution supported on `S` whenever
`S.Nonempty`. -/
theorem exists_smooth_dist_eq_pSmooth {S : Finset (Finset (Fin n))} (hS : S.Nonempty) :
    ∃ D : Finset (Fin n) → ℝ, SupportedOn D S ∧ IsPSmooth D (pSmooth S) := by
  classical
  by_cases hn : 0 < n
  · obtain ⟨v, ⟨hv0, _⟩, hD, _, hlow, _⟩ := exists_saddle_smooth_and_cover hS hn
    have heq : pSmooth S = v := by
      unfold pSmooth; rw [ite_eq_left hS]
      exact le_antisymm (csInf_le ⟨0, fun _ hp => hp.1⟩ ⟨hv0, hD⟩)
        (le_csInf ⟨v, hv0, hD⟩ fun p ⟨_, D', hsupp', hsm'⟩ => hlow p D' hsupp' hsm')
    rwa [heq]
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0
    have ⟨B₀, hB₀⟩ := hS
    have h0 : pSmooth S = 0 := by
      rw [claim19_pSmooth_eq_pCover]
      unfold pCover
      rw [ite_eq_right (fun h => Nat.lt_irrefl 0 h.2)]
    rw [h0]
    let D₀ : Finset (Fin 0) → ℝ := fun _ => 1
    have hD₀_dist : IsDist D₀ := by
      refine IsDist.mk (fun _ => by norm_num) ?_
      have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
        ext B
        rw [Finset.mem_singleton]
        exact (iff_of_true (Finset.eq_empty_of_forall_notMem fun i : Fin 0 => Fin.elim0 i)
          (Finset.mem_univ B)).symm
      rw [huniv]; simp [D₀]
    exact ⟨D₀, fun B hB => absurd (Subsingleton.elim B B₀ ▸ hB₀) hB, hD₀_dist, fun i => Fin.elim0 i⟩

/-- `pCover S` is attained by a covering distribution `π` on `[n]` whenever `S.Nonempty` and
`0 < n`. -/
theorem exists_cover_dist_eq_pCover {S : Finset (Finset (Fin n))} (hS : S.Nonempty) (hn : 0 < n) :
    ∃ π : Fin n → ℝ, IsDist π ∧
      ∀ B ∈ S, pCover S ≤ ∑ i : Fin n, if i ∈ B then π i else 0 := by
  obtain ⟨v, _, _, hπ, _, hhigh⟩ := exists_saddle_smooth_and_cover hS hn
  have heq : pCover S = v := by
    unfold pCover; rw [ite_eq_left ⟨hS, hn⟩]
    exact le_antisymm (csSup_le ⟨v, hπ⟩ fun q ⟨π', hπ', hq'⟩ => hhigh q π' hπ' hq')
      (le_csSup ⟨v, fun q ⟨π', hπ', hq'⟩ => hhigh q π' hπ' hq'⟩ hπ)
  rwa [heq]

/-- Any `p`-smooth distribution (`p ≥ 0`) supported on `S` upper-bounds `pSmooth S`. -/
theorem pSmooth_le_of_smooth_dist {S : Finset (Finset (Fin n))} {D : Finset (Fin n) → ℝ} {p : ℝ}
    (hp : 0 ≤ p) (hsupp : SupportedOn D S) (hsm : IsPSmooth D p) :
    pSmooth S ≤ p := by
  classical
  have hS : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have := sum_supportedOn_eq_one hsm.1 (hemp ▸ hsupp)
    simp at this
  unfold pSmooth
  rw [ite_eq_left hS]
  exact csInf_le ⟨0, fun _ hq => hq.1⟩ ⟨hp, D, hsupp, hsm⟩

/-- Any covering distribution `π` achieving coverage `q` on a nonempty `S` lower-bounds
`pCover S`. -/
theorem le_pCover_of_cover_dist {S : Finset (Finset (Fin n))} (hS : S.Nonempty)
    {π : Fin n → ℝ} (hπ : IsDist π) {q : ℝ}
    (hq : ∀ B ∈ S, q ≤ ∑ i : Fin n, if i ∈ B then π i else 0) :
    q ≤ pCover S := by
  obtain ⟨⟨i₀, hi₀⟩⟩ := hπ.nonempty
  have hn : 0 < n := Nat.zero_lt_of_lt hi₀
  obtain ⟨v, _, _, hπ_star, _, hhigh⟩ := exists_saddle_smooth_and_cover hS hn
  have heq : pCover S = v := by
    unfold pCover; rw [ite_eq_left ⟨hS, hn⟩]
    exact le_antisymm (csSup_le ⟨v, hπ_star⟩ fun r ⟨π', hπ', hr'⟩ => hhigh r π' hπ' hr')
      (le_csSup ⟨v, fun r ⟨π', hπ', hr'⟩ => hhigh r π' hπ' hr'⟩ hπ_star)
  rw [heq]
  exact hhigh q π hπ hq

/-- `0 ≤ pSmooth S` and `pSmooth S ≤ 1`. -/
theorem pSmooth_bounds (S : Finset (Finset (Fin n))) : 0 ≤ pSmooth S ∧ pSmooth S ≤ 1 := by
  classical
  by_cases hS : S.Nonempty
  · have h0 : 0 ≤ pSmooth S := by
      unfold pSmooth; rw [ite_eq_left hS]
      exact Real.sInf_nonneg fun p hp => hp.1
    obtain ⟨B₀, hB₀⟩ := hS
    let D₀ : Finset (Fin n) → ℝ := diracDist B₀
    have hD₀ : IsDist D₀ := isDist_diracDist B₀
    have hsupp : SupportedOn D₀ S := fun B hB => by
      dsimp only [D₀, diracDist]
      rw [ite_eq_right (fun h : B = B₀ => hB (h ▸ hB₀))]
    have h1 : pSmooth S ≤ 1 :=
      pSmooth_le_of_smooth_dist (by norm_num) hsupp ⟨hD₀, fun i => coordProb_le_one hD₀ i⟩
    exact ⟨h0, h1⟩
  · unfold pSmooth; rw [ite_eq_right hS]; norm_num

/-- Enlarging a nonempty family `S₁ ⊆ S₂` can only decrease `pSmooth` (`pSmooth S₂ ≤ pSmooth S₁`). -/
theorem pSmooth_anti_subset {S₁ S₂ : Finset (Finset (Fin n))} (hS₁ : S₁.Nonempty)
    (hsub : S₁ ⊆ S₂) : pSmooth S₂ ≤ pSmooth S₁ := by
  obtain ⟨D, hsupp, hsm⟩ := exists_smooth_dist_eq_pSmooth hS₁
  exact pSmooth_le_of_smooth_dist (pSmooth_bounds S₁).1
    (fun B hB => hsupp B fun h => hB (hsub h)) hsm

/-- **Claim 20 (Lovett–Zhang Section 3.1):** for any nonempty `S ⊆ 2^{[n]} \ {∅}`,
`0 < n` and `pSmooth S = pCover S ≥ 1 / n`. -/
theorem claim20_pSmooth_ge_inv_n {S : Finset (Finset (Fin n))} (hS : S.Nonempty)
    (hne : (∅ : Finset (Fin n)) ∉ S) :
    0 < n ∧ 1 / (n : ℝ) ≤ pSmooth S := by
  have ⟨B₀, hB₀⟩ := hS
  have hB₀_ne : B₀.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h => hne (h ▸ hB₀)
  obtain ⟨i₀, _⟩ := hB₀_ne
  have hn : 0 < n := Nat.zero_lt_of_lt i₀.isLt
  refine ⟨hn, ?_⟩
  rw [claim19_pSmooth_eq_pCover]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let π : Fin n → ℝ := fun _ => 1 / (n : ℝ)
  have hπ : IsDist π := by
    refine IsDist.mk (fun _ => by positivity) ?_
    simp [π, mul_inv_cancel₀ hn_pos.ne']
  refine le_pCover_of_cover_dist hS hπ fun B hB => ?_
  have hB_ne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h => hne (h ▸ hB)
  obtain ⟨j, hj⟩ := hB_ne
  calc 1 / (n : ℝ) = if j ∈ B then π j else 0 := by simp [π, hj]
    _ ≤ ∑ i : Fin n, if i ∈ B then π i else 0 :=
        Finset.single_le_sum (f := fun i : Fin n => if i ∈ B then π i else 0)
          (fun i _ => by split_ifs <;> [exact hπ.nonneg i; exact le_rfl])
          (Finset.mem_univ j)

/-- **Claim 21 (Lovett–Zhang Section 3.1):** if `0 < p ≤ pSmooth S` and `D` is `q`-smooth (`q ≥ 0`),
then `Pr_{B ∼ D}[B ∈ S] ≤ q / p`.
(Note: holds unconditionally for all `q ≥ 0`, without requiring `q < p`.) -/
theorem claim21_prob_mem_le_div {S : Finset (Finset (Fin n))} {p q : ℝ}
    (hp : 0 < p) (hpS : p ≤ pSmooth S) (hq : 0 ≤ q)
    {D : Finset (Fin n) → ℝ} (hD : IsPSmooth D q) :
    (∑ B ∈ S, D B) ≤ q / p := by
  classical
  set α : ℝ := ∑ B ∈ S, D B with hαdef
  by_cases hα0 : α ≤ 0
  · exact le_trans hα0 (div_nonneg hq hp.le)
  · have hα_pos : 0 < α := lt_of_not_ge hα0
    let D' : Finset (Fin n) → ℝ := fun B => if B ∈ S then D B / α else 0
    have hsupp' : SupportedOn D' S := fun B hB => ite_eq_right hB
    have hdist' : IsDist D' := by
      refine IsDist.mk (fun B => by
        dsimp only [D']; split_ifs <;> [exact div_nonneg (hD.1.nonneg B) hα_pos.le; norm_num]) ?_
      have h1 : ∑ B : Finset (Fin n), D' B = ∑ B ∈ S, D B / α := by
        rw [← Finset.sum_subset (Finset.subset_univ S) (fun B _ hB => ite_eq_right hB)]
        exact Finset.sum_congr rfl fun B hB => ite_eq_left hB
      rw [h1, ← Finset.sum_div, ← hαdef, div_self hα_pos.ne']
    have hsm' : IsPSmooth D' (q / α) := by
      refine ⟨hdist', fun i => ?_⟩
      calc coordProb D' i = (∑ B ∈ S, if i ∈ B then D B else 0) / α := by
            rw [coordProb_eq_sum_supportedOn hsupp', Finset.sum_div]
            refine Finset.sum_congr rfl fun B hB => ?_
            dsimp only [D']
            rw [ite_eq_left hB]
            split_ifs <;> simp
        _ ≤ coordProb D i / α := by
            refine div_le_div_of_nonneg_right ?_ hα_pos.le
            unfold coordProb
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
              fun B _ _ => by split_ifs <;> [exact hD.1.nonneg B; exact le_rfl]
        _ ≤ q / α := div_le_div_of_nonneg_right (hD.2 i) hα_pos.le
    have hp_le : p ≤ q / α :=
      le_trans hpS (pSmooth_le_of_smooth_dist (div_nonneg hq hα_pos.le) hsupp' hsm')
    rw [le_div_iff₀ hα_pos] at hp_le
    rw [le_div_iff₀ hp]
    linarith

/-- `k`-fold product distribution `D^k` on `Fin k → Finset (Fin n)`. -/
noncomputable def prodBlockDist (D : Finset (Fin n) → ℝ) (k : ℕ)
    (y : Fin k → Finset (Fin n)) : ℝ :=
  ∏ j : Fin k, D (y j)

/-- `prodBlockDist D k` is a valid probability distribution when `IsDist D`. -/
theorem isDist_prodBlockDist {D : Finset (Fin n) → ℝ} (hD : IsDist D) (k : ℕ) :
    IsDist (prodBlockDist D k) := by
  refine IsDist.mk (fun y => Finset.prod_nonneg fun j _ => hD.nonneg (y j)) ?_
  unfold prodBlockDist
  rw [← Fintype.prod_sum (fun (_ : Fin k) B => D B)]
  simp [hD.sum_eq_one]

/-- Pairwise-intersection union `⋃_{i ≠ j} (y_i ∩ y_j)` of `k` sampled blocks. -/
def pairwiseInterUnion {k : ℕ} (y : Fin k → Finset (Fin n)) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin k)).offDiag.biUnion fun ij => y ij.1 ∩ y ij.2

/-- Membership characterization for `pairwiseInterUnion`. -/
theorem mem_pairwiseInterUnion {k : ℕ} {y : Fin k → Finset (Fin n)} {ℓ : Fin n} :
    ℓ ∈ pairwiseInterUnion y ↔ ∃ i j : Fin k, i ≠ j ∧ ℓ ∈ y i ∧ ℓ ∈ y j := by
  simp only [pairwiseInterUnion, Finset.mem_biUnion, Finset.mem_offDiag, Finset.mem_univ,
    true_and, Finset.mem_inter, Prod.exists]

/-- **Two-coordinate joint marginal under `D^k`:** for `i ≠ j`,
`Pr_{y ∼ D^k}[ℓ ∈ y_i ∧ ℓ ∈ y_j] = Pr_{B ∼ D}[ℓ ∈ B]²`. -/
theorem sum_prodBlockDist_two_mem {D : Finset (Fin n) → ℝ} (hD : IsDist D) {k : ℕ}
    {i j : Fin k} (hij : i ≠ j) (ℓ : Fin n) :
    (∑ y : Fin k → Finset (Fin n),
      if ℓ ∈ y i ∧ ℓ ∈ y j then prodBlockDist D k y else 0) =
      coordProb D ℓ * coordProb D ℓ := by
  classical
  let g : Fin k → Finset (Fin n) → ℝ := fun r B =>
    if r = i ∨ r = j then (if ℓ ∈ B then D B else 0) else D B
  have hfac : ∀ y : Fin k → Finset (Fin n),
      (if ℓ ∈ y i ∧ ℓ ∈ y j then prodBlockDist D k y else 0) = ∏ r : Fin k, g r (y r) := by
    intro y
    by_cases hi : ℓ ∈ y i <;> by_cases hj : ℓ ∈ y j
    · rw [ite_eq_left ⟨hi, hj⟩]
      unfold prodBlockDist
      refine Finset.prod_congr rfl fun r _ => ?_
      dsimp only [g]
      rcases eq_or_ne r i with rfl | hri
      · simp [hi]
      · rcases eq_or_ne r j with rfl | hrj
        · simp [hj]
        · simp [hri, hrj]
    · rw [ite_eq_right (fun h => hj h.2)]
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      simp [g, hj]
    · rw [ite_eq_right (fun h => hi h.1)]
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [g, hi]
    · rw [ite_eq_right (fun h => hi h.1)]
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [g, hi]
  rw [Finset.sum_congr rfl fun y _ => hfac y, ← Fintype.prod_sum g]
  have hsum : ∀ r : Fin k, ∑ B : Finset (Fin n), g r B =
      if r = i ∨ r = j then coordProb D ℓ else 1 := by
    intro r
    dsimp only [g]
    split_ifs
    · rfl
    · exact hD.sum_eq_one
  simp_rw [hsum]
  rw [Finset.prod_ite]
  have hflt : (Finset.univ.filter fun r : Fin k => r = i ∨ r = j) = {i, j} := by
    ext r; simp
  rw [hflt, Finset.prod_const_one, mul_one, Finset.prod_pair hij]

/-- **Claim 22 (Lovett–Zhang Section 3.1):** for any `p`-smooth distribution `D` (`p ≥ 0`) and any
`k : ℕ`, the distribution of `z = ⋃_{i ≠ j} (y_i ∩ y_j)` under `y_1, …, y_k ∼ D` i.i.d. satisfies
`Pr[ℓ ∈ z] ≤ (p · k)²` for every coordinate `ℓ ∈ [n]`. -/
theorem claim22_pairwiseInter_smooth {D : Finset (Fin n) → ℝ} {p : ℝ} (hp : 0 ≤ p)
    (hD : IsPSmooth D p) (k : ℕ) (ℓ : Fin n) :
    (∑ y : Fin k → Finset (Fin n),
      if ℓ ∈ pairwiseInterUnion y then prodBlockDist D k y else 0) ≤ (p * (k : ℝ)) ^ 2 := by
  classical
  have hpt : ∀ y : Fin k → Finset (Fin n),
      (if ℓ ∈ pairwiseInterUnion y then prodBlockDist D k y else 0) ≤
        ∑ ij ∈ (Finset.univ : Finset (Fin k)).offDiag,
          if ℓ ∈ y ij.1 ∧ ℓ ∈ y ij.2 then prodBlockDist D k y else 0 := by
    intro y
    have hwy : 0 ≤ prodBlockDist D k y := (isDist_prodBlockDist hD.1 k).nonneg y
    by_cases hmem : ℓ ∈ pairwiseInterUnion y
    · rw [ite_eq_left hmem]
      obtain ⟨i, j, hij, hi, hj⟩ := mem_pairwiseInterUnion.mp hmem
      have hij_mem : (i, j) ∈ (Finset.univ : Finset (Fin k)).offDiag :=
        Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩
      calc prodBlockDist D k y
          = if ℓ ∈ y (i, j).1 ∧ ℓ ∈ y (i, j).2 then prodBlockDist D k y else 0 := by
            simp [hi, hj]
        _ ≤ ∑ ij ∈ (Finset.univ : Finset (Fin k)).offDiag,
              if ℓ ∈ y ij.1 ∧ ℓ ∈ y ij.2 then prodBlockDist D k y else 0 :=
            Finset.single_le_sum
              (f := fun ij : Fin k × Fin k =>
                if ℓ ∈ y ij.1 ∧ ℓ ∈ y ij.2 then prodBlockDist D k y else 0)
              (fun _ _ => by split_ifs <;> [exact hwy; exact le_rfl]) hij_mem
    · rw [ite_eq_right hmem]
      exact Finset.sum_nonneg fun uv _ => by split_ifs <;> [exact hwy; exact le_rfl]
  calc (∑ y : Fin k → Finset (Fin n),
        if ℓ ∈ pairwiseInterUnion y then prodBlockDist D k y else 0)
      ≤ ∑ y : Fin k → Finset (Fin n), ∑ ij ∈ (Finset.univ : Finset (Fin k)).offDiag,
          if ℓ ∈ y ij.1 ∧ ℓ ∈ y ij.2 then prodBlockDist D k y else 0 :=
        Finset.sum_le_sum fun y _ => hpt y
    _ = ∑ ij ∈ (Finset.univ : Finset (Fin k)).offDiag,
          ∑ y : Fin k → Finset (Fin n),
            if ℓ ∈ y ij.1 ∧ ℓ ∈ y ij.2 then prodBlockDist D k y else 0 :=
        Finset.sum_comm
    _ = ∑ ij ∈ (Finset.univ : Finset (Fin k)).offDiag, (coordProb D ℓ * coordProb D ℓ) := by
        refine Finset.sum_congr rfl fun ij hij => ?_
        exact sum_prodBlockDist_two_mem hD.1 (Finset.mem_offDiag.mp hij).2.2 ℓ
    _ ≤ ∑ _ij ∈ (Finset.univ : Finset (Fin k)).offDiag, (p * p) := by
        refine Finset.sum_le_sum fun _ _ => ?_
        exact mul_le_mul (hD.2 ℓ) (hD.2 ℓ) (coordProb_nonneg hD.1 ℓ) hp
    _ = (((Finset.univ : Finset (Fin k)).offDiag.card : ℝ)) * (p * p) := by
        simp
    _ ≤ ((k : ℝ) * (k : ℝ)) * (p * p) := by
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hp hp)
        have hcard : (Finset.univ : Finset (Fin k)).offDiag.card ≤ k * k := by
          rw [Finset.offDiag_card, Finset.card_fin]
          exact Nat.sub_le (k * k) k
        exact_mod_cast hcard
    _ = (p * (k : ℝ)) ^ 2 := by ring

end SmoothAndCover

/-! ## Section 4: `FBS_ε`, `FC_ε`, Cold-P2 Fix `[LZ23-P2-E4]`, Lemma 10, & Example 9 -/

section FractionalMeasures

variable {n : ℕ}

/-- **Definition 7 & Section 3.1 (`FBS_ε(f, x)` with explicit `S_ε = ∅` guard, `[LZ23-P2-E4]`):**
`FBS_ε(f, x) = 1 / pSmooth(S_ε(f, x))` when `S_ε(f, x)` is nonempty, and `0` when `S_ε(f, x) = ∅`. -/
noncomputable def fbsEpsAt (f : Assignment n → ℝ) (x : Assignment n) (ε : ℝ) : ℝ := by
  classical
  exact if (sensBlocks f x ε).Nonempty then 1 / pSmooth (sensBlocks f x ε) else 0

/-- **Definition 8 & Repaired Section 3.1 (`FC_ε(f, x)` with reciprocal & `S_ε = ∅` guard,
`[LZ23-P2-E4]`):**
`FC_ε(f, x) = 1 / pCover(S_ε(f, x))` when `S_ε(f, x)` is nonempty (fixing the missing `1 / ·`
reciprocal on Lovett–Zhang Section 3.1 L323), and `0` when `S_ε(f, x) = ∅`. -/
noncomputable def fcEpsAt (f : Assignment n → ℝ) (x : Assignment n) (ε : ℝ) : ℝ := by
  classical
  exact if (sensBlocks f x ε).Nonempty then 1 / pCover (sensBlocks f x ε) else 0

/-- Global `ε`-fractional block sensitivity `FBS_ε(f) = max_x FBS_ε(f, x)`. -/
noncomputable def fbsEps (f : Assignment n → ℝ) (ε : ℝ) : ℝ :=
  Finset.univ.sup' ⟨fun _ => false, Finset.mem_univ _⟩ fun x => fbsEpsAt f x ε

/-- Global `ε`-fractional certificate complexity `FC_ε(f) = max_x FC_ε(f, x)`. -/
noncomputable def fcEps (f : Assignment n → ℝ) (ε : ℝ) : ℝ :=
  Finset.univ.sup' ⟨fun _ => false, Finset.mem_univ _⟩ fun x => fcEpsAt f x ε

/-- Explicit empty-set guard for `FBS_ε(f, x)` (`[LZ23-P2-E4]`). -/
theorem fbsEpsAt_of_sensBlocks_empty {f : Assignment n → ℝ} {x : Assignment n} {ε : ℝ}
    (h : sensBlocks f x ε = ∅) : fbsEpsAt f x ε = 0 := by
  classical
  unfold fbsEpsAt
  rw [h, ite_eq_right Finset.not_nonempty_empty]

/-- Explicit empty-set guard for `FC_ε(f, x)` (`[LZ23-P2-E4]`). -/
theorem fcEpsAt_of_sensBlocks_empty {f : Assignment n → ℝ} {x : Assignment n} {ε : ℝ}
    (h : sensBlocks f x ε = ∅) : fcEpsAt f x ε = 0 := by
  classical
  unfold fcEpsAt
  rw [h, ite_eq_right Finset.not_nonempty_empty]

/-- **LP Duality Identity (`FBS_ε(f, x) = FC_ε(f, x)`):** direct consequence of `Claim 19`. -/
theorem fbsEpsAt_eq_fcEpsAt (f : Assignment n → ℝ) (x : Assignment n) (ε : ℝ) :
    fbsEpsAt f x ε = fcEpsAt f x ε := by
  classical
  unfold fbsEpsAt fcEpsAt
  rw [claim19_pSmooth_eq_pCover]

/-- Global LP duality identity `FBS_ε(f) = FC_ε(f)`. -/
theorem fbsEps_eq_fcEps (f : Assignment n → ℝ) (ε : ℝ) :
    fbsEps f ε = fcEps f ε := by
  unfold fbsEps fcEps
  congr 1
  funext x
  exact fbsEpsAt_eq_fcEpsAt f x ε

/-- `0 ≤ FBS_ε(f, x)`. -/
theorem fbsEpsAt_nonneg (f : Assignment n → ℝ) (x : Assignment n) (ε : ℝ) :
    0 ≤ fbsEpsAt f x ε := by
  classical
  unfold fbsEpsAt
  split_ifs
  · exact one_div_nonneg.mpr (pSmooth_bounds _).1
  · exact le_rfl

/-- `0 ≤ FC_ε(f, x)`. -/
theorem fcEpsAt_nonneg (f : Assignment n → ℝ) (x : Assignment n) (ε : ℝ) :
    0 ≤ fcEpsAt f x ε := by
  rw [← fbsEpsAt_eq_fcEpsAt]
  exact fbsEpsAt_nonneg f x ε

/-- `FBS_ε(f, x) ≤ FBS_ε(f)`. -/
theorem fbsEpsAt_le_fbsEps (f : Assignment n → ℝ) (x : Assignment n) (ε : ℝ) :
    fbsEpsAt f x ε ≤ fbsEps f ε :=
  Finset.le_sup' (fun z => fbsEpsAt f z ε) (Finset.mem_univ x)

/-- `FC_ε(f, x) ≤ FC_ε(f)`. -/
theorem fcEpsAt_le_fcEps (f : Assignment n → ℝ) (x : Assignment n) (ε : ℝ) :
    fcEpsAt f x ε ≤ fcEps f ε :=
  Finset.le_sup' (fun z => fcEpsAt f z ε) (Finset.mem_univ x)

/-- `0 ≤ FBS_ε(f)`. -/
theorem fbsEps_nonneg (f : Assignment n → ℝ) (ε : ℝ) : 0 ≤ fbsEps f ε :=
  le_trans (fbsEpsAt_nonneg f (fun _ => false) ε) (fbsEpsAt_le_fbsEps f (fun _ => false) ε)

/-- `0 ≤ FC_ε(f)`. -/
theorem fcEps_nonneg (f : Assignment n → ℝ) (ε : ℝ) : 0 ≤ fcEps f ε := by
  rw [← fbsEps_eq_fcEps]
  exact fbsEps_nonneg f ε

/-- `FBS_ε(f)` is attained at some input `x ∈ {0, 1}^n`. -/
theorem exists_fbsEpsAt_eq_fbsEps (f : Assignment n → ℝ) (ε : ℝ) :
    ∃ x : Assignment n, fbsEpsAt f x ε = fbsEps f ε := by
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_sup'
    ⟨fun _ : Fin n => false, Finset.mem_univ _⟩ (fun z => fbsEpsAt f z ε)
  exact ⟨x, hx.symm⟩

/-- When `S_ε(f, x)` is nonempty and `ε > 0`, `1 ≤ FBS_ε(f, x)` and `FBS_ε(f, x) ≤ n`. -/
theorem fbsEpsAt_bounds_of_nonempty {f : Assignment n → ℝ} {x : Assignment n} {ε : ℝ}
    (hε : 0 < ε) (hS : (sensBlocks f x ε).Nonempty) :
    1 ≤ fbsEpsAt f x ε ∧ fbsEpsAt f x ε ≤ (n : ℝ) := by
  classical
  obtain ⟨hn, hinv⟩ := claim20_pSmooth_ge_inv_n hS (empty_notMem_sensBlocks hε)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hp_pos : 0 < pSmooth (sensBlocks f x ε) := lt_of_lt_of_le (by positivity) hinv
  have hp_le1 : pSmooth (sensBlocks f x ε) ≤ 1 := (pSmooth_bounds _).2
  unfold fbsEpsAt
  rw [ite_eq_left hS]
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hp_pos, one_mul]
    exact hp_le1
  · rw [div_le_iff₀ hp_pos]
    have hmul := mul_le_mul_of_nonneg_left hinv hn_pos.le
    rw [mul_one_div_cancel hn_pos.ne'] at hmul
    linarith

/-- For `ε > 0`, `FBS_ε(f, x) ≤ n` unconditionally (including when `S_ε(f, x) = ∅` or `n = 0`). -/
theorem fbsEpsAt_le_n {f : Assignment n → ℝ} {x : Assignment n} {ε : ℝ} (hε : 0 < ε) :
    fbsEpsAt f x ε ≤ (n : ℝ) := by
  classical
  by_cases hS : (sensBlocks f x ε).Nonempty
  · exact (fbsEpsAt_bounds_of_nonempty hε hS).2
  · unfold fbsEpsAt
    rw [ite_eq_right hS]
    exact Nat.cast_nonneg n

/-- For `ε > 0`, `FBS_ε(f) ≤ n`. -/
theorem fbsEps_le_n {f : Assignment n → ℝ} {ε : ℝ} (hε : 0 < ε) :
    fbsEps f ε ≤ (n : ℝ) :=
  Finset.sup'_le _ _ fun _ _ => fbsEpsAt_le_n hε

/-- **Definition 7 attainment:** when `FBS_ε(f, x) > 0` and `ε > 0`, `S_ε(f, x)` is nonempty and
admits an attaining `(1 / FBS_ε(f, x))`-smooth distribution supported on `S_ε(f, x)`. -/
theorem exists_smooth_dist_for_fbsEpsAt {f : Assignment n → ℝ} {x : Assignment n} {ε : ℝ}
    (hε : 0 < ε) (hpos : 0 < fbsEpsAt f x ε) :
    (sensBlocks f x ε).Nonempty ∧ 0 < pSmooth (sensBlocks f x ε) ∧
      ∃ ν : Finset (Fin n) → ℝ,
        SupportedOn ν (sensBlocks f x ε) ∧ IsPSmooth ν (1 / fbsEpsAt f x ε) := by
  classical
  have hS : (sensBlocks f x ε).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [fbsEpsAt_of_sensBlocks_empty hemp] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨hn, hinv⟩ := claim20_pSmooth_ge_inv_n hS (empty_notMem_sensBlocks hε)
  have hp_pos : 0 < pSmooth (sensBlocks f x ε) :=
    lt_of_lt_of_le (one_div_pos.mpr (Nat.cast_pos.mpr hn)) hinv
  obtain ⟨ν, hsupp, hsm⟩ := exists_smooth_dist_eq_pSmooth hS
  have hrec : 1 / fbsEpsAt f x ε = pSmooth (sensBlocks f x ε) := by
    unfold fbsEpsAt
    rw [ite_eq_left hS, one_div_one_div]
  refine ⟨hS, hp_pos, ν, hsupp, ?_⟩
  rwa [hrec]

/-- **Definition 8 attainment & agreement implication:** when `S_ε(f, x)` is nonempty and `ε > 0`,
`0 < FC_ε(f, x)` and there exists a distribution `π` on `[n]` such that:
1. `Pr_{i ∼ π}[i ∈ B] ≥ 1 / FC_ε(f, x)` for all `B ∈ S_ε(f, x)`, and
2. every `y ∈ {0, 1}^n` with `Pr_{i ∼ π}[y_i ≠ x_i] < 1 / FC_ε(f, x)` satisfies `|f y - f x| < ε`
   (and in particular `|f y - f x| ≤ ε`, Lovett–Zhang Definition 8). -/
theorem exists_cover_dist_for_fcEpsAt {f : Assignment n → ℝ} {x : Assignment n} {ε : ℝ}
    (hε : 0 < ε) (hS : (sensBlocks f x ε).Nonempty) :
    0 < fcEpsAt f x ε ∧
      ∃ π : Fin n → ℝ, IsDist π ∧
        (∀ B ∈ sensBlocks f x ε,
          1 / fcEpsAt f x ε ≤ ∑ i : Fin n, if i ∈ B then π i else 0) ∧
        (∀ y : Assignment n,
          (∑ i : Fin n, if y i ≠ x i then π i else 0) < 1 / fcEpsAt f x ε →
            |f y - f x| < ε) := by
  classical
  have hn : 0 < n := pos_dim_of_sensBlocks_nonempty hε hS
  have hpos : 0 < fcEpsAt f x ε := by
    rw [← fbsEpsAt_eq_fcEpsAt]
    exact lt_of_lt_of_le zero_lt_one (fbsEpsAt_bounds_of_nonempty hε hS).1
  obtain ⟨π, hπ, hcov⟩ := exists_cover_dist_eq_pCover hS hn
  have hrec : 1 / fcEpsAt f x ε = pCover (sensBlocks f x ε) := by
    unfold fcEpsAt
    rw [ite_eq_left hS, one_div_one_div]
  refine ⟨hpos, π, hπ, fun B hB => by rw [hrec]; exact hcov B hB, fun y hlt => ?_⟩
  by_contra hnot
  have hmem : diffSet x y ∈ sensBlocks f x ε := by
    rw [mem_sensBlocks, flipBlock_diffSet]
    exact le_of_not_gt hnot
  have hge : 1 / fcEpsAt f x ε ≤ ∑ i : Fin n, if y i ≠ x i then π i else 0 := by
    have h1 := hcov (diffSet x y) hmem
    rw [← hrec] at h1
    simpa [mem_diffSet] using h1
  linarith

/-- Antitonicity of `FBS_ε(f, x)` in `ε` (`0 < ε₁ ≤ ε₂ ⇒ FBS_{ε₂}(f, x) ≤ FBS_{ε₁}(f, x)`). -/
theorem fbsEpsAt_anti_eps (f : Assignment n → ℝ) (x : Assignment n) {ε₁ ε₂ : ℝ}
    (hε₁ : 0 < ε₁) (h₁₂ : ε₁ ≤ ε₂) :
    fbsEpsAt f x ε₂ ≤ fbsEpsAt f x ε₁ := by
  classical
  have hε₂ : 0 < ε₂ := lt_of_lt_of_le hε₁ h₁₂
  by_cases hS₂ : (sensBlocks f x ε₂).Nonempty
  · have hsub : sensBlocks f x ε₂ ⊆ sensBlocks f x ε₁ := sensBlocks_anti f x h₁₂
    have hS₁ : (sensBlocks f x ε₁).Nonempty := hS₂.mono hsub
    obtain ⟨hn, hinv₁⟩ := claim20_pSmooth_ge_inv_n hS₁ (empty_notMem_sensBlocks hε₁)
    have hp₁ : 0 < pSmooth (sensBlocks f x ε₁) :=
      lt_of_lt_of_le (one_div_pos.mpr (Nat.cast_pos.mpr hn)) hinv₁
    have hp_le : pSmooth (sensBlocks f x ε₁) ≤ pSmooth (sensBlocks f x ε₂) :=
      pSmooth_anti_subset hS₂ hsub
    unfold fbsEpsAt
    rw [ite_eq_left hS₂, ite_eq_left hS₁]
    exact one_div_le_one_div_of_le hp₁ hp_le
  · unfold fbsEpsAt
    rw [ite_eq_right hS₂]
    by_cases hS₁ : (sensBlocks f x ε₁).Nonempty
    · rw [ite_eq_left hS₁]
      exact one_div_nonneg.mpr (pSmooth_bounds _).1
    · rw [ite_eq_right hS₁]

/-- Antitonicity of global `FBS_ε(f)` in `ε` (`0 < ε₁ ≤ ε₂ ⇒ FBS_{ε₂}(f) ≤ FBS_{ε₁}(f)`). -/
theorem fbsEps_anti_eps (f : Assignment n → ℝ) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (h₁₂ : ε₁ ≤ ε₂) :
    fbsEps f ε₂ ≤ fbsEps f ε₁ :=
  Finset.sup'_le _ _ fun x _ =>
    le_trans (fbsEpsAt_anti_eps f x hε₁ h₁₂) (fbsEpsAt_le_fbsEps f x ε₁)

/-- For a `[0, 1]`-bounded function and `ε > 1`, `FBS_ε(f) = 0`. -/
theorem fbsEps_eq_zero_of_gt_one {f : Assignment n → ℝ} (hf : IsUnitBounded f) {ε : ℝ}
    (hε : 1 < ε) : fbsEps f ε = 0 := by
  refine le_antisymm ?_ (fbsEps_nonneg f ε)
  refine Finset.sup'_le _ _ fun x _ => ?_
  rw [fbsEpsAt_of_sensBlocks_empty (sensBlocks_eq_empty_of_gt_one hf x hε)]

/-- For a degree-`0` polynomial and `ε > 0`, `FBS_ε(f) = 0`. -/
theorem fbsEps_eq_zero_of_degLe_zero {f : Assignment n → ℝ} (hf : DegLe ℝ f 0) {ε : ℝ}
    (hε : 0 < ε) : fbsEps f ε = 0 := by
  refine le_antisymm ?_ (fbsEps_nonneg f ε)
  refine Finset.sup'_le _ _ fun x _ => ?_
  rw [fbsEpsAt_of_sensBlocks_empty (sensBlocks_eq_empty_of_degLe_zero hf x hε)]

/-- **Lemma 10 (local form, Lovett–Zhang Section 2):**
`BS_ε(f, x) ≤ FBS_ε(f, x) = FC_ε(f, x) ≤ C_ε(f, x)` for every `f`, `x`, and `ε > 0`. -/
theorem lemma10_chain_at (f : Assignment n → ℝ) (x : Assignment n) {ε : ℝ} (hε : 0 < ε) :
    (bsEpsAt f x ε : ℝ) ≤ fbsEpsAt f x ε ∧
      fbsEpsAt f x ε = fcEpsAt f x ε ∧
      fcEpsAt f x ε ≤ (certEpsAt f x ε : ℝ) := by
  classical
  refine ⟨?_, fbsEpsAt_eq_fcEpsAt f x ε, ?_⟩
  · set k := bsEpsAt f x ε
    rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
    · rw [hk0]; push_cast; exact fbsEpsAt_nonneg f x ε
    · obtain ⟨B, hdisj, hsens⟩ := hasEpsSensitiveBlocks_bsEpsAt f x ε
      have hB_inj : Function.Injective B := by
        intro u v huv
        by_contra hne
        obtain ⟨i₀, hi₀⟩ := nonempty_of_mem_sensBlocks hε (hsens u)
        exact Finset.disjoint_left.mp (hdisj u v hne) hi₀ (huv ▸ hi₀)
      let T : Finset (Finset (Fin n)) := Finset.univ.image B
      have hT_card : T.card = k := by
        rw [Finset.card_image_of_injective _ hB_inj, Finset.card_fin]
      have hT_sub : T ⊆ sensBlocks f x ε := by
        intro C hC
        obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hC
        exact hsens u
      have hS_ne : (sensBlocks f x ε).Nonempty := ⟨B ⟨0, hk_pos⟩, hsens ⟨0, hk_pos⟩⟩
      let ν : Finset (Fin n) → ℝ := fun C => if C ∈ T then 1 / (k : ℝ) else 0
      have hν_supp : SupportedOn ν (sensBlocks f x ε) :=
        fun C hC => ite_eq_right (fun hCT => hC (hT_sub hCT))
      have hν_dist : IsDist ν := by
        refine IsDist.mk (fun C => by dsimp only [ν]; split_ifs <;> positivity) ?_
        have h1 : ∑ C : Finset (Fin n), ν C = ∑ C ∈ T, (1 / (k : ℝ)) := by
          rw [← Finset.sum_subset (Finset.subset_univ T) (fun C _ hC => ite_eq_right hC)]
          exact Finset.sum_congr rfl fun C hC => ite_eq_left hC
        rw [h1, Finset.sum_const, hT_card, nsmul_eq_mul,
          mul_one_div_cancel (Nat.cast_ne_zero.mpr hk_pos.ne')]
      have hν_sm : IsPSmooth ν (1 / (k : ℝ)) := by
        refine ⟨hν_dist, fun i => ?_⟩
        have hcoord : coordProb ν i = ((T.filter fun C => i ∈ C).card : ℝ) * (1 / (k : ℝ)) := by
          unfold coordProb
          have h1 : (∑ C : Finset (Fin n), if i ∈ C then ν C else 0) =
              ∑ C ∈ T, if i ∈ C then (1 / (k : ℝ)) else 0 := by
            have h1a : (∑ C : Finset (Fin n), if i ∈ C then ν C else 0) =
                ∑ C ∈ T, if i ∈ C then ν C else 0 := by
              symm
              refine Finset.sum_subset (Finset.subset_univ T) fun C _ hC => ?_
              simp [ν, hC]
            rw [h1a]
            refine Finset.sum_congr rfl fun C hC => ?_
            simp [ν, hC]
          rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        rw [hcoord]
        have hle1 : (T.filter fun C => i ∈ C).card ≤ 1 := by
          refine Finset.card_le_one.mpr fun C₁ hC₁ C₂ hC₂ => ?_
          obtain ⟨hC₁T, hi₁⟩ := Finset.mem_filter.mp hC₁
          obtain ⟨hC₂T, hi₂⟩ := Finset.mem_filter.mp hC₂
          obtain ⟨u₁, -, rfl⟩ := Finset.mem_image.mp hC₁T
          obtain ⟨u₂, -, rfl⟩ := Finset.mem_image.mp hC₂T
          by_contra hne
          have hu_ne : u₁ ≠ u₂ := fun h => hne (congrArg B h)
          exact Finset.disjoint_left.mp (hdisj u₁ u₂ hu_ne) hi₁ hi₂
        have hle1_real : ((T.filter fun C => i ∈ C).card : ℝ) ≤ 1 := by exact_mod_cast hle1
        calc ((T.filter fun C => i ∈ C).card : ℝ) * (1 / (k : ℝ))
            ≤ 1 * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_right hle1_real (by positivity)
          _ = 1 / (k : ℝ) := one_mul _
      have hp_le : pSmooth (sensBlocks f x ε) ≤ 1 / (k : ℝ) :=
        pSmooth_le_of_smooth_dist (by positivity) hν_supp hν_sm
      obtain ⟨hn, hinv⟩ := claim20_pSmooth_ge_inv_n hS_ne (empty_notMem_sensBlocks hε)
      have hp_pos : 0 < pSmooth (sensBlocks f x ε) :=
        lt_of_lt_of_le (one_div_pos.mpr (Nat.cast_pos.mpr hn)) hinv
      unfold fbsEpsAt
      rw [ite_eq_left hS_ne, le_div_iff₀ hp_pos]
      have hk_real : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
      exact (le_div_iff₀' hk_real).mp hp_le
  · by_cases hS : (sensBlocks f x ε).Nonempty
    · obtain ⟨I, hIcert, hIcard⟩ := exists_isEpsCert_card_eq_certEpsAt (f := f) (x := x) hε
      have ⟨B₀, hB₀⟩ := hS
      have hI_ne : I.Nonempty := (hIcert B₀ hB₀).mono Finset.inter_subset_left
      have hI_pos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hI_ne)
      let π : Fin n → ℝ := fun i => if i ∈ I then 1 / (I.card : ℝ) else 0
      have hπ : IsDist π := by
        refine IsDist.mk (fun i => by dsimp only [π]; split_ifs <;> positivity) ?_
        have h1 : ∑ i : Fin n, π i = ∑ _i ∈ I, (1 / (I.card : ℝ)) := by
          rw [← Finset.sum_subset (Finset.subset_univ I) (fun i _ hi => ite_eq_right hi)]
          exact Finset.sum_congr rfl fun i hi => ite_eq_left hi
        rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hI_pos.ne']
      have hcov : 1 / (I.card : ℝ) ≤ pCover (sensBlocks f x ε) := by
        refine le_pCover_of_cover_dist hS hπ fun B hB => ?_
        obtain ⟨j, hj⟩ := hIcert B hB
        obtain ⟨hjI, hjB⟩ := Finset.mem_inter.mp hj
        calc 1 / (I.card : ℝ) = if j ∈ B then π j else 0 := by simp [π, hjI, hjB]
          _ ≤ ∑ i : Fin n, if i ∈ B then π i else 0 :=
              Finset.single_le_sum (f := fun i : Fin n => if i ∈ B then π i else 0)
                (fun i _ => by split_ifs <;> [exact hπ.nonneg i; exact le_rfl])
                (Finset.mem_univ j)
      have hpc_pos : 0 < pCover (sensBlocks f x ε) := lt_of_lt_of_le (by positivity) hcov
      unfold fcEpsAt
      rw [ite_eq_left hS, ← hIcard, div_le_iff₀ hpc_pos]
      exact (div_le_iff₀' hI_pos).mp hcov
    · unfold fcEpsAt
      rw [ite_eq_right hS]
      exact Nat.cast_nonneg _

/-- **Lemma 10 (global form, Lovett–Zhang Section 2):**
`BS_ε(f) ≤ FBS_ε(f) = FC_ε(f) ≤ C_ε(f)` for every `f` and `ε > 0`. -/
theorem lemma10_chain (f : Assignment n → ℝ) {ε : ℝ} (hε : 0 < ε) :
    (bsEps f ε : ℝ) ≤ fbsEps f ε ∧
      fbsEps f ε = fcEps f ε ∧
      fcEps f ε ≤ (certEps f ε : ℝ) := by
  refine ⟨?_, fbsEps_eq_fcEps f ε, ?_⟩
  · obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Assignment n))
      ⟨fun _ => false, Finset.mem_univ _⟩ fun z => bsEpsAt f z ε
    rw [show bsEps f ε = bsEpsAt f x ε from hx]
    exact le_trans (lemma10_chain_at f x hε).1 (fbsEpsAt_le_fbsEps f x ε)
  · refine Finset.sup'_le _ _ fun x _ => ?_
    exact le_trans (lemma10_chain_at f x hε).2.2
      (Nat.cast_le.mpr (certEpsAt_le_certEps f x ε))

/-- **Example 9 (`avgFn`):** the normalized Hamming-weight function
`f(x) = (x_1 + ⋯ + x_n) / n` on `{0, 1}^n` (Lovett–Zhang Section 2). -/
noncomputable def avgFn (n : ℕ) (x : Assignment n) : ℝ :=
  (∑ i : Fin n, bitVal ℝ (x i)) / (n : ℝ)

/-- `avgFn n` is `[0, 1]`-bounded and has multilinear polynomial degree at most `1`. -/
theorem avgFn_unitBounded_and_degLe_one (n : ℕ) :
    IsUnitBounded (avgFn n) ∧ DegLe ℝ (avgFn n) 1 := by
  refine ⟨fun x => ?_, ?_⟩
  · unfold avgFn
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => by cases x i <;> simp) hn_pos.le, ?_⟩
      rw [div_le_one hn_pos]
      calc (∑ i : Fin n, bitVal ℝ (x i)) ≤ ∑ _i : Fin n, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ => by cases x i <;> norm_num
        _ = (n : ℝ) := by simp
  · have hsum : DegLe ℝ (fun x : Assignment n => ∑ i : Fin n, bitVal ℝ (x i)) 1 :=
      DegLe.sum Finset.univ fun i _ => degLe_bit i
    exact (hsum.const_mul (1 / (n : ℝ))).congr fun x => by
      unfold avgFn; ring

/-- **Example 9 Fractional Upper Bound:** for every `n` and every `ε > 0`,
`FC_ε(avgFn n) ≤ 1 / ε` (independent of `n`). -/
theorem example9_avgFn_fcEps_ub (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    fcEps (avgFn n) ε ≤ 1 / ε := by
  classical
  refine Finset.sup'_le _ _ fun x _ => ?_
  by_cases hS : (sensBlocks (avgFn n) x ε).Nonempty
  · have hn : 0 < n := pos_dim_of_sensBlocks_nonempty hε hS
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    let π : Fin n → ℝ := fun _ => 1 / (n : ℝ)
    have hπ : IsDist π := by
      refine IsDist.mk (fun _ => by positivity) ?_
      simp [π, mul_inv_cancel₀ hn_pos.ne']
    have hcov : ε ≤ pCover (sensBlocks (avgFn n) x ε) := by
      refine le_pCover_of_cover_dist hS hπ fun B hB => ?_
      have hsens : ε ≤ |avgFn n (flipBlock x B) - avgFn n x| := mem_sensBlocks.mp hB
      have hdiff : |avgFn n (flipBlock x B) - avgFn n x| ≤ (B.card : ℝ) / (n : ℝ) := by
        unfold avgFn
        rw [← sub_div, abs_div, abs_of_pos hn_pos]
        refine div_le_div_of_nonneg_right ?_ hn_pos.le
        rw [← Finset.sum_sub_distrib]
        calc |∑ i : Fin n, (bitVal ℝ (flipBlock x B i) - bitVal ℝ (x i))|
            ≤ ∑ i : Fin n, |bitVal ℝ (flipBlock x B i) - bitVal ℝ (x i)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = (B.card : ℝ) := by
              have hterm : ∀ i : Fin n,
                  |bitVal ℝ (flipBlock x B i) - bitVal ℝ (x i)| = if i ∈ B then 1 else 0 := by
                intro i
                by_cases hi : i ∈ B
                · rw [flipBlock_of_mem hi, ite_eq_left hi]
                  cases x i <;> norm_num
                · rw [flipBlock_of_not_mem hi, ite_eq_right hi, sub_self, abs_zero]
              simp_rw [hterm]
              simp
      have hsum_pi : (∑ i : Fin n, if i ∈ B then π i else 0) = (B.card : ℝ) / (n : ℝ) := by
        dsimp only [π]
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
          nsmul_eq_mul, mul_one_div]
      rw [hsum_pi]
      exact le_trans hsens hdiff
    have hpc_pos : 0 < pCover (sensBlocks (avgFn n) x ε) := lt_of_lt_of_le hε hcov
    unfold fcEpsAt
    rw [ite_eq_left hS]
    exact one_div_le_one_div_of_le hε hcov
  · unfold fcEpsAt
    rw [ite_eq_right hS]
    positivity

/-- **Example 9 Integral Lower Bound (`C_{1/2}(avgFn (2m)) ≥ m + 1` vs `FC_{1/2} ≤ 2`):**
on `2m` variables (`m ≥ 1`) at tolerance `ε = 1 / 2`, deterministic `ε`-certificate complexity
satisfies `C_{1/2}(avgFn (2m)) ≥ m + 1 = Ω(n)` while `FC_{1/2}(avgFn (2m)) ≤ 2 = O(1)`,
separating integral and fractional certificate complexity for `[0, 1]`-bounded linear polynomials. -/
theorem example9_avgFn_certEps_vs_fcEps_separation {m : ℕ} (hm : 1 ≤ m) :
    m + 1 ≤ certEps (avgFn (2 * m)) (1 / 2) ∧ fcEps (avgFn (2 * m)) (1 / 2) ≤ 2 := by
  refine ⟨?_, by simpa using example9_avgFn_fcEps_ub (2 * m) (by norm_num : (0 : ℝ) < 1 / 2)⟩
  let x₀ : Assignment (2 * m) := fun _ => false
  refine le_trans ?_ (certEpsAt_le_certEps (avgFn (2 * m)) x₀ (1 / 2))
  obtain ⟨I, hIcert, hIcard⟩ :=
    exists_isEpsCert_card_eq_certEpsAt (f := avgFn (2 * m)) (x := x₀) (by norm_num : (0 : ℝ) < 1 / 2)
  rw [← hIcard]
  by_contra hlt
  have hle_m : I.card ≤ m := by omega
  let B : Finset (Fin (2 * m)) := Finset.univ \ I
  have hB_card : m ≤ B.card := by
    dsimp only [B]
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)
    rw [Finset.card_fin] at h1
    omega
  have hB_sens : B ∈ sensBlocks (avgFn (2 * m)) x₀ (1 / 2) := by
    rw [mem_sensBlocks]
    have hx₀ : avgFn (2 * m) x₀ = 0 := by simp [avgFn, x₀]
    have hflip : avgFn (2 * m) (flipBlock x₀ B) = (B.card : ℝ) / ((2 * m : ℕ) : ℝ) := by
      unfold avgFn
      congr 1
      have hterm : ∀ i : Fin (2 * m), bitVal ℝ (flipBlock x₀ B i) = if i ∈ B then 1 else 0 := by
        intro i
        by_cases hi : i ∈ B <;> simp [flipBlock, x₀, hi]
      simp_rw [hterm]
      simp
    rw [hx₀, hflip, sub_zero, abs_of_nonneg (by positivity)]
    have hm_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by positivity
    rw [le_div_iff₀ hm_pos]
    have hB_real : (m : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hB_card
    have h2m : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
    linarith
  obtain ⟨i, hi⟩ := hIcert B hB_sens
  obtain ⟨hiI, hiB⟩ := Finset.mem_inter.mp hi
  exact (Finset.mem_sdiff.mp hiB).2 hiI

/-- **Cold-P2 `[LZ23-P2-E4]` Concrete Witness (`OR_2` reciprocal & constant-`0` empty guard):**
1. On `OR_2 : {0, 1}^2 → [0, 1]` at `x = (0, 0)` and `ε = 1`, `pCover(S_1(OR_2, 0)) = 1 / 2`
   whereas `FC_1(OR_2, 0) = 2 = 1 / pCover ≠ pCover` (refuting the un-reciprocated `pCover`
   expression printed on Lovett–Zhang Section 3.1 L323);
2. On the constant `0` function at `ε = 1 / 2`, `S_{1/2}(0, x) = ∅` and
   `FBS_{1/2}(0, x) = FC_{1/2}(0, x) = 0`. -/
theorem lz23_p2_e4_reciprocal_and_empty_guard_witness :
    (let fOr2 : Assignment 2 → ℝ := fun x => bitVal ℝ (x 0 || x 1)
     let x0 : Assignment 2 := fun _ => false
     pCover (sensBlocks fOr2 x0 1) = 1 / 2 ∧
       fcEpsAt fOr2 x0 1 = 2 ∧
       fcEpsAt fOr2 x0 1 ≠ pCover (sensBlocks fOr2 x0 1)) ∧
    (∀ x : Assignment 2,
      sensBlocks (fun _ : Assignment 2 => (0 : ℝ)) x (1 / 2) = ∅ ∧
        fbsEpsAt (fun _ : Assignment 2 => (0 : ℝ)) x (1 / 2) = 0 ∧
        fcEpsAt (fun _ : Assignment 2 => (0 : ℝ)) x (1 / 2) = 0) := by
  classical
  refine ⟨?_, fun x => ?_⟩
  · dsimp only
    let fOr2 : Assignment 2 → ℝ := fun x => bitVal ℝ (x 0 || x 1)
    let x0 : Assignment 2 := fun _ => false
    have hB0 : ({0} : Finset (Fin 2)) ∈ sensBlocks fOr2 x0 1 := by
      rw [mem_sensBlocks]
      have h1 : flipBlock x0 ({0} : Finset (Fin 2)) 0 = true := by decide
      have h0 : x0 0 = false ∧ x0 1 = false := ⟨rfl, rfl⟩
      simp [fOr2, h1, h0.1, h0.2]
    have hB1 : ({1} : Finset (Fin 2)) ∈ sensBlocks fOr2 x0 1 := by
      rw [mem_sensBlocks]
      have h1 : flipBlock x0 ({1} : Finset (Fin 2)) 1 = true := by decide
      have h0 : x0 0 = false ∧ x0 1 = false := ⟨rfl, rfl⟩
      simp [fOr2, h1, h0.1, h0.2]
    have hS_ne : (sensBlocks fOr2 x0 1).Nonempty := ⟨{0}, hB0⟩
    have hge : (1 / 2 : ℝ) ≤ pCover (sensBlocks fOr2 x0 1) := by
      rw [← claim19_pSmooth_eq_pCover]
      exact (claim20_pSmooth_ge_inv_n hS_ne
        (empty_notMem_sensBlocks (by norm_num : (0 : ℝ) < 1))).2
    have hle : pCover (sensBlocks fOr2 x0 1) ≤ 1 / 2 := by
      rw [← claim19_pSmooth_eq_pCover]
      let ν : Finset (Fin 2) → ℝ := fun B =>
        if B = ({0} : Finset (Fin 2)) ∨ B = ({1} : Finset (Fin 2)) then 1 / 2 else 0
      have hneq : ({0} : Finset (Fin 2)) ≠ ({1} : Finset (Fin 2)) := by decide
      have hsupp : SupportedOn ν (sensBlocks fOr2 x0 1) := by
        intro B hB
        dsimp only [ν]
        rw [ite_eq_right]
        rintro (rfl | rfl) <;> [exact hB hB0; exact hB hB1]
      have hdist : IsDist ν := by
        refine IsDist.mk (fun B => by dsimp only [ν]; split_ifs <;> norm_num) ?_
        have hpair : ∑ B : Finset (Fin 2), ν B =
            ∑ B ∈ ({({0} : Finset (Fin 2)), ({1} : Finset (Fin 2))} : Finset (Finset (Fin 2))),
              ν B := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun B _ hB => ?_
          dsimp only [ν]
          rw [ite_eq_right]
          rintro (rfl | rfl) <;> simp at hB
        rw [hpair, Finset.sum_pair hneq]
        dsimp only [ν]
        rw [ite_eq_left (Or.inl rfl), ite_eq_left (Or.inr rfl)]
        norm_num
      have hsm : IsPSmooth ν (1 / 2) := by
        refine ⟨hdist, fun i => ?_⟩
        fin_cases i
        · change coordProb ν 0 ≤ 1 / 2
          have h0 : coordProb ν 0 = ν ({0} : Finset (Fin 2)) := by
            unfold coordProb
            rw [Finset.sum_eq_single ({0} : Finset (Fin 2))]
            · simp
            · intro B _ hB0'
              split_ifs with hi
              · dsimp only [ν]
                rw [ite_eq_right]
                rintro (rfl | rfl)
                · exact hB0' rfl
                · exact absurd hi (by decide)
              · rfl
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [h0]; dsimp only [ν]; rw [ite_eq_left (Or.inl rfl)]
        · change coordProb ν 1 ≤ 1 / 2
          have h1 : coordProb ν 1 = ν ({1} : Finset (Fin 2)) := by
            unfold coordProb
            rw [Finset.sum_eq_single ({1} : Finset (Fin 2))]
            · simp
            · intro B _ hB1'
              split_ifs with hi
              · dsimp only [ν]
                rw [ite_eq_right]
                rintro (rfl | rfl)
                · exact absurd hi (by decide)
                · exact hB1' rfl
              · rfl
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [h1]; dsimp only [ν]; rw [ite_eq_left (Or.inr rfl)]
      exact pSmooth_le_of_smooth_dist (by norm_num) hsupp hsm
    have hpc : pCover (sensBlocks fOr2 x0 1) = 1 / 2 := le_antisymm hle hge
    have hfc : fcEpsAt fOr2 x0 1 = 2 := by
      unfold fcEpsAt
      rw [ite_eq_left hS_ne, hpc]
      norm_num
    exact ⟨hpc, hfc, by rw [hfc, hpc]; norm_num⟩
  · have hemp : sensBlocks (fun _ : Assignment 2 => (0 : ℝ)) x (1 / 2) = ∅ :=
      sensBlocks_eq_empty_of_degLe_zero (degLe_const 0) x (by norm_num)
    exact ⟨hemp, fbsEpsAt_of_sensBlocks_empty hemp, fcEpsAt_of_sensBlocks_empty hemp⟩

end FractionalMeasures

end PNP.LZ23SmoothCoverAndBlockMarkovCore
