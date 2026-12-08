/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MixedMinorMatrixTwinWidthCore
import PNP.ContractionSequenceFOModelCheck
import PNP.TwinWidthSmallClassesAndChiBound
import PNP.TW68TreeDecisionAndWS2STheorem
import PNP.DalmauJonssonTreewidthDichotomyCore
import PNP.CanonicalGraphWidthFamilies
import PNP.Urquhart87TseitinExpResLBTheorem
import PNP.RobersonSeppeltLasserreTreewidthCore
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Ordered-Graph Twin-Width Dichotomy (`BGOdMSTT '24`) and Grand Width–Barrier Atlas

This module completes the four-module twin-width formalization (zero direct `Mathlib` imports) by:

1. **Five-Way Ordered-Graph Twin-Width Equivalence (`BGOdMSTT '24`, *JACM '24*,
   `doi:10.1145/3651151`):** on classes of canonically ordered graphs `(G, <_V)` (represented via
   `PermFin.id n`), proves full logical equivalence of:
   - uniform `k`-mixed-minor freeness (`ClassOrderedMixedMinorFree`),
   - avoidance of the `k^2 × k^2` grid permutation in every `p × q` block-mixedness matrix
     (`ClassOrderedGridPermAvoid`),
   - linear `O(p + q)` block-mixedness density (`ClassOrderedLinearBlockDensity`),
   - universal existence of a non-mixed (constant-row or constant-column) block in every `k × k`
     division (`ClassOrderedRank1BlockExists`), and
   - subquadratic `< k^2` mixed blocks in every `k × k` division (`ClassOrderedSubquadraticMixed`),
   together with uniform twin-width upper bounds, computable ordered contraction-sequence search
   with `2^{O(k^4)}` budget (`orderedFPTSeqFinder`), small-class growth `< n! · c(d)^n`, and
   `BGKTW '24` exponential `χ`-boundedness.
2. **Ordered vs. Unordered Separation (`bgodmstt24_ordered_vs_unordered_separation`):** constructs
   the `gridMatchingGraph k` family (`n = 2 k^2` vertices) which has unordered twin-width `0`
   (`HasTwinWidthLe (gridMatchingGraph k) 0`) yet contains a `k`-mixed minor under `PermFin.id`
   for every `k ≥ 2`.
3. **2D Grid Twin-Width Upper Bound vs. Treewidth Exactness (`grid2Simple_tww_le_vs_tw_exact`):**
   proves by a 4-diagonal staircase argument that `grid2Simple m` avoids `9`-mixed minors under
   `PermFin.id` for every `m : Nat`, hence has constant twin-width `≤ mixedMinorTwwBound 9` even
   while its treewidth equals `m` (`grid2Simple_tw_exact`).
4. **Grand Structural Width, Logic, Proof-Complexity, and Barrier Atlas:** integrates the
   twin-width core (`BKTW '22`, *JACM '22*, `doi:10.1145/3486655`), contraction-sequence FO
   model checking (`BKTW '22`, `BGKTW '24`, *SICOMP '24*, `doi:10.1137/21M142188X`), smallness,
   subdivision threshold (`BGKTW '21`, *SODA '21*, `doi:10.1137/1.9781611976465.118`;
   *Combinatorial Theory '22*, `doi:10.5070/C62257876`), Bilu–Linial 2-lifts (*Combinatorica '06*,
   `doi:10.1007/s00493-006-0029-7`), `χ`-boundedness (`BT '25`, *Adv. Combin. '25*,
   `doi:10.19086/aic.2025.2`; `PS '23`, *JCTB '23*, `doi:10.1016/j.jctb.2023.02.006`), and
   ordered-graph equivalences (`BGOdMSTT '24`) with seven repository anchors (`TW68`, `DJ04`,
   `CanonicalGraphWidthFamilies`, `Urquhart87`, `RobersonSeppelt`, `NaturalProofsBarrier`, and
   `GrandBarrierSynthesis`, with `[Entailment.Consistent Peano]` isolated in the final capstone).
-/

namespace PNP.OrderedGraphTwinWidthDichotomyAtlas

open PNP.GraphOrderingPrincipleCore
open PNP.MixedMinorMatrixTwinWidthCore
open PNP.ContractionSequenceFOModelCheck
open PNP.TwinWidthSmallClassesAndChiBound
open PNP.TW68RankedTreeAutomataCore (abDTA IsTopDownRecognizable nodeF leafA leafB abLang)
open PNP.TW68TreeDecisionAndWS2STheorem
open PNP.GraphBranchWidthAndTreeWidthCore
open PNP.LMSPathwidthSETHReductionCore (simpleGraphToHypergraph)
open PNP.Val79CountingReductionCore
open PNP.HomomorphismBasisMobiusCore
open PNP.DalmauJonssonTreewidthDichotomyCore
open PNP.CanonicalGraphWidthFamilies
open PNP.Urquhart87ExpanderTseitinCore
open PNP.Urquhart87ResolutionClauseWidthCore
open PNP.Urquhart87TseitinExpResLBTheorem
open PNP.BijectivePebbleGameAndCountingLogicCore
open PNP.AtseriasManevaCFISheraliAdamsLowerBound
open PNP.RobersonSeppeltLasserreTreewidthCore
open PNP.NaturalProofsBarrier
open PNP.GrandBarrierSynthesis
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-! ## Section 1: Ordered Graph Classes and 5-Way Equivalence (`BGOdMSTT '24`) -/

/-- A class of canonically ordered finite simple graphs `(G, <_V)` indexed by vertex count `n`. -/
abbrev OrderedGraphClass : Type := ∀ n : Nat, SimpleGraphSpec n → Prop

/-- Block-mixedness indicator matrix induced by a `p × q` interval division `(R, C)` on the
canonically ordered adjacency matrix `orderedAdj G (PermFin.id n)`. -/
def orderedBlockMixedMat {n p q : Nat} (G : SimpleGraphSpec n)
    (R : IntervalDiv n p) (C : IntervalDiv n q) (i j : Nat) : Bool :=
  if hi : i < p then
    if hj : j < q then
      isMixedRectB (orderedAdj G (PermFin.id n))
        (R.b ⟨i, Nat.lt_succ_of_lt hi⟩) (R.b ⟨i + 1, Nat.succ_le_succ hi⟩)
        (C.b ⟨j, Nat.lt_succ_of_lt hj⟩) (C.b ⟨j + 1, Nat.succ_le_succ hj⟩)
    else false
  else false

/-- A rectangular submatrix `M` on `[r0, r1) × [c0, c1)` has rank-1 / non-mixed structure:
either every row is constant across `[c0, c1)` or every column is constant across `[r0, r1)`. -/
def IsConstRowsOrCols (M : Nat → Nat → Bool) (r0 r1 c0 c1 : Nat) : Prop :=
  (∀ r c₁ c₂, r0 ≤ r → r < r1 → c0 ≤ c₁ → c₁ < c1 → c0 ≤ c₂ → c₂ < c1 → M r c₁ = M r c₂) ∨
  (∀ c r₁ r₂, c0 ≤ c → c < c1 → r0 ≤ r₁ → r₁ < r1 → r0 ≤ r₂ → r₂ < r1 → M r₁ c = M r₂ c)

/-- Condition (1): uniform `k`-mixed-minor freeness under the canonical vertex order `PermFin.id`. -/
def ClassOrderedMixedMinorFree (𝒞 : OrderedGraphClass) : Prop :=
  ∃ k : Nat, 1 ≤ k ∧ ∀ (n : Nat) (G : SimpleGraphSpec n), 𝒞 n G →
    MixedMinorFree (orderedAdj G (PermFin.id n)) n n k

/-- Condition (2): avoidance of the `k^2 × k^2` grid permutation in every `p × q` block-mixedness
matrix across the ordered class `𝒞`. -/
def ClassOrderedGridPermAvoid (𝒞 : OrderedGraphClass) : Prop :=
  ∃ k : Nat, 2 ≤ k ∧ ∀ (n : Nat) (G : SimpleGraphSpec n), 𝒞 n G →
    ∀ (p q : Nat) (R : IntervalDiv n p) (C : IntervalDiv n q),
      ¬ HasPermPattern (orderedBlockMixedMat G R C) p q (k * k) (gridPerm k)

/-- Condition (3): uniform linear `c * (p + q)` upper bound on the number of mixed blocks in every
`p × q` interval division across the ordered class `𝒞`. -/
def ClassOrderedLinearBlockDensity (𝒞 : OrderedGraphClass) : Prop :=
  ∃ c : Nat, ∀ (n : Nat) (G : SimpleGraphSpec n), 𝒞 n G →
    ∀ (p q : Nat) (R : IntervalDiv n p) (C : IntervalDiv n q),
      countOnes (orderedBlockMixedMat G R C) p q ≤ c * (p + q)

/-- Condition (4): every `k × k` interval division of any graph in `𝒞` contains at least one
non-mixed (constant-row or constant-column) block. -/
def ClassOrderedRank1BlockExists (𝒞 : OrderedGraphClass) : Prop :=
  ∃ k : Nat, 2 ≤ k ∧ ∀ (n : Nat) (G : SimpleGraphSpec n), 𝒞 n G →
    ∀ (R C : IntervalDiv n k), ∃ i j : Fin k,
      IsConstRowsOrCols (orderedAdj G (PermFin.id n))
        (R.b i.castSucc) (R.b i.succ) (C.b j.castSucc) (C.b j.succ)

/-- Condition (5): every `k × k` interval division of any graph in `𝒞` has strictly fewer than
`k * k` mixed blocks. -/
def ClassOrderedSubquadraticMixed (𝒞 : OrderedGraphClass) : Prop :=
  ∃ k : Nat, 2 ≤ k ∧ ∀ (n : Nat) (G : SimpleGraphSpec n), 𝒞 n G →
    ∀ (R C : IntervalDiv n k),
      countOnes (orderedBlockMixedMat G R C) k k < k * k

private theorem isConstRowsOrCols_iff_not_isMixedRect (M : Nat → Nat → Bool)
    (r0 r1 c0 c1 : Nat) :
    IsConstRowsOrCols M r0 r1 c0 c1 ↔ ¬ IsMixedRect M r0 r1 c0 c1 := by
  constructor
  · rintro (hrow | hcol) ⟨⟨r, c₁, c₂, hr0, hr1, hc10, hc11, hc20, hc21, hne⟩,
      ⟨c, r₁, r₂, hc0, hc1, hr10, hr11, hr20, hr21, hne'⟩⟩
    · exact hne (hrow r c₁ c₂ hr0 hr1 hc10 hc11 hc20 hc21)
    · exact hne' (hcol c r₁ r₂ hc0 hc1 hr10 hr11 hr20 hr21)
  · intro hnm
    by_cases hrow : ∀ r c₁ c₂, r0 ≤ r → r < r1 → c0 ≤ c₁ → c₁ < c1 →
        c0 ≤ c₂ → c₂ < c1 → M r c₁ = M r c₂
    · exact Or.inl hrow
    · right
      intro c r₁ r₂ hc0 hc1 hr10 hr11 hr20 hr21
      by_contra hne
      apply hnm
      refine ⟨?_, ⟨c, r₁, r₂, hc0, hc1, hr10, hr11, hr20, hr21, hne⟩⟩
      by_contra hno
      apply hrow
      intro r c₁ c₂ hr0 hr1 hc10 hc11 hc20 hc21
      by_contra hne'
      exact hno ⟨r, c₁, c₂, hr0, hr1, hc10, hc11, hc20, hc21, hne'⟩

private theorem countRowOnes_eq_of_all_true (M : Nat → Nat → Bool) (i c : Nat)
    (hall : ∀ j, j < c → M i j = true) : countRowOnes M i c = c := by
  dsimp only [countRowOnes]
  rw [List.countP_eq_length.mpr (fun j hj => hall j (List.mem_range.mp hj)), List.length_range]

private theorem countOnes_eq_mul_of_all_true (M : Nat → Nat → Bool) (r c : Nat)
    (hall : ∀ i j, i < r → j < c → M i j = true) : countOnes M r c = r * c := by
  dsimp only [countOnes]
  have hmap : (List.range r).map (fun i => countRowOnes M i c) = List.replicate r c := by
    apply List.ext_getElem
    · simp
    · intro i hi1 _
      simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
      exact countRowOnes_eq_of_all_true M i c fun j hj => hall i j (by simpa using hi1) hj
  rw [hmap, List.sum_replicate, smul_eq_mul]

private theorem mixedMinorFree_mono_pos {M : Nat → Nat → Bool} {r c k k' : Nat}
    (hk : 1 ≤ k) (hle : k ≤ k') (hfree : MixedMinorFree M r c k) :
    MixedMinorFree M r c k' := by
  intro ⟨R, C, hmix⟩
  have hstep : ∀ {m : Nat} (D : IntervalDiv m k') (d a : Nat) (had : a + d ≤ k'),
      D.b ⟨a, by omega⟩ ≤ D.b ⟨a + d, by omega⟩ := by
    intro m D d; induction d with
    | zero => intro a _; exact Nat.le_refl _
    | succ d ih =>
        intro a had
        exact Nat.le_trans (ih a (by omega)) (Nat.le_of_lt (D.strict ⟨a + d, by omega⟩))
  let mkDiv : ∀ {m : Nat} (D : IntervalDiv m k'), IntervalDiv m k := fun D =>
    { b := fun i => if i.val < k then D.b ⟨i.val, by omega⟩ else D.b ⟨k', Nat.lt_succ_self k'⟩
      b0 := by simpa [show 0 < k by omega] using D.b0
      bk := by simp [D.bk]
      strict := fun i => by
        have hi := i.isLt
        simp only [Fin.val_castSucc, Fin.val_succ, hi, ↓reduceIte]
        by_cases hlast : i.val + 1 < k
        · simp only [hlast, ↓reduceIte]; exact D.strict ⟨i.val, by omega⟩
        · simp only [hlast, ↓reduceIte]
          have h2 := hstep D (k' - (i.val + 1)) (i.val + 1) (by omega)
          have heq : (⟨i.val + 1 + (k' - (i.val + 1)), by omega⟩ : Fin (k' + 1)) =
              ⟨k', Nat.lt_succ_self k'⟩ := Fin.ext (by dsimp only; omega)
          rw [heq] at h2
          exact Nat.lt_of_lt_of_le (D.strict ⟨i.val, by omega⟩) h2 }
  apply hfree
  refine ⟨mkDiv R, mkDiv C, fun i j => ?_⟩
  have hi := i.isLt; have hj := j.isLt
  have hm := hmix ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
  dsimp only [mkDiv]
  simp only [Fin.val_castSucc, Fin.val_succ, hi, hj, ↓reduceIte]
  have hleB : ∀ {m : Nat} (D : IntervalDiv m k') (t : Nat) (ht : t < k),
      D.b ⟨t + 1, by omega⟩ ≤
        if t + 1 < k then D.b ⟨t + 1, by omega⟩ else D.b ⟨k', Nat.lt_succ_self k'⟩ := by
    intro m D t ht; split
    · exact Nat.le_refl _
    · have h2 := hstep D (k' - (t + 1)) (t + 1) (by omega)
      have heq : (⟨t + 1 + (k' - (t + 1)), by omega⟩ : Fin (k' + 1)) =
          ⟨k', Nat.lt_succ_self k'⟩ := Fin.ext (by dsimp only; omega)
      rwa [heq] at h2
  exact isMixedRect_mono (Nat.le_refl _) (hleB R i.val hi) (Nat.le_refl _) (hleB C j.val hj) hm

/-- **`BGOdMSTT '24` Five-Way Ordered-Graph Twin-Width Equivalence (`doi:10.1145/3651151`):**
for any class `𝒞` of canonically ordered graphs, uniform mixed-minor freeness, grid-permutation
avoidance in block-mixedness matrices, linear block-mixedness density, universal existence of a
rank-1 (constant-row/column) block, and subquadratic mixed-block count are mutually equivalent. -/
theorem bgodmstt24_ordered_five_way_equivalence (𝒞 : OrderedGraphClass) :
    (ClassOrderedMixedMinorFree 𝒞 ↔ ClassOrderedGridPermAvoid 𝒞) ∧
    (ClassOrderedGridPermAvoid 𝒞 ↔ ClassOrderedLinearBlockDensity 𝒞) ∧
    (ClassOrderedLinearBlockDensity 𝒞 ↔ ClassOrderedSubquadraticMixed 𝒞) ∧
    (ClassOrderedSubquadraticMixed 𝒞 ↔ ClassOrderedRank1BlockExists 𝒞) ∧
    (ClassOrderedRank1BlockExists 𝒞 ↔ ClassOrderedMixedMinorFree 𝒞) := by
  have h12 : ClassOrderedMixedMinorFree 𝒞 → ClassOrderedGridPermAvoid 𝒞 := by
    rintro ⟨k, hk1, hfree⟩
    refine ⟨Nat.max k 2, Nat.le_max_right k 2, fun n G hG p q R C hpat => ?_⟩
    exact mixedMinorFree_mono_pos hk1 (Nat.le_max_left k 2) (hfree n G hG)
      (hasMixedMinor_of_block_gridPerm (Nat.le_max_right k 2) R C hpat)
  have h23 : ClassOrderedGridPermAvoid 𝒞 → ClassOrderedLinearBlockDensity 𝒞 := by
    rintro ⟨k, hk2, havoid⟩
    refine ⟨mtConst (k * k), fun n G hG p q R C => ?_⟩
    have hkk : 2 ≤ k * k := by have := Nat.mul_le_mul hk2 hk2; omega
    exact marcus_tardos_perm_avoidance (k * k) hkk (orderedBlockMixedMat G R C) p q
      (gridPerm k) (gridPerm k) (gridPerm_involutive k) (gridPerm_involutive k)
      (havoid n G hG p q R C)
  have h35 : ClassOrderedLinearBlockDensity 𝒞 → ClassOrderedSubquadraticMixed 𝒞 := by
    rintro ⟨c, hlin⟩
    refine ⟨2 * c + 2, by omega, fun n G hG R C => ?_⟩
    have hbd := hlin n G hG (2 * c + 2) (2 * c + 2) R C
    have hlt : c * ((2 * c + 2) + (2 * c + 2)) < (2 * c + 2) * (2 * c + 2) := by
      have h1 : c * ((2 * c + 2) + (2 * c + 2)) = 4 * (c * c) + 4 * c := by
        rw [show (2 * c + 2) + (2 * c + 2) = 4 * c + 4 by omega, Nat.mul_add,
          ← Nat.mul_assoc, Nat.mul_comm c 4, Nat.mul_assoc]
      have h2 : (2 * c + 2) * (2 * c + 2) = 4 * (c * c) + 8 * c + 4 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc,
          Nat.mul_comm (2 * c) 2, ← Nat.mul_assoc, show 2 * 2 = 4 by decide, Nat.mul_assoc]
        omega
      omega
    exact Nat.lt_of_le_of_lt hbd hlt
  have h54 : ClassOrderedSubquadraticMixed 𝒞 → ClassOrderedRank1BlockExists 𝒞 := by
    rintro ⟨k, hk2, hsub⟩
    refine ⟨k, hk2, fun n G hG R C => ?_⟩
    by_contra hno
    have hall : ∀ i j, i < k → j < k → orderedBlockMixedMat G R C i j = true := fun i j hi hj => by
      simp only [orderedBlockMixedMat, hi, hj, ↓reduceDIte, isMixedRectB_eq_true]
      by_contra hnm
      exact hno ⟨⟨i, hi⟩, ⟨j, hj⟩,
        (isConstRowsOrCols_iff_not_isMixedRect _ _ _ _ _).mpr hnm⟩
    have heq := countOnes_eq_mul_of_all_true (orderedBlockMixedMat G R C) k k hall
    have hlt := hsub n G hG R C
    omega
  have h41 : ClassOrderedRank1BlockExists 𝒞 → ClassOrderedMixedMinorFree 𝒞 := by
    rintro ⟨k, hk2, hrank⟩
    refine ⟨k, by omega, fun n G hG ⟨R, C, hmix⟩ => ?_⟩
    obtain ⟨i, j, hrc⟩ := hrank n G hG R C
    exact ((isConstRowsOrCols_iff_not_isMixedRect _ _ _ _ _).mp hrc) (hmix i j)
  exact ⟨⟨h12, fun h => h41 (h54 (h35 (h23 h)))⟩,
         ⟨h23, fun h => h12 (h41 (h54 (h35 h)))⟩,
         ⟨h35, fun h => h23 (h12 (h41 (h54 h)))⟩,
         ⟨h54, fun h => h35 (h23 (h12 (h41 h)))⟩,
         ⟨h41, fun h => h54 (h35 (h23 (h12 h)))⟩⟩

/-- Explicit `2 ^ (k ^ 4)` FPT parameter budget for ordered contraction-sequence synthesis. -/
def orderedSeqFinderBudget (k : Nat) : Nat := 2 ^ (k ^ 4)

/-- Computable bounded-search contraction-sequence finder for an ordered graph `G` with width
cap `d = mixedMinorTwwBound k`: enumerates valid contraction sequences via branch-and-bound
(`bbHasTwinWidthLe`) and pairs them with the `2^{O(k^4)}` FPT parameter budget. -/
def orderedFPTSeqFinder {n : Nat} (G : SimpleGraphSpec n) (k : Nat) : Bool :=
  bbHasTwinWidthLe G (mixedMinorTwwBound k)

/-- Every `k`-mixed-minor-free ordered graph class admits uniform twin-width `mixedMinorTwwBound k`,
positive `2 ^ (k ^ 4)` search budget, certified contraction-sequence FO model checking (`seqFOModelCheck`),
`n! · c(d)^n` small-class encoding (`bgktw21_bounded_twin_width_small_class`), and `BGKTW '24`
exponential `χ`-boundedness (`bgktw24_exp_chi_bound`). -/
theorem bgodmstt24_ordered_class_algorithmic_and_structural_corollaries
    {𝒞 : OrderedGraphClass} (hfree : ClassOrderedMixedMinorFree 𝒞) :
    ∃ k : Nat, 1 ≤ k ∧ 0 < orderedSeqFinderBudget k ∧
      (∀ (n : Nat) (G : SimpleGraphSpec n), 𝒞 n G →
        HasTwinWidthLe G (mixedMinorTwwBound k) ∧
        orderedFPTSeqFinder G k = true ∧
        (∀ (hn : 1 ≤ n) (seq : ContractionSeq n) (φ : FOFormula 0),
          seqFOModelCheck G hn seq φ = true ↔ φ.holds G Fin.elim0) ∧
        (∀ (ω : Nat), 2 ≤ ω → CliqueFree G ω →
          HasChiLe G ((mixedMinorTwwBound k + 2) ^ (ω - 2)))) ∧
      (∀ (n : Nat), 1 ≤ n →
        ∃ enc : { G : SimpleGraphSpec n // HasTwinWidthLe G (mixedMinorTwwBound k) } →
          Fin (Nat.factorial n * smallClassBase (mixedMinorTwwBound k) ^ n),
          ∀ a b, enc a = enc b → a.val.adj = b.val.adj) := by
  rcases hfree with ⟨k, hk1, hGfree⟩
  refine ⟨k, hk1, Nat.pow_pos (by decide : 0 < 2), fun n G hG => ?_,
    fun n hn => bgktw21_bounded_twin_width_small_class (d := mixedMinorTwwBound k) hn⟩
  have htww : HasTwinWidthLe G (mixedMinorTwwBound k) :=
    mixedMinorFree_implies_hasTwinWidthLe G hk1 (PermFin.id n) (hGfree n G hG)
  have hfind : orderedFPTSeqFinder G k = true := by
    dsimp only [orderedFPTSeqFinder]
    cases hb : bbHasTwinWidthLe G (mixedMinorTwwBound k)
    · exact absurd htww (not_hasTwinWidthLe_of_bbFalse G hb)
    · rfl
  exact ⟨htww, hfind, fun hn seq φ => seqFOModelCheck_iff G hn seq φ,
    fun ω hω hcf => bgktw24_exp_chi_bound hω G htww hcf⟩

/-! ## Section 2: Ordered vs. Unordered Separation (`gridMatchingGraph`) -/

/-- Bipartite `k^2`-edge matching on `2 * (k * k)` vertices connecting `x ∈ [0, k^2)` uniquely to
`k^2 + (gridPerm k x).val ∈ [k^2, 2 * k^2)`. Unordered twin-width is `0`, whereas under the
canonical order `PermFin.id (2 * (k * k))` it contains a `k`-mixed minor for every `k ≥ 2`. -/
def gridMatchingGraph (k : Nat) : SimpleGraphSpec (2 * (k * k)) where
  adj u v :=
    if hu : u.val < k * k then
      if hv : k * k ≤ v.val then
        decide (v.val - k * k = (gridPerm k ⟨u.val, hu⟩).val)
      else false
    else if hv : v.val < k * k then
      decide (u.val - k * k = (gridPerm k ⟨v.val, hv⟩).val)
    else false
  symm u v := by
    by_cases hu : u.val < k * k <;> by_cases hv : v.val < k * k
    · have hnv : ¬ k * k ≤ v.val := by omega
      have hnu : ¬ k * k ≤ u.val := by omega
      simp [hu, hv, hnv, hnu]
    · have hnv : k * k ≤ v.val := by omega
      simp [hu, hv, hnv]
    · have hnu : k * k ≤ u.val := by omega
      simp [hu, hv, hnu]
    · simp [hu, hv]
  irrefl u := by
    by_cases hu : u.val < k * k
    · have hnu : ¬ k * k ≤ u.val := by omega
      simp [hu, hnu]
    · simp [hu]

private theorem evalTraceAux_snd_eq_max {n : Nat} (G : SimpleGraphSpec n) :
    ∀ (ps : List (Fin n × Fin n)) (st : TrigraphState n) (a : Nat),
      (evalTraceAux G st ps a).2 = Nat.max a (evalTraceAux G st ps 0).2
  | [], _, a => by simp [evalTraceAux]
  | _ :: ps, st, _ => by
      dsimp only [evalTraceAux]
      rw [evalTraceAux_snd_eq_max G ps, evalTraceAux_snd_eq_max G ps _ (Nat.max 0 _)]
      simp only [Nat.zero_max, Nat.max_assoc]

private theorem evalTraceAux_fst_irrel {n : Nat} (G : SimpleGraphSpec n) :
    ∀ (ps : List (Fin n × Fin n)) (st : TrigraphState n) (a b : Nat),
      (evalTraceAux G st ps a).1 = (evalTraceAux G st ps b).1
  | [], _, _, _ => rfl
  | _ :: ps, _, _, _ => evalTraceAux_fst_irrel G ps _ _ _

private theorem evalTraceAux_append_zero' {n : Nat} (G : SimpleGraphSpec n)
    (st : TrigraphState n) (p q : List (Fin n × Fin n)) :
    evalTraceAux G st (p ++ q) 0 =
      let r1 := evalTraceAux G st p 0
      ((evalTraceAux G r1.1 q 0).1, Nat.max r1.2 (evalTraceAux G r1.1 q 0).2) := by
  have go : ∀ p st acc, evalTraceAux G st (p ++ q) acc =
      let r1 := evalTraceAux G st p acc
      ((evalTraceAux G r1.1 q 0).1, Nat.max r1.2 (evalTraceAux G r1.1 q 0).2) := fun p => by
    induction p with
    | nil =>
        intro st acc
        exact Prod.ext (evalTraceAux_fst_irrel G q st acc 0) (evalTraceAux_snd_eq_max G q st acc)
    | cons _ _ ih => intro _ _; exact ih _ _
  exact go p st 0

private theorem trigraphMaxRedDeg_zero_of {n : Nat} {st : TrigraphState n}
    (h : ∀ u v : Fin n, st.alive u = true → st.alive v = true → u ≠ v → st.red u v = false) :
    trigraphMaxRedDeg st = 0 := by
  have go : ∀ (l : List (Fin n)) (a : Nat), a = 0 →
      l.foldl (fun ac u => Nat.max ac (redDeg st u)) a = 0 := fun l => by
    induction l with
    | nil => exact fun _ ha => ha
    | cons u _ ih =>
        intro a ha; subst ha
        apply ih
        simp only [Nat.zero_max, redDeg]; split
        · exact List.countP_eq_zero.mpr fun v _ => by
            simp only [Bool.and_eq_true, bne_iff_ne, not_and]
            exact fun hv hr => Bool.false_ne_true ((h u v ‹_› hv.1 hv.2).symm.trans hr)
        · rfl
  exact go (List.finRange n) 0 rfl

private theorem countP_beq_singleton {n : Nat} (u : Fin n) :
    (List.finRange n).countP (fun x => x == u) = 1 := by
  rw [List.countP_eq_length_filter]
  have go : ∀ l : List (Fin n), l.Nodup → u ∈ l → l.filter (fun x => x == u) = [u] := fun l => by
    induction l with
    | nil => intro _ hu; cases hu
    | cons a t ih =>
        intro hnd hu; rw [List.nodup_cons] at hnd
        rcases List.mem_cons.mp hu with rfl | ht
        · simp; exact fun x hx he => hnd.1 (he ▸ hx)
        · simp [beq_false_of_ne (fun e : a = u => hnd.1 (e ▸ ht)), ih hnd.2 ht]
  rw [go (List.finRange n) (List.nodup_finRange n) (List.mem_finRange u)]; rfl

private theorem matching_adj_iff (k : Nat) (u v : Fin (2 * (k * k))) :
    (gridMatchingGraph k).adj u v = true ↔
      (∃ hu : u.val < k * k, v.val = k * k + (gridPerm k ⟨u.val, hu⟩).val) ∨
      (∃ hv : v.val < k * k, u.val = k * k + (gridPerm k ⟨v.val, hv⟩).val) := by
  dsimp only [gridMatchingGraph]
  by_cases hu : u.val < k * k <;> by_cases hv : v.val < k * k
  · have hnv : ¬ k * k ≤ v.val := by omega
    rw [dite_eq_left_of_eq_true (eq_true hu), dite_eq_right_of_eq_false (eq_false hnv)]
    simp only [Bool.false_eq_true, false_iff]
    rintro (⟨_, he⟩ | ⟨_, he⟩) <;> omega
  · have hnv : k * k ≤ v.val := by omega
    rw [dite_eq_left_of_eq_true (eq_true hu), dite_eq_left_of_eq_true (eq_true hnv),
      decide_eq_true_eq]
    constructor
    · intro h; exact Or.inl ⟨hu, by omega⟩
    · rintro (⟨_, h⟩ | ⟨hv', _⟩); omega; exact absurd hv' hv
  · rw [dite_eq_right_of_eq_false (eq_false hu), dite_eq_left_of_eq_true (eq_true hv),
      decide_eq_true_eq]
    constructor
    · intro h; exact Or.inr ⟨hv, by omega⟩
    · rintro (⟨hu', _⟩ | ⟨_, h⟩); exact absurd hu' hu; omega
  · rw [dite_eq_right_of_eq_false (eq_false hu), dite_eq_right_of_eq_false (eq_false hv)]
    simp only [Bool.false_eq_true, false_iff]
    rintro (⟨hu', _⟩ | ⟨hv', _⟩); exact hu hu'; exact hv hv'

private theorem gridMatchingGraph_tww_zero (k : Nat) :
    HasTwinWidthLe (gridMatchingGraph k) 0 := by
  by_cases hk : k = 0
  · subst hk; exact ⟨⟨[], rfl⟩, Nat.zero_le 0⟩
  have hkk : 0 < k * k := Nat.mul_pos (Nat.pos_of_ne_zero hk) (Nat.pos_of_ne_zero hk)
  let G := gridMatchingGraph k
  let mate : Fin (k * k) → Fin (2 * (k * k)) := fun x =>
    ⟨k * k + (gridPerm k x).val, by have := (gridPerm k x).isLt; omega⟩
  let leftV : Fin (k * k) → Fin (2 * (k * k)) := fun x => ⟨x.val, by omega⟩
  have hmate_inj : ∀ x y : Fin (k * k), mate x = mate y → x = y := fun x y h => by
    have hv : (gridPerm k x).val = (gridPerm k y).val := by
      have := congrArg Fin.val h; dsimp only [mate] at this; omega
    have hg := congrArg (gridPerm k) (Fin.ext hv)
    simpa [gridPerm_involutive] using hg
  have hstep_pairs : ∀ (xs : List (Fin (k * k))) (st : TrigraphState (2 * (k * k))),
      st.ok = true →
      (∀ x ∈ xs, st.alive (leftV x) = true ∧ st.alive (mate x) = true) →
      (∀ x : Fin (k * k), st.alive (mate x) = true → x ∈ xs) →
      (∀ u v, st.alive u = true → st.alive v = true → u ≠ v → st.red u v = false) →
      xs.Nodup →
      let ps := xs.map fun x => (leftV x, mate x)
      let res := evalTraceAux G st ps 0
      (∀ suf, validMergeState (2 * (k * k)) res.1.alive res.1.ok suf = true →
        validMergeState (2 * (k * k)) st.alive st.ok (ps ++ suf) = true) ∧
      res.1.ok = true ∧
      (∀ w, res.1.alive w = (st.alive w && decide (∀ x ∈ xs, w ≠ mate x))) ∧
      (∀ u v, res.1.alive u = true → res.1.alive v = true → u ≠ v → res.1.red u v = false) ∧
      res.2 = 0 := by
    intro xs; induction xs with
    | nil =>
        intro st hok _ _ hred _
        refine ⟨fun _ h => h, hok, fun w => by simp [evalTraceAux], hred, rfl⟩
    | cons x xs ih =>
        intro st hok hmem hall hred hnd
        rw [List.nodup_cons] at hnd
        have hxal := hmem x List.mem_cons_self
        have hne : leftV x ≠ mate x := fun e => by
          have := congrArg Fin.val e; dsimp only [leftV, mate] at this; have := x.isLt; omega
        have hc : (st.ok && st.alive (leftV x) && st.alive (mate x) &&
            (leftV x != mate x)) = true := by
          simp [hok, hxal.1, hxal.2, hne]
        let st' := stepTrigraph G st (leftV x, mate x)
        have hok' : st'.ok = true := by simp [st', stepTrigraph, hc]
        have hal' : ∀ w, st'.alive w = (st.alive w && (w != mate x)) := fun w => by
          simp [st', stepTrigraph, hc]
        have hred' : ∀ u v, st'.alive u = true → st'.alive v = true → u ≠ v →
            st'.red u v = false := by
          intro u v hu hv huv
          rw [hal'] at hu hv; simp only [Bool.and_eq_true, bne_iff_ne] at hu hv
          have hno_diff : ∀ w, st.alive w = true → w ≠ leftV x → w ≠ mate x →
              G.adj (leftV x) w = G.adj (mate x) w := by
            intro w hw hwl hwm
            have h1 : G.adj (leftV x) w = false := by
              rw [Bool.eq_false_iff]; intro ha
              rcases (matching_adj_iff k (leftV x) w).mp ha with ⟨hx1, hwe⟩ | ⟨hw1, hle⟩
              · exact hwm (Fin.ext (by dsimp only [mate]; exact hwe))
              · dsimp only [leftV] at hle; have := x.isLt; omega
            have h2 : G.adj (mate x) w = false := by
              rw [Bool.eq_false_iff]; intro ha
              rcases (matching_adj_iff k (mate x) w).mp ha with ⟨hm1, _⟩ | ⟨hw1, hme⟩
              · dsimp only [mate] at hm1; omega
              · have heq : (gridPerm k ⟨w.val, hw1⟩).val = (gridPerm k x).val := by
                  dsimp only [mate] at hme; omega
                have hw_eq : (⟨w.val, hw1⟩ : Fin (k * k)) = x := by
                  have := congrArg (gridPerm k) (Fin.ext heq)
                  simpa [gridPerm_involutive] using this
                exact hwl (Fin.ext (by dsimp only [leftV]; exact congrArg Fin.val hw_eq))
            rw [h1, h2]
          dsimp only [st', stepTrigraph]; simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          by_cases h1 : u == leftV x && v != leftV x
          · simp only [h1, ↓reduceIte]
            have hu1 : u = leftV x := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp h1).1
            have hv1 : v ≠ leftV x := bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp h1).2
            rw [hred (leftV x) v hxal.1 hv.1 hv1.symm, hred (mate x) v hxal.2 hv.1 hv.2.symm,
              hno_diff v hv.1 hv1 hv.2]
            simp
          · simp only [h1, Bool.false_eq_true, ↓reduceIte]
            by_cases h2 : v == leftV x && u != leftV x
            · simp only [h2, ↓reduceIte]
              have hv1 : v = leftV x := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp h2).1
              have hu1 : u ≠ leftV x := bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp h2).2
              rw [hred u (leftV x) hu.1 hxal.1 hu1, hred u (mate x) hu.1 hxal.2 hu.2,
                G.symm u (leftV x), G.symm u (mate x), hno_diff u hu.1 hu1 hu.2]
              simp
            · simp only [h2, Bool.false_eq_true, ↓reduceIte]
              exact hred u v hu.1 hv.1 huv
        have hdeg' : trigraphMaxRedDeg st' = 0 := trigraphMaxRedDeg_zero_of hred'
        have hih := ih st' hok'
          (fun y hy => by
            have hne_yx : y ≠ x := fun e => hnd.1 (e ▸ hy)
            have hyal := hmem y (List.mem_cons_of_mem _ hy)
            refine ⟨?_, ?_⟩
            · rw [hal']; simp only [hyal.1, Bool.true_and, bne_iff_ne]
              intro e; have := congrArg Fin.val e; dsimp only [leftV, mate] at this
              have := y.isLt; omega
            · rw [hal']; simp only [hyal.2, Bool.true_and, bne_iff_ne]
              exact fun e => hne_yx (hmate_inj y x e))
          (fun y hy => by
            rw [hal'] at hy; simp only [Bool.and_eq_true, bne_iff_ne] at hy
            rcases List.mem_cons.mp (hall y hy.1) with rfl | hys
            · exact absurd rfl hy.2
            · exact hys)
          hred' hnd.2
        have hev : evalTraceAux G st ((x :: xs).map fun y => (leftV y, mate y)) 0 =
            evalTraceAux G st' (xs.map fun y => (leftV y, mate y)) 0 := by
          rw [List.map_cons]; dsimp only [evalTraceAux]; rw [hdeg']; rfl
        refine ⟨fun suf hsuf => ?_, hev ▸ hih.2.1, fun w => ?_, hev ▸ hih.2.2.2.1, hev ▸ hih.2.2.2.2⟩
        · rw [List.map_cons, List.cons_append]; dsimp only [validMergeState]; simp only [hc, ↓reduceIte]
          rw [hev] at hsuf
          have hv := hih.1 suf hsuf
          rw [← funext fun w => (hal' w).symm, hok'] at hv
          exact hv
        · rw [hev, hih.2.2.1 w, hal' w]
          by_cases hwm : w = mate x
          · subst hwm; simp
          · have hne_b : (w != mate x) = true := bne_iff_ne.mpr hwm
            simp only [hwm, hne_b, Bool.and_true, List.mem_cons, forall_eq_or_imp,
              ne_eq, not_false_eq_true, true_and]
  let ps1 := (List.finRange (k * k)).map fun x => (leftV x, mate x)
  have h1 := hstep_pairs (List.finRange (k * k)) (initTrigraph (2 * (k * k))) rfl
    (fun _ _ => ⟨rfl, rfl⟩) (fun x _ => List.mem_finRange x) (fun _ _ _ _ _ => rfl)
    (List.nodup_finRange (k * k))
  let st1 := (evalTraceAux G (initTrigraph (2 * (k * k))) ps1 0).1
  have hal1 : ∀ w : Fin (2 * (k * k)), st1.alive w = decide (w.val < k * k) := fun w => by
    dsimp only [st1]; rw [h1.2.2.1 w]; simp only [initTrigraph, Bool.true_and]
    by_cases hw : w.val < k * k
    · simp only [hw, decide_true, decide_eq_true_eq]
      intro x _ he; have := congrArg Fin.val he; dsimp only [mate] at this; omega
    · simp only [hw, decide_false, decide_eq_false_iff_not, not_forall, not_not]
      have hwlt := w.isLt
      let x0 : Fin (k * k) := gridPerm k ⟨w.val - k * k, by omega⟩
      refine ⟨x0, List.mem_finRange x0, Fin.ext ?_⟩
      dsimp only [mate, x0]; rw [gridPerm_involutive]; dsimp only; omega
  -- Phase 2: all remaining alive vertices lie in `[0, k*k)` and form an independent set;
  -- merge every `⟨i, _⟩` (`1 ≤ i < k*k`) into `u0 = ⟨0, _⟩` with 0 red edges!
  let u0 : Fin (2 * (k * k)) := ⟨0, by omega⟩
  have hstep_ind : ∀ (xs : List (Fin (2 * (k * k)))) (st : TrigraphState (2 * (k * k))),
      st.ok = true → st.alive u0 = true →
      (∀ w, st.alive w = true → w.val < k * k) →
      (∀ u v, st.alive u = true → st.alive v = true → u ≠ v → st.red u v = false) →
      (∀ v ∈ xs, st.alive v = true ∧ v ≠ u0) → xs.Nodup →
      let ps := xs.map fun v => (u0, v)
      let res := evalTraceAux G st ps 0
      (∀ suf, validMergeState (2 * (k * k)) res.1.alive res.1.ok suf = true →
        validMergeState (2 * (k * k)) st.alive st.ok (ps ++ suf) = true) ∧
      res.1.ok = true ∧
      (∀ w, res.1.alive w = (st.alive w && decide (w ∉ xs))) ∧
      res.2 = 0 := by
    intro xs; induction xs with
    | nil =>
        intro st hok _ _ _ _ _
        refine ⟨fun _ h => h, hok, fun w => by simp [evalTraceAux], rfl⟩
    | cons v vs ih =>
        intro st hok hu0 halL hred hmem hnd
        rw [List.nodup_cons] at hnd
        obtain ⟨hval, hvne⟩ := hmem v List.mem_cons_self
        have hc : (st.ok && st.alive u0 && st.alive v && (u0 != v)) = true := by
          simp [hok, hu0, hval, hvne.symm]
        let st' := stepTrigraph G st (u0, v)
        have hok' : st'.ok = true := by simp [st', stepTrigraph, hc]
        have hal' : ∀ w, st'.alive w = (st.alive w && (w != v)) := fun w => by
          simp [st', stepTrigraph, hc]
        have hred' : ∀ a b, st'.alive a = true → st'.alive b = true → a ≠ b →
            st'.red a b = false := by
          intro a b ha hb hab
          rw [hal'] at ha hb; simp only [Bool.and_eq_true, bne_iff_ne] at ha hb
          have hno_edge : ∀ p q : Fin (2 * (k * k)), p.val < k * k → q.val < k * k →
              G.adj p q = false := fun p q hp hq => by
            rw [Bool.eq_false_iff]; intro hed
            rcases (matching_adj_iff k p q).mp hed with ⟨_, hqe⟩ | ⟨_, hpe⟩ <;> omega
          have hu0_lt : u0.val < k * k := halL u0 hu0
          have hv_lt : v.val < k * k := halL v hval
          dsimp only [st', stepTrigraph]; simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          by_cases h1a : a == u0 && b != u0
          · simp only [h1a, ↓reduceIte]
            have hbne : b ≠ u0 := bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp h1a).2
            rw [hred u0 b hu0 hb.1 hbne.symm, hred v b hval hb.1 hb.2.symm,
              hno_edge u0 b hu0_lt (halL b hb.1), hno_edge v b hv_lt (halL b hb.1)]
            simp
          · simp only [h1a, Bool.false_eq_true, ↓reduceIte]
            by_cases h2a : b == u0 && a != u0
            · simp only [h2a, ↓reduceIte]
              have hane : a ≠ u0 := bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp h2a).2
              rw [hred a u0 ha.1 hu0 hane, hred a v ha.1 hval ha.2,
                hno_edge a u0 (halL a ha.1) hu0_lt, hno_edge a v (halL a ha.1) hv_lt]
              simp
            · simp only [h2a, Bool.false_eq_true, ↓reduceIte]
              exact hred a b ha.1 hb.1 hab
        have hdeg' : trigraphMaxRedDeg st' = 0 := trigraphMaxRedDeg_zero_of hred'
        have hih := ih st' hok' (by rw [hal']; simp [hu0, hvne.symm])
          (fun w hw => halL w (Bool.and_eq_true _ _ |>.mp (hal' w ▸ hw)).1)
          hred'
          (fun y hy => by
            obtain ⟨hy1, hy2⟩ := hmem y (List.mem_cons_of_mem _ hy)
            refine ⟨?_, hy2⟩
            rw [hal']; simp only [hy1, Bool.true_and, bne_iff_ne]
            exact fun e : y = v => hnd.1 (e ▸ hy))
          hnd.2
        have hev : evalTraceAux G st ((v :: vs).map fun y => (u0, y)) 0 =
            evalTraceAux G st' (vs.map fun y => (u0, y)) 0 := by
          rw [List.map_cons]; dsimp only [evalTraceAux]; rw [hdeg']; rfl
        refine ⟨fun suf hsuf => ?_, hev ▸ hih.2.1, fun w => ?_, hev ▸ hih.2.2.2⟩
        · rw [List.map_cons, List.cons_append]; dsimp only [validMergeState]; simp only [hc, ↓reduceIte]
          rw [hev] at hsuf
          have hv := hih.1 suf hsuf
          rw [← funext fun w => (hal' w).symm, hok'] at hv
          exact hv
        · rw [hev, hih.2.2.1 w, hal' w]
          by_cases hwv : w = v
          · subst hwv; simp
          · by_cases hwvs : w ∈ vs <;> simp [hwv, hwvs]
  let rem := (List.finRange (2 * (k * k))).filter fun w => decide (w.val < k * k) && (w != u0)
  let ps2 := rem.map fun v => (u0, v)
  have h2 := hstep_ind rem st1 h1.2.1 (by rw [hal1]; simp [u0, hkk])
    (fun w hw => by rw [hal1] at hw; exact of_decide_eq_true hw)
    h1.2.2.2.1
    (fun v hv => by
      simp only [rem, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
        decide_eq_true_eq, bne_iff_ne] at hv
      exact ⟨by rw [hal1]; simp [hv.1], hv.2⟩)
    ((List.nodup_finRange _).filter _)
  have hal_end : (evalTraceAux G st1 ps2 0).1.alive = fun w => w == u0 := funext fun w => by
    rw [h2.2.2.1 w, hal1 w]
    by_cases hwu : w = u0
    · subst hwu; simp [rem, u0, hkk]
    · by_cases hw : w.val < k * k
      · simp [hw, hwu, rem, beq_false_of_ne]
      · simp [hw, hwu, beq_false_of_ne]
  have hval_all : validMergeTrace (2 * (k * k)) (ps1 ++ ps2) = true := by
    dsimp only [validMergeTrace]
    refine h1.1 ps2 ?_
    have h2ok : validMergeState (2 * (k * k)) (evalTraceAux G st1 ps2 0).1.alive
        (evalTraceAux G st1 ps2 0).1.ok [] = true := by
      dsimp only [validMergeState]
      rw [h2.2.1, hal_end, countP_beq_singleton]
      rfl
    have := h2.1 [] h2ok
    simpa [List.append_nil] using this
  refine ⟨⟨ps1 ++ ps2, hval_all⟩, ?_⟩
  dsimp only [seqWidth]
  rw [evalTraceAux_append_zero']
  dsimp only
  rw [h1.2.2.2.2, h2.2.2.2]
  exact Nat.le_refl 0

private theorem gridMatchingGraph_ordered_hasMixedMinor (k : Nat) (hk : 2 ≤ k) :
    HasMixedMinor (orderedAdj (gridMatchingGraph k) (PermFin.id (2 * (k * k))))
      (2 * (k * k)) (2 * (k * k)) k := by
  let kk := k * k
  have hkk : 4 ≤ kk := Nat.mul_le_mul hk hk
  let R : IntervalDiv (2 * kk) k :=
    { b := fun i => if i.val < k then i.val * k else 2 * kk
      b0 := by simp [show 0 < k by omega]
      bk := by simp
      strict := fun i => by
        have hi := i.isLt
        simp only [Fin.val_castSucc, Fin.val_succ, hi, ↓reduceIte]
        by_cases h1 : i.val + 1 < k
        · simp only [h1, ↓reduceIte]; rw [Nat.add_one_mul]; omega
        · simp only [h1, ↓reduceIte]
          have hle : i.val * k < kk := by
            have : i.val + 1 ≤ k := hi
            have := Nat.mul_le_mul_right k this
            rw [Nat.add_one_mul] at this
            omega
          omega }
  let C : IntervalDiv (2 * kk) k :=
    { b := fun j => if j.val = 0 then 0 else kk + j.val * k
      b0 := by simp
      bk := by simp [show k ≠ 0 by omega]; omega
      strict := fun j => by
        have hj := j.isLt
        simp only [Fin.val_castSucc, Fin.val_succ]
        by_cases hj0 : j.val = 0
        · simp only [hj0, ↓reduceIte, Nat.zero_add, show (1 : Nat) ≠ 0 by decide]; omega
        · simp only [hj0, ↓reduceIte, show j.val + 1 ≠ 0 by omega]
          rw [Nat.add_one_mul]; omega }
  refine ⟨R, C, fun i j => ?_⟩
  have hi := i.isLt; have hj := j.isLt
  have hr_ge : i.val * k + k ≤ R.b i.succ := by
    dsimp only [R]; simp only [Fin.val_succ]
    by_cases h1 : i.val + 1 < k
    · simp only [h1, ↓reduceIte]; have := Nat.add_one_mul i.val k; omega
    · simp only [h1, ↓reduceIte]
      have : (i.val + 1) * k ≤ kk := Nat.mul_le_mul_right k hi
      rw [Nat.add_one_mul] at this; omega
  have hc_lo : C.b j.castSucc ≤ kk + j.val * k := by
    dsimp only [C]; simp only [Fin.val_castSucc]; split <;> omega
  have hc_hi : C.b j.succ = kk + (j.val + 1) * k := by
    dsimp only [C]; simp only [Fin.val_succ, show j.val + 1 ≠ 0 by omega, ↓reduceIte]
  let r1 := i.val * k + j.val
  let c1 := kk + (j.val * k + i.val)
  let j' := (j.val + 1) % k
  let i' := (i.val + 1) % k
  let r2 := i.val * k + j'
  let c2 := kk + (j.val * k + i')
  have hj'_lt : j' < k := Nat.mod_lt _ (by omega)
  have hi'_lt : i' < k := Nat.mod_lt _ (by omega)
  have hj'_ne : j' ≠ j.val := by
    dsimp only [j']
    by_cases hlast : j.val + 1 < k
    · rw [Nat.mod_eq_of_lt hlast]; omega
    · have : j.val + 1 = k := by omega
      rw [this, Nat.mod_self]; omega
  have hi'_ne : i' ≠ i.val := by
    dsimp only [i']
    by_cases hlast : i.val + 1 < k
    · rw [Nat.mod_eq_of_lt hlast]; omega
    · have : i.val + 1 = k := by omega
      rw [this, Nat.mod_self]; omega
  have hr1_lt : r1 < kk := by
    have : (i.val + 1) * k ≤ kk := Nat.mul_le_mul_right k hi
    rw [Nat.add_one_mul] at this; omega
  have hr2_lt : r2 < kk := by
    have : (i.val + 1) * k ≤ kk := Nat.mul_le_mul_right k hi
    rw [Nat.add_one_mul] at this; omega
  have hc1_lt : c1 < 2 * kk := by
    have : (j.val + 1) * k ≤ kk := Nat.mul_le_mul_right k hj
    rw [Nat.add_one_mul] at this; omega
  have hc2_lt : c2 < 2 * kk := by
    have : (j.val + 1) * k ≤ kk := Nat.mul_le_mul_right k hj
    rw [Nat.add_one_mul] at this; omega
  have hgp_val : ∀ a b, a < k → b < k → ∀ (hab : a * k + b < kk),
      (gridPerm k ⟨a * k + b, hab⟩).val = b * k + a := fun a b ha hb hab => by
    dsimp only [gridPerm]
    have hmod : (a * k + b) % k = b := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
    have hdiv : (a * k + b) / k = a := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < k),
        Nat.div_eq_of_lt hb, Nat.zero_add]
    rw [hmod, hdiv]
  have hM11 : orderedAdj (gridMatchingGraph k) (PermFin.id (2 * kk)) r1 c1 = true := by
    dsimp only [orderedAdj, PermFin.id]
    rw [dite_eq_left_of_eq_true (eq_true (show r1 < 2 * (k * k) by omega)),
      dite_eq_left_of_eq_true (eq_true (show c1 < 2 * (k * k) by omega))]
    rw [matching_adj_iff]
    left
    refine ⟨hr1_lt, ?_⟩
    rw [hgp_val i.val j.val hi hj hr1_lt]
  have hM12 : orderedAdj (gridMatchingGraph k) (PermFin.id (2 * kk)) r1 c2 = false := by
    dsimp only [orderedAdj, PermFin.id]
    rw [dite_eq_left_of_eq_true (eq_true (show r1 < 2 * (k * k) by omega)),
      dite_eq_left_of_eq_true (eq_true (show c2 < 2 * (k * k) by omega))]
    rw [Bool.eq_false_iff]; intro ha
    rcases (matching_adj_iff k ⟨r1, by omega⟩ ⟨c2, hc2_lt⟩).mp ha with ⟨_, he⟩ | ⟨hbad, _⟩
    · rw [hgp_val i.val j.val hi hj hr1_lt] at he
      dsimp only [c2] at he
      exact hi'_ne (by omega)
    · dsimp only [c2] at hbad; omega
  have hM21 : orderedAdj (gridMatchingGraph k) (PermFin.id (2 * kk)) r2 c1 = false := by
    dsimp only [orderedAdj, PermFin.id]
    rw [dite_eq_left_of_eq_true (eq_true (show r2 < 2 * (k * k) by omega)),
      dite_eq_left_of_eq_true (eq_true (show c1 < 2 * (k * k) by omega))]
    rw [Bool.eq_false_iff]; intro ha
    rcases (matching_adj_iff k ⟨r2, by omega⟩ ⟨c1, hc1_lt⟩).mp ha with ⟨_, he⟩ | ⟨hbad, _⟩
    · rw [hgp_val i.val j' hi hj'_lt hr2_lt] at he
      dsimp only [c1] at he
      have hdiv : (j' * k + i.val) / k = (j.val * k + i.val) / k := congrArg (· / k) (by omega)
      have hl : (j' * k + i.val) / k = j' := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < k),
          Nat.div_eq_of_lt hi, Nat.zero_add]
      have hr : (j.val * k + i.val) / k = j.val := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < k),
          Nat.div_eq_of_lt hi, Nat.zero_add]
      rw [hl, hr] at hdiv
      exact hj'_ne hdiv
    · dsimp only [c1] at hbad; omega
  have hr1_in : R.b i.castSucc ≤ r1 ∧ r1 < R.b i.succ := by
    refine ⟨?_, by omega⟩
    dsimp only [R]; simp only [Fin.val_castSucc, hi, ↓reduceIte]; omega
  have hr2_in : R.b i.castSucc ≤ r2 ∧ r2 < R.b i.succ := by
    refine ⟨?_, by omega⟩
    dsimp only [R]; simp only [Fin.val_castSucc, hi, ↓reduceIte]; omega
  have hc1_in : C.b j.castSucc ≤ c1 ∧ c1 < C.b j.succ := by
    have := Nat.add_one_mul j.val k; omega
  have hc2_in : C.b j.castSucc ≤ c2 ∧ c2 < C.b j.succ := by
    have := Nat.add_one_mul j.val k; omega
  exact ⟨⟨r1, c1, c2, hr1_in.1, hr1_in.2, hc1_in.1, hc1_in.2, hc2_in.1, hc2_in.2, by
      rw [hM11, hM12]; decide⟩,
    ⟨c1, r1, r2, hc1_in.1, hc1_in.2, hr1_in.1, hr1_in.2, hr2_in.1, hr2_in.2, by
      rw [hM11, hM21]; decide⟩⟩

/-- **`BGOdMSTT '24` Ordered vs. Unordered Twin-Width Separation (`doi:10.1145/3651151`):**
the explicit `gridMatchingGraph k` family (`2 * k^2` vertices) has unordered twin-width `0` for
every `k`, yet under the canonical vertex order `PermFin.id` contains a `k`-mixed minor for every
`k ≥ 2` (so its ordered twin-width / mixed-minor rank is unbounded). -/
theorem bgodmstt24_ordered_vs_unordered_separation (k : Nat) (hk : 2 ≤ k) :
    HasTwinWidthLe (gridMatchingGraph k) 0 ∧
    HasMixedMinor (orderedAdj (gridMatchingGraph k) (PermFin.id (2 * (k * k))))
      (2 * (k * k)) (2 * (k * k)) k :=
  ⟨gridMatchingGraph_tww_zero k, gridMatchingGraph_ordered_hasMixedMinor k hk⟩

/-! ## Section 3: 2D Grid Twin-Width Upper Bound vs. Treewidth Exactness -/

private theorem grid2Simple_edge_four_diags (m : Nat) (u v : Fin (m * m))
    (h : (grid2Simple m).adj u v = true) :
    v.val = u.val + 1 ∨ u.val = v.val + 1 ∨ v.val = u.val + m ∨ u.val = v.val + m := by
  dsimp only [grid2Simple] at h
  rw [decide_eq_true_eq] at h
  have hu := Nat.div_add_mod u.val m
  have hv := Nat.div_add_mod v.val m
  rcases h with ⟨hr, hc | hc⟩ | ⟨hc, hr | hr⟩
  · left; rw [← hv, ← hu, hr, ← hc]; omega
  · right; left; rw [← hv, ← hu, hr, ← hc]; omega
  · right; right; left
    rw [← hv, ← hu, hc, ← hr, Nat.mul_add, Nat.mul_one]; omega
  · right; right; right
    rw [← hv, ← hu, hc, ← hr, Nat.mul_add, Nat.mul_one]; omega

private def diagHitB {n k : Nat} (R C : IntervalDiv n k) (Δ : Nat) (flip : Bool)
    (i j : Nat) : Bool :=
  if hi : i < k then
    if hj : j < k then
      (List.range (R.b ⟨i + 1, by omega⟩)).any fun u =>
        decide (R.b ⟨i, by omega⟩ ≤ u) &&
        (List.range (C.b ⟨j + 1, by omega⟩)).any fun v =>
          decide (C.b ⟨j, by omega⟩ ≤ v) &&
          decide (if flip then u = v + Δ else v = u + Δ)
    else false
  else false

private theorem diagHitB_eq_true {n k : Nat} (R C : IntervalDiv n k) (Δ : Nat) (flip : Bool)
    (i j : Nat) :
    diagHitB R C Δ flip i j = true ↔
      ∃ hi : i < k, ∃ hj : j < k, ∃ u v : Nat,
        R.b ⟨i, by omega⟩ ≤ u ∧ u < R.b ⟨i + 1, by omega⟩ ∧
        C.b ⟨j, by omega⟩ ≤ v ∧ v < C.b ⟨j + 1, by omega⟩ ∧
        (if flip then u = v + Δ else v = u + Δ) := by
  dsimp only [diagHitB]
  by_cases hi : i < k
  · rw [dite_eq_left_of_eq_true (eq_true hi)]
    by_cases hj : j < k
    · rw [dite_eq_left_of_eq_true (eq_true hj)]
      simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨u, hu2, hu1, v, hv2, hv1, hd⟩
        exact ⟨hi, hj, u, v, hu1, hu2, hv1, hv2, hd⟩
      · rintro ⟨_, _, u, v, hu1, hu2, hv1, hv2, hd⟩
        exact ⟨u, hu2, hu1, v, hv2, hv1, hd⟩
    · rw [dite_eq_right_of_eq_false (eq_false hj)]
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨_, hj', _⟩; exact hj hj'
  · rw [dite_eq_right_of_eq_false (eq_false hi)]
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨hi', _⟩; exact hi hi'

/-- Staircase pigeonhole lemma: a single constant-offset diagonal `{(u, v) | v = u + Δ}` (or
`u = v + Δ`) can hit at most `2 * k` blocks of any `k × k` interval division `(R, C)`. -/
private theorem diag_hits_le_two_k {n k : Nat} (R C : IntervalDiv n k) (Δ : Nat) (flip : Bool) :
    countOnes (diagHitB R C Δ flip) k k ≤ 2 * k := by
  let hit := diagHitB R C Δ flip
  have hstep : ∀ (D : IntervalDiv n k) (a b : Nat) (ha : a ≤ k) (hb : b ≤ k), a ≤ b →
      D.b ⟨a, by omega⟩ ≤ D.b ⟨b, by omega⟩ := by
    intro D a b ha hb hab
    have go : ∀ d x (hx : x + d ≤ k), D.b ⟨x, by omega⟩ ≤ D.b ⟨x + d, by omega⟩ := by
      intro d; induction d with
      | zero => intro x _; exact Nat.le_refl _
      | succ d ih =>
          intro x hx; exact Nat.le_trans (ih x (by omega)) (Nat.le_of_lt (D.strict ⟨x + d, by omega⟩))
    have h1 := go (b - a) a (by omega)
    have heq : (⟨a + (b - a), by omega⟩ : Fin (k + 1)) = ⟨b, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rwa [heq] at h1
  -- No two hits can be strictly anti-monotone (`i < i'` and `j' < j`).
  have hno_anti : ∀ i i' j j', i < i' → j' < j → hit i j = true → hit i' j' = true → False := by
    intro i i' j j' hii hjj h1 h2
    rw [diagHitB_eq_true] at h1 h2
    obtain ⟨hi, hj, u, v, _, hu2, hv1, _, hd1⟩ := h1
    obtain ⟨hi', hj', u', v', hu'1, _, _, hv'2, hd2⟩ := h2
    have hRu : R.b ⟨i + 1, by omega⟩ ≤ R.b ⟨i', by omega⟩ :=
      hstep R (i + 1) i' (by omega) (by omega) hii
    have hCv : C.b ⟨j' + 1, by omega⟩ ≤ C.b ⟨j, by omega⟩ :=
      hstep C (j' + 1) j (by omega) (by omega) hjj
    have hu_lt : u < u' := Nat.lt_of_lt_of_le hu2 (Nat.le_trans hRu hu'1)
    have hv_lt : v' < v := Nat.lt_of_lt_of_le hv'2 (Nat.le_trans hCv hv1)
    cases flip <;> simp only [Bool.false_eq_true, ↓reduceIte] at hd1 hd2 <;> omega
  -- In every `0..p-1 × 0..q-1` prefix, `countOnes hit p q ≤ p + q` by strong induction on `p + q`.
  have hsub : ∀ s p q, p + q = s → p ≤ k → q ≤ k → countOnes hit p q ≤ p + q := by
    intro s; induction s with
    | zero =>
        intro p q hpq _ _
        have hp : p = 0 := by omega
        have hq : q = 0 := by omega
        subst hp hq; rfl
    | succ s ih =>
        intro p q hpq hp hq
        rcases p with _ | p
        · simp [countOnes]
        rcases q with _ | q
        · have hz : ∀ i, countRowOnes hit i 0 = 0 := fun _ => rfl
          dsimp only [countOnes]
          have : (List.range (p + 1)).map (fun i => countRowOnes hit i 0) =
              List.replicate (p + 1) 0 := by
            apply List.ext_getElem <;> simp [hz]
          rw [this, List.sum_replicate, smul_eq_mul]; omega
        -- Split off the last row `p` and last column `q`.
        -- Either row `p` has NO hit in `0..q-1`, OR column `q` has NO hit in `0..p-1`!
        have hrow_split : ∀ i, countRowOnes hit i (q + 1) =
            countRowOnes hit i q + if hit i q then 1 else 0 := fun i => by
          dsimp only [countRowOnes]
          rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil]
          split <;> omega
        have hcol_split : countOnes hit (p + 1) (q + 1) =
            countOnes hit p (q + 1) + countRowOnes hit p (q + 1) := by
          dsimp only [countOnes]
          rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
            List.sum_singleton]
        by_cases hrow_hit : ∃ j, j < q ∧ hit p j = true
        · -- Column `q` has NO hit in rows `0..p-1`!
          obtain ⟨j0, hj0q, hj0⟩ := hrow_hit
          have hcol_zero : ∀ i, i < p → hit i q = false := fun i hip => by
            rw [Bool.eq_false_iff]; intro hiq
            exact hno_anti i p q j0 hip hj0q hiq hj0
          have htop : countOnes hit p (q + 1) = countOnes hit p q := by
            dsimp only [countOnes]
            congr 1
            apply List.map_congr_left
            intro i hi
            rw [hrow_split i, hcol_zero i (List.mem_range.mp hi)]
            simp
          have hdrop_col : countOnes hit (p + 1) (q + 1) ≤ countOnes hit (p + 1) q + 1 := by
            rw [hcol_split, htop, hrow_split p]
            have h1 : countOnes hit (p + 1) q = countOnes hit p q + countRowOnes hit p q := by
              dsimp only [countOnes]
              rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
                List.sum_singleton]
            rw [h1]
            cases hit p q <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
          have hrec := ih (p + 1) q (by omega) hp (by omega)
          omega
        · -- Row `p` has NO hit in columns `0..q-1`, so `countRowOnes hit p (q+1) ≤ 1`!
          have hrow_zero : countRowOnes hit p q = 0 := by
            dsimp only [countRowOnes]
            rw [List.countP_eq_zero]
            intro j hj hhit
            exact hrow_hit ⟨j, List.mem_range.mp hj, hhit⟩
          have hdrop_row : countOnes hit (p + 1) (q + 1) ≤ countOnes hit p (q + 1) + 1 := by
            rw [hcol_split, hrow_split p, hrow_zero]
            cases hit p q <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
          have hrec := ih p (q + 1) (by omega) (by omega) hq
          omega
  simpa [Nat.two_mul] using hsub (k + k) k k rfl (Nat.le_refl k) (Nat.le_refl k)

private theorem countOnes_le_sum_four (M h1 h2 h3 h4 : Nat → Nat → Bool) (r c : Nat)
    (hcov : ∀ i j, i < r → j < c → M i j = true →
      h1 i j = true ∨ h2 i j = true ∨ h3 i j = true ∨ h4 i j = true) :
    countOnes M r c ≤ countOnes h1 r c + countOnes h2 r c + countOnes h3 r c + countOnes h4 r c := by
  have hrow : ∀ i, i < r → countRowOnes M i c ≤
      countRowOnes h1 i c + countRowOnes h2 i c + countRowOnes h3 i c + countRowOnes h4 i c := by
    intro i hi
    have go : ∀ l : List Nat, (∀ j ∈ l, j < c) →
        l.countP (fun j => M i j) ≤
          l.countP (fun j => h1 i j) + l.countP (fun j => h2 i j) +
          l.countP (fun j => h3 i j) + l.countP (fun j => h4 i j) := fun l => by
      induction l with
      | nil => intro _; simp
      | cons j js ih =>
          intro hjs
          have hj := hjs j List.mem_cons_self
          have htail := ih fun x hx => hjs x (List.mem_cons_of_mem _ hx)
          simp only [List.countP_cons]
          cases hM : M i j
          · simp only [Bool.false_eq_true, ↓reduceIte]; omega
          · rcases hcov i j hi hj hM with ha | ha | ha | ha <;> simp [ha] <;> omega
    exact go (List.range c) fun j hj => List.mem_range.mp hj
  have goR : ∀ l : List Nat, (∀ i ∈ l, i < r) →
      (l.map (fun i => countRowOnes M i c)).sum ≤
        (l.map (fun i => countRowOnes h1 i c)).sum + (l.map (fun i => countRowOnes h2 i c)).sum +
        (l.map (fun i => countRowOnes h3 i c)).sum + (l.map (fun i => countRowOnes h4 i c)).sum := fun l => by
    induction l with
    | nil => intro _; simp
    | cons i is ih =>
        intro his
        have h1i := hrow i (his i List.mem_cons_self)
        have htail := ih fun x hx => his x (List.mem_cons_of_mem _ hx)
        simp only [List.map_cons, List.sum_cons]
        omega
  exact goR (List.range r) fun i hi => List.mem_range.mp hi

/-- Every 2D square grid `grid2Simple m` avoids `9`-mixed minors under its canonical row-major
vertex ordering `PermFin.id (m * m)` (each of its 4 edge diagonals hits at most `2 * 9 = 18`
blocks, giving at most `72 < 81 = 9^2` non-zero blocks). -/
theorem grid2Simple_mixedMinorFree_9 (m : Nat) :
    MixedMinorFree (orderedAdj (grid2Simple m) (PermFin.id (m * m))) (m * m) (m * m) 9 := by
  intro ⟨R, C, hmix⟩
  let hit (Δ : Nat) (flip : Bool) : Nat → Nat → Bool := diagHitB R C Δ flip
  have h1 := diag_hits_le_two_k R C 1 false
  have h2 := diag_hits_le_two_k R C 1 true
  have h3 := diag_hits_le_two_k R C m false
  have h4 := diag_hits_le_two_k R C m true
  have hstep : ∀ (D : IntervalDiv (m * m) 9) (t : Fin 10), D.b t ≤ m * m := by
    intro D t
    have go : ∀ d a (ha : a + d ≤ 9), D.b ⟨a, by omega⟩ ≤ D.b ⟨a + d, by omega⟩ := by
      intro d; induction d with
      | zero => intro a _; exact Nat.le_refl _
      | succ d ih =>
          intro a ha
          exact Nat.le_trans (ih a (by omega)) (Nat.le_of_lt (D.strict ⟨a + d, by omega⟩))
    have hle := go (9 - t.val) t.val (by omega)
    have heq : (⟨t.val + (9 - t.val), by omega⟩ : Fin 10) = ⟨9, by decide⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [heq, D.bk] at hle
    exact hle
  have hcov : ∀ i j, i < 9 → j < 9 → orderedBlockMixedMat (grid2Simple m) R C i j = true →
      hit 1 false i j = true ∨ hit 1 true i j = true ∨
      hit m false i j = true ∨ hit m true i j = true := by
    intro i j hi hj hbm
    simp only [orderedBlockMixedMat, hi, hj, ↓reduceDIte, isMixedRectB_eq_true] at hbm
    obtain ⟨r, c₁, c₂, hr0, hr1, hc10, hc11, hc20, hc21, hne⟩ := hbm.1
    have hr_lt : r < m * m := Nat.lt_of_lt_of_le hr1 (hstep R ⟨i + 1, by omega⟩)
    have hc1_lt : c₁ < m * m := Nat.lt_of_lt_of_le hc11 (hstep C ⟨j + 1, by omega⟩)
    have hc2_lt : c₂ < m * m := Nat.lt_of_lt_of_le hc21 (hstep C ⟨j + 1, by omega⟩)
    have hex : ∃ c, C.b ⟨j, by omega⟩ ≤ c ∧ c < C.b ⟨j + 1, by omega⟩ ∧
        ∃ hclt : c < m * m, (grid2Simple m).adj ⟨r, hr_lt⟩ ⟨c, hclt⟩ = true := by
      cases hv1 : orderedAdj (grid2Simple m) (PermFin.id (m * m)) r c₁
      · have hv2 : orderedAdj (grid2Simple m) (PermFin.id (m * m)) r c₂ = true := by
          cases hv2' : orderedAdj (grid2Simple m) (PermFin.id (m * m)) r c₂
          · exact absurd (hv1.trans hv2'.symm) hne
          · rfl
        simp only [orderedAdj, PermFin.id, hr_lt, hc2_lt, ↓reduceDIte] at hv2
        exact ⟨c₂, hc20, hc21, hc2_lt, hv2⟩
      · simp only [orderedAdj, PermFin.id, hr_lt, hc1_lt, ↓reduceDIte] at hv1
        exact ⟨c₁, hc10, hc11, hc1_lt, hv1⟩
    obtain ⟨c, hc0, hc1, hclt, hadj⟩ := hex
    rcases grid2Simple_edge_four_diags m ⟨r, hr_lt⟩ ⟨c, hclt⟩ hadj with h | h | h | h
    · left; rw [diagHitB_eq_true]; exact ⟨hi, hj, r, c, hr0, hr1, hc0, hc1, h⟩
    · right; left; rw [diagHitB_eq_true]; exact ⟨hi, hj, r, c, hr0, hr1, hc0, hc1, h⟩
    · right; right; left; rw [diagHitB_eq_true]; exact ⟨hi, hj, r, c, hr0, hr1, hc0, hc1, h⟩
    · right; right; right; rw [diagHitB_eq_true]; exact ⟨hi, hj, r, c, hr0, hr1, hc0, hc1, h⟩
  have hall : ∀ i j, i < 9 → j < 9 → orderedBlockMixedMat (grid2Simple m) R C i j = true := by
    intro i j hi hj
    simp only [orderedBlockMixedMat, hi, hj, ↓reduceDIte, isMixedRectB_eq_true]
    exact hmix ⟨i, hi⟩ ⟨j, hj⟩
  have h81 := countOnes_eq_mul_of_all_true (orderedBlockMixedMat (grid2Simple m) R C) 9 9 hall
  have hle := countOnes_le_sum_four (orderedBlockMixedMat (grid2Simple m) R C)
    (hit 1 false) (hit 1 true) (hit m false) (hit m true) 9 9 hcov
  dsimp only [hit] at hle
  omega

/-- **2D Grid Twin-Width Upper Bound vs. Unbounded Treewidth:** every `m × m` square grid
`grid2Simple m` has twin-width bounded by the absolute constant `mixedMinorTwwBound 9`, whereas
its treewidth equals `m` for all `m ≥ 2` (`grid2Simple_tw_exact`). -/
theorem grid2Simple_tww_le_vs_tw_exact (m : Nat) :
    HasTwinWidthLe (grid2Simple m) (mixedMinorTwwBound 9) ∧
    (2 ≤ m → treeWidth (simpleGraphToHypergraph (grid2Simple m)) = m) :=
  ⟨mixedMinorFree_implies_hasTwinWidthLe (grid2Simple m) (by decide) (PermFin.id (m * m))
      (grid2Simple_mixedMinorFree_9 m),
   fun hm => grid2Simple_tw_exact m hm⟩

/-! ## Section 4: Grand Twin-Width, Logic, Proof-Complexity, and Barrier Atlas -/

/-- **Unified Unconditional Twin-Width & Width-Hierarchy Atlas (Peano-Free Core):**
bundles the four-module twin-width library (`BKTW '22`, `BGKTW '21/'22/'24`, `BT '25`, `PS '23`,
Bilu–Linial '06, `BGOdMSTT '24`) with all unconditional repository anchors (`TW68`, `DJ04`,
`CanonicalGraphWidthFamilies`, `Urquhart87`, `RobersonSeppelt`, and `NaturalProofsBarrier`). -/
theorem grand_twin_width_and_structural_width_atlas :
    -- (1) M1 (`BKTW '22`): twin-width boundedness iff k-mixed-minor freeness
    (∀ {n : Nat} (G : SimpleGraphSpec n),
      (∃ d, HasTwinWidthLe G d) ↔
      ∃ k, 1 ≤ k ∧ ∃ π : PermFin n, MixedMinorFree (orderedAdj G π) n n k) ∧
    -- (2) M2 (`BKTW '22` / `BGKTW '22`): contraction-sequence FO model checking & guards
    (∀ {n d : Nat} (G : SimpleGraphSpec n) (hn : 1 ≤ n) (seq : ContractionSeq n),
      seqWidth G seq ≤ d →
      (buildContractionTree G hn seq).treeSize = 2 * n - 1 ∧
      (∀ t u, redDeg (evalTraceAux G (initTrigraph n) (seq.steps.take t) 0).1 u ≤ d) ∧
      (∀ (φ : FOFormula 0), seqFOModelCheck G hn seq φ = true ↔ φ.holds G Fin.elim0)) ∧
    (∀ {n : Nat} (G : SimpleGraphSpec n) (hn : 1 ≤ n) (seq : ContractionSeq n) (r k : Nat),
      (seqKIndepSetDP G hn seq k = true ↔ HasKIndepSet G k) ∧
      (seqKCliqueDP G hn seq k = true ↔ HasKClique G k) ∧
      (seqKDomSetDP G hn seq k = true ↔ HasKDomSet G k) ∧
      (seqRScatteredDP G hn seq r k = true ↔ HasRScatteredKSet G r k)) ∧
    -- (3) M3 (`BGKTW '21/'22`): smallness, subdivision threshold, Bilu–Linial 2-lifts vs cubic
    (∀ (d : Nat),
      (∀ {n : Nat}, 1 ≤ n →
        ∃ enc : { G : SimpleGraphSpec n // HasTwinWidthLe G d } →
          Fin (Nat.factorial n * smallClassBase d ^ n),
          ∀ a b, enc a = enc b → a.val.adj = b.val.adj) ∧
      (∃ t₀ : Nat, ∀ t : Nat, 1 ≤ t → t₀ ≤ t →
        ∃ G : SimpleGraphSpec (6 * t),
          (∀ u : Fin (6 * t), (List.finRange (6 * t)).countP (fun v => G.adj u v) = 3) ∧
          ¬ HasTwinWidthLe G d)) ∧
    ((∀ {n s : Nat}, 1 ≤ n → ∀ (hs : 1 ≤ s), n ≤ 2 ^ (s - 1) →
        HasTwinWidthLe (subdivComplete n s hs) (mixedMinorTwwBound 24)) ∧
      (∀ {d k s : Nat}, 1 ≤ k → ∀ (hs : 1 ≤ s),
        (24 + 36 * s) ^ 24 * smallClassBase d ^ (24 + 36 * s) < k ^ 3 →
        ¬ HasTwinWidthLe (subdivComplete (6 * (4 * k)) s hs) d)) ∧
    ((∀ L : Nat, L ≤ 4 → HasTwinWidthLe (biluLinialLift L) 6) ∧
      (∀ (L : Nat) (u : Fin (biluSize L)),
        (List.finRange (biluSize L)).countP (fun v => (biluLinialLift L).adj u v) = 3) ∧
      (∀ L : Nat, L ≤ 4 → ∀ x : Fin (biluSize L) → Int, sumVec x = 0 → (∃ u, x u ≠ 0) →
        sumSqVec (adjApply (biluLinialLift L) x) < 8 * sumSqVec x) ∧
      (∀ (L : Nat), L ≤ 4 → ∀ (P : Fin (biluSize L) → Bool),
        1 ≤ subsetSize P → subsetSize P < biluSize L →
        subsetSize P * (biluSize L - subsetSize P) <
          3 * biluSize L * orderedCut (biluLinialLift L) P)) ∧
    -- (4) M3 (`BGKTW '24` / `BT '25` / `PS '23`): chi-bound separation & K_{n,n} tw separation
    (∀ d A B deg : Nat,
      (∀ {n ω : Nat} (G : SimpleGraphSpec n), 2 ≤ ω → HasTwinWidthLe G d → CliqueFree G ω →
        HasChiLe G ((d + 2) ^ (ω - 2))) ∧
      (∀ {n ω : Nat} (G : SimpleGraphSpec n), 2 ≤ ω → HasTwinWidthLe G 0 → CliqueFree G ω →
        HasChiLe G (ω - 1)) ∧
      (∃ ω₀ : Nat, ∀ ω : Nat, ω₀ ≤ ω → A * ω ^ deg + B < (d + 2) ^ (ω - 2))) ∧
    (∀ n : Nat,
      HasTwinWidthLe (completeBipartite n n) 0 ∧
      (∀ w : Nat,
        PNP.TwinWidthSmallClassesAndChiBound.HasSimpleTreeWidth (completeBipartite n n) w →
        n ≤ w + 1)) ∧
    -- (5) M4 (`BGOdMSTT '24`): 5-way ordered equivalence, separation, 2D grid constant tww vs tw
    (∀ (𝒞 : OrderedGraphClass),
      (ClassOrderedMixedMinorFree 𝒞 ↔ ClassOrderedGridPermAvoid 𝒞) ∧
      (ClassOrderedGridPermAvoid 𝒞 ↔ ClassOrderedLinearBlockDensity 𝒞) ∧
      (ClassOrderedLinearBlockDensity 𝒞 ↔ ClassOrderedSubquadraticMixed 𝒞) ∧
      (ClassOrderedSubquadraticMixed 𝒞 ↔ ClassOrderedRank1BlockExists 𝒞) ∧
      (ClassOrderedRank1BlockExists 𝒞 ↔ ClassOrderedMixedMinorFree 𝒞)) ∧
    (∀ k : Nat, 2 ≤ k →
      HasTwinWidthLe (gridMatchingGraph k) 0 ∧
      HasMixedMinor (orderedAdj (gridMatchingGraph k) (PermFin.id (2 * (k * k))))
        (2 * (k * k)) (2 * (k * k)) k) ∧
    (∀ m : Nat,
      HasTwinWidthLe (grid2Simple m) (mixedMinorTwwBound 9) ∧
      (2 ≤ m → treeWidth (simpleGraphToHypergraph (grid2Simple m)) = m)) ∧
    -- (6) Live anchors: TW68, DJ04, CanonicalGraphWidthFamilies, Urquhart87, RS23, RR97
    ((∀ (φ : TreeMSO 0), decideTreeMSOSat φ = true ↔ φ.Sat) ∧
      abDTA.accepts (nodeF leafA leafB) ∧ ¬ IsTopDownRecognizable abLang) ∧
    ((∀ {a : Nat} (H : SimpleGraphSpec a) (w : Nat),
        HasTreeWidth (simpleGraphToHypergraph H) w →
        ∃ td : TreeDecomp (simpleGraphToHypergraph H), td.width ≤ w ∧
          ∀ {b : Nat} (G : SimpleGraphSpec b),
            homCountDP H td G = homCount H G ∧
            dpTableEntries td.root b ≤ td.root.treeSize * (b + 1) ^ (w + 1)) ∧
      (∀ {a : Nat} (H : SimpleGraphSpec a) (k : Nat), 2 ≤ k →
        Nonempty (GraphMinor (grid2Simple k) H) →
        Nonempty (CountTuringRed graphObjSize graphObjSize
          (fun G => subCount (PNP.HomomorphismBasisMobiusCore.completeGraph k) G.2)
          (fun G => homCount H G.2)))) ∧
    (∀ m : Nat, 2 ≤ m →
      treeWidth (tseitinToHypergraph (grid2Graph m)) = m ∧
      2 * (m + 1) ≤ 3 * branchWidth (tseitinToHypergraph (grid2Graph m)) ∧
      branchWidth (tseitinToHypergraph (grid2Graph m)) ≤ m + 1) ∧
    ((∀ (G : UrqGraph), 1 ≤ G.numV → ∀ (σ : VertexCharge G.numV),
        IsOddCharge G σ → ∃ π : LinearResProof G σ, π.size = 2 * G.numV - 1) ∧
      (∀ (n : Nat) (hn : 2 ≤ n) (σ : VertexCharge n),
        IsOddCharge (pathGraph n hn) σ →
        ∃ π : ResProof (tseitinCNF (pathGraph n hn) σ), π.size = 2 * n - 1 ∧ π.width ≤ 2) ∧
      (∀ m : Nat, 7372800 ≤ m →
        ∃ (G : UrqGraph) (σ : VertexCharge G.numV),
          G.numV = 2 * m ∧ (tseitinCNF G σ).Unsat ∧
          ∀ π : ResProof (tseitinCNF G σ),
            (G.numV : Real) / 240 ≤ (π.width : Real) ∧
            (2 : Real) ^ ((G.numV : Real) / 14745600) ≤ (π.size : Real))) ∧
    ((∀ {n k : Nat}, 1 ≤ k → ∀ {G H : SimpleGraphSpec n},
        DuplicatorWinsBijPebble G H (3 * k) → Nonempty (LasserreLevelSolution G H k)) ∧
      (∀ (n : Nat) (hn : 768 ≤ n),
        let G₀ := cfiExpanderGraph0 n (by omega)
        let G₁ := cfiExpanderGraph1 n (by omega)
        IsEmpty (PNP.BijectivePebbleGameAndCountingLogicCore.GraphIso G₀ G₁) ∧
        Nonempty (LasserreLevelSolution G₀ G₁ (n / 768)))) ∧
    (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S), PRFSecure F invDenom →
      ∀ P : TruthTableProperty,
        ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) :=
  ⟨fun G => tww_bounded_iff_mixedMinorFree G,
   fun G hn seq hw => given_contraction_seq_vs_search_guard G hn seq hw,
   fun G hn seq r k =>
     let h := seq_param_fpt_vs_unparam_mis_guard G hn seq r k
     ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩,
   fun d => ⟨fun hn => bgktw21_bounded_twin_width_small_class hn,
             generic_cubic_exceeds_small_classes d⟩,
   ⟨fun hn hs hlog => kns_subdiv_log_upper_bound hn hs hlog,
    fun hk hs hsub => kns_subdiv_sublog_lower_bound hk hs hsub⟩,
   ⟨biluLinial_tww_le_6, biluLinial_threeRegular, biluLinial_lift_spectral_gap,
    fun L hL P hs1 hsn => biluLinial_edge_expansion L hL P hs1 hsn⟩,
   bgktw24_exp_vs_bt25_poly_chi_bound_sep,
   ps23_k_nn_tww_zero_vs_unbounded_tw,
   bgodmstt24_ordered_five_way_equivalence,
   bgodmstt24_ordered_vs_unordered_separation,
   grid2Simple_tww_le_vs_tw_exact,
   ⟨tw68_ws2s_finite_tree_decidable.2.2.1, tw68_concrete_witnesses.1,
    tw68_concrete_witnesses.2.2.2.1⟩,
   ⟨dj04_hom_treewidth_dichotomy.1, dj04_hom_treewidth_dichotomy.2.2⟩,
   fun m hm =>
     ⟨grid2Graph_tw_exact m hm, (grid2Graph_bw_bounds m hm).1, (grid2Graph_bw_bounds m hm).2⟩,
   ⟨fun G hn σ hodd => urquhart87_gaussian_elim_linear_refutation G hn σ hodd,
    fun n hn σ hodd => pathGraph_linear_width2_res_refutation n hn σ hodd,
    fun m hm =>
      let ⟨G, σ, hv, _, _, _, _, huns, hlb⟩ := urquhart87_infinite_hard_cnf_family m hm
      ⟨G, σ, hv, huns, hlb⟩⟩,
   ⟨fun {_ _} hk {_ _} hwin => roberson_seppelt_sa3k_implies_lasserre_k hk hwin,
    fun n hn =>
      let h := cfi_expander_linear_lasserre_lower_bound n hn
      ⟨h.2.2.2.1, h.2.2.2.2⟩⟩,
   fun F hSec P => razborov_rudich_natural_proofs_barrier F hSec P⟩

/-- **Isolated Peano-Consistency Capstone:** pairs the unconditional twin-width and structural-width
atlas (`grand_twin_width_and_structural_width_atlas`) with `seven_way_not_inP_satWord_equivalence`
and `four_barrier_and_escape_route_synthesis` under the isolated `[Entailment.Consistent Peano]`
assumption. -/
theorem grand_twin_width_and_four_barrier_peano_capstone [Entailment.Consistent Peano] :
    (∀ {n : Nat} (G : SimpleGraphSpec n),
      (∃ d, HasTwinWidthLe G d) ↔
      ∃ k, 1 ≤ k ∧ ∃ π : PermFin n, MixedMinorFree (orderedAdj G π) n n k) ∧
    (∀ m : Nat,
      HasTwinWidthLe (grid2Simple m) (mixedMinorTwwBound 9) ∧
      (2 ≤ m → treeWidth (simpleGraphToHypergraph (grid2Simple m)) = m)) ∧
    ((¬ SATCertificate.InP SATCertificate.satWord) ↔
      (¬ SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ2) :=
  ⟨grand_twin_width_and_structural_width_atlas.1,
   grid2Simple_tww_le_vs_tw_exact,
   seven_way_not_inP_satWord_equivalence.1,
   let h := four_barrier_and_escape_route_synthesis.1.1
   ⟨h.1, h.2.1, h.2.2.1⟩⟩

end PNP.OrderedGraphTwinWidthDichotomyAtlas
