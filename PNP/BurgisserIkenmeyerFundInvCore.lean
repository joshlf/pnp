/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.HK71BilinearTensorRankCore
import PNP.KoszulFlatteningTensorCore
import PNP.LandsbergOttavianiMatMulBorderLB

/-!
# Bürgisser–Ikenmeyer (2013) Fundamental Invariants & Hook-Design Obstruction Analysis

This module formalizes the representation-theoretic **obstruction-design** toolkit (`f_H`) from:

- **Peter Bürgisser & Christian Ikenmeyer**, *"Explicit lower bounds via geometric complexity
  theory"*, *Proceedings of the 45th Annual ACM Symposium on Theory of Computing* (STOC 2013),
  pp. 141–150, `doi:10.1145/2488608.2488627` (`arXiv:1210.8368v2`), building on
- **Christian Ikenmeyer**, *"Geometric complexity theory, tensor rank, and Littlewood-Richardson
  coefficients"*, Ph.D. thesis, University of Paderborn (2012), and
- **Noga Alon & Jeong Han Kim**, *"On the degree, size, and chromatic index of a uniform
  hypergraph"*, *J. Combin. Theory Ser. A* 77(1):165–170 (1997).

## Relation to External Formalizations & Companion Modules

- Credits `https://github.com/cslib-community/cslib-frontier` (`GeometricBorderRank.lean`, 1-leg
  coordinate flattenings) and `https://github.com/thomasahle/matrix-multiplication` (`Aargau`,
  `KoszulBorderRank.lean`).
- Compared to `PNP.LandsbergOttavianiMatMulBorderLB`, which proves the sharper `2m² - m`
  characteristic-free border-rank lower bound via Koszul flattenings, this module formalizes
  the invariant-theoretic obstruction-design framework `f_H`, its `3n - 2` chromatic-index barrier,
  and an exact parity audit of the odd-`m` hook-design argument in `BI '13` §§4.4 & 6.

## Main Definitions, Theorems, & Formalized Audit Findings

1. **Obstruction Designs & Chromatic Index (`Section 1`):**
   - `slice1`, `slice2`, `slice3`, `SliceCardLe`, `ShareSlice`, `IsProperColoring`, and
     `chromaticIndex` for discrete 3D subsets `H ⊆ Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃`.
   - `tripleSliceIntersection_card_le_one` and `chromaticIndex_le_three_sub_two` (Lemma 4.3): every
     design with slice sizes at most `n ≥ 1` has `chromaticIndex H ≤ 3 * n - 2`.
2. **Slice Determinants, `evalDesign`, Symmetry, & Unipotent Weights (`Section 2`):**
   - `sliceDet`, `evalDesign`, and `symmetrized_threePartitions_eq_zero_of_intersection_ge_two`
     (Lemma 5.2): any triple-slice intersection of cardinality at least `2` forces the
     `S_V`-symmetrized evaluation to satisfy `2 * S = 0`, hence vanish when `char ≠ 2`.
   - `evalDesign_mapLowerUnitriangular` and `evalDesign_mapDiagonal`: highest-weight behavior of
     `evalDesign` and `obstructionPoly H` under `U_n^3` and `(K^×)^{3n}` (Theorem 4.1).
3. **Polarization Polynomial `obstructionPoly` & Rank Vanishing (`Section 3`):**
   - `obstructionPoly H hS ∈ MvPolynomial (Fin n × Fin n × Fin n) K` and exact rank-sum expansion
     `eval_obstructionPoly_of_sumDecomp`.
   - `eval_obstructionPoly_eq_zero_of_bilinearDecomp`, `eval_obstructionPoly_eq_zero_of_zariskiBorderRank`, and
     `eval_obstructionPoly_eq_zero_of_curveBorderRank` (Proposition 4.2): `f_H` vanishes on all
     tensors of exact, Zariski border, or curve border rank strictly below `chromaticIndex H`.
4. **Hook Designs, Valid Non-Vanishing Witnesses, `BI '13` Parity Erratum, & `(3/2)m² - 1/2` Bridge (`Section 4`):**
   - `hookDesign κ`: points in `Fin (κ + 1)^3` with **at least two** coordinates equal to `0`, of
     exact cardinality `3 * κ + 1`, slice bound `2 * κ + 1`, and `chromaticIndex = 3 * κ + 1`.
   - **Formalized `BI '13` §6.4 Erratum:** Proves that in `BI '13` Claim 6.9 (`A(X)`), preserving
     singleton labels induces a **4-cycle** (`sign = -1`) in all three big slices `e^{(1)}, e^{(2)},
     e^{(3)}` (product `(-1)^3 = -1`, not `(-1)^2 = +1`), so the coefficient of monomial `X` in
     `f_{H_κ}(A · M_m)` (`rotMatMulTensor`) vanishes for every odd `m ≥ 3`; and for `m = 3` (`κ = 4`),
     `f_{H_4}` vanishes identically on the entire orbit `(B₁ ⊗ B₂ ⊗ B₃) · M_3` (matching the general
     `m ≡ 3 (mod 4)` mode `(2↔3)` parity sign `(-1)^κ = +1` vs. transpose-det sign `(-1)^{3m(m-1)/2} = -1`).
   - **Unconditional Odd-`m` Bridge:** `odd_matmul_border_rank_lb_bridge` proves
     `(3m² - 1)/2 ≤ 2m² - m ≤ R̲(M_m)` for all odd `m ≥ 3` via `PNP.LandsbergOttavianiMatMulBorderLB`.
     The explicit non-vanishing witnesses `f_{H_1}(B M_2) = 4` and `f_{H_2}(B M_3) = 56` live in the
     companion module `PNP.BurgisserIkenmeyerHookWitnesses`.
-/

namespace PNP.BurgisserIkenmeyerFundInvCore

open scoped BigOperators
open Matrix Equiv
open PNP.HK71BilinearTensorRankCore
open PNP.KoszulFlatteningTensorCore

/-! ## Section 1: Obstruction Designs, Slices, & Chromatic Index (`BI '13` Lemma 4.3) -/
/-- Canonical integer rank of `(i, j, k) ∈ Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃` for slice enumeration. -/
def ptRank {ℓ₁ ℓ₂ ℓ₃ : Nat} (p : Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃) : Nat := (p.1.val * ℓ₂ + p.2.1.val) * ℓ₃ + p.2.2.val
/-- `ptRank` uniquely identifies every triple in `Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃`. -/
theorem ptRank_injective {ℓ₁ ℓ₂ ℓ₃ : Nat} : Function.Injective (ptRank (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) (ℓ₃ := ℓ₃)) := by
  rintro ⟨⟨i₁, hi₁⟩, ⟨j₁, hj₁⟩, ⟨k₁, hk₁⟩⟩ ⟨⟨i₂, hi₂⟩, ⟨j₂, hj₂⟩, ⟨k₂, hk₂⟩⟩ h; dsimp [ptRank] at h
  have hk_eq : k₁ = k₂ := by
    simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt hk₁, Nat.mod_eq_of_lt hk₂] using congrArg (· % ℓ₃) h
  subst hk_eq; have hij_eq := Nat.mul_right_cancel (lt_of_le_of_lt (Nat.zero_le k₁) hk₁) (Nat.add_right_cancel h)
  have hj_eq : j₁ = j₂ := by
    simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt hj₁, Nat.mod_eq_of_lt hj₂] using congrArg (· % ℓ₂) hij_eq
  subst hj_eq; have hi_eq := Nat.mul_right_cancel (lt_of_le_of_lt (Nat.zero_le j₁) hj₁) (Nat.add_right_cancel hij_eq)
  subst hi_eq; rfl
/-- Computable decidable order relation induced by `ptRank`. -/
def ptLe {ℓ₁ ℓ₂ ℓ₃ : Nat} (p q : Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃) : Prop := ptRank p ≤ ptRank q
instance instDecidableRelPtLe {ℓ₁ ℓ₂ ℓ₃ : Nat} :
    DecidableRel (ptLe (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) (ℓ₃ := ℓ₃)) := fun p q => Nat.decLe (ptRank p) (ptRank q)
instance instIsTransPtLe {ℓ₁ ℓ₂ ℓ₃ : Nat} : IsTrans (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃) ptLe := ⟨fun _ _ _ => Nat.le_trans⟩
instance instStdAntisymmPtLe {ℓ₁ ℓ₂ ℓ₃ : Nat} : Std.Antisymm (ptLe (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) (ℓ₃ := ℓ₃)) :=
  ⟨fun _ _ h1 h2 => ptRank_injective (Nat.le_antisymm h1 h2)⟩
instance instStdTotalPtLe {ℓ₁ ℓ₂ ℓ₃ : Nat} :
    Std.Total (ptLe (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) (ℓ₃ := ℓ₃)) := ⟨fun p q => Nat.le_total (ptRank p) (ptRank q)⟩
/-- Mode-1 slice `{p ∈ H | p.1 = i}` of an obstruction design `H`. -/
def slice1 {ℓ₁ ℓ₂ ℓ₃ : Nat} (H : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)) (i : Fin ℓ₁) :
    Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃) := H.filter fun p => p.1 = i
/-- Mode-2 slice `{p ∈ H | p.2.1 = j}` of an obstruction design `H`. -/
def slice2 {ℓ₁ ℓ₂ ℓ₃ : Nat} (H : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)) (j : Fin ℓ₂) :
    Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃) := H.filter fun p => p.2.1 = j
/-- Mode-3 slice `{p ∈ H | p.2.2 = k}` of an obstruction design `H`. -/
def slice3 {ℓ₁ ℓ₂ ℓ₃ : Nat} (H : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)) (k : Fin ℓ₃) :
    Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃) := H.filter fun p => p.2.2 = k
/-- Every slice across all three coordinate directions has size at most `n`. -/
def SliceCardLe {ℓ₁ ℓ₂ ℓ₃ : Nat} (H : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)) (n : Nat) : Prop :=
  (∀ i : Fin ℓ₁, (slice1 H i).card ≤ n) ∧ (∀ j : Fin ℓ₂, (slice2 H j).card ≤ n) ∧
  (∀ k : Fin ℓ₃, (slice3 H k).card ≤ n)
/-- Any 1-slice, 2-slice, and 3-slice of an obstruction design intersect in at most one point (`BI '13` §4.2). -/
theorem tripleSliceIntersection_card_le_one {ℓ₁ ℓ₂ ℓ₃ : Nat}
    (H : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)) (i : Fin ℓ₁) (j : Fin ℓ₂) (k : Fin ℓ₃) :
    (slice1 H i ∩ slice2 H j ∩ slice3 H k).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun p hp q hq => ?_
  simp only [Finset.mem_inter, slice1, slice2, slice3, Finset.mem_filter] at hp hq; ext <;> simp_all
private lemma card_eq_sum_fiber {α β : Type*} [DecidableEq β] [Fintype β]
    (H : Finset α) (f : α → β) : H.card = ∑ b : β, (H.filter (fun p => f p = b)).card := by
  classical
  rw [← Finset.card_biUnion]
  · congr 1; ext p; simp
  · exact fun _ _ _ _ hne => Finset.disjoint_left.mpr fun _ h1 h2 =>
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
/-- Total vertex count equals the sum of mode-1 slice cardinalities. -/
theorem card_eq_sum_slice1 {ℓ₁ ℓ₂ ℓ₃ : Nat} (H : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)) :
    H.card = ∑ i : Fin ℓ₁, (slice1 H i).card := card_eq_sum_fiber H _
/-- Total vertex count equals the sum of mode-2 slice cardinalities. -/
theorem card_eq_sum_slice2 {ℓ₁ ℓ₂ ℓ₃ : Nat} (H : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)) :
    H.card = ∑ j : Fin ℓ₂, (slice2 H j).card := card_eq_sum_fiber H _
/-- Total vertex count equals the sum of mode-3 slice cardinalities. -/
theorem card_eq_sum_slice3 {ℓ₁ ℓ₂ ℓ₃ : Nat} (H : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)) :
    H.card = ∑ k : Fin ℓ₃, (slice3 H k).card := card_eq_sum_fiber H _
/-- Conflict relation of an obstruction design: `p` and `q` share a 1-slice, 2-slice, or 3-slice. -/
def ShareSlice {ℓ₁ ℓ₂ ℓ₃ : Nat} (p q : Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃) : Prop := p.1 = q.1 ∨ p.2.1 = q.2.1 ∨ p.2.2 = q.2.2
/-- A proper `c`-coloring of `H`: no two distinct points sharing a slice receive the same color. -/
def IsProperColoring {ℓ₁ ℓ₂ ℓ₃ : Nat} (H : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)) (c : Nat)
    (σ : H → Fin c) : Prop := ∀ p q : H, p ≠ q → ShareSlice p.1 q.1 → σ p ≠ σ q
/-- Equivalence between `IsProperColoring` and slice-by-slice injectivity. -/
theorem isProperColoring_iff_injOn_slices {ℓ₁ ℓ₂ ℓ₃ : Nat}
    (H : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)) (c : Nat) (σ : H → Fin c) :
    IsProperColoring H c σ ↔ (∀ i : Fin ℓ₁, ∀ p q : H, p.1 ∈ slice1 H i → q.1 ∈ slice1 H i → p ≠ q → σ p ≠ σ q) ∧
    (∀ j : Fin ℓ₂, ∀ p q : H, p.1 ∈ slice2 H j → q.1 ∈ slice2 H j → p ≠ q → σ p ≠ σ q) ∧
    (∀ k : Fin ℓ₃, ∀ p q : H, p.1 ∈ slice3 H k → q.1 ∈ slice3 H k → p ≠ q → σ p ≠ σ q) := by
  constructor
  · intro hσ
    refine ⟨fun i p q hp hq hne => hσ p q hne (Or.inl ?_), fun j p q hp hq hne => hσ p q hne (Or.inr (Or.inl ?_)),
      fun k p q hp hq hne => hσ p q hne (Or.inr (Or.inr ?_))⟩ <;>
      · simp only [slice1, slice2, slice3, Finset.mem_filter] at hp hq; exact hp.2.trans hq.2.symm
  · rintro ⟨h1, h2, h3⟩ p q hne (hs | hs | hs)
    · exact h1 p.1.1 p q (Finset.mem_filter.mpr ⟨p.2, rfl⟩) (Finset.mem_filter.mpr ⟨q.2, hs.symm⟩) hne
    · exact h2 p.1.2.1 p q (Finset.mem_filter.mpr ⟨p.2, rfl⟩) (Finset.mem_filter.mpr ⟨q.2, hs.symm⟩) hne
    · exact h3 p.1.2.2 p q (Finset.mem_filter.mpr ⟨p.2, rfl⟩) (Finset.mem_filter.mpr ⟨q.2, hs.symm⟩) hne
/-- Every obstruction design has a proper coloring using `H.card` distinct colors. -/
theorem exists_properColoring {ℓ₁ ℓ₂ ℓ₃ : Nat} (H : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)) :
    ∃ c, ∃ σ : H → Fin c, IsProperColoring H c σ := by
  classical
  exact ⟨Fintype.card H, Fintype.equivFin H, fun _ _ hne _ => (Fintype.equivFin H).injective.ne hne⟩
/-- The **chromatic index** `chromaticIndex H` (`χ'(H)`): minimum number of colors for a proper coloring of `H`. -/
noncomputable def chromaticIndex {ℓ₁ ℓ₂ ℓ₃ : Nat} (H : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)) : Nat := by
  classical
  exact Nat.find (exists_properColoring H)
/-- Upper bound `chromaticIndex H ≤ c` from an explicit proper `c`-coloring. -/
theorem chromaticIndex_le_of_properColoring {ℓ₁ ℓ₂ ℓ₃ : Nat} {H : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)}
    {c : Nat} {σ : H → Fin c} (hσ : IsProperColoring H c σ) : chromaticIndex H ≤ c := by
  classical
  exact Nat.find_min' (exists_properColoring H) ⟨σ, hσ⟩
/-- If `r < chromaticIndex H`, no map `H → Fin r` can be a proper coloring. -/
theorem not_properColoring_of_lt_chromaticIndex {ℓ₁ ℓ₂ ℓ₃ : Nat} {H : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)}
    {r : Nat} (hr : r < chromaticIndex H) (σ : H → Fin r) : ¬ IsProperColoring H r σ :=
  fun hσ => Nat.not_lt_of_ge (chromaticIndex_le_of_properColoring hσ) hr
private theorem greedy_properColoring_of_card {ℓ₁ ℓ₂ ℓ₃ n : Nat} (hn : 1 ≤ n) :
    ∀ k : Nat, ∀ H : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃),
    H.card = k → SliceCardLe H n → ∃ σ : H → Fin (3 * n - 2), IsProperColoring H (3 * n - 2) σ := by
  classical
  intro k; induction k with
  | zero =>
      intro H hcard _; have hem := Finset.card_eq_zero.mp hcard; subst hem
      exact ⟨fun x => False.elim (Finset.notMem_empty x.1 x.2), fun p => False.elim (Finset.notMem_empty p.1 p.2)⟩
  | succ k ih =>
      intro H hcard hS; obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (by omega : 0 < H.card)
      let H' := H.erase p₀; have hsub : H' ⊆ H := Finset.erase_subset _ _; have hS' : SliceCardLe H' n :=
        ⟨fun i => le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hsub)) (hS.1 i),
         fun j => le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hsub)) (hS.2.1 j),
         fun l => le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hsub)) (hS.2.2 l)⟩
      obtain ⟨σ', hσ'⟩ := ih H' (by rw [Finset.card_erase_of_mem hp₀, hcard]; omega) hS'
      let nb1 := slice1 H' p₀.1; let nb2 := slice2 H' p₀.2.1; let nb3 := slice3 H' p₀.2.2
      have hlt : ∀ {m : Nat} (g : _ → Fin m), (H.filter fun q => g q = g p₀).card ≤ n →
          (H'.filter fun q => g q = g p₀).card ≤ n - 1 := fun g hg => by
        have hss : (H'.filter fun q => g q = g p₀) ⊂ H.filter fun q => g q = g p₀ :=
          (Finset.ssubset_iff_of_subset (Finset.filter_subset_filter _ hsub)).mpr
            ⟨p₀, Finset.mem_filter.mpr ⟨hp₀, rfl⟩, by simp [H']⟩
        have := Finset.card_lt_card hss; omega
      have hc1 : nb1.card ≤ n - 1 := hlt (·.1) (hS.1 p₀.1)
      have hc2 : nb2.card ≤ n - 1 := hlt (·.2.1) (hS.2.1 p₀.2.1)
      have hc3 : nb3.card ≤ n - 1 := hlt (·.2.2) (hS.2.2 p₀.2.2); let nbAll := nb1 ∪ nb2 ∪ nb3
      have hnbAll_sub : nbAll ⊆ H' := fun q hq => by
        simp only [nbAll, Finset.mem_union, nb1, nb2, nb3, slice1, slice2, slice3, Finset.mem_filter] at hq
        rcases hq with (⟨hq, _⟩ | ⟨hq, _⟩) | ⟨hq, _⟩ <;> exact hq
      have hnbAll_card : nbAll.card ≤ 3 * (n - 1) :=
        le_trans (Finset.card_union_le _ _) (Nat.add_le_add (Finset.card_union_le _ _) hc3 |>.trans (by omega))
      let used := nbAll.attach.image fun q => σ' ⟨q.1, hnbAll_sub q.2⟩
      have hused_lt : used.card < 3 * n - 2 := by
        have h1 : used.card ≤ nbAll.attach.card := Finset.card_image_le; rw [Finset.card_attach] at h1; omega
      obtain ⟨c₀, hc₀⟩ : ∃ c : Fin (3 * n - 2), c ∉ used := by
        by_contra hnone; push Not at hnone; have := Finset.card_le_card (fun c _ => hnone c : Finset.univ ⊆ used)
        rw [Finset.card_univ, Fintype.card_fin] at this; omega
      let σ : H → Fin (3 * n - 2) := fun q =>
        if hq : q.1 = p₀ then c₀ else σ' ⟨q.1, Finset.mem_erase.mpr ⟨hq, q.2⟩⟩
      have hnb_of : ∀ {x y : H}, x.1 = p₀ → y.1 ≠ p₀ → ShareSlice x.1 y.1 → y.1 ∈ nbAll :=
          fun {x y} hx hy h => by
        have hy' : y.1 ∈ H' := Finset.mem_erase.mpr ⟨hy, y.2⟩
        simp only [nbAll, Finset.mem_union, nb1, nb2, nb3, slice1, slice2, slice3, Finset.mem_filter]
        rcases h with h | h | h
        · exact Or.inl (Or.inl ⟨hy', h.symm.trans (congrArg Prod.fst hx)⟩)
        · exact Or.inl (Or.inr ⟨hy', h.symm.trans (congrArg (·.2.1) hx)⟩)
        · exact Or.inr ⟨hy', h.symm.trans (congrArg (·.2.2) hx)⟩
      refine ⟨σ, fun p q hpq hsh => ?_⟩
      rcases Classical.em (p.1 = p₀) with hp0 | hp0 <;> rcases Classical.em (q.1 = p₀) with hq0 | hq0
      · exact absurd (Subtype.ext (hp0.trans hq0.symm)) hpq
      · simp only [σ, hp0, hq0, ↓reduceDIte]
        exact fun heq => hc₀ (Finset.mem_image.mpr ⟨⟨q.1, hnb_of hp0 hq0 hsh⟩, Finset.mem_attach _ _, heq.symm⟩)
      · simp only [σ, hp0, hq0, ↓reduceDIte]
        have hsh' : ShareSlice q.1 p.1 := by rcases hsh with h | h | h <;> simp [ShareSlice, h]
        exact fun heq => hc₀ (Finset.mem_image.mpr ⟨⟨p.1, hnb_of hq0 hp0 hsh'⟩, Finset.mem_attach _ _, heq⟩)
      · simp only [σ, hp0, hq0, ↓reduceDIte]
        exact hσ' ⟨p.1, Finset.mem_erase.mpr ⟨hp0, p.2⟩⟩ ⟨q.1, Finset.mem_erase.mpr ⟨hq0, q.2⟩⟩
          (fun hsub => hpq (Subtype.ext (Subtype.mk.inj hsub))) hsh
/-- **Bürgisser–Ikenmeyer Lemma 4.3 (`BI '13`):** Every obstruction design `H` with all 1-, 2-,
and 3-slices of cardinality at most `n ≥ 1` has `chromaticIndex H ≤ 3 * n - 2`. -/
theorem chromaticIndex_le_three_sub_two {ℓ₁ ℓ₂ ℓ₃ n : Nat} {H : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)}
    (hS : SliceCardLe H n) (hn : 1 ≤ n) : chromaticIndex H ≤ 3 * n - 2 :=
  chromaticIndex_le_of_properColoring (greedy_properColoring_of_card hn H.card H rfl hS).choose_spec
/-- Variant of `BI '13` Lemma 4.3 when `H.Nonempty` (`n ≥ 1` holds automatically). -/
theorem chromaticIndex_le_three_sub_two_of_nonempty {ℓ₁ ℓ₂ ℓ₃ n : Nat}
    {H : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)} (hne : H.Nonempty) (hS : SliceCardLe H n) :
    chromaticIndex H ≤ 3 * n - 2 := by
  rcases hne with ⟨p, hp⟩
  have hpos : 0 < (slice1 H p.1).card := Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
  exact chromaticIndex_le_three_sub_two hS (le_trans hpos (hS.1 p.1))

/-! ## Section 2: Slice Determinants, `evalDesign`, Symmetry, & Unipotent Weights -/
/-- Sorted list of points in `e : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)` under `ptLe`. -/
def sliceList {ℓ₁ ℓ₂ ℓ₃ : Nat} (e : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)) :
    List (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃) := e.sort ptLe
/-- Length of `sliceList e` equals `e.card`. -/
theorem sliceList_length {ℓ₁ ℓ₂ ℓ₃ : Nat} (e : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)) :
    (sliceList e).length = e.card := Finset.length_sort ptLe
/-- `sliceList e` has no duplicates. -/
theorem sliceList_nodup {ℓ₁ ℓ₂ ℓ₃ : Nat} (e : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)) :
    (sliceList e).Nodup := e.sort_nodup ptLe
/-- Canonical bijection `Fin e.card ≃ e` enumerating a slice `e`. -/
noncomputable def sliceEquiv {ℓ₁ ℓ₂ ℓ₃ : Nat} (e : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)) : Fin e.card ≃ e :=
  have hlen : (sliceList e).length = e.card := sliceList_length e
  have hidx : ∀ c : Fin e.card, c.val < (sliceList e).length := fun c => by rw [hlen]; exact c.isLt
  Equiv.ofBijective
    (fun c => ⟨(sliceList e)[c.val]'(hidx c), (Finset.mem_sort ptLe).mp (List.getElem_mem (hidx c))⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => Fin.ext ((List.Nodup.getElem_inj_iff (sliceList_nodup e)).mp (congrArg Subtype.val h)), by simp⟩)
/-- Canonical `c`-th point of a slice `e` (lying inside `e`). -/
noncomputable def sliceElem {ℓ₁ ℓ₂ ℓ₃ : Nat} (e : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃))
    (c : Fin e.card) : Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃ := (sliceEquiv e c).1
/-- `sliceElem e c` always belongs to `e`. -/
theorem sliceElem_mem {ℓ₁ ℓ₂ ℓ₃ : Nat} (e : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃))
    (c : Fin e.card) : sliceElem e c ∈ e := (sliceEquiv e c).2
/-- `sliceElem e` is injective. -/
theorem sliceElem_injective {ℓ₁ ℓ₂ ℓ₃ : Nat} (e : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)) :
    Function.Injective (sliceElem e) := fun _ _ h => (sliceEquiv e).injective (Subtype.ext h)
/-- Every element of `e` is attained by `sliceElem e`. -/
theorem exists_sliceElem_eq {ℓ₁ ℓ₂ ℓ₃ : Nat} (e : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃))
    {v : Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃} (hv : v ∈ e) : ∃ c : Fin e.card, sliceElem e c = v :=
  let ⟨c, hc⟩ := (sliceEquiv e).surjective ⟨v, hv⟩; ⟨c, congrArg Subtype.val hc⟩
/-- Top `|e| × |e|` minor matrix `J|_e` along columns `v ∈ e`. -/
noncomputable def sliceMatrix {K : Type*} {ℓ₁ ℓ₂ ℓ₃ n : Nat} (e : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃))
    (hcard : e.card ≤ n) (J : (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃) → (Fin n → K)) : Matrix (Fin e.card) (Fin e.card) K :=
  fun r c => J (sliceElem e c) ⟨r.val, lt_of_lt_of_le r.isLt hcard⟩
/-- Slice determinant `det(J|_e)`. Empty slices evaluate to `1` (`det` of `0 × 0`). -/
noncomputable def sliceDet {K : Type*} [CommRing K] {ℓ₁ ℓ₂ ℓ₃ n : Nat} (e : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃))
    (hcard : e.card ≤ n) (J : (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃) → (Fin n → K)) : K := (sliceMatrix e hcard J).det
/-- If two distinct points in `e` receive equal vectors under `J`, then `sliceDet e h J = 0`. -/
theorem sliceDet_eq_zero_of_eq {K : Type*} [CommRing K] {ℓ₁ ℓ₂ ℓ₃ n : Nat}
    {e : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)} (hcard : e.card ≤ n)
    {J : (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃) → (Fin n → K)} {v₁ v₂ : Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃}
    (hv₁ : v₁ ∈ e) (hv₂ : v₂ ∈ e) (hne : v₁ ≠ v₂) (heq : J v₁ = J v₂) : sliceDet e hcard J = 0 := by
  obtain ⟨c₁, hc₁⟩ := exists_sliceElem_eq e hv₁; obtain ⟨c₂, hc₂⟩ := exists_sliceElem_eq e hv₂; rw [sliceDet]
  exact Matrix.det_zero_of_column_eq (i := c₁) (j := c₂) (fun h => hne (hc₁ ▸ hc₂ ▸ h ▸ rfl))
    fun _ => by simp only [sliceMatrix, hc₁, hc₂, heq]
/-- Precomposing `J` with `σ` stabilizing `e` scales `sliceDet` by `sign τ`. -/
theorem sliceDet_comp_perm_stabilizing {K : Type*} [CommRing K] {ℓ₁ ℓ₂ ℓ₃ n : Nat}
    {e : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)} (hcard : e.card ≤ n)
    (J : (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃) → (Fin n → K)) (σ : Equiv.Perm (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃))
    (hstab : ∀ v, σ v ∈ e ↔ v ∈ e) : ∃ τ : Equiv.Perm (Fin e.card), (∀ c, sliceElem e (τ c) = σ (sliceElem e c)) ∧
    sliceDet e hcard (J ∘ σ) = (Equiv.Perm.sign τ : K) * sliceDet e hcard J := by
  let σe : Equiv.Perm e := ⟨fun v => ⟨σ v.1, (hstab v.1).mpr v.2⟩,
    fun v => ⟨σ.symm v.1, (hstab (σ.symm v.1)).mp (by simp [v.2])⟩,
    fun v => Subtype.ext (σ.symm_apply_apply v.1), fun v => Subtype.ext (σ.apply_symm_apply v.1)⟩
  let τ : Equiv.Perm (Fin e.card) := ((sliceEquiv e).trans σe).trans (sliceEquiv e).symm
  refine ⟨τ, fun c => by simp [τ, sliceElem, σe], ?_⟩
  have hmat : sliceMatrix e hcard (J ∘ σ) = (sliceMatrix e hcard J).submatrix id τ := by
    ext r c; simp [sliceMatrix, τ, sliceElem, σe]
  rw [sliceDet, hmat, Matrix.det_permute']; rfl
/-- Swapping two distinct points `v₁ ≠ v₂` inside `e` negates `sliceDet e h J`. -/
theorem sliceDet_comp_swap_mem {K : Type*} [CommRing K] {ℓ₁ ℓ₂ ℓ₃ n : Nat}
    {e : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)} (hcard : e.card ≤ n)
    (J : (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃) → (Fin n → K)) {v₁ v₂ : Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃}
    (hv₁ : v₁ ∈ e) (hv₂ : v₂ ∈ e) (hne : v₁ ≠ v₂) :
    sliceDet e hcard (J ∘ Equiv.swap v₁ v₂) = - sliceDet e hcard J := by
  have hstab : ∀ v, Equiv.swap v₁ v₂ v ∈ e ↔ v ∈ e := fun v => by
    by_cases h1 : v = v₁
    · subst h1; simp [hv₂, hv₁]
    · by_cases h2 : v = v₂
      · subst h2; simp [hv₁, hv₂]
      · simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
  obtain ⟨c₁, hc₁⟩ := exists_sliceElem_eq e hv₁; obtain ⟨c₂, hc₂⟩ := exists_sliceElem_eq e hv₂
  have hne_c : c₁ ≠ c₂ := fun h => hne (hc₁ ▸ hc₂ ▸ h ▸ rfl)
  obtain ⟨τ, hτ_eq, hdet⟩ := sliceDet_comp_perm_stabilizing hcard J (Equiv.swap v₁ v₂) hstab
  have hτ_swap : τ = Equiv.swap c₁ c₂ := Equiv.Perm.ext fun c => (sliceEquiv e).injective (Subtype.ext (by
    change sliceElem e (τ c) = sliceElem e (Equiv.swap c₁ c₂ c); rw [hτ_eq c]; by_cases h1 : c = c₁
    · subst h1; simp [hc₁, hc₂]
    · by_cases h2 : c = c₂
      · subst h2; simp [hc₁, hc₂]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne
          (fun h => h1 (sliceElem_injective e (h.trans hc₁.symm)))
          (fun h => h2 (sliceElem_injective e (h.trans hc₂.symm)))]))
  rw [hdet, hτ_swap, Equiv.Perm.sign_swap hne_c]; simp
/-- Swapping two points `v₁, v₂ ∉ e` leaves `sliceDet e h J` unchanged. -/
theorem sliceDet_comp_swap_notMem {K : Type*} [CommRing K] {ℓ₁ ℓ₂ ℓ₃ n : Nat}
    {e : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)} (hcard : e.card ≤ n)
    (J : (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃) → (Fin n → K)) {v₁ v₂ : Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃} (hv₁ : v₁ ∉ e) (hv₂ : v₂ ∉ e) :
    sliceDet e hcard (J ∘ Equiv.swap v₁ v₂) = sliceDet e hcard J := by
  have hcongr : sliceMatrix e hcard (J ∘ Equiv.swap v₁ v₂) = sliceMatrix e hcard J := by
    ext r c; have hm := sliceElem_mem e c
    have h1 : sliceElem e c ≠ v₁ := fun h => hv₁ (h ▸ hm); have h2 : sliceElem e c ≠ v₂ := fun h => hv₂ (h ▸ hm)
    rw [sliceMatrix, sliceMatrix, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
  simp only [sliceDet, hcongr]
/-- Full trilinear slice-product evaluation `evalDesign H hS J₁ J₂ J₃` (`BI '13` Eq. (4.1)). -/
noncomputable def evalDesign {K : Type*} [CommRing K] {ℓ₁ ℓ₂ ℓ₃ n : Nat}
    (H : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)) (hS : SliceCardLe H n)
    (J₁ J₂ J₃ : (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃) → (Fin n → K)) : K := (∏ i : Fin ℓ₁, sliceDet (slice1 H i) (hS.1 i) J₁) *
  (∏ j : Fin ℓ₂, sliceDet (slice2 H j) (hS.2.1 j) J₂) * (∏ k : Fin ℓ₃, sliceDet (slice3 H k) (hS.2.2 k) J₃)
/-- `evalDesign` depends only on the values of `J₁, J₂, J₃` at points in `H`. -/
theorem evalDesign_congr_on_H {K : Type*} [CommRing K] {ℓ₁ ℓ₂ ℓ₃ n : Nat}
    {H : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)} (hS : SliceCardLe H n)
    {J₁ J₁' J₂ J₂' J₃ J₃' : (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃) → (Fin n → K)}
    (h₁ : ∀ p ∈ H, J₁ p = J₁' p) (h₂ : ∀ p ∈ H, J₂ p = J₂' p) (h₃ : ∀ p ∈ H, J₃ p = J₃' p) :
    evalDesign H hS J₁ J₂ J₃ = evalDesign H hS J₁' J₂' J₃' := by
  have hsub : ∀ {e : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)} (hc : e.card ≤ n) (he : ∀ p ∈ e, p ∈ H)
      {J J' : (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃) → (Fin n → K)}, (∀ p ∈ H, J p = J' p) →
      sliceDet e hc J = sliceDet e hc J' := by
    intro e hc he J J' h; dsimp only [sliceDet]
    exact congrArg Matrix.det (Matrix.ext fun _ c => congrFun (h _ (he _ (sliceElem_mem _ c))) _)
  simp only [evalDesign, hsub (hS.1 _) (fun _ hx => (Finset.mem_filter.mp hx).1) h₁,
    hsub (hS.2.1 _) (fun _ hx => (Finset.mem_filter.mp hx).1) h₂,
    hsub (hS.2.2 _) (fun _ hx => (Finset.mem_filter.mp hx).1) h₃]
/-- Abstract ordered slice determinant on a finite linearly-ordered vertex type `V`. -/
noncomputable def abstractSliceDet {K V : Type*} [CommRing K] [LinearOrder V] {n : Nat}
    (e : Finset V) (hcard : e.card ≤ n) (J : V → (Fin n → K)) : K := (Matrix.of (fun r c : Fin e.card =>
    J ((e.sort (· ≤ ·))[c.val]'(by rw [Finset.length_sort]; exact c.isLt)) ⟨r.val, lt_of_lt_of_le r.isLt hcard⟩)).det
/-- Swapping two distinct points `y ≠ y'` inside `e` negates `abstractSliceDet e hcard J`. -/
theorem abstractSliceDet_comp_swap_mem {K V : Type*} [CommRing K] [LinearOrder V] {n : Nat}
    (e : Finset V) (hcard : e.card ≤ n) (J : V → (Fin n → K)) {y y' : V} (hne : y ≠ y') (hy : y ∈ e) (hy' : y' ∈ e) :
    abstractSliceDet e hcard (J ∘ Equiv.swap y y') = - abstractSliceDet e hcard J := by
  classical
  let elems := e.sort (· ≤ ·); have hlen : elems.length = e.card := Finset.length_sort (· ≤ ·)
  have hidx : ∀ c : Fin e.card, c.val < elems.length := fun c => by rw [hlen]; exact c.isLt
  let elemEquiv : Fin e.card ≃ e := Equiv.ofBijective
    (fun c => ⟨elems[c.val]'(hidx c), (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (hidx c))⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => Fin.ext ((List.Nodup.getElem_inj_iff (e.sort_nodup (· ≤ ·))).mp (congrArg Subtype.val h)), by simp⟩)
  obtain ⟨c₁, hc₁⟩ := elemEquiv.surjective ⟨y, hy⟩; obtain ⟨c₂, hc₂⟩ := elemEquiv.surjective ⟨y', hy'⟩
  have hc_ne : c₁ ≠ c₂ := fun h => hne (congrArg Subtype.val (hc₁.symm.trans (h ▸ hc₂)))
  have hmat : Matrix.of (fun r c : Fin e.card =>
        (J ∘ Equiv.swap y y') (elemEquiv c).1 ⟨r.val, lt_of_lt_of_le r.isLt hcard⟩) =
      (Matrix.of (fun r c : Fin e.card =>
        J (elemEquiv c).1 ⟨r.val, lt_of_lt_of_le r.isLt hcard⟩)).submatrix id (Equiv.swap c₁ c₂) := by
    ext r c; simp only [Matrix.submatrix_apply, Matrix.of_apply, Function.comp_apply, id_eq]
    by_cases h1 : c = c₁
    · subst h1; simp [hc₁, hc₂]
    · by_cases h2 : c = c₂
      · subst h2; simp [hc₁, hc₂]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne
          (fun h => h1 (elemEquiv.injective (Subtype.ext (h.trans (congrArg Subtype.val hc₁).symm))))
          (fun h => h2 (elemEquiv.injective (Subtype.ext (h.trans (congrArg Subtype.val hc₂).symm))))]
  change (Matrix.of (fun r c : Fin e.card =>
    (J ∘ Equiv.swap y y') (elemEquiv c).1 ⟨r.val, lt_of_lt_of_le r.isLt hcard⟩)).det = _
  rw [hmat, Matrix.det_permute', Equiv.Perm.sign_swap hc_ne]; simp [abstractSliceDet, elemEquiv, elems]
/-- Swapping two points `y, y' ∉ e` leaves `abstractSliceDet e hcard J` unchanged. -/
theorem abstractSliceDet_comp_swap_notMem {K V : Type*} [CommRing K] [LinearOrder V] {n : Nat}
    (e : Finset V) (hcard : e.card ≤ n) (J : V → (Fin n → K)) {y y' : V} (hy : y ∉ e) (hy' : y' ∉ e) :
    abstractSliceDet e hcard (J ∘ Equiv.swap y y') = abstractSliceDet e hcard J := by
  classical
  let elems := e.sort (· ≤ ·); have hlen : elems.length = e.card := Finset.length_sort (· ≤ ·)
  have hidx : ∀ c : Fin e.card, c.val < elems.length := fun c => by rw [hlen]; exact c.isLt
  have hmat : Matrix.of (fun r c : Fin e.card =>
        (J ∘ Equiv.swap y y') (elems[c.val]'(hidx c)) ⟨r.val, lt_of_lt_of_le r.isLt hcard⟩) =
      Matrix.of (fun r c : Fin e.card => J (elems[c.val]'(hidx c)) ⟨r.val, lt_of_lt_of_le r.isLt hcard⟩) := by
    ext r c; have hm : elems[c.val]'(hidx c) ∈ e := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (hidx c))
    have h1 : elems[c.val]'(hidx c) ≠ y := fun h => hy (h ▸ hm)
    have h2 : elems[c.val]'(hidx c) ≠ y' := fun h => hy' (h ▸ hm)
    dsimp only [Matrix.of_apply, Function.comp_apply]; rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  exact congrArg Matrix.det hmat
/-- Abstract set partition of a finite vertex set `V` whose blocks have cardinality at most `n`. -/
structure BoundedSetPartition (V : Type*) [Fintype V] [DecidableEq V] (n : Nat) where
  -- Collection of disjoint nonempty subsets covering `V`.
  blocks : Finset (Finset V)
  -- Every block has cardinality at most `n`.
  card_le : ∀ e ∈ blocks, e.card ≤ n
  -- Different blocks are pairwise disjoint.
  pairwiseDisjoint : (blocks : Set (Finset V)).PairwiseDisjoint id
  -- Every vertex `v : V` belongs to some block.
  covers : ∀ v : V, ∃ e ∈ blocks, v ∈ e
/-- Evaluation of three abstract set partitions `Λ₁, Λ₂, Λ₃` on `(J₁, J₂, J₃) : (V → K^n)^3`. -/
noncomputable def evalThreePartitions {K V : Type*} [CommRing K] [Fintype V] [LinearOrder V]
    {n : Nat} (Λ₁ Λ₂ Λ₃ : BoundedSetPartition V n) (J₁ J₂ J₃ : V → (Fin n → K)) : K :=
  (∏ e ∈ Λ₁.blocks.attach, abstractSliceDet e.1 (Λ₁.card_le e.1 e.2) J₁) *
  (∏ e ∈ Λ₂.blocks.attach, abstractSliceDet e.1 (Λ₂.card_le e.1 e.2) J₂) *
  (∏ e ∈ Λ₃.blocks.attach, abstractSliceDet e.1 (Λ₃.card_le e.1 e.2) J₃)
/-- **Bürgisser–Ikenmeyer Lemma 5.2 (`BI '13`):** If three set partitions `Λ₁, Λ₂, Λ₃` of `V`
have a triple intersection `|e₁ ∩ e₂ ∩ e₃| ≥ 2`, the `S_V`-symmetrized evaluation satisfies `2 * S = 0`. -/
theorem symmetrized_threePartitions_eq_zero_of_intersection_ge_two
    {K V : Type*} [CommRing K] [Fintype V] [LinearOrder V] {n : Nat} (Λ₁ Λ₂ Λ₃ : BoundedSetPartition V n)
    (hviol : ∃ e₁ ∈ Λ₁.blocks, ∃ e₂ ∈ Λ₂.blocks, ∃ e₃ ∈ Λ₃.blocks, 2 ≤ (e₁ ∩ e₂ ∩ e₃).card)
    (J₁ J₂ J₃ : V → (Fin n → K)) :
    2 * ∑ π : Equiv.Perm V, evalThreePartitions Λ₁ Λ₂ Λ₃ (J₁ ∘ π) (J₂ ∘ π) (J₃ ∘ π) = 0 := by
  classical
  rcases hviol with ⟨e₁, he₁, e₂, he₂, e₃, he₃, hcard⟩
  obtain ⟨y, hy, y', hy', hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (e₁ ∩ e₂ ∩ e₃).card)
  simp only [Finset.mem_inter] at hy hy'; let τ : Equiv.Perm V := Equiv.swap y y'
  have hone : ∀ (Λ : BoundedSetPartition V n) (e0 : Finset V) (he0 : e0 ∈ Λ.blocks)
      (_ : y ∈ e0) (_ : y' ∈ e0) (J : V → (Fin n → K)),
      ∏ e ∈ Λ.blocks.attach, abstractSliceDet e.1 (Λ.card_le e.1 e.2) (J ∘ τ) =
        - ∏ e ∈ Λ.blocks.attach, abstractSliceDet e.1 (Λ.card_le e.1 e.2) J := fun Λ e0 he0 hy0 hy'0 J => by
    have hsp : ∀ e ∈ Λ.blocks.attach, abstractSliceDet e.1 (Λ.card_le e.1 e.2) (J ∘ τ) =
        (if e.1 = e0 then -1 else 1) * abstractSliceDet e.1 (Λ.card_le e.1 e.2) J := fun e _ => by
      by_cases he : e.1 = e0
      · simp only [he, ite_true]
        simpa [τ, he] using abstractSliceDet_comp_swap_mem e.1 (Λ.card_le e.1 e.2) J hne (he ▸ hy0) (he ▸ hy'0)
      · simp only [he, ite_false]; have hd := Λ.pairwiseDisjoint e.2 he0 he
        simpa [τ] using abstractSliceDet_comp_swap_notMem e.1 (Λ.card_le e.1 e.2) J
          (fun hm => Finset.disjoint_left.mp hd hm hy0) (fun hm => Finset.disjoint_left.mp hd hm hy'0)
    rw [Finset.prod_congr rfl hsp, Finset.prod_mul_distrib,
      ← Finset.mul_prod_erase _ _ (Finset.mem_attach Λ.blocks ⟨e0, he0⟩)]
    have hrest : ∏ e ∈ Λ.blocks.attach.erase ⟨e0, he0⟩, (if e.1 = e0 then (-1 : K) else 1) = 1 :=
      Finset.prod_eq_one fun e he => by
        simp only [show e.1 ≠ e0 from fun eq => (Finset.mem_erase.mp he).1 (Subtype.ext eq), ↓reduceIte]
    simp only [↓reduceIte, hrest, mul_one, neg_one_mul]
  let S : K := ∑ π : Equiv.Perm V, evalThreePartitions Λ₁ Λ₂ Λ₃ (J₁ ∘ π) (J₂ ∘ π) (J₃ ∘ π)
  have hS_neg : S = - S := by
    dsimp [S]; conv_lhs => rw [← Equiv.sum_comp (Equiv.mulRight τ)]
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun π _ => ?_
    change evalThreePartitions Λ₁ Λ₂ Λ₃ ((J₁ ∘ π) ∘ τ) ((J₂ ∘ π) ∘ τ) ((J₃ ∘ π) ∘ τ) = _
    simp only [evalThreePartitions, hone Λ₁ e₁ he₁ hy.1.1 hy'.1.1,
      hone Λ₂ e₂ he₂ hy.1.2 hy'.1.2, hone Λ₃ e₃ he₃ hy.2 hy'.2]; ring
  calc 2 * S = S + S := two_mul S
    _ = - S + S := by rw [← hS_neg]
    _ = 0 := neg_add_cancel S
/-- Field version of `BI '13` Lemma 5.2 when `(2 : K) ≠ 0`. -/
theorem symmetrized_threePartitions_eq_zero_of_intersection_ge_two_of_two_ne_zero
    {K V : Type*} [Field K] (h2 : (2 : K) ≠ 0) [Fintype V] [LinearOrder V] {n : Nat}
    (Λ₁ Λ₂ Λ₃ : BoundedSetPartition V n)
    (hviol : ∃ e₁ ∈ Λ₁.blocks, ∃ e₂ ∈ Λ₂.blocks, ∃ e₃ ∈ Λ₃.blocks, 2 ≤ (e₁ ∩ e₂ ∩ e₃).card)
    (J₁ J₂ J₃ : V → (Fin n → K)) : ∑ π : Equiv.Perm V, evalThreePartitions Λ₁ Λ₂ Λ₃ (J₁ ∘ π) (J₂ ∘ π) (J₃ ∘ π) = 0 :=
  (mul_eq_zero.mp (symmetrized_threePartitions_eq_zero_of_intersection_ge_two Λ₁ Λ₂ Λ₃ hviol J₁ J₂ J₃)).resolve_left h2
/-- **BI '13 §5.2 Incidence Embedding:** Three bounded set partitions with `|e₁ ∩ e₂ ∩ e₃| ≤ 1`
embed `V` injectively as an obstruction design inside `Fin |Λ₁| × Fin |Λ₂| × Fin |Λ₃|`. -/
theorem boundedSetPartitions_embed_obstructionDesign {V : Type*} [Fintype V] [DecidableEq V]
    {n : Nat} (Λ₁ Λ₂ Λ₃ : BoundedSetPartition V n)
    (hinter : ∀ e₁ ∈ Λ₁.blocks, ∀ e₂ ∈ Λ₂.blocks, ∀ e₃ ∈ Λ₃.blocks, (e₁ ∩ e₂ ∩ e₃).card ≤ 1) :
    ∃ (ℓ₁ ℓ₂ ℓ₃ : Nat) (H : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)), H.card = Fintype.card V ∧ SliceCardLe H n := by
  classical
  let e₁ : Λ₁.blocks ≃ Fin Λ₁.blocks.card := (Fintype.equivFin Λ₁.blocks).trans (finCongr (Fintype.card_coe _))
  let e₂ : Λ₂.blocks ≃ Fin Λ₂.blocks.card := (Fintype.equivFin Λ₂.blocks).trans (finCongr (Fintype.card_coe _))
  let e₃ : Λ₃.blocks ≃ Fin Λ₃.blocks.card := (Fintype.equivFin Λ₃.blocks).trans (finCongr (Fintype.card_coe _))
  let b₁ (v : V) := e₁ ⟨Classical.choose (Λ₁.covers v), (Classical.choose_spec (Λ₁.covers v)).1⟩
  let b₂ (v : V) := e₂ ⟨Classical.choose (Λ₂.covers v), (Classical.choose_spec (Λ₂.covers v)).1⟩
  let b₃ (v : V) := e₃ ⟨Classical.choose (Λ₃.covers v), (Classical.choose_spec (Λ₃.covers v)).1⟩
  let f : V → Fin Λ₁.blocks.card × Fin Λ₂.blocks.card × Fin Λ₃.blocks.card := fun v => (b₁ v, b₂ v, b₃ v)
  have hf_inj : Function.Injective f := fun v w hvw => by
    have h1 : Classical.choose (Λ₁.covers v) = Classical.choose (Λ₁.covers w) := by
      simpa [f, b₁] using congrArg (fun x => (e₁.symm x.1).1) hvw
    have h2 : Classical.choose (Λ₂.covers v) = Classical.choose (Λ₂.covers w) := by
      simpa [f, b₂] using congrArg (fun x => (e₂.symm x.2.1).1) hvw
    have h3 : Classical.choose (Λ₃.covers v) = Classical.choose (Λ₃.covers w) := by
      simpa [f, b₃] using congrArg (fun x => (e₃.symm x.2.2).1) hvw
    exact Finset.card_le_one.mp (hinter _ (Classical.choose_spec (Λ₁.covers v)).1
        _ (Classical.choose_spec (Λ₂.covers v)).1 _ (Classical.choose_spec (Λ₃.covers v)).1)
      v (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(Classical.choose_spec (Λ₁.covers v)).2,
        (Classical.choose_spec (Λ₂.covers v)).2⟩, (Classical.choose_spec (Λ₃.covers v)).2⟩)
      w (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨h1 ▸ (Classical.choose_spec (Λ₁.covers w)).2,
        h2 ▸ (Classical.choose_spec (Λ₂.covers w)).2⟩, h3 ▸ (Classical.choose_spec (Λ₃.covers w)).2⟩)
  let H := Finset.univ.image f; have hbnd : ∀ {ℓ : Nat} (Λ : BoundedSetPartition V n) (eΛ : Λ.blocks ≃ Fin ℓ)
      (coord : (Fin Λ₁.blocks.card × Fin Λ₂.blocks.card × Fin Λ₃.blocks.card) → Fin ℓ)
      (hcoord : ∀ v, coord (f v) = eΛ ⟨Classical.choose (Λ.covers v), (Classical.choose_spec (Λ.covers v)).1⟩)
      (idx : Fin ℓ), (H.filter fun p => coord p = idx).card ≤ n := fun Λ eΛ coord hcoord idx => by
    have hsub : H.filter (fun p => coord p = idx) ⊆ (eΛ.symm idx).1.image f := fun p hp => by
      simp only [Finset.mem_filter, H, Finset.mem_image, Finset.mem_univ, true_and] at hp
      rcases hp with ⟨⟨v, rfl⟩, hv⟩
      have hblk : Classical.choose (Λ.covers v) = (eΛ.symm idx).1 := by
        simpa [hcoord v] using congrArg (fun t => (eΛ.symm t).1) hv
      exact Finset.mem_image.mpr ⟨v, hblk ▸ (Classical.choose_spec (Λ.covers v)).2, rfl⟩
    exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (Λ.card_le _ (eΛ.symm idx).2))
  exact ⟨Λ₁.blocks.card, Λ₂.blocks.card, Λ₃.blocks.card, H,
    by rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ],
    fun i => hbnd Λ₁ e₁ (·.1) (fun _ => rfl) i, fun j => hbnd Λ₂ e₂ (·.2.1) (fun _ => rfl) j,
    fun k => hbnd Λ₃ e₃ (·.2.2) (fun _ => rfl) k⟩
/-- A matrix `M` is **lower unitriangular** if `M i j = 0` for `i < j` and `M i i = 1`. -/
def IsLowerUnitriangular {K : Type*} [CommRing K] {n : Nat} (M : Matrix (Fin n) (Fin n) K) : Prop :=
  (∀ i j : Fin n, i < j → M i j = 0) ∧ (∀ i : Fin n, M i i = 1)
/-- A matrix `U` is **upper unitriangular** (`U ∈ U_n`) if `U i j = 0` for `j < i` and `U i i = 1`. -/
def IsUpperUnitriangular {K : Type*} [CommRing K] {n : Nat} (U : Matrix (Fin n) (Fin n) K) : Prop :=
  (∀ i j : Fin n, j < i → U i j = 0) ∧ (∀ i : Fin n, U i i = 1)
/-- Transposing an upper unitriangular matrix gives a lower unitriangular matrix. -/
theorem IsUpperUnitriangular.transpose_isLowerUnitriangular {K : Type*} [CommRing K] {n : Nat}
    {U : Matrix (Fin n) (Fin n) K} (hU : IsUpperUnitriangular U) : IsLowerUnitriangular Uᵀ :=
  ⟨fun i j hij => hU.1 j i hij, fun i => hU.2 i⟩
/-- Left-multiplying column vectors by a lower unitriangular matrix preserves `sliceDet`. -/
theorem sliceDet_mulVec_lowerUnitriangular {K : Type*} [CommRing K] {ℓ₁ ℓ₂ ℓ₃ n : Nat}
    {e : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)} (hcard : e.card ≤ n) {M : Matrix (Fin n) (Fin n) K}
    (hM : IsLowerUnitriangular M) (J : (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃) → (Fin n → K)) :
    sliceDet e hcard (fun v => M.mulVec (J v)) = sliceDet e hcard J := by
  let M_top : Matrix (Fin e.card) (Fin e.card) K :=
    fun r s => M ⟨r.val, lt_of_lt_of_le r.isLt hcard⟩ ⟨s.val, lt_of_lt_of_le s.isLt hcard⟩
  have hprod : sliceMatrix e hcard (fun v => M.mulVec (J v)) = M_top * sliceMatrix e hcard J := by
    ext r c; change (∑ j : Fin n, M ⟨r.val, lt_of_lt_of_le r.isLt hcard⟩ j * J (sliceElem e c) j) =
      ∑ s : Fin e.card, M_top r s * sliceMatrix e hcard J s c
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => j.val < e.card)]
    have hhi : ∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ j.val < e.card),
        M ⟨r.val, lt_of_lt_of_le r.isLt hcard⟩ j * J (sliceElem e c) j = 0 :=
      Finset.sum_eq_zero fun j hj => by
        have hnot : ¬ j.val < e.card := (Finset.mem_filter.mp hj).2
        rw [hM.1 _ _ (by change r.val < j.val; omega : (⟨r.val, lt_of_lt_of_le r.isLt hcard⟩ : Fin n) < j), zero_mul]
    rw [hhi, add_zero]; symm
    exact Finset.sum_nbij (fun s : Fin e.card => (⟨s.val, lt_of_lt_of_le s.isLt hcard⟩ : Fin n))
      (fun s _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.isLt⟩) (fun _ _ _ _ hs => Fin.ext (Fin.mk.inj hs))
      (fun j hj => ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
  have hdet_top : M_top.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular M_top (fun _ _ hij => hM.1 _ _ hij)]
    exact Finset.prod_eq_one fun _ _ => hM.2 _
  rw [sliceDet, hprod, Matrix.det_mul, hdet_top, one_mul, sliceDet]
/-- Left-multiplying column vectors by `Matrix.diagonal α` scales `sliceDet e` by `∏ r, α r`. -/
theorem sliceDet_mulVec_diagonal {K : Type*} [CommRing K] {ℓ₁ ℓ₂ ℓ₃ n : Nat}
    {e : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)} (hcard : e.card ≤ n)
    (α : Fin n → K) (J : (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃) → (Fin n → K)) :
    sliceDet e hcard (fun v => (Matrix.diagonal α).mulVec (J v)) =
    (∏ r : Fin e.card, α ⟨r.val, lt_of_lt_of_le r.isLt hcard⟩) * sliceDet e hcard J := by
  let D_top : Matrix (Fin e.card) (Fin e.card) K := Matrix.diagonal fun r => α ⟨r.val, lt_of_lt_of_le r.isLt hcard⟩
  have hprod : sliceMatrix e hcard (fun v => (Matrix.diagonal α).mulVec (J v)) = D_top * sliceMatrix e hcard J := by
    ext r c; simp [sliceMatrix, D_top, Matrix.diagonal_mul, Matrix.mulVec_diagonal]
  rw [sliceDet, hprod, Matrix.det_mul, Matrix.det_diagonal, sliceDet]
/-- `evalDesign` is invariant under lower-unitriangular `B_3^-` mode actions `(M₁, M₂, M₃)` (`BI '13` Thm. 4.1). -/
theorem evalDesign_mulVec_lowerUnitriangular {K : Type*} [CommRing K] {ℓ₁ ℓ₂ ℓ₃ n : Nat}
    (H : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)) (hS : SliceCardLe H n) {M₁ M₂ M₃ : Matrix (Fin n) (Fin n) K}
    (hM₁ : IsLowerUnitriangular M₁) (hM₂ : IsLowerUnitriangular M₂) (hM₃ : IsLowerUnitriangular M₃)
    (J₁ J₂ J₃ : (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃) → (Fin n → K)) :
    evalDesign H hS (fun v => M₁.mulVec (J₁ v)) (fun v => M₂.mulVec (J₂ v))
    (fun v => M₃.mulVec (J₃ v)) = evalDesign H hS J₁ J₂ J₃ := by
  simp only [evalDesign, sliceDet_mulVec_lowerUnitriangular _ hM₁,
    sliceDet_mulVec_lowerUnitriangular _ hM₂, sliceDet_mulVec_lowerUnitriangular _ hM₃]
/-- Highest-weight marginal count `λ^(1)_r = |{i | r < |slice1 H i|}|` along mode 1. -/
def marginalWeight1 {ℓ₁ ℓ₂ ℓ₃ : Nat} (H : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)) (r : Nat) : Nat :=
  (Finset.univ.filter fun i : Fin ℓ₁ => r < (slice1 H i).card).card
/-- Highest-weight marginal count `λ^(2)_r = |{j | r < |slice2 H j|}|` along mode 2. -/
def marginalWeight2 {ℓ₁ ℓ₂ ℓ₃ : Nat} (H : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)) (r : Nat) : Nat :=
  (Finset.univ.filter fun j : Fin ℓ₂ => r < (slice2 H j).card).card
/-- Highest-weight marginal count `λ^(3)_r = |{k | r < |slice3 H k|}|` along mode 3. -/
def marginalWeight3 {ℓ₁ ℓ₂ ℓ₃ : Nat} (H : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)) (r : Nat) : Nat :=
  (Finset.univ.filter fun k : Fin ℓ₃ => r < (slice3 H k).card).card
private theorem prod_prefix_eq_prod_pow_filter {K ι : Type*} [CommMonoid K] [Fintype ι]
    {n : Nat} (f : ι → Nat) (hf : ∀ i, f i ≤ n) (α : Fin n → K) :
    (∏ i : ι, ∏ r : Fin (f i), α ⟨r.val, lt_of_lt_of_le r.isLt (hf i)⟩) =
    ∏ r : Fin n, α r ^ (Finset.univ.filter fun i : ι => r.val < f i).card := by
  classical
  have hinner : ∀ i : ι, (∏ r : Fin (f i), α ⟨r.val, lt_of_lt_of_le r.isLt (hf i)⟩) =
      ∏ r : Fin n, if r.val < f i then α r else 1 := fun i => by
    symm; rw [← Finset.prod_filter (s := Finset.univ) (p := fun r : Fin n => r.val < f i)]; symm
    exact Finset.prod_nbij (fun r : Fin (f i) => (⟨r.val, lt_of_lt_of_le r.isLt (hf i)⟩ : Fin n))
      (fun r _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
      (fun r hr => ⟨⟨r.val, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
  simp_rw [hinner]; rw [Finset.prod_comm]; refine Finset.prod_congr rfl fun r _ => ?_
  rw [← Finset.prod_filter (p := fun i : ι => r.val < f i) (fun _ => α r), Finset.prod_const]
/-- Diagonal matrices `(diag α₁, diag α₂, diag α₃)` scale `evalDesign H` by exact weight (`BI '13` Theorem 4.1). -/
theorem evalDesign_mulVec_diagonal {K : Type*} [CommRing K] {ℓ₁ ℓ₂ ℓ₃ n : Nat}
    (H : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)) (hS : SliceCardLe H n) (α₁ α₂ α₃ : Fin n → K)
    (J₁ J₂ J₃ : (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃) → (Fin n → K)) :
    evalDesign H hS (fun v => (Matrix.diagonal α₁).mulVec (J₁ v))
    (fun v => (Matrix.diagonal α₂).mulVec (J₂ v)) (fun v => (Matrix.diagonal α₃).mulVec (J₃ v)) =
    (∏ r : Fin n, α₁ r ^ marginalWeight1 H r.val) * (∏ r : Fin n, α₂ r ^ marginalWeight2 H r.val) *
    (∏ r : Fin n, α₃ r ^ marginalWeight3 H r.val) * evalDesign H hS J₁ J₂ J₃ := by
  simp only [evalDesign, sliceDet_mulVec_diagonal, Finset.prod_mul_distrib]
  rw [prod_prefix_eq_prod_pow_filter (fun i => (slice1 H i).card) hS.1 α₁,
      prod_prefix_eq_prod_pow_filter (fun j => (slice2 H j).card) hS.2.1 α₂,
      prod_prefix_eq_prod_pow_filter (fun k => (slice3 H k).card) hS.2.2 α₃]
  dsimp [marginalWeight1, marginalWeight2, marginalWeight3]; ring

/-! ## Section 3: Polarization Polynomial `obstructionPoly` & `BI '13` Proposition 4.2 -/
/-- Lift a map defined only on the subtype `H` to all triples by setting values outside `H` to `0`. -/
def extendZero {K : Type*} [Zero K] {α : Type*} [DecidableEq α] (H : Finset α) (f : H → K) : α → K :=
  fun a => if ha : a ∈ H then f ⟨a, ha⟩ else 0
/-- Basis tensor evaluation `eval_H(⨂_{v ∈ H} e_{φ(v).1} ⊗ e_{φ(v).2.1} ⊗ e_{φ(v).2.2})`. -/
noncomputable def evalBasis {K : Type*} [CommRing K] {ℓ₁ ℓ₂ ℓ₃ n : Nat}
    (H : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)) (hS : SliceCardLe H n) (φ : H → Fin n × Fin n × Fin n) : K :=
  evalDesign H hS (extendZero H fun v => stdBasisVec (φ v).1)
    (extendZero H fun v => stdBasisVec (φ v).2.1) (extendZero H fun v => stdBasisVec (φ v).2.2)
/-- The **fundamental invariant / polarization polynomial `f_H`** in `MvPolynomial (Fin n × Fin n × Fin n) K`. -/
noncomputable def obstructionPoly (K : Type*) [CommRing K] {ℓ₁ ℓ₂ ℓ₃ n : Nat}
    (H : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)) (hS : SliceCardLe H n) : MvPolynomial (Fin n × Fin n × Fin n) K :=
  ∑ φ : H → Fin n × Fin n × Fin n, MvPolynomial.C (evalBasis H hS φ) * ∏ v : H, MvPolynomial.X (φ v)
/-- Every term of `obstructionPoly H hS` is homogeneous of degree `H.card` (`BI '13` §4.2). -/
theorem obstructionPoly_isHomogeneous {K : Type*} [CommRing K] {ℓ₁ ℓ₂ ℓ₃ n : Nat}
    (H : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)) (hS : SliceCardLe H n) :
    (obstructionPoly K H hS).IsHomogeneous H.card := by
  refine MvPolynomial.IsHomogeneous.sum _ _ H.card fun φ _ => ?_
  have hprod : (∏ v : H, (MvPolynomial.X (φ v) : MvPolynomial (Fin n × Fin n × Fin n) K)).IsHomogeneous
      H.card := by
    rw [← show ∑ _v : H, (1 : Nat) = H.card by simp]
    exact MvPolynomial.IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun v _ => MvPolynomial.isHomogeneous_X K (φ v)
  simpa using (@MvPolynomial.isHomogeneous_C (Fin n × Fin n × Fin n) K _ (evalBasis H hS φ)).mul hprod
private theorem sliceDet_expand_basis {K : Type*} [CommRing K] {ℓ₁ ℓ₂ ℓ₃ n : Nat}
    (e : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)) (hcard : e.card ≤ n) (J : (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃) → (Fin n → K)) :
    sliceDet e hcard J = ∑ ψ : Fin e.card → Fin n, (∏ c : Fin e.card, J (sliceElem e c) (ψ c)) *
    sliceDet e hcard (fun v => if hv : v ∈ e then stdBasisVec (ψ ((sliceEquiv e).symm ⟨v, hv⟩)) else 0) := by
  classical
  have hentry : ∀ r c : Fin e.card, sliceMatrix e hcard J r c =
      ∑ a : Fin n, J (sliceElem e c) a * stdBasisVec a ⟨r.val, lt_of_lt_of_le r.isLt hcard⟩ := fun r c => by
    let r' : Fin n := ⟨r.val, lt_of_lt_of_le r.isLt hcard⟩; rw [Finset.sum_eq_single r']
    · simp [sliceMatrix, stdBasisVec, r']
    · intro a _ hne; simp [stdBasisVec, r', hne.symm]
    · intro h; exact absurd (Finset.mem_univ r') h
  have hdet_leibniz : sliceDet e hcard J = ∑ σ : Equiv.Perm (Fin e.card), (Equiv.Perm.sign σ : K) *
      ∏ c : Fin e.card, ∑ a : Fin n, J (sliceElem e c) a *
        stdBasisVec a ⟨(σ c).val, lt_of_lt_of_le (σ c).isLt hcard⟩ := by
    rw [sliceDet, Matrix.det_apply']
    exact Finset.sum_congr rfl fun σ _ => congrArg _ (Finset.prod_congr rfl fun c _ => hentry (σ c) c)
  have hprod_sum : ∀ σ : Equiv.Perm (Fin e.card), (∏ c : Fin e.card, ∑ a : Fin n, J (sliceElem e c) a *
          stdBasisVec a ⟨(σ c).val, lt_of_lt_of_le (σ c).isLt hcard⟩) =
        ∑ ψ : Fin e.card → Fin n, (∏ c : Fin e.card, J (sliceElem e c) (ψ c)) *
          ∏ c : Fin e.card, stdBasisVec (ψ c) ⟨(σ c).val, lt_of_lt_of_le (σ c).isLt hcard⟩ := fun σ => by
    rw [Fintype.prod_sum]; exact Finset.sum_congr rfl fun ψ _ => by rw [← Finset.prod_mul_distrib]
  rw [hdet_leibniz]; simp_rw [hprod_sum, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  have hfact : ∀ σ : Equiv.Perm (Fin e.card), (Equiv.Perm.sign σ : K) * ((∏ c : Fin e.card, J (sliceElem e c) (ψ c)) *
          ∏ c : Fin e.card, stdBasisVec (ψ c) ⟨(σ c).val, lt_of_lt_of_le (σ c).isLt hcard⟩) =
        (∏ c : Fin e.card, J (sliceElem e c) (ψ c)) * ((Equiv.Perm.sign σ : K) *
          ∏ c : Fin e.card, stdBasisVec (ψ c) ⟨(σ c).val, lt_of_lt_of_le (σ c).isLt hcard⟩) := fun _ => by ring
  simp_rw [hfact, ← Finset.mul_sum]; congr 1; symm; rw [sliceDet, Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ => congrArg _ (Finset.prod_congr rfl fun c _ => ?_)
  have hc_mem := sliceElem_mem e c; simp only [sliceMatrix, hc_mem, ↓reduceDIte]
  rw [show (⟨sliceElem e c, hc_mem⟩ : e) = sliceEquiv e c from Subtype.ext rfl, (sliceEquiv e).symm_apply_apply c]
private theorem heq_sliceEquiv_symm {ℓ₁ ℓ₂ ℓ₃ : Nat} {e₁ e₂ : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)}
    (he : e₁ = e₂) (x : e₁) (y : e₂) (hxy : x.1 = y.1) : HEq ((sliceEquiv e₁).symm x) ((sliceEquiv e₂).symm y) := by
  subst he; exact heq_of_eq (congrArg (sliceEquiv e₁).symm (Subtype.ext hxy))
private noncomputable def coordSliceSigmaEquiv {ℓ₁ ℓ₂ ℓ₃ m : Nat}
    (H : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)) (coord : (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃) → Fin m) :
    (Σ idx : Fin m, Fin (H.filter (fun p => coord p = idx)).card) ≃ H where
  toFun := fun ⟨idx, c⟩ =>
    ⟨sliceElem (H.filter (fun p => coord p = idx)) c, (Finset.mem_filter.mp (sliceElem_mem _ c)).1⟩
  invFun := fun v => ⟨coord v.1, (sliceEquiv (H.filter (fun p => coord p = coord v.1))).symm
    ⟨v.1, Finset.mem_filter.mpr ⟨v.2, rfl⟩⟩⟩
  left_inv := by
    rintro ⟨idx, c⟩; have hc := Finset.mem_filter.mp (sliceElem_mem (H.filter (fun p => coord p = idx)) c)
    refine Sigma.ext hc.2 ((heq_sliceEquiv_symm (congrArg (fun j => H.filter (fun p => coord p = j)) hc.2)
      ⟨sliceElem (H.filter (fun p => coord p = idx)) c, Finset.mem_filter.mpr ⟨hc.1, rfl⟩⟩
      ⟨sliceElem (H.filter (fun p => coord p = idx)) c, sliceElem_mem _ c⟩ rfl).trans
      (heq_of_eq ((sliceEquiv _).symm_apply_apply c)))
  right_inv := fun v => Subtype.ext (by
    change ((sliceEquiv (H.filter (fun p => coord p = coord v.1)))
      ((sliceEquiv (H.filter (fun p => coord p = coord v.1))).symm _)).1 = v.1
    rw [(sliceEquiv _).apply_symm_apply])
private theorem sigma_fn_apply {α : Type*} {β : α → Type*} {γ : Type*}
    (f : ∀ a, β a → γ) {x y : Σ a, β a} (h : x = y) : f x.1 x.2 = f y.1 y.2 := by cases h; rfl
private theorem prod_coordSlice_expand_basis {K : Type*} [CommRing K] {ℓ₁ ℓ₂ ℓ₃ m n : Nat}
    (H : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)) (coord : (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃) → Fin m)
    (hcard : ∀ idx : Fin m, (H.filter (fun p => coord p = idx)).card ≤ n)
    (J : (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃) → (Fin n → K)) :
    (∏ idx : Fin m, sliceDet (H.filter (fun p => coord p = idx)) (hcard idx) J) =
    ∑ φ : H → Fin n, (∏ v : H, J v.1 (φ v)) * (∏ idx : Fin m,
    sliceDet (H.filter (fun p => coord p = idx)) (hcard idx) (extendZero H fun v => stdBasisVec (φ v))) := by
  classical
  let sl : Fin m → Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃) := fun idx => H.filter (fun p => coord p = idx)
  have hfactor : ∀ idx : Fin m, sliceDet (sl idx) (hcard idx) J =
      ∑ ψ : Fin (sl idx).card → Fin n, (∏ c : Fin (sl idx).card, J (sliceElem (sl idx) c) (ψ c)) *
        sliceDet (sl idx) (hcard idx) (fun v =>
          if hv : v ∈ sl idx then stdBasisVec (ψ ((sliceEquiv (sl idx)).symm ⟨v, hv⟩)) else 0) :=
    fun idx => sliceDet_expand_basis (sl idx) (hcard idx) J
  have hprod : (∏ idx : Fin m, sliceDet (sl idx) (hcard idx) J) = ∑ Ψ : (∀ idx : Fin m, Fin (sl idx).card → Fin n),
        (∏ idx : Fin m, ∏ c : Fin (sl idx).card, J (sliceElem (sl idx) c) (Ψ idx c)) *
        (∏ idx : Fin m, sliceDet (sl idx) (hcard idx) (fun v =>
          if hv : v ∈ sl idx then stdBasisVec (Ψ idx ((sliceEquiv (sl idx)).symm ⟨v, hv⟩)) else 0)) := by
    simp_rw [hfactor, Fintype.prod_sum, Finset.prod_mul_distrib]
  change (∏ idx : Fin m, sliceDet (sl idx) (hcard idx) J) = _; rw [hprod]
  let partEquiv := coordSliceSigmaEquiv H coord
  let fnEquiv : (∀ idx : Fin m, Fin (sl idx).card → Fin n) ≃ (H → Fin n) :=
    ⟨fun Ψ v => Ψ (partEquiv.symm v).1 (partEquiv.symm v).2, fun φ idx c => φ (partEquiv ⟨idx, c⟩),
     fun Ψ => funext fun idx => funext fun c => sigma_fn_apply Ψ (partEquiv.left_inv ⟨idx, c⟩),
     fun φ => funext fun v => by change φ (partEquiv (partEquiv.symm v)) = φ v; rw [partEquiv.apply_symm_apply]⟩
  symm; rw [← Equiv.sum_comp fnEquiv]; symm; refine Finset.sum_congr rfl fun Ψ _ => ?_; let φ := fnEquiv Ψ
  have hcomp : ∀ idx (c : Fin (sl idx).card), φ (partEquiv ⟨idx, c⟩) = Ψ idx c :=
    fun idx c => sigma_fn_apply Ψ (partEquiv.left_inv ⟨idx, c⟩)
  have hJ : (∏ v : H, J v.1 (φ v)) = ∏ idx : Fin m, ∏ c : Fin (sl idx).card, J (sliceElem (sl idx) c) (Ψ idx c) := by
    rw [← Equiv.prod_comp partEquiv, Fintype.prod_sigma]
    exact Finset.prod_congr rfl fun idx _ => Finset.prod_congr rfl fun c _ => by
      change J (sliceElem (sl idx) c) (φ (partEquiv ⟨idx, c⟩)) = _; rw [hcomp idx c]
  have hdet : (∏ idx : Fin m, sliceDet (sl idx) (hcard idx) (extendZero H fun v => stdBasisVec (φ v))) =
      ∏ idx : Fin m, sliceDet (sl idx) (hcard idx) (fun v =>
        if hv : v ∈ sl idx then stdBasisVec (Ψ idx ((sliceEquiv (sl idx)).symm ⟨v, hv⟩)) else (0 : Fin n → K)) :=
    Finset.prod_congr rfl fun idx _ => by
      rw [sliceDet, sliceDet]; congr 1; ext r c
      have hm_s := sliceElem_mem (sl idx) c; have hm_H : sliceElem (sl idx) c ∈ H := (Finset.mem_filter.mp hm_s).1
      simp only [sliceMatrix, extendZero, hm_H, hm_s, ↓reduceDIte]
      rw [show (⟨sliceElem (sl idx) c, hm_H⟩ : H) = partEquiv ⟨idx, c⟩ from rfl, hcomp idx c,
        show (⟨sliceElem (sl idx) c, hm_s⟩ : sl idx) = sliceEquiv (sl idx) c from Subtype.ext rfl,
        (sliceEquiv (sl idx)).symm_apply_apply c]
  rw [hJ, hdet]
/-- Coordinate basis expansion of `evalDesign H hS J₁ J₂ J₃`. -/
theorem evalDesign_eq_sum_evalBasis {K : Type*} [CommRing K] {ℓ₁ ℓ₂ ℓ₃ n : Nat}
    (H : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)) (hS : SliceCardLe H n)
    (J₁ J₂ J₃ : (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃) → (Fin n → K)) :
    evalDesign H hS J₁ J₂ J₃ = ∑ φ : H → Fin n × Fin n × Fin n,
    (∏ v : H, J₁ v.1 (φ v).1 * J₂ v.1 (φ v).2.1 * J₃ v.1 (φ v).2.2) * evalBasis H hS φ := by
  classical
  let φEquiv : ((H → Fin n) × (H → Fin n) × (H → Fin n)) ≃ (H → Fin n × Fin n × Fin n) :=
    ⟨fun t v => (t.1 v, t.2.1 v, t.2.2 v), fun φ => (fun v => (φ v).1, fun v => (φ v).2.1, fun v => (φ v).2.2),
     fun _ => rfl, fun _ => rfl⟩
  simp only [evalDesign, slice1, slice2, slice3]
  rw [prod_coordSlice_expand_basis H (·.1) hS.1 J₁, prod_coordSlice_expand_basis H (·.2.1) hS.2.1 J₂,
    prod_coordSlice_expand_basis H (·.2.2) hS.2.2 J₃, ← Equiv.sum_comp φEquiv, Fintype.sum_prod_type]
  conv_rhs => arg 2; ext f₁; rw [Fintype.sum_prod_type]
  rw [mul_assoc, Finset.sum_mul]; refine Finset.sum_congr rfl fun f₁ _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun f₂ _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun f₃ _ => ?_
  simp only [φEquiv, evalBasis, evalDesign, slice1, slice2, slice3, Equiv.coe_fn_mk, Finset.prod_mul_distrib]; ring
/-- **Fundamental Tensor Expansion (`BI '13` Eq. (4.2) generalized):** `eval_H` of a finite rank-1 sum. -/
theorem eval_obstructionPoly_of_sumDecomp {K ι : Type*} [CommRing K] [Fintype ι]
    {ℓ₁ ℓ₂ ℓ₃ n : Nat} (H : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)) (hS : SliceCardLe H n)
    {T : Tensor3 K n n n} (u v w : ι → Fin n → K) (hT : ∀ i j k, T i j k = ∑ t : ι, u t i * v t j * w t k) :
    MvPolynomial.eval (tensorToPoint T) (obstructionPoly K H hS) = ∑ I : H → ι, evalDesign H hS
    (extendZero H fun p => u (I p)) (extendZero H fun p => v (I p)) (extendZero H fun p => w (I p)) := by
  classical
  simp only [obstructionPoly, map_sum, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X, tensorToPoint]
  have hprodT : ∀ φ : H → Fin n × Fin n × Fin n, (∏ p : H, T (φ p).1 (φ p).2.1 (φ p).2.2) =
      ∑ I : H → ι, ∏ p : H, u (I p) (φ p).1 * v (I p) (φ p).2.1 * w (I p) (φ p).2.2 := fun φ => by
    simp_rw [hT, Fintype.prod_sum]
  simp_rw [hprodT, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ => ?_; symm; rw [evalDesign_eq_sum_evalBasis]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [mul_comm (evalBasis H hS φ)]
  exact congrArg (· * evalBasis H hS φ) (Finset.prod_congr rfl fun p _ => by simp [extendZero, p.2])
/-- Specialization of `eval_obstructionPoly_of_sumDecomp` to `BilinearDecomp` (`BI '13` Eq. (4.2)). -/
theorem eval_obstructionPoly_of_bilinearDecomp {K : Type*} [CommRing K]
    {ℓ₁ ℓ₂ ℓ₃ n r : Nat} (H : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)) (hS : SliceCardLe H n)
    {T : Tensor3 K n n n} (D : BilinearDecomp K T r) :
    MvPolynomial.eval (tensorToPoint T) (obstructionPoly K H hS) = ∑ I : H → Fin r,
    evalDesign H hS (extendZero H fun p => D.left (I p))
    (extendZero H fun p => D.mid (I p)) (extendZero H fun p => D.right (I p)) :=
  eval_obstructionPoly_of_sumDecomp H hS D.left D.mid D.right D.decomp
/-- `eval_obstructionPoly` applied to `mapModes M₁ M₂ M₃ T` equals the `evalBasis` sum with `M_k` acting inside. -/
theorem eval_obstructionPoly_mapModes {K : Type*} [CommRing K] {ℓ₁ ℓ₂ ℓ₃ n : Nat}
    (H : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)) (hS : SliceCardLe H n)
    (M₁ M₂ M₃ : Matrix (Fin n) (Fin n) K) (T : Tensor3 K n n n) :
    MvPolynomial.eval (tensorToPoint (mapModes M₁ M₂ M₃ T)) (obstructionPoly K H hS) =
    ∑ φ : H → Fin n × Fin n × Fin n, (∏ v : H, T (φ v).1 (φ v).2.1 (φ v).2.2) * evalDesign H hS
    (extendZero H fun v => M₁.mulVec (stdBasisVec (φ v).1)) (extendZero H fun v => M₂.mulVec (stdBasisVec (φ v).2.1))
    (extendZero H fun v => M₃.mulVec (stdBasisVec (φ v).2.2)) := by
  let col1 (t : Fin n × Fin n × Fin n) (i' : Fin n) : K := M₁ i' t.1
  let col2 (t : Fin n × Fin n × Fin n) (j' : Fin n) : K := M₂ j' t.2.1
  let col3 (t : Fin n × Fin n × Fin n) (k' : Fin n) : K := M₃ k' t.2.2 * T t.1 t.2.1 t.2.2
  have hT : ∀ i' j' k', mapModes M₁ M₂ M₃ T i' j' k' =
      ∑ t : Fin n × Fin n × Fin n, col1 t i' * col2 t j' * col3 t k' := fun i' j' k' => by
    simp only [mapModes, Fintype.sum_prod_type, col1, col2, col3]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [eval_obstructionPoly_of_sumDecomp H hS col1 col2 col3 hT]; refine Finset.sum_congr rfl fun φ _ => ?_
  have hcongr : ∀ v (hv : v ∈ H), (M₁.mulVec (stdBasisVec (φ ⟨v, hv⟩).1) = col1 (φ ⟨v, hv⟩)) ∧
      (M₂.mulVec (stdBasisVec (φ ⟨v, hv⟩).2.1) = col2 (φ ⟨v, hv⟩)) := fun v hv =>
    ⟨funext fun _ => by simp [Matrix.mulVec, dotProduct, stdBasisVec, col1],
     funext fun _ => by simp [Matrix.mulVec, dotProduct, stdBasisVec, col2]⟩
  have hdetk : ∀ k : Fin ℓ₃, sliceDet (slice3 H k) (hS.2.2 k) (extendZero H fun v => col3 (φ v)) =
      (∏ c : Fin (slice3 H k).card,
        let v : H := ⟨sliceElem (slice3 H k) c, (Finset.mem_filter.mp (sliceElem_mem _ c)).1⟩
        T (φ v).1 (φ v).2.1 (φ v).2.2) *
      sliceDet (slice3 H k) (hS.2.2 k) (extendZero H fun v => M₃.mulVec (stdBasisVec (φ v).2.2)) := fun k => by
    rw [sliceDet, sliceDet, Matrix.det_apply', Matrix.det_apply', Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hcol : ∀ c, sliceMatrix (slice3 H k) (hS.2.2 k) (extendZero H fun v => col3 (φ v)) (σ c) c =
        T (φ ⟨sliceElem (slice3 H k) c, (Finset.mem_filter.mp (sliceElem_mem _ c)).1⟩).1
          (φ ⟨sliceElem (slice3 H k) c, (Finset.mem_filter.mp (sliceElem_mem _ c)).1⟩).2.1
          (φ ⟨sliceElem (slice3 H k) c, (Finset.mem_filter.mp (sliceElem_mem _ c)).1⟩).2.2 *
        sliceMatrix (slice3 H k) (hS.2.2 k) (extendZero H fun v => M₃.mulVec (stdBasisVec (φ v).2.2)) (σ c) c :=
      fun c => by
        have hm := (Finset.mem_filter.mp (sliceElem_mem (slice3 H k) c)).1
        simp only [sliceMatrix, extendZero, hm, ↓reduceDIte, Matrix.mulVec, dotProduct, stdBasisVec,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, col3]; ring
    simp_rw [hcol, Finset.prod_mul_distrib]; ring
  have hscale3 : (∏ k : Fin ℓ₃, sliceDet (slice3 H k) (hS.2.2 k) (extendZero H fun v => col3 (φ v))) =
      (∏ v : H, T (φ v).1 (φ v).2.1 (φ v).2.2) *
        ∏ k : Fin ℓ₃, sliceDet (slice3 H k) (hS.2.2 k) (extendZero H fun v => M₃.mulVec (stdBasisVec (φ v).2.2)) := by
    simp_rw [hdetk, Finset.prod_mul_distrib]; congr 1
    let partEquiv := coordSliceSigmaEquiv H (·.2.2); rw [← Equiv.prod_comp partEquiv]; symm
    exact Fintype.prod_sigma (fun x : Σ k : Fin ℓ₃, Fin (H.filter (fun p => p.2.2 = k)).card =>
      T (φ (partEquiv x)).1 (φ (partEquiv x)).2.1 (φ (partEquiv x)).2.2)
  have he1 : (∏ i : Fin ℓ₁, sliceDet (slice1 H i) (hS.1 i) (extendZero H fun v => col1 (φ v))) =
      ∏ i : Fin ℓ₁, sliceDet (slice1 H i) (hS.1 i) (extendZero H fun v => M₁.mulVec (stdBasisVec (φ v).1)) :=
    Finset.prod_congr rfl fun i _ => congrArg Matrix.det (Matrix.ext fun _ c => by
      have hm := (Finset.mem_filter.mp (sliceElem_mem (slice1 H i) c)).1
      simp [sliceMatrix, extendZero, hm, (hcongr _ hm).1])
  have he2 : (∏ j : Fin ℓ₂, sliceDet (slice2 H j) (hS.2.1 j) (extendZero H fun v => col2 (φ v))) =
      ∏ j : Fin ℓ₂, sliceDet (slice2 H j) (hS.2.1 j) (extendZero H fun v => M₂.mulVec (stdBasisVec (φ v).2.1)) :=
    Finset.prod_congr rfl fun j _ => congrArg Matrix.det (Matrix.ext fun _ c => by
      have hm := (Finset.mem_filter.mp (sliceElem_mem (slice2 H j) c)).1
      simp [sliceMatrix, extendZero, hm, (hcongr _ hm).2])
  simp only [evalDesign]; rw [he1, he2, hscale3]; ring
/-- **BI '13 Theorem 4.1 (Unipotent Invariance):** Lower-unitriangular mode actions fix `obstructionPoly`. -/
theorem obstructionPoly_mapModes_lowerUnitriangular {K : Type*} [CommRing K] {ℓ₁ ℓ₂ ℓ₃ n : Nat}
    (H : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)) (hS : SliceCardLe H n) {M₁ M₂ M₃ : Matrix (Fin n) (Fin n) K}
    (hM₁ : IsLowerUnitriangular M₁) (hM₂ : IsLowerUnitriangular M₂) (hM₃ : IsLowerUnitriangular M₃)
    (T : Tensor3 K n n n) : MvPolynomial.eval (tensorToPoint (mapModes M₁ M₂ M₃ T)) (obstructionPoly K H hS) =
    MvPolynomial.eval (tensorToPoint T) (obstructionPoly K H hS) := by
  rw [eval_obstructionPoly_mapModes H hS M₁ M₂ M₃ T]
  have hterm : ∀ φ : H → Fin n × Fin n × Fin n, evalDesign H hS
      (extendZero H fun v => M₁.mulVec (stdBasisVec (φ v).1))
      (extendZero H fun v => M₂.mulVec (stdBasisVec (φ v).2.1))
      (extendZero H fun v => M₃.mulVec (stdBasisVec (φ v).2.2)) = evalBasis H hS φ := fun φ => by
    rw [evalDesign_congr_on_H hS (fun v hv => by simp [extendZero, hv])
      (fun v hv => by simp [extendZero, hv]) (fun v hv => by simp [extendZero, hv])
      (J₁' := fun v => M₁.mulVec (extendZero H (fun v => stdBasisVec (φ v).1) v))
      (J₂' := fun v => M₂.mulVec (extendZero H (fun v => stdBasisVec (φ v).2.1) v))
      (J₃' := fun v => M₃.mulVec (extendZero H (fun v => stdBasisVec (φ v).2.2) v)),
      evalDesign_mulVec_lowerUnitriangular H hS hM₁ hM₂ hM₃]; rfl
  simp_rw [hterm, obstructionPoly, map_sum, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X, tensorToPoint]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
/-- **BI '13 Theorem 4.1 (`U_n^3` Contragredient):** Transposed upper-unitriangular maps fix `obstructionPoly`. -/
theorem obstructionPoly_mapModes_transpose_upperUnitriangular {K : Type*} [CommRing K] {ℓ₁ ℓ₂ ℓ₃ n : Nat}
    (H : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)) (hS : SliceCardLe H n) {U₁ U₂ U₃ : Matrix (Fin n) (Fin n) K}
    (hU₁ : IsUpperUnitriangular U₁) (hU₂ : IsUpperUnitriangular U₂) (hU₃ : IsUpperUnitriangular U₃)
    (T : Tensor3 K n n n) : MvPolynomial.eval (tensorToPoint (mapModes U₁ᵀ U₂ᵀ U₃ᵀ T)) (obstructionPoly K H hS) =
    MvPolynomial.eval (tensorToPoint T) (obstructionPoly K H hS) :=
  obstructionPoly_mapModes_lowerUnitriangular H hS hU₁.transpose_isLowerUnitriangular
    hU₂.transpose_isLowerUnitriangular hU₃.transpose_isLowerUnitriangular T
/-- **BI '13 Theorem 4.1 (Highest-Weight Scaling):** Diagonal actions scale `obstructionPoly H`. -/
theorem obstructionPoly_mapModes_diagonal {K : Type*} [CommRing K] {ℓ₁ ℓ₂ ℓ₃ n : Nat}
    (H : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)) (hS : SliceCardLe H n) (α₁ α₂ α₃ : Fin n → K) (T : Tensor3 K n n n) :
    MvPolynomial.eval (tensorToPoint (mapModes (Matrix.diagonal α₁) (Matrix.diagonal α₂) (Matrix.diagonal α₃) T))
    (obstructionPoly K H hS) =
    (∏ r : Fin n, α₁ r ^ marginalWeight1 H r.val) * (∏ r : Fin n, α₂ r ^ marginalWeight2 H r.val) *
    (∏ r : Fin n, α₃ r ^ marginalWeight3 H r.val) * MvPolynomial.eval (tensorToPoint T) (obstructionPoly K H hS) := by
  rw [eval_obstructionPoly_mapModes H hS _ _ _ T]
  have hterm : ∀ φ : H → Fin n × Fin n × Fin n, evalDesign H hS
      (extendZero H fun v => (Matrix.diagonal α₁).mulVec (stdBasisVec (φ v).1))
      (extendZero H fun v => (Matrix.diagonal α₂).mulVec (stdBasisVec (φ v).2.1))
      (extendZero H fun v => (Matrix.diagonal α₃).mulVec (stdBasisVec (φ v).2.2)) =
      (∏ r : Fin n, α₁ r ^ marginalWeight1 H r.val) * (∏ r : Fin n, α₂ r ^ marginalWeight2 H r.val) *
      (∏ r : Fin n, α₃ r ^ marginalWeight3 H r.val) * evalBasis H hS φ := fun φ => by
    rw [evalDesign_congr_on_H hS (fun v hv => by simp [extendZero, hv])
      (fun v hv => by simp [extendZero, hv]) (fun v hv => by simp [extendZero, hv])
      (J₁' := fun v => (Matrix.diagonal α₁).mulVec (extendZero H (fun v => stdBasisVec (φ v).1) v))
      (J₂' := fun v => (Matrix.diagonal α₂).mulVec (extendZero H (fun v => stdBasisVec (φ v).2.1) v))
      (J₃' := fun v => (Matrix.diagonal α₃).mulVec (extendZero H (fun v => stdBasisVec (φ v).2.2) v)),
      evalDesign_mulVec_diagonal H hS α₁ α₂ α₃]; rfl
  simp_rw [hterm, obstructionPoly, map_sum, map_mul, MvPolynomial.eval_C, map_prod,
    MvPolynomial.eval_X, tensorToPoint, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring
/-- **BI '13 Proposition 4.2 (Rank Vanishing):** If `HasBilinearDecomp T r` with `r < χ'(H)`, `f_H(T) = 0`. -/
theorem eval_obstructionPoly_eq_zero_of_bilinearDecomp {K : Type*} [CommRing K] {ℓ₁ ℓ₂ ℓ₃ n r : Nat}
    (H : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)) (hS : SliceCardLe H n) {T : Tensor3 K n n n}
    (hD : HasBilinearDecomp T r) (hr : r < chromaticIndex H) :
    MvPolynomial.eval (tensorToPoint T) (obstructionPoly K H hS) = 0 := by
  obtain ⟨D⟩ := hD; rw [eval_obstructionPoly_of_bilinearDecomp H hS D]; refine Finset.sum_eq_zero fun I _ => ?_
  have hnot := not_properColoring_of_lt_chromaticIndex hr I; rw [isProperColoring_iff_injOn_slices] at hnot
  simp only [not_and_or, not_forall, Classical.not_not, evalDesign] at hnot ⊢
  rcases hnot with ⟨i, p, q, hp, hq, hne, heq⟩ | ⟨j, p, q, hp, hq, hne, heq⟩ | ⟨k, p, q, hp, hq, hne, heq⟩
  · rw [Finset.prod_eq_zero (Finset.mem_univ i) (sliceDet_eq_zero_of_eq (hS.1 i) hp hq
      (fun h => hne (Subtype.ext h)) (by simp [extendZero, p.2, q.2, heq])), zero_mul, zero_mul]
  · rw [Finset.prod_eq_zero (Finset.mem_univ j) (sliceDet_eq_zero_of_eq (hS.2.1 j) hp hq
      (fun h => hne (Subtype.ext h)) (by simp [extendZero, p.2, q.2, heq])), mul_zero, zero_mul]
  · rw [Finset.prod_eq_zero (Finset.mem_univ k) (sliceDet_eq_zero_of_eq (hS.2.2 k) hp hq
      (fun h => hne (Subtype.ext h)) (by simp [extendZero, p.2, q.2, heq])), mul_zero]
/-- **BI '13 Proposition 4.2 (Zariski Vanishing):** `HasZariskiBorderRankLe T r` (`r < χ'(H)`) gives `f_H(T) = 0`. -/
theorem eval_obstructionPoly_eq_zero_of_zariskiBorderRank {K : Type*} [CommRing K] {ℓ₁ ℓ₂ ℓ₃ n r : Nat}
    (H : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)) (hS : SliceCardLe H n) {T : Tensor3 K n n n}
    (hZ : HasZariskiBorderRankLe T r) (hr : r < chromaticIndex H) :
    MvPolynomial.eval (tensorToPoint T) (obstructionPoly K H hS) = 0 :=
  hZ (obstructionPoly K H hS) fun _ hD => eval_obstructionPoly_eq_zero_of_bilinearDecomp H hS hD hr
/-- **BI '13 Prop. 4.2 (Curve Vanishing):** Over infinite `K`, `HasCurveBorderRankLe T r` (`r < χ'(H)`) forces `0`. -/
theorem eval_obstructionPoly_eq_zero_of_curveBorderRank {K : Type*} [Field K] [Infinite K] {ℓ₁ ℓ₂ ℓ₃ n r : Nat}
    (H : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)) (hS : SliceCardLe H n) {T : Tensor3 K n n n}
    (hC : HasCurveBorderRankLe T r) (hr : r < chromaticIndex H) :
    MvPolynomial.eval (tensorToPoint T) (obstructionPoly K H hS) = 0 :=
  eval_obstructionPoly_eq_zero_of_zariskiBorderRank H hS (hasCurveBorderRankLe_implies_zariski hC) hr
/-- Lower bound on `bilinearRank T` from `f_H(T) ≠ 0`. -/
theorem chromaticIndex_le_bilinearRank_of_eval_ne_zero {K : Type*} [CommRing K] {ℓ₁ ℓ₂ ℓ₃ n : Nat}
    (H : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)) (hS : SliceCardLe H n) {T : Tensor3 K n n n}
    (hne : MvPolynomial.eval (tensorToPoint T) (obstructionPoly K H hS) ≠ 0) : chromaticIndex H ≤ bilinearRank T := by
  by_contra hlt; push Not at hlt
  exact hne (eval_obstructionPoly_eq_zero_of_bilinearDecomp H hS (hasBilinearDecomp_bilinearRank T) hlt)
/-- Lower bound on `zariskiBorderRank T` from `f_H(T) ≠ 0`. -/
theorem chromaticIndex_le_zariskiBorderRank_of_eval_ne_zero {K : Type*} [CommRing K] {ℓ₁ ℓ₂ ℓ₃ n : Nat}
    (H : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)) (hS : SliceCardLe H n) {T : Tensor3 K n n n}
    (hne : MvPolynomial.eval (tensorToPoint T) (obstructionPoly K H hS) ≠ 0) :
    chromaticIndex H ≤ zariskiBorderRank T := by
  by_contra hlt; push Not at hlt
  exact hne (eval_obstructionPoly_eq_zero_of_zariskiBorderRank H hS (hasZariskiBorderRankLe_zariskiBorderRank T) hlt)
/-- Lower bound on `curveBorderRank T` from `f_H(T) ≠ 0` over any `[Field K] [Infinite K]`. -/
theorem chromaticIndex_le_curveBorderRank_of_eval_ne_zero {K : Type*} [Field K] [Infinite K] {ℓ₁ ℓ₂ ℓ₃ n : Nat}
    (H : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)) (hS : SliceCardLe H n) {T : Tensor3 K n n n}
    (hne : MvPolynomial.eval (tensorToPoint T) (obstructionPoly K H hS) ≠ 0) :
    chromaticIndex H ≤ curveBorderRank T := by
  by_contra hlt; push Not at hlt
  exact hne (eval_obstructionPoly_eq_zero_of_curveBorderRank H hS (hasCurveBorderRankLe_curveBorderRank T) hlt)
/-- Mode linear maps `(M₁, M₂, M₃)` preserve `HasCurveBorderRankLe`. -/
theorem hasCurveBorderRankLe_mapModes {K : Type*} [CommRing K] {a b c a' b' c' r : Nat}
    (M₁ : Matrix (Fin a') (Fin a) K) (M₂ : Matrix (Fin b') (Fin b) K) (M₃ : Matrix (Fin c') (Fin c) K)
    {T : Tensor3 K a b c} (h : HasCurveBorderRankLe T r) : HasCurveBorderRankLe (mapModes M₁ M₂ M₃ T) r := by
  rcases h with ⟨e, u, v, w, rem, heq⟩
  refine ⟨e, fun t i' => ∑ i, Polynomial.C (M₁ i' i) * u t i, fun t j' => ∑ j, Polynomial.C (M₂ j' j) * v t j,
    fun t k' => ∑ k, Polynomial.C (M₃ k' k) * w t k,
    fun i' j' k' => ∑ i, ∑ j, ∑ k, Polynomial.C (M₁ i' i * M₂ j' j * M₃ k' k) * rem i j k, fun i' j' k' => ?_⟩
  have h1 : ∀ t : Fin r, (∑ i, Polynomial.C (M₁ i' i) * u t i) * (∑ j, Polynomial.C (M₂ j' j) * v t j) *
      (∑ k, Polynomial.C (M₃ k' k) * w t k) = ∑ p : Fin a × Fin b × Fin c,
      Polynomial.C (M₁ i' p.1 * M₂ j' p.2.1 * M₃ k' p.2.2) * (u t p.1 * v t p.2.1 * w t p.2.2) := fun t => by
    rw [Fintype.sum_prod_type]; conv_rhs => arg 2; ext i; rw [Fintype.sum_prod_type]
    conv_lhs => arg 1; rw [Finset.sum_mul]
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_; conv_lhs => arg 1; rw [Finset.mul_sum]
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by simp only [map_mul]; ring
  have hL : (∑ t : Fin r, (∑ i, Polynomial.C (M₁ i' i) * u t i) * (∑ j, Polynomial.C (M₂ j' j) * v t j) *
      (∑ k, Polynomial.C (M₃ k' k) * w t k)) =
      ∑ i, ∑ j, ∑ k, Polynomial.C (M₁ i' i * M₂ j' j * M₃ k' k) * ∑ t, u t i * v t j * w t k := by
    simp_rw [h1]; rw [Finset.sum_comm]; simp only [Fintype.sum_prod_type, Finset.mul_sum]
  rw [hL]; have hsp : ∀ i j k, Polynomial.C (M₁ i' i * M₂ j' j * M₃ k' k) * (∑ t, u t i * v t j * w t k) =
      Polynomial.X ^ e * Polynomial.C (M₁ i' i * M₂ j' j * M₃ k' k * T i j k) +
      Polynomial.X ^ (e + 1) * (Polynomial.C (M₁ i' i * M₂ j' j * M₃ k' k) * rem i j k) := fun i j k => by
    rw [heq i j k]; simp only [map_mul]; ring
  simp_rw [hsp, Finset.sum_add_distrib, ← Finset.mul_sum, mapModes, map_sum]
/-- `curveBorderRank (mapModes M₁ M₂ M₃ T) ≤ curveBorderRank T`. -/
theorem curveBorderRank_mapModes_le {K : Type*} [CommRing K] {a b c a' b' c' : Nat}
    (M₁ : Matrix (Fin a') (Fin a) K) (M₂ : Matrix (Fin b') (Fin b) K) (M₃ : Matrix (Fin c') (Fin c) K)
    (T : Tensor3 K a b c) : curveBorderRank (mapModes M₁ M₂ M₃ T) ≤ curveBorderRank T :=
  curveBorderRank_le_of_hasCurveBorderRankLe
    (hasCurveBorderRankLe_mapModes M₁ M₂ M₃ (hasCurveBorderRankLe_curveBorderRank T))
/-- Mode linear maps `(M₁, M₂, M₃)` preserve `HasZariskiBorderRankLe`. -/
theorem hasZariskiBorderRankLe_mapModes {K : Type*} [CommRing K] {a b c a' b' c' r : Nat}
    (M₁ : Matrix (Fin a') (Fin a) K) (M₂ : Matrix (Fin b') (Fin b) K) (M₃ : Matrix (Fin c') (Fin c) K)
    {T : Tensor3 K a b c} (h : HasZariskiBorderRankLe T r) : HasZariskiBorderRankLe (mapModes M₁ M₂ M₃ T) r := by
  classical
  intro F hF; let subst : (Fin a' × Fin b' × Fin c') → MvPolynomial (Fin a × Fin b × Fin c) K := fun p =>
    ∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c,
      MvPolynomial.C (M₁ p.1 i * M₂ p.2.1 j * M₃ p.2.2 k) * MvPolynomial.X (i, j, k)
  let F' := MvPolynomial.aeval subst F; have hF'_eval : ∀ S : Tensor3 K a b c,
      MvPolynomial.eval (tensorToPoint S) F' = MvPolynomial.eval (tensorToPoint (mapModes M₁ M₂ M₃ S)) F := by
    intro S; let ev : MvPolynomial (Fin a × Fin b × Fin c) K →+* K := MvPolynomial.eval (tensorToPoint S)
    change ev (MvPolynomial.eval₂ MvPolynomial.C subst F) = _; rw [MvPolynomial.hom_eval₂]
    have hcomp : ev.comp MvPolynomial.C = RingHom.id K := by ext x; simp [ev]
    have harg : (fun p => ev (subst p)) = tensorToPoint (mapModes M₁ M₂ M₃ S) := by
      funext p; simp [ev, subst, tensorToPoint, mapModes]
    change MvPolynomial.eval₂ (ev.comp MvPolynomial.C) (fun p => ev (subst p)) F = _; rw [hcomp, harg]; rfl
  rw [← hF'_eval T]; refine h F' fun S hS => ?_; rw [hF'_eval S]; exact hF (mapModes M₁ M₂ M₃ S) (hS.mapModes M₁ M₂ M₃)
/-- `zariskiBorderRank (mapModes M₁ M₂ M₃ T) ≤ zariskiBorderRank T`. -/
theorem zariskiBorderRank_mapModes_le {K : Type*} [CommRing K] {a b c a' b' c' : Nat}
    (M₁ : Matrix (Fin a') (Fin a) K) (M₂ : Matrix (Fin b') (Fin b) K) (M₃ : Matrix (Fin c') (Fin c) K)
    (T : Tensor3 K a b c) : zariskiBorderRank (mapModes M₁ M₂ M₃ T) ≤ zariskiBorderRank T :=
  zariskiBorderRank_le_of_hasZariskiBorderRankLe
    (hasZariskiBorderRankLe_mapModes M₁ M₂ M₃ (hasZariskiBorderRankLe_zariskiBorderRank T))

/-! ## Section 4: Hook Designs, Valid Positive Witnesses, `BI '13` Parity Erratum, & Odd-`m` Bridge -/
/-- The hook parameter `κ = (m² - 1) / 2` for an odd dimension `m ≥ 3`. -/
def hookKappa (m : Nat) : Nat := (m * m - 1) / 2
/-- For every odd `m`, `2 * hookKappa m + 1 = m * m`. -/
theorem two_mul_hookKappa_add_one {m : Nat} (hm : Odd m) : 2 * hookKappa m + 1 = m * m := by
  rcases hm with ⟨k, rfl⟩
  have h : (2 * k + 1) * (2 * k + 1) = 2 * (2 * k * k + 2 * k) + 1 := by ring
  have h1 : (2 * k + 1) * (2 * k + 1) - 1 = 2 * (2 * k * k + 2 * k) := by omega
  simp only [hookKappa, h1, Nat.mul_div_right _ (by decide : 0 < 2)]; ring
/-- For every odd `m ≥ 3`, `4 ≤ hookKappa m`. -/
theorem four_le_hookKappa {m : Nat} (hm : Odd m) (hm3 : 3 ≤ m) : 4 ≤ hookKappa m := by
  have := two_mul_hookKappa_add_one hm; have := Nat.mul_le_mul hm3 hm3; omega
/-- For every odd `m`, `2 * (3 * hookKappa m + 1) = 3 * m ^ 2 - 1`. -/
theorem three_mul_hookKappa_add_one {m : Nat} (hm : Odd m) : 2 * (3 * hookKappa m + 1) = 3 * m ^ 2 - 1 := by
  have h1 := two_mul_hookKappa_add_one hm; have h2 : m ^ 2 = m * m := by ring
  omega
/-- The **3-dimensional hook design `H_κ`** inside `Fin (κ + 1)^3`: points with `≥ 2` zero coords (`BI '13` §4.4). -/
def hookDesign (κ : Nat) : Finset (Fin (κ + 1) × Fin (κ + 1) × Fin (κ + 1)) :=
  insert (0, 0, 0)
    ((Finset.univ.image fun i : Fin κ => (i.succ, (0 : Fin (κ + 1)), (0 : Fin (κ + 1)))) ∪
      (Finset.univ.image fun j : Fin κ => ((0 : Fin (κ + 1)), j.succ, (0 : Fin (κ + 1)))) ∪
      (Finset.univ.image fun k : Fin κ => ((0 : Fin (κ + 1)), (0 : Fin (κ + 1)), k.succ)))
/-- Membership characterization of `hookDesign κ`: at least two coordinates equal `0`. -/
theorem mem_hookDesign_iff {κ : Nat} (p : Fin (κ + 1) × Fin (κ + 1) × Fin (κ + 1)) :
    p ∈ hookDesign κ ↔ (p.1 = 0 ∧ p.2.1 = 0) ∨ (p.1 = 0 ∧ p.2.2 = 0) ∨ (p.2.1 = 0 ∧ p.2.2 = 0) := by
  rcases p with ⟨a, b, c⟩
  simp only [hookDesign, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
    true_and, Prod.mk.injEq]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases h with ⟨rfl, rfl, rfl⟩ | ((⟨i, rfl, rfl, rfl⟩ | ⟨j, rfl, rfl, rfl⟩) | ⟨k, rfl, rfl, rfl⟩) <;> simp
  · rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
    · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨c', rfl⟩
      · exact Or.inl ⟨rfl, rfl, rfl⟩
      · exact Or.inr (Or.inr ⟨c', rfl, rfl, rfl⟩)
      · exact Or.inr (Or.inl (Or.inr ⟨b', rfl, rfl, rfl⟩))
      · rcases h with ⟨_, h0⟩ | ⟨_, h0⟩ | ⟨h0, _⟩ <;> exact absurd h0 (Fin.succ_ne_zero _)
    · rcases h with ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨rfl, rfl⟩
      · exact absurd ha (Fin.succ_ne_zero a')
      · exact absurd ha (Fin.succ_ne_zero a')
      · exact Or.inr (Or.inl (Or.inl ⟨a', rfl, rfl, rfl⟩))
/-- Exact card `2 * κ + 1` on the `0`-th `1`-slice of `hookDesign κ`. -/
theorem slice1_hookDesign_zero (κ : Nat) : slice1 (hookDesign κ) 0 = insert (0, 0, 0)
    ((Finset.univ.image fun j : Fin κ => ((0 : Fin (κ + 1)), j.succ, (0 : Fin (κ + 1)))) ∪
    (Finset.univ.image fun k : Fin κ => ((0 : Fin (κ + 1)), (0 : Fin (κ + 1)), k.succ))) := by
  ext ⟨a, b, c⟩; simp only [slice1, Finset.mem_filter, mem_hookDesign_iff, Finset.mem_insert,
    Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
  refine ⟨fun ⟨h, ha⟩ => ?_, fun h => ?_⟩
  · subst ha; rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨c', rfl⟩
    · exact Or.inl ⟨rfl, rfl, rfl⟩
    · exact Or.inr (Or.inr ⟨c', rfl, rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨b', rfl, rfl, rfl⟩)
    · rcases h with ⟨_, h0⟩ | ⟨_, h0⟩ | ⟨h0, _⟩ <;> exact absurd h0 (Fin.succ_ne_zero _)
  · rcases h with ⟨rfl, rfl, rfl⟩ | ⟨j, rfl, rfl, rfl⟩ | ⟨k, rfl, rfl, rfl⟩ <;> simp
private lemma card_insert_two_disjoint_images {α : Type*} [DecidableEq α] {κ : Nat} (x₀ : α) (f g : Fin κ → α)
    (hf : Function.Injective f) (hg : Function.Injective g) (hfg : ∀ i j, f i ≠ g j)
    (h0f : ∀ i, f i ≠ x₀) (h0g : ∀ j, g j ≠ x₀) :
    (insert x₀ ((Finset.univ.image f) ∪ (Finset.univ.image g))).card = 2 * κ + 1 := by
  have hdisj : Disjoint (Finset.univ.image f) (Finset.univ.image g) := Finset.disjoint_left.mpr fun _ ha hb => by
    rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩; rcases Finset.mem_image.mp hb with ⟨j, _, hj⟩; exact hfg i j hj.symm
  have h0 : x₀ ∉ Finset.univ.image f ∪ Finset.univ.image g := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    rintro (⟨i, hi⟩ | ⟨j, hj⟩) <;> first | exact h0f i hi | exact h0g j hj
  rw [Finset.card_insert_of_notMem h0, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ hf, Finset.card_image_of_injective _ hg, Finset.card_fin]; omega
/-- Exact card `2 * κ + 1` on `slice1 (hookDesign κ) 0`. -/
theorem slice1_hookDesign_zero_card (κ : Nat) : (slice1 (hookDesign κ) 0).card = 2 * κ + 1 :=
  slice1_hookDesign_zero κ ▸ card_insert_two_disjoint_images (0, 0, 0)
    (fun j : Fin κ => ((0 : Fin (κ + 1)), j.succ, (0 : Fin (κ + 1))))
    (fun k : Fin κ => ((0 : Fin (κ + 1)), (0 : Fin (κ + 1)), k.succ))
    (fun _ _ h => Fin.succ_injective _ (congrArg (·.2.1) h)) (fun _ _ h => Fin.succ_injective _ (congrArg (·.2.2) h))
    (fun _ k h => Fin.succ_ne_zero k (congrArg (·.2.2) h).symm)
    (fun j h => Fin.succ_ne_zero j (congrArg (·.2.1) h)) (fun k h => Fin.succ_ne_zero k (congrArg (·.2.2) h))
/-- Every nonzero `1`-slice of `hookDesign κ` is a singleton `{(i, 0, 0)}`. -/
theorem slice1_hookDesign_ne_zero {κ : Nat} {i : Fin (κ + 1)} (hi : i ≠ 0) :
    slice1 (hookDesign κ) i = {(i, 0, 0)} := by
  ext ⟨a, b, c⟩; simp only [slice1, Finset.mem_filter, mem_hookDesign_iff, Finset.mem_singleton, Prod.mk.injEq]
  refine ⟨fun ⟨h, ha⟩ => by subst ha; rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨rfl, rfl⟩ <;>
    first | exact absurd h0 hi | exact ⟨rfl, rfl, rfl⟩, fun ⟨ha, hb, hc⟩ => by
    subst ha hb hc; exact ⟨Or.inr (Or.inr ⟨rfl, rfl⟩), rfl⟩⟩
/-- `hookDesign κ` has exact cardinality `3 * κ + 1`. -/
theorem hookDesign_card (κ : Nat) : (hookDesign κ).card = 3 * κ + 1 := by
  rw [card_eq_sum_slice1, Fin.sum_univ_succ, slice1_hookDesign_zero_card,
    Finset.sum_congr rfl fun i _ => by rw [slice1_hookDesign_ne_zero (Fin.succ_ne_zero i), Finset.card_singleton],
    Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]; omega
/-- Exact description of `slice2 (hookDesign κ) 0`. -/
theorem slice2_hookDesign_zero (κ : Nat) : slice2 (hookDesign κ) 0 = insert (0, 0, 0)
    ((Finset.univ.image fun i : Fin κ => (i.succ, (0 : Fin (κ + 1)), (0 : Fin (κ + 1)))) ∪
    (Finset.univ.image fun k : Fin κ => ((0 : Fin (κ + 1)), (0 : Fin (κ + 1)), k.succ))) := by
  ext ⟨a, b, c⟩; simp only [slice2, Finset.mem_filter, mem_hookDesign_iff, Finset.mem_insert,
    Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
  refine ⟨fun ⟨h, hb⟩ => ?_, fun h => ?_⟩
  · subst hb; rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨c', rfl⟩
    · exact Or.inl ⟨rfl, rfl, rfl⟩
    · exact Or.inr (Or.inr ⟨c', rfl, rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨a', rfl, rfl, rfl⟩)
    · rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0⟩ <;> exact absurd h0 (Fin.succ_ne_zero _)
  · rcases h with ⟨rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨k, rfl, rfl, rfl⟩ <;> simp
/-- Exact card `2 * κ + 1` on `slice2 (hookDesign κ) 0`. -/
theorem slice2_hookDesign_zero_card (κ : Nat) : (slice2 (hookDesign κ) 0).card = 2 * κ + 1 :=
  slice2_hookDesign_zero κ ▸ card_insert_two_disjoint_images (0, 0, 0)
    (fun i : Fin κ => (i.succ, (0 : Fin (κ + 1)), (0 : Fin (κ + 1))))
    (fun k : Fin κ => ((0 : Fin (κ + 1)), (0 : Fin (κ + 1)), k.succ))
    (fun _ _ h => Fin.succ_injective _ (congrArg Prod.fst h)) (fun _ _ h => Fin.succ_injective _ (congrArg (·.2.2) h))
    (fun i _ h => Fin.succ_ne_zero i (congrArg Prod.fst h))
    (fun i h => Fin.succ_ne_zero i (congrArg Prod.fst h)) (fun k h => Fin.succ_ne_zero k (congrArg (·.2.2) h))
/-- Every nonzero `2`-slice of `hookDesign κ` is a singleton `{(0, j, 0)}`. -/
theorem slice2_hookDesign_ne_zero {κ : Nat} {j : Fin (κ + 1)} (hj : j ≠ 0) :
    slice2 (hookDesign κ) j = {(0, j, 0)} := by
  ext ⟨a, b, c⟩; simp only [slice2, Finset.mem_filter, mem_hookDesign_iff, Finset.mem_singleton, Prod.mk.injEq]
  refine ⟨fun ⟨h, hb⟩ => by subst hb; rcases h with ⟨_, h0⟩ | ⟨rfl, rfl⟩ | ⟨h0, _⟩ <;>
    first | exact absurd h0 hj | exact ⟨rfl, rfl, rfl⟩, fun ⟨ha, hb, hc⟩ => by
    subst ha hb hc; exact ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), rfl⟩⟩
/-- Exact description of `slice3 (hookDesign κ) 0`. -/
theorem slice3_hookDesign_zero (κ : Nat) : slice3 (hookDesign κ) 0 = insert (0, 0, 0)
    ((Finset.univ.image fun i : Fin κ => (i.succ, (0 : Fin (κ + 1)), (0 : Fin (κ + 1)))) ∪
    (Finset.univ.image fun j : Fin κ => ((0 : Fin (κ + 1)), j.succ, (0 : Fin (κ + 1))))) := by
  ext ⟨a, b, c⟩; simp only [slice3, Finset.mem_filter, mem_hookDesign_iff, Finset.mem_insert,
    Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
  refine ⟨fun ⟨h, hc⟩ => ?_, fun h => ?_⟩
  · subst hc; rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
    · exact Or.inl ⟨rfl, rfl, rfl⟩
    · exact Or.inr (Or.inr ⟨b', rfl, rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨a', rfl, rfl, rfl⟩)
    · rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;> exact absurd h0 (Fin.succ_ne_zero _)
  · rcases h with ⟨rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨j, rfl, rfl, rfl⟩ <;> simp
/-- Exact card `2 * κ + 1` on `slice3 (hookDesign κ) 0`. -/
theorem slice3_hookDesign_zero_card (κ : Nat) : (slice3 (hookDesign κ) 0).card = 2 * κ + 1 :=
  slice3_hookDesign_zero κ ▸ card_insert_two_disjoint_images (0, 0, 0)
    (fun i : Fin κ => (i.succ, (0 : Fin (κ + 1)), (0 : Fin (κ + 1))))
    (fun j : Fin κ => ((0 : Fin (κ + 1)), j.succ, (0 : Fin (κ + 1))))
    (fun _ _ h => Fin.succ_injective _ (congrArg Prod.fst h)) (fun _ _ h => Fin.succ_injective _ (congrArg (·.2.1) h))
    (fun i _ h => Fin.succ_ne_zero i (congrArg Prod.fst h))
    (fun i h => Fin.succ_ne_zero i (congrArg Prod.fst h)) (fun j h => Fin.succ_ne_zero j (congrArg (·.2.1) h))
/-- Every nonzero `3`-slice of `hookDesign κ` is a singleton `{(0, 0, k)}`. -/
theorem slice3_hookDesign_ne_zero {κ : Nat} {k : Fin (κ + 1)} (hk : k ≠ 0) :
    slice3 (hookDesign κ) k = {(0, 0, k)} := by
  ext ⟨a, b, c⟩; simp only [slice3, Finset.mem_filter, mem_hookDesign_iff, Finset.mem_singleton, Prod.mk.injEq]
  refine ⟨fun ⟨h, hc⟩ => by subst hc; rcases h with ⟨rfl, rfl⟩ | ⟨_, h0⟩ | ⟨_, h0⟩ <;>
    first | exact ⟨rfl, rfl, rfl⟩ | exact absurd h0 hk, fun ⟨ha, hb, hc⟩ => by
    subst ha hb hc; exact ⟨Or.inl ⟨rfl, rfl⟩, rfl⟩⟩
/-- `hookDesign κ` satisfies `SliceCardLe (hookDesign κ) (2 * κ + 1)`. -/
theorem hookDesign_sliceCardLe (κ : Nat) : SliceCardLe (hookDesign κ) (2 * κ + 1) := by
  refine ⟨fun i => ?_, fun j => ?_, fun k => ?_⟩
  · by_cases hi : i = 0
    · subst hi; exact le_of_eq (slice1_hookDesign_zero_card κ)
    · rw [slice1_hookDesign_ne_zero hi, Finset.card_singleton]; omega
  · by_cases hj : j = 0
    · subst hj; exact le_of_eq (slice2_hookDesign_zero_card κ)
    · rw [slice2_hookDesign_ne_zero hj, Finset.card_singleton]; omega
  · by_cases hk : k = 0
    · subst hk; exact le_of_eq (slice3_hookDesign_zero_card κ)
    · rw [slice3_hookDesign_ne_zero hk, Finset.card_singleton]; omega
/-- `SliceCardLe (hookDesign (hookKappa m)) (m * m)` for every odd `m`. -/
theorem hookDesign_odd_sliceCardLe {m : Nat} (hm : Odd m) : SliceCardLe (hookDesign (hookKappa m)) (m * m) :=
  two_mul_hookKappa_add_one hm ▸ hookDesign_sliceCardLe (hookKappa m)
/-- Every two points of `hookDesign κ` share at least one coordinate equal to `0` (`K_{3κ+1}`). -/
theorem hookDesign_shareSlice {κ : Nat} {p q : Fin (κ + 1) × Fin (κ + 1) × Fin (κ + 1)}
    (hp : p ∈ hookDesign κ) (hq : q ∈ hookDesign κ) : ShareSlice p q := by
  rw [mem_hookDesign_iff] at hp hq
  rcases hp with ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h3⟩ <;> rcases hq with ⟨g1, g2⟩ | ⟨g1, g3⟩ | ⟨g2, g3⟩ <;>
    simp_all [ShareSlice]
/-- Every proper coloring of `hookDesign κ` is injective, so `chromaticIndex (hookDesign κ) = 3 * κ + 1`. -/
theorem hookDesign_chromaticIndex (κ : Nat) : chromaticIndex (hookDesign κ) = 3 * κ + 1 := by
  classical
  let e := (hookDesign κ).equivFin.trans (finCongr (hookDesign_card κ))
  have hcol : IsProperColoring (hookDesign κ) (3 * κ + 1) e := fun _ _ hne _ h => hne (e.injective h)
  have hle : ∀ r, (∃ c, IsProperColoring (hookDesign κ) r c) → 3 * κ + 1 ≤ r := fun r ⟨c, hc⟩ => by
    simpa [Fintype.card_coe, hookDesign_card κ] using Fintype.card_le_of_injective c fun p q hpq => by
      by_contra hne; exact hc p q hne (hookDesign_shareSlice p.2 q.2) hpq
  unfold chromaticIndex
  exact le_antisymm (Nat.find_min' (exists_properColoring (hookDesign κ)) ⟨e, hcol⟩)
    (hle _ (Nat.find_spec (exists_properColoring (hookDesign κ))))
/-- Conditional border-rank lower bound for `hookDesign κ`: whenever `f_{H_κ}(T) ≠ 0`, `3 * κ + 1` bounds rank. -/
theorem hookDesign_borderRank_lb_of_eval_ne_zero {K : Type*} [Field K] [Infinite K]
    (κ : Nat) {T : Tensor3 K (2 * κ + 1) (2 * κ + 1) (2 * κ + 1)}
    (hne : MvPolynomial.eval (tensorToPoint T) (obstructionPoly K (hookDesign κ) (hookDesign_sliceCardLe κ)) ≠ 0) :
    3 * κ + 1 ≤ curveBorderRank T ∧ 3 * κ + 1 ≤ zariskiBorderRank T ∧ 3 * κ + 1 ≤ bilinearRank T := by
  have hchi := hookDesign_chromaticIndex κ; exact ⟨hchi ▸ chromaticIndex_le_curveBorderRank_of_eval_ne_zero _ _ hne,
    hchi ▸ chromaticIndex_le_zariskiBorderRank_of_eval_ne_zero _ _ hne,
    hchi ▸ chromaticIndex_le_bilinearRank_of_eval_ne_zero _ _ hne⟩
/-- Swapping modes `2` and `3` of a 3-tensor. -/
def swapModes23 {K : Type*} {a b c : Nat} (T : Tensor3 K a b c) : Tensor3 K a c b := fun i k j => T i j k
private def hookFlipCoord {κ : Nat} : (Fin (κ + 1) × Fin (κ + 1) × Fin (κ + 1)) ≃
    (Fin (κ + 1) × Fin (κ + 1) × Fin (κ + 1)) :=
  ⟨fun p => (p.1, p.2.2, p.2.1), fun p => (p.1, p.2.2, p.2.1), fun ⟨_, _, _⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩
private lemma hookFlipCoord_mem {κ : Nat} {p : Fin (κ + 1) × Fin (κ + 1) × Fin (κ + 1)} :
    hookFlipCoord p ∈ hookDesign κ ↔ p ∈ hookDesign κ := by simp only [hookFlipCoord, mem_hookDesign_iff]; tauto
private def hookFlipH (κ : Nat) : ↥(hookDesign κ) ≃ ↥(hookDesign κ) :=
  ⟨fun v => ⟨hookFlipCoord v.1, hookFlipCoord_mem.mpr v.2⟩, fun v => ⟨hookFlipCoord v.1, hookFlipCoord_mem.mpr v.2⟩,
   fun v => Subtype.ext (hookFlipCoord.left_inv v.1), fun v => Subtype.ext (hookFlipCoord.right_inv v.1)⟩
private def valFlip23 (n : Nat) : (Fin n × Fin n × Fin n) ≃ (Fin n × Fin n × Fin n) :=
  ⟨fun q => (q.1, q.2.2, q.2.1), fun q => (q.1, q.2.2, q.2.1), fun ⟨_, _, _⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩
private lemma slice2_map_hookFlip {κ : Nat} (j : Fin (κ + 1)) :
    (slice2 (hookDesign κ) j).map hookFlipCoord.toEmbedding = slice3 (hookDesign κ) j := by
  ext ⟨a, b, c⟩
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, slice2, slice3, Finset.mem_filter, hookFlipCoord, Equiv.coe_fn_mk]
  constructor
  · rintro ⟨⟨a', b', c'⟩, ⟨hmem, hb'⟩, heq⟩; simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, hb''⟩; rw [← hb'']
    exact ⟨(mem_hookDesign_iff (a', c', b')).mpr (by have := (mem_hookDesign_iff (a', b', c')).mp hmem; tauto), hb'⟩
  · rintro ⟨hmem, hc⟩; rw [← hc]
    refine ⟨(a, c, b), ⟨(mem_hookDesign_iff (a, c, b)).mpr ?_, rfl⟩, rfl⟩
    have := (mem_hookDesign_iff (a, b, c)).mp hmem; tauto
private lemma ptLe_hookFlip_slice2 {κ : Nat} {j : Fin (κ + 1)} {p q : Fin (κ + 1) × Fin (κ + 1) × Fin (κ + 1)}
    (hp : p ∈ slice2 (hookDesign κ) j) (hq : q ∈ slice2 (hookDesign κ) j) :
    ptLe p q ↔ ptLe (hookFlipCoord p) (hookFlipCoord q) := by
  by_cases hj : j = 0
  · subst hj; rcases p with ⟨pa, pb, pc⟩; rcases q with ⟨qa, qb, qc⟩
    have hpb : pb = 0 := (Finset.mem_filter.mp hp).2; have hqb : qb = 0 := (Finset.mem_filter.mp hq).2
    subst hpb; subst hqb; simp only [ptLe, ptRank, hookFlipCoord, Equiv.coe_fn_mk, Fin.val_zero, add_zero]
    have hlt_sq : ∀ x : Fin (κ + 1), x.val * (κ + 1) < (κ + 1) ^ 2 := fun x => by
      simpa [pow_two] using Nat.mul_lt_mul_of_pos_right x.isLt (Nat.succ_pos κ)
    have hlt_lin : ∀ x : Fin (κ + 1), x.val < (κ + 1) ^ 2 := fun x =>
      lt_of_lt_of_le x.isLt (Nat.le_self_pow (by decide) _ : κ + 1 ≤ (κ + 1) ^ 2)
    rcases lt_trichotomy pa.val qa.val with hlt | heq | hgt
    · have h1 := Nat.mul_le_mul_right ((κ + 1) * (κ + 1)) hlt
      have h2 := hlt_lin pc; have h3 := hlt_sq pc; simp only [pow_two] at h2 h3
      exact iff_of_true (by nlinarith) (by nlinarith)
    · simp only [heq, add_le_add_iff_left, Nat.mul_le_mul_right_iff (Nat.succ_pos κ)]
    · have h1 := Nat.mul_le_mul_right ((κ + 1) * (κ + 1)) hgt
      have h2 := hlt_lin qc; have h3 := hlt_sq qc; simp only [pow_two] at h2 h3
      exact iff_of_false (by nlinarith) (by nlinarith)
  · rw [slice2_hookDesign_ne_zero hj, Finset.mem_singleton] at hp hq; subst hp; subst hq; simp [ptLe]
private lemma sliceElem_slice3_eq_hookFlip {κ : Nat} (j : Fin (κ + 1))
    (c : Fin (slice3 (hookDesign κ) j).card) (c' : Fin (slice2 (hookDesign κ) j).card) (hc : c'.val = c.val) :
    sliceElem (slice3 (hookDesign κ) j) c = hookFlipCoord (sliceElem (slice2 (hookDesign κ) j) c') := by
  have hsort : ((slice2 (hookDesign κ) j).sort ptLe).map hookFlipCoord = (slice3 (hookDesign κ) j).sort ptLe := by
    rw [← slice2_map_hookFlip j]
    simpa [Equiv.coe_toEmbedding] using Finset.map_sort (r := ptLe) (r' := ptLe)
      (f := hookFlipCoord.toEmbedding) (s := slice2 (hookDesign κ) j) fun _ ha _ hb => ptLe_hookFlip_slice2 ha hb
  have helem : ((slice3 (hookDesign κ) j).sort ptLe)[c.val]'(by rw [Finset.length_sort]; exact c.isLt) =
      (((slice2 (hookDesign κ) j).sort ptLe).map hookFlipCoord)[c'.val]'(by
        rw [List.length_map, Finset.length_sort]; exact c'.isLt) := by simp only [hsort, hc]
  simp only [sliceElem, sliceEquiv, sliceList, Equiv.ofBijective_apply]; rw [helem, List.getElem_map]
private lemma prod_disjoint_swaps_act {α : Type*} [DecidableEq α] (σ : Equiv.Perm α) (hinv : ∀ x, σ (σ x) = x)
    (ps : List α) (hnd : ps.Nodup) (hdisj : ∀ p ∈ ps, ∀ q ∈ ps, p ≠ σ q) (x : α) :
    ((ps.map fun p => Equiv.swap p (σ p)).prod x) = if x ∈ ps ∨ σ x ∈ ps then σ x else x := by
  induction ps with
  | nil => simp
  | cons p rest ih =>
      rw [List.nodup_cons] at hnd; have hdisj_r : ∀ a ∈ rest, ∀ b ∈ rest, a ≠ σ b :=
        fun a ha b hb => hdisj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
      simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, ih hnd.2 hdisj_r]
      by_cases hx_r : x ∈ rest ∨ σ x ∈ rest
      · have hne1 : σ x ≠ p := fun heq => hx_r.elim
          (fun hm => hdisj p List.mem_cons_self x (List.mem_cons_of_mem _ hm) heq.symm) (fun hm => hnd.1 (heq ▸ hm))
        have hne2 : σ x ≠ σ p := fun heq => by
          have hxp := σ.injective heq; subst hxp
          exact hx_r.elim hnd.1 (fun hm => hdisj x List.mem_cons_self (σ x) (List.mem_cons_of_mem _ hm) (hinv x).symm)
        simp only [hx_r, hx_r.elim (Or.inl ∘ List.mem_cons_of_mem _) (Or.inr ∘ List.mem_cons_of_mem _),
          ↓reduceIte, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      · simp only [hx_r, ↓reduceIte]; by_cases hxp : x = p
        · subst hxp; simp only [Or.inl List.mem_cons_self, ↓reduceIte, Equiv.swap_apply_left]
        · by_cases hxsp : x = σ p
          · subst hxsp; rw [hinv p]; simp only [Or.inr List.mem_cons_self, ↓reduceIte, Equiv.swap_apply_right]
          · have hnr : ¬ (x ∈ p :: rest ∨ σ x ∈ p :: rest) := by
              rintro (hm | hm) <;> rcases List.mem_cons.mp hm with heq | hr
              · exact hxp heq
              · exact hx_r (Or.inl hr)
              · exact hxsp (by rw [← hinv x, heq])
              · exact hx_r (Or.inr hr)
            simp only [hnr, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne hxp hxsp]
private lemma slice1_hookDesign_zero_perm_sign (κ : Nat) :
    let e := slice1 (hookDesign κ) 0; ∃ τ : Equiv.Perm (Fin e.card),
      (∀ c, sliceElem e (τ c) = hookFlipCoord (sliceElem e c)) ∧ Equiv.Perm.sign τ = (-1 : ℤˣ) ^ κ := by
  classical
  intro e; let σ : Equiv.Perm (Fin (κ + 1) × Fin (κ + 1) × Fin (κ + 1)) := hookFlipCoord
  have hstab : ∀ v, σ v ∈ e ↔ v ∈ e := fun v => by
    simp only [e, σ, slice1, Finset.mem_filter, hookFlipCoord, Equiv.coe_fn_mk, mem_hookDesign_iff]; tauto
  let σe : Equiv.Perm e := ⟨fun v => ⟨σ v.1, (hstab v.1).mpr v.2⟩,
    fun v => ⟨σ.symm v.1, (hstab (σ.symm v.1)).mp (by simp [v.2])⟩,
    fun v => Subtype.ext (σ.symm_apply_apply v.1), fun v => Subtype.ext (σ.apply_symm_apply v.1)⟩
  let ps : List e := (List.finRange κ).map fun k => ⟨((0 : Fin (κ + 1)), (0 : Fin (κ + 1)), k.succ),
    by simp [e, slice1_hookDesign_zero]⟩
  have hnd : ps.Nodup := (List.nodup_finRange κ).map fun a b h =>
    Fin.succ_injective _ (congrArg (fun x : e => x.1.2.2) h)
  have hdisj : ∀ a ∈ ps, ∀ b ∈ ps, a ≠ σe b := fun a ha b hb heq => by
    rcases List.mem_map.mp ha with ⟨_, _, rfl⟩; rcases List.mem_map.mp hb with ⟨k₂, _, rfl⟩
    exact Fin.succ_ne_zero k₂ (congrArg (fun x : e => x.1.2.1) heq).symm
  have hσe_eq : σe = (ps.map fun p => Equiv.swap p (σe p)).prod := Equiv.Perm.ext fun x => by
    rw [prod_disjoint_swaps_act σe (fun x => Subtype.ext (hookFlipCoord.left_inv x.1)) ps hnd hdisj x]
    rcases x with ⟨⟨a, b, c⟩, hx⟩; have hmem := hx; dsimp only [e] at hmem; rw [slice1_hookDesign_zero] at hmem
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨j, hj⟩ | ⟨k, hk⟩
    · have hnr : ¬ ((⟨(0, 0, 0), hx⟩ : e) ∈ ps ∨ σe ⟨(0, 0, 0), hx⟩ ∈ ps) := by
        rintro (hm | hm) <;> rcases List.mem_map.mp hm with ⟨k, _, hk'⟩ <;>
          exact Fin.succ_ne_zero k (congrArg (fun y : e => y.1.2.2) hk')
      simp only [hnr, ↓reduceIte]; exact Subtype.ext rfl
    · have hmem' : (⟨(a, b, c), hx⟩ : e) ∈ ps ∨ σe ⟨(a, b, c), hx⟩ ∈ ps :=
        Or.inr (List.mem_map.mpr ⟨j, List.mem_finRange j, Subtype.ext (Prod.ext hj.1 (Prod.ext hj.2.2 hj.2.1))⟩)
      simp only [hmem', ↓reduceIte]
    · have hmem' : (⟨(a, b, c), hx⟩ : e) ∈ ps ∨ σe ⟨(a, b, c), hx⟩ ∈ ps :=
        Or.inl (List.mem_map.mpr ⟨k, List.mem_finRange k, Subtype.ext (Prod.ext hk.1 (Prod.ext hk.2.1 hk.2.2))⟩)
      simp only [hmem', ↓reduceIte]
  have hsign : Equiv.Perm.sign (ps.map fun p => Equiv.swap p (σe p)).prod = (-1 : ℤˣ) ^ κ := by
    rw [Equiv.Perm.sign_prod_list_swap]
    · simp [ps]
    · intro g hg; rcases List.mem_map.mp hg with ⟨p, hp, rfl⟩; exact ⟨p, σe p, hdisj p hp p hp, rfl⟩
  exact ⟨(sliceEquiv e).symm.permCongr σe, fun c => by simp [sliceElem, σe, Equiv.permCongr_apply, σ],
    by rw [Equiv.Perm.sign_permCongr, hσe_eq, hsign]⟩
/-- **Mode `(2 ↔ 3)` Parity on `hookDesign κ`:** Swapping modes `2` and `3` scales `f_{H_κ}(T)` by `(-1) ^ κ`. -/
theorem eval_obstructionPoly_swapModes23_hookDesign {K : Type*} [CommRing K] (κ : Nat)
    (T : Tensor3 K (2 * κ + 1) (2 * κ + 1) (2 * κ + 1)) :
    MvPolynomial.eval (tensorToPoint (swapModes23 T)) (obstructionPoly K (hookDesign κ) (hookDesign_sliceCardLe κ)) =
    (-1 : K) ^ κ * MvPolynomial.eval (tensorToPoint T)
    (obstructionPoly K (hookDesign κ) (hookDesign_sliceCardLe κ)) := by
  let H := hookDesign κ; let hS := hookDesign_sliceCardLe κ; let n := 2 * κ + 1
  let e_H := hookFlipH κ; let e_V := valFlip23 n; let Φ : (H → Fin n × Fin n × Fin n) ≃ (H → Fin n × Fin n × Fin n) :=
    ⟨fun φ v => e_V (φ (e_H v)), fun ψ v => e_V.symm (ψ (e_H.symm v)),
     fun φ => funext fun v => by simp [e_H, e_V], fun ψ => funext fun v => by simp [e_H, e_V]⟩
  have hbasis : ∀ φ : H → Fin n × Fin n × Fin n, evalBasis H hS (Φ φ) = (-1 : K) ^ κ * evalBasis H hS φ := fun φ => by
    simp only [evalBasis, evalDesign]; let J₁ := extendZero H fun v => stdBasisVec (F := K) (φ v).1
    let J₂ := extendZero H fun v => stdBasisVec (F := K) (φ v).2.1
    let J₃ := extendZero H fun v => stdBasisVec (F := K) (φ v).2.2
    let J₁' := extendZero H fun v => stdBasisVec (F := K) (Φ φ v).1
    let J₂' := extendZero H fun v => stdBasisVec (F := K) (Φ φ v).2.1
    let J₃' := extendZero H fun v => stdBasisVec (F := K) (Φ φ v).2.2
    have h1_zero : sliceDet (slice1 H 0) (hS.1 0) J₁' = (-1 : K) ^ κ * sliceDet (slice1 H 0) (hS.1 0) J₁ := by
      have hcongr : sliceMatrix (slice1 H 0) (hS.1 0) J₁' = sliceMatrix (slice1 H 0) (hS.1 0) (J₁ ∘ hookFlipCoord) := by
        ext r c; have hm := (Finset.mem_filter.mp (sliceElem_mem (slice1 H 0) c)).1
        have hm' : hookFlipCoord (sliceElem (slice1 H 0) c) ∈ H := hookFlipCoord_mem.mpr hm
        rw [sliceMatrix, sliceMatrix, Function.comp_apply]
        dsimp only [J₁', J₁, extendZero, Φ, e_H, hookFlipH, e_V, valFlip23, Equiv.coe_fn_mk]
        simp only [hm, hm', ↓reduceDIte]; rfl
      obtain ⟨τ, hτ_eq, hsign⟩ := slice1_hookDesign_zero_perm_sign κ
      have hstab : ∀ v, hookFlipCoord v ∈ slice1 H 0 ↔ v ∈ slice1 H 0 := fun v => by
        simp only [H, slice1, Finset.mem_filter, hookFlipCoord, Equiv.coe_fn_mk, mem_hookDesign_iff]; tauto
      obtain ⟨τ', hτ'_eq, hdet⟩ := sliceDet_comp_perm_stabilizing (hS.1 0) J₁ hookFlipCoord hstab
      have hτ_eq' : τ' = τ := Equiv.Perm.ext fun c => sliceElem_injective _ (by rw [hτ'_eq c, hτ_eq c])
      have hpow : ∀ k : Nat, ((((-1 : ℤˣ) ^ k : ℤˣ) : ℤ) : K) = (-1 : K) ^ k := fun k => by
        induction k with | zero => simp | succ k => simp [pow_succ]
      rw [sliceDet, hcongr, ← sliceDet, hdet, hτ_eq', hsign, hpow κ]
    have h1_ne : ∀ i : Fin (κ + 1), i ≠ 0 →
        sliceDet (slice1 H i) (hS.1 i) J₁' = sliceDet (slice1 H i) (hS.1 i) J₁ := fun i hi => by
      have hcongr : sliceMatrix (slice1 H i) (hS.1 i) J₁' = sliceMatrix (slice1 H i) (hS.1 i) J₁ := by
        ext r c
        have hm := Finset.mem_singleton.mp (by simpa [H, slice1_hookDesign_ne_zero hi] using sliceElem_mem _ c)
        have hmH := (Finset.mem_filter.mp (sliceElem_mem (slice1 H i) c)).1
        have hfix : hookFlipH κ ⟨sliceElem (slice1 H i) c, hmH⟩ = ⟨sliceElem (slice1 H i) c, hmH⟩ :=
          Subtype.ext (by simp only [hookFlipH, Equiv.coe_fn_mk]; rw [hm]; rfl)
        simp only [sliceMatrix, J₁', J₁, extendZero, hmH, ↓reduceDIte, Φ, e_H, hfix, e_V, valFlip23, Equiv.coe_fn_mk]
      simp [sliceDet, hcongr]
    have hprod1 : (∏ i : Fin (κ + 1), sliceDet (slice1 H i) (hS.1 i) J₁') =
        (-1 : K) ^ κ * ∏ i : Fin (κ + 1), sliceDet (slice1 H i) (hS.1 i) J₁ := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ 0),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin (κ + 1))), h1_zero,
        Finset.prod_congr rfl fun i hi => h1_ne i (Finset.mem_erase.mp hi).1, mul_assoc]
    have hflip_sl : ∀ (e e' : Finset (Fin (κ + 1) × Fin (κ + 1) × Fin (κ + 1))) (hc : e.card ≤ n) (hc' : e'.card ≤ n)
        (J J' : (Fin (κ + 1) × Fin (κ + 1) × Fin (κ + 1)) → Fin n → K) (heq : e.card = e'.card),
        (∀ (c : Fin e.card) (r : Fin e.card), J' (sliceElem e c) ⟨r.val, lt_of_lt_of_le r.isLt hc⟩ =
          J (sliceElem e' (finCongr heq c)) ⟨r.val, lt_of_lt_of_le (finCongr heq r).isLt hc'⟩) →
        sliceDet e hc J' = sliceDet e' hc' J := fun e e' hc hc' J J' heq hcol => by
      have hmat : sliceMatrix e hc J' = (sliceMatrix e' hc' J).reindex (finCongr heq).symm (finCongr heq).symm := by
        ext r c; simpa [Matrix.reindex_apply, Matrix.submatrix_apply, sliceMatrix] using hcol c r
      rw [sliceDet, hmat, Matrix.det_reindex_self]; rfl
    have hcard_eq : ∀ j : Fin (κ + 1), (slice3 H j).card = (slice2 H j).card := fun j => by
      rw [← slice2_map_hookFlip j, Finset.card_map]
    have h23 : ∀ j : Fin (κ + 1), sliceDet (slice3 H j) (hS.2.2 j) J₃' = sliceDet (slice2 H j) (hS.2.1 j) J₂ := fun j =>
      hflip_sl (slice3 H j) (slice2 H j) (hS.2.2 j) (hS.2.1 j) J₂ J₃' (hcard_eq j) fun c r => by
          have hm3 := (Finset.mem_filter.mp (sliceElem_mem (slice3 H j) c)).1
          have hm2 := (Finset.mem_filter.mp (sliceElem_mem (slice2 H j) (finCongr (hcard_eq j) c))).1
          have hpt : e_H ⟨sliceElem (slice3 H j) c, hm3⟩ = ⟨sliceElem (slice2 H j) (finCongr (hcard_eq j) c), hm2⟩ :=
            Subtype.ext (by
              simp only [e_H, hookFlipH, Equiv.coe_fn_mk]
              rw [sliceElem_slice3_eq_hookFlip j c (finCongr (hcard_eq j) c) rfl]; exact hookFlipCoord.left_inv _)
          dsimp only [J₃', J₂, extendZero, Φ, Equiv.coe_fn_mk]; simp only [hm3, hm2, ↓reduceDIte]; rw [hpt]
          dsimp only [e_V, valFlip23, Equiv.coe_fn_mk]
    have h32 : ∀ j : Fin (κ + 1), sliceDet (slice2 H j) (hS.2.1 j) J₂' = sliceDet (slice3 H j) (hS.2.2 j) J₃ := fun j =>
      hflip_sl (slice2 H j) (slice3 H j) (hS.2.1 j) (hS.2.2 j) J₃ J₂' (hcard_eq j).symm fun c r => by
          have hm2 := (Finset.mem_filter.mp (sliceElem_mem (slice2 H j) c)).1
          have hm3 := (Finset.mem_filter.mp (sliceElem_mem (slice3 H j) (finCongr (hcard_eq j).symm c))).1
          have hpt : e_H ⟨sliceElem (slice2 H j) c, hm2⟩ =
              ⟨sliceElem (slice3 H j) (finCongr (hcard_eq j).symm c), hm3⟩ := Subtype.ext (by
            simp only [e_H, hookFlipH, Equiv.coe_fn_mk]
            exact (sliceElem_slice3_eq_hookFlip j (finCongr (hcard_eq j).symm c) c rfl).symm)
          dsimp only [J₂', J₃, extendZero, Φ, Equiv.coe_fn_mk]; simp only [hm2, hm3, ↓reduceDIte]; rw [hpt]
          dsimp only [e_V, valFlip23, Equiv.coe_fn_mk]
    rw [hprod1, Finset.prod_congr rfl fun j _ => h32 j, Finset.prod_congr rfl fun k _ => h23 k]; ring
  simp only [obstructionPoly, map_sum, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X, tensorToPoint]
  rw [← Equiv.sum_comp Φ, Finset.mul_sum]; refine Finset.sum_congr rfl fun φ _ => ?_
  have hprod : (∏ v : H, swapModes23 T (Φ φ v).1 (Φ φ v).2.1 (Φ φ v).2.2) = ∏ v : H, T (φ v).1 (φ v).2.1 (φ v).2.2 := by
    rw [← Equiv.prod_comp e_H.symm]; exact Finset.prod_congr rfl fun v _ => by simp [Φ, e_V, valFlip23, swapModes23]
  rw [hprod, hbasis φ]; ring
/-- Matrix-transpose permutation `(i, j) ↦ (j, i)` on `Fin (m * m)`. -/
def matTransposePerm (m : Nat) : Equiv.Perm (Fin (m * m)) :=
  finProdFinEquiv.symm.trans ((Equiv.prodComm (Fin m) (Fin m)).trans finProdFinEquiv)
/-- Matrix-transpose permutation matrix on `Fin (m * m)`. -/
def matTransposeMat (K : Type*) [Zero K] [One K] (m : Nat) : Matrix (Fin (m * m)) (Fin (m * m)) K :=
  fun r c => if matTransposePerm m c = r then 1 else 0
/-- The rotated matrix-multiplication tensor `∑_{i,j,l} e_{i,j} ⊗ e_{j,l} ⊗ e_{l,i}` matching `BI '13` Eq. (6.1). -/
def rotMatMulTensor (K : Type*) [CommRing K] (m : Nat) : Tensor3 K (m * m) (m * m) (m * m) :=
  mapModes (1 : Matrix (Fin (m * m)) (Fin (m * m)) K) 1 (matTransposeMat K m) (matMulTensor K m m m)
private lemma matTransposePerm_involutive (m : Nat) (x : Fin (m * m)) :
    matTransposePerm m (matTransposePerm m x) = x := by
  simp only [matTransposePerm, Equiv.coe_trans, Function.comp_apply, Equiv.symm_apply_apply, Equiv.prodComm_apply,
    Prod.swap_swap, Equiv.apply_symm_apply]
private lemma matTransposeMat_eq_zero_of_ne {K : Type*} [Zero K] [One K] {m : Nat} {y x : Fin (m * m)}
    (h : x ≠ matTransposePerm m y) : matTransposeMat K m y x = 0 := by
  simp [matTransposeMat, show matTransposePerm m x ≠ y from fun heq => h (by rw [← heq, matTransposePerm_involutive])]
/-- Entry characterization of `rotMatMulTensor K m`. -/
theorem rotMatMulTensor_apply (K : Type*) [CommRing K] (m : Nat) (a b c : Fin (m * m)) :
    rotMatMulTensor K m a b c = let pa := finProdFinEquiv.symm a; let pb := finProdFinEquiv.symm b
      let pc := finProdFinEquiv.symm c; if pa.1 = pc.2 ∧ pa.2 = pb.1 ∧ pb.2 = pc.1 then 1 else 0 := by
  have hswap : ∀ x : Fin (m * m), finProdFinEquiv.symm (matTransposePerm m x) =
      ((finProdFinEquiv.symm x).2, (finProdFinEquiv.symm x).1) := fun _ => by simp [matTransposePerm]
  simp only [rotMatMulTensor, mapModes, Matrix.one_apply]
  rw [Finset.sum_eq_single a _ (fun h => absurd (Finset.mem_univ _) h)]
  · rw [Finset.sum_eq_single b _ (fun h => absurd (Finset.mem_univ _) h)]
    · rw [Finset.sum_eq_single (matTransposePerm m c) _ (fun h => absurd (Finset.mem_univ _) h)]
      · simp [matTransposeMat, matTransposePerm_involutive, matMulTensor, hswap]
      · intro c' _ hc'; simp [matTransposeMat_eq_zero_of_ne hc']
    · intro b' _ hb'; simp [hb'.symm]
  · intro a' _ ha'; simp [ha'.symm]
/-- Explicit rank-1 sum decomposition of `mapModes M₁ M₂ M₃ (rotMatMulTensor K m)`. -/
theorem mapModes_rotMatMulTensor_eq_sum {K : Type*} [CommRing K] {r m : Nat}
    (M₁ M₂ M₃ : Matrix (Fin r) (Fin (m * m)) K) (a b c : Fin r) :
    mapModes M₁ M₂ M₃ (rotMatMulTensor K m) a b c = ∑ t : Fin m × Fin m × Fin m,
    M₁ a (finProdFinEquiv (t.1, t.2.1)) * M₂ b (finProdFinEquiv (t.2.1, t.2.2)) *
    M₃ c (finProdFinEquiv (t.2.2, t.1)) := by
  simp only [mapModes, rotMatMulTensor_apply]; rw [← Equiv.sum_comp finProdFinEquiv]
  simp_rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Equiv.symm_apply_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single j _ (fun h => absurd (Finset.mem_univ _) h)]
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_eq_single l _ (fun h => absurd (Finset.mem_univ _) h)]
    · rw [Finset.sum_eq_single i _ (fun h => absurd (Finset.mem_univ _) h)]
      · simp
      · intro z2 _ hz2; simp [hz2.symm]
    · intro z1 _ hz1; exact Finset.sum_eq_zero fun _ _ => by simp [hz1.symm]
  · intro y1 _ hy1
    exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hy1.symm]
/-- `(tau ⊗ tau ⊗ tau)` transforms `rotMatMulTensor K m` to `swapModes23 (rotMatMulTensor K m)`. -/
theorem mapModes_matTranspose_rotMatMulTensor (K : Type*) [CommRing K] (m : Nat) :
    mapModes (matTransposeMat K m) (matTransposeMat K m) (matTransposeMat K m) (rotMatMulTensor K m) =
    swapModes23 (rotMatMulTensor K m) := by
  have hswap : ∀ x : Fin (m * m), finProdFinEquiv.symm (matTransposePerm m x) =
      ((finProdFinEquiv.symm x).2, (finProdFinEquiv.symm x).1) := fun _ => by simp [matTransposePerm]
  ext a b c; simp only [mapModes, swapModes23]
  rw [Finset.sum_eq_single (matTransposePerm m a) _ (fun h => absurd (Finset.mem_univ _) h)]
  · rw [Finset.sum_eq_single (matTransposePerm m b) _ (fun h => absurd (Finset.mem_univ _) h)]
    · rw [Finset.sum_eq_single (matTransposePerm m c) _ (fun h => absurd (Finset.mem_univ _) h)]
      · simp only [matTransposeMat, matTransposePerm_involutive, ↓reduceIte, one_mul, rotMatMulTensor_apply, hswap]
        congr 1; exact propext ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3.symm⟩, fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3.symm⟩⟩
      · intro c' _ hc'; simp [matTransposeMat_eq_zero_of_ne hc']
    · intro b' _ hb'; simp [matTransposeMat_eq_zero_of_ne hb']
  · intro a' _ ha'; simp [matTransposeMat_eq_zero_of_ne ha']
/-- Determinant of the transpose permutation matrix on `Fin (m * m)`: `(-1) ^ (m * (m - 1) / 2)`. -/
theorem det_matTransposeMat (K : Type*) [CommRing K] (m : Nat) :
    (matTransposeMat K m).det = (-1 : K) ^ (m * (m - 1) / 2) := by
  classical
  have hpermMat : matTransposeMat K m =
      (1 : Matrix (Fin (m * m)) (Fin (m * m)) K).submatrix id (matTransposePerm m) := by
    ext r c; simp only [matTransposeMat, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
    by_cases hc : matTransposePerm m c = r
    · rw [← hc]
    · simp only [hc, show r ≠ matTransposePerm m c from fun h => hc h.symm, ↓reduceIte]
  rw [hpermMat, Matrix.det_permute', Matrix.det_one, mul_one]
  let offF := (Finset.univ : Finset (Fin m × Fin m)).filter fun p => p.1.val < p.2.val
  let offPairs := offF.toList; let σ := Equiv.prodComm (Fin m) (Fin m)
  have hlen : offPairs.length = m * (m - 1) / 2 := by
    rw [Finset.length_toList]; let eqF := (Finset.univ : Finset (Fin m × Fin m)).filter fun p => p.1.val = p.2.val
    let gtF := (Finset.univ : Finset (Fin m × Fin m)).filter fun p => p.2.val < p.1.val
    have h12 : Disjoint eqF offF := Finset.disjoint_left.mpr fun _ h1 h2 => by simp [eqF, offF] at h1 h2; omega
    have h123 : Disjoint (eqF ∪ offF) gtF := Finset.disjoint_left.mpr fun _ h1 h2 => by
      simp [eqF, offF, gtF] at h1 h2; omega
    have hunion : (eqF ∪ offF) ∪ gtF = Finset.univ := by ext p; simp [eqF, offF, gtF]; omega
    have hdiag : eqF.card = m := by
      have him : (Finset.univ.image fun i : Fin m => (i, i)) = eqF := by
        ext ⟨a, b⟩
        simp only [eqF, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, Prod.mk.injEq, Fin.ext_iff]
        exact ⟨fun ⟨i, h1, h2⟩ => h1 ▸ h2, fun h => ⟨a, rfl, h⟩⟩
      rw [← him, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_fin]
    have hsym : gtF.card = offF.card := Finset.card_bij (fun p _ => (p.2, p.1))
      (fun _ hp => by simp [gtF, offF] at hp ⊢; exact hp)
      (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun p hp => ⟨(p.2, p.1), by simp [gtF, offF] at hp ⊢; exact hp, rfl⟩)
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint h123, Finset.card_union_of_disjoint h12, hdiag, hsym,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hc
    have := (Nat.mul_sub_left_distrib m m 1).symm; simp only [Nat.mul_one] at this; omega
  have hdisj : ∀ p ∈ offPairs, ∀ q ∈ offPairs, p ≠ σ q := fun p hp q hq heq => by
    simp only [offPairs, Finset.mem_toList, offF, Finset.mem_filter] at hp hq
    have h1 := congrArg (·.1.val) heq; have h2 := congrArg (·.2.val) heq
    simp only [σ, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap] at h1 h2; omega
  have hprod_eq : (offPairs.map fun p => Equiv.swap p (σ p)).prod = σ := Equiv.Perm.ext fun ⟨a, b⟩ => by
    rw [prod_disjoint_swaps_act σ (fun ⟨_, _⟩ => rfl) offPairs offF.nodup_toList hdisj (a, b)]
    by_cases h1 : a.val < b.val
    · have hm : (a, b) ∈ offPairs := Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      simp only [hm, true_or, ↓reduceIte]
    · by_cases h2 : b.val < a.val
      · have hm : σ (a, b) ∈ offPairs := Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
        simp only [hm, or_true, ↓reduceIte]
      · have hab : a = b := Fin.ext (by omega); subst hab; split_ifs <;> simp [σ]
  have hsign_prod : Equiv.Perm.sign σ = (-1 : ℤˣ) ^ (m * (m - 1) / 2) := by
    rw [← hprod_eq, Equiv.Perm.sign_prod_list_swap]
    · simp [hlen]
    · intro g hg; rcases List.mem_map.mp hg with ⟨p, hp, rfl⟩; exact ⟨p, σ p, hdisj p hp p hp, rfl⟩
  have hcong : matTransposePerm m = finProdFinEquiv.permCongr σ := by ext x; rfl
  rw [hcong, Equiv.Perm.sign_permCongr, hsign_prod]; simp

/-! ### §4.2b: Exact Refutation of `BI '13` Lemma 4.4 / Claim 6.9 (`A(X)` Vanishes for All Odd `m ≥ 3`) -/
/-- Midpoint index `a = m / 2` in `Fin m` (`1`-based `(m + 1) / 2` in `BI '13` §6.1). -/
def bi13Mid {m : Nat} [NeZero m] : Fin m := ⟨m / 2, Nat.div_lt_of_lt_mul (by have := NeZero.pos m; omega)⟩
/-- For every odd `m ≥ 1`, `Fin.rev (bi13Mid (m := m)) = bi13Mid`. -/
theorem finRev_bi13Mid {m : Nat} [NeZero m] (hm : Odd m) : Fin.rev (bi13Mid (m := m)) = bi13Mid := by
  rcases hm with ⟨q, rfl⟩; ext; simp only [bi13Mid, Fin.val_rev]; omega
/-- Row bijection `Fin m × Fin m ≃ Fin (m * m)` sending `(bi13Mid, bi13Mid) ↦ 0`. -/
def bi13RowMap {m : Nat} [NeZero m] : (Fin m × Fin m) ≃ Fin (m * m) :=
  (Equiv.swap ((0 : Fin m), (0 : Fin m)) (bi13Mid, bi13Mid)).trans finProdFinEquiv
/-- `bi13RowMap` maps `(bi13Mid, bi13Mid)` to `0`. -/
theorem bi13RowMap_mid (m : Nat) [NeZero m] :
    bi13RowMap (m := m) (bi13Mid, bi13Mid) = ⟨0, Nat.mul_pos (NeZero.pos m) (NeZero.pos m)⟩ := by
  ext; simp [bi13RowMap, Equiv.swap_apply_right, finProdFinEquiv]
/-- The affine-linear test matrix `A^(k)` (`k ∈ Fin 3`) from `BI '13` Eq. `(※)` in `MvPolynomial (Fin 3 × Fin m) K`. -/
noncomputable def bi13Mat (K : Type*) [CommRing K] (m : Nat) [NeZero m] (k : Fin 3) :
    Matrix (Fin (m * m)) (Fin (m * m)) (MvPolynomial (Fin 3 × Fin m) K) :=
  letI : NeZero (m * m) := ⟨Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne m)⟩
  fun r c => let ij := finProdFinEquiv.symm c
    (if ij.2 = Fin.rev ij.1 ∧ r = 0 then MvPolynomial.X (k, ij.1) else 0) +
    (if ij ≠ (bi13Mid, bi13Mid) ∧ r = bi13RowMap ij then 1 else 0)
/-- The `BI '13` Eq. `(6.2)` target monomial `X = ∏_{k,i} (X_i^(k))^{|i - rev i| + [i = a]}`. -/
noncomputable def bi13TargetMonom (m : Nat) [NeZero m] : Fin 3 × Fin m →₀ Nat :=
  Finsupp.equivFunOnFinite.symm fun ki =>
    if ki.2 = bi13Mid then 1 else Int.natAbs ((ki.2.val : ℤ) - (Fin.rev ki.2).val)
private lemma bi13Mat_zero_col {K : Type*} [CommRing K] {m : Nat} [NeZero m] (hm : Odd m) (k : Fin 3) (i j : Fin m) :
    bi13Mat K m k ⟨0, Nat.mul_pos (NeZero.pos m) (NeZero.pos m)⟩ (finProdFinEquiv (i, j)) =
    if j = Fin.rev i then MvPolynomial.X (k, i) else 0 := by
  have : NeZero (m * m) := ⟨Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne m)⟩
  have hz : (⟨0, Nat.mul_pos (NeZero.pos m) (NeZero.pos m)⟩ : Fin (m * m)) = 0 := rfl
  simp only [bi13Mat, Equiv.symm_apply_apply, hz]; by_cases hij : (i, j) = (bi13Mid, bi13Mid)
  · rcases Prod.ext_iff.mp hij with ⟨rfl, rfl⟩; simp [finRev_bi13Mid hm]
  · have hrow : (0 : Fin (m * m)) ≠ bi13RowMap (i, j) := fun h =>
      hij (bi13RowMap.injective (h.symm.trans (bi13RowMap_mid m).symm))
    simp [hij, hrow]
private lemma bi13Mat_succ_col {K : Type*} [CommRing K] {m : Nat} [NeZero m]
    (k : Fin 3) (r : Fin (m * m)) (hr : r.val ≠ 0) (i j : Fin m) : bi13Mat K m k r (finProdFinEquiv (i, j)) =
    MvPolynomial.C (if (i, j) ≠ (bi13Mid, bi13Mid) ∧ r = bi13RowMap (i, j) then (1 : K) else 0) := by
  have : NeZero (m * m) := ⟨Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne m)⟩
  have hr0 : r ≠ 0 := fun h => hr (congrArg Fin.val h)
  simp only [bi13Mat, Equiv.symm_apply_apply, hr0, and_false, ↓reduceIte, zero_add]; split_ifs <;> simp
private lemma bi13Mid_ne_zero {m : Nat} [NeZero m] (hm3 : 3 ≤ m) : (bi13Mid (m := m)) ≠ 0 := by
  intro h; have := congrArg Fin.val h; simp [bi13Mid] at this; omega
private lemma bi13Mid_ne_revZero {m : Nat} [NeZero m] (hm3 : 3 ≤ m) (hm : Odd m) : (bi13Mid (m := m)) ≠ Fin.rev 0 := by
  intro h; have h1 := congrArg Fin.rev h; rw [finRev_bi13Mid hm, Fin.rev_rev] at h1; exact bi13Mid_ne_zero hm3 h1
private lemma zero_ne_revZero {m : Nat} [NeZero m] (hm3 : 3 ≤ m) : (0 : Fin m) ≠ Fin.rev 0 := by
  intro h; have := congrArg Fin.val h; simp at this; omega
/-- A slice determinant over a singleton slice `e = {p}` equals the `0`-th coordinate of `J p`. -/
theorem sliceDet_singleton {K : Type*} [CommRing K] {ℓ₁ ℓ₂ ℓ₃ n : Nat}
    {e : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)} (hcard : e.card ≤ n) (hn : 0 < n)
    (p : Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃) (he : e = {p}) (J : (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃) → (Fin n → K)) :
    sliceDet e hcard J = J p ⟨0, hn⟩ := by
  subst he; have hc : ({p} : Finset _).card = 1 := Finset.card_singleton p
  rw [sliceDet, ← Matrix.det_reindex_self (finCongr hc), Matrix.det_fin_one]
  have hmem : sliceElem ({p} : Finset _) ((finCongr hc).symm 0) = p := Finset.mem_singleton.mp (sliceElem_mem _ _)
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, sliceMatrix]; rw [hmem]
  exact congrArg (J p) (Fin.ext (by simp))
private lemma sliceDet_eq_neg_of_cycle4 {K : Type*} [CommRing K] {ℓ₁ ℓ₂ ℓ₃ n : Nat}
    {e : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)} (hcard : e.card ≤ n)
    {J J' : (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃) → (Fin n → K)} {a b c d : Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃}
    (ha : a ∈ e) (hb : b ∈ e) (hc : c ∈ e) (hd : d ∈ e)
    (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d)
    (hJ' : ∀ x ∈ e, J' x = if x = a then J b else if x = b then J c else
    if x = c then J d else if x = d then J a else J x) : sliceDet e hcard J' = - sliceDet e hcard J := by
  let K' := (((J ∘ Equiv.swap a b) ∘ Equiv.swap b c) ∘ Equiv.swap c d)
  have hmat : sliceMatrix e hcard J' = sliceMatrix e hcard K' := by
    ext r c0; have hm := sliceElem_mem e c0
    rw [sliceMatrix, sliceMatrix, hJ' _ hm]; dsimp [K']; set x := sliceElem e c0; by_cases h1 : x = a
    · subst h1; simp only [↓reduceIte, Equiv.swap_apply_of_ne_of_ne hac had,
        Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_left]
    · by_cases h2 : x = b
      · subst h2; simp only [h1, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne hbc hbd,
          Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
      · by_cases h3 : x = c
        · subst h3; simp only [h1, h2, ↓reduceIte, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne hbd.symm hcd.symm, Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm]
        · by_cases h4 : x = d
          · subst h4; simp only [h1, h2, h3, ↓reduceIte, Equiv.swap_apply_right]
          · simp only [h1, h2, h3, h4, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne h3 h4,
              Equiv.swap_apply_of_ne_of_ne h2 h3, Equiv.swap_apply_of_ne_of_ne h1 h2]
  rw [sliceDet, hmat, ← sliceDet, sliceDet_comp_swap_mem hcard _ hc hd hcd,
    sliceDet_comp_swap_mem hcard _ hb hc hbc, sliceDet_comp_swap_mem hcard _ ha hb hab]; ring
private lemma bi13_cycle4_on_slice {K : Type*} [CommRing K] {ℓ₁ ℓ₂ ℓ₃ n : Nat}
    {H e : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)} (hcard : e.card ≤ n) (heH : ∀ x ∈ e, x ∈ H) (J J' : H → Fin n → K)
    {a b c d : H} (ha : a.1 ∈ e) (hb : b.1 ∈ e) (hc : c.1 ∈ e) (hd : d.1 ∈ e)
    (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hcd : c.1 ≠ d.1) (hac : a.1 ≠ c.1) (had : a.1 ≠ d.1) (hbd : b.1 ≠ d.1)
    (hJa : J' a = J b) (hJb : J' b = J c) (hJc : J' c = J d) (hJd : J' d = J a)
    (hfix : ∀ x ∈ e, x ≠ a.1 → x ≠ b.1 → x ≠ c.1 → x ≠ d.1 → ∀ hx : x ∈ H, J' ⟨x, hx⟩ = J ⟨x, hx⟩) :
    sliceDet e hcard (extendZero H J') = - sliceDet e hcard (extendZero H J) := by
  refine sliceDet_eq_neg_of_cycle4 hcard ha hb hc hd hab hbc hcd hac had hbd fun x hx => ?_; have hxH := heH x hx
  by_cases h1 : x = a.1
  · simp only [extendZero, hxH, b.2, ↓reduceDIte]
    rw [show (⟨x, hxH⟩ : H) = a from Subtype.ext h1, hJa]; split_ifs; rfl
  · by_cases h2 : x = b.1
    · simp only [extendZero, hxH, c.2, ↓reduceDIte]
      rw [show (⟨x, hxH⟩ : H) = b from Subtype.ext h2, hJb]; split_ifs; rfl
    · by_cases h3 : x = c.1
      · simp only [extendZero, hxH, d.2, ↓reduceDIte]
        rw [show (⟨x, hxH⟩ : H) = c from Subtype.ext h3, hJc]; split_ifs; rfl
      · by_cases h4 : x = d.1
        · simp only [extendZero, hxH, a.2, ↓reduceDIte]
          rw [show (⟨x, hxH⟩ : H) = d from Subtype.ext h4, hJd]; split_ifs; rfl
        · simp only [extendZero, hxH, ↓reduceDIte, h1, h2, h3, h4, ↓reduceIte]; exact hfix x hx h1 h2 h3 h4 hxH
private def bi13PairOf {m : Nat} (k : Fin 3) (t : Fin m × Fin m × Fin m) : Fin m × Fin m :=
  match k with | 0 => (t.1, t.2.1) | 1 => (t.2.1, t.2.2) | 2 => (t.2.2, t.1)
private def swapTwoPairs {α : Type*} [DecidableEq α] (a b c d t : α) : α :=
  if t = a then b else if t = b then a else if t = c then d else if t = d then c else t
private lemma swapTwoPairs_involutive {α : Type*} [DecidableEq α] {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (t : α) :
    swapTwoPairs a b c d (swapTwoPairs a b c d t) = t := by dsimp only [swapTwoPairs]; split_ifs <;> simp_all
private lemma swapTwoPairs_eq_self_of_ne {α : Type*} [DecidableEq α] {a b c d t : α}
    (ha : t ≠ a) (hb : t ≠ b) (hc : t ≠ c) (hd : t ≠ d) : swapTwoPairs a b c d t = t := by
  simp [swapTwoPairs, ha, hb, hc, hd]
private lemma swapTwoPairs_pairOf {m : Nat} {a b c d : Fin m × Fin m × Fin m} (k : Fin 3)
    (hab : bi13PairOf k a = bi13PairOf k b) (hcd : bi13PairOf k c = bi13PairOf k d) (t : Fin m × Fin m × Fin m) :
    bi13PairOf k (swapTwoPairs a b c d t) = bi13PairOf k t := by
  dsimp [swapTwoPairs]; split_ifs with h1 h2 h3 h4 <;> simp_all
private noncomputable def bi13SwapTriple {m : Nat} [NeZero m] (mode : Fin 3) (t : Fin m × Fin m × Fin m) :
    Fin m × Fin m × Fin m :=
  let o : Fin m := 0; let w : Fin m := Fin.rev 0
  if mode = 0 then swapTwoPairs (w, o, o) (w, o, w) (o, w, w) (o, w, o) t
  else if mode = 1 then swapTwoPairs (o, w, o) (w, w, o) (w, o, w) (o, o, w) t
  else swapTwoPairs (o, o, w) (o, w, w) (w, w, o) (w, o, o) t
private lemma ne_of_triple_or {α : Type*} {x1 y1 x2 y2 x3 y3 : α} (h : x1 ≠ y1 ∨ x2 ≠ y2 ∨ x3 ≠ y3) :
    (x1, x2, x3) ≠ (y1, y2, y3) := fun heq => by
  rcases Prod.mk.inj heq with ⟨rfl, h'⟩; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
  rcases h with h1 | h2 | h3 <;> first | exact h1 rfl | exact h2 rfl | exact h3 rfl
private lemma bi13SwapTriple_involutive {m : Nat} [NeZero m] (hm3 : 3 ≤ m)
    (mode : Fin 3) (t : Fin m × Fin m × Fin m) : bi13SwapTriple mode (bi13SwapTriple mode t) = t := by
  have how : (0 : Fin m) ≠ Fin.rev 0 := zero_ne_revZero hm3; fin_cases mode <;> simp only [bi13SwapTriple]
  · exact swapTwoPairs_involutive (ne_of_triple_or (Or.inr (Or.inr how)))
      (ne_of_triple_or (Or.inl how.symm)) (ne_of_triple_or (Or.inl how.symm))
      (ne_of_triple_or (Or.inl how.symm)) (ne_of_triple_or (Or.inl how.symm))
      (ne_of_triple_or (Or.inr (Or.inr how.symm))) t
  · exact swapTwoPairs_involutive (ne_of_triple_or (Or.inl how))
      (ne_of_triple_or (Or.inl how)) (ne_of_triple_or (Or.inr (Or.inr how)))
      (ne_of_triple_or (Or.inr (Or.inl how.symm))) (ne_of_triple_or (Or.inl how.symm))
      (ne_of_triple_or (Or.inl how.symm)) t
  · exact swapTwoPairs_involutive (ne_of_triple_or (Or.inr (Or.inl how)))
      (ne_of_triple_or (Or.inl how)) (ne_of_triple_or (Or.inl how))
      (ne_of_triple_or (Or.inl how)) (ne_of_triple_or (Or.inl how))
      (ne_of_triple_or (Or.inr (Or.inl how.symm))) t
private lemma bi13SwapTriple_pairOf {m : Nat} [NeZero m] (k : Fin 3) (t : Fin m × Fin m × Fin m) :
    bi13PairOf k (bi13SwapTriple k t) = bi13PairOf k t := by
  rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
    · dsimp [bi13SwapTriple]; apply swapTwoPairs_pairOf <;> rfl
private noncomputable def bi13Involution {m : Nat} [NeZero m] (I : hookDesign (hookKappa m) → Fin m × Fin m × Fin m) :
    hookDesign (hookKappa m) → Fin m × Fin m × Fin m := fun p =>
  if p.1.1 ≠ 0 then bi13SwapTriple 0 (I p) else if p.1.2.1 ≠ 0 then bi13SwapTriple 1 (I p)
  else if p.1.2.2 ≠ 0 then bi13SwapTriple 2 (I p) else I p
private lemma bi13Involution_involutive {m : Nat} [NeZero m] (hm3 : 3 ≤ m)
    (I : hookDesign (hookKappa m) → Fin m × Fin m × Fin m) : bi13Involution (bi13Involution I) = I := by
  funext p; simp only [bi13Involution]; split_ifs <;> simp [bi13SwapTriple_involutive hm3]
private noncomputable def bi13MinorMat {K : Type*} [CommRing K] {m : Nat} [NeZero m]
    {e : Finset (Fin (hookKappa m + 1) × Fin (hookKappa m + 1) × Fin (hookKappa m + 1))}
    (hn' : e.card = (m * m - 1).succ)
    (pair : (Fin (hookKappa m + 1) × Fin (hookKappa m + 1) × Fin (hookKappa m + 1)) → Fin m × Fin m)
    (c0 : Fin (m * m - 1).succ) : Matrix (Fin (m * m - 1)) (Fin (m * m - 1)) K :=
  Matrix.of fun r c => let c' := (finCongr hn').symm (c0.succAbove c)
    if pair (sliceElem e c') ≠ (bi13Mid, bi13Mid) ∧ (⟨r.val + 1, by have := r.isLt; omega⟩ : Fin (m * m)) =
      bi13RowMap (pair (sliceElem e c')) then 1 else 0
private lemma eval_bi13Mat_slice0_expand {K : Type*} [CommRing K] {m : Nat} [NeZero m] (hm : Odd m) (k : Fin 3)
    (e : Finset (Fin (hookKappa m + 1) × Fin (hookKappa m + 1) × Fin (hookKappa m + 1))) (hcard : e.card ≤ m * m)
    (hn' : e.card = (m * m - 1).succ)
    (pair : (Fin (hookKappa m + 1) × Fin (hookKappa m + 1) × Fin (hookKappa m + 1)) → Fin m × Fin m) :
    let eFin : Fin e.card ≃ Fin (m * m - 1).succ := finCongr hn'
    sliceDet e hcard (fun p r => bi13Mat K m k r (finProdFinEquiv (pair p))) = ∑ c0 : Fin (m * m - 1).succ,
      MvPolynomial.C ((-1 : K) ^ c0.val) * (if (pair (sliceElem e (eFin.symm c0))).2 =
        Fin.rev (pair (sliceElem e (eFin.symm c0))).1 then MvPolynomial.X (k, (pair (sliceElem e (eFin.symm c0))).1)
        else 0) * MvPolynomial.C (bi13MinorMat hn' pair c0).det := by
  classical
  intro eFin; rw [sliceDet, ← Matrix.det_reindex_self eFin, Matrix.det_succ_row_zero]
  refine Finset.sum_congr rfl fun c0 _ => ?_
  have h0_entry : ((sliceMatrix e hcard fun p r => bi13Mat K m k r (finProdFinEquiv (pair p))).reindex eFin eFin)
      0 c0 = if (pair (sliceElem e (eFin.symm c0))).2 = Fin.rev (pair (sliceElem e (eFin.symm c0))).1 then
        MvPolynomial.X (k, (pair (sliceElem e (eFin.symm c0))).1) else 0 := by
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, sliceMatrix]
    have hr0 : (⟨(eFin.symm 0).val, lt_of_lt_of_le (eFin.symm 0).isLt hcard⟩ : Fin (m * m)) =
        ⟨0, Nat.mul_pos (NeZero.pos m) (NeZero.pos m)⟩ := Fin.ext rfl
    rw [hr0, bi13Mat_zero_col hm k]
  have hmat : ((sliceMatrix e hcard fun p r => bi13Mat K m k r (finProdFinEquiv (pair p))).reindex eFin eFin).submatrix
      Fin.succ c0.succAbove = (MvPolynomial.C : K →+* MvPolynomial (Fin 3 × Fin m) K).mapMatrix
      (bi13MinorMat hn' pair c0) := by
    ext r c; simp only [Matrix.submatrix_apply, Matrix.reindex_apply, RingHom.mapMatrix_apply,
      Matrix.map_apply, bi13MinorMat, Matrix.of_apply, sliceMatrix]
    rw [bi13Mat_succ_col k _ (by simp [eFin])]; rfl
  have hminor :
      (((sliceMatrix e hcard fun p r =>
        bi13Mat K m k r (finProdFinEquiv (pair p))).reindex eFin eFin).submatrix Fin.succ c0.succAbove).det =
      MvPolynomial.C (bi13MinorMat (K := K) hn' pair c0).det := by rw [hmat, ← RingHom.map_det]
  rw [h0_entry, hminor,
    show (-1 : MvPolynomial (Fin 3 × Fin m) K) ^ (c0 : Nat) = MvPolynomial.C ((-1 : K) ^ c0.val) by simp, mul_assoc]
private lemma constMinor_ne_zero_inj {K : Type*} [CommRing K] {m : Nat} [NeZero m]
    {e : Finset (Fin (hookKappa m + 1) × Fin (hookKappa m + 1) × Fin (hookKappa m + 1))}
    (hn' : e.card = (m * m - 1).succ)
    (pair : (Fin (hookKappa m + 1) × Fin (hookKappa m + 1) × Fin (hookKappa m + 1)) → Fin m × Fin m)
    (c0 : Fin (m * m - 1).succ) (hne : (bi13MinorMat (K := K) hn' pair c0).det ≠ 0) :
    ∀ c ≠ c0, pair (sliceElem e ((finCongr hn').symm c)) ≠ (bi13Mid, bi13Mid) := fun c hc heq => by
  obtain ⟨c', hc'⟩ := Fin.exists_succAbove_eq (x := c) (y := c0) hc
  exact hne (Matrix.det_eq_zero_of_column_eq_zero c' fun r => by
    change (if pair (sliceElem e ((finCongr hn').symm (c0.succAbove c'))) ≠ (bi13Mid, bi13Mid) ∧ _ then 1 else 0) = 0
    rw [hc', heq]; simp)
private lemma sliceDet_bi13_of_injOn {K : Type*} [CommRing K] {m : Nat} [NeZero m] (hm : Odd m) (k : Fin 3)
    (e : Finset (Fin (hookKappa m + 1) × Fin (hookKappa m + 1) × Fin (hookKappa m + 1))) (hcard : e.card ≤ m * m)
    (hecard : e.card = m * m)
    (pair : (Fin (hookKappa m + 1) × Fin (hookKappa m + 1) × Fin (hookKappa m + 1)) → Fin m × Fin m)
    (hinj : Set.InjOn pair e) :
    ∃ (y0 : Fin (hookKappa m + 1) × Fin (hookKappa m + 1) × Fin (hookKappa m + 1)) (s : K),
    y0 ∈ e ∧ pair y0 = (bi13Mid, bi13Mid) ∧ sliceDet e hcard (fun p r =>
    bi13Mat K m k r (finProdFinEquiv (pair p))) = MvPolynomial.C s * MvPolynomial.X (k, bi13Mid) := by
  classical
  have hmpos : 0 < m * m := Nat.mul_pos (NeZero.pos m) (NeZero.pos m)
  have hn' : e.card = (m * m - 1).succ := by omega
  let eFin : Fin e.card ≃ Fin (m * m - 1).succ := finCongr hn'
  let f : Fin (m * m - 1).succ → Fin m × Fin m := fun c => pair (sliceElem e (eFin.symm c))
  obtain ⟨c_mid, hc_mid⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun c₁ c₂ h => eFin.symm.injective (sliceElem_injective e (hinj (sliceElem_mem e _) (sliceElem_mem e _) h)),
     by simp; omega⟩).surjective (bi13Mid, bi13Mid)
  refine ⟨sliceElem e (eFin.symm c_mid), (-1 : K) ^ c_mid.val * (bi13MinorMat (K := K) hn' pair c_mid).det,
    sliceElem_mem e _, hc_mid, ?_⟩
  rw [eval_bi13Mat_slice0_expand hm k e hcard hn' pair, Finset.sum_eq_single c_mid]
  · rw [show pair (sliceElem e ((finCongr hn').symm c_mid)) = (bi13Mid, bi13Mid) from hc_mid, finRev_bi13Mid hm]
    simp only [↓reduceIte, MvPolynomial.C_mul]; ring
  · intro c0 _ hc0; by_cases hdet : (bi13MinorMat (K := K) hn' pair c0).det = 0
    · simp [hdet]
    · exact absurd hc_mid (constMinor_ne_zero_inj hn' pair c0 hdet c_mid hc0.symm)
  · intro h; exact absurd (Finset.mem_univ c_mid) h
private lemma prod_mvPolynomial_X {σ K : Type*} [CommRing K] {ι : Type*} (s : Finset ι) (g : ι → σ) :
    (∏ x ∈ s, (MvPolynomial.X (g x) : MvPolynomial σ K)) =
    MvPolynomial.monomial (∑ x ∈ s, Finsupp.single (g x) 1) 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
      change MvPolynomial.monomial (Finsupp.single (g a) 1) 1 * _ = _; rw [MvPolynomial.monomial_mul_monomial, mul_one]
/-- **Refutation of `BI '13` Claim 6.9 & `A(X)` (Odd `m ≥ 3`):** Across every commutative ring `K`
and odd `m ≥ 3`, the coefficient of `BI '13` Eq. (6.2) monomial `X` in `f_{H_κ}(A · M_m)` is `0`. -/
theorem bi13_claim69_targetMonom_coeff_eq_zero (K : Type*) [CommRing K] {m : Nat} [NeZero m]
    (hm : Odd m) (hm3 : 3 ≤ m) : let H := hookDesign (hookKappa m)
    let hS : SliceCardLe H (m * m) := by
      simpa [two_mul_hookKappa_add_one hm] using hookDesign_sliceCardLe (hookKappa m)
    let M : Tensor3 (MvPolynomial (Fin 3 × Fin m) K) (m * m) (m * m) (m * m) :=
      mapModes (bi13Mat K m 0) (bi13Mat K m 1) (bi13Mat K m 2) (rotMatMulTensor (MvPolynomial (Fin 3 × Fin m) K) m)
    MvPolynomial.coeffAddMonoidHom (bi13TargetMonom m)
      (MvPolynomial.eval (tensorToPoint M) (obstructionPoly _ H hS)) = 0 := by
  classical
  intro H hS M; let R := MvPolynomial (Fin 3 × Fin m) K; let ι := Fin m × Fin m × Fin m; let κ := hookKappa m
  have hm_pos : 0 < m * m := Nat.mul_pos (NeZero.pos m) (NeZero.pos m)
  let colOf (k : Fin 3) (t : ι) (r : Fin (m * m)) : R := bi13Mat K m k r (finProdFinEquiv (bi13PairOf k t))
  have hM_decomp : ∀ a b c : Fin (m * m), M a b c = ∑ t : ι, colOf 0 t a * colOf 1 t b * colOf 2 t c := fun a b c => by
    simpa [M, colOf, bi13PairOf] using
      mapModes_rotMatMulTensor_eq_sum (bi13Mat K m 0) (bi13Mat K m 1) (bi13Mat K m 2) a b c
  rw [eval_obstructionPoly_of_sumDecomp H hS (colOf 0) (colOf 1) (colOf 2) hM_decomp, map_sum]
  let E : (H → ι) → R := fun I => evalDesign H hS (extendZero H fun p => colOf 0 (I p))
    (extendZero H fun p => colOf 1 (I p)) (extendZero H fun p => colOf 2 (I p))
  let f : (H → ι) → K := fun I => MvPolynomial.coeffAddMonoidHom (bi13TargetMonom m) (E I)
  let p0 : H := ⟨(0, 0, 0), by simp [H, mem_hookDesign_iff]⟩
  let p1 : Fin κ → H := fun i => ⟨(i.succ, 0, 0), by simp [H, mem_hookDesign_iff]⟩
  let p2 : Fin κ → H := fun j => ⟨(0, j.succ, 0), by simp [H, mem_hookDesign_iff]⟩
  let p3 : Fin κ → H := fun l => ⟨(0, 0, l.succ), by simp [H, mem_hookDesign_iff]⟩
  have hp1_s2 : ∀ i, (p1 i).1 ∈ slice2 H 0 := fun i => Finset.mem_filter.mpr ⟨(p1 i).2, rfl⟩
  have hp1_s3 : ∀ i, (p1 i).1 ∈ slice3 H 0 := fun i => Finset.mem_filter.mpr ⟨(p1 i).2, rfl⟩
  have hp2_s1 : ∀ j, (p2 j).1 ∈ slice1 H 0 := fun j => Finset.mem_filter.mpr ⟨(p2 j).2, rfl⟩
  have hp2_s3 : ∀ j, (p2 j).1 ∈ slice3 H 0 := fun j => Finset.mem_filter.mpr ⟨(p2 j).2, rfl⟩
  have hp3_s1 : ∀ l, (p3 l).1 ∈ slice1 H 0 := fun l => Finset.mem_filter.mpr ⟨(p3 l).2, rfl⟩
  have hp3_s2 : ∀ l, (p3 l).1 ∈ slice2 H 0 := fun l => Finset.mem_filter.mpr ⟨(p3 l).2, rfl⟩
  let J (I : H → ι) (k : Fin 3) (x : Fin (κ + 1) × Fin (κ + 1) × Fin (κ + 1)) : Fin m × Fin m :=
    if hx : x ∈ H then bi13PairOf k (I ⟨x, hx⟩) else (0, 0)
  have hp_mem : ∀ x ∈ H, x = p0.1 ∨ (∃ i, x = (p1 i).1) ∨ (∃ j, x = (p2 j).1) ∨ (∃ l, x = (p3 l).1) := fun x hx => by
    simp only [H, hookDesign, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with rfl | ((⟨i, hi⟩ | ⟨j, hj⟩) | ⟨l, hl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨i, hi.symm⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨j, hj.symm⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨l, hl.symm⟩))
  let monX (I : H → ι) (k : Fin 3) (q : H) : R :=
    if (J I k q.1).2 = Fin.rev (J I k q.1).1 then MvPolynomial.X (k, (J I k q.1).1) else 0
  have hE_split : ∀ I : H → ι, E I = sliceDet (slice1 H 0) (hS.1 0) (extendZero H fun p => colOf 0 (I p)) *
      sliceDet (slice2 H 0) (hS.2.1 0) (extendZero H fun p => colOf 1 (I p)) *
      sliceDet (slice3 H 0) (hS.2.2 0) (extendZero H fun p => colOf 2 (I p)) *
      (∏ i : Fin κ, monX I 0 (p1 i)) * (∏ j : Fin κ, monX I 1 (p2 j)) * (∏ l : Fin κ, monX I 2 (p3 l)) := by
    intro I; dsimp only [E, evalDesign]; rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ]
    have hss : ∀ (k : Fin 3) (sl : Fin (κ + 1) → Finset _) (hsl : ∀ r, (sl r).card ≤ m * m) (g : Fin κ → H)
        (_ : ∀ j : Fin κ, sl j.succ = {(g j).1}) (j : Fin κ),
        sliceDet (sl j.succ) (hsl j.succ) (extendZero H fun p => colOf k (I p)) = monX I k (g j) :=
          fun k sl hsl g hg j => by
      rw [sliceDet_singleton (hsl j.succ) hm_pos (g j).1 (hg j)]
      simp only [extendZero, (g j).2, ↓reduceDIte, colOf, J, monX, bi13Mat_zero_col hm k]
    simp_rw [hss 0 (slice1 H) hS.1 p1 fun i => slice1_hookDesign_ne_zero (Fin.succ_ne_zero i),
      hss 1 (slice2 H) hS.2.1 p2 fun j => slice2_hookDesign_ne_zero (Fin.succ_ne_zero j),
      hss 2 (slice3 H) hS.2.2 p3 fun l => slice3_hookDesign_ne_zero (Fin.succ_ne_zero l)]; ring
  have hmain : ∀ I : H → ι, f I ≠ 0 → E (bi13Involution I) = - E I ∧ bi13Involution I ≠ I := by
    intro I hfI
    have hsing_of : ∀ (k : Fin 3) (g : Fin κ → H), (∏ i : Fin κ, monX I k (g i)) ≠ 0 →
        ∀ i, (J I k (g i).1).2 = Fin.rev (J I k (g i).1).1 := fun k g hne i =>
      by_contradiction fun h => hne (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [monX, h]))
    have hsing1 := hsing_of 0 p1 fun h0 => hfI (by simp [f, hE_split I, h0])
    have hsing2 := hsing_of 1 p2 fun h0 => hfI (by simp [f, hE_split I, h0])
    have hsing3 := hsing_of 2 p3 fun h0 => hfI (by simp [f, hE_split I, h0])
    have hinj_slice : ∀ (k : Fin 3) (e : Finset (Fin (κ + 1) × Fin (κ + 1) × Fin (κ + 1))) (hcard : e.card ≤ m * m)
        (_ : ∀ x ∈ e, x ∈ H), sliceDet e hcard (extendZero H fun p => colOf k (I p)) ≠ 0 → Set.InjOn (J I k) e :=
      fun k e hcard heH hdet x hx y hy hxy => by
        by_contra hne; apply hdet; refine sliceDet_eq_zero_of_eq hcard hx hy hne ?_
        have hxH := heH x hx; have hyH := heH y hy
        have hpair : bi13PairOf k (I ⟨x, hxH⟩) = bi13PairOf k (I ⟨y, hyH⟩) := by simpa [J, hxH, hyH] using hxy
        simp only [extendZero, hxH, hyH, ↓reduceDIte]; funext r; dsimp [colOf]; rw [hpair]
    have hdet1 : sliceDet (slice1 H 0) (hS.1 0) (extendZero H fun p => colOf 0 (I p)) ≠ 0 := fun h0 =>
      hfI (by simp [f, hE_split I, h0])
    have hdet2 : sliceDet (slice2 H 0) (hS.2.1 0) (extendZero H fun p => colOf 1 (I p)) ≠ 0 := fun h0 =>
      hfI (by simp [f, hE_split I, h0])
    have hdet3 : sliceDet (slice3 H 0) (hS.2.2 0) (extendZero H fun p => colOf 2 (I p)) ≠ 0 := fun h0 =>
      hfI (by simp [f, hE_split I, h0])
    have he1H : ∀ x ∈ slice1 H 0, x ∈ H := fun _ hx => (Finset.mem_filter.mp hx).1
    have he2H : ∀ x ∈ slice2 H 0, x ∈ H := fun _ hx => (Finset.mem_filter.mp hx).1
    have he3H : ∀ x ∈ slice3 H 0, x ∈ H := fun _ hx => (Finset.mem_filter.mp hx).1
    have hinj1 := hinj_slice 0 _ (hS.1 0) he1H hdet1; have hinj2 := hinj_slice 1 _ (hS.2.1 0) he2H hdet2
    have hinj3 := hinj_slice 2 _ (hS.2.2 0) he3H hdet3
    have hcongr_sl : ∀ (k : Fin 3) (e : Finset (Fin (κ + 1) × Fin (κ + 1) × Fin (κ + 1))) (hcard : e.card ≤ m * m)
        (_ : ∀ x ∈ e, x ∈ H), sliceDet e hcard (extendZero H fun p => colOf k (I p)) =
          sliceDet e hcard (fun p r => bi13Mat K m k r (finProdFinEquiv (J I k p))) := fun k e hcard heH =>
      congrArg Matrix.det (Matrix.ext fun _ c => by
        have hm := heH _ (sliceElem_mem e c); simp [sliceMatrix, extendZero, hm, colOf, J])
    have hc1 := slice1_hookDesign_zero_card κ; rw [two_mul_hookKappa_add_one hm] at hc1
    have hc2 := slice2_hookDesign_zero_card κ; rw [two_mul_hookKappa_add_one hm] at hc2
    have hc3 := slice3_hookDesign_zero_card κ; rw [two_mul_hookKappa_add_one hm] at hc3
    obtain ⟨y1, s1, hy1_mem, hy1_eq, hs1_eq⟩ := sliceDet_bi13_of_injOn (K := K) hm 0 _ (hS.1 0) hc1 _ hinj1
    obtain ⟨y2, s2, hy2_mem, hy2_eq, hs2_eq⟩ := sliceDet_bi13_of_injOn (K := K) hm 1 _ (hS.2.1 0) hc2 _ hinj2
    obtain ⟨y3, s3, hy3_mem, hy3_eq, hs3_eq⟩ := sliceDet_bi13_of_injOn (K := K) hm 2 _ (hS.2.2 0) hc3 _ hinj3
    let a : Fin m := bi13Mid; let μ1 : Fin 3 × Fin m →₀ Nat := ∑ i : Fin κ, Finsupp.single (0, (J I 0 (p1 i).1).1) 1
    let μ2 : Fin 3 × Fin m →₀ Nat := ∑ j : Fin κ, Finsupp.single (1, (J I 1 (p2 j).1).1) 1
    let μ3 : Fin 3 × Fin m →₀ Nat := ∑ l : Fin κ, Finsupp.single (2, (J I 2 (p3 l).1).1) 1
    let μ := Finsupp.single (0, a) 1 + Finsupp.single (1, a) 1 + Finsupp.single (2, a) 1 + μ1 + μ2 + μ3
    have hX : ∀ k : Fin 3, (MvPolynomial.X (k, a) : R) = MvPolynomial.monomial (Finsupp.single (k, a) 1) 1 :=
      fun _ => rfl
    have hmx : ∀ (k : Fin 3) (g : Fin κ → H), (∀ i, (J I k (g i).1).2 = Fin.rev (J I k (g i).1).1) →
        (∏ i : Fin κ, monX I k (g i)) =
          MvPolynomial.monomial (∑ i : Fin κ, Finsupp.single (k, (J I k (g i).1).1) 1) 1 :=
      fun k g hg => by simp only [monX, hg, ↓reduceIte]; exact prod_mvPolynomial_X Finset.univ _
    have hE_mon : E I = MvPolynomial.C (s1 * s2 * s3) * MvPolynomial.monomial μ 1 := by
      rw [hE_split I, hcongr_sl 0 _ _ he1H, hcongr_sl 1 _ _ he2H, hcongr_sl 2 _ _ he3H, hs1_eq, hs2_eq, hs3_eq,
        hmx 0 p1 hsing1, hmx 1 p2 hsing2, hmx 2 p3 hsing3, hX 0, hX 1, hX 2]
      rw [show (MvPolynomial.C s1 * MvPolynomial.monomial (Finsupp.single (0, a) 1) (1 : K)) *
          (MvPolynomial.C s2 * MvPolynomial.monomial (Finsupp.single (1, a) 1) 1) *
          (MvPolynomial.C s3 * MvPolynomial.monomial (Finsupp.single (2, a) 1) 1) * MvPolynomial.monomial μ1 1 *
          MvPolynomial.monomial μ2 1 * MvPolynomial.monomial μ3 1 =
          (MvPolynomial.C s1 * MvPolynomial.C s2 * MvPolynomial.C s3) *
          (MvPolynomial.monomial (Finsupp.single (0, a) 1) (1 : K) * MvPolynomial.monomial (Finsupp.single (1, a) 1) 1 *
            MvPolynomial.monomial (Finsupp.single (2, a) 1) 1 * MvPolynomial.monomial μ1 1 *
            MvPolynomial.monomial μ2 1 * MvPolynomial.monomial μ3 1) from by ring]
      simp only [← map_mul, MvPolynomial.monomial_mul_monomial, mul_one]; rfl
    have hμ_eq : μ = bi13TargetMonom m := by
      dsimp [f] at hfI; rw [hE_mon, MvPolynomial.coeffAddMonoidHom_apply, MvPolynomial.C_mul_monomial, mul_one,
        MvPolynomial.coeff_monomial] at hfI
      by_contra hne; simp [hne] at hfI
    have hμ_val : ∀ k x, μ (k, x) = if x = a then 1 else Int.natAbs ((x.val : ℤ) - (Fin.rev x).val) :=
      fun _ _ => by rw [hμ_eq]; rfl
    have hcnt : ∀ (k : Fin 3) (g : Fin κ → H) (x : Fin m),
        (Finset.univ.filter fun i : Fin κ => (J I k (g i).1).1 = x).card =
          (∑ i : Fin κ, Finsupp.single (k, (J I k (g i).1).1) 1) (k, x) := fun k g x => by
      rw [Finset.card_filter]; simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
    have hcount1 := hcnt 0 p1; have hcount2 := hcnt 1 p2; have hcount3 := hcnt 2 p3
    have hμ_0 : ∀ x, μ (0, x) = (if x = a then 1 else 0) + μ1 (0, x) := fun x => by
      dsimp [μ, μ2, μ3]; simp [Finsupp.finsetSum_apply, Finsupp.single_apply, Prod.mk.injEq, eq_comm (a := a)]
    have hμ_1 : ∀ x, μ (1, x) = (if x = a then 1 else 0) + μ2 (1, x) := fun x => by
      dsimp [μ, μ1, μ3]; simp [Finsupp.finsetSum_apply, Finsupp.single_apply, Prod.mk.injEq, eq_comm (a := a)]
    have hμ_2 : ∀ x, μ (2, x) = (if x = a then 1 else 0) + μ3 (2, x) := fun x => by
      dsimp [μ, μ1, μ2]; simp [Finsupp.finsetSum_apply, Finsupp.single_apply, Prod.mk.injEq, eq_comm (a := a)]
    have hno_a : ∀ (k : Fin 3) (g : Fin κ → H), (∀ x, μ (k, x) = (if x = a then 1 else 0) +
        (Finset.univ.filter fun i : Fin κ => (J I k (g i).1).1 = x).card) → ∀ i, (J I k (g i).1).1 ≠ a :=
      fun k g hg i heq => by
        have h1 := hμ_val k a; rw [hg a] at h1; simp only [↓reduceIte] at h1
        have : 0 < (Finset.univ.filter fun j : Fin κ => (J I k (g j).1).1 = a).card :=
          Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩⟩; omega
    have hno_a1 := hno_a 0 p1 fun x => by rw [hμ_0 x, ← hcount1 x]
    have hno_a2 := hno_a 1 p2 fun x => by rw [hμ_1 x, ← hcount2 x]
    have hno_a3 := hno_a 2 p3 fun x => by rw [hμ_2 x, ← hcount3 x]
    have hs1' : ∀ i, (I (p1 i)).2.1 = Fin.rev (I (p1 i)).1 :=
      fun i => by simpa [J, (p1 i).2, ↓reduceDIte, Subtype.coe_eta, bi13PairOf] using hsing1 i
    have hs2' : ∀ j, (I (p2 j)).2.2 = Fin.rev (I (p2 j)).2.1 :=
      fun j => by simpa [J, (p2 j).2, ↓reduceDIte, Subtype.coe_eta, bi13PairOf] using hsing2 j
    have hs3' : ∀ l, (I (p3 l)).1 = Fin.rev (I (p3 l)).2.2 :=
      fun l => by simpa [J, (p3 l).2, ↓reduceDIte, Subtype.coe_eta, bi13PairOf] using hsing3 l
    have ha1' : ∀ i, (I (p1 i)).1 ≠ a := fun i => by simpa [J, (p1 i).2, bi13PairOf] using hno_a1 i
    have ha2' : ∀ j, (I (p2 j)).2.1 ≠ a := fun j => by simpa [J, (p2 j).2, bi13PairOf] using hno_a2 j
    have ha3' : ∀ l, (I (p3 l)).2.2 ≠ a := fun l => by simpa [J, (p3 l).2, bi13PairOf] using hno_a3 l
    have hp1m : ∀ i : Fin κ, (i.succ, (0 : Fin (κ + 1)), (0 : Fin (κ + 1))) ∈ H := fun i => (p1 i).2
    have hp2m : ∀ j : Fin κ, ((0 : Fin (κ + 1)), j.succ, (0 : Fin (κ + 1))) ∈ H := fun j => (p2 j).2
    have hp3m : ∀ l : Fin κ, ((0 : Fin (κ + 1)), (0 : Fin (κ + 1)), l.succ) ∈ H := fun l => (p3 l).2
    have hy_p0 : y1 = p0.1 ∧ y2 = p0.1 ∧ y3 = p0.1 := by
      refine ⟨?_, ?_, ?_⟩
      · dsimp [H] at hy1_mem; rw [slice1_hookDesign_zero] at hy1_mem
        rcases Finset.mem_insert.mp hy1_mem with h | h; · exact h
        · rcases Finset.mem_union.mp h with h | h <;> rcases Finset.mem_image.mp h with ⟨idx, _, rfl⟩
          · exact absurd (by simpa [J, hp2m idx, bi13PairOf, a, p2] using congrArg Prod.snd hy1_eq) (ha2' idx)
          · have hr : (I (p3 idx)).1 = a := by simpa [J, hp3m idx, bi13PairOf, a, p3] using congrArg Prod.fst hy1_eq
            rw [hs3' idx] at hr; exact absurd (Fin.rev_inj.mp (hr.trans (finRev_bi13Mid hm).symm)) (ha3' idx)
      · dsimp [H] at hy2_mem; rw [slice2_hookDesign_zero] at hy2_mem
        rcases Finset.mem_insert.mp hy2_mem with h | h; · exact h
        · rcases Finset.mem_union.mp h with h | h <;> rcases Finset.mem_image.mp h with ⟨idx, _, rfl⟩
          · have hr : (I (p1 idx)).2.1 = a := by simpa [J, hp1m idx, bi13PairOf, a, p1] using congrArg Prod.fst hy2_eq
            rw [hs1' idx] at hr; exact absurd (Fin.rev_inj.mp (hr.trans (finRev_bi13Mid hm).symm)) (ha1' idx)
          · exact absurd (by simpa [J, hp3m idx, bi13PairOf, a, p3] using congrArg Prod.snd hy2_eq) (ha3' idx)
      · dsimp [H] at hy3_mem; rw [slice3_hookDesign_zero] at hy3_mem
        rcases Finset.mem_insert.mp hy3_mem with h | h; · exact h
        · rcases Finset.mem_union.mp h with h | h <;> rcases Finset.mem_image.mp h with ⟨idx, _, rfl⟩
          · exact absurd (by simpa [J, hp1m idx, bi13PairOf, a, p1] using congrArg Prod.snd hy3_eq) (ha1' idx)
          · have hr : (I (p2 idx)).2.2 = a := by simpa [J, hp2m idx, bi13PairOf, a, p2] using congrArg Prod.fst hy3_eq
            rw [hs2' idx] at hr; exact absurd (Fin.rev_inj.mp (hr.trans (finRev_bi13Mid hm).symm)) (ha2' idx)
    have hIp0 : I p0 = (a, a, a) := by
      have h1 := hy1_eq; rw [hy_p0.1] at h1; have h2 := hy2_eq; rw [hy_p0.2.1] at h2
      rcases hIp : I p0 with ⟨_, _, _⟩; simp only [J, p0.2, ↓reduceDIte, Subtype.coe_eta, bi13PairOf, hIp] at h1 h2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1; obtain ⟨_, rfl⟩ := Prod.mk.inj h2; rfl
    have hJp0 : ∀ k, J I k p0.1 = (a, a) := fun k => by
      simp only [J, p0.2, ↓reduceDIte, Subtype.coe_eta, hIp0]; fin_cases k <;> rfl
    let o : Fin m := 0; let w : Fin m := Fin.rev 0
    have hoa : o ≠ a := (bi13Mid_ne_zero hm3).symm; have hwa : w ≠ a := (bi13Mid_ne_revZero hm3 hm).symm
    have how : o ≠ w := zero_ne_revZero hm3
    have hcw3 : (Finset.univ.filter fun l : Fin κ => (J I 2 (p3 l).1).1 = w).card = m - 1 := by
      have h1 := hμ_val 2 w; rw [hμ_2 w] at h1; simp only [hwa, ↓reduceIte, zero_add] at h1
      rw [hcount3 w, h1, show w.val = m - 1 by simp [w], show (Fin.rev w).val = 0 by simp [w]]; omega
    let τ : (Fin m × Fin m) ≃ (Fin m × Fin m) :=
      ⟨fun q => (q.2, Fin.rev q.1), fun q => (Fin.rev q.2, q.1), fun ⟨_, _⟩ => by simp, fun ⟨_, _⟩ => by simp⟩
    have hτaa : τ (a, a) = (a, a) := Prod.ext rfl (finRev_bi13Mid hm)
    let inS : (Fin m × Fin m) → Prop := fun q => ∃ l : Fin κ, J I 0 (p3 l).1 = q
    have hbij : ∀ {e : Finset _} {k : Fin 3}, e.card = m * m → Set.InjOn (J I k) e →
        Function.Bijective (fun c : Fin e.card => J I k (sliceElem e c)) := fun hc' hj' =>
      (Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun _ _ h => sliceElem_injective _ (hj' (sliceElem_mem _ _) (sliceElem_mem _ _) h),
         by rw [Fintype.card_fin, hc', Fintype.card_prod, Fintype.card_fin]⟩
    have hbij1 := hbij hc1 hinj1; have hbij2 := hbij hc2 hinj2; have hbij3 := hbij hc3 hinj3
    have hp2_S : ∀ {q : Fin m × Fin m}, q ≠ (a, a) → ((∃ j : Fin κ, J I 0 (p2 j).1 = q) ↔ ¬ inS q) := fun {q} hq => by
      refine ⟨fun ⟨j, hj⟩ ⟨l, hl⟩ => absurd (congrArg (·.2.1) (hinj1 (hp2_s1 j) (hp3_s1 l) (hj.trans hl.symm)))
        (Fin.succ_ne_zero _), fun hnot => ?_⟩
      obtain ⟨c, hc⟩ := hbij1.surjective q
      obtain ⟨x, hmem, hxq⟩ : ∃ x ∈ slice1 (hookDesign κ) 0, J I 0 x = q := ⟨_, sliceElem_mem _ c, hc⟩
      rw [slice1_hookDesign_zero] at hmem; rcases Finset.mem_insert.mp hmem with rfl | h12
      · exact absurd (hxq.symm.trans (hJp0 0)) hq
      · rcases Finset.mem_union.mp h12 with h | h <;> rcases Finset.mem_image.mp h with ⟨idx, _, rfl⟩
        · exact ⟨idx, hxq⟩
        · exact absurd ⟨idx, hxq⟩ hnot
    have hτ3 : ∀ l : Fin κ, J I 1 (p3 l).1 = τ (J I 0 (p3 l).1) := fun l => by
      have h := hsing3 l; simp only [J, (p3 l).2, ↓reduceDIte, Subtype.coe_eta, bi13PairOf, τ] at h ⊢
      exact Prod.ext rfl (by simpa [Fin.rev_rev] using (congrArg Fin.rev h).symm)
    have hτ1 : ∀ i : Fin κ, J I 2 (p1 i).1 = τ (J I 1 (p1 i).1) := fun i => by
      have h := hsing1 i; simp only [J, (p1 i).2, ↓reduceDIte, Subtype.coe_eta, bi13PairOf, τ] at h ⊢
      exact Prod.ext rfl (by simpa [Fin.rev_rev] using (congrArg Fin.rev h).symm)
    have hτ2 : ∀ j : Fin κ, J I 0 (p2 j).1 = τ (J I 2 (p2 j).1) := fun j => by
      have h := hsing2 j; simp only [J, (p2 j).2, ↓reduceDIte, Subtype.coe_eta, bi13PairOf, τ] at h ⊢
      exact Prod.ext rfl (by simpa [Fin.rev_rev] using (congrArg Fin.rev h).symm)
    have hp1_S : ∀ {q : Fin m × Fin m},
        q ≠ (a, a) → ((∃ i : Fin κ, J I 1 (p1 i).1 = q) ↔ ¬ inS (τ.symm q)) := fun {q} hq => by
      have hqs : τ.symm q ≠ (a, a) := fun h => hq (by have := congrArg τ h; rwa [τ.apply_symm_apply, hτaa] at this)
      refine ⟨fun ⟨i, hi⟩ ⟨l, hl⟩ => absurd (congrArg (·.1) (hinj2 (hp1_s2 i) (hp3_s2 l)
          (by rw [hτ3 l, hl, τ.apply_symm_apply, ← hi]))) (Fin.succ_ne_zero _), fun hnot => ?_⟩
      obtain ⟨c, hc⟩ := hbij2.surjective q
      obtain ⟨x, hmem, hxq⟩ : ∃ x ∈ slice2 (hookDesign κ) 0, J I 1 x = q := ⟨_, sliceElem_mem _ c, hc⟩
      rw [slice2_hookDesign_zero] at hmem; rcases Finset.mem_insert.mp hmem with rfl | h13
      · exact absurd (hxq.symm.trans (hJp0 1)) hq
      · rcases Finset.mem_union.mp h13 with h | h <;> rcases Finset.mem_image.mp h with ⟨idx, _, rfl⟩
        · exact ⟨idx, hxq⟩
        · exact absurd ⟨idx, by rw [← τ.symm_apply_apply (J I 0 (p3 idx).1), ← hτ3 idx, hxq]⟩ hnot
    have hp2_S3 : ∀ {q : Fin m × Fin m},
        q ≠ (a, a) → ((∃ j : Fin κ, J I 2 (p2 j).1 = q) ↔ inS (τ.symm (τ.symm q))) := fun {q} hq => by
      have hqs : τ.symm q ≠ (a, a) := fun h => hq (by have := congrArg τ h; rwa [τ.apply_symm_apply, hτaa] at this)
      refine ⟨fun ⟨j, hj⟩ => by_contradiction fun hnot => ?_, fun hin => ?_⟩
      · obtain ⟨i, hi⟩ := (hp1_S hqs).mpr hnot
        exact absurd (congrArg (·.1) (hinj3 (hp2_s3 j) (hp1_s3 i)
          (by rw [hτ1 i, hi, τ.apply_symm_apply, ← hj]))).symm (Fin.succ_ne_zero _)
      · obtain ⟨c, hc⟩ := hbij3.surjective q
        obtain ⟨x, hmem, hxq⟩ : ∃ x ∈ slice3 (hookDesign κ) 0, J I 2 x = q := ⟨_, sliceElem_mem _ c, hc⟩
        rw [slice3_hookDesign_zero] at hmem; rcases Finset.mem_insert.mp hmem with rfl | h12
        · exact absurd (hxq.symm.trans (hJp0 2)) hq
        · rcases Finset.mem_union.mp h12 with h | h <;> rcases Finset.mem_image.mp h with ⟨idx, _, rfl⟩
          · exact absurd hin ((hp1_S hqs).mp ⟨idx, by rw [← τ.symm_apply_apply (J I 1 (p1 idx).1), ← hτ1 idx, hxq]⟩)
          · exact ⟨idx, hxq⟩
    have hτ_invS : ∀ {q : Fin m × Fin m}, q ≠ (a, a) → (inS (τ q) ↔ ¬ inS q) := fun {q} hq => by
      have hτsq : τ.symm q ≠ (a, a) := fun h => hq (by have := congrArg τ h; rwa [τ.apply_symm_apply, hτaa] at this)
      have hstep : ∀ q0 : Fin m × Fin m, q0 ≠ (a, a) → (inS (τ (τ q0)) ↔ ¬ inS (τ q0)) := fun q0 hq0 => by
        have h1' := hp2_S (fun h => hq0 (τ.injective (h.trans hτaa.symm))); have h2' := hp2_S3 hq0
        have hiff' : (∃ j : Fin κ, J I 0 (p2 j).1 = τ q0) ↔ (∃ j : Fin κ, J I 2 (p2 j).1 = q0) :=
          ⟨fun ⟨j, hj⟩ => ⟨j, τ.injective (by rw [← hτ2 j, hj])⟩, fun ⟨j, hj⟩ => ⟨j, by rw [hτ2 j, hj]⟩⟩
        have hs2 : τ.symm (τ.symm q0) = τ (τ q0) := by rcases q0 with ⟨_, _⟩; ext <;> simp [τ]
        rwa [hiff', h2', hs2] at h1'
      simpa [τ.apply_symm_apply] using hstep (τ.symm q) hτsq
    have hrow_o : (Finset.univ.filter fun j : Fin m => inS (o, j)).card = m - 1 := by
      have hfst_o : ∀ l, (J I 2 (p3 l).1).1 = w → (I (p3 l)).1 = o := fun l hw => by
        have hs := hsing3 l; simp only [J, (p3 l).2, ↓reduceDIte, Subtype.coe_eta, bi13PairOf] at hw hs
        rw [hs, hw]; exact Fin.rev_rev 0
      rw [← hcw3]; symm; refine Finset.card_bij (fun l _ => (J I 0 (p3 l).1).2) (fun l hl => ?_)
        (fun l₁ hl₁ l₂ hl₂ h2 => Fin.succ_injective _ (congrArg (·.2.2) (hinj1 (hp3_s1 l₁) (hp3_s1 l₂) (by
          simp only [J, (p3 l₁).2, (p3 l₂).2, ↓reduceDIte, Subtype.coe_eta, bi13PairOf,
            hfst_o l₁ (Finset.mem_filter.mp hl₁).2, hfst_o l₂ (Finset.mem_filter.mp hl₂).2]; exact Prod.ext rfl (by
              simpa [J, (p3 l₁).2, (p3 l₂).2, bi13PairOf] using h2)))))
        (fun j hj => by
          obtain ⟨l, hl⟩ := (Finset.mem_filter.mp hj).2
          refine ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, congrArg Prod.snd hl⟩
          have hs := hsing3 l; simp only [J, (p3 l).2, ↓reduceDIte, Subtype.coe_eta, bi13PairOf] at hl hs ⊢
          have h1 := congrArg Fin.rev (hs.symm.trans (congrArg (Prod.fst : Fin m × Fin m → Fin m) hl))
          rwa [Fin.rev_rev] at h1)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, ?_⟩
      simp only [J, (p3 l).2, ↓reduceDIte, Subtype.coe_eta, bi13PairOf, hfst_o l (Finset.mem_filter.mp hl).2]
    have hoo_not_aa : (o, o) ≠ (a, a) := fun h => hoa (congrArg Prod.fst h)
    have how_not_aa : (o, w) ≠ (a, a) := fun h => hoa (congrArg Prod.fst h)
    have hww_not_aa : (w, w) ≠ (a, a) := fun h => hwa (congrArg Prod.fst h)
    have hwo_not_aa : (w, o) ≠ (a, a) := fun h => hwa (congrArg Prod.fst h)
    have hnot_card : (Finset.univ.filter fun j : Fin m => ¬ inS (o, j)).card = 1 := by
      have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m))) (p := fun j => inS
        (o, j))
      rw [hrow_o, Finset.card_fin] at hsum; omega
    have h_or : inS (o, o) ∨ inS (o, w) := by
      by_contra hnone; rw [not_or] at hnone
      have hsub : {o, w} ⊆ Finset.univ.filter fun j : Fin m => ¬ inS (o, j) := fun j hj => by
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnone.1⟩
        · rw [Finset.mem_singleton.mp hj']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnone.2⟩
      have hc := Finset.card_le_card hsub; rw [Finset.card_pair how, hnot_card] at hc; omega
    have h_ow : inS (o, w) ↔ ¬ inS (o, o) := hτ_invS hoo_not_aa
    have h_ww : inS (w, w) ↔ inS (o, o) := by
      rw [← show τ (o, w) = (w, w) from rfl, hτ_invS how_not_aa, h_ow, not_not]
    have h_wo : inS (w, o) ↔ ¬ inS (o, o) := by
      rw [← show τ (w, w) = (w, o) from Prod.ext rfl (Fin.rev_rev 0), hτ_invS hww_not_aa, h_ww]
    have hp1_pair : ∀ x, x ≠ (a, a) → ¬ inS (τ.symm x) → ∃ i : Fin κ, J I 1 (p1 i).1 = x :=
      fun x h1 h2 => (hp1_S h1).mpr h2
    have hp2_pair : ∀ x, x ≠ (a, a) → ¬ inS x → ∃ j : Fin κ, J I 0 (p2 j).1 = x :=
      fun x h1 h2 => (hp2_S h1).mpr h2
    have hsing_p3 : ∀ l q1 q2, J I 0 (p3 l).1 = (q1, q2) → I (p3 l) = (q1, q2, Fin.rev q1) := fun l q1 q2 hl => by
      have hs := hsing3 l; rcases hp3 : I (p3 l) with ⟨_, _, _⟩
      simp only [J, (p3 l).2, ↓reduceDIte, Subtype.coe_eta, bi13PairOf, hp3] at hl hs
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hl; rw [hs, Fin.rev_rev]
    have hsing_p2 : ∀ j q1 q2, J I 0 (p2 j).1 = (q1, q2) → I (p2 j) = (q1, q2, Fin.rev q2) := fun j q1 q2 hj => by
      have hs := hsing2 j; rcases hp2 : I (p2 j) with ⟨_, _, _⟩
      simp only [J, (p2 j).2, ↓reduceDIte, Subtype.coe_eta, bi13PairOf, hp2] at hj hs
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hj; rw [hs]
    have hsing_p1 : ∀ i q1 q2, J I 1 (p1 i).1 = (q1, q2) → I (p1 i) = (Fin.rev q1, q1, q2) := fun i q1 q2 hi => by
      have hs := hsing1 i; rcases hp1 : I (p1 i) with ⟨_, _, _⟩
      simp only [J, (p1 i).2, ↓reduceDIte, Subtype.coe_eta, bi13PairOf, hp1] at hi hs
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hi; rw [hs, Fin.rev_rev]
    have hΨ1 : ∀ i, (bi13Involution I) (p1 i) = bi13SwapTriple 0 (I (p1 i)) :=
      fun i => by simp [bi13Involution, p1, Fin.succ_ne_zero]
    have hΨ2 : ∀ j, (bi13Involution I) (p2 j) = bi13SwapTriple 1 (I (p2 j)) :=
      fun j => by simp [bi13Involution, p2, Fin.succ_ne_zero]
    have hΨ3 : ∀ l, (bi13Involution I) (p3 l) = bi13SwapTriple 2 (I (p3 l)) :=
      fun l => by simp [bi13Involution, p3, Fin.succ_ne_zero]
    have hE_neg : ∀ (u3 v3 u2 v2 u1 v1 w1 z1 : Fin κ), (w1 = u1 ∧ z1 = v1) ∨ (w1 = v1 ∧ z1 = u1) →
        (p3 u3).1 ≠ (p3 v3).1 → (p2 u2).1 ≠ (p2 v2).1 → (p1 u1).1 ≠ (p1 v1).1 → (bi13Involution I) (p3 u3) ≠ I (p3 u3) →
        bi13PairOf 0 ((bi13Involution I) (p3 u3)) = bi13PairOf 0 (I (p2 u2)) →
        bi13PairOf 0 ((bi13Involution I) (p2 u2)) = bi13PairOf 0 (I (p3 v3)) →
        bi13PairOf 0 ((bi13Involution I) (p3 v3)) = bi13PairOf 0 (I (p2 v2)) →
        bi13PairOf 0 ((bi13Involution I) (p2 v2)) = bi13PairOf 0 (I (p3 u3)) →
        bi13PairOf 1 ((bi13Involution I) (p3 u3)) = bi13PairOf 1 (I (p1 w1)) →
        bi13PairOf 1 ((bi13Involution I) (p1 w1)) = bi13PairOf 1 (I (p3 v3)) →
        bi13PairOf 1 ((bi13Involution I) (p3 v3)) = bi13PairOf 1 (I (p1 z1)) →
        bi13PairOf 1 ((bi13Involution I) (p1 z1)) = bi13PairOf 1 (I (p3 u3)) →
        bi13PairOf 2 ((bi13Involution I) (p2 u2)) = bi13PairOf 2 (I (p1 u1)) →
        bi13PairOf 2 ((bi13Involution I) (p1 u1)) = bi13PairOf 2 (I (p2 v2)) →
        bi13PairOf 2 ((bi13Involution I) (p2 v2)) = bi13PairOf 2 (I (p1 v1)) →
        bi13PairOf 2 ((bi13Involution I) (p1 v1)) = bi13PairOf 2 (I (p2 u2)) →
        (∀ l, l ≠ u3 → l ≠ v3 → (bi13Involution I) (p3 l) = I (p3 l)) →
        (∀ j, j ≠ u2 → j ≠ v2 → (bi13Involution I) (p2 j) = I (p2 j)) →
        (∀ i, i ≠ u1 → i ≠ v1 → (bi13Involution I) (p1 i) = I (p1 i)) →
        E (bi13Involution I) = - E I ∧ bi13Involution I ≠ I := by
      intro u3 v3 u2 v2 u1 v1 w1 z1 hwz hne3 hne2 hne1 h_mv
        hc1a hc1b hc1c hc1d hc2a hc2b hc2c hc2d hc3a hc3b hc3c hc3d hfix3 hfix2 hfix1
      have hfix_H : ∀ x ∈ H, x ≠ (p1 u1).1 → x ≠ (p1 v1).1 → x ≠ (p2 u2).1 → x ≠ (p2 v2).1 →
          x ≠ (p3 u3).1 → x ≠ (p3 v3).1 → ∀ hx : x ∈ H, (bi13Involution I) ⟨x, hx⟩ = I ⟨x, hx⟩ := by
        intro x _ h1u h1v h2u h2v h3u h3v hx; rcases hp_mem x hx with rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨l, rfl⟩
        · simp [bi13Involution, p0]
        · exact hfix1 i (fun h => h1u (congrArg (fun k => (p1 k).1) h)) (fun h => h1v (congrArg (fun k => (p1 k).1) h))
        · exact hfix2 j (fun h => h2u (congrArg (fun k => (p2 k).1) h)) (fun h => h2v (congrArg (fun k => (p2 k).1) h))
        · exact hfix3 l (fun h => h3u (congrArg (fun k => (p3 k).1) h)) (fun h => h3v (congrArg (fun k => (p3 k).1) h))
      have hcol_eq : ∀ {k a b}, bi13PairOf k ((bi13Involution I) a) = bi13PairOf k (I b) →
          colOf k (bi13Involution I a) = colOf k (I b) := fun h => funext fun _ => by dsimp [colOf]; rw [h]
      have h_s1 := bi13_cycle4_on_slice (hS.1 0) he1H (fun p => colOf 0 (I p)) (fun p => colOf 0 (bi13Involution I p))
        (hp3_s1 u3) (hp2_s1 u2) (hp3_s1 v3) (hp2_s1 v2) (fun h => Fin.succ_ne_zero _ (congrArg (·.2.1) h).symm)
        (fun h => Fin.succ_ne_zero _ (congrArg (·.2.1) h)) (fun h => Fin.succ_ne_zero _ (congrArg (·.2.1) h).symm)
        hne3 (fun h => Fin.succ_ne_zero _ (congrArg (·.2.1) h).symm) hne2 (hcol_eq hc1a) (hcol_eq hc1b)
        (hcol_eq hc1c) (hcol_eq hc1d) fun x hx h3u h2u h3v h2v hxH => funext fun _ => by
          have hx1 := (Finset.mem_filter.mp hx).2; dsimp [colOf]
          rw [hfix_H x hxH (fun h => Fin.succ_ne_zero u1 ((congrArg Prod.fst h).symm.trans hx1))
            (fun h => Fin.succ_ne_zero v1 ((congrArg Prod.fst h).symm.trans hx1)) h2u h2v h3u h3v hxH]
      have hnewz : (p1 w1).1 ≠ (p1 z1).1 := by rcases hwz with ⟨rfl, rfl⟩ | ⟨rfl,
        rfl⟩ <;> first | exact hne1 | exact hne1.symm
      have h_s2 := bi13_cycle4_on_slice (hS.2.1 0) he2H (fun p => colOf 1 (I p)) (fun p => colOf 1 (bi13Involution I p))
        (hp3_s2 u3) (hp1_s2 w1) (hp3_s2 v3) (hp1_s2 z1) (fun h => Fin.succ_ne_zero _ (congrArg (·.1) h).symm)
        (fun h => Fin.succ_ne_zero _ (congrArg (·.1) h)) (fun h => Fin.succ_ne_zero _ (congrArg (·.1) h).symm)
        hne3 (fun h => Fin.succ_ne_zero _ (congrArg (·.1) h).symm) hnewz (hcol_eq hc2a) (hcol_eq hc2b)
        (hcol_eq hc2c) (hcol_eq hc2d) fun x hx h3u _ h3v _ hxH => funext fun _ => by
          have hx2 := (Finset.mem_filter.mp hx).2
          have h1u : x ≠ (p1 u1).1 := by rcases hwz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
          have h1v : x ≠ (p1 v1).1 := by rcases hwz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
          dsimp [colOf]; rw [hfix_H x hxH h1u h1v (fun h => Fin.succ_ne_zero u2 ((congrArg (·.2.1) h).symm.trans hx2))
            (fun h => Fin.succ_ne_zero v2 ((congrArg (·.2.1) h).symm.trans hx2)) h3u h3v hxH]
      have h_s3 := bi13_cycle4_on_slice (hS.2.2 0) he3H (fun p => colOf 2 (I p)) (fun p => colOf 2 (bi13Involution I p))
        (hp2_s3 u2) (hp1_s3 u1) (hp2_s3 v2) (hp1_s3 v1) (fun h => Fin.succ_ne_zero _ (congrArg (·.1) h).symm)
        (fun h => Fin.succ_ne_zero _ (congrArg (·.1) h)) (fun h => Fin.succ_ne_zero _ (congrArg (·.1) h).symm)
        hne2 (fun h => Fin.succ_ne_zero _ (congrArg (·.1) h).symm) hne1 (hcol_eq hc3a) (hcol_eq hc3b)
        (hcol_eq hc3c) (hcol_eq hc3d) fun x hx h2u h1u h2v h1v hxH => funext fun _ => by
          have hx3 := (Finset.mem_filter.mp hx).2; dsimp [colOf]
          rw [hfix_H x hxH h1u h1v h2u h2v (fun h => Fin.succ_ne_zero u3 ((congrArg (·.2.2) h).symm.trans hx3))
            (fun h => Fin.succ_ne_zero v3 ((congrArg (·.2.2) h).symm.trans hx3)) hxH]
      have hΨ1s : ∀ i, J (bi13Involution I) 0 (p1 i).1 = J I 0 (p1 i).1 := fun i => by simp [J, (p1 i).2, hΨ1,
        bi13SwapTriple_pairOf]
      have hΨ2s : ∀ j, J (bi13Involution I) 1 (p2 j).1 = J I 1 (p2 j).1 := fun j => by simp [J, (p2 j).2, hΨ2,
        bi13SwapTriple_pairOf]
      have hΨ3s : ∀ l, J (bi13Involution I) 2 (p3 l).1 = J I 2 (p3 l).1 := fun l => by simp [J, (p3 l).2, hΨ3,
        bi13SwapTriple_pairOf]
      refine ⟨?_, fun h => h_mv (congrFun h (p3 u3))⟩
      rw [hE_split (bi13Involution I), hE_split I, h_s1, h_s2, h_s3]; simp_rw [monX, hΨ1s, hΨ2s, hΨ3s]; ring
    have hinj_p3 : ∀ a b, bi13PairOf 0 (I (p3 a)) = bi13PairOf 0 (I (p3 b)) → a = b := fun a b h =>
      Fin.succ_injective _ (congrArg (·.2.2) (hinj1 (hp3_s1 a) (hp3_s1 b)
        (by simp only [J, (p3 a).2, (p3 b).2, ↓reduceDIte, Subtype.coe_eta, h])))
    have hinj_p2 : ∀ a b, bi13PairOf 0 (I (p2 a)) = bi13PairOf 0 (I (p2 b)) → a = b := fun a b h =>
      Fin.succ_injective _ (congrArg (·.2.1) (hinj1 (hp2_s1 a) (hp2_s1 b)
        (by simp only [J, (p2 a).2, (p2 b).2, ↓reduceDIte, Subtype.coe_eta, h])))
    have hinj_p1 : ∀ a b, bi13PairOf 1 (I (p1 a)) = bi13PairOf 1 (I (p1 b)) → a = b := fun a b h =>
      Fin.succ_injective _ (congrArg (·.1) (hinj2 (hp1_s2 a) (hp1_s2 b)
        (by simp only [J, (p1 a).2, (p1 b).2, ↓reduceDIte, Subtype.coe_eta, h])))
    have hτ_so : τ.symm (o, o) = (w, o) := rfl; have hτ_sow : τ.symm (o, w) = (o, o) := Prod.ext (Fin.rev_rev 0) rfl
    have hτ_sww : τ.symm (w, w) = (o, w) := Prod.ext (Fin.rev_rev 0) rfl; have hτ_swo : τ.symm (w, o) = (w, w) := rfl
    have hrun : ∀ (h_flag : Bool) (u3 v3 u2 v2 u1 v1 : Fin κ)
        (hu3 : I (p3 u3) = if h_flag then (o, o, w) else (o, w, w))
        (hv3 : I (p3 v3) = if h_flag then (w, w, o) else (w, o, o))
        (hu2 : I (p2 u2) = if h_flag then (o, w, o) else (o, o, w))
        (hv2 : I (p2 v2) = if h_flag then (w, o, w) else (w, w, o))
        (hu1 : I (p1 u1) = if h_flag then (w, o, o) else (w, o, w))
        (hv1 : I (p1 v1) = if h_flag then (o, w, w) else (o, w, o))
        (ho_ok : if h_flag then inS (o, o) else ¬ inS (o, o)),
        E (bi13Involution I) = - E I ∧ bi13Involution I ≠ I := by
      intro h_flag u3 v3 u2 v2 u1 v1 hu3 hv3 hu2 hv2 hu1 hv1 ho_ok
      refine hE_neg u3 v3 u2 v2 u1 v1 (if h_flag then v1 else u1) (if h_flag then u1 else v1)
        (by cases h_flag <;> simp) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro h; have := congrArg (fun x => (J I 0 x).1) h; cases h_flag <;> simp only [J, (p3 u3).2, (p3 v3).2,
        ↓reduceDIte, Subtype.coe_eta, hu3, hv3, ↓reduceIte, Bool.false_eq_true, bi13PairOf] at this <;> exact how this
      · intro h; have := congrArg (fun x => (J I 0 x).1) h; cases h_flag <;> simp only [J, (p2 u2).2, (p2 v2).2,
        ↓reduceDIte, Subtype.coe_eta, hu2, hv2, ↓reduceIte, Bool.false_eq_true, bi13PairOf] at this <;> exact how this
      · intro h; have := congrArg (fun x => (J I 1 x).1) h; cases h_flag <;> simp only [J, (p1 u1).2, (p1 v1).2,
        ↓reduceDIte, Subtype.coe_eta, hu1, hv1, ↓reduceIte, Bool.false_eq_true, bi13PairOf] at this <;> exact how this
      all_goals
        first
        | (cases h_flag <;> simp [o, w, hΨ3, hΨ2, hΨ1, hu3, hv3, hu2, hv2, hu1, hv1, bi13SwapTriple,
            swapTwoPairs, bi13PairOf, how, how.symm]; done)
        | (intro l hl1 hl2; rw [hΨ3]
           simp only [bi13SwapTriple, show ((2 : Fin 3) = 0) ↔ False by decide,
             show ((2 : Fin 3) = 1) ↔ False by decide, ite_false]
           refine swapTwoPairs_eq_self_of_ne ?_ ?_ ?_ ?_ <;> intro heq <;> cases h_flag
           · exact ho_ok ⟨l, by simp [J, (p3 l).2, Subtype.coe_eta, heq, bi13PairOf, o]⟩
           · exact hl1 (hinj_p3 l u3 (by simp [heq, hu3, bi13PairOf, o, w]))
           · exact hl1 (hinj_p3 l u3 (by simp [heq, hu3, bi13PairOf, o, w]))
           · exact h_ow.mp ⟨l, by simp [J, (p3 l).2, Subtype.coe_eta, heq, bi13PairOf, o, w]⟩ ho_ok
           · exact ho_ok (h_ww.mp ⟨l, by simp [J, (p3 l).2, Subtype.coe_eta, heq, bi13PairOf, w]⟩)
           · exact hl2 (hinj_p3 l v3 (by simp [heq, hv3, bi13PairOf, o, w]))
           · exact hl2 (hinj_p3 l v3 (by simp [heq, hv3, bi13PairOf, o, w]))
           · exact h_wo.mp ⟨l, by simp [J, (p3 l).2, Subtype.coe_eta, heq, bi13PairOf, o, w]⟩ ho_ok)
        | (intro j hj1 hj2; rw [hΨ2]
           simp only [bi13SwapTriple, show ((1 : Fin 3) = 0) ↔ False by decide, ite_false, ite_true]
           refine swapTwoPairs_eq_self_of_ne ?_ ?_ ?_ ?_ <;> intro heq <;> cases h_flag
           · exact (hp2_S how_not_aa).mp ⟨j, by simp [J, (p2 j).2, Subtype.coe_eta, heq, bi13PairOf, o, w]⟩
               (h_ow.mpr ho_ok)
           · exact hj1 (hinj_p2 j u2 (by simp [heq, hu2, bi13PairOf, o, w]))
           · exact hj2 (hinj_p2 j v2 (by simp [heq, hv2, bi13PairOf, o, w]))
           · exact (hp2_S hww_not_aa).mp ⟨j, by simp [J, (p2 j).2, Subtype.coe_eta, heq, bi13PairOf, w]⟩
               (h_ww.mpr ho_ok)
           · exact (hp2_S hwo_not_aa).mp ⟨j, by simp [J, (p2 j).2, Subtype.coe_eta, heq, bi13PairOf, o, w]⟩
               (h_wo.mpr ho_ok)
           · exact hj2 (hinj_p2 j v2 (by simp [heq, hv2, bi13PairOf, o, w]))
           · exact hj1 (hinj_p2 j u2 (by simp [heq, hu2, bi13PairOf, o, w]))
           · exact (hp2_S hoo_not_aa).mp ⟨j, by simp [J, (p2 j).2, Subtype.coe_eta, heq, bi13PairOf, o]⟩ ho_ok)
        | (intro i hi1 hi2; rw [hΨ1]
           simp only [bi13SwapTriple, ite_true]
           refine swapTwoPairs_eq_self_of_ne ?_ ?_ ?_ ?_ <;> intro heq <;> cases h_flag
           · exact (hp1_S hoo_not_aa).mp ⟨i, by simp [J, (p1 i).2, Subtype.coe_eta, heq, bi13PairOf, o]⟩
               (by rw [hτ_so]; exact h_wo.mpr ho_ok)
           · exact hi1 (hinj_p1 i u1 (by simp [heq, hu1, bi13PairOf, o, w]))
           · exact hi1 (hinj_p1 i u1 (by simp [heq, hu1, bi13PairOf, o, w]))
           · exact (hp1_S how_not_aa).mp ⟨i, by simp [J, (p1 i).2, Subtype.coe_eta, heq, bi13PairOf, o, w]⟩
               (by rw [hτ_sow]; exact ho_ok)
           · exact (hp1_S hww_not_aa).mp ⟨i, by simp [J, (p1 i).2, Subtype.coe_eta, heq, bi13PairOf, w]⟩
               (by rw [hτ_sww]; exact h_ow.mpr ho_ok)
           · exact hi2 (hinj_p1 i v1 (by simp [heq, hv1, bi13PairOf, o, w]))
           · exact hi2 (hinj_p1 i v1 (by simp [heq, hv1, bi13PairOf, o, w]))
           · exact (hp1_S hwo_not_aa).mp ⟨i, by simp [J, (p1 i).2, Subtype.coe_eta, heq, bi13PairOf, o, w]⟩
               (by rw [hτ_swo]; exact h_ww.mpr ho_ok))
    rcases h_or with h_oo | h_ow'
    · obtain ⟨u3, hu3⟩ := id h_oo; obtain ⟨v3, hv3⟩ := h_ww.mpr h_oo
      obtain ⟨u2, hu2⟩ := hp2_pair (o, w) how_not_aa (fun h => h_ow.mp h h_oo)
      obtain ⟨v2, hv2⟩ := hp2_pair (w, o) hwo_not_aa (fun h => h_wo.mp h h_oo)
      obtain ⟨u1, hu1⟩ := hp1_pair (o, o) hoo_not_aa (by rw [hτ_so]; exact fun h => h_wo.mp h h_oo)
      obtain ⟨v1, hv1⟩ := hp1_pair (w, w) hww_not_aa (by rw [hτ_sww]; exact fun h => h_ow.mp h h_oo)
      exact hrun true u3 v3 u2 v2 u1 v1 (by simpa [o, w] using hsing_p3 u3 o o hu3)
        (by simpa [o, w] using hsing_p3 v3 w w hv3)
        (by simpa [o, w] using hsing_p2 u2 o w hu2) (by simpa [o, w] using hsing_p2 v2 w o hv2)
        (by simpa [o, w] using hsing_p1 u1 o o hu1) (by simpa [o, w] using hsing_p1 v1 w w hv1) h_oo
    · have hnot_oo : ¬ inS (o, o) := fun h => h_ow.mp h_ow' h
      obtain ⟨u3, hu3⟩ := id h_ow'; obtain ⟨v3, hv3⟩ := h_wo.mpr hnot_oo
      obtain ⟨u2, hu2⟩ := hp2_pair (o, o) hoo_not_aa hnot_oo
      obtain ⟨v2, hv2⟩ := hp2_pair (w, w) hww_not_aa (fun h => hnot_oo (h_ww.mp h))
      obtain ⟨u1, hu1⟩ := hp1_pair (o, w) how_not_aa (by rw [hτ_sow]; exact hnot_oo)
      obtain ⟨v1, hv1⟩ := hp1_pair (w, o) hwo_not_aa (by rw [hτ_swo]; exact fun h => hnot_oo (h_ww.mp h))
      exact hrun false u3 v3 u2 v2 u1 v1 (by simpa [o, w] using hsing_p3 u3 o w hu3)
        (by simpa [o, w] using hsing_p3 v3 w o hv3)
        (by simpa [o, w] using hsing_p2 u2 o o hu2) (by simpa [o, w] using hsing_p2 v2 w w hv2)
        (by simpa [o, w] using hsing_p1 u1 o w hu1) (by simpa [o, w] using hsing_p1 v1 w o hv1) hnot_oo
  refine Finset.sum_involution (fun I _ => bi13Involution I) (fun I _ => ?_) (fun I _ hfI => (hmain I hfI).2)
    (fun _ _ => Finset.mem_univ _) (fun I _ => bi13Involution_involutive hm3 I)
  change f I + f (bi13Involution I) = 0; by_cases hfI : f I = 0
  · by_cases hfΨ : f (bi13Involution I) = 0; · rw [hfI, hfΨ, add_zero]
    · have ⟨hE, _⟩ := hmain (bi13Involution I) hfΨ; rw [bi13Involution_involutive hm3 I] at hE
      have h' : f I = - f (bi13Involution I) := by dsimp [f]; rw [hE, map_neg]
      rw [hfI] at h'; exact absurd (neg_eq_zero.mp h'.symm) hfΨ
  · have ⟨hE, _⟩ := hmain I hfI; have hneg : f (bi13Involution I) = - f I := by dsimp [f]; rw [hE, map_neg]
    rw [hneg, add_neg_cancel]

/-! ### Subsection 4.3a: Sylvester Distinct-Roots Criterion & Full `m ≡ 3 (mod 4)` Parity Vanishing -/
/-- Sylvester matrix of two univariate polynomials `p, q : Polynomial R` of dimension `dq + dp`. -/
noncomputable def sylvesterMat {R : Type*} [CommRing R] (p q : Polynomial R) (dp dq : Nat) :
    Matrix (Fin (dq + dp)) (Fin (dq + dp)) R := fun r j =>
  if j.val < dq then if j.val ≤ r.val then p.coeff (r.val - j.val) else 0
  else let k := j.val - dq; if k ≤ r.val then q.coeff (r.val - k) else 0
/-- `sylvesterMat` commutes with any commutative-ring homomorphism `f : R →+* S`. -/
theorem sylvesterMat_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (p q : Polynomial R) (dp dq : Nat) :
    f.mapMatrix (sylvesterMat p q dp dq) = sylvesterMat (p.map f) (q.map f) dp dq := by
  ext r j; simp only [RingHom.mapMatrix_apply, Matrix.map_apply, sylvesterMat]
  split_ifs <;> simp [Polynomial.coeff_map]
private lemma sylvester_sum_mul_coeff {R : Type*} [CommRing R] (d : Nat) (p f : Polynomial R)
    (hf : ∀ k, d ≤ k → f.coeff k = 0) (r : Nat) :
    (∑ j : Fin d, (if j.val ≤ r then p.coeff (r - j.val) else 0) * f.coeff j.val) = (f * p).coeff r := by
  simp_rw [ite_mul, zero_mul, ← Finset.sum_filter]
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]; symm
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.range (r + 1)) (p := fun i => i < d)]
  have hzero : ∑ i ∈ (Finset.range (r + 1)).filter (fun i => ¬ i < d), f.coeff i * p.coeff (r - i) = 0 :=
    Finset.sum_eq_zero fun i hi => by simp [hf i (by have := (Finset.mem_filter.mp hi).2; omega)]
  rw [hzero, add_zero]; refine Finset.sum_bij (fun i hi => (⟨i, (Finset.mem_filter.mp hi).2⟩ : Fin d))
    (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)⟩)
    (fun _ _ _ _ h => congrArg Fin.val h)
    (fun j hj => ⟨j.val, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2), j.isLt⟩, rfl⟩)
    (fun _ _ => mul_comm _ _)
/-- Matrix-vector product of `sylvesterMat p q dp dq` encodes `(a * p + b * q).coeff r`. -/
theorem sylvesterMat_mulVec_coeff {R : Type*} [CommRing R] (p q a b : Polynomial R) (dp dq : Nat)
    (ha : ∀ k, dq ≤ k → a.coeff k = 0) (hb : ∀ k, dp ≤ k → b.coeff k = 0) (r : Fin (dq + dp)) :
    (sylvesterMat p q dp dq *ᵥ fun j : Fin (dq + dp) =>
    if j.val < dq then a.coeff j.val else b.coeff (j.val - dq)) r = (a * p + b * q).coeff r.val := by
  simp only [Matrix.mulVec, dotProduct, sylvesterMat]; rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  have heL : ∀ j : Fin dq, ((finSumFinEquiv (m := dq) (n := dp)) (Sum.inl j)).val = j.val := fun _ => rfl
  have heR : ∀ k : Fin dp, ((finSumFinEquiv (m := dq) (n := dp)) (Sum.inr k)).val = dq + k.val := fun _ => rfl
  simp only [heL, heR, Fin.isLt, show ∀ k : Fin dp, ¬ (dq + k.val < dq) from fun k h => by omega, ↓reduceIte,
    Nat.add_sub_cancel_left]
  rw [sylvester_sum_mul_coeff dq p a ha r.val, sylvester_sum_mul_coeff dp q b hb r.val, Polynomial.coeff_add]
private lemma sylvester_finsetSum_coeff {R : Type*} [CommRing R] (n : Nat) (f : Fin n → R) (i : Nat) :
    (∑ j : Fin n, Polynomial.C (f j) * Polynomial.X ^ j.val).coeff i = if h : i < n then f ⟨i, h⟩ else 0 := by
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]; by_cases hi : i < n
  · simp only [hi, ↓reduceDIte]; rw [Finset.sum_eq_single ⟨i, hi⟩]
    · simp
    · intro j _ hj; simp [show i ≠ j.val from fun h => hj (Fin.ext h.symm)]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hi, ↓reduceDIte]
    exact Finset.sum_eq_zero fun j _ => by simp [show i ≠ j.val from fun h => hi (h ▸ j.isLt)]
private lemma sylvester_deg_lt {R : Type*} [CommRing R] (n : Nat) (f : Polynomial R)
    (hf : ∀ k, n ≤ k → f.coeff k = 0) : f = 0 ∨ f.natDegree < n := by
  by_cases h0 : f = 0
  · exact Or.inl h0
  · right; by_contra hge
    have hne := Polynomial.leadingCoeff_ne_zero.mpr h0
    rw [Polynomial.leadingCoeff, hf _ (by omega)] at hne; exact hne rfl
/-- Over any field, coprime `p, q` (`p ≠ 0`, `deg p = dp`, `deg q ≤ dq`) have invertible Sylvester matrix. -/
theorem det_sylvesterMat_ne_zero_of_isCoprime {K : Type*} [Field K] {p q : Polynomial K} {dp dq : Nat}
    (hp0 : p ≠ 0) (hpdeg : p.natDegree = dp) (hqdeg : q.natDegree ≤ dq) (hcop : IsCoprime p q) :
    (sylvesterMat p q dp dq).det ≠ 0 := by
  classical
  intro hdet; obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let a : Polynomial K := ∑ j : Fin dq, Polynomial.C (v ⟨j.val, by omega⟩) * Polynomial.X ^ j.val
  let b : Polynomial K := ∑ k : Fin dp, Polynomial.C (v ⟨dq + k.val, by omega⟩) * Polynomial.X ^ k.val
  have ha_c : ∀ i, a.coeff i = if h : i < dq then v ⟨i, by omega⟩ else 0 := sylvester_finsetSum_coeff dq _
  have hb_c : ∀ i, b.coeff i = if h : i < dp then v ⟨dq + i, by omega⟩ else 0 := sylvester_finsetSum_coeff dp _
  have ha_z : ∀ k, dq ≤ k → a.coeff k = 0 := fun k hk => by rw [ha_c]; simp [show ¬ k < dq by omega]
  have hb_z : ∀ k, dp ≤ k → b.coeff k = 0 := fun k hk => by rw [hb_c]; simp [show ¬ k < dp by omega]
  have hv_eq : (fun j : Fin (dq + dp) => if j.val < dq then a.coeff j.val else b.coeff (j.val - dq)) = v := by
    ext j; by_cases hj : j.val < dq
    · simp only [hj, ↓reduceIte, ha_c, ↓reduceDIte]
    · simp only [hj, ↓reduceIte, hb_c, show j.val - dq < dp by omega, ↓reduceDIte]
      exact congrArg v (Fin.ext (by dsimp; omega))
  have hda := sylvester_deg_lt dq a ha_z; have hdb := sylvester_deg_lt dp b hb_z
  have hsum_zero : a * p + b * q = 0 := by
    ext n; by_cases hn : n < dq + dp
    · have hm := sylvesterMat_mulVec_coeff p q a b dp dq ha_z hb_z ⟨n, hn⟩
      rw [hv_eq] at hm; rw [← hm, congrFun hv_mul ⟨n, hn⟩]; simp
    · rw [Polynomial.coeff_zero, Polynomial.coeff_add,
        hda.elim (fun h => by simp [h])
          fun _ => Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt Polynomial.natDegree_mul_le (by omega)),
        hdb.elim (fun h => by simp [h])
          fun _ => Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt Polynomial.natDegree_mul_le (by omega)),
        add_zero]
  have hb0 : b = 0 := hdb.elim id fun hlt => Polynomial.eq_zero_of_dvd_of_natDegree_lt
    (hcop.dvd_of_dvd_mul_right ⟨-a, by linear_combination hsum_zero⟩) (hpdeg ▸ hlt)
  have ha0 : a = 0 := by rw [hb0, zero_mul, add_zero, mul_eq_zero] at hsum_zero; exact hsum_zero.resolve_right hp0
  apply hv_ne; ext j; rw [← hv_eq]; simp only [ha0, hb0, Polynomial.coeff_zero, ite_self, Pi.zero_apply]
/-- Characteristic polynomial of `diag (1, 2, ..., m)` is separable over any `[CharZero K]`. -/
theorem diag_succ_charpoly_separable {K : Type*} [Field K] [CharZero K] (m : Nat) :
    Polynomial.Separable (Matrix.diagonal (fun i : Fin m => ((i.val + 1 : Nat) : K))).charpoly := by
  rw [Matrix.charpoly_diagonal]; exact Polynomial.separable_prod_X_sub_C_iff.mpr fun _ _ hij =>
    Fin.ext (by have := Nat.cast_injective (R := K) hij; omega)
/-- Over `[IsAlgClosed L]`, nonzero resultant `det(sylvesterMat p p' dp (dp-1))` implies `p.roots.Nodup`. -/
theorem nodup_roots_of_det_sylvesterMat_ne_zero {L : Type*} [Field L] [IsAlgClosed L]
    {p : Polynomial L} {dp : Nat} (hp0 : p ≠ 0) (hpdeg : p.natDegree = dp) (hdp : 2 ≤ dp)
    (hdet : (sylvesterMat p (Polynomial.derivative p) dp (dp - 1)).det ≠ 0) : p.roots.Nodup := by
  classical
  by_contra hnot
  obtain ⟨α, hcount⟩ : ∃ α : L, 2 ≤ p.roots.count α := by
    by_contra h; push Not at h; exact hnot (Multiset.nodup_iff_count_le_one.mpr fun α => Nat.lt_succ_iff.mp (h α))
  obtain ⟨r, hr⟩ : (Polynomial.X - Polynomial.C α) ^ 2 ∣ p := by
    rwa [← Polynomial.le_rootMultiplicity_iff hp0, ← Polynomial.count_roots]
  have hlin1 : (Polynomial.X - Polynomial.C α) ∣ p := ⟨(Polynomial.X - Polynomial.C α) * r, by rw [hr]; ring⟩
  have hlin2 : (Polynomial.X - Polynomial.C α) ∣ Polynomial.derivative p := by
    have hp1 : Polynomial.derivative ((Polynomial.X - Polynomial.C α) ^ 2) =
        2 * (Polynomial.X - Polynomial.C α) := by
      rw [sq, Polynomial.derivative_mul, Polynomial.derivative_sub,
        Polynomial.derivative_X, Polynomial.derivative_C, sub_zero]; ring
    exact ⟨2 * r + (Polynomial.X - Polynomial.C α) * Polynomial.derivative r,
      by rw [hr, Polynomial.derivative_mul, hp1]; ring⟩
  rcases hlin1 with ⟨b, hb⟩; rcases hlin2 with ⟨a0, ha0⟩; let a := -a0
  have hb_ne : b ≠ 0 := fun hb0 => hp0 (by rw [hb, hb0, mul_zero])
  have hdeg_lin := Polynomial.natDegree_X_sub_C α; have hmonic := Polynomial.monic_X_sub_C α
  have hb_deg : b.natDegree = dp - 1 := by
    have h := Polynomial.natDegree_mul hmonic.ne_zero hb_ne; rw [← hb, hpdeg, hdeg_lin] at h; omega
  have ha_deg : a = 0 ∨ a.natDegree ≤ dp - 2 := by
    by_cases ha00 : a0 = 0
    · exact Or.inl (by simp [a, ha00])
    · right; have hd1 : (Polynomial.derivative p).natDegree ≤ dp - 1 := hpdeg ▸ Polynomial.natDegree_derivative_le p
      have h := Polynomial.natDegree_mul hmonic.ne_zero ha00
      rw [← ha0, hdeg_lin] at h; simpa [a] using (by omega : a0.natDegree ≤ dp - 2)
  have ha_z : ∀ k, dp - 1 ≤ k → a.coeff k = 0 := fun _ hk =>
    ha_deg.elim (fun h0 => by simp [h0]) fun _ => Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hb_z : ∀ k, dp ≤ k → b.coeff k = 0 := fun _ _ => Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  let v : Fin ((dp - 1) + dp) → L := fun j => if j.val < dp - 1 then a.coeff j.val else b.coeff (j.val - (dp - 1))
  have hv_ne : v ≠ 0 := fun hv0 => by
    have h0 := congrFun hv0 ⟨(dp - 1) + (dp - 1), by omega⟩
    simp only [v, show ¬ ((dp - 1) + (dp - 1) < dp - 1) by omega, ↓reduceIte,
      Nat.add_sub_cancel_left, Pi.zero_apply] at h0
    rw [← hb_deg] at h0; exact Polynomial.leadingCoeff_ne_zero.mpr hb_ne h0
  have hmul : sylvesterMat p (Polynomial.derivative p) dp (dp - 1) *ᵥ v = 0 := by
    ext r0; have h := sylvesterMat_mulVec_coeff p (Polynomial.derivative p) a b dp (dp - 1) ha_z hb_z r0
    have hz : a * p + b * Polynomial.derivative p = 0 := by
      have : a * ((Polynomial.X - Polynomial.C α) * b) + b * ((Polynomial.X - Polynomial.C α) * a0) = 0 := by
        simp [a]; ring
      rwa [← hb, ← ha0] at this
    rwa [hz, Polynomial.coeff_zero] at h
  exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hmul⟩)
/-- Diagonalizability of any matrix `G` over `[IsAlgClosed L]` whose charpoly resultant is nonzero. -/
theorem diag_of_distinct_charpoly_roots {L : Type*} [Field L] [IsAlgClosed L] {m : Nat} (G : Matrix (Fin m) (Fin m) L)
    (hdp : 2 ≤ m) (hdet : (sylvesterMat G.charpoly (Polynomial.derivative G.charpoly) m (m - 1)).det ≠ 0) :
    ∃ (S : Matrix (Fin m) (Fin m) L) (μ : Fin m → L), IsUnit S ∧ S * Matrix.diagonal μ = G * S := by
  classical
  have hp0 := G.charpoly_monic.ne_zero
  have hpdeg : G.charpoly.natDegree = m := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hnd := nodup_roots_of_det_sylvesterMat_ne_zero hp0 hpdeg hdp hdet
  have hcard : G.charpoly.roots.card = m := by rw [← (IsAlgClosed.splits G.charpoly).natDegree_eq_card_roots, hpdeg]
  have hfin : G.charpoly.roots.toFinset.card = m := by rw [Multiset.toFinset_card_of_nodup hnd, hcard]
  let e : Fin m ≃ G.charpoly.roots.toFinset := (G.charpoly.roots.toFinset.equivFin.trans (finCongr hfin)).symm
  let μ : Fin m → L := fun i => (e i).1
  have hμ_eig : ∀ i : Fin m, Module.End.HasEigenvalue (Matrix.toLin' G) (μ i) := fun i => by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
    exact (Polynomial.mem_roots hp0).mp (Multiset.mem_toFinset.mp (e i).2)
  choose v hv using fun i => Module.End.HasEigenvalue.exists_hasEigenvector (hμ_eig i)
  have hLI := Module.End.eigenvectors_linearIndependent' (Matrix.toLin' G) μ
    (fun _ _ h => e.injective (Subtype.ext h)) v hv
  let S : Matrix (Fin m) (Fin m) L := fun r c => v c r
  have hS_det : S.det ≠ 0 := fun hd => by
    obtain ⟨x, hx_ne, hx0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    have hsum : ∑ c : Fin m, x c • v c = 0 := by
      ext r; simpa [S, Matrix.mulVec, dotProduct, mul_comm] using congrFun hx0 r
    exact hx_ne (funext fun i =>
      linearIndependent_iff'.mp hLI Finset.univ x (by simpa using hsum) i (Finset.mem_univ i))
  refine ⟨S, μ, (Matrix.isUnit_iff_isUnit_det S).mpr (IsUnit.mk0 _ hS_det), ?_⟩
  ext r c; rw [Matrix.mul_diagonal, Matrix.mul_apply]
  simpa [S, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, mul_comm] using (congrFun (hv c).apply_eq_smul r).symm
/-- Reindexed Kronecker product `A ⊗ₖ B` on `Fin (m * m)` via `finProdFinEquiv`. -/
def kronProd {K : Type*} [Mul K] {m : Nat} (A B : Matrix (Fin m) (Fin m) K) :
    Matrix (Fin (m * m)) (Fin (m * m)) K := Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.kronecker A B)
/-- Determinant formula `(kronProd A B).det = A.det ^ m * B.det ^ m`. -/
theorem det_kronProd {K : Type*} [CommRing K] {m : Nat} (A B : Matrix (Fin m) (Fin m) K) :
    (kronProd A B).det = A.det ^ m * B.det ^ m := by simp [kronProd, Matrix.det_kronecker, Fintype.card_fin]
/-- Mode-map composition law `mapModes A₁ A₂ A₃ (mapModes B₁ B₂ B₃ T) = mapModes (A₁ * B₁) (A₂ * B₂) (A₃ * B₃) T`. -/
theorem mapModes_mapModes {K : Type*} [CommRing K] {a b c a' b' c' a'' b'' c'' : Nat}
    (A₁ : Matrix (Fin a'') (Fin a') K) (A₂ : Matrix (Fin b'') (Fin b') K) (A₃ : Matrix (Fin c'') (Fin c') K)
    (B₁ : Matrix (Fin a') (Fin a) K) (B₂ : Matrix (Fin b') (Fin b) K) (B₃ : Matrix (Fin c') (Fin c) K)
    (T : Tensor3 K a b c) : mapModes A₁ A₂ A₃ (mapModes B₁ B₂ B₃ T) = mapModes (A₁ * B₁) (A₂ * B₂) (A₃ * B₃) T := by
  ext x y z; simp only [mapModes, Matrix.mul_apply]
  let fA₁ : Fin a'' → Fin a' → K := fun i j => A₁ i j; let fA₂ : Fin b'' → Fin b' → K := fun i j => A₂ i j
  let fA₃ : Fin c'' → Fin c' → K := fun i j => A₃ i j; let fB₁ : Fin a' → Fin a → K := fun i j => B₁ i j
  let fB₂ : Fin b' → Fin b → K := fun i j => B₂ i j; let fB₃ : Fin c' → Fin c → K := fun i j => B₃ i j
  let g : (Fin a' × Fin b' × Fin c') → (Fin a × Fin b × Fin c) → K := fun p q =>
    fA₁ x p.1 * fA₂ y p.2.1 * fA₃ z p.2.2 * (fB₁ p.1 q.1 * fB₂ p.2.1 q.2.1 * fB₃ p.2.2 q.2.2 * T q.1 q.2.1 q.2.2)
  have hL : (∑ i : Fin a', ∑ j : Fin b', ∑ k : Fin c', fA₁ x i * fA₂ y j * fA₃ z k *
        ∑ i₁ : Fin a, ∑ j₁ : Fin b, ∑ k₁ : Fin c, fB₁ i i₁ * fB₂ j j₁ * fB₃ k k₁ * T i₁ j₁ k₁) =
      ∑ p : Fin a' × Fin b' × Fin c', ∑ q : Fin a × Fin b × Fin c, g p q := by
    simp only [Fintype.sum_prod_type, g]; refine Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_; rw [Finset.mul_sum]
  have hR : (∑ i₁ : Fin a, ∑ j₁ : Fin b, ∑ k₁ : Fin c,
        (∑ i, fA₁ x i * fB₁ i i₁) * (∑ j, fA₂ y j * fB₂ j j₁) * (∑ k, fA₃ z k * fB₃ k k₁) * T i₁ j₁ k₁) =
      ∑ q : Fin a × Fin b × Fin c, ∑ p : Fin a' × Fin b' × Fin c', g p q := by
    simp only [Fintype.sum_prod_type, g]; refine Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    simp only [mul_assoc]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  change (∑ i, ∑ j, ∑ k, fA₁ x i * fA₂ y j * fA₃ z k * ∑ i₁, ∑ j₁, ∑ k₁,
      fB₁ i i₁ * fB₂ j j₁ * fB₃ k k₁ * T i₁ j₁ k₁) =
    ∑ i₁, ∑ j₁, ∑ k₁, (∑ i, fA₁ x i * fB₁ i i₁) * (∑ j, fA₂ y j * fB₂ j j₁) * (∑ k, fA₃ z k * fB₃ k k₁) * T i₁ j₁ k₁
  rw [hL, hR, Finset.sum_comm]
/-- `swapModes23` commutes with mode maps via swapping modes `2` and `3`. -/
theorem swapModes23_mapModes {K : Type*} [CommRing K] {a b c a' b' c' : Nat}
    (B₁ : Matrix (Fin a') (Fin a) K) (B₂ : Matrix (Fin b') (Fin b) K) (B₃ : Matrix (Fin c') (Fin c) K)
    (T : Tensor3 K a b c) : swapModes23 (mapModes B₁ B₂ B₃ T) = mapModes B₁ B₃ B₂ (swapModes23 T) := by
  ext x z y; simp only [swapModes23, mapModes]; refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
/-- Gauge stabilizer of `rotMatMulTensor`: `((P⁻¹)ᵀ ⊗ Q, (Q⁻¹)ᵀ ⊗ R, (R⁻¹)ᵀ ⊗ P)` preserves `M_m`. -/
theorem rotMatMulTensor_mapModes_kronProd {L : Type*} [Field L] {m : Nat}
    {P Q R : Matrix (Fin m) (Fin m) L} (hP : IsUnit P) (hQ : IsUnit Q) (hR : IsUnit R) :
    mapModes (kronProd (P⁻¹)ᵀ Q) (kronProd (Q⁻¹)ᵀ R) (kronProd (R⁻¹)ᵀ P) (rotMatMulTensor L m) =
    rotMatMulTensor L m := by
  have hPP := Matrix.mul_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det _).mp hP)
  have hQQ := Matrix.mul_nonsing_inv Q ((Matrix.isUnit_iff_isUnit_det _).mp hQ)
  have hRR := Matrix.mul_nonsing_inv R ((Matrix.isUnit_iff_isUnit_det _).mp hR)
  ext a b c; rw [mapModes_rotMatMulTensor_eq_sum, rotMatMulTensor_apply]
  rcases ha : finProdFinEquiv.symm a with ⟨a₁, a₂⟩; rcases hb : finProdFinEquiv.symm b with ⟨b₁, b₂⟩
  rcases hc : finProdFinEquiv.symm c with ⟨c₁, c₂⟩
  simp only [kronProd, Matrix.reindex_apply, Matrix.submatrix_apply, ha, hb, hc, Equiv.symm_apply_apply,
    Fintype.sum_prod_type]
  let fP : Fin m → Fin m → L := fun i j => P i j; let fPi : Fin m → Fin m → L := fun i j => P⁻¹ i j
  let fQ : Fin m → Fin m → L := fun i j => Q i j; let fQi : Fin m → Fin m → L := fun i j => Q⁻¹ i j
  let fR : Fin m → Fin m → L := fun i j => R i j; let fRi : Fin m → Fin m → L := fun i j => R⁻¹ i j
  have hsum : (∑ i : Fin m, ∑ j : Fin m, ∑ l : Fin m,
        (fPi i a₁ * fQ a₂ j) * (fQi j b₁ * fR b₂ l) * (fRi l c₁ * fP c₂ i)) =
      (∑ i : Fin m, fP c₂ i * fPi i a₁) * (∑ j : Fin m, fQ a₂ j * fQi j b₁) * (∑ l : Fin m, fR b₂ l * fRi l c₁) := by
    trans ∑ i : Fin m, (fP c₂ i * fPi i a₁) * (∑ j : Fin m, (fQ a₂ j * fQi j b₁) * ∑ l : Fin m, (fR b₂ l * fRi l c₁))
    · refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    · rw [← Finset.sum_mul, ← Finset.sum_mul, ← mul_assoc]
  change (∑ i, ∑ j, ∑ l, (fPi i a₁ * fQ a₂ j) * (fQi j b₁ * fR b₂ l) * (fRi l c₁ * fP c₂ i)) = _
  rw [hsum]; change (∑ i, P c₂ i * P⁻¹ i a₁) * (∑ j, Q a₂ j * Q⁻¹ j b₁) * (∑ l, R b₂ l * R⁻¹ l c₁) = _
  rw [← Matrix.mul_apply (M := P) (N := P⁻¹), ← Matrix.mul_apply (M := Q) (N := Q⁻¹),
    ← Matrix.mul_apply (M := R) (N := R⁻¹), hPP, hQQ, hRR]
  simp only [Matrix.one_apply]
  by_cases h1 : a₁ = c₂ <;> by_cases h2 : a₂ = b₁ <;> by_cases h3 : b₂ = c₁ <;> simp [h1, h2, h3, Ne.symm]
private def matWithRow0 {K : Type*} [CommRing K] {n : Nat} [NeZero n] (r : Fin n → K) (c₀ : Fin n) :
    Matrix (Fin n) (Fin n) K :=
  (Matrix.of fun i j => if i = 0 then r (Equiv.swap 0 c₀ j) else if i = j then 1 else 0).submatrix id
    (Equiv.swap 0 c₀)
private lemma matWithRow0_row_zero {K : Type*} [CommRing K] {n : Nat} [NeZero n] (r : Fin n → K) (c₀ j : Fin n) :
    matWithRow0 r c₀ 0 j = r j := by simp [matWithRow0]
private lemma det_matWithRow0 {K : Type*} [CommRing K] {n : Nat} [NeZero n] (r : Fin n → K) (c₀ : Fin n) :
    (matWithRow0 r c₀).det = ((Equiv.Perm.sign (Equiv.swap (0 : Fin n) c₀) : ℤˣ) : K) * r c₀ := by
  let T₀ : Matrix (Fin n) (Fin n) K :=
    Matrix.of fun i j => if i = 0 then r (Equiv.swap 0 c₀ j) else if i = j then 1 else 0
  have hTri : T₀.IsUpperTriangular := fun i j hij => by
    have hi0 : i ≠ 0 := fun h => by rw [h] at hij; exact Fin.not_lt_zero j hij
    have hne : i ≠ j := Fin.ne_of_gt hij; simp [T₀, hi0, hne]
  have hdetT : T₀.det = r c₀ := by
    rw [Matrix.det_of_isUpperTriangular hTri, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ 0)]; simp [T₀]
  change (T₀.submatrix id (Equiv.swap 0 c₀)).det = _; rw [Matrix.det_permute', hdetT]
/-- Row-0 reduced polynomial factor `hookRow0Poly K κ r₁ r₂ r₃ T`. -/
noncomputable def hookRow0Poly (K : Type*) [CommRing K] (κ : Nat) (r₁ r₂ r₃ : Fin (2 * κ + 1) → K)
    (T : Tensor3 K (2 * κ + 1) (2 * κ + 1) (2 * κ + 1)) : K :=
  let H := hookDesign κ; let hS := hookDesign_sliceCardLe κ
  ∑ φ : H → Fin (2 * κ + 1) × Fin (2 * κ + 1) × Fin (2 * κ + 1), (∏ v : H, T (φ v).1 (φ v).2.1 (φ v).2.2) *
    (∏ i : Fin κ, r₁ (φ ⟨(i.succ, 0, 0), (mem_hookDesign_iff _).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩).1) *
    (∏ j : Fin κ, r₂ (φ ⟨(0, j.succ, 0), (mem_hookDesign_iff _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩).2.1) *
    (∏ l : Fin κ, r₃ (φ ⟨(0, 0, l.succ), (mem_hookDesign_iff _).mpr (Or.inl ⟨rfl, rfl⟩)⟩).2.2) *
    sliceDet (slice1 H 0) (hS.1 0) (extendZero H fun v => stdBasisVec (φ v).1) *
    sliceDet (slice2 H 0) (hS.2.1 0) (extendZero H fun v => stdBasisVec (φ v).2.1) *
    sliceDet (slice3 H 0) (hS.2.2 0) (extendZero H fun v => stdBasisVec (φ v).2.2)
/-- Exact determinant factorization of `f_{H_κ}((B₁ ⊗ B₂ ⊗ B₃) · T)`. -/
theorem eval_obstructionPoly_hookDesign_mapModes (K : Type*) [CommRing K] (κ : Nat)
    (B₁ B₂ B₃ : Matrix (Fin (2 * κ + 1)) (Fin (2 * κ + 1)) K) (T : Tensor3 K (2 * κ + 1) (2 * κ + 1) (2 * κ + 1)) :
    MvPolynomial.eval (tensorToPoint (mapModes B₁ B₂ B₃ T))
    (obstructionPoly K (hookDesign κ) (hookDesign_sliceCardLe κ)) =
    B₁.det * B₂.det * B₃.det * hookRow0Poly K κ (B₁ 0) (B₂ 0) (B₃ 0) T := by
  let H := hookDesign κ; let hS := hookDesign_sliceCardLe κ
  rw [eval_obstructionPoly_mapModes H hS B₁ B₂ B₃ T]; simp only [hookRow0Poly, Finset.mul_sum]
  have hslice_mul : ∀ (e : Finset (Fin (κ + 1) × Fin (κ + 1) × Fin (κ + 1))) (heH : ∀ x ∈ e, x ∈ H)
      (hc : e.card ≤ 2 * κ + 1) (hcard : e.card = 2 * κ + 1) (B : Matrix (Fin (2 * κ + 1)) (Fin (2 * κ + 1)) K)
      (g : H → Fin (2 * κ + 1)), sliceDet e hc (extendZero H fun v => B.mulVec (stdBasisVec (g v))) =
        B.det * sliceDet e hc (extendZero H fun v => stdBasisVec (g v)) := fun e heH hc hcard B g => by
    let ec := finCongr hcard
    have hmat : (sliceMatrix e hc (extendZero H fun v => B.mulVec (stdBasisVec (g v)))).reindex ec ec =
        B * (sliceMatrix e hc (extendZero H fun v => stdBasisVec (g v))).reindex ec ec := by
      ext r c; have hm := heH _ (sliceElem_mem e (ec.symm c))
      have hr : (⟨(ec.symm r).val, lt_of_lt_of_le (ec.symm r).isLt hc⟩ : Fin (2 * κ + 1)) = r := Fin.ext (by simp [ec])
      rw [Matrix.mul_apply]; dsimp only [Matrix.reindex_apply, Matrix.submatrix_apply, sliceMatrix, extendZero]
      simp only [hm, ↓reduceDIte, hr, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun k _ => by
        rw [show (⟨(ec.symm k).val, lt_of_lt_of_le (ec.symm k).isLt hc⟩ : Fin (2 * κ + 1)) = k from
          Fin.ext (by simp [ec])]
    rw [sliceDet, ← Matrix.det_reindex_self ec, hmat, Matrix.det_mul, Matrix.det_reindex_self]; rfl
  refine Finset.sum_congr rfl fun φ _ => ?_
  have hsing : ∀ (e : Finset (Fin (κ + 1) × Fin (κ + 1) × Fin (κ + 1))) (p : Fin (κ + 1) × Fin (κ + 1) × Fin (κ + 1))
      (he : e = {p}) (hc : e.card ≤ 2 * κ + 1) (hp : p ∈ H) (B : Matrix (Fin (2 * κ + 1)) (Fin (2 * κ + 1)) K)
      (g : H → Fin (2 * κ + 1)), sliceDet e hc (extendZero H fun v => B.mulVec (stdBasisVec (g v))) = B 0 (g ⟨p, hp⟩) :=
    fun e p he hc hp B g => by
      rw [sliceDet_singleton hc (Nat.succ_pos _) p he]; simp [extendZero, hp, Matrix.mulVec, dotProduct, stdBasisVec]
  dsimp only [evalDesign]; rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ]
  rw [hslice_mul (slice1 H 0) (fun _ h => (Finset.mem_filter.mp h).1) (hS.1 0) (slice1_hookDesign_zero_card κ) B₁ _,
    hslice_mul (slice2 H 0) (fun _ h => (Finset.mem_filter.mp h).1) (hS.2.1 0) (slice2_hookDesign_zero_card κ) B₂ _,
    hslice_mul (slice3 H 0) (fun _ h => (Finset.mem_filter.mp h).1) (hS.2.2 0) (slice3_hookDesign_zero_card κ) B₃ _,
    Finset.prod_congr rfl (fun i _ => hsing (slice1 H i.succ) (i.succ, 0, 0)
      (slice1_hookDesign_ne_zero (Fin.succ_ne_zero i)) (hS.1 i.succ)
      ((mem_hookDesign_iff (i.succ, 0, 0)).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))) B₁ (fun v => (φ v).1)),
    Finset.prod_congr rfl (fun j _ => hsing (slice2 H j.succ) (0, j.succ, 0)
      (slice2_hookDesign_ne_zero (Fin.succ_ne_zero j)) (hS.2.1 j.succ)
      ((mem_hookDesign_iff (0, j.succ, 0)).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))) B₂ (fun v => (φ v).2.1)),
    Finset.prod_congr rfl (fun l _ => hsing (slice3 H l.succ) (0, 0, l.succ)
      (slice3_hookDesign_ne_zero (Fin.succ_ne_zero l)) (hS.2.2 l.succ)
      ((mem_hookDesign_iff (0, 0, l.succ)).mpr (Or.inl ⟨rfl, rfl⟩)) B₃ (fun v => (φ v).2.2))]; ring
private def hookEquiv {m : Nat} (hm : Odd m) : Fin (2 * hookKappa m + 1) ≃ Fin (m * m) :=
  finCongr (two_mul_hookKappa_add_one hm)
private def hookTensor3 {K : Type*} {m : Nat} (hm : Odd m) (T : Tensor3 K (m * m) (m * m) (m * m)) :
    Tensor3 K (2 * hookKappa m + 1) (2 * hookKappa m + 1) (2 * hookKappa m + 1) :=
  fun i j k => T (hookEquiv hm i) (hookEquiv hm j) (hookEquiv hm k)
private def row0Vec {K : Type*} {m : Nat} (hm : Odd m) (U : Matrix (Fin m) (Fin m) K) :
    Fin (2 * hookKappa m + 1) → K :=
  fun x => U (finProdFinEquiv.symm (hookEquiv hm x)).1 (finProdFinEquiv.symm (hookEquiv hm x)).2
private def unrow0Vec {K : Type*} {m : Nat} (hm : Odd m) (r : Fin (2 * hookKappa m + 1) → K) :
    Matrix (Fin m) (Fin m) K := Matrix.of fun i j => r ((hookEquiv hm).symm (finProdFinEquiv (i, j)))
private lemma row0Vec_unrow0Vec {K : Type*} {m : Nat} (hm : Odd m) (r : Fin (2 * hookKappa m + 1) → K) :
    row0Vec hm (unrow0Vec hm r) = r := by
  funext x; rw [row0Vec, unrow0Vec]
  simp only [Matrix.of_apply, Prod.mk.eta, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
private lemma eval_obstructionPoly_finCongr {K : Type*} [CommRing K] {ℓ₁ ℓ₂ ℓ₃ n n' : Nat} (heq : n = n')
    (H : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)) (hS : SliceCardLe H n) (hS' : SliceCardLe H n') (T : Tensor3 K n' n' n') :
    MvPolynomial.eval (tensorToPoint (fun i j k => T (finCongr heq i) (finCongr heq j) (finCongr heq k)))
    (obstructionPoly K H hS) = MvPolynomial.eval (tensorToPoint T) (obstructionPoly K H hS') := by subst heq; rfl
private lemma tensor3_finCongr_mapModes {K : Type*} [CommRing K] {n n' : Nat} (heq : n = n')
    (B₁ B₂ B₃ : Matrix (Fin n') (Fin n') K) (T : Tensor3 K n' n' n') :
    (fun i j k => mapModes B₁ B₂ B₃ T (finCongr heq i) (finCongr heq j) (finCongr heq k)) =
    mapModes (B₁.submatrix (finCongr heq) (finCongr heq)) (B₂.submatrix (finCongr heq) (finCongr heq))
    (B₃.submatrix (finCongr heq) (finCongr heq))
    (fun i j k => T (finCongr heq i) (finCongr heq j) (finCongr heq k)) := by
  subst heq; rfl
private lemma sliceDet_ringHom_basis {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂] (f : R₁ →+* R₂)
    {ℓ₁ ℓ₂ ℓ₃ n : Nat} {H : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)} (e : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃))
    (hc : e.card ≤ n) (g : H → Fin n) : f (sliceDet e hc (extendZero H fun v => stdBasisVec (g v))) =
    sliceDet e hc (extendZero H fun v => stdBasisVec (g v)) := by
  simp only [sliceDet, RingHom.map_det]; congr 1; ext r c
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, sliceMatrix, extendZero]; split_ifs <;> simp [stdBasisVec]
private lemma hookRow0Poly_ringHom {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂] (f : R₁ →+* R₂)
    (κ : Nat) (r₁ r₂ r₃ : Fin (2 * κ + 1) → R₁) (T : Tensor3 R₁ (2 * κ + 1) (2 * κ + 1) (2 * κ + 1)) :
    f (hookRow0Poly R₁ κ r₁ r₂ r₃ T) = hookRow0Poly R₂ κ (f ∘ r₁) (f ∘ r₂) (f ∘ r₃) (fun i j k => f (T i j k)) := by
  simp only [hookRow0Poly, map_sum, map_mul, map_prod, Function.comp_apply]
  exact Finset.sum_congr rfl fun _ _ => by rw [sliceDet_ringHom_basis, sliceDet_ringHom_basis, sliceDet_ringHom_basis]
private lemma row0Vec_mul_kronProd {K : Type*} [CommRing K] {m : Nat} (hm : Odd m)
    (B : Matrix (Fin (2 * hookKappa m + 1)) (Fin (2 * hookKappa m + 1)) K) (A C U : Matrix (Fin m) (Fin m) K)
    (hB : B 0 = row0Vec hm U) :
    (B * (kronProd A C).submatrix (hookEquiv hm) (hookEquiv hm)) 0 = row0Vec hm (Aᵀ * U * C) := by
  ext x; rcases hx : finProdFinEquiv.symm (hookEquiv hm x) with ⟨c₁, c₂⟩
  simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  rw [← Equiv.sum_comp (hookEquiv hm).symm, ← Equiv.sum_comp finProdFinEquiv]
  simp only [hB, row0Vec, Equiv.apply_symm_apply, Equiv.symm_apply_apply, kronProd,
    Matrix.reindex_apply, Matrix.submatrix_apply, hx]
  dsimp only [Matrix.kronecker, Matrix.kroneckerMap, Matrix.of_apply]
  calc ∑ y : Fin m × Fin m, U y.1 y.2 * (A y.1 c₁ * C y.2 c₂)
      = ∑ y₁ : Fin m, ∑ y₂ : Fin m, A y₁ c₁ * U y₁ y₂ * C y₂ c₂ := by
          rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ y₂ : Fin m, (∑ y₁ : Fin m, A y₁ c₁ * U y₁ y₂) * C y₂ c₂ := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_mul]
    _ = _ := by simp [Matrix.mul_apply]
private lemma row0Vec_mul_matTransposeMat {K : Type*} [CommRing K] {m : Nat} (hm : Odd m)
    (B : Matrix (Fin (2 * hookKappa m + 1)) (Fin (2 * hookKappa m + 1)) K) (U : Matrix (Fin m) (Fin m) K)
    (hB : B 0 = row0Vec hm U) :
    (B * (matTransposeMat K m).submatrix (hookEquiv hm) (hookEquiv hm)) 0 = row0Vec hm Uᵀ := by
  ext x; rcases hx : finProdFinEquiv.symm (hookEquiv hm x) with ⟨c₁, c₂⟩
  simp only [Matrix.mul_apply, Matrix.submatrix_apply]; rw [← Equiv.sum_comp (hookEquiv hm).symm]
  rw [Finset.sum_eq_single (matTransposePerm m (hookEquiv hm x))]
  · have hm' : finProdFinEquiv.symm (matTransposePerm m (hookEquiv hm x)) = (c₂, c₁) := by simp [matTransposePerm, hx]
    simp only [matTransposeMat, ↓reduceIte, mul_one, hB, row0Vec, Equiv.apply_symm_apply, hm', hx]; rfl
  · intro y _ hy; simp [matTransposeMat, hy.symm]
  · intro h; exact absurd (Finset.mem_univ _) h
private lemma matWithRow0_hook_det_ne_zero {L : Type*} [Field L] {m : Nat} (hm : Odd m) {U : Matrix (Fin m) (Fin m) L}
    (hU : U.det ≠ 0) : ∃ c₀ : Fin (2 * hookKappa m + 1), (matWithRow0 (row0Vec hm U) c₀).det ≠ 0 := by
  have : NeZero m := ⟨by rcases hm with ⟨k, rfl⟩; omega⟩; have : Nonempty (Fin m) := ⟨⟨0, NeZero.pos m⟩⟩
  have hne : ∃ c₀, row0Vec hm U c₀ ≠ 0 := by
    by_contra h0; push Not at h0
    have hz : U = 0 := by ext i j; simpa [row0Vec] using h0 ((hookEquiv hm).symm (finProdFinEquiv (i, j)))
    rw [hz, Matrix.det_zero] at hU; exact hU rfl
  obtain ⟨c₀, hc₀⟩ := hne; refine ⟨c₀, ?_⟩; rw [det_matWithRow0]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap (0 : Fin (2 * hookKappa m + 1)) c₀)) with hs | hs <;>
    simp [hs, hc₀]
private lemma hookRow0Poly_rotMatMul_gauge {L : Type*} [Field L] {m : Nat} (hm : Odd m)
    {P Q R U₁ U₂ U₃ : Matrix (Fin m) (Fin m) L} (hP : IsUnit P) (hQ : IsUnit Q) (hR : IsUnit R)
    (hU₁ : U₁.det ≠ 0) (hU₂ : U₂.det ≠ 0) (hU₃ : U₃.det ≠ 0) :
    hookRow0Poly L (hookKappa m) (row0Vec hm (P⁻¹ * U₁ * Q)) (row0Vec hm (Q⁻¹ * U₂ * R))
    (row0Vec hm (R⁻¹ * U₃ * P)) (hookTensor3 hm (rotMatMulTensor L m)) =
    hookRow0Poly L (hookKappa m) (row0Vec hm U₁) (row0Vec hm U₂) (row0Vec hm U₃)
    (hookTensor3 hm (rotMatMulTensor L m)) := by
  obtain ⟨c₁, hc₁⟩ := matWithRow0_hook_det_ne_zero hm hU₁; obtain ⟨c₂, hc₂⟩ := matWithRow0_hook_det_ne_zero hm hU₂
  obtain ⟨c₃, hc₃⟩ := matWithRow0_hook_det_ne_zero hm hU₃
  let B₁ := matWithRow0 (row0Vec hm U₁) c₁; let B₂ := matWithRow0 (row0Vec hm U₂) c₂
  let B₃ := matWithRow0 (row0Vec hm U₃) c₃; let e := hookEquiv hm; let M₁ := (kronProd (P⁻¹)ᵀ Q).submatrix e e
  let M₂ := (kronProd (Q⁻¹)ᵀ R).submatrix e e; let M₃ := (kronProd (R⁻¹)ᵀ P).submatrix e e
  have hm123 : M₁.det * M₂.det * M₃.det = 1 := by
    have hp := ((Matrix.isUnit_iff_isUnit_det _).mp hP).ne_zero
    have hq := ((Matrix.isUnit_iff_isUnit_det _).mp hQ).ne_zero
    have hr := ((Matrix.isUnit_iff_isUnit_det _).mp hR).ne_zero
    simp only [M₁, M₂, M₃, Matrix.det_submatrix_equiv_self, det_kronProd,
      Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    calc _ = (P.det⁻¹ * Q.det * Q.det⁻¹ * R.det * R.det⁻¹ * P.det) ^ m := by ring
      _ = 1 := by field_simp; exact one_pow m
  have hT_stab : mapModes M₁ M₂ M₃ (hookTensor3 hm (rotMatMulTensor L m)) = hookTensor3 hm (rotMatMulTensor L m) := by
    change mapModes M₁ M₂ M₃ (fun i j k => rotMatMulTensor L m (e i) (e j) (e k)) = _
    dsimp only [M₁, M₂, M₃, e, hookEquiv]; rw [← tensor3_finCongr_mapModes (K := L) (two_mul_hookKappa_add_one hm),
      rotMatMulTensor_mapModes_kronProd hP hQ hR]; rfl
  have hL := congrArg (fun T => MvPolynomial.eval (tensorToPoint T)
      (obstructionPoly L (hookDesign (hookKappa m)) (hookDesign_sliceCardLe (hookKappa m))))
    (by rw [← mapModes_mapModes B₁ B₂ B₃ M₁ M₂ M₃, hT_stab] :
      mapModes (B₁ * M₁) (B₂ * M₂) (B₃ * M₃) (hookTensor3 hm (rotMatMulTensor L m)) =
        mapModes B₁ B₂ B₃ (hookTensor3 hm (rotMatMulTensor L m)))
  have hB1 : B₁ 0 = row0Vec hm U₁ := funext fun _ => matWithRow0_row_zero _ _ _
  have hB2 : B₂ 0 = row0Vec hm U₂ := funext fun _ => matWithRow0_row_zero _ _ _
  have hB3 : B₃ 0 = row0Vec hm U₃ := funext fun _ => matWithRow0_row_zero _ _ _
  rw [eval_obstructionPoly_hookDesign_mapModes, eval_obstructionPoly_hookDesign_mapModes,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_mul,
    row0Vec_mul_kronProd hm B₁ (P⁻¹)ᵀ Q U₁ hB1, row0Vec_mul_kronProd hm B₂ (Q⁻¹)ᵀ R U₂ hB2,
    row0Vec_mul_kronProd hm B₃ (R⁻¹)ᵀ P U₃ hB3] at hL
  simp only [Matrix.transpose_transpose] at hL
  rw [show (B₁.det * M₁.det) * (B₂.det * M₂.det) * (B₃.det * M₃.det) = B₁.det * B₂.det * B₃.det by
    calc _ = B₁.det * B₂.det * B₃.det * (M₁.det * M₂.det * M₃.det) := by ring
      _ = _ := by rw [hm123, mul_one], hB1, hB2, hB3] at hL
  exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hc₁ hc₂) hc₃) hL
/-- For every `m ≡ 3 (mod 4)`, `hookKappa m = (m² - 1)/2` is even (`(-1)^κ = +1`). -/
theorem even_hookKappa_of_mod_four_eq_three {m : Nat} (hm : m % 4 = 3) : Even (hookKappa m) := by
  obtain ⟨q, rfl⟩ : ∃ q, m = 4 * q + 3 := ⟨m / 4, by omega⟩
  have hsub : (4 * q + 3) * (4 * q + 3) - 1 = 2 * (2 * (4 * q ^ 2 + 6 * q + 2)) := by ring_nf; omega
  exact ⟨4 * q ^ 2 + 6 * q + 2, by simp only [hookKappa, hsub, Nat.mul_div_right _ (by decide : 0 < 2)]; omega⟩
private lemma odd_half_mul_pred_of_mod_four_eq_three {m : Nat} (hm : m % 4 = 3) : Odd (m * (m - 1) / 2) := by
  obtain ⟨q, rfl⟩ : ∃ q, m = 4 * q + 3 := ⟨m / 4, by omega⟩
  have h1 : (4 * q + 3) * (4 * q + 3 - 1) = 2 * ((4 * q + 3) * (2 * q + 1)) := by
    rw [show 4 * q + 3 - 1 = 4 * q + 2 by omega]; ring
  rw [h1, Nat.mul_div_right _ (by decide : 0 < 2)]; exact ⟨4 * q ^ 2 + 5 * q + 1, by ring⟩
private lemma hookRow0Poly_rotMatMul_flip {L : Type*} [Field L] {m : Nat} (hmod : m % 4 = 3) (hm : Odd m)
    {U₁ U₂ U₃ : Matrix (Fin m) (Fin m) L} (hU₁ : U₁.det ≠ 0) (hU₂ : U₂.det ≠ 0) (hU₃ : U₃.det ≠ 0) :
    hookRow0Poly L (hookKappa m) (row0Vec hm U₁) (row0Vec hm U₂) (row0Vec hm U₃)
    (hookTensor3 hm (rotMatMulTensor L m)) =
    - hookRow0Poly L (hookKappa m) (row0Vec hm U₁ᵀ) (row0Vec hm U₃ᵀ) (row0Vec hm U₂ᵀ)
    (hookTensor3 hm (rotMatMulTensor L m)) := by
  obtain ⟨c₁, hc₁⟩ := matWithRow0_hook_det_ne_zero hm hU₁; obtain ⟨c₂, hc₂⟩ := matWithRow0_hook_det_ne_zero hm hU₂
  obtain ⟨c₃, hc₃⟩ := matWithRow0_hook_det_ne_zero hm hU₃
  let J₁ := matWithRow0 (row0Vec hm U₁) c₁; let J₂ := matWithRow0 (row0Vec hm U₂) c₂
  let J₃ := matWithRow0 (row0Vec hm U₃) c₃
  let τ := matTransposeMat L m; let τe := τ.submatrix (hookEquiv hm) (hookEquiv hm)
  have hτ_det : τe.det = -1 := by
    simp only [τe, Matrix.det_submatrix_equiv_self, τ, det_matTransposeMat]
    exact (odd_half_mul_pred_of_mod_four_eq_three hmod).neg_one_pow
  have hev := eval_obstructionPoly_swapModes23_hookDesign (K := L) (hookKappa m)
    (mapModes J₁ J₂ J₃ (hookTensor3 hm (rotMatMulTensor L m)))
  rw [(even_hookKappa_of_mod_four_eq_three hmod).neg_one_pow, one_mul, eval_obstructionPoly_hookDesign_mapModes] at hev
  have hswap_t : swapModes23 (mapModes J₁ J₂ J₃ (hookTensor3 hm (rotMatMulTensor L m))) =
      mapModes (J₁ * τe) (J₃ * τe) (J₂ * τe) (hookTensor3 hm (rotMatMulTensor L m)) := by
    have hbase : swapModes23 (hookTensor3 hm (rotMatMulTensor L m)) =
        mapModes τe τe τe (hookTensor3 hm (rotMatMulTensor L m)) := by
      have h1 : swapModes23 (hookTensor3 hm (rotMatMulTensor L m)) =
          hookTensor3 hm (mapModes τ τ τ (rotMatMulTensor L m)) := by
        rw [mapModes_matTranspose_rotMatMulTensor L m]; rfl
      rw [h1]; exact tensor3_finCongr_mapModes (K := L) (two_mul_hookKappa_add_one hm) τ τ τ (rotMatMulTensor L m)
    rw [swapModes23_mapModes, hbase, mapModes_mapModes]
  rw [hswap_t, eval_obstructionPoly_hookDesign_mapModes] at hev
  have hJr1 : J₁ 0 = row0Vec hm U₁ := funext fun _ => matWithRow0_row_zero _ _ _
  have hJr2 : J₂ 0 = row0Vec hm U₂ := funext fun _ => matWithRow0_row_zero _ _ _
  have hJr3 : J₃ 0 = row0Vec hm U₃ := funext fun _ => matWithRow0_row_zero _ _ _
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, hτ_det, show (J₁.det * -1) * (J₃.det * -1) * (J₂.det * -1) =
    -(J₁.det * J₂.det * J₃.det) by ring, row0Vec_mul_matTransposeMat hm J₁ U₁ hJr1,
    row0Vec_mul_matTransposeMat hm J₃ U₃ hJr3, row0Vec_mul_matTransposeMat hm J₂ U₂ hJr2, hJr1, hJr2, hJr3] at hev
  exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hc₁ hc₂) hc₃) (by rw [← hev]; ring)
/-- **Alg-Closed `m ≡ 3 (mod 4)` Vanishing:** `f_{H_κ}((B₁⊗B₂⊗B₃)·M_m^rot) = 0` over `[IsAlgClosed L] [CharZero L]`. -/
theorem eval_obstructionPoly_hookDesign_eq_zero_of_mod_four_eq_three_algClosed
    (L : Type*) [Field L] [IsAlgClosed L] [CharZero L] {m : Nat} (hmod : m % 4 = 3)
    (B₁ B₂ B₃ : Matrix (Fin (m * m)) (Fin (m * m)) L) :
    let H := hookDesign (hookKappa m); let hm : Odd m := ⟨2 * (m / 4) + 1, by omega⟩
    let hS : SliceCardLe H (m * m) := by simpa [two_mul_hookKappa_add_one hm] using hookDesign_sliceCardLe (hookKappa m)
    MvPolynomial.eval (tensorToPoint (mapModes B₁ B₂ B₃ (rotMatMulTensor L m))) (obstructionPoly L H hS) = 0 := by
  intro H hm hS; let e := hookEquiv hm; let PPoly := MvPolynomial (Fin 3 × Fin (2 * hookKappa m + 1)) L
  let r₀ : Fin (2 * hookKappa m + 1) → PPoly := fun i => MvPolynomial.X (0, i)
  let r₁ : Fin (2 * hookKappa m + 1) → PPoly := fun i => MvPolynomial.X (1, i)
  let r₂ : Fin (2 * hookKappa m + 1) → PPoly := fun i => MvPolynomial.X (2, i)
  let M₀p := unrow0Vec hm r₀; let M₁p := unrow0Vec hm r₁; let M₂p := unrow0Vec hm r₂; let Gp := M₀p * M₁p * M₂p
  let D : PPoly :=
    M₀p.det * M₁p.det * M₂p.det * (sylvesterMat Gp.charpoly (Polynomial.derivative Gp.charpoly) m (m - 1)).det
  let Q : PPoly := hookRow0Poly PPoly (hookKappa m) r₀ r₁ r₂ (hookTensor3 hm (rotMatMulTensor PPoly m))
  have heval_Q : ∀ x : Fin 3 × Fin (2 * hookKappa m + 1) → L, MvPolynomial.eval x Q =
      hookRow0Poly L (hookKappa m) (fun i => x (0, i)) (fun i => x (1, i)) (fun i => x (2, i))
        (hookTensor3 hm (rotMatMulTensor L m)) := fun x => by
    rw [hookRow0Poly_ringHom (MvPolynomial.eval x),
      show ⇑(MvPolynomial.eval x) ∘ r₀ = fun i => x (0, i) from funext fun _ => by simp [r₀],
      show ⇑(MvPolynomial.eval x) ∘ r₁ = fun i => x (1, i) from funext fun _ => by simp [r₁],
      show ⇑(MvPolynomial.eval x) ∘ r₂ = fun i => x (2, i) from funext fun _ => by simp [r₂]]
    exact congrArg (hookRow0Poly L _ _ _ _) (funext fun _ => funext fun _ => funext fun _ => by
      simp [hookTensor3, rotMatMulTensor_apply])
  have heval_vanish : ∀ x : Fin 3 × Fin (2 * hookKappa m + 1) → L, MvPolynomial.eval x (D * Q) = 0 := fun x => by
    rw [map_mul]; by_cases hDx : MvPolynomial.eval x D = 0
    · rw [hDx, zero_mul]
    · have hfx := hDx; let A₁ := unrow0Vec hm (fun i => x (0, i))
      let A₂ := unrow0Vec hm (fun i => x (1, i)); let A₃ := unrow0Vec hm (fun i => x (2, i))
      have hMx : ∀ (k : Fin 3) (rk : Fin (2 * hookKappa m + 1) → PPoly), (∀ i, rk i = MvPolynomial.X (k, i)) →
          (MvPolynomial.eval x).mapMatrix (unrow0Vec hm rk) = unrow0Vec hm fun i => x (k, i) := fun k rk hk => by
        ext i j; simp only [RingHom.mapMatrix_apply, Matrix.map_apply, unrow0Vec, Matrix.of_apply, hk,
          MvPolynomial.eval_X]
      have hM0x : (MvPolynomial.eval x).mapMatrix M₀p = A₁ := hMx 0 r₀ (fun _ => rfl)
      have hM1x : (MvPolynomial.eval x).mapMatrix M₁p = A₂ := hMx 1 r₁ (fun _ => rfl)
      have hM2x : (MvPolynomial.eval x).mapMatrix M₂p = A₃ := hMx 2 r₂ (fun _ => rfl)
      have hG_map : Gp.map ⇑(MvPolynomial.eval x) = A₁ * A₂ * A₃ := by
        change (MvPolynomial.eval x).mapMatrix (M₀p * M₁p * M₂p) = _; rw [map_mul, map_mul, hM0x, hM1x, hM2x]
      simp only [D, map_mul, RingHom.map_det, hM0x, hM1x, hM2x, sylvesterMat_map, ← Matrix.charpoly_map,
        ← Polynomial.derivative_map, hG_map] at hfx
      have hA₁ : A₁.det ≠ 0 := fun h => hfx (by simp [h]); have hA₂ : A₂.det ≠ 0 := fun h => hfx (by simp [h])
      have hA₃ : A₃.det ≠ 0 := fun h => hfx (by simp [h])
      obtain ⟨S, μ, hS_u, hS_eq⟩ := diag_of_distinct_charpoly_roots (A₁ * A₂ * A₃) (by omega)
        (fun h => hfx (by simp [h]))
      have hunit_of : ∀ {M : Matrix (Fin m) (Fin m) L}, M.det ≠ 0 → IsUnit M :=
        fun h => (Matrix.isUnit_iff_isUnit_det _).mpr (IsUnit.mk0 _ h)
      have hU₁_u := hunit_of hA₁; have hU₂_u := hunit_of hA₂; have hS_ud := (Matrix.isUnit_iff_isUnit_det _).mp hS_u
      have hU₁_ud := (Matrix.isUnit_iff_isUnit_det _).mp hU₁_u; have hU₂_ud := (Matrix.isUnit_iff_isUnit_det _).mp hU₂_u
      have hDdiag : S⁻¹ * (A₁ * A₂ * A₃) * S = Matrix.diagonal μ := by
        calc _ = S⁻¹ * ((A₁ * A₂ * A₃) * S) := by rw [Matrix.mul_assoc]
          _ = S⁻¹ * (S * Matrix.diagonal μ) := by rw [hS_eq]
          _ = Matrix.diagonal μ := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hS_ud, one_mul]
      have hdiag_det : (Matrix.diagonal μ).det ≠ 0 := by
        rw [← hDdiag, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv,
          Ring.inverse_eq_inv]
        exact mul_ne_zero (mul_ne_zero (inv_ne_zero hS_ud.ne_zero) (mul_ne_zero (mul_ne_zero hA₁ hA₂) hA₃))
          hS_ud.ne_zero
      have hdiag_ud := (Matrix.isUnit_iff_isUnit_det _).mp (hunit_of hdiag_det)
      have hU_inv : ∀ {M : Matrix (Fin m) (Fin m) L}, IsUnit M.det → IsUnit M⁻¹ := fun {M} hd =>
        (Matrix.isUnit_iff_isUnit_det _).mpr (by
          rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]; exact IsUnit.mk0 _ (inv_ne_zero hd.ne_zero))
      let Qm := A₁⁻¹ * S; let Rm := (A₁ * A₂)⁻¹ * S; have hQm_u := (hU_inv hU₁_ud).mul hS_u
      have hRm_u := (hU_inv ((Matrix.isUnit_iff_isUnit_det _).mp (hU₁_u.mul hU₂_u))).mul hS_u
      have hG1 : S⁻¹ * A₁ * Qm = 1 := by
        simp only [Qm]; rw [Matrix.mul_assoc, ← Matrix.mul_assoc A₁ A₁⁻¹, Matrix.mul_nonsing_inv A₁ hU₁_ud, one_mul,
          Matrix.nonsing_inv_mul S hS_ud]
      have hG2 : Qm⁻¹ * A₂ * Rm = 1 := by
        rw [show Qm⁻¹ = S⁻¹ * A₁ by rw [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hU₁_ud]]
        dsimp only [Rm]; rw [Matrix.mul_inv_rev A₁ A₂]
        calc _ = S⁻¹ * (A₁ * (A₂ * A₂⁻¹) * A₁⁻¹) * S := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [Matrix.mul_nonsing_inv _ hU₂_ud, mul_one, Matrix.mul_nonsing_inv _ hU₁_ud, mul_one,
            Matrix.nonsing_inv_mul _ hS_ud]
      have hG3 : Rm⁻¹ * A₃ * S = Matrix.diagonal μ := by
        rw [show Rm⁻¹ = S⁻¹ * (A₁ * A₂) by
          rw [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hU₁_u.mul
            hU₂_u))]]
        simpa only [Matrix.mul_assoc] using hDdiag
      have hgauge1 := hookRow0Poly_rotMatMul_gauge hm hS_u hQm_u hRm_u hA₁ hA₂ hA₃
      rw [hG1, hG2, hG3, row0Vec_unrow0Vec, row0Vec_unrow0Vec, row0Vec_unrow0Vec] at hgauge1
      have h1det : (1 : Matrix (Fin m) (Fin m) L).det ≠ 0 := by simp
      have hflip := hookRow0Poly_rotMatMul_flip hmod hm h1det h1det hdiag_det
      simp only [Matrix.transpose_one, Matrix.diagonal_transpose] at hflip
      have hgauge2 := hookRow0Poly_rotMatMul_gauge hm (isUnit_one (M := Matrix (Fin m) (Fin m) L)) isUnit_one
        (hU_inv hdiag_ud) h1det hdiag_det h1det
      rw [show (1 : Matrix (Fin m) (Fin m) L)⁻¹ * 1 * 1 = 1 by simp,
        show (1 : Matrix (Fin m) (Fin m) L)⁻¹ * Matrix.diagonal μ * (Matrix.diagonal μ)⁻¹ = 1 by
          simp [Matrix.mul_nonsing_inv _ hdiag_ud],
        show ((Matrix.diagonal μ)⁻¹)⁻¹ * 1 * 1 = Matrix.diagonal μ by
          rw [Matrix.nonsing_inv_nonsing_inv _ hdiag_ud, mul_one, mul_one]] at hgauge2
      have hzero : hookRow0Poly L (hookKappa m) (row0Vec hm (1 : Matrix (Fin m) (Fin m) L))
          (row0Vec hm (1 : Matrix (Fin m) (Fin m) L)) (row0Vec hm (Matrix.diagonal μ))
          (hookTensor3 hm (rotMatMulTensor L m)) = 0 :=
        (mul_eq_zero.mp (by linear_combination hflip + hgauge2 : (2 : L) * _ = 0)).resolve_left two_ne_zero
      rw [heval_Q, ← hgauge1, hzero, mul_zero]
  let x₀ : Fin 3 × Fin (2 * hookKappa m + 1) → L := fun (k, idx) =>
    let ij := finProdFinEquiv.symm (e idx)
    match k with
    | 0 => if ij.1 = ij.2 then 1 else 0
    | 1 => if ij.1 = ij.2 then 1 else 0
    | 2 => if ij.1 = ij.2 then ((ij.1.val + 1 : Nat) : L) else 0
  have hDx₀ : MvPolynomial.eval x₀ D ≠ 0 := by
    have hM0 : (MvPolynomial.eval x₀).mapMatrix M₀p = 1 := by
      ext i j; simp only [RingHom.mapMatrix_apply, Matrix.map_apply, M₀p, r₀, unrow0Vec, Matrix.of_apply,
        MvPolynomial.eval_X, x₀, e, Equiv.apply_symm_apply, Equiv.symm_apply_apply, Matrix.one_apply]
    have hM1 : (MvPolynomial.eval x₀).mapMatrix M₁p = 1 := by
      ext i j; simp only [RingHom.mapMatrix_apply, Matrix.map_apply, M₁p, r₁, unrow0Vec, Matrix.of_apply,
        MvPolynomial.eval_X, x₀, e, Equiv.apply_symm_apply, Equiv.symm_apply_apply, Matrix.one_apply]
    have hM2 : (MvPolynomial.eval x₀).mapMatrix M₂p = Matrix.diagonal (fun i : Fin m => ((i.val + 1 : Nat) : L)) := by
      ext i j; simp only [RingHom.mapMatrix_apply, Matrix.map_apply, M₂p, r₂, unrow0Vec, Matrix.of_apply,
        MvPolynomial.eval_X, x₀, e, Equiv.apply_symm_apply, Equiv.symm_apply_apply, Matrix.diagonal_apply]
    have hGm : Gp.map ⇑(MvPolynomial.eval x₀) = Matrix.diagonal (fun i : Fin m => ((i.val + 1 : Nat) : L)) := by
      change (MvPolynomial.eval x₀).mapMatrix (M₀p * M₁p * M₂p) = _; rw [map_mul, map_mul, hM0, hM1, hM2, one_mul,
        one_mul]
    simp only [D, map_mul, RingHom.map_det, hM0, hM1, hM2, Matrix.det_one, one_mul, sylvesterMat_map,
      ← Matrix.charpoly_map, ← Polynomial.derivative_map, hGm]
    exact mul_ne_zero
      (by simp [Matrix.det_diagonal, Finset.prod_ne_zero_iff, Nat.cast_add_one_ne_zero])
      (det_sylvesterMat_ne_zero_of_isCoprime (Matrix.charpoly_monic _).ne_zero
        (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin])
        (le_trans (Polynomial.natDegree_derivative_le _) (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]))
        ((Polynomial.separable_def _).mp (diag_succ_charpoly_separable m)))
  have hQ0 : Q = 0 := (mul_eq_zero.mp (MvPolynomial.funext heval_vanish)).resolve_left fun h0 => hDx₀ (by simp [h0])
  let xB : Fin 3 × Fin (2 * hookKappa m + 1) → L := fun (k, idx) =>
    match k with | 0 => B₁ (e 0) (e idx) | 1 => B₂ (e 0) (e idx) | 2 => B₃ (e 0) (e idx)
  have hgoal := heval_Q xB; rw [hQ0, map_zero] at hgoal
  rw [← eval_obstructionPoly_finCongr (two_mul_hookKappa_add_one hm) H (hookDesign_sliceCardLe (hookKappa m)) hS,
    tensor3_finCongr_mapModes (K := L) (two_mul_hookKappa_add_one hm), eval_obstructionPoly_hookDesign_mapModes]
  change _ * _ * _ * hookRow0Poly L (hookKappa m) (fun i => xB (0, i)) (fun i => xB (1, i)) (fun i => xB (2, i))
    (hookTensor3 hm (rotMatMulTensor L m)) = 0
  rw [← hgoal, mul_zero]
/-- **`m ≡ 3 (mod 4)` Parity Vanishing:** `f_{H_κ}((B₁⊗B₂⊗B₃)·M_m^rot) = 0` over `[Field K] [CharZero K]`. -/
theorem eval_obstructionPoly_hookDesign_eq_zero_of_mod_four_eq_three
    (K : Type*) [Field K] [CharZero K] {m : Nat} (hmod : m % 4 = 3)
    (B₁ B₂ B₃ : Matrix (Fin (m * m)) (Fin (m * m)) K) :
    let H := hookDesign (hookKappa m); let hm : Odd m := ⟨2 * (m / 4) + 1, by omega⟩
    let hS : SliceCardLe H (m * m) := by simpa [two_mul_hookKappa_add_one hm] using hookDesign_sliceCardLe (hookKappa m)
    MvPolynomial.eval (tensorToPoint (mapModes B₁ B₂ B₃ (rotMatMulTensor K m))) (obstructionPoly K H hS) = 0 := by
  intro H hm hS; let L := AlgebraicClosure K
  have : CharZero L := ⟨fun a b h => Nat.cast_injective (R := K) ((algebraMap K L).injective (by simpa using h))⟩
  have halg := eval_obstructionPoly_hookDesign_eq_zero_of_mod_four_eq_three_algClosed L hmod
    ((algebraMap K L).mapMatrix B₁) ((algebraMap K L).mapMatrix B₂) ((algebraMap K L).mapMatrix B₃)
  dsimp only at halg; apply (algebraMap K L).injective; rw [map_zero,
    ← eval_obstructionPoly_finCongr (two_mul_hookKappa_add_one hm) H (hookDesign_sliceCardLe (hookKappa m)) hS]
  rw [← eval_obstructionPoly_finCongr (two_mul_hookKappa_add_one hm) H (hookDesign_sliceCardLe (hookKappa m))] at halg
  have hr : ∀ T : Tensor3 K (2 * hookKappa m + 1) (2 * hookKappa m + 1) (2 * hookKappa m + 1),
      (algebraMap K L) (MvPolynomial.eval (tensorToPoint T)
        (obstructionPoly K H (hookDesign_sliceCardLe (hookKappa m)))) =
        MvPolynomial.eval (tensorToPoint (fun i j k => algebraMap K L (T i j k)))
          (obstructionPoly L H (hookDesign_sliceCardLe (hookKappa m))) := fun T => by
    simp only [obstructionPoly, map_sum, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X, tensorToPoint]
    exact Finset.sum_congr rfl fun _ _ => by
      simp only [evalBasis, evalDesign, map_mul, map_prod, sliceDet_ringHom_basis]
  rw [hr, ← halg]; refine congrArg (fun T => MvPolynomial.eval (tensorToPoint T)
    (obstructionPoly L H (hookDesign_sliceCardLe (hookKappa m)))) ?_
  ext i j k; simp only [mapModes, rotMatMulTensor_apply, map_sum, map_mul, RingHom.mapMatrix_apply, Matrix.map_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
/-- **Standard `matMulTensor` (`m ≡ 3 (mod 4)`):** `f_{H_κ}((B₁ ⊗ B₂ ⊗ B₃) · M_m) = 0` over `[Field K] [CharZero K]`. -/
theorem eval_obstructionPoly_hookDesign_matMul_eq_zero_of_mod_four_eq_three
    (K : Type*) [Field K] [CharZero K] {m : Nat} (hmod : m % 4 = 3)
    (B₁ B₂ B₃ : Matrix (Fin (m * m)) (Fin (m * m)) K) :
    let H := hookDesign (hookKappa m); let hm : Odd m := ⟨2 * (m / 4) + 1, by omega⟩
    let hS : SliceCardLe H (m * m) := by simpa [two_mul_hookKappa_add_one hm] using hookDesign_sliceCardLe (hookKappa m)
    MvPolynomial.eval (tensorToPoint (mapModes B₁ B₂ B₃ (matMulTensor K m m m))) (obstructionPoly K H hS) = 0 := by
  intro H hm hS
  have hinv : matTransposeMat K m * matTransposeMat K m = 1 := by
    ext r c; simp only [Matrix.mul_apply, Matrix.one_apply]; rw [Finset.sum_eq_single (matTransposePerm m c)]
    · by_cases hc : r = c <;> simp [matTransposeMat, matTransposePerm_involutive, hc, Ne.symm]
    · intro x _ hx; simp [matTransposeMat, hx.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [show mapModes B₁ B₂ B₃ (matMulTensor K m m m) =
      mapModes B₁ B₂ (B₃ * matTransposeMat K m) (rotMatMulTensor K m) by
    rw [rotMatMulTensor, mapModes_mapModes, mul_one, mul_one, Matrix.mul_assoc, hinv, mul_one]]
  exact eval_obstructionPoly_hookDesign_eq_zero_of_mod_four_eq_three K hmod B₁ B₂ (B₃ * matTransposeMat K m)
/-- **Smallest Odd Counterexample (`m = 3, κ = 4`):** `f_{H_4}((B₁ ⊗ B₂ ⊗ B₃) · M_3) = 0` over `[CharZero K]`. -/
theorem eval_obstructionPoly_H4_matMul3_eq_zero (K : Type*) [Field K] [CharZero K]
    (B₁ B₂ B₃ : Matrix (Fin 9) (Fin 9) K) :
    let H := hookDesign 4; let hS : SliceCardLe H 9 := by simpa using hookDesign_sliceCardLe 4
    MvPolynomial.eval (tensorToPoint (mapModes B₁ B₂ B₃ (matMulTensor K 3 3 3))) (obstructionPoly K H hS) = 0 :=
  eval_obstructionPoly_hookDesign_matMul_eq_zero_of_mod_four_eq_three K (m := 3) (by decide) B₁ B₂ B₃

/-! ### Subsection 4.4: Unconditional `(3m² - 1)/2 ≤ 2m² - m ≤ R̲(M_m)` Odd-`m` Bridge -/
/-- **Odd-`m` Bridge:** `(3m²-1)/2 = χ'(H_κ) ≤ 2m²-m ≤ R̲(M_m)` via `LandsbergOttavianiMatMulBorderLB` (`m ≥ 3` odd). -/
theorem odd_matmul_border_rank_lb_bridge (K : Type*) [Field K] {m : Nat} (hm : Odd m) (hm3 : 3 ≤ m) :
    let κ := hookKappa m; (3 * m ^ 2 - 1) / 2 = 3 * κ + 1 ∧ 3 * κ + 1 = chromaticIndex (hookDesign κ) ∧
    chromaticIndex (hookDesign κ) ≤ 2 * m ^ 2 - m ∧ 2 * m ^ 2 - m ≤ curveBorderRank (matMulTensor K m m m) ∧
    2 * m ^ 2 - m ≤ zariskiBorderRank (matMulTensor K m m m) ∧
    2 * m ^ 2 - m ≤ bilinearRank (matMulTensor K m m m) := by
  intro κ; have hthree := three_mul_hookKappa_add_one hm; have hchi := hookDesign_chromaticIndex κ
  have hlo := PNP.LandsbergOttavianiMatMulBorderLB.landsberg_ottaviani_matmul_border_rank_lb K (by omega : 1 ≤ m)
  have hdiv : (3 * m ^ 2 - 1) / 2 = 3 * κ + 1 := by rw [← hthree, Nat.mul_div_right _ (by decide : 0 < 2)]
  have hle : chromaticIndex (hookDesign κ) ≤ 2 * m ^ 2 - m := by
    rw [hchi]; have hsq : 9 ≤ m ^ 2 := by nlinarith
    have h2m : 2 * m ≤ m ^ 2 := by nlinarith
    omega
  exact ⟨hdiv, hchi.symm, hle, hlo.1, hlo.2.1, hlo.2.2⟩
end PNP.BurgisserIkenmeyerFundInvCore
