/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FractionalRectangleCoverCore
import PNP.KKNDirectSumAndIntegralityGapCore
import PNP.KKNFormulaSizeDualityAndBounds
import PNP.IPZSparsificationCore
import PNP.Smol93ExactModAndMajDegreeCore
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Depth-3 Formula / Depth-2 One-Sided Correlation Duality & Hard Distributions (`Hir17` §§2–3)

Formalizes Sections 2 and 3 of Shuichi Hirahara, *A Duality Between Depth-Three Formulas and
Approximation by Depth-Two* (`https://arxiv.org/abs/1705.03588`; ECCC `TR17-092`,
`https://eccc.weizmann.ac.il/report/2017/092/`), anchored to
`PNP.FractionalRectangleCoverCore` (`lp_strong_duality`),
`PNP.KKNDirectSumAndIntegralityGapCore` (`lovasz_setCover_integrality_gap`), and
`PNP.KKNFormulaSizeDualityAndBounds`:

1. **Weighted Set-Cover LP Strong Duality & Chvátal–Lovász Gap (`Section 1`):**
   - Proves exact weighted LP strong duality (`weighted_lp_strong_duality`) via Hahn–Banach
     separation on the compact convex achievable-coverage polytope and establishes the Chvátal–Lovász
     harmonic integrality gap (`weighted_lovasz_setCover_integrality_gap`, using
     `H_m ≤ 1 + Real.log m`).
   - Connects directly to unweighted `lp_strong_duality` and `lovasz_setCover_integrality_gap` in
     the unit-cost case (`unitCost_weighted_eq_unweighted`).
2. **Depth-3 Formulas (`L_3`, `L_3^+`) & Duality Theorem (`Def 5`, `Thm 6`, `Section 2`):**
   - Defines `Depth3Formula n` (`OR` of `CNF`s), clause-sum complexity `L3` and monotone `L3Plus`,
     one-sided CNF classes `IsOneSidedCNF`, one-sided correlation per size `corrPerSize` (`0/0 := 0`),
     `maxCorrPerSizeClass` (`D_μ^C(f)`), and `minMaxCorrPerSizeClass` (`D^C(f)`).
   - Proves **`Theorem 6`** (`hir17_theorem_6_duality` and monotone
     `hir17_theorem_6_monotone_duality`): `(D(f))⁻¹ ≤ L_3(f) ≤ (1 + n · ln 2) · (D(f))⁻¹` for every
     non-constant Boolean function (`[Hir17-E5]` guarded).
   - Contrasts `Hir17` with KKN's `2n` non-monotone `KW_f` cover barrier
     (`kkn_nonmonotone_fracCover_le_2n`).
3. **Symmetry Averaging & Hard Distributions (`Lemma 7`, `Cor 8–11`, `Prop 10`, `Section 3`):**
   - Proves group symmetry averaging (**`Lemma 7`**, `hir17_lemma_7_symmetry_averaging`),
     coordinate-symmetric distributions (**`Corollary 8`**), uniform hardness on `Parity_n⁻¹(1)`
     (**`Corollary 9`** via the even-weight XOR group), middle-slice `S^n_{⌈n/2⌉}` hardness for
     monotone `Maj_n` (**`Proposition 10`** via double-counting slice monotonicity), and exact
     hypergraph hitting-set ratio characterization `T(n, ⌈n/2⌉)` (**`Corollary 11`**).
-/

set_option autoImplicit false

namespace PNP.Depth3FormulaDualityCore

open scoped BigOperators
open Classical
open PNP.FractionalRectangleCoverCore
open PNP.KKNDirectSumAndIntegralityGapCore
open PNP.KKNFormulaSizeDualityAndBounds
open PNP.IPZSparsificationCore (Lit Clause CNF clauseHolds cnfHolds)
open PNP.Smol93HilbertDimensionCore (Cube)
open PNP.Smol93ExactModAndMajDegreeCore (hammingWeight majBool parityBool)
open PNP.MonotoneKWAndRazborovBarrier (parityFn)
open PNP.KRWBlockCompositionCore (minDeMorganLeafSize)
open PNP.KRWMonotoneVsNonMonotoneBarrier (IsMonotone)

/-! ## Section 1: Weighted Set-Cover LP Strong Duality & Chvátal–Lovász Integrality Gap -/

section WeightedSetCoverLP

/-- Integer cost-weighted set-cover number: minimum `∑ q ∈ S, cost q` over set covers `S`. -/
noncomputable def weightedCoverNum {U Q : Type*} (mem : U → Q → Prop) (cost : Q → Nat) : Nat :=
  sInf { k : Nat | ∃ S : Finset Q, IsSetCover mem S ∧ ∑ q ∈ S, cost q ≤ k }

/-- Every valid set cover `S` upper-bounds `weightedCoverNum mem cost`. -/
theorem weightedCoverNum_le_sum {U Q : Type*} {mem : U → Q → Prop} {cost : Q → Nat}
    {S : Finset Q} (hS : IsSetCover mem S) :
    weightedCoverNum mem cost ≤ ∑ q ∈ S, cost q :=
  Nat.sInf_le ⟨S, hS, le_rfl⟩

/-- When every element `u : U` is covered, `weightedCoverNum mem cost` is achieved by some cover. -/
theorem weightedCoverNum_achievable {U Q : Type*} [Fintype Q] {mem : U → Q → Prop}
    (cost : Q → Nat) (hcov : ∀ u : U, ∃ q : Q, mem u q) :
    ∃ S : Finset Q, IsSetCover mem S ∧ ∑ q ∈ S, cost q = weightedCoverNum mem cost := by
  have huniv : IsSetCover mem Finset.univ := fun u => by
    obtain ⟨q, hq⟩ := hcov u
    exact ⟨q, Finset.mem_univ q, hq⟩
  have hne : { k : Nat | ∃ S : Finset Q, IsSetCover mem S ∧ ∑ q ∈ S, cost q ≤ k }.Nonempty :=
    ⟨∑ q : Q, cost q, Finset.univ, huniv, le_rfl⟩
  obtain ⟨S, hS, hle⟩ := Nat.sInf_mem hne
  exact ⟨S, hS, Nat.le_antisymm hle (weightedCoverNum_le_sum hS)⟩

/-- Real-valued weighted dual packing: nonnegative `μ : U → ℝ` assigning at most `cost q`
total mass to each set `q`. -/
def IsWeightedFracDual {U Q : Type*} [Fintype U] (mem : U → Q → Prop) (cost : Q → Nat)
    (μ : U → ℝ) : Prop :=
  (∀ u : U, 0 ≤ μ u) ∧ ∀ q : Q, ∑ u ∈ Finset.univ.filter (fun u => mem u q), μ u ≤ (cost q : ℝ)

/-- Weighted fractional set-cover LP value: `inf { ∑ q, cost q * x q | IsFracCover mem x }`. -/
noncomputable def weightedFracCoverLP {U Q : Type*} [Fintype Q] (mem : U → Q → Prop)
    (cost : Q → Nat) : ℝ :=
  sInf { c : ℝ | ∃ w : Q → ℝ, IsFracCover mem w ∧ ∑ q : Q, (cost q : ℝ) * w q = c }

/-- Weighted dual packing LP value: `sup { ∑ u, μ u | IsWeightedFracDual mem cost μ }`. -/
noncomputable def weightedFracDualLP {U Q : Type*} [Fintype U] (mem : U → Q → Prop)
    (cost : Q → Nat) : ℝ :=
  sSup { d : ℝ | ∃ μ : U → ℝ, IsWeightedFracDual mem cost μ ∧ ∑ u : U, μ u = d }

private theorem sum_filter_comm_eq_local {U Q : Type*} [Fintype U] [Fintype Q] {α : Type*}
    [AddCommMonoid α] (mem : U → Q → Prop) (f : U → Q → α) :
    (∑ u : U, ∑ q ∈ Finset.univ.filter (mem u), f u q) =
    (∑ q : Q, ∑ u ∈ Finset.univ.filter (fun u => mem u q), f u q) := by
  calc
    (∑ u : U, ∑ q ∈ Finset.univ.filter (mem u), f u q)
        = ∑ u : U, ∑ q : Q, if mem u q then f u q else 0 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_filter]
    _ = ∑ q : Q, ∑ u : U, if mem u q then f u q else 0 := Finset.sum_comm
    _ = ∑ q : Q, ∑ u ∈ Finset.univ.filter (fun u => mem u q), f u q := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_filter]

/-- **Weighted LP Weak Duality:** every weighted dual packing has mass at most every weighted
fractional cover. -/
theorem weighted_lp_weak_duality {U Q : Type*} [Fintype U] [Fintype Q]
    {mem : U → Q → Prop} {cost : Q → Nat} {w : Q → ℝ} {μ : U → ℝ}
    (hw : IsFracCover mem w) (hμ : IsWeightedFracDual mem cost μ) :
    ∑ u : U, μ u ≤ ∑ q : Q, (cost q : ℝ) * w q := by
  calc
    ∑ u : U, μ u
        = ∑ u : U, μ u * 1 := by simp
    _ ≤ ∑ u : U, μ u * (∑ q ∈ Finset.univ.filter (mem u), w q) := by
          refine Finset.sum_le_sum fun u _ => ?_
          exact mul_le_mul_of_nonneg_left (hw.2 u) (hμ.1 u)
    _ = ∑ u : U, ∑ q ∈ Finset.univ.filter (mem u), μ u * w q := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum]
    _ = ∑ q : Q, ∑ u ∈ Finset.univ.filter (fun u => mem u q), μ u * w q :=
          sum_filter_comm_eq_local mem (fun u q => μ u * w q)
    _ = ∑ q : Q, (∑ u ∈ Finset.univ.filter (fun u => mem u q), μ u) * w q := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_mul]
    _ ≤ ∑ q : Q, (cost q : ℝ) * w q := by
          refine Finset.sum_le_sum fun q _ => ?_
          exact mul_le_mul_of_nonneg_right (hμ.2 q) (hw.1 q)

/-- Every weighted fractional cover has nonnegative objective value. -/
theorem weighted_lp_fracCover_nonneg {U Q : Type*} [Fintype Q]
    (mem : U → Q → Prop) (cost : Q → Nat) :
    0 ≤ weightedFracCoverLP mem cost := by
  apply Real.sInf_nonneg
  rintro c ⟨w, hw, rfl⟩
  exact Finset.sum_nonneg fun q _ => mul_nonneg (Nat.cast_nonneg _) (hw.1 q)

/-- Every feasible fractional cover upper-bounds `weightedFracCoverLP mem cost`. -/
theorem weighted_lp_fracCover_le_sum {U Q : Type*} [Fintype Q]
    {mem : U → Q → Prop} {cost : Q → Nat} {w : Q → ℝ} (hw : IsFracCover mem w) :
    weightedFracCoverLP mem cost ≤ ∑ q : Q, (cost q : ℝ) * w q := by
  refine csInf_le ⟨0, ?_⟩ ⟨w, hw, rfl⟩
  rintro c ⟨w', hw', rfl⟩
  exact Finset.sum_nonneg fun q _ => mul_nonneg (Nat.cast_nonneg _) (hw'.1 q)

/-- Every feasible weighted dual packing lower-bounds `weightedFracDualLP mem cost`. -/
theorem weighted_lp_sum_le_fracDual {U Q : Type*} [Fintype U] [Fintype Q]
    {mem : U → Q → Prop} {cost : Q → Nat} (hcov : ∀ u : U, ∃ q : Q, mem u q)
    {μ : U → ℝ} (hμ : IsWeightedFracDual mem cost μ) :
    ∑ u : U, μ u ≤ weightedFracDualLP mem cost := by
  refine le_csSup ?_ ⟨μ, hμ, rfl⟩
  let maxC : ℝ := ∑ q : Q, (cost q : ℝ)
  refine ⟨(Fintype.card U : ℝ) * maxC, ?_⟩
  rintro d ⟨μ', hμ', rfl⟩
  calc
    ∑ u : U, μ' u ≤ ∑ _u : U, maxC := by
      refine Finset.sum_le_sum fun u _ => ?_
      obtain ⟨q, hq⟩ := hcov u
      have hsingle : μ' u ≤ ∑ u' ∈ Finset.univ.filter (fun u' => mem u' q), μ' u' :=
        Finset.single_le_sum (fun u' _ => hμ'.1 u') (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hq⟩)
      have hqle : (cost q : ℝ) ≤ maxC :=
        Finset.single_le_sum (fun q' _ => Nat.cast_nonneg (cost q')) (Finset.mem_univ q)
      exact (hsingle.trans (hμ'.2 q)).trans hqle
    _ = (Fintype.card U : ℝ) * maxC := by simp

private theorem isClosed_setOf_forall_w {ι α : Type*} [TopologicalSpace α] {P : ι → α → Prop}
    (hP : ∀ i, IsClosed { x : α | P i x }) :
    IsClosed { x : α | ∀ i, P i x } := by
  have heq : { x : α | ∀ i, P i x } = ⋂ i, { x : α | P i x } := by ext x; simp
  rw [heq]
  exact isClosed_iInter hP

/-- Compactness attainment for `weightedFracDualLP mem cost`. -/
theorem weighted_lp_fracDual_attained {U Q : Type*} [Fintype U] [Fintype Q]
    {mem : U → Q → Prop} (cost : Q → Nat) (hcov : ∀ u : U, ∃ q : Q, mem u q) :
    ∃ μ : U → ℝ, IsWeightedFracDual mem cost μ ∧ ∑ u : U, μ u = weightedFracDualLP mem cost := by
  let maxC : ℝ := ∑ q : Q, (cost q : ℝ)
  let D : Set (U → ℝ) := { μ | IsWeightedFracDual mem cost μ }
  have hDne : D.Nonempty := ⟨fun _ => 0, fun _ => le_rfl, fun _ => by simp⟩
  have hDsub : D ⊆ Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) maxC) := by
    intro μ hμ u _
    refine ⟨hμ.1 u, ?_⟩
    obtain ⟨q, hq⟩ := hcov u
    have hsingle : μ u ≤ ∑ u' ∈ Finset.univ.filter (fun u' => mem u' q), μ u' :=
      Finset.single_le_sum (fun u' _ => hμ.1 u') (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hq⟩)
    have hqle : (cost q : ℝ) ≤ maxC :=
      Finset.single_le_sum (fun q' _ => Nat.cast_nonneg (cost q')) (Finset.mem_univ q)
    exact (hsingle.trans (hμ.2 q)).trans hqle
  have hDclosed : IsClosed D := by
    have h1 : IsClosed { μ : U → ℝ | ∀ u : U, 0 ≤ μ u } :=
      isClosed_setOf_forall_w fun u => isClosed_le continuous_const (continuous_apply u)
    have h2 : IsClosed { μ : U → ℝ | ∀ q : Q,
        ∑ u ∈ Finset.univ.filter (fun u => mem u q), μ u ≤ (cost q : ℝ) } :=
      isClosed_setOf_forall_w fun q =>
        isClosed_le (by fun_prop : Continuous fun μ : U → ℝ =>
          ∑ u ∈ Finset.univ.filter (fun u => mem u q), μ u) continuous_const
    exact h1.inter h2
  have hDcomp : IsCompact D :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hDclosed hDsub
  have hobj_cont : Continuous (fun μ : U → ℝ => ∑ u : U, μ u) := by fun_prop
  obtain ⟨μ, hμD, hmax⟩ := hDcomp.exists_isMaxOn hDne hobj_cont.continuousOn
  refine ⟨μ, hμD, le_antisymm (weighted_lp_sum_le_fracDual hcov hμD) ?_⟩
  refine csSup_le ⟨∑ _u : U, (0 : ℝ), fun _ => 0, ⟨fun _ => le_rfl, fun _ => by simp⟩, rfl⟩ ?_
  rintro d ⟨μ', hμ', rfl⟩
  exact hmax hμ'

/-- Compactness attainment for `weightedFracCoverLP mem cost` when `∀ q, 1 ≤ cost q`. -/
theorem weighted_lp_fracCover_attained {U Q : Type*} [Fintype Q]
    {mem : U → Q → Prop} (cost : Q → Nat)
    (hcost : ∀ q : Q, 1 ≤ cost q) (hcov : ∀ u : U, ∃ q : Q, mem u q) :
    ∃ w : Q → ℝ, IsFracCover mem w ∧ ∑ q : Q, (cost q : ℝ) * w q = weightedFracCoverLP mem cost := by
  let B : ℝ := ∑ q : Q, (cost q : ℝ)
  let wOnes : Q → ℝ := fun _ => 1
  have hwOnes : IsFracCover mem wOnes := by
    refine ⟨fun _ => zero_le_one, fun u => ?_⟩
    obtain ⟨q, hq⟩ := hcov u
    have hmem : q ∈ Finset.univ.filter (mem u) := Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩
    simpa [wOnes] using Finset.single_le_sum (fun _ _ => (zero_le_one : (0 : ℝ) ≤ 1)) hmem
  have hsumOnes : ∑ q : Q, (cost q : ℝ) * wOnes q = B := by simp [wOnes, B]
  let P : Set (Q → ℝ) := { w | IsFracCover mem w ∧ ∑ q : Q, (cost q : ℝ) * w q ≤ B }
  have hPne : P.Nonempty := ⟨wOnes, hwOnes, hsumOnes.le⟩
  have hPsub : P ⊆ Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) B) := by
    intro w ⟨hw, hsum⟩ q _
    have hq1 : (1 : ℝ) ≤ (cost q : ℝ) := by exact_mod_cast hcost q
    have hterm : w q ≤ (cost q : ℝ) * w q := le_mul_of_one_le_left (hw.1 q) hq1
    have hsingle : (cost q : ℝ) * w q ≤ ∑ q' : Q, (cost q' : ℝ) * w q' :=
      Finset.single_le_sum (fun q' _ => mul_nonneg (Nat.cast_nonneg _) (hw.1 q')) (Finset.mem_univ q)
    exact ⟨hw.1 q, hterm.trans (hsingle.trans hsum)⟩
  have hPclosed : IsClosed P := by
    have h1 : IsClosed { w : Q → ℝ | ∀ q : Q, 0 ≤ w q } :=
      isClosed_setOf_forall_w fun q => isClosed_le continuous_const (continuous_apply q)
    have h2 : IsClosed { w : Q → ℝ | ∀ u : U, (1 : ℝ) ≤ ∑ q ∈ Finset.univ.filter (mem u), w q } :=
      isClosed_setOf_forall_w fun u =>
        isClosed_le continuous_const (by fun_prop : Continuous fun w : Q → ℝ =>
          ∑ q ∈ Finset.univ.filter (mem u), w q)
    have h3 : IsClosed { w : Q → ℝ | ∑ q : Q, (cost q : ℝ) * w q ≤ B } :=
      isClosed_le (by fun_prop : Continuous fun w : Q → ℝ => ∑ q : Q, (cost q : ℝ) * w q) continuous_const
    exact (h1.inter h2).inter h3
  have hPcomp : IsCompact P :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hPclosed hPsub
  have hobj_cont : Continuous (fun w : Q → ℝ => ∑ q : Q, (cost q : ℝ) * w q) := by fun_prop
  obtain ⟨w, hwP, hmin⟩ := hPcomp.exists_isMinOn hPne hobj_cont.continuousOn
  refine ⟨w, hwP.1, le_antisymm ?_ (weighted_lp_fracCover_le_sum hwP.1)⟩
  refine le_csInf ⟨B, wOnes, hwOnes, hsumOnes⟩ ?_
  rintro c ⟨w', hw', rfl⟩
  by_cases hleB : ∑ q : Q, (cost q : ℝ) * w' q ≤ B
  · exact hmin ⟨hw', hleB⟩
  · exact hwP.2.trans (lt_of_not_ge hleB).le

private def achievableWeightedCoverageSet {U Q : Type*} [Fintype Q]
    (mem : U → Q → Prop) (cost : Q → Nat) (M : ℝ) : Set (U → ℝ) :=
  { v | (∀ u, 0 ≤ v u ∧ v u ≤ M) ∧
    ∃ w : Q → ℝ, (∀ q, 0 ≤ w q) ∧ (∑ q : Q, (cost q : ℝ) * w q ≤ M) ∧
      ∀ u, v u ≤ ∑ q ∈ Finset.univ.filter (mem u), w q }

private theorem achievableWeightedCoverageSet_zero_mem {U Q : Type*} [Fintype Q]
    (mem : U → Q → Prop) (cost : Q → Nat) {M : ℝ} (hM : 0 ≤ M) :
    (0 : U → ℝ) ∈ achievableWeightedCoverageSet mem cost M :=
  ⟨fun _ => ⟨le_rfl, hM⟩, fun _ => 0, fun _ => le_rfl, by simpa using hM, fun _ => by simp⟩

private theorem achievableWeightedCoverageSet_convex {U Q : Type*} [Fintype Q]
    (mem : U → Q → Prop) (cost : Q → Nat) (M : ℝ) :
    Convex ℝ (achievableWeightedCoverageSet mem cost M) := by
  intro v₁ hv₁ v₂ hv₂ a b ha hb hab
  rcases hv₁ with ⟨hb₁, w₁, hw₁0, hw₁M, hcov₁⟩
  rcases hv₂ with ⟨hb₂, w₂, hw₂0, hw₂M, hcov₂⟩
  refine ⟨fun u => ?_, fun q => a * w₁ q + b * w₂ q,
      fun q => add_nonneg (mul_nonneg ha (hw₁0 q)) (mul_nonneg hb (hw₂0 q)), ?_, fun u => ?_⟩
  · constructor
    · exact add_nonneg (mul_nonneg ha (hb₁ u).1) (mul_nonneg hb (hb₂ u).1)
    · calc
        a * v₁ u + b * v₂ u ≤ a * M + b * M :=
          add_le_add (mul_le_mul_of_nonneg_left (hb₁ u).2 ha)
            (mul_le_mul_of_nonneg_left (hb₂ u).2 hb)
        _ = (a + b) * M := by ring
        _ = M := by rw [hab, one_mul]
  · calc
      ∑ q : Q, (cost q : ℝ) * (a * w₁ q + b * w₂ q)
          = a * (∑ q : Q, (cost q : ℝ) * w₁ q) + b * (∑ q : Q, (cost q : ℝ) * w₂ q) := by
            simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1 <;> refine Finset.sum_congr rfl fun q _ => by ring
      _ ≤ a * M + b * M :=
          add_le_add (mul_le_mul_of_nonneg_left hw₁M ha) (mul_le_mul_of_nonneg_left hw₂M hb)
      _ = (a + b) * M := by ring
      _ = M := by rw [hab, one_mul]
  · calc
      (a • v₁ + b • v₂) u = a * v₁ u + b * v₂ u := rfl
      _ ≤ a * (∑ q ∈ Finset.univ.filter (mem u), w₁ q) +
            b * (∑ q ∈ Finset.univ.filter (mem u), w₂ q) :=
          add_le_add (mul_le_mul_of_nonneg_left (hcov₁ u) ha)
            (mul_le_mul_of_nonneg_left (hcov₂ u) hb)
      _ = ∑ q ∈ Finset.univ.filter (mem u), (a * w₁ q + b * w₂ q) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

private theorem achievableWeightedCoverageSet_isCompact {U Q : Type*} [Fintype Q]
    (mem : U → Q → Prop) (cost : Q → Nat)
    (hcost : ∀ q : Q, 1 ≤ cost q) (M : ℝ) :
    IsCompact (achievableWeightedCoverageSet mem cost M) := by
  let boxW : Set (Q → ℝ) := Set.pi Set.univ fun _ => Set.Icc 0 M
  let boxV : Set (U → ℝ) := Set.pi Set.univ fun _ => Set.Icc 0 M
  let P : Set ((Q → ℝ) × (U → ℝ)) :=
    (boxW ×ˢ boxV) ∩ { p | (∑ q : Q, (cost q : ℝ) * p.1 q ≤ M) ∧
      ∀ u : U, p.2 u ≤ ∑ q ∈ Finset.univ.filter (mem u), p.1 q }
  have hboxComp : IsCompact (boxW ×ˢ boxV) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc)
  have hPclosed : IsClosed { p : (Q → ℝ) × (U → ℝ) | (∑ q : Q, (cost q : ℝ) * p.1 q ≤ M) ∧
      ∀ u : U, p.2 u ≤ ∑ q ∈ Finset.univ.filter (mem u), p.1 q } := by
    refine IsClosed.inter ?_ ?_
    · exact isClosed_le (by fun_prop : Continuous fun p : (Q → ℝ) × (U → ℝ) =>
        ∑ q : Q, (cost q : ℝ) * p.1 q) continuous_const
    · exact isClosed_setOf_forall_w fun u =>
        isClosed_le ((continuous_apply u).comp continuous_snd)
          (by fun_prop : Continuous fun p : (Q → ℝ) × (U → ℝ) =>
            ∑ q ∈ Finset.univ.filter (mem u), p.1 q)
  have hPcomp : IsCompact P := hboxComp.inter_right hPclosed
  have himg : Prod.snd '' P = achievableWeightedCoverageSet mem cost M := by
    ext v
    constructor
    · rintro ⟨⟨w, v'⟩, ⟨⟨hwbox, hvbox⟩, hsum, hcov⟩, rfl⟩
      exact ⟨fun u => hvbox u (Set.mem_univ u), w, fun q => (hwbox q (Set.mem_univ q)).1, hsum, hcov⟩
    · rintro ⟨hv, w, hw0, hsum, hcov⟩
      refine ⟨(w, v), ⟨⟨fun q _ => ⟨hw0 q, ?_⟩, fun u _ => hv u⟩, hsum, hcov⟩, rfl⟩
      have hq1 : (1 : ℝ) ≤ (cost q : ℝ) := by exact_mod_cast hcost q
      have hterm : w q ≤ (cost q : ℝ) * w q := le_mul_of_one_le_left (hw0 q) hq1
      exact hterm.trans ((Finset.single_le_sum (fun q' _ =>
        mul_nonneg (Nat.cast_nonneg _) (hw0 q')) (Finset.mem_univ q)).trans hsum)
  rw [← himg]
  exact hPcomp.image continuous_snd

private theorem linear_decomp_pi_w {α : Type*} [Fintype α] [DecidableEq α]
    (f : StrongDual ℝ (α → ℝ)) (v : α → ℝ) :
    f v = ∑ u : α, v u * f (Pi.single u 1) := by
  have hv : v = ∑ u : α, v u • Pi.single u (1 : ℝ) := by
    ext u'
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_smul, smul_eq_mul]

/-- **Weighted LP Strong Duality (`weighted_lp_strong_duality`):**
For every finite weighted set-cover system `(U, Q, mem, cost)` with `cost q ≥ 1` and full
coverage, `weightedFracCoverLP mem cost = weightedFracDualLP mem cost`. -/
theorem weighted_lp_strong_duality {U Q : Type*} [Fintype U] [DecidableEq U]
    [Fintype Q] [DecidableEq Q] {mem : U → Q → Prop} {cost : Q → Nat}
    (hcost : ∀ q : Q, 1 ≤ cost q) (hcov : ∀ u : U, ∃ q : Q, mem u q) :
    weightedFracCoverLP mem cost = weightedFracDualLP mem cost := by
  by_cases hU : IsEmpty U
  · have hP : weightedFracCoverLP mem cost = 0 := by
      refine le_antisymm ?_ (weighted_lp_fracCover_nonneg mem cost)
      have hw0 : IsFracCover mem (fun _ : Q => (0 : ℝ)) :=
        ⟨fun _ => le_rfl, fun u => isEmptyElim u⟩
      simpa using weighted_lp_fracCover_le_sum (cost := cost) hw0
    have hD : weightedFracDualLP mem cost = 0 := by
      have hsub : { d : ℝ | ∃ μ : U → ℝ, IsWeightedFracDual mem cost μ ∧ ∑ u : U, μ u = d } = {0} := by
        ext d
        constructor
        · rintro ⟨μ, _, rfl⟩
          simp [Finset.univ_eq_empty]
        · rintro rfl
          exact ⟨fun _ => 0, ⟨fun u => isEmptyElim u, fun _ => by simp⟩, by simp⟩
      dsimp only [weightedFracDualLP]
      rw [hsub, csSup_singleton]
    rw [hP, hD]
  · rw [not_isEmpty_iff] at hU
    obtain ⟨μStar, hμStar, hDval⟩ := weighted_lp_fracDual_attained cost hcov
    obtain ⟨wStar, hwStar, hPval⟩ := weighted_lp_fracCover_attained cost hcost hcov
    have hle : weightedFracDualLP mem cost ≤ weightedFracCoverLP mem cost := by
      rw [← hDval, ← hPval]
      exact weighted_lp_weak_duality hwStar hμStar
    refine le_antisymm ?_ hle
    by_contra hlt
    have _hstrict : weightedFracDualLP mem cost < weightedFracCoverLP mem cost := lt_of_not_ge hlt
    set M : ℝ := weightedFracDualLP mem cost
    have hMge1 : (1 : ℝ) ≤ M := by
      let u₀ : U := Classical.arbitrary U
      let μ₀ : U → ℝ := Pi.single u₀ 1
      have hμ₀ : IsWeightedFracDual mem cost μ₀ := by
        refine ⟨fun u => ?_, fun q => ?_⟩
        · by_cases hu : u = u₀ <;> simp [μ₀, hu]
        · have hq1 : (1 : ℝ) ≤ (cost q : ℝ) := by exact_mod_cast hcost q
          by_cases hmem : mem u₀ q
          · have hsub : Finset.univ.filter (fun u => mem u q) ⊆ Finset.univ := Finset.subset_univ _
            have hle1 : ∑ u ∈ Finset.univ.filter (fun u => mem u q), μ₀ u ≤ ∑ u : U, μ₀ u :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => by
                by_cases hu : u = u₀ <;> simp [μ₀, hu]
            have hsum : ∑ u : U, μ₀ u = 1 := by simp [μ₀]
            linarith
          · have hzero : ∀ u ∈ Finset.univ.filter (fun u => mem u q), μ₀ u = 0 := by
              intro u hu
              have hne : u ≠ u₀ := fun h => hmem (h ▸ (Finset.mem_filter.mp hu).2)
              simp [μ₀, hne]
            rw [Finset.sum_eq_zero hzero]
            exact zero_le_one.trans hq1
      have hsum₀ : ∑ u : U, μ₀ u = 1 := by simp [μ₀]
      simpa [M, hsum₀] using weighted_lp_sum_le_fracDual hcov hμ₀
    have hMpos : (0 : ℝ) < M := lt_of_lt_of_le zero_lt_one hMge1
    let ones : U → ℝ := fun _ => 1
    have hnot : ones ∉ achievableWeightedCoverageSet mem cost M := by
      rintro ⟨_, w, hw0, hsumM, hcovW⟩
      have hwFeas : IsFracCover mem w := ⟨hw0, hcovW⟩
      have hleP : weightedFracCoverLP mem cost ≤ ∑ q : Q, (cost q : ℝ) * w q :=
        weighted_lp_fracCover_le_sum hwFeas
      linarith
    have hKconv := achievableWeightedCoverageSet_convex mem cost M
    have hKclosed : IsClosed (achievableWeightedCoverageSet mem cost M) :=
      (achievableWeightedCoverageSet_isCompact mem cost hcost M).isClosed
    obtain ⟨f, c, hfK, hfc⟩ := geometric_hahn_banach_closed_point hKconv hKclosed hnot
    have hcpos : (0 : ℝ) < c := by
      have hz := hfK 0 (achievableWeightedCoverageSet_zero_mem mem cost hMpos.le)
      simpa using hz
    let μ' : U → ℝ := fun u => (M / c) * max (f (Pi.single u 1)) 0
    have hμ' : IsWeightedFracDual mem cost μ' := by
      refine ⟨fun u => by positivity, fun q => ?_⟩
      have hcq_pos : (0 : ℝ) < (cost q : ℝ) := by
        have := hcost q
        exact_mod_cast (by omega : 0 < cost q)
      let vq : U → ℝ := fun u =>
        if mem u q ∧ 0 ≤ f (Pi.single u 1) then M / (cost q : ℝ) else 0
      have hvqMem : vq ∈ achievableWeightedCoverageSet mem cost M := by
        have hdiv_le : M / (cost q : ℝ) ≤ M := by
          have h1 : (1 : ℝ) ≤ (cost q : ℝ) := by exact_mod_cast hcost q
          exact div_le_self hMpos.le h1
        refine ⟨fun u => ?_, (Pi.single q (M / (cost q : ℝ)) : Q → ℝ), fun q' => ?_, ?_, fun u => ?_⟩
        · by_cases h : mem u q ∧ 0 ≤ f (Pi.single u 1) <;>
            simp [vq, h, div_nonneg hMpos.le hcq_pos.le, hdiv_le, hMpos.le]
        · by_cases hq : q' = q
          · subst hq; rw [Pi.single_eq_same]; exact div_nonneg hMpos.le hcq_pos.le
          · rw [Pi.single_eq_of_ne hq]
        · have hsum_s : ∑ q' : Q, (cost q' : ℝ) * (Pi.single q (M / (cost q : ℝ)) : Q → ℝ) q' =
              (cost q : ℝ) * (M / (cost q : ℝ)) := by
            rw [Finset.sum_eq_single q]
            · simp
            · intro q' _ hne
              simp [hne]
            · intro hnin
              exact False.elim (hnin (Finset.mem_univ q))
          rw [hsum_s, mul_div_cancel₀ _ hcq_pos.ne']
        · have hwq_nn : ∀ q' : Q, 0 ≤ (Pi.single q (M / (cost q : ℝ)) : Q → ℝ) q' := fun q' => by
            by_cases hq : q' = q
            · subst hq; rw [Pi.single_eq_same]; exact div_nonneg hMpos.le hcq_pos.le
            · rw [Pi.single_eq_of_ne hq]
          by_cases h : mem u q ∧ 0 ≤ f (Pi.single u 1)
          · have hmem : q ∈ Finset.univ.filter (mem u) := Finset.mem_filter.mpr ⟨Finset.mem_univ q, h.1⟩
            have hsingle := Finset.single_le_sum (fun q' _ => hwq_nn q') hmem
            have hvq : vq u = (Pi.single q (M / (cost q : ℝ)) : Q → ℝ) q := by simp [vq, h]
            rw [hvq]
            exact hsingle
          · simp only [vq, h, ↓reduceIte]
            exact Finset.sum_nonneg fun q' _ => hwq_nn q'
      have hfvq : f vq < c := hfK vq hvqMem
      have hfvq_eq : f vq =
          (M / (cost q : ℝ)) * ∑ u ∈ Finset.univ.filter (fun u => mem u q),
            max (f (Pi.single u 1)) 0 := by
        rw [linear_decomp_pi_w f vq, Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hmem : mem u q
        · by_cases hpos : 0 ≤ f (Pi.single u 1)
          · simp [vq, hmem, hpos]
          · have hlt0 : f (Pi.single u 1) < 0 := lt_of_not_ge hpos
            simp [vq, hmem, hpos, max_eq_right hlt0.le]
        · simp [vq, hmem]
      rw [hfvq_eq] at hfvq
      calc
        ∑ u ∈ Finset.univ.filter (fun u => mem u q), μ' u
            = (M / c) * ∑ u ∈ Finset.univ.filter (fun u => mem u q),
                max (f (Pi.single u 1)) 0 := by
              simp only [μ', Finset.mul_sum]
        _ = ((cost q : ℝ) / c) *
              ((M / (cost q : ℝ)) * ∑ u ∈ Finset.univ.filter (fun u => mem u q),
                max (f (Pi.single u 1)) 0) := by
              field_simp [hcpos.ne', hcq_pos.ne']
        _ ≤ ((cost q : ℝ) / c) * c :=
              mul_le_mul_of_nonneg_left hfvq.le (div_nonneg hcq_pos.le hcpos.le)
        _ = (cost q : ℝ) := by field_simp [hcpos.ne']
    have hμ'sum : M < ∑ u : U, μ' u := by
      have hones : f ones = ∑ u : U, f (Pi.single u 1) := by
        simpa [ones] using linear_decomp_pi_w f ones
      have hsum_ge : c < ∑ u : U, f (Pi.single u 1) := by simpa [hones] using hfc
      have hsum_max : ∑ u : U, f (Pi.single u 1) ≤ ∑ u : U, max (f (Pi.single u 1)) 0 :=
        Finset.sum_le_sum fun u _ => le_max_left _ _
      calc
        M = (M / c) * c := by field_simp [hcpos.ne']
        _ < (M / c) * (∑ u : U, max (f (Pi.single u 1)) 0) :=
            mul_lt_mul_of_pos_left (lt_of_lt_of_le hsum_ge hsum_max) (div_pos hMpos hcpos)
        _ = ∑ u : U, μ' u := by simp only [μ', Finset.mul_sum]
    have hleM : ∑ u : U, μ' u ≤ M := weighted_lp_sum_le_fracDual hcov hμ'
    linarith

/-- **Unit-Cost Specialization Bridge:** for `cost ≡ 1`, weighted set-cover LP duality and
cover numbers reduce identically to `FractionalRectangleCoverCore.lp_strong_duality` and
`KKNDirectSumAndIntegralityGapCore.lovasz_setCover_integrality_gap`. -/
theorem unitCost_weighted_eq_unweighted {U Q : Type*} [Fintype U] [DecidableEq U]
    [Fintype Q] [DecidableEq Q] (mem : U → Q → Prop) (hcov : ∀ u : U, ∃ q : Q, mem u q) :
    weightedCoverNum mem (fun _ => 1) = coverNumLP mem ∧
    weightedFracCoverLP mem (fun _ => 1) = fracCoverLP mem ∧
    weightedFracDualLP mem (fun _ => 1) = fracDualLP mem ∧
    weightedFracCoverLP mem (fun _ => 1) = weightedFracDualLP mem (fun _ => 1) ∧
    (weightedCoverNum mem (fun _ => 1) : ℝ) ≤
      weightedFracCoverLP mem (fun _ => 1) * (1 + Real.log (Fintype.card U)) := by
  have hcov_eq : weightedCoverNum mem (fun _ => 1) = coverNumLP mem := by
    dsimp only [weightedCoverNum, coverNumLP]
    simp only [Finset.sum_const, smul_eq_mul, mul_one]
    rfl
  have hfc_eq : weightedFracCoverLP mem (fun _ => 1) = fracCoverLP mem := by
    simp [weightedFracCoverLP, fracCoverLP]
  have hfd_eq : weightedFracDualLP mem (fun _ => 1) = fracDualLP mem := by
    simp [weightedFracDualLP, fracDualLP, IsWeightedFracDual, IsFracDual]
  refine ⟨hcov_eq, hfc_eq, hfd_eq, ?_, ?_⟩
  · rw [hfc_eq, hfd_eq]
    exact lp_strong_duality hcov
  · rw [hcov_eq, hfc_eq]
    exact (lovasz_setCover_integrality_gap hcov).1

/-- Harmonic sum `H_m = ∑_{j = 1}^m 1 / j`. -/
noncomputable def harmonicReal (m : Nat) : ℝ :=
  ∑ j ∈ Finset.Icc 1 m, (j : ℝ)⁻¹

/-- `harmonicReal 0 = 0`. -/
theorem harmonicReal_zero : harmonicReal 0 = 0 := by
  simp [harmonicReal]

/-- `harmonicReal 1 = 1`. -/
theorem harmonicReal_one : harmonicReal 1 = 1 := by
  simp [harmonicReal]

/-- Recurrence `harmonicReal (m + 1) = harmonicReal m + ((m + 1 : ℝ))⁻¹`. -/
theorem harmonicReal_succ (m : Nat) :
    harmonicReal (m + 1) = harmonicReal m + ((m + 1 : Nat) : ℝ)⁻¹ := by
  dsimp only [harmonicReal]
  have hsub : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
  rw [hsub, Finset.sum_insert hnot, add_comm]

private theorem div_le_harmonicReal_sub {m k : Nat} (hk : 1 ≤ k) (hkm : k ≤ m) :
    (k : ℝ) / (m : ℝ) ≤ harmonicReal m - harmonicReal (m - k) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hdiff : harmonicReal m - harmonicReal (m - k) =
      ∑ j ∈ Finset.Icc (m - k + 1) m, (j : ℝ)⁻¹ := by
    dsimp only [harmonicReal]
    have hsplit : Finset.Icc 1 m = Finset.Icc 1 (m - k) ∪ Finset.Icc (m - k + 1) m := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Icc 1 (m - k)) (Finset.Icc (m - k + 1) m) := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      simp only [Finset.mem_Icc] at h1 h2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    ring
  rw [hdiff]
  have hcard : (Finset.Icc (m - k + 1) m).card = k := by
    rw [Nat.card_Icc]
    omega
  calc
    (k : ℝ) / (m : ℝ) = ∑ _j ∈ Finset.Icc (m - k + 1) m, (m : ℝ)⁻¹ := by
      rw [Finset.sum_const, hcard, nsmul_eq_mul, div_eq_mul_inv]
    _ ≤ ∑ j ∈ Finset.Icc (m - k + 1) m, (j : ℝ)⁻¹ := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj_le : j ≤ m := (Finset.mem_Icc.mp hj).2
      have hj_pos : (0 : ℝ) < (j : ℝ) := by
        have := (Finset.mem_Icc.mp hj).1
        exact_mod_cast (by omega : 0 < j)
      have hjR : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hj_le
      exact (inv_le_inv₀ hm_pos hj_pos).mpr hjR

/-- Upper bound `H_m ≤ 1 + Real.log m` for every `m ≥ 1`. -/
theorem harmonicReal_le_one_add_log {m : Nat} (hm : 1 ≤ m) :
    harmonicReal m ≤ 1 + Real.log m := by
  induction m with
  | zero => omega
  | succ k ih =>
      cases k with
      | zero =>
          simp [harmonicReal_one]
      | succ k' =>
          have hk1 : 1 ≤ k' + 1 := by omega
          have ih' := ih hk1
          rw [harmonicReal_succ]
          have hpos_num : (0 : ℝ) < ((k' + 1 : Nat) : ℝ) := by positivity
          have hpos_den : (0 : ℝ) < ((k' + 2 : Nat) : ℝ) := by positivity
          have hlog : Real.log (((k' + 1 : Nat) : ℝ) / ((k' + 2 : Nat) : ℝ)) ≤
              ((k' + 1 : Nat) : ℝ) / ((k' + 2 : Nat) : ℝ) - 1 :=
            Real.log_le_sub_one_of_pos (div_pos hpos_num hpos_den)
          rw [Real.log_div hpos_num.ne' hpos_den.ne'] at hlog
          have hstep : (((k' + 2 : Nat) : ℝ))⁻¹ ≤
              Real.log ((k' + 2 : Nat) : ℝ) - Real.log ((k' + 1 : Nat) : ℝ) := by
            have h1 : ((k' + 1 : Nat) : ℝ) / ((k' + 2 : Nat) : ℝ) - 1 =
                -(((k' + 2 : Nat) : ℝ))⁻¹ := by
              have hc : ((k' + 2 : Nat) : ℝ) = ((k' + 1 : Nat) : ℝ) + 1 := by
                push_cast; ring
              rw [hc]
              field_simp
              ring
            linarith
          linarith

private theorem greedy_weighted_cover_step {U Q : Type*} [Fintype U] [DecidableEq U]
    [Fintype Q] {mem : U → Q → Prop} {cost : Q → Nat}
    (hcost : ∀ q : Q, 1 ≤ cost q) {w : Q → ℝ} (hw : IsFracCover mem w)
    (S : Finset U) (hSne : S.Nonempty) :
    ∃ q : Q, 1 ≤ (S.filter (fun u => mem u q)).card ∧
      (cost q : ℝ) ≤ (∑ q' : Q, (cost q' : ℝ) * w q') *
        (((S.filter (fun u => mem u q)).card : ℝ) / (S.card : ℝ)) := by
  set C : ℝ := ∑ q' : Q, (cost q' : ℝ) * w q'
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.Nonempty.card_pos hSne)
  obtain ⟨u₀, _hu₀⟩ := hSne
  have hCge1 : 1 ≤ C := by
    have h1 := hw.2 u₀
    have hle : ∑ q ∈ Finset.univ.filter (mem u₀), w q ≤ C := by
      calc
        ∑ q ∈ Finset.univ.filter (mem u₀), w q
            ≤ ∑ q ∈ Finset.univ.filter (mem u₀), (cost q : ℝ) * w q := by
              refine Finset.sum_le_sum fun q _ => ?_
              have hq1 : (1 : ℝ) ≤ (cost q : ℝ) := by exact_mod_cast hcost q
              exact le_mul_of_one_le_left (hw.1 q) hq1
        _ ≤ C := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun q _ _ =>
              mul_nonneg (Nat.cast_nonneg _) (hw.1 q)
    exact h1.trans hle
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hCge1
  have hdouble : (S.card : ℝ) ≤
      ∑ q : Q, ((cost q : ℝ) * w q) *
        (((S.filter (fun u => mem u q)).card : ℝ) / (cost q : ℝ)) := by
    calc
      (S.card : ℝ) = ∑ _u ∈ S, (1 : ℝ) := by simp
      _ ≤ ∑ u ∈ S, ∑ q ∈ Finset.univ.filter (mem u), w q :=
          Finset.sum_le_sum fun u _ => hw.2 u
      _ = ∑ u ∈ S, ∑ q : Q, if mem u q then w q else 0 := by
          refine Finset.sum_congr rfl fun u _ => by rw [Finset.sum_filter]
      _ = ∑ q : Q, ∑ u ∈ S, if mem u q then w q else 0 := Finset.sum_comm
      _ = ∑ q : Q, w q * ((S.filter (fun u => mem u q)).card : ℝ) := by
          refine Finset.sum_congr rfl fun q _ => by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ = ∑ q : Q, ((cost q : ℝ) * w q) *
            (((S.filter (fun u => mem u q)).card : ℝ) / (cost q : ℝ)) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          have hcq_ne : (cost q : ℝ) ≠ 0 := by
            have := hcost q
            exact_mod_cast (by omega : cost q ≠ 0)
          field_simp [hcq_ne]
  have hex_q : ∃ q : Q, (S.card : ℝ) / C ≤
      ((S.filter (fun u => mem u q)).card : ℝ) / (cost q : ℝ) := by
    by_contra hnone
    push Not at hnone
    have hq0 : ∃ q₀ : Q, 0 < (cost q₀ : ℝ) * w q₀ := by
      by_contra hzero
      push Not at hzero
      have hC0 : C ≤ 0 := Finset.sum_nonpos fun q _ => hzero q
      linarith
    obtain ⟨q₀, hq₀⟩ := hq0
    have hlt : ∑ q : Q, ((cost q : ℝ) * w q) *
          (((S.filter (fun u => mem u q)).card : ℝ) / (cost q : ℝ)) <
        ∑ q : Q, ((cost q : ℝ) * w q) * ((S.card : ℝ) / C) := by
      refine Finset.sum_lt_sum ?_ ⟨q₀, Finset.mem_univ q₀, ?_⟩
      · intro q _
        exact mul_le_mul_of_nonneg_left (hnone q).le
          (mul_nonneg (Nat.cast_nonneg _) (hw.1 q))
      · exact mul_lt_mul_of_pos_left (hnone q₀) hq₀
    have hrhs : ∑ q : Q, ((cost q : ℝ) * w q) * ((S.card : ℝ) / C) = (S.card : ℝ) := by
      rw [← Finset.sum_mul]
      change C * ((S.card : ℝ) / C) = (S.card : ℝ)
      field_simp [hCpos.ne']
    linarith
  obtain ⟨q, hq⟩ := hex_q
  have hcq_pos : (0 : ℝ) < (cost q : ℝ) := by
    have := hcost q
    exact_mod_cast (by omega : 0 < cost q)
  have hkq_pos : 0 < (S.filter (fun u => mem u q)).card := by
    have hpos_div : (0 : ℝ) < ((S.filter (fun u => mem u q)).card : ℝ) / (cost q : ℝ) :=
      lt_of_lt_of_le (div_pos hSpos hCpos) hq
    have hposR : (0 : ℝ) < ((S.filter (fun u => mem u q)).card : ℝ) :=
      (div_pos_iff_of_pos_right hcq_pos).mp hpos_div
    exact_mod_cast hposR
  refine ⟨q, hkq_pos, ?_⟩
  have h1 : (S.card : ℝ) / C * (cost q : ℝ) ≤ ((S.filter (fun u => mem u q)).card : ℝ) :=
    (le_div_iff₀ hcq_pos).mp hq
  rw [mul_comm C _, ← div_le_iff₀ hCpos]
  calc
    (cost q : ℝ) / C = ((S.card : ℝ) / C * (cost q : ℝ)) / (S.card : ℝ) := by
      field_simp [hSpos.ne', hCpos.ne']
    _ ≤ ((S.filter (fun u => mem u q)).card : ℝ) / (S.card : ℝ) :=
      div_le_div_of_nonneg_right h1 hSpos.le

private theorem greedy_weighted_cover_strong {U Q : Type*} [Fintype U] [DecidableEq U]
    [Fintype Q] {mem : U → Q → Prop} {cost : Q → Nat}
    (hcost : ∀ q : Q, 1 ≤ cost q) {w : Q → ℝ} (hw : IsFracCover mem w) :
    ∀ (m : Nat) (S : Finset U), S.card = m →
      ∃ T : Finset Q, (∀ u ∈ S, ∃ q ∈ T, mem u q) ∧
        (∑ q ∈ T, (cost q : ℝ)) ≤ (∑ q : Q, (cost q : ℝ) * w q) * harmonicReal m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
      intro S hScard
      cases m with
      | zero =>
          refine ⟨∅, fun u hu => ?_, by simp [harmonicReal_zero]⟩
          have hSe : S = ∅ := Finset.card_eq_zero.mp hScard
          subst hSe
          exact False.elim (Finset.notMem_empty u hu)
      | succ m' =>
          have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨q, hkq1, hstep⟩ := greedy_weighted_cover_step hcost hw S hSne
          let S' := S.filter (fun u => ¬ mem u q)
          have hpart : (S.filter (fun u => mem u q)).card + S'.card = S.card :=
            Finset.card_filter_add_card_filter_not (p := fun u => mem u q)
          have hkq_le : (S.filter (fun u => mem u q)).card ≤ m' + 1 := by omega
          have hS'lt : S'.card < m' + 1 := by omega
          obtain ⟨T', hT'cov, hT'cost⟩ := ih S'.card hS'lt S' rfl
          refine ⟨insert q T', ?_, ?_⟩
          · intro u hu
            by_cases huq : mem u q
            · exact ⟨q, Finset.mem_insert_self q T', huq⟩
            · obtain ⟨r, hrT', hur⟩ := hT'cov u (Finset.mem_filter.mpr ⟨hu, huq⟩)
              exact ⟨r, Finset.mem_insert_of_mem hrT', hur⟩
          · set C : ℝ := ∑ q' : Q, (cost q' : ℝ) * w q'
            have hCnn : 0 ≤ C :=
              Finset.sum_nonneg fun q' _ => mul_nonneg (Nat.cast_nonneg _) (hw.1 q')
            have hS'eq : S'.card = m' + 1 - (S.filter (fun u => mem u q)).card := by omega
            have hharm := div_le_harmonicReal_sub hkq1 hkq_le
            have hcost_ins : (∑ r ∈ insert q T', (cost r : ℝ)) ≤
                (cost q : ℝ) + ∑ r ∈ T', (cost r : ℝ) := by
              by_cases hqT' : q ∈ T'
              · rw [Finset.insert_eq_of_mem hqT']
                linarith [(Nat.cast_nonneg (cost q) : (0 : ℝ) ≤ (cost q : ℝ))]
              · rw [Finset.sum_insert hqT']
            have hstep' : (cost q : ℝ) ≤ C * ((harmonicReal (m' + 1)) -
                harmonicReal (m' + 1 - (S.filter (fun u => mem u q)).card)) := by
              calc
                (cost q : ℝ) ≤ C * (((S.filter (fun u => mem u q)).card : ℝ) / (S.card : ℝ)) := hstep
                _ = C * (((S.filter (fun u => mem u q)).card : ℝ) / ((m' + 1 : Nat) : ℝ)) := by
                    rw [hScard]
                _ ≤ C * (harmonicReal (m' + 1) -
                      harmonicReal (m' + 1 - (S.filter (fun u => mem u q)).card)) :=
                    mul_le_mul_of_nonneg_left hharm hCnn
            rw [hS'eq] at hT'cost
            linarith

/-- **Chvátal–Lovász Weighted Set-Cover Integrality Gap
(`weighted_lovasz_setCover_integrality_gap`):**
For every finite weighted set-cover system `(U, Q, mem, cost)` with `cost q ≥ 1` and full
coverage, `(weightedCoverNum mem cost : ℝ) ≤ weightedFracCoverLP mem cost * (1 + Real.log |U|)`. -/
theorem weighted_lovasz_setCover_integrality_gap {U Q : Type*} [Fintype U] [DecidableEq U]
    [Fintype Q] {mem : U → Q → Prop} {cost : Q → Nat}
    (hcost : ∀ q : Q, 1 ≤ cost q) (hcov : ∀ u : U, ∃ q : Q, mem u q) :
    (weightedCoverNum mem cost : ℝ) ≤
      weightedFracCoverLP mem cost * (1 + Real.log (Fintype.card U)) := by
  by_cases hU : IsEmpty U
  · have hc0 : weightedCoverNum mem cost = 0 := by
      have h0 : IsSetCover mem (∅ : Finset Q) := fun u => isEmptyElim u
      exact Nat.eq_zero_of_le_zero (by simpa using weightedCoverNum_le_sum (cost := cost) h0)
    have hf0 : weightedFracCoverLP mem cost = 0 := by
      refine le_antisymm ?_ (weighted_lp_fracCover_nonneg mem cost)
      have hw0 : IsFracCover mem (fun _ : Q => (0 : ℝ)) := ⟨fun _ => le_rfl, fun u => isEmptyElim u⟩
      simpa using weighted_lp_fracCover_le_sum (cost := cost) hw0
    simp [hc0, hf0]
  · rw [not_isEmpty_iff] at hU
    obtain ⟨w, hw, hsum⟩ := weighted_lp_fracCover_attained cost hcost hcov
    obtain ⟨T, hTcov, hTcost⟩ :=
      greedy_weighted_cover_strong hcost hw (Fintype.card U) Finset.univ (Finset.card_univ)
    have hTcover : IsSetCover mem T := fun u => hTcov u (Finset.mem_univ u)
    have hcov_le : (weightedCoverNum mem cost : ℝ) ≤ ∑ q ∈ T, (cost q : ℝ) := by
      have hnat : weightedCoverNum mem cost ≤ ∑ q ∈ T, cost q :=
        weightedCoverNum_le_sum hTcover
      have hcast : (weightedCoverNum mem cost : ℝ) ≤ ((∑ q ∈ T, cost q : Nat) : ℝ) := by
        exact_mod_cast hnat
      simpa using hcast
    have hCnn : 0 ≤ ∑ q : Q, (cost q : ℝ) * w q :=
      Finset.sum_nonneg fun q _ => mul_nonneg (Nat.cast_nonneg _) (hw.1 q)
    have hharm : harmonicReal (Fintype.card U) ≤ 1 + Real.log (Fintype.card U) :=
      harmonicReal_le_one_add_log Fintype.card_pos
    calc
      (weightedCoverNum mem cost : ℝ) ≤ ∑ q ∈ T, (cost q : ℝ) := hcov_le
      _ ≤ (∑ q : Q, (cost q : ℝ) * w q) * harmonicReal (Fintype.card U) := hTcost
      _ ≤ (∑ q : Q, (cost q : ℝ) * w q) * (1 + Real.log (Fintype.card U)) :=
          mul_le_mul_of_nonneg_left hharm hCnn
      _ = weightedFracCoverLP mem cost * (1 + Real.log (Fintype.card U)) := by rw [hsum]

end WeightedSetCoverLP

/-! ## Section 2: Depth-3 Formulas (`L_3`, `L_3^+`), Correlation per Size, & `Theorem 6` -/

section Depth3FormulasAndDuality

/-- Boolean evaluation of a CNF clause `C : Clause n` on `x : Cube n`. -/
noncomputable def clauseEval {n : Nat} (C : Clause n) (x : Cube n) : Bool :=
  decide (clauseHolds x C)

/-- `clauseEval C x = true ↔ clauseHolds x C`. -/
@[simp] theorem clauseEval_eq_true_iff {n : Nat} (C : Clause n) (x : Cube n) :
    clauseEval C x = true ↔ clauseHolds x C :=
  decide_eq_true_iff

/-- Boolean evaluation of a CNF formula `F : CNF n` on `x : Cube n`. -/
noncomputable def cnfEval {n : Nat} (F : CNF n) (x : Cube n) : Bool :=
  decide (cnfHolds x F)

/-- `cnfEval F x = true ↔ cnfHolds x F`. -/
@[simp] theorem cnfEval_eq_true_iff {n : Nat} (F : CNF n) (x : Cube n) :
    cnfEval F x = true ↔ cnfHolds x F :=
  decide_eq_true_iff

/-- A clause `C : Clause n` is monotone when every literal in `C` is positive (`l.val = true`). -/
def IsMonotoneClause {n : Nat} (C : Clause n) : Prop :=
  ∀ l ∈ C, l.val = true

/-- A CNF formula `F : CNF n` is monotone when every clause of `F` is monotone. -/
def IsMonotoneCNF {n : Nat} (F : CNF n) : Prop :=
  ∀ C ∈ F, IsMonotoneClause C

/-- Monotone CNFs evaluate monotonically under coordinatewise `≤`. -/
theorem cnfEval_mono_of_isMonotoneCNF {n : Nat} {F : CNF n} (hF : IsMonotoneCNF F)
    {x y : Cube n} (hle : ∀ i : Fin n, x i = true → y i = true) (hx : cnfEval F x = true) :
    cnfEval F y = true := by
  rw [cnfEval_eq_true_iff] at hx ⊢
  intro C hC
  obtain ⟨l, hlC, hlx⟩ := hx C hC
  have hpos : l.val = true := hF C hC l hlC
  exact ⟨l, hlC, (hle l.var (hlx.trans hpos)).trans hpos.symm⟩

/-- A depth-3 Boolean formula (`OR` of `CNF`s) over `Fin n`. -/
abbrev Depth3Formula (n : Nat) := List (CNF n)

/-- Boolean evaluation of a `Depth3Formula n` on `x : Cube n` (`⋁_{F ∈ Ψ} F(x)`). -/
noncomputable def d3Eval {n : Nat} (Ψ : Depth3Formula n) (x : Cube n) : Bool :=
  Ψ.any fun F => cnfEval F x

/-- Depth-3 formula size `|Ψ|`: total number of clauses summed across all CNF branches. -/
def d3Size {n : Nat} (Ψ : Depth3Formula n) : Nat :=
  (Ψ.map Finset.card).sum

/-- A depth-3 formula is monotone when every CNF branch is monotone. -/
def IsMonotoneD3 {n : Nat} (Ψ : Depth3Formula n) : Prop :=
  ∀ F ∈ Ψ, IsMonotoneCNF F

/-- One-sided-error predicate `F⁻¹(1) ⊆ f⁻¹(1)` for CNF `F` relative to `f`. -/
def IsOneSidedCNF {n : Nat} (f : Cube n → Bool) (F : CNF n) : Prop :=
  ∀ x : Cube n, cnfEval F x = true → f x = true

/-- Non-constancy witness `(∃ x0 x1, f x0 = false ∧ f x1 = true)`. -/
def IsNonConst {n : Nat} (f : Cube n → Bool) : Prop :=
  (∃ x0 : Cube n, f x0 = false) ∧ ∃ x1 : Cube n, f x1 = true

/-- Point CNF accepting solely `a : Cube n`. -/
def pointCNF {n : Nat} (a : Cube n) : CNF n :=
  (Finset.univ : Finset (Fin n)).image fun i => ({⟨i, a i⟩} : Clause n)

/-- `pointCNF a` accepts `x` if and only if `x = a`. -/
theorem cnfEval_pointCNF_iff {n : Nat} (a x : Cube n) :
    cnfEval (pointCNF a) x = true ↔ x = a := by
  rw [cnfEval_eq_true_iff]
  constructor
  · intro h
    funext i
    have hmem : ({⟨i, a i⟩} : Clause n) ∈ pointCNF a :=
      Finset.mem_image_of_mem _ (Finset.mem_univ i)
    obtain ⟨l, hl, hlx⟩ := h _ hmem
    rcases Finset.mem_singleton.mp hl with rfl
    exact hlx
  · rintro rfl C hC
    rcases Finset.mem_image.mp hC with ⟨i, _, rfl⟩
    exact ⟨⟨i, x i⟩, Finset.mem_singleton_self _, rfl⟩

/-- `pointCNF a` has cardinality at most `n`. -/
theorem card_pointCNF_le {n : Nat} (a : Cube n) : (pointCNF a).card ≤ n :=
  (Finset.card_image_le).trans (by simp)

/-- Monotone upper-cone CNF `{x | ∀ i, a i = true → x i = true}` accepting all points `≥ a`. -/
def monoConeCNF {n : Nat} (a : Cube n) : CNF n :=
  (Finset.univ.filter fun i : Fin n => a i = true).image fun i => ({⟨i, true⟩} : Clause n)

/-- `monoConeCNF a` is monotone. -/
theorem monoConeCNF_isMonotone {n : Nat} (a : Cube n) : IsMonotoneCNF (monoConeCNF a) := by
  intro C hC l hl
  rcases Finset.mem_image.mp hC with ⟨i, _, rfl⟩
  rcases Finset.mem_singleton.mp hl with rfl
  rfl

/-- `monoConeCNF a` accepts `x` iff `∀ i, a i = true → x i = true`. -/
theorem cnfEval_monoConeCNF_iff {n : Nat} (a x : Cube n) :
    cnfEval (monoConeCNF a) x = true ↔ ∀ i : Fin n, a i = true → x i = true := by
  rw [cnfEval_eq_true_iff]
  constructor
  · intro h i hi
    have hmem : ({⟨i, true⟩} : Clause n) ∈ monoConeCNF a :=
      Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
    obtain ⟨l, hl, hlx⟩ := h _ hmem
    rcases Finset.mem_singleton.mp hl with rfl
    exact hlx
  · intro h C hC
    rcases Finset.mem_image.mp hC with ⟨i, hi, rfl⟩
    exact ⟨⟨i, true⟩, Finset.mem_singleton_self _, h i (Finset.mem_filter.mp hi).2⟩

/-- Every monotone `f : Cube n → Bool` has `IsOneSidedCNF f (monoConeCNF a)` whenever `f a = true`. -/
theorem monoConeCNF_oneSided {n : Nat} {f : Cube n → Bool} (hf : IsMonotone f)
    {a : Cube n} (ha : f a = true) : IsOneSidedCNF f (monoConeCNF a) := by
  intro x hx
  have hle : ∀ i : Fin n, a i = true → x i = true := (cnfEval_monoConeCNF_iff a x).mp hx
  have hleBool : ∀ i : Fin n, a i ≤ x i := fun i => by
    cases ha_i : a i
    · exact Bool.false_le _
    · simp [hle i ha_i]
  exact Bool.eq_true_of_true_le (ha ▸ hf a x hleBool)

/-- Minimum depth-3 formula size restricted to an admissible CNF subclass `C`. -/
noncomputable def L3Class {n : Nat} (C : CNF n → Prop) (f : Cube n → Bool) : Nat :=
  sInf { k : Nat | ∃ Ψ : Depth3Formula n,
    (∀ F ∈ Ψ, C F) ∧ (∀ x, d3Eval Ψ x = f x) ∧ d3Size Ψ ≤ k }

/-- Minimum depth-3 formula size `L_3(f)` for computing `f : Cube n → Bool`. -/
noncomputable def L3 {n : Nat} (f : Cube n → Bool) : Nat :=
  L3Class (fun _ => True) f

/-- Minimum monotone depth-3 formula size `L_3^+(f)` for computing `f : Cube n → Bool`. -/
noncomputable def L3Plus {n : Nat} (f : Cube n → Bool) : Nat :=
  L3Class IsMonotoneCNF f

/-- Every `Depth3Formula n` in class `C` computing `f` upper-bounds `L3Class C f`. -/
theorem L3Class_le_d3Size {n : Nat} {C : CNF n → Prop} {f : Cube n → Bool}
    {Ψ : Depth3Formula n} (hC : ∀ F ∈ Ψ, C F) (hev : ∀ x, d3Eval Ψ x = f x) :
    L3Class C f ≤ d3Size Ψ :=
  Nat.sInf_le ⟨Ψ, hC, hev, le_rfl⟩

/-- Every `Depth3Formula n` computing `f` upper-bounds `L3 f`. -/
theorem L3_le_d3Size {n : Nat} {f : Cube n → Bool} {Ψ : Depth3Formula n}
    (hev : ∀ x, d3Eval Ψ x = f x) : L3 f ≤ d3Size Ψ :=
  L3Class_le_d3Size (fun _ _ => trivial) hev

/-- Every monotone `Depth3Formula n` computing `f` upper-bounds `L3Plus f`. -/
theorem L3Plus_le_d3Size {n : Nat} {f : Cube n → Bool} {Ψ : Depth3Formula n}
    (hmono : IsMonotoneD3 Ψ) (hev : ∀ x, d3Eval Ψ x = f x) : L3Plus f ≤ d3Size Ψ :=
  L3Class_le_d3Size hmono hev

/-- Every Boolean function `f : Cube n → Bool` is computed by some `Depth3Formula n`. -/
theorem exists_depth3_computing {n : Nat} (f : Cube n → Bool) :
    ∃ Ψ : Depth3Formula n, ∀ x, d3Eval Ψ x = f x := by
  let S := (Finset.univ.filter fun x : Cube n => f x = true).toList.map pointCNF
  refine ⟨S, fun x => ?_⟩
  cases hfx : f x
  · rw [← Bool.not_eq_true]
    intro h
    rcases List.any_eq_true.mp h with ⟨F, hF, hFx⟩
    rcases List.mem_map.mp hF with ⟨a, ha, rfl⟩
    obtain rfl : x = a := (cnfEval_pointCNF_iff a x).mp hFx
    have hfa : f x = true := (Finset.mem_filter.mp (Finset.mem_toList.mp ha)).2
    rw [hfx] at hfa
    cases hfa
  · refine List.any_eq_true.mpr ⟨pointCNF x, ?_, (cnfEval_pointCNF_iff x x).mpr rfl⟩
    refine List.mem_map.mpr ⟨x, ?_, rfl⟩
    exact Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hfx⟩)

/-- Every monotone Boolean function `f : Cube n → Bool` is computed by some monotone
`Depth3Formula n`. -/
theorem exists_mono_depth3_computing {n : Nat} {f : Cube n → Bool} (hf : IsMonotone f) :
    ∃ Ψ : Depth3Formula n, IsMonotoneD3 Ψ ∧ ∀ x, d3Eval Ψ x = f x := by
  let S := (Finset.univ.filter fun x : Cube n => f x = true).toList.map monoConeCNF
  refine ⟨S, ?_, fun x => ?_⟩
  · intro F hF
    rcases List.mem_map.mp hF with ⟨a, _, rfl⟩
    exact monoConeCNF_isMonotone a
  · cases hfx : f x
    · rw [← Bool.not_eq_true]
      intro h
      rcases List.any_eq_true.mp h with ⟨F, hF, hFx⟩
      rcases List.mem_map.mp hF with ⟨a, ha, rfl⟩
      have hfa : f a = true := (Finset.mem_filter.mp (Finset.mem_toList.mp ha)).2
      have hfx' : f x = true := monoConeCNF_oneSided hf hfa x hFx
      rw [hfx] at hfx'
      cases hfx'
    · refine List.any_eq_true.mpr ⟨monoConeCNF x, ?_, ?_⟩
      · exact List.mem_map.mpr ⟨x, Finset.mem_toList.mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hfx⟩), rfl⟩
      · exact (cnfEval_monoConeCNF_iff x x).mpr fun _ hi => hi

/-- `[Hir17-E5]` guard: if `f` takes the value `false` on at least one input, every one-sided
CNF `ϕ` for `f` has `1 ≤ ϕ.card`. -/
theorem oneSidedCNF_nonempty_of_exists_false {n : Nat} {f : Cube n → Bool}
    (hf0 : ∃ x0 : Cube n, f x0 = false) {ϕ : CNF n} (h1 : IsOneSidedCNF f ϕ) :
    1 ≤ ϕ.card := by
  by_contra hlt
  have h0 : ϕ = ∅ := Finset.card_eq_zero.mp (by omega)
  subst h0
  obtain ⟨x0, hx0⟩ := hf0
  have htrue : cnfEval (∅ : CNF n) x0 = true := by simp [cnfEval, cnfHolds]
  have hftrue : f x0 = true := h1 x0 htrue
  rw [hx0] at hftrue
  cases hftrue

/-- Admissible class `C : CNF n → Prop` covers `f` when every `x ∈ f⁻¹(1)` is accepted by some
one-sided CNF `ϕ` in `C`. -/
def ClassCovers {n : Nat} (C : CNF n → Prop) (f : Cube n → Bool) : Prop :=
  ∀ x : Cube n, f x = true → ∃ ϕ : CNF n, C ϕ ∧ IsOneSidedCNF f ϕ ∧ cnfEval ϕ x = true

/-- All CNFs cover any `f` via `pointCNF`. -/
theorem allCNF_classCovers {n : Nat} (f : Cube n → Bool) :
    ClassCovers (fun _ => True) f := fun x hx =>
  ⟨pointCNF x, trivial, fun y hy => ((cnfEval_pointCNF_iff x y).mp hy) ▸ hx,
    (cnfEval_pointCNF_iff x x).mpr rfl⟩

/-- Monotone CNFs cover any monotone `f` via `monoConeCNF`. -/
theorem monoCNF_classCovers {n : Nat} {f : Cube n → Bool} (hf : IsMonotone f) :
    ClassCovers IsMonotoneCNF f := fun x hx =>
  ⟨monoConeCNF x, monoConeCNF_isMonotone x, monoConeCNF_oneSided hf hx,
    (cnfEval_monoConeCNF_iff x x).mpr fun _ hi => hi⟩

/-- Every `ClassCovers C f` gives a `Depth3Formula n` in class `C` computing `f`. -/
theorem exists_depth3_computing_class {n : Nat} {C : CNF n → Prop} {f : Cube n → Bool}
    (hcov : ClassCovers C f) :
    ∃ Ψ : Depth3Formula n, (∀ F ∈ Ψ, C F) ∧ ∀ x, d3Eval Ψ x = f x := by
  let S : Finset (CNF n) := Finset.univ.filter fun F => C F ∧ IsOneSidedCNF f F
  refine ⟨S.toList, fun F hF => (Finset.mem_filter.mp (Finset.mem_toList.mp hF)).2.1, fun x => ?_⟩
  cases hfx : f x
  · rw [← Bool.not_eq_true]
    intro h
    rcases List.any_eq_true.mp h with ⟨F, hF, hFx⟩
    have h1 : IsOneSidedCNF f F := (Finset.mem_filter.mp (Finset.mem_toList.mp hF)).2.2
    have hx' : f x = true := h1 x hFx
    rw [hfx] at hx'
    cases hx'
  · obtain ⟨ϕ, hCϕ, h1ϕ, hϕx⟩ := hcov x hfx
    exact List.any_eq_true.mpr ⟨ϕ, Finset.mem_toList.mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCϕ, h1ϕ⟩), hϕx⟩

/-- For non-constant `f` and covering class `C`, `1 ≤ L3Class C f`. -/
theorem L3Class_pos_of_nonConst {n : Nat} {C : CNF n → Prop} {f : Cube n → Bool}
    (hcov : ClassCovers C f) (hnc : IsNonConst f) : 1 ≤ L3Class C f := by
  obtain ⟨Ψ, hΨC, hΨev⟩ := exists_depth3_computing_class hcov
  have hne : { k : Nat | ∃ Ψ : Depth3Formula n,
      (∀ F ∈ Ψ, C F) ∧ (∀ x, d3Eval Ψ x = f x) ∧ d3Size Ψ ≤ k }.Nonempty :=
    ⟨d3Size Ψ, Ψ, hΨC, hΨev, le_rfl⟩
  obtain ⟨S, _, hSev, hSsize⟩ := Nat.sInf_mem hne
  obtain ⟨x0, hx0⟩ := hnc.1
  obtain ⟨x1, hx1⟩ := hnc.2
  have hx1S : d3Eval S x1 = true := (hSev x1).trans hx1
  rcases List.any_eq_true.mp hx1S with ⟨F, hFS, _⟩
  have hF1 : IsOneSidedCNF f F := fun x hx => by
    rw [← hSev x]
    exact List.any_eq_true.mpr ⟨F, hFS, hx⟩
  have hFcard : 1 ≤ F.card := oneSidedCNF_nonempty_of_exists_false ⟨x0, hx0⟩ hF1
  have hle : F.card ≤ d3Size S := by
    dsimp only [d3Size]
    exact List.le_sum_of_mem (List.mem_map_of_mem hFS)
  exact hFcard.trans (hle.trans hSsize)

/-- For every non-constant `f : Cube n → Bool`, `1 ≤ L3 f`. -/
theorem L3_pos_of_nonConst {n : Nat} {f : Cube n → Bool} (hnc : IsNonConst f) : 1 ≤ L3 f :=
  L3Class_pos_of_nonConst (allCNF_classCovers f) hnc

/-- Probability distribution predicate on a finite type `U`. -/
def IsProbDist {U : Type*} [Fintype U] (μ : U → ℝ) : Prop :=
  (∀ u : U, 0 ≤ μ u) ∧ ∑ u : U, μ u = 1

/-- Uniform probability distribution on a nonempty finite type `U`. -/
noncomputable def unifDist (U : Type*) [Fintype U] : U → ℝ :=
  fun _ => (Fintype.card U : ℝ)⁻¹

/-- `unifDist U` is a probability distribution whenever `U` is nonempty. -/
theorem unifDist_isProbDist (U : Type*) [Fintype U] [Nonempty U] :
    IsProbDist (unifDist U) := by
  refine ⟨fun _ => inv_nonneg.mpr (Nat.cast_nonneg _), ?_⟩
  simp [unifDist]

/-- Support subtype `{x : Cube n // f x = true}` of `1`-inputs of `f`. -/
abbrev Support {n : Nat} (f : Cube n → Bool) := { x : Cube n // f x = true }

/-- One-sided correlation per size `Pr_{x ∼ μ}[ϕ(x) = 1] / |ϕ|` (with `0 / 0 := 0`). -/
noncomputable def corrPerSize {n : Nat} {f : Cube n → Bool}
    (μ : Support f → ℝ) (ϕ : CNF n) : ℝ :=
  if ϕ.card = 0 then 0
  else (∑ x : Support f, if cnfEval ϕ x.1 then μ x else 0) / (ϕ.card : ℝ)

/-- Maximum one-sided correlation per size `D_μ^C(f)` over an admissible subclass `C`. -/
noncomputable def maxCorrPerSizeClass {n : Nat} (C : CNF n → Prop) (f : Cube n → Bool)
    (μ : Support f → ℝ) : ℝ :=
  sSup { r : ℝ | ∃ ϕ : CNF n, C ϕ ∧ IsOneSidedCNF f ϕ ∧ r = corrPerSize μ ϕ }

/-- Minimum over all distributions `μ` on `f⁻¹(1)` of `D_μ^C(f)`. -/
noncomputable def minMaxCorrPerSizeClass {n : Nat} (C : CNF n → Prop) (f : Cube n → Bool) : ℝ :=
  sInf { d : ℝ | ∃ μ : Support f → ℝ, IsProbDist μ ∧ d = maxCorrPerSizeClass C f μ }

/-- Unconstrained CNF one-sided correlation per size `D_μ(f)`. -/
noncomputable def maxCorrPerSize {n : Nat} (f : Cube n → Bool) (μ : Support f → ℝ) : ℝ :=
  maxCorrPerSizeClass (fun _ => True) f μ

/-- Unconstrained CNF minimax one-sided correlation per size `D(f)`. -/
noncomputable def minMaxCorrPerSize {n : Nat} (f : Cube n → Bool) : ℝ :=
  minMaxCorrPerSizeClass (fun _ => True) f

/-- Monotone CNF one-sided correlation per size `D_μ^+(f)`. -/
noncomputable def maxCorrPerSizeMono {n : Nat} (f : Cube n → Bool) (μ : Support f → ℝ) : ℝ :=
  maxCorrPerSizeClass IsMonotoneCNF f μ

/-- Monotone CNF minimax one-sided correlation per size `D^+(f)`. -/
noncomputable def minMaxCorrPerSizeMono {n : Nat} (f : Cube n → Bool) : ℝ :=
  minMaxCorrPerSizeClass IsMonotoneCNF f

/-- Every admissible `ϕ` has `corrPerSize μ ϕ ≤ maxCorrPerSizeClass C f μ`. -/
theorem corrPerSize_le_maxCorrPerSizeClass {n : Nat} {C : CNF n → Prop} {f : Cube n → Bool}
    (μ : Support f → ℝ) {ϕ : CNF n} (hC : C ϕ) (h1 : IsOneSidedCNF f ϕ) :
    corrPerSize μ ϕ ≤ maxCorrPerSizeClass C f μ := by
  let S : Finset (CNF n) := Finset.univ.filter fun ψ => C ψ ∧ IsOneSidedCNF f ψ
  have hset : { r : ℝ | ∃ ψ : CNF n, C ψ ∧ IsOneSidedCNF f ψ ∧ r = corrPerSize μ ψ } =
      (S.image (corrPerSize μ) : Set ℝ) := by
    ext r
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_univ, true_and, S, and_assoc, eq_comm]
  rw [maxCorrPerSizeClass, hset]
  exact le_csSup (Finset.finite_toSet _).bddAbove
    (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC, h1⟩))

/-- `maxCorrPerSizeClass C f μ` is attained by a finite maximum over `{ϕ | C ϕ ∧ IsOneSidedCNF f ϕ}`. -/
theorem maxCorrPerSizeClass_attained {n : Nat} {C : CNF n → Prop} {f : Cube n → Bool}
    (hcov : ClassCovers C f) (hf1 : ∃ x1 : Cube n, f x1 = true) (μ : Support f → ℝ) :
    ∃ ϕ : CNF n, C ϕ ∧ IsOneSidedCNF f ϕ ∧
      maxCorrPerSizeClass C f μ = corrPerSize μ ϕ := by
  let S : Finset (CNF n) := Finset.univ.filter fun ϕ => C ϕ ∧ IsOneSidedCNF f ϕ
  obtain ⟨x1, hx1⟩ := hf1
  obtain ⟨ϕ₀, hC₀, h1₀, _⟩ := hcov x1 hx1
  have hSne : S.Nonempty := ⟨ϕ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC₀, h1₀⟩⟩
  obtain ⟨ϕ_max, hmem, hmax⟩ := S.exists_max_image (corrPerSize μ) hSne
  have hset : { r : ℝ | ∃ ϕ : CNF n, C ϕ ∧ IsOneSidedCNF f ϕ ∧ r = corrPerSize μ ϕ } =
      (S.image (corrPerSize μ) : Set ℝ) := by
    ext r
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_univ, true_and, S, and_assoc, eq_comm]
  refine ⟨ϕ_max, (Finset.mem_filter.mp hmem).2.1, (Finset.mem_filter.mp hmem).2.2, ?_⟩
  rw [maxCorrPerSizeClass, hset]
  refine le_antisymm ?_ (le_csSup (Finset.finite_toSet _).bddAbove (Finset.mem_image_of_mem _ hmem))
  refine csSup_le ⟨corrPerSize μ ϕ_max, Finset.mem_image_of_mem _ hmem⟩ ?_
  rintro r hr
  rcases Finset.mem_image.mp hr with ⟨ϕ, hϕS, rfl⟩
  exact hmax ϕ hϕS

/-- `maxCorrPerSizeClass C f μ` is strictly positive for any distribution `μ` and non-constant `f`. -/
theorem maxCorrPerSizeClass_pos {n : Nat} {C : CNF n → Prop} {f : Cube n → Bool}
    (hcov : ClassCovers C f) (hnc : IsNonConst f) {μ : Support f → ℝ} (hμ : IsProbDist μ) :
    0 < maxCorrPerSizeClass C f μ := by
  have hex : ∃ u : Support f, 0 < μ u := by
    by_contra hnone
    push Not at hnone
    have hle0 : ∑ u : Support f, μ u ≤ 0 := Finset.sum_nonpos fun u _ => hnone u
    linarith [hμ.2]
  obtain ⟨u, hu⟩ := hex
  obtain ⟨ϕ, hC, h1, hϕu⟩ := hcov u.1 u.2
  have hcard : 1 ≤ ϕ.card := oneSidedCNF_nonempty_of_exists_false hnc.1 h1
  have hcne : ϕ.card ≠ 0 := by omega
  have hnn : ∀ x : Support f, 0 ≤ (if cnfEval ϕ x.1 then μ x else 0) := fun x => by
    split_ifs <;> [exact hμ.1 x; exact le_rfl]
  have hsum : μ u ≤ ∑ x : Support f, if cnfEval ϕ x.1 then μ x else 0 := by
    have hsingle := Finset.single_le_sum (fun x _ => hnn x) (Finset.mem_univ u)
    simpa [hϕu] using hsingle
  have hcorr_pos : 0 < corrPerSize μ ϕ := by
    simp only [corrPerSize, hcne, ↓reduceIte]
    exact div_pos (lt_of_lt_of_le hu hsum) (by exact_mod_cast (by omega : 0 < ϕ.card))
  exact lt_of_lt_of_le hcorr_pos (corrPerSize_le_maxCorrPerSizeClass μ hC h1)

private theorem continuous_corrPerSize {n : Nat} {f : Cube n → Bool} (ϕ : CNF n) :
    Continuous (fun μ : Support f → ℝ => corrPerSize μ ϕ) := by
  dsimp only [corrPerSize]
  split_ifs
  · exact continuous_const
  · refine Continuous.div_const (continuous_finsetSum _ fun x _ => ?_) _
    by_cases hx : cnfEval ϕ x.1 = true
    · have hfun : (fun μ : Support f → ℝ => if cnfEval ϕ x.1 then μ x else 0) = fun μ => μ x := by
        ext μ; simp [hx]
      rw [hfun]
      fun_prop
    · have hfun : (fun μ : Support f → ℝ => if cnfEval ϕ x.1 then μ x else 0) = fun _ => 0 := by
        ext μ; simp [hx]
      rw [hfun]
      exact continuous_const

private noncomputable def maxCorrFoldr {n : Nat} (C : CNF n → Prop) (f : Cube n → Bool)
    (μ : Support f → ℝ) : ℝ :=
  ((Finset.univ.filter fun ϕ : CNF n => C ϕ ∧ IsOneSidedCNF f ϕ).toList.map
    fun ϕ => corrPerSize μ ϕ).foldr max 0

private theorem continuous_maxCorrFoldr {n : Nat} (C : CNF n → Prop) (f : Cube n → Bool) :
    Continuous (fun μ : Support f → ℝ => maxCorrFoldr C f μ) := by
  have hgen : ∀ (xs : List (CNF n)),
      Continuous (fun μ : Support f → ℝ => (xs.map fun ϕ => corrPerSize μ ϕ).foldr max 0) := by
    intro xs
    induction xs with
    | nil => simpa using continuous_const
    | cons a as ih =>
        simpa [List.map_cons, List.foldr_cons] using (continuous_corrPerSize a).max ih
  exact hgen _

private theorem maxCorrPerSizeClass_eq_foldr_max {n : Nat} {C : CNF n → Prop} {f : Cube n → Bool}
    (hcov : ClassCovers C f) (hnc : IsNonConst f) {μ : Support f → ℝ} (hμ : IsProbDist μ) :
    maxCorrPerSizeClass C f μ = maxCorrFoldr C f μ := by
  let L := (Finset.univ.filter fun ϕ : CNF n => C ϕ ∧ IsOneSidedCNF f ϕ).toList
  have hfold_eq : ∀ (xs : List (CNF n)), (∀ ϕ ∈ xs, 0 ≤ corrPerSize μ ϕ) →
      (xs.map fun ϕ => corrPerSize μ ϕ).foldr max 0 =
        sSup (insert 0 (xs.toFinset.image (corrPerSize μ) : Set ℝ)) := by
    intro xs
    induction xs with
    | nil => intro _; simp
    | cons a as ih =>
        intro hnn
        have hnn_as : ∀ ϕ ∈ as, 0 ≤ corrPerSize μ ϕ := fun ϕ hϕ => hnn ϕ (List.mem_cons_of_mem a hϕ)
        have ih' := ih hnn_as
        simp only [List.map_cons, List.foldr_cons]
        rw [ih']
        have hfin : (insert (0 : ℝ) ((as.toFinset.image (corrPerSize μ)) : Set ℝ)).Finite :=
          Set.Finite.insert _ (Finset.finite_toSet _)
        have hne : (insert (0 : ℝ) ((as.toFinset.image (corrPerSize μ)) : Set ℝ)).Nonempty :=
          ⟨0, Set.mem_insert 0 _⟩
        have hset : insert (0 : ℝ) (((a :: as).toFinset.image (corrPerSize μ)) : Set ℝ) =
            insert (corrPerSize μ a) (insert 0 (as.toFinset.image (corrPerSize μ) : Set ℝ)) := by
          ext r
          simp [List.toFinset_cons, Finset.image_insert, or_left_comm]
        rw [hset, csSup_insert hfin.bddAbove hne]
  have hnn : ∀ ϕ ∈ L, 0 ≤ corrPerSize μ ϕ := fun ϕ _ => by
    dsimp only [corrPerSize]
    split_ifs
    · exact le_rfl
    · refine div_nonneg (Finset.sum_nonneg fun u _ => ?_) (Nat.cast_nonneg _)
      split_ifs <;> [exact hμ.1 u; exact le_rfl]
  change maxCorrPerSizeClass C f μ = (L.map fun ϕ => corrPerSize μ ϕ).foldr max 0
  rw [hfold_eq L hnn]
  obtain ⟨ϕ_max, hC, h1, hmax⟩ := maxCorrPerSizeClass_attained hcov hnc.2 μ
  have hpos : 0 < maxCorrPerSizeClass C f μ := maxCorrPerSizeClass_pos hcov hnc hμ
  have hmem_L : ϕ_max ∈ L :=
    Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC, h1⟩)
  have hmem_S : maxCorrPerSizeClass C f μ ∈
      insert (0 : ℝ) (L.toFinset.image (corrPerSize μ) : Set ℝ) := by
    right
    rw [hmax]
    exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hmem_L)
  refine le_antisymm ?_ ?_
  · exact le_csSup (Set.Finite.insert _ (Finset.finite_toSet _)).bddAbove hmem_S
  · refine csSup_le ⟨0, Set.mem_insert 0 _⟩ ?_
    rintro r (rfl | hr)
    · exact hpos.le
    · rcases Finset.mem_image.mp (Finset.mem_coe.mp hr) with ⟨ϕ, hϕ, rfl⟩
      have hϕF := Finset.mem_filter.mp (Finset.mem_toList.mp (List.mem_toFinset.mp hϕ))
      exact corrPerSize_le_maxCorrPerSizeClass μ hϕF.2.1 hϕF.2.2

/-- Every probability distribution `μ` upper-bounds `minMaxCorrPerSizeClass C f`. -/
theorem minMaxCorrPerSizeClass_le {n : Nat} {C : CNF n → Prop} {f : Cube n → Bool}
    (hcov : ClassCovers C f) (hnc : IsNonConst f) {μ : Support f → ℝ} (hμ : IsProbDist μ) :
    minMaxCorrPerSizeClass C f ≤ maxCorrPerSizeClass C f μ := by
  refine csInf_le ⟨0, ?_⟩ ⟨μ, hμ, rfl⟩
  rintro d ⟨μ', hμ', rfl⟩
  exact (maxCorrPerSizeClass_pos hcov hnc hμ').le

/-- Minimax attainment: there exists an optimal distribution `μStar` on `f⁻¹(1)` realizing
`D^C(f) = D_{μStar}^C(f)`. -/
theorem minMaxCorrPerSizeClass_attained {n : Nat} {C : CNF n → Prop} {f : Cube n → Bool}
    (hcov : ClassCovers C f) (hnc : IsNonConst f) :
    ∃ μStar : Support f → ℝ, IsProbDist μStar ∧
      maxCorrPerSizeClass C f μStar = minMaxCorrPerSizeClass C f := by
  obtain ⟨x1, hx1⟩ := hnc.2
  have : Nonempty (Support f) := ⟨⟨x1, hx1⟩⟩
  let Δ : Set (Support f → ℝ) := { μ | IsProbDist μ }
  have hΔne : Δ.Nonempty := ⟨unifDist (Support f), unifDist_isProbDist (Support f)⟩
  have hΔsub : Δ ⊆ Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1) := by
    intro μ hμ u _
    refine ⟨hμ.1 u, ?_⟩
    have hsingle := Finset.single_le_sum (fun v _ => hμ.1 v) (Finset.mem_univ u)
    linarith [hμ.2]
  have hΔclosed : IsClosed Δ := by
    have h1 : IsClosed { μ : Support f → ℝ | ∀ u, 0 ≤ μ u } := by
      have heq : { μ : Support f → ℝ | ∀ u, 0 ≤ μ u } = ⋂ u, { μ | 0 ≤ μ u } := by
        ext μ; simp
      rw [heq]
      exact isClosed_iInter fun u => isClosed_le continuous_const (continuous_apply u)
    have h2 : IsClosed { μ : Support f → ℝ | ∑ u : Support f, μ u = 1 } :=
      isClosed_eq (by fun_prop : Continuous fun μ : Support f → ℝ => ∑ u, μ u) continuous_const
    exact h1.inter h2
  have hΔcomp : IsCompact Δ :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hΔclosed hΔsub
  obtain ⟨μStar, hμStar, hmin⟩ :=
    hΔcomp.exists_isMinOn hΔne (continuous_maxCorrFoldr C f).continuousOn
  refine ⟨μStar, hμStar, le_antisymm ?_ (minMaxCorrPerSizeClass_le hcov hnc hμStar)⟩
  refine le_csInf ⟨maxCorrPerSizeClass C f μStar, μStar, hμStar, rfl⟩ ?_
  rintro d ⟨μ, hμ, rfl⟩
  rw [maxCorrPerSizeClass_eq_foldr_max hcov hnc hμStar, maxCorrPerSizeClass_eq_foldr_max hcov hnc hμ]
  exact hmin hμ

private theorem finset_sum_toFinset_le {α : Type*} [DecidableEq α]
    (xs : List α) (g : α → Nat) :
    ∑ a ∈ xs.toFinset, g a ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a as ih =>
      simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
      by_cases ha : a ∈ as.toFinset
      · rw [Finset.insert_eq_of_mem ha]
        omega
      · rw [Finset.sum_insert ha]
        omega

private theorem finset_sum_eq_toList_map_sum {α : Type*} [DecidableEq α]
    (S : Finset α) (f : α → Nat) : (S.toList.map f).sum = ∑ a ∈ S, f a := by
  have hnd : S.toList.Nodup := S.nodup_toList
  have hgen : ∀ (L : List α), L.Nodup → (L.map f).sum = ∑ a ∈ L.toFinset, f a := by
    intro L hL
    induction L with
    | nil => simp
    | cons a as ih =>
        rcases List.nodup_cons.mp hL with ⟨ha, has⟩
        have ha' : a ∉ as.toFinset := by simpa using ha
        simp [List.toFinset_cons, Finset.sum_insert ha', ih has]
  exact (hgen S.toList hnd).trans (by simp)

/-- Lower bound: `(maxCorrPerSizeClass C f μ)⁻¹ ≤ L3Class C f` for any distribution `μ`. -/
theorem inv_maxCorrPerSizeClass_le_L3Class {n : Nat} {C : CNF n → Prop} {f : Cube n → Bool}
    (hcov : ClassCovers C f) (hnc : IsNonConst f) {μ : Support f → ℝ} (hμ : IsProbDist μ) :
    (maxCorrPerSizeClass C f μ)⁻¹ ≤ (L3Class C f : ℝ) := by
  have hpos : 0 < maxCorrPerSizeClass C f μ := maxCorrPerSizeClass_pos hcov hnc hμ
  obtain ⟨Ψ0, hΨ0C, hΨ0ev⟩ := exists_depth3_computing_class hcov
  have hne : { k : Nat | ∃ Ψ : Depth3Formula n,
      (∀ F ∈ Ψ, C F) ∧ (∀ x, d3Eval Ψ x = f x) ∧ d3Size Ψ ≤ k }.Nonempty :=
    ⟨d3Size Ψ0, Ψ0, hΨ0C, hΨ0ev, le_rfl⟩
  obtain ⟨S, hSC, hSev, hSsize⟩ := Nat.sInf_mem hne
  have hcov_S : (1 : ℝ) ≤ ∑ F ∈ S.toFinset, ∑ x : Support f, if cnfEval F x.1 then μ x else 0 := by
    calc
      (1 : ℝ) = ∑ x : Support f, μ x := hμ.2.symm
      _ ≤ ∑ x : Support f, ∑ F ∈ S.toFinset, (if cnfEval F x.1 then μ x else 0) := by
            refine Finset.sum_le_sum fun x _ => ?_
            have hxS : d3Eval S x.1 = true := (hSev x.1).trans x.2
            rcases List.any_eq_true.mp hxS with ⟨F, hFS, hFx⟩
            have hmem : F ∈ S.toFinset := List.mem_toFinset.mpr hFS
            have hnnG : ∀ G : CNF n, 0 ≤ (if cnfEval G x.1 then μ x else 0) := fun G => by
              split_ifs <;> [exact hμ.1 x; exact le_rfl]
            have hle := Finset.single_le_sum (fun G _ => hnnG G) hmem
            simpa [hFx] using hle
      _ = ∑ F ∈ S.toFinset, ∑ x : Support f, (if cnfEval F x.1 then μ x else 0) :=
            Finset.sum_comm
  have hle_sum : (1 : ℝ) ≤ ∑ F ∈ S.toFinset, maxCorrPerSizeClass C f μ * (F.card : ℝ) := by
    refine hcov_S.trans (Finset.sum_le_sum fun F hF => ?_)
    have hFC : C F := hSC F (List.mem_toFinset.mp hF)
    have hF1 : IsOneSidedCNF f F := fun x hx => by
      rw [← hSev x]
      exact List.any_eq_true.mpr ⟨F, List.mem_toFinset.mp hF, hx⟩
    have hFcard : 1 ≤ F.card := oneSidedCNF_nonempty_of_exists_false hnc.1 hF1
    have hcne : F.card ≠ 0 := by omega
    have hcorr := corrPerSize_le_maxCorrPerSizeClass μ hFC hF1
    simp only [corrPerSize, hcne, ↓reduceIte] at hcorr
    have hFpos : (0 : ℝ) < (F.card : ℝ) := by exact_mod_cast hFcard
    exact (div_le_iff₀ hFpos).mp hcorr
  have hsum_size : ∑ F ∈ S.toFinset, (F.card : ℝ) ≤ (L3Class C f : ℝ) := by
    have hL : ∑ F ∈ S.toFinset, F.card ≤ d3Size S := finset_sum_toFinset_le S Finset.card
    have hcast : ((∑ F ∈ S.toFinset, F.card : Nat) : ℝ) ≤ (d3Size S : ℝ) := by exact_mod_cast hL
    have hL3 : d3Size S = L3Class C f := Nat.le_antisymm hSsize (L3Class_le_d3Size hSC hSev)
    rw [hL3] at hcast
    simpa using hcast
  have h1_le : (1 : ℝ) ≤ maxCorrPerSizeClass C f μ * (L3Class C f : ℝ) := by
    calc
      (1 : ℝ) ≤ ∑ F ∈ S.toFinset, maxCorrPerSizeClass C f μ * (F.card : ℝ) := hle_sum
      _ = maxCorrPerSizeClass C f μ * ∑ F ∈ S.toFinset, (F.card : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ maxCorrPerSizeClass C f μ * (L3Class C f : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_size hpos.le
  calc
    (maxCorrPerSizeClass C f μ)⁻¹ = 1 * (maxCorrPerSizeClass C f μ)⁻¹ := (one_mul _).symm
    _ ≤ (maxCorrPerSizeClass C f μ * (L3Class C f : ℝ)) * (maxCorrPerSizeClass C f μ)⁻¹ :=
        mul_le_mul_of_nonneg_right h1_le (inv_nonneg.mpr hpos.le)
    _ = (L3Class C f : ℝ) := by
        rw [mul_comm (maxCorrPerSizeClass C f μ) _, mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]

/-- `0 < minMaxCorrPerSizeClass C f` for every non-constant `f` and covering class `C`. -/
theorem minMaxCorrPerSizeClass_pos {n : Nat} {C : CNF n → Prop} {f : Cube n → Bool}
    (hcov : ClassCovers C f) (hnc : IsNonConst f) :
    0 < minMaxCorrPerSizeClass C f := by
  obtain ⟨μStar, hμStar, hmin⟩ := minMaxCorrPerSizeClass_attained hcov hnc
  rw [← hmin]
  exact maxCorrPerSizeClass_pos hcov hnc hμStar

/-- **General Class Duality (`Hir17` `Theorem 6` in class-indexed form):**
For every non-constant `f : Cube n → Bool` and covering class `C : CNF n → Prop`,
`(D^C(f))⁻¹ ≤ L_3^C(f) ≤ (1 + n · ln 2) · (D^C(f))⁻¹`. -/
theorem hir17_theorem_6_class_duality {n : Nat} {C : CNF n → Prop} {f : Cube n → Bool}
    (hcov : ClassCovers C f) (hnc : IsNonConst f) :
    (minMaxCorrPerSizeClass C f)⁻¹ ≤ (L3Class C f : ℝ) ∧
    (L3Class C f : ℝ) ≤ (1 + (n : ℝ) * Real.log 2) * (minMaxCorrPerSizeClass C f)⁻¹ := by
  obtain ⟨μStar, hμStar, hmin⟩ := minMaxCorrPerSizeClass_attained hcov hnc
  have hDpos : 0 < minMaxCorrPerSizeClass C f := minMaxCorrPerSizeClass_pos hcov hnc
  have hlb : (minMaxCorrPerSizeClass C f)⁻¹ ≤ (L3Class C f : ℝ) := by
    rw [← hmin]
    exact inv_maxCorrPerSizeClass_le_L3Class hcov hnc hμStar
  refine ⟨hlb, ?_⟩
  let Q := { ϕ : CNF n // C ϕ ∧ IsOneSidedCNF f ϕ }
  let mem : Support f → Q → Prop := fun u q => cnfEval q.1 u.1 = true
  let cost : Q → Nat := fun q => q.1.card
  have hcost : ∀ q : Q, 1 ≤ cost q := fun q => oneSidedCNF_nonempty_of_exists_false hnc.1 q.2.2
  have hfull : ∀ u : Support f, ∃ q : Q, mem u q := fun u => by
    obtain ⟨ϕ, hCϕ, h1ϕ, hϕu⟩ := hcov u.1 u.2
    exact ⟨⟨ϕ, hCϕ, h1ϕ⟩, hϕu⟩
  -- 1. `L3Class C f ≤ weightedCoverNum mem cost`
  have hL3_le_cov : L3Class C f ≤ weightedCoverNum mem cost := by
    obtain ⟨S, hS, hScost⟩ := weightedCoverNum_achievable cost hfull
    let Ψ : Depth3Formula n := S.toList.map Subtype.val
    have hΨC : ∀ F ∈ Ψ, C F := by
      intro F hF
      rcases List.mem_map.mp hF with ⟨q, _, rfl⟩
      exact q.2.1
    have hΨev : ∀ x, d3Eval Ψ x = f x := by
      intro x
      cases hfx : f x
      · rw [← Bool.not_eq_true]
        intro h
        rcases List.any_eq_true.mp h with ⟨F, hF, hFx⟩
        rcases List.mem_map.mp hF with ⟨q, _, rfl⟩
        have hx' : f x = true := q.2.2 x hFx
        rw [hfx] at hx'
        cases hx'
      · obtain ⟨q, hqS, hqx⟩ := hS ⟨x, hfx⟩
        exact List.any_eq_true.mpr
          ⟨q.1, List.mem_map.mpr ⟨q, Finset.mem_toList.mpr hqS, rfl⟩, hqx⟩
    have hΨsize : d3Size Ψ = weightedCoverNum mem cost := by
      rw [← hScost]
      dsimp only [d3Size, Ψ, cost]
      rw [List.map_map]
      exact finset_sum_eq_toList_map_sum S (fun q => q.1.card)
    rw [← hΨsize]
    exact L3Class_le_d3Size hΨC hΨev
  -- 2. `weightedFracDualLP mem cost ≤ (minMaxCorrPerSizeClass C f)⁻¹`
  have hdual_le : weightedFracDualLP mem cost ≤ (minMaxCorrPerSizeClass C f)⁻¹ := by
    obtain ⟨y, hy, hysum⟩ := weighted_lp_fracDual_attained cost hfull
    have hVge : (1 : ℝ) ≤ weightedFracDualLP mem cost := by
      obtain ⟨x1, hx1⟩ := hnc.2
      let u₀ : Support f := ⟨x1, hx1⟩
      let y₀ : Support f → ℝ := Pi.single u₀ 1
      have hy₀ : IsWeightedFracDual mem cost y₀ := by
        refine ⟨fun u => by by_cases hu : u = u₀ <;> simp [y₀, hu], fun q => ?_⟩
        have hq1 : (1 : ℝ) ≤ (cost q : ℝ) := by exact_mod_cast hcost q
        rw [Finset.sum_filter]
        refine (Finset.sum_le_sum (g := y₀) fun u _ => ?_).trans ?_
        · by_cases hmq : mem u q
          · simp [hmq]
          · simp [hmq]
            by_cases hu : u = u₀ <;> simp [y₀, hu]
        · simp [y₀, hq1]
      have hsum0 : ∑ u : Support f, y₀ u = 1 := by simp [y₀]
      simpa [hsum0] using weighted_lp_sum_le_fracDual hfull hy₀
    set V : ℝ := weightedFracDualLP mem cost
    have hVpos : 0 < V := lt_of_lt_of_le zero_lt_one hVge
    let μ : Support f → ℝ := fun u => V⁻¹ * y u
    have hμ : IsProbDist μ := by
      refine ⟨fun u => mul_nonneg (inv_nonneg.mpr hVpos.le) (hy.1 u), ?_⟩
      calc
        ∑ u : Support f, V⁻¹ * y u = V⁻¹ * ∑ u : Support f, y u := (Finset.mul_sum _ _ _).symm
        _ = V⁻¹ * V := by rw [hysum]
        _ = 1 := inv_mul_cancel₀ hVpos.ne'
    have hmax_le : maxCorrPerSizeClass C f μ ≤ V⁻¹ := by
      obtain ⟨ϕ, hCϕ, h1ϕ, hmax_eq⟩ := maxCorrPerSizeClass_attained hcov hnc.2 μ
      rw [hmax_eq]
      let q : Q := ⟨ϕ, hCϕ, h1ϕ⟩
      have hcq1 : 1 ≤ ϕ.card := oneSidedCNF_nonempty_of_exists_false hnc.1 h1ϕ
      have hcq_ne : ϕ.card ≠ 0 := by omega
      have hcq_pos : (0 : ℝ) < (ϕ.card : ℝ) := by exact_mod_cast hcq1
      simp only [corrPerSize, hcq_ne, ↓reduceIte, div_le_iff₀ hcq_pos]
      have hyq : ∑ u : Support f, (if cnfEval ϕ u.1 then y u else 0) ≤ (ϕ.card : ℝ) := by
        have h2 := hy.2 q
        rw [Finset.sum_filter] at h2
        simpa [mem, q] using h2
      calc
        ∑ u : Support f, (if cnfEval ϕ u.1 then μ u else 0)
            = V⁻¹ * ∑ u : Support f, (if cnfEval ϕ u.1 then y u else 0) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ => ?_
              by_cases hu : cnfEval ϕ u.1 = true
              · simp [hu, μ]
              · simp [hu]
        _ ≤ V⁻¹ * (ϕ.card : ℝ) := mul_le_mul_of_nonneg_left hyq (inv_nonneg.mpr hVpos.le)
    have hD_le : minMaxCorrPerSizeClass C f ≤ V⁻¹ :=
      (minMaxCorrPerSizeClass_le hcov hnc hμ).trans hmax_le
    calc
      V = (V⁻¹)⁻¹ := (inv_inv V).symm
      _ ≤ (minMaxCorrPerSizeClass C f)⁻¹ := inv_anti₀ hDpos hD_le
  -- 3. Combine with Chvátal–Lovász (`weighted_lovasz_setCover_integrality_gap`) and LP strong duality
  have hgap := weighted_lovasz_setCover_integrality_gap hcost hfull
  have hstrong := weighted_lp_strong_duality hcost hfull
  have hcard_le : Fintype.card (Support f) ≤ 2 ^ n := by
    calc
      Fintype.card (Support f) ≤ Fintype.card (Cube n) := Fintype.card_subtype_le _
      _ = 2 ^ n := by simp [Fintype.card_bool, Fintype.card_fin]
  have hUpos : 0 < Fintype.card (Support f) := by
    obtain ⟨x1, hx1⟩ := hnc.2
    exact Fintype.card_pos_iff.mpr ⟨⟨x1, hx1⟩⟩
  have hlog_le : Real.log (Fintype.card (Support f)) ≤ (n : ℝ) * Real.log 2 := by
    have h1 : Real.log (Fintype.card (Support f)) ≤ Real.log ((2 : ℝ) ^ n) := by
      apply Real.log_le_log (Nat.cast_pos.mpr hUpos)
      exact_mod_cast hcard_le
    simpa [Real.log_pow] using h1
  have hfc_nn : 0 ≤ weightedFracCoverLP mem cost := weighted_lp_fracCover_nonneg mem cost
  calc
    (L3Class C f : ℝ) ≤ (weightedCoverNum mem cost : ℝ) := by exact_mod_cast hL3_le_cov
    _ ≤ weightedFracCoverLP mem cost * (1 + Real.log (Fintype.card (Support f))) := hgap
    _ ≤ weightedFracCoverLP mem cost * (1 + (n : ℝ) * Real.log 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hfc_nn
    _ = (1 + (n : ℝ) * Real.log 2) * weightedFracDualLP mem cost := by rw [hstrong, mul_comm]
    _ ≤ (1 + (n : ℝ) * Real.log 2) * (minMaxCorrPerSizeClass C f)⁻¹ := by
        refine mul_le_mul_of_nonneg_left hdual_le ?_
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        linarith [mul_nonneg hn0 hlog2]

/-- **`Hir17` Theorem 6 (General Depth-3 Formula / One-Sided CNF Duality):**
For every non-constant Boolean function `f : Cube n → Bool`,
`(D(f))⁻¹ ≤ L_3(f) ≤ (1 + n · ln 2) · (D(f))⁻¹`. -/
theorem hir17_theorem_6_duality {n : Nat} {f : Cube n → Bool} (hnc : IsNonConst f) :
    (minMaxCorrPerSize f)⁻¹ ≤ (L3 f : ℝ) ∧
    (L3 f : ℝ) ≤ (1 + (n : ℝ) * Real.log 2) * (minMaxCorrPerSize f)⁻¹ :=
  hir17_theorem_6_class_duality (allCNF_classCovers f) hnc

/-- **`Hir17` Theorem 6 (Monotone Depth-3 Formula / Monotone CNF Duality):**
For every non-constant monotone Boolean function `f : Cube n → Bool`,
`(D^+(f))⁻¹ ≤ L_3^+(f) ≤ (1 + n · ln 2) · (D^+(f))⁻¹`. -/
theorem hir17_theorem_6_monotone_duality {n : Nat} {f : Cube n → Bool}
    (hf : IsMonotone f) (hnc : IsNonConst f) :
    (minMaxCorrPerSizeMono f)⁻¹ ≤ (L3Plus f : ℝ) ∧
    (L3Plus f : ℝ) ≤ (1 + (n : ℝ) * Real.log 2) * (minMaxCorrPerSizeMono f)⁻¹ :=
  hir17_theorem_6_class_duality (monoCNF_classCovers hf) hnc

/-- **Comparison with KKN's `KW_f` Formula-Size LP (`kkn_nonmonotone_fracCover_le_2n`):**
Whereas KKN's fractional rectangle cover of `KW_f` hits an exact `2n` barrier for every Boolean
function (`fracCover (kwCommRel f) ≤ 2n`), Hirahara's one-sided CNF set-cover LP in Theorem 6
captures `L_3(f)` up to `1 + n ln 2` for every non-constant `f`. -/
theorem kkn_kw_cover_vs_hir17_duality {n : Nat} {f : Cube n → Bool} (hnc : IsNonConst f) :
    (fracCover (kwCommRel f) ≤ (2 * n : ℝ) ∧
      fracCover (kwCommRel f) ≤ (minDeMorganLeafSize f : ℝ)) ∧
    ((minMaxCorrPerSize f)⁻¹ ≤ (L3 f : ℝ) ∧
      (L3 f : ℝ) ≤ (1 + (n : ℝ) * Real.log 2) * (minMaxCorrPerSize f)⁻¹) :=
  ⟨⟨(kkn_nonmonotone_fracCover_le_2n f).2, (kkn_formula_size_ge_fracCover f).1.trans
      (Nat.cast_le.mpr (kkn_formula_size_ge_fracCover f).2.1)⟩,
    hir17_theorem_6_duality hnc⟩

end Depth3FormulasAndDuality

/-! ## Section 3: Symmetry Averaging & Hard Distributions (`Lemma 7`, `Cor 8–11`, `Prop 10`) -/

section HardDistributions

/-- **`Hir17` Lemma 7 (Group Symmetry Averaging for Hard Distributions):**
If a finite group `G` acts on `Cube n` preserving `f` and an admissible CNF class `C` (with
`|ϕ_g| ≤ |ϕ|`), then there exists a `G`-invariant distribution `μ` on `Support f` achieving
`D_μ^C(f) = D^C(f)`. -/
theorem hir17_lemma_7_symmetry_averaging {n : Nat} {C : CNF n → Prop} {f : Cube n → Bool}
    (hcov : ClassCovers C f) (hnc : IsNonConst f)
    (G : Type*) [Fintype G] [Group G] (act : G →* Equiv.Perm (Cube n))
    (hf_inv : ∀ g : G, ∀ x : Cube n, f (act g x) = f x)
    (hC_inv : ∀ (g : G) (ϕ : CNF n), C ϕ → IsOneSidedCNF f ϕ →
      ∃ ϕg : CNF n, C ϕg ∧ IsOneSidedCNF f ϕg ∧ ϕg.card ≤ ϕ.card ∧
        ∀ x : Cube n, cnfEval ϕ x = cnfEval ϕg (act g x)) :
    ∃ μ : Support f → ℝ, IsProbDist μ ∧
      (∀ (g : G) (u : Support f),
        μ ⟨act g u.1, (hf_inv g u.1).trans u.2⟩ = μ u) ∧
      maxCorrPerSizeClass C f μ = minMaxCorrPerSizeClass C f := by
  obtain ⟨μStar, hμStar, hopt⟩ := minMaxCorrPerSizeClass_attained hcov hnc
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let actSup (g : G) : Equiv.Perm (Support f) :=
    { toFun := fun u => ⟨act g u.1, (hf_inv g u.1).trans u.2⟩
      invFun := fun u => ⟨act g⁻¹ u.1, (hf_inv g⁻¹ u.1).trans u.2⟩
      left_inv := fun u => Subtype.ext (by
        change act g⁻¹ (act g u.1) = u.1
        rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply])
      right_inv := fun u => Subtype.ext (by
        change act g (act g⁻¹ u.1) = u.1
        rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply]) }
  let μ : Support f → ℝ := fun u => (Fintype.card G : ℝ)⁻¹ * ∑ g : G, μStar (actSup g u)
  have hμProb : IsProbDist μ := by
    refine ⟨fun u => mul_nonneg (inv_nonneg.mpr hGpos.le)
      (Finset.sum_nonneg fun g _ => hμStar.1 _), ?_⟩
    calc
      ∑ u : Support f, (Fintype.card G : ℝ)⁻¹ * ∑ g : G, μStar (actSup g u)
          = (Fintype.card G : ℝ)⁻¹ * ∑ g : G, ∑ u : Support f, μStar (actSup g u) := by
            rw [← Finset.mul_sum, Finset.sum_comm]
      _ = (Fintype.card G : ℝ)⁻¹ * ∑ _g : G, (1 : ℝ) := by
            congr 1
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [Fintype.sum_equiv (actSup g) _ (fun v => μStar v) (fun _ => rfl)]
            exact hμStar.2
      _ = 1 := by simp
  have hμInv : ∀ (h : G) (u : Support f),
      μ ⟨act h u.1, (hf_inv h u.1).trans u.2⟩ = μ u := by
    intro h u
    dsimp only [μ]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g => ?_
    congr 1
    apply Subtype.ext
    change act g (act h u.1) = act (g * h) u.1
    rw [map_mul, Equiv.Perm.mul_apply]
  have hle : maxCorrPerSizeClass C f μ ≤ minMaxCorrPerSizeClass C f := by
    obtain ⟨ϕ, hCϕ, h1ϕ, hmax_eq⟩ := maxCorrPerSizeClass_attained hcov hnc.2 μ
    rw [hmax_eq, ← hopt]
    have hcard : 1 ≤ ϕ.card := oneSidedCNF_nonempty_of_exists_false hnc.1 h1ϕ
    have hcne : ϕ.card ≠ 0 := by omega
    have hcpos : (0 : ℝ) < (ϕ.card : ℝ) := by exact_mod_cast hcard
    simp only [corrPerSize, hcne, ↓reduceIte, div_le_iff₀ hcpos]
    calc
      ∑ u : Support f, (if cnfEval ϕ u.1 then μ u else 0)
          = (Fintype.card G : ℝ)⁻¹ * ∑ g : G,
              ∑ u : Support f, (if cnfEval ϕ u.1 then μStar (actSup g u) else 0) := by
            have hite : ∀ u : Support f, (if cnfEval ϕ u.1 then μ u else 0) =
                (Fintype.card G : ℝ)⁻¹ * ∑ g : G,
                  (if cnfEval ϕ u.1 then μStar (actSup g u) else 0) := fun u => by
              by_cases hu : cnfEval ϕ u.1 = true <;> simp [hu, μ]
            simp_rw [hite, ← Finset.mul_sum]
            congr 1
            exact Finset.sum_comm
      _ ≤ (Fintype.card G : ℝ)⁻¹ * ∑ _g : G,
            (maxCorrPerSizeClass C f μStar * (ϕ.card : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ => ?_)
              (inv_nonneg.mpr hGpos.le)
            obtain ⟨ϕg, hCϕg, h1ϕg, hcard_le, hev⟩ := hC_inv g ϕ hCϕ h1ϕ
            have hrew : ∑ u : Support f, (if cnfEval ϕ u.1 then μStar (actSup g u) else 0) =
                ∑ y : Support f, (if cnfEval ϕg y.1 then μStar y else 0) := by
              refine Fintype.sum_equiv (actSup g) _ _ fun u => ?_
              change (if cnfEval ϕ u.1 then μStar (actSup g u) else 0) =
                if cnfEval ϕg (act g u.1) then μStar (actSup g u) else 0
              rw [hev u.1]
            rw [hrew]
            have hcorr := corrPerSize_le_maxCorrPerSizeClass μStar hCϕg h1ϕg
            have hcg1 : 1 ≤ ϕg.card := oneSidedCNF_nonempty_of_exists_false hnc.1 h1ϕg
            have hcg_ne : ϕg.card ≠ 0 := by omega
            have hcg_pos : (0 : ℝ) < (ϕg.card : ℝ) := by exact_mod_cast hcg1
            simp only [corrPerSize, hcg_ne, ↓reduceIte, div_le_iff₀ hcg_pos] at hcorr
            have hDnn : 0 ≤ maxCorrPerSizeClass C f μStar :=
              (maxCorrPerSizeClass_pos hcov hnc hμStar).le
            have hle_c : (ϕg.card : ℝ) ≤ (ϕ.card : ℝ) := by exact_mod_cast hcard_le
            exact hcorr.trans (mul_le_mul_of_nonneg_left hle_c hDnn)
      _ = maxCorrPerSizeClass C f μStar * (ϕ.card : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hGpos.ne']
  exact ⟨μ, hμProb, hμInv, le_antisymm hle (minMaxCorrPerSizeClass_le hcov hnc hμProb)⟩

/-- Coordinate permutation action `π • x := fun i => x (π.symm i)` as a group homomorphism
`Equiv.Perm (Fin n) →* Equiv.Perm (Cube n)`. -/
def coordPermAction (n : Nat) : Equiv.Perm (Fin n) →* Equiv.Perm (Cube n) where
  toFun π :=
    { toFun := fun x i => x (π.symm i)
      invFun := fun x i => x (π i)
      left_inv := fun x => funext fun i => by simp
      right_inv := fun x => funext fun i => by simp }
  map_one' := Equiv.ext fun _ => funext fun _ => rfl
  map_mul' := fun p1 p2 => Equiv.ext fun x => funext fun i => by
    change x (p2.symm (p1.symm i)) = x ((p1 * p2)⁻¹ i)
    rw [mul_inv_rev, Equiv.Perm.mul_apply]
    rfl

/-- Map a literal along a variable permutation `π`. -/
def permLit {n : Nat} (π : Equiv.Perm (Fin n)) (l : Lit n) : Lit n :=
  ⟨π l.var, l.val⟩

/-- `permLit π` is injective. -/
theorem permLit_injective {n : Nat} (π : Equiv.Perm (Fin n)) :
    Function.Injective (permLit π) := by
  rintro ⟨v₁, b₁⟩ ⟨v₂, b₂⟩ h
  simp only [permLit, Lit.mk.injEq] at h
  exact congrArg₂ Lit.mk (π.injective h.1) h.2

/-- Map a clause along `π`. -/
def permClause {n : Nat} (π : Equiv.Perm (Fin n)) (C : Clause n) : Clause n :=
  C.image (permLit π)

/-- `permClause π` is injective. -/
theorem permClause_injective {n : Nat} (π : Equiv.Perm (Fin n)) :
    Function.Injective (permClause π) := by
  intro C₁ C₂ h
  ext l
  have hl : permLit π l ∈ permClause π C₁ ↔ permLit π l ∈ permClause π C₂ := by rw [h]
  simp only [permClause, Finset.mem_image] at hl
  constructor
  · intro hl1
    rcases hl.mp ⟨l, hl1, rfl⟩ with ⟨l', hl'2, heq⟩
    exact (permLit_injective π heq) ▸ hl'2
  · intro hl2
    rcases hl.mpr ⟨l, hl2, rfl⟩ with ⟨l', hl'1, heq⟩
    exact (permLit_injective π heq) ▸ hl'1

/-- Map a CNF along `π`. -/
def permCNF {n : Nat} (π : Equiv.Perm (Fin n)) (ϕ : CNF n) : CNF n :=
  ϕ.image (permClause π)

/-- `(permCNF π ϕ).card = ϕ.card`. -/
theorem permCNF_card {n : Nat} (π : Equiv.Perm (Fin n)) (ϕ : CNF n) :
    (permCNF π ϕ).card = ϕ.card :=
  Finset.card_image_of_injective ϕ (permClause_injective π)

/-- `permCNF π` preserves monotonicity of CNFs. -/
theorem permCNF_isMonotone {n : Nat} (π : Equiv.Perm (Fin n)) {ϕ : CNF n}
    (hϕ : IsMonotoneCNF ϕ) : IsMonotoneCNF (permCNF π ϕ) := by
  intro C' hC' l' hl'
  rcases Finset.mem_image.mp hC' with ⟨C, hC, rfl⟩
  rcases Finset.mem_image.mp hl' with ⟨l, hl, rfl⟩
  exact hϕ C hC l hl

/-- Evaluating `permCNF π ϕ` at `coordPermAction n π x` equals `cnfEval ϕ x`. -/
theorem cnfEval_permCNF {n : Nat} (π : Equiv.Perm (Fin n)) (ϕ : CNF n) (x : Cube n) :
    cnfEval ϕ x = cnfEval (permCNF π ϕ) (coordPermAction n π x) := by
  simp only [cnfEval, decide_eq_decide]
  constructor
  · intro h C' hC'
    rcases Finset.mem_image.mp hC' with ⟨C, hC, rfl⟩
    obtain ⟨l, hlC, hlx⟩ := h C hC
    refine ⟨permLit π l, Finset.mem_image_of_mem _ hlC, ?_⟩
    simpa [coordPermAction, permLit] using hlx
  · intro h C hC
    obtain ⟨l', hl', hl'x⟩ := h (permClause π C) (Finset.mem_image_of_mem _ hC)
    rcases Finset.mem_image.mp hl' with ⟨l, hlC, rfl⟩
    refine ⟨l, hlC, ?_⟩
    simpa [coordPermAction, permLit] using hl'x

private theorem exists_perm_of_hammingWeight_eq {n : Nat} {x y : Cube n}
    (hxy : hammingWeight x = hammingWeight y) :
    ∃ π : Equiv.Perm (Fin n), coordPermAction n π x = y := by
  let Sx : Finset (Fin n) := Finset.univ.filter fun i : Fin n => x i = true
  let Sy : Finset (Fin n) := Finset.univ.filter fun i : Fin n => y i = true
  have hS : Sx.card = Sy.card := hxy
  have hSc : Sxᶜ.card = Syᶜ.card := by
    rw [Finset.card_compl, Finset.card_compl, hS]
  let eT : ↥Sx ≃ ↥Sy := Sx.equivFin.trans ((finCongr hS).trans Sy.equivFin.symm)
  let eF : ↥(Sxᶜ) ≃ ↥(Syᶜ) := (Sxᶜ).equivFin.trans ((finCongr hSc).trans (Syᶜ).equivFin.symm)
  let π : Equiv.Perm (Fin n) :=
    { toFun := fun i => if hi : i ∈ Sx then (eT ⟨i, hi⟩).1 else (eF ⟨i, Finset.mem_compl.mpr hi⟩).1
      invFun := fun j => if hj : j ∈ Sy then (eT.symm ⟨j, hj⟩).1 else (eF.symm ⟨j, Finset.mem_compl.mpr hj⟩).1
      left_inv := fun i => by
        by_cases hi : i ∈ Sx
        · have hi' : (eT ⟨i, hi⟩).1 ∈ Sy := (eT ⟨i, hi⟩).2
          simp [hi, hi']
        · have hnot : (eF ⟨i, Finset.mem_compl.mpr hi⟩).1 ∉ Sy :=
            Finset.mem_compl.mp (eF ⟨i, Finset.mem_compl.mpr hi⟩).2
          simp [hi, hnot]
      right_inv := fun j => by
        by_cases hj : j ∈ Sy
        · have hj' : (eT.symm ⟨j, hj⟩).1 ∈ Sx := (eT.symm ⟨j, hj⟩).2
          simp [hj, hj']
        · have hnot : (eF.symm ⟨j, Finset.mem_compl.mpr hj⟩).1 ∉ Sx :=
            Finset.mem_compl.mp (eF.symm ⟨j, Finset.mem_compl.mpr hj⟩).2
          simp [hj, hnot] }
  refine ⟨π, funext fun j => ?_⟩
  change x (π.symm j) = y j
  by_cases hj : j ∈ Sy
  · have hmem : π.symm j ∈ Sx := by
      change (if hj' : j ∈ Sy then (eT.symm ⟨j, hj'⟩).1 else _) ∈ Sx
      simp [hj, (eT.symm ⟨j, hj⟩).2]
    have hx1 : x (π.symm j) = true := (Finset.mem_filter.mp hmem).2
    have hy1 : y j = true := (Finset.mem_filter.mp hj).2
    rw [hx1, hy1]
  · have hnot : π.symm j ∉ Sx := by
      change (if hj' : j ∈ Sy then (eT.symm ⟨j, hj'⟩).1
        else (eF.symm ⟨j, Finset.mem_compl.mpr hj'⟩).1) ∉ Sx
      simp only [hj, ↓reduceDIte]
      exact Finset.mem_compl.mp (eF.symm ⟨j, Finset.mem_compl.mpr hj⟩).2
    have hx0 : x (π.symm j) = false := by
      cases hx : x (π.symm j)
      · rfl
      · exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩))
    have hy0 : y j = false := by
      cases hy : y j
      · rfl
      · exact False.elim (hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩))
    rw [hx0, hy0]

/-- **`Hir17` Corollary 8 (Symmetric Hard Distributions):**
If `f : Cube n → Bool` is coordinate-permutation symmetric and non-constant, then there exists a
symmetric distribution `μ` (depending only on Hamming weight) realizing `D(f) = D_μ(f)`, and
similarly for `D^+(f) = D_μ^+(f)` when `f` is monotone. -/
theorem hir17_corollary_8_symmetric_dist {n : Nat} {f : Cube n → Bool}
    (hsym : ∀ (π : Equiv.Perm (Fin n)) (x : Cube n), f (coordPermAction n π x) = f x)
    (hnc : IsNonConst f) :
    (∃ μ : Support f → ℝ, IsProbDist μ ∧
      (∀ u v : Support f, hammingWeight u.1 = hammingWeight v.1 → μ u = μ v) ∧
      maxCorrPerSize f μ = minMaxCorrPerSize f) ∧
    (IsMonotone f → ∃ μ : Support f → ℝ, IsProbDist μ ∧
      (∀ u v : Support f, hammingWeight u.1 = hammingWeight v.1 → μ u = μ v) ∧
      maxCorrPerSizeMono f μ = minMaxCorrPerSizeMono f) := by
  constructor
  · obtain ⟨μ, hμ, hinv, hopt⟩ := hir17_lemma_7_symmetry_averaging (allCNF_classCovers f) hnc
      (Equiv.Perm (Fin n)) (coordPermAction n) hsym fun π ϕ _ h1 => by
        refine ⟨permCNF π ϕ, trivial, fun y hy => ?_, (permCNF_card π ϕ).le,
          cnfEval_permCNF π ϕ⟩
        have hy' : cnfEval ϕ (coordPermAction n π⁻¹ y) = true := by
          have hinv : coordPermAction n π (coordPermAction n π⁻¹ y) = y := by
            change (coordPermAction n π * coordPermAction n π⁻¹) y = y
            rw [← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply]
          rw [cnfEval_permCNF π ϕ, hinv]
          exact hy
        have hf1 : f (coordPermAction n π⁻¹ y) = true := h1 _ hy'
        rw [hsym] at hf1
        exact hf1
    refine ⟨μ, hμ, fun u v huv => ?_, hopt⟩
    obtain ⟨π, hπ⟩ := exists_perm_of_hammingWeight_eq huv
    have heq := hinv π u
    have hsub : (⟨coordPermAction n π u.1, (hsym π u.1).trans u.2⟩ : Support f) = v :=
      Subtype.ext hπ
    rw [hsub] at heq
    exact heq.symm
  · intro hfmono
    obtain ⟨μ, hμ, hinv, hopt⟩ := hir17_lemma_7_symmetry_averaging (monoCNF_classCovers hfmono) hnc
      (Equiv.Perm (Fin n)) (coordPermAction n) hsym fun π ϕ hC h1 => by
        refine ⟨permCNF π ϕ, permCNF_isMonotone π hC, fun y hy => ?_, (permCNF_card π ϕ).le,
          cnfEval_permCNF π ϕ⟩
        have hy' : cnfEval ϕ (coordPermAction n π⁻¹ y) = true := by
          have hinv : coordPermAction n π (coordPermAction n π⁻¹ y) = y := by
            change (coordPermAction n π * coordPermAction n π⁻¹) y = y
            rw [← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply]
          rw [cnfEval_permCNF π ϕ, hinv]
          exact hy
        have hf1 : f (coordPermAction n π⁻¹ y) = true := h1 _ hy'
        rw [hsym] at hf1
        exact hf1
    refine ⟨μ, hμ, fun u v huv => ?_, hopt⟩
    obtain ⟨π, hπ⟩ := exists_perm_of_hammingWeight_eq huv
    have heq := hinv π u
    have hsub : (⟨coordPermAction n π u.1, (hsym π u.1).trans u.2⟩ : Support f) = v :=
      Subtype.ext hπ
    rw [hsub] at heq
    exact heq.symm

private theorem decide_succ_mod_two (k : Nat) :
    decide ((k + 1) % 2 = 1) = xor true (decide (k % 2 = 1)) := by
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> simp [Nat.add_mod, hk]

/-- Equivalence `parityFn n x = parityBool n x` bridging `KKN` and `Smol93`. -/
theorem parityFn_eq_parityBool : ∀ (n : Nat) (x : Cube n), parityFn n x = parityBool n x := by
  intro n x
  have h1 : ∀ (xs : List (Fin n)) (b : Bool),
      xs.foldl (fun acc i => xor acc (x i)) b =
        xor b (decide ((xs.filter fun i => x i = true).length % 2 = 1)) := by
    intro xs
    induction xs with
    | nil => intro b; simp
    | cons a as ih =>
        intro b
        simp only [List.foldl_cons, List.filter_cons]
        rw [ih]
        cases ha : x a
        · simp
        · simp only [decide_true, ↓reduceIte, List.length_cons, decide_succ_mod_two]
          cases b <;> cases decide ((as.filter fun i => decide (x i = true)).length % 2 = 1) <;> rfl
  dsimp only [parityFn, parityBool, hammingWeight]
  rw [h1 (List.finRange n) false, Bool.false_xor]
  have hnd : ((List.finRange n).filter fun i => x i = true).Nodup :=
    List.Nodup.filter _ (List.nodup_finRange n)
  have hcard : (Finset.univ.filter fun i : Fin n => x i = true).card =
      ((List.finRange n).filter fun i => x i = true).length := by
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext i
    simp
  exact congrArg (fun k => decide (k % 2 = 1)) hcard.symm

private theorem decide_filter_cons_true {n : Nat} (p : Fin n → Bool) (a : Fin n)
    (as : List (Fin n)) (ha : p a = true) :
    decide (((a :: as).filter p).length % 2 = 1) =
      xor true (decide ((as.filter p).length % 2 = 1)) := by
  simp only [List.filter_cons, ha, ↓reduceIte, List.length_cons, decide_succ_mod_two]

private theorem decide_filter_cons_false {n : Nat} (p : Fin n → Bool) (a : Fin n)
    (as : List (Fin n)) (ha : p a = false) :
    decide (((a :: as).filter p).length % 2 = 1) =
      decide ((as.filter p).length % 2 = 1) := by
  simp [ha]

private def xorCube {n : Nat} (u v : Cube n) : Cube n :=
  fun i => xor (u i) (v i)

private theorem parityBool_xorCube {n : Nat} (u v : Cube n) :
    parityBool n (xorCube u v) = xor (parityBool n u) (parityBool n v) := by
  have hfold : ∀ (xs : List (Fin n)),
      decide ((xs.filter (xorCube u v)).length % 2 = 1) =
        xor (decide ((xs.filter u).length % 2 = 1))
            (decide ((xs.filter v).length % 2 = 1)) := by
    intro xs
    induction xs with
    | nil => simp
    | cons a as ih =>
        cases hu : u a <;> cases hv : v a
        · have huv : xorCube u v a = false := by simp [xorCube, hu, hv]
          rw [decide_filter_cons_false _ a as huv, decide_filter_cons_false u a as hu,
            decide_filter_cons_false v a as hv, ih]
        · have huv : xorCube u v a = true := by simp [xorCube, hu, hv]
          rw [decide_filter_cons_true _ a as huv, decide_filter_cons_false u a as hu,
            decide_filter_cons_true v a as hv, ih]
          cases decide ((as.filter u).length % 2 = 1) <;>
          cases decide ((as.filter v).length % 2 = 1) <;> rfl
        · have huv : xorCube u v a = true := by simp [xorCube, hu, hv]
          rw [decide_filter_cons_true _ a as huv, decide_filter_cons_true u a as hu,
            decide_filter_cons_false v a as hv, ih]
          cases decide ((as.filter u).length % 2 = 1) <;>
          cases decide ((as.filter v).length % 2 = 1) <;> rfl
        · have huv : xorCube u v a = false := by simp [xorCube, hu, hv]
          rw [decide_filter_cons_false _ a as huv, decide_filter_cons_true u a as hu,
            decide_filter_cons_true v a as hv, ih]
          cases decide ((as.filter u).length % 2 = 1) <;>
          cases decide ((as.filter v).length % 2 = 1) <;> rfl
  dsimp only [parityBool]
  have hnd : ∀ q : Fin n → Bool,
      decide (hammingWeight q % 2 = 1) =
        decide (((List.finRange n).filter q).length % 2 = 1) := fun q => by
    have hcard : hammingWeight q = ((List.finRange n).filter q).length := by
      dsimp only [hammingWeight]
      have hset : (Finset.univ.filter fun i : Fin n => q i = true) =
          ((List.finRange n).filter q).toFinset := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
          List.mem_filter, List.mem_finRange]
      rw [hset, List.toFinset_card_of_nodup (List.Nodup.filter _ (List.nodup_finRange n))]
    exact congrArg (fun k => decide (k % 2 = 1)) hcard
  simp only [hnd]
  exact hfold (List.finRange n)

/-- Even-weight bit-flip subgroup `EvenFlip n := {v : Cube n // parityBool n v = false}`. -/
abbrev EvenFlip (n : Nat) := { v : Cube n // parityBool n v = false }

instance (n : Nat) : Group (EvenFlip n) where
  mul u v := ⟨xorCube u.1 v.1, by rw [parityBool_xorCube, u.2, v.2]; rfl⟩
  one := ⟨fun _ => false, by simp [parityBool, hammingWeight]⟩
  inv u := u
  mul_assoc a b c := Subtype.ext (funext fun i => Bool.xor_assoc _ _ _)
  one_mul a := Subtype.ext (funext fun i => Bool.false_xor _)
  mul_one a := Subtype.ext (funext fun i => Bool.xor_false _)
  inv_mul_cancel a := Subtype.ext (funext fun i => Bool.xor_self _)

private def evenFlipAction (n : Nat) : EvenFlip n →* Equiv.Perm (Cube n) where
  toFun v :=
    { toFun := fun x => xorCube v.1 x
      invFun := fun x => xorCube v.1 x
      left_inv := fun x => funext fun i => by
        dsimp only [xorCube]
        cases v.1 i <;> cases x i <;> rfl
      right_inv := fun x => funext fun i => by
        dsimp only [xorCube]
        cases v.1 i <;> cases x i <;> rfl }
  map_one' := Equiv.ext fun x => funext fun i => Bool.false_xor _
  map_mul' u v := Equiv.ext fun x => funext fun i => by
    dsimp only [Equiv.Perm.mul_apply, xorCube]
    change xor (xor (u.1 i) (v.1 i)) (x i) = xor (u.1 i) (xor (v.1 i) (x i))
    exact Bool.xor_assoc _ _ _

private def flipLitBy {n : Nat} (v : Cube n) (l : Lit n) : Lit n :=
  ⟨l.var, xor l.val (v l.var)⟩

private theorem flipLitBy_injective {n : Nat} (v : Cube n) :
    Function.Injective (flipLitBy v) := by
  rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
  simp only [flipLitBy, Lit.mk.injEq] at h
  obtain ⟨rfl, hb⟩ := h
  have hb' : b₁ = b₂ := by cases v i₁ <;> cases b₁ <;> cases b₂ <;> simp_all
  rw [hb']

private def flipClauseBy {n : Nat} (v : Cube n) (C : Clause n) : Clause n :=
  C.image (flipLitBy v)

private theorem flipClauseBy_injective {n : Nat} (v : Cube n) :
    Function.Injective (flipClauseBy v) := by
  intro C₁ C₂ h
  ext l
  have hl : flipLitBy v l ∈ flipClauseBy v C₁ ↔ flipLitBy v l ∈ flipClauseBy v C₂ := by rw [h]
  simp only [flipClauseBy, Finset.mem_image] at hl
  constructor
  · intro hl1
    rcases hl.mp ⟨l, hl1, rfl⟩ with ⟨l', hl'2, heq⟩
    exact (flipLitBy_injective v heq) ▸ hl'2
  · intro hl2
    rcases hl.mpr ⟨l, hl2, rfl⟩ with ⟨l', hl'1, heq⟩
    exact (flipLitBy_injective v heq) ▸ hl'1

private def flipCNFBy {n : Nat} (v : Cube n) (ϕ : CNF n) : CNF n :=
  ϕ.image (flipClauseBy v)

private theorem flipCNFBy_card {n : Nat} (v : Cube n) (ϕ : CNF n) :
    (flipCNFBy v ϕ).card = ϕ.card :=
  Finset.card_image_of_injective ϕ (flipClauseBy_injective v)

private theorem cnfEval_flipCNFBy {n : Nat} (v : EvenFlip n) (ϕ : CNF n) (x : Cube n) :
    cnfEval ϕ x = cnfEval (flipCNFBy v.1 ϕ) (evenFlipAction n v x) := by
  simp only [cnfEval, decide_eq_decide]
  constructor
  · intro h C' hC'
    rcases Finset.mem_image.mp hC' with ⟨C, hC, rfl⟩
    obtain ⟨l, hlC, hlx⟩ := h C hC
    refine ⟨flipLitBy v.1 l, Finset.mem_image_of_mem _ hlC, ?_⟩
    change xor (v.1 l.var) (x l.var) = xor l.val (v.1 l.var)
    rw [hlx, Bool.xor_comm]
  · intro h C hC
    obtain ⟨l', hl', hl'x⟩ := h (flipClauseBy v.1 C) (Finset.mem_image_of_mem _ hC)
    rcases Finset.mem_image.mp hl' with ⟨l, hlC, rfl⟩
    refine ⟨l, hlC, ?_⟩
    change xor (v.1 l.var) (x l.var) = xor l.val (v.1 l.var) at hl'x
    cases hvi : v.1 l.var <;> cases hxi : x l.var <;> cases hli : l.val <;> simp_all

/-- **`Hir17` Corollary 9 (Uniform Distribution on `Parity_n⁻¹(1)` is Hard):**
For every `n ≥ 1`, the uniform distribution on `(parityBool n)⁻¹(1)` achieves `D(Parity_n)`. -/
theorem hir17_corollary_9_parity_hard_dist {n : Nat} (hn : 1 ≤ n) :
    ∃ μ : Support (parityBool n) → ℝ,
      μ = unifDist (Support (parityBool n)) ∧
      IsProbDist μ ∧
      maxCorrPerSize (parityBool n) μ = minMaxCorrPerSize (parityBool n) := by
  have hnc : IsNonConst (parityBool n) := by
    refine ⟨⟨fun _ => false, by simp [parityBool, hammingWeight]⟩,
      ⟨fun i => decide (i.val = 0), ?_⟩⟩
    have hhw : hammingWeight (fun i : Fin n => decide (i.val = 0)) = 1 := by
      dsimp only [hammingWeight]
      have hfilt : Finset.univ.filter (fun i : Fin n => decide (i.val = 0) = true) =
          {⟨0, by omega⟩} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
          Finset.mem_singleton, Fin.ext_iff]
      rw [hfilt, Finset.card_singleton]
    simp [parityBool, hhw]
  have hfinv : ∀ (v : EvenFlip n) (x : Cube n),
      parityBool n (evenFlipAction n v x) = parityBool n x := fun v x => by
    change parityBool n (xorCube v.1 x) = parityBool n x
    rw [parityBool_xorCube, v.2, Bool.false_xor]
  obtain ⟨μ, hμProb, hμInv, hopt⟩ := hir17_lemma_7_symmetry_averaging
    (allCNF_classCovers (parityBool n)) hnc (EvenFlip n) (evenFlipAction n) hfinv
    fun v ϕ _ h1 => by
      refine ⟨flipCNFBy v.1 ϕ, trivial, fun y hy => ?_, (flipCNFBy_card v.1 ϕ).le,
        cnfEval_flipCNFBy v ϕ⟩
      have hy' : cnfEval ϕ (evenFlipAction n v y) = true := by
        have hv2 : evenFlipAction n v (evenFlipAction n v y) = y := by
          change xorCube v.1 (xorCube v.1 y) = y
          funext i; dsimp only [xorCube]; cases v.1 i <;> cases y i <;> rfl
        rw [cnfEval_flipCNFBy v ϕ, hv2]
        exact hy
      have hf1 := h1 _ hy'
      rwa [hfinv] at hf1
  have hconst : ∀ u w : Support (parityBool n), μ u = μ w := by
    intro u w
    let v : EvenFlip n := ⟨xorCube u.1 w.1, by
      rw [parityBool_xorCube, u.2, w.2]; rfl⟩
    have hv : evenFlipAction n v u.1 = w.1 := by
      change xorCube (xorCube u.1 w.1) u.1 = w.1
      funext i; dsimp only [xorCube]; cases u.1 i <;> cases w.1 i <;> rfl
    have heq := hμInv v u
    have hsub : (⟨evenFlipAction n v u.1, (hfinv v u.1).trans u.2⟩ :
        Support (parityBool n)) = w := Subtype.ext hv
    rw [hsub] at heq
    exact heq.symm
  have hunif : μ = unifDist (Support (parityBool n)) := by
    funext u
    have hsum : ∑ w : Support (parityBool n), μ w =
        (Fintype.card (Support (parityBool n)) : ℝ) * μ u := by
      calc
        ∑ w : Support (parityBool n), μ w = ∑ _w : Support (parityBool n), μ u :=
            Finset.sum_congr rfl fun w _ => hconst w u
        _ = (Fintype.card (Support (parityBool n)) : ℝ) * μ u := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hμProb.2] at hsum
    dsimp only [unifDist]
    exact eq_inv_of_mul_eq_one_right hsum.symm
  exact ⟨μ, hunif, hμProb, hopt⟩

/-- Hamming slice `S^n_k := {x ∈ Cube n | |x| = k}`. -/
def hammingSlice (n k : Nat) : Finset (Cube n) :=
  Finset.univ.filter fun x : Cube n => hammingWeight x = k

/-- Exact cardinality `|S^n_k| = C(n, k)`. -/
theorem card_hammingSlice (n k : Nat) : (hammingSlice n k).card = Nat.choose n k := by
  have hbij : (hammingSlice n k).card =
      (Finset.univ.filter fun S : Finset (Fin n) => S.card = k).card := by
    refine Finset.card_bij (fun x _ => Finset.univ.filter fun i : Fin n => x i = true) ?_ ?_ ?_
    · intro x hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact (Finset.mem_filter.mp hx).2
    · intro x₁ _ x₂ _ heq
      funext i
      have hi : i ∈ Finset.univ.filter (fun j => x₁ j = true) ↔
          i ∈ Finset.univ.filter (fun j => x₂ j = true) := by rw [heq]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      cases h1 : x₁ i <;> cases h2 : x₂ i <;> simp_all
    · intro S hS
      refine ⟨fun i => decide (i ∈ S), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · dsimp only [hammingWeight]
        have heq : Finset.univ.filter (fun i : Fin n => decide (i ∈ S) = true) = S := by
          ext i; simp
        rw [heq]
        exact (Finset.mem_filter.mp hS).2
      · ext i; simp
  have hpow : (Finset.univ.filter fun S : Finset (Fin n) => S.card = k) =
      Finset.powersetCard k (Finset.univ : Finset (Fin n)) := by
    ext S
    simp
  rw [hbij, hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private theorem hammingWeight_update_true {n : Nat} {x : Cube n} {i : Fin n}
    (hxi : x i = false) : hammingWeight (Function.update x i true) = hammingWeight x + 1 := by
  dsimp only [hammingWeight]
  have heq : Finset.univ.filter (fun j : Fin n => Function.update x i true j = true) =
      insert i (Finset.univ.filter fun j : Fin n => x j = true) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hij : j = i
    · subst hij; simp [hxi]
    · simp [hij]
  have hnot : i ∉ Finset.univ.filter (fun j : Fin n => x j = true) := by simp [hxi]
  rw [heq, Finset.card_insert_of_notMem hnot]

/-- Double-counting slice monotonicity for monotone CNFs:
`|{x ∈ S^n_k | ϕ(x) = 1}| * (n - k) ≤ |{y ∈ S^n_{k+1} | ϕ(y) = 1}| * (k + 1)`. -/
theorem mono_slice_double_count {n k : Nat} {ϕ : CNF n} (hmono : IsMonotoneCNF ϕ) :
    ((hammingSlice n k).filter (fun x => cnfEval ϕ x = true)).card * (n - k) ≤
    ((hammingSlice n (k + 1)).filter (fun y => cnfEval ϕ y = true)).card * (k + 1) := by
  let A := (hammingSlice n k).filter (fun x => cnfEval ϕ x = true)
  let B := (hammingSlice n (k + 1)).filter (fun y => cnfEval ϕ y = true)
  let P := Finset.univ.filter fun p : Cube n × Fin n => p.1 ∈ A ∧ p.1 p.2 = false
  let Q := Finset.univ.filter fun q : Cube n × Fin n => q.1 ∈ B ∧ q.1 q.2 = true
  have hP_card : P.card = A.card * (n - k) := by
    have hfib : P.card = ∑ x ∈ A, (Finset.univ.filter fun i : Fin n => x i = false).card := by
      have hbi : P = A.biUnion (fun x => (Finset.univ.filter fun i : Fin n => x i = false).map
          ⟨fun i => (x, i), fun i j h => (Prod.mk.inj h).2⟩) := by
        ext ⟨x, i⟩
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_map]
        constructor
        · rintro ⟨hxA, hxi⟩
          exact ⟨x, hxA, i, hxi, rfl⟩
        · rintro ⟨x', hx', i', hi', heq⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          exact ⟨hx', hi'⟩
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun x _ => Finset.card_map _
      · intro x₁ _ x₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro ⟨y, j⟩ h1 h2
        rcases Finset.mem_map.mp h1 with ⟨i₁, _, heq1⟩
        rcases Finset.mem_map.mp h2 with ⟨i₂, _, heq2⟩
        have h1x : x₁ = y := (Prod.mk.inj heq1).1
        have h2x : x₂ = y := (Prod.mk.inj heq2).1
        exact hne (h1x.trans h2x.symm)
    rw [hfib]
    have hterm : ∀ x ∈ A, (Finset.univ.filter fun i : Fin n => x i = false).card = n - k := by
      intro x hx
      have hhw : hammingWeight x = k := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
      have hcomp : Finset.univ.filter (fun i : Fin n => x i = false) =
          (Finset.univ.filter (fun i : Fin n => x i = true))ᶜ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
        cases x i <;> simp
      rw [hcomp, Finset.card_compl, Fintype.card_fin]
      exact congrArg (n - ·) hhw
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have hQ_card : Q.card = B.card * (k + 1) := by
    have hfib : Q.card = ∑ y ∈ B, (Finset.univ.filter fun i : Fin n => y i = true).card := by
      have hbi : Q = B.biUnion (fun y => (Finset.univ.filter fun i : Fin n => y i = true).map
          ⟨fun i => (y, i), fun i j h => (Prod.mk.inj h).2⟩) := by
        ext ⟨y, i⟩
        simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_map]
        constructor
        · rintro ⟨hyB, hyi⟩
          exact ⟨y, hyB, i, hyi, rfl⟩
        · rintro ⟨y', hy', i', hi', heq⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          exact ⟨hy', hi'⟩
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun y _ => Finset.card_map _
      · intro y₁ _ y₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro ⟨z, j⟩ h1 h2
        rcases Finset.mem_map.mp h1 with ⟨i₁, _, heq1⟩
        rcases Finset.mem_map.mp h2 with ⟨i₂, _, heq2⟩
        have h1y : y₁ = z := (Prod.mk.inj heq1).1
        have h2y : y₂ = z := (Prod.mk.inj heq2).1
        exact hne (h1y.trans h2y.symm)
    rw [hfib]
    have hterm : ∀ y ∈ B, (Finset.univ.filter fun i : Fin n => y i = true).card = k + 1 := by
      intro y hy
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have hPQ : P.card ≤ Q.card := by
    refine Finset.card_le_card_of_injOn (fun p => (Function.update p.1 p.2 true, p.2)) ?_ ?_
    · intro ⟨x, i⟩ hp
      obtain ⟨hxA, hxi⟩ := (Finset.mem_filter.mp hp).2
      have hxw : hammingWeight x = k := (Finset.mem_filter.mp (Finset.mem_filter.mp hxA).1).2
      have hxev : cnfEval ϕ x = true := (Finset.mem_filter.mp hxA).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hammingWeight_update_true hxi, hxw]
      · refine cnfEval_mono_of_isMonotoneCNF hmono (fun j hj => ?_) hxev
        by_cases hji : j = i
        · subst hji; simp
        · simp [Function.update_of_ne hji, hj]
      · simp
    · rintro ⟨x₁, i₁⟩ hp₁ ⟨x₂, i₂⟩ hp₂ heq
      have hxi1 : x₁ i₁ = false := (Finset.mem_filter.mp hp₁).2.2
      have hxi2 : x₂ i₂ = false := (Finset.mem_filter.mp hp₂).2.2
      obtain ⟨hxupd, rfl⟩ := Prod.mk.inj heq
      have hx12 : x₁ = x₂ := by
        funext j
        by_cases hji : j = i₁
        · subst hji; rw [hxi1, hxi2]
        · have h := congrFun hxupd j
          simpa [Function.update_of_ne hji] using h
      rw [hx12]
  dsimp only [A, B] at hP_card hQ_card
  omega

/-- Slice probability monotonicity for monotone CNFs:
`Pr_{x ∼ S^n_k}[ϕ(x) = 1] ≤ Pr_{x ∼ S^n_m}[ϕ(x) = 1]` whenever `k ≤ m ≤ n`. -/
theorem mono_slice_prob_le {n k m : Nat} {ϕ : CNF n} (hmono : IsMonotoneCNF ϕ)
    (hkm : k ≤ m) (hmn : m ≤ n) :
    (((hammingSlice n k).filter (fun x => cnfEval ϕ x = true)).card : ℝ) /
        ((hammingSlice n k).card : ℝ) ≤
    (((hammingSlice n m).filter (fun x => cnfEval ϕ x = true)).card : ℝ) /
        ((hammingSlice n m).card : ℝ) := by
  have hstep : ∀ j, j < n →
      (((hammingSlice n j).filter (fun x => cnfEval ϕ x = true)).card : ℝ) /
          ((hammingSlice n j).card : ℝ) ≤
      (((hammingSlice n (j + 1)).filter (fun x => cnfEval ϕ x = true)).card : ℝ) /
          ((hammingSlice n (j + 1)).card : ℝ) := by
    intro j hj
    have hdc : (((hammingSlice n j).filter (fun x => cnfEval ϕ x = true)).card : ℝ) *
        ((n - j : Nat) : ℝ) ≤
        (((hammingSlice n (j + 1)).filter (fun x => cnfEval ϕ x = true)).card : ℝ) *
          ((j + 1 : Nat) : ℝ) := by
      exact_mod_cast mono_slice_double_count hmono
    have hc1 : 0 < (hammingSlice n j).card := by
      rw [card_hammingSlice]; exact Nat.choose_pos (by omega)
    have hc2 : 0 < (hammingSlice n (j + 1)).card := by
      rw [card_hammingSlice]; exact Nat.choose_pos (by omega)
    have hch : Nat.choose n j * (n - j) = Nat.choose n (j + 1) * (j + 1) := by
      simpa [Nat.mul_comm] using (Nat.choose_succ_right_eq n j).symm
    have hchR : ((hammingSlice n j).card : ℝ) * ((n - j : Nat) : ℝ) =
        ((hammingSlice n (j + 1)).card : ℝ) * ((j + 1 : Nat) : ℝ) := by
      rw [card_hammingSlice, card_hammingSlice]
      exact_mod_cast hch
    have hc1R : (0 : ℝ) < ((hammingSlice n j).card : ℝ) := by exact_mod_cast hc1
    have hc2R : (0 : ℝ) < ((hammingSlice n (j + 1)).card : ℝ) := by exact_mod_cast hc2
    have hnj_pos : (0 : ℝ) < ((n - j : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < n - j)
    rw [div_le_div_iff₀ hc1R hc2R]
    have hmul : (((hammingSlice n j).filter (fun x => cnfEval ϕ x = true)).card : ℝ) *
          ((hammingSlice n (j + 1)).card : ℝ) * ((n - j : Nat) : ℝ) ≤
        (((hammingSlice n (j + 1)).filter (fun x => cnfEval ϕ x = true)).card : ℝ) *
          ((hammingSlice n j).card : ℝ) * ((n - j : Nat) : ℝ) := by
      calc
        (((hammingSlice n j).filter (fun x => cnfEval ϕ x = true)).card : ℝ) *
              ((hammingSlice n (j + 1)).card : ℝ) * ((n - j : Nat) : ℝ)
            = ((((hammingSlice n j).filter (fun x => cnfEval ϕ x = true)).card : ℝ) *
                ((n - j : Nat) : ℝ)) * ((hammingSlice n (j + 1)).card : ℝ) := by ring
        _ ≤ ((((hammingSlice n (j + 1)).filter (fun x => cnfEval ϕ x = true)).card : ℝ) *
                ((j + 1 : Nat) : ℝ)) * ((hammingSlice n (j + 1)).card : ℝ) :=
              mul_le_mul_of_nonneg_right hdc hc2R.le
        _ = (((hammingSlice n (j + 1)).filter (fun x => cnfEval ϕ x = true)).card : ℝ) *
              (((hammingSlice n (j + 1)).card : ℝ) * ((j + 1 : Nat) : ℝ)) := by ring
        _ = (((hammingSlice n (j + 1)).filter (fun x => cnfEval ϕ x = true)).card : ℝ) *
              (((hammingSlice n j).card : ℝ) * ((n - j : Nat) : ℝ)) := by rw [← hchR]
        _ = (((hammingSlice n (j + 1)).filter (fun x => cnfEval ϕ x = true)).card : ℝ) *
              ((hammingSlice n j).card : ℝ) * ((n - j : Nat) : ℝ) := by ring
    exact le_of_mul_le_mul_right hmul hnj_pos
  have hdiff : ∀ d, k + d ≤ n →
      (((hammingSlice n k).filter (fun x => cnfEval ϕ x = true)).card : ℝ) /
          ((hammingSlice n k).card : ℝ) ≤
      (((hammingSlice n (k + d)).filter (fun x => cnfEval ϕ x = true)).card : ℝ) /
          ((hammingSlice n (k + d)).card : ℝ) := by
    intro d
    induction d with
    | zero => intro _; exact le_rfl
    | succ d ih =>
        intro hd
        exact (ih (by omega)).trans (hstep (k + d) (by omega))
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  exact hdiff d hmn

/-- Uniform distribution on the middle Hamming slice `S^n_{⌈n/2⌉}` supported inside `Maj_n⁻¹(1)`. -/
noncomputable def middleSliceDist (n : Nat) (u : Support (majBool n)) : ℝ :=
  if hammingWeight u.1 = (n + 1) / 2 then ((hammingSlice n ((n + 1) / 2)).card : ℝ)⁻¹ else 0

/-- `middleSliceDist n` is a probability distribution on `Support (majBool n)` for `n ≥ 1`. -/
theorem middleSliceDist_isProbDist {n : Nat} (hn : 1 ≤ n) :
    IsProbDist (middleSliceDist n) := by
  refine ⟨fun u => ?_, ?_⟩
  · dsimp only [middleSliceDist]
    split_ifs <;> positivity
  · have hsum_bij :
        ∑ u : Support (majBool n), middleSliceDist n u =
        ∑ _x ∈ hammingSlice n ((n + 1) / 2), ((hammingSlice n ((n + 1) / 2)).card : ℝ)⁻¹ := by
      have hfilt : (Finset.univ.filter fun u : Support (majBool n) =>
          hammingWeight u.1 = (n + 1) / 2).card = (hammingSlice n ((n + 1) / 2)).card := by
        refine Finset.card_bij (fun u _ => u.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
        · intro u hu
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
        · intro x hx
          have hhw : hammingWeight x = (n + 1) / 2 := (Finset.mem_filter.mp hx).2
          have hmaj : majBool n x = true := by
            dsimp only [majBool]
            exact decide_eq_true (by omega)
          exact ⟨⟨x, hmaj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhw⟩, rfl⟩
      dsimp only [middleSliceDist]
      rw [← Finset.sum_filter, Finset.sum_const, hfilt, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_bij]
    have hcard_pos : (0 : ℝ) < ((hammingSlice n ((n + 1) / 2)).card : ℝ) := by
      rw [card_hammingSlice]
      exact_mod_cast Nat.choose_pos (by omega : (n + 1) / 2 ≤ n)
    simp [mul_inv_cancel₀ hcard_pos.ne']

/-- **`Hir17` Proposition 10 (Middle-Slice Hard Distribution for Monotone `Maj_n`):**
For every `n ≥ 1`, the uniform distribution on the middle slice `S^n_{⌈n/2⌉}` achieves
`D^+(Maj_n) = D^+_{unif(S^n_{⌈n/2⌉})}(Maj_n)`. -/
theorem hir17_proposition_10_maj_hard_dist {n : Nat} (hn : 1 ≤ n) :
    maxCorrPerSizeMono (majBool n) (middleSliceDist n) = minMaxCorrPerSizeMono (majBool n) := by
  have hnc : IsNonConst (majBool n) := by
    refine ⟨⟨fun _ => false, ?_⟩, ⟨fun _ => true, ?_⟩⟩
    · have hc : hammingWeight (fun _ : Fin n => false) = 0 := by simp [hammingWeight]
      dsimp only [majBool]; rw [hc]; exact decide_eq_false (by omega)
    · have hc : hammingWeight (fun _ : Fin n => true) = n := by simp [hammingWeight]
      dsimp only [majBool]; rw [hc]; exact decide_eq_true (by omega)
  have hmono : IsMonotone (majBool n) := by
    intro x y hle
    have hhw : hammingWeight x ≤ hammingWeight y := by
      dsimp only [hammingWeight]
      refine Finset.card_le_card fun i hi => ?_
      have hxi : x i = true := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_true_of_true_le (hxi ▸ hle i)⟩
    dsimp only [majBool]
    by_cases hx : n ≤ 2 * hammingWeight x
    · simp [hx, show n ≤ 2 * hammingWeight y by omega]
    · cases decide (n ≤ 2 * hammingWeight y) <;> simp [hx]
  have hsym : ∀ (π : Equiv.Perm (Fin n)) (x : Cube n),
      majBool n (coordPermAction n π x) = majBool n x := by
    intro π x
    have hhw : hammingWeight (coordPermAction n π x) = hammingWeight x := by
      dsimp only [hammingWeight]
      refine Finset.card_bij (fun i _ => π.symm i) ?_ (fun _ _ _ _ h => π.symm.injective h) ?_
      · intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      · intro j hj
        refine ⟨π j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
        change x (π.symm (π j)) = true
        simpa using (Finset.mem_filter.mp hj).2
    simp [majBool, hhw]
  obtain ⟨μStar, hμStar, hμSym, hμOpt⟩ := (hir17_corollary_8_symmetric_dist hsym hnc).2 hmono
  have hmidProb := middleSliceDist_isProbDist hn
  refine le_antisymm ?_ (minMaxCorrPerSizeClass_le (monoCNF_classCovers hmono) hnc hmidProb)
  rw [← hμOpt]
  obtain ⟨ϕ, hCϕ, h1ϕ, hmax_eq⟩ := maxCorrPerSizeClass_attained (monoCNF_classCovers hmono) hnc.2
    (middleSliceDist n)
  have hcorr_le := corrPerSize_le_maxCorrPerSizeClass μStar hCϕ h1ϕ
  change maxCorrPerSizeMono (majBool n) (middleSliceDist n) ≤ maxCorrPerSizeMono (majBool n) μStar
  change maxCorrPerSizeClass IsMonotoneCNF (majBool n) (middleSliceDist n) =
    corrPerSize (middleSliceDist n) ϕ at hmax_eq
  rw [show maxCorrPerSizeMono (majBool n) (middleSliceDist n) = corrPerSize (middleSliceDist n) ϕ
    from hmax_eq]
  have hcard1 : 1 ≤ ϕ.card := oneSidedCNF_nonempty_of_exists_false hnc.1 h1ϕ
  have hcne : ϕ.card ≠ 0 := by omega
  refine le_trans ?_ hcorr_le
  simp only [corrPerSize, hcne, ↓reduceIte]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  -- Compare `Pr_{middleSliceDist}[ϕ = 1]` with `Pr_{μStar}[ϕ = 1]` layer by layer for `k ≥ (n+1)/2`
  let K0 := (n + 1) / 2
  have hmid_eq : ∑ u : Support (majBool n), (if cnfEval ϕ u.1 then middleSliceDist n u else 0) =
      (((hammingSlice n K0).filter (fun x => cnfEval ϕ x = true)).card : ℝ) /
        ((hammingSlice n K0).card : ℝ) := by
    have hbij : (Finset.univ.filter fun u : Support (majBool n) =>
        cnfEval ϕ u.1 = true ∧ hammingWeight u.1 = K0).card =
        ((hammingSlice n K0).filter (fun x => cnfEval ϕ x = true)).card := by
      refine Finset.card_bij (fun u _ => u.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
      · intro u hu
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hu).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, h1⟩
      · intro x hx
        have hhw : hammingWeight x = K0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
        have hmaj : majBool n x = true := by dsimp only [majBool]; exact decide_eq_true (by omega)
        exact ⟨⟨x, hmaj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hx).2, hhw⟩, rfl⟩
    calc
      ∑ u : Support (majBool n), (if cnfEval ϕ u.1 then middleSliceDist n u else 0)
          = ∑ u : Support (majBool n),
              if cnfEval ϕ u.1 = true ∧ hammingWeight u.1 = K0
              then ((hammingSlice n K0).card : ℝ)⁻¹ else 0 := by
            refine Finset.sum_congr rfl fun u _ => ?_
            dsimp only [middleSliceDist, K0]
            by_cases h1 : cnfEval ϕ u.1 = true <;> by_cases h2 : hammingWeight u.1 = (n + 1) / 2 <;>
              simp [h1, h2]
      _ = ((Finset.univ.filter fun u : Support (majBool n) =>
              cnfEval ϕ u.1 = true ∧ hammingWeight u.1 = K0).card : ℝ) *
            ((hammingSlice n K0).card : ℝ)⁻¹ := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ = (((hammingSlice n K0).filter (fun x => cnfEval ϕ x = true)).card : ℝ) /
            ((hammingSlice n K0).card : ℝ) := by
            rw [hbij, div_eq_mul_inv]
  rw [hmid_eq]
  -- Decompose `Support (majBool n)` by `hammingWeight u.1 = k` for `k ∈ Icc K0 n`
  let sliceSup (k : Nat) : Finset (Support (majBool n)) :=
    Finset.univ.filter fun u : Support (majBool n) => hammingWeight u.1 = k
  have hpart : (Finset.univ : Finset (Support (majBool n))) = (Finset.Icc K0 n).biUnion sliceSup := by
    ext u
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, true_and,
      true_iff, sliceSup]
    have hmaj : n ≤ 2 * hammingWeight u.1 := of_decide_eq_true u.2
    have hle : hammingWeight u.1 ≤ n := Smol93ExactModAndMajDegreeCore.hammingWeight_le u.1
    exact ⟨hammingWeight u.1, ⟨by omega, hle⟩, rfl⟩
  have hdisj : Set.PairwiseDisjoint (Finset.Icc K0 n : Set ℕ) sliceSup := by
    intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro u h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hslice_prob : ∀ k ∈ Finset.Icc K0 n,
      (∑ u ∈ sliceSup k, μStar u) *
        ((((hammingSlice n k).filter (fun x => cnfEval ϕ x = true)).card : ℝ) /
          ((hammingSlice n k).card : ℝ)) ≤
      ∑ u ∈ sliceSup k, (if cnfEval ϕ u.1 then μStar u else 0) := by
    intro k hk
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    have hkK0 : K0 ≤ k := (Finset.mem_Icc.mp hk).1
    have hmaj_k : n ≤ 2 * k := by omega
    have hc_pos : 0 < (hammingSlice n k).card := by
      rw [card_hammingSlice]; exact Nat.choose_pos hkn
    have hcard_eq : (sliceSup k).card = (hammingSlice n k).card := by
      refine Finset.card_bij (fun u _ => u.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
      · intro u hu; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
      · intro x hx
        have hhw : hammingWeight x = k := (Finset.mem_filter.mp hx).2
        have hm : majBool n x = true := by dsimp only [majBool]; exact decide_eq_true (by omega)
        exact ⟨⟨x, hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhw⟩, rfl⟩
    have hfilt_eq : ((sliceSup k).filter (fun u => cnfEval ϕ u.1 = true)).card =
        ((hammingSlice n k).filter (fun x => cnfEval ϕ x = true)).card := by
      refine Finset.card_bij (fun u _ => u.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
      · intro u hu
        obtain ⟨huS, hϕ⟩ := Finset.mem_filter.mp hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp huS).2⟩, hϕ⟩
      · intro x hx
        have hhw : hammingWeight x = k := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
        have hm : majBool n x = true := by dsimp only [majBool]; exact decide_eq_true (by omega)
        exact ⟨⟨x, hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhw⟩,
          (Finset.mem_filter.mp hx).2⟩, rfl⟩
    have hconst_k : ∃ c : ℝ, ∀ u ∈ sliceSup k, μStar u = c := by
      by_cases hne : (sliceSup k).Nonempty
      · obtain ⟨u₀, hu₀⟩ := hne
        refine ⟨μStar u₀, fun u hu => hμSym u u₀ ?_⟩
        exact (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hu₀).2.symm
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        exact ⟨0, fun u hu => False.elim (hne ▸ hu |> Finset.notMem_empty u)⟩
    obtain ⟨c, hc⟩ := hconst_k
    have hsum_val : ∑ u ∈ sliceSup k, μStar u = (sliceSup k).card * c := by
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
    have hrhs_val : ∑ u ∈ sliceSup k, (if cnfEval ϕ u.1 then μStar u else 0) =
        ((sliceSup k).filter (fun u => cnfEval ϕ u.1 = true)).card * c := by
      rw [← Finset.sum_filter]
      have hc' : ∀ u ∈ (sliceSup k).filter (fun u => cnfEval ϕ u.1 = true), μStar u = c :=
        fun u hu => hc u (Finset.mem_filter.mp hu).1
      rw [Finset.sum_congr rfl hc', Finset.sum_const, nsmul_eq_mul]
    rw [hsum_val, hrhs_val, hcard_eq, hfilt_eq]
    have hc_posR : (0 : ℝ) < ((hammingSlice n k).card : ℝ) := by exact_mod_cast hc_pos
    have hdiv : ((hammingSlice n k).card : ℝ) * c *
          ((((hammingSlice n k).filter (fun x => cnfEval ϕ x = true)).card : ℝ) /
            ((hammingSlice n k).card : ℝ)) =
        (((hammingSlice n k).filter (fun x => cnfEval ϕ x = true)).card : ℝ) * c := by
      rw [mul_right_comm, mul_div_cancel₀ _ hc_posR.ne', mul_comm]
    exact le_of_eq hdiv
  let P0 := (((hammingSlice n K0).filter (fun x => cnfEval ϕ x = true)).card : ℝ) /
      ((hammingSlice n K0).card : ℝ)
  calc
    P0 = (∑ u : Support (majBool n), μStar u) * P0 := by rw [hμStar.2, one_mul]
    _ = (∑ k ∈ Finset.Icc K0 n, ∑ u ∈ sliceSup k, μStar u) * P0 := by
          congr 1
          conv_lhs => rw [hpart, Finset.sum_biUnion hdisj]
    _ = ∑ k ∈ Finset.Icc K0 n, (∑ u ∈ sliceSup k, μStar u) * P0 := by rw [Finset.sum_mul]
    _ ≤ ∑ k ∈ Finset.Icc K0 n, (∑ u ∈ sliceSup k, μStar u) *
          ((((hammingSlice n k).filter (fun x => cnfEval ϕ x = true)).card : ℝ) /
            ((hammingSlice n k).card : ℝ)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hnn : 0 ≤ ∑ u ∈ sliceSup k, μStar u :=
            Finset.sum_nonneg fun u _ => hμStar.1 u
          exact mul_le_mul_of_nonneg_left
            (mono_slice_prob_le hCϕ (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2) hnn
    _ ≤ ∑ k ∈ Finset.Icc K0 n, ∑ u ∈ sliceSup k, (if cnfEval ϕ u.1 then μStar u else 0) :=
          Finset.sum_le_sum hslice_prob
    _ = ∑ u : Support (majBool n), (if cnfEval ϕ u.1 then μStar u else 0) := by
          conv_rhs => rw [hpart, Finset.sum_biUnion hdisj]

/-- Finite hypergraph on `Fin n` represented as a finite set of edges (`Finset (Fin n)`). -/
abbrev Hypergraph (n : Nat) := Finset (Finset (Fin n))

/-- `S` is a hitting set of hypergraph `F` if `S` intersects every edge of `F`. -/
def IsHittingSet {n : Nat} (F : Hypergraph n) (S : Finset (Fin n)) : Prop :=
  ∀ E ∈ F, ∃ v ∈ E, v ∈ S

/-- Minimum hitting-set size `τ(F)` of hypergraph `F`. -/
noncomputable def minHittingSize {n : Nat} (F : Hypergraph n) : Nat :=
  sInf { k : Nat | ∃ S : Finset (Fin n), IsHittingSet F S ∧ S.card = k }

/-- Number `t(F)` of minimum hitting sets of size `τ(F)` in `F`. -/
noncomputable def minHittingCount {n : Nat} (F : Hypergraph n) : Nat :=
  (Finset.univ.filter fun S : Finset (Fin n) => S.card = minHittingSize F ∧ IsHittingSet F S).card

/-- Extremal hitting-set ratio `T(n, τ) := max_{F : τ(F) = τ} t(F) / |F|` over valid nonempty
hypergraphs with `∅ ∉ F`. -/
noncomputable def maxHittingRatio (n τ : Nat) : ℝ :=
  sSup { r : ℝ | ∃ F : Hypergraph n, F.Nonempty ∧ ∅ ∉ F ∧ minHittingSize F = τ ∧
    r = (minHittingCount F : ℝ) / (F.card : ℝ) }

private def hypergraphOfMonoCNF {n : Nat} (ϕ : CNF n) : Hypergraph n :=
  ϕ.image fun C => C.image Lit.var

private def monoCNFOfHypergraph {n : Nat} (F : Hypergraph n) : CNF n :=
  F.image fun E => E.image fun i => ⟨i, true⟩

private theorem monoCNFOfHypergraph_isMonotone {n : Nat} (F : Hypergraph n) :
    IsMonotoneCNF (monoCNFOfHypergraph F) := by
  intro C hC l hl
  rcases Finset.mem_image.mp hC with ⟨E, _, rfl⟩
  rcases Finset.mem_image.mp hl with ⟨i, _, rfl⟩
  rfl

private theorem card_monoCNFOfHypergraph {n : Nat} (F : Hypergraph n) :
    (monoCNFOfHypergraph F).card = F.card := by
  refine Finset.card_image_of_injective F ?_
  intro E₁ E₂ h
  dsimp only at h
  ext i
  have hi : (⟨i, true⟩ : Lit n) ∈ E₁.image (fun j => (⟨j, true⟩ : Lit n)) ↔
      (⟨i, true⟩ : Lit n) ∈ E₂.image (fun j => (⟨j, true⟩ : Lit n)) := by rw [h]
  simpa only [Finset.mem_image, Lit.mk.injEq, and_true, exists_eq_right] using hi

private theorem card_hypergraphOfMonoCNF {n : Nat} {ϕ : CNF n} (hmono : IsMonotoneCNF ϕ) :
    (hypergraphOfMonoCNF ϕ).card = ϕ.card := by
  refine Finset.card_image_of_injOn ?_
  intro C₁ hC₁ C₂ hC₂ h
  dsimp only at h
  ext l
  have h1 : ∀ l' ∈ C₁, l'.val = true := hmono C₁ hC₁
  have h2 : ∀ l' ∈ C₂, l'.val = true := hmono C₂ hC₂
  have hi : l.var ∈ C₁.image Lit.var ↔ l.var ∈ C₂.image Lit.var := by rw [h]
  simp only [Finset.mem_image] at hi
  constructor
  · intro hl1
    obtain ⟨l', hl'2, hvar⟩ := hi.mp ⟨l, hl1, rfl⟩
    have hv1 : l.val = true := h1 l hl1
    have hv2 : l'.val = true := h2 l' hl'2
    have hleq : l' = l := by
      cases l; cases l'; simp_all
    exact hleq ▸ hl'2
  · intro hl2
    obtain ⟨l', hl'1, hvar⟩ := hi.mpr ⟨l, hl2, rfl⟩
    have hv1 : l'.val = true := h1 l' hl'1
    have hv2 : l.val = true := h2 l hl2
    have hleq : l' = l := by
      cases l; cases l'; simp_all
    exact hleq ▸ hl'1

private theorem cnfEval_mono_iff_hitting {n : Nat} {ϕ : CNF n} (hmono : IsMonotoneCNF ϕ)
    (x : Cube n) :
    cnfEval ϕ x = true ↔
      IsHittingSet (hypergraphOfMonoCNF ϕ) (Finset.univ.filter fun i : Fin n => x i = true) := by
  rw [cnfEval_eq_true_iff]
  constructor
  · intro h E hE
    rcases Finset.mem_image.mp hE with ⟨C, hC, rfl⟩
    obtain ⟨l, hlC, hlx⟩ := h C hC
    have hpos : l.val = true := hmono C hC l hlC
    exact ⟨l.var, Finset.mem_image_of_mem _ hlC,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlx.trans hpos⟩⟩
  · intro h C hC
    obtain ⟨v, hvE, hvx⟩ := h (C.image Lit.var) (Finset.mem_image_of_mem _ hC)
    rcases Finset.mem_image.mp hvE with ⟨l, hlC, rfl⟩
    have hpos : l.val = true := hmono C hC l hlC
    exact ⟨l, hlC, ((Finset.mem_filter.mp hvx).2).trans hpos.symm⟩

private theorem cnfEval_hypergraph_iff_hitting {n : Nat} (F : Hypergraph n) (x : Cube n) :
    cnfEval (monoCNFOfHypergraph F) x = true ↔
      IsHittingSet F (Finset.univ.filter fun i : Fin n => x i = true) := by
  rw [cnfEval_eq_true_iff]
  constructor
  · intro h E hE
    obtain ⟨l, hl, hlx⟩ := h (E.image fun i => ⟨i, true⟩) (Finset.mem_image_of_mem _ hE)
    rcases Finset.mem_image.mp hl with ⟨i, hiE, rfl⟩
    exact ⟨i, hiE, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlx⟩⟩
  · intro h C hC
    rcases Finset.mem_image.mp hC with ⟨E, hE, rfl⟩
    obtain ⟨i, hiE, hix⟩ := h E hE
    exact ⟨⟨i, true⟩, Finset.mem_image_of_mem _ hiE, (Finset.mem_filter.mp hix).2⟩

/-- **`Hir17` Corollary 11 (Hypergraph Hitting-Set Ratio Characterization of `L_3^+(Maj_n)`):**
For every `n ≥ 1`, `C(n, ⌈n/2⌉) / T(n, ⌈n/2⌉) ≤ L_3^+(Maj_n) ≤ (1 + n · ln 2) · C(n, ⌈n/2⌉) / T(n, ⌈n/2⌉)`. -/
theorem hir17_corollary_11_hypergraph_hitting_ratio {n : Nat} (hn : 1 ≤ n) :
    maxHittingRatio n ((n + 1) / 2) =
      (Nat.choose n ((n + 1) / 2) : ℝ) * minMaxCorrPerSizeMono (majBool n) ∧
    (Nat.choose n ((n + 1) / 2) : ℝ) / maxHittingRatio n ((n + 1) / 2) ≤
      (L3Plus (majBool n) : ℝ) ∧
    (L3Plus (majBool n) : ℝ) ≤
      (1 + (n : ℝ) * Real.log 2) *
        ((Nat.choose n ((n + 1) / 2) : ℝ) / maxHittingRatio n ((n + 1) / 2)) := by
  let K0 := (n + 1) / 2
  have hK0_pos : 1 ≤ K0 := by dsimp only [K0]; omega
  have hK0_le : K0 ≤ n := by dsimp only [K0]; omega
  have hnc : IsNonConst (majBool n) := by
    refine ⟨⟨fun _ => false, ?_⟩, ⟨fun _ => true, ?_⟩⟩
    · have hc : hammingWeight (fun _ : Fin n => false) = 0 := by simp [hammingWeight]
      dsimp only [majBool]; rw [hc]; exact decide_eq_false (by omega)
    · have hc : hammingWeight (fun _ : Fin n => true) = n := by simp [hammingWeight]
      dsimp only [majBool]; rw [hc]; exact decide_eq_true (by omega)
  have hmono : IsMonotone (majBool n) := by
    intro x y hle
    have hhw : hammingWeight x ≤ hammingWeight y := by
      dsimp only [hammingWeight]
      exact Finset.card_le_card fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Bool.eq_true_of_true_le ((Finset.mem_filter.mp hi).2 ▸ hle i)⟩
    dsimp only [majBool]
    by_cases hx : n ≤ 2 * hammingWeight x
    · simp [hx, show n ≤ 2 * hammingWeight y by omega]
    · cases decide (n ≤ 2 * hammingWeight y) <;> simp [hx]
  have hprop10 := hir17_proposition_10_maj_hard_dist hn
  have hmidProb := middleSliceDist_isProbDist hn
  -- Relate `corrPerSize (middleSliceDist n) ϕ` to `|{S ∈ S^n_{K0} | IsHittingSet F S}| / |F|`
  have hcorr_eq_slice : ∀ (ϕ : CNF n),
      corrPerSize (middleSliceDist n) ϕ =
        if ϕ.card = 0 then 0
        else (((hammingSlice n K0).filter (fun x => cnfEval ϕ x = true)).card : ℝ) /
          ((Nat.choose n K0 : ℝ) * (ϕ.card : ℝ)) := by
    intro ϕ
    dsimp only [corrPerSize]
    split_ifs with h0
    · rfl
    · have hbij : (Finset.univ.filter fun u : Support (majBool n) =>
          cnfEval ϕ u.1 = true ∧ hammingWeight u.1 = K0).card =
          ((hammingSlice n K0).filter (fun x => cnfEval ϕ x = true)).card := by
        refine Finset.card_bij (fun u _ => u.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
        · intro u hu
          obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hu).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, h1⟩
        · intro x hx
          have hhw : hammingWeight x = K0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
          have hmaj : majBool n x = true := by dsimp only [majBool]; exact decide_eq_true (by omega)
          exact ⟨⟨x, hmaj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp hx).2, hhw⟩, rfl⟩
      have hnum : ∑ u : Support (majBool n), (if cnfEval ϕ u.1 then middleSliceDist n u else 0) =
          (((hammingSlice n K0).filter (fun x => cnfEval ϕ x = true)).card : ℝ) /
            (Nat.choose n K0 : ℝ) := by
        have h1 : ∑ u : Support (majBool n), (if cnfEval ϕ u.1 then middleSliceDist n u else 0) =
            ∑ u : Support (majBool n),
              if cnfEval ϕ u.1 = true ∧ hammingWeight u.1 = K0
              then ((hammingSlice n K0).card : ℝ)⁻¹ else 0 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          dsimp only [middleSliceDist]
          by_cases a : cnfEval ϕ u.1 = true <;> by_cases b : hammingWeight u.1 = K0 <;>
            simp [a, b, K0]
        rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hbij,
          card_hammingSlice, div_eq_mul_inv]
      rw [hnum, div_div]
  -- Every valid `F` with `tau F = K0` yields a monotone one-sided CNF of size `|F|`
  have hF_le : ∀ F : Hypergraph n, F.Nonempty → ∅ ∉ F → minHittingSize F = K0 →
      (minHittingCount F : ℝ) / (F.card : ℝ) ≤
        (Nat.choose n K0 : ℝ) * minMaxCorrPerSizeMono (majBool n) := by
    intro F hFne hFnoEmpty htau
    let ϕ := monoCNFOfHypergraph F
    have hϕmono : IsMonotoneCNF ϕ := monoCNFOfHypergraph_isMonotone F
    have hϕ1 : IsOneSidedCNF (majBool n) ϕ := by
      intro x hx
      have hhit := (cnfEval_hypergraph_iff_hitting F x).mp hx
      have hge : minHittingSize F ≤ (Finset.univ.filter fun i : Fin n => x i = true).card :=
        Nat.sInf_le ⟨_, hhit, rfl⟩
      have hhw : K0 ≤ hammingWeight x := by simpa [hammingWeight, htau] using hge
      dsimp only [majBool]
      exact decide_eq_true (by omega)
    have hϕcard : ϕ.card = F.card := card_monoCNFOfHypergraph F
    have hϕne : ϕ.card ≠ 0 := by
      rw [hϕcard]
      exact hFne.card_pos.ne'
    have hhit_card : minHittingCount F =
        ((hammingSlice n K0).filter (fun x => cnfEval ϕ x = true)).card := by
      refine Finset.card_bij (fun S _ => fun i => decide (i ∈ S)) ?_ ?_ ?_
      · intro S hS
        obtain ⟨hScard, hShit⟩ := (Finset.mem_filter.mp hS).2
        rw [htau] at hScard
        have heq_set : Finset.univ.filter (fun i : Fin n => decide (i ∈ S) = true) = S := by
          ext i; simp
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · dsimp only [hammingWeight]; rw [heq_set]; exact hScard
        · rw [cnfEval_hypergraph_iff_hitting, heq_set]; exact hShit
      · intro S₁ _ S₂ _ h
        ext i
        have := congrFun h i
        simpa using this
      · intro x hx
        have hhw : hammingWeight x = K0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
        have hxev : cnfEval ϕ x = true := (Finset.mem_filter.mp hx).2
        let S := Finset.univ.filter fun i : Fin n => x i = true
        refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htau.symm ▸ hhw,
          (cnfEval_hypergraph_iff_hitting F x).mp hxev⟩, ?_⟩
        funext i
        simp [S]
    have hcorr := corrPerSize_le_maxCorrPerSizeClass (middleSliceDist n) hϕmono hϕ1
    change corrPerSize (middleSliceDist n) ϕ ≤ maxCorrPerSizeMono (majBool n) (middleSliceDist n) at hcorr
    rw [hprop10, hcorr_eq_slice ϕ] at hcorr
    simp only [hϕne, ↓reduceIte] at hcorr
    rw [hϕcard, ← hhit_card] at hcorr
    have hch_pos : (0 : ℝ) < (Nat.choose n K0 : ℝ) := by exact_mod_cast Nat.choose_pos hK0_le
    calc
      (minHittingCount F : ℝ) / (F.card : ℝ)
          = (Nat.choose n K0 : ℝ) *
              ((minHittingCount F : ℝ) / ((Nat.choose n K0 : ℝ) * (F.card : ℝ))) := by
            rw [mul_div_assoc', mul_div_mul_left _ _ hch_pos.ne']
      _ ≤ (Nat.choose n K0 : ℝ) * minMaxCorrPerSizeMono (majBool n) :=
          mul_le_mul_of_nonneg_left hcorr hch_pos.le
  -- Optimal monotone CNF for `middleSliceDist n` produces a valid hypergraph with `τ = K0`
  obtain ⟨ϕOpt, hCopt, h1opt, hmaxOpt⟩ :=
    maxCorrPerSizeClass_attained (monoCNF_classCovers hmono) hnc.2 (middleSliceDist n)
  have hDpos : 0 < minMaxCorrPerSizeMono (majBool n) :=
    minMaxCorrPerSizeClass_pos (monoCNF_classCovers hmono) hnc
  have hcorrOpt_pos : 0 < corrPerSize (middleSliceDist n) ϕOpt := by
    rw [← hmaxOpt]
    change 0 < maxCorrPerSizeMono (majBool n) (middleSliceDist n)
    rw [hprop10]
    exact hDpos
  have hϕOpt_ne : ϕOpt.card ≠ 0 := by
    intro h0
    simp [corrPerSize, h0] at hcorrOpt_pos
  have hϕOpt_empty_notMem : (∅ : Clause n) ∉ ϕOpt := by
    intro hmem
    have hfalse : ∀ x : Cube n, cnfEval ϕOpt x = false := fun x => by
      rw [← Bool.not_eq_true, cnfEval_eq_true_iff]
      intro h
      obtain ⟨l, hl, _⟩ := h ∅ hmem
      exact Finset.notMem_empty l hl
    have h0 : corrPerSize (middleSliceDist n) ϕOpt = 0 := by
      simp [corrPerSize, hϕOpt_ne, hfalse]
    linarith
  let FOpt : Hypergraph n := hypergraphOfMonoCNF ϕOpt
  have hFOpt_ne : FOpt.Nonempty := by
    have hcard : FOpt.card = ϕOpt.card := card_hypergraphOfMonoCNF hCopt
    exact Finset.card_pos.mp (by omega)
  have hFOpt_noEmpty : ∅ ∉ FOpt := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨C, hC, hCE⟩
    have hC0 : C = ∅ := Finset.image_eq_empty.mp hCE
    exact hϕOpt_empty_notMem (hC0 ▸ hC)
  have hFOpt_hasK0 : ∃ x ∈ hammingSlice n K0, cnfEval ϕOpt x = true := by
    by_contra hnone
    push Not at hnone
    have hfilt0 : ((hammingSlice n K0).filter (fun x => cnfEval ϕOpt x = true)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun x hx => by simp [hnone x hx]
    simp only [hcorr_eq_slice ϕOpt, hϕOpt_ne, ↓reduceIte, hfilt0] at hcorrOpt_pos
    simp at hcorrOpt_pos
  have hFOpt_tau : minHittingSize FOpt = K0 := by
    refine le_antisymm ?_ ?_
    · obtain ⟨x0, hx0S, hx0eval⟩ := hFOpt_hasK0
      have hhit := (cnfEval_mono_iff_hitting hCopt x0).mp hx0eval
      have hcard : (Finset.univ.filter fun i : Fin n => x0 i = true).card = K0 :=
        (Finset.mem_filter.mp hx0S).2
      exact Nat.sInf_le ⟨_, hhit, hcard⟩
    · refine le_csInf ?_ ?_
      · refine ⟨n, Finset.univ, fun E hE => ?_, Finset.card_fin n⟩
        rcases Finset.mem_image.mp hE with ⟨C, hC, rfl⟩
        have hCne : C.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h0 =>
          hϕOpt_empty_notMem (h0 ▸ hC)
        obtain ⟨l, hl⟩ := hCne
        exact ⟨l.var, Finset.mem_image_of_mem _ hl, Finset.mem_univ _⟩
      · rintro k ⟨S, hShit, rfl⟩
        let xS : Cube n := fun i => decide (i ∈ S)
        have heqS : Finset.univ.filter (fun i : Fin n => xS i = true) = S := by
          ext i; simp [xS]
        have hxSeval : cnfEval ϕOpt xS = true := by
          rw [cnfEval_mono_iff_hitting hCopt xS, heqS]
          exact hShit
        have hmaj : majBool n xS = true := h1opt xS hxSeval
        have hhw : n ≤ 2 * hammingWeight xS := of_decide_eq_true hmaj
        have hcardS : hammingWeight xS = S.card := by
          dsimp only [hammingWeight]; rw [heqS]
        omega
  have hFOpt_ratio : (minHittingCount FOpt : ℝ) / (FOpt.card : ℝ) =
      (Nat.choose n K0 : ℝ) * minMaxCorrPerSizeMono (majBool n) := by
    have hhit_card : minHittingCount FOpt =
        ((hammingSlice n K0).filter (fun x => cnfEval ϕOpt x = true)).card := by
      refine Finset.card_bij (fun S _ => fun i => decide (i ∈ S)) ?_ ?_ ?_
      · intro S hS
        obtain ⟨hScard, hShit⟩ := (Finset.mem_filter.mp hS).2
        rw [hFOpt_tau] at hScard
        have heq_set : Finset.univ.filter (fun i : Fin n => decide (i ∈ S) = true) = S := by
          ext i; simp
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · dsimp only [hammingWeight]; rw [heq_set]; exact hScard
        · rw [cnfEval_mono_iff_hitting hCopt, heq_set]; exact hShit
      · intro S₁ _ S₂ _ h
        ext i; have := congrFun h i; simpa using this
      · intro x hx
        have hhw : hammingWeight x = K0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
        have hxev : cnfEval ϕOpt x = true := (Finset.mem_filter.mp hx).2
        let S := Finset.univ.filter fun i : Fin n => x i = true
        refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFOpt_tau.symm ▸ hhw,
          (cnfEval_mono_iff_hitting hCopt x).mp hxev⟩, ?_⟩
        funext i; simp [S]
    have hFOpt_card : FOpt.card = ϕOpt.card := card_hypergraphOfMonoCNF hCopt
    have hD_eq : minMaxCorrPerSizeMono (majBool n) = corrPerSize (middleSliceDist n) ϕOpt := by
      rw [← hprop10]; exact hmaxOpt
    rw [hD_eq, hcorr_eq_slice ϕOpt]
    simp only [hϕOpt_ne, ↓reduceIte]
    rw [← hhit_card, ← hFOpt_card]
    have hch_pos : (0 : ℝ) < (Nat.choose n K0 : ℝ) := by exact_mod_cast Nat.choose_pos hK0_le
    rw [mul_div_assoc', mul_div_mul_left _ _ hch_pos.ne']
  have hT_eq : maxHittingRatio n K0 =
      (Nat.choose n K0 : ℝ) * minMaxCorrPerSizeMono (majBool n) := by
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨(minHittingCount FOpt : ℝ) / (FOpt.card : ℝ),
        FOpt, hFOpt_ne, hFOpt_noEmpty, hFOpt_tau, rfl⟩ ?_
      rintro r ⟨F, hFne, hFno, htau, rfl⟩
      exact hF_le F hFne hFno htau
    · rw [← hFOpt_ratio]
      have hset_fin : { r : ℝ | ∃ F : Hypergraph n, F.Nonempty ∧ ∅ ∉ F ∧ minHittingSize F = K0 ∧
          r = (minHittingCount F : ℝ) / (F.card : ℝ) }.Finite := by
        let Gset := Finset.univ.filter fun F : Hypergraph n =>
          F.Nonempty ∧ ∅ ∉ F ∧ minHittingSize F = K0
        have heq : { r : ℝ | ∃ F : Hypergraph n, F.Nonempty ∧ ∅ ∉ F ∧ minHittingSize F = K0 ∧
            r = (minHittingCount F : ℝ) / (F.card : ℝ) } =
            (Gset.image (fun F => (minHittingCount F : ℝ) / (F.card : ℝ)) : Set ℝ) := by
          ext r
          simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe,
            Finset.mem_filter, Finset.mem_univ, true_and, Gset, and_assoc, eq_comm]
        rw [heq]
        exact Finset.finite_toSet _
      exact le_csSup hset_fin.bddAbove ⟨FOpt, hFOpt_ne, hFOpt_noEmpty, hFOpt_tau, rfl⟩
  have hthm6 := hir17_theorem_6_monotone_duality hmono hnc
  have hinv_eq : (Nat.choose n K0 : ℝ) / maxHittingRatio n K0 =
      (minMaxCorrPerSizeMono (majBool n))⁻¹ := by
    rw [hT_eq]
    have hch_pos : (0 : ℝ) < (Nat.choose n K0 : ℝ) := by exact_mod_cast Nat.choose_pos hK0_le
    rw [div_mul_eq_div_div, div_self hch_pos.ne', one_div]
  refine ⟨hT_eq, ?_, ?_⟩
  · rw [hinv_eq]; exact hthm6.1
  · rw [hinv_eq]; exact hthm6.2

end HardDistributions

end PNP.Depth3FormulaDualityCore
