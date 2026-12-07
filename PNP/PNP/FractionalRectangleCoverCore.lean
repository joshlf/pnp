/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SemiMonotoneKRWComposition
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fractional Rectangle Covers, LP Strong Duality, & Protocol-Leaf Bounds

This module establishes the foundational linear-programming framework for fractional rectangle
covers of finite communication search relations (Karchmer–Kushilevitz–Nisan 1995, *SIAM J.
Discrete Math.* 8(1):76–92, `doi:10.1137/s0895480192238482`; *Structures* 1992,
`doi:10.1109/sct.1992.215401`):

1. **Abstract Set-Cover Linear Program & Exact Strong Duality (`Section 1`):**
   - Formalizes finite set-cover instances `(U, Q, mem)` with integral cover number `coverNumLP`,
     real and rational fractional covers (`IsFracCover`, `IsFracCoverQ`), and dual packings
     (`IsFracDual`, `IsFracDualQ`).
   - Proves weak duality (`lp_weak_duality`), primal and dual attainment on compact feasible
     slices (`lp_fracCover_attained`, `lp_fracDual_attained`), and **exact strong LP duality
     (`lp_strong_duality`)** via Hahn–Banach separation (`geometric_hahn_banach_closed_point`) on
     a compact convex achievable-coverage polytope in `U → ℝ`.
2. **Communication Search Relations, Monochromatic Rectangles, & Cover Numbers (`Section 2`):**
   - Defines finite communication search relations `CommRel X Y O` (`dom`, `rel`, `total`),
     combinatorial rectangles `Rect X Y`, monochromaticity `CommRel.IsMonoRect`, integral cover
     number `coverNum R`, fractional cover number `fracCover R`, and LP dual `fracDual R`.
   - Proves `kkn_lp_duality_fracCover` (`fracCover R = fracDual R`), `fracCover_le_coverNum`,
     `one_le_fracCover_of_nonempty`, and clean helper APIs (`fracCover_le_of_finset_weights`,
     `le_fracCover_of_dual`) for bounding `fracCover` without unpacking subtype boilerplate.
3. **Protocol Leaf Size & Karchmer–Wigderson Formula Specializations (`Section 3`):**
   - Defines protocol leaf size `leafSize R` over `PNP.KRWBlockCompositionCore.CommProtocol`
     and constructs monochromatic leaf-rectangle decompositions `protocolRects`, proving
     `coverNum R ≤ leafSize R` and `fracCover R ≤ coverNum R ≤ leafSize R` for total relations.
   - Specializes to non-monotone `kwCommRel f` (`KW_f`), monotone `monoKWCommRel f hf`
     (`MonoKW_f`), one-sided `1`-cover relations `oneCoverRel F`, and total function relations
     `funcRel F`, proving `fracCover (kwCommRel f) ≤ coverNum (kwCommRel f) ≤ minDeMorganLeafSize f`
     and `fracCover (monoKWCommRel f hf) ≤ coverNum (monoKWCommRel f hf) ≤ minMonoLeafSize f`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.FractionalRectangleCoverCore

open Classical
open PNP.FiniteSearch (Assignment)
open PNP.MonotoneKWAndRazborovBarrier (MonoFormula KWProtocol)
open PNP.KRWBlockCompositionCore
  (DeMorganFormula CommProtocol kwRel SolvesKW solvesKW_iff_solvesRel minDeMorganLeafSize
   minDeMorganLeafSize_pos deMorganToKW deMorganToKW_leafCount deMorganToKW_solves)
open PNP.KRWMonotoneVsNonMonotoneBarrier (IsMonotone kwMonoRel)
open PNP.SemiMonotoneKRWComposition
  (monoLeafSize minMonoLeafSize monoToCommKW monoToCommKW_leafCount_le monoToCommKW_correct)

/-! ## Section 1: Abstract Finite Set-Cover LP & Exact Strong Duality -/

section AbstractLP

variable {U Q : Type*} [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]

/-- A finite family `S : Finset Q` covers `U` with respect to `mem` when every `u : U` belongs
to some `q ∈ S`. -/
def IsSetCover (mem : U → Q → Prop) (S : Finset Q) : Prop :=
  ∀ u : U, ∃ q ∈ S, mem u q

/-- Integral set-cover number `C(mem)`: minimum cardinality of a covering subset `S ⊆ Q`. -/
noncomputable def coverNumLP (mem : U → Q → Prop) : Nat :=
  sInf { k : Nat | ∃ S : Finset Q, IsSetCover mem S ∧ S.card ≤ k }

/-- Every valid set cover `S` upper-bounds `coverNumLP mem`. -/
theorem coverNumLP_le_card {mem : U → Q → Prop} {S : Finset Q} (hS : IsSetCover mem S) :
    coverNumLP mem ≤ S.card :=
  Nat.sInf_le ⟨S, hS, le_rfl⟩

/-- When every element `u : U` belongs to at least one `q : Q`, `Finset.univ` is a set cover
and `coverNumLP mem` is achieved by a set cover of exact cardinality `coverNumLP mem`. -/
theorem coverNumLP_achievable {mem : U → Q → Prop} (hcov : ∀ u : U, ∃ q : Q, mem u q) :
    ∃ S : Finset Q, IsSetCover mem S ∧ S.card = coverNumLP mem := by
  have huniv : IsSetCover mem Finset.univ := fun u => by
    obtain ⟨q, hq⟩ := hcov u
    exact ⟨q, Finset.mem_univ q, hq⟩
  have hne : { k : Nat | ∃ S : Finset Q, IsSetCover mem S ∧ S.card ≤ k }.Nonempty :=
    ⟨Finset.univ.card, Finset.univ, huniv, le_rfl⟩
  obtain ⟨S, hS, hle⟩ := Nat.sInf_mem hne
  have hge : coverNumLP mem ≤ S.card := coverNumLP_le_card hS
  exact ⟨S, hS, Nat.le_antisymm hle hge⟩

/-- When `U` is empty, `coverNumLP mem = 0`. -/
theorem coverNumLP_eq_zero_of_isEmpty [IsEmpty U] (mem : U → Q → Prop) :
    coverNumLP mem = 0 := by
  have h0 : IsSetCover mem (∅ : Finset Q) := fun u => isEmptyElim u
  have hle : coverNumLP mem ≤ 0 := by simpa using coverNumLP_le_card h0
  exact Nat.eq_zero_of_le_zero hle

/-- Real-valued primal feasibility: nonnegative weights `w : Q → ℝ` covering every `u : U` to
total weight at least `1`. -/
def IsFracCover (mem : U → Q → Prop) (w : Q → ℝ) : Prop :=
  (∀ q : Q, 0 ≤ w q) ∧ ∀ u : U, (1 : ℝ) ≤ ∑ q ∈ Finset.univ.filter (mem u), w q

/-- Real-valued dual feasibility: nonnegative element weights `μ : U → ℝ` assigning total weight
at most `1` to every set `q : Q`. -/
def IsFracDual (mem : U → Q → Prop) (μ : U → ℝ) : Prop :=
  (∀ u : U, 0 ≤ μ u) ∧ ∀ q : Q, ∑ u ∈ Finset.univ.filter (fun u => mem u q), μ u ≤ 1

/-- Rational primal feasibility for `w : Q → ℚ`. -/
def IsFracCoverQ (mem : U → Q → Prop) (w : Q → ℚ) : Prop :=
  (∀ q : Q, 0 ≤ w q) ∧ ∀ u : U, (1 : ℚ) ≤ ∑ q ∈ Finset.univ.filter (mem u), w q

/-- Rational dual feasibility for `μ : U → ℚ`. -/
def IsFracDualQ (mem : U → Q → Prop) (μ : U → ℚ) : Prop :=
  (∀ u : U, 0 ≤ μ u) ∧ ∀ q : Q, ∑ u ∈ Finset.univ.filter (fun u => mem u q), μ u ≤ 1

/-- Fractional set-cover LP value `C_frac(mem)` over `ℝ`. -/
noncomputable def fracCoverLP (mem : U → Q → Prop) : ℝ :=
  sInf { c : ℝ | ∃ w : Q → ℝ, IsFracCover mem w ∧ ∑ q : Q, w q = c }

/-- Dual packing LP value `D_frac(mem)` over `ℝ`. -/
noncomputable def fracDualLP (mem : U → Q → Prop) : ℝ :=
  sSup { d : ℝ | ∃ μ : U → ℝ, IsFracDual mem μ ∧ ∑ u : U, μ u = d }

/-- Indicator-sum exchange identity for `mem : U → Q → Prop`. -/
private theorem sum_filter_comm_eq {α : Type*} [AddCommMonoid α]
    (mem : U → Q → Prop) (f : U → Q → α) :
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

/-- **LP Weak Duality:** every primal fractional cover has total weight at least the total mass of
every dual packing. -/
theorem lp_weak_duality {mem : U → Q → Prop} {w : Q → ℝ} {μ : U → ℝ}
    (hw : IsFracCover mem w) (hμ : IsFracDual mem μ) :
    ∑ u : U, μ u ≤ ∑ q : Q, w q := by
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
          sum_filter_comm_eq mem (fun u q => μ u * w q)
    _ = ∑ q : Q, (∑ u ∈ Finset.univ.filter (fun u => mem u q), μ u) * w q := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_mul]
    _ ≤ ∑ q : Q, 1 * w q := by
          refine Finset.sum_le_sum fun q _ => ?_
          exact mul_le_mul_of_nonneg_right (hμ.2 q) (hw.1 q)
    _ = ∑ q : Q, w q := by simp

/-- Rational LP weak duality for `IsFracCoverQ` and `IsFracDualQ`. -/
theorem lp_weak_dualityQ {mem : U → Q → Prop} {w : Q → ℚ} {μ : U → ℚ}
    (hw : IsFracCoverQ mem w) (hμ : IsFracDualQ mem μ) :
    ∑ u : U, μ u ≤ ∑ q : Q, w q := by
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
          sum_filter_comm_eq mem (fun u q => μ u * w q)
    _ = ∑ q : Q, (∑ u ∈ Finset.univ.filter (fun u => mem u q), μ u) * w q := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_mul]
    _ ≤ ∑ q : Q, 1 * w q := by
          refine Finset.sum_le_sum fun q _ => ?_
          exact mul_le_mul_of_nonneg_right (hμ.2 q) (hw.1 q)
    _ = ∑ q : Q, w q := by simp

/-- Every primal fractional cover is nonnegative coordinatewise, hence has nonnegative sum. -/
theorem lp_fracCover_nonneg (mem : U → Q → Prop) : 0 ≤ fracCoverLP mem := by
  apply Real.sInf_nonneg
  rintro c ⟨w, hw, rfl⟩
  exact Finset.sum_nonneg fun q _ => hw.1 q

/-- Every feasible primal cover `w` upper-bounds `fracCoverLP mem`. -/
theorem lp_fracCover_le_sum {mem : U → Q → Prop} {w : Q → ℝ} (hw : IsFracCover mem w) :
    fracCoverLP mem ≤ ∑ q : Q, w q := by
  refine csInf_le ⟨0, ?_⟩ ⟨w, hw, rfl⟩
  rintro c ⟨w', hw', rfl⟩
  exact Finset.sum_nonneg fun q _ => hw'.1 q

/-- Every rational primal cover `w : Q → ℚ` casts to a real primal cover. -/
theorem isFracCover_of_rat {mem : U → Q → Prop} {w : Q → ℚ} (hw : IsFracCoverQ mem w) :
    IsFracCover mem (fun q => (w q : ℝ)) := by
  refine ⟨fun q => Rat.cast_nonneg.mpr (hw.1 q), fun u => ?_⟩
  have hq : ((1 : ℚ) : ℝ) ≤ ((∑ q ∈ Finset.univ.filter (mem u), w q : ℚ) : ℝ) :=
    Rat.cast_le.mpr (hw.2 u)
  simpa using hq

/-- Every rational primal cover upper-bounds `fracCoverLP mem`. -/
theorem lp_fracCover_le_of_rat {mem : U → Q → Prop} {w : Q → ℚ} (hw : IsFracCoverQ mem w) :
    fracCoverLP mem ≤ ∑ q : Q, (w q : ℝ) :=
  lp_fracCover_le_sum (isFracCover_of_rat hw)

/-- Every rational dual packing `μ : U → ℚ` casts to a real dual packing. -/
theorem isFracDual_of_rat {mem : U → Q → Prop} {μ : U → ℚ} (hμ : IsFracDualQ mem μ) :
    IsFracDual mem (fun u => (μ u : ℝ)) := by
  refine ⟨fun u => Rat.cast_nonneg.mpr (hμ.1 u), fun q => ?_⟩
  have hq : ((∑ u ∈ Finset.univ.filter (fun u => mem u q), μ u : ℚ) : ℝ) ≤ ((1 : ℚ) : ℝ) :=
    Rat.cast_le.mpr (hμ.2 q)
  simpa using hq

/-- Every feasible dual packing `μ` lower-bounds `fracDualLP mem` whenever every `u` is covered by
some `q`. -/
theorem lp_sum_le_fracDual {mem : U → Q → Prop} (hcov : ∀ u : U, ∃ q : Q, mem u q)
    {μ : U → ℝ} (hμ : IsFracDual mem μ) :
    ∑ u : U, μ u ≤ fracDualLP mem := by
  refine le_csSup ?_ ⟨μ, hμ, rfl⟩
  refine ⟨(Fintype.card U : ℝ), ?_⟩
  rintro d ⟨μ', hμ', rfl⟩
  calc
    ∑ u : U, μ' u ≤ ∑ _u : U, (1 : ℝ) := by
      refine Finset.sum_le_sum fun u _ => ?_
      obtain ⟨q, hq⟩ := hcov u
      have hsingle : μ' u ≤ ∑ u' ∈ Finset.univ.filter (fun u' => mem u' q), μ' u' :=
        Finset.single_le_sum (fun u' _ => hμ'.1 u') (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hq⟩)
      exact hsingle.trans (hμ'.2 q)
    _ = (Fintype.card U : ℝ) := by simp

/-- Every rational dual packing lower-bounds `fracDualLP mem`. -/
theorem lp_le_fracDual_of_rat {mem : U → Q → Prop} (hcov : ∀ u : U, ∃ q : Q, mem u q)
    {μ : U → ℚ} (hμ : IsFracDualQ mem μ) :
    ∑ u : U, (μ u : ℝ) ≤ fracDualLP mem :=
  lp_sum_le_fracDual hcov (isFracDual_of_rat hμ)

/-- Closedness of a universally quantified condition in a function space. -/
private theorem isClosed_setOf_forall_local {ι α : Type*} [TopologicalSpace α] {P : ι → α → Prop}
    (hP : ∀ i, IsClosed { x : α | P i x }) :
    IsClosed { x : α | ∀ i, P i x } := by
  have heq : { x : α | ∀ i, P i x } = ⋂ i, { x : α | P i x } := by
    ext x
    simp
  rw [heq]
  exact isClosed_iInter hP

/-- Compactness of the dual feasible polytope and attainment of `fracDualLP mem`. -/
theorem lp_fracDual_attained {mem : U → Q → Prop} (hcov : ∀ u : U, ∃ q : Q, mem u q) :
    ∃ μ : U → ℝ, IsFracDual mem μ ∧ ∑ u : U, μ u = fracDualLP mem := by
  let D : Set (U → ℝ) := { μ | IsFracDual mem μ }
  have hDne : D.Nonempty := ⟨fun _ => 0, fun _ => le_rfl, fun _ => by simp⟩
  have hDsub : D ⊆ Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1) := by
    intro μ hμ u _
    refine ⟨hμ.1 u, ?_⟩
    obtain ⟨q, hq⟩ := hcov u
    have hsingle : μ u ≤ ∑ u' ∈ Finset.univ.filter (fun u' => mem u' q), μ u' :=
      Finset.single_le_sum (fun u' _ => hμ.1 u') (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hq⟩)
    exact hsingle.trans (hμ.2 q)
  have hDclosed : IsClosed D := by
    have h1 : IsClosed { μ : U → ℝ | ∀ u : U, 0 ≤ μ u } :=
      isClosed_setOf_forall_local fun u => isClosed_le continuous_const (continuous_apply u)
    have h2 : IsClosed { μ : U → ℝ | ∀ q : Q, ∑ u ∈ Finset.univ.filter (fun u => mem u q), μ u ≤ 1 } :=
      isClosed_setOf_forall_local fun q =>
        isClosed_le (by fun_prop : Continuous fun μ : U → ℝ =>
          ∑ u ∈ Finset.univ.filter (fun u => mem u q), μ u) continuous_const
    exact h1.inter h2
  have hDcomp : IsCompact D :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hDclosed hDsub
  have hobj_cont : Continuous (fun μ : U → ℝ => ∑ u : U, μ u) := by fun_prop
  obtain ⟨μ, hμD, hmax⟩ := hDcomp.exists_isMaxOn hDne hobj_cont.continuousOn
  refine ⟨μ, hμD, le_antisymm (lp_sum_le_fracDual hcov hμD) ?_⟩
  refine csSup_le ⟨∑ u : U, (0 : ℝ), fun _ => 0, ⟨fun _ => le_rfl, fun _ => by simp⟩, rfl⟩ ?_
  rintro d ⟨μ', hμ', rfl⟩
  exact hmax hμ'

/-- Compactness of a bounded primal slice and attainment of `fracCoverLP mem`. -/
theorem lp_fracCover_attained {mem : U → Q → Prop} (hcov : ∀ u : U, ∃ q : Q, mem u q) :
    ∃ w : Q → ℝ, IsFracCover mem w ∧ ∑ q : Q, w q = fracCoverLP mem := by
  let B : ℝ := (Fintype.card Q : ℝ)
  let wOnes : Q → ℝ := fun _ => 1
  have hwOnes : IsFracCover mem wOnes := by
    refine ⟨fun _ => zero_le_one, fun u => ?_⟩
    obtain ⟨q, hq⟩ := hcov u
    have hmem : q ∈ Finset.univ.filter (mem u) := Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩
    have hle : (1 : ℝ) ≤ ∑ q' ∈ Finset.univ.filter (mem u), wOnes q' := by
      simpa [wOnes] using Finset.single_le_sum (fun _ _ => (zero_le_one : (0 : ℝ) ≤ 1)) hmem
    exact hle
  have hsumOnes : ∑ q : Q, wOnes q = B := by simp [wOnes, B]
  let P : Set (Q → ℝ) := { w | IsFracCover mem w ∧ ∑ q : Q, w q ≤ B }
  have hPne : P.Nonempty := ⟨wOnes, hwOnes, hsumOnes.le⟩
  have hPsub : P ⊆ Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) B) := by
    intro w ⟨hw, hsum⟩ q _
    exact ⟨hw.1 q, (Finset.single_le_sum (fun q' _ => hw.1 q') (Finset.mem_univ q)).trans hsum⟩
  have hPclosed : IsClosed P := by
    have h1 : IsClosed { w : Q → ℝ | ∀ q : Q, 0 ≤ w q } :=
      isClosed_setOf_forall_local fun q => isClosed_le continuous_const (continuous_apply q)
    have h2 : IsClosed { w : Q → ℝ | ∀ u : U, (1 : ℝ) ≤ ∑ q ∈ Finset.univ.filter (mem u), w q } :=
      isClosed_setOf_forall_local fun u =>
        isClosed_le continuous_const (by fun_prop : Continuous fun w : Q → ℝ =>
          ∑ q ∈ Finset.univ.filter (mem u), w q)
    have h3 : IsClosed { w : Q → ℝ | ∑ q : Q, w q ≤ B } :=
      isClosed_le (by fun_prop : Continuous fun w : Q → ℝ => ∑ q : Q, w q) continuous_const
    exact (h1.inter h2).inter h3
  have hPcomp : IsCompact P :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hPclosed hPsub
  have hobj_cont : Continuous (fun w : Q → ℝ => ∑ q : Q, w q) := by fun_prop
  obtain ⟨w, hwP, hmin⟩ := hPcomp.exists_isMinOn hPne hobj_cont.continuousOn
  refine ⟨w, hwP.1, le_antisymm ?_ (lp_fracCover_le_sum hwP.1)⟩
  refine le_csInf ⟨B, wOnes, hwOnes, hsumOnes⟩ ?_
  rintro c ⟨w', hw', rfl⟩
  by_cases hleB : ∑ q : Q, w' q ≤ B
  · exact hmin ⟨hw', hleB⟩
  · have hlt : B < ∑ q : Q, w' q := lt_of_not_ge hleB
    exact hwP.2.trans hlt.le

/-- Achievable bounded coverage vectors in `U → ℝ` for total primal weight `≤ M`. -/
private def achievableCoverageSet (mem : U → Q → Prop) (M : ℝ) : Set (U → ℝ) :=
  { v | (∀ u, 0 ≤ v u ∧ v u ≤ M) ∧
    ∃ w : Q → ℝ, (∀ q, 0 ≤ w q) ∧ (∑ q : Q, w q ≤ M) ∧
      ∀ u, v u ≤ ∑ q ∈ Finset.univ.filter (mem u), w q }

private theorem achievableCoverageSet_zero_mem (mem : U → Q → Prop) {M : ℝ} (hM : 0 ≤ M) :
    (0 : U → ℝ) ∈ achievableCoverageSet mem M :=
  ⟨fun _ => ⟨le_rfl, hM⟩, fun _ => 0, fun _ => le_rfl, by simpa using hM, fun _ => by simp⟩

private theorem achievableCoverageSet_convex (mem : U → Q → Prop) (M : ℝ) :
    Convex ℝ (achievableCoverageSet mem M) := by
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
      ∑ q : Q, (a * w₁ q + b * w₂ q)
          = a * (∑ q : Q, w₁ q) + b * (∑ q : Q, w₂ q) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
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

private theorem achievableCoverageSet_isCompact (mem : U → Q → Prop) {M : ℝ} (_hM : 0 ≤ M) :
    IsCompact (achievableCoverageSet mem M) := by
  let boxW : Set (Q → ℝ) := Set.pi Set.univ fun _ => Set.Icc 0 M
  let boxV : Set (U → ℝ) := Set.pi Set.univ fun _ => Set.Icc 0 M
  let P : Set ((Q → ℝ) × (U → ℝ)) :=
    (boxW ×ˢ boxV) ∩ { p | (∑ q : Q, p.1 q ≤ M) ∧
      ∀ u : U, p.2 u ≤ ∑ q ∈ Finset.univ.filter (mem u), p.1 q }
  have hboxComp : IsCompact (boxW ×ˢ boxV) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc)
  have hPclosed : IsClosed { p : (Q → ℝ) × (U → ℝ) | (∑ q : Q, p.1 q ≤ M) ∧
      ∀ u : U, p.2 u ≤ ∑ q ∈ Finset.univ.filter (mem u), p.1 q } := by
    refine IsClosed.inter ?_ ?_
    · exact isClosed_le (by fun_prop : Continuous fun p : (Q → ℝ) × (U → ℝ) => ∑ q : Q, p.1 q)
        continuous_const
    · exact isClosed_setOf_forall_local fun u =>
        isClosed_le ((continuous_apply u).comp continuous_snd)
          (by fun_prop : Continuous fun p : (Q → ℝ) × (U → ℝ) =>
            ∑ q ∈ Finset.univ.filter (mem u), p.1 q)
  have hPcomp : IsCompact P := hboxComp.inter_right hPclosed
  have himg : Prod.snd '' P = achievableCoverageSet mem M := by
    ext v
    constructor
    · rintro ⟨⟨w, v'⟩, ⟨⟨hwbox, hvbox⟩, hsum, hcov⟩, rfl⟩
      exact ⟨fun u => hvbox u (Set.mem_univ u), w, fun q => (hwbox q (Set.mem_univ q)).1, hsum, hcov⟩
    · rintro ⟨hv, w, hw0, hsum, hcov⟩
      refine ⟨(w, v), ⟨⟨fun q _ => ⟨hw0 q, ?_⟩, fun u _ => hv u⟩, hsum, hcov⟩, rfl⟩
      exact (Finset.single_le_sum (fun q' _ => hw0 q') (Finset.mem_univ q)).trans hsum
  rw [← himg]
  exact hPcomp.image continuous_snd

private theorem linear_decomp_pi {α : Type*} [Fintype α] [DecidableEq α]
    (f : StrongDual ℝ (α → ℝ)) (v : α → ℝ) :
    f v = ∑ u : α, v u * f (Pi.single u 1) := by
  have hv : v = ∑ u : α, v u • Pi.single u (1 : ℝ) := by
    ext u'
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_smul, smul_eq_mul]

/-- **Exact LP Strong Duality (`lp_strong_duality`):**
For every finite set-cover system `(U, Q, mem)` in which every element `u : U` belongs to at least
one set `q : Q`, the primal fractional cover value equals the dual fractional packing value:
`fracCoverLP mem = fracDualLP mem`. -/
theorem lp_strong_duality {mem : U → Q → Prop} (hcov : ∀ u : U, ∃ q : Q, mem u q) :
    fracCoverLP mem = fracDualLP mem := by
  by_cases hU : IsEmpty U
  · have hP : fracCoverLP mem = 0 := by
      refine le_antisymm ?_ (lp_fracCover_nonneg mem)
      have hw0 : IsFracCover mem (fun _ : Q => (0 : ℝ)) :=
        ⟨fun _ => le_rfl, fun u => isEmptyElim u⟩
      simpa using lp_fracCover_le_sum hw0
    have hD : fracDualLP mem = 0 := by
      have hsub : { d : ℝ | ∃ μ : U → ℝ, IsFracDual mem μ ∧ ∑ u : U, μ u = d } = {0} := by
        ext d
        constructor
        · rintro ⟨μ, _, rfl⟩
          simp [Finset.univ_eq_empty]
        · rintro rfl
          exact ⟨fun _ => 0, ⟨fun u => isEmptyElim u, fun _ => by simp⟩, by simp⟩
      dsimp only [fracDualLP]
      rw [hsub, csSup_singleton]
    rw [hP, hD]
  · rw [not_isEmpty_iff] at hU
    obtain ⟨μStar, hμStar, hDval⟩ := lp_fracDual_attained hcov
    obtain ⟨wStar, hwStar, hPval⟩ := lp_fracCover_attained hcov
    have hle : fracDualLP mem ≤ fracCoverLP mem := by
      rw [← hDval, ← hPval]
      exact lp_weak_duality hwStar hμStar
    refine le_antisymm ?_ hle
    by_contra hlt
    have hstrict : fracDualLP mem < fracCoverLP mem := lt_of_not_ge hlt
    set M : ℝ := fracDualLP mem
    have hMge1 : (1 : ℝ) ≤ M := by
      let u₀ : U := Classical.arbitrary U
      let μ₀ : U → ℝ := Pi.single u₀ 1
      have hμ₀ : IsFracDual mem μ₀ := by
        refine ⟨fun u => ?_, fun q => ?_⟩
        · by_cases hu : u = u₀ <;> simp [μ₀, hu]
        · by_cases hmem : mem u₀ q
          · have hsub : Finset.univ.filter (fun u => mem u q) ⊆ Finset.univ := Finset.subset_univ _
            have hle1 : ∑ u ∈ Finset.univ.filter (fun u => mem u q), μ₀ u ≤ ∑ u : U, μ₀ u :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => by
                by_cases hu : u = u₀ <;> simp [μ₀, hu]
            have hsum : ∑ u : U, μ₀ u = 1 := by simp [μ₀]
            linarith
          · have hzero : ∀ u ∈ Finset.univ.filter (fun u => mem u q), μ₀ u = 0 := by
              intro u hu
              have hmu := (Finset.mem_filter.mp hu).2
              have hne : u ≠ u₀ := fun h => hmem (h ▸ hmu)
              simp [μ₀, hne]
            rw [Finset.sum_eq_zero hzero]
            exact zero_le_one
      have hsum₀ : ∑ u : U, μ₀ u = 1 := by simp [μ₀]
      simpa [M, hsum₀] using lp_sum_le_fracDual hcov hμ₀
    have hMpos : (0 : ℝ) < M := lt_of_lt_of_le zero_lt_one hMge1
    let ones : U → ℝ := fun _ => 1
    have hnot : ones ∉ achievableCoverageSet mem M := by
      rintro ⟨_, w, hw0, hsumM, hcovW⟩
      have hwFeas : IsFracCover mem w := ⟨hw0, hcovW⟩
      have hleP : fracCoverLP mem ≤ ∑ q : Q, w q := lp_fracCover_le_sum hwFeas
      linarith
    have hKconv := achievableCoverageSet_convex mem M
    have hKclosed : IsClosed (achievableCoverageSet mem M) :=
      (achievableCoverageSet_isCompact mem hMpos.le).isClosed
    obtain ⟨f, c, hfK, hfc⟩ := geometric_hahn_banach_closed_point hKconv hKclosed hnot
    have hcpos : (0 : ℝ) < c := by
      have hz := hfK 0 (achievableCoverageSet_zero_mem mem hMpos.le)
      simpa using hz
    let μ' : U → ℝ := fun u => (M / c) * max (f (Pi.single u 1)) 0
    have hμ' : IsFracDual mem μ' := by
      refine ⟨fun u => by positivity, fun q => ?_⟩
      let vq : U → ℝ := fun u => if mem u q ∧ 0 ≤ f (Pi.single u 1) then M else 0
      have hvqMem : vq ∈ achievableCoverageSet mem M := by
        refine ⟨fun u => ?_, Pi.single q M, fun q' => ?_, ?_, fun u => ?_⟩
        · by_cases h : mem u q ∧ 0 ≤ f (Pi.single u 1) <;> simp [vq, h, hMpos.le]
        · by_cases hq : q' = q <;> simp [Pi.single_apply, hq, hMpos.le]
        · simp [Pi.single_apply]
        · by_cases h : mem u q ∧ 0 ≤ f (Pi.single u 1)
          · have hmem : q ∈ Finset.univ.filter (mem u) := Finset.mem_filter.mpr ⟨Finset.mem_univ q, h.1⟩
            simp [vq, h, Finset.sum_filter, Pi.single_apply]
          · simp only [vq, h, ↓reduceIte]
            exact Finset.sum_nonneg fun q' _ => by
              by_cases hq : q' = q <;> simp [Pi.single_apply, hq, hMpos.le]
      have hfvq : f vq < c := hfK vq hvqMem
      have hfvq_eq : f vq = M * ∑ u ∈ Finset.univ.filter (fun u => mem u q), max (f (Pi.single u 1)) 0 := by
        rw [linear_decomp_pi f vq, Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hmem : mem u q
        · by_cases hpos : 0 ≤ f (Pi.single u 1)
          · simp [vq, hmem, hpos, max_eq_left hpos]
          · have hlt0 : f (Pi.single u 1) < 0 := lt_of_not_ge hpos
            simp [vq, hmem, hpos, max_eq_right hlt0.le]
        · simp [vq, hmem]
      rw [hfvq_eq] at hfvq
      calc
        ∑ u ∈ Finset.univ.filter (fun u => mem u q), μ' u
            = (M / c) * ∑ u ∈ Finset.univ.filter (fun u => mem u q), max (f (Pi.single u 1)) 0 := by
              simp only [μ', Finset.mul_sum]
        _ = (1 / c) * (M * ∑ u ∈ Finset.univ.filter (fun u => mem u q), max (f (Pi.single u 1)) 0) := by
              ring
        _ ≤ (1 / c) * c := by
              exact mul_le_mul_of_nonneg_left hfvq.le (by positivity)
        _ = 1 := by field_simp [hcpos.ne']
    have hμ'sum : M < ∑ u : U, μ' u := by
      have hones : f ones = ∑ u : U, f (Pi.single u 1) := by
        simpa [ones] using linear_decomp_pi f ones
      have hsum_ge : c < ∑ u : U, f (Pi.single u 1) := by simpa [hones] using hfc
      have hsum_max : ∑ u : U, f (Pi.single u 1) ≤ ∑ u : U, max (f (Pi.single u 1)) 0 :=
        Finset.sum_le_sum fun u _ => le_max_left _ _
      calc
        M = (M / c) * c := by field_simp [hcpos.ne']
        _ < (M / c) * (∑ u : U, max (f (Pi.single u 1)) 0) := by
            exact mul_lt_mul_of_pos_left (lt_of_lt_of_le hsum_ge hsum_max) (div_pos hMpos hcpos)
        _ = ∑ u : U, μ' u := by simp only [μ', Finset.mul_sum]
    have hleM : ∑ u : U, μ' u ≤ M := lp_sum_le_fracDual hcov hμ'
    linarith

/-- Fractional cover is always at most integral cover (`fracCoverLP mem ≤ coverNumLP mem`). -/
theorem lp_fracCover_le_coverNum {mem : U → Q → Prop} (hcov : ∀ u : U, ∃ q : Q, mem u q) :
    fracCoverLP mem ≤ (coverNumLP mem : ℝ) := by
  obtain ⟨S, hS, hcard⟩ := coverNumLP_achievable hcov
  let w : Q → ℝ := fun q => if q ∈ S then 1 else 0
  have hw : IsFracCover mem w := by
    refine ⟨fun q => by by_cases hq : q ∈ S <;> simp [w, hq], fun u => ?_⟩
    obtain ⟨q, hqS, hqu⟩ := hS u
    have hqF : q ∈ Finset.univ.filter (mem u) := Finset.mem_filter.mpr ⟨Finset.mem_univ q, hqu⟩
    have h1 : w q ≤ ∑ q' ∈ Finset.univ.filter (mem u), w q' :=
      Finset.single_le_sum (fun q' _ => by by_cases h : q' ∈ S <;> simp [w, h]) hqF
    simpa [w, hqS] using h1
  have hsum : ∑ q : Q, w q = (S.card : ℝ) := by
    simp [w, Finset.sum_ite, Finset.filter_mem_eq_inter]
  calc
    fracCoverLP mem ≤ ∑ q : Q, w q := lp_fracCover_le_sum hw
    _ = (S.card : ℝ) := hsum
    _ = (coverNumLP mem : ℝ) := by rw [hcard]

/-- If `U` is empty, `fracCoverLP mem = 0`. -/
theorem lp_fracCover_eq_zero_of_isEmpty [IsEmpty U] (mem : U → Q → Prop) :
    fracCoverLP mem = 0 := by
  refine le_antisymm ?_ (lp_fracCover_nonneg mem)
  have hw0 : IsFracCover mem (fun _ : Q => (0 : ℝ)) :=
    ⟨fun _ => le_rfl, fun u => isEmptyElim u⟩
  simpa using lp_fracCover_le_sum hw0

/-- If `U` is nonempty and covered, `1 ≤ fracCoverLP mem`. -/
theorem lp_one_le_fracCover_of_nonempty [Nonempty U] {mem : U → Q → Prop}
    (hcov : ∀ u : U, ∃ q : Q, mem u q) :
    (1 : ℝ) ≤ fracCoverLP mem := by
  rw [lp_strong_duality hcov]
  let u₀ : U := Classical.arbitrary U
  let μ₀ : U → ℝ := Pi.single u₀ 1
  have hμ₀ : IsFracDual mem μ₀ := by
    refine ⟨fun u => by by_cases hu : u = u₀ <;> simp [μ₀, hu], fun q => ?_⟩
    by_cases hmem : mem u₀ q
    · have hsub : Finset.univ.filter (fun u => mem u q) ⊆ Finset.univ := Finset.subset_univ _
      have hle : ∑ u ∈ Finset.univ.filter (fun u => mem u q), μ₀ u ≤ ∑ u : U, μ₀ u :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => by
          by_cases hu : u = u₀ <;> simp [μ₀, hu]
      simpa [μ₀] using hle
    · have hz : ∀ u ∈ Finset.univ.filter (fun u => mem u q), μ₀ u = 0 := by
        intro u hu
        have hne : u ≠ u₀ := fun h => hmem (h ▸ (Finset.mem_filter.mp hu).2)
        simp [μ₀, hne]
      rw [Finset.sum_eq_zero hz]
      exact zero_le_one
  have hsum : ∑ u : U, μ₀ u = 1 := by simp [μ₀]
  simpa [hsum] using lp_sum_le_fracDual hcov hμ₀

end AbstractLP

/-! ## Section 2: Finite Communication Search Relations & Rectangle Covers -/

/-- A finite combinatorial rectangle `A × B ⊆ X × Y`. -/
structure Rect (X Y : Type*) where
  -- Alice-side subset `A ⊆ X`.
  A : Finset X
  -- Bob-side subset `B ⊆ Y`.
  B : Finset Y
  deriving DecidableEq

/-- Canonical equivalence between `Rect X Y` and `Finset X × Finset Y`. -/
def Rect.equivProd (X Y : Type*) : Rect X Y ≃ Finset X × Finset Y where
  toFun q := (q.A, q.B)
  invFun p := ⟨p.1, p.2⟩
  left_inv q := by cases q; rfl
  right_inv p := by cases p; rfl

noncomputable instance instFintypeRect {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] : Fintype (Rect X Y) :=
  Fintype.ofEquiv (Finset X × Finset Y) (Rect.equivProd X Y).symm

/-- Membership `(x, y) ∈ q` of an input pair in rectangle `q = q.A × q.B`. -/
def Rect.mem {X Y : Type*} (q : Rect X Y) (x : X) (y : Y) : Prop :=
  x ∈ q.A ∧ y ∈ q.B

/-- A finite two-party communication search relation with domain `dom : X → Y → Prop` and
relation `rel : X → Y → O → Prop` guaranteed total on `dom`. -/
structure CommRel (X Y O : Type*) where
  -- Domain of valid input pairs `(x, y) ∈ X × Y` that must be covered/solved.
  dom : X → Y → Prop
  -- Admissible outputs `o : O` for `(x, y)`.
  rel : X → Y → O → Prop
  -- Totality on the domain: every valid pair `(x, y)` admits at least one output `o`.
  total : ∀ x y, dom x y → ∃ o, rel x y o

/-- Construct a `CommRel` whose domain is all of `X × Y`. -/
def CommRel.ofTotal {X Y O : Type*} (rel : X → Y → O → Prop)
    (total : ∀ x y, ∃ o, rel x y o) : CommRel X Y O where
  dom := fun _ _ => True
  rel := rel
  total := fun x y _ => total x y

/-- A communication search relation is total if every `(x, y) ∈ X × Y` lies in `dom`. -/
def CommRel.IsTotal {X Y O : Type*} (R : CommRel X Y O) : Prop :=
  ∀ x y, R.dom x y

/-- A rectangle `q = A × B` is monochromatic for `R` if a single output `o : O` is valid on all
`(x, y) ∈ A × B` (`R.rel x y o`). -/
def CommRel.IsMonoRect {X Y O : Type*} (R : CommRel X Y O) (q : Rect X Y) : Prop :=
  ∃ o : O, ∀ x ∈ q.A, ∀ y ∈ q.B, R.rel x y o

/-- Subtype of monochromatic rectangles of `R`. -/
abbrev CommRel.MonoRect {X Y O : Type*} (R : CommRel X Y O) :=
  { q : Rect X Y // R.IsMonoRect q }

/-- Subtype of valid domain pairs `(x, y)` of `R`. -/
abbrev CommRel.DomPair {X Y O : Type*} (R : CommRel X Y O) :=
  { p : X × Y // R.dom p.1 p.2 }

/-- Incidence relation between valid domain pairs `R.DomPair` and monochromatic rectangles
`R.MonoRect`. -/
def CommRel.rectMem {X Y O : Type*} (R : CommRel X Y O)
    (u : R.DomPair) (q : R.MonoRect) : Prop :=
  u.1.1 ∈ q.1.A ∧ u.1.2 ∈ q.1.B

/-- Every valid domain pair `(x, y)` is covered by the monochromatic singleton rectangle `({x}, {y})`. -/
theorem commRel_domPair_covered {X Y O : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (R : CommRel X Y O) (u : R.DomPair) :
    ∃ q : R.MonoRect, R.rectMem u q := by
  obtain ⟨o, ho⟩ := R.total u.1.1 u.1.2 u.2
  refine ⟨⟨⟨{u.1.1}, {u.1.2}⟩, o, fun x hx y hy => ?_⟩, ?_⟩
  · rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
    exact ho
  · exact ⟨Finset.mem_singleton_self _, Finset.mem_singleton_self _⟩

/-- Integral monochromatic rectangle cover number `C(R)`. -/
noncomputable def coverNum {X Y O : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (R : CommRel X Y O) : Nat :=
  coverNumLP R.rectMem

/-- Fractional rectangle cover number `C_frac(R)` over `ℝ`. -/
noncomputable def fracCover {X Y O : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (R : CommRel X Y O) : ℝ :=
  fracCoverLP R.rectMem

/-- Dual rectangle-packing LP value for `R` over `ℝ`. -/
noncomputable def fracDual {X Y O : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (R : CommRel X Y O) : ℝ :=
  fracDualLP R.rectMem

section CoverTheorems

variable {X Y O : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- **KKN LP Strong Duality (`kkn_lp_duality_fracCover`):**
For every finite communication search relation `R`, `fracCover R` equals the maximum total
mass of a nonnegative measure `μ` on `R.dom` assigning mass `≤ 1` to every monochromatic
rectangle. -/
theorem kkn_lp_duality_fracCover (R : CommRel X Y O) : fracCover R = fracDual R :=
  lp_strong_duality (commRel_domPair_covered R)

/-- Integral cover upper-bounds fractional cover: `fracCover R ≤ coverNum R`. -/
theorem fracCover_le_coverNum (R : CommRel X Y O) : fracCover R ≤ (coverNum R : ℝ) :=
  lp_fracCover_le_coverNum (commRel_domPair_covered R)

/-- Fractional cover is always nonnegative. -/
theorem fracCover_nonneg (R : CommRel X Y O) : 0 ≤ fracCover R :=
  lp_fracCover_nonneg R.rectMem

/-- Any `CommRel` with nonempty domain satisfies `1 ≤ fracCover R`. -/
theorem one_le_fracCover_of_nonempty (R : CommRel X Y O) (hne : ∃ x y, R.dom x y) :
    (1 : ℝ) ≤ fracCover R := by
  rcases hne with ⟨x, y, hxy⟩
  have : Nonempty R.DomPair := ⟨⟨(x, y), hxy⟩⟩
  exact lp_one_le_fracCover_of_nonempty (commRel_domPair_covered R)

/-- Any `CommRel` with empty domain has `fracCover R = 0` and `coverNum R = 0`. -/
theorem fracCover_and_coverNum_eq_zero_of_empty (R : CommRel X Y O) (hemp : ∀ x y, ¬ R.dom x y) :
    fracCover R = 0 ∧ coverNum R = 0 := by
  have : IsEmpty R.DomPair := ⟨fun u => hemp u.1.1 u.1.2 u.2⟩
  exact ⟨lp_fracCover_eq_zero_of_isEmpty R.rectMem, coverNumLP_eq_zero_of_isEmpty R.rectMem⟩

/-- Sum over a subtype of `α` supported on `S : Finset α` equals the sum over `S`. -/
private theorem sum_subtype_ite_mem {α : Type*} [Fintype α] [DecidableEq α]
    {P : α → Prop} {S : Finset α} (hPS : ∀ a ∈ S, P a) (f : α → ℝ) :
    (∑ a : { a : α // P a }, if a.1 ∈ S then f a.1 else 0) = ∑ a ∈ S, f a := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun a _ => a.1) ?_ ?_ ?_ ?_
  · intro a ha
    exact (Finset.mem_filter.mp ha).2
  · intro a₁ _ a₂ _ h
    exact Subtype.ext h
  · intro b hb
    exact ⟨⟨b, hPS b hb⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩
  · intro _ _
    rfl

/-- Any explicit finite set `S : Finset (Rect X Y)` of monochromatic rectangles covering `R.dom`
gives `coverNum R ≤ S.card`. -/
theorem coverNum_le_of_finset (R : CommRel X Y O) (S : Finset (Rect X Y))
    (hmono : ∀ q ∈ S, R.IsMonoRect q)
    (hcov : ∀ x y, R.dom x y → ∃ q ∈ S, x ∈ q.A ∧ y ∈ q.B) :
    coverNum R ≤ S.card := by
  let S' : Finset R.MonoRect := Finset.univ.filter (fun q : R.MonoRect => q.1 ∈ S)
  have hS' : IsSetCover R.rectMem S' := by
    intro u
    obtain ⟨q, hqS, hqx, hqy⟩ := hcov u.1.1 u.1.2 u.2
    exact ⟨⟨q, hmono q hqS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqS⟩, hqx, hqy⟩
  have hcard : S'.card ≤ S.card := by
    refine Finset.card_le_card_of_injOn (fun q : R.MonoRect => q.1) ?_ ?_
    · intro q hq
      exact (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2
    · intro _ _ _ _ h
      exact Subtype.ext h
  exact (coverNumLP_le_card hS').trans hcard

/-- Any explicit nonnegative weights `w : Rect X Y → ℝ` supported on a `Finset` `S` of
monochromatic rectangles covering every `R.dom x y` to weight `≥ 1` give
`fracCover R ≤ ∑ q ∈ S, w q`. -/
theorem fracCover_le_of_finset_weights (R : CommRel X Y O) (S : Finset (Rect X Y))
    (w : Rect X Y → ℝ) (hw0 : ∀ q ∈ S, 0 ≤ w q) (hmono : ∀ q ∈ S, R.IsMonoRect q)
    (hcov : ∀ x y, R.dom x y → (1 : ℝ) ≤ ∑ q ∈ S.filter (fun q => x ∈ q.A ∧ y ∈ q.B), w q) :
    fracCover R ≤ ∑ q ∈ S, w q := by
  let w' : R.MonoRect → ℝ := fun q => if q.1 ∈ S then w q.1 else 0
  have hw' : IsFracCover R.rectMem w' := by
    refine ⟨fun q => by by_cases hq : q.1 ∈ S <;> simp [w', hq, hw0], fun u => ?_⟩
    have hcovU := hcov u.1.1 u.1.2 u.2
    let Su := S.filter (fun q => u.1.1 ∈ q.A ∧ u.1.2 ∈ q.B)
    have hSu_mono : ∀ q ∈ Su, R.IsMonoRect q := fun q hq => hmono q (Finset.mem_filter.mp hq).1
    have hsum_sub :
        (∑ q ∈ Su, w q) ≤ ∑ q ∈ Finset.univ.filter (R.rectMem u), w' q := by
      have h1 : (∑ q ∈ Su, w q) =
          ∑ q : R.MonoRect, if q.1 ∈ Su then w q.1 else 0 :=
        (sum_subtype_ite_mem hSu_mono w).symm
      rw [h1, Finset.sum_filter]
      refine Finset.sum_le_sum fun q _ => ?_
      by_cases hqSu : q.1 ∈ Su
      · have hqS : q.1 ∈ S := (Finset.mem_filter.mp hqSu).1
        have hqMem : R.rectMem u q := (Finset.mem_filter.mp hqSu).2
        simp [hqSu, hqS, hqMem, w']
      · simp only [hqSu, ↓reduceIte]
        by_cases hqMem : R.rectMem u q
        · simp only [hqMem, ↓reduceIte]
          by_cases hqS : q.1 ∈ S
          · simp [w', hqS, hw0 q.1 hqS]
          · simp [w', hqS]
        · simp [hqMem]
    exact hcovU.trans hsum_sub
  have hsum_eq : ∑ q : R.MonoRect, w' q = ∑ q ∈ S, w q :=
    sum_subtype_ite_mem hmono w
  simpa [fracCover, hsum_eq] using lp_fracCover_le_sum hw'

/-- Any nonnegative dual weights `μ : X → Y → ℝ` assigning total mass `≤ 1` to every monochromatic
rectangle `q` of `R` lower-bound `fracCover R` by `∑ p : X × Y, if R.dom p.1 p.2 then μ p.1 p.2 else 0`. -/
theorem le_fracCover_of_dual (R : CommRel X Y O) (μ : X → Y → ℝ)
    (hμ0 : ∀ x y, 0 ≤ μ x y)
    (hμrect : ∀ q : Rect X Y, R.IsMonoRect q →
      ∑ x ∈ q.A, ∑ y ∈ q.B, (if R.dom x y then μ x y else 0) ≤ 1) :
    (∑ p : X × Y, if R.dom p.1 p.2 then μ p.1 p.2 else 0) ≤ fracCover R := by
  let μ' : R.DomPair → ℝ := fun u => μ u.1.1 u.1.2
  have hμ' : IsFracDual R.rectMem μ' := by
    refine ⟨fun u => hμ0 u.1.1 u.1.2, fun q => ?_⟩
    have hrect := hμrect q.1 q.2
    have hsum_eq :
        (∑ u ∈ Finset.univ.filter (fun u => R.rectMem u q), μ' u) =
        ∑ x ∈ q.1.A, ∑ y ∈ q.1.B, (if R.dom x y then μ x y else 0) := by
      have h1 :
          (∑ u ∈ Finset.univ.filter (fun u => R.rectMem u q), μ' u) =
          ∑ p ∈ (q.1.A ×ˢ q.1.B).filter (fun p => R.dom p.1 p.2), μ p.1 p.2 := by
        refine Finset.sum_bij (fun u _ => u.1) ?_ ?_ ?_ ?_
        · intro u hu
          have hmem := (Finset.mem_filter.mp hu).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr hmem, u.2⟩
        · intro u₁ _ u₂ _ h
          exact Subtype.ext h
        · intro p hp
          obtain ⟨hpProd, hpDom⟩ := Finset.mem_filter.mp hp
          exact ⟨⟨p, hpDom⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_product.mp hpProd⟩, rfl⟩
        · intro _ _
          rfl
      rw [h1, Finset.sum_filter, Finset.sum_product]
    rw [hsum_eq]
    exact hrect
  have hsum_dom :
      (∑ u : R.DomPair, μ' u) = ∑ p : X × Y, if R.dom p.1 p.2 then μ p.1 p.2 else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun u _ => u.1) ?_ ?_ ?_ ?_
    · intro u _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩
    · intro u₁ _ u₂ _ h
      exact Subtype.ext h
    · intro p hp
      exact ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩
    · intro _ _
      rfl
  rw [kkn_lp_duality_fracCover R, ← hsum_dom]
  exact lp_sum_le_fracDual (commRel_domPair_covered R) hμ'

end CoverTheorems

/-! ## Section 3: Protocol Leaf Size & Karchmer–Wigderson Formula Specializations -/

section ProtocolsAndKW

/-- Minimum leaf count of a deterministic communication protocol solving `R`. -/
noncomputable def leafSize {X Y O : Type} (R : CommRel X Y O) : Nat :=
  sInf { k : Nat | ∃ π : CommProtocol X Y O, π.SolvesRel R.dom R.rel ∧ π.leafCount ≤ k }

/-- Constructive decomposition of `A × B` into the leaf rectangles of a `CommProtocol`. -/
def protocolRects {X Y O : Type} [DecidableEq X] [DecidableEq Y]
    (A : Finset X) (B : Finset Y) : CommProtocol X Y O → List (Rect X Y)
  | .leaf _ => [⟨A, B⟩]
  | .alice bit onF onT =>
      protocolRects (A.filter fun x => !bit x) B onF ++
      protocolRects (A.filter fun x => bit x) B onT
  | .bob bit onF onT =>
      protocolRects A (B.filter fun y => !bit y) onF ++
      protocolRects A (B.filter fun y => bit y) onT

/-- The number of rectangles produced by `protocolRects` equals `π.leafCount`. -/
theorem protocolRects_length {X Y O : Type} [DecidableEq X] [DecidableEq Y]
    (A : Finset X) (B : Finset Y) (π : CommProtocol X Y O) :
    (protocolRects A B π).length = π.leafCount := by
  induction π generalizing A B with
  | leaf _ => rfl
  | alice _ onF onT ihF ihT =>
      simp [protocolRects, CommProtocol.leafCount, ihF, ihT]
  | bob _ onF onT ihF ihT =>
      simp [protocolRects, CommProtocol.leafCount, ihF, ihT]

/-- `protocolRects A B π` covers every `(x, y) ∈ A × B`. -/
theorem protocolRects_covers {X Y O : Type} [DecidableEq X] [DecidableEq Y] :
    ∀ (A : Finset X) (B : Finset Y) (π : CommProtocol X Y O) (x : X) (y : Y),
      x ∈ A → y ∈ B → ∃ q ∈ protocolRects A B π, x ∈ q.A ∧ y ∈ q.B
  | A, B, .leaf _, x, y, hx, hy =>
      ⟨⟨A, B⟩, List.mem_cons_self, hx, hy⟩
  | A, B, .alice bit onF onT, x, y, hx, hy => by
      dsimp only [protocolRects]
      cases hbx : bit x with
      | false =>
          obtain ⟨q, hqmem, hqx, hqy⟩ := protocolRects_covers (A.filter fun x => !bit x) B onF x y
            (Finset.mem_filter.mpr ⟨hx, by simp [hbx]⟩) hy
          exact ⟨q, List.mem_append_left _ hqmem, hqx, hqy⟩
      | true =>
          obtain ⟨q, hqmem, hqx, hqy⟩ := protocolRects_covers (A.filter fun x => bit x) B onT x y
            (Finset.mem_filter.mpr ⟨hx, hbx⟩) hy
          exact ⟨q, List.mem_append_right _ hqmem, hqx, hqy⟩
  | A, B, .bob bit onF onT, x, y, hx, hy => by
      dsimp only [protocolRects]
      cases hby : bit y with
      | false =>
          obtain ⟨q, hqmem, hqx, hqy⟩ := protocolRects_covers A (B.filter fun y => !bit y) onF x y
            hx (Finset.mem_filter.mpr ⟨hy, by simp [hby]⟩)
          exact ⟨q, List.mem_append_left _ hqmem, hqx, hqy⟩
      | true =>
          obtain ⟨q, hqmem, hqx, hqy⟩ := protocolRects_covers A (B.filter fun y => bit y) onT x y
            hx (Finset.mem_filter.mpr ⟨hy, hby⟩)
          exact ⟨q, List.mem_append_right _ hqmem, hqx, hqy⟩

/-- Every rectangle produced by `protocolRects` on a protocol solving `R` everywhere on `A × B`
is monochromatic for `R`. -/
theorem protocolRects_mono {X Y O : Type} [DecidableEq X] [DecidableEq Y] (R : CommRel X Y O) :
    ∀ (A : Finset X) (B : Finset Y) (π : CommProtocol X Y O),
      (∀ x ∈ A, ∀ y ∈ B, R.rel x y (π.run x y)) →
      ∀ q ∈ protocolRects A B π, R.IsMonoRect q
  | A, B, .leaf o, hsol, q, hq => by
      rw [protocolRects, List.mem_singleton] at hq
      subst hq
      exact ⟨o, fun x hx y hy => hsol x hx y hy⟩
  | A, B, .alice bit onF onT, hsol, q, hq => by
      dsimp only [protocolRects] at hq
      rcases List.mem_append.mp hq with hqF | hqT
      · refine protocolRects_mono R (A.filter fun x => !bit x) B onF ?_ q hqF
        intro x hx y hy
        obtain ⟨hxA, hbx⟩ := Finset.mem_filter.mp hx
        have hbf : bit x = false := by cases h : bit x <;> simp_all
        have h := hsol x hxA y hy
        simpa only [CommProtocol.run, hbf, Bool.false_eq_true, ↓reduceIte] using h
      · refine protocolRects_mono R (A.filter fun x => bit x) B onT ?_ q hqT
        intro x hx y hy
        obtain ⟨hxA, hbx⟩ := Finset.mem_filter.mp hx
        have h := hsol x hxA y hy
        simpa only [CommProtocol.run, hbx, ↓reduceIte] using h
  | A, B, .bob bit onF onT, hsol, q, hq => by
      dsimp only [protocolRects] at hq
      rcases List.mem_append.mp hq with hqF | hqT
      · refine protocolRects_mono R A (B.filter fun y => !bit y) onF ?_ q hqF
        intro x hx y hy
        obtain ⟨hyB, hby⟩ := Finset.mem_filter.mp hy
        have hbf : bit y = false := by cases h : bit y <;> simp_all
        have h := hsol x hx y hyB
        simpa only [CommProtocol.run, hbf, Bool.false_eq_true, ↓reduceIte] using h
      · refine protocolRects_mono R A (B.filter fun y => bit y) onT ?_ q hqT
        intro x hx y hy
        obtain ⟨hyB, hby⟩ := Finset.mem_filter.mp hy
        have h := hsol x hx y hyB
        simpa only [CommProtocol.run, hby, ↓reduceIte] using h

/-- Any deterministic protocol `π` solving a total relation `R` bounds `coverNum R ≤ π.leafCount`. -/
theorem coverNum_le_protocol_leafCount {X Y O : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] {R : CommRel X Y O} (hTot : R.IsTotal)
    {π : CommProtocol X Y O} (hsol : π.SolvesRel R.dom R.rel) :
    coverNum R ≤ π.leafCount := by
  let S := (protocolRects (Finset.univ : Finset X) (Finset.univ : Finset Y) π).toFinset
  have hmono : ∀ q ∈ S, R.IsMonoRect q := by
    intro q hq
    refine protocolRects_mono R Finset.univ Finset.univ π ?_ q (List.mem_toFinset.mp hq)
    intro x _ y _
    exact hsol x y (hTot x y)
  have hcov : ∀ x y, R.dom x y → ∃ q ∈ S, x ∈ q.A ∧ y ∈ q.B := by
    intro x y _
    obtain ⟨q, hqmem, hqx, hqy⟩ :=
      protocolRects_covers Finset.univ Finset.univ π x y (Finset.mem_univ x) (Finset.mem_univ y)
    exact ⟨q, List.mem_toFinset.mpr hqmem, hqx, hqy⟩
  calc
    coverNum R ≤ S.card := coverNum_le_of_finset R S hmono hcov
    _ ≤ (protocolRects Finset.univ Finset.univ π).length := List.toFinset_card_le _
    _ = π.leafCount := protocolRects_length Finset.univ Finset.univ π

/-- For any total relation `R` admitting at least one solving protocol, `coverNum R ≤ leafSize R`. -/
theorem coverNum_le_leafSize {X Y O : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] {R : CommRel X Y O} (hTot : R.IsTotal)
    (hex : ∃ π : CommProtocol X Y O, π.SolvesRel R.dom R.rel) :
    coverNum R ≤ leafSize R := by
  rcases hex with ⟨π₀, hπ₀⟩
  have hne : { k : Nat | ∃ π : CommProtocol X Y O, π.SolvesRel R.dom R.rel ∧ π.leafCount ≤ k }.Nonempty :=
    ⟨π₀.leafCount, π₀, hπ₀, le_rfl⟩
  obtain ⟨π, hπsol, hle⟩ := Nat.sInf_mem hne
  exact (coverNum_le_protocol_leafCount hTot hπsol).trans hle

/-- Fundamental chain `fracCover R ≤ coverNum R ≤ leafSize R` for any total `CommRel`
admitting a solving protocol. -/
theorem fracCover_le_coverNum_le_leafSize {X Y O : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] {R : CommRel X Y O} (hTot : R.IsTotal)
    (hex : ∃ π : CommProtocol X Y O, π.SolvesRel R.dom R.rel) :
    fracCover R ≤ (coverNum R : ℝ) ∧ coverNum R ≤ leafSize R :=
  ⟨fracCover_le_coverNum R, coverNum_le_leafSize hTot hex⟩

/-- Alice's input set `f⁻¹(1)` for the Karchmer–Wigderson game `KW_f`. -/
abbrev KWAlice {n : Nat} (f : Assignment n → Bool) : Type :=
  { x : Assignment n // f x = true }

/-- Bob's input set `f⁻¹(0)` for the Karchmer–Wigderson game `KW_f`. -/
abbrev KWBob {n : Nat} (f : Assignment n → Bool) : Type :=
  { y : Assignment n // f y = false }

/-- Non-monotone Karchmer–Wigderson search relation `KW_f` as a total `CommRel`. -/
def kwCommRel {n : Nat} (f : Assignment n → Bool) :
    CommRel (KWAlice f) (KWBob f) (Fin n) :=
  CommRel.ofTotal (fun x y i => x.1 i ≠ y.1 i) fun x y => by
    by_contra hnone
    have hsame : x.1 = y.1 := by
      funext i
      by_contra hdiff
      exact hnone ⟨i, hdiff⟩
    have hx := x.2
    have hy := y.2
    rw [hsame, hy] at hx
    cases hx

/-- Monotone Karchmer–Wigderson search relation `MonoKW_f` for monotone `f : Assignment n → Bool`. -/
def monoKWCommRel {n : Nat} (f : Assignment n → Bool) (hf : IsMonotone f) :
    CommRel (KWAlice f) (KWBob f) (Fin n) :=
  CommRel.ofTotal (fun x y i => x.1 i = true ∧ y.1 i = false) fun x y => by
    by_contra hnone
    have hle : ∀ i : Fin n, x.1 i = true → y.1 i = true := by
      intro i hxi
      by_contra hyi
      have hyf : y.1 i = false := Bool.eq_false_iff.mpr hyi
      exact hnone ⟨i, hxi, hyf⟩
    have hyt := hf x.1 y.1 hle x.2
    rw [y.2] at hyt
    cases hyt

/-- Pull back a `CommProtocol` on `Assignment n × Assignment n` to `KWAlice f × KWBob f`. -/
private def restrictProtocolToKW {n : Nat} (f : Assignment n → Bool) :
    CommProtocol (Assignment n) (Assignment n) (Fin n) →
    CommProtocol (KWAlice f) (KWBob f) (Fin n)
  | .leaf i => .leaf i
  | .alice bit onF onT =>
      .alice (fun x => bit x.1) (restrictProtocolToKW f onF) (restrictProtocolToKW f onT)
  | .bob bit onF onT =>
      .bob (fun y => bit y.1) (restrictProtocolToKW f onF) (restrictProtocolToKW f onT)

private theorem restrictProtocolToKW_leafCount {n : Nat} (f : Assignment n → Bool)
    (π : CommProtocol (Assignment n) (Assignment n) (Fin n)) :
    (restrictProtocolToKW f π).leafCount = π.leafCount := by
  induction π with
  | leaf _ => rfl
  | alice _ _ _ ihF ihT => simp [restrictProtocolToKW, CommProtocol.leafCount, ihF, ihT]
  | bob _ _ _ ihF ihT => simp [restrictProtocolToKW, CommProtocol.leafCount, ihF, ihT]

private theorem restrictProtocolToKW_run {n : Nat} (f : Assignment n → Bool)
    (π : CommProtocol (Assignment n) (Assignment n) (Fin n))
    (x : KWAlice f) (y : KWBob f) :
    (restrictProtocolToKW f π).run x y = π.run x.1 y.1 := by
  induction π with
  | leaf _ => rfl
  | alice bit onF onT ihF ihT =>
      dsimp only [restrictProtocolToKW, CommProtocol.run]
      split_ifs <;> simp [ihF, ihT]
  | bob bit onF onT ihF ihT =>
      dsimp only [restrictProtocolToKW, CommProtocol.run]
      split_ifs <;> simp [ihF, ihT]

/-- Every `DeMorganFormula n` computing `f` (`0 < n`) yields a cover of `kwCommRel f` of size
at most `φ.leafSize`. -/
theorem kwCommRel_coverNum_le_deMorgan_leafSize {n : Nat} (hn : 0 < n)
    {f : Assignment n → Bool} {φ : DeMorganFormula n} (hev : ∀ x, φ.eval x = f x) :
    coverNum (kwCommRel f) ≤ φ.leafSize := by
  let π := deMorganToKW hn φ
  have hsol : (restrictProtocolToKW f π).SolvesRel (kwCommRel f).dom (kwCommRel f).rel := by
    intro x y _
    rw [restrictProtocolToKW_run]
    have hkw := deMorganToKW_solves hn φ x.1 y.1
    dsimp only [kwCommRel, CommRel.ofTotal]
    refine hkw (by rw [hev]; exact x.2) ?_
    dsimp only
    rw [hev, y.2]
    rfl
  calc
    coverNum (kwCommRel f) ≤ (restrictProtocolToKW f π).leafCount :=
      coverNum_le_protocol_leafCount (fun _ _ => trivial) hsol
    _ = π.leafCount := restrictProtocolToKW_leafCount f π
    _ = φ.leafSize := deMorganToKW_leafCount hn φ

/-- Unconditional cover bound `coverNum (kwCommRel f) ≤ minDeMorganLeafSize f` for all `n`. -/
theorem kwCommRel_coverNum_le_minDeMorganLeafSize {n : Nat} (f : Assignment n → Bool) :
    coverNum (kwCommRel f) ≤ minDeMorganLeafSize f := by
  by_cases hn : 0 < n
  · obtain ⟨φ, hsz, hev⟩ := PNP.KRWBlockCompositionCore.minDeMorganLeafSize_achievable f
    exact (kwCommRel_coverNum_le_deMorgan_leafSize hn hev).trans hsz
  · have hn0 : n = 0 := by omega
    subst hn0
    have hemp : ∀ x : KWAlice f, ∀ y : KWBob f, ¬ (kwCommRel f).dom x y := by
      intro x y _
      have hxy : x.1 = y.1 := funext fun i => Fin.elim0 i
      have hx := x.2
      rw [hxy, y.2] at hx
      cases hx
    have hzero := (fracCover_and_coverNum_eq_zero_of_empty (kwCommRel f) hemp).2
    rw [hzero]
    exact Nat.zero_le _

/-- Unconditional fractional cover lower bound `fracCover (kwCommRel f) ≤ minDeMorganLeafSize f`. -/
theorem kwCommRel_fracCover_le_minDeMorganLeafSize {n : Nat} (f : Assignment n → Bool) :
    fracCover (kwCommRel f) ≤ (minDeMorganLeafSize f : ℝ) := by
  have h1 := fracCover_le_coverNum (kwCommRel f)
  have h2 : (coverNum (kwCommRel f) : ℝ) ≤ (minDeMorganLeafSize f : ℝ) :=
    Nat.cast_le.mpr (kwCommRel_coverNum_le_minDeMorganLeafSize f)
  exact h1.trans h2

/-- Every `MonoFormula n` computing `f` (`0 < n`) yields a cover of `monoKWCommRel f hf` of size
at most `monoLeafSize φ`. -/
theorem monoKWCommRel_coverNum_le_monoLeafSize {n : Nat} (hn : 0 < n)
    {f : Assignment n → Bool} (hf : IsMonotone f)
    {φ : MonoFormula n} (hev : ∀ x, φ.eval x = f x) :
    coverNum (monoKWCommRel f hf) ≤ monoLeafSize φ := by
  let π := monoToCommKW hn φ
  have hsol :
      (restrictProtocolToKW f π).SolvesRel (monoKWCommRel f hf).dom (monoKWCommRel f hf).rel := by
    intro x y _
    rw [restrictProtocolToKW_run]
    have hkw := monoToCommKW_correct hn φ x.1 y.1 (by rw [hev]; exact x.2) (by rw [hev]; exact y.2)
    simpa [monoKWCommRel, CommRel.ofTotal, kwMonoRel] using hkw
  calc
    coverNum (monoKWCommRel f hf) ≤ (restrictProtocolToKW f π).leafCount :=
      coverNum_le_protocol_leafCount (fun _ _ => trivial) hsol
    _ = π.leafCount := restrictProtocolToKW_leafCount f π
    _ ≤ monoLeafSize φ := monoToCommKW_leafCount_le hn φ

/-- Unconditional cover bound `coverNum (monoKWCommRel f hf) ≤ minMonoLeafSize f`. -/
theorem monoKWCommRel_coverNum_le_minMonoLeafSize {n : Nat}
    (f : Assignment n → Bool) (hf : IsMonotone f) :
    coverNum (monoKWCommRel f hf) ≤ minMonoLeafSize f := by
  by_cases hn : 0 < n
  · obtain ⟨φ, hsz, hev⟩ := PNP.SemiMonotoneKRWComposition.minMonoLeafSize_achievable hf
    exact (monoKWCommRel_coverNum_le_monoLeafSize hn hf hev).trans (by omega)
  · have hn0 : n = 0 := by omega
    subst hn0
    have hemp : ∀ x : KWAlice f, ∀ y : KWBob f, ¬ (monoKWCommRel f hf).dom x y := by
      intro x y _
      have hxy : x.1 = y.1 := funext fun i => Fin.elim0 i
      have hx := x.2
      rw [hxy, y.2] at hx
      cases hx
    rw [(fracCover_and_coverNum_eq_zero_of_empty (monoKWCommRel f hf) hemp).2]
    exact Nat.zero_le _

/-- Unconditional fractional cover lower bound `fracCover (monoKWCommRel f hf) ≤ minMonoLeafSize f`. -/
theorem monoKWCommRel_fracCover_le_minMonoLeafSize {n : Nat}
    (f : Assignment n → Bool) (hf : IsMonotone f) :
    fracCover (monoKWCommRel f hf) ≤ (minMonoLeafSize f : ℝ) := by
  have h1 := fracCover_le_coverNum (monoKWCommRel f hf)
  have h2 : (coverNum (monoKWCommRel f hf) : ℝ) ≤ (minMonoLeafSize f : ℝ) :=
    Nat.cast_le.mpr (monoKWCommRel_coverNum_le_minMonoLeafSize f hf)
  exact h1.trans h2

/-- General monotonicity of `coverNum` and `fracCover` when `R₁` and `R₂` share the same
domain and every monochromatic rectangle of `R₂` is also monochromatic for `R₁`. -/
theorem coverNum_and_fracCover_mono {X Y O₁ O₂ : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (R₁ : CommRel X Y O₁) (R₂ : CommRel X Y O₂)
    (hdom : R₁.dom = R₂.dom)
    (hmono : ∀ q : Rect X Y, R₂.IsMonoRect q → R₁.IsMonoRect q) :
    coverNum R₁ ≤ coverNum R₂ ∧ fracCover R₁ ≤ fracCover R₂ := by
  have hdom' : ∀ x y, R₁.dom x y ↔ R₂.dom x y := fun x y => by rw [hdom]
  constructor
  · obtain ⟨S, hS, hcard⟩ := coverNumLP_achievable (commRel_domPair_covered R₂)
    let S' : Finset R₁.MonoRect := Finset.univ.filter (fun q : R₁.MonoRect =>
      ∃ h : R₂.IsMonoRect q.1, (⟨q.1, h⟩ : R₂.MonoRect) ∈ S)
    have hS' : IsSetCover R₁.rectMem S' := by
      intro u
      obtain ⟨q, hqS, hqu⟩ := hS ⟨u.1, (hdom' _ _).mp u.2⟩
      refine ⟨⟨q.1, hmono q.1 q.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2, hqS⟩, hqu⟩
    let Simg : Finset (Rect X Y) := S.image (Subtype.val : R₂.MonoRect → Rect X Y)
    have himg : Simg.card ≤ S.card := Finset.card_image_le
    calc
      coverNum R₁ ≤ S'.card := coverNumLP_le_card hS'
      _ ≤ Simg.card := by
        refine Finset.card_le_card_of_injOn (fun q : R₁.MonoRect => q.1) ?_ ?_
        · intro q hq
          obtain ⟨hq2, hqS⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2
          exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(⟨q.1, hq2⟩ : R₂.MonoRect), hqS, rfl⟩)
        · intro _ _ _ _ h
          exact Subtype.ext h
      _ ≤ S.card := himg
      _ = coverNum R₂ := hcard
  · obtain ⟨μ, hμ, hsum⟩ := lp_fracDual_attained (commRel_domPair_covered R₁)
    let μ₂ : R₂.DomPair → ℝ := fun u => μ ⟨u.1, (hdom' _ _).mpr u.2⟩
    have hμ₂ : IsFracDual R₂.rectMem μ₂ := by
      refine ⟨fun u => hμ.1 _, fun q => ?_⟩
      let q₁ : R₁.MonoRect := ⟨q.1, hmono q.1 q.2⟩
      have heq :
          (∑ u ∈ Finset.univ.filter (fun u => R₂.rectMem u q), μ₂ u) =
          ∑ u ∈ Finset.univ.filter (fun u => R₁.rectMem u q₁), μ u := by
        refine Finset.sum_bij (fun u _ => ⟨u.1, (hdom' _ _).mpr u.2⟩) ?_ ?_ ?_ ?_
        · intro u hu
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
        · intro u₁ _ u₂ _ h
          exact Subtype.ext (congrArg (fun u : R₁.DomPair => u.1) h)
        · intro u₁ hu₁
          exact ⟨⟨u₁.1, (hdom' _ _).mp u₁.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu₁).2⟩,
            Subtype.ext rfl⟩
        · intro _ _
          rfl
      rw [heq]
      exact hμ.2 q₁
    have hsum_eq : ∑ u : R₂.DomPair, μ₂ u = ∑ u : R₁.DomPair, μ u := by
      refine Finset.sum_bij (fun u _ => ⟨u.1, (hdom' _ _).mpr u.2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro _ _ _ _ h; exact Subtype.ext (congrArg (fun u : R₁.DomPair => u.1) h)
      · intro u₁ _
        exact ⟨⟨u₁.1, (hdom' _ _).mp u₁.2⟩, Finset.mem_univ _, Subtype.ext rfl⟩
      · intro _ _; rfl
    rw [kkn_lp_duality_fracCover R₁, kkn_lp_duality_fracCover R₂]
    dsimp only [fracDual]
    rw [← hsum, ← hsum_eq]
    exact lp_sum_le_fracDual (commRel_domPair_covered R₂) hμ₂

/-- Every monochromatic rectangle for `MonoKW_f` is monochromatic for `KW_f`, hence
`coverNum (kwCommRel f) ≤ coverNum (monoKWCommRel f hf)` and
`fracCover (kwCommRel f) ≤ fracCover (monoKWCommRel f hf)`. -/
theorem kwCommRel_le_monoKWCommRel {n : Nat} (f : Assignment n → Bool) (hf : IsMonotone f) :
    coverNum (kwCommRel f) ≤ coverNum (monoKWCommRel f hf) ∧
    fracCover (kwCommRel f) ≤ fracCover (monoKWCommRel f hf) := by
  refine coverNum_and_fracCover_mono (kwCommRel f) (monoKWCommRel f hf) rfl ?_
  rintro q ⟨i, hi⟩
  refine ⟨i, fun x hx y hy => ?_⟩
  obtain ⟨h1, h0⟩ := hi x hx y hy
  simp [kwCommRel, CommRel.ofTotal, h1, h0]

/-- One-sided `1`-cover communication relation for a Boolean matrix `F : X → Y → Bool`,
whose domain is `F⁻¹(true)` and whose monochromatic rectangles are all `1`-monochromatic
rectangles `A × B ⊆ F⁻¹(true)`. -/
def oneCoverRel {X Y : Type*} (F : X → Y → Bool) : CommRel X Y Unit where
  dom x y := F x y = true
  rel x y _ := F x y = true
  total _ _ h := ⟨(), h⟩

/-- Total two-sided communication relation for computing a Boolean function `F : X → Y → Bool`. -/
def funcRel {X Y : Type*} (F : X → Y → Bool) : CommRel X Y Bool :=
  CommRel.ofTotal (fun x y b => F x y = b) fun x y => ⟨F x y, rfl⟩

/-- Characterization of monochromatic rectangles of `oneCoverRel F`: every pair `(x, y) ∈ A × B`
must satisfy `F x y = true`. -/
theorem oneCoverRel_isMonoRect_iff {X Y : Type*} (F : X → Y → Bool) (q : Rect X Y) :
    (oneCoverRel F).IsMonoRect q ↔ ∀ x ∈ q.A, ∀ y ∈ q.B, F x y = true := by
  constructor
  · rintro ⟨_, h⟩
    exact h
  · intro h
    exact ⟨(), h⟩

end ProtocolsAndKW

end PNP.FractionalRectangleCoverCore
