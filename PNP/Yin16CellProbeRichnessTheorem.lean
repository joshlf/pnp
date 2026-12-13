/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.Yin16RichnessAndClaim34Core
import PNP.Yin16FiniteMartonHarperCore

/-!
# Yin '16 Cell-Probe Richness Theorem & Static ANN Lower Bounds (`§4` & `§5.1`, `Thms 1.1–1.2`)

This module formalizes Sections 4–5.1 and Theorems 1.1–1.2 of Yitong Yin, *"Simple average-case
lower bounds for approximate near-neighbor from isoperimetric inequalities"*, ICALP 2016 (LIPIcs
Vol. 55, Art. 84, `https://doi.org/10.4230/LIPIcs.ICALP.2016.84`;
`https://arxiv.org/abs/1602.05391`), strictly excluding Section 5.2 (`ℓ_∞`):

1. **Product Cubes & Conjunction Union Bounds (`Section 1`):**
   - `cubeSubset`: `C^n ⊆ (Fin n → Y)` with exact mass formula `probSet_prodSeq_cube`.
   - `probEvent_prodSeq_exists_le`: union bound over `Fin n → Y` yielding
     `1 - β` density of `1`-instances for conjunctions and `(γ, λ)-ANN`.
2. **Repaired `Lemma 4.1` (`Section 2`, `[YIN16-E2]` & `w ≪ log₂(s / Δ)` Gap Fix):**
   - `yin16_lemma_4_1_repaired` & `yin16_lemma_4_1_total_conjunction`: repairs both the
     degenerate `sw ≤ n log₂ Ψ` log base via `max(2, s w / (n log₂ Ψ))` AND the small-word
     gap via `Δ = ⌊n log₂ Ψ / (32 (w + log₂ max(2, s / (n log₂ Ψ))))⌋`, covering all `t ≥ 0`
     (via `Δ = 0` lower bound `α^2 / 16 ≤ t` and `Δ = s` capacity bound `L_Ψ / 2 < s w`).
3. **Metric Expansion & Static ANN Lower Bounds (`Section 3`, `Prop 5.1`, `Cor 5.2`, `Thms 1.1, 1.2, 5.4`):**
   - `yin16_proposition_5_1_ann_no_rect`, `yin16_corollary_5_2_ann_lb`,
     `yin16_corollary_5_2_las_vegas`, `yin16_theorem_1_2_metric_ann_lb`,
     `yin16_theorem_5_4_hamming_ann_lb` (deterministic & Las Vegas), and
     `yin16_theorem_1_1_hamming_ann_single_lb`.
-/

set_option autoImplicit false

namespace PNP.Yin16CellProbeRichnessTheorem

open scoped BigOperators
open PNP.IK10MomentMethodChernoffCore
  (ProbDist probEvent expect probEvent_or_le probEvent_mono probEvent_not
   probEvent_nonneg expect_const)
open PNP.BassilySmithShuffleSeparationCore (prodSeqProbDist)
open PNP.KK16GapHammingPaleyZygmundCore (hammingDist)
open PNP.Yin16RichnessAndClaim34Core
  (DetCellProbeScheme LasVegasCellProbeScheme pairProbDist probEvent_pairProbDist
   probSet probSet_nonneg probSet_le_one probSet_mono posQueries resolvedPosQueries
   bestCellSample bestCellSample_max CellSampleCert cellSampleCert
   proposition_3_2_same_cert_same_queries proposition_3_5_popular_cert
   claim33_good_databases yin16_lemma_3_1_richness_base2 las_vegas_fix_coins)
open PNP.Yin16FiniteMartonHarperCore
  (neighborhood neighborhoodSet IsWeaklyIndep IsPhiPsiExpanding
   yin16_e3_repaired_dim_radius unifCubeProbDist hamming_weak_indep
   hamming_finite_marton_expanding)

/-! ## Section 1: Product Cubes & Conjunction Union Bounds -/

section ProdCubeAndUnion

/-- Cartesian power `C^n` inside `Fin n → Y`. -/
def cubeSubset {Y : Type} [Fintype Y] [DecidableEq Y] (n : Nat) (C : Finset Y) :
    Finset (Fin n → Y) :=
  Finset.univ.filter fun y => ∀ i : Fin n, y i ∈ C

/-- Exact product measure of `cubeSubset n C` under `prodSeqProbDist Y n (fun _ => ν)`. -/
theorem probSet_prodSeq_cube {Y : Type} [Fintype Y] [DecidableEq Y] (ν : ProbDist Y) :
    ∀ (n : Nat) (C : Finset Y),
      probSet (prodSeqProbDist Y n (fun _ => ν)) (cubeSubset n C) = (probSet ν C) ^ n
  | 0, C => by
      have huniq : cubeSubset 0 C = Finset.univ := by
        ext y
        simp [cubeSubset]
      unfold probSet
      rw [huniq, (prodSeqProbDist Y 0 (fun _ => ν)).sum_one, pow_zero]
  | n + 1, C => by
      let e : (Fin (n + 1) → Y) ≃ Y × (Fin n → Y) :=
        { toFun := fun f => (f 0, fun i => f i.succ)
          invFun := fun p => Fin.cases p.1 p.2
          left_inv := fun f => by funext i; cases i using Fin.cases <;> rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      have heq : probSet (prodSeqProbDist Y (n + 1) (fun _ => ν)) (cubeSubset (n + 1) C) =
          ∑ y : Fin (n + 1) → Y,
            if y ∈ cubeSubset (n + 1) C then (prodSeqProbDist Y (n + 1) (fun _ => ν)).p y else 0 := by
        unfold probSet
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [heq]
      rw [Fintype.sum_equiv e
        (fun y => if y ∈ cubeSubset (n + 1) C then (prodSeqProbDist Y (n + 1) (fun _ => ν)).p y else 0)
        (fun p => (if p.1 ∈ C then ν.p p.1 else 0) *
          (if p.2 ∈ cubeSubset n C then (prodSeqProbDist Y n (fun _ => ν)).p p.2 else 0))
        (fun f => by
          have hmem : (f ∈ cubeSubset (n + 1) C) ↔ (f 0 ∈ C ∧ (fun i => f i.succ) ∈ cubeSubset n C) := by
            simp only [cubeSubset, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => ⟨h 0, fun i => h i.succ⟩, fun ⟨h0, hs⟩ => Fin.cases h0 hs⟩
          change (if f ∈ cubeSubset (n + 1) C then
              ν.p (f 0) * (prodSeqProbDist Y n (fun _ => ν)).p (fun i => f i.succ) else 0) = _
          by_cases hf : f ∈ cubeSubset (n + 1) C
          · obtain ⟨h0, hs⟩ := hmem.mp hf
            simp [hf, h0, hs, e]
          · have hnot : ¬ (f 0 ∈ C ∧ (fun i => f i.succ) ∈ cubeSubset n C) := fun h => hf (hmem.mpr h)
            rcases not_and_or.mp hnot with h0 | hs
            · simp [hf, h0, e]
            · simp [hf, hs, e])]
      rw [Fintype.sum_prod_type]
      have hfactor :
          (∑ z : Y, ∑ t : Fin n → Y,
            (if z ∈ C then ν.p z else 0) *
              (if t ∈ cubeSubset n C then (prodSeqProbDist Y n (fun _ => ν)).p t else 0)) =
            (∑ z : Y, if z ∈ C then ν.p z else 0) *
              (∑ t : Fin n → Y,
                if t ∈ cubeSubset n C then (prodSeqProbDist Y n (fun _ => ν)).p t else 0) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      rw [hfactor]
      have hC_eq : (∑ z : Y, if z ∈ C then ν.p z else 0) = probSet ν C := by
        unfold probSet; rw [Finset.sum_ite_mem, Finset.univ_inter]
      have htail_eq :
          (∑ t : Fin n → Y,
            if t ∈ cubeSubset n C then (prodSeqProbDist Y n (fun _ => ν)).p t else 0) =
            probSet (prodSeqProbDist Y n (fun _ => ν)) (cubeSubset n C) := by
        unfold probSet; rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [hC_eq, htail_eq, probSet_prodSeq_cube ν n C, pow_succ']

/-- Single-coordinate marginal union bound over `Fin n → Y` under `prodSeqProbDist`. -/
theorem probEvent_prodSeq_exists_le {Y : Type} [Fintype Y] (ν : ProbDist Y)
    (Bad : Y → Prop) [DecidablePred Bad] :
    ∀ n : Nat,
      probEvent (prodSeqProbDist Y n (fun _ => ν)) (fun y => ∃ i : Fin n, Bad (y i)) ≤
        (n : ℝ) * probEvent ν Bad
  | 0 => by
      have hzero : probEvent (prodSeqProbDist Y 0 (fun _ => ν)) (fun y => ∃ i : Fin 0, Bad (y i)) = 0 := by
        unfold probEvent
        refine Finset.sum_eq_zero fun y _ => ?_
        simp
      rw [hzero]
      simp
  | n + 1 => by
      classical
      let D := prodSeqProbDist Y (n + 1) (fun _ => ν)
      let D' := prodSeqProbDist Y n (fun _ => ν)
      have hdisj_or : probEvent D (fun y => ∃ i : Fin (n + 1), Bad (y i)) ≤
          probEvent D (fun y => Bad (y 0)) + probEvent D (fun y => ∃ j : Fin n, Bad (y j.succ)) := by
        calc probEvent D (fun y => ∃ i : Fin (n + 1), Bad (y i))
            ≤ probEvent D (fun y => Bad (y 0) ∨ ∃ j : Fin n, Bad (y j.succ)) := by
              refine probEvent_mono D fun y ⟨i, hi⟩ => ?_
              exact Fin.cases (fun h => Or.inl h) (fun j h => Or.inr ⟨j, h⟩) i hi
          _ ≤ probEvent D (fun y => Bad (y 0)) + probEvent D (fun y => ∃ j : Fin n, Bad (y j.succ)) :=
              probEvent_or_le D _ _
      let e : (Fin (n + 1) → Y) ≃ Y × (Fin n → Y) :=
        { toFun := fun f => (f 0, fun i => f i.succ)
          invFun := fun p => Fin.cases p.1 p.2
          left_inv := fun f => by funext i; cases i using Fin.cases <;> rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      have hhead : probEvent D (fun y => Bad (y 0)) = probEvent ν Bad := by
        unfold probEvent
        rw [Fintype.sum_equiv e
          (fun y => if Bad (y 0) then D.p y else 0)
          (fun p => (if Bad p.1 then ν.p p.1 else 0) * D'.p p.2)
          (fun f => by
            change (if Bad (f 0) then ν.p (f 0) * D'.p (fun i => f i.succ) else 0) = _
            by_cases hb : Bad (f 0) <;> simp [e, hb])]
        rw [Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum, D'.sum_one, mul_one]
      have htail : probEvent D (fun y => ∃ j : Fin n, Bad (y j.succ)) =
          probEvent D' (fun t => ∃ j : Fin n, Bad (t j)) := by
        unfold probEvent
        rw [Fintype.sum_equiv e
          (fun y => if ∃ j : Fin n, Bad (y j.succ) then D.p y else 0)
          (fun p => ν.p p.1 * (if ∃ j : Fin n, Bad (p.2 j) then D'.p p.2 else 0))
          (fun f => by
            change (if ∃ j : Fin n, Bad (f j.succ) then ν.p (f 0) * D'.p (fun i => f i.succ) else 0) = _
            by_cases hb : ∃ j : Fin n, Bad (f j.succ) <;> simp [e, hb])]
        rw [Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ν.sum_one, one_mul]
      have hih := probEvent_prodSeq_exists_le ν Bad n
      push_cast
      linarith

/-- Pair-distribution union bound: if `Pr_{x, z}[¬ Rel1 x z] ≤ β / n`, then
`Pr_{x, y}[∀ i, Rel1 x (y i)] ≥ 1 - β`. -/
theorem probEvent_conjunction_dense {X Y : Type} [Fintype X] [Fintype Y]
    (μ : ProbDist X) (ν : ProbDist Y) {n : Nat} (hn : 1 ≤ n) (Rel1 : X → Y → Prop)
    [∀ x z, Decidable (Rel1 x z)] {β : ℝ}
    (hweak : probEvent (pairProbDist μ ν) (fun xz => ¬ Rel1 xz.1 xz.2) ≤ β / (n : ℝ)) :
    1 - β ≤ probEvent (pairProbDist μ (prodSeqProbDist Y n (fun _ => ν)))
      (fun xy => ∀ i : Fin n, Rel1 xy.1 (xy.2 i)) := by
  classical
  let νn := prodSeqProbDist Y n (fun _ => ν)
  have hcomp : probEvent (pairProbDist μ νn) (fun xy => ∀ i : Fin n, Rel1 xy.1 (xy.2 i)) =
      1 - probEvent (pairProbDist μ νn) (fun xy => ∃ i : Fin n, ¬ Rel1 xy.1 (xy.2 i)) := by
    have hnot : probEvent (pairProbDist μ νn) (fun xy => ¬ (∃ i : Fin n, ¬ Rel1 xy.1 (xy.2 i))) =
        probEvent (pairProbDist μ νn) (fun xy => ∀ i : Fin n, Rel1 xy.1 (xy.2 i)) := by
      unfold probEvent
      refine Finset.sum_congr rfl fun xy _ => by simp
    rw [← hnot, probEvent_not]
  have hswap : probEvent (pairProbDist μ νn) (fun xy => ∃ i : Fin n, ¬ Rel1 xy.1 (xy.2 i)) =
      ∑ x : X, μ.p x * probEvent νn (fun y => ∃ i : Fin n, ¬ Rel1 x (y i)) := by
    unfold probEvent pairProbDist
    dsimp only
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
  have hunion : ∑ x : X, μ.p x * probEvent νn (fun y => ∃ i : Fin n, ¬ Rel1 x (y i)) ≤
      (n : ℝ) * probEvent (pairProbDist μ ν) (fun xz => ¬ Rel1 xz.1 xz.2) := by
    have hpt : ∀ x : X, μ.p x * probEvent νn (fun y => ∃ i : Fin n, ¬ Rel1 x (y i)) ≤
        μ.p x * ((n : ℝ) * probEvent ν (fun z => ¬ Rel1 x z)) := fun x =>
      mul_le_mul_of_nonneg_left (probEvent_prodSeq_exists_le ν (fun z => ¬ Rel1 x z) n) (μ.nonneg x)
    have hswap2 : probEvent (pairProbDist μ ν) (fun xz => ¬ Rel1 xz.1 xz.2) =
        ∑ x : X, μ.p x * probEvent ν (fun z => ¬ Rel1 x z) := by
      unfold probEvent pairProbDist
      dsimp only
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
    calc ∑ x : X, μ.p x * probEvent νn (fun y => ∃ i : Fin n, ¬ Rel1 x (y i))
        ≤ ∑ x : X, μ.p x * ((n : ℝ) * probEvent ν (fun z => ¬ Rel1 x z)) :=
          Finset.sum_le_sum fun x _ => hpt x
      _ = (n : ℝ) * ∑ x : X, μ.p x * probEvent ν (fun z => ¬ Rel1 x z) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
      _ = (n : ℝ) * probEvent (pairProbDist μ ν) (fun xz => ¬ Rel1 xz.1 xz.2) := by
          rw [← hswap2]
  have hn_bd : (n : ℝ) * probEvent (pairProbDist μ ν) (fun xz => ¬ Rel1 xz.1 xz.2) ≤ β := by
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have := mul_le_mul_of_nonneg_left hweak hnR.le
    rwa [mul_div_cancel₀ _ hnR.ne'] at this
  linarith

end ProdCubeAndUnion

/-! ## Section 2: Repaired `Lemma 4.1` (`[YIN16-E2]` + `w ≪ log₂(s / Δ)` Fix) -/

section Lemma41

private theorem logb2_le_self {z : ℝ} (hz : 0 < z) : Real.logb 2 z ≤ z := by
  have he4 : Real.exp 1 < 4 := by
    have h := Real.exp_one_lt_d9
    linarith
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    have h1 : Real.log (Real.exp 1) < Real.log 4 := Real.log_lt_log (Real.exp_pos 1) he4
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : Nat) by norm_num, Real.log_pow]
      ring
    rw [Real.log_exp, h4] at h1
    linarith
  have hlog_le : Real.log z ≤ z / Real.exp 1 := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hz (Real.exp_pos 1))
    rw [Real.log_div hz.ne' (Real.exp_pos 1).ne', Real.log_exp] at h1
    linarith
  have he2 : (2 : ℝ) < Real.exp 1 := by
    have h := Real.exp_one_gt_d9
    linarith
  have hel_gt : 1 < Real.exp 1 * Real.log 2 := by nlinarith
  have hlog2_pos : 0 < Real.log 2 := by linarith
  rw [Real.logb, div_le_iff₀ hlog2_pos]
  calc Real.log z ≤ z / Real.exp 1 := hlog_le
    _ ≤ z * Real.log 2 := by
        rw [div_le_iff₀ (Real.exp_pos 1)]
        nlinarith

private theorem lemma41_small_t_impossible {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    {n s w : Nat}
    (S : DetCellProbeScheme X (Fin n → Y) Bool s w) (μ : ProbDist X) (ν : ProbDist Y)
    (Rel0 : X → Y → Prop)
    (hsol0 : ∀ x y, (∃ i : Fin n, Rel0 x (y i)) → S.eval x y = false)
    {α t Φ Ψ : ℝ} (hα : 0 < α)
    (hdense : α ≤ probEvent (pairProbDist μ (prodSeqProbDist Y n (fun _ => ν)))
      (fun xy => S.eval xy.1 xy.2 = true))
    (ht : S.expProbes μ (prodSeqProbDist Y n (fun _ => ν)) ≤ t)
    (hno_rect : ∀ (A : Finset X) (C : Finset Y),
      (∀ x ∈ A, ∀ z ∈ C, ¬ Rel0 x z) → probSet μ A < 1 / Φ ∨ probSet ν C ≤ 1 / Ψ)
    (hΦ : 4 / α < Φ) (hΨ_pos : 0 < Ψ) (hΨn : 4 / α < Ψ ^ n) (ht_small : t < α ^ 2 / 16) :
    False := by
  classical
  let νn := prodSeqProbDist Y n (fun _ => ν)
  obtain ⟨Ygood, hYgood_lb, hYgood_spec⟩ := claim33_good_databases S μ νn hα hdense ht
  obtain ⟨ω, hω_lb⟩ := proposition_3_5_popular_cert S μ νn 0 (Nat.zero_le s) Ygood
  let B : Finset (Fin n → Y) := Ygood.filter fun y => cellSampleCert S μ 0 (Nat.zero_le s) y = ω
  have hcert1 : (Nat.choose s 0 : ℝ) * (2 : ℝ) ^ (0 * w) = 1 := by simp
  have hB_lb : α / 4 ≤ probSet νn B := by
    rw [hcert1, div_one] at hω_lb
    exact le_trans hYgood_lb hω_lb
  have hB_ne : B.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    simp [probSet, h0] at hB_lb
    linarith
  obtain ⟨y₀, hy₀⟩ := hB_ne
  have hy₀_good : y₀ ∈ Ygood := (Finset.mem_filter.mp hy₀).1
  obtain ⟨hy₀_dense, hy₀_probe⟩ := hYgood_spec y₀ hy₀_good
  let A : Finset X := resolvedPosQueries S y₀ (bestCellSample S μ 0 (Nat.zero_le s) y₀).1
  have hsample_empty : (bestCellSample S μ 0 (Nat.zero_le s) y₀).1 = ∅ := by
    have hcard0 : (bestCellSample S μ 0 (Nat.zero_le s) y₀).1.card = 0 :=
      (Finset.mem_powersetCard.mp (bestCellSample S μ 0 (Nat.zero_le s) y₀).2).2
    exact Finset.card_eq_zero.mp hcard0
  have hA_eq : A = (posQueries S y₀).filter (fun x => S.probeCount x y₀ = 0) := by
    dsimp only [A, resolvedPosQueries]
    rw [hsample_empty]
    ext x
    simp [DetCellProbeScheme.probeCount]
  let Pnz : Finset X := (posQueries S y₀).filter (fun x => S.probeCount x y₀ ≠ 0)
  have hPnz_le : probSet μ Pnz ≤ (8 * t / α ^ 2) * probSet μ (posQueries S y₀) := by
    calc probSet μ Pnz
        = ∑ x ∈ Pnz, μ.p x * (1 : ℝ) := by simp [probSet]
      _ ≤ ∑ x ∈ Pnz, μ.p x * (S.probeCount x y₀ : ℝ) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hne0 : S.probeCount x y₀ ≠ 0 := (Finset.mem_filter.mp hx).2
          have h1 : (1 : ℝ) ≤ (S.probeCount x y₀ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne0
          exact mul_le_mul_of_nonneg_left h1 (μ.nonneg x)
      _ ≤ ∑ x ∈ posQueries S y₀, μ.p x * (S.probeCount x y₀ : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ =>
            mul_nonneg (μ.nonneg x) (Nat.cast_nonneg _)
      _ ≤ (8 * t / α ^ 2) * probSet μ (posQueries S y₀) := hy₀_probe
  have hsplit_pos : probSet μ A + probSet μ Pnz = probSet μ (posQueries S y₀) := by
    rw [hA_eq]
    unfold probSet
    have hdisj : Disjoint ((posQueries S y₀).filter (fun x => S.probeCount x y₀ = 0)) Pnz := by
      rw [Finset.disjoint_filter]
      intro x _ h1 h2
      exact h2 h1
    have hunion : (posQueries S y₀).filter (fun x => S.probeCount x y₀ = 0) ∪ Pnz =
        posQueries S y₀ := by
      ext x
      simp only [Pnz, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases hz : S.probeCount x y₀ = 0
        · exact Or.inl ⟨h, hz⟩
        · exact Or.inr ⟨h, hz⟩
    rw [← Finset.sum_union hdisj, hunion]
  have h8t_lt : 8 * t / α ^ 2 < 1 / 2 := by
    have hα2 : 0 < α ^ 2 := sq_pos_of_pos hα
    rw [div_lt_iff₀ hα2]
    linarith
  have hmY_pos : 0 < probSet μ (posQueries S y₀) := by linarith
  have hA_lb : α / 4 ≤ probSet μ A := by
    have hPnz_lt : probSet μ Pnz < (1 / 2 : ℝ) * probSet μ (posQueries S y₀) :=
      lt_of_le_of_lt hPnz_le (mul_lt_mul_of_pos_right h8t_lt hmY_pos)
    linarith
  have hmono : ∀ x ∈ A, ∀ y ∈ B, S.eval x y = true := by
    intro x hx y hy
    have hcert_eq : cellSampleCert S μ 0 (Nat.zero_le s) y₀ =
        cellSampleCert S μ 0 (Nat.zero_le s) y :=
      (Finset.mem_filter.mp hy₀).2.trans (Finset.mem_filter.mp hy).2.symm
    have hq_eq := proposition_3_2_same_cert_same_queries S μ 0 (Nat.zero_le s) hcert_eq
    have hx' : x ∈ resolvedPosQueries S y (bestCellSample S μ 0 (Nat.zero_le s) y).1 := by
      rw [← hq_eq]; exact hx
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hx').1).2
  let C : Finset Y := Finset.univ.filter fun z => ∀ x ∈ A, ¬ Rel0 x z
  have hBC : B ⊆ cubeSubset n C := by
    intro y hyB
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hxA hr0 => ?_⟩
    have ht1 := hmono x hxA y hyB
    have hf0 := hsol0 x y ⟨i, hr0⟩
    rw [ht1] at hf0
    exact Bool.noConfusion hf0
  have hCpow : α / 4 ≤ (probSet ν C) ^ n := by
    calc α / 4 ≤ probSet νn B := hB_lb
      _ ≤ probSet νn (cubeSubset n C) := probSet_mono νn hBC
      _ = (probSet ν C) ^ n := probSet_prodSeq_cube ν n C
  have hA_ge : 1 / Φ ≤ probSet μ A := by
    have h4α : 0 < 4 / α := by positivity
    have h1 : 1 / Φ < α / 4 := by
      rw [div_lt_div_iff₀ (by linarith : 0 < Φ) (by norm_num)]
      have h2 := (div_lt_iff₀ hα).mp hΦ
      linarith
    linarith
  have hC_gt : 1 / Ψ < probSet ν C := by
    have h1 : (1 / Ψ) ^ n < (probSet ν C) ^ n := by
      have hpow_lt : (1 / Ψ) ^ n < α / 4 := by
        rw [one_div, inv_pow, inv_lt_iff_one_lt_mul₀ (pow_pos hΨ_pos n)]
        have h2 := (div_lt_iff₀ hα).mp hΨn
        linarith
      linarith
    by_contra hle
    push Not at hle
    have hpow := pow_le_pow_left₀ (probSet_nonneg ν C) hle n
    linarith
  rcases hno_rect A C (fun x hx z hz => (Finset.mem_filter.mp hz).2 x hx) with hbadA | hbadC
  · linarith
  · linarith

private theorem lemma41_small_sw_impossible {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    {n s w : Nat}
    (S : DetCellProbeScheme X (Fin n → Y) Bool s w) (μ : ProbDist X) (ν : ProbDist Y)
    (Rel0 : X → Y → Prop)
    (hsol0 : ∀ x y, (∃ i : Fin n, Rel0 x (y i)) → S.eval x y = false)
    {α t Φ Ψ : ℝ} (hα : 0 < α)
    (hdense : α ≤ probEvent (pairProbDist μ (prodSeqProbDist Y n (fun _ => ν)))
      (fun xy => S.eval xy.1 xy.2 = true))
    (ht : S.expProbes μ (prodSeqProbDist Y n (fun _ => ν)) ≤ t)
    (hno_rect : ∀ (A : Finset X) (C : Finset Y),
      (∀ x ∈ A, ∀ z ∈ C, ¬ Rel0 x z) → probSet μ A < 1 / Φ ∨ probSet ν C ≤ 1 / Ψ)
    (hΦ : 4 / α < Φ) (hΨ_pos : 0 < Ψ)
    (hsw_small : (2 : ℝ) ^ (s * w) < (α / 4) * Ψ ^ n) :
    False := by
  classical
  let νn := prodSeqProbDist Y n (fun _ => ν)
  obtain ⟨Ygood, hYgood_lb, hYgood_spec⟩ := claim33_good_databases S μ νn hα hdense ht
  obtain ⟨ω, hω_lb⟩ := proposition_3_5_popular_cert S μ νn s le_rfl Ygood
  let B : Finset (Fin n → Y) := Ygood.filter fun y => cellSampleCert S μ s le_rfl y = ω
  have hchooses : Nat.choose s s = 1 := Nat.choose_self s
  have hB_lb : (α / 4) / (2 : ℝ) ^ (s * w) ≤ probSet νn B := by
    rw [hchooses, Nat.cast_one, one_mul] at hω_lb
    have hdenom_pos : (0 : ℝ) < (2 : ℝ) ^ (s * w) := by positivity
    exact le_trans (div_le_div_of_nonneg_right hYgood_lb hdenom_pos.le) hω_lb
  have hB_ne : B.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    simp [probSet, h0] at hB_lb
    have hpos : 0 < (α / 4) / (2 : ℝ) ^ (s * w) := by positivity
    linarith
  obtain ⟨y₀, hy₀⟩ := hB_ne
  have hy₀_good : y₀ ∈ Ygood := (Finset.mem_filter.mp hy₀).1
  obtain ⟨hy₀_dense, _⟩ := hYgood_spec y₀ hy₀_good
  let A : Finset X := resolvedPosQueries S y₀ (bestCellSample S μ s le_rfl y₀).1
  have hsample_univ : (bestCellSample S μ s le_rfl y₀).1 = Finset.univ := by
    have hmem := (bestCellSample S μ s le_rfl y₀).2
    have hcard : (bestCellSample S μ s le_rfl y₀).1.card = s :=
      (Finset.mem_powersetCard.mp hmem).2
    exact Finset.eq_univ_of_card _ (by simpa [Fintype.card_fin] using hcard)
  have hA_eq : A = posQueries S y₀ := by
    dsimp only [A, resolvedPosQueries]
    rw [hsample_univ]
    ext x
    simp
  have hA_lb : α / 2 ≤ probSet μ A := by rw [hA_eq]; exact hy₀_dense
  have hmono : ∀ x ∈ A, ∀ y ∈ B, S.eval x y = true := by
    intro x hx y hy
    have hcert_eq : cellSampleCert S μ s le_rfl y₀ = cellSampleCert S μ s le_rfl y :=
      (Finset.mem_filter.mp hy₀).2.trans (Finset.mem_filter.mp hy).2.symm
    have hq_eq := proposition_3_2_same_cert_same_queries S μ s le_rfl hcert_eq
    have hx' : x ∈ resolvedPosQueries S y (bestCellSample S μ s le_rfl y).1 := by
      rw [← hq_eq]; exact hx
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hx').1).2
  let C : Finset Y := Finset.univ.filter fun z => ∀ x ∈ A, ¬ Rel0 x z
  have hBC : B ⊆ cubeSubset n C := by
    intro y hyB
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hxA hr0 => ?_⟩
    have ht1 := hmono x hxA y hyB
    have hf0 := hsol0 x y ⟨i, hr0⟩
    rw [ht1] at hf0
    exact Bool.noConfusion hf0
  have hA_ge : 1 / Φ ≤ probSet μ A := by
    have h4α : 0 < 4 / α := by positivity
    have h1 : 1 / Φ < α / 4 := by
      rw [div_lt_div_iff₀ (by linarith : 0 < Φ) (by norm_num)]
      have h2 := (div_lt_iff₀ hα).mp hΦ
      linarith
    linarith
  have hC_gt : 1 / Ψ < probSet ν C := by
    have hpow_gt : (1 / Ψ) ^ n < (probSet ν C) ^ n := by
      have h1 : (1 / Ψ) ^ n < (α / 4) / (2 : ℝ) ^ (s * w) := by
        rw [one_div, inv_pow, lt_div_iff₀ (by positivity), inv_mul_lt_iff₀ (pow_pos hΨ_pos n)]
        simpa [mul_comm] using hsw_small
      have h2 : probSet νn B ≤ (probSet ν C) ^ n := by
        calc probSet νn B ≤ probSet νn (cubeSubset n C) := probSet_mono νn hBC
          _ = (probSet ν C) ^ n := probSet_prodSeq_cube ν n C
      linarith
    by_contra hle
    push Not at hle
    have hpow := pow_le_pow_left₀ (probSet_nonneg ν C) hle n
    linarith
  rcases hno_rect A C (fun x hx z hz => (Finset.mem_filter.mp hz).2 x hx) with hbadA | hbadC
  · linarith
  · linarith

private theorem lemma41_base_ge_rpow {s w L_Ψ Δ : ℝ}
    (hs_pos : 0 < s) (hw1 : 1 ≤ w) (hLΨ_pos : 0 < L_Ψ) (hΔ_pos : 0 < Δ)
    (hs_div_Δ : s / Δ < 2 * s * (32 * (w + Real.logb 2 (max 2 (s / L_Ψ)))) / L_Ψ) :
    (max (2 : ℝ) (s * w / L_Ψ)) ^ (-(10 : ℝ)) ≤ Δ / (2 * s) := by
  let Q : ℝ := max (2 : ℝ) (s / L_Ψ)
  let D : ℝ := 32 * (w + Real.logb 2 Q)
  let R : ℝ := max (2 : ℝ) (s * w / L_Ψ)
  have hR2 : 2 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := by linarith
  have h1 : 2 * s / Δ < 128 * ((s / L_Ψ) * (w + Real.logb 2 Q)) := by
    have h4 := mul_lt_mul_of_pos_left hs_div_Δ (by norm_num : (0 : ℝ) < 2)
    have heq : 2 * (2 * s * D / L_Ψ) = 128 * ((s / L_Ψ) * (w + Real.logb 2 Q)) := by
      dsimp only [D]; ring
    rw [show 2 * s / Δ = 2 * (s / Δ) by ring]
    exact lt_of_lt_of_eq h4 heq
  have hterm1 : (s / L_Ψ) * w ≤ R ^ (2 : Nat) := by
    have hsw : s * w / L_Ψ ≤ R := le_max_right _ _
    have hR1 : R ≤ R ^ (2 : Nat) := by
      calc R = 1 * R := (one_mul _).symm
        _ ≤ R * R := mul_le_mul_of_nonneg_right (by linarith) hR_pos.le
        _ = R ^ (2 : Nat) := by ring
    calc (s / L_Ψ) * w = s * w / L_Ψ := by ring
      _ ≤ R := hsw
      _ ≤ R ^ (2 : Nat) := hR1
  have hterm2 : (s / L_Ψ) * Real.logb 2 Q ≤ R ^ (2 : Nat) := by
    by_cases hsL2 : s / L_Ψ ≤ 2
    · have hQ_eq : Q = 2 := max_eq_left hsL2
      calc (s / L_Ψ) * Real.logb 2 Q
          = s / L_Ψ := by rw [hQ_eq, Real.logb_self_eq_one (by norm_num), mul_one]
        _ ≤ 2 := hsL2
        _ ≤ 2 ^ (2 : Nat) := by norm_num
        _ ≤ R ^ (2 : Nat) := pow_le_pow_left₀ (by norm_num) hR2 2
    · push Not at hsL2
      have hQ_eq : Q = s / L_Ψ := max_eq_right hsL2.le
      have hsL_R : s / L_Ψ ≤ R := by
        calc s / L_Ψ = (s / L_Ψ) * 1 := (mul_one _).symm
          _ ≤ (s / L_Ψ) * w := mul_le_mul_of_nonneg_left hw1 (div_nonneg hs_pos.le hLΨ_pos.le)
          _ = s * w / L_Ψ := by ring
          _ ≤ R := le_max_right _ _
      have hlog_le : Real.logb 2 Q ≤ s / L_Ψ := by
        rw [hQ_eq]
        exact logb2_le_self (by linarith)
      calc (s / L_Ψ) * Real.logb 2 Q
          ≤ (s / L_Ψ) * (s / L_Ψ) :=
            mul_le_mul_of_nonneg_left hlog_le (div_nonneg hs_pos.le hLΨ_pos.le)
        _ ≤ R * R := mul_le_mul hsL_R hsL_R (div_nonneg hs_pos.le hLΨ_pos.le) hR_pos.le
        _ = R ^ (2 : Nat) := by ring
  have hs_logQ : (s / L_Ψ) * (w + Real.logb 2 Q) ≤ 2 * R ^ (2 : Nat) := by
    rw [mul_add]
    exact le_trans (add_le_add hterm1 hterm2) (by rw [two_mul])
  have h256 : (256 : ℝ) ≤ R ^ (8 : Nat) := by
    calc (256 : ℝ) = (2 : ℝ) ^ (8 : Nat) := by norm_num
      _ ≤ R ^ (8 : Nat) := pow_le_pow_left₀ (by norm_num) hR2 8
  have h2s_div_Δ : 2 * s / Δ ≤ R ^ (10 : Nat) := by
    calc 2 * s / Δ
        ≤ 128 * ((s / L_Ψ) * (w + Real.logb 2 Q)) := h1.le
      _ ≤ 128 * (2 * R ^ (2 : Nat)) := mul_le_mul_of_nonneg_left hs_logQ (by norm_num)
      _ = 256 * R ^ (2 : Nat) := by ring
      _ ≤ R ^ (8 : Nat) * R ^ (2 : Nat) := mul_le_mul_of_nonneg_right h256 (by positivity)
      _ = R ^ (10 : Nat) := by ring
  have hinv : (R ^ (10 : Nat))⁻¹ ≤ (2 * s / Δ)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr h2s_div_Δ
  rw [inv_div] at hinv
  rw [Real.rpow_neg hR_pos.le, show (10 : ℝ) = ((10 : Nat) : ℝ) by norm_num, Real.rpow_natCast]
  exact hinv

/-- **Repaired `Lemma 4.1` (`[YIN16-E2]` + `w ≪ log₂(s / Δ)` Gap Fix):**
for any conjunction promise `(Rel0, Rel1)` with `Pr[¬ Rel1] ≤ β / n`, no `(1/Φ, 1/Ψ)`
non-`Rel0`-rectangle (`≤ 1/Ψ`), `Φ > 4 / (1 - β)`, and `n log₂ Ψ ≥ 2 log₂(8 / (1 - β))`, every
deterministic `s`-cell `w`-bit (`w ≥ 1`) scheme with expected probe count `t` satisfies
`Φ < (4 / (1 - β)) * max(2, s w / (n log₂ Ψ))^{80 t / (1 - β)^2}` OR
`t > ((1 - β)^2 / 2048) * (n log₂ Ψ / (w + log₂ max(2, s)))`. -/
theorem yin16_lemma_4_1_repaired {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    {n s w : Nat}
    (hn : 1 ≤ n) (hw : 1 ≤ w)
    (S : DetCellProbeScheme X (Fin n → Y) Bool s w) (μ : ProbDist X) (ν : ProbDist Y)
    (Rel0 Rel1 : X → Y → Prop) [∀ x z, Decidable (Rel1 x z)]
    (hsol : S.SolvesPromise (fun x y => ∃ i : Fin n, Rel0 x (y i))
      (fun x y => ∀ i : Fin n, Rel1 x (y i)))
    {β Φ Ψ t : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hweak : probEvent (pairProbDist μ ν) (fun xz => ¬ Rel1 xz.1 xz.2) ≤ β / (n : ℝ))
    (hno_rect : ∀ (A : Finset X) (C : Finset Y),
      (∀ x ∈ A, ∀ z ∈ C, ¬ Rel0 x z) → probSet μ A < 1 / Φ ∨ probSet ν C ≤ 1 / Ψ)
    (hΦ : 4 / (1 - β) < Φ) (hΨ1 : 1 < Ψ)
    (hΨn_log : 2 * Real.logb 2 (8 / (1 - β)) ≤ (n : ℝ) * Real.logb 2 Ψ)
    (ht : S.expProbes μ (prodSeqProbDist Y n (fun _ => ν)) ≤ t) :
    Φ < (4 / (1 - β)) *
        (max (2 : ℝ) ((s : ℝ) * (w : ℝ) / ((n : ℝ) * Real.logb 2 Ψ))) ^
          (80 * t / (1 - β) ^ 2) ∨
      ((1 - β) ^ 2 / 2048) *
        (((n : ℝ) * Real.logb 2 Ψ) / ((w : ℝ) + Real.logb 2 (max (2 : ℝ) (s : ℝ)))) < t := by
  classical
  let α : ℝ := 1 - β
  let νn := prodSeqProbDist Y n (fun _ => ν)
  have hα : 0 < α := by dsimp only [α]; linarith
  have hα_le1 : α ≤ 1 := by dsimp only [α]; linarith
  have hΨ_pos : 0 < Ψ := by linarith
  have hdense : α ≤ probEvent (pairProbDist μ νn) (fun xy => S.eval xy.1 xy.2 = true) := by
    have h1 := probEvent_conjunction_dense μ ν hn Rel1 hweak
    have h2 : probEvent (pairProbDist μ νn) (fun xy => ∀ i : Fin n, Rel1 xy.1 (xy.2 i)) ≤
        probEvent (pairProbDist μ νn) (fun xy => S.eval xy.1 xy.2 = true) :=
      probEvent_mono (pairProbDist μ νn) fun xy hxy => hsol.2 xy.1 xy.2 hxy
    exact le_trans h1 h2
  let L_Ψ : ℝ := (n : ℝ) * Real.logb 2 Ψ
  have h8α_ge : (8 : ℝ) ≤ 8 / α := by
    rw [le_div_iff₀ hα]
    nlinarith
  have hlog8α : 3 ≤ Real.logb 2 (8 / α) := by
    have hmono : Real.logb 2 8 ≤ Real.logb 2 (8 / α) :=
      Real.logb_le_logb_of_le (by norm_num) (by norm_num) h8α_ge
    have h8 : Real.logb 2 8 = 3 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : Nat) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      norm_num
    linarith
  have hLΨ_ge6 : 6 ≤ L_Ψ := by
    change 2 * Real.logb 2 (8 / α) ≤ L_Ψ at hΨn_log
    linarith
  have hLΨ_pos : 0 < L_Ψ := by linarith
  have hΨn_bound : 4 / α < Ψ ^ n ∧ (2 : ℝ) ^ (L_Ψ / 2) < (α / 4) * Ψ ^ n := by
    have h2L : (2 : ℝ) ^ L_Ψ = Ψ ^ n := by
      dsimp only [L_Ψ]
      rw [mul_comm (n : ℝ), Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hΨ_pos,
        Real.rpow_natCast]
    have hbase : (8 / α) ^ 2 ≤ (2 : ℝ) ^ L_Ψ := by
      have h1 : (2 : ℝ) ^ (2 * Real.logb 2 (8 / α)) ≤ (2 : ℝ) ^ L_Ψ :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hΨn_log
      have h2 : (2 : ℝ) ^ (2 * Real.logb 2 (8 / α)) = (8 / α) ^ 2 := by
        rw [mul_comm 2, Real.rpow_mul (by norm_num),
          Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
        norm_cast
      linarith
    have hsplit : (2 : ℝ) ^ L_Ψ = (2 : ℝ) ^ (L_Ψ / 2) * (2 : ℝ) ^ (L_Ψ / 2) := by
      rw [← Real.rpow_add (by norm_num)]
      congr 1; ring
    have hhalf_ge : 8 / α ≤ (2 : ℝ) ^ (L_Ψ / 2) := by
      by_contra hlt
      push Not at hlt
      have hsq := mul_lt_mul hlt hlt.le (by positivity) (by positivity)
      rw [← hsplit, ← sq] at hsq
      linarith
    have h1 : 4 / α < Ψ ^ n := by
      have h48 : 4 / α < 8 / α := div_lt_div_of_pos_right (by norm_num) hα
      have h8sq : 8 / α ≤ (8 / α) ^ 2 := by
        have : 1 ≤ 8 / α := by linarith
        nlinarith
      linarith
    have h2 : (2 : ℝ) ^ (L_Ψ / 2) < (α / 4) * Ψ ^ n := by
      have hmul : (2 : ℝ) ^ (L_Ψ / 2) * (4 / α) < (2 : ℝ) ^ (L_Ψ / 2) * (8 / α) :=
        mul_lt_mul_of_pos_left (div_lt_div_of_pos_right (by norm_num) hα) (by positivity)
      have hle : (2 : ℝ) ^ (L_Ψ / 2) * (8 / α) ≤ Ψ ^ n := by
        rw [← h2L, hsplit]
        exact mul_le_mul_of_nonneg_left hhalf_ge (by positivity)
      have hlt' : (2 : ℝ) ^ (L_Ψ / 2) * (4 / α) < Ψ ^ n := lt_of_lt_of_le hmul hle
      have hdiv : (2 : ℝ) ^ (L_Ψ / 2) < Ψ ^ n / (4 / α) := (lt_div_iff₀ (by positivity)).mpr hlt'
      have heq : Ψ ^ n / (4 / α) = (α / 4) * Ψ ^ n := by field_simp [hα.ne']
      linarith
    exact ⟨h1, h2⟩
  have ht_ge : α ^ 2 / 16 ≤ t := by
    by_contra ht_lt
    push Not at ht_lt
    exact lemma41_small_t_impossible S μ ν Rel0 hsol.1 hα hdense ht hno_rect hΦ hΨ_pos
      hΨn_bound.1 ht_lt
  have hsw_gt : L_Ψ / 2 < (s : ℝ) * (w : ℝ) := by
    by_contra hle
    push Not at hle
    have h2pow : (2 : ℝ) ^ (s * w) ≤ (2 : ℝ) ^ (L_Ψ / 2) := by
      rw [← Real.rpow_natCast (2 : ℝ) (s * w)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      push_cast
      exact hle
    exact lemma41_small_sw_impossible S μ ν Rel0 hsol.1 hα hdense ht hno_rect hΦ hΨ_pos
      (lt_of_le_of_lt h2pow hΨn_bound.2)
  let Q : ℝ := max (2 : ℝ) ((s : ℝ) / L_Ψ)
  let D : ℝ := 32 * ((w : ℝ) + Real.logb 2 Q)
  have hQ2 : (2 : ℝ) ≤ Q := le_max_left _ _
  have hlogQ1 : 1 ≤ Real.logb 2 Q := by
    have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hQ2
    rwa [Real.logb_self_eq_one (by norm_num)] at h1
  have hw1 : (1 : ℝ) ≤ (w : ℝ) := Nat.one_le_cast.mpr hw
  have hD_pos : 0 < D := by positivity
  have hQ_le_max2s : Q ≤ max (2 : ℝ) (s : ℝ) := by
    refine max_le (le_max_left _ _) ?_
    have hs_div : (s : ℝ) / L_Ψ ≤ (s : ℝ) := div_le_self (Nat.cast_nonneg _) (by linarith)
    exact le_trans hs_div (le_max_right _ _)
  have hD_le_s : D ≤ 32 * ((w : ℝ) + Real.logb 2 (max (2 : ℝ) (s : ℝ))) := by
    have hlog_mono : Real.logb 2 Q ≤ Real.logb 2 (max (2 : ℝ) (s : ℝ)) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) hQ_le_max2s
    dsimp only [D]
    linarith
  by_cases hLD : L_Ψ / D < 1
  · right
    have h1 : (α ^ 2 / 2048) * (L_Ψ / ((w : ℝ) + Real.logb 2 (max (2 : ℝ) (s : ℝ)))) ≤
        (α ^ 2 / 64) * (L_Ψ / D) := by
      have hdenom : D ≤ 32 * ((w : ℝ) + Real.logb 2 (max (2 : ℝ) (s : ℝ))) := hD_le_s
      have hdiv : L_Ψ / (32 * ((w : ℝ) + Real.logb 2 (max (2 : ℝ) (s : ℝ)))) ≤ L_Ψ / D :=
        div_le_div_of_nonneg_left hLΨ_pos.le hD_pos hdenom
      have heq : (α ^ 2 / 2048) * (L_Ψ / ((w : ℝ) + Real.logb 2 (max (2 : ℝ) (s : ℝ)))) =
          (α ^ 2 / 64) * (L_Ψ / (32 * ((w : ℝ) + Real.logb 2 (max (2 : ℝ) (s : ℝ))))) := by
        have hpos_den : 0 < (w : ℝ) + Real.logb 2 (max (2 : ℝ) (s : ℝ)) := by
          have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) (le_max_left (2 : ℝ) (s : ℝ))
          rw [Real.logb_self_eq_one (by norm_num)] at h1
          linarith
        field_simp [hpos_den.ne']
        ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left hdiv (by positivity)
    have h2 : (α ^ 2 / 64) * (L_Ψ / D) < α ^ 2 / 16 := by
      have hα2 : 0 < α ^ 2 := sq_pos_of_pos hα
      have hlt : (α ^ 2 / 64) * (L_Ψ / D) < (α ^ 2 / 64) * 1 :=
        mul_lt_mul_of_pos_left hLD (by positivity)
      linarith
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 ht_ge)
  · push Not at hLD
    let Δ : Nat := Nat.floor (L_Ψ / D)
    have hΔ1 : 1 ≤ Δ := by
      by_contra h0
      have h0' : Δ = 0 := by omega
      have hlt : L_Ψ / D < (Δ : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [h0', Nat.cast_zero, zero_add] at hlt
      linarith
    have hΔ_le_div : (Δ : ℝ) ≤ L_Ψ / D := Nat.floor_le (by positivity)
    have hdiv_lt_succ : L_Ψ / D < (Δ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hΔ_hi : Δ ≤ s := by
      have hlt : (Δ : ℝ) < (s : ℝ) := by
        have h1 : (Δ : ℝ) ≤ L_Ψ / (32 * ((w : ℝ) + 1)) := by
          have hD32 : 32 * ((w : ℝ) + 1) ≤ D := by dsimp only [D]; linarith
          exact le_trans hΔ_le_div (div_le_div_of_nonneg_left hLΨ_pos.le (by positivity) hD32)
        have h2 : L_Ψ / (32 * ((w : ℝ) + 1)) < (s : ℝ) * (w : ℝ) / (16 * ((w : ℝ) + 1)) := by
          have hw1p : (0 : ℝ) < (w : ℝ) + 1 := by positivity
          have hmul : L_Ψ < 2 * ((s : ℝ) * (w : ℝ)) := by linarith
          calc L_Ψ / (32 * ((w : ℝ) + 1))
              < (2 * ((s : ℝ) * (w : ℝ))) / (32 * ((w : ℝ) + 1)) :=
                div_lt_div_of_pos_right hmul (by positivity)
            _ = (s : ℝ) * (w : ℝ) / (16 * ((w : ℝ) + 1)) := by
                field_simp [hw1p.ne']
                try ring
        have h3 : (s : ℝ) * (w : ℝ) / (16 * ((w : ℝ) + 1)) ≤ (s : ℝ) := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith [show (0 : ℝ) ≤ (s : ℝ) from Nat.cast_nonneg _]
        linarith
      exact_mod_cast hlt.le
    by_cases ht_branch : (Δ : ℝ) < 32 * t / α ^ 2
    · right
      have h2Δ : L_Ψ / D < 2 * (Δ : ℝ) := by
        have h1 : (1 : ℝ) ≤ (Δ : ℝ) := Nat.one_le_cast.mpr hΔ1
        linarith
      have hlt_t : (α ^ 2 / 64) * (L_Ψ / D) < t := by
        have h1 : L_Ψ / (2 * D) < (Δ : ℝ) := by
          rw [show L_Ψ / (2 * D) = (1 / 2 : ℝ) * (L_Ψ / D) from by
            calc L_Ψ / (2 * D) = (1 * L_Ψ) / (2 * D) := by rw [one_mul]
              _ = (1 / 2 : ℝ) * (L_Ψ / D) := (div_mul_div_comm 1 2 L_Ψ D).symm]
          linarith
        have h2 : L_Ψ / (2 * D) < 32 * t / α ^ 2 := lt_trans h1 ht_branch
        have hα2 : 0 < α ^ 2 := sq_pos_of_pos hα
        rw [lt_div_iff₀ hα2] at h2
        rw [show (α ^ 2 / 64) * (L_Ψ / D) = ((L_Ψ / (2 * D)) * α ^ 2) / 32 from by
          calc (α ^ 2 / 64) * (L_Ψ / D) = (α ^ 2 * L_Ψ) / (64 * D) := div_mul_div_comm _ _ _ _
            _ = (L_Ψ * α ^ 2) / (2 * D * 32) := by
                rw [mul_comm (α ^ 2) L_Ψ, show (64 : ℝ) * D = 2 * D * 32 by ring]
            _ = ((L_Ψ / (2 * D)) * α ^ 2) / 32 := by rw [← div_div, div_mul_eq_mul_div]]
        linarith
      have h1 : (α ^ 2 / 2048) * (L_Ψ / ((w : ℝ) + Real.logb 2 (max (2 : ℝ) (s : ℝ)))) ≤
          (α ^ 2 / 64) * (L_Ψ / D) := by
        have hdiv : L_Ψ / (32 * ((w : ℝ) + Real.logb 2 (max (2 : ℝ) (s : ℝ)))) ≤ L_Ψ / D :=
          div_le_div_of_nonneg_left hLΨ_pos.le hD_pos hD_le_s
        have heq : (α ^ 2 / 2048) * (L_Ψ / ((w : ℝ) + Real.logb 2 (max (2 : ℝ) (s : ℝ)))) =
            (α ^ 2 / 64) * (L_Ψ / (32 * ((w : ℝ) + Real.logb 2 (max (2 : ℝ) (s : ℝ))))) := by
          have hpos_den : 0 < (w : ℝ) + Real.logb 2 (max (2 : ℝ) (s : ℝ)) := by
            have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) (le_max_left (2 : ℝ) (s : ℝ))
            rw [Real.logb_self_eq_one (by norm_num)] at h1
            linarith
          field_simp [hpos_den.ne']
          ring
        rw [heq]
        exact mul_le_mul_of_nonneg_left hdiv (by positivity)
      exact lt_of_le_of_lt h1 hlt_t
    · push Not at ht_branch
      left
      have ht0 : 0 ≤ t := (S.expProbes_nonneg μ νn).trans ht
      obtain ⟨A, B, hmono, hA_lb, hB_lb⟩ :=
        yin16_lemma_3_1_richness_base2 S μ νn hα ht0 hdense ht hΔ1 ht_branch hΔ_hi
      have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ1
      have hs1 : 1 ≤ s := le_trans hΔ1 hΔ_hi
      have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
      have hΔ_half : L_Ψ / (2 * D) < (Δ : ℝ) := by
        have h1 : (1 : ℝ) ≤ (Δ : ℝ) := Nat.one_le_cast.mpr hΔ1
        rw [show L_Ψ / (2 * D) = (1 / 2 : ℝ) * (L_Ψ / D) from by
          calc L_Ψ / (2 * D) = (1 * L_Ψ) / (2 * D) := by rw [one_mul]
            _ = (1 / 2 : ℝ) * (L_Ψ / D) := (div_mul_div_comm 1 2 L_Ψ D).symm]
        linarith
      have hs_div_Δ : (s : ℝ) / (Δ : ℝ) < 2 * (s : ℝ) * D / L_Ψ := by
        rw [div_lt_div_iff₀ hΔ_pos hLΨ_pos]
        have h2 : L_Ψ < 2 * D * (Δ : ℝ) := by
          have h' := (div_lt_iff₀ (by positivity : 0 < 2 * D)).mp hΔ_half
          linarith
        calc (s : ℝ) * L_Ψ < (s : ℝ) * (2 * D * (Δ : ℝ)) := mul_lt_mul_of_pos_left h2 hs_pos
          _ = (2 * (s : ℝ) * D) * (Δ : ℝ) := by ring
      have hlog_sΔ : Real.logb 2 ((s : ℝ) / (Δ : ℝ)) ≤
          6 + Real.logb 2 Q + ((w : ℝ) + Real.logb 2 Q) := by
        have hsΔ_le : (s : ℝ) / (Δ : ℝ) ≤ 64 * Q * ((w : ℝ) + Real.logb 2 Q) := by
          have hsL : (s : ℝ) / L_Ψ ≤ Q := le_max_right _ _
          have hmul : 2 * (s : ℝ) * D / L_Ψ = 64 * ((s : ℝ) / L_Ψ) * ((w : ℝ) + Real.logb 2 Q) := by
            dsimp only [D]; ring
          have hprod : 64 * ((s : ℝ) / L_Ψ) * ((w : ℝ) + Real.logb 2 Q) ≤
              64 * Q * ((w : ℝ) + Real.logb 2 Q) := by
            gcongr
          linarith
        have hlog_mono : Real.logb 2 ((s : ℝ) / (Δ : ℝ)) ≤
            Real.logb 2 (64 * Q * ((w : ℝ) + Real.logb 2 Q)) :=
          Real.logb_le_logb_of_le (by norm_num) (div_pos hs_pos hΔ_pos) hsΔ_le
        have hlog_prod : Real.logb 2 (64 * Q * ((w : ℝ) + Real.logb 2 Q)) =
            6 + Real.logb 2 Q + Real.logb 2 ((w : ℝ) + Real.logb 2 Q) := by
          rw [Real.logb_mul (by positivity) (by positivity),
            Real.logb_mul (by norm_num) (by positivity)]
          have h64 : Real.logb 2 64 = 6 := by
            rw [show (64 : ℝ) = (2 : ℝ) ^ (6 : Nat) by norm_num, Real.logb_pow,
              Real.logb_self_eq_one (by norm_num)]
            norm_num
          rw [h64]
        have hlog_z : Real.logb 2 ((w : ℝ) + Real.logb 2 Q) ≤ (w : ℝ) + Real.logb 2 Q :=
          logb2_le_self (by linarith)
        linarith
      have hexp_le : (Δ : ℝ) * ((w : ℝ) + Real.logb 2 ((s : ℝ) / (Δ : ℝ)) + 2) ≤ L_Ψ / 2 := by
        have hinner : (w : ℝ) + Real.logb 2 ((s : ℝ) / (Δ : ℝ)) + 2 ≤ 10 * ((w : ℝ) + Real.logb 2 Q) := by
          linarith
        have hmul := mul_le_mul_of_nonneg_left hinner hΔ_pos.le
        have hΔD : (Δ : ℝ) * (10 * ((w : ℝ) + Real.logb 2 Q)) ≤
            (L_Ψ / D) * (10 * ((w : ℝ) + Real.logb 2 Q)) :=
          mul_le_mul_of_nonneg_right hΔ_le_div (by positivity)
        have hsimp : (L_Ψ / D) * (10 * ((w : ℝ) + Real.logb 2 Q)) = (10 / 32 : ℝ) * L_Ψ := by
          dsimp only [D]
          have hwQ_pos : (0 : ℝ) < (w : ℝ) + Real.logb 2 Q := by positivity
          field_simp [hwQ_pos.ne']
          try ring
        linarith
      have hB_gt_invΨ : (1 / Ψ) ^ n < probSet νn B := by
        have h2pow : (2 : ℝ) ^ (-((Δ : ℝ) * ((w : ℝ) + Real.logb 2 ((s : ℝ) / (Δ : ℝ)) + 2))) ≥
            (2 : ℝ) ^ (-(L_Ψ / 2)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        have hlow : (1 / Ψ) ^ n < (α / 4) * (2 : ℝ) ^ (-(L_Ψ / 2)) := by
          have h2 := hΨn_bound.2
          rw [Real.rpow_neg (by norm_num), one_div, inv_pow]
          rw [inv_lt_iff_one_lt_mul₀ (pow_pos hΨ_pos n)]
          have hmul : (α / 4) * ((2 : ℝ) ^ (L_Ψ / 2))⁻¹ * Ψ ^ n =
              ((α / 4) * Ψ ^ n) / (2 : ℝ) ^ (L_Ψ / 2) := by ring
          rw [hmul, one_lt_div (by positivity)]
          exact h2
        have h3 : (α / 4) * (2 : ℝ) ^ (-(L_Ψ / 2)) ≤
            (α / 4) * (2 : ℝ) ^ (-((Δ : ℝ) * ((w : ℝ) + Real.logb 2 ((s : ℝ) / (Δ : ℝ)) + 2))) :=
          mul_le_mul_of_nonneg_left h2pow (by positivity)
        linarith
      let C : Finset Y := Finset.univ.filter fun z => ∀ x ∈ A, ¬ Rel0 x z
      have hBC : B ⊆ cubeSubset n C := by
        intro y hyB
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hxA hr0 => ?_⟩
        have ht1 := hmono x hxA y hyB
        have hf0 := hsol.1 x y ⟨i, hr0⟩
        rw [ht1] at hf0
        exact Bool.noConfusion hf0
      have hC_gt : 1 / Ψ < probSet ν C := by
        have hpow_gt : (1 / Ψ) ^ n < (probSet ν C) ^ n := by
          calc (1 / Ψ) ^ n < probSet νn B := hB_gt_invΨ
            _ ≤ probSet νn (cubeSubset n C) := probSet_mono νn hBC
            _ = (probSet ν C) ^ n := probSet_prodSeq_cube ν n C
        by_contra hle
        push Not at hle
        have hpow := pow_le_pow_left₀ (probSet_nonneg ν C) hle n
        linarith
      have hA_lt : probSet μ A < 1 / Φ := by
        rcases hno_rect A C (fun x hx z hz => (Finset.mem_filter.mp hz).2 x hx) with hbadA | hbadC
        · exact hbadA
        · linarith
      let R : ℝ := max (2 : ℝ) ((s : ℝ) * (w : ℝ) / L_Ψ)
      have hR2 : 2 ≤ R := le_max_left _ _
      have hR_pos : 0 < R := by linarith
      have hbase_ge : R ^ (-(10 : ℝ)) ≤ (Δ : ℝ) / (2 * (s : ℝ)) :=
        lemma41_base_ge_rpow hs_pos hw1 hLΨ_pos hΔ_pos hs_div_Δ
      have hexp_nn : 0 ≤ 8 * t / α ^ 2 := by positivity
      have hrpow_le : R ^ (-(80 * t / α ^ 2)) ≤ ((Δ : ℝ) / (2 * (s : ℝ))) ^ (8 * t / α ^ 2) := by
        have heq : R ^ (-(80 * t / α ^ 2)) = (R ^ (-(10 : ℝ))) ^ (8 * t / α ^ 2) := by
          rw [← Real.rpow_mul hR_pos.le]
          congr 1; ring
        rw [heq]
        exact Real.rpow_le_rpow (by positivity) hbase_ge hexp_nn
      have hA_low : (α / 4) * R ^ (-(80 * t / α ^ 2)) < 1 / Φ := by
        have h1 : (α / 4) * R ^ (-(80 * t / α ^ 2)) ≤ probSet μ A :=
          le_trans (mul_le_mul_of_nonneg_left hrpow_le (by positivity)) hA_lb
        exact lt_of_le_of_lt h1 hA_lt
      have hΦ_pos : 0 < Φ := by linarith [show 0 < 4 / α from by positivity]
      rw [Real.rpow_neg hR_pos.le] at hA_low
      have hmul_pos : (α / 4) * (R ^ (80 * t / α ^ 2))⁻¹ * (4 / α) * R ^ (80 * t / α ^ 2) = 1 := by
        have hRpow_pos : 0 < R ^ (80 * t / α ^ 2) := Real.rpow_pos_of_pos hR_pos _
        field_simp [hα.ne', hRpow_pos.ne']
      have hcross : Φ < (4 / α) * R ^ (80 * t / α ^ 2) := by
        have hRpow_pos : 0 < R ^ (80 * t / α ^ 2) := Real.rpow_pos_of_pos hR_pos _
        have h1 : (α / 4) * (R ^ (80 * t / α ^ 2))⁻¹ * Φ < 1 := (lt_div_iff₀ hΦ_pos).mp hA_low
        have h2 := mul_lt_mul_of_pos_right h1 (mul_pos (div_pos (by norm_num : (0 : ℝ) < 4) hα) hRpow_pos)
        calc Φ = 1 * Φ := (one_mul _).symm
          _ = ((α / 4) * (R ^ (80 * t / α ^ 2))⁻¹ * (4 / α) * R ^ (80 * t / α ^ 2)) * Φ := by
              rw [hmul_pos]
          _ = ((α / 4) * (R ^ (80 * t / α ^ 2))⁻¹ * Φ) * ((4 / α) * R ^ (80 * t / α ^ 2)) := by
              ring
          _ < 1 * ((4 / α) * R ^ (80 * t / α ^ 2)) := h2
          _ = (4 / α) * R ^ (80 * t / α ^ 2) := one_mul _
      exact hcross

/-- Total-function specialization of `yin16_lemma_4_1_repaired` (`Yin16 Lemma 4.1`):
if `S` computes `f(x, y) = ⋀_i g(x, y_i)` where `Pr[g = false] ≤ β / n` and `g` admits no
`(1/Φ, 1/Ψ)` monochromatic `1`-rectangle, the identical repaired trade-off holds. -/
theorem yin16_lemma_4_1_total_conjunction {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    {n s w : Nat}
    (hn : 1 ≤ n) (hw : 1 ≤ w)
    (g : X → Y → Bool) (S : DetCellProbeScheme X (Fin n → Y) Bool s w)
    (μ : ProbDist X) (ν : ProbDist Y)
    (hcomp : S.ComputesFn (fun x y => decide (∀ i : Fin n, g x (y i) = true)))
    {β Φ Ψ t : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hweak : probEvent (pairProbDist μ ν) (fun xz => g xz.1 xz.2 = false) ≤ β / (n : ℝ))
    (hno_rect : ∀ (A : Finset X) (C : Finset Y),
      (∀ x ∈ A, ∀ z ∈ C, g x z = true) → probSet μ A < 1 / Φ ∨ probSet ν C < 1 / Ψ)
    (hΦ : 4 / (1 - β) < Φ) (hΨ1 : 1 < Ψ)
    (hΨn_log : 2 * Real.logb 2 (8 / (1 - β)) ≤ (n : ℝ) * Real.logb 2 Ψ)
    (ht : S.expProbes μ (prodSeqProbDist Y n (fun _ => ν)) ≤ t) :
    Φ < (4 / (1 - β)) *
        (max (2 : ℝ) ((s : ℝ) * (w : ℝ) / ((n : ℝ) * Real.logb 2 Ψ))) ^
          (80 * t / (1 - β) ^ 2) ∨
      ((1 - β) ^ 2 / 2048) *
        (((n : ℝ) * Real.logb 2 Ψ) / ((w : ℝ) + Real.logb 2 (max (2 : ℝ) (s : ℝ)))) < t := by
  let Rel0 : X → Y → Prop := fun x z => g x z = false
  let Rel1 : X → Y → Prop := fun x z => g x z = true
  have hsol : S.SolvesPromise (fun x y => ∃ i : Fin n, Rel0 x (y i))
      (fun x y => ∀ i : Fin n, Rel1 x (y i)) := by
    constructor
    · rintro x y ⟨i, hi⟩
      rw [hcomp x y]
      simp only [decide_eq_false_iff_not, not_forall]
      exact ⟨i, by simp [Rel0, hi]⟩
    · intro x y h
      rw [hcomp x y]
      simpa [Rel1] using h
  have hweak' : probEvent (pairProbDist μ ν) (fun xz => ¬ Rel1 xz.1 xz.2) ≤ β / (n : ℝ) := by
    have heq : probEvent (pairProbDist μ ν) (fun xz => ¬ Rel1 xz.1 xz.2) =
        probEvent (pairProbDist μ ν) (fun xz => g xz.1 xz.2 = false) := by
      unfold probEvent
      refine Finset.sum_congr rfl fun xz _ => by simp [Rel1]
    rwa [heq]
  have hno' : ∀ (A : Finset X) (C : Finset Y),
      (∀ x ∈ A, ∀ z ∈ C, ¬ Rel0 x z) → probSet μ A < 1 / Φ ∨ probSet ν C ≤ 1 / Ψ := by
    intro A C h
    rcases hno_rect A C (fun x hx z hz => Bool.eq_true_of_not_eq_false (h x hx z hz)) with hA | hC
    · exact Or.inl hA
    · exact Or.inr hC.le
  exact yin16_lemma_4_1_repaired hn hw S μ ν Rel0 Rel1 hsol hβ0 hβ1 hweak' hno'
    hΦ hΨ1 hΨn_log ht

end Lemma41

/-! ## Section 3: Metric Expansion, `Prop 5.1`, `Cor 5.2`, `Thms 1.1–1.2`, & `Thm 5.4` -/

section MetricAndHammingANN

/-- `0`-promise of `(γ, λ)-ANN_X^n`: at least one database point is `λ`-close to query `x`. -/
def annClose {X : Type} (dist : X → X → ℝ) (lam : ℝ) (n : Nat) (x : X) (y : Fin n → X) : Prop :=
  ∃ i : Fin n, dist x (y i) ≤ lam

/-- `1`-promise of `(γ, λ)-ANN_X^n`: every database point is `γλ`-far from query `x`. -/
def annFar {X : Type} (dist : X → X → ℝ) (γ lam : ℝ) (n : Nat) (x : X) (y : Fin n → X) : Prop :=
  ∀ i : Fin n, γ * lam < dist x (y i)

/-- **`Proposition 5.1` (`Yin16 §5`):** if `λ`-neighborhoods are `(Φ, Ψ)`-expanding under `μ`,
then no `(A, C)` with `∀ x ∈ A, ∀ z ∈ C, dist x z > λ` can have both `μ(A) ≥ 1 / Φ` and
`μ(C) ≥ 1.01 / Ψ` (indeed `μ(C) ≤ 1 / Ψ` already holds). -/
theorem yin16_proposition_5_1_ann_no_rect {X : Type} [Fintype X] [DecidableEq X]
    (μ : ProbDist X) (dist : X → X → ℝ) {lam Φ Ψ : ℝ} (hΨ : 0 < Ψ)
    (hexp : IsPhiPsiExpanding μ dist lam Φ Ψ)
    {A C : Finset X} (hno : ∀ x ∈ A, ∀ z ∈ C, ¬ (dist x z ≤ lam)) :
    probSet μ A < 1 / Φ ∨ probSet μ C < 101 / 100 / Ψ := by
  by_cases hA : probSet μ A < 1 / Φ
  · exact Or.inl hA
  · push Not at hA
    right
    have hN := hexp A hA
    have hsub : C ⊆ Finset.univ \ neighborhoodSet dist lam A := by
      intro z hzC
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, fun hzN => ?_⟩
      obtain ⟨x, hxA, hxle⟩ := (Finset.mem_filter.mp hzN).2
      exact hno x hxA z hzC hxle
    have hC_le : probSet μ C ≤ 1 / Ψ := by
      have h1 : probSet μ C ≤ probSet μ (Finset.univ \ neighborhoodSet dist lam A) :=
        probSet_mono μ hsub
      have h2 := PNP.Yin16RichnessAndClaim34Core.probSet_sdiff_univ μ (neighborhoodSet dist lam A)
      linarith
    have hlt : 1 / Ψ < 101 / 100 / Ψ := div_lt_div_of_pos_right (by norm_num) hΨ
    exact lt_of_le_of_lt hC_le hlt

/-- **`Corollary 5.2` (`Yin16 §5`, Deterministic):** under weak `γλ`-independence (`≤ β / n`)
and `(Φ, Ψ)`-expansion (`Φ > 4 / (1 - β)`, `n log₂ Ψ ≥ 2 log₂(8 / (1 - β))`), every
deterministic `(γ, λ)-ANN_X^n` scheme satisfies the repaired `Lemma 4.1` trade-off. -/
theorem yin16_corollary_5_2_ann_lb {X : Type} [Fintype X] [DecidableEq X] {n s w : Nat}
    (hn : 1 ≤ n) (hw : 1 ≤ w)
    (μ : ProbDist X) (dist : X → X → ℝ) {γ lam β Φ Ψ t : ℝ}
    (S : DetCellProbeScheme X (Fin n → X) Bool s w)
    (hsol : S.SolvesPromise (annClose dist lam n) (annFar dist γ lam n))
    (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hweak : IsWeaklyIndep μ dist (γ * lam) n β)
    (hexp : IsPhiPsiExpanding μ dist lam Φ Ψ)
    (hΦ : 4 / (1 - β) < Φ) (hΨ1 : 1 < Ψ)
    (hΨn_log : 2 * Real.logb 2 (8 / (1 - β)) ≤ (n : ℝ) * Real.logb 2 Ψ)
    (ht : S.expProbes μ (prodSeqProbDist X n (fun _ => μ)) ≤ t) :
    Φ < (4 / (1 - β)) *
        (max (2 : ℝ) ((s : ℝ) * (w : ℝ) / ((n : ℝ) * Real.logb 2 Ψ))) ^
          (80 * t / (1 - β) ^ 2) ∨
      ((1 - β) ^ 2 / 2048) *
        (((n : ℝ) * Real.logb 2 Ψ) / ((w : ℝ) + Real.logb 2 (max (2 : ℝ) (s : ℝ)))) < t := by
  classical
  let Rel0 : X → X → Prop := fun x z => dist x z ≤ lam
  let Rel1 : X → X → Prop := fun x z => γ * lam < dist x z
  have hweak' : probEvent (pairProbDist μ μ) (fun xz => ¬ Rel1 xz.1 xz.2) ≤ β / (n : ℝ) := by
    have heq : probEvent (pairProbDist μ μ) (fun xz => ¬ Rel1 xz.1 xz.2) =
        expect μ (fun x => probSet μ (neighborhood dist (γ * lam) x)) := by
      unfold probEvent pairProbDist expect probSet neighborhood
      dsimp only
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hiff : (¬ Rel1 x z) ↔ dist x z ≤ γ * lam := by
        dsimp only [Rel1]; exact not_lt
      by_cases h1 : dist x z ≤ γ * lam
      · have h2 : ¬ Rel1 x z := hiff.mpr h1
        simp [h1, h2]
      · have h2 : ¬ (¬ Rel1 x z) := fun h => h1 (hiff.mp h)
        simp [h1, h2]
    rw [heq]
    exact hweak
  have hno_exact : ∀ (A C : Finset X),
      (∀ x ∈ A, ∀ z ∈ C, ¬ Rel0 x z) → probSet μ A < 1 / Φ ∨ probSet μ C ≤ 1 / Ψ := by
    intro A C h
    by_cases hA : probSet μ A < 1 / Φ
    · exact Or.inl hA
    · push Not at hA
      right
      have hN := hexp A hA
      have hsub : C ⊆ Finset.univ \ neighborhoodSet dist lam A := by
        intro z hzC
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, fun hzN => ?_⟩
        obtain ⟨x, hxA, hxle⟩ := (Finset.mem_filter.mp hzN).2
        exact h x hxA z hzC hxle
      have h1 : probSet μ C ≤ probSet μ (Finset.univ \ neighborhoodSet dist lam A) :=
        probSet_mono μ hsub
      have h2 := PNP.Yin16RichnessAndClaim34Core.probSet_sdiff_univ μ (neighborhoodSet dist lam A)
      linarith
  exact yin16_lemma_4_1_repaired hn hw S μ μ Rel0 Rel1 hsol hβ0 hβ1 hweak' hno_exact
    hΦ hΨ1 hΨn_log ht

/-- **`Corollary 5.2` (`Yin16 §5`, Las Vegas):** extends `yin16_corollary_5_2_ann_lb` to arbitrary
Las Vegas randomized cell-probe schemes by fixing random coins via `las_vegas_fix_coins`. -/
theorem yin16_corollary_5_2_las_vegas {X Rand : Type} [Fintype X] [DecidableEq X] [Fintype Rand]
    {n s w : Nat}
    (hn : 1 ≤ n) (hw : 1 ≤ w)
    (μ : ProbDist X) (dist : X → X → ℝ) {γ lam β Φ Ψ t : ℝ}
    (L : LasVegasCellProbeScheme X (Fin n → X) Bool Rand s w)
    (hsol : L.SolvesPromise (annClose dist lam n) (annFar dist γ lam n))
    (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hweak : IsWeaklyIndep μ dist (γ * lam) n β)
    (hexp : IsPhiPsiExpanding μ dist lam Φ Ψ)
    (hΦ : 4 / (1 - β) < Φ) (hΨ1 : 1 < Ψ)
    (hΨn_log : 2 * Real.logb 2 (8 / (1 - β)) ≤ (n : ℝ) * Real.logb 2 Ψ)
    (ht : L.expProbes μ (prodSeqProbDist X n (fun _ => μ)) ≤ t) :
    Φ < (4 / (1 - β)) *
        (max (2 : ℝ) ((s : ℝ) * (w : ℝ) / ((n : ℝ) * Real.logb 2 Ψ))) ^
          (80 * t / (1 - β) ^ 2) ∨
      ((1 - β) ^ 2 / 2048) *
        (((n : ℝ) * Real.logb 2 Ψ) / ((w : ℝ) + Real.logb 2 (max (2 : ℝ) (s : ℝ)))) < t := by
  let νn := prodSeqProbDist X n (fun _ => μ)
  obtain ⟨r, hr_sol, hr_t⟩ := las_vegas_fix_coins L μ νn hsol ht
  exact yin16_corollary_5_2_ann_lb hn hw μ dist (L.scheme r) hr_sol hβ0 hβ1 hweak hexp
    hΦ hΨ1 hΨn_log hr_t

/-- **`Theorem 1.2` (`Yin16 §1.1`, Explicit Two-Branch Probe Lower Bound):**
when `(4 / (1 - β))^2 ≤ Φ` (so `log₂((1 - β) Φ / 4) ≥ (1 / 2) log₂ Φ`), any deterministic or
Las Vegas `(γ, λ)-ANN_X^n` scheme satisfies
`t > ((1 - β)^2 / 160) * (log₂ Φ / log₂ max(2, s w / (n log₂ Ψ)))` OR
`t > ((1 - β)^2 / 2048) * (n log₂ Ψ / (w + log₂ max(2, s)))`. -/
theorem yin16_theorem_1_2_metric_ann_lb {X Rand : Type} [Fintype X] [DecidableEq X] [Fintype Rand]
    {n s w : Nat}
    (hn : 1 ≤ n) (hw : 1 ≤ w)
    (μ : ProbDist X) (dist : X → X → ℝ) {γ lam β Φ Ψ t : ℝ}
    (L : LasVegasCellProbeScheme X (Fin n → X) Bool Rand s w)
    (hsol : L.SolvesPromise (annClose dist lam n) (annFar dist γ lam n))
    (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hweak : IsWeaklyIndep μ dist (γ * lam) n β)
    (hexp : IsPhiPsiExpanding μ dist lam Φ Ψ)
    (hΦ_sq : (4 / (1 - β)) ^ 2 ≤ Φ) (hΨ1 : 1 < Ψ)
    (hΨn_log : 2 * Real.logb 2 (8 / (1 - β)) ≤ (n : ℝ) * Real.logb 2 Ψ)
    (ht : L.expProbes μ (prodSeqProbDist X n (fun _ => μ)) ≤ t) :
    ((1 - β) ^ 2 / 160) *
        (Real.logb 2 Φ /
          Real.logb 2 (max (2 : ℝ) ((s : ℝ) * (w : ℝ) / ((n : ℝ) * Real.logb 2 Ψ)))) < t ∨
      ((1 - β) ^ 2 / 2048) *
        (((n : ℝ) * Real.logb 2 Ψ) / ((w : ℝ) + Real.logb 2 (max (2 : ℝ) (s : ℝ)))) < t := by
  let α : ℝ := 1 - β
  have hα : 0 < α := by dsimp only [α]; linarith
  have hα_le1 : α ≤ 1 := by dsimp only [α]; linarith
  have h4α_ge : 4 ≤ 4 / α := by rw [le_div_iff₀ hα]; linarith
  have hΦ_gt : 4 / α < Φ := by
    have h1 : 4 / α < (4 / α) ^ 2 := by nlinarith
    exact lt_of_lt_of_le h1 hΦ_sq
  have hcor := yin16_corollary_5_2_las_vegas hn hw μ dist L hsol hβ0 hβ1 hweak hexp
    hΦ_gt hΨ1 hΨn_log ht
  rcases hcor with hbranch1 | hbranch2
  · left
    let R : ℝ := max (2 : ℝ) ((s : ℝ) * (w : ℝ) / ((n : ℝ) * Real.logb 2 Ψ))
    have hR2 : 2 ≤ R := le_max_left _ _
    have hlogR_ge1 : 1 ≤ Real.logb 2 R := by
      have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hR2
      rwa [Real.logb_self_eq_one (by norm_num)] at h1
    have hlogR_pos : 0 < Real.logb 2 R := by linarith
    have hΦ_pos : 0 < Φ := by linarith
    have hαΦ_pos : 0 < α * Φ / 4 := by positivity
    have hpow_gt : α * Φ / 4 < R ^ (80 * t / α ^ 2) := by
      have hmul := mul_lt_mul_of_pos_left hbranch1 (div_pos hα (by norm_num : (0 : ℝ) < 4))
      have heq1 : (α / 4) * ((4 / α) * R ^ (80 * t / α ^ 2)) = R ^ (80 * t / α ^ 2) := by
        field_simp [hα.ne']
      have heq2 : (α / 4) * Φ = α * Φ / 4 := by ring
      rw [heq1, heq2] at hmul
      exact hmul
    have hlog_lt : Real.logb 2 (α * Φ / 4) < (80 * t / α ^ 2) * Real.logb 2 R := by
      have hR_pos : 0 < R := by linarith
      have h1 : Real.logb 2 (α * Φ / 4) < Real.logb 2 (R ^ (80 * t / α ^ 2)) := by
        rw [Real.logb, Real.logb]
        exact div_lt_div_of_pos_right (Real.log_lt_log hαΦ_pos hpow_gt) (Real.log_pos (by norm_num))
      have h2 : Real.logb 2 (R ^ (80 * t / α ^ 2)) = (80 * t / α ^ 2) * Real.logb 2 R := by
        rw [Real.logb, Real.logb, Real.log_rpow hR_pos, mul_div_assoc]
      linarith
    have hhalf_log : (1 / 2 : ℝ) * Real.logb 2 Φ ≤ Real.logb 2 (α * Φ / 4) := by
      have hmul_eq : α * Φ / 4 = Φ / (4 / α) := by field_simp [hα.ne']
      rw [hmul_eq, Real.logb_div hΦ_pos.ne' (by positivity)]
      have h4α_le : Real.logb 2 (4 / α) ≤ (1 / 2 : ℝ) * Real.logb 2 Φ := by
        have h1 : Real.logb 2 ((4 / α) ^ 2) ≤ Real.logb 2 Φ :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) hΦ_sq
        rw [Real.logb_pow] at h1
        push_cast at h1
        linarith
      linarith
    have hcomb : (1 / 2 : ℝ) * Real.logb 2 Φ < (80 * t / α ^ 2) * Real.logb 2 R :=
      lt_of_le_of_lt hhalf_log hlog_lt
    have hdivR : (1 / 2 : ℝ) * Real.logb 2 Φ / Real.logb 2 R < 80 * t / α ^ 2 :=
      (div_lt_iff₀ hlogR_pos).mpr hcomb
    have hα2_pos : 0 < α ^ 2 := sq_pos_of_pos hα
    have hmul_α : (α ^ 2 / 80) * ((1 / 2 : ℝ) * Real.logb 2 Φ / Real.logb 2 R) < t := by
      have h1 := mul_lt_mul_of_pos_left hdivR (div_pos hα2_pos (by norm_num : (0 : ℝ) < 80))
      have heq : (α ^ 2 / 80) * (80 * t / α ^ 2) = t := by field_simp [hα.ne']
      rwa [heq] at h1
    have heq_lhs : (α ^ 2 / 80) * ((1 / 2 : ℝ) * Real.logb 2 Φ / Real.logb 2 R) =
        (α ^ 2 / 160) * (Real.logb 2 Φ / Real.logb 2 R) := by ring
    rwa [← heq_lhs]
  · exact Or.inr hbranch2

/-- **`Theorem 5.4` (`Yin16 §5.1`, Static Hamming Cube `(γ, λ)-ANN` Lower Bound):**
for all `n ≥ 1`, `w ≥ 1`, `γ ≥ 1`, and `d ≥ max(32 ln(2n), 1024 γ^2)`, there exists `λ ≥ d / (4 γ)`
such that every Las Vegas (and deterministic) `s`-cell `w`-bit scheme solving `(γ, λ)-ANN` over
uniform `{0, 1}^d` has expected probe count `t` satisfying
`t > (1 / 655360) * (d / (γ^2 log₂ max(2, s w γ^2 / (n d))))` OR
`t > (1 / 1048576) * (n d / (γ^2 (w + log₂ max(2, s))))`. -/
theorem yin16_theorem_5_4_hamming_ann_lb {n d s w : Nat} {Rand : Type} [Fintype Rand]
    (hn : 1 ≤ n) (hw : 1 ≤ w) {γ : ℝ} (hγ : 1 ≤ γ)
    (hd_e3 : 32 * Real.log (2 * (n : ℝ)) ≤ (d : ℝ))
    (hd_γ : 1024 * γ ^ 2 ≤ (d : ℝ)) :
    let distH : (Fin d → Bool) → (Fin d → Bool) → ℝ := fun u v => (hammingDist u v : ℝ)
    let lam : ℝ := ((d : ℝ) / 2 - Real.sqrt (2 * (d : ℝ) * Real.log (2 * (n : ℝ)))) / γ
    (d : ℝ) / (4 * γ) ≤ lam ∧
      ∀ (L : LasVegasCellProbeScheme (Fin d → Bool) (Fin n → (Fin d → Bool)) Bool Rand s w)
        (t : ℝ),
        L.SolvesPromise (annClose distH lam n) (annFar distH γ lam n) →
        L.expProbes (unifCubeProbDist d) (prodSeqProbDist (Fin d → Bool) n (fun _ => unifCubeProbDist d)) ≤ t →
        (1 / 655360 : ℝ) *
            ((d : ℝ) / (γ ^ 2 * Real.logb 2 (max (2 : ℝ) ((s : ℝ) * (w : ℝ) * γ ^ 2 / ((n : ℝ) * (d : ℝ)))))) < t ∨
          (1 / 1048576 : ℝ) *
            (((n : ℝ) * (d : ℝ)) / (γ ^ 2 * ((w : ℝ) + Real.logb 2 (max (2 : ℝ) (s : ℝ))))) < t := by
  intro distH lam
  have hγ_pos : 0 < γ := by linarith
  obtain ⟨hd1, hlam_lb⟩ := yin16_e3_repaired_dim_radius hn hγ_pos hd_e3
  refine ⟨hlam_lb, fun L t hsol ht => ?_⟩
  let Φ : ℝ := Real.exp ((d : ℝ) / (128 * γ ^ 2))
  have harg8 : 8 ≤ (d : ℝ) / (128 * γ ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have he_gt2 : (2 : ℝ) < Real.exp 1 := by
    have h := Real.exp_one_gt_d9
    linarith
  have hΦ_ge256 : (256 : ℝ) ≤ Φ := by
    calc (256 : ℝ) = (2 : ℝ) ^ (8 : Nat) := by norm_num
      _ ≤ (Real.exp 1) ^ (8 : Nat) := pow_le_pow_left₀ (by norm_num) he_gt2.le 8
      _ = Real.exp 8 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ Real.exp ((d : ℝ) / (128 * γ ^ 2)) := Real.exp_le_exp.mpr harg8
  have hΦ_sq : (4 / (1 - (1 / 2 : ℝ))) ^ 2 ≤ Φ := by
    have heq : (4 / (1 - (1 / 2 : ℝ))) ^ 2 = (64 : ℝ) := by norm_num
    linarith
  have hΦ1 : 1 < Φ := by linarith
  have hlog2_lt1 : Real.log 2 < 1 := by
    have h := Real.log_two_lt_d9
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogΦ_eq : Real.logb 2 Φ = (d : ℝ) / (128 * γ ^ 2 * Real.log 2) := by
    dsimp only [Φ]
    rw [Real.logb, Real.log_exp]
    ring
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hΨn_log : 2 * Real.logb 2 (8 / (1 - (1 / 2 : ℝ))) ≤ (n : ℝ) * Real.logb 2 Φ := by
    have h16 : 2 * Real.logb 2 (8 / (1 - (1 / 2 : ℝ))) = 8 := by
      rw [show (8 / (1 - (1 / 2 : ℝ))) = (2 : ℝ) ^ (4 : Nat) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      norm_num
    have h8_le : 8 ≤ Real.logb 2 Φ := by
      rw [hlogΦ_eq, le_div_iff₀ (by positivity)]
      nlinarith
    have hn_le : Real.logb 2 Φ ≤ (n : ℝ) * Real.logb 2 Φ :=
      le_mul_of_one_le_left (by positivity) hn1
    linarith
  have hweak := hamming_weak_indep hn hd1 hγ_pos
  have hexp := hamming_finite_marton_expanding hn hγ hd_e3
  have hthm := yin16_theorem_1_2_metric_ann_lb hn hw (unifCubeProbDist d) distH L hsol
    (by norm_num) (by norm_num) hweak hexp hΦ_sq hΦ1 hΨn_log ht
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  rcases hthm with h1 | h2
  · left
    let Xr : ℝ := (s : ℝ) * (w : ℝ) * γ ^ 2 / ((n : ℝ) * (d : ℝ))
    have hXr_nn : 0 ≤ Xr := by positivity
    have hratio_le : (s : ℝ) * (w : ℝ) / ((n : ℝ) * Real.logb 2 Φ) ≤ 128 * Xr := by
      have heq : (s : ℝ) * (w : ℝ) / ((n : ℝ) * Real.logb 2 Φ) =
          (128 * Real.log 2) * Xr := by
        rw [hlogΦ_eq]
        dsimp only [Xr]
        field_simp [hn_pos.ne', hd_pos.ne', hγ_pos.ne', hlog2_pos.ne']
      rw [heq]
      exact mul_le_mul_of_nonneg_right (by linarith) hXr_nn
    have hmax_le : max (2 : ℝ) ((s : ℝ) * (w : ℝ) / ((n : ℝ) * Real.logb 2 Φ)) ≤
        (max (2 : ℝ) Xr) ^ (8 : Nat) := by
      have h2_le : (2 : ℝ) ≤ (max (2 : ℝ) Xr) ^ (8 : Nat) := by
        have hM : (2 : ℝ) ≤ max (2 : ℝ) Xr := le_max_left _ _
        calc (2 : ℝ) ≤ 2 ^ (8 : Nat) := by norm_num
          _ ≤ (max (2 : ℝ) Xr) ^ (8 : Nat) := pow_le_pow_left₀ (by norm_num) hM 8
      have h128_le : 128 * Xr ≤ (max (2 : ℝ) Xr) ^ (8 : Nat) := by
        have hM2 : (2 : ℝ) ≤ max (2 : ℝ) Xr := le_max_left _ _
        have h128 : (128 : ℝ) ≤ (max (2 : ℝ) Xr) ^ (7 : Nat) := by
          calc (128 : ℝ) = (2 : ℝ) ^ (7 : Nat) := by norm_num
            _ ≤ (max (2 : ℝ) Xr) ^ (7 : Nat) := pow_le_pow_left₀ (by norm_num) hM2 7
        have hX_le : Xr ≤ max (2 : ℝ) Xr := le_max_right _ _
        calc 128 * Xr ≤ (max (2 : ℝ) Xr) ^ (7 : Nat) * max (2 : ℝ) Xr :=
              mul_le_mul h128 hX_le hXr_nn (by positivity)
          _ = (max (2 : ℝ) Xr) ^ (8 : Nat) := by ring
      exact max_le h2_le (le_trans hratio_le h128_le)
    have hlog_le : Real.logb 2 (max (2 : ℝ) ((s : ℝ) * (w : ℝ) / ((n : ℝ) * Real.logb 2 Φ))) ≤
        8 * Real.logb 2 (max (2 : ℝ) Xr) := by
      have hpos1 : 0 < max (2 : ℝ) ((s : ℝ) * (w : ℝ) / ((n : ℝ) * Real.logb 2 Φ)) := by positivity
      have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hpos1 hmax_le
      rwa [Real.logb_pow] at h1
    have hlog_pos1 : 0 < Real.logb 2 (max (2 : ℝ) ((s : ℝ) * (w : ℝ) / ((n : ℝ) * Real.logb 2 Φ))) := by
      have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num)
        (le_max_left (2 : ℝ) ((s : ℝ) * (w : ℝ) / ((n : ℝ) * Real.logb 2 Φ)))
      rw [Real.logb_self_eq_one (by norm_num)] at h1
      linarith
    have hlog_pos2 : 0 < Real.logb 2 (max (2 : ℝ) Xr) := by
      have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) (le_max_left (2 : ℝ) Xr)
      rw [Real.logb_self_eq_one (by norm_num)] at h1
      linarith
    have hΦ_ge_no_log : (d : ℝ) / (128 * γ ^ 2) ≤ Real.logb 2 Φ := by
      rw [hlogΦ_eq]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by nlinarith [show 0 < 128 * γ ^ 2 from by positivity])
    have h_cmp :
        (1 / 655360 : ℝ) * ((d : ℝ) / (γ ^ 2 * Real.logb 2 (max (2 : ℝ) Xr))) ≤
          ((1 - (1 / 2 : ℝ)) ^ 2 / 160) *
            (Real.logb 2 Φ /
              Real.logb 2 (max (2 : ℝ) ((s : ℝ) * (w : ℝ) / ((n : ℝ) * Real.logb 2 Φ)))) := by
      have hdiv_log :
          (d : ℝ) / (128 * γ ^ 2 * (8 * Real.logb 2 (max (2 : ℝ) Xr))) ≤
            Real.logb 2 Φ /
              Real.logb 2 (max (2 : ℝ) ((s : ℝ) * (w : ℝ) / ((n : ℝ) * Real.logb 2 Φ))) := by
        calc (d : ℝ) / (128 * γ ^ 2 * (8 * Real.logb 2 (max (2 : ℝ) Xr)))
            = ((d : ℝ) / (128 * γ ^ 2)) / (8 * Real.logb 2 (max (2 : ℝ) Xr)) := by ring
          _ ≤ Real.logb 2 Φ / (8 * Real.logb 2 (max (2 : ℝ) Xr)) :=
              div_le_div_of_nonneg_right hΦ_ge_no_log (by positivity)
          _ ≤ Real.logb 2 Φ /
                Real.logb 2 (max (2 : ℝ) ((s : ℝ) * (w : ℝ) / ((n : ℝ) * Real.logb 2 Φ))) := by
              refine div_le_div_of_nonneg_left ?_ hlog_pos1 hlog_le
              have h1 : 0 ≤ (d : ℝ) / (128 * γ ^ 2) := by positivity
              linarith
      have hcoeff : (1 / 655360 : ℝ) * ((d : ℝ) / (γ ^ 2 * Real.logb 2 (max (2 : ℝ) Xr))) =
          ((1 - (1 / 2 : ℝ)) ^ 2 / 160) *
            ((d : ℝ) / (128 * γ ^ 2 * (8 * Real.logb 2 (max (2 : ℝ) Xr)))) := by
        ring
      rw [hcoeff]
      exact mul_le_mul_of_nonneg_left hdiv_log (by norm_num)
    exact lt_of_le_of_lt h_cmp h1
  · right
    have hw_pos : (0 : ℝ) < (w : ℝ) + Real.logb 2 (max (2 : ℝ) (s : ℝ)) := by
      have hw1 : (1 : ℝ) ≤ (w : ℝ) := Nat.one_le_cast.mpr hw
      have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) (le_max_left (2 : ℝ) (s : ℝ))
      rw [Real.logb_self_eq_one (by norm_num)] at h1
      linarith
    have hlogΦ_lb : (d : ℝ) / (128 * γ ^ 2) ≤ Real.logb 2 Φ := by
      rw [hlogΦ_eq]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by nlinarith [show 0 < 128 * γ ^ 2 from by positivity])
    have hcmp :
        (1 / 1048576 : ℝ) * (((n : ℝ) * (d : ℝ)) / (γ ^ 2 * ((w : ℝ) + Real.logb 2 (max (2 : ℝ) (s : ℝ))))) ≤
          ((1 - (1 / 2 : ℝ)) ^ 2 / 2048) *
            (((n : ℝ) * Real.logb 2 Φ) / ((w : ℝ) + Real.logb 2 (max (2 : ℝ) (s : ℝ)))) := by
      have heq :
          (1 / 1048576 : ℝ) * (((n : ℝ) * (d : ℝ)) / (γ ^ 2 * ((w : ℝ) + Real.logb 2 (max (2 : ℝ) (s : ℝ))))) =
            ((1 - (1 / 2 : ℝ)) ^ 2 / 2048) *
              (((n : ℝ) * ((d : ℝ) / (128 * γ ^ 2))) / ((w : ℝ) + Real.logb 2 (max (2 : ℝ) (s : ℝ)))) := by
        field_simp [hγ_pos.ne', hw_pos.ne']
        ring
      rw [heq]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlogΦ_lb hn_pos.le) hw_pos.le
    exact lt_of_le_of_lt hcmp h2

/-- **`Theorem 1.1` (`Yin16 §1.1`, Single-Branch Hamming Cube `(γ, λ)-ANN` Lower Bound):**
when additionally `2 * (w + log₂ max(2, s)) ≤ n` (captured by `d < n^{o(1)}`, `w < n^{o(1)}`,
`s < 2^d`), the second branch dominates the first, yielding the single lower bound
`(1 / 655360) * (d / (γ^2 log₂ max(2, s w γ^2 / (n d)))) < t`. -/
theorem yin16_theorem_1_1_hamming_ann_single_lb {n d s w : Nat} {Rand : Type} [Fintype Rand]
    (hn : 1 ≤ n) (hw : 1 ≤ w) {γ : ℝ} (hγ : 1 ≤ γ)
    (hd_e3 : 32 * Real.log (2 * (n : ℝ)) ≤ (d : ℝ))
    (hd_γ : 1024 * γ ^ 2 ≤ (d : ℝ))
    (hn_dom : 2 * ((w : ℝ) + Real.logb 2 (max (2 : ℝ) (s : ℝ))) ≤ (n : ℝ)) :
    let distH : (Fin d → Bool) → (Fin d → Bool) → ℝ := fun u v => (hammingDist u v : ℝ)
    let lam : ℝ := ((d : ℝ) / 2 - Real.sqrt (2 * (d : ℝ) * Real.log (2 * (n : ℝ)))) / γ
    (d : ℝ) / (4 * γ) ≤ lam ∧
      ∀ (L : LasVegasCellProbeScheme (Fin d → Bool) (Fin n → (Fin d → Bool)) Bool Rand s w)
        (t : ℝ),
        L.SolvesPromise (annClose distH lam n) (annFar distH γ lam n) →
        L.expProbes (unifCubeProbDist d) (prodSeqProbDist (Fin d → Bool) n (fun _ => unifCubeProbDist d)) ≤ t →
        (1 / 655360 : ℝ) *
          ((d : ℝ) / (γ ^ 2 * Real.logb 2 (max (2 : ℝ) ((s : ℝ) * (w : ℝ) * γ ^ 2 / ((n : ℝ) * (d : ℝ)))))) < t := by
  intro distH lam
  obtain ⟨hlam, h54⟩ := yin16_theorem_5_4_hamming_ann_lb (Rand := Rand) hn hw hγ hd_e3 hd_γ
  refine ⟨hlam, fun L t hsol ht => ?_⟩
  rcases h54 L t hsol ht with h1 | h2
  · exact h1
  · have hw_pos : (0 : ℝ) < (w : ℝ) + Real.logb 2 (max (2 : ℝ) (s : ℝ)) := by
      have hw1 : (1 : ℝ) ≤ (w : ℝ) := Nat.one_le_cast.mpr hw
      have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) (le_max_left (2 : ℝ) (s : ℝ))
      rw [Real.logb_self_eq_one (by norm_num)] at h1
      linarith
    have hlogR_ge1 : 1 ≤ Real.logb 2 (max (2 : ℝ) ((s : ℝ) * (w : ℝ) * γ ^ 2 / ((n : ℝ) * (d : ℝ)))) := by
      have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num)
        (le_max_left (2 : ℝ) ((s : ℝ) * (w : ℝ) * γ ^ 2 / ((n : ℝ) * (d : ℝ))))
      rwa [Real.logb_self_eq_one (by norm_num)] at h1
    have hγ_pos : 0 < γ := by linarith
    have hbranch1_le :
        (1 / 655360 : ℝ) *
          ((d : ℝ) / (γ ^ 2 * Real.logb 2 (max (2 : ℝ) ((s : ℝ) * (w : ℝ) * γ ^ 2 / ((n : ℝ) * (d : ℝ)))))) ≤
          (1 / 655360 : ℝ) * ((d : ℝ) / γ ^ 2) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) (sq_pos_of_pos hγ_pos) ?_
      exact le_mul_of_one_le_right (sq_nonneg γ) hlogR_ge1
    have hbranch2_ge :
        (1 / 655360 : ℝ) * ((d : ℝ) / γ ^ 2) ≤
          (1 / 1048576 : ℝ) * (((n : ℝ) * (d : ℝ)) / (γ ^ 2 * ((w : ℝ) + Real.logb 2 (max (2 : ℝ) (s : ℝ))))) := by
      have hn_ratio : (2 : ℝ) ≤ (n : ℝ) / ((w : ℝ) + Real.logb 2 (max (2 : ℝ) (s : ℝ))) :=
        (le_div_iff₀ hw_pos).mpr hn_dom
      calc (1 / 655360 : ℝ) * ((d : ℝ) / γ ^ 2)
          ≤ (1 / 1048576 : ℝ) * 2 * ((d : ℝ) / γ ^ 2) := by
            have hdγ : 0 ≤ (d : ℝ) / γ ^ 2 := by positivity
            nlinarith
        _ ≤ (1 / 1048576 : ℝ) * ((n : ℝ) / ((w : ℝ) + Real.logb 2 (max (2 : ℝ) (s : ℝ)))) *
              ((d : ℝ) / γ ^ 2) := by
            have hmul := mul_le_mul_of_nonneg_left hn_ratio (by norm_num : (0 : ℝ) ≤ 1 / 1048576)
            exact mul_le_mul_of_nonneg_right hmul (by positivity)
        _ = (1 / 1048576 : ℝ) *
              (((n : ℝ) * (d : ℝ)) / (γ ^ 2 * ((w : ℝ) + Real.logb 2 (max (2 : ℝ) (s : ℝ))))) := by
            field_simp [hγ_pos.ne', hw_pos.ne']
            try ring
    linarith

/-- Discrete sufficient condition for the `[YIN16-E3]` dimension threshold `32 * ln(2 n) ≤ d`:
if `1 ≤ n`, `n < 2 ^ b`, and `32 * (b + 1) ≤ d`, then `32 * Real.log (2 * n) ≤ d`. -/
theorem yin16_e3_dim_of_two_pow_bound {n b d : Nat} (hn : 1 ≤ n) (hpow : n < 2 ^ b)
    (hd : 32 * (b + 1) ≤ d) :
    32 * Real.log (2 * (n : ℝ)) ≤ (d : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h2n_le : 2 * (n : ℝ) ≤ (2 : ℝ) ^ (b + 1) := by
    have hnat : 2 * n ≤ 2 ^ (b + 1) := by rw [Nat.pow_succ']; omega
    exact_mod_cast hnat
  have hlog2 : Real.log 2 < 1 := by
    have h := Real.log_two_lt_d9
    linarith
  have hlog_le : Real.log (2 * (n : ℝ)) ≤ ((b + 1 : Nat) : ℝ) := by
    calc Real.log (2 * (n : ℝ))
        ≤ Real.log ((2 : ℝ) ^ (b + 1)) := Real.log_le_log (by positivity) h2n_le
      _ = ((b + 1 : Nat) : ℝ) * Real.log 2 := Real.log_pow 2 (b + 1)
      _ ≤ ((b + 1 : Nat) : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2.le (Nat.cast_nonneg _)
      _ = ((b + 1 : Nat) : ℝ) := mul_one _
  have hd_real : 32 * ((b + 1 : Nat) : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  linarith

end MetricAndHammingANN

end PNP.Yin16CellProbeRichnessTheorem
