/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.Dinur23HellingerAndMissingElementCore
import PNP.KK16FiniteMartonDiameterCore
import PNP.KK16GapHammingPaleyZygmundCore
import PNP.Yin16RichnessAndClaim34Core

/-!
# Yin '16 Finite Marton Blowing-Up, Hoeffding Independence, & `[YIN16-E3]` Repair (`§5.1`)

This module discharges Harper's vertex-isoperimetric theorem (`[9]`) and the Chernoff bound in
Section 5.1 of Yitong Yin, *"Simple average-case lower bounds for approximate near-neighbor from
isoperimetric inequalities"*, ICALP 2016 (LIPIcs Vol. 55, Art. 84,
`https://doi.org/10.4230/LIPIcs.ICALP.2016.84`; `https://arxiv.org/abs/1602.05391`), with zero
external black boxes and zero `MeasureTheory`:

1. **Metric Neighborhood Expansion & Weak Independence (`Section 1`):**
   - `neighborhood`, `neighborhoodSet`, `IsWeaklyIndep`, and `IsPhiPsiExpanding` (`Defs 5.1–5.2`).
2. **Refutation of Printed `d ≥ 32 log_2 n` & Certified `d ≥ 32 ln(2n)` Fix (`Section 2`, `[YIN16-E3]`):**
   - `yin16_e3_refutation_2_32`, `yin16_e3_refutation_3_51`, `yin16_e3_refutation_4_64`:
     explicit counterexamples where printed `d ≥ 32 log_2 n` holds while
     `d / 2 - √(2 d ln(2n)) < d / 4`.
   - `yin16_e3_repaired_dim_radius`: certifies `d / (4 γ) ≤ λ` for all `n ≥ 1`, `γ ≥ 1` whenever
     `d ≥ 32 ln(2n)`.
3. **Boolean-Cube Weak `γλ`-Independence via `Dinur23.prop1_hoeffding_bool` (`Section 3`):**
   - `unifCubeProbDist`, `unifCubeProbDist_p`, `hamming_ball_hoeffding_le` (pairing `flipCube`
     antisymmetry with `Dinur23HellingerAndMissingElementCore.prop1_hoeffding_bool` to eliminate
     any factor-of-`2` loss), and `hamming_weak_indep` (`≤ 1 / (2 n)`).
4. **Finite Marton Blowing-Up Discharge of Harper `[9]` (`Section 4`):**
   - `hamming_finite_marton_expanding`: proves `(Φ, Ψ)`-expansion of `{0, 1}^d` at
     `Φ = Ψ = exp(d / (128 γ^2))` directly from `KK16FiniteMartonDiameterCore.marton_w1_unifCube`
     and `glueCouplings_spec`.
-/

set_option autoImplicit false

namespace PNP.Yin16FiniteMartonHarperCore

open scoped BigOperators
open PNP.IK10MomentMethodChernoffCore
  (ProbDist probEvent expect boolInd unifProbDist boolInd_nonneg boolInd_le_one
   probEvent_mono expect_const expect_le_expect)
open PNP.BassilySmithShuffleSeparationCore (prodSeqProbDist)
open PNP.Dinur23HellingerAndMissingElementCore (prop1_hoeffding_bool)
open PNP.KK16GapHammingPaleyZygmundCore
  (hammingDist hammingDist_symm hammingDist_flip_left)
open PNP.KK16FiniteMartonDiameterCore
  (IsCoupling glueCouplings glueCouplings_spec unifCube isDist_unifCube
   marton_w1_unifCube unifSubsetDist isDist_unifSubsetDist klDiv_unifSubsetDist_unifCube
   hammingDist_triangle)
open PNP.MNSW98RoundEliminationCore (IsDist klDiv)
open PNP.Yin16RichnessAndClaim34Core (probSet probSet_eq_probEvent probSet_sdiff_univ)

/-! ## Section 1: Metric Neighborhoods, Weak Independence, & `(Φ, Ψ)`-Expansion -/

section MetricDefs

/-- Closed `r`-neighborhood of point `x` in finite metric space `(X, dist)`. -/
noncomputable def neighborhood {X : Type} [Fintype X] (dist : X → X → ℝ) (r : ℝ) (x : X) :
    Finset X :=
  Finset.univ.filter fun z => dist x z ≤ r

/-- Closed `r`-neighborhood of subset `A ⊆ X` in finite metric space `(X, dist)`. -/
noncomputable def neighborhoodSet {X : Type} [Fintype X] (dist : X → X → ℝ) (r : ℝ)
    (A : Finset X) : Finset X :=
  Finset.univ.filter fun z => ∃ x ∈ A, dist x z ≤ r

/-- Weak `r`-independence under distribution `μ`: expected `μ(N_r(x)) ≤ β / n`. -/
def IsWeaklyIndep {X : Type} [Fintype X] (μ : ProbDist X) (dist : X → X → ℝ)
    (r : ℝ) (n : Nat) (β : ℝ) : Prop :=
  expect μ (fun x => probSet μ (neighborhood dist r x)) ≤ β / (n : ℝ)

/-- `(Φ, Ψ)`-expansion (`Yin16 Def 5.2`): every `A` with `μ(A) ≥ 1 / Φ` satisfies
`μ(N_r(A)) ≥ 1 - 1 / Ψ`. -/
def IsPhiPsiExpanding {X : Type} [Fintype X] (μ : ProbDist X) (dist : X → X → ℝ)
    (r Φ Ψ : ℝ) : Prop :=
  ∀ A : Finset X, 1 / Φ ≤ probSet μ A → 1 - 1 / Ψ ≤ probSet μ (neighborhoodSet dist r A)

end MetricDefs

/-! ## Section 2: `[YIN16-E3]` Refutation of Printed `32 log_2 n` & Certified `32 ln(2n)` Fix -/

section E3Repair

/-- `[YIN16-E3]` counterexample `(n, d) = (2, 32)`: `d ≥ 32 log_2 n` holds yet
`d / 2 - √(2 d ln(2 n)) < d / 4`. -/
theorem yin16_e3_refutation_2_32 :
    (32 : ℝ) * Real.logb 2 2 ≤ 32 ∧
      (32 : ℝ) / 2 - Real.sqrt (2 * 32 * Real.log (2 * 2)) < 32 / 4 := by
  refine ⟨by rw [Real.logb_self_eq_one (by norm_num), mul_one], ?_⟩
  have hlog2 : (693 / 1000 : ℝ) < Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  have hlog4 : Real.log (2 * 2) = 2 * Real.log 2 := by
    rw [show (2 * 2 : ℝ) = (2 : ℝ) ^ (2 : Nat) by norm_num, Real.log_pow]
    ring
  have hsq : (8 : ℝ) ^ 2 < 2 * 32 * Real.log (2 * 2) := by
    rw [hlog4]
    linarith
  have hrt : (8 : ℝ) < Real.sqrt (2 * 32 * Real.log (2 * 2)) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]
    exact Real.sqrt_lt_sqrt (by norm_num) hsq
  calc (32 : ℝ) / 2 - Real.sqrt (2 * 32 * Real.log (2 * 2))
      < (32 : ℝ) / 2 - 8 := sub_lt_sub_left hrt _
    _ = 32 / 4 := by norm_num

/-- `[YIN16-E3]` counterexample `(n, d) = (3, 51)`: `d ≥ 32 log_2 n` holds (`3^32 < 2^51`) yet
`d / 2 - √(2 d ln(2 n)) < d / 4`. -/
theorem yin16_e3_refutation_3_51 :
    (32 : ℝ) * Real.logb 2 3 ≤ 51 ∧
      (51 : ℝ) / 2 - Real.sqrt (2 * 51 * Real.log (2 * 3)) < 51 / 4 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow32 : (3 : ℝ) ^ (32 : Nat) < (2 : ℝ) ^ (51 : Nat) := by norm_num
  have hlog_cmp : (32 : ℝ) * Real.log 3 < 51 * Real.log 2 := by
    have h1 := Real.log_lt_log (by positivity) hpow32
    rw [Real.log_pow, Real.log_pow] at h1
    exact h1
  refine ⟨?_, ?_⟩
  · rw [Real.logb, mul_div_assoc', div_le_iff₀ hlog2_pos]
    linarith
  · have hlog2 : (693 / 1000 : ℝ) < Real.log 2 := by
      have h := Real.log_two_gt_d9
      linarith
    have hpow19 : (2 : ℝ) ^ (30 : Nat) < (3 : ℝ) ^ (19 : Nat) := by norm_num
    have hlog3 : (1094 / 1000 : ℝ) < Real.log 3 := by
      have h1 := Real.log_lt_log (by positivity) hpow19
      rw [Real.log_pow, Real.log_pow] at h1
      push_cast at h1
      linarith
    have hlog6 : Real.log (2 * 3) = Real.log 2 + Real.log 3 :=
      Real.log_mul (by norm_num) (by norm_num)
    have hsq : ((51 : ℝ) / 4) ^ 2 < 2 * 51 * Real.log (2 * 3) := by
      rw [hlog6]
      linarith
    have hrt : (51 : ℝ) / 4 < Real.sqrt (2 * 51 * Real.log (2 * 3)) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 51 / 4)]
      exact Real.sqrt_lt_sqrt (by positivity) hsq
    calc (51 : ℝ) / 2 - Real.sqrt (2 * 51 * Real.log (2 * 3))
        < (51 : ℝ) / 2 - 51 / 4 := sub_lt_sub_left hrt _
      _ = 51 / 4 := by norm_num

/-- `[YIN16-E3]` counterexample `(n, d) = (4, 64)`: `d ≥ 32 log_2 n` holds yet
`d / 2 - √(2 d ln(2 n)) < d / 4`. -/
theorem yin16_e3_refutation_4_64 :
    (32 : ℝ) * Real.logb 2 4 ≤ 64 ∧
      (64 : ℝ) / 2 - Real.sqrt (2 * 64 * Real.log (2 * 4)) < 64 / 4 := by
  refine ⟨?_, ?_⟩
  · have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : Nat) := by norm_num
    rw [h4, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  · have hlog2 : (693 / 1000 : ℝ) < Real.log 2 := by
      have h := Real.log_two_gt_d9
      linarith
    have hlog8 : Real.log (2 * 4) = 3 * Real.log 2 := by
      rw [show (2 * 4 : ℝ) = (2 : ℝ) ^ (3 : Nat) by norm_num, Real.log_pow]
      ring
    have hsq : (16 : ℝ) ^ 2 < 2 * 64 * Real.log (2 * 4) := by
      rw [hlog8]
      linarith
    have hrt : (16 : ℝ) < Real.sqrt (2 * 64 * Real.log (2 * 4)) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 16)]
      exact Real.sqrt_lt_sqrt (by norm_num) hsq
    calc (64 : ℝ) / 2 - Real.sqrt (2 * 64 * Real.log (2 * 4))
        < (64 : ℝ) / 2 - 16 := sub_lt_sub_left hrt _
      _ = 64 / 4 := by norm_num

/-- **Repaired `[YIN16-E3]` Radius Bound:** for all `n ≥ 1`, `γ > 0`, and `d ≥ 32 ln(2n)`,
`λ = (d / 2 - √(2 d ln(2n))) / γ ≥ d / (4 γ)` and `d ≥ 1`. -/
theorem yin16_e3_repaired_dim_radius {n d : Nat} (hn : 1 ≤ n) {γ : ℝ} (hγ : 0 < γ)
    (hd : 32 * Real.log (2 * (n : ℝ)) ≤ (d : ℝ)) :
    1 ≤ d ∧
      (d : ℝ) / (4 * γ) ≤ ((d : ℝ) / 2 - Real.sqrt (2 * (d : ℝ) * Real.log (2 * (n : ℝ)))) / γ := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hlog_pos : 0 < Real.log (2 * (n : ℝ)) := Real.log_pos (by linarith)
  have hd_pos_real : (0 : ℝ) < (d : ℝ) := by linarith
  have hd1 : 1 ≤ d := by
    by_contra hlt
    have hd0 : d = 0 := by omega
    rw [hd0, Nat.cast_zero] at hd_pos_real
    linarith
  have hsq_le : 2 * (d : ℝ) * Real.log (2 * (n : ℝ)) ≤ ((d : ℝ) / 4) ^ 2 := by
    nlinarith
  have hrt_le : Real.sqrt (2 * (d : ℝ) * Real.log (2 * (n : ℝ))) ≤ (d : ℝ) / 4 := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (d : ℝ) / 4)]
    exact Real.sqrt_le_sqrt hsq_le
  have hdiv : (d : ℝ) / 4 ≤ (d : ℝ) / 2 - Real.sqrt (2 * (d : ℝ) * Real.log (2 * (n : ℝ))) := by
    linarith
  refine ⟨hd1, ?_⟩
  rw [show (d : ℝ) / (4 * γ) = ((d : ℝ) / 4) / γ by ring]
  exact div_le_div_of_nonneg_right hdiv hγ.le

end E3Repair

/-! ## Section 3: Boolean-Cube Weak `γλ`-Independence via `Dinur23.prop1_hoeffding_bool` -/

section HammingHoeffding

/-- Uniform distribution on `{0, 1}^d` built via `prodSeqProbDist` for direct compatibility with
`Dinur23HellingerAndMissingElementCore.prop1_hoeffding_bool`. -/
noncomputable def unifCubeProbDist (d : Nat) : ProbDist (Fin d → Bool) :=
  prodSeqProbDist Bool d (fun _ => unifProbDist Bool)

/-- Exact mass function of `unifCubeProbDist d`: every point has weight `(1 / 2)^d = unifCube d x`. -/
theorem unifCubeProbDist_p : ∀ (d : Nat) (x : Fin d → Bool),
    (unifCubeProbDist d).p x = unifCube d x := by
  intro d
  induction d with
  | zero =>
      intro x
      simp [unifCubeProbDist, prodSeqProbDist, unifCube]
      rfl
  | succ k ih =>
      intro x
      change (unifProbDist Bool).p (x 0) *
          (unifCubeProbDist k).p (fun i => x i.succ) = unifCube (k + 1) x
      rw [ih (fun i => x i.succ)]
      have hhalf : (unifProbDist Bool).p (x 0) = (1 / 2 : ℝ) := by
        simp [unifProbDist]
      rw [hhalf]
      simp [unifCube, pow_succ']

/-- `unifCubeProbDist d` agrees pointwise with `unifCube d` as a `MNSW98.IsDist`. -/
theorem unifCubeProbDist_isDist (d : Nat) : IsDist (unifCubeProbDist d).p :=
  ⟨(unifCubeProbDist d).nonneg, (unifCubeProbDist d).sum_one⟩

/-- Exact cardinality formula `probSet (unifCubeProbDist d) A = |A| * (1 / 2)^d`. -/
theorem probSet_unifCubeProbDist (d : Nat) (A : Finset (Fin d → Bool)) :
    probSet (unifCubeProbDist d) A = (A.card : ℝ) * (1 / 2 : ℝ) ^ d := by
  unfold probSet
  have hpt : ∀ x ∈ A, (unifCubeProbDist d).p x = (1 / 2 : ℝ) ^ d := fun x _ =>
    unifCubeProbDist_p d x
  rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]

/-- Lower-tail and upper-tail Hamming balls around `x` have identical uniform mass by `flipCube`
bijection. -/
theorem unifCube_hamming_lower_eq_upper (d : Nat) (x : Fin d → Bool) (η : ℝ) :
    probSet (unifCubeProbDist d)
      (neighborhood (fun u v : Fin d → Bool => (hammingDist u v : ℝ)) ((d : ℝ) / 2 - η) x) =
      probSet (unifCubeProbDist d)
        (Finset.univ.filter fun y : Fin d → Bool => (d : ℝ) / 2 + η ≤ (hammingDist x y : ℝ)) := by
  let L := neighborhood (fun u v : Fin d → Bool => (hammingDist u v : ℝ)) ((d : ℝ) / 2 - η) x
  let U := Finset.univ.filter fun y : Fin d → Bool => (d : ℝ) / 2 + η ≤ (hammingDist x y : ℝ)
  have hcard : L.card = U.card := by
    refine Finset.card_bij (fun y _ => fun i => !(y i)) ?_ ?_ ?_
    · intro y hy
      have hle : (hammingDist x y : ℝ) ≤ (d : ℝ) / 2 - η := (Finset.mem_filter.mp hy).2
      have hflip : hammingDist x (fun i => !(y i)) = d - hammingDist x y := by
        rw [hammingDist_symm, hammingDist_flip_left, hammingDist_symm]
      have hdist_le : hammingDist x y ≤ d := KK16GapHammingPaleyZygmundCore.hammingDist_le_n x y
      have hcast : (hammingDist x (fun i => !(y i)) : ℝ) = (d : ℝ) - (hammingDist x y : ℝ) := by
        rw [hflip, Nat.cast_sub hdist_le]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      linarith
    · intro y₁ _ y₂ _ heq
      funext i
      have hi := congrFun heq i
      cases hy1 : y₁ i <;> cases hy2 : y₂ i <;> simp [hy1, hy2] at hi ⊢
    · intro z hz
      have hge : (d : ℝ) / 2 + η ≤ (hammingDist x z : ℝ) := (Finset.mem_filter.mp hz).2
      let y : Fin d → Bool := fun i => !(z i)
      have hflip : hammingDist x y = d - hammingDist x z := by
        rw [hammingDist_symm, hammingDist_flip_left, hammingDist_symm]
      have hdist_le : hammingDist x z ≤ d := KK16GapHammingPaleyZygmundCore.hammingDist_le_n x z
      have hcast : (hammingDist x y : ℝ) = (d : ℝ) - (hammingDist x z : ℝ) := by
        rw [hflip, Nat.cast_sub hdist_le]
      refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩, ?_⟩
      funext i
      simp [y]
  rw [probSet_unifCubeProbDist, probSet_unifCubeProbDist, hcard]

/-- **One-Sided Hamming Ball Concentration (`0`-BB via `Dinur23.prop1_hoeffding_bool`):**
for `1 ≤ d`, `0 < η`, and any `x ∈ {0, 1}^d`,
`Pr_y[hammingDist x y ≤ d / 2 - η] ≤ exp(-η^2 / (2 d))`. -/
theorem hamming_ball_hoeffding_le {d : Nat} (hd : 1 ≤ d) (x : Fin d → Bool) {η : ℝ} (hη : 0 < η) :
    probSet (unifCubeProbDist d)
      (neighborhood (fun u v : Fin d → Bool => (hammingDist u v : ℝ)) ((d : ℝ) / 2 - η) x) ≤
      Real.exp (-η ^ 2 / (2 * (d : ℝ))) := by
  classical
  let Z : Fin d → Bool → Bool := fun i b => decide (x i ≠ b)
  let Ds : Fin d → ProbDist Bool := fun _ => unifProbDist Bool
  have hexp_half : ∀ i : Fin d, expect (Ds i) (fun b => boolInd (Z i b)) = (1 / 2 : ℝ) := by
    intro i
    unfold expect Ds unifProbDist Z boolInd
    rw [Fintype.sum_bool]
    cases hx : x i <;> simp
  have hsum_eq : ∀ y : Fin d → Bool,
      (∑ i : Fin d, (boolInd (Z i (y i)) - expect (Ds i) (fun b => boolInd (Z i b)))) =
        (hammingDist x y : ℝ) - (d : ℝ) / 2 := by
    intro y
    simp_rw [hexp_half, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hham : (∑ i : Fin d, boolInd (Z i (y i))) = (hammingDist x y : ℝ) := by
      unfold hammingDist Z boolInd
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hne : x i ≠ y i <;> simp [hne]
    rw [hham]
    ring
  let L := neighborhood (fun u v : Fin d → Bool => (hammingDist u v : ℝ)) ((d : ℝ) / 2 - η) x
  let U := Finset.univ.filter fun y : Fin d → Bool => (d : ℝ) / 2 + η ≤ (hammingDist x y : ℝ)
  have hdisj : Disjoint L U := by
    rw [Finset.disjoint_left]
    intro y hyL hyU
    have h1 : (hammingDist x y : ℝ) ≤ (d : ℝ) / 2 - η := (Finset.mem_filter.mp hyL).2
    have h2 : (d : ℝ) / 2 + η ≤ (hammingDist x y : ℝ) := (Finset.mem_filter.mp hyU).2
    linarith
  have hsub : L ∪ U ⊆ Finset.univ.filter (fun y : Fin d → Bool =>
      η ≤ |∑ i : Fin d, (boolInd (Z i (y i)) - expect (Ds i) (fun b => boolInd (Z i b)))|) := by
    intro y hy
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ y, ?_⟩
    rw [hsum_eq y]
    rcases Finset.mem_union.mp hy with hyL | hyU
    · have h1 : (hammingDist x y : ℝ) ≤ (d : ℝ) / 2 - η := (Finset.mem_filter.mp hyL).2
      exact le_abs.mpr (Or.inr (by linarith))
    · have h2 : (d : ℝ) / 2 + η ≤ (hammingDist x y : ℝ) := (Finset.mem_filter.mp hyU).2
      exact le_abs.mpr (Or.inl (by linarith))
  have hhoeff := prop1_hoeffding_bool hd Ds Z hη.le
  have hsum_two : 2 * probSet (unifCubeProbDist d) L ≤
      probEvent (unifCubeProbDist d) (fun y =>
        η ≤ |∑ i : Fin d, (boolInd (Z i (y i)) - expect (Ds i) (fun b => boolInd (Z i b)))|) := by
    have hL_eq : probSet (unifCubeProbDist d) L = probSet (unifCubeProbDist d) U :=
      unifCube_hamming_lower_eq_upper d x η
    have hLU : probSet (unifCubeProbDist d) L + probSet (unifCubeProbDist d) U =
        probSet (unifCubeProbDist d) (L ∪ U) := by
      unfold probSet
      exact (Finset.sum_union hdisj).symm
    have hmono : probSet (unifCubeProbDist d) (L ∪ U) ≤
        probEvent (unifCubeProbDist d) (fun y =>
          η ≤ |∑ i : Fin d, (boolInd (Z i (y i)) - expect (Ds i) (fun b => boolInd (Z i b)))|) := by
      unfold probSet probEvent
      rw [← Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => (unifCubeProbDist d).nonneg y
    linarith
  have htot : 2 * probSet (unifCubeProbDist d) L ≤ 2 * Real.exp (-η ^ 2 / (2 * (d : ℝ))) :=
    le_trans hsum_two hhoeff
  linarith

/-- **Boolean-Cube Weak `γλ`-Independence (`Yin16 §5.1`):**
with `λ = (d / 2 - √(2 d ln(2n))) / γ` and `1 ≤ n, 1 ≤ d`,
`E_{x}[μ(N_{γλ}(x))] ≤ (1 / 2) / n`. -/
theorem hamming_weak_indep {n d : Nat} (hn : 1 ≤ n) (hd : 1 ≤ d) {γ : ℝ} (hγ : 0 < γ) :
    let r : ℝ := ((d : ℝ) / 2 - Real.sqrt (2 * (d : ℝ) * Real.log (2 * (n : ℝ)))) / γ
    IsWeaklyIndep (unifCubeProbDist d) (fun u v => (hammingDist u v : ℝ)) (γ * r) n (1 / 2) := by
  intro r
  let η : ℝ := Real.sqrt (2 * (d : ℝ) * Real.log (2 * (n : ℝ)))
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hlog_pos : 0 < Real.log (2 * (n : ℝ)) := Real.log_pos (by linarith)
  have hη_pos : 0 < η := Real.sqrt_pos.mpr (by positivity)
  have hr_eq : γ * r = (d : ℝ) / 2 - η := by
    dsimp only [r, η]
    field_simp [hγ.ne']
  have hpt : ∀ x : Fin d → Bool,
      probSet (unifCubeProbDist d) (neighborhood (fun u v => (hammingDist u v : ℝ)) (γ * r) x) ≤
        (1 / 2 : ℝ) / (n : ℝ) := by
    intro x
    rw [hr_eq]
    have hball := hamming_ball_hoeffding_le hd x hη_pos
    have hsq : η ^ 2 = 2 * (d : ℝ) * Real.log (2 * (n : ℝ)) :=
      Real.sq_sqrt (by positivity)
    have hexp_eq : Real.exp (-η ^ 2 / (2 * (d : ℝ))) = (1 / 2 : ℝ) / (n : ℝ) := by
      have harg : -η ^ 2 / (2 * (d : ℝ)) = -Real.log (2 * (n : ℝ)) := by
        rw [hsq]
        field_simp [hd_pos.ne']
      rw [harg, Real.exp_neg, Real.exp_log (by positivity)]
      ring
    linarith
  unfold IsWeaklyIndep
  calc expect (unifCubeProbDist d)
        (fun x => probSet (unifCubeProbDist d)
          (neighborhood (fun u v => (hammingDist u v : ℝ)) (γ * r) x))
      ≤ expect (unifCubeProbDist d) (fun _ => (1 / 2 : ℝ) / (n : ℝ)) :=
        expect_le_expect (unifCubeProbDist d) hpt
    _ = (1 / 2 : ℝ) / (n : ℝ) := expect_const _ _

end HammingHoeffding

/-! ## Section 4: Finite Marton Blowing-Up Discharge of Harper `[9]` -/

section FiniteMartonHarper

/-- **Finite Marton Discharge of Harper `[9]` (`[YIN16-0BB]`, `0` `MeasureTheory`):**
for `n ≥ 1`, `γ ≥ 1`, and `d ≥ 32 ln(2n)`, the Hamming cube `{0, 1}^d` under `unifCubeProbDist d`
is `(Φ, Ψ)`-expanding at radius `λ = (d / 2 - √(2 d ln(2n))) / γ` with
`Φ = Ψ = exp(d / (128 γ^2))`. -/
theorem hamming_finite_marton_expanding {n d : Nat} (hn : 1 ≤ n) {γ : ℝ} (hγ : 1 ≤ γ)
    (hd : 32 * Real.log (2 * (n : ℝ)) ≤ (d : ℝ)) :
    let lam : ℝ := ((d : ℝ) / 2 - Real.sqrt (2 * (d : ℝ) * Real.log (2 * (n : ℝ)))) / γ
    let Φ : ℝ := Real.exp ((d : ℝ) / (128 * γ ^ 2))
    IsPhiPsiExpanding (unifCubeProbDist d) (fun u v => (hammingDist u v : ℝ)) lam Φ Φ := by
  intro lam Φ A hA
  have hγ_pos : 0 < γ := by linarith
  obtain ⟨hd1, hlam_lb⟩ := yin16_e3_repaired_dim_radius hn hγ_pos hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  let distH : (Fin d → Bool) → (Fin d → Bool) → ℝ := fun u v => (hammingDist u v : ℝ)
  let N := neighborhoodSet distH lam A
  let B : Finset (Fin d → Bool) := Finset.univ \ N
  have hB_comp : probSet (unifCubeProbDist d) N = 1 - probSet (unifCubeProbDist d) B := by
    have h1 := probSet_sdiff_univ (unifCubeProbDist d) N
    change probSet (unifCubeProbDist d) B = 1 - probSet (unifCubeProbDist d) N at h1
    linarith
  by_contra hlt
  push Not at hlt
  have hB_gt : 1 / Φ < probSet (unifCubeProbDist d) B := by linarith
  have hΦ_pos : 0 < Φ := Real.exp_pos _
  have hA_pos : 0 < probSet (unifCubeProbDist d) A := lt_of_lt_of_le (div_pos one_pos hΦ_pos) hA
  have hB_pos : 0 < probSet (unifCubeProbDist d) B := lt_trans (div_pos one_pos hΦ_pos) hB_gt
  have hA_ne : A.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    simp [probSet, h0] at hA_pos
  have hB_ne : B.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    simp [probSet, h0] at hB_pos
  let P := unifSubsetDist A
  let Q := unifSubsetDist B
  obtain ⟨coup₁, hc₁_coup, hc₁_w1⟩ := marton_w1_unifCube d (isDist_unifSubsetDist hA_ne)
  obtain ⟨coup₂rev, hc₂_coup_rev, hc₂_w1_rev⟩ := marton_w1_unifCube d (isDist_unifSubsetDist hB_ne)
  let coup₂ : (Fin d → Bool) × (Fin d → Bool) → ℝ := fun zy => coup₂rev (zy.2, zy.1)
  have hc₂_coup : IsCoupling coup₂ (unifCube d) Q := by
    let sw : (Fin d → Bool) × (Fin d → Bool) ≃ (Fin d → Bool) × (Fin d → Bool) := Equiv.prodComm _ _
    refine ⟨⟨fun zy => hc₂_coup_rev.1.nonneg _, ?_⟩, hc₂_coup_rev.2.2, hc₂_coup_rev.2.1⟩
    calc ∑ zy : (Fin d → Bool) × (Fin d → Bool), coup₂ zy
        = ∑ yz : (Fin d → Bool) × (Fin d → Bool), coup₂rev yz := Equiv.sum_comp sw coup₂rev
      _ = 1 := hc₂_coup_rev.1.sum_eq_one
  have hc₂_w1 : (∑ zy : (Fin d → Bool) × (Fin d → Bool),
      coup₂ zy * (hammingDist zy.1 zy.2 : ℝ)) ≤
      Real.sqrt ((d : ℝ) / 2 * klDiv Q (unifCube d)) := by
    let sw : (Fin d → Bool) × (Fin d → Bool) ≃ (Fin d → Bool) × (Fin d → Bool) := Equiv.prodComm _ _
    have heq : (∑ zy : (Fin d → Bool) × (Fin d → Bool),
        coup₂ zy * (hammingDist zy.1 zy.2 : ℝ)) =
        ∑ yz : (Fin d → Bool) × (Fin d → Bool), coup₂rev yz * (hammingDist yz.1 yz.2 : ℝ) := by
      have hterm : ∀ zy : (Fin d → Bool) × (Fin d → Bool),
          coup₂ zy * (hammingDist zy.1 zy.2 : ℝ) =
            coup₂rev (sw zy) * (hammingDist (sw zy).1 (sw zy).2 : ℝ) := by
        intro zy
        dsimp only [coup₂, sw, Equiv.prodComm_apply]
        rw [hammingDist_symm]
        rfl
      simp_rw [hterm]
      exact Equiv.sum_comp sw (fun yz => coup₂rev yz * (hammingDist yz.1 yz.2 : ℝ))
    rw [heq]
    exact hc₂_w1_rev
  let γc := glueCouplings coup₁ coup₂ (unifCube d)
  obtain ⟨hγ_coup, hγ_tri⟩ := glueCouplings_spec hc₁_coup hc₂_coup (isDist_unifCube d).2
    (fun x y => (hammingDist x y : ℝ)) (fun x z => (hammingDist x z : ℝ))
    (fun z y => (hammingDist z y : ℝ)) (fun x z y => by exact_mod_cast hammingDist_triangle x z y)
  have hsupp_gt : ∀ xy : (Fin d → Bool) × (Fin d → Bool), 0 < γc xy →
      (d : ℝ) / (4 * γ) < (hammingDist xy.1 xy.2 : ℝ) := by
    intro xy hγ_pos
    have hx_pos : 0 < P xy.1 := by
      dsimp only [P]
      rw [← hγ_coup.2.1 xy.1]
      exact Finset.single_le_sum (fun b _ => hγ_coup.1.nonneg (xy.1, b)) (Finset.mem_univ xy.2) |>.trans_lt'
        hγ_pos
    have hy_pos : 0 < Q xy.2 := by
      rw [← hγ_coup.2.2 xy.2]
      exact Finset.single_le_sum (fun a _ => hγ_coup.1.nonneg (a, xy.2)) (Finset.mem_univ xy.1) |>.trans_lt'
        hγ_pos
    have hxA : xy.1 ∈ A := by
      by_contra hnot
      simp [P, unifSubsetDist, hnot] at hx_pos
    have hyB : xy.2 ∈ B := by
      by_contra hnot
      simp [Q, unifSubsetDist, hnot] at hy_pos
    have hy_not_N : xy.2 ∉ N := (Finset.mem_sdiff.mp hyB).2
    have hgt_lam : lam < (hammingDist xy.1 xy.2 : ℝ) := by
      by_contra hle
      push Not at hle
      exact hy_not_N (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨xy.1, hxA, hle⟩⟩)
    exact lt_of_le_of_lt hlam_lb hgt_lam
  have hlower : (d : ℝ) / (4 * γ) <
      ∑ xy : (Fin d → Bool) × (Fin d → Bool), γc xy * (hammingDist xy.1 xy.2 : ℝ) := by
    have hpos_xy : ∃ xy : (Fin d → Bool) × (Fin d → Bool), 0 < γc xy := by
      by_contra h0
      push Not at h0
      have hsum0 : ∑ xy : (Fin d → Bool) × (Fin d → Bool), γc xy = 0 :=
        Finset.sum_eq_zero fun xy _ => le_antisymm (h0 xy) (hγ_coup.1.nonneg xy)
      linarith [hγ_coup.1.sum_eq_one]
    obtain ⟨xy₀, hxy₀⟩ := hpos_xy
    calc (d : ℝ) / (4 * γ)
        = ∑ xy : (Fin d → Bool) × (Fin d → Bool), γc xy * ((d : ℝ) / (4 * γ)) := by
          rw [← Finset.sum_mul, hγ_coup.1.sum_eq_one, one_mul]
      _ < ∑ xy : (Fin d → Bool) × (Fin d → Bool), γc xy * (hammingDist xy.1 xy.2 : ℝ) := by
          refine Finset.sum_lt_sum (fun xy _ => ?_) ⟨xy₀, Finset.mem_univ xy₀, ?_⟩
          · rcases (hγ_coup.1.nonneg xy).eq_or_lt with h0 | hpos
            · have h0' : γc xy = 0 := h0.symm
              simp [h0']
            · exact mul_le_mul_of_nonneg_left (hsupp_gt xy hpos).le hpos.le
          · exact mul_lt_mul_of_pos_left (hsupp_gt xy₀ hxy₀) hxy₀
  have hprob_eq_div : ∀ S : Finset (Fin d → Bool),
      probSet (unifCubeProbDist d) S = (S.card : ℝ) / (2 ^ d : ℝ) := by
    intro S
    rw [probSet_unifCubeProbDist, one_div, inv_pow, div_eq_mul_inv]
  have hkl_le_of : ∀ S : Finset (Fin d → Bool), S.Nonempty →
      1 / Φ ≤ probSet (unifCubeProbDist d) S →
      klDiv (unifSubsetDist S) (unifCube d) ≤ (d : ℝ) / (128 * γ ^ 2) := by
    intro S hS_ne hS_lb
    rw [klDiv_unifSubsetDist_unifCube d hS_ne]
    have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
    rw [hprob_eq_div S] at hS_lb
    have hdiv_le : (2 ^ d : ℝ) / (S.card : ℝ) ≤ Φ := by
      have h1 : 1 / Φ ≤ (S.card : ℝ) / (2 ^ d : ℝ) := hS_lb
      have hinv : ((S.card : ℝ) / (2 ^ d : ℝ))⁻¹ ≤ (1 / Φ)⁻¹ := by
        rw [inv_le_inv₀ (by positivity) (by positivity)]
        exact h1
      simpa [inv_div] using hinv
    have hlog_le := Real.log_le_log (by positivity) hdiv_le
    dsimp only [Φ] at hlog_le
    rwa [Real.log_exp] at hlog_le
  have hklA := hkl_le_of A hA_ne hA
  have hklB := hkl_le_of B hB_ne hB_gt.le
  have hrt_bd : ∀ kl : ℝ, kl ≤ (d : ℝ) / (128 * γ ^ 2) →
      Real.sqrt ((d : ℝ) / 2 * kl) ≤ (d : ℝ) / (16 * γ) := by
    intro kl hkl
    have hmul : (d : ℝ) / 2 * kl ≤ ((d : ℝ) / (16 * γ)) ^ 2 := by
      calc (d : ℝ) / 2 * kl ≤ (d : ℝ) / 2 * ((d : ℝ) / (128 * γ ^ 2)) :=
            mul_le_mul_of_nonneg_left hkl (by positivity)
        _ = ((d : ℝ) / (16 * γ)) ^ 2 := by ring
    calc Real.sqrt ((d : ℝ) / 2 * kl)
        ≤ Real.sqrt (((d : ℝ) / (16 * γ)) ^ 2) := Real.sqrt_le_sqrt hmul
      _ = (d : ℝ) / (16 * γ) := Real.sqrt_sq (by positivity)
  have hw1_upper : (∑ xy : (Fin d → Bool) × (Fin d → Bool),
      γc xy * (hammingDist xy.1 xy.2 : ℝ)) ≤ (d : ℝ) / (8 * γ) := by
    calc ∑ xy : (Fin d → Bool) × (Fin d → Bool), γc xy * (hammingDist xy.1 xy.2 : ℝ)
        ≤ (∑ xy, coup₁ xy * (hammingDist xy.1 xy.2 : ℝ)) +
            (∑ zy, coup₂ zy * (hammingDist zy.1 zy.2 : ℝ)) := hγ_tri
      _ ≤ Real.sqrt ((d : ℝ) / 2 * klDiv P (unifCube d)) +
            Real.sqrt ((d : ℝ) / 2 * klDiv Q (unifCube d)) := add_le_add hc₁_w1 hc₂_w1
      _ ≤ (d : ℝ) / (16 * γ) + (d : ℝ) / (16 * γ) :=
          add_le_add (hrt_bd _ hklA) (hrt_bd _ hklB)
      _ = (d : ℝ) / (8 * γ) := by ring
  have hgap : (d : ℝ) / (8 * γ) < (d : ℝ) / (4 * γ) := by
    have h48 : (1 : ℝ) / 8 < 1 / 4 := by norm_num
    have hdγ_pos : 0 < (d : ℝ) / γ := div_pos hd_pos hγ_pos
    calc (d : ℝ) / (8 * γ) = ((d : ℝ) / γ) * (1 / 8) := by ring
      _ < ((d : ℝ) / γ) * (1 / 4) := mul_lt_mul_of_pos_left h48 hdγ_pos
      _ = (d : ℝ) / (4 * γ) := by ring
  linarith

end FiniteMartonHarper

end PNP.Yin16FiniteMartonHarperCore
